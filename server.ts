import 'dotenv/config';
import crypto from 'node:crypto';
import dns from 'node:dns/promises';
import net from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import express from 'express';
import nodemailer from 'nodemailer';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

type SmtpConfig = {
  host: string;
  port: number;
  secure: boolean;
  user: string;
  pass: string;
  fromEmail: string;
  fromName: string;
  replyTo: string;
};

type AuthUser = {
  email: string;
  name: string;
  role: 'Administrateur';
};

type AdminRecord = {
  email: string;
  name: string;
  salt: string;
  passwordHash: string;
  createdAt: number;
};

type AuthedRequest = express.Request & { authUser?: AuthUser; authJti?: string };

const SESSION_SECRET = process.env.AUTH_SESSION_SECRET || crypto.randomBytes(32).toString('hex');
const SESSION_TTL_MS = 24 * 60 * 60 * 1000;
const MAX_LOGIN_ATTEMPTS = 5;
const LOGIN_WINDOW_MS = 5 * 60 * 1000;

let sessionSmtpConfig: SmtpConfig | null = null;
let claimedAdmin: AdminRecord | null = null;
let minValidIssuedAt = 0;
const revokedTokens = new Map<string, number>();
const failedLoginsByIp = new Map<string, { count: number; resetAt: number }>();

const ALLOWED_SMTP_PORTS = new Set([25, 465, 587, 2525]);
const EMAIL_RE = /^[^\s@<>()[\]\\,;:\s@"]+@[^\s@<>()[\]\\,;:\s@"]+\.[^\s@<>()[\]\\,;:\s@"]{2,}$/;
const HOSTNAME_RE = /^[a-zA-Z0-9.-]{1,253}$/;

function sanitizeHeaderValue(val: unknown, maxLen = 240): string {
  return String(val ?? '')
    .replace(/[\r\n\0]/g, ' ')
    .trim()
    .slice(0, maxLen);
}

function isPrivateOrReservedIPv4(ip: string): boolean {
  const parts = ip.split('.').map(Number);
  if (parts.length !== 4 || parts.some(n => !Number.isInteger(n) || n < 0 || n > 255)) return true;
  const [a, b] = parts;
  if (a === 0) return true;
  if (a === 10) return true;
  if (a === 127) return true;
  if (a === 169 && b === 254) return true;
  if (a === 172 && b >= 16 && b <= 31) return true;
  if (a === 192 && b === 168) return true;
  if (a === 100 && b >= 64 && b <= 127) return true;
  if (a >= 224) return true;
  return false;
}

function isPrivateOrReservedIP(ip: string): boolean {
  const ver = net.isIP(ip);
  if (ver === 4) return isPrivateOrReservedIPv4(ip);
  if (ver === 6) {
    const lower = ip.toLowerCase();
    if (lower === '::' || lower === '::1') return true;
    if (lower.startsWith('::ffff:')) return isPrivateOrReservedIPv4(lower.slice(7));
    if (lower.startsWith('fe80:') || lower.startsWith('fc') || lower.startsWith('fd')) return true;
    if (lower.startsWith('ff')) return true;
    return false;
  }
  return true;
}

async function validateSmtpHostAndPort(hostRaw: unknown, portRaw: unknown): Promise<{ host: string; port: number }> {
  const host = sanitizeHeaderValue(hostRaw, 253).toLowerCase();
  const port = Number(portRaw);

  if (!Number.isInteger(port) || !ALLOWED_SMTP_PORTS.has(port)) {
    throw new Error('Port SMTP non autorisé (ports acceptés : 25, 465, 587, 2525).');
  }
  if (!host || !HOSTNAME_RE.test(host)) {
    throw new Error('Nom d’hôte SMTP invalide.');
  }
  if (
    host === 'localhost' ||
    host.endsWith('.localhost') ||
    host.endsWith('.local') ||
    host.endsWith('.internal') ||
    host === 'metadata.google.internal'
  ) {
    throw new Error('Adresse d’hôte SMTP locale ou réservée non autorisée.');
  }

  if (net.isIP(host)) {
    if (isPrivateOrReservedIP(host)) {
      throw new Error('Adresse IP SMTP privée ou locale non autorisée.');
    }
    return { host, port };
  }

  let resolved: { address: string }[];
  try {
    resolved = await dns.lookup(host, { all: true });
  } catch {
    throw new Error('Impossible de résoudre le nom d’hôte SMTP.');
  }
  if (!resolved.length || resolved.some(r => isPrivateOrReservedIP(r.address))) {
    throw new Error('L’hôte SMTP pointe vers une adresse réseau non autorisée.');
  }
  return { host, port };
}

function getEnvSmtpConfig(): SmtpConfig | null {
  const host = sanitizeHeaderValue(process.env.SMTP_HOST, 253);
  if (!host) return null;
  const port = Number(process.env.SMTP_PORT) || 587;
  return {
    host,
    port,
    secure: process.env.SMTP_SECURE === 'true' || port === 465,
    user: sanitizeHeaderValue(process.env.SMTP_USER, 240),
    pass: String(process.env.SMTP_PASS || ''),
    fromEmail: sanitizeHeaderValue(process.env.SMTP_FROM_EMAIL || process.env.SMTP_USER, 240),
    fromName: sanitizeHeaderValue(process.env.SMTP_FROM_NAME || 'ComptaPro', 120),
    replyTo: ''
  };
}

function getEffectiveSmtpConfig(): SmtpConfig | null {
  return sessionSmtpConfig || getEnvSmtpConfig();
}

function toPublicSmtpStatus() {
  const envCfg = getEnvSmtpConfig();
  const active = getEffectiveSmtpConfig();
  if (!active) {
    return {
      configured: false,
      configuredFromEnv: false,
      hasPassword: false,
      host: '',
      port: 587,
      secure: false,
      user: '',
      fromEmail: '',
      fromName: '',
      replyTo: ''
    };
  }
  return {
    configured: Boolean(active.host && active.user && active.pass),
    configuredFromEnv: Boolean(envCfg && !sessionSmtpConfig),
    hasPassword: Boolean(active.pass),
    host: active.host,
    port: active.port,
    secure: active.secure,
    user: active.user,
    fromEmail: active.fromEmail,
    fromName: active.fromName,
    replyTo: active.replyTo
  };
}

function requireAjaxHeader(req: express.Request, res: express.Response, next: express.NextFunction) {
  if (req.get('X-Requested-With') !== 'ComptaPro') {
    res.status(403).json({ ok: false, error: 'En-tête de sécurité manquant.' });
    return;
  }
  next();
}

function sha256Buffer(val: string): Buffer {
  return crypto.createHash('sha256').update(val, 'utf8').digest();
}

function safeEqualString(a: string, b: string): boolean {
  return crypto.timingSafeEqual(sha256Buffer(a), sha256Buffer(b));
}

function hashPasswordScrypt(password: string, existingSalt?: string): { salt: string; hash: string } {
  const salt = existingSalt || crypto.randomBytes(16).toString('hex');
  const hash = crypto.scryptSync(password, salt, 64).toString('hex');
  return { salt, hash };
}

function verifyPasswordScrypt(password: string, salt: string, expectedHex: string): boolean {
  try {
    const computed = crypto.scryptSync(password, salt, 64);
    const expected = Buffer.from(expectedHex, 'hex');
    if (computed.length !== expected.length) return false;
    return crypto.timingSafeEqual(computed, expected);
  } catch {
    return false;
  }
}

function getEnvAuthConfig(): { email: string; passcode: string } | null {
  const passcode = String(process.env.ADMIN_PASSCODE || '').trim();
  if (!passcode) return null;
  const email = sanitizeHeaderValue(process.env.ADMIN_EMAIL || '', 240).toLowerCase();
  return { email, passcode };
}

function issueSessionToken(user: AuthUser): string {
  const now = Date.now();
  const payload = {
    jti: crypto.randomUUID(),
    email: user.email,
    name: user.name,
    role: user.role,
    iat: now,
    exp: now + SESSION_TTL_MS
  };
  const payloadB64 = Buffer.from(JSON.stringify(payload), 'utf8').toString('base64url');
  const sig = crypto.createHmac('sha256', SESSION_SECRET).update(payloadB64).digest('base64url');
  return `${payloadB64}.${sig}`;
}

function verifySessionToken(token: string): { user: AuthUser; jti: string } | null {
  const parts = token.split('.');
  if (parts.length !== 2) return null;
  const [payloadB64, sigB64] = parts;
  if (!payloadB64 || !sigB64) return null;

  const expectedSig = crypto.createHmac('sha256', SESSION_SECRET).update(payloadB64).digest('base64url');
  if (!safeEqualString(sigB64, expectedSig)) return null;

  try {
    const parsed = JSON.parse(Buffer.from(payloadB64, 'base64url').toString('utf8'));
    if (!parsed || typeof parsed.exp !== 'number' || parsed.exp <= Date.now()) return null;
    if (typeof parsed.iat !== 'number' || parsed.iat < minValidIssuedAt) return null;
    if (typeof parsed.jti !== 'string' || !parsed.jti) return null;
    const now = Date.now();
    for (const [k, exp] of revokedTokens.entries()) {
      if (exp <= now) revokedTokens.delete(k);
    }
    if (revokedTokens.has(parsed.jti)) return null;
    if (typeof parsed.email !== 'string' || typeof parsed.name !== 'string') return null;
    return {
      jti: parsed.jti,
      user: {
        email: parsed.email,
        name: parsed.name,
        role: 'Administrateur'
      }
    };
  } catch {
    return null;
  }
}

function extractBearerToken(req: express.Request): string {
  const authHeader = req.get('Authorization') || '';
  if (!authHeader.startsWith('Bearer ')) return '';
  return authHeader.slice(7).trim();
}

function requireAuth(req: AuthedRequest, res: express.Response, next: express.NextFunction) {
  const token = extractBearerToken(req);
  const verified = token ? verifySessionToken(token) : null;
  if (!verified) {
    res.status(401).json({ ok: false, error: 'Session expirée ou non authentifiée. Veuillez vous connecter.' });
    return;
  }
  req.authUser = verified.user;
  req.authJti = verified.jti;
  next();
}

function checkLoginRateLimit(ip: string): string | null {
  const now = Date.now();
  const entry = failedLoginsByIp.get(ip);
  if (!entry) return null;
  if (now >= entry.resetAt) {
    failedLoginsByIp.delete(ip);
    return null;
  }
  if (entry.count >= MAX_LOGIN_ATTEMPTS) {
    const secs = Math.max(1, Math.ceil((entry.resetAt - now) / 1000));
    return `Trop de tentatives échouées. Réessayez dans ${secs} s.`;
  }
  return null;
}

function recordFailedLogin(ip: string) {
  const now = Date.now();
  if (failedLoginsByIp.size > 5000) {
    for (const [k, v] of failedLoginsByIp.entries()) {
      if (now >= v.resetAt) failedLoginsByIp.delete(k);
    }
    if (failedLoginsByIp.size > 5000) failedLoginsByIp.clear();
  }
  const entry = failedLoginsByIp.get(ip);
  if (!entry || now >= entry.resetAt) {
    failedLoginsByIp.set(ip, { count: 1, resetAt: now + LOGIN_WINDOW_MS });
  } else {
    entry.count += 1;
  }
}

async function createVerifiedTransporter(cfg: SmtpConfig) {
  const { host, port } = await validateSmtpHostAndPort(cfg.host, cfg.port);
  return nodemailer.createTransport({
    host,
    port,
    secure: cfg.secure || port === 465,
    auth: cfg.user ? { user: cfg.user, pass: cfg.pass } : undefined,
    connectionTimeout: 10000,
    greetingTimeout: 10000,
    socketTimeout: 15000
  });
}

async function startServer() {
  const app = express();
  app.set('trust proxy', 1);
  const PORT = Number(process.env.PORT) || 3000;

  app.use(express.json({ limit: '2mb' }));
  app.use('/api', (_req, res, next) => {
    res.setHeader('Cache-Control', 'no-store, no-cache, must-revalidate, private');
    res.setHeader('Pragma', 'no-cache');
    res.setHeader('X-Content-Type-Options', 'nosniff');
    next();
  });

  app.get('/api/auth/status', (req, res) => {
    const envAuth = getEnvAuthConfig();
    const token = extractBearerToken(req);
    const verified = token ? verifySessionToken(token) : null;
    res.json({
      ok: true,
      setupRequired: !envAuth && !claimedAdmin,
      hasEnvPasscode: Boolean(envAuth),
      authenticated: Boolean(verified),
      user: verified ? verified.user : null
    });
  });

  app.post('/api/auth/setup', requireAjaxHeader, (req, res) => {
    const envAuth = getEnvAuthConfig();
    if (envAuth || claimedAdmin) {
      res.status(403).json({ ok: false, error: 'L’accès administrateur est déjà configuré.' });
      return;
    }
    const body = req.body || {};
    const name = sanitizeHeaderValue(body.name, 120);
    const email = sanitizeHeaderValue(body.email, 240).toLowerCase();
    const password = String(body.password || '');

    if (!name) {
      res.status(400).json({ ok: false, error: 'Veuillez renseigner votre nom complet.' });
      return;
    }
    if (!email || !EMAIL_RE.test(email)) {
      res.status(400).json({ ok: false, error: 'Veuillez renseigner une adresse e-mail valide.' });
      return;
    }
    if (password.length < 8 || password.length > 128) {
      res.status(400).json({ ok: false, error: 'Le mot de passe doit contenir entre 8 et 128 caractères.' });
      return;
    }

    const { salt, hash } = hashPasswordScrypt(password);
    claimedAdmin = {
      email,
      name,
      salt,
      passwordHash: hash,
      createdAt: Date.now()
    };

    const user: AuthUser = { email, name, role: 'Administrateur' };
    const token = issueSessionToken(user);
    res.json({ ok: true, token, user });
  });

  app.post('/api/auth/login', requireAjaxHeader, (req, res) => {
    const ip = req.ip || 'unknown';
    const rateErr = checkLoginRateLimit(ip);
    if (rateErr) {
      res.status(429).json({ ok: false, error: rateErr });
      return;
    }

    const body = req.body || {};
    const email = sanitizeHeaderValue(body.email, 240).toLowerCase();
    const password = String(body.password || '');

    if (!password || password.length > 128) {
      res.status(400).json({ ok: false, error: 'Mot de passe invalide (max. 128 caractères).' });
      return;
    }

    const envAuth = getEnvAuthConfig();
    if (envAuth) {
      const emailOk = !envAuth.email || safeEqualString(email, envAuth.email);
      const passOk = safeEqualString(password, envAuth.passcode);
      if (!emailOk || !passOk) {
        recordFailedLogin(ip);
        res.status(401).json({ ok: false, error: 'Identifiants incorrects.' });
        return;
      }
      failedLoginsByIp.delete(ip);
      const user: AuthUser = {
        email: envAuth.email || email || 'admin@comptapro.local',
        name: sanitizeHeaderValue(body.name, 120) || 'Administrateur',
        role: 'Administrateur'
      };
      const token = issueSessionToken(user);
      res.json({ ok: true, token, user });
      return;
    }

    if (!claimedAdmin) {
      res.status(409).json({ ok: false, error: 'Aucun compte administrateur configuré. Veuillez initialiser votre accès.' });
      return;
    }

    const emailOk = Boolean(email) && safeEqualString(email, claimedAdmin.email);
    const passOk = verifyPasswordScrypt(password, claimedAdmin.salt, claimedAdmin.passwordHash);
    if (!emailOk || !passOk) {
      recordFailedLogin(ip);
      res.status(401).json({ ok: false, error: 'E-mail ou mot de passe incorrect.' });
      return;
    }

    failedLoginsByIp.delete(ip);
    const user: AuthUser = { email: claimedAdmin.email, name: claimedAdmin.name, role: 'Administrateur' };
    const token = issueSessionToken(user);
    res.json({ ok: true, token, user });
  });

  app.post('/api/auth/logout', requireAjaxHeader, requireAuth, (req: AuthedRequest, res) => {
    if (req.authJti) {
      revokedTokens.set(req.authJti, Date.now() + SESSION_TTL_MS);
    }
    res.json({ ok: true });
  });

  app.post('/api/auth/change-password', requireAjaxHeader, requireAuth, (req: AuthedRequest, res) => {
    if (getEnvAuthConfig()) {
      res.status(400).json({ ok: false, error: 'Le mot de passe est défini via les variables d’environnement serveur (ADMIN_PASSCODE).' });
      return;
    }
    if (!claimedAdmin) {
      res.status(400).json({ ok: false, error: 'Aucun compte administrateur local actif.' });
      return;
    }
    const body = req.body || {};
    const currentPassword = String(body.currentPassword || '');
    const newPassword = String(body.newPassword || '');
    if (!verifyPasswordScrypt(currentPassword, claimedAdmin.salt, claimedAdmin.passwordHash)) {
      res.status(401).json({ ok: false, error: 'Mot de passe actuel incorrect.' });
      return;
    }
    if (newPassword.length < 8 || newPassword.length > 128) {
      res.status(400).json({ ok: false, error: 'Le nouveau mot de passe doit contenir entre 8 et 128 caractères.' });
      return;
    }
    const { salt, hash } = hashPasswordScrypt(newPassword);
    claimedAdmin.salt = salt;
    claimedAdmin.passwordHash = hash;
    minValidIssuedAt = Date.now();
    const freshToken = req.authUser ? issueSessionToken(req.authUser) : undefined;
    res.json({ ok: true, token: freshToken });
  });

  app.get('/api/smtp/status', requireAuth, (_req, res) => {
    res.json({ ok: true, status: toPublicSmtpStatus() });
  });

  app.post('/api/smtp/config', requireAuth, requireAjaxHeader, async (req, res) => {
    try {
      const body = req.body || {};
      const { host, port } = await validateSmtpHostAndPort(body.host, body.port);
      const user = sanitizeHeaderValue(body.user, 240);
      const fromEmail = sanitizeHeaderValue(body.fromEmail || user, 240);
      const fromName = sanitizeHeaderValue(body.fromName || 'ComptaPro', 120);
      const replyTo = sanitizeHeaderValue(body.replyTo, 240);

      if (!fromEmail || !EMAIL_RE.test(fromEmail)) {
        res.status(400).json({ ok: false, error: 'Adresse e-mail d’expéditeur invalide.' });
        return;
      }
      if (replyTo && !EMAIL_RE.test(replyTo)) {
        res.status(400).json({ ok: false, error: 'Adresse e-mail de réponse (Reply-To) invalide.' });
        return;
      }

      const prevPass = sessionSmtpConfig?.pass || getEnvSmtpConfig()?.pass || '';
      const pass = body.clearPassword
        ? ''
        : (typeof body.pass === 'string' && body.pass.length > 0 ? body.pass : prevPass);

      sessionSmtpConfig = {
        host,
        port,
        secure: Boolean(body.secure) || port === 465,
        user,
        pass,
        fromEmail,
        fromName,
        replyTo
      };

      res.json({ ok: true, status: toPublicSmtpStatus() });
    } catch (err) {
      res.status(400).json({ ok: false, error: err instanceof Error ? err.message : 'Configuration SMTP invalide.' });
    }
  });

  app.post('/api/smtp/test', requireAuth, requireAjaxHeader, async (req, res) => {
    try {
      const body = req.body || {};
      const existing = getEffectiveSmtpConfig();
      const candidate: SmtpConfig = body.host
        ? {
            host: sanitizeHeaderValue(body.host, 253),
            port: Number(body.port) || 587,
            secure: Boolean(body.secure) || Number(body.port) === 465,
            user: sanitizeHeaderValue(body.user, 240),
            pass: typeof body.pass === 'string' && body.pass.length > 0 ? body.pass : (existing?.pass || ''),
            fromEmail: sanitizeHeaderValue(body.fromEmail || body.user, 240),
            fromName: sanitizeHeaderValue(body.fromName || 'ComptaPro', 120),
            replyTo: sanitizeHeaderValue(body.replyTo, 240)
          }
        : (existing as SmtpConfig);

      if (!candidate || !candidate.host) {
        res.status(400).json({ ok: false, error: 'Aucune configuration SMTP renseignée.' });
        return;
      }
      if (!candidate.user || !candidate.pass) {
        res.status(400).json({ ok: false, error: 'Identifiant et mot de passe SMTP requis pour tester la connexion.' });
        return;
      }

      const transporter = await createVerifiedTransporter(candidate);
      await transporter.verify();

      const testTo = sanitizeHeaderValue(body.testTo, 240);
      if (testTo) {
        if (!EMAIL_RE.test(testTo)) {
          res.status(400).json({ ok: false, error: 'Adresse e-mail de test invalide.' });
          return;
        }
        const fromHeader = candidate.fromName
          ? `"${candidate.fromName.replace(/"/g, '')}" <${candidate.fromEmail || candidate.user}>`
          : (candidate.fromEmail || candidate.user);
        await transporter.sendMail({
          from: fromHeader,
          to: testTo,
          replyTo: candidate.replyTo || undefined,
          subject: 'Test de configuration SMTP — ComptaPro',
          text: 'Bonjour,\n\nVotre passerelle SMTP ComptaPro est opérationnelle et prête à envoyer vos devis et factures.\n\nCordialement,\n' + (candidate.fromName || 'ComptaPro'),
          html: '<p>Bonjour,</p><p>Votre passerelle SMTP <strong>ComptaPro</strong> est opérationnelle et prête à envoyer vos devis et factures.</p>'
        });
      }

      res.json({
        ok: true,
        message: testTo
          ? `Connexion SMTP vérifiée et e-mail de test envoyé à ${testTo}.`
          : 'Connexion au serveur SMTP vérifiée avec succès.'
      });
    } catch (err) {
      res.status(400).json({
        ok: false,
        error: err instanceof Error ? `Échec connexion SMTP : ${err.message}` : 'Échec du test SMTP.'
      });
    }
  });

  app.post('/api/smtp/send', requireAuth, requireAjaxHeader, async (req, res) => {
    try {
      const cfg = getEffectiveSmtpConfig();
      if (!cfg || !cfg.host || !cfg.user || !cfg.pass) {
        res.status(400).json({ ok: false, error: 'SMTP non configuré. Veuillez renseigner vos paramètres SMTP dans Paramètres.' });
        return;
      }

      const body = req.body || {};
      const to = sanitizeHeaderValue(body.to, 240);
      const cc = sanitizeHeaderValue(body.cc, 240);
      const subject = sanitizeHeaderValue(body.subject, 240);
      const text = String(body.text || '').slice(0, 50000);
      const html = String(body.html || '').slice(0, 250000);
      const replyTo = sanitizeHeaderValue(body.replyTo || cfg.replyTo, 240);

      if (!to || !EMAIL_RE.test(to)) {
        res.status(400).json({ ok: false, error: 'Adresse e-mail du destinataire invalide.' });
        return;
      }
      if (cc && !EMAIL_RE.test(cc)) {
        res.status(400).json({ ok: false, error: 'Adresse e-mail en copie (CC) invalide.' });
        return;
      }
      if (!subject) {
        res.status(400).json({ ok: false, error: 'Objet de l’e-mail requis.' });
        return;
      }

      const transporter = await createVerifiedTransporter(cfg);
      const fromEmail = cfg.fromEmail && EMAIL_RE.test(cfg.fromEmail) ? cfg.fromEmail : cfg.user;
      const fromHeader = cfg.fromName
        ? `"${cfg.fromName.replace(/"/g, '')}" <${fromEmail}>`
        : fromEmail;

      const info = await transporter.sendMail({
        from: fromHeader,
        to,
        cc: cc || undefined,
        replyTo: replyTo && EMAIL_RE.test(replyTo) ? replyTo : undefined,
        subject,
        text: text || undefined,
        html: html || undefined
      });

      res.json({ ok: true, messageId: info.messageId || 'sent' });
    } catch (err) {
      res.status(502).json({
        ok: false,
        error: err instanceof Error ? `Erreur d’envoi SMTP : ${err.message}` : 'Échec de l’envoi e-mail.'
      });
    }
  });

  if (process.env.NODE_ENV !== 'production') {
    const { createServer: createViteServer } = await import('vite');
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa'
    });
    app.use(vite.middlewares);
  } else {
    const distDir = path.resolve(__dirname, 'dist');
    app.use(express.static(distDir));
    app.get('*', (_req, res) => {
      res.sendFile(path.join(distDir, 'index.html'));
    });
  }

  app.listen(PORT, '0.0.0.0', () => {
    console.log(`ComptaPro server listening on http://0.0.0.0:${PORT}`);
  });
}

startServer().catch(err => {
  console.error('Failed to start ComptaPro server:', err);
  process.exit(1);
});
