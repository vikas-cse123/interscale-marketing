/**
 * Interscale Marketing Playbook — backend
 * Express + Mongoose + GridFS + cookie sessions + RBAC
 *
 * Required existing deps: express, mongoose, cors, dotenv
 * Node 18+ recommended because Google OAuth callback uses global fetch.
 */
const express = require('express');
const mongoose = require('mongoose');
const cors = require('cors');
const path = require('path');
const fs = require('fs/promises');
const crypto = require('crypto');
const nodemailer = require('nodemailer');
const { MsEdgeTTS, OUTPUT_FORMAT } = require('msedge-tts');
require('dotenv').config();

const app = express();
const PORT = process.env.PORT || 3000;
const MONGODB_URI = process.env.MONGODB_URI;
const SESSION_SECRET = process.env.SESSION_SECRET || process.env.COOKIE_SECRET || 'dev-change-this-session-secret';
const PUBLIC_BASE_URL = process.env.PUBLIC_BASE_URL || `http://localhost:${PORT}`;
const SESSION_COOKIE = 'im_session';
const OAUTH_STATE_COOKIE = 'im_oauth_state';
const SESSION_DAYS = Number(process.env.SESSION_DAYS || 7);
const OTP_MINUTES = Number(process.env.OTP_MINUTES || 10);
const JSON_BACKUP_PATH = path.join(__dirname, 'data', 'entries.json');
const BIN_RETENTION_MS = 120 * 24 * 60 * 60 * 1000;
const NODE_ENV = process.env.NODE_ENV || 'development';
const SMTP_USER = process.env.SMTP_USER || process.env.GMAIL_USER || process.env.EMAIL_USER || process.env.MAIL_USER || '';
const SMTP_PASS = process.env.SMTP_PASS || process.env.GMAIL_APP_PASSWORD || process.env.GMAIL_PASS || process.env.EMAIL_PASS || process.env.MAIL_PASS || '';
const SMTP_HOST = process.env.SMTP_HOST || (SMTP_USER ? 'smtp.gmail.com' : '');
const SMTP_PORT = Number(process.env.SMTP_PORT || 587);
const SMTP_SECURE = String(process.env.SMTP_SECURE || '').toLowerCase() === 'true';
const EMAIL_FROM = process.env.EMAIL_FROM || process.env.SMTP_FROM || (SMTP_USER ? `Interscale Playbook <${SMTP_USER}>` : 'Interscale Playbook <no-reply@interscale.local>');

if (!MONGODB_URI) {
  console.error('\n  Missing MONGODB_URI.');
  console.error('  Add MONGODB_URI to your .env file.\n');
  process.exit(1);
}

app.set('trust proxy', 1); // behind nginx — trust X-Forwarded-Proto for secure cookies
app.use(cors({ origin: true, credentials: true }));
app.use(express.json({ limit: '100mb' }));
app.use(express.static(path.join(__dirname, 'public')));

// ---------- General helpers ----------
function nowPlusMs(ms) { return new Date(Date.now() + ms); }
function normalizeEmail(value) { return String(value || '').trim().toLowerCase(); }
function normalizeName(value) { return String(value || '').trim().replace(/\s+/g, ' '); }
function normalizeCategoryName(value) { return String(value || '').trim().replace(/\s+/g, ' '); }
function escapeRegExp(value) { return String(value).replace(/[.*+?^${}()|[\]\\]/g, '\\$&'); }
function sha256(value) { return crypto.createHash('sha256').update(String(value)).digest('hex'); }
function safeCompare(a, b) {
  const aa = Buffer.from(String(a));
  const bb = Buffer.from(String(b));
  return aa.length === bb.length && crypto.timingSafeEqual(aa, bb);
}
function signValue(value) {
  const sig = crypto.createHmac('sha256', SESSION_SECRET).update(String(value)).digest('base64url');
  return `${value}.${sig}`;
}
function unsignValue(signed) {
  const raw = String(signed || '');
  const idx = raw.lastIndexOf('.');
  if (idx === -1) return null;
  const value = raw.slice(0, idx);
  const sig = raw.slice(idx + 1);
  const expected = crypto.createHmac('sha256', SESSION_SECRET).update(value).digest('base64url');
  return safeCompare(sig, expected) ? value : null;
}
function parseCookies(req) {
  return Object.fromEntries(String(req.headers.cookie || '').split(';').filter(Boolean).map((part) => {
    const idx = part.indexOf('=');
    const key = decodeURIComponent(part.slice(0, idx).trim());
    const val = decodeURIComponent(part.slice(idx + 1).trim());
    return [key, val];
  }));
}
function setSignedCookie(res, name, value, options = {}) {
  res.cookie(name, signValue(value), {
    httpOnly: true,
    sameSite: 'lax',
    secure: NODE_ENV === 'production',
    path: '/',
    ...options,
  });
}
function clearCookie(res, name) {
  res.clearCookie(name, { path: '/', sameSite: 'lax', secure: NODE_ENV === 'production' });
}
function publicUser(user) {
  if (!user) return null;
  const u = typeof user.toObject === 'function' ? user.toObject() : user;
  return {
    _id: String(u._id),
    name: u.name,
    email: u.email,
    role: u.role,
    emailVerified: !!u.emailVerified,
    avatarUrl: u.avatarUrl || '',
    bio: u.bio || '',
    bookmarks: (u.bookmarks || []).map(String),
    authProviders: u.authProviders || [],
    disabled: !!u.disabled,
    createdAt: u.createdAt,
    updatedAt: u.updatedAt,
    lastLoginAt: u.lastLoginAt,
  };
}

const CATEGORY_COLORS = ['#3B6FE0', '#E0922F', '#1FA855', '#7C5CE0', '#0E9384', '#D6477B', '#64748B', '#C2772A', '#2563EB', '#9333EA'];
function categoryColorByName(name) {
  const text = String(name || 'Category');
  let hash = 0;
  for (let i = 0; i < text.length; i += 1) hash = ((hash << 5) - hash) + text.charCodeAt(i);
  return CATEGORY_COLORS[Math.abs(hash) % CATEGORY_COLORS.length];
}

// This is intentionally dependency-free. For production-grade sanitizing, use a maintained HTML sanitizer.
function stripDangerousHtml(value) {
  return String(value || '')
    .replace(/<script[\s\S]*?>[\s\S]*?<\/script>/gi, '')
    .replace(/<iframe[\s\S]*?>[\s\S]*?<\/iframe>/gi, '')
    .replace(/<object[\s\S]*?>[\s\S]*?<\/object>/gi, '')
    .replace(/<embed[\s\S]*?>[\s\S]*?<\/embed>/gi, '')
    .replace(/\s+on\w+\s*=\s*"[^"]*"/gi, '')
    .replace(/\s+on\w+\s*=\s*'[^']*'/gi, '')
    .replace(/\s+on\w+\s*=\s*[^\s>]+/gi, '')
    .replace(/javascript:/gi, '');
}
function plainTextFromHtml(html) {
  return String(html || '')
    .replace(/<style[\s\S]*?<\/style>/gi, ' ')
    .replace(/<script[\s\S]*?<\/script>/gi, ' ')
    .replace(/<[^>]+>/g, ' ')
    .replace(/&nbsp;/g, ' ')
    .replace(/&amp;/g, '&')
    .replace(/&lt;/g, '<')
    .replace(/&gt;/g, '>')
    .replace(/\s+/g, ' ')
    .trim();
}

// ---------- Schemas ----------
const userSchema = new mongoose.Schema({
  name: { type: String, required: true, trim: true, maxlength: 100, unique: true, index: true },
  email: { type: String, required: true, trim: true, lowercase: true, unique: true, index: true },
  passwordHash: { type: String, default: '' },
  emailVerified: { type: Boolean, default: false },
  role: { type: String, enum: ['user', 'admin'], default: 'user', index: true },
  googleId: { type: String, default: '', index: true },
  avatarUrl: { type: String, default: '' },
  bio: { type: String, default: '', maxlength: 400 },
  bookmarks: [{ type: mongoose.Schema.Types.ObjectId, ref: 'Entry' }],
  authProviders: { type: [String], default: ['password'] },
  disabled: { type: Boolean, default: false, index: true },
  lastLoginAt: { type: Date, default: null },
}, { timestamps: true });

const sessionSchema = new mongoose.Schema({
  tokenHash: { type: String, required: true, unique: true, index: true },
  userId: { type: mongoose.Schema.Types.ObjectId, ref: 'User', required: true, index: true },
  expiresAt: { type: Date, required: true, index: { expires: 0 } },
}, { timestamps: true });

const otpSchema = new mongoose.Schema({
  email: { type: String, required: true, lowercase: true, trim: true, index: true },
  otpHash: { type: String, required: true },
  expiresAt: { type: Date, required: true, index: { expires: 0 } },
  attempts: { type: Number, default: 0 },
  purpose: { type: String, default: 'verify-email' },
}, { timestamps: true });

const categorySchema = new mongoose.Schema({
  name: { type: String, required: true, trim: true, unique: true, maxlength: 40 },
  color: { type: String, default: '#0E8C7E' },
  deleting: { type: Boolean, default: false },
}, { timestamps: true });

const entrySchema = new mongoose.Schema({
  title: { type: String, required: true, trim: true, maxlength: 160 },
  tag: { type: String, default: 'Meta', trim: true },
  description: { type: String, default: '' },
  status: { type: String, enum: ['draft', 'published'], default: 'published', index: true },
  createdBy: { type: mongoose.Schema.Types.ObjectId, ref: 'User', default: null, index: true },
  publishedAt: { type: Date, default: null },
  draft: { type: Boolean, default: false },
  pinned: { type: Boolean, default: false, index: true },
  pinnedAt: { type: Date, default: null },
  deletedAt: { type: Date, default: null, index: true },
  purgeAt: { type: Date, default: null, index: true },

  // Legacy fields kept only so older data does not break.
  symptom: { type: String, default: '' },
  confirm: { type: String, default: '' },
  rootCause: { type: String, default: '' },
  fix: { type: String, default: '' },
  verify: { type: String, default: '' },
  prevent: { type: String, default: '' },
  imageId: { type: String, default: null },
  imageName: { type: String, default: '' },
}, { timestamps: true });

const User = mongoose.model('User', userSchema);
const Session = mongoose.model('Session', sessionSchema);
const Otp = mongoose.model('Otp', otpSchema);
const Category = mongoose.model('Category', categorySchema);
const Entry = mongoose.model('Entry', entrySchema);

const { GridFSBucket, ObjectId } = mongoose.mongo;
let bucket;

// ---------- Password + OTP ----------
function hashPassword(password) {
  return new Promise((resolve, reject) => {
    const salt = crypto.randomBytes(16).toString('hex');
    crypto.scrypt(String(password), salt, 64, (err, derivedKey) => {
      if (err) return reject(err);
      resolve(`scrypt:${salt}:${derivedKey.toString('hex')}`);
    });
  });
}
function verifyPassword(password, stored) {
  return new Promise((resolve, reject) => {
    const [type, salt, key] = String(stored || '').split(':');
    if (type !== 'scrypt' || !salt || !key) return resolve(false);
    crypto.scrypt(String(password), salt, 64, (err, derivedKey) => {
      if (err) return reject(err);
      resolve(safeCompare(derivedKey.toString('hex'), key));
    });
  });
}
function generateOtp() {
  return String(crypto.randomInt(100000, 1000000));
}
async function createAndSendOtp(email) {
  const otp = generateOtp();
  await Otp.deleteMany({ email, purpose: 'verify-email' });
  await Otp.create({
    email,
    otpHash: sha256(`${email}:${otp}:${SESSION_SECRET}`),
    expiresAt: nowPlusMs(OTP_MINUTES * 60 * 1000),
    purpose: 'verify-email',
  });
  await sendOtpEmail(email, otp);
}
async function sendOtpEmail(email, otp, purposeLabel = 'Verification') {
  const subject = `Your Interscale Playbook OTP — ${purposeLabel}`;
  const text = `Your ${purposeLabel} OTP is ${otp}. It expires in ${OTP_MINUTES} minutes.`;
  const html = `<div style="font-family:Arial,sans-serif;line-height:1.5;color:#172033"><h2 style="margin:0 0 12px">${purposeLabel}</h2><p>Your Interscale Playbook OTP is:</p><p style="font-size:28px;font-weight:800;letter-spacing:4px;margin:16px 0">${otp}</p><p>This code expires in ${OTP_MINUTES} minutes.</p></div>`;

  if (process.env.EMAIL_WEBHOOK_URL) {
    const response = await fetch(process.env.EMAIL_WEBHOOK_URL, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ to: email, subject, text, html, otp }),
    });
    if (!response.ok) throw new Error(`OTP email webhook failed with ${response.status}`);
    return;
  }

  if (SMTP_HOST && SMTP_USER && SMTP_PASS) {
    const transporter = nodemailer.createTransport({
      host: SMTP_HOST,
      port: SMTP_PORT,
      secure: SMTP_SECURE,
      auth: { user: SMTP_USER, pass: SMTP_PASS },
    });
    await transporter.sendMail({ from: EMAIL_FROM, to: email, subject, text, html });
    return;
  }

  console.log(`\n  OTP for ${email}: ${otp}\n  Add SMTP_USER and SMTP_PASS, or GMAIL_USER and GMAIL_APP_PASSWORD, to send this by Gmail.\n`);
}

// ---------- Auth middleware ----------
async function createSession(res, userId) {
  const token = crypto.randomBytes(32).toString('hex');
  const expiresAt = nowPlusMs(SESSION_DAYS * 24 * 60 * 60 * 1000);
  await Session.create({ tokenHash: sha256(token), userId, expiresAt });
  setSignedCookie(res, SESSION_COOKIE, token, { maxAge: SESSION_DAYS * 24 * 60 * 60 * 1000 });
}
async function requireAuth(req, res, next) {
  try {
    const cookies = parseCookies(req);
    const token = unsignValue(cookies[SESSION_COOKIE]);
    if (!token) return res.status(401).json({ error: 'Please sign in first' });

    const session = await Session.findOne({ tokenHash: sha256(token), expiresAt: { $gt: new Date() } });
    if (!session) return res.status(401).json({ error: 'Session expired. Please sign in again' });

    const user = await User.findById(session.userId);
    if (!user || user.disabled) return res.status(401).json({ error: 'Account is not active' });

    req.sessionToken = token;
    req.session = session;
    req.user = user;
    next();
  } catch (e) {
    res.status(401).json({ error: 'Authentication failed' });
  }
}
function requireRole(...roles) {
  return (req, res, next) => {
    if (!req.user || !roles.includes(req.user.role)) return res.status(403).json({ error: 'You do not have permission for this action' });
    next();
  };
}
function canEditEntry(user, entry) {
  if (!user || !entry || entry.deletedAt) return false;
  if (user.role === 'admin') return true;
  const authorId = entry.createdBy?._id ? String(entry.createdBy._id) : String(entry.createdBy || '');
  return authorId === String(user._id);
}
function canDeleteEntry(user, entry) {
  if (!user || !entry) return false;
  if (user.role === 'admin') return true;
  const authorId = entry.createdBy?._id ? String(entry.createdBy._id) : String(entry.createdBy || '');
  return authorId === String(user._id);
}

// ---------- Entry serialization + JSON backup ----------
function legacyDescription(entry) {
  const e = typeof entry.toObject === 'function' ? entry.toObject() : entry;
  if (e.description) return e.description;
  const sections = [
    ['Symptom', e.symptom],
    ['Confirm', e.confirm],
    ['Root cause', e.rootCause],
    ['Fix', e.fix],
    ['Verify', e.verify],
    ['Prevent', e.prevent],
  ].filter(([, value]) => String(value || '').trim());
  return sections.map(([heading, value]) => `<h2>${heading}</h2><p>${String(value).replace(/\n/g, '<br>')}</p>`).join('');
}
function serializeEntry(entry, user = null) {
  const e = typeof entry.toObject === 'function' ? entry.toObject() : entry;
  const author = e.createdBy && typeof e.createdBy === 'object' ? publicUser(e.createdBy) : null;
  const description = legacyDescription(e);
  return {
    _id: String(e._id),
    title: e.title,
    tag: e.tag || null,
    description,
    descriptionText: plainTextFromHtml(description),
    status: e.status || (e.draft ? 'draft' : 'published'),
    draft: e.status === 'draft' || !!e.draft,
    createdBy: author || (e.createdBy ? { _id: String(e.createdBy), name: 'User', email: '', role: 'user' } : null),
    canEdit: user ? canEditEntry(user, e) : false,
    canDelete: user ? canDeleteEntry(user, e) : false,
    pinned: !!e.pinned,
    pinnedAt: e.pinnedAt,
    createdAt: e.createdAt,
    updatedAt: e.updatedAt,
    publishedAt: e.publishedAt,
    deletedAt: e.deletedAt || null,
    purgeAt: e.purgeAt || null,
  };
}
function imageIdsFromHtml(html) {
  const ids = new Set();
  for (const match of String(html || '').matchAll(/\/api\/images\/([a-f0-9]{24})/gi)) {
    if (ObjectId.isValid(match[1])) ids.add(match[1]);
  }
  return [...ids];
}
function imageIdsFromEntry(entry) {
  const e = typeof entry.toObject === 'function' ? entry.toObject() : entry;
  const ids = new Set(imageIdsFromHtml(legacyDescription(e)));
  if (e.imageId && ObjectId.isValid(e.imageId)) ids.add(String(e.imageId));
  return [...ids];
}
async function deleteImagesByIds(ids) {
  if (!bucket || !Array.isArray(ids)) return;
  for (const id of [...new Set(ids)]) {
    if (!ObjectId.isValid(id)) continue;
    // Images may be shared by active notes, retained notes, or profile avatars.
    if (await Entry.exists({ $or: [{ imageId: id }, { description: { $regex: '/api/images/' + id, $options: 'i' } }] }) ||
        await User.exists({ avatarUrl: '/api/images/' + id })) continue;
    try { await bucket.delete(new ObjectId(id)); } catch (e) { /* file already deleted */ }
  }
}
// Best-effort local JSON backup. Never let it fail an API request — it is a non-critical mirror.
async function syncEntriesJsonFile() {
  try {
    const entries = await Entry.find().sort({ updatedAt: -1 }).populate('createdBy', 'name email role avatarUrl').lean();
    const serialised = entries.map((entry) => serializeEntry(entry));
    await fs.mkdir(path.dirname(JSON_BACKUP_PATH), { recursive: true });
    await fs.writeFile(JSON_BACKUP_PATH, JSON.stringify(serialised, null, 2), 'utf8');
  } catch (e) {
    console.error('  syncEntriesJsonFile failed (non-fatal):', e.message);
  }
}

// ---------- Auth routes ----------
app.post('/api/auth/signup', async (req, res) => {
  try {
    const name = normalizeName(req.body.name);
    const email = normalizeEmail(req.body.email);
    const password = String(req.body.password || '');
    if (!name || name.length < 2) return res.status(400).json({ error: 'Name is required' });
    if (!/^\S+@\S+\.\S+$/.test(email)) return res.status(400).json({ error: 'Valid email is required' });
    if (password.length < 8) return res.status(400).json({ error: 'Password must be at least 8 characters' });

    const nameConflict = await User.findOne({ name: new RegExp(`^${escapeRegExp(name)}$`, 'i') });
    if (nameConflict) return res.status(409).json({ error: 'This name is already taken. Please choose a different name.' });

    let user = await User.findOne({ email });
    if (user && user.emailVerified) return res.status(409).json({ error: 'This email is already registered. Please sign in.' });
    if (!user) {
      user = await User.create({ name, email, passwordHash: await hashPassword(password), role: 'user', emailVerified: false, authProviders: ['password'] });
    } else {
      user.name = name;
      user.passwordHash = await hashPassword(password);
      if (!user.authProviders.includes('password')) user.authProviders.push('password');
      await user.save();
    }

    await createAndSendOtp(email);
    res.status(201).json({ message: 'Account created. Verify your email with OTP.', email });
  } catch (e) {
    console.error('Signup OTP email error:', e.message);
    res.status(400).json({ error: 'Could not create account' });
  }
});

app.post('/api/auth/verify-otp', async (req, res) => {
  try {
    const email = normalizeEmail(req.body.email);
    const otp = String(req.body.otp || '').trim();
    const record = await Otp.findOne({ email, purpose: 'verify-email', expiresAt: { $gt: new Date() } }).sort({ createdAt: -1 });
    if (!record) return res.status(400).json({ error: 'OTP expired. Please request a new OTP.' });
    if (record.attempts >= 5) return res.status(429).json({ error: 'Too many wrong attempts. Request a new OTP.' });

    const expected = sha256(`${email}:${otp}:${SESSION_SECRET}`);
    if (!safeCompare(expected, record.otpHash)) {
      record.attempts += 1;
      await record.save();
      return res.status(400).json({ error: 'Invalid OTP' });
    }

    const user = await User.findOneAndUpdate({ email }, { emailVerified: true, disabled: false, lastLoginAt: new Date() }, { new: true });
    if (!user) return res.status(404).json({ error: 'User not found' });
    await Otp.deleteMany({ email, purpose: 'verify-email' });
    await createSession(res, user._id);
    res.json({ user: publicUser(user) });
  } catch (e) {
    res.status(400).json({ error: 'Could not verify OTP' });
  }
});

app.post('/api/auth/resend-otp', async (req, res) => {
  try {
    const email = normalizeEmail(req.body.email);
    const user = await User.findOne({ email });
    if (!user) return res.status(404).json({ error: 'No account found for this email' });
    if (user.emailVerified) return res.status(400).json({ error: 'Email is already verified' });
    await createAndSendOtp(email);
    res.json({ message: 'OTP sent again' });
  } catch (e) {
    console.error('Resend OTP email error:', e.message);
    res.status(400).json({ error: 'Could not resend OTP' });
  }
});

app.post('/api/auth/signin', async (req, res) => {
  try {
    const email = normalizeEmail(req.body.email);
    const password = String(req.body.password || '');
    const user = await User.findOne({ email });
    if (!user || user.disabled) return res.status(401).json({ error: 'Invalid email or password' });
    if (!user.passwordHash) return res.status(400).json({ error: 'This account uses Google sign-in. Continue with Google.' });
    const ok = await verifyPassword(password, user.passwordHash);
    if (!ok) return res.status(401).json({ error: 'Invalid email or password' });
    if (!user.emailVerified) {
      await createAndSendOtp(email);
      return res.status(403).json({ error: 'Please verify your email first', email });
    }
    user.lastLoginAt = new Date();
    await user.save();
    await createSession(res, user._id);
    res.json({ user: publicUser(user) });
  } catch (e) {
    res.status(400).json({ error: 'Could not sign in' });
  }
});

app.post('/api/auth/logout', requireAuth, async (req, res) => {
  await Session.deleteOne({ _id: req.session._id });
  clearCookie(res, SESSION_COOKIE);
  res.json({ ok: true });
});

app.get('/api/auth/me', async (req, res) => {
  try {
    const cookies = parseCookies(req);
    const token = unsignValue(cookies[SESSION_COOKIE]);
    if (!token) return res.json({ user: null });
    const session = await Session.findOne({ tokenHash: sha256(token), expiresAt: { $gt: new Date() } });
    if (!session) return res.json({ user: null });
    const user = await User.findById(session.userId);
    if (!user || user.disabled) return res.json({ user: null });
    res.json({ user: publicUser(user) });
  } catch (e) {
    res.json({ user: null });
  }
});

app.get('/api/auth/google/start', (req, res) => {
  const clientId = process.env.GOOGLE_CLIENT_ID;
  const redirectUri = process.env.GOOGLE_REDIRECT_URI || `${PUBLIC_BASE_URL}/api/auth/google/callback`;
  if (!clientId) return res.status(500).send('GOOGLE_CLIENT_ID is missing in .env');
  const state = crypto.randomBytes(24).toString('hex');
  setSignedCookie(res, OAUTH_STATE_COOKIE, state, { maxAge: 10 * 60 * 1000 });
  const url = new URL('https://accounts.google.com/o/oauth2/v2/auth');
  url.searchParams.set('client_id', clientId);
  url.searchParams.set('redirect_uri', redirectUri);
  url.searchParams.set('response_type', 'code');
  url.searchParams.set('scope', 'openid email profile');
  url.searchParams.set('state', state);
  url.searchParams.set('prompt', 'select_account');
  res.redirect(url.toString());
});

app.get('/api/auth/google/callback', async (req, res) => {
  try {
    const cookies = parseCookies(req);
    const expectedState = unsignValue(cookies[OAUTH_STATE_COOKIE]);
    clearCookie(res, OAUTH_STATE_COOKIE);
    if (req.query.error) return res.redirect('/?auth_error=' + encodeURIComponent(req.query.error));
    if (!expectedState || expectedState !== req.query.state) return res.redirect('/?auth_error=state');
    if (!req.query.code) return res.redirect('/?auth_error=nocode');

    const clientId = process.env.GOOGLE_CLIENT_ID;
    const clientSecret = process.env.GOOGLE_CLIENT_SECRET;
    const redirectUri = process.env.GOOGLE_REDIRECT_URI || `${PUBLIC_BASE_URL}/api/auth/google/callback`;
    if (!clientId || !clientSecret) return res.status(500).send('Google OAuth env variables are missing');

    const tokenRes = await fetch('https://oauth2.googleapis.com/token', {
      method: 'POST',
      headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
      body: new URLSearchParams({ code: String(req.query.code), client_id: clientId, client_secret: clientSecret, redirect_uri: redirectUri, grant_type: 'authorization_code' }),
    });
    if (!tokenRes.ok) { const errText = await tokenRes.text(); throw new Error('Token exchange failed: ' + errText.slice(0, 300)); }
    const tokens = await tokenRes.json();

    const userInfoRes = await fetch('https://www.googleapis.com/oauth2/v3/userinfo', { headers: { Authorization: `Bearer ${tokens.access_token}` } });
    if (!userInfoRes.ok) throw new Error('Could not load Google profile');
    const profile = await userInfoRes.json();
    const email = normalizeEmail(profile.email);
    if (!email) return res.status(400).send('Google profile did not include an email');

    let user = await User.findOne({ $or: [{ googleId: String(profile.sub || '') }, { email }] });
    if (!user) {
      user = await User.create({
        name: normalizeName(profile.name) || email.split('@')[0],
        email,
        googleId: String(profile.sub || ''),
        avatarUrl: profile.picture || '',
        emailVerified: true,
        role: 'user',
        authProviders: ['google'],
        lastLoginAt: new Date(),
      });
    } else {
      user.googleId = user.googleId || String(profile.sub || '');
      user.avatarUrl = profile.picture || user.avatarUrl;
      user.emailVerified = true;
      user.lastLoginAt = new Date();
      if (!user.authProviders.includes('google')) user.authProviders.push('google');
      await user.save();
    }
    await createSession(res, user._id);
    res.redirect('/');
  } catch (e) {
    console.error('Google OAuth error:', e.message);
    res.redirect('/?auth_error=google');
  }
});

// ---------- Forgot password ----------
app.post('/api/auth/forgot-password', async (req, res) => {
  try {
    const email = normalizeEmail(req.body.email);
    if (!email) return res.status(400).json({ error: 'Email is required' });
    const user = await User.findOne({ email });
    // Always respond OK to prevent user enumeration
    if (!user || !user.emailVerified) return res.json({ ok: true });
    await Otp.deleteMany({ email, purpose: 'reset-password' });
    const otp = String(Math.floor(100000 + Math.random() * 900000));
    await Otp.create({ email, otpHash: sha256(otp), expiresAt: nowPlusMs(OTP_MINUTES * 60 * 1000), purpose: 'reset-password' });
    await sendOtpEmail(email, otp, 'Password Reset');
    res.json({ ok: true });
  } catch (e) {
    res.status(500).json({ error: 'Could not send reset email' });
  }
});

app.post('/api/auth/reset-password', async (req, res) => {
  try {
    const email = normalizeEmail(req.body.email);
    const otp = String(req.body.otp || '').trim();
    const password = String(req.body.password || '');
    if (!email || !otp || password.length < 8) return res.status(400).json({ error: 'Email, OTP, and new password (min 8 chars) are required' });
    const record = await Otp.findOne({ email, purpose: 'reset-password', expiresAt: { $gt: new Date() } });
    if (!record) return res.status(400).json({ error: 'OTP expired. Please request a new one.' });
    record.attempts += 1;
    if (record.attempts > 5) { await record.deleteOne(); return res.status(429).json({ error: 'Too many attempts. Request a new OTP.' }); }
    if (!safeCompare(sha256(otp), record.otpHash)) { await record.save(); return res.status(400).json({ error: 'Incorrect OTP' }); }
    const user = await User.findOne({ email });
    if (!user) return res.status(400).json({ error: 'User not found' });
    user.passwordHash = await hashPassword(password);
    await user.save();
    await record.deleteOne();
    res.json({ ok: true });
  } catch (e) {
    res.status(500).json({ error: 'Could not reset password' });
  }
});

// ---------- Profile routes ----------
app.get('/api/profile', requireAuth, async (req, res) => {
  try {
    const user = await User.findById(req.user._id);
    res.json({ user: publicUser(user) });
  } catch (e) {
    res.status(500).json({ error: 'Could not load profile' });
  }
});

app.put('/api/profile', requireAuth, async (req, res) => {
  try {
    const user = await User.findById(req.user._id);
    const bio = String(req.body.bio || '').trim().slice(0, 400);
    if (req.body.name !== undefined) {
      const newName = String(req.body.name).trim().slice(0, 100);
      if (!newName) return res.status(400).json({ error: 'Name cannot be empty' });
      if (newName !== user.name) {
        const exists = await User.findOne({ name: newName, _id: { $ne: user._id } });
        if (exists) return res.status(409).json({ error: 'That name is already taken' });
        user.name = newName;
      }
    }
    if (req.body.avatarUrl !== undefined) {
      // Accept base64 image and store it as GridFS file
      const data = String(req.body.avatarUrl || '');
      if (data.startsWith('data:image/')) {
        const match = /^data:(image\/.+?);base64,(.*)$/.exec(data);
        if (match && bucket) {
          const buffer = Buffer.from(match[2], 'base64');
          if (buffer.length <= 4 * 1024 * 1024) {
            const stream = bucket.openUploadStream('avatar-' + user._id, { metadata: { contentType: match[1] } });
            await new Promise((resolve, reject) => { stream.on('finish', resolve); stream.on('error', reject); stream.end(buffer); });
            user.avatarUrl = `/api/images/${stream.id}`;
          }
        }
      }
    }
    user.bio = bio;
    await user.save();
    res.json({ user: publicUser(user) });
  } catch (e) {
    res.status(500).json({ error: 'Could not update profile' });
  }
});

// ---------- Bookmark routes ----------
app.post('/api/bookmarks/:id', requireAuth, async (req, res) => {
  try {
    const user = await User.findById(req.user._id);
    const entryId = req.params.id;
    if (!mongoose.Types.ObjectId.isValid(entryId)) return res.status(400).json({ error: 'Invalid entry id' });
    const visible = await Entry.exists({ _id: entryId, deletedAt: null, $or: [{ status: 'published' }, { createdBy: req.user._id }] });
    if (!visible) return res.status(404).json({ error: 'Note not found' });
    const idx = user.bookmarks.findIndex(b => String(b) === entryId);
    if (idx === -1) user.bookmarks.push(entryId);
    else user.bookmarks.splice(idx, 1);
    await user.save();
    res.json({ bookmarks: user.bookmarks.map(String), bookmarked: idx === -1 });
  } catch (e) {
    res.status(500).json({ error: 'Could not toggle bookmark' });
  }
});

app.get('/api/bookmarks', requireAuth, async (req, res) => {
  try {
    const user = await User.findById(req.user._id).populate({ path: 'bookmarks', match: { deletedAt: null, $or: [{ status: 'published' }, { createdBy: req.user._id }] } });
    const entries = (user.bookmarks || []).filter(Boolean);
    res.json(entries.map(e => serializeEntry(e, req.user)));
  } catch (e) {
    res.status(500).json({ error: 'Could not load bookmarks' });
  }
});

// ---------- Category routes ----------
app.get('/api/categories', requireAuth, async (req, res) => {
  try {
    const categories = await Category.find({ deleting: { $ne: true } }).sort({ name: 1 });
    res.json(categories);
  } catch (e) {
    res.status(500).json({ error: 'Could not load categories' });
  }
});

app.post('/api/categories', requireAuth, async (req, res) => {
  try {
    const name = normalizeCategoryName(req.body.name);
    if (!name) return res.status(400).json({ error: 'Category name is required' });
    if (name.length > 40) return res.status(400).json({ error: 'Category name must be 40 characters or less' });
    const existing = await Category.findOne({ name: new RegExp(`^${escapeRegExp(name)}$`, 'i') });
    if (existing?.deleting) return res.status(409).json({ error: 'This category is being deleted. Please try again later.' });
    if (existing) return res.status(200).json(existing);
    const color = /^#[0-9A-F]{6}$/i.test(req.body.color || '') ? req.body.color : categoryColorByName(name);
    const category = await Category.create({ name, color });
    res.status(201).json(category);
  } catch (e) {
    res.status(400).json({ error: 'Could not create category' });
  }
});

function categoryTagQuery(name) {
  return { tag: new RegExp(`^${escapeRegExp(name)}$`, 'i') };
}
function isSystemCategory(name) {
  return CATEGORY_SEED.some(category => category.name.toLowerCase() === normalizeCategoryName(name).toLowerCase());
}
async function resolveNoteCategory(value) {
  const name = normalizeCategoryName(value);
  if (!name) return null;
  const category = await Category.findOne({ name: new RegExp(`^${escapeRegExp(name)}$`, 'i'), deleting: { $ne: true } });
  if (!category) {
    const error = new Error('This category is no longer available. Select another category or Uncategorized.');
    error.categoryError = true;
    throw error;
  }
  return category;
}
// A delete may start after a note's initial validation. Recheck after saving so
// concurrent saves cannot leave an association to a removed category.
async function reconcileNoteCategory(entry, category) {
  if (category && !await Category.exists({ _id: category._id, deleting: { $ne: true } })) {
    await Entry.updateOne({ _id: entry._id, tag: category.name }, { $set: { tag: null } });
  }
}
app.get('/api/categories/manage', requireAuth, requireRole('admin'), async (req, res) => {
  try {
    const categories = await Category.find().sort({ name: 1 }).lean();
    res.json(categories.map(category => ({ ...category, isSystem: isSystemCategory(category.name) })));
  } catch (e) {
    res.status(500).json({ error: 'Could not load category management. Please try again.' });
  }
});
app.get('/api/categories/:id/usage', requireAuth, requireRole('admin'), async (req, res) => {
  try {
    if (!mongoose.Types.ObjectId.isValid(req.params.id)) return res.status(400).json({ error: 'Invalid category id' });
    const category = await Category.findById(req.params.id);
    if (!category) return res.status(404).json({ error: 'Category no longer exists' });
    res.json({ noteCount: await Entry.countDocuments(categoryTagQuery(category.name)) });
  } catch (e) {
    res.status(500).json({ error: 'Could not check category usage. Please try again.' });
  }
});
app.delete('/api/categories/:id', requireAuth, requireRole('admin'), async (req, res) => {
  try {
    if (!mongoose.Types.ObjectId.isValid(req.params.id)) return res.status(400).json({ error: 'Invalid category id' });
    const category = await Category.findById(req.params.id);
    if (!category) return res.status(404).json({ error: 'Category no longer exists' });
    if (isSystemCategory(category.name)) return res.status(403).json({ error: 'System categories cannot be deleted' });
    const noteCount = await Entry.countDocuments(categoryTagQuery(category.name));
    if (req.body?.confirmed !== true || req.body.noteCount !== noteCount) {
      return res.status(409).json({ error: 'Category usage changed. Review the current note count and confirm again.', noteCount });
    }
    // Mark first, detach every association (including drafts and Bin), then remove.
    // A failed cleanup can be retried from Manage Categories without losing notes.
    await Category.updateOne({ _id: category._id }, { $set: { deleting: true } });
    await Entry.updateMany(categoryTagQuery(category.name), { $set: { tag: null } });
    await Category.deleteOne({ _id: category._id });
    await syncEntriesJsonFile();
    res.json({ ok: true, noteCount });
  } catch (e) {
    res.status(500).json({ error: 'Could not finish deleting the category. Your notes are safe. Please retry from Manage Categories.' });
  }
});

// Returns distinct authors of published notes (for gallery filter)
app.get('/api/authors', requireAuth, async (req, res) => {
  try {
    const entries = await Entry.find({ status: 'published', deletedAt: null }).sort({ pinned: -1, pinnedAt: -1, updatedAt: -1 }).populate('createdBy', 'name _id').lean();
    const seen = new Map();
    entries.forEach(e => { if (e.createdBy) seen.set(String(e.createdBy._id), e.createdBy.name); });
    res.json([...seen.entries()].map(([_id, name]) => ({ _id, name })));
  } catch (e) {
    res.status(500).json({ error: 'Could not load authors' });
  }
});

// ---------- Entry routes ----------
// Gallery: published notes only — drafts are private and never shown here.
app.get('/api/entries', requireAuth, async (req, res) => {
  try {
    const entries = await Entry.find({ status: 'published', deletedAt: null }).sort({ pinned: -1, pinnedAt: -1, updatedAt: -1 }).populate('createdBy', 'name email role avatarUrl');
    res.json(entries.map((entry) => serializeEntry(entry, req.user)));
  } catch (e) {
    res.status(500).json({ error: 'Could not load notes' });
  }
});

// Drafts: only the current user's own drafts — fully private to the creator.
app.get('/api/drafts', requireAuth, async (req, res) => {
  try {
    const entries = await Entry.find({ status: 'draft', createdBy: req.user._id, deletedAt: null }).sort({ updatedAt: -1 }).populate('createdBy', 'name email role avatarUrl');
    res.json(entries.map((entry) => serializeEntry(entry, req.user)));
  } catch (e) {
    res.status(500).json({ error: 'Could not load drafts' });
  }
});

// Owners see their own bin; admins also see published notes and legacy notes.
function binAccess(user) {
  return user.role === 'admin'
    ? { $or: [{ createdBy: user._id }, { status: 'published' }, { createdBy: null }] }
    : { createdBy: user._id };
}
app.get('/api/bin', requireAuth, async (req, res) => {
  try {
    const entries = await Entry.find({ ...binAccess(req.user), deletedAt: { $ne: null }, purgeAt: { $gt: new Date() } })
      .sort({ deletedAt: -1 }).populate('createdBy', 'name email role avatarUrl');
    res.json(entries.map(entry => serializeEntry(entry, req.user)));
  } catch (e) {
    res.status(500).json({ error: 'Could not load bin' });
  }
});
app.post('/api/bin/:id/restore', requireAuth, async (req, res) => {
  try {
    if (!mongoose.Types.ObjectId.isValid(req.params.id)) return res.status(400).json({ error: 'Invalid note id' });
    // Atomic condition prevents restoring an expired note or racing the cleanup worker.
    const entry = await Entry.findOneAndUpdate({ _id: req.params.id, ...binAccess(req.user), deletedAt: { $ne: null }, purgeAt: { $gt: new Date() } },
      { $set: { deletedAt: null, purgeAt: null } }, { new: true });
    if (!entry) return res.status(404).json({ error: 'Note not found or retention period expired' });
    await syncEntriesJsonFile();
    res.json({ ok: true });
  } catch (e) {
    res.status(500).json({ error: 'Could not restore note' });
  }
});

let binCleanupRunning = false;
async function purgeExpiredBin() {
  if (binCleanupRunning) return;
  binCleanupRunning = true;
  let changed = false;
  try {
    // Conditional deletion is safe across multiple server processes and concurrent restores.
    while (true) {
      const entry = await Entry.findOneAndDelete({ deletedAt: { $ne: null }, purgeAt: { $lte: new Date() } });
      if (!entry) break;
      changed = true;
      await User.updateMany({ bookmarks: entry._id }, { $pull: { bookmarks: entry._id } });
      await deleteImagesByIds(imageIdsFromEntry(entry));
    }
  } catch (e) {
    console.error('  Bin cleanup failed:', e.message);
  } finally {
    if (changed) await syncEntriesJsonFile();
    binCleanupRunning = false;
  }
}

app.get('/api/entries/export/json', requireAuth, requireRole('admin'), async (req, res) => {
  try {
    await syncEntriesJsonFile();
    res.download(JSON_BACKUP_PATH, 'entries.json');
  } catch (e) {
    res.status(500).json({ error: 'Could not export entries JSON' });
  }
});

app.post('/api/entries', requireAuth, async (req, res) => {
  try {
    const title = normalizeName(req.body.title);
    const category = await resolveNoteCategory(req.body.tag === undefined ? 'General' : req.body.tag);
    const tag = category?.name || null;
    const description = stripDangerousHtml(req.body.description);
    const status = req.body.status === 'draft' ? 'draft' : 'published';
    if (!title) return res.status(400).json({ error: 'Title is required' });
    if (!plainTextFromHtml(description) && !/<img\b/i.test(description)) return res.status(400).json({ error: 'Description is required' });

    const entry = await Entry.create({
      title,
      tag,
      description,
      status,
      draft: status === 'draft',
      createdBy: req.user._id,
      publishedAt: status === 'published' ? new Date() : null,
    });
    await reconcileNoteCategory(entry, category);
    await syncEntriesJsonFile();
    const full = await Entry.findById(entry._id).populate('createdBy', 'name email role avatarUrl');
    res.status(201).json(serializeEntry(full, req.user));
  } catch (e) {
    if (e.categoryError) return res.status(409).json({ error: e.message });
    console.error('  POST /api/entries failed:', e.message);
    res.status(400).json({ error: 'Could not create note' });
  }
});

app.put('/api/entries/:id', requireAuth, async (req, res) => {
  try {
    const existing = await Entry.findById(req.params.id);
    if (!existing || existing.deletedAt) return res.status(404).json({ error: 'Note not found' });
    if (!canEditEntry(req.user, existing)) return res.status(403).json({ error: 'You do not have permission to edit this note' });

    const oldImageIds = imageIdsFromEntry(existing);
    const title = normalizeName(req.body.title);
    const category = await resolveNoteCategory(req.body.tag === undefined ? existing.tag : req.body.tag);
    const tag = category?.name || null;
    const description = stripDangerousHtml(req.body.description);
    // Once published, can never revert to draft
    const nextStatus = existing.status === 'published' ? 'published' : (req.body.status === 'draft' ? 'draft' : 'published');
    if (!title) return res.status(400).json({ error: 'Title is required' });
    if (!plainTextFromHtml(description) && !/<img\b/i.test(description)) return res.status(400).json({ error: 'Description is required' });

    existing.title = title;
    existing.tag = tag;
    existing.description = description;
    existing.status = nextStatus;
    existing.draft = nextStatus === 'draft';
    if (nextStatus === 'published' && !existing.publishedAt) existing.publishedAt = new Date();
    await existing.save();
    await reconcileNoteCategory(existing, category);

    const newImageIds = imageIdsFromEntry(existing);
    await deleteImagesByIds(oldImageIds.filter((id) => !newImageIds.includes(id)));
    await syncEntriesJsonFile();
    const full = await Entry.findById(existing._id).populate('createdBy', 'name email role avatarUrl');
    res.json(serializeEntry(full, req.user));
  } catch (e) {
    if (e.categoryError) return res.status(409).json({ error: e.message });
    console.error('  PUT /api/entries failed:', e.message);
    res.status(400).json({ error: 'Could not update note' });
  }
});

app.delete('/api/entries/:id', requireAuth, async (req, res) => {
  try {
    const entry = await Entry.findById(req.params.id);
    if (!entry || entry.deletedAt) return res.status(404).json({ error: 'Note not found' });
    if (!canDeleteEntry(req.user, entry)) return res.status(403).json({ error: 'You do not have permission to delete this note' });
    const deletedAt = new Date();
    await Entry.updateOne({ _id: entry._id, deletedAt: null }, { $set: { deletedAt, purgeAt: new Date(deletedAt.getTime() + BIN_RETENTION_MS) } });
    await syncEntriesJsonFile();
    res.json({ ok: true });
  } catch (e) {
    res.status(400).json({ error: 'Could not delete note' });
  }
});

app.post('/api/entries/:id/pin', requireAuth, async (req, res) => {
  try {
    const entry = await Entry.findById(req.params.id);
    if (!entry || entry.deletedAt) return res.status(404).json({ error: 'Note not found' });
    if (req.user.role !== 'admin' && String(entry.createdBy) !== String(req.user._id)) {
      return res.status(403).json({ error: 'You cannot pin this note' });
    }
    entry.pinned = !entry.pinned;
    entry.pinnedAt = entry.pinned ? new Date() : null;
    await entry.save();
    const full = await Entry.findById(entry._id).populate('createdBy', 'name email role avatarUrl');
    res.json(serializeEntry(full, req.user));
  } catch (e) {
    res.status(500).json({ error: 'Could not toggle pin' });
  }
});

// ---------- Image routes ----------
app.post('/api/images', requireAuth, async (req, res) => {
  try {
    const { data, filename } = req.body;
    const match = /^data:(image\/.+?);base64,(.*)$/.exec(data || '');
    if (!match) return res.status(400).json({ error: 'Invalid image data' });
    const contentType = match[1];
    const buffer = Buffer.from(match[2], 'base64');
    if (buffer.length > 25 * 1024 * 1024) return res.status(413).json({ error: 'Image is too large. Keep it under 25MB.' });

    const uploadStream = bucket.openUploadStream(filename || 'playbook-image', {
      metadata: { contentType, uploadedBy: String(req.user._id) },
    });
    uploadStream.on('error', () => res.status(500).json({ error: 'Upload failed' }));
    uploadStream.on('finish', () => res.status(201).json({ fileId: uploadStream.id.toString(), url: `/api/images/${uploadStream.id.toString()}` }));
    uploadStream.end(buffer);
  } catch (e) {
    res.status(500).json({ error: 'Upload failed' });
  }
});

app.get('/api/images/:id', async (req, res) => {
  try {
    if (!ObjectId.isValid(req.params.id)) return res.status(400).end();
    const _id = new ObjectId(req.params.id);
    const files = await bucket.find({ _id }).toArray();
    if (!files.length) return res.status(404).end();
    res.set('Content-Type', files[0].metadata?.contentType || 'application/octet-stream');
    res.set('Cache-Control', 'public, max-age=86400');
    bucket.openDownloadStream(_id).on('error', () => res.status(404).end()).pipe(res);
  } catch (e) {
    res.status(500).end();
  }
});

// ---------- Admin routes ----------
app.get('/api/admin/users', requireAuth, requireRole('admin'), async (req, res) => {
  const users = await User.find().sort({ createdAt: -1 }).lean();
  const counts = await Entry.aggregate([{ $match: { deletedAt: null } }, { $group: { _id: '$createdBy', count: { $sum: 1 } } }]);
  const countMap = new Map(counts.map((row) => [String(row._id), row.count]));
  res.json(users.map((u) => ({ ...publicUser(u), noteCount: countMap.get(String(u._id)) || 0 })));
});

app.get('/api/admin/users/:id', requireAuth, requireRole('admin'), async (req, res) => {
  const user = await User.findById(req.params.id).lean();
  if (!user) return res.status(404).json({ error: 'User not found' });
  // Drafts are private to their creator — only show this user's drafts to the admin if it's their own account.
  const isSelf = String(user._id) === String(req.user._id);
  const noteQuery = isSelf ? { createdBy: user._id } : { createdBy: user._id, status: 'published' };
  const notes = await Entry.find({ ...noteQuery, deletedAt: null }).sort({ updatedAt: -1 }).populate('createdBy', 'name email role avatarUrl');
  res.json({ user: publicUser(user), notes: notes.map((entry) => serializeEntry(entry, req.user)) });
});

app.post('/api/admin/users', requireAuth, requireRole('admin'), async (req, res) => {
  try {
    const name = normalizeName(req.body.name);
    const email = normalizeEmail(req.body.email);
    const role = ['user', 'admin'].includes(req.body.role) ? req.body.role : 'user';
    const password = String(req.body.password || crypto.randomBytes(8).toString('base64url'));
    if (!name || !/^\S+@\S+\.\S+$/.test(email)) return res.status(400).json({ error: 'Name and valid email are required' });
    if (await User.findOne({ email })) return res.status(409).json({ error: 'User already exists' });
    if (await User.findOne({ name: new RegExp(`^${escapeRegExp(name)}$`, 'i') })) return res.status(409).json({ error: 'This name is already taken. Choose a different name.' });
    const user = await User.create({ name, email, role, passwordHash: await hashPassword(password), emailVerified: true, authProviders: ['password'] });
    res.status(201).json({ user: publicUser(user), temporaryPassword: req.body.password ? undefined : password });
  } catch (e) {
    res.status(400).json({ error: 'Could not create user' });
  }
});

app.patch('/api/admin/users/:id', requireAuth, requireRole('admin'), async (req, res) => {
  const patch = {};
  const target = await User.findById(req.params.id);
  if (!target) return res.status(404).json({ error: 'User not found' });
  const isSelf = String(target._id) === String(req.user._id);
  if (isSelf && (req.body.role || req.body.disabled === true)) {
    return res.status(400).json({ error: 'You cannot change your own admin role or disable your own account' });
  }
  if (['user', 'admin'].includes(req.body.role)) patch.role = req.body.role;
  if (typeof req.body.disabled === 'boolean') patch.disabled = req.body.disabled;
  const user = await User.findByIdAndUpdate(req.params.id, patch, { new: true });
  res.json({ user: publicUser(user) });
});

// ---------- First-run seed ----------
const CATEGORY_SEED = [
  { name: 'Meta', color: '#3B6FE0' },
  { name: 'Google', color: '#E0922F' },
  { name: 'CTWA', color: '#1FA855' },
  { name: 'Pixel-CAPI', color: '#7C5CE0' },
  { name: 'Audience', color: '#0E9384' },
  { name: 'Creative', color: '#D6477B' },
  { name: 'Billing', color: '#64748B' },
  { name: 'General', color: '#0E8C7E' },
];
async function seedCategories() {
  for (const category of CATEGORY_SEED) {
    await Category.updateOne({ name: category.name }, { $setOnInsert: category }, { upsert: true });
  }
}
async function ensureAdminUser() {
  if (!process.env.ADMIN_EMAIL || !process.env.ADMIN_PASSWORD) {
    const adminCount = await User.countDocuments({ role: 'admin' });
    if (adminCount === 0) console.log('  No admin user found. Set ADMIN_EMAIL and ADMIN_PASSWORD in .env, then restart once.');
    return;
  }
  const email = normalizeEmail(process.env.ADMIN_EMAIL);
  const existing = await User.findOne({ email });
  if (existing) {
    if (existing.role !== 'admin') { existing.role = 'admin'; await existing.save(); }
    return;
  }
  await User.create({
    name: process.env.ADMIN_NAME || 'Interscale Admin',
    email,
    passwordHash: await hashPassword(process.env.ADMIN_PASSWORD),
    emailVerified: true,
    role: 'admin',
    authProviders: ['password'],
  });
  console.log(`  Created admin user: ${email}`);
}
async function ensureCategoriesForExistingEntries() {
  const tags = await Entry.distinct('tag');
  for (const tag of tags.filter(Boolean)) {
    const name = normalizeCategoryName(tag);
    await Category.updateOne({ name: new RegExp(`^${escapeRegExp(name)}$`, 'i') }, { $setOnInsert: { name, color: categoryColorByName(name) } }, { upsert: true });
  }
}

// ---------- Edge-TTS (Microsoft online neural voices — free, no API key) ----------
// A small curated set of natural neural voices. The frontend uses a single fixed voice,
// but this list is exposed in case a picker is added later.
const EDGE_VOICES = [
  { id: 'en-IN-NeerjaNeural', name: 'Neerja (Indian English, female)' },
  { id: 'en-IN-PrabhatNeural', name: 'Prabhat (Indian English, male)' },
  { id: 'en-US-AriaNeural', name: 'Aria (US English, female)' },
  { id: 'en-US-GuyNeural', name: 'Guy (US English, male)' },
  { id: 'en-GB-SoniaNeural', name: 'Sonia (British English, female)' },
];
const DEFAULT_EDGE_VOICE = process.env.TTS_VOICE || 'en-IN-NeerjaNeural';
const ALLOWED_EDGE_VOICES = new Set(EDGE_VOICES.map(v => v.id));

function edgeTtsToBuffer(text, voice) {
  return new Promise(async (resolve, reject) => {
    const timer = setTimeout(() => reject(new Error('TTS timed out')), 30000);
    try {
      const tts = new MsEdgeTTS();
      await tts.setMetadata(voice, OUTPUT_FORMAT.AUDIO_24KHZ_48KBITRATE_MONO_MP3);
      const { audioStream } = tts.toStream(text);
      const chunks = [];
      audioStream.on('data', (c) => chunks.push(c));
      audioStream.on('end', () => { clearTimeout(timer); try { tts.close(); } catch (e) {} resolve(Buffer.concat(chunks)); });
      audioStream.on('error', (e) => { clearTimeout(timer); reject(e); });
    } catch (e) { clearTimeout(timer); reject(e); }
  });
}

app.get('/api/tts/voices', requireAuth, (req, res) => {
  res.json({ voices: EDGE_VOICES, default: DEFAULT_EDGE_VOICE });
});

app.post('/api/tts/speak', requireAuth, async (req, res) => {
  try {
    const text = String(req.body.text || '').trim().slice(0, 8000);
    let voice = String(req.body.voiceId || DEFAULT_EDGE_VOICE);
    if (!ALLOWED_EDGE_VOICES.has(voice)) voice = DEFAULT_EDGE_VOICE;
    if (!text) return res.status(400).json({ error: 'No text provided' });
    const buf = await edgeTtsToBuffer(text, voice);
    if (!buf || !buf.length) return res.status(502).json({ error: 'No audio generated' });
    res.setHeader('Content-Type', 'audio/mpeg');
    res.setHeader('Cache-Control', 'no-store');
    res.send(buf);
  } catch (e) {
    console.error('  Edge-TTS failed:', e.message);
    res.status(500).json({ error: 'Could not generate audio' });
  }
});

// SPA fallback: serve index.html for client-side routes (e.g. /bookmarks, /note/:id)
// so a refresh/direct-link doesn't 404. API and static files are handled above.
app.use((req, res) => {
  if (req.method === 'GET' && !req.path.startsWith('/api/')) {
    return res.sendFile(path.join(__dirname, 'public', 'index.html'));
  }
  res.status(404).json({ error: 'Not found' });
});

mongoose.connect(MONGODB_URI)
  .then(async () => {
    console.log('  Connected to MongoDB.');
    bucket = new GridFSBucket(mongoose.connection.db, { bucketName: 'images' });
    await seedCategories();
    await ensureAdminUser();
    await purgeExpiredBin();
    setInterval(purgeExpiredBin, 60 * 1000).unref();
    await ensureCategoriesForExistingEntries();
    await syncEntriesJsonFile();
    app.listen(PORT, () => console.log(`  Interscale Playbook running on http://localhost:${PORT}\n`));
  })
  .catch((err) => {
    console.error('  MongoDB connection failed:', err.message);
    process.exit(1);
  });
