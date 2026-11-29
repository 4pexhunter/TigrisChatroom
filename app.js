import { initializeApp } from "https://www.gstatic.com/firebasejs/10.14.1/firebase-app.js";
import { getAuth, signInAnonymously } from "https://www.gstatic.com/firebasejs/10.14.1/firebase-auth.js";
import {
  getFirestore, collection, doc, getDoc, setDoc, updateDoc, getDocs, deleteDoc, writeBatch,
  query, where, orderBy, limit, onSnapshot, serverTimestamp
} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-firestore.js";

// Public Firebase web config (identifiers, not secrets). Firestore rules protect the data.
const firebaseConfig = {
  apiKey: "AIzaSyBOQIkeaXQYWcS6uvHakOYuDt_t2SunOK4",
  authDomain: "tigris-52040.firebaseapp.com",
  projectId: "tigris-52040",
  storageBucket: "tigris-52040.firebasestorage.app",
  messagingSenderId: "429117504712",
  appId: "1:429117504712:web:651b502e37864a229df9fd"
};

const app = initializeApp(firebaseConfig);
const auth = getAuth(app);
const db = getFirestore(app);

const MIN_KEY = 10;
const DEFAULT_TTL_HOURS = 72;                     // messages disappear after this many hours (the creator can change it)
const TTL_CHOICES = [1, 24, 72];
const CONTACT = "";                               // put your email for abuse reports here, for example "abuse@yourdomain.com"
const REPORT_TTL_MS = 30 * 24 * 60 * 60 * 1000;   // reports clean themselves up after 30 days
const REASONS = ["spam", "abuse", "illegal", "other"];
const roomRef = (id) => doc(db, "rooms", id);
const msgsRef = (id) => collection(db, "rooms", id, "messages");
const membersRef = (id) => collection(db, "rooms", id, "members");
const bansRef = (id) => collection(db, "rooms", id, "bans");

const $ = (id) => document.getElementById(id);
const logEl = $("log"), noteEl = $("note"), meEl = $("me"), msgEl = $("msg"), composer = $("composer");
const enc = new TextEncoder();
const dec = new TextDecoder();

let myUid = null;
let room = null;      // { id, key, cryptoKey, ownerUid, unsub, first, rows, banned, lastDocs }
let mode = "chat";    // chat | new | join | delete | report
let pendingReport = null;
let selected = null;  // { id, uid, label, text } : the message you tapped
let busy = false;
let lastSend = 0;
let renderToken = 0;

/* ---------- small helpers ---------- */

function note(text, isError = false) {
  noteEl.textContent = text;
  noteEl.classList.toggle("error", isError);
}

function toB64(buf) {
  let s = "";
  new Uint8Array(buf).forEach((b) => { s += String.fromCharCode(b); });
  return btoa(s);
}
function fromB64(str) {
  return Uint8Array.from(atob(str), (c) => c.charCodeAt(0));
}

// The visible name comes from the user id, so it cannot be faked.
function labelFor(uid) {
  let h = 2166136261;
  for (let i = 0; i < uid.length; i++) {
    h ^= uid.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return "Anonymous" + ((h % 9000) + 1000);
}

// "@Anonymous1234", "Anonymous1234" or "1234"  ->  "Anonymous1234" (or null)
function parseLabelArg(arg) {
  const digits = (arg || "").replace(/^@/, "").replace(/^anonymous/i, "");
  return /^\d{4}$/.test(digits) ? "Anonymous" + digits : null;
}

function fmtTime(ts) {
  if (!ts || typeof ts.toDate !== "function") return "";
  const d = ts.toDate();
  const hm = String(d.getHours()).padStart(2, "0") + ":" + String(d.getMinutes()).padStart(2, "0");
  if (d.toDateString() === new Date().toDateString()) return hm;
  return String(d.getMonth() + 1).padStart(2, "0") + "/" + String(d.getDate()).padStart(2, "0") + " " + hm;
}

// Random room keys: 20 characters from 31 look-alike-free symbols (about 99 bits), shown as 5 groups of 4.
const KEY_ALPHABET = "abcdefghjkmnpqrstuvwxyz23456789";
function generateKey() {
  const out = [];
  const buf = new Uint8Array(64);
  while (out.length < 20) {
    crypto.getRandomValues(buf);
    for (const b of buf) {
      if (b < 248 && out.length < 20) out.push(KEY_ALPHABET[b % 31]); // 248 = 31 * 8, so no modulo bias
    }
  }
  return out.join("").match(/.{4}/g).join("-");
}

function rulesLines() {
  const lines = [
    "rules of this site:",
    "- no harassment, threats, hate or illegal content. no spam.",
    "- messages are encrypted in your browser. the site owner cannot read them.",
    "- messages disappear after the time the room creator sets (72 hours by default).",
    "- room creators can ban people from their room.",
    "- /report sends one message you choose, unencrypted, to the site owner. rooms reported for abuse may be deleted.",
    "- nobody can promise total anonymity. use the site at your own risk."
  ];
  if (CONTACT) lines.push("contact: " + CONTACT);
  return lines;
}

function addLine(text, cls) {
  const el = document.createElement("div");
  el.className = "line" + (cls ? " " + cls : "");
  el.textContent = text; // textContent only, never innerHTML
  logEl.appendChild(el);
}

/* ---------- crypto ---------- */
// One PBKDF2 run turns the room key into 64 bytes:
//   first 32 bytes  -> AES-GCM key (never leaves the browser)
//   last 32 bytes   -> room id (a one-way fingerprint, so the database never sees the key or a room name)

async function deriveRoom(pass) {
  const base = await crypto.subtle.importKey("raw", enc.encode(pass), "PBKDF2", false, ["deriveBits"]);
  const bits = new Uint8Array(await crypto.subtle.deriveBits(
    { name: "PBKDF2", salt: enc.encode("tigris-rooms-v2"), iterations: 250000, hash: "SHA-256" },
    base,
    512
  ));
  const cryptoKey = await crypto.subtle.importKey("raw", bits.slice(0, 32), "AES-GCM", false, ["encrypt", "decrypt"]);
  const id = Array.from(bits.slice(32, 64), (b) => b.toString(16).padStart(2, "0")).join("");
  return { id, cryptoKey };
}

async function encryptText(text, uid, cryptoKey) {
  const iv = crypto.getRandomValues(new Uint8Array(12));
  const ct = await crypto.subtle.encrypt(
    { name: "AES-GCM", iv, additionalData: enc.encode(uid) },
    cryptoKey,
    enc.encode(text)
  );
  return { ct: toB64(ct), iv: toB64(iv) };
}

async function decryptDoc(d, cryptoKey) {
  try {
    const pt = await crypto.subtle.decrypt(
      { name: "AES-GCM", iv: fromB64(d.iv), additionalData: enc.encode(d.uid) },
      cryptoKey,
      fromB64(d.ct)
    );
    return dec.decode(pt);
  } catch (e) {
    return null;
  }
}

// The encrypted payload holds the text AND the reply link, so the database never sees
// which message answers which. Older plain-text messages are still understood.
function makePayload(text, replyTo) {
  const o = { v: 1, t: text };
  if (replyTo) o.r = replyTo;
  return JSON.stringify(o);
}
function parsePayload(s) {
  try {
    const o = JSON.parse(s);
    if (o && o.v === 1 && typeof o.t === "string") {
      return { text: o.t, replyTo: typeof o.r === "string" ? o.r : null };
    }
  } catch (e) { /* plain text from an older version */ }
  return { text: s, replyTo: null };
}

/* ---------- screens ---------- */

function showLobby() {
  logEl.textContent = "";
  addLine("tigris: anonymous, encrypted rooms.");
  addLine("");
  addLine("/new      create a room (/new random makes a strong key for you)", "sys");
  addLine("/join     enter a room with its key", "sys");
  addLine("/leave    leave the current room", "sys");
  addLine("/link     copy an invite link for the current room", "sys");
  addLine("/key      show the key of the current room", "sys");
  addLine("/delete   delete the current room (creator only)", "sys");
  addLine("/expire   room creator: how long messages last (1h, 24h or 72h)", "sys");
  addLine("/report   report the message you tapped (or /report @Anonymous1234)", "sys");
  addLine("/ban      room creator: stop someone posting here (/unban, /bans)", "sys");
  addLine("/cancel   clear a selection or leave a prompt", "sys");
  addLine("/rules    show the rules and contact", "sys");
  addLine("/help     show this list", "sys");
  addLine("");
  addLine("tap a message to reply to it, report it, or ban its sender.", "sys");
  addLine("messages are encrypted in your browser. the site owner cannot read them.", "sys");
  addLine("messages disappear after 72 hours by default. the room creator can shorten this.", "sys");
  addLine("/report sends only the one message you choose. nothing else is ever collected.", "sys");
}

function setMode(m) {
  mode = m;
  if (m !== "report") pendingReport = null;
  msgEl.value = "";
  if (m === "chat") {
    meEl.textContent = "@" + (myUid ? labelFor(myUid) : "Anonymous") + " :";
    msgEl.type = "text";
    msgEl.placeholder = ".........";
  } else if (m === "new" || m === "join") {
    meEl.textContent = (m === "new" ? "new room key" : "room key") + " :";
    msgEl.type = "password";
    msgEl.placeholder = "";
  } else if (m === "delete") {
    meEl.textContent = "type DELETE to confirm :";
    msgEl.type = "text";
    msgEl.placeholder = "";
  } else if (m === "report") {
    meEl.textContent = "report reason :";
    msgEl.type = "text";
    msgEl.placeholder = "spam / abuse / illegal / other";
  }
  msgEl.focus();
}

/* ---------- selection (tap a message) ---------- */

function toTarget(x) {
  return { id: x.d.id, uid: x.d.uid, label: labelFor(x.d.uid), text: x.text };
}

function selectionNote() {
  const s = selected;
  const preview = s.text === null ? "[unreadable message]" : s.text.slice(0, 60) + (s.text.length > 60 ? "..." : "");
  const canBan = room && room.ownerUid === myUid && s.uid !== myUid;
  return "selected @" + s.label + " : " + preview +
    "\ntype a message to reply, or use /report" + (canBan ? " or /ban" : "") + ". tap it again or type /cancel to clear.";
}

function updateSelectionUI() {
  logEl.querySelectorAll(".msg").forEach((el) => {
    el.classList.toggle("sel", !!selected && el.dataset.id === selected.id);
  });
}

function clearSelection() {
  selected = null;
  updateSelectionUI();
}

// Who does a command mean? The tapped message, or the latest message from @Anonymous1234.
function resolveTarget(arg, needText) {
  if (!room) return { error: "you are not in a room." };
  let t = null;
  if (!arg) {
    if (!selected) return { error: "tap a message first, or add a name like @Anonymous1234." };
    t = selected;
  } else {
    const label = parseLabelArg(arg);
    if (!label) return { error: "use a name like @Anonymous1234." };
    const rows = room.rows || [];
    for (let i = rows.length - 1; i >= 0; i--) {
      const x = rows[i];
      if (typeof x.d.uid === "string" && labelFor(x.d.uid) === label) { t = toTarget(x); break; }
    }
    if (!t) return { error: "no recent message from @" + label + " in this room." };
  }
  if (needText && t.text === null) return { error: "that message is unreadable and cannot be reported." };
  return { t };
}

/* ---------- messages ---------- */

async function render(r, docs) {
  const token = ++renderToken;
  const nowMs = Date.now();
  const live = docs.filter((d) => !(d.expireAt && typeof d.expireAt.toMillis === "function" && d.expireAt.toMillis() < nowMs));
  const rows = await Promise.all(live.map(async (d) => {
    const raw = await decryptDoc(d, r.cryptoKey);
    const p = raw === null ? { text: null, replyTo: null } : parsePayload(raw);
    return { d, text: p.text, replyTo: p.replyTo };
  }));
  if (token !== renderToken || room !== r) return; // a newer update arrived, or we left the room
  r.rows = rows;

  const banned = r.banned || new Set();
  const byId = new Map(rows.map((x) => [x.d.id, x]));
  const visible = rows.filter((x) => typeof x.d.uid === "string" && !banned.has(x.d.uid));
  if (selected && !visible.some((x) => x.d.id === selected.id)) selected = null;

  const nearBottom = logEl.scrollHeight - logEl.scrollTop - logEl.clientHeight < 80;
  logEl.textContent = "";

  if (visible.length === 0) addLine("room is empty. say something.", "sys");

  for (const x of visible) {
    const { d, text, replyTo } = x;
    const wrap = document.createElement("div");
    wrap.className = "msg" + (selected && selected.id === d.id ? " sel" : "");
    wrap.dataset.id = d.id;

    if (replyTo) {
      // Quote the real message (looked up here), never text supplied by the sender.
      const ref = byId.get(replyTo);
      const q = document.createElement("div");
      q.className = "quote";
      if (ref && ref.text !== null && typeof ref.d.uid === "string" && !banned.has(ref.d.uid)) {
        q.textContent = "> @" + labelFor(ref.d.uid) + " : " + ref.text.slice(0, 80) + (ref.text.length > 80 ? "..." : "");
      } else {
        q.textContent = "> replying to an earlier message";
      }
      wrap.appendChild(q);
    }

    const row = document.createElement("div");
    row.className = "row" + (text === null ? " bad" : "");
    const time = document.createElement("span");
    time.className = "time";
    time.textContent = fmtTime(d.ts);
    const who = document.createElement("span");
    who.className = "who";
    who.textContent = " @" + labelFor(d.uid);
    const sep = document.createElement("span");
    sep.className = "sep";
    sep.textContent = " : ";
    const body = document.createElement("span");
    body.className = "body";
    body.textContent = text === null ? "[unreadable message]" : text; // textContent only, never innerHTML
    row.append(time, who, sep, body);
    wrap.appendChild(row);
    logEl.appendChild(wrap);
  }

  if (r.first || nearBottom) {
    logEl.scrollTop = logEl.scrollHeight;
    r.first = false;
  }
}

function attach(r) {
  const q = query(msgsRef(r.id), orderBy("ts", "desc"), limit(100));
  const unsubMsgs = onSnapshot(
    q,
    (snap) => {
      const docs = snap.docs.map((x) => ({ ...x.data({ serverTimestamps: "estimate" }), id: x.id })).reverse();
      r.lastDocs = docs;
      render(r, docs);
      sweepExpired(r);
    },
    (err) => {
      if (room !== r) return;
      if (err.code === "permission-denied") {
        leaveRoom();
        note("this room no longer exists. its creator deleted it.", true);
      } else {
        note("cannot read messages: " + (err.code || err.message), true);
      }
    }
  );
  // The creator's ban list. People on it can no longer post, and their messages are hidden.
  const unsubBans = onSnapshot(
    bansRef(r.id),
    (snap) => {
      r.banned = new Set(snap.docs.map((x) => x.id));
      if (r.lastDocs) render(r, r.lastDocs);
    },
    () => { /* ban list unreadable (for example the rules are not updated yet): ignore */ }
  );
  // The room record itself: tells us if the creator deleted the room or changed the message lifetime.
  const unsubRoom = onSnapshot(
    roomRef(r.id),
    (snap) => {
      if (room !== r) return;
      if (!snap.exists()) {
        leaveRoom();
        note("this room no longer exists. its creator deleted it.", true);
        return;
      }
      const t = snap.data().ttlHours;
      r.ttlHours = typeof t === "number" ? t : DEFAULT_TTL_HOURS;
    },
    () => { /* ignore */ }
  );
  r.unsub = () => { unsubMsgs(); unsubBans(); unsubRoom(); };
}

async function sendMessage(text, replyTo) {
  const r = room;
  const { ct, iv } = await encryptText(makePayload(text.slice(0, 500), replyTo), myUid, r.cryptoKey);
  // One atomic batch: the message and a per-user "last sent" marker.
  // The Firestore rules refuse the whole batch if the user posted less than a second ago,
  // so the limit is enforced on the server and cannot be bypassed from the browser.
  const expireAt = new Date(Date.now() + (r.ttlHours || DEFAULT_TTL_HOURS) * 60 * 60 * 1000);
  const batch = writeBatch(db);
  batch.set(doc(msgsRef(r.id)), {
    uid: myUid,
    roomOwner: r.ownerUid, // lets only the room creator delete messages
    ct,
    iv,
    ts: serverTimestamp(),
    expireAt
  });
  batch.set(doc(db, "rooms", r.id, "members", myUid), {
    lastSent: serverTimestamp(),
    roomOwner: r.ownerUid,
    expireAt
  });
  await batch.commit();
}

/* ---------- rooms ---------- */

function leaveRoom() {
  if (room) {
    if (room.unsub) room.unsub();
    room = null;
  }
  selected = null;
  renderToken++;
  showLobby();
}

async function enterRoom(pass, create) {
  if (pass.length < MIN_KEY) throw new Error("the room key needs at least " + MIN_KEY + " characters.");
  note("deriving key...");
  const { id, cryptoKey } = await deriveRoom(pass);

  let ownerUid;
  let ttlHours = DEFAULT_TTL_HOURS;
  if (create) {
    try {
      await setDoc(roomRef(id), { ownerUid: myUid, createdAt: serverTimestamp(), ttlHours });
    } catch (e) {
      if (e.code === "permission-denied") throw new Error("that key is already in use. choose a different key, or /join it.");
      throw e;
    }
    ownerUid = myUid;
  } else {
    const snap = await getDoc(roomRef(id));
    if (!snap.exists()) throw new Error("no room with that key. check the key, or use /new to create the room.");
    ownerUid = snap.data().ownerUid;
    if (typeof snap.data().ttlHours === "number") ttlHours = snap.data().ttlHours;
  }

  if (room) {
    if (room.unsub) room.unsub();
    room = null;
  }
  selected = null;
  renderToken++;
  logEl.textContent = "";
  room = { id, key: pass, cryptoKey, ownerUid, ttlHours, unsub: null, first: true, rows: [], banned: new Set(), lastDocs: null };
  attach(room);
  note(ownerUid === myUid
    ? (create ? "room created. you are its creator. share the key or type /link." : "joined. you are the creator of this room.")
    : "joined. messages are encrypted in your browser.");
}

async function createRandomRoom() {
  const key = generateKey();
  await enterRoom(key, true);
  note("room created with a random key. copy it now:\n" + key +
    "\ntype /key to show it again, or /link to copy an invite link.");
}

async function deleteCurrentRoom() {
  const r = room;
  if (!r) return;
  if (r.unsub) { r.unsub(); r.unsub = null; }
  note("deleting room...");
  try {
    const parts = [msgsRef(r.id), membersRef(r.id), bansRef(r.id)];
    for (const part of parts) {
      for (;;) {
        const snap = await getDocs(query(part, limit(400)));
        if (snap.empty) break;
        const batch = writeBatch(db);
        snap.docs.forEach((d) => batch.delete(d.ref));
        await batch.commit();
      }
    }
    await deleteDoc(roomRef(r.id));
    room = null;
    selected = null;
    renderToken++;
    showLobby();
    note("room deleted. every message in it is gone.");
  } catch (err) {
    attach(r); // keep the room usable if deleting failed
    throw new Error("could not delete the room: " + (err.code || err.message));
  }
}

/* ---------- bans (by anonymous user id, per room) ---------- */

async function banUser(t) {
  if (room.ownerUid !== myUid) throw new Error("only the room creator can ban people.");
  if (t.uid === myUid) throw new Error("you cannot ban yourself.");
  try {
    await setDoc(doc(db, "rooms", room.id, "bans", t.uid), { roomOwner: room.ownerUid, ts: serverTimestamp() });
  } catch (e) {
    if (e.code === "permission-denied") throw new Error("could not ban @" + t.label + ". they may already be banned.");
    throw e;
  }
  clearSelection();
  note("banned @" + t.label + ". they can no longer post here and their messages are hidden.\n" +
    "they can still read the room if they have the key. to cut that off, make a new room with a new key.");
}

/* ---------- cleanup of expired messages (no paid plan needed) ---------- */
// Messages older than 72 hours are hidden for everyone right away (see render).
// Whenever ANYONE has the room open, their browser also deletes the expired documents
// from the database. The rules only allow deleting documents that are already expired
// (the room creator can still delete anything in their own room).

let lastSweep = 0;
async function sweepExpired(r) {
  if (!r) return;
  const now = Date.now();
  if (now - lastSweep < 60000) return; // at most once a minute
  lastSweep = now;
  const cutoff = new Date(now - 60000); // one minute of margin for clock differences
  try {
    const parts = [msgsRef(r.id), membersRef(r.id)];
    for (const part of parts) {
      for (;;) {
        const snap = await getDocs(query(part, where("expireAt", "<", cutoff), limit(400)));
        if (snap.empty) break;
        const batch = writeBatch(db);
        snap.docs.forEach((d) => batch.delete(d.ref));
        await batch.commit();
        if (snap.size < 400) break;
      }
    }
  } catch (e) {
    // best effort: cleanup failing must never get in the way of chatting
  }
}

/* ---------- reports (opt-in, one message at a time) ---------- */

async function submitReport(rep, reason) {
  try {
    await setDoc(doc(db, "reports", myUid + "_" + rep.msgId), {
      roomId: rep.roomId,
      msgId: rep.msgId,
      reporterUid: myUid,
      reportedUid: rep.reportedUid,
      reason,
      text: rep.text.slice(0, 500),
      ts: serverTimestamp(),
      expireAt: new Date(Date.now() + REPORT_TTL_MS)
    });
  } catch (e) {
    if (e.code === "permission-denied") throw new Error("could not send the report. you may have already reported this message.");
    throw e;
  }
  clearSelection();
  note("report sent to the site owner. thank you.");
}

/* ---------- input ---------- */

async function run(fn) {
  busy = true;
  try { await fn(); }
  catch (err) { note(err.message || String(err), true); }
  finally { busy = false; }
}

async function command(text) {
  const parts = text.split(/\s+/);
  const cmd = parts[0].toLowerCase();
  const arg = parts[1] || "";
  switch (cmd) {
    case "/new":
      if (arg.toLowerCase() === "random") { await createRandomRoom(); break; }
      setMode("new");
      note("choose a long, unique key, or type random to get a strong one. share it only with people you trust.");
      break;
    case "/join": setMode("join"); note(""); break;
    case "/leave":
      if (!room) note("you are not in a room.", true);
      else { leaveRoom(); note("left the room."); }
      break;
    case "/link":
      if (!room) { note("you are not in a room.", true); break; }
      {
        const link = location.origin + location.pathname + "#" + encodeURIComponent(room.key);
        try {
          await navigator.clipboard.writeText(link);
          note("invite link copied. anyone with it can read and post in this room.");
        } catch (e) {
          window.prompt("Copy this invite link:", link);
        }
      }
      break;
    case "/delete":
      if (!room) note("you are not in a room.", true);
      else if (room.ownerUid !== myUid) note("only the person who created this room can delete it.", true);
      else { setMode("delete"); note("this permanently deletes the room and all its messages for everyone."); }
      break;
    case "/report": {
      const res = resolveTarget(arg, true);
      if (res.error) { note(res.error, true); break; }
      const t = res.t;
      if (t.uid === myUid) { note("you cannot report your own message.", true); break; }
      pendingReport = { roomId: room.id, msgId: t.id, reportedUid: t.uid, text: t.text };
      setMode("report");
      note("report this message to the site owner?\n@" + t.label + " : " + t.text.slice(0, 200) +
        "\nit is sent unencrypted, with the room id. type a reason: spam, abuse, illegal or other. /cancel to stop.");
      break;
    }
    case "/ban": {
      if (!room) { note("you are not in a room.", true); break; }
      if (room.ownerUid !== myUid) { note("only the room creator can ban people.", true); break; }
      const res = resolveTarget(arg, false);
      if (res.error) { note(res.error, true); break; }
      await banUser(res.t);
      break;
    }
    case "/unban": {
      if (!room) { note("you are not in a room.", true); break; }
      if (room.ownerUid !== myUid) { note("only the room creator can unban people.", true); break; }
      const label = parseLabelArg(arg);
      if (!label) { note("usage: /unban @Anonymous1234", true); break; }
      const uid = [...(room.banned || [])].find((u) => labelFor(u) === label);
      if (!uid) { note("@" + label + " is not banned in this room.", true); break; }
      await deleteDoc(doc(db, "rooms", room.id, "bans", uid));
      note("unbanned @" + label + ".");
      break;
    }
    case "/bans": {
      if (!room) { note("you are not in a room.", true); break; }
      const names = [...(room.banned || [])].map((u) => "@" + labelFor(u));
      note(names.length ? "banned in this room: " + names.join("  ") : "nobody is banned in this room.");
      break;
    }
    case "/key":
      if (!room) note("you are not in a room.", true);
      else note("room key: " + room.key + "\nshare it only with people you trust.");
      break;
    case "/rules":
      if (room) note(rulesLines().join("\n"));
      else { showLobby(); addLine(""); rulesLines().forEach((l) => addLine(l, "sys")); note(""); }
      break;
    case "/expire": {
      if (!room) { note("you are not in a room.", true); break; }
      if (!arg) {
        note("messages in this room disappear after " + (room.ttlHours || DEFAULT_TTL_HOURS) +
          " hour(s). the creator can change it with /expire 1h, 24h or 72h.");
        break;
      }
      if (room.ownerUid !== myUid) { note("only the room creator can change this.", true); break; }
      const m = /^(\d+)h?$/i.exec(arg);
      const hours = m ? Number(m[1]) : NaN;
      if (!TTL_CHOICES.includes(hours)) { note("choose 1h, 24h or 72h.", true); break; }
      await updateDoc(roomRef(room.id), { ttlHours: hours });
      room.ttlHours = hours;
      note("messages sent from now on disappear after " + hours + " hour(s). older messages keep their old timer.");
      break;
    }
    case "/cancel":
      if (selected) { clearSelection(); note("selection cleared."); }
      else note("nothing to cancel.");
      break;
    case "/help":
      if (room) note("commands: /new /join /leave /link /key /report /ban /unban /bans /expire /delete /rules /cancel\ntap a message to reply to it, report it, or ban its sender.");
      else { showLobby(); note(""); }
      break;
    default:
      note("unknown command. type /help.", true);
  }
}

async function handleInput() {
  if (busy || !myUid) return;
  const text = msgEl.value.trim();
  if (!text) return;

  // Phones have no Esc key, so /cancel leaves any prompt.
  if (mode !== "chat" && text.toLowerCase() === "/cancel") {
    setMode("chat");
    note("cancelled.");
    return;
  }

  if (mode === "new" || mode === "join") {
    const create = mode === "new";
    setMode("chat");
    if (create && text.toLowerCase() === "random") await run(createRandomRoom);
    else await run(() => enterRoom(text, create));
    return;
  }
  if (mode === "delete") {
    setMode("chat");
    if (text === "DELETE") await run(deleteCurrentRoom);
    else note("delete cancelled.");
    return;
  }
  if (mode === "report") {
    const reason = text.toLowerCase();
    if (!REASONS.includes(reason)) { note("type one of: spam, abuse, illegal, other (or /cancel).", true); return; }
    const rep = pendingReport;
    setMode("chat");
    if (rep) await run(() => submitReport(rep, reason));
    return;
  }
  if (text.startsWith("/")) {
    msgEl.value = "";
    await run(() => command(text));
    return;
  }
  if (!room) { note("you are not in a room. type /new or /join.", true); return; }

  const now = Date.now();
  if (now - lastSend < 1100) return; // friendly client-side pause; the real limit is in the Firestore rules
  lastSend = now;
  const replyTo = selected ? selected.id : null;
  msgEl.value = "";
  note("");
  try {
    await sendMessage(text, replyTo);
    clearSelection();
  } catch (err) {
    note(err.code === "permission-denied"
      ? "message not sent: you are sending too fast, you were banned from this room, or the room no longer exists. wait a second and try again."
      : "message not sent: " + (err.code || err.message), true);
    msgEl.value = text;
  }
}

composer.addEventListener("submit", (e) => { e.preventDefault(); handleInput(); });
msgEl.addEventListener("keydown", (e) => {
  if (e.key !== "Escape") return;
  if (mode !== "chat") { setMode("chat"); note("cancelled."); }
  else if (selected) { clearSelection(); note("selection cleared."); }
});
logEl.addEventListener("click", (e) => {
  if (window.getSelection().toString()) return; // the person is copying text, not selecting a message
  const el = e.target.closest(".msg");
  if (!el || !room) return;
  const x = (room.rows || []).find((r) => r.d.id === el.dataset.id);
  if (!x || typeof x.d.uid !== "string") return;
  if (selected && selected.id === x.d.id) { clearSelection(); note(""); return; }
  selected = toTarget(x);
  updateSelectionUI();
  note(selectionNote());
});
document.addEventListener("click", () => { if (!msgEl.disabled && !window.getSelection().toString()) msgEl.focus(); });
setInterval(() => sweepExpired(room), 5 * 60 * 1000);

/* ---------- start ---------- */

(async function init() {
  note("connecting...");
  try {
    const cred = await signInAnonymously(auth);
    myUid = cred.user.uid;
  } catch (err) {
    note(err.code === "auth/operation-not-allowed"
      ? "anonymous sign-in is off. enable it in Firebase: Authentication, Sign-in method, Anonymous."
      : "sign-in failed: " + (err.code || err.message), true);
    return;
  }
  msgEl.disabled = false;
  setMode("chat");
  showLobby();
  note("");

  // Invite link (#key): join automatically, then remove the key from the address bar.
  if (location.hash && location.hash.length > 1) {
    let pass = "";
    try { pass = decodeURIComponent(location.hash.slice(1)); } catch (e) { pass = ""; }
    history.replaceState(null, "", location.pathname + location.search);
    if (pass) run(() => enterRoom(pass, false));
  }
})();
