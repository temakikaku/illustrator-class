import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import { getAuth, onAuthStateChanged, signInWithEmailAndPassword, createUserWithEmailAndPassword, signOut, GoogleAuthProvider, signInWithPopup } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js";
import { getFirestore, doc, getDoc, setDoc, deleteDoc, addDoc, collection, onSnapshot } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js";
import { firebaseConfig, TEACHER_EMAILS, STUDENT_DOMAIN } from "./firebase-config.js";

/* ---------- 共用小工具 ---------- */
const $ = id => document.getElementById(id);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const safeUrl = u => typeof u === "string" && /^https:\/\/\S+$/.test(u) ? u : "";
const str = (v, n) => String(v ?? "").slice(0, n);
const pad = n => String(n).padStart(2, "0");
const newId = () => "a" + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
const dt = ms => { if (!ms) return ""; const d = new Date(ms); return `${d.getMonth() + 1}/${d.getDate()} ${pad(d.getHours())}:${pad(d.getMinutes())}`; };
const starTxt = n => "★".repeat(n) + "☆".repeat(5 - n);
const KC = { "講解": "", "Wordwall": "w", "表單": "f", "實作": "h" };
const ls = { get(k, d) { try { const v = localStorage.getItem(k); return v ? JSON.parse(v) : d; } catch (e) { return d; } }, set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) { } } };
const cleanActs = l => Array.isArray(l) ? l.slice(0, 30).map((a, i) => ({ id: /^[\w-]{1,40}$/.test(a.id || "") ? a.id : "x" + i, t: str(a.t, 40) || "未命名活動", k: KC[a.k] !== undefined ? a.k : "講解", d: str(a.d, 300), u: safeUrl(a.u), m: Math.max(1, Math.min(120, Math.round(+a.m) || 5)) })) : [];
const sidEmail = sid => sid.toLowerCase() + "@" + STUDENT_DOMAIN;

/* ---------- 狀態 ---------- */
let acts = [], S = { idx: 0, running: false, remain: 0, endsAt: 0 };
let role = null, sid = null, authUser = null, me = null, page = "class", wantTeacher = false;
let students = [], presence = [], booths = [], works = [], comments = [];
let hallI = 0, openSid = null, showMy = false, lastHalls = null;
const imgCache = new Map(), visited = new Set(ls.get("ai-visited", []));
const unsubs = [];

const cur = () => acts[S.idx] || { id: "none", t: "老師尚未安排活動", k: "講解", d: "請稍候，老師準備好後畫面會自動更新。", u: "", m: 5 };
const remainMs = () => S.running ? Math.max(0, S.endsAt - Date.now()) : S.remain;
const fmt = ms => { const s = Math.ceil(ms / 1000); return pad(Math.floor(s / 60)) + ":" + pad(s % 60); };

/* ---------- Firebase ---------- */
const configured = firebaseConfig.apiKey && !/請貼上/.test(firebaseConfig.apiKey);
let auth = null, fs = null;
if (configured) { const app = initializeApp(firebaseConfig); auth = getAuth(app); fs = getFirestore(app); }
else { $("cfgWarn").hidden = false; }

function setConn(on, t) { $("cdot").classList.toggle("on", on); $("ctext").textContent = t; }

/* ---------- 課堂畫面 ---------- */
function renderStage() {
  const a = cur(), u = safeUrl(a.u), ms = remainMs();
  $("stage").innerHTML = `<span class="kind ${KC[a.k] || ""}">${acts.length ? `第 ${S.idx + 1} 關 · ` : ""}${esc(a.k)}</span>
   <h3>${esc(a.t)}</h3><p>${esc(a.d)}</p>
   ${acts.length ? `<div class="timer${ms < 60000 && ms > 0 ? " low" : ""}" id="tm">${fmt(ms)}</div><div class="paused" id="ps"></div>` : ""}
   <div style="margin-top:14px">${u ? `<a class="go" href="${esc(u)}" target="_blank" rel="noopener">開啟${a.k === "Wordwall" ? "遊戲" : a.k === "表單" ? "表單" : "連結"}</a>` : (a.k === "Wordwall" || a.k === "表單" ? `<span class="nolink">老師尚未設定連結</span>` : "")}</div>`;
  tick();
}
function tick() {
  const t = $("tm"); if (!t) return; const ms = remainMs();
  t.textContent = fmt(ms); t.classList.toggle("low", ms < 60000 && ms > 0);
  $("ps").textContent = ms === 0 ? "時間到！" : S.running ? "倒數進行中" : "等待老師開始";
}
setInterval(tick, 250);

function renderMine() {
  const show = role === "student" && !!me; $("mine").hidden = !show; $("donebox").hidden = !show || !acts.length; if (!show) return;
  const done = me.done || {}, n = acts.filter(a => done[a.id]).length;
  $("mineSum").textContent = `${me.name}（${me.sid}${me.cls ? "，" + me.cls : ""}）本堂課已完成 ${n} / ${acts.length} 關，累計完成 ${Object.keys(done).length} 關`;
  $("mineBar").style.width = (acts.length ? n / acts.length * 100 : 0) + "%";
  const ul = $("mineList"); ul.innerHTML = "";
  const log = (me.log || []).slice().reverse().slice(0, 60);
  if (!log.length) { const li = document.createElement("li"); li.textContent = "還沒有紀錄。進入關卡、按下「我完成了」都會記在這裡。"; li.style.cssText = "display:block;color:var(--mut)"; ul.append(li); }
  log.forEach(e => {
    const li = document.createElement("li"), t = document.createElement("time"), d = document.createElement("div"), b = document.createElement("span");
    t.textContent = dt(e.at); b.textContent = e.ev === "done" ? "完成 " : e.ev === "reg" ? "註冊 " : "進入 "; if (e.ev === "done") b.className = "ok";
    d.append(b, document.createTextNode(str(e.t, 40)));
    if (e.note) { const p = document.createElement("div"); p.textContent = "心得：" + str(e.note, 300); p.style.cssText = "color:var(--mut);font-size:14px"; d.append(p); }
    li.append(t, d); ul.append(li);
  });
  const dn = done[cur().id]; $("doneBtn").textContent = dn ? "更新心得" : "我完成了"; $("doneMsg").textContent = dn ? "已於 " + dt(dn.at) + " 完成本關" : "";
}

function renderActs() {
  $("acts").innerHTML = acts.map((a, i) => `<li class="${i === S.idx ? "cur" : ""}"><span class="n">${i + 1}</span><div><div>${esc(a.t)}</div><div class="meta">${esc(a.k)} · ${a.m} 分鐘${safeUrl(a.u) ? " · 已設定連結" : ""}</div></div><div class="row"><button class="btn" data-go="${i}">切換</button><button class="btn" data-ed="${i}">編輯</button></div></li>`).join("") || `<li style="display:block;color:var(--mut)">目前沒有活動，按「新增活動」開始安排這堂課。</li>`;
}
function onlineList() { const now = Date.now(); return presence.filter(p => now - p.at < 75000); }
function renderRoster() {
  const st = onlineList();
  $("cnt").textContent = st.length; $("rnote").hidden = st.length > 0; $("online").textContent = `線上學生 ${st.length} 人`;
  const r = $("roster"); r.innerHTML = "";
  st.sort((a, b) => a.sid.localeCompare(b.sid)).forEach(p => {
    const li = document.createElement("li"), a = document.createElement("span"), b = document.createElement("span");
    a.textContent = p.sid + "　" + p.name; b.textContent = p.stage === S.idx + 1 ? "同步中" : "第 " + (p.stage || "?") + " 關"; b.style.color = "var(--mut)";
    li.append(a, b); r.append(li);
  });
}
setInterval(() => { if (role === "teacher" && page === "class") renderRoster(); }, 15000);

function recRows() {
  const q = $("q").value.trim().toLowerCase();
  return students.filter(s => !q || [s.sid, s.name, s.cls].join(" ").toLowerCase().includes(q)).sort((a, b) => (a.cls + a.sid).localeCompare(b.cls + b.sid));
}
function renderRecords() {
  if (role !== "teacher") return;
  const tb = $("recBody"); tb.innerHTML = ""; const rows = recRows();
  $("recNote").textContent = students.length ? `共 ${students.length} 位學生註冊${rows.length !== students.length ? `，符合搜尋 ${rows.length} 位` : ""}。` : "還沒有學生註冊。";
  rows.forEach(s => {
    const tr = document.createElement("tr"), done = s.done || {}, n = acts.filter(a => done[a.id]).length;
    const cell = txt => { const td = document.createElement("td"); td.textContent = txt; tr.append(td); return td; };
    cell(s.sid); cell(s.name); cell(s.cls || "");
    const c = cell(`${n} / ${acts.length}`), m = document.createElement("div"), i = document.createElement("i");
    m.className = "meter"; i.style.width = (acts.length ? n / acts.length * 100 : 0) + "%"; m.append(i); c.append(m);
    cell(dt(s.updatedAt));
    const td = document.createElement("td"), det = document.createElement("details"), sm = document.createElement("summary"); sm.textContent = "查看"; det.append(sm);
    const ul = document.createElement("ul"); ul.className = "hist";
    (s.log || []).slice().reverse().slice(0, 80).forEach(e => {
      const li = document.createElement("li"), t = document.createElement("time"), d = document.createElement("div");
      t.textContent = dt(e.at); d.textContent = (e.ev === "done" ? "完成 " : e.ev === "reg" ? "註冊 " : "進入 ") + str(e.t, 40); if (e.ev === "done") d.className = "ok";
      if (e.note) { const p = document.createElement("div"); p.textContent = "心得：" + str(e.note, 300); p.style.cssText = "color:var(--mut);font-weight:400;font-size:14px"; d.append(p); }
      li.append(t, d); ul.append(li);
    });
    if (!ul.children.length) { const li = document.createElement("li"); li.textContent = "尚無紀錄"; li.style.display = "block"; ul.append(li); }
    det.append(ul);
    const ub = document.createElement("button"); ub.className = "lnk"; ub.textContent = "解除帳號綁定"; ub.style.marginTop = "6px"; ub.style.display = "block";
    ub.onclick = () => {
      if (ub.dataset.sure !== "1") { ub.dataset.sure = "1"; ub.textContent = "確定解除？學生要重新註冊或登入綁定"; return; }
      deleteDoc(doc(fs, "claims", s.sid)).then(() => { ub.textContent = "已解除，學生可重新綁定此學號"; }).catch(() => { ub.textContent = "解除失敗"; });
    };
    td.append(det, ub); tr.append(td); tb.append(tr);
  });
}
$("q").oninput = renderRecords;
$("copyCsv").onclick = async () => {
  const q = v => '"' + String(v ?? "").replace(/"/g, '""') + '"';
  const head = ["學號", "姓名", "班級", "座號", "本堂完成數", "累計完成數", ...acts.map(a => a.t + " 完成時間"), ...acts.map(a => a.t + " 心得")];
  const lines = [head.map(q).join(",")].concat(recRows().map(s => { const d = s.done || {}; return [s.sid, s.name, s.cls, s.seat, acts.filter(a => d[a.id]).length, Object.keys(d).length, ...acts.map(a => d[a.id] ? dt(d[a.id].at) : ""), ...acts.map(a => d[a.id]?.note || "")].map(q).join(","); }));
  try { await navigator.clipboard.writeText(lines.join("\n")); $("copyCsv").textContent = "已複製"; } catch (e) { $("copyCsv").textContent = "複製失敗"; }
  setTimeout(() => $("copyCsv").textContent = "複製成 CSV", 2000);
};

/* ---------- 版面切換 ---------- */
function render() {
  const hp = page === "hall", tv = role === "teacher";
  $("tabC").textContent = tv ? "教師控制台" : "課堂";
  $("tabC").setAttribute("aria-pressed", !hp); $("tabH").setAttribute("aria-pressed", hp);
  $("who").textContent = tv ? "老師" : me ? `${me.name}（${me.sid}）` : "";
  $("logout").hidden = !role;
  const pend = role === "pending", needLogin = !role || pend;
  $("auth").hidden = !!role || wantTeacher;
  $("tauth").hidden = !!role || !wantTeacher;
  $("profile").hidden = !pend;
  $("hall").hidden = !hp || needLogin;
  $("main").hidden = hp || needLogin || (role === "student" && !me);
  $("teacher").hidden = !tv; $("manage").hidden = hp || !tv; $("records").hidden = hp || !tv; $("main").classList.toggle("t", tv);
  $("title").textContent = hp ? "Illustrator 作品展覽館" : "今天的 Illustrator 實作課";
  $("subt").textContent = pend ? "第一次登入，請填寫你的學號和姓名，完成後就會綁定到這個帳號。" : needLogin ? (wantTeacher ? "老師請用名單中的 Google 帳號或 Email 登入。" : hp ? "請先登入，才能逛展覽館。" : "用 Google 帳號，或用學號＋密碼登入。")
    : hp ? "逛逛每位同學的攤位，欣賞作品並留下你的點評。"
      : tv ? "切換關卡、控制倒數，並查看每位學生的學習歷程。"
        : me ? `${me.name} 同學你好，畫面會跟著老師自動切換，完成每一關記得按「我完成了」。` : "讀取你的資料中…";
  if (hp && !needLogin) { renderHall(); return; }
  if (needLogin) return;
  $("mins").value = cur().m;
  $("prev").disabled = S.idx <= 0; $("next").disabled = S.idx >= acts.length - 1;
  $("start").disabled = !acts.length || S.running || remainMs() === 0; $("pause").disabled = !S.running;
  renderStage(); renderMine(); if (tv) { renderActs(); renderRoster(); renderRecords(); }
}
function go(pg, hash) { page = pg; try { location.hash = hash || pg; } catch (e) { } render(); }
$("tabC").onclick = () => go("class");
$("tabH").onclick = () => go("hall");
$("logout").onclick = () => { if (auth) signOut(auth); };

/* ---------- 登入／註冊 ---------- */
function seg(up) { $("segIn").setAttribute("aria-pressed", !up); $("segUp").setAttribute("aria-pressed", up); $("inF").hidden = up; $("regF").hidden = !up; }
$("segIn").onclick = () => seg(false); $("segUp").onclick = () => seg(true);
const authMsg = e => ({ "auth/email-already-in-use": "這個學號已經註冊過了，請直接登入。", "auth/invalid-credential": "學號或密碼錯誤。", "auth/wrong-password": "學號或密碼錯誤。", "auth/user-not-found": "找不到這個學號，請先註冊。", "auth/weak-password": "密碼至少要 6 個字。", "auth/too-many-requests": "嘗試太多次，請稍後再試。", "auth/network-request-failed": "網路連線失敗。", "auth/operation-not-allowed": "老師尚未在 Firebase 開啟「電子郵件／密碼」登入。" }[e && e.code] || "發生錯誤：" + (e && e.code || e));
const cleanSid = v => v.trim().replace(/\s+/g, "");
$("inF").onsubmit = async e => {
  e.preventDefault(); if (!auth) return; $("inErr").textContent = "";
  const s = cleanSid($("inSid").value); if (!/^[A-Za-z0-9]{1,20}$/.test(s)) { $("inErr").textContent = "學號只能用英文字母和數字。"; return; }
  try { await signInWithEmailAndPassword(auth, sidEmail(s), $("inPw").value); } catch (err) { $("inErr").textContent = authMsg(err); }
};
$("regF").onsubmit = async e => {
  e.preventDefault(); if (!auth) return; $("upErr").textContent = "";
  const s = cleanSid($("upSid").value).toLowerCase(), name = $("upName").value.trim().slice(0, 20);
  if (!/^[a-z0-9]{1,20}$/.test(s)) { $("upErr").textContent = "學號只能用英文字母和數字。"; return; }
  if (!name) { $("upErr").textContent = "請填寫姓名。"; return; }
  const prof = { sid: s, name, cls: $("upCls").value.trim().slice(0, 20), seat: $("upSeat").value.trim().slice(0, 6) };
  registering = true;
  try {
    const cred = await createUserWithEmailAndPassword(auth, sidEmail(s), $("upPw").value);
    try { await claimProfile(prof, cred.user); } catch (err) { $("upErr").textContent = claimMsg(err); }
  } catch (err) { $("upErr").textContent = authMsg(err); }
  registering = false;
  await resolveRole(auth.currentUser);
};
let registering = false;
const claimMsg = err => err && err.code === "permission-denied" ? "這個學號已經被其他帳號綁定了。如果是你本人，請找老師解除綁定。" : "註冊失敗，請檢查網路後再試。";
async function claimProfile(prof, user) {
  await setDoc(doc(fs, "claims", prof.sid), { uid: user.uid, at: Date.now() });
  await setDoc(doc(fs, "links", user.uid), { sid: prof.sid });
  const now = Date.now(), ex = await getDoc(doc(fs, "students", prof.sid));
  if (ex.exists()) await setDoc(doc(fs, "students", prof.sid), { ...prof, updatedAt: now }, { merge: true });
  else await setDoc(doc(fs, "students", prof.sid), { ...prof, createdAt: now, updatedAt: now, done: {}, seen: {}, log: [{ at: now, ev: "reg", t: "完成註冊" }] });
  const bx = await getDoc(doc(fs, "booths", prof.sid));
  await setDoc(doc(fs, "booths", prof.sid), bx.exists() ? { ...prof } : { ...prof, intro: "" }, { merge: true });
}
$("pf").onsubmit = async e => {
  e.preventDefault(); if (!authUser) return; $("pfErr").textContent = "";
  const s = cleanSid($("pfSid").value).toLowerCase(), name = $("pfName").value.trim().slice(0, 20);
  if (!/^[a-z0-9]{1,20}$/.test(s)) { $("pfErr").textContent = "學號只能用英文字母和數字。"; return; }
  if (!name) { $("pfErr").textContent = "請填寫姓名。"; return; }
  const prof = { sid: s, name, cls: $("pfCls").value.trim().slice(0, 20), seat: $("pfSeat").value.trim().slice(0, 6) };
  $("pfBtn").disabled = true;
  try { await claimProfile(prof, authUser); await resolveRole(authUser); } catch (err) { $("pfErr").textContent = claimMsg(err); }
  $("pfBtn").disabled = false;
};
$("pfOut").onclick = () => { if (auth) signOut(auth); };
async function googleIn(errEl) {
  if (!auth) return; errEl.textContent = "";
  try { await signInWithPopup(auth, new GoogleAuthProvider()); }
  catch (err) { errEl.textContent = err && err.code === "auth/popup-closed-by-user" ? "" : err && err.code === "auth/unauthorized-domain" ? "這個網址還沒加到 Firebase 的授權網域。" : authMsg(err); }
}
$("sGoogle").onclick = () => googleIn($("inErr"));
$("tGoogle").onclick = () => googleIn($("tErr"));
$("tF").onsubmit = async e => {
  e.preventDefault(); if (!auth) return; $("tErr").textContent = "";
  try { await signInWithEmailAndPassword(auth, $("tEmail").value.trim(), $("tPw").value); } catch (err) { $("tErr").textContent = authMsg(err); }
};

/* ---------- 學生歷程 ---------- */
let wq = Promise.resolve();
function saveMe() {
  if (role !== "student" || !me) return;
  me.updatedAt = Date.now(); me.log = (me.log || []).slice(-400);
  const body = JSON.parse(JSON.stringify(me));
  wq = wq.then(() => setDoc(doc(fs, "students", sid), body)).catch(() => { $("doneMsg").textContent = "儲存失敗，請檢查網路。"; });
}
function logEnter() {
  if (role !== "student" || !me || !acts.length) return; const a = cur(); me.seen = me.seen || {};
  if (me.seen[a.id]) return; me.seen[a.id] = Date.now();
  me.log = (me.log || []).concat({ at: Date.now(), ev: "enter", id: a.id, t: a.t }); saveMe(); renderMine();
}
$("doneBtn").onclick = () => {
  if (!me || !acts.length) return; const a = cur(), note = $("note").value.trim().slice(0, 300);
  me.done = me.done || {}; const prev = me.done[a.id];
  me.done[a.id] = { at: prev ? prev.at : Date.now(), note, t: a.t };
  me.log = (me.log || []).concat({ at: Date.now(), ev: "done", id: a.id, t: a.t, note });
  $("note").value = ""; saveMe(); renderMine();
};
let lastBeat = 0;
function beat(force) {
  if (role !== "student" || !me) return; const now = Date.now();
  if (!force && now - lastBeat < 25000) return; lastBeat = now;
  setDoc(doc(fs, "presence", sid), { sid: me.sid, name: me.name, stage: S.idx + 1, at: now }).catch(() => { });
}
setInterval(() => beat(false), 5000);

/* ---------- 教師控制 ---------- */
function writeState() { if (role === "teacher") setDoc(doc(fs, "live", "state"), { idx: S.idx, running: S.running, remain: S.running ? 0 : S.remain, endsAt: S.running ? S.endsAt : 0, at: Date.now() }).catch(() => { }); }
function saveActs() { if (role === "teacher") setDoc(doc(fs, "live", "acts"), { list: acts }).catch(() => { }); }
function setStage(i) { S.idx = Math.max(0, Math.min(Math.max(acts.length - 1, 0), i)); S.running = false; S.remain = cur().m * 60000; render(); writeState(); }
$("prev").onclick = () => setStage(S.idx - 1);
$("next").onclick = () => setStage(S.idx + 1);
$("start").onclick = () => { S.endsAt = Date.now() + S.remain; S.running = true; render(); writeState(); };
$("pause").onclick = () => { S.remain = remainMs(); S.running = false; render(); writeState(); };
$("reset").onclick = () => { S.running = false; S.remain = cur().m * 60000; render(); writeState(); };
$("mins").onchange = e => { if (!acts.length) return; const m = Math.max(1, Math.min(120, Math.round(+e.target.value || 5))); acts[S.idx].m = m; saveActs(); if (!S.running) S.remain = m * 60000; render(); writeState(); };
$("newLesson").onclick = e => {
  const b = e.currentTarget; if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定清空？學生的歷程紀錄會保留"; return; }
  b.dataset.sure = ""; b.textContent = "開始新的一堂課（清空活動）";
  acts = []; saveActs(); setStage(0);
};

let edI = -1; const dlg = $("dlg");
function openEd(i) {
  edI = i; const a = i >= 0 ? acts[i] : { t: "", k: "Wordwall", d: "", u: "", m: 5 };
  $("dlgT").textContent = i >= 0 ? "編輯活動" : "新增活動";
  $("eT").value = a.t; $("eK").value = a.k; $("eD").value = a.d; $("eU").value = a.u; $("eM").value = a.m; $("eDel").hidden = i < 0; dlg.showModal();
}
$("add").onclick = () => openEd(-1);
$("acts").onclick = e => { const g = e.target.closest("[data-go]"), d = e.target.closest("[data-ed]"); if (g) setStage(+g.dataset.go); if (d) openEd(+d.dataset.ed); };
$("eCancel").onclick = () => dlg.close();
$("eDel").onclick = () => { acts.splice(edI, 1); if (S.idx >= acts.length) S.idx = Math.max(0, acts.length - 1); saveActs(); dlg.close(); render(); writeState(); };
$("ef").onsubmit = e => {
  e.preventDefault(); const u = $("eU").value.trim();
  if (u && !safeUrl(u)) { $("eU").setCustomValidity("請輸入 https 開頭的網址"); $("eU").reportValidity(); return; } $("eU").setCustomValidity("");
  const a = { id: edI >= 0 ? acts[edI].id : newId(), t: $("eT").value.trim() || "未命名活動", k: $("eK").value, d: $("eD").value.trim(), u, m: Math.max(1, Math.min(120, Math.round(+$("eM").value || 5))) };
  const wasEmpty = !acts.length;
  if (edI >= 0) acts[edI] = a; else acts.push(a);
  saveActs(); if ((edI === S.idx || wasEmpty) && !S.running) S.remain = cur().m * 60000;
  dlg.close(); render(); writeState();
};

/* ---------- 作品展覽館 ---------- */
const okId = x => typeof x === "string" && /^[A-Za-z0-9_-]{1,64}$/.test(x);
function halls() {
  const withWorks = new Set(works.map(w => w.sid));
  const list = booths.filter(b => withWorks.has(b.sid) || b.sid === sid).map(b => ({ ...b, works: works.filter(w => w.sid === b.sid).sort((x, y) => x.at - y.at) }));
  const names = [...new Set(list.map(b => b.cls || "未分班"))].sort((a, b) => a.localeCompare(b, "zh-Hant"));
  const hs = names.map((n, hi) => {
    const L = String.fromCharCode(65 + (hi % 26));
    const bs = list.filter(b => (b.cls || "未分班") === n).sort((a, b) => a.sid.localeCompare(b.sid)).map((b, i) => ({ ...b, code: `${L}${pad(hi + 1)}-${pad(i + 1)}` }));
    return { name: n, L, list: bs };
  });
  return { hs, flat: hs.flatMap(h => h.list) };
}
function renderHall() {
  const H = halls(); lastHalls = H; if (hallI >= H.hs.length) hallI = 0;
  if (pendingBooth) { const b = H.flat.find(x => x.code.toLowerCase() === pendingBooth); if (b) { openSid = b.sid; pendingBooth = null; } }
  $("hallSel").innerHTML = H.hs.length ? H.hs.map((h, i) => `<option value="${i}"${i === hallI ? " selected" : ""}>${esc(h.L)} 館 · ${esc(h.name)}（${h.list.length} 攤）</option>`).join("") : `<option>尚未開館</option>`;
  $("myBtn").hidden = role !== "student";
  $("hallWarn").hidden = true;
  const seen = H.flat.filter(b => visited.has(b.sid)).length;
  $("visited").textContent = H.flat.length ? `已參觀 ${seen} / ${H.flat.length} 個攤位` : "";
  const q = $("hq").value.trim().toLowerCase(), h = H.hs[hallI];
  const bs = h ? h.list.filter(b => !q || (b.sid + " " + b.name).toLowerCase().includes(q)) : [];
  $("floor").innerHTML = bs.map(b => { const c = b.works[0]; return `<button class="booth${b.sid === sid ? " mine" : ""}" data-b="${esc(b.sid)}"><div class="cv">${c && c.thumb ? `<img src="${esc(c.thumb)}" alt="" loading="lazy">` : "尚未展出作品"}</div><div class="lb"><span class="code">${esc(b.code)}</span><span class="nm">${esc(b.name)}</span><span class="note" style="margin:0">${b.works.length} 件作品</span>${visited.has(b.sid) ? `<span class="vs">已參觀</span>` : ""}</div></button>`; }).join("");
  $("floor").hidden = !bs.length;
  $("floorNote").textContent = !H.hs.length ? "展覽館還沒有作品。學生登入後按「佈置我的攤位」上傳，第一件作品上傳後就會開館。" : !bs.length ? "找不到符合的攤位。" : "";
  renderBooth(); renderMy();
}
async function loadImg(id) {
  if (imgCache.has(id)) return imgCache.get(id);
  const p = getDoc(doc(fs, "workImgs", id)).then(s => s.exists() ? String(s.data().img || "") : "").catch(() => "");
  imgCache.set(id, p); return p;
}
function renderBooth() {
  const H = lastHalls, b = openSid && H ? H.flat.find(x => x.sid === openSid) : null; $("booth").hidden = !b; if (!b) return;
  const i = H.flat.indexOf(b); $("bPrev").disabled = i <= 0; $("bNext").disabled = i >= H.flat.length - 1;
  $("bCode").textContent = "攤位 " + b.code; $("bName").textContent = b.name; $("bCls").textContent = (b.cls || "未分班") + " · 學號 " + b.sid; $("bIntro").textContent = b.intro || "";
  const open = new Set([...$("bWorks").querySelectorAll("textarea[data-tx]")].filter(t => t.value).map(t => t.dataset.tx));
  if (open.size) return; // 正在輸入點評時不重畫，避免打字內容消失
  $("bWorks").innerHTML = b.works.length ? b.works.map(wk => {
    const cs = comments.filter(c => c.booth === b.sid && c.work === wk.id).sort((x, y) => x.at - y.at), rs = cs.filter(c => c.stars > 0), avg = rs.length ? rs.reduce((s, c) => s + c.stars, 0) / rs.length : 0;
    return `<div class="work"><div class="im" data-img="${esc(wk.id)}">${wk.thumb ? `<img src="${esc(wk.thumb)}" alt="${esc(wk.t)}">` : ""}</div>
    <div class="row" style="justify-content:space-between"><h4>${esc(wk.t)}</h4>${rs.length ? `<span class="stars">${starTxt(Math.round(avg))} <small style="color:var(--mut)">${avg.toFixed(1)}（${rs.length}）</small></span>` : ""}</div>
    ${wk.d ? `<p style="margin:0">${esc(wk.d)}</p>` : ""}
    ${role === "teacher" ? `<div><button class="lnk" data-rm="${esc(wk.id)}">移除這件作品（教師管理）</button></div>` : ""}
    <h5 style="margin:6px 0 0;font-size:15px">點評（${cs.length}）</h5>
    <ul class="cm">${cs.map(c => `<li><div class="who"><span>${esc(c.name || "同學")}${c.stars ? ` · <span class="stars">${starTxt(c.stars)}</span>` : ""}</span><span>${esc(dt(c.at))}${c.by === authUser?.uid || role === "teacher" ? ` · <button class="lnk" data-del="${esc(c.id)}">刪除</button>` : ""}</span></div>${esc(c.text)}</li>`).join("") || `<li style="color:var(--mut)">還沒有點評，當第一個吧！</li>`}</ul>
    <div class="ctl" style="gap:8px"><select data-st="${esc(wk.id)}" aria-label="評分"><option value="0">評分（選填）</option>${[5, 4, 3, 2, 1].map(n => `<option value="${n}">${starTxt(n)}</option>`).join("")}</select><textarea data-tx="${esc(wk.id)}" maxlength="200" placeholder="具體說說你喜歡哪裡、可以怎麼更好。"></textarea><button class="btn p" data-cw="${esc(wk.id)}">送出點評</button></div>
    </div>`;
  }).join("") : `<p class="note">這個攤位還沒有作品。</p>`;
  for (const box of $("bWorks").querySelectorAll("[data-img]")) loadImg(box.dataset.img).then(src => { if (src && src.startsWith("data:image/")) { const im = box.querySelector("img") || box.appendChild(document.createElement("img")); im.src = src; } });
}
function openBooth(s) {
  openSid = s; visited.add(s); ls.set("ai-visited", [...visited]);
  const b = lastHalls && lastHalls.flat.find(x => x.sid === s);
  if (b) { const hi = lastHalls.hs.findIndex(h => h.list.some(x => x.sid === s)); if (hi >= 0) hallI = hi; try { location.hash = "booth-" + b.code.toLowerCase(); } catch (e) { } }
  $("bWorks").innerHTML = ""; renderHall();
  $("booth").scrollIntoView({ behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "auto" : "smooth", block: "start" });
}
function step(d) { const H = lastHalls; if (!H || !openSid) return; const i = H.flat.findIndex(x => x.sid === openSid), n = H.flat[i + d]; if (n) openBooth(n.sid); }
$("floor").onclick = e => { const b = e.target.closest("[data-b]"); if (b) openBooth(b.dataset.b); };
$("hallSel").onchange = e => { hallI = +e.target.value || 0; renderHall(); };
$("hq").oninput = renderHall;
$("bPrev").onclick = () => step(-1); $("bNext").onclick = () => step(1);
$("bClose").onclick = () => { openSid = null; try { location.hash = "hall"; } catch (e) { } renderHall(); $("floor").scrollIntoView({ block: "start" }); };
document.addEventListener("keydown", e => { if (page !== "hall" || !openSid || /INPUT|TEXTAREA|SELECT/.test(e.target.tagName) || dlg.open) return; if (e.key === "ArrowLeft") step(-1); if (e.key === "ArrowRight") step(1); });

$("bWorks").onclick = async e => {
  const cw = e.target.closest("[data-cw]"), del = e.target.closest("[data-del]"), rm = e.target.closest("[data-rm]");
  if (cw) {
    const id = cw.dataset.cw, box = cw.closest(".work"), tx = box.querySelector("textarea"), st = box.querySelector("select");
    const text = tx.value.trim().slice(0, 200); if (!text) { tx.focus(); return; }
    cw.disabled = true;
    try {
      await addDoc(collection(fs, "comments"), { booth: openSid, work: id, by: authUser.uid, sid: sid || "", name: role === "teacher" ? "老師" : me?.name || "同學", text, stars: +st.value || 0, at: Date.now() });
      tx.value = ""; renderBooth();
    } catch (err) { cw.disabled = false; $("hallWarn").hidden = false; $("hallWarn").textContent = "點評沒有送出，請檢查網路。"; }
  }
  if (del) { if (del.dataset.sure !== "1") { del.dataset.sure = "1"; del.textContent = "確定刪除？"; return; } deleteDoc(doc(fs, "comments", del.dataset.del)).catch(() => { }); }
  if (rm && role === "teacher") {
    if (rm.dataset.sure !== "1") { rm.dataset.sure = "1"; rm.textContent = "確定移除？此動作無法復原"; return; }
    const id = rm.dataset.rm; deleteDoc(doc(fs, "works", id)).catch(() => { }); deleteDoc(doc(fs, "workImgs", id)).catch(() => { });
  }
};

/* 我的攤位 */
const myBooth = () => booths.find(b => b.sid === sid);
const myWorks = () => works.filter(w => w.sid === sid).sort((a, b) => a.at - b.at);
function renderMy() {
  $("mybooth").hidden = !showMy || role !== "student"; if ($("mybooth").hidden) return;
  if (document.activeElement !== $("myIntro")) $("myIntro").value = myBooth()?.intro || "";
  const ws = myWorks(), box = $("myWorks"); box.innerHTML = "";
  if (!ws.length) box.innerHTML = `<p class="note" style="margin:0">還沒有作品，上傳第一件後你的攤位就會出現在展覽館。</p>`;
  ws.forEach(w => {
    const d = document.createElement("div"); d.className = "mywk";
    d.innerHTML = `<img alt=""><div><strong></strong><div class="note" style="margin:0"></div></div><button class="btn" data-mydel="${esc(w.id)}">刪除</button>`;
    if (w.thumb && w.thumb.startsWith("data:image/")) d.querySelector("img").src = w.thumb;
    d.querySelector("strong").textContent = w.t; d.querySelector(".note").textContent = w.d || ""; box.append(d);
  });
  $("upBtn").disabled = ws.length >= 8; if (ws.length >= 8) $("myMsg").textContent = "每個攤位最多 8 件作品。";
}
$("myBtn").onclick = () => { showMy = true; renderMy(); $("mybooth").scrollIntoView({ block: "start" }); };
$("myClose").onclick = () => { showMy = false; renderMy(); };
$("mySaveIntro").onclick = () => {
  if (!me) return;
  setDoc(doc(fs, "booths", sid), { sid, name: me.name, cls: me.cls || "", seat: me.seat || "", intro: $("myIntro").value.trim().slice(0, 400) })
    .then(() => $("myMsg").textContent = "已儲存介紹").catch(() => $("myMsg").textContent = "儲存失敗，請檢查網路。");
};
async function shrink(file, maxSide, maxBytes) {
  const bmp = await createImageBitmap(file);
  let side = maxSide, q = 0.85, out = "";
  for (let i = 0; i < 8; i++) {
    const k = Math.min(1, side / Math.max(bmp.width, bmp.height)), w = Math.round(bmp.width * k), h = Math.round(bmp.height * k);
    const c = document.createElement("canvas"); c.width = w; c.height = h;
    const g = c.getContext("2d"); g.fillStyle = "#fff"; g.fillRect(0, 0, w, h); g.drawImage(bmp, 0, 0, w, h);
    out = c.toDataURL("image/jpeg", q);
    if (out.length <= maxBytes) return out;
    if (q > 0.6) q -= 0.1; else side = Math.round(side * 0.8);
  }
  return out.length <= maxBytes ? out : "";
}
$("upf").onsubmit = async e => {
  e.preventDefault(); const f = $("upFile").files[0]; if (!f || !me) return;
  if (!/^image\/(png|jpeg|webp)$/.test(f.type)) { $("myMsg").textContent = "只接受 PNG、JPG 或 WebP 圖片。"; return; }
  if (myWorks().length >= 8) return;
  $("upBtn").disabled = true; $("myMsg").textContent = "壓縮並上傳中…";
  try {
    const img = await shrink(f, 1600, 900000), thumb = await shrink(f, 360, 60000);
    if (!img || !thumb) throw new Error("too_big");
    const id = newId();
    await setDoc(doc(fs, "workImgs", id), { sid, img });
    await setDoc(doc(fs, "works", id), { sid, t: $("upT").value.trim().slice(0, 40) || "未命名作品", d: $("upD").value.trim().slice(0, 300), thumb, at: Date.now() });
    if (!myBooth()) await setDoc(doc(fs, "booths", sid), { sid, name: me.name, cls: me.cls || "", seat: me.seat || "", intro: "" });
    $("upf").reset(); $("myMsg").textContent = "上傳完成！";
  } catch (err) { $("myMsg").textContent = err.message === "too_big" ? "圖片太大，壓縮後仍超過限制，請換一張。" : "上傳失敗，請檢查網路後再試。"; }
  $("upBtn").disabled = false; renderMy();
};
$("myWorks").onclick = e => {
  const b = e.target.closest("[data-mydel]"); if (!b) return;
  if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定刪除？"; return; }
  const id = b.dataset.mydel; deleteDoc(doc(fs, "works", id)).catch(() => { }); deleteDoc(doc(fs, "workImgs", id)).catch(() => { });
};

/* ---------- 路由 ---------- */
let pendingBooth = null;
function route() {
  const h = (location.hash || "").slice(1);
  wantTeacher = h === "teacher";
  if (h === "hall") { page = "hall"; openSid = null; }
  else if (h.startsWith("booth-")) { page = "hall"; pendingBooth = h.slice(6); }
  else page = "class";
  render();
}
window.addEventListener("hashchange", route);

/* ---------- 資料訂閱 ---------- */
function applyState(d) {
  S.idx = Math.max(0, Math.min(Math.max(acts.length - 1, 0), +d.idx || 0)); S.running = !!d.running;
  if (S.running) S.endsAt = +d.endsAt || Date.now(); else S.remain = Math.max(0, +d.remain || 0);
}
function clearSubs() { while (unsubs.length) { try { unsubs.pop()(); } catch (e) { } } }
let firstState = true;
function subscribe() {
  clearSubs(); firstState = true;
  unsubs.push(onSnapshot(doc(fs, "live", "acts"), s => { acts = cleanActs(s.exists() ? s.data().list : []); if (S.idx >= acts.length) S.idx = Math.max(0, acts.length - 1); render(); }, () => setConn(false, "無法讀取課堂資料")));
  unsubs.push(onSnapshot(doc(fs, "live", "state"), s => {
    setConn(true, role === "teacher" ? "已連線，學生畫面會跟著你切換" : "已連線，畫面與老師同步");
    if (!s.exists()) return;
    if (role === "teacher" && !firstState) return; firstState = false;
    applyState(s.data()); render(); logEnter(); beat(true);
  }, () => setConn(false, "無法讀取課堂資料")));
  if (role === "student") unsubs.push(onSnapshot(doc(fs, "students", sid), s => {
    if (!s.exists()) { me = null; render(); return; }
    const d = s.data(), first = !me;
    me = { sid: str(d.sid, 20), name: str(d.name, 20), cls: str(d.cls, 20), seat: str(d.seat, 6), createdAt: d.createdAt, updatedAt: d.updatedAt, done: { ...(d.done || {}) }, seen: { ...(d.seen || {}) }, log: Array.isArray(d.log) ? d.log.slice(-400) : [] };
    if (first) { render(); logEnter(); beat(true); } else renderMine();
  }));
  if (role === "teacher") {
    unsubs.push(onSnapshot(collection(fs, "students"), s => { students = s.docs.map(d => { const x = d.data() || {}; return { sid: str(x.sid, 20), name: str(x.name, 20), cls: str(x.cls, 20), seat: str(x.seat, 6), done: x.done || {}, log: Array.isArray(x.log) ? x.log : [], updatedAt: +x.updatedAt || 0 }; }); renderRecords(); }));
    unsubs.push(onSnapshot(collection(fs, "presence"), s => { presence = s.docs.map(d => { const x = d.data() || {}; return { sid: str(x.sid, 20), name: str(x.name, 20), stage: +x.stage || 0, at: +x.at || 0 }; }); if (page === "class") renderRoster(); }));
  }
  unsubs.push(onSnapshot(collection(fs, "booths"), s => { booths = s.docs.map(d => { const x = d.data() || {}; return { sid: d.id, name: str(x.name, 20), cls: str(x.cls, 20), intro: str(x.intro, 400) }; }); if (page === "hall") renderHall(); }));
  unsubs.push(onSnapshot(collection(fs, "works"), s => { works = s.docs.map(d => { const x = d.data() || {}; return { id: d.id, sid: str(x.sid, 20), t: str(x.t, 40), d: str(x.d, 300), thumb: typeof x.thumb === "string" && x.thumb.startsWith("data:image/") ? x.thumb : "", at: +x.at || 0 }; }); if (page === "hall") renderHall(); }));
  unsubs.push(onSnapshot(collection(fs, "comments"), s => { comments = s.docs.map(d => { const x = d.data() || {}; return { id: d.id, booth: str(x.booth, 20), work: str(x.work, 64), by: str(x.by, 128), name: str(x.name, 20), text: str(x.text, 200), stars: Math.max(0, Math.min(5, x.stars | 0)), at: +x.at || 0 }; }); if (page === "hall") renderBooth(); }));
}

async function resolveRole(u) {
  authUser = u; me = null; students = []; presence = [];
  if (!u) { role = null; sid = null; clearSubs(); setConn(false, "尚未登入"); render(); return; }
  const email = (u.email || "").toLowerCase();
  if (TEACHER_EMAILS.map(x => x.toLowerCase()).includes(email)) {
    role = "teacher"; sid = null; if (wantTeacher) { try { location.hash = "class"; } catch (e) { } wantTeacher = false; }
    subscribe(); render(); return;
  }
  let link = null;
  try { const s = await getDoc(doc(fs, "links", u.uid)); if (s.exists()) link = s.data(); } catch (e) { }
  if (link && /^[a-z0-9]{1,20}$/.test(link.sid || "")) { role = "student"; sid = link.sid; if (wantTeacher) { try { location.hash = "class"; } catch (e) { } wantTeacher = false; } subscribe(); render(); return; }
  role = "pending"; sid = null; clearSubs(); setConn(false, "尚未完成學號綁定");
  const pw = email.endsWith("@" + STUDENT_DOMAIN);
  $("pfSid").value = pw ? email.slice(0, -(STUDENT_DOMAIN.length + 1)) : ""; $("pfSid").readOnly = pw;
  if (!$("pfName").value && u.displayName) $("pfName").value = str(u.displayName, 20);
  render();
}

route();
if (auth) {
  setConn(false, "連線中…");
  onAuthStateChanged(auth, u => { if (!registering) resolveRole(u); });
} else { setConn(false, "尚未設定 Firebase"); }
