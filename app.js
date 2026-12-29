import { initializeApp } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js";
import { getAuth, onAuthStateChanged, signInWithEmailAndPassword, createUserWithEmailAndPassword, signOut, GoogleAuthProvider, signInWithPopup } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js";
import { getFirestore, doc as fdoc, getDoc, getDocs, setDoc, deleteDoc, addDoc, collection as fcol, onSnapshot, query, where, writeBatch, waitForPendingWrites } from "https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js";
import { firebaseConfig, TEACHER_EMAILS, STUDENT_DOMAIN } from "./firebase-config.js";
import { MAP, SLOTS, SLOT_ORDER, MARKS, cityIcon, mapSvg, roadPoints, standAt } from "./country.js";

/* ---------- 目前在哪一座城市（課程） ----------
   每座城市有自己的網址：/illustrator/、/office/…；最外層 / 是國家地圖。
   網址名稱就是城市代號，只有原本的 Illustrator 課例外：代號是 main，網址是 illustrator，資料留在資料庫原本的位置。
   其他城市的資料都放在 courses/{城市代號}/ 底下，課堂、作業規劃、展覽館、成績互不影響。
   換城市會重新載入頁面，避免兩門課的資料混在一起。 */
const MAIN = "main", MAIN_SLUG = "illustrator", okCid = c => typeof c === "string" && /^[a-z0-9]{2,8}$/.test(c);
const BASE = new URL(".", import.meta.url).pathname; // 網站最外層
const slug = location.pathname.slice(BASE.length).split("/")[0].toLowerCase();
const inCity = slug === MAIN_SLUG || (okCid(slug) && slug !== MAIN); // false：在國家地圖
const cid = inCity && slug !== MAIN_SLUG ? slug : MAIN;
const slugOf = c => c === MAIN ? MAIN_SLUG : c;
if (slug && !inCity) location.replace(BASE);
const GLOBAL_COLS = new Set(["claims", "links", "admins", "courses", "booths", "works", "workImgs", "comments"]);
const inRoot = c => cid === MAIN || GLOBAL_COLS.has(c);
const doc = (f, c, ...rest) => typeof c !== "string" ? fdoc(f) : inRoot(c) ? fdoc(f, c, ...rest) : fdoc(f, "courses", cid, c, ...rest);
const collection = (f, c) => inRoot(c) ? fcol(f, c) : fcol(f, "courses", cid, c);
const cityDoc = (c, col, id) => c === MAIN ? fdoc(fs, col, id) : fdoc(fs, "courses", c, col, id);

/* ---------- 共用小工具 ---------- */
const $ = id => document.getElementById(id);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const safeUrl = u => typeof u === "string" && /^https:\/\/\S+$/.test(u) ? u : "";
const str = (v, n) => String(v ?? "").slice(0, n);
const pad = n => String(n).padStart(2, "0");
const newId = () => "a" + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
const dt = ms => { if (!ms) return ""; const d = new Date(ms); return `${d.getMonth() + 1}/${d.getDate()} ${pad(d.getHours())}:${pad(d.getMinutes())}`; };
const starTxt = n => "★".repeat(n) + "☆".repeat(5 - n);
const KC = { "講解": "", "Wordwall": "w", "表單": "f", "實作": "h", "規劃表": "w", "文字雲": "c", "配對": "m" };
const ls = { get(k, d) { try { const v = localStorage.getItem(k); return v ? JSON.parse(v) : d; } catch (e) { return d; } }, set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch (e) { } } };
const cleanActs = l => Array.isArray(l) ? l.slice(0, 30).map((a, i) => ({ id: /^[\w-]{1,40}$/.test(a.id || "") ? a.id : "x" + i, t: str(a.t, 40) || "未命名活動", k: KC[a.k] !== undefined ? a.k : "講解", d: str(a.d, 300), u: safeUrl(a.u), l: /^[\w-]{1,40}$/.test(a.l || "") ? a.l : "", m: Math.max(1, Math.min(120, Math.round(+a.m) || 5)), ...(a.k === "配對" ? { p: cleanPairs(a.p) } : {}) })) : [];
const sidEmail = sid => sid.toLowerCase() + "@" + STUDENT_DOMAIN;

/* ---------- 狀態 ---------- */
let country = { name: "課程王國" }, courses = [], joined = new Set(), joinedReady = false; // 國家、城市（課程）、我加入的城市
let acts = [], S = { idx: 0, running: false, remain: 0, endsAt: 0 };
let role = null, sid = null, authUser = null, me = null, page = "class", wantTeacher = false;
let students = [], allStudents = [], presence = [], works = [], comments = [];
/* 學期：現有資料沒有學期欄位的，一律視為 115-1 */
const DEF_TERM = "115-1", okTerm = t => typeof t === "string" && /^[0-9A-Za-z_-]{1,12}$/.test(t);
let curTerm = DEF_TERM, termList = [DEF_TERM], viewTerm = null, hallTerm = null;
const tOf = x => okTerm(x && x.term) ? x.term : DEF_TERM;
const sTerms = x => Array.isArray(x.terms) && x.terms.filter(okTerm).length ? x.terms.filter(okTerm) : [DEF_TERM];
const vTerm = () => viewTerm || curTerm;
let hallI = 0, openSid = null, showMy = false, lastHalls = null;
const imgCache = new Map(), visited = new Set(ls.get("ai-visited", []));
const unsubs = [];

const cur = () => acts[S.idx] || { id: "none", t: "老師尚未安排活動", k: "講解", d: "請稍候，老師準備好後畫面會自動更新。", u: "", m: 5 };
const remainMs = () => S.running ? Math.max(0, S.endsAt - Date.now()) : S.remain;
const fmt = ms => { const s = Math.ceil(ms / 1000); return pad(Math.floor(s / 60)) + ":" + pad(s % 60); };

/* ---------- Firebase ---------- */
const configured = firebaseConfig.apiKey && !/請貼上/.test(firebaseConfig.apiKey);
let auth = null, fs = null, fbApp = null;
if (configured) { fbApp = initializeApp(firebaseConfig); auth = getAuth(fbApp); fs = getFirestore(fbApp); }
else { $("cfgWarn").hidden = false; }

function setConn(on, t) { $("cdot").classList.toggle("on", on); $("ctext").textContent = t; }

/* ---------- 課堂畫面 ---------- */
function renderStage() {
  const a = cur(), u = safeUrl(a.u), ms = remainMs();
  const wcKeep = $("wcWrap"), mgKeep = $("mgWrap"), hadFocus = document.activeElement && document.activeElement.id === "wcIn";
  const html = `<span class="kind ${KC[a.k] || ""}">${acts.length ? `第 ${S.idx + 1} 關 · ` : ""}${esc(a.k)}</span>
   <h3>${esc(a.t)}</h3><p>${esc(a.d)}</p>
   ${acts.length ? `<div class="timer${a.k === "文字雲" || a.k === "配對" ? " sm" : ""}" id="tm"></div><div class="paused" id="ps"></div>` : ""}
   <div style="margin-top:14px">${a.k === "規劃表" ? (a.l && allLessons.some(x => x.id === a.l) ? `<a class="go" href="#plan-${esc(a.l)}">開啟規劃表</a>` : `<span class="nolink">老師尚未指定規劃表</span>`) : u ? `<a class="go" href="${esc(u)}" target="_blank" rel="noopener">開啟${a.k === "Wordwall" ? "遊戲" : a.k === "表單" ? "表單" : "連結"}</a>` : (a.k === "Wordwall" || a.k === "表單" ? `<span class="nolink">老師尚未設定連結</span>` : "")}</div>`;
  // 內容沒變就不重畫，避免學生點擊時按鈕被換掉（點了沒反應）
  if ($("stage")._h === html) { if (a.k === "配對") renderMatch(); if (a.k === "文字雲") renderCloud(); tick(); return; }
  $("stage").innerHTML = html; $("stage")._h = html;
  if (a.k === "配對" && acts.length) { $("stage").append(mgKeep && mgKeep.dataset.act === a.id ? mgKeep : Object.assign(document.createElement("div"), { className: "mgwrap", id: "mgWrap" })); $("mgWrap").dataset.act = a.id; renderMatch(); }
  if (a.k === "文字雲" && acts.length) { $("stage").append(wcKeep && wcKeep.dataset.act === a.id ? wcKeep : Object.assign(document.createElement("div"), { className: "wcwrap", id: "wcWrap" })); wcLast = ""; renderCloud(); if (hadFocus && $("wcIn")) $("wcIn").focus(); }
  tick();
}
/* ---------- 配對遊戲 ---------- */
let matches = [], mg = null, mgOpen = new Set(); // mg：目前這一局 { act, left, right, done:Set, sel, miss, t0, ms, end }
const parsePairs = txt => String(txt || "").split(/\r?\n/).map(l => { l = l.trim(); if (!l) return null; let p = l.includes("\t") ? l.split("\t") : /[=＝]/.test(l) ? l.split(/\s*[=＝]\s*/) : l.split(/\s*[,，]\s*/); p = p.map(x => x.trim()).filter(Boolean); return p.length >= 2 ? { a: str(p[0], 40), b: str(p[1], 40) } : null; }).filter(Boolean).slice(0, 20);
const cleanPairs = p => Array.isArray(p) ? p.filter(x => x && typeof x === "object").map(x => ({ a: str(x.a, 40).trim(), b: str(x.b, 40).trim() })).filter(x => x.a && x.b).slice(0, 20) : [];
const shuf = a => { a = a.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const fmtT = ms => { const s = Math.max(0, ms) / 1000; return Math.floor(s / 60) + ":" + pad(Math.floor(s % 60)) + "." + Math.floor((s * 10) % 10); };
const mgScore = r => r && r.n ? Math.round(100 * r.n / (r.n + r.miss)) : 0;
const mgBetter = (a, b) => !b || a.miss < b.miss || (a.miss === b.miss && a.ms < b.ms);
const mgHist = (m, n) => `<ol class="mghl">${m.h.map(y => `<li>${mgScore({ n, miss: y.miss })}% · 錯 ${y.miss} · ${fmtT(y.ms)} <small>${dt(y.at)}</small></li>`).join("")}</ol>`;
function mgBoardRank(rank) {
  if (!rank.length) return "";
  const me_ = rank.findIndex(m => m.sid === sid), show = rank.map((m, i) => [m, i]).filter(([m, i]) => i < 10 || i === me_);
  return `<div class="mgrank"><div class="mgrh">全班排名 <small>共 ${rank.length} 人完成 · 只顯示暱稱</small></div><ol>${show.map(([m, i]) => `${i === me_ && i >= 10 ? `<li class="gap">⋯</li>` : ""}<li class="${i === me_ ? "me" : ""}"><span class="r">${i < 3 ? ["🥇", "🥈", "🥉"][i] : i + 1}</span><span class="nm">${esc(m.nick || "匿名同學")}${i === me_ ? " <b>（我）</b>" : ""}</span><span>${mgScore(m)}%</span><span>錯 ${m.miss}</span><span>${fmtT(m.ms)}</span></li>`).join("")}</ol></div>`;
}
const mgRank = aid => matches.filter(m => m.act === aid && m.n).sort((a, b) => a.miss - b.miss || a.ms - b.ms);
function mgBoard() {
  const sel = mg.sel;
  return `<div class="mgtop"><span>配對 <b>${mg.done.size}</b> / ${mg.left.length}</span><span>錯誤 <b id="mgMiss">${mg.miss}</b> 次</span><span>用時 <b id="mgT">${fmtT(Date.now() - mg.t0)}</b></span></div>
   <div class="mgboard">${["left", "right"].map(side => `<div class="mgcol">${mg[side].map(i => `<button type="button" class="mgc${mg.done.has(i) ? " ok" : ""}${sel && sel.side === side && sel.i === i ? " on" : ""}" data-mg="${side}:${i}"${mg.done.has(i) ? " disabled" : ""}>${esc(mg.pairs[i][side === "left" ? "a" : "b"])}</button>`).join("")}</div>`).join("")}</div>`;
}
const mgSet = (box, html) => { if (box && box._h !== html) { box.innerHTML = html; box._h = html; } };
function renderMatch() {
  const box = $("mgWrap"), a = cur(); if (!box || a.k !== "配對") return;
  const pairs = cleanPairs(a.p);
  if (!pairs.length) { mgSet(box, `<p class="note">老師還沒輸入配對題目。</p>`); return; }
  const rank = mgRank(a.id), pos = new Map(rank.map((m, i) => [m.sid, i + 1]));
  if (role === "teacher") {
    const name = s => { const x = allStudents.find(y => y.sid === s); return x ? x.name : ""; }, cls = s => { const x = allStudents.find(y => y.sid === s); return x ? x.cls : ""; };
    mgSet(box, `<div class="row" style="justify-content:space-between;margin:0"><span class="note" style="margin:0">共 ${pairs.length} 組 · 已完成 <b>${rank.length}</b> 人</span><span class="row"><button class="btn" type="button" id="mgCsv">複製全部成績 CSV</button><button class="btn" type="button" id="mgClr">清空成績</button></span></div>
      ${rank.length ? `<div class="scroll"><table class="mgt"><thead><tr><th>名次</th><th>姓名</th><th>班級</th><th>最佳正確率</th><th>錯誤</th><th>最佳用時</th><th>每次成績</th></tr></thead><tbody>${rank.map((m, i, _, n = m.n) => `<tr${i < 3 ? ` class="top${i + 1}"` : ""}><td>${i < 3 ? ["🥇", "🥈", "🥉"][i] : i + 1}</td><td>${esc(name(m.sid) || m.sid)}${m.nick ? `<br><small class="note">${esc(m.nick)}</small>` : ""}</td><td>${esc(cls(m.sid))}</td><td>${mgScore(m)}%</td><td>${m.miss}</td><td>${fmtT(m.ms)}</td><td>${m.h.length > 1 ? `<details class="mgh" data-mgh="${esc(m.sid)}"${mgOpen.has(m.sid) ? " open" : ""}><summary>${m.tries} 次</summary>${mgHist(m, n)}</details>` : `${m.tries} 次`}</td></tr>`).join("")}</tbody></table></div>` : `<p class="note" style="text-align:center;margin:24px 0">還沒有人完成。學生完成後成績會即時出現在這裡。</p>`}
      <details class="mgprev"><summary>查看題目（${pairs.length} 組）</summary><ol>${pairs.map(p => `<li>${esc(p.a)} ↔ ${esc(p.b)}</li>`).join("")}</ol></details>`);
    return;
  }
  if (role !== "student" || !sid) { mgSet(box, ""); return; }
  const mine = matches.find(m => m.act === a.id && m.sid === sid);
  if (mg && mg.act === a.id && !mg.end) { if (!box.querySelector(".mgboard")) mgSet(box, mgBoard()); return; }
  const last = mg && mg.act === a.id && mg.end ? mg : null;
  mgSet(box, `${last ? `<div class="mgres"><div class="big">🎉 完成！</div><div class="mgnums"><span><b>${mgScore(last)}%</b>正確率</span><span><b>${last.miss}</b>錯誤</span><span><b>${fmtT(last.ms)}</b>用時</span></div>${last.saveErr ? `<p class="warn">成績沒有存到，請檢查網路後再玩一次。</p>` : ""}</div>` : `<p style="margin:0">把左邊和右邊相同意思的卡片配成一對：先點左邊，再點右邊。按「開始」後才開始計時。</p>`}
    ${last || (mine && mine.n) ? mgBoardRank(rank) : ""}
    ${mine && mine.n ? `<p class="note" style="margin:0">我的最佳成績：正確率 ${mgScore(mine)}%，錯誤 ${mine.miss} 次，用時 ${fmtT(mine.ms)}${pos.get(sid) ? `，目前第 <b>${pos.get(sid)}</b> 名（共 ${rank.length} 人完成）` : ""}。</p>${mine.h.length ? `<details class="mgh"${mine.h.length <= 5 ? " open" : ""}><summary>我的每次成績（${mine.tries} 次）</summary>${mgHist(mine, mine.n)}</details>` : ""}` : ""}
    <div><button class="btn p big" type="button" id="mgGo">${last || (mine && mine.n) ? "再玩一次" : "開始"}</button></div>`);
}
function mgStart() {
  const a = cur(), pairs = cleanPairs(a.p); if (!pairs.length) return;
  const idx = pairs.map((_, i) => i);
  mg = { act: a.id, pairs, left: shuf(idx), right: shuf(idx), done: new Set(), sel: null, miss: 0, t0: Date.now(), ms: 0, end: false };
  mgSet($("mgWrap"), mgBoard());
}
async function mgFinish() {
  mg.end = true; mg.ms = Date.now() - mg.t0; mg.n = mg.pairs.length;
  const a = cur(), mine = matches.find(m => m.act === a.id && m.sid === sid), r = { n: mg.n, miss: Math.min(9999, mg.miss), ms: Math.min(3600000, Math.round(mg.ms)) };
  const best = mine && mine.n && !mgBetter(r, mine) ? { n: mine.n, miss: mine.miss, ms: mine.ms } : r;
  renderMatch();
  const h = ((mine && mine.h) || []).concat({ miss: r.miss, ms: r.ms, at: Date.now() }).slice(-50);
  try { await setDoc(doc(fs, "matches", a.id + "__" + sid), { act: a.id, sid, nick: str((me && me.nick) || "", 20), ...best, tries: Math.min(999, ((mine && mine.tries) || 0) + 1), h, at: Date.now() }); }
  catch (e) { mg.saveErr = true; renderMatch(); }
}
document.addEventListener("click", e => {
  if (!(e.target instanceof Element)) return;
  if (e.target.closest("#mgGo")) { mgStart(); return; }
  const c = e.target.closest("[data-mg]");
  if (c && mg && !mg.end) {
    const [side, i] = c.dataset.mg.split(":"), n = +i; if (mg.done.has(n)) return;
    if (!mg.sel || mg.sel.side === side) { mg.sel = mg.sel && mg.sel.side === side && mg.sel.i === n ? null : { side, i: n }; }
    else if (mg.sel.i === n) { mg.done.add(n); mg.sel = null; }
    else { mg.miss++; const other = $("mgWrap").querySelector(`[data-mg="${mg.sel.side}:${mg.sel.i}"]`); mg.sel = null; mgSet($("mgWrap"), mgBoard()); [c.dataset.mg, other && other.dataset.mg].forEach(k => { const b = k && $("mgWrap").querySelector(`[data-mg="${k}"]`); if (b) b.classList.add("bad"); }); return; }
    mgSet($("mgWrap"), mgBoard());
    if (mg.done.size === mg.pairs.length) mgFinish();
    return;
  }
  if (e.target.id === "mgClr") { const b = e.target; if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定清空？"; return; } const a = cur(); matches.filter(m => m.act === a.id).forEach(m => deleteDoc(doc(fs, "matches", m.id)).catch(() => { })); return; }
  if (e.target.id === "mgCsv") {
    const a = cur(), q = v => '"' + String(v ?? "").replace(/"/g, '""') + '"', st = s => allStudents.find(y => y.sid === s) || {};
    const lines = [["名次", "學號", "姓名", "班級", "第幾次", "正確率", "錯誤次數", "用時（秒）", "時間", "是否最佳"].map(q).join(",")].concat(mgRank(a.id).flatMap((m, i) => (m.h.length ? m.h : [{ miss: m.miss, ms: m.ms, at: 0 }]).map((y, j) => [i + 1, m.sid, st(m.sid).name, st(m.sid).cls, j + 1, mgScore({ n: m.n, miss: y.miss }) + "%", y.miss, (y.ms / 1000).toFixed(1), y.at ? dt(y.at) : "", y.miss === m.miss && y.ms === m.ms ? "是" : ""].map(q).join(","))));
    navigator.clipboard.writeText(lines.join("\n")).then(() => { e.target.textContent = "已複製"; }, () => { e.target.textContent = "複製失敗"; });
  }
});

/* ---------- 文字雲 ---------- */
let clouds = [], wcSeen = [new Set(), new Set()], wcLast = "";
const WCC = ["#18b7be", "var(--ink)", "#178ca4", "#7a4cd9", "#1a7f4a", "#d94f8a", "#2a8fa0", "#c0392b"];
const normW = w => String(w || "").trim().replace(/\s+/g, " ").slice(0, 20);
const wKey = w => w.toLowerCase();
function cloudCounts(aid) {
  const m = new Map();
  for (const c of clouds.filter(c => c.act === aid)) for (const w of c.words) { const k = wKey(w); const e = m.get(k) || { w, n: 0 }; e.n++; m.set(k, e); }
  return [...m.values()].sort((a, b) => b.n - a.n || a.w.localeCompare(b.w, "zh-Hant"));
}
function cloudHTML(aid, big) {
  const list = cloudCounts(aid).slice(0, 80); if (!list.length) return `<p class="note" style="text-align:center;margin:30px 0">還沒有人送出關鍵字，等大家輸入後會即時出現在這裡。</p>`;
  const max = list[0].n, min = list[list.length - 1].n, out = [];
  list.forEach((e, i) => { if (i % 2) out.push(e); else out.unshift(e); }); // 大的字在中間
  const h = s => { let x = 0; for (const c of s) x = (x * 31 + c.codePointAt(0)) >>> 0; return x; };
  const seen = wcSeen[big ? 1 : 0], now = new Set(out.map(e => wKey(e.w))); wcSeen[big ? 1 : 0] = now;
  return `<div class="wcloud${big ? " big" : ""}">${out.map(e => { const t = max === min ? 0.6 : (e.n - min) / (max - min); const fs = Math.round((big ? 22 : 15) + Math.pow(t, 0.8) * (big ? 82 : 42)); const k = h(e.w); return `<span${seen.has(wKey(e.w)) ? "" : ` class="nw"`} style="font-size:${fs}px;color:${WCC[k % WCC.length]};font-weight:${t > 0.5 ? 900 : t > 0.2 ? 700 : 500}${k % 7 === 0 && !big ? ";writing-mode:vertical-rl" : ""}" title="${esc(e.w)}：${e.n} 人">${esc(e.w)}</span>`; }).join("")}</div>`;
}
function renderCloud() {
  const box = $("wcWrap"), a = cur(); if (!box || a.k !== "文字雲") return;
  const mine = role === "student" && sid ? clouds.find(c => c.act === a.id && c.sid === sid) : null, mw = mine ? mine.words : [];
  const people = clouds.filter(c => c.act === a.id && c.words.length).length;
  // 外框只建一次，之後只更新內容，避免打字（尤其是注音輸入）時被打斷
  if (box.dataset.act !== a.id || box.dataset.role !== String(role)) {
    box.dataset.act = a.id; box.dataset.role = String(role);
    box.innerHTML = `<div id="wcCloud"></div>
      <div class="row" style="justify-content:space-between;margin:0"><span class="note" style="margin:0" id="wcPpl"></span>${role === "teacher" ? `<span class="row"><button class="btn" type="button" id="wcFull">全螢幕投影</button><button class="btn" type="button" id="wcClr">清空</button></span>` : ""}</div>
      ${role === "student" ? `<form class="wcform" id="wcF"><input id="wcIn" maxlength="20" autocomplete="off" aria-label="輸入關鍵字"><button class="btn p" type="submit" id="wcGo">送出</button></form><div class="wcmine" id="wcMine"></div>` : ""}`;
  }
  if ($("wcIn")) { const full = mw.length >= 3; $("wcIn").disabled = full; $("wcGo").disabled = full; $("wcIn").placeholder = full ? "最多 3 個，可先刪掉再輸入" : "輸入一個關鍵字，按送出"; }
  if ($("wcMine")) $("wcMine").innerHTML = mw.length ? `我送出的：${mw.map((w, i) => `<span class="chip">${esc(w)} <button type="button" class="lnk" data-wcx="${i}" aria-label="刪除 ${esc(w)}">✕</button></span>`).join(" ")}` : `每人最多 3 個關鍵字。`;
  $("wcPpl").textContent = `${people} 人參與`;
  const sig = a.id + "#" + cloudCounts(a.id).map(e => e.w + e.n).join("|");
  if (sig !== wcLast) { wcLast = sig; $("wcCloud").innerHTML = cloudHTML(a.id); if ($("wcFS") && !$("wcFS").hidden) $("wcFSc").innerHTML = cloudHTML(a.id, true); }
}
document.addEventListener("submit", async e => {
  if (e.target.id !== "wcF") return; e.preventDefault();
  const a = cur(), w = normW($("wcIn").value); if (!w || !sid) return;
  const mine = clouds.find(c => c.act === a.id && c.sid === sid), words = mine ? mine.words.slice() : [];
  if (words.length >= 3) return; if (!words.some(x => wKey(x) === wKey(w))) words.push(w);
  $("wcIn").value = "";
  try { await setDoc(doc(fs, "clouds", a.id + "__" + sid), { act: a.id, sid, words, at: Date.now() }); } catch (err) { $("wcIn").value = w; $("wcIn").placeholder = "沒有送出，請檢查網路"; }
});
document.addEventListener("click", e => {
  const x = e.target.closest("[data-wcx]"), a = cur();
  if (x && sid) { const mine = clouds.find(c => c.act === a.id && c.sid === sid); if (!mine) return; const words = mine.words.filter((_, i) => i !== +x.dataset.wcx); setDoc(doc(fs, "clouds", a.id + "__" + sid), { act: a.id, sid, words, at: Date.now() }).catch(() => { }); return; }
  if (e.target.id === "wcFull") { $("wcFS").hidden = false; $("wcFSt").textContent = a.t; $("wcFSc").innerHTML = cloudHTML(a.id, true); try { $("wcFS").requestFullscreen && $("wcFS").requestFullscreen().catch(() => { }); } catch (err) { } return; }
  if (e.target.id === "wcFSx") { $("wcFS").hidden = true; try { document.fullscreenElement && document.exitFullscreen(); } catch (err) { } return; }
  if (e.target.id === "wcClr") { const b = e.target; if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定清空？"; return; } clouds.filter(c => c.act === a.id).forEach(c => deleteDoc(doc(fs, "clouds", c.id)).catch(() => { })); }
});
document.addEventListener("toggle", e => { const d = e.target; if (d instanceof Element && d.dataset && d.dataset.mgh) d.open ? mgOpen.add(d.dataset.mgh) : mgOpen.delete(d.dataset.mgh); }, true);
document.addEventListener("keydown", e => { if (e.key === "Escape" && $("wcFS") && !$("wcFS").hidden) $("wcFS").hidden = true; });
document.addEventListener("fullscreenchange", () => { if (!document.fullscreenElement && $("wcFS")) $("wcFS").hidden = true; });
function tick() {
  const t = $("tm"); if (!t) return; const ms = remainMs();
  t.textContent = fmt(ms); t.classList.toggle("low", ms < 60000 && ms > 0);
  $("ps").textContent = ms === 0 ? "時間到！" : S.running ? "倒數進行中" : "等待老師開始";
  if (mg && !mg.end && $("mgT")) $("mgT").textContent = fmtT(Date.now() - mg.t0);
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
let clsEd = null, clsVal = "", seatVal = "";
// 老師修改學生班級：同步更新學生資料與展覽館攤位
async function saveCls(sid0, v, sv) {
  const cls = v.trim().slice(0, 20), seat = String(sv ?? "").trim().slice(0, 6);
  await setDoc(doc(fs, "students", sid0), { cls, seat, updatedAt: Date.now() }, { merge: true });
  const gx = await getDoc(doc(fs, "gidOf", sid0)).catch(() => null);
  if (gx && gx.exists() && okId(gx.data().g)) {
    const g = gx.data().g; await setDoc(doc(fs, "gal", g), { cls }, { merge: true });
    for (const w of works.filter(w => w.g === g && w.term === curTerm)) await setDoc(doc(fs, "gworks", w.id), { cls }, { merge: true }).catch(() => { });
  }
}
function renderRecords() {
  if (role !== "teacher") return;
  const ae = document.activeElement; if (ae && ae.dataset && ae.dataset.clsin) { if (ae.dataset.clsin === "seat") seatVal = ae.value; else clsVal = ae.value; }
  const tb = $("recBody"); tb.innerHTML = ""; const rows = recRows();
  $("recNote").textContent = students.length ? `共 ${students.length} 位學生註冊${rows.length !== students.length ? `，符合搜尋 ${rows.length} 位` : ""}。` : "還沒有學生註冊。";
  rows.forEach(s => {
    const tr = document.createElement("tr"), done = s.done || {}, n = acts.filter(a => done[a.id]).length;
    const cell = txt => { const td = document.createElement("td"); td.textContent = txt; tr.append(td); return td; };
    cell(s.sid); const nc = cell(s.name); nc.insertAdjacentHTML("afterbegin", `<span class="mav rav">${avHtml(s.av)}</span>`);
    const cc = cell("");
    if (clsEd === s.sid) {
      const inp = document.createElement("input"); inp.value = clsVal; inp.maxLength = 20; inp.dataset.clsin = "1"; inp.setAttribute("aria-label", s.name + " 的班級"); inp.placeholder = "班級"; inp.style.cssText = "min-width:8em;margin-bottom:4px";
      const si = document.createElement("input"); si.value = seatVal; si.maxLength = 6; si.dataset.clsin = "seat"; si.inputMode = "numeric"; si.placeholder = "座號"; si.setAttribute("aria-label", s.name + " 的座號"); si.style.cssText = "width:6em;margin-bottom:4px";
      const ok = document.createElement("button"), no = document.createElement("button"); ok.className = "btn p"; no.className = "btn"; ok.textContent = "儲存"; no.textContent = "取消"; ok.style.marginRight = "6px";
      const done = () => { clsEd = null; renderRecords(); };
      ok.onclick = () => { ok.disabled = true; ok.textContent = "儲存中…"; saveCls(s.sid, inp.value, si.value).then(done).catch(() => { ok.disabled = false; ok.textContent = "儲存失敗，再試一次"; }); };
      no.onclick = done; inp.onkeydown = si.onkeydown = e => { if (e.key === "Enter") ok.click(); if (e.key === "Escape") done(); };
      cc.append(inp, si, ok, no); if (ae && ae.dataset && ae.dataset.clsin) setTimeout(() => (ae.dataset.clsin === "seat" ? si : inp).focus(), 0);
    } else {
      const sp = document.createElement("span"); sp.textContent = (s.cls || "（未填）") + (s.seat ? ` · ${s.seat} 號` : ""); if (!s.cls) sp.style.color = "var(--mut)";
      const eb = document.createElement("button"); eb.className = "lnk"; eb.textContent = "修改"; eb.style.marginLeft = "6px"; eb.setAttribute("aria-label", "修改 " + s.name + " 的班級和座號");
      eb.onclick = () => { clsEd = s.sid; clsVal = s.cls || ""; seatVal = s.seat || ""; renderRecords(); const i = $("recBody").querySelector("[data-clsin]"); if (i) { i.focus(); i.select(); } };
      cc.append(sp, eb);
    }
    const c = cell(`${n} / ${acts.length}`), m = document.createElement("div"), i = document.createElement("i");
    m.className = "meter"; i.style.width = (acts.length ? n / acts.length * 100 : 0) + "%"; m.append(i); c.append(m);
    cell(dt(s.updatedAt));
    const td = document.createElement("td"), det = document.createElement("details"), sm = document.createElement("summary"); sm.textContent = "查看"; det.append(sm);
    const ul = document.createElement("ul"); ul.className = "hist";
    (s.log || []).slice().reverse().slice(0, 80).forEach(e => {
      const li = document.createElement("li"), t = document.createElement("time"), d = document.createElement("div");
      t.textContent = dt(e.at); d.textContent = (e.ev === "done" ? "完成 " : e.ev === "reg" ? "註冊 " : e.ev === "name" ? "改名 " : "進入 ") + str(e.t, 40); if (e.ev === "done") d.className = "ok";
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

/* ---------- 學期列 ---------- */
let termReady = false, termNewOpen = false;
function renderTermBar() {
  const tv = role === "teacher", sv = role === "student" && page === "plan";
  const stuTerms = [...new Set([curTerm, ...allLessons.filter(l => l.open || planOf(sid, l.id)).map(tOf)])];
  const show = (tv && page !== "hall") || (sv && stuTerms.length > 1);
  $("termBar").hidden = !show; if (!show) return;
  const opts = tv ? termList : stuTerms.sort();
  $("termSel").innerHTML = [...new Set([...opts, vTerm()])].sort().reverse().map(t => `<option value="${esc(t)}"${t === vTerm() ? " selected" : ""}>${esc(t)} 學期${t === curTerm ? "（本學期）" : ""}</option>`).join("");
  $("termCur").textContent = tv ? `學生目前使用：${curTerm} 學期` : "";
  $("termSet").hidden = !tv || vTerm() === curTerm || staffRole === "ta";
  $("termNew").hidden = !tv || staffRole === "ta" || termNewOpen; $("termNewF").hidden = !termNewOpen;
}
$("termSel").onchange = e => { viewTerm = e.target.value; pSel = null; pvSel = null; mxLesson = null; qLesson = null; applyTerm(); renderTermBar(); render(); };
$("termNew").onclick = () => { termNewOpen = true; renderTermBar(); $("termIn").value = guessNext(curTerm); $("termIn").focus(); };
$("termCancel").onclick = () => { termNewOpen = false; renderTermBar(); };
const guessNext = t => { const m = /^(\d+)-(\d)$/.exec(t); return m ? (m[2] === "1" ? `${m[1]}-2` : `${+m[1] + 1}-1`) : ""; };
async function setCurTerm(t, add) {
  const list = [...new Set([...termList, t])].sort();
  await setDoc(doc(fs, "live", "term"), { cur: t, list }, { merge: true });
}
$("termNewF").onsubmit = e => {
  e.preventDefault(); const t = $("termIn").value.trim();
  if (!okTerm(t)) { $("termErr").textContent = "學期名稱只能用數字、英文和 -，例如 115-2。"; return; }
  if (termList.includes(t)) { $("termErr").textContent = "這個學期已經存在。"; return; }
  $("termErr").textContent = "";
  setCurTerm(t).then(() => { termNewOpen = false; viewTerm = t; applyTerm(); renderTermBar(); render(); }).catch(() => $("termErr").textContent = "建立失敗，請檢查網路。");
};
$("termSet").onclick = e => { const b = e.currentTarget; if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = `確定讓學生改用 ${vTerm()}？`; return; } b.dataset.sure = ""; b.textContent = "設為本學期"; setCurTerm(vTerm()).catch(() => { }); };

/* ---------- 版面切換 ---------- */
function render() {
  const hp = page === "hall", pp = page === "plan", tv = role === "teacher";
  const cp = page === "map", lp = page === "login", gate = !cp && !lp && ((role === "student" && !joined.has(cid) && !hp) || (coursesReady && city().missing));
  $("country").hidden = !cp; $("gate").hidden = !gate; $("bmain").classList.toggle("wide", cp); document.body.classList.toggle("sky", cp); $("statusRow").hidden = cp;
  $("tabW").setAttribute("aria-pressed", cp); $("tabL").hidden = !!role || !(cp || lp); $("tabL").setAttribute("aria-pressed", lp);
  renderBrand(cp || lp); if (!cp) cShown = false;
  $("tabC").textContent = tv ? "教師控制台" : role ? "課堂" : "登入／課堂";
  $("tabC").setAttribute("aria-pressed", !hp && !pp && !(page === "me" && role === "student" && me)); $("tabH").setAttribute("aria-pressed", hp); $("tabP").setAttribute("aria-pressed", pp);
  $("tabP").hidden = cp || lp || !(role === "teacher" || role === "student"); $("tabC").hidden = $("tabH").hidden = cp || lp;
  const mp = page === "me" && role === "student" && !!me;
  $("who").textContent = tv ? (RL[staffRole] || "老師") : "";
  $("tabMe").hidden = !(role === "student" && me); $("tabMe").setAttribute("aria-pressed", mp);
  if (role === "student" && me) { $("chipAv").innerHTML = avHtml(me.av); $("chipName").textContent = me.name; $("tabMe").title = `${me.name}（${me.sid}）· 我的個人資料`; }
  $("mepage").hidden = !mp;
  $("logout").hidden = !role;
  if (cp) {
    for (const k of ["auth", "tauth", "profile", "hall", "plan", "main", "manage", "records", "mepage", "termBar"]) $(k).hidden = true;
    rtLeave(); if (fsOn) exitFs(); renderCountry(); return;
  }
  if (gate) {
    for (const k of ["auth", "tauth", "profile", "hall", "plan", "main", "manage", "records", "mepage", "termBar"]) $(k).hidden = true;
    rtLeave(); if (fsOn) exitFs(); renderGate(); return;
  }
  const pend = role === "pending", needLogin = !role || pend;
  $("auth").hidden = !!role || wantTeacher || hp;
  $("tauth").hidden = !!role || !wantTeacher || hp;
  $("profile").hidden = !pend || hp;
  $("hall").hidden = !hp;
  $("plan").hidden = !pp || needLogin || (role === "student" && !me);
  $("main").hidden = hp || pp || needLogin || (role === "student" && !me);
  $("teacher").hidden = !tv; $("manage").hidden = hp || pp || !tv; $("records").hidden = hp || pp || !tv; $("main").classList.toggle("t", tv);
  if (mp) { $("plan").hidden = $("main").hidden = $("manage").hidden = $("records").hidden = true; $("title").textContent = "我的個人資料"; $("subt").textContent = "在這裡修改姓名、頭像和展覽館暱稱。學號、班級和座號不能自行修改。"; renderTermBar(); renderMePage(); return; }
  $("title").textContent = hp ? `${city().name} 作品展覽館` : pp ? (tv ? "作業規劃與學習歷程" : "我的作業規劃與學習歷程") : `今天的${/^[ -~]/.test(city().name) ? " " : ""}${city().name}${/[ -~]$/.test(city().name) ? " " : ""}實作課`;
  $("subt").textContent = hp ? (isMember() ? "逛逛每位同學的攤位，欣賞作品並留下你的點評。" : "歡迎參觀！不用登入就能欣賞作品，也可以留下路人點評。") : pend ? "第一次登入，請填寫你的學號和姓名，完成後就會綁定到這個帳號。" : lp ? "登入後就能進入城市、加入課程。" : needLogin ? (wantTeacher ? "老師請用名單中的 Google 帳號或 Email 登入。" :  "用 Google 帳號，或用學號＋密碼登入。")
    : hp ? "逛逛每位同學的攤位，欣賞作品並留下你的點評。"
    : pp ? (tv ? "設定每堂課的作業與題目，追蹤全班規劃進度並給回饋。" : "每堂課動手前先規劃，課後寫下反思。一整學期的規劃會串成你的學習歷程。")
      : tv ? "切換關卡、控制倒數，並查看每位學生的學習歷程。"
        : me ? `${me.name} 同學你好，畫面會跟著老師自動切換，完成每一關記得按「我完成了」。` : "讀取你的資料中…";
  if (lp || (needLogin && !hp)) $("title").textContent = lp ? `登入${country.name}` : `${city().city}・${city().name}`;
  renderTermBar();
  if (!hp) { rtLeave(); if (fsOn) exitFs(); }
  if (hp) { renderHall(); return; }
  if (pp && !needLogin) { if (role === "teacher" || me) renderPlan(); return; }
  if (needLogin) return;
  $("mins").value = cur().m;
  $("prev").disabled = S.idx <= 0; $("next").disabled = S.idx >= acts.length - 1;
  $("start").disabled = !acts.length || S.running || remainMs() === 0; $("pause").disabled = !S.running;
  renderStage(); renderMine(); if (tv) { renderActs(); renderRoster(); renderRecords(); }
}
const onMap = pg => pg === "map" || pg === "login"; // 國家地圖那一頁才有的畫面，其他畫面都在城市裡
function go(pg, hash) {
  if (inCity && pg === "map") { leaveTo(BASE); return; }
  if (!inCity && !onMap(pg)) { leaveTo(cityUrl(MAIN, hash || pg)); return; }
  const was = page; page = pg; try { location.hash = hash || pg; } catch (e) { } render(); if (was === "map" && pg !== "map") { logEnter(); beat(true); }
}
$("tabW").onclick = () => { flushPlan(); go("map"); };
$("tabL").onclick = () => go("login");
$("tabC").onclick = () => go("class");
$("tabH").onclick = () => go("hall");
$("tabMe").onclick = () => go("me");
$("tabP").onclick = () => go("plan", pSel && role === "student" ? "plan-" + pSel : "plan");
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
  const prof = { sid: s, name, nick: $("upNick").value.trim().slice(0, 20), cls: $("upCls").value.trim().slice(0, 20), seat: $("upSeat").value.trim().slice(0, 6) };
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
// 個人資料（學號、姓名、頭像）全國共用，存在最外層的 students；out: true 表示還沒加入 Illustrator 課
async function claimProfile(prof, user) {
  await setDoc(doc(fs, "claims", prof.sid), { uid: user.uid, at: Date.now() });
  await setDoc(doc(fs, "links", user.uid), { sid: prof.sid });
  const now = Date.now(), ex = await getDoc(fdoc(fs, "students", prof.sid));
  if (ex.exists()) {
    // 班級、座號由老師管理：已經有值就不覆蓋
    const up = { ...prof, updatedAt: now }, od = ex.data() || {};
    if (str(od.cls, 20)) delete up.cls; if (str(od.seat, 6)) delete up.seat;
    await setDoc(fdoc(fs, "students", prof.sid), up, { merge: true });
  }
  else await setDoc(fdoc(fs, "students", prof.sid), { ...prof, out: true, terms: [], createdAt: now, updatedAt: now, done: {}, seen: {}, log: [{ at: now, ev: "reg", t: "完成註冊" }] });
  const gx = await getDoc(fdoc(fs, "gidOf", prof.sid)).catch(() => null);
  if (gx && gx.exists() && okId(gx.data().g)) await setDoc(fdoc(fs, "gal", gx.data().g), { name: prof.nick || "匿名同學", cls: prof.cls || "", seat: "" }, { merge: true }).catch(() => { });
}
$("pf").onsubmit = async e => {
  e.preventDefault(); if (!authUser) return; $("pfErr").textContent = "";
  const s = cleanSid($("pfSid").value).toLowerCase(), name = $("pfName").value.trim().slice(0, 20);
  if (!/^[a-z0-9]{1,20}$/.test(s)) { $("pfErr").textContent = "學號只能用英文字母和數字。"; return; }
  if (!name) { $("pfErr").textContent = "請填寫姓名。"; return; }
  const prof = { sid: s, name, nick: $("pfNick").value.trim().slice(0, 20), cls: $("pfCls").value.trim().slice(0, 20), seat: $("pfSeat").value.trim().slice(0, 6) };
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
  wq = wq.then(() => setDoc(doc(fs, "students", sid), body, { merge: true })).catch(() => { $("doneMsg").textContent = "儲存失敗，請檢查網路。"; });
}
function logEnter() {
  if (role !== "student" || !me || !acts.length || page === "map") return; const a = cur(); me.seen = me.seen || {};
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
  if (role !== "student" || !me || page === "map") return; const now = Date.now();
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
  $("eT").value = a.t; $("eK").value = a.k; $("eD").value = a.d; $("eU").value = a.u; $("eM").value = a.m; $("eDel").hidden = i < 0;
  $("eL").innerHTML = lessons.map(l => `<option value="${esc(l.id)}"${l.id === a.l ? " selected" : ""}>第 ${lessonNo(l)} 堂　${esc(l.title)}</option>`).join("") || `<option value="">（請先到「作業規劃 → 課次與題目」新增課次）</option>`;
  $("eLwrap").hidden = a.k !== "規劃表"; $("ePwrap").hidden = a.k !== "配對"; $("eP").value = cleanPairs(a.p).map(x => x.a + "\t" + x.b).join("\n"); pairPrev(); dlg.showModal();
}
$("add").onclick = () => openEd(-1);
$("acts").onclick = e => { const g = e.target.closest("[data-go]"), d = e.target.closest("[data-ed]"); if (g) setStage(+g.dataset.go); if (d) openEd(+d.dataset.ed); };
$("eCancel").onclick = () => dlg.close();
function pairPrev() { const n = parsePairs($("eP").value).length; $("ePn").textContent = n ? `已讀到 ${n} 組${n >= 20 ? "（最多 20 組）" : ""}` : "還沒有讀到配對，每行要有左右兩邊。"; }
$("eP").oninput = pairPrev;
$("eK").onchange = e => { $("eLwrap").hidden = e.target.value !== "規劃表"; $("ePwrap").hidden = e.target.value !== "配對"; $("eD").placeholder = e.target.value === "文字雲" ? "寫下要問學生的問題，例如：說到台南，你想到什麼？" : ""; };
$("eDel").onclick = () => { acts.splice(edI, 1); if (S.idx >= acts.length) S.idx = Math.max(0, acts.length - 1); saveActs(); dlg.close(); render(); writeState(); };
$("ef").onsubmit = e => {
  e.preventDefault(); const u = $("eU").value.trim();
  if (u && !safeUrl(u)) { $("eU").setCustomValidity("請輸入 https 開頭的網址"); $("eU").reportValidity(); return; } $("eU").setCustomValidity("");
  const a = { id: edI >= 0 ? acts[edI].id : newId(), t: $("eT").value.trim() || "未命名活動", k: $("eK").value, d: $("eD").value.trim(), u, l: $("eK").value === "規劃表" ? $("eL").value : "", m: Math.max(1, Math.min(120, Math.round(+$("eM").value || 5))) };
  if (a.k === "配對") { a.p = parsePairs($("eP").value); if (a.p.length < 2) { $("eP").setCustomValidity("至少要有 2 組配對"); $("eP").reportValidity(); return; } } $("eP").setCustomValidity("");
  const wasEmpty = !acts.length;
  if (edI >= 0) acts[edI] = a; else acts.push(a);
  saveActs(); if ((edI === S.idx || wasEmpty) && !S.running) S.remain = cur().m * 60000;
  dlg.close(); render(); writeState();
};

/* ---------- 作品展覽館（公開瀏覽，不需登入） ---------- */
// 公開資料只用匿名攤位代號 g，學號只存在 gidOf/gmap（不公開）
const okId = x => typeof x === "string" && /^[A-Za-z0-9_-]{1,64}$/.test(x);
let cAuth = {}; // 點評 id → 作者 { by, sid, name }：老師拿到全部，學生只拿到自己的
let gal = [], myG = null, gOfSid = {}, sidOfG = {}, hallCfg = { guest: true }, hallStarted = false;
const isMember = () => role === "teacher" || (role === "student" && !!me);
const gFor = s => s === sid ? myG : gOfSid[s] || null;
function startHall() {
  if (hallStarted || !fs) return; hallStarted = true;
  const fail = () => { $("hallWarn").hidden = false; $("hallWarn").textContent = "展覽館讀取失敗，請重新整理。"; };
  onSnapshot(doc(fs, "live", "term"), s => { const x = s.exists() ? s.data() : {}; curTerm = okTerm(x.cur) ? x.cur : DEF_TERM; termList = [...new Set([DEF_TERM, ...(Array.isArray(x.list) ? x.list.filter(okTerm) : []), curTerm])].sort(); termReady = true; applyTerm(); renderTermBar(); if (page === "hall") renderHall(); else if (page === "plan" && (role === "teacher" || me)) renderPlan(); else if (role === "teacher") renderRecords(); }, () => { termReady = true; });
  onSnapshot(doc(fs, "live", "hall"), s => { const x = s.exists() ? s.data() : {}; hallCfg = { guest: x.guest !== false, quests: Array.isArray(x.quests) ? x.quests.filter(q => q && okId(q.id) && typeof q.q === "string").slice(0, 10).map(q => ({ id: q.id, q: str(q.q, 80) })) : [] }; if ($("passDlg").open) renderPass(); if (page === "hall") renderHall(); }, () => { });
  onSnapshot(collection(fs, "gal"), s => { gal = s.docs.map(d => { const x = d.data() || {}; return { g: d.id, name: str(x.name, 20), cls: str(x.cls, 20), seat: str(x.seat, 6), intro: str(x.intro, 400) }; }); if (page === "hall") renderHall(); }, fail);
  onSnapshot(collection(fs, "gworks"), s => { works = s.docs.map(d => { const x = d.data() || {}; return { id: d.id, term: tOf(x), cls: str(x.cls, 20), g: str(x.g, 64), t: str(x.t, 40), d: str(x.d, 300), thumb: typeof x.thumb === "string" && x.thumb.startsWith("data:image/") ? x.thumb : "", at: +x.at || 0 }; }); if (page === "hall") renderHall(); }, fail);
  onSnapshot(collection(fs, "gcomments"), s => { comments = s.docs.map(d => { const x = d.data() || {}; return { id: d.id, booth: str(x.booth, 64), work: str(x.work, 64), by: str(x.by, 128), name: str(x.name, 20), text: str(x.text, 200), stars: Math.max(0, Math.min(5, x.stars | 0)), at: +x.at || 0, guest: x.guest === true }; }); if (page === "hall") { renderBooth(); if (wMode && WG) renderHall(); } if ($("passDlg").open) renderPass(); }, () => { });
}
// 學生第一次佈置攤位時，建立匿名攤位代號
async function ensureG() {
  if (myG) return myG;
  const r = await getDoc(doc(fs, "gidOf", sid)); if (r.exists() && okId(r.data().g)) { myG = r.data().g; return myG; }
  const g = "g" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8), b = writeBatch(fs);
  b.set(doc(fs, "gidOf", sid), { g }); b.set(doc(fs, "gmap", g), { sid });
  b.set(doc(fs, "gal", g), { name: me.nick || "匿名同學", cls: me.cls || "", seat: "", intro: "" });
  await b.commit(); myG = g; return g;
}
// 舊版資料（以學號為主）自動搬到新格式，由老師登入時執行
let migrating = false;
async function migrateHall() {
  if (migrating || role !== "teacher" || cid !== MAIN) return; migrating = true;
  try {
    const [ob, ow, oc] = await Promise.all(["booths", "works", "comments"].map(c => getDocs(collection(fs, c)).catch(() => null)));
    if (!ob || !ow || !oc || (ob.empty && ow.empty && oc.empty)) return;
    const bInfo = {}; ob.docs.forEach(d => bInfo[d.id] = d.data() || {});
    const sids = new Set([...ob.docs.map(d => d.id), ...ow.docs.map(d => str(d.data().sid, 20))].filter(x => /^[a-z0-9]{1,20}$/.test(x)));
    const gm = {}, nickOf = {};
    try { (await getDocs(collection(fs, "students"))).docs.forEach(d => { const n = str((d.data() || {}).nick, 20); if (n) nickOf[d.id] = n; }); } catch (e) { }
    for (const s of sids) {
      const r = await getDoc(doc(fs, "gidOf", s));
      if (r.exists() && okId(r.data().g)) { gm[s] = r.data().g; continue; }
      let inf = bInfo[s]; if (!inf || !inf.name) { const st = await getDoc(doc(fs, "students", s)); inf = { ...(st.exists() ? st.data() : {}), ...(inf || {}) }; }
      const g = "g" + Date.now().toString(36) + Math.random().toString(36).slice(2, 8), b = writeBatch(fs);
      b.set(doc(fs, "gidOf", s), { g }); b.set(doc(fs, "gmap", g), { sid: s });
      b.set(doc(fs, "gal", g), { name: nickOf[s] || str(inf.nick, 20) || "匿名同學", cls: str(inf.cls, 20), seat: "", intro: str(inf.intro, 400) });
      await b.commit(); gm[s] = g;
    }
    for (const d of ow.docs) {
      const x = d.data() || {}, g = gm[str(x.sid, 20)]; if (!g) continue;
      const im = await getDoc(doc(fs, "workImgs", d.id));
      if (im.exists() && typeof im.data().img === "string") await setDoc(doc(fs, "gimgs", d.id), { g, img: im.data().img });
      await setDoc(doc(fs, "gworks", d.id), { g, t: str(x.t, 40) || "未命名作品", d: str(x.d, 300), thumb: typeof x.thumb === "string" ? x.thumb : "", at: +x.at || Date.now() });
      await deleteDoc(doc(fs, "workImgs", d.id)).catch(() => { }); await deleteDoc(doc(fs, "works", d.id));
    }
    for (const d of oc.docs) {
      const x = d.data() || {}, g = gm[str(x.booth, 20)];
      const t = x.name === "老師", base = { booth: g, work: str(x.work, 64), text: str(x.text, 200) || "（空白）", stars: Math.max(0, Math.min(5, x.stars | 0)), at: +x.at || Date.now(), guest: false };
      if (g && t) await setDoc(doc(fs, "gcomments", d.id), { ...base, by: str(x.by, 128), name: "老師" });
      else if (g) { const b = writeBatch(fs); b.set(doc(fs, "gcomments", d.id), { ...base, by: "", name: "同學" }); b.set(doc(fs, "gcauthors", d.id), { by: str(x.by, 128), sid: str(x.sid, 20), name: nickOf[str(x.sid, 20)] || "" }); await b.commit(); }
      await deleteDoc(doc(fs, "comments", d.id));
    }
    for (const d of ob.docs) await deleteDoc(doc(fs, "booths", d.id)).catch(() => { });
  } catch (e) { console.warn("展覽館資料搬移未完成", e); } finally { migrating = false; }
}
// 舊的具名同學點評改成匿名：名字和帳號搬到 gcauthors，由老師登入時執行
let anonDone = false;
async function anonComments() {
  if (anonDone || role !== "teacher" || cid !== MAIN) return; anonDone = true;
  try {
    const s = await getDocs(query(collection(fs, "gcomments"), where("guest", "==", false)));
    for (const d of s.docs) {
      const x = d.data() || {}, by = str(x.by, 128);
      if (!by || x.name === "老師") continue;
      let sd = ""; try { const l = await getDoc(doc(fs, "links", by)); if (l.exists()) sd = str(l.data().sid, 20); } catch (e) { }
      const b = writeBatch(fs);
      b.set(doc(fs, "gcauthors", d.id), { by, sid: sd, name: str(x.name, 20) });
      b.update(doc(fs, "gcomments", d.id), { by: "", name: "同學" });
      await b.commit();
    }
  } catch (e) { console.warn("舊點評匿名化未完成", e); anonDone = false; }
}
const seatN = s => { const n = parseInt(s, 10); return isNaN(n) ? 999 : n; };
// 展館 = 年份（每年一館），全部公開，最新的年份排最前面
const yOf = at => at ? new Date(at).getFullYear() : new Date().getFullYear();
function halls() {
  const groups = new Map();
  for (const w of works) {
    const b = gal.find(x => x.g === w.g); if (!b) continue;
    const y = yOf(w.at);
    if (!groups.has(y)) groups.set(y, { y, m: new Map() });
    const G = groups.get(y);
    if (!G.m.has(b.g)) G.m.set(b.g, { ...b, works: [] }); G.m.get(b.g).works.push(w);
  }
  const mine = myG && gal.find(x => x.g === myG), ny = new Date().getFullYear();
  if (mine) { if (!groups.has(ny)) groups.set(ny, { y: ny, m: new Map() }); const G = groups.get(ny); if (!G.m.has(myG)) G.m.set(myG, { ...mine, works: [] }); }
  const hs = [...groups.values()].sort((a, b) => b.y - a.y).map((G, hi) => {
    const bs = [...G.m.values()].map(b => ({ ...b, works: b.works.sort((x, y) => x.at - y.at) })).sort((a, b) => (a.works[0]?.at || 9e15) - (b.works[0]?.at || 9e15) || a.g.localeCompare(b.g)).map((b, i) => ({ ...b, k: G.y + "#" + b.g, code: `${G.y}-${pad(i + 1)}` }));
    return { name: `${G.y} 展館`, L: String(G.y), list: bs };
  });
  return { hs, flat: hs.flatMap(h => h.list) };
}
function renderHall() {
  const H = halls(); lastHalls = H; if (hallI >= H.hs.length) hallI = 0;
  if (pendingBooth) { const b = H.flat.find(x => x.code.toLowerCase() === pendingBooth); if (b) { openSid = b.k; pendingBooth = null; } }
  $("hallSel").innerHTML = H.hs.length ? H.hs.map((h, i) => `<option value="${i}"${i === hallI ? " selected" : ""}>${esc(h.name)}（${h.list.length} 攤）</option>`).join("") : `<option>尚未開館</option>`;
  $("myBtn").hidden = role !== "student";
  $("hallGuestW").hidden = role !== "teacher"; $("hallGuest").checked = hallCfg.guest;
  $("hq").placeholder = role === "teacher" ? "搜尋暱稱、姓名或學號" : "搜尋暱稱";
  const seen = H.flat.filter(b => visited.has(b.g)).length;
  $("visited").textContent = H.flat.length ? `已參觀 ${seen} / ${H.flat.length} 個攤位` : "";
  const q = $("hq").value.trim().toLowerCase(), h = H.hs[hallI];
  const bs = h ? h.list.filter(b => !q || (b.name + " " + (role === "teacher" ? (sidOfG[b.g] || "") + " " + (allStudents.find(x => x.sid === sidOfG[b.g])?.name || "") : "")).toLowerCase().includes(q)) : [];
  $("floor").innerHTML = bs.map(b => { const c = b.works[0]; return `<button class="booth${myG && b.g === myG ? " mine" : ""}" data-b="${esc(b.k)}"><div class="cv">${c && c.thumb ? `<img src="${esc(c.thumb)}" alt="" loading="lazy">` : "尚未展出作品"}</div><div class="lb"><span class="code">${esc(b.code)}</span><span class="nm">${esc(b.name)}</span><span class="note" style="margin:0">${b.works.length} 件作品</span>${visited.has(b.g) ? `<span class="vs">已參觀</span>` : ""}</div></button>`; }).join("");
  $("floor").hidden = !bs.length || wMode;
  $("modeWalk").setAttribute("aria-pressed", wMode); $("modeList").setAttribute("aria-pressed", !wMode);
  $("walk").hidden = !bs.length || !wMode; if (wMode && bs.length) { renderWalk(bs); if (h && !q) rtJoin(cid === MAIN ? h.L : (cid + "_" + h.L).slice(0, 12)); } else { if (!bs.length) $("wCard").hidden = true; rtLeave(); }
  $("floorNote").textContent = !H.hs.length ? "展覽館還沒有作品。學生登入後按「佈置我的攤位」上傳，第一件作品上傳後就會開館。" : !bs.length ? "找不到符合的攤位。" : "";
  renderBooth(); renderMy();
}
async function loadImg(id) {
  if (imgCache.has(id)) return imgCache.get(id);
  const p = getDoc(doc(fs, "gimgs", id)).then(s => s.exists() ? String(s.data().img || "") : "").catch(() => "");
  imgCache.set(id, p); return p;
}
// 同學點評一律匿名顯示「同學」；老師另外看得到真實姓名，作者本人看得到「你寫的」
const cmMine = c => !!authUser && ((!c.guest && c.by !== "" && c.by === authUser.uid) || cAuth[c.id]?.by === authUser.uid);
function cmWho(c) {
  if (c.guest) return esc(c.name || "路人");
  if (c.name === "老師") return "老師";
  let t = "同學";
  if (role === "teacher") {
    const a = cAuth[c.id], s = a ? a.sid : "", n = (s && allStudents.find(x => x.sid === s)?.name) || a?.name || (!a ? c.name : "");
    if (n || s) t += ` <small class="tsee">（${esc(n)}${s ? ` ${esc(s)}` : ""}，只有老師看得到）</small>`;
  } else if (cmMine(c)) t += ` <small class="tsee">（你寫的，別人只看到「同學」）</small>`;
  return t;
}
const cmItem = c => `<li><div class="who"><span>${cmWho(c)}${c.stars ? ` · <span class="stars">${starTxt(c.stars)}</span>` : ""}</span><span>${esc(dt(c.at))}${cmMine(c) || role === "teacher" ? ` · <button class="lnk" data-del="${esc(c.id)}">刪除</button>` : ""}</span></div>${esc(c.text)}</li>`;
const starSel = id => `<select data-st="${esc(id)}" aria-label="評分"><option value="0">評分（選填）</option>${[5, 4, 3, 2, 1].map(n => `<option value="${n}">${starTxt(n)}</option>`).join("")}</select>`;
function renderBooth() {
  const H = lastHalls, b = openSid && H ? H.flat.find(x => x.k === openSid) : null; $("booth").hidden = !b; if (!b) return;
  const i = H.flat.indexOf(b); $("bPrev").disabled = i <= 0; $("bNext").disabled = i >= H.flat.length - 1;
  $("bCode").textContent = "攤位 " + b.code; $("bName").textContent = b.name;
  $("bCls").textContent = (b.cls || "") + (role === "teacher" && sidOfG[b.g] ? ` · ${allStudents.find(x => x.sid === sidOfG[b.g])?.name || ""}（${sidOfG[b.g]}，只有老師看得到）` : ""); $("bIntro").textContent = b.intro || "";
  const open = [...$("bWorks").querySelectorAll("textarea[data-tx], input[data-nk]")].some(t => t.value);
  if (open) return; // 正在輸入點評時不重畫，避免打字內容消失
  const mem = isMember();
  $("bWorks").innerHTML = b.works.length ? b.works.map(wk => {
    const cs = comments.filter(c => c.booth === b.g && c.work === wk.id).sort((x, y) => x.at - y.at), rs = cs.filter(c => c.stars > 0), avg = rs.length ? rs.reduce((s, c) => s + c.stars, 0) / rs.length : 0;
    const ms = cs.filter(c => !c.guest), gs = cs.filter(c => c.guest);
    return `<div class="work"><div class="im" data-img="${esc(wk.id)}" role="button" tabindex="0" aria-label="放大 ${esc(wk.t)}" title="點一下放大">${wk.thumb ? `<img src="${esc(wk.thumb)}" alt="${esc(wk.t)}">` : ""}</div>
    <div class="row" style="justify-content:space-between"><h4>${esc(wk.t)} <span class="tchip">${yOf(wk.at)}</span></h4>${rs.length ? `<span class="stars">${starTxt(Math.round(avg))} <small style="color:var(--mut)">${avg.toFixed(1)}（${rs.length}）</small></span>` : ""}</div>
    ${wk.d ? `<p style="margin:0">${esc(wk.d)}</p>` : ""}
    ${role === "teacher" ? `<div><button class="lnk" data-rm="${esc(wk.id)}">移除這件作品（教師管理）</button></div>` : ""}
    <div class="cols2">
      <div><h5 style="margin:6px 0 0;font-size:15px">同學與老師點評（${ms.length}）</h5>
      <ul class="cm">${ms.map(cmItem).join("") || `<li style="color:var(--mut)">還沒有點評。</li>`}</ul>
      ${mem ? `<div class="ctl" style="gap:8px">${starSel(wk.id)}<textarea data-tx="${esc(wk.id)}" maxlength="200" placeholder="具體說說你喜歡哪裡、可以怎麼更好。"></textarea><button class="btn p" data-cw="${esc(wk.id)}">送出點評</button></div>` : `<p class="note" style="margin:6px 0 0">同學請登入後點評。</p>`}</div>
      <div class="guestc"><h5 style="margin:6px 0 0;font-size:15px">路人點評（${gs.length}）</h5>
      <ul class="cm">${gs.map(cmItem).join("") || `<li style="color:var(--mut)">還沒有路人點評。</li>`}</ul>
      ${!mem && hallCfg.guest ? `<div class="ctl" style="gap:8px"><input data-nk="${esc(wk.id)}" maxlength="20" placeholder="暱稱（選填，預設「路人」）">${starSel(wk.id)}<textarea data-tx="${esc(wk.id)}" maxlength="200" placeholder="留下你的感想（最多 200 字，請友善發言）"></textarea><button class="btn p" data-gw="${esc(wk.id)}">送出路人點評</button></div>` : !hallCfg.guest ? `<p class="note" style="margin:6px 0 0">老師目前關閉了路人點評。</p>` : ""}</div>
    </div></div>`;
  }).join("") : `<p class="note">這個攤位還沒有作品。</p>`;
  for (const box of $("bWorks").querySelectorAll("[data-img]")) loadImg(box.dataset.img).then(src => { if (src && src.startsWith("data:image/")) { const im = box.querySelector("img") || box.appendChild(document.createElement("img")); im.src = src; } });
}
function openBooth(k) {
  const g = k; openSid = k; const bb = lastHalls && lastHalls.flat.find(x => x.k === k); if (bb) { visited.add(bb.g); ls.set("ai-visited", [...visited]); }
  const b = lastHalls && lastHalls.flat.find(x => x.k === g);
  if (b) { const hi = lastHalls.hs.findIndex(h => h.list.some(x => x.k === g)); if (hi >= 0) hallI = hi; try { location.hash = "booth-" + b.code.toLowerCase(); } catch (e) { } }
  $("bWorks").innerHTML = ""; renderHall();
  if (fsOn) $("wSide").scrollTop = 0; else $("booth").scrollIntoView({ behavior: matchMedia("(prefers-reduced-motion: reduce)").matches ? "auto" : "smooth", block: "start" });
}
function step(d) { const H = lastHalls; if (!H || !openSid) return; const i = H.flat.findIndex(x => x.k === openSid), n = H.flat[i + d]; if (n) openBooth(n.k); }
$("floor").onclick = e => { const b = e.target.closest("[data-b]"); if (b) openBooth(b.dataset.b); };
$("hallSel").onchange = e => { hallI = +e.target.value || 0; renderHall(); };

$("hq").oninput = renderHall;
$("hallGuest").onchange = e => { setDoc(doc(fs, "live", "hall"), { guest: e.target.checked }, { merge: true }).catch(() => { $("hallWarn").hidden = false; $("hallWarn").textContent = "設定沒有儲存，請檢查網路。"; }); };
$("bPrev").onclick = () => step(-1); $("bNext").onclick = () => step(1);
$("bClose").onclick = () => { openSid = null; try { location.hash = "hall"; } catch (e) { } renderHall(); if (!fsOn) $(wMode ? "walk" : "floor").scrollIntoView({ block: "start" }); };
document.addEventListener("keydown", e => { if (!$("lb").hidden) return; if ((e.key === "Enter" || e.key === " ") && e.target.matches && e.target.matches(".im[data-img]")) { e.preventDefault(); openLb(e.target.dataset.img); return; } if (page !== "hall" || !openSid || fsOn || /INPUT|TEXTAREA|SELECT/.test(e.target.tagName) || dlg.open) return; if (e.key === "ArrowLeft") step(-1); if (e.key === "ArrowRight") step(1); });

$("bWorks").onclick = async e => {
  const im = e.target.closest("[data-img]"); if (im) { openLb(im.dataset.img); return; }
  const cw = e.target.closest("[data-cw]"), gw = e.target.closest("[data-gw]"), del = e.target.closest("[data-del]"), rm = e.target.closest("[data-rm]");
  const btn = cw || gw;
  if (btn) {
    const id = btn.dataset.cw || btn.dataset.gw, box = btn.closest(".ctl"), tx = box.querySelector("textarea"), st = box.querySelector("select"), nk = box.querySelector("input[data-nk]");
    const text = tx.value.trim().slice(0, 200); if (!text) { tx.focus(); return; }
    $("hallWarn").hidden = true;
    if (gw) { const last = ls.get("ai-guest-at", 0); if (Date.now() - last < 30000) { $("hallWarn").hidden = false; $("hallWarn").textContent = "留言太快了，請等 30 秒再送出下一則。"; return; } }
    btn.disabled = true;
    try {
      const ob = lastHalls && lastHalls.flat.find(x => x.k === openSid); if (!ob) return; const base = { booth: ob.g, work: id, text, stars: +st.value || 0, at: Date.now() };
      if (gw) { await addDoc(collection(fs, "gcomments"), { ...base, by: "", name: (nk && nk.value.trim().slice(0, 20)) || "路人", guest: true }); ls.set("ai-guest-at", Date.now()); }
      else if (role === "teacher") await addDoc(collection(fs, "gcomments"), { ...base, by: authUser.uid, name: "老師", guest: false });
      else { const ref = doc(collection(fs, "gcomments")), b = writeBatch(fs); b.set(ref, { ...base, by: "", name: "同學", guest: false }); b.set(doc(fs, "gcauthors", ref.id), { by: authUser.uid, sid, name: str(me?.nick || me?.name, 20) }); await b.commit(); }
      tx.value = ""; if (nk) nk.value = ""; renderBooth();
    } catch (err) { btn.disabled = false; $("hallWarn").hidden = false; $("hallWarn").textContent = gw && !hallCfg.guest ? "老師目前關閉了路人點評。" : "點評沒有送出，請檢查網路。"; }
  }
  if (del) { if (del.dataset.sure !== "1") { del.dataset.sure = "1"; del.textContent = "確定刪除？"; return; } const id = del.dataset.del, b = writeBatch(fs); b.delete(doc(fs, "gcomments", id)); if (cAuth[id]) b.delete(doc(fs, "gcauthors", id)); b.commit().catch(() => { }); }
  if (rm && role === "teacher") {
    if (rm.dataset.sure !== "1") { rm.dataset.sure = "1"; rm.textContent = "確定移除？此動作無法復原"; return; }
    const id = rm.dataset.rm; deleteDoc(doc(fs, "gworks", id)).catch(() => { }); deleteDoc(doc(fs, "gimgs", id)).catch(() => { });
  }
};

/* ---------- 漫步逛展：方向鍵操控小人 ---------- */
let wMode = ls.get("ai-walk", true), wSig = "", wHall = -1, wRaf = 0, wLast = 0, wNear = null, wScale = 1, wOpenAfter = null;
const WK = new Set(), RM = () => matchMedia("(prefers-reduced-motion: reduce)").matches;
const WL = { BW: 150, BH: 130, GAP: 56, AISLE: 96, M: 86, TOP: 34, BOT: 70, BALL: 150 };
let WG = null; // 展場幾何
const W = { me: { x: 0, y: 0, dir: 1, walk: false, path: [] }, npcs: [] };
// 角色：Q 版人物圖（img/chars/），舊的角色代號自動對應到新角色
const CHAR_N = ["勇者", "魔法師", "小狗", "貓咪", "棕熊", "探險家", "兔兔", "小廚師", "狐狸", "太空人", "企鵝", "園丁", "台灣黑熊", "小技師", "浣熊", "北極熊", "小畫家", "柯基", "學生", "虎斑貓", "小恐龍", "黑貓", "三花貓"];
const AVATARS = Object.fromEntries(CHAR_N.map((n, i) => { const k = "c" + String(i + 1).padStart(2, "0"); return [k, { n, src: `${BASE}img/chars/${k}.webp` }]; }));
const AV_OLD = { person: "c19", cat: "c04", bear: "c05", chick: "c07", dino: "c21", penguin: "c11" };
const avKey = k => AVATARS[k] ? k : AVATARS[AV_OLD[k]] ? AV_OLD[k] : "c19";
const charImg = (k, cls = "") => `<img class="ch ${cls}" src="${AVATARS[avKey(k)].src}" alt="" draggable="false">`;
let myAv = avKey(ls.get("ai-avatar", "c19"));

// 展覽館走路用：12 格走路動畫（img/walk/），第 0 格是站立姿勢
const AVSVG = k => `<span class="sp" style="background-image:url(${BASE}img/walk/${avKey(k)}.webp)"></span>`;
// 手機（窄螢幕）：地圖不縮小，改用鏡頭跟著角色移動
const wMobile = () => { const w = $("walk").clientWidth || innerWidth || 1000; return w < 700; };
const dCols = n => Math.max(2, Math.min(7, Math.ceil(Math.sqrt(n * 1.8))));
function wCols(n) { return wMobile() ? -1 : dCols(n); }
// 手機：橫向走廊，攤位掛在牆上排成一排，角色在地上左右走
const RW = { BW: 230, BH: 236, GAP: 64, M: 100, TOP: 22, FLOOR: 330, H: 362 };
function wGeomRow(n) {
  const w = RW.M * 2 + n * RW.BW + Math.max(0, n - 1) * RW.GAP, rects = [];
  for (let i = 0; i < n; i++) rects.push({ x: RW.M + i * (RW.BW + RW.GAP), y: RW.TOP, w: RW.BW, h: RW.BH, r: 0, c: i });
  return { row: true, cols: -1, rows: 1, w, h: RW.H, rects, aisles: [RW.FLOOR], cors: [RW.M / 2, w - RW.M / 2], floor: RW.FLOOR };
}
// 電腦版：展示館大廳。上方是水晶球人氣榜，書櫃排成幾排，下方是大門
function wGeomDesk(n) {
  const cols = dCols(n), rows = Math.max(1, Math.ceil(n / cols)), top = WL.TOP + (n >= 3 ? WL.BALL : 0);
  const w = WL.M * 2 + cols * WL.BW + (cols - 1) * WL.GAP, h = top + rows * (WL.BH + WL.AISLE) + WL.BOT + (n >= 3 ? 70 : 0);
  const rects = []; for (let i = 0; i < n; i++) { const c = i % cols, r = Math.floor(i / cols); rects.push({ x: WL.M + c * (WL.BW + WL.GAP), y: top + r * (WL.BH + WL.AISLE), w: WL.BW, h: WL.BH, r, c }); }
  const aisles = []; for (let r = 0; r < rows; r++) aisles.push(top + r * (WL.BH + WL.AISLE) + WL.BH + WL.AISLE / 2);
  const cors = [WL.M / 2]; for (let c = 1; c < cols; c++) cors.push(WL.M + c * (WL.BW + WL.GAP) - WL.GAP / 2); cors.push(w - WL.M / 2);
  const ball = n >= 3 ? { x: w / 2 - 200, y: 50, w: 400, h: 104 } : null;
  // 參考實景：大門左邊是發光的木頭服務台，右邊是綠色圓形沙發
  const deco = n >= 3 ? [{ t: "counter", x: WL.M + 10, y: h - 96, w: Math.min(260, w / 2 - 150), h: 54 }, { t: "sofa", x: w - WL.M - 130, y: h - 124, w: 112, h: 92 }] : [];
  return { cols, rows, w, h, rects, aisles, cors, ball, deco };
}
function wGeom(n) {
  if (wMobile()) { const g = wGeomRow(n); g.desk = wGeomDesk(n); return g; }
  return wGeomDesk(n);
}
const front = R => WG && WG.row ? { x: R.x + R.w / 2, y: WG.floor } : { x: R.x + R.w / 2, y: R.y + R.h + 30 };
function blocked(x, y) {
  if (WG && WG.row) return x < 24 || x > WG.w - 24;
  if (!WG || x < 14 || y < 20 || x > WG.w - 14 || y > WG.h - 6) return true;
  if (WG.deco && WG.deco.some(D => x > D.x - 12 && x < D.x + D.w + 12 && y > D.y - 4 && y < D.y + D.h + 12)) return true;
  const B = WG.ball; if (B && x > B.x - 12 && x < B.x + B.w + 12 && y > B.y - 4 && y < B.y + B.h + 14) return true;
  return WG.rects.some(R => x > R.x - 12 && x < R.x + R.w + 12 && y > R.y - 4 && y < R.y + R.h + 10);
}
const nearestOf = (arr, v) => arr.reduce((a, b) => Math.abs(b - v) < Math.abs(a - v) ? b : a, arr[0]);
function wRoute(P, T) {
  if (WG.row) return [{ x: T.x, y: WG.floor }];
  const ya = nearestOf(WG.aisles, P.y), yt = nearestOf(WG.aisles, T.y), pts = [];
  pts.push({ x: P.x, y: ya });
  if (ya !== yt) { const c = nearestOf(WG.cors, (P.x + T.x) / 2); pts.push({ x: c, y: ya }, { x: c, y: yt }); }
  pts.push({ x: T.x, y: yt }, { x: T.x, y: T.y });
  return pts;
}
// 人氣：點評數 + 平均星數
function boothScore(b) { const cs = comments.filter(c => c.booth === b.g), rs = cs.filter(c => c.stars > 0); return cs.length + (rs.length ? rs.reduce((t, c) => t + c.stars, 0) / rs.length * 2 : 0); }
function renderWalk(bs) {
  const box = $("wFloor"); if (!box) return;
  const got = stampSet(), cnt = b => comments.filter(c => c.booth === b.g).length, npc = !RM() && !RT.live;
  const sig = wCols(bs.length) + "|" + hallI + "|" + dollStr(myDoll) + "|" + npc + "|" + bs.map(b => b.g + ":" + (b.works[0]?.id || "") + ":" + b.name + ":" + (visited.has(b.g) ? 1 : 0) + (got.has(b.g) ? 1 : 0) + cnt(b)).join(",");
  if (sig !== wSig) {
    wSig = sig; wNear = null; WG = wGeom(bs.length); WG.bs = bs;
    box.style.width = WG.w + "px"; box.style.height = WG.h + "px";
    const top3 = WG.ball ? bs.filter(b => b.works[0] && cnt(b)).sort((x, y) => boothScore(y) - boothScore(x)).slice(0, 3) : [];
    const B = WG.ball, arch = (x0, x1) => { const n = Math.max(0, Math.floor((x1 - x0) / 66)); return Array.from({ length: n }, (_, i) => `<div class="warch" style="left:${x0 + i * 66}px;top:6px"></div>`).join(""); };
    box.innerHTML = `<div class="wcurtain" style="left:0;top:0;height:${WG.h}px"></div><div class="wcurtain r" style="right:0;top:0;height:${WG.h}px"></div>`
      + (B ? arch(WL.M - 20, B.x - 70) + arch(B.x + B.w + 70, WG.w - WL.M + 20) : "")
      + (B ? `<div class="wglow" style="left:${WG.w / 2 - 260}px;top:-120px"></div><svg class="wchand" style="left:${WG.w / 2 - 70}px;top:-6px" viewBox="0 0 140 70" aria-hidden="true"><g fill="none" stroke="#d9a93a" stroke-width="3"><path d="M70 0 V20"/><path d="M14 30 Q70 70 126 30"/><path d="M34 26 Q70 52 106 26"/></g><g fill="#ffe7a3">${[14, 34, 52, 70, 88, 106, 126].map((x, i) => `<circle cx="${x}" cy="${[30, 26, 34, 38, 34, 26, 30][i]}" r="4"/>`).join("")}</g><g fill="#f2c14e">${[20, 44, 70, 96, 120].map(x => `<path d="M${x} 44 l-3 8 h6Z"/>`).join("")}</g></svg>` : "")
      + (B ? `<div class="wball" style="left:${B.x}px;top:${B.y}px;width:${B.w}px;height:${B.h}px"><b>✨ 本週人氣 TOP 3</b><div>${top3.map((b, i) => `<span><img src="${esc(b.works[0].thumb)}" alt=""><small>${["🥇", "🥈", "🥉"][i]} ${esc(b.name)}</small></span>`).join("") || `<em>還沒有人點評，快去當第一個！</em>`}</div></div>` : "")
      + (WG.deco || []).map(D => D.t === "counter" ? `<div class="wcounter" style="left:${D.x}px;top:${D.y}px;width:${D.w}px;height:${D.h}px"><i></i><i></i><i></i><span>服務台</span></div>` : `<div class="wsofa" style="left:${D.x}px;top:${D.y}px;width:${D.w}px;height:${D.h}px"><svg viewBox="0 0 112 92" aria-hidden="true"><ellipse cx="56" cy="86" rx="52" ry="5" fill="#3a1f0a44"/><rect x="14" y="18" width="84" height="44" rx="14" fill="#2c5c45" stroke="#173024" stroke-width="2"/><g fill="#173024"><circle cx="30" cy="32" r="1.6"/><circle cx="46" cy="32" r="1.6"/><circle cx="66" cy="32" r="1.6"/><circle cx="82" cy="32" r="1.6"/><circle cx="38" cy="44" r="1.6"/><circle cx="56" cy="44" r="1.6"/><circle cx="74" cy="44" r="1.6"/></g><rect x="22" y="52" width="68" height="20" rx="7" fill="#3f7a5c" stroke="#173024" stroke-width="2"/><path d="M56 53 V71" stroke="#173024" stroke-width="1.5"/><rect x="4" y="40" width="22" height="38" rx="10" fill="#1f4634" stroke="#173024" stroke-width="2"/><rect x="86" y="40" width="22" height="38" rx="10" fill="#1f4634" stroke="#173024" stroke-width="2"/><rect x="28" y="36" width="20" height="17" rx="6" fill="#e9c46a" stroke="#8a6a2a" stroke-width="1.5" transform="rotate(-10 38 44)"/><rect x="64" y="36" width="20" height="17" rx="6" fill="#c0392b" stroke="#7a1f16" stroke-width="1.5" transform="rotate(10 74 44)"/><rect x="10" y="78" width="6" height="8" rx="1" fill="#5a3a22"/><rect x="96" y="78" width="6" height="8" rx="1" fill="#5a3a22"/><rect x="18" y="72" width="76" height="6" rx="2" fill="#1f4634" stroke="#173024" stroke-width="1.5"/></svg><span>休息沙發</span></div>`).join("")
      + [0.2, 0.5, 0.8].flatMap(fx => [0.35, 0.75].map(fy => `<span class="wlamp" style="left:${WG.w * fx - 110}px;top:${WG.h * fy - 110}px"></span>`)).join("")
      + bs.map((b, i) => { const R = WG.rects[i], c = b.works[0]; return `<button class="wb${myG && b.g === myG ? " mine" : ""}" data-wb="${i}" style="left:${R.x}px;top:${R.y}px;width:${R.w}px;height:${R.h}px;z-index:${Math.round(R.y + R.h)}" aria-label="${esc(b.code)} ${esc(b.name)}${got.has(b.g) ? "（已點評）" : ""}"><span class="wc">${c && c.thumb ? `<img src="${esc(c.thumb)}" alt="" loading="lazy">` : "尚未展出"}</span><span class="wl"><b>${esc(b.code)}</b> ${esc(b.name)}${visited.has(b.g) ? " ✓" : ""}${cnt(b) ? ` <small>💬${cnt(b)}</small>` : ""}</span>${got.has(b.g) ? `<span class="wseal" aria-hidden="true">印</span>` : ""}</button>`; }).join("")
      + `<div class="wdoor" style="left:${WG.w / 2 - 60}px;top:${WG.h - 22}px">展示館大門</div>`
      + `<div id="wPeers"></div>`
      + `<div class="wp me" id="wMe">${figHtml(myDoll)}<i>${authUser ? esc(myName()) + "（你）" : "你"}</i><s class="wemo"></s></div>`
      + (npc ? [0, 1, 2].map(k => { const ks = Object.keys(AVATARS).filter(x => x !== myAv), kk = ks[(hallI * 7 + k * 5 + 2) % ks.length]; return `<div class="wp npc" data-npc="${k}">${AVSVG(kk)}</div>`; }).join("") : "");
    if (wHall !== hallI || !W.me.x || blocked(W.me.x, W.me.y) || (WG.row && W.me.y !== WG.floor) || (!WG.row && W.me.y === RW.FLOOR && WG.h !== RW.H)) { W.me.x = WG.row ? RW.M / 2 + 10 : WG.w / 2; W.me.y = WG.row ? WG.floor : WG.h - 30; W.me.path = []; wHall = hallI; }
    W.npcs = !npc ? [] : WG.row ? [0, 1, 2].map(k => ({ x: WG.w * (0.3 + k * 0.25), y: WG.floor, dir: 1, walk: false, path: [], wait: 1 + k })) : [0, 1, 2].map(k => ({ x: WG.cors[[0, WG.cors.length - 1, 1][k] % WG.cors.length], y: WG.aisles[k % WG.aisles.length], dir: 1, walk: false, path: [], wait: 1 + k }));
    $("wChips").innerHTML = WG.row ? bs.map((b, i) => `<button type="button" class="wchip" data-wj="${i}"><b>${esc(b.code.slice(5))}</b> ${esc(b.name)}${got.has(b.g) ? " 印" : ""}</button>`).join("") : "";
    wFit(); drawWalk(); wCheckNear(); wCtl(); rtPaint(true);
  }
  wStart();
}
function wFit() {
  const wrap = $("walk"), st = $("wStage"), fl = $("wFloor"); if (!WG || !wrap) return;
  const vw = wrap.clientWidth || WG.w;
  fl.classList.toggle("rowm", !!WG.row); $("wCtl").hidden = !WG.row;
  fl.style.top = "0px";
  if (WG.row) { wScale = 1; st.style.height = WG.h + "px"; fl.style.left = Math.max(0, (vw - WG.w) / 2) + "px"; wCam(); }
  else if (fsOn) { st.style.height = ""; const sw = st.clientWidth || vw, sh = st.clientHeight || WG.h; wScale = Math.min(1.25, sw / WG.w, sh / WG.h); fl.style.transform = `scale(${wScale})`; fl.style.left = Math.max(0, (sw - WG.w * wScale) / 2) + "px"; fl.style.top = Math.max(0, (sh - WG.h * wScale) / 2) + "px"; }
  else { wScale = Math.min(1, vw / WG.w); fl.style.transform = `scale(${wScale})`; fl.style.left = Math.max(0, (vw - WG.w * wScale) / 2) + "px"; st.style.height = WG.h * wScale + "px"; }
}
function wCam() {
  if (!WG || !WG.row) return; const vw = $("wStage").clientWidth;
  const cx = Math.max(0, Math.min(W.me.x - vw / 2, WG.w - vw));
  $("wFloor").style.transform = `translateX(${-Math.round(cx)}px)`;
}
// 手機操作列：攤位快速跳轉、上一攤／逛這攤／下一攤
function wCurIdx() { if (wNear >= 0) return wNear; let bi = 0, bd = 1e9; WG.rects.forEach((R, i) => { const d = Math.abs(front(R).x - W.me.x); if (d < bd) { bd = d; bi = i; } }); return bi; }
function wGoTo(i) { if (!WG || i < 0 || i >= WG.rects.length) return; const f = front(WG.rects[i]); W.me.sp = Math.max(260, Math.abs(f.x - W.me.x) / 1.1); W.me.path = wRoute(W.me, f); wOpenAfter = null; wStart(); }
function wCtl() {
  if (!WG || !WG.row) return; const n = WG.bs.length, i = wNear;
  $("wGo").disabled = !(i >= 0); $("wGo").textContent = i >= 0 ? `逛 ${WG.bs[i].code} 這攤` : "走到攤位前";
  const ci = wCurIdx(); $("wPrev").disabled = n < 2 || (ci <= 0 && i >= 0) ; $("wNext").disabled = n < 2 || (ci >= n - 1 && i >= 0);
  $("wProg").textContent = `已逛 ${WG.bs.filter(b => visited.has(b.g)).length} / ${n} 攤`;
  const chips = $("wChips"); chips.querySelectorAll("[data-wj]").forEach(c => { const on = +c.dataset.wj === i; c.classList.toggle("on", on); if (on) c.scrollIntoView({ block: "nearest", inline: "center", behavior: RM() ? "auto" : "smooth" }); });
}
$("wPrev").onclick = () => { const ci = wCurIdx(); wGoTo(wNear >= 0 ? ci - 1 : (front(WG.rects[ci]).x < W.me.x ? ci : ci - 1)); };
$("wNext").onclick = () => { const ci = wCurIdx(); wGoTo(wNear >= 0 ? ci + 1 : (front(WG.rects[ci]).x > W.me.x ? ci : ci + 1)); };
$("wGo").onclick = () => { if (wNear >= 0) wShow(wNear, true); };
$("wChips").onclick = e => { const c = e.target.closest("[data-wj]"); if (c) wGoTo(+c.dataset.wj); };
window.addEventListener("resize", () => { if (page === "hall" && wMode) { if (lastHalls && WG && wCols(WG.bs.length) !== WG.cols) renderHall(); else wFit(); } });
function place(el, p) { if (!el) return; el.style.left = (p.x - 20) + "px"; el.style.top = (p.y - 54) + "px"; el.style.zIndex = Math.round(p.y + 20) + (el.id === "wMe" ? 1 : 0); el.classList.toggle("walking", !!p.walk); el.classList.toggle("flip", p.dir < 0); }
function drawWalk() { place($("wMe"), W.me); wCam(); W.npcs.forEach((n, k) => place($("wFloor").querySelector(`[data-npc="${k}"]`), n)); }
function stepToward(p, dt, sp) {
  const t = p.path[0]; if (!t) { p.walk = false; return true; }
  const dx = t.x - p.x, dy = t.y - p.y, d = Math.hypot(dx, dy), s = sp * dt;
  if (Math.abs(dx) > 0.5) p.dir = dx < 0 ? -1 : 1;
  if (d <= s) { p.x = t.x; p.y = t.y; p.path.shift(); } else { p.x += dx / d * s; p.y += dy / d * s; }
  p.walk = true; return !p.path.length;
}
function wTick(ts) {
  wRaf = 0; if (page !== "hall" || !wMode || $("walk").hidden || !WG) return;
  const dt = Math.min(0.05, (ts - (wLast || ts)) / 1000); wLast = ts;
  const m = W.me; let vx = 0, vy = 0;
  if (WK.has("ArrowLeft") || WK.has("a")) vx -= 1; if (WK.has("ArrowRight") || WK.has("d")) vx += 1;
  if (!WG.row) { if (WK.has("ArrowUp") || WK.has("w")) vy -= 1; if (WK.has("ArrowDown") || WK.has("s")) vy += 1; }
  if (vx || vy) {
    m.path = []; wOpenAfter = null; const k = 200 * dt / Math.hypot(vx, vy);
    const nx = m.x + vx * k, ny = m.y + vy * k;
    if (!blocked(nx, m.y)) m.x = nx; if (!blocked(m.x, ny)) m.y = ny;
    if (vx) m.dir = vx < 0 ? -1 : 1; m.walk = true;
  } else if (m.path.length) { if (stepToward(m, dt, m.sp || 230) && wOpenAfter != null) { const i = wOpenAfter; wOpenAfter = null; m.walk = false; wShow(i, true); } }
  else m.walk = false;
  for (const n of W.npcs) {
    if (n.path.length) { if (stepToward(n, dt, 70)) n.wait = 1.5 + Math.random() * 3; }
    else { n.walk = false; n.wait -= dt; if (n.wait <= 0 && WG.rects.length) { const R = WG.rects[Math.floor(Math.random() * WG.rects.length)], f = front(R); n.path = wRoute(n, { x: f.x + (Math.random() * 40 - 20), y: f.y }); } }
  }
  drawWalk(); wCheckNear(); rtTick(dt);
  wRaf = requestAnimationFrame(wTick);
}
function wStart() { if (!wRaf && page === "hall" && wMode && !$("walk").hidden) { wLast = 0; wRaf = requestAnimationFrame(wTick); } }
// 走到攤位前：顯示作品
function wCheckNear() {
  if (!WG) return; const m = W.me; let best = -1, bd = 70;
  if (WG.row) bd = RW.BW / 2 + RW.GAP / 2;
  WG.rects.forEach((R, i) => { const f = front(R), d = WG.row ? Math.abs(f.x - m.x) : Math.hypot(f.x - m.x, (f.y - m.y) * 1.3); if (d < bd) { bd = d; best = i; } });
  if (best === wNear) return; wNear = best; wCtl();
  if (fsOn && openSid && best >= 0 && WG.bs[best].k !== openSid) { openSid = null; $("booth").hidden = true; }
  $("wFloor").querySelectorAll(".wb").forEach(b => b.classList.toggle("near", +b.dataset.wb === best));
  wShow(best, false);
}
function wShow(i, open) {
  const card = $("wCard"), b = WG && i >= 0 ? WG.bs[i] : null;
  if (!b) { card.hidden = true; card.innerHTML = ""; return; }
  const ws = b.works, cs = n => comments.filter(c => c.booth === b.g && c.work === n.id).length;
  card.hidden = false;
  card.innerHTML = `<div class="row" style="justify-content:space-between"><div><span class="kind">攤位 ${esc(b.code)}</span> <strong style="font-size:18px">${esc(b.name)}</strong> <span class="note" style="margin:0">${esc(b.cls || "")}</span></div><button class="btn p" data-wopen="${esc(b.k)}">看大圖與點評</button></div>
    ${b.intro ? `<p style="margin:6px 0">${esc(b.intro)}</p>` : ""}
    <div class="wcw">${ws.map(w => `<figure><button type="button" class="zbtn" data-zoom="${esc(w.id)}" aria-label="放大 ${esc(w.t)}"><img src="${esc(w.thumb)}" alt="${esc(w.t)}"></button><figcaption>${esc(w.t)} <span class="tchip">${yOf(w.at)}</span><small> · ${cs(w)} 則點評</small></figcaption></figure>`).join("") || `<p class="note">這個攤位還沒有作品。</p>`}</div>`;
  if (!visited.has(b.g)) { visited.add(b.g); ls.set("ai-visited", [...visited]); }
  wCtl();
  if (open) openBooth(b.k);
}
$("wCard").onclick = e => { const z = e.target.closest("[data-zoom]"); if (z) { openLb(z.dataset.zoom); return; } const b = e.target.closest("[data-wopen]"); if (b) openBooth(b.dataset.wopen); };
$("wFloor").onclick = e => {
  if (!WG) return; const wb = e.target.closest("[data-wb]");
  if (wb) { const i = +wb.dataset.wb; if (i === wNear) { wShow(i, true); return; } W.me.path = wRoute(W.me, front(WG.rects[i])); wOpenAfter = null; wStart(); return; }
  const r = $("wFloor").getBoundingClientRect(), x = (e.clientX - r.left) / wScale, y = (e.clientY - r.top) / wScale;
  if (blocked(x, y)) return; W.me.path = wRoute(W.me, { x, y }); wOpenAfter = null; wStart();
};
const WKEYS = { ArrowLeft: 1, ArrowRight: 1, ArrowUp: 1, ArrowDown: 1, a: 1, d: 1, w: 1, s: 1, A: 1, D: 1, W: 1, S: 1 };
const walkKeysOn = e => $("lb").hidden && page === "hall" && wMode && (fsOn || (!openSid && wMobile())) && !$("walk").hidden && !dlg.open && !$("dollDlg").open && !$("passDlg").open && !/INPUT|TEXTAREA|SELECT/.test(e.target.tagName);
document.addEventListener("keydown", e => {
  if (!walkKeysOn(e)) return;
  if (WKEYS[e.key]) { e.preventDefault(); WK.add(e.key.length === 1 ? e.key.toLowerCase() : e.key); wStart(); }
  else if ((e.key === "Enter" || e.key === " ") && wNear >= 0 && !(e.target.closest && e.target.closest("button"))) { e.preventDefault(); wShow(wNear, true); }
});
document.addEventListener("keyup", e => WK.delete(e.key.length === 1 ? e.key.toLowerCase() : e.key));
window.addEventListener("blur", () => WK.clear());
/* ---------- 魔法更衣鏡：圓頭小朋友（分層向量圖，可換髮型、衣服、頭飾、配件） ---------- */
// 存成短字串 "k|髮型|髮色|條紋色|下身|下身色|頭飾|配件"，例如 "k|spiky|0|0|s|0|wizard|book"
// 舊的動物角色（c|...）和紙娃娃（d|...）會自動換成小朋友，保留頭飾和配件
const DL = {
  hair: [["spiky", "刺刺頭"], ["bob", "妹妹頭"], ["twin", "雙丸子"], ["ponytail", "馬尾"], ["curly", "捲捲頭"], ["long", "長髮"], ["bun", "丸子頭"]],
  hc: ["#1e1e1e", "#4a3020", "#6b4226", "#a0522d", "#d9a23b", "#8a8a8a"],
  st: ["#3b82c4", "#e0443a", "#2a9d8f", "#e76fa0", "#e9a23b", "#7b6bb8", "#4a7c3a", "#2b2b2b"],
  bt: [["s", "短褲"], ["k", "裙子"]],
  bc: ["#2f4a8a", "#c0392b", "#2a6f66", "#3b2f5c", "#4a7c3a", "#8b5a2b"],
  hat: [["", "不戴"], ["sailor", "水手帽"], ["beret", "貝雷帽"], ["flower", "花圈"], ["bow", "蝴蝶結"], ["tophat", "紳士帽"], ["wizard", "巫師帽"], ["crown", "皇冠"]],
  acc: [["", "不帶"], ["book", "古書"], ["brush", "畫筆"], ["lantern", "古書提燈"], ["robe", "星空斗篷"]]
};
// 稀有服裝：集到幾枚蠟封才解鎖（crown = 集滿大廳所有書櫃）
const DLOCK = { wizard: 3, lantern: 6, robe: 10, crown: "all" };
const TIE = ["#e0443a", "#2f4a8a", "#e0443a", "#f2c14e", "#2a9d8f", "#f4a6b0", "#e0443a", "#e0443a"];
const DDEF = { t: "k", hair: "spiky", hc: 0, st: 0, bt: "s", bc: 0, hat: "", acc: "" };
const inL = (l, v) => l.some(x => x[0] === v);
const idx = (v, n) => { v = parseInt(v, 10); return v >= 0 && v < n ? v : 0; };
const pickL = (l, v) => inL(l, v) ? v : "";
// 舊資料：依原本的角色編號挑一個固定的小朋友，大家看起來才不會都一樣
function kidFrom(seed, hat, acc) {
  let n = 0; for (const ch of String(seed)) n = (n * 31 + ch.charCodeAt(0)) >>> 0;
  return { ...DDEF, hair: DL.hair[n % DL.hair.length][0], hc: (n >> 3) % 4, st: (n >> 5) % DL.st.length, bt: (n >> 8) % 2 ? "k" : "s", bc: (n >> 9) % DL.bc.length, hat: pickL(DL.hat, hat), acc: pickL(DL.acc, acc) };
}
function dollParse(s) {
  const p = String(s || "").split("|");
  if (p[0] === "k") return { t: "k", hair: inL(DL.hair, p[1]) ? p[1] : "spiky", hc: idx(p[2], DL.hc.length), st: idx(p[3], DL.st.length), bt: p[4] === "k" ? "k" : "s", bc: idx(p[5], DL.bc.length), hat: pickL(DL.hat, p[6]), acc: pickL(DL.acc, p[7]) };
  if (p[0] === "c") return { t: "c", k: avKey(p[1]), hat: pickL(DL.hat, p[2]), acc: pickL(DL.acc, p[3]) };
  if (p[0] === "d") return { ...kidFrom(p.slice(1, 6).join(""), p[6], p[7]), old: 1 };
  return null;
}
const dollStr = o => (o.t === "c" ? ["c", avKey(o.k), o.hat || "", o.acc || ""] : ["k", o.hair, o.hc, o.st, o.bt, o.bc, o.hat, o.acc]).join("|").replace(/\|+$/, "");
let kidN = 0;
function kidSvg(o, cls = "", vb = "0 -6 120 152") {
  const O = "#2b2b2b", hc = DL.hc[o.hc] || DL.hc[0], st = DL.st[o.st] || DL.st[0], tie = TIE[o.st] || TIE[0], bc = DL.bc[o.bc] || DL.bc[0], cid = "kb" + (++kidN), S = `stroke="${O}" stroke-width="3"`;
  const back = {
    twin: `<ellipse cx="18" cy="62" rx="12" ry="16" fill="${hc}" ${S}/><ellipse cx="102" cy="62" rx="12" ry="16" fill="${hc}" ${S}/>`,
    ponytail: `<path d="M96 40 Q122 50 112 92 Q104 76 94 66Z" fill="${hc}" ${S}/>`,
    long: `<path d="M20 50 Q18 110 34 112 L86 112 Q102 110 100 50Z" fill="${hc}" ${S}/>`,
    bun: `<circle cx="60" cy="14" r="12" fill="${hc}" ${S}/>`
  }[o.hair] || "";
  const front = {
    spiky: `<path d="M20 58 Q16 22 48 16 L52 6 L60 15 L70 5 L72 16 Q102 20 100 58 L92 44 L86 52 L78 40 L70 50 L62 38 L54 50 L46 40 L38 52 L30 44Z" fill="${hc}" ${S} stroke-linejoin="round"/>`,
    bob: `<path d="M18 80 Q12 16 60 16 Q108 16 102 80 Q98 82 94 78 L94 48 L26 48 L26 78 Q22 82 18 80Z" fill="${hc}" ${S} stroke-linejoin="round"/>`,
    twin: `<path d="M20 60 Q16 16 60 16 Q104 16 100 60 Q92 44 76 46 L60 40 L44 46 Q28 44 20 60Z" fill="${hc}" ${S} stroke-linejoin="round"/>`,
    ponytail: `<path d="M20 60 Q16 16 60 16 Q104 16 100 60 Q86 36 54 42 Q32 46 20 60Z" fill="${hc}" ${S} stroke-linejoin="round"/>`,
    long: `<path d="M20 70 Q14 16 60 16 Q106 16 100 70 Q96 50 88 46 L60 44 L32 46 Q24 50 20 70Z" fill="${hc}" ${S} stroke-linejoin="round"/>`,
    curly: [[26, 44], [36, 28], [52, 20], [68, 20], [84, 28], [94, 44]].map(([x, y]) => `<circle cx="${x}" cy="${y}" r="11" fill="${hc}" ${S}/>`).join("") + `<path d="M22 50 Q60 10 98 50 Q80 40 60 42 Q40 40 22 50Z" fill="${hc}"/>`,
    bun: `<path d="M20 60 Q16 18 60 18 Q104 18 100 60 Q90 42 72 44 Q60 36 48 44 Q30 42 20 60Z" fill="${hc}" ${S} stroke-linejoin="round"/>`
  }[o.hair] || "";
  const hat = {
    sailor: `<path d="M26 30 Q60 0 94 30 Q60 22 26 30Z" fill="#fff" ${S}/><path d="M30 30 Q60 24 90 30 L90 34 Q60 28 30 34Z" fill="#3b82c4" stroke="${O}" stroke-width="2"/>`,
    beret: `<g transform="rotate(-10 60 20)"><ellipse cx="60" cy="18" rx="38" ry="12" fill="#c0392b" ${S}/><circle cx="60" cy="6" r="4" fill="#c0392b" stroke="${O}" stroke-width="2.5"/></g>`,
    flower: [[30, 30, "#f4a6b0"], [44, 20, "#ffe08a"], [60, 17, "#fff"], [76, 20, "#ffe08a"], [90, 30, "#f4a6b0"]].map(([x, y, c]) => `<g transform="translate(${x} ${y})"><circle r="7" fill="${c}" stroke="${O}" stroke-width="2.5"/><circle r="2.6" fill="#e76f51"/></g>`).join(""),
    bow: `<g transform="translate(84 22) rotate(14)"><path d="M0 0 L-16 -10 L-14 10Z M0 0 L16 -10 L14 10Z" fill="#e85d8a" stroke="${O}" stroke-width="2.5" stroke-linejoin="round"/><circle r="5" fill="#ff8fb1" stroke="${O}" stroke-width="2"/></g>`,
    tophat: `<g transform="rotate(-6 60 20)"><rect x="40" y="-16" width="40" height="38" rx="4" fill="#2b2b2b" ${S}/><rect x="40" y="10" width="40" height="7" fill="#8b1e1e"/><ellipse cx="60" cy="21" rx="34" ry="7" fill="#2b2b2b" ${S}/></g>`,
    wizard: `<g transform="rotate(-8 60 20)"><path d="M32 22 Q50 -4 62 -44 Q70 -50 72 -40 Q76 -4 88 22Z" fill="#6f4aa8" ${S} stroke-linejoin="round"/><ellipse cx="60" cy="22" rx="44" ry="9" fill="#5b3a8a" ${S}/><path d="M64 -10 l3 6 7 1-5 4 2 7-7-4-6 4 2-7-5-4 7-1Z" fill="#f2c14e"/></g>`,
    crown: `<path d="M40 20 L38 -4 L50 8 L60 -10 L70 8 L82 -4 L80 20Z" fill="#f2c14e" ${S} stroke-linejoin="round"/><circle cx="60" cy="12" r="4" fill="#e63946"/>`
  }[o.hat] || "";
  const robe = o.acc === "robe" ? `<path d="M42 98 Q60 92 78 98 L92 136 Q60 142 28 136Z" fill="#3b2f5c" stroke="${O}" stroke-width="2.5"/><path d="M36 128 l2 4 4 1-3 3 1 4-4-2-4 2 1-4-3-3 4-1Z" fill="#f2c14e"/>` : "";
  const held = {
    book: `<g transform="translate(90 114) rotate(-12)"><rect x="-9" y="-11" width="18" height="22" rx="2" fill="#8b1e1e" stroke="${O}" stroke-width="2.5"/><path d="M-4 -11 V11" stroke="#f2c14e" stroke-width="2"/></g>`,
    brush: `<g transform="translate(88 110) rotate(24)"><rect x="-2.5" y="-18" width="5" height="26" rx="2" fill="#c68e64" stroke="${O}" stroke-width="2"/><path d="M-4 -18 Q0 -32 4 -18Z" fill="#e63946" stroke="${O}" stroke-width="2"/></g>`,
    lantern: `<g transform="translate(90 112)"><circle r="13" fill="#ffd16655"/><path d="M0 -20 V-12" stroke="${O}" stroke-width="2"/><rect x="-7" y="-12" width="14" height="18" rx="3" fill="#ffd166" stroke="${O}" stroke-width="2.5"/></g>`
  }[o.acc] || "";
  const arm = d => `<path d="${d}" stroke="${O}" stroke-width="9" fill="none" stroke-linecap="round"/><path d="${d}" stroke="#fff" stroke-width="5" fill="none" stroke-linecap="round"/>`;
  const leg = (c, x, cx) => `<g class="${c}"><rect x="${x}" y="126" width="9" height="14" fill="#fff6ee" stroke="${O}" stroke-width="2.5"/><ellipse cx="${cx}" cy="141" rx="7" ry="4" fill="${O}"/></g>`;
  const body = "M44 96 Q60 92 76 96 L80 128 L40 128Z";
  return `<svg class="doll kid ${cls}" viewBox="${vb}" aria-hidden="true"><ellipse cx="60" cy="143" rx="30" ry="4" fill="#0002"/>${leg("l1", 48, 51)}${leg("l2", 63, 69)}${back}${robe}`
    + `<clipPath id="${cid}"><path d="${body}"/></clipPath><path d="${body}" fill="#fff"/><g clip-path="url(#${cid})">${[0, 1, 2, 3, 4, 5].map(i => `<rect x="38" y="${98 + i * 6}" width="44" height="3" fill="${st}"/>`).join("")}</g>`
    + (o.bt === "k" ? `<path d="M40 118 L80 118 L84 130 L36 130Z" fill="${bc}" stroke="${O}" stroke-width="2.5"/>` : `<path d="M41 120 L79 120 L79 130 L62 130 L60 126 L58 130 L41 130Z" fill="${bc}" stroke="${O}" stroke-width="2.5"/>`)
    + `<path d="${body}" fill="none" stroke="${O}" stroke-width="2.5"/><path d="M50 96 L60 108 L70 96" fill="${tie}" stroke="${O}" stroke-width="2"/><path d="M56 106 L60 118 L64 106Z" fill="${tie}" stroke="${O}" stroke-width="2"/>`
    + `${arm("M45 100 Q34 108 36 118")}<circle cx="36" cy="120" r="4" fill="#fff6ee" stroke="${O}" stroke-width="2"/>${arm("M75 100 Q86 108 84 118")}`
    + `<ellipse cx="60" cy="56" rx="40" ry="38" fill="#fff6ee" ${S}/><ellipse cx="46" cy="66" rx="3.2" ry="4.2" fill="${O}"/><ellipse cx="74" cy="66" rx="3.2" ry="4.2" fill="${O}"/>`
    + `<ellipse cx="36" cy="75" rx="7" ry="5" fill="#f7a1b0" opacity=".85"/><ellipse cx="84" cy="75" rx="7" ry="5" fill="#f7a1b0" opacity=".85"/><path d="M57 77 Q60 80 63 77" stroke="${O}" stroke-width="2" fill="none" stroke-linecap="round"/>`
    + `${front}${hat}<circle cx="84" cy="120" r="4" fill="#fff6ee" stroke="${O}" stroke-width="2"/>${held}</svg>`;
}
// 大廳裡的小人
const figHtml = o => o && o.t === "c" ? accSvg(o, "back") + AVSVG(o.k) + accSvg(o, "front") : kidSvg(o && o.t === "k" ? o : DDEF);
/* 動物角色：頭飾和配件疊在走路動畫上 */
// 每個角色的頭頂位置（走路圖第 0 格，128×132 座標）：[頭中心 x, 頭頂 y, 頭寬, 脖子 y, 右手 x, 已經戴帽子]
const CHF = {
  c01: [55, 11, 66, 65, 103, 0], c02: [61, 5, 66, 41, 110, 1], c03: [64, 6, 70, 68, 108, 0], c04: [65, 19, 72, 75, 108, 0],
  c05: [63, 12, 64, 69, 112, 0], c06: [70, 5, 74, 68, 106, 1], c07: [62, 34, 56, 87, 98, 0], c08: [64, 5, 56, 87, 108, 1],
  c09: [71, 23, 74, 69, 120, 0], c10: [63, 6, 76, 85, 110, 1], c11: [63, 6, 62, 77, 122, 1], c12: [68, 18, 76, 80, 110, 1],
  c13: [63, 13, 76, 78, 121, 0], c14: [59, 19, 68, 94, 107, 1], c15: [64, 5, 72, 73, 118, 1], c16: [63, 12, 66, 68, 117, 0],
  c17: [56, 10, 72, 104, 110, 1], c18: [63, 21, 66, 73, 115, 0], c19: [65, 5, 72, 78, 113, 0], c20: [69, 22, 74, 72, 120, 0],
  c21: [64, 4, 54, 81, 96, 0], c22: [66, 17, 68, 73, 105, 0], c23: [64, 18, 66, 72, 106, 0]
};
const hatOk = k => !(CHF[avKey(k)] || [])[5];
// 頭飾：畫在「頭寬 100」的座標裡，y = 0 是頭頂，往上是負的
const AO = "#3a2a20", AHATS = {
  sailor: `<path d="M-46 4 Q0 -44 46 4 Q0 -8 -46 4Z" fill="#fff" stroke="${AO}" stroke-width="6"/><path d="M-40 4 Q0 -6 40 4 L40 11 Q0 2 -40 11Z" fill="#3b82c4" stroke="${AO}" stroke-width="4"/>`,
  beret: `<g transform="rotate(-10)"><ellipse cx="0" cy="-6" rx="54" ry="17" fill="#c0392b" stroke="${AO}" stroke-width="6"/><circle cx="2" cy="-24" r="7" fill="#c0392b" stroke="${AO}" stroke-width="5"/></g>`,
  flower: [-44, -24, 0, 24, 44].map((x, i) => `<g transform="translate(${x} ${(-Math.cos(x / 60) * 6 + 2).toFixed(1)})"><circle r="12" fill="${["#f4a6b0", "#ffe08a", "#ffffff", "#ffe08a", "#f4a6b0"][i]}" stroke="${AO}" stroke-width="5"/><circle r="4.5" fill="#e76f51"/></g>`).join(""),
  bow: `<g transform="translate(30 -2) rotate(14)"><path d="M0 0 L-34 -20 L-30 18Z M0 0 L34 -20 L30 18Z" fill="#e85d8a" stroke="${AO}" stroke-width="6" stroke-linejoin="round"/><circle r="10" fill="#ff8fb1" stroke="${AO}" stroke-width="5"/></g>`,
  tophat: `<g transform="rotate(-6)"><rect x="-30" y="-62" width="60" height="58" rx="6" fill="#2b2b2b" stroke="${AO}" stroke-width="6"/><rect x="-30" y="-20" width="60" height="12" fill="#8b1e1e"/><ellipse cx="0" cy="-2" rx="50" ry="10" fill="#2b2b2b" stroke="${AO}" stroke-width="6"/></g>`,
  wizard: `<g transform="rotate(-8)"><path d="M-38 -4 Q-12 -40 8 -96 Q20 -104 22 -90 Q26 -40 38 -4Z" fill="#6f4aa8" stroke="${AO}" stroke-width="6" stroke-linejoin="round"/><ellipse cx="0" cy="-2" rx="60" ry="13" fill="#5b3a8a" stroke="${AO}" stroke-width="6"/><path d="M6 -56 l4 9 10 1 -8 6 3 10 -9 -6 -9 6 3 -10 -8 -6 10 -1Z" fill="#f2c14e"/></g>`,
  crown: `<path d="M-30 4 L-32 -34 L-15 -18 L0 -42 L15 -18 L32 -34 L30 4Z" fill="#f2c14e" stroke="${AO}" stroke-width="6" stroke-linejoin="round"/><circle cx="0" cy="-8" r="6" fill="#e63946"/>`
};
const AHELD = {
  book: `<g transform="rotate(-12)"><rect x="-13" y="-16" width="26" height="32" rx="3" fill="#8b1e1e" stroke="${AO}" stroke-width="3"/><path d="M-7 -16 V16" stroke="#f2c14e" stroke-width="3"/></g>`,
  brush: `<g transform="rotate(24)"><rect x="-3.5" y="-24" width="7" height="36" rx="3" fill="#c68e64" stroke="${AO}" stroke-width="3"/><path d="M-5 -24 Q0 -42 5 -24Z" fill="#e63946" stroke="${AO}" stroke-width="3"/></g>`,
  lantern: `<circle cy="-4" r="16" fill="#ffd16655"/><path d="M0 -30 V-20" stroke="${AO}" stroke-width="3"/><rect x="-9" y="-20" width="18" height="26" rx="4" fill="#ffd166" stroke="${AO}" stroke-width="3"/>`
};
function accSvg(o, layer) {
  const f = CHF[avKey(o.k)]; if (!f) return "";
  const [cx, top, w, neck, hx] = f; let s = "";
  if (layer === "back" && o.acc === "robe") { const a = w * .46, b = w * .8, y0 = neck - 4; s = `<path d="M${cx - a} ${y0} Q${cx} ${y0 - 8} ${cx + a} ${y0} L${cx + b} 128 Q${cx} 134 ${cx - b} 128Z" fill="#3b2f5c" stroke="${AO}" stroke-width="3" stroke-linejoin="round"/>`; }
  if (layer === "front") {
    if (AHATS[o.hat] && !f[5]) s += `<g transform="translate(${cx} ${top + w * .14}) scale(${w / 100})">${AHATS[o.hat]}</g>`;
    if (AHELD[o.acc]) s += `<g transform="translate(${Math.min(hx, 110)} 100)">${AHELD[o.acc]}</g>`;
  }
  return s ? `<svg class="dacc ${layer}" viewBox="0 0 128 132" aria-hidden="true">${s}</svg>` : "";
}
// 更衣鏡和頭像用的大張動物（走路圖第 0 格）
const figBig = o => `<span class="dfig">${accSvg(o, "back")}<span class="sp" style="background-image:url(${BASE}img/walk/${avKey(o.k)}.webp)"></span>${accSvg(o, "front")}</span>`;
const dollBig = (o, vb) => o.t === "c" ? figBig(o) : kidSvg(o, "", vb);
// 舊資料換成小朋友時，保留原本的頭飾和配件
const myParse = s => { const o = dollParse(s); if (o) delete o.old; return o; };
let myDoll = myParse(ls.get("ai-doll", "")) || kidFrom(myAv);
/* ---------- 集章護照：在誰的書櫃寫過點評，就得到一枚蠟封 ---------- */
const hallBooths = () => (WG && WG.bs) || (lastHalls && lastHalls.hs[hallI] ? lastHalls.hs[hallI].list : []);
function stampSet() {
  const s = new Set(); if (!authUser) return s;
  for (const c of comments) if (!c.guest && cmMine(c)) s.add(c.booth);
  return s;
}
function stampInfo() {
  const bs = hallBooths().filter(b => !(myG && b.g === myG)), got = stampSet(), n = bs.filter(b => got.has(b.g)).length;
  return { bs, got, n, total: bs.length };
}
function lockOk(item, info = stampInfo()) {
  const r = DLOCK[item]; if (!r) return true; if (role === "teacher") return true;
  return r === "all" ? info.total >= 5 && info.n >= info.total : info.n >= r;
}
const lockTxt = item => DLOCK[item] === "all" ? "集滿大廳書櫃" : `${DLOCK[item]} 枚蠟封`;
const qList = () => Array.isArray(hallCfg.quests) ? hallCfg.quests : [];
let myQ = {}, qAll = null;
function renderPass() {
  const info = stampInfo(), bs = info.bs, mem = isMember();
  $("pStamps").textContent = `${info.n} / ${info.total}`;
  $("pBar").style.width = (info.total ? info.n / info.total * 100 : 0) + "%";
  $("pLv").hidden = role === "teacher";
  $("pLv").textContent = info.n >= info.total && info.total >= 5 ? "大書記官" : info.n >= 10 ? "資深書記官" : info.n >= 6 ? "書記官" : info.n >= 3 ? "見習書記官" : "新來的讀者";
  $("pGrid").innerHTML = bs.length ? bs.map(b => { const on = info.got.has(b.g), c = b.works[0]; return `<button type="button" class="pcell${on ? " on" : ""}" data-pgo="${esc(b.k)}" title="${on ? "已點評" : "還沒點評"}：${esc(b.name)}"><span class="pim">${c && c.thumb ? `<img src="${esc(c.thumb)}" alt="">` : ""}${on ? `<b class="seal">印</b>` : ""}</span><span class="pnm">${esc(b.name)}</span></button>`; }).join("") : `<p class="note">大廳還沒有其他人的書櫃。</p>`;
  $("pNote").textContent = !authUser ? "登入後，在書櫃寫下點評就能蓋上蠟封。" : role === "teacher" ? "老師帳號：所有服裝都已解鎖，可以預覽學生看到的獎勵。" : "到書櫃前寫一則點評，就會得到那一格的蠟封。";
  $("pRw").innerHTML = [["wizard", "🧙", "巫師帽"], ["lantern", "🏮", "古書提燈"], ["robe", "✨", "星空斗篷"], ["crown", "👑", "皇冠"]].map(([k, ic, nm]) => `<div class="prw${lockOk(k, info) ? " got" : ""}"><span>${ic}</span><b>${nm}</b><small>${lockTxt(k)}</small></div>`).join("");
  // 解謎任務
  const qs = qList(), opts = hallBooths().map(b => `<option value="${esc(b.g)}">${esc(b.code)} ${esc(b.name)}</option>`).join("");
  $("pQs").innerHTML = qs.length ? qs.map((q, i) => {
    const a = myQ[q.id];
    const ans = role === "student" && me ? (a ? `<div class="qa">✔ 你的答案：${esc(hallBooths().find(b => b.g === a.g)?.name || "（書櫃已移除）")}${a.why ? `・「${esc(a.why)}」` : ""} <button type="button" class="lnk" data-qedit="${esc(q.id)}">修改</button></div>`
      : `<div class="qf" data-qf="${esc(q.id)}"><select aria-label="選擇書櫃"><option value="">選一個書櫃…</option>${opts}</select><input maxlength="60" placeholder="為什麼？（一句話）"><button type="button" class="btn p" data-qsend="${esc(q.id)}">提交</button></div>`) : "";
    const tv = role === "teacher" && qAll ? `<details class="qans"><summary>看學生的答案（${qAll.filter(x => x.a[q.id]).length}）</summary><ul>${qAll.filter(x => x.a[q.id]).map(x => `<li><b>${esc(allStudents.find(s => s.sid === x.sid)?.name || x.sid)}</b>：${esc(hallBooths().find(b => b.g === x.a[q.id].g)?.name || "?")}${x.a[q.id].why ? `・「${esc(x.a[q.id].why)}」` : ""}</li>`).join("") || "<li>還沒有人作答。</li>"}</ul></details>` : "";
    return `<li class="${a ? "done" : ""}"><span class="qn">${a ? "✔" : i + 1}</span><div><div>${esc(q.q)}</div>${ans}${tv}</div></li>`;
  }).join("") : `<li class="none">${role === "teacher" ? "還沒有任務。在下面輸入題目，一行一題。" : "老師還沒出題。"}</li>`;
  $("pQEdit").hidden = role !== "teacher";
  if (role === "teacher" && document.activeElement !== $("pQTxt")) $("pQTxt").value = qs.map(q => q.q).join("\n");
  $("pQLogin").hidden = mem || !qs.length;
}
async function openPass() {
  if (role === "student" && sid) { try { const s = await getDoc(doc(fs, "hquest", sid)); myQ = s.exists() && s.data().a && typeof s.data().a === "object" ? s.data().a : {}; } catch (e) { myQ = {}; } }
  if (role === "teacher") { try { qAll = (await getDocs(collection(fs, "hquest"))).docs.map(d => ({ sid: d.id, a: (d.data() || {}).a || {} })); } catch (e) { qAll = []; } }
  renderPass(); $("passDlg").showModal();
}
$("pQs").onclick = async e => {
  const ed = e.target.closest("[data-qedit]"); if (ed) { delete myQ[ed.dataset.qedit]; renderPass(); return; }
  const b = e.target.closest("[data-qsend]"); if (!b || role !== "student" || !sid) return;
  const box = b.closest("[data-qf]"), g = box.querySelector("select").value, why = box.querySelector("input").value.trim().slice(0, 60);
  if (!g) { box.querySelector("select").focus(); return; }
  const a = { ...myQ, [b.dataset.qsend]: { g, why } };
  b.disabled = true;
  try { await setDoc(doc(fs, "hquest", sid), { a, at: Date.now() }); myQ = a; renderPass(); }
  catch (er) { b.disabled = false; $("pMsg").textContent = "答案沒有送出，請檢查網路。"; }
};
$("pQSave").onclick = async () => {
  const old = qList(), lines = $("pQTxt").value.split(/\r?\n/).map(l => l.trim().slice(0, 80)).filter(Boolean).slice(0, 10);
  const quests = lines.map((q, i) => ({ id: (old.find(o => o.q === q) || {}).id || "q" + Date.now().toString(36) + i, q }));
  try { await setDoc(doc(fs, "live", "hall"), { quests }, { merge: true }); $("pMsg").textContent = "✓ 任務已更新"; }
  catch (e) { $("pMsg").textContent = "任務沒有儲存，請檢查網路。"; }
};
$("pGrid").onclick = e => { const b = e.target.closest("[data-pgo]"); if (!b) return; $("passDlg").close(); const i = WG ? WG.bs.findIndex(x => x.k === b.dataset.pgo) : -1; if (i >= 0 && wMode) wGoTo(i); else openBooth(b.dataset.pgo); };
$("pClose").onclick = () => $("passDlg").close();

/* ---------- 魔法更衣鏡：選小朋友或動物，再換髮型、衣服、頭飾、配件 ---------- */
let dDraft = null, dTab = "who", dKid = null;
function openDoll() { dDraft = { ...myDoll }; dKid = myDoll.t === "k" ? { ...myDoll } : kidFrom(myAv); renderDoll(); $("dollMsg").textContent = ""; $("dollDlg").showModal(); }
function renderDoll() {
  const d = dDraft, info = stampInfo(), kid = d.t === "k", canHat = kid || hatOk(d.k);
  const tabs = [["who", "🧒 角色"]].concat(kid ? [["hair", "💇 髮型"], ["cloth", "👕 衣服"]] : [], [["hat", "🎩 頭飾"], ["acc", "🎒 配件"]]);
  if (!tabs.some(t => t[0] === dTab)) dTab = "who";
  $("dPrev").innerHTML = dollBig(d, "-4 -50 128 200");
  $("dTabs").innerHTML = tabs.map(([k, n]) => `<button type="button" data-dt="${k}" aria-pressed="${k === dTab}">${n}</button>`).join("");
  const opt = (on, inner, label, attr, lock) => `<button type="button" class="dopt${on ? " on" : ""}${lock ? " lock" : ""}" ${attr}${lock ? ` disabled title="${esc(lock)}"` : ""} aria-pressed="${on}"><span class="dv">${inner}</span><span class="dl">${label}</span>${lock ? `<span class="dlk">🔒 ${esc(lock)}</span>` : ""}</button>`;
  const sw = (key, list, name) => `<div class="dsw">${list.map((c, i) => `<button type="button" data-dc="${key}:${i}" aria-pressed="${d[key] === i}" style="background:${c}" aria-label="${name} ${i + 1}"></button>`).join("")}</div>`;
  let h = "";
  if (dTab === "who") h = `<p class="note">選「小朋友」可以換髮型和衣服；動物也能戴頭飾和配件。</p><div class="dgrid">${opt(kid, kidSvg({ ...dKid, hat: "", acc: "" }, "", "0 -2 120 150"), "小朋友", `data-dk="kid"`)}${Object.entries(AVATARS).map(([k, v]) => opt(!kid && d.k === k, figBig({ t: "c", k }), v.n, `data-dk="${k}"`)).join("")}</div>`;
  if (dTab === "hair") h = `<div class="dgrid">${DL.hair.map(([k, n]) => opt(d.hair === k, kidSvg({ ...d, hair: k, hat: "", acc: "" }, "", "4 0 112 104"), n, `data-dp="hair:${k}"`)).join("")}</div><h4>髮色</h4>${sw("hc", DL.hc, "髮色")}`;
  if (dTab === "cloth") h = `<h4>條紋上衣</h4>${sw("st", DL.st, "上衣顏色")}<h4>下身</h4><div class="dgrid">${DL.bt.map(([k, n]) => opt(d.bt === k, kidSvg({ ...d, bt: k, hat: "", acc: "" }, "", "20 86 80 60"), n, `data-dp="bt:${k}"`)).join("")}</div><h4>下身顏色</h4>${sw("bc", DL.bc, "下身顏色")}`;
  if (dTab === "hat") h = (canHat ? "" : `<p class="note">${esc(AVATARS[avKey(d.k)].n)}本來就戴著帽子，換其他角色才能戴頭飾。</p>`)
    + `<div class="dgrid">${DL.hat.map(([k, n]) => opt(d.hat === k, kid ? kidSvg({ ...d, hat: k, acc: "" }, "", "0 -48 120 150") : figBig({ ...d, k: canHat ? d.k : "c04", hat: k, acc: "" }), n, `data-dp="hat:${k}"`, !canHat && k ? "這個角色已經有帽子" : lockOk(k, info) ? "" : lockTxt(k))).join("")}</div>`;
  if (dTab === "acc") h = `<div class="dgrid">${DL.acc.map(([k, n]) => opt(d.acc === k, kid ? kidSvg({ ...d, hat: "", acc: k }) : figBig({ ...d, hat: "", acc: k }), n, `data-dp="acc:${k}"`, lockOk(k, info) ? "" : lockTxt(k))).join("")}</div>`;
  $("dBody").innerHTML = h;
  $("dSeal").textContent = role === "teacher" ? "老師帳號：全部服裝已解鎖" : `已集 ${info.n} 枚蠟封，集越多解鎖越多服裝`;
}
$("dTabs").onclick = e => { const b = e.target.closest("[data-dt]"); if (b) { dTab = b.dataset.dt; renderDoll(); } };
$("dBody").onclick = e => {
  const k = e.target.closest("[data-dk]"), p = e.target.closest("[data-dp]"), c = e.target.closest("[data-dc]");
  if (k) { const v = k.dataset.dk; dDraft = v === "kid" ? { ...dKid, hat: dDraft.hat, acc: dDraft.acc } : { t: "c", k: v, hat: hatOk(v) ? dDraft.hat : "", acc: dDraft.acc }; }
  else if (p) { const [f, v] = p.dataset.dp.split(":"); dDraft = { ...dDraft, [f]: v || "" }; }
  else if (c) { const [f, v] = c.dataset.dc.split(":"); dDraft = { ...dDraft, [f]: +v }; }
  else return;
  if (dDraft.t === "k") dKid = { ...dDraft };
  renderDoll();
};
$("dRand").onclick = () => {
  const pick = l => l[Math.floor(Math.random() * l.length)], n = l => Math.floor(Math.random() * l.length), info = stampInfo(), ok = l => l.filter(x => lockOk(x[0], info));
  if (dDraft.t === "c") { const k = pick(Object.keys(AVATARS)); dDraft = { t: "c", k, hat: hatOk(k) ? pick(ok(DL.hat))[0] : "", acc: pick(ok(DL.acc))[0] }; }
  else dKid = dDraft = { t: "k", hair: pick(DL.hair)[0], hc: n(DL.hc), st: n(DL.st), bt: pick(DL.bt)[0], bc: n(DL.bc), hat: pick(ok(DL.hat))[0], acc: pick(ok(DL.acc))[0] };
  renderDoll();
};
$("dCancel").onclick = () => $("dollDlg").close();
$("dSave").onclick = async () => {
  const s = dollStr(dDraft); myDoll = dollParse(s); ls.set("ai-doll", s);
  $("dollDlg").close(); wSig = ""; if (page === "hall") renderHall(); rtSend(true);
  if (role === "student" && sid) {
    const kav = me && me.av && me.av.k === "kid"; // 頭像選了「大廳的我」：一起換
    try { const dUp = kav ? { doll: s, av: { k: "kid", d: s }, updatedAt: Date.now() } : { doll: s, updatedAt: Date.now() }; await setDoc(doc(fs, "students", sid), dUp, { merge: true }); if (cid !== MAIN) await setDoc(fdoc(fs, "students", sid), dUp, { merge: true }); if (me) { me.doll = s; if (kav) { me.av = { k: "kid", d: s }; $("chipAv").innerHTML = avHtml(me.av); } } } catch (e) { }
  }
};

/* ---------- 多人同步：大家在大廳裡的位置、外觀和表情（Firebase Realtime Database） ---------- */
// 位置一律用「電腦版大廳」的座標傳送；手機的橫向走廊會換算到最近的書櫃
var RT = { mod: null, db: null, room: null, ref: null, off: null, peers: new Map(), live: false, err: "", last: 0, lastW: false, emo: "", emoAt: 0, loading: null };
const rtOn = () => !!firebaseConfig.databaseURL && !!fbApp;
async function rtLoad() {
  if (RT.db || !rtOn()) return RT.db;
  if (!RT.loading) RT.loading = import("https://www.gstatic.com/firebasejs/10.12.2/firebase-database.js").then(m => { RT.mod = m; RT.db = m.getDatabase(fbApp); return RT.db; }).catch(e => { RT.err = "load"; console.warn("即時同步載入失敗", e); return null; });
  return RT.loading;
}
const dFront = R => ({ x: R.x + R.w / 2, y: R.y + R.h + 30 });
const myName = () => role === "teacher" ? "老師" : str((me && me.nick) || "", 20) || "同學";
function deskPos() {
  if (!WG) return { x: 0, y: 0 };
  if (!WG.row) return { x: Math.round(W.me.x), y: Math.round(W.me.y) };
  const D = WG.desk; if (!D) return { x: 0, y: 0 };
  const i = wCurIdx(), f = dFront(D.rects[i] || D.rects[0]), off = W.me.x - (WG.rects[i] ? WG.rects[i].x + WG.rects[i].w / 2 : W.me.x);
  return { x: Math.round(f.x + off * 0.3), y: Math.round(f.y) };
}
function localPos(p) {
  if (!WG || !WG.row) return { x: p.x, y: p.y };
  const D = WG.desk; if (!D || !D.rects.length) return { x: p.x, y: WG.floor };
  let bi = 0, bd = 1e9; D.rects.forEach((R, i) => { const f = dFront(R), d = Math.hypot(f.x - p.x, f.y - p.y); if (d < bd) { bd = d; bi = i; } });
  const R = WG.rects[bi], fx = dFront(D.rects[bi]).x; return { x: R.x + R.w / 2 + (p.x - fx) * 0.6, y: WG.floor };
}
function rtState(full) {
  const p = deskPos(), s = { x: Math.max(0, Math.min(5000, p.x)), y: Math.max(0, Math.min(5000, p.y)), dir: W.me.dir < 0 ? -1 : 1, w: !!W.me.walk, t: RT.mod.serverTimestamp() };
  if (full) Object.assign(s, { n: myName(), d: dollStr(myDoll), r: role === "teacher" ? "t" : "s", e: RT.emo, et: RT.emoAt });
  return s;
}
async function rtJoin(room) {
  if (!rtOn() || !room) return;
  const db = await rtLoad(); if (!db || page !== "hall" || !wMode) return;
  if (RT.room === room) { if (authUser && !RT.ref) rtSend(true); return; }
  rtLeave(); RT.room = room; const M = RT.mod;
  const roomRef = M.ref(db, "hall/" + room);
  RT.off = M.onValue(roomRef, snap => {
    const v = snap.val() || {}, now = Date.now(), seen = new Set(); RT.live = true; RT.err = "";
    for (const [uid, x] of Object.entries(v)) {
      if (authUser && uid === authUser.uid) continue; if (!x || typeof x.x !== "number" || typeof x.y !== "number") continue;
      if (typeof x.t === "number" && now - x.t > 10 * 60000 + 120000) continue;
      seen.add(uid); const o = RT.peers.get(uid) || { dx: null, dy: null, emoUntil: 0, e: "", et: 0 };
      Object.assign(o, { x: x.x, y: x.y, dir: x.dir === -1 ? -1 : 1, w: !!x.w, n: str(x.n, 20) || "同學", r: x.r === "t" ? "t" : "s", d: str(x.d, 80) });
      if (x.e && x.et && x.et !== o.et) { o.e = str(x.e, 8); o.et = x.et; if (o.dx !== null) o.emoUntil = now + 4000; }
      RT.peers.set(uid, o);
    }
    for (const k of [...RT.peers.keys()]) if (!seen.has(k)) RT.peers.delete(k);
    rtPaint(true); wStart();
  }, e => { RT.err = "denied"; RT.live = false; console.warn("即時同步無法連線", e); rtPaint(true); });
  if (authUser) rtSend(true);
  wSig = ""; if (page === "hall") renderHall();
}
function rtSend(full) {
  if (!RT.db || !RT.room || !authUser || !WG) return;
  const M = RT.mod;
  if (!RT.ref) { RT.ref = M.ref(RT.db, `hall/${RT.room}/${authUser.uid}`); M.onDisconnect(RT.ref).remove().catch(() => { }); full = true; }
  RT.last = performance.now(); RT.lastW = !!W.me.walk;
  (full ? M.set(RT.ref, rtState(true)) : M.update(RT.ref, rtState(false))).catch(e => { if (!RT.err) { RT.err = "write"; console.warn("位置沒有同步", e); rtPaint(true); } });
}
function rtLeave() {
  if (!RT) return;
  if (RT.off) { RT.off(); RT.off = null; }
  if (RT.ref) { RT.mod.remove(RT.ref).catch(() => { }); RT.mod.onDisconnect(RT.ref).cancel().catch(() => { }); RT.ref = null; }
  RT.room = null; RT.peers.clear(); RT.live = false;
}
// 每一格畫面：自己的位置有變就送出（最多每 0.2 秒一次），其他人平滑移動到最新位置
function rtTick(dt) {
  if (RT.ref) { const t = performance.now(), moved = W.me.walk; if ((moved && t - RT.last > 200) || (!moved && RT.lastW)) rtSend(false); }
  if (!RT.peers.size) return;
  for (const [, o] of RT.peers) {
    const tp = localPos(o);
    if (o.dx === null) { o.dx = tp.x; o.dy = tp.y; }
    const dx = tp.x - o.dx, dy = tp.y - o.dy, d = Math.hypot(dx, dy), s = Math.max(240, d * 4) * dt;
    if (d <= s) { o.dx = tp.x; o.dy = tp.y; o.moving = false; } else { o.dx += dx / d * s; o.dy += dy / d * s; o.moving = true; }
  }
  rtPaint(false);
}
function rtPaint(rebuild) {
  const box = $("wPeers"), cnt = $("wOnline"); if ($("wOnline2")) $("wOnline2").textContent = RT.live ? `👥 ${RT.peers.size + (RT.ref ? 1 : 0)} 人在大廳` : ""; if (cnt) cnt.textContent = RT.live ? `👥 ${RT.peers.size + (RT.ref ? 1 : 0)} 人在大廳` : RT.err === "denied" || RT.err === "load" ? "多人同步還沒開啟" : rtOn() ? "連線中…" : "";
  if (!box) return; const now = Date.now();
  if (rebuild || box.children.length !== RT.peers.size) {
    box.innerHTML = [...RT.peers].map(([uid, o]) => `<div class="wp peer${o.r === "t" ? " tch" : ""}" data-peer="${esc(uid)}">${figHtml(dollParse(o.d) || kidFrom(uid))}<i>${o.r === "t" ? "🎓 " : ""}${esc(o.n)}</i><s class="wemo"></s></div>`).join("");
  }
  for (const [uid, o] of RT.peers) {
    const el = box.querySelector(`[data-peer="${CSS.escape(uid)}"]`); if (!el || o.dx === null) continue;
    place(el, { x: o.dx, y: o.dy, dir: o.dir, walk: o.moving || o.w });
    const em = el.querySelector(".wemo"), show = o.emoUntil > now ? o.e : ""; if (em.textContent !== show) em.textContent = show;
  }
}
function rtEmote(e) {
  RT.emo = e; RT.emoAt = Date.now(); const m = $("wMe"); if (m) { const s = m.querySelector(".wemo"); s.textContent = e; clearTimeout(rtEmote.t); rtEmote.t = setTimeout(() => { s.textContent = ""; }, 4000); }
  if (RT.ref) RT.mod.update(RT.ref, { e, et: RT.emoAt, t: RT.mod.serverTimestamp() }).catch(() => { });
}
document.addEventListener("visibilitychange", () => { if (!RT.ref) return; if (document.hidden) { RT.mod.remove(RT.ref).catch(() => { }); } else rtSend(true); });

function renderAvPick() {
  $("avPick").innerHTML = Object.entries(AVATARS).map(([k, v]) => `<button type="button" class="avb" data-av="${k}" aria-pressed="${k === myAv}" title="${v.n}">${charImg(k)}</button>`).join("");
}
/* ---------- 學生個人資料 ---------- */
// 頭像：{ k: 角色 } 或 { k, img: 128px JPEG dataURL }；只存在學生自己的資料裡，不公開
function cleanAv(a) {
  if (a && a.k === "kid") { const o = dollParse(a.d); return { k: "kid", d: dollStr(o || myDoll) }; }
  const k = avKey(a && a.k), img = a && typeof a.img === "string" && a.img.length <= 60000 && /^data:image\/jpeg;base64,[A-Za-z0-9+/=]+$/.test(a.img) ? a.img : "";
  return img ? { k, img } : { k };
}
function avHtml(a) { a = cleanAv(a); if (a.k === "kid") { const o = dollParse(a.d) || DDEF; return o.t === "c" ? `<span class="avfig">${figBig(o)}</span>` : kidSvg(o, "avk", "18 8 84 84"); } return a.img ? `<img src="${a.img}" alt="">` : charImg(a.k); }
let meDraft = null;
const meBase = () => ({ name: me.name, nick: me.nick, av: cleanAv(me.av) });
const meDirty = () => !!meDraft && JSON.stringify(meDraft) !== JSON.stringify(meBase());
function renderMePage() {
  if (!me) return;
  if (!meDirty()) { meDraft = meBase(); if (document.activeElement !== $("meName")) $("meName").value = me.name; if (document.activeElement !== $("meNick")) $("meNick").value = me.nick; }
  $("meSid").value = me.sid; $("meCls").value = me.cls || "（未填）"; $("meSeat").value = me.seat || "（未填）";
  const pv = authUser && (authUser.providerData || []).some(x => x.providerId === "google.com");
  $("meAcct").textContent = pv ? "Google 帳號" : "學號＋密碼"; $("meMail").textContent = pv ? (authUser.email || "") : "";
  paintMe();
}
function paintMe() {
  const d = meDraft; $("bigAv").innerHTML = avHtml(d.av);
  $("sideName").textContent = d.name || "（未填姓名）";
  $("sideMeta").textContent = [me.cls, me.seat && me.seat + " 號"].filter(Boolean).join(" · ");
  $("avRm").hidden = !d.av.img;
  $("avGrid").innerHTML = `<button type="button" class="avc" data-k="kid" aria-pressed="${d.av.k === "kid"}"><span class="mav">${avHtml({ k: "kid", d: dollStr(myDoll) })}</span>大廳的我</button>` + Object.entries(AVATARS).map(([k, v]) => `<button type="button" class="avc" data-k="${k}" aria-pressed="${!d.av.img && d.av.k === k}"><span class="mav">${avHtml({ k })}</span>${v.n}</button>`).join("");
  const dirty = meDirty(); $("meSave").disabled = !dirty; $("meReset").hidden = !dirty;
}
["meName", "meNick"].forEach(id => $(id).addEventListener("input", () => {
  if (!meDraft) return; meDraft.name = $("meName").value.trim().slice(0, 20); meDraft.nick = $("meNick").value.trim().slice(0, 20);
  $("meMsg").textContent = ""; $("meName").classList.remove("bad"); paintMe();
}));
$("avGrid").onclick = e => { const b = e.target.closest("[data-k]"); if (!b || !meDraft) return; meDraft.av = b.dataset.k === "kid" ? { k: "kid", d: dollStr(myDoll) } : { k: b.dataset.k }; $("meMsg").textContent = ""; paintMe(); };
$("avRm").onclick = () => { if (!meDraft) return; meDraft.av = { k: avKey(meDraft.av.k) }; paintMe(); };
$("avFile").onchange = async e => {
  const f = e.target.files[0]; e.target.value = ""; if (!f || !meDraft) return;
  try {
    const bmp = await createImageBitmap(f), sd = Math.min(bmp.width, bmp.height), c = document.createElement("canvas"); c.width = c.height = 128;
    const x = c.getContext("2d"); x.fillStyle = "#fff"; x.fillRect(0, 0, 128, 128);
    x.drawImage(bmp, (bmp.width - sd) / 2, (bmp.height - sd) / 2, sd, sd, 0, 0, 128, 128);
    let img = "", q = 0.85; for (let i = 0; i < 5; i++) { img = c.toDataURL("image/jpeg", q); if (img.length <= 60000) break; q -= 0.15; }
    meDraft.av = { k: avKey(meDraft.av.k), img }; $("meMsg").textContent = ""; paintMe();
  } catch (er) { $("meMsg").textContent = "讀不到這張圖片，請換一張試試。"; }
};
$("meReset").onclick = () => { meDraft = null; $("meName").value = me.name; $("meNick").value = me.nick; $("meMsg").textContent = ""; renderMePage(); };
$("meF").onsubmit = async e => {
  e.preventDefault(); if (!me || !meDirty()) return; const d = meDraft;
  if (!d.name) { $("meMsg").textContent = "請填寫姓名。"; $("meName").classList.add("bad"); $("meName").focus(); return; }
  if (!d.nick) { $("meMsg").textContent = "請填寫展覽館暱稱。"; $("meNick").focus(); return; }
  const now = Date.now(), up = { name: d.name, nick: d.nick, av: cleanAv(d.av), updatedAt: now };
  if (d.name !== me.name) up.log = (me.log || []).concat({ at: now, ev: "name", t: `${me.name} → ${d.name}` }).slice(-400);
  $("meSave").disabled = true; $("meMsg").textContent = "儲存中…";
  try {
    await setDoc(doc(fs, "students", sid), up, { merge: true });
    if (cid !== MAIN) await setDoc(fdoc(fs, "students", sid), { name: up.name, nick: up.nick, av: up.av, updatedAt: now }, { merge: true });
    if (d.nick !== me.nick) { const gx = await getDoc(doc(fs, "gidOf", sid)).catch(() => null); if (gx && gx.exists() && okId(gx.data().g)) await setDoc(doc(fs, "gal", gx.data().g), { name: d.nick }, { merge: true }).catch(() => { }); }
    Object.assign(me, { name: up.name, nick: up.nick, av: up.av }); if (up.av.k !== "kid" && myAv !== up.av.k) { myAv = up.av.k; ls.set("ai-avatar", myAv); renderAvPick(); } if (up.log) me.log = up.log;
    meDraft = null; render(); $("meMsg").textContent = "✓ 已儲存";
  } catch (er) { $("meMsg").textContent = "儲存失敗，請檢查網路後再試。"; paintMe(); }
};

$("wDoll").onclick = openDoll; $("wPass").onclick = openPass;
$("wEmo").onclick = e => { const b = e.target.closest("[data-emo]"); if (b) rtEmote(b.dataset.emo); };
renderAvPick();
function setWalkMode(on) { wMode = on; ls.set("ai-walk", on); wSig = ""; renderHall(); }
/* 全螢幕大廳：點「進入展示館大廳」後整個畫面變成大廳，右邊是作品與點評，下方是工具列 */
var fsOn = false, fsNative = false;
const boothHome = document.createComment("booth");
function enterFs() {
  if (fsOn || $("walk").hidden) return; fsOn = true;
  const bo = $("booth"); if (!boothHome.parentNode) bo.before(boothHome); $("wSide").append(bo);
  $("walk").classList.add("fs"); document.body.style.overflow = "hidden";
  const h = lastHalls && lastHalls.hs[hallI]; $("wHallName").textContent = h ? h.name + `（${h.list.length} 個書櫃）` : "";
  const el = document.documentElement; if (el.requestFullscreen && !document.fullscreenElement) el.requestFullscreen().then(() => { fsNative = true; }).catch(() => { });
  wSig = ""; renderHall(); requestAnimationFrame(() => { wFit(); drawWalk(); $("wStage").focus && $("wStage").focus(); });
}
function exitFs() {
  if (!fsOn) return; fsOn = false;
  $("walk").classList.remove("fs"); document.body.style.overflow = "";
  if (boothHome.parentNode) boothHome.replaceWith($("booth"));
  if (fsNative && document.fullscreenElement) document.exitFullscreen().catch(() => { }); fsNative = false;
  WK.clear(); wSig = ""; if (page === "hall") renderHall();
}
document.addEventListener("fullscreenchange", () => { if (!document.fullscreenElement && fsNative) { fsNative = false; exitFs(); } else requestAnimationFrame(wFit); });
$("wEnter").onclick = enterFs; $("wExit").onclick = exitFs;
document.addEventListener("keydown", e => {
  if (!fsOn || e.key !== "Escape" || !$("lb").hidden || dlg.open || $("dollDlg").open || $("passDlg").open) return;
  if (openSid) { openSid = null; renderHall(); } else exitFs();
});
$("modeWalk").onclick = () => { setWalkMode(true); enterFs(); }; $("modeList").onclick = () => setWalkMode(false);

/* 作品大圖（燈箱）：點作品圖放大，可縮放、拖曳，手機可雙指縮放 */
let lbZ = 1, lbPinch = null;
function lbApply() { const im = $("lbI"); im.style.width = lbZ > 1 ? lbZ * 100 + "%" : ""; im.style.maxWidth = lbZ > 1 ? "none" : ""; im.style.maxHeight = lbZ > 1 ? "none" : ""; $("lbS").classList.toggle("z", lbZ > 1); $("lbP").textContent = Math.round(lbZ * 100) + "%"; }
function lbZoom(z, cx, cy) {
  const sc = $("lbS"), old = lbZ; lbZ = Math.max(1, Math.min(5, z)); if (lbZ === old) return;
  const r = sc.getBoundingClientRect(), px = (cx ?? r.width / 2), py = (cy ?? r.height / 2);
  const fx = (sc.scrollLeft + px) / (sc.scrollWidth || 1), fy = (sc.scrollTop + py) / (sc.scrollHeight || 1);
  lbApply(); sc.scrollLeft = fx * sc.scrollWidth - px; sc.scrollTop = fy * sc.scrollHeight - py;
}
function openLb(id) {
  const w = works.find(x => x.id === id); if (!w) return;
  lbZ = 1; $("lbI").src = w.thumb; $("lbI").alt = w.t; $("lbT").textContent = w.t; lbApply(); $("lb").hidden = false; document.body.style.overflow = "hidden"; $("lbX").focus();
  loadImg(id).then(src => { if (!$("lb").hidden && src && src.startsWith("data:image/")) $("lbI").src = src; });
}
function closeLb() { $("lb").hidden = true; document.body.style.overflow = ""; }
$("lbX").onclick = closeLb; $("lbIn").onclick = () => lbZoom(lbZ * 1.5); $("lbOut").onclick = () => lbZoom(lbZ / 1.5);
$("lbS").onclick = e => { if (e.target === $("lbS") && lbZ === 1) closeLb(); };
$("lbI").ondblclick = e => { const r = $("lbS").getBoundingClientRect(); lbZoom(lbZ > 1 ? 1 : 2.5, e.clientX - r.left, e.clientY - r.top); };
$("lbS").addEventListener("wheel", e => { if (!e.ctrlKey && lbZ === 1 && Math.abs(e.deltaY) < 40) return; e.preventDefault(); const r = $("lbS").getBoundingClientRect(); lbZoom(lbZ * (e.deltaY < 0 ? 1.15 : 1 / 1.15), e.clientX - r.left, e.clientY - r.top); }, { passive: false });
const tDist = t => Math.hypot(t[0].clientX - t[1].clientX, t[0].clientY - t[1].clientY);
$("lbS").addEventListener("touchstart", e => { if (e.touches.length === 2) { const r = $("lbS").getBoundingClientRect(); lbPinch = { d: tDist(e.touches), z: lbZ, x: (e.touches[0].clientX + e.touches[1].clientX) / 2 - r.left, y: (e.touches[0].clientY + e.touches[1].clientY) / 2 - r.top }; } }, { passive: true });
$("lbS").addEventListener("touchmove", e => { if (lbPinch && e.touches.length === 2) { e.preventDefault(); lbZoom(lbPinch.z * tDist(e.touches) / lbPinch.d, lbPinch.x, lbPinch.y); } }, { passive: false });
$("lbS").addEventListener("touchend", e => { if (e.touches.length < 2) lbPinch = null; });
// 拖曳平移（滑鼠）
let lbDrag = null;
$("lbS").addEventListener("pointerdown", e => { if (lbZ > 1 && e.pointerType === "mouse") { lbDrag = { x: e.clientX, y: e.clientY, l: $("lbS").scrollLeft, t: $("lbS").scrollTop }; e.preventDefault(); } });
window.addEventListener("pointermove", e => { if (lbDrag) { $("lbS").scrollLeft = lbDrag.l - (e.clientX - lbDrag.x); $("lbS").scrollTop = lbDrag.t - (e.clientY - lbDrag.y); } });
window.addEventListener("pointerup", () => { lbDrag = null; });
document.addEventListener("keydown", e => { if ($("lb").hidden) return; if (e.key === "Escape") closeLb(); if (e.key === "+" || e.key === "=") lbZoom(lbZ * 1.5); if (e.key === "-") lbZoom(lbZ / 1.5); }, true);

/* 我的攤位 */
const myBooth = () => myG ? gal.find(b => b.g === myG) : null;
const myWorks = () => myG ? works.filter(w => w.g === myG).sort((a, b) => a.at - b.at) : [];
function renderMy() {
  $("mybooth").hidden = !showMy || role !== "student"; if ($("mybooth").hidden) return;
  if (document.activeElement !== $("myIntro")) $("myIntro").value = myBooth()?.intro || "";
  if (document.activeElement !== $("myNick")) $("myNick").value = me?.nick || "";
  const ws = myWorks(), box = $("myWorks"); box.innerHTML = "";
  if (!ws.length) box.innerHTML = `<p class="note" style="margin:0">還沒有作品，上傳第一件後你的攤位就會出現在展覽館。展覽館是公開的，訪客只會看到你的姓名、班級、介紹和作品，看不到學號。</p>`;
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
$("mySaveIntro").onclick = async () => {
  if (!me) return;
  const nick = $("myNick").value.trim().slice(0, 20); if (!nick) { $("myMsg").textContent = "請先填寫暱稱。"; $("myNick").focus(); return; }
  try {
    if (nick !== me.nick) { await setDoc(doc(fs, "students", sid), { nick, updatedAt: Date.now() }, { merge: true }); if (cid !== MAIN) await setDoc(fdoc(fs, "students", sid), { nick, updatedAt: Date.now() }, { merge: true }); }
    me.nick = nick; const g = await ensureG(); await setDoc(doc(fs, "gal", g), { name: nick, cls: me.cls || "", seat: "", intro: $("myIntro").value.trim().slice(0, 400) }); $("myMsg").textContent = "已儲存";
  }
  catch (e) { $("myMsg").textContent = "儲存失敗，請檢查網路。"; }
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
  if (!me.nick) { $("myMsg").textContent = "請先在上方填寫展覽館暱稱並儲存，再上傳作品。"; $("myNick").focus(); return; }
  $("upBtn").disabled = true; $("myMsg").textContent = "壓縮並上傳中…";
  try {
    const img = await shrink(f, 1600, 900000), thumb = await shrink(f, 360, 60000);
    if (!img || !thumb) throw new Error("too_big");
    const g = await ensureG(), id = newId();
    await setDoc(doc(fs, "gimgs", id), { g, img });
    await setDoc(doc(fs, "gworks", id), { g, t: $("upT").value.trim().slice(0, 40) || "未命名作品", d: $("upD").value.trim().slice(0, 300), thumb, at: Date.now(), term: curTerm, cls: me.cls || "" });
    $("upf").reset(); $("myMsg").textContent = "上傳完成！";
  } catch (err) { $("myMsg").textContent = err.message === "too_big" ? "圖片太大，壓縮後仍超過限制，請換一張。" : "上傳失敗，請檢查網路後再試。"; }
  $("upBtn").disabled = false; renderMy();
};
$("myWorks").onclick = e => {
  const b = e.target.closest("[data-mydel]"); if (!b) return;
  if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定刪除？"; return; }
  const id = b.dataset.mydel; deleteDoc(doc(fs, "gworks", id)).catch(() => { }); deleteDoc(doc(fs, "gimgs", id)).catch(() => { });
};

/* ---------- 作業規劃（學習歷程） ---------- */
const QT = { short: "簡答（一行）", long: "詳答（多行）", image: "上傳圖片", colors: "配色色票", checks: "勾選清單", radio: "單選題", steps: "步驟與時間表", url: "網址連結", work: "選擇展覽館作品" };
const DEFAULT_Q = [
  { label: "這次的主題與目標", hint: "你要做什麼？完成後希望達到什麼效果？", type: "long", sec: "A", req: true },
  { label: "延續上一次：要保留、改進或延伸什麼", hint: "對照上一堂的反思和老師回饋", type: "long", sec: "A", req: false },
  { label: "構想說明", hint: "用文字描述你的設計構想", type: "long", sec: "A", req: true },
  { label: "草圖", hint: "上傳手繪草圖或線框圖", type: "image", sec: "A", req: false },
  { label: "配色", hint: "", type: "colors", sec: "A", req: false },
  { label: "預計使用的 Illustrator 工具", hint: "", type: "checks", sec: "A", req: false, opts: ["選取工具", "直接選取", "鋼筆工具", "形狀建立程式", "路徑管理員", "漸層", "漸層網格", "文字工具", "即時上色", "影像描圖", "寬度工具", "圖層"] },
  { label: "製作步驟與時間分配", hint: "", type: "steps", sec: "A", req: false },
  { label: "參考資料", hint: "貼上網址或寫下靈感來源", type: "url", sec: "A", req: false },
  { label: "實際完成情況", hint: "完成了哪些？和規劃相比有什麼調整？", type: "long", sec: "B", req: false },
  { label: "遇到的困難與解決方法", hint: "", type: "long", sec: "B", req: false },
  { label: "下次想改進的地方", hint: "這一題會出現在下一堂課規劃的最上方", type: "long", sec: "B", req: false, carry: true },
  { label: "本堂作品", hint: "從你的展覽館攤位選一件", type: "work", sec: "B", req: false }
];
let lessons = [], allLessons = [], plans = [], admins = [], staffRole = null;
function applyTerm() { lessons = allLessons.filter(l => tOf(l) === vTerm()); students = allStudents.filter(s => !s.out && s.terms.includes(vTerm())); }
let pSel = null, pDraft = null, pSaveT = null, pTab = "prog", pvSel = null, lEd = null, qEd = null;
const isOwnerUI = () => staffRole === "owner", canManage = () => staffRole === "owner" || staffRole === "teacher";
const fid = () => "q" + Date.now().toString(36) + Math.random().toString(36).slice(2, 5);
const cleanQ = l => (Array.isArray(l) ? l : []).slice(0, 40).map(q => ({ id: /^[\w-]{1,40}$/.test(q.id || "") ? q.id : fid(), label: str(q.label, 80) || "未命名題目", hint: str(q.hint, 160), type: QT[q.type] ? q.type : "long", sec: q.sec === "B" ? "B" : "A", req: !!q.req, carry: !!q.carry, opts: Array.isArray(q.opts) ? q.opts.slice(0, 30).map(o => str(o, 30)).filter(Boolean) : [] }));
const lessonNo = l => lessons.indexOf(l) + 1;
const planOf = (s, lid) => plans.find(p => p.sid === s && p.lid === lid);
const prevLesson = l => { const i = lessons.indexOf(l); return i > 0 ? lessons[i - 1] : null; };
function planStatus(p) { if (!p) return ["", "未開始"]; if (p.tc) return ["f", "已回饋"]; if (p.status === "submitted") return ["s", "已提交"]; return ["d", "草稿"]; }

function renderPlan() {
  const tv = role === "teacher";
  if (pSel) { const L = allLessons.find(x => x.id === pSel); if (L && tOf(L) !== vTerm()) { viewTerm = tOf(L); applyTerm(); renderTermBar(); } }
  $("pStu").hidden = tv; $("pTea").hidden = !tv;
  if (tv) return renderPlanTeacher();
  renderPlanStudent();
}

/* 學生端 */
function visibleLessons() { return lessons.filter(l => l.open || planOf(sid, l.id)); }
function renderPlanStudent() {
  const vis = visibleLessons();
  if (!pSel || !vis.some(l => l.id === pSel)) { const openL = vis.filter(l => l.open); pSel = (openL[openL.length - 1] || vis[vis.length - 1] || {}).id || null; }
  $("pTl").innerHTML = lessons.map(l => {
    const p = planOf(sid, l.id), [c, t] = planStatus(p), lock = !l.open && !p;
    return `<li class="${l.id === pSel ? "on " : ""}${p && p.status === "submitted" ? "ok " : ""}${lock ? "lock" : ""}" data-pl="${esc(l.id)}"${lock ? "" : ' tabindex="0"'}><span class="pt"></span><div class="no">第 ${lessonNo(l)} 堂${l.date ? " · " + esc(l.date) : ""}</div><div class="tt">${esc(l.title)}</div><span class="chip ${lock ? "" : c}">${lock ? "尚未開放" : t}</span></li>`;
  }).join("") || `<li class="lock" style="padding-left:10px">老師還沒有安排課次。</li>`;
  renderPlanEditor();
}
$("pTl").onclick = e => { const li = e.target.closest("[data-pl]"); if (!li || li.classList.contains("lock")) return; flushPlan(); pSel = li.dataset.pl; pDraft = null; try { location.hash = "plan-" + pSel; } catch (er) { } renderPlanStudent(); };
$("pTl").onkeydown = e => { if (e.key === "Enter") $("pTl").onclick(e); };

function fieldInput(q, v, ro) {
  const id = esc(q.id), dis = ro ? " disabled" : "";
  switch (q.type) {
    case "short": return `<input data-f="${id}" maxlength="200" value="${esc(v || "")}"${dis}>`;
    case "url": return `<input data-f="${id}" maxlength="400" value="${esc(v || "")}" placeholder="https://…"${dis}>`;
    case "long": return `<textarea data-f="${id}" maxlength="2000"${dis}>${esc(v || "")}</textarea>`;
    case "image": return `${typeof v === "string" && v.startsWith("data:image/") ? `<img class="imgp" src="${esc(v)}" alt="${esc(q.label)}">` : `<div class="note" style="margin:0">尚未上傳</div>`}${ro ? "" : `<div class="row"><label class="btn" style="display:inline-flex;align-items:center;cursor:pointer">上傳圖片<input type="file" accept="image/png,image/jpeg,image/webp" data-img="${id}" hidden></label>${v ? `<button class="btn" data-imgx="${id}" type="button">移除</button>` : ""}<span class="note" style="margin:0">會自動壓縮</span></div>`}`;
    case "colors": { const a = Array.isArray(v) ? v.filter(c => /^#[0-9a-f]{6}$/i.test(c)) : []; return `<div class="sw">${a.map((c, i) => `<i style="background:${c}" title="${c}"></i>${ro ? "" : `<button class="x" data-cx="${id}|${i}" type="button" aria-label="移除 ${c}">✕</button>`}`).join("")}${ro ? (a.length ? "" : `<span class="note" style="margin:0">未填寫</span>`) : `<label class="btn" style="display:inline-flex;align-items:center;gap:6px;cursor:pointer">＋ 新增顏色<input type="color" data-cadd="${id}" style="width:32px;height:28px;padding:0;border:0;min-height:0"></label>`}</div>`; }
    case "checks": { const a = Array.isArray(v) ? v : []; return `<div class="tg">${q.opts.map(o => `<label class="${a.includes(o) ? "on" : ""}"><input type="checkbox" data-chk="${id}" value="${esc(o)}"${a.includes(o) ? " checked" : ""}${dis}>${esc(o)}</label>`).join("") || `<span class="note">老師尚未設定選項</span>`}</div>`; }
    case "radio": { const cur = typeof v === "string" ? v : ""; return `<div class="tg" role="radiogroup">${q.opts.map(o => `<label class="${o === cur ? "on" : ""}"><input type="radio" name="r_${id}" data-f="${id}" value="${esc(o)}"${o === cur ? " checked" : ""}${dis}>${esc(o)}</label>`).join("") || `<span class="note">老師尚未設定選項</span>`}</div>`; }
    case "steps": { const a = Array.isArray(v) && v.length ? v : (ro ? [] : [{ t: "", m: "" }]); const tot = a.reduce((s, r) => s + (+r.m || 0), 0);
      return `<div class="scroll"><table class="steps"><thead><tr><th>步驟</th><th style="width:100px">預計分鐘</th>${ro ? "" : "<th style='width:50px'></th>"}</tr></thead><tbody>${a.map((r, i) => `<tr><td><input data-st="${id}|${i}|t" value="${esc(r.t || "")}" maxlength="80"${dis}></td><td><input data-st="${id}|${i}|m" value="${esc(r.m || "")}" inputmode="numeric" maxlength="4"${dis}></td>${ro ? "" : `<td><button class="x lnk" data-sx="${id}|${i}" type="button" aria-label="刪除步驟">✕</button></td>`}</tr>`).join("")}</tbody></table></div>${ro ? "" : `<div><button class="btn" data-sadd="${id}" type="button">＋ 新增步驟</button> <span class="note">合計 ${tot} 分鐘</span></div>`}`; }
    case "work": { const gg = gFor(ro ? pvSel?.sid : sid), my = gg ? works.filter(w => w.g === gg) : []; const w = my.find(x => x.id === v);
      return ro ? (w ? `<div class="row"><img src="${esc(w.thumb)}" alt="" style="width:120px;border-radius:6px"><span>${esc(w.t)}</span></div>` : `<span class="note">未選擇</span>`)
        : `<select data-f="${id}"><option value="">（還沒選）</option>${my.map(x => `<option value="${esc(x.id)}"${x.id === v ? " selected" : ""}>${esc(x.t)}</option>`).join("")}</select>${my.length ? "" : `<div class="note">你的展覽館攤位還沒有作品，先到「作品展覽館」上傳。</div>`}`; }
  }
  return "";
}
function carryBox(l, s) {
  const pl = prevLesson(l); if (!pl) return "";
  const pp = planOf(s, pl.id); const cq = pl.fields.filter(q => q.carry);
  const items = cq.map(q => pp && pp.a[q.id] ? `<div><b>${esc(q.label)}：</b>${esc(String(pp.a[q.id]))}</div>` : "").join("");
  const tc = pp && pp.tc ? `<div style="margin-top:6px"><b>老師回饋：</b>${esc(pp.tc)}</div>` : "";
  if (!items && !tc) return "";
  return `<div class="prev" style="margin-top:16px"><h4>延續上一堂：第 ${lessonNo(pl)} 堂「${esc(pl.title)}」</h4>${items}${tc}</div>`;
}
function renderPlanEditor() {
  const ed = $("pEd"), l = lessons.find(x => x.id === pSel);
  if (!l) { ed.innerHTML = `<p class="note">目前沒有開放的規劃表。老師開放後，這裡就會出現。</p>`; return; }
  const p = planOf(sid, l.id); if (!pDraft || pDraft.lid !== l.id) pDraft = { lid: l.id, a: JSON.parse(JSON.stringify(p ? p.a : {})) };
  const ro = !l.open, [c, t] = planStatus(p), A = pDraft.a;
  const qs = sec => l.fields.filter(q => q.sec === sec).map((q, i) => `<div class="q"><b>${esc(q.label)}${q.req ? ' <span class="req">*</span>' : ""}</b>${q.hint ? `<small>${esc(q.hint)}</small>` : ""}${fieldInput(q, A[q.id], ro)}</div>`).join("");
  ed.innerHTML = `<div class="row" style="justify-content:space-between"><span class="kind">第 ${lessonNo(l)} 堂${l.date ? " · " + esc(l.date) : ""}</span><span class="chip ${c}" id="pSt">${t}${p && p.updatedAt ? " · " + dt(p.updatedAt) : ""}</span></div>
    <h2 style="font-size:30px;margin:10px 0 12px">${esc(l.title)}</h2>
    ${l.brief ? `<div class="brief"><b>老師的作業說明</b><p class="ro">${esc(l.brief)}</p></div>` : ""}
    ${carryBox(l, sid)}
    ${l.fields.some(q => q.sec === "A") ? `<h3 class="sec">一、課前規劃 <span>動手前填寫</span></h3>${qs("A")}` : ""}
    ${l.fields.some(q => q.sec === "B") ? `<h3 class="sec">二、課後反思 <span>下課前填寫</span></h3>${qs("B")}` : ""}
    <div class="fb" style="margin-top:16px"><b>老師回饋</b><p class="ro" style="color:${p && p.tc ? "var(--ink)" : "var(--mut)"}">${p && p.tc ? esc(p.tc) : "提交後，老師的回饋會顯示在這裡。"}</p></div>
    ${ro ? `<p class="note">這堂課的規劃表已關閉，只能查看。</p>` : `<div class="bar"><span class="saveSt" id="pSave">內容會自動儲存，提交後仍可修改。</span><div class="row"><button class="btn" id="pSaveBtn" type="button">儲存草稿</button><button class="btn p" id="pSubmit" type="button">${p && p.status === "submitted" ? "更新提交" : "提交規劃給老師"}</button></div></div>`}`;
  if (ro) return;
  $("pSaveBtn").onclick = () => savePlan(false);
  $("pSubmit").onclick = () => {
    const miss = l.fields.filter(q => q.req && !hasVal(A[q.id]));
    if (miss.length) { $("pSave").textContent = "還有必填題目沒寫：" + miss.map(q => q.label).join("、"); $("pSave").style.color = "var(--warn)"; return; }
    savePlan(true);
  };
}
const hasVal = v => Array.isArray(v) ? v.some(x => typeof x === "object" ? (x.t || x.m) : x) : !!(v && String(v).trim());
function markDirty() { const s = $("pSave"); if (s) { s.style.color = ""; s.textContent = "編輯中…"; } clearTimeout(pSaveT); pSaveT = setTimeout(() => savePlan(false), 1500); }
function flushPlan() { if (pSaveT) { clearTimeout(pSaveT); pSaveT = null; savePlan(false); } }
let pq = Promise.resolve();
function savePlan(submit) {
  clearTimeout(pSaveT); pSaveT = null;
  if (role !== "student" || !pDraft) return;
  const l = lessons.find(x => x.id === pDraft.lid); if (!l || !l.open) return;
  const p = planOf(sid, l.id), now = Date.now();
  const body = { sid, lid: l.id, a: JSON.parse(JSON.stringify(pDraft.a)), updatedAt: now, status: submit ? "submitted" : (p && p.status === "submitted" ? "submitted" : "draft") };
  if (submit) body.submittedAt = now;
  const size = JSON.stringify(body).length;
  if (size > 950000) { $("pSave").textContent = "內容太大了（多半是圖片），請移除一張圖片再試。"; $("pSave").style.color = "var(--warn)"; return; }
  pq = pq.then(() => setDoc(doc(fs, "plans", sid + "__" + l.id), body, { merge: true }))
    .then(() => { const s = $("pSave"); if (s) { s.style.color = ""; s.textContent = (submit ? "已提交！" : "已自動儲存 ") + dt(now); }
      if (submit && me) { me.log = (me.log || []).concat({ at: now, ev: "plan", t: `第 ${lessonNo(l)} 堂規劃：${l.title}` }); saveMe(); } })
    .catch(() => { const s = $("pSave"); if (s) { s.textContent = "儲存失敗，請檢查網路。"; s.style.color = "var(--warn)"; } });
}
$("pEd").addEventListener("input", e => {
  const t = e.target; if (!pDraft) return; const A = pDraft.a;
  if (t.dataset.f) { A[t.dataset.f] = t.value; if (t.type === "radio") t.closest(".tg").querySelectorAll("label").forEach(lb => lb.classList.toggle("on", lb.contains(t))); markDirty(); }
  else if (t.dataset.st) { const [f, i, k] = t.dataset.st.split("|"); A[f] = Array.isArray(A[f]) && A[f].length ? A[f] : [{ t: "", m: "" }]; A[f][+i] = { ...A[f][+i], [k]: t.value }; markDirty(); }
});
$("pEd").addEventListener("change", async e => {
  const t = e.target; if (!pDraft) return; const A = pDraft.a;
  if (t.dataset.chk) { const f = t.dataset.chk, a = new Set(Array.isArray(A[f]) ? A[f] : []); t.checked ? a.add(t.value) : a.delete(t.value); A[f] = [...a]; t.closest("label").classList.toggle("on", t.checked); markDirty(); }
  else if (t.dataset.cadd) { const f = t.dataset.cadd; A[f] = (Array.isArray(A[f]) ? A[f] : []).concat(t.value).slice(0, 12); renderPlanEditor(); markDirty(); }
  else if (t.dataset.img) {
    const f = t.files[0]; if (!f) return; const s = $("pSave"); if (s) s.textContent = "壓縮圖片中…";
    try { const d = await shrink(f, 1200, 250000); if (!d) throw 0; A[t.dataset.img] = d; renderPlanEditor(); savePlan(false); }
    catch (er) { const s2 = $("pSave"); if (s2) { s2.textContent = "圖片處理失敗，請換一張 PNG 或 JPG。"; s2.style.color = "var(--warn)"; } }
  }
});
$("pEd").addEventListener("click", e => {
  const t = e.target.closest("button"); if (!t || !pDraft) return; const A = pDraft.a;
  if (t.dataset.cx) { const [f, i] = t.dataset.cx.split("|"); A[f].splice(+i, 1); renderPlanEditor(); markDirty(); }
  if (t.dataset.sadd) { const f = t.dataset.sadd; A[f] = (Array.isArray(A[f]) && A[f].length ? A[f] : [{ t: "", m: "" }]).concat({ t: "", m: "" }); renderPlanEditor(); }
  if (t.dataset.sx) { const [f, i] = t.dataset.sx.split("|"); if (Array.isArray(A[f])) A[f].splice(+i, 1); renderPlanEditor(); markDirty(); }
  if (t.dataset.imgx) { A[t.dataset.imgx] = ""; renderPlanEditor(); markDirty(); }
});
window.addEventListener("beforeunload", flushPlan);

/* 列印整學期 */
function answerText(q, v) {
  if (!hasVal(v)) return "";
  if (q.type === "checks") return v.join("、");
  if (q.type === "colors") return v.join("  ");
  if (q.type === "steps") return v.filter(r => r.t || r.m).map((r, i) => `${i + 1}. ${r.t}（${r.m || "?"} 分）`).join("\n");
  if (q.type === "image") return "（附圖）";
  if (q.type === "work") { const w = works.find(x => x.id === v); return w ? w.t : ""; }
  return String(v);
}
function printPlans(s, name) {
  const area = $("printArea"); area.innerHTML = "";
  const h1 = document.createElement("h1"); h1.textContent = `${name}（${s}）${city().name} 課程學習歷程`; area.append(h1);
  lessons.forEach(l => {
    const p = planOf(s, l.id); if (!p) return;
    const h = document.createElement("h2"); h.textContent = `第 ${lessonNo(l)} 堂　${l.title}${l.date ? "（" + l.date + "）" : ""}`; area.append(h);
    l.fields.forEach(q => {
      const v = p.a[q.id]; if (!hasVal(v)) return;
      const b = document.createElement("h4"); b.textContent = q.label; b.style.margin = "10px 0 2px"; area.append(b);
      if (q.type === "image" && String(v).startsWith("data:image/")) { const im = document.createElement("img"); im.src = v; im.style.maxWidth = "60%"; area.append(im); }
      else { const d = document.createElement("div"); d.style.whiteSpace = "pre-wrap"; d.textContent = answerText(q, v); area.append(d); }
    });
    if (p.tc) { const d = document.createElement("p"); d.textContent = "老師回饋：" + p.tc; d.style.fontStyle = "italic"; area.append(d); }
  });
  setTimeout(() => window.print(), 300);
}
$("pPrint").onclick = () => { flushPlan(); if (me) printPlans(sid, me.name); };

/* 老師端 */
function setPTab(t) { pTab = t; for (const [b, v, k] of [["ptProg", "pvProg", "prog"], ["ptLes", "pvLes", "les"], ["ptGrade", "pvGrade", "grade"], ["ptAdm", "pvAdm", "adm"]]) { $(b).setAttribute("aria-pressed", t === k); $(v).hidden = t !== k; } renderPlanTeacher(); }
$("ptProg").onclick = () => setPTab("prog"); $("ptGrade").onclick = () => setPTab("grade"); $("ptLes").onclick = () => setPTab("les"); $("ptAdm").onclick = () => setPTab("adm");
function renderPlanTeacher() {
  $("ptLes").hidden = false;
  if (pTab === "prog") renderMatrix(); else if (pTab === "les") renderLessonsAdmin(); else if (pTab === "grade") renderGrades(); else renderAdmins();
}
let mxLesson = null;
function mxRows() { const q = $("pq").value.trim().toLowerCase(); return students.filter(s => !q || [s.sid, s.name, s.cls].join(" ").toLowerCase().includes(q)).sort((a, b) => (a.cls + a.sid).localeCompare(b.cls + b.sid)); }
function renderMatrix() {
  if (!mxLesson || !lessons.some(l => l.id === mxLesson)) mxLesson = (lessons.filter(l => l.open).pop() || lessons[lessons.length - 1] || {}).id;
  $("mxh").innerHTML = "<th>學生</th>" + lessons.map(l => `<th><button class="lnk" data-mxl="${esc(l.id)}" style="font-size:13px;${l.id === mxLesson ? "font-weight:700;text-decoration:underline" : ""}">第 ${lessonNo(l)} 堂<br><span style="font-weight:400;color:var(--mut)">${esc(l.title.slice(0, 10))}</span></button></th>`).join("");
  const rows = mxRows();
  $("mxb").innerHTML = rows.map(s => `<tr><td>${esc(s.name)}<br><small class="note">${esc(s.sid)}${s.cls ? " · " + esc(s.cls) : ""}</small></td>${lessons.map(l => { const [c, t] = planStatus(planOf(s.sid, l.id)); const on = pvSel && pvSel.sid === s.sid && pvSel.lid === l.id; return `<td><button data-mx="${esc(s.sid)}|${esc(l.id)}" ${on ? 'style="outline:2px solid var(--sel);border-radius:99px"' : ""}><span class="chip ${c}">${t}</span></button></td>`; }).join("")}</tr>`).join("") || `<tr><td colspan="${lessons.length + 1}" class="note">還沒有學生註冊。</td></tr>`;
  renderPView();
}
$("pq").oninput = renderMatrix;
$("mxh").onclick = e => { const b = e.target.closest("[data-mxl]"); if (b) { mxLesson = b.dataset.mxl; renderMatrix(); } };
$("mxb").onclick = e => { const b = e.target.closest("[data-mx]"); if (!b) return; const [s, l] = b.dataset.mx.split("|"); pvSel = { sid: s, lid: l }; mxLesson = l; renderMatrix(); if (innerWidth < 900) $("pView").scrollIntoView({ block: "start" }); };
function renderPView() {
  const box = $("pView"); if (!pvSel) return;
  const l = lessons.find(x => x.id === pvSel.lid), s = students.find(x => x.sid === pvSel.sid); if (!l || !s) { box.innerHTML = `<p class="note">找不到這筆資料。</p>`; return; }
  const p = planOf(s.sid, l.id), [c, t] = planStatus(p), A = p ? p.a : {};
  const ta = box.querySelector("#tcIn"); const keep = ta && ta.dataset.k === s.sid + l.id ? ta.value : null;
  box.innerHTML = `<div><span class="kind">第 ${lessonNo(l)} 堂 · ${esc(l.title)}</span><h2 style="margin:8px 0 2px">${esc(s.name)}（${esc(s.sid)}）</h2><span class="chip ${c}">${t}${p && p.submittedAt ? " " + dt(p.submittedAt) : ""}</span></div>
    ${carryBox(l, s.sid)}
    ${p ? l.fields.map(q => `<div><b>${esc(q.label)}</b>${hasVal(A[q.id]) ? (q.type === "image" ? fieldInput(q, A[q.id], true) : q.type === "colors" || q.type === "work" ? fieldInput(q, A[q.id], true) : `<p class="ro">${esc(answerText(q, A[q.id]))}</p>`) : `<p class="note" style="margin:2px 0">未填寫</p>`}</div>`).join("") : `<p class="note">這位同學還沒開始寫這堂的規劃。</p>`}
    <label>給這位同學的回饋<textarea id="tcIn" data-k="${esc(s.sid + l.id)}" maxlength="1000"></textarea></label>
    <div class="row"><button class="btn p" id="tcSend">送出回饋</button><button class="btn" id="pvPrev">上一位</button><button class="btn" id="pvNext">下一位</button><button class="btn" id="pvPrint">列印此生歷程</button></div><span class="note" id="tcMsg"></span>`;
  $("tcIn").value = keep ?? (p && p.tc || "");
  $("tcSend").onclick = () => { const v = $("tcIn").value.trim().slice(0, 1000);
    setDoc(doc(fs, "plans", s.sid + "__" + l.id), { sid: s.sid, lid: l.id, tc: v, tcAt: Date.now() }, { merge: true }).then(() => $("tcMsg").textContent = "已送出回饋").catch(() => $("tcMsg").textContent = "送出失敗，請檢查權限或網路。"); };
  const rows = mxRows(), i = rows.findIndex(x => x.sid === s.sid);
  $("pvPrev").disabled = i <= 0; $("pvNext").disabled = i < 0 || i >= rows.length - 1;
  $("pvPrev").onclick = () => { pvSel = { sid: rows[i - 1].sid, lid: l.id }; renderMatrix(); };
  $("pvNext").onclick = () => { pvSel = { sid: rows[i + 1].sid, lid: l.id }; renderMatrix(); };
  $("pvPrint").onclick = () => printPlans(s.sid, s.name);
}
$("pCsv").onclick = async () => {
  const l = lessons.find(x => x.id === mxLesson); if (!l) return;
  const q = v => '"' + String(v ?? "").replace(/"/g, '""') + '"';
  const head = ["學號", "姓名", "班級", "狀態", ...l.fields.map(f => f.label), "老師回饋"];
  const lines = [head.map(q).join(",")].concat(mxRows().map(s => { const p = planOf(s.sid, l.id); return [s.sid, s.name, s.cls, planStatus(p)[1], ...l.fields.map(f => p ? answerText(f, p.a[f.id]) : ""), p?.tc || ""].map(q).join(","); }));
  try { await navigator.clipboard.writeText(lines.join("\n")); $("pCsv").textContent = "已複製"; } catch (e) { $("pCsv").textContent = "複製失敗"; }
  setTimeout(() => $("pCsv").textContent = "複製成 CSV", 2000);
};

/* ---------- 學期成績 ---------- */
// 每個學期一份設定：grades/{學期}。自動項目從網站既有資料計算，手動項目由老師輸入 0–100 分。
const GK = {
  att: { t: "課堂出席", how: "有上課紀錄的天數 ÷ 應出席次數", tgt: true },
  plan: { t: "規劃表繳交", how: "已提交的課次 ÷ 已開放的課次" },
  match: { t: "配對遊戲", how: "每個配對活動的最佳正確率平均，沒玩算 0" },
  work: { t: "展覽館作品", how: "本學期上傳的作品數 ÷ 目標件數", tgt: true },
  peer: { t: "同儕點評", how: "點評過的同學人數 ÷ 目標人數", tgt: true },
  m: { t: "老師評分", how: "老師輸入分數，「目標」填滿分（預設 100）", tgt: true }
};
const G_DEF = [["att", 20, 0], ["plan", 30, 0], ["match", 10, 0], ["work", 20, 1], ["peer", 10, 5], ["m", 10, 0, "期末作品"]].map(([k, w, tgt, n], i) => ({ id: "i" + i, k, n: n || GK[k].t, w, tgt }));
let grades = {}, gDraft = null, gDraftT = null, gNote = "", gNoteAt = 0;
const num01 = (v, lo, hi) => { const n = parseFloat(v); return Number.isFinite(n) ? Math.max(lo, Math.min(hi, Math.round(n * 100) / 100)) : null; };
const cleanGItems = l => (Array.isArray(l) ? l : []).slice(0, 20).map((x, i) => ({ id: /^[\w-]{1,20}$/.test(x && x.id || "") ? x.id : "i" + i, k: GK[x && x.k] ? x.k : "m", n: str(x && x.n, 20) || GK[GK[x && x.k] ? x.k : "m"].t, w: num01(x && x.w, 0, 100) ?? 0, tgt: Math.max(0, Math.min(200, Math.round(+(x && x.tgt)) || 0)) }));
function normGrade(x) {
  x = x || {}; const sc = {}, adj = {};
  if (x.sc && typeof x.sc === "object") for (const [s, m] of Object.entries(x.sc)) if (m && typeof m === "object") { sc[s] = {}; for (const [k, v] of Object.entries(m)) { const n = num01(v, 0, 1000); if (n !== null) sc[s][k] = n; } }
  if (x.adj && typeof x.adj === "object") for (const [s, v] of Object.entries(x.adj)) { const n = num01(v, -100, 100); if (n !== null && n !== 0) adj[s] = n; }
  return { items: Array.isArray(x.items) ? cleanGItems(x.items) : G_DEF.map(i => ({ ...i })), start: /^\d{4}-\d{2}-\d{2}$/.test(x.start || "") ? x.start : "", sc, adj, saved: Array.isArray(x.items) };
}
const gCfg = () => grades[vTerm()] || normGrade(null);
const dayKey = ms => { const d = new Date(ms); return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`; };
// 計算一位學生每個項目的分數：{ 項目 id: { v: 0–100 或 null, raw: 說明 } }
function gradeCtx() {
  const G = gCfg(), t0 = G.start ? new Date(G.start + "T00:00:00").getTime() : 0, sids = new Set(students.map(s => s.sid));
  const openL = lessons.filter(l => l.open || plans.some(p => p.lid === l.id && p.status === "submitted"));
  const mAll = matches.filter(m => sids.has(m.sid)).map(m => ({ ...m, h2: t0 ? m.h.filter(y => y.at >= t0) : m.h })).filter(m => !t0 || m.h2.length);
  const mActs = [...new Set(mAll.map(m => m.act))];
  const termWorks = new Map(works.filter(w => w.term === vTerm()).map(w => [w.id, w]));
  return { G, t0, openL, mAll, mActs, termWorks };
}
function gradeOf(s, C) {
  const { G, t0, openL, mAll, mActs, termWorks } = C, out = {}, pct = (a, b) => b > 0 ? Math.min(100, Math.round(a / b * 1000) / 10) : null;
  for (const it of G.items) {
    let v = null, raw = "", pt = null;
    if (it.k === "att") {
      const days = new Set(s.log.filter(e => e && (e.ev === "enter" || e.ev === "done") && +e.at >= t0 && +e.at > 0).map(e => dayKey(+e.at)));
      const need = it.tgt || lessons.length; v = pct(days.size, need); raw = `${days.size} / ${need} 天`;
    } else if (it.k === "plan") {
      const n = openL.filter(l => { const p = planOf(s.sid, l.id); return p && p.status === "submitted"; }).length; v = pct(n, openL.length); raw = `${n} / ${openL.length} 堂`;
    } else if (it.k === "match") {
      if (mActs.length) { const best = mActs.map(a => { const m = mAll.find(x => x.sid === s.sid && x.act === a); if (!m) return 0; const hs = m.h2.length ? m.h2 : [{ miss: m.miss }]; return Math.max(...hs.map(y => mgScore({ n: m.n, miss: y.miss }))); }); const played = best.filter((b, i) => mAll.some(x => x.sid === s.sid && x.act === mActs[i])).length; v = Math.round(best.reduce((a, b) => a + b, 0) / best.length * 10) / 10; raw = `玩過 ${played} / ${mActs.length} 個`; }
      else raw = "還沒有配對活動";
    } else if (it.k === "work") {
      const g = gOfSid[s.sid], n = g ? [...termWorks.values()].filter(w => w.g === g).length : 0, need = it.tgt || 1; v = pct(n, need); raw = `${n} / ${need} 件`;
    } else if (it.k === "peer") {
      const g = gOfSid[s.sid], bs = new Set(comments.filter(c => cAuth[c.id] && cAuth[c.id].sid === s.sid && c.booth !== g && (termWorks.has(c.work) || (t0 && c.at >= t0))).map(c => c.booth)), need = it.tgt || 5; v = pct(bs.size, need); raw = `${bs.size} / ${need} 人`;
    } else {
      const m = G.sc[s.sid] && G.sc[s.sid][it.id], max = it.tgt || 100; v = m == null ? null : Math.min(100, Math.round(m / max * 1000) / 10); raw = m == null ? "未輸入" : max === 100 ? "" : `${m} / ${max}`; pt = m;
    }
    out[it.id] = { v, raw, pt };
  }
  const ws = G.items.filter(it => it.w > 0), tw = ws.reduce((a, it) => a + it.w, 0);
  const base = tw ? ws.reduce((a, it) => a + (out[it.id].v ?? 0) * it.w, 0) / tw : 0, adj = G.adj[s.sid] || 0;
  out.total = Math.max(0, Math.min(100, Math.round((base + adj) * 10) / 10)); out.adj = adj;
  out.missing = ws.filter(it => it.k === "m" && out[it.id].v == null).length;
  return out;
}
function gRows() { const q = $("gq").value.trim().toLowerCase(); return students.filter(s => !q || [s.sid, s.name, s.cls].join(" ").toLowerCase().includes(q)).sort((a, b) => (a.cls + a.seat.padStart(3, "0") + a.sid).localeCompare(b.cls + b.seat.padStart(3, "0") + b.sid)); }
const gFmt = v => v == null ? "—" : (Math.round(v * 10) / 10).toString();
function renderGrades() {
  const can = canManage(), ae = document.activeElement;
  if (ae && ae.dataset && (ae.dataset.gs || ae.dataset.ga) && $("gTbl").contains(ae)) return; // 正在輸入分數時不重畫
  if (gDraft && gDraftT !== vTerm()) gDraft = null;
  const G = gCfg(), items = gDraft || G.items, tw = items.reduce((a, it) => a + (+it.w || 0), 0);
  $("gTerm").textContent = vTerm();
  if (!(ae && $("gItems").contains(ae))) {
    $("gItems").innerHTML = items.map((it, i) => `<tr><td><input data-gi="${i}" data-f="n" value="${esc(it.n)}" maxlength="20" aria-label="項目名稱" ${can ? "" : "disabled"}></td>
      <td><select data-gi="${i}" data-f="k" aria-label="計分方式" ${can ? "" : "disabled"}>${Object.entries(GK).map(([k, x]) => `<option value="${k}"${k === it.k ? " selected" : ""}>${x.t}</option>`).join("")}</select><div class="note" style="margin:2px 0 0;font-size:12px">${esc(GK[it.k].how)}</div></td>
      <td><input data-gi="${i}" data-f="w" type="number" min="0" max="100" step="1" value="${esc(it.w)}" style="width:5em" aria-label="比重" ${can ? "" : "disabled"}> %</td>
      <td>${GK[it.k].tgt ? `<input data-gi="${i}" data-f="tgt" type="number" min="0" max="200" step="1" value="${it.tgt || ""}" placeholder="${it.k === "att" ? lessons.length : it.k === "work" ? 1 : it.k === "m" ? 100 : 5}" style="width:5em" aria-label="目標" ${can ? "" : "disabled"}>` : `<span class="note">—</span>`}</td>
      <td>${can ? `<button class="lnk" data-gdel="${i}">刪除</button>` : ""}</td></tr>`).join("");
    $("gStart").value = G.start; $("gStart").disabled = !can;
  }
  $("gSum").textContent = `比重合計 ${Math.round(tw * 10) / 10}%` + (Math.abs(tw - 100) > 0.01 ? "（不是 100% 也可以，總分會依比例換算成 100 分）" : "");
  $("gSum").style.color = Math.abs(tw - 100) > 0.01 ? "var(--warn, #b45309)" : "";
  $("gSave").hidden = !gDraft; $("gCancel").hidden = !gDraft; $("gAdd").hidden = !can; $("gDef").hidden = !can;
  $("gMsg").textContent = gDraft ? "設定已修改，按「儲存設定」後套用到全班。" : Date.now() - gNoteAt < 4000 ? gNote : G.saved ? "" : "目前是預設比重，還沒儲存。按「儲存設定」或輸入分數後會存下來。";
  const C = gradeCtx(), rows = gRows(), its = G.items;
  $("gHead").innerHTML = `<th>學號</th><th>姓名</th><th>班級</th>${its.map(it => `<th>${esc(it.n)}<br><small class="note" style="font-weight:400">${it.w}%${it.k === "m" && it.tgt && it.tgt !== 100 ? ` · 滿分 ${it.tgt}` : ""}</small></th>`).join("")}<th>加減分</th><th>學期總分</th>`;
  const res = rows.map(s => [s, gradeOf(s, C)]);
  $("gBody").innerHTML = res.map(([s, r]) => `<tr><td>${esc(s.sid)}</td><td>${esc(s.name)}</td><td>${esc(s.cls)}${s.seat ? `<small class="note"> · ${esc(s.seat)}</small>` : ""}</td>${its.map(it => it.k === "m"
    ? `<td><input data-gs="${esc(s.sid)}|${esc(it.id)}" type="number" min="0" max="${it.tgt || 100}" step="any" value="${r[it.id].pt ?? ""}" placeholder="—" style="width:4.6em" aria-label="${esc(s.name)} 的${esc(it.n)}" ${can ? "" : "disabled"}></td>`
    : `<td><b>${gFmt(r[it.id].v)}</b><br><small class="note">${esc(r[it.id].raw)}</small></td>`).join("")}
    <td><input data-ga="${esc(s.sid)}" type="number" min="-100" max="100" step="0.5" value="${r.adj || ""}" placeholder="0" style="width:4.2em" aria-label="${esc(s.name)} 的加減分" ${can ? "" : "disabled"}></td>
    <td><b style="font-size:17px">${gFmt(r.total)}</b>${r.missing ? `<br><small class="note">${r.missing} 項未輸入</small>` : ""}</td></tr>`).join("") || `<tr><td colspan="${its.length + 5}" class="note">這個學期還沒有學生註冊。</td></tr>`;
  const tot = res.map(([, r]) => r.total);
  $("gStat").textContent = tot.length ? `共 ${tot.length} 人 · 平均 ${gFmt(tot.reduce((a, b) => a + b, 0) / tot.length)} 分 · 最高 ${gFmt(Math.max(...tot))} · 最低 ${gFmt(Math.min(...tot))} · 不及格（未滿 60）${tot.filter(t => t < 60).length} 人` : "";
}
function gSaveDoc(data, msg) {
  return setDoc(doc(fs, "grades", vTerm()), { ...data, at: Date.now() }, { merge: true }).then(() => { if (msg) { gNote = msg; gNoteAt = Date.now(); $("gMsg").textContent = msg; } }).catch(() => { gNote = "儲存失敗：請確認你是老師帳號，並已發布最新的 firestore.rules。"; gNoteAt = Date.now() + 6e4; $("gMsg").textContent = gNote; });
}
const gEnsure = () => gCfg().saved ? {} : { items: gCfg().items, start: gCfg().start };
$("gItems").oninput = e => { const t = e.target, i = +t.dataset.gi, f = t.dataset.f; if (!f) return; gDraft = gDraft || gCfg().items.map(x => ({ ...x })); gDraftT = vTerm(); const it = gDraft[i]; if (!it) return;
  if (f === "n") it.n = str(t.value, 20); else if (f === "w") it.w = num01(t.value, 0, 100) ?? 0; else if (f === "tgt") it.tgt = Math.max(0, Math.min(200, Math.round(+t.value) || 0)); else if (f === "k") { const was = GK[it.k].t === it.n; it.k = t.value; if (was || !it.n) it.n = GK[it.k].t; t.blur(); renderGrades(); return; }
  renderGrades(); };
$("gItems").onclick = e => { const b = e.target.closest("[data-gdel]"); if (!b) return; gDraft = gDraft || gCfg().items.map(x => ({ ...x })); gDraftT = vTerm(); gDraft.splice(+b.dataset.gdel, 1); b.blur(); renderGrades(); };
$("gAdd").onclick = () => { gDraft = gDraft || gCfg().items.map(x => ({ ...x })); gDraftT = vTerm(); if (gDraft.length >= 20) return; gDraft.push({ id: "i" + Date.now().toString(36), k: "m", n: "老師評分", w: 10, tgt: 0 }); renderGrades(); };
$("gDef").onclick = () => { gDraftT = vTerm(); gDraft = G_DEF.map(i => ({ ...i, id: i.id + Date.now().toString(36) })); renderGrades(); };
$("gCancel").onclick = () => { gDraft = null; document.activeElement && document.activeElement.blur(); renderGrades(); };
$("gSave").onclick = () => { const items = cleanGItems(gDraft); gDraft = null; grades[vTerm()] = { ...gCfg(), items, saved: true }; renderGrades(); gSaveDoc({ items, start: gCfg().start }, "設定已儲存。"); };
$("gStart").onchange = () => { const v = $("gStart").value; grades[vTerm()] = { ...gCfg(), start: v }; renderGrades(); gSaveDoc({ ...gEnsure(), start: v }, "已更新學期開始日。"); };
$("gq").oninput = renderGrades;
// 分數輸入：離開欄位或按 Enter 時存檔
$("gTbl").addEventListener("change", e => {
  const t = e.target;
  if (t.dataset.gs) { const [s, id] = t.dataset.gs.split("|"), v = t.value === "" ? null : num01(t.value, 0, 1000); const G = gCfg(); G.sc[s] = { ...(G.sc[s] || {}) }; if (v == null) delete G.sc[s][id]; else G.sc[s][id] = v; t.value = v ?? ""; gSaveDoc({ ...gEnsure(), sc: { [s]: { [id]: v } } }, "已儲存。"); }
  else if (t.dataset.ga) { const s = t.dataset.ga, v = num01(t.value, -100, 100) || 0; const G = gCfg(); if (v) G.adj[s] = v; else delete G.adj[s]; t.value = v || ""; gSaveDoc({ ...gEnsure(), adj: { [s]: v || null } }, "已儲存。"); }
});
$("gTbl").addEventListener("keydown", e => { if (e.key === "Enter" && e.target.matches("input")) { e.preventDefault(); const ins = [...$("gTbl").querySelectorAll(`input[data-${e.target.dataset.gs ? "gs" : "ga"}]`)].filter(x => e.target.dataset.gs ? x.dataset.gs.split("|")[1] === e.target.dataset.gs.split("|")[1] : true), i = ins.indexOf(e.target); e.target.blur(); const n = ins[i + (e.shiftKey ? -1 : 1)]; if (n) { n.focus(); n.select(); } } });
$("gTbl").addEventListener("focusout", () => setTimeout(() => { const a = document.activeElement; if (!(a && $("gTbl").contains(a) && a.matches("input"))) renderGrades(); }, 0));
function gradeCsv() {
  const q = v => '"' + String(v ?? "").replace(/"/g, '""') + '"', G = gCfg(), C = gradeCtx();
  const head = ["學號", "姓名", "班級", "座號", ...G.items.map(it => `${it.n}（${it.w}%${it.k === "m" && it.tgt && it.tgt !== 100 ? `，滿分 ${it.tgt}` : ""}）`), "加減分", "學期總分"];
  return [head.map(q).join(",")].concat(gRows().map(s => { const r = gradeOf(s, C); return [s.sid, s.name, s.cls, s.seat, ...G.items.map(it => (it.k === "m" ? r[it.id].pt : r[it.id].v) ?? ""), r.adj || "", r.total].map(q).join(","); })).join("\r\n");
}

// 從試算表貼上分數：第一列是標題，要有「學號」欄；其他數字欄變成「老師評分」項目
let gImp = null;
const SKIP_COL = /^(學號|姓名|唸法|班級|座號|排名|名次|備註|email|e-mail)$/i;
function parseImport(text) {
  const rows = splitRows(text); if (rows.length < 2) return { err: "至少要有標題列和一位學生。" };
  const hi = rows.findIndex(r => r.some(c => /^學號$/.test(c.replace(/\s/g, "")))); if (hi < 0) return { err: "找不到「學號」欄。請連同標題列一起複製，標題要有「學號」。" };
  const head = rows[hi].map(c => c.replace(/\s+/g, "")), si = head.findIndex(c => c === "學號"), ni = head.findIndex(c => c === "姓名");
  const body = rows.slice(hi + 1).filter(r => /^[0-9A-Za-z_-]{3,20}$/.test((r[si] || "").trim()));
  const cols = head.map((h, i) => ({ i, h })).filter(c => c.i !== si && c.h && !SKIP_COL.test(c.h)).map(c => {
    const vals = body.map(r => (r[c.i] || "").trim()).filter(Boolean), nums = vals.map(Number).filter(Number.isFinite);
    if (nums.length < vals.length * 0.8) return null;
    const mx = nums.length ? Math.max(...nums) : 0, name = str(c.h.replace(/[（(].*$/, "") || c.h, 20), pm = c.h.match(/(\d+(?:\.\d+)?)\s*%/), cap = pm ? +pm[1] : mx <= 10 ? 10 : mx <= 20 ? 20 : mx <= 30 ? 30 : mx <= 40 ? 40 : mx <= 50 ? 50 : 100;
    const ex = gCfg().items.find(it => it.k === "m" && it.n === name);
    return { i: c.i, h: c.h, n: name, max: ex ? ex.tgt || 100 : cap, w: ex ? ex.w : cap < 100 ? cap : 0, on: !/總分|總計|合計|總平均|加權|平均/.test(c.h), seen: mx, empty: !nums.length, ex: ex ? ex.id : null };
  }).filter(Boolean);
  if (!cols.length) return { err: "找不到分數欄。分數欄要是數字。" };
  const known = new Map(students.map(s => [s.sid.toUpperCase(), s.sid]));
  const recs = body.map(r => ({ raw: r[si].trim(), sid: known.get(r[si].trim().toUpperCase()) || null, name: ni >= 0 ? r[ni] || "" : "", cells: r }));
  return { cols, recs };
}
function renderImport() {
  const box = $("gImpOut"); if (!gImp) { box.innerHTML = ""; return; }
  if (gImp.err) { box.innerHTML = `<p class="err" style="margin:8px 0">${esc(gImp.err)}</p>`; return; }
  const ok = gImp.recs.filter(r => r.sid), miss = gImp.recs.filter(r => !r.sid), onSite = new Set(gImp.recs.map(r => r.sid)), notIn = students.filter(s => !onSite.has(s.sid));
  box.innerHTML = `<h3 style="margin:12px 0 6px;font-size:16px">讀到 ${gImp.cols.length} 個分數欄、${gImp.recs.length} 位學生</h3>
    <div class="scroll"><table class="stack gitems" style="min-width:520px"><thead><tr><th>匯入</th><th>試算表欄位</th><th>項目名稱</th><th>滿分</th><th>比重</th></tr></thead><tbody>${gImp.cols.map((c, k) => `<tr><td><input type="checkbox" data-ic="${k}" data-f="on"${c.on ? " checked" : ""} aria-label="匯入 ${esc(c.h)}"></td><td>${esc(c.h)}<br><small class="note">${c.empty ? "目前是空的，先建立項目" : "最高 " + c.seen}${c.ex ? " · 會更新現有項目" : " · 會新增項目"}</small></td><td><input data-ic="${k}" data-f="n" value="${esc(c.n)}" maxlength="20"></td><td><input data-ic="${k}" data-f="max" type="number" min="1" max="200" value="${c.max}" style="width:5em"></td><td style="white-space:nowrap"><input data-ic="${k}" data-f="w" type="number" min="0" max="100" value="${c.w}" style="width:5em"> %</td></tr>`).join("")}</tbody></table></div>
    <p class="note" style="margin:6px 0">✅ 對上網站學生 <b>${ok.length}</b> 位${miss.length ? `　⚠️ 網站上找不到 <b>${miss.length}</b> 位（還沒註冊或學號不同）：${miss.slice(0, 30).map(r => esc(r.raw + (r.name ? " " + r.name : ""))).join("、")}${miss.length > 30 ? "…" : ""}` : ""}${notIn.length ? `<br>網站上有 ${notIn.length} 位學生不在試算表裡，他們的分數不會變動。` : ""}</p>
    <label class="row" style="gap:6px;margin:6px 0;font-weight:400"><input type="checkbox" id="gImpOnly"${gImp.only !== false ? " checked" : ""} style="width:auto">只用試算表的分數算總分（其他項目比重改成 0，之後可以再調回來）</label>
    <div class="row"><button class="btn p" id="gImpGo"${ok.length ? "" : " disabled"}>匯入 ${ok.length} 位學生的分數</button><span class="note" id="gImpMsg" style="margin:0"></span></div>`;
  $("gImpGo").onclick = doImport;
}
async function doImport() {
  const cols = gImp.cols.filter(c => c.on && c.n); if (!cols.length) { $("gImpMsg").textContent = "請至少勾選一欄。"; return; }
  const items = (gDraft || gCfg().items).map(x => ({ ...x })), only = $("gImpOnly").checked;
  if (only) items.forEach(x => { if (!cols.some(c => c.n === x.n && x.k === "m")) x.w = 0; });
  for (const c of cols) { let it = items.find(x => x.k === "m" && x.n === c.n); if (!it) { if (items.length >= 20) continue; it = { id: "i" + Date.now().toString(36) + Math.random().toString(36).slice(2, 5), k: "m", n: c.n, w: 0, tgt: 0 }; items.push(it); } it.w = num01(c.w, 0, 100) ?? 0; it.tgt = Math.max(1, Math.min(200, Math.round(+c.max) || 100)); c.id = it.id; }
  const sc = {}; let n = 0;
  for (const r of gImp.recs.filter(r => r.sid)) { const m = {}; for (const c of cols) { if (!c.id) continue; const t = (r.cells[c.i] || "").trim(), v = t === "" ? null : num01(t, 0, 1000); if (v !== null) m[c.id] = v; } if (Object.keys(m).length) { sc[r.sid] = m; n++; } }
  const clean = cleanGItems(items); gDraft = null; $("gImpGo").disabled = true; $("gImpMsg").textContent = "匯入中…";
  try {
    await setDoc(doc(fs, "grades", vTerm()), { items: clean, start: gCfg().start, sc, at: Date.now() }, { merge: true });
    const G = gCfg(); grades[vTerm()] = { ...G, items: clean, saved: true, sc: { ...G.sc } }; for (const [k, m] of Object.entries(sc)) grades[vTerm()].sc[k] = { ...(G.sc[k] || {}), ...m };
    gImp = null; $("gImpIn").value = ""; $("gImpBox").hidden = true; gNote = `已匯入 ${n} 位學生的分數。`; gNoteAt = Date.now(); renderImport(); renderGrades();
  } catch (e) { $("gImpGo").disabled = false; $("gImpMsg").textContent = "匯入失敗：請確認你是老師帳號，並已發布最新的 firestore.rules。"; }
}
$("gImp").onclick = () => { $("gImpBox").hidden = !$("gImpBox").hidden; if (!$("gImpBox").hidden) $("gImpIn").focus(); };
$("gImpRead").onclick = () => { gImp = parseImport($("gImpIn").value); renderImport(); };
$("gImpIn").addEventListener("paste", () => setTimeout(() => { gImp = parseImport($("gImpIn").value); renderImport(); }, 0));
$("gImpOut").addEventListener("input", e => { const t = e.target, k = t.dataset.ic, f = t.dataset.f; if (gImp && t.id === "gImpOnly") { gImp.only = t.checked; return; } if (k == null || !gImp || !gImp.cols) return; const c = gImp.cols[+k]; if (f === "on") c.on = t.checked; else if (f === "n") c.n = str(t.value.trim(), 20); else c[f] = +t.value; });
$("gCsv").onclick = async () => { try { await navigator.clipboard.writeText(gradeCsv()); $("gCsv").textContent = "已複製"; } catch (e) { $("gCsv").textContent = "複製失敗"; } setTimeout(() => $("gCsv").textContent = "複製成 CSV", 2000); };
$("gXls").onclick = () => { const b = new Blob(["\ufeff" + gradeCsv()], { type: "text/csv;charset=utf-8" }), a = document.createElement("a"); a.href = URL.createObjectURL(b); a.download = `學期成績_${vTerm()}.csv`; document.body.append(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(a.href), 5000); };

/* 課次與題目 */
let qLesson = null;
function saveLesson(l) { return setDoc(doc(fs, "lessons", l.id), { term: tOf(l), o: l.o, title: l.title, date: l.date, brief: l.brief, open: l.open, fields: l.fields }); }
function renderLessonsAdmin() {
  const can = canManage();
  $("lAdd").hidden = !can; $("qAdd").hidden = !can; $("qCopy").hidden = !can; $("qTpl").hidden = !can; $("lBulk").hidden = !can; $("lCopyT").hidden = !can; $("qBulk").hidden = !can;
  if (!qLesson || !lessons.some(l => l.id === qLesson)) qLesson = (lessons[lessons.length - 1] || {}).id || null;
  $("lList").innerHTML = lessons.map((l, i) => `<li class="${l.id === qLesson ? "cur" : ""}"><span class="n">${i + 1}</span><div><div>${esc(l.title)}</div><div class="meta">${esc(l.date || "未設日期")} · ${l.open ? "開放規劃" : "尚未開放"} · ${l.fields.length} 題</div></div><div class="row">${can ? `<button class="btn" data-lu="${i}" aria-label="上移">▲</button><button class="btn" data-ld="${i}" aria-label="下移">▼</button>` : ""}<button class="btn" data-lq="${esc(l.id)}">題目</button>${can ? `<button class="btn" data-le="${esc(l.id)}">編輯</button>` : ""}</div></li>`).join("") || `<li style="display:block;color:var(--mut)">還沒有課次，按「新增課次」開始。</li>`;
  const l = lessons.find(x => x.id === qLesson);
  $("qBox").hidden = !l;
  if (l) {
    $("qT").textContent = `第 ${lessonNo(l)} 堂「${l.title}」的題目（${l.fields.length} 題）`;
    const row = (q, i) => `<li${qEd && qEd.q === q.id ? ' class="drag"' : ""}>${can ? `<div class="mv"><button data-qu="${i}" aria-label="上移">▲</button><button data-qd="${i}" aria-label="下移">▼</button></div>` : "<span></span>"}<div><div>${esc(q.label)}${q.req ? ' <span class="req">*</span>' : ""}</div><div class="ty">${QT[q.type]}${q.carry ? " · 帶到下一堂" : ""}</div></div><div class="row">${can ? `<button class="btn" data-qe="${i}">編輯</button>` : ""}</div></li>`;
    $("qA").innerHTML = l.fields.map((q, i) => q.sec === "A" ? row(q, i) : "").join("") || `<li style="display:block;color:var(--mut)">沒有題目</li>`;
    $("qB").innerHTML = l.fields.map((q, i) => q.sec === "B" ? row(q, i) : "").join("") || `<li style="display:block;color:var(--mut)">沒有題目</li>`;
  }
  renderEdBox();
}
function renderEdBox() {
  const box = $("edBox");
  if (bk && !lEd && !qEd) return renderBulk();
  if (lEd) {
    const l = lEd.id ? lessons.find(x => x.id === lEd.id) : null, v = l || { title: "", date: "", brief: "", open: false };
    box.innerHTML = `<h2>${l ? "編輯課次" : "新增課次"}</h2><form class="ctl" id="lF"><label>課次名稱<input id="lT" maxlength="60" required value="${esc(v.title)}" placeholder="例如：吉祥物設計"></label><label>日期<input id="lD" maxlength="20" value="${esc(v.date)}" placeholder="例如：12/10"></label><label>作業說明<textarea id="lB" maxlength="2000">${esc(v.brief)}</textarea></label><label style="display:flex;gap:8px;align-items:center;color:var(--ink)"><input type="checkbox" id="lO" style="width:auto;min-height:0"${v.open ? " checked" : ""}>開放學生填寫規劃</label>
      <div class="row" style="justify-content:space-between">${l ? `<button class="btn" type="button" id="lDel">刪除課次</button>` : "<span></span>"}<div class="row"><button class="btn" type="button" id="lX">取消</button><button class="btn p" type="submit">儲存</button></div></div><div class="err" id="lErr"></div></form>
      ${l ? "" : `<p class="note">新課次會自動套用預設題目，之後可以再改。</p>`}`;
    $("lX").onclick = () => { lEd = null; renderEdBox(); };
    $("lF").onsubmit = e => { e.preventDefault();
      const base = l ? { ...l } : { id: "L" + Date.now().toString(36), term: vTerm(), o: (lessons.reduce((m, x) => Math.max(m, x.o), 0) || 0) + 1, fields: cleanQ(DEFAULT_Q.map(q => ({ ...q, id: fid() }))) };
      const nl = { ...base, title: $("lT").value.trim().slice(0, 60) || "未命名課次", date: $("lD").value.trim().slice(0, 20), brief: $("lB").value.trim().slice(0, 2000), open: $("lO").checked };
      saveLesson(nl).then(() => { lEd = null; qLesson = nl.id; renderLessonsAdmin(); }).catch(() => $("lErr").textContent = "儲存失敗，請確認你有老師權限。"); };
    if (l) $("lDel").onclick = e => { const b = e.currentTarget; if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定刪除？學生已寫的規劃會保留"; return; } deleteDoc(doc(fs, "lessons", l.id)).then(() => { lEd = null; renderLessonsAdmin(); }); };
    return;
  }
  if (qEd) {
    const l = lessons.find(x => x.id === qEd.lid); const q = l && (qEd.q ? l.fields.find(x => x.id === qEd.q) : null);
    const v = q || { label: "", hint: "", type: "long", sec: "A", req: false, carry: false, opts: [] };
    box.innerHTML = `<h2>${q ? "編輯題目" : "新增題目"}</h2><form class="ctl" id="qF"><div class="ed">
      <label class="full">題目<input id="qL" maxlength="80" required value="${esc(v.label)}"></label>
      <label class="full">提示文字（選填）<input id="qH" maxlength="160" value="${esc(v.hint)}"></label>
      <label>題型<select id="qTy">${Object.entries(QT).map(([k, t]) => `<option value="${k}"${k === v.type ? " selected" : ""}>${t}</option>`).join("")}</select></label>
      <label>放在<select id="qS"><option value="A"${v.sec === "A" ? " selected" : ""}>課前規劃</option><option value="B"${v.sec === "B" ? " selected" : ""}>課後反思</option></select></label>
      <label class="full" id="qOw"${v.type === "checks" || v.type === "radio" ? "" : " hidden"}><span id="qOt">${v.type === "radio" ? "單選選項（一行一個，學生只能選一個）" : "勾選項目（一行一個）"}</span><textarea id="qO">${esc(v.opts.join("\n"))}</textarea></label>
      <label style="display:flex;gap:8px;align-items:center;color:var(--ink)"><input type="checkbox" id="qR" style="width:auto;min-height:0"${v.req ? " checked" : ""}>提交前必填</label>
      <label style="display:flex;gap:8px;align-items:center;color:var(--ink)"><input type="checkbox" id="qC" style="width:auto;min-height:0"${v.carry ? " checked" : ""}>把答案帶到下一堂的最上方</label></div>
      <div class="row" style="margin-top:14px;justify-content:space-between">${q ? `<button class="btn" type="button" id="qDel">刪除這題</button>` : "<span></span>"}<div class="row"><button class="btn" type="button" id="qX">取消</button><button class="btn p" type="submit">儲存</button></div></div><div class="err" id="qErr"></div></form>`;
    $("qTy").onchange = e => { const t = e.target.value; $("qOw").hidden = t !== "checks" && t !== "radio"; $("qOt").textContent = t === "radio" ? "單選選項（一行一個，學生只能選一個）" : "勾選項目（一行一個）"; };
    $("qX").onclick = () => { qEd = null; renderLessonsAdmin(); };
    $("qF").onsubmit = e => { e.preventDefault();
      const nq = cleanQ([{ id: q ? q.id : fid(), label: $("qL").value.trim(), hint: $("qH").value.trim(), type: $("qTy").value, sec: $("qS").value, req: $("qR").checked, carry: $("qC").checked, opts: $("qO").value.split("\n").map(x => x.trim()).filter(Boolean) }])[0];
      if (nq.type === "radio" && nq.opts.length < 2) { $("qErr").textContent = "單選題至少要有兩個選項（一行一個）。"; return; }
      const fields = q ? l.fields.map(x => x.id === q.id ? nq : x) : l.fields.concat(nq);
      saveLesson({ ...l, fields }).then(() => { qEd = null; renderLessonsAdmin(); }).catch(() => $("qErr").textContent = "儲存失敗，請確認你有老師權限。"); };
    if (q) $("qDel").onclick = e => { const b = e.currentTarget; if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定刪除？"; return; } saveLesson({ ...l, fields: l.fields.filter(x => x.id !== q.id) }).then(() => { qEd = null; renderLessonsAdmin(); }); };
    return;
  }
  box.innerHTML = `<p class="note">${canManage() ? "在左邊按課次的「編輯」，或題目的「編輯」，就會在這裡修改。" : "助教可以查看課次和題目，但不能修改。"}</p>`;
}
$("lAdd").onclick = () => { bk = null; qEd = null; lEd = { id: null }; renderEdBox(); $("edBox").scrollIntoView({ block: "nearest" }); };
$("lList").onclick = e => {
  const b = e.target.closest("button"); if (!b) return; const d = b.dataset;
  if (d.lq) { qLesson = d.lq; lEd = null; qEd = null; renderLessonsAdmin(); }
  if (d.le) { lEd = { id: d.le }; qEd = null; renderEdBox(); }
  const swap = (i, j) => { if (j < 0 || j >= lessons.length) return; const a = lessons[i], c = lessons[j]; const ao = a.o, co = c.o === ao ? ao + (j > i ? 1 : -1) : c.o; Promise.all([saveLesson({ ...a, o: co }), saveLesson({ ...c, o: ao })]); };
  if (d.lu) swap(+d.lu, +d.lu - 1); if (d.ld) swap(+d.ld, +d.ld + 1);
};
const qClick = e => {
  const b = e.target.closest("button"); if (!b) return; const l = lessons.find(x => x.id === qLesson); if (!l) return; const d = b.dataset, f = l.fields.slice();
  if (d.qe) { qEd = { lid: l.id, q: f[+d.qe].id }; lEd = null; renderLessonsAdmin(); }
  const mv = (i, dir) => { let j = i + dir; while (j >= 0 && j < f.length && f[j].sec !== f[i].sec) j += dir; if (j < 0 || j >= f.length) return; [f[i], f[j]] = [f[j], f[i]]; saveLesson({ ...l, fields: f }); };
  if (d.qu) mv(+d.qu, -1); if (d.qd) mv(+d.qd, 1);
};
$("qA").onclick = qClick; $("qB").onclick = qClick;
$("qAdd").onclick = () => { if (qLesson) { bk = null; qEd = { lid: qLesson, q: null }; lEd = null; renderEdBox(); } };
$("qCopy").onclick = e => { const l = lessons.find(x => x.id === qLesson), pl = l && prevLesson(l); const b = e.currentTarget; if (!pl) { b.textContent = "這是第一堂"; setTimeout(() => b.textContent = "從上一堂複製題目", 1500); return; }
  if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定取代本堂題目？"; return; } b.dataset.sure = ""; b.textContent = "從上一堂複製題目";
  saveLesson({ ...l, fields: cleanQ(pl.fields.map(q => ({ ...q, id: fid() }))) }); };
$("qTpl").onclick = e => { const l = lessons.find(x => x.id === qLesson); const b = e.currentTarget; if (!l) return;
  if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定取代本堂題目？"; return; } b.dataset.sure = ""; b.textContent = "套用預設題目";
  saveLesson({ ...l, fields: cleanQ(DEFAULT_Q.map(q => ({ ...q, id: fid() }))) }); };

/* 管理員 */
const RL = { owner: "主要管理員", teacher: "老師", ta: "助教" };
function renderAdmins() {
  const own = isOwnerUI(), boot = TEACHER_EMAILS.map(x => x.toLowerCase());
  $("admAdd").hidden = !own;
  const list = boot.map(e => ({ email: e, name: "（設定檔）", role: "owner", fixed: true })).concat(admins.filter(a => !boot.includes(a.email)));
  $("admB").innerHTML = list.map(a => `<tr><td>${esc(a.name || "")}</td><td>${esc(a.email)}</td><td>${own && !a.fixed ? `<select data-ar="${esc(a.email)}" style="min-height:36px;padding:4px 8px">${Object.entries(RL).map(([k, t]) => `<option value="${k}"${k === a.role ? " selected" : ""}>${t}</option>`).join("")}</select>` : esc(RL[a.role] || a.role)}</td><td>${own && !a.fixed && a.email !== (authUser?.email || "").toLowerCase() ? `<button class="btn" data-adel="${esc(a.email)}">移除</button>` : a.email === (authUser?.email || "").toLowerCase() ? '<span class="note">你</span>' : ""}</td></tr>`).join("");
}
$("admB").onchange = e => { const s = e.target.closest("[data-ar]"); if (!s) return; const a = admins.find(x => x.email === s.dataset.ar); setDoc(doc(fs, "admins", s.dataset.ar), { ...a, role: s.value }).catch(() => { }); };
$("admB").onclick = e => { const b = e.target.closest("[data-adel]"); if (!b) return; if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "確定移除？"; return; } deleteDoc(doc(fs, "admins", b.dataset.adel)).catch(() => { }); };
$("admF").onsubmit = e => { e.preventDefault(); $("admErr").textContent = "";
  const em = $("admE").value.trim().toLowerCase(); if (!/^[^@\s]+@[^@\s]+\.[^@\s]+$/.test(em)) { $("admErr").textContent = "請輸入正確的 Email。"; return; }
  if (em.endsWith("@" + STUDENT_DOMAIN)) { $("admErr").textContent = "不能把學生帳號設成管理員。"; return; }
  setDoc(doc(fs, "admins", em), { email: em, name: $("admN").value.trim().slice(0, 20), role: $("admR").value, addedAt: Date.now() }).then(() => { $("admF").reset(); }).catch(() => $("admErr").textContent = "加入失敗：只有主要管理員可以新增。"); };

/* 批次建立：從 Excel／Google 試算表貼上多筆，或從其他學期複製 */
let bk = null; // { kind: "les" | "q" | "copy", text, src }
const TYPE_ALIAS = Object.fromEntries(Object.entries(QT).flatMap(([k, v]) => [[k, k], [v, k], [v.replace(/（.*）/, ""), k]]).concat([["簡答", "short"], ["詳答", "long"], ["圖片", "image"], ["上傳", "image"], ["配色", "colors"], ["色票", "colors"], ["勾選", "checks"], ["清單", "checks"], ["單選", "radio"], ["選擇題", "radio"], ["步驟", "steps"], ["時間表", "steps"], ["網址", "url"], ["連結", "url"], ["作品", "work"]]));
const typeOf = t => { t = String(t || "").trim(); if (!t) return "long"; if (TYPE_ALIAS[t]) return TYPE_ALIAS[t]; const k = Object.keys(TYPE_ALIAS).find(a => a.length > 1 && t.includes(a)); return k ? TYPE_ALIAS[k] : "long"; };
const yes = v => /^(是|要|必填|v|y|yes|true|1|✓|✔|o)$/i.test(String(v || "").trim());
function splitRows(text) {
  const rows = [], s = String(text || "").replace(/\r\n?/g, "\n"); let row = [], cell = "", q = false;
  const tab = s.includes("\t"); const sep = tab ? "\t" : ",";
  for (let i = 0; i < s.length; i++) {
    const c = s[i];
    if (q) { if (c === '"') { if (s[i + 1] === '"') { cell += '"'; i++; } else q = false; } else cell += c; continue; }
    if (c === '"' && cell === "") { q = true; continue; }
    if (c === sep) { row.push(cell); cell = ""; continue; }
    if (c === "\n") { row.push(cell); rows.push(row); row = []; cell = ""; continue; }
    cell += c;
  }
  row.push(cell); rows.push(row);
  return rows.map(r => r.map(x => x.trim())).filter(r => r.some(Boolean));
}
function parseLes(text) {
  let rows = splitRows(text); if (rows.length && /名稱|課次|主題|title/i.test(rows[0][0]) && rows.length > 1) rows = rows.slice(1);
  return rows.slice(0, 40).map(r => ({ title: str(r[0], 60), date: str(r[1], 20), brief: str(r[2], 2000) })).filter(r => r.title);
}
function parseQ(text) {
  let rows = splitRows(text); if (rows.length && /題目|問題|label/i.test(rows[0][0]) && rows.length > 1) rows = rows.slice(1);
  return rows.slice(0, 40).map(r => { const type = typeOf(r[2]); return { label: str(r[0], 80), hint: str(r[1], 160), type, sec: /後|反思|B/i.test(r[3] || "") ? "B" : "A", req: yes(r[4]), carry: false, opts: type === "checks" || type === "radio" ? String(r[5] || "").split(/[、,，;；\/]/).map(x => x.trim()).filter(Boolean).slice(0, 30) : [] }; }).filter(q => q.label);
}
function renderBulk() {
  const box = $("edBox");
  if (bk.kind === "copy") {
    const terms = [...new Set(allLessons.map(tOf))].filter(t => t !== vTerm()).sort().reverse();
    if (!bk.src || !terms.includes(bk.src)) bk.src = terms[0] || "";
    const src = allLessons.filter(l => tOf(l) === bk.src);
    box.innerHTML = `<h2>從其他學期複製課次</h2>
      ${terms.length ? `<p class="note">把另一個學期的課次和題目整批複製到 <b>${esc(vTerm())}</b>。複製後都是「未開放」，可以再逐堂修改名稱、日期，學生的答案不會被複製。</p>
      <label>從哪個學期<select id="bkSrc">${terms.map(t => `<option${t === bk.src ? " selected" : ""}>${esc(t)}</option>`).join("")}</select></label>
      <ul class="bkl">${src.map((l, i) => `<li><label><input type="checkbox" data-bkc="${esc(l.id)}" checked> 第 ${i + 1} 堂　${esc(l.title)} <small class="note">${l.fields.length} 題</small></label></li>`).join("") || `<li class="note">這個學期沒有課次。</li>`}</ul>
      <div class="row"><button class="btn p" id="bkGo"${src.length ? "" : " disabled"}>複製勾選的課次</button><button class="btn" id="bkX">取消</button><span class="note" id="bkMsg" style="margin:0"></span></div>`
      : `<p class="note">目前只有這一個學期，等開了新學期，就能在這裡把舊學期的課次整批複製過來。</p><button class="btn" id="bkX">關閉</button>`}`;
    if ($("bkSrc")) $("bkSrc").onchange = e => { bk.src = e.target.value; renderBulk(); };
  } else {
    const L = bk.kind === "q" ? lessons.find(x => x.id === qLesson) : null;
    const rows = bk.kind === "les" ? parseLes(bk.text) : parseQ(bk.text);
    const head = bk.kind === "les" ? ["課次名稱", "日期", "作業說明"] : ["題目", "提示", "題型", "課前／課後", "必填", "選項（勾選／單選）"];
    const sample = bk.kind === "les" ? "吉祥物設計\t12/10\t用鋼筆工具畫出角色\n海報設計\t12/17\t延續吉祥物做活動海報" : "這次的主題與目標\t你要做什麼？\t詳答\t課前\t是\n草圖\t上傳手繪草圖\t上傳圖片\t課前\n預計使用的工具\t\t勾選清單\t課前\t\t鋼筆工具、漸層、文字工具\n下次想改進的地方\t\t詳答\t課後";
    box.innerHTML = `<h2>${bk.kind === "les" ? "一次貼上多個課次" : `一次貼上多個題目${L ? `<br><small class="note">加到第 ${lessonNo(L)} 堂「${esc(L.title)}」</small>` : ""}`}</h2>
      <p class="note" style="margin-top:0">在 Excel 或 Google 試算表選取多列，複製後貼到下面，<b>一列就是一${bk.kind === "les" ? "個課次" : "題"}</b>。欄位順序：${head.join("、")}，只有第一欄必填。也可以每行打一個${bk.kind === "les" ? "課次名稱" : "題目"}。</p>
      <textarea id="bkT" rows="7" placeholder="${esc(sample)}">${esc(bk.text || "")}</textarea>
      <div class="row" style="margin:6px 0"><button class="btn" id="bkEx" type="button">填入範例</button></div>
      <div id="bkPrev"></div>
      ${bk.kind === "les" ? `<label style="flex-direction:row;align-items:center;gap:8px;display:flex;margin-top:8px"><input type="checkbox" id="bkTpl" checked style="width:auto;min-height:0">每個新課次都套用預設 12 題</label>` : `<label style="flex-direction:row;align-items:center;gap:8px;display:flex;margin-top:8px"><input type="checkbox" id="bkRep" style="width:auto;min-height:0">取代這堂原本的題目（不勾選就加在後面）</label>`}
      <div class="row" style="margin-top:10px"><button class="btn p" id="bkGo"${rows.length ? "" : " disabled"}>建立 ${rows.length} ${bk.kind === "les" ? "個課次" : "題"}</button><button class="btn" id="bkX">取消</button><span class="note" id="bkMsg" style="margin:0"></span></div>`;
    const bkPrev = () => {
      const rows = bk.kind === "les" ? parseLes(bk.text) : parseQ(bk.text);
      $("bkPrev").innerHTML = `<h3 style="margin:10px 0 6px;font-size:16px">預覽（${rows.length} ${bk.kind === "les" ? "個課次" : "題"}）</h3>
      <div class="scroll"><table class="bkp"><thead><tr><th>#</th>${head.map(h => `<th style="white-space:nowrap">${h.replace("課前／課後", "時段")}</th>`).join("")}</tr></thead><tbody>${rows.map((r, i) => `<tr><td>${i + 1}</td>${bk.kind === "les" ? `<td>${esc(r.title)}</td><td>${esc(r.date)}</td><td>${esc(r.brief.slice(0, 60))}</td>` : `<td>${esc(r.label)}</td><td>${esc(r.hint)}</td><td style="white-space:nowrap">${esc(QT[r.type].replace(/（.*）/, ""))}</td><td style="white-space:nowrap">${r.sec === "B" ? "課後" : "課前"}</td><td>${r.req ? "✓" : ""}</td><td>${esc(r.opts.join("、"))}</td>`}</tr>`).join("") || `<tr><td colspan="${head.length + 1}" class="note">貼上後會在這裡預覽。</td></tr>`}</tbody></table></div>`;
      $("bkGo").disabled = !rows.length; $("bkGo").textContent = `建立 ${rows.length} ${bk.kind === "les" ? "個課次" : "題"}`;
    };
    bkPrev(); const ta = $("bkT"); ta.oninput = () => { bk.text = ta.value; bkPrev(); };
    $("bkEx").onclick = () => { bk.text = sample; renderBulk(); };
  }
  $("bkX").onclick = () => { bk = null; renderEdBox(); };
  if (bk.msg) $("bkMsg").textContent = bk.msg;
  if ($("bkGo")) $("bkGo").onclick = async e => {
    const b = e.currentTarget; b.disabled = true; $("bkMsg").textContent = "儲存中…";
    try {
      let o = lessons.reduce((m, x) => Math.max(m, x.o), 0) || 0, n = 0;
      if (bk.kind === "les") {
        const tpl = $("bkTpl").checked;
        for (const r of parseLes(bk.text)) { o++; await saveLesson({ id: "L" + Date.now().toString(36) + Math.random().toString(36).slice(2, 5), term: vTerm(), o, title: r.title, date: r.date, brief: r.brief, open: false, fields: tpl ? cleanQ(DEFAULT_Q.map(q => ({ ...q, id: fid() }))) : [] }); n++; }
        bk.msg = `已建立 ${n} 個課次，記得到各課次勾選「開放學生填寫」。`; $("bkMsg").textContent = bk.msg;
      } else if (bk.kind === "q") {
        const L = lessons.find(x => x.id === qLesson); if (!L) throw 0;
        const add = parseQ(bk.text).map(q => ({ ...q, id: fid() }));
        await saveLesson({ ...L, fields: cleanQ(($("bkRep").checked ? [] : L.fields).concat(add)) }); n = add.length;
        bk.msg = `已加入 ${n} 題。`; $("bkMsg").textContent = bk.msg;
      } else {
        const ids = [...$("edBox").querySelectorAll("[data-bkc]:checked")].map(x => x.dataset.bkc);
        for (const l of allLessons.filter(l => ids.includes(l.id))) { o++; await saveLesson({ id: "L" + Date.now().toString(36) + Math.random().toString(36).slice(2, 5), term: vTerm(), o, title: l.title, date: "", brief: l.brief, open: false, fields: cleanQ(l.fields.map(q => ({ ...q, id: fid() }))) }); n++; }
        bk.msg = `已複製 ${n} 個課次到 ${vTerm()}。`; $("bkMsg").textContent = bk.msg;
      }
      bk.text = ""; const done = bk; setTimeout(() => { if (bk === done) { bk = null; renderEdBox(); } }, 4000);
    } catch (err) { b.disabled = false; $("bkMsg").textContent = "儲存失敗，請檢查網路，或確認你有老師權限。"; }
  };
}
$("lBulk").onclick = () => { lEd = null; qEd = null; bk = { kind: "les", text: "" }; renderEdBox(); $("edBox").scrollIntoView({ block: "nearest" }); };
$("lCopyT").onclick = () => { lEd = null; qEd = null; bk = { kind: "copy" }; renderEdBox(); $("edBox").scrollIntoView({ block: "nearest" }); };
$("qBulk").onclick = () => { if (!qLesson) return; lEd = null; qEd = null; bk = { kind: "q", text: "" }; renderEdBox(); $("edBox").scrollIntoView({ block: "nearest" }); };

/* ---------- 國家地圖：一座城市就是一門課程 ---------- */
const MAIN_CITY = { id: MAIN, name: "Illustrator", city: "向量城", teacher: "", desc: "用鋼筆、形狀和色彩，畫出自己的向量插畫。", mark: "pen", st: "open", slot: SLOT_ORDER[0] };
const normCity = (id, x) => { const b = id === MAIN ? MAIN_CITY : { name: "未命名課程", city: "新城市", mark: "book", slot: -1 }; x = x || {}; return { id, name: str(x.name, 20) || b.name, city: str(x.city, 8) || b.city, teacher: str(x.teacher, 20), desc: str(x.desc ?? b.desc, 200), mark: MARKS[x.mark] ? x.mark : b.mark, st: ["open", "soon", "hid"].includes(x.st) ? x.st : "open", slot: Number.isInteger(x.slot) && SLOTS[x.slot] ? x.slot : b.slot }; };
const cityHint = ls.get("ai-city-c", null); // 上一頁點的城市：資料還沒讀到時先用這個名字
let cSel = null, cAt = null, cBusy = false, cSig = "", cWalk = 0, cyId = null, cySlot = 0, coursesReady = false, cShown = false;
const city = (id = cid) => courses.find(c => c.id === id) || (id === MAIN ? normCity(MAIN) : cityHint && cityHint.id === id && !coursesReady ? { ...normCity(id, cityHint), missing: true } : { ...normCity(id), name: "課程", city: "城市", missing: true });
const canSee = c => role === "teacher" || c.st !== "hid" || joined.has(c.id);
const cityUrl = (c, hash) => BASE + slugOf(c) + "/" + (hash ? "#" + hash : "");
function renderBrand(nation) {
  const c = city(), t = nation ? country.name : `${c.name} 課堂互動平台`;
  $("bLogo").textContent = nation ? "🎨" : c.id === MAIN && c.name === "Illustrator" ? "Ai" : [...c.name][0]; $("bName0").textContent = t; $("fName").textContent = t;
  $("wfsName").textContent = `🖼 ${c.name} 展示館`; document.title = nation ? `${country.name}｜課堂互動平台` : `${c.name}｜${c.city}`;
}
function startCountry() {
  courses = [normCity(MAIN)]; if (!fs) return;
  onSnapshot(fcol(fs, "courses"), s => {
    const l = s.docs.filter(d => d.id === MAIN || okCid(d.id)).map(d => normCity(d.id, d.data())); if (!l.some(c => c.id === MAIN)) l.push(normCity(MAIN));
    // 兩座城市剛好選到同一塊地時，後面的自動換到空地
    const used = new Set(); l.sort((a, b) => (a.id === MAIN ? -1 : b.id === MAIN ? 1 : a.id.localeCompare(b.id))).forEach(c => { if (c.slot < 0 || used.has(c.slot)) c.slot = SLOT_ORDER.find(i => !used.has(i)) ?? -1; used.add(c.slot); });
    courses = l.filter(c => c.slot >= 0); coursesReady = true; $("cWarn").hidden = true; render(); checkJoined();
  }, () => { $("cWarn").hidden = false; $("cWarn").textContent = "讀不到城市資料，現在只顯示 Illustrator 課。請重新整理再試一次。"; });
  onSnapshot(fdoc(fs, "live", "country"), s => { const n = s.exists() ? str(s.data().name, 16).trim() : ""; country.name = n || "課程王國"; render(); }, () => { });
}
/* 老師第一次登入新版時，自動建好目前的課程城市。只做一次，之後都由老師在地圖上管理 */
const FIRST_CITIES = {
  office: { name: "Office", city: "文書城", desc: "學會文書、試算表和簡報，把資料整理得清楚又好看。", mark: "doc", st: "open", slot: 2 },
  video: { name: "影片製作", city: "影片城", desc: "下學期開課。", mark: "film", st: "soon", slot: 0 },
  history: { name: "歷史", city: "歷史城", desc: "", mark: "gate", st: "soon", slot: 3 },
  taigi: { name: "台語", city: "台語城", desc: "", mark: "talk", st: "soon", slot: 4 }
};
/* 老師一鍵切換：開放 ↔ 籌備中 */
async function toggleCity(id, msg) {
  const c = city(id); if (c.missing) return; const { name, city: cn, teacher, desc, mark, slot } = c;
  try { await setDoc(fdoc(fs, "courses", id), { name, city: cn, teacher, desc, mark, slot, st: c.st === "open" ? "soon" : "open", at: Date.now() }); }
  catch (e) { if (msg && msg.isConnected) msg.textContent = "沒有切換成功：請確認你是老師帳號，並檢查網路。"; }
}
let seeding = false;
async function seedCities() {
  if (seeding || role !== "teacher" || !canManage()) return; seeding = true;
  try {
    const n = await getDoc(fdoc(fs, "live", "country")); if (n.exists() && n.data().seeded) return;
    const [have, t] = await Promise.all([getDocs(fcol(fs, "courses")), getDoc(fdoc(fs, "live", "term"))]), term = t.exists() && okTerm(t.data().cur) ? t.data().cur : DEF_TERM, b = writeBatch(fs);
    if (!have.docs.some(d => d.id !== MAIN)) for (const [id, c] of Object.entries(FIRST_CITIES)) { b.set(fdoc(fs, "courses", id), { teacher: "", ...c, at: Date.now() }); b.set(fdoc(fs, "courses", id, "live", "term"), { cur: term, list: [term] }); }
    b.set(fdoc(fs, "live", "country"), { seeded: true }, { merge: true }); await b.commit();
  } catch (e) { console.warn("預設城市沒有建立", e); seeding = false; }
}
/* 我加入了哪些城市：在城市的學生名單裡就算加入 */
async function loadJoined(c, s0) { try { const s = await getDoc(cityDoc(c, "students", s0)); return s.exists() && !(c === MAIN && s.data().out === true); } catch (e) { return false; } }
async function checkJoined() {
  if (role !== "student") return; const s0 = sid, l = courses.filter(c => !joined.has(c.id)), ok = await Promise.all(l.map(c => loadJoined(c.id, s0)));
  if (role !== "student" || sid !== s0) return; l.forEach((c, i) => { if (ok[i] && c.id !== cid) joined.add(c.id); }); joinedReady = true; if (page === "map") renderCountry();
}
/* 姓名、暱稱、頭像、造型全國共用：進城時把最新的帶進這座城市 */
async function syncProfile() {
  if (cid === MAIN) return;
  try {
    const [a, b] = (await Promise.all([getDoc(fdoc(fs, "students", sid)), getDoc(doc(fs, "students", sid))])).map(s => s.exists() ? s.data() : {}), up = {};
    for (const k of ["name", "nick", "av", "doll"]) if (a[k] !== undefined && JSON.stringify(a[k]) !== JSON.stringify(b[k])) up[k] = a[k];
    if (!Object.keys(up).length) return;
    await setDoc(doc(fs, "students", sid), up, { merge: true });
    if (up.nick) { const g = await getDoc(doc(fs, "gidOf", sid)); if (g.exists() && okId(g.data().g)) await setDoc(doc(fs, "gal", g.data().g), { name: str(up.nick, 20) }, { merge: true }); }
  } catch (e) { }
}
async function joinCity(c) {
  const now = Date.now(), t = await getDoc(cityDoc(c.id, "live", "term")), term = t.exists() && okTerm(t.data().cur) ? t.data().cur : DEF_TERM;
  const pf = await getDoc(fdoc(fs, "students", sid)), p = pf.exists() ? pf.data() : {}, ev = { at: now, ev: "enter", t: `${c.city}，加入「${c.name}」課程` };
  if (c.id === MAIN) await setDoc(fdoc(fs, "students", sid), { out: false, terms: [term], updatedAt: now, log: (Array.isArray(p.log) ? p.log : []).concat(ev).slice(-400) }, { merge: true });
  else {
    const n = { sid, name: str(p.name, 20), nick: str(p.nick, 20), cls: str(p.cls, 20), seat: str(p.seat, 6), terms: [term], createdAt: now, updatedAt: now, done: {}, seen: {}, log: [ev] };
    if (p.av) n.av = p.av; if (typeof p.doll === "string") n.doll = p.doll;
    await setDoc(cityDoc(c.id, "students", sid), n);
  }
  joined.add(c.id);
}
/* 離開這一頁之前，先把還沒存好的內容存完 */
async function leaveTo(url) {
  if (inCity && url === BASE && !city().missing) ls.set("ai-city-at", city().slot);
  flushPlan(); await Promise.race([Promise.all([pq, wq]).then(() => waitForPendingWrites(fs)).catch(() => { }), new Promise(r => setTimeout(r, 3000))]);
  location.href = url;
}
async function goCity(c, hash = "") {
  if (inCity && c.id === cid) { go(hash || "class"); return; }
  ls.set("ai-city-c", { id: c.id, name: c.name, city: c.city, slot: c.slot }); ls.set("ai-city-at", c.slot); await leaveTo(cityUrl(c.id, hash));
}
/* 進入城市：還沒加入的學生會先加入課程 */
async function enterCity(id, msg) {
  const c = city(id); if (cBusy || c.missing) return; cBusy = true; const say = t => { if (msg && msg.isConnected) msg.textContent = t; };
  try {
    if (role === "student" && !joined.has(id)) {
      if (c.st !== "open") { say("這座城市還沒開放加入。"); return; }
      say("加入課程中…"); await joinCity(c);
      if (inCity && id === cid) { subscribe(); render(); }
    }
    if (page === "map" && $("cSvg") && !matchMedia("(prefers-reduced-motion:reduce)").matches) {
      const s = SLOTS[c.slot], el = $("cSvg"); el.style.transformOrigin = `${s.x / MAP.w * 100}% ${(s.y - 40 * s.k) / MAP.h * 100}%`; el.classList.add("zoom"); await new Promise(r => setTimeout(r, 420));
    }
    await goCity(c);
  } catch (e) { say("沒有成功加入，請檢查網路後再試一次。"); }
  finally { cBusy = false; const el = $("cSvg"); if (el) el.classList.remove("zoom"); }
}
const cityTag = c => c.st === "soon" ? ["籌備中", "#ffd9b8"] : c.st === "hid" ? ["已關閉", "#d8dde0"] : role === "student" && joined.has(c.id) ? ["已加入", "#f7d774"] : null;
function cardHtml(c, inGate) {
  const mine = joined.has(c.id), tag = cityTag(c), stu = role === "student", can = role === "teacher" || !role || role === "pending" || mine || c.st === "open";
  const label = stu && !mine ? "進入城市，加入課程" : !role || role === "pending" ? "登入並進入城市" : "進入城市";
  return `<div class="ccic">${cityIcon(c.mark)}</div><div class="cctx"><h2>${esc(c.city)}${tag ? `<span class="ctag" style="background:${tag[1]}">${tag[0]}</span>` : ""}</h2><div class="ccn">${esc(c.name)}${c.teacher ? `　<span>${esc(c.teacher)} 老師</span>` : ""}</div>${c.desc ? `<p>${esc(c.desc)}</p>` : ""}</div>
    <div class="ccb">${can ? `<button type="button" class="btn p big" data-enter="${c.id}"><svg class="ic" viewBox="0 0 24 24" aria-hidden="true"><path d="M6 3.5v17L20.500 12z" fill="currentColor"/></svg>${label}</button>` : `<p class="note" style="margin:0">${c.st === "soon" ? "這座城市還在籌備，開放後就能加入。" : "這座城市已經關閉，不再開放加入。"}</p>`}
      ${c.st === "open" || mine || role === "teacher" ? `<button type="button" class="btn" data-visit="${c.id}"><svg class="ic" viewBox="0 0 24 24" aria-hidden="true"><path d="M5.500 4h4l1 5h3l1-5h4L22 15.500a4.500 4.500 0 1 1-8.700 1.500h-2.600A4.500 4.500 0 1 1 2 15.500z" fill="currentColor"/></svg>參觀展覽館</button>` : ""}${!inGate && role === "teacher" && canManage() ? `<button type="button" class="btn" data-cedit="${c.id}">編輯城市</button>` : ""}${!inGate && role === "teacher" && canManage() ? `<button type="button" class="btn" data-copen="${c.id}">${c.st === "open" ? "改回籌備中" : "開放城市，讓學生加入"}</button>${c.st === "open" ? "" : `<p class="note" style="margin:0">${c.st === "soon" ? "籌備中：學生看得到，但不能加入。你可以先進城準備活動、課次和題目。" : "已關閉：還沒加入的學生看不到這座城市。"}</p>`}` : ""}${inGate ? `<button type="button" class="btn" data-tomap="1">回國家地圖</button>` : ""}</div><p class="note cmsg" role="status"></p>`;
}
function renderCountry() {
  const tv = role === "teacher", edit = tv && canManage(), vis = courses.filter(canSee);
  $("title").textContent = country.name;
  $("subt").textContent = tv ? (edit ? "每座城市是一門課程。點城市進入上課，點空地上的「建城」開一門新課。" : "每座城市是一門課程，點城市就能進入。") : "每座城市是一門課程。點一座城市走過去，進城就加入那門課。";
  if (cAt === null) { const l = ls.get("ai-city-at", -1), h = vis.find(c => c.slot === l) || vis.find(c => c.id === MAIN) || vis[0]; cAt = h ? h.slot : SLOT_ORDER[0]; }
  const lots = edit && coursesReady ? SLOTS.map((_, i) => i).filter(i => !courses.some(c => c.slot === i)) : [];
  const cities = vis.map(c => ({ ...c, tag: cityTag(c), dim: c.st !== "open" && !joined.has(c.id), label: `${c.city}，${c.name} 課程${cityTag(c) ? "，" + cityTag(c)[0] : ""}` }));
  const sig = JSON.stringify([cities, lots, dollStr(myDoll)]);
  if (sig !== cSig) {
    const f = document.activeElement, k = f && f.dataset && $("cMap").contains(f) ? (f.dataset.city ? `[data-city="${f.dataset.city}"]` : "") : ""; cSig = sig; cancelAnimationFrame(cWalk);
    const sx = $("cScroll").scrollLeft; $("cMap").innerHTML = mapSvg({ cities, lots, esc, me: `<g class="cfig"><svg x="-38" y="-86" width="76" height="92" viewBox="0 0 76 92" overflow="visible"><foreignObject x="0" y="0" width="76" height="92"><div xmlns="http://www.w3.org/1999/xhtml" class="cdoll">${figHtml(myDoll)}</div></foreignObject></svg></g>` });
    $("cScroll").scrollLeft = sx; placeMe(...meAt(cAt)); if (k && $("cMap").querySelector(k)) $("cMap").querySelector(k).focus({ preventScroll: true });
  }
  if (!cShown) { cShown = true; const b = $("cScroll"); b.scrollLeft = SLOTS[cAt].x / MAP.w * b.scrollWidth - b.clientWidth / 2; } // 手機：一打開地圖就看到自己的位置
  const sel = cSel && vis.find(c => c.id === cSel); $("cMap").querySelectorAll("[data-city]").forEach(e => e.classList.toggle("on", !!sel && e.dataset.city === cSel));
  $("cCard").hidden = !sel; const h = sel ? `<button type="button" class="ccx" data-cclose="1" aria-label="關閉">✕</button>` + cardHtml(sel) : ""; if ($("cCard")._h !== h) { $("cCard").innerHTML = h; $("cCard")._h = h; }
  $("cList").innerHTML = vis.map(c => { const t = cityTag(c); return `<button type="button" class="citem" data-pick="${c.id}" aria-pressed="${c.id === cSel}">${cityIcon(c.mark)}<span><b>${esc(c.city)}</b><small>${esc(c.name)}</small></span>${t ? `<span class="ctag" style="background:${t[1]}">${t[0]}</span>` : `<span class="cgo" aria-hidden="true">›</span>`}</button>`; }).join("");
  $("cName").hidden = !edit || !$("cNameF").hidden; if (!edit) $("cNameF").hidden = true;
}
/* 我的角色沿著道路走到城市 */
const meAt = i => [...standAt(i), 1];
function placeMe(x, y, dir) { const m = $("cMe"); if (m) m.setAttribute("transform", `translate(${x.toFixed(1)} ${y.toFixed(1)}) scale(${dir} 1)`); }
function walkTo(slot) {
  const from = cAt; if (from === slot || !SLOTS[from]) return; cAt = slot; cancelAnimationFrame(cWalk); const m = $("cMe"); if (!m) return;
  if (matchMedia("(prefers-reduced-motion:reduce)").matches) { placeMe(...meAt(slot)); return; }
  // 路線：城市旁 → 沿著道路 → 目的地旁
  const pts = [meAt(from), ...roadPoints(from, slot)];
  pts.push(meAt(slot)); const seg = [0]; for (let k = 1; k < pts.length; k++) seg[k] = seg[k - 1] + Math.hypot(pts[k][0] - pts[k - 1][0], pts[k][1] - pts[k - 1][1]);
  const len = seg[seg.length - 1], dur = Math.min(2400, len * 3.4), t0 = performance.now(); let dir = 1; m.classList.add("go");
  const step = now => {
    const t = Math.min(1, (now - t0) / dur), d = len * t; let k = 1; while (k < pts.length - 1 && seg[k] < d) k++;
    const a = pts[k - 1], b = pts[k], u = (d - seg[k - 1]) / ((seg[k] - seg[k - 1]) || 1); if (Math.abs(b[0] - a[0]) > 1) dir = b[0] < a[0] ? -1 : 1;
    placeMe(a[0] + (b[0] - a[0]) * u, a[1] + (b[1] - a[1]) * u, t === 1 ? 1 : dir); if (t < 1) cWalk = requestAnimationFrame(step); else m.classList.remove("go");
  };
  cWalk = requestAnimationFrame(step);
}
function pickCity(id) { const c = courses.find(x => x.id === id); if (!c) return; cSel = id; renderCountry(); walkTo(c.slot); }
function renderGate() {
  const c = city(); $("title").textContent = c.missing && coursesReady ? "找不到這座城市" : `歡迎來到${c.city}`;
  $("subt").textContent = c.missing ? (coursesReady ? "這個連結的城市不存在，請回國家地圖選一座城市。" : "讀取城市資料中…") : "你還沒加入這門課程，進城後就會加入。";
  const h = c.missing ? `<button type="button" class="btn p" data-tomap="1">回國家地圖</button>` : cardHtml(c, true); if ($("gate")._h !== h) { $("gate").innerHTML = h; $("gate")._h = h; }
}
function cityClick(e) {
  const g = k => e.target.closest(`[data-${k}]`), box = e.currentTarget; let b;
  if (b = g("lot")) openCity(null, +b.dataset.lot);
  else if (b = g("city")) pickCity(b.dataset.city);
  else if (b = g("pick")) { pickCity(b.dataset.pick); if (innerWidth < 1000) $("cScroll").scrollTo({ left: SLOTS[cAt].x / MAP.w * $("cScroll").scrollWidth - $("cScroll").clientWidth / 2, behavior: "smooth" }); }
  else if (b = g("enter")) enterCity(b.dataset.enter, box.querySelector(".cmsg"));
  else if (b = g("visit")) goCity(city(b.dataset.visit), "hall");
  else if (b = g("copen")) toggleCity(b.dataset.copen, box.querySelector(".cmsg"));
  else if (b = g("cedit")) openCity(b.dataset.cedit);
  else if (g("cclose")) { cSel = null; renderCountry(); }
  else if (g("tomap")) go("map");
}
["cMap", "cCard", "cList", "gate"].forEach(k => $(k).addEventListener("click", cityClick));
$("cMap").addEventListener("keydown", e => { if ((e.key === "Enter" || e.key === " ") && e.target.closest("[data-city],[data-lot]")) { e.preventDefault(); cityClick(e); } });
$("cName").onclick = () => { $("cNameF").hidden = false; $("cName").hidden = true; $("cNameIn").value = country.name; $("cNameIn").focus(); };
$("cNameF").onsubmit = e => { e.preventDefault(); const n = $("cNameIn").value.trim().slice(0, 16); if (!n) return; setDoc(fdoc(fs, "live", "country"), { name: n }, { merge: true }).then(() => { $("cNameF").hidden = true; renderCountry(); }).catch(() => { $("cWarn").hidden = false; $("cWarn").textContent = "國名沒有儲存，請檢查網路。"; }); };
/* 老師：建立、編輯城市 */
$("cyMark").innerHTML = Object.entries(MARKS).map(([k, t]) => `<option value="${k}">${t}</option>`).join("");
const cyPrev = () => { $("cyPrev").innerHTML = cityIcon($("cyMark").value); };
$("cyMark").onchange = cyPrev;
function openCity(id, slot) {
  const c = id ? city(id) : { name: "", city: "", teacher: "", desc: "", mark: Object.keys(MARKS)[courses.length % Object.keys(MARKS).length], st: "open" }; cyId = id; cySlot = id ? c.slot : slot;
  $("cyT").textContent = id ? "編輯城市" : "建立新城市"; $("cyOk").textContent = id ? "儲存" : "建立城市"; $("cyErr").textContent = "";
  $("cyName").value = c.name; $("cyCity").value = c.city; $("cyTea").value = c.teacher; $("cyDesc").value = c.desc; $("cyMark").value = c.mark; $("cySt").value = c.st; cyPrev();
  $("cyBase").textContent = location.host + BASE; $("cySlug").value = id ? slugOf(id) : ""; $("cySlug").disabled = !!id; $("cySlugN").textContent = id ? "網址建立後不能更改。" : "2 到 8 個小寫英文字母或數字，建立後不能更改。"; $("cityDlg").showModal();
}
$("cyCancel").onclick = () => $("cityDlg").close();
$("cityF").onsubmit = async e => {
  e.preventDefault(); const name = $("cyName").value.trim().slice(0, 20), cn = $("cyCity").value.trim().slice(0, 8); if (!name || !cn) { $("cyErr").textContent = "請填寫課程名稱和城市名稱。"; return; }
  const id = cyId || $("cySlug").value.trim().toLowerCase();
  if (!cyId && (!okCid(id) || ["main", "map", "login", "img"].includes(id))) { $("cyErr").textContent = "網址名稱請用 2 到 8 個小寫英文字母或數字，例如 photo。"; return; }
  if (!cyId && courses.some(c => c.id === id)) { $("cyErr").textContent = "這個網址名稱已經有城市在用，請換一個。"; return; }
  const b = writeBatch(fs); $("cyOk").disabled = true;
  b.set(fdoc(fs, "courses", id), { name, city: cn, teacher: $("cyTea").value.trim().slice(0, 20), desc: $("cyDesc").value.trim().slice(0, 200), mark: $("cyMark").value, st: $("cySt").value, slot: cySlot, at: Date.now() });
  if (!cyId) b.set(fdoc(fs, "courses", id, "live", "term"), { cur: curTerm, list: [curTerm] });
  try { await b.commit(); $("cityDlg").close(); pickCity(id); } catch (err) { $("cyErr").textContent = "沒有儲存成功：請確認你是老師帳號，並檢查網路。"; }
  $("cyOk").disabled = false;
};

/* ---------- 路由 ---------- */
let pendingBooth = null;
function route() {
  const h = (location.hash || "").slice(1);
  if (inCity && h === "map") { location.replace(BASE); return; }
  if (!inCity && h && !onMap(h)) { location.replace(cityUrl(MAIN, h)); return; }
  wantTeacher = h === "teacher";
  if (h === "hall") { page = "hall"; openSid = null; }
  else if (h.startsWith("booth-")) { page = "hall"; pendingBooth = h.slice(6); }
  else if (h === "plan") { page = "plan"; }
  else if (h === "me") { page = "me"; }
  else if (h.startsWith("plan-")) { page = "plan"; if (pSel !== h.slice(5)) { flushPlan(); pSel = h.slice(5); pDraft = null; } }
  else if (h === "class" || h === "teacher") page = "class";
  else if (h === "login") page = role && role !== "pending" ? "map" : "login";
  else if (!inCity) page = "map";
  else page = "class";
  render(); if (page !== "map") { logEnter(); beat(true); }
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
    me = { sid: str(d.sid, 20), name: str(d.name, 20), nick: str(d.nick, 20), cls: str(d.cls, 20), seat: str(d.seat, 6), av: cleanAv(d.av), createdAt: d.createdAt, updatedAt: d.updatedAt, done: { ...(d.done || {}) }, seen: { ...(d.seen || {}) }, log: Array.isArray(d.log) ? d.log.slice(-400) : [] };
    if (!sTerms(d).includes(curTerm) && termReady) setDoc(doc(fs, "students", sid), { terms: [...sTerms(d), curTerm] }, { merge: true }).catch(() => { });
    if (first && d.av && me.av.k !== "kid" && !ls.get("ai-avatar", "")) { myAv = me.av.k; renderAvPick(); if (!ls.get("ai-doll", "")) myDoll = kidFrom(myAv); }
    if (typeof d.doll === "string" && myParse(d.doll) && dollStr(myParse(d.doll)) !== dollStr(myDoll)) { myDoll = myParse(d.doll); me.doll = d.doll; ls.set("ai-doll", d.doll); wSig = ""; if (page === "hall") renderHall(); }
    if (first && RT && RT.ref) rtSend(true);
    if (first) { render(); logEnter(); beat(true); } else { renderMine(); if (page === "me") render(); else { $("chipAv").innerHTML = avHtml(me.av); $("chipName").textContent = me.name; } }
  }));
  const reP = () => { if (page === "plan") { if (role === "student") { if (!pSaveT) renderPlanStudent(); else { const st = $("pSt"); } } else renderPlan(); } };
  unsubs.push(onSnapshot(collection(fs, "lessons"), s => { allLessons = s.docs.map(d => { const x = d.data() || {}; return { id: d.id, term: tOf(x), o: +x.o || 0, title: str(x.title, 60) || "未命名課次", date: str(x.date, 20), brief: str(x.brief, 2000), open: !!x.open, fields: cleanQ(x.fields) }; }).sort((a, b) => a.o - b.o || a.id.localeCompare(b.id)); applyTerm(); renderTermBar(); reP(); if (page === "class") renderStage(); }, () => { }));
  const normP = d => { const x = d.data() || {}; return { id: d.id, sid: str(x.sid, 20), lid: str(x.lid, 40), a: x.a && typeof x.a === "object" ? x.a : {}, status: x.status === "submitted" ? "submitted" : "draft", updatedAt: +x.updatedAt || 0, submittedAt: +x.submittedAt || 0, tc: str(x.tc, 1000), tcAt: +x.tcAt || 0 }; };
  if (role === "student") unsubs.push(onSnapshot(query(collection(fs, "plans"), where("sid", "==", sid)), s => { plans = s.docs.map(normP); if (page === "plan" && !(s.metadata && s.metadata.hasPendingWrites)) { if (pSaveT) return; const keep = document.activeElement && $("pEd").contains(document.activeElement); if (!keep) renderPlanStudent(); else { const p = planOf(sid, pSel), st = $("pSt"); if (st && p) { const [c, t] = planStatus(p); st.className = "chip " + c; st.textContent = t + " · " + dt(p.updatedAt); } } } }, () => { }));
  if (role === "teacher") {
    unsubs.push(onSnapshot(collection(fs, "plans"), s => { plans = s.docs.map(normP); if (page === "plan") { const ta = document.activeElement; if (ta && ta.id === "tcIn") return; renderPlan(); } }, () => { }));
    unsubs.push(onSnapshot(collection(fs, "grades"), s => { grades = {}; s.docs.forEach(d => { if (okTerm(d.id)) grades[d.id] = normGrade(d.data()); }); if (page === "plan" && pTab === "grade") renderGrades(); }, () => { }));
    unsubs.push(onSnapshot(collection(fs, "admins"), s => { admins = s.docs.map(d => { const x = d.data() || {}; return { email: d.id, name: str(x.name, 20), role: RL[x.role] ? x.role : "ta" }; }); if (page === "plan" && pTab === "adm") renderAdmins(); }, () => { }));
    unsubs.push(onSnapshot(collection(fs, "students"), s => { allStudents = s.docs.map(d => { const x = d.data() || {}; return { sid: str(x.sid, 20), name: str(x.name, 20), cls: str(x.cls, 20), seat: str(x.seat, 6), av: cleanAv(x.av), out: x.out === true, terms: sTerms(x), done: x.done || {}, log: Array.isArray(x.log) ? x.log : [], updatedAt: +x.updatedAt || 0 }; }); applyTerm(); renderRecords(); if (page === "plan" && pTab === "prog") renderMatrix(); if (page === "plan" && pTab === "grade") renderGrades(); }));
    unsubs.push(onSnapshot(collection(fs, "presence"), s => { presence = s.docs.map(d => { const x = d.data() || {}; return { sid: str(x.sid, 20), name: str(x.name, 20), stage: +x.stage || 0, at: +x.at || 0 }; }); if (page === "class") renderRoster(); }));
  }
  unsubs.push(onSnapshot(collection(fs, "matches"), s => { matches = s.docs.map(d => { const x = d.data() || {}, num = (v, mx) => Math.max(0, Math.min(mx, Math.round(+v) || 0)); return { id: d.id, act: str(x.act, 40), sid: str(x.sid, 20), nick: str(x.nick, 20), n: num(x.n, 20), miss: num(x.miss, 9999), ms: num(x.ms, 36e5), tries: num(x.tries, 999), h: Array.isArray(x.h) ? x.h.slice(-50).filter(y => y && typeof y === "object").map(y => ({ miss: num(y.miss, 9999), ms: num(y.ms, 36e5), at: num(y.at, 9e15) })) : [] }; }); renderMatch(); }, () => { }));
  unsubs.push(onSnapshot(collection(fs, "clouds"), s => { clouds = s.docs.map(d => { const x = d.data() || {}; return { id: d.id, act: str(x.act, 40), sid: str(x.sid, 20), words: Array.isArray(x.words) ? x.words.filter(w => typeof w === "string").map(normW).filter(Boolean).slice(0, 3) : [] }; }); renderCloud(); }, () => { }));
  if (role === "student") unsubs.push(onSnapshot(doc(fs, "gidOf", sid), s => { myG = s.exists() && okId(s.data().g) ? s.data().g : null; if (page === "hall") renderHall(); }, () => { }));
  if (role === "teacher") { unsubs.push(onSnapshot(collection(fs, "gmap"), s => { gOfSid = {}; sidOfG = {}; s.docs.forEach(d => { const x = str(d.data().sid, 20); gOfSid[x] = d.id; sidOfG[d.id] = x; }); if (page === "hall") renderHall(); }, () => { })); migrateHall().then(anonComments); }
  const onCA = s => { cAuth = {}; s.docs.forEach(d => { const x = d.data() || {}; cAuth[d.id] = { by: str(x.by, 128), sid: str(x.sid, 20), name: str(x.name, 20) }; }); if (page === "hall") { renderBooth(); if (wMode && WG) renderHall(); } };
  if (role === "teacher") unsubs.push(onSnapshot(collection(fs, "gcauthors"), onCA, () => { }));
  if (role === "student") unsubs.push(onSnapshot(query(collection(fs, "gcauthors"), where("by", "==", authUser.uid)), onCA, () => { }));
}

async function resolveRole(u) {
  rtLeave(); authUser = u; me = null; cAuth = {}; students = []; allStudents = []; presence = []; viewTerm = null; myG = null; gOfSid = {}; sidOfG = {};
  if (!u) { role = null; sid = null; joined = new Set(); joinedReady = false; clearSubs(); setConn(false, "尚未登入"); render(); return; }
  const email = (u.email || "").toLowerCase(); staffRole = null; plans = []; lessons = []; allLessons = []; grades = {}; gDraft = null;
  if (TEACHER_EMAILS.map(x => x.toLowerCase()).includes(email)) staffRole = "owner";
  else if (email && !email.endsWith("@" + STUDENT_DOMAIN)) { try { const a = await getDoc(doc(fs, "admins", email)); if (a.exists() && RL[a.data().role]) staffRole = a.data().role; } catch (e) { } }
  joined = new Set(); joinedReady = false; if (staffRole) {
    role = "teacher"; sid = null; if (wantTeacher) { try { location.hash = "class"; } catch (e) { } wantTeacher = false; }
    if (page === "login") go("map");
    seedCities(); subscribe(); render(); return;
  }
  let link = null;
  try { const s = await getDoc(doc(fs, "links", u.uid)); if (s.exists()) link = s.data(); } catch (e) { }
  if (link && /^[a-z0-9]{1,20}$/.test(link.sid || "")) {
    const s0 = link.sid, mine = await loadJoined(cid, s0); if (auth.currentUser !== u) return;
    role = "student"; sid = s0; if (mine) joined.add(cid);
    if (wantTeacher) { try { location.hash = "class"; } catch (e) { } wantTeacher = false; }
    if (page === "login") go("map");
    if (mine) { await syncProfile(); subscribe(); } else { clearSubs(); setConn(true, "已登入"); }
    render(); checkJoined(); return;
  }
  role = "pending"; sid = null; clearSubs(); setConn(false, "尚未完成學號綁定");
  const pw = email.endsWith("@" + STUDENT_DOMAIN);
  $("pfSid").value = pw ? email.slice(0, -(STUDENT_DOMAIN.length + 1)) : ""; $("pfSid").readOnly = pw;
  if (!$("pfName").value && u.displayName) $("pfName").value = str(u.displayName, 20);
  render();
}

startCountry();
route();
startHall();
if (auth) {
  setConn(false, "連線中…");
  onAuthStateChanged(auth, u => { if (!registering) resolveRole(u); });
} else { setConn(false, "尚未設定 Firebase"); }
