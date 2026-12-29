/* ---------- 課程國家：地圖與城市的畫法 ----------
   一個國家 = 一座島；一門課程 = 一座城市。這個檔案只負責畫圖，資料和按鈕行為在 app.js。
   底圖是 img/map/island.webp，每種地標是一張透明圖 img/map/{地標}.webp，所以城市可以任意開關、搬動。 */
const O = "#1d3557", W = 1112, H = 706;
export const MAP = { w: W, h: H };
/* 10 塊建地：x、y 是城市地面的中心，k 是城市大小，up 是走路時接往的建地，via 是走過去會經過的點（從這裡往 up 走） */
export const SLOTS = [
  { x: 283, y: 317, k: 1, up: 1, via: [[300, 368], [385, 352], [443, 338], [490, 358]] },
  { x: 610, y: 341, k: 1, up: -1, via: [] },
  { x: 895, y: 350, k: 1, up: 1, via: [[850, 396], [772, 392], [690, 380]] },
  { x: 712, y: 150, k: .62, up: 1, via: [[655, 190], [752, 240], [752, 310], [735, 370]] },
  { x: 640, y: 562, k: .66, up: 1, via: [[560, 570], [530, 480], [530, 392]] },
  { x: 425, y: 212, k: .6, up: 0, via: [[400, 235], [425, 320], [400, 352]] },
  { x: 868, y: 186, k: .6, up: 2, via: [[800, 205], [775, 290], [772, 380]] },
  { x: 212, y: 486, k: .64, up: 0, via: [[215, 440], [260, 380]] },
  { x: 1022, y: 432, k: .58, up: 2, via: [[985, 452], [950, 398]] },
  { x: 432, y: 556, k: .64, up: 4, via: [[500, 572]] }
];
export const SLOT_ORDER = [1, 2, 0, 3, 4, 8, 7, 5, 6, 9]; // 建城的先後順序：從首都往外擴
export const MARKS = { pen: "城堡（設計、插畫）", doc: "辦公大樓（Office、文書）", film: "片場（影片、動畫）", gate: "古城門（歷史、社會）", talk: "紅磚厝（台語、語言）", cam: "相機館（攝影、影像）", code: "機器人塔（程式、科技）", book: "圖書館（語文、閱讀）", music: "音樂廳（音樂、表演）", star: "天文台（自然、數學）", shop: "市集（商業、生活）" };
/* 每張地標圖的大小，以及城市地面中心在圖上的位置（地圖座標） */
const SPR = { film: [280, 205, 143, 142], pen: [272, 215, 134, 166], doc: [264, 185, 131, 145] }, SPR0 = [276, 210, 138, 176];
const BASE = new URL(".", import.meta.url).pathname;
const src = m => `${BASE}img/map/${MARKS[m] ? m : "pen"}.webp`;
export const cityIcon = mark => `<img class="cyi" src="${src(mark)}" alt="" draggable="false" loading="lazy">`;
/* 走路路線：a 城到 b 城要經過的點 */
export function roadPoints(a, b) {
  const up = i => { const l = [i]; while (SLOTS[l[l.length - 1]].up >= 0) l.push(SLOTS[l[l.length - 1]].up); return l; };
  const A = up(a), B = up(b), meet = A.find(x => B.includes(x));
  return A.slice(0, A.indexOf(meet)).flatMap(i => SLOTS[i].via).concat(B.slice(0, B.indexOf(meet)).reverse().flatMap(i => SLOTS[i].via.slice().reverse()));
}
/* 角色站的位置：城市左前方 */
export const standAt = i => { const s = SLOTS[i]; return [s.x - 122 * s.k, s.y + 46 * s.k]; };
const textW = (t, big, small) => [...t].reduce((n, ch) => n + (ch.charCodeAt(0) > 255 ? big : small), 0);
/* 整張地圖。cities：[{ id, slot, name, city, mark, tag, dim, label }]；lots：老師可以建城的空地 */
export function mapSvg({ cities, lots = [], me = "", esc }) {
  const byY = cities.slice().sort((a, b) => SLOTS[a.slot].y - SLOTS[b.slot].y);
  const town = c => { const s = SLOTS[c.slot], [w, h, ox, oy] = SPR[c.mark] || SPR0; return `<g class="ctown"><image href="${src(c.mark)}" x="${(-ox * s.k).toFixed(1)}" y="${(-oy * s.k).toFixed(1)}" width="${(w * s.k).toFixed(1)}" height="${(h * s.k).toFixed(1)}"/></g>`; };
  const plate = c => {
    const big = SLOTS[c.slot].k === 1, f = big ? 23 : 19, g = big ? 16 : 14, h = big ? 62 : 51, w = Math.max(big ? 126 : 96, textW(c.city, f, f * .6) + 30, textW(c.name, g, g * .58) + 28), y = big ? 38 : 24;
    return `<g transform="translate(0 ${y})"><rect class="cplate" x="${-w / 2}" y="0" width="${w}" height="${h}" rx="${big ? 15 : 12}" fill="${O}" stroke="#fffdf5" stroke-width="3"/><text x="0" y="${big ? 28 : 22.5}" text-anchor="middle" font-size="${f}" font-weight="900" fill="#fff">${esc(c.city)}</text><text x="0" y="${big ? 49 : 40.5}" text-anchor="middle" font-size="${g}" font-weight="500" fill="#e6f3fa">${esc(c.name)}</text>
      ${c.tag ? `<g transform="translate(${w / 2 - 8} -5)"><rect x="-31" y="-13" width="62" height="25" rx="12.5" fill="${c.tag[1]}" stroke="#fffdf5" stroke-width="2.5"/><text x="0" y="5" text-anchor="middle" font-size="14.5" font-weight="700" fill="${O}">${esc(c.tag[0])}</text></g>` : ""}</g>`;
  };
  return `<svg class="cmap" id="cSvg" viewBox="0 0 ${W} ${H}" role="group" aria-label="課程國家地圖">
    <image href="${BASE}img/map/island.webp" width="${W}" height="${H}"/>
    ${lots.map(i => `<g class="clot" tabindex="0" role="button" data-lot="${i}" aria-label="在這塊空地建立新城市" transform="translate(${SLOTS[i].x} ${SLOTS[i].y})"><ellipse cx="0" cy="0" rx="58" ry="20" fill="#f8eccb" fill-opacity=".8" stroke="${O}" stroke-width="2.5" stroke-dasharray="7 7"/><path d="M0 2 V-30" stroke="#8a5a3c" stroke-width="6" stroke-linecap="round"/><rect x="-39" y="-57" width="78" height="30" rx="7" fill="#fffdf5" stroke="${O}" stroke-width="2.5"/><text x="0" y="-36" text-anchor="middle" font-size="17" font-weight="700" fill="${O}">＋ 建城</text></g>`).join("")}
    ${byY.map(c => `<g class="ccity${c.dim ? " dim" : ""}" tabindex="0" role="button" data-city="${esc(c.id)}" aria-label="${esc(c.label)}" transform="translate(${SLOTS[c.slot].x} ${SLOTS[c.slot].y})">${town(c)}${plate(c)}</g>`).join("")}
    <g id="cMe" class="cme">${me}</g>
  </svg>`;
}
