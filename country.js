/* ---------- 課程國家：地圖與城市的畫法 ----------
   一個國家 = 一座島；一門課程 = 一座城市。這個檔案只負責畫圖，資料和按鈕行為在 app.js。 */
const O = "#0b3047", W = 1200, H = 780;
export const MAP = { w: W, h: H };
/* 12 塊建地：x、y 是城市地面的中心，up 是道路接往的上一塊建地（6 號是首都） */
export const SLOTS = [
  { x: 270, y: 252, up: 5 }, { x: 468, y: 208, up: 6 }, { x: 706, y: 214, up: 6 }, { x: 932, y: 262, up: 7 },
  { x: 186, y: 428, up: 5 }, { x: 402, y: 400, up: 6 }, { x: 612, y: 412, up: -1 }, { x: 822, y: 424, up: 6 }, { x: 1026, y: 440, up: 7 },
  { x: 316, y: 604, up: 5 }, { x: 542, y: 622, up: 6 }, { x: 776, y: 616, up: 6 }
];
export const SLOT_ORDER = [6, 5, 7, 2, 10, 1, 11, 0, 3, 9, 8, 4]; // 建城的先後順序：從首都往外擴
export const ROOFS = { teal: "#18b7be", coral: "#f0705f", gold: "#f2b63c", violet: "#8b6fd6", leaf: "#4fa36b", pink: "#ea7fa8" };
export const ROOF_NAMES = { teal: "海藍", coral: "珊瑚", gold: "金黃", violet: "紫藤", leaf: "森綠", pink: "櫻粉" };
export const MARKS = { pen: "鋼筆塔（設計、插畫）", doc: "文件大樓（Office、文書）", cam: "相機館（攝影、影像）", film: "劇場（影片、動畫）", code: "機器人塔（程式、科技）", book: "圖書館（語文、閱讀）", gate: "古城門（歷史、社會）", talk: "紅磚厝（台語、語言）", music: "音樂廳（音樂、表演）", star: "天文台（自然、數學）", shop: "市集（商業、生活）" };

const st = (w = 3) => `stroke="${O}" stroke-width="${w}" stroke-linejoin="round" stroke-linecap="round"`;
const rect = (x, y, w, h, f, r = 0, s = 3) => `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${r}" fill="${f}" ${st(s)}/>`;
const path = (d, f, s = 3) => `<path d="${d}" fill="${f}" ${st(s)}/>`;
const circ = (x, y, r, f, s = 3) => `<circle cx="${x}" cy="${y}" r="${r}" fill="${f}" ${st(s)}/>`;
const house = (x, y, w, h, roof, wall = "#fff8e9") => rect(x, y - h, w, h, wall, 1, 2.5)
  + path(`M${x - 5} ${y - h} L${x + w / 2} ${y - h - w * .55} L${x + w + 5} ${y - h}Z`, roof, 2.5)
  + rect(x + w / 2 - 4, y - 13, 8, 13, "#8a5a3c", 1, 2);
const tree = (x, y, s = 1, c = "#5fae6e") => `<g transform="translate(${x} ${y}) scale(${s})"><path d="M0 0 V-12" ${st(4)}/>${circ(0, -22, 13, c, 2.5)}<circle cx="-4" cy="-26" r="4" fill="#fff" opacity=".35"/></g>`;
const pine = (x, y, s = 1) => `<g transform="translate(${x} ${y}) scale(${s})"><path d="M0 0 V-8" ${st(4)}/>${path("M-13 -7 L0 -26 L13 -7Z", "#3f8f68", 2.5)}${path("M-10 -20 L0 -38 L10 -20Z", "#4ea377", 2.5)}</g>`;

/* 地標：以 (0,0) 為地面中心，c 是屋頂顏色 */
const LAND = {
  gate: c => rect(-46, -44, 92, 44, "#d9b48a", 1) + `<path d="M-46 -30 H-20 M20 -30 H46 M-46 -15 H-20 M20 -15 H46 M-34 -44 V-30 M34 -44 V-30 M-28 -15 V0 M28 -15 V0" fill="none" ${st(1.8)}/>` + path("M-17 0 V-20 Q-17 -36 0 -36 Q17 -36 17 -20 V0Z", "#5b3a2a") + [-46, -28, -10, 8, 28].map(x => rect(x, -53, 16, 10, "#d9b48a", 1, 2.5)).join("") + rect(-27, -76, 54, 24, "#c8463a", 1) + [-15, 0, 15].map(x => `<path d="M${x} -76 V-53" ${st(2)}/>`).join("") + path("M-50 -74 Q-34 -78 -24 -95 H24 Q34 -78 50 -74 Q44 -70 36 -70 H-36 Q-44 -70 -50 -74Z", c) + path("M-32 -93 Q-20 -98 -14 -110 H14 Q20 -98 32 -93 Z", c),
  talk: c => rect(-44, -42, 88, 42, "#cf6a4c", 1) + `<path d="M-44 -28 H-14 M14 -28 H44 M-44 -14 H-14 M14 -14 H44" fill="none" stroke="#a84a33" stroke-width="2"/>` + rect(-37, -31, 17, 15, "#9fe0e2", 1, 2.5) + rect(20, -31, 17, 15, "#9fe0e2", 1, 2.5) + rect(-11, -29, 22, 29, "#8a5a3c", 1) + `<path d="M0 -29 V0" ${st(2)}/>` + path("M-54 -40 Q-48 -50 -50 -60 Q-26 -52 0 -52 Q26 -52 50 -60 Q48 -50 54 -40 Q26 -44 0 -44 Q-26 -44 -54 -40Z", c) + path("M-32 -114 H32 Q42 -114 42 -104 V-80 Q42 -70 32 -70 H8 L-4 -57 L-6 -70 H-32 Q-42 -70 -42 -80 V-104 Q-42 -114 -32 -114Z", "#fffdf5") + `<text x="0" y="-84" text-anchor="middle" font-size="23" font-weight="900" fill="${O}">台語</text>`,
  doc: c => rect(-46, -52, 30, 52, "#fff8e9", 2) + rect(-46, -60, 30, 10, "#4fa36b", 2) + `<path d="M-41 -40 h20 M-41 -29 h20 M-41 -18 h20 M-31 -44 V-12" fill="none" ${st(2)}/>` + rect(17, -46, 30, 46, "#fff8e9", 2) + rect(17, -54, 30, 10, "#f0705f", 2) + rect(23, -20, 5, 11, "#f2b63c", 0, 2) + rect(30, -28, 5, 19, "#18b7be", 0, 2) + rect(37, -36, 5, 27, "#f0705f", 0, 2) + path("M-25 0 V-104 H9 L25 -88 V0Z", "#fffdf5") + path("M9 -104 V-88 H25Z", c) + `<path d="M-15 -84 H2 M-15 -72 H15 M-15 -60 H15 M-15 -48 H15 M-15 -36 H6" fill="none" stroke="${c}" stroke-width="5" stroke-linecap="round"/>` + rect(-8, -20, 16, 20, "#8a5a3c", 2),
  pen: c => rect(-17, -62, 34, 62, "#fff8e9", 2) + rect(-22, -70, 44, 11, c, 3) + path("M-18 -70 L-9 -96 L0 -122 L9 -96 L18 -70Z", "#f7d774") + `<path d="M0 -121 V-92" ${st(2.5)}/>` + circ(0, -88, 4.5, O, 0) + rect(-7, -20, 14, 20, "#8a5a3c", 7) + rect(-7, -48, 14, 14, "#9fe0e2", 7, 2.5),
  cam: c => rect(-40, -58, 80, 58, "#fff8e9", 6) + rect(-40, -58, 80, 17, c, 6) + rect(-15, -73, 30, 15, c, 4) + rect(22, -66, 12, 8, "#f7d774", 2, 2.5) + circ(0, -30, 21, "#31576c") + circ(0, -30, 12, "#9fe0e2") + `<circle cx="-4" cy="-35" r="4" fill="#fff"/>`,
  film: c => rect(-40, -56, 80, 56, "#31576c", 4) + rect(-30, -46, 60, 34, "#fffdf5", 2, 2.5) + path("M-7 -40 L11 -29 L-7 -18Z", c, 2.5) + `<g transform="rotate(-9 -40 -58)">${rect(-42, -73, 84, 15, "#fffdf5", 2)}${[-32, -10, 12].map(x => `<path d="M${x} -58 L${x + 9} -73 h10 L${x + 10} -58Z" fill="${O}"/>`).join("")}</g>` + rect(-8, -11, 16, 11, "#8a5a3c", 1, 2),
  code: c => rect(-30, -44, 60, 44, "#fff8e9", 6) + rect(-24, -92, 48, 44, c, 10) + `<path d="M0 -92 V-106" ${st(3)}/>` + circ(0, -110, 5.5, "#f7d774") + rect(-17, -82, 34, 21, "#0b3047", 6, 0) + `<circle cx="-7" cy="-72" r="4" fill="#9ff3e6"/><circle cx="7" cy="-72" r="4" fill="#9ff3e6"/>` + `<path d="M-12 -31 L-20 -24 L-12 -17 M12 -31 L20 -24 L12 -17 M4 -34 L-4 -14" fill="none" ${st(3)}/>` + rect(-36, -38, 8, 22, c, 4, 2.5) + rect(28, -38, 8, 22, c, 4, 2.5),
  book: c => rect(-42, -10, 84, 10, "#f0dfb8", 1) + [-34, -13, 8, 25].map(x => rect(x, -48, 9, 38, "#fff8e9", 1, 2.5)).join("") + rect(-42, -56, 84, 9, "#f0dfb8", 1) + path("M0 -66 Q-22 -84 -46 -70 V-94 Q-22 -106 0 -90 Q22 -106 46 -94 V-70 Q22 -84 0 -66Z", "#fffdf5") + path("M0 -66 Q-22 -84 -46 -70 V-64 Q-22 -78 0 -58 Q22 -78 46 -64 V-70 Q22 -84 0 -66Z", c) + `<path d="M0 -90 V-66 M-34 -88 Q-22 -92 -10 -84 M34 -88 Q22 -92 10 -84" fill="none" ${st(2)}/>`,
  music: c => path("M-46 0 V-34 Q-46 -82 0 -82 Q46 -82 46 -34 V0Z", c) + path("M-32 0 V-30 Q-32 -66 0 -66 Q32 -66 32 -30 V0Z", "#fff8e9") + path("M-20 0 V-26 Q-20 -50 0 -50 Q20 -50 20 -26 V0Z", "#5b2f3d") + `<path d="M-6 -12 V-34 L10 -38 V-16" fill="none" stroke="#f7d774" stroke-width="3.5"/><circle cx="-9" cy="-12" r="4.5" fill="#f7d774"/><circle cx="7" cy="-16" r="4.5" fill="#f7d774"/>` + rect(-50, -5, 100, 7, "#f0dfb8", 2, 2.5),
  star: c => rect(-32, -42, 64, 42, "#fff8e9", 3) + path("M-38 -42 Q-38 -88 0 -88 Q38 -88 38 -42Z", c) + path("M-6 -86 Q-3 -62 -6 -42 H10 Q12 -66 6 -88Z", "#0b3047", 2) + `<g transform="rotate(38 2 -66)">${rect(-7, -112, 14, 46, "#f7d774", 2)}${rect(-9, -118, 18, 9, "#fffdf5", 2)}</g>` + rect(-7, -20, 14, 20, "#8a5a3c", 7) + rect(-25, -30, 11, 12, "#9fe0e2", 2, 2.5) + rect(14, -30, 11, 12, "#9fe0e2", 2, 2.5),
  shop: c => rect(-42, -46, 84, 46, "#fff8e9", 2) + rect(-33, -28, 26, 18, "#9fe0e2", 2, 2.5) + rect(7, -28, 18, 28, "#8a5a3c", 2, 2.5) + [0, 1, 2, 3, 4, 5].map(i => path(`M${-48 + i * 16} -62 H${-32 + i * 16} V-44 Q${-40 + i * 16} -33 ${-48 + i * 16} -44Z`, i % 2 ? "#fffdf5" : c, 2.5)).join("") + rect(-26, -84, 52, 20, "#f7d774", 4) + `<path d="M-15 -74 h30" ${st(3)}/>`
};
export function cityArt(mark, roof) {
  const c = ROOFS[roof] || ROOFS.teal, L = LAND[mark] || LAND.pen;
  return `<ellipse cx="0" cy="3" rx="86" ry="26" fill="#e9d9a6" ${st(3)}/><ellipse cx="0" cy="0" rx="74" ry="19" fill="#f8eccb"/>`
    + tree(-70, -4, .8) + house(-68, -4, 26, 22, c) + house(42, -6, 26, 24, c) + tree(72, -2, .75, "#7cc079")
    + L(c) + house(-52, 14, 22, 17, "#fffdf5", c) + house(34, 14, 22, 17, "#fffdf5", c) + tree(-22, 18, .5, "#7cc079") + tree(24, 19, .5);
}
export const cityIcon = (mark, roof) => `<svg viewBox="-92 -128 184 162" aria-hidden="true">${cityArt(mark, roof)}</svg>`;

/* 道路：從每座城市沿著 up 一路接回首都 */
const mid = (a, b) => { const mx = (a.x + b.x) / 2, my = (a.y + b.y) / 2, dx = b.x - a.x, dy = b.y - a.y, k = a.x < b.x ? .12 : -.12; return `${(mx - dy * k).toFixed(0)} ${(my + dx * k).toFixed(0)}`; };
export function roadD(i) { const a = SLOTS[i], b = SLOTS[a.up]; return b ? `M${a.x} ${a.y} Q${mid(a, b)} ${b.x} ${b.y}` : ""; }
/* 走路路線：a 城到 b 城要經過的路段 [{ i, rev }]，rev 表示從首都往外走 */
export function roadRoute(a, b) {
  const up = i => { const l = [i]; while (SLOTS[l[l.length - 1]].up >= 0) l.push(SLOTS[l[l.length - 1]].up); return l; };
  const A = up(a), B = up(b), meet = A.find(x => B.includes(x));
  return A.slice(0, A.indexOf(meet)).map(i => ({ i, rev: false })).concat(B.slice(0, B.indexOf(meet)).reverse().map(i => ({ i, rev: true })));
}
const LANDP = "M150 330 C120 240 190 170 290 150 C360 100 450 92 540 112 C640 74 760 88 830 126 C940 120 1040 170 1066 262 C1140 320 1160 430 1108 500 C1090 590 990 640 900 660 C820 724 700 722 610 706 C500 742 360 734 290 688 C190 672 120 590 116 510 C70 450 90 370 150 330Z";
const mount = (x, y, s) => `<g transform="translate(${x} ${y}) scale(${s})">${path("M-46 0 L-6 -62 L12 -38 L22 -50 L56 0Z", "#8fb3a8")}${path("M-6 -62 L-20 -41 L-9 -45 L-2 -36 L6 -46 L12 -38Z", "#fffdf5", 2.5)}</g>`;
const cloud = (x, y, s, k) => `<g class="ccl ${k}"><g transform="translate(${x} ${y}) scale(${s})" fill="#fff" opacity=".9"><ellipse cx="0" cy="0" rx="46" ry="16"/><circle cx="-14" cy="-12" r="17"/><circle cx="13" cy="-15" r="21"/></g></g>`;
/* 整張地圖。cities：[{ id, slot, name, city, mark, roof, tag, dim, label }]；lots：老師可以建城的空地 */
export function mapSvg({ cities, lots = [], me = "", esc }) {
  const used = new Set(); cities.forEach(c => { let i = c.slot; while (SLOTS[i].up >= 0) { used.add(i); i = SLOTS[i].up; } });
  const roads = [...used].map(roadD), free = SLOTS.map((_, i) => i).filter(i => !cities.some(c => c.slot === i));
  const wave = [[70, 120], [1090, 130], [60, 640], [1120, 660], [560, 760], [330, 60], [900, 60], [30, 400], [1170, 330]].map(([x, y]) => `<path d="M${x - 22} ${y} q11 -10 22 0 q11 10 22 0" fill="none" stroke="#fff" stroke-width="4" stroke-linecap="round" opacity=".7"/>`).join("");
  const meadow = i => { const { x, y } = SLOTS[i]; return i % 3 === 0 ? pine(x - 34, y + 4) + pine(x - 6, y - 12, 1.15) + pine(x + 24, y + 6, .9) : i % 3 === 1 ? tree(x - 26, y) + tree(x + 6, y - 14, 1.15, "#7cc079") + tree(x + 34, y + 4, .9) : tree(x - 20, y + 2, .9) + pine(x + 14, y - 8) + tree(x + 44, y + 4, .75, "#7cc079"); };
  return `<svg class="cmap" id="cSvg" viewBox="0 0 ${W} ${H}" role="group" aria-label="課程國家地圖">
    <rect width="${W}" height="${H}" fill="#7fd3d6"/>${wave}
    <path d="${LANDP}" fill="none" stroke="#a9e6e5" stroke-width="64" stroke-linejoin="round"/><path d="${LANDP}" fill="none" stroke="#d3f5f0" stroke-width="34" stroke-linejoin="round"/>
    <path d="${LANDP}" fill="#f7e6b5" stroke="${O}" stroke-width="5"/><path d="${LANDP}" fill="#c3df9a" transform="translate(${W / 2} ${H / 2 + 14}) scale(.955) translate(${-W / 2} ${-H / 2 - 14})"/>
    <g fill="#b2d487"><ellipse cx="300" cy="330" rx="110" ry="34"/><ellipse cx="900" cy="340" rx="120" ry="34"/><ellipse cx="660" cy="520" rx="150" ry="34"/><ellipse cx="430" cy="680" rx="100" ry="20"/></g>
    ${mount(360, 172, .8)}${mount(588, 158, .95)}${mount(812, 172, .85)}
    <path d="M588 160 C566 250 520 262 508 320 C496 400 494 470 446 512 C420 560 430 640 424 716" fill="none" stroke="${O}" stroke-width="21" stroke-linecap="round"/><path d="M588 160 C566 250 520 262 508 320 C496 400 494 470 446 512 C420 560 430 640 424 716" fill="none" stroke="#7fd3d6" stroke-width="15" stroke-linecap="round"/>
    <g fill="none" stroke-linecap="round">${roads.map(d => `<path d="${d}" stroke="#a88a52" stroke-width="20"/>`).join("")}${roads.map(d => `<path d="${d}" stroke="#f8eccb" stroke-width="14"/>`).join("")}${roads.map(d => `<path d="${d}" stroke="#cfb67c" stroke-width="2.5" stroke-dasharray="2 13"/>`).join("")}</g>
    ${pine(140, 540)}${pine(168, 556, .9)}${tree(1080, 540)}${tree(1052, 560, .85, "#7cc079")}${pine(236, 330, .8)}${tree(930, 560, .9)}${pine(650, 296, .75)}${tree(690, 680, .8)}
    <g transform="translate(1092 330)">${path("M-11 0 L-7 -56 H7 L11 0Z", "#fffdf5")}${path("M-9 -26 L-8 -40 H8 L9 -26Z", "#f0705f", 2.5)}${rect(-9, -70, 18, 14, "#f7d774", 2)}${path("M-12 -70 L0 -84 L12 -70Z", "#f0705f")}</g>
    <g class="cboat"><g transform="translate(92 214)">${path("M-24 0 H24 L15 13 H-15Z", "#c98a56")}${path("M-2 -4 V-42 L22 -4Z", "#fffdf5")}${path("M-6 -4 V-34 L-20 -4Z", "#18b7be")}</g></g>
    ${free.filter(i => !lots.includes(i)).map(meadow).join("")}
    ${lots.map(i => `<g class="clot" tabindex="0" role="button" data-lot="${i}" aria-label="在這塊空地建立新城市" transform="translate(${SLOTS[i].x} ${SLOTS[i].y})"><ellipse cx="0" cy="0" rx="58" ry="20" fill="#d8eab6" stroke="${O}" stroke-width="2.5" stroke-dasharray="7 7"/><path d="M0 0 V-30" ${st(4)}/><rect x="-37" y="-54" width="74" height="27" rx="5" fill="#fffdf5" ${st(2.5)}/><text x="0" y="-35" text-anchor="middle" font-size="16" font-weight="700" fill="${O}">＋ 建城</text></g>`).join("")}
    ${cities.slice().sort((a, b) => SLOTS[a.slot].y - SLOTS[b.slot].y).map(c => { const s = SLOTS[c.slot], w = Math.max(96, [...c.city].reduce((n, ch) => n + (ch.charCodeAt(0) > 255 ? 20 : 11), 28), [...c.name].reduce((n, ch) => n + (ch.charCodeAt(0) > 255 ? 14.5 : 8), 28)); return `<g class="ccity${c.dim ? " dim" : ""}" tabindex="0" role="button" data-city="${esc(c.id)}" aria-label="${esc(c.label)}" transform="translate(${s.x} ${s.y})"><rect x="-90" y="-122" width="180" height="198" fill="transparent"/><g class="ctown">${cityArt(c.mark, c.roof)}</g>
      <g transform="translate(0 28)"><rect class="cplate" x="${-w / 2}" y="0" width="${w}" height="45" rx="9" fill="${O}" stroke="#fffdf5" stroke-width="2.5"/><text x="0" y="20" text-anchor="middle" font-size="19" font-weight="900" fill="#fffdf5">${esc(c.city)}</text><text x="0" y="37" text-anchor="middle" font-size="13.5" fill="#bfeef0">${esc(c.name)}</text></g>
      ${c.tag ? `<g transform="translate(66 -104)"><rect x="-32" y="-14" width="64" height="25" rx="12.5" fill="${c.tag[1]}" ${st(2.5)}/><text x="0" y="4" text-anchor="middle" font-size="14" font-weight="700" fill="${O}">${esc(c.tag[0])}</text></g>` : ""}</g>`; }).join("")}
    <g id="cMe" class="cme">${me}</g>${cloud(180, 60, 1, "a")}${cloud(1010, 96, .8, "b")}${cloud(700, 748, .7, "a")}
  </svg>`;
}
