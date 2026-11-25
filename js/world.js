// TEHRAN 1405 – Stadtgenerator: Straßennetz, Viertel, Wahrzeichen, Kollisionsraster, Minimap
import { THREE, G, GeoB, C, M4, rng, hash, clamp, pick } from './core.js';

export const N = 16;
export const W = { xs: [], zs: [], wx: [], wz: [], blocks: [], bg: [], buildings: [], trees: [], glows: [], lights: [], signs: [], poi: {}, sx: 0, sz: 0, merged: [], map: null, mapS: 0.5, mapO: 60 };
const R = rng(14051405);
export const AVX = [0, 3, 8, 12, 16], AVZ = [0, 4, 9, 13, 16];
export const STREET_X = { 0: 'Yadegar-Autobahn', 3: 'Chamran-Autobahn', 8: 'Valiasr-Straße', 12: 'Shariati-Straße', 16: 'Basij-Autobahn' };
export const STREET_Z = { 0: 'Niavaran-Straße', 4: 'Hemmat-Autobahn', 9: 'Enghelab-Straße', 13: 'Molavi-Straße', 16: 'Besat-Autobahn' };
const DIST = [['Saadat Abad', 'Tajrish', 'Niavaran'], ['Ekbatan', 'Vanak', 'Tehranpars'], ['Azadi', 'Enghelab', 'Piroozi'], ['Rah-Ahan', 'Bazaar', 'Shush']];
const STYLE = [['lux', 'lux', 'lux'], ['slab', 'office', 'mid'], ['mid', 'office', 'mid'], ['low', 'low', 'low']];
const MERGED = { '1,9': 'azadi', '0,6': 'stadium', '6,7': 'laleh', '8,13': 'bazaar', '5,4': 'mellat', '0,2': 'lake' };
const SPECIAL = { '2,5': 'milad', '7,9': 'theater', '5,8': 'uni', '7,13': 'golestan', '3,14': 'station', '8,1': 'tajrish', '13,1': 'niavaran', '10,6': 'hospital', '6,11': 'police', '12,14': 'garage', '13,10': 'park', '3,12': 'park', '11,3': 'park', '14,7': 'park', '4,1': 'park', '10,11': 'park' };
const PAL = {
  lux: [0xf1ede4, 0xe6dfd0, 0xd9d4cc, 0xc9d3d8, 0xbfc9c4, 0xf5f2ea, 0xdccfb8],
  office: [0xb7bcc2, 0x9aa3ad, 0xcfc6b4, 0x8695a3, 0xd8d2c6, 0xa9b4b0, 0x7d8791, 0xc2b8a3],
  mid: [0xd9cdb4, 0xcbbf9f, 0xe3d9c3, 0xc7b299, 0xb8a58a, 0xd4c4a8, 0xbdb5a4, 0xc9a98a],
  low: [0xb9794f, 0xc48a5a, 0xd8c39a, 0xcdb38a, 0xa86a45, 0xe0d2b4, 0xbfa27a, 0xb58863],
};
const AWN = [0xc8203a, 0x19b5a5, 0xf2b01e, 0x2b5fa8, 0x2e8b57, 0xe07b28, 0xf4ead2, 0x8e3b8a];
const g = { side: new GeoB(), grass: new GeoB(), plaza: new GeoB(), mark: new GeoB(), misc: new GeoB(), water: new GeoB(), asph: new GeoB(), dirt: new GeoB() };
const WH = [1, 1, 1];
const decals = [];

/* ---------------- Kollisionsraster ---------------- */
const CS = 20, grid = new Map();
function gput(o, x0, z0, x1, z1) { for (let cx = Math.floor(x0 / CS); cx <= Math.floor(x1 / CS); cx++) for (let cz = Math.floor(z0 / CS); cz <= Math.floor(z1 / CS); cz++) { const k = cx * 4096 + cz; let a = grid.get(k); if (!a) grid.set(k, a = []); a.push(o); } }
function addAABB(x0, z0, x1, z1) { gput({ x0, z0, x1, z1 }, x0, z0, x1, z1); }
function addCircle(x, z, r) { gput({ x, z, r, c: 1 }, x - r, z - r, x + r, z + r); }
export function collideCircle(x, z, r, out) {
  let hit = false, nx = 0, nz = 0;
  for (let it = 0; it < 2; it++) {
    const cx0 = Math.floor((x - r) / CS), cx1 = Math.floor((x + r) / CS), cz0 = Math.floor((z - r) / CS), cz1 = Math.floor((z + r) / CS);
    for (let cx = cx0; cx <= cx1; cx++) for (let cz = cz0; cz <= cz1; cz++) {
      const a = grid.get(cx * 4096 + cz); if (!a) continue;
      for (let i = 0; i < a.length; i++) {
        const o = a[i];
        if (o.c) { const dx = x - o.x, dz = z - o.z, rr = r + o.r, d2 = dx * dx + dz * dz; if (d2 < rr * rr) { const d = Math.sqrt(d2) || 0.001; nx = dx / d; nz = dz / d; x = o.x + nx * rr; z = o.z + nz * rr; hit = true; } }
        else {
          const px = clamp(x, o.x0, o.x1), pz = clamp(z, o.z0, o.z1), dx = x - px, dz = z - pz, d2 = dx * dx + dz * dz;
          if (d2 < r * r) {
            if (d2 > 1e-8) { const d = Math.sqrt(d2); nx = dx / d; nz = dz / d; x = px + nx * r; z = pz + nz * r; }
            else { const l = x - o.x0, rt = o.x1 - x, t = z - o.z0, b = o.z1 - z, m = Math.min(l, rt, t, b); if (m === l) { x = o.x0 - r; nx = -1; nz = 0; } else if (m === rt) { x = o.x1 + r; nx = 1; nz = 0; } else if (m === t) { z = o.z0 - r; nx = 0; nz = -1; } else { z = o.z1 + r; nx = 0; nz = 1; } }
            hit = true;
          }
        }
      }
    }
    if (!hit) break;
  }
  out.x = x; out.z = z; out.nx = nx; out.nz = nz; return hit;
}
export function blockedPoint(x, z) {
  const a = grid.get(Math.floor(x / CS) * 4096 + Math.floor(z / CS)); if (!a) return false;
  for (const o of a) { if (o.c) { const dx = x - o.x, dz = z - o.z; if (dx * dx + dz * dz < o.r * o.r) return true; } else if (x > o.x0 && x < o.x1 && z > o.z0 && z < o.z1) return true; }
  return false;
}
export function losClear(x0, z0, x1, z1) { const d = Math.hypot(x1 - x0, z1 - z0), n = Math.ceil(d / 3); for (let i = 1; i < n; i++) { const t = i / n; if (blockedPoint(x0 + (x1 - x0) * t, z0 + (z1 - z0) * t)) return false; } return true; }

/* ---------------- Straßengraph ---------------- */
export function hasH(i, j) { if (i < 0 || i >= N || j < 0 || j > N) return false; for (const m of W.merged) if (j === m.bj + 1 && (i === m.bi || i === m.bi + 1)) return false; return true; }
export function hasV(i, j) { if (j < 0 || j >= N || i < 0 || i > N) return false; for (const m of W.merged) if (i === m.bi + 1 && (j === m.bj || j === m.bj + 1)) return false; return true; }
export function neighbors(i, j) { const r = []; if (hasH(i, j)) r.push([i + 1, j]); if (hasH(i - 1, j)) r.push([i - 1, j]); if (hasV(i, j)) r.push([i, j + 1]); if (hasV(i, j - 1)) r.push([i, j - 1]); return r; }
export const isAv = (a, b) => a[1] === b[1] ? AVZ.includes(a[1]) : AVX.includes(a[0]);
export const LANES_AV = [3.0, 6.6], LANES_ST = [1.9];
export function laneLine(a, b, lane) {
  const dx = Math.sign(b[0] - a[0]), dz = Math.sign(b[1] - a[1]), av = isAv(a, b), o = (av ? LANES_AV : LANES_ST)[av ? lane : 0];
  const ha = (dx ? W.wx[a[0]] : W.wz[a[1]]) / 2 + 1.5, hb = (dx ? W.wx[b[0]] : W.wz[b[1]]) / 2 + 1.5;
  const x0 = W.xs[a[0]] + dx * ha - dz * o, z0 = W.zs[a[1]] + dz * ha + dx * o, x1 = W.xs[b[0]] - dx * hb - dz * o, z1 = W.zs[b[1]] - dz * hb + dx * o;
  return { x0, z0, x1, z1, dx, dz, len: Math.abs(x1 - x0) + Math.abs(z1 - z0), av };
}
function near1(arr, v) { let b = 0, bd = 1e9; for (let i = 0; i <= N; i++) { const d = Math.abs(arr[i] - v); if (d < bd) { bd = d; b = i; } } return b; }
export function nearestNode(x, z) {
  let i = near1(W.xs, x), j = near1(W.zs, z);
  if (neighbors(i, j).length) return [i, j];
  let best = [i, j], bd = 1e9; for (const [a, b] of [[i + 1, j], [i - 1, j], [i, j + 1], [i, j - 1]]) { if (a < 0 || b < 0 || a > N || b > N) continue; const d = Math.hypot(W.xs[a] - x, W.zs[b] - z); if (d < bd && neighbors(a, b).length) { bd = d; best = [a, b]; } }
  return best;
}
/** BFS: nächster Knoten auf dem Weg from -> to */
export function route(from, to) {
  if (from[0] === to[0] && from[1] === to[1]) return to;
  const key = (a) => a[0] * 32 + a[1], prev = new Map([[key(to), null]]), qu = [to];
  while (qu.length) { const c = qu.shift(); for (const n of neighbors(c[0], c[1])) { const k = key(n); if (prev.has(k)) continue; prev.set(k, c); if (n[0] === from[0] && n[1] === from[1]) return c; qu.push(n); } }
  return to;
}
export function blockAt(x, z) { let bi = -1, bj = -1; for (let i = 0; i < N; i++) { if (x >= W.xs[i] && x < W.xs[i + 1]) bi = i; if (z >= W.zs[i] && z < W.zs[i + 1]) bj = i; } return bi < 0 || bj < 0 ? null : W.bg[bi][bj]; }
export function districtAt(x, z) { const b = blockAt(x, z); return b ? b.district : ''; }
/** Punkt an einer Blockseite; off>0 = auf der Fahrbahn, off<0 = auf dem Gehweg */
export function curb(bi, bj, side, t = 0.5, off = 3) {
  const b = W.bg[bi][bj];
  if (side === 'N') return { x: b.x0 + (b.x1 - b.x0) * t, z: b.z0 - off };
  if (side === 'S') return { x: b.x0 + (b.x1 - b.x0) * t, z: b.z1 + off };
  if (side === 'W') return { x: b.x0 - off, z: b.z0 + (b.z1 - b.z0) * t };
  return { x: b.x1 + off, z: b.z0 + (b.z1 - b.z0) * t };
}
export function randomCurb(rf = Math.random) { const bi = 1 + Math.floor(rf() * (N - 2)), bj = 1 + Math.floor(rf() * (N - 2)); const p = curb(bi, bj, 'NSWE'[Math.floor(rf() * 4)], 0.25 + rf() * 0.5, 4.6); p.d = W.bg[bi][bj].district; return p; }

/* ---------------- Bausteine ---------------- */
function addB(x0, z0, x1, z1, h, col, o = {}) {
  const b = { x: (x0 + x1) / 2, z: (z0 + z1) / 2, w: x1 - x0, d: z1 - z0, h, col, seed: R() * 100, shop: o.shop || 0, style: o.style || 0, lit: o.lit ?? 0.4 };
  W.buildings.push(b); addAABB(x0, z0, x1, z1); if (!o.bare) roofProps(b); return b;
}
function tree(x, z, t = 0, s = 1) { W.trees.push({ x, z, t, s: s * (0.85 + R() * 0.3), r: R() }); if (t < 2 && s > 0.7) addCircle(x, z, 0.38); }
function lamp(x, z, nx, nz) {
  const c = C(0x50555c); g.misc.box(x - 0.1, 0, z - 0.1, x + 0.1, 7.2, z + 0.1, c);
  const ex = x + nx * 2.4, ez = z + nz * 2.4; g.misc.box(Math.min(x, ex) - 0.07, 7.05, Math.min(z, ez) - 0.07, Math.max(x, ex) + 0.07, 7.2, Math.max(z, ez) + 0.07, c);
  g.misc.box(ex - 0.28, 6.92, ez - 0.28, ex + 0.28, 7.06, ez + 0.28, C(0xfff2c0)); W.glows.push(ex + nx * 1.2, ez + nz * 1.2);
}
const cyl = (x, y0, z, r, h, col, seg = 14, rTop = r) => g.misc.add(new THREE.CylinderGeometry(rTop, r, h, seg), M4(x, y0 + h / 2, z), col);
const dome = (x, y, z, r, col, sy = 1) => g.misc.add(new THREE.SphereGeometry(r, 10, 4, 0, Math.PI * 2, 0, Math.PI / 2), M4(x, y, z, 1, sy, 1), col);
function frust(bx, bz, bw, bd, tx, tz, tw, td, y0, y1, col, top = col) {
  const a = [bx - bw / 2, bz - bd / 2, bx + bw / 2, bz + bd / 2], t = [tx - tw / 2, tz - td / 2, tx + tw / 2, tz + td / 2], m = g.misc;
  m.q(t[0], y1, t[1], t[0], y1, t[3], t[2], y1, t[3], t[2], y1, t[1], top);
  m.q(a[2], y0, a[3], a[2], y0, a[1], t[2], y1, t[1], t[2], y1, t[3], col); m.q(a[0], y0, a[1], a[0], y0, a[3], t[0], y1, t[3], t[0], y1, t[1], col);
  m.q(a[0], y0, a[3], a[2], y0, a[3], t[2], y1, t[3], t[0], y1, t[3], col); m.q(a[2], y0, a[1], a[0], y0, a[1], t[0], y1, t[1], t[2], y1, t[1], col);
}
function roofProps(b) {
  const a = b.w * b.d, n = a > 500 ? 4 : a > 200 ? 3 : a > 70 ? 2 : 1, y = b.h, wc = C(b.col);
  if (Math.min(b.w, b.d) > 8.5) { const sx = b.x + (R() < 0.5 ? -1 : 1) * (b.w / 2 - 2.6), sz = b.z + (R() < 0.5 ? -1 : 1) * (b.d / 2 - 2.4); g.misc.box(sx - 1.5, y, sz - 1.3, sx + 1.5, y + 2.5, sz + 1.3, [wc[0] * 0.85, wc[1] * 0.85, wc[2] * 0.85], 1, C(0x6f7175)); }
  for (let i = 0; i < n; i++) {
    const px = b.x + (R() - 0.5) * (b.w - 3.2), pz = b.z + (R() - 0.5) * (b.d - 3.2), k = R();
    if (k < 0.55) g.misc.box(px - 0.6, y, pz - 0.6, px + 0.6, y + 0.95, pz + 0.6, C(0xa9b7bd), 1, C(0x8e9ba1));
    else if (k < 0.8) cyl(px, y, pz, 0.62, 1.4, C(k < 0.7 ? 0xd4d7da : 0x3d6fa8), 8);
    else if (b.style !== 2 && a > 150) g.misc.box(px - 1.5, y, pz - 1, px + 1.5, y + 1.3, pz + 1, C(0x8d9399), 1, C(0x6d7378));
  }
  if (b.style !== 2 && b.w > 13 && b.h > 9 && R() < 0.1) W.signs.push({ x: b.x, z: b.z, y: b.h, w: Math.min(b.w - 2, 12), i: Math.floor(R() * 8) });
}
function subdiv(x0, z0, x1, z1, mn, mx, out) {
  const w = x1 - x0, d = z1 - z0;
  if (w <= mx && d <= mx) { out.push([x0, z0, x1, z1]); return; }
  if (w >= d) { if (w < mn * 2) { out.push([x0, z0, x1, z1]); return; } const s = x0 + w * (0.36 + R() * 0.28); subdiv(x0, z0, s, z1, mn, mx, out); subdiv(s, z0, x1, z1, mn, mx, out); }
  else { if (d < mn * 2) { out.push([x0, z0, x1, z1]); return; } const s = z0 + d * (0.36 + R() * 0.28); subdiv(x0, z0, x1, s, mn, mx, out); subdiv(x0, s, x1, z1, mn, mx, out); }
}
function lot(x0, z0, x1, z1, lines = true) { g.misc.flat(x0, z0, x1, z1, 0.175, C(0x45474c)); if (lines) for (let x = x0 + 2.6; x < x1 - 1; x += 2.6) g.mark.flat(x - 0.06, z0 + 0.4, x + 0.06, Math.min(z1 - 0.4, z0 + 5), 0.185, C(0xd8d8d8)); }
function decal(x0, z0, x1, z1, res, draw, y = 0.19) {
  const cv = document.createElement('canvas'); cv.width = res; cv.height = Math.max(64, Math.round(res * (z1 - z0) / (x1 - x0))); draw(cv.getContext('2d'), cv.width, cv.height);
  decals.push({ x0, z0, x1, z1, cv, y });
}
function scatter(b, n, avoid, inset = 6, types = [0, 0, 0, 1]) { for (let i = 0; i < n; i++) { const x = b.x0 + inset + R() * (b.x1 - b.x0 - 2 * inset), z = b.z0 + inset + R() * (b.z1 - b.z0 - 2 * inset); if (blockedPoint(x, z) || (avoid && avoid(x, z))) continue; tree(x, z, pick(types, R()), 0.9 + R() * 0.5); } }
function pond(x, z, r) { g.water.add(new THREE.CircleGeometry(r, 28).rotateX(-Math.PI / 2), M4(x, 0.2, z), C(0x2f93a8)); g.plaza.add(new THREE.RingGeometry(r, r + 1.6, 28).rotateX(-Math.PI / 2), M4(x, 0.22, z), WH, 4); addCircle(x, z, r - 0.3); }

function edgeDecor(b) {
  const S = [[b.x0, b.z0, b.x1, b.z0, 0, -1, AVZ.includes(b.bj), 0], [b.x0, b.z1, b.x1, b.z1, 0, 1, AVZ.includes(b.bj + b.span), 0],
  [b.x0, b.z0, b.x0, b.z1, -1, 0, AVX.includes(b.bi), b.bi === 8], [b.x1, b.z0, b.x1, b.z1, 1, 0, AVX.includes(b.bi + b.span), b.bi + b.span === 8]];
  for (const [ax, az, bx, bz, nx, nz, av, val] of S) {
    const len = Math.abs(bx - ax) + Math.abs(bz - az), ux = (bx - ax) / len, uz = (bz - az) / len, step = val ? 7 : av ? 10 : 13;
    for (let d = 5; d < len - 4; d += step) if (R() < (val ? 0.95 : av ? 0.7 : 0.4)) tree(ax + ux * d - nx * 1.5, az + uz * d - nz * 1.5, 0, val ? 1.35 : av ? 1.1 : 0.85);
    for (let d = 14; d < len - 8; d += 30) lamp(ax + ux * d - nx * 0.7, az + uz * d - nz * 0.7, nx, nz);
    if (val) g.water.flat(Math.min(ax + nx * 0.15, bx + nx * 0.8), az, Math.max(ax + nx * 0.15, bx + nx * 0.8), bz, 0.04, C(0x4ab0c0));
  }
}

/* ---------------- Standardblöcke ---------------- */
function genGeneric(b) {
  const st = b.style, m = 4, ix0 = b.x0 + m, iz0 = b.z0 + m, ix1 = b.x1 - m, iz1 = b.z1 - m;
  if (st === 'slab') {
    g.grass.flat(ix0, iz0, ix1, iz1, 0.17, WH, 8); const n = 3, dz = (iz1 - iz0) / n;
    for (let i = 0; i < n; i++) { const zc = iz0 + dz * (i + 0.5), off = (i % 2) * 6; addB(ix0 + 3 + off, zc - 6.5, ix1 - 9 + off, zc + 6.5, 23 + R() * 6, pick([0xbab6ac, 0xc4bfb3, 0xaeb0ad], R()), { lit: 0.55 }); if (i < n - 1) lot(ix0 + 6, zc + dz / 2 - 2.6, ix1 - 6, zc + dz / 2 + 2.6); }
    scatter(b, 26, null, 5); return;
  }
  const P = { lux: [22, 36], office: [18, 30], mid: [13, 22], low: [9, 15] }[st], lots = []; subdiv(ix0, iz0, ix1, iz1, P[0], P[1], lots);
  for (const [x0, z0, x1, z1] of lots) {
    const eN = z0 - iz0 < 0.1, eS = iz1 - z1 < 0.1, eW = x0 - ix0 < 0.1, eE = ix1 - x1 < 0.1, edge = eN || eS || eW || eE;
    if ((!edge && R() < 0.55) || R() < (st === 'lux' ? 0.08 : 0.04)) {
      if (st === 'low') { g.plaza.flat(x0 + 0.5, z0 + 0.5, x1 - 0.5, z1 - 0.5, 0.17, WH, 4); const cx = (x0 + x1) / 2, cz = (z0 + z1) / 2; g.water.flat(cx - 1.4, cz - 2.2, cx + 1.4, cz + 2.2, 0.2, C(0x45c8d0)); tree(x0 + 2, z0 + 2, 0, 0.8); }
      else if (R() < 0.5) lot(x0 + 0.6, z0 + 0.6, x1 - 0.6, z1 - 0.6);
      else { g.grass.flat(x0 + 0.5, z0 + 0.5, x1 - 0.5, z1 - 0.5, 0.17, WH, 8); tree((x0 + x1) / 2, (z0 + z1) / 2, 0, 1.1); tree(x0 + 2.5, z1 - 2.5, 1, 1); }
      continue;
    }
    const gi = st === 'lux' ? 3.2 + R() * 2.6 : st === 'office' ? 0.9 : st === 'mid' ? 0.5 : 0.3;
    const h = st === 'lux' ? 11 + R() * 17 : st === 'office' ? 11 + R() * R() * 21 : st === 'mid' ? 7 + R() * 11 : 3.4 + R() * 5.5;
    if (st === 'lux') { g.grass.flat(x0 + 0.3, z0 + 0.3, x1 - 0.3, z1 - 0.3, 0.17, WH, 8); tree(x0 + 1.6, z0 + 1.6, 1, 1); tree(x1 - 1.6, z1 - 1.6, 1, 1); if (gi > 4.4 && R() < 0.6) { const cx = (x0 + x1) / 2; g.plaza.flat(cx - 4.4, z1 - gi + 0.4, cx + 4.4, z1 - 0.7, 0.18, WH, 4); g.water.flat(cx - 3.6, z1 - gi + 1, cx + 3.6, z1 - 1.3, 0.2, C(0x45c8d0)); } }
    const bd = addB(x0 + gi, z0 + gi, x1 - gi, z1 - gi, h, pick(PAL[st], R()), { shop: edge && st !== 'lux' ? 1 : 0, style: st === 'lux' ? 1 : st === 'low' ? 2 : 0, lit: st === 'office' ? 0.28 : 0.45 });
    if (bd.shop) {
      const bx0 = x0 + gi, bz0 = z0 + gi, bx1 = x1 - gi, bz1 = z1 - gi, ac = C(pick(AWN, R())), a2 = [ac[0] * 0.7, ac[1] * 0.7, ac[2] * 0.7];
      if (eN && R() < 0.6) g.misc.box(bx0 + 0.6, 2.95, bz0 - 1.4, bx1 - 0.6, 3.15, bz0, a2, 1, ac);
      if (eS && R() < 0.6) g.misc.box(bx0 + 0.6, 2.95, bz1, bx1 - 0.6, 3.15, bz1 + 1.4, a2, 1, ac);
      if (eW && R() < 0.6) g.misc.box(bx0 - 1.4, 2.95, bz0 + 0.6, bx0, 3.15, bz1 - 0.6, a2, 1, ac);
      if (eE && R() < 0.6) g.misc.box(bx1, 2.95, bz0 + 0.6, bx1 + 1.4, 3.15, bz1 - 0.6, a2, 1, ac);
    }
  }
}

/* ---------------- Wahrzeichen & Sonderblöcke ---------------- */
const SP = {
  park(b, big) {
    g.grass.flat(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, 0.17, WH, 8); const cx = (b.x0 + b.x1) / 2, cz = (b.z0 + b.z1) / 2;
    g.plaza.flat(b.x0 + 3, cz - 1.6, b.x1 - 3, cz + 1.6, 0.185, WH, 4); g.plaza.flat(cx - 1.6, b.z0 + 3, cx + 1.6, b.z1 - 3, 0.185, WH, 4);
    pond(cx, cz, big ? 9 : 5.5); scatter(b, big ? 150 : 46, (x, z) => Math.abs(x - cx) < 3 || Math.abs(z - cz) < 3);
  },
  laleh(b) { SP.park(b, true); addB(b.x0 + 14, b.z0 + 14, b.x0 + 44, b.z0 + 36, 8, 0xf2efe8, { style: 1, lit: 0.2 }); },
  niavaran(b) { g.grass.flat(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, 0.17, WH, 8); const cx = (b.x0 + b.x1) / 2; addB(cx - 17, b.z0 + 12, cx + 17, b.z0 + 32, 10, 0xf4f1ea, { style: 1, lit: 0.3 }); g.plaza.flat(cx - 3, b.z0 + 32, cx + 3, b.z1 - 3, 0.185, WH, 4); g.water.flat(cx - 2, b.z0 + 38, cx + 2, b.z1 - 12, 0.2, C(0x45c8d0)); scatter(b, 60, (x) => Math.abs(x - cx) < 4, 6, [0, 1, 1]); },
  mellat(b) {
    g.grass.flat(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, 0.17, WH, 8); const cx = b.x0 + (b.x1 - b.x0) * 0.42, cz = b.z0 + (b.z1 - b.z0) * 0.55, r = Math.min(b.x1 - b.x0, b.z1 - b.z0) * 0.24;
    pond(cx, cz, r); g.plaza.flat(b.x0 + 3, b.z0 + 20, b.x1 - 3, b.z0 + 23, 0.185, WH, 4); g.plaza.flat(b.x1 - 30, b.z0 + 3, b.x1 - 27, b.z1 - 3, 0.185, WH, 4);
    addB(b.x1 - 24, b.z1 - 30, b.x1 - 8, b.z1 - 14, 6, 0xe8e0d0, { style: 1 }); scatter(b, 190, (x, z) => (z > b.z0 + 19 && z < b.z0 + 24) || (x > b.x1 - 31 && x < b.x1 - 26));
  },
  lake(b) {
    g.grass.flat(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, 0.17, WH, 8); const cx = (b.x0 + b.x1) / 2, cz = (b.z0 + b.z1) / 2, r = Math.min(b.x1 - b.x0, b.z1 - b.z0) * 0.39;
    g.plaza.add(new THREE.RingGeometry(r, r + 5, 48).rotateX(-Math.PI / 2), M4(cx, 0.19, cz), WH, 4); g.water.add(new THREE.CircleGeometry(r, 48).rotateX(-Math.PI / 2), M4(cx, 0.2, cz), C(0x2f93a8)); addCircle(cx, cz, r - 0.3);
    g.misc.box(cx - 1.5, 0.2, cz + r - 16, cx + 1.5, 0.5, cz + r + 1, C(0x8a6a48)); cyl(cx - r * 0.3, 0.2, cz - r * 0.2, 5, 0.5, C(0x5b7f3a), 9); tree(cx - r * 0.3, cz - r * 0.2, 0, 1.2);
    scatter(b, 110, (x, z) => Math.hypot(x - cx, z - cz) < r + 6);
  },
  azadi(b) {
    const cx = (b.x0 + b.x1) / 2, cz = (b.z0 + b.z1) / 2, wm = C(0xf3efe6), w2 = C(0xdcd6c8), tq = C(0x19b5a5);
    decal(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, G.isTouch ? 1024 : 1536, (c, w, h) => {
      c.fillStyle = '#577d3c'; c.fillRect(0, 0, w, h); c.translate(w / 2, h / 2); c.scale(w / 768, w / 768); w = 768; h = h * 768 / c.canvas.width;
      const el = (rx, ry, col, lw) => { c.beginPath(); c.ellipse(0, 0, rx, ry, 0, 0, 7); if (lw) { c.strokeStyle = col; c.lineWidth = lw; c.stroke(); } else { c.fillStyle = col; c.fill(); } };
      el(w * 0.47, h * 0.47, '#d9cfb8'); el(w * 0.43, h * 0.43, '#5f8741'); el(w * 0.33, h * 0.33, '#d9cfb8'); el(w * 0.3, h * 0.3, '#668f45'); el(w * 0.17, h * 0.2, '#e6dcc6');
      for (let i = 0; i < 16; i++) { const a = i / 16 * 6.283; c.save(); c.rotate(a); c.fillStyle = '#d9cfb8'; c.fillRect(w * 0.15, -5, w * 0.3, 10); c.fillStyle = i % 2 ? '#2fb9c4' : '#b9483a'; c.beginPath(); c.ellipse(w * 0.24, 0, 20, 9, 0, 0, 7); c.fill(); c.restore(); }
      el(w * 0.385, h * 0.385, '#2fb9c4', 5); for (let i = 0; i < 8; i++) { c.save(); c.rotate(i / 8 * 6.283 + 0.39); c.strokeStyle = '#19b5a5'; c.lineWidth = 3; c.strokeRect(-w * 0.09, -w * 0.09, w * 0.18, w * 0.18); c.restore(); }
    });
    for (const sx of [-1, 1]) for (const sz of [-1, 1]) { frust(cx + sx * 9.5, cz + sz * 6, 5.5, 5.5, cx + sx * 4.2, cz + sz * 3, 4.6, 3.4, 0.18, 15, wm); addAABB(cx + sx * 9.5 - 2.6, cz + sz * 6 - 2.6, cx + sx * 9.5 + 2.6, cz + sz * 6 + 2.6); }
    frust(cx, cz, 13.4, 9.6, cx, cz, 9.4, 7, 13.5, 27, wm); frust(cx, cz, 9.4, 7, cx, cz, 10.6, 8.2, 27, 31, w2, wm);
    g.misc.box(cx - 4.4, 31, cz - 3.2, cx + 4.4, 31.5, cz + 3.2, tq); g.misc.box(cx - 3.4, 31.5, cz - 2.2, cx + 3.4, 32, cz + 2.2, wm); g.misc.box(cx - 1.6, 32, cz - 1.1, cx + 1.6, 33, cz + 1.1, tq);
    for (let i = 0; i < 40; i++) { const a = i / 40 * 6.283; tree(cx + Math.cos(a) * (b.x1 - b.x0) * 0.455, cz + Math.sin(a) * (b.z1 - b.z0) * 0.455, 1, 1.1); }
    W.poi.azadi = { x: cx, z: cz };
  },
  milad(b) {
    const cx = (b.x0 + b.x1) / 2, cz = (b.z0 + b.z1) / 2, cc = C(0xc2bcae); g.grass.flat(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, 0.17, WH, 8);
    g.plaza.add(new THREE.CircleGeometry(21, 36).rotateX(-Math.PI / 2), M4(cx, 0.19, cz), WH, 4); g.plaza.flat(cx - 2.5, cz, cx + 2.5, b.z1 - 3, 0.185, WH, 4);
    cyl(cx, 0.18, cz, 10, 4.5, cc, 8, 9); cyl(cx, 4.6, cz, 3.4, 21, cc, 12, 2.7); cyl(cx, 25, cz, 5, 2, C(0x8d99a6), 14, 8.8); cyl(cx, 27, cz, 8.8, 2.6, C(0x4f6275), 14, 7.6); cyl(cx, 29.6, cz, 7.6, 0.4, C(0xe9e5dc), 14); cyl(cx, 30, cz, 5, 1.4, C(0x6b7c8c), 14, 3.4); cyl(cx, 31.4, cz, 0.7, 5, C(0xd94c3d), 6, 0.25);
    addCircle(cx, cz, 10.2); scatter(b, 40, (x, z) => Math.hypot(x - cx, z - cz) < 23 || Math.abs(x - cx) < 4); W.poi.milad = { x: cx, z: cz };
  },
  stadium(b) {
    const cx = (b.x0 + b.x1) / 2, cz = (b.z0 + b.z1) / 2, RX = Math.min(72, (b.x1 - b.x0) / 2 - 16), RZ = Math.min(58, (b.z1 - b.z0) / 2 - 14);
    lot(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, false); for (const zz of [b.z0 + 5, b.z1 - 10]) for (let x = b.x0 + 8; x < b.x1 - 8; x += 2.7) g.mark.flat(x - 0.06, zz, x + 0.06, zz + 5, 0.185, C(0xd8d8d8)); for (let i = 0; i < 4; i++) { tree(b.x0 + 8, b.z0 + 20 + i * 30, 0, 1); tree(b.x1 - 8, b.z0 + 20 + i * 30, 0, 1); }
    const n = 44, cA = C(0x2a5caa), cB = C(0xd9d9d9), cw = C(0xa9a59b);
    for (let i = 0; i < n; i++) {
      const a0 = i / n * 6.283, a1 = (i + 1) / n * 6.283, c0 = Math.cos(a0), s0 = Math.sin(a0), c1 = Math.cos(a1), s1 = Math.sin(a1), ri = 0.66;
      g.misc.q(cx + c0 * RX * ri, 2, cz + s0 * RZ * ri, cx + c1 * RX * ri, 2, cz + s1 * RZ * ri, cx + c1 * RX, 13, cz + s1 * RZ, cx + c0 * RX, 13, cz + s0 * RZ, (i >> 1) % 2 ? cA : cB);
      g.misc.q(cx + c0 * RX, 0, cz + s0 * RZ, cx + c0 * RX, 13, cz + s0 * RZ, cx + c1 * RX, 13, cz + s1 * RZ, cx + c1 * RX, 0, cz + s1 * RZ, cw);
      addCircle(cx + c0 * RX * 0.84, cz + s0 * RZ * 0.84, RX * 0.19);
    }
    decal(cx - RX * 0.66, cz - RZ * 0.66, cx + RX * 0.66, cz + RZ * 0.66, 512, (c, w, h) => {
      c.fillStyle = '#b5553c'; c.beginPath(); c.ellipse(w / 2, h / 2, w / 2, h / 2, 0, 0, 7); c.fill(); const fw = w * 0.56, fh = h * 0.5, fx = (w - fw) / 2, fy = (h - fh) / 2;
      for (let i = 0; i < 10; i++) { c.fillStyle = i % 2 ? '#3f8f3a' : '#4aa043'; c.fillRect(fx + fw * i / 10, fy, fw / 10 + 1, fh); }
      c.strokeStyle = '#fff'; c.lineWidth = 2.5; c.strokeRect(fx, fy, fw, fh); c.beginPath(); c.moveTo(w / 2, fy); c.lineTo(w / 2, fy + fh); c.stroke(); c.beginPath(); c.arc(w / 2, h / 2, fh * 0.16, 0, 7); c.stroke(); c.strokeRect(fx, h / 2 - fh * 0.28, fw * 0.14, fh * 0.56); c.strokeRect(fx + fw * 0.86, h / 2 - fh * 0.28, fw * 0.14, fh * 0.56);
    }, 2.05);
    W.poi.stadium = { x: cx, z: cz };
  },
  bazaar(b, small) {
    const x0 = b.x0 + 3.5, x1 = small ? (b.x0 + b.x1) / 2 + 6 : b.x1 - 3.5, z0 = b.z0 + 3.5, z1 = b.z1 - 3.5, al = 5.5, nx = small ? 2 : 4, nz = small ? 2 : 4, cw = (x1 - x0 - al * (nx - 1)) / nx, cd = (z1 - z0 - al * (nz - 1)) / nz;
    g.plaza.flat(x0, z0, x1, z1, 0.17, WH, 4); const sand = [0xc9ab7c, 0xc2a273, 0xd2b585];
    for (let i = 0; i < nx; i++) for (let j = 0; j < nz; j++) {
      const ax = x0 + i * (cw + al), az = z0 + j * (cd + al), h = 5 + R() * 1.6, bd = addB(ax, az, ax + cw, az + cd, h, pick(sand, R()), { shop: 1, style: 2, lit: 0.6, bare: true });
      const dn = Math.max(1, Math.floor(cw / 6)), dm = Math.max(1, Math.floor(cd / 6));
      for (let u = 0; u < dn; u++) for (let v = 0; v < dm; v++) { const px = ax + cw * (u + 0.5) / dn, pz = az + cd * (v + 0.5) / dm; dome(px, h, pz, 2.3, C(0xdcc292), 0.62); cyl(px, h + 1.3, pz, 0.35, 0.25, C(0x4a3b2a), 6); }
      if (!small && (i === 1 || i === 2) && (j === 1 || j === 2) && i === j) { dome(bd.x, h, bd.z, Math.min(cw, cd) * 0.3, C(0xe2c999), 0.7); cyl(bd.x, h, bd.z, Math.min(cw, cd) * 0.31, 0.7, C(0x19b5a5), 16); }
    }
    for (let i = 0; i < nx - 1; i++) { const ax = x0 + cw + i * (cw + al); for (let z = z0 + 6; z < z1 - 6; z += 13) { if (R() < 0.7) g.misc.box(ax + 0.2, 3.6, z, ax + al - 0.2, 3.7, z + 4.5, C(pick(AWN, R()))); } }
    for (let j = 0; j < nz - 1; j++) { const az = z0 + cd + j * (cd + al); for (let x = x0 + 6; x < x1 - 6; x += 13) { if (R() < 0.7) g.misc.box(x, 3.6, az + 0.2, x + 4.5, 3.7, az + al - 0.2, C(pick(AWN, R()))); } }
  },
  tajrish(b) { SP.bazaar(b, true); const cx = b.x1 - 20, cz = (b.z0 + b.z1) / 2; g.plaza.flat((b.x0 + b.x1) / 2 + 6, b.z0 + 3.5, b.x1 - 3.5, b.z1 - 3.5, 0.17, WH, 4); pond(cx, cz, 5); for (let i = 0; i < 8; i++) { const a = i / 8 * 6.283; tree(cx + Math.cos(a) * 12, cz + Math.sin(a) * 12, 0, 1.2); } },
  golestan(b) {
    const x0 = b.x0 + 5, z0 = b.z0 + 5, x1 = b.x1 - 5, z1 = b.z1 - 5, cx = (x0 + x1) / 2, cz = (z0 + z1) / 2, br = C(0xb5835a), wl = (a, c, d, e) => { g.misc.box(a, 0.16, c, d, 3.2, e, br, 1, C(0x19b5a5)); addAABB(a, c, d, e); };
    g.grass.flat(x0, z0, x1, z1, 0.17, WH, 8); wl(x0, z0, x1, z0 + 0.7); wl(x0, z0, x0 + 0.7, cz - 4); wl(x0, cz + 4, x0 + 0.7, z1); wl(x1 - 0.7, z0, x1, z1); wl(x0, z1 - 0.7, cx - 4, z1); wl(cx + 4, z1 - 0.7, x1, z1);
    addB(cx - 22, z0 + 4, cx + 22, z0 + 18, 9, 0xeadcbd, { style: 1, lit: 0.5, bare: true });
    for (const s of [-1, 1]) { g.misc.box(cx + s * 12 - 2.2, 9, z0 + 8, cx + s * 12 + 2.2, 16, z0 + 13, C(0xe3cfa4), 1, C(0x19b5a5)); g.misc.box(cx + s * 12 - 1.2, 16, z0 + 9.2, cx + s * 12 + 1.2, 18, z0 + 11.8, C(0xd9a441)); }
    g.plaza.flat(cx - 5, z0 + 18, cx + 5, z1 - 0.7, 0.185, WH, 4); g.water.flat(cx - 2.6, z0 + 22, cx + 2.6, z1 - 10, 0.21, C(0x45c8d0));
    for (let z = z0 + 24; z < z1 - 8; z += 6) { tree(cx - 7.5, z, 1, 1.15); tree(cx + 7.5, z, 1, 1.15); } scatter(b, 30, (x) => Math.abs(x - cx) < 10, 8);
  },
  theater(b) {
    const cx = (b.x0 + b.x1) / 2, cz = (b.z0 + b.z1) / 2; g.plaza.flat(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, 0.17, WH, 4);
    cyl(cx, 0.17, cz, 13, 9, C(0xcdb992), 32); cyl(cx, 9, cz, 15, 0.8, C(0xded6c2), 32); cyl(cx, 9.8, cz, 6.5, 1.4, C(0x19b5a5), 20); cyl(cx, 11.2, cz, 4, 0.5, C(0xf2b01e), 20);
    for (let i = 0; i < 26; i++) { const a = i / 26 * 6.283; cyl(cx + Math.cos(a) * 14.2, 0.17, cz + Math.sin(a) * 14.2, 0.42, 8.9, C(0xe9e2d0), 6); }
    addCircle(cx, cz, 14.8); scatter(b, 22, (x, z) => Math.hypot(x - cx, z - cz) < 19, 5);
  },
  uni(b) {
    g.grass.flat(b.x0 + 3, b.z0 + 3, b.x1 - 3, b.z1 - 3, 0.17, WH, 8); const cx = (b.x0 + b.x1) / 2, w = b.x1 - b.x0, d = b.z1 - b.z0;
    g.plaza.flat(cx - 3, b.z0 + 10, cx + 3, b.z1 - 3, 0.185, WH, 4);
    addB(b.x0 + 8, b.z0 + 8, cx - 8, b.z0 + d * 0.4, 12, 0xcdbf9f, { lit: 0.3 }); addB(cx + 8, b.z0 + 8, b.x1 - 8, b.z0 + d * 0.4, 14, 0xc7b299, { lit: 0.3 }); addB(b.x0 + 8, b.z0 + d * 0.55, cx - 12, b.z1 - 14, 10, 0xd4c4a8, { lit: 0.3 }); addB(cx + 12, b.z0 + d * 0.55, b.x1 - 8, b.z1 - 14, 10, 0xbdb5a4, { lit: 0.3 });
    for (const s of [-1, 1]) for (const k of [5, 9]) { frust(cx + s * k, b.z1 - 5, 1.4, 5, cx + s * (k - 2.5), b.z1 - 5, 1.2, 5, 0.17, 9 + (9 - k) * 0.4, C(0xd6d0c4)); addAABB(cx + s * k - 0.8, b.z1 - 7.5, cx + s * k + 0.8, b.z1 - 2.5); }
    scatter(b, 46, (x) => Math.abs(x - cx) < 4, 5);
  },
  station(b) {
    const w = b.x1 - b.x0, cx = (b.x0 + b.x1) / 2; addB(cx - Math.min(34, w / 2 - 7), b.z0 + 6, cx + Math.min(34, w / 2 - 7), b.z0 + 22, 11, 0xd9d4c8, { lit: 0.5 });
    g.plaza.flat(b.x0 + 3, b.z0 + 22, b.x1 - 3, b.z0 + 28, 0.2, WH, 4); g.misc.flat(b.x0 + 3, b.z0 + 28, b.x1 - 3, b.z1 - 3, 0.175, C(0x5d564c));
    const wc = [0x2f6f4f, 0xd8d2c4, 0x1f4e79, 0xb5472a]; let k = 0;
    for (let z = b.z0 + 33; z < b.z1 - 6; z += 8) {
      for (const o of [-0.75, 0.75]) g.misc.box(b.x0 + 3, 0.175, z + o - 0.07, b.x1 - 3, 0.3, z + o + 0.07, C(0x9a9da1));
      if (k % 2 === 0) for (let x = b.x0 + 8 + (k * 5) % 9; x + 19 < b.x1 - 6; x += 20.5) { const c = C(wc[(k + Math.floor(x)) % 4]); g.misc.box(x, 0.5, z - 1.5, x + 19, 3.9, z + 1.5, c, 1, C(0xb9bcc0)); addAABB(x, z - 1.5, x + 19, z + 1.5); }
      k++;
    }
    W.poi.stationLot = { x: b.x0 + 14, z: b.z0 - 1.1, h: 0 };
  },
  hospital(b) {
    const cx = (b.x0 + b.x1) / 2, w = b.x1 - b.x0, d = b.z1 - b.z0; lot(b.x0 + 4, b.z0 + d * 0.62, b.x1 - 4, b.z1 - 4);
    const m = addB(cx - w * 0.3, b.z0 + 6, cx + w * 0.3, b.z0 + d * 0.5, 20, 0xf0f0ec, { style: 1, lit: 0.7, bare: true }); addB(b.x0 + 6, b.z0 + 8, cx - w * 0.3 - 2, b.z0 + d * 0.42, 9, 0xe4e7e6, { style: 1, lit: 0.6 });
    const rd = C(0xc8203a); cyl(m.x, 20, m.z, 6, 0.12, C(0xf6f6f6), 24); g.misc.box(m.x - 2.4, 20.12, m.z - 2.6, m.x - 1.4, 20.2, m.z + 2.6, rd); g.misc.box(m.x + 1.4, 20.12, m.z - 2.6, m.x + 2.4, 20.2, m.z + 2.6, rd); g.misc.box(m.x - 1.4, 20.12, m.z - 0.5, m.x + 1.4, 20.2, m.z + 0.5, rd);
  },
  police(b) {
    const w = b.x1 - b.x0, d = b.z1 - b.z0, f = C(0x3c4f45); lot(b.x0 + 4, b.z0 + d * 0.5, b.x1 - 4, b.z1 - 4);
    const m = addB(b.x0 + 8, b.z0 + 7, b.x1 - 8, b.z0 + d * 0.44, 11, 0xe3e6e2, { lit: 0.6 }); g.misc.box(m.x - 0.12, 11, m.z - 0.12, m.x + 0.12, 19, m.z + 0.12, C(0xb0b4b8)); g.misc.box(b.x0 + 8, 11, b.z0 + 7, b.x1 - 8, 11.25, b.z0 + 8.2, C(0x1f6b45));
    for (const [a, c, e, h] of [[b.x0 + 4, b.z1 - 4.3, b.x1 - 4, b.z1 - 4], [b.x0 + 4, b.z0 + d * 0.5, b.x0 + 4.3, b.z1 - 4]]) { g.misc.box(a, 0.17, c, e, 1.9, h, f); addAABB(a, c, e, h); }
    W.poi.policeLot = { x: b.x1 - 12, z: b.z0 + d * 0.7 };
  },
  garage(b) {
    const d = b.z1 - b.z0; lot(b.x0 + 3.5, b.z0 + 3.5, b.x1 - 3.5, b.z1 - 3.5, false); addB(b.x0 + 16, b.z0 + 6, b.x1 - 6, b.z0 + d * 0.42, 6.5, 0xa86a45, { style: 2, shop: 1, lit: 0.8 }); addB(b.x1 - 30, b.z1 - 24, b.x1 - 6, b.z1 - 6, 5, 0x8a8f96, { style: 0 });
    for (let i = 0; i < 9; i++) cyl(b.x0 + 20 + R() * 30, 0.17, b.z0 + d * 0.5 + R() * 20, 0.45, 0.5 + Math.floor(R() * 3) * 0.3, C(0x1c1c1e), 8);
    g.misc.box(b.x0 + 16, 6.5, b.z0 + d * 0.42 - 1.4, b.x1 - 6, 6.7, b.z0 + d * 0.42 + 1.4, C(0xf2b01e));
  },
};

/* ---------------- Aufbau ---------------- */
function layout() {
  let x = 0, z = 0;
  for (let i = 0; i <= N; i++) { W.xs[i] = x; W.wx[i] = AVX.includes(i) ? 22 : 12; x += 88 + R() * 26; W.zs[i] = z; W.wz[i] = AVZ.includes(i) ? 22 : 12; z += 88 + R() * 26; }
  W.sx = W.xs[N]; W.sz = W.zs[N];
  for (const k in MERGED) { const [bi, bj] = k.split(',').map(Number); W.merged.push({ bi, bj, kind: MERGED[k] }); }
  for (let i = 0; i < N; i++) W.bg[i] = [];
  for (let bi = 0; bi < N; bi++) for (let bj = 0; bj < N; bj++) {
    if (W.bg[bi][bj]) continue; const k = bi + ',' + bj, span = MERGED[k] ? 2 : 1, c = bi < 5 ? 0 : bi < 11 ? 1 : 2, r = bj < 4 ? 0 : bj < 9 ? 1 : bj < 13 ? 2 : 3;
    const b = { bi, bj, span, kind: MERGED[k] || SPECIAL[k] || 'gen', district: DIST[r][c], style: STYLE[r][c], x0: W.xs[bi] + W.wx[bi] / 2, z0: W.zs[bj] + W.wz[bj] / 2, x1: W.xs[bi + span] - W.wx[bi + span] / 2, z1: W.zs[bj + span] - W.wz[bj + span] / 2 };
    W.blocks.push(b); for (let a = 0; a < span; a++) for (let c2 = 0; c2 < span; c2++) W.bg[bi + a][bj + c2] = b;
  }
}
function roads() {
  const wh = C(0xd9d9d6), ye = C(0xe2b93b), Y = 0.03;
  g.asph.flat(-11, -11, W.sx + 11, W.sz + 11, 0, WH, 12);
  for (const [a, c, e, h] of [[-900, -11, -11, W.sz + 900], [W.sx + 11, -11, W.sx + 900, W.sz + 900], [-11, W.sz + 11, W.sx + 11, W.sz + 900]]) g.dirt.flat(a, c, e, h, -0.02, WH, 40);
  const rail = C(0x9da3a8); g.misc.box(-10.9, 0, -10.9, -10.6, 0.8, W.sz + 10.9, rail); g.misc.box(W.sx + 10.6, 0, -10.9, W.sx + 10.9, 0.8, W.sz + 10.9, rail); g.misc.box(-10.9, 0, -10.9, W.sx + 10.9, 0.8, -10.6, rail); g.misc.box(-10.9, 0, W.sz + 10.6, W.sx + 10.9, 0.8, W.sz + 10.9, rail);
  const seg = (horiz, i, j) => {
    // Kante entlang der Achse; u = Längsrichtung
    const c = horiz ? W.zs[j] : W.xs[i], u0 = horiz ? W.xs[i] + W.wx[i] / 2 : W.zs[j] + W.wz[j] / 2, u1 = horiz ? W.xs[i + 1] - W.wx[i + 1] / 2 : W.zs[j + 1] - W.wz[j + 1] / 2, av = horiz ? AVZ.includes(j) : AVX.includes(i);
    const F = (a0, p0, a1, p1, col, y = Y, gg = g.mark) => { const b0 = Math.min(p0, p1), b1 = Math.max(p0, p1); horiz ? gg.flat(a0, c + b0, a1, c + b1, y, col, 8) : gg.flat(c + b0, a0, c + b1, a1, y, col, 8); };
    if (av) {
      g.side.box(...(horiz ? [u0 + 5, 0, c - 1, u1 - 5, 0.14, c + 1] : [c - 1, 0, u0 + 5, c + 1, 0.14, u1 - 5]), WH, 3); F(u0 + 5.4, -0.6, u1 - 5.4, 0.6, WH, 0.15, g.grass);
      for (let u = u0 + 9; u < u1 - 8; u += 7.5) W.trees.push({ x: horiz ? u : c, z: horiz ? c : u, t: 2, s: 0.8 + R() * 0.4, r: R() });
      for (const s of [-1, 1]) { F(u0, s * 1.3 - 0.07, u1, s * 1.3 + 0.07, ye); F(u0, s * 8.6 - 0.07, u1, s * 8.6 + 0.07, wh); for (let u = u0 + 6; u < u1 - 8; u += 8) F(u, s * 4.8 - 0.07, u + 3, s * 4.8 + 0.07, wh); }
      for (const e of [u0 + 0.8, u1 - 3.8]) for (let o = -9.6; o < 9.6; o += 1.2) if (Math.abs(o + 0.3) > 1.3) F(e, o, e + 3, o + 0.6, wh);
    } else {
      for (let u = u0 + 4; u < u1 - 5; u += 7) F(u, -0.07, u + 3, 0.07, wh);
      for (const s of [-1, 1]) for (let u = u0 + 8; u < u1 - 8; u += 6.5) F(u, s * 3.75 - 0.05, u + 0.1, s * 5.9, wh);
    }
  };
  for (let i = 0; i <= N; i++) for (let j = 0; j <= N; j++) {
    if (hasH(i, j)) seg(true, i, j); if (hasV(i, j)) seg(false, i, j);
    const nb = neighbors(i, j).length; if (nb >= 3 && (AVX.includes(i) || AVZ.includes(j))) {
      const L = { i, j, x: W.xs[i], z: W.zs[j], off: hash(i, j) * 18, heads: [] };
      for (const [sx, sz, ax] of [[1, -1, 0], [-1, 1, 0], [-1, -1, 1], [1, 1, 1]]) { const px = L.x + sx * (W.wx[i] / 2 + 0.6), pz = L.z + sz * (W.wz[j] / 2 + 0.6); g.misc.box(px - 0.09, 0, pz - 0.09, px + 0.09, 5.2, pz + 0.09, C(0x33373c)); g.misc.box(px - 0.25, 4.7, pz - 0.25, px + 0.25, 5.9, pz + 0.25, C(0x1c1e21)); L.heads.push({ x: px, z: pz, ax }); }
      W.lights.push(L);
    }
  }
}
/** Ampelphase: 0 = grün, 1 = gelb, 2 = rot für Achse ax (0 = Nord-Süd, 1 = Ost-West) */
export function lightState(L, ax) { const p = (G.t + L.off) % 20, own = ax === 0 ? p : (p + 10) % 20; return own < 8 ? 0 : own < 10 ? 1 : 2; }
export function lightAt(i, j) { for (const L of W.lights) if (L.i === i && L.j === j) return L; return null; }

function tex(size, draw, rep) { const cv = document.createElement('canvas'); cv.width = cv.height = size; draw(cv.getContext('2d'), size); const t = new THREE.CanvasTexture(cv); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4; return t; }
const speck = (c, s, n, cols, a = 1, sz = 1.6) => { for (let i = 0; i < n; i++) { c.fillStyle = cols[i % cols.length]; c.globalAlpha = a * Math.random(); c.fillRect(Math.random() * s, Math.random() * s, Math.random() * sz + 0.6, Math.random() * sz + 0.6); } c.globalAlpha = 1; };

export function buildWorld(scene) {
  layout(); roads();
  for (const b of W.blocks) {
    g.side.box(b.x0, 0, b.z0, b.x1, 0.16, b.z1, WH, 3);
    if (b.kind === 'gen') genGeneric(b); else if (b.kind === 'laleh' || b.kind === 'park') SP[b.kind === 'laleh' ? 'laleh' : 'park'](b, false); else SP[b.kind](b);
    if (b.kind !== 'stadium') edgeDecor(b);
  }
  // Punkte von Interesse
  const P = W.poi;
  Object.assign(P, {
    start: curb(8, 13, 'N', 0.2, -2), hospital: curb(10, 6, 'S', 0.5, -2), police: curb(6, 11, 'N', 0.5, -2), garage: curb(12, 14, 'W', 0.5, 4.6),
    phones: [curb(8, 13, 'N', 0.34, -2.2), curb(12, 14, 'N', 0.5, -2.2), curb(7, 9, 'E', 0.5, -2.2), curb(4, 11, 'S', 0.5, -2.2), curb(8, 5, 'W', 0.5, -2.2), curb(8, 1, 'S', 0.5, -2.2), curb(13, 1, 'S', 0.5, -2.2)],
    sprays: [curb(5, 12, 'N', 0.5, 4.6), curb(11, 8, 'W', 0.5, 4.6), curb(4, 2, 'S', 0.5, 4.6), curb(13, 12, 'E', 0.5, 4.6)],
    guns: [curb(6, 12, 'E', 0.3, -2), curb(14, 9, 'N', 0.6, -2), curb(3, 7, 'S', 0.5, -2)],
    bazaarLoad: curb(8, 13, 'W', 0.6, 6.6), tajrishDrop: curb(8, 1, 'S', 0.3, 4.6), debtStart: { ...curb(5, 11, 'S', 0.3, 7.9), h: 0 }, raceCar: { ...curb(8, 6, 'W', 0.5, 6.6), h: -Math.PI / 2 },
    jeweler: curb(9, 2, 'W', 0.5, 4.6), finalCar: { ...curb(13, 1, 'S', 0.7, 1.1), h: 0 },
    taxi: [curb(9, 9, 'N', 0.5, 6.6), curb(11, 3, 'S', 0.5, 4.6), curb(4, 8, 'E', 0.5, 4.6), curb(8, 13, 'N', 0.7, 6.6), curb(13, 6, 'W', 0.5, 4.6), curb(2, 12, 'N', 0.5, 4.6)],
    race: [[8, 4], [8, 1], [12, 0], [12, 4], [12, 9], [8, 9], [8, 6]].map(([i, j]) => ({ x: W.xs[i], z: W.zs[j] })),
    final: [[12, 4], [8, 4], [8, 9], [3, 9]].map(([i, j]) => ({ x: W.xs[i], z: W.zs[j] })), azadiEnd: curb(1, 9, 'N', 0.5, 6.6),
    coins: [[6, 7, 'N', .3], [0, 6, 'S', .8], [8, 13, 'S', .5], [0, 2, 'E', .5], [5, 4, 'W', .7], [2, 5, 'N', .2], [13, 1, 'N', .5], [3, 14, 'S', .9], [15, 15, 'S', .5], [15, 0, 'E', .2], [7, 13, 'W', .8], [10, 6, 'N', .1], [1, 9, 'S', .6], [14, 12, 'W', .4]].map(([a, b, s, t]) => curb(a, b, s, t, -2)),
  });

  /* ---- Texturen & Materialien ---- */
  const tA = tex(256, (c, s) => { c.fillStyle = '#3c3e44'; c.fillRect(0, 0, s, s); speck(c, s, 5000, ['#4a4c52', '#303236', '#55575c'], 0.7); for (let i = 0; i < 6; i++) { c.fillStyle = i % 2 ? 'rgba(30,31,34,.35)' : 'rgba(80,82,88,.25)'; c.fillRect(Math.random() * s, Math.random() * s, 20 + Math.random() * 50, 12 + Math.random() * 30); } c.strokeStyle = 'rgba(20,20,22,.5)'; for (let i = 0; i < 5; i++) { c.beginPath(); let x = Math.random() * s, y = Math.random() * s; c.moveTo(x, y); for (let k = 0; k < 6; k++) { x += (Math.random() - .5) * 40; y += (Math.random() - .5) * 40; c.lineTo(x, y); } c.stroke(); } });
  const tS = tex(128, (c, s) => { c.fillStyle = '#b7b1a6'; c.fillRect(0, 0, s, s); for (let x = 0; x < 8; x++) for (let y = 0; y < 8; y++) { c.fillStyle = `rgba(${90 + Math.random() * 90},${88 + Math.random() * 85},${80 + Math.random() * 80},.22)`; c.fillRect(x * 16 + 1, y * 16 + 1, 14, 14); } c.strokeStyle = 'rgba(70,66,60,.5)'; for (let i = 0; i <= 8; i++) { c.beginPath(); c.moveTo(i * 16, 0); c.lineTo(i * 16, s); c.moveTo(0, i * 16); c.lineTo(s, i * 16); c.stroke(); } });
  const tG = tex(128, (c, s) => { c.fillStyle = '#56793a'; c.fillRect(0, 0, s, s); speck(c, s, 2600, ['#4a6c32', '#67893f', '#5d8238', '#476a30'], 0.9, 3); speck(c, s, 120, ['#c59a2e', '#b8742a'], 0.9, 2); });
  const tP = tex(128, (c, s) => { c.fillStyle = '#cdc2ab'; c.fillRect(0, 0, s, s); for (let x = 0; x < 4; x++) for (let y = 0; y < 4; y++) { c.fillStyle = (x + y) % 2 ? 'rgba(160,145,120,.25)' : 'rgba(235,225,205,.25)'; c.fillRect(x * 32 + 1, y * 32 + 1, 30, 30); } speck(c, s, 500, ['#b5a88e', '#ddd3bd'], 0.5); });
  const tD = tex(256, (c, s) => { c.fillStyle = '#b29a74'; c.fillRect(0, 0, s, s); speck(c, s, 5000, ['#a48b66', '#c2aa83', '#98805c', '#7f8a55'], 0.6, 4); });
  const mk = (gb, map, o = {}) => { const m = new THREE.Mesh(gb.build(), new THREE.MeshStandardMaterial({ map, vertexColors: true, roughness: 0.94, metalness: 0, ...o })); m.receiveShadow = true; m.matrixAutoUpdate = false; scene.add(m); return m; };
  mk(g.asph, tA, { roughness: 0.88 }); mk(g.dirt, tD); mk(g.side, tS); mk(g.grass, tG); mk(g.plaza, tP);
  mk(g.mark, null, { polygonOffset: true, polygonOffsetFactor: -2, polygonOffsetUnits: -2, roughness: 0.7 });
  mk(g.water, null, { roughness: 0.1, metalness: 0.3, emissive: 0x0a3540, emissiveIntensity: 0.5 });
  mk(g.misc, null, { roughness: 0.8 }).castShadow = true;
  for (const d of decals) { const t = new THREE.CanvasTexture(d.cv); t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4; const m = new THREE.Mesh(new THREE.PlaneGeometry(d.x1 - d.x0, d.z1 - d.z0).rotateX(-Math.PI / 2), new THREE.MeshStandardMaterial({ map: t, roughness: 0.9 })); m.position.set((d.x0 + d.x1) / 2, d.y, (d.z0 + d.z1) / 2); m.receiveShadow = true; scene.add(m); }

  /* ---- Gebäude (instanziert, Fenster/Dächer prozedural im Shader) ---- */
  const nb = W.buildings.length, bgeo = new THREE.BoxGeometry(1, 1, 1).translate(0, 0.5, 0), aS = new Float32Array(nb * 3), aI = new Float32Array(nb * 4);
  const bmat = new THREE.MeshStandardMaterial({ roughness: 0.86, metalness: 0.02 });
  bmat.onBeforeCompile = sh => {
    sh.uniforms.uNight = G.uNight;
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nattribute vec3 aSize; attribute vec4 aInfo; varying vec3 vLp; varying vec3 vSz; varying vec3 vNo; varying vec4 vInfo;')
      .replace('#include <begin_vertex>', '#include <begin_vertex>\nvLp = position * aSize; vSz = aSize; vNo = normal; vInfo = aInfo;');
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', `#include <common>
uniform float uNight; varying vec3 vLp; varying vec3 vSz; varying vec3 vNo; varying vec4 vInfo;
float h1(vec2 p){ return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453); }`)
      .replace('#include <color_fragment>', `#include <color_fragment>
float bGlass = 0.; vec3 bEmis = vec3(0.);
{
  vec3 base = diffuseColor.rgb; float seed = vInfo.x;
  if (vNo.y > 0.5) {
    vec2 q = vLp.xz, hs = vSz.xz * 0.5; float edge = min(hs.x - abs(q.x), hs.y - abs(q.y));
    vec3 rc = vInfo.z < 0.5 ? mix(vec3(0.30, 0.31, 0.33), base * 0.6, 0.3) : vInfo.z < 1.5 ? mix(vec3(0.62, 0.61, 0.57), base, 0.4) : base * 0.82;
    rc *= 0.88 + 0.24 * h1(floor(q * 0.9) + seed);
    rc *= 1.0 - 0.14 * step(0.93, fract(q.x * 0.5 + seed)) - 0.10 * step(0.96, fract(q.y * 0.21 + seed * 3.));
    float pat = step(0.72, h1(floor(q * 0.22) + seed * 5.)); rc = mix(rc, rc * vec3(0.78, 0.8, 0.86), pat * 0.6);
    if (edge < 0.4) rc = base * 1.08; else if (edge < 0.62) rc *= 0.5;
    diffuseColor.rgb = rc;
  } else if (vNo.y > -0.5) {
    bool xs = abs(vNo.x) > 0.5; float u = (xs ? vLp.z + vSz.z * 0.5 : vLp.x + vSz.x * 0.5), span = xs ? vSz.z : vSz.x, y = vLp.y;
    float nw = max(1., floor(span / 3.1)), cw = span / nw; vec2 cell = floor(vec2(u / cw, y / 3.2)), f = fract(vec2(u / cw, y / 3.2));
    float side = xs ? (vNo.x > 0. ? 1. : 2.) : (vNo.z > 0. ? 3. : 4.);
    float r = h1(cell + seed * 17. + side * 7.3);
    vec3 glass = mix(vec3(0.03, 0.05, 0.08), vec3(0.16, 0.27, 0.38), r * 0.7);
    vec3 warm = mix(vec3(1.0, 0.62, 0.24), vec3(0.6, 0.78, 1.0), step(0.86, h1(cell * 1.7 + seed)));
    if (y < 3.5 && vInfo.y > 0.5) {
      float sr = h1(vec2(cell.x, side) + seed * 3.); vec3 sgn = 0.55 + 0.45 * cos(6.2831 * (sr + vec3(0., 0.33, 0.67)));
      if (y > 2.75) { diffuseColor.rgb = sgn * 0.75; bEmis = sgn * uNight * 1.3 * step(0.25, sr); }
      else if (f.x > 0.08 && f.x < 0.92 && y > 0.35) { diffuseColor.rgb = glass + vec3(0.1, 0.08, 0.05); bGlass = 1.; bEmis = vec3(1.0, 0.8, 0.5) * uNight * 0.9 * step(0.2, sr); }
      else diffuseColor.rgb = base * 0.7;
    } else if (f.x > 0.2 && f.x < 0.8 && f.y > 0.24 && f.y < 0.8 && y < vSz.y - 0.8) {
      diffuseColor.rgb = glass; bGlass = 1.;
      bEmis = warm * uNight * step(1. - vInfo.w, h1(cell * 1.31 + seed * 7. + side)) * (0.35 + 0.5 * r);
    } else { diffuseColor.rgb = base * (0.93 + 0.1 * h1(vec2(cell.y, seed))); if (f.y < 0.06) diffuseColor.rgb *= 0.86; }
  }
}`)
      .replace('#include <roughnessmap_fragment>', '#include <roughnessmap_fragment>\nroughnessFactor = mix(roughnessFactor, 0.14, bGlass);')
      .replace('#include <emissivemap_fragment>', '#include <emissivemap_fragment>\ntotalEmissiveRadiance += bEmis;');
  };
  const bm = new THREE.InstancedMesh(bgeo, bmat, nb), mt = new THREE.Matrix4(), col = new THREE.Color();
  W.buildings.forEach((b, i) => { mt.makeScale(b.w, b.h, b.d).setPosition(b.x, 0.16, b.z); bm.setMatrixAt(i, mt); bm.setColorAt(i, col.set(b.col)); aS.set([b.w, b.h, b.d], i * 3); aI.set([b.seed, b.shop, b.style, b.lit], i * 4); });
  bgeo.setAttribute('aSize', new THREE.InstancedBufferAttribute(aS, 3)); bgeo.setAttribute('aInfo', new THREE.InstancedBufferAttribute(aI, 4));
  bm.castShadow = bm.receiveShadow = true; bm.frustumCulled = false; scene.add(bm);

  /* ---- Bäume ---- */
  const T0 = W.trees.filter(t => t.t === 0), T1 = W.trees.filter(t => t.t === 1), T2 = W.trees.filter(t => t.t === 2);
  const leaf = new THREE.MeshStandardMaterial({ roughness: 0.9, flatShading: true }), aut = [0x4f7a2f, 0x5d8a33, 0x6b8f2e, 0x8a9a2e, 0xc9a227, 0xd08a1f, 0xc8641f, 0x55803a, 0xb5522a];
  const inst = (geo, mat, list, f) => { const m = new THREE.InstancedMesh(geo, mat, list.length); list.forEach((t, i) => f(t, i, m)); m.castShadow = true; m.frustumCulled = false; scene.add(m); return m; };
  const ico = new THREE.IcosahedronGeometry(1, G.isTouch ? 0 : 1); { const p = ico.attributes.position; for (let i = 0; i < p.count; i++) { const k = 0.82 + 0.36 * hash(Math.round(p.getX(i) * 50), Math.round(p.getY(i) * 50), Math.round(p.getZ(i) * 50)); p.setXYZ(i, p.getX(i) * k, p.getY(i) * k, p.getZ(i) * k); } ico.computeVertexNormals(); }
  inst(ico, leaf, T0, (t, i, m) => { const r = 2.5 * t.s; mt.makeRotationY(t.r * 6).scale(new THREE.Vector3(r, r * 0.7, r)).setPosition(t.x, 3.2 + r * 0.5, t.z); m.setMatrixAt(i, mt); m.setColorAt(i, col.set(pick(aut, t.r)).multiplyScalar(0.8 + hash(i, 3) * 0.4)); });
  inst(new THREE.CylinderGeometry(0.16, 0.26, 1, 5, 1, true).translate(0, 0.5, 0), new THREE.MeshStandardMaterial({ color: 0x5d4a3a, roughness: 1 }), T0.concat(T1), (t, i, m) => { mt.makeScale(t.s, t.t ? 1.2 : 3.6 + t.s, t.s).setPosition(t.x, 0.15, t.z); m.setMatrixAt(i, mt); });
  inst(new THREE.ConeGeometry(1, 1, 7).translate(0, 0.5, 0), leaf, T1, (t, i, m) => { mt.makeScale(1.25 * t.s, 8.5 * t.s, 1.25 * t.s).setPosition(t.x, 0.9, t.z); m.setMatrixAt(i, mt); m.setColorAt(i, col.set(0x2c4f30).multiplyScalar(0.8 + t.r * 0.4)); });
  inst(new THREE.IcosahedronGeometry(1, 0), leaf, T2, (t, i, m) => { mt.makeScale(1.05 * t.s, 0.8 * t.s, 1.05 * t.s).setPosition(t.x, 0.7, t.z); m.setMatrixAt(i, mt); m.setColorAt(i, col.set(pick([0x4c7a34, 0x3f6b2e, 0x7a8f2e], t.r))); });

  /* ---- Laternen-Lichtkegel, Ampeln, Leuchtreklamen ---- */
  const gt = tex(64, (c, s) => { const gr = c.createRadialGradient(s / 2, s / 2, 0, s / 2, s / 2, s / 2); gr.addColorStop(0, 'rgba(255,214,150,1)'); gr.addColorStop(0.35, 'rgba(255,190,110,.42)'); gr.addColorStop(1, 'rgba(255,170,90,0)'); c.fillStyle = gr; c.fillRect(0, 0, s, s); });
  W.glowTex = gt; const gm = new THREE.MeshBasicMaterial({ map: gt, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0, toneMapped: false });
  const gl = new THREE.InstancedMesh(new THREE.PlaneGeometry(1, 1).rotateX(-Math.PI / 2), gm, W.glows.length / 2); for (let i = 0; i < W.glows.length / 2; i++) { mt.makeScale(19, 1, 19).setPosition(W.glows[i * 2], 0.24, W.glows[i * 2 + 1]); gl.setMatrixAt(i, mt); } gl.frustumCulled = false; gl.renderOrder = 2; scene.add(gl); W.glowMat = gm;
  const heads = []; for (const L of W.lights) for (const h of L.heads) heads.push({ L, h });
  const lm = new THREE.InstancedMesh(new THREE.SphereGeometry(0.42, 8, 6), new THREE.MeshBasicMaterial({ toneMapped: false }), heads.length); heads.forEach((o, i) => { mt.makeTranslation(o.h.x, 5.9, o.h.z); lm.setMatrixAt(i, mt); lm.setColorAt(i, col.set(0xff0000)); }); lm.frustumCulled = false; scene.add(lm);
  const LC = [new THREE.Color(0x22ff66), new THREE.Color(0xffc21a), new THREE.Color(0xff2a1a)];
  W.updateLights = () => { heads.forEach((o, i) => lm.setColorAt(i, LC[lightState(o.L, o.h.ax)])); lm.instanceColor.needsUpdate = true; };
  if (W.signs.length) {
    const cv = document.createElement('canvas'); cv.width = 1024; cv.height = 512; const c = cv.getContext('2d');
    const S = [['چای ایرانی', 'CHAI-E IRANI', '#c8203a', '#f4ead2'], ['فرش دستباف', 'FARSH', '#1c2a5a', '#f2b01e'], ['پسته', 'PESTEH', '#2e8b57', '#fff'], ['کباب', 'KABAB', '#f2b01e', '#3a1410'], ['نان تازه', 'NAN-E TAZEH', '#f4ead2', '#7a3b1a'], ['تهران ۱۴۰۵', 'TEHRAN 1405', '#0b1020', '#19b5a5'], ['زعفران', 'ZAFERAN', '#7a1830', '#f2b01e'], ['بازار بزرگ', 'BAZAAR', '#19b5a5', '#0b1020']];
    S.forEach((s, i) => { const x = (i % 4) * 256, y = Math.floor(i / 4) * 256; c.fillStyle = s[2]; c.fillRect(x, y, 256, 256); c.strokeStyle = s[3]; c.lineWidth = 8; c.strokeRect(x + 10, y + 10, 236, 236); c.fillStyle = s[3]; c.textAlign = 'center'; c.font = '700 74px Vazirmatn, Tahoma, sans-serif'; c.fillText(s[0], x + 128, y + 130, 216); c.font = '700 30px Rubik, sans-serif'; c.fillText(s[1], x + 128, y + 200, 216); });
    const t = new THREE.CanvasTexture(cv); t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4; const p = [], u = [], ix = [];
    W.signs.forEach((s, k) => { const hw = s.w / 2, u0 = (s.i % 4) / 4, v0 = 1 - (Math.floor(s.i / 4) + 1) / 2; p.push(s.x - hw, s.y + 0.5, s.z + hw * 0.55, s.x + hw, s.y + 0.5, s.z + hw * 0.55, s.x + hw, s.y + 3.4, s.z - hw * 0.55, s.x - hw, s.y + 3.4, s.z - hw * 0.55); u.push(u0, v0, u0 + 0.25, v0, u0 + 0.25, v0 + 0.5, u0, v0 + 0.5); ix.push(k * 4, k * 4 + 1, k * 4 + 2, k * 4, k * 4 + 2, k * 4 + 3); });
    const sg = new THREE.BufferGeometry(); sg.setAttribute('position', new THREE.Float32BufferAttribute(p, 3)); sg.setAttribute('uv', new THREE.Float32BufferAttribute(u, 2)); sg.setIndex(ix);
    W.signMat = new THREE.MeshBasicMaterial({ map: t, side: THREE.DoubleSide }); scene.add(new THREE.Mesh(sg, W.signMat));
  }

  /* ---- Alborz-Gebirge im Norden ---- */
  const tg = new THREE.PlaneGeometry(W.sx + 1600, 620, 96, 34).rotateX(-Math.PI / 2), tp = tg.attributes.position, tc = new Float32Array(tp.count * 3);
  const vn = (x, z) => { const xi = Math.floor(x), zi = Math.floor(z), fx = x - xi, fz = z - zi, sx = fx * fx * (3 - 2 * fx), sz = fz * fz * (3 - 2 * fz); return (hash(xi, zi) * (1 - sx) + hash(xi + 1, zi) * sx) * (1 - sz) + (hash(xi, zi + 1) * (1 - sx) + hash(xi + 1, zi + 1) * sx) * sz; };
  for (let i = 0; i < tp.count; i++) {
    const x = tp.getX(i) + W.sx / 2, z = tp.getZ(i) - 321, d = clamp((-11 - z) / 600, 0, 1), n = vn(x * 0.008, z * 0.008) * 0.6 + vn(x * 0.021, z * 0.021) * 0.3 + vn(x * 0.06, z * 0.06) * 0.1;
    const h = Math.pow(d, 1.25) * 260 * (0.45 + n); tp.setXYZ(i, x, h - 0.05, z);
    const c = h > 120 ? C(0xf2f5f8) : h > 70 ? C(0x8d857a) : h > 22 ? C(0x93805f) : C(0xa8946e), k = 0.85 + n * 0.3; tc.set([c[0] * k, c[1] * k, c[2] * k], i * 3);
  }
  tg.setAttribute('color', new THREE.BufferAttribute(tc, 3)); tg.computeVertexNormals();
  const tm = new THREE.Mesh(tg, new THREE.MeshStandardMaterial({ vertexColors: true, flatShading: true, roughness: 1 })); tm.receiveShadow = true; scene.add(tm);

  /* ---- Karte ---- */
  const S = W.mapS, O = W.mapO, mc = document.createElement('canvas'); mc.width = Math.ceil((W.sx + O * 2) * S); mc.height = Math.ceil((W.sz + O * 2) * S); const c = mc.getContext('2d');
  c.fillStyle = '#1a1d24'; c.fillRect(0, 0, mc.width, mc.height); c.fillStyle = '#4b505b'; c.fillRect((O - 11) * S, (O - 11) * S, (W.sx + 22) * S, (W.sz + 22) * S);
  const KC = { gen: '#262a33', park: '#2f6b3a', laleh: '#2f6b3a', mellat: '#2f6b3a', niavaran: '#2f6b3a', lake: '#2a6d8f', azadi: '#3c7d46', stadium: '#555a66', milad: '#2f6b3a', uni: '#356a3c', golestan: '#356a3c' };
  for (const b of W.blocks) { c.fillStyle = KC[b.kind] || '#30343e'; c.fillRect((b.x0 + O) * S, (b.z0 + O) * S, (b.x1 - b.x0) * S, (b.z1 - b.z0) * S); }
  c.fillStyle = '#737a88'; for (let i = 0; i <= N; i++) for (let j = 0; j <= N; j++) { if (hasH(i, j) && AVZ.includes(j)) c.fillRect((W.xs[i] + O) * S, (W.zs[j] - 11 + O) * S, (W.xs[i + 1] - W.xs[i]) * S, 22 * S); if (hasV(i, j) && AVX.includes(i)) c.fillRect((W.xs[i] - 11 + O) * S, (W.zs[j] + O) * S, 22 * S, (W.zs[j + 1] - W.zs[j]) * S); }
  for (const b of W.buildings) { c.fillStyle = b.style === 2 ? '#8a7350' : b.style === 1 ? '#7d8087' : '#5c606b'; c.fillRect((b.x - b.w / 2 + O) * S, (b.z - b.d / 2 + O) * S, b.w * S, b.d * S); }
  c.fillStyle = '#f2b01e'; for (const k of ['azadi', 'milad', 'stadium']) if (P[k]) { c.beginPath(); c.arc((P[k].x + O) * S, (P[k].z + O) * S, 7, 0, 7); c.fill(); }
  W.map = mc;
}
