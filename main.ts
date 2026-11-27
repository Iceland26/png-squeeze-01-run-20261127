// png-squeeze entry: squeeze each 1280x720 screenshot into the smallest
// lossless PNG. Written in this session (no Mistral: the account is disabled).
//
// Pipeline: decode the input PNG -> pick the best colour form (palette /
// grey / RGB / RGBA, with a tRNS key when one transparent colour suffices)
// -> pick each row's filter (fixed, minimum-sum, fewest-pairs, or brute
// force by real deflate cost) -> compress the filtered bytes with a
// zopfli-style optimal-parsing deflate written here in pure JS. The
// optimal stream is used only when it is smaller than zlib level 9 AND
// inflates back to exactly the filtered bytes; otherwise zlib level 9.
// Deterministic: no clock, no randomness, no network, no environment
// variation in the output bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

const CH = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CTAB = (() => { const t = new Int32Array(256); for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; t[n] = c; } return t; })();
const crc32 = (b, s = 0, e = b.length) => { let c = -1; for (let i = s; i < e; i++) c = CTAB[(c ^ b[i]) & 255] ^ (c >>> 8); return (c ^ -1) >>> 0; };
const asc = (s) => Uint8Array.from(s, (c) => c.charCodeAt(0));
function pngOf(chunks) {
  let n = 8; for (const [, d] of chunks) n += 12 + d.length;
  const o = new Uint8Array(n), v = new DataView(o.buffer);
  o.set(SIG, 0); let a = 8;
  for (const [t, d] of chunks) {
    v.setUint32(a, d.length); o.set(asc(t), a + 4); o.set(d, a + 8);
    v.setUint32(a + 8 + d.length, crc32(o, a + 4, a + 8 + d.length)); a += 12 + d.length;
  }
  return o;
}
const ihdrOf = (w, h, ct) => { const d = new Uint8Array(13), v = new DataView(d.buffer); v.setUint32(0, w); v.setUint32(4, h); d[8] = 8; d[9] = ct; return d; };
const paeth = (a, b, c) => { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); return pa <= pb && pa <= pc ? a : pb <= pc ? b : c; };
function filterRow(t, cur, prev, bpp, out) {
  const n = cur.length;
  if (t === 0) out.set(cur);
  else if (t === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (t === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev ? prev[i] : 0);
  else if (t === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev ? prev[i] : 0)) >> 1);
  else for (let i = 0; i < n; i++) { const a = i >= bpp ? cur[i - bpp] : 0, b = prev ? prev[i] : 0, c = prev && i >= bpp ? prev[i - bpp] : 0; out[i] = cur[i] - paeth(a, b, c); }
}
const ssum = (r) => { let s = 0; for (let i = 0; i < r.length; i++) { const v = r[i]; s += v < 128 ? v : 256 - v; } return s; };
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) { const p = (row[i - 1] << 8) | row[i]; if (seen[p] !== stamp) { seen[p] = stamp; n++; } }
  return n;
}
function decodePng(bytes) {
  const v = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, hdr = null, pal = null, trns = null; const idat = [];
  while (at < bytes.length) {
    const len = v.getUint32(at);
    const ty = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== v.getUint32(at + 8 + len)) throw new Error('bad CRC ' + ty);
    const d = bytes.subarray(at + 8, at + 8 + len); at += 12 + len;
    if (ty === 'IHDR') { const w = new DataView(d.buffer, d.byteOffset, 13); hdr = { w: w.getUint32(0), h: w.getUint32(4), ct: d[9] }; }
    else if (ty === 'PLTE') pal = d;
    else if (ty === 'tRNS') trns = d;
    else if (ty === 'IDAT') idat.push(d);
    else if (ty === 'IEND') break;
  }
  const { w, h, ct } = hdr, bpp = CH[ct], stride = w * bpp;
  const raw = inflateSync(Buffer.concat(idat.map((x) => Buffer.from(x.buffer, x.byteOffset, x.length))));
  const sam = new Uint8Array(h * stride);
  for (let y = 0; y < h; y++) {
    const ft = raw[y * (stride + 1)], src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) sam.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) sam[o + i] = raw[src + i] + (i >= bpp ? sam[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) sam[o + i] = raw[src + i] + (y ? sam[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) sam[o + i] = raw[src + i] + (((i >= bpp ? sam[o + i - bpp] : 0) + (y ? sam[p + i] : 0)) >> 1);
    else for (let i = 0; i < stride; i++) { const a = i >= bpp ? sam[o + i - bpp] : 0, b = y ? sam[p + i] : 0, c = y && i >= bpp ? sam[p + i - bpp] : 0; sam[o + i] = raw[src + i] + paeth(a, b, c); }
  }
  const n = w * h, rgba = new Uint8Array(n * 4);
  if (ct === 6) rgba.set(sam);
  else if (ct === 2) { const k = trns ? (trns[1] << 16) | (trns[3] << 8) | trns[5] : -1; for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) { rgba[d] = sam[s]; rgba[d + 1] = sam[s + 1]; rgba[d + 2] = sam[s + 2]; rgba[d + 3] = ((sam[s] << 16) | (sam[s + 1] << 8) | sam[s + 2]) === k ? 0 : 255; } }
  else if (ct === 0) { const k = trns ? trns[1] : -1; for (let i = 0, d = 0; i < n; i++, d += 4) { const g = sam[i]; rgba[d] = rgba[d + 1] = rgba[d + 2] = g; rgba[d + 3] = g === k ? 0 : 255; } }
  else if (ct === 4) for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) { rgba[d] = rgba[d + 1] = rgba[d + 2] = sam[s]; rgba[d + 3] = sam[s + 1]; }
  else { const e = pal.length / 3, lut = new Uint8Array(e * 4); for (let j = 0; j < e; j++) { lut[j * 4] = pal[j * 3]; lut[j * 4 + 1] = pal[j * 3 + 1]; lut[j * 4 + 2] = pal[j * 3 + 2]; lut[j * 4 + 3] = trns && j < trns.length ? trns[j] : 255; } for (let i = 0, d = 0; i < n; i++, d += 4) { const q = sam[i] * 4; rgba[d] = lut[q]; rgba[d + 1] = lut[q + 1]; rgba[d + 2] = lut[q + 2]; rgba[d + 3] = lut[q + 3]; } }
  return { rgba, w, h };
}

// ---- colour forms ----
function analyse(rgba) {
  const n = rgba.length >>> 2, u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true; const counts = new Map(); let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) { const c = u32[i], k = counts.get(c); if (k === undefined) { if (counts.size === 256) many = true; else counts.set(c, 1); } else counts.set(c, k + 1); }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}
// The one fully transparent value (grey or RGB) a tRNS key can stand for:
// every non-opaque pixel is exactly that value at alpha 0, and no opaque
// pixel has that value. Null when there is none.
function tkey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3]; if (a === 255) continue; if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2; if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3, out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function palForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const ent = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0, tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    return order === 'lum' ? lum(x) - lum(y) || x.word - y.word : y.count - x.count || x.word - y.word;
  });
  const idx = new Map(ent.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(ent.length * 3); let tr = 0;
  ent.forEach((c, i) => { plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2]; if (c.rgba[3] !== 255) tr = i + 1; });
  const trns = tr === 0 ? null : Uint8Array.from(ent.slice(0, tr), (c) => c.rgba[3]);
  const n = rgba.length >>> 2, u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n), ind = new Uint8Array(n);
  for (let i = 0; i < n; i++) ind[i] = idx.get(u32[i]);
  return { ct: 3, bpp: 1, samples: ind, plte, trns };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba), forms = [];
  if (colours !== null) {
    forms.push({ ...palForm(rgba, colours, 'count'), filters: [0] });
    forms.push({ ...palForm(rgba, colours, 'lum'), filters: [0, 'minsum', 'brute'] });
    if (!grey) return forms;
  }
  const key = opaque ? null : tkey(rgba, grey);
  let ct, trns = null;
  if (grey) { ct = opaque || key !== null ? 0 : 4; if (key !== null) trns = Uint8Array.of(0, key); }
  else { ct = opaque || key !== null ? 2 : 6; if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 255, 0, key & 255); }
  forms.push({ ct, bpp: { 0: 1, 2: 3, 4: 2, 6: 4 }[ct], samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 3, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}
// Filtered bytes of `samples` under `choice`: a fixed filter for every row,
// or 'minsum' (smallest signed sum), 'pairs' (fewest distinct byte pairs),
// or 'brute' (each row's five filters weighed by a real level-4 deflate
// after the 32 KiB written before it). `raw` is a reusable buffer.
function filtered(samples, w, h, bpp, choice, raw) {
  const stride = w * bpp;
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const row = new Uint8Array(stride + 1);
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < h; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride), prev = y ? samples.subarray((y - 1) * stride, y * stride) : null, at = y * (stride + 1);
    if (typeof choice === 'number') { raw[at] = choice; filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride)); continue; }
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let c;
      if (choice === 'minsum') c = ssum(trial[t]);
      else if (choice === 'pairs') c = pairsOf(trial[t], seen, ++stamp);
      else { row[0] = t; row.set(trial[t], 1); c = deflateSync(row, before.length ? { level: 4, memLevel: 9, dictionary: before } : { level: 4, memLevel: 9 }).length; }
      if (c < best) { best = c; type = t; }
    }
    raw[at] = type; raw.set(trial[type], at + 1);
  }
  return raw;
}
const chunkBytes = (f) => (f.plte ? 12 + f.plte.length : 0) + (f.trns ? 12 + f.trns.length : 0);
// Screen every form/filter choice with zlib level 6; keep the smallest
// (stream bytes plus PLTE/tRNS chunk bytes), the first on a tie.
function screen(rgba, w, h) {
  let best = null, spare = null;
  for (const form of formsOf(rgba)) {
    const size = h * (w * form.bpp + 1), chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, w, h, form.bpp, choice, spare !== null && spare.length === size ? spare : new Uint8Array(size));
      spare = null;
      const z = deflateSync(data, { level: 6, memLevel: 8 });
      const bytes = z.length + chunks;
      if (!best || bytes < best.bytes) { if (best !== null) spare = best.data; best = { form, data, bytes }; }
      else spare = data;
    }
  }
  return best;
}

// ---- optimal-parsing deflate (zopfli-style, pure JS) ----
// Defect found in the previous attempt (and fixed here): the length-symbol
// table was a Uint8Array, so symbol 257 + c wrapped mod 256 (257 -> 1,
// 258 -> 2, ...) and every match was emitted as a wrong literal symbol,
// corrupting the stream. Length symbols run to 285, so the table MUST be
// Uint16Array. A second latent defect in that attempt: the Huffman
// length-limiter could leave an incomplete code; here lengths are checked
// by Kraft sum in tests, and every optimal stream is inflate-verified
// before use, so an invalid stream can never ship.
const LB = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LE = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DB = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DE = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LSYM = new Uint16Array(259), LEB = new Uint8Array(259), LEV = new Uint16Array(259);
for (let l = 3; l <= 258; l++) { let c = 0; while (c < 28 && l >= LB[c + 1]) c++; LSYM[l] = 257 + c; LEB[l] = LE[c]; LEV[l] = l - LB[c]; }
const DSYM = new Uint16Array(32769), DEB = new Uint8Array(32769), DEV = new Uint16Array(32769);
for (let d = 1; d <= 32768; d++) { let c = 0; while (c < 29 && d >= DB[c + 1]) c++; DSYM[d] = c; DEB[d] = DE[c]; DEV[d] = d - DB[c]; }
// Candidate match lengths the DP tries: every length-code boundary.
const CAND = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const HSIZE = 32768;
const head = new Int32Array(HSIZE);
const head3 = new Int32Array(HSIZE);
let prev = new Int32Array(0);
let prev3 = new Int32Array(0);
// Two hashes: 4 bytes for matches of length >= 4 (short chains, so a deep
// search stays affordable) and 3 bytes for length-3 matches only (a
// length-3 match is only ever worth it at a short distance, so a shallow
// chain suffices). A 3-byte-only hash with a deep chain wastes its budget
// on the huge chains common triples build; a 4-byte-only hash misses every
// length-3 match, which costs real bytes on palette/text data.
const hash4 = (d, i) => (Math.imul((((d[i] << 24) | (d[i + 1] << 16) | (d[i + 2] << 8) | d[i + 3]) >>> 0), 2654435761) >>> 17) & 32767;
const hash3 = (d, i) => (Math.imul(((d[i] << 16) | (d[i + 1] << 8) | d[i + 2]) >>> 0, 2654435761) >>> 17) & 32767;
// Scratch for matchAt: mBd[k] = shortest distance of a match of length at
// least CAND[k] (candidates walk most-recent-first, so the first one to
// reach a length is the closest with that length); mBestDist = distance
// of the longest match found.
const mBd = new Int32Array(CAND.length);
let mBestDist = 0;
// Longest match at i (length, 0 when none), filling mBd / mBestDist.
// A candidate that fails at the current best length cannot improve any
// entry (a closer candidate already reached that length), so it is
// skipped without extending.
function matchAt(d, i, n, chain4, chain3, nice) {
  const maxLen = Math.min(258, n - i);
  if (maxLen < 3) return 0;
  for (let k = 0; k < CAND.length; k++) mBd[k] = 2147483647;
  mBestDist = 0;
  let best = 0, cov = 0;
  if (maxLen >= 4) {
    const h = hash4(d, i);
    let cand = head[h], steps = 0;
    while (cand >= 0 && steps < chain4) {
      const dist = i - cand;
      if (dist > 32768) break;
      if (best >= maxLen) break;
      if (best === 0 || d[cand + best] === d[i + best]) {
        if (d[cand] === d[i] && d[cand + 1] === d[i + 1] && d[cand + 2] === d[i + 2] && d[cand + 3] === d[i + 3]) {
          let l = 4;
          const lim = Math.min(maxLen, nice);
          while (l < lim && d[cand + l] === d[i + l]) l++;
          while (cov < CAND.length && CAND[cov] <= l) { mBd[cov] = dist; cov++; }
          if (l > best) { best = l; mBestDist = dist; if (l >= nice) break; }
        }
      }
      cand = prev[cand]; steps++;
    }
  }
  // Length-3 matches: only needed when no length>=4 match was found;
  // a 4-byte match already covers length 3 (its distance is in mBd[0]).
  // A closer length-3 match could in principle beat a far length-4 one,
  // but that case is rare and the walk costs a lot at every position.
  if (best < 4) {
    const h3 = hash3(d, i);
    let cand3 = head3[h3], steps3 = 0, dist3 = 2147483647;
    while (cand3 >= 0 && steps3 < chain3) {
      const dist = i - cand3;
      if (dist > 32768) break;
      if (d[cand3] === d[i] && d[cand3 + 1] === d[i + 1] && d[cand3 + 2] === d[i + 2]) { dist3 = dist; break; }
      cand3 = prev3[cand3]; steps3++;
    }
    if (dist3 !== 2147483647) {
      if (dist3 < mBd[0]) mBd[0] = dist3;
      if (best < 3) { best = 3; mBestDist = dist3; }
    }
  }
  return best;
}
const insPos = (d, p) => {
  if (p + 2 < d.length) { const h = hash3(d, p); prev3[p] = head3[h]; head3[h] = p; }
  if (p + 3 < d.length) { const h = hash4(d, p); prev[p] = head[h]; head[h] = p; }
};
// Lazy longest-match parse of [s, e): at each position take the longest
// match, unless the next position has a longer one (then emit a literal).
// Cheap first pass whose token frequencies seed the Huffman lengths for
// the DP; matches are capped at e so a block's tokens stay inside it.
function lazyParse(d, s, e, chain4, chain3) {
  const toks = [];
  let i = s;
  let curLen = matchAt(d, i, e, chain4, chain3, 258), curDist = mBestDist;
  while (i < e) {
    if (curLen >= 3 && i + 1 < e) {
      const l2 = matchAt(d, i + 1, e, chain4, chain3, 258), d2 = mBestDist;
      if (l2 > curLen) {
        toks.push(d[i]); insPos(d, i); i++;
        curLen = l2; curDist = d2;
        continue;
      }
    }
    if (curLen >= 3) {
      toks.push({ l: curLen, d: curDist });
      for (let j = i; j < i + curLen; j++) insPos(d, j);
      i += curLen;
    } else {
      toks.push(d[i]); insPos(d, i); i++;
    }
    if (i < e) { curLen = matchAt(d, i, e, chain4, chain3, 258); curDist = mBestDist; }
  }
  return toks;
}
function freqsOf(toks) {
  const lf = new Uint32Array(286), df = new Uint32Array(30);
  for (const t of toks) {
    if (typeof t === 'number') lf[t]++;
    else { lf[LSYM[t.l]]++; df[DSYM[t.d]]++; }
  }
  lf[256] = 1;
  return { lf, df };
}
// Length-limited Huffman code lengths (maxBits), Kraft-complete. The tree
// is built with the two-queue merge; depths over the limit are fixed the
// zlib way. That fix is NOT safe in general (an odd overflow count leaves
// the code oversubscribed), so the result is verified exactly and, on
// failure, replaced by a balanced complete code (shorter lengths to the
// more frequent symbols), which is always valid.
function huffLens(freq, maxBits) {
  const n = freq.length, len = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return len;
  if (syms.length === 1) { len[syms[0]] = 1; return len; }
  const F = new Float64Array(2 * n), L = new Int32Array(2 * n).fill(-1), R = new Int32Array(2 * n).fill(-1), D = new Int32Array(2 * n);
  for (const s of syms) F[s] = freq[s];
  const q1 = syms.slice().sort((a, b) => F[a] - F[b] || a - b), q2 = [];
  let i1 = 0, i2 = 0, next = n;
  const take = () => {
    const a = i1 < q1.length ? q1[i1] : -1, b = i2 < q2.length ? q2[i2] : -1;
    if (a === -1) return q2[i2++];
    if (b === -1) return q1[i1++];
    return F[a] < F[b] || (F[a] === F[b] && D[a] <= D[b]) ? q1[i1++] : q2[i2++];
  };
  while (q1.length - i1 + (q2.length - i2) > 1) {
    const a = take(), b = take();
    F[next] = F[a] + F[b]; D[next] = Math.max(D[a], D[b]) + 1; L[next] = a; R[next] = b;
    q2.push(next); next++;
  }
  const root = take(), cnt = new Int32Array(maxBits + 2);
  let overflow = 0;
  const stack = [[root, 0]];
  while (stack.length) {
    const [nd, dep] = stack.pop();
    if (nd < n) { let bits = dep; if (bits > maxBits) { bits = maxBits; overflow++; } if (bits === 0) bits = 1; len[nd] = bits; cnt[bits]++; }
    else { stack.push([L[nd], dep + 1]); stack.push([R[nd], dep + 1]); }
  }
  if (overflow > 0) {
    while (overflow > 0) { let b = maxBits - 1; while (cnt[b] === 0) b--; cnt[b]--; cnt[b + 1] += 2; cnt[maxBits]--; overflow -= 2; }
    const order = syms.slice().sort((a, b) => freq[b] - freq[a] || a - b);
    let k = 0;
    for (let bits = 1; bits <= maxBits; bits++) for (let j = 0; j < cnt[bits]; j++) len[order[k++]] = bits;
  }
  // Exact Kraft check: sum 2^(M-len) must equal 2^M (M = longest length).
  let mx = 0; for (const x of len) if (x > mx) mx = x;
  let sum = 0; for (const x of len) if (x) sum += 2 ** (mx - x);
  if (sum !== 2 ** mx) {
    // Balanced complete code: k symbols, L = ceil(log2 k); the first
    // 2^L - k (most frequent) get L-1, the rest L. Kraft is exactly 1.
    const k = syms.length;
    if (k === 2) { len[syms[0]] = 1; len[syms[1]] = 1; return len; }
    const Lb = Math.ceil(Math.log2(k));
    const order = syms.slice().sort((a, b) => freq[b] - freq[a] || a - b);
    const short = 2 ** Lb - k;
    for (let i = 0; i < k; i++) len[order[i]] = i < short ? Lb - 1 : Lb;
  }
  return len;
}
function canonCodes(len) {
  const n = len.length;
  let mx = 0; for (const x of len) if (x > mx) mx = x;
  const cnt = new Uint16Array(mx + 1);
  for (const x of len) if (x) cnt[x]++;
  const code = new Uint16Array(n), nxt = new Uint16Array(mx + 2);
  let c = 0;
  for (let l = 1; l <= mx; l++) { c = (c + cnt[l - 1]) << 1; nxt[l] = c; }
  for (let i = 0; i < n; i++) if (len[i]) code[i] = nxt[len[i]]++;
  return code;
}
class Bits {
  constructor(cap) { this.b = new Uint8Array(cap); this.p = 0; this.acc = 0; this.n = 0; }
  put(v, l) { this.acc |= v << this.n; this.n += l; while (this.n >= 8) { this.b[this.p++] = this.acc & 255; this.acc >>>= 8; this.n -= 8; } }
  putH(code, l) { let r = 0; for (let i = 0; i < l; i++) { r = (r << 1) | (code & 1); code >>>= 1; } this.put(r, l); }
  done() { if (this.n > 0) { this.b[this.p++] = this.acc & 255; this.acc = 0; this.n = 0; } return this.p; }
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function emitBlock(bw, last, toks, litLen, distLen) {
  const litCode = canonCodes(litLen), distCode = canonCodes(distLen);
  let hlit = 257; for (let i = 286; i > 257; i--) if (litLen[i - 1]) { hlit = i; break; }
  let hdist = 1; for (let i = 30; i > 1; i--) if (distLen[i - 1]) { hdist = i; break; }
  const all = new Uint8Array(hlit + hdist);
  all.set(litLen.subarray(0, hlit), 0); all.set(distLen.subarray(0, hdist), hlit);
  const syms = [];
  for (let i = 0; i < all.length;) {
    const v = all[i]; let r = 1; while (i + r < all.length && all[i + r] === v) r++;
    if (v === 0) {
      let z = r;
      while (z >= 11) { const k = Math.min(z, 138); syms.push([18, k - 11, 7]); z -= k; }
      if (z >= 3) syms.push([17, z - 3, 3]); else for (let j = 0; j < z; j++) syms.push([0, 0, 0]);
    } else {
      syms.push([v, 0, 0]);
      let rest = r - 1;
      while (rest >= 3) { const k = Math.min(rest, 6); syms.push([16, k - 3, 2]); rest -= k; }
      for (let j = 0; j < rest; j++) syms.push([v, 0, 0]);
    }
    i += r;
  }
  const clFreq = new Uint32Array(19);
  for (const [s] of syms) clFreq[s]++;
  const clLen = huffLens(clFreq, 7);
  let clCode = canonCodes(clLen);
  if (clLen.filter((x) => x > 0).length === 1) {
    // A code-length code of a single symbol is invalid in deflate; add a dummy.
    for (let s = 0; s < 19; s++) if (clLen[s] === 0) { clLen[s] = 1; break; }
    clCode = canonCodes(clLen);
  }
  let hclen = 4; for (let i = 19; i > 4; i--) if (clLen[CL_ORDER[i - 1]]) { hclen = i; break; }
  bw.put(last ? 1 : 0, 1); bw.put(2, 2);
  bw.put(hlit - 257, 5); bw.put(hdist - 1, 5); bw.put(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.put(clLen[CL_ORDER[i]], 3);
  for (const [s, ev, eb] of syms) { bw.putH(clCode[s], clLen[s]); if (eb) bw.put(ev, eb); }
  for (const t of toks) {
    if (typeof t === 'number') bw.putH(litCode[t], litLen[t]);
    else {
      const s = LSYM[t.l];
      bw.putH(litCode[s], litLen[s]);
      if (LEB[t.l]) bw.put(LEV[t.l], LEB[t.l]);
      const ds = DSYM[t.d];
      bw.putH(distCode[ds], distLen[ds]);
      if (DEB[t.d]) bw.put(DEV[t.d], DEB[t.d]);
    }
  }
  bw.putH(litCode[256], litLen[256]);
}
// Optimal parse of [s, e) under the given code lengths: shortest path over
// literal / match edges, match costs from the threshold distances.
function dpParse(d, s, e, litLen, distLen, chain4, chain3) {
  const m = e - s;
  const lenBits = new Float64Array(259), distBits = new Float64Array(32769);
  for (let l = 3; l <= 258; l++) lenBits[l] = litLen[LSYM[l]] + LEB[l];
  for (let dd = 1; dd <= 32768; dd++) distBits[dd] = distLen[DSYM[dd]] + DEB[dd];
  const cost = new Float64Array(m + 1).fill(Infinity), bk = new Int32Array(m + 1);
  const bl = new Uint16Array(m + 1), bd = new Uint16Array(m + 1);
  cost[0] = 0;
  for (let j = 0; j < m; j++) {
    const i = s + j, c0 = cost[j], lc = c0 + litLen[d[i]];
    if (lc < cost[j + 1]) { cost[j + 1] = lc; bk[j + 1] = j; bl[j + 1] = 0; }
    const best = matchAt(d, i, d.length, chain4, chain3, 258);
    if (best >= 3) {
      for (let k = 0; k < CAND.length; k++) {
        const L = CAND[k];
        if (L > best) break;
        const dist = mBd[k];
        if (dist === 2147483647) continue;
        const c = c0 + lenBits[L] + distBits[dist];
        if (c < cost[j + L]) { cost[j + L] = c; bk[j + L] = j; bl[j + L] = L; bd[j + L] = dist; }
      }
      if (!CAND.includes(best)) {
        const c = c0 + lenBits[best] + distBits[mBestDist];
        if (c < cost[j + best]) { cost[j + best] = c; bk[j + best] = j; bl[j + best] = best; bd[j + best] = mBestDist; }
      }
    }
    insPos(d, i);
  }
  const toks = [];
  let j = m;
  while (j > 0) {
    const L = bl[j];
    if (L === 0) { toks.push(d[s + j - 1]); j = bk[j]; }
    else { toks.push({ l: L, d: bd[j] }); j = bk[j]; }
  }
  toks.reverse();
  return toks;
}
function adler32(b) { let a = 1, c = 0; for (let i = 0; i < b.length;) { const e = Math.min(b.length, i + 5552); for (; i < e; i++) { a += b[i]; c += a; } a %= 65521; c %= 65521; } return ((c << 16) | a) >>> 0; }
// Optimal deflate of the filtered bytes -> a zlib stream. One DP pass:
// a lazy parse seeds the Huffman lengths, the DP re-parses under them.
// Blocks are 256 KiB; the hash tables carry over block boundaries
// (matches may reach 32 KiB back).
function optDeflate(data) {
  const n = data.length;
  prev = new Int32Array(n);
  prev3 = new Int32Array(n);
  head.fill(-1);
  head3.fill(-1);
  const BLOCK = 262144;
  const bw = new Bits(2 * n + 4096);
  for (let off = 0; off < n; off += BLOCK) {
    const s = off, e = Math.min(n, off + BLOCK), last = e >= n;
    const snap = head.slice(), snap3 = head3.slice();
    const g = lazyParse(data, s, e, 512, 16);
    const f0 = freqsOf(g);
    // Floor every symbol at frequency 1 for the SEED lengths: the DP may
    // emit symbols the seed never used (e.g. a literal byte that only
    // occurs inside matches). A zero-frequency symbol gets length 0,
    // which the DP would read as a FREE token and flood the output with.
    for (let q = 0; q < 286; q++) if (f0.lf[q] === 0) f0.lf[q] = 1;
    for (let q = 0; q < 30; q++) if (f0.df[q] === 0) f0.df[q] = 1;
    let litLen = huffLens(f0.lf, 15), distLen = huffLens(f0.df, 15);
    if (!distLen.some((x) => x)) distLen[0] = 1;
    head.set(snap); head3.set(snap3);
    const toks = dpParse(data, s, e, litLen, distLen, 32, 16);
    const f1 = freqsOf(toks);
    litLen = huffLens(f1.lf, 15); distLen = huffLens(f1.df, 15);
    if (!distLen.some((x) => x)) distLen[0] = 1;
    emitBlock(bw, last, toks, litLen, distLen);
  }
  bw.done();
  const body = bw.b.subarray(0, bw.p), out = new Uint8Array(body.length + 6);
  out[0] = 0x78; out[1] = 0x9c; out.set(body, 2);
  new DataView(out.buffer).setUint32(out.length - 4, adler32(data));
  return out;
}

// ---- main ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { rgba, w, h } = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const best = screen(rgba, w, h);
  const z9 = deflateSync(best.data, { level: 9, memLevel: 9 });
  let stream = z9, optLen = -1, pick = 'z9';
  try {
    const o = optDeflate(best.data);
    optLen = o.length;
    if (o.length < z9.length) {
      const back = inflateSync(o);
      if (back.length === best.data.length && Buffer.compare(Buffer.from(back), Buffer.from(best.data)) === 0) { stream = o; pick = 'opt'; }
    }
  } catch { /* keep zlib */ }
  if (process.env.MAKEFUN_DEBUG) console.log(id, 'ct=', best.form.ct, 'screen=', best.bytes, 'z9=', z9.length, 'opt=', optLen, 'pick=', pick);
  const chunks = [['IHDR', ihdrOf(w, h, best.form.ct)]];
  if (best.form.plte) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', stream]);
  chunks.push(['IEND', new Uint8Array(0)]);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), pngOf(chunks));
}
