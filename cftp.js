// cftp.js: monotone coupling from the past for stones-and-bones tilings.
//
// Written against tilings.js. Plain script, like tilings.js, so it works from
// static hosting and from file://; it also exports itself for Node.
//
// What this needs in order to be correct, and where each stands:
//
//   connected move graph   proved for ribbon tilings when one bone direction is
//                          forbidden (Sheffield); that is the "noV" setting.
//   unique bottom and top  verified by exhaustive search on benzels up to (7,7),
//                          and checked again at run time by extremeTiling.
//   monotone update        verified exhaustively on benzels + noV up to (7,7),
//                          NOT proved. run() therefore checks low <= high at
//                          every step and refuses to return a sample if it ever
//                          fails. That detects a violation on the trajectories
//                          actually used; it is not a proof of monotonicity for
//                          every state in between.
//
// With all three bone directions allowed, or on triangles, the update is known
// NOT to be monotone, so run() will usually report a violation. That is the
// honest outcome, not a bug.

(function (global) {
'use strict';

// In Node, tilings.js is a module. In the browser it is a plain script that must
// be loaded FIRST, from the same folder: its `function` declarations become
// globals, but its top-level `const` declarations (TYPE_ORDER and friends) do
// not, so they are read here as bare identifiers through the scope chain rather
// than off `window`.
//
// Resolved on first use, not at load time, so that loading cftp.js without
// tilings.js gives a clear message instead of a bare ReferenceError.
let T = null;
function ensure() {
  if (T) return T;
  if (typeof require !== 'undefined') { T = require('./tilings.js'); return T; }
  if (typeof buildRegion === 'undefined' || typeof TYPE_ORDER === 'undefined') {
    throw new Error('cftp.js needs tilings.js. Put tilings.js in the same folder ' +
                    'and load it first: <script src="tilings.js"></' + 'script>');
  }
  T = {
    TYPE_ORDER: TYPE_ORDER, color: color, ckey: ckey, vkey: vkey, vpos3: vpos3,
    triangleCells: triangleCells, benzelCells: benzelCells, buildRegion: buildRegion,
    makeCounter: makeCounter, currentPairIndex: currentPairIndex, applyPair: applyPair,
    availableMoves: availableMoves, heights3: heights3
  };
  return T;
}

const ORANGE = 0, GREEN = 1, PURPLE = 2;

// ---------------------------------------------------------------------------
// The single-colour height vector of a tiling: one integer per vertex,
// three times the true height (tilings.js scales by 3).
// ---------------------------------------------------------------------------
function colourVector(R, tileOf, colour) {
  ensure();
  const {H, has} = T.heights3(R, tileOf);
  const out = new Int32Array(R.verts.length);
  for (let v = 0; v < R.verts.length; v++) out[v] = has[v] ? H[3 * v + colour] : 0;
  return out;
}

// Pointwise order on height vectors.
function leq(a, b) {
  for (let i = 0; i < a.length; i++) if (a[i] > b[i]) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Window deltas.
//
// For a window w, the two (or three) fillings differ only inside w: every edge
// on w's outer boundary separates one of w's two tiles from a tile outside w,
// so it is a tile boundary whichever filling is in place, and the heights there
// do not move. So the height change of a flip is a property of the WINDOW
// ALONE and can be computed once, from the six cells on their own, with no
// tiling of the whole region.
//
// Returns delta[wi][k] = a sparse map (vertex index -> height change) giving
// filling k relative to filling 0.
//
// Getting this wrong is costly and silent: an early version of this code only
// filled in deltas for windows it happened to visit, which froze every other
// window, made the chain reducible, and meant CFTP simply never coalesced -
// with no error anywhere.
// ---------------------------------------------------------------------------
function windowDeltas(R, colour) {
  ensure();
  const vIndex = new Map();
  R.verts.forEach((v, i) => vIndex.set(T.vkey(v), i));
  const allTypes = new Set(T.TYPE_ORDER);
  const out = [];

  for (const w of R.windows) {
    const subCells = w.cells.map(i => R.cells[i]);
    const sub = T.buildRegion(subCells, allTypes);

    // locate each of the window's placements inside the 6-cell region
    const byKey = new Map();
    sub.P.forEach((pl, p) => {
      const key = pl.cells.map(i => T.ckey(sub.cells[i][0], sub.cells[i][1])).sort().join(' ');
      byKey.set(key, p);
    });
    const locate = p => {
      const key = R.P[p].cells.map(i => T.ckey(R.cells[i][0], R.cells[i][1])).sort().join(' ');
      const q = byKey.get(key);
      if (q === undefined) throw new Error('placement not found in window sub-region');
      return q;
    };

    const vecs = w.pairs.map(pair => {
      const subTileOf = new Int32Array(sub.N).fill(-1);
      for (const p of pair) {
        const q = locate(p);
        for (const c of sub.P[q].cells) subTileOf[c] = q;
      }
      return colourVector(sub, subTileOf, colour);
    });

    const base = vecs[0];
    out.push(vecs.map(vec => {
      const d = new Map();
      for (let v = 0; v < sub.verts.length; v++) {
        const diff = vec[v] - base[v];
        if (diff !== 0) d.set(vIndex.get(T.vkey(sub.verts[v])), diff);
      }
      return d;
    }));
  }
  return out;
}

// The change this move makes, as [vertexIndex, change] pairs. Empty if none.
function moveDelta(delta, wi, from, to) {
  const a = delta[wi][from], b = delta[wi][to], out = [];
  const keys = new Set([...a.keys(), ...b.keys()]);
  for (const v of keys) {
    const d = (b.get(v) || 0) - (a.get(v) || 0);
    if (d !== 0) out.push([v, d]);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Bottom and top: follow moves that lower (raise) the height everywhere they
// change it, until none is left. If the order has a unique minimum this lands
// on it whatever the starting tiling, which the caller can confirm by starting
// twice from different tilings.
// ---------------------------------------------------------------------------
function extremeTiling(R, delta, tileOf, down) {
  ensure();
  const cur = Int32Array.from(tileOf);
  let moved = true, steps = 0;
  while (moved) {
    moved = false;
    for (let wi = 0; wi < R.windows.length; wi++) {
      const w = R.windows[wi];
      const from = T.currentPairIndex(R, w, cur);
      if (from < 0) continue;
      for (let k = 0; k < w.pairs.length; k++) {
        if (k === from) continue;
        const d = moveDelta(delta, wi, from, k);
        if (!d.length) continue;
        const ok = down ? d.every(([, x]) => x < 0) : d.every(([, x]) => x > 0);
        if (ok) { T.applyPair(R, cur, w, k); moved = true; steps++; break; }
      }
      if (moved) break;
    }
  }
  return {tileOf: cur, steps};
}

// ---------------------------------------------------------------------------
// Coupling from the past.
//
// Randomness is indexed by ABSOLUTE time: stream[t] is the move used at time
// -(t+1), generated once and never regenerated. Doubling only appends to the
// far end, so every rerun replays the same recent past. Regenerating the
// stream on each doubling is the classic way to get a biased sampler that
// still looks like it works.
// ---------------------------------------------------------------------------
function run(R, opts) {
  ensure();
  opts = opts || {};
  const colour = opts.colour === undefined ? GREEN : opts.colour;
  const rng = opts.rng || Math.random;
  const capT = opts.capT || (1 << 26);
  const delta = opts.delta || windowDeltas(R, colour);

  let start = opts.start;
  if (!start) {
    const c = T.makeCounter(R);
    start = c.sample('first', rng);          // deterministic, no search
    if (!start) return {error: 'the region has no tiling'};
  }
  const bottom = extremeTiling(R, delta, start, true).tileOf;
  const top = extremeTiling(R, delta, start, false).tileOf;

  const gb = colourVector(R, bottom, colour), gt = colourVector(R, top, colour);
  if (!leq(gb, gt)) return {error: 'bottom is not below top: the order has more than one extreme'};
  if (leq(gt, gb)) return {tileOf: bottom, T: 0, unique: true, delta};

  const stream = [];
  for (let Tn = 1; Tn <= capT; Tn *= 2) {
    while (stream.length < Tn) {
      stream.push([Math.floor(rng() * R.windows.length), rng()]);
    }
    const lo = Int32Array.from(bottom), hi = Int32Array.from(top);
    const glo = colourVector(R, lo, colour), ghi = colourVector(R, hi, colour);

    for (let t = Tn - 1; t >= 0; t--) {
      const [wi, u] = stream[t];
      const w = R.windows[wi];
      const k = Math.min(w.pairs.length - 1, Math.floor(u * w.pairs.length));

      const loFrom = T.currentPairIndex(R, w, lo);
      if (loFrom >= 0 && loFrom !== k) {
        for (const [v, d] of moveDelta(delta, wi, loFrom, k)) glo[v] += d;
        T.applyPair(R, lo, w, k);
      }
      const hiFrom = T.currentPairIndex(R, w, hi);
      if (hiFrom >= 0 && hiFrom !== k) {
        for (const [v, d] of moveDelta(delta, wi, hiFrom, k)) ghi[v] += d;
        T.applyPair(R, hi, w, k);
      }
      // only coordinates this window can touch need rechecking
      for (const m of delta[wi]) for (const v of m.keys()) {
        if (glo[v] > ghi[v]) {
          return {error: 'monotonicity violated', window: wi, step: t, T: Tn, delta};
        }
      }
    }

    let same = true;
    for (let i = 0; i < R.N; i++) if (lo[i] !== hi[i]) { same = false; break; }
    if (same) return {tileOf: lo, T: Tn, steps: 2 * Tn - 1, delta};
  }
  return {error: 'no coalescence below the step cap', T: capT, delta};
}

// ---------------------------------------------------------------------------
// The same algorithm, but advanced a few steps at a time so a page can draw it.
//
//   s = session(R, {colour, rng})
//   s.ready            false while the window deltas are still being built
//   s.prepare()        build them (one call, may take a moment on big regions)
//   s.advance(n)       run up to n steps of the current pass
//   s.lo, s.hi         the two tilings, as tileOf arrays
//   s.T, s.left        current pass length, and steps remaining in it
//   s.passes           how many passes have been run
//   s.state            'running' | 'coalesced' | 'violated' | 'unique' | 'error'
//
// state 'violated' means the low chain rose above the high chain: monotonicity
// failed, so no sample is produced. See the note at the top of this file.
// ---------------------------------------------------------------------------
function session(R, opts) {
  ensure();
  opts = opts || {};
  const colour = opts.colour === undefined ? GREEN : opts.colour;
  const rng = opts.rng || Math.random;
  const capT = opts.capT || (1 << 26);

  const s = {
    ready: false, state: 'running', T: 0, left: 0, passes: 0,
    colour, message: '', violation: null, lo: null, hi: null, diff: 0
  };

  let delta = null, bottom = null, top = null, stream = [], t = -1;
  let glo = null, ghi = null;

  s.prepare = function () {
    delta = windowDeltas(R, colour);
    const counter = T.makeCounter(R);
    let start;
    try { start = counter.sample('first', rng); }
    catch (e) { s.state = 'error'; s.message = 'region too large to start from'; return s; }
    if (!start) { s.state = 'error'; s.message = 'this region has no tiling'; return s; }

    bottom = extremeTiling(R, delta, start, true).tileOf;
    top = extremeTiling(R, delta, start, false).tileOf;
    const gb = colourVector(R, bottom, colour), gt = colourVector(R, top, colour);
    if (!leq(gb, gt)) {
      s.state = 'error';
      s.message = 'the height order has more than one extreme here, so there is nothing to sandwich';
      return s;
    }
    s.ready = true;
    if (leq(gt, gb)) {
      s.lo = s.hi = bottom; s.state = 'unique'; s.diff = 0;
      s.message = 'this region has only one tiling';
      return s;
    }
    newPass(1);
    return s;
  };

  function newPass(len) {
    while (stream.length < len) stream.push([Math.floor(rng() * R.windows.length), rng()]);
    s.T = len; s.left = len; s.passes++;
    s.lo = Int32Array.from(bottom); s.hi = Int32Array.from(top);
    glo = colourVector(R, s.lo, colour); ghi = colourVector(R, s.hi, colour);
    t = len - 1;
    recount();
  }

  function recount() {
    let d = 0;
    for (let i = 0; i < R.N; i++) if (s.lo[i] !== s.hi[i]) d++;
    s.diff = d;
  }

  s.advance = function (n) {
    if (s.state !== 'running' || !s.ready) return s;
    for (let i = 0; i < n && t >= 0; i++, t--) {
      const [wi, u] = stream[t];
      const w = R.windows[wi];
      const k = Math.min(w.pairs.length - 1, Math.floor(u * w.pairs.length));

      const a = T.currentPairIndex(R, w, s.lo);
      if (a >= 0 && a !== k) {
        for (const [v, d] of moveDelta(delta, wi, a, k)) glo[v] += d;
        T.applyPair(R, s.lo, w, k);
      }
      const b = T.currentPairIndex(R, w, s.hi);
      if (b >= 0 && b !== k) {
        for (const [v, d] of moveDelta(delta, wi, b, k)) ghi[v] += d;
        T.applyPair(R, s.hi, w, k);
      }
      for (const m of delta[wi]) for (const v of m.keys()) {
        if (glo[v] > ghi[v]) {
          s.state = 'violated';
          s.left = t;                       // where it actually broke, not the stale value
          s.violation = {window: wi, cells: w.cells.slice(), step: s.T - t, vertex: v};
          s.message = 'monotonicity failed at step ' + (s.T - t) + ' of ' + s.T +
                      ' in this pass, so no sample is produced';
          recount();
          return s;
        }
      }
    }
    s.left = t + 1;
    recount();
    if (t < 0) {
      if (s.diff === 0) {
        s.state = 'coalesced';
        s.message = 'the two chains met: this tiling is an exact uniform sample';
      } else if (s.T * 2 > capT) {
        s.state = 'error';
        s.message = 'no coalescence below the step cap';
      } else {
        newPass(s.T * 2);
      }
    }
    return s;
  };

  return s;
}

const API = {ORANGE, GREEN, PURPLE, colourVector, leq, windowDeltas, moveDelta,
             extremeTiling, run, session};
// One namespace in the browser, so nothing generic (run, session) lands on window.
if (typeof module !== 'undefined') module.exports = API;
else global.CFTP = API;

})(typeof globalThis !== 'undefined' ? globalThis : this);
