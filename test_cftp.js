// Tests for cftp.js. Run with: node test_cftp.js
const T = require('./tilings.js');
const C = require('./cftp.js');

const ALL = new Set(T.TYPE_ORDER);
const noV = new Set(T.TYPE_ORDER.filter(t => t !== 'V'));
const ben = (a, b) => T.benzelCells(a, b);
const tri = n => T.triangleCells(n);

let fail = 0;
function check(label, got, want) {
  const ok = got === want; if (!ok) fail++;
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${String(label).padEnd(44)} ${got}${ok ? '' : '  (expected ' + want + ')'}`);
}
function note(label, v) { console.log(`     ${String(label).padEnd(44)} ${v}`); }

// mulberry32. NOT the generator in test.js: that one computes s * 1103515245,
// which exceeds 2^53 and so loses precision in a double. It is good enough for
// wandering around the move graph, but it visibly biases CFTP -- with it the
// uniformity test below fails by 41%. Everything here uses 32-bit integer ops.
function mkrng(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0; a = a + 0x6D2B79F5 | 0;
    let t = Math.imul(a ^ a >>> 15, 1 | a);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
}

// ---------------------------------------------------------------------------
console.log('Region sanity (against the counts in test.js)');
check('(5,6)-benzel, all tiles', T.makeCounter(T.buildRegion(ben(5,6), ALL)).total(), 84);
check('(4,5)-benzel, no V', T.makeCounter(T.buildRegion(ben(4,5), noV)).total(), 6);

// ---------------------------------------------------------------------------
console.log('\nWindow deltas are local: every flip moves summed |dH| by 108 in');
console.log('all three colours together, matching test.js');
{
  const R = T.buildRegion(ben(5,7), ALL);
  const D = [0,1,2].map(c => C.windowDeltas(R, c));
  const rng = mkrng(7);
  const tileOf = T.makeCounter(R).sample('uniform', rng);
  const seen = new Set();
  let moves = 0;
  for (let m = 0; m < 300; m++) {
    const av = T.availableMoves(R, tileOf);
    if (!av.length) break;
    const [wi, k] = av[Math.floor(rng() * av.length)];
    const w = R.windows[wi];
    const from = T.currentPairIndex(R, w, tileOf);
    let d = 0;
    for (let c = 0; c < 3; c++) for (const [, x] of C.moveDelta(D[c], wi, from, k)) d += Math.abs(x);
    seen.add(d); moves++;
    T.applyPair(R, tileOf, w, k);
  }
  check(`(5,7)-benzel, ${moves} moves`, [...seen].join(','), '108');
}

// ---------------------------------------------------------------------------
console.log('\nBottom and top do not depend on where the descent starts');
for (const [name, cells, allowed] of [['(5,6) noV', ben(5,6), noV],
                                      ['(6,6) noV', ben(6,6), noV],
                                      ['(6,8) noV', ben(6,8), noV]]) {
  const R = T.buildRegion(cells, allowed);
  const D = C.windowDeltas(R, C.GREEN);
  const counter = T.makeCounter(R);
  const keys = new Set(), tops = new Set();
  for (let s = 1; s <= 6; s++) {
    const st = counter.sample('uniform', mkrng(s * 101));
    keys.add(C.extremeTiling(R, D, st, true).tileOf.join(','));
    tops.add(C.extremeTiling(R, D, st, false).tileOf.join(','));
  }
  check(`${name}: distinct bottoms from 6 starts`, keys.size, 1);
  check(`${name}: distinct tops from 6 starts`, tops.size, 1);
}

// ---------------------------------------------------------------------------
console.log('\nCFTP coalesces with the sandwich intact (benzel + noV)');
for (const [name, cells] of [['(5,6)', ben(5,6)], ['(6,6)', ben(6,6)],
                             ['(6,8)', ben(6,8)], ['(7,7)', ben(7,7)],
                             ['(9,9)', ben(9,9)]]) {
  const R = T.buildRegion(cells, noV);
  const res = C.run(R, {rng: mkrng(2024), colour: C.GREEN});
  check(`${name} noV: coalesced`, !res.error, true);
  if (res.error) { note('reason', res.error); continue; }
  const bad = [...res.tileOf].some((p, i) => p < 0 || !R.P[p].cells.includes(i));
  check(`${name} noV: output is a valid tiling`, !bad, true);
  note('T at coalescence', res.T);
}

// ---------------------------------------------------------------------------
console.log('\nThe sample is uniform ((4,5)-benzel noV has 6 tilings)');
{
  const R = T.buildRegion(ben(4,5), noV);
  const D = C.windowDeltas(R, C.GREEN);
  const counts = new Map();
  const rng = mkrng(99);
  const runs = 24000;
  for (let i = 0; i < runs; i++) {
    const res = C.run(R, {rng, colour: C.GREEN, delta: D});
    if (res.error) { counts.set('ERR', (counts.get('ERR') || 0) + 1); continue; }
    const k = res.tileOf.join(',');
    counts.set(k, (counts.get(k) || 0) + 1);
  }
  check('distinct tilings produced', counts.size, 6);
  const exp = runs / 6;
  let chi2 = 0;
  for (const n of counts.values()) chi2 += (n - exp) * (n - exp) / exp;
  // 5 degrees of freedom; 20.5 is the 0.999 point, so a correct sampler
  // fails this once in a thousand runs
  check('chi-square against uniform below 20.5', chi2 < 20.5, true);
  note('chi-square (5 df)', chi2.toFixed(2));
  note('counts', [...counts.values()].sort((a, b) => a - b).join(' '));
}

// ---------------------------------------------------------------------------
console.log('\nKnown-bad settings are reported, not silently sampled');
for (const [name, cells, allowed] of [['(6,6) all tiles', ben(6,6), ALL],
                                      ['T_6 noV', tri(6), noV],
                                      ['T_6 all tiles', tri(6), ALL]]) {
  const R = T.buildRegion(cells, allowed);
  const res = C.run(R, {rng: mkrng(5), colour: C.GREEN, capT: 1 << 16});
  note(`${name}`, res.error ? res.error : `coalesced at T=${res.T}`);
}

console.log(fail ? `\n${fail} FAILED` : '\nall tests passed');
process.exit(fail ? 1 : 0);
