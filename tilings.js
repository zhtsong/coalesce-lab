// tilings.js: the mathematics behind the stones-and-bones page.
//
// Everything between CORE-START and CORE-END was written and checked first
// (tiling counts for triangles and benzels, the height rule); only comments have
// been added since. The text import/export helpers after CORE-END are newer.
//
// Conventions used throughout
//   * Cells of the triangular grid are hexagons with axial coordinates (q, r).
//     The six neighbours of (q, r) are (q, r) + NBR[k].
//   * Cell colour is (q - r) mod 3: 0 = orange, 1 = green, 2 = purple.
//     Every tile covers one cell of each colour.
//   * Vertices of the hexagonal picture (corners shared by three cells) are named
//     ['U', q, r] or ['D', q, r]; see cellVertices.
//   * Heights are stored multiplied by 3, so the averages at stone centres stay integers.
//
// The file is a plain script (no modules), so it works from static hosting and from
// file://. At the bottom it also exports itself for Node, which the tests use.

/*CORE-START*/
const SQ3 = Math.sqrt(3);
// Axial offsets of the six neighbours of a cell.
const NBR = [[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
// Tile shapes, normalised so that (0,0) is the lexicographically smallest cell.
const SHAPES = {
  R:  [[0,0],[1,-1],[1,0]],   // right stone (down triangle in these coordinates)
  L:  [[0,0],[0,1],[1,0]],    // left stone  (up triangle)
  V:  [[0,0],[1,-1],[2,-2]],  // vertical bone
  Ri: [[0,0],[0,1],[0,2]],    // rising bone
  F:  [[0,0],[1,0],[2,0]]     // falling bone
};
const TYPE_ORDER = ['R','L','V','Ri','F'];
const TYPE_NAME = {R:'Right stone', L:'Left stone', V:'Vertical bone', Ri:'Rising bone', F:'Falling bone'};

// Colour class of a cell, and a string key for maps keyed by cell.
function color(q, r) { return (((q - r) % 3) + 3) % 3; }   // 0 orange, 1 green, 2 purple
function ckey(q, r) { return q + ',' + r; }

// T_n: the n(n+1)/2 cells with q, r >= 0 and q + r <= n - 1.
function triangleCells(n) {
  const out = [];
  for (let q = 0; q < n; q++) for (let r = 0; r < n - q; r++) out.push([q, r]);
  return out;
}
// Propp's (a,b)-benzel: barycentric (i,j,k), i+j+k=1, -(a-1) <= j-i, k-j, i-k <= b-1
// The loop runs over a box that is certainly large enough, keeps the points that
// satisfy the three inequalities, and converts (i, j, k) to axial (i + k - 1, -k).
function benzelCells(a, b) {
  const out = [], R = 2 * (a + b) + 3;
  for (let i = -R; i <= R; i++) for (let j = -R; j <= R; j++) {
    const k = 1 - i - j;
    if ([j - i, k - j, i - k].every(x => x >= -(a - 1) && x <= b - 1)) out.push([i + k - 1, -k]);
  }
  return out;
}

// Vertices of the hex grid = triangles of three mutually adjacent cells.
// ['U', q, r] is the triangle {(q,r), (q+1,r), (q,r+1)};
// ['D', q, r] is the triangle {(q+1,r), (q,r+1), (q+1,r+1)}.
// These are the six such triangles containing the cell (q, r).
function cellVertices(q, r) {
  return [['U',q,r],['U',q-1,r],['U',q,r-1],['D',q-1,r],['D',q,r-1],['D',q-1,r-1]];
}
function vkey(v) { return v[0] + v[1] + ',' + v[2]; }
// Position of a vertex, in axial coordinates multiplied by 3 (the triangle's centroid).
function vpos3(v) { return v[0] === 'U' ? [3*v[1]+1, 3*v[2]+1] : [3*v[1]+2, 3*v[2]+2]; }
// The two endpoints of the edge between adjacent cells c1 and c2.
function edgeVerts(c1, c2) {
  const a = cellVertices(c1[0], c1[1]), bs = new Set(cellVertices(c2[0], c2[1]).map(vkey));
  return a.filter(v => bs.has(vkey(v)));
}
// For directed edge u->v separating cells c1, c2: is c1 on the left?
// (Sign of a 2x2 cross product, computed in the same scaled axial coordinates.)
function c1IsLeft(u, v, c1) {
  const [ux, uy] = vpos3(u), [vx, vy] = vpos3(v);
  const cx = 3 * c1[0], cy = 3 * c1[1];
  return (vx - ux) * (cy - uy) - (vy - uy) * (cx - ux) > 0;
}
// Height increment for one step along a tile boundary: +1 in the coordinate of the
// colour on the left, -1 in the coordinate of the colour on the right.
function incVec(leftColor, rightColor) {
  const x = [0, 0, 0]; x[leftColor] += 1; x[rightColor] -= 1; return x;
}

// Everything the rest of the program needs to know about a region, computed once.
//   cells    cells sorted lexicographically by (q, r); a cell is referred to by its index here
//   P        every placement of an allowed tile inside the region: {type, cells: [i, j, k]}
//   byMin    byMin[i] = placements whose smallest cell index is i (used by the DP)
//   maxSpan  largest (biggest index - smallest index) over placements: the DP frontier width
//   windows  6-cell flip windows: {cells, pairs}, pairs = the two-tile tilings of the window
//   winOf    winOf[p] = windows in which placement p takes part
//   verts, edges, base   the vertex/edge graph used for heights (base = height-zero vertex)
function buildRegion(cellList, allowed) {
  const cells = cellList.slice().sort((A, B) => A[0] - B[0] || A[1] - B[1]);
  const N = cells.length, index = new Map();
  cells.forEach((c, i) => index.set(ckey(c[0], c[1]), i));

  // placements
  const P = [], byMin = Array.from({length: N}, () => []), byCell = Array.from({length: N}, () => []);
  let maxSpan = 0;
  for (const t of TYPE_ORDER) {
    if (!allowed.has(t)) continue;
    for (let i = 0; i < N; i++) {
      const [q, r] = cells[i];
      const idx = SHAPES[t].map(([dq, dr]) => index.get(ckey(q + dq, r + dr)));
      if (idx.some(x => x === undefined)) continue;
      const p = P.length;
      P.push({type: t, cells: idx});
      byMin[i].push(p);
      idx.forEach(x => byCell[x].push(p));
      maxSpan = Math.max(maxSpan, Math.max(...idx) - i);
    }
  }

  // flip windows: 6-cell unions of two adjacent placements with >= 2 two-tile tilings
  // (Every pair of disjoint, touching placements is recorded under the union of their
  // cells; a union reached by two or more different pairs is a window where a 2-flip
  // is possible. Some windows have three two-tile tilings.)
  const winMap = new Map();
  for (let p = 0; p < P.length; p++) {
    const mine = new Set(P[p].cells), seen = new Set();
    for (const c of P[p].cells) {
      const [q, r] = cells[c];
      for (const [dq, dr] of NBR) {
        const j = index.get(ckey(q + dq, r + dr));
        if (j === undefined || mine.has(j)) continue;
        for (const s of byCell[j]) {
          if (s <= p || seen.has(s)) continue;
          seen.add(s);
          if (P[s].cells.some(x => mine.has(x))) continue;
          const u = P[p].cells.concat(P[s].cells).sort((x, y) => x - y);
          const k = u.join(',');
          if (!winMap.has(k)) winMap.set(k, {cells: u, pairs: []});
          winMap.get(k).pairs.push([p, s]);
        }
      }
    }
  }
  const windows = [...winMap.values()].filter(w => w.pairs.length >= 2);
  const winOf = Array.from({length: P.length}, () => []);
  windows.forEach((w, wi) => w.pairs.forEach(([a, b]) => { winOf[a].push(wi); winOf[b].push(wi); }));

  // geometry and height data
  const vid = new Map(), verts = [];
  function getV(v) {
    const k = vkey(v);
    if (!vid.has(k)) { vid.set(k, verts.length); verts.push(v); }
    return vid.get(k);
  }
  cells.forEach(([q, r]) => cellVertices(q, r).forEach(getV));
  // One record per edge of the picture, including edges on the region's boundary
  // (b = -1). inc is the height increment when walking from u to v along this edge.
  const edges = [];   // {u, v, a, b, inc (for u->v)}
  for (let i = 0; i < N; i++) {
    const c1 = cells[i];
    for (const [dq, dr] of NBR) {
      const c2 = [c1[0] + dq, c1[1] + dr];
      const j = index.get(ckey(c2[0], c2[1]));
      if (j !== undefined && j < i) continue;
      const [u, v] = edgeVerts(c1, c2);
      const left = c1IsLeft(u, v, c1);
      const inc = left ? incVec(color(...c1), color(...c2)) : incVec(color(...c2), color(...c1));
      edges.push({u: getV(u), v: getV(v), a: i, b: j === undefined ? -1 : j, inc});
    }
  }
  // Heights are normalised to be 0 at the first boundary vertex found.
  const base = edges.find(e => e.b < 0).u;
  // stone centres
  // The centre of a stone is the vertex where its three cells meet. It lies on no tile
  // boundary, so it is reached along three "spokes", one per pair of cells. For each
  // spoke we store its outer endpoint w and the increment from w to the centre.
  for (const pl of P) {
    if (pl.type !== 'R' && pl.type !== 'L') continue;
    const cs = pl.cells.map(i => cells[i]);
    const keys = new Set(cs.map(c => ckey(c[0], c[1])));
    const center = cellVertices(...cs[0]).find(v => {
      const t = v[0] === 'U' ? [[v[1],v[2]],[v[1]+1,v[2]],[v[1],v[2]+1]]
                             : [[v[1]+1,v[2]],[v[1],v[2]+1],[v[1]+1,v[2]+1]];
      return t.every(c => keys.has(ckey(c[0], c[1])));
    });
    pl.center = getV(center);
    pl.spokes = [];
    for (const [x, y] of [[0,1],[0,2],[1,2]]) {
      const ev = edgeVerts(cs[x], cs[y]);
      const w = ev.find(t => vkey(t) !== vkey(center));
      const left = c1IsLeft(w, center, cs[x]);
      const inc = left ? incVec(color(...cs[x]), color(...cs[y])) : incVec(color(...cs[y]), color(...cs[x]));
      pl.spokes.push({w: getV(w), inc});
    }
  }
  return {cells, N, index, P, byMin, maxSpan, windows, winOf, verts, edges, base};
}

// Exact counting by memoised DP over the "covered cells ahead" frontier.
// Throws Error('budget') when the region is too big (too many states or too slow).
//
// cnt(idx) = number of ways to finish the tiling, given that every cell before idx is
// covered and `covered` records which later cells are. Only cells within maxSpan of idx
// can be covered, so (idx, that bit pattern) is a complete memo key. The first uncovered
// cell must be the smallest cell of its tile, so we try each placement in byMin[idx].
function makeCounter(R, maxStates = 2e6, maxMs = 4000) {
  const covered = new Uint8Array(R.N), memo = new Map();
  // Use a numeric key while the bit pattern fits exactly in a double; otherwise a string.
  const numeric = R.maxSpan <= 44, SCALE = Math.pow(2, R.maxSpan);
  const t0 = Date.now();
  let calls = 0;
  function key(idx) {
    const hi = Math.min(R.N - 1, idx + R.maxSpan);
    if (numeric) {
      let m = 0, b = 1;
      for (let j = idx + 1; j <= hi; j++, b *= 2) if (covered[j]) m += b;
      return idx * SCALE + m;
    }
    let s = idx + ':';
    for (let j = idx + 1; j <= hi; j++) if (covered[j]) s += j + ',';
    return s;
  }
  function cnt(idx) {
    while (idx < R.N && covered[idx]) idx++;
    if (idx === R.N) return 1;
    const k = key(idx), m = memo.get(k);
    if (m !== undefined) return m;
    if ((++calls & 4095) === 0 && (memo.size > maxStates || Date.now() - t0 > maxMs)) throw new Error('budget');
    let t = 0;
    for (const p of R.byMin[idx]) {
      const c = R.P[p].cells;
      if (covered[c[1]] || covered[c[2]]) continue;
      covered[c[0]] = covered[c[1]] = covered[c[2]] = 1;
      t += cnt(idx + 1);
      covered[c[0]] = covered[c[1]] = covered[c[2]] = 0;
    }
    memo.set(k, t);
    return t;
  }
  // mode 'uniform' or 'first'
  // Walk through the cells in order; at each uncovered cell choose a placement with
  // probability (completions after it) / (completions now). The product of these
  // probabilities telescopes to 1 / total, so every tiling is equally likely.
  // Mode 'first' always takes the first feasible option (a deterministic tiling).
  function sample(mode, rng) {
    covered.fill(0);
    const tileOf = new Int32Array(R.N).fill(-1);
    let idx = 0;
    while (true) {
      while (idx < R.N && covered[idx]) idx++;
      if (idx === R.N) break;
      const opts = [], ws = [];
      let tot = 0;
      for (const p of R.byMin[idx]) {
        const c = R.P[p].cells;
        if (covered[c[1]] || covered[c[2]]) continue;
        covered[c[0]] = covered[c[1]] = covered[c[2]] = 1;
        const w = cnt(idx + 1);
        covered[c[0]] = covered[c[1]] = covered[c[2]] = 0;
        if (w > 0) { opts.push(p); ws.push(w); tot += w; }
      }
      if (!opts.length) return null;
      let choice = 0;
      if (mode === 'uniform') {
        let x = rng() * tot;
        while (choice < opts.length - 1 && x >= ws[choice]) { x -= ws[choice]; choice++; }
      }
      const c = R.P[opts[choice]].cells;
      covered[c[0]] = covered[c[1]] = covered[c[2]] = 1;
      c.forEach(i => { tileOf[i] = opts[choice]; });
      idx++;
    }
    return tileOf;
  }
  return {total: () => { covered.fill(0); return cnt(0); }, sample};
}

// Find one tiling of a big region: depth-first search that remembers dead states.
// The order in which tile types are tried matters a lot, so several orders are tried
// with short time limits.  Returns {tileOf}, {none: true} (proved untileable) or {timeout: true}.
function findTiling(R, maxMsTotal = 6000) {
  function perms(a) {
    if (a.length <= 1) return [a];
    const out = [];
    a.forEach((x, i) => perms(a.slice(0, i).concat(a.slice(i + 1))).forEach(q => out.push([x].concat(q))));
    return out;
  }
  const first = [['Ri','L','R','V','F'], ['Ri','L','R','F','V'], ['L','R','F','V','Ri'], ['L','R','V','Ri','F'], ['R','L','V','Ri','F']];
  // Only the relative order of the allowed types matters, so remove duplicates.
  const allowedTypes = new Set(R.P.map(pl => pl.type));
  const seen = new Set(), orders = [];
  for (const o of first.concat(perms(TYPE_ORDER))) {
    const f = o.filter(t => allowedTypes.has(t)), k = f.join();
    if (!seen.has(k)) { seen.add(k); orders.push(f); }
  }
  const perOrder = Math.max(60, Math.floor(maxMsTotal / orders.length));
  const T0 = Date.now();
  for (const ord of orders) {
    const left = maxMsTotal - (Date.now() - T0);
    if (left <= 0) break;
    const rank = {};
    ord.forEach((t, i) => { rank[t] = i; });
    const lists = R.byMin.map(l => l.slice().sort((x, y) => rank[R.P[x].type] - rank[R.P[y].type]));
    const covered = new Uint8Array(R.N), dead = new Set(), tileOf = new Int32Array(R.N).fill(-1);
    const t0 = Date.now(), budget = Math.min(left, perOrder);
    let calls = 0;
    const key = idx => {
      let s = idx + ':';
      const hi = Math.min(R.N - 1, idx + R.maxSpan);
      for (let j = idx + 1; j <= hi; j++) if (covered[j]) s += j + ',';
      return s;
    };
    const dfs = idx => {
      while (idx < R.N && covered[idx]) idx++;
      if (idx === R.N) return true;
      if ((++calls & 255) === 0 && Date.now() - t0 > budget) throw new Error('budget');
      const k = key(idx);
      if (dead.has(k)) return false;
      for (const p of lists[idx]) {
        const c = R.P[p].cells;
        if (covered[c[1]] || covered[c[2]]) continue;
        covered[c[0]] = covered[c[1]] = covered[c[2]] = 1;
        if (dfs(idx + 1)) { c.forEach(i => { tileOf[i] = p; }); return true; }
        covered[c[0]] = covered[c[1]] = covered[c[2]] = 0;
      }
      dead.add(k);
      return false;
    };
    try {
      return dfs(0) ? {tileOf} : {none: true};
    } catch (e) {
      if (e.message !== 'budget') throw e;
    }
  }
  return {timeout: true};
}

// A tiling is stored as tileOf: tileOf[i] = index (into R.P) of the tile covering cell i.

// Which of a window's tilings is present now (-1 if the window is not two current tiles)
function currentPairIndex(R, w, tileOf) {
  const a = tileOf[w.cells[0]];
  let b = -1;
  for (const c of w.cells) {
    const t = tileOf[c];
    if (t !== a) { if (b === -1) b = t; else if (t !== b) return -1; }
  }
  if (b === -1) return -1;
  return w.pairs.findIndex(([x, y]) => (x === a && y === b) || (x === b && y === a));
}
// Retile window w with its k-th two-tile tiling.
function applyPair(R, tileOf, w, k) {
  for (const p of w.pairs[k]) for (const c of R.P[p].cells) tileOf[c] = p;
}
// One step of the symmetric Markov chain. Returns true if the tiling changed.
// Pick a window uniformly among all windows of the region. If it is currently covered
// by two tiles, replace them by one of the window's m two-tile tilings chosen
// uniformly (possibly the same one). So P(x -> y) = 1 / (#windows * m) = P(y -> x).
function chainStep(R, tileOf, rng) {
  if (!R.windows.length) return false;
  const w = R.windows[Math.floor(rng() * R.windows.length)];
  const cur = currentPairIndex(R, w, tileOf);
  if (cur < 0) return false;
  const k = Math.floor(rng() * w.pairs.length);
  if (k === cur) return false;
  applyPair(R, tileOf, w, k);
  return true;
}
// All moves available from the current tiling, as [window index, target pair index].
function availableMoves(R, tileOf) {
  const out = [];
  R.windows.forEach((w, wi) => {
    const cur = currentPairIndex(R, w, tileOf);
    if (cur >= 0) w.pairs.forEach((_, k) => { if (k !== cur) out.push([wi, k]); });
  });
  return out;
}

// Colour heights, scaled by 3 so stone-centre averages stay integers.
// Breadth-first search from the base vertex along tile boundaries (edges between two
// different tiles, and the region's boundary), adding the increment of each edge.
// Then each stone centre gets the average of the three values coming in along its spokes.
// Returns H (H[3v + c] = 3 * height of vertex v in colour c) and has[v] (value defined).
function heights3(R, tileOf) {
  const V = R.verts.length;
  const H = new Int32Array(3 * V), has = new Uint8Array(V);
  const adj = Array.from({length: V}, () => []);
  for (const e of R.edges) {
    if (e.b >= 0 && tileOf[e.a] === tileOf[e.b]) continue;
    adj[e.u].push([e.v, e.inc, 1]);
    adj[e.v].push([e.u, e.inc, -1]);
  }
  const queue = [R.base]; has[R.base] = 1;
  for (let h = 0; h < queue.length; h++) {
    const u = queue[h];
    for (const [v, inc, s] of adj[u]) {
      if (has[v]) continue;
      has[v] = 1;
      for (let k = 0; k < 3; k++) H[3*v+k] = H[3*u+k] + 3 * s * inc[k];
      queue.push(v);
    }
  }
  const tiles = new Set(tileOf);
  for (const p of tiles) {
    const pl = R.P[p];
    if (!pl.spokes) continue;
    const sum = [0, 0, 0];
    for (const sp of pl.spokes) for (let k = 0; k < 3; k++) sum[k] += H[3*sp.w+k] + 3 * sp.inc[k];
    for (let k = 0; k < 3; k++) H[3*pl.center+k] = sum[k] / 3;
    has[pl.center] = 1;
  }
  return {H, has};
}
/*CORE-END*/

// ---------------------------------------------------------------------------
// Regions by name. A region spec is {kind: 'T', n} or {kind: 'B', a, b}, plus the set
// of allowed tile types. Specs are written compactly as in the page's URL hash:
//   T9, B5-7, B5-7-noV, T6-noR-noL
// ---------------------------------------------------------------------------

const MAX_N = 60, MAX_AB = 40;

function specToString(spec) {
  const shape = spec.kind === 'T' ? `T${spec.n}` : `B${spec.a}-${spec.b}`;
  return shape + TYPE_ORDER.filter(t => !spec.allowed.has(t)).map(t => '-no' + t).join('');
}

// Returns a spec, or null if the string is not of the form above.
function parseSpec(s) {
  const m = /^(?:T(\d+)|B(\d+)-(\d+))((?:-no(?:Ri|R|L|V|F))*)$/.exec(s);
  if (!m) return null;
  const allowed = new Set(TYPE_ORDER);
  for (const [, t] of m[4].matchAll(/-no(Ri|R|L|V|F)/g)) allowed.delete(t);
  return m[1] !== undefined ? {kind: 'T', n: +m[1], allowed} : {kind: 'B', a: +m[2], b: +m[3], allowed};
}

// Human-readable name: T_9 or (5,7)-benzel.
function specName(spec) {
  return spec.kind === 'T' ? `T_${spec.n}` : `(${spec.a},${spec.b})-benzel`;
}

// Why a spec cannot be drawn, or '' if it is fine.
function specProblem(spec) {
  if (spec.kind === 'T') {
    if (!(spec.n >= 2 && spec.n <= MAX_N)) return `n must be between 2 and ${MAX_N}.`;
  } else {
    if (!(spec.a >= 2 && spec.a <= MAX_AB && spec.b >= 2 && spec.b <= MAX_AB)) return `a and b must be between 2 and ${MAX_AB}.`;
    if (spec.a > 2 * spec.b || spec.b > 2 * spec.a) return 'A benzel needs a ≤ 2b and b ≤ 2a.';
  }
  if (!spec.allowed.size) return 'Allow at least one tile type.';
  return '';
}

function specCells(spec) {
  return spec.kind === 'T' ? triangleCells(spec.n) : benzelCells(spec.a, spec.b);
}

// ---------------------------------------------------------------------------
// Text format: one tile per line, its three cells as axial coordinates, e.g.
//   (0, 0), (1, -1), (1, 0)
// Each line is a Python literal, so ast.literal_eval(line) gives ((0, 0), (1, -1), (1, 0)).
// Cells within a tile, and the tiles themselves, are in lexicographic order.
// Lines starting with # are comments; "# region: B5-7-noV" names the region.
// ---------------------------------------------------------------------------

function tilingToText(R, tileOf, spec) {
  const lines = [
    `# Stones-and-bones tiling of ${specName(spec)}`,
    `# region: ${specToString(spec)}`,
    '# One tile per line: its three cells as axial coordinates (q, r).'
  ];
  const done = new Set();
  for (let i = 0; i < R.N; i++) {        // cells are sorted, so tiles come out sorted
    const p = tileOf[i];
    if (done.has(p)) continue;
    done.add(p);
    lines.push(R.P[p].cells.map(c => `(${R.cells[c][0]}, ${R.cells[c][1]})`).join(', '));
  }
  return lines.join('\n') + '\n';
}

// The region spec named in a "# region:" line, or null.
function regionFromText(text) {
  const m = /^#\s*region:\s*(\S+)/m.exec(text);
  return m ? parseSpec(m[1]) : null;
}

// Read a tiling of region R. Returns {tileOf} or {error: 'message'}.
function textToTiling(R, text) {
  // Index placements by their (sorted) cell indices.
  const byCells = new Map();
  R.P.forEach((pl, p) => byCells.set(pl.cells.join(','), p));
  const tileOf = new Int32Array(R.N).fill(-1);
  const lines = text.split(/\r?\n/);
  for (let ln = 0; ln < lines.length; ln++) {
    const line = lines[ln].trim();
    if (!line || line.startsWith('#')) continue;
    const pairs = [...line.replace(/−/g, '-').matchAll(/\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)/g)];
    const where = `line ${ln + 1}`;
    if (pairs.length !== 3) return {error: `Expected three cells (q, r) on ${where}.`};
    const idx = [];
    for (const [, q, r] of pairs) {
      const i = R.index.get(ckey(+q, +r));
      if (i === undefined) return {error: `Cell (${q}, ${r}) on ${where} is not in the region.`};
      idx.push(i);
    }
    idx.sort((x, y) => x - y);
    const p = byCells.get(idx.join(','));
    if (p === undefined) return {error: `The cells on ${where} are not an allowed tile.`};
    for (const i of idx) {
      if (tileOf[i] >= 0) return {error: `Cell (${R.cells[i][0]}, ${R.cells[i][1]}) on ${where} is already covered.`};
      tileOf[i] = p;
    }
  }
  const gap = tileOf.indexOf(-1);
  if (gap >= 0) return {error: `Cell (${R.cells[gap][0]}, ${R.cells[gap][1]}) is not covered.`};
  return {tileOf};
}

if (typeof module !== 'undefined') {
  module.exports = {
    SQ3, NBR, SHAPES, TYPE_ORDER, TYPE_NAME, color, ckey, triangleCells, benzelCells,
    cellVertices, vkey, vpos3, buildRegion, makeCounter, findTiling, currentPairIndex,
    applyPair, chainStep, availableMoves, heights3,
    MAX_N, MAX_AB, specToString, parseSpec, specName, specProblem, specCells,
    tilingToText, regionFromText, textToTiling
  };
}
