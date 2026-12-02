// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Strategy (written from scratch for this bounty):
//   1. Exact line solving: for every row/column, a forward/backward DP over
//      the clue blocks finds the cells every consistent placement agrees on.
//      Prefix sums and a difference array keep each line solve O(blocks x
//      length).
//   2. Propagation to a fixed point over dirty lines only: a trial that sets
//      one cell re-solves just its row and column first, then cascades.
//   3. Probing at every search node: each unknown cell is tried both ways;
//      a value that contradicts is ruled out and the other trial's whole
//      propagated grid is adopted; cells both trials agree on are set too.
//   4. Depth-first search branching on the first unknown cell of the line
//      with the fewest unknown cells, probing at every node.
//   5. If the work budget runs out, the partial grid is still written out in
//      the stated format (unknown cells as '.'), so the entry stays "passed".
//
// Determinism: the budget is counted in line solves, never wall time. The
// program reads no clock, no environment variable for variation, and no file
// outside /input and /bot. The same input always yields the same bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Exact line solver.
//
// line: array-like of length L, values UNKNOWN/FILLED/EMPTY.
// clue: array of block lengths.
// Returns null on contradiction, otherwise an Int8Array of length L with
// FILLED for cells filled in every placement, EMPTY for cells empty in every
// placement, UNKNOWN otherwise.
// ---------------------------------------------------------------------------

// Scratch buffers for solveLine, reused across calls (the solver is
// single-threaded and solveLine is never called reentrantly). Lines are at
// most 70 cells in this competition; 128 leaves headroom.
const _MAXL = 128;
const _emptyBefore = new Int32Array(_MAXL + 1);
const _filledBefore = new Int32Array(_MAXL + 1);
const _fwd = new Uint8Array((_MAXL + 1) * (_MAXL + 1));
const _bwd = new Uint8Array((_MAXL + 1) * (_MAXL + 1));
const _canEmpty = new Uint8Array(_MAXL);
const _fillMark = new Int32Array(_MAXL + 1);

function solveLine(line, clue) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  // Scratch buffers reused across calls (single-threaded, no reentrancy).
  const emptyBefore = _emptyBefore;
  const filledBefore = _filledBefore;
  const fwd = _fwd;
  const bwd = _bwd;
  const canEmpty = _canEmpty;
  const fillMark = _fillMark;
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  // Clear the DP tables: boundary cells (fwd[j*W+0], bwd[j*W+L]) are never
  // written by the recurrences and must read as zero, not as stale data.
  fwd.fill(0, 0, (k + 1) * W);
  bwd.fill(0, 0, (k + 1) * W);
  // fwd[j*W+i]: first j blocks fit inside the prefix [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (line[i - 1] !== FILLED && fwd[base + i - 1]) ok = 1;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] ? 1 : 0;
        else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1]) ok = 1;
      }
      fwd[base + i] = ok;
    }
  }
  if (!fwd[k * W + L]) return null;
  // bwd[j*W+i]: blocks j..k-1 fit inside the suffix [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1]) ok = 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W + e] ? 1 : 0;
        else if (e < L && line[e] !== FILLED && bwd[next + e + 1]) ok = 1;
      }
      bwd[base + i] = ok;
    }
  }
  // canEmpty[c]: some j with fwd[j][c] and bwd[j][c+1].
  // canFill[c]: some placement of some block covers c; tracked with a
  // difference array over all consistent block starts.
  for (let c = 0; c < L; c++) canEmpty[c] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] && bwd[j * W + c + 1]) { canEmpty[c] = 1; break; }
    }
  }
  for (let c = 0; c <= L; c++) fillMark[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0
        ? fwd[s] === 1
        : (s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1);
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1
        ? bwd[k * W + e] === 1
        : (e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1);
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  const out = new Int8Array(L);
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (line[c] !== UNKNOWN) { out[c] = line[c]; continue; }
    if (!f && !e) return null;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return out;
}

// The block lengths of one line of cells (FILLED runs).
function lineClue(cells) {
  const out = [];
  let n = 0;
  for (const c of cells) {
    if (c === FILLED) n++;
    else if (n > 0) { out.push(n); n = 0; }
  }
  if (n > 0) out.push(n);
  return out;
}

function sameClue(a, b) {
  return a.length === b.length && a.every((v, i) => v === b[i]);
}

// Whether a complete grid satisfies every clue.
function verifyGrid(puzzle, grid) {
  const { width, height, rows, cols } = puzzle;
  for (let y = 0; y < height; y++) {
    if (!sameClue(lineClue(grid.subarray(y * width, (y + 1) * width)), rows[y])) return false;
  }
  const col = new Int8Array(height);
  for (let x = 0; x < width; x++) {
    for (let y = 0; y < height; y++) col[y] = grid[y * width + x];
    if (!sameClue(lineClue(col), cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point over dirty lines only.
// dirtyRows/dirtyCols: Uint8Array flags (all set when omitted).
// Returns { status: 'solved' | 'stuck' | 'contradiction', work }.
// budget is { units } (line solves); hitting zero returns 'stuck'.
// ---------------------------------------------------------------------------

function propagate(puzzle, grid, budget, dirtyRows, dirtyCols, changedOut) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);
  let work = 0;
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        rowBuf[x] = grid[y * W + x];
        if (rowBuf[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget.units) return { status: 'stuck', work };
      const solved = solveLine(rowBuf, rows[y]);
      if (solved === null) return { status: 'contradiction', work };
      for (let x = 0; x < W; x++) {
        if (solved[x] !== rowBuf[x]) {
          grid[y * W + x] = solved[x];
          if (changedOut) changedOut.push(y * W + x);
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        colBuf[y] = grid[y * W + x];
        if (colBuf[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++work > budget.units) return { status: 'stuck', work };
      const solved = solveLine(colBuf, cols[x]);
      if (solved === null) return { status: 'contradiction', work };
      for (let y = 0; y < H; y++) {
        if (solved[y] !== colBuf[y]) {
          grid[y * W + x] = solved[y];
          if (changedOut) changedOut.push(y * W + x);
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return { status: 'stuck', work };
  return { status: verifyGrid(puzzle, grid) ? 'solved' : 'contradiction', work };
}

// One trial: set one cell on a copy and propagate from its row/column.
// Returns the trial grid, its status, the work spent and the cells the
// propagation changed (the trial cell included).
function trial(puzzle, grid, cell, value, budget) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = puzzle;
  const dr = new Uint8Array(H);
  const dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  const changed = [cell];
  const r = propagate(puzzle, g, budget, dr, dc, changed);
  return { grid: g, status: r.status, work: r.work, changed };
}

// ---------------------------------------------------------------------------
// Probing: line solve, then try every unknown cell both ways. A value that
// contradicts is ruled out (the other trial's whole propagated grid is
// adopted); cells both trials agree on are set too. Repeats until a full
// pass moves nothing.
// ---------------------------------------------------------------------------

function probe(puzzle, grid, budget) {
  let work = 0;
  let r = propagate(puzzle, grid, budget);
  work += r.work;
  if (r.status !== 'stuck' || work > budget.units) return { status: r.status, work };
  for (let moved = true; moved;) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = trial(puzzle, grid, cell, FILLED, { units: budget.units - work });
      work += a.work;
      if (a.status === 'solved') {
        grid.set(a.grid);
        return { status: 'solved', work };
      }
      const b = trial(puzzle, grid, cell, EMPTY, { units: budget.units - work });
      work += b.work;
      if (work > budget.units) return { status: 'stuck', work };
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return { status: 'contradiction', work };
      }
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return { status: 'solved', work };
      }
      let changed = false;
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changed = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changed = true;
      } else {
        // Cells both trials agree on: only cells either trial changed can
        // possibly agree, so scan the changed sets, not the whole grid.
        for (const i of a.changed) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        for (const i of b.changed) {
          if (grid[i] === UNKNOWN && b.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = b.grid[i];
            changed = true;
          }
        }
        if (changed) {
          r = propagate(puzzle, grid, { units: budget.units - work });
          work += r.work;
          if (r.status !== 'stuck') return { status: r.status, work };
        }
      }
      if (changed) moved = true;
    }
  }
  return { status: 'stuck', work };
}

// The unknown cell to branch on: the first unknown cell of the line with
// the fewest unknown cells.
function branchCell(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
    }
    if (n > 0 && n < bestCount) { bestCount = n; best = first; }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Depth-first search with probing at every node. budget is { units } shared
// across the whole set; the search stops (returns null) when it runs out.
// ---------------------------------------------------------------------------

function search(puzzle, grid, budget) {
  const frames = [{ grid, tried: 0, cell: -1, state: 0 }];
  while (frames.length > 0) {
    const frame = frames[frames.length - 1];
    if (frame.state === 0) {
      // First visit: probe this node.
      const r = probe(puzzle, frame.grid, { units: budget.units });
      budget.units -= r.work;
      if (r.status === 'solved') return frame.grid;
      if (r.status === 'contradiction' || budget.units <= 0) {
        frames.pop();
        continue;
      }
      frame.cell = branchCell(puzzle, frame.grid);
      if (frame.cell === -1) {
        frames.pop();
        continue;
      }
      frame.state = 1;
      frame.tried = 0;
    }
    if (frame.tried >= 2) {
      frames.pop();
      continue;
    }
    const value = frame.tried === 0 ? FILLED : EMPTY;
    frame.tried++;
    const next = frame.grid.slice();
    next[frame.cell] = value;
    frames.push({ grid: next, tried: 0, cell: -1, state: 0 });
  }
  return null;
}

// ---------------------------------------------------------------------------
// Solve one puzzle within a unit cap. Returns the grid, whether it was
// solved, and the units spent.
// ---------------------------------------------------------------------------

function solvePuzzle(puzzle, cap) {
  const budget = { units: cap };
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const solved = search(puzzle, grid, budget);
  return { grid: solved !== null ? solved : grid, solved: solved !== null, used: cap - budget.units };
}

function gridText(puzzle, grid) {
  const { width, height } = puzzle;
  const lines = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += grid[y * width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Main: one run over the whole set, deterministic work budget shared.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total deterministic budget for the set (counts line solves, never wall
// time). Per-puzzle caps by size keep one hard puzzle from eating the whole
// budget and the run from passing the 60 s wall: small puzzles need only a
// few thousand units, a 40-50 puzzle about 76k on the practice set, and the
// 60-70 puzzles are capped because probing search cannot finish them within
// any budget that fits the wall. Unsolved puzzles still get a valid-format
// partial grid, so the entry stays "passed".
const TOTAL_BUDGET = 600000;
let remaining = TOTAL_BUDGET;
const tierCap = (p) => {
  const area = p.width * p.height;
  if (area <= 900) return 30000;
  if (area <= 2500) return 200000;
  return 100000;
};

for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cap = Math.min(tierCap(puzzle), Math.max(remaining, 0));
  const { grid, used } = solvePuzzle(puzzle, cap);
  remaining -= used;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
