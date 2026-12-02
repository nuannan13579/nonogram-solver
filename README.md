# Nonogram solver

A nonogram (paint-by-numbers) solver written for make.fun's
`nonogram-solver-01-run-20261202` bounty ($150 in USDC).

## How it works

- **Exact line solving**: for every row and column, a forward/backward dynamic
  program over the clue blocks finds the cells every consistent placement
  agrees on. Prefix sums and a difference array keep each line solve
  O(blocks x length).
- **Propagation** to a fixed point over dirty lines only, so a trial that
  sets one cell re-solves just its row and column first, then cascades.
- **Probing at every search node**: each unknown cell is tried both ways; a
  value that contradicts is ruled out and the other trial's whole propagated
  grid is adopted; cells both trials agree on are set too.
- **Depth-first search** branching on the first unknown cell of the line
  with the fewest unknown cells.
- **Deterministic work budget**: the budget is counted in line solves, never
  wall time, with per-puzzle caps by size, so the whole 10-puzzle set fits
  the 60 s wall and the same input always yields the same bytes. If the
  budget runs out, the partial grid is still written in the stated format.

## Local results (practice set, kit scorer)

- House baseline (line-guess 1.0.0): 200,000 (2/10 solved)
- This solver: **600,000 (6/10 solved)**, `passed = 1`, about 30 s wall /
  19 s CPU on one core. The four 60-70 puzzles need a stronger search than
  probing + backtracking within the wall budget.

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain JavaScript (no TypeScript-only syntax) and runs on Node 22
as `node /bot/main.ts`. It reads `puzzle.txt` files under the input dir and
writes `solution.txt` (`#` filled, `.` empty) under the output dir.

## License

MIT. Written from scratch for this bounty.
