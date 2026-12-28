# Beating the One-Half Barrier for Simple Nonogram Sweep Difficulty

This repository accompanies the paper *Beating the One-Half Barrier for Simple Nonogram Sweep Difficulty* (see [`paper/nonogram_sweep_difficulty.pdf`](paper/nonogram_sweep_difficulty.pdf)), improving the asymptotic sweep-difficulty lower bound of Batenburg, Henstra, Kosters, and Palenstijn (*PU.M.A.* 2009) and Batenburg and Kosters (*ICGA Journal* 2012) from $c \ge \tfrac{1}{2}$ to **$c \ge \tfrac{2}{3}$** under both alternating and simultaneous sweeps.

## Main Results

1. **Period-3 boustrophedon family $P_{r,k}$ ($c \ge \tfrac{2}{3}$):** For all $r \ge 1, k \ge 0$, the $(3r-1) \times (2k+17)$ simple Nonogram $P_{r,k}$ satisfies
   $$d_{\mathrm{alt}}(P_{r,k}) = (4k + 14)r + 4, \qquad d_{\mathrm{sim}}(P_{r,k}) = (4k + 14)r + 3,$$
   so $d_{\mathrm{alt}}(P_{r,k})/(mn) \to \tfrac{2}{3}$ and $d_{\mathrm{sim}}(P_{r,k})/(mn) \to \tfrac{2}{3}$ as $r, k \to \infty$.
2. **Odd-height strip upper bound:** Every simple $h \times n$ Nonogram ($h \ge 2$) satisfies $d_{\mathrm{alt}}(P) \le 2n\lfloor h/2\rfloor + 3$ and $d_{\mathrm{sim}}(P) \le 2n\lfloor h/2\rfloor + 2$. In particular, no $3 \times n$ strip can exceed $\tfrac{2}{3} + \tfrac{1}{n}$.
3. **No-cascade obstruction:** Stacking $2$-row engines that rely on `. -> #` column transitions without a separator row necessarily cascades across the entire column whenever slack equals $1$.
4. **Small-grid maxima & separator-free records:** Exact exhaustive maxima through $5 \times 5$ (all $33{,}554{,}432$ grids: $17/25 = 0.6800$), plus separator-free records on $7 \times 7$ ($36/49 = 0.7347$) and $8 \times 8$ ($47/64 = 0.7344$).

## Repository Layout

- `paper/nonogram_sweep_difficulty.tex` / `.pdf` — `amsart` paper with proofs, visualizations, and tables.
- `src/verify_two_thirds.cpp` — Exact DP verifier confirming $d_{\mathrm{alt}}(P_{r,k}) = (4k+14)r+4$ and $d_{\mathrm{sim}}(P_{r,k}) = (4k+14)r+3$ up to $200 \times 201$.
- `src/nonogram_exact_small.cpp` — Exhaustive lookup-table enumeration of all $2^{n^2}$ grids for $n = 3, 4, 5$.
- `src/nonogram_sa_square.cpp` — Multi-threaded simulated annealing search for square grids ($7 \times 7$ through $10 \times 10$).

## Build & Run

All C++ programs compile cleanly with `clang++ -O3 -std=c++20` (zero warnings):

```bash
# 1. Verify P_{r,k} exact formulas up to 200 x 201 (< 1 second)
clang++ -O3 -std=c++20 -o verify_two_thirds src/verify_two_thirds.cpp
./verify_two_thirds

# 2. Exact exhaustive enumeration for 3x3, 4x4, 5x5 (~30 seconds)
clang++ -O3 -std=c++20 -o nonogram_exact_small src/nonogram_exact_small.cpp
./nonogram_exact_small

# 3. Multi-threaded simulated annealing for 7x7..10x10
clang++ -O3 -std=c++20 -pthread -o nonogram_sa_square src/nonogram_sa_square.cpp
./nonogram_sa_square
```

### Summary of Verified $P_{r,k}$ Sweep Counts

| $r$ | $k$ | $m \times n$ | $mn$ | $d_{\mathrm{alt}}$ | $d_{\mathrm{alt}}/(mn)$ | $d_{\mathrm{sim}}$ | $d_{\mathrm{sim}}/(mn)$ |
|---:|---:|---|---:|---:|---:|---:|---:|
| 3 | 2 | $8 \times 21$ | 168 | 70 | 0.4167 | 69 | 0.4107 |
| 10 | 7 | $29 \times 31$ | 899 | 424 | 0.4716 | 423 | 0.4705 |
| 17 | 17 | $50 \times 51$ | 2,550 | 1,398 | 0.5482 | 1,397 | 0.5478 |
| 34 | 42 | $101 \times 101$ | 10,201 | 6,192 | 0.6070 | 6,191 | 0.6069 |
| 50 | 67 | $149 \times 151$ | 22,499 | 14,104 | 0.6269 | 14,103 | 0.6268 |
| 67 | 92 | $200 \times 201$ | 40,200 | 25,598 | 0.6368 | 25,597 | 0.6367 |

### Exact Small-Grid Maxima & SA Records

| Grid | Method | Simple % | $\max d_{\mathrm{alt}}$ | $d_{\mathrm{alt}}/n^2$ | $\max d_{\mathrm{sim}}$ | $d_{\mathrm{sim}}/n^2$ |
|---|---|---:|---:|---:|---:|---:|
| $3 \times 3$ | Exact | 75.00% | 3 | 0.3333 | 3 | 0.3333 |
| $4 \times 4$ | Exact | 78.18% | 9 | 0.5625 | 8 | 0.5000 |
| $5 \times 5$ | Exact | 74.44% | 17 | 0.6800 | 16 | 0.6400 |
| $6 \times 6$ | SA | — | 24 | 0.6667 | 22 | 0.6111 |
| $7 \times 7$ | SA | — | 36 | 0.7347 | 35 | 0.7143 |
| $8 \times 8$ | SA | — | 47 | 0.7344 | 47 | 0.7344 |
| $9 \times 9$ | SA | — | 56 | 0.6914 | — | — |
| $10 \times 10$ | SA | — | 65 | 0.6500 | — | — |
