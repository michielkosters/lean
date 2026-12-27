# Rotation-Invariant $N$-Queens Enumeration Records

Exact C++20 and Apple Metal GPU solvers for counting rotation-invariant solutions to the $N$-queens problem:

- **$90^\circ$-rotation-invariant ($C_4$ symmetry):** OEIS [A033148](https://oeis.org/A033148) and its reduced orbit-count sequence [A260189](https://oeis.org/A260189), linked by $\mathrm{A033148}(n) = 2^{\lfloor n/4 \rfloor}\,\mathrm{A260189}(n)$.
- **$180^\circ$-rotation-invariant ($C_2$ symmetry):** OEIS [A032522](https://oeis.org/A032522).

Companion paper: **[paper/nqueens_rotation_records.pdf](paper/nqueens_rotation_records.pdf)** (*Exact Enumeration of Rotation-Invariant $N$-Queens via ColorSplit Factorization and Row-Streaming GPU Search*).

---

## Headline Result: New Double All-Time World Record ($n = 73$ and $n = 77$)

Computed on a single laptop (**Apple M5**, 10-core Metal GPU, 10 CPU threads, 24 GB Unified Memory) with our fully GPU-resident **Metal GPU v3** solver (`src/nq_c4_rowstream_metal_v3.mm`, **99.9% GPU saturation**, **3.79 MB** peak hot-table memory):

| Sequence | $n$ | Exact Value | Runtime (Apple M5 Metal v3) | Peak Table RAM |
|---|---:|---:|---:|---:|
| **A260189** (reduced $C_4$) | **73** | **`18,899,139,965,067`** | **290.082 s (4m 50s)** | **3.81 MB** |
| **A033148** (full $C_4$) | **73** | **`4,954,296,147,002,523,648`** | *(exact: $2^{18} \times \mathrm{A260189}(73)$)* | **3.81 MB** |
| **A260189** (reduced $C_4$) | **77** | **`274,588,997,424,266`** | **2,586.104 s (43m 06s)** | **3.79 MB** |
| **A033148** (full $C_4$) | **77** | **`143,963,716,281,573,572,608`** | *(exact: $2^{19} \times \mathrm{A260189}(77)$)* | **3.79 MB** |

The previous OEIS record ($n = 69$) is reproduced by Metal v3 in **34.267 seconds** (more than $2\times$ faster than v2), and $n = 73$ was independently verified bit-for-bit by both Metal v2 (613.854 s) and Metal v3 (290.082 s, **2.12×** speedup).

---

## Repository Contents

| File | Description |
|---|---|
| `src/nq_c4_rowstream_metal_v3.mm` | **Apple Metal GPU v3** `RowStream-FC` solver for `A260189(4m+1)` — cascaded 2-level GPU MRV expanders, indirect dispatch, pure-register unrolled `EvenDFS<1..7>`, dual `r16`/`r32` ranking (**computed $n = 77$ in 43m 06s, 3.79 MB peak table, 99.9% GPU saturation**; $n = 73$ in 4m 50s). |
| `src/nq_c4_rowstream_metal.mm` | Apple Metal GPU v2 `RowStream-FC4/FC6` solver for `A260189(4m+1)` (first computed $n = 73$ in 10m 14s, 3.81 MB peak table). |
| `src/nq_c4_colorsplit_cpu.cpp` | Portable multi-threaded C++20 `ColorSplit` CPU solver for `A260189(4m+1)` ($2^B$-partitioned `uint8_t` tables + overflow hash map). |
| `src/nq_c2_rowstream_metal.mm` | Apple Metal GPU `RowStream-FC` solver for `A032522(n)` (both even and odd $n$; verified exact through $n = 39$ in 16m 17s). |
| `src/nq_c2_rowstream_cpu.cpp` | Portable multi-threaded C++20 `RowStream-FC` CPU solver for `A032522(n)`. |
| `paper/nqueens_rotation_records.tex` | Self-contained `amsart` LaTeX source of the companion paper. |
| `paper/nqueens_rotation_records.pdf` | Compiled PDF of the companion paper. |

---

## Building and Running

### macOS (Apple Silicon Metal GPU — no Xcode required)

The Metal shaders are compiled at runtime via `[MTLDevice newLibraryWithSource:]`, so only the standard macOS Command Line Tools (`clang++`) are needed:

```bash
# 90-degree (C4) Metal GPU v3 solver (recommended) — args: [minM] [maxM] [verbose: 0|1]
clang++ -O3 -std=c++20 -ObjC++ -framework Metal -framework Foundation \
    src/nq_c4_rowstream_metal_v3.mm -o nq_c4_metal_v3
./nq_c4_metal_v3 15 17 1 # Verify n = 61, 65, 69 (~40 s total on M5)
./nq_c4_metal_v3 18 18 1 # Reproduce n = 73 (~4m 50s on M5)
./nq_c4_metal_v3 19 19 1 # Reproduce n = 77 double world record (~43m 06s on M5)

# 90-degree (C4) Metal GPU v2 solver — args: [minM] [maxM] [verbose: 0|1]
clang++ -O3 -std=c++20 -ObjC++ -framework Metal -framework Foundation \
    src/nq_c4_rowstream_metal.mm -o nq_c4_metal
./nq_c4_metal 13 17 1    # Verify n = 53, 57, 61, 65, 69 (~80 s total on M5)
./nq_c4_metal 18 18 1    # Independently reproduce n = 73 (~10m 14s on M5)

# 180-degree (C2) Metal GPU solver — args: [nMin] [nMax] [threads] [verbose: 0|1]
clang++ -O3 -std=c++20 -ObjC++ -framework Metal -framework Foundation \
    src/nq_c2_rowstream_metal.mm -o nq_c2_metal
./nq_c2_metal 25 35 10 1 # Verify n = 25..35 (~1m 10s total on M5)
./nq_c2_metal 39 39 10 1 # Verify n = 39 (~16m 17s on M5)
```

### Linux / macOS (Portable Multi-Threaded CPU)

```bash
# 90-degree (C4) CPU solver — args: [minM] [maxM] [forcedB|-1] [verbose: 0|1]
clang++ -O3 -std=c++20 -pthread src/nq_c4_colorsplit_cpu.cpp -o nq_c4_cpu
./nq_c4_cpu 13 16 -1 0   # Verify n = 53, 57, 61, 65

# 180-degree (C2) CPU solver — args: [nMin] [nMax] [threads] [verbose: 0|1]
clang++ -O3 -std=c++20 -pthread src/nq_c2_rowstream_cpu.cpp -o nq_c2_cpu
./nq_c2_cpu 20 30 8 0    # Verify n = 20..30
```

*(On Linux with GCC, replace `clang++` with `g++`; note that `nq_c4_colorsplit_cpu.cpp` uses Clang's `__builtin_bitreverse32` builtin.)*

---

## Verified Tables

### 1. $90^\circ$-Rotation-Invariant $N$-Queens (`A260189` / `A033148`, $n = 4m + 1$)

All known entries $n \le 69$ match OEIS **100% exactly** on both Apple M5 Metal GPU solvers (`nq_c4_rowstream_metal.mm` and `nq_c4_rowstream_metal_v3.mm`), and $n = 73$ matches bit-for-bit across both solvers:

| $n$ | $m$ | `A260189(n)` | `A033148(n) = 2^m * A260189(n)` | Growth Ratio | M5 Metal v2 | **M5 Metal v3** | Peak Table |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 53 | 13 | `79,595,269` | `652,044,443,648` | 9.31 | 0.058 s | — | < 1 MB |
| 57 | 14 | `764,804,085` | `12,530,550,128,640` | 9.61 | 0.288 s | — | < 2 MB |
| 61 | 15 | `8,905,825,760` | `291,826,098,503,680` | 11.64 | 1.239 s | **0.671 s** | 3.81 MB |
| 65 | 16 | `112,166,089,619` | `7,350,916,849,270,784` | 12.59 | 8.768 s | **4.990 s** | 3.81 MB |
| 69 | 17 | `1,423,772,212,734` | `186,616,671,467,470,848` | 12.69 | 69.691 s | **34.267 s** | 3.81 MB |
| **73** | **18** | **`18,899,139,965,067`** | **`4,954,296,147,002,523,648`** | **13.27** | 613.854 s | **290.082 s** | **3.81 MB** |
| **77** | **19** | **`274,588,997,424,266`** | **`143,963,716,281,573,572,608`** | **14.53** | — | **2,586.104 s** | **3.79 MB** |

#### Per-$r$ Breakdown of `A260189(77)` ($m = 19$, Metal v3, `maxV = 1,386`, 99.9% GPU Saturation)

| $r$ | $k$ | $\binom{19}{2r}$ | Rank | Even (GPU) | Odd (GPU) | Wall | Contribution to `A260189(77)` |
|---:|---:|---:|:---:|---:|---:|---:|---:|
| 2 | 15 | `3,876` | `r16` | 0.09 s | 78.38 s | 78.48 s | `34,159` |
| 3 | 13 | `27,132` | `r16` | 2.13 s | 156.19 s | 158.39 s | `408,250,932,743` |
| 4 | 11 | `75,582` | `r32` | 88.57 s | 798.13 s | 887.21 s | `86,963,209,133,037` |
| 5 | 9 | `92,378` | `r32` | 411.38 s | 710.67 s | 1,122.93 s | `182,063,274,056,567` |
| 6 | 7 | `50,388` | `r16` | 286.15 s | 35.66 s | 322.29 s | `5,154,069,229,437` |
| 7 | 5 | `11,628` | `r16` | 16.16 s | 0.34 s | 16.81 s | `194,038,323` |
| **Total** | | | *(CPU: 2.26 s)* | **804.48 s** | **1,779.37 s** | **2,586.10 s** | **`274,588,997,424,266`** |

### 2. $180^\circ$-Rotation-Invariant $N$-Queens (`A032522`)

Verified **100% exact** against OEIS `b032522.txt` on Apple M5 Metal GPU (`nq_c2_rowstream_metal.mm`):

| $n$ | `A032522(n)` (Exact) | Status | M5 Metal Time | `maxV` |
|---:|---:|:---:|---:|---:|
| 4–24 | `2` .. `11,675,080` | PASS | < 0.021 s | $\le 255$ (`u8`) |
| 25 | `34,132,592` | PASS | 0.013 s | `u8` |
| 26 | `115,718,268` | PASS | 0.073 s | `u8` |
| 27 | `320,403,024` | PASS | 0.023 s | `u8` |
| 28 | `1,250,901,440` | PASS | 0.293 s | `u8` |
| 29 | `3,600,075,088` | PASS | 0.080 s | `u8` |
| 30 | `14,589,438,024` | PASS | 1.692 s | `u8` |
| 31 | `43,266,334,696` | PASS | 0.363 s | `u8` |
| 32 | `181,254,386,312` | PASS | 6.825 s | 382 (`u16`) |
| 33 | `533,869,114,600` | PASS | 2.348 s | 548 (`u16`) |
| 34 | `2,419,751,731,604` | PASS | 47.716 s | 708 (`u16`) |
| 35 | `6,905,549,827,664` | PASS | 12.895 s | 1,416 (`u16`) |
| 36 | `33,686,204,023,352` | PASS | 347.699 s (5m 48s) | 1,627 (`u16`) |
| 37 | `97,762,487,422,768` | PASS | 142.568 s (2m 23s) | 3,248 (`u16`) |
| **39** | **`1,472,761,266,426,976`** | **PASS** | **977.225 s (16m 17s)** | **7,052 (`u16`)** |
