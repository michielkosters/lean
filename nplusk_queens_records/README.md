# Centrosymmetric $N+k$ Queens: New Exact Records & Two Table Errata

Exact multi-core C++20 bitboard solvers building on **R. D. Chatham, M. Doyle, R. J. Jeffers, W. A. Kosters, R. D. Skaggs, and J. Ward**, *"Centrosymmetric Solutions to Chessboard Separation Problems"*, *Bulletin of the Institute of Combinatorics and its Applications (BICA)* **65** (2012), 6–26.

Companion paper: **[paper/nplusk_queens_records.pdf](paper/nplusk_queens_records.pdf)** (*New Exact Records and Two Table Errata for Centrosymmetric $N+k$ Queens*).

---

## Headline Results (10-Core Apple M5)

1. **Two exact published errata discovered and diagnosed in Table 1 of Chatham–Kosters et al. (2012):**
   - **`C_4(21)`:** Published `38,493,012` vs. true **`38,517,456`** ($H_4(21) = 38{,}520{,}604$ minus $DC_4(21) = 3{,}148$ — in 2012, $DC_4(24) = 27{,}592$, one row down in Table 3, was accidentally subtracted instead!).
   - **`C_5(23)`:** Published `911,776,136` vs. true **`911,774,808`** ($H_5(23) = 911{,}776{,}136$ minus $DC_5(23) = 1{,}328$ — the subtraction of $DC_5(23)$ was omitted!).
2. **Seven 2012 24-hour timeouts shattered across Tables 1 and 3:**
   - **Table 1 ($C_k(N)$):** `C_1(27) = 1,019,126,776` (`3.81 s`), **`C_1(29) = 12,127,492,288`** (`48.29 s`), **`C_2(27) = 12,138,305,928`** (`203.60 s`), **`C_4(24) = 1,635,117,732`** (`134.72 s`).
   - **Table 3 ($DC_k(N)$):** **`DC_5(43) = 2,563,729,920`** (`69.57 s`), **`DC_4(40) = 3,927,770,240`** (`143.23 s`), **`DC_8(36) = 2,527,480,720`** (`166.24 s`).
3. **28 new exact OEIS world-record terms:**
   - **22 new terms ($N = 20..30$)** for OEIS [A399501](https://oeis.org/A399501) and [A399625](https://oeis.org/A399625) (valid 2-pawn placements for $N+2$ queens), computed across all $N = 7..30$ in **$< 1.0\text{ s}$ total**.
   - **6 new terms ($N = 18..23$)** for OEIS [A103331](https://oeis.org/A103331) (fundamental $D_4$-inequivalent $N+1$ queens) via Burnside's lemma and Chatham's no-reflections theorem.

---

## Repository Contents

| File | Description |
|---|---|
| `src/nplusk_a399501.cpp` | Exact $D_4$-reduced Dual-MRV solver for OEIS `A399501` & `A399625` ($N = 7..30$ in $< 1.0\text{ s}$). |
| `src/nplusk_centro_k1.cpp` | High-speed middle-out bitboard solver for centrosymmetric $N+1$ queens $C_1(N)$ ($N = 7..29$). |
| `src/nplusk_centro_general.cpp` | General middle-out $180^\circ$ bitboard ASM solver for $C_k(N) = H_k(N) - DC_k(N)$ ($k = 0..6$). |
| `src/nplusk_doubly_centro.cpp` | $C_4$-quotient line-orbit bitboard matching solver for doubly centrosymmetric $DC_k(N)$ ($k = 0, 4, 5, 8, 9$). |
| `src/nplusk_asm_general.cpp` | General multi-core bitboard ASM solver for unconstrained $N+k$ queens (e.g., `A129553` for $k = 3$). |
| `paper/nplusk_queens_records.tex` | Self-contained `amsart` LaTeX source of the companion paper. |
| `paper/nplusk_queens_records.pdf` | Compiled PDF of the companion paper. |

---

## Building and Running

All five solvers require only a C++20 compiler (`clang++` or `g++`) with zero external dependencies:

```bash
# 1. OEIS A399501 & A399625 (N = 7..30 in < 1.0 s)
clang++ -O3 -std=c++20 -pthread src/nplusk_a399501.cpp -o nplusk_a399501
./nplusk_a399501 30

# 2. Centrosymmetric N+1 Queens C_1(N) (N = 7..29; C_1(27) in 3.8 s, C_1(29) in 48.3 s)
clang++ -O3 -std=c++20 -pthread src/nplusk_centro_k1.cpp -o nplusk_centro_k1
./nplusk_centro_k1 29

# 3. General Centrosymmetric C_k(N) (no args verifies Table 1; or pass N k)
clang++ -O3 -std=c++20 -pthread src/nplusk_centro_general.cpp -o nplusk_centro_general
./nplusk_centro_general 21 4     # Verifies C_4(21) = 38,517,456 erratum (1.25 s)
./nplusk_centro_general 23 5     # Verifies C_5(23) = 911,774,808 erratum (48.8 s)
./nplusk_centro_general 24 4     # Computes C_4(24) = 1,635,117,732 (134.7 s)
./nplusk_centro_general 27 2     # Computes C_2(27) = 12,138,305,928 (203.6 s)

# 4. Doubly Centrosymmetric DC_k(N) (no args verifies ALL 57 Table 3 entries in ~98 s; or pass N k)
clang++ -O3 -std=c++20 -pthread src/nplusk_doubly_centro.cpp -o nplusk_doubly_centro
./nplusk_doubly_centro 43 5      # Computes DC_5(43) = 2,563,729,920 (69.6 s)
./nplusk_doubly_centro 40 4      # Computes DC_4(40) = 3,927,770,240 (143.2 s)
./nplusk_doubly_centro 36 8      # Computes DC_8(36) = 2,527,480,720 (166.2 s)

# 5. General N+k Queens Bitboard ASM (args: maxN k)
clang++ -O3 -std=c++20 -pthread src/nplusk_asm_general.cpp -o nplusk_asm_general
./nplusk_asm_general 14 3        # Reproduces A129553(8..14) in ~2.8 s
```

*(Note: `nplusk_centro_general.cpp` uses Clang's `__builtin_bitreverse64` intrinsic.)*

---

## Verified Record Tables

### 1. Table 1 Errata (Chatham–Kosters et al., BICA 65, 2012)

| Entry | $H_k(N)$ | $DC_k(N)$ | Published (2012) | **Corrected $C_k(N)$** | Exact Forensic Cause |
|---|---:|---:|---:|---:|---|
| **`C_4(21)`** | `38,520,604` | `3,148` | `38,493,012` | **`38,517,456`** | Subtracted $DC_4(24) = 27{,}592$ (one row down in Table 3) |
| **`C_5(23)`** | `911,776,136` | `1,328` | `911,776,136` | **`911,774,808`** | Omitted subtracting $DC_5(23) = 1{,}328$ |

### 2. Seven Shattered 2012 Timeouts (Tables 1 & 3)

| Target | Table | Exact Value | $H_k(N)$ | $DC_k(N)$ | Time (M5) |
|---|---|---:|---:|---:|---:|
| **`C_1(27)`** | Table 1 | **`1,019,126,776`** | `1,019,126,776` | `0` | `3.812 s` |
| **`C_1(29)`** | Table 1 | **`12,127,492,288`** | `12,127,492,288` | `0` | `48.292 s` |
| **`C_2(27)`** | Table 1 | **`12,138,305,928`** | `12,138,305,928` | `0` | `203.601 s` |
| **`C_4(24)`** | Table 1 | **`1,635,117,732`** | `1,635,145,324` | `27,592` | `134.723 s` |
| **`DC_5(43)`** | Table 3 | **`2,563,729,920`** | — | `2,563,729,920` | `69.571 s` |
| **`DC_4(40)`** | Table 3 | **`3,927,770,240`** | — | `3,927,770,240` | `143.228 s` |
| **`DC_8(36)`** | Table 3 | **`2,527,480,720`** | — | `2,527,480,720` | `166.235 s` |

### 3. Six New Terms for OEIS `A103331` ($N = 18..23$)

Using Burnside's lemma and Chatham's no-reflections theorem, $\mathrm{A103331}(N) = (\mathrm{A103330}(N) + C_1(N))/8$:

| $N$ | `A103330(N)` | `C_1(N)` | **`A103331(N)` (New Record)** |
|---:|---:|---:|---:|
| **18** | `12,485,203,304` | `0` | **`1,560,650,413`** |
| **19** | `110,956,890,352` | `100,536` | **`13,869,623,861`** |
| **20** | `1,028,589,512,656` | `0` | **`128,573,689,082`** |
| **21** | `9,801,351,322,432` | `952,392` | **`1,225,169,034,353`** |
| **22** | `97,731,300,891,440` | `0` | **`12,216,412,611,430`** |
| **23** | `1,014,610,719,838,792` | `9,969,216` | **`126,826,341,226,001`** |

### 4. Twenty-Two New Terms for OEIS `A399501` & `A399625` ($N = 20..30$)

| $N$ | **`A399501(N)`** (all 2-pawn) | **`A399625(N)`** ($D_4$-ineq) | Orbits Tested | Unsat Orbits | Time (ms) |
|---:|---:|---:|---:|---:|---:|
| 19 *(prev max)* | `39,198` | `5,028` | `5,133` | `105` | `19.74` |
| **20** | **`49,620`** | **`6,313`** | `6,428` | `115` | `26.14` |
| **21** | **`61,970`** | **`7,911`** | `8,038` | `127` | `32.04` |
| **22** | **`76,470`** | **`9,699`** | `9,837` | `138` | `41.41` |
| **23** | **`93,354`** | **`11,875`** | `12,026` | `151` | `52.22` |
| **24** | **`112,868`** | **`14,282`** | `14,445` | `163` | `60.08` |
| **25** | **`135,270`** | **`17,160`** | `17,337` | `177` | `74.95` |
| **26** | **`160,830`** | **`20,314`** | `20,504` | `190` | `91.29` |
| **27** | **`189,830`** | **`24,030`** | `24,235` | `205` | `113.71` |
| **28** | **`222,564`** | **`28,071`** | `28,290` | `219` | `140.24` |
| **29** | **`259,338`** | **`32,773`** | `33,008` | `235` | `169.34` |
| **30** | **`300,470`** | **`37,853`** | `38,103` | `250` | `205.19` |
