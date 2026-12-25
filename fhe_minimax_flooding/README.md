# Exact Minimax Optimal Noise Flooding for FHE, Threshold FHE, IND-CPA-D, and Circuit Privacy

This repository contains the paper, end-to-end Lean 4 formalization, and deterministic Python verification and benchmark suite for **Exact Minimax Optimal Noise Flooding for FHE, Threshold FHE, IND-CPA-D, and Circuit Privacy**.

## Overview of Results

Building on classical continuous Fisher-information theory on $[-M, M]$ (Huber 1964, 1981; Bickel 1981; Collins--Wiens 1985), we establish a complete, exact finite-sample discrete theory of noise flooding on $\mathbb{Z}^N$:

- **Theorem A (Exact Finite-Sample $N$-Dimensional Discrete Minimax Impossibility):** For every $M \in \mathbb{N}$, $B \ge 1$, $N \in \mathbb{N}$, and every discrete probability distribution $P$ supported on $[-M, M]^N$,
  $$1 - \cos^N\!\left(\frac{\pi}{L_{\max}(M, B) + 1}\right) \;\le\; \frac{1}{2^N} \sum_{\sigma \in \{\pm 1\}^N} H^2(P,\, P + B\sigma) \;\le\; \max_{\sigma \in \{\pm 1\}^N} H^2(P,\, P + B\sigma),$$
  where $L_{\max}(M, B) := \lfloor 2M/B \rfloor + 1 = \lceil(2M + 1)/B\rceil$, with zero asymptotic limits and zero continuous approximation error.
- **Theorem B (Exact Product Discrete Raised-Cosine Achievability):** The closed-form product discrete raised-cosine PMF $\mathrm{DRC}_M^{\otimes N}$ on $[-M, M]^N$ (strictly $0\%$ decryption failure probability) satisfies $A(\mathrm{DRC}_M, \mathrm{DRC}_M + e) \ge \cos(e\pi / (2(M+1)))$ (matching Theorem A identically at $B = 1$) and
  $$H^2(\mathrm{DRC}_M^{\otimes N},\, \mathrm{DRC}_M^{\otimes N} + e) \;\le\; \frac{\pi^2 \|e\|_2^2}{8(M + 1)^2}$$
  for all $M, N \in \mathbb{N}$ and all $e \in \mathbb{Z}^N$ with zero higher-order error term.
- **Theorem C (Unique Optimality of Constant-Time $d = 3$ Irwin--Hall $u_1 + u_2 + u_3$ Sampling):** Among all transcendental-free, constant-time $d$-fold sums of uniform samples on $[-M, M]$, $d = 3$ is uniquely optimal: its exact Fisher constant $I(\mathrm{IH}_3) = \frac{9\sqrt{3}}{2}\ln(2 + \sqrt{3}) \approx 10.2647 < 10.27$ sits within $4.00\%$ ($+0.0283$ bits of flooding radius) of $\pi^2$, strictly beating $d = 1$ (Uniform), $d = 2$ (Triangular), and all $d \ge 4$ via compact-support Cramér--Rao ($I(\mathrm{IH}_d) \ge 3d \ge 12$). Moreover, for every $m \ge 1$ and $e \in \mathbb{Z}$, the exact non-asymptotic bound $H^2(P, P + e) \le \frac{I(\mathrm{IH}_3)}{8(M + 1)^2}\, e^2$ holds for **both** odd widths $n = 2m + 1$ ($M = 3m$, `discIH3_hellingerSq_le`) and even widths $n = 2m$ ($M = \frac{3}{2}(2m - 1)$, `discIH3_even_hellingerSq_le`), immediately covering every power-of-two bit-masked uniform $u_i \sim \mathrm{Unif}\{0, \dots, 2^k - 1\}$ ($k \ge 1$, zero rejection sampling, `discIH3_pow2_hellingerSq_le`).
- **Theorem D (Adaptive $Q$-Query Composition, Le Cam TV, and Bit-Security):** Exact $Q$-round adaptive Hellinger affinity multiplicativity, $\ell_2$-budget subadditivity, Le Cam inequality $\mathrm{TV}(P, Q) \le \sqrt{1 - A(P, Q)^2} \le \sqrt{2 H^2(P, Q)}$, and Micciancio--Walter bit-security preservation $\Pr_P[E] \le 2\Pr_Q[E] + 4 H^2(P, Q)$, yielding $\mathrm{TV} \le \frac{\pi\sqrt{QN} B}{2(M+1)}$ against adaptive $Q$-query decryption adversaries.
- **Theorem E (Quantum Finite-Square-Well Rényi $D_\alpha$ Flooding & Finite-Sample Discrete Lower Bound):** Three-region completing-the-square Fisher lower bound $4\int(\psi')^2 \ge 4(k^2(1 - \delta) - \kappa^2\delta)$ for tail-constrained ($\delta$) densities, global monotonicity of the Rényi remainder kernel $h_\alpha$, exact non-asymptotic $L$-log-Lipschitz Rényi $D_\alpha$ upper bounds for both discrete and continuous Raised-Cosine-Laplace ($\mathrm{RCL}$) distributions (explicitly preserving the mandatory $e^{Le}$ factor), and exact finite-sample discrete Rényi--Hellinger monotonicity and tail-constrained lower bounds $D_\alpha(p + B \parallel p) \ge -2\ln(\cos(\pi/(L_{\max}(M, B) + 1)) + 2\sqrt{\delta}) \ge 2(1 - \cos(\pi/(L_{\max}(M, B) + 1)) - 2\sqrt{\delta})$ for all $\alpha > 1$.

## Repository Structure

| Path | Description |
|---|---|
| `paper.tex`, `paper.pdf` | Publication-ready manuscript with complete self-contained proofs |
| `lean/FHEMinimaxFlooding.lean` | Root Lean 4 module (11 lines) |
| `lean/FHEMinimaxFlooding/MinimaxLowerBound.lean` | Per-residue-class Dirichlet path eigenfunctions and Theorem A (498 lines) |
| `lean/FHEMinimaxFlooding/DiscreteRaisedCosine.lean` | Discrete raised-cosine PMF, Dirichlet-kernel monotonicity, and Theorem B (556 lines) |
| `lean/FHEMinimaxFlooding/IrwinHallOptimal.lean` | Continuous `IH_3` density, $C^1(\mathbb{R})$ derivative proof (`ih3Density_hasDerivAt`), exact Fisher constant, Cramér--Rao uniqueness, shift subquadraticity, and exact discrete `u_1 + u_2 + u_3` bounds for all odd, even, and power-of-two widths (Theorem C) (2,931 lines) |
| `lean/FHEMinimaxFlooding/AdaptiveComposition.lean` | DRC monotonicity, adaptive $Q$-query mechanisms, Le Cam TV, Micciancio--Walter bit-security, and Theorem D (780 lines) |
| `lean/FHEMinimaxFlooding/RenyiSquareWell.lean` | Quantum finite-square-well Fisher lower bound, discrete/continuous $L$-log-Lipschitz Rényi $D_\alpha$ upper bounds, and finite-sample discrete Rényi--Hellinger & tail-constrained lower bounds (Theorem E) (1,346 lines) |
| `scripts/verify_fhe_flooding.py` | Pure-Python 50-digit Decimal verification, Irwin--Hall tables, transparent FHE deployment benchmarks, and continuous/discrete `RCL-r` crossover analysis |
| `scripts/bench_flooding_c.c` | Zero-dependency C99 constant-time sampling microbenchmark comparing `u_1 + u_2 + u_3`, `DRC_M` (inverse-CDF & full-scan CDT), and Discrete Gaussian (Box--Muller & full-scan CDT) |

## Lean 4 Verification

All main theorems and supporting lemmas are formalized end-to-end in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) totaling **6,122 lines** (**5,758** Lake build jobs) with **zero `sorry`s**, **zero warnings**, and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only across all 53 audited theorems).

To build and verify the Lean 4 library:

```bash
cd lean
lake build
```

To audit axioms directly:

```bash
cd lean
lake env lean --stdin <<'EOF'
import FHEMinimaxFlooding
#print axioms FHEMinimaxFlooding.pathEig1D_eigen_eq
#print axioms FHEMinimaxFlooding.pathEig1D_eigen_le
#print axioms FHEMinimaxFlooding.pathEigND_sum_le
#print axioms FHEMinimaxFlooding.minimax_hellinger_lower_bound
#print axioms FHEMinimaxFlooding.exists_minimax_hellinger_lower_bound
#print axioms FHEMinimaxFlooding.drcPMF_sum_eq_one
#print axioms FHEMinimaxFlooding.drcPMF_tsum_eq_one
#print axioms FHEMinimaxFlooding.drc_hellingerAff_eq
#print axioms FHEMinimaxFlooding.drc_hellingerAff_one
#print axioms FHEMinimaxFlooding.dirichlet_kernel_eq
#print axioms FHEMinimaxFlooding.dirichlet_kernel_ge_mul_cos
#print axioms FHEMinimaxFlooding.drc_hellingerAff_ge_cos
#print axioms FHEMinimaxFlooding.drc_hellingerSq_le
#print axioms FHEMinimaxFlooding.prodDRC_hellingerAff_eq
#print axioms FHEMinimaxFlooding.prodDRC_hellingerSq_le
#print axioms FHEMinimaxFlooding.ih3Density_hasDerivAt
#print axioms FHEMinimaxFlooding.ih3Density_integral_eq_one
#print axioms FHEMinimaxFlooding.ih3_fisher_eq
#print axioms FHEMinimaxFlooding.ih3FisherConst_lt_1027
#print axioms FHEMinimaxFlooding.ih3FisherConst_lt_12
#print axioms FHEMinimaxFlooding.cramer_rao_fisher_ge_inv_var
#print axioms FHEMinimaxFlooding.ih3_strictly_better_than_ge_four
#print axioms FHEMinimaxFlooding.hellingerSq_shift_le_sq_mul_one
#print axioms FHEMinimaxFlooding.discIH3Count_eq_conv3
#print axioms FHEMinimaxFlooding.discIH3_sum_eq_one
#print axioms FHEMinimaxFlooding.discIH3_hellingerSq_le
#print axioms FHEMinimaxFlooding.discIH3EvenCount_eq_conv3
#print axioms FHEMinimaxFlooding.discIH3Even_sum_eq_one
#print axioms FHEMinimaxFlooding.discIH3_even_hellingerSq_le
#print axioms FHEMinimaxFlooding.discIH3_pow2_hellingerSq_le
#print axioms FHEMinimaxFlooding.drc_hellingerAff_antitone_step
#print axioms FHEMinimaxFlooding.drc_hellingerAff_ge_of_abs_le
#print axioms FHEMinimaxFlooding.adaptive_hellingerAff_ge
#print axioms FHEMinimaxFlooding.adaptive_hellingerSq_le_of_budget
#print axioms FHEMinimaxFlooding.tvDist_le_sqrt_one_sub_hellingerAff_sq
#print axioms FHEMinimaxFlooding.tvDist_le_sqrt_two_mul_hellingerSq
#print axioms FHEMinimaxFlooding.mw_bit_security_hellinger
#print axioms FHEMinimaxFlooding.adaptive_drc_hellingerAff_ge
#print axioms FHEMinimaxFlooding.adaptive_drc_l2_hellingerSq_le
#print axioms FHEMinimaxFlooding.adaptive_drc_l2_tv_le
#print axioms FHEMinimaxFlooding.adaptive_drc_tv_le
#print axioms FHEMinimaxFlooding.rcl_fisher_lower_bound
#print axioms FHEMinimaxFlooding.hAlpha_eq_double_integral
#print axioms FHEMinimaxFlooding.hAlpha_mono
#print axioms FHEMinimaxFlooding.discrete_renyi_moment_le
#print axioms FHEMinimaxFlooding.discrete_renyi_le_of_log_lipschitz
#print axioms FHEMinimaxFlooding.cont_log_ratio_sq_le_exp_mul_fisher
#print axioms FHEMinimaxFlooding.cont_renyi_le_of_log_lipschitz
#print axioms FHEMinimaxFlooding.renyiDiv_ge_neg_two_log_affinity
#print axioms FHEMinimaxFlooding.renyiDiv_ge_two_mul_hellingerSq
#print axioms FHEMinimaxFlooding.tail_constrained_hellingerAff_le
#print axioms FHEMinimaxFlooding.discrete_renyi_tail_lower_bound
#print axioms FHEMinimaxFlooding.discrete_renyi_tail_log_lower_bound
EOF
```

## Computational Benchmarks

### Python Verification & Deployment Suite

The verification script requires only the Python 3 standard library and runs in under 1 second:

```bash
python3 scripts/verify_fhe_flooding.py
```

It reproduces:
1. Exact 50-digit Decimal verification of Theorems A and B (`325` $(M, B)$ pairs / `11,375` vertices with residual $< 1.8 \times 10^{-62}$; `3,924` $(M, e)$ checks with residual $< 1.1 \times 10^{-59}$).
2. Continuous Irwin--Hall Fisher constants for $d = 1 \dots 8$ and discrete `u_1 + u_2 + u_3` verification (`7,700` odd-width checks and `744` power-of-two checks, zero violations).
3. Transparent FHE / Threshold FHE / IND-CPA-D / Circuit Privacy deployment benchmarks (`1.87`--`2.28` bits irreducible saving over optimal tight Gaussian with $0\%$ failure, `6.01`--`6.08` bits over deployed OpenFHE LMSS22, `11.35`--`21.35` bits over Uniform).
4. Continuous and discrete `RCL-r` Rényi $D_{128}$ benchmarks (`16.68x` discrete gain at $M/B = 10^5$ and explicit crossover near $M/B \approx 3,000$).

### Constant-Time C99 Sampling Microbenchmark

To compile and run the zero-dependency C99 sampling benchmark (`median` of `5 x 10^7` samples, deterministic seed, with automated moment and support sanity checks):

```bash
cc -O3 -march=native -std=c99 -Wall -Wextra -Werror scripts/bench_flooding_c.c -lm -o /tmp/bench_flooding_c
/tmp/bench_flooding_c
```

On Apple M5 (`arm64`, Apple clang 21.0.0) at matched radius $M = 767$ ($\sigma = 58.5$, $13.11\sigma$ for $2^{-128}$ tail):
- Constant-time bit-masked `u_1 + u_2 + u_3` ($k = 9$): **2.66 ns/sample** (`376.34 M/s`), and **2.26 ns/sample** (`441.89 M/s`) at FHE-scale $k = 40$ ($M \approx 1.65 \times 10^{12}$, $O(1)$ cost).
- Discrete Gaussian (non-CT Box--Muller): **5.56 ns/sample** (`179.89 M/s`, `2.09x` slower).
- Constant-time `DRC_M` Inverse-CDF (4 Newton steps, error $< 4.5 \times 10^{-16}$): **32.55 ns/sample** (`30.72 M/s`, `12.25x` slower).
- Constant-time `DRC_M` Full-Scan Half-CDT (768 entries): **44.37 ns/sample** (`22.54 M/s`, `16.70x` slower).
- Constant-time Discrete Gaussian Full-Scan Half-CDT ($13.11\sigma$, 768 entries): **44.38 ns/sample** (`22.53 M/s`, `16.70x` slower).

## Building the Paper

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
