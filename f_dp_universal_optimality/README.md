# Pointwise Universal Optimality in $f$-Differential Privacy: Wald's Complete Class Theorem for Gaussian DP, Approximate $(\varepsilon, \delta)$-DP, and Canonical Noise Mechanisms

This repository contains the paper, end-to-end Lean 4 formalization, and deterministic Python verification and benchmark suite for **Pointwise Universal Optimality in $f$-Differential Privacy: Wald's Complete Class Theorem for Gaussian DP, Approximate $(\varepsilon, \delta)$-DP, and Canonical Noise Mechanisms**.

## Overview of Results

Generalizing Ghosh--Roughgarden--Sundararajan (STOC 2009; SIAM J. Comput. 2012) and Gupte--Sundararajan (PODS 2010) from pure $\varepsilon$-DP to hypothesis-testing $f$-differential privacy ($f$-DP), $\mu$-Gaussian DP ($\mu$-GDP / DP-SGD), and approximate $(\varepsilon, \delta)$-DP, we establish four main theorems:

- **Theorem A (Wald's Complete Class Theorem for $f$-DP & Database Lifting):** For any trade-off function $f$ admitting a symmetric Canonical Noise Distribution (CND) $N$---uniformly supporting both unbounded ($R = +\infty$) and compactly supported ($R < +\infty$) CNDs via the extended-real quantile convention $q_N(0) = -R$, $q_N(1) = +R$---every non-oblivious prefix-$f$-DP mechanism $M$ on $\{0, \dots, n\}$ and every single-crossing loss $L$ is **pointwise risk-dominated** across every state $i \in \{0, \dots, n\}$ by a monotone threshold post-processing $M_{x^*}$ of $i + N$. Compactness of monotone vectors in $\overline{\mathbb{R}}^m$ yields exact Bayesian and deterministic minimax attainment, together with arbitrary database-universe minimax lifting along adjacent chains and exchangeable-prior Bayesian lifting on $\{0, 1\}^n$ via adjacent-flip coupling and Jensen's inequality.
- **Theorem B (Complete Instantiations for $(\varepsilon, \delta)$-DP, $\mu$-GDP, and Pure $\varepsilon$-DP):** Complete CND constructions and **full** $f$-DP proofs (over all measurable sets and randomized tests) for (1) approximate $(\varepsilon, \delta)$-DP via the compactly supported closed-form $\mathrm{Tulap}(\varepsilon, \delta)$ CND (showing $R_{\mathrm{Tulap}} > 1/2$ and $R_{\mathrm{Tulap}} = 1 \iff \delta = 1/2$), (2) $\mu$-GDP via $\mathcal{N}(0, 1/\mu^2)$ via Neyman--Pearson Gaussian MLR, and (3) pure $\varepsilon$-DP recovering GRS/Gupte--Sundararajan plus exact ball-mass formula and simultaneous ball-mass optimality of discrete Rounded Tulap ($\mathrm{BATG}$).
- **Theorem C (Simultaneous Loss-Independent Minimax Universal Optimality over $\mathbb{Z}$):** For every unimodal symmetric CND (concave CDF on $[0, \infty)$), a calculus-free midpoint window inequality yields an explicit finite-$n$ minimax rate lower bound with factor $(1 - \frac{2m-1}{n+1})$ and, by clamping as $n \to \infty$, **simultaneous loss-independent minimax universal optimality over $\mathbb{Z}$** for the single midpoint-rounded mechanism $\lfloor i + N + 1/2 \rfloor$ across **all** bounded and unbounded symmetric monotone losses ($L_1$, $L_2^2$, ball losses, etc.) and **all** non-oblivious prefix-$f$-DP mechanisms. In particular, Rounded Gaussian $\lfloor i + \mathcal{N}(0, 1/\mu^2) + 1/2 \rfloor$ is simultaneously minimax optimal over $\mathbb{Z}$ for $\mu$-GDP, and Rounded Tulap is simultaneously minimax optimal over $\mathbb{Z}$ for $(\varepsilon, \delta)$-DP.
- **Theorem D (Three Sharp Converses):** Strict failure of universal optimality when dropping (1) single-crossing loss (strict gap on $\{0, 1, 2\}$ for all measurable randomized post-processings of Gaussian and Tulap CNDs, up to $1.50\times$), (2) unit sensitivity ($\Delta = 2$ trade-off bound $e^\varepsilon \Pr[|Z| \le 1] + \Pr[|Z| = 0] \le e^\varepsilon - 1 + 2\delta$ violated simultaneously by explicit witnesses $Z_0, Z_1$), or (3) prior exchangeability (non-oblivious mechanism on $\{0, 1\}^3$ with $\Pi(100) = \Pi(011) = 1/2$ achieving risk $F_{\varepsilon,\delta}(-3/2) < (1-\delta)/(e^\varepsilon + 1)$).

## Repository Structure

| Path | Description |
|---|---|
| `paper.tex`, `paper.pdf` | Publication-ready manuscript with complete self-contained proofs |
| `lean/FDPUniversalOptimality.lean` | Root Lean 4 module (11 lines) |
| `lean/FDPUniversalOptimality/CompleteClass.lean` | Extended-real CND framework, Wald complete class theorem, exact Bayesian/minimax attainment, chain & exchangeable database lifting (Theorem A) (1,599 lines) |
| `lean/FDPUniversalOptimality/TulapCND.lean` | Exact $(\varepsilon, \delta)$-DP trade-off function, closed-form $\mathrm{Tulap}(\varepsilon, \delta)$ CND, $R_{\mathrm{Tulap}} = 1 \iff \delta = 1/2$, full $(\varepsilon, \delta)$-DP over all measurable tests/sets (Theorem B(1)) (1,449 lines) |
| `lean/FDPUniversalOptimality/GaussianCND.lean` | Standard Gaussian $\mathcal{N}(0, 1/\mu^2)$ CND, full $\mu$-GDP proof via Neyman--Pearson MLR (Theorem B(2)), and mandatory $\mu$-GDP Discrete Gaussian scale-inflation theorem (Proposition 7.1) (906 lines) |
| `lean/FDPUniversalOptimality/DiscreteBATG.lean` | Pure $\varepsilon$-DP GRS/Gupte--Sundararajan recovery, discrete Rounded Tulap ($\mathrm{BATG}$) exact ball mass, full $(\varepsilon, \delta)$-DP, and simultaneous ball-mass optimality (Theorem B(3)) (512 lines) |
| `lean/FDPUniversalOptimality/Converses.lean` | Three sharp converses: non-monotone loss gap, sensitivity $\Delta = 2$ impossibility with witnesses $Z_0, Z_1$, and non-exchangeable prior counterexample on $\{0, 1\}^3$ (Theorem D) (1,477 lines) |
| `lean/FDPUniversalOptimality/MinimaxZ.lean` | Calculus-free unimodal midpoint inequality, CDF concavity proofs, finite-$n$ minimax rate lower bound, and simultaneous loss-independent minimax optimality over $\mathbb{Z}$ for $\mu$-GDP, $(\varepsilon, \delta)$-DP, and pure $\varepsilon$-DP (Theorem C) (1,321 lines) |
| `scripts/verify_fdp_optimality.py` | Zero-dependency deterministic Python verification & production benchmark suite (6 parts) |

## Lean 4 Verification

All main theorems and supporting lemmas are formalized end-to-end in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) totaling **7,275 lines** (**5,802** Lake build jobs) with **zero `sorry`s**, **zero warnings**, and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only across all 45 audited public theorems).

To build and verify the Lean 4 library:

```bash
cd lean
lake build
```

To audit axioms directly across all 45 public theorems:

```bash
cd lean
lake env lean --stdin <<'EOF'
import FDPUniversalOptimality
#print axioms FDPUniversalOptimality.thresholdMech_prefixFDP
#print axioms FDPUniversalOptimality.optThresholds_monotone
#print axioms FDPUniversalOptimality.wald_complete_class_fDP
#print axioms FDPUniversalOptimality.universal_bayes_optimal
#print axioms FDPUniversalOptimality.universal_minimax_optimal
#print axioms FDPUniversalOptimality.minimax_database_chain_lifting
#print axioms FDPUniversalOptimality.countAvg_prefixFDP
#print axioms FDPUniversalOptimality.exchangeable_bayes_lifting
#print axioms FDPUniversalOptimality.convexOn_f_edp
#print axioms FDPUniversalOptimality.f_edp_symm
#print axioms FDPUniversalOptimality.tulapPureCDF_cnd_eq
#print axioms FDPUniversalOptimality.R_tulap_eq_one_iff
#print axioms FDPUniversalOptimality.tulapCDF_cnd_eq
#print axioms FDPUniversalOptimality.tulap_full_edp_test
#print axioms FDPUniversalOptimality.tulap_full_edp
#print axioms FDPUniversalOptimality.tulap_wald_complete_class
#print axioms FDPUniversalOptimality.tulap_universal_bayes_optimal
#print axioms FDPUniversalOptimality.tulap_universal_minimax_optimal
#print axioms FDPUniversalOptimality.gaussian_full_gdp
#print axioms FDPUniversalOptimality.gaussian_wald_complete_class
#print axioms FDPUniversalOptimality.gaussian_universal_bayes_optimal
#print axioms FDPUniversalOptimality.gaussian_universal_minimax_optimal
#print axioms FDPUniversalOptimality.discreteGaussian_naive_violates_gdp
#print axioms FDPUniversalOptimality.pure_eps_wald_complete_class
#print axioms FDPUniversalOptimality.pure_eps_universal_bayes_optimal
#print axioms FDPUniversalOptimality.pure_eps_universal_minimax_optimal
#print axioms FDPUniversalOptimality.batg_tail_eq
#print axioms FDPUniversalOptimality.batg_is_edp
#print axioms FDPUniversalOptimality.oblivious_edp_ball_le_batg
#print axioms FDPUniversalOptimality.nonmonotone_gap_gaussian
#print axioms FDPUniversalOptimality.nonmonotone_gap_tulap
#print axioms FDPUniversalOptimality.sens_two_tradeoff_bound
#print axioms FDPUniversalOptimality.sensitivity_two_impossibility
#print axioms FDPUniversalOptimality.nonexchangeable_prior_counterexample
#print axioms FDPUniversalOptimality.unimodal_window_tail_ge_midpoint
#print axioms FDPUniversalOptimality.concaveOn_Ici_stdNormalCDF
#print axioms FDPUniversalOptimality.concaveOn_Ici_gaussCDF
#print axioms FDPUniversalOptimality.concaveOn_Ici_tulapPureCDF
#print axioms FDPUniversalOptimality.concaveOn_Ici_tulapCDF
#print axioms FDPUniversalOptimality.finite_domain_minimax_rate_lower_bound
#print axioms FDPUniversalOptimality.roundedCNDMech_prefixFDPZ
#print axioms FDPUniversalOptimality.simultaneous_minimax_universal_optimality_Z
#print axioms FDPUniversalOptimality.gaussian_simultaneous_minimax_Z
#print axioms FDPUniversalOptimality.tulap_simultaneous_minimax_Z
#print axioms FDPUniversalOptimality.pure_eps_simultaneous_minimax_Z
EOF
```

## Computational Benchmarks

The deterministic verification and benchmark script requires only the Python 3 standard library and runs in under 1 second:

```bash
python3 scripts/verify_fdp_optimality.py
```

It reproduces all 6 parts reported in the paper:
1. **Wald Pointwise Risk Dominance & Threshold Monotonicity:** 1,000 random non-oblivious mechanisms (5,001 states, 5,032 boundary $0/1$ entries) across GDP and Tulap regimes with 0 violations.
2. **Closed-Form $\mathrm{Tulap}(\varepsilon, \delta)$ CND & $\mathrm{BATG}$ Grid:** 60 $(\varepsilon, \delta)$ pairs (12,000 CND checks, 1,200 $\mathrm{BATG}$ checks), confirming $R_{\mathrm{Tulap}} > 1/2$ and $R_{\mathrm{Tulap}} = 1 \iff \delta = 1/2$.
3. **Sharp Converses:** Non-monotone loss gap on $\{0, 1, 2\}$ (up to $1.50\times$), sensitivity $\Delta = 2$ witnesses $Z_0, Z_1$, and $\{0, 1\}^3$ non-exchangeable prior counterexample (risk dropping to `0.000000` vs `0.134471` at $\mathrm{Tulap}(1.0, 0.5)$).
4. **$(\varepsilon, \delta)$-DP Production Benchmark:** Rounded Tulap vs. exact-calibrated 2020 U.S. Census Discrete Gaussian, Balle--Wang Analytic Gaussian, and Pure Geometric (**71.32%--95.29%** $L_1$ reduction for $\varepsilon \in [1.0, 4.0]$, **59.37%--95.29%** across $\varepsilon \in [0.1, 4.0]$; **63.74%--81.57%** $L_2$ RMSE reduction; **57.1%--100%** 95%-CI reduction relative to Discrete Gaussian, with virtually identical savings vs. Analytic Gaussian).
5. **Simultaneous $\mathbb{Z}$-Minimax & $\mu$-GDP (DP-SGD) Benchmark:** 8,688 unimodal midpoint checks (0 violations), numerical verification (complementing Proposition 7.1, formally verified in Lean 4 as `discreteGaussian_naive_violates_gdp`) that naive $\sigma = 1/\mu$ Discrete Gaussian strictly violates $\mu$-GDP at $k = 0$ (requiring **+4.18%--46.32%** scale inflation for $\mu \in [1.0, 4.0]$), and strict dominance of Rounded Gaussian on every tail $m \ge 2$, $L_1$, and $L_2$.
6. **Finite-Domain $L_1$ Bayes-Optimal Thresholds on $\{0, \dots, n\}$:** Contrasting $\mu$-GDP (strict gains even under uniform prior: 2.33% at $n = 2$, and up to 9.27% under $e^{-i/2}$) against $\mathrm{Tulap}$'s $\varepsilon > \ln 2$ robustness regime (`0.00%` gap for mild priors, jumping to **33.59%** under $e^{-1.5i}$ skew or **13.52%** at $\varepsilon = 0.5$).

## Building the Paper

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
