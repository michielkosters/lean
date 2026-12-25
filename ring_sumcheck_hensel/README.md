# Exact Hensel--Hasse Valuation-Drift Soundness for Higher-Degree Ring Sumcheck

This repository contains the paper, end-to-end Lean 4 formalization, and exact-rational Python verification and benchmark suite for **Exact Hensel--Hasse Valuation-Drift Soundness for Higher-Degree Ring Sumcheck** over arbitrary finite chain rings (including $\mathbb{Z}/p^k\mathbb{Z}$, Galois rings $\mathrm{GR}(p^k, r)$, and $\mathbb{F}_q[T]/(T^k)$) and finite ring products.

## Overview of Results

Let $R$ be any finite chain ring of residue field cardinality $q := |R/(\pi)| \ge 2$, uniformizer $\pi$, and nilpotency length $L := \mathrm{len}(R) \ge 1$ ($\pi^L = 0$, $\pi^{L-1} \neq 0$), with truncated $\pi$-adic valuation $v_\pi : R \to \{0, \dots, L\}$.

- **Theorem A (Exact Single-Round Hensel--Hasse DP and Constructive Sharpness):** For any $k \le L$, $d \in \mathbb{N}$, and monotone non-decreasing payoff $\varphi : \mathbb{N} \to \mathbb{R}$:
  - Every primitive $f \in R[X]$ with $\deg(\bar{f}) \le d$ satisfies $\mathbb{E}_{r \sim R}[\varphi(\min(k, v_\pi(f(r))))] \le \Phi_k(d, \varphi; q)$ (`hensel_expectation_le_Phi`).
  - If additionally $f(0) + f(1) \in R^\times$, then $\mathbb{E}_{r \sim R}[\varphi(\min(k, v_\pi(f(r))))] \le \Phi_k^{\mathrm{cap}}(d, \varphi; q)$ (`hensel_expectation_le_PhiCap`).
  - Both bounds are attained *exactly* for every $d \ge 1$ by constructive full-degree-$d$ monic and Sumcheck-admissible polynomials (`exists_monic_poly_eq_Phi`, `exists_sumcheck_poly_eq_PhiCap`) built via division-free Hensel lifts (`henselLift`).
- **Theorem B (Universal Superadditive MGF, Closed-Form Soundness, and Multilinear Exactness):**
  - The branch kernel $g(x) = q(\lambda^x - 1)/(q - \lambda^x)$ is superadditive for $q > 0$, $\lambda \ge 1$, $\lambda^{a+b} < q$ (`mgf_kernel_superadditive`), yielding the depth-independent universal MGF bound $\mathbb{E}[\lambda^{\min(k, v_\pi(f(r)))}] \le (1 - 1/q)/(1 - \lambda^d/q)$ for all $d \in \mathbb{N}$ and $\lambda \ge 1$ with $\lambda^d < q$ (`Phi_mgf_le`, `hensel_mgf_le`), heterogeneous-degree product-MGF bounds (`W_uncap_le_prod_mgf`, `adaptive_sumcheck_le_prod_mgf`), and the batched R1CS zero-check specialization (`adaptive_sumcheck_batched_zerocheck_mgf`).
  - For any $m$-round adaptive Sumcheck prover ($m \ge 1$, $d \ge 1$, $d_i \le d$, guard gap $t = L - v_\pi(\Delta) \ge 1$) under the sharp side condition $md \le t(q - 1)$,
    $$\mathrm{winProb}(P) \le \left(1 - \frac{1}{q}\right)^m \left(\frac{t + md}{md}\right)^m \left(\frac{t + md}{t}\right)^{t/d} q^{-t/d}$$
    (`adaptive_sumcheck_closed_form`).
  - In the multilinear ($d = 1$) case, exact adaptive Sumcheck soundness equals the exact negative-binomial tail $\mathrm{negBinTail}(q, m, L - v_\pi(\Delta))$ (`multilinear_exact_negbin`).
- **Theorem C (Exact All-Degree Adaptive Sumcheck, $d > q$ Valuation-Dropping Phase Transition, and CRT Factorization):**
  - **Complete exact all-degree characterization and ring-independent invariance:** For *every* finite chain ring $R$ and *every* degree schedule $\mathbf{d}$ with $d_i \ge 1$ (with *no* $d_i \le q$ restriction), $\mathrm{maxWinProb}(R, \mathbf{d}, \Delta) = W_{\mathrm{exact}}(q, L, \mathbf{d}, v_\pi(\Delta))$ (`adaptive_sumcheck_exact_all_degrees`, via the point-constrained DP `PhiAt0`, constrained fiber operator `valCon`, and Sumcheck DP `PhiSum`, attained constructively via zero-root monic lifts `exists_monic_poly_eq_Phi_eval_zero`). Consequently, any two finite chain rings with identical $(q, L, v_\pi(\Delta))$---such as mixed-characteristic $\mathbb{Z}/p^k\mathbb{Z}$ (`instFiniteChainRingZModPow`) and equal-characteristic $\mathbb{F}_p[T]/(T^k)$ (`TruncPoly`, `instFiniteChainRingTruncPoly`)---have identical adaptive Sumcheck soundness for every schedule (`maxWinProb_eq_of_q_len_val`, `maxWinProb_F2T3_1_3_and_3_1`, `maxWinProb_Z9_eq_F3T2_deg4`).
  - **Universal sandwich and exact collapse for $d_i \le q$:** Always $W_{\mathrm{cap}} \le W_{\mathrm{exact}} \le W_{\mathrm{uncap}}$ (`adaptive_sumcheck_le_uncapped_DP`, `W_exact_le_W_uncap_ring`), and whenever $1 \le d_i \le q$ for all rounds, valuation-dropping never helps and $\mathrm{maxWinProb}(R, \mathbf{d}, \Delta) = W_{\mathrm{exact}}(q, L, \mathbf{d}, v_\pi(\Delta)) = W_{\mathrm{cap}}(q, L, \mathbf{d}, v_\pi(\Delta))$ (`adaptive_sumcheck_exact_of_le_q`, `W_exact_eq_W_cap_of_le_q_ring`).
  - **Sharp valuation-dropping phase transition at $d > q$:** Over both $\mathbb{Z}/8\mathbb{Z}$ and $\mathbb{F}_2[T]/(T^3)$, $e(X) = 2X + X^2 - X^3$ achieves $5/8 > 1/2 = \Phi_2^{\mathrm{cap}}(3, \mathbf{1}_{\ge 2}; 2)$ single-round (`valuation_drop_single_round_Z8`) and $\mathrm{maxWinProb}(\mathbb{Z}/8\mathbb{Z}, [1, 3], 1) = \mathrm{maxWinProb}(\mathbb{F}_2[T]/(T^3), [1, 3], 1) = W_{\mathrm{exact}}(2, 3, [1, 3], 0) = 5/8 > 9/16 = W_{\mathrm{cap}}$ two-round (`maxWinProb_Z8_1_3`, `valuation_drop_beats_capped_Z8`, `W_exact_2_3_1_3`, `maxWinProb_F2T3_1_3_and_3_1`).
  - **Exact CRT factorization:** Over any finite product $\prod_{j=1}^r R_j$ (and coprime $\mathbb{Z}/(mn)\mathbb{Z}$), adaptive Sumcheck soundness factors multiplicatively (`maxWinProb_prod`, `crt_sumcheck_factorization`, `crt_sumcheck_zmod_coprime`).
- **Theorem D (Bidirectional Ordering Reversal, Adaptive-vs-Static Separation, and Zero-Range-Proof $64$-Bit Modulus-Lift Soundness):**
  - **Bidirectional variable-ordering reversal:** Neither decreasing nor ascending degree order is universally optimal---even on the exact same ring and even strictly below $q$ (where root-capping never activates and $\mathrm{maxWinProb} = W_{\mathrm{cap}} = W_{\mathrm{uncap}}$ by `W_cap_eq_W_uncap_of_lt_q`, `adaptive_sumcheck_eq_W_uncap_of_lt_q`):
    - Over $\mathbb{Z}/27\mathbb{Z}$ ($q = 3$, $L = 3$, $d_i \le q$): decreasing $[2, 1]$ beats ascending $[1, 2]$ ($23/81 < 25/81$), whereas ascending $[2, 3]$ beats decreasing $[3, 2]$ ($42/81 = 14/27 < 43/81$; `bidirectional_ordering_reversal_Z27`).
    - Over $\mathbb{Z}/25\mathbb{Z}$ ($q = 5$, $L = 2$, $d_i < q$, zero root-capping): decreasing $[2, 1]$ beats ascending $[1, 2]$ ($29/125 < 33/125$), whereas ascending $[2, 3]$ beats decreasing $[3, 2]$ ($52/125 < 53/125$; `bidirectional_ordering_reversal_Z25_sub_q`).
    - Additional asymmetries over $\mathbb{Z}/8\mathbb{Z}$ ($9/16$ for $[3, 1]$ vs. $5/8$ for $[1, 3]$) and four-round $\mathbb{Z}/2^8\mathbb{Z}$ ($349/1024$ for $[2, 2, 1, 1]$ vs. $391/1024$ for $[1, 1, 2, 2]$).
  - **Adaptive strictly beats static (both schedule directions, including $d_i < q$):** By universal bivariate transpose symmetry (`staticWinProb_le_min_adaptive`), static $(1, 2)$ provers over $\mathbb{Z}/27\mathbb{Z}$ win with probability $\le 23/81 < 25/81$ (`adaptive_beats_static_Z27`), static $(3, 2)$ provers over $\mathbb{Z}/27\mathbb{Z}$ win with probability $\le 42/81 < 43/81$ (`adaptive_beats_static_Z27_3_2`), static $(3, 2)$ provers over $\mathbb{Z}/25\mathbb{Z}$ ($d_i < q$) win with probability $\le 52/125 < 53/125$ (`adaptive_beats_static_Z25_3_2`), and static $(1, 3)$ provers over $\mathbb{Z}/8\mathbb{Z}$ win with probability $\le 9/16 < 5/8$ (`adaptive_beats_static_Z8`).
  - **Zero-range-proof $64$-bit modulus lifting:** Lifting $64$-bit multiplication into $\mathbb{Z}/2^{64+\ell}\mathbb{Z}$ with an un-range-checked wrap witness $q_w$ unconditionally guarantees guard gap $t \ge \ell + 1$ (`modulus_lift_mul_soundness_64`, `modulus_lift_64_sumcheck_soundness`), yielding $18.09\times$ ($d = 2$, $\mathbb{Z}/2^{474}\mathbb{Z}$) and $12.61\times$ ($d = 3$, $\mathbb{Z}/2^{680}\mathbb{Z}$) smaller elements than $\mathrm{GR}(2^{64}, 134)$ at $128$-bit security.

## Repository Structure

| Path | Description |
|---|---|
| `paper.tex`, `paper.pdf` | Publication-ready manuscript with complete self-contained proofs |
| `lean/RingSumcheckHensel.lean` | Root Lean 4 module (12 lines) |
| `lean/RingSumcheckHensel/ChainRing.lean` | `FiniteChainRing` typeclass, truncated valuation, uniform fiber-sampling identity, refined division-free Hasse--Taylor factorization (`hensel_hasse_factorization_strict`, `hensel_hasse_factorization`), division-free `henselLift`, mixed-characteristic `ZMod (p ^ k)` instance, and equal-characteristic `TruncPoly F k` ($\mathbb{F}_q[T]/(T^k)$) instance (1,061 lines) |
| `lean/RingSumcheckHensel/HenselDP.lean` | `bestGain`, `Phi`, `PhiCap`, depth-shift monotonicity, degree-1 collapse, and Theorem A upper bounds + constructive sharpness including zero-root monic (`exists_monic_poly_eq_Phi_eval_zero`) and unit-at-$0$ (`exists_poly_at0_unit_eq_PhiCap`) witnesses (1,556 lines) |
| `lean/RingSumcheckHensel/AdaptiveSumcheck.lean` | `AdaptiveProver`, `winProb`, `maxWinProb`, `W_uncap`, `W_cap`, kernel-reducible integer evaluators (`PhiZ`, `PhiCapZ`, `W_capTableZ`), Theorem C exactness for $d_i \le q$, $\mathbb{Z}/8\mathbb{Z}$ valuation-dropping phase transition, and CRT factorization (1,598 lines) |
| `lean/RingSumcheckHensel/AllDegreeDP.lean` | Exact all-degree single-round and multi-round dynamic programs (`PhiAt0`, `valCon`, `PhiSum`, `W_exact`), target-valuation monotonicity (`PhiAt0_mono_w`), complete all-degree adaptive Sumcheck exactness (`adaptive_sumcheck_exact_all_degrees`), ring-independent invariance across mixed- and equal-characteristic chain rings (`maxWinProb_eq_of_q_len_val`, `maxWinProb_F2T3_1_3_and_3_1`, `maxWinProb_Z9_eq_F3T2_deg4`), and kernel-reducible evaluators (`PhiAt0Z`, `PhiSumZ`, `W_exactTableZ`) (2,693 lines) |
| `lean/RingSumcheckHensel/UniversalMGF.lean` | Four-line superadditivity lemma (`mgf_kernel_superadditive`), universal MGF bound (`hensel_mgf_le`), heterogeneous product-MGF and batched zero-check bounds (`W_uncap_le_prod_mgf`, `adaptive_sumcheck_le_prod_mgf`, `adaptive_sumcheck_batched_zerocheck_mgf`), closed-form Chernoff bound (`adaptive_sumcheck_closed_form`), and multilinear negative-binomial exactness (`multilinear_exact_negbin`) (639 lines) |
| `lean/RingSumcheckHensel/Separations.lean` | Bidirectional variable-ordering reversals ($\mathbb{Z}/27\mathbb{Z}$ and strictly sub-$q$ $\mathbb{Z}/25\mathbb{Z}$ with general $W_{\mathrm{cap}} = W_{\mathrm{uncap}}$ equivalence for $d_i < q$), asymmetries over $\mathbb{Z}/8\mathbb{Z}$ and $\mathbb{Z}/2^8\mathbb{Z}$, universal bivariate transpose symmetry, adaptive-vs-static separations in both schedule directions, and zero-range-proof $64$-bit modulus-lift R1CS soundness (794 lines) |
| `scripts/verify_ring_sumcheck.py` | Pure-Python exact-rational verification of Theorems A--D (including exact all-degree `W_exact` across mixed- and equal-characteristic rings), soundness cliff over $\mathbb{Z}/2^{256}\mathbb{Z}$, and concrete $\mathbb{Z}/2^{64}\mathbb{Z}$ SNARK benchmarks |

## Lean 4 Verification

All main theorems and supporting lemmas are formalized end-to-end in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) totaling **8,353 lines** (**4,316** Lake build jobs) with **zero `sorry`s**, **zero warnings**, and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only across all 72 theorems).

To build and verify the Lean 4 library:

```bash
cd lean
lake build
```

To audit axioms directly:

```bash
cd lean
lake env lean --stdin <<'EOF'
import RingSumcheckHensel
#print axioms RingSumcheckHensel.FiniteChainRing.hensel_hasse_factorization_strict
#print axioms RingSumcheckHensel.FiniteChainRing.hensel_hasse_factorization
#print axioms RingSumcheckHensel.FiniteChainRing.exists_content_factorization
#print axioms RingSumcheckHensel.hensel_expectation_le_Phi
#print axioms RingSumcheckHensel.hensel_expectation_le_PhiCap
#print axioms RingSumcheckHensel.exists_monic_poly_eq_Phi_eval_zero
#print axioms RingSumcheckHensel.exists_monic_poly_eq_Phi
#print axioms RingSumcheckHensel.exists_sumcheck_poly_eq_PhiCap
#print axioms RingSumcheckHensel.exists_poly_at0_unit_eq_PhiCap
#print axioms RingSumcheckHensel.mgf_kernel_superadditive
#print axioms RingSumcheckHensel.Phi_mgf_le
#print axioms RingSumcheckHensel.hensel_mgf_le
#print axioms RingSumcheckHensel.W_uncap_le_prod_mgf
#print axioms RingSumcheckHensel.adaptive_sumcheck_le_prod_mgf
#print axioms RingSumcheckHensel.adaptive_sumcheck_batched_zerocheck_mgf
#print axioms RingSumcheckHensel.W_uncap_chernoff_le
#print axioms RingSumcheckHensel.W_uncap_closed_form
#print axioms RingSumcheckHensel.adaptive_sumcheck_closed_form
#print axioms RingSumcheckHensel.W_cap_multilinear_eq_negBinTail
#print axioms RingSumcheckHensel.multilinear_exact_negbin
#print axioms RingSumcheckHensel.adaptive_sumcheck_le_uncapped_DP
#print axioms RingSumcheckHensel.exists_adaptive_prover_eq_W_cap
#print axioms RingSumcheckHensel.winProb_le_W_cap_of_le_q
#print axioms RingSumcheckHensel.adaptive_sumcheck_exact_of_le_q
#print axioms RingSumcheckHensel.valuation_drop_single_round_Z8
#print axioms RingSumcheckHensel.maxWinProb_Z8_1_3
#print axioms RingSumcheckHensel.valuation_drop_beats_capped_Z8
#print axioms RingSumcheckHensel.maxWinProb_prod
#print axioms RingSumcheckHensel.crt_sumcheck_factorization
#print axioms RingSumcheckHensel.crt_sumcheck_zmod_coprime
#print axioms RingSumcheckHensel.PhiAt0_mono_w
#print axioms RingSumcheckHensel.expectation_at_point_prim_le_PhiAt0
#print axioms RingSumcheckHensel.expectation_at_point_le_PhiAt0
#print axioms RingSumcheckHensel.exists_poly_at0_eq_PhiAt0
#print axioms RingSumcheckHensel.sumcheck_step_le_PhiSum
#print axioms RingSumcheckHensel.exists_sumcheck_poly_eq_PhiSum
#print axioms RingSumcheckHensel.winProb_le_W_exact
#print axioms RingSumcheckHensel.exists_adaptive_prover_eq_W_exact
#print axioms RingSumcheckHensel.adaptive_sumcheck_exact_all_degrees
#print axioms RingSumcheckHensel.maxWinProb_eq_of_q_len_val
#print axioms RingSumcheckHensel.W_exact_eq_W_cap_of_le_q_ring
#print axioms RingSumcheckHensel.W_exact_le_W_uncap_ring
#print axioms RingSumcheckHensel.W_exact_2_3_1_3
#print axioms RingSumcheckHensel.W_exact_2_3_3_1
#print axioms RingSumcheckHensel.maxWinProb_F2T3_1_3_and_3_1
#print axioms RingSumcheckHensel.maxWinProb_Z9_eq_F3T2_deg4
#print axioms RingSumcheckHensel.maxWinProb_Z27_1_2
#print axioms RingSumcheckHensel.maxWinProb_Z27_2_1
#print axioms RingSumcheckHensel.variable_ordering_asymmetry_Z27
#print axioms RingSumcheckHensel.maxWinProb_Z27_2_3
#print axioms RingSumcheckHensel.maxWinProb_Z27_3_2
#print axioms RingSumcheckHensel.bidirectional_ordering_reversal_Z27
#print axioms RingSumcheckHensel.W_cap_eq_W_uncap_of_lt_q
#print axioms RingSumcheckHensel.adaptive_sumcheck_eq_W_uncap_of_lt_q
#print axioms RingSumcheckHensel.maxWinProb_Z25_1_2
#print axioms RingSumcheckHensel.maxWinProb_Z25_2_1
#print axioms RingSumcheckHensel.maxWinProb_Z25_2_3
#print axioms RingSumcheckHensel.maxWinProb_Z25_3_2
#print axioms RingSumcheckHensel.bidirectional_ordering_reversal_Z25_sub_q
#print axioms RingSumcheckHensel.maxWinProb_Z8_3_1
#print axioms RingSumcheckHensel.variable_ordering_asymmetry_Z8
#print axioms RingSumcheckHensel.maxWinProb_Z256_2_2_1_1
#print axioms RingSumcheckHensel.maxWinProb_Z256_1_1_2_2
#print axioms RingSumcheckHensel.variable_ordering_asymmetry_Z256
#print axioms RingSumcheckHensel.staticWinProb_le_min_adaptive
#print axioms RingSumcheckHensel.adaptive_beats_static_Z27
#print axioms RingSumcheckHensel.adaptive_beats_static_Z8
#print axioms RingSumcheckHensel.adaptive_beats_static_Z27_3_2
#print axioms RingSumcheckHensel.adaptive_beats_static_Z25_3_2
#print axioms RingSumcheckHensel.modulus_lift_mul_soundness
#print axioms RingSumcheckHensel.modulus_lift_mul_soundness_64
#print axioms RingSumcheckHensel.modulus_lift_64_sumcheck_soundness
EOF
```

## Computational Benchmarks

The verification script requires only the Python 3 standard library and runs in roughly 11 seconds:

```bash
python3 scripts/verify_ring_sumcheck.py
```

It reproduces:
1. 40/40 exact rational BF = DP = constructive monic/Sumcheck witness checks for Theorem A.
2. 24 exact MGF checks, the $(q, d, m, t) = (2, 2, 1, 1)$ boundary counterexample, and 108 guarded Theorem B parameter checks.
3. 54/54 exact rational brute-force checks of the all-degree DP $\Phi^{\Sigma}$ in the valuation-dropping phase $d > q$ across both mixed-characteristic ($\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/8\mathbb{Z}, \mathbb{Z}/9\mathbb{Z}$) and equal-characteristic ($\mathbb{F}_2[T]/(T^3), \mathbb{F}_3[T]/(T^2)$) chain rings, the $\mathbb{Z}/8\mathbb{Z}$ valuation-dropping phase transition, bidirectional variable-ordering reversals and adaptive-vs-static separations over $\mathbb{Z}/8\mathbb{Z}$, $\mathbb{Z}/27\mathbb{Z}$, $\mathbb{Z}/25\mathbb{Z}$ (full brute-force sub-$q$), $\mathbb{Z}/125\mathbb{Z}$, and $\mathbb{Z}/2^8\mathbb{Z}$, and full CRT verification over $\mathbb{Z}/12\mathbb{Z}$.
4. Concrete $\mathbb{Z}/2^{64}\mathbb{Z}$ modulus-lifted SNARK benchmarks ($32.61\times$ for $d = 1$, $18.09\times$ for $d = 2$, $12.61\times$ for $d = 3$ at $133.76$b exact $W_{\mathrm{exact}}$ over $\mathbb{Z}/2^{680}\mathbb{Z}$, and $12.26\times$ / $12.59\times$ for end-to-end $40$-round batched zero-check $(1^{20}, 3^{20})$ in $\mathbb{Z}/2^{705}\mathbb{Z}$ [$133.70$b exact] / $\mathbb{Z}/2^{686}\mathbb{Z}$ [$128.18$b exact] vs. $\mathrm{GR}(2^{64}, 135)$) and the $\mathbb{Z}/2^{256}\mathbb{Z}$ higher-degree soundness cliff table (exact $W_{\mathrm{exact}}$ drops: $-79.33$b at $d = 2$, $-101.65$b at $d = 3$, and $-111.24$b at $d = 4$).

## Building the Paper

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
