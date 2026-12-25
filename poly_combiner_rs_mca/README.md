# Degree-$t$ Polynomial Combiners for Reed--Solomon Mutual Correlated Agreement

This repository contains the paper, end-to-end Lean 4 formalization, and deterministic Python verification and benchmark suite for **Degree-$t$ Polynomial Combiners for Reed--Solomon Mutual Correlated Agreement (MCA)** over arbitrary finite fields $\mathbb{F}_q$ (including binary extension fields $\mathbb{F}_{2^r}$).

## Overview of Results

Let $\mathbb{F}_q$ be any finite field, $D \subseteq \mathbb{F}_q$ an evaluation domain of size $n$, $k, t \ge 1$ integers, and $d := k + t - 1 < n$. Drawing a degree-$t$ combiner $P \leftarrow \mathbb{F}_q[X]_{\le t}$ uniformly at random:

- **Theorem A ($1/3$-Distance Regime, $3A > 2n + d + t$):** Whenever $(f, g)$ has no MCA of size $A - t$ with $\mathrm{RS}[D, k+t] \times \mathrm{RS}[D, k]$,
  $$\Pr_P\bigl[\mathrm{agree}_D(f + Pg, \mathrm{RS}[D, k+t]) \ge A\bigr] \le \max\!\left(\frac{1}{q},\, \frac{\binom{n}{t+1}}{q^{t+1}}\right) \le \max\!\left(\frac{1}{q},\, \frac{1}{(t+1)!}\left(\frac{n}{q}\right)^{t+1}\right).$$
- **Theorem B (Full Unique-Decoding Regime, $A \ge \frac{n+d}{2} + \eta n$):** Setting $M := \lceil 1/\eta \rceil$ and assuming $A \le n$, $A > d + 5t$, and $n > t(M+1)/\eta$, whenever $(f, g)$ has no MCA of size $A - t$ with $\mathrm{RS}[D, k+t] \times \mathrm{RS}[D, k]$,
  $$\Pr_P\bigl[\mathrm{agree}_D(f + Pg, \mathrm{RS}[D, k+t]) \ge A\bigr] \le \frac{1}{q} + \frac{(M+1)^{t+1}}{(t+1)!}\left(\frac{n}{q}\right)^{t+1}.$$
  This achieves the exact leading constant $1$ on $1/q$ and lowers the $O(1/q)$ small-field threshold from $q = \Omega(n^2)$ (affine combiners, `arXiv:2611.15128`) down to $q \ge C(t, \eta)\, n^{1 + 1/t}$.
- **Theorem C (Matching Lower Bounds):**
  - **(i)** Universal $1/q$ floor with exact leading constant $1$ for all $t \ge 1$ via $g(x) = (x - \gamma)^{-1}$.
  - **(ii)** Exact sharpness of the $t$-coordinate agreement loss: allowing only $s - 1$ coordinates of loss for any $1 \le s \le t$ forces error $\ge \frac{\binom{N}{s}}{q^s}\bigl(1 - \frac{s(N-s)}{(s+1)q}\bigr) = \Omega_{s,\rho}((n/q)^s)$.
  - **(iii)** Tightness of the $(n/q)^{t+1}$ tail even with $t$-coordinate loss: error $\ge \binom{N}{t+1}/q^{t+1} = \Theta_{t,\rho}((n/q)^{t+1})$.
- **Theorem D (Multi-Word and Homogeneous Equal-Degree Combiners):** Whenever $A - mt$ remains in the unique-decoding regime (specifically $A \le n$, $A - mt \ge \frac{n+d}{2} + \eta n$, $A > d + (m+5)t$, and $n > t(M+1)/\eta$, with $M := \lceil 1/\eta \rceil$), independent degree-$t$ combiners $f_0 + \sum_{i=1}^m P_i g_i$ (and homogeneous $\sum_{i=1}^m P_i g_i$ testing $\mathrm{RS}[D, k]^m$) incur agreement loss $mt$ and failure probability at most $m\bigl(\frac{1}{q} + \frac{(M+1)^{t+1}}{(t+1)!}(n/q)^{t+1}\bigr)$.
- **Theorem E (Out-of-Domain / WHIR-Style Evaluation-Constrained Combiners):** For any finite family of evaluation points $(z_j)_{j=1}^s \subseteq \mathbb{F}_q$ (in particular $z_j \notin D$) and claimed evaluations $(v_j, w_j)_{j=1}^s$, enforcing $h(z_j) = v_j + P(z_j) w_j$ achieves the **exact same** bounds as Theorems A and B---$\max\bigl(\frac{1}{q}, \frac{\binom{n}{t+1}}{q^{t+1}}\bigr)$ in the $1/3$-distance regime and $\frac{1}{q} + \frac{(M+1)^{t+1}}{(t+1)!}(n/q)^{t+1}$ across the full unique-decoding regime---with **zero** extra agreement loss, **zero** dependence on $s$, and the exact leading constant $1$ on $1/q$.

## Repository Structure

| Path | Description |
|---|---|
| `paper.tex`, `paper.pdf` | Publication-ready manuscript with complete self-contained proofs |
| `lean/PolyCombinerRSMCA.lean` | Root Lean 4 module (11 lines) |
| `lean/PolyCombinerRSMCA/Basic.lean` | Reed--Solomon & OOD-MCA definitions, $(t+1)$-wise Lagrange counting, exact $(t+1)$-wise independence (419 lines) |
| `lean/PolyCombinerRSMCA/RationalRigidity.lean` | Three-Combiner Rational Rigidity Dichotomy, plain & OOD rigidity bounds, and Theorem A (483 lines) |
| `lean/PolyCombinerRSMCA/TrivariateInterpolation.lean` | Linear-in-$Z$ interpolation, univariate GCD content removal, persistent set split (672 lines) |
| `lean/PolyCombinerRSMCA/MainUpperBound.lean` | Theorem B, Theorem D (multi-word & equal-degree), and Theorem E (OOD $1/3$-distance, full unique-decoding, and $\eta$-gap forms) (987 lines) |
| `lean/PolyCombinerRSMCA/LowerBounds.lean` | Theorem C(i)--(iii) (cardinality and probability forms) and integer Bonferroni inequality (506 lines) |
| `scripts/verify_poly_combiners.py` | Pure-Python exhaustive small-field verification (including Part 1E OOD check) and production zkVM soundness benchmarks |

## Lean 4 Verification

All five main theorems (Theorems A--E) are formalized end-to-end in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) totaling **3,078 lines** with **zero `sorry`s**, **zero warnings**, and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only).

To build and verify the Lean 4 library:

```bash
cd lean
lake build
```

To audit axioms directly:

```bash
cd lean
lake env lean --stdin <<'EOF'
import PolyCombinerRSMCA
#print axioms PolyCombinerRSMCA.theorem_A_third_distance_prob
#print axioms PolyCombinerRSMCA.theorem_B_unique_decoding_prob
#print axioms PolyCombinerRSMCA.theorem_B_eta_form
#print axioms PolyCombinerRSMCA.theorem_D_multi_word_prob
#print axioms PolyCombinerRSMCA.theorem_D_homogeneous_equal_degree_prob
#print axioms PolyCombinerRSMCA.theorem_D_eta_form
#print axioms PolyCombinerRSMCA.theorem_D_homogeneous_eta_form
#print axioms PolyCombinerRSMCA.theorem_E_ood_third_distance_prob
#print axioms PolyCombinerRSMCA.theorem_E_ood_unique_decoding_card
#print axioms PolyCombinerRSMCA.theorem_E_ood_unique_decoding_prob
#print axioms PolyCombinerRSMCA.theorem_E_ood_eta_form
#print axioms PolyCombinerRSMCA.lower_bound_universal_pole_prob
#print axioms PolyCombinerRSMCA.lower_bound_loss_necessity
#print axioms PolyCombinerRSMCA.lower_bound_degree_t_plus_1_tight
#print axioms PolyCombinerRSMCA.lower_bound_degree_t_plus_1_tight_prob
EOF
```

## Computational Benchmarks

The verification script requires only the Python 3 standard library and runs in ~4 seconds:

```bash
python3 scripts/verify_poly_combiners.py
```

It reproduces:
1. Exhaustive enumeration over all $q^{t+1}$ combiners in small fields ($q \ll n^2$) verifying Theorems C(i)--(iii), adversarial hill-climbing confirming the $1/q$ floor, and Part 1E confirming Theorem E's exact OOD collapse ($q^{t+1} \to q^t$ when $w_0 \neq r(z_0)$ and $q^{t+1} \to 0$ when $w_0 = r(z_0), v_0 \neq p(z_0)$).
2. Production zkVM / STARK soundness tables at $\rho = 1/4$ for BabyBear, KoalaBear, Goldilocks, and Binius $\mathbb{F}_{2^{32}}/\mathbb{F}_{2^{64}}$ at $\eta = 0.05$ ($M = 20$, unique-decoding radius $0.325$) and $\eta = 0.10$ ($M = 10$, unique-decoding radius $0.275$).

## Building the Paper

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
