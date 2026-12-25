# The Arithmetic Half-Gates Barrier: Uniqueness of $\mathbb{F}_2$ in Sliced Linear Garbling and Unconditional Shannon Lower Bounds Over All $\mathbb{F}_q$

This repository contains the paper, end-to-end Lean 4 formalization, and deterministic Python verification and experiment suite for **The Arithmetic Half-Gates Barrier: Uniqueness of $\mathbb{F}_2$ in Sliced Linear Garbling and Unconditional Shannon Lower Bounds Over All $\mathbb{F}_q$**.

## Overview of Results

Let $\mathbb{F}_q$ be any finite field of cardinality $q \ge 2$ (of arbitrary characteristic, including binary extension fields $\mathbb{F}_{2^k}$).

- **Theorem A (Arithmetic Half-Gates Barrier and Uniqueness of $\mathbb{F}_2$):** For every finite field $\mathbb{F}_q$ with $q \ge 3$, every slice count $r \ge 1$, every projective subspace configuration $(V_u)_{u \in \mathbb{P}^1(\mathbb{F}_q)}$ with total slice count $K := \sum_u \dim_{\mathbb{F}_q}(V_u) < 2r$ (communication strictly below $2(q-1)\lambda$ bits), and every two-input gate polynomial $F(X,Y) \in \mathbb{F}_q[X,Y]$ of total degree $\le q - 1$ whose partial derivatives are linearly independent modulo constants (in particular, multiplication $F(X,Y) = XY$):
  1. Using $|\mathbb{F}_q^\times| \ge 2$, an explicit four-direction syzygy embedding $\iota \colon U_{\mathrm{bad}}(V) \hookrightarrow \ker\Psi$ yields $\dim_{\mathbb{F}_q}(W_{\mathrm{clean}}(V)) \ge 2r - K \ge 1$.
  2. For every $(w_A, w_B) \in W_{\mathrm{clean}}(V)$, every secret mask pair $(p_A, p_B) \in \mathbb{F}_q^2$, and every valid $\mathbb{F}_q$-linear sliced decomposition (allowing arbitrary constant shifts $c_A, c_B, c_\Delta \in \mathbb{F}_q^r$) along output slice $e_j$, the constant discrepancy vanishes identically and
     $$w_A^{\mathsf{T}} a(\hat{x},\hat{y}) + w_B^{\mathsf{T}} b(\hat{x},\hat{y}) = w_{A,j}\,\partial_X F(\hat{x}-p_A,\hat{y}-p_B) + w_{B,j}\,\partial_Y F(\hat{x}-p_A,\hat{y}-p_B),$$
     deterministically leaking a nontrivial function of $(x, y) = (\hat{x}-p_A, \hat{y}-p_B)$ (for multiplication, leaking $w_{A,j} p_B + w_{B,j} p_A$) on a single evaluation.
  3. Over $\mathbb{F}_2$, $|\mathbb{F}_2^\times| = 1 < 2$ breaks Lemma 1: Rosulek--Roy's Three-Halves ($r = 2, K = 3$) has $\dim W = 1$, $\dim U_{\mathrm{bad}} = 1$, $\dim W_{\mathrm{clean}} = 0$, and uses the resulting homogeneous constant shift $(1,1,1,1)$ to cancel $(p_A, p_B)$ identically.
- **Exhaustive $\mathbb{F}_2$-Linear (Subfield-Linear) Slicing Attack Over $\mathbb{F}_4$:** Across all $330$ $\mathbb{F}_2$-subspace configurations for $r = 1$ $\mathbb{F}_4$-label ($2$ $\mathbb{F}_2$-slices) at $K_2 = 3 < 4$ (rate $4.5\lambda < 6\lambda$) with arbitrary control matrices $L_A, L_B \in \mathbb{F}_2^{2\times 2}$, $156$ are algebraically solvable and $0$ satisfy pointwise or global privacy.
- **Theorem B (Unconditional $(q-1)\lambda$ Shannon Lower Bound Over All $\mathbb{F}_q$):** In the unrestricted non-adaptive random-oracle model (no linearity assumption, allowing both projective-linear and arbitrary joint non-linear RO queries), for every finite field $\mathbb{F}_q$ ($q \ge 2$), every arity $n \ge 1$, and every non-affine gate $f \colon \mathbb{F}_q^n \to \mathbb{F}_q$, any correct Free-ADD garbling scheme with per-input $\Delta$-secrecy at least $\lambda - \varepsilon$ requires garbled-table entropy $H(G) \ge (q - 1)(\lambda - 3\varepsilon)$ for $q \ge 3$ and $H(G) \ge (q - 1)(\lambda - 4\varepsilon)$ for $q = 2$ (hence $H(G) \ge (q - 1)\lambda$ for $\varepsilon = 0$). Over the composite ring $\mathbb{Z}/4\mathbb{Z}$, the query $u = 2$ has multiplicity $2 > 4^0$, demonstrating field necessity.
- **Theorem C (Exact Tightness Constructions & Positive $\mathbb{F}_2$ Contrast):** Both BMR16 unary projection gates (full one-time-pad privacy) and privacy-free arithmetic Half-Gates for multiplication $xy$ achieve exact size $(q - 1)\lambda$ over every $\mathbb{F}_q$, matching Theorem B tightly, alongside the formalized $\mathbb{F}_2$ Three-Halves mask-cancellation contrast.

## Repository Structure

| Path | Description |
|---|---|
| `paper.tex`, `paper.pdf` | Publication-ready `amsart` manuscript with complete self-contained proofs |
| `lean/ArithmeticHalfGatesBarrier.lean` | Root Lean 4 module (9 lines) |
| `lean/ArithmeticHalfGatesBarrier/SlicedBarrier.lean` | Subspaces $W, U_{\mathrm{bad}}, W_{\mathrm{clean}}$, four-direction syzygy embedding, degree-$q$ vanishing, formal differentiation, and Theorem A (1,687 lines) |
| `lean/ArithmeticHalfGatesBarrier/F2ThreeHalves.lean` | Formalized $\mathbb{F}_2$ Rosulek--Roy Three-Halves positive contrast: $\dim W_{\mathrm{clean}} = 0$, homogeneous shift $1$, and zero-leakage shifted-AND slices $j \in \{0,1\}$ (393 lines) |
| `lean/ArithmeticHalfGatesBarrier/ShannonLowerBound.lean` | Self-contained finite Shannon entropy, Shearer's inequality, non-affine line/plane witnesses, symbolic RO multiplicity, and Theorem B (1,827 lines) |
| `lean/ArithmeticHalfGatesBarrier/Tightness.lean` | BMR16 unary projection gate (OTP privacy) and privacy-free arithmetic Half-Gates ($\Delta$-secrecy) achieving $(q-1)\lambda$ over every $\mathbb{F}_q$ (332 lines) |
| `scripts/verify_half_gates_barrier.py` | Deterministic pure-Python verification & experiment suite (runs in $< 0.5\text{s}$, 0 failures) |

## Lean 4 Verification

All main theorems and supporting lemmas are formalized end-to-end in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) totaling **4,248 lines** (**5,318** Lake build jobs) with **zero `sorry`s**, **zero warnings**, and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only across all **32** audited public theorems).

To build and verify the Lean 4 library:

```bash
cd lean
lake build
```

To audit axioms across **100% of the 32 public theorems** directly:

```bash
cd lean
lake env lean --stdin <<'EOF'
import ArithmeticHalfGatesBarrier

#print axioms ArithmeticHalfGatesBarrier.dim_W_clean_ge
#print axioms ArithmeticHalfGatesBarrier.exists_nonzero_W_clean
#print axioms ArithmeticHalfGatesBarrier.sliced_differential_identity_clean
#print axioms ArithmeticHalfGatesBarrier.arithmetic_half_gates_barrier
#print axioms ArithmeticHalfGatesBarrier.multiplication_half_gates_barrier

#print axioms ArithmeticHalfGatesBarrier.threeHalves_totalSlices
#print axioms ArithmeticHalfGatesBarrier.threeHalves_finrank_W
#print axioms ArithmeticHalfGatesBarrier.threeHalves_finrank_UBad
#print axioms ArithmeticHalfGatesBarrier.threeHalves_WClean_eq_bot
#print axioms ArithmeticHalfGatesBarrier.threeHalves_finrank_WClean
#print axioms ArithmeticHalfGatesBarrier.threeHalves_hom_const_shift
#print axioms ArithmeticHalfGatesBarrier.threeHalves_shifted_and_mask_cancel_j0
#print axioms ArithmeticHalfGatesBarrier.threeHalves_shifted_and_mask_cancel_j1

#print axioms ArithmeticHalfGatesBarrier.FinDist.shearer_inequality
#print axioms ArithmeticHalfGatesBarrier.exists_nonaffine_line_ge_three
#print axioms ArithmeticHalfGatesBarrier.exists_nonaffine_plane_eq_two
#print axioms ArithmeticHalfGatesBarrier.query_multiplicity_le
#print axioms ArithmeticHalfGatesBarrier.cond_entropy_C0_ge_lambda_approx
#print axioms ArithmeticHalfGatesBarrier.cond_entropy_C0_ge_lambda
#print axioms ArithmeticHalfGatesBarrier.shearer_garbling_reduction
#print axioms ArithmeticHalfGatesBarrier.shannon_lower_bound_fq_approx
#print axioms ArithmeticHalfGatesBarrier.shannon_lower_bound_fq
#print axioms ArithmeticHalfGatesBarrier.shannon_lower_bound_symbolic_ro
#print axioms ArithmeticHalfGatesBarrier.zmod4Parity_not_affine
#print axioms ArithmeticHalfGatesBarrier.zmod4_linear_query_multiplicity_exceeds
#print axioms ArithmeticHalfGatesBarrier.zmod4_parity_gate_correct_and_private

#print axioms ArithmeticHalfGatesBarrier.bmr16_unary_correct
#print axioms ArithmeticHalfGatesBarrier.bmr16_unary_size
#print axioms ArithmeticHalfGatesBarrier.bmr16_unary_table_otp_privacy
#print axioms ArithmeticHalfGatesBarrier.privacy_free_arith_half_gates_correct
#print axioms ArithmeticHalfGatesBarrier.privacy_free_arith_half_gates_size
#print axioms ArithmeticHalfGatesBarrier.privacy_free_arith_half_gates_delta_secrecy
EOF
```

## Computational Verification

The verification script requires only the Python 3 standard library and runs in under 0.5 seconds:

```bash
python3 scripts/verify_half_gates_barrier.py
```

It reproduces:
1. Rosulek--Roy Three-Halves over $\mathbb{F}_2$ ($\dim W = 1, \dim U_{\mathrm{bad}} = 1, \dim W_{\mathrm{clean}} = 0$, zero-leakage cancellation) vs.\ random and adversarial $U_{\mathrm{bad}} \neq \{0\}$ configurations across $\mathbb{F}_3, \mathbb{F}_4, \mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_8$.
2. Exhaustive $\mathbb{F}_2$-linear (subfield-linear) slicing attack over $\mathbb{F}_4$ at $r = 1, K_2 = 3$ ($330$ tested, $156$ solvable, $0$ pointwise-private, $0$ globally-private).
3. Exact rational (`fractions.Fraction`) RREF verification of $C_0$ uniformity for non-affine vs.\ affine gates, exact Shearer multiplicity checks vs.\ the $\mathbb{Z}/4\mathbb{Z}$ failure, and both $(q-1)\lambda$ tightness constructions for $q \in \{2, 3, 4, 5, 7, 8\}$.

## Building the Paper

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
