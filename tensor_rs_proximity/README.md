# Full Unique-Decoding Proximity Gaps for Reed--Solomon Tensor Codes

This repository contains the paper, end-to-end Lean 4 formalization, and deterministic Python verification and benchmark suite for **Full Unique-Decoding Proximity Gaps for Reed--Solomon Tensor Codes** over arbitrary finite fields $\mathbb{F}_q$ (of any characteristic, including binary extension fields $\mathbb{F}_{2^r}$).

## Overview of Results

Let $\mathbb{F}_q$ be any finite field, let $D_r \subseteq \mathbb{F}_q$ be evaluation domains of sizes $n_r := |D_r|$, let $1 \le k_r \le n_r$, and let $d_r := n_r - k_r + 1$.

- **Theorem A (Forney--GMD Layer-Cake Tensor-Lifting Meta-Theorem):** For *any* linear base code $C_2 \subseteq \mathbb{F}_q^{I_2}$ of minimum distance at least $d_2 \ge 1$ satisfying unique-decoding correlated agreement at radius $e_2 := \lfloor(d_2 - 1)/2\rfloor$ with threshold $M_2$ (zero Singleton-defect assumption on $C_2$), and any outer Reed--Solomon code $\mathrm{RS}[D_1, k_1]$, the tensor code $\mathrm{RS}[D_1, k_1] \otimes C_2$ satisfies correlated agreement across the full unique-decoding regime $2e < d_1 d_2$ with exact threshold
  $$M_{\mathrm{GMD}}(n_1, d_2, e, M_2) := n_1 \max(M_2, e_2) + \lceil d_2 / 2 \rceil \max(n_1, e + 1)$$
  (simplifying to $n_1 M_2 + \lceil d_2 / 2 \rceil \max(n_1, e + 1)$ whenever $M_2 \ge e_2$), achieving a $2\times$ parity sharpening over naive $d_2$-bucket slicing.
- **Theorem B (Full $m$-Fold RS Tensor Codes and Zero Exponential Blowup):** Iterating Theorem A over $\mathcal{C}_m := \mathrm{RS}[D_m, k_m] \otimes \cdots \otimes \mathrm{RS}[D_1, k_1]$ of block length $N_m := \prod_{r=1}^m n_r$ and minimum distance $\Delta_m := \prod_{r=1}^m d_r$ achieves full unique-decoding correlated agreement across all $2e < \Delta_m$ (breaking the classical $d/3$ general-linear barrier by $1.5\times$) with exact recursive threshold $M_m$ satisfying
  $$M_m \le m \cdot N_m \cdot \frac{\Delta_m}{d_m} \quad (\text{any ordering}), \qquad M_m \le m \cdot N_m \cdot \max\!\left(1,\, \frac{\Delta_m}{d_{\max}}\right) \quad (d_m = d_{\max}).$$
- **Theorem C (Subspaces, Curves, and Logarithmic-Randomness Batching):** For every $m$-fold RS tensor code $\mathcal{C}_m$ and $2e < \Delta_m$:
  - Arbitrary $s$-dimensional affine subspaces ($s \ge 1$): soundness error at most $M_m(e) / q$, completely independent of $s$.
  - Degree-$\ell$ parameterized curves ($\ell \in \mathbb{N}$): soundness error at most $\ell M_m(e) / q$.
  - Diamond--Posen logarithmic-randomness tensor batching of $2^\ell$ words using $\ell$ random field elements ($\ell \ge 1$): soundness error at most $\ell M_m(e) / q$.
  - The subspace and tensor-batching extensions follow from two universal black-box line reductions valid for *any* linear code in the unique-decoding regime (with threshold $M \ge e$, resp. $e = 0$ or $M \ge e + 1$).
- **Theorem D (Exact Sharpness):**
  - **(1)** Uniqueness of correlated agreement breaks at $e = \Delta_m / 2$ for every even $\Delta_m$ via a rank-one minimum-weight tensor split.
  - **(2)** Any valid line-CA threshold for any linear code of minimum distance $\ge d$ with $1 \le e < d/2$ (and $|I|, q \ge e + 1$) must satisfy $M \ge e + 1$.
- **Self-Contained Univariate RS Curve CA (Theorem 3.3):** Completely self-contained, zero-axiom proof of $\mathrm{HasCurveCA}(\mathrm{RS}[D, k], \ell, e, \ell n)$ (and lines, $s$-subspaces, and Diamond--Posen batching) for $2e < n - k + 1$ via Hankel rank minimization over $\mathbb{F}_q(Z)$, Cramer minors, and univariate GCD degree drop.

## Repository Structure

| Path | Description |
|---|---|
| `paper.tex`, `paper.pdf` | Publication-ready manuscript with complete self-contained proofs |
| `lean/TensorRSProximity.lean` | Root Lean 4 module (11 lines) |
| `lean/TensorRSProximity/Basic.lean` | RS codes, tensor product codes, CA definitions, universal Line-to-Affine (`hasAffineCA_of_hasLineCA`) and Line-to-TensorBatch (`hasTensorBatchCA_of_hasLineCA`) reductions (1,331 lines) |
| `lean/TensorRSProximity/UnivariateCA.lean` | Self-contained, zero-axiom proof of univariate RS curve/line/subspace/batch CA via Hankel rank minimization, Cramer minors, and `Finset.gcd` degree drop (1,577 lines) |
| `lean/TensorRSProximity/ForneyGMD.lean` | Parity layer-cake weights and 5-step Forney--GMD Tensor-Lifting Meta-Theorem (Theorem A) for curves, lines, subspaces, and tensor batching (794 lines) |
| `lean/TensorRSProximity/MultiDimTensor.lean` | Inductive $m$-fold `RSChain`, exact recursive thresholds, zero-exponential-blowup closed forms, and Theorems B and C (298 lines) |
| `lean/TensorRSProximity/Sharpness.lean` | Rank-one uniqueness counterexample at $\Delta_m / 2$ and universal $M \ge e + 1$ lower bound (Theorem D) (282 lines) |
| `scripts/verify_tensor_rs.py` | Pure-Python full-field $\mathbb{F}_{257}$ 5-step verification, $m = 2\dots 10$ recurrence benchmarks, and cryptographic deployment comparison |

## Lean 4 Verification

All main theorems and foundational lemmas are formalized end-to-end in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) totaling **4,293 lines** (**4,310** Lake build jobs) with **zero `sorry`s**, **zero warnings**, and **zero custom axioms** (`[propext, Classical.choice, Quot.sound]` only across all 26 audited declarations).

To build and verify the Lean 4 library:

```bash
cd lean
lake build
```

To audit axioms directly:

```bash
cd lean
lake env lean --stdin <<'EOF'
import TensorRSProximity
#print axioms TensorRSProximity.hasAffineCA_of_hasLineCA
#print axioms TensorRSProximity.hasTensorBatchCA_of_hasLineCA
#print axioms TensorRSProximity.rsCode_hasCurveCA
#print axioms TensorRSProximity.rsCode_hasLineCA
#print axioms TensorRSProximity.rsCode_hasAffineCA
#print axioms TensorRSProximity.rsCode_hasTensorBatchCA
#print axioms TensorRSProximity.tensorRS_forneyGMD_curveCA
#print axioms TensorRSProximity.tensorRS_forneyGMD_lineCA
#print axioms TensorRSProximity.tensorRS_forneyGMD_affineCA
#print axioms TensorRSProximity.tensorRS_forneyGMD_tensorBatchCA
#print axioms TensorRSProximity.RSChain.threshold_le_closedForm
#print axioms TensorRSProximity.RSChain.threshold_le_closedForm_maxDist
#print axioms TensorRSProximity.multiDimTensorRS_curveCA
#print axioms TensorRSProximity.multiDimTensorRS_lineCA
#print axioms TensorRSProximity.multiDimTensorRS_lineCA_closedForm
#print axioms TensorRSProximity.multiDimTensorRS_affineCA
#print axioms TensorRSProximity.multiDimTensorRS_tensorBatchCA
#print axioms TensorRSProximity.uniqueness_breaks_at_half_minDist
#print axioms TensorRSProximity.multiDimTensorRS_uniqueness_breaks_at_half_dist
#print axioms TensorRSProximity.threshold_ge_e_add_one_necessary
#print axioms TensorRSProximity.multiDimTensorRS_threshold_ge_e_add_one_necessary
#print axioms TensorRSProximity.rsCode_minDist
#print axioms TensorRSProximity.tensorCode_minDist
#print axioms TensorRSProximity.RSChain.minDist
#print axioms TensorRSProximity.RSChain.exists_minWeight
#print axioms TensorRSProximity.mem_rsCode_iff_syndrome_eq_zero
EOF
```

## Computational Benchmarks

The verification script requires only the Python 3 standard library and runs in under 3 seconds:

```bash
python3 scripts/verify_tensor_rs.py
```

It reproduces:
1. Full-field ($\mathbb{F}_{257}$) execution of all 5 steps of the Forney--GMD layer-cake proof across 12 boundary-parity and hybrid inner-misdecoding test cases, plus both sharpness witnesses.
2. Exact threshold recurrence and zero-exponential-blowup benchmarks across $m = 2 \dots 10$ (1,231 balanced, unbalanced, and edge-case tensors, parity gain up to $1.996\times$, axis-ordering gain up to $9.39\times$).
3. Cryptographic deployment comparisons (2D PeerDAS, 2D Ligero/Brakedown, 3D/4D/10D RS tensors) showing a $1.500\times$ proximity radius gain and $33.65\%$--$36.94\%$ verifier query reduction at 128-bit security.

## Building the Paper

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
