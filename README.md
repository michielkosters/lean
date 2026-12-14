# lean

Formalized mathematics in Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`), built with **Gemini Neon**.  
All modules compile with **0 errors, 0 warnings, 0 `sorry`s**, and depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Consequences of Tensor Geometry (`TensorConsequences`)

New Lean 4 formalizations deriving major complexity, tensor-rank, and Diophantine consequences from OpenAI's **Euclidean Tensor Geometry** (Family 379) and **Arithmetic Tensor Geometry** (Families 382–383).  
→ Full details, mathematical statements, and credits: **[`TensorConsequences/README.md`](TensorConsequences/README.md)**

| # | Result | Base (`openai/math`) | Lean 4 File |
|---:|---|---|---|
| 1 | [Valiant's 1977 Constant-Depth Linear Circuit Lower Bounds (depth d ≥ 2, incl. Zariski border)](TensorConsequences/README.md#1-valiants-1977-constant-depth-linear-circuit-program-realized) | `ExactFourier.lean` (Family 379) | [`DepthDLinearCircuits.lean`](TensorConsequences/DepthDLinearCircuits.lean) |
| 2 | [Super-Polylogarithmic Matrix Rigidity & Zariski Border Rigidity (WH, DFT, Chirp-Toeplitz, Hartley)](TensorConsequences/README.md#2-super-polylogarithmic-matrix-rigidity--zariski-border-rigidity) | `ExactFourier.lean` (Family 379) | [`MatrixRigidity.lean`](TensorConsequences/MatrixRigidity.lean) |
| 3 | [Exact Asymptotic Rank of Odd Complete Graph Tensors K_(2k+1) & Balanced 3-Join Graphs](TensorConsequences/README.md#3-exact-asymptotic-rank-of-odd-complete-graph-tensors--balanced-3-join-graphs) | `MatrixExponent.lean` (Family 379) | [`OddCompleteGraphRank.lean`](TensorConsequences/OddCompleteGraphRank.lean) |
| 4 | [Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF over every field)](TensorConsequences/README.md#4-determinant-has-no-polynomial-size-arithmetic-formulas-det--vf) | `ArithmeticHierarchy.lean` (Family 379) | [`DetNotInVF.lean`](TensorConsequences/DetNotInVF.lean) |
| 5 | [Mahler S-Number Classification of π (Type 1) & Wirsing Degree-d Bound](TensorConsequences/README.md#5-mahler-s-number-classification-of-π-type-1--wirsing-bound) | `PiPolynomialApproximation.lean` (Family 382) | [`MahlerClassificationPi.lean`](TensorConsequences/MahlerClassificationPi.lean) |
| 6 | [Multiplicative Littlewood & S-Unit Ridout–Littlewood for (π, log p₁, …, log pₖ)](TensorConsequences/README.md#6-multiplicative-littlewood--s-unit-ridoutlittlewood-for-π-log-p₁--log-pₖ) | `CurvePeriodSubspace.lean` (Family 382) | [`MultiplicativeLittlewood.lean`](TensorConsequences/MultiplicativeLittlewood.lean) |
| 7 | [Unified p-adic Lindemann–Weierstrass–Baker Theorem](TensorConsequences/README.md#7-unified-p-adic-lindemannweierstrassbaker-theorem) | `PadicSchanuel.lean`, `PadicLogarithms.lean` (Family 382) | [`PadicLindemannBaker.lean`](TensorConsequences/PadicLindemannBaker.lean) |
| 8 | [Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound](TensorConsequences/README.md#8-asymptotic-fermats-last-theorem-over-every-number-field--vojtas-uniform-s-unit-bound) | `SharpHigherABC.lean` (Family 383) | [`NumberFieldFLTAndVojta.lean`](TensorConsequences/NumberFieldFLTAndVojta.lean) |
| 9 | [Exact k-Mode Tucker Tensor-Matrix Contraction Exponent k + 1/(4(k−1))](TensorConsequences/README.md#9-exact-k-mode-tucker-tensor-matrix-contraction-exponent) | `MatrixExponent.lean` (Family 379) | [`TuckerExponent.lean`](TensorConsequences/TuckerExponent.lean) |

---

## ProofAtlas Top 500

| # | Problem | ProofAtlas | Sub-README | Status |
|---:|---|---|---|---|
| 1 | [Effective Roth Theorem](EffectiveRoth/README.md) | [Top 500 `#178`](https://www.proofatlas.ai/open-problems/?problem=problem.effective-roth-theorem) | [`EffectiveRoth/README.md`](EffectiveRoth/README.md) | 0 `sorry`s, executable Horner `List ℚ` bound |
| 2 | [Rohrlich's Conjecture on Gamma Values](Rohrlich/README.md) | [Top 500 `#414`](https://www.proofatlas.ai/open-problems/?problem=problem.top500-omission-w050054-rohrlich-conjecture-on-multiplicative-relations-among-gamma-values-at-rational-points) | [`Rohrlich/README.md`](Rohrlich/README.md) | 0 `sorry`s, saturated + $N=12$ counterexample + trdeg |

---

## Google DeepMind `formal-conjectures` (`FormalConjecturesProofs`)

**39 open** `@[category research open]` theorems (**43 total** matching upstream statements) across 12 files of [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`main`), including Schanuel transcendence & irrationality (20 theorems), $\Gamma(1/n)$ transcendence, Fermat–Catalan, Pillai, Weak Hall, Erdős #936/#935/#977/#393, OEIS A114362, Odd Zeta values, and Alaoglu–Erdős.  
→ Full table with direct upstream & proof links: **[`FormalConjecturesProofs/README.md`](FormalConjecturesProofs/README.md)**

---

## Building

```bash
lake exe cache get
lake build EffectiveRoth Rohrlich FormalConjecturesProofs TensorConsequences
```
