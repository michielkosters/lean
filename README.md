# lean

Formalized mathematics in Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`), built with **Gemini Neon**.  
All modules compile with **0 errors, 0 warnings, 0 `sorry`s**, and depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Consequences of Tensor Geometry (`TensorConsequences`)

**14 verified Lean 4 modules** deriving major complexity, data-structure, tensor-rank, transcendence, and Diophantine consequences from OpenAI's **Euclidean Tensor Geometry** ([Family 379](https://github.com/openai/math/blob/main/lean/docs/379.md)) and **Arithmetic Tensor Geometry** ([Family 382](https://github.com/openai/math/blob/main/lean/docs/382.md), [Family 383](https://github.com/openai/math/blob/main/lean/docs/383.md)).  
→ Full mathematical statements, proof summaries, and references: **[`TensorConsequences/README.md`](TensorConsequences/README.md)**

| # | Result | Background / Reference | Base (`openai/math`) | Lean 4 File |
|---:|---|---|---|---|
| 1 | [Valiant's 1977 Constant-Depth Linear Circuit Lower Bounds (depth d ≥ 2, incl. Zariski border)](TensorConsequences/README.md#1-valiants-1977-constant-depth-linear-circuit-program-realized) | [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`DepthDLinearCircuits.lean`](TensorConsequences/DepthDLinearCircuits.lean) |
| 2 | [Full 1978 Lang–Waldschmidt Conjecture (Sharp Schmidt-Exponent Baker's Theorem)](TensorConsequences/README.md#2-full-1978-langwaldschmidt-conjecture-sharp-baker-theorem) | [Baker's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Baker%27s_theorem) | [`Schanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean), [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean) | [`LangWaldschmidt.lean`](TensorConsequences/LangWaldschmidt.lean) |
| 3 | [Exact Ω(J n √(log n)) Lower Bound for Polynomial Multiplication & Cyclic Convolution](TensorConsequences/README.md#3-exact-ωj-n-log-n-lower-bound-for-polynomial-multiplication--cyclic-convolution) | [Multiplication algorithm (Wikipedia)](https://en.wikipedia.org/wiki/Multiplication_algorithm#Fourier_transform_methods) | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`PolyMultLowerBound.lean`](TensorConsequences/PolyMultLowerBound.lean) |
| 4 | [Shattering Systematic Data Structure ω(log² n) Barrier to 2^(Ω(√(log n))) (Linear, Border, C¹ Non-Linear)](TensorConsequences/README.md#4-shattering-the-systematic-data-structure-ωlog²-n-barrier) | [Cell-probe model (Wikipedia)](https://en.wikipedia.org/wiki/Cell-probe_model) | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`SystematicDataStructures.lean`](TensorConsequences/SystematicDataStructures.lean) |
| 5 | [Super-Polylogarithmic Matrix Rigidity & Zariski Border Rigidity (WH, DFT, Chirp-Toeplitz, Hartley)](TensorConsequences/README.md#5-super-polylogarithmic-matrix-rigidity--zariski-border-rigidity) | [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`MatrixRigidity.lean`](TensorConsequences/MatrixRigidity.lean) |
| 6 | [Effective Semistable & Minimal-Conductor Szpiro over ℚ + Vojta–Szpiro over Every Number Field](TensorConsequences/README.md#6-effective-szpiro-over-ℚ--vojtaszpiro-over-every-number-field) | [Szpiro's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Szpiro%27s_conjecture) | [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean), [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean) | [`EffectiveSzpiro.lean`](TensorConsequences/EffectiveSzpiro.lean) |
| 7 | [Exact Asymptotic Rank of Odd Complete Graph Tensors K_(2k+1) & Balanced 3-Join Graphs](TensorConsequences/README.md#7-exact-asymptotic-rank-of-odd-complete-graph-tensors--balanced-3-join-graphs) | [Zhou (arXiv:2610.34273)](https://arxiv.org/abs/2610.34273) | [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean) | [`OddCompleteGraphRank.lean`](TensorConsequences/OddCompleteGraphRank.lean) |
| 8 | [Waldschmidt's Three & Strong Five Exponentials Conjectures + {e, π, log p₁, …} Independence](TensorConsequences/README.md#8-waldschmidts-three--strong-five-exponentials-conjectures) | [Four exponentials (Wikipedia)](https://en.wikipedia.org/wiki/Four_exponentials_conjecture) | [`Schanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean), [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean) | [`FiveExponentials.lean`](TensorConsequences/FiveExponentials.lean) |
| 9 | [Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF over every field)](TensorConsequences/README.md#9-determinant-has-no-polynomial-size-arithmetic-formulas-det--vf) | [VP / Valiant's hypothesis (Wikipedia)](https://en.wikipedia.org/wiki/VP_(complexity)) | [`ArithmeticHierarchy.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ArithmeticHierarchy.lean) | [`DetNotInVF.lean`](TensorConsequences/DetNotInVF.lean) |
| 10 | [Mahler S-Number Classification of π (Type 1) & Wirsing Degree-d Bound](TensorConsequences/README.md#10-mahler-s-number-classification-of-π-type-1--wirsing-bound) | [Mahler's classification (Wikipedia)](https://en.wikipedia.org/wiki/Transcendental_number#Mahler's_classification) | [`PiPolynomialApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PiPolynomialApproximation.lean) | [`MahlerClassificationPi.lean`](TensorConsequences/MahlerClassificationPi.lean) |
| 11 | [Multiplicative Littlewood & S-Unit Ridout–Littlewood for (π, log p₁, …, log pₖ)](TensorConsequences/README.md#11-multiplicative-littlewood--s-unit-ridoutlittlewood-for-π-log-p₁--log-pₖ) | [Littlewood conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Littlewood_conjecture) | [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean) | [`MultiplicativeLittlewood.lean`](TensorConsequences/MultiplicativeLittlewood.lean) |
| 12 | [Unified p-adic Lindemann–Weierstrass–Baker Theorem](TensorConsequences/README.md#12-unified-p-adic-lindemannweierstrassbaker-theorem) | [Lindemann–Weierstrass (Wikipedia)](https://en.wikipedia.org/wiki/Lindemann%E2%80%93Weierstrass_theorem) | [`PadicSchanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean), [`PadicLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicLogarithms.lean) | [`PadicLindemannBaker.lean`](TensorConsequences/PadicLindemannBaker.lean) |
| 13 | [Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound](TensorConsequences/README.md#13-asymptotic-fermats-last-theorem-over-every-number-field--vojtas-uniform-s-unit-bound) | [Vojta's conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Vojta%27s_conjecture) | [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean) | [`NumberFieldFLTAndVojta.lean`](TensorConsequences/NumberFieldFLTAndVojta.lean) |
| 14 | [Exact k-Mode Tucker Tensor-Matrix Contraction Exponent k + 1/(4(k−1))](TensorConsequences/README.md#14-exact-k-mode-tucker-tensor-matrix-contraction-exponent) | [Matrix multiplication exponent (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_multiplication_algorithm) | [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean) | [`TuckerExponent.lean`](TensorConsequences/TuckerExponent.lean) |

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
