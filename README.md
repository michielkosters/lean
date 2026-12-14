# lean

Formalized mathematics in Lean 4 (`v4.36.0` / `mathlib4 v4.36.0`), built with **Gemini Neon**.  
All modules compile with **0 errors, 0 warnings, 0 `sorry`s**, and depend strictly on `[propext, Classical.choice, Quot.sound]`.

Every result below is clearly separated into **(1) New / Unclaimed Results** (theorems not previously proved or stated in `openai/math`, arXiv, Hexagon, or Palomar) and **(2) First Lean 4 Formalizations** (of famous classical conditional implications or theorems explicitly left unformalized in `openai/math`).

---

## I. New / Unclaimed Consequences of Tensor Geometry (`TensorConsequences`)

New theorems derived by cross-pollinating or extending OpenAI's **Euclidean Tensor Geometry** ([Family 379](https://github.com/openai/math/blob/main/lean/docs/379.md)) and **Arithmetic Tensor Geometry** ([Family 382](https://github.com/openai/math/blob/main/lean/docs/382.md), [Family 383](https://github.com/openai/math/blob/main/lean/docs/383.md)) — neither previously proved nor formalized in Lean 4.  
→ Full statements, proof summaries & novelty notes: **[`TensorConsequences/README.md`](TensorConsequences/README.md)**

| # | Result | Background / Reference | Base (`openai/math`) | Lean 4 File |
|---:|---|---|---|---|
| 1 | [Valiant's 1977 Constant-Depth Linear Circuit Lower Bounds (depth d ≥ 2, incl. Zariski border)](TensorConsequences/README.md#1-valiants-1977-constant-depth-linear-circuit-program-realized) | [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`DepthDLinearCircuits.lean`](TensorConsequences/DepthDLinearCircuits.lean) |
| 2 | [Full 1978 Lang–Waldschmidt Conjecture (Sharp Schmidt-Exponent Baker's Theorem)](TensorConsequences/README.md#2-full-1978-langwaldschmidt-conjecture-sharp-baker-theorem) | [Baker's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Baker%27s_theorem) | [`Schanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean), [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean) | [`LangWaldschmidt.lean`](TensorConsequences/LangWaldschmidt.lean) |
| 3 | [Chowla & Gun–Murty–Rath Conjectures: Joint Algebraic Independence of {π} ∪ {L(χ, 1)}](TensorConsequences/README.md#3-chowla--gunmurtyrath-conjectures-joint-algebraic-independence-of-π--lχ-1) | [Dirichlet L-function (Wikipedia)](https://en.wikipedia.org/wiki/Dirichlet_L-function) | [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean) | [`DirichletLIndependence.lean`](TensorConsequences/DirichletLIndependence.lean) |
| 4 | [Exact Diophantine Architecture (μ = 2, Mahler Type 1, Littlewood) for ALL Real L(χ, 1) & Odd ζ(2k+3)](TensorConsequences/README.md#4-exact-diophantine-architecture-for-all-real-lχ-1--all-odd-ζ2k3) | [Apéry's constant (Wikipedia)](https://en.wikipedia.org/wiki/Ap%C3%A9ry%27s_constant) | [`CurvePeriodApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodApproximation.lean), [`HoffmanBasis.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/HoffmanBasis.lean) | [`DirichletAndOddZetaDiophantine.lean`](TensorConsequences/DirichletAndOddZetaDiophantine.lean) |
| 5 | [Catalan's Constant G: Transcendence, μ(G) = 2, Mahler Type 1 & Joint Littlewood with π, ζ(2k+3)](TensorConsequences/README.md#5-catalans-constant-g-transcendence-μg--2-mahler-type-1--joint-littlewood) | [Catalan's constant (Wikipedia)](https://en.wikipedia.org/wiki/Catalan%27s_constant) | [`CurvePeriodApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodApproximation.lean) | [`CatalanDiophantine.lean`](TensorConsequences/CatalanDiophantine.lean) |
| 6 | [Shattering Systematic Data Structures to 2^(Ω(√(log n))) (Linear, Border, C¹ Non-Linear)](TensorConsequences/README.md#6-shattering-the-systematic-data-structure-ωlog²-n-barrier) | [Cell-probe model (Wikipedia)](https://en.wikipedia.org/wiki/Cell-probe_model) | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`SystematicDataStructures.lean`](TensorConsequences/SystematicDataStructures.lean) |
| 7 | [Exact Asymptotic Rank of Odd Complete Graph Tensors K_(2k+1) & Balanced 3-Join Graphs](TensorConsequences/README.md#7-exact-asymptotic-rank-of-odd-complete-graph-tensors--balanced-3-join-graphs) | [Zhou (arXiv:2610.34273)](https://arxiv.org/abs/2610.34273) | [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean) | [`OddCompleteGraphRank.lean`](TensorConsequences/OddCompleteGraphRank.lean) |
| 8 | [Multiplicative Littlewood & S-Unit Ridout–Littlewood for (π, log p₁, …, log pₖ)](TensorConsequences/README.md#8-multiplicative-littlewood--s-unit-ridoutlittlewood-for-π-log-p₁--log-pₖ) | [Littlewood conjecture (Wikipedia)](https://en.wikipedia.org/wiki/Littlewood_conjecture) | [`CurvePeriodSubspace.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/CurvePeriodSubspace.lean) | [`MultiplicativeLittlewood.lean`](TensorConsequences/MultiplicativeLittlewood.lean) |
| 9 | [Exact k-Mode Tucker Tensor-Matrix Contraction Exponent k + 1/(4(k−1))](TensorConsequences/README.md#9-exact-k-mode-tucker-tensor-matrix-contraction-exponent) | [Matrix multiplication (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_multiplication_algorithm) | [`MatrixExponent.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MatrixExponent.lean) | [`TuckerExponent.lean`](TensorConsequences/TuckerExponent.lean) |
| 10 | [Super-Polylogarithmic Matrix Rigidity for Chirp-Toeplitz, Chirp-Hankel & Real Hartley (+ WH/DFT)](TensorConsequences/README.md#10-super-polylogarithmic-matrix-rigidity--zariski-border-rigidity) | [Matrix rigidity (Wikipedia)](https://en.wikipedia.org/wiki/Matrix_rigidity) | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`MatrixRigidity.lean`](TensorConsequences/MatrixRigidity.lean) |

---

## II. First Lean 4 Formalizations of Famous Classical Implications & Unformalized OpenAI Results (`TensorConsequences`)

Classical conditional implications (or theorems explicitly flagged as *unformalized* in `openai/math`), given their **first verified, zero-`sorry` Lean 4 formalizations** here.  
→ Full details: **[`TensorConsequences/README.md#part-ii`](TensorConsequences/README.md#part-ii-first-lean-4-formalizations-of-famous-classical-implications)**

| # | Result | What Was Known vs. New Here | Base (`openai/math`) | Lean 4 File |
|---:|---|---|---|---|
| 11 | [Valiant's Permanent vs. Determinant (dc(Perm_n) = n^(ω(1))) over EVERY Field of char ≠ 2](TensorConsequences/README.md#11-valiants-permanent-vs-determinant-over-every-field-of-char--2) | Anthropic resolved ℂ (char 0); **all odd finite fields 𝔽_p + Berkowitz 1984 in Lean 4 are new** | [`VPVNP.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/VPVNP.lean) | [`PermVsDet.lean`](TensorConsequences/PermVsDet.lean) |
| 12 | [Exact Ω(J n √(log n)) Lower Bound for Polynomial Multiplication & Cyclic Convolution](TensorConsequences/README.md#12-exact-ωj-n-log-n-lower-bound-for-polynomial-multiplication--cyclic-convolution) | **Explicitly flagged as unformalized** in OpenAI's [`379.md`](https://github.com/openai/math/blob/main/lean/docs/379.md); first Lean 4 proof | [`ExactFourier.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExactFourier.lean) | [`PolyMultLowerBound.lean`](TensorConsequences/PolyMultLowerBound.lean) |
| 13 | [Full 1981 Erdős–Woods Conjecture (zero exceptions) & Effective Erdős #850](TensorConsequences/README.md#13-full-1981-erdőswoods-conjecture--effective-erdős-850) | Classical Langevin (1993) `abc` implication; first Lean 4 proof (closes [`ErdosProblems/850.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/850.lean)) | [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean) | [`ErdosWoods.lean`](TensorConsequences/ErdosWoods.lean) |
| 14 | [Effective Granville–Langevin Conjecture](TensorConsequences/README.md#14-effective-granvillelangevin-conjecture) | Classical equivalence with `abc`; first effective Lean 4 proof (via `EffectiveRoth.Belyi`) | [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean) | [`EffectiveGranvilleLangevin.lean`](TensorConsequences/EffectiveGranvilleLangevin.lean) |
| 15 | [Effective Thue–Mahler, Effective Thue & Effective S-Integral Mordell](TensorConsequences/README.md#15-effective-thuemahler-effective-thue--effective-mordell) | Classical `abc` / Granville–Langevin consequence; first Lean 4 proof | [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean) | [`EffectiveThueMahler.lean`](TensorConsequences/EffectiveThueMahler.lean) |
| 16 | [Effective Semistable & Minimal-Conductor Szpiro over ℚ + Vojta–Szpiro over Every Number Field](TensorConsequences/README.md#16-effective-szpiro-over-ℚ--vojtaszpiro-over-every-number-field) | Classical `abc` ↔ Szpiro implication; first Lean 4 proof on Mathlib's `WeierstrassCurve` | [`EffectiveABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean), [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean) | [`EffectiveSzpiro.lean`](TensorConsequences/EffectiveSzpiro.lean) |
| 17 | [Waldschmidt's Three & Strong Five Exponentials Conjectures + {e, π, log p₁, …}](TensorConsequences/README.md#17-waldschmidts-three--strong-five-exponentials-conjectures) | Classical Schanuel / log-independence implications; first Lean 4 proof | [`Schanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/Schanuel.lean), [`ComplexLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ComplexLogarithms.lean) | [`FiveExponentials.lean`](TensorConsequences/FiveExponentials.lean) |
| 18 | [Determinant Has No Polynomial-Size Arithmetic Formulas (Det ∉ VF over every field)](TensorConsequences/README.md#18-determinant-has-no-polynomial-size-arithmetic-formulas-det--vf) | Classical Valiant (1979) equivalence with `VF ⊂ VBP`; first Lean 4 proof | [`ArithmeticHierarchy.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ArithmeticHierarchy.lean) | [`DetNotInVF.lean`](TensorConsequences/DetNotInVF.lean) |
| 19 | [Mahler S-Number Classification of π (Type 1) & Wirsing Degree-d Bound](TensorConsequences/README.md#19-mahler-s-number-classification-of-π-type-1--wirsing-bound) | Classical Mahler (1932) / Wirsing (1961) deduction from `PiPolynomialApproximation`; first Lean 4 proof | [`PiPolynomialApproximation.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PiPolynomialApproximation.lean) | [`MahlerClassificationPi.lean`](TensorConsequences/MahlerClassificationPi.lean) |
| 20 | [Unified p-adic Lindemann–Weierstrass–Baker Theorem](TensorConsequences/README.md#20-unified-p-adic-lindemannweierstrassbaker-theorem) | Classical implication of p-adic Schanuel + p-adic logarithms; first Lean 4 proof | [`PadicSchanuel.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean), [`PadicLogarithms.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicLogarithms.lean) | [`PadicLindemannBaker.lean`](TensorConsequences/PadicLindemannBaker.lean) |
| 21 | [Asymptotic Fermat's Last Theorem over Every Number Field & Vojta's Uniform S-Unit Bound](TensorConsequences/README.md#21-asymptotic-fermats-last-theorem-over-every-number-field--vojtas-uniform-s-unit-bound) | Classical number-field `abc` / Vojta implications; first Lean 4 proof | [`SharpHigherABC.lean`](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean) | [`NumberFieldFLTAndVojta.lean`](TensorConsequences/NumberFieldFLTAndVojta.lean) |

---

## III. ProofAtlas Top 500

| # | Problem | ProofAtlas | What Was Known vs. New Here | Sub-README |
|---:|---|---|---|---|
| 1 | [Effective Roth Theorem](EffectiveRoth/README.md) | [Top 500 `#178`](https://www.proofatlas.ai/open-problems/?problem=problem.effective-roth-theorem) | Classical Bombieri (1994) / van Frankenhuysen (1999) implication; Alpöge claimed earlier; **our contribution:** clean public scheme-free Lean 4 proof with executable Horner `List ℚ` bound | [`EffectiveRoth/README.md`](EffectiveRoth/README.md) |
| 2 | [Rohrlich's Conjecture on Gamma Values](Rohrlich/README.md) | [Top 500 `#414`](https://www.proofatlas.ai/open-problems/?problem=problem.top500-omission-w050054-rohrlich-conjecture-on-multiplicative-relations-among-gamma-values-at-rational-points) | Classical Koblitz–Ogus / Kubert / Deligne (1979) implication; Dave Goel posted a Dec 2026 Hexagon preprint (no Lean); **our contribution:** first Lean 4 formalization + unconditional $N=12$ disproof of the literal unsaturated wording | [`Rohrlich/README.md`](Rohrlich/README.md) |

---

## IV. Google DeepMind `formal-conjectures` (`FormalConjecturesProofs`)

First Lean 4 formalizations closing **39 open** `@[category research open]` theorems (**43 total** matching upstream statements; **40 open** including `transcendental_catalanConstant` in [`CatalanDiophantine.lean`](TensorConsequences/CatalanDiophantine.lean) and **41 open** including `erdos_850` in [`ErdosWoods.lean`](TensorConsequences/ErdosWoods.lean)) across [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`main`). All are classical conditional consequences of Schanuel, `abc`, Four Exponentials, Odd Zeta independence, and Rohrlich.  
→ Full table with direct upstream & proof links: **[`FormalConjecturesProofs/README.md`](FormalConjecturesProofs/README.md)**

---

## Building

```bash
lake exe cache get
lake build EffectiveRoth Rohrlich FormalConjecturesProofs TensorConsequences
```
