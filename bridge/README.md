# Layer-2 Kernel-Checked Bridge (`bridge/`)

This directory is an **opt-in Layer-2 verification harness** for [`c:\github\lean`](..) that proves — inside Lean 4's own kernel (`v4.36.0`) — that our `OAI.*` interface hypotheses in `EffectiveRoth`, `FormalConjecturesProofs`, and `TensorConsequences` follow from the **exact, verbatim `ComparatorChallenges/*.lean` theorem signatures** of [`openai/math`](https://github.com/openai/math) pinned at commit **`0a7d702ba75db81ba09de7600adeefcd637588c1`**, and instantiates headline theorems from each bridged module.

To avoid redistributing third-party files, `ComparatorChallenges/` is gitignored and fetched on demand with SHA-256 verification against [`oai_manifest.json`](oai_manifest.json).

---

## Quick Verification (3 Commands)

```bash
cd bridge
python fetch_challenges.py
lake exe cache get && lake build Bridge
```

*(On Windows PowerShell 5.1, replace `&&` with `;`.)*

---

## Architecture

- [`oai_manifest.json`](oai_manifest.json) — Pinned `openai/math` commit (`0a7d702ba75db81ba09de7600adeefcd637588c1`), raw GitHub URLs, and SHA-256 digests for all 17 target `ComparatorChallenges/*.lean` files.
- [`fetch_challenges.py`](fetch_challenges.py) — Python 3 standard-library-only downloader (`urllib` + `hashlib`, zero external dependencies) that fetches each file into `bridge/ComparatorChallenges/` and verifies its SHA-256 hash.
- [`lean-toolchain`](lean-toolchain) — `leanprover/lean4:v4.36.0`.
- [`lakefile.toml`](lakefile.toml) — Depends on the parent `lean` package (`path = ".."`) and `mathlib` `v4.36.0`, defining `ComparatorChallenges` and `Bridge` (`globs = ["Bridge.*"]`).
- [`Bridge.lean`](Bridge.lean) — Main kernel-checked bridge covering 14 non-colliding `ComparatorChallenges.*` modules and instantiating headline theorems across `EffectiveRoth`, `FormalConjecturesProofs`, and `TensorConsequences`.
- [`Bridge/CurvePeriodSubspace.lean`](Bridge/CurvePeriodSubspace.lean) — Submodule built by `lake build Bridge` bridging `ComparatorChallenges.CurvePeriodSubspace` to `MultiplicativeLittlewood`, `LangWaldschmidt`, and `DirichletAndOddZetaDiophantine` (isolated because `CurvePeriodApproximation.lean` and `CurvePeriodSubspace.lean` both declare `OAI.NumberTheory.Transcendence.CurvePeriods.{iteratedIntegral, curvePeriodField}` at the same root names).
- [`Bridge/PadicLogarithms.lean`](Bridge/PadicLogarithms.lean) — Submodule built by `lake build Bridge` bridging `ComparatorChallenges.PadicLogarithms` to `PadicLindemannBaker` (isolated because `PadicSchanuel.lean` and `PadicLogarithms.lean` both declare `PadicComplex.expRadius` at the same root name).
- [`.gitignore`](.gitignore) — Ignores `ComparatorChallenges/`, `.lake/`, and build artifacts so OpenAI's files are never committed.

---

## `v4.34.1 → v4.36.0` Upstream Compatibility & Scope Notes

1. **`ExtendedRiemannHypothesis.lean` (1 of 17 files fails untouched on `v4.36.0`):**
   - `openai/math` targets `leanprover/lean4:v4.34.1`. Under `v4.36.0`, `ComparatorChallenges/ExtendedRiemannHypothesis.lean` fails untouched at line 73 (`def trivialZeros`) with:
     `error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'`.
   - Per our zero-modification policy, `ExtendedRiemannHypothesis.lean` is **not** patched; it remains in `oai_manifest.json` for SHA-256 verification and is excluded from `Bridge.lean` imports. (`MillerAnkenyLinnik.lean` and `LittlewoodGaussClassNumber.lean` use a local `noncomputable def trivialZeros` / strip-nonvanishing `GRH` matching the same mathematical statement.)
2. **`OddCompleteGraphRank.lean` vs. `ComparatorChallenges.MatrixExponent` (namespace collision):**
   - `TensorConsequences/OddCompleteGraphRank.lean` places `namespace OAI` at root rather than under `TensorConsequences.OddCompleteGraphRank`, so its `OAI.MatrixMultiplication.Arithmetic.*` and `OAI.LinearAlgebra.SpectralBooks.*` symbols collide with `ComparatorChallenges/MatrixExponent.lean` in the same Lean environment. `MatrixExponent.lean` is bridged directly to `TuckerExponent` and `BaurStrassenDetInv` in `Bridge.lean` (while `OddCompleteGraphRank.lean` uses the exact same `RectangularExponentFormula` signature).
3. **Other non-`ComparatorChallenges` / adapted interfaces in the parent repository:**
   - `TensorConsequences/PermVsDet.lean`: uses `PermanentNotInVP` implied by internal `openai/math` `Separation.corollary12` rather than `ComparatorChallenges/ArithmeticHierarchy.lean` (`VF ⊂ VBP ⊂ VP ⊂ VNP`).
   - `TensorConsequences/PolytopeConductanceCollapse.lean` and `TensorConsequences/MixedShimuraDecidability.lean`: use abstracted `SimplePolytope` / `ExactRationalLPSolver` and `MixedShimuraModel` wrappers rather than OpenAI's raw real-space / `AlgebraicGeometry.Scheme` definitions.
   - `TensorConsequences/PadicRegulatorTranscendence.lean`: adapts `PadicLogarithms.lean` statements from `ℂ_[p]` to `PadicAlgCl p`.
   - `TensorConsequences/CatalanDiophantine.lean` and `TensorConsequences/VirtualArtinDedekind.lean`: depend additionally on synthesized internal `openai/math` packages (`CatalanInCurvePeriodField`, `CatalanAlgIndepOverPiOddZeta`, `HeckeArtinPackage`).
   - `Rohrlich/`: depends on `Rohrlich.OAIInterface` (`GammaLabels` / `CMTheory` internal assemblies).
   - `FormalConjecturesProofs/AlaogluErdos.lean`: uses `FourExponentials.lean` (`LinearIndependent ℚ` over `ℚ`), whereas `ComparatorChallenges/ComplexFourExponentials.lean` (`four_exponentials_logarithm`, bridged to `FiveExponentials.four_exponentials_over_algClosure`) assumes `LinearIndependent ℚ̄` over `ℚ̄`.

---

## Bridged `ComparatorChallenges` & Instantiated Theorems

All **16 `v4.36.0`-compatible** `ComparatorChallenges/*.lean` files are mechanically bridged in `Bridge` with 0 errors:

| `ComparatorChallenges` File | Bridged `OAI` Interface(s) | Bridge Location | Instantiated Headline Theorems |
|---|---|---|---|
| `EffectiveABC.lean` | `EffectiveRoth.OAI.ExplicitABCBound` | `Bridge.lean` | `effective_roth_executable`, `fermat_catalan`, `pillais_conjecture`, `weak_hall_conjecture`, `erdos_935.parts.iii`, `erdos_936.variants.two_pow_add_one`, `erdos_977.variants.factorial`, `erdos_393`, `bestABCConst_eq_two_rpow_neg`, `silverman_nonWieferich_quantitative`, `erdos_woods_conjecture`, `effective_granville_langevin`, `effective_mordell_bound`, `effective_semistable_szpiro` |
| `SharpHigherABC.lean` | `NumberFieldFLTAndVojta.OAI.SharpHigherABCStatement` | `Bridge.lean` | `asymptotic_flt_number_field`, `vojta_uniform_s_unit_bound`, `number_field_szpiro_all` |
| `Schanuel.lean` | `FormalConjecturesProofs.SchanuelConjecture`, `ExpPolySimpleRoots.OAI.SchanuelConjecture` | `Bridge.lean`, `Bridge.CurvePeriodSubspace` | `algebraicIndependent_e_pi`, `irrational_e_plus_pi`, `pi_pow_pi_transcendental`, `pi_pow_pi_pow_pi_pow_pi_not_integer` |
| `SchanuelDiscrepancies.lean` | `ExponentialGraphTransversality.OAI.{FinrankSpanDiscrepancy, ExistsDerivationDiscrepancyEq}`, `ExpPolySimpleRoots.OAI.FinrankSpanDiscrepancy` | `Bridge.lean` | `complex_exp_graph_transversality`, `derivation_exp_split_exact`, `exp_poly_no_repeated_root_eval` |
| `ComplexLogarithms.lean` | `FiveExponentials.OAI.algebraicIndependent_logarithms`, `DirichletLIndependence.OAI.algebraicIndependent_logarithms`, `MultiplicativeLittlewood.OAI.algebraicIndependent_pi_primeLogs`, `ShannonEntropyIndependence.OAI.AlgebraicIndependentPiPrimeLogs` | `Bridge.lean`, `Bridge.CurvePeriodSubspace` | `three_exponentials_conjecture`, `strong_five_exponentials_conjecture`, `algebraicIndependent_e_pi`, `chowla_linearIndependent_qbar`, `irrational_shannonEntropy_third_add_fifth` |
| `ComplexFourExponentials.lean` | `FiveExponentials.OAI.four_exponentials_logarithm` | `Bridge.lean` | `four_exponentials_over_algClosure` |
| `HoffmanBasis.lean` | `FormalConjecturesProofs.AlgebraicIndependentPiOddZeta`, `IrreducibleMZVWeight8.OAI.AlgebraicIndependentPiOddZeta`, `MZVTranscendence.OAI.{HoffmanBasisAlg, HoffmanBasisRat}` | `Bridge.lean`, `Bridge.CurvePeriodSubspace` | `OeisA114362.conjecture1`, `transcendental_three`, `mzv_transcendental`, `mzvSpace_rat_finrank`, `exists_irreducible_hoffman_weight_eight` |
| `CurvePeriodApproximation.lean` | `MahlerClassificationPi.OAI.CurvePeriods.{irrationality_exponent, polynomial_approximation, simultaneous_approximation}` | `Bridge.lean` | `irrationality_exponent_log_two`, `mahler_classification_log_two`, `dirichletL_irrationality_exponent_two` |
| `CurvePeriodSubspace.lean` | `MultiplicativeLittlewood.OAI.integer_subspace` | `Bridge.CurvePeriodSubspace` | `multiplicative_littlewood_pi_primeLogs`, `s_unit_ridout_littlewood_pi_two_three`, `lang_waldschmidt_homogeneous`, `lang_waldschmidt_inhomogeneous_pi`, `dirichletL_multiplicative_littlewood`, `oddZeta_multiplicative_littlewood` |
| `PiPolynomialApproximation.lean` | `MahlerClassificationPi.OAI.PiApproximation.polynomial_approximation` | `Bridge.lean` | `pi_isSNumberOfTypeOne` |
| `PadicSchanuel.lean` | `PadicLindemannBaker.OAI.trdeg_ge_rationalRank`, `ExpPolySimpleRoots.OAI.{PadicSchanuel, PadicFinrankSpanDiscrepancy}`, `ExponentialGraphTransversality.OAI.PadicFinrankSpanDiscrepancy` | `Bridge.lean` | `padic_lindemann_weierstrass`, `padic_exp_graph_transversality`, `padic_exp_poly_no_repeated_root` |
| `PadicLogarithms.lean` | `PadicLindemannBaker.OAI.algebraicIndependent_logarithms` | `Bridge.PadicLogarithms` | `padic_lindemann_weierstrass_baker` |
| `ExactFourier.lean` | `MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.BatchedFourierComplexityTheorem` | `Bridge.lean` | `complex_dft_rigid`, `discreteHartley_depth_d_lower_bound`, `dht_real_lower_bound`, `walshHadamard_exact_real`, `discreteHartley_nonlinearSystematic_lower_bound`, `single_polyMul_lower_bound` |
| `MatrixExponent.lean` | `TuckerExponent.OAI.RectangularExponentFormula`, `BaurStrassenDetInv.SquareExponentFormula` | `Bridge.lean` | `tucker_exponent_eq`, `omega_det_eq`, `omega_inv_eq`, `omega_solve_eq` |
| `ArithmeticHierarchy.lean` | `DetNotInVF.OAI.Hierarchy.VF F ⊂ DetNotInVF.OAI.Hierarchy.VBP F` | `Bridge.lean` | `det_not_in_VF` |
| `Sunflower.lean` | `SunflowerKernelization.OAI.ErdosRadoSunflower` | `Bridge.lean` | `exact_hittingSet_kernel_const_base`, `monotone_kDNF_const_base_compression` |
