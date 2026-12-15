# Layer-2 Kernel-Checked Bridge (`bridge/`)

This directory is an **opt-in Layer-2 verification harness** for [`michielkosters/lean`](..) that proves — inside Lean 4's own kernel (`v4.36.0`) — that our `OAI.*` and `Alpoge.*` interface hypotheses in `EffectiveRoth`, `FormalConjecturesProofs`, and `TensorConsequences` follow from the **exact, verbatim upstream files** of:

- [`openai/math`](https://github.com/openai/math) `ComparatorChallenges/*.lean` pinned at commits **`0a7d702ba75db81ba09de7600adeefcd637588c1`** (19 files) & **`d8a83e95f2784780115951f4e26343f0de305676`** (`Beal.lean`, 20 files total), and
- [`Deicyde/alpoge-dec14`](https://github.com/Deicyde/alpoge-dec14) `Arithmetic/project-*/src/Statements/*.lean` pinned at commit **`e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`** (9 files),

for a total of **29 SHA-256-verified** upstream files (**27 mechanically kernel-bridged** in `Bridge`), and instantiates headline theorems from each bridged module.

To avoid redistributing third-party files, `ComparatorChallenges/` and `AlpogeStatements/` are gitignored and fetched on demand with SHA-256 verification against [`oai_manifest.json`](oai_manifest.json) and [`alpoge_manifest.json`](alpoge_manifest.json).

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

- [`oai_manifest.json`](oai_manifest.json) — Pinned `openai/math` commits (`0a7d702b` / `d8a83e95`), raw GitHub URLs, and SHA-256 digests for all 20 target `ComparatorChallenges/*.lean` files.
- [`alpoge_manifest.json`](alpoge_manifest.json) — Pinned `Deicyde/alpoge-dec14` commit (`e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`), raw GitHub URLs, and SHA-256 digests for all 9 `src/Statements/*.lean` files.
- [`fetch_challenges.py`](fetch_challenges.py) — Python 3 standard-library-only downloader (`urllib` + `hashlib`, zero external dependencies) that fetches each file into `bridge/ComparatorChallenges/` and `bridge/AlpogeStatements/` and verifies its SHA-256 hash.
- [`lean-toolchain`](lean-toolchain) — `leanprover/lean4:v4.36.0`.
- [`lakefile.toml`](lakefile.toml) — Depends on the parent `lean` package (`path = ".."`) and `mathlib` `v4.36.0`, defining `ComparatorChallenges`, `AlpogeStatements`, and `Bridge` (`globs = ["Bridge.*"]`).
- [`Bridge.lean`](Bridge.lean) — Main kernel-checked bridge covering 14 non-colliding `ComparatorChallenges.*` modules and instantiating headline theorems across `EffectiveRoth`, `FormalConjecturesProofs`, and `TensorConsequences`.
- Isolated `Bridge/*.lean` submodules (all automatically built by `lake build Bridge` via `globs = ["Bridge.*"]`):
  - [`Bridge/CurvePeriodSubspace.lean`](Bridge/CurvePeriodSubspace.lean) — Bridges `ComparatorChallenges.CurvePeriodSubspace` to `MultiplicativeLittlewood`, `LangWaldschmidt`, and `DirichletAndOddZetaDiophantine` (isolated because `CurvePeriodApproximation.lean` and `CurvePeriodSubspace.lean` both declare `OAI.NumberTheory.Transcendence.CurvePeriods.{iteratedIntegral, curvePeriodField}`).
  - [`Bridge/PadicLogarithms.lean`](Bridge/PadicLogarithms.lean) — Bridges `ComparatorChallenges.PadicLogarithms` to `PadicLindemannBaker` (isolated because `PadicSchanuel.lean` and `PadicLogarithms.lean` both declare `PadicComplex.expRadius`).
  - [`Bridge/MultitapeWeakETH.lean`](Bridge/MultitapeWeakETH.lean) — Bridges `ComparatorChallenges.MultitapeWeakETH` to `TensorConsequences.MultitapePerfectSquareLowerBound` (isolated cleanly into its own module).
  - [`Bridge/MinimalFourTermException.lean`](Bridge/MinimalFourTermException.lean) — Bridges `ComparatorChallenges.MinimalFourTermException` to `TensorConsequences.OddSquareTrinomialFiniteness` (isolated because it declares `OAI.NumberTheory.Vojta.Unbounded.{cost, radical}` and `OAI.NumberTheory.Transcendence.{qbar, Arith}` colliding with `SharpHigherABC` and `Schanuel`; uses Lean's `module` + `import all` because both upstream and target mark `dataK`, `toQbar`, and `Curve.Fn` as `@[no_expose]`).
  - [`Bridge/ErdosSzemeredi.lean`](Bridge/ErdosSzemeredi.lean) — Bridges `AlpogeStatements.ErdosSzemeredi`, `ComparatorChallenges.Schanuel`, and `ComparatorChallenges.HoffmanBasis` to `TensorConsequences.ErdosSzemerediCharZero`.
  - [`Bridge/SkolemAndPolytope.lean`](Bridge/SkolemAndPolytope.lean) — Bridges `AlpogeStatements.SkolemProblem` and `AlpogeStatements.SkolemPositivity` to `TensorConsequences.EffectiveDynamicalMordellLang` and `TensorConsequences.PolytopeAndConicInvariance`.
  - [`Bridge/EffectiveRidout.lean`](Bridge/EffectiveRidout.lean) — Bridges `AlpogeStatements.EffectiveRidout` to `TensorConsequences.EffectiveDigitalComplexity`.
  - [`Bridge/SerreUniformityQuestion.lean`](Bridge/SerreUniformityQuestion.lean) — Bridges `AlpogeStatements.SerreUniformityQuestion` to `TensorConsequences.SolvableTorsionObstruction`.
  - [`Bridge/FourTermEquation.lean`](Bridge/FourTermEquation.lean) — Bridges `AlpogeStatements.FourTermEquation` to `TensorConsequences.EulerAndTaxicabFiniteness`.
  - [`Bridge/AbcInequalityRelative.lean`](Bridge/AbcInequalityRelative.lean) — Bridges `AlpogeStatements.AbcInequalityRelative` to `TensorConsequences.UniformNumberFieldDiophantine`.
  - [`Bridge/UniformBombieriLang.lean`](Bridge/UniformBombieriLang.lean) — Bridges `AlpogeStatements.UniformBombieriLang`, `ComparatorChallenges.HoffmanBasis`, `ComparatorChallenges.ComplexLogarithms`, and `ComparatorChallenges.Schanuel` to `TensorConsequences.TranscendentalFieldCurves`.
  - [`Bridge/LinearDynamicsLTLModelChecking.lean`](Bridge/LinearDynamicsLTLModelChecking.lean) — Bridges `AlpogeStatements.SkolemProblem` to `TensorConsequences.LinearDynamicsLTLModelChecking`.
  - [`Bridge/Beal.lean`](Bridge/Beal.lean) — Bridges `ComparatorChallenges.Beal` (Dec 14 Family 385, `d8a83e95`) to `TensorConsequences.ReciprocalBealAndQuadratics`.
- [`.gitignore`](.gitignore) — Ignores `ComparatorChallenges/`, `AlpogeStatements/`, `.lake/`, and build artifacts so third-party files are never committed.

---

## `v4.34.1 → v4.36.0` Upstream Compatibility & Scope Notes

1. **`ExtendedRiemannHypothesis.lean` (1 of 19 `ComparatorChallenges` files fails untouched on `v4.36.0`):**
   - `openai/math` targets `leanprover/lean4:v4.34.1`. Under `v4.36.0`, `ComparatorChallenges/ExtendedRiemannHypothesis.lean` fails untouched at line 73 (`def trivialZeros`) with:
     `error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'`.
   - Per our zero-modification policy, `ExtendedRiemannHypothesis.lean` is **not** patched; it remains in `oai_manifest.json` for SHA-256 verification and is excluded from `Bridge.lean` imports. (`MillerAnkenyLinnik.lean` and `LittlewoodGaussClassNumber.lean` use a local `noncomputable def trivialZeros` / strip-nonvanishing `GRH` matching the same mathematical statement.)
   - Both newly added `ComparatorChallenges` files (`MultitapeWeakETH.lean` and `MinimalFourTermException.lean`) and all 9 `AlpogeStatements` files compile **100% untouched** on Lean `v4.36.0`.
2. **`OddCompleteGraphRank.lean` vs. `ComparatorChallenges.MatrixExponent` (namespace collision):**
   - `TensorConsequences/OddCompleteGraphRank.lean` places `namespace OAI` at root rather than under `TensorConsequences.OddCompleteGraphRank`, so its `OAI.MatrixMultiplication.Arithmetic.*` and `OAI.LinearAlgebra.SpectralBooks.*` symbols collide with `ComparatorChallenges/MatrixExponent.lean` in the same Lean environment. `MatrixExponent.lean` is bridged directly to `TuckerExponent` and `BaurStrassenDetInv` in `Bridge.lean` (while `OddCompleteGraphRank.lean` uses the exact same `RectangularExponentFormula` signature).
3. **`AlpogeStatements.EffectiveSubspace` vs. `TensorConsequences.EffectiveSUnitEquation` (namespace collision):**
   - `TensorConsequences/EffectiveSUnitEquation.lean` (lines 36–104) defines `namespace EffectiveSubspace` at `_root_` rather than under `TensorConsequences.EffectiveSUnitEquation.Alpoge`. Importing both `AlpogeStatements.EffectiveSubspace` and `TensorConsequences.EffectiveSUnitEquation` in the same Lean file fails with:
     `error: import TensorConsequences.EffectiveSUnitEquation failed, environment already contains 'EffectiveSubspace.Arithmetic.Roth.Subspace.Frames' from AlpogeStatements.EffectiveSubspace`.
   - Consequently, `EffectiveSubspace.lean` cannot be imported alongside `TensorConsequences.EffectiveSUnitEquation` in a single Lean module. It remains in `alpoge_manifest.json` (`compiles_on_v4_36_0: true`), compiles untouched on `v4.36.0`, and matches lines 36–104 of `TensorConsequences/EffectiveSUnitEquation.lean` verbatim (character-for-character on the `EffectiveSubspace` namespace declarations, differing only in a per-declaration vs. file-level `linter.unusedVariables` option).
4. **Other non-`ComparatorChallenges` / adapted interfaces in the parent repository:**
   - `TensorConsequences/PermVsDet.lean`: uses `PermanentNotInVP` implied by internal `openai/math` `Separation.corollary12` rather than `ComparatorChallenges/ArithmeticHierarchy.lean` (`VF ⊂ VBP ⊂ VP ⊂ VNP`).
   - `TensorConsequences/PolytopeConductanceCollapse.lean` and `TensorConsequences/MixedShimuraDecidability.lean`: use abstracted `SimplePolytope` / `ExactRationalLPSolver` and `MixedShimuraModel` wrappers rather than OpenAI's raw real-space / `AlgebraicGeometry.Scheme` definitions.
   - `TensorConsequences/PadicRegulatorTranscendence.lean`: adapts `PadicLogarithms.lean` statements from `ℂ_[p]` to `PadicAlgCl p`.
   - `TensorConsequences/CatalanDiophantine.lean` and `TensorConsequences/VirtualArtinDedekind.lean`: depend additionally on synthesized internal `openai/math` packages (`CatalanInCurvePeriodField`, `CatalanAlgIndepOverPiOddZeta`, `HeckeArtinPackage`).
   - `Rohrlich/`: depends on `Rohrlich.OAIInterface` (`GammaLabels` / `CMTheory` internal assemblies).
   - `FormalConjecturesProofs/AlaogluErdos.lean`: uses `FourExponentials.lean` (`LinearIndependent ℚ` over `ℚ`), whereas `ComparatorChallenges/ComplexFourExponentials.lean` (`four_exponentials_logarithm`, bridged to `FiveExponentials.four_exponentials_over_algClosure`) assumes `LinearIndependent ℚ̄` over `ℚ̄`.

---

## Bridged `ComparatorChallenges` & Instantiated Theorems

All **18 `v4.36.0`-compatible** `ComparatorChallenges/*.lean` files are mechanically bridged in `Bridge` with 0 errors:

| `ComparatorChallenges` File | Bridged `OAI` Interface(s) | Bridge Location | Instantiated Headline Theorems |
|---|---|---|---|
| `EffectiveABC.lean` | `EffectiveRoth.OAI.ExplicitABCBound` | `Bridge.lean` | `effective_roth_executable`, `fermat_catalan`, `pillais_conjecture`, `weak_hall_conjecture`, `erdos_935.parts.iii`, `erdos_936.variants.two_pow_add_one`, `erdos_977.variants.factorial`, `erdos_393`, `bestABCConst_eq_two_rpow_neg`, `silverman_nonWieferich_quantitative`, `erdos_woods_conjecture`, `effective_granville_langevin`, `effective_mordell_bound`, `effective_semistable_szpiro` |
| `SharpHigherABC.lean` | `NumberFieldFLTAndVojta.OAI.SharpHigherABCStatement` | `Bridge.lean` | `asymptotic_flt_number_field`, `vojta_uniform_s_unit_bound`, `number_field_szpiro_all` |
| `Schanuel.lean` | `FormalConjecturesProofs.SchanuelConjecture`, `ExpPolySimpleRoots.OAI.SchanuelConjecture`, `ErdosSzemerediCharZero.OAI.SchanuelConjecture`, `TranscendentalFieldCurves.OAI.SchanuelConjecture` | `Bridge.lean`, `Bridge.CurvePeriodSubspace`, `Bridge.ErdosSzemeredi`, `Bridge.UniformBombieriLang` | `algebraicIndependent_e_pi`, `irrational_e_plus_pi`, `pi_pow_pi_transcendental`, `pi_pow_pi_pow_pi_pow_pi_not_integer` |
| `SchanuelDiscrepancies.lean` | `ExponentialGraphTransversality.OAI.{FinrankSpanDiscrepancy, ExistsDerivationDiscrepancyEq}`, `ExpPolySimpleRoots.OAI.FinrankSpanDiscrepancy` | `Bridge.lean` | `complex_exp_graph_transversality`, `derivation_exp_split_exact`, `exp_poly_no_repeated_root_eval` |
| `ComplexLogarithms.lean` | `FiveExponentials.OAI.algebraicIndependent_logarithms`, `DirichletLIndependence.OAI.algebraicIndependent_logarithms`, `MultiplicativeLittlewood.OAI.algebraicIndependent_pi_primeLogs`, `ShannonEntropyIndependence.OAI.AlgebraicIndependentPiPrimeLogs`, `TranscendentalFieldCurves.OAI.AlgebraicIndependentPiPrimeLogs` | `Bridge.lean`, `Bridge.CurvePeriodSubspace`, `Bridge.UniformBombieriLang` | `three_exponentials_conjecture`, `strong_five_exponentials_conjecture`, `algebraicIndependent_e_pi`, `chowla_linearIndependent_qbar`, `irrational_shannonEntropy_third_add_fifth` |
| `ComplexFourExponentials.lean` | `FiveExponentials.OAI.four_exponentials_logarithm` | `Bridge.lean` | `four_exponentials_over_algClosure` |
| `HoffmanBasis.lean` | `FormalConjecturesProofs.AlgebraicIndependentPiOddZeta`, `IrreducibleMZVWeight8.OAI.AlgebraicIndependentPiOddZeta`, `MZVTranscendence.OAI.{HoffmanBasisAlg, HoffmanBasisRat}`, `ErdosSzemerediCharZero.OAI.AlgebraicIndependentPiOddZeta`, `TranscendentalFieldCurves.OAI.AlgebraicIndependentPiOddZeta` | `Bridge.lean`, `Bridge.CurvePeriodSubspace`, `Bridge.ErdosSzemeredi`, `Bridge.UniformBombieriLang` | `OeisA114362.conjecture1`, `transcendental_three`, `mzv_transcendental`, `mzvSpace_rat_finrank`, `exists_irreducible_hoffman_weight_eight` |
| `CurvePeriodApproximation.lean` | `MahlerClassificationPi.OAI.CurvePeriods.{irrationality_exponent, polynomial_approximation, simultaneous_approximation}` | `Bridge.lean` | `irrationality_exponent_log_two`, `mahler_classification_log_two`, `dirichletL_irrationality_exponent_two` |
| `CurvePeriodSubspace.lean` | `MultiplicativeLittlewood.OAI.integer_subspace` | `Bridge.CurvePeriodSubspace` | `multiplicative_littlewood_pi_primeLogs`, `s_unit_ridout_littlewood_pi_two_three`, `lang_waldschmidt_homogeneous`, `lang_waldschmidt_inhomogeneous_pi`, `dirichletL_multiplicative_littlewood`, `oddZeta_multiplicative_littlewood` |
| `PiPolynomialApproximation.lean` | `MahlerClassificationPi.OAI.PiApproximation.polynomial_approximation` | `Bridge.lean` | `pi_isSNumberOfTypeOne` |
| `PadicSchanuel.lean` | `PadicLindemannBaker.OAI.trdeg_ge_rationalRank`, `ExpPolySimpleRoots.OAI.{PadicSchanuel, PadicFinrankSpanDiscrepancy}`, `ExponentialGraphTransversality.OAI.PadicFinrankSpanDiscrepancy` | `Bridge.lean` | `padic_lindemann_weierstrass`, `padic_exp_graph_transversality`, `padic_exp_poly_no_repeated_root` |
| `PadicLogarithms.lean` | `PadicLindemannBaker.OAI.algebraicIndependent_logarithms` | `Bridge.PadicLogarithms` | `padic_lindemann_weierstrass_baker` |
| `ExactFourier.lean` | `MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.BatchedFourierComplexityTheorem` | `Bridge.lean` | `complex_dft_rigid`, `discreteHartley_depth_d_lower_bound`, `dht_real_lower_bound`, `walshHadamard_exact_real`, `discreteHartley_nonlinearSystematic_lower_bound`, `single_polyMul_lower_bound` |
| `MatrixExponent.lean` | `TuckerExponent.OAI.RectangularExponentFormula`, `BaurStrassenDetInv.SquareExponentFormula` | `Bridge.lean` | `tucker_exponent_eq`, `omega_det_eq`, `omega_inv_eq`, `omega_solve_eq` |
| `ArithmeticHierarchy.lean` | `DetNotInVF.OAI.Hierarchy.VF F ⊂ DetNotInVF.OAI.Hierarchy.VBP F` | `Bridge.lean` | `det_not_in_VF` |
| `Sunflower.lean` | `SunflowerKernelization.OAI.ErdosRadoSunflower` | `Bridge.lean` | `exact_hittingSet_kernel_const_base`, `monotone_kDNF_const_base_compression` |
| `MultitapeWeakETH.lean` | `MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.MainOfWeakETH` | `Bridge.MultitapeWeakETH` | `verified_multitape_nondet_perfectSquare_lower_bound`, `verified_multitape_det_perfectSquare_lower_bound` |
| `MinimalFourTermException.lean` | `OddSquareTrinomialFiniteness.OAI.MinimalFourTermException` | `Bridge.MinimalFourTermException` | `verified_odd_square_trinomial_finiteness` |
| `Beal.lean` | `ReciprocalBealAndQuadratics.OAI.bealConjecture` | `Bridge.Beal` | `verified_asymmetric_egyptian_beal`, `verified_reciprocal_beal`, `verified_lenstra_inverse_fermat`, `verified_no_square_pow_add_four_pow`, `verified_irreducible_quadratic_pow_coeffs`, `verified_matrix_two_pow_tr_det_no_rat_eigenvalue`, `verified_elliptic_curve_pow_no_full_two_torsion` |

---

## Bridged `AlpogeStatements` & Instantiated Theorems

All **8 non-colliding `AlpogeStatements/*.lean` files** (plus `EffectiveSubspace.lean` documented above under namespace collision note #3) are mechanically bridged in `Bridge` with 0 errors — giving **27 mechanically kernel-bridged** upstream files across **29 SHA-256-verified** files (`20 openai/math` + `9 alpoge-dec14`):

| `AlpogeStatements` File | Bridged `Alpoge` Interface(s) | Bridge Location | Instantiated Headline Theorems |
|---|---|---|---|
| `ErdosSzemeredi.lean` | `ErdosSzemerediCharZero.Alpoge.{ThreeSetsStatement, ManyTermsStatement, Statement}` | `Bridge.ErdosSzemeredi` | `verified_erdosSzemeredi_threeSets_fgCharZero`, `verified_erdosSzemeredi_manyTerms_fgCharZero`, `verified_erdosSzemeredi_rationalFunctionField`, `verified_erdosSzemeredi_exp_field`, `verified_erdosSzemeredi_pi_oddZeta_field` |
| `SkolemProblem.lean` | `EffectiveDynamicalMordellLang.Alpoge.SkolemZeroSetComputable`, `PolytopeAndConicInvariance.Alpoge.PositivityOrderFiveStatement`, `EffectiveDynamicalMordellLang.Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet` | `Bridge.SkolemAndPolytope`, `Bridge.LinearDynamicsLTLModelChecking` | `verified_orbitReturnSet_computable`, `verified_constructibleOrbitReachability_decidable`, `verified_constructibleOrbitInfinitude_decidable`, `verified_algebraicVarietyOrbitReachability_decidable`, `verified_algebraicVarietyOrbitInfinitude_decidable`, `verified_conic2D_invariance_decidable`, `verified_conic2D_ultimate_trapping_decidable`, `verified_conic2D_escape_decidable`, `verified_conic2D_infinite_escape_decidable`, `verified_orbitTrace_lasso_computable`, `verified_ltlModelChecking_decidable`, `verified_decideLTL_computable`, `verified_buchiModelChecking_decidable`, `verified_decideBuchi_computable` |
| `SkolemPositivity.lean` | `PolytopeAndConicInvariance.Alpoge.{PositivityExplicitStatement, PositivitySimpleStatement, UltimatePositivitySimpleStatement}` | `Bridge.SkolemAndPolytope` | `verified_polytopeInvariance_decidable`, `verified_polytopeUltimateTrapping_decidable`, `verified_polytopeEscape_decidable`, `verified_polytopeInfiniteEscape_decidable`, `verified_polytope_explicit_trapping_time` |
| `EffectiveRidout.lean` | `EffectiveDigitalComplexity.Alpoge.EffectiveRidoutStatement` | `Bridge.EffectiveRidout` | `verified_effective_ridout_noncoprime_or_small`, `verified_effective_mahler_ridout`, `verified_effective_block_repetition_obstruction`, `verified_effective_constant_digit_run_bound` |
| `SerreUniformityQuestion.lean` | `SolvableTorsionObstruction.Alpoge.{LargeImageAboveStatement, Statement}` | `Bridge.SerreUniformityQuestion` | `verified_sl2_persists_over_solvable_extension`, `verified_no_prime_torsion_over_solvable_extension`, `verified_no_prime_torsion_in_solvable_extension`, `verified_no_prime_torsion_maximal_solvable`, `verified_no_prime_isogeny_over_solvable_extension`, `verified_torsion_orbit_card_over_solvable_extension` |
| `FourTermEquation.lean` | `EulerAndTaxicabFiniteness.Alpoge.{OffLinesStatement, Statement}` | `Bridge.FourTermEquation` | `verified_fourTerm_nonCyclotomic_simultaneous_finiteness`, `verified_euler_four_term_simultaneous_finiteness_totallyReal`, `verified_euler_four_term_asymptotic_nonexistence_totallyReal`, `verified_euler_four_term_no_pos_rat_solutions`, `verified_taxicab_simultaneous_finiteness_totallyReal`, `verified_taxicab_asymptotic_nonexistence_totallyReal`, `verified_no_nth_power_taxicab_rat` |
| `AbcInequalityRelative.lean` | `UniformNumberFieldDiophantine.Alpoge.{AllDegrees, Statement}` | `Bridge.AbcInequalityRelative` | `verified_uniform_effective_flt_totallyReal`, `verified_uniform_effective_rational_catalan_totallyReal`, `verified_uniform_effective_hall_allNumberFields` |
| `UniformBombieriLang.lean` | `TranscendentalFieldCurves.Alpoge.{UniformBombieriLangCount, UniformBombieriLang.Statement}` | `Bridge.UniformBombieriLang` | `verified_fermat_uniform_bound_oddZeta_field`, `verified_hyperelliptic_uniform_bound_oddZeta_field`, `verified_fermat_uniform_bound_primeLog_field`, `verified_hyperelliptic_uniform_bound_primeLog_field`, `verified_fermat_uniform_bound_exp_field`, `verified_hyperelliptic_uniform_bound_exp_field` |
| `EffectiveSubspace.lean` | *(Excluded from `Bridge`; collides at `_root_.EffectiveSubspace.*` with `EffectiveSUnitEquation`)* | — | See namespace collision note #3 above |
