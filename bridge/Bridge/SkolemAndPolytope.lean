import AlpogeStatements.SkolemProblem
import AlpogeStatements.SkolemPositivity
import TensorConsequences.EffectiveDynamicalMordellLang
import TensorConsequences.PolytopeAndConicInvariance

/-!
# Bridge: `AlpogeStatements.{SkolemProblem, SkolemPositivity}` → `EffectiveDynamicalMordellLang`, `PolytopeAndConicInvariance`

Verifies inside Lean 4's kernel that the verbatim `SkolemProblem.Statement` and
`SkolemPositivity.Statement` from `Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`
imply the interface hypotheses used in `EffectiveDynamicalMordellLang` and
`PolytopeAndConicInvariance`, and instantiates their headline theorems.
-/

namespace Bridge.SkolemAndPolytope

open TensorConsequences
open scoped Matrix

/-! ## Part 1: `SkolemProblem` → `EffectiveDynamicalMordellLang` -/

theorem skolemZeroSet_edml_bridge :
    _root_.SkolemProblem.Statement →
      EffectiveDynamicalMordellLang.Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet := by
  intro h
  exact h.2.1

theorem verified_orbitReturnSet_computable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ∃ R : EffectiveDynamicalMordellLang.RatMatCode n ×
        EffectiveDynamicalMordellLang.RatVecCode n ×
        EffectiveDynamicalMordellLang.ConstructibleFormula n → List ℕ × List (ℕ × ℕ),
      Computable R ∧
      ∀ (Mc : EffectiveDynamicalMordellLang.RatMatCode n)
        (xc : EffectiveDynamicalMordellLang.RatVecCode n)
        (Φ : EffectiveDynamicalMordellLang.ConstructibleFormula n) (k : ℕ),
        Φ.Eval (Mc.toMatrix ^ k *ᵥ xc.toVec) ↔
          k ∈ (R (Mc, xc, Φ)).1 ∨ ∃ progression ∈ (R (Mc, xc, Φ)).2,
            progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2 :=
  EffectiveDynamicalMordellLang.orbitReturnSet_computable n (skolemZeroSet_edml_bridge hSkolem)

theorem verified_constructibleOrbitReachability_decidable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ComputablePred fun p : EffectiveDynamicalMordellLang.RatMatCode n ×
        EffectiveDynamicalMordellLang.RatVecCode n ×
        EffectiveDynamicalMordellLang.ConstructibleFormula n =>
      ∃ k : ℕ, p.2.2.Eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec) :=
  EffectiveDynamicalMordellLang.constructibleOrbitReachability_decidable n
    (skolemZeroSet_edml_bridge hSkolem)

theorem verified_constructibleOrbitInfinitude_decidable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ComputablePred fun p : EffectiveDynamicalMordellLang.RatMatCode n ×
        EffectiveDynamicalMordellLang.RatVecCode n ×
        EffectiveDynamicalMordellLang.ConstructibleFormula n =>
      {k : ℕ | p.2.2.Eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec)}.Infinite :=
  EffectiveDynamicalMordellLang.constructibleOrbitInfinitude_decidable n
    (skolemZeroSet_edml_bridge hSkolem)

theorem verified_algebraicVarietyOrbitReachability_decidable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ComputablePred fun p : EffectiveDynamicalMordellLang.RatMatCode n ×
        EffectiveDynamicalMordellLang.RatVecCode n ×
        List (EffectiveDynamicalMordellLang.PolyExpr n) =>
      ∃ k : ℕ, ∀ P ∈ p.2.2,
        MvPolynomial.eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec)
          (P.toMvPoly.map (Int.castRingHom ℚ)) = 0 :=
  EffectiveDynamicalMordellLang.algebraicVarietyOrbitReachability_decidable n
    (skolemZeroSet_edml_bridge hSkolem)

theorem verified_algebraicVarietyOrbitInfinitude_decidable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ComputablePred fun p : EffectiveDynamicalMordellLang.RatMatCode n ×
        EffectiveDynamicalMordellLang.RatVecCode n ×
        List (EffectiveDynamicalMordellLang.PolyExpr n) =>
      {k : ℕ | ∀ P ∈ p.2.2,
        MvPolynomial.eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec)
          (P.toMvPoly.map (Int.castRingHom ℚ)) = 0}.Infinite :=
  EffectiveDynamicalMordellLang.algebraicVarietyOrbitInfinitude_decidable n
    (skolemZeroSet_edml_bridge hSkolem)

/-! ## Part 2: `SkolemProblem` & `SkolemPositivity` → `PolytopeAndConicInvariance` -/

theorem positivityExplicit_poly_bridge :
    _root_.SkolemProblem.Statement →
      PolytopeAndConicInvariance.Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.positivity_explicit := by
  intro h
  rcases h.2.2.2.2.2.2 with ⟨hThresh, hFin⟩
  refine ⟨fun k H a u hsim => hThresh k H a u hsim, fun k H a u hsim => hFin k H a u hsim⟩

theorem positivitySimple_bridge :
    _root_.SkolemPositivity.Statement →
      PolytopeAndConicInvariance.Alpoge.SkolemPositivity.Arithmetic.Roth.Positivity.positivitySimple :=
  fun h => h.2.2.2.2.2.2.2.2.1

theorem ultimatePositivitySimple_bridge :
    _root_.SkolemPositivity.Statement →
      PolytopeAndConicInvariance.Alpoge.SkolemPositivity.Arithmetic.Roth.Positivity.ultimatePositivitySimple :=
  fun h => h.2.2.2.2.2.2.2.2.2

theorem positivityOrderFive_bridge :
    _root_.SkolemPositivity.Statement →
      PolytopeAndConicInvariance.Alpoge.SkolemPositivity.Arithmetic.Roth.Positivity.PositivityOrderFive :=
  fun h => h.2.2.2.2.2.2.1

theorem verified_polytopeInvariance_decidable
    (hSP : _root_.SkolemPositivity.Statement) (r n : ℕ) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode n ×
        PolytopeAndConicInvariance.RatVecCode n ×
        PolytopeAndConicInvariance.RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode n)
        (xc : PolytopeAndConicInvariance.RatVecCode n)
        (Pc : PolytopeAndConicInvariance.RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          ∀ k : ℕ, PolytopeAndConicInvariance.InPolytope
            (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) :=
  PolytopeAndConicInvariance.polytopeInvariance_decidable r n (positivitySimple_bridge hSP)

theorem verified_polytopeUltimateTrapping_decidable
    (hSP : _root_.SkolemPositivity.Statement) (r n : ℕ) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode n ×
        PolytopeAndConicInvariance.RatVecCode n ×
        PolytopeAndConicInvariance.RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode n)
        (xc : PolytopeAndConicInvariance.RatVecCode n)
        (Pc : PolytopeAndConicInvariance.RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          ∀ᶠ k in Filter.atTop,
            PolytopeAndConicInvariance.InPolytope
              (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) :=
  PolytopeAndConicInvariance.polytopeUltimateTrapping_decidable r n
    (ultimatePositivitySimple_bridge hSP)

theorem verified_polytopeEscape_decidable
    (hSP : _root_.SkolemPositivity.Statement) (r n : ℕ) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode n ×
        PolytopeAndConicInvariance.RatVecCode n ×
        PolytopeAndConicInvariance.RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode n)
        (xc : PolytopeAndConicInvariance.RatVecCode n)
        (Pc : PolytopeAndConicInvariance.RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          ∃ k : ℕ, ¬ PolytopeAndConicInvariance.InPolytope
            (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) :=
  PolytopeAndConicInvariance.polytopeEscape_decidable r n (positivitySimple_bridge hSP)

theorem verified_polytopeInfiniteEscape_decidable
    (hSP : _root_.SkolemPositivity.Statement) (r n : ℕ) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode n ×
        PolytopeAndConicInvariance.RatVecCode n ×
        PolytopeAndConicInvariance.RatPolytopeCode r n → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode n)
        (xc : PolytopeAndConicInvariance.RatVecCode n)
        (Pc : PolytopeAndConicInvariance.RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, Pc) = true ↔
          {k : ℕ | ¬ PolytopeAndConicInvariance.InPolytope
            (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)}.Infinite) :=
  PolytopeAndConicInvariance.polytopeInfiniteEscape_decidable r n
    (ultimatePositivitySimple_bridge hSP)

theorem verified_polytope_explicit_trapping_time
    (hSkolem : _root_.SkolemProblem.Statement) (r n : ℕ) :
    ∃ T : PolytopeAndConicInvariance.RatMatCode n ×
        PolytopeAndConicInvariance.RatVecCode n ×
        PolytopeAndConicInvariance.RatPolytopeCode r n → ℕ, Computable T ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode n)
        (xc : PolytopeAndConicInvariance.RatVecCode n)
        (Pc : PolytopeAndConicInvariance.RatPolytopeCode r n),
        Mc.toMatrix.charpoly.Separable → Mc.toMatrix.det ≠ 0 →
        ((∀ᶠ k in Filter.atTop,
            PolytopeAndConicInvariance.InPolytope
              (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) →
          ∀ k ≥ T (Mc, xc, Pc),
            PolytopeAndConicInvariance.InPolytope
              (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) ∧
        ((∀ k ≤ T (Mc, xc, Pc),
            PolytopeAndConicInvariance.InPolytope
              (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) →
          ∀ k : ℕ,
            PolytopeAndConicInvariance.InPolytope
              (fun i => (Pc.1 i).toVec) Pc.2.toVec (Mc.toMatrix ^ k *ᵥ xc.toVec)) :=
  PolytopeAndConicInvariance.polytope_explicit_trapping_time r n
    (positivityExplicit_poly_bridge hSkolem)

theorem verified_conic2D_invariance_decidable
    (hSP : _root_.SkolemPositivity.Statement) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode 2)
        (xc : PolytopeAndConicInvariance.RatVecCode 2)
        (cc : PolytopeAndConicInvariance.RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          ∀ k : ℕ, 0 ≤ PolytopeAndConicInvariance.conicEval cc.toVec
            (Mc.toMatrix ^ k *ᵥ xc.toVec)) :=
  PolytopeAndConicInvariance.conic2D_invariance_decidable (positivityOrderFive_bridge hSP)

theorem verified_conic2D_ultimate_trapping_decidable
    (hSP : _root_.SkolemPositivity.Statement) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode 2)
        (xc : PolytopeAndConicInvariance.RatVecCode 2)
        (cc : PolytopeAndConicInvariance.RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          ∀ᶠ k in Filter.atTop, 0 ≤ PolytopeAndConicInvariance.conicEval cc.toVec
            (Mc.toMatrix ^ k *ᵥ xc.toVec)) :=
  PolytopeAndConicInvariance.conic2D_ultimate_trapping_decidable (positivityOrderFive_bridge hSP)

theorem verified_conic2D_escape_decidable
    (hSP : _root_.SkolemPositivity.Statement) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode 2)
        (xc : PolytopeAndConicInvariance.RatVecCode 2)
        (cc : PolytopeAndConicInvariance.RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          ∃ k : ℕ, PolytopeAndConicInvariance.conicEval cc.toVec
            (Mc.toMatrix ^ k *ᵥ xc.toVec) < 0) :=
  PolytopeAndConicInvariance.conic2D_escape_decidable (positivityOrderFive_bridge hSP)

theorem verified_conic2D_infinite_escape_decidable
    (hSP : _root_.SkolemPositivity.Statement) :
    ∃ h : PolytopeAndConicInvariance.RatMatCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 2 ×
        PolytopeAndConicInvariance.RatVecCode 4 → Bool, Computable h ∧
      ∀ (Mc : PolytopeAndConicInvariance.RatMatCode 2)
        (xc : PolytopeAndConicInvariance.RatVecCode 2)
        (cc : PolytopeAndConicInvariance.RatVecCode 4),
        Mc.toMatrix.det ≠ 0 →
        (h (Mc, xc, cc) = true ↔
          {k : ℕ | PolytopeAndConicInvariance.conicEval cc.toVec
            (Mc.toMatrix ^ k *ᵥ xc.toVec) < 0}.Infinite) :=
  PolytopeAndConicInvariance.conic2D_infinite_escape_decidable (positivityOrderFive_bridge hSP)

end Bridge.SkolemAndPolytope
