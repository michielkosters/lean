import AlpogeStatements.SerreUniformityQuestion
import TensorConsequences.SolvableTorsionObstruction

/-!
# Bridge: `AlpogeStatements.SerreUniformityQuestion` → `SolvableTorsionObstruction`

Verifies inside Lean 4's kernel that the verbatim `SerreUniformityQuestion.Statement` from
`Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92` implies
`TensorConsequences.SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20)`,
and instantiates all headline torsion and isogeny obstruction theorems.
-/

namespace Bridge.SerreUniformityQuestion

open TensorConsequences
open scoped Classical Matrix MatrixGroups

theorem largeImageAbove_bridge :
    _root_.SerreUniformityQuestion.Statement →
      SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) :=
  fun h => h.1

theorem statement_bridge :
    _root_.SerreUniformityQuestion.Statement →
      SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.Statement :=
  fun h => h

/-! ## Instantiated Headline Theorems -/

theorem verified_sl2_persists_over_solvable_extension
    (hSerre : _root_.SerreUniformityQuestion.Statement)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hNoCM : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p)
    (L : IntermediateField F (AlgebraicClosure F)) [IsGalois F L]
    [Group.IsSolvable (L ≃ₐ[F] L)] :
    ∃ e : (Fin 2 → ZMod p) →+
        SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.Points W,
      Function.Injective e ∧
      (∀ T : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.Points W,
        p • T = 0 → T ∈ e.range) ∧
      ∀ g : SL(2, ZMod p), ∃ σ ∈ L.fixingSubgroup,
        ∀ v, SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.arithmeticAction
          W σ (e v) = e (g.1 *ᵥ v) :=
  SolvableTorsionObstruction.sl2_persists_over_solvable_extension
    (largeImageAbove_bridge hSerre) F W hNoCM p hp hbound L

theorem verified_no_prime_torsion_over_solvable_extension
    (hSerre : _root_.SerreUniformityQuestion.Statement)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hNoCM : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p)
    (L : IntermediateField F (AlgebraicClosure F)) [IsGalois F L]
    [Group.IsSolvable (L ≃ₐ[F] L)]
    (T : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.Points W)
    (hT_tor : p • T = 0)
    (hT_fix : ∀ σ ∈ L.fixingSubgroup,
      SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.arithmeticAction W σ T = T) :
    T = 0 :=
  SolvableTorsionObstruction.no_prime_torsion_over_solvable_extension
    (largeImageAbove_bridge hSerre) F W hNoCM p hp hbound L T hT_tor hT_fix

theorem verified_no_prime_torsion_in_solvable_extension
    (hSerre : _root_.SerreUniformityQuestion.Statement)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hNoCM : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p)
    (L : IntermediateField F (AlgebraicClosure F)) [IsGalois F L]
    [Group.IsSolvable (L ≃ₐ[F] L)]
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    P = 0 :=
  SolvableTorsionObstruction.no_prime_torsion_in_solvable_extension
    (largeImageAbove_bridge hSerre) F W hNoCM p hp hbound L P hP

theorem verified_no_prime_torsion_maximal_solvable
    (hSerre : _root_.SerreUniformityQuestion.Statement)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hNoCM : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p)
    (P : (W.baseChange (SolvableTorsionObstruction.maximalSolvable F)).toAffine.Point)
    (hP : p • P = 0) :
    P = 0 :=
  SolvableTorsionObstruction.no_prime_torsion_maximal_solvable
    (largeImageAbove_bridge hSerre) F W hNoCM p hp hbound P hP

theorem verified_no_prime_isogeny_over_solvable_extension
    (hSerre : _root_.SerreUniformityQuestion.Statement)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hNoCM : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p)
    (L : IntermediateField F (AlgebraicClosure F)) [IsGalois F L]
    [Group.IsSolvable (L ≃ₐ[F] L)]
    (H : AddSubgroup (SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.Points W))
    (hH_tor : ∀ T ∈ H, p • T = 0) (hH_card : Nat.card H = p)
    (hH_inv : ∀ σ ∈ L.fixingSubgroup, ∀ T ∈ H,
      SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.arithmeticAction W σ T ∈ H) :
    False :=
  SolvableTorsionObstruction.no_prime_isogeny_over_solvable_extension
    (largeImageAbove_bridge hSerre) F W hNoCM p hp hbound L H hH_tor hH_card hH_inv

theorem verified_torsion_orbit_card_over_solvable_extension
    (hSerre : _root_.SerreUniformityQuestion.Statement)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hNoCM : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ 2 ^ 20 * Module.finrank ℚ F ^ 4 < p)
    (L : IntermediateField F (AlgebraicClosure F)) [IsGalois F L]
    [Group.IsSolvable (L ≃ₐ[F] L)]
    (T : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.Points W)
    (hT_tor : p • T = 0) (hT_ne : T ≠ 0) :
    Nat.card {P : SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.Points W |
      ∃ σ ∈ L.fixingSubgroup,
        SolvableTorsionObstruction.Alpoge.SerreUniformityQuestion.GaloisImages.arithmeticAction W σ T = P} =
      p ^ 2 - 1 :=
  SolvableTorsionObstruction.torsion_orbit_card_over_solvable_extension
    (largeImageAbove_bridge hSerre) F W hNoCM p hp hbound L T hT_tor hT_ne

end Bridge.SerreUniformityQuestion
