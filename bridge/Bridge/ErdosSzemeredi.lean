import AlpogeStatements.ErdosSzemeredi
import ComparatorChallenges.Schanuel
import ComparatorChallenges.HoffmanBasis
import TensorConsequences.ErdosSzemerediCharZero

/-!
# Bridge: `AlpogeStatements.ErdosSzemeredi` + `ComparatorChallenges.{Schanuel, HoffmanBasis}` → `ErdosSzemerediCharZero`

Verifies inside Lean 4's kernel that the verbatim `ErdosSzemeredi.Statement` from
`Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`, together with
`ComparatorChallenges.Schanuel.schanuel` and
`ComparatorChallenges.HoffmanBasis.algebraicIndependent_pi_oddZeta`, implies the
char-0 finitely generated and transcendental Erdős–Szemerédi theorems in
`TensorConsequences.ErdosSzemerediCharZero`.
-/

namespace Bridge.ErdosSzemeredi

open TensorConsequences Finset
open scoped Pointwise Classical

private lemma tower_eq (h x : ℕ) :
    _root_.ErdosSzemeredi.AbcStatement.tower h x =
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.AbcStatement.tower h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [_root_.ErdosSzemeredi.AbcStatement.tower,
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.AbcStatement.tower, ih]

private lemma sums_eq {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) :
    _root_.ErdosSzemeredi.Corollaries.SumProduct.sums h A =
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.sums h A := rfl

private lemma prods_eq {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) :
    _root_.ErdosSzemeredi.Corollaries.SumProduct.prods h A =
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.prods h A := rfl

/-- Kernel-checked bridge from `AlpogeStatements.ErdosSzemeredi.ThreeSets` to
`TensorConsequences.ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.ThreeSets`. -/
theorem threeSets_bridge :
    _root_.ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets →
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.ThreeSets := by
  intro hThree d n F _ _ hrank A B C N hA hB hC hA0 hC0 hAN hBN hCN hN
  dsimp only [ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.ThreeSets,
    ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets] at *
  rw [← tower_eq] at hN
  exact hThree d n F hrank A B C N hA hB hC hA0 hC0 hAN hBN hCN hN

/-- Kernel-checked bridge from `AlpogeStatements.ErdosSzemeredi.ManyTerms` to
`TensorConsequences.ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.ManyTerms`. -/
theorem manyTerms_bridge :
    _root_.ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms →
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.ManyTerms := by
  intro hMany h d n hh F _ _ hrank A hA
  have h1 := hMany h d n hh F hrank A hA
  change (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
    (_root_.ErdosSzemeredi.AbcStatement.tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) : ℝ) *
      max (#(_root_.ErdosSzemeredi.Corollaries.SumProduct.sums h A) : ℝ)
        (#(_root_.ErdosSzemeredi.Corollaries.SumProduct.prods h A) : ℝ) at h1
  rw [tower_eq, sums_eq, prods_eq] at h1
  exact h1

/-- Kernel-checked bridge from `AlpogeStatements.ErdosSzemeredi.Statement` to
`TensorConsequences.ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Statement`. -/
theorem statement_bridge :
    _root_.ErdosSzemeredi.Statement →
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Statement :=
  fun h => ⟨threeSets_bridge h.1, manyTerms_bridge h.2⟩

/-- Kernel-checked bridge from `ComparatorChallenges.Schanuel.schanuel` to
`FormalConjecturesProofs.SchanuelConjecture`. -/
theorem schanuel_bridge : FormalConjecturesProofs.SchanuelConjecture :=
  OAI.NumberTheory.Transcendence.schanuel

/-- Kernel-checked bridge from `ComparatorChallenges.HoffmanBasis.algebraicIndependent_pi_oddZeta`
to `FormalConjecturesProofs.AlgebraicIndependentPiOddZeta`. -/
theorem algebraicIndependentPiOddZeta_bridge :
    FormalConjecturesProofs.AlgebraicIndependentPiOddZeta :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

/-! ## Instantiated Headline Theorems -/

theorem verified_erdosSzemeredi_threeSets_fgCharZero
    (hES : _root_.ErdosSzemeredi.Statement)
    {K : Type*} [Field K] [CharZero K] {r d n : ℕ}
    (t : Fin r → K) (ht : AlgebraicIndependent ℚ t)
    [FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K]
    (hd : Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K ≤ d)
    (A B C : Finset K) (N : ℕ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hA0 : (0 : K) ∉ A) (hC0 : (0 : K) ∉ C)
    (hAN : #A ≤ N) (hBN : #B ≤ N) (hCN : #C ≤ N)
    (hN : ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9 (10 ^ 9 * (n + 1) ^ 2 + d) ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
      (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C) :=
  ErdosSzemerediCharZero.erdosSzemeredi_threeSets_fgCharZero
    (threeSets_bridge hES.1) t ht hd A B C N hA hB hC hA0 hC0 hAN hBN hCN hN

theorem verified_erdosSzemeredi_manyTerms_fgCharZero
    (hES : _root_.ErdosSzemeredi.Statement)
    {K : Type} [Field K] [CharZero K] {h r d n : ℕ} (hh : 2 ≤ h)
    (t : Fin r → K) (ht : AlgebraicIndependent ℚ t)
    [FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K]
    (hd : Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K ≤ d)
    (A : Finset K) (hA : A.Nonempty) :
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
      (ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9
        (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) : ℝ) *
        max (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.sums h A) : ℝ)
          (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.prods h A) : ℝ) :=
  ErdosSzemerediCharZero.erdosSzemeredi_manyTerms_fgCharZero
    (manyTerms_bridge hES.2) hh t ht hd A hA

theorem verified_erdosSzemeredi_rationalFunctionField
    (hES : _root_.ErdosSzemeredi.Statement) (r : ℕ) :
    let K := FractionRing (MvPolynomial (Fin r) ℚ)
    (∀ (n : ℕ) (A B C : Finset K) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N →
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9 (10 ^ 9 * (n + 1) ^ 2 + 1) ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)) ∧
    (∀ (h n : ℕ), 2 ≤ h → ∀ (A : Finset K), A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
        (ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9
          (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℝ) *
          max (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.sums h A) : ℝ)
            (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.prods h A) : ℝ)) :=
  ErdosSzemerediCharZero.erdosSzemeredi_rationalFunctionField (statement_bridge hES) r

theorem verified_erdosSzemeredi_exp_field
    (hES : _root_.ErdosSzemeredi.Statement)
    {m : ℕ} (β : Fin m → ℂ) (hβ_lin : LinearIndependent ℚ β)
    (hβ_alg : ∀ i, IsAlgebraic ℚ (β i)) :
    let K := IntermediateField.adjoin ℚ (Set.range (Complex.exp ∘ β))
    (∀ (n : ℕ) (A B C : Finset K) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N →
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9 (10 ^ 9 * (n + 1) ^ 2 + 1) ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)) ∧
    (∀ (h n : ℕ), 2 ≤ h → ∀ (A : Finset K), A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
        (ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9
          (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℝ) *
          max (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.sums h A) : ℝ)
            (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.prods h A) : ℝ)) :=
  ErdosSzemerediCharZero.erdosSzemeredi_exp_field
    (statement_bridge hES) schanuel_bridge β hβ_lin hβ_alg

theorem verified_erdosSzemeredi_pi_oddZeta_field
    (hES : _root_.ErdosSzemeredi.Statement) (m : ℕ) :
    let K := IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ)} ∪ Set.range (fun i : Fin m => riemannZeta (2 * (i : ℂ) + 3)))
    (∀ (n : ℕ) (A B C : Finset K) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N →
      ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9 (10 ^ 9 * (n + 1) ^ 2 + 1) ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)) ∧
    (∀ (h n : ℕ), 2 ≤ h → ∀ (A : Finset K), A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
        (ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.tower 9
          (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℝ) *
          max (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.sums h A) : ℝ)
            (#(ErdosSzemerediCharZero.Alpoge.ErdosSzemeredi.Corollaries.SumProduct.prods h A) : ℝ)) :=
  ErdosSzemerediCharZero.erdosSzemeredi_pi_oddZeta_field
    (statement_bridge hES) algebraicIndependentPiOddZeta_bridge m

end Bridge.ErdosSzemeredi
