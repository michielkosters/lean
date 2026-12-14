import ComparatorChallenges.CurvePeriodSubspace
import ComparatorChallenges.ComplexLogarithms
import ComparatorChallenges.Schanuel
import ComparatorChallenges.HoffmanBasis
import TensorConsequences.MultiplicativeLittlewood
import TensorConsequences.LangWaldschmidt
import TensorConsequences.DirichletAndOddZetaDiophantine

/-!
# Bridge: `ComparatorChallenges.CurvePeriodSubspace` → `MultiplicativeLittlewood`, `LangWaldschmidt`, `DirichletAndOddZetaDiophantine`

Separated into a submodule of `Bridge` because `ComparatorChallenges.CurvePeriodSubspace`
and `ComparatorChallenges.CurvePeriodApproximation` both declare
`OAI.NumberTheory.Transcendence.CurvePeriods.{iteratedIntegral, curvePeriodField}` at the
same root paths. Built automatically as part of `lake build Bridge`.
-/

namespace Bridge.CurvePeriodSubspace

open TensorConsequences

private lemma iteratedIntegral_eq {A : Type} (c : ℝ → A → ℂ)
    (l : List (List (A × A))) (t : ℝ) :
    OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral c l t =
      MultiplicativeLittlewood.OAI.iteratedIntegral c l t := by
  induction l generalizing t with
  | nil => rfl
  | cons ω l ih =>
    simp only [OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral,
      MultiplicativeLittlewood.OAI.iteratedIntegral, ih]

theorem curvePeriodField_eq :
    OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField =
      MultiplicativeLittlewood.OAI.curvePeriodField := by
  unfold OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField
    MultiplicativeLittlewood.OAI.curvePeriodField
  simp_rw [iteratedIntegral_eq]

/-- Kernel-checked bridge from `ComparatorChallenges.CurvePeriodSubspace.integer_subspace`
to `TensorConsequences.MultiplicativeLittlewood.OAI.integer_subspace`. -/
theorem integerSubspace_bridge :
    MultiplicativeLittlewood.OAI.integer_subspace := by
  intro S d _ hd A B ha hb hA hB ε hε
  have hA' : ∀ i j, A i j ∈ OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField := by
    intro i j
    rw [curvePeriodField_eq]
    exact hA i j
  exact OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace
    S d hd A B ha hb hA' hB ε hε

/-- Kernel-checked bridge from `ComparatorChallenges.ComplexLogarithms.algebraicIndependent_pi_primeLogs`
to `TensorConsequences.MultiplicativeLittlewood.OAI.algebraicIndependent_pi_primeLogs`. -/
theorem algebraicIndependentPiPrimeLogs_bridge :
    MultiplicativeLittlewood.OAI.algebraicIndependent_pi_primeLogs :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs

/-- Kernel-checked bridge from `ComparatorChallenges.Schanuel.schanuel`
to `FormalConjecturesProofs.SchanuelConjecture`. -/
theorem schanuel_bridge : FormalConjecturesProofs.SchanuelConjecture :=
  OAI.NumberTheory.Transcendence.schanuel

/-- Kernel-checked bridge from `ComparatorChallenges.ComplexLogarithms.algebraicIndependent_logarithms`
to `TensorConsequences.DirichletLIndependence.OAI.algebraicIndependent_logarithms`. -/
theorem complexLogarithms_bridge :
    DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0} :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms.{0}

/-- Kernel-checked bridge from `ComparatorChallenges.HoffmanBasis.algebraicIndependent_pi_oddZeta`
to `FormalConjecturesProofs.AlgebraicIndependentPiOddZeta`. -/
theorem algebraicIndependentPiOddZeta_bridge :
    FormalConjecturesProofs.AlgebraicIndependentPiOddZeta :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

/-! ## Instantiated Headline Theorems -/

theorem verified_multiplicative_littlewood_pi_primeLogs
    {k : ℕ} (ps : Fin k → Nat.Primes) (hps : Function.Injective ps)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin k, MultiplicativeLittlewood.distZ ((q : ℝ) * Real.log ((ps j).val : ℝ)) :=
  MultiplicativeLittlewood.multiplicative_littlewood_pi_primeLogs
    integerSubspace_bridge algebraicIndependentPiPrimeLogs_bridge ps hps hε

theorem verified_s_unit_ridout_littlewood_pi_two_three
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ a b : ℕ, Q₀ ≤ 2 ^ a * 3 ^ b →
      ((2 ^ a * 3 ^ b : ℕ) : ℝ) ^ (-ε) <
        MultiplicativeLittlewood.distZ (((2 ^ a * 3 ^ b : ℕ) : ℝ) * Real.pi) :=
  MultiplicativeLittlewood.s_unit_ridout_littlewood_pi_two_three
    integerSubspace_bridge algebraicIndependentPiPrimeLogs_bridge hε

theorem verified_lang_waldschmidt_homogeneous
    {m : ℕ} (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_alg : ∀ j, IsAlgebraic ℚ (α j))
    (h_lin : LinearIndependent ℚ (fun j => Real.log (α j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin m → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) - 1) - ε) ≤ |∑ j : Fin m, (b j : ℝ) * Real.log (α j)| :=
  LangWaldschmidt.lang_waldschmidt_homogeneous
    integerSubspace_bridge α hα_pos hα_alg h_lin hε

theorem verified_lang_waldschmidt_inhomogeneous_pi
    {m : ℕ} (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_alg : ∀ j, IsAlgebraic ℚ (α j))
    (h_lin : LinearIndependent ℚ (Fin.cons (Complex.I * Real.pi)
      (fun j => (Real.log (α j) : ℂ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 2) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 1) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * Real.pi +
          ∑ j : Fin m, (b j.succ.succ : ℝ) * Real.log (α j)| :=
  LangWaldschmidt.lang_waldschmidt_inhomogeneous_pi
    integerSubspace_bridge schanuel_bridge α hα_pos hα_alg h_lin hε

theorem verified_dirichletL_multiplicative_littlewood
    {m : ℕ} (cs : Fin m → DirichletLIndependence.PrimitiveEvenChar)
    (hcs : Function.Injective cs) (hreal : ∀ j, ((cs j).χ.LFunction 1).im = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * ((cs j).χ.LFunction 1).re) :=
  DirichletAndOddZetaDiophantine.dirichletL_multiplicative_littlewood
    integerSubspace_bridge complexLogarithms_bridge cs hcs hreal hε

theorem verified_oddZeta_multiplicative_littlewood
    (h_zeta_cp : DirichletAndOddZetaDiophantine.OddZetaInCurvePeriodField)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * (riemannZeta (2 * j + 3)).re) :=
  DirichletAndOddZetaDiophantine.oddZeta_multiplicative_littlewood
    integerSubspace_bridge h_zeta_cp algebraicIndependentPiOddZeta_bridge m hε

end Bridge.CurvePeriodSubspace
