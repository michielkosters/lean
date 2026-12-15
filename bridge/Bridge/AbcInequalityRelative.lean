import AlpogeStatements.AbcInequalityRelative
import TensorConsequences.UniformNumberFieldDiophantine

/-!
# Bridge: `AlpogeStatements.AbcInequalityRelative` → `UniformNumberFieldDiophantine`

Verifies inside Lean 4's kernel that the verbatim `AbcInequalityRelative.Statement` from
`Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92` implies
`TensorConsequences.UniformNumberFieldDiophantine.Alpoge.AllDegrees` (and
`Alpoge.Statement`), and instantiates all headline uniform effective Diophantine theorems
over totally real and arbitrary number fields.
-/

namespace Bridge.AbcInequalityRelative

open TensorConsequences
open NumberField

private lemma absoluteLogHeight_eq {F : Type} [Field F] [NumberField F] (x : F) :
    _root_.AbcInequalityRelative.AbcStatement.absoluteLogHeight x =
      UniformNumberFieldDiophantine.Alpoge.AbcStatement.absoluteLogHeight x := rfl

private lemma logarithmicRadical_eq {F : Type} [Field F] [NumberField F] (x : F) :
    _root_.AbcInequalityRelative.AbcStatement.logarithmicRadical x =
      UniformNumberFieldDiophantine.Alpoge.AbcStatement.logarithmicRadical x := rfl

/-- Kernel-checked bridge from `AlpogeStatements.AbcInequalityRelative.Statement` to
`TensorConsequences.UniformNumberFieldDiophantine.Alpoge.AllDegrees`. -/
theorem allDegrees_bridge :
    _root_.AbcInequalityRelative.Statement →
      UniformNumberFieldDiophantine.Alpoge.AllDegrees := by
  intro h
  refine ⟨?_, ?_⟩
  · intro t F _ _ x hx0 hx1
    simpa only [absoluteLogHeight_eq, logarithmicRadical_eq] using h.2.1 t F x hx0 hx1
  · intro t F _ _ x hx0 hx1
    simpa only [absoluteLogHeight_eq, logarithmicRadical_eq] using h.2.2 t F x hx0 hx1

/-- Kernel-checked bridge from `AlpogeStatements.AbcInequalityRelative.Statement` to
`TensorConsequences.UniformNumberFieldDiophantine.Alpoge.Statement`. -/
theorem statement_bridge :
    _root_.AbcInequalityRelative.Statement →
      UniformNumberFieldDiophantine.Alpoge.Statement := by
  intro h
  refine ⟨?_, allDegrees_bridge h⟩
  intro r n k F _ _ _ _ _ hr x hx0 hx1
  simpa only [absoluteLogHeight_eq, logarithmicRadical_eq] using
    h.1 r n k F hr x hx0 hx1

/-! ## Instantiated Headline Theorems -/

theorem verified_uniform_effective_flt_totallyReal
    (hABC : _root_.AbcInequalityRelative.Statement) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ E : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (n : ℕ), 3 ≤ n →
        ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n = z ^ n →
          (n : ℝ) ≤
            C₁ * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
              C₂ * (1 + Real.log (Module.finrank ℚ F)) ^ E :=
  UniformNumberFieldDiophantine.uniform_effective_flt_totallyReal (allDegrees_bridge hABC)

theorem verified_uniform_effective_rational_catalan_totallyReal
    (hABC : _root_.AbcInequalityRelative.Statement) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ E : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (p q : ℕ), 2 ≤ p → 2 ≤ q → (1 : ℝ) / p + 1 / q < 1 / 2 →
        ∀ u v : F, u ≠ 0 → u ≠ 1 → u ≠ -1 → v ≠ 0 → v ≠ 1 → v ≠ -1 →
          u ^ p + v ^ q = 1 →
            (max p q : ℝ) ≤
              C₁ * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
                C₂ * (1 + Real.log (Module.finrank ℚ F)) ^ E :=
  UniformNumberFieldDiophantine.uniform_effective_rational_catalan_totallyReal
    (allDegrees_bridge hABC)

theorem verified_uniform_effective_hall_allNumberFields
    (hABC : _root_.AbcInequalityRelative.Statement)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ E : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
        x ^ 3 ≠ y ^ 2 →
          UniformNumberFieldDiophantine.Alpoge.AbcStatement.absoluteLogHeight (x : F) ≤
            (5 + ε) * UniformNumberFieldDiophantine.Alpoge.AbcStatement.absoluteLogHeight
                ((x : F) ^ 3 - (y : F) ^ 2) +
              B * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F) +
                C * (1 + Real.log (Module.finrank ℚ F)) ^ E :=
  UniformNumberFieldDiophantine.uniform_effective_hall_allNumberFields
    (allDegrees_bridge hABC) hε

end Bridge.AbcInequalityRelative
