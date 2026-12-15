import AlpogeStatements.FourTermEquation
import TensorConsequences.EulerAndTaxicabFiniteness

/-!
# Bridge: `AlpogeStatements.FourTermEquation` → `EulerAndTaxicabFiniteness`

Verifies inside Lean 4's kernel that the verbatim `FourTermEquation.Statement` from
`Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92` implies
`Alpoge.FourTermEquation.Arithmetic.PlaneOctic.OffLines` in
`TensorConsequences.EulerAndTaxicabFiniteness`, and instantiates all headline Euler
four-term and `(N, 2, 2)` taxicab theorems.
-/

namespace Bridge.FourTermEquation

open TensorConsequences

theorem offLines_bridge :
    _root_.FourTermEquation.Statement →
      Alpoge.FourTermEquation.Arithmetic.PlaneOctic.OffLines :=
  fun h => h

theorem statement_bridge :
    _root_.FourTermEquation.Statement →
      Alpoge.FourTermEquation.Statement :=
  fun h => h

/-! ## Instantiated Headline Theorems -/

theorem verified_fourTerm_nonCyclotomic_simultaneous_finiteness
    (hFT : _root_.FourTermEquation.Statement)
    (F : Type) [Field F] [NumberField F]
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    ∃ N₀ : ℕ, ∃ H₀ : ℝ,
      (∀ (N : ℕ) (x : Fin 4 → F), 7 ≤ N → N ≠ 8 →
        ∑ i, c i * x i ^ N = 0 →
        (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) →
        (¬ ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j)) →
        N ≤ N₀ ∧ Height.logHeight x ≤ H₀) ∧
      {p : Projectivization F (Fin 4 → F) × ℕ |
        7 ≤ p.2 ∧ p.2 ≠ 8 ∧
        ∃ (x : Fin 4 → F) (hx : x ≠ 0),
          Projectivization.mk F x hx = p.1 ∧
          ∑ i, c i * x i ^ p.2 = 0 ∧
          (∀ i j, i ≠ j → c i * x i ^ p.2 + c j * x j ^ p.2 ≠ 0) ∧
          (¬ ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j))}.Finite :=
  EulerAndTaxicabFiniteness.fourTerm_nonCyclotomic_simultaneous_finiteness
    (offLines_bridge hFT) F c hc

theorem verified_euler_four_term_simultaneous_finiteness_totallyReal
    (hFT : _root_.FourTermEquation.Statement)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∃ H₀ : ℝ,
      (∀ (N : ℕ) (x : Fin 4 → F), 7 ≤ N → N ≠ 8 →
        x 0 ^ N + x 1 ^ N + x 2 ^ N = x 3 ^ N →
        x 0 ^ N + x 1 ^ N ≠ 0 → x 0 ^ N + x 2 ^ N ≠ 0 → x 1 ^ N + x 2 ^ N ≠ 0 →
        x 0 ^ N ≠ x 3 ^ N → x 1 ^ N ≠ x 3 ^ N → x 2 ^ N ≠ x 3 ^ N →
        N ≤ N₀ ∧ Height.logHeight x ≤ H₀) ∧
      {p : Projectivization F (Fin 4 → F) × ℕ |
        7 ≤ p.2 ∧ p.2 ≠ 8 ∧
        ∃ (x : Fin 4 → F) (hx : x ≠ 0),
          Projectivization.mk F x hx = p.1 ∧
          x 0 ^ p.2 + x 1 ^ p.2 + x 2 ^ p.2 = x 3 ^ p.2 ∧
          x 0 ^ p.2 + x 1 ^ p.2 ≠ 0 ∧ x 0 ^ p.2 + x 2 ^ p.2 ≠ 0 ∧ x 1 ^ p.2 + x 2 ^ p.2 ≠ 0 ∧
          x 0 ^ p.2 ≠ x 3 ^ p.2 ∧ x 1 ^ p.2 ≠ x 3 ^ p.2 ∧ x 2 ^ p.2 ≠ x 3 ^ p.2}.Finite :=
  EulerAndTaxicabFiniteness.euler_four_term_simultaneous_finiteness_totallyReal
    (offLines_bridge hFT) F

theorem verified_euler_four_term_asymptotic_nonexistence_totallyReal
    (hFT : _root_.FourTermEquation.Statement)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ x : Fin 4 → F,
      x 0 ^ N + x 1 ^ N + x 2 ^ N = x 3 ^ N →
      x 0 ^ N + x 1 ^ N ≠ 0 → x 0 ^ N + x 2 ^ N ≠ 0 → x 1 ^ N + x 2 ^ N ≠ 0 →
      x 0 ^ N ≠ x 3 ^ N → x 1 ^ N ≠ x 3 ^ N → x 2 ^ N ≠ x 3 ^ N → False :=
  EulerAndTaxicabFiniteness.euler_four_term_asymptotic_nonexistence_totallyReal
    (offLines_bridge hFT) F

theorem verified_euler_four_term_no_pos_rat_solutions
    (hFT : _root_.FourTermEquation.Statement)
    {N : ℕ} (hN : EulerAndTaxicabFiniteness.N_Euler_Q < N)
    (x : Fin 4 → ℚ) (hx : ∀ i, 0 < x i) :
    x 0 ^ N + x 1 ^ N + x 2 ^ N ≠ x 3 ^ N :=
  EulerAndTaxicabFiniteness.euler_four_term_no_pos_rat_solutions
    (offLines_bridge hFT) hN x hx

theorem verified_taxicab_simultaneous_finiteness_totallyReal
    (hFT : _root_.FourTermEquation.Statement)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∃ H₀ : ℝ,
      (∀ (N : ℕ) (x : Fin 4 → F), 7 ≤ N → N ≠ 8 →
        x 0 ^ N + x 1 ^ N = x 2 ^ N + x 3 ^ N →
        x 0 ^ N ≠ x 2 ^ N → x 0 ^ N ≠ x 3 ^ N → x 0 ^ N ≠ -x 1 ^ N →
        N ≤ N₀ ∧ Height.logHeight x ≤ H₀) ∧
      {p : Projectivization F (Fin 4 → F) × ℕ |
        7 ≤ p.2 ∧ p.2 ≠ 8 ∧
        ∃ (x : Fin 4 → F) (hx : x ≠ 0),
          Projectivization.mk F x hx = p.1 ∧
          x 0 ^ p.2 + x 1 ^ p.2 = x 2 ^ p.2 + x 3 ^ p.2 ∧
          x 0 ^ p.2 ≠ x 2 ^ p.2 ∧ x 0 ^ p.2 ≠ x 3 ^ p.2 ∧ x 0 ^ p.2 ≠ -x 1 ^ p.2}.Finite :=
  EulerAndTaxicabFiniteness.taxicab_simultaneous_finiteness_totallyReal
    (offLines_bridge hFT) F

theorem verified_taxicab_asymptotic_nonexistence_totallyReal
    (hFT : _root_.FourTermEquation.Statement)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ x : Fin 4 → F,
      x 0 ^ N + x 1 ^ N = x 2 ^ N + x 3 ^ N →
      x 0 ^ N ≠ x 2 ^ N → x 0 ^ N ≠ x 3 ^ N → x 0 ^ N ≠ -x 1 ^ N → False :=
  EulerAndTaxicabFiniteness.taxicab_asymptotic_nonexistence_totallyReal
    (offLines_bridge hFT) F

theorem verified_no_nth_power_taxicab_rat
    (hFT : _root_.FourTermEquation.Statement)
    {N : ℕ} (hN : EulerAndTaxicabFiniteness.N_tax_Q < N)
    {x y z w : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hsum : x ^ N + y ^ N = z ^ N + w ^ N) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) :=
  EulerAndTaxicabFiniteness.no_nth_power_taxicab_rat
    (offLines_bridge hFT) hN hx hy hz hw hsum

end Bridge.FourTermEquation
