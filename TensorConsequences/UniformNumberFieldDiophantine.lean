module

public import Mathlib

/-!
# Uniform Effective Diophantine Bounds over Number Fields

Conditional on `Alpoge.AllDegrees` (`project-02__AbcInequalityRelative.lean`), we establish
five main results over number fields with **zero exceptions**:

1. **Unconditional Totally Real Height Gap (`totallyReal_absoluteLogHeight_ge`)**:
   For every totally real number field `F` and every `α ∈ F \ {0, 1, -1}`,
   $$h(\alpha) \ge \frac{1}{4}\log\!\left(\frac{3\sqrt{3}}{2}\right) > 0.$$
2. **Radical of Powers Bound (`logarithmicRadical_pow_le`)**:
   For `x = u ^ p` and `1 - x = v ^ q` in any number field `F` with `p, q ≥ 1` and `u, v ≠ 0`,
   $$\mathrm{rad}(x) \le 2\,h(u) + 2\,h(v),$$
   together with the sharper algebraic-integer bound `∑_{v(a) < 1} \log N(v) / [F:ℚ] ≤ h(a)`.
3. **Uniform Effective Fermat's Last Theorem over ALL Totally Real Number Fields
   (`uniform_effective_flt_totallyReal`)**:
   There exist universal constants `C₁, C₂ > 0` and `E : ℕ` such that for **every** totally
   real number field `F`, **every** `n ≥ 3`, and **every** `x, y, z ∈ Fˣ` with `x^n + y^n = z^n`,
   $$n \le C_1 \frac{\log |D_F|}{[F:\mathbb{Q}]} + C_2 (1 + \log[F:\mathbb{Q}])^E.$$
   (No root-of-unity exceptions: in a totally real field `F`, `2^{1/n} ∉ F` for `n ≥ 3`, so
   `x/z, y/z ∉ {0, 1, -1}` automatically.)
4. **Uniform Effective Rational Catalan over ALL Totally Real Number Fields
   (`uniform_effective_rational_catalan_totallyReal`)**:
   There exist universal constants `C₁, C₂ > 0` and `E : ℕ` such that for **every** totally
   real number field `F`, every `p, q ≥ 2` with `1/p + 1/q < 1/2`, and all `u, v ∈ F \ {0, 1, -1}`
   with `u^p + v^q = 1`,
   $$\max(p, q) \le C_1 \frac{\log |D_F|}{[F:\mathbb{Q}]} + C_2 (1 + \log[F:\mathbb{Q}])^E.$$
5. **Uniform All-Degree Effective Hall's Conjecture over ALL Number Fields
   (`uniform_effective_hall_allNumberFields`)**:
   For every `ε > 0`, there exist universal constants `B_ε, C_ε > 0` and `E_ε : ℕ` such that for
   **every** number field `F` and all algebraic integers `x, y ∈ 𝓞 F` with `x^3 ≠ y^2`,
   $$h(x) \le (5 + \varepsilon)\,h(x^3 - y^2) + B_\varepsilon \frac{\log |D_F|}{[F:\mathbb{Q}]}
     + C_\varepsilon (1 + \log[F:\mathbb{Q}])^{E_\varepsilon}.$$
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.UniformNumberFieldDiophantine

/-! ## Verbatim `Alpoge` Interface (`project-02__AbcInequalityRelative.lean`) -/

namespace Alpoge

namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement

namespace Arithmetic.RelativeForm
open NumberField Module AbcStatement

def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

end Arithmetic.RelativeForm

namespace Arithmetic.FixedDegree
open AbcStatement NumberField

def AbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

end Arithmetic.FixedDegree

namespace Arithmetic.ConstantSlope
open NumberField Module

def AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.absoluteLogHeight x ≤ A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E

def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)

end Arithmetic.ConstantSlope

namespace Arithmetic.ConstantSlope

def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def SlopeOneExplicit : Prop :=
  SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end Arithmetic.ConstantSlope

def RelativeForm : Prop :=
  Arithmetic.FixedDegree.AbcRelativeFixedDegree

def AllDegrees : Prop :=
  Arithmetic.ConstantSlope.SlopeTwoExplicit ∧ Arithmetic.ConstantSlope.SlopeOneExplicit

def Statement : Prop :=
  RelativeForm ∧ AllDegrees

end Alpoge

/-! ## Elementary Height Helpers -/

section HeightHelpers

open NumberField Height IsDedekindDomain Module
open scoped NNReal
open Alpoge.AbcStatement

private lemma finrank_pos_real (F : Type) [Field F] [NumberField F] :
    (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)

private lemma log_abs_discr_div_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := by
  have hne : (discr F : ℤ) ≠ 0 := NumberField.discr_ne_zero F
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  exact div_nonneg (Real.log_nonneg h1) (finrank_pos_real F).le

private lemma one_le_one_add_log_finrank_pow (F : Type) [Field F] [NumberField F] (E : ℕ) :
    (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := by
  have h1 : (1 : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast (Module.finrank_pos : 1 ≤ finrank ℚ F)
  have hlog : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg h1
  exact one_le_pow₀ (by linarith)

lemma absoluteLogHeight_nonneg {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ absoluteLogHeight x := by
  unfold absoluteLogHeight
  exact div_nonneg (Height.zero_le_logHeight₁ x) (finrank_pos_real F).le

lemma absoluteLogHeight_zero {F : Type} [Field F] [NumberField F] :
    absoluteLogHeight (0 : F) = 0 := by
  simp [absoluteLogHeight]

lemma absoluteLogHeight_pow {F : Type} [Field F] [NumberField F] (x : F) (n : ℕ) :
    absoluteLogHeight (x ^ n) = n * absoluteLogHeight x := by
  simp only [absoluteLogHeight, Height.logHeight₁_pow, mul_div_assoc]

lemma absoluteLogHeight_inv {F : Type} [Field F] [NumberField F] (x : F) :
    absoluteLogHeight x⁻¹ = absoluteLogHeight x := by
  simp only [absoluteLogHeight, Height.logHeight₁_inv]

lemma absoluteLogHeight_neg {F : Type} [Field F] [NumberField F] (x : F) :
    absoluteLogHeight (-x) = absoluteLogHeight x := by
  simp only [absoluteLogHeight, Height.logHeight₁_neg]

lemma absoluteLogHeight_mul_le {F : Type} [Field F] [NumberField F] (x y : F) :
    absoluteLogHeight (x * y) ≤ absoluteLogHeight x + absoluteLogHeight y := by
  simp only [absoluteLogHeight, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (finrank_pos_real F).le

lemma absoluteLogHeight_sub_le {F : Type} [Field F] [NumberField F] (x y : F) :
    absoluteLogHeight (x - y) ≤ absoluteLogHeight x + absoluteLogHeight y + Real.log 2 := by
  have hd := finrank_pos_real F
  have hsub := Height.logHeight₁_sub_le x y
  rw [NumberField.totalWeight_eq_finrank] at hsub
  have hdiv : Height.logHeight₁ (x - y) / finrank ℚ F ≤
      (finrank ℚ F * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) / finrank ℚ F :=
    div_le_div_of_nonneg_right hsub hd.le
  calc
    absoluteLogHeight (x - y)
        = Height.logHeight₁ (x - y) / finrank ℚ F := rfl
    _ ≤ (finrank ℚ F * Real.log 2 + Height.logHeight₁ x + Height.logHeight₁ y) / finrank ℚ F := hdiv
    _ = absoluteLogHeight x + absoluteLogHeight y + Real.log 2 := by
        unfold absoluteLogHeight
        field_simp [hd.ne']
        ring

lemma absoluteLogHeight_one_sub_le {F : Type} [Field F] [NumberField F] (x : F) :
    absoluteLogHeight (1 - x) ≤ absoluteLogHeight x + Real.log 2 := by
  have h := absoluteLogHeight_sub_le (1 : F) x
  have h1 : absoluteLogHeight (1 : F) = 0 := by simp [absoluteLogHeight]
  linarith

end HeightHelpers

/-! ## Theorem 1: Unconditional Totally Real Height Gap -/

section TotallyRealHeightGap

open NumberField Height InfinitePlace Module
open Alpoge.AbcStatement

/-- Explicit positive height gap `(1 / 4) * Real.log (3 * Real.sqrt 3 / 2)` for totally real
number field elements outside `{0, 1, -1}`. -/
def totallyRealHeightGap : ℝ := (1 / 4 : ℝ) * Real.log (3 * Real.sqrt 3 / 2)

lemma totallyRealHeightGap_pos : 0 < totallyRealHeightGap := by
  have hsq : (2 : ℝ) < 3 * Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hgt : (1 : ℝ) < 3 * Real.sqrt 3 / 2 := by linarith
  exact mul_pos (by norm_num) (Real.log_pos hgt)

private lemma real_poly_height_gap_ineq (x : ℝ) :
    |x| * |x ^ 2 - 1| ≤ (2 / (3 * Real.sqrt 3)) * max |x| 1 ^ 4 := by
  have hsqrt : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_ineq : (|x| * |x ^ 2 - 1|) ^ 2 ≤ ((2 / (3 * Real.sqrt 3)) * max |x| 1 ^ 4) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs, mul_pow, div_pow, mul_pow, hsq3]
    by_cases hx : |x| ≤ 1
    · rw [max_eq_right hx]
      have hx2 : x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      have hfac : (4 : ℝ) - 27 * (x ^ 2 * (x ^ 2 - 1) ^ 2) =
          (1 - 3 * x ^ 2) ^ 2 * (4 - 3 * x ^ 2) := by ring
      have hnonneg : 0 ≤ (1 - 3 * x ^ 2) ^ 2 * (4 - 3 * x ^ 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    · push Not at hx
      rw [max_eq_left hx.le]
      have hx2 : 1 ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x]
      have habs8 : (|x| ^ 4) ^ 2 = (x ^ 2) ^ 4 := by
        calc
          (|x| ^ 4) ^ 2 = (|x| ^ 2) ^ 4 := by ring
          _ = (x ^ 2) ^ 4 := by rw [sq_abs]
      rw [habs8]
      have hfac : 4 * (x ^ 2) ^ 4 - 27 * (x ^ 2 * (x ^ 2 - 1) ^ 2) =
          x ^ 2 * (x ^ 2 - 3) ^ 2 * (4 * x ^ 2 - 3) := by ring
      have hnonneg : 0 ≤ x ^ 2 * (x ^ 2 - 3) ^ 2 * (4 * x ^ 2 - 3) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
      nlinarith
  have h_lhs : 0 ≤ |x| * |x ^ 2 - 1| := by positivity
  have h_rhs : 0 ≤ (2 / (3 * Real.sqrt 3)) * max |x| 1 ^ 4 := by positivity
  nlinarith [sq_nonneg (|x| * |x ^ 2 - 1| - (2 / (3 * Real.sqrt 3)) * max |x| 1 ^ 4)]

/-- **Theorem 1 (Unconditional Totally Real Height Gap):**
For every totally real number field `F` and every `α ∈ F` with `α ∉ {0, 1, -1}`,
`totallyRealHeightGap ≤ absoluteLogHeight α`, where
`totallyRealHeightGap = (1 / 4) * Real.log (3 * Real.sqrt 3 / 2) > 0`. -/
theorem totallyReal_absoluteLogHeight_ge {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {α : F} (h0 : α ≠ 0) (h1 : α ≠ 1) (hm1 : α ≠ -1) :
    totallyRealHeightGap ≤ absoluteLogHeight α := by
  let β : F := α * (α ^ 2 - 1)
  have hα2_ne : α ^ 2 - 1 ≠ 0 := by
    intro h
    have hsq : α ^ 2 = 1 := sub_eq_zero.mp h
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact h1 rfl
    · exact hm1 rfl
  have hβ : β ≠ 0 := mul_ne_zero h0 hα2_ne
  let c : ℝ := 2 / (3 * Real.sqrt 3)
  have hc_pos : 0 < c := by positivity
  have hprod_one : (∏ w : InfinitePlace F, w β ^ w.mult) * ∏ᶠ v : FinitePlace F, v β = 1 :=
    NumberField.prod_abs_eq_one hβ
  have h_inf_le (w : InfinitePlace F) : w β ^ w.mult ≤ c * max (w α) 1 ^ (4 * w.mult) := by
    have hmult : w.mult = 1 := NumberField.IsTotallyReal.mult_eq w
    have hw_real : w.IsReal := NumberField.IsTotallyReal.isReal w
    let φ : F →+* ℝ := InfinitePlace.embedding_of_isReal hw_real
    have hwα : w α = |φ α| := by
      rw [← InfinitePlace.norm_embedding_of_isReal hw_real α, Real.norm_eq_abs]
    have hwα2 : w (α ^ 2 - 1) = |(φ α) ^ 2 - 1| := by
      rw [← InfinitePlace.norm_embedding_of_isReal hw_real (α ^ 2 - 1), Real.norm_eq_abs,
        map_sub, map_pow, map_one]
    have hwβ : w β = w α * w (α ^ 2 - 1) := map_mul w α (α ^ 2 - 1)
    rw [hmult, pow_one, mul_one, hwβ, hwα, hwα2]
    exact real_poly_height_gap_ineq (φ α)
  have h_fin_le (v : FinitePlace F) : v β ≤ max (v α) 1 ^ 4 := by
    have hv1 : v (α ^ 2 - 1) ≤ max (v α) 1 ^ 2 := by
      have hna := FinitePlace.add_le v (α ^ 2) (-1)
      rw [show α ^ 2 + (-1) = α ^ 2 - 1 by ring, map_neg_eq_map, map_one, map_pow] at hna
      refine hna.trans (max_le ?_ ?_)
      · exact pow_le_pow_left₀ (apply_nonneg v α) (le_max_left _ _) 2
      · exact one_le_pow₀ (le_max_right _ _)
    have hv0 : v α ≤ max (v α) 1 := le_max_left _ _
    have hmul : v β = v α * v (α ^ 2 - 1) := map_mul v α (α ^ 2 - 1)
    rw [hmul]
    calc
      v α * v (α ^ 2 - 1) ≤ max (v α) 1 * max (v α) 1 ^ 2 :=
        mul_le_mul hv0 hv1 (apply_nonneg v _) (by positivity)
      _ = max (v α) 1 ^ 3 := by ring
      _ ≤ max (v α) 1 ^ 4 := by
        exact pow_le_pow_right₀ (le_max_right _ _) (by decide)
  have h_inf_prod : ∏ w : InfinitePlace F, w β ^ w.mult ≤
      (∏ w : InfinitePlace F, c) * (∏ w : InfinitePlace F, max (w α) 1 ^ w.mult) ^ 4 := by
    calc
      ∏ w : InfinitePlace F, w β ^ w.mult
          ≤ ∏ w : InfinitePlace F, c * max (w α) 1 ^ (4 * w.mult) := by
            refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w β) _)
              fun w _ => h_inf_le w
      _ = (∏ w : InfinitePlace F, c) * ∏ w : InfinitePlace F, (max (w α) 1 ^ w.mult) ^ 4 := by
            rw [Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun w _ => ?_
            rw [mul_comm 4 w.mult, pow_mul]
      _ = (∏ w : InfinitePlace F, c) * (∏ w : InfinitePlace F, max (w α) 1 ^ w.mult) ^ 4 := by
            rw [← Finset.prod_pow]
  have hsupp_beta : (fun v : FinitePlace F => v β).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hβ
  have hsupp_max : (fun v : FinitePlace F => max (v α) 1).HasFiniteMulSupport := by
    have heq : (fun v : FinitePlace F => max (v α) 1) =
        fun v => max (v α) (v (1 : F)) := by
      ext v; simp
    refine (FinitePlace.hasFiniteMulSupport h0).subset ?_
    intro v hv
    simp only [Function.mem_mulSupport, ne_eq] at hv ⊢
    intro hva
    apply hv
    rw [hva, max_self]
  have hsupp_max4 : (fun v : FinitePlace F => max (v α) 1 ^ 4).HasFiniteMulSupport := by
    refine hsupp_max.subset ?_
    intro v hv
    simp only [Function.mem_mulSupport, ne_eq] at hv ⊢
    intro hva
    apply hv
    rw [hva, one_pow]
  have h_fin_prod : (∏ᶠ v : FinitePlace F, v β) ≤ (∏ᶠ v : FinitePlace F, max (v α) 1) ^ 4 := by
    rw [finprod_pow hsupp_max]
    refine finprod_le_finprod₀ hsupp_beta (fun v => apply_nonneg v β) hsupp_max4 fun v => h_fin_le v
  have h_card : Fintype.card (InfinitePlace F) = finrank ℚ F := by
    have hsum := InfinitePlace.sum_mult_eq (K := F)
    have h1 : ∑ w : InfinitePlace F, w.mult = ∑ _w : InfinitePlace F, 1 := by
      refine Finset.sum_congr rfl fun w _ => NumberField.IsTotallyReal.mult_eq w
    rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    exact hsum
  have h_c_prod : (∏ _w : InfinitePlace F, c) = c ^ finrank ℚ F := by
    rw [Finset.prod_const, Finset.card_univ, h_card]
  have h_inf_pos : 0 ≤ ∏ w : InfinitePlace F, w β ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w β) _
  have h_fin_pos : 0 ≤ ∏ᶠ v : FinitePlace F, v β :=
    finprod_nonneg fun v => apply_nonneg v β
  have h_inf_max_pos : 0 ≤ (∏ w : InfinitePlace F, max (w α) 1 ^ w.mult) ^ 4 := by positivity
  have h_fin_max_pos : 0 ≤ (∏ᶠ v : FinitePlace F, max (v α) 1) ^ 4 := by positivity
  have h_mul_bound : (1 : ℝ) ≤ c ^ finrank ℚ F * mulHeight₁ α ^ 4 := by
    calc
      (1 : ℝ) = (∏ w : InfinitePlace F, w β ^ w.mult) * ∏ᶠ v : FinitePlace F, v β :=
          hprod_one.symm
      _ ≤ ((∏ w : InfinitePlace F, c) * (∏ w : InfinitePlace F, max (w α) 1 ^ w.mult) ^ 4) *
            (∏ᶠ v : FinitePlace F, max (v α) 1) ^ 4 := by
          exact mul_le_mul h_inf_prod h_fin_prod h_fin_pos (by positivity)
      _ = c ^ finrank ℚ F *
            ((∏ w : InfinitePlace F, max (w α) 1 ^ w.mult) * ∏ᶠ v : FinitePlace F, max (v α) 1) ^ 4 := by
          rw [h_c_prod]
          ring
      _ = c ^ finrank ℚ F * mulHeight₁ α ^ 4 := by
          rw [← NumberField.mulHeight₁_eq]
  have h_pow_le : (3 * Real.sqrt 3 / 2) ^ finrank ℚ F ≤ mulHeight₁ α ^ 4 := by
    have hc_inv : c⁻¹ = 3 * Real.sqrt 3 / 2 := by
      simp only [c, inv_div]
    rw [← hc_inv, inv_pow]
    have hcpow : 0 < c ^ finrank ℚ F := pow_pos hc_pos _
    rw [inv_le_iff_one_le_mul₀ hcpow]
    linarith
  have h_log_le : (finrank ℚ F : ℝ) * Real.log (3 * Real.sqrt 3 / 2) ≤ 4 * logHeight₁ α := by
    have h1 : (0 : ℝ) < (3 * Real.sqrt 3 / 2) ^ finrank ℚ F := by positivity
    have hlog := Real.log_le_log h1 h_pow_le
    rw [Real.log_pow, Real.log_pow, ← Height.logHeight₁_eq_log_mulHeight₁] at hlog
    simpa [Nat.cast_ofNat] using hlog
  have hd : (0 : ℝ) < finrank ℚ F := finrank_pos_real F
  unfold totallyRealHeightGap absoluteLogHeight
  rw [le_div_iff₀ hd]
  linarith

end TotallyRealHeightGap

/-! ## Theorem 2: Logarithmic Radical Bounds -/

section RadicalBounds

open NumberField Height IsDedekindDomain Module
open scoped NNReal
open Alpoge.AbcStatement

private lemma adicAbv_eq_one_iff_valuation_eq_one {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    HeightOneSpectrum.adicAbv F v x = 1 ↔ v.valuation F x = 1 := by
  rw [HeightOneSpectrum.adicAbv_def]
  have h := WithZeroMulInt.toNNReal_eq_one_iff (v.valuation F x)
    (HeightOneSpectrum.absNorm_ne_zero v) (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'
  constructor
  · intro hx
    exact h.mp (NNReal.coe_inj.mp hx)
  · intro hx
    exact congrArg ((↑) : ℝ≥0 → ℝ) (h.mpr hx)

private lemma finite_valuation_ne_one {F : Type} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  have hmul : (fun w : FinitePlace F => w x).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hx
  have hmul' : {v : HeightOneSpectrum (𝓞 F) |
      (FinitePlace.equivHeightOneSpectrum.symm v) x ≠ 1}.Finite := by
    refine (hmul.subset ?_).of_finite_image FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  refine hmul'.subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding, ne_eq, adicAbv_eq_one_iff_valuation_eq_one] at hv ⊢
  exact hv

private lemma absNorm_le_adicAbv_of_one_lt_valuation {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : 1 < v.valuation F x) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ HeightOneSpectrum.adicAbv F v x := by
  rw [HeightOneSpectrum.adicAbv_def]
  have hx0 : v.valuation F x ≠ 0 := (zero_lt_one.trans hx).ne'
  rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) hx0]
  have h1lt : 1 < WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F x) := by
    rw [← (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt,
      map_one] at hx
    exact hx
  rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) hx0] at h1lt
  have hlog : (1 : ℤ) ≤ WithZero.log (v.valuation F x) := by
    have he1 := HeightOneSpectrum.one_lt_absNorm_nnreal v
    by_contra! hlt
    have hle0 : WithZero.log (v.valuation F x) ≤ 0 := by omega
    have hpow : (Ideal.absNorm v.asIdeal : ℝ≥0) ^ WithZero.log (v.valuation F x) ≤ 1 := by
      calc
        (Ideal.absNorm v.asIdeal : ℝ≥0) ^ WithZero.log (v.valuation F x)
            ≤ (Ideal.absNorm v.asIdeal : ℝ≥0) ^ (0 : ℤ) := zpow_le_zpow_right₀ he1.le hle0
        _ = 1 := zpow_zero _
    exact h1lt.not_ge hpow
  have hle : (Ideal.absNorm v.asIdeal : ℝ≥0) ≤
      (Ideal.absNorm v.asIdeal : ℝ≥0) ^ WithZero.log (v.valuation F x) := by
    conv_lhs => rw [← zpow_one (Ideal.absNorm v.asIdeal : ℝ≥0)]
    exact zpow_le_zpow_right₀ (HeightOneSpectrum.one_lt_absNorm_nnreal v).le hlog
  exact_mod_cast hle

private lemma log_absNorm_nonneg {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

private lemma finsum_posLog_adicAbv_le_logHeight₁ {F : Type} [Field F] [NumberField F]
    (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), Real.posLog (HeightOneSpectrum.adicAbv F v x)) ≤
      Height.logHeight₁ x := by
  have h_eq : (∑ᶠ v : HeightOneSpectrum (𝓞 F), Real.posLog (HeightOneSpectrum.adicAbv F v x)) =
      ∑ᶠ w : FinitePlace F, Real.posLog (w x) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v => ?_
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  rw [h_eq, NumberField.logHeight₁_eq]
  have h_inf_nonneg : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w x) := by
    refine Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private lemma posLog_adicAbv_support_finite {F : Type} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) :
    (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.posLog (HeightOneSpectrum.adicAbv F v x)).support.Finite := by
  refine (finite_valuation_ne_one hx).subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hv ⊢
  intro h1
  apply hv
  rw [(adicAbv_eq_one_iff_valuation_eq_one v x).mpr h1, Real.posLog_one]

private lemma finsum_cond_eq_finsum_ite {α : Type*} (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    (∑ᶠ (v : α) (_ : P v), f v) = ∑ᶠ v : α, if P v then f v else 0 := by
  refine finsum_congr fun v => ?_
  by_cases hv : P v <;> simp [hv]

private lemma finsum_one_lt_valuation_log_absNorm_le {F : Type} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x),
      Real.log (Ideal.absNorm v.asIdeal)) ≤ Height.logHeight₁ x := by
  classical
  rw [finsum_cond_eq_finsum_ite]
  have hsupp₁ : (fun v : HeightOneSpectrum (𝓞 F) =>
      if 1 < v.valuation F x then Real.log (Ideal.absNorm v.asIdeal) else 0).support.Finite := by
    refine (finite_valuation_ne_one hx).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hv ⊢
    by_contra h1
    apply hv
    simp [h1]
  have hsupp₂ := posLog_adicAbv_support_finite hx
  have hle : ∀ v : HeightOneSpectrum (𝓞 F),
      (if 1 < v.valuation F x then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
        Real.posLog (HeightOneSpectrum.adicAbv F v x) := by
    intro v
    split_ifs with hv
    · have habs := absNorm_le_adicAbv_of_one_lt_valuation v hv
      have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
        exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).trans' zero_lt_one
      exact (Real.log_le_log hpos habs).trans (le_max_right 0 _)
    · exact Real.posLog_nonneg
  exact (finsum_le_finsum hsupp₁ hsupp₂ hle).trans (finsum_posLog_adicAbv_le_logHeight₁ x)

private lemma finsum_valuation_lt_one_log_absNorm_le {F : Type} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x < 1),
      Real.log (Ideal.absNorm v.asIdeal)) ≤ Height.logHeight₁ x := by
  classical
  have hinv_iff (v : HeightOneSpectrum (𝓞 F)) :
      v.valuation F x < 1 ↔ 1 < v.valuation F x⁻¹ := by
    have hv0 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
    rw [map_inv₀]
    exact one_lt_inv₀ hv0.bot_lt |>.symm
  have h_eq : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x < 1),
        Real.log (Ideal.absNorm v.asIdeal)) =
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x⁻¹),
        Real.log (Ideal.absNorm v.asIdeal)) := by
    rw [finsum_cond_eq_finsum_ite, finsum_cond_eq_finsum_ite]
    refine finsum_congr fun v => ?_
    have hv_iff := hinv_iff v
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (hv_iff.mp h1)).elim
    · exact (h1 (hv_iff.mpr h2)).elim
    · rfl
  rw [h_eq, ← Height.logHeight₁_inv x]
  exact finsum_one_lt_valuation_log_absNorm_le (inv_ne_zero hx)

private lemma finsum_valuation_ne_one_log_absNorm_le {F : Type} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal)) ≤ 2 * Height.logHeight₁ x := by
  classical
  rw [finsum_cond_eq_finsum_ite]
  have hsupp_ne : (fun v : HeightOneSpectrum (𝓞 F) =>
      if v.valuation F x ≠ 1 then Real.log (Ideal.absNorm v.asIdeal) else 0).support.Finite := by
    refine (finite_valuation_ne_one hx).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hv ⊢
    by_contra h1
    apply hv
    simp [h1]
  have hsupp_sum : (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.posLog (HeightOneSpectrum.adicAbv F v x) +
        Real.posLog (HeightOneSpectrum.adicAbv F v x⁻¹)).support.Finite :=
    (posLog_adicAbv_support_finite hx).union (posLog_adicAbv_support_finite (inv_ne_zero hx)) |>.subset
      fun v hv => by
        simp only [Function.mem_support, ne_eq, Set.mem_union] at hv ⊢
        by_contra h
        push Not at h
        apply hv
        rw [h.1, h.2, add_zero]
  have hle : ∀ v : HeightOneSpectrum (𝓞 F),
      (if v.valuation F x ≠ 1 then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
        Real.posLog (HeightOneSpectrum.adicAbv F v x) +
          Real.posLog (HeightOneSpectrum.adicAbv F v x⁻¹) := by
    intro v
    split_ifs with hv
    · rcases lt_or_gt_of_ne hv with hlt | hgt
      · have hinv : 1 < v.valuation F x⁻¹ := by
          have hv0 : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx
          rw [map_inv₀]
          exact one_lt_inv₀ hv0.bot_lt |>.mpr hlt
        have habs := absNorm_le_adicAbv_of_one_lt_valuation v hinv
        have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).trans' zero_lt_one
        have h1 : Real.log (Ideal.absNorm v.asIdeal) ≤
            Real.posLog (HeightOneSpectrum.adicAbv F v x⁻¹) :=
          (Real.log_le_log hpos habs).trans (le_max_right 0 _)
        linarith [Real.posLog_nonneg (x := HeightOneSpectrum.adicAbv F v x)]
      · have habs := absNorm_le_adicAbv_of_one_lt_valuation v hgt
        have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).trans' zero_lt_one
        have h1 : Real.log (Ideal.absNorm v.asIdeal) ≤
            Real.posLog (HeightOneSpectrum.adicAbv F v x) :=
          (Real.log_le_log hpos habs).trans (le_max_right 0 _)
        linarith [Real.posLog_nonneg (x := HeightOneSpectrum.adicAbv F v x⁻¹)]
    · exact add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  calc
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
        if v.valuation F x ≠ 1 then Real.log (Ideal.absNorm v.asIdeal) else 0)
        ≤ ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            (Real.posLog (HeightOneSpectrum.adicAbv F v x) +
              Real.posLog (HeightOneSpectrum.adicAbv F v x⁻¹)) :=
          finsum_le_finsum hsupp_ne hsupp_sum hle
    _ = (∑ᶠ v : HeightOneSpectrum (𝓞 F), Real.posLog (HeightOneSpectrum.adicAbv F v x)) +
          (∑ᶠ v : HeightOneSpectrum (𝓞 F), Real.posLog (HeightOneSpectrum.adicAbv F v x⁻¹)) :=
        finsum_add_distrib (posLog_adicAbv_support_finite hx)
          (posLog_adicAbv_support_finite (inv_ne_zero hx))
    _ ≤ Height.logHeight₁ x + Height.logHeight₁ x⁻¹ :=
        add_le_add (finsum_posLog_adicAbv_le_logHeight₁ x)
          (finsum_posLog_adicAbv_le_logHeight₁ x⁻¹)
    _ = 2 * Height.logHeight₁ x := by rw [Height.logHeight₁_inv, two_mul]

private lemma valuation_pow_eq_one_iff {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (u : F) {p : ℕ} (hp : 0 < p) :
    v.valuation F (u ^ p) = 1 ↔ v.valuation F u = 1 := by
  have hmono := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [map_pow, ← hmono.injective.eq_iff, ← hmono.injective.eq_iff, map_pow, map_one]
  exact pow_eq_one_iff_of_nonneg (NNReal.coe_nonneg _ |>.trans' le_rfl) hp.ne'

private lemma valuation_le_one_of_int {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    v.valuation F (a : F) ≤ 1 := by
  have hnorm : HeightOneSpectrum.adicAbv F v (a : F) ≤ 1 :=
    v.adicAbv_coe_le_one (HeightOneSpectrum.one_lt_absNorm_nnreal v) a
  have hmono := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hmono.le_iff_le, map_one]
  exact NNReal.coe_le_coe.mp hnorm

/-- **Theorem 2 (Radical of Powers Bound):**
If `x = u ^ p` and `1 - x = v ^ q` in a number field `F` with `p, q ≥ 1` and `u, v ≠ 0`, then
`logarithmicRadical x ≤ 2 * absoluteLogHeight u + 2 * absoluteLogHeight v`. -/
theorem logarithmicRadical_pow_le {F : Type} [Field F] [NumberField F]
    {x u v : F} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hu : u ≠ 0) (hv : v ≠ 0) (hx : x = u ^ p) (h1x : 1 - x = v ^ q) :
    logarithmicRadical x ≤ 2 * absoluteLogHeight u + 2 * absoluteLogHeight v := by
  classical
  have hx1 : x - 1 = -(v ^ q) := by rw [← h1x]; ring
  have hcond (w : HeightOneSpectrum (𝓞 F)) :
      (w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1) ↔
        (w.valuation F u ≠ 1 ∨ w.valuation F v ≠ 1) := by
    nth_rw 1 [hx]
    rw [hx1, Valuation.map_neg, ne_eq, ne_eq,
      valuation_pow_eq_one_iff w u hp, valuation_pow_eq_one_iff w v hq]
  have h_sum_le :
      (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm w.asIdeal)) ≤
      (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : w.valuation F u ≠ 1),
        Real.log (Ideal.absNorm w.asIdeal)) +
      (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : w.valuation F v ≠ 1),
        Real.log (Ideal.absNorm w.asIdeal)) := by
    rw [finsum_cond_eq_finsum_ite, finsum_cond_eq_finsum_ite, finsum_cond_eq_finsum_ite]
    have hsupp_u : (fun w : HeightOneSpectrum (𝓞 F) =>
        if w.valuation F u ≠ 1 then Real.log (Ideal.absNorm w.asIdeal) else 0).support.Finite := by
      refine (finite_valuation_ne_one hu).subset fun w hw => ?_
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hw ⊢
      by_contra h1
      apply hw
      simp [h1]
    have hsupp_v : (fun w : HeightOneSpectrum (𝓞 F) =>
        if w.valuation F v ≠ 1 then Real.log (Ideal.absNorm w.asIdeal) else 0).support.Finite := by
      refine (finite_valuation_ne_one hv).subset fun w hw => ?_
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hw ⊢
      by_contra h1
      apply hw
      simp [h1]
    have hsupp_uv : (fun w : HeightOneSpectrum (𝓞 F) =>
        if w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1
        then Real.log (Ideal.absNorm w.asIdeal) else 0).support.Finite := by
      refine ((finite_valuation_ne_one hu).union (finite_valuation_ne_one hv)).subset fun w hw => ?_
      simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_ofPred_eq] at hw ⊢
      by_contra h1
      push Not at h1
      have hcond' := (hcond w).not.mpr (by tauto)
      apply hw
      simp [hcond']
    have hsupp_add : (fun w : HeightOneSpectrum (𝓞 F) =>
        (if w.valuation F u ≠ 1 then Real.log (Ideal.absNorm w.asIdeal) else 0) +
        (if w.valuation F v ≠ 1 then Real.log (Ideal.absNorm w.asIdeal) else 0)).support.Finite :=
      (hsupp_u.union hsupp_v).subset fun w hw => by
        simp only [Function.mem_support, ne_eq, Set.mem_union] at hw ⊢
        by_contra h
        push Not at h
        apply hw
        rw [h.1, h.2, add_zero]
    rw [← finsum_add_distrib hsupp_u hsupp_v]
    refine finsum_le_finsum hsupp_uv hsupp_add fun w => ?_
    have hpos := log_absNorm_nonneg w
    have hw_iff := hcond w
    split_ifs with h1 h2 h3
    all_goals first | linarith | (exfalso; tauto)
  have hd := finrank_pos_real F
  unfold logarithmicRadical absoluteLogHeight
  rw [div_le_iff₀ hd]
  have hu_le := finsum_valuation_ne_one_log_absNorm_le hu
  have hv_le := finsum_valuation_ne_one_log_absNorm_le hv
  calc
    (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : w.valuation F x ≠ 1 ∨ w.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm w.asIdeal))
        ≤ 2 * Height.logHeight₁ u + 2 * Height.logHeight₁ v := h_sum_le.trans (add_le_add hu_le hv_le)
    _ = (2 * (Height.logHeight₁ u / finrank ℚ F) +
          2 * (Height.logHeight₁ v / finrank ℚ F)) * finrank ℚ F := by
        field_simp [hd.ne']

end RadicalBounds

/-! ## Theorem 4: Uniform Effective Rational Catalan over ALL Totally Real Number Fields -/

section UniformRationalCatalan

open NumberField Height Module
open Alpoge Alpoge.AbcStatement Alpoge.Arithmetic.ConstantSlope

private lemma catalan_exponents_le_ten_twentyone {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : (1 : ℝ) / p + 1 / q < 1 / 2) :
    3 ≤ p ∧ 3 ≤ q ∧ (1 : ℝ) / p + 1 / q ≤ 10 / 21 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hq_pos : (0 : ℝ) < q := by positivity
  have hmul : 2 * (p + q) < p * q := by
    have h1 : (2 * ((p : ℝ) + q)) / (2 * p * q) < ((p : ℝ) * q) / (2 * p * q) := by
      have heq1 : (1 : ℝ) / p + 1 / q = (2 * ((p : ℝ) + q)) / (2 * p * q) := by
        field_simp
        ring
      have heq2 : (1 : ℝ) / 2 = ((p : ℝ) * q) / (2 * p * q) := by
        field_simp
      linarith
    have h2 : (2 * ((p : ℝ) + q)) < (p : ℝ) * q := (div_lt_div_iff_of_pos_right (by positivity)).mp h1
    exact_mod_cast h2
  have hp3 : 3 ≤ p := by
    by_contra hp2
    have : p = 2 := by omega
    subst this
    omega
  have hq3 : 3 ≤ q := by
    by_contra hq2
    have : q = 2 := by omega
    subst this
    omega
  have h21 : 21 * (p + q) ≤ 10 * p * q := by
    rcases (show p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with rfl | rfl | hp5
    · omega
    · omega
    · rcases (show q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with rfl | rfl | hq5
      · omega
      · omega
      · nlinarith
  refine ⟨hp3, hq3, ?_⟩
  have h21r : (21 : ℝ) * ((p : ℝ) + q) ≤ 10 * p * q := by exact_mod_cast h21
  have hdiv : ((p : ℝ) + q) / (p * q) ≤ 10 / 21 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc
    (1 : ℝ) / p + 1 / q = ((p : ℝ) + q) / (p * q) := by field_simp; ring
    _ ≤ 10 / 21 := hdiv

private noncomputable def slopeOneB (t : ℕ) : ℕ := 2 ^ (2 ^ 13 * (t + 2))
private noncomputable def slopeOneC (t : ℕ) : ℕ := 2 ^ 2 ^ (2 ^ 16 * (t + 2))
private noncomputable def slopeOneE (t : ℕ) : ℕ := 2 ^ (2 ^ 13 * (t + 2))

private lemma slopeOneB_pos (t : ℕ) : 0 < slopeOneB t := pow_pos (by decide) _
private lemma slopeOneC_pos (t : ℕ) : 0 < slopeOneC t := pow_pos (by decide) _

/-- **Theorem 4 (Uniform Effective Rational Catalan over ALL Totally Real Number Fields):**
Assuming `Alpoge.AllDegrees`, there exist universal constants `C₁, C₂ > 0` and `E : ℕ` such that
for every totally real number field `F`, all `p, q ≥ 2` with `1 / p + 1 / q < 1 / 2`, and all
`u, v ∈ F \ {0, 1, -1}` satisfying `u ^ p + v ^ q = 1`,
`max p q ≤ C₁ * (log |discr F| / [F:ℚ]) + C₂ * (1 + log [F:ℚ]) ^ E`. -/
theorem uniform_effective_rational_catalan_totallyReal (hABC : Alpoge.AllDegrees) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ E : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (p q : ℕ), 2 ≤ p → 2 ≤ q → (1 : ℝ) / p + 1 / q < 1 / 2 →
        ∀ u v : F, u ≠ 0 → u ≠ 1 → u ≠ -1 → v ≠ 0 → v ≠ 1 → v ≠ -1 →
          u ^ p + v ^ q = 1 →
            (max p q : ℝ) ≤
              C₁ * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F) +
                C₂ * (1 + Real.log (finrank ℚ F)) ^ E := by
  let t : ℕ := 40
  let B₀ : ℕ := slopeOneB t
  let C₀ : ℕ := slopeOneC t
  let E₀ : ℕ := slopeOneE t
  let c₀ : ℝ := totallyRealHeightGap
  have hc₀ : 0 < c₀ := totallyRealHeightGap_pos
  let C₁ : ℝ := 41 * (B₀ : ℝ) / c₀
  let C₂ : ℝ := (41 * (C₀ : ℝ) + 29 * Real.log 2) / c₀
  have hB₀_pos : (0 : ℝ) < B₀ := Nat.cast_pos.mpr (slopeOneB_pos t)
  have hC₀_pos : (0 : ℝ) < C₀ := Nat.cast_pos.mpr (slopeOneC_pos t)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₁, C₂, by positivity, by positivity, E₀, ?_⟩
  intro F _ _ _ p q hp2 hq2 hpq u v hu0 hu1 hum1 hv0 hv1 hvm1 huv
  obtain ⟨hp3, hq3, hpq_le⟩ := catalan_exponents_le_ten_twentyone hp2 hq2 hpq
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hp_real : (0 : ℝ) < p := by positivity
  have hq_real : (0 : ℝ) < q := by positivity
  let x : F := u ^ p
  have hx0 : x ≠ 0 := pow_ne_zero p hu0
  have h1x : 1 - x = v ^ q := by rw [← huv]; ring
  have hx1 : x ≠ 1 := by
    intro h
    have hvq0 : v ^ q = 0 := by rw [← h1x, h, sub_self]
    exact hv0 (eq_zero_of_pow_eq_zero hvq0)
  have habc : absoluteLogHeight x ≤
      (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x +
        (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (C₀ : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E₀ :=
    hABC.2 t F x hx0 hx1
  have hslope : (1 : ℝ) + 1 / ((t : ℝ) + 1) = 42 / 41 := by
    simp only [t]
    norm_num
  have habc' : absoluteLogHeight x ≤
      (42 / 41 : ℝ) * logarithmicRadical x +
        (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (C₀ : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
    simpa only [hslope] using habc
  have hrad : logarithmicRadical x ≤ 2 * absoluteLogHeight u + 2 * absoluteLogHeight v :=
    logarithmicRadical_pow_le hp_pos hq_pos hu0 hv0 rfl h1x
  have hpx : absoluteLogHeight x = p * absoluteLogHeight u := by
    simp [x, absoluteLogHeight_pow]
  have hqv : q * absoluteLogHeight v = absoluteLogHeight (1 - x) := by
    rw [h1x, absoluteLogHeight_pow]
  have h1x_le : absoluteLogHeight (1 - x) ≤ absoluteLogHeight x + Real.log 2 :=
    absoluteLogHeight_one_sub_le x
  have hu_eq : absoluteLogHeight u = absoluteLogHeight x / p := by
    rw [hpx, mul_div_cancel_left₀ _ hp_real.ne']
  have hv_le : absoluteLogHeight v ≤ (absoluteLogHeight x + Real.log 2) / q := by
    rw [le_div_iff₀ hq_real, mul_comm, hqv]
    exact h1x_le
  have hrad2 : logarithmicRadical x ≤
      2 * ((1 : ℝ) / p + 1 / q) * absoluteLogHeight x + 2 * Real.log 2 / q := by
    calc
      logarithmicRadical x
          ≤ 2 * (absoluteLogHeight x / p) + 2 * ((absoluteLogHeight x + Real.log 2) / q) := by
            linarith
      _ = 2 * ((1 : ℝ) / p + 1 / q) * absoluteLogHeight x + 2 * Real.log 2 / q := by ring
  have hq3_real : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  have h2q : 2 * Real.log 2 / (q : ℝ) ≤ 2 * Real.log 2 / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hq3_real
  have hrad3 : logarithmicRadical x ≤ (20 / 21 : ℝ) * absoluteLogHeight x + 2 * Real.log 2 / 3 := by
    have hcoeff : 2 * ((1 : ℝ) / p + 1 / q) ≤ 20 / 21 := by linarith
    have hx_nn := absoluteLogHeight_nonneg x
    nlinarith
  have hx_bound : absoluteLogHeight x ≤
      28 * Real.log 2 +
        41 * (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
          41 * (C₀ : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
    linarith
  have hu_gap : c₀ ≤ absoluteLogHeight u := totallyReal_absoluteLogHeight_ge hu0 hu1 hum1
  have hv_gap : c₀ ≤ absoluteLogHeight v := totallyReal_absoluteLogHeight_ge hv0 hv1 hvm1
  have hp_c₀ : (p : ℝ) * c₀ ≤ absoluteLogHeight x := by
    rw [hpx]
    exact mul_le_mul_of_nonneg_left hu_gap hp_real.le
  have hq_c₀ : (q : ℝ) * c₀ ≤ absoluteLogHeight x + Real.log 2 := by
    have hq1 : (q : ℝ) * c₀ ≤ absoluteLogHeight (1 - x) := by
      rw [← hqv]
      exact mul_le_mul_of_nonneg_left hv_gap hq_real.le
    linarith
  have h1log : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E₀ :=
    one_le_one_add_log_finrank_pow F E₀
  have hmax_c₀ : (max p q : ℝ) * c₀ ≤
      41 * (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
        (41 * (C₀ : ℝ) + 29 * Real.log 2) * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
    have hboth : max (p : ℝ) (q : ℝ) * c₀ ≤ absoluteLogHeight x + Real.log 2 := by
      rw [max_mul_of_nonneg _ _ hc₀.le]
      exact max_le (by linarith) hq_c₀
    nlinarith
  calc
    (max p q : ℝ)
        = ((max p q : ℝ) * c₀) / c₀ := (mul_div_cancel_right₀ _ hc₀.ne').symm
    _ ≤ (41 * (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (41 * (C₀ : ℝ) + 29 * Real.log 2) * (1 + Real.log (finrank ℚ F)) ^ E₀) / c₀ :=
        div_le_div_of_nonneg_right hmax_c₀ hc₀.le
    _ = C₁ * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
          C₂ * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
        simp only [C₁, C₂]
        ring

end UniformRationalCatalan

/-! ## Theorem 3: Uniform Effective Fermat's Last Theorem over ALL Totally Real Number Fields -/

section UniformTotallyRealFLT

open NumberField Module

private lemma not_pow_eq_two_of_isTotallyReal {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {v : F} {n : ℕ} (hn : 3 ≤ n) :
    v ^ n ≠ 2 := by
  intro hvn
  let fZ : Polynomial ℤ := Polynomial.X ^ n - Polynomial.C 2
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hn_pos : 0 < n := by omega
  have hfZ_monic : fZ.Monic := Polynomial.monic_X_pow_sub_C 2 hn_pos.ne'
  have hfZ_deg : fZ.natDegree = n := Polynomial.natDegree_X_pow_sub_C (n := n) (a := (2 : ℤ))
  have hfZ_irr : Irreducible fZ := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hfZ_monic.isPrimitive
    · rw [hfZ_monic.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro k hk
      rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg] at hk
      have hk_lt : k < n := Nat.cast_lt.mp hk
      simp only [fZ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      rcases eq_or_ne k 0 with rfl | hk0
      · have hne : (0 : ℕ) ≠ n := hn_pos.ne'.symm
        simp only [hne, ↓reduceIte, zero_sub]
        exact P.neg_mem (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
      · have hne : k ≠ n := hk_lt.ne
        simp only [hne, hk0, ↓reduceIte, sub_zero]
        exact P.zero_mem
    · rw [Polynomial.degree_eq_natDegree hfZ_monic.ne_zero, hfZ_deg]
      exact_mod_cast hn_pos
    · have h0 : fZ.coeff 0 = -2 := by
        simp [fZ, hn_pos.ne'.symm]
      rw [h0, show P ^ 2 = Ideal.span {(4 : ℤ)} by
        simp [P, Ideal.span_singleton_pow]]
      rw [Ideal.mem_span_singleton]
      decide
  have hfQ_irr : Irreducible (Polynomial.map (Int.castRingHom ℚ) fZ) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfZ_monic.isPrimitive).mp
      hfZ_irr
  have hfQ_eq : Polynomial.map (Int.castRingHom ℚ) fZ = Polynomial.X ^ n - Polynomial.C (2 : ℚ) := by
    dsimp [fZ]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  rw [hfQ_eq] at hfQ_irr
  have hfQ_monic : (Polynomial.X ^ n - Polynomial.C (2 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C 2 hn_pos.ne'
  have hv_root : Polynomial.aeval v (Polynomial.X ^ n - Polynomial.C (2 : ℚ)) = 0 := by
    simp [hvn]
  have hmin : minpoly ℚ v = Polynomial.X ^ n - Polynomial.C (2 : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hfQ_irr hv_root hfQ_monic).symm
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / n)
  let θ : ℝ := 2 * Real.pi / n
  let ζ : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hζ_pow : ζ ^ n = 2 := by
    have hr_pow : r ^ n = 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      calc
        r ^ n = ((2 : ℝ) ^ ((1 : ℝ) / n)) ^ (n : ℝ) := (Real.rpow_natCast r n).symm
        _ = (2 : ℝ) ^ (((1 : ℝ) / n) * n) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (1 : ℝ) := by rw [one_div_mul_cancel hn0]
        _ = 2 := Real.rpow_one 2
    have hexp_pow : Complex.exp (θ * Complex.I) ^ n = 1 := by
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      calc
        Complex.exp (θ * Complex.I) ^ n
            = Complex.exp (n * (θ * Complex.I)) := (Complex.exp_nat_mul _ n).symm
        _ = Complex.exp (2 * Real.pi * Complex.I) := by
            congr 1
            simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
              Complex.ofReal_natCast]
            field_simp [hn0]
        _ = 1 := Complex.exp_two_pi_mul_I
    calc
      ζ ^ n = (r : ℂ) ^ n * Complex.exp (θ * Complex.I) ^ n := mul_pow _ _ n
      _ = ((r ^ n : ℝ) : ℂ) * 1 := by rw [hexp_pow, Complex.ofReal_pow]
      _ = (2 : ℂ) := by rw [hr_pow, mul_one, Complex.ofReal_ofNat]
  have hζ_root : Polynomial.aeval ζ (minpoly ℚ v) = 0 := by
    rw [hmin]
    simp [hζ_pow]
  have hζ_eval : (minpoly ℚ v).eval₂ (Algebra.ofId ℚ ℂ) ζ = 0 := by
    simpa [Polynomial.aeval_def] using hζ_root
  have hv_int : IsIntegral ℚ v := Algebra.IsIntegral.isIntegral v
  let ψ₀ : AdjoinRoot (minpoly ℚ v) →ₐ[ℚ] ℂ :=
    AdjoinRoot.liftAlgHom (minpoly ℚ v) (Algebra.ofId ℚ ℂ) ζ hζ_eval
  let ψ : IntermediateField.adjoin ℚ ({v} : Set F) →ₐ[ℚ] ℂ :=
    ψ₀.comp (IntermediateField.adjoinRootEquivAdjoin ℚ hv_int).symm.toAlgHom
  have hψ_gen : ψ (IntermediateField.AdjoinSimple.gen ℚ v) = ζ := by
    change ψ₀ ((IntermediateField.adjoinRootEquivAdjoin ℚ hv_int).symm
      (IntermediateField.AdjoinSimple.gen ℚ v)) = ζ
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen]
    dsimp [ψ₀]
    rw [AdjoinRoot.liftAlgHom_root]
  let _ : Algebra (IntermediateField.adjoin ℚ ({v} : Set F)) ℂ := ψ.toRingHom.toAlgebra
  have _ : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ ({v} : Set F)) F :=
    Algebra.IsAlgebraic.tower_top (IntermediateField.adjoin ℚ ({v} : Set F)) (K := ℚ)
  let φ : F →ₐ[IntermediateField.adjoin ℚ ({v} : Set F)] ℂ := IsAlgClosed.lift
  have hφv : φ v = ζ := by
    calc
      φ v = φ (algebraMap (IntermediateField.adjoin ℚ ({v} : Set F)) F
              (IntermediateField.AdjoinSimple.gen ℚ v)) := rfl
      _ = algebraMap (IntermediateField.adjoin ℚ ({v} : Set F)) ℂ
              (IntermediateField.AdjoinSimple.gen ℚ v) := φ.commutes _
      _ = ψ (IntermediateField.AdjoinSimple.gen ℚ v) := rfl
      _ = ζ := hψ_gen
  have hreal : ComplexEmbedding.IsReal φ.toRingHom :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φ.toRingHom
  have him0 : (φ v).im = 0 := by
    have hstar : star (φ v) = φ v :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) v
    simpa [Complex.star_def, Complex.conj_eq_iff_im] using hstar
  have hζ_im : ζ.im = r * Real.sin θ := by
    simp only [ζ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hθ_pos : 0 < θ := by
    have : (0 : ℝ) < n := by positivity
    exact div_pos (mul_pos two_pos Real.pi_pos) this
  have hθ_lt : θ < Real.pi := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hζ_im_pos : 0 < ζ.im := by
    rw [hζ_im]
    exact mul_pos hr_pos hsin_pos
  rw [hφv] at him0
  linarith

/-- **Theorem 3 (Uniform Effective Fermat's Last Theorem over ALL Totally Real Number Fields):**
Assuming `Alpoge.AllDegrees`, there exist universal constants `C₁, C₂ > 0` and `E : ℕ` such that
for **every** totally real number field `F`, **every** `n ≥ 3`, and **every** `x, y, z ∈ Fˣ`
with `x ^ n + y ^ n = z ^ n`,
`n ≤ C₁ * (log |discr F| / [F:ℚ]) + C₂ * (1 + log [F:ℚ]) ^ E`.
(Zero root-of-unity exceptions!) -/
theorem uniform_effective_flt_totallyReal (hABC : Alpoge.AllDegrees) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ E : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (n : ℕ), 3 ≤ n →
        ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n = z ^ n →
          (n : ℝ) ≤
            C₁ * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F) +
              C₂ * (1 + Real.log (finrank ℚ F)) ^ E := by
  obtain ⟨C₁, C₂, hC₁, hC₂, E, hcat⟩ := uniform_effective_rational_catalan_totallyReal hABC
  refine ⟨C₁, max C₂ 4, hC₁, lt_of_lt_of_le hC₂ (le_max_left _ _), E, ?_⟩
  intro F _ _ _ n hn x y z hx hy hz hsum
  by_cases hn5 : 5 ≤ n
  · let u : F := x / z
    let v : F := y / z
    have hu0 : u ≠ 0 := div_ne_zero hx hz
    have hv0 : v ≠ 0 := div_ne_zero hy hz
    have huv : u ^ n + v ^ n = 1 := by
      simp only [u, v, div_pow, ← add_div, hsum, div_self (pow_ne_zero n hz)]
    have hu1 : u ≠ 1 := by
      intro h
      have hv0' : v ^ n = 0 := by
        rw [h, one_pow] at huv
        linear_combination huv
      exact hv0 (eq_zero_of_pow_eq_zero hv0')
    have hv1 : v ≠ 1 := by
      intro h
      have hu0' : u ^ n = 0 := by
        rw [h, one_pow] at huv
        linear_combination huv
      exact hu0 (eq_zero_of_pow_eq_zero hu0')
    have hum1 : u ≠ -1 := by
      intro h
      rw [h] at huv
      rcases Nat.even_or_odd n with heven | hodd
      · rw [heven.neg_one_pow] at huv
        have hv0' : v ^ n = 0 := by linear_combination huv
        exact hv0 (eq_zero_of_pow_eq_zero hv0')
      · rw [hodd.neg_one_pow] at huv
        have hv2 : v ^ n = 2 := by linear_combination huv
        exact not_pow_eq_two_of_isTotallyReal hn hv2
    have hvm1 : v ≠ -1 := by
      intro h
      rw [h] at huv
      rcases Nat.even_or_odd n with heven | hodd
      · rw [heven.neg_one_pow] at huv
        have hu0' : u ^ n = 0 := by linear_combination huv
        exact hu0 (eq_zero_of_pow_eq_zero hu0')
      · rw [hodd.neg_one_pow] at huv
        have hu2 : u ^ n = 2 := by linear_combination huv
        exact not_pow_eq_two_of_isTotallyReal hn hu2
    have h2 : 2 ≤ n := by omega
    have hfrac : (1 : ℝ) / n + 1 / n < 1 / 2 := by
      have hn5r : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      have hpos : (0 : ℝ) < n := by positivity
      calc
        (1 : ℝ) / n + 1 / n = 2 / n := by ring
        _ ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn5r
        _ < 1 / 2 := by norm_num
    have hbound := hcat F n n h2 h2 hfrac u v hu0 hu1 hum1 hv0 hv1 hvm1 huv
    rw [max_self] at hbound
    have h1log : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E :=
      one_le_one_add_log_finrank_pow F E
    have hC2_le : C₂ * (1 + Real.log (finrank ℚ F)) ^ E ≤
        max C₂ 4 * (1 + Real.log (finrank ℚ F)) ^ E :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  · have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
    have hdisc : 0 ≤ C₁ * (Real.log |(discr F : ℝ)| / finrank ℚ F) :=
      mul_nonneg hC₁.le (log_abs_discr_div_nonneg F)
    have h1log : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E :=
      one_le_one_add_log_finrank_pow F E
    have h4 : (4 : ℝ) ≤ max C₂ 4 * (1 + Real.log (finrank ℚ F)) ^ E := by
      calc
        (4 : ℝ) = 4 * 1 := (mul_one 4).symm
        _ ≤ max C₂ 4 * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul (le_max_right _ _) h1log zero_le_one (by positivity)
    linarith

end UniformTotallyRealFLT

/-! ## Theorem 5: Uniform All-Degree Effective Hall's Conjecture over ALL Number Fields -/

section UniformHallsConjecture

open NumberField Height IsDedekindDomain Module
open Alpoge Alpoge.AbcStatement Alpoge.Arithmetic.ConstantSlope

private lemma logarithmicRadical_div_int_le {F : Type} [Field F] [NumberField F]
    {a b c : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : (a : F) ^ 3 - (b : F) ^ 2 = (c : F)) :
    logarithmicRadical ((a : F) ^ 3 / (c : F)) ≤
      absoluteLogHeight (a : F) + absoluteLogHeight (b : F) + absoluteLogHeight (c : F) := by
  classical
  let α : F := (a : F) ^ 3 / (c : F)
  have haF : (a : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have hbF : (b : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
  have hcF : (c : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hc
  have hα1 : α - 1 = (b : F) ^ 2 / (c : F) := by
    simp only [α]
    rw [div_sub_one hcF, ← hsum]
    ring
  have h_imp : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F α ≠ 1 ∨ v.valuation F (α - 1) ≠ 1) →
        v.valuation F (a : F) < 1 ∨ v.valuation F (b : F) < 1 ∨ v.valuation F (c : F) < 1 := by
    intro v hv
    by_contra hnot
    push Not at hnot
    obtain ⟨hva, hvb, hvc⟩ := hnot
    have hva1 : v.valuation F (a : F) = 1 := le_antisymm (valuation_le_one_of_int v a) hva
    have hvb1 : v.valuation F (b : F) = 1 := le_antisymm (valuation_le_one_of_int v b) hvb
    have hvc1 : v.valuation F (c : F) = 1 := le_antisymm (valuation_le_one_of_int v c) hvc
    have hvα : v.valuation F α = 1 := by
      simp [α, map_div₀, map_pow, hva1, hvc1]
    have hvα1 : v.valuation F (α - 1) = 1 := by
      rw [hα1]
      simp [map_div₀, map_pow, hvb1, hvc1]
    exact hv.elim (fun h => h hvα) (fun h => h hvα1)
  have h_sum_le :
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α ≠ 1 ∨ v.valuation F (α - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal)) ≤
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (a : F) < 1),
        Real.log (Ideal.absNorm v.asIdeal)) +
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (b : F) < 1),
        Real.log (Ideal.absNorm v.asIdeal)) +
      (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (c : F) < 1),
        Real.log (Ideal.absNorm v.asIdeal)) := by
    rw [finsum_cond_eq_finsum_ite, finsum_cond_eq_finsum_ite,
      finsum_cond_eq_finsum_ite, finsum_cond_eq_finsum_ite]
    have hsupp_lt : ∀ {y : F}, y ≠ 0 → (fun v : HeightOneSpectrum (𝓞 F) =>
        if v.valuation F y < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0).support.Finite := by
      intro y hy
      refine (finite_valuation_ne_one hy).subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hv ⊢
      by_contra h1
      apply hv
      simp [h1]
    have hsupp_a := hsupp_lt haF
    have hsupp_b := hsupp_lt hbF
    have hsupp_c := hsupp_lt hcF
    have hsupp_ab : (fun v : HeightOneSpectrum (𝓞 F) =>
        (if v.valuation F (a : F) < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0) +
        (if v.valuation F (b : F) < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0)).support.Finite :=
      (hsupp_a.union hsupp_b).subset fun v hv => by
        simp only [Function.mem_support, ne_eq, Set.mem_union] at hv ⊢
        by_contra h
        push Not at h
        apply hv
        rw [h.1, h.2, add_zero]
    have hsupp_abc : (fun v : HeightOneSpectrum (𝓞 F) =>
        (if v.valuation F (a : F) < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0) +
        (if v.valuation F (b : F) < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0) +
        (if v.valuation F (c : F) < 1 then Real.log (Ideal.absNorm v.asIdeal) else 0)).support.Finite :=
      (hsupp_ab.union hsupp_c).subset fun v hv => by
        simp only [Function.mem_support, ne_eq, Set.mem_union] at hv ⊢
        by_contra h
        push Not at h
        apply hv
        rw [h.1, h.2, add_zero]
    have hsupp_α : (fun v : HeightOneSpectrum (𝓞 F) =>
        if v.valuation F α ≠ 1 ∨ v.valuation F (α - 1) ≠ 1
        then Real.log (Ideal.absNorm v.asIdeal) else 0).support.Finite := by
      have hfin := ((finite_valuation_ne_one haF).union (finite_valuation_ne_one hbF)).union
        (finite_valuation_ne_one hcF)
      refine hfin.subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_ofPred_eq] at hv ⊢
      by_contra h
      push Not at h
      have hva : ¬ v.valuation F (a : F) < 1 := by rw [h.1.1]; exact lt_irrefl _
      have hvb : ¬ v.valuation F (b : F) < 1 := by rw [h.1.2]; exact lt_irrefl _
      have hvc : ¬ v.valuation F (c : F) < 1 := by rw [h.2]; exact lt_irrefl _
      have hnot : ¬ (v.valuation F α ≠ 1 ∨ v.valuation F (α - 1) ≠ 1) := fun h' =>
        (h_imp v h').elim hva (fun h'' => h''.elim hvb hvc)
      apply hv
      simp [hnot]
    rw [← finsum_add_distrib hsupp_a hsupp_b, ← finsum_add_distrib hsupp_ab hsupp_c]
    refine finsum_le_finsum hsupp_α hsupp_abc fun v => ?_
    have hpos := log_absNorm_nonneg v
    by_cases hcond : v.valuation F α ≠ 1 ∨ v.valuation F (α - 1) ≠ 1
    · rcases h_imp v hcond with hva | hvb | hvc
      · have hb_nn : 0 ≤ if v.valuation F (b : F) < 1
            then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
        have hc_nn : 0 ≤ if v.valuation F (c : F) < 1
            then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
        simp [hcond, hva]
        linarith
      · have ha_nn : 0 ≤ if v.valuation F (a : F) < 1
            then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
        have hc_nn : 0 ≤ if v.valuation F (c : F) < 1
            then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
        simp [hcond, hvb]
        linarith
      · have ha_nn : 0 ≤ if v.valuation F (a : F) < 1
            then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
        have hb_nn : 0 ≤ if v.valuation F (b : F) < 1
            then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
        simp [hcond, hvc]
        linarith
    · have ha_nn : 0 ≤ if v.valuation F (a : F) < 1
          then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
      have hb_nn : 0 ≤ if v.valuation F (b : F) < 1
          then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
      have hc_nn : 0 ≤ if v.valuation F (c : F) < 1
          then Real.log (Ideal.absNorm v.asIdeal) else 0 := by split_ifs <;> linarith
      simp [hcond]
      linarith
  have hd := finrank_pos_real F
  unfold logarithmicRadical absoluteLogHeight
  rw [div_le_iff₀ hd]
  have ha_le := finsum_valuation_lt_one_log_absNorm_le haF
  have hb_le := finsum_valuation_lt_one_log_absNorm_le hbF
  have hc_le := finsum_valuation_lt_one_log_absNorm_le hcF
  calc
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F α ≠ 1 ∨ v.valuation F (α - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal))
        ≤ Height.logHeight₁ (a : F) + Height.logHeight₁ (b : F) + Height.logHeight₁ (c : F) :=
          h_sum_le.trans (by linarith)
    _ = (Height.logHeight₁ (a : F) / finrank ℚ F +
          Height.logHeight₁ (b : F) / finrank ℚ F +
            Height.logHeight₁ (c : F) / finrank ℚ F) * finrank ℚ F := by
        field_simp [hd.ne']

/-- **Theorem 5 (Uniform All-Degree Effective Hall's Conjecture over ALL Number Fields):**
Assuming `Alpoge.AllDegrees`, for every `ε > 0`, there exist universal constants
`B, C > 0` and `E : ℕ` such that for **every** number field `F` and all algebraic integers
`x, y : 𝓞 F` with `x ^ 3 ≠ y ^ 2`,
`h(x) ≤ (5 + ε) * h(x ^ 3 - y ^ 2) + B * (log |discr F| / [F:ℚ]) + C * (1 + log [F:ℚ]) ^ E`. -/
theorem uniform_effective_hall_allNumberFields (hABC : Alpoge.AllDegrees)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ E : ℕ,
      ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
        x ^ 3 ≠ y ^ 2 →
          absoluteLogHeight (x : F) ≤
            (5 + ε) * absoluteLogHeight ((x : F) ^ 3 - (y : F) ^ 2) +
              B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F) +
                C * (1 + Real.log (finrank ℚ F)) ^ E := by
  let t : ℕ := Nat.ceil ((28 + 5 * ε) / ε)
  let δ : ℝ := 1 / ((t : ℝ) + 1)
  have ht_ge : (28 + 5 * ε) / ε ≤ t := Nat.le_ceil _
  have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < ε / (28 + 5 * ε) := by
    have h1 : (28 + 5 * ε) / ε < (t : ℝ) + 1 := by linarith
    have h2 : 0 < (28 + 5 * ε) / ε := by positivity
    calc
      δ = 1 / ((t : ℝ) + 1) := rfl
      _ < 1 / ((28 + 5 * ε) / ε) := one_div_lt_one_div_of_lt h2 h1
      _ = ε / (28 + 5 * ε) := by field_simp
  have h5δ_lt : 5 * δ < 1 := by
    have h5 : 5 * (ε / (28 + 5 * ε)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      linarith
    linarith
  have h_denom_pos : 0 < 1 - 5 * δ := by linarith
  have h_slope_le : (5 + 3 * δ) / (1 - 5 * δ) ≤ 5 + ε := by
    rw [div_le_iff₀ h_denom_pos]
    have hmul : (28 + 5 * ε) * δ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hδ_lt.le (by linarith : 0 ≤ 28 + 5 * ε)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  let B₀ : ℕ := slopeOneB t
  let C₀ : ℕ := slopeOneC t
  let E₀ : ℕ := slopeOneE t
  have hB₀_pos : (0 : ℝ) < B₀ := Nat.cast_pos.mpr (slopeOneB_pos t)
  have hC₀_pos : (0 : ℝ) < C₀ := Nat.cast_pos.mpr (slopeOneC_pos t)
  let B : ℝ := 2 * (B₀ : ℝ) / (1 - 5 * δ)
  let C : ℝ := (2 * (C₀ : ℝ) + (1 + δ) * Real.log 2) / (1 - 5 * δ)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB_pos : 0 < B := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨B, C, hB_pos, hC_pos, E₀, ?_⟩
  intro F _ _ x y hne
  let z : 𝓞 F := x ^ 3 - y ^ 2
  have hz_coe : (z : F) = (x : F) ^ 3 - (y : F) ^ 2 := by push_cast [z]; rfl
  change absoluteLogHeight (x : F) ≤
    (5 + ε) * absoluteLogHeight (z : F) +
      B * (Real.log |(NumberField.discr F : ℝ)| / finrank ℚ F) +
        C * (1 + Real.log (finrank ℚ F)) ^ E₀
  have hdisc_nn : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := log_abs_discr_div_nonneg F
  have h1log : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E₀ :=
    one_le_one_add_log_finrank_pow F E₀
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : absoluteLogHeight ((0 : 𝓞 F) : F) = 0 := by simp [absoluteLogHeight]
    rw [h0]
    have hz_nn : 0 ≤ (5 + ε) * absoluteLogHeight (z : F) :=
      mul_nonneg (by linarith) (absoluteLogHeight_nonneg _)
    have hB_nn : 0 ≤ B * (Real.log |(discr F : ℝ)| / finrank ℚ F) :=
      mul_nonneg hB_pos.le hdisc_nn
    have hC_nn : 0 ≤ C * (1 + Real.log (finrank ℚ F)) ^ E₀ :=
      mul_nonneg hC_pos.le (by linarith)
    linarith
  · by_cases hy0 : y = 0
    · subst hy0
      have hz_eq : (z : F) = (x : F) ^ 3 := by simp [z]
      rw [hz_eq, absoluteLogHeight_pow]
      have hx_nn := absoluteLogHeight_nonneg (x : F)
      have h5ε : 1 ≤ (5 + ε) * 3 := by linarith
      have hB_nn : 0 ≤ B * (Real.log |(discr F : ℝ)| / finrank ℚ F) :=
        mul_nonneg hB_pos.le hdisc_nn
      have hC_nn : 0 ≤ C * (1 + Real.log (finrank ℚ F)) ^ E₀ :=
        mul_nonneg hC_pos.le (by linarith)
      nlinarith
    · have hz0 : z ≠ 0 := sub_ne_zero.mpr hne
      have hxF : (x : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hx0
      have hyF : (y : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy0
      have hzF : (z : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hz0
      let α : F := (x : F) ^ 3 / (z : F)
      have hα0 : α ≠ 0 := div_ne_zero (pow_ne_zero 3 hxF) hzF
      have hα1 : α ≠ 1 := by
        intro h
        have h1 : (x : F) ^ 3 = (z : F) := by
          dsimp [α] at h
          rwa [div_eq_iff hzF, one_mul] at h
        have hsub : (y : F) ^ 2 = 0 := by
          rw [hz_coe] at h1
          linear_combination h1
        exact hyF (eq_zero_of_pow_eq_zero hsub)
      have habc := hABC.2 t F α hα0 hα1
      have hrad : logarithmicRadical α ≤
          absoluteLogHeight (x : F) + absoluteLogHeight (y : F) + absoluteLogHeight (z : F) :=
        logarithmicRadical_div_int_le hx0 hy0 hz0 hz_coe.symm
      have hy2_eq : (y : F) ^ 2 = (x : F) ^ 3 - (z : F) := by
        rw [hz_coe]; ring
      have hy_bound : 2 * absoluteLogHeight (y : F) ≤
          3 * absoluteLogHeight (x : F) + absoluteLogHeight (z : F) + Real.log 2 := by
        have h1 : absoluteLogHeight ((y : F) ^ 2) = 2 * absoluteLogHeight (y : F) := by
          simpa using absoluteLogHeight_pow (y : F) 2
        have h2 : absoluteLogHeight ((x : F) ^ 3) = 3 * absoluteLogHeight (x : F) := by
          simpa using absoluteLogHeight_pow (x : F) 3
        rw [← h1, hy2_eq, ← h2]
        exact absoluteLogHeight_sub_le ((x : F) ^ 3) (z : F)
      have hα_lower : 3 * absoluteLogHeight (x : F) ≤
          absoluteLogHeight α + absoluteLogHeight (z : F) := by
        have hx3 : (x : F) ^ 3 = α * (z : F) := by
          simp only [α]
          exact (div_mul_cancel₀ _ hzF).symm
        have h2 : absoluteLogHeight ((x : F) ^ 3) = 3 * absoluteLogHeight (x : F) := by
          simpa using absoluteLogHeight_pow (x : F) 3
        rw [← h2, hx3]
        exact absoluteLogHeight_mul_le α (z : F)
      have h_combined :
          ((1 - 5 * δ) / 2) * absoluteLogHeight (x : F) ≤
            ((5 + 3 * δ) / 2) * absoluteLogHeight (z : F) +
              (1 + δ) * Real.log 2 / 2 +
                (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
                  (C₀ : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
        have h1_pos : (0 : ℝ) ≤ 1 + δ := by linarith
        have h_rad_bound : (1 + δ) * logarithmicRadical α ≤
            (1 + δ) * (5 / 2 * absoluteLogHeight (x : F) +
              3 / 2 * absoluteLogHeight (z : F) + Real.log 2 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ h1_pos
          linarith
        change absoluteLogHeight α ≤
            (1 + δ) * logarithmicRadical α +
              (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
                (C₀ : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E₀ at habc
        linarith
      have h_mul2 :
          (1 - 5 * δ) * absoluteLogHeight (x : F) ≤
            (5 + 3 * δ) * absoluteLogHeight (z : F) +
              2 * (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
                (2 * (C₀ : ℝ) + (1 + δ) * Real.log 2) * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
        have hlog_abs : (1 + δ) * Real.log 2 ≤
            ((1 + δ) * Real.log 2) * (1 + Real.log (finrank ℚ F)) ^ E₀ :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) hlog2_nn) h1log
        linarith
      have hz_nn := absoluteLogHeight_nonneg (z : F)
      calc
        absoluteLogHeight (x : F)
            = ((1 - 5 * δ) * absoluteLogHeight (x : F)) / (1 - 5 * δ) :=
              (mul_div_cancel_left₀ _ h_denom_pos.ne').symm
        _ ≤ ((5 + 3 * δ) * absoluteLogHeight (z : F) +
              2 * (B₀ : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
                (2 * (C₀ : ℝ) + (1 + δ) * Real.log 2) * (1 + Real.log (finrank ℚ F)) ^ E₀) /
              (1 - 5 * δ) := div_le_div_of_nonneg_right h_mul2 h_denom_pos.le
        _ = ((5 + 3 * δ) / (1 - 5 * δ)) * absoluteLogHeight (z : F) +
              B * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
                C * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
              simp only [B, C]
              ring
        _ ≤ (5 + ε) * absoluteLogHeight (z : F) +
              B * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
                C * (1 + Real.log (finrank ℚ F)) ^ E₀ := by
              gcongr

end UniformHallsConjecture

end TensorConsequences.UniformNumberFieldDiophantine
