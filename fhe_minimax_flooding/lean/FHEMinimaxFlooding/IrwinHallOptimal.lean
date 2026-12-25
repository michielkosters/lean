module

public import FHEMinimaxFlooding.AdaptiveComposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

set_option autoImplicit false

namespace FHEMinimaxFlooding

open scoped BigOperators
open MeasureTheory

/-! ### Part A: Continuous Irwin-Hall d = 3 Density, Exact Fisher Information, & Cramér-Rao Uniqueness -/

/-- Exact Fisher information constant of the continuous Irwin-Hall `d = 3` distribution on `[-1, 1]`:
`I(IH_3) = (9√3 / 2) log(2 + √3) ≈ 10.26467`. -/
noncomputable def ih3FisherConst : ℝ :=
  (9 * Real.sqrt 3 / 2) * Real.log (2 + Real.sqrt 3)

/-- Exact continuous Irwin-Hall `d = 3` probability density on `[-1, 1]`
(distribution of `U₁ + U₂ + U₃` for i.i.d. `U_i ~ Unif[-1/3, 1/3]`). -/
noncomputable def ih3Density (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 3 then (9 / 8) * (1 - 3 * x ^ 2)
  else if |x| ≤ 1 then (27 / 16) * (1 - |x|) ^ 2
  else 0

/-- Derivative `p'(x)` of the continuous Irwin-Hall `d = 3` density on `[-1, 1]`. -/
noncomputable def ih3Density' (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 3 then -(27 / 4) * x
  else if |x| ≤ 1 then -(27 / 8) * (1 - |x|) * (if 0 ≤ x then 1 else -1)
  else 0

lemma ih3Density_nonneg (x : ℝ) : 0 ≤ ih3Density x := by
  unfold ih3Density
  split_ifs with h1 h2
  · have hx2 : x ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) h1 2
    nlinarith
  · positivity
  · exact le_rfl

lemma ih3Density_even (x : ℝ) : ih3Density (-x) = ih3Density x := by
  unfold ih3Density
  simp [abs_neg]

lemma ih3Density'_odd (x : ℝ) : (ih3Density' (-x)) ^ 2 = (ih3Density' x) ^ 2 := by
  unfold ih3Density'
  simp only [abs_neg]
  split_ifs <;> ring

private lemma ih3Density_eq_poly_neg_outer {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ -1 / 3) :
    ih3Density t = (27 / 16 : ℝ) * (1 + t) ^ 2 := by
  unfold ih3Density
  by_cases h : |t| ≤ 1 / 3
  · have ht : t = -1 / 3 := by
      have : -t ≤ 1 / 3 := by rwa [abs_of_nonpos (by linarith)] at h
      linarith
    subst ht; simp only [h, ↓reduceIte]; norm_num
  · have hle : |t| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
    simp only [h, hle, ↓reduceIte]
    rw [abs_of_nonpos (by linarith)]; ring

private lemma ih3Density_eq_poly_pos_outer {t : ℝ} (h1 : 1 / 3 ≤ t) (h2 : t ≤ 1) :
    ih3Density t = (27 / 16 : ℝ) * (1 - t) ^ 2 := by
  unfold ih3Density
  by_cases h : |t| ≤ 1 / 3
  · have ht : t = 1 / 3 := by
      have : t ≤ 1 / 3 := by rwa [abs_of_nonneg (by linarith)] at h
      linarith
    subst ht; simp only [h, ↓reduceIte]; norm_num
  · have hle : |t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    simp only [h, hle, ↓reduceIte]
    rw [abs_of_nonneg (by linarith)]

private lemma ih3Density_eq_zero_left {t : ℝ} (h : t ≤ -1) : ih3Density t = 0 := by
  unfold ih3Density
  by_cases heq : t = -1
  · subst heq; norm_num
  · have hlt : t < -1 := lt_of_le_of_ne h heq
    have h1 : ¬(|t| ≤ 1 / 3) := by rw [abs_of_neg (by linarith)]; linarith
    have h2 : ¬(|t| ≤ 1) := by rw [abs_of_neg (by linarith)]; linarith
    simp only [h1, h2, ↓reduceIte]

private lemma ih3Density_eq_zero_right {t : ℝ} (h : 1 ≤ t) : ih3Density t = 0 := by
  unfold ih3Density
  by_cases heq : t = 1
  · subst heq; norm_num
  · have hgt : 1 < t := lt_of_le_of_ne h (Ne.symm heq)
    have h1 : ¬(|t| ≤ 1 / 3) := by rw [abs_of_pos (by linarith)]; linarith
    have h2 : ¬(|t| ≤ 1) := by rw [abs_of_pos (by linarith)]; linarith
    simp only [h1, h2, ↓reduceIte]

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {x f' : ℝ}
    (hL : HasDerivWithinAt f f' (Set.Iic x) x)
    (hR : HasDerivWithinAt f f' (Set.Ici x) x) : HasDerivAt f f' x := by
  have hU : HasDerivWithinAt f f' (Set.Iic x ∪ Set.Ici x) x := hL.union hR
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU

/-- Every point `x : ℝ` satisfies `HasDerivAt ih3Density (ih3Density' x) x`, proving `ih3Density ∈ C¹(ℝ)`
and linking `ih3Density'` formally as the true derivative of `ih3Density`. -/
theorem ih3Density_hasDerivAt (x : ℝ) : HasDerivAt ih3Density (ih3Density' x) x := by
  have hd_inner : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (9 / 8 : ℝ) * (1 - 3 * t ^ 2)) (-(27 / 4) * y) y := by
    intro y
    have h := ((((hasDerivAt_id' y).pow 2).const_mul (3 : ℝ)).const_sub (1 : ℝ)).const_mul (9 / 8 : ℝ)
    convert h using 1; ring
  have hd_neg : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (27 / 16 : ℝ) * (1 + t) ^ 2) ((27 / 8) * (1 + y)) y := by
    intro y
    have h := (((hasDerivAt_id' y).const_add (1 : ℝ)).pow 2).const_mul (27 / 16 : ℝ)
    convert h using 1; ring
  have hd_pos : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (27 / 16 : ℝ) * (1 - t) ^ 2) (-(27 / 8) * (1 - y)) y := by
    intro y
    have h := (((hasDerivAt_id' y).const_sub (1 : ℝ)).pow 2).const_mul (27 / 16 : ℝ)
    convert h using 1; ring
  have hd_zero : ∀ y : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y := fun y => hasDerivAt_const y (0 : ℝ)
  have heq_inner : ∀ {t : ℝ}, -1 / 3 ≤ t → t ≤ 1 / 3 → ih3Density t = (9 / 8 : ℝ) * (1 - 3 * t ^ 2) := by
    intro t h1 h2; unfold ih3Density
    have habs : |t| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, h2⟩
    simp only [habs, ↓reduceIte]
  by_cases hlt_m1 : x < -1
  · have hval : ih3Density' x = 0 := by
      unfold ih3Density'; rw [abs_of_neg (by linarith)]
      have h1 : ¬(-x ≤ 1 / 3) := by linarith
      have h2 : ¬(-x ≤ 1) := by linarith
      simp only [h1, h2, ↓reduceIte]
    rw [hval]
    exact (hd_zero x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt_m1) fun t ht => ih3Density_eq_zero_left (le_of_lt ht))
  by_cases heq_m1 : x = -1
  · subst heq_m1
    have hval : ih3Density' (-1) = 0 := by unfold ih3Density'; norm_num
    rw [hval]
    apply hasDerivAt_of_left_right
    · exact (hd_zero (-1)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ih3Density_eq_zero_left ht)
        (by unfold ih3Density; norm_num)
    · have hR := (hd_neg (-1)).hasDerivWithinAt (s := Set.Ici (-1 : ℝ))
      have h0 : (27 / 8 : ℝ) * (1 + (-1)) = 0 := by ring
      rw [h0] at hR
      exact hR.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 3))))
          fun t ht => ih3Density_eq_poly_neg_outer ht.1 (le_of_lt ht.2))
        (by unfold ih3Density; norm_num)
  by_cases hlt_m3 : x < -1 / 3
  · have hval : ih3Density' x = (27 / 8 : ℝ) * (1 + x) := by
      unfold ih3Density'; rw [abs_of_neg (by linarith)]
      have h1 : ¬(-x ≤ 1 / 3) := by linarith
      have h2 : -x ≤ 1 := by linarith
      have h3 : ¬(0 ≤ x) := by linarith
      simp only [h1, h2, h3, ↓reduceIte]; ring
    rw [hval]
    exact (hd_neg x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (lt_of_le_of_ne (not_lt.mp hlt_m1) (Ne.symm heq_m1)) hlt_m3)
        fun t ht => ih3Density_eq_poly_neg_outer (le_of_lt ht.1) (le_of_lt ht.2))
  by_cases heq_m3 : x = -1 / 3
  · subst heq_m3
    have hval : ih3Density' (-1 / 3) = 9 / 4 := by unfold ih3Density'; norm_num
    rw [hval]
    apply hasDerivAt_of_left_right
    · have hL := (hd_neg (-1 / 3)).hasDerivWithinAt (s := Set.Iic (-1 / 3 : ℝ))
      have h0 : (27 / 8 : ℝ) * (1 + (-1 / 3)) = 9 / 4 := by ring
      rw [h0] at hL
      exact hL.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < -1 / 3))))
          fun t ht => ih3Density_eq_poly_neg_outer (le_of_lt ht.2) ht.1)
        (by unfold ih3Density; norm_num)
    · have hR := (hd_inner (-1 / 3)).hasDerivWithinAt (s := Set.Ici (-1 / 3 : ℝ))
      have h0 : -(27 / 4 : ℝ) * (-1 / 3) = 9 / 4 := by ring
      rw [h0] at hR
      exact hR.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 / 3 : ℝ) < 1 / 3))))
          fun t ht => heq_inner ht.1 (le_of_lt ht.2))
        (by unfold ih3Density; norm_num)
  by_cases hlt_p3 : x < 1 / 3
  · have hval : ih3Density' x = -(27 / 4 : ℝ) * x := by
      unfold ih3Density'
      have habs : |x| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [not_lt.mp hlt_m3], le_of_lt hlt_p3⟩
      simp only [habs, ↓reduceIte]
    rw [hval]
    exact (hd_inner x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (lt_of_le_of_ne (not_lt.mp hlt_m3) (Ne.symm heq_m3)) hlt_p3)
        fun t ht => heq_inner (le_of_lt ht.1) (le_of_lt ht.2))
  by_cases heq_p3 : x = 1 / 3
  · subst heq_p3
    have hval : ih3Density' (1 / 3) = -(9 / 4) := by unfold ih3Density'; norm_num
    rw [hval]
    apply hasDerivAt_of_left_right
    · have hL := (hd_inner (1 / 3)).hasDerivWithinAt (s := Set.Iic (1 / 3 : ℝ))
      have h0 : -(27 / 4 : ℝ) * (1 / 3) = -(9 / 4) := by ring
      rw [h0] at hL
      exact hL.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 / 3 : ℝ) < 1 / 3))))
          fun t ht => heq_inner (le_of_lt ht.2) ht.1)
        (by unfold ih3Density; norm_num)
    · have hR := (hd_pos (1 / 3)).hasDerivWithinAt (s := Set.Ici (1 / 3 : ℝ))
      have h0 : -(27 / 8 : ℝ) * (1 - 1 / 3) = -(9 / 4) := by ring
      rw [h0] at hR
      exact hR.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1))))
          fun t ht => ih3Density_eq_poly_pos_outer ht.1 (le_of_lt ht.2))
        (by unfold ih3Density; norm_num)
  by_cases hlt_p1 : x < 1
  · have hval : ih3Density' x = -(27 / 8 : ℝ) * (1 - x) := by
      unfold ih3Density'; rw [abs_of_nonneg (by linarith)]
      have h1 : ¬(x ≤ 1 / 3) := by
        have := lt_of_le_of_ne (not_lt.mp hlt_p3) (Ne.symm heq_p3); linarith
      have h2 : x ≤ 1 := le_of_lt hlt_p1
      have h3 : 0 ≤ x := by linarith
      simp only [h1, h2, h3, ↓reduceIte]; ring
    rw [hval]
    exact (hd_pos x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds (lt_of_le_of_ne (not_lt.mp hlt_p3) (Ne.symm heq_p3)) hlt_p1)
        fun t ht => ih3Density_eq_poly_pos_outer (le_of_lt ht.1) (le_of_lt ht.2))
  by_cases heq_p1 : x = 1
  · subst heq_p1
    have hval : ih3Density' 1 = 0 := by unfold ih3Density'; norm_num
    rw [hval]
    apply hasDerivAt_of_left_right
    · have hL := (hd_pos 1).hasDerivWithinAt (s := Set.Iic (1 : ℝ))
      have h0 : -(27 / 8 : ℝ) * (1 - 1) = 0 := by ring
      rw [h0] at hL
      exact hL.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1))))
          fun t ht => ih3Density_eq_poly_pos_outer (le_of_lt ht.2) ht.1)
        (by unfold ih3Density; norm_num)
    · exact (hd_zero 1).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ih3Density_eq_zero_right ht)
        (by unfold ih3Density; norm_num)
  · have hgt : 1 < x := lt_of_le_of_ne (not_lt.mp hlt_p1) (Ne.symm heq_p1)
    have hval : ih3Density' x = 0 := by
      unfold ih3Density'; rw [abs_of_nonneg (by linarith)]
      have h1 : ¬(x ≤ 1 / 3) := by linarith
      have h2 : ¬(x ≤ 1) := by linarith
      simp only [h1, h2, ↓reduceIte]
    rw [hval]
    exact (hd_zero x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => ih3Density_eq_zero_right (le_of_lt ht))

/-- Exact normalization `∫_{-1}^1 ih3Density(x) dx = 1`. -/
theorem ih3Density_integral_eq_one :
    ∫ x in (-1 : ℝ)..1, ih3Density x = 1 := by
  have hint_neg_outer : ∫ x in (-1 : ℝ)..(-1 / 3 : ℝ), ih3Density x = 1 / 6 := by
    have hcongr : Set.EqOn ih3Density (fun x => (27 / 16 : ℝ) * (1 + x) ^ 2)
        (Set.Ioo (-1 : ℝ) (-1 / 3 : ℝ)) := by
      intro x hx
      unfold ih3Density
      have h1 : ¬ (|x| ≤ 1 / 3) := by
        rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
      have h2 : |x| ≤ 1 := by
        rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1]
      simp only [h1, h2, ↓reduceIte]
      rw [abs_of_neg (by linarith [hx.2] : x < 0)]
      ring
    have hrew : ∫ x in (-1 : ℝ)..(-1 / 3 : ℝ), ih3Density x =
        ∫ x in (-1 : ℝ)..(-1 / 3 : ℝ), (27 / 16 : ℝ) * (1 + x) ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 3)] at hx
      by_cases heq : x = -1 / 3
      · subst heq; unfold ih3Density; norm_num
      · exact hcongr ⟨by linarith [hx.1], lt_of_le_of_ne hx.2 heq⟩
    rw [hrew]
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) (-1 / 3 : ℝ),
        HasDerivAt (fun t : ℝ => (9 / 16 : ℝ) * (1 + t) ^ 3) ((27 / 16 : ℝ) * (1 + x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
      have h2 := h1.fun_pow 3
      have h3 := h2.const_mul (9 / 16 : ℝ)
      have hd : (9 / 16 : ℝ) * (↑(3 : ℕ) * (1 + x) ^ (3 - 1) * 1) = (27 / 16 : ℝ) * (1 + x) ^ 2 := by
        push_cast; ring
      rwa [hd] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => (27 / 16 : ℝ) * (1 + x) ^ 2).intervalIntegrable _ _)]
    norm_num
  have hint_inner : ∫ x in (-1 / 3 : ℝ)..(1 / 3 : ℝ), ih3Density x = 2 / 3 := by
    have hcongr : Set.EqOn ih3Density (fun x => (9 / 8 : ℝ) * (1 - 3 * x ^ 2))
        (Set.uIcc (-1 / 3 : ℝ) (1 / 3 : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hx
      unfold ih3Density
      have h1 : |x| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      simp only [h1, ↓reduceIte]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (-1 / 3 : ℝ) (1 / 3 : ℝ),
        HasDerivAt (fun t : ℝ => (9 / 8 : ℝ) * (t - t ^ 3)) ((9 / 8 : ℝ) * (1 - 3 * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3) (1 - 3 * x ^ 2) x := by
        have h := (hasDerivAt_id' x).fun_sub ((hasDerivAt_id' x).fun_pow 3)
        have hd : (1 : ℝ) - ↑(3 : ℕ) * x ^ (3 - 1) * 1 = 1 - 3 * x ^ 2 := by push_cast; ring
        rwa [hd] at h
      exact h1.const_mul (9 / 8 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => (9 / 8 : ℝ) * (1 - 3 * x ^ 2)).intervalIntegrable _ _)]
    norm_num
  have hint_pos_outer : ∫ x in (1 / 3 : ℝ)..(1 : ℝ), ih3Density x = 1 / 6 := by
    have hrew : ∫ x in (1 / 3 : ℝ)..(1 : ℝ), ih3Density x =
        ∫ x in (1 / 3 : ℝ)..(1 : ℝ), (27 / 16 : ℝ) * (1 - x) ^ 2 := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1)] at hx
      have hx1 : ¬ (|x| ≤ 1 / 3) := by
        rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
      have hx2 : |x| ≤ 1 := by
        rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
      unfold ih3Density
      simp only [hx1, hx2, ↓reduceIte]
      rw [abs_of_pos (by linarith [hx.1] : 0 < x)]
    rw [hrew]
    have hderiv : ∀ x ∈ Set.uIcc (1 / 3 : ℝ) (1 : ℝ),
        HasDerivAt (fun t : ℝ => -(9 / 16 : ℝ) * (1 - t) ^ 3) ((27 / 16 : ℝ) * (1 - x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
        have hd : (0 : ℝ) - 1 = -1 := by ring
        rwa [hd] at h
      have h2 := (h1.fun_pow 3).const_mul (-(9 / 16 : ℝ))
      have hd : -(9 / 16 : ℝ) * (↑(3 : ℕ) * (1 - x) ^ (3 - 1) * -1) = (27 / 16 : ℝ) * (1 - x) ^ 2 := by
        push_cast; ring
      rwa [hd] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => (27 / 16 : ℝ) * (1 - x) ^ 2).intervalIntegrable _ _)]
    norm_num
  have hi1 : IntervalIntegrable ih3Density volume (-1 : ℝ) (-1 / 3 : ℝ) := by
    apply IntervalIntegrable.congr_ae
    · exact (by fun_prop : Continuous fun x : ℝ => (27 / 16 : ℝ) * (1 + x) ^ 2).intervalIntegrable _ _
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 3)] at hx
      by_cases heq : x = -1 / 3
      · subst heq; unfold ih3Density; norm_num
      · unfold ih3Density
        have h1 : ¬ (|x| ≤ 1 / 3) := by
          rw [abs_of_neg (by linarith [hx.2])]; linarith [lt_of_le_of_ne hx.2 heq]
        have h2 : |x| ≤ 1 := by
          rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1]
        simp only [h1, h2, ↓reduceIte]
        rw [abs_of_neg (by linarith [hx.2] : x < 0)]
        ring
  have hi2 : IntervalIntegrable ih3Density volume (-1 / 3 : ℝ) (1 / 3 : ℝ) := by
    apply IntervalIntegrable.congr_ae
    · exact (by fun_prop : Continuous fun x : ℝ => (9 / 8 : ℝ) * (1 - 3 * x ^ 2)).intervalIntegrable _ _
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hx
      unfold ih3Density
      have h1 : |x| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      simp only [h1, ↓reduceIte]
  have hi3 : IntervalIntegrable ih3Density volume (1 / 3 : ℝ) (1 : ℝ) := by
    apply IntervalIntegrable.congr_ae
    · exact (by fun_prop : Continuous fun x : ℝ => (27 / 16 : ℝ) * (1 - x) ^ 2).intervalIntegrable _ _
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1)] at hx
      unfold ih3Density
      have h1 : ¬ (|x| ≤ 1 / 3) := by
        rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
      have h2 : |x| ≤ 1 := by
        rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
      simp only [h1, h2, ↓reduceIte]
      rw [abs_of_pos (by linarith [hx.1] : 0 < x)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    hint_neg_outer, hint_inner, hint_pos_outer]
  norm_num

/-- Explicit antiderivative of `t^2 / (c^2 - t^2)` on `[-a, a]` for `0 ≤ a < c`:
`F(t) = (c / 2) log((c + t) / (c - t)) - t`. -/
lemma hasDerivAt_fisher_inner_antideriv {c t : ℝ} (ht1 : -c < t) (ht2 : t < c) :
    HasDerivAt (fun x : ℝ => (c / 2) * Real.log ((c + x) / (c - x)) - x)
      (t ^ 2 / (c ^ 2 - t ^ 2)) t := by
  have hp : 0 < c + t := by linarith
  have hm : 0 < c - t := by linarith
  have h1 : HasDerivAt (fun x : ℝ => c + x) 1 t := (hasDerivAt_id' t).const_add c
  have h2 : HasDerivAt (fun x : ℝ => c - x) (-1) t := by
    have h := (hasDerivAt_const t c).fun_sub (hasDerivAt_id' t)
    have hd : (0 : ℝ) - 1 = -1 := by ring
    rwa [hd] at h
  have hq : HasDerivAt (fun x : ℝ => (c + x) / (c - x))
      ((1 * (c - t) - (c + t) * (-1)) / (c - t) ^ 2) t :=
    h1.fun_div h2 (ne_of_gt hm)
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((c + x) / (c - x)))
      (((1 * (c - t) - (c + t) * (-1)) / (c - t) ^ 2) / ((c + t) / (c - t))) t :=
    hq.log (ne_of_gt (div_pos hp hm))
  have hmul := (hlog.const_mul (c / 2)).fun_sub (hasDerivAt_id' t)
  have hden : c ^ 2 - t ^ 2 ≠ 0 := by nlinarith
  have hd : c / 2 * ((1 * (c - t) - (c + t) * -1) / (c - t) ^ 2 / ((c + t) / (c - t))) - 1 =
      t ^ 2 / (c ^ 2 - t ^ 2) := by
    field_simp [ne_of_gt hp, ne_of_gt hm, hden]
    ring
  rwa [hd] at hmul

/-- Key algebraic identity: `(√3 + 1) / (√3 - 1) = 2 + √3`. -/
lemma sqrt3_add_one_div_sub_one : (Real.sqrt 3 + 1) / (Real.sqrt 3 - 1) = 2 + Real.sqrt 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 - 1 ≠ 0 := by
    have h1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [div_eq_iff hne]
  nlinarith

/-- **Theorem 3a (Exact Continuous Irwin-Hall d = 3 Fisher Information)**:
`∫_{-1}^1 (p'(x))^2 / p(x) dx = (9√3 / 2) log(2 + √3)`. -/
theorem ih3_fisher_eq :
    ∫ x in (-1 : ℝ)..1, (ih3Density' x) ^ 2 / ih3Density x = ih3FisherConst := by
  set f : ℝ → ℝ := fun x => (ih3Density' x) ^ 2 / ih3Density x
  have hinner_eq : Set.EqOn f (fun x => (27 / 2 : ℝ) * (x ^ 2 / ((1 / Real.sqrt 3) ^ 2 - x ^ 2)))
      (Set.Icc (-1 / 3 : ℝ) (1 / 3 : ℝ)) := by
    intro x hx
    dsimp only [f]
    unfold ih3Density ih3Density'
    have h1 : |x| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    simp only [h1, ↓reduceIte]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hx2 : x ^ 2 ≤ 1 / 9 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg x) h1 2
      linarith
    have hden1 : 1 - 3 * x ^ 2 ≠ 0 := by linarith
    have hden2 : (1 / Real.sqrt 3) ^ 2 - x ^ 2 ≠ 0 := by
      rw [div_pow, one_pow, hs]; linarith
    rw [div_pow, one_pow, hs]
    field_simp [hden1, hden2]
    ring
  have hc_pos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hthird_lt : (1 / 3 : ℝ) < 1 / Real.sqrt 3 := by
    rw [one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    have hs : Real.sqrt 3 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hs
  have hint_inner : ∫ x in (-1 / 3 : ℝ)..(1 / 3 : ℝ), f x = ih3FisherConst - 9 := by
    have hrew : ∫ x in (-1 / 3 : ℝ)..(1 / 3 : ℝ), f x =
        ∫ x in (-1 / 3 : ℝ)..(1 / 3 : ℝ), (27 / 2 : ℝ) * (x ^ 2 / ((1 / Real.sqrt 3) ^ 2 - x ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hx
      exact hinner_eq hx
    rw [hrew, intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ Set.uIcc (-1 / 3 : ℝ) (1 / 3 : ℝ),
        HasDerivAt (fun t : ℝ => ((1 / Real.sqrt 3) / 2) *
            Real.log (((1 / Real.sqrt 3) + t) / ((1 / Real.sqrt 3) - t)) - t)
          (x ^ 2 / ((1 / Real.sqrt 3) ^ 2 - x ^ 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hx
      exact hasDerivAt_fisher_inner_antideriv (by linarith [hx.1]) (by linarith [hx.2])
    have hcont : ContinuousOn (fun x : ℝ => x ^ 2 / ((1 / Real.sqrt 3) ^ 2 - x ^ 2))
        (Set.uIcc (-1 / 3 : ℝ) (1 / 3 : ℝ)) := by
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hx
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [div_pow, one_pow, hs]
      have hx2 : x ^ 2 ≤ 1 / 9 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) 2
        linarith
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hratio1 : ((1 / Real.sqrt 3) + (1 / 3 : ℝ)) / ((1 / Real.sqrt 3) - (1 / 3 : ℝ)) =
        2 + Real.sqrt 3 := by
      rw [← sqrt3_add_one_div_sub_one]
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hs0 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hne1 : Real.sqrt 3 - 1 ≠ 0 := by
        have : (1 : ℝ) < Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have hne2 : 1 / Real.sqrt 3 - 1 / 3 ≠ 0 := by linarith
      have hne3 : 3 - Real.sqrt 3 ≠ 0 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
      field_simp [hs0, hne1, hne2, hne3]
      nlinarith
    have hratio2 : ((1 / Real.sqrt 3) + (-1 / 3 : ℝ)) / ((1 / Real.sqrt 3) - (-1 / 3 : ℝ)) =
        (2 + Real.sqrt 3)⁻¹ := by
      rw [← hratio1, inv_div]
      ring_nf
    rw [hratio1, hratio2, Real.log_inv]
    unfold ih3FisherConst
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hs0]
    have hlin : 2 * Real.sqrt 3 * 3 * 9 * (Real.sqrt 3 * Real.log (2 + Real.sqrt 3) - 2) =
        54 * Real.sqrt 3 ^ 2 * Real.log (2 + Real.sqrt 3) - 108 * Real.sqrt 3 := by ring
    rw [hs] at hlin
    linarith
  have houter_pos_ae : ∀ᵐ x ∂volume, x ∈ Set.Ioc (1 / 3 : ℝ) (1 : ℝ) → f x = 27 / 4 := by
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [hne1] with x hx1 hmem
    dsimp only [f]
    unfold ih3Density ih3Density'
    have h1 : ¬ (|x| ≤ 1 / 3) := by rw [abs_of_pos (by linarith [hmem.1])]; linarith [hmem.1]
    have h2 : |x| ≤ 1 := by rw [abs_of_pos (by linarith [hmem.1])]; linarith [hmem.2]
    have h0 : (0 : ℝ) ≤ x := by linarith [hmem.1]
    simp only [h1, h2, h0, ↓reduceIte]
    rw [abs_of_nonneg h0]
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    field_simp [hne]
    ring
  have houter_neg_ae : ∀ᵐ x ∂volume, x ∈ Set.Ioc (-1 : ℝ) (-1 / 3 : ℝ) → f x = 27 / 4 := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ -1 / 3 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with x hxne hmem
    dsimp only [f]
    unfold ih3Density ih3Density'
    have hneg : x < 0 := by linarith [hmem.2]
    have hlt : x < -1 / 3 := lt_of_le_of_ne hmem.2 hxne
    have h1 : ¬ (|x| ≤ 1 / 3) := by rw [abs_of_neg hneg]; linarith
    have h2 : |x| ≤ 1 := by rw [abs_of_neg hneg]; linarith [hmem.1]
    have h0 : ¬ ((0 : ℝ) ≤ x) := by linarith
    simp only [h1, h2, h0, ↓reduceIte]
    rw [abs_of_neg hneg]
    have hne0 : 1 + x ≠ 0 := by linarith [hmem.1]
    field_simp [hne0]
    ring
  have hint_pos : ∫ x in (1 / 3 : ℝ)..(1 : ℝ), f x = 9 / 2 := by
    have hrew : ∫ x in (1 / 3 : ℝ)..(1 : ℝ), f x = ∫ _x in (1 / 3 : ℝ)..(1 : ℝ), (27 / 4 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [houter_pos_ae] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1)] at hmem
      exact hx hmem
    rw [hrew, intervalIntegral.integral_const]
    norm_num
  have hint_neg : ∫ x in (-1 : ℝ)..(-1 / 3 : ℝ), f x = 9 / 2 := by
    have hrew : ∫ x in (-1 : ℝ)..(-1 / 3 : ℝ), f x = ∫ _x in (-1 : ℝ)..(-1 / 3 : ℝ), (27 / 4 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [houter_neg_ae] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 3)] at hmem
      exact hx hmem
    rw [hrew, intervalIntegral.integral_const]
    norm_num
  have hi_neg : IntervalIntegrable f volume (-1 : ℝ) (-1 / 3 : ℝ) := by
    apply IntervalIntegrable.congr_ae (f := fun _ => (27 / 4 : ℝ))
    · exact intervalIntegrable_const
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [houter_neg_ae] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 3)] at hmem
      exact (hx hmem).symm
  have hi_pos : IntervalIntegrable f volume (1 / 3 : ℝ) (1 : ℝ) := by
    apply IntervalIntegrable.congr_ae (f := fun _ => (27 / 4 : ℝ))
    · exact intervalIntegrable_const
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [houter_pos_ae] with x hx hmem
      rw [Set.uIoc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1)] at hmem
      exact (hx hmem).symm
  have hi_mid : IntervalIntegrable f volume (-1 / 3 : ℝ) (1 / 3 : ℝ) := by
    apply IntervalIntegrable.congr_ae (f := fun x => (27 / 2 : ℝ) * (x ^ 2 / ((1 / Real.sqrt 3) ^ 2 - x ^ 2)))
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hx
      have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [div_pow, one_pow, hs]
      have hx2 : x ^ 2 ≤ 1 / 9 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) 2
        linarith
      linarith
    · rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 1 / 3)] at hx
      exact (hinner_eq ⟨by linarith [hx.1], hx.2⟩).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi_neg.trans hi_mid) hi_pos,
    ← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_mid,
    hint_neg, hint_inner, hint_pos]
  ring

/-! ### Numerical Bounds on `ih3FisherConst` & Cramér-Rao Uniqueness over `d ≥ 4` -/

lemma sqrt3_gt_1732 : (1.732 : ℝ) < Real.sqrt 3 := by
  have h : (1.732 : ℝ) ^ 2 < 3 := by norm_num
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.732)]
  exact Real.sqrt_lt_sqrt (by positivity) h

lemma sqrt3_lt_17321 : Real.sqrt 3 < (1.7321 : ℝ) := by
  have h : (3 : ℝ) < (1.7321 : ℝ) ^ 2 := by norm_num
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7321)]
  exact Real.sqrt_lt_sqrt (by positivity) h

lemma log_two_add_sqrt3_lt_1317 : Real.log (2 + Real.sqrt 3) < (1.317 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have hexp := Real.sum_le_exp_of_nonneg (x := (1.317 : ℝ)) (by norm_num) 9
  have hsum : (3.7321 : ℝ) < ∑ i ∈ Finset.range 9, (1.317 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [sqrt3_lt_17321]

lemma log_two_add_sqrt3_gt_13164 : (1.3164 : ℝ) < Real.log (2 + Real.sqrt 3) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have hhalf : Real.exp (0.6582 : ℝ) < (1.9315 : ℝ) := by
    have hb := Real.exp_bound' (x := (0.6582 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    have hcalc : (∑ m ∈ Finset.range 6, (0.6582 : ℝ) ^ m / (m.factorial : ℝ)) +
        (0.6582 : ℝ) ^ 6 * ((6 : ℝ) + 1) / ((6 : ℕ).factorial * (6 : ℝ)) < (1.9315 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hsq : Real.exp (1.3164 : ℝ) = Real.exp (0.6582 : ℝ) * Real.exp (0.6582 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsq]
  have hpos : 0 < Real.exp (0.6582 : ℝ) := Real.exp_pos _
  nlinarith [sqrt3_gt_1732]

lemma sqrt3_mul_log_ge_57_div_25 : (57 : ℝ) / 25 ≤ Real.sqrt 3 * Real.log (2 + Real.sqrt 3) := by
  nlinarith [sqrt3_gt_1732, log_two_add_sqrt3_gt_13164]

theorem ih3FisherConst_lt_1027 : ih3FisherConst < (10.27 : ℝ) := by
  unfold ih3FisherConst
  have hpos1 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos2 : 0 < Real.log (2 + Real.sqrt 3) := by linarith [log_two_add_sqrt3_gt_13164]
  nlinarith [sqrt3_lt_17321, log_two_add_sqrt3_lt_1317]

theorem ih3FisherConst_lt_12 : ih3FisherConst < 12 := by
  linarith [ih3FisherConst_lt_1027]

/-- **Cramér-Rao Inequality on `[a, b]`**:
For any `C¹` probability density `p` vanishing at `a, b` with positive variance `V = ∫ (x-μ)^2 p(x) dx`,
its Fisher information satisfies `1 / V ≤ ∫ (p'(x))^2 / p(x) dx`. -/
theorem cramer_rao_fisher_ge_inv_var {a b μ : ℝ} (hab : a ≤ b) {p p' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt p (p' x) x)
    (hcont' : ContinuousOn p' (Set.uIcc a b))
    (hpa : p a = 0) (hpb : p b = 0)
    (hp_nn : ∀ x ∈ Set.Icc a b, 0 ≤ p x)
    (hp_zero : ∀ x ∈ Set.Icc a b, p x = 0 → p' x = 0)
    (hnorm : ∫ x in a..b, p x = 1)
    (hvar_pos : 0 < ∫ x in a..b, (x - μ) ^ 2 * p x)
    (hI_int : IntervalIntegrable (fun x => (p' x) ^ 2 / p x) volume a b) :
    1 / (∫ x in a..b, (x - μ) ^ 2 * p x) ≤ ∫ x in a..b, (p' x) ^ 2 / p x := by
  have hcont : ContinuousOn p (Set.uIcc a b) := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hibp : ∫ x in a..b, (x - μ) * p' x = -1 := by
    have hprod_deriv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => (t - μ) * p t) (p x + (x - μ) * p' x) x := by
      intro x hx
      have h1 : HasDerivAt (fun t => t - μ) 1 x := by
        have h := (hasDerivAt_id' x).fun_sub (hasDerivAt_const x μ)
        have hd : (1 : ℝ) - 0 = 1 := by ring
        rwa [hd] at h
      have h2 := h1.fun_mul (hderiv x hx)
      have hd : 1 * p x + (x - μ) * p' x = p x + (x - μ) * p' x := by ring
      rwa [hd] at h2
    have hint1 : IntervalIntegrable p volume a b := hcont.intervalIntegrable
    have hint2 : IntervalIntegrable (fun x => (x - μ) * p' x) volume a b :=
      ((continuousOn_id.sub continuousOn_const).mul hcont').intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, hnorm, hpa, hpb] at hftc
    linarith
  set V : ℝ := ∫ x in a..b, (x - μ) ^ 2 * p x
  set I : ℝ := ∫ x in a..b, (p' x) ^ 2 / p x
  set t : ℝ := 1 / V
  have hint_V : IntervalIntegrable (fun x => (x - μ) ^ 2 * p x) volume a b :=
    (((continuousOn_id.sub continuousOn_const).pow 2).mul hcont).intervalIntegrable
  have hint_mid : IntervalIntegrable (fun x => (x - μ) * p' x) volume a b :=
    ((continuousOn_id.sub continuousOn_const).mul hcont').intervalIntegrable
  have hcomb_int : IntervalIntegrable
      (fun x => t ^ 2 * ((x - μ) ^ 2 * p x) + 2 * t * ((x - μ) * p' x) + (p' x) ^ 2 / p x)
      volume a b :=
    ((hint_V.const_mul (t ^ 2)).add (hint_mid.const_mul (2 * t))).add hI_int
  have hnonneg : 0 ≤ ∫ x in a..b,
      (t ^ 2 * ((x - μ) ^ 2 * p x) + 2 * t * ((x - μ) * p' x) + (p' x) ^ 2 / p x) := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    by_cases hpx : p x = 0
    · rw [hpx, hp_zero x hx hpx]; norm_num
    · have hpos : 0 < p x := lt_of_le_of_ne (hp_nn x hx) (Ne.symm hpx)
      have hsq : 0 ≤ (t * (x - μ) * Real.sqrt (p x) + p' x / Real.sqrt (p x)) ^ 2 := sq_nonneg _
      have hspos : Real.sqrt (p x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hsq_eq : (t * (x - μ) * Real.sqrt (p x) + p' x / Real.sqrt (p x)) ^ 2 =
          t ^ 2 * ((x - μ) ^ 2 * p x) + 2 * t * ((x - μ) * p' x) + (p' x) ^ 2 / p x := by
        have hmid : 2 * (t * (x - μ) * Real.sqrt (p x)) * (p' x / Real.sqrt (p x)) =
            2 * t * ((x - μ) * p' x) := by
          field_simp [hspos]
        rw [add_sq, mul_pow, mul_pow, div_pow (p' x), Real.sq_sqrt hpos.le, hmid]
        ring
      linarith
  rw [intervalIntegral.integral_add ((hint_V.const_mul (t ^ 2)).add (hint_mid.const_mul (2 * t))) hI_int,
    intervalIntegral.integral_add (hint_V.const_mul (t ^ 2)) (hint_mid.const_mul (2 * t)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp] at hnonneg
  have htV : t ^ 2 * V + 2 * t * (-1) = -(1 / V) := by
    simp only [t]
    field_simp [ne_of_gt hvar_pos]
    ring
  linarith

/-- **Unique Optimality of `d = 3` over all `d ≥ 4`**:
Any `C¹` density on `[-1, 1]` with variance `1 / (3 d)` (such as Irwin-Hall `IH_d`)
for `d ≥ 4` has Fisher information strictly exceeding `I(IH_3)`. -/
theorem ih3_strictly_better_than_ge_four {d : ℕ} (hd : 4 ≤ d) {p p' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt p (p' x) x)
    (hcont' : ContinuousOn p' (Set.uIcc (-1 : ℝ) 1))
    (hpa : p (-1) = 0) (hpb : p 1 = 0)
    (hp_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p x)
    (hp_zero : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p x = 0 → p' x = 0)
    (hnorm : ∫ x in (-1 : ℝ)..1, p x = 1)
    (hvar : ∫ x in (-1 : ℝ)..1, (x - 0) ^ 2 * p x = 1 / (3 * (d : ℝ)))
    (hI_int : IntervalIntegrable (fun x => (p' x) ^ 2 / p x) volume (-1 : ℝ) 1) :
    ih3FisherConst < ∫ x in (-1 : ℝ)..1, (p' x) ^ 2 / p x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcr := cramer_rao_fisher_ge_inv_var (by norm_num : (-1 : ℝ) ≤ 1)
    hderiv hcont' hpa hpb hp_nn hp_zero hnorm (by rw [hvar]; positivity) hI_int
  rw [hvar, one_div_one_div] at hcr
  have hd4 : (12 : ℝ) ≤ 3 * (d : ℝ) := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  linarith [ih3FisherConst_lt_12]

/-! ### Part B: Universal Subquadraticity & Analytic Discrete `u₁ + u₂ + u₃` Hellinger Bound -/

/-- Hellinger squared-distance identity: `2 H²(P, Q) = ∑ x ∈ S, (√(P x) - √(Q x))²`. -/
lemma two_mul_hellingerSq_eq_sum_sq {α : Type*} [DecidableEq α] {P Q : α → ℝ} {S_P S_Q : Finset α}
    (hP_nn : ∀ x, 0 ≤ P x) (hQ_nn : ∀ x, 0 ≤ Q x)
    (hP_supp : ∀ x, x ∉ S_P → P x = 0) (hQ_supp : ∀ x, x ∉ S_Q → Q x = 0)
    (hP_sum : ∑ x ∈ S_P, P x = 1) (hQ_sum : ∑ x ∈ S_Q, Q x = 1) :
    2 * hellingerSq P Q = ∑ x ∈ S_P ∪ S_Q, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 := by
  let S := S_P ∪ S_Q
  have hPS : ∀ x, x ∉ S → P x = 0 := fun x hx => hP_supp x (fun h => hx (Finset.mem_union_left _ h))
  have hP_sumS : ∑ x ∈ S, P x = 1 := by
    rw [← hP_sum]
    exact (Finset.sum_subset Finset.subset_union_left (fun x _ hx => hP_supp x hx)).symm
  have hQ_sumS : ∑ x ∈ S, Q x = 1 := by
    rw [← hQ_sum]
    exact (Finset.sum_subset Finset.subset_union_right (fun x _ hx => hQ_supp x hx)).symm
  have haff : hellingerAff P Q = ∑ x ∈ S, Real.sqrt (P x * Q x) := by
    unfold hellingerAff
    exact tsum_eq_sum fun x hx => by rw [hPS x hx, zero_mul, Real.sqrt_zero]
  have hterm : ∀ x ∈ S, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 =
      P x + Q x - 2 * Real.sqrt (P x * Q x) := by
    intro x _
    rw [sub_sq, Real.sq_sqrt (hP_nn x), Real.sq_sqrt (hQ_nn x), Real.sqrt_mul (hP_nn x)]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP_sumS, hQ_sumS, ← haff]
  unfold hellingerSq
  ring

/-- Minkowski / `ℓ²` triangle inequality for finite sums. -/
lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hcs := sum_mul_sq_le_sq_mul_sq s a b
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcross : ∑ i ∈ s, a i * b i ≤ Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    calc ∑ i ∈ s, a i * b i
        ≤ |∑ i ∈ s, a i * b i| := le_abs_self _
      _ = Real.sqrt ((∑ i ∈ s, a i * b i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := Real.sqrt_mul ha _
  have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
      (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
    have hterm : ∀ i ∈ s, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 := fun i _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith
  calc Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Translation invariance of Hellinger affinity: `A(shift P a, shift P (a + b)) = A(P, shift P b)`. -/
lemma hellingerAff_shift_add {α : Type*} [AddCommGroup α] (P : α → ℝ) (a b : α) :
    hellingerAff (shift P a) (shift P (a + b)) = hellingerAff P (shift P b) := by
  unfold hellingerAff shift
  rw [← Equiv.tsum_eq (Equiv.addRight a) (fun x => Real.sqrt (P (x - a) * P (x - (a + b))))]
  apply tsum_congr
  intro x
  change Real.sqrt (P (x + a - a) * P (x + a - (a + b))) = Real.sqrt (P x * P (x - b))
  congr 1
  rw [add_sub_cancel_right]
  have h : x + a - (a + b) = x - b := by abel
  rw [h]

lemma hellingerSq_shift_add {α : Type*} [AddCommGroup α] (P : α → ℝ) (a b : α) :
    hellingerSq (shift P a) (shift P (a + b)) = hellingerSq P (shift P b) := by
  unfold hellingerSq; rw [hellingerAff_shift_add]

/-- **Universal Subquadraticity of Squared Hellinger Distance under Shifts**:
For ANY finitely supported probability distribution `P` on `ℤ` and ANY integer shift `e : ℤ`,
`H²(P, shift P e) ≤ e² · H²(P, shift P 1)`. -/
theorem hellingerSq_shift_le_sq_mul_one {P : ℤ → ℝ} {S : Finset ℤ}
    (hP_nn : ∀ x, 0 ≤ P x) (hP_supp : ∀ x, x ∉ S → P x = 0) (hP_sum : ∑ x ∈ S, P x = 1)
    (e : ℤ) :
    hellingerSq P (shift P e) ≤ (e : ℝ) ^ 2 * hellingerSq P (shift P 1) := by
  have hshift_valid : ∀ k : ℤ, ∃ Sk : Finset ℤ,
      (∀ x, x ∉ Sk → shift P k x = 0) ∧ ∑ x ∈ Sk, shift P k x = 1 := by
    intro k
    refine ⟨S.map (Equiv.addRight k).toEmbedding, ?_, ?_⟩
    · intro x hx
      unfold shift
      apply hP_supp
      intro hm
      apply hx
      exact Finset.mem_map.mpr ⟨x - k, hm, sub_add_cancel x k⟩
    · rw [Finset.sum_map]
      have hcongr : ∑ y ∈ S, shift P k ((Equiv.addRight k).toEmbedding y) = ∑ y ∈ S, P y := by
        apply Finset.sum_congr rfl
        intro y _
        change P (y + k - k) = P y
        rw [add_sub_cancel_right]
      rw [hcongr, hP_sum]
  have htri : ∀ a b : ℤ,
      Real.sqrt (2 * hellingerSq P (shift P (a + b))) ≤
        Real.sqrt (2 * hellingerSq P (shift P a)) +
          Real.sqrt (2 * hellingerSq (shift P a) (shift P (a + b))) := by
    intro a b
    obtain ⟨Sa, hSa_supp, hSa_sum⟩ := hshift_valid a
    obtain ⟨Sab, hSab_supp, hSab_sum⟩ := hshift_valid (a + b)
    let U := S ∪ Sa ∪ Sab
    have hS_sub : S ∪ Sab ⊆ U := Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right
    have hSa_sub : S ∪ Sa ⊆ U := Finset.subset_union_left
    have hSab_sub : Sa ∪ Sab ⊆ U := Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
    have h1 : 2 * hellingerSq P (shift P (a + b)) =
        ∑ x ∈ U, (Real.sqrt (P x) - Real.sqrt (shift P (a + b) x)) ^ 2 := by
      rw [two_mul_hellingerSq_eq_sum_sq (Q := shift P (a + b)) hP_nn (fun x => hP_nn _)
        hP_supp hSab_supp hP_sum hSab_sum]
      exact Finset.sum_subset hS_sub fun x _ hx => by
        rw [Finset.mem_union] at hx; push Not at hx
        rw [hP_supp x hx.1, hSab_supp x hx.2]; simp
    have h2 : 2 * hellingerSq P (shift P a) =
        ∑ x ∈ U, (Real.sqrt (P x) - Real.sqrt (shift P a x)) ^ 2 := by
      rw [two_mul_hellingerSq_eq_sum_sq (Q := shift P a) hP_nn (fun x => hP_nn _)
        hP_supp hSa_supp hP_sum hSa_sum]
      exact Finset.sum_subset hSa_sub fun x _ hx => by
        rw [Finset.mem_union] at hx; push Not at hx
        rw [hP_supp x hx.1, hSa_supp x hx.2]; simp
    have h3 : 2 * hellingerSq (shift P a) (shift P (a + b)) =
        ∑ x ∈ U, (Real.sqrt (shift P a x) - Real.sqrt (shift P (a + b) x)) ^ 2 := by
      rw [two_mul_hellingerSq_eq_sum_sq (P := shift P a) (Q := shift P (a + b))
        (fun x => hP_nn _) (fun x => hP_nn _) hSa_supp hSab_supp hSa_sum hSab_sum]
      exact Finset.sum_subset hSab_sub fun x _ hx => by
        rw [Finset.mem_union] at hx; push Not at hx
        rw [hSa_supp x hx.1, hSab_supp x hx.2]; simp
    rw [h1, h2, h3]
    have hsum_eq : ∑ x ∈ U, (Real.sqrt (P x) - Real.sqrt (shift P (a + b) x)) ^ 2 =
        ∑ x ∈ U, ((Real.sqrt (P x) - Real.sqrt (shift P a x)) +
          (Real.sqrt (shift P a x) - Real.sqrt (shift P (a + b) x))) ^ 2 := by
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hsum_eq]
    exact sqrt_sum_add_sq_le U _ _
  have hnat : ∀ n : ℕ,
      Real.sqrt (2 * hellingerSq P (shift P (n : ℤ))) ≤
        (n : ℝ) * Real.sqrt (2 * hellingerSq P (shift P 1)) := by
    intro n
    induction n with
    | zero =>
      have h0 : hellingerSq P (shift P 0) = 0 := by
        unfold hellingerSq hellingerAff shift
        have heq : ∑' x : ℤ, Real.sqrt (P x * P (x - 0)) = ∑ x ∈ S, P x := by
          rw [tsum_eq_sum (s := S) (fun x hx => by rw [hP_supp x hx, zero_mul, Real.sqrt_zero])]
          apply Finset.sum_congr rfl
          intro x _
          rw [sub_zero, ← sq, Real.sqrt_sq (hP_nn x)]
        rw [heq, hP_sum]; ring
      simp [h0]
    | succ k ih =>
      push_cast
      have hstep := htri (k : ℤ) 1
      rw [hellingerSq_shift_add] at hstep
      linarith
  have hnn_nat : ∀ n : ℕ, hellingerSq P (shift P (n : ℤ)) ≤ (n : ℝ) ^ 2 * hellingerSq P (shift P 1) := by
    intro n
    have h1 := hnat n
    have hsq1 : 0 ≤ 2 * hellingerSq P (shift P 1) := by
      obtain ⟨S1, hS1_supp, hS1_sum⟩ := hshift_valid 1
      rw [two_mul_hellingerSq_eq_sum_sq (Q := shift P 1) hP_nn (fun x => hP_nn _)
        hP_supp hS1_supp hP_sum hS1_sum]
      exact Finset.sum_nonneg fun x _ => sq_nonneg _
    have hsqn : 0 ≤ 2 * hellingerSq P (shift P (n : ℤ)) := by
      obtain ⟨Sn, hSn_supp, hSn_sum⟩ := hshift_valid (n : ℤ)
      rw [two_mul_hellingerSq_eq_sum_sq (Q := shift P (n : ℤ)) hP_nn (fun x => hP_nn _)
        hP_supp hSn_supp hP_sum hSn_sum]
      exact Finset.sum_nonneg fun x _ => sq_nonneg _
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt hsqn, mul_pow, Real.sq_sqrt hsq1] at hle
    linarith
  rcases le_total 0 e with he | he
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
    simpa using hnn_nat n
  · conv_lhs => rw [← neg_neg e, hellingerSq_shift_neg]
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr he)
    have hn' : -e = (n : ℤ) := hn
    rw [hn']
    have h := hnn_nat n
    have heR : (n : ℝ) ^ 2 = (e : ℝ) ^ 2 := by
      have hcast : ((n : ℕ) : ℝ) = -(e : ℝ) := by
        have : ((n : ℤ) : ℝ) = ((-e : ℤ) : ℝ) := by exact_mod_cast hn'.symm
        simpa using this
      nlinarith
    rw [heR] at h
    exact h

/-! ### Discrete `u₁ + u₂ + u₃` (`discIH3 m`) Exact Formula & Analytic Hellinger Bound -/

/-- Unnormalized 3-fold convolution count `c_m(x) = #{(a,b,c) ∈ [-m,m]^3 | a + b + c = x}`. -/
def discIH3Count (m : ℕ) (x : ℤ) : ℕ :=
  let k := x.natAbs
  if k ≤ m then 3 * m ^ 2 + 3 * m + 1 - k ^ 2
  else if k ≤ 3 * m then (3 * m + 1 - k) * (3 * m + 2 - k) / 2
  else 0

/-- Discrete Irwin-Hall `d = 3` PMF (`u₁ + u₂ + u₃` for i.i.d. `u_i ~ Unif{-m,...,m}`),
supported strictly on `[-3m, 3m] ⊂ ℤ`. -/
noncomputable def discIH3 (m : ℕ) (x : ℤ) : ℝ :=
  (discIH3Count m x : ℝ) / ((2 * (m : ℝ) + 1) ^ 3)

lemma discIH3_nonneg (m : ℕ) (x : ℤ) : 0 ≤ discIH3 m x := by
  unfold discIH3; positivity

lemma discIH3_supp (m : ℕ) {x : ℤ} (hx : x ∉ Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ))) :
    discIH3 m x = 0 := by
  rw [Finset.mem_Icc] at hx
  unfold discIH3 discIH3Count
  have h1 : ¬ (x.natAbs ≤ m) := by omega
  have h2 : ¬ (x.natAbs ≤ 3 * m) := by omega
  simp [h1, h2]

lemma discIH3Count_even (m : ℕ) (x : ℤ) : discIH3Count m (-x) = discIH3Count m x := by
  unfold discIH3Count; simp

lemma discIH3Count_cast_inner {m k : ℕ} (hk : k ≤ m) :
    (discIH3Count m (k : ℤ) : ℝ) = 3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1 - (k : ℝ) ^ 2 := by
  dsimp only [discIH3Count]
  simp only [Int.natAbs_natCast, hk, ↓reduceIte]
  have hle : k ^ 2 ≤ 3 * m ^ 2 + 3 * m + 1 := by nlinarith
  rw [Nat.cast_sub hle]
  push_cast
  ring

lemma discIH3Count_cast_outer {m k : ℕ} (hk1 : m ≤ k) (hk2 : k ≤ 3 * m + 1) :
    (discIH3Count m (k : ℤ) : ℝ) = ((3 * (m : ℝ) + 1 - (k : ℝ)) * (3 * (m : ℝ) + 2 - (k : ℝ))) / 2 := by
  by_cases hkm : k = m
  · subst hkm
    rw [discIH3Count_cast_inner le_rfl]
    ring
  · by_cases hk3 : k = 3 * m + 1
    · subst hk3
      dsimp only [discIH3Count]
      have h1 : ¬ (3 * m + 1 ≤ m) := by omega
      have h2 : ¬ (3 * m + 1 ≤ 3 * m) := by omega
      simp only [Int.natAbs_natCast, h1, h2, ↓reduceIte, Nat.cast_zero]
      push_cast; ring
    · dsimp only [discIH3Count]
      have h1 : ¬ (k ≤ m) := by omega
      have h2 : k ≤ 3 * m := by omega
      simp only [Int.natAbs_natCast, h1, h2, ↓reduceIte]
      set j : ℕ := 3 * m + 1 - k
      have hprod_even : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
      have hsucc : 3 * m + 2 - k = j + 1 := by omega
      rw [hsucc, Nat.cast_div hprod_even (by norm_num)]
      have hjR : (j : ℝ) = 3 * (m : ℝ) + 1 - (k : ℝ) := by
        dsimp only [j]
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
      push_cast
      rw [hjR]
      ring

/-- Exact sum of squares `6 * ∑ k ∈ range n, k^2 = (n - 1) * n * (2n - 1)` in `ℝ`. -/
lemma six_mul_sum_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Exact 2-fold uniform convolution count: `#{(a, b) ∈ [-m, m]^2 | a + b = y} = max(0, 2m + 1 - |y|)`. -/
lemma conv2_count_eq (m : ℕ) (y : ℤ) :
    (((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
      fun p => p.1 + p.2 = y).card : ℤ) =
      max 0 (2 * (m : ℤ) + 1 - |y|) := by
  have hbij : ((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
      fun p => p.1 + p.2 = y).card =
      (Finset.Icc (max (-(m : ℤ)) (y - (m : ℤ))) (min (m : ℤ) (y + (m : ℤ)))).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter] at hp₁ hp₂
      ext
      · exact h
      · have h' : p₁.1 = p₂.1 := h; omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      refine ⟨(a, y - a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
  rw [hbij, Int.card_Icc]
  have h1 : min (m : ℤ) (y + (m : ℤ)) + 1 - max (-(m : ℤ)) (y - (m : ℤ)) =
      2 * (m : ℤ) + 1 - |y| := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, min_eq_left (by omega), max_eq_right (by omega)]; ring
    · rw [abs_of_nonpos hy, min_eq_right (by omega), max_eq_left (by omega)]; ring
  rw [h1]
  omega

/-- Exact 3-fold uniform convolution identity: `discIH3Count m x` equals the exact number of
triples `(a, b, c) ∈ [-m, m]^3` with `a + b + c = x` (so `discIH3 m` is literally the PMF of
`u₁ + u₂ + u₃` for i.i.d. `u_i ~ Unif{-m, ..., m}`). -/
theorem discIH3Count_eq_conv3 (m : ℕ) (x : ℤ) :
    (discIH3Count m x : ℤ) =
      (((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ
        Finset.Icc (-(m : ℤ)) (m : ℤ)).filter fun t => t.1 + t.2.1 + t.2.2 = x).card : ℤ) := by
  have hsum_conv :
      (((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ
          Finset.Icc (-(m : ℤ)) (m : ℤ)).filter fun t => t.1 + t.2.1 + t.2.2 = x).card : ℤ) =
        ∑ c ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), max 0 (2 * (m : ℤ) + 1 - |x - c|) := by
    let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
    have hcard :
        ((I ×ˢ I ×ˢ I).filter fun t => t.1 + t.2.1 + t.2.2 = x).card =
          ∑ c ∈ I, ((I ×ˢ I).filter fun p => p.1 + p.2 = x - c).card := by
      have hbi : (I ×ˢ I ×ˢ I).filter (fun t => t.1 + t.2.1 + t.2.2 = x) =
          I.biUnion fun c => ((I ×ˢ I).filter fun p => p.1 + p.2 = x - c).map
            ⟨fun p => (p.1, p.2, c), fun p₁ p₂ h => by
              have h1 := (Prod.mk.inj h).1
              have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
              exact Prod.ext h1 h2⟩ := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨ha, hb, hc⟩, hsum⟩
          exact ⟨c, hc, (a, b), ⟨⟨ha, hb⟩, by omega⟩, rfl⟩
        · rintro ⟨c', hc', ⟨a', b'⟩, ⟨⟨ha', hb'⟩, hsum'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
          exact ⟨⟨ha', hb', hc'⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro c _
        rw [Finset.card_map]
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_map.mp ht1 with ⟨p₁, _, rfl⟩
        rcases Finset.mem_map.mp ht2 with ⟨p₂, _, hEq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    exact conv2_count_eq m (x - c)
  rw [hsum_conv]
  -- By symmetry, reduce to x ≥ 0
  suffices hnonneg : ∀ k : ℕ,
      (discIH3Count m (k : ℤ) : ℤ) =
        ∑ c ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), max 0 (2 * (m : ℤ) + 1 - |(k : ℤ) - c|) by
    rcases le_total 0 x with hx | hx
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      exact hnonneg k
    · rw [← discIH3Count_even m x]
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hx)
      have hk' : -x = (k : ℤ) := hk
      rw [hk', hnonneg k]
      refine Finset.sum_nbij (fun c => -c) ?_ ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_Icc] at hc ⊢; omega
      · intro c₁ _ c₂ _ h; have h' : -c₁ = -c₂ := h; omega
      · intro c hc; simp only [Finset.mem_coe, Finset.mem_Icc] at hc
        exact ⟨-c, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by change -(-c) = c; omega⟩
      · intro c _
        have h1 : (k : ℤ) - c = -(x - -c) := by omega
        rw [h1, abs_neg]
  intro k
  by_cases hkm : k ≤ m
  · have hcast : (discIH3Count m (k : ℤ) : ℤ) = 3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) + 1 - (k : ℤ) ^ 2 := by
      have hR := discIH3Count_cast_inner hkm
      have : ((discIH3Count m (k : ℤ) : ℤ) : ℝ) =
          ((3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) + 1 - (k : ℤ) ^ 2 : ℤ) : ℝ) := by
        push_cast; exact hR
      exact_mod_cast this
    rw [hcast]
    have hsplit : Finset.Icc (-(m : ℤ)) (m : ℤ) =
        Finset.Icc (-(m : ℤ)) (k : ℤ) ∪ Finset.Icc ((k : ℤ) + 1) (m : ℤ) := by
      ext c; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit, Finset.sum_union]
    · have hleft : ∑ c ∈ Finset.Icc (-(m : ℤ)) (k : ℤ),
            max 0 (2 * (m : ℤ) + 1 - |(k : ℤ) - c|) =
          ∑ j ∈ Finset.range (m + k + 1), (2 * (m : ℤ) + 1 - (j : ℤ)) := by
        refine Finset.sum_nbij (fun c => ((k : ℤ) - c).toNat) ?_ ?_ ?_ ?_
        · intro c hc; simp only [Finset.mem_Icc, Finset.mem_range] at hc ⊢; omega
        · intro c₁ hc₁ c₂ hc₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
          have h' : ((k : ℤ) - c₁).toNat = ((k : ℤ) - c₂).toNat := h; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨(k : ℤ) - (j : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by change ((k : ℤ) - ((k : ℤ) - (j : ℤ))).toNat = j; omega⟩
        · intro c hc; simp only [Finset.mem_Icc] at hc
          rw [abs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), max_eq_right (by omega)]
      have hright : ∑ c ∈ Finset.Icc ((k : ℤ) + 1) (m : ℤ),
            max 0 (2 * (m : ℤ) + 1 - |(k : ℤ) - c|) =
          ∑ j ∈ Finset.range (m - k), (2 * (m : ℤ) - (j : ℤ)) := by
        refine Finset.sum_nbij (fun c => (c - (k : ℤ) - 1).toNat) ?_ ?_ ?_ ?_
        · intro c hc; simp only [Finset.mem_Icc, Finset.mem_range] at hc ⊢; omega
        · intro c₁ hc₁ c₂ hc₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
          have h' : (c₁ - (k : ℤ) - 1).toNat = (c₂ - (k : ℤ) - 1).toNat := h; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨(k : ℤ) + 1 + (j : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by change ((k : ℤ) + 1 + (j : ℤ) - (k : ℤ) - 1).toNat = j; omega⟩
        · intro c hc; simp only [Finset.mem_Icc] at hc
          rw [abs_of_neg (by omega), Int.toNat_of_nonneg (by omega), max_eq_right (by omega)]
          ring
      have hlin : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ r ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
      rw [hleft, hright, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
        nsmul_eq_mul, nsmul_eq_mul]
      have hl1 := hlin (m + k + 1)
      have hl2 := hlin (m - k)
      have hsub_cast : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := Int.ofNat_sub hkm
      rw [hsub_cast] at hl2 ⊢
      push_cast at hl1 ⊢
      linarith
    · rw [Finset.disjoint_left]; intro c hc1 hc2; simp only [Finset.mem_Icc] at hc1 hc2; omega
  · by_cases hk3 : k ≤ 3 * m
    · have hcast : 2 * (discIH3Count m (k : ℤ) : ℤ) =
          (3 * (m : ℤ) + 1 - (k : ℤ)) * (3 * (m : ℤ) + 2 - (k : ℤ)) := by
        have hR := discIH3Count_cast_outer (by omega : m ≤ k) (by omega)
        have : ((2 * (discIH3Count m (k : ℤ) : ℤ) : ℤ) : ℝ) =
            (((3 * (m : ℤ) + 1 - (k : ℤ)) * (3 * (m : ℤ) + 2 - (k : ℤ)) : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      have hsplit : Finset.Icc (-(m : ℤ)) (m : ℤ) =
          Finset.Icc (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) - 1) ∪
            Finset.Icc ((k : ℤ) - 2 * (m : ℤ)) (m : ℤ) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_union]
      · have hzero : ∑ c ∈ Finset.Icc (-(m : ℤ)) ((k : ℤ) - 2 * (m : ℤ) - 1),
            max 0 (2 * (m : ℤ) + 1 - |(k : ℤ) - c|) = 0 := by
          apply Finset.sum_eq_zero
          intro c hc; simp only [Finset.mem_Icc] at hc
          rw [abs_of_nonneg (by omega), max_eq_left (by omega)]
        have hpos : ∑ c ∈ Finset.Icc ((k : ℤ) - 2 * (m : ℤ)) (m : ℤ),
              max 0 (2 * (m : ℤ) + 1 - |(k : ℤ) - c|) =
            ∑ j ∈ Finset.range (3 * m + 1 - k), ((j : ℤ) + 1) := by
          refine Finset.sum_nbij (fun c => (c - ((k : ℤ) - 2 * (m : ℤ))).toNat) ?_ ?_ ?_ ?_
          · intro c hc; simp only [Finset.mem_Icc, Finset.mem_range] at hc ⊢; omega
          · intro c₁ hc₁ c₂ hc₂ h
            simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
            have h' : (c₁ - ((k : ℤ) - 2 * (m : ℤ))).toNat = (c₂ - ((k : ℤ) - 2 * (m : ℤ))).toNat := h
            omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨(k : ℤ) - 2 * (m : ℤ) + (j : ℤ),
              Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by change ((k : ℤ) - 2 * (m : ℤ) + (j : ℤ) - ((k : ℤ) - 2 * (m : ℤ))).toNat = j; omega⟩
          · intro c hc; simp only [Finset.mem_Icc] at hc
            rw [abs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), max_eq_right (by omega)]
            ring
        have hlin : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, ((j : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by
          intro n
          induction n with
          | zero => simp
          | succ r ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
        rw [hzero, zero_add, hpos]
        have hl := hlin (3 * m + 1 - k)
        have hsub_cast : ((3 * m + 1 - k : ℕ) : ℤ) = 3 * (m : ℤ) + 1 - (k : ℤ) := by
          rw [Int.ofNat_sub (by omega)]; push_cast; ring
        rw [hsub_cast] at hl
        linarith
      · rw [Finset.disjoint_left]; intro c hc1 hc2; simp only [Finset.mem_Icc] at hc1 hc2; omega
    · have h0 : discIH3Count m (k : ℤ) = 0 := by
        unfold discIH3Count; simp [hkm, hk3]
      rw [h0, Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      intro c hc; simp only [Finset.mem_Icc] at hc
      rw [abs_of_nonneg (by omega), max_eq_left (by omega)]

/-- Exact normalization `∑ x ∈ [-3m, 3m], discIH3 m x = 1`. -/
theorem discIH3_sum_eq_one (m : ℕ) :
    ∑ x ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ)), discIH3 m x = 1 := by
  unfold discIH3
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hden : ((2 * (m : ℝ) + 1) ^ 3) ≠ 0 := by positivity
  rw [mul_inv_eq_one₀ hden]
  have hsym : ∑ x ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ)), (discIH3Count m x : ℝ) =
      (discIH3Count m 0 : ℝ) +
        2 * ∑ k ∈ Finset.Icc 1 (3 * m), (discIH3Count m (k : ℤ) : ℝ) := by
    let embPos : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
    let embNeg : ℕ ↪ ℤ := ⟨fun k : ℕ => -(k : ℤ), fun a b h => by
      have h' : -(a : ℤ) = -(b : ℤ) := h; omega⟩
    have hsplit : Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ)) =
        insert (0 : ℤ) ((Finset.Icc (1 : ℕ) (3 * m)).map embPos ∪
          (Finset.Icc (1 : ℕ) (3 * m)).map embNeg) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
      constructor
      · intro hx
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · right; right
          refine ⟨x.natAbs, ⟨by omega, by omega⟩, ?_⟩
          change -(x.natAbs : ℤ) = x; omega
        · left; rfl
        · right; left
          refine ⟨x.natAbs, ⟨by omega, by omega⟩, ?_⟩
          change (x.natAbs : ℤ) = x; omega
      · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
        · omega
        · change -(3 * (m : ℤ)) ≤ (k : ℤ) ∧ (k : ℤ) ≤ 3 * (m : ℤ); omega
        · change -(3 * (m : ℤ)) ≤ -(k : ℤ) ∧ -(k : ℤ) ≤ 3 * (m : ℤ); omega
    rw [hsplit, Finset.sum_insert, Finset.sum_union, Finset.sum_map, Finset.sum_map]
    · have hneg : ∑ k ∈ Finset.Icc 1 (3 * m), (discIH3Count m (embNeg k) : ℝ) =
          ∑ k ∈ Finset.Icc 1 (3 * m), (discIH3Count m (embPos k) : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        change (discIH3Count m (-(k : ℤ)) : ℝ) = (discIH3Count m (k : ℤ) : ℝ)
        rw [discIH3Count_even]
      rw [hneg]
      change (discIH3Count m 0 : ℝ) +
          (∑ k ∈ Finset.Icc 1 (3 * m), (discIH3Count m (k : ℤ) : ℝ) +
            ∑ k ∈ Finset.Icc 1 (3 * m), (discIH3Count m (k : ℤ) : ℝ)) = _
      ring
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨k₁, hk1, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨k₂, hk2, h⟩
      simp only [Finset.mem_Icc] at hk1 hk2
      have h' : -(k₂ : ℤ) = (k₁ : ℤ) := h
      omega
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_Icc]
      rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · have h' : (k : ℤ) = 0 := h; omega
      · have h' : -(k : ℤ) = 0 := h; omega
  rw [hsym]
  have h0 : (discIH3Count m 0 : ℝ) = 3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1 := by
    simpa using discIH3Count_cast_inner (m := m) (k := 0) (Nat.zero_le m)
  have hsplit_k : ∑ k ∈ Finset.Icc 1 (3 * m), (discIH3Count m (k : ℤ) : ℝ) =
      (∑ k ∈ Finset.Icc 1 m, (discIH3Count m (k : ℤ) : ℝ)) +
        (∑ k ∈ Finset.Icc (m + 1) (3 * m), (discIH3Count m (k : ℤ) : ℝ)) := by
    have hu : Finset.Icc 1 (3 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (3 * m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hu, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hinner : ∑ k ∈ Finset.Icc 1 m, (discIH3Count m (k : ℤ) : ℝ) =
      (m : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1) -
        ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1)) / 6 := by
    have hcongr : ∀ k ∈ Finset.Icc 1 m,
        (discIH3Count m (k : ℤ) : ℝ) = 3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1 - (k : ℝ) ^ 2 :=
      fun k hk => discIH3Count_cast_inner (Finset.mem_Icc.mp hk).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    have hsq : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 = ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 2 := by
      have hu : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hu, Finset.sum_insert (by simp)]
      simp
    rw [hsq]
    have h6 := six_mul_sum_sq (m + 1)
    push_cast at h6
    have hcard : m + 1 - 1 = m := by omega
    rw [hcard, nsmul_eq_mul]
    linarith
  have houter : ∑ k ∈ Finset.Icc (m + 1) (3 * m), (discIH3Count m (k : ℤ) : ℝ) =
      ((2 * (m : ℝ)) * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) / 6 := by
    have hbij : ∑ k ∈ Finset.Icc (m + 1) (3 * m), (discIH3Count m (k : ℤ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 (2 * m), ((j : ℝ) * ((j : ℝ) + 1)) / 2 := by
      refine Finset.sum_nbij (fun k => 3 * m + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        have h' : 3 * m + 1 - k₁ = 3 * m + 1 - k₂ := h
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨3 * m + 1 - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by change 3 * m + 1 - (3 * m + 1 - j) = j; omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [discIH3Count_cast_outer (by omega) (by omega)]
        have hj : ((3 * m + 1 - k : ℕ) : ℝ) = 3 * (m : ℝ) + 1 - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hj]
        ring
    rw [hbij]
    have hrange : ∑ j ∈ Finset.Icc 1 (2 * m), ((j : ℝ) * ((j : ℝ) + 1)) / 2 =
        ∑ j ∈ Finset.range (2 * m + 1), ((j : ℝ) ^ 2 + (j : ℝ)) / 2 := by
      have hu : Finset.range (2 * m + 1) = insert 0 (Finset.Icc 1 (2 * m)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hu, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        zero_div, zero_add]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hrange]
    have hsplit_r : ∑ j ∈ Finset.range (2 * m + 1), ((j : ℝ) ^ 2 + (j : ℝ)) / 2 =
        (∑ j ∈ Finset.range (2 * m + 1), (j : ℝ) ^ 2) / 2 +
          (∑ j ∈ Finset.range (2 * m + 1), (j : ℝ)) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, add_mul]
    rw [hsplit_r]
    have h6 := six_mul_sum_sq (2 * m + 1)
    have hlin : 2 * ∑ j ∈ Finset.range (2 * m + 1), (j : ℝ) = (2 * (m : ℝ)) * (2 * (m : ℝ) + 1) := by
      have := Finset.sum_range_id_mul_two (2 * m + 1)
      have hR : ((∑ i ∈ Finset.range (2 * m + 1), i) * 2 : ℝ) =
          (((2 * m + 1) * (2 * m + 1 - 1) : ℕ) : ℝ) := by exact_mod_cast this
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub] at hR
      push_cast at hR ⊢
      linarith
    push_cast at h6
    linarith
  rw [h0, hsplit_k, hinner, houter]
  ring

/-- Helper: FTC + Cauchy-Schwarz bound on `(√(A - (k-1)^2) - √(A - k^2))^2` for `k ≤ m`. -/
lemma discIH3_inner_step_le {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
        Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2 ≤
      ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ),
        t ^ 2 / ((3 / 4 : ℝ) * (2 * (m : ℝ) + 1) ^ 2 - t ^ 2) := by
  set A : ℝ := 3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + 1
  set B : ℝ := (3 / 4 : ℝ) * (2 * (m : ℝ) + 1) ^ 2
  have hAB : B < A := by dsimp only [A, B]; nlinarith
  have h1 : (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) = A - ((k - 1 : ℕ) : ℝ) ^ 2 :=
    discIH3Count_cast_inner (by omega)
  have h2 : (discIH3Count m (k : ℤ) : ℝ) = A - (k : ℝ) ^ 2 :=
    discIH3Count_cast_inner hkm
  rw [h1, h2]
  have ha_le_b : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hlen : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub hk1]; push_cast; ring
  have hA_pos : ∀ t ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ), 0 < A - t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le ha_le_b] at ht
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht.1
    have htm : t ≤ (m : ℝ) := le_trans ht.2 (by exact_mod_cast hkm)
    have ht2 : t ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    dsimp only [A]; nlinarith
  have hB_pos : ∀ t ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ), 0 < B - t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le ha_le_b] at ht
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht.1
    have htm : t ≤ (m : ℝ) := le_trans ht.2 (by exact_mod_cast hkm)
    have ht2 : t ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    dsimp only [B]; nlinarith
  have hderiv : ∀ t ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ),
      HasDerivAt (fun x => -Real.sqrt (A - x ^ 2)) (t / Real.sqrt (A - t ^ 2)) t := by
    intro t ht
    have hsub : HasDerivAt (fun x : ℝ => A - x ^ 2) (-(2 * t)) t := by
      have h := (hasDerivAt_const t A).fun_sub ((hasDerivAt_id' t).fun_pow 2)
      have hd : (0 : ℝ) - ↑(2 : ℕ) * t ^ (2 - 1) * 1 = -(2 * t) := by push_cast; ring
      rwa [hd] at h
    have hsq := (hsub.sqrt (ne_of_gt (hA_pos t ht))).neg
    have hd : -(-(2 * t) / (2 * Real.sqrt (A - t ^ 2))) = t / Real.sqrt (A - t ^ 2) := by ring
    rwa [hd] at hsq
  have hcont_f : ContinuousOn (fun t : ℝ => t / Real.sqrt (A - t ^ 2))
      (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
    apply ContinuousOn.div continuousOn_id
    · exact ContinuousOn.sqrt (by fun_prop)
    · intro t ht; exact ne_of_gt (Real.sqrt_pos.mpr (hA_pos t ht))
  have hftc : Real.sqrt (A - ((k - 1 : ℕ) : ℝ) ^ 2) - Real.sqrt (A - (k : ℝ) ^ 2) =
      ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), t / Real.sqrt (A - t ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_f.intervalIntegrable
    linarith
  rw [hftc]
  -- Interval Cauchy-Schwarz: (∫_{k-1}^k g)^2 ≤ ∫_{k-1}^k g^2 (length is 1)
  set g : ℝ → ℝ := fun t => t / Real.sqrt (A - t ^ 2)
  set I1 : ℝ := ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t
  have hint_g : IntervalIntegrable g volume ((k - 1 : ℕ) : ℝ) (k : ℝ) := hcont_f.intervalIntegrable
  have hint_g2 : IntervalIntegrable (fun t => g t ^ 2) volume ((k - 1 : ℕ) : ℝ) (k : ℝ) :=
    (hcont_f.pow 2).intervalIntegrable
  have hcs : I1 ^ 2 ≤ ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t ^ 2 := by
    have hnn : 0 ≤ ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (g t - I1) ^ 2 :=
      intervalIntegral.integral_nonneg ha_le_b fun t _ => sq_nonneg _
    have hexp : ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (g t - I1) ^ 2 =
        (∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), g t ^ 2) - 2 * I1 * I1 + I1 ^ 2 * 1 := by
      have hsub_eq : (fun t => (g t - I1) ^ 2) =
          (fun t => g t ^ 2 - (2 * I1) * g t + I1 ^ 2) := by ext t; ring
      rw [hsub_eq, intervalIntegral.integral_add (hint_g2.sub (hint_g.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hint_g2 (hint_g.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hlen]
      ring
    linarith
  have hcont_B : ContinuousOn (fun t : ℝ => t ^ 2 / (B - t ^ 2))
      (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht; exact ne_of_gt (hB_pos t ht)
  apply le_trans hcs
  apply intervalIntegral.integral_mono_on ha_le_b hint_g2 hcont_B.intervalIntegrable
  intro t ht
  have htu : t ∈ Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ) := by rw [Set.uIcc_of_le ha_le_b]; exact ht
  dsimp only [g]
  rw [div_pow, Real.sq_sqrt (hA_pos t htu).le]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (hB_pos t htu) (by linarith)

/-- Outer step bound for `j ≥ 1`:
`((j + 1) / 2) * (√(j + 2) - √j)^2 ≤ 1 / 2 + (1 / 8) * (1 / (j + 1/4) - 1 / (j + 5/4))`. -/
lemma discIH3_outer_step_le {j : ℕ} (hj : 1 ≤ j) :
    (((j : ℝ) + 1) / 2) * (Real.sqrt ((j : ℝ) + 2) - Real.sqrt (j : ℝ)) ^ 2 ≤
      1 / 2 + (1 / 8 : ℝ) * (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4)) := by
  set x : ℝ := (j : ℝ) + 1
  have hx1 : (2 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hrad_pos : 0 < x ^ 2 - 1 := by nlinarith
  have hsum_pos : 0 < Real.sqrt (x + 1) + Real.sqrt (x - 1) := by
    have h1 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
    linarith [Real.sqrt_nonneg (x - 1)]
  have hdiff : Real.sqrt ((j : ℝ) + 2) - Real.sqrt (j : ℝ) =
      2 / (Real.sqrt (x + 1) + Real.sqrt (x - 1)) := by
    have h1 : (j : ℝ) + 2 = x + 1 := by dsimp only [x]; ring
    have h2 : (j : ℝ) = x - 1 := by dsimp only [x]; ring
    rw [h1, h2, eq_div_iff (ne_of_gt hsum_pos)]
    have hs1 := Real.sq_sqrt (by linarith : 0 ≤ x + 1)
    have hs2 := Real.sq_sqrt (by linarith : 0 ≤ x - 1)
    nlinarith
  have hsq_sum : (Real.sqrt (x + 1) + Real.sqrt (x - 1)) ^ 2 =
      2 * (x + Real.sqrt (x ^ 2 - 1)) := by
    have hprod : (x + 1) * (x - 1) = x ^ 2 - 1 := by ring
    rw [add_sq, Real.sq_sqrt (by linarith : 0 ≤ x + 1), Real.sq_sqrt (by linarith : 0 ≤ x - 1),
      ← hprod, Real.sqrt_mul (by linarith : 0 ≤ x + 1)]
    ring
  have hden_pos : 0 < x + Real.sqrt (x ^ 2 - 1) := by positivity
  have hlhs : (((j : ℝ) + 1) / 2) * (Real.sqrt ((j : ℝ) + 2) - Real.sqrt (j : ℝ)) ^ 2 =
      1 / 2 + 1 / (2 * (x + Real.sqrt (x ^ 2 - 1)) ^ 2) := by
    rw [hdiff, div_pow, hsq_sum]
    have hx_eq : (j : ℝ) + 1 = x := rfl
    rw [hx_eq]
    have hsq_rad := Real.sq_sqrt hrad_pos.le
    field_simp [ne_of_gt hden_pos]
    nlinarith
  rw [hlhs]
  have hrad_ge : x - 1 / 2 ≤ Real.sqrt (x ^ 2 - 1) := by
    have hsq : (x - 1 / 2) ^ 2 ≤ x ^ 2 - 1 := by nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ x - 1 / 2)]
    exact Real.sqrt_le_sqrt hsq
  have hden_ge : 4 * ((j : ℝ) + 1 / 4) * ((j : ℝ) + 5 / 4) ≤ (x + Real.sqrt (x ^ 2 - 1)) ^ 2 := by
    have h1 : 2 * x - 1 / 2 ≤ x + Real.sqrt (x ^ 2 - 1) := by linarith
    have h2 : (2 * x - 1 / 2) ^ 2 ≤ (x + Real.sqrt (x ^ 2 - 1)) ^ 2 := by nlinarith
    dsimp only [x] at h2 ⊢
    nlinarith
  have hrhs_eq : (1 / 8 : ℝ) * (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4)) =
      1 / (2 * (4 * ((j : ℝ) + 1 / 4) * ((j : ℝ) + 5 / 4))) := by
    have h1 : (j : ℝ) + 1 / 4 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 5 / 4 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [hrhs_eq]
  have hpos_low : 0 < 2 * (4 * ((j : ℝ) + 1 / 4) * ((j : ℝ) + 5 / 4)) := by positivity
  have hdiv : 1 / (2 * (x + Real.sqrt (x ^ 2 - 1)) ^ 2) ≤
      1 / (2 * (4 * ((j : ℝ) + 1 / 4) * ((j : ℝ) + 5 / 4))) :=
    div_le_div_of_nonneg_left (by norm_num) hpos_low (by linarith)
  linarith

/-- Convexity lower bound on `∫_u^1 t^2 / (3 - t^2) dt` via tangent line at midpoint `(u + 1)/2`. -/
lemma integral_inner_tail_ge_midpoint {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) * (((u + 1) / 2) ^ 2 / (3 - ((u + 1) / 2) ^ 2)) ≤
      ∫ t in u..1, t ^ 2 / (3 - t ^ 2) := by
  set c : ℝ := (u + 1) / 2
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith
  have hden_c : 0 < 3 - c ^ 2 := by nlinarith
  let lin : ℝ → ℝ := fun t => c ^ 2 / (3 - c ^ 2) + (6 * c / (3 - c ^ 2) ^ 2) * (t - c)
  have hint_lin : ∫ t in u..1, lin t = (1 - u) * (c ^ 2 / (3 - c ^ 2)) := by
    have hderiv : ∀ t ∈ Set.uIcc u 1,
        HasDerivAt (fun x => (c ^ 2 / (3 - c ^ 2)) * x + (3 * c / (3 - c ^ 2) ^ 2) * (x - c) ^ 2)
          (lin t) t := by
      intro t _
      have h1 : HasDerivAt (fun x => (c ^ 2 / (3 - c ^ 2)) * x) (c ^ 2 / (3 - c ^ 2)) t := by
        have h := (hasDerivAt_id' t).const_mul (c ^ 2 / (3 - c ^ 2))
        have hd : c ^ 2 / (3 - c ^ 2) * 1 = c ^ 2 / (3 - c ^ 2) := mul_one _
        rwa [hd] at h
      have h2 : HasDerivAt (fun x => (x - c) ^ 2) (2 * (t - c)) t := by
        have hs : HasDerivAt (fun x => x - c) 1 t := by
          have h := (hasDerivAt_id' t).fun_sub (hasDerivAt_const t c)
          have hd : (1 : ℝ) - 0 = 1 := by ring
          rwa [hd] at h
        have hp := hs.fun_pow 2
        have hd : ↑(2 : ℕ) * (t - c) ^ (2 - 1) * 1 = 2 * (t - c) := by push_cast; ring
        rwa [hd] at hp
      have h3 := h1.fun_add (h2.const_mul (3 * c / (3 - c ^ 2) ^ 2))
      have hd : c ^ 2 / (3 - c ^ 2) + 3 * c / (3 - c ^ 2) ^ 2 * (2 * (t - c)) = lin t := by
        dsimp only [lin]; ring
      rwa [hd] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous lin).intervalIntegrable _ _)]
    dsimp only [c]; ring
  rw [← hint_lin]
  have hcont_rhs : ContinuousOn (fun t : ℝ => t ^ 2 / (3 - t ^ 2)) (Set.uIcc u 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    have ht0 : 0 ≤ t := le_trans hu0 ht.1
    nlinarith [ht.2]
  apply intervalIntegral.integral_mono_on hu1 ((by fun_prop : Continuous lin).intervalIntegrable _ _)
    hcont_rhs.intervalIntegrable
  intro t ht
  have ht0 : 0 ≤ t := le_trans hu0 ht.1
  have hden_t : 0 < 3 - t ^ 2 := by nlinarith [ht.2]
  have hdiff : t ^ 2 / (3 - t ^ 2) - lin t =
      3 * (t - c) ^ 2 * (3 + 2 * t * c + c ^ 2) / ((3 - t ^ 2) * (3 - c ^ 2) ^ 2) := by
    dsimp only [lin]
    field_simp [ne_of_gt hden_t, ne_of_gt hden_c]
    ring
  have hnn : 0 ≤ 3 * (t - c) ^ 2 * (3 + 2 * t * c + c ^ 2) / ((3 - t ^ 2) * (3 - c ^ 2) ^ 2) := by
    positivity
  linarith

/-- **Theorem 3b (Exact Analytic Discrete `u₁ + u₂ + u₃` Hellinger Bound for ALL `m ≥ 1, e : ℤ`)**:
For every `m ≥ 1` and every shift `e : ℤ`, the discrete 3-fold uniform convolution `discIH3 m`
(supported on `[-3m, 3m]`) satisfies
`H²(discIH3 m, shift (discIH3 m) e) ≤ (I(IH_3) / (8 (3m + 1)²)) · e²`,
with the **exact** continuous Irwin-Hall `d = 3` Fisher constant `I(IH_3) = (9√3/2) log(2 + √3)`. -/
theorem discIH3_hellingerSq_le (m : ℕ) (hm : 1 ≤ m) (e : ℤ) :
    hellingerSq (discIH3 m) (shift (discIH3 m) e) ≤
      (ih3FisherConst / (8 * (3 * (m : ℝ) + 1) ^ 2)) * (e : ℝ) ^ 2 := by
  have hsub := hellingerSq_shift_le_sq_mul_one (S := Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ)))
    (discIH3_nonneg m) (fun x hx => discIH3_supp m hx) (discIH3_sum_eq_one m) e
  suffices h1 : hellingerSq (discIH3 m) (shift (discIH3 m) 1) ≤
      ih3FisherConst / (8 * (3 * (m : ℝ) + 1) ^ 2) by
    have hnn : (0 : ℝ) ≤ (e : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  -- Step 1: Rewrite H²(discIH3 m, shift 1) as ∑_{k=1}^{3m+1} (√c(k-1) - √c(k))² / (2m+1)³
  set N : ℝ := 2 * (m : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN3_pos : 0 < N ^ 3 := by positivity
  have hh2_eq : hellingerSq (discIH3 m) (shift (discIH3 m) 1) =
      (∑ k ∈ Finset.Icc 1 (3 * m + 1),
        (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
          Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2) / N ^ 3 := by
    set S₀ := Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ))
    set S₁ := Finset.Icc (-(3 * (m : ℤ)) + 1) (3 * (m : ℤ) + 1)
    have hS1_supp : ∀ x, x ∉ S₁ → shift (discIH3 m) 1 x = 0 := by
      intro x hx
      unfold shift
      apply discIH3_supp m
      intro hm'
      apply hx
      simp only [S₁, Finset.mem_Icc] at hm' ⊢
      omega
    have hS1_sum : ∑ x ∈ S₁, shift (discIH3 m) 1 x = 1 := by
      have hbij : ∑ x ∈ S₁, shift (discIH3 m) 1 x = ∑ y ∈ S₀, discIH3 m y := by
        refine Finset.sum_nbij (fun x => x - 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [S₁, S₀, Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; have h' : x₁ - 1 = x₂ - 1 := h; omega
        · intro y hy
          simp only [S₀, Finset.mem_coe, Finset.mem_Icc] at hy
          exact ⟨y + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by change y + 1 - 1 = y; omega⟩
        · intro x _; rfl
      rw [hbij]; exact discIH3_sum_eq_one m
    have h2 := two_mul_hellingerSq_eq_sum_sq (Q := shift (discIH3 m) 1)
      (discIH3_nonneg m) (fun x => discIH3_nonneg m (x - 1))
      (fun x hx => discIH3_supp m hx) hS1_supp (discIH3_sum_eq_one m) hS1_sum
    have hU : S₀ ∪ S₁ = Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ) + 1) := by
      ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hU] at h2
    let emb1 : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
    let emb2 : ℕ ↪ ℤ := ⟨fun k : ℕ => 1 - (k : ℤ), fun a b h => by
      have h' : 1 - (a : ℤ) = 1 - (b : ℤ) := h; omega⟩
    have hsplit : Finset.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ) + 1) =
        (Finset.Icc (1 : ℕ) (3 * m + 1)).map emb1 ∪
          (Finset.Icc (1 : ℕ) (3 * m + 1)).map emb2 := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_map]
      constructor
      · intro hx
        by_cases hpos : 1 ≤ x
        · left; refine ⟨x.natAbs, ⟨by omega, by omega⟩, by change (x.natAbs : ℤ) = x; omega⟩
        · right; refine ⟨(1 - x).natAbs, ⟨by omega, by omega⟩, by change 1 - ((1 - x).natAbs : ℤ) = x; omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · change -(3 * (m : ℤ)) ≤ (k : ℤ) ∧ (k : ℤ) ≤ 3 * (m : ℤ) + 1; omega
        · change -(3 * (m : ℤ)) ≤ 1 - (k : ℤ) ∧ 1 - (k : ℤ) ≤ 3 * (m : ℤ) + 1; omega
    rw [hsplit, Finset.sum_union] at h2
    · rw [Finset.sum_map, Finset.sum_map] at h2
      have hsym_term : ∀ k ∈ Finset.Icc 1 (3 * m + 1),
          (Real.sqrt (discIH3 m (emb2 k)) - Real.sqrt (shift (discIH3 m) 1 (emb2 k))) ^ 2 =
          (Real.sqrt (discIH3 m (emb1 k)) - Real.sqrt (shift (discIH3 m) 1 (emb1 k))) ^ 2 := by
        intro k _
        change (Real.sqrt (discIH3 m (1 - (k : ℤ))) - Real.sqrt (shift (discIH3 m) 1 (1 - (k : ℤ)))) ^ 2 =
          (Real.sqrt (discIH3 m (k : ℤ)) - Real.sqrt (shift (discIH3 m) 1 (k : ℤ))) ^ 2
        unfold shift discIH3
        have h1 : 1 - (k : ℤ) - 1 = -(k : ℤ) := by ring
        have h2' : 1 - (k : ℤ) = -((k : ℤ) - 1) := by ring
        rw [h1, h2', discIH3Count_even, discIH3Count_even]
        ring
      have hpos_term : ∀ k ∈ Finset.Icc 1 (3 * m + 1),
          (Real.sqrt (discIH3 m (emb1 k)) - Real.sqrt (shift (discIH3 m) 1 (emb1 k))) ^ 2 =
          (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
            Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2 / N ^ 3 := by
        intro k hk
        change (Real.sqrt (discIH3 m (k : ℤ)) - Real.sqrt (shift (discIH3 m) 1 (k : ℤ))) ^ 2 = _
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        unfold shift discIH3
        have hsub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
        rw [hsub, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
          ← sub_div, div_pow, Real.sq_sqrt hN3_pos.le]
        ring
      have hsum_eq : ∑ k ∈ Finset.Icc 1 (3 * m + 1),
            (Real.sqrt (discIH3 m (emb2 k)) - Real.sqrt (shift (discIH3 m) 1 (emb2 k))) ^ 2 =
          ∑ k ∈ Finset.Icc 1 (3 * m + 1),
            (Real.sqrt (discIH3 m (emb1 k)) - Real.sqrt (shift (discIH3 m) 1 (emb1 k))) ^ 2 :=
        Finset.sum_congr rfl hsym_term
      rw [hsum_eq, Finset.sum_congr rfl hpos_term] at h2
      simp_rw [div_eq_mul_inv] at h2 ⊢
      rw [← Finset.sum_mul] at h2
      linarith
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨k₁, hk1, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨k₂, hk2, h⟩
      simp only [Finset.mem_Icc] at hk1 hk2
      have h' : 1 - (k₂ : ℤ) = (k₁ : ℤ) := h
      omega
  rw [hh2_eq, div_le_iff₀ hN3_pos]
  -- Split sum into inner [1, m] and outer [m + 1, 3m + 1]
  have hsplit_sum :
      ∑ k ∈ Finset.Icc 1 (3 * m + 1),
          (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
            Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2 =
        (∑ k ∈ Finset.Icc 1 m,
          (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
            Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2) +
        (∑ k ∈ Finset.Icc (m + 1) (3 * m + 1),
          (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
            Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2) := by
    have hu : Finset.Icc 1 (3 * m + 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (3 * m + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hu, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit_sum]
  -- Step 2: Outer sum upper bound: ≤ m + 1 + 1/10 - 1 / (8 * (2m + 5/4))
  have houter_ub :
      ∑ k ∈ Finset.Icc (m + 1) (3 * m + 1),
          (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
            Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2 ≤
        (m : ℝ) + 1 + 1 / 10 - 1 / (8 * (2 * (m : ℝ) + 5 / 4)) := by
    have hbij : ∑ k ∈ Finset.Icc (m + 1) (3 * m + 1),
          (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
            Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2 =
        ∑ j ∈ Finset.range (2 * m + 1),
          (((j : ℝ) + 1) / 2) * (Real.sqrt ((j : ℝ) + 2) - Real.sqrt (j : ℝ)) ^ 2 := by
      refine Finset.sum_nbij (fun k => 3 * m + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        have h' : 3 * m + 1 - k₁ = 3 * m + 1 - k₂ := h; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨3 * m + 1 - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by change 3 * m + 1 - (3 * m + 1 - j) = j; omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [discIH3Count_cast_outer (by omega) (by omega),
          discIH3Count_cast_outer (by omega) (by omega)]
        set j : ℕ := 3 * m + 1 - k
        have hjR : (j : ℝ) = 3 * (m : ℝ) + 1 - (k : ℝ) := by
          dsimp only [j]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hkm1]
        have harg1 : (3 * (m : ℝ) + 1 - ((k : ℝ) - 1)) * (3 * (m : ℝ) + 2 - ((k : ℝ) - 1)) / 2 =
            (((j : ℝ) + 1) / 2) * ((j : ℝ) + 2) := by rw [hjR]; ring
        have harg2 : (3 * (m : ℝ) + 1 - (k : ℝ)) * (3 * (m : ℝ) + 2 - (k : ℝ)) / 2 =
            (((j : ℝ) + 1) / 2) * (j : ℝ) := by rw [hjR]; ring
        rw [harg1, harg2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          ← mul_sub, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hbij]
    have hsplit0 : Finset.range (2 * m + 1) = insert 0 (Finset.Icc 1 (2 * m)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit0, Finset.sum_insert (by simp)]
    have hj0 : (((0 : ℕ) : ℝ) + 1) / 2 * (Real.sqrt (((0 : ℕ) : ℝ) + 2) - Real.sqrt (0 : ℕ)) ^ 2 = 1 := by
      simp only [Nat.cast_zero, zero_add, Real.sqrt_zero, sub_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hj0]
    have htail_le :
        ∑ j ∈ Finset.Icc 1 (2 * m),
            (((j : ℝ) + 1) / 2) * (Real.sqrt ((j : ℝ) + 2) - Real.sqrt (j : ℝ)) ^ 2 ≤
          ∑ j ∈ Finset.Icc 1 (2 * m),
            (1 / 2 + (1 / 8 : ℝ) * (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4))) :=
      Finset.sum_le_sum fun j hj => discIH3_outer_step_le (Finset.mem_Icc.mp hj).1
    have htele :
        ∑ j ∈ Finset.Icc 1 (2 * m), (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4)) =
          4 / 5 - 1 / (2 * (m : ℝ) + 5 / 4) := by
      have hbij' : ∑ j ∈ Finset.Icc 1 (2 * m), (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4)) =
          ∑ r ∈ Finset.range (2 * m),
            (1 / (((r : ℝ) + 1) + 1 / 4) - 1 / ((((r + 1 : ℕ) : ℝ) + 1) + 1 / 4)) := by
        refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
          have h' : j₁ - 1 = j₂ - 1 := h; omega
        · intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr
          exact ⟨r + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by change r + 1 - 1 = r; omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have h1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj.1]; push_cast; ring
          have h2 : (((j - 1 + 1 : ℕ) : ℝ) + 1) + 1 / 4 = (j : ℝ) + 5 / 4 := by
            have : j - 1 + 1 = j := by omega
            rw [this]; ring
          rw [h1, h2]
      rw [hbij', Finset.sum_range_sub' (fun r : ℕ => 1 / (((r : ℝ) + 1) + 1 / 4)) (2 * m)]
      push_cast; ring
    have hsum_rhs :
        ∑ j ∈ Finset.Icc 1 (2 * m),
            (1 / 2 + (1 / 8 : ℝ) * (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4))) =
          (m : ℝ) + 1 / 10 - 1 / (8 * (2 * (m : ℝ) + 5 / 4)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele, Finset.sum_const, Nat.card_Icc]
      have hcard : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hcard, nsmul_eq_mul]
      push_cast
      have hden : 2 * (m : ℝ) + 5 / 4 ≠ 0 := by positivity
      field_simp [hden]
      ring
    linarith
  -- Step 3: Inner sum upper bound via integral + midpoint convexity
  set C : ℝ := Real.sqrt 3 * Real.log (2 + Real.sqrt 3)
  set u_mid : ℝ := (4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 2)
  have hinner_ub :
      ∑ k ∈ Finset.Icc 1 m,
          (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
            Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2 ≤
        (N / 4) * C - (N / 2) - (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)) := by
    set gB : ℝ → ℝ := fun t => t ^ 2 / ((3 / 4 : ℝ) * N ^ 2 - t ^ 2)
    have hgB_cont : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ N / 2 → ContinuousOn gB (Set.uIcc a b) := by
      intro a b ha hab hb
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : 0 ≤ t := le_trans ha ht.1
      have ht2 : t ^ 2 ≤ (N / 2) ^ 2 := by nlinarith [ht.2]
      nlinarith [hN_pos]
    have hsum_int :
        ∑ k ∈ Finset.Icc 1 m,
            (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
              Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2 ≤
          ∫ t in (0 : ℝ)..(m : ℝ), gB t := by
      calc ∑ k ∈ Finset.Icc 1 m,
            (Real.sqrt (discIH3Count m ((k - 1 : ℕ) : ℤ) : ℝ) -
              Real.sqrt (discIH3Count m (k : ℤ) : ℝ)) ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 m, ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), gB t :=
            Finset.sum_le_sum fun k hk =>
              discIH3_inner_step_le (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
        _ = ∫ t in (0 : ℝ)..(m : ℝ), gB t := by
            have hrec : ∀ n : ℕ, n ≤ m →
                ∑ k ∈ Finset.Icc 1 n, ∫ t in ((k - 1 : ℕ) : ℝ)..(k : ℝ), gB t =
                  ∫ t in (0 : ℝ)..(n : ℝ), gB t := by
              intro n hn
              induction n with
              | zero => simp
              | succ r ih =>
                have hu : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
                rw [hu, Finset.sum_insert hnot, ih (by omega), add_comm]
                have hsub : r + 1 - 1 = r := by omega
                rw [hsub]
                exact intervalIntegral.integral_add_adjacent_intervals
                  (hgB_cont le_rfl (Nat.cast_nonneg r) (by
                    have hr : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r ≤ m)
                    dsimp only [N]; linarith)).intervalIntegrable
                  (hgB_cont (Nat.cast_nonneg r) (by exact_mod_cast Nat.le_succ r) (by
                    have hr : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
                    dsimp only [N]; linarith)).intervalIntegrable
            exact hrec m le_rfl
    -- Split ∫_0^{N/2} gB = ∫_0^m gB + ∫_m^{N/2} gB
    have hsplit_int :
        (∫ t in (0 : ℝ)..(m : ℝ), gB t) + (∫ t in (m : ℝ)..(N / 2), gB t) =
          ∫ t in (0 : ℝ)..(N / 2), gB t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hgB_cont le_rfl (Nat.cast_nonneg m) (by dsimp only [N]; linarith)).intervalIntegrable
        (hgB_cont (Nat.cast_nonneg m) (by dsimp only [N]; linarith) le_rfl).intervalIntegrable
    -- Evaluate ∫_0^{N/2} gB = (N/4)*C - N/2
    have hfull : ∫ t in (0 : ℝ)..(N / 2), gB t = (N / 4) * C - N / 2 := by
      set c : ℝ := Real.sqrt 3 * N / 2
      have hc_pos : 0 < c := by positivity
      have hc2 : c ^ 2 = (3 / 4 : ℝ) * N ^ 2 := by
        dsimp only [c]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      have hgB_eq : ∀ t, gB t = t ^ 2 / (c ^ 2 - t ^ 2) := fun t => by dsimp only [gB]; rw [hc2]
      simp_rw [hgB_eq]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (N / 2),
          HasDerivAt (fun x => (c / 2) * Real.log ((c + x) / (c - x)) - x)
            (t ^ 2 / (c ^ 2 - t ^ 2)) t := by
        intro t ht
        rw [Set.uIcc_of_le (by positivity)] at ht
        have hs1 : (1 : ℝ) < Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact hasDerivAt_fisher_inner_antideriv (by linarith [ht.1])
          (by dsimp only [c]; nlinarith [ht.2])
      have hint_full : IntervalIntegrable (fun t => t ^ 2 / (c ^ 2 - t ^ 2)) volume 0 (N / 2) := by
        have h : IntervalIntegrable gB volume 0 (N / 2) :=
          (hgB_cont le_rfl (by positivity) le_rfl).intervalIntegrable
        have hfn : gB = fun t => t ^ 2 / (c ^ 2 - t ^ 2) := by ext t; exact hgB_eq t
        rwa [hfn] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_full]
      have hrat : (c + N / 2) / (c - N / 2) = 2 + Real.sqrt 3 := by
        rw [← sqrt3_add_one_div_sub_one]
        dsimp only [c]
        have hne1 : Real.sqrt 3 - 1 ≠ 0 := by
          have : (1 : ℝ) < Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        have hne2 : Real.sqrt 3 * N / 2 - N / 2 ≠ 0 := by
          have : Real.sqrt 3 * N / 2 - N / 2 = (Real.sqrt 3 - 1) * (N / 2) := by ring
          rw [this]; exact mul_ne_zero hne1 (by positivity)
        field_simp [hne1, hne2]
      have hrat0 : (c + 0) / (c - 0) = 1 := by
        rw [add_zero, sub_zero, div_self (ne_of_gt hc_pos)]
      rw [hrat, hrat0, Real.log_one]
      dsimp only [c, C]; ring
    -- Lower bound ∫_m^{N/2} gB via substitution t = (N/2) * s and midpoint convexity
    have htail : (1 / 2 : ℝ) * (u_mid ^ 2 / (3 - u_mid ^ 2)) ≤ ∫ t in (m : ℝ)..(N / 2), gB t := by
      have hsub : ∫ t in (m : ℝ)..(N / 2), gB t =
          (N / 2) * ∫ s in ((2 * (m : ℝ)) / N)..(1 : ℝ), s ^ 2 / (3 - s ^ 2) := by
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun t => gB t) (a := (2 * (m : ℝ)) / N) (b := 1) (c := N / 2)
        have h1 : (N / 2) * ((2 * (m : ℝ)) / N) = (m : ℝ) := by
          field_simp [ne_of_gt hN_pos]
        have h2 : (N / 2) * (1 : ℝ) = N / 2 := mul_one _
        rw [h1, h2, smul_eq_mul] at hcomp
        have hN2pos : (0 : ℝ) < N / 2 := by positivity
        have hinv : (N / 2)⁻¹ * (∫ t in (m : ℝ)..(N / 2), gB t) =
            ∫ s in ((2 * (m : ℝ)) / N)..(1 : ℝ), s ^ 2 / (3 - s ^ 2) := by
          rw [← hcomp (ne_of_gt hN2pos)]
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le (by rw [div_le_one hN_pos]; dsimp only [N]; linarith)] at hs
          dsimp only [gB]
          have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hN_pos)
          have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
          have h3s : 3 - s ^ 2 ≠ 0 := by nlinarith [hs.2]
          have h12s : (3 / 4 : ℝ) * N ^ 2 - (N / 2 * s) ^ 2 = (N ^ 2 / 4) * (3 - s ^ 2) := by ring
          rw [h12s]
          field_simp [hN2, h3s]
          ring
        rw [← hinv, mul_inv_cancel_left₀ (ne_of_gt hN2pos)]
      rw [hsub]
      have hu0 : 0 ≤ (2 * (m : ℝ)) / N := by positivity
      have hu1 : (2 * (m : ℝ)) / N ≤ 1 := by
        rw [div_le_one hN_pos]; dsimp only [N]; linarith
      have hmid := integral_inner_tail_ge_midpoint hu0 hu1
      have hmid_eq : ((2 * (m : ℝ)) / N + 1) / 2 = u_mid := by
        dsimp only [N, u_mid]
        have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        have h2 : 4 * (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      have hlen_eq : (N / 2) * (1 - (2 * (m : ℝ)) / N) = 1 / 2 := by
        dsimp only [N]
        have h1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1]
        ring
      rw [hmid_eq] at hmid
      have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : (0 : ℝ) ≤ N / 2)
      rw [← mul_assoc, hlen_eq] at hmul
      exact hmul
    linarith
  -- Step 4: Combine outer + inner ≤ ih3FisherConst / (8*(3m+1)^2) * N^3
  have htarget_eq : ih3FisherConst / (8 * (3 * (m : ℝ) + 1) ^ 2) * N ^ 3 =
      (N / 4) * C + (N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2)) * C := by
    unfold ih3FisherConst
    dsimp only [C, N]
    have hden : 3 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [htarget_eq]
  have hC_ge : (57 : ℝ) / 25 ≤ C := sqrt3_mul_log_ge_57_div_25
  have hC_coef_nn : 0 ≤ N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2) := by positivity
  have hC_term :
      (N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2)) * ((57 : ℝ) / 25) ≤
        (N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2)) * C :=
    mul_le_mul_of_nonneg_left hC_ge hC_coef_nn
  -- Pure rational inequality in m ≥ 1 (all denominators positive; k = m - 1 ≥ 0 has all positive coeffs!)
  have hpoly :
      (3 / 5 : ℝ) - 1 / (8 * (2 * (m : ℝ) + 5 / 4)) - (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)) ≤
        (N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2)) * ((57 : ℝ) / 25) := by
    set k : ℝ := (m : ℝ) - 1
    have hk : 0 ≤ k := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm_eq : (m : ℝ) = k + 1 := by dsimp only [k]; ring
    have hd1 : (0 : ℝ) < 3 * (m : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < 8 * (2 * (m : ℝ) + 5 / 4) := by positivity
    have hd3 : (0 : ℝ) < 3 - u_mid ^ 2 := by
      have hu_lt : u_mid < 1 := by
        dsimp only [u_mid]; rw [div_lt_one (by positivity)]; linarith
      have hu_nn : 0 ≤ u_mid := by dsimp only [u_mid]; positivity
      nlinarith
    have hd4 : (0 : ℝ) < 4 * (m : ℝ) + 2 := by positivity
    have hclear : 0 ≤
        ((N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2)) * ((57 : ℝ) / 25) -
          ((3 / 5 : ℝ) - 1 / (8 * (2 * (m : ℝ) + 5 / 4)) -
            (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)))) *
          (400 * (3 * (m : ℝ) + 1) ^ 2 * (8 * (m : ℝ) + 5) *
            (3 * (4 * (m : ℝ) + 2) ^ 2 - (4 * (m : ℝ) + 1) ^ 2)) := by
      have hden3 : 3 * (4 * (m : ℝ) + 2) ^ 2 - (4 * (m : ℝ) + 1) ^ 2 ≠ 0 := by nlinarith
      have hsimp :
          ((N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2)) * ((57 : ℝ) / 25) -
            ((3 / 5 : ℝ) - 1 / (8 * (2 * (m : ℝ) + 5 / 4)) -
              (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)))) *
            (400 * (3 * (m : ℝ) + 1) ^ 2 * (8 * (m : ℝ) + 5) *
              (3 * (4 * (m : ℝ) + 2) ^ 2 - (4 * (m : ℝ) + 1) ^ 2)) =
          27648 * k ^ 5 + 180864 * k ^ 4 + 536320 * k ^ 3 + 894328 * k ^ 2 +
            804442 * k + 298893 := by
        dsimp only [N, u_mid]
        have hu_rew : ((4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 2)) ^ 2 /
              (3 - ((4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 2)) ^ 2) =
            (4 * (m : ℝ) + 1) ^ 2 / (3 * (4 * (m : ℝ) + 2) ^ 2 - (4 * (m : ℝ) + 1) ^ 2) := by
          have h4 : 4 * (m : ℝ) + 2 ≠ 0 := ne_of_gt hd4
          have h3 : 3 - ((4 * (m : ℝ) + 1) / (4 * (m : ℝ) + 2)) ^ 2 ≠ 0 := ne_of_gt hd3
          field_simp [h4, h3, hden3]
        rw [hu_rew]
        set D : ℝ := 3 * (4 * (m : ℝ) + 2) ^ 2 - (4 * (m : ℝ) + 1) ^ 2
        have hD : D ≠ 0 := hden3
        have h1 : 3 * (m : ℝ) + 1 ≠ 0 := ne_of_gt hd1
        have h2' : 8 * (m : ℝ) + 5 ≠ 0 := by positivity
        have h8eq : 8 * (2 * (m : ℝ) + 5 / 4) = 2 * (8 * (m : ℝ) + 5) := by ring
        rw [h8eq]
        have hclearD :
            ((2 * (m : ℝ) + 1) * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2) * (57 / 25) -
              (3 / 5 - 1 / (2 * (8 * (m : ℝ) + 5)) - 1 / 2 * ((4 * (m : ℝ) + 1) ^ 2 / D))) *
              (400 * (3 * (m : ℝ) + 1) ^ 2 * (8 * (m : ℝ) + 5) * D) =
            57 * (2 * (m : ℝ) + 1) * (12 * (m : ℝ) + 5) * (8 * (m : ℝ) + 5) * D -
              240 * (3 * (m : ℝ) + 1) ^ 2 * (8 * (m : ℝ) + 5) * D +
              200 * (3 * (m : ℝ) + 1) ^ 2 * D +
              200 * (3 * (m : ℝ) + 1) ^ 2 * (8 * (m : ℝ) + 5) * (4 * (m : ℝ) + 1) ^ 2 := by
          field_simp [h1, h2', hD]
          ring
        rw [hclearD]
        dsimp only [D]
        rw [hm_eq]
        ring
      rw [hsimp]
      positivity
    have hfac_pos : 0 < 400 * (3 * (m : ℝ) + 1) ^ 2 * (8 * (m : ℝ) + 5) *
        (3 * (4 * (m : ℝ) + 2) ^ 2 - (4 * (m : ℝ) + 1) ^ 2) := by
      have hq : 0 < 3 * (4 * (m : ℝ) + 2) ^ 2 - (4 * (m : ℝ) + 1) ^ 2 := by nlinarith
      positivity
    have hnonneg : 0 ≤ (N * (12 * (m : ℝ) + 5) / (16 * (3 * (m : ℝ) + 1) ^ 2)) * ((57 : ℝ) / 25) -
        ((3 / 5 : ℝ) - 1 / (8 * (2 * (m : ℝ) + 5 / 4)) -
          (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2))) :=
      nonneg_of_mul_nonneg_left hclear hfac_pos
    linarith
  have hm_cancel : (m : ℝ) + 1 + 1 / 10 - N / 2 = 3 / 5 := by dsimp only [N]; ring
  linarith

/-! ### Part C: Even-Width & Power-of-Two Discrete `u₁ + u₂ + u₃` (`Unif{0, ..., 2m - 1}`) -/

/-- Exact 3-fold uniform convolution count for even width `2m`:
`discIH3EvenCount m x = #{(a, b, c) ∈ {0, ..., 2m - 1}^3 | a + b + c = x}`. -/
def discIH3EvenCount (m : ℕ) (x : ℤ) : ℕ :=
  if 0 ≤ x ∧ x ≤ 6 * (m : ℤ) - 3 then
    let n : ℕ := x.toNat
    let d : ℕ := min n (6 * m - 3 - n)
    if d ≤ 2 * m - 1 then (d + 1) * (d + 2) / 2
    else 3 * m ^ 2 - (3 * m - 2 - d) * (3 * m - 1 - d)
  else 0

/-- Even-width discrete Irwin-Hall `d = 3` PMF (`u₁ + u₂ + u₃` for i.i.d. `u_i ~ Unif{0, ..., 2m - 1}`),
supported strictly on `{0, ..., 6m - 3} ⊂ ℤ` (covering every power-of-two width `2^k` via `m = 2^(k - 1)`). -/
noncomputable def discIH3Even (m : ℕ) (x : ℤ) : ℝ :=
  (discIH3EvenCount m x : ℝ) / ((2 * (m : ℝ)) ^ 3)

lemma discIH3Even_nonneg (m : ℕ) (x : ℤ) : 0 ≤ discIH3Even m x := by
  unfold discIH3Even; positivity

lemma discIH3Even_supp (m : ℕ) {x : ℤ} (hx : x ∉ Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3)) :
    discIH3Even m x = 0 := by
  rw [Finset.mem_Icc] at hx
  unfold discIH3Even discIH3EvenCount
  simp [hx]

lemma discIH3EvenCount_symm (m : ℕ) (x : ℤ) :
    discIH3EvenCount m (6 * (m : ℤ) - 3 - x) = discIH3EvenCount m x := by
  unfold discIH3EvenCount
  by_cases hx : 0 ≤ x ∧ x ≤ 6 * (m : ℤ) - 3
  · have hx' : 0 ≤ 6 * (m : ℤ) - 3 - x ∧ 6 * (m : ℤ) - 3 - x ≤ 6 * (m : ℤ) - 3 := by omega
    simp only [hx, hx', and_self, ↓reduceIte]
    have h1 : (6 * (m : ℤ) - 3 - x).toNat = 6 * m - 3 - x.toNat := by omega
    have h2 : 6 * m - 3 - (6 * m - 3 - x.toNat) = x.toNat := by omega
    rw [h1, h2, min_comm]
  · have hx' : ¬ (0 ≤ 6 * (m : ℤ) - 3 - x ∧ 6 * (m : ℤ) - 3 - x ≤ 6 * (m : ℤ) - 3) := by omega
    simp only [hx, hx', ↓reduceIte]

lemma discIH3EvenCount_cast_outer_low {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ 2 * m - 1) :
    (discIH3EvenCount m (d : ℤ) : ℝ) = (((d : ℝ) + 1) * ((d : ℝ) + 2)) / 2 := by
  unfold discIH3EvenCount
  have hmem : (0 : ℤ) ≤ (d : ℤ) ∧ (d : ℤ) ≤ 6 * (m : ℤ) - 3 := by omega
  have hmin : min d (6 * m - 3 - d) = d := by omega
  simp only [hmem, and_self, ↓reduceIte, Int.toNat_natCast, hmin, hd]
  have heven : 2 ∣ (d + 1) * (d + 2) := by
    have h := Nat.even_mul_succ_self (d + 1) |>.two_dvd
    simpa [Nat.add_assoc] using h
  rw [Nat.cast_div heven (by norm_num)]
  push_cast
  ring

lemma discIH3EvenCount_cast_inner {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m - 1) :
    (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ) =
      3 * (m : ℝ) ^ 2 + 1 / 4 - ((k : ℝ) + 1 / 2) ^ 2 := by
  unfold discIH3EvenCount
  have hmem : (0 : ℤ) ≤ 3 * (m : ℤ) - 1 + (k : ℤ) ∧
      3 * (m : ℤ) - 1 + (k : ℤ) ≤ 6 * (m : ℤ) - 3 := by omega
  have htoNat : (3 * (m : ℤ) - 1 + (k : ℤ)).toNat = 3 * m - 1 + k := by omega
  have hmin : min (3 * m - 1 + k) (6 * m - 3 - (3 * m - 1 + k)) = 3 * m - 2 - k := by omega
  simp only [hmem, and_self, ↓reduceIte, htoNat, hmin]
  by_cases hkm : k = m - 1
  · subst hkm
    have hd : 3 * m - 2 - (m - 1) ≤ 2 * m - 1 := by omega
    simp only [hd, ↓reduceIte]
    have heq1 : 3 * m - 2 - (m - 1) + 1 = 2 * m := by omega
    have heq2 : 3 * m - 2 - (m - 1) + 2 = 2 * m + 1 := by omega
    rw [heq1, heq2]
    have heven : 2 ∣ (2 * m) * (2 * m + 1) := by
      refine ⟨m * (2 * m + 1), ?_⟩; ring
    rw [Nat.cast_div heven (by norm_num), Nat.cast_sub hm]
    push_cast
    ring
  · have hnd : ¬ (3 * m - 2 - k ≤ 2 * m - 1) := by omega
    simp only [hnd, ↓reduceIte]
    have h1 : 3 * m - 2 - (3 * m - 2 - k) = k := by omega
    have h2 : 3 * m - 1 - (3 * m - 2 - k) = k + 1 := by omega
    rw [h1, h2]
    have hkm1 : k + 1 ≤ m := by omega
    have hle : k * (k + 1) ≤ 3 * m ^ 2 := by nlinarith
    rw [Nat.cast_sub hle]
    push_cast
    ring

lemma discIH3EvenCount_cast_outer_high {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ 2 * m) :
    (discIH3EvenCount m (6 * (m : ℤ) - 2 - (j : ℤ)) : ℝ) = ((j : ℝ) * ((j : ℝ) + 1)) / 2 := by
  by_cases hj0 : j = 0
  · subst hj0
    unfold discIH3EvenCount
    have hnot : ¬ ((0 : ℤ) ≤ 6 * (m : ℤ) - 2 - (0 : ℤ) ∧
        6 * (m : ℤ) - 2 - (0 : ℤ) ≤ 6 * (m : ℤ) - 3) := by omega
    simp only [Nat.cast_zero, hnot, ↓reduceIte, zero_add, mul_one, zero_div]
  · have hsym := discIH3EvenCount_symm m ((j - 1 : ℕ) : ℤ)
    have hx : 6 * (m : ℤ) - 3 - ((j - 1 : ℕ) : ℤ) = 6 * (m : ℤ) - 2 - (j : ℤ) := by omega
    rw [hx] at hsym
    rw [hsym, discIH3EvenCount_cast_outer_low hm (by omega)]
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    ring

/-- Exact 2-fold uniform convolution count on `{0, ..., n - 1}^2`. -/
lemma conv2_even_count_eq (n : ℕ) (y : ℤ) :
    (((Finset.Ico (0 : ℤ) (n : ℤ) ×ˢ Finset.Ico (0 : ℤ) (n : ℤ)).filter
      fun p => p.1 + p.2 = y).card : ℤ) =
      max 0 ((n : ℤ) - |y - ((n : ℤ) - 1)|) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hbij : ((Finset.Ico (0 : ℤ) (n : ℤ) ×ˢ Finset.Ico (0 : ℤ) (n : ℤ)).filter
        fun p => p.1 + p.2 = y).card =
        (Finset.Icc (max (0 : ℤ) (y - ((n : ℤ) - 1))) (min ((n : ℤ) - 1) y)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter] at hp₁ hp₂
        ext
        · exact h
        · have h' : p₁.1 = p₂.1 := h; omega
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        refine ⟨(a, y - a), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
        omega
    rw [hbij, Int.card_Icc]
    have h1 : min ((n : ℤ) - 1) y + 1 - max (0 : ℤ) (y - ((n : ℤ) - 1)) =
        (n : ℤ) - |y - ((n : ℤ) - 1)| := by
      rcases le_total ((n : ℤ) - 1) y with hy | hy
      · rw [abs_of_nonneg (by omega), min_eq_left hy, max_eq_right (by omega)]; ring
      · rw [abs_of_nonpos (by omega), min_eq_right hy, max_eq_left (by omega)]; ring
    rw [h1]
    omega

/-- Exact 3-fold uniform convolution identity for even width `2m`:
`discIH3EvenCount m x` equals the exact number of triples `(a, b, c) ∈ {0, ..., 2m - 1}^3`
with `a + b + c = x` (so `discIH3Even m` is literally the PMF of `u₁ + u₂ + u₃` for
i.i.d. `u_i ~ Unif{0, ..., 2m - 1}`). -/
theorem discIH3EvenCount_eq_conv3 (m : ℕ) (x : ℤ) :
    (discIH3EvenCount m x : ℤ) =
      (((Finset.Ico (0 : ℤ) (2 * (m : ℤ)) ×ˢ Finset.Ico (0 : ℤ) (2 * (m : ℤ)) ×ˢ
        Finset.Ico (0 : ℤ) (2 * (m : ℤ))).filter fun t => t.1 + t.2.1 + t.2.2 = x).card : ℤ) := by
  by_cases hm : m = 0
  · subst hm
    unfold discIH3EvenCount
    split_ifs with h
    · omega
    · simp
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  set I := Finset.Ico (0 : ℤ) (2 * (m : ℤ))
  have hsum_conv :
      (((I ×ˢ I ×ˢ I).filter fun t => t.1 + t.2.1 + t.2.2 = x).card : ℤ) =
        ∑ c ∈ I, max 0 (2 * (m : ℤ) - |x - c - (2 * (m : ℤ) - 1)|) := by
    have hcard :
        ((I ×ˢ I ×ˢ I).filter fun t => t.1 + t.2.1 + t.2.2 = x).card =
          ∑ c ∈ I, ((I ×ˢ I).filter fun p => p.1 + p.2 = x - c).card := by
      have hbi : (I ×ˢ I ×ˢ I).filter (fun t => t.1 + t.2.1 + t.2.2 = x) =
          I.biUnion fun c => ((I ×ˢ I).filter fun p => p.1 + p.2 = x - c).map
            ⟨fun p => (p.1, p.2, c), fun p₁ p₂ h => by
              have h1 := (Prod.mk.inj h).1
              have h2 := (Prod.mk.inj (Prod.mk.inj h).2).1
              exact Prod.ext h1 h2⟩ := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨ha, hb, hc⟩, hsum⟩
          exact ⟨c, hc, (a, b), ⟨⟨ha, hb⟩, by omega⟩, rfl⟩
        · rintro ⟨c', hc', ⟨a', b'⟩, ⟨⟨ha', hb'⟩, hsum'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
          rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
          exact ⟨⟨ha', hb', hc'⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro c _; rw [Finset.card_map]
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_map.mp ht1 with ⟨p₁, _, rfl⟩
        rcases Finset.mem_map.mp ht2 with ⟨p₂, _, hEq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
    rw [hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro c _
    have h2 := conv2_even_count_eq (2 * m) (x - c)
    push_cast at h2
    exact h2
  rw [hsum_conv]
  -- Reduce outside [0, 6m - 3] first
  by_cases hmem : 0 ≤ x ∧ x ≤ 6 * (m : ℤ) - 3
  · -- By symmetry x ↦ 6m - 3 - x, reduce to 0 ≤ x ≤ 3m - 2
    suffices hhalf : ∀ d : ℕ, d ≤ 3 * m - 2 →
        (discIH3EvenCount m (d : ℤ) : ℤ) =
          ∑ c ∈ I, max 0 (2 * (m : ℤ) - |(d : ℤ) - c - (2 * (m : ℤ) - 1)|) by
      by_cases hle : x ≤ 3 * (m : ℤ) - 2
      · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hmem.1
        exact hhalf d (by omega)
      · rw [← discIH3EvenCount_symm m x]
        set y : ℤ := 6 * (m : ℤ) - 3 - x
        obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y)
        have hdeq : y = (d : ℤ) := hd
        rw [hdeq, hhalf d (by omega)]
        refine Finset.sum_nbij (fun c => 2 * (m : ℤ) - 1 - c) ?_ ?_ ?_ ?_
        · intro c hc; simp only [I, Finset.mem_Ico] at hc ⊢; omega
        · intro c₁ _ c₂ _ h; have h' : 2 * (m : ℤ) - 1 - c₁ = 2 * (m : ℤ) - 1 - c₂ := h; omega
        · intro c hc; simp only [I, Finset.mem_coe, Finset.mem_Ico] at hc
          exact ⟨2 * (m : ℤ) - 1 - c, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
            by change 2 * (m : ℤ) - 1 - (2 * (m : ℤ) - 1 - c) = c; omega⟩
        · intro c _
          have habs : (d : ℤ) - c - (2 * (m : ℤ) - 1) =
              -(x - (2 * (m : ℤ) - 1 - c) - (2 * (m : ℤ) - 1)) := by omega
          rw [habs, abs_neg]
    intro d hd
    have hlin : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
    by_cases hdo : d ≤ 2 * m - 1
    · have hcast : 2 * (discIH3EvenCount m (d : ℤ) : ℤ) = ((d : ℤ) + 1) * ((d : ℤ) + 2) := by
        have hR := discIH3EvenCount_cast_outer_low hm1 hdo
        have : ((2 * (discIH3EvenCount m (d : ℤ) : ℤ) : ℤ) : ℝ) =
            ((((d : ℤ) + 1) * ((d : ℤ) + 2) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hsplit : I = Finset.Icc (0 : ℤ) (d : ℤ) ∪ Finset.Icc ((d : ℤ) + 1) (2 * (m : ℤ) - 1) := by
        ext c; simp only [I, Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_union]
      · have hpos : ∑ c ∈ Finset.Icc (0 : ℤ) (d : ℤ),
              max 0 (2 * (m : ℤ) - |(d : ℤ) - c - (2 * (m : ℤ) - 1)|) =
            ∑ j ∈ Finset.range (d + 1), ((j : ℤ) + 1) := by
          refine Finset.sum_nbij (fun c => ((d : ℤ) - c).toNat) ?_ ?_ ?_ ?_
          · intro c hc; simp only [Finset.mem_Icc, Finset.mem_range] at hc ⊢; omega
          · intro c₁ hc₁ c₂ hc₂ h
            simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
            have h' : ((d : ℤ) - c₁).toNat = ((d : ℤ) - c₂).toNat := h; omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨(d : ℤ) - (j : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by change ((d : ℤ) - ((d : ℤ) - (j : ℤ))).toNat = j; omega⟩
          · intro c hc; simp only [Finset.mem_Icc] at hc
            rw [abs_of_nonpos (by omega), Int.toNat_of_nonneg (by omega), max_eq_right (by omega)]
            ring
        have hzero : ∑ c ∈ Finset.Icc ((d : ℤ) + 1) (2 * (m : ℤ) - 1),
              max 0 (2 * (m : ℤ) - |(d : ℤ) - c - (2 * (m : ℤ) - 1)|) = 0 := by
          apply Finset.sum_eq_zero
          intro c hc; simp only [Finset.mem_Icc] at hc
          rw [abs_of_nonpos (by omega), max_eq_left (by omega)]
        rw [hpos, hzero, add_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have hl := hlin (d + 1)
        push_cast at hl ⊢
        linarith
      · rw [Finset.disjoint_left]; intro c hc1 hc2; simp only [Finset.mem_Icc] at hc1 hc2; omega
    · -- Inner: 2m ≤ d ≤ 3m - 2
      set k : ℕ := 3 * m - 2 - d
      have hk : k ≤ m - 1 := by omega
      have hd_eq : (d : ℤ) = 6 * (m : ℤ) - 3 - (3 * (m : ℤ) - 1 + (k : ℤ)) := by omega
      have hcast : (discIH3EvenCount m (d : ℤ) : ℤ) =
          3 * (m : ℤ) ^ 2 - (k : ℤ) * ((k : ℤ) + 1) := by
        rw [hd_eq, discIH3EvenCount_symm]
        have hR := discIH3EvenCount_cast_inner hm1 hk
        have : ((discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℤ) : ℝ) =
            ((3 * (m : ℤ) ^ 2 - (k : ℤ) * ((k : ℤ) + 1) : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      rw [hcast]
      -- Split I = [0, d - 2m] ∪ [d - 2m + 1, 2m - 1]
      have hsplit : I = Finset.Icc (0 : ℤ) ((d : ℤ) - 2 * (m : ℤ)) ∪
          Finset.Icc ((d : ℤ) - 2 * (m : ℤ) + 1) (2 * (m : ℤ) - 1) := by
        ext c; simp only [I, Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_union]
      · have hleft : ∑ c ∈ Finset.Icc (0 : ℤ) ((d : ℤ) - 2 * (m : ℤ)),
              max 0 (2 * (m : ℤ) - |(d : ℤ) - c - (2 * (m : ℤ) - 1)|) =
            ∑ j ∈ Finset.range (d - 2 * m + 1), (2 * (m : ℤ) - 1 - (j : ℤ)) := by
          refine Finset.sum_nbij (fun c => ((d : ℤ) - 2 * (m : ℤ) - c).toNat) ?_ ?_ ?_ ?_
          · intro c hc; simp only [Finset.mem_Icc, Finset.mem_range] at hc ⊢; omega
          · intro c₁ hc₁ c₂ hc₂ h
            simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
            have h' : ((d : ℤ) - 2 * (m : ℤ) - c₁).toNat = ((d : ℤ) - 2 * (m : ℤ) - c₂).toNat := h
            omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨(d : ℤ) - 2 * (m : ℤ) - (j : ℤ),
              Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by change ((d : ℤ) - 2 * (m : ℤ) - ((d : ℤ) - 2 * (m : ℤ) - (j : ℤ))).toNat = j; omega⟩
          · intro c hc; simp only [Finset.mem_Icc] at hc
            rw [abs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), max_eq_right (by omega)]
            ring
        have hright : ∑ c ∈ Finset.Icc ((d : ℤ) - 2 * (m : ℤ) + 1) (2 * (m : ℤ) - 1),
              max 0 (2 * (m : ℤ) - |(d : ℤ) - c - (2 * (m : ℤ) - 1)|) =
            ∑ j ∈ Finset.range (4 * m - 1 - d), (2 * (m : ℤ) - (j : ℤ)) := by
          refine Finset.sum_nbij (fun c => (c - ((d : ℤ) - 2 * (m : ℤ) + 1)).toNat) ?_ ?_ ?_ ?_
          · intro c hc; simp only [Finset.mem_Icc, Finset.mem_range] at hc ⊢; omega
          · intro c₁ hc₁ c₂ hc₂ h
            simp only [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
            have h' : (c₁ - ((d : ℤ) - 2 * (m : ℤ) + 1)).toNat =
              (c₂ - ((d : ℤ) - 2 * (m : ℤ) + 1)).toNat := h
            omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨(d : ℤ) - 2 * (m : ℤ) + 1 + (j : ℤ),
              Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by change ((d : ℤ) - 2 * (m : ℤ) + 1 + (j : ℤ) - ((d : ℤ) - 2 * (m : ℤ) + 1)).toNat = j; omega⟩
          · intro c hc; simp only [Finset.mem_Icc] at hc
            rw [abs_of_nonpos (by omega), Int.toNat_of_nonneg (by omega), max_eq_right (by omega)]
            ring
        rw [hleft, hright, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.sum_const, Finset.sum_const,
          Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
        have hl1 := hlin (d - 2 * m + 1)
        have hl2 := hlin (4 * m - 1 - d)
        have hc1 : ((d - 2 * m + 1 : ℕ) : ℤ) = (m : ℤ) - 1 - (k : ℤ) := by omega
        have hc2 : ((4 * m - 1 - d : ℕ) : ℤ) = (m : ℤ) + 1 + (k : ℤ) := by omega
        rw [hc1] at hl1 ⊢
        rw [hc2] at hl2 ⊢
        linarith
      · rw [Finset.disjoint_left]; intro c hc1 hc2; simp only [Finset.mem_Icc] at hc1 hc2; omega
  · have h0 : discIH3EvenCount m x = 0 := by unfold discIH3EvenCount; simp [hmem]
    rw [h0, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro c hc; simp only [I, Finset.mem_Ico] at hc
    rcases le_total 0 (x - c - (2 * (m : ℤ) - 1)) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by omega)]
    · rw [abs_of_nonpos h, max_eq_left (by omega)]

/-- Exact normalization `∑ x ∈ [0, 6m - 3], discIH3Even m x = 1` for all `m ≥ 1`. -/
theorem discIH3Even_sum_eq_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ x ∈ Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3), discIH3Even m x = 1 := by
  unfold discIH3Even
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hden : ((2 * (m : ℝ)) ^ 3) ≠ 0 := by positivity
  rw [mul_inv_eq_one₀ hden]
  set I := Finset.Ico (0 : ℤ) (2 * (m : ℤ))
  have hsum_int : ∑ x ∈ Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3), (discIH3EvenCount m x : ℤ) =
      (2 * (m : ℤ)) ^ 3 := by
    have hcongr : ∑ x ∈ Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3), (discIH3EvenCount m x : ℤ) =
        ∑ x ∈ Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3),
          (((I ×ˢ I ×ˢ I).filter fun t => t.1 + t.2.1 + t.2.2 = x).card : ℤ) :=
      Finset.sum_congr rfl fun x _ => discIH3EvenCount_eq_conv3 m x
    rw [hcongr, ← Nat.cast_sum]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun t : ℤ × ℤ × ℤ => t.1 + t.2.1 + t.2.2)
      (s := I ×ˢ I ×ˢ I) (t := Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3)) (by
        intro t ht
        simp only [I, Finset.mem_product, Finset.mem_Ico, Finset.mem_coe, Finset.mem_Icc] at ht ⊢
        omega)
    rw [← hfib, Finset.card_product, Finset.card_product, Int.card_Ico]
    have hcard : (2 * (m : ℤ) - 0).toNat = 2 * m := by omega
    rw [hcard]
    push_cast
    ring
  have hcast : ((∑ x ∈ Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3), (discIH3EvenCount m x : ℤ) : ℤ) : ℝ) =
      (((2 * (m : ℤ)) ^ 3 : ℤ) : ℝ) := by exact_mod_cast hsum_int
  simpa using hcast

/-- Helper: FTC + Cauchy-Schwarz bound on even-width inner step for `1 ≤ k ≤ m - 1`. -/
lemma discIH3_even_inner_step_le {m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
        Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 ≤
      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2),
        t ^ 2 / (3 * (m : ℝ) ^ 2 - t ^ 2) := by
  set A : ℝ := 3 * (m : ℝ) ^ 2 + 1 / 4
  set B : ℝ := 3 * (m : ℝ) ^ 2
  have hAB : B < A := by dsimp only [A, B]; linarith
  have h1 : (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) = A - ((k : ℝ) - 1 / 2) ^ 2 := by
    have hx : 3 * (m : ℤ) - 2 + (k : ℤ) = 3 * (m : ℤ) - 1 + ((k - 1 : ℕ) : ℤ) := by omega
    rw [hx, discIH3EvenCount_cast_inner hm (by omega), Nat.cast_sub hk1]
    dsimp only [A]; push_cast; ring
  have h2 : (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ) = A - ((k : ℝ) + 1 / 2) ^ 2 :=
    discIH3EvenCount_cast_inner hm hkm
  rw [h1, h2]
  set a : ℝ := (k : ℝ) - 1 / 2
  set b : ℝ := (k : ℝ) + 1 / 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hlen : b - a = 1 := by dsimp only [a, b]; ring
  have hk_le_m : (k : ℝ) + 1 / 2 ≤ (m : ℝ) - 1 / 2 := by
    have : (k : ℝ) ≤ (m : ℝ) - 1 := by
      have : (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hkm
      rwa [Nat.cast_sub hm, Nat.cast_one] at this
    linarith
  have ha_nn : 0 ≤ a := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp only [a]; linarith
  have hB_pos : ∀ t ∈ Set.uIcc a b, 0 < B - t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 ≤ t := le_trans ha_nn ht.1
    have htm : t ≤ (m : ℝ) := by linarith [ht.2]
    have ht2 : t ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    dsimp only [B]; nlinarith
  have hA_pos : ∀ t ∈ Set.uIcc a b, 0 < A - t ^ 2 := fun t ht => by linarith [hB_pos t ht]
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x => -Real.sqrt (A - x ^ 2)) (t / Real.sqrt (A - t ^ 2)) t := by
    intro t ht
    have hsub : HasDerivAt (fun x : ℝ => A - x ^ 2) (-(2 * t)) t := by
      have h := (hasDerivAt_const t A).fun_sub ((hasDerivAt_id' t).fun_pow 2)
      have hd : (0 : ℝ) - ↑(2 : ℕ) * t ^ (2 - 1) * 1 = -(2 * t) := by push_cast; ring
      rwa [hd] at h
    have hsq := (hsub.sqrt (ne_of_gt (hA_pos t ht))).neg
    have hd : -(-(2 * t) / (2 * Real.sqrt (A - t ^ 2))) = t / Real.sqrt (A - t ^ 2) := by ring
    rwa [hd] at hsq
  have hcont_f : ContinuousOn (fun t : ℝ => t / Real.sqrt (A - t ^ 2)) (Set.uIcc a b) := by
    apply ContinuousOn.div continuousOn_id
    · exact ContinuousOn.sqrt (by fun_prop)
    · intro t ht; exact ne_of_gt (Real.sqrt_pos.mpr (hA_pos t ht))
  have hftc : Real.sqrt (A - a ^ 2) - Real.sqrt (A - b ^ 2) =
      ∫ t in a..b, t / Real.sqrt (A - t ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_f.intervalIntegrable
    linarith
  rw [hftc]
  set g : ℝ → ℝ := fun t => t / Real.sqrt (A - t ^ 2)
  set I1 : ℝ := ∫ t in a..b, g t
  have hint_g : IntervalIntegrable g volume a b := hcont_f.intervalIntegrable
  have hint_g2 : IntervalIntegrable (fun t => g t ^ 2) volume a b :=
    (hcont_f.pow 2).intervalIntegrable
  have hcs : I1 ^ 2 ≤ ∫ t in a..b, g t ^ 2 := by
    have hnn : 0 ≤ ∫ t in a..b, (g t - I1) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have hexp : ∫ t in a..b, (g t - I1) ^ 2 =
        (∫ t in a..b, g t ^ 2) - 2 * I1 * I1 + I1 ^ 2 * 1 := by
      have hsub_eq : (fun t => (g t - I1) ^ 2) =
          (fun t => g t ^ 2 - (2 * I1) * g t + I1 ^ 2) := by ext t; ring
      rw [hsub_eq, intervalIntegral.integral_add (hint_g2.sub (hint_g.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hint_g2 (hint_g.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hlen]
      ring
    linarith
  have hcont_B : ContinuousOn (fun t : ℝ => t ^ 2 / (B - t ^ 2)) (Set.uIcc a b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht; exact ne_of_gt (hB_pos t ht)
  apply le_trans hcs
  apply intervalIntegral.integral_mono_on hab hint_g2 hcont_B.intervalIntegrable
  intro t ht
  have htu : t ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ht
  dsimp only [g]
  rw [div_pow, Real.sq_sqrt (hA_pos t htu).le]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (hB_pos t htu) (by linarith)

/-- **Theorem 3c (Exact Analytic Even-Width Discrete `u₁ + u₂ + u₃` Hellinger Bound for ALL `m ≥ 1, e : ℤ`)**:
For every `m ≥ 1` (width `n = 2m`, half-width `M = 3m - 3/2`, `M + 1 = (6m - 1) / 2`) and every shift `e : ℤ`,
the discrete 3-fold uniform convolution `discIH3Even m` (`u_i ~ Unif{0, ..., 2m - 1}`) satisfies
`H²(discIH3Even m, shift (discIH3Even m) e) ≤ (I(IH_3) / (2 (6m - 1)²)) · e²`,
closing Open Problem #2 for every even width `n = 2m` and in particular every power-of-two width `2^k`. -/
theorem discIH3_even_hellingerSq_le (m : ℕ) (hm : 1 ≤ m) (e : ℤ) :
    hellingerSq (discIH3Even m) (shift (discIH3Even m) e) ≤
      (ih3FisherConst / (2 * (6 * (m : ℝ) - 1) ^ 2)) * (e : ℝ) ^ 2 := by
  have hsub := hellingerSq_shift_le_sq_mul_one (S := Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3))
    (discIH3Even_nonneg m) (fun x hx => discIH3Even_supp m hx) (discIH3Even_sum_eq_one m hm) e
  suffices h1 : hellingerSq (discIH3Even m) (shift (discIH3Even m) 1) ≤
      ih3FisherConst / (2 * (6 * (m : ℝ) - 1) ^ 2) by
    have hnn : (0 : ℝ) ≤ (e : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  set N : ℝ := 2 * (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hN_pos : 0 < N := by positivity
  have hN3_pos : 0 < N ^ 3 := by positivity
  -- Step 1: Rewrite H²(discIH3Even m, shift 1) via reflection symmetry around 3m - 1
  have hh2_eq : hellingerSq (discIH3Even m) (shift (discIH3Even m) 1) =
      (∑ k ∈ Finset.Icc 1 (3 * m - 1),
        (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
          Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2) / N ^ 3 := by
    set S₀ := Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 3)
    set S₁ := Finset.Icc (1 : ℤ) (6 * (m : ℤ) - 2)
    have hS1_supp : ∀ x, x ∉ S₁ → shift (discIH3Even m) 1 x = 0 := by
      intro x hx
      unfold shift
      apply discIH3Even_supp m
      intro hm'
      apply hx
      simp only [S₁, Finset.mem_Icc] at hm' ⊢
      omega
    have hS1_sum : ∑ x ∈ S₁, shift (discIH3Even m) 1 x = 1 := by
      have hbij : ∑ x ∈ S₁, shift (discIH3Even m) 1 x = ∑ y ∈ S₀, discIH3Even m y := by
        refine Finset.sum_nbij (fun x => x - 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [S₁, S₀, Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ _ x₂ _ h; have h' : x₁ - 1 = x₂ - 1 := h; omega
        · intro y hy
          simp only [S₀, Finset.mem_coe, Finset.mem_Icc] at hy
          exact ⟨y + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by change y + 1 - 1 = y; omega⟩
        · intro x _; rfl
      rw [hbij]; exact discIH3Even_sum_eq_one m hm
    have h2 := two_mul_hellingerSq_eq_sum_sq (Q := shift (discIH3Even m) 1)
      (discIH3Even_nonneg m) (fun x => discIH3Even_nonneg m (x - 1))
      (fun x hx => discIH3Even_supp m hx) hS1_supp (discIH3Even_sum_eq_one m hm) hS1_sum
    have hU : S₀ ∪ S₁ = Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 2) := by
      ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hU] at h2
    let embR : ℕ ↪ ℤ := ⟨fun k : ℕ => 3 * (m : ℤ) - 1 + (k : ℤ), fun a b h => by
      have h' : 3 * (m : ℤ) - 1 + (a : ℤ) = 3 * (m : ℤ) - 1 + (b : ℤ) := h; omega⟩
    let embL : ℕ ↪ ℤ := ⟨fun k : ℕ => 3 * (m : ℤ) - 1 - (k : ℤ), fun a b h => by
      have h' : 3 * (m : ℤ) - 1 - (a : ℤ) = 3 * (m : ℤ) - 1 - (b : ℤ) := h; omega⟩
    have hsplit : Finset.Icc (0 : ℤ) (6 * (m : ℤ) - 2) =
        insert (3 * (m : ℤ) - 1)
          ((Finset.Icc (1 : ℕ) (3 * m - 1)).map embR ∪
            (Finset.Icc (1 : ℕ) (3 * m - 1)).map embL) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
      constructor
      · intro hx
        rcases lt_trichotomy x (3 * (m : ℤ) - 1) with hlt | heq | hgt
        · right; right
          refine ⟨(3 * (m : ℤ) - 1 - x).toNat, ⟨by omega, by omega⟩, ?_⟩
          change 3 * (m : ℤ) - 1 - ((3 * (m : ℤ) - 1 - x).toNat : ℤ) = x; omega
        · left; exact heq
        · right; left
          refine ⟨(x - (3 * (m : ℤ) - 1)).toNat, ⟨by omega, by omega⟩, ?_⟩
          change 3 * (m : ℤ) - 1 + ((x - (3 * (m : ℤ) - 1)).toNat : ℤ) = x; omega
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
        · omega
        · change 0 ≤ 3 * (m : ℤ) - 1 + (k : ℤ) ∧ 3 * (m : ℤ) - 1 + (k : ℤ) ≤ 6 * (m : ℤ) - 2
          omega
        · change 0 ≤ 3 * (m : ℤ) - 1 - (k : ℤ) ∧ 3 * (m : ℤ) - 1 - (k : ℤ) ≤ 6 * (m : ℤ) - 2
          omega
    rw [hsplit, Finset.sum_insert, Finset.sum_union, Finset.sum_map, Finset.sum_map] at h2
    · -- Center term at x = 3m - 1 vanishes because c(3m - 1) = c(3m - 2)
      have hcenter : (Real.sqrt (discIH3Even m (3 * (m : ℤ) - 1)) -
          Real.sqrt (shift (discIH3Even m) 1 (3 * (m : ℤ) - 1))) ^ 2 = 0 := by
        unfold shift discIH3Even
        have hsym := discIH3EvenCount_symm m (3 * (m : ℤ) - 1)
        have harg : 6 * (m : ℤ) - 3 - (3 * (m : ℤ) - 1) = 3 * (m : ℤ) - 1 - 1 := by omega
        rw [harg] at hsym
        rw [hsym, sub_self, zero_pow (by norm_num)]
      have hsym_term : ∀ k ∈ Finset.Icc 1 (3 * m - 1),
          (Real.sqrt (discIH3Even m (embL k)) - Real.sqrt (shift (discIH3Even m) 1 (embL k))) ^ 2 =
          (Real.sqrt (discIH3Even m (embR k)) - Real.sqrt (shift (discIH3Even m) 1 (embR k))) ^ 2 := by
        intro k _
        change (Real.sqrt (discIH3Even m (3 * (m : ℤ) - 1 - (k : ℤ))) -
            Real.sqrt (shift (discIH3Even m) 1 (3 * (m : ℤ) - 1 - (k : ℤ)))) ^ 2 =
          (Real.sqrt (discIH3Even m (3 * (m : ℤ) - 1 + (k : ℤ))) -
            Real.sqrt (shift (discIH3Even m) 1 (3 * (m : ℤ) - 1 + (k : ℤ)))) ^ 2
        unfold shift discIH3Even
        have hs1 := discIH3EvenCount_symm m (3 * (m : ℤ) - 1 + (k : ℤ))
        have ha1 : 6 * (m : ℤ) - 3 - (3 * (m : ℤ) - 1 + (k : ℤ)) =
            3 * (m : ℤ) - 1 - (k : ℤ) - 1 := by omega
        rw [ha1] at hs1
        have hs2 := discIH3EvenCount_symm m (3 * (m : ℤ) - 1 + (k : ℤ) - 1)
        have ha2 : 6 * (m : ℤ) - 3 - (3 * (m : ℤ) - 1 + (k : ℤ) - 1) =
            3 * (m : ℤ) - 1 - (k : ℤ) := by omega
        rw [ha2] at hs2
        rw [hs1, hs2]
        ring
      have hpos_term : ∀ k ∈ Finset.Icc 1 (3 * m - 1),
          (Real.sqrt (discIH3Even m (embR k)) - Real.sqrt (shift (discIH3Even m) 1 (embR k))) ^ 2 =
          (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
            Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 / N ^ 3 := by
        intro k _
        change (Real.sqrt (discIH3Even m (3 * (m : ℤ) - 1 + (k : ℤ))) -
            Real.sqrt (shift (discIH3Even m) 1 (3 * (m : ℤ) - 1 + (k : ℤ)))) ^ 2 = _
        unfold shift discIH3Even
        have hsub : 3 * (m : ℤ) - 1 + (k : ℤ) - 1 = 3 * (m : ℤ) - 2 + (k : ℤ) := by omega
        rw [hsub, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
          ← sub_div, div_pow, Real.sq_sqrt hN3_pos.le]
        ring
      rw [hcenter, zero_add, Finset.sum_congr rfl hsym_term, Finset.sum_congr rfl hpos_term] at h2
      simp_rw [div_eq_mul_inv] at h2 ⊢
      rw [← Finset.sum_mul] at h2
      linarith
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨k₁, hk1, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨k₂, hk2, h⟩
      simp only [Finset.mem_Icc] at hk1 hk2
      have h' : 3 * (m : ℤ) - 1 - (k₂ : ℤ) = 3 * (m : ℤ) - 1 + (k₁ : ℤ) := h
      omega
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_Icc]
      rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · have h' : 3 * (m : ℤ) - 1 + (k : ℤ) = 3 * (m : ℤ) - 1 := h; omega
      · have h' : 3 * (m : ℤ) - 1 - (k : ℤ) = 3 * (m : ℤ) - 1 := h; omega
  rw [hh2_eq, div_le_iff₀ hN3_pos]
  -- Split sum into inner [1, m - 1] and outer [m, 3m - 1]
  have hsplit_sum :
      ∑ k ∈ Finset.Icc 1 (3 * m - 1),
          (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
            Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 =
        (∑ k ∈ Finset.Icc 1 (m - 1),
          (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
            Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2) +
        (∑ k ∈ Finset.Icc m (3 * m - 1),
          (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
            Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2) := by
    have hu : Finset.Icc 1 (3 * m - 1) = Finset.Icc 1 (m - 1) ∪ Finset.Icc m (3 * m - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hu, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hsplit_sum]
  -- Step 2: Outer sum upper bound: ≤ m + 3/5 - 1 / (8 * (2m + 1/4))
  have houter_ub :
      ∑ k ∈ Finset.Icc m (3 * m - 1),
          (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
            Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 ≤
        (m : ℝ) + 3 / 5 - 1 / (8 * (2 * (m : ℝ) + 1 / 4)) := by
    have hbij : ∑ k ∈ Finset.Icc m (3 * m - 1),
          (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
            Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 =
        ∑ j ∈ Finset.range (2 * m),
          (((j : ℝ) + 1) / 2) * (Real.sqrt ((j : ℝ) + 2) - Real.sqrt (j : ℝ)) ^ 2 := by
      refine Finset.sum_nbij (fun k => 3 * m - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        have h' : 3 * m - 1 - k₁ = 3 * m - 1 - k₂ := h; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨3 * m - 1 - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by change 3 * m - 1 - (3 * m - 1 - j) = j; omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        set j : ℕ := 3 * m - 1 - k
        have ha1 : 3 * (m : ℤ) - 2 + (k : ℤ) = 6 * (m : ℤ) - 2 - ((j + 1 : ℕ) : ℤ) := by omega
        have ha2 : 3 * (m : ℤ) - 1 + (k : ℤ) = 6 * (m : ℤ) - 2 - (j : ℤ) := by omega
        rw [ha1, ha2, discIH3EvenCount_cast_outer_high hm (by omega),
          discIH3EvenCount_cast_outer_high hm (by omega)]
        push_cast
        have harg1 : (((j : ℝ) + 1) * ((j : ℝ) + 1 + 1)) / 2 = (((j : ℝ) + 1) / 2) * ((j : ℝ) + 2) := by
          ring
        have harg2 : ((j : ℝ) * ((j : ℝ) + 1)) / 2 = (((j : ℝ) + 1) / 2) * (j : ℝ) := by ring
        rw [harg1, harg2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          ← mul_sub, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hbij]
    have hsplit0 : Finset.range (2 * m) = insert 0 (Finset.Icc 1 (2 * m - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit0, Finset.sum_insert (by simp)]
    have hj0 : (((0 : ℕ) : ℝ) + 1) / 2 * (Real.sqrt (((0 : ℕ) : ℝ) + 2) - Real.sqrt (0 : ℕ)) ^ 2 = 1 := by
      simp only [Nat.cast_zero, zero_add, Real.sqrt_zero, sub_zero, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hj0]
    have htail_le :
        ∑ j ∈ Finset.Icc 1 (2 * m - 1),
            (((j : ℝ) + 1) / 2) * (Real.sqrt ((j : ℝ) + 2) - Real.sqrt (j : ℝ)) ^ 2 ≤
          ∑ j ∈ Finset.Icc 1 (2 * m - 1),
            (1 / 2 + (1 / 8 : ℝ) * (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4))) :=
      Finset.sum_le_sum fun j hj => discIH3_outer_step_le (Finset.mem_Icc.mp hj).1
    have htele :
        ∑ j ∈ Finset.Icc 1 (2 * m - 1), (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4)) =
          4 / 5 - 1 / (2 * (m : ℝ) + 1 / 4) := by
      have hbij' : ∑ j ∈ Finset.Icc 1 (2 * m - 1), (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4)) =
          ∑ r ∈ Finset.range (2 * m - 1),
            (1 / (((r : ℝ) + 1) + 1 / 4) - 1 / ((((r + 1 : ℕ) : ℝ) + 1) + 1 / 4)) := by
        refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
          have h' : j₁ - 1 = j₂ - 1 := h; omega
        · intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr
          exact ⟨r + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by change r + 1 - 1 = r; omega⟩
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have h1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by rw [Nat.cast_sub hj.1]; push_cast; ring
          have h2 : (((j - 1 + 1 : ℕ) : ℝ) + 1) + 1 / 4 = (j : ℝ) + 5 / 4 := by
            have : j - 1 + 1 = j := by omega
            rw [this]; ring
          rw [h1, h2]
      rw [hbij', Finset.sum_range_sub' (fun r : ℕ => 1 / (((r : ℝ) + 1) + 1 / 4)) (2 * m - 1)]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      ring
    have hsum_rhs :
        ∑ j ∈ Finset.Icc 1 (2 * m - 1),
            (1 / 2 + (1 / 8 : ℝ) * (1 / ((j : ℝ) + 1 / 4) - 1 / ((j : ℝ) + 5 / 4))) =
          (m : ℝ) - 1 / 2 + 1 / 10 - 1 / (8 * (2 * (m : ℝ) + 1 / 4)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele, Finset.sum_const, Nat.card_Icc]
      have hcard : 2 * m - 1 + 1 - 1 = 2 * m - 1 := by omega
      rw [hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      have hden : 2 * (m : ℝ) + 1 / 4 ≠ 0 := by positivity
      field_simp [hden]
      ring
    linarith
  -- Step 3: Inner sum upper bound via integral + midpoint convexity
  set C : ℝ := Real.sqrt 3 * Real.log (2 + Real.sqrt 3)
  set u_mid : ℝ := (4 * (m : ℝ) - 1) / (4 * (m : ℝ))
  have hinner_ub :
      ∑ k ∈ Finset.Icc 1 (m - 1),
          (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
            Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 ≤
        ((m : ℝ) / 2) * C - (m : ℝ) - (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)) := by
    set gB : ℝ → ℝ := fun t => t ^ 2 / (3 * (m : ℝ) ^ 2 - t ^ 2)
    have hgB_cont : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ (m : ℝ) → ContinuousOn gB (Set.uIcc a b) := by
      intro a b ha hab hb
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : 0 ≤ t := le_trans ha ht.1
      have ht2 : t ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith [ht.2]
      nlinarith [hm_pos]
    have hsum_int :
        ∑ k ∈ Finset.Icc 1 (m - 1),
            (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
              Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 ≤
          ∫ t in (0 : ℝ)..((m : ℝ) - 1 / 2), gB t := by
      have hsub_half :
          ∑ k ∈ Finset.Icc 1 (m - 1),
              (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
                Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2 ≤
            ∫ t in (1 / 2 : ℝ)..((m : ℝ) - 1 / 2), gB t := by
        calc ∑ k ∈ Finset.Icc 1 (m - 1),
              (Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 2 + (k : ℤ)) : ℝ) -
                Real.sqrt (discIH3EvenCount m (3 * (m : ℤ) - 1 + (k : ℤ)) : ℝ)) ^ 2
            ≤ ∑ k ∈ Finset.Icc 1 (m - 1),
                ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gB t :=
              Finset.sum_le_sum fun k hk =>
                discIH3_even_inner_step_le hm (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
          _ = ∫ t in (1 / 2 : ℝ)..((m : ℝ) - 1 / 2), gB t := by
              have hrec : ∀ n : ℕ, n ≤ m - 1 →
                  ∑ k ∈ Finset.Icc 1 n,
                      ∫ t in ((k : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), gB t =
                    ∫ t in (1 / 2 : ℝ)..((n : ℝ) + 1 / 2), gB t := by
                intro n hn
                induction n with
                | zero => simp
                | succ r ih =>
                  have hu : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
                  rw [hu, Finset.sum_insert hnot, ih (by omega), add_comm]
                  have hshift : ((r + 1 : ℕ) : ℝ) - 1 / 2 = (r : ℝ) + 1 / 2 := by push_cast; ring
                  rw [hshift]
                  have hr_le : (r : ℝ) + 1 / 2 ≤ (m : ℝ) := by
                    have : (r : ℝ) ≤ (m : ℝ) - 1 := by
                      have : (r : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ m - 1)
                      rwa [Nat.cast_sub hm, Nat.cast_one] at this
                    linarith
                  have hr1_le : ((r + 1 : ℕ) : ℝ) + 1 / 2 ≤ (m : ℝ) := by
                    have : ((r + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hn
                    rw [Nat.cast_sub hm, Nat.cast_one] at this
                    linarith
                  exact intervalIntegral.integral_add_adjacent_intervals
                    (hgB_cont (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) r]) hr_le).intervalIntegrable
                    (hgB_cont (by positivity) (by push_cast; linarith) hr1_le).intervalIntegrable
              have hfin := hrec (m - 1) le_rfl
              have hupper : ((m - 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by
                rw [Nat.cast_sub hm]; push_cast; ring
              rwa [hupper] at hfin
      have h0_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), gB t := by
        apply intervalIntegral.integral_nonneg (by norm_num)
        intro t ht
        dsimp only [gB]
        have ht2 : t ^ 2 ≤ (m : ℝ) ^ 2 := by
          have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [ht.1, ht.2]
        have hden : 0 < 3 * (m : ℝ) ^ 2 - t ^ 2 := by nlinarith [hm_pos]
        exact div_nonneg (sq_nonneg t) hden.le
      have hjoin : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), gB t) +
          (∫ t in (1 / 2 : ℝ)..((m : ℝ) - 1 / 2), gB t) =
          ∫ t in (0 : ℝ)..((m : ℝ) - 1 / 2), gB t := by
        have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact intervalIntegral.integral_add_adjacent_intervals
          (hgB_cont le_rfl (by norm_num) (by linarith)).intervalIntegrable
          (hgB_cont (by norm_num) (by linarith) (by linarith)).intervalIntegrable
      linarith
    have hsplit_int :
        (∫ t in (0 : ℝ)..((m : ℝ) - 1 / 2), gB t) + (∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), gB t) =
          ∫ t in (0 : ℝ)..(m : ℝ), gB t := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact intervalIntegral.integral_add_adjacent_intervals
        (hgB_cont le_rfl (by linarith) (by linarith)).intervalIntegrable
        (hgB_cont (by linarith) (by linarith) le_rfl).intervalIntegrable
    have hfull : ∫ t in (0 : ℝ)..(m : ℝ), gB t = ((m : ℝ) / 2) * C - (m : ℝ) := by
      set c : ℝ := Real.sqrt 3 * (m : ℝ)
      have hc_pos : 0 < c := by positivity
      have hc2 : c ^ 2 = 3 * (m : ℝ) ^ 2 := by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hgB_eq : ∀ t, gB t = t ^ 2 / (c ^ 2 - t ^ 2) := fun t => by dsimp only [gB]; rw [hc2]
      simp_rw [hgB_eq]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (m : ℝ),
          HasDerivAt (fun x => (c / 2) * Real.log ((c + x) / (c - x)) - x)
            (t ^ 2 / (c ^ 2 - t ^ 2)) t := by
        intro t ht
        rw [Set.uIcc_of_le (Nat.cast_nonneg m)] at ht
        have hs1 : (1 : ℝ) < Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact hasDerivAt_fisher_inner_antideriv (by linarith [ht.1])
          (by dsimp only [c]; nlinarith [ht.2])
      have hint_full : IntervalIntegrable (fun t => t ^ 2 / (c ^ 2 - t ^ 2)) volume 0 (m : ℝ) := by
        have h : IntervalIntegrable gB volume 0 (m : ℝ) :=
          (hgB_cont le_rfl (Nat.cast_nonneg m) le_rfl).intervalIntegrable
        have hfn : gB = fun t => t ^ 2 / (c ^ 2 - t ^ 2) := by ext t; exact hgB_eq t
        rwa [hfn] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_full]
      have hrat : (c + (m : ℝ)) / (c - (m : ℝ)) = 2 + Real.sqrt 3 := by
        rw [← sqrt3_add_one_div_sub_one]
        dsimp only [c]
        have hne1 : Real.sqrt 3 - 1 ≠ 0 := by
          have : (1 : ℝ) < Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          linarith
        have hne2 : Real.sqrt 3 * (m : ℝ) - (m : ℝ) ≠ 0 := by
          have : Real.sqrt 3 * (m : ℝ) - (m : ℝ) = (Real.sqrt 3 - 1) * (m : ℝ) := by ring
          rw [this]; exact mul_ne_zero hne1 (ne_of_gt hm_pos)
        field_simp [hne1, hne2]
      have hrat0 : (c + 0) / (c - 0) = 1 := by
        rw [add_zero, sub_zero, div_self (ne_of_gt hc_pos)]
      rw [hrat, hrat0, Real.log_one]
      dsimp only [c, C]; ring
    have htail : (1 / 2 : ℝ) * (u_mid ^ 2 / (3 - u_mid ^ 2)) ≤
        ∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), gB t := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      set u0 : ℝ := ((m : ℝ) - 1 / 2) / (m : ℝ)
      have hu0 : 0 ≤ u0 := div_nonneg (by linarith) hm_pos.le
      have hu1 : u0 ≤ 1 := by
        dsimp only [u0]; rw [div_le_one hm_pos]; linarith
      have hsub : ∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), gB t =
          (m : ℝ) * ∫ s in u0..(1 : ℝ), s ^ 2 / (3 - s ^ 2) := by
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun t => gB t) (a := u0) (b := 1) (c := (m : ℝ))
        have h1 : (m : ℝ) * u0 = (m : ℝ) - 1 / 2 := by
          dsimp only [u0]; field_simp [ne_of_gt hm_pos]
        have h2 : (m : ℝ) * (1 : ℝ) = (m : ℝ) := mul_one _
        rw [h1, h2, smul_eq_mul] at hcomp
        have hinv : (m : ℝ)⁻¹ * (∫ t in ((m : ℝ) - 1 / 2)..(m : ℝ), gB t) =
            ∫ s in u0..(1 : ℝ), s ^ 2 / (3 - s ^ 2) := by
          rw [← hcomp (ne_of_gt hm_pos)]
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le hu1] at hs
          dsimp only [gB]
          have hm2 : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hm_pos)
          have hs0 : 0 ≤ s := le_trans hu0 hs.1
          have h3s : 3 - s ^ 2 ≠ 0 := by nlinarith [hs.2]
          have hfac : 3 * (m : ℝ) ^ 2 - ((m : ℝ) * s) ^ 2 = (m : ℝ) ^ 2 * (3 - s ^ 2) := by ring
          rw [hfac]
          field_simp [hm2, h3s]
        rw [← hinv, mul_inv_cancel_left₀ (ne_of_gt hm_pos)]
      rw [hsub]
      have hmid := integral_inner_tail_ge_midpoint hu0 hu1
      have hmid_eq : (u0 + 1) / 2 = u_mid := by
        dsimp only [u0, u_mid]
        have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        field_simp [hne]
        ring
      have hlen_eq : (m : ℝ) * (1 - u0) = 1 / 2 := by
        dsimp only [u0]
        have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        field_simp [hne]
        ring
      rw [hmid_eq] at hmid
      have hmul := mul_le_mul_of_nonneg_left hmid hm_pos.le
      rw [← mul_assoc, hlen_eq] at hmul
      exact hmul
    linarith
  -- Step 4: Combine outer + inner ≤ ih3FisherConst / (2*(6m-1)^2) * (2m)^3
  have h6m1_pos : (0 : ℝ) < 6 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have htarget_eq : ih3FisherConst / (2 * (6 * (m : ℝ) - 1) ^ 2) * N ^ 3 =
      ((m : ℝ) / 2) * C + ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2)) * C := by
    unfold ih3FisherConst
    dsimp only [C, N]
    have hden : 6 * (m : ℝ) - 1 ≠ 0 := ne_of_gt h6m1_pos
    field_simp [hden]
    ring
  rw [htarget_eq]
  have hC_ge : (57 : ℝ) / 25 ≤ C := sqrt3_mul_log_ge_57_div_25
  have hC_coef_nn : 0 ≤ (m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2) := by
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hnum : 0 ≤ (m : ℝ) * (12 * (m : ℝ) - 1) := by nlinarith
    exact div_nonneg hnum (by positivity)
  have hC_term :
      ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2)) * ((57 : ℝ) / 25) ≤
        ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2)) * C :=
    mul_le_mul_of_nonneg_left hC_ge hC_coef_nn
  -- Pure rational inequality in m ≥ 1 (k = m - 1 ≥ 0 has strictly positive coefficients!)
  have hpoly :
      (3 / 5 : ℝ) - 1 / (8 * (2 * (m : ℝ) + 1 / 4)) - (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)) ≤
        ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2)) * ((57 : ℝ) / 25) := by
    set k : ℝ := (m : ℝ) - 1
    have hk : 0 ≤ k := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm_eq : (m : ℝ) = k + 1 := by dsimp only [k]; ring
    have hd3 : (0 : ℝ) < 3 - u_mid ^ 2 := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hu_lt : u_mid < 1 := by
        dsimp only [u_mid]; rw [div_lt_one (by positivity)]; linarith
      have hu_nn : 0 ≤ u_mid := by
        dsimp only [u_mid]; exact div_nonneg (by linarith) (by positivity)
      nlinarith
    have hD_pos : (0 : ℝ) < 3 * (4 * (m : ℝ)) ^ 2 - (4 * (m : ℝ) - 1) ^ 2 := by
      have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hclear : 0 ≤
        (((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2)) * ((57 : ℝ) / 25) -
          ((3 / 5 : ℝ) - 1 / (8 * (2 * (m : ℝ) + 1 / 4)) -
            (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)))) *
          (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) *
            (3 * (4 * (m : ℝ)) ^ 2 - (4 * (m : ℝ) - 1) ^ 2)) := by
      have hsimp :
          (((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2)) * ((57 : ℝ) / 25) -
            ((3 / 5 : ℝ) - 1 / (8 * (2 * (m : ℝ) + 1 / 4)) -
              (1 / 2) * (u_mid ^ 2 / (3 - u_mid ^ 2)))) *
            (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) *
              (3 * (4 * (m : ℝ)) ^ 2 - (4 * (m : ℝ) - 1) ^ 2)) =
          27648 * k ^ 5 + 111744 * k ^ 4 + 243712 * k ^ 3 + 326584 * k ^ 2 +
            230562 * k + 63654 := by
        dsimp only [u_mid]
        set D : ℝ := 3 * (4 * (m : ℝ)) ^ 2 - (4 * (m : ℝ) - 1) ^ 2
        have hD : D ≠ 0 := ne_of_gt hD_pos
        have h4 : 4 * (m : ℝ) ≠ 0 := by positivity
        have h3 : 3 - ((4 * (m : ℝ) - 1) / (4 * (m : ℝ))) ^ 2 ≠ 0 := ne_of_gt hd3
        have hu_rew : ((4 * (m : ℝ) - 1) / (4 * (m : ℝ))) ^ 2 /
              (3 - ((4 * (m : ℝ) - 1) / (4 * (m : ℝ))) ^ 2) =
            (4 * (m : ℝ) - 1) ^ 2 / D := by
          dsimp only [D]
          field_simp [h4, h3, hD]
        rw [hu_rew]
        have h1 : 6 * (m : ℝ) - 1 ≠ 0 := ne_of_gt h6m1_pos
        have h2' : 8 * (m : ℝ) + 1 ≠ 0 := by positivity
        have h8eq : 8 * (2 * (m : ℝ) + 1 / 4) = 2 * (8 * (m : ℝ) + 1) := by ring
        rw [h8eq]
        have hclearD :
            ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2) * (57 / 25) -
              (3 / 5 - 1 / (2 * (8 * (m : ℝ) + 1)) - 1 / 2 * ((4 * (m : ℝ) - 1) ^ 2 / D))) *
              (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) =
            114 * (m : ℝ) * (12 * (m : ℝ) - 1) * (8 * (m : ℝ) + 1) * D -
              60 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D +
              50 * (6 * (m : ℝ) - 1) ^ 2 * D +
              50 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * (4 * (m : ℝ) - 1) ^ 2 := by
          have h1s : (6 * (m : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h1
          have ht1 : ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2) * (57 / 25)) *
              (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) =
              114 * (m : ℝ) * (12 * (m : ℝ) - 1) * (8 * (m : ℝ) + 1) * D := by
            set S : ℝ := (6 * (m : ℝ) - 1) ^ 2
            have hS : S ≠ 0 := h1s
            field_simp [hS]; ring
          have ht2 : (1 / (2 * (8 * (m : ℝ) + 1))) *
              (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) =
              50 * (6 * (m : ℝ) - 1) ^ 2 * D := by
            field_simp [h2']; ring
          have ht3 : (1 / 2 * ((4 * (m : ℝ) - 1) ^ 2 / D)) *
              (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) =
              50 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * (4 * (m : ℝ) - 1) ^ 2 := by
            field_simp [hD]; ring
          have hdist :
              ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2) * (57 / 25) -
                (3 / 5 - 1 / (2 * (8 * (m : ℝ) + 1)) - 1 / 2 * ((4 * (m : ℝ) - 1) ^ 2 / D))) *
                (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) =
              ((m : ℝ) * (12 * (m : ℝ) - 1) / (2 * (6 * (m : ℝ) - 1) ^ 2) * (57 / 25)) *
                (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) -
              (3 / 5) * (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) +
              (1 / (2 * (8 * (m : ℝ) + 1))) *
                (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) +
              (1 / 2 * ((4 * (m : ℝ) - 1) ^ 2 / D)) *
                (100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) * D) := by ring
          rw [hdist, ht1, ht2, ht3]; ring
        rw [hclearD]
        dsimp only [D]
        rw [hm_eq]
        ring
      rw [hsimp]
      positivity
    have hfac_pos : 0 < 100 * (6 * (m : ℝ) - 1) ^ 2 * (8 * (m : ℝ) + 1) *
        (3 * (4 * (m : ℝ)) ^ 2 - (4 * (m : ℝ) - 1) ^ 2) := by
      positivity
    have hnonneg := nonneg_of_mul_nonneg_left hclear hfac_pos
    linarith
  linarith

/-- **Corollary (Power-of-Two Bit-Masked `u₁ + u₂ + u₃` Bound for ALL `k ≥ 1, e : ℤ`)**:
For every bit-width `k ≥ 1` (`n = 2^k`, zero rejection sampling, `u_i ~ Unif{0, ..., 2^k - 1}`,
exact half-width `M = (3/2)(2^k - 1)`),
`H²(discIH3Even (2^(k-1)), shift (discIH3Even (2^(k-1))) e) ≤ (I(IH_3) / (8 (M + 1)²)) · e²`. -/
theorem discIH3_pow2_hellingerSq_le (k : ℕ) (hk : 1 ≤ k) (e : ℤ) :
    hellingerSq (discIH3Even (2 ^ (k - 1))) (shift (discIH3Even (2 ^ (k - 1))) e) ≤
      (ih3FisherConst / (8 * ((3 / 2 : ℝ) * ((2 : ℝ) ^ k - 1) + 1) ^ 2)) * (e : ℝ) ^ 2 := by
  have hm : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have h := discIH3_even_hellingerSq_le (2 ^ (k - 1)) hm e
  have hpow : (2 : ℝ) * ((2 ^ (k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ k := by
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hden : 2 * (6 * ((2 ^ (k - 1) : ℕ) : ℝ) - 1) ^ 2 =
      8 * ((3 / 2 : ℝ) * ((2 : ℝ) ^ k - 1) + 1) ^ 2 := by
    rw [← hpow]; ring
  rwa [hden] at h

end FHEMinimaxFlooding
