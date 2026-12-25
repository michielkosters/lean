module

public import FDPUniversalOptimality.CompleteClass
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
set_option autoImplicit false

namespace FDPUniversalOptimality

open Filter Topology MeasureTheory Finset BigOperators

/-! ### Section 1: Approximate `(ε, δ)`-DP Trade-off Function `f_edp` -/

/-- The exact `(ε, δ)`-differential privacy trade-off function
`f_{ε,δ}(α) = max(0, 1 - δ - e^ε α, e^{-ε}(1 - δ - α))`. -/
noncomputable def f_edp (ε δ α : ℝ) : ℝ :=
  max 0 (max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α)))

lemma f_edp_antitoneOn {ε δ : ℝ} :
    AntitoneOn (f_edp ε δ) (Set.Icc (0 : ℝ) 1) := by
  intro α _ β _ hαβ
  unfold f_edp
  have he1 : 0 ≤ Real.exp ε := le_of_lt (Real.exp_pos ε)
  have he2 : 0 ≤ Real.exp (-ε) := le_of_lt (Real.exp_pos (-ε))
  apply max_le_max_left 0
  apply max_le_max
  · nlinarith
  · nlinarith

lemma f_edp_mem_Icc {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, f_edp ε δ α ∈ Set.Icc (0 : ℝ) 1 := by
  intro α hα
  unfold f_edp
  refine ⟨le_max_left _ _, max_le zero_le_one (max_le ?_ ?_)⟩
  · have : 0 ≤ Real.exp ε * α := mul_nonneg (le_of_lt (Real.exp_pos ε)) hα.1
    linarith
  · have hlt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    nlinarith [hα.1]

lemma f_edp_one {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) : f_edp ε δ 1 = 0 := by
  unfold f_edp
  have he1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have he2 : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  apply max_eq_left
  apply max_le <;> nlinarith

lemma f_edp_zero {ε δ : ℝ} (hε : 0 < ε) (hδ1 : δ < 1) :
    f_edp ε δ 0 = 1 - δ := by
  unfold f_edp
  have he2 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : Real.exp (-ε) * (1 - δ - 0) ≤ 1 - δ - Real.exp ε * 0 := by nlinarith
  rw [max_eq_left h1]
  have h2 : 0 ≤ 1 - δ - Real.exp ε * 0 := by linarith
  rw [max_eq_right h2]
  ring

/-- `f_edp ε δ` is convex on `[0, 1]` (pointwise max of three affine functions). -/
theorem convexOn_f_edp {ε δ : ℝ} :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (f_edp ε δ) := by
  have hconv0 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => (0 : ℝ)) :=
    convexOn_const 0 (convex_Icc 0 1)
  have hconv1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun α : ℝ => 1 - δ - Real.exp ε * α) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have heq : 1 - δ - Real.exp ε * (a * x + b * y) =
        a * (1 - δ - Real.exp ε * x) + b * (1 - δ - Real.exp ε * y) := by
      linear_combination -(1 - δ) * hab
    linarith
  have hconv2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun α : ℝ => Real.exp (-ε) * (1 - δ - α)) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have heq : Real.exp (-ε) * (1 - δ - (a * x + b * y)) =
        a * (Real.exp (-ε) * (1 - δ - x)) + b * (Real.exp (-ε) * (1 - δ - y)) := by
      linear_combination -(Real.exp (-ε) * (1 - δ)) * hab
    linarith
  have h12 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun α => max (1 - δ - Real.exp ε * α) (Real.exp (-ε) * (1 - δ - α))) :=
    hconv1.sup hconv2
  exact hconv0.sup h12

/-- Exact piecewise characterization of `f_edp` around its fixed point `c = (1 - δ)/(e^ε + 1)`. -/
lemma f_edp_eq_of_le_fixedPoint {ε δ α : ℝ} (hε : 0 < ε) (hδ1 : δ < 1)
    (hα : α ≤ (1 - δ) / (Real.exp ε + 1)) :
    f_edp ε δ α = 1 - δ - Real.exp ε * α := by
  unfold f_edp
  have he_pos : 0 < Real.exp ε := Real.exp_pos ε
  have he_gt1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hden : 0 < Real.exp ε + 1 := by linarith
  have hα' : α * (Real.exp ε + 1) ≤ 1 - δ := (le_div_iff₀ hden).mp hα
  have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have hge0 : 0 ≤ 1 - δ - Real.exp ε * α := by
    have hstep : Real.exp ε * α ≤ (1 - δ) := by
      nlinarith [hα', (show 0 ≤ (1 - δ) by linarith)]
    linarith
  have hge2 : Real.exp (-ε) * (1 - δ - α) ≤ 1 - δ - Real.exp ε * α := by
    have hdiff : (1 - δ - Real.exp ε * α) - Real.exp (-ε) * (1 - δ - α) =
        (1 - Real.exp (-ε)) * (1 - δ - α * (Real.exp ε + 1)) := by
      linear_combination -α * hmul
    have h1m : 0 ≤ 1 - Real.exp (-ε) := by
      have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    nlinarith
  rw [max_eq_left hge2, max_eq_right hge0]

lemma f_edp_eq_of_ge_fixedPoint {ε δ α : ℝ} (hε : 0 < ε)
    (hα : (1 - δ) / (Real.exp ε + 1) ≤ α) :
    f_edp ε δ α = max 0 (Real.exp (-ε) * (1 - δ - α)) := by
  unfold f_edp
  have he_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hden : 0 < Real.exp ε + 1 := by linarith
  have hα' : 1 - δ ≤ α * (Real.exp ε + 1) := (div_le_iff₀ hden).mp hα
  have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have hle : 1 - δ - Real.exp ε * α ≤ Real.exp (-ε) * (1 - δ - α) := by
    have hdiff : Real.exp (-ε) * (1 - δ - α) - (1 - δ - Real.exp ε * α) =
        (1 - Real.exp (-ε)) * (α * (Real.exp ε + 1) - (1 - δ)) := by
      linear_combination α * hmul
    have h1m : 0 ≤ 1 - Real.exp (-ε) := by
      have : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    nlinarith
  rw [max_eq_right hle]

/-- Symmetry (involution) of `f_edp ε δ` on `[0, 1 - δ]`. -/
theorem f_edp_symm {ε δ α : ℝ} (hε : 0 < ε) (hδ1 : δ < 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1 - δ) :
    f_edp ε δ (f_edp ε δ α) = α := by
  have he_pos : 0 < Real.exp ε := Real.exp_pos ε
  have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have hden : 0 < Real.exp ε + 1 := by linarith
  by_cases h : α ≤ (1 - δ) / (Real.exp ε + 1)
  · rw [f_edp_eq_of_le_fixedPoint hε hδ1 h]
    have hge : (1 - δ) / (Real.exp ε + 1) ≤ 1 - δ - Real.exp ε * α := by
      rw [div_le_iff₀ hden]
      have h' : α * (Real.exp ε + 1) ≤ 1 - δ := (le_div_iff₀ hden).mp h
      nlinarith
    rw [f_edp_eq_of_ge_fixedPoint hε hge]
    have hval : Real.exp (-ε) * (1 - δ - (1 - δ - Real.exp ε * α)) = α := by
      linear_combination α * hmul
    rw [hval, max_eq_right hα0]
  · have hge : (1 - δ) / (Real.exp ε + 1) ≤ α := le_of_not_ge h
    rw [f_edp_eq_of_ge_fixedPoint hε hge]
    have hnn : 0 ≤ Real.exp (-ε) * (1 - δ - α) :=
      mul_nonneg (le_of_lt (Real.exp_pos (-ε))) (by linarith)
    rw [max_eq_right hnn]
    have hle : Real.exp (-ε) * (1 - δ - α) ≤ (1 - δ) / (Real.exp ε + 1) := by
      rw [le_div_iff₀ hden]
      have h' : 1 - δ ≤ α * (Real.exp ε + 1) := (div_le_iff₀ hden).mp hge
      have hdiff : (1 - δ) - Real.exp (-ε) * (1 - δ - α) * (Real.exp ε + 1) =
          Real.exp (-ε) * (α * (Real.exp ε + 1) - (1 - δ)) := by
        linear_combination -(1 - δ) * hmul
      have hpos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
      nlinarith
    rw [f_edp_eq_of_le_fixedPoint hε hδ1 hle]
    linear_combination -(1 - δ - α) * hmul

/-- Packaged `TradeOffFn` for approximate `(ε, δ)`-DP (`ε > 0`, `0 ≤ δ < 1`). -/
noncomputable def f_edp_tradeOff {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (_hδ1 : δ < 1) :
    TradeOffFn where
  f := f_edp ε δ
  antitoneOn := f_edp_antitoneOn
  mem_Icc := f_edp_mem_Icc hε hδ0
  map_one := f_edp_one hε hδ0

/-! ### Section 2: Continuous Pure Tulap(`ε, 0`) CDF `tulapPureCDF` and Density `tulapPurePDF` -/

/-- Continuous pure `ε`-DP Tulap(0, `e^{-ε}`, 0) CDF `G_b(x)` with `b = e^{-ε}`. -/
noncomputable def tulapPureCDF (ε : ℝ) (x : ℝ) : ℝ :=
  if ⌊x + 1 / 2⌋ ≤ 0 then
    Real.exp (-ε) ^ (-⌊x + 1 / 2⌋).toNat / (1 + Real.exp (-ε)) *
      (Real.exp (-ε) + (1 - Real.exp (-ε)) * (x - (⌊x + 1 / 2⌋ : ℝ) + 1 / 2))
  else
    1 - Real.exp (-ε) ^ ⌊x + 1 / 2⌋.toNat / (1 + Real.exp (-ε)) *
      (1 - (1 - Real.exp (-ε)) * (x - (⌊x + 1 / 2⌋ : ℝ) + 1 / 2))

/-- Explicit formula for `tulapPureCDF ε` on the closed unit interval `[k - 1/2, k + 1/2]`
for any integer `k : ℤ`. -/
lemma tulapPureCDF_on_Icc (ε : ℝ) (k : ℤ) {x : ℝ}
    (hx1 : (k : ℝ) - 1 / 2 ≤ x) (hx2 : x ≤ (k : ℝ) + 1 / 2) :
    tulapPureCDF ε x =
      if k ≤ 0 then
        Real.exp (-ε) ^ (-k).toNat / (1 + Real.exp (-ε)) *
          (Real.exp (-ε) + (1 - Real.exp (-ε)) * (x - (k : ℝ) + 1 / 2))
      else
        1 - Real.exp (-ε) ^ k.toNat / (1 + Real.exp (-ε)) *
          (1 - (1 - Real.exp (-ε)) * (x - (k : ℝ) + 1 / 2)) := by
  by_cases hlt : x < (k : ℝ) + 1 / 2
  · have hfl : ⌊x + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    unfold tulapPureCDF
    rw [hfl]
  · have hxeq : x = (k : ℝ) + 1 / 2 := le_antisymm hx2 (le_of_not_gt hlt)
    subst hxeq
    have hfl : ⌊((k : ℝ) + 1 / 2) + 1 / 2⌋ = k + 1 := by
      have : ((k : ℝ) + 1 / 2) + 1 / 2 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_intCast]
    unfold tulapPureCDF
    rw [hfl]
    have ht1 : ((k : ℝ) + 1 / 2) - ((k + 1 : ℤ) : ℝ) + 1 / 2 = 0 := by push_cast; ring
    have ht2 : ((k : ℝ) + 1 / 2) - (k : ℝ) + 1 / 2 = 1 := by ring
    rw [ht1, ht2]
    split_ifs with h1 h2 h2
    · have hpow : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      rw [hpow, pow_succ]
      ring
    · omega
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [neg_zero, Int.toNat_zero, pow_zero, zero_add, Int.toNat_one, pow_one, mul_zero,
        sub_zero, mul_one, add_sub_cancel]
      have h1b : 1 + Real.exp (-ε) ≠ 0 := by linarith [Real.exp_pos (-ε)]
      field_simp
      ring
    · have hpow : (k + 1).toNat = k.toNat + 1 := by omega
      rw [hpow, pow_succ]
      ring

lemma tulapPureCDF_neg_half_sub_int (ε : ℝ) (k : ℤ) :
    tulapPureCDF ε ((k : ℝ) - 1 / 2) =
      if k ≤ 0 then Real.exp (-ε) ^ ((-k).toNat + 1) / (1 + Real.exp (-ε))
      else 1 - Real.exp (-ε) ^ k.toNat / (1 + Real.exp (-ε)) := by
  rw [tulapPureCDF_on_Icc ε k le_rfl (by linarith)]
  have ht : (k : ℝ) - 1 / 2 - (k : ℝ) + 1 / 2 = 0 := by ring
  rw [ht]
  split_ifs
  · rw [pow_succ]; ring
  · ring

lemma tulapPureCDF_symm (ε : ℝ) (x : ℝ) :
    tulapPureCDF ε (-x) = 1 - tulapPureCDF ε x := by
  have hgen : ∀ (k : ℤ), (k : ℝ) - 1 / 2 ≤ x → x ≤ (k : ℝ) + 1 / 2 →
      tulapPureCDF ε (-x) = 1 - tulapPureCDF ε x := by
    intro k hk1 hk2
    have hneg1 : ((-k : ℤ) : ℝ) - 1 / 2 ≤ -x := by push_cast; linarith
    have hneg2 : -x ≤ ((-k : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
    rw [tulapPureCDF_on_Icc ε (-k) hneg1 hneg2, tulapPureCDF_on_Icc ε k hk1 hk2]
    have ht : -x - ((-k : ℤ) : ℝ) + 1 / 2 = 1 - (x - (k : ℝ) + 1 / 2) := by push_cast; ring
    rw [ht]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [neg_zero, le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, Int.cast_zero, sub_zero]
      have h1b : 1 + Real.exp (-ε) ≠ 0 := by linarith [Real.exp_pos (-ε)]
      field_simp; ring
    · split_ifs with h1 h2 h2
      · omega
      · have hpow : (- -k).toNat = k.toNat := by omega
        rw [hpow]; ring
      · ring
      · omega
  exact hgen ⌊x + 1 / 2⌋ (by linarith [Int.floor_le (x + 1 / 2)])
    (by linarith [Int.lt_floor_add_one (x + 1 / 2)])

lemma tulapPureCDF_strictMono {ε : ℝ} (hε : 0 < ε) : StrictMono (tulapPureCDF ε) := by
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1b_pos : 0 < 1 + Real.exp (-ε) := by linarith
  have hunit : ∀ (k : ℤ) {u v : ℝ}, (k : ℝ) - 1 / 2 ≤ u → u < v → v ≤ (k : ℝ) + 1 / 2 →
      tulapPureCDF ε u < tulapPureCDF ε v := by
    intro k u v hu huv hv
    rw [tulapPureCDF_on_Icc ε k hu (le_trans (le_of_lt huv) hv),
      tulapPureCDF_on_Icc ε k (le_trans hu (le_of_lt huv)) hv]
    split_ifs
    · have hc : 0 < Real.exp (-ε) ^ (-k).toNat / (1 + Real.exp (-ε)) * (1 - Real.exp (-ε)) := by
        have h1m : 0 < 1 - Real.exp (-ε) := by linarith
        positivity
      nlinarith
    · have hc : 0 < Real.exp (-ε) ^ k.toNat / (1 + Real.exp (-ε)) * (1 - Real.exp (-ε)) := by
        have h1m : 0 < 1 - Real.exp (-ε) := by linarith
        positivity
      nlinarith
  intro x y hxy
  set kx : ℤ := ⌊x + 1 / 2⌋
  set ky : ℤ := ⌊y + 1 / 2⌋
  have hkx1 : (kx : ℝ) - 1 / 2 ≤ x := by linarith [Int.floor_le (x + 1 / 2)]
  have hkx2 : x < (kx : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
  have hky1 : (ky : ℝ) - 1 / 2 ≤ y := by linarith [Int.floor_le (y + 1 / 2)]
  have hky2 : y < (ky : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (y + 1 / 2)]
  have hkle : kx ≤ ky := Int.floor_mono (by linarith)
  by_cases heq : kx = ky
  · rw [← heq] at hky2
    exact hunit kx hkx1 hxy (le_of_lt hky2)
  · have h1 : tulapPureCDF ε x < tulapPureCDF ε ((kx : ℝ) + 1 / 2) :=
      hunit kx hkx1 hkx2 le_rfl
    have hstep : ∀ (d : ℕ) (k : ℤ),
        tulapPureCDF ε ((k : ℝ) - 1 / 2) ≤ tulapPureCDF ε (((k + d : ℤ) : ℝ) - 1 / 2) := by
      intro d
      induction d with
      | zero => intro k; simp
      | succ d ih =>
        intro k
        have hstep1 : tulapPureCDF ε ((k : ℝ) - 1 / 2) < tulapPureCDF ε ((k : ℝ) + 1 / 2) :=
          hunit k le_rfl (by linarith) le_rfl
        have hcast : ((k : ℝ) + 1 / 2) = (((k + 1 : ℤ) : ℝ) - 1 / 2) := by push_cast; ring
        have hcast2 : (((k + (d + 1 : ℕ) : ℤ) : ℝ) - 1 / 2) =
            ((((k + 1) + d : ℤ) : ℝ) - 1 / 2) := by push_cast; ring
        rw [hcast] at hstep1
        rw [hcast2]
        exact le_trans (le_of_lt hstep1) (ih (k + 1))
    have h2 : tulapPureCDF ε ((kx : ℝ) + 1 / 2) ≤ tulapPureCDF ε ((ky : ℝ) - 1 / 2) := by
      have hcast1 : ((kx : ℝ) + 1 / 2) = (((kx + 1 : ℤ) : ℝ) - 1 / 2) := by push_cast; ring
      rw [hcast1]
      have hd : ky = (kx + 1) + ((ky - (kx + 1)).toNat : ℤ) := by omega
      have := hstep (ky - (kx + 1)).toNat (kx + 1)
      rwa [← hd] at this
    have h3 : tulapPureCDF ε ((ky : ℝ) - 1 / 2) ≤ tulapPureCDF ε y := by
      rcases eq_or_lt_of_le hky1 with h | h
      · rw [h]
      · exact le_of_lt (hunit ky le_rfl h (le_of_lt hky2))
    linarith

lemma tulapPureCDF_continuous {ε : ℝ} : Continuous (tulapPureCDF ε) := by
  rw [continuous_iff_continuousAt]
  intro x
  set k : ℤ := ⌊x + 1 / 2⌋
  have hk1 : (k : ℝ) - 1 / 2 ≤ x := by linarith [Int.floor_le (x + 1 / 2)]
  have hk2 : x < (k : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
  have hpiece : ∀ m : ℤ,
      ContinuousOn (tulapPureCDF ε) (Set.Icc ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) := by
    intro m
    let g : ℝ → ℝ := fun y =>
      if m ≤ 0 then
        Real.exp (-ε) ^ (-m).toNat / (1 + Real.exp (-ε)) *
          (Real.exp (-ε) + (1 - Real.exp (-ε)) * (y - (m : ℝ) + 1 / 2))
      else
        1 - Real.exp (-ε) ^ m.toNat / (1 + Real.exp (-ε)) *
          (1 - (1 - Real.exp (-ε)) * (y - (m : ℝ) + 1 / 2))
    have hg : Continuous g := by
      unfold g
      split_ifs <;> fun_prop
    refine hg.continuousOn.congr fun y hy => ?_
    exact tulapPureCDF_on_Icc ε m hy.1 hy.2
  by_cases hx_eq : x = (k : ℝ) - 1 / 2
  · have hleft := hpiece (k - 1)
    have hright := hpiece k
    have hcast : (((k - 1 : ℤ) : ℝ) + 1 / 2) = (k : ℝ) - 1 / 2 := by push_cast; ring
    have hcast2 : (((k - 1 : ℤ) : ℝ) - 1 / 2) = (k : ℝ) - 3 / 2 := by push_cast; ring
    rw [hcast, hcast2] at hleft
    have hunion : Set.Icc ((k : ℝ) - 3 / 2) ((k : ℝ) + 1 / 2) =
        Set.Icc ((k : ℝ) - 3 / 2) ((k : ℝ) - 1 / 2) ∪
        Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) :=
      (Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    have hcont_on : ContinuousOn (tulapPureCDF ε) (Set.Icc ((k : ℝ) - 3 / 2) ((k : ℝ) + 1 / 2)) := by
      rw [hunion]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  · have hlt : (k : ℝ) - 1 / 2 < x := lt_of_le_of_ne hk1 (Ne.symm hx_eq)
    exact (hpiece k).continuousAt (Icc_mem_nhds hlt hk2)

lemma tulapPureCDF_neg_half_sub_nat (ε : ℝ) (m : ℕ) :
    tulapPureCDF ε (-(m : ℝ) - 1 / 2) = Real.exp (-ε) ^ (m + 1) / (1 + Real.exp (-ε)) := by
  have h := tulapPureCDF_neg_half_sub_int ε (-(m : ℤ))
  have hle : (-(m : ℤ)) ≤ 0 := by omega
  simp only [hle, ↓reduceIte, neg_neg, Int.toNat_natCast, Int.cast_neg, Int.cast_natCast] at h
  exact h

lemma tulapPureCDF_tendsto_bot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (tulapPureCDF ε) atBot (nhds 0) := by
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [Metric.tendsto_nhds]
  intro η hη
  have hpow : Tendsto (fun n : ℕ => Real.exp (-ε) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hb_pos) hb_lt1
  rcases Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hpow) η hη) with ⟨N, hN⟩
  refine Filter.eventually_atBot.mpr ⟨-((N : ℝ) + 1 / 2), fun x hx => ?_⟩
  have hle : tulapPureCDF ε x ≤ tulapPureCDF ε (-(N : ℝ) - 1 / 2) :=
    (tulapPureCDF_strictMono hε).monotone (by linarith)
  have hval := tulapPureCDF_neg_half_sub_nat ε N
  have hnn : 0 ≤ tulapPureCDF ε x := by
    set m : ℤ := ⌊x + 1 / 2⌋
    have hm1 : (m : ℝ) - 1 / 2 ≤ x := by linarith [Int.floor_le (x + 1 / 2)]
    have hm2 : x ≤ (m : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
    rw [tulapPureCDF_on_Icc ε m hm1 hm2]
    have hm_le : m ≤ 0 := Int.floor_nonpos (by linarith)
    simp only [hm_le, ↓reduceIte]
    have ht : 0 ≤ x - (m : ℝ) + 1 / 2 := by linarith
    have h1b : 0 < 1 + Real.exp (-ε) := by linarith
    have h1mb : 0 ≤ 1 - Real.exp (-ε) := by linarith
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hbound : Real.exp (-ε) ^ (N + 1) / (1 + Real.exp (-ε)) ≤ Real.exp (-ε) ^ N := by
    rw [pow_succ, div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (le_of_lt hb_pos) N]
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt hb_pos) N)] at hN'
  linarith

lemma tulapPureCDF_tendsto_top {ε : ℝ} (hε : 0 < ε) :
    Tendsto (tulapPureCDF ε) atTop (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - tulapPureCDF ε (-x)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub ((tulapPureCDF_tendsto_bot hε).comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at h1
  refine h1.congr fun x => ?_
  rw [tulapPureCDF_symm]; ring

lemma tulapPureCDF_mem_Ioo {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    tulapPureCDF ε x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsm := tulapPureCDF_strictMono hε
  constructor
  · by_contra hle
    have hle' : tulapPureCDF ε x ≤ 0 := le_of_not_gt hle
    have hlt : tulapPureCDF ε (x - 1) < tulapPureCDF ε x := hsm (by linarith)
    have hge : 0 ≤ tulapPureCDF ε (x - 1) := by
      have hmono := hsm.monotone
      exact le_of_tendsto (tulapPureCDF_tendsto_bot hε)
        (Filter.eventually_atBot.mpr ⟨x - 1, fun y hy => hmono hy⟩)
    linarith
  · by_contra hle
    have hle' : 1 ≤ tulapPureCDF ε x := le_of_not_gt hle
    have hlt : tulapPureCDF ε x < tulapPureCDF ε (x + 1) := hsm (by linarith)
    have hle1 : tulapPureCDF ε (x + 1) ≤ 1 := by
      have hmono := hsm.monotone
      exact ge_of_tendsto (tulapPureCDF_tendsto_top hε)
        (Filter.eventually_atTop.mpr ⟨x + 1, fun y hy => hmono hy⟩)
    linarith

lemma tulapPureCDF_neg_half (ε : ℝ) :
    tulapPureCDF ε (-(1 / 2 : ℝ)) = Real.exp (-ε) / (1 + Real.exp (-ε)) := by
  have h := tulapPureCDF_neg_half_sub_int ε 0
  simp only [Int.cast_zero, zero_sub, le_refl, ↓reduceIte, neg_zero, Int.toNat_zero, zero_add,
    pow_one] at h
  exact h

lemma tulapPureCDF_half (ε : ℝ) :
    tulapPureCDF ε (1 / 2 : ℝ) = 1 / (1 + Real.exp (-ε)) := by
  have h := tulapPureCDF_symm ε (1 / 2)
  rw [tulapPureCDF_neg_half] at h
  have h1b : 1 + Real.exp (-ε) ≠ 0 := by linarith [Real.exp_pos (-ε)]
  have : tulapPureCDF ε (1 / 2) = 1 - Real.exp (-ε) / (1 + Real.exp (-ε)) := by linarith
  rw [this]; field_simp; ring

lemma tulapPureCDF_neg_one (ε : ℝ) :
    tulapPureCDF ε (-1 : ℝ) = Real.exp (-ε) / 2 := by
  rw [tulapPureCDF_on_Icc ε (-1) (by norm_num) (by norm_num)]
  simp only [show (-1 : ℤ) ≤ 0 by omega, ↓reduceIte, neg_neg, Int.toNat_one, pow_one, Int.cast_neg,
    Int.cast_one]
  have h1b : 1 + Real.exp (-ε) ≠ 0 := by linarith [Real.exp_pos (-ε)]
  field_simp; ring

lemma tulapPureCDF_shift_le_half (ε : ℝ) {x : ℝ} (hx : x ≤ 1 / 2) :
    tulapPureCDF ε (x - 1) = Real.exp (-ε) * tulapPureCDF ε x := by
  set k : ℤ := ⌊x + 1 / 2⌋
  by_cases hxeq : x = 1 / 2
  · subst hxeq
    have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2) := by ring
    rw [hsub, tulapPureCDF_neg_half, tulapPureCDF_half]
    ring
  · have hxlt : x < 1 / 2 := lt_of_le_of_ne hx hxeq
    have hk_le : k ≤ 0 := by
      have : x + 1 / 2 < 1 := by linarith
      have : k < 1 := Int.floor_lt.mpr (by exact_mod_cast this)
      omega
    have hk1 : (k : ℝ) - 1 / 2 ≤ x := by linarith [Int.floor_le (x + 1 / 2)]
    have hk2 : x ≤ (k : ℝ) + 1 / 2 := by linarith [Int.lt_floor_add_one (x + 1 / 2)]
    have hm1 : ((k - 1 : ℤ) : ℝ) - 1 / 2 ≤ x - 1 := by push_cast; linarith
    have hm2 : x - 1 ≤ ((k - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; linarith
    rw [tulapPureCDF_on_Icc ε (k - 1) hm1 hm2, tulapPureCDF_on_Icc ε k hk1 hk2]
    have hkm : k - 1 ≤ 0 := by omega
    simp only [hkm, hk_le, ↓reduceIte]
    have hpow : (-(k - 1)).toNat = (-k).toNat + 1 := by omega
    have ht : x - 1 - ((k - 1 : ℤ) : ℝ) + 1 / 2 = x - (k : ℝ) + 1 / 2 := by push_cast; ring
    rw [hpow, pow_succ, ht]
    ring

lemma tulapPureCDF_shift_gt_half (ε : ℝ) {x : ℝ} (hx : 1 / 2 < x) :
    tulapPureCDF ε (x - 1) = 1 - Real.exp ε * (1 - tulapPureCDF ε x) := by
  have hy : 1 - x ≤ 1 / 2 := by linarith
  have h1 := tulapPureCDF_shift_le_half ε hy
  have hsub : (1 - x) - 1 = -x := by ring
  have hsub2 : 1 - x = -(x - 1) := by ring
  rw [hsub, hsub2, tulapPureCDF_symm, tulapPureCDF_symm] at h1
  have hmul : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  linear_combination Real.exp ε * h1 + (1 - tulapPureCDF ε (x - 1)) * hmul

/-- Exact CND functional equation for pure `ε`-DP `tulapPureCDF`. -/
theorem tulapPureCDF_cnd_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    tulapPureCDF ε (x - 1) = f_edp ε 0 (1 - tulapPureCDF ε x) := by
  have hfp : (1 - (0 : ℝ)) / (Real.exp ε + 1) = Real.exp (-ε) / (1 + Real.exp (-ε)) := by
    have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
    have h2 : 1 + Real.exp (-ε) ≠ 0 := by linarith [Real.exp_pos (-ε)]
    field_simp
    linear_combination -hmul
  by_cases hx : x ≤ 1 / 2
  · rw [tulapPureCDF_shift_le_half ε hx]
    have hFx : tulapPureCDF ε x ≤ tulapPureCDF ε (1 / 2) := (tulapPureCDF_strictMono hε).monotone hx
    rw [tulapPureCDF_half] at hFx
    have hge : (1 - (0 : ℝ)) / (Real.exp ε + 1) ≤ 1 - tulapPureCDF ε x := by
      rw [hfp]
      have h1b : 0 < 1 + Real.exp (-ε) := by linarith [Real.exp_pos (-ε)]
      have hsum : Real.exp (-ε) / (1 + Real.exp (-ε)) + 1 / (1 + Real.exp (-ε)) = 1 := by
        field_simp; ring
      linarith
    rw [f_edp_eq_of_ge_fixedPoint hε hge]
    have harg : 1 - (0 : ℝ) - (1 - tulapPureCDF ε x) = tulapPureCDF ε x := by ring
    rw [harg]
    exact (max_eq_right (mul_nonneg (le_of_lt (Real.exp_pos (-ε)))
      (le_of_lt (tulapPureCDF_mem_Ioo hε x).1))).symm
  · have hx' : 1 / 2 < x := lt_of_not_ge hx
    rw [tulapPureCDF_shift_gt_half ε hx']
    have hFx : tulapPureCDF ε (1 / 2) < tulapPureCDF ε x := tulapPureCDF_strictMono hε hx'
    rw [tulapPureCDF_half] at hFx
    have hle : 1 - tulapPureCDF ε x ≤ (1 - (0 : ℝ)) / (Real.exp ε + 1) := by
      rw [hfp]
      have h1b : 0 < 1 + Real.exp (-ε) := by linarith [Real.exp_pos (-ε)]
      have hsum : Real.exp (-ε) / (1 + Real.exp (-ε)) + 1 / (1 + Real.exp (-ε)) = 1 := by
        field_simp; ring
      linarith
    rw [f_edp_eq_of_le_fixedPoint hε zero_lt_one hle]
    ring

/-! ### Section 3: Density `tulapPurePDF` and Fundamental Theorem of Calculus -/

/-- Piecewise-constant probability density of continuous pure `ε`-DP Tulap. -/
noncomputable def tulapPurePDF (ε : ℝ) (x : ℝ) : ℝ :=
  (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ ⌊x + 1 / 2⌋.natAbs

lemma tulapPurePDF_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ tulapPurePDF ε x := by
  unfold tulapPurePDF
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m : 0 ≤ 1 - Real.exp (-ε) := by linarith
  have h1p : 0 < 1 + Real.exp (-ε) := by linarith
  positivity

lemma tulapPurePDF_measurable (ε : ℝ) : Measurable (tulapPurePDF ε) := by
  unfold tulapPurePDF
  refine measurable_const.mul ?_
  have hm : Measurable (fun x : ℝ => ⌊x + 1 / 2⌋) :=
    (Monotone.measurable Int.floor_mono).comp (measurable_id.add measurable_const)
  have hnat : Measurable (fun k : ℤ => Real.exp (-ε) ^ k.natAbs) :=
    measurable_of_countable _
  exact hnat.comp hm

lemma tulapPurePDF_eq_const_on_Ioo (ε : ℝ) (k : ℤ) {x : ℝ}
    (hx1 : (k : ℝ) - 1 / 2 < x) (hx2 : x < (k : ℝ) + 1 / 2) :
    tulapPurePDF ε x = (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ k.natAbs := by
  unfold tulapPurePDF
  have hfl : ⌊x + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]

lemma intervalIntegral_tulapPurePDF_unit {ε : ℝ} (k : ℤ) {a b : ℝ}
    (ha : (k : ℝ) - 1 / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ (k : ℝ) + 1 / 2) :
    ∫ t in a..b, tulapPurePDF ε t = tulapPureCDF ε b - tulapPureCDF ε a := by
  set c := (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ k.natAbs
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : Set.EqOn (tulapPurePDF ε) (fun _ => c) (Set.Ioo a b) := by
    intro t ht
    exact tulapPurePDF_eq_const_on_Ioo ε k (lt_of_le_of_lt ha ht.1) (lt_of_lt_of_le ht.2 hb)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]
  rw [tulapPureCDF_on_Icc ε k (le_trans ha hab) hb,
    tulapPureCDF_on_Icc ε k ha (le_trans hab hb)]
  split_ifs with hk
  · have hnat : (-k).toNat = k.natAbs := by omega
    rw [hnat]; dsimp only [c]; ring
  · have hnat : k.toNat = k.natAbs := by omega
    rw [hnat]; dsimp only [c]; ring

lemma intervalIntegrable_tulapPurePDF {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    IntervalIntegrable (tulapPurePDF ε) volume a b := by
  have hbound : ∀ x : ℝ, ‖tulapPurePDF ε x‖ ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) := by
    intro x
    rw [Real.norm_of_nonneg (tulapPurePDF_nonneg hε x)]
    unfold tulapPurePDF
    have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hb_le1 : Real.exp (-ε) ≤ 1 := le_of_lt (Real.exp_lt_one_iff.mpr (by linarith))
    have hpow : Real.exp (-ε) ^ ⌊x + 1 / 2⌋.natAbs ≤ 1 := pow_le_one₀ (le_of_lt hb_pos) hb_le1
    have hc : 0 ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) := by
      have : 0 < 1 + Real.exp (-ε) := by linarith
      have : 0 ≤ 1 - Real.exp (-ε) := by linarith
      positivity
    nlinarith
  exact IntervalIntegrable.mono_fun' (intervalIntegrable_const)
    (tulapPurePDF_measurable ε).aestronglyMeasurable
    (ae_of_all _ hbound)

lemma intervalIntegral_tulapPurePDF_of_le {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, tulapPurePDF ε t = tulapPureCDF ε b - tulapPureCDF ε a := by
  set ka : ℤ := ⌊a + 1 / 2⌋
  set kb : ℤ := ⌊b + 1 / 2⌋
  have hkle : ka ≤ kb := Int.floor_mono (by linarith)
  have haux : ∀ (d : ℕ) (a b : ℝ), a ≤ b → ⌊b + 1 / 2⌋ = ⌊a + 1 / 2⌋ + d →
      ∫ t in a..b, tulapPurePDF ε t = tulapPureCDF ε b - tulapPureCDF ε a := by
    intro d
    induction d with
    | zero =>
      intro a b hab hfl
      have h1 : (⌊a + 1 / 2⌋ : ℝ) - 1 / 2 ≤ a := by linarith [Int.floor_le (a + 1 / 2)]
      have hfl' : ⌊b + 1 / 2⌋ = ⌊a + 1 / 2⌋ := by omega
      have h2 : b ≤ (⌊a + 1 / 2⌋ : ℝ) + 1 / 2 := by
        have := Int.lt_floor_add_one (b + 1 / 2)
        rw [hfl'] at this
        linarith
      exact intervalIntegral_tulapPurePDF_unit ⌊a + 1 / 2⌋ h1 hab h2
    | succ d ih =>
      intro a b hab hfl
      let c : ℝ := (⌊a + 1 / 2⌋ : ℝ) + 1 / 2
      have hac : a ≤ c := by
        have := Int.lt_floor_add_one (a + 1 / 2)
        dsimp only [c]; linarith
      have hcb : c ≤ b := by
        have h1 : ((⌊a + 1 / 2⌋ + 1 : ℤ) : ℝ) ≤ (⌊b + 1 / 2⌋ : ℝ) := by
          exact_mod_cast (show ⌊a + 1 / 2⌋ + 1 ≤ ⌊b + 1 / 2⌋ by omega)
        have h2 : (⌊b + 1 / 2⌋ : ℝ) ≤ b + 1 / 2 := Int.floor_le (b + 1 / 2)
        dsimp only [c]; push_cast at h1; linarith
      have hfl_c : ⌊c + 1 / 2⌋ = ⌊a + 1 / 2⌋ + 1 := by
        have : c + 1 / 2 = ((⌊a + 1 / 2⌋ + 1 : ℤ) : ℝ) := by dsimp only [c]; push_cast; ring
        rw [this, Int.floor_intCast]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_tulapPurePDF hε a c) (intervalIntegrable_tulapPurePDF hε c b)]
      rw [intervalIntegral_tulapPurePDF_unit ⌊a + 1 / 2⌋
        (by linarith [Int.floor_le (a + 1 / 2)]) hac le_rfl]
      rw [ih c b hcb (by omega)]
      ring
  exact haux (kb - ka).toNat a b hab (by omega)

lemma tulapPurePDF_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (tulapPurePDF ε) volume := by
  refine MeasureTheory.integrable_of_intervalIntegral_norm_bounded (l := atTop)
    (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ)) (I := 1) ?_ ?_ ?_ ?_
  · intro n
    exact (intervalIntegrable_tulapPurePDF hε (-(n : ℝ)) (n : ℝ)).1
  · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  · exact tendsto_natCast_atTop_atTop
  · refine Filter.Eventually.of_forall fun n => ?_
    have hnn : ∀ x, ‖tulapPurePDF ε x‖ = tulapPurePDF ε x :=
      fun x => Real.norm_of_nonneg (tulapPurePDF_nonneg hε x)
    simp_rw [hnn]
    rw [intervalIntegral_tulapPurePDF_of_le hε (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    have h1 := (tulapPureCDF_mem_Ioo hε (n : ℝ)).2
    have h2 := (tulapPureCDF_mem_Ioo hε (-(n : ℝ))).1
    linarith

lemma integral_Iic_tulapPurePDF {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ t in Set.Iic x, tulapPurePDF ε t = tulapPureCDF ε x := by
  have ht1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic (l := atTop)
    (a := fun n : ℕ => -(n : ℝ)) x (tulapPurePDF_integrable hε).integrableOn
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have ht2 : Tendsto (fun n : ℕ => tulapPureCDF ε x - tulapPureCDF ε (-(n : ℝ))) atTop
      (nhds (tulapPureCDF ε x - 0)) :=
    tendsto_const_nhds.sub ((tulapPureCDF_tendsto_bot hε).comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [sub_zero] at ht2
  have hev : (fun n : ℕ => ∫ t in (-(n : ℝ))..x, tulapPurePDF ε t) =ᶠ[atTop]
      (fun n : ℕ => tulapPureCDF ε x - tulapPureCDF ε (-(n : ℝ))) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (-x)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hle : -(n : ℝ) ≤ x := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact intervalIntegral_tulapPurePDF_of_le hε hle
  exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)

lemma integral_tulapPurePDF_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ t, tulapPurePDF ε t = 1 := by
  have ht1 := MeasureTheory.intervalIntegral_tendsto_integral (l := atTop)
    (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ)) (tulapPurePDF_integrable hε)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ => tulapPureCDF ε (n : ℝ) - tulapPureCDF ε (-(n : ℝ))) atTop
      (nhds (1 - 0)) :=
    ((tulapPureCDF_tendsto_top hε).comp tendsto_natCast_atTop_atTop).sub
      ((tulapPureCDF_tendsto_bot hε).comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  rw [sub_zero] at ht2
  have heq : (fun n : ℕ => ∫ t in (-(n : ℝ))..(n : ℝ), tulapPurePDF ε t) =
      (fun n : ℕ => tulapPureCDF ε (n : ℝ) - tulapPureCDF ε (-(n : ℝ))) := by
    ext n
    exact intervalIntegral_tulapPurePDF_of_le hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-! ### Section 4: Truncated Tulap(`ε, δ`) CDF, Support Radius `R_tulap`, and `tulapCND` -/

/-- Truncation parameter `q = e^{-ε} δ / (1 - e^{-ε})`. -/
noncomputable def tulapQ (ε δ : ℝ) : ℝ :=
  Real.exp (-ε) * δ / (1 - Real.exp (-ε))

/-- Closed-form piecewise-linear CDF of `Tulap(ε, δ)` for all `ε > 0` and `δ ∈ [0, 1)`. -/
noncomputable def tulapCDF (ε δ : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ))

lemma tulapCDF_delta_zero {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    tulapCDF ε 0 x = tulapPureCDF ε x := by
  unfold tulapCDF tulapQ
  simp only [mul_zero, zero_div, add_zero, one_mul, sub_zero]
  have hmem := tulapPureCDF_mem_Ioo hε x
  rw [min_eq_right (le_of_lt hmem.2), max_eq_right (le_of_lt hmem.1)]

lemma tulapQ_nonneg {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) : 0 ≤ tulapQ ε δ := by
  unfold tulapQ
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-ε) := by linarith
  positivity

lemma tulapQ_pos {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) : 0 < tulapQ ε δ := by
  unfold tulapQ
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-ε) := by linarith
  positivity

lemma tulapCDF_continuous (ε δ : ℝ) : Continuous (tulapCDF ε δ) := by
  unfold tulapCDF
  exact continuous_const.max (continuous_const.min
    ((continuous_const.mul tulapPureCDF_continuous).sub continuous_const))

lemma tulapCDF_monotone {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) :
    Monotone (tulapCDF ε δ) := by
  intro x y hxy
  unfold tulapCDF
  have hq : 0 ≤ tulapQ ε δ := tulapQ_nonneg hε hδ0
  have h12 : 0 ≤ 1 + 2 * tulapQ ε δ := by linarith
  have hmono : tulapPureCDF ε x ≤ tulapPureCDF ε y := (tulapPureCDF_strictMono hε).monotone hxy
  apply max_le_max_left 0
  apply min_le_min_left 1
  nlinarith

lemma tulapCDF_mem_Icc (ε δ : ℝ) (x : ℝ) :
    tulapCDF ε δ x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tulapCDF
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma tulapCDF_symm (ε δ : ℝ) (x : ℝ) :
    tulapCDF ε δ (-x) = 1 - tulapCDF ε δ x := by
  unfold tulapCDF
  rw [tulapPureCDF_symm]
  set u := (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ
  have heq : (1 + 2 * tulapQ ε δ) * (1 - tulapPureCDF ε x) - tulapQ ε δ = 1 - u := by
    dsimp only [u]; ring
  rw [heq]
  rcases le_total u 0 with hu0 | hu0
  · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 1 - u), max_eq_right zero_le_one,
      min_eq_right (by linarith : u ≤ 1), max_eq_left hu0]; ring
  · rcases le_total u 1 with hu1 | hu1
    · rw [min_eq_right (by linarith : 1 - u ≤ 1), max_eq_right (by linarith : 0 ≤ 1 - u),
        min_eq_right hu1, max_eq_right hu0]
    · rw [min_eq_right (by linarith : 1 - u ≤ 1), max_eq_left (by linarith : 1 - u ≤ 0),
        min_eq_left hu1, max_eq_right zero_le_one]; ring

/-- Existence of the unique support half-width `R_tulap ε δ > 1/2` for `δ ∈ (0, 1)`. -/
lemma exists_R_tulap {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ R : ℝ, 1 / 2 < R ∧
      tulapPureCDF ε (-R) = tulapQ ε δ / (1 + 2 * tulapQ ε δ) := by
  set q := tulapQ ε δ
  have hq_pos : 0 < q := tulapQ_pos hε hδ0
  set p := q / (1 + 2 * q)
  have hp_pos : 0 < p := by positivity
  have hp_lt_half : p < tulapPureCDF ε (-(1 / 2 : ℝ)) := by
    rw [tulapPureCDF_neg_half]
    dsimp only [p, q]
    unfold tulapQ
    have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1mb : 0 < 1 - Real.exp (-ε) := by linarith
    have h1pb : 0 < 1 + Real.exp (-ε) := by linarith
    have hden : 0 < 1 + 2 * (Real.exp (-ε) * δ / (1 - Real.exp (-ε))) := by positivity
    rw [div_lt_div_iff₀ hden h1pb]
    rw [← sub_pos]
    have hid : Real.exp (-ε) * (1 + 2 * (Real.exp (-ε) * δ / (1 - Real.exp (-ε)))) -
        Real.exp (-ε) * δ / (1 - Real.exp (-ε)) * (1 + Real.exp (-ε)) =
        Real.exp (-ε) * (1 - δ) := by
      field_simp; ring
    rw [hid]
    exact mul_pos hb_pos (by linarith)
  have ha : ∃ a : ℝ, a < -(1 / 2) ∧ tulapPureCDF ε a < p := by
    rcases Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp (tulapPureCDF_tendsto_bot hε)) p hp_pos)
      with ⟨M, hM⟩
    refine ⟨min M (-1), by linarith [min_le_right M (-1)], ?_⟩
    have hd := hM (min M (-1)) (min_le_left M (-1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt (tulapPureCDF_mem_Ioo hε _).1)] at hd
    exact hd
  rcases ha with ⟨a, ha_lt, ha_val⟩
  have hivt := intermediate_value_Icc (le_of_lt ha_lt) tulapPureCDF_continuous.continuousOn
    ⟨le_of_lt ha_val, le_of_lt hp_lt_half⟩
  rcases hivt with ⟨r, hr_mem, hr_eq⟩
  have hr_lt : r < -(1 / 2) := by
    by_contra hge
    have hreq : r = -(1 / 2) := le_antisymm hr_mem.2 (le_of_not_gt hge)
    rw [hreq] at hr_eq
    linarith
  exact ⟨-r, by linarith, by simpa using hr_eq⟩

/-- Exact support half-width `R_tulap ε δ` of `Tulap(ε, δ)` for `ε > 0`, `δ ∈ (0, 1)`. -/
noncomputable def R_tulap (ε δ : ℝ) : ℝ :=
  if h : 0 < ε ∧ 0 < δ ∧ δ < 1 then
    Classical.choose (exists_R_tulap h.1 h.2.1 h.2.2)
  else
    1

lemma R_tulap_gt_half {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 / 2 < R_tulap ε δ := by
  have h : 0 < ε ∧ 0 < δ ∧ δ < 1 := ⟨hε, hδ0, hδ1⟩
  simp only [R_tulap, h]
  exact (Classical.choose_spec (exists_R_tulap hε hδ0 hδ1)).1

lemma R_tulap_pos {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < R_tulap ε δ := by
  linarith [R_tulap_gt_half hε hδ0 hδ1]

lemma tulapPureCDF_neg_R_tulap {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tulapPureCDF ε (-R_tulap ε δ) = tulapQ ε δ / (1 + 2 * tulapQ ε δ) := by
  have h : 0 < ε ∧ 0 < δ ∧ δ < 1 := ⟨hε, hδ0, hδ1⟩
  simp only [R_tulap, h]
  exact (Classical.choose_spec (exists_R_tulap hε hδ0 hδ1)).2

lemma tulapPureCDF_R_tulap {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tulapPureCDF ε (R_tulap ε δ) = (1 + tulapQ ε δ) / (1 + 2 * tulapQ ε δ) := by
  have h1 := tulapPureCDF_symm ε (R_tulap ε δ)
  rw [tulapPureCDF_neg_R_tulap hε hδ0 hδ1] at h1
  have hden : 1 + 2 * tulapQ ε δ ≠ 0 := by linarith [tulapQ_pos hε hδ0]
  have h2 : tulapPureCDF ε (R_tulap ε δ) = 1 - tulapQ ε δ / (1 + 2 * tulapQ ε δ) := by linarith
  rw [h2, eq_div_iff hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]
  ring

/-- Exact characterization: `R_tulap ε δ = 1 ↔ δ = 1 / 2`. -/
theorem R_tulap_eq_one_iff {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    R_tulap ε δ = 1 ↔ δ = 1 / 2 := by
  have hsm := tulapPureCDF_strictMono hε
  have hiff : R_tulap ε δ = 1 ↔ tulapPureCDF ε (-R_tulap ε δ) = tulapPureCDF ε (-1) := by
    constructor
    · intro h; rw [h]
    · intro h; have := hsm.injective h; linarith
  rw [hiff, tulapPureCDF_neg_R_tulap hε hδ0 hδ1, tulapPureCDF_neg_one]
  unfold tulapQ
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mb : 1 - Real.exp (-ε) ≠ 0 := by linarith
  have hden : 1 + 2 * (Real.exp (-ε) * δ / (1 - Real.exp (-ε))) ≠ 0 := by
    have : 0 < 1 - Real.exp (-ε) := by linarith
    have : 0 < Real.exp (-ε) * δ / (1 - Real.exp (-ε)) := by positivity
    linarith
  constructor
  · intro h
    have hmul : 2 * (Real.exp (-ε) * δ / (1 - Real.exp (-ε))) =
        Real.exp (-ε) * (1 + 2 * (Real.exp (-ε) * δ / (1 - Real.exp (-ε)))) := by
      have := (div_eq_div_iff hden two_ne_zero).mp h
      linarith
    have hmul2 : 2 * δ = 1 - Real.exp (-ε) + 2 * Real.exp (-ε) * δ := by
      have h' := congrArg (· * (1 - Real.exp (-ε))) hmul
      field_simp at h'
      linarith
    have hfac : (1 - Real.exp (-ε)) * (2 * δ - 1) = 0 := by linarith
    have := (mul_eq_zero.mp hfac).resolve_left h1mb
    linarith
  · intro hδ
    rw [hδ]
    field_simp
    ring

lemma tulapCDF_eq_linear_on_support {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x : ℝ} (hx1 : -R_tulap ε δ ≤ x) (hx2 : x ≤ R_tulap ε δ) :
    tulapCDF ε δ x = (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ := by
  unfold tulapCDF
  have hq : 0 < tulapQ ε δ := tulapQ_pos hε hδ0
  have h12 : 0 < 1 + 2 * tulapQ ε δ := by linarith
  have hlo : tulapPureCDF ε (-R_tulap ε δ) ≤ tulapPureCDF ε x :=
    (tulapPureCDF_strictMono hε).monotone hx1
  have hhi : tulapPureCDF ε x ≤ tulapPureCDF ε (R_tulap ε δ) :=
    (tulapPureCDF_strictMono hε).monotone hx2
  rw [tulapPureCDF_neg_R_tulap hε hδ0 hδ1] at hlo
  rw [tulapPureCDF_R_tulap hε hδ0 hδ1] at hhi
  have hge0 : 0 ≤ (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ := by
    have := (div_le_iff₀ h12).mp hlo
    linarith
  have hle1 : (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ ≤ 1 := by
    have := (le_div_iff₀ h12).mp hhi
    linarith
  rw [min_eq_right hle1, max_eq_right hge0]

lemma tulapCDF_eq_zero_iff {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : ℝ) :
    tulapCDF ε δ x = 0 ↔ x ≤ -R_tulap ε δ := by
  have hq : 0 < tulapQ ε δ := tulapQ_pos hε hδ0
  have h12 : 0 < 1 + 2 * tulapQ ε δ := by linarith
  have hsm := tulapPureCDF_strictMono hε
  constructor
  · intro h0
    by_contra hgt
    have hlt : -R_tulap ε δ < x := lt_of_not_ge hgt
    have hstrict : tulapPureCDF ε (-R_tulap ε δ) < tulapPureCDF ε x := hsm hlt
    rw [tulapPureCDF_neg_R_tulap hε hδ0 hδ1] at hstrict
    have hpos : 0 < (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ := by
      have := (div_lt_iff₀ h12).mp hstrict
      linarith
    have hpos2 : 0 < tulapCDF ε δ x := by
      unfold tulapCDF
      exact lt_of_lt_of_le (lt_min zero_lt_one hpos) (le_max_right _ _)
    linarith
  · intro hle
    have hF : tulapPureCDF ε x ≤ tulapPureCDF ε (-R_tulap ε δ) := hsm.monotone hle
    rw [tulapPureCDF_neg_R_tulap hε hδ0 hδ1] at hF
    have hle0 : (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ ≤ 0 := by
      have := (le_div_iff₀ h12).mp hF
      linarith
    unfold tulapCDF
    exact max_eq_left (le_trans (min_le_right _ _) hle0)

lemma tulapCDF_eq_one_iff {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : ℝ) :
    tulapCDF ε δ x = 1 ↔ R_tulap ε δ ≤ x := by
  have hsym := tulapCDF_symm ε δ (-x)
  rw [neg_neg] at hsym
  have h1 : tulapCDF ε δ x = 1 ↔ tulapCDF ε δ (-x) = 0 := by
    constructor <;> intro h <;> linarith
  rw [h1, tulapCDF_eq_zero_iff hε hδ0 hδ1 (-x)]
  constructor <;> intro h <;> linarith

lemma tulapCDF_strictMono_support {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ x y : ℝ, -R_tulap ε δ ≤ x → y ≤ R_tulap ε δ → x < y →
      tulapCDF ε δ x < tulapCDF ε δ y := by
  intro x y hx hy hxy
  rw [tulapCDF_eq_linear_on_support hε hδ0 hδ1 hx (le_trans (le_of_lt hxy) hy),
    tulapCDF_eq_linear_on_support hε hδ0 hδ1 (le_trans hx (le_of_lt hxy)) hy]
  have h12 : 0 < 1 + 2 * tulapQ ε δ := by linarith [tulapQ_pos hε hδ0]
  have hstrict := tulapPureCDF_strictMono hε hxy
  nlinarith

lemma tulapCDF_half {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    tulapCDF ε δ (1 / 2 : ℝ) = 1 - (1 - δ) / (Real.exp ε + 1) := by
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have hval : (1 + 2 * tulapQ ε δ) * tulapPureCDF ε (1 / 2) - tulapQ ε δ =
      1 - (1 - δ) / (Real.exp ε + 1) := by
    rw [tulapPureCDF_half]
    unfold tulapQ
    have h1mb : 1 - Real.exp (-ε) ≠ 0 := by linarith
    have h1pb : 1 + Real.exp (-ε) ≠ 0 := by linarith
    have hep1 : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
    field_simp
    linear_combination -((1 - Real.exp (-ε)) * (1 - δ)) * hmul
  unfold tulapCDF
  rw [hval]
  have h0 : 0 ≤ (1 - δ) / (Real.exp ε + 1) := by
    have : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
    positivity
  have h1 : (1 - δ) / (Real.exp ε + 1) ≤ 1 := by
    rw [div_le_one (by linarith [Real.exp_pos ε])]
    have : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    linarith
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma tulapCDF_neg_half {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    tulapCDF ε δ (-(1 / 2 : ℝ)) = (1 - δ) / (Real.exp ε + 1) := by
  have := tulapCDF_symm ε δ (1 / 2)
  rw [tulapCDF_half hε hδ0 hδ1] at this
  linarith

/-- Linear relation `L(b y) = b (L(y) - δ)` for the affine map `L(y) = (1 + 2q) y - q`. -/
lemma tulap_linear_rel1 {ε δ : ℝ} (hε : 0 < ε) (y : ℝ) :
    (1 + 2 * tulapQ ε δ) * (Real.exp (-ε) * y) - tulapQ ε δ =
      Real.exp (-ε) * (((1 + 2 * tulapQ ε δ) * y - tulapQ ε δ) - δ) := by
  unfold tulapQ
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mb : 1 - Real.exp (-ε) ≠ 0 := by linarith
  field_simp
  ring

/-- Linear relation `L(1 - e^ε (1 - y)) = 1 - δ - e^ε (1 - L(y))`. -/
lemma tulap_linear_rel2 {ε δ : ℝ} (hε : 0 < ε) (y : ℝ) :
    (1 + 2 * tulapQ ε δ) * (1 - Real.exp ε * (1 - y)) - tulapQ ε δ =
      1 - δ - Real.exp ε * (1 - ((1 + 2 * tulapQ ε δ) * y - tulapQ ε δ)) := by
  unfold tulapQ
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mb : 1 - Real.exp (-ε) ≠ 0 := by linarith
  have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination -δ * hmul

/-- Exact CND functional equation for `tulapCDF ε δ` for ALL `x ≤ R_tulap ε δ`. -/
theorem tulapCDF_cnd_eq {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x : ℝ} (hx : x ≤ R_tulap ε δ) :
    tulapCDF ε δ (x - 1) = f_edp ε δ (1 - tulapCDF ε δ x) := by
  by_cases hxhalf : x ≤ 1 / 2
  · have hFx_le : tulapCDF ε δ x ≤ 1 - (1 - δ) / (Real.exp ε + 1) := by
      rw [← tulapCDF_half hε (le_of_lt hδ0) hδ1]
      exact tulapCDF_monotone hε (le_of_lt hδ0) hxhalf
    have hge_fp : (1 - δ) / (Real.exp ε + 1) ≤ 1 - tulapCDF ε δ x := by linarith
    rw [f_edp_eq_of_ge_fixedPoint hε hge_fp]
    have harg : 1 - δ - (1 - tulapCDF ε δ x) = tulapCDF ε δ x - δ := by ring
    rw [harg]
    by_cases hxR : x ≤ -R_tulap ε δ
    · have h0 : tulapCDF ε δ x = 0 := (tulapCDF_eq_zero_iff hε hδ0 hδ1 x).mpr hxR
      have h0' : tulapCDF ε δ (x - 1) = 0 :=
        (tulapCDF_eq_zero_iff hε hδ0 hδ1 (x - 1)).mpr (by linarith)
      rw [h0, h0']
      have hneg : Real.exp (-ε) * (0 - δ) ≤ 0 := by
        have := Real.exp_pos (-ε); nlinarith
      exact (max_eq_left hneg).symm
    · have hxgt : -R_tulap ε δ < x := lt_of_not_ge hxR
      have hFx_lin : tulapCDF ε δ x =
          (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ :=
        tulapCDF_eq_linear_on_support hε hδ0 hδ1 (le_of_lt hxgt) hx
      have hshift := tulapPureCDF_shift_le_half ε hxhalf
      have hL : (1 + 2 * tulapQ ε δ) * tulapPureCDF ε (x - 1) - tulapQ ε δ =
          Real.exp (-ε) * (tulapCDF ε δ x - δ) := by
        rw [hshift, hFx_lin, tulap_linear_rel1 hε]
      have hle1 : Real.exp (-ε) * (tulapCDF ε δ x - δ) ≤ 1 := by
        have hF1 : tulapCDF ε δ x ≤ 1 := (tulapCDF_mem_Icc ε δ x).2
        have hlt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hpos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
        nlinarith
      change max 0 (min 1 ((1 + 2 * tulapQ ε δ) * tulapPureCDF ε (x - 1) - tulapQ ε δ)) = _
      rw [hL, min_eq_right hle1]
  · have hxgt : 1 / 2 < x := lt_of_not_ge hxhalf
    have hx_ge_negR : -R_tulap ε δ ≤ x := by linarith [R_tulap_pos hε hδ0 hδ1]
    have hFx_lin : tulapCDF ε δ x =
        (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ :=
      tulapCDF_eq_linear_on_support hε hδ0 hδ1 hx_ge_negR hx
    have hFx_ge : 1 - (1 - δ) / (Real.exp ε + 1) ≤ tulapCDF ε δ x := by
      rw [← tulapCDF_half hε (le_of_lt hδ0) hδ1]
      exact tulapCDF_monotone hε (le_of_lt hδ0) (le_of_lt hxgt)
    have hle_fp : 1 - tulapCDF ε δ x ≤ (1 - δ) / (Real.exp ε + 1) := by linarith
    rw [f_edp_eq_of_le_fixedPoint hε hδ1 hle_fp]
    have hshift := tulapPureCDF_shift_gt_half ε hxgt
    have hL : (1 + 2 * tulapQ ε δ) * tulapPureCDF ε (x - 1) - tulapQ ε δ =
        1 - δ - Real.exp ε * (1 - tulapCDF ε δ x) := by
      rw [hshift, hFx_lin, tulap_linear_rel2 hε]
    have hge0 : 0 ≤ 1 - δ - Real.exp ε * (1 - tulapCDF ε δ x) := by
      have he_pos : 0 < Real.exp ε := Real.exp_pos ε
      have hden : 0 < Real.exp ε + 1 := by linarith
      have h1 : (1 - tulapCDF ε δ x) * (Real.exp ε + 1) ≤ 1 - δ := (le_div_iff₀ hden).mp hle_fp
      have hF1 : tulapCDF ε δ x ≤ 1 := (tulapCDF_mem_Icc ε δ x).2
      nlinarith
    have hle1 : 1 - δ - Real.exp ε * (1 - tulapCDF ε δ x) ≤ 1 := by
      have hF1 : tulapCDF ε δ x ≤ 1 := (tulapCDF_mem_Icc ε δ x).2
      have he_pos : 0 < Real.exp ε := Real.exp_pos ε
      nlinarith
    change max 0 (min 1 ((1 + 2 * tulapQ ε δ) * tulapPureCDF ε (x - 1) - tulapQ ε δ)) = _
    rw [hL, min_eq_right hle1, max_eq_right hge0]

lemma tulapCDF_neg_R_add_one {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    tulapCDF ε δ (-R_tulap ε δ + 1) = δ := by
  have h1 : tulapCDF ε δ (R_tulap ε δ - 1) = 1 - δ := by
    rw [tulapCDF_cnd_eq hε hδ0 hδ1 le_rfl]
    have hR : tulapCDF ε δ (R_tulap ε δ) = 1 :=
      (tulapCDF_eq_one_iff hε hδ0 hδ1 (R_tulap ε δ)).mpr le_rfl
    rw [hR, sub_self, f_edp_zero hε hδ1]
  have hsym := tulapCDF_symm ε δ (R_tulap ε δ - 1)
  have hneg : -(R_tulap ε δ - 1) = -R_tulap ε δ + 1 := by ring
  rw [hneg, h1] at hsym
  linarith

/-- **Theorem B(3) Core**: Closed-form `CanonicalNoiseCDF` for approximate `(ε, δ)`-DP
with bounded support `R_ext = (R_tulap ε δ : EReal)` for ALL `ε > 0`, `δ ∈ (0, 1)`. -/
noncomputable def tulapCND {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    CanonicalNoiseCDF (f_edp_tradeOff hε (le_of_lt hδ0) hδ1) where
  F := tulapCDF ε δ
  R_ext := (R_tulap ε δ : EReal)
  R_ext_pos := EReal.coe_lt_coe_iff.mpr (R_tulap_pos hε hδ0 hδ1)
  continuous_F := tulapCDF_continuous ε δ
  monotone_F := tulapCDF_monotone hε (le_of_lt hδ0)
  mem_Icc_F := tulapCDF_mem_Icc ε δ
  symm_F := tulapCDF_symm ε δ
  tendsto_bot := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atBot.mpr ⟨-R_tulap ε δ, fun x hx => ?_⟩
    exact ((tulapCDF_eq_zero_iff hε hδ0 hδ1 x).mpr hx).symm
  tendsto_top := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨R_tulap ε δ, fun x hx => ?_⟩
    exact ((tulapCDF_eq_one_iff hε hδ0 hδ1 x).mpr hx).symm
  eq_zero_iff := fun x => by
    rw [tulapCDF_eq_zero_iff hε hδ0 hδ1 x, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  strictMono_support := fun x y hx hy hxy => by
    have hx' : -R_tulap ε δ ≤ x := by
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff] at hx; exact hx
    have hy' : y ≤ R_tulap ε δ := EReal.coe_le_coe_iff.mp hy
    exact tulapCDF_strictMono_support hε hδ0 hδ1 x y hx' hy' hxy
  cnd_eq := fun x hx => tulapCDF_cnd_eq hε hδ0 hδ1 (EReal.coe_le_coe_iff.mp hx)

/-! ### Section 5: Full `(ε, δ)`-DP of `Tulap(ε, δ)` (Hostile-Referee Fix #2) -/

/-- Probability density of `Tulap(ε, δ)` for ALL `ε > 0` and ALL `δ ∈ [0, 1)`. -/
noncomputable def tulapPDF (ε δ : ℝ) (x : ℝ) : ℝ :=
  if δ = 0 then
    tulapPurePDF ε x
  else if |x| ≤ R_tulap ε δ then
    (1 + 2 * tulapQ ε δ) * tulapPurePDF ε x
  else
    0

lemma tulapPDF_nonneg {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (x : ℝ) :
    0 ≤ tulapPDF ε δ x := by
  unfold tulapPDF
  split_ifs
  · exact tulapPurePDF_nonneg hε x
  · have hq : 0 ≤ tulapQ ε δ := tulapQ_nonneg hε hδ0
    exact mul_nonneg (by linarith) (tulapPurePDF_nonneg hε x)
  · exact le_rfl

lemma tulapPDF_measurable (ε δ : ℝ) : Measurable (tulapPDF ε δ) := by
  unfold tulapPDF
  by_cases hδ : δ = 0
  · simp only [hδ, ↓reduceIte]
    exact tulapPurePDF_measurable ε
  · simp only [hδ, ↓reduceIte]
    have hset : MeasurableSet {x : ℝ | |x| ≤ R_tulap ε δ} :=
      isClosed_le continuous_abs continuous_const |>.measurableSet
    exact Measurable.ite hset (measurable_const.mul (tulapPurePDF_measurable ε)) measurable_const

lemma tulapPDF_integrable {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) :
    Integrable (tulapPDF ε δ) volume := by
  have hbound : ∀ x, ‖tulapPDF ε δ x‖ ≤ (1 + 2 * tulapQ ε δ) * tulapPurePDF ε x := by
    intro x
    rw [Real.norm_of_nonneg (tulapPDF_nonneg hε hδ0 x)]
    have hq : 0 ≤ tulapQ ε δ := tulapQ_nonneg hε hδ0
    have hp : 0 ≤ tulapPurePDF ε x := tulapPurePDF_nonneg hε x
    unfold tulapPDF
    split_ifs <;> nlinarith
  exact ((tulapPurePDF_integrable hε).const_mul (1 + 2 * tulapQ ε δ)).mono'
    (tulapPDF_measurable ε δ).aestronglyMeasurable (ae_of_all _ hbound)

lemma integral_Iic_tulapPDF {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : ℝ) :
    ∫ t in Set.Iic x, tulapPDF ε δ t = tulapCDF ε δ x := by
  by_cases hδ : δ = 0
  · subst hδ
    have hfun : tulapPDF ε 0 = tulapPurePDF ε := by ext t; simp [tulapPDF]
    rw [hfun, integral_Iic_tulapPurePDF hε x, tulapCDF_delta_zero hε x]
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
    set R := R_tulap ε δ with hR_def
    have hRpos : 0 < R := R_tulap_pos hε hδpos hδ1
    have hind : tulapPDF ε δ = Set.indicator (Set.Icc (-R) R)
        (fun t => (1 + 2 * tulapQ ε δ) * tulapPurePDF ε t) := by
      ext t
      unfold tulapPDF
      simp only [hδ, ↓reduceIte, Set.indicator, Set.mem_Icc, abs_le, hR_def]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Icc]
    have hmul_int : ∀ s : Set ℝ,
        ∫ t in s, (1 + 2 * tulapQ ε δ) * tulapPurePDF ε t =
          (1 + 2 * tulapQ ε δ) * ∫ t in s, tulapPurePDF ε t :=
      fun s => MeasureTheory.integral_const_mul _ _
    rw [hmul_int]
    by_cases hx1 : x ≤ -R
    · have hinter : Set.Iic x ∩ Set.Icc (-R) R ⊆ {-R} := by
        intro t ht; exact Set.mem_singleton_iff.mpr (le_antisymm (le_trans ht.1 hx1) ht.2.1)
      have hvol : volume (Set.Iic x ∩ Set.Icc (-R) R) = 0 :=
        measure_mono_null hinter (by simp)
      rw [MeasureTheory.setIntegral_measure_zero _ hvol, mul_zero]
      exact ((tulapCDF_eq_zero_iff hε hδpos hδ1 x).mpr hx1).symm
    · have hx1' : -R < x := lt_of_not_ge hx1
      by_cases hx2 : x ≤ R
      · have hinter : Set.Iic x ∩ Set.Icc (-R) R = Set.Icc (-R) x := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor
          · intro h; exact ⟨h.2.1, h.1⟩
          · intro h; exact ⟨h.2, ⟨h.1, le_trans h.2 hx2⟩⟩
        rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (le_of_lt hx1'),
          intervalIntegral_tulapPurePDF_of_le hε (le_of_lt hx1'),
          tulapPureCDF_neg_R_tulap hε hδpos hδ1,
          tulapCDF_eq_linear_on_support hε hδpos hδ1 (le_of_lt hx1') hx2]
        have h12 : 1 + 2 * tulapQ ε δ ≠ 0 := by linarith [tulapQ_pos hε hδpos]
        field_simp
      · have hx2' : R < x := lt_of_not_ge hx2
        have hinter : Set.Iic x ∩ Set.Icc (-R) R = Set.Icc (-R) R := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor
          · intro h; exact h.2
          · intro h; exact ⟨le_trans h.2 (le_of_lt hx2'), h⟩
        rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
          intervalIntegral_tulapPurePDF_of_le hε (by linarith : -R ≤ R),
          tulapPureCDF_R_tulap hε hδpos hδ1,
          tulapPureCDF_neg_R_tulap hε hδpos hδ1,
          (tulapCDF_eq_one_iff hε hδpos hδ1 x).mpr (le_of_lt hx2')]
        have h12 : 1 + 2 * tulapQ ε δ ≠ 0 := by linarith [tulapQ_pos hε hδpos]
        field_simp; ring

lemma integral_tulapPDF_eq_one {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∫ t, tulapPDF ε δ t = 1 := by
  by_cases hδ : δ = 0
  · subst hδ
    have hfun : tulapPDF ε 0 = tulapPurePDF ε := by ext t; simp [tulapPDF]
    rw [hfun, integral_tulapPurePDF_eq_one hε]
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
    set R := R_tulap ε δ with hR_def
    have hsupp : ∀ t, t ∉ Set.Iic R → tulapPDF ε δ t = 0 := by
      intro t ht
      have hgt : R < t := lt_of_not_ge (Set.mem_Iic.not.mp ht)
      have hnot : ¬(|t| ≤ R) := by
        rw [abs_of_pos (lt_trans (R_tulap_pos hε hδpos hδ1) hgt)]; linarith
      unfold tulapPDF
      simp only [hδ, ← hR_def, hnot, ↓reduceIte]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
      integral_Iic_tulapPDF hε hδ0 hδ1 R,
      (tulapCDF_eq_one_iff hε hδpos hδ1 R).mpr le_rfl]

/-- Pointwise density ratio bound for pure Tulap: `p_b(x) ≤ e^ε p_b(x - 1)` and
`p_b(x - 1) ≤ e^ε p_b(x)` for ALL `x : ℝ`. -/
lemma tulapPurePDF_ratio_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    tulapPurePDF ε x ≤ Real.exp ε * tulapPurePDF ε (x - 1) ∧
    tulapPurePDF ε (x - 1) ≤ Real.exp ε * tulapPurePDF ε x := by
  unfold tulapPurePDF
  have hfl : ⌊(x - 1) + 1 / 2⌋ = ⌊x + 1 / 2⌋ - 1 := by
    have : (x - 1) + 1 / 2 = (x + 1 / 2) - 1 := by ring
    rw [this, Int.floor_sub_one]
  rw [hfl]
  set k := ⌊x + 1 / 2⌋
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmul : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
  have hc_nn : 0 ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) := by
    have : 0 < 1 + Real.exp (-ε) := by linarith
    have : 0 ≤ 1 - Real.exp (-ε) := by linarith
    positivity
  have hdiff1 : (k - 1).natAbs ≤ k.natAbs + 1 := by omega
  have hdiff2 : k.natAbs ≤ (k - 1).natAbs + 1 := by omega
  have hpow1 : Real.exp (-ε) ^ k.natAbs ≤ Real.exp ε * Real.exp (-ε) ^ (k - 1).natAbs := by
    have h1 : Real.exp (-ε) ^ (k.natAbs + 1) ≤ Real.exp (-ε) ^ (k - 1).natAbs :=
      pow_le_pow_of_le_one (le_of_lt hb_pos) (le_of_lt hb_lt1) hdiff1
    have h2 : Real.exp ε * Real.exp (-ε) ^ (k.natAbs + 1) = Real.exp (-ε) ^ k.natAbs := by
      rw [pow_succ]; linear_combination Real.exp (-ε) ^ k.natAbs * hmul
    nlinarith [Real.exp_pos ε]
  have hpow2 : Real.exp (-ε) ^ (k - 1).natAbs ≤ Real.exp ε * Real.exp (-ε) ^ k.natAbs := by
    have h1 : Real.exp (-ε) ^ ((k - 1).natAbs + 1) ≤ Real.exp (-ε) ^ k.natAbs :=
      pow_le_pow_of_le_one (le_of_lt hb_pos) (le_of_lt hb_lt1) hdiff2
    have h2 : Real.exp ε * Real.exp (-ε) ^ ((k - 1).natAbs + 1) =
        Real.exp (-ε) ^ (k - 1).natAbs := by
      rw [pow_succ]; linear_combination Real.exp (-ε) ^ (k - 1).natAbs * hmul
    nlinarith [Real.exp_pos ε]
  constructor
  · calc (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ k.natAbs
        ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * (Real.exp ε * Real.exp (-ε) ^ (k - 1).natAbs) :=
          mul_le_mul_of_nonneg_left hpow1 hc_nn
      _ = Real.exp ε * ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ (k - 1).natAbs) := by
          ring
  · calc (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ (k - 1).natAbs
        ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * (Real.exp ε * Real.exp (-ε) ^ k.natAbs) :=
          mul_le_mul_of_nonneg_left hpow2 hc_nn
      _ = Real.exp ε * ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ k.natAbs) := by
          ring

/-- **Hostile-Referee Fix #2 (Full `(ε, δ)`-DP of `Tulap(ε, δ)` for ALL measurable tests `φ : ℝ → [0, 1]`)**:
For EVERY `ε > 0`, `δ ∈ [0, 1)`, and EVERY measurable test `φ : ℝ → ℝ` with `0 ≤ φ x ≤ 1`,
both adjacent shifts satisfy full `(ε, δ)`-DP. -/
theorem tulap_full_edp_test {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bounds : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    (∫ x, φ x * tulapPDF ε δ x ≤ Real.exp ε * (∫ x, φ x * tulapPDF ε δ (x - 1)) + δ) ∧
    (∫ x, φ x * tulapPDF ε δ (x - 1) ≤ Real.exp ε * (∫ x, φ x * tulapPDF ε δ x) + δ) := by
  have hint0 : Integrable (fun x => φ x * tulapPDF ε δ x) volume := by
    refine (tulapPDF_integrable hε hδ0).mono'
      (hφ_meas.mul (tulapPDF_measurable ε δ)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bounds x).1 (tulapPDF_nonneg hε hδ0 x))]
    nlinarith [(hφ_bounds x).2, tulapPDF_nonneg hε hδ0 x]
  have hint1_raw : Integrable (fun x => tulapPDF ε δ (x - 1)) volume :=
    (tulapPDF_integrable hε hδ0).comp_sub_right 1
  have hint1 : Integrable (fun x => φ x * tulapPDF ε δ (x - 1)) volume := by
    refine hint1_raw.mono'
      (hφ_meas.mul ((tulapPDF_measurable ε δ).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bounds x).1 (tulapPDF_nonneg hε hδ0 (x - 1)))]
    nlinarith [(hφ_bounds x).2, tulapPDF_nonneg hε hδ0 (x - 1)]
  by_cases hδ : δ = 0
  · subst hδ
    have hfun : tulapPDF ε 0 = tulapPurePDF ε := by ext t; simp [tulapPDF]
    rw [add_zero, add_zero]
    constructor
    · rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono hint0 (hint1.const_mul _) fun x => ?_
      simp only [hfun]
      have hrat := (tulapPurePDF_ratio_le hε x).1
      have hφ0 := (hφ_bounds x).1
      nlinarith
    · rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono hint1 (hint0.const_mul _) fun x => ?_
      simp only [hfun]
      have hrat := (tulapPurePDF_ratio_le hε x).2
      have hφ0 := (hφ_bounds x).1
      nlinarith
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
    set R := R_tulap ε δ
    have hRpos : 0 < R := R_tulap_pos hε hδpos hδ1
    constructor
    · have hsplit : ∫ x, φ x * tulapPDF ε δ x =
          (∫ x in Set.Iic (-R + 1), φ x * tulapPDF ε δ x) +
          (∫ x in Set.Ioi (-R + 1), φ x * tulapPDF ε δ x) := by
        rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint0.integrableOn hint0.integrableOn, Set.Iic_union_Ioi,
          MeasureTheory.setIntegral_univ]
      rw [hsplit]
      have hleft : ∫ x in Set.Iic (-R + 1), φ x * tulapPDF ε δ x ≤ δ := by
        calc ∫ x in Set.Iic (-R + 1), φ x * tulapPDF ε δ x
            ≤ ∫ x in Set.Iic (-R + 1), tulapPDF ε δ x :=
              MeasureTheory.setIntegral_mono_on hint0.integrableOn
                (tulapPDF_integrable hε hδ0).integrableOn measurableSet_Iic fun x _ => by
                  nlinarith [(hφ_bounds x).2, tulapPDF_nonneg hε hδ0 x]
          _ = tulapCDF ε δ (-R + 1) := integral_Iic_tulapPDF hε hδ0 hδ1 (-R + 1)
          _ = δ := tulapCDF_neg_R_add_one hε hδpos hδ1
      have hright : ∫ x in Set.Ioi (-R + 1), φ x * tulapPDF ε δ x ≤
          Real.exp ε * ∫ x, φ x * tulapPDF ε δ (x - 1) := by
        calc ∫ x in Set.Ioi (-R + 1), φ x * tulapPDF ε δ x
            ≤ ∫ x in Set.Ioi (-R + 1), Real.exp ε * (φ x * tulapPDF ε δ (x - 1)) := by
              refine MeasureTheory.setIntegral_mono_on hint0.integrableOn
                (hint1.const_mul _).integrableOn measurableSet_Ioi fun x hx => ?_
              have hxgt : -R + 1 < x := Set.mem_Ioi.mp hx
              have hpt : tulapPDF ε δ x ≤ Real.exp ε * tulapPDF ε δ (x - 1) := by
                unfold tulapPDF
                simp only [hδ, ↓reduceIte]
                split_ifs with h1 h2 h2
                · have hrat := (tulapPurePDF_ratio_le hε x).1
                  have h12 : 0 ≤ 1 + 2 * tulapQ ε δ := by linarith [tulapQ_pos hε hδpos]
                  nlinarith
                · exfalso
                  rw [abs_le] at h1 h2
                  exact h2 ⟨by linarith, by linarith⟩
                · exact mul_nonneg (le_of_lt (Real.exp_pos ε))
                    (mul_nonneg (by linarith [tulapQ_pos hε hδpos]) (tulapPurePDF_nonneg hε _))
                · linarith
              have hφ0 := (hφ_bounds x).1
              nlinarith
          _ = Real.exp ε * ∫ x in Set.Ioi (-R + 1), φ x * tulapPDF ε δ (x - 1) :=
              MeasureTheory.integral_const_mul _ _
          _ ≤ Real.exp ε * ∫ x, φ x * tulapPDF ε δ (x - 1) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos ε))
              exact MeasureTheory.setIntegral_le_integral hint1
                (ae_of_all _ fun x => mul_nonneg (hφ_bounds x).1 (tulapPDF_nonneg hε hδ0 (x - 1)))
      linarith
    · have hsplit : ∫ x, φ x * tulapPDF ε δ (x - 1) =
          (∫ x in Set.Iic R, φ x * tulapPDF ε δ (x - 1)) +
          (∫ x in Set.Ioi R, φ x * tulapPDF ε δ (x - 1)) := by
        rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint1.integrableOn hint1.integrableOn, Set.Iic_union_Ioi,
          MeasureTheory.setIntegral_univ]
      rw [hsplit]
      have hright : ∫ x in Set.Ioi R, φ x * tulapPDF ε δ (x - 1) ≤ δ := by
        have hstep1 : ∫ x in Set.Ioi R, φ x * tulapPDF ε δ (x - 1) ≤
            ∫ x in Set.Ioi R, tulapPDF ε δ (x - 1) :=
          MeasureTheory.setIntegral_mono_on hint1.integrableOn hint1_raw.integrableOn
            measurableSet_Ioi fun x _ => by
              nlinarith [(hφ_bounds x).2, tulapPDF_nonneg hε hδ0 (x - 1)]
        have hshift_eq : ∫ x in Set.Ioi R, tulapPDF ε δ (x - 1) =
            ∫ y in Set.Ioi (R - 1), tulapPDF ε δ y := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
            ← MeasureTheory.integral_indicator measurableSet_Ioi]
          have hind : (Set.Ioi R).indicator (fun x => tulapPDF ε δ (x - 1)) =
              fun x => (Set.Ioi (R - 1)).indicator (tulapPDF ε δ) (x - 1) := by
            ext x
            by_cases hx : R < x
            · have hx' : R - 1 < x - 1 := by linarith
              simp [Set.indicator, hx, hx']
            · have hx' : ¬(R - 1 < x - 1) := by linarith
              simp [Set.indicator, hx, hx']
          rw [hind]
          exact MeasureTheory.integral_sub_right_eq_self
            ((Set.Ioi (R - 1)).indicator (tulapPDF ε δ)) 1
        have htail : ∫ y in Set.Ioi (R - 1), tulapPDF ε δ y = δ := by
          have htot : (∫ y in Set.Iic (R - 1), tulapPDF ε δ y) +
              (∫ y in Set.Ioi (R - 1), tulapPDF ε δ y) = ∫ y, tulapPDF ε δ y := by
            rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              (tulapPDF_integrable hε hδ0).integrableOn (tulapPDF_integrable hε hδ0).integrableOn,
              Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
          rw [integral_Iic_tulapPDF hε hδ0 hδ1 (R - 1), integral_tulapPDF_eq_one hε hδ0 hδ1] at htot
          have hR1 : tulapCDF ε δ (R - 1) = 1 - δ := by
            have hsym := tulapCDF_symm ε δ (-R + 1)
            have hneg : -(-R + 1) = R - 1 := by ring
            rw [hneg, tulapCDF_neg_R_add_one hε hδpos hδ1] at hsym
            linarith
          linarith
        linarith
      have hleft : ∫ x in Set.Iic R, φ x * tulapPDF ε δ (x - 1) ≤
          Real.exp ε * ∫ x, φ x * tulapPDF ε δ x := by
        calc ∫ x in Set.Iic R, φ x * tulapPDF ε δ (x - 1)
            ≤ ∫ x in Set.Iic R, Real.exp ε * (φ x * tulapPDF ε δ x) := by
              refine MeasureTheory.setIntegral_mono_on hint1.integrableOn
                (hint0.const_mul _).integrableOn measurableSet_Iic fun x hx => ?_
              have hxle : x ≤ R := Set.mem_Iic.mp hx
              have hpt : tulapPDF ε δ (x - 1) ≤ Real.exp ε * tulapPDF ε δ x := by
                unfold tulapPDF
                simp only [hδ, ↓reduceIte]
                split_ifs with h1 h2 h2
                · have hrat := (tulapPurePDF_ratio_le hε x).2
                  have h12 : 0 ≤ 1 + 2 * tulapQ ε δ := by linarith [tulapQ_pos hε hδpos]
                  nlinarith
                · exfalso
                  rw [abs_le] at h1 h2
                  exact h2 ⟨by linarith, hxle⟩
                · exact mul_nonneg (le_of_lt (Real.exp_pos ε))
                    (mul_nonneg (by linarith [tulapQ_pos hε hδpos]) (tulapPurePDF_nonneg hε _))
                · linarith
              have hφ0 := (hφ_bounds x).1
              nlinarith
          _ = Real.exp ε * ∫ x in Set.Iic R, φ x * tulapPDF ε δ x :=
              MeasureTheory.integral_const_mul _ _
          _ ≤ Real.exp ε * ∫ x, φ x * tulapPDF ε δ x := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos ε))
              exact MeasureTheory.setIntegral_le_integral hint0
                (ae_of_all _ fun x => mul_nonneg (hφ_bounds x).1 (tulapPDF_nonneg hε hδ0 x))
      linarith

/-- **Hostile-Referee Fix #2 (Full `(ε, δ)`-DP of `Tulap(ε, δ)` for ALL measurable sets `S : Set ℝ`)**:
For EVERY `ε > 0`, `δ ∈ [0, 1)`, and EVERY measurable set `S : Set ℝ`,
`Pr[N ∈ S] ≤ e^ε Pr[N + 1 ∈ S] + δ` and `Pr[N + 1 ∈ S] ≤ e^ε Pr[N ∈ S] + δ`. -/
theorem tulap_full_edp {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ x in S, tulapPDF ε δ x ≤ Real.exp ε * (∫ x in S, tulapPDF ε δ (x - 1)) + δ) ∧
    (∫ x in S, tulapPDF ε δ (x - 1) ≤ Real.exp ε * (∫ x in S, tulapPDF ε δ x) + δ) := by
  let φ : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hφ_meas : Measurable φ := measurable_const.indicator hS
  have hφ_bounds : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => by
    unfold φ; by_cases hx : x ∈ S <;> simp [hx]
  have h1 := tulap_full_edp_test hε hδ0 hδ1 hφ_meas hφ_bounds
  have heq0 : ∫ x, φ x * tulapPDF ε δ x = ∫ x in S, tulapPDF ε δ x := by
    have : (fun x => φ x * tulapPDF ε δ x) = S.indicator (tulapPDF ε δ) := by
      ext x; unfold φ; by_cases hx : x ∈ S <;> simp [hx]
    rw [this, MeasureTheory.integral_indicator hS]
  have heq1 : ∫ x, φ x * tulapPDF ε δ (x - 1) = ∫ x in S, tulapPDF ε δ (x - 1) := by
    have : (fun x => φ x * tulapPDF ε δ (x - 1)) = S.indicator (fun x => tulapPDF ε δ (x - 1)) := by
      ext x; unfold φ; by_cases hx : x ∈ S <;> simp [hx]
    rw [this, MeasureTheory.integral_indicator hS]
  rw [heq0, heq1] at h1
  exact h1

/-! ### Section 6: Exported Universal Optimality Theorems for Approximate `(ε, δ)`-DP -/

/-- **Theorem B(3a) (Wald Complete Class for Approximate `(ε, δ)`-DP via `Tulap(ε, δ)`)**. -/
theorem tulap_wald_complete_class {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n m : ℕ} (L : SingleCrossingLoss n m) (M : DirectMechanism n m)
    (hM : IsPrefixFDP (f_edp ε δ) M) :
    ∀ i : Fin (n + 1),
      mechRisk L.L
        (thresholdMech (tulapCND hε hδ0 hδ1)
          (optThresholds (tulapCND hε hδ0 hδ1) L M)
          (optThresholds_monotone (tulapCND hε hδ0 hδ1) L M hM)) i ≤
        mechRisk L.L M i :=
  wald_complete_class_fDP (tulapCND hε hδ0 hδ1) L M hM

/-- **Theorem B(3b) (Universal Bayesian Optimality for Approximate `(ε, δ)`-DP via `Tulap(ε, δ)`)**. -/
theorem tulap_universal_bayes_optimal {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n m : ℕ} (π : Fin (n + 1) → ℝ) (hπ : ∀ i, 0 ≤ π i) (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP (f_edp ε δ) M →
        bayesRisk π L.L (thresholdMech (tulapCND hε hδ0 hδ1) x hx) ≤ bayesRisk π L.L M :=
  universal_bayes_optimal (tulapCND hε hδ0 hδ1) π hπ L

/-- **Theorem B(3c) (Universal Minimax Optimality for Approximate `(ε, δ)`-DP via `Tulap(ε, δ)`)**. -/
theorem tulap_universal_minimax_optimal {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n m : ℕ} (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP (f_edp ε δ) M →
        minimaxRisk L.L (thresholdMech (tulapCND hε hδ0 hδ1) x hx) ≤ minimaxRisk L.L M :=
  universal_minimax_optimal (tulapCND hε hδ0 hδ1) L

end FDPUniversalOptimality
