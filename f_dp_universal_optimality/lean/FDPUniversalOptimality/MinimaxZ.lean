module

public import FDPUniversalOptimality.CompleteClass
public import FDPUniversalOptimality.TulapCND
public import FDPUniversalOptimality.GaussianCND
public import FDPUniversalOptimality.DiscreteBATG
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
set_option autoImplicit false

namespace FDPUniversalOptimality

open Filter Topology MeasureTheory Finset BigOperators

/-! ### Section 1: Calculus-Free Unimodal Midpoint Inequality (`unimodal_window_tail_ge_midpoint`) -/

/-- **Unimodal Midpoint Window Tail Inequality**:
For ANY symmetric function `F : ℝ → ℝ` (`1 - F x = F (-x)`) that is concave on `[0, ∞)`,
every integer `m ≥ 1`, and every real shift `t : ℝ`,
`2 * F (-m + 1/2) ≤ (1 - F (t + m - 1)) + F (t - m)`. -/
theorem unimodal_window_tail_ge_midpoint {F : ℝ → ℝ}
    (hSymm : ∀ x : ℝ, 1 - F x = F (-x))
    (hConc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) F)
    {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    2 * F (-(m : ℝ) + 1 / 2) ≤ (1 - F (t + (m : ℝ) - 1)) + F (t - (m : ℝ)) := by
  have hF0 : F 0 = 1 / 2 := by
    have := hSymm 0
    rw [neg_zero] at this
    linarith
  set r : ℝ := (m : ℝ) - 1 / 2
  have hr_pos : 0 < r := by
    have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    dsimp only [r]; linarith
  set u : ℝ := t - 1 / 2
  set s : ℝ := |u|
  have hs_nn : 0 ≤ s := abs_nonneg u
  have hLHS : 2 * F (-(m : ℝ) + 1 / 2) = 2 - 2 * F r := by
    have hneg : -(m : ℝ) + 1 / 2 = -r := by dsimp only [r]; ring
    rw [hneg, ← hSymm r]; ring
  have hRHS : (1 - F (t + (m : ℝ) - 1)) + F (t - (m : ℝ)) = 2 - (F (r + s) + F (r - s)) := by
    have h1 : t + (m : ℝ) - 1 = r + u := by dsimp only [r, u]; ring
    have h2 : t - (m : ℝ) = -(r - u) := by dsimp only [r, u]; ring
    rw [h1, h2, ← hSymm (r - u)]
    have hsym_abs : F (r + u) + F (r - u) = F (r + s) + F (r - s) := by
      dsimp only [s]
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu]
        rw [show r + -u = r - u by ring, show r - -u = r + u by ring, add_comm]
    linarith
  rw [hLHS, hRHS]
  suffices hmain : F (r + s) + F (r - s) ≤ 2 * F r by linarith
  have hC := hConc.2
  by_cases hsr : s ≤ r
  · have h1 : r - s ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
    have h2 : r + s ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
    have hmid := hC h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hmid
    have harg : (1 / 2 : ℝ) * (r - s) + (1 / 2 : ℝ) * (r + s) = r := by ring
    rw [harg] at hmid
    linarith
  · have hrs : r < s := lt_of_not_ge hsr
    have hFsr : F (r - s) = 2 * F 0 - F (s - r) := by
      have hneg : r - s = -(s - r) := by ring
      rw [hneg, ← hSymm (s - r), hF0]; ring
    rw [show r + s = s + r by ring, hFsr]
    suffices hdiff : F (s + r) - F (s - r) ≤ 2 * (F r - F 0) by linarith
    have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have hr_mem : r ∈ Set.Ici (0 : ℝ) := le_of_lt hr_pos
    have hsr_mem : s - r ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
    have hsp_mem : s + r ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
    by_cases h2r : 2 * r ≤ s
    · have hsp_pos : 0 < s + r := by linarith
      have hsm_pos : 0 < s - r := by linarith
      have ha1 : 0 ≤ (2 * r) / (s + r) := by positivity
      have hb1 : 0 ≤ (s - r) / (s + r) := by positivity
      have hab1 : (2 * r) / (s + r) + (s - r) / (s + r) = 1 := by
        rw [← add_div, div_eq_one_iff_eq (ne_of_gt hsp_pos)]; ring
      have hc1 := hC h0_mem hsp_mem ha1 hb1 hab1
      simp only [smul_eq_mul] at hc1
      have harg1 : 2 * r / (s + r) * 0 + (s - r) / (s + r) * (s + r) = s - r := by
        rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hsp_pos)]
      rw [harg1] at hc1
      have hineq1 : (s - r) * (F (s + r) - F (s - r)) ≤ 2 * r * (F (s - r) - F 0) := by
        have hmul := mul_le_mul_of_nonneg_left hc1 (le_of_lt hsp_pos)
        have hne := ne_of_gt hsp_pos
        have hsimp : (s + r) * (2 * r / (s + r) * F 0 + (s - r) / (s + r) * F (s + r)) =
            2 * r * F 0 + (s - r) * F (s + r) := by field_simp
        linarith
      have ha2 : 0 ≤ (s - 2 * r) / (s - r) := div_nonneg (by linarith) (le_of_lt hsm_pos)
      have hb2 : 0 ≤ r / (s - r) := by positivity
      have hab2 : (s - 2 * r) / (s - r) + r / (s - r) = 1 := by
        rw [← add_div, div_eq_one_iff_eq (ne_of_gt hsm_pos)]; ring
      have hc2 := hC h0_mem hsr_mem ha2 hb2 hab2
      simp only [smul_eq_mul] at hc2
      have harg2 : (s - 2 * r) / (s - r) * 0 + r / (s - r) * (s - r) = r := by
        rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hsm_pos)]
      rw [harg2] at hc2
      have hineq2 : r * (F (s - r) - F 0) ≤ (s - r) * (F r - F 0) := by
        have hmul := mul_le_mul_of_nonneg_left hc2 (le_of_lt hsm_pos)
        have hne := ne_of_gt hsm_pos
        have hsimp : (s - r) * ((s - 2 * r) / (s - r) * F 0 + r / (s - r) * F (s - r)) =
            (s - 2 * r) * F 0 + r * F (s - r) := by field_simp
        linarith
      nlinarith
    · have hs_lt : s < 2 * r := lt_of_not_ge h2r
      have hsp_pos : 0 < s + r := by linarith
      have ha1 : 0 ≤ (2 * r - s) / r := div_nonneg (by linarith) (le_of_lt hr_pos)
      have hb1 : 0 ≤ (s - r) / r := div_nonneg (by linarith) (le_of_lt hr_pos)
      have hab1 : (2 * r - s) / r + (s - r) / r = 1 := by
        rw [← add_div, div_eq_one_iff_eq (ne_of_gt hr_pos)]; ring
      have hc1 := hC h0_mem hr_mem ha1 hb1 hab1
      simp only [smul_eq_mul] at hc1
      have harg1 : (2 * r - s) / r * 0 + (s - r) / r * r = s - r := by
        rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hr_pos)]
      rw [harg1] at hc1
      have hineq1 : r * (F r - F (s - r)) ≤ (2 * r - s) * (F r - F 0) := by
        have hmul := mul_le_mul_of_nonneg_left hc1 (le_of_lt hr_pos)
        have hne := ne_of_gt hr_pos
        have hsimp : r * ((2 * r - s) / r * F 0 + (s - r) / r * F r) =
            (2 * r - s) * F 0 + (s - r) * F r := by field_simp
        linarith
      have ha2 : 0 ≤ s / (s + r) := by positivity
      have hb2 : 0 ≤ r / (s + r) := by positivity
      have hab2 : s / (s + r) + r / (s + r) = 1 := by
        rw [← add_div, div_eq_one_iff_eq (ne_of_gt hsp_pos)]
      have hc2 := hC h0_mem hsp_mem ha2 hb2 hab2
      simp only [smul_eq_mul] at hc2
      have harg2 : s / (s + r) * 0 + r / (s + r) * (s + r) = r := by
        rw [mul_zero, zero_add, div_mul_cancel₀ _ (ne_of_gt hsp_pos)]
      rw [harg2] at hc2
      have hineq2 : r * (F (s + r) - F r) ≤ s * (F r - F 0) := by
        have hmul := mul_le_mul_of_nonneg_left hc2 (le_of_lt hsp_pos)
        have hne := ne_of_gt hsp_pos
        have hsimp : (s + r) * (s / (s + r) * F 0 + r / (s + r) * F (s + r)) =
            s * F 0 + r * F (s + r) := by field_simp
        linarith
      nlinarith

/-- Extended `EReal` version of `unimodal_window_tail_ge_midpoint`, handling `x = ⊥` and `x = ⊤`. -/
lemma unimodal_window_tail_ge_midpoint_ereal {T : TradeOffFn} (N : CanonicalNoiseCDF T)
    (hConc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) N.F)
    {m : ℕ} (hm : 1 ≤ m) (x : EReal) :
    2 * N.F (-(m : ℝ) + 1 / 2) ≤
      (1 - N.F_ext (shiftEReal ((m : ℝ) - 1) x)) + N.F_ext (shiftEReal (-(m : ℝ)) x) := by
  have hF0 : N.F 0 = 1 / 2 := by
    have := N.symm_F 0; rw [neg_zero] at this; linarith
  have hle_half : N.F (-(m : ℝ) + 1 / 2) ≤ 1 / 2 := by
    rw [← hF0]
    have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    exact N.monotone_F (by linarith)
  cases x with
  | bot => simp only [shiftEReal_bot, CanonicalNoiseCDF.F_ext_bot]; linarith
  | top => simp only [shiftEReal_top, CanonicalNoiseCDF.F_ext_top]; linarith
  | coe t =>
    simp only [shiftEReal_coe, CanonicalNoiseCDF.F_ext_coe]
    have h1 : t + ((m : ℝ) - 1) = t + (m : ℝ) - 1 := by ring
    have h2 : t + -(m : ℝ) = t - (m : ℝ) := by ring
    rw [h1, h2]
    exact unimodal_window_tail_ge_midpoint (fun y => (N.symm_F y).symm) hConc hm t

/-! ### Section 2: Concavity on `[0, ∞)` for Gaussian, Pure Tulap, and Approximate Tulap -/

/-- General calculus-free lemma: any CDF on `[0, ∞)` with a non-increasing (antitone)
integrable density on `[0, ∞)` is concave on `[0, ∞)`. -/
lemma concaveOn_Ici_of_antitone_density {F p : ℝ → ℝ}
    (hp_anti : AntitoneOn p (Set.Ici (0 : ℝ)))
    (hp_int : ∀ a b : ℝ, IntervalIntegrable p volume a b)
    (hF : ∀ a b : ℝ, 0 ≤ a → a ≤ b → F b - F a = ∫ t in a..b, p t) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) F := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hordered : ∀ (u v c d : ℝ), 0 ≤ u → u ≤ v → 0 ≤ c → 0 ≤ d → c + d = 1 →
      c * F u + d * F v ≤ F (c * u + d * v) := by
    intro u v c d hu huv hc hd hcd
    set z := c * u + d * v
    have huz : u ≤ z := by dsimp only [z]; nlinarith
    have hzv : z ≤ v := by dsimp only [z]; nlinarith
    have hz0 : 0 ≤ z := le_trans hu huz
    have hleft : p z * (z - u) ≤ F z - F u := by
      rw [hF u z hu huz]
      have hconst : p z * (z - u) = ∫ _ in u..z, p z := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on huz intervalIntegrable_const (hp_int u z) fun t ht => ?_
      exact hp_anti (le_trans hu ht.1) hz0 ht.2
    have hright : F v - F z ≤ p z * (v - z) := by
      rw [hF z v hz0 hzv]
      have hconst : p z * (v - z) = ∫ _ in z..v, p z := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hzv (hp_int z v) intervalIntegrable_const fun t ht => ?_
      exact hp_anti hz0 (le_trans hz0 ht.1) ht.1
    have hbal : d * (v - z) = c * (z - u) := by
      dsimp only [z]
      have h1 : v - (c * u + d * v) = c * (v - u) := by linear_combination -v * hcd
      have h2 : (c * u + d * v) - u = d * (v - u) := by linear_combination u * hcd
      rw [h1, h2]; ring
    have hmul1 : d * (F v - F z) ≤ d * (p z * (v - z)) := mul_le_mul_of_nonneg_left hright hd
    have hmul2 : c * (p z * (z - u)) ≤ c * (F z - F u) := mul_le_mul_of_nonneg_left hleft hc
    have hmid : d * (p z * (v - z)) = c * (p z * (z - u)) := by
      calc d * (p z * (v - z)) = p z * (d * (v - z)) := by ring
        _ = p z * (c * (z - u)) := by rw [hbal]
        _ = c * (p z * (z - u)) := by ring
    have hstep : d * (F v - F z) ≤ c * (F z - F u) := le_trans (le_trans hmul1 (le_of_eq hmid)) hmul2
    have hrewrite : F z - (c * F u + d * F v) = c * (F z - F u) - d * (F v - F z) := by
      linear_combination -F z * hcd
    linarith
  rcases le_total x y with hxy | hyx
  · exact hordered x y a b hx hxy ha hb hab
  · have h := hordered y x b a hy hyx hb ha (by linarith)
    have hcomm1 : b * F y + a * F x = a * F x + b * F y := by ring
    have hcomm2 : b * y + a * x = a * x + b * y := by ring
    rw [hcomm1, hcomm2] at h
    exact h

/-- Standard normal CDF `Φ` is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_stdNormalCDF : ConcaveOn ℝ (Set.Ici (0 : ℝ)) stdNormalCDF := by
  refine concaveOn_Ici_of_antitone_density (p := stdNormalPDF) ?_
    (fun a b => stdNormalPDF_integrable.intervalIntegrable)
    (fun a b _ hab => stdNormalCDF_sub_eq_interval hab)
  intro x hx y _ hxy
  unfold stdNormalPDF
  have hx0 : 0 ≤ x := hx
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  have hexp : Real.exp (-(y ^ 2) / 2) ≤ Real.exp (-(x ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hc : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
  exact mul_le_mul_of_nonneg_left hexp hc

/-- Gaussian CND CDF `gaussCDF μ` (`μ > 0`) is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_gaussCDF {μ : ℝ} (hμ : 0 < μ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (gaussCDF μ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  unfold gaussCDF
  have hx' : μ * x ∈ Set.Ici (0 : ℝ) := mul_nonneg (le_of_lt hμ) hx
  have hy' : μ * y ∈ Set.Ici (0 : ℝ) := mul_nonneg (le_of_lt hμ) hy
  have hc := concaveOn_Ici_stdNormalCDF.2 hx' hy' ha hb hab
  simpa only [smul_eq_mul, mul_add, mul_left_comm] using hc

/-- Continuous pure `ε`-DP Tulap CDF `tulapPureCDF ε` (`ε > 0`) is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_tulapPureCDF {ε : ℝ} (hε : 0 < ε) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (tulapPureCDF ε) := by
  refine concaveOn_Ici_of_antitone_density (p := tulapPurePDF ε) ?_
    (fun a b => intervalIntegrable_tulapPurePDF hε a b)
    (fun a b _ hab => (intervalIntegral_tulapPurePDF_of_le hε hab).symm)
  intro x hx y _ hxy
  unfold tulapPurePDF
  have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
  have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc : 0 ≤ (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) := by
    have : 0 < 1 + Real.exp (-ε) := by linarith
    have : 0 ≤ 1 - Real.exp (-ε) := by linarith
    positivity
  have hx0 : 0 ≤ x := hx
  have hfl_nn : 0 ≤ ⌊x + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  have hfl_le : ⌊x + 1 / 2⌋ ≤ ⌊y + 1 / 2⌋ := Int.floor_mono (by linarith)
  have hnat : ⌊x + 1 / 2⌋.natAbs ≤ ⌊y + 1 / 2⌋.natAbs := by omega
  have hpow : Real.exp (-ε) ^ ⌊y + 1 / 2⌋.natAbs ≤ Real.exp (-ε) ^ ⌊x + 1 / 2⌋.natAbs :=
    pow_le_pow_of_le_one (le_of_lt hb_pos) (le_of_lt hb_lt1) hnat
  exact mul_le_mul_of_nonneg_left hpow hc

/-- Truncated approximate `(ε, δ)`-DP Tulap CDF `tulapCDF ε δ` (`ε > 0`, `0 ≤ δ`)
is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_tulapCDF {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (tulapCDF ε δ) := by
  have hq : 0 ≤ tulapQ ε δ := tulapQ_nonneg hε hδ0
  have h12 : 0 ≤ 1 + 2 * tulapQ ε δ := by linarith
  have hlin_ge0 : ∀ x ∈ Set.Ici (0 : ℝ),
      0 ≤ (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ := by
    intro x hx
    have hhalf : 1 / 2 ≤ tulapPureCDF ε x := by
      have h0 : tulapPureCDF ε 0 = 1 / 2 := by
        have := tulapPureCDF_symm ε 0; rw [neg_zero] at this; linarith
      rw [← h0]
      exact (tulapPureCDF_strictMono hε).monotone hx
    nlinarith
  have hconc_lin : ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun x => (1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hc := (concaveOn_Ici_tulapPureCDF hε).2 hx hy ha hb hab
    simp only [smul_eq_mul] at hc
    have hmul := mul_le_mul_of_nonneg_left hc h12
    have hsub : a * ((1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ) +
        b * ((1 + 2 * tulapQ ε δ) * tulapPureCDF ε y - tulapQ ε δ) =
        (1 + 2 * tulapQ ε δ) * (a * tulapPureCDF ε x + b * tulapPureCDF ε y) - tulapQ ε δ := by
      linear_combination -tulapQ ε δ * hab
    linarith
  have hconc_min : ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun x => min 1 ((1 + 2 * tulapQ ε δ) * tulapPureCDF ε x - tulapQ ε δ)) :=
    (concaveOn_const (1 : ℝ) (convex_Ici 0)).inf hconc_lin
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hmem : a • x + b • y ∈ Set.Ici (0 : ℝ) := convex_Ici 0 hx hy ha hb hab
  have heq : ∀ z ∈ Set.Ici (0 : ℝ),
      tulapCDF ε δ z = min 1 ((1 + 2 * tulapQ ε δ) * tulapPureCDF ε z - tulapQ ε δ) := by
    intro z hz
    unfold tulapCDF
    exact max_eq_right (le_min zero_le_one (hlin_ge0 z hz))
  rw [heq x hx, heq y hy, heq _ hmem]
  exact hconc_min.2 hx hy ha hb hab

/-! ### Section 3: Explicit Finite-`n` Minimax Rate Lower Bound -/

/-- Any symmetric monotone loss `ℓ : ℕ → ℝ` (`Monotone ℓ`) defines a `SingleCrossingLoss n n`
with switching indices `k a = a`. -/
def symmLoss (n : ℕ) (ℓ : ℕ → ℝ) (hℓ_mono : Monotone ℓ) : SingleCrossingLoss n n where
  L i a := ℓ ((i.val : ℤ) - (a.val : ℤ)).natAbs
  k a := (a.val : ℤ)
  k_ge a := by omega
  k_le a := by have := a.isLt; omega
  k_mono a b hab := Int.ofNat_le.mpr hab
  le_of_le_k i a hi := by
    apply hℓ_mono
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  le_of_k_lt i a hi := by
    apply hℓ_mono
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

/-- Helper: telescoping sum of increments `∑_{m=1}^k (ℓ m - ℓ (m - 1)) = ℓ k` when `ℓ 0 = 0`. -/
lemma sum_Icc_diff_eq {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, (ℓ m - ℓ (m - 1)) = ℓ k := by
  induction k with
  | zero => simp [hℓ0]
  | succ k ih =>
    have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), ih]
    simp

/-- Safe indexing into `x : Fin n → EReal` padded with `⊤` outside `[0, n)`. -/
noncomputable def padThresh {n : ℕ} (x : Fin n → EReal) (k : ℕ) : EReal :=
  if h : k < n then x ⟨k, h⟩ else ⊤

/-- Exact tail-layer decomposition of `mechRisk` for a threshold mechanism on a symmetric
monotone loss `symmLoss n ℓ`. -/
lemma thresholdMech_symmLoss_risk_eq {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n : ℕ}
    {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ)
    (x : Fin n → EReal) (hx : Monotone x) (i : Fin (n + 1)) :
    mechRisk (symmLoss n ℓ hℓ_mono).L (thresholdMech N x hx) i =
      (∑ m ∈ Finset.Icc 1 i.val,
        (ℓ m - ℓ (m - 1)) * N.F_ext (shiftEReal (-(i.val : ℝ)) (padThresh x (i.val - m)))) +
      (∑ m ∈ Finset.Icc 1 (n - i.val),
        (ℓ m - ℓ (m - 1)) * (1 - N.F_ext (shiftEReal (-(i.val : ℝ)) (padThresh x (i.val + m - 1))))) := by
  rw [mechRisk_eq_abel]
  have hsplit : ∑ a : Fin n,
      ((symmLoss n ℓ hℓ_mono).L i a.castSucc - (symmLoss n ℓ hℓ_mono).L i a.succ) *
        rowCDF (thresholdMech N x hx) i a.castSucc =
      (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < i.val),
        ((symmLoss n ℓ hℓ_mono).L i a.castSucc - (symmLoss n ℓ hℓ_mono).L i a.succ) *
          rowCDF (thresholdMech N x hx) i a.castSucc) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin n => i.val ≤ a.val),
        ((symmLoss n ℓ hℓ_mono).L i a.castSucc - (symmLoss n ℓ hℓ_mono).L i a.succ) *
          rowCDF (thresholdMech N x hx) i a.castSucc) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun a : Fin n => a.val < i.val)
      (f := fun a : Fin n =>
        ((symmLoss n ℓ hℓ_mono).L i a.castSucc - (symmLoss n ℓ hℓ_mono).L i a.succ) *
          rowCDF (thresholdMech N x hx) i a.castSucc)).symm
    have hfilt : Finset.univ.filter (fun a : Fin n => ¬a.val < i.val) =
        Finset.univ.filter (fun a : Fin n => i.val ≤ a.val) := by
      ext a; simp [not_lt]
    rwa [hfilt] at hpart
  rw [hsplit]
  have hlow : ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < i.val),
      ((symmLoss n ℓ hℓ_mono).L i a.castSucc - (symmLoss n ℓ hℓ_mono).L i a.succ) *
        rowCDF (thresholdMech N x hx) i a.castSucc =
      ∑ m ∈ Finset.Icc 1 i.val,
        (ℓ m - ℓ (m - 1)) * N.F_ext (shiftEReal (-(i.val : ℝ)) (padThresh x (i.val - m))) := by
    refine Finset.sum_bij (fun a _ => i.val - a.val) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_Icc]; omega
    · intro a₁ ha₁ a₂ ha₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      ext; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rcases hm with ⟨hm1, hm2⟩
      have hilt := i.isLt
      refine ⟨⟨i.val - m, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [thresholdMech_rowCDF]
      have hpad : padThresh x (i.val - (i.val - a.val)) = x a := by
        unfold padThresh
        have hlt : i.val - (i.val - a.val) < n := by have := a.isLt; omega
        simp only [hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      rw [hpad]
      simp only [symmLoss, Fin.val_castSucc, Fin.val_succ]
      have h1 : ((i.val : ℤ) - (a.val : ℤ)).natAbs = i.val - a.val := by omega
      have h2 : ((i.val : ℤ) - ((a.val + 1 : ℕ) : ℤ)).natAbs = i.val - a.val - 1 := by omega
      rw [h1, h2]
  have hhi : ∑ a ∈ Finset.univ.filter (fun a : Fin n => i.val ≤ a.val),
      ((symmLoss n ℓ hℓ_mono).L i a.castSucc - (symmLoss n ℓ hℓ_mono).L i a.succ) *
        rowCDF (thresholdMech N x hx) i a.castSucc =
      - ∑ m ∈ Finset.Icc 1 (n - i.val),
        (ℓ m - ℓ (m - 1)) * N.F_ext (shiftEReal (-(i.val : ℝ)) (padThresh x (i.val + m - 1))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun a _ => a.val + 1 - i.val) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_Icc]; have := a.isLt; omega
    · intro a₁ ha₁ a₂ ha₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      ext; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      rcases hm with ⟨hm1, hm2⟩
      have hilt := i.isLt
      refine ⟨⟨i.val + m - 1, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [thresholdMech_rowCDF]
      have hpad : padThresh x (i.val + (a.val + 1 - i.val) - 1) = x a := by
        unfold padThresh
        have hlt : i.val + (a.val + 1 - i.val) - 1 < n := by have := a.isLt; omega
        simp only [hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      rw [hpad]
      simp only [symmLoss, Fin.val_castSucc, Fin.val_succ]
      have h1 : ((i.val : ℤ) - (a.val : ℤ)).natAbs = a.val + 1 - i.val - 1 := by omega
      have h2 : ((i.val : ℤ) - ((a.val + 1 : ℕ) : ℤ)).natAbs = a.val + 1 - i.val := by omega
      rw [h1, h2]
      ring
  have hlast : (symmLoss n ℓ hℓ_mono).L i (Fin.last n) =
      ∑ m ∈ Finset.Icc 1 (n - i.val), (ℓ m - ℓ (m - 1)) := by
    rw [sum_Icc_diff_eq hℓ0]
    simp only [symmLoss, Fin.val_last]
    have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    have : ((i.val : ℤ) - (n : ℤ)).natAbs = n - i.val := by omega
    rw [this]
  rw [hlow, hhi, hlast]
  have hcomb : (∑ m ∈ Finset.Icc 1 (n - i.val), (ℓ m - ℓ (m - 1))) -
      (∑ m ∈ Finset.Icc 1 (n - i.val),
        (ℓ m - ℓ (m - 1)) * N.F_ext (shiftEReal (-(i.val : ℝ)) (padThresh x (i.val + m - 1)))) =
      ∑ m ∈ Finset.Icc 1 (n - i.val),
        (ℓ m - ℓ (m - 1)) * (1 - N.F_ext (shiftEReal (-(i.val : ℝ)) (padThresh x (i.val + m - 1)))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _; ring
  linarith

/-- **Explicit Finite-`n` Minimax Rate Lower Bound (`finite_domain_minimax_rate_lower_bound`)**:
For ANY symmetric unimodal `CanonicalNoiseCDF`, ANY `n : ℕ`, ANY symmetric monotone loss `ℓ`
(`ℓ 0 = 0`, `Monotone ℓ`), and ANY prefix-`f`-DP mechanism `M` on `Fin (n + 1)`:
`∑ m ∈ Icc 1 (n / 2), (ℓ m - ℓ (m - 1)) * (1 - (2m - 1)/(n + 1)) * (2 * F (-m + 1/2))`
`≤ (1 / (n + 1)) * ∑ i : Fin (n + 1), mechRisk L M i ≤ minimaxRisk L M`. -/
theorem finite_domain_minimax_rate_lower_bound {T : TradeOffFn} (N : CanonicalNoiseCDF T)
    (hConc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) N.F)
    {n : ℕ} {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ)
    (M : DirectMechanism n n) (hM : IsPrefixFDP T.f M) :
    (∑ m ∈ Finset.Icc 1 (n / 2),
      (ℓ m - ℓ (m - 1)) * (1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1)) *
        (2 * N.F (-(m : ℝ) + 1 / 2))) ≤
      (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), mechRisk (symmLoss n ℓ hℓ_mono).L M i ∧
    (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), mechRisk (symmLoss n ℓ hℓ_mono).L M i ≤
      minimaxRisk (symmLoss n ℓ hℓ_mono).L M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have havg_le_max : (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), mechRisk (symmLoss n ℓ hℓ_mono).L M i ≤
      minimaxRisk (symmLoss n ℓ hℓ_mono).L M := by
    have hsum_le : ∑ i : Fin (n + 1), mechRisk (symmLoss n ℓ hℓ_mono).L M i ≤
        ∑ _i : Fin (n + 1), minimaxRisk (symmLoss n ℓ hℓ_mono).L M :=
      Finset.sum_le_sum fun i _ =>
        Finset.le_sup' (fun j => mechRisk (symmLoss n ℓ hℓ_mono).L M j) (Finset.mem_univ i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] at hsum_le
    rw [one_div, inv_mul_le_iff₀ hn_pos]
    linarith
  refine ⟨?_, havg_le_max⟩
  set L := symmLoss n ℓ hℓ_mono
  set x := optThresholds N L M
  have hx : Monotone x := optThresholds_monotone N L M hM
  have hdom : ∑ i : Fin (n + 1), mechRisk L.L (thresholdMech N x hx) i ≤
      ∑ i : Fin (n + 1), mechRisk L.L M i :=
    Finset.sum_le_sum fun i _ => wald_complete_class_fDP N L M hM i
  rw [show (1 / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1), mechRisk L.L M i =
      ((n : ℝ) + 1)⁻¹ * ∑ i : Fin (n + 1), mechRisk L.L M i by rw [one_div],
    le_inv_mul_iff₀ hn_pos]
  refine le_trans ?_ hdom
  let g_low : ℕ → ℕ → ℝ := fun i m =>
    if 1 ≤ m ∧ m ≤ i ∧ i ≤ n then
      (ℓ m - ℓ (m - 1)) * N.F_ext (shiftEReal (-(i : ℝ)) (padThresh x (i - m)))
    else 0
  let g_hi : ℕ → ℕ → ℝ := fun i m =>
    if 1 ≤ m ∧ i + m ≤ n then
      (ℓ m - ℓ (m - 1)) * (1 - N.F_ext (shiftEReal (-(i : ℝ)) (padThresh x (i + m - 1))))
    else 0
  have hg_low_nn : ∀ i m, 0 ≤ g_low i m := fun i m => by
    dsimp only [g_low]; split_ifs
    · exact mul_nonneg (by linarith [hℓ_mono (Nat.sub_le m 1)]) (N.mem_Icc_F_ext _).1
    · exact le_rfl
  have hg_hi_nn : ∀ i m, 0 ≤ g_hi i m := fun i m => by
    dsimp only [g_hi]; split_ifs
    · have hF1 : N.F_ext (shiftEReal (-(i : ℝ)) (padThresh x (i + m - 1))) ≤ 1 :=
        (N.mem_Icc_F_ext _).2
      exact mul_nonneg (by linarith [hℓ_mono (Nat.sub_le m 1)]) (by linarith)
    · exact le_rfl
  have hsum_eq : ∑ i : Fin (n + 1), mechRisk L.L (thresholdMech N x hx) i =
      (∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc 1 n, g_low i m) +
      (∑ i ∈ Finset.range (n + 1), ∑ m ∈ Finset.Icc 1 n, g_hi i m) := by
    rw [← Finset.sum_add_distrib]
    have hfin_range : ∑ i : Fin (n + 1), mechRisk L.L (thresholdMech N x hx) i =
        ∑ i ∈ Finset.range (n + 1),
          if h : i < n + 1 then mechRisk L.L (thresholdMech N x hx) ⟨i, h⟩ else 0 := by
      refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr i.isLt
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro i _; simp [i.isLt]
    rw [hfin_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < n + 1 := Finset.mem_range.mp hi
    simp only [hilt, ↓reduceDIte]
    rw [thresholdMech_symmLoss_risk_eq N hℓ0 hℓ_mono x hx ⟨i, hilt⟩]
    congr 1
    · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : i ≤ n))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_Icc] at hm
        have hcond : 1 ≤ m ∧ m ≤ i ∧ i ≤ n := ⟨hm.1, hm.2, by omega⟩
        dsimp only [g_low]
        simp only [hcond, and_self, ↓reduceIte]
      · intro m hm hnot
        simp only [Finset.mem_Icc] at hm hnot
        have hneg : ¬(1 ≤ m ∧ m ≤ i ∧ i ≤ n) := by omega
        dsimp only [g_low]
        simp only [hneg, ↓reduceIte]
    · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : n - i ≤ n))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_Icc] at hm
        have hcond : 1 ≤ m ∧ i + m ≤ n := ⟨hm.1, by omega⟩
        dsimp only [g_hi]
        simp only [hcond, and_self, ↓reduceIte]
      · intro m hm hnot
        simp only [Finset.mem_Icc] at hm hnot
        have hneg : ¬(1 ≤ m ∧ i + m ≤ n) := by omega
        dsimp only [g_hi]
        simp only [hneg, ↓reduceIte]
  rw [hsum_eq, Finset.sum_comm (s := Finset.range (n + 1)) (f := g_low),
    Finset.sum_comm (s := Finset.range (n + 1)) (f := g_hi), ← Finset.sum_add_distrib]
  have hsub_outer : Finset.Icc 1 (n / 2) ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc_right (Nat.div_le_self n 2)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_outer fun m _ _ =>
    add_nonneg (Finset.sum_nonneg fun i _ => hg_low_nn i m) (Finset.sum_nonneg fun i _ => hg_hi_nn i m))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  simp only [Finset.mem_Icc] at hm
  have hlow_k : ∑ k ∈ Finset.Icc (m - 1) (n - m), g_low (k + m) m ≤
      ∑ i ∈ Finset.range (n + 1), g_low i m := by
    let img := (Finset.Icc (m - 1) (n - m)).image (fun k => k + m)
    have himg_sub : img ⊆ Finset.range (n + 1) := by
      intro i hi
      simp only [img, Finset.mem_image, Finset.mem_Icc] at hi
      rcases hi with ⟨k, hk, rfl⟩
      simp only [Finset.mem_range]; omega
    have hbij : ∑ k ∈ Finset.Icc (m - 1) (n - m), g_low (k + m) m = ∑ i ∈ img, g_low i m := by
      dsimp only [img]
      rw [Finset.sum_image]
      intro a _ b _ h; dsimp only at h; omega
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun i _ _ => hg_low_nn i m
  have hhi_k : ∑ k ∈ Finset.Icc (m - 1) (n - m), g_hi (k + 1 - m) m ≤
      ∑ i ∈ Finset.range (n + 1), g_hi i m := by
    let img := (Finset.Icc (m - 1) (n - m)).image (fun k => k + 1 - m)
    have himg_sub : img ⊆ Finset.range (n + 1) := by
      intro i hi
      simp only [img, Finset.mem_image, Finset.mem_Icc] at hi
      rcases hi with ⟨k, hk, rfl⟩
      simp only [Finset.mem_range]; omega
    have hbij : ∑ k ∈ Finset.Icc (m - 1) (n - m), g_hi (k + 1 - m) m = ∑ i ∈ img, g_hi i m := by
      dsimp only [img]
      rw [Finset.sum_image]
      intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at h
      omega
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun i _ _ => hg_hi_nn i m
  have hpair : ∑ k ∈ Finset.Icc (m - 1) (n - m), ((ℓ m - ℓ (m - 1)) * (2 * N.F (-(m : ℝ) + 1 / 2))) ≤
      ∑ k ∈ Finset.Icc (m - 1) (n - m), (g_low (k + m) m + g_hi (k + 1 - m) m) := by
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hcond_low : 1 ≤ m ∧ m ≤ k + m ∧ k + m ≤ n := ⟨hm.1, by omega, by omega⟩
    have hcond_hi : 1 ≤ m ∧ (k + 1 - m) + m ≤ n := ⟨hm.1, by omega⟩
    dsimp only [g_low, g_hi]
    simp only [hcond_low, hcond_hi, and_self, ↓reduceIte]
    have hidx1 : k + m - m = k := by omega
    have hidx2 : k + 1 - m + m - 1 = k := by omega
    rw [hidx1, hidx2]
    let yk : EReal := shiftEReal (-(k : ℝ)) (padThresh x k)
    have hsh_low : shiftEReal (-((k + m : ℕ) : ℝ)) (padThresh x k) =
        shiftEReal (-(m : ℝ)) yk := by
      dsimp only [yk]; rw [shiftEReal_comp]
      exact congrArg (fun c => shiftEReal c (padThresh x k)) (by push_cast; ring)
    have hsh_hi : shiftEReal (-((k + 1 - m : ℕ) : ℝ)) (padThresh x k) =
        shiftEReal ((m : ℝ) - 1) yk := by
      dsimp only [yk]; rw [shiftEReal_comp]
      have hle : m ≤ k + 1 := by omega
      have hcast : ((k + 1 - m : ℕ) : ℝ) = (k : ℝ) + 1 - (m : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      exact congrArg (fun c => shiftEReal c (padThresh x k)) (by rw [hcast]; ring)
    rw [hsh_low, hsh_hi]
    have hmid := unimodal_window_tail_ge_midpoint_ereal N hConc hm.1 yk
    have hdiff_nn : 0 ≤ ℓ m - ℓ (m - 1) := by linarith [hℓ_mono (Nat.sub_le m 1)]
    nlinarith
  have hcard : ((Finset.Icc (m - 1) (n - m)).card : ℝ) = ((n : ℝ) + 1) - (2 * (m : ℝ) - 1) := by
    rw [Nat.card_Icc]
    have hle2 : 2 * m ≤ n + 2 := by omega
    have hnat : n - m + 1 - (m - 1) = n + 2 - 2 * m := by omega
    rw [hnat, Nat.cast_sub hle2]
    push_cast; ring
  have hLHS_eq : ((n : ℝ) + 1) *
      ((ℓ m - ℓ (m - 1)) * (1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1)) * (2 * N.F (-(m : ℝ) + 1 / 2))) =
      ∑ _k ∈ Finset.Icc (m - 1) (n - m),
        ((ℓ m - ℓ (m - 1)) * (2 * N.F (-(m : ℝ) + 1 / 2))) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn_pos
    field_simp
  rw [Finset.sum_add_distrib] at hpair
  linarith

/-! ### Section 4: Simultaneous Loss-Independent Minimax Universal Optimality over `ℤ` -/

/-- A general (possibly non-oblivious) discrete mechanism on `ℤ` producing distributions on `ℤ`. -/
structure MechanismZ where
  prob : ℤ → ℤ → ℝ
  nonneg : ∀ i a : ℤ, 0 ≤ prob i a
  hasSum_one : ∀ i : ℤ, HasSum (prob i) 1

lemma MechanismZ.summable_indicator (M : MechanismZ) (i : ℤ) (S : Set ℤ) :
    Summable (S.indicator (M.prob i)) :=
  Summable.of_nonneg_of_le
    (fun k => Set.indicator_nonneg (fun j _ => M.nonneg i j) k)
    (fun k => Set.indicator_le_self' (fun j _ => M.nonneg i j) k)
    (M.hasSum_one i).summable

/-- Row CDF of a mechanism on `ℤ`: `r_i(a) = ∑_{b ≤ a} M(i, b)`. -/
noncomputable def rowCDFZ (M : MechanismZ) (i a : ℤ) : ℝ :=
  ∑' b : ℤ, (Set.Iic a).indicator (M.prob i) b

/-- Prefix-`f`-DP on `ℤ` between every adjacent pair `(i, i + 1)`. -/
def IsPrefixFDPZ (f : ℝ → ℝ) (M : MechanismZ) : Prop :=
  ∀ i a : ℤ,
    f (1 - rowCDFZ M i a) ≤ rowCDFZ M (i + 1) a ∧
    f (rowCDFZ M (i + 1) a) ≤ 1 - rowCDFZ M i a

/-- Expected risk of mechanism `M` on `ℤ` at state `i : ℤ` under symmetric loss `ℓ : ℕ → ℝ`. -/
noncomputable def mechRiskZ (ℓ : ℕ → ℝ) (M : MechanismZ) (i : ℤ) : ℝ :=
  ∑' b : ℤ, ℓ (i - b).natAbs * M.prob i b

/-- Clamping restriction of a `MechanismZ` to the finite window `{0, …, n}`:
outputs `≤ 0` are clamped to `0`, and outputs `≥ n` are clamped to `n`. -/
noncomputable def clampWindow (M : MechanismZ) (n : ℕ) : DirectMechanism n n where
  prob i a :=
    if n = 0 then 1
    else if a.val = 0 then ∑' b : ℤ, (Set.Iic (0 : ℤ)).indicator (M.prob (i.val : ℤ)) b
    else if a.val = n then ∑' b : ℤ, (Set.Ici (n : ℤ)).indicator (M.prob (i.val : ℤ)) b
    else M.prob (i.val : ℤ) (a.val : ℤ)
  nonneg i a := by
    split_ifs
    · exact zero_le_one
    · exact tsum_nonneg fun b => Set.indicator_nonneg (fun j _ => M.nonneg _ j) b
    · exact tsum_nonneg fun b => Set.indicator_nonneg (fun j _ => M.nonneg _ j) b
    · exact M.nonneg _ _
  sum_eq_one i := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hmid : ∑ a ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), M.prob (i.val : ℤ) a =
          ∑' b : ℤ, ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ)).indicator (M.prob (i.val : ℤ)) b := by
        rw [tsum_eq_sum (s := Finset.Icc (1 : ℤ) ((n : ℤ) - 1))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Set.indicator_of_mem (Finset.mem_coe.mpr hk)]
        · intro k hk
          rw [Set.indicator_of_notMem (by simpa using hk)]
      have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp at this; exact hn this.symm
      have hfin_split : ∑ a : Fin (n + 1),
          (if n = 0 then 1
           else if a.val = 0 then ∑' b : ℤ, (Set.Iic (0 : ℤ)).indicator (M.prob (i.val : ℤ)) b
           else if a.val = n then ∑' b : ℤ, (Set.Ici (n : ℤ)).indicator (M.prob (i.val : ℤ)) b
           else M.prob (i.val : ℤ) (a.val : ℤ)) =
          (∑' b : ℤ, (Set.Iic (0 : ℤ)).indicator (M.prob (i.val : ℤ)) b) +
          (∑ a ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), M.prob (i.val : ℤ) a) +
          (∑' b : ℤ, (Set.Ici (n : ℤ)).indicator (M.prob (i.val : ℤ)) b) := by
        let S_int : Finset (Fin (n + 1)) := (Finset.univ.erase 0).erase (Fin.last n)
        have h1 : ∑ a : Fin (n + 1),
            (if n = 0 then 1
             else if a.val = 0 then ∑' b : ℤ, (Set.Iic (0 : ℤ)).indicator (M.prob (i.val : ℤ)) b
             else if a.val = n then ∑' b : ℤ, (Set.Ici (n : ℤ)).indicator (M.prob (i.val : ℤ)) b
             else M.prob (i.val : ℤ) (a.val : ℤ)) =
            (∑' b : ℤ, (Set.Iic (0 : ℤ)).indicator (M.prob (i.val : ℤ)) b) +
            (∑' b : ℤ, (Set.Ici (n : ℤ)).indicator (M.prob (i.val : ℤ)) b) +
            ∑ a ∈ S_int, M.prob (i.val : ℤ) (a.val : ℤ) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
          have hmem_last : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
            Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ hmem_last]
          have hval0 : (0 : Fin (n + 1)).val = 0 := rfl
          have hvaln : (Fin.last n).val = n := rfl
          simp only [hn, hval0, hvaln, ↓reduceIte]
          have hcongr : ∑ a ∈ S_int,
              (if a.val = 0 then ∑' b : ℤ, (Set.Iic (0 : ℤ)).indicator (M.prob (i.val : ℤ)) b
               else if a.val = n then ∑' b : ℤ, (Set.Ici (n : ℤ)).indicator (M.prob (i.val : ℤ)) b
               else M.prob (i.val : ℤ) (a.val : ℤ)) =
              ∑ a ∈ S_int, M.prob (i.val : ℤ) (a.val : ℤ) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp only [S_int, Finset.mem_erase, Finset.mem_univ, and_true] at ha
            have ha0 : a.val ≠ 0 := fun h => ha.2 (Fin.ext h)
            have han : a.val ≠ n := fun h => ha.1 (Fin.ext h)
            simp only [ha0, han, ↓reduceIte]
          rw [hcongr]; ring
        have hbij : ∑ a ∈ S_int, M.prob (i.val : ℤ) (a.val : ℤ) =
            ∑ a ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), M.prob (i.val : ℤ) a := by
          refine Finset.sum_bij (fun a _ => (a.val : ℤ)) ?_ ?_ ?_ ?_
          · intro a ha
            simp only [S_int, Finset.mem_erase, Finset.mem_univ, and_true] at ha
            have ha0 : a.val ≠ 0 := fun h => ha.2 (Fin.ext h)
            have han : a.val ≠ n := fun h => ha.1 (Fin.ext h)
            have halt := a.isLt
            simp only [Finset.mem_Icc]; omega
          · intro a₁ _ a₂ _ h; ext; omega
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            rcases hk with ⟨hk1, hk2⟩
            refine ⟨⟨k.toNat, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [S_int, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · have := congrArg Fin.val h; simp at this; omega
            · have := congrArg Fin.val h; simp at this; omega
          · intro _ _; rfl
        rw [h1, hbij]; ring
      rw [hfin_split, hmid,
        ← (M.summable_indicator _ _).tsum_add (M.summable_indicator _ _),
        ← ((M.summable_indicator _ _).add (M.summable_indicator _ _)).tsum_add
          (M.summable_indicator _ _)]
      have heq : (fun b : ℤ =>
          (Set.Iic (0 : ℤ)).indicator (M.prob (i.val : ℤ)) b +
          ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ)).indicator (M.prob (i.val : ℤ)) b +
          (Set.Ici (n : ℤ)).indicator (M.prob (i.val : ℤ)) b) = M.prob (i.val : ℤ) := by
        ext b
        by_cases h1 : b ≤ 0
        · have h1m : b ∈ Set.Iic (0 : ℤ) := h1
          have h2 : b ∉ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          have h3 : b ∉ Set.Ici (n : ℤ) := by simp only [Set.mem_Ici]; omega
          rw [Set.indicator_of_mem h1m, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]; ring
        · have h1n : b ∉ Set.Iic (0 : ℤ) := h1
          by_cases h3 : (n : ℤ) ≤ b
          · have h3m : b ∈ Set.Ici (n : ℤ) := h3
            have h2 : b ∉ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
              simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            rw [Set.indicator_of_notMem h1n, Set.indicator_of_notMem h2, Set.indicator_of_mem h3m]; ring
          · have h3n : b ∉ Set.Ici (n : ℤ) := h3
            have h2 : b ∈ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
              simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            rw [Set.indicator_of_notMem h1n, Set.indicator_of_mem h2, Set.indicator_of_notMem h3n]; ring
      rw [heq, (M.hasSum_one _).tsum_eq]

lemma clampWindow_rowCDF (M : MechanismZ) (n : ℕ) (i : Fin (n + 1)) (a : Fin n) :
    rowCDF (clampWindow M n) i a.castSucc = rowCDFZ M (i.val : ℤ) (a.val : ℤ) := by
  have hn : n ≠ 0 := by have := a.isLt; omega
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  induction a using Fin.inductionOn with
  | zero =>
    change rowCDF (clampWindow M (n' + 1)) i 0 = rowCDFZ M (i.val : ℤ) 0
    rw [rowCDF_zero]
    simp [clampWindow, rowCDFZ]
  | succ a ih =>
    have hsucc : a.succ.castSucc = a.castSucc.succ := rfl
    rw [hsucc, rowCDF_succ, ih]
    have ha_ne : a.val ≠ n' := Nat.ne_of_lt a.isLt
    have hprob : (clampWindow M (n' + 1)).prob i a.castSucc.succ = M.prob (i.val : ℤ) ((a.val + 1 : ℕ) : ℤ) := by
      simp [clampWindow, ha_ne]
    rw [hprob]
    unfold rowCDFZ
    have hsingle : M.prob (i.val : ℤ) ((a.val + 1 : ℕ) : ℤ) =
        ∑' b : ℤ, ({((a.val + 1 : ℕ) : ℤ)} : Set ℤ).indicator (M.prob (i.val : ℤ)) b := by
      rw [tsum_eq_single ((a.val + 1 : ℕ) : ℤ)]
      · simp
      · intro k hk
        exact Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hk) _
    rw [hsingle, ← (M.summable_indicator _ _).tsum_add (M.summable_indicator _ _)]
    congr 1; ext b
    have hcast : ((a.succ.val : ℕ) : ℤ) = ((a.val + 1 : ℕ) : ℤ) := rfl
    have hcast' : ((a.castSucc.val : ℕ) : ℤ) = (a.val : ℤ) := rfl
    rw [hcast, hcast']
    by_cases h1 : b ≤ (a.val : ℤ)
    · have h1m : b ∈ Set.Iic (a.val : ℤ) := h1
      have h2 : b ∉ ({((a.val + 1 : ℕ) : ℤ)} : Set ℤ) := by simp only [Set.mem_singleton_iff]; omega
      have h3 : b ∈ Set.Iic ((a.val + 1 : ℕ) : ℤ) := by simp only [Set.mem_Iic]; omega
      rw [Set.indicator_of_mem h1m, Set.indicator_of_notMem h2, Set.indicator_of_mem h3]; ring
    · have h1n : b ∉ Set.Iic (a.val : ℤ) := h1
      by_cases h2 : b = ((a.val + 1 : ℕ) : ℤ)
      · have h2m : b ∈ ({((a.val + 1 : ℕ) : ℤ)} : Set ℤ) := h2
        have h3 : b ∈ Set.Iic ((a.val + 1 : ℕ) : ℤ) := by simp only [Set.mem_Iic]; omega
        rw [Set.indicator_of_notMem h1n, Set.indicator_of_mem h2m, Set.indicator_of_mem h3]; ring
      · have h2n : b ∉ ({((a.val + 1 : ℕ) : ℤ)} : Set ℤ) := h2
        have h3 : b ∉ Set.Iic ((a.val + 1 : ℕ) : ℤ) := by simp only [Set.mem_Iic]; omega
        rw [Set.indicator_of_notMem h1n, Set.indicator_of_notMem h2n, Set.indicator_of_notMem h3]; ring

lemma clampWindow_prefixFDP {f : ℝ → ℝ} {M : MechanismZ} (hM : IsPrefixFDPZ f M) (n : ℕ) :
    IsPrefixFDP f (clampWindow M n) := by
  intro i a
  rw [clampWindow_rowCDF, clampWindow_rowCDF]
  have hcast : (i.succ.val : ℤ) = (i.castSucc.val : ℤ) + 1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  rw [hcast]
  exact hM (i.castSucc.val : ℤ) (a.val : ℤ)

/-- Clamping outputs to `[0, n]` never increases symmetric monotone loss for any `i ∈ {0, …, n}`. -/
lemma clampWindow_risk_le {M : MechanismZ} {n : ℕ} {ℓ : ℕ → ℝ}
    (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ) (i : Fin (n + 1))
    (hsum : Summable (fun b : ℤ => ℓ ((i.val : ℤ) - b).natAbs * M.prob (i.val : ℤ) b)) :
    mechRisk (symmLoss n ℓ hℓ_mono).L (clampWindow M n) i ≤ mechRiskZ ℓ M (i.val : ℤ) := by
  have hℓ_nn : ∀ k : ℕ, 0 ≤ ℓ k := fun k => by rw [← hℓ0]; exact hℓ_mono (Nat.zero_le k)
  by_cases hn : n = 0
  · subst hn
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    unfold mechRisk symmLoss
    dsimp only
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, sub_self, Int.natAbs_zero, hℓ0, zero_mul]
    exact tsum_nonneg fun b => mul_nonneg (hℓ_nn _) (M.nonneg _ b)
  · let clampZ : ℤ → ℕ := fun b => if b ≤ 0 then 0 else if (n : ℤ) ≤ b then n else b.toNat
    have hdist_le : ∀ b : ℤ, ((i.val : ℤ) - (clampZ b : ℤ)).natAbs ≤ ((i.val : ℤ) - b).natAbs := by
      intro b
      have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
      dsimp only [clampZ]
      split_ifs <;> omega
    have hsum_clamp : Summable (fun b : ℤ =>
        ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b) :=
      Summable.of_nonneg_of_le
        (fun b => mul_nonneg (hℓ_nn _) (M.nonneg _ b))
        (fun b => mul_le_mul_of_nonneg_right (hℓ_mono (hdist_le b)) (M.nonneg _ b))
        hsum
    have hmech_eq : mechRisk (symmLoss n ℓ hℓ_mono).L (clampWindow M n) i =
        ∑' b : ℤ, ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b := by
      have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
        intro h; have := congrArg Fin.val h; simp at this; exact hn this.symm
      let S_int : Finset (Fin (n + 1)) := (Finset.univ.erase 0).erase (Fin.last n)
      unfold mechRisk symmLoss
      dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have hmem_last : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
        Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem_last]
      have hterm0 : ℓ ((i.val : ℤ) - ((0 : Fin (n + 1)).val : ℤ)).natAbs * (clampWindow M n).prob i 0 =
          ∑' b : ℤ, (Set.Iic (0 : ℤ)).indicator
            (fun b => ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b) b := by
        simp only [clampWindow, hn, Fin.val_zero, ↓reduceIte]
        rw [← tsum_mul_left]
        congr 1; ext b
        by_cases hb : b ≤ 0
        · have hbm : b ∈ Set.Iic (0 : ℤ) := hb
          rw [Set.indicator_of_mem hbm, Set.indicator_of_mem hbm]
          simp [clampZ, hb]
        · have hbn : b ∉ Set.Iic (0 : ℤ) := hb
          rw [Set.indicator_of_notMem hbn, Set.indicator_of_notMem hbn, mul_zero]
      have htermn : ℓ ((i.val : ℤ) - ((Fin.last n).val : ℤ)).natAbs * (clampWindow M n).prob i (Fin.last n) =
          ∑' b : ℤ, (Set.Ici (n : ℤ)).indicator
            (fun b => ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b) b := by
        simp only [clampWindow, hn, Fin.val_last, ↓reduceIte]
        rw [← tsum_mul_left]
        congr 1; ext b
        by_cases hb : (n : ℤ) ≤ b
        · have hbm : b ∈ Set.Ici (n : ℤ) := hb
          have hnot0 : ¬(b ≤ 0) := by omega
          rw [Set.indicator_of_mem hbm, Set.indicator_of_mem hbm]
          simp [clampZ, hb, hnot0]
        · have hbn : b ∉ Set.Ici (n : ℤ) := hb
          rw [Set.indicator_of_notMem hbn, Set.indicator_of_notMem hbn, mul_zero]
      have hterm_int : ∑ a ∈ S_int, ℓ ((i.val : ℤ) - (a.val : ℤ)).natAbs * (clampWindow M n).prob i a =
          ∑' b : ℤ, ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ)).indicator
            (fun b => ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b) b := by
        rw [tsum_eq_sum (s := Finset.Icc (1 : ℤ) ((n : ℤ) - 1))]
        · refine Finset.sum_bij (fun a _ => (a.val : ℤ)) ?_ ?_ ?_ ?_
          · intro a ha
            simp only [S_int, Finset.mem_erase, Finset.mem_univ, and_true] at ha
            have ha0 : a.val ≠ 0 := fun h => ha.2 (Fin.ext h)
            have han : a.val ≠ n := fun h => ha.1 (Fin.ext h)
            have halt := a.isLt
            simp only [Finset.mem_Icc]; omega
          · intro a₁ _ a₂ _ h; ext; omega
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            rcases hk with ⟨hk1, hk2⟩
            refine ⟨⟨k.toNat, by omega⟩, ?_, by dsimp only; omega⟩
            simp only [S_int, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · have := congrArg Fin.val h; simp at this; omega
            · have := congrArg Fin.val h; simp at this; omega
          · intro a ha
            simp only [S_int, Finset.mem_erase, Finset.mem_univ, and_true] at ha
            have ha0 : a.val ≠ 0 := fun h => ha.2 (Fin.ext h)
            have han : a.val ≠ n := fun h => ha.1 (Fin.ext h)
            have halt := a.isLt
            have hmem : (a.val : ℤ) ∈ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
              simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            rw [Set.indicator_of_mem hmem]
            have hnot0 : ¬((a.val : ℤ) ≤ 0) := by omega
            have hnotn : ¬((n : ℤ) ≤ (a.val : ℤ)) := by omega
            simp only [clampWindow, clampZ, hn, ha0, han, hnot0, hnotn,
              Int.toNat_natCast, ↓reduceIte]
        · intro k hk
          rw [Set.indicator_of_notMem (by simpa using hk)]
      have hs1 : Summable ((Set.Iic (0 : ℤ)).indicator
          (fun b => ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b)) :=
        Summable.of_nonneg_of_le
          (fun b => Set.indicator_nonneg (fun j _ => mul_nonneg (hℓ_nn _) (M.nonneg _ j)) b)
          (fun b => Set.indicator_le_self' (fun j _ => mul_nonneg (hℓ_nn _) (M.nonneg _ j)) b)
          hsum_clamp
      have hs2 : Summable ((Set.Ici (n : ℤ)).indicator
          (fun b => ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b)) :=
        Summable.of_nonneg_of_le
          (fun b => Set.indicator_nonneg (fun j _ => mul_nonneg (hℓ_nn _) (M.nonneg _ j)) b)
          (fun b => Set.indicator_le_self' (fun j _ => mul_nonneg (hℓ_nn _) (M.nonneg _ j)) b)
          hsum_clamp
      have hs3 : Summable (((Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ)).indicator
          (fun b => ℓ ((i.val : ℤ) - (clampZ b : ℤ)).natAbs * M.prob (i.val : ℤ) b)) :=
        Summable.of_nonneg_of_le
          (fun b => Set.indicator_nonneg (fun j _ => mul_nonneg (hℓ_nn _) (M.nonneg _ j)) b)
          (fun b => Set.indicator_le_self' (fun j _ => mul_nonneg (hℓ_nn _) (M.nonneg _ j)) b)
          hsum_clamp
      rw [hterm0, htermn, hterm_int, ← hs2.tsum_add hs3, ← hs1.tsum_add (hs2.add hs3)]
      congr 1; ext b
      by_cases h1 : b ≤ 0
      · have h1m : b ∈ Set.Iic (0 : ℤ) := h1
        have h2 : b ∉ Set.Ici (n : ℤ) := by simp only [Set.mem_Ici]; omega
        have h3 : b ∉ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
          simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        rw [Set.indicator_of_mem h1m, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]; ring
      · have h1n : b ∉ Set.Iic (0 : ℤ) := h1
        by_cases h2 : (n : ℤ) ≤ b
        · have h2m : b ∈ Set.Ici (n : ℤ) := h2
          have h3 : b ∉ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          rw [Set.indicator_of_notMem h1n, Set.indicator_of_mem h2m, Set.indicator_of_notMem h3]; ring
        · have h2n : b ∉ Set.Ici (n : ℤ) := h2
          have h3 : b ∈ (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
            simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          rw [Set.indicator_of_notMem h1n, Set.indicator_of_notMem h2n, Set.indicator_of_mem h3]; ring
    rw [hmech_eq]
    exact hsum_clamp.tsum_le_tsum
      (fun b => mul_le_mul_of_nonneg_right (hℓ_mono (hdist_le b)) (M.nonneg _ b)) hsum

/-- The single loss-independent midpoint-rounded CND mechanism `⌊i + N + 1/2⌋` on `ℤ`:
`prob i a = F((a - i) + 1/2) - F((a - i) - 1/2)`. -/
noncomputable def roundedCNDMech {T : TradeOffFn} (N : CanonicalNoiseCDF T) : MechanismZ where
  prob i a := N.F (((a - i : ℤ) : ℝ) + 1 / 2) - N.F (((a - i : ℤ) : ℝ) - 1 / 2)
  nonneg i a := by
    linarith [N.monotone_F (by linarith : (((a - i : ℤ) : ℝ) - 1 / 2) ≤ (((a - i : ℤ) : ℝ) + 1 / 2))]
  hasSum_one i := by
    have hnonneg : ∀ a : ℤ, 0 ≤ N.F (((a - i : ℤ) : ℝ) + 1 / 2) - N.F (((a - i : ℤ) : ℝ) - 1 / 2) :=
      fun a => by linarith [N.monotone_F (by linarith : (((a - i : ℤ) : ℝ) - 1 / 2) ≤ (((a - i : ℤ) : ℝ) + 1 / 2))]
    have htele : ∀ (a b : ℤ), a ≤ b →
        ∑ k ∈ Finset.Icc a b, (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) =
          N.F (((b - i : ℤ) : ℝ) + 1 / 2) - N.F (((a - i : ℤ) : ℝ) - 1 / 2) := by
      intro a b hab
      have haux : ∀ (d : ℕ) (a : ℤ),
          ∑ k ∈ Finset.Icc a (a + d),
            (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) =
            N.F ((((a + d : ℤ) - i : ℤ) : ℝ) + 1 / 2) - N.F (((a - i : ℤ) : ℝ) - 1 / 2) := by
        intro d
        induction d with
        | zero => intro a; simp
        | succ d ih =>
          intro a
          have hset : Finset.Icc a (a + (d + 1 : ℕ)) =
              insert (a + (d + 1 : ℕ)) (Finset.Icc a (a + d)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih a]
          have hcast : (((a + (d + 1 : ℕ) - i : ℤ) : ℝ) - 1 / 2) =
              (((a + d - i : ℤ) : ℝ) + 1 / 2) := by push_cast; ring
          rw [hcast]; ring
      have hd : b = a + ((b - a).toNat : ℤ) := by omega
      have h := haux (b - a).toNat a
      rwa [← hd] at h
    have hsum_le1 : ∀ s : Finset ℤ,
        ∑ k ∈ s, (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) ≤ 1 := by
      intro s
      let K : ℕ := s.sup (fun k => (k - i).natAbs)
      have hsub : s ⊆ Finset.Icc (i - K) (i + K) := by
        intro k hk
        have hle : (k - i).natAbs ≤ K := Finset.le_sup (f := fun k => (k - i).natAbs) hk
        simp only [Finset.mem_Icc]; omega
      have h1 : N.F ((((i + K : ℤ) - i : ℤ) : ℝ) + 1 / 2) ≤ 1 := (N.mem_Icc_F _).2
      have h2 : 0 ≤ N.F ((((i - K : ℤ) - i : ℤ) : ℝ) - 1 / 2) := (N.mem_Icc_F _).1
      calc ∑ k ∈ s, (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2))
          ≤ ∑ k ∈ Finset.Icc (i - K) (i + K),
              (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnonneg k
        _ = N.F ((((i + K : ℤ) - i : ℤ) : ℝ) + 1 / 2) - N.F ((((i - K : ℤ) - i : ℤ) : ℝ) - 1 / 2) :=
            htele _ _ (by omega)
        _ ≤ 1 := by linarith
    have hsumm : Summable (fun k : ℤ => N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) :=
      summable_of_sum_le hnonneg hsum_le1
    have hle1 : ∑' k : ℤ, (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) ≤ 1 :=
      hsumm.tsum_le_of_sum_le hsum_le1
    have hge1 : 1 ≤ ∑' k : ℤ, (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) := by
      have ht : Tendsto (fun K : ℕ => N.F ((K : ℝ) + 1 / 2) - N.F (-(K : ℝ) - 1 / 2)) atTop (nhds (1 - 0)) :=
        (N.tendsto_top.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub
          (N.tendsto_bot.comp ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_add
            tendsto_const_nhds))
      rw [sub_zero] at ht
      refine le_of_tendsto ht (Filter.Eventually.of_forall fun K => ?_)
      have h1 := htele (i - K) (i + K) (by omega)
      have hcast1 : ((((i + K : ℤ) - i : ℤ) : ℝ) + 1 / 2) = (K : ℝ) + 1 / 2 := by push_cast; ring
      have hcast2 : ((((i - K : ℤ) - i : ℤ) : ℝ) - 1 / 2) = -(K : ℝ) - 1 / 2 := by push_cast; ring
      rw [hcast1, hcast2] at h1
      rw [← h1]
      exact hsumm.sum_le_tsum (Finset.Icc (i - K) (i + K)) fun k _ => hnonneg k
    have heq1 : ∑' k : ℤ, (N.F (((k - i : ℤ) : ℝ) + 1 / 2) - N.F (((k - i : ℤ) : ℝ) - 1 / 2)) = 1 :=
      le_antisymm hle1 hge1
    have hhas := hsumm.hasSum
    rwa [heq1] at hhas

lemma roundedCNDMech_rowCDFZ {T : TradeOffFn} (N : CanonicalNoiseCDF T) (i a : ℤ) :
    rowCDFZ (roundedCNDMech N) i a = N.F (((a - i : ℤ) : ℝ) + 1 / 2) := by
  unfold rowCDFZ
  have hsumm := (roundedCNDMech N).summable_indicator i (Set.Iic a)
  have htele : ∀ (K : ℕ),
      ∑ k ∈ Finset.Icc (a - K) a, (roundedCNDMech N).prob i k =
        N.F (((a - i : ℤ) : ℝ) + 1 / 2) - N.F ((((a - K : ℤ) - i : ℤ) : ℝ) - 1 / 2) := by
    intro K
    induction K with
    | zero => simp [roundedCNDMech]
    | succ K ih =>
      have hset : Finset.Icc (a - (K + 1 : ℕ)) a =
          insert (a - (K + 1 : ℕ)) (Finset.Icc (a - K) a) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      unfold roundedCNDMech; dsimp only
      have hcast : (((a - (K + 1 : ℕ) - i : ℤ) : ℝ) + 1 / 2) =
          (((a - K - i : ℤ) : ℝ) - 1 / 2) := by push_cast; ring
      rw [hcast]; ring
  have hle : ∑' b : ℤ, (Set.Iic a).indicator ((roundedCNDMech N).prob i) b ≤
      N.F (((a - i : ℤ) : ℝ) + 1 / 2) := by
    refine hsumm.tsum_le_of_sum_le fun s => ?_
    let s' := s.filter (fun k => k ≤ a)
    have hs_eq : ∑ k ∈ s, (Set.Iic a).indicator ((roundedCNDMech N).prob i) k =
        ∑ k ∈ s', (roundedCNDMech N).prob i k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ a
      · have hkm : k ∈ Set.Iic a := hk
        rw [Set.indicator_of_mem hkm]; simp [hk]
      · have hkn : k ∉ Set.Iic a := hk
        rw [Set.indicator_of_notMem hkn]; simp [hk]
    rw [hs_eq]
    let K : ℕ := s'.sup (fun k => (a - k).natAbs)
    have hsub : s' ⊆ Finset.Icc (a - K) a := by
      intro k hk
      have hleK : (a - k).natAbs ≤ K := Finset.le_sup (f := fun k => (a - k).natAbs) hk
      have hka : k ≤ a := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_Icc]; omega
    have hnn_F : 0 ≤ N.F ((((a - K : ℤ) - i : ℤ) : ℝ) - 1 / 2) := (N.mem_Icc_F _).1
    calc ∑ k ∈ s', (roundedCNDMech N).prob i k
        ≤ ∑ k ∈ Finset.Icc (a - K) a, (roundedCNDMech N).prob i k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (roundedCNDMech N).nonneg i k
      _ = N.F (((a - i : ℤ) : ℝ) + 1 / 2) - N.F ((((a - K : ℤ) - i : ℤ) : ℝ) - 1 / 2) := htele K
      _ ≤ N.F (((a - i : ℤ) : ℝ) + 1 / 2) := by linarith
  have hge : N.F (((a - i : ℤ) : ℝ) + 1 / 2) ≤
      ∑' b : ℤ, (Set.Iic a).indicator ((roundedCNDMech N).prob i) b := by
    have ht : Tendsto (fun K : ℕ =>
        N.F (((a - i : ℤ) : ℝ) + 1 / 2) - N.F ((((a - K : ℤ) - i : ℤ) : ℝ) - 1 / 2)) atTop
        (nhds (N.F (((a - i : ℤ) : ℝ) + 1 / 2) - 0)) := by
      refine tendsto_const_nhds.sub (N.tendsto_bot.comp ?_)
      have hrew : (fun K : ℕ => (((a - K : ℤ) - i : ℤ) : ℝ) - 1 / 2) =
          fun K : ℕ => -(K : ℝ) + (((a - i : ℤ) : ℝ) - 1 / 2) := by
        ext K; push_cast; ring
      rw [hrew]
      exact (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_add tendsto_const_nhds
    rw [sub_zero] at ht
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun K => ?_)
    rw [← htele K]
    have hcongr : ∑ k ∈ Finset.Icc (a - K) a, (roundedCNDMech N).prob i k =
        ∑ k ∈ Finset.Icc (a - K) a, (Set.Iic a).indicator ((roundedCNDMech N).prob i) k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hka : k ∈ Set.Iic a := (Finset.mem_Icc.mp hk).2
      rw [Set.indicator_of_mem hka]
    rw [hcongr]
    exact hsumm.sum_le_tsum (Finset.Icc (a - K) a) fun k _ =>
      Set.indicator_nonneg (fun j _ => (roundedCNDMech N).nonneg i j) k
  exact le_antisymm hle hge

/-- The midpoint-rounded CND mechanism `roundedCNDMech N` satisfies prefix-`f`-DP on `ℤ`. -/
theorem roundedCNDMech_prefixFDPZ {T : TradeOffFn} (N : CanonicalNoiseCDF T) :
    IsPrefixFDPZ T.f (roundedCNDMech N) := by
  intro i a
  rw [roundedCNDMech_rowCDFZ, roundedCNDMech_rowCDFZ]
  have hshift : (((a - (i + 1) : ℤ) : ℝ) + 1 / 2) = (((a - i : ℤ) : ℝ) + 1 / 2) - 1 := by
    push_cast; ring
  constructor
  · have h := N.cnd_ge_ext ((((a - i : ℤ) : ℝ) + 1 / 2 : ℝ) : EReal)
    rw [shiftEReal_coe] at h
    change T.f (1 - N.F (((a - i : ℤ) : ℝ) + 1 / 2)) ≤ N.F ((((a - i : ℤ) : ℝ) + 1 / 2) + -1) at h
    rwa [show (((a - i : ℤ) : ℝ) + 1 / 2) + -1 = (((a - (i + 1) : ℤ) : ℝ) + 1 / 2) by linarith] at h
  · have h := N.cnd_symm_ge_ext ((((a - (i + 1) : ℤ) : ℝ) + 1 / 2 : ℝ) : EReal)
    rw [shiftEReal_coe] at h
    change T.f (N.F (((a - (i + 1) : ℤ) : ℝ) + 1 / 2)) ≤
      1 - N.F ((((a - (i + 1) : ℤ) : ℝ) + 1 / 2) + 1) at h
    rwa [show (((a - (i + 1) : ℤ) : ℝ) + 1 / 2) + 1 = (((a - i : ℤ) : ℝ) + 1 / 2) by linarith] at h

/-- Partial Abel summation upper bound for the risk of `roundedCNDMech N` on `[-K, K]`. -/
lemma roundedCNDMech_partial_risk_le {T : TradeOffFn} (N : CanonicalNoiseCDF T)
    {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ) (i : ℤ) (K : ℕ) :
    ∑ b ∈ Finset.Icc (i - K) (i + K), ℓ (i - b).natAbs * (roundedCNDMech N).prob i b ≤
      ∑ m ∈ Finset.Icc 1 K, (ℓ m - ℓ (m - 1)) * (2 * N.F (-(m : ℝ) + 1 / 2)) := by
  have hℓ_nn : ∀ k : ℕ, 0 ≤ ℓ k := fun k => by rw [← hℓ0]; exact hℓ_mono (Nat.zero_le k)
  have hexact : ∀ K : ℕ,
      ∑ b ∈ Finset.Icc (i - K) (i + K), ℓ (i - b).natAbs * (roundedCNDMech N).prob i b =
        (∑ m ∈ Finset.Icc 1 K, (ℓ m - ℓ (m - 1)) * (2 * N.F (-(m : ℝ) + 1 / 2))) -
          ℓ K * (2 * N.F (-(K : ℝ) - 1 / 2)) := by
    intro K
    induction K with
    | zero =>
      simp [hℓ0]
    | succ K ih =>
      have hset : Finset.Icc (i - (K + 1 : ℕ)) (i + (K + 1 : ℕ)) =
          insert (i - (K + 1 : ℕ)) (insert (i + (K + 1 : ℕ)) (Finset.Icc (i - K) (i + K))) := by
        ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : i - (K + 1 : ℕ) ∉ insert (i + (K + 1 : ℕ)) (Finset.Icc (i - K) (i + K)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : i + (K + 1 : ℕ) ∉ Finset.Icc (i - K) (i + K) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
      have hIcc_succ : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_succ, Finset.sum_insert (by simp)]
      have habs1 : (i - (i - (K + 1 : ℕ))).natAbs = K + 1 := by omega
      have habs2 : (i - (i + (K + 1 : ℕ))).natAbs = K + 1 := by omega
      rw [habs1, habs2]
      have hp1 : (roundedCNDMech N).prob i (i - (K + 1 : ℕ)) =
          N.F (-((K + 1 : ℕ) : ℝ) + 1 / 2) - N.F (-((K + 1 : ℕ) : ℝ) - 1 / 2) := by
        unfold roundedCNDMech; dsimp only
        have h1 : (((i - (K + 1 : ℕ) - i : ℤ) : ℝ) + 1 / 2) = -((K + 1 : ℕ) : ℝ) + 1 / 2 := by
          push_cast; ring
        have h2 : (((i - (K + 1 : ℕ) - i : ℤ) : ℝ) - 1 / 2) = -((K + 1 : ℕ) : ℝ) - 1 / 2 := by
          push_cast; ring
        rw [h1, h2]
      have hp2 : (roundedCNDMech N).prob i (i + (K + 1 : ℕ)) =
          N.F (-((K + 1 : ℕ) : ℝ) + 1 / 2) - N.F (-((K + 1 : ℕ) : ℝ) - 1 / 2) := by
        unfold roundedCNDMech; dsimp only
        have h1 : (((i + (K + 1 : ℕ) - i : ℤ) : ℝ) + 1 / 2) = -(-((K + 1 : ℕ) : ℝ) - 1 / 2) := by
          push_cast; ring
        have h2 : (((i + (K + 1 : ℕ) - i : ℤ) : ℝ) - 1 / 2) = -(-((K + 1 : ℕ) : ℝ) + 1 / 2) := by
          push_cast; ring
        rw [h1, h2, N.symm_F, N.symm_F]; ring
      rw [hp1, hp2]
      have hK1 : -((K + 1 : ℕ) : ℝ) + 1 / 2 = -(K : ℝ) - 1 / 2 := by push_cast; ring
      have hsub : K + 1 - 1 = K := by omega
      rw [hsub, hK1]
      ring
  rw [hexact K]
  have hF_nn : 0 ≤ N.F (-(K : ℝ) - 1 / 2) := (N.mem_Icc_F _).1
  have htail_nn : 0 ≤ ℓ K * (2 * N.F (-(K : ℝ) - 1 / 2)) :=
    mul_nonneg (hℓ_nn K) (by linarith)
  linarith

/-- Helper: finite sum of convergent sequences converges to the sum of limits. -/
lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
      ext n; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Simultaneous Loss-Independent Minimax Universal Optimality over `ℤ`
(`simultaneous_minimax_universal_optimality_Z`)**:
For ANY symmetric unimodal `CanonicalNoiseCDF`, the SINGLE loss-independent midpoint-rounded
CND mechanism `roundedCNDMech N` satisfies prefix-`f`-DP on `ℤ` and simultaneously achieves
minimax risk `≤ B` for EVERY symmetric monotone loss `ℓ` (`ℓ 0 = 0`, `Monotone ℓ`, bounded or
unbounded — including `L_1`, `L_2^2`, and all ball/Huber losses!) and EVERY non-oblivious
prefix-`f`-DP mechanism `M` on `ℤ` with worst-case risk `≤ B`. -/
theorem simultaneous_minimax_universal_optimality_Z {T : TradeOffFn} (N : CanonicalNoiseCDF T)
    (hConc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) N.F)
    {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ)
    (M : MechanismZ) (hM : IsPrefixFDPZ T.f M) {B : ℝ}
    (hB : ∀ i : ℤ, Summable (fun b : ℤ => ℓ (i - b).natAbs * M.prob i b) ∧ mechRiskZ ℓ M i ≤ B) :
    IsPrefixFDPZ T.f (roundedCNDMech N) ∧
    ∀ i : ℤ,
      Summable (fun b : ℤ => ℓ (i - b).natAbs * (roundedCNDMech N).prob i b) ∧
      mechRiskZ ℓ (roundedCNDMech N) i ≤ B := by
  refine ⟨roundedCNDMech_prefixFDPZ N, ?_⟩
  have hℓ_nn : ∀ k : ℕ, 0 ≤ ℓ k := fun k => by rw [← hℓ0]; exact hℓ_mono (Nat.zero_le k)
  have hpartial_le_B : ∀ K : ℕ,
      ∑ m ∈ Finset.Icc 1 K, (ℓ m - ℓ (m - 1)) * (2 * N.F (-(m : ℝ) + 1 / 2)) ≤ B := by
    intro K
    have hlim : Tendsto (fun n : ℕ =>
        ∑ m ∈ Finset.Icc 1 K,
          (ℓ m - ℓ (m - 1)) * (1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1)) *
            (2 * N.F (-(m : ℝ) + 1 / 2))) atTop
        (nhds (∑ m ∈ Finset.Icc 1 K, (ℓ m - ℓ (m - 1)) * (2 * N.F (-(m : ℝ) + 1 / 2)))) := by
      refine tendsto_sum_finset (Finset.Icc 1 K) _ _ fun m _ => ?_
      have hdiv : Tendsto (fun n : ℕ => (2 * (m : ℝ) - 1) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => 1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      rw [sub_zero] at h1
      have h2 : Tendsto (fun n : ℕ =>
          (ℓ m - ℓ (m - 1)) * (1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1))) atTop
          (nhds ((ℓ m - ℓ (m - 1)) * 1)) :=
        tendsto_const_nhds.mul h1
      rw [mul_one] at h2
      exact h2.mul tendsto_const_nhds
    refine le_of_tendsto hlim ?_
    refine Filter.eventually_atTop.mpr ⟨2 * K, fun n hn => ?_⟩
    have hrate := finite_domain_minimax_rate_lower_bound N hConc hℓ0 hℓ_mono
      (clampWindow M n) (clampWindow_prefixFDP hM n)
    have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 (n / 2) :=
      Finset.Icc_subset_Icc_right (by omega)
    have hpart_le : ∑ m ∈ Finset.Icc 1 K,
        (ℓ m - ℓ (m - 1)) * (1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1)) *
          (2 * N.F (-(m : ℝ) + 1 / 2)) ≤
        ∑ m ∈ Finset.Icc 1 (n / 2),
          (ℓ m - ℓ (m - 1)) * (1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1)) *
            (2 * N.F (-(m : ℝ) + 1 / 2)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      simp only [Finset.mem_Icc] at hm
      have hd_nn : 0 ≤ ℓ m - ℓ (m - 1) := by linarith [hℓ_mono (Nat.sub_le m 1)]
      have hf_nn : 0 ≤ 2 * N.F (-(m : ℝ) + 1 / 2) := by
        have hF0 : 0 ≤ N.F (-(m : ℝ) + 1 / 2) := (N.mem_Icc_F (-(m : ℝ) + 1 / 2)).1
        linarith
      have hfac_nn : 0 ≤ 1 - (2 * (m : ℝ) - 1) / ((n : ℝ) + 1) := by
        have hnum : 2 * (m : ℝ) - 1 ≤ (n : ℝ) + 1 := by
          have : 2 * m ≤ n := by omega
          have : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hden : 0 < (n : ℝ) + 1 := by positivity
        rw [sub_nonneg, div_le_one hden]
        exact hnum
      exact mul_nonneg (mul_nonneg hd_nn hfac_nn) hf_nn
    have hmax_le_B : minimaxRisk (symmLoss n ℓ hℓ_mono).L (clampWindow M n) ≤ B := by
      unfold minimaxRisk
      refine Finset.sup'_le _ _ fun i _ => ?_
      exact le_trans (clampWindow_risk_le hℓ0 hℓ_mono i (hB (i.val : ℤ)).1) (hB (i.val : ℤ)).2
    exact le_trans hpart_le (le_trans (le_trans hrate.1 hrate.2) hmax_le_B)
  intro i
  have hfin_le_B : ∀ s : Finset ℤ,
      ∑ b ∈ s, ℓ (i - b).natAbs * (roundedCNDMech N).prob i b ≤ B := by
    intro s
    let K : ℕ := s.sup (fun b => (i - b).natAbs)
    have hsub : s ⊆ Finset.Icc (i - K) (i + K) := by
      intro b hb
      have hle : (i - b).natAbs ≤ K := Finset.le_sup (f := fun b => (i - b).natAbs) hb
      simp only [Finset.mem_Icc]; omega
    calc ∑ b ∈ s, ℓ (i - b).natAbs * (roundedCNDMech N).prob i b
        ≤ ∑ b ∈ Finset.Icc (i - K) (i + K), ℓ (i - b).natAbs * (roundedCNDMech N).prob i b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ =>
            mul_nonneg (hℓ_nn _) ((roundedCNDMech N).nonneg i b)
      _ ≤ ∑ m ∈ Finset.Icc 1 K, (ℓ m - ℓ (m - 1)) * (2 * N.F (-(m : ℝ) + 1 / 2)) :=
          roundedCNDMech_partial_risk_le N hℓ0 hℓ_mono i K
      _ ≤ B := hpartial_le_B K
  have hsumm : Summable (fun b : ℤ => ℓ (i - b).natAbs * (roundedCNDMech N).prob i b) :=
    summable_of_sum_le (fun b => mul_nonneg (hℓ_nn _) ((roundedCNDMech N).nonneg i b)) hfin_le_B
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le_B⟩

/-! ### Section 5: Explicit Instantiations for Gaussian DP, Approximate `(ε, δ)`-DP, and Pure `ε`-DP -/

/-- **Simultaneous Loss-Independent Minimax Universal Optimality over `ℤ` for `μ`-Gaussian DP**:
The single Rounded Gaussian mechanism `⌊i + 𝓝(0, 1/μ²) + 1/2⌋` simultaneously achieves minimax
optimality over `ℤ` for EVERY symmetric monotone loss `ℓ` among ALL non-oblivious prefix-`μ`-GDP
mechanisms. -/
theorem gaussian_simultaneous_minimax_Z {μ : ℝ} (hμ : 0 < μ)
    {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ)
    (M : MechanismZ) (hM : IsPrefixFDPZ (f_gdp μ) M) {B : ℝ}
    (hB : ∀ i : ℤ, Summable (fun b : ℤ => ℓ (i - b).natAbs * M.prob i b) ∧ mechRiskZ ℓ M i ≤ B) :
    IsPrefixFDPZ (f_gdp μ) (roundedCNDMech (gaussianCND hμ)) ∧
    ∀ i : ℤ,
      Summable (fun b : ℤ => ℓ (i - b).natAbs * (roundedCNDMech (gaussianCND hμ)).prob i b) ∧
      mechRiskZ ℓ (roundedCNDMech (gaussianCND hμ)) i ≤ B :=
  simultaneous_minimax_universal_optimality_Z (gaussianCND hμ) (concaveOn_Ici_gaussCDF hμ)
    hℓ0 hℓ_mono M hM hB

/-- **Simultaneous Loss-Independent Minimax Universal Optimality over `ℤ` for Approximate `(ε, δ)`-DP**:
The single Rounded Tulap / BATG mechanism `⌊i + Tulap(ε, δ) + 1/2⌋` simultaneously achieves
minimax optimality over `ℤ` for EVERY symmetric monotone loss `ℓ` among ALL non-oblivious
prefix-`(ε, δ)`-DP mechanisms. -/
theorem tulap_simultaneous_minimax_Z {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ)
    (M : MechanismZ) (hM : IsPrefixFDPZ (f_edp ε δ) M) {B : ℝ}
    (hB : ∀ i : ℤ, Summable (fun b : ℤ => ℓ (i - b).natAbs * M.prob i b) ∧ mechRiskZ ℓ M i ≤ B) :
    IsPrefixFDPZ (f_edp ε δ) (roundedCNDMech (tulapCND hε hδ0 hδ1)) ∧
    ∀ i : ℤ,
      Summable (fun b : ℤ => ℓ (i - b).natAbs * (roundedCNDMech (tulapCND hε hδ0 hδ1)).prob i b) ∧
      mechRiskZ ℓ (roundedCNDMech (tulapCND hε hδ0 hδ1)) i ≤ B :=
  simultaneous_minimax_universal_optimality_Z (tulapCND hε hδ0 hδ1)
    (concaveOn_Ici_tulapCDF hε (le_of_lt hδ0)) hℓ0 hℓ_mono M hM hB

/-- **Simultaneous Loss-Independent Minimax Universal Optimality over `ℤ` for Pure `ε`-DP**:
The single Discrete Geometric mechanism `⌊i + Tulap(ε, 0) + 1/2⌋` simultaneously achieves
minimax optimality over `ℤ` for EVERY symmetric monotone loss `ℓ` among ALL non-oblivious
prefix-`ε`-DP mechanisms. -/
theorem pure_eps_simultaneous_minimax_Z {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℕ → ℝ} (hℓ0 : ℓ 0 = 0) (hℓ_mono : Monotone ℓ)
    (M : MechanismZ) (hM : IsPrefixFDPZ (f_edp ε 0) M) {B : ℝ}
    (hB : ∀ i : ℤ, Summable (fun b : ℤ => ℓ (i - b).natAbs * M.prob i b) ∧ mechRiskZ ℓ M i ≤ B) :
    IsPrefixFDPZ (f_edp ε 0) (roundedCNDMech (tulapPureCND hε)) ∧
    ∀ i : ℤ,
      Summable (fun b : ℤ => ℓ (i - b).natAbs * (roundedCNDMech (tulapPureCND hε)).prob i b) ∧
      mechRiskZ ℓ (roundedCNDMech (tulapPureCND hε)) i ≤ B :=
  simultaneous_minimax_universal_optimality_Z (tulapPureCND hε) (concaveOn_Ici_tulapPureCDF hε)
    hℓ0 hℓ_mono M hM hB

end FDPUniversalOptimality
