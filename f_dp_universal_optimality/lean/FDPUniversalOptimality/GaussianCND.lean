module

public import FDPUniversalOptimality.CompleteClass
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
set_option autoImplicit false

namespace FDPUniversalOptimality

open Filter Topology MeasureTheory

/-! ### Section 1: Standard Normal PDF, CDF, and Quantile Function -/

/-- Standard normal probability density function `φ(t) = (2π)^{-1/2} exp(-t² / 2)`. -/
noncomputable def stdNormalPDF (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2) / 2)

lemma stdNormalPDF_pos (t : ℝ) : 0 < stdNormalPDF t := by
  unfold stdNormalPDF
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  have hexp : 0 < Real.exp (-(t ^ 2) / 2) := Real.exp_pos _
  positivity

lemma stdNormalPDF_nonneg (t : ℝ) : 0 ≤ stdNormalPDF t :=
  le_of_lt (stdNormalPDF_pos t)

lemma stdNormalPDF_continuous : Continuous stdNormalPDF := by
  unfold stdNormalPDF
  fun_prop

lemma stdNormalPDF_even (t : ℝ) : stdNormalPDF (-t) = stdNormalPDF t := by
  unfold stdNormalPDF
  ring_nf

lemma stdNormalPDF_integrable : Integrable stdNormalPDF volume := by
  have h : stdNormalPDF = fun t : ℝ =>
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; unfold stdNormalPDF; congr 2; ring
  rw [h]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

lemma integral_stdNormalPDF_eq_one : ∫ t : ℝ, stdNormalPDF t = 1 := by
  unfold stdNormalPDF
  rw [MeasureTheory.integral_const_mul]
  have h : (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t; congr 1; ring
  rw [h, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp

/-- Standard normal CDF `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, stdNormalPDF t

lemma stdNormalCDF_sub_eq_interval {a b : ℝ} (hab : a ≤ b) :
    stdNormalCDF b - stdNormalCDF a = ∫ t in a..b, stdNormalPDF t := by
  unfold stdNormalCDF
  rw [intervalIntegral.integral_of_le hab]
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc le_rfl
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    stdNormalPDF_integrable.integrableOn stdNormalPDF_integrable.integrableOn
  rw [hunion] at hadd
  linarith

lemma stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  have hsub := stdNormalCDF_sub_eq_interval (le_of_lt hab)
  rw [intervalIntegral.integral_of_le (le_of_lt hab)] at hsub
  have hpos : 0 < ∫ t in Set.Ioc a b, stdNormalPDF t := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t => stdNormalPDF_nonneg t) stdNormalPDF_integrable.integrableOn]
    have hsupp : Function.support stdNormalPDF = Set.univ := by
      ext t; simp [Function.mem_support, ne_of_gt (stdNormalPDF_pos t)]
    rw [hsupp, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  linarith

lemma stdNormalCDF_continuous : Continuous stdNormalCDF := by
  have heq : stdNormalCDF = fun x => stdNormalCDF 0 + ∫ t in (0 : ℝ)..x, stdNormalPDF t := by
    ext x
    rcases le_total 0 x with h | h
    · linarith [stdNormalCDF_sub_eq_interval h]
    · have h1 := stdNormalCDF_sub_eq_interval h
      rw [intervalIntegral.integral_symm x 0]
      linarith
  rw [heq]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => stdNormalPDF_integrable.intervalIntegrable) 0)

lemma stdNormalCDF_tendsto_top : Tendsto stdNormalCDF atTop (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ => stdNormalCDF 0 + ∫ t in (0 : ℝ)..x, stdNormalPDF t) atTop
      (nhds (stdNormalCDF 0 + ∫ t in Set.Ioi (0 : ℝ), stdNormalPDF t)) :=
    tendsto_const_nhds.add
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
        stdNormalPDF_integrable.integrableOn tendsto_id)
  have hsum : stdNormalCDF 0 + ∫ t in Set.Ioi (0 : ℝ), stdNormalPDF t = 1 := by
    unfold stdNormalCDF
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      stdNormalPDF_integrable.integrableOn stdNormalPDF_integrable.integrableOn,
      Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ, integral_stdNormalPDF_eq_one]
  rw [hsum] at h1
  refine h1.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨0, fun x hx => ?_⟩
  linarith [stdNormalCDF_sub_eq_interval hx]

lemma stdNormalCDF_symm (x : ℝ) : stdNormalCDF (-x) = 1 - stdNormalCDF x := by
  unfold stdNormalCDF
  have htot : (∫ t in Set.Iic x, stdNormalPDF t) + (∫ t in Set.Ioi x, stdNormalPDF t) = 1 := by
    rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      stdNormalPDF_integrable.integrableOn stdNormalPDF_integrable.integrableOn,
      Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ, integral_stdNormalPDF_eq_one]
  have hneg : ∫ t in Set.Iic (-x), stdNormalPDF t = ∫ t in Set.Ioi x, stdNormalPDF t := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp : ∫ t, (Set.Iio (-x)).indicator stdNormalPDF (-t) =
        ∫ t, (Set.Iio (-x)).indicator stdNormalPDF t :=
      MeasureTheory.integral_neg_eq_self ((Set.Iio (-x)).indicator stdNormalPDF) volume
    rw [← hcomp]
    congr 1; ext t
    by_cases ht : x < t
    · have ht' : -t < -x := by linarith
      simp [Set.indicator, ht, ht', stdNormalPDF_even]
    · have ht' : ¬(-t < -x) := by linarith
      simp [Set.indicator, ht, ht']
  linarith

lemma stdNormalCDF_tendsto_bot : Tendsto stdNormalCDF atBot (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 - stdNormalCDF (-x)) atBot (nhds (1 - 1)) :=
    tendsto_const_nhds.sub (stdNormalCDF_tendsto_top.comp tendsto_neg_atBot_atTop)
  rw [sub_self] at h1
  refine h1.congr fun x => ?_
  rw [stdNormalCDF_symm]; ring

lemma stdNormalCDF_mem_Ioo (x : ℝ) : stdNormalCDF x ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · have hpos : 0 < ∫ t in Set.Iic x, stdNormalPDF t := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun t => stdNormalPDF_nonneg t) stdNormalPDF_integrable.integrableOn]
      have hsupp : Function.support stdNormalPDF = Set.univ := by
        ext t; simp [Function.mem_support, ne_of_gt (stdNormalPDF_pos t)]
      rw [hsupp, Set.univ_inter]
      have hsub : Set.Ioc (x - 1) x ⊆ Set.Iic x := fun _ ht => ht.2
      exact lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by norm_num))
        (measure_mono hsub)
    exact hpos
  · have hlt : stdNormalCDF (-x) > 0 := by
      have hpos : 0 < ∫ t in Set.Iic (-x), stdNormalPDF t := by
        rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
          (ae_of_all _ fun t => stdNormalPDF_nonneg t) stdNormalPDF_integrable.integrableOn]
        have hsupp : Function.support stdNormalPDF = Set.univ := by
          ext t; simp [Function.mem_support, ne_of_gt (stdNormalPDF_pos t)]
        rw [hsupp, Set.univ_inter]
        have hsub : Set.Ioc (-x - 1) (-x) ⊆ Set.Iic (-x) := fun _ ht => ht.2
        exact lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by norm_num))
          (measure_mono hsub)
      exact hpos
    linarith [stdNormalCDF_symm x]

lemma exists_stdNormalCDF_eq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x : ℝ, stdNormalCDF x = p := by
  have ha : ∃ a : ℝ, stdNormalCDF a < p := by
    rcases Filter.eventually_atBot.mp
      ((Metric.tendsto_nhds.mp stdNormalCDF_tendsto_bot) p hp.1) with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    have hd := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt (stdNormalCDF_mem_Ioo M).1)] at hd
    exact hd
  have hb : ∃ b : ℝ, p < stdNormalCDF b := by
    rcases Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp stdNormalCDF_tendsto_top) (1 - p) (by linarith [hp.2])) with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    have hd := hM M le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by linarith [(stdNormalCDF_mem_Ioo M).2])] at hd
    linarith
  rcases ha with ⟨a, ha⟩
  rcases hb with ⟨b, hb⟩
  have hab : a ≤ b := by
    by_contra hlt
    have := stdNormalCDF_strictMono.monotone (le_of_lt (lt_of_not_ge hlt))
    linarith
  rcases intermediate_value_Icc hab stdNormalCDF_continuous.continuousOn
    ⟨le_of_lt ha, le_of_lt hb⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Standard normal quantile function `Φ⁻¹` on `(0, 1)`. -/
noncomputable def stdNormalInv (p : ℝ) : ℝ :=
  if hp : p ∈ Set.Ioo (0 : ℝ) 1 then
    Classical.choose (exists_stdNormalCDF_eq hp)
  else
    0

lemma stdNormalCDF_stdNormalInv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalCDF (stdNormalInv p) = p := by
  simp only [stdNormalInv, hp, ↓reduceDIte]
  exact Classical.choose_spec (exists_stdNormalCDF_eq hp)

lemma stdNormalInv_stdNormalCDF (x : ℝ) :
    stdNormalInv (stdNormalCDF x) = x := by
  have hmem := stdNormalCDF_mem_Ioo x
  exact stdNormalCDF_strictMono.injective (stdNormalCDF_stdNormalInv hmem)

lemma stdNormalInv_strictMonoOn : StrictMonoOn stdNormalInv (Set.Ioo (0 : ℝ) 1) := by
  intro p hp r hr hpr
  by_contra hle
  have hle' : stdNormalInv r ≤ stdNormalInv p := le_of_not_gt hle
  have hF := stdNormalCDF_strictMono.monotone hle'
  rw [stdNormalCDF_stdNormalInv hr, stdNormalCDF_stdNormalInv hp] at hF
  linarith

lemma stdNormalInv_one_sub {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalInv (1 - p) = -stdNormalInv p := by
  have hmem : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  apply stdNormalCDF_strictMono.injective
  rw [stdNormalCDF_stdNormalInv hmem, stdNormalCDF_symm, stdNormalCDF_stdNormalInv hp]

/-! ### Section 2: Gaussian DP Trade-off Function `f_gdp` and `gaussianCND` -/

/-- The `μ`-Gaussian Differential Privacy (Dong–Roth–Su) trade-off function
`G_μ(α) = Φ(Φ⁻¹(1 - α) - μ)` for `α ∈ (0, 1)`, with `G_μ(0) = 1` and `G_μ(1) = 0`. -/
noncomputable def f_gdp (μ α : ℝ) : ℝ :=
  if α ≤ 0 then 1
  else if 1 ≤ α then 0
  else stdNormalCDF (stdNormalInv (1 - α) - μ)

lemma f_gdp_zero (μ : ℝ) : f_gdp μ 0 = 1 := by
  simp [f_gdp]

lemma f_gdp_one (μ : ℝ) : f_gdp μ 1 = 0 := by
  simp [f_gdp]

lemma f_gdp_mem_Icc (μ : ℝ) : ∀ α ∈ Set.Icc (0 : ℝ) 1, f_gdp μ α ∈ Set.Icc (0 : ℝ) 1 := by
  intro α _
  unfold f_gdp
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have h := stdNormalCDF_mem_Ioo (stdNormalInv (1 - α) - μ)
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩

lemma f_gdp_antitoneOn (μ : ℝ) : AntitoneOn (f_gdp μ) (Set.Icc (0 : ℝ) 1) := by
  intro α _ β _ hαβ
  unfold f_gdp
  split_ifs with h1 h2 h3 h4 h5
  · exact le_rfl
  · linarith
  · linarith
  · exact zero_le_one
  · exact le_rfl
  · exact le_of_lt (stdNormalCDF_mem_Ioo _).1
  · exact le_of_lt (stdNormalCDF_mem_Ioo _).2
  · linarith
  · have hα_mem : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hβ_mem : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    apply stdNormalCDF_strictMono.monotone
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · linarith [stdNormalInv_strictMonoOn hβ_mem hα_mem (by linarith)]

/-- Packaged `TradeOffFn` for `μ`-Gaussian DP (`μ > 0`). -/
noncomputable def f_gdp_tradeOff (μ : ℝ) : TradeOffFn where
  f := f_gdp μ
  antitoneOn := f_gdp_antitoneOn μ
  mem_Icc := f_gdp_mem_Icc μ
  map_one := f_gdp_one μ

/-- Density `p_μ(x) = μ φ(μ x)` of `𝓝(0, 1/μ²)`. -/
noncomputable def gaussPDF (μ x : ℝ) : ℝ :=
  μ * stdNormalPDF (μ * x)

/-- CDF `F_μ(x) = Φ(μ x)` of `𝓝(0, 1/μ²)`. -/
noncomputable def gaussCDF (μ x : ℝ) : ℝ :=
  stdNormalCDF (μ * x)

lemma gaussPDF_pos {μ : ℝ} (hμ : 0 < μ) (x : ℝ) : 0 < gaussPDF μ x :=
  mul_pos hμ (stdNormalPDF_pos _)

lemma gaussPDF_nonneg {μ : ℝ} (hμ : 0 < μ) (x : ℝ) : 0 ≤ gaussPDF μ x :=
  le_of_lt (gaussPDF_pos hμ x)

lemma gaussPDF_continuous (μ : ℝ) : Continuous (gaussPDF μ) := by
  unfold gaussPDF
  exact continuous_const.mul (stdNormalPDF_continuous.comp (continuous_const.mul continuous_id))

lemma gaussPDF_integrable {μ : ℝ} (hμ : 0 < μ) : Integrable (gaussPDF μ) volume := by
  unfold gaussPDF
  exact (stdNormalPDF_integrable.comp_mul_left' (ne_of_gt hμ)).const_mul μ

lemma integral_Iic_gaussPDF {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    ∫ t in Set.Iic x, gaussPDF μ t = gaussCDF μ x := by
  unfold gaussPDF gaussCDF stdNormalCDF
  rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Iic,
    ← MeasureTheory.integral_indicator measurableSet_Iic]
  have hind : (Set.Iic x).indicator (fun t => stdNormalPDF (μ * t)) =
      fun t => (Set.Iic (μ * x)).indicator stdNormalPDF (μ * t) := by
    ext t
    by_cases ht : t ≤ x
    · have ht' : μ * t ≤ μ * x := mul_le_mul_of_nonneg_left ht (le_of_lt hμ)
      simp [Set.indicator, ht, ht']
    · have ht' : ¬(μ * t ≤ μ * x) := by
        intro h; exact ht ((mul_le_mul_iff_right₀ hμ).mp h)
      simp [Set.indicator, ht, ht']
  rw [hind, MeasureTheory.Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hμ), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hμ), one_mul]

lemma integral_gaussPDF_eq_one {μ : ℝ} (hμ : 0 < μ) :
    ∫ t : ℝ, gaussPDF μ t = 1 := by
  unfold gaussPDF
  rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hμ), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hμ),
    one_mul, integral_stdNormalPDF_eq_one]

/-- **Theorem B(4) Core**: Standard Gaussian `𝓝(0, 1/μ²)` is an exact unbounded-support
`CanonicalNoiseCDF` for `μ`-GDP (`R_ext = ⊤`). -/
noncomputable def gaussianCND {μ : ℝ} (hμ : 0 < μ) :
    CanonicalNoiseCDF (f_gdp_tradeOff μ) where
  F := gaussCDF μ
  R_ext := ⊤
  R_ext_pos := EReal.coe_lt_top 0
  continuous_F := stdNormalCDF_continuous.comp (continuous_const.mul continuous_id)
  monotone_F := fun _ _ hxy =>
    stdNormalCDF_strictMono.monotone (mul_le_mul_of_nonneg_left hxy (le_of_lt hμ))
  mem_Icc_F := fun x =>
    let h := stdNormalCDF_mem_Ioo (μ * x)
    ⟨le_of_lt h.1, le_of_lt h.2⟩
  symm_F := fun x => by
    unfold gaussCDF
    rw [mul_neg, stdNormalCDF_symm]
  tendsto_bot :=
    stdNormalCDF_tendsto_bot.comp (Filter.Tendsto.const_mul_atBot hμ tendsto_id)
  tendsto_top :=
    stdNormalCDF_tendsto_top.comp (Filter.Tendsto.const_mul_atTop hμ tendsto_id)
  eq_zero_iff := fun x => by
    have hpos := (stdNormalCDF_mem_Ioo (μ * x)).1
    simp [gaussCDF, ne_of_gt hpos]
  strictMono_support := fun x y _ _ hxy =>
    stdNormalCDF_strictMono (mul_lt_mul_of_pos_left hxy hμ)
  cnd_eq := fun x _ => by
    unfold gaussCDF f_gdp_tradeOff f_gdp
    dsimp only
    have hmem := stdNormalCDF_mem_Ioo (μ * x)
    have h1 : ¬(1 - stdNormalCDF (μ * x) ≤ 0) := by linarith [hmem.2]
    have h2 : ¬(1 ≤ 1 - stdNormalCDF (μ * x)) := by linarith [hmem.1]
    simp only [h1, h2, ↓reduceIte]
    have hsub : 1 - (1 - stdNormalCDF (μ * x)) = stdNormalCDF (μ * x) := by ring
    rw [hsub, stdNormalInv_stdNormalCDF]
    congr 1; ring

/-! ### Section 3: Full `μ`-GDP Proof via Neyman–Pearson / Gaussian MLR -/

/-- **Full `μ`-GDP Proof (`gaussian_full_gdp`)**:
For EVERY `μ > 0` and EVERY measurable test `φ : ℝ → [0, 1]` distinguishing `𝓝(0, 1/μ²)` from
`𝓝(1, 1/μ²)`, the Type II error `β = 1 - ∫ φ(x) p_μ(x - 1) dx` satisfies
`β ≥ f_gdp μ (∫ φ(x) p_μ(x) dx)`. -/
theorem gaussian_full_gdp {μ : ℝ} (hμ : 0 < μ)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bounds : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    f_gdp μ (∫ x, φ x * gaussPDF μ x) ≤ 1 - ∫ x, φ x * gaussPDF μ (x - 1) := by
  have hint0 : Integrable (fun x => φ x * gaussPDF μ x) volume := by
    refine (gaussPDF_integrable hμ).mono'
      (hφ_meas.mul (gaussPDF_continuous μ).measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bounds x).1 (gaussPDF_nonneg hμ x))]
    nlinarith [(hφ_bounds x).2, gaussPDF_nonneg hμ x]
  have hint1_raw : Integrable (fun x => gaussPDF μ (x - 1)) volume :=
    (gaussPDF_integrable hμ).comp_sub_right 1
  have hint1 : Integrable (fun x => φ x * gaussPDF μ (x - 1)) volume := by
    refine hint1_raw.mono'
      (hφ_meas.mul ((gaussPDF_continuous μ).measurable.comp
        (measurable_id.sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bounds x).1 (gaussPDF_nonneg hμ (x - 1)))]
    nlinarith [(hφ_bounds x).2, gaussPDF_nonneg hμ (x - 1)]
  set α := ∫ x, φ x * gaussPDF μ x
  have hα_ge0 : 0 ≤ α :=
    MeasureTheory.integral_nonneg fun x => mul_nonneg (hφ_bounds x).1 (gaussPDF_nonneg hμ x)
  have hα_le1 : α ≤ 1 := by
    calc α ≤ ∫ x, gaussPDF μ x :=
          MeasureTheory.integral_mono hint0 (gaussPDF_integrable hμ) fun x => by
            nlinarith [(hφ_bounds x).2, gaussPDF_nonneg hμ x]
      _ = 1 := integral_gaussPDF_eq_one hμ
  have hβ_ge0 : 0 ≤ 1 - ∫ x, φ x * gaussPDF μ (x - 1) := by
    have hle1 : ∫ x, φ x * gaussPDF μ (x - 1) ≤ 1 := by
      calc ∫ x, φ x * gaussPDF μ (x - 1)
          ≤ ∫ x, gaussPDF μ (x - 1) :=
            MeasureTheory.integral_mono hint1 hint1_raw fun x => by
              nlinarith [(hφ_bounds x).2, gaussPDF_nonneg hμ (x - 1)]
        _ = ∫ x, gaussPDF μ x := MeasureTheory.integral_sub_right_eq_self (gaussPDF μ) 1
        _ = 1 := integral_gaussPDF_eq_one hμ
    linarith
  by_cases hα0 : α = 0
  · -- If α = 0, then φ = 0 a.e. since gaussPDF μ x > 0 everywhere
    have hae : (fun x => φ x * gaussPDF μ x) =ᵐ[volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg
        (fun x => mul_nonneg (hφ_bounds x).1 (gaussPDF_nonneg hμ x)) hint0).mp hα0
    have hφ_ae : φ =ᵐ[volume] 0 := by
      filter_upwards [hae] with x hx
      have hmul : φ x * gaussPDF μ x = 0 := hx
      exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt (gaussPDF_pos hμ x))
    have hzero : ∫ x, φ x * gaussPDF μ (x - 1) = 0 := by
      have hae1 : (fun x => φ x * gaussPDF μ (x - 1)) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hφ_ae] with x hx
        simp [hx]
      rw [MeasureTheory.integral_congr_ae hae1, MeasureTheory.integral_zero]
    rw [hα0, f_gdp_zero, hzero, sub_zero]
  · by_cases hα1 : α = 1
    · rw [hα1, f_gdp_one]; exact hβ_ge0
    · -- Main case: α ∈ (0, 1) — 5-line Neyman-Pearson likelihood ratio threshold inequality
      have hα_mem : α ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hα_ge0 (Ne.symm hα0), lt_of_le_of_ne hα_le1 hα1⟩
      have h1mα_mem : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩
      set tstar := stdNormalInv (1 - α) / μ
      set c := Real.exp (μ ^ 2 * (tstar - 1 / 2))
      let ψ : ℝ → ℝ := (Set.Ioi tstar).indicator (fun _ => (1 : ℝ))
      have hψ_int0 : Integrable (fun x => ψ x * gaussPDF μ x) volume := by
        have : (fun x => ψ x * gaussPDF μ x) = (Set.Ioi tstar).indicator (gaussPDF μ) := by
          ext x; unfold ψ; by_cases hx : x ∈ Set.Ioi tstar <;> simp [hx]
        rw [this]
        exact (gaussPDF_integrable hμ).indicator measurableSet_Ioi
      have hψ_int1 : Integrable (fun x => ψ x * gaussPDF μ (x - 1)) volume := by
        have : (fun x => ψ x * gaussPDF μ (x - 1)) =
            (Set.Ioi tstar).indicator (fun x => gaussPDF μ (x - 1)) := by
          ext x; unfold ψ; by_cases hx : x ∈ Set.Ioi tstar <;> simp [hx]
        rw [this]
        exact hint1_raw.indicator measurableSet_Ioi
      -- Compute ∫ ψ(x) p_μ(x) dx = α
      have hψ_alpha : ∫ x, ψ x * gaussPDF μ x = α := by
        have h1 : (fun x => ψ x * gaussPDF μ x) = (Set.Ioi tstar).indicator (gaussPDF μ) := by
          ext x; unfold ψ; by_cases hx : x ∈ Set.Ioi tstar <;> simp [hx]
        rw [h1, MeasureTheory.integral_indicator measurableSet_Ioi]
        have htot : (∫ x in Set.Iic tstar, gaussPDF μ x) + (∫ x in Set.Ioi tstar, gaussPDF μ x) = 1 := by
          rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            (gaussPDF_integrable hμ).integrableOn (gaussPDF_integrable hμ).integrableOn,
            Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ, integral_gaussPDF_eq_one hμ]
        rw [integral_Iic_gaussPDF hμ tstar] at htot
        have hval : gaussCDF μ tstar = 1 - α := by
          unfold gaussCDF
          dsimp only [tstar]
          rw [mul_div_cancel₀ _ (ne_of_gt hμ), stdNormalCDF_stdNormalInv h1mα_mem]
        linarith
      -- Compute 1 - ∫ ψ(x) p_μ(x - 1) dx = f_gdp μ α
      have hψ_beta : 1 - ∫ x, ψ x * gaussPDF μ (x - 1) = f_gdp μ α := by
        have h1 : (fun x => ψ x * gaussPDF μ (x - 1)) =
            (Set.Ioi tstar).indicator (fun x => gaussPDF μ (x - 1)) := by
          ext x; unfold ψ; by_cases hx : x ∈ Set.Ioi tstar <;> simp [hx]
        rw [h1, MeasureTheory.integral_indicator measurableSet_Ioi]
        have htot : (∫ x in Set.Iic tstar, gaussPDF μ (x - 1)) +
            (∫ x in Set.Ioi tstar, gaussPDF μ (x - 1)) = 1 := by
          rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hint1_raw.integrableOn hint1_raw.integrableOn, Set.Iic_union_Ioi,
            MeasureTheory.setIntegral_univ,
            MeasureTheory.integral_sub_right_eq_self (gaussPDF μ) 1,
            integral_gaussPDF_eq_one hμ]
        have hshift : ∫ x in Set.Iic tstar, gaussPDF μ (x - 1) = gaussCDF μ (tstar - 1) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Iic, ← integral_Iic_gaussPDF hμ,
            ← MeasureTheory.integral_indicator measurableSet_Iic]
          have hind : (Set.Iic tstar).indicator (fun x => gaussPDF μ (x - 1)) =
              fun x => (Set.Iic (tstar - 1)).indicator (gaussPDF μ) (x - 1) := by
            ext x
            by_cases hx : x ≤ tstar
            · have hx' : x - 1 ≤ tstar - 1 := by linarith
              simp [Set.indicator, hx, hx']
            · have hx' : ¬(x - 1 ≤ tstar - 1) := by linarith
              simp [Set.indicator, hx, hx']
          rw [hind]
          exact MeasureTheory.integral_sub_right_eq_self
            ((Set.Iic (tstar - 1)).indicator (gaussPDF μ)) 1
        have hfgdp : f_gdp μ α = gaussCDF μ (tstar - 1) := by
          unfold f_gdp gaussCDF
          have hnot0 : ¬(α ≤ 0) := not_le.mpr hα_mem.1
          have hnot1 : ¬(1 ≤ α) := not_le.mpr hα_mem.2
          simp only [hnot0, hnot1, ↓reduceIte]
          congr 1
          dsimp only [tstar]
          rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hμ), mul_one]
        linarith
      -- Pointwise Neyman-Pearson likelihood ratio inequality
      have hlr : ∀ x : ℝ, gaussPDF μ (x - 1) = Real.exp (μ ^ 2 * (x - 1 / 2)) * gaussPDF μ x := by
        intro x
        unfold gaussPDF stdNormalPDF
        have hexp : Real.exp (-((μ * (x - 1)) ^ 2) / 2) =
            Real.exp (μ ^ 2 * (x - 1 / 2)) * Real.exp (-((μ * x) ^ 2) / 2) := by
          rw [← Real.exp_add]
          congr 1; ring
        rw [hexp]; ring
      have hpt : ∀ x : ℝ,
          0 ≤ (ψ x - φ x) * (gaussPDF μ (x - 1) - c * gaussPDF μ x) := by
        intro x
        rw [hlr x]
        have hfac : Real.exp (μ ^ 2 * (x - 1 / 2)) * gaussPDF μ x - c * gaussPDF μ x =
            (Real.exp (μ ^ 2 * (x - 1 / 2)) - Real.exp (μ ^ 2 * (tstar - 1 / 2))) *
              gaussPDF μ x := by
          dsimp only [c]; ring
        rw [hfac]
        have hp : 0 < gaussPDF μ x := gaussPDF_pos hμ x
        have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
        by_cases hx : tstar < x
        · have hψ1 : ψ x = 1 := by simp [ψ, hx]
          have h1 : 0 ≤ ψ x - φ x := by linarith [(hφ_bounds x).2]
          have h2 : 0 ≤ Real.exp (μ ^ 2 * (x - 1 / 2)) - Real.exp (μ ^ 2 * (tstar - 1 / 2)) := by
            have : μ ^ 2 * (tstar - 1 / 2) ≤ μ ^ 2 * (x - 1 / 2) := by nlinarith
            linarith [Real.exp_le_exp.mpr this]
          exact mul_nonneg h1 (mul_nonneg h2 (le_of_lt hp))
        · have hψ0 : ψ x = 0 := by simp [ψ, hx]
          have h1 : ψ x - φ x ≤ 0 := by linarith [(hφ_bounds x).1]
          have h2 : Real.exp (μ ^ 2 * (x - 1 / 2)) - Real.exp (μ ^ 2 * (tstar - 1 / 2)) ≤ 0 := by
            have hxle : x ≤ tstar := le_of_not_gt hx
            have : μ ^ 2 * (x - 1 / 2) ≤ μ ^ 2 * (tstar - 1 / 2) := by nlinarith
            linarith [Real.exp_le_exp.mpr this]
          have h3 : (Real.exp (μ ^ 2 * (x - 1 / 2)) - Real.exp (μ ^ 2 * (tstar - 1 / 2))) *
              gaussPDF μ x ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h2 (le_of_lt hp)
          exact mul_nonneg_of_nonpos_of_nonpos h1 h3
      have hnp_nonneg : 0 ≤ ∫ x, (ψ x - φ x) * (gaussPDF μ (x - 1) - c * gaussPDF μ x) :=
        MeasureTheory.integral_nonneg hpt
      have hnp_eval : ∫ x, (ψ x - φ x) * (gaussPDF μ (x - 1) - c * gaussPDF μ x) =
          (∫ x, ψ x * gaussPDF μ (x - 1)) - (∫ x, φ x * gaussPDF μ (x - 1)) -
            c * ((∫ x, ψ x * gaussPDF μ x) - (∫ x, φ x * gaussPDF μ x)) := by
        have hrew : (fun x => (ψ x - φ x) * (gaussPDF μ (x - 1) - c * gaussPDF μ x)) =
            fun x => ((ψ x * gaussPDF μ (x - 1) - φ x * gaussPDF μ (x - 1)) -
              (c * (ψ x * gaussPDF μ x) - c * (φ x * gaussPDF μ x))) := by
          ext x; ring
        have h1 : Integrable (fun x => ψ x * gaussPDF μ (x - 1) - φ x * gaussPDF μ (x - 1)) volume :=
          hψ_int1.sub hint1
        have h2 : Integrable (fun x => c * (ψ x * gaussPDF μ x) - c * (φ x * gaussPDF μ x)) volume :=
          (hψ_int0.const_mul c).sub (hint0.const_mul c)
        rw [hrew, MeasureTheory.integral_sub h1 h2,
          MeasureTheory.integral_sub hψ_int1 hint1,
          MeasureTheory.integral_sub (hψ_int0.const_mul c) (hint0.const_mul c),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        ring
      rw [hnp_eval, hψ_alpha] at hnp_nonneg
      have hsub0 : α - ∫ x, φ x * gaussPDF μ x = 0 := sub_self α
      rw [hsub0, mul_zero, sub_zero] at hnp_nonneg
      linarith

/-! ### Section 4: Exported Universal Optimality Theorems for `μ`-Gaussian DP (DP-SGD) -/

/-- **Theorem B(4a) (Wald Complete Class for `μ`-GDP via `𝓝(0, 1/μ²)`)**. -/
theorem gaussian_wald_complete_class {μ : ℝ} (hμ : 0 < μ)
    {n m : ℕ} (L : SingleCrossingLoss n m) (M : DirectMechanism n m)
    (hM : IsPrefixFDP (f_gdp μ) M) :
    ∀ i : Fin (n + 1),
      mechRisk L.L
        (thresholdMech (gaussianCND hμ)
          (optThresholds (gaussianCND hμ) L M)
          (optThresholds_monotone (gaussianCND hμ) L M hM)) i ≤
        mechRisk L.L M i :=
  wald_complete_class_fDP (gaussianCND hμ) L M hM

/-- **Theorem B(4b) (Universal Bayesian Optimality for `μ`-GDP via `𝓝(0, 1/μ²)`)**. -/
theorem gaussian_universal_bayes_optimal {μ : ℝ} (hμ : 0 < μ)
    {n m : ℕ} (π : Fin (n + 1) → ℝ) (hπ : ∀ i, 0 ≤ π i) (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP (f_gdp μ) M →
        bayesRisk π L.L (thresholdMech (gaussianCND hμ) x hx) ≤ bayesRisk π L.L M :=
  universal_bayes_optimal (gaussianCND hμ) π hπ L

/-- **Theorem B(4c) (Universal Minimax Optimality for `μ`-GDP via `𝓝(0, 1/μ²)`)**. -/
theorem gaussian_universal_minimax_optimal {μ : ℝ} (hμ : 0 < μ)
    {n m : ℕ} (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP (f_gdp μ) M →
        minimaxRisk L.L (thresholdMech (gaussianCND hμ) x hx) ≤ minimaxRisk L.L M :=
  universal_minimax_optimal (gaussianCND hμ) L

/-! ### Section 5: Mandatory Scale Inflation for `μ`-GDP Discrete Gaussian (Proposition 7.1) -/

private lemma half_exp_add_exp_neg_ge_one (u : ℝ) :
    1 ≤ (Real.exp u + Real.exp (-u)) / 2 := by
  have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
  have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

private lemma half_exp_add_exp_neg_gt_one {u : ℝ} (hu : u ≠ 0) :
    1 < (Real.exp u + Real.exp (-u)) / 2 := by
  have hne : Real.exp (u / 2) - Real.exp (-(u / 2)) ≠ 0 := by
    intro h0
    have heq : Real.exp (u / 2) = Real.exp (-(u / 2)) := sub_eq_zero.mp h0
    have := Real.exp_injective heq
    apply hu; linarith
  have hsq : 0 < (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_pos_of_ne_zero hne
  have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

private lemma gaussPDF_symm_avg (μ : ℝ) (k : ℤ) (x : ℝ) :
    (gaussPDF μ ((k : ℝ) + x) + gaussPDF μ ((k : ℝ) - x)) / 2 =
      Real.exp (-((k : ℝ) ^ 2) * μ ^ 2 / 2) * gaussPDF μ x *
        ((Real.exp ((k : ℝ) * x * μ ^ 2) + Real.exp (-((k : ℝ) * x * μ ^ 2))) / 2) := by
  unfold gaussPDF stdNormalPDF
  have hp : Real.exp (-((μ * ((k : ℝ) + x)) ^ 2) / 2) =
      Real.exp (-((k : ℝ) ^ 2) * μ ^ 2 / 2) * Real.exp (-((μ * x) ^ 2) / 2) *
        Real.exp (-((k : ℝ) * x * μ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hm : Real.exp (-((μ * ((k : ℝ) - x)) ^ 2) / 2) =
      Real.exp (-((k : ℝ) ^ 2) * μ ^ 2 / 2) * Real.exp (-((μ * x) ^ 2) / 2) *
        Real.exp ((k : ℝ) * x * μ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hp, hm]; ring

private lemma integral_Ioc_gaussPDF_unit {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2), gaussPDF μ x = 1 - 2 * stdNormalCDF (-μ / 2) := by
  have hunion : Set.Iic (-1 / 2 : ℝ) ∪ Set.Ioc (-1 / 2 : ℝ) (1 / 2) = Set.Iic (1 / 2 : ℝ) :=
    Set.Iic_union_Ioc_eq_Iic (by norm_num)
  have hdisj : Disjoint (Set.Iic (-1 / 2 : ℝ)) (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :=
    Set.Iic_disjoint_Ioc le_rfl
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    (gaussPDF_integrable hμ).integrableOn (gaussPDF_integrable hμ).integrableOn
  rw [hunion, integral_Iic_gaussPDF hμ, integral_Iic_gaussPDF hμ] at hadd
  unfold gaussCDF at hadd
  have h1 : μ * (-1 / 2 : ℝ) = -(μ / 2) := by ring
  have h2 : μ * (1 / 2 : ℝ) = μ / 2 := by ring
  have h3 : -(μ / 2) = -μ / 2 := by ring
  rw [h1, h2] at hadd
  have hsym := stdNormalCDF_symm (μ / 2)
  rw [h3] at hsym hadd
  linarith

private lemma integral_Ioc_shift_gaussPDF {μ : ℝ} (hμ : 0 < μ) (k : ℤ) :
    ∫ y in Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), gaussPDF μ y =
      ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        (gaussPDF μ ((k : ℝ) + x) + gaussPDF μ ((k : ℝ) - x)) / 2 := by
  have hshift :
      ∫ y in Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), gaussPDF μ y =
        ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), gaussPDF μ ((k : ℝ) + x) := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    have hind : (fun x => (Set.Ioo (-1 / 2 : ℝ) (1 / 2)).indicator
        (fun t => gaussPDF μ ((k : ℝ) + t)) x) =
        fun x => (Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (gaussPDF μ)
          ((k : ℝ) + x) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
      · have hx' : (k : ℝ) + x ∈ Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · have hx' : (k : ℝ) + x ∉ Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
          intro h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hind]
    exact (MeasureTheory.integral_add_left_eq_self
      ((Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (gaussPDF μ)) (k : ℝ)).symm
  have hneg :
      ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), gaussPDF μ ((k : ℝ) - x) =
        ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), gaussPDF μ ((k : ℝ) + x) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    have hcomp := MeasureTheory.integral_neg_eq_self
      ((Set.Ioo (-1 / 2 : ℝ) (1 / 2)).indicator (fun t => gaussPDF μ ((k : ℝ) + t))) volume
    rw [← hcomp]
    congr 1; ext x
    by_cases hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    · have hx' : -x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', sub_eq_add_neg]
    · have hx' : -x ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
        intro h; exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have hint_p : IntegrableOn (fun x => gaussPDF μ ((k : ℝ) + x)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) volume :=
    ((gaussPDF_integrable hμ).comp_add_left (k : ℝ)).integrableOn
  have hint_m : IntegrableOn (fun x => gaussPDF μ ((k : ℝ) - x)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) volume := by
    have h1 : Integrable (fun x => gaussPDF μ ((k : ℝ) + (-x))) volume :=
      ((gaussPDF_integrable hμ).comp_add_left (k : ℝ)).comp_neg
    have h2 : (fun x => gaussPDF μ ((k : ℝ) - x)) = fun x => gaussPDF μ ((k : ℝ) + (-x)) := by
      ext x; rw [sub_eq_add_neg]
    rw [h2]; exact h1.integrableOn
  have hdiv : (fun x => (gaussPDF μ ((k : ℝ) + x) + gaussPDF μ ((k : ℝ) - x)) / 2) =
      fun x => (1 / 2 : ℝ) * (gaussPDF μ ((k : ℝ) + x) + gaussPDF μ ((k : ℝ) - x)) := by
    ext x; ring
  rw [hshift, hdiv, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_p hint_m, hneg]
  ring

/-- **Proposition 7.1 (Mandatory scale inflation for `μ`-GDP Discrete Gaussian)**:
For every `μ > 0`, the naive `σ = 1/μ` Discrete Gaussian satisfies
`1 - 2 Φ(-μ/2) < p_{𝓝_ℤ(0, 1/μ²)}(0) = 1 / ∑_{k ∈ ℤ} exp(-k² μ² / 2)`,
and consequently its symmetric threshold test `φ(k) = 1_{k ≥ 1}` has Type I and Type II errors
`α = β = (1 - p(0))/2 < G_μ(α)`, strictly violating `μ`-GDP at the central vertex `k = 0`. -/
theorem discreteGaussian_naive_violates_gdp {μ : ℝ} (hμ : 0 < μ) :
    1 - 2 * stdNormalCDF (-μ / 2) < 1 / ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) ∧
    (let α := (1 - 1 / ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2)) / 2
     α < f_gdp μ α) := by
  let S : ℤ → Set ℝ := fun k => Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  have hS_meas : ∀ k : ℤ, MeasurableSet (S k) := fun _ => measurableSet_Ioc
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k j hkj
    refine Set.disjoint_left.mpr fun y hyk hyj => ?_
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hyk.2, hyj.1]
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hyj.2, hyk.1]
  have hS_union : (⋃ k : ℤ, S k) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_Ioc]
    refine ⟨⌈y - 1 / 2⌉, ?_, ?_⟩
    · have hlt := Int.ceil_lt_add_one (y - 1 / 2)
      linarith
    · have hle := Int.le_ceil (y - 1 / 2)
      linarith
  have hHasSum : HasSum (fun k : ℤ => ∫ y in S k, gaussPDF μ y) 1 := by
    have h := MeasureTheory.hasSum_integral_iUnion hS_meas hS_disj
      (by rw [hS_union]; exact (gaussPDF_integrable hμ).integrableOn)
    rwa [hS_union, MeasureTheory.setIntegral_univ, integral_gaussPDF_eq_one hμ] at h
  set I0 : ℝ := ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), gaussPDF μ x
  have hI0_eq : I0 = 1 - 2 * stdNormalCDF (-μ / 2) := by
    dsimp only [I0]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_Ioc_gaussPDF_unit hμ
  have hI0_pos : 0 < I0 := by
    rw [hI0_eq]
    have hlt : stdNormalCDF (-μ / 2) < stdNormalCDF 0 :=
      stdNormalCDF_strictMono (by linarith)
    have h0 : stdNormalCDF 0 = 1 / 2 := by
      have h := stdNormalCDF_symm 0; simp at h; linarith
    linarith
  -- Pointwise lower bound for every k ∈ ℤ
  have hterm_ge : ∀ k : ℤ,
      Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) * I0 ≤ ∫ y in S k, gaussPDF μ y := by
    intro k
    change Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) * I0 ≤
      ∫ y in Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), gaussPDF μ y
    rw [integral_Ioc_shift_gaussPDF hμ k]
    have hlhs : Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) * I0 =
        ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) * gaussPDF μ x := by
      dsimp only [I0]; rw [MeasureTheory.integral_const_mul]
    rw [hlhs]
    have hint_l : IntegrableOn (fun x => Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) * gaussPDF μ x)
        (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) volume :=
      ((gaussPDF_integrable hμ).const_mul _).integrableOn
    have hint_r : IntegrableOn (fun x => (gaussPDF μ ((k : ℝ) + x) + gaussPDF μ ((k : ℝ) - x)) / 2)
        (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) volume := by
      have hp : Integrable (fun x => gaussPDF μ ((k : ℝ) + x)) volume :=
        (gaussPDF_integrable hμ).comp_add_left (k : ℝ)
      have hm : Integrable (fun x => gaussPDF μ ((k : ℝ) - x)) volume := by
        have h1 : Integrable (fun x => gaussPDF μ ((k : ℝ) + (-x))) volume :=
          ((gaussPDF_integrable hμ).comp_add_left (k : ℝ)).comp_neg
        have h2 : (fun x => gaussPDF μ ((k : ℝ) - x)) = fun x => gaussPDF μ ((k : ℝ) + (-x)) := by
          ext x; rw [sub_eq_add_neg]
        rw [h2]; exact h1
      exact ((hp.add hm).div_const 2).integrableOn
    refine MeasureTheory.setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun x _ => ?_
    rw [gaussPDF_symm_avg]
    have h1 := half_exp_add_exp_neg_ge_one ((k : ℝ) * x * μ ^ 2)
    have hpos : 0 ≤ Real.exp (-((k : ℝ) ^ 2) * μ ^ 2 / 2) * gaussPDF μ x :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (gaussPDF_nonneg hμ x)
    nlinarith
  -- Strict inequality at k = 1
  have hterm_gt_one :
      Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) * I0 < ∫ y in S 1, gaussPDF μ y := by
    change Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) * I0 <
      ∫ y in Set.Ioc (((1 : ℤ) : ℝ) - 1 / 2) (((1 : ℤ) : ℝ) + 1 / 2), gaussPDF μ y
    rw [integral_Ioc_shift_gaussPDF hμ 1]
    have hlhs : Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) * I0 =
        ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) * gaussPDF μ x := by
      dsimp only [I0]; rw [MeasureTheory.integral_const_mul]
    rw [hlhs]
    let diff : ℝ → ℝ := fun x =>
      (gaussPDF μ (((1 : ℤ) : ℝ) + x) + gaussPDF μ (((1 : ℤ) : ℝ) - x)) / 2 -
        Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) * gaussPDF μ x
    have hint_l : IntegrableOn (fun x => Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) * gaussPDF μ x)
        (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) volume :=
      ((gaussPDF_integrable hμ).const_mul _).integrableOn
    have hint_r : IntegrableOn
        (fun x => (gaussPDF μ (((1 : ℤ) : ℝ) + x) + gaussPDF μ (((1 : ℤ) : ℝ) - x)) / 2)
        (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) volume := by
      have hp : Integrable (fun x => gaussPDF μ (((1 : ℤ) : ℝ) + x)) volume :=
        (gaussPDF_integrable hμ).comp_add_left ((1 : ℤ) : ℝ)
      have hm : Integrable (fun x => gaussPDF μ (((1 : ℤ) : ℝ) - x)) volume := by
        have h1 : Integrable (fun x => gaussPDF μ (((1 : ℤ) : ℝ) + (-x))) volume :=
          ((gaussPDF_integrable hμ).comp_add_left ((1 : ℤ) : ℝ)).comp_neg
        have h2 : (fun x => gaussPDF μ (((1 : ℤ) : ℝ) - x)) =
            fun x => gaussPDF μ (((1 : ℤ) : ℝ) + (-x)) := by
          ext x; rw [sub_eq_add_neg]
        rw [h2]; exact h1
      exact ((hp.add hm).div_const 2).integrableOn
    have hdiff_nonneg : ∀ x : ℝ, 0 ≤ diff x := by
      intro x
      dsimp only [diff]
      rw [gaussPDF_symm_avg]
      have h1 := half_exp_add_exp_neg_ge_one (((1 : ℤ) : ℝ) * x * μ ^ 2)
      have hpos : 0 ≤ Real.exp (-(((1 : ℤ) : ℝ) ^ 2) * μ ^ 2 / 2) * gaussPDF μ x :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) (gaussPDF_nonneg hμ x)
      nlinarith
    have hdiff_pos : 0 < ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), diff x := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ hdiff_nonneg) (hint_r.sub hint_l)]
      have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
          Function.support diff ∩ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
        intro x hx
        refine ⟨?_, ⟨by linarith [hx.1], hx.2⟩⟩
        rw [Function.mem_support]
        apply ne_of_gt
        dsimp only [diff]
        rw [gaussPDF_symm_avg]
        have hu : ((1 : ℤ) : ℝ) * x * μ ^ 2 ≠ 0 := by
          simp only [Int.cast_one, one_mul]
          exact ne_of_gt (mul_pos hx.1 (sq_pos_of_pos hμ))
        have h1 := half_exp_add_exp_neg_gt_one hu
        have hpos : 0 < Real.exp (-(((1 : ℤ) : ℝ) ^ 2) * μ ^ 2 / 2) * gaussPDF μ x :=
          mul_pos (Real.exp_pos _) (gaussPDF_pos hμ x)
        nlinarith
      exact lt_of_lt_of_le
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num))
        (measure_mono hsub)
    have hsub_eq : ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), diff x =
        (∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          (gaussPDF μ (((1 : ℤ) : ℝ) + x) + gaussPDF μ (((1 : ℤ) : ℝ) - x)) / 2) -
        (∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) * gaussPDF μ x) :=
      MeasureTheory.integral_sub hint_r hint_l
    linarith
  -- Summability and strict sum inequality
  have hSum_I0 : Summable (fun k : ℤ => Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) * I0) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hI0_pos))
      hterm_ge hHasSum.summable
  have hSum_exp : Summable (fun k : ℤ => Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2)) := by
    have h := hSum_I0.div_const I0
    refine h.congr fun k => ?_
    exact mul_div_cancel_right₀ _ (ne_of_gt hI0_pos)
  set Z : ℝ := ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2)
  have hZ_gt1 : 1 ≤ Z := by
    have h0 : Real.exp (-((0 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) ≤ Z :=
      hSum_exp.le_tsum (0 : ℤ) fun k _ => le_of_lt (Real.exp_pos _)
    simpa using h0
  have hZ_pos : 0 < Z := by linarith
  have hprod_lt : Z * I0 < 1 := by
    calc Z * I0
        = ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 * μ ^ 2 / 2) * I0 := by
          dsimp only [Z]; rw [tsum_mul_right]
      _ < ∑' k : ℤ, ∫ y in S k, gaussPDF μ y :=
          hSum_I0.tsum_lt_tsum (i := (1 : ℤ)) hterm_ge hterm_gt_one hHasSum.summable
      _ = 1 := hHasSum.tsum_eq
  have hmain : 1 - 2 * stdNormalCDF (-μ / 2) < 1 / Z := by
    rw [← hI0_eq, lt_div_iff₀ hZ_pos]
    linarith
  refine ⟨hmain, ?_⟩
  -- Deduce α < f_gdp μ α for α = (1 - 1/Z)/2
  dsimp only
  set α : ℝ := (1 - 1 / Z) / 2
  have hZ_gt_one_strict : 1 < Z := by
    have h1_pos : 0 < Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) := Real.exp_pos _
    have hfin : Real.exp (-((0 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) +
        Real.exp (-((1 : ℤ) : ℝ) ^ 2 * μ ^ 2 / 2) ≤ Z := by
      have h := hSum_exp.sum_le_tsum ({(0 : ℤ), (1 : ℤ)} : Finset ℤ)
        fun k _ => le_of_lt (Real.exp_pos _)
      rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at h
      exact h
    simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_mul, zero_div,
      Real.exp_zero] at hfin
    linarith
  have hα_pos : 0 < α := by
    dsimp only [α]
    have hlt1 : 1 / Z < 1 := (div_lt_one hZ_pos).mpr hZ_gt_one_strict
    linarith
  have hα_lt_phi : α < stdNormalCDF (-μ / 2) := by
    dsimp only [α]; linarith
  have hphi_lt_half : stdNormalCDF (-μ / 2) < 1 / 2 := by
    have h0 : stdNormalCDF 0 = 1 / 2 := by
      have h := stdNormalCDF_symm 0; simp at h; linarith
    have hlt : stdNormalCDF (-μ / 2) < stdNormalCDF 0 :=
      stdNormalCDF_strictMono (by linarith)
    linarith
  have hα_lt1 : α < 1 := by linarith
  have h1mα_mem : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hphi_pos_mem : stdNormalCDF (μ / 2) ∈ Set.Ioo (0 : ℝ) 1 := stdNormalCDF_mem_Ioo (μ / 2)
  have h1mα_gt : stdNormalCDF (μ / 2) < 1 - α := by
    have hsym := stdNormalCDF_symm (μ / 2)
    have hneg : -(μ / 2) = -μ / 2 := by ring
    rw [hneg] at hsym
    linarith
  have hinv_gt : μ / 2 < stdNormalInv (1 - α) := by
    have h := stdNormalInv_strictMonoOn hphi_pos_mem h1mα_mem h1mα_gt
    rwa [stdNormalInv_stdNormalCDF] at h
  have hfgdp_eq : f_gdp μ α = stdNormalCDF (stdNormalInv (1 - α) - μ) := by
    unfold f_gdp
    have h1 : ¬(α ≤ 0) := not_le.mpr hα_pos
    have h2 : ¬(1 ≤ α) := not_le.mpr hα_lt1
    simp [h1, h2]
  rw [hfgdp_eq]
  have hcdf_gt : stdNormalCDF (-μ / 2) < stdNormalCDF (stdNormalInv (1 - α) - μ) :=
    stdNormalCDF_strictMono (by linarith)
  linarith

end FDPUniversalOptimality
