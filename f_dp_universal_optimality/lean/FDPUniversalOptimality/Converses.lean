module

public import FDPUniversalOptimality.CompleteClass
public import FDPUniversalOptimality.TulapCND
public import FDPUniversalOptimality.GaussianCND
public import FDPUniversalOptimality.DiscreteBATG
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
set_option autoImplicit false

namespace FDPUniversalOptimality

open Filter Topology MeasureTheory Finset BigOperators

/-! ### Section 1: Theorem C(1) — Strict Suboptimality of Noise Post-Processing on Non-Monotone Loss -/

/-- Prior `(1/4, 1/2, 1/4)` on `{0, 1, 2}`. -/
noncomputable def nonmonoPrior (i : Fin 3) : ℝ :=
  if i.val = 1 then 1 / 2 else 1 / 4

/-- Non-monotone 0–1 loss predicting whether `i = 1`: `L(i, a) = 1_{a ≠ 1_{i = 1}}`. -/
def nonmonoLoss (i : Fin 3) (a : Fin 2) : ℝ :=
  if (i.val == 1) == (a.val == 1) then 0 else 1

/-- Explicit optimal mechanism `M_opt` for `nonmonoLoss` with error rate `xstar ∈ [0, 1]`. -/
def binaryIndicatorMech (xstar : ℝ) (hx0 : 0 ≤ xstar) (hx1 : xstar ≤ 1) : DirectMechanism 2 1 where
  prob i a :=
    if (i.val == 1) == (a.val == 1) then 1 - xstar else xstar
  nonneg := fun _ _ => by split_ifs <;> linarith
  sum_eq_one := fun i => by
    fin_cases i <;> simp [Fin.sum_univ_two]

lemma binaryIndicatorMech_bayesRisk (xstar : ℝ) (hx0 : 0 ≤ xstar) (hx1 : xstar ≤ 1) :
    bayesRisk nonmonoPrior nonmonoLoss (binaryIndicatorMech xstar hx0 hx1) = xstar := by
  unfold bayesRisk mechRisk
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [nonmonoPrior, nonmonoLoss, binaryIndicatorMech]
  norm_num
  ring

/-- Bayes risk on `(nonmonoPrior, nonmonoLoss)` of ANY measurable (possibly randomized)
post-processing `φ : ℝ → [0, 1]` of the additive noise mechanism `i + N` with density `p`. -/
noncomputable def postProcBayesRisk (p : ℝ → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (1 / 4) * (∫ x, φ x * p x) +
  (1 / 2) * (∫ x, (1 - φ x) * p (x - 1)) +
  (1 / 4) * (∫ x, φ x * p (x - 2))

/-- Concavity of `min` excess term: `Δ(a, b, c) = min(a, (b + c)/2) - (min(a, b) + min(a, c))/2 ≥ 0`. -/
lemma min_concavity_excess_nonneg (a b c : ℝ) :
    0 ≤ min a ((b + c) / 2) - (min a b + min a c) / 2 := by
  have h1 : (min a b + min a c) / 2 ≤ a := by
    linarith [min_le_left a b, min_le_left a c]
  have h2 : (min a b + min a c) / 2 ≤ (b + c) / 2 := by
    linarith [min_le_right a b, min_le_right a c]
  linarith [le_min h1 h2]

lemma min_concavity_excess_pos {a b c : ℝ} (hba : b < a) (hac : a < c) :
    0 < min a ((b + c) / 2) - (min a b + min a c) / 2 := by
  rw [min_eq_right (le_of_lt hba), min_eq_left (le_of_lt hac)]
  have h1 : (b + a) / 2 < a := by linarith
  have h2 : (b + a) / 2 < (b + c) / 2 := by linarith
  linarith [lt_min h1 h2]

/-- Core lower bound lemma for any symmetric integrable density `p` with monotone likelihood
ratio around `1/2`: `postProcBayesRisk p φ ≥ F(-1/2) + (1/2) ∫ Δ(x) dx`. -/
lemma postProcBayesRisk_ge_excess {p : ℝ → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_even : ∀ x, p (-x) = p x)
    (hp_int : Integrable p volume)
    (hp_mlr_le : ∀ x, x ≤ 1 / 2 → p (x - 1) ≤ p x)
    (hp_mlr_ge : ∀ x, 1 / 2 < x → p x ≤ p (x - 1))
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bounds : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    (∫ x in Set.Iic (-(1 / 2 : ℝ)), p x) +
      (1 / 2) * ∫ x, (min (p x) ((p (x + 1) + p (x - 1)) / 2) -
        (min (p x) (p (x + 1)) + min (p x) (p (x - 1))) / 2) ≤
      postProcBayesRisk p φ := by
  have hsh0 : ∫ x, φ x * p x = ∫ x, φ (x + 1) * p (x + 1) :=
    (MeasureTheory.integral_add_right_eq_self (μ := volume) (fun x => φ x * p x) 1).symm
  have hsh1 : ∫ x, (1 - φ x) * p (x - 1) = ∫ x, (1 - φ (x + 1)) * p x := by
    have := (MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x => (1 - φ x) * p (x - 1)) 1).symm
    simpa only [add_sub_cancel_right] using this
  have hsh2 : ∫ x, φ x * p (x - 2) = ∫ x, φ (x + 1) * p (x - 1) := by
    have := (MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x => φ x * p (x - 2)) 1).symm
    have hsub : ∀ x : ℝ, x + 1 - 2 = x - 1 := fun x => by ring
    simpa only [hsub] using this
  have hp_p1 : Integrable (fun x => p (x + 1)) volume := hp_int.comp_add_right 1
  have hp_m1 : Integrable (fun x => p (x - 1)) volume := hp_int.comp_sub_right 1
  have hφ_sh : Measurable (fun x => φ (x + 1)) := hφ_meas.comp (measurable_id.add measurable_const)
  have hint_a : Integrable (fun x => φ (x + 1) * p (x + 1)) volume := by
    refine hp_p1.mono' (hφ_sh.aestronglyMeasurable.mul hp_p1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bounds (x + 1)).1 (hp_nonneg (x + 1)))]
    nlinarith [(hφ_bounds (x + 1)).2, hp_nonneg (x + 1)]
  have hint_b : Integrable (fun x => (1 - φ (x + 1)) * p x) volume := by
    refine hp_int.mono'
      ((measurable_const.sub hφ_sh).aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [(hφ_bounds (x + 1)).2]) (hp_nonneg x))]
    nlinarith [(hφ_bounds (x + 1)).1, hp_nonneg x]
  have hint_c : Integrable (fun x => φ (x + 1) * p (x - 1)) volume := by
    refine hp_m1.mono' (hφ_sh.aestronglyMeasurable.mul hp_m1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_bounds (x + 1)).1 (hp_nonneg (x - 1)))]
    nlinarith [(hφ_bounds (x + 1)).2, hp_nonneg (x - 1)]
  have hint_min_avg : Integrable (fun x => min (p x) ((p (x + 1) + p (x - 1)) / 2)) volume := by
    refine hp_int.mono'
      (hp_int.aestronglyMeasurable.inf (((hp_p1.add hp_m1).div_const 2).aestronglyMeasurable))
      (ae_of_all _ fun x => ?_)
    have hnn : 0 ≤ min (p x) ((p (x + 1) + p (x - 1)) / 2) :=
      le_min (hp_nonneg x) (by linarith [hp_nonneg (x + 1), hp_nonneg (x - 1)])
    rw [Real.norm_of_nonneg hnn]
    exact min_le_left _ _
  have hint_min_p1 : Integrable (fun x => min (p x) (p (x + 1))) volume := by
    refine hp_int.mono' (hp_int.aestronglyMeasurable.inf hp_p1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (le_min (hp_nonneg _) (hp_nonneg _))]
    exact min_le_left _ _
  have hint_min_m1 : Integrable (fun x => min (p x) (p (x - 1))) volume := by
    refine hp_int.mono' (hp_int.aestronglyMeasurable.inf hp_m1.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (le_min (hp_nonneg _) (hp_nonneg _))]
    exact min_le_left _ _
  have hstep1 : (1 / 2) * ∫ x, min (p x) ((p (x + 1) + p (x - 1)) / 2) ≤ postProcBayesRisk p φ := by
    unfold postProcBayesRisk
    have hint_ab : Integrable (fun x =>
        (1 / 4 : ℝ) * (φ (x + 1) * p (x + 1)) + (1 / 2 : ℝ) * ((1 - φ (x + 1)) * p x)) volume :=
      (hint_a.const_mul (1 / 4 : ℝ)).add (hint_b.const_mul (1 / 2 : ℝ))
    rw [hsh0, hsh1, hsh2,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint_a.const_mul (1 / 4 : ℝ)) (hint_b.const_mul (1 / 2 : ℝ)),
      ← MeasureTheory.integral_add hint_ab (hint_c.const_mul (1 / 4 : ℝ))]
    refine MeasureTheory.integral_mono (hint_min_avg.const_mul (1 / 2 : ℝ))
      (hint_ab.add (hint_c.const_mul (1 / 4 : ℝ))) fun x => ?_
    have hφ0 := (hφ_bounds (x + 1)).1
    have hφ1 := (hφ_bounds (x + 1)).2
    have hle1 : min (p x) ((p (x + 1) + p (x - 1)) / 2) ≤ p x := min_le_left _ _
    have hle2 : min (p x) ((p (x + 1) + p (x - 1)) / 2) ≤ (p (x + 1) + p (x - 1)) / 2 :=
      min_le_right _ _
    nlinarith
  have hsym_min : ∫ x, min (p x) (p (x + 1)) = ∫ x, min (p x) (p (x - 1)) := by
    have h1 := (MeasureTheory.integral_neg_eq_self (fun x => min (p x) (p (x + 1))) volume).symm
    rw [h1]
    congr 1; ext x
    have hsub : -x + 1 = -(x - 1) := by ring
    rw [hsub, hp_even x, hp_even (x - 1)]
  have hmin_eval : ∫ x, min (p x) (p (x - 1)) = 2 * ∫ x in Set.Iic (-(1 / 2 : ℝ)), p x := by
    rw [← MeasureTheory.setIntegral_univ (f := fun x => min (p x) (p (x - 1))),
      ← Set.Iic_union_Ioi (a := (1 / 2 : ℝ)),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_min_m1.integrableOn hint_min_m1.integrableOn]
    have hleft : ∫ x in Set.Iic (1 / 2 : ℝ), min (p x) (p (x - 1)) =
        ∫ x in Set.Iic (-(1 / 2 : ℝ)), p x := by
      have hcongr : Set.EqOn (fun x => min (p x) (p (x - 1))) (fun x => p (x - 1)) (Set.Iic (1 / 2)) :=
        fun x hx => min_eq_right (hp_mlr_le x hx)
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hcongr,
        ← MeasureTheory.integral_indicator measurableSet_Iic,
        ← MeasureTheory.integral_indicator measurableSet_Iic]
      have hind : (Set.Iic (1 / 2 : ℝ)).indicator (fun x => p (x - 1)) =
          fun x => (Set.Iic (-(1 / 2 : ℝ))).indicator p (x - 1) := by
        ext x
        by_cases hx : x ∈ Set.Iic (1 / 2 : ℝ)
        · have hx' : x - 1 ∈ Set.Iic (-(1 / 2 : ℝ)) := by
            simp only [Set.mem_Iic] at hx ⊢; linarith
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hx' : x - 1 ∉ Set.Iic (-(1 / 2 : ℝ)) := by
            simp only [Set.mem_Iic] at hx ⊢; linarith
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
      rw [hind]
      exact MeasureTheory.integral_sub_right_eq_self ((Set.Iic (-(1 / 2 : ℝ))).indicator p) 1
    have hright : ∫ x in Set.Ioi (1 / 2 : ℝ), min (p x) (p (x - 1)) =
        ∫ x in Set.Iic (-(1 / 2 : ℝ)), p x := by
      have hcongr : Set.EqOn (fun x => min (p x) (p (x - 1))) p (Set.Ioi (1 / 2)) :=
        fun x hx => min_eq_left (hp_mlr_ge x hx)
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_Iic_eq_integral_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Iio]
      have hneg := (MeasureTheory.integral_neg_eq_self ((Set.Iio (-(1 / 2 : ℝ))).indicator p) volume).symm
      rw [hneg]
      congr 1; ext x
      by_cases hx : x ∈ Set.Ioi (1 / 2 : ℝ)
      · have hx' : -x ∈ Set.Iio (-(1 / 2 : ℝ)) := by
          simp only [Set.mem_Ioi, Set.mem_Iio] at hx ⊢; linarith
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', hp_even]
      · have hx' : -x ∉ Set.Iio (-(1 / 2 : ℝ)) := by
          simp only [Set.mem_Ioi, Set.mem_Iio] at hx ⊢; linarith
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hleft, hright]; ring
  have hsub_int : ∫ x, (min (p x) ((p (x + 1) + p (x - 1)) / 2) -
      (min (p x) (p (x + 1)) + min (p x) (p (x - 1))) / 2) =
      (∫ x, min (p x) ((p (x + 1) + p (x - 1)) / 2)) -
      2 * ∫ x in Set.Iic (-(1 / 2 : ℝ)), p x := by
    have hdiv_int : Integrable (fun x => (min (p x) (p (x + 1)) + min (p x) (p (x - 1))) / 2) volume :=
      (hint_min_p1.add hint_min_m1).div_const 2
    rw [MeasureTheory.integral_sub hint_min_avg hdiv_int,
      MeasureTheory.integral_div, MeasureTheory.integral_add hint_min_p1 hint_min_m1,
      hsym_min, hmin_eval]
    ring
  rw [hsub_int]
  linarith

/-- **Theorem C(1a) (Strict Suboptimality of Gaussian Post-Processing on Non-Monotone Loss)**:
For ALL `μ > 0`:
1. `M_opt := binaryIndicatorMech (stdNormalCDF (-μ / 2))` is full `μ`-GDP and achieves Bayes
   risk `stdNormalCDF (-μ / 2)`.
2. EVERY measurable (possibly randomized!) post-processing `φ : ℝ → [0, 1]` of `i + 𝓝(0, 1/μ²)`
   incurs STRICTLY HIGHER Bayes risk `> stdNormalCDF (-μ / 2)`. -/
theorem nonmonotone_gap_gaussian {μ : ℝ} (hμ : 0 < μ) :
    let xstar := stdNormalCDF (-μ / 2)
    let M_opt := binaryIndicatorMech xstar (le_of_lt (stdNormalCDF_mem_Ioo _).1)
      (le_of_lt (stdNormalCDF_mem_Ioo _).2)
    (bayesRisk nonmonoPrior nonmonoLoss M_opt = xstar) ∧
    (∀ (i : Fin 2) (t : Fin 2 → ℝ), (∀ a, 0 ≤ t a ∧ t a ≤ 1) →
      f_gdp μ (∑ a : Fin 2, t a * M_opt.prob i.castSucc a) ≤
        1 - ∑ a : Fin 2, t a * M_opt.prob i.succ a ∧
      f_gdp μ (∑ a : Fin 2, t a * M_opt.prob i.succ a) ≤
        1 - ∑ a : Fin 2, t a * M_opt.prob i.castSucc a) ∧
    (∀ (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      xstar < postProcBayesRisk (gaussPDF μ) φ) := by
  intro xstar M_opt
  refine ⟨binaryIndicatorMech_bayesRisk xstar _ _, ?_, ?_⟩
  · intro i t ht
    have hhalf_int : ∀ (t0 t1 : ℝ), 0 ≤ t0 ∧ t0 ≤ 1 → 0 ≤ t1 ∧ t1 ≤ 1 →
        f_gdp μ (t0 * (1 - xstar) + t1 * xstar) ≤ 1 - (t0 * xstar + t1 * (1 - xstar)) := by
      intro t0 t1 ht0 ht1
      let ψ : ℝ → ℝ := fun x => if x ≤ 1 / 2 then t0 else t1
      have hψ_meas : Measurable ψ :=
        Measurable.ite measurableSet_Iic measurable_const measurable_const
      have hψ_bounds : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x => by
        unfold ψ; split_ifs <;> assumption
      have hgdp := gaussian_full_gdp hμ hψ_meas hψ_bounds
      have hcdf_half : gaussCDF μ (1 / 2) = 1 - xstar := by
        unfold gaussCDF; dsimp only [xstar]
        have h1 := stdNormalCDF_symm (μ / 2)
        have heq1 : μ * (1 / 2) = μ / 2 := by ring
        have heq2 : -(μ / 2) = -μ / 2 := by ring
        rw [heq1]; rw [heq2] at h1; linarith
      have hsplit0 : ∫ x, ψ x * gaussPDF μ x = t0 * (1 - xstar) + t1 * xstar := by
        have hint : Integrable (fun x => ψ x * gaussPDF μ x) volume := by
          refine (gaussPDF_integrable hμ).mono'
            (hψ_meas.mul (gaussPDF_continuous μ).measurable).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hψ_bounds x).1 (gaussPDF_nonneg hμ x))]
          nlinarith [(hψ_bounds x).2, gaussPDF_nonneg hμ x]
        rw [← MeasureTheory.setIntegral_univ (f := fun x => ψ x * gaussPDF μ x),
          ← Set.Iic_union_Ioi (a := (1 / 2 : ℝ)),
          MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hint.integrableOn hint.integrableOn]
        have hL : ∫ x in Set.Iic (1 / 2 : ℝ), ψ x * gaussPDF μ x = t0 * (1 - xstar) := by
          have hc : Set.EqOn (fun x => ψ x * gaussPDF μ x) (fun x => t0 * gaussPDF μ x)
              (Set.Iic (1 / 2)) := fun x hx => by
            dsimp only [ψ]; simp only [Set.mem_Iic.mp hx, ↓reduceIte]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hc,
            MeasureTheory.integral_const_mul, integral_Iic_gaussPDF hμ (1 / 2), hcdf_half]
        have hR : ∫ x in Set.Ioi (1 / 2 : ℝ), ψ x * gaussPDF μ x = t1 * xstar := by
          have hc : Set.EqOn (fun x => ψ x * gaussPDF μ x) (fun x => t1 * gaussPDF μ x)
              (Set.Ioi (1 / 2)) := fun x hx => by
            dsimp only [ψ]; simp only [not_le.mpr (Set.mem_Ioi.mp hx), ↓reduceIte]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hc,
            MeasureTheory.integral_const_mul]
          have htot : (∫ x in Set.Iic (1 / 2 : ℝ), gaussPDF μ x) +
              (∫ x in Set.Ioi (1 / 2 : ℝ), gaussPDF μ x) = 1 := by
            rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              (gaussPDF_integrable hμ).integrableOn (gaussPDF_integrable hμ).integrableOn,
              Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ, integral_gaussPDF_eq_one hμ]
          rw [integral_Iic_gaussPDF hμ (1 / 2), hcdf_half] at htot
          have : ∫ x in Set.Ioi (1 / 2 : ℝ), gaussPDF μ x = xstar := by linarith
          rw [this]
        rw [hL, hR]
      have hsplit1 : ∫ x, ψ x * gaussPDF μ (x - 1) = t0 * xstar + t1 * (1 - xstar) := by
        have hint1_raw : Integrable (fun x => gaussPDF μ (x - 1)) volume :=
          (gaussPDF_integrable hμ).comp_sub_right 1
        have hint : Integrable (fun x => ψ x * gaussPDF μ (x - 1)) volume := by
          refine hint1_raw.mono'
            (hψ_meas.mul ((gaussPDF_continuous μ).measurable.comp
              (measurable_id.sub measurable_const))).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hψ_bounds x).1 (gaussPDF_nonneg hμ (x - 1)))]
          nlinarith [(hψ_bounds x).2, gaussPDF_nonneg hμ (x - 1)]
        rw [← MeasureTheory.setIntegral_univ (f := fun x => ψ x * gaussPDF μ (x - 1)),
          ← Set.Iic_union_Ioi (a := (1 / 2 : ℝ)),
          MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hint.integrableOn hint.integrableOn]
        have hIic_shift : ∫ x in Set.Iic (1 / 2 : ℝ), gaussPDF μ (x - 1) = xstar := by
          rw [← MeasureTheory.integral_indicator measurableSet_Iic]
          have hind : (Set.Iic (1 / 2 : ℝ)).indicator (fun x => gaussPDF μ (x - 1)) =
              fun x => (Set.Iic (-(1 / 2 : ℝ))).indicator (gaussPDF μ) (x - 1) := by
            ext x
            by_cases hx : x ∈ Set.Iic (1 / 2 : ℝ)
            · have hx' : x - 1 ∈ Set.Iic (-(1 / 2 : ℝ)) := by
                simp only [Set.mem_Iic] at hx ⊢; linarith
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
            · have hx' : x - 1 ∉ Set.Iic (-(1 / 2 : ℝ)) := by
                simp only [Set.mem_Iic] at hx ⊢; linarith
              rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
          rw [hind, MeasureTheory.integral_sub_right_eq_self
            ((Set.Iic (-(1 / 2 : ℝ))).indicator (gaussPDF μ)) 1,
            MeasureTheory.integral_indicator measurableSet_Iic,
            integral_Iic_gaussPDF hμ (-(1 / 2))]
          unfold gaussCDF; dsimp only [xstar]; congr 1; ring
        have hL : ∫ x in Set.Iic (1 / 2 : ℝ), ψ x * gaussPDF μ (x - 1) = t0 * xstar := by
          have hc : Set.EqOn (fun x => ψ x * gaussPDF μ (x - 1))
              (fun x => t0 * gaussPDF μ (x - 1)) (Set.Iic (1 / 2)) := fun x hx => by
            dsimp only [ψ]; simp only [Set.mem_Iic.mp hx, ↓reduceIte]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hc,
            MeasureTheory.integral_const_mul, hIic_shift]
        have hR : ∫ x in Set.Ioi (1 / 2 : ℝ), ψ x * gaussPDF μ (x - 1) = t1 * (1 - xstar) := by
          have hc : Set.EqOn (fun x => ψ x * gaussPDF μ (x - 1))
              (fun x => t1 * gaussPDF μ (x - 1)) (Set.Ioi (1 / 2)) := fun x hx => by
            dsimp only [ψ]; simp only [not_le.mpr (Set.mem_Ioi.mp hx), ↓reduceIte]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hc,
            MeasureTheory.integral_const_mul]
          have htot : (∫ x in Set.Iic (1 / 2 : ℝ), gaussPDF μ (x - 1)) +
              (∫ x in Set.Ioi (1 / 2 : ℝ), gaussPDF μ (x - 1)) = 1 := by
            rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
              hint1_raw.integrableOn hint1_raw.integrableOn, Set.Iic_union_Ioi,
              MeasureTheory.setIntegral_univ,
              MeasureTheory.integral_sub_right_eq_self (gaussPDF μ) 1,
              integral_gaussPDF_eq_one hμ]
          rw [hIic_shift] at htot
          have : ∫ x in Set.Ioi (1 / 2 : ℝ), gaussPDF μ (x - 1) = 1 - xstar := by linarith
          rw [this]
        rw [hL, hR]
      rw [hsplit0, hsplit1] at hgdp
      exact hgdp
    have h1 := hhalf_int (t 0) (t 1) (ht 0) (ht 1)
    have h2 := hhalf_int (t 1) (t 0) (ht 1) (ht 0)
    have hcomm1 : t 1 * (1 - xstar) + t 0 * xstar = t 0 * xstar + t 1 * (1 - xstar) := by ring
    have hcomm2 : t 1 * xstar + t 0 * (1 - xstar) = t 0 * (1 - xstar) + t 1 * xstar := by ring
    rw [hcomm1, hcomm2] at h2
    fin_cases i
    · simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        M_opt, binaryIndicatorMech, Fin.val_zero, Fin.val_one]
      norm_num
      exact ⟨h1, h2⟩
    · simp only [Fin.sum_univ_two, Fin.mk_one, M_opt, binaryIndicatorMech,
        Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one]
      norm_num
      exact ⟨h2, h1⟩
  · intro φ hφ_meas hφ_bounds
    have hge := postProcBayesRisk_ge_excess (p := gaussPDF μ)
      (gaussPDF_nonneg hμ)
      (fun x => by unfold gaussPDF; rw [mul_neg, stdNormalPDF_even])
      (gaussPDF_integrable hμ)
      (fun x hx => by
        unfold gaussPDF stdNormalPDF
        have hsq : (μ * x) ^ 2 ≤ (μ * (x - 1)) ^ 2 := by
          have : 0 ≤ (x - 1) ^ 2 - x ^ 2 := by nlinarith
          have : 0 < μ ^ 2 := sq_pos_of_pos hμ
          nlinarith
        have hexp : Real.exp (-((μ * (x - 1)) ^ 2) / 2) ≤ Real.exp (-((μ * x) ^ 2) / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hc : 0 ≤ μ * (1 / Real.sqrt (2 * Real.pi)) := by positivity
        nlinarith)
      (fun x hx => by
        unfold gaussPDF stdNormalPDF
        have hsq : (μ * (x - 1)) ^ 2 ≤ (μ * x) ^ 2 := by
          have : 0 ≤ x ^ 2 - (x - 1) ^ 2 := by nlinarith
          have : 0 < μ ^ 2 := sq_pos_of_pos hμ
          nlinarith
        have hexp : Real.exp (-((μ * x) ^ 2) / 2) ≤ Real.exp (-((μ * (x - 1)) ^ 2) / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hc : 0 ≤ μ * (1 / Real.sqrt (2 * Real.pi)) := by positivity
        nlinarith)
      hφ_meas hφ_bounds
    have hxstar_eq : ∫ x in Set.Iic (-(1 / 2 : ℝ)), gaussPDF μ x = xstar := by
      rw [integral_Iic_gaussPDF hμ (-(1 / 2))]
      unfold gaussCDF; dsimp only [xstar]; congr 1; ring
    rw [hxstar_eq] at hge
    let Δ : ℝ → ℝ := fun x =>
      min (gaussPDF μ x) ((gaussPDF μ (x + 1) + gaussPDF μ (x - 1)) / 2) -
        (min (gaussPDF μ x) (gaussPDF μ (x + 1)) + min (gaussPDF μ x) (gaussPDF μ (x - 1))) / 2
    have hΔ_nonneg : ∀ x, 0 ≤ Δ x := fun x => min_concavity_excess_nonneg _ _ _
    have hΔ_int : Integrable Δ volume := by
      have hp0 := gaussPDF_integrable hμ
      have hp1 := hp0.comp_add_right 1
      have hpm := hp0.comp_sub_right 1
      have h1 : Integrable (fun x => min (gaussPDF μ x) ((gaussPDF μ (x + 1) + gaussPDF μ (x - 1)) / 2)) volume := by
        refine hp0.mono'
          (hp0.aestronglyMeasurable.inf (((hp1.add hpm).div_const 2).aestronglyMeasurable))
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (le_min (gaussPDF_nonneg hμ x)
          (by linarith [gaussPDF_nonneg hμ (x + 1), gaussPDF_nonneg hμ (x - 1)]))]
        exact min_le_left _ _
      have h2 : Integrable (fun x => min (gaussPDF μ x) (gaussPDF μ (x + 1))) volume := by
        refine hp0.mono' (hp0.aestronglyMeasurable.inf hp1.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (le_min (gaussPDF_nonneg hμ _) (gaussPDF_nonneg hμ _))]
        exact min_le_left _ _
      have h3 : Integrable (fun x => min (gaussPDF μ x) (gaussPDF μ (x - 1))) volume := by
        refine hp0.mono' (hp0.aestronglyMeasurable.inf hpm.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (le_min (gaussPDF_nonneg hμ _) (gaussPDF_nonneg hμ _))]
        exact min_le_left _ _
      exact h1.sub ((h2.add h3).div_const 2)
    have hΔ_pos_on : ∀ x ∈ Set.Ioo (1 : ℝ) 2, 0 < Δ x := by
      intro x hx
      apply min_concavity_excess_pos
      · unfold gaussPDF stdNormalPDF
        have hsq : (μ * x) ^ 2 < (μ * (x + 1)) ^ 2 := by
          have : 0 < (x + 1) ^ 2 - x ^ 2 := by nlinarith [hx.1]
          have : 0 < μ ^ 2 := sq_pos_of_pos hμ
          nlinarith
        have hexp : Real.exp (-((μ * (x + 1)) ^ 2) / 2) < Real.exp (-((μ * x) ^ 2) / 2) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hc : 0 < μ * (1 / Real.sqrt (2 * Real.pi)) := by positivity
        nlinarith
      · unfold gaussPDF stdNormalPDF
        have hsq : (μ * (x - 1)) ^ 2 < (μ * x) ^ 2 := by
          have : 0 < x ^ 2 - (x - 1) ^ 2 := by nlinarith [hx.1]
          have : 0 < μ ^ 2 := sq_pos_of_pos hμ
          nlinarith
        have hexp : Real.exp (-((μ * x) ^ 2) / 2) < Real.exp (-((μ * (x - 1)) ^ 2) / 2) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hc : 0 < μ * (1 / Real.sqrt (2 * Real.pi)) := by positivity
        nlinarith
    have hset_pos : 0 < ∫ x in Set.Ioo (1 : ℝ) 2, Δ x := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x => hΔ_nonneg x) hΔ_int.integrableOn]
      have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support Δ ∩ Set.Ioo (1 : ℝ) 2 :=
        fun x hx => ⟨ne_of_gt (hΔ_pos_on x hx), hx⟩
      exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num))
        (measure_mono hsub)
    have hint_pos : 0 < ∫ x, Δ x :=
      lt_of_lt_of_le hset_pos
        (MeasureTheory.setIntegral_le_integral hΔ_int (ae_of_all _ hΔ_nonneg))
    linarith

/-- **Theorem C(1b) (Strict Suboptimality of Tulap Post-Processing on Non-Monotone Loss)**:
For ALL `ε > 0` and ALL `δ ∈ [0, 1)`:
1. `M_opt := binaryIndicatorMech ((1 - δ) / (e^ε + 1))` is full `(ε, δ)`-DP and achieves
   Bayes risk `(1 - δ) / (e^ε + 1)`.
2. EVERY measurable (possibly randomized!) post-processing `φ : ℝ → [0, 1]` of `i + Tulap(ε, δ)`
   incurs STRICTLY HIGHER Bayes risk `> (1 - δ) / (e^ε + 1)`. -/
theorem nonmonotone_gap_tulap {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let xstar := (1 - δ) / (Real.exp ε + 1)
    let hx0 : 0 ≤ xstar := by
      have : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
      exact div_nonneg (by linarith) (le_of_lt this)
    let hx1 : xstar ≤ 1 := by
      have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
      rw [div_le_one hden]
      linarith [Real.one_lt_exp_iff.mpr hε]
    let M_opt := binaryIndicatorMech xstar hx0 hx1
    (bayesRisk nonmonoPrior nonmonoLoss M_opt = xstar) ∧
    (∀ (i : Fin 2) (t : Fin 2 → ℝ), (∀ a, 0 ≤ t a ∧ t a ≤ 1) →
      (∑ a : Fin 2, t a * M_opt.prob i.castSucc a ≤
        Real.exp ε * (∑ a : Fin 2, t a * M_opt.prob i.succ a) + δ) ∧
      (∑ a : Fin 2, t a * M_opt.prob i.succ a ≤
        Real.exp ε * (∑ a : Fin 2, t a * M_opt.prob i.castSucc a) + δ)) ∧
    (∀ (φ : ℝ → ℝ), Measurable φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      xstar < postProcBayesRisk (tulapPDF ε δ) φ) := by
  intro xstar hx0 hx1 M_opt
  refine ⟨binaryIndicatorMech_bayesRisk xstar hx0 hx1, ?_, ?_⟩
  · have htight : 1 - xstar = Real.exp ε * xstar + δ := by
      dsimp only [xstar]
      have hden : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
      field_simp; ring
    have he_gt1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    have hx_le_half : xstar ≤ 1 - xstar := by
      have hpos : 0 ≤ xstar := hx0
      nlinarith
    have hpair : ∀ (t0 t1 : ℝ), 0 ≤ t0 ∧ t0 ≤ 1 → 0 ≤ t1 ∧ t1 ≤ 1 →
        t0 * (1 - xstar) + t1 * xstar ≤ Real.exp ε * (t0 * xstar + t1 * (1 - xstar)) + δ := by
      intro t0 t1 ht0 ht1
      have h1 : t0 * (1 - xstar) = t0 * (Real.exp ε * xstar) + t0 * δ := by
        rw [htight]; ring
      have h2 : t1 * xstar ≤ Real.exp ε * (t1 * (1 - xstar)) := by nlinarith
      nlinarith
    intro i t ht
    have ha := hpair (t 0) (t 1) (ht 0) (ht 1)
    have hb := hpair (t 1) (t 0) (ht 1) (ht 0)
    fin_cases i
    · simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        M_opt, binaryIndicatorMech, Fin.val_zero, Fin.val_one]
      norm_num
      exact ⟨ha, by linarith⟩
    · simp only [Fin.sum_univ_two, Fin.mk_one, M_opt, binaryIndicatorMech,
        Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one]
      norm_num
      exact ⟨by linarith, ha⟩
  · intro φ hφ_meas hφ_bounds
    let p_even : ℝ → ℝ := fun x =>
      if δ = 0 then
        (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ ⌊|x| + 1 / 2⌋.natAbs
      else if |x| ≤ R_tulap ε δ then
        (1 + 2 * tulapQ ε δ) *
          ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ ⌊|x| + 1 / 2⌋.natAbs)
      else
        0
    have hpe_ae : p_even =ᵐ[volume] tulapPDF ε δ := by
      have hcount : Set.Countable {x : ℝ | ∃ k : ℤ, x = (k : ℝ) + 1 / 2} := by
        have hEq : {x : ℝ | ∃ k : ℤ, x = (k : ℝ) + 1 / 2} =
            Set.range (fun k : ℤ => (k : ℝ) + 1 / 2) := by
          ext x; simp [eq_comm]
        rw [hEq]
        exact Set.countable_range _
      have hnull : volume {x : ℝ | ∃ k : ℤ, x = (k : ℝ) + 1 / 2} = 0 := hcount.measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      have hnot : ∀ k : ℤ, x ≠ (k : ℝ) + 1 / 2 := fun k h => hx ⟨k, h⟩
      have hnat_eq : ⌊|x| + 1 / 2⌋.natAbs = ⌊x + 1 / 2⌋.natAbs := by
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
        · rw [abs_of_nonpos hx0]
          set k := ⌊x + 1 / 2⌋
          have hk1 : (k : ℝ) < x + 1 / 2 := lt_of_le_of_ne (Int.floor_le _) (by
            intro h; exact hnot (k - 1) (by push_cast; linarith))
          have hk2 : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
          have hfl : ⌊-x + 1 / 2⌋ = -k :=
            Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
          rw [hfl, Int.natAbs_neg]
      unfold p_even tulapPDF tulapPurePDF
      simp only [hnat_eq]
    have hrisk_eq : postProcBayesRisk p_even φ = postProcBayesRisk (tulapPDF ε δ) φ := by
      unfold postProcBayesRisk
      have h0 : ∫ x, φ x * p_even x = ∫ x, φ x * tulapPDF ε δ x :=
        MeasureTheory.integral_congr_ae (hpe_ae.mono fun x hx => by simp [hx])
      have h1 : ∫ x, (1 - φ x) * p_even (x - 1) = ∫ x, (1 - φ x) * tulapPDF ε δ (x - 1) := by
        have hae1 : (fun x => p_even (x - 1)) =ᵐ[volume] (fun x => tulapPDF ε δ (x - 1)) :=
          (MeasureTheory.measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving.ae_eq_comp hpe_ae
        exact MeasureTheory.integral_congr_ae (hae1.mono fun x hx => by simp [hx])
      have h2 : ∫ x, φ x * p_even (x - 2) = ∫ x, φ x * tulapPDF ε δ (x - 2) := by
        have hae2 : (fun x => p_even (x - 2)) =ᵐ[volume] (fun x => tulapPDF ε δ (x - 2)) :=
          (MeasureTheory.measurePreserving_sub_right volume (2 : ℝ)).quasiMeasurePreserving.ae_eq_comp hpe_ae
        exact MeasureTheory.integral_congr_ae (hae2.mono fun x hx => by simp [hx])
      rw [h0, h1, h2]
    rw [← hrisk_eq]
    have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hc_pos : 0 < (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) := by
      have : 0 < 1 - Real.exp (-ε) := by linarith
      have : 0 < 1 + Real.exp (-ε) := by linarith
      positivity
    have hpe_nonneg : ∀ x, 0 ≤ p_even x := fun x => by
      unfold p_even
      split_ifs
      · positivity
      · have hq := tulapQ_nonneg hε hδ0; positivity
      · exact le_rfl
    have hpe_even : ∀ x, p_even (-x) = p_even x := fun x => by
      unfold p_even; simp only [abs_neg]
    have hpe_int : Integrable p_even volume := (tulapPDF_integrable hε hδ0).congr hpe_ae.symm
    have hpe_anti_abs : ∀ u v : ℝ, |u| ≤ |v| → p_even v ≤ p_even u := by
      intro u v huv
      have hfl : ⌊|u| + 1 / 2⌋ ≤ ⌊|v| + 1 / 2⌋ := Int.floor_mono (by linarith)
      have hfl_nn : 0 ≤ ⌊|u| + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith [abs_nonneg u])
      have hnat : ⌊|u| + 1 / 2⌋.natAbs ≤ ⌊|v| + 1 / 2⌋.natAbs := by omega
      have hpow : Real.exp (-ε) ^ ⌊|v| + 1 / 2⌋.natAbs ≤ Real.exp (-ε) ^ ⌊|u| + 1 / 2⌋.natAbs :=
        pow_le_pow_of_le_one (le_of_lt hb_pos) (le_of_lt hb_lt1) hnat
      unfold p_even
      split_ifs with h1 h2 h3 h3
      · exact mul_le_mul_of_nonneg_left hpow (le_of_lt hc_pos)
      · have hq := tulapQ_nonneg hε hδ0
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (le_of_lt hc_pos)) (by linarith)
      · exfalso; exact h3 (le_trans huv h2)
      · have hq := tulapQ_nonneg hε hδ0; positivity
      · exact le_rfl
    have hge := postProcBayesRisk_ge_excess (p := p_even)
      hpe_nonneg hpe_even hpe_int
      (fun x hx => hpe_anti_abs x (x - 1) (by
        rw [abs_le]
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
          constructor <;> linarith
        · rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
          constructor <;> linarith))
      (fun x hx => hpe_anti_abs (x - 1) x (by
        rw [abs_of_pos (by linarith : 0 < x), abs_le]
        constructor <;> linarith))
      hφ_meas hφ_bounds
    have hxstar_eq : ∫ x in Set.Iic (-(1 / 2 : ℝ)), p_even x = xstar := by
      rw [MeasureTheory.setIntegral_congr_ae measurableSet_Iic (hpe_ae.mono fun x hx _ => hx),
        integral_Iic_tulapPDF hε hδ0 hδ1 (-(1 / 2)), tulapCDF_neg_half hε hδ0 hδ1]
    rw [hxstar_eq] at hge
    let b_hi : ℝ := if δ = 0 then 3 / 2 else min (R_tulap ε δ) (3 / 2)
    have hb_gt : 1 / 2 < b_hi := by
      dsimp only [b_hi]
      split_ifs with hδ
      · norm_num
      · exact lt_min (R_tulap_gt_half hε (lt_of_le_of_ne hδ0 (Ne.symm hδ)) hδ1) (by norm_num)
    let Δ : ℝ → ℝ := fun x =>
      min (p_even x) ((p_even (x + 1) + p_even (x - 1)) / 2) -
        (min (p_even x) (p_even (x + 1)) + min (p_even x) (p_even (x - 1))) / 2
    have hΔ_nonneg : ∀ x, 0 ≤ Δ x := fun x => min_concavity_excess_nonneg _ _ _
    have hΔ_int : Integrable Δ volume := by
      have hp1 := hpe_int.comp_add_right 1
      have hpm := hpe_int.comp_sub_right 1
      have h1 : Integrable (fun x => min (p_even x) ((p_even (x + 1) + p_even (x - 1)) / 2)) volume := by
        refine hpe_int.mono'
          (hpe_int.aestronglyMeasurable.inf (((hp1.add hpm).div_const 2).aestronglyMeasurable))
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (le_min (hpe_nonneg x)
          (by linarith [hpe_nonneg (x + 1), hpe_nonneg (x - 1)]))]
        exact min_le_left _ _
      have h2 : Integrable (fun x => min (p_even x) (p_even (x + 1))) volume := by
        refine hpe_int.mono' (hpe_int.aestronglyMeasurable.inf hp1.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (le_min (hpe_nonneg _) (hpe_nonneg _))]
        exact min_le_left _ _
      have h3 : Integrable (fun x => min (p_even x) (p_even (x - 1))) volume := by
        refine hpe_int.mono' (hpe_int.aestronglyMeasurable.inf hpm.aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_of_nonneg (le_min (hpe_nonneg _) (hpe_nonneg _))]
        exact min_le_left _ _
      exact h1.sub ((h2.add h3).div_const 2)
    have hΔ_pos_on : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) b_hi, 0 < Δ x := by
      intro x hx
      have hx_lo : 1 / 2 < x := hx.1
      have hx_hi : x < 3 / 2 := by
        have := hx.2
        dsimp only [b_hi] at this
        split_ifs at this
        · exact this
        · exact lt_of_lt_of_le this (min_le_right _ _)
      have hfl0 : ⌊|x| + 1 / 2⌋ = 1 := by
        rw [abs_of_pos (by linarith)]
        exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      have hflm : ⌊|x - 1| + 1 / 2⌋ = 0 := by
        have habs : |x - 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith [abs_nonneg (x - 1)], by norm_num; linarith⟩
      have hflp : ⌊|x + 1| + 1 / 2⌋ = 2 := by
        rw [abs_of_pos (by linarith)]
        exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      apply min_concavity_excess_pos
      · unfold p_even
        rw [hflp, hfl0]
        split_ifs with hδ h1 h2 h2
        · change (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 2 <
            (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 1
          rw [sq, pow_one]
          nlinarith [mul_pos hc_pos hb_pos]
        · change (1 + 2 * tulapQ ε δ) *
            ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 2) <
            (1 + 2 * tulapQ ε δ) *
              ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 1)
          rw [sq, pow_one]
          have h12 : 0 < 1 + 2 * tulapQ ε δ := by linarith [tulapQ_nonneg hε hδ0]
          nlinarith [mul_pos h12 (mul_pos hc_pos hb_pos)]
        · exfalso
          have hxR : x < R_tulap ε δ := by
            have := hx.2; dsimp only [b_hi] at this; simp only [hδ, ↓reduceIte] at this
            exact lt_of_lt_of_le this (min_le_left _ _)
          exact h2 (by rw [abs_of_pos (by linarith)]; exact le_of_lt hxR)
        · change 0 < (1 + 2 * tulapQ ε δ) *
            ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 1)
          have h12 : 0 < 1 + 2 * tulapQ ε δ := by linarith [tulapQ_nonneg hε hδ0]
          positivity
        · exfalso
          have hxR : x < R_tulap ε δ := by
            have := hx.2; dsimp only [b_hi] at this; simp only [hδ, ↓reduceIte] at this
            exact lt_of_lt_of_le this (min_le_left _ _)
          exact h2 (by rw [abs_of_pos (by linarith)]; exact le_of_lt hxR)
      · unfold p_even
        rw [hfl0, hflm]
        split_ifs with hδ h1 h2 h2
        · change (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 1 <
            (1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 0
          rw [pow_one, pow_zero, mul_one]
          nlinarith
        · change (1 + 2 * tulapQ ε δ) *
            ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 1) <
            (1 + 2 * tulapQ ε δ) *
              ((1 - Real.exp (-ε)) / (1 + Real.exp (-ε)) * Real.exp (-ε) ^ 0)
          rw [pow_one, pow_zero, mul_one]
          have h12 : 0 < 1 + 2 * tulapQ ε δ := by linarith [tulapQ_nonneg hε hδ0]
          nlinarith [mul_pos h12 hc_pos]
        · exfalso
          have hR : 1 / 2 < R_tulap ε δ :=
            R_tulap_gt_half hε (lt_of_le_of_ne hδ0 (Ne.symm hδ)) hδ1
          have habs : |x - 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
          exact h2 (by linarith)
        · exfalso
          have hxR : x < R_tulap ε δ := by
            have := hx.2; dsimp only [b_hi] at this; simp only [hδ, ↓reduceIte] at this
            exact lt_of_lt_of_le this (min_le_left _ _)
          exact h1 (by rw [abs_of_pos (by linarith)]; exact le_of_lt hxR)
        · exfalso
          have hxR : x < R_tulap ε δ := by
            have := hx.2; dsimp only [b_hi] at this; simp only [hδ, ↓reduceIte] at this
            exact lt_of_lt_of_le this (min_le_left _ _)
          exact h1 (by rw [abs_of_pos (by linarith)]; exact le_of_lt hxR)
    have hset_pos : 0 < ∫ x in Set.Ioo (1 / 2 : ℝ) b_hi, Δ x := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ fun x => hΔ_nonneg x) hΔ_int.integrableOn]
      have hsub : Set.Ioo (1 / 2 : ℝ) b_hi ⊆ Function.support Δ ∩ Set.Ioo (1 / 2 : ℝ) b_hi :=
        fun x hx => ⟨ne_of_gt (hΔ_pos_on x hx), hx⟩
      exact lt_of_lt_of_le
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith))
        (measure_mono hsub)
    have hint_pos : 0 < ∫ x, Δ x :=
      lt_of_lt_of_le hset_pos
        (MeasureTheory.setIntegral_le_integral hΔ_int (ae_of_all _ hΔ_nonneg))
    linarith

/-! ### Section 2: Theorem C(2) — Sensitivity-2 Impossibility of Simultaneous Ball Optimality -/

/-- Sensitivity-2 `(ε, δ)`-DP for an oblivious additive discrete PMF on `ℤ` (shifts `|d| ≤ 2`). -/
def IsSensTwoEDP (ε δ : ℝ) (p : DiscretePMF) : Prop :=
  ∀ (S : Set ℤ) (d : ℤ), |d| ≤ 2 →
    ∑' k : ℤ, S.indicator p.pmf k ≤
      Real.exp ε * (∑' k : ℤ, S.indicator (fun j => p.pmf (j - d)) k) + δ

lemma DiscretePMF.tsum_indicator_shift_Ici_by (p : DiscretePMF) (j d : ℤ) :
    ∑' k : ℤ, (Set.Ici j).indicator (fun n => p.pmf (n - d)) k =
      ∑' k : ℤ, (Set.Ici (j - d)).indicator p.pmf k := by
  have heq : (fun k : ℤ => (Set.Ici j).indicator (fun n => p.pmf (n - d)) k) =
      fun k : ℤ => (Set.Ici (j - d)).indicator p.pmf (k - d) := by
    ext k
    by_cases hk : j ≤ k
    · have hk' : j - d ≤ k - d := by omega
      simp [Set.indicator, Set.mem_Ici, hk, hk']
    · have hk' : ¬(j - d ≤ k - d) := by omega
      simp [Set.indicator, Set.mem_Ici, hk, hk']
  rw [heq]
  exact Equiv.tsum_eq (Equiv.subRight d) ((Set.Ici (j - d)).indicator p.pmf)

lemma DiscretePMF.tsum_indicator_shift_Iic_by (p : DiscretePMF) (j d : ℤ) :
    ∑' k : ℤ, (Set.Iic j).indicator (fun n => p.pmf (n - d)) k =
      ∑' k : ℤ, (Set.Iic (j - d)).indicator p.pmf k := by
  have heq : (fun k : ℤ => (Set.Iic j).indicator (fun n => p.pmf (n - d)) k) =
      fun k : ℤ => (Set.Iic (j - d)).indicator p.pmf (k - d) := by
    ext k
    by_cases hk : k ≤ j
    · have hk' : k - d ≤ j - d := by omega
      simp [Set.indicator, Set.mem_Iic, hk, hk']
    · have hk' : ¬(k - d ≤ j - d) := by omega
      simp [Set.indicator, Set.mem_Iic, hk, hk']
  rw [heq]
  exact Equiv.tsum_eq (Equiv.subRight d) ((Set.Iic (j - d)).indicator p.pmf)

/-- **4-Line Universal Trade-Off Bound for Sensitivity-2 `(ε, δ)`-DP**:
For EVERY sensitivity-2 `(ε, δ)`-DP PMF `p` on `ℤ`:
`e^ε * Pr[|Z| ≤ 1] + Pr[|Z| = 0] ≤ e^ε - 1 + 2δ`. -/
theorem sens_two_tradeoff_bound {ε δ : ℝ} (p : DiscretePMF) (hp : IsSensTwoEDP ε δ p) :
    Real.exp ε * (∑ k ∈ Finset.Icc (-1 : ℤ) 1, p.pmf k) + p.pmf 0 ≤
      Real.exp ε - 1 + 2 * δ := by
  have hR := hp (Set.Ici (0 : ℤ)) (-2) (by decide)
  rw [p.tsum_indicator_shift_Ici_by 0 (-2)] at hR
  have hL := hp (Set.Iic (0 : ℤ)) 2 (by decide)
  rw [p.tsum_indicator_shift_Iic_by 0 2] at hL
  have hsum0 : (∑' k : ℤ, (Set.Ici (0 : ℤ)).indicator p.pmf k) +
      (∑' k : ℤ, (Set.Iic (0 : ℤ)).indicator p.pmf k) = 1 + p.pmf 0 := by
    have hsplit : (∑' k : ℤ, (Set.Ici (0 : ℤ)).indicator p.pmf k) =
        p.pmf 0 + ∑' k : ℤ, (Set.Ici (1 : ℤ)).indicator p.pmf k := by
      have h0 : p.pmf 0 = ∑' k : ℤ, ({(0 : ℤ)} : Set ℤ).indicator p.pmf k := by
        rw [tsum_eq_single (0 : ℤ)]
        · simp
        · intro k hk; simp [hk]
      rw [h0, ← (p.summable_indicator _).tsum_add (p.summable_indicator _)]
      congr 1; ext k
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : (1 : ℤ) ≤ k
        · have hk2 : (0 : ℤ) ≤ k := by omega
          simp [Set.indicator, Set.mem_Ici, hk0, hk1, hk2]
        · have hk2 : ¬((0 : ℤ) ≤ k) := by omega
          simp [Set.indicator, Set.mem_Ici, hk0, hk1, hk2]
    have hcomp := p.tsum_Ici_add_Iic_compl 1
    have hsub : (1 : ℤ) - 1 = 0 := rfl
    rw [hsub] at hcomp
    linarith
  have hball := p.tsum_ball_add_tails 1
  simp only [Nat.cast_one] at hball
  have h0m : (0 : ℤ) - (-2 : ℤ) = 2 := rfl
  have h0p : (0 : ℤ) - (2 : ℤ) = -2 := rfl
  have h1p : (1 : ℤ) + 1 = 2 := rfl
  have h1m : -(1 : ℤ) - 1 = -2 := rfl
  rw [h0m] at hR
  rw [h0p] at hL
  rw [h1p, h1m] at hball
  have hadd : (1 + p.pmf 0) ≤
      Real.exp ε * ((∑' k : ℤ, (Set.Ici (2 : ℤ)).indicator p.pmf k) +
        (∑' k : ℤ, (Set.Iic (-2 : ℤ)).indicator p.pmf k)) + 2 * δ := by
    linarith
  have htail : (∑' k : ℤ, (Set.Ici (2 : ℤ)).indicator p.pmf k) +
      (∑' k : ℤ, (Set.Iic (-2 : ℤ)).indicator p.pmf k) =
      1 - ∑ k ∈ Finset.Icc (-1 : ℤ) 1, p.pmf k := by linarith
  rw [htail] at hadd
  linarith

/-- Helper: splitting a symmetric `HasSum` on `ℤ` into `{0}`, positive, and negative integers. -/
lemma hasSum_int_of_even_nat {f : ℤ → ℝ} {s : ℝ}
    (heven : ∀ k : ℤ, f (-k) = f k)
    (hpos : HasSum (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) s) :
    HasSum f (f 0 + 2 * s) := by
  have h0 : HasSum (fun k : ℤ => if k = 0 then f 0 else 0) (f 0) := hasSum_ite_eq (0 : ℤ) (f 0)
  have h1 : HasSum (fun k : ℤ => if 0 < k then f k else 0) s := by
    let g : ℕ → ℤ := fun n => ((n + 1 : ℕ) : ℤ)
    have hg_inj : Function.Injective g := fun _ _ h => by
      have := Int.ofNat.inj h; omega
    have hcomp := (Function.Injective.hasSum_iff (f := fun k : ℤ => if 0 < k then f k else 0) (a := s)
      hg_inj (by
        intro k hk
        by_cases hkp : 0 < k
        · exfalso
          exact hk ⟨(k - 1).toNat, by dsimp [g]; omega⟩
        · simp [hkp])).mp
    apply hcomp
    convert hpos using 1
    ext n
    change (if (0 : ℤ) < ((n + 1 : ℕ) : ℤ) then f ((n + 1 : ℕ) : ℤ) else 0) = f ((n + 1 : ℕ) : ℤ)
    have hp : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
    simp only [hp, ↓reduceIte]
  have h2 : HasSum (fun k : ℤ => if k < 0 then f k else 0) s := by
    have hneg : HasSum (fun k : ℤ => (fun j : ℤ => if 0 < j then f j else 0) (-k)) s :=
      (Equiv.neg ℤ).hasSum_iff.mpr h1
    convert hneg using 1
    ext k
    by_cases hkn : k < 0
    · simp [hkn, heven]
    · simp [hkn]
  have htot := (h0.add h1).add h2
  have heq : (fun k : ℤ => ((if k = 0 then f 0 else 0) + (if 0 < k then f k else 0)) +
      (if k < 0 then f k else 0)) = f := by
    ext k
    rcases lt_trichotomy k 0 with hlt | rfl | hgt
    · have hne : k ≠ 0 := ne_of_lt hlt
      have hnp : ¬(0 < k) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hne, hnp]
    · simp
    · have hne : k ≠ 0 := ne_of_gt hgt
      have hnn : ¬(k < 0) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hne, hnn]
  rw [heq, show f 0 + s + s = f 0 + 2 * s by ring] at htot
  exact htot

/-- Helper: geometric sum on `ℤ` of `b ^ ((k.natAbs + 1) / 2)` for `0 ≤ b < 1`. -/
lemma hasSum_sensTwo_base0 {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun k : ℤ => b ^ ((k.natAbs + 1) / 2)) ((1 + 3 * b) / (1 - b)) := by
  have hgeom : HasSum (fun j : ℕ => b ^ (j + 1)) (b / (1 - b)) := by
    have h := (hasSum_geometric_of_lt_one hb0 hb1).mul_left b
    have h1 : (fun j : ℕ => b * b ^ j) = fun j : ℕ => b ^ (j + 1) := by
      ext j; rw [pow_succ']
    rw [h1, show b * (1 - b)⁻¹ = b / (1 - b) by ring] at h
    exact h
  have hpos : HasSum (fun n : ℕ => b ^ ((n + 2) / 2)) (2 * (b / (1 - b))) := by
    have heven : HasSum (fun j : ℕ => b ^ ((2 * j + 2) / 2)) (b / (1 - b)) := by
      convert hgeom using 1; ext j; congr 1; omega
    have hodd : HasSum (fun j : ℕ => b ^ ((2 * j + 1 + 2) / 2)) (b / (1 - b)) := by
      convert hgeom using 1; ext j; congr 1; omega
    have hcomb := heven.add hodd
    rw [show b / (1 - b) + b / (1 - b) = 2 * (b / (1 - b)) by ring] at hcomb
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => pow_nonneg hb0 _)]
    have hpartial : ∀ N : ℕ,
        ∑ n ∈ Finset.range (2 * N), b ^ ((n + 2) / 2) =
          ∑ j ∈ Finset.range N, (b ^ ((2 * j + 2) / 2) + b ^ ((2 * j + 1 + 2) / 2)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have ht_even : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), b ^ ((n + 2) / 2)) atTop
        (nhds (2 * (b / (1 - b)))) := by
      simp_rw [hpartial]
      exact hcomb.tendsto_sum_nat
    have ht_odd : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N + 1), b ^ ((n + 2) / 2)) atTop
        (nhds (2 * (b / (1 - b)))) := by
      have hterm : Tendsto (fun N : ℕ => b ^ ((2 * N + 2) / 2)) atTop (nhds 0) := by
        have h1 : (fun N : ℕ => b ^ ((2 * N + 2) / 2)) = fun N : ℕ => b ^ (N + 1) := by
          ext N; congr 1; omega
        rw [h1]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).comp (tendsto_add_atTop_nat 1)
      have hadd := ht_even.add hterm
      rw [add_zero] at hadd
      refine hadd.congr fun N => ?_
      rw [Finset.sum_range_succ]
    rw [Metric.tendsto_nhds] at ht_even ht_odd ⊢
    intro η hη
    rcases Filter.eventually_atTop.mp (ht_even η hη) with ⟨N1, hN1⟩
    rcases Filter.eventually_atTop.mp (ht_odd η hη) with ⟨N2, hN2⟩
    refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2, fun m hm => ?_⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : N1 ≤ k := by omega
      have h2k : k + k = 2 * k := by omega
      rw [h2k]; exact hN1 k hk
    · have hk : N2 ≤ k := by omega
      exact hN2 k hk
  have hpos' : HasSum (fun n : ℕ => b ^ ((((n + 1 : ℕ) : ℤ).natAbs + 1) / 2))
      (2 * (b / (1 - b))) := by
    convert hpos using 1
    ext n
    have hnat : (((n + 1 : ℕ) : ℤ).natAbs) = n + 1 := Int.natAbs_natCast (n + 1)
    rw [hnat]
  have htot := hasSum_int_of_even_nat (f := fun k : ℤ => b ^ ((k.natAbs + 1) / 2))
    (fun k => by simp [Int.natAbs_neg]) hpos'
  have hval : b ^ (((0 : ℤ).natAbs + 1) / 2) + 2 * (2 * (b / (1 - b))) =
      (1 + 3 * b) / (1 - b) := by
    have h1mb : 1 - b ≠ 0 := by linarith
    norm_num
    field_simp; ring
  rwa [hval] at htot

/-- Witness `Z₀` achieving `P[Z₀ = 0] = δ + (1 - δ) * (e^ε - 1) / (e^ε + 3)` under sensitivity-2
`(ε, δ)`-DP. -/
noncomputable def sensTwoZ0 {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : DiscretePMF where
  pmf k :=
    (if k = 0 then δ else 0) +
      (1 - δ) * ((1 - Real.exp (-ε)) / (1 + 3 * Real.exp (-ε))) *
        Real.exp (-ε) ^ ((k.natAbs + 1) / 2)
  nonneg k := by
    have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : 0 ≤ (if k = 0 then δ else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (1 - δ) * ((1 - Real.exp (-ε)) / (1 + 3 * Real.exp (-ε))) *
        Real.exp (-ε) ^ ((k.natAbs + 1) / 2) := by
      have : 0 ≤ 1 - δ := by linarith
      have : 0 < 1 - Real.exp (-ε) := by linarith
      have : 0 < 1 + 3 * Real.exp (-ε) := by linarith
      positivity
    linarith
  hasSum_one := by
    set b := Real.exp (-ε)
    have hb0 : 0 ≤ b := le_of_lt (Real.exp_pos (-ε))
    have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : HasSum (fun k : ℤ => if k = 0 then δ else 0) δ := hasSum_ite_eq (0 : ℤ) δ
    have h2 := (hasSum_sensTwo_base0 hb0 hb1).mul_left ((1 - δ) * ((1 - b) / (1 + 3 * b)))
    have h3 := h1.add h2
    have hval : δ + (1 - δ) * ((1 - b) / (1 + 3 * b)) * ((1 + 3 * b) / (1 - b)) = 1 := by
      have h1mb : 1 - b ≠ 0 := by linarith
      have h13b : 1 + 3 * b ≠ 0 := by linarith
      field_simp; ring
    rw [hval] at h3
    exact h3

lemma sensTwoZ0_is_edp {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSensTwoEDP ε δ (sensTwoZ0 hε hδ0 hδ1) := by
  classical
  intro S d hd
  have hd_bounds : -2 ≤ d ∧ d ≤ 2 := abs_le.mp hd
  set b := Real.exp (-ε)
  let q0 : ℤ → ℝ := fun k => (1 - δ) * ((1 - b) / (1 + 3 * b)) * b ^ ((k.natAbs + 1) / 2)
  have hb_pos : 0 < b := Real.exp_pos (-ε)
  have hb_lt1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmul : Real.exp ε * b = 1 := by dsimp only [b]; rw [← Real.exp_add]; simp
  have hq0_nn : ∀ k, 0 ≤ q0 k := fun k => by
    dsimp only [q0]
    have : 0 ≤ 1 - δ := by linarith
    have : 0 < 1 - b := by linarith
    have : 0 < 1 + 3 * b := by linarith
    positivity
  have hq0_ratio : ∀ k : ℤ, q0 k ≤ Real.exp ε * q0 (k - d) := by
    intro k
    have hdiff : ((k - d).natAbs + 1) / 2 ≤ (k.natAbs + 1) / 2 + 1 := by omega
    have hpow : b ^ ((k.natAbs + 1) / 2 + 1) ≤ b ^ (((k - d).natAbs + 1) / 2) :=
      pow_le_pow_of_le_one (le_of_lt hb_pos) (le_of_lt hb_lt1) hdiff
    have hpow2 : b ^ ((k.natAbs + 1) / 2) ≤ Real.exp ε * b ^ (((k - d).natAbs + 1) / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos ε))
      rw [pow_succ] at h1
      have h2 : Real.exp ε * (b ^ ((k.natAbs + 1) / 2) * b) = b ^ ((k.natAbs + 1) / 2) := by
        linear_combination b ^ ((k.natAbs + 1) / 2) * hmul
      linarith
    have hc : 0 ≤ (1 - δ) * ((1 - b) / (1 + 3 * b)) := by
      have : 0 ≤ 1 - δ := by linarith
      have : 0 < 1 - b := by linarith
      have : 0 < 1 + 3 * b := by linarith
      positivity
    dsimp only [q0]
    calc (1 - δ) * ((1 - b) / (1 + 3 * b)) * b ^ ((k.natAbs + 1) / 2)
        ≤ (1 - δ) * ((1 - b) / (1 + 3 * b)) * (Real.exp ε * b ^ (((k - d).natAbs + 1) / 2)) :=
          mul_le_mul_of_nonneg_left hpow2 hc
      _ = Real.exp ε * ((1 - δ) * ((1 - b) / (1 + 3 * b)) * b ^ (((k - d).natAbs + 1) / 2)) := by
          ring
  have hsum_q0 : Summable q0 :=
    ((hasSum_sensTwo_base0 (le_of_lt hb_pos) hb_lt1).mul_left
      ((1 - δ) * ((1 - b) / (1 + 3 * b)))).summable
  have hsum_q0_ind : Summable (S.indicator q0) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun j _ => hq0_nn j) k)
      (fun k => Set.indicator_le_self' (fun j _ => hq0_nn j) k) hsum_q0
  have hsum_delta : Summable (S.indicator (fun k : ℤ => if k = 0 then δ else 0)) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun j _ => by split_ifs <;> linarith) k)
      (fun k => Set.indicator_le_self' (fun j _ => by split_ifs <;> linarith) k)
      (hasSum_ite_eq (0 : ℤ) δ).summable
  have hsplit : ∑' k : ℤ, S.indicator (sensTwoZ0 hε hδ0 hδ1).pmf k =
      (∑' k : ℤ, S.indicator (fun j : ℤ => if j = 0 then δ else 0) k) +
      (∑' k : ℤ, S.indicator q0 k) := by
    rw [← hsum_delta.tsum_add hsum_q0_ind]
    congr 1; ext k
    by_cases hk : k ∈ S <;> simp [Set.indicator, hk, sensTwoZ0, q0, b]
  have hdelta_le : ∑' k : ℤ, S.indicator (fun j : ℤ => if j = 0 then δ else 0) k ≤ δ := by
    rw [tsum_eq_single (0 : ℤ)]
    · by_cases h0 : (0 : ℤ) ∈ S <;> simp [Set.indicator, h0, hδ0]
    · intro k hk; by_cases hkS : k ∈ S <;> simp [Set.indicator, hkS, hk]
  have hq_le : ∑' k : ℤ, S.indicator q0 k ≤
      Real.exp ε * ∑' k : ℤ, S.indicator (fun j => (sensTwoZ0 hε hδ0 hδ1).pmf (j - d)) k := by
    have hsh_p : Summable (S.indicator (fun j => (sensTwoZ0 hε hδ0 hδ1).pmf (j - d))) := by
      have hsh : Summable (fun j : ℤ => (sensTwoZ0 hε hδ0 hδ1).pmf (j - d)) :=
        (Equiv.subRight d).summable_iff.mpr (sensTwoZ0 hε hδ0 hδ1).hasSum_one.summable
      exact Summable.of_nonneg_of_le
        (fun k => Set.indicator_nonneg (fun j _ => (sensTwoZ0 hε hδ0 hδ1).nonneg _) k)
        (fun k => Set.indicator_le_self' (fun j _ => (sensTwoZ0 hε hδ0 hδ1).nonneg _) k) hsh
    rw [← tsum_mul_left]
    refine hsum_q0_ind.tsum_le_tsum (fun k => ?_) (hsh_p.mul_left _)
    by_cases hk : k ∈ S
    · simp only [Set.indicator_of_mem hk]
      have hpmf_ge : q0 (k - d) ≤ (sensTwoZ0 hε hδ0 hδ1).pmf (k - d) := by
        dsimp only [sensTwoZ0, q0, b]
        have : 0 ≤ (if k - d = 0 then δ else 0) := by split_ifs <;> linarith
        linarith
      exact le_trans (hq0_ratio k) (mul_le_mul_of_nonneg_left hpmf_ge (le_of_lt (Real.exp_pos ε)))
    · simp [Set.indicator, hk]
  linarith

lemma sensTwoZ0_at_zero {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (sensTwoZ0 hε hδ0 hδ1).pmf 0 = δ + (1 - δ) * ((Real.exp ε - 1) / (Real.exp ε + 3)) := by
  dsimp only [sensTwoZ0]
  have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have h1 : 1 + 3 * Real.exp (-ε) ≠ 0 := by linarith [Real.exp_pos (-ε)]
  have h2 : Real.exp ε + 3 ≠ 0 := by linarith [Real.exp_pos ε]
  have hfrac : (1 - Real.exp (-ε)) / (1 + 3 * Real.exp (-ε)) =
      (Real.exp ε - 1) / (Real.exp ε + 3) := by
    rw [div_eq_div_iff h1 h2]
    linear_combination -4 * hmul
  rw [hfrac]
  norm_num

/-- Helper: geometric sum on `ℤ` of `b ^ (k.natAbs / 2)` for `0 ≤ b < 1`. -/
lemma hasSum_sensTwo_base1 {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun k : ℤ => b ^ (k.natAbs / 2)) ((3 + b) / (1 - b)) := by
  have hgeom : HasSum (fun j : ℕ => b ^ (j + 1)) (b / (1 - b)) := by
    have h := (hasSum_geometric_of_lt_one hb0 hb1).mul_left b
    have h1 : (fun j : ℕ => b * b ^ j) = fun j : ℕ => b ^ (j + 1) := by
      ext j; rw [pow_succ']
    rw [h1, show b * (1 - b)⁻¹ = b / (1 - b) by ring] at h
    exact h
  have hpos : HasSum (fun n : ℕ => b ^ ((n + 1) / 2)) (1 + 2 * (b / (1 - b))) := by
    have heven : HasSum (fun j : ℕ => b ^ ((2 * j + 1) / 2)) (1 / (1 - b)) := by
      have h := hasSum_geometric_of_lt_one hb0 hb1
      rw [show (1 - b)⁻¹ = 1 / (1 - b) by ring] at h
      convert h using 1; ext j; congr 1; omega
    have hodd : HasSum (fun j : ℕ => b ^ ((2 * j + 1 + 1) / 2)) (b / (1 - b)) := by
      convert hgeom using 1; ext j; congr 1; omega
    have hcomb := heven.add hodd
    have hsum_eq : 1 / (1 - b) + b / (1 - b) = 1 + 2 * (b / (1 - b)) := by
      have h1mb : 1 - b ≠ 0 := by linarith
      field_simp; ring
    rw [hsum_eq] at hcomb
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => pow_nonneg hb0 _)]
    have hpartial : ∀ N : ℕ,
        ∑ n ∈ Finset.range (2 * N), b ^ ((n + 1) / 2) =
          ∑ j ∈ Finset.range N, (b ^ ((2 * j + 1) / 2) + b ^ ((2 * j + 1 + 1) / 2)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ← ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    have ht_even : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), b ^ ((n + 1) / 2)) atTop
        (nhds (1 + 2 * (b / (1 - b)))) := by
      simp_rw [hpartial]; exact hcomb.tendsto_sum_nat
    have ht_odd : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N + 1), b ^ ((n + 1) / 2)) atTop
        (nhds (1 + 2 * (b / (1 - b)))) := by
      have hterm : Tendsto (fun N : ℕ => b ^ ((2 * N + 1) / 2)) atTop (nhds 0) := by
        have h1 : (fun N : ℕ => b ^ ((2 * N + 1) / 2)) = fun N : ℕ => b ^ N := by
          ext N; congr 1; omega
        rw [h1]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
      have hadd := ht_even.add hterm
      rw [add_zero] at hadd
      refine hadd.congr fun N => ?_
      rw [Finset.sum_range_succ]
    rw [Metric.tendsto_nhds] at ht_even ht_odd ⊢
    intro η hη
    rcases Filter.eventually_atTop.mp (ht_even η hη) with ⟨N1, hN1⟩
    rcases Filter.eventually_atTop.mp (ht_odd η hη) with ⟨N2, hN2⟩
    refine Filter.eventually_atTop.mpr ⟨2 * max N1 N2, fun m hm => ?_⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : N1 ≤ k := by omega
      have h2k : k + k = 2 * k := by omega
      rw [h2k]; exact hN1 k hk
    · have hk : N2 ≤ k := by omega
      exact hN2 k hk
  have hpos' : HasSum (fun n : ℕ => b ^ (((n + 1 : ℕ) : ℤ).natAbs / 2))
      (1 + 2 * (b / (1 - b))) := by
    convert hpos using 1
    ext n
    have hnat : (((n + 1 : ℕ) : ℤ).natAbs) = n + 1 := Int.natAbs_natCast (n + 1)
    rw [hnat]
  have htot := hasSum_int_of_even_nat (f := fun k : ℤ => b ^ (k.natAbs / 2))
    (fun k => by simp [Int.natAbs_neg]) hpos'
  have hval : b ^ ((0 : ℤ).natAbs / 2) + 2 * (1 + 2 * (b / (1 - b))) = (3 + b) / (1 - b) := by
    have h1mb : 1 - b ≠ 0 := by linarith
    norm_num
    field_simp; ring
  rwa [hval] at htot

/-- Witness `Z₁` achieving `P[|Z₁| ≤ 1] = δ + (1 - δ) * 3(e^ε - 1)/(3 e^ε + 1)` under
sensitivity-2 `(ε, δ)`-DP. -/
noncomputable def sensTwoZ1 {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : DiscretePMF where
  pmf k :=
    (if k = 0 then δ else 0) +
      (1 - δ) * ((1 - Real.exp (-ε)) / (3 + Real.exp (-ε))) *
        Real.exp (-ε) ^ (k.natAbs / 2)
  nonneg k := by
    have hb_pos : 0 < Real.exp (-ε) := Real.exp_pos (-ε)
    have hb_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : 0 ≤ (if k = 0 then δ else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (1 - δ) * ((1 - Real.exp (-ε)) / (3 + Real.exp (-ε))) *
        Real.exp (-ε) ^ (k.natAbs / 2) := by
      have : 0 ≤ 1 - δ := by linarith
      have : 0 < 1 - Real.exp (-ε) := by linarith
      have : 0 < 3 + Real.exp (-ε) := by linarith
      positivity
    linarith
  hasSum_one := by
    set b := Real.exp (-ε)
    have hb0 : 0 ≤ b := le_of_lt (Real.exp_pos (-ε))
    have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1 : HasSum (fun k : ℤ => if k = 0 then δ else 0) δ := hasSum_ite_eq (0 : ℤ) δ
    have h2 := (hasSum_sensTwo_base1 hb0 hb1).mul_left ((1 - δ) * ((1 - b) / (3 + b)))
    have h3 := h1.add h2
    have hval : δ + (1 - δ) * ((1 - b) / (3 + b)) * ((3 + b) / (1 - b)) = 1 := by
      have h1mb : 1 - b ≠ 0 := by linarith
      have h3b : 3 + b ≠ 0 := by linarith
      field_simp; ring
    rw [hval] at h3
    exact h3

lemma sensTwoZ1_is_edp {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsSensTwoEDP ε δ (sensTwoZ1 hε hδ0 hδ1) := by
  classical
  intro S d hd
  have hd_bounds : -2 ≤ d ∧ d ≤ 2 := abs_le.mp hd
  set b := Real.exp (-ε)
  let q1 : ℤ → ℝ := fun k => (1 - δ) * ((1 - b) / (3 + b)) * b ^ (k.natAbs / 2)
  have hb_pos : 0 < b := Real.exp_pos (-ε)
  have hb_lt1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hmul : Real.exp ε * b = 1 := by dsimp only [b]; rw [← Real.exp_add]; simp
  have hq1_nn : ∀ k, 0 ≤ q1 k := fun k => by
    dsimp only [q1]
    have : 0 ≤ 1 - δ := by linarith
    have : 0 < 1 - b := by linarith
    have : 0 < 3 + b := by linarith
    positivity
  have hq1_ratio : ∀ k : ℤ, q1 k ≤ Real.exp ε * q1 (k - d) := by
    intro k
    have hdiff : (k - d).natAbs / 2 ≤ k.natAbs / 2 + 1 := by omega
    have hpow : b ^ (k.natAbs / 2 + 1) ≤ b ^ ((k - d).natAbs / 2) :=
      pow_le_pow_of_le_one (le_of_lt hb_pos) (le_of_lt hb_lt1) hdiff
    have hpow2 : b ^ (k.natAbs / 2) ≤ Real.exp ε * b ^ ((k - d).natAbs / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.exp_pos ε))
      rw [pow_succ] at h1
      have h2 : Real.exp ε * (b ^ (k.natAbs / 2) * b) = b ^ (k.natAbs / 2) := by
        linear_combination b ^ (k.natAbs / 2) * hmul
      linarith
    have hc : 0 ≤ (1 - δ) * ((1 - b) / (3 + b)) := by
      have : 0 ≤ 1 - δ := by linarith
      have : 0 < 1 - b := by linarith
      have : 0 < 3 + b := by linarith
      positivity
    dsimp only [q1]
    calc (1 - δ) * ((1 - b) / (3 + b)) * b ^ (k.natAbs / 2)
        ≤ (1 - δ) * ((1 - b) / (3 + b)) * (Real.exp ε * b ^ ((k - d).natAbs / 2)) :=
          mul_le_mul_of_nonneg_left hpow2 hc
      _ = Real.exp ε * ((1 - δ) * ((1 - b) / (3 + b)) * b ^ ((k - d).natAbs / 2)) := by ring
  have hsum_q1 : Summable q1 :=
    ((hasSum_sensTwo_base1 (le_of_lt hb_pos) hb_lt1).mul_left
      ((1 - δ) * ((1 - b) / (3 + b)))).summable
  have hsum_q1_ind : Summable (S.indicator q1) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun j _ => hq1_nn j) k)
      (fun k => Set.indicator_le_self' (fun j _ => hq1_nn j) k) hsum_q1
  have hsum_delta : Summable (S.indicator (fun k : ℤ => if k = 0 then δ else 0)) :=
    Summable.of_nonneg_of_le (fun k => Set.indicator_nonneg (fun j _ => by split_ifs <;> linarith) k)
      (fun k => Set.indicator_le_self' (fun j _ => by split_ifs <;> linarith) k)
      (hasSum_ite_eq (0 : ℤ) δ).summable
  have hsplit : ∑' k : ℤ, S.indicator (sensTwoZ1 hε hδ0 hδ1).pmf k =
      (∑' k : ℤ, S.indicator (fun j : ℤ => if j = 0 then δ else 0) k) +
      (∑' k : ℤ, S.indicator q1 k) := by
    rw [← hsum_delta.tsum_add hsum_q1_ind]
    congr 1; ext k
    by_cases hk : k ∈ S <;> simp [Set.indicator, hk, sensTwoZ1, q1, b]
  have hdelta_le : ∑' k : ℤ, S.indicator (fun j : ℤ => if j = 0 then δ else 0) k ≤ δ := by
    rw [tsum_eq_single (0 : ℤ)]
    · by_cases h0 : (0 : ℤ) ∈ S <;> simp [Set.indicator, h0, hδ0]
    · intro k hk; by_cases hkS : k ∈ S <;> simp [Set.indicator, hkS, hk]
  have hq_le : ∑' k : ℤ, S.indicator q1 k ≤
      Real.exp ε * ∑' k : ℤ, S.indicator (fun j => (sensTwoZ1 hε hδ0 hδ1).pmf (j - d)) k := by
    have hsh_p : Summable (S.indicator (fun j => (sensTwoZ1 hε hδ0 hδ1).pmf (j - d))) := by
      have hsh : Summable (fun j : ℤ => (sensTwoZ1 hε hδ0 hδ1).pmf (j - d)) :=
        (Equiv.subRight d).summable_iff.mpr (sensTwoZ1 hε hδ0 hδ1).hasSum_one.summable
      exact Summable.of_nonneg_of_le
        (fun k => Set.indicator_nonneg (fun j _ => (sensTwoZ1 hε hδ0 hδ1).nonneg _) k)
        (fun k => Set.indicator_le_self' (fun j _ => (sensTwoZ1 hε hδ0 hδ1).nonneg _) k) hsh
    rw [← tsum_mul_left]
    refine hsum_q1_ind.tsum_le_tsum (fun k => ?_) (hsh_p.mul_left _)
    by_cases hk : k ∈ S
    · simp only [Set.indicator_of_mem hk]
      have hpmf_ge : q1 (k - d) ≤ (sensTwoZ1 hε hδ0 hδ1).pmf (k - d) := by
        dsimp only [sensTwoZ1, q1, b]
        have : 0 ≤ (if k - d = 0 then δ else 0) := by split_ifs <;> linarith
        linarith
      exact le_trans (hq1_ratio k) (mul_le_mul_of_nonneg_left hpmf_ge (le_of_lt (Real.exp_pos ε)))
    · simp [Set.indicator, hk]
  linarith

lemma sensTwoZ1_ball_one {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) 1, (sensTwoZ1 hε hδ0 hδ1).pmf k =
      δ + (1 - δ) * (3 * (Real.exp ε - 1) / (3 * Real.exp ε + 1)) := by
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only [sensTwoZ1]
  have hne1 : (-1 : ℤ) ≠ 0 := by decide
  have hne2 : (1 : ℤ) ≠ 0 := by decide
  simp only [hne1, hne2, ↓reduceIte]
  norm_num
  have hmul : Real.exp (-ε) * Real.exp ε = 1 := by rw [← Real.exp_add]; simp
  have h1 : 3 + Real.exp (-ε) ≠ 0 := by linarith [Real.exp_pos (-ε)]
  have h2 : 3 * Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
  have hfrac : 3 * ((1 - Real.exp (-ε)) / (3 + Real.exp (-ε))) =
      3 * (Real.exp ε - 1) / (3 * Real.exp ε + 1) := by
    rw [← mul_div_assoc, div_eq_div_iff h1 h2]
    linear_combination -12 * hmul
  have hsum : (1 - δ) * ((1 - Real.exp (-ε)) / (3 + Real.exp (-ε))) +
      (δ + (1 - δ) * ((1 - Real.exp (-ε)) / (3 + Real.exp (-ε))) +
        (1 - δ) * ((1 - Real.exp (-ε)) / (3 + Real.exp (-ε)))) =
      δ + (1 - δ) * (3 * ((1 - Real.exp (-ε)) / (3 + Real.exp (-ε)))) := by ring
  rw [hsum, hfrac]

/-- **Theorem C(2) (Impossibility of Universal Ball Optimality at Sensitivity `Δ = 2`)**:
For ALL `ε > 0` and ALL `δ ∈ [0, 1)`, NO single sensitivity-2 `(ε, δ)`-DP distribution `Z`
on `ℤ` can simultaneously maximize `Pr[|Z| = 0]` and `Pr[|Z| ≤ 1]`. -/
theorem sensitivity_two_impossibility {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ ∃ Z : DiscretePMF, IsSensTwoEDP ε δ Z ∧
      (∀ W : DiscretePMF, IsSensTwoEDP ε δ W → W.pmf 0 ≤ Z.pmf 0) ∧
      (∀ W : DiscretePMF, IsSensTwoEDP ε δ W →
        ∑ k ∈ Finset.Icc (-1 : ℤ) 1, W.pmf k ≤ ∑ k ∈ Finset.Icc (-1 : ℤ) 1, Z.pmf k) := by
  rintro ⟨Z, hZ_dp, hZ0, hZ1⟩
  have hbound := sens_two_tradeoff_bound Z hZ_dp
  have hM0 : δ + (1 - δ) * ((Real.exp ε - 1) / (Real.exp ε + 3)) ≤ Z.pmf 0 := by
    rw [← sensTwoZ0_at_zero hε hδ0 hδ1]
    exact hZ0 (sensTwoZ0 hε hδ0 hδ1) (sensTwoZ0_is_edp hε hδ0 hδ1)
  have hM1 : δ + (1 - δ) * (3 * (Real.exp ε - 1) / (3 * Real.exp ε + 1)) ≤
      ∑ k ∈ Finset.Icc (-1 : ℤ) 1, Z.pmf k := by
    rw [← sensTwoZ1_ball_one hε hδ0 hδ1]
    exact hZ1 (sensTwoZ1 hε hδ0 hδ1) (sensTwoZ1_is_edp hε hδ0 hδ1)
  set E := Real.exp ε
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr hε
  have hE_pos : 0 < E := Real.exp_pos ε
  have hgap : E * (δ + (1 - δ) * (3 * (E - 1) / (3 * E + 1))) +
      (δ + (1 - δ) * ((E - 1) / (E + 3))) - (E - 1 + 2 * δ) =
      2 * (1 - δ) * (E - 1) ^ 2 / ((3 * E + 1) * (E + 3)) := by
    have h1 : 3 * E + 1 ≠ 0 := by linarith
    have h2 : E + 3 ≠ 0 := by linarith
    field_simp; ring
  have hgap_pos : 0 < 2 * (1 - δ) * (E - 1) ^ 2 / ((3 * E + 1) * (E + 3)) := by
    have h1 : 0 < 1 - δ := by linarith
    have h2 : 0 < (E - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have h3 : 0 < 3 * E + 1 := by linarith
    have h4 : 0 < E + 3 := by linarith
    positivity
  have hcomb : E * (δ + (1 - δ) * (3 * (E - 1) / (3 * E + 1))) +
      (δ + (1 - δ) * ((E - 1) / (E + 3))) ≤ E - 1 + 2 * δ := by
    have hmul := mul_le_mul_of_nonneg_left hM1 (le_of_lt hE_pos)
    linarith
  linarith

/-! ### Section 3: Theorem C(3) — Necessity of Exchangeable Priors in Database Lifting -/

/-- Database `d₁ = (true, false, false)` of Hamming weight `1` in `{0, 1}^3`. -/
def nonexchDB1 : Fin 3 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => false

/-- Database `d₂ = (false, true, true)` of Hamming weight `2` in `{0, 1}^3` (Hamming distance 3
from `d₁`). -/
def nonexchDB2 : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

/-- Non-exchangeable prior on `{0, 1}^3` putting mass `1/2` on `d₁` and `1/2` on `d₂`. -/
noncomputable def nonexchPrior (d : Fin 3 → Bool) : ℝ :=
  if d = nonexchDB1 ∨ d = nonexchDB2 then 1 / 2 else 0

/-- Single-crossing threshold loss on count space `{0, 1, 2, 3}` with switching index `k 0 = 1`. -/
def stepLoss3 : SingleCrossingLoss 3 1 where
  L i a := if (i.val ≤ 1) == (a.val == 0) then 0 else 1
  k _ := 1
  k_ge _ := by omega
  k_le _ := by omega
  k_mono _ _ _ := le_rfl
  le_of_le_k i a hi := by fin_cases i <;> fin_cases a <;> simp_all
  le_of_k_lt i a hi := by fin_cases i <;> fin_cases a <;> simp_all

/-- Sensitivity-1 Hamming distance from `nonexchDB1` on `{0, 1}^3`. -/
def distFromDB1 (d : Fin 3 → Bool) : ℕ :=
  (if d 0 = true then 0 else 1) + (if d 1 = true then 1 else 0) + (if d 2 = true then 1 else 0)

lemma distFromDB1_update_true (d : Fin 3 → Bool) (j : Fin 3) (hj : d j = false) :
    (distFromDB1 (Function.update d j true) : ℤ) - (distFromDB1 d : ℤ) =
      if j = 0 then -1 else 1 := by
  cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;> fin_cases j <;>
    simp_all [distFromDB1, Function.update]

/-- Non-oblivious database mechanism on `{0, 1}^3` thresholding `distFromDB1 d + Tulap(ε, δ)`
at `3/2`. -/
noncomputable def nonexchDBMech (ε δ : ℝ) : DatabaseMechanism (Fin 3 → Bool) 1 where
  prob d a :=
    if a.val = 0 then tulapCDF ε δ (3 / 2 - (distFromDB1 d : ℝ))
    else 1 - tulapCDF ε δ (3 / 2 - (distFromDB1 d : ℝ))
  nonneg d a := by
    have hm := tulapCDF_mem_Icc ε δ (3 / 2 - (distFromDB1 d : ℝ))
    split_ifs <;> linarith [hm.1, hm.2]
  sum_eq_one d := by
    simp [Fin.sum_univ_two]

/-- **Theorem C(3) (Sharpness of Exchangeable Prior Assumption in Bayesian Database Lifting)**:
On `{0, 1}^3` with non-exchangeable prior `Π(100) = Π(011) = 1/2` and single-crossing loss
`stepLoss3`, for ALL `ε > 0` and ALL `δ ∈ [0, 1)`:
1. The non-oblivious database mechanism `nonexchDBMech ε δ` satisfies `IsDBPrefixFDP (f_edp ε δ)`.
2. Its Bayes risk is STRICTLY SMALLER than the Bayes risk of EVERY count-level prefix-`(ε, δ)`-DP
   mechanism `M : DirectMechanism 3 1`. -/
theorem nonexchangeable_prior_counterexample {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsDBPrefixFDP (f_edp ε δ) (nonexchDBMech ε δ) ∧
    ∀ M : DirectMechanism 3 1, IsPrefixFDP (f_edp ε δ) M →
      dbBayesRisk nonexchPrior stepLoss3.L (nonexchDBMech ε δ) <
        dbBayesRisk nonexchPrior stepLoss3.L (obliviousLift hammingWeight M) := by
  have hcnd_ge : ∀ x : ℝ, f_edp ε δ (1 - tulapCDF ε δ x) ≤ tulapCDF ε δ (x - 1) := by
    intro x
    by_cases hδ : δ = 0
    · subst hδ
      rw [tulapCDF_delta_zero hε, tulapCDF_delta_zero hε, tulapPureCDF_cnd_eq hε x]
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
      have h1 := (tulapCND hε hδpos hδ1).cnd_ge_ext (x : EReal)
      rw [shiftEReal_coe] at h1
      change f_edp ε δ (1 - tulapCDF ε δ x) ≤ tulapCDF ε δ (x + -1) at h1
      rwa [show x + -1 = x - 1 by ring] at h1
  have hcnd_symm_ge : ∀ x : ℝ, f_edp ε δ (tulapCDF ε δ x) ≤ 1 - tulapCDF ε δ (x + 1) := by
    intro x
    have h1 := hcnd_ge (-x)
    rw [tulapCDF_symm] at h1
    have hsub : 1 - (1 - tulapCDF ε δ x) = tulapCDF ε δ x := by ring
    have hneg : -x - 1 = -(x + 1) := by ring
    rw [hsub, hneg, tulapCDF_symm] at h1
    exact h1
  constructor
  · intro d j hj a
    have ha0 : a = 0 := Subsingleton.elim a 0
    subst ha0
    have hr : ∀ d' : Fin 3 → Bool,
        dbRowCDF (nonexchDBMech ε δ) d' (0 : Fin 1).castSucc =
          tulapCDF ε δ (3 / 2 - (distFromDB1 d' : ℝ)) := by
      intro d'
      unfold dbRowCDF nonexchDBMech
      have hfilt : Finset.univ.filter (fun b : Fin 2 => b ≤ (0 : Fin 1).castSucc) = {0} := by
        ext b; fin_cases b <;> decide
      rw [hfilt, Finset.sum_singleton]
      simp
    rw [hr d, hr (Function.update d j true)]
    have hdiff := distFromDB1_update_true d j hj
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte] at hdiff
      have hstep : 3 / 2 - (distFromDB1 (Function.update d j true) : ℝ) =
          (3 / 2 - (distFromDB1 d : ℝ)) + 1 := by
        rw [hj0]
        have hcast : (distFromDB1 (Function.update d 0 true) : ℝ) - (distFromDB1 d : ℝ) = -1 := by
          exact_mod_cast hdiff
        linarith
      rw [hstep]
      have hmono : tulapCDF ε δ (3 / 2 - (distFromDB1 d : ℝ)) ≤
          tulapCDF ε δ ((3 / 2 - (distFromDB1 d : ℝ)) + 1) :=
        tulapCDF_monotone hε hδ0 (by linarith)
      constructor
      · exact le_trans (hcnd_ge _) (tulapCDF_monotone hε hδ0 (by linarith))
      · have hanti : f_edp ε δ (tulapCDF ε δ ((3 / 2 - (distFromDB1 d : ℝ)) + 1)) ≤
            f_edp ε δ (tulapCDF ε δ (3 / 2 - (distFromDB1 d : ℝ))) :=
          f_edp_antitoneOn (tulapCDF_mem_Icc _ _ _) (tulapCDF_mem_Icc _ _ _) hmono
        have h2 := hcnd_symm_ge (3 / 2 - (distFromDB1 d : ℝ))
        linarith
    · simp only [hj0, ↓reduceIte] at hdiff
      have hstep : 3 / 2 - (distFromDB1 (Function.update d j true) : ℝ) =
          (3 / 2 - (distFromDB1 d : ℝ)) - 1 := by
        have hcast : (distFromDB1 (Function.update d j true) : ℝ) - (distFromDB1 d : ℝ) = 1 := by
          exact_mod_cast hdiff
        linarith
      rw [hstep]
      constructor
      · exact hcnd_ge _
      · have := hcnd_symm_ge ((3 / 2 - (distFromDB1 d : ℝ)) - 1)
        simpa only [sub_add_cancel] using this
  · intro M hM
    have hne : nonexchDB1 ≠ nonexchDB2 := by
      intro h; have := congrFun h 0; simp [nonexchDB1, nonexchDB2] at this
    have hwt1 : hammingWeight nonexchDB1 = 1 := by decide
    have hwt2 : hammingWeight nonexchDB2 = 2 := by decide
    have hdist1 : distFromDB1 nonexchDB1 = 0 := by decide
    have hdist2 : distFromDB1 nonexchDB2 = 3 := by decide
    have hrisk_pair : ∀ (M_D : DatabaseMechanism (Fin 3 → Bool) 1),
        dbBayesRisk nonexchPrior stepLoss3.L M_D =
          (1 / 2) * dbMechRisk hammingWeight stepLoss3.L M_D nonexchDB1 +
          (1 / 2) * dbMechRisk hammingWeight stepLoss3.L M_D nonexchDB2 := by
      intro M_D
      unfold dbBayesRisk
      have hsub : ∀ d : Fin 3 → Bool, d ∉ ({nonexchDB1, nonexchDB2} : Finset (Fin 3 → Bool)) →
          nonexchPrior d * dbMechRisk hammingWeight stepLoss3.L M_D d = 0 := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        simp [nonexchPrior, hd.1, hd.2]
      rw [← Finset.sum_subset (Finset.subset_univ {nonexchDB1, nonexchDB2}) (fun d _ hd => hsub d hd),
        Finset.sum_pair hne]
      simp [nonexchPrior]
    have hrisk_D : dbBayesRisk nonexchPrior stepLoss3.L (nonexchDBMech ε δ) =
        tulapCDF ε δ (-(3 / 2 : ℝ)) := by
      rw [hrisk_pair]
      unfold dbMechRisk nonexchDBMech stepLoss3
      simp only [hwt1, hwt2, hdist1, hdist2]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      have hsym := tulapCDF_symm ε δ (3 / 2)
      linarith
    have hrisk_M : dbBayesRisk nonexchPrior stepLoss3.L (obliviousLift hammingWeight M) =
        (1 / 2) * (1 - rowCDF M 1 (0 : Fin 1).castSucc) +
        (1 / 2) * rowCDF M 2 (0 : Fin 1).castSucc := by
      rw [hrisk_pair]
      unfold dbMechRisk obliviousLift stepLoss3
      simp only [hwt1, hwt2]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hsum1 : M.prob 1 0 + M.prob 1 1 = 1 := by
        have := M.sum_eq_one 1
        rwa [Fin.sum_univ_two] at this
      have hr1 : rowCDF M 1 (0 : Fin 1).castSucc = M.prob 1 0 := rowCDF_zero M 1
      have hr2 : rowCDF M 2 (0 : Fin 1).castSucc = M.prob 2 0 := rowCDF_zero M 2
      rw [hr1, hr2]
      norm_num
      linarith
    have hM_lb : (1 - δ) / (Real.exp ε + 1) ≤
        dbBayesRisk nonexchPrior stepLoss3.L (obliviousLift hammingWeight M) := by
      rw [hrisk_M]
      have hdp := hM ⟨1, by omega⟩ 0
      have h1 : 1 - δ - Real.exp ε * (1 - rowCDF M 1 (0 : Fin 1).castSucc) ≤
          rowCDF M 2 (0 : Fin 1).castSucc := by
        have := hdp.1
        unfold f_edp at this
        have hle : 1 - δ - Real.exp ε * (1 - rowCDF M 1 (0 : Fin 1).castSucc) ≤
            f_edp ε δ (1 - rowCDF M 1 (0 : Fin 1).castSucc) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        exact le_trans hle this
      have h2 : 1 - δ - Real.exp ε * rowCDF M 2 (0 : Fin 1).castSucc ≤
          1 - rowCDF M 1 (0 : Fin 1).castSucc := by
        have := hdp.2
        have hle : 1 - δ - Real.exp ε * rowCDF M 2 (0 : Fin 1).castSucc ≤
            f_edp ε δ (rowCDF M 2 (0 : Fin 1).castSucc) :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        exact le_trans hle this
      have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
      rw [div_le_iff₀ hden]
      linarith
    have hstrict : tulapCDF ε δ (-(3 / 2 : ℝ)) < (1 - δ) / (Real.exp ε + 1) := by
      rw [← tulapCDF_neg_half hε hδ0 hδ1]
      have hpos_half : 0 < tulapCDF ε δ (-(1 / 2 : ℝ)) := by
        rw [tulapCDF_neg_half hε hδ0 hδ1]
        have : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
        exact div_pos (by linarith) this
      by_cases hδ : δ = 0
      · subst hδ
        rw [tulapCDF_delta_zero hε, tulapCDF_delta_zero hε]
        exact tulapPureCDF_strictMono hε (by norm_num)
      · have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
        have hR := R_tulap_gt_half hε hδpos hδ1
        by_cases h32 : -(3 / 2 : ℝ) ≤ -R_tulap ε δ
        · rw [(tulapCDF_eq_zero_iff hε hδpos hδ1 (-(3 / 2 : ℝ))).mpr h32]
          exact hpos_half
        · exact tulapCDF_strictMono_support hε hδpos hδ1 (-(3 / 2)) (-(1 / 2))
            (le_of_lt (lt_of_not_ge h32)) (by linarith) (by norm_num)
    linarith

end FDPUniversalOptimality
