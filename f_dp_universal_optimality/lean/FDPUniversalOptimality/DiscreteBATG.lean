module

public import FDPUniversalOptimality.CompleteClass
public import FDPUniversalOptimality.TulapCND
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
set_option autoImplicit false

namespace FDPUniversalOptimality

open Filter Topology MeasureTheory Finset BigOperators

/-! ### Section 1: Pure `ε`-DP Continuous Tulap(`ε, 0`) CND (Ghosh–Roughgarden–Sundararajan) -/

/-- **Pure `ε`-DP Canonical Noise Distribution (`tulapPureCND`)**:
Unbounded-support (`R_ext = ⊤`) CND for pure `ε`-DP (`δ = 0`). -/
noncomputable def tulapPureCND {ε : ℝ} (hε : 0 < ε) :
    CanonicalNoiseCDF (f_edp_tradeOff hε le_rfl zero_lt_one) where
  F := tulapPureCDF ε
  R_ext := ⊤
  R_ext_pos := EReal.coe_lt_top 0
  continuous_F := tulapPureCDF_continuous
  monotone_F := (tulapPureCDF_strictMono hε).monotone
  mem_Icc_F := fun x =>
    let h := tulapPureCDF_mem_Ioo hε x
    ⟨le_of_lt h.1, le_of_lt h.2⟩
  symm_F := tulapPureCDF_symm ε
  tendsto_bot := tulapPureCDF_tendsto_bot hε
  tendsto_top := tulapPureCDF_tendsto_top hε
  eq_zero_iff := fun x => by
    have hpos := (tulapPureCDF_mem_Ioo hε x).1
    simp [ne_of_gt hpos]
  strictMono_support := fun _ _ _ _ hxy => tulapPureCDF_strictMono hε hxy
  cnd_eq := fun x _ => tulapPureCDF_cnd_eq hε x

/-- **Ghosh–Roughgarden–Sundararajan (STOC 2009) Pointwise Complete Class Theorem** for pure `ε`-DP. -/
theorem pure_eps_wald_complete_class {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ} (L : SingleCrossingLoss n m) (M : DirectMechanism n m)
    (hM : IsPrefixFDP (f_edp ε 0) M) :
    ∀ i : Fin (n + 1),
      mechRisk L.L
        (thresholdMech (tulapPureCND hε)
          (optThresholds (tulapPureCND hε) L M)
          (optThresholds_monotone (tulapPureCND hε) L M hM)) i ≤
        mechRisk L.L M i :=
  wald_complete_class_fDP (tulapPureCND hε) L M hM

/-- **Universal Bayesian Optimality for Pure `ε`-DP** (Ghosh–Roughgarden–Sundararajan). -/
theorem pure_eps_universal_bayes_optimal {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ} (π : Fin (n + 1) → ℝ) (hπ : ∀ i, 0 ≤ π i) (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP (f_edp ε 0) M →
        bayesRisk π L.L (thresholdMech (tulapPureCND hε) x hx) ≤ bayesRisk π L.L M :=
  universal_bayes_optimal (tulapPureCND hε) π hπ L

/-- **Universal Minimax Optimality for Pure `ε`-DP** (Gupte–Sundararajan, PODS 2010). -/
theorem pure_eps_universal_minimax_optimal {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ} (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP (f_edp ε 0) M →
        minimaxRisk L.L (thresholdMech (tulapPureCND hε) x hx) ≤ minimaxRisk L.L M :=
  universal_minimax_optimal (tulapPureCND hε) L

/-! ### Section 2: Discrete Rounded-Tulap / BATG PMF on `ℤ` -/

/-- A discrete probability mass function on `ℤ`. -/
structure DiscretePMF where
  pmf : ℤ → ℝ
  nonneg : ∀ k : ℤ, 0 ≤ pmf k
  hasSum_one : HasSum pmf 1

/-- Full `(ε, δ)`-DP for an oblivious additive discrete noise PMF on `ℤ` (unit sensitivity). -/
def IsDiscreteEDP (ε δ : ℝ) (p : DiscretePMF) : Prop :=
  ∀ S : Set ℤ,
    (∑' k : ℤ, S.indicator p.pmf k ≤
      Real.exp ε * (∑' k : ℤ, S.indicator (fun j => p.pmf (j - 1)) k) + δ) ∧
    (∑' k : ℤ, S.indicator (fun j => p.pmf (j - 1)) k ≤
      Real.exp ε * (∑' k : ℤ, S.indicator p.pmf k) + δ)

/-- Rounded-Tulap / BATG probability mass function on `ℤ`:
`batgPMF ε δ k = F_{ε,δ}(k + 1/2) - F_{ε,δ}(k - 1/2)`. -/
noncomputable def batgPMF (ε δ : ℝ) (k : ℤ) : ℝ :=
  tulapCDF ε δ ((k : ℝ) + 1 / 2) - tulapCDF ε δ ((k : ℝ) - 1 / 2)

lemma batgPMF_nonneg {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (k : ℤ) :
    0 ≤ batgPMF ε δ k := by
  unfold batgPMF
  linarith [tulapCDF_monotone hε hδ0 (by linarith : (k : ℝ) - 1 / 2 ≤ (k : ℝ) + 1 / 2)]

lemma batgPMF_symm (ε δ : ℝ) (k : ℤ) :
    batgPMF ε δ (-k) = batgPMF ε δ k := by
  unfold batgPMF
  have h1 : ((-k : ℤ) : ℝ) + 1 / 2 = -((k : ℝ) - 1 / 2) := by push_cast; ring
  have h2 : ((-k : ℤ) : ℝ) - 1 / 2 = -((k : ℝ) + 1 / 2) := by push_cast; ring
  rw [h1, h2, tulapCDF_symm, tulapCDF_symm]
  ring

lemma batgPMF_eq_setIntegral {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (k : ℤ) :
    batgPMF ε δ k = ∫ x in Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), tulapPDF ε δ x := by
  unfold batgPMF
  rw [← integral_Iic_tulapPDF hε hδ0 hδ1, ← integral_Iic_tulapPDF hε hδ0 hδ1]
  have hunion : Set.Iic ((k : ℝ) - 1 / 2) ∪ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) =
      Set.Iic ((k : ℝ) + 1 / 2) :=
    Set.Iic_union_Ioc_eq_Iic (by linarith)
  have hdisj : Disjoint (Set.Iic ((k : ℝ) - 1 / 2)) (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :=
    Set.Iic_disjoint_Ioc le_rfl
  have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    (tulapPDF_integrable hε hδ0).integrableOn (tulapPDF_integrable hε hδ0).integrableOn
  rw [hunion] at hadd
  linarith

lemma batgPMF_sub_one_eq_setIntegral {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (k : ℤ) :
    batgPMF ε δ (k - 1) =
      ∫ x in Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2), tulapPDF ε δ (x - 1) := by
  rw [batgPMF_eq_setIntegral hε hδ0 hδ1 (k - 1),
    ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  have hind : (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator
      (fun x => tulapPDF ε δ (x - 1)) =
      fun x => (Set.Ioc (((k - 1 : ℤ) : ℝ) - 1 / 2) (((k - 1 : ℤ) : ℝ) + 1 / 2)).indicator
        (tulapPDF ε δ) (x - 1) := by
    ext x
    by_cases hx : x ∈ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
    · have hx' : x - 1 ∈ Set.Ioc (((k - 1 : ℤ) : ℝ) - 1 / 2) (((k - 1 : ℤ) : ℝ) + 1 / 2) := by
        simp only [Set.mem_Ioc] at hx ⊢; push_cast; constructor <;> linarith [hx.1, hx.2]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x - 1 ∉ Set.Ioc (((k - 1 : ℤ) : ℝ) - 1 / 2) (((k - 1 : ℤ) : ℝ) + 1 / 2) := by
        intro h; simp only [Set.mem_Ioc] at h hx; push_cast at h
        exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hind]
  exact (MeasureTheory.integral_sub_right_eq_self
    ((Set.Ioc (((k - 1 : ℤ) : ℝ) - 1 / 2) (((k - 1 : ℤ) : ℝ) + 1 / 2)).indicator
      (tulapPDF ε δ)) 1).symm

/-- Exact telescoping sum of `batgPMF` over any integer interval `[a, b]`. -/
lemma sum_Icc_batgPMF (ε δ : ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, batgPMF ε δ k =
      tulapCDF ε δ ((b : ℝ) + 1 / 2) - tulapCDF ε δ ((a : ℝ) - 1 / 2) := by
  have haux : ∀ (d : ℕ) (a : ℤ),
      ∑ k ∈ Finset.Icc a (a + d), batgPMF ε δ k =
        tulapCDF ε δ (((a + d : ℤ) : ℝ) + 1 / 2) - tulapCDF ε δ ((a : ℝ) - 1 / 2) := by
    intro d
    induction d with
    | zero =>
      intro a
      simp [batgPMF]
    | succ d ih =>
      intro a
      have hset : Finset.Icc a (a + (d + 1 : ℕ)) =
          insert (a + (d + 1 : ℕ)) (Finset.Icc a (a + d)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : a + (d + 1 : ℕ) ∉ Finset.Icc a (a + d) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnotmem, ih a]
      unfold batgPMF
      have hcast : (((a + (d + 1 : ℕ) : ℤ) : ℝ) - 1 / 2) = (((a + d : ℤ) : ℝ) + 1 / 2) := by
        push_cast; ring
      rw [hcast]
      ring
  have hd : b = a + ((b - a).toNat : ℤ) := by omega
  have h := haux (b - a).toNat a
  rwa [← hd] at h

/-- **Exact Closed-Form Ball / Tail Identity for BATG (`batg_tail_eq`)**:
For every `m : ℕ`, `Pr[|Z_BATG| ≤ m] = 1 - 2 * tulapCDF ε δ (-m - 1/2)`. -/
theorem batg_tail_eq (ε δ : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), batgPMF ε δ k =
      1 - 2 * tulapCDF ε δ (-(m : ℝ) - 1 / 2) := by
  rw [sum_Icc_batgPMF ε δ (by omega : -(m : ℤ) ≤ (m : ℤ))]
  have hneg : ((m : ℤ) : ℝ) + 1 / 2 = -(-(m : ℝ) - 1 / 2) := by push_cast; ring
  have hcast : (((-(m : ℤ) : ℤ) : ℝ) - 1 / 2) = -(m : ℝ) - 1 / 2 := by push_cast; ring
  rw [hneg, hcast, tulapCDF_symm]
  ring

lemma tulapCDF_neg_nat_sub_half (ε δ : ℝ) (m : ℕ) :
    tulapCDF ε δ (-(m : ℝ) - 1 / 2) =
      max 0 (min 1 ((1 + 2 * tulapQ ε δ) *
        (Real.exp (-ε) ^ (m + 1) / (1 + Real.exp (-ε))) - tulapQ ε δ)) := by
  unfold tulapCDF
  rw [tulapPureCDF_neg_half_sub_nat]

/-- The unit intervals `Ioc (k - 1/2) (k + 1/2)` partition `ℝ` pairwise disjointly. -/
lemma pairwise_disjoint_unit_Ioc :
    Pairwise (Function.onFun Disjoint fun k : ℤ => Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  have h1 : (k₁ : ℝ) - 1 / 2 < (k₂ : ℝ) + 1 / 2 := lt_of_lt_of_le hx1.1 hx2.2
  have h2 : (k₂ : ℝ) - 1 / 2 < (k₁ : ℝ) + 1 / 2 := lt_of_lt_of_le hx2.1 hx1.2
  have hk1 : k₁ < k₂ + 1 := by exact_mod_cast (show (k₁ : ℝ) < ((k₂ + 1 : ℤ) : ℝ) by push_cast; linarith)
  have hk2 : k₂ < k₁ + 1 := by exact_mod_cast (show (k₂ : ℝ) < ((k₁ + 1 : ℤ) : ℝ) by push_cast; linarith)
  omega

lemma iUnion_unit_Ioc :
    (⋃ k : ℤ, Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
  refine ⟨⌈x - 1 / 2⌉, ?_, ?_⟩
  · have := Int.ceil_lt_add_one (x - 1 / 2)
    linarith
  · have := Int.le_ceil (x - 1 / 2)
    linarith

lemma batgPMF_hasSum_one {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    HasSum (batgPMF ε δ) 1 := by
  have h1 := MeasureTheory.hasSum_integral_iUnion
    (μ := volume) (f := tulapPDF ε δ)
    (fun k : ℤ => (measurableSet_Ioc : MeasurableSet (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))))
    pairwise_disjoint_unit_Ioc
    (tulapPDF_integrable hε hδ0).integrableOn
  rw [iUnion_unit_Ioc, MeasureTheory.setIntegral_univ, integral_tulapPDF_eq_one hε hδ0 hδ1] at h1
  refine h1.congr_fun fun k => batgPMF_eq_setIntegral hε hδ0 hδ1 k

/-- Packaged `DiscretePMF` for BATG / Rounded-Tulap(`ε, δ`). -/
noncomputable def batgDiscretePMF {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    DiscretePMF where
  pmf := batgPMF ε δ
  nonneg := batgPMF_nonneg hε hδ0
  hasSum_one := batgPMF_hasSum_one hε hδ0 hδ1

/-- **Full `(ε, δ)`-DP of BATG (`batg_is_edp`)**:
The discrete rounded-Tulap / BATG PMF satisfies full `(ε, δ)`-DP on EVERY subset `S : Set ℤ`. -/
theorem batg_is_edp {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsDiscreteEDP ε δ (batgDiscretePMF hε hδ0 hδ1) := by
  classical
  intro S
  let U : ℤ → Set ℝ := fun k =>
    if k ∈ S then Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) else ∅
  have hU_meas : ∀ k : ℤ, MeasurableSet (U k) := fun k => by
    unfold U; split_ifs
    · exact measurableSet_Ioc
    · exact MeasurableSet.empty
  have hU_disj : Pairwise (Function.onFun Disjoint U) := by
    intro k₁ k₂ hne
    dsimp only [U, Function.onFun]
    split_ifs
    · exact pairwise_disjoint_unit_Ioc hne
    · simp
    · simp
    · simp
  have hSR_meas : MeasurableSet (⋃ k : ℤ, U k) := MeasurableSet.iUnion hU_meas
  have hsum0 : ∫ x in ⋃ k : ℤ, U k, tulapPDF ε δ x =
      ∑' k : ℤ, S.indicator (batgPMF ε δ) k := by
    rw [MeasureTheory.integral_iUnion hU_meas hU_disj (tulapPDF_integrable hε hδ0).integrableOn]
    congr 1; ext k
    unfold U
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte, Set.indicator_of_mem]
      exact (batgPMF_eq_setIntegral hε hδ0 hδ1 k).symm
    · simp [hk]
  have hsum1 : ∫ x in ⋃ k : ℤ, U k, tulapPDF ε δ (x - 1) =
      ∑' k : ℤ, S.indicator (fun j => batgPMF ε δ (j - 1)) k := by
    rw [MeasureTheory.integral_iUnion hU_meas hU_disj
      ((tulapPDF_integrable hε hδ0).comp_sub_right 1).integrableOn]
    congr 1; ext k
    unfold U
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte, Set.indicator_of_mem]
      exact (batgPMF_sub_one_eq_setIntegral hε hδ0 hδ1 k).symm
    · simp [hk]
  have hdp := tulap_full_edp hε hδ0 hδ1 hSR_meas
  rw [hsum0, hsum1] at hdp
  exact hdp

/-! ### Section 3: Exact Universal Ball-Mass Optimality of BATG (LP-Dual Proof) -/

/-- Helper: summability of indicator of a `DiscretePMF`. -/
lemma DiscretePMF.summable_indicator (p : DiscretePMF) (S : Set ℤ) :
    Summable (S.indicator p.pmf) :=
  Summable.of_nonneg_of_le
    (fun k => Set.indicator_nonneg (fun j _ => p.nonneg j) k)
    (fun k => Set.indicator_le_self' (fun j _ => p.nonneg j) k)
    p.hasSum_one.summable

lemma DiscretePMF.tsum_indicator_shift_Ici (p : DiscretePMF) (j : ℤ) :
    ∑' k : ℤ, (Set.Ici j).indicator (fun n => p.pmf (n - 1)) k =
      ∑' k : ℤ, (Set.Ici (j - 1)).indicator p.pmf k := by
  have heq : (fun k : ℤ => (Set.Ici j).indicator (fun n => p.pmf (n - 1)) k) =
      fun k : ℤ => (Set.Ici (j - 1)).indicator p.pmf (k - 1) := by
    ext k
    by_cases hk : j ≤ k
    · have hk' : j - 1 ≤ k - 1 := by omega
      simp [Set.indicator, Set.mem_Ici, hk, hk']
    · have hk' : ¬(j - 1 ≤ k - 1) := by omega
      simp [Set.indicator, Set.mem_Ici, hk, hk']
  rw [heq]
  exact Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) ((Set.Ici (j - 1)).indicator p.pmf)

lemma DiscretePMF.tsum_indicator_shift_Iic (p : DiscretePMF) (j : ℤ) :
    ∑' k : ℤ, (Set.Iic j).indicator (fun n => p.pmf (n - 1)) k =
      ∑' k : ℤ, (Set.Iic (j - 1)).indicator p.pmf k := by
  have heq : (fun k : ℤ => (Set.Iic j).indicator (fun n => p.pmf (n - 1)) k) =
      fun k : ℤ => (Set.Iic (j - 1)).indicator p.pmf (k - 1) := by
    ext k
    by_cases hk : k ≤ j
    · have hk' : k - 1 ≤ j - 1 := by omega
      simp [Set.indicator, Set.mem_Iic, hk, hk']
    · have hk' : ¬(k - 1 ≤ j - 1) := by omega
      simp [Set.indicator, Set.mem_Iic, hk, hk']
  rw [heq]
  exact Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) ((Set.Iic (j - 1)).indicator p.pmf)

lemma DiscretePMF.tsum_Ici_add_Iic_compl (p : DiscretePMF) (j : ℤ) :
    (∑' k : ℤ, (Set.Ici j).indicator p.pmf k) +
      (∑' k : ℤ, (Set.Iic (j - 1)).indicator p.pmf k) = 1 := by
  rw [← (p.summable_indicator _).tsum_add (p.summable_indicator _)]
  have heq : (fun k : ℤ => (Set.Ici j).indicator p.pmf k + (Set.Iic (j - 1)).indicator p.pmf k) =
      p.pmf := by
    ext k
    by_cases hk : j ≤ k
    · have hk' : ¬(k ≤ j - 1) := by omega
      simp [Set.indicator, Set.mem_Ici, Set.mem_Iic, hk, hk']
    · have hk' : k ≤ j - 1 := by omega
      simp [Set.indicator, Set.mem_Ici, Set.mem_Iic, hk, hk']
  rw [heq, p.hasSum_one.tsum_eq]

lemma DiscretePMF.tsum_ball_add_tails (p : DiscretePMF) (m : ℕ) :
    (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), p.pmf k) +
      (∑' k : ℤ, (Set.Ici ((m : ℤ) + 1)).indicator p.pmf k) +
      (∑' k : ℤ, (Set.Iic (-(m : ℤ) - 1)).indicator p.pmf k) = 1 := by
  have hfin : ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), p.pmf k =
      ∑' k : ℤ, ((Finset.Icc (-(m : ℤ)) (m : ℤ) : Set ℤ)).indicator p.pmf k := by
    rw [tsum_eq_sum (s := Finset.Icc (-(m : ℤ)) (m : ℤ))]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hk)]
    · intro k hk
      rw [Set.indicator_of_notMem (by simpa using hk)]
  rw [hfin,
    ← (p.summable_indicator _).tsum_add (p.summable_indicator _),
    ← ((p.summable_indicator _).add (p.summable_indicator _)).tsum_add (p.summable_indicator _)]
  have heq : (fun k : ℤ =>
      ((Finset.Icc (-(m : ℤ)) (m : ℤ) : Set ℤ)).indicator p.pmf k +
      (Set.Ici ((m : ℤ) + 1)).indicator p.pmf k +
      (Set.Iic (-(m : ℤ) - 1)).indicator p.pmf k) = p.pmf := by
    ext k
    by_cases h1 : -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ)
    · have h2 : ¬((m : ℤ) + 1 ≤ k) := by omega
      have h3 : ¬(k ≤ -(m : ℤ) - 1) := by omega
      simp [Set.indicator, Set.mem_Ici, Set.mem_Iic, h1, h2, h3]
    · by_cases h2 : (m : ℤ) + 1 ≤ k
      · have h3 : ¬(k ≤ -(m : ℤ) - 1) := by omega
        simp [Set.indicator, Set.mem_Ici, Set.mem_Iic, h1, h2, h3]
      · have h3 : k ≤ -(m : ℤ) - 1 := by omega
        simp [Set.indicator, Set.mem_Ici, Set.mem_Iic, h1, h2, h3]
  rw [heq, p.hasSum_one.tsum_eq]

/-- **Theorem B(5) (Universal Simultaneous Ball-Mass Optimality of BATG)**:
For EVERY `ε > 0`, `δ ∈ [0, 1)`, EVERY `(ε, δ)`-DP discrete PMF `p` on `ℤ`, and EVERY
radius `m : ℕ`, `Pr[|Z_p| ≤ m] ≤ Pr[|Z_BATG| ≤ m]`. -/
theorem oblivious_edp_ball_le_batg {ε δ : ℝ} (hε : 0 < ε) (_hδ0 : 0 ≤ δ) (_hδ1 : δ < 1)
    (p : DiscretePMF) (hp : IsDiscreteEDP ε δ p) (m : ℕ) :
    ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), p.pmf k ≤
      ∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), batgPMF ε δ k := by
  let R : ℤ → ℝ := fun j => ∑' k : ℤ, (Set.Ici j).indicator p.pmf k
  let L : ℤ → ℝ := fun j => ∑' k : ℤ, (Set.Iic (-j)).indicator p.pmf k
  set b := Real.exp (-ε)
  have hb_pos : 0 < b := Real.exp_pos (-ε)
  have hb_lt1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mb : 0 < 1 - b := by linarith
  have h1pb : 0 < 1 + b := by linarith
  have hmul : b * Real.exp ε = 1 := by dsimp only [b]; rw [← Real.exp_add]; simp
  -- Single-step tail inequalities: b * R j ≤ R (j + 1) + b * δ and b * L j ≤ L (j + 1) + b * δ
  have hR_step : ∀ j : ℤ, b * R j ≤ R (j + 1) + b * δ := by
    intro j
    have hdp := (hp (Set.Ici (j + 1))).2
    rw [p.tsum_indicator_shift_Ici (j + 1)] at hdp
    have hsub : j + 1 - 1 = j := by ring
    rw [hsub] at hdp
    have hdp' : R j ≤ Real.exp ε * R (j + 1) + δ := hdp
    have hmul_le := mul_le_mul_of_nonneg_left hdp' (le_of_lt hb_pos)
    calc b * R j ≤ b * (Real.exp ε * R (j + 1) + δ) := hmul_le
      _ = R (j + 1) + b * δ := by linear_combination R (j + 1) * hmul
  have hL_step : ∀ j : ℤ, b * L j ≤ L (j + 1) + b * δ := by
    intro j
    have hdp := (hp (Set.Iic (-j))).1
    rw [p.tsum_indicator_shift_Iic (-j)] at hdp
    have hsub : -j - 1 = -(j + 1) := by ring
    rw [hsub] at hdp
    have hdp' : L j ≤ Real.exp ε * L (j + 1) + δ := hdp
    have hmul_le := mul_le_mul_of_nonneg_left hdp' (le_of_lt hb_pos)
    calc b * L j ≤ b * (Real.exp ε * L (j + 1) + δ) := hmul_le
      _ = L (j + 1) + b * δ := by linear_combination L (j + 1) * hmul
  -- Multi-step iteration: b^d * R j ≤ R (j + d) + δ * b * (1 - b^d) / (1 - b)
  have hR_iter : ∀ (d : ℕ) (j : ℤ),
      b ^ d * R j ≤ R (j + d) + δ * b * (1 - b ^ d) / (1 - b) := by
    intro d
    induction d with
    | zero => intro j; simp
    | succ d ih =>
      intro j
      have h1 := ih j
      have h2 := hR_step (j + d)
      have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hb_pos)
      have hcast : j + (d + 1 : ℕ) = (j + d) + 1 := by push_cast; ring
      rw [hcast, pow_succ']
      have hid : b * (δ * b * (1 - b ^ d) / (1 - b)) + b * δ =
          δ * b * (1 - b * b ^ d) / (1 - b) := by
        have h1mb_ne : 1 - b ≠ 0 := ne_of_gt h1mb
        field_simp; ring
      linarith
  have hL_iter : ∀ (d : ℕ) (j : ℤ),
      b ^ d * L j ≤ L (j + d) + δ * b * (1 - b ^ d) / (1 - b) := by
    intro d
    induction d with
    | zero => intro j; simp
    | succ d ih =>
      intro j
      have h1 := ih j
      have h2 := hL_step (j + d)
      have h3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hb_pos)
      have hcast : j + (d + 1 : ℕ) = (j + d) + 1 := by push_cast; ring
      rw [hcast, pow_succ']
      have hid : b * (δ * b * (1 - b ^ d) / (1 - b)) + b * δ =
          δ * b * (1 - b * b ^ d) / (1 - b) := by
        have h1mb_ne : 1 - b ≠ 0 := ne_of_gt h1mb
        field_simp; ring
      linarith
  -- Key cancellation identity: (R 1 + L 1) + (R 0 + L 0) = 2
  have hsum_01 : (R 1 + L 1) + (R 0 + L 0) = 2 := by
    have h1 := p.tsum_Ici_add_Iic_compl 1
    have h2 := p.tsum_Ici_add_Iic_compl 0
    have hsub1 : (1 : ℤ) - 1 = 0 := rfl
    have hsub2 : (0 : ℤ) - 1 = -1 := rfl
    rw [hsub1] at h1
    rw [hsub2] at h2
    change R 1 + L 0 = 1 at h1
    change R 0 + L 1 = 1 at h2
    linarith
  -- Apply iteration to (j = 1, d = m) and (j = 0, d = m + 1)
  have hR1 := hR_iter m 1
  have hL1 := hL_iter m 1
  have hR0 := hR_iter (m + 1) 0
  have hL0 := hL_iter (m + 1) 0
  have hcast1 : (1 : ℤ) + (m : ℤ) = (m : ℤ) + 1 := by ring
  have hcast0 : (0 : ℤ) + ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  rw [hcast1] at hR1 hL1
  rw [hcast0] at hR0 hL0
  -- Multiply the (R 1 + L 1) bound by b and add to the (R 0 + L 0) bound!
  have hcomb1 : b ^ (m + 1) * (R 1 + L 1) ≤
      b * (R ((m : ℤ) + 1) + L ((m : ℤ) + 1)) + 2 * b * (δ * b * (1 - b ^ m) / (1 - b)) := by
    have hadd : b ^ m * (R 1 + L 1) ≤
        (R ((m : ℤ) + 1) + L ((m : ℤ) + 1)) + 2 * (δ * b * (1 - b ^ m) / (1 - b)) := by
      linarith
    have hmulb := mul_le_mul_of_nonneg_left hadd (le_of_lt hb_pos)
    rw [pow_succ']
    linarith
  have hcomb0 : b ^ (m + 1) * (R 0 + L 0) ≤
      (R ((m : ℤ) + 1) + L ((m : ℤ) + 1)) + 2 * (δ * b * (1 - b ^ (m + 1)) / (1 - b)) := by
    linarith
  have htot_bound : 2 * b ^ (m + 1) ≤
      (1 + b) * (R ((m : ℤ) + 1) + L ((m : ℤ) + 1)) +
        2 * (δ * b / (1 - b)) * (1 + b - 2 * b ^ (m + 1)) := by
    have hadd := add_le_add hcomb1 hcomb0
    have hlhs : b ^ (m + 1) * (R 1 + L 1) + b ^ (m + 1) * (R 0 + L 0) = 2 * b ^ (m + 1) := by
      linear_combination b ^ (m + 1) * hsum_01
    have hrhs : 2 * b * (δ * b * (1 - b ^ m) / (1 - b)) +
        2 * (δ * b * (1 - b ^ (m + 1)) / (1 - b)) =
        2 * (δ * b / (1 - b)) * (1 + b - 2 * b ^ (m + 1)) := by
      have h1mb_ne : 1 - b ≠ 0 := ne_of_gt h1mb
      rw [pow_succ']
      field_simp; ring
    linarith
  -- Deduce R (m + 1) + L (m + 1) ≥ 2 * tulapCDF ε δ (-m - 1/2)
  have htail_nonneg : 0 ≤ R ((m : ℤ) + 1) + L ((m : ℤ) + 1) := by
    apply add_nonneg
    · exact tsum_nonneg fun k => Set.indicator_nonneg (fun j _ => p.nonneg j) k
    · exact tsum_nonneg fun k => Set.indicator_nonneg (fun j _ => p.nonneg j) k
  have htail_lin : 2 * ((1 + 2 * tulapQ ε δ) * (b ^ (m + 1) / (1 + b)) - tulapQ ε δ) ≤
      R ((m : ℤ) + 1) + L ((m : ℤ) + 1) := by
    have hq : tulapQ ε δ = δ * b / (1 - b) := by
      unfold tulapQ; dsimp only [b]; ring
    rw [hq]
    have h1pb_ne : 1 + b ≠ 0 := ne_of_gt h1pb
    have h1mb_ne : 1 - b ≠ 0 := ne_of_gt h1mb
    have hdiv := (div_le_iff₀ h1pb).mpr (by linarith [htot_bound] :
      2 * b ^ (m + 1) - 2 * (δ * b / (1 - b)) * (1 + b - 2 * b ^ (m + 1)) ≤
        (R ((m : ℤ) + 1) + L ((m : ℤ) + 1)) * (1 + b))
    have halg : 2 * ((1 + 2 * (δ * b / (1 - b))) * (b ^ (m + 1) / (1 + b)) - δ * b / (1 - b)) =
        (2 * b ^ (m + 1) - 2 * (δ * b / (1 - b)) * (1 + b - 2 * b ^ (m + 1))) / (1 + b) := by
      field_simp; ring
    linarith
  have htail_ge : 2 * tulapCDF ε δ (-(m : ℝ) - 1 / 2) ≤ R ((m : ℤ) + 1) + L ((m : ℤ) + 1) := by
    rw [tulapCDF_neg_nat_sub_half]
    have hle_max : max 0 (min 1 ((1 + 2 * tulapQ ε δ) *
        (b ^ (m + 1) / (1 + b)) - tulapQ ε δ)) ≤
        max 0 ((1 + 2 * tulapQ ε δ) * (b ^ (m + 1) / (1 + b)) - tulapQ ε δ) :=
      max_le_max_left 0 (min_le_right _ _)
    have h2max : 2 * max 0 ((1 + 2 * tulapQ ε δ) * (b ^ (m + 1) / (1 + b)) - tulapQ ε δ) ≤
        R ((m : ℤ) + 1) + L ((m : ℤ) + 1) := by
      rcases le_total 0 ((1 + 2 * tulapQ ε δ) * (b ^ (m + 1) / (1 + b)) - tulapQ ε δ) with h | h
      · rw [max_eq_right h]; exact htail_lin
      · rw [max_eq_left h, mul_zero]; exact htail_nonneg
    dsimp only [b] at hle_max h2max
    linarith
  have hball := p.tsum_ball_add_tails m
  have hL_eq : L ((m : ℤ) + 1) = ∑' k : ℤ, (Set.Iic (-(m : ℤ) - 1)).indicator p.pmf k := by
    dsimp only [L]
    have hneg : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
    rw [hneg]
  rw [batg_tail_eq]
  change (∑ k ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), p.pmf k) + R ((m : ℤ) + 1) +
    (∑' k : ℤ, (Set.Iic (-(m : ℤ) - 1)).indicator p.pmf k) = 1 at hball
  rw [← hL_eq] at hball
  linarith

end FDPUniversalOptimality
