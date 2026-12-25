module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
set_option autoImplicit false

namespace FDPUniversalOptimality

open Filter Topology Finset BigOperators

/-! ### Section 1: Finite Shifts on `EReal` -/

/-- Shifting an extended real number by a finite real `c : ℝ`. -/
noncomputable def shiftERealFun (c : ℝ) : EReal → EReal
  | ⊥ => ⊥
  | ⊤ => ⊤
  | (r : ℝ) => ((r + c : ℝ) : EReal)

@[simp] lemma shiftERealFun_bot (c : ℝ) : shiftERealFun c ⊥ = ⊥ := rfl
@[simp] lemma shiftERealFun_top (c : ℝ) : shiftERealFun c ⊤ = ⊤ := rfl
@[simp] lemma shiftERealFun_coe (c r : ℝ) :
    shiftERealFun c (r : EReal) = ((r + c : ℝ) : EReal) := rfl

lemma shiftERealFun_comp (a b : ℝ) (x : EReal) :
    shiftERealFun a (shiftERealFun b x) = shiftERealFun (a + b) x := by
  cases x with
  | bot => rfl
  | top => rfl
  | coe r =>
    simp only [shiftERealFun_coe]
    congr 1
    ring

lemma shiftERealFun_zero (x : EReal) : shiftERealFun 0 x = x := by
  cases x with
  | bot => rfl
  | top => rfl
  | coe r => simp [shiftERealFun_coe]

lemma shiftERealFun_neg_apply (c : ℝ) (x : EReal) :
    shiftERealFun c (-x) = -(shiftERealFun (-c) x) := by
  cases x with
  | bot => simp
  | top => simp
  | coe r =>
    change shiftERealFun c ((-r : ℝ) : EReal) = -(((r + -c : ℝ) : EReal))
    simp only [shiftERealFun_coe]
    rw [← EReal.coe_neg]
    congr 1
    ring

lemma shiftERealFun_le_iff (c : ℝ) (x y : EReal) :
    shiftERealFun c x ≤ shiftERealFun c y ↔ x ≤ y := by
  cases x with
  | bot => simp
  | top =>
    cases y with
    | bot => simp
    | top => simp
    | coe s => simp
  | coe r =>
    cases y with
    | bot => simp
    | top => simp
    | coe s =>
      simp only [shiftERealFun_coe, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- Shifting `EReal` by a finite real `c` is an order isomorphism (hence a homeomorphism). -/
noncomputable def shiftEReal (c : ℝ) : EReal ≃o EReal where
  toFun := shiftERealFun c
  invFun := shiftERealFun (-c)
  left_inv x := by rw [shiftERealFun_comp, neg_add_cancel, shiftERealFun_zero]
  right_inv x := by rw [shiftERealFun_comp, add_neg_cancel, shiftERealFun_zero]
  map_rel_iff' := @shiftERealFun_le_iff c

@[simp] lemma shiftEReal_bot (c : ℝ) : shiftEReal c ⊥ = ⊥ := rfl
@[simp] lemma shiftEReal_top (c : ℝ) : shiftEReal c ⊤ = ⊤ := rfl
@[simp] lemma shiftEReal_coe (c r : ℝ) :
    shiftEReal c (r : EReal) = ((r + c : ℝ) : EReal) := rfl

lemma shiftEReal_comp (a b : ℝ) (x : EReal) :
    shiftEReal a (shiftEReal b x) = shiftEReal (a + b) x :=
  shiftERealFun_comp a b x

lemma shiftEReal_zero (x : EReal) : shiftEReal 0 x = x :=
  shiftERealFun_zero x

lemma shiftEReal_neg (c : ℝ) (x : EReal) :
    shiftEReal c (-x) = -(shiftEReal (-c) x) :=
  shiftERealFun_neg_apply c x

lemma shiftEReal_mono_const {a b : ℝ} (hab : a ≤ b) (x : EReal) :
    shiftEReal a x ≤ shiftEReal b x := by
  cases x with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [shiftEReal_coe, EReal.coe_le_coe_iff]
    linarith

lemma continuous_shiftEReal (c : ℝ) : Continuous (shiftEReal c) :=
  (shiftEReal c).toHomeomorph.continuous

/-! ### Section 2: Trade-off Functions and Canonical Noise Distributions -/

/-- A privacy trade-off function `f : [0, 1] → [0, 1]` satisfying the Blackwell/Dong–Roth–Su
axioms needed for Wald's complete class theorem. -/
structure TradeOffFn where
  f : ℝ → ℝ
  antitoneOn : AntitoneOn f (Set.Icc (0 : ℝ) 1)
  mem_Icc : ∀ α ∈ Set.Icc (0 : ℝ) 1, f α ∈ Set.Icc (0 : ℝ) 1
  map_one : f 1 = 0

/-- Extended CDF `F_ext : EReal → ℝ` sending `⊥ ↦ 0`, `⊤ ↦ 1`, and `(x : ℝ) ↦ F x`. -/
def extendCDF (F : ℝ → ℝ) : EReal → ℝ
  | ⊥ => 0
  | ⊤ => 1
  | (x : ℝ) => F x

@[simp] lemma extendCDF_bot (F : ℝ → ℝ) : extendCDF F ⊥ = 0 := rfl
@[simp] lemma extendCDF_top (F : ℝ → ℝ) : extendCDF F ⊤ = 1 := rfl
@[simp] lemma extendCDF_coe (F : ℝ → ℝ) (x : ℝ) : extendCDF F (x : EReal) = F x := rfl

/-- A Canonical Noise Distribution (CND) for trade-off function `T`, uniformly supporting
both bounded support `R_ext = (R : EReal)` (`0 < R`) and unbounded support `R_ext = ⊤`. -/
structure CanonicalNoiseCDF (T : TradeOffFn) where
  F : ℝ → ℝ
  R_ext : EReal
  R_ext_pos : (0 : EReal) < R_ext
  continuous_F : Continuous F
  monotone_F : Monotone F
  mem_Icc_F : ∀ x : ℝ, F x ∈ Set.Icc (0 : ℝ) 1
  symm_F : ∀ x : ℝ, F (-x) = 1 - F x
  tendsto_bot : Tendsto F atBot (nhds 0)
  tendsto_top : Tendsto F atTop (nhds 1)
  eq_zero_iff : ∀ x : ℝ, F x = 0 ↔ (x : EReal) ≤ -R_ext
  strictMono_support : ∀ x y : ℝ, -R_ext ≤ (x : EReal) → (y : EReal) ≤ R_ext → x < y → F x < F y
  cnd_eq : ∀ x : ℝ, (x : EReal) ≤ R_ext → F (x - 1) = T.f (1 - F x)

namespace CanonicalNoiseCDF

variable {T : TradeOffFn} (N : CanonicalNoiseCDF T)

/-- Extended CDF of `N` on `EReal`. -/
def F_ext : EReal → ℝ := extendCDF N.F

@[simp] lemma F_ext_bot : N.F_ext ⊥ = 0 := rfl
@[simp] lemma F_ext_top : N.F_ext ⊤ = 1 := rfl
@[simp] lemma F_ext_coe (x : ℝ) : N.F_ext (x : EReal) = N.F x := rfl

lemma R_ext_ne_bot : N.R_ext ≠ ⊥ := by
  intro h
  have hpos := N.R_ext_pos
  rw [h] at hpos
  exact not_lt_bot hpos

lemma neg_R_ext_lt_R_ext : -N.R_ext < N.R_ext := by
  have h0 : -N.R_ext < (0 : EReal) := by
    have := N.R_ext_pos
    cases hR : N.R_ext with
    | bot => exact absurd hR N.R_ext_ne_bot
    | top => simp
    | coe R =>
      rw [hR] at this
      have hRpos : (0 : ℝ) < R := EReal.coe_lt_coe_iff.mp this
      change ((-R : ℝ) : EReal) < ((0 : ℝ) : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
  exact lt_trans h0 N.R_ext_pos

lemma mem_Icc_F_ext (x : EReal) : N.F_ext x ∈ Set.Icc (0 : ℝ) 1 := by
  cases x with
  | bot => exact ⟨le_rfl, zero_le_one⟩
  | top => exact ⟨zero_le_one, le_rfl⟩
  | coe r => exact N.mem_Icc_F r

lemma monotone_F_ext : Monotone N.F_ext := by
  intro x y hxy
  cases x with
  | bot => exact (N.mem_Icc_F_ext y).1
  | top =>
    have hy : y = ⊤ := top_unique hxy
    subst hy; exact le_rfl
  | coe r =>
    cases y with
    | bot => exact absurd hxy (by simp)
    | top => exact (N.mem_Icc_F r).2
    | coe s => exact N.monotone_F (EReal.coe_le_coe_iff.mp hxy)

lemma symm_F_ext (x : EReal) : N.F_ext (-x) = 1 - N.F_ext x := by
  cases x with
  | bot => simp [F_ext]
  | top => simp [F_ext]
  | coe r =>
    change N.F (-r) = 1 - N.F r
    exact N.symm_F r

lemma eq_one_iff (x : ℝ) : N.F x = 1 ↔ N.R_ext ≤ (x : EReal) := by
  have hsym := N.symm_F (-x)
  rw [neg_neg] at hsym
  have h1 : N.F x = 1 ↔ N.F (-x) = 0 := by
    constructor <;> intro h <;> linarith
  rw [h1, N.eq_zero_iff (-x)]
  change ((-x : ℝ) : EReal) ≤ -N.R_ext ↔ N.R_ext ≤ (x : EReal)
  rw [EReal.coe_neg, EReal.neg_le_neg_iff]

lemma F_ext_eq_zero_iff (x : EReal) : N.F_ext x = 0 ↔ x ≤ -N.R_ext := by
  cases x with
  | bot => simp
  | top =>
    simp only [F_ext_top, one_ne_zero, false_iff, top_le_iff]
    intro h
    have : N.R_ext = ⊥ := by
      have := congrArg Neg.neg h
      simpa using this
    exact N.R_ext_ne_bot this
  | coe r => exact N.eq_zero_iff r

lemma F_ext_eq_one_iff (x : EReal) : N.F_ext x = 1 ↔ N.R_ext ≤ x := by
  cases x with
  | bot =>
    simp only [F_ext_bot, zero_ne_one, false_iff, le_bot_iff]
    exact N.R_ext_ne_bot
  | top => simp
  | coe r => exact N.eq_one_iff r

lemma F_ext_neg_R : N.F_ext (-N.R_ext) = 0 :=
  (N.F_ext_eq_zero_iff (-N.R_ext)).mpr le_rfl

lemma F_ext_R : N.F_ext N.R_ext = 1 :=
  (N.F_ext_eq_one_iff N.R_ext).mpr le_rfl

lemma strictMonoOn_F_ext : StrictMonoOn N.F_ext (Set.Icc (-N.R_ext) N.R_ext) := by
  intro x hx y hy hxy
  cases x with
  | bot =>
    cases y with
    | bot => exact absurd hxy (lt_irrefl _)
    | top => simp
    | coe s =>
      simp only [F_ext_bot, F_ext_coe]
      have h0 : 0 ≤ N.F s := (N.mem_Icc_F s).1
      have hne : N.F s ≠ 0 := by
        intro hzero
        have hle : (s : EReal) ≤ -N.R_ext := (N.eq_zero_iff s).mp hzero
        have hbot : -N.R_ext = ⊥ := le_bot_iff.mp hx.1
        rw [hbot] at hle
        exact absurd (le_bot_iff.mp hle) (EReal.coe_ne_bot s)
      exact lt_of_le_of_ne h0 (Ne.symm hne)
  | top => exact absurd hxy (not_lt_of_ge le_top)
  | coe r =>
    cases y with
    | bot => exact absurd hxy (not_lt_of_ge bot_le)
    | top =>
      simp only [F_ext_coe, F_ext_top]
      have h1 : N.F r ≤ 1 := (N.mem_Icc_F r).2
      have hne : N.F r ≠ 1 := by
        intro hone
        have hle : N.R_ext ≤ (r : EReal) := (N.eq_one_iff r).mp hone
        have htop : N.R_ext = ⊤ := top_unique hy.2
        rw [htop] at hle
        exact absurd (top_unique hle) (EReal.coe_ne_top r)
      exact lt_of_le_of_ne h1 hne
    | coe s =>
      exact N.strictMono_support r s hx.1 hy.2 (EReal.coe_lt_coe_iff.mp hxy)

lemma continuous_F_ext : Continuous N.F_ext := by
  rw [continuous_iff_continuousAt]
  intro x
  cases x with
  | coe r =>
    rw [ContinuousAt, EReal.nhds_coe, Filter.tendsto_map'_iff]
    exact N.continuous_F.continuousAt
  | top =>
    rw [ContinuousAt, F_ext_top, Metric.tendsto_nhds]
    intro ε hε
    have ht : ∀ᶠ r in atTop, dist (N.F r) 1 < ε :=
      (Metric.tendsto_nhds.mp N.tendsto_top) ε hε
    rcases Filter.eventually_atTop.mp ht with ⟨M, hM⟩
    have hmem : Set.Ioi (M : EReal) ∈ nhds (⊤ : EReal) :=
      Ioi_mem_nhds (EReal.coe_lt_top M)
    filter_upwards [hmem] with y hy
    cases y with
    | bot => exact absurd (Set.mem_Ioi.mp hy) (not_lt_of_ge bot_le)
    | top => simp [hε]
    | coe r =>
      have hr : M ≤ r := le_of_lt (EReal.coe_lt_coe_iff.mp (Set.mem_Ioi.mp hy))
      exact hM r hr
  | bot =>
    rw [ContinuousAt, F_ext_bot, Metric.tendsto_nhds]
    intro ε hε
    have ht : ∀ᶠ r in atBot, dist (N.F r) 0 < ε :=
      (Metric.tendsto_nhds.mp N.tendsto_bot) ε hε
    rcases Filter.eventually_atBot.mp ht with ⟨M, hM⟩
    have hmem : Set.Iio (M : EReal) ∈ nhds (⊥ : EReal) :=
      Iio_mem_nhds (EReal.bot_lt_coe M)
    filter_upwards [hmem] with y hy
    cases y with
    | top => exact absurd (Set.mem_Iio.mp hy) (not_lt_of_ge le_top)
    | bot => simp [hε]
    | coe r =>
      have hr : r ≤ M := le_of_lt (EReal.coe_lt_coe_iff.mp (Set.mem_Iio.mp hy))
      exact hM r hr

lemma f_zero_eq_one_of_top (hR : N.R_ext = ⊤) : T.f 0 = 1 := by
  have hle1 : T.f 0 ≤ 1 := (T.mem_Icc 0 ⟨le_rfl, zero_le_one⟩).2
  have hge1 : 1 ≤ T.f 0 := by
    have hlim : Tendsto (fun x : ℝ => N.F (x - 1)) atTop (nhds 1) :=
      N.tendsto_top.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
    have hbound : ∀ x : ℝ, N.F (x - 1) ≤ T.f 0 := by
      intro x
      have hx : (x : EReal) ≤ N.R_ext := by rw [hR]; exact le_top
      rw [N.cnd_eq x hx]
      have hFx := N.mem_Icc_F x
      exact T.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨by linarith [hFx.2], by linarith [hFx.1]⟩
        (by linarith [hFx.2])
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  linarith

lemma cnd_eq_ext (x : EReal) (hx : x ≤ N.R_ext) :
    N.F_ext (shiftEReal (-1) x) = T.f (1 - N.F_ext x) := by
  cases x with
  | bot =>
    simp [T.map_one]
  | top =>
    have hR : N.R_ext = ⊤ := top_unique hx
    simp [N.f_zero_eq_one_of_top hR]
  | coe r =>
    simp only [shiftEReal_coe, F_ext_coe]
    have : r + -1 = r - 1 := by ring
    rw [this]
    exact N.cnd_eq r hx

lemma cnd_ge_ext (x : EReal) :
    T.f (1 - N.F_ext x) ≤ N.F_ext (shiftEReal (-1) x) := by
  by_cases hx : x ≤ N.R_ext
  · exact le_of_eq (N.cnd_eq_ext x hx).symm
  · have hlt : N.R_ext < x := lt_of_not_ge hx
    have h1 : N.F_ext x = 1 := (N.F_ext_eq_one_iff x).mpr (le_of_lt hlt)
    rw [h1, sub_self]
    have hR : N.F_ext (shiftEReal (-1) N.R_ext) = T.f 0 := by
      have := N.cnd_eq_ext N.R_ext le_rfl
      rw [N.F_ext_R, sub_self] at this
      exact this
    rw [← hR]
    exact N.monotone_F_ext ((shiftEReal (-1)).monotone (le_of_lt hlt))

lemma cnd_symm_eq_ext (y : EReal) (hy : -N.R_ext ≤ y) :
    1 - N.F_ext (shiftEReal 1 y) = T.f (N.F_ext y) := by
  have hneg : -y ≤ N.R_ext := by
    have := EReal.neg_le_neg_iff.mpr hy
    simpa using this
  have h1 := N.cnd_eq_ext (-y) hneg
  rw [N.symm_F_ext y] at h1
  have hsub : 1 - (1 - N.F_ext y) = N.F_ext y := by ring
  rw [hsub] at h1
  rw [← h1]
  have hshift : shiftEReal (-1) (-y) = -(shiftEReal 1 y) := by
    simpa using shiftEReal_neg (-1) y
  rw [hshift, N.symm_F_ext]

lemma cnd_symm_ge_ext (y : EReal) :
    T.f (N.F_ext y) ≤ 1 - N.F_ext (shiftEReal 1 y) := by
  have h1 := N.cnd_ge_ext (-y)
  rw [N.symm_F_ext y] at h1
  have hsub : 1 - (1 - N.F_ext y) = N.F_ext y := by ring
  rw [hsub] at h1
  have hshift : shiftEReal (-1) (-y) = -(shiftEReal 1 y) := by
    simpa using shiftEReal_neg (-1) y
  rw [hshift, N.symm_F_ext] at h1
  exact h1

/-- Surjectivity of `N.F_ext` from `[-R_ext, R_ext]` onto `[0, 1]`. -/
lemma exists_F_ext_eq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (-N.R_ext) N.R_ext, N.F_ext x = p := by
  by_cases hp0 : p = 0
  · exact ⟨-N.R_ext, ⟨le_rfl, le_of_lt N.neg_R_ext_lt_R_ext⟩, by rw [hp0, N.F_ext_neg_R]⟩
  by_cases hp1 : p = 1
  · exact ⟨N.R_ext, ⟨le_of_lt N.neg_R_ext_lt_R_ext, le_rfl⟩, by rw [hp1, N.F_ext_R]⟩
  have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
  have hp_lt1 : p < 1 := lt_of_le_of_ne hp.2 hp1
  have ha : ∃ a : ℝ, N.F a < p := by
    have h := (Metric.tendsto_nhds.mp N.tendsto_bot) p hp_pos
    rcases Filter.eventually_atBot.mp h with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    have hd := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (N.mem_Icc_F M).1] at hd
    exact hd
  have hb : ∃ b : ℝ, p < N.F b := by
    have h := (Metric.tendsto_nhds.mp N.tendsto_top) (1 - p) (by linarith)
    rcases Filter.eventually_atTop.mp h with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    have hd := hM M le_rfl
    rw [Real.dist_eq, abs_of_nonpos (by linarith [(N.mem_Icc_F M).2])] at hd
    linarith
  rcases ha with ⟨a, ha⟩
  rcases hb with ⟨b, hb⟩
  have hab : a ≤ b := by
    by_contra hlt
    have hlt' : b < a := lt_of_not_ge hlt
    have := N.monotone_F (le_of_lt hlt')
    linarith
  have hivt := intermediate_value_Icc hab N.continuous_F.continuousOn
    ⟨le_of_lt ha, le_of_lt hb⟩
  rcases hivt with ⟨r, _, hFr⟩
  have hr_ge : -N.R_ext ≤ (r : EReal) := by
    by_contra hlt
    have hlt' : (r : EReal) < -N.R_ext := lt_of_not_ge hlt
    have h0 : N.F r = 0 := (N.eq_zero_iff r).mpr (le_of_lt hlt')
    linarith
  have hr_le : (r : EReal) ≤ N.R_ext := by
    by_contra hlt
    have hlt' : N.R_ext < (r : EReal) := lt_of_not_ge hlt
    have h1 : N.F r = 1 := (N.eq_one_iff r).mpr (le_of_lt hlt')
    linarith
  exact ⟨(r : EReal), ⟨hr_ge, hr_le⟩, hFr⟩

/-- Exact quantile function `q : ℝ → EReal` with `q 0 = -R_ext` and `q 1 = R_ext`
(Hostile-Referee Fix #1). -/
noncomputable def q (p : ℝ) : EReal :=
  if hp : p ∈ Set.Icc (0 : ℝ) 1 then
    Classical.choose (N.exists_F_ext_eq hp)
  else if p < 0 then -N.R_ext else N.R_ext

lemma q_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    -N.R_ext ≤ N.q p ∧ N.q p ≤ N.R_ext := by
  simp only [q, hp, ↓reduceDIte]
  exact (Classical.choose_spec (N.exists_F_ext_eq hp)).1

lemma F_ext_q {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    N.F_ext (N.q p) = p := by
  simp only [q, hp, ↓reduceDIte]
  exact (Classical.choose_spec (N.exists_F_ext_eq hp)).2

lemma q_F_ext {x : EReal} (hx1 : -N.R_ext ≤ x) (hx2 : x ≤ N.R_ext) :
    N.q (N.F_ext x) = x := by
  have hp : N.F_ext x ∈ Set.Icc (0 : ℝ) 1 := N.mem_Icc_F_ext x
  have hq_mem := N.q_mem_Icc hp
  have hEq : N.F_ext (N.q (N.F_ext x)) = N.F_ext x := N.F_ext_q hp
  exact N.strictMonoOn_F_ext.injOn hq_mem ⟨hx1, hx2⟩ hEq

lemma q_zero : N.q 0 = -N.R_ext := by
  have := N.q_F_ext le_rfl (le_of_lt N.neg_R_ext_lt_R_ext)
  rwa [N.F_ext_neg_R] at this

lemma q_one : N.q 1 = N.R_ext := by
  have := N.q_F_ext (le_of_lt N.neg_R_ext_lt_R_ext) le_rfl
  rwa [N.F_ext_R] at this

lemma strictMonoOn_q : StrictMonoOn N.q (Set.Icc (0 : ℝ) 1) := by
  intro p hp r hr hpr
  by_contra hle
  have hle' : N.q r ≤ N.q p := le_of_not_gt hle
  have hF := N.monotone_F_ext hle'
  rw [N.F_ext_q hr, N.F_ext_q hp] at hF
  linarith

end CanonicalNoiseCDF

/-! ### Section 3: Direct Mechanisms, Prefix-`f`-DP, Single-Crossing Loss, Threshold Mechanisms -/

/-- A row-stochastic matrix `Fin (n + 1) → Fin (m + 1) → ℝ` representing a direct mechanism
on count space `{0, …, n}` with ordered action space `{0, …, m}`. -/
@[ext]
structure DirectMechanism (n m : ℕ) where
  prob : Fin (n + 1) → Fin (m + 1) → ℝ
  nonneg : ∀ i a, 0 ≤ prob i a
  sum_eq_one : ∀ i, ∑ a : Fin (m + 1), prob i a = 1

/-- Row CDF `r_i(a) = ∑_{b ≤ a} M_{i, b}`. -/
def rowCDF {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) (a : Fin (m + 1)) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b ≤ a), M.prob i b

lemma rowCDF_nonneg {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) (a : Fin (m + 1)) :
    0 ≤ rowCDF M i a :=
  Finset.sum_nonneg (fun b _ => M.nonneg i b)

lemma rowCDF_le_one {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) (a : Fin (m + 1)) :
    rowCDF M i a ≤ 1 := by
  rw [← M.sum_eq_one i]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun b _ _ => M.nonneg i b)

lemma rowCDF_mem_Icc {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) (a : Fin (m + 1)) :
    rowCDF M i a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨rowCDF_nonneg M i a, rowCDF_le_one M i a⟩

lemma rowCDF_mono {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) :
    Monotone (rowCDF M i) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact le_trans hc hab
  · intro c _ _; exact M.nonneg i c

lemma rowCDF_zero {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) :
    rowCDF M i 0 = M.prob i 0 := by
  unfold rowCDF
  have h : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ 0) = {0} := by
    ext b
    simp
  rw [h, Finset.sum_singleton]

lemma rowCDF_last {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) :
    rowCDF M i (Fin.last m) = 1 := by
  unfold rowCDF
  have h : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ Fin.last m) = Finset.univ := by
    ext b
    simp [Fin.le_last]
  rw [h, M.sum_eq_one i]

lemma rowCDF_succ {n m : ℕ} (M : DirectMechanism n m) (i : Fin (n + 1)) (a : Fin m) :
    rowCDF M i a.succ = rowCDF M i a.castSucc + M.prob i a.succ := by
  unfold rowCDF
  have h : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ a.succ) =
      insert a.succ (Finset.univ.filter (fun b : Fin (m + 1) => b ≤ a.castSucc)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert]
  · ring
  · simp [Fin.le_iff_val_le_val]

/-- Prefix-`f`-DP: every prefix test `{0, …, a}` respects the trade-off function `f` between
adjacent counts `i` and `i + 1`. -/
def IsPrefixFDP (f : ℝ → ℝ) {n m : ℕ} (M : DirectMechanism n m) : Prop :=
  ∀ (i : Fin n) (a : Fin m),
    f (1 - rowCDF M i.castSucc a.castSucc) ≤ rowCDF M i.succ a.castSucc ∧
    f (rowCDF M i.succ a.castSucc) ≤ 1 - rowCDF M i.castSucc a.castSucc

/-- A single-crossing loss function `L(i, a)` with monotone switching indices `k : Fin m → ℤ`. -/
structure SingleCrossingLoss (n m : ℕ) where
  L : Fin (n + 1) → Fin (m + 1) → ℝ
  k : Fin m → ℤ
  k_ge : ∀ a : Fin m, -1 ≤ k a
  k_le : ∀ a : Fin m, k a ≤ (n : ℤ)
  k_mono : Monotone k
  le_of_le_k : ∀ (i : Fin (n + 1)) (a : Fin m), (i.val : ℤ) ≤ k a → L i a.castSucc ≤ L i a.succ
  le_of_k_lt : ∀ (i : Fin (n + 1)) (a : Fin m), k a < (i.val : ℤ) → L i a.succ ≤ L i a.castSucc

/-- Threshold CDF value at count `i` and action index `a : Fin (m + 1)`. -/
noncomputable def thresholdCDF {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (i : Fin (n + 1)) (a : Fin (m + 1)) : ℝ :=
  if h : a.val < m then
    N.F_ext (shiftEReal (-(i.val : ℝ)) (x ⟨a.val, h⟩))
  else
    1

lemma thresholdCDF_castSucc {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (i : Fin (n + 1)) (a : Fin m) :
    thresholdCDF N x i a.castSucc = N.F_ext (shiftEReal (-(i.val : ℝ)) (x a)) := by
  simp [thresholdCDF, a.isLt]

lemma thresholdCDF_last {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (i : Fin (n + 1)) :
    thresholdCDF N x i (Fin.last m) = 1 := by
  simp [thresholdCDF]

lemma thresholdCDF_mono {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    {x : Fin m → EReal} (hx : Monotone x) (i : Fin (n + 1)) :
    Monotone (thresholdCDF N x i) := by
  intro a b hab
  unfold thresholdCDF
  split_ifs with ha hb
  · exact N.monotone_F_ext ((shiftEReal _).monotone (hx hab))
  · exact (N.mem_Icc_F_ext _).2
  · exfalso
    have : a.val ≤ b.val := hab
    omega
  · exact le_rfl

/-- Threshold probability mass `M_x(i, a) = F_ext(x_a - i) - F_ext(x_{a-1} - i)`. -/
noncomputable def thresholdProb {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (i : Fin (n + 1)) (a : Fin (m + 1)) : ℝ :=
  if a.val = 0 then
    thresholdCDF N x i a
  else
    thresholdCDF N x i a - thresholdCDF N x i ⟨a.val - 1, by omega⟩

lemma thresholdProb_nonneg {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    {x : Fin m → EReal} (hx : Monotone x) (i : Fin (n + 1)) (a : Fin (m + 1)) :
    0 ≤ thresholdProb N x i a := by
  unfold thresholdProb
  split_ifs with h0
  · unfold thresholdCDF
    split_ifs
    · exact (N.mem_Icc_F_ext _).1
    · exact zero_le_one
  · have hle : (⟨a.val - 1, by omega⟩ : Fin (m + 1)) ≤ a := by
      simp [Fin.le_iff_val_le_val]
    linarith [thresholdCDF_mono N hx i hle]

lemma sum_thresholdProb_le {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (i : Fin (n + 1)) (a : Fin (m + 1)) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b ≤ a), thresholdProb N x i b =
      thresholdCDF N x i a := by
  induction a using Fin.inductionOn with
  | zero =>
    have h : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ 0) = {0} := by
      ext b; simp
    rw [h, Finset.sum_singleton]
    simp [thresholdProb]
  | succ a ih =>
    have h : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ a.succ) =
        insert a.succ (Finset.univ.filter (fun b : Fin (m + 1) => b ≤ a.castSucc)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    rw [h, Finset.sum_insert]
    · rw [ih]
      have hne : a.succ.val ≠ 0 := Nat.succ_ne_zero a.val
      unfold thresholdProb
      simp only [hne, ↓reduceIte]
      have heq : (⟨a.succ.val - 1, by omega⟩ : Fin (m + 1)) = a.castSucc := by
        ext; simp
      rw [heq]
      ring
    · simp [Fin.le_iff_val_le_val]

/-- The canonical threshold mechanism `M_x` for monotone thresholds `x : Fin m → EReal`. -/
noncomputable def thresholdMech {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (hx : Monotone x) : DirectMechanism n m where
  prob := thresholdProb N x
  nonneg := thresholdProb_nonneg N hx
  sum_eq_one := fun i => by
    have h := sum_thresholdProb_le N x i (Fin.last m)
    have hfilt : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ Fin.last m) = Finset.univ := by
      ext b; simp [Fin.le_last]
    rw [hfilt, thresholdCDF_last] at h
    exact h

lemma thresholdMech_rowCDF {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (hx : Monotone x) (i : Fin (n + 1)) (a : Fin m) :
    rowCDF (thresholdMech N x hx) i a.castSucc = N.F_ext (shiftEReal (-(i.val : ℝ)) (x a)) := by
  unfold rowCDF thresholdMech
  dsimp only
  rw [sum_thresholdProb_le, thresholdCDF_castSucc]

/-- Every monotone threshold mechanism of a CND satisfies prefix-`f`-DP. -/
theorem thresholdMech_prefixFDP {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (x : Fin m → EReal) (hx : Monotone x) :
    IsPrefixFDP T.f (thresholdMech N (n := n) x hx) := by
  intro i a
  rw [thresholdMech_rowCDF, thresholdMech_rowCDF]
  constructor
  · have hshift : shiftEReal (-(i.succ.val : ℝ)) (x a) =
        shiftEReal (-1) (shiftEReal (-(i.castSucc.val : ℝ)) (x a)) := by
      rw [shiftEReal_comp]
      have harg : -(i.succ.val : ℝ) = -1 + -(i.castSucc.val : ℝ) := by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [harg]
    rw [hshift]
    exact N.cnd_ge_ext _
  · have hshift : shiftEReal (-(i.castSucc.val : ℝ)) (x a) =
        shiftEReal 1 (shiftEReal (-(i.succ.val : ℝ)) (x a)) := by
      rw [shiftEReal_comp]
      have harg : -(i.castSucc.val : ℝ) = 1 + -(i.succ.val : ℝ) := by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [harg]
    rw [hshift]
    exact N.cnd_symm_ge_ext _

/-! ### Section 4: Risk, Abel Summation, and Theorem A (Wald's Complete Class Theorem) -/

/-- Expected risk of mechanism `M` at count `i` under loss `L`. -/
def mechRisk {n m : ℕ} (L : Fin (n + 1) → Fin (m + 1) → ℝ)
    (M : DirectMechanism n m) (i : Fin (n + 1)) : ℝ :=
  ∑ a : Fin (m + 1), L i a * M.prob i a

/-- Abel summation (summation by parts) expressing `mechRisk` via row CDFs. -/
lemma mechRisk_eq_abel {n m : ℕ} (L : Fin (n + 1) → Fin (m + 1) → ℝ)
    (M : DirectMechanism n m) (i : Fin (n + 1)) :
    mechRisk L M i =
      L i (Fin.last m) + ∑ a : Fin m, (L i a.castSucc - L i a.succ) * rowCDF M i a.castSucc := by
  unfold mechRisk
  have hgen : ∀ (k : Fin (m + 1)),
      ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b ≤ k), L i b * M.prob i b =
        L i k * rowCDF M i k +
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val < k.val),
          (L i a.castSucc - L i a.succ) * rowCDF M i a.castSucc := by
    intro k
    induction k using Fin.inductionOn with
    | zero =>
      have h1 : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ 0) = {0} := by
        ext b; simp
      have h2 : Finset.univ.filter (fun a : Fin m => a.val < (0 : Fin (m + 1)).val) = ∅ := by
        ext a; simp
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, add_zero, rowCDF_zero]
    | succ k ihk =>
      have h1 : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ k.succ) =
          insert k.succ (Finset.univ.filter (fun b : Fin (m + 1) => b ≤ k.castSucc)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      have h2 : Finset.univ.filter (fun a : Fin m => a.val < k.succ.val) =
          insert k (Finset.univ.filter (fun a : Fin m => a.val < k.castSucc.val)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      rw [h1, Finset.sum_insert (by simp [Fin.le_iff_val_le_val]), ihk,
        h2, Finset.sum_insert (by simp [Fin.val_castSucc]), rowCDF_succ M i k]
      ring
  have hlast := hgen (Fin.last m)
  have hfilt1 : Finset.univ.filter (fun b : Fin (m + 1) => b ≤ Fin.last m) = Finset.univ := by
    ext b; simp [Fin.le_last]
  have hfilt2 : Finset.univ.filter (fun a : Fin m => a.val < (Fin.last m).val) = Finset.univ := by
    ext a
    simp
  rw [hfilt1, hfilt2, rowCDF_last, mul_one] at hlast
  exact hlast

/-- Explicit optimal thresholds constructed from mechanism `M` and switching indices `L.k`
using `q 0 = -R_ext` and `q 1 = R_ext`. -/
noncomputable def optThresholds {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : SingleCrossingLoss n m) (M : DirectMechanism n m) (a : Fin m) : EReal :=
  if 0 ≤ L.k a then
    let k0 : Fin (n + 1) := ⟨(L.k a).toNat, by have := L.k_le a; omega⟩
    shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))
  else
    ⊥

/-- Forward CND induction: for `i ≥ k_a`, the threshold CDF is `≤ rowCDF M i a`. -/
lemma cnd_forward_le {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : SingleCrossingLoss n m) (M : DirectMechanism n m) (hM : IsPrefixFDP T.f M)
    (a : Fin m) (i : Fin (n + 1)) (hi : L.k a ≤ (i.val : ℤ)) :
    N.F_ext (shiftEReal (-(i.val : ℝ)) (optThresholds N L M a)) ≤ rowCDF M i a.castSucc := by
  unfold optThresholds
  split_ifs with hk
  · let k0 : Fin (n + 1) := ⟨(L.k a).toNat, by have := L.k_le a; omega⟩
    have haux : ∀ (d : ℕ) (t : Fin (n + 1)), t.val = k0.val + d →
        N.F_ext (shiftEReal (-(t.val : ℝ))
          (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc)))) ≤
          rowCDF M t a.castSucc := by
      intro d
      induction d with
      | zero =>
        intro t ht
        have ht_eq : t = k0 := Fin.ext (by omega)
        subst ht_eq
        rw [shiftEReal_comp, neg_add_cancel, shiftEReal_zero]
        rw [N.F_ext_q (rowCDF_mem_Icc M k0 a.castSucc)]
      | succ d ih =>
        intro t ht
        let j : Fin n := ⟨k0.val + d, by omega⟩
        have hj_cast : j.castSucc.val = k0.val + d := rfl
        have hj_succ : j.succ = t := Fin.ext (by change k0.val + d + 1 = t.val; omega)
        have hprev := ih j.castSucc hj_cast
        have harg_le : shiftEReal (-(j.castSucc.val : ℝ))
            (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))) ≤ N.R_ext := by
          rw [shiftEReal_comp]
          have hneg : -(j.castSucc.val : ℝ) + (k0.val : ℝ) ≤ 0 := by
            rw [hj_cast]; push_cast; linarith
          calc shiftEReal (-(j.castSucc.val : ℝ) + (k0.val : ℝ)) (N.q (rowCDF M k0 a.castSucc))
              ≤ shiftEReal 0 (N.q (rowCDF M k0 a.castSucc)) := shiftEReal_mono_const hneg _
            _ = N.q (rowCDF M k0 a.castSucc) := shiftEReal_zero _
            _ ≤ N.R_ext := (N.q_mem_Icc (rowCDF_mem_Icc M k0 a.castSucc)).2
        have hstep : shiftEReal (-(t.val : ℝ))
            (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))) =
            shiftEReal (-1) (shiftEReal (-(j.castSucc.val : ℝ))
              (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc)))) := by
          rw [shiftEReal_comp, shiftEReal_comp, shiftEReal_comp]
          have harg : -(t.val : ℝ) + (k0.val : ℝ) = -1 + -(j.castSucc.val : ℝ) + (k0.val : ℝ) := by
            have htv : t.val = j.castSucc.val + 1 := by omega
            rw [htv]; push_cast; ring
          rw [harg]
        rw [hstep, N.cnd_eq_ext _ harg_le, ← hj_succ]
        have hF_mem := N.mem_Icc_F_ext (shiftEReal (-(j.castSucc.val : ℝ))
            (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))))
        have hr_mem := rowCDF_mem_Icc M j.castSucc a.castSucc
        have hanti : T.f (1 - N.F_ext (shiftEReal (-(j.castSucc.val : ℝ))
            (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))))) ≤
            T.f (1 - rowCDF M j.castSucc a.castSucc) :=
          T.antitoneOn ⟨by linarith [hr_mem.2], by linarith [hr_mem.1]⟩
            ⟨by linarith [hF_mem.2], by linarith [hF_mem.1]⟩
            (by linarith [hprev])
        exact le_trans hanti (hM j a).1
    have hk0_le : k0.val ≤ i.val := by change (L.k a).toNat ≤ i.val; omega
    exact haux (i.val - k0.val) i (by omega)
  · simp [rowCDF_nonneg]

/-- Backward CND induction: for `i ≤ k_a`, `rowCDF M i a ≤` threshold CDF. -/
lemma cnd_backward_ge {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : SingleCrossingLoss n m) (M : DirectMechanism n m) (hM : IsPrefixFDP T.f M)
    (a : Fin m) (i : Fin (n + 1)) (hi : (i.val : ℤ) ≤ L.k a) :
    rowCDF M i a.castSucc ≤ N.F_ext (shiftEReal (-(i.val : ℝ)) (optThresholds N L M a)) := by
  have hk : 0 ≤ L.k a := le_trans (Int.natCast_nonneg i.val) hi
  unfold optThresholds
  simp only [hk, ↓reduceIte]
  let k0 : Fin (n + 1) := ⟨(L.k a).toNat, by have := L.k_le a; omega⟩
  have haux : ∀ (d : ℕ) (t : Fin (n + 1)), k0.val = t.val + d →
      rowCDF M t a.castSucc ≤
        N.F_ext (shiftEReal (-(t.val : ℝ))
          (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc)))) := by
    intro d
    induction d with
    | zero =>
      intro t ht
      have ht_eq : t = k0 := Fin.ext (by omega)
      subst ht_eq
      rw [shiftEReal_comp, neg_add_cancel, shiftEReal_zero]
      rw [N.F_ext_q (rowCDF_mem_Icc M k0 a.castSucc)]
    | succ d ih =>
      intro t ht
      let j : Fin n := ⟨t.val, by omega⟩
      have hj_cast : j.castSucc = t := Fin.ext rfl
      have hj_succ_val : j.succ.val = t.val + 1 := rfl
      have hnext := ih j.succ (by omega)
      have harg_ge : -N.R_ext ≤ shiftEReal (-(j.succ.val : ℝ))
          (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))) := by
        rw [shiftEReal_comp]
        have hpos : (0 : ℝ) ≤ -(j.succ.val : ℝ) + (k0.val : ℝ) := by
          have hle : j.succ.val ≤ k0.val := by omega
          have hle' : (j.succ.val : ℝ) ≤ (k0.val : ℝ) := Nat.cast_le.mpr hle
          linarith
        calc -N.R_ext
            ≤ N.q (rowCDF M k0 a.castSucc) := (N.q_mem_Icc (rowCDF_mem_Icc M k0 a.castSucc)).1
          _ = shiftEReal 0 (N.q (rowCDF M k0 a.castSucc)) := (shiftEReal_zero _).symm
          _ ≤ shiftEReal (-(j.succ.val : ℝ) + (k0.val : ℝ)) (N.q (rowCDF M k0 a.castSucc)) :=
              shiftEReal_mono_const hpos _
      have hstep : shiftEReal (-(t.val : ℝ))
          (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))) =
          shiftEReal 1 (shiftEReal (-(j.succ.val : ℝ))
            (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc)))) := by
        rw [shiftEReal_comp, shiftEReal_comp, shiftEReal_comp]
        have harg : -(t.val : ℝ) + (k0.val : ℝ) = 1 + -(j.succ.val : ℝ) + (k0.val : ℝ) := by
          rw [hj_succ_val]; push_cast; ring
        rw [harg]
      have hsymm := N.cnd_symm_eq_ext _ harg_ge
      rw [← hstep] at hsymm
      have hdp : rowCDF M t a.castSucc ≤ 1 - T.f (rowCDF M j.succ a.castSucc) := by
        have := (hM j a).2
        rw [hj_cast] at this
        linarith
      have hF_mem := N.mem_Icc_F_ext (shiftEReal (-(j.succ.val : ℝ))
          (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))))
      have hr_mem := rowCDF_mem_Icc M j.succ a.castSucc
      have hanti : T.f (N.F_ext (shiftEReal (-(j.succ.val : ℝ))
          (shiftEReal (k0.val : ℝ) (N.q (rowCDF M k0 a.castSucc))))) ≤
          T.f (rowCDF M j.succ a.castSucc) :=
        T.antitoneOn hr_mem hF_mem hnext
      linarith
  have hi_le : i.val ≤ k0.val := by change i.val ≤ (L.k a).toNat; omega
  exact haux (k0.val - i.val) i (by omega)

/-- Automatic monotonicity of `optThresholds N L M` across all boundary cases and
both finite and infinite `R_ext`. -/
theorem optThresholds_monotone {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : SingleCrossingLoss n m) (M : DirectMechanism n m) (hM : IsPrefixFDP T.f M) :
    Monotone (optThresholds N L M) := by
  intro a b hab
  by_cases ha : 0 ≤ L.k a
  · have hb : 0 ≤ L.k b := le_trans ha (L.k_mono hab)
    let kb : Fin (n + 1) := ⟨(L.k b).toNat, by have := L.k_le b; omega⟩
    have hka_le_kb : L.k a ≤ (kb.val : ℤ) := by
      change L.k a ≤ ((L.k b).toNat : ℤ)
      have := L.k_mono hab
      omega
    set u := shiftEReal (-(kb.val : ℝ)) (optThresholds N L M a)
    set v := shiftEReal (-(kb.val : ℝ)) (optThresholds N L M b)
    have hv_eq : v = N.q (rowCDF M kb b.castSucc) := by
      change shiftEReal (-(kb.val : ℝ)) (optThresholds N L M b) = _
      unfold optThresholds
      simp only [hb, ↓reduceIte]
      rw [shiftEReal_comp, neg_add_cancel, shiftEReal_zero]
    have hFu_le_Fv : N.F_ext u ≤ N.F_ext v := by
      calc N.F_ext u
          ≤ rowCDF M kb a.castSucc := cnd_forward_le N L M hM a kb hka_le_kb
        _ ≤ rowCDF M kb b.castSucc := rowCDF_mono M kb hab
        _ = N.F_ext v := by rw [hv_eq, N.F_ext_q (rowCDF_mem_Icc M kb b.castSucc)]
    have hu_le_R : u ≤ N.R_ext := by
      change shiftEReal (-(kb.val : ℝ)) (optThresholds N L M a) ≤ N.R_ext
      unfold optThresholds
      simp only [ha, ↓reduceIte]
      rw [shiftEReal_comp]
      set ka : Fin (n + 1) := ⟨(L.k a).toNat, by have := L.k_le a; omega⟩
      have hneg : -(kb.val : ℝ) + (ka.val : ℝ) ≤ 0 := by
        have : ka.val ≤ kb.val := by
          change (L.k a).toNat ≤ (L.k b).toNat
          have := L.k_mono hab; omega
        have : (ka.val : ℝ) ≤ (kb.val : ℝ) := Nat.cast_le.mpr this
        linarith
      calc shiftEReal (-(kb.val : ℝ) + (ka.val : ℝ)) (N.q (rowCDF M ka a.castSucc))
          ≤ shiftEReal 0 (N.q (rowCDF M ka a.castSucc)) := shiftEReal_mono_const hneg _
        _ = N.q (rowCDF M ka a.castSucc) := shiftEReal_zero _
        _ ≤ N.R_ext := (N.q_mem_Icc (rowCDF_mem_Icc M ka a.castSucc)).2
    have hv_mem : v ∈ Set.Icc (-N.R_ext) N.R_ext := by
      rw [hv_eq]; exact N.q_mem_Icc (rowCDF_mem_Icc M kb b.castSucc)
    have huv : u ≤ v := by
      by_contra hlt
      have hlt' : v < u := lt_of_not_ge hlt
      have hu_mem : u ∈ Set.Icc (-N.R_ext) N.R_ext :=
        ⟨le_trans hv_mem.1 (le_of_lt hlt'), hu_le_R⟩
      have hstrict := N.strictMonoOn_F_ext hv_mem hu_mem hlt'
      linarith
    exact (shiftEReal (-(kb.val : ℝ))).le_iff_le.mp huv
  · unfold optThresholds
    simp only [ha, ↓reduceIte]
    exact bot_le

/-- **Theorem A (Wald's Essentially Complete Class Theorem for `f`-DP)**:
For any prefix-`f`-DP mechanism `M` and any single-crossing loss `L`, the canonical
threshold mechanism `thresholdMech N (optThresholds N L M)` achieves pointwise risk
`≤ mechRisk L M i` for EVERY count `i : Fin (n + 1)`. -/
theorem wald_complete_class_fDP {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : SingleCrossingLoss n m) (M : DirectMechanism n m) (hM : IsPrefixFDP T.f M) :
    ∀ i : Fin (n + 1),
      mechRisk L.L (thresholdMech N (optThresholds N L M) (optThresholds_monotone N L M hM)) i ≤
        mechRisk L.L M i := by
  intro i
  rw [mechRisk_eq_abel, mechRisk_eq_abel]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro a _
  rw [thresholdMech_rowCDF]
  by_cases hi : (i.val : ℤ) ≤ L.k a
  · have hcoef : L.L i a.castSucc - L.L i a.succ ≤ 0 := by
      linarith [L.le_of_le_k i a hi]
    have hcdf := cnd_backward_ge N L M hM a i hi
    nlinarith
  · have hi' : L.k a < (i.val : ℤ) := lt_of_not_ge hi
    have hcoef : 0 ≤ L.L i a.castSucc - L.L i a.succ := by
      linarith [L.le_of_k_lt i a hi']
    have hcdf := cnd_forward_le N L M hM a i (le_of_lt hi')
    nlinarith

/-! ### Section 5: Theorem B(1)–(2) — Exact Bayesian & Minimax Attainment via `EReal` Compactness -/

/-- Bayes risk of mechanism `M` under prior `π` and loss `L`. -/
def bayesRisk {n m : ℕ} (π : Fin (n + 1) → ℝ) (L : Fin (n + 1) → Fin (m + 1) → ℝ)
    (M : DirectMechanism n m) : ℝ :=
  ∑ i : Fin (n + 1), π i * mechRisk L M i

/-- Worst-case (minimax) risk of mechanism `M` under loss `L`. -/
def minimaxRisk {n m : ℕ} (L : Fin (n + 1) → Fin (m + 1) → ℝ)
    (M : DirectMechanism n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => mechRisk L M i)

/-- Threshold risk as a function of arbitrary `x : Fin m → EReal` (via Abel summation). -/
noncomputable def thresholdRiskFun {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : Fin (n + 1) → Fin (m + 1) → ℝ) (x : Fin m → EReal) (i : Fin (n + 1)) : ℝ :=
  L i (Fin.last m) +
    ∑ a : Fin m, (L i a.castSucc - L i a.succ) * N.F_ext (shiftEReal (-(i.val : ℝ)) (x a))

lemma thresholdRiskFun_eq_mechRisk {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : Fin (n + 1) → Fin (m + 1) → ℝ) (x : Fin m → EReal) (hx : Monotone x)
    (i : Fin (n + 1)) :
    thresholdRiskFun N L x i = mechRisk L (thresholdMech N x hx) i := by
  rw [mechRisk_eq_abel]
  unfold thresholdRiskFun
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [thresholdMech_rowCDF]

lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_thresholdRiskFun {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : Fin (n + 1) → Fin (m + 1) → ℝ) (i : Fin (n + 1)) :
    Continuous (fun x : Fin m → EReal => thresholdRiskFun N L x i) := by
  unfold thresholdRiskFun
  refine continuous_const.add (continuous_sum_finset _ _ fun a _ => ?_)
  exact continuous_const.mul
    ((N.continuous_F_ext.comp (continuous_shiftEReal _)).comp (continuous_apply a))

/-- The set of monotone threshold vectors `{x : Fin m → EReal | Monotone x}` is compact
in the product topology on `Fin m → EReal` (Hostile-Referee Fix #3). -/
lemma isCompact_monotone_thresholds (m : ℕ) :
    IsCompact {x : Fin m → EReal | Monotone x} := by
  have hclosed : IsClosed {x : Fin m → EReal | Monotone x} := by
    have heq : {x : Fin m → EReal | Monotone x} =
        ⋂ (p : {p : Fin m × Fin m // p.1 ≤ p.2}), {x : Fin m → EReal | x p.1.1 ≤ x p.1.2} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Prod.forall]
      rfl
    rw [heq]
    exact isClosed_iInter fun p =>
      isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)
  exact hclosed.isCompact

lemma monotone_thresholds_nonempty (m : ℕ) :
    ({x : Fin m → EReal | Monotone x}).Nonempty :=
  ⟨fun _ => ⊥, fun _ _ _ => le_rfl⟩

/-- **Theorem B(1) (Universal Bayesian Optimality & Exact Attainment)**:
For any non-negative prior `π` and single-crossing loss `L`, there exists a monotone threshold
vector `x* : Fin m → EReal` attaining the exact minimum Bayes risk among ALL prefix-`f`-DP
mechanisms. -/
theorem universal_bayes_optimal {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (π : Fin (n + 1) → ℝ) (hπ : ∀ i, 0 ≤ π i) (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP T.f M →
        bayesRisk π L.L (thresholdMech N x hx) ≤ bayesRisk π L.L M := by
  let g : (Fin m → EReal) → ℝ := fun x => ∑ i : Fin (n + 1), π i * thresholdRiskFun N L.L x i
  have hg_cont : Continuous g :=
    continuous_sum_finset _ _ fun i _ =>
      continuous_const.mul (continuous_thresholdRiskFun N L.L i)
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    (isCompact_monotone_thresholds m).exists_isMinOn
      (monotone_thresholds_nonempty m) hg_cont.continuousOn
  refine ⟨xstar, hxstar_mem, fun M hM => ?_⟩
  have hdom := wald_complete_class_fDP N L M hM
  let xM := optThresholds N L M
  have hxM : Monotone xM := optThresholds_monotone N L M hM
  have h1 : bayesRisk π L.L (thresholdMech N xstar hxstar_mem) = g xstar := by
    unfold bayesRisk g
    apply Finset.sum_congr rfl
    intro i _
    rw [thresholdRiskFun_eq_mechRisk]
  have h2 : g xM = bayesRisk π L.L (thresholdMech N xM hxM) := by
    unfold bayesRisk g
    apply Finset.sum_congr rfl
    intro i _
    rw [thresholdRiskFun_eq_mechRisk]
  calc bayesRisk π L.L (thresholdMech N xstar hxstar_mem)
      = g xstar := h1
    _ ≤ g xM := hxstar_min hxM
    _ = bayesRisk π L.L (thresholdMech N xM hxM) := h2
    _ ≤ bayesRisk π L.L M := by
        unfold bayesRisk
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hπ i)

/-- **Theorem B(2) (Universal Deterministic Minimax Optimality & Exact Attainment)**:
For any single-crossing loss `L`, there exists a monotone threshold vector `x* : Fin m → EReal`
attaining the exact minimum worst-case risk among ALL prefix-`f`-DP mechanisms. -/
theorem universal_minimax_optimal {T : TradeOffFn} (N : CanonicalNoiseCDF T) {n m : ℕ}
    (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M : DirectMechanism n m, IsPrefixFDP T.f M →
        minimaxRisk L.L (thresholdMech N x hx) ≤ minimaxRisk L.L M := by
  let g : (Fin m → EReal) → ℝ := fun x =>
    Finset.univ.sup' Finset.univ_nonempty (fun i => thresholdRiskFun N L.L x i)
  have hg_cont : Continuous g := by
    have hgen : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
        Continuous (fun x : Fin m → EReal => s.sup' hs (fun i => thresholdRiskFun N L.L x i)) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simpa using continuous_thresholdRiskFun N L.L a
      | cons a t ha ht ih =>
        have : (fun x : Fin m → EReal =>
            (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
              (fun i => thresholdRiskFun N L.L x i)) =
            fun x => max (thresholdRiskFun N L.L x a)
              (t.sup' ht (fun i => thresholdRiskFun N L.L x i)) := by
          ext x
          exact Finset.sup'_cons ht (fun i => thresholdRiskFun N L.L x i)
        rw [this]
        exact (continuous_thresholdRiskFun N L.L a).max ih
    exact hgen Finset.univ Finset.univ_nonempty
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    (isCompact_monotone_thresholds m).exists_isMinOn
      (monotone_thresholds_nonempty m) hg_cont.continuousOn
  refine ⟨xstar, hxstar_mem, fun M hM => ?_⟩
  have hdom := wald_complete_class_fDP N L M hM
  let xM := optThresholds N L M
  have hxM : Monotone xM := optThresholds_monotone N L M hM
  have h1 : minimaxRisk L.L (thresholdMech N xstar hxstar_mem) = g xstar := by
    unfold minimaxRisk g
    congr 1; ext i; exact (thresholdRiskFun_eq_mechRisk N L.L xstar hxstar_mem i).symm
  have h2 : g xM = minimaxRisk L.L (thresholdMech N xM hxM) := by
    unfold minimaxRisk g
    congr 1; ext i; exact thresholdRiskFun_eq_mechRisk N L.L xM hxM i
  calc minimaxRisk L.L (thresholdMech N xstar hxstar_mem)
      = g xstar := h1
    _ ≤ g xM := hxstar_min hxM
    _ = minimaxRisk L.L (thresholdMech N xM hxM) := h2
    _ ≤ minimaxRisk L.L M := by
        unfold minimaxRisk
        apply Finset.sup'_le
        intro i _
        exact le_trans (hdom i) (Finset.le_sup' (fun j => mechRisk L.L M j) (Finset.mem_univ i))

/-! ### Section 6: Arbitrary Database-Universe Lifting (Hostile-Referee Fix #5) -/

/-- A general (possibly non-oblivious) mechanism on an arbitrary database universe `D`. -/
structure DatabaseMechanism (D : Type*) (m : ℕ) where
  prob : D → Fin (m + 1) → ℝ
  nonneg : ∀ d a, 0 ≤ prob d a
  sum_eq_one : ∀ d, ∑ a : Fin (m + 1), prob d a = 1

/-- Risk of a database mechanism `M_D` at database `d` under count-dependent loss `L (c d)`. -/
def dbMechRisk {D : Type*} {n m : ℕ} (c : D → Fin (n + 1))
    (L : Fin (n + 1) → Fin (m + 1) → ℝ) (M_D : DatabaseMechanism D m) (d : D) : ℝ :=
  ∑ a : Fin (m + 1), L (c d) a * M_D.prob d a

/-- Lifting a count-level `DirectMechanism n m` to an oblivious `DatabaseMechanism D m`
via query `c : D → Fin (n + 1)`. -/
def obliviousLift {D : Type*} {n m : ℕ} (c : D → Fin (n + 1))
    (M : DirectMechanism n m) : DatabaseMechanism D m where
  prob d a := M.prob (c d) a
  nonneg d a := M.nonneg (c d) a
  sum_eq_one d := M.sum_eq_one (c d)

/-- Restricting a database mechanism along a chain `chain : Fin (n + 1) → D`. -/
def restrictToChain {D : Type*} {n m : ℕ} (chain : Fin (n + 1) → D)
    (M_D : DatabaseMechanism D m) : DirectMechanism n m where
  prob i a := M_D.prob (chain i) a
  nonneg i a := M_D.nonneg (chain i) a
  sum_eq_one i := M_D.sum_eq_one (chain i)

/-- **Minimax Arbitrary Database-Universe Lifting**:
For ANY database universe `D`, query `c : D → Fin (n + 1)`, and adjacent chain
`chain : Fin (n + 1) → D` with `c (chain i) = i`, the oblivious threshold mechanism
`obliviousLift c (thresholdMech N x*)` achieves worst-case risk over ALL `d ∈ D`
no larger than the worst-case risk of ANY non-oblivious `M_D` whose restriction to `chain`
satisfies prefix-`f`-DP. -/
theorem minimax_database_chain_lifting {D : Type*} {T : TradeOffFn} (N : CanonicalNoiseCDF T)
    {n m : ℕ} (c : D → Fin (n + 1)) (chain : Fin (n + 1) → D) (hc : ∀ i, c (chain i) = i)
    (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ (M_D : DatabaseMechanism D m),
        IsPrefixFDP T.f (restrictToChain chain M_D) →
        ∀ d : D, ∃ d' : D,
          dbMechRisk c L.L (obliviousLift c (thresholdMech N x hx)) d ≤
            dbMechRisk c L.L M_D d' := by
  obtain ⟨xstar, hxstar, hmin⟩ := universal_minimax_optimal N L
  refine ⟨xstar, hxstar, fun M_D hMD d => ?_⟩
  have h1 : dbMechRisk c L.L (obliviousLift c (thresholdMech N xstar hxstar)) d =
      mechRisk L.L (thresholdMech N xstar hxstar) (c d) := rfl
  have hle_minimax : mechRisk L.L (thresholdMech N xstar hxstar) (c d) ≤
      minimaxRisk L.L (restrictToChain chain M_D) :=
    le_trans (Finset.le_sup' (fun i => mechRisk L.L (thresholdMech N xstar hxstar) i)
      (Finset.mem_univ (c d))) (hmin (restrictToChain chain M_D) hMD)
  obtain ⟨istar, _, histar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => mechRisk L.L (restrictToChain chain M_D) i)
  refine ⟨chain istar, ?_⟩
  rw [h1]
  have h2 : dbMechRisk c L.L M_D (chain istar) =
      mechRisk L.L (restrictToChain chain M_D) istar := by
    unfold dbMechRisk mechRisk restrictToChain
    simp [hc istar]
  rw [h2, ← histar]
  exact hle_minimax

/-! #### Exchangeable Bayesian Database Lifting on `{0, 1}^n` -/

/-- Hamming weight of a binary database `d : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (d : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin n => d j = true)).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _ |>.trans (by simp))⟩

/-- Row CDF of a database mechanism at database `d`. -/
def dbRowCDF {D : Type*} {m : ℕ} (M_D : DatabaseMechanism D m) (d : D) (a : Fin (m + 1)) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b ≤ a), M_D.prob d b

lemma dbRowCDF_mem_Icc {D : Type*} {m : ℕ} (M_D : DatabaseMechanism D m)
    (d : D) (a : Fin (m + 1)) : dbRowCDF M_D d a ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun b _ => M_D.nonneg d b, ?_⟩
  rw [← M_D.sum_eq_one d]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun b _ _ => M_D.nonneg d b)

/-- Prefix-`f`-DP across all Hamming-distance-1 neighbors on `{0, 1}^n`. -/
def IsDBPrefixFDP (f : ℝ → ℝ) {n m : ℕ} (M_D : DatabaseMechanism (Fin n → Bool) m) : Prop :=
  ∀ (d : Fin n → Bool) (j : Fin n), d j = false →
    ∀ a : Fin m,
      f (1 - dbRowCDF M_D d a.castSucc) ≤ dbRowCDF M_D (Function.update d j true) a.castSucc ∧
      f (dbRowCDF M_D (Function.update d j true) a.castSucc) ≤ 1 - dbRowCDF M_D d a.castSucc

/-- A prior `prior` on `{0, 1}^n` is exchangeable if it is invariant under coordinate
permutations. -/
def IsExchangeablePrior {n : ℕ} (prior : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (d : Fin n → Bool), prior (d ∘ σ) = prior d

/-- Database-level Bayes risk on `{0, 1}^n`. -/
def dbBayesRisk {n m : ℕ} (prior : (Fin n → Bool) → ℝ) (L : Fin (n + 1) → Fin (m + 1) → ℝ)
    (M_D : DatabaseMechanism (Fin n → Bool) m) : ℝ :=
  ∑ d : Fin n → Bool, prior d * dbMechRisk hammingWeight L M_D d

/-- Fiber of databases with Hamming weight `i`. -/
def weightFiber {n : ℕ} (i : Fin (n + 1)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun d => hammingWeight d = i)

lemma weightFiber_nonempty {n : ℕ} (i : Fin (n + 1)) : (weightFiber i).Nonempty := by
  let d : Fin n → Bool := fun j => decide (j.val < i.val)
  refine ⟨d, ?_⟩
  simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  ext
  simp only [hammingWeight, d, decide_eq_true_eq]
  have hcard : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card = i.val := by
    have hbij : (Finset.univ.filter (fun j : Fin n => j.val < i.val)).card =
        (Finset.range i.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        have hlt : k < i.val := Finset.mem_range.mp hk
        have hi_le : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
        exact ⟨⟨k, lt_of_lt_of_le hlt hi_le⟩, by simp [hlt], rfl⟩
    rw [hbij, Finset.card_range]
  exact hcard

lemma weightFiber_card_pos {n : ℕ} (i : Fin (n + 1)) : 0 < (weightFiber i).card :=
  Finset.card_pos.mpr (weightFiber_nonempty i)

lemma hammingWeight_update_true {n : ℕ} (d : Fin n → Bool) (j : Fin n) (hj : d j = false) :
    (hammingWeight (Function.update d j true)).val = (hammingWeight d).val + 1 := by
  simp only [hammingWeight]
  have hset : Finset.univ.filter (fun k : Fin n => Function.update d j true k = true) =
      insert j (Finset.univ.filter (fun k : Fin n => d k = true)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hkj : k = j
    · subst hkj; simp [Function.update_self]
    · simp [hkj]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hj]

lemma hammingWeight_update_false {n : ℕ} (d : Fin n → Bool) (j : Fin n) (hj : d j = true) :
    (hammingWeight (Function.update d j false)).val + 1 = (hammingWeight d).val := by
  have h := hammingWeight_update_true (Function.update d j false) j (by simp)
  have hinv : Function.update (Function.update d j false) j true = d := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp [Function.update_of_ne hkj]
  rw [hinv] at h
  omega

/-- Count-conditioned mixture of a database mechanism `M_D` on `{0, 1}^n`. -/
noncomputable def countAvg {n m : ℕ} (M_D : DatabaseMechanism (Fin n → Bool) m) :
    DirectMechanism n m where
  prob i a := (1 / ((weightFiber i).card : ℝ)) * ∑ d ∈ weightFiber i, M_D.prob d a
  nonneg i a := by
    apply mul_nonneg
    · positivity
    · exact Finset.sum_nonneg fun d _ => M_D.nonneg d a
  sum_eq_one i := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [M_D.sum_eq_one]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpos : ((weightFiber i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (weightFiber_card_pos i))
    field_simp

lemma countAvg_rowCDF {n m : ℕ} (M_D : DatabaseMechanism (Fin n → Bool) m)
    (i : Fin (n + 1)) (a : Fin (m + 1)) :
    rowCDF (countAvg M_D) i a =
      (1 / ((weightFiber i).card : ℝ)) * ∑ d ∈ weightFiber i, dbRowCDF M_D d a := by
  unfold rowCDF countAvg dbRowCDF
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- Adjacent-flip coupling + Jensen's inequality proves the count-conditioned mixture
`countAvg M_D` is prefix-`f`-DP whenever `f` is convex on `[0, 1]`. -/
theorem countAvg_prefixFDP {T : TradeOffFn} (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) T.f)
    {n m : ℕ} (M_D : DatabaseMechanism (Fin n → Bool) m) (hMD : IsDBPrefixFDP T.f M_D) :
    IsPrefixFDP T.f (countAvg M_D) := by
  intro i a
  let E : Finset ((Fin n → Bool) × Fin n) :=
    Finset.univ.filter (fun p => hammingWeight p.1 = i.castSucc ∧ p.1 p.2 = false)
  let E' : Finset ((Fin n → Bool) × Fin n) :=
    Finset.univ.filter (fun p => hammingWeight p.1 = i.succ ∧ p.1 p.2 = true)
  let flip : (Fin n → Bool) × Fin n → (Fin n → Bool) × Fin n :=
    fun p => (Function.update p.1 p.2 true, p.2)
  have hE_sum_left : ∀ g : (Fin n → Bool) → ℝ,
      ∑ p ∈ E, g p.1 = (n - i.val : ℕ) * ∑ d ∈ weightFiber i.castSucc, g d := by
    intro g
    calc ∑ p ∈ E, g p.1
        = ∑ p : (Fin n → Bool) × Fin n,
            if hammingWeight p.1 = i.castSucc ∧ p.1 p.2 = false then g p.1 else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ d : Fin n → Bool, ∑ j : Fin n,
            if hammingWeight d = i.castSucc ∧ d j = false then g d else 0 :=
          Fintype.sum_prod_type _
      _ = ∑ d ∈ weightFiber i.castSucc, ∑ j : Fin n, if d j = false then g d else 0 := by
          rw [weightFiber, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          by_cases hd : hammingWeight d = i.castSucc
          · simp [hd]
          · simp [hd]
      _ = ∑ d ∈ weightFiber i.castSucc, (n - i.val : ℕ) * g d := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          have htrue : (Finset.univ.filter (fun j : Fin n => d j = true)).card = i.val := by
            have := congrArg Fin.val hd
            simpa [hammingWeight] using this
          have htot : (Finset.univ.filter (fun j : Fin n => d j = true)).card +
              (Finset.univ.filter (fun j : Fin n => d j = false)).card = n := by
            have hcompl : Finset.univ.filter (fun j : Fin n => d j = false) =
                (Finset.univ.filter (fun j : Fin n => d j = true))ᶜ := by
              ext j; simp
            rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]
          have hcard : (Finset.univ.filter (fun j : Fin n => d j = false)).card = n - i.val := by
            omega
          exact_mod_cast hcard
      _ = (n - i.val : ℕ) * ∑ d ∈ weightFiber i.castSucc, g d := by
          rw [Finset.mul_sum]
  have hE'_sum_left : ∀ g : (Fin n → Bool) → ℝ,
      ∑ p ∈ E', g p.1 = (i.val + 1 : ℕ) * ∑ d ∈ weightFiber i.succ, g d := by
    intro g
    calc ∑ p ∈ E', g p.1
        = ∑ p : (Fin n → Bool) × Fin n,
            if hammingWeight p.1 = i.succ ∧ p.1 p.2 = true then g p.1 else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ d : Fin n → Bool, ∑ j : Fin n,
            if hammingWeight d = i.succ ∧ d j = true then g d else 0 :=
          Fintype.sum_prod_type _
      _ = ∑ d ∈ weightFiber i.succ, ∑ j : Fin n, if d j = true then g d else 0 := by
          rw [weightFiber, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          by_cases hd : hammingWeight d = i.succ
          · simp [hd]
          · simp [hd]
      _ = ∑ d ∈ weightFiber i.succ, (i.val + 1 : ℕ) * g d := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          have htrue : (Finset.univ.filter (fun j : Fin n => d j = true)).card = i.val + 1 := by
            have := congrArg Fin.val hd
            simpa [hammingWeight] using this
          exact_mod_cast htrue
      _ = (i.val + 1 : ℕ) * ∑ d ∈ weightFiber i.succ, g d := by
          rw [Finset.mul_sum]
  have hflip_sum : ∀ g : (Fin n → Bool) → ℝ,
      ∑ p ∈ E, g (Function.update p.1 p.2 true) = ∑ p ∈ E', g p.1 := by
    intro g
    refine Finset.sum_bij (fun p _ => flip p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [E, E', Finset.mem_filter, Finset.mem_univ, true_and, flip] at hp ⊢
      refine ⟨?_, Function.update_self p.2 true p.1⟩
      ext
      rw [hammingWeight_update_true p.1 p.2 hp.2, hp.1]
      rfl
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hj : p₁.2 = p₂.2 := (Prod.mk.inj hEq).2
      have hd : Function.update p₁.1 p₁.2 true = Function.update p₂.1 p₂.2 true :=
        (Prod.mk.inj hEq).1
      apply Prod.ext _ hj
      ext k
      by_cases hkj : k = p₁.2
      · subst hkj; rw [hp₁.2, hj, hp₂.2]
      · have h1 := congrFun hd k
        rw [Function.update_of_ne hkj, Function.update_of_ne (by rwa [← hj])] at h1
        exact h1
    · intro q hq
      simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(Function.update q.1 q.2 false, q.2), ?_, ?_⟩
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, Function.update_self q.2 false q.1⟩
        ext
        have h := hammingWeight_update_false q.1 q.2 hq.2
        have hv : (hammingWeight q.1).val = i.val + 1 := by rw [hq.1]; rfl
        change (hammingWeight (Function.update q.1 q.2 false)).val = i.val
        omega
      · simp only [flip]
        ext k
        · dsimp only
          by_cases hkj : k = q.2
          · subst hkj; simp [hq.2]
          · simp [Function.update_of_ne hkj]
        · rfl
    · intro p _; rfl
  have hE_card1 : (E.card : ℝ) = (n - i.val : ℕ) * ((weightFiber i.castSucc).card : ℝ) := by
    have := hE_sum_left (fun _ => (1 : ℝ))
    simpa using this
  have hE_card2 : (E.card : ℝ) = (i.val + 1 : ℕ) * ((weightFiber i.succ).card : ℝ) := by
    have h1 : (E.card : ℝ) = (E'.card : ℝ) := by
      have := hflip_sum (fun _ => (1 : ℝ))
      simpa using this
    have h2 : (E'.card : ℝ) = (i.val + 1 : ℕ) * ((weightFiber i.succ).card : ℝ) := by
      have := hE'_sum_left (fun _ => (1 : ℝ))
      simpa using this
    exact h1.trans h2
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by
    rw [hE_card2]
    have h1 : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((weightFiber i.succ).card : ℝ) :=
      Nat.cast_pos.mpr (weightFiber_card_pos _)
    exact mul_pos h1 h2
  have hE_ne : (E.card : ℝ) ≠ 0 := ne_of_gt hE_pos
  have havg_i : (1 / (E.card : ℝ)) * ∑ p ∈ E, dbRowCDF M_D p.1 a.castSucc =
      rowCDF (countAvg M_D) i.castSucc a.castSucc := by
    rw [hE_sum_left (fun d => dbRowCDF M_D d a.castSucc), countAvg_rowCDF, hE_card1]
    have hni : ((n - i.val : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - i.val := Nat.sub_pos_of_lt i.isLt
      exact Nat.cast_ne_zero.mpr (ne_of_gt this)
    have hwc : ((weightFiber i.castSucc).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (weightFiber_card_pos _))
    field_simp
  have havg_succ : (1 / (E.card : ℝ)) *
      ∑ p ∈ E, dbRowCDF M_D (Function.update p.1 p.2 true) a.castSucc =
      rowCDF (countAvg M_D) i.succ a.castSucc := by
    rw [hflip_sum (fun d => dbRowCDF M_D d a.castSucc),
      hE'_sum_left (fun d => dbRowCDF M_D d a.castSucc), countAvg_rowCDF, hE_card2]
    have hi1 : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hwc : ((weightFiber i.succ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (weightFiber_card_pos _))
    field_simp
  have hw_nonneg : ∀ p ∈ E, 0 ≤ (1 / (E.card : ℝ)) := fun _ _ => by positivity
  have hw_sum : ∑ _p ∈ E, (1 / (E.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  constructor
  · have hjensen := hconv.map_sum_le hw_nonneg hw_sum
      (p := fun p => 1 - dbRowCDF M_D p.1 a.castSucc) (fun p _ => by
        have hm := dbRowCDF_mem_Icc M_D p.1 a.castSucc
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩)
    simp only [smul_eq_mul] at hjensen
    have harg : ∑ p ∈ E, (1 / (E.card : ℝ)) * (1 - dbRowCDF M_D p.1 a.castSucc) =
        1 - rowCDF (countAvg M_D) i.castSucc a.castSucc := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        mul_sub, havg_i]
      field_simp
    rw [harg] at hjensen
    calc T.f (1 - rowCDF (countAvg M_D) i.castSucc a.castSucc)
        ≤ ∑ p ∈ E, (1 / (E.card : ℝ)) * T.f (1 - dbRowCDF M_D p.1 a.castSucc) := hjensen
      _ ≤ ∑ p ∈ E, (1 / (E.card : ℝ)) *
            dbRowCDF M_D (Function.update p.1 p.2 true) a.castSucc := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact mul_le_mul_of_nonneg_left (hMD p.1 p.2 hp.2 a).1 (by positivity)
      _ = rowCDF (countAvg M_D) i.succ a.castSucc := by
          rw [← Finset.mul_sum, havg_succ]
  · have hjensen := hconv.map_sum_le hw_nonneg hw_sum
      (p := fun p => dbRowCDF M_D (Function.update p.1 p.2 true) a.castSucc) (fun p _ =>
        dbRowCDF_mem_Icc M_D (Function.update p.1 p.2 true) a.castSucc)
    simp only [smul_eq_mul] at hjensen
    have harg : ∑ p ∈ E, (1 / (E.card : ℝ)) *
        dbRowCDF M_D (Function.update p.1 p.2 true) a.castSucc =
        rowCDF (countAvg M_D) i.succ a.castSucc := by
      rw [← Finset.mul_sum, havg_succ]
    rw [harg] at hjensen
    calc T.f (rowCDF (countAvg M_D) i.succ a.castSucc)
        ≤ ∑ p ∈ E, (1 / (E.card : ℝ)) *
            T.f (dbRowCDF M_D (Function.update p.1 p.2 true) a.castSucc) := hjensen
      _ ≤ ∑ p ∈ E, (1 / (E.card : ℝ)) * (1 - dbRowCDF M_D p.1 a.castSucc) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact mul_le_mul_of_nonneg_left (hMD p.1 p.2 hp.2 a).2 (by positivity)
      _ = 1 - rowCDF (countAvg M_D) i.castSucc a.castSucc := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            mul_sub, havg_i]
          field_simp

/-- Any two binary vectors in `{0, 1}^n` with equal Hamming weight differ by a coordinate
permutation. -/
lemma exists_perm_of_hammingWeight_eq {n : ℕ} {d₁ d₂ : Fin n → Bool}
    (h : hammingWeight d₁ = hammingWeight d₂) :
    ∃ σ : Equiv.Perm (Fin n), d₂ = d₁ ∘ σ := by
  let S₁ := Finset.univ.filter (fun j : Fin n => d₁ j = true)
  let S₂ := Finset.univ.filter (fun j : Fin n => d₂ j = true)
  have hS : S₁.card = S₂.card := congrArg Fin.val h
  let e1 : {j : Fin n // j ∈ S₂} ≃ {j : Fin n // j ∈ S₁} :=
    Fintype.equivOfCardEq (by simp [hS])
  let e2 : {j : Fin n // j ∉ S₂} ≃ {j : Fin n // j ∉ S₁} :=
    Fintype.equivOfCardEq (by
      have hc : ∀ (S : Finset (Fin n)), Fintype.card {j : Fin n // j ∉ S} = n - S.card := by
        intro S
        have h1 : Fintype.card {j : Fin n // j ∉ S} = Sᶜ.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
            fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [h1, Finset.card_compl, Fintype.card_fin]
      rw [hc S₂, hc S₁, hS])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₂)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S₁)))
  refine ⟨σ, ?_⟩
  ext j
  simp only [Function.comp_apply, σ, Equiv.trans_apply]
  by_cases hj : j ∈ S₂
  · have h1 : (Equiv.sumCompl (· ∈ S₂)).symm j = Sum.inl ⟨j, hj⟩ := by
      apply (Equiv.sumCompl (· ∈ S₂)).injective
      simp
    rw [h1, Equiv.sumCongr_apply, Sum.map_inl]
    have hmem : (e1 ⟨j, hj⟩).1 ∈ S₁ := (e1 ⟨j, hj⟩).2
    simp only [Equiv.sumCompl_apply_inl]
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj hmem
    rw [hj, hmem]
  · have h1 : (Equiv.sumCompl (· ∈ S₂)).symm j = Sum.inr ⟨j, hj⟩ := by
      apply (Equiv.sumCompl (· ∈ S₂)).injective
      simp
    rw [h1, Equiv.sumCongr_apply, Sum.map_inr]
    have hmem : (e2 ⟨j, hj⟩).1 ∉ S₁ := (e2 ⟨j, hj⟩).2
    simp only [Equiv.sumCompl_apply_inr]
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true] at hj hmem
    rw [hj, hmem]

/-- **Exchangeable Bayesian Database Lifting on `{0, 1}^n`**:
For any exchangeable non-negative prior `prior` on `{0, 1}^n`, any convex trade-off function `T`,
and any single-crossing loss `L`, there exists an oblivious threshold mechanism on Hamming weight
attaining minimum Bayes risk among ALL (even non-oblivious!) prefix-`f`-DP database mechanisms. -/
theorem exchangeable_bayes_lifting {T : TradeOffFn} (N : CanonicalNoiseCDF T)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) T.f) {n m : ℕ}
    (prior : (Fin n → Bool) → ℝ) (hprior_nonneg : ∀ d, 0 ≤ prior d)
    (hprior_exch : IsExchangeablePrior prior) (L : SingleCrossingLoss n m) :
    ∃ (x : Fin m → EReal) (hx : Monotone x),
      ∀ M_D : DatabaseMechanism (Fin n → Bool) m,
        IsDBPrefixFDP T.f M_D →
        dbBayesRisk prior L.L (obliviousLift hammingWeight (thresholdMech N x hx)) ≤
          dbBayesRisk prior L.L M_D := by
  let π : Fin (n + 1) → ℝ := fun i => ∑ d ∈ weightFiber i, prior d
  have hπ_nonneg : ∀ i, 0 ≤ π i := fun i => Finset.sum_nonneg fun d _ => hprior_nonneg d
  obtain ⟨xstar, hxstar, hopt⟩ := universal_bayes_optimal N π hπ_nonneg L
  refine ⟨xstar, hxstar, fun M_D hMD => ?_⟩
  have hconst_fiber : ∀ (i : Fin (n + 1)) (d : Fin n → Bool), d ∈ weightFiber i →
      prior d = π i / ((weightFiber i).card : ℝ) := by
    intro i d hd
    simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hall : ∀ d' ∈ weightFiber i, prior d' = prior d := by
      intro d' hd'
      simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hd'
      obtain ⟨σ, hσ⟩ := exists_perm_of_hammingWeight_eq (hd.trans hd'.symm)
      rw [hσ, hprior_exch σ d]
    have hsum : π i = ((weightFiber i).card : ℝ) * prior d := by
      change ∑ d' ∈ weightFiber i, prior d' = _
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    have hpos : ((weightFiber i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (weightFiber_card_pos i))
    rw [hsum]
    field_simp
  have hrisk_eq : ∀ (M_D' : DatabaseMechanism (Fin n → Bool) m),
      dbBayesRisk prior L.L M_D' = bayesRisk π L.L (countAvg M_D') := by
    intro M_D'
    unfold dbBayesRisk bayesRisk
    rw [← Finset.sum_fiberwise_of_maps_to (g := hammingWeight) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro i _
    change ∑ d ∈ weightFiber i, prior d * dbMechRisk hammingWeight L.L M_D' d =
      π i * mechRisk L.L (countAvg M_D') i
    have h1 : ∑ d ∈ weightFiber i, prior d * dbMechRisk hammingWeight L.L M_D' d =
        (π i / ((weightFiber i).card : ℝ)) *
          ∑ d ∈ weightFiber i, ∑ a : Fin (m + 1), L.L i a * M_D'.prob d a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [hconst_fiber i d hd]
      unfold dbMechRisk
      simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [hd]
    rw [h1, Finset.sum_comm]
    unfold mechRisk countAvg
    dsimp only
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum]
    ring
  have hcount_obliv :
      countAvg (obliviousLift hammingWeight (thresholdMech N (n := n) xstar hxstar)) =
        thresholdMech N (n := n) xstar hxstar := by
    ext i a
    unfold countAvg obliviousLift
    dsimp only
    have hall : ∀ d ∈ weightFiber i,
        (thresholdMech N (n := n) xstar hxstar).prob (hammingWeight d) a =
          (thresholdMech N (n := n) xstar hxstar).prob i a := by
      intro d hd
      simp only [weightFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [hd]
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
    have hpos : ((weightFiber i).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (weightFiber_card_pos i))
    field_simp
  rw [hrisk_eq, hrisk_eq, hcount_obliv]
  exact hopt (countAvg M_D) (countAvg_prefixFDP hconv M_D hMD)

end FDPUniversalOptimality
