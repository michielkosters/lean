module

public import Mathlib
public import EffectiveRoth.ABCInterface

/-!
# Exact Structure of the Best Constant in the Effective `abc` Conjecture

Assuming `EffectiveRoth.OAI.ExplicitABCBound`, we study the exact best constant in the
`abc` inequality:
$$K(\varepsilon) := \sup_{(a, b, c)} \frac{c}{\operatorname{rad}(abc)^{1 + \varepsilon}}$$
over all positive coprime triples `a + b = c` (`ABCTriple`).

## Main Results

1. **Finite Champion Set & Attainment** (`exists_finite_champion_set`,
   `bestABCConst_eq_finset_sup`, `bestABCConst_attained`):
   For every `ε₀ > 0`, there is a finite nonempty `S : Finset ABCTriple` containing
   `(1, 1, 2)` such that for every `ε ≥ ε₀`,
   `bestABCConst ε = S.sup' hS (fun t => abcRatio t ε)`, and in particular the supremum
   is attained by some `t ∈ S`.
2. **Global Analytic Properties on `(0, ∞)`**:
   - `bestABCConst_pos`: `0 < bestABCConst ε` for all `ε > 0`.
   - `bestABCConst_strictAntiOn`: `StrictAntiOn bestABCConst (Set.Ioi 0)`.
   - `log_bestABCConst_convexOn`: `ConvexOn ℝ (Set.Ioi 0) (fun ε => Real.log (bestABCConst ε))`.
   - `bestABCConst_continuousOn`: `ContinuousOn bestABCConst (Set.Ioi 0)`.
   - `bestABCConst_piecewise_exponential`: on every `[ε₀, ∞)`, `bestABCConst` is a
     finite maximum of exponentials `c_t * R_t ^ (-(1 + ε))`.
3. **Exact Closed-Form Regime `K(ε) = 2 ^ (-ε)`** (`rad_ge_six_of_ne_one_one_two`,
   `bestABCConst_eq_two_rpow_neg`, `bestABCConst_unique_maximizer`):
   Unconditionally, every `t ≠ (1, 1, 2)` satisfies `6 ≤ radical (t.a * t.b * t.c)`.
   Consequently, for all `ε > Real.log (6 * bestABCConst 1) / Real.log 3` (which
   automatically implies `1 < ε`), `bestABCConst ε = (2 : ℝ) ^ (-ε)` and `(1, 1, 2)`
   is the unique maximizing `ABCTriple`.
4. **Boundary Limits** (`tendsto_bestABCConst_atTop`, `tendsto_bestABCConst_nhdsGT_zero`):
   `bestABCConst ε → 0` as `ε → ∞`, and `bestABCConst ε → ∞` as `ε → 0⁺` (using the
   elementary LTE family `(1, 3 ^ (2 ^ (k + 1)) - 1, 3 ^ (2 ^ (k + 1)))`).
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.BestABCConstant

open EffectiveRoth

/-! ## Section 1: `ABCTriple`, `abcRatio`, and `bestABCConst` -/

/-- A positive coprime triple `(a, b, c)` satisfying `a + b = c`. -/
@[ext]
structure ABCTriple where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hab : a + b = c
  hcop : Nat.Coprime a b
  deriving DecidableEq

lemma ABCTriple.ext_ab {t₁ t₂ : ABCTriple} (ha : t₁.a = t₂.a) (hb : t₁.b = t₂.b) :
    t₁ = t₂ := by
  have hc : t₁.c = t₂.c := by rw [← t₁.hab, ← t₂.hab, ha, hb]
  exact ABCTriple.ext ha hb hc

lemma ABCTriple.hc (t : ABCTriple) : 0 < t.c := by
  have := t.ha; have := t.hb; have := t.hab; omega

lemma ABCTriple.two_le_c (t : ABCTriple) : 2 ≤ t.c := by
  have := t.ha; have := t.hb; have := t.hab; omega

lemma ABCTriple.prod_pos (t : ABCTriple) : 0 < t.a * t.b * t.c := by
  exact Nat.mul_pos (Nat.mul_pos t.ha t.hb) t.hc

/-- The fundamental triple `(1, 1, 2)`. -/
def oneOneTwo : ABCTriple where
  a := 1
  b := 1
  c := 2
  ha := by decide
  hb := by decide
  hab := by decide
  hcop := by decide

instance : Nonempty ABCTriple := ⟨oneOneTwo⟩

/-- The `abc` ratio `c / rad(abc)^(1 + ε)` associated with a triple `t` and exponent `ε`. -/
noncomputable def abcRatio (t : ABCTriple) (ε : ℝ) : ℝ :=
  (t.c : ℝ) / (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (1 + ε)

/-- The exact best constant in the `abc` conjecture at exponent `1 + ε`. -/
noncomputable def bestABCConst (ε : ℝ) : ℝ :=
  sSup (Set.range (fun t : ABCTriple => abcRatio t ε))

lemma ABCTriple.two_dvd_prod (t : ABCTriple) : 2 ∣ t.a * t.b * t.c := by
  by_cases ha2 : 2 ∣ t.a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha2 _) _
  · by_cases hb2 : 2 ∣ t.b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb2 _) _
    · have hc2 : 2 ∣ t.c := by
        have h1 : t.a % 2 = 1 := by omega
        have h2 : t.b % 2 = 1 := by omega
        have hsum := t.hab
        omega
      exact dvd_mul_of_dvd_right hc2 _

lemma ABCTriple.two_dvd_rad (t : ABCTriple) :
    2 ∣ EffectiveRoth.radical (t.a * t.b * t.c) := by
  have hmem : 2 ∈ (t.a * t.b * t.c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, t.two_dvd_prod, t.prod_pos.ne'⟩
  exact Finset.dvd_prod_of_mem id hmem

lemma ABCTriple.two_le_rad (t : ABCTriple) :
    2 ≤ EffectiveRoth.radical (t.a * t.b * t.c) :=
  Nat.le_of_dvd (EffectiveRoth.radical_pos _) t.two_dvd_rad

lemma ABCTriple.one_lt_rad_real (t : ABCTriple) :
    (1 : ℝ) < (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) := by
  have h : (2 : ℝ) ≤ (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) := by
    exact_mod_cast t.two_le_rad
  linarith

lemma ABCTriple.rad_real_pos (t : ABCTriple) :
    (0 : ℝ) < (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) := by
  exact_mod_cast EffectiveRoth.radical_pos (t.a * t.b * t.c)

lemma abcRatio_pos (t : ABCTriple) (ε : ℝ) : 0 < abcRatio t ε := by
  unfold abcRatio
  have hc : (0 : ℝ) < t.c := by exact_mod_cast t.hc
  have hr : (0 : ℝ) < (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos t.rad_real_pos _
  positivity

lemma abcRatio_eq_mul_rpow_neg (t : ABCTriple) (ε : ℝ) :
    abcRatio t ε =
      (t.c : ℝ) * (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (-(1 + ε)) := by
  unfold abcRatio
  rw [div_eq_mul_inv, Real.rpow_neg t.rad_real_pos.le]

lemma rad_oneOneTwo :
    EffectiveRoth.radical (oneOneTwo.a * oneOneTwo.b * oneOneTwo.c) = 2 := by
  change EffectiveRoth.radical (1 * 1 * 2) = 2
  rw [show 1 * 1 * 2 = 2 by norm_num]
  apply le_antisymm
  · exact EffectiveRoth.radical_le_of_prime_dvd (by decide) (fun _ _ h => h)
  · have hmem : 2 ∈ (2 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_refl 2, by decide⟩
    exact Nat.le_of_dvd (EffectiveRoth.radical_pos 2) (Finset.dvd_prod_of_mem id hmem)

lemma abcRatio_oneOneTwo (ε : ℝ) : abcRatio oneOneTwo ε = (2 : ℝ) ^ (-ε) := by
  unfold abcRatio
  rw [rad_oneOneTwo]
  change (2 : ℝ) / (2 : ℝ) ^ (1 + ε) = (2 : ℝ) ^ (-ε)
  have h2 : (0 : ℝ) < 2 := by norm_num
  conv_lhs =>
    lhs
    rw [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_sub h2]
  congr 1
  ring

/-! ## Section 2: Boundedness, Finite Champion Set, and Attainment -/

lemma bddAbove_abcRatio (hABC : OAI.ExplicitABCBound) {ε : ℝ} (hε : 0 < ε) :
    BddAbove (Set.range (fun t : ABCTriple => abcRatio t ε)) := by
  refine ⟨(OAI.cutoff ε : ℝ), ?_⟩
  rintro _ ⟨t, rfl⟩
  unfold abcRatio
  have hR : (0 : ℝ) < (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos t.rad_real_pos _
  rw [div_le_iff₀ hR]
  exact hABC ε hε t.a t.b t.c t.ha t.hb t.hab t.hcop

lemma abcRatio_le_bestABCConst (hABC : OAI.ExplicitABCBound) {ε : ℝ} (hε : 0 < ε)
    (t : ABCTriple) : abcRatio t ε ≤ bestABCConst ε :=
  le_csSup (bddAbove_abcRatio hABC hε) ⟨t, rfl⟩

/-- Uniform radical bound beyond which no triple can beat `(1, 1, 2)` for `ε ≥ ε₀`. -/
noncomputable def championRadBound (ε₀ : ℝ) : ℕ :=
  Nat.ceil (((2 : ℝ) ^ ε₀ * (OAI.cutoff (ε₀ / 2) : ℝ)) ^ (2 / ε₀)) + 1

/-- Uniform `c`-bound for triples with radical `< championRadBound ε₀`. -/
noncomputable def championCBound (ε₀ : ℝ) : ℕ :=
  Nat.ceil ((OAI.cutoff (ε₀ / 2) : ℝ) * (championRadBound ε₀ : ℝ) ^ (1 + ε₀ / 2)) + 2

lemma two_le_championCBound (ε₀ : ℝ) : 2 ≤ championCBound ε₀ := by
  unfold championCBound
  omega

lemma finite_triples_c_le (C : ℕ) :
    {t : ABCTriple | t.c ≤ C}.Finite := by
  let S : Finset (ℕ × ℕ) := Finset.range (C + 1) ×ˢ Finset.range (C + 1)
  have hsub : (fun t : ABCTriple => (t.a, t.b)) '' {t : ABCTriple | t.c ≤ C} ⊆ (S : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ ⟨t, ht, hEq⟩
    dsimp only [Set.mem_ofPred_eq] at ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    simp only [S, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    have hsum := t.hab
    exact ⟨by omega, by omega⟩
  exact (S.finite_toSet.subset hsub).of_finite_image (fun t₁ _ t₂ _ h => by
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    exact ABCTriple.ext_ab ha hb)

/-- The finite champion set of `ABCTriple`s valid uniformly on `[ε₀, ∞)`. -/
noncomputable def championSet (ε₀ : ℝ) : Finset ABCTriple :=
  (finite_triples_c_le (championCBound ε₀)).toFinset

lemma mem_championSet_iff (ε₀ : ℝ) (t : ABCTriple) :
    t ∈ championSet ε₀ ↔ t.c ≤ championCBound ε₀ := by
  simp [championSet]

lemma oneOneTwo_mem_championSet (ε₀ : ℝ) : oneOneTwo ∈ championSet ε₀ := by
  rw [mem_championSet_iff]
  change 2 ≤ championCBound ε₀
  exact two_le_championCBound ε₀

lemma championSet_nonempty (ε₀ : ℝ) : (championSet ε₀).Nonempty :=
  ⟨oneOneTwo, oneOneTwo_mem_championSet ε₀⟩

lemma abcRatio_lt_oneOneTwo_of_not_mem_championSet (hABC : OAI.ExplicitABCBound)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {ε : ℝ} (hε : ε₀ ≤ ε)
    {t : ABCTriple} (ht : t ∉ championSet ε₀) :
    abcRatio t ε < abcRatio oneOneTwo ε := by
  rw [mem_championSet_iff, not_le] at ht
  set R : ℕ := EffectiveRoth.radical (t.a * t.b * t.c)
  set K₀ : ℝ := (OAI.cutoff (ε₀ / 2) : ℝ)
  have hK₀ : (0 : ℝ) < K₀ := by
    unfold K₀ OAI.cutoff
    positivity
  have hε₀2 : 0 < ε₀ / 2 := half_pos hε₀
  have h_abc_half : (t.c : ℝ) ≤ K₀ * (R : ℝ) ^ (1 + ε₀ / 2) :=
    hABC (ε₀ / 2) hε₀2 t.a t.b t.c t.ha t.hb t.hab t.hcop
  have hR_ge : championRadBound ε₀ ≤ R := by
    by_contra hlt
    rw [not_le] at hlt
    have hR_le : (R : ℝ) ≤ (championRadBound ε₀ : ℝ) := by exact_mod_cast hlt.le
    have hpow : (R : ℝ) ^ (1 + ε₀ / 2) ≤ (championRadBound ε₀ : ℝ) ^ (1 + ε₀ / 2) :=
      Real.rpow_le_rpow t.rad_real_pos.le hR_le (by linarith)
    have hc_le : (t.c : ℝ) ≤ K₀ * (championRadBound ε₀ : ℝ) ^ (1 + ε₀ / 2) :=
      h_abc_half.trans (mul_le_mul_of_nonneg_left hpow hK₀.le)
    have hc_nat : t.c ≤ championCBound ε₀ := by
      have hceil : K₀ * (championRadBound ε₀ : ℝ) ^ (1 + ε₀ / 2) ≤ (championCBound ε₀ : ℝ) := by
        unfold championCBound
        have h1 : K₀ * (championRadBound ε₀ : ℝ) ^ (1 + ε₀ / 2) ≤
            (Nat.ceil (K₀ * (championRadBound ε₀ : ℝ) ^ (1 + ε₀ / 2)) : ℝ) := Nat.le_ceil _
        push_cast
        linarith
      exact_mod_cast hc_le.trans hceil
    omega
  -- Now since `R ≥ championRadBound ε₀`, `(R : ℝ) ^ (ε₀ / 2) > (2 : ℝ) ^ ε₀ * K₀`.
  have hR_gt_real : ((2 : ℝ) ^ ε₀ * K₀) ^ (2 / ε₀) < (R : ℝ) := by
    have h1 : ((2 : ℝ) ^ ε₀ * K₀) ^ (2 / ε₀) ≤
        (Nat.ceil (((2 : ℝ) ^ ε₀ * K₀) ^ (2 / ε₀)) : ℝ) := Nat.le_ceil _
    have h2 : (championRadBound ε₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
    unfold championRadBound at h2
    push_cast at h2
    linarith
  have hbase_nonneg : 0 ≤ (2 : ℝ) ^ ε₀ * K₀ := by positivity
  have hR_pow_gt : (2 : ℝ) ^ ε₀ * K₀ < (R : ℝ) ^ (ε₀ / 2) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nonneg _) hR_gt_real hε₀2
    rw [← Real.rpow_mul hbase_nonneg] at hpow
    have hexp : (2 / ε₀) * (ε₀ / 2) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at hpow
    exact hpow
  -- Now compare `abcRatio t ε` with `(2 : ℝ) ^ (-ε)`.
  have hR_pos : (0 : ℝ) < (R : ℝ) := t.rad_real_pos
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast t.two_le_rad
  have h_ratio_bound : abcRatio t ε ≤ K₀ * (R : ℝ) ^ (-(ε₀ / 2)) * (2 : ℝ) ^ (-(ε - ε₀)) := by
    unfold abcRatio
    have hR1e : (0 : ℝ) < (R : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hR_pos _
    rw [div_le_iff₀ hR1e]
    have hmul_exp : (R : ℝ) ^ (-(ε₀ / 2)) * (R : ℝ) ^ (1 + ε) = (R : ℝ) ^ (1 + ε - ε₀ / 2) := by
      rw [← Real.rpow_add hR_pos]
      congr 1; ring
    have h2_le_R_pow : (2 : ℝ) ^ (-(ε - ε₀)) ≥ (R : ℝ) ^ (-(ε - ε₀)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg hR_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hR_ge2 (by linarith))
    calc (t.c : ℝ)
        ≤ K₀ * (R : ℝ) ^ (1 + ε₀ / 2) := h_abc_half
      _ = K₀ * ((R : ℝ) ^ (-(ε₀ / 2)) * (R : ℝ) ^ (-(ε - ε₀)) * (R : ℝ) ^ (1 + ε)) := by
          congr 1
          rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
          congr 1; ring
      _ ≤ K₀ * ((R : ℝ) ^ (-(ε₀ / 2)) * (2 : ℝ) ^ (-(ε - ε₀)) * (R : ℝ) ^ (1 + ε)) := by
          gcongr
      _ = K₀ * (R : ℝ) ^ (-(ε₀ / 2)) * (2 : ℝ) ^ (-(ε - ε₀)) * (R : ℝ) ^ (1 + ε) := by ring
  have h_pref_lt : K₀ * (R : ℝ) ^ (-(ε₀ / 2)) < (2 : ℝ) ^ (-ε₀) := by
    rw [Real.rpow_neg hR_pos.le, Real.rpow_neg (by norm_num), mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ε₀ := by positivity
    rw [inv_mul_eq_div, lt_div_iff₀ h2pos]
    calc K₀ * (2 : ℝ) ^ ε₀ = (2 : ℝ) ^ ε₀ * K₀ := by ring
      _ < (R : ℝ) ^ (ε₀ / 2) := hR_pow_gt
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-(ε - ε₀)) := by positivity
  calc abcRatio t ε
      ≤ K₀ * (R : ℝ) ^ (-(ε₀ / 2)) * (2 : ℝ) ^ (-(ε - ε₀)) := h_ratio_bound
    _ < (2 : ℝ) ^ (-ε₀) * (2 : ℝ) ^ (-(ε - ε₀)) := mul_lt_mul_of_pos_right h_pref_lt h2_pos
    _ = (2 : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; ring
    _ = abcRatio oneOneTwo ε := (abcRatio_oneOneTwo ε).symm

/-- On `[ε₀, ∞)`, `bestABCConst ε` equals the finite maximum over `championSet ε₀`. -/
theorem bestABCConst_eq_finset_sup (hABC : OAI.ExplicitABCBound)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {ε : ℝ} (hε : ε₀ ≤ ε) :
    bestABCConst ε =
      (championSet ε₀).sup' (championSet_nonempty ε₀) (fun t => abcRatio t ε) := by
  set S := championSet ε₀
  set hS := championSet_nonempty ε₀
  have hε_pos : 0 < ε := lt_of_lt_of_le hε₀ hε
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ S
    · exact Finset.le_sup' (fun s => abcRatio s ε) ht
    · have hlt := abcRatio_lt_oneOneTwo_of_not_mem_championSet hABC hε₀ hε ht
      exact hlt.le.trans (Finset.le_sup' (fun s => abcRatio s ε) (oneOneTwo_mem_championSet ε₀))
  · apply Finset.sup'_le hS
    intro t _
    exact abcRatio_le_bestABCConst hABC hε_pos t

/-- Part 1: For every `ε₀ > 0`, there is a finite nonempty `S : Finset ABCTriple` containing
`(1, 1, 2)` such that `bestABCConst ε = S.sup' hS (fun t => abcRatio t ε)` for all `ε ≥ ε₀`,
and `bestABCConst ε` is attained in `S`. -/
theorem exists_finite_champion_set (hABC : OAI.ExplicitABCBound)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (S : Finset ABCTriple) (hS : S.Nonempty),
      oneOneTwo ∈ S ∧
      (∀ ε, ε₀ ≤ ε → bestABCConst ε = S.sup' hS (fun t => abcRatio t ε)) ∧
      (∀ ε, ε₀ ≤ ε → ∃ t ∈ S, bestABCConst ε = abcRatio t ε) := by
  refine ⟨championSet ε₀, championSet_nonempty ε₀, oneOneTwo_mem_championSet ε₀, ?_, ?_⟩
  · intro ε hε
    exact bestABCConst_eq_finset_sup hABC hε₀ hε
  · intro ε hε
    rw [bestABCConst_eq_finset_sup hABC hε₀ hε]
    obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup' (championSet_nonempty ε₀) (fun t => abcRatio t ε)
    exact ⟨t, ht, hmax⟩

/-- For every `ε > 0`, `bestABCConst ε` is attained by some `t : ABCTriple`. -/
theorem bestABCConst_attained (hABC : OAI.ExplicitABCBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ABCTriple, bestABCConst ε = abcRatio t ε := by
  obtain ⟨_, _, _, _, hatt⟩ := exists_finite_champion_set hABC hε
  obtain ⟨t, _, ht⟩ := hatt ε le_rfl
  exact ⟨t, ht⟩

/-! ## Section 3: Global Analytic Properties on `(0, ∞)` -/

theorem bestABCConst_pos (hABC : OAI.ExplicitABCBound) :
    ∀ ε > 0, 0 < bestABCConst ε := by
  intro ε hε
  have h1 := abcRatio_pos oneOneTwo ε
  have h2 := abcRatio_le_bestABCConst hABC hε oneOneTwo
  linarith

theorem bestABCConst_strictAntiOn (hABC : OAI.ExplicitABCBound) :
    StrictAntiOn bestABCConst (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  obtain ⟨t, ht⟩ := bestABCConst_attained hABC (Set.mem_Ioi.mp hε₂)
  rw [ht]
  have hR_lt : (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (1 + ε₁) <
      (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (1 + ε₂) :=
    Real.rpow_lt_rpow_of_exponent_lt t.one_lt_rad_real (by linarith)
  have h_ratio_lt : abcRatio t ε₂ < abcRatio t ε₁ := by
    unfold abcRatio
    have hc : (0 : ℝ) < t.c := by exact_mod_cast t.hc
    have hR1 : (0 : ℝ) < (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (1 + ε₁) :=
      Real.rpow_pos_of_pos t.rad_real_pos _
    exact div_lt_div_of_pos_left hc hR1 hR_lt
  exact h_ratio_lt.trans_le (abcRatio_le_bestABCConst hABC (Set.mem_Ioi.mp hε₁) t)

private lemma log_abcRatio (t : ABCTriple) (ε : ℝ) :
    Real.log (abcRatio t ε) =
      Real.log (t.c : ℝ) - (1 + ε) * Real.log (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) := by
  unfold abcRatio
  have hc : (t.c : ℝ) ≠ 0 := by exact_mod_cast t.hc.ne'
  have hR : (0 : ℝ) < (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) := t.rad_real_pos
  have hRp : (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (1 + ε) ≠ 0 :=
    (Real.rpow_pos_of_pos hR _).ne'
  rw [Real.log_div hc hRp, Real.log_rpow hR]

private lemma log_abcRatio_affine (t : ABCTriple) {a b x y : ℝ} (hab : a + b = 1) :
    Real.log (abcRatio t (a * x + b * y)) =
      a * Real.log (abcRatio t x) + b * Real.log (abcRatio t y) := by
  rw [log_abcRatio, log_abcRatio, log_abcRatio]
  have h1 : 1 + (a * x + b * y) = a * (1 + x) + b * (1 + y) := by
    calc 1 + (a * x + b * y) = (a + b) + (a * x + b * y) := by rw [hab]
      _ = a * (1 + x) + b * (1 + y) := by ring
  have hc_eq : Real.log (t.c : ℝ) = a * Real.log (t.c : ℝ) + b * Real.log (t.c : ℝ) := by
    calc Real.log (t.c : ℝ) = (a + b) * Real.log (t.c : ℝ) := by rw [hab, one_mul]
      _ = a * Real.log (t.c : ℝ) + b * Real.log (t.c : ℝ) := by ring
  rw [h1]
  linarith

theorem log_bestABCConst_convexOn (hABC : OAI.ExplicitABCBound) :
    ConvexOn ℝ (Set.Ioi 0) (fun ε => Real.log (bestABCConst ε)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hy_pos : 0 < y := Set.mem_Ioi.mp hy
  have hz_pos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy_pos
    · have hb_nonneg : 0 ≤ b * y := mul_nonneg hb hy_pos.le
      have ha_pos' : 0 < a * x := mul_pos ha_pos hx_pos
      linarith
  obtain ⟨t, ht⟩ := bestABCConst_attained hABC hz_pos
  change Real.log (bestABCConst (a * x + b * y)) ≤
    a * Real.log (bestABCConst x) + b * Real.log (bestABCConst y)
  rw [ht, log_abcRatio_affine t hab]
  have hlogx : Real.log (abcRatio t x) ≤ Real.log (bestABCConst x) :=
    Real.log_le_log (abcRatio_pos t x) (abcRatio_le_bestABCConst hABC hx_pos t)
  have hlogy : Real.log (abcRatio t y) ≤ Real.log (bestABCConst y) :=
    Real.log_le_log (abcRatio_pos t y) (abcRatio_le_bestABCConst hABC hy_pos t)
  exact add_le_add (mul_le_mul_of_nonneg_left hlogx ha) (mul_le_mul_of_nonneg_left hlogy hb)

private lemma continuous_abcRatio (t : ABCTriple) : Continuous (fun ε => abcRatio t ε) := by
  unfold abcRatio
  refine continuous_const.div ?_ (fun ε => (Real.rpow_pos_of_pos t.rad_real_pos _).ne')
  exact Continuous.rpow continuous_const (continuous_const.add continuous_id)
    (fun _ => Or.inl t.rad_real_pos.ne')

private lemma continuous_finset_sup' {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => S.sup' hS (fun i => f i x)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have hf_s : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_cons_of_mem hj)
    have hcont : Continuous (fun x => max (f i x) (s.sup' hs (fun j => f j x))) :=
      (hf i (Finset.mem_cons_self i s)).sup (ih hf_s)
    have h_eq : (fun x => (Finset.cons i s hi).sup' (Finset.cons_nonempty hi) (fun j => f j x)) =
        fun x => max (f i x) (s.sup' hs (fun j => f j x)) := by
      ext x
      exact Finset.sup'_cons hs (fun j => f j x)
    rw [h_eq]
    exact hcont

theorem bestABCConst_continuousOn (hABC : OAI.ExplicitABCBound) :
    ContinuousOn bestABCConst (Set.Ioi 0) := by
  intro ε₀ hε₀
  have hε₀_pos : 0 < ε₀ := Set.mem_Ioi.mp hε₀
  have hεhalf : 0 < ε₀ / 2 := half_pos hε₀_pos
  obtain ⟨S, hS, _, hS_eq, _⟩ := exists_finite_champion_set hABC hεhalf
  have hcont : Continuous (fun ε => S.sup' hS (fun t => abcRatio t ε)) :=
    continuous_finset_sup' S hS (fun t => abcRatio t) (fun t _ => continuous_abcRatio t)
  have hnhds : Set.Ici (ε₀ / 2) ∈ nhdsWithin ε₀ (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Ici_mem_nhds (by linarith))
  have heq : bestABCConst =ᶠ[nhdsWithin ε₀ (Set.Ioi 0)]
      (fun ε => S.sup' hS (fun t => abcRatio t ε)) := by
    filter_upwards [hnhds] with ε hε
    exact hS_eq ε hε
  exact (hcont.continuousWithinAt).congr_of_eventuallyEq heq (hS_eq ε₀ (by linarith))

/-- On every `[ε₀, ∞)`, `bestABCConst` is a finite maximum of exponentials `c_t * R_t ^ (-(1 + ε))`
over `S` (so at most `S.card` exponential pieces). -/
theorem bestABCConst_piecewise_exponential (hABC : OAI.ExplicitABCBound)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (S : Finset ABCTriple) (hS : S.Nonempty),
      ∀ ε, ε₀ ≤ ε →
        bestABCConst ε = S.sup' hS (fun t =>
          (t.c : ℝ) * (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ^ (-(1 + ε))) := by
  obtain ⟨S, hS, _, hS_eq, _⟩ := exists_finite_champion_set hABC hε₀
  refine ⟨S, hS, fun ε hε => ?_⟩
  rw [hS_eq ε hε]
  congr 1
  ext t
  exact abcRatio_eq_mul_rpow_neg t ε

/-- Each triple `t : ABCTriple` maximizes `bestABCConst` on a convex subset (an interval)
of `(0, ∞)`. Combined with `bestABCConst_piecewise_exponential`, `bestABCConst` on
`[ε₀, ∞)` consists of at most `S.card` contiguous exponential pieces. -/
theorem bestABCConst_maximizer_set_convex (hABC : OAI.ExplicitABCBound) (t : ABCTriple) :
    Convex ℝ {ε : ℝ | 0 < ε ∧ bestABCConst ε = abcRatio t ε} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx_pos, hxeq⟩
  rcases hy with ⟨hy_pos, hyeq⟩
  have hz_pos : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy_pos
    · have : 0 ≤ b * y := mul_nonneg hb hy_pos.le
      have : 0 < a * x := mul_pos ha_pos hx_pos
      linarith
  refine ⟨hz_pos, ?_⟩
  have hconv := (log_bestABCConst_convexOn hABC).2 (Set.mem_Ioi.mpr hx_pos)
    (Set.mem_Ioi.mpr hy_pos) ha hb hab
  change Real.log (bestABCConst (a * x + b * y)) ≤
    a * Real.log (bestABCConst x) + b * Real.log (bestABCConst y) at hconv
  rw [hxeq, hyeq, ← log_abcRatio_affine t hab] at hconv
  have hle : Real.log (abcRatio t (a * x + b * y)) ≤
      Real.log (bestABCConst (a * x + b * y)) :=
    Real.log_le_log (abcRatio_pos t _) (abcRatio_le_bestABCConst hABC hz_pos t)
  have hlog_eq : Real.log (bestABCConst (a * x + b * y)) =
      Real.log (abcRatio t (a * x + b * y)) := le_antisymm hconv hle
  exact Real.log_injOn_pos (bestABCConst_pos hABC _ hz_pos) (abcRatio_pos t _) hlog_eq

/-! ## Section 4: Exact Closed-Form Regime `K(ε) = 2 ^ (-ε)` -/

private lemma exists_eq_two_pow_of_prime_dvd :
    ∀ n : ℕ, 0 < n → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hprime
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
    · exact ⟨0, by simp⟩
    · have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1.ne'
      have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin_eq : n.minFac = 2 := hprime n.minFac hmin_prime hmin_dvd
      have h2_dvd : 2 ∣ n := hmin_eq ▸ hmin_dvd
      obtain ⟨m, hm⟩ := h2_dvd
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      have hm_prime : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 := by
        intro p hp hpm
        exact hprime p hp (hm ▸ dvd_mul_of_dvd_right hpm 2)
      obtain ⟨k, rfl⟩ := ih m hm_lt hm_pos hm_prime
      exact ⟨k + 1, by rw [hm, pow_succ']⟩

/-- Unconditionally, every `ABCTriple` other than `(1, 1, 2)` has radical at least `6`. -/
theorem rad_ge_six_of_ne_one_one_two (t : ABCTriple) (ht : t ≠ oneOneTwo) :
    6 ≤ EffectiveRoth.radical (t.a * t.b * t.c) := by
  set R := EffectiveRoth.radical (t.a * t.b * t.c)
  have hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ t.a * t.b * t.c := by
    by_contra hno
    have hno' : ∀ p : ℕ, p.Prime → p ∣ t.a * t.b * t.c → p = 2 := by
      intro p hp hdvd
      by_contra hne
      exact hno ⟨p, hp, hne, hdvd⟩
    have ha_pow := exists_eq_two_pow_of_prime_dvd t.a t.ha (fun p hp hpa =>
      hno' p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa _) _))
    have hb_pow := exists_eq_two_pow_of_prime_dvd t.b t.hb (fun p hp hpb =>
      hno' p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpb _) _))
    have hc_pow := exists_eq_two_pow_of_prime_dvd t.c t.hc (fun p hp hpc =>
      hno' p hp (dvd_mul_of_dvd_right hpc _))
    obtain ⟨i, hi⟩ := ha_pow
    obtain ⟨j, hj⟩ := hb_pow
    obtain ⟨k, hk⟩ := hc_pow
    have hij : i = 0 ∨ j = 0 := by
      by_contra hnot
      push Not at hnot
      have h2a : 2 ∣ t.a := hi ▸ dvd_pow_self 2 hnot.1
      have h2b : 2 ∣ t.b := hj ▸ dvd_pow_self 2 hnot.2
      have h2g : 2 ∣ Nat.gcd t.a t.b := Nat.dvd_gcd h2a h2b
      rw [t.hcop] at h2g
      omega
    have hsum : 2 ^ i + 2 ^ j = 2 ^ k := by rw [← hi, ← hj, ← hk, t.hab]
    rcases hij with rfl | rfl
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
        omega
      have hj0 : j = 0 := by
        by_contra hj_ne
        have h2j : 2 ∣ 2 ^ j := dvd_pow_self 2 hj_ne
        have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have hodd_lhs : (2 ^ 0 + 2 ^ j) % 2 = 1 := by omega
        have heven_rhs : (2 ^ k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2k
        omega
      subst hj0
      have : t = oneOneTwo := ABCTriple.ext_ab hi hj
      exact ht this
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        have : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
        omega
      have hi0 : i = 0 := by
        by_contra hi_ne
        have h2i : 2 ∣ 2 ^ i := dvd_pow_self 2 hi_ne
        have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have hodd_lhs : (2 ^ i + 2 ^ 0) % 2 = 1 := by omega
        have heven_rhs : (2 ^ k) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2k
        omega
      subst hi0
      have : t = oneOneTwo := ABCTriple.ext_ab hi hj
      exact ht this
  obtain ⟨p, hp_prime, hp_ne2, hp_dvd⟩ := hodd
  have hp_mem : p ∈ (t.a * t.b * t.c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, t.prod_pos.ne'⟩
  have hp_dvd_R : p ∣ R := Finset.dvd_prod_of_mem id hp_mem
  have h2_dvd_R : 2 ∣ R := t.two_dvd_rad
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h => by
    have : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h).symm
    exact hp_ne2 this)
  have h2p_dvd : 2 * p ∣ R := hcop.mul_dvd_of_dvd_of_dvd h2_dvd_R hp_dvd_R
  have hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have h2p_le : 2 * p ≤ R := Nat.le_of_dvd (EffectiveRoth.radical_pos _) h2p_dvd
  omega

private lemma one_lt_log_threshold (hABC : OAI.ExplicitABCBound) :
    1 ≤ Real.log (6 * bestABCConst 1) / Real.log 3 := by
  have h12 : (1 / 2 : ℝ) ≤ bestABCConst 1 := by
    have h := abcRatio_le_bestABCConst hABC (by norm_num : (0 : ℝ) < 1) oneOneTwo
    rw [abcRatio_oneOneTwo] at h
    norm_num at h
    exact h
  have h3 : (3 : ℝ) ≤ 6 * bestABCConst 1 := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog3, one_mul]
  exact Real.log_le_log (by norm_num) h3

private lemma abcRatio_lt_oneOneTwo_of_large_eps (hABC : OAI.ExplicitABCBound)
    {ε : ℝ} (hε : Real.log (6 * bestABCConst 1) / Real.log 3 < ε)
    {t : ABCTriple} (ht : t ≠ oneOneTwo) :
    abcRatio t ε < abcRatio oneOneTwo ε := by
  have hε1 : 1 < ε := lt_of_le_of_lt (one_lt_log_threshold hABC) hε
  set R : ℕ := EffectiveRoth.radical (t.a * t.b * t.c)
  have hR6 : 6 ≤ R := rad_ge_six_of_ne_one_one_two t ht
  have hR6_real : (6 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR6
  have hR_pos : (0 : ℝ) < (R : ℝ) := t.rad_real_pos
  have h_at_one : (t.c : ℝ) ≤ bestABCConst 1 * (R : ℝ) ^ (2 : ℝ) := by
    have h := abcRatio_le_bestABCConst hABC (by norm_num : (0 : ℝ) < 1) t
    unfold abcRatio at h
    rw [show (1 + 1 : ℝ) = (2 : ℝ) by norm_num] at h
    have hR2 : (0 : ℝ) < (R : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
    rw [div_le_iff₀ hR2] at h
    exact h
  have h_bound1 : abcRatio t ε ≤ bestABCConst 1 * (R : ℝ) ^ (1 - ε) := by
    unfold abcRatio
    have hR1e : (0 : ℝ) < (R : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hR_pos _
    rw [div_le_iff₀ hR1e]
    calc (t.c : ℝ)
        ≤ bestABCConst 1 * (R : ℝ) ^ (2 : ℝ) := h_at_one
      _ = bestABCConst 1 * ((R : ℝ) ^ (1 - ε) * (R : ℝ) ^ (1 + ε)) := by
          congr 1
          rw [← Real.rpow_add hR_pos]
          congr 1; ring
      _ = bestABCConst 1 * (R : ℝ) ^ (1 - ε) * (R : ℝ) ^ (1 + ε) := by ring
  have h_R_pow : (R : ℝ) ^ (1 - ε) ≤ (6 : ℝ) ^ (1 - ε) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 6) hR6_real (by linarith)
  have h6_split : (6 : ℝ) ^ (1 - ε) = 6 * (2 : ℝ) ^ (-ε) * (3 : ℝ) ^ (-ε) := by
    have h61 : (6 : ℝ) ^ (1 - ε) = 6 * (6 : ℝ) ^ (-ε) := by
      rw [show (1 - ε : ℝ) = 1 + (-ε) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    have h23 : (6 : ℝ) ^ (-ε) = (2 : ℝ) ^ (-ε) * (3 : ℝ) ^ (-ε) := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    rw [h61, h23]; ring
  have hB1_pos : 0 < bestABCConst 1 := bestABCConst_pos hABC 1 (by norm_num)
  have h_lt_three_pow : 6 * bestABCConst 1 < (3 : ℝ) ^ ε := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog3] at hε
    have hlog_eq : ε * Real.log 3 = Real.log ((3 : ℝ) ^ ε) := by
      rw [Real.log_rpow (by norm_num)]
    rw [hlog_eq] at hε
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hε
  have h_coeff_lt : (6 * bestABCConst 1) * (3 : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg (by norm_num), mul_inv_lt_iff₀ (by positivity), one_mul]
    exact h_lt_three_pow
  calc abcRatio t ε
      ≤ bestABCConst 1 * (R : ℝ) ^ (1 - ε) := h_bound1
    _ ≤ bestABCConst 1 * (6 : ℝ) ^ (1 - ε) := by
        exact mul_le_mul_of_nonneg_left h_R_pow hB1_pos.le
    _ = ((6 * bestABCConst 1) * (3 : ℝ) ^ (-ε)) * (2 : ℝ) ^ (-ε) := by
        rw [h6_split]; ring
    _ < 1 * (2 : ℝ) ^ (-ε) := mul_lt_mul_of_pos_right h_coeff_lt (by positivity)
    _ = abcRatio oneOneTwo ε := by rw [one_mul, abcRatio_oneOneTwo]

/-- Part 3: For `ε > Real.log (6 * bestABCConst 1) / Real.log 3` (which implies `1 < ε`),
`bestABCConst ε = (2 : ℝ) ^ (-ε)` exactly. -/
theorem bestABCConst_eq_two_rpow_neg (hABC : OAI.ExplicitABCBound)
    {ε : ℝ} (hε : Real.log (6 * bestABCConst 1) / Real.log 3 < ε) :
    bestABCConst ε = (2 : ℝ) ^ (-ε) := by
  have hε1 : 1 < ε := lt_of_le_of_lt (one_lt_log_threshold hABC) hε
  have hε_pos : 0 < ε := by linarith
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    by_cases ht : t = oneOneTwo
    · subst ht; dsimp only; rw [abcRatio_oneOneTwo]
    · exact (abcRatio_lt_oneOneTwo_of_large_eps hABC hε ht).le.trans (abcRatio_oneOneTwo ε).le
  · have h := abcRatio_le_bestABCConst hABC hε_pos oneOneTwo
    rwa [abcRatio_oneOneTwo] at h

/-- For `ε > Real.log (6 * bestABCConst 1) / Real.log 3`, `(1, 1, 2)` is the unique
maximizing `ABCTriple`. -/
theorem bestABCConst_unique_maximizer (hABC : OAI.ExplicitABCBound)
    {ε : ℝ} (hε : Real.log (6 * bestABCConst 1) / Real.log 3 < ε) (t : ABCTriple) :
    abcRatio t ε = bestABCConst ε ↔ t = oneOneTwo := by
  rw [bestABCConst_eq_two_rpow_neg hABC hε, ← abcRatio_oneOneTwo]
  constructor
  · intro heq
    by_contra ht
    exact absurd heq (abcRatio_lt_oneOneTwo_of_large_eps hABC hε ht).ne
  · rintro rfl; rfl

/-! ## Section 5: Boundary Limits at `∞` and `0⁺` -/

/-- As `ε → ∞`, `bestABCConst ε → 0`. -/
theorem tendsto_bestABCConst_atTop (hABC : OAI.ExplicitABCBound) :
    Filter.Tendsto bestABCConst Filter.atTop (nhds 0) := by
  have hev : bestABCConst =ᶠ[Filter.atTop] (fun ε : ℝ => (2 : ℝ) ^ (-ε)) := by
    filter_upwards [Filter.eventually_gt_atTop (Real.log (6 * bestABCConst 1) / Real.log 3)]
      with ε hε
    exact bestABCConst_eq_two_rpow_neg hABC hε
  rw [Filter.tendsto_congr' hev]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_exp : Filter.Tendsto (fun ε : ℝ => (2 : ℝ) ^ ε) Filter.atTop Filter.atTop := by
    have hfun : (fun ε : ℝ => (2 : ℝ) ^ ε) = fun ε => Real.exp (Real.log 2 * ε) := by
      ext ε
      rw [Real.rpow_def_of_pos (by norm_num)]
    rw [hfun]
    exact Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hlog2 Filter.tendsto_id)
  have h_inv : Filter.Tendsto (fun ε : ℝ => ((2 : ℝ) ^ ε)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h_exp
  have hfun2 : (fun ε : ℝ => (2 : ℝ) ^ (-ε)) = fun ε => ((2 : ℝ) ^ ε)⁻¹ := by
    ext ε
    rw [Real.rpow_neg (by norm_num)]
  rwa [hfun2]

/-- Elementary LTE divisibility: `2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1` for all `k : ℕ`. -/
private lemma two_pow_dvd_three_pow_sub_one :
    ∀ k : ℕ, 2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    set x := 3 ^ (2 ^ (k + 1))
    have hx1 : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
    have hpow : 3 ^ (2 ^ (k + 1 + 1)) = x * x := by
      rw [pow_succ 2 (k + 1), mul_two, pow_add]
    have hdiff : 3 ^ (2 ^ (k + 1 + 1)) - 1 = (x - 1) * (x + 1) := by
      have hx2 : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x (by omega)
      rw [hpow, ← sq]
      zify [hx1, hx2]
      ring
    have hx_odd : x % 2 = 1 := by
      have h : 3 ^ (2 ^ (k + 1)) % 2 = 1 := by
        rw [Nat.pow_mod]; norm_num
      exact h
    have h2_dvd : 2 ∣ x + 1 := by omega
    rw [hdiff, show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    exact Nat.mul_dvd_mul ih h2_dvd

private def lteTriple (k : ℕ) : ABCTriple where
  a := 1
  b := 3 ^ (2 ^ (k + 1)) - 1
  c := 3 ^ (2 ^ (k + 1))
  ha := by decide
  hb := by
    have h1 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
    have h2 : 3 ^ 2 ≤ 3 ^ (2 ^ (k + 1)) := Nat.pow_le_pow_right (by decide) h1
    omega
  hab := by
    have h1 : 1 ≤ 3 ^ (2 ^ (k + 1)) := Nat.one_le_pow _ _ (by decide)
    omega
  hcop := Nat.coprime_one_left _

private lemma lteTriple_rad_ratio (k : ℕ) :
    (2 : ℝ) ^ (k + 3) / 6 <
      ((lteTriple k).c : ℝ) /
        (EffectiveRoth.radical ((lteTriple k).a * (lteTriple k).b * (lteTriple k).c) : ℝ) := by
  set t := lteTriple k
  obtain ⟨m, hm⟩ := two_pow_dvd_three_pow_sub_one k
  have hb_pos : 0 < t.b := t.hb
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    change t.b = 2 ^ (k + 3) * 0 at hm
    omega
  have hrad_le : EffectiveRoth.radical (t.a * t.b * t.c) ≤ 6 * m := by
    apply EffectiveRoth.radical_le_of_prime_dvd (by positivity)
    intro p hp hdvd
    have hdvd' : p ∣ 2 ^ (k + 3) * m * 3 ^ (2 ^ (k + 1)) := by
      change p ∣ 1 * (3 ^ (2 ^ (k + 1)) - 1) * 3 ^ (2 ^ (k + 1)) at hdvd
      rwa [one_mul, hm] at hdvd
    rcases hp.dvd_mul.mp hdvd' with hleft | h3pow
    · rcases hp.dvd_mul.mp hleft with h2pow | hm_dvd
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h2pow
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 3) m
      · exact dvd_mul_of_dvd_right hm_dvd 6
    · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow h3pow
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp3 2) m
  have hm_lt : (m : ℝ) < (t.c : ℝ) / (2 : ℝ) ^ (k + 3) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
    rw [lt_div_iff₀ h2pos]
    have hnat : m * 2 ^ (k + 3) < t.c := by
      have : t.b < t.c := by
        change 3 ^ (2 ^ (k + 1)) - 1 < 3 ^ (2 ^ (k + 1))
        have : 1 ≤ 3 ^ (2 ^ (k + 1)) := Nat.one_le_pow _ _ (by decide)
        omega
      change t.b = 2 ^ (k + 3) * m at hm
      rw [mul_comm] at hm
      omega
    exact_mod_cast hnat
  have hR_pos : (0 : ℝ) < (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) := t.rad_real_pos
  have hR_lt : (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) <
      6 * ((t.c : ℝ) / (2 : ℝ) ^ (k + 3)) := by
    have hle : (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ) ≤ 6 * (m : ℝ) := by
      exact_mod_cast hrad_le
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hR_pos]
  calc (2 : ℝ) ^ (k + 3) * (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ)
      < (2 : ℝ) ^ (k + 3) * (6 * ((t.c : ℝ) / (2 : ℝ) ^ (k + 3))) :=
        mul_lt_mul_of_pos_left hR_lt h2pos
    _ = (t.c : ℝ) * 6 := by field_simp

/-- As `ε → 0⁺`, `bestABCConst ε → ∞`. -/
theorem tendsto_bestABCConst_nhdsGT_zero (hABC : OAI.ExplicitABCBound) :
    Filter.Tendsto bestABCConst (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt (12 * max M 0)
  have hk_pow : M ≤ (2 : ℝ) ^ (k + 3) / 12 := by
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
      have hnat : k ≤ 2 ^ (k + 3) := by
        have := Nat.lt_pow_self (a := 2) (by decide : 1 < 2) (n := k + 3)
        omega
      exact_mod_cast hnat
    have h2 : 12 * M ≤ (k : ℝ) := by
      have : M ≤ max M 0 := le_max_left M 0
      linarith
    linarith
  set t := lteTriple k
  set R : ℝ := (EffectiveRoth.radical (t.a * t.b * t.c) : ℝ)
  have hR1 : 1 < R := t.one_lt_rad_real
  have hR_pos : 0 < R := t.rad_real_pos
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  set δ : ℝ := Real.log 2 / Real.log R
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) hlogR
  have hIoo : Set.Ioo 0 δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ))
  filter_upwards [hIoo] with ε ⟨hε_pos, hε_lt⟩
  have hR_eps_lt : R ^ ε < 2 := by
    have hmul : ε * Real.log R < Real.log 2 := (lt_div_iff₀ hlogR).mp hε_lt
    rw [← Real.log_rpow hR_pos] at hmul
    exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hR_pos _) (by norm_num)).mp hmul
  have hR_neg_eps : (1 / 2 : ℝ) < R ^ (-ε) := by
    rw [Real.rpow_neg hR_pos.le, one_div]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hR_pos _) hR_eps_lt
  have hratio_ge : M ≤ abcRatio t ε := by
    have h1 := lteTriple_rad_ratio k
    have hsplit : abcRatio t ε = ((t.c : ℝ) / R) * R ^ (-ε) := by
      unfold abcRatio
      rw [Real.rpow_add hR_pos, Real.rpow_one, Real.rpow_neg hR_pos.le]
      ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) / 6 := by positivity
    have hcR_nonneg : 0 ≤ (t.c : ℝ) / R := by positivity
    calc M ≤ (2 : ℝ) ^ (k + 3) / 12 := hk_pow
      _ = ((2 : ℝ) ^ (k + 3) / 6) * (1 / 2) := by ring
      _ ≤ ((t.c : ℝ) / R) * R ^ (-ε) := by
          exact mul_le_mul h1.le hR_neg_eps.le (by norm_num) hcR_nonneg
      _ = abcRatio t ε := hsplit.symm
  exact hratio_ge.trans (abcRatio_le_bestABCConst hABC hε_pos t)

end TensorConsequences.BestABCConstant
