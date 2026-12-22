import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CohenLenstraIQ.MalleMoments
import CohenLenstraIQ.SchurMultiplier
import CohenLenstraIQ.BinaryCubic
import CohenLenstraIQ.BinaryQuinticHessian

/-!
# Main Theorems and Conditional Assembly

This file completes the formalization for `CohenLenstraIQ` by proving:
1. **Theorem D (`unique_minimal_mu_p_field`)**: Unconditional arithmetic theorem:
   for any odd prime `p` and `r₂ ≥ 1` with `(p - 1) ∣ 2 * r₂`, we have
   `(p - 1) / 2 ≤ r₂`, relative unit rank `u = (2 * r₂ - 1) - (r₂ - 1) = r₂`,
   and `r₂ = 1 ↔ p = 3 ∧ r₂ = 1`.
2. **Generalized Lagrange LP Inequalities & Surplus Amplification**:
   - Unconditional pointwise LP inequalities for every `ℓ : ℚ` with `2 ≤ ℓ`
     (`indicator_r_eq_0_le_gen`, `indicator_r_eq_0_ge_gen`,
     `indicator_r_eq_1_ge_gen`, `indicator_r_ge_2_le_gen`,
     `indicator_L_indiv_ge`), plus the `ℓ = 3` and `L = {3, 5}` corollaries.
   - Uniform `ℓ×` surplus amplification for every `ℓ ≠ 0`, `u : ℕ`
     (`clm_surplus_gen`, `malle_surplus_gen`).
   - Exact sharpness-witness algebraic identities (`sharpness_witness_moments`,
     `sharpness_witness_nonneg`).
3. **Conditional Assembly of Theorems A, B, C** (for the relative class group `Cl(K/F)`):
   Transparent input structures encoding the unformalized analytic/counting inputs
   (first and second surjection moments and the subgroup-counting decompositions),
   connected to the unconditionally proved `SchurMultiplier` cardinalities
   (`AltForm.card_mu_not_in_F`, `AltForm.card_mu_in_F`) and `MalleMoments` identities
   (`clm_3_u1_k2`, `malle_3_u1_k2`, `clm_5_u1_k1`).
-/

namespace CohenLenstraIQ

/-! ### Theorem D: Uniqueness of the Minimal `μ_p`-Field -/

/-- **Theorem D**: Let `p` be an odd prime and let `r₂ ≥ 1` satisfy `(p - 1) ∣ 2 * r₂`
(the signature divisibility condition for a totally complex number field of degree `2 * r₂`
containing `μ_p`). Then:
1. `(p - 1) / 2 ≤ r₂`,
2. `1 ≤ r₂`,
3. `r₂ = 1 ↔ p = 3 ∧ r₂ = 1` (uniqueness of `ℚ(ζ₃)` among totally complex fields with `u = 1`),
4. the relative unit rank equals `(2 * r₂ - 1) - (r₂ - 1) = r₂`. -/
theorem unique_minimal_mu_p_field {p r2 : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hdvd : (p - 1) ∣ 2 * r2) (hr2 : 1 ≤ r2) :
    (p - 1) / 2 ≤ r2 ∧
    1 ≤ r2 ∧
    (r2 = 1 ↔ p = 3 ∧ r2 = 1) ∧
    (2 * r2 - 1) - (r2 - 1) = r2 := by
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hle : p - 1 ≤ 2 * r2 := Nat.le_of_dvd (by omega) hdvd
  refine ⟨by omega, hr2, ?_, by omega⟩
  constructor
  · intro hr
    exact ⟨by omega, hr⟩
  · exact And.right

/-! ### Generalized Lagrange LP Inequalities (all primes `ℓ ≥ 2`) -/

/-- Generalized pointwise upper bound on `𝟏_{r = 0}` in terms of `X = ℓ^r` (for `ℓ ≥ 2`):
`𝟏_{r = 0} ≤ (X - ℓ)(X - ℓ²) / ((ℓ - 1)(ℓ² - 1))`. -/
theorem indicator_r_eq_0_le_gen {ℓ : ℚ} (hℓ : 2 ≤ ℓ) (r : ℕ) :
    (if r = 0 then (1 : ℚ) else 0) ≤
      (ℓ ^ r - ℓ) * (ℓ ^ r - ℓ ^ 2) / ((ℓ - 1) * (ℓ ^ 2 - 1)) := by
  have hden1 : 0 < ℓ - 1 := by linarith
  have hden2 : 0 < ℓ ^ 2 - 1 := by nlinarith
  have hden : 0 < (ℓ - 1) * (ℓ ^ 2 - 1) := mul_pos hden1 hden2
  match r with
  | 0 =>
    simp only [↓reduceIte, pow_zero]
    rw [le_div_iff₀ hden]
    nlinarith
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte, pow_one, sub_self, zero_mul, zero_div, le_refl]
  | 2 =>
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, sub_self, mul_zero, zero_div, le_refl]
  | n + 3 =>
    have h1 : (1 : ℚ) ≤ ℓ ^ n := one_le_pow₀ (by linarith)
    have hpow : ℓ ^ 2 ≤ ℓ ^ (n + 3) := by
      have : ℓ ^ (n + 3) = ℓ ^ n * ℓ ^ 3 := by rw [pow_add]
      rw [this]
      nlinarith
    have hℓ_le : ℓ ≤ ℓ ^ 2 := by nlinarith
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le

/-- Generalized pointwise lower bound on `𝟏_{r = 0}` in terms of `X = ℓ^r` (for `ℓ ≥ 2`):
`1 - (X - 1) / (ℓ - 1) ≤ 𝟏_{r = 0}`. -/
theorem indicator_r_eq_0_ge_gen {ℓ : ℚ} (hℓ : 2 ≤ ℓ) (r : ℕ) :
    1 - (ℓ ^ r - 1) / (ℓ - 1) ≤ (if r = 0 then (1 : ℚ) else 0) := by
  have hden : 0 < ℓ - 1 := by linarith
  cases r with
  | zero =>
    simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h1 : (1 : ℚ) ≤ ℓ ^ n := one_le_pow₀ (by linarith)
    have hpow : ℓ ≤ ℓ ^ (n + 1) := by
      rw [pow_succ]
      nlinarith
    have hge : 1 ≤ (ℓ ^ (n + 1) - 1) / (ℓ - 1) := by
      rw [le_div_iff₀ hden]
      linarith
    linarith

/-- Generalized pointwise lower bound on `𝟏_{r = 1}` in terms of `X = ℓ^r` (for `ℓ ≥ 2`):
`(X - 1)(ℓ² - X) / (ℓ (ℓ - 1)²) ≤ 𝟏_{r = 1}`. -/
theorem indicator_r_eq_1_ge_gen {ℓ : ℚ} (hℓ : 2 ≤ ℓ) (r : ℕ) :
    (ℓ ^ r - 1) * (ℓ ^ 2 - ℓ ^ r) / (ℓ * (ℓ - 1) ^ 2) ≤
      (if r = 1 then (1 : ℚ) else 0) := by
  have hden : 0 < ℓ * (ℓ - 1) ^ 2 := mul_pos (by linarith) (pow_pos (by linarith) 2)
  match r with
  | 0 =>
    simp only [Nat.zero_ne_one, ↓reduceIte, pow_zero, sub_self, zero_mul, zero_div, le_refl]
  | 1 =>
    simp only [↓reduceIte, pow_one]
    rw [div_le_iff₀ hden]
    nlinarith
  | 2 =>
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, sub_self, mul_zero, zero_div, le_refl]
  | n + 3 =>
    have h1 : (1 : ℚ) ≤ ℓ ^ n := one_le_pow₀ (by linarith)
    have hpow : ℓ ^ 2 ≤ ℓ ^ (n + 3) := by
      have : ℓ ^ (n + 3) = ℓ ^ n * ℓ ^ 3 := by rw [pow_add]
      rw [this]
      nlinarith
    have hne : n + 3 ≠ 1 := by omega
    simp only [hne, ↓reduceIte]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)) hden.le

/-- Generalized pointwise upper bound on `𝟏_{r ≥ 2}` in terms of `X = ℓ^r` (for `ℓ ≥ 2`):
`𝟏_{r ≥ 2} ≤ (X - 1)(X - ℓ) / (ℓ (ℓ - 1)(ℓ² - 1))`. -/
theorem indicator_r_ge_2_le_gen {ℓ : ℚ} (hℓ : 2 ≤ ℓ) (r : ℕ) :
    (if 2 ≤ r then (1 : ℚ) else 0) ≤
      (ℓ ^ r - 1) * (ℓ ^ r - ℓ) / (ℓ * (ℓ - 1) * (ℓ ^ 2 - 1)) := by
  have hden : 0 < ℓ * (ℓ - 1) * (ℓ ^ 2 - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
  match r with
  | 0 =>
    simp only [show ¬(2 ≤ 0) by omega, ↓reduceIte, pow_zero, sub_self, zero_mul, zero_div, le_refl]
  | 1 =>
    simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, pow_one, sub_self, mul_zero, zero_div, le_refl]
  | n + 2 =>
    have h1 : (1 : ℚ) ≤ ℓ ^ n := one_le_pow₀ (by linarith)
    have hpow : ℓ ^ 2 ≤ ℓ ^ (n + 2) := by
      rw [pow_add]
      nlinarith
    have hle : 2 ≤ n + 2 := Nat.le_add_left 2 n
    simp only [hle, ↓reduceIte]
    rw [le_div_iff₀ hden]
    have hA : ℓ ^ 2 - 1 ≤ ℓ ^ (n + 2) - 1 := by linarith
    have hB : ℓ * (ℓ - 1) ≤ ℓ ^ (n + 2) - ℓ := by nlinarith
    have hA0 : 0 ≤ ℓ ^ 2 - 1 := by nlinarith
    have hB0 : 0 ≤ ℓ * (ℓ - 1) := by nlinarith
    calc 1 * (ℓ * (ℓ - 1) * (ℓ ^ 2 - 1))
        = (ℓ ^ 2 - 1) * (ℓ * (ℓ - 1)) := by ring
      _ ≤ (ℓ ^ (n + 2) - 1) * (ℓ ^ (n + 2) - ℓ) :=
          mul_le_mul hA hB hB0 (le_trans hA0 hA)

/-- Generalized pointwise lower bound on simultaneous indivisibility for any finite set
`L` of integers `≥ 2` (in particular, any finite set of primes):
`1 - ∑ p ∈ L, (p^{r(p)} - 1) / (p - 1) ≤ 𝟏_{∀ p ∈ L, r(p) = 0}`. -/
theorem indicator_L_indiv_ge (L : Finset ℕ) (hL : ∀ p ∈ L, 2 ≤ p) (r : ℕ → ℕ) :
    1 - ∑ p ∈ L, (((p : ℚ) ^ r p - 1) / ((p : ℚ) - 1)) ≤
      (if ∀ p ∈ L, r p = 0 then (1 : ℚ) else 0) := by
  by_cases hall : ∀ p ∈ L, r p = 0
  · rw [ite_eq_left hall]
    have hzero : ∑ p ∈ L, (((p : ℚ) ^ r p - 1) / ((p : ℚ) - 1)) = 0 :=
      Finset.sum_eq_zero fun p hp => by simp [hall p hp]
    rw [hzero]
    norm_num
  · rw [ite_eq_right hall]
    push Not at hall
    rcases hall with ⟨q, hq, hqr⟩
    have hterm_nonneg : ∀ p ∈ L, (0 : ℚ) ≤ ((p : ℚ) ^ r p - 1) / ((p : ℚ) - 1) := fun p hp => by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hL p hp
      have h1 : (1 : ℚ) ≤ (p : ℚ) ^ r p := one_le_pow₀ (by linarith)
      exact div_nonneg (by linarith) (by linarith)
    have hq_ge : (1 : ℚ) ≤ ((q : ℚ) ^ r q - 1) / ((q : ℚ) - 1) := by
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hL q hq
      have hge : 1 ≤ r q := Nat.pos_of_ne_zero hqr
      have hpow : (q : ℚ) ≤ (q : ℚ) ^ r q := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge
        rw [hm, pow_add, pow_one]
        have h1 : (1 : ℚ) ≤ (q : ℚ) ^ m := one_le_pow₀ (by linarith)
        nlinarith
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hsum_ge : (1 : ℚ) ≤ ∑ p ∈ L, (((p : ℚ) ^ r p - 1) / ((p : ℚ) - 1)) :=
      le_trans hq_ge (Finset.single_le_sum hterm_nonneg hq)
    linarith

/-! ### `ℓ = 3` and `L = {3, 5}` Specializations -/

/-- Pointwise upper bound on `𝟏_{r₃ = 0}` in terms of `X₃ = 3^{r₃}`. -/
theorem indicator_r3_eq_0_le (r3 : ℕ) :
    (if r3 = 0 then (1 : ℚ) else 0) ≤
      ((3 : ℚ) ^ r3 - 3) * ((3 : ℚ) ^ r3 - 9) / 16 := by
  have h := indicator_r_eq_0_le_gen (ℓ := 3) (by norm_num) r3
  convert h using 2 <;> norm_num

/-- Pointwise upper bound on `𝟏_{r₃ ≥ 2}` in terms of `X₃ = 3^{r₃}`. -/
theorem indicator_r3_ge_2_le (r3 : ℕ) :
    (if 2 ≤ r3 then (1 : ℚ) else 0) ≤
      ((3 : ℚ) ^ r3 - 1) * ((3 : ℚ) ^ r3 - 3) / 48 := by
  have h := indicator_r_ge_2_le_gen (ℓ := 3) (by norm_num) r3
  convert h using 2
  norm_num

/-- Pointwise lower bound on `𝟏_{r₃ = 1}` in terms of `X₃ = 3^{r₃}`. -/
theorem indicator_r3_eq_1_ge (r3 : ℕ) :
    ((3 : ℚ) ^ r3 - 1) * (9 - (3 : ℚ) ^ r3) / 12 ≤
      (if r3 = 1 then (1 : ℚ) else 0) := by
  have h := indicator_r_eq_1_ge_gen (ℓ := 3) (by norm_num) r3
  convert h using 2 <;> norm_num

/-- Pointwise lower bound on the 15-indivisibility indicator `𝟏_{r₃ = 0 ∧ r₅ = 0}`. -/
theorem indicator_15_indiv_ge (r3 r5 : ℕ) :
    7 / 4 - (3 : ℚ) ^ r3 / 2 - (5 : ℚ) ^ r5 / 4 ≤
      (if r3 = 0 ∧ r5 = 0 then (1 : ℚ) else 0) := by
  let r : ℕ → ℕ := fun p => if p = 3 then r3 else r5
  have h := indicator_L_indiv_ge {3, 5} (by decide) r
  have hsum :
      1 - ∑ p ∈ ({3, 5} : Finset ℕ), (((p : ℚ) ^ r p - 1) / ((p : ℚ) - 1)) =
        7 / 4 - (3 : ℚ) ^ r3 / 2 - (5 : ℚ) ^ r5 / 4 := by
    simp [r, Finset.sum_pair (by decide : (3 : ℕ) ≠ 5)]
    ring
  have hcond : (∀ p ∈ ({3, 5} : Finset ℕ), r p = 0) ↔ r3 = 0 ∧ r5 = 0 := by
    simp [r]
  rw [hsum, if_congr hcond rfl rfl] at h
  exact h

/-- The quadratic surplus `(X₃ - 1)(X₃ - 3)` vanishes whenever `r₃ ≤ 1`. -/
theorem surplus_zero_of_le_one {r3 : ℕ} (h : r3 ≤ 1) :
    ((3 : ℚ) ^ r3 - 1) * ((3 : ℚ) ^ r3 - 3) = 0 := by
  match r3 with
  | 0 => norm_num
  | 1 => norm_num
  | n + 2 => omega

/-- Tail-transfer lower bound: whenever `3 < M` and `X₃ ≤ M`,
`(X₃ - 1)(X₃ - 3) ≤ (M - 1)(M - 3) * 𝟏_{r₃ ≥ 2}`. -/
theorem transfer_lower_bound (r3 : ℕ) (M : ℚ) (hM : 3 < M) (hX : (3 : ℚ) ^ r3 ≤ M) :
    ((3 : ℚ) ^ r3 - 1) * ((3 : ℚ) ^ r3 - 3) ≤
      (M - 1) * (M - 3) * (if 2 ≤ r3 then (1 : ℚ) else 0) := by
  match r3 with
  | 0 => norm_num
  | 1 => norm_num
  | n + 2 =>
    have hpow : (9 : ℚ) ≤ (3 : ℚ) ^ (n + 2) := by
      have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ n := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3)
      have h2 : (3 : ℚ) ^ (n + 2) = (3 : ℚ) ^ n * 9 := by
        rw [pow_add]
        norm_num
      linarith
    have hle : 2 ≤ n + 2 := Nat.le_add_left 2 n
    simp only [hle, ↓reduceIte, mul_one]
    nlinarith

/-! ### Uniform `ℓ×` Surplus Amplification and Exact Rational Bounds -/

/-- Uniform Malle surplus for all `ℓ ≠ 0` and all `u : ℕ`:
`malleMoment ℓ u 2 - (ℓ + 1) * malleMoment ℓ u 1 + ℓ = ℓ * (ℓ⁻¹)^(2*u)`. -/
theorem malle_surplus_gen {ℓ : ℚ} (hℓ : ℓ ≠ 0) (u : ℕ) :
    malleMoment ℓ u 2 - (ℓ + 1) * malleMoment ℓ u 1 + ℓ = ℓ * (ℓ⁻¹) ^ (2 * u) := by
  rw [malleMoment_eq_prod hℓ u 2, malleMoment_eq_prod hℓ u 1]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
             Nat.cast_one, zero_sub]
  rw [zpow_neg, zpow_natCast, zpow_sub₀ hℓ, zpow_one, zpow_natCast, div_eq_mul_inv,
      ← inv_pow, pow_mul ℓ⁻¹ 2 u]
  ring

/-- Uniform CLM surplus for all `ℓ ≠ 0` and all `u : ℕ`:
`clmMoment ℓ u 2 - (ℓ + 1) * clmMoment ℓ u 1 + ℓ = (ℓ⁻¹)^(2*u)`.
Together with `malle_surplus_gen`, this gives the uniform `ℓ×` surplus amplification. -/
theorem clm_surplus_gen {ℓ : ℚ} (hℓ : ℓ ≠ 0) (u : ℕ) :
    clmMoment ℓ u 2 - (ℓ + 1) * clmMoment ℓ u 1 + ℓ = (ℓ⁻¹) ^ (2 * u) := by
  have hm := malle_surplus_gen hℓ u
  have h1 : malleMoment ℓ u 1 = clmMoment ℓ u 1 := (first_moment_invariance ℓ u).2
  have h2 := second_moment_shift ℓ u
  rw [h1] at hm
  linarith

theorem var_no_mu3 : clmMoment 3 1 2 - (clmMoment 3 1 1) ^ 2 = 2 / 3 := by
  rw [clm_3_u1_k2, clm_3_u1_k1]; norm_num

theorem var_mu3 : malleMoment 3 1 2 - (malleMoment 3 1 1) ^ 2 = 8 / 9 := by
  rw [malle_3_u1_k2, malle_3_u1_k1]; norm_num

theorem surplus_no_mu3 : clmMoment 3 1 2 - 4 * clmMoment 3 1 1 + 3 = 1 / 9 := by
  have h := clm_surplus_gen (ℓ := 3) (by norm_num) 1
  norm_num at h
  exact h

theorem surplus_mu3 : malleMoment 3 1 2 - 4 * malleMoment 3 1 1 + 3 = 1 / 3 := by
  have h := malle_surplus_gen (ℓ := 3) (by norm_num) 1
  norm_num at h
  exact h

theorem r3_eq_0_upper_no_mu3 : (clmMoment 3 1 2 - 12 * clmMoment 3 1 1 + 27) / 16 = 121 / 144 := by
  rw [clm_3_u1_k2, clm_3_u1_k1]; norm_num

theorem r3_ge_1_lower_no_mu3 : 1 - (clmMoment 3 1 2 - 12 * clmMoment 3 1 1 + 27) / 16 = 23 / 144 := by
  rw [clm_3_u1_k2, clm_3_u1_k1]; norm_num

theorem r3_eq_1_lower_no_mu3 : (10 * clmMoment 3 1 1 - clmMoment 3 1 2 - 9) / 12 = 17 / 108 := by
  rw [clm_3_u1_k2, clm_3_u1_k1]; norm_num

theorem r3_ge_2_upper_no_mu3 : (clmMoment 3 1 2 - 4 * clmMoment 3 1 1 + 3) / 48 = 1 / 432 := by
  rw [clm_3_u1_k2, clm_3_u1_k1]; norm_num

theorem r3_eq_0_upper_mu3 : (malleMoment 3 1 2 - 12 * malleMoment 3 1 1 + 27) / 16 = 41 / 48 := by
  rw [malle_3_u1_k2, malle_3_u1_k1]; norm_num

theorem r3_ge_1_lower_mu3 : 1 - (malleMoment 3 1 2 - 12 * malleMoment 3 1 1 + 27) / 16 = 7 / 48 := by
  rw [malle_3_u1_k2, malle_3_u1_k1]; norm_num

theorem r3_eq_1_lower_mu3 : (10 * malleMoment 3 1 1 - malleMoment 3 1 2 - 9) / 12 = 5 / 36 := by
  rw [malle_3_u1_k2, malle_3_u1_k1]; norm_num

theorem r3_ge_2_upper_mu3 : (malleMoment 3 1 2 - 4 * malleMoment 3 1 1 + 3) / 48 = 1 / 144 := by
  rw [malle_3_u1_k2, malle_3_u1_k1]; norm_num

theorem indiv_15_lower : 7 / 4 - clmMoment 3 1 1 / 2 - clmMoment 5 1 1 / 4 = 47 / 60 := by
  rw [clm_3_u1_k1, clm_5_u1_k1]; norm_num

/-! ### Exact Sharpness Witness Identities -/

/-- Exact moment identities for the 3-point distribution supported on `{1, 3, R}`
with `R = 3^k` (`k ≥ 2`) and weights
- `ε_r = (E₂ - 7/3) / ((R - 1)(R - 3))` at `R`,
- `p₁ = 1/6 - ε_r (R - 1) / 2` at `3`,
- `p₀ = 1 - p₁ - ε_r` at `1`.
It sums to `1` and has exact first moment `4/3` and exact second moment `E₂`. -/
theorem sharpness_witness_moments {k : ℕ} (hk : 2 ≤ k) (E2 : ℚ) :
    let R : ℚ := (3 : ℚ) ^ k
    let ε : ℚ := (E2 - 7 / 3) / ((R - 1) * (R - 3))
    let p1 : ℚ := 1 / 6 - ε * (R - 1) / 2
    let p0 : ℚ := 1 - p1 - ε
    p0 + p1 + ε = 1 ∧
    p0 * 1 + p1 * 3 + ε * R = 4 / 3 ∧
    p0 * 1 + p1 * 9 + ε * R ^ 2 = E2 := by
  have hR : (9 : ℚ) ≤ (3 : ℚ) ^ k := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, pow_add]
    have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ m := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3)
    norm_num at *
    linarith
  have hR1 : (3 : ℚ) ^ k - 1 ≠ 0 := by linarith
  have hR3 : (3 : ℚ) ^ k - 3 ≠ 0 := by linarith
  refine ⟨by ring, by ring, ?_⟩
  field_simp [hR1, hR3]
  ring

/-- Non-negativity of the sharpness witness weights whenever
`7/3 ≤ E₂ ≤ 7/3 + (3^k - 3) / 3` (`k ≥ 2`). -/
theorem sharpness_witness_nonneg {k : ℕ} (hk : 2 ≤ k) {E2 : ℚ}
    (hlo : 7 / 3 ≤ E2) (hhi : E2 ≤ 7 / 3 + ((3 : ℚ) ^ k - 3) / 3) :
    let R : ℚ := (3 : ℚ) ^ k
    let ε : ℚ := (E2 - 7 / 3) / ((R - 1) * (R - 3))
    let p1 : ℚ := 1 / 6 - ε * (R - 1) / 2
    let p0 : ℚ := 1 - p1 - ε
    0 ≤ p0 ∧ 0 ≤ p1 ∧ 0 ≤ ε := by
  have hR : (9 : ℚ) ≤ (3 : ℚ) ^ k := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
    rw [hm, pow_add]
    have h1 : (1 : ℚ) ≤ (3 : ℚ) ^ m := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3)
    norm_num at *
    linarith
  have hR1 : 0 < (3 : ℚ) ^ k - 1 := by linarith
  have hR3 : 0 < (3 : ℚ) ^ k - 3 := by linarith
  have hden : 0 < ((3 : ℚ) ^ k - 1) * ((3 : ℚ) ^ k - 3) := mul_pos hR1 hR3
  have hε : 0 ≤ (E2 - 7 / 3) / (((3 : ℚ) ^ k - 1) * ((3 : ℚ) ^ k - 3)) :=
    div_nonneg (by linarith) hden.le
  have hp1_eq :
      (E2 - 7 / 3) / (((3 : ℚ) ^ k - 1) * ((3 : ℚ) ^ k - 3)) * ((3 : ℚ) ^ k - 1) / 2 =
        (E2 - 7 / 3) / (2 * ((3 : ℚ) ^ k - 3)) := by
    field_simp [hR1.ne', hR3.ne']
  refine ⟨?_, ?_, hε⟩
  · nlinarith
  · rw [hp1_eq]
    have hbound : (E2 - 7 / 3) / (2 * ((3 : ℚ) ^ k - 3)) ≤ 1 / 6 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

/-! ### Mirror-Collapse & Diagonal-Locus Formulation (Primary Non-Tautological Interface) -/

/-- **Non-tautological, `μ_ℓ`-blind conditional interface** for the second moment of
`|Cl(K/F)[ℓ]|` over quadratic extensions `K/F` with relative unit rank `u`.

Unlike the older `ImaginaryQuadraticSecondMomentInput` (which records `E_surj2` directly
via the Schur-multiplier cardinality), this structure takes:
1. the Datskovsky–Wright first moment `E1 = 1 + (ℓ⁻¹) ^ u` (identical for both values of `hasMu`),
2. a **single universal `μ_ℓ`-blind constant** `E_locus1 = ℓ` (no `hasMu` dependence),
3. the mirror-collapse diagonal locus `E_locus2 = if hasMu then (ℓ - 1) * (E1 - 1) else 0`,
4. the exact partition identity `ℓ ^ u * E2 - (ℓ ^ u + 1) * E1 + 1 = E_locus1 + E_locus2`,
   modeling `𝔼[(ℓ^r - 1)(ℓ^u ℓ^r - 1)] = 𝔼[Locus 1] + 𝔼[Locus 2]`. -/
structure UniversalNonDiagonalInput (ℓ : ℚ) (u : ℕ) (hasMu : Bool) where
  /-- First moment `𝔼[|Cl(K/F)[ℓ]|]`. -/
  E1 : ℚ
  /-- Datskovsky–Wright first moment (independent of `hasMu`). -/
  h_E1 : E1 = 1 + (ℓ⁻¹) ^ u
  /-- Second moment `𝔼[|Cl(K/F)[ℓ]|²]`. -/
  E2 : ℚ
  /-- Non-diagonal universal locus contribution. -/
  E_locus1 : ℚ
  /-- Universal `μ_ℓ`-blind hypothesis: `E_locus1 = ℓ`. -/
  h_locus1 : E_locus1 = ℓ
  /-- Mirror-collapse diagonal locus contribution. -/
  E_locus2 : ℚ
  /-- Exact mirror-collapse count: `(ℓ - 1) * (E1 - 1)` when `μ_ℓ ⊂ F`, and `0` otherwise. -/
  h_locus2 : E_locus2 = if hasMu then (ℓ - 1) * (E1 - 1) else 0
  /-- Exact partition identity `𝔼[(ℓ^r - 1)(ℓ^u ℓ^r - 1)] = 𝔼[Locus 1] + 𝔼[Locus 2]`. -/
  h_partition : ℓ ^ u * E2 - (ℓ ^ u + 1) * E1 + 1 = E_locus1 + E_locus2

/-- **Mirror-collapse second moment (`μ_ℓ ⊄ F`)**: for every `ℓ ≠ 0` and `u : ℕ`,
`UniversalNonDiagonalInput ℓ u false` implies `I.E2 = clmMoment ℓ u 2`. -/
theorem mirror_collapse_second_moment_no_mu {ℓ : ℚ} {u : ℕ} (hℓ : ℓ ≠ 0)
    (I : UniversalNonDiagonalInput ℓ u false) : I.E2 = clmMoment ℓ u 2 := by
  have hpart := I.h_partition
  rw [I.h_E1, I.h_locus1, I.h_locus2] at hpart
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpart
  have hsurp := clm_surplus_gen hℓ u
  have h1 : clmMoment ℓ u 1 = 1 + (ℓ⁻¹) ^ u := clmMoment_one ℓ u
  rw [h1] at hsurp
  have hpow : ℓ ^ u ≠ 0 := pow_ne_zero u hℓ
  have hprod : ℓ ^ u * (ℓ⁻¹) ^ u = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hℓ, one_pow]
  have hprod2 : ℓ ^ u * (ℓ⁻¹) ^ (2 * u) = (ℓ⁻¹) ^ u := by
    rw [two_mul, pow_add, ← mul_assoc, hprod, one_mul]
  apply mul_left_cancel₀ hpow
  calc
    ℓ ^ u * I.E2 = (ℓ ^ u + 1) * (1 + (ℓ⁻¹) ^ u) - 1 + ℓ := by linarith
    _ = ℓ ^ u + (ℓ + 1) * (ℓ ^ u * (ℓ⁻¹) ^ u) + (ℓ⁻¹) ^ u := by
        have h : (ℓ ^ u + 1) * (1 + (ℓ⁻¹) ^ u) = ℓ ^ u + ℓ ^ u * (ℓ⁻¹) ^ u + 1 + (ℓ⁻¹) ^ u := by
          ring
        rw [h, hprod]
        ring
    _ = ℓ ^ u * (1 + (ℓ + 1) * (ℓ⁻¹) ^ u + (ℓ⁻¹) ^ (2 * u)) := by
        rw [mul_add, mul_add, mul_one, mul_left_comm, hprod2]
    _ = ℓ ^ u * clmMoment ℓ u 2 := by
        congr 1
        linarith

/-- **Mirror-collapse second moment (`μ_ℓ ⊂ F`)**: for every `ℓ ≠ 0` and `u : ℕ`,
`UniversalNonDiagonalInput ℓ u true` implies `I.E2 = malleMoment ℓ u 2`. -/
theorem mirror_collapse_second_moment_mu {ℓ : ℚ} {u : ℕ} (hℓ : ℓ ≠ 0)
    (I : UniversalNonDiagonalInput ℓ u true) : I.E2 = malleMoment ℓ u 2 := by
  have hpart := I.h_partition
  rw [I.h_locus1, I.h_locus2, I.h_E1] at hpart
  simp only [↓reduceIte] at hpart
  have hsurp := malle_surplus_gen hℓ u
  have h1 : malleMoment ℓ u 1 = 1 + (ℓ⁻¹) ^ u :=
    (first_moment_invariance ℓ u).2.trans (clmMoment_one ℓ u)
  rw [h1] at hsurp
  have hpow : ℓ ^ u ≠ 0 := pow_ne_zero u hℓ
  have hprod : ℓ ^ u * (ℓ⁻¹) ^ u = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hℓ, one_pow]
  have hprod2 : ℓ ^ u * (ℓ⁻¹) ^ (2 * u) = (ℓ⁻¹) ^ u := by
    rw [two_mul, pow_add, ← mul_assoc, hprod, one_mul]
  apply mul_left_cancel₀ hpow
  calc
    ℓ ^ u * I.E2 = (ℓ ^ u + 1) * (1 + (ℓ⁻¹) ^ u) - 1 + ℓ + (ℓ - 1) * (1 + (ℓ⁻¹) ^ u - 1) := by
        linarith
    _ = ℓ ^ u + (ℓ + 1) * (ℓ ^ u * (ℓ⁻¹) ^ u) + ℓ * (ℓ⁻¹) ^ u := by
        have h : (ℓ ^ u + 1) * (1 + (ℓ⁻¹) ^ u) = ℓ ^ u + ℓ ^ u * (ℓ⁻¹) ^ u + 1 + (ℓ⁻¹) ^ u := by
          ring
        rw [h, hprod]
        ring
    _ = ℓ ^ u * (1 + (ℓ + 1) * (ℓ⁻¹) ^ u + ℓ * (ℓ⁻¹) ^ (2 * u)) := by
        rw [mul_add, mul_add, mul_one, mul_left_comm (ℓ ^ u) (ℓ + 1),
            mul_left_comm (ℓ ^ u) ℓ, hprod2]
    _ = ℓ ^ u * malleMoment ℓ u 2 := by
        congr 1
        linarith

/-- **Theorem A via mirror collapse** (`ℓ = 3, u = 1, μ₃ ⊄ F`):
`I.E_locus1 = 3`, `I.E_locus2 = 0`, yielding `I.E2 = 22 / 9`. -/
theorem theorem_A_via_mirror_collapse (I : UniversalNonDiagonalInput 3 1 false) :
    I.E2 = 22 / 9 := by
  have h := mirror_collapse_second_moment_no_mu (by norm_num : (3 : ℚ) ≠ 0) I
  exact h.trans clm_3_u1_k2

/-- **Theorem B via mirror collapse** (`ℓ = 3, u = 1, μ₃ ⊂ F`):
`I.E_locus1 = 3`, `I.E_locus2 = 2 / 3` (sum `3 + 2 / 3 = 11 / 3`), yielding `I.E2 = 8 / 3`. -/
theorem theorem_B_via_mirror_collapse (I : UniversalNonDiagonalInput 3 1 true) :
    I.E2 = 8 / 3 := by
  have h := mirror_collapse_second_moment_mu (by norm_num : (3 : ℚ) ≠ 0) I
  exact h.trans malle_3_u1_k2

/-! ### Conditional Assembly of Theorems A, B, and C (Legacy Schur-Multiplier Interface) -/

/-- **Conditional interface** for the second moment of `|Cl(K/F)[3]|` over quadratic
extensions `K/F` of a base field `F` with relative unit rank `u = 1`, parameterized
by `hasMu3` indicating whether `μ₃ ⊂ F`.

Retained for backward compatibility; `UniversalNonDiagonalInput` above is the primary
non-tautological formulation.

The analytic/counting inputs (`E_surj1`, `E_surj2`, `h_surj1`, `h_surj2`, `h_decomp`)
are **assumed**, not proved here. This structure checks that once the first surjection
moment is `1/3` and the second surjection moment is `|Hom(Λ²(𝔽₃²), μ₃)^G| / 9`
(using the unconditionally proved cardinalities `AltForm.card_mu_not_in_F` and
`AltForm.card_mu_in_F`), the decomposition yields the exact CLM/Malle second moment. -/
structure ImaginaryQuadraticSecondMomentInput (hasMu3 : Bool) where
  /-- Assumed average number of surjections `Cl(K/F) ↠ 𝔽₃`. -/
  E_surj1 : ℚ
  /-- Assumed average number of surjections `Cl(K/F) ↠ 𝔽₃²`. -/
  E_surj2 : ℚ
  /-- Assumed average second moment `𝔼[|Cl(K/F)[3]|²]`. -/
  E2 : ℚ
  /-- Assumed first surjection moment (Datskovsky–Wright 1988). -/
  h_surj1 : E_surj1 = 1 / 3
  /-- Assumed second surjection moment weighted by `|Hom(Λ²(𝔽₃²), μ₃)^G|`. -/
  h_surj2 : E_surj2 =
    (Fintype.card {B : AltForm 3 2 // AltForm.IsMuInvariant hasMu3 B} : ℚ) / 9
  /-- Assumed decomposition `|Cl(K/F)[3]|² = 1 + 4 · #Surj(Cl(K/F), 𝔽₃) + #Surj(Cl(K/F), 𝔽₃²)`. -/
  h_decomp : E2 = 1 + 4 * E_surj1 + E_surj2

/-- **Conditional interface** for the average `5`-torsion `𝔼[|Cl(K/F)[5]|]` over
quadratic extensions `K/F` with relative unit rank `u = 1`.

The analytic/counting inputs (`h_surj5`, `h_decomp`) are **assumed**, not proved here. -/
structure ImaginaryQuadraticFiveTorsionInput where
  /-- Assumed average number of surjections `Cl(K/F) ↠ 𝔽₅`. -/
  E_surj5 : ℚ
  /-- Assumed average first moment `𝔼[|Cl(K/F)[5]|]`. -/
  E1_5 : ℚ
  /-- Assumed first surjection moment at `ℓ = 5`. -/
  h_surj5 : E_surj5 = 1 / 5
  /-- Assumed decomposition `|Cl(K/F)[5]| = 1 + #Surj(Cl(K/F), 𝔽₅)`. -/
  h_decomp : E1_5 = 1 + E_surj5

/-- **Theorem A** (conditional assembly, `μ₃ ⊄ F`):
given `ImaginaryQuadraticSecondMomentInput false`, the second moment of `|Cl(K/F)[3]|`
equals `22 / 9 = clmMoment 3 1 2`. -/
theorem theorem_A_second_moment_no_mu3 (inp : ImaginaryQuadraticSecondMomentInput false) :
    inp.E2 = 22 / 9 ∧ inp.E2 = clmMoment 3 1 2 := by
  have hE2 : inp.E2 = 22 / 9 := by
    rw [inp.h_decomp, inp.h_surj1, inp.h_surj2,
        AltForm.card_mu_not_in_F (ℓ := 3) (by decide) 2]
    norm_num
  exact ⟨hE2, hE2.trans clm_3_u1_k2.symm⟩

/-- **Theorem B** (conditional assembly, `μ₃ ⊂ F`):
given `ImaginaryQuadraticSecondMomentInput true`, the second moment of `|Cl(K/F)[3]|`
equals `8 / 3 = malleMoment 3 1 2`. -/
theorem theorem_B_second_moment_mu3 (inp : ImaginaryQuadraticSecondMomentInput true) :
    inp.E2 = 8 / 3 ∧ inp.E2 = malleMoment 3 1 2 := by
  have hE2 : inp.E2 = 8 / 3 := by
    rw [inp.h_decomp, inp.h_surj1, inp.h_surj2,
        AltForm.card_mu_in_F (ℓ := 3) (by decide) 2]
    norm_num
  exact ⟨hE2, hE2.trans malle_3_u1_k2.symm⟩

/-- **Theorem C** (conditional assembly, `ℓ = 5`):
given `ImaginaryQuadraticFiveTorsionInput`, the average `5`-torsion `𝔼[|Cl(K/F)[5]|]`
equals `6 / 5 = clmMoment 5 1 1`. -/
theorem theorem_C_average_5_torsion (inp : ImaginaryQuadraticFiveTorsionInput) :
    inp.E1_5 = 6 / 5 ∧ inp.E1_5 = clmMoment 5 1 1 := by
  have hE1 : inp.E1_5 = 6 / 5 := by
    rw [inp.h_decomp, inp.h_surj5]
    norm_num
  exact ⟨hE1, hE1.trans clm_5_u1_k1.symm⟩

end CohenLenstraIQ
