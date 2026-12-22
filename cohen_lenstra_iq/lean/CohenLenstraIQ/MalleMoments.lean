import Mathlib.Data.Rat.Init
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cohen–Lenstra–Martinet vs. Malle Moments

This file formalizes:
1. The Gaussian `q`-binomial coefficients `qBinom q k j` via the `q`-Pascal recurrence.
2. The Cohen–Lenstra–Martinet (CLM) moments `clmMoment ℓ u k` and the Malle moments
   `malleMoment ℓ u k` (incorporating the `ℓ^(j.choose 2)` Schur-multiplier / `μ_ℓ` factor).
3. The exact `q`-binomial product theorem `malleMoment_eq_prod`.
4. First-moment invariance (`k = 1`, Datskovsky–Wright 1988) and the exact positive
   second-moment shift (`k = 2`).
5. Exact rational evaluations at `ℓ = 3, 5` for small `u, k`.
-/

namespace CohenLenstraIQ

open Finset

/-- Gaussian `q`-binomial coefficient defined recursively via the `q`-Pascal identity:
`qBinom q (k+1) (j+1) = qBinom q k (j+1) + q^(k - j) * qBinom q k j`. -/
def qBinom (q : ℚ) : ℕ → ℕ → ℚ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, j + 1 => qBinom q k (j + 1) + q ^ (k - j) * qBinom q k j

@[simp]
theorem qBinom_zero_right (q : ℚ) (k : ℕ) : qBinom q k 0 = 1 := by
  cases k <;> rfl

@[simp]
theorem qBinom_zero_succ (q : ℚ) (j : ℕ) : qBinom q 0 (j + 1) = 0 := rfl

theorem qBinom_succ_succ (q : ℚ) (k j : ℕ) :
    qBinom q (k + 1) (j + 1) = qBinom q k (j + 1) + q ^ (k - j) * qBinom q k j := rfl

theorem qBinom_eq_zero_of_lt (q : ℚ) : ∀ {k j : ℕ}, k < j → qBinom q k j = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j + 1, h => by
    have hkj : k < j := Nat.lt_of_succ_lt_succ h
    rw [qBinom_succ_succ,
        qBinom_eq_zero_of_lt q (Nat.lt_trans hkj (Nat.lt_succ_self j)),
        qBinom_eq_zero_of_lt q hkj]
    ring

/-- The Cohen–Lenstra–Martinet `k`-th moment with unit rank `u` at prime `ℓ`:
`∑_{j=0}^k [k choose j]_ℓ * ℓ^(-u*j)`. -/
def clmMoment (ℓ : ℚ) (u k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), qBinom ℓ k j * (ℓ⁻¹) ^ (u * j)

/-- The Malle `k`-th moment (when `μ_ℓ ⊂ F`) with unit rank `u` at prime `ℓ`:
`∑_{j=0}^k [k choose j]_ℓ * ℓ^(j choose 2) * ℓ^(-u*j)`. -/
def malleMoment (ℓ : ℚ) (u k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), qBinom ℓ k j * ℓ ^ (j.choose 2) * (ℓ⁻¹) ^ (u * j)

/-- General `q`-binomial theorem:
`∑_{j=0}^k [k choose j]_q * q^(j choose 2) * x^j = ∏_{j=0}^{k-1} (1 + q^j * x)`. -/
theorem qBinom_prod_eq (q x : ℚ) :
    ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1), qBinom q k j * q ^ (j.choose 2) * x ^ j) =
        ∏ j ∈ Finset.range k, (1 + q ^ j * x)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, ← qBinom_prod_eq q x k]
    rw [Finset.sum_range_succ']
    simp only [qBinom_zero_right, Nat.choose_zero_succ, pow_zero, mul_one,
               qBinom_succ_succ]
    have hsplit :
        (∑ j ∈ Finset.range (k + 1),
            (qBinom q k (j + 1) + q ^ (k - j) * qBinom q k j) *
              q ^ ((j + 1).choose 2) * x ^ (j + 1)) =
        (∑ j ∈ Finset.range (k + 1),
            qBinom q k (j + 1) * q ^ ((j + 1).choose 2) * x ^ (j + 1)) +
        (∑ j ∈ Finset.range (k + 1),
            q ^ (k - j) * qBinom q k j * q ^ ((j + 1).choose 2) * x ^ (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit]
    have hfirst :
        (∑ j ∈ Finset.range (k + 1),
            qBinom q k (j + 1) * q ^ ((j + 1).choose 2) * x ^ (j + 1)) + 1 =
        ∑ j ∈ Finset.range (k + 1), qBinom q k j * q ^ (j.choose 2) * x ^ j := by
      have hrhs :
          ∑ j ∈ Finset.range (k + 1), qBinom q k j * q ^ (j.choose 2) * x ^ j =
          (∑ j ∈ Finset.range k,
              qBinom q k (j + 1) * q ^ ((j + 1).choose 2) * x ^ (j + 1)) + 1 := by
        rw [Finset.sum_range_succ']
        simp
      rw [hrhs, Finset.sum_range_succ]
      rw [qBinom_eq_zero_of_lt q (Nat.lt_succ_self k)]
      ring
    have hsecond :
        (∑ j ∈ Finset.range (k + 1),
            q ^ (k - j) * qBinom q k j * q ^ ((j + 1).choose 2) * x ^ (j + 1)) =
        (q ^ k * x) *
          ∑ j ∈ Finset.range (k + 1), qBinom q k j * q ^ (j.choose 2) * x ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hchoose : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hexp : (k - j) + (j + 1).choose 2 = k + j.choose 2 := by
        omega
      calc
        q ^ (k - j) * qBinom q k j * q ^ ((j + 1).choose 2) * x ^ (j + 1)
            = qBinom q k j * (q ^ (k - j) * q ^ ((j + 1).choose 2)) * (x * x ^ j) := by
              rw [pow_succ']
              ring
        _ = qBinom q k j * q ^ ((k - j) + (j + 1).choose 2) * (x * x ^ j) := by
              rw [← pow_add]
        _ = qBinom q k j * q ^ (k + j.choose 2) * (x * x ^ j) := by
              rw [hexp]
        _ = qBinom q k j * (q ^ k * q ^ (j.choose 2)) * (x * x ^ j) := by
              rw [pow_add]
        _ = (q ^ k * x) * (qBinom q k j * q ^ (j.choose 2) * x ^ j) := by
              ring
    rw [hsecond]
    linarith [hfirst]

/-- The exact Malle moment product theorem for all `ℓ ≠ 0` and all `u k : ℕ`:
`malleMoment ℓ u k = ∏_{j=0}^{k-1} (1 + ℓ^(j - u))`. -/
theorem malleMoment_eq_prod {ℓ : ℚ} (hℓ : ℓ ≠ 0) (u k : ℕ) :
    malleMoment ℓ u k = ∏ j ∈ Finset.range k, (1 + ℓ ^ ((j : ℤ) - u)) := by
  have h1 :
      malleMoment ℓ u k =
        ∑ j ∈ Finset.range (k + 1), qBinom ℓ k j * ℓ ^ (j.choose 2) * ((ℓ⁻¹) ^ u) ^ j := by
    unfold malleMoment
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
  rw [h1, qBinom_prod_eq ℓ ((ℓ⁻¹) ^ u) k]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_sub₀ hℓ, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow]

/-- First-moment formula for CLM: `clmMoment ℓ u 1 = 1 + (ℓ⁻¹)^u`. -/
theorem clmMoment_one (ℓ : ℚ) (u : ℕ) : clmMoment ℓ u 1 = 1 + (ℓ⁻¹) ^ u := by
  unfold clmMoment
  simp [Finset.sum_range_succ, qBinom]

/-- First-moment invariance (Datskovsky–Wright 1988): the `μ_ℓ` factor is invisible at `k = 1`. -/
theorem first_moment_invariance (ℓ : ℚ) (u : ℕ) :
    clmMoment ℓ u 1 = 1 + (ℓ⁻¹) ^ u ∧ malleMoment ℓ u 1 = clmMoment ℓ u 1 := by
  constructor
  · exact clmMoment_one ℓ u
  · unfold malleMoment clmMoment
    simp [Finset.sum_range_succ, qBinom]

/-- Exact second-moment shift: `malleMoment ℓ u 2 - clmMoment ℓ u 2 = (ℓ - 1) * (ℓ⁻¹)^(2*u)`. -/
theorem second_moment_shift (ℓ : ℚ) (u : ℕ) :
    malleMoment ℓ u 2 - clmMoment ℓ u 2 = (ℓ - 1) * (ℓ⁻¹) ^ (2 * u) := by
  unfold malleMoment clmMoment
  simp [Finset.sum_range_succ, qBinom, show u * 2 = 2 * u by ring]
  ring

/-! ### Exact rational evaluations -/

theorem clm_3_u1_k1 : clmMoment 3 1 1 = 4 / 3 := by
  unfold clmMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem malle_3_u1_k1 : malleMoment 3 1 1 = 4 / 3 := by
  unfold malleMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem clm_3_u1_k2 : clmMoment 3 1 2 = 22 / 9 := by
  unfold clmMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem malle_3_u1_k2 : malleMoment 3 1 2 = 8 / 3 := by
  unfold malleMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem clm_3_u0_k2 : clmMoment 3 0 2 = 6 := by
  unfold clmMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem malle_3_u0_k2 : malleMoment 3 0 2 = 8 := by
  unfold malleMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem clm_5_u1_k1 : clmMoment 5 1 1 = 6 / 5 := by
  unfold clmMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem malle_3_u1_k3 : malleMoment 3 1 3 = 32 / 3 := by
  unfold malleMoment
  norm_num [Finset.sum_range_succ, qBinom]

theorem clm_3_u1_k3 : clmMoment 3 1 3 = 184 / 27 := by
  unfold clmMoment
  norm_num [Finset.sum_range_succ, qBinom]

end CohenLenstraIQ
