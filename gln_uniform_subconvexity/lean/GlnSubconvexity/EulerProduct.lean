import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Ramanujan Euler-Product Bounds on `Re(s) > 1`

This module formalizes the local-to-global Euler-product bounds for any degree-`d`
automorphic `L`-function satisfying the Generalized Ramanujan Conjecture (`TemperedFin`
in `constantterm/gln`, i.e., every local Satake parameter satisfies `‖α‖ ≤ 1`):

1. `neg_log_one_sub_le`: Elementary bound `-Real.log (1 - r) ≤ r / (1 - r)` for `0 ≤ r < 1`.
2. `euler_factor_denom_lower` & `euler_factor_upper_bound`: For `‖α‖ ≤ 1`, `q ≥ 2`, `s.re > 1`,
   `‖(1 - α * q ^ (-s))⁻¹‖ ≤ (1 - q ^ (-s.re))⁻¹`.
3. `log_one_add_inv_pos` & `ramanujan_bound_at_three_halves`: For `σ ≥ 3 / 2`, the degree-`d`
   tempered Euler-product bound `d * Real.log (1 + 1 / (σ - 1))` simplifies cleanly to
   `d * Real.log 3`.
-/

open Complex Real

namespace GlnSubconvexity

/-- Elementary inequality: for `0 ≤ r < 1`, `-Real.log (1 - r) ≤ r / (1 - r)`. -/
lemma neg_log_one_sub_le {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r < 1) :
    -Real.log (1 - r) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hinv : 0 < (1 - r)⁻¹ := inv_pos.mpr h1r
  have hlog : Real.log ((1 - r)⁻¹) ≤ (1 - r)⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  have heq : (1 - r)⁻¹ - 1 = r / (1 - r) := by
    field_simp
    ring
  linarith

/-- For `‖α‖ ≤ 1`, `q ≥ 2`, and `σ = s.re > 1`, the local Euler factor satisfies
`‖1 - α * (q : ℂ) ^ (-s)‖ ≥ 1 - (q : ℝ) ^ (-σ) > 0`. -/
lemma euler_factor_denom_lower {α s : ℂ} {q : ℝ}
    (hα : ‖α‖ ≤ 1) (hq : 2 ≤ q) (hσ : 1 < s.re) :
    0 < 1 - q ^ (-s.re) ∧ 1 - q ^ (-s.re) ≤ ‖1 - α * (q : ℂ) ^ (-s)‖ := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hq_pow_lt : q ^ (-s.re) < 1 := by
    rw [Real.rpow_neg hq_pos.le]
    have hgt : 1 < q ^ s.re := Real.one_lt_rpow hq1 (by linarith)
    exact inv_lt_one_of_one_lt₀ hgt
  have hnorm_q : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq_pos (-s)]
    simp
  have hmul : ‖α * (q : ℂ) ^ (-s)‖ ≤ q ^ (-s.re) := by
    rw [norm_mul, hnorm_q]
    calc ‖α‖ * q ^ (-s.re) ≤ 1 * q ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg hq_pos.le _)
      _ = q ^ (-s.re) := one_mul _
  refine ⟨sub_pos.mpr hq_pow_lt, ?_⟩
  have htri := norm_sub_norm_le (1 : ℂ) (α * (q : ℂ) ^ (-s))
  rw [norm_one] at htri
  linarith

/-- Local Ramanujan Euler-factor upper bound:
if `‖α‖ ≤ 1`, `q ≥ 2`, and `s.re > 1`, then `‖(1 - α * q ^ (-s))⁻¹‖ ≤ (1 - q ^ (-s.re))⁻¹`. -/
theorem euler_factor_upper_bound {α s : ℂ} {q : ℝ}
    (hα : ‖α‖ ≤ 1) (hq : 2 ≤ q) (hσ : 1 < s.re) :
    ‖(1 - α * (q : ℂ) ^ (-s))⁻¹‖ ≤ (1 - q ^ (-s.re))⁻¹ := by
  obtain ⟨hpos, hle⟩ := euler_factor_denom_lower hα hq hσ
  rw [norm_inv]
  exact inv_anti₀ hpos hle

/-- Elementary comparison for the degree-`d` tempered Euler product bound:
for `σ > 1`, `1 + 1 / (σ - 1) > 1` and `0 < Real.log (1 + 1 / (σ - 1))`. -/
lemma log_one_add_inv_pos {σ : ℝ} (hσ : 1 < σ) :
    0 < Real.log (1 + 1 / (σ - 1)) := by
  apply Real.log_pos
  have h : 0 < 1 / (σ - 1) := by positivity
  linarith

/-- At `σ ≥ 3 / 2`, the Ramanujan Euler-product upper bound simplifies cleanly to
`d * Real.log (1 + 1 / (σ - 1)) ≤ d * Real.log 3`. -/
theorem ramanujan_bound_at_three_halves {d : ℕ} {σ : ℝ} (hσ : 3 / 2 ≤ σ) :
    (d : ℝ) * Real.log (1 + 1 / (σ - 1)) ≤ (d : ℝ) * Real.log 3 := by
  have hσ1 : 1 < σ := by linarith
  have hsub : (1 / 2 : ℝ) ≤ σ - 1 := by linarith
  have hdiv : 1 / (σ - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog : Real.log (1 + 1 / (σ - 1)) ≤ Real.log 3 := by
    apply Real.log_le_log (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)

end GlnSubconvexity
