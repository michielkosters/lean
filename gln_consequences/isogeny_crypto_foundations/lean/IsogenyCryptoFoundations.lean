import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post-Quantum Isogeny Cryptography from `constantterm/gln`:
# Optimal O(D^{1/4+ε}) Gross-Lattice Orientation Thresholds & Certified Mixing Bounds

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 20 of
`gln_consequences`:
1. **Gross Ternary Lattice Orientation Existence (`gross_lattice_orientation_exists`):**
   Given the spinor-genus main-term lower bound `c₀ · D^{1/2 - δ} ≤ r_spn(D)` and the optimal
   half-integral Ramanujan cusp bound `|c_cusp(D)| ≤ C · D^{1/4 + ε}` (Sub-paper 11, from
   `constantterm/gln` GL₂ GRH + Waldspurger), proves `0 < r_{𝒪⁰}(D)` (existence of a
   `ℤ[√(-D)]`-orientation on a supersingular elliptic curve `E/𝔽_{p²}`) whenever
   `C / c₀ < D^{1/4 - ε - δ}`.
2. **Parametric `p`-Aspect Orientation Threshold (`parametric_orientation_threshold`):**
   Explicitly inverts the exponent for any parametric `p`-dependence `c₀ · p^{-α}` and
   `C · p^β`: `D > ((C / c₀) · p^{α + β})^{1 / (1/4 - ε - δ)} → 0 < r_{𝒪⁰}(D)`.
3. **CSIDH Expander Mixing-Time Bound (`csidh_mixing_step_bound`):**
   For a `k`-regular Cayley expander on `Cl(𝒪)` of size `h` with spectral ratio `λ ∈ (0, 1)`,
   proves that the total-variation distance bound `(1/2) · √h · λ^t` drops below `η > 0` once
   `t ≥ log(√h / (2 η)) / log(1 / λ)`.
-/

namespace IsogenyCryptoFoundations

open Real

/-- **Gross Ternary Lattice Orientation Existence (`r_{𝒪⁰}(D) > 0`):**
    If `rQ = rSpn + cCusp`, `c₀ · D^{1/2 - δ} ≤ rSpn`, `|cCusp| ≤ C · D^{1/4 + ε}`, and
    `C / c₀ < D^{1/4 - ε - δ}`, then `0 < rQ` (so `E/𝔽_{p²}` admits a `ℤ[√(-D)]`-orientation). -/
theorem gross_lattice_orientation_exists
    {rQ rSpn cCusp c₀ C D ε δ : ℝ}
    (hc₀ : 0 < c₀) (hD : 0 < D)
    (hdecomp : rQ = rSpn + cCusp)
    (hmain : c₀ * D ^ ((1 : ℝ) / 2 - δ) ≤ rSpn)
    (hcusp : |cCusp| ≤ C * D ^ ((1 : ℝ) / 4 + ε))
    (hthresh : C / c₀ < D ^ ((1 : ℝ) / 4 - ε - δ)) :
    0 < rQ := by
  have hC_lt : C < c₀ * D ^ ((1 : ℝ) / 4 - ε - δ) := by
    have := (div_lt_iff₀ hc₀).mp hthresh; linarith
  have hDpow_pos : 0 < D ^ ((1 : ℝ) / 4 + ε) := rpow_pos_of_pos hD _
  have hcusp_lt : C * D ^ ((1 : ℝ) / 4 + ε) < c₀ * D ^ ((1 : ℝ) / 2 - δ) := by
    calc C * D ^ ((1 : ℝ) / 4 + ε)
        < (c₀ * D ^ ((1 : ℝ) / 4 - ε - δ)) * D ^ ((1 : ℝ) / 4 + ε) :=
          mul_lt_mul_of_pos_right hC_lt hDpow_pos
      _ = c₀ * (D ^ ((1 : ℝ) / 4 - ε - δ) * D ^ ((1 : ℝ) / 4 + ε)) := by ring
      _ = c₀ * D ^ (((1 : ℝ) / 4 - ε - δ) + ((1 : ℝ) / 4 + ε)) := by rw [← rpow_add hD]
      _ = c₀ * D ^ ((1 : ℝ) / 2 - δ) := by congr 2; ring
  have hneg : -cCusp ≤ |cCusp| := neg_le_abs cCusp
  linarith

/-- **Parametric `p`-Aspect Orientation Threshold:**
    For any `p > 0`, `α, β : ℝ`, and `ε + δ < 1/4`, if
    `D > ((C / c₀) · p^{α + β})^{1 / (1/4 - ε - δ)}`, then
    `c₀ · p^{-α} · D^{1/2 - δ} > C · p^β · D^{1/4 + ε}` and hence `0 < rQ`. -/
theorem parametric_orientation_threshold
    {rQ rSpn cCusp c₀ C p D α β ε δ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hp : 0 < p) (hD : 0 < D)
    (hgap : 0 < (1 : ℝ) / 4 - ε - δ)
    (hdecomp : rQ = rSpn + cCusp)
    (hmain : (c₀ * p ^ (-α)) * D ^ ((1 : ℝ) / 2 - δ) ≤ rSpn)
    (hcusp : |cCusp| ≤ (C * p ^ β) * D ^ ((1 : ℝ) / 4 + ε))
    (hDbig : ((C / c₀) * p ^ (α + β)) ^ (((1 : ℝ) / 4 - ε - δ)⁻¹) < D) :
    0 < rQ := by
  have hbase_pos : 0 < (C / c₀) * p ^ (α + β) :=
    mul_pos (div_pos hC hc₀) (rpow_pos_of_pos hp _)
  have hpow_lt : (C / c₀) * p ^ (α + β) < D ^ ((1 : ℝ) / 4 - ε - δ) := by
    have h1 := rpow_lt_rpow (le_of_lt (rpow_pos_of_pos hbase_pos _)) hDbig hgap
    rw [← rpow_mul (le_of_lt hbase_pos), inv_mul_cancel₀ (ne_of_gt hgap), rpow_one] at h1
    exact h1
  have hc₀' : 0 < c₀ * p ^ (-α) := mul_pos hc₀ (rpow_pos_of_pos hp _)
  have hratio : (C * p ^ β) / (c₀ * p ^ (-α)) = (C / c₀) * p ^ (α + β) := by
    rw [mul_div_mul_comm, ← rpow_sub hp]
    congr 2
    ring
  rw [← hratio] at hpow_lt
  exact gross_lattice_orientation_exists hc₀' hD hdecomp hmain hcusp hpow_lt

/-- **CSIDH Expander Mixing-Time Bound:**
    If `0 < λ < 1`, `0 < sqH` (`sqH = √|Cl(𝒪)|`), `0 < η`, and `t` satisfies
    `t ≥ log(sqH / (2 * η)) / log(1 / λ)`, then `(1 / 2) * sqH * λ ^ t ≤ η`. -/
theorem csidh_mixing_step_bound
    {lam sqH η t : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hsqH : 0 < sqH) (hη : 0 < η)
    (ht : Real.log (sqH / (2 * η)) / Real.log (1 / lam) ≤ t) :
    (1 / 2) * sqH * lam ^ t ≤ η := by
  have hinv_gt : 1 < 1 / lam := (one_lt_div hlam0).mpr hlam1
  have hlog_pos : 0 < Real.log (1 / lam) := Real.log_pos hinv_gt
  have hmul : Real.log (sqH / (2 * η)) ≤ t * Real.log (1 / lam) :=
    (div_le_iff₀ hlog_pos).mp ht
  have hlog_lam : Real.log (1 / lam) = -Real.log lam := by
    rw [Real.log_div one_ne_zero (ne_of_gt hlam0), Real.log_one, zero_sub]
  rw [hlog_lam] at hmul
  have hpow_le : lam ^ t ≤ 2 * η / sqH := by
    rw [Real.rpow_def_of_pos hlam0]
    have hexp_le : Real.exp (Real.log lam * t) ≤ Real.exp (-Real.log (sqH / (2 * η))) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hrhs : Real.exp (-Real.log (sqH / (2 * η))) = 2 * η / sqH := by
      rw [Real.exp_neg, Real.exp_log (div_pos hsqH (by linarith)), inv_div]
    rwa [hrhs] at hexp_le
  have h1 : (1 / 2) * sqH * lam ^ t ≤ (1 / 2) * sqH * (2 * η / sqH) :=
    mul_le_mul_of_nonneg_left hpow_le (by linarith)
  have h2 : (1 / 2) * sqH * (2 * η / sqH) = η := by
    field_simp
  linarith

end IsogenyCryptoFoundations
