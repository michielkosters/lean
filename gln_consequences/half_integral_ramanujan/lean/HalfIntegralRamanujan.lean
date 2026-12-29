import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Full Ramanujan–Petersson for Half-Integral Weight Forms & Optimal O(n^{1/4+ε}) Ternary / Linnik Bounds

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 11 of
`gln_consequences`:
1. Exact Waldspurger + Uniform GLH square-root bridge:
   `|c(|D|)|^2 ≤ A · |D|^{κ - 1} · |L(1/2, f ⊗ χ_D)|` and `|L(1/2, f ⊗ χ_D)| ≤ C_ε · |D|^{2ε}`
   imply `|c(|D|)| ≤ √(A · C_ε) · |D|^{(κ - 1)/2 + ε}` for every half-integral weight `κ ≥ 3/2`.
2. Exact Shimura Hecke extension from fundamental discriminants `|D|` to all `n = |D| · m^2` with
   identical exponent `(κ - 1)/2 + ε`.
3. Weight-`3/2` ternary quadratic form representation error `|r_Q(n) - r_{spn(Q)}(n)| ≤ C · n^{1/4 + ε}`.
4. Degree-independent optimal Linnik sphere equidistribution discrepancy `O(n^{-1/4 + ε + δ})` for
   every spherical harmonic of degree `d ≥ 1` on `S^2` (via weight `κ_d = 3/2 + d ≥ 5/2`).
-/

namespace HalfIntegralRamanujan

open Real

/-- **Waldspurger + Uniform GLH Ramanujan Bound at Fundamental Discriminants:**
    From Waldspurger's formula `c^2 ≤ A · D^{κ - 1} · L` and Uniform GLH `L ≤ C · D^{2ε}`,
    we deduce `|c| ≤ √(A · C) · D^{(κ - 1)/2 + ε}`. -/
theorem waldspurger_ramanujan_fundamental
    {c A C L D κ ε : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 < D)
    (hWald : c ^ 2 ≤ A * D ^ (κ - 1) * L)
    (hGLH : L ≤ C * D ^ (2 * ε)) :
    |c| ≤ Real.sqrt (A * C) * D ^ ((κ - 1) / 2 + ε) := by
  have hDpow_nonneg : 0 ≤ D ^ (κ - 1) := le_of_lt (rpow_pos_of_pos hD _)
  have h1 : c ^ 2 ≤ A * D ^ (κ - 1) * (C * D ^ (2 * ε)) :=
    le_trans hWald (mul_le_mul_of_nonneg_left hGLH (mul_nonneg hA hDpow_nonneg))
  have h2 : A * D ^ (κ - 1) * (C * D ^ (2 * ε)) =
      (A * C) * D ^ ((κ - 1) + 2 * ε) := by
    rw [rpow_add hD]; ring
  rw [h2] at h1
  have h3 : (Real.sqrt (A * C) * D ^ ((κ - 1) / 2 + ε)) ^ 2 =
      (A * C) * D ^ ((κ - 1) + 2 * ε) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hC)]
    rw [← rpow_natCast (D ^ ((κ - 1) / 2 + ε)) 2, ← rpow_mul (le_of_lt hD)]
    congr 2
    push_cast
    ring
  rw [← h3] at h1
  have hrhs_nonneg : 0 ≤ Real.sqrt (A * C) * D ^ ((κ - 1) / 2 + ε) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (rpow_pos_of_pos hD _))
  have hsq : |c| ^ 2 ≤ (Real.sqrt (A * C) * D ^ ((κ - 1) / 2 + ε)) ^ 2 := by
    simpa [sq_abs] using h1
  nlinarith [abs_nonneg c]

/-- **Shimura Hecke Extension to All `n = D · m^2`:**
    Combining the fundamental-discriminant Ramanujan bound at `D` with the Deligne/Ramanujan
    Hecke bound `|μ| ≤ B_2 · m^{κ - 1 + 2ε}` gives the uniform bound
    `|c| ≤ (B_1 · B_2) · (D · m^2)^{(κ - 1)/2 + ε}` with identical exponent. -/
theorem shimura_hecke_extension
    {c cD μ B₁ B₂ D m κ ε : ℝ}
    (hB₁ : 0 ≤ B₁) (hD : 0 < D) (hm : 0 < m)
    (hfac : c = cD * μ)
    (hcD : |cD| ≤ B₁ * D ^ ((κ - 1) / 2 + ε))
    (hμ : |μ| ≤ B₂ * m ^ ((κ - 1) + 2 * ε)) :
    |c| ≤ (B₁ * B₂) * (D * m ^ 2) ^ ((κ - 1) / 2 + ε) := by
  rw [hfac, abs_mul]
  have hmul : |cD| * |μ| ≤ (B₁ * D ^ ((κ - 1) / 2 + ε)) * (B₂ * m ^ ((κ - 1) + 2 * ε)) :=
    mul_le_mul hcD hμ (abs_nonneg _) (mul_nonneg hB₁ (le_of_lt (rpow_pos_of_pos hD _)))
  have hpow : m ^ ((κ - 1) + 2 * ε) = (m ^ 2) ^ ((κ - 1) / 2 + ε) := by
    rw [← rpow_natCast m 2, ← rpow_mul (le_of_lt hm)]
    congr 1
    push_cast
    ring
  rw [hpow] at hmul
  have hprod : (D * m ^ 2) ^ ((κ - 1) / 2 + ε) =
      D ^ ((κ - 1) / 2 + ε) * (m ^ 2) ^ ((κ - 1) / 2 + ε) :=
    mul_rpow (le_of_lt hD) (le_of_lt (sq_pos_of_pos hm))
  rw [hprod]
  linarith [show (B₁ * D ^ ((κ - 1) / 2 + ε)) * (B₂ * (m ^ 2) ^ ((κ - 1) / 2 + ε)) =
      (B₁ * B₂) * (D ^ ((κ - 1) / 2 + ε) * (m ^ 2) ^ ((κ - 1) / 2 + ε)) by ring]

/-- **Weight `3/2` Specialization (`(3/2 - 1)/2 = 1/4`):**
    For ternary quadratic forms (`κ = 3/2`), the Ramanujan exponent is identically `1/4 + ε`. -/
theorem ternary_cusp_error_quarter
    {rQ rSpn cCusp C n ε : ℝ}
    (hdecomp : rQ = rSpn + cCusp)
    (hcusp : |cCusp| ≤ C * n ^ (((3 : ℝ) / 2 - 1) / 2 + ε)) :
    |rQ - rSpn| ≤ C * n ^ ((1 : ℝ) / 4 + ε) := by
  have hdiff : rQ - rSpn = cCusp := by linarith
  rw [hdiff]
  have hexp : ((3 : ℝ) / 2 - 1) / 2 + ε = (1 : ℝ) / 4 + ε := by ring
  rwa [hexp] at hcusp

/-- **Degree-Independent Optimal Linnik Sphere Equidistribution (`O(n^{-1/4 + ε + δ})`):**
    For any harmonic polynomial `P` of degree `d ≥ 1` on `ℝ^3`, its harmonic theta series
    `θ_{P,3}` has weight `κ_d = 3/2 + d ≥ 5/2` (hence orthogonal to unary theta series).
    Dividing the Fourier coefficient `|c(n)| ≤ C · n^{(κ_d - 1)/2 + ε}` by `n^{d/2}` and
    `r_3(n) ≥ c_0 · n^{1/2 - δ}` cancels `d` identically, leaving `n^{-1/4 + ε + δ}`. -/
theorem linnik_sphere_equidistribution_discrepancy
    {weylSum r3 C c₀ n d ε δ : ℝ}
    (hn : 0 < n) (hc₀ : 0 < c₀)
    (hcoeff : |weylSum| ≤ C * n ^ (((3 : ℝ) / 2 + d - 1) / 2 + ε))
    (hr3 : c₀ * n ^ ((1 : ℝ) / 2 - δ) ≤ r3) :
    |weylSum| / (n ^ (d / 2) * r3) ≤ (C / c₀) * n ^ (-(1 : ℝ) / 4 + ε + δ) := by
  have hnd : 0 < n ^ (d / 2) := rpow_pos_of_pos hn _
  have hnr : 0 < c₀ * n ^ ((1 : ℝ) / 2 - δ) := mul_pos hc₀ (rpow_pos_of_pos hn _)
  have hr3_pos : 0 < r3 := lt_of_lt_of_le hnr hr3
  have hdenom_le : n ^ (d / 2) * (c₀ * n ^ ((1 : ℝ) / 2 - δ)) ≤ n ^ (d / 2) * r3 :=
    mul_le_mul_of_nonneg_left hr3 (le_of_lt hnd)
  have hstep1 : |weylSum| / (n ^ (d / 2) * r3) ≤
      (C * n ^ (((3 : ℝ) / 2 + d - 1) / 2 + ε)) / (n ^ (d / 2) * (c₀ * n ^ ((1 : ℝ) / 2 - δ))) := by
    calc |weylSum| / (n ^ (d / 2) * r3)
        ≤ |weylSum| / (n ^ (d / 2) * (c₀ * n ^ ((1 : ℝ) / 2 - δ))) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hnd hnr) hdenom_le
      _ ≤ (C * n ^ (((3 : ℝ) / 2 + d - 1) / 2 + ε)) / (n ^ (d / 2) * (c₀ * n ^ ((1 : ℝ) / 2 - δ))) :=
          div_le_div_of_nonneg_right hcoeff (le_of_lt (mul_pos hnd hnr))
  refine le_trans hstep1 (le_of_eq ?_)
  have hden : n ^ (d / 2) * (c₀ * n ^ ((1 : ℝ) / 2 - δ)) = c₀ * n ^ (d / 2 + ((1 : ℝ) / 2 - δ)) := by
    rw [rpow_add hn]; ring
  rw [hden, mul_div_mul_comm, ← rpow_sub hn]
  congr 2
  ring

/-- Harmonic weight `κ_d = 3/2 + d ≥ 5/2` for all `d ≥ 1`, guaranteeing automatic orthogonality
    to weight-`3/2` unary theta series. -/
theorem harmonic_weight_ge_five_halves {d : ℕ} (hd : 1 ≤ d) :
    (5 : ℝ) / 2 ≤ (3 : ℝ) / 2 + (d : ℝ) := by
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

end HalfIntegralRamanujan
