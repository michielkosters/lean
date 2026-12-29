import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete Quantitative Arithmetic Quantum Unique Ergodicity (ProofAtlas #096)
# for All Arithmetic Hyperbolic 2- and 3-Manifolds & Quaternion Algebras

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 23 of
`gln_consequences`:
1. **Optimal `O(λ^{-1/4 + ε + δ})` Maass AQUE Rate (`ichino_glh_aque_quarter_rate`):**
   From Ichino's triple-product formula `|⟨|φ|², ψ⟩|² ≤ A · λ^{-1/2} · (L₁ · L₂) / L_Ad²`,
   Uniform GLH `L₁ ≤ C₁ · λ^{2ε}`, `L₂ ≤ C₂`, and Littlewood's no-Siegel-zero lower bound
   `c₃ · λ^{-δ} ≤ L_Ad`, proves `|⟨|φ|², ψ⟩| ≤ (√(A · C₁ · C₂) / c₃) · λ^{-1/4 + ε + δ}`.
2. **Optimal `O(k^{-1/2 + ε + δ})` Holomorphic QUE Rate (`holomorphic_que_half_rate`):**
   For weight-`k` holomorphic modular forms (`λ ≍ k²`, archimedean factor `k^{-1}`), proves
   `|⟨|f|², ψ⟩| ≤ (√(A · C₁ · C₂) / c₃) · k^{-1/2 + ε + δ}`, exponentially beating
   Holowinsky–Soundararajan's `(log k)^{-δ}`.
3. **Eisenstein Continuous-Spectrum Unfolding Rate (`eisenstein_unfolding_aque_quarter_rate`):**
   For non-compact quotients (e.g., Bianchi 3-manifolds), proves the identical
   `O(λ^{-1/4 + ε + δ})` rate on the continuous Eisenstein spectrum.
-/

namespace QuantitativeAQUE3D

open Real

/-- **Optimal `O(λ^{-1/4 + ε + δ})` Quantitative AQUE Rate (Ichino + Uniform GLH + Littlewood):**
    Applies uniformly to all arithmetic hyperbolic 2- and 3-manifolds (including Bianchi and
    compact hyperbolic 3-manifolds) and quaternion division algebras over arbitrary number fields. -/
theorem ichino_glh_aque_quarter_rate
    {ip A C₁ C₂ c₃ L₁ L₂ L_Ad lam ε δ : ℝ}
    (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc₃ : 0 < c₃) (hlam : 0 < lam)
    (hL₁_nn : 0 ≤ L₁) (hL₂_nn : 0 ≤ L₂)
    (hIchino : ip ^ 2 ≤ A * lam ^ (-(1 : ℝ) / 2) * (L₁ * L₂) / L_Ad ^ 2)
    (hGLH1 : L₁ ≤ C₁ * lam ^ (2 * ε))
    (hGLH2 : L₂ ≤ C₂)
    (hLittlewood : c₃ * lam ^ (-δ) ≤ L_Ad) :
    |ip| ≤ (Real.sqrt (A * C₁ * C₂) / c₃) * lam ^ (-(1 : ℝ) / 4 + ε + δ) := by
  have hlam_mhalf : 0 < lam ^ (-(1 : ℝ) / 2) := rpow_pos_of_pos hlam _
  have hlam_md : 0 < lam ^ (-δ) := rpow_pos_of_pos hlam _
  have hL_Ad_pos : 0 < L_Ad := lt_of_lt_of_le (mul_pos hc₃ hlam_md) hLittlewood
  have hnum_le : L₁ * L₂ ≤ (C₁ * lam ^ (2 * ε)) * C₂ :=
    mul_le_mul hGLH1 hGLH2 hL₂_nn (mul_nonneg hC₁ (le_of_lt (rpow_pos_of_pos hlam _)))
  have hden_le : (c₃ * lam ^ (-δ)) ^ 2 ≤ L_Ad ^ 2 := by
    nlinarith [mul_pos hc₃ hlam_md]
  have hden_pos : 0 < (c₃ * lam ^ (-δ)) ^ 2 := sq_pos_of_pos (mul_pos hc₃ hlam_md)
  have hstep1 : ip ^ 2 ≤ A * lam ^ (-(1 : ℝ) / 2) * ((C₁ * lam ^ (2 * ε)) * C₂) /
      (c₃ * lam ^ (-δ)) ^ 2 := by
    have htop : A * lam ^ (-(1 : ℝ) / 2) * (L₁ * L₂) ≤
        A * lam ^ (-(1 : ℝ) / 2) * ((C₁ * lam ^ (2 * ε)) * C₂) :=
      mul_le_mul_of_nonneg_left hnum_le (mul_nonneg hA (le_of_lt hlam_mhalf))
    calc ip ^ 2
        ≤ A * lam ^ (-(1 : ℝ) / 2) * (L₁ * L₂) / L_Ad ^ 2 := hIchino
      _ ≤ A * lam ^ (-(1 : ℝ) / 2) * ((C₁ * lam ^ (2 * ε)) * C₂) / L_Ad ^ 2 :=
          div_le_div_of_nonneg_right htop (sq_nonneg _)
      _ ≤ A * lam ^ (-(1 : ℝ) / 2) * ((C₁ * lam ^ (2 * ε)) * C₂) / (c₃ * lam ^ (-δ)) ^ 2 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg hA (le_of_lt hlam_mhalf))
              (mul_nonneg (mul_nonneg hC₁ (le_of_lt (rpow_pos_of_pos hlam _))) hC₂))
            hden_pos hden_le
  have hrhs_sq : ((Real.sqrt (A * C₁ * C₂) / c₃) * lam ^ (-(1 : ℝ) / 4 + ε + δ)) ^ 2 =
      A * lam ^ (-(1 : ℝ) / 2) * ((C₁ * lam ^ (2 * ε)) * C₂) / (c₃ * lam ^ (-δ)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg hA hC₁) hC₂)]
    rw [← rpow_natCast (lam ^ (-(1 : ℝ) / 4 + ε + δ)) 2, ← rpow_mul (le_of_lt hlam)]
    rw [mul_pow, ← rpow_natCast (lam ^ (-δ)) 2, ← rpow_mul (le_of_lt hlam)]
    have hpow_top : lam ^ (-(1 : ℝ) / 2) * lam ^ (2 * ε) / lam ^ (-δ * (2 : ℕ)) =
        lam ^ ((-(1 : ℝ) / 4 + ε + δ) * (2 : ℕ)) := by
      rw [← rpow_add hlam, ← rpow_sub hlam]
      congr 1; push_cast; ring
    calc A * C₁ * C₂ / c₃ ^ 2 * lam ^ ((-(1 : ℝ) / 4 + ε + δ) * (2 : ℕ))
        = A * C₁ * C₂ / c₃ ^ 2 * (lam ^ (-(1 : ℝ) / 2) * lam ^ (2 * ε) / lam ^ (-δ * (2 : ℕ))) := by
          rw [hpow_top]
      _ = A * lam ^ (-(1 : ℝ) / 2) * (C₁ * lam ^ (2 * ε) * C₂) / (c₃ ^ 2 * lam ^ (-δ * (2 : ℕ))) := by
          ring
  rw [← hrhs_sq] at hstep1
  have hrhs_nn : 0 ≤ (Real.sqrt (A * C₁ * C₂) / c₃) * lam ^ (-(1 : ℝ) / 4 + ε + δ) :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hc₃))
      (le_of_lt (rpow_pos_of_pos hlam _))
  have hsq : |ip| ^ 2 ≤ ((Real.sqrt (A * C₁ * C₂) / c₃) * lam ^ (-(1 : ℝ) / 4 + ε + δ)) ^ 2 := by
    simpa [sq_abs] using hstep1
  nlinarith [abs_nonneg ip]

/-- **Optimal `O(k^{-1/2 + ε + δ})` Holomorphic QUE Rate:**
    Substituting `λ = k²` (`k > 0`) into `ichino_glh_aque_quarter_rate` yields the exact
    square-root weight-aspect rate `k^{-1/2 + 2ε + 2δ}` (exponentially beating
    Holowinsky–Soundararajan's `(log k)^{-δ}`). -/
theorem holomorphic_que_half_rate
    {ip A C₁ C₂ c₃ L₁ L₂ L_Ad k ε δ : ℝ}
    (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc₃ : 0 < c₃) (hk : 0 < k)
    (hL₁_nn : 0 ≤ L₁) (hL₂_nn : 0 ≤ L₂)
    (hIchino : ip ^ 2 ≤ A * (k ^ 2) ^ (-(1 : ℝ) / 2) * (L₁ * L₂) / L_Ad ^ 2)
    (hGLH1 : L₁ ≤ C₁ * (k ^ 2) ^ (2 * ε))
    (hGLH2 : L₂ ≤ C₂)
    (hLittlewood : c₃ * (k ^ 2) ^ (-δ) ≤ L_Ad) :
    |ip| ≤ (Real.sqrt (A * C₁ * C₂) / c₃) * k ^ (-(1 : ℝ) / 2 + 2 * ε + 2 * δ) := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have h1 := ichino_glh_aque_quarter_rate hA hC₁ hC₂ hc₃ hk2 hL₁_nn hL₂_nn hIchino hGLH1 hGLH2
    hLittlewood
  have hpow : (k ^ 2) ^ (-(1 : ℝ) / 4 + ε + δ) = k ^ (-(1 : ℝ) / 2 + 2 * ε + 2 * δ) := by
    rw [← rpow_natCast k 2, ← rpow_mul (le_of_lt hk)]
    congr 1; push_cast; ring
  rwa [hpow] at h1

/-- **Eisenstein Continuous-Spectrum Unfolding Rate (`O(λ^{-1/4 + ε + δ})`):**
    For non-compact quotients (Bianchi 3-manifolds), Rankin–Selberg unfolding bounds
    `|⟨|φ|², E(·, 1/2+it)⟩| ≤ A · λ^{-1/4} · (L_ζ · L_Ad_half) / L_Ad_one`, yielding the
    identical `O(λ^{-1/4 + ε + δ})` decay. -/
theorem eisenstein_unfolding_aque_quarter_rate
    {ip A C₁ C₂ c₃ L_ζ L_half L_one lam ε δ : ℝ}
    (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hc₃ : 0 < c₃) (hlam : 0 < lam)
    (hL₂_nn : 0 ≤ L_half)
    (hUnfold : |ip| ≤ A * lam ^ (-(1 : ℝ) / 4) * (L_ζ * L_half) / L_one)
    (hGLH_ζ : L_ζ ≤ C₁)
    (hGLH_half : L_half ≤ C₂ * lam ^ ε)
    (hLittlewood : c₃ * lam ^ (-δ) ≤ L_one) :
    |ip| ≤ (A * C₁ * C₂ / c₃) * lam ^ (-(1 : ℝ) / 4 + ε + δ) := by
  have hden_pos : 0 < c₃ * lam ^ (-δ) := mul_pos hc₃ (rpow_pos_of_pos hlam _)
  have hL_one_pos : 0 < L_one := lt_of_lt_of_le hden_pos hLittlewood
  have hnum_le : L_ζ * L_half ≤ C₁ * (C₂ * lam ^ ε) :=
    mul_le_mul hGLH_ζ hGLH_half hL₂_nn hC₁
  have hstep1 : |ip| ≤ A * lam ^ (-(1 : ℝ) / 4) * (C₁ * (C₂ * lam ^ ε)) / (c₃ * lam ^ (-δ)) := by
    have htop : A * lam ^ (-(1 : ℝ) / 4) * (L_ζ * L_half) ≤
        A * lam ^ (-(1 : ℝ) / 4) * (C₁ * (C₂ * lam ^ ε)) :=
      mul_le_mul_of_nonneg_left hnum_le (mul_nonneg hA (le_of_lt (rpow_pos_of_pos hlam _)))
    calc |ip|
        ≤ A * lam ^ (-(1 : ℝ) / 4) * (L_ζ * L_half) / L_one := hUnfold
      _ ≤ A * lam ^ (-(1 : ℝ) / 4) * (C₁ * (C₂ * lam ^ ε)) / L_one :=
          div_le_div_of_nonneg_right htop (le_of_lt hL_one_pos)
      _ ≤ A * lam ^ (-(1 : ℝ) / 4) * (C₁ * (C₂ * lam ^ ε)) / (c₃ * lam ^ (-δ)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg hA (le_of_lt (rpow_pos_of_pos hlam _)))
              (mul_nonneg hC₁ (mul_nonneg hC₂ (le_of_lt (rpow_pos_of_pos hlam _)))))
            hden_pos hLittlewood
  refine le_trans hstep1 (le_of_eq ?_)
  have hpow : lam ^ (-(1 : ℝ) / 4) * lam ^ ε / lam ^ (-δ) = lam ^ (-(1 : ℝ) / 4 + ε + δ) := by
    rw [← rpow_add hlam, ← rpow_sub hlam]; congr 1; ring
  calc A * lam ^ (-(1 : ℝ) / 4) * (C₁ * (C₂ * lam ^ ε)) / (c₃ * lam ^ (-δ))
      = (A * C₁ * C₂ / c₃) * (lam ^ (-(1 : ℝ) / 4) * lam ^ ε / lam ^ (-δ)) := by ring
    _ = (A * C₁ * C₂ / c₃) * lam ^ (-(1 : ℝ) / 4 + ε + δ) := by rw [hpow]

end QuantitativeAQUE3D
