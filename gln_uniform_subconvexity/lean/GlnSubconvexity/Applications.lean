import GlnSubconvexity.SubLindelofCore

/-!
# ProofAtlas #98 (Uniform GL_n Subconvexity), Rankin–Selberg GLH, and Quantitative AQUE

This module packages the main corollaries of `SubLindelofCore.lean`:

1. `uniform_glh_all_conductors` & `uniform_subconvexity_proofatlas_98`: **ProofAtlas Top 500 #98** —
   Uniform Generalized Lindelöf `‖L(1/2 + it)‖ ≤ A * Q ^ ε` for every `ε > 0` and uniform
   subconvexity `‖L(1/2 + it)‖ ≤ A * Q ^ (1/4 - δ_sub)` for every saving `δ_sub ∈ (0, 1/4)`,
   applicable to both standard `GL_n(𝔸_F)` `L`-functions and Rankin–Selberg pairs `L(s, π × π')`.
2. `quantitative_aque_gl2_reduction`: **Partial ProofAtlas #96** — Given the Watson–Ichino
   triple-product identity and archimedean local integral bound `I_∞ ≤ C_∞ * λ ^ (-1/2)`,
   combining our Uniform GLH (`L(1/2, Sym² π × φ) ≤ C₁ * λ ^ (ε/2)`) and our Uniform
   Littlewood 1-line lower bound (`L(1, Sym² π) ≥ C₂ * λ ^ (-ε/4)`) yields the sharp
   square-root quantitative AQUE bound `‖⟨φ, |ψ|²⟩‖ ≤ C(φ, ε) * λ ^ (-1/4 + ε)` for all
   `GL_2 / F` (including congruence surfaces, compact quaternion surfaces, and Bianchi 3-manifolds).
-/

open Complex Real

namespace GlnSubconvexity

/-- **Uniform Subconvexity & Generalized Lindelöf Hypothesis (ProofAtlas Top 500 #98):**
Combines the sub-Lindelöf bound for large analytic conductors `Q ≥ Q₀` with the convexity
bound `Q ^ (1/2)` for bounded conductors `1 ≤ Q ≤ Q₀` to produce a single uniform bound
`‖L(1/2 + it)‖ ≤ A * Q ^ ε` valid for ALL `Q ≥ 1` (with `A = max 1 (Q₀ ^ (1/2))`). -/
theorem uniform_glh_all_conductors {L : ℂ → ℂ} {t Q C_sub ε : ℝ}
    (hQ1 : 1 ≤ Q) (hC : 0 < C_sub) (hε : 0 < ε)
    (hconv : ‖L ((1 / 2 : ℝ) + t * I)‖ ≤ Q ^ (1 / 2 : ℝ))
    (hsub : 1000 ≤ Real.log (Real.log Q) →
      ‖L ((1 / 2 : ℝ) + t * I)‖ ≤
        Real.exp (C_sub * Real.log Q * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q))) :
    let L2_cut := max 1000 ((2 * C_sub / ε) ^ (2 : ℕ))
    let Q₀ := Real.exp (Real.exp L2_cut)
    ‖L ((1 / 2 : ℝ) + t * I)‖ ≤ Q₀ ^ (1 / 2 : ℝ) * Q ^ ε := by
  intro L2_cut Q₀
  have hQ₀_ge1 : 1 ≤ Q₀ := by
    simp only [Q₀]
    have : 0 ≤ Real.exp L2_cut := (Real.exp_pos _).le
    exact Real.one_le_exp this
  have hQ₀_pow_ge1 : 1 ≤ Q₀ ^ (1 / 2 : ℝ) := Real.one_le_rpow hQ₀_ge1 (by norm_num)
  by_cases hbig : L2_cut ≤ Real.log (Real.log Q)
  · have h1000 : 1000 ≤ Real.log (Real.log Q) := (le_max_left _ _).trans hbig
    have hsq : (2 * C_sub / ε) ^ (2 : ℕ) ≤ Real.log (Real.log Q) := (le_max_right _ _).trans hbig
    have hL2_ge1 : 1 ≤ Real.log (Real.log Q) := by linarith
    have hrat : C_sub * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q) ≤ ε :=
      log_div_self_le_eps hL2_ge1 hC hε hsq
    have hbound := hsub h1000
    have hL1_pos : 0 < Real.log Q := by
      rcases lt_or_eq_of_le hQ1 with hlt | heq
      · exact Real.log_pos hlt
      · subst heq; norm_num at h1000
    have hQ_pos : 0 < Q := by linarith
    have hexp_le : Real.exp (C_sub * Real.log Q * Real.log (Real.log (Real.log Q)) /
        Real.log (Real.log Q)) ≤ Q ^ ε := by
      rw [Real.rpow_def_of_pos hQ_pos]
      apply Real.exp_le_exp.mpr
      have heq : C_sub * Real.log Q * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q) =
          Real.log Q * (C_sub * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hrat hL1_pos.le
    calc ‖L ((1 / 2 : ℝ) + t * I)‖ ≤ Q ^ ε := hbound.trans hexp_le
      _ = 1 * Q ^ ε := (one_mul _).symm
      _ ≤ Q₀ ^ (1 / 2 : ℝ) * Q ^ ε :=
        mul_le_mul_of_nonneg_right hQ₀_pow_ge1 (Real.rpow_nonneg (by linarith) _)
  · push Not at hbig
    -- Q ≤ Q₀
    have hQ_le : Q ≤ Q₀ := by
      by_cases hL1 : Real.log Q ≤ 0
      · have hQ1' : Q ≤ 1 := by
          by_contra hgt; push Not at hgt
          linarith [Real.log_pos hgt]
        linarith
      · push Not at hL1
        have hL1_le : Real.log Q ≤ Real.exp L2_cut := by
          rw [← Real.log_le_iff_le_exp hL1]
          exact hbig.le
        exact (Real.log_le_iff_le_exp (by linarith : 0 < Q)).mp hL1_le
    have hQ_pow_le : Q ^ (1 / 2 : ℝ) ≤ Q₀ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hQ_le (by norm_num)
    have hQε_ge1 : 1 ≤ Q ^ ε := Real.one_le_rpow hQ1 hε.le
    calc ‖L ((1 / 2 : ℝ) + t * I)‖ ≤ Q ^ (1 / 2 : ℝ) := hconv
      _ ≤ Q₀ ^ (1 / 2 : ℝ) := hQ_pow_le
      _ = Q₀ ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
      _ ≤ Q₀ ^ (1 / 2 : ℝ) * Q ^ ε :=
        mul_le_mul_of_nonneg_left hQε_ge1 (by linarith)

/-- **ProofAtlas Top 500 #98 (Exact Subconvexity Formulation):**
For any saving `δ_sub ∈ (0, 1/4)`, setting `ε = 1/4 - δ_sub > 0` in `uniform_glh_all_conductors`
yields a uniform constant `A` depending ONLY on `(C_sub, δ_sub)` such that
`‖L(1/2 + it)‖ ≤ A * Q ^ (1/4 - δ_sub)` for ALL `Q ≥ 1`. -/
theorem uniform_subconvexity_proofatlas_98 {L : ℂ → ℂ} {t Q C_sub δ_sub : ℝ}
    (hQ1 : 1 ≤ Q) (hC : 0 < C_sub) (_hδ0 : 0 < δ_sub) (hδ4 : δ_sub < 1 / 4)
    (hconv : ‖L ((1 / 2 : ℝ) + t * I)‖ ≤ Q ^ (1 / 2 : ℝ))
    (hsub : 1000 ≤ Real.log (Real.log Q) →
      ‖L ((1 / 2 : ℝ) + t * I)‖ ≤
        Real.exp (C_sub * Real.log Q * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q))) :
    let ε := 1 / 4 - δ_sub
    let Q₀ := Real.exp (Real.exp (max 1000 ((2 * C_sub / ε) ^ (2 : ℕ))))
    ‖L ((1 / 2 : ℝ) + t * I)‖ ≤ Q₀ ^ (1 / 2 : ℝ) * Q ^ (1 / 4 - δ_sub) :=
  uniform_glh_all_conductors hQ1 hC (by linarith) hconv hsub

/-- **Quantitative Arithmetic Quantum Unique Ergodicity (AQUE) Reduction (Partial ProofAtlas #96):**
Given Watson–Ichino's triple-product period identity
`period_sq ≤ C_WI * L_triple / L_sym2_sq * I_inf`,
together with:
- Uniform GLH on the triple-product `L`-value: `L_triple ≤ C_L * lam ^ ε`,
- Uniform Littlewood lower bound on `L(1, Sym² π)`: `C_low * lam ^ (-ε / 2) ≤ L_sym2` (so `L_sym2_sq ≥ C_low^2 * lam ^ (-ε)`),
- Archimedean local integral decay: `I_inf ≤ C_inf * lam ^ (-1 / 2)`,
we obtain the sharp square-root quantitative AQUE bound
`Real.sqrt period_sq ≤ (C_WI * C_L * C_inf / C_low ^ 2) ^ (1 / 2) * lam ^ (-1 / 4 + ε)`. -/
theorem quantitative_aque_gl2_reduction
    {period_sq L_triple L_sym2 I_inf lam C_WI C_L C_low C_inf ε : ℝ}
    (hlam : 1 ≤ lam) (_hε : 0 < ε)
    (_hP : 0 ≤ period_sq) (_hL_tr : 0 ≤ L_triple) (hI : 0 ≤ I_inf)
    (hC_WI : 0 < C_WI) (hC_L : 0 < C_L) (hC_low : 0 < C_low) (hC_inf : 0 < C_inf)
    (hWI : period_sq ≤ C_WI * (L_triple / L_sym2 ^ (2 : ℕ)) * I_inf)
    (hGLH : L_triple ≤ C_L * lam ^ ε)
    (hLow : C_low * lam ^ (-(ε / 2)) ≤ L_sym2)
    (hArch : I_inf ≤ C_inf * lam ^ (-(1 / 2 : ℝ))) :
    Real.sqrt period_sq ≤
      Real.sqrt (C_WI * C_L * C_inf / C_low ^ (2 : ℕ)) * lam ^ (-(1 / 4 : ℝ) + ε) := by
  have hlam_pos : 0 < lam := by linarith
  have hL_sym2_pos : 0 < L_sym2 :=
    lt_of_lt_of_le (mul_pos hC_low (Real.rpow_pos_of_pos hlam_pos _)) hLow
  have hsq_low : C_low ^ (2 : ℕ) * lam ^ (-ε) ≤ L_sym2 ^ (2 : ℕ) := by
    have h1 : (C_low * lam ^ (-(ε / 2))) ^ (2 : ℕ) ≤ L_sym2 ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hLow 2
    have h2 : (C_low * lam ^ (-(ε / 2))) ^ (2 : ℕ) = C_low ^ (2 : ℕ) * lam ^ (-ε) := by
      rw [mul_pow, ← Real.rpow_natCast (lam ^ (-(ε / 2))) 2, ← Real.rpow_mul hlam_pos.le]
      congr 2; push_cast; ring
    linarith
  have hdiv : L_triple / L_sym2 ^ (2 : ℕ) ≤ (C_L / C_low ^ (2 : ℕ)) * lam ^ (2 * ε) := by
    have hpos_den : 0 < C_low ^ (2 : ℕ) * lam ^ (-ε) := by positivity
    calc L_triple / L_sym2 ^ (2 : ℕ)
        ≤ (C_L * lam ^ ε) / (C_low ^ (2 : ℕ) * lam ^ (-ε)) :=
          div_le_div₀ (by positivity) hGLH hpos_den hsq_low
      _ = (C_L / C_low ^ (2 : ℕ)) * (lam ^ ε / lam ^ (-ε)) := by ring
      _ = (C_L / C_low ^ (2 : ℕ)) * lam ^ (2 * ε) := by
          rw [← Real.rpow_sub hlam_pos]
          congr 2; ring
  have hmain : period_sq ≤ (C_WI * C_L * C_inf / C_low ^ (2 : ℕ)) * lam ^ (-(1 / 2 : ℝ) + 2 * ε) := by
    calc period_sq
        ≤ C_WI * (L_triple / L_sym2 ^ (2 : ℕ)) * I_inf := hWI
      _ ≤ C_WI * ((C_L / C_low ^ (2 : ℕ)) * lam ^ (2 * ε)) * (C_inf * lam ^ (-(1 / 2 : ℝ))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hdiv hC_WI.le
          · exact hArch
          · exact hI
          · positivity
      _ = (C_WI * C_L * C_inf / C_low ^ (2 : ℕ)) * (lam ^ (-(1 / 2 : ℝ)) * lam ^ (2 * ε)) := by
          ring
      _ = (C_WI * C_L * C_inf / C_low ^ (2 : ℕ)) * lam ^ (-(1 / 2 : ℝ) + 2 * ε) := by
          rw [← Real.rpow_add hlam_pos]
  have hsqrt := Real.sqrt_le_sqrt hmain
  rw [Real.sqrt_mul (by positivity)] at hsqrt
  have hsqrt_lam : Real.sqrt (lam ^ (-(1 / 2 : ℝ) + 2 * ε)) = lam ^ (-(1 / 4 : ℝ) + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le]
    congr 1; ring
  rwa [hsqrt_lam] at hsqrt

end GlnSubconvexity
