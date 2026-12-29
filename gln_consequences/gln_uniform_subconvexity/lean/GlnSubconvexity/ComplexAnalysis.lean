import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard

/-!
# Complex Analysis Core for Uniform GL_n Subconvexity

This module proves three foundational complex-analytic tools directly from Mathlib
(`Complex.borelCaratheodory` and `norm_le_interp_of_mem_verticalClosedStrip'`):

1. `borelCaratheodory_ball`: Shifted Borel–Carathéodory theorem on any disk `ball z₀ R`.
2. `hadamard_three_circles`: Hadamard Three-Circles theorem for functions analytic on an
   open disk containing `closedBall z₀ r₃` (`0 < r₁ < r₂ < r₃`).
3. `symmetric_strip_midpoint`: Symmetric vertical strip interpolation at the midpoint
   `(l + u) / 2` of `verticalClosedStrip l u`.

All proofs are unconditional and use only standard axioms.
-/

open Complex Complex.HadamardThreeLines Metric Set

namespace GlnSubconvexity

/-- **Shifted Borel–Carathéodory theorem** on `ball z₀ R`.
If `f` is analytic on `ball z₀ R` and satisfies `(f z).re ≤ M` on `ball z₀ R` with `0 < M`,
then for all `z ∈ ball z₀ R`,
`‖f z‖ ≤ 2 * M * ‖z - z₀‖ / (R - ‖z - z₀‖) + ‖f z₀‖ * (R + ‖z - z₀‖) / (R - ‖z - z₀‖)`. -/
theorem borelCaratheodory_ball {f : ℂ → ℂ} {z₀ z : ℂ} {R M : ℝ}
    (hM : 0 < M) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hre : ∀ w ∈ ball z₀ R, (f w).re ≤ M)
    (hz : z ∈ ball z₀ R) :
    ‖f z‖ ≤ 2 * M * ‖z - z₀‖ / (R - ‖z - z₀‖) +
      ‖f z₀‖ * (R + ‖z - z₀‖) / (R - ‖z - z₀‖) := by
  let g : ℂ → ℂ := fun w => f (z₀ + w)
  have hg_diff : DifferentiableOn ℂ g (ball 0 R) := by
    refine hf.comp (differentiable_id.const_add z₀).differentiableOn ?_
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hg_maps : MapsTo g (ball 0 R) {w : ℂ | w.re ≤ M} := by
    intro w hw
    exact hre (z₀ + w) (by simpa [mem_ball, dist_eq_norm] using hw)
  have hz' : z - z₀ ∈ ball (0 : ℂ) R := by
    simpa [mem_ball, dist_eq_norm] using hz
  have hbc := Complex.borelCaratheodory hM hg_diff hg_maps hR hz'
  simpa [g, add_sub_cancel] using hbc

/-- **Hadamard Three-Circles Theorem** on concentric circles `0 < r₁ < r₂ < r₃`.
If `f` is analytic on `ball z₀ R` with `r₃ < R`, and satisfies `‖f z‖ ≤ M₁` on the circle
`‖z - z₀‖ = r₁` and `‖f z‖ ≤ M₃` on the circle `‖z - z₀‖ = r₃` (with `0 ≤ M₁`, `0 ≤ M₃`),
then for every `z` with `‖z - z₀‖ = r₂`,
`‖f z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ` where `θ = Real.log (r₂ / r₁) / Real.log (r₃ / r₁)`. -/
theorem hadamard_three_circles {f : ℂ → ℂ} {z₀ z : ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₁₃ : r₁ < r₃) (hr₃R : r₃ < R)
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hM₁ : ∀ w, ‖w - z₀‖ = r₁ → ‖f w‖ ≤ M₁)
    (hM₃ : ∀ w, ‖w - z₀‖ = r₃ → ‖f w‖ ≤ M₃)
    (hz : ‖z - z₀‖ = r₂) :
    ‖f z‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hr₃ : 0 < r₃ := lt_of_lt_of_le hr₂ hr₂₃
  let l := Real.log r₁
  let u := Real.log r₃
  have hlu : l < u := Real.log_lt_log hr₁ hr₁₃
  let F : ℂ → ℂ := fun w => f (z₀ + Complex.exp w)
  have hmaps_cl : MapsTo (fun w : ℂ => z₀ + Complex.exp w) (verticalClosedStrip l u) (closedBall z₀ r₃) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    have hwu : w.re ≤ Real.log r₃ := hw.2
    calc Real.exp w.re ≤ Real.exp (Real.log r₃) := Real.exp_le_exp.mpr hwu
      _ = r₃ := Real.exp_log hr₃
  have hmaps_ball : MapsTo (fun w : ℂ => z₀ + Complex.exp w) (verticalClosedStrip l u) (ball z₀ R) :=
    fun w hw => (hmaps_cl hw).trans_lt hr₃R
  have hF_diff : DiffContOnCl ℂ F (verticalStrip l u) := by
    have hcl : closure (verticalStrip l u) ⊆ verticalClosedStrip l u := by
      rw [verticalStrip, verticalClosedStrip]
      have : closure (Complex.re ⁻¹' Ioo l u) ⊆ Complex.re ⁻¹' closure (Ioo l u) :=
        Complex.continuous_re.closure_preimage_subset _
      rwa [closure_Ioo hlu.ne] at this
    refine ⟨?_, ?_⟩
    · refine hf.comp (Complex.differentiable_exp.const_add z₀).differentiableOn ?_
      intro w hw
      exact hmaps_ball ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    · refine (hf.continuousOn.comp (Complex.continuous_exp.const_add z₀).continuousOn ?_).mono hcl
      exact hmaps_ball
  have hF_bdd : BddAbove ((norm ∘ F) '' verticalClosedStrip l u) := by
    have hcomp : IsCompact (closedBall z₀ r₃) := isCompact_closedBall z₀ r₃
    have hcont : ContinuousOn (fun w => ‖f w‖) (closedBall z₀ r₃) :=
      (hf.continuousOn.mono (closedBall_subset_ball hr₃R)).norm
    obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hcont).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hB ⟨z₀ + Complex.exp w, hmaps_cl hw, rfl⟩
  have ha : ∀ w ∈ Complex.re ⁻¹' {l}, ‖F w‖ ≤ M₁ := by
    intro w hw
    have hre : w.re = Real.log r₁ := hw
    apply hM₁ (z₀ + Complex.exp w)
    rw [add_sub_cancel_left, Complex.norm_exp, hre, Real.exp_log hr₁]
  have hb : ∀ w ∈ Complex.re ⁻¹' {u}, ‖F w‖ ≤ M₃ := by
    intro w hw
    have hre : w.re = Real.log r₃ := hw
    apply hM₃ (z₀ + Complex.exp w)
    rw [add_sub_cancel_left, Complex.norm_exp, hre, Real.exp_log hr₃]
  have hz_ne : z - z₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    linarith
  let w₀ : ℂ := Complex.log (z - z₀)
  have hw₀_re : w₀.re = Real.log r₂ := by
    rw [Complex.log_re, hz]
  have hw₀_mem : w₀ ∈ verticalClosedStrip l u := by
    refine ⟨?_, ?_⟩
    · rw [hw₀_re]; exact Real.log_le_log hr₁ hr₁₂
    · rw [hw₀_re]; exact Real.log_le_log hr₂ hr₂₃
  have hFw₀ : F w₀ = f z := by
    simp only [F, w₀, Complex.exp_log hz_ne, add_sub_cancel]
  have h3 := norm_le_interp_of_mem_verticalClosedStrip' hlu hw₀_mem hF_diff hF_bdd ha hb
  rw [hFw₀, hw₀_re] at h3
  have htheta : (Real.log r₂ - l) / (u - l) = Real.log (r₂ / r₁) / Real.log (r₃ / r₁) := by
    simp only [l, u]
    rw [Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr₃.ne' hr₁.ne']
  rwa [htheta] at h3

/-- **Symmetric vertical strip midpoint bound** (from Mathlib's Hadamard three-lines theorem).
If `f` is bounded on `verticalClosedStrip (c - δ) (c + δ)` (`δ > 0`), analytic on the open strip,
and bounded by `M_L` on `Re(z) = c - δ` and `M_R` on `Re(z) = c + δ`, then on the center line
`Re(z) = c` we have `‖f z‖ ≤ (M_L * M_R) ^ (1 / 2 : ℝ)` (and in particular `≤ max M_L M_R`). -/
theorem symmetric_strip_midpoint {f : ℂ → ℂ} {c δ M_L M_R : ℝ} {z : ℂ}
    (hδ : 0 < δ) (_hML : 0 ≤ M_L) (_hMR : 0 ≤ M_R)
    (hd : DiffContOnCl ℂ f (verticalStrip (c - δ) (c + δ)))
    (hB : BddAbove ((norm ∘ f) '' verticalClosedStrip (c - δ) (c + δ)))
    (hL : ∀ w ∈ Complex.re ⁻¹' {c - δ}, ‖f w‖ ≤ M_L)
    (hR : ∀ w ∈ Complex.re ⁻¹' {c + δ}, ‖f w‖ ≤ M_R)
    (hz : z.re = c) :
    ‖f z‖ ≤ M_L ^ (1 / 2 : ℝ) * M_R ^ (1 / 2 : ℝ) := by
  have hlu : c - δ < c + δ := by linarith
  have hz_mem : z ∈ verticalClosedStrip (c - δ) (c + δ) := by
    refine ⟨by linarith, by linarith⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip' hlu hz_mem hd hB hL hR
  have hfrac : (z.re - (c - δ)) / ((c + δ) - (c - δ)) = (1 / 2 : ℝ) := by
    rw [hz]
    have h2δ : (2 * δ : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hfrac] at h
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1] at h
  exact h

end GlnSubconvexity
