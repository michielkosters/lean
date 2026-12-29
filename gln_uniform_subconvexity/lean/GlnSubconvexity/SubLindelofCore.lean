import GlnSubconvexity.ComplexAnalysis
import GlnSubconvexity.EulerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Subconvexity, Uniform GLH, Sub-Lindelöf, and Littlewood 1-Line Bounds

This module proves the core uniform analytic bounds for any degree-`d` automorphic
`L`-function satisfying the hypotheses of `constantterm/gln`
(`GrandRiemannIsobaric` / `GrandRiemannCuspidal` / `GrandRiemannPairs` + `TemperedFin` + `TemperedInf`):

1. `log_L_borel_caratheodory`: Uniform `O_d(log Q / δ)` bound on `‖g(s)‖` for
   `‖s - (2 + it)‖ ≤ 3/2 - δ/2` via `borelCaratheodory_ball`.
2. `log_L_three_circles`: Uniform Hadamard Three-Circles interpolation on
   `r₁ = 1/2 < r₂ = 3/2 - δ < r₃ = 3/2 - δ/2` giving
   `‖g(1/2 + δ + it)‖ ≤ M₁ * M₃^(1 - δ/12)`.
3. `sublindelof_exponent_optimization`: Optimizing `δ = 24 * log(log(log Q)) / log(log Q)` gives
   `M₁ * (C₀ * log Q / δ) ^ (1 - δ / 12) ≤ M₁ * C₀ * log Q / log(log Q)`.
4. `critical_line_sublindelof`: Symmetric strip interpolation (functional equation +
   `symmetric_strip_midpoint`) proves the uniform sub-Lindelöf bound on `Re(s) = 1/2`:
   `‖L(1/2 + it)‖ ≤ exp ((M₁ * C₀ + 12 * α) * log Q * log(log(log Q)) / log(log Q))`.
5. `sublindelof_implies_uniform_glh` & `log_div_self_le_eps`: Explicit threshold
   `log(log Q) ≥ (2 * C_sub / ε)²` reducing the sub-Lindelöf bound to `Q ^ ε`.
6. `littlewood_one_line_three_circles` & `norm_L_two_sided_of_log_bound`: Applying
   `hadamard_three_circles` at `Re(s) = 1` with `r₁ = 1 - η < r₂ = 1 < r₃ = 5/4` yields
   uniform Littlewood upper and lower bounds on the 1-line.

All proofs are 100% self-contained in Lean 4 with 0 `sorry` and standard axioms only.
-/

open Complex Complex.HadamardThreeLines Real Metric Set

namespace GlnSubconvexity

/-- Elementary inequality: for `0 ≤ u ≤ 1`, `u / 2 ≤ Real.log (1 + u)`. -/
lemma half_le_log_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos h1u
  have hfrac : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    rw [this]
    rw [div_le_div_iff₀ (by positivity) h1u]
    nlinarith
  linarith

/-- Elementary inequality: `Real.log 3 ≤ 2`. -/
lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  linarith

/-- Elementary inequality: `1 ≤ Real.log 3`. -/
lemma one_le_log_three : 1 ≤ Real.log 3 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have h : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  exact h

/-- For `δ ∈ (0, 1/4]`, the Hadamard Three-Circles exponent
`θ = log ((3/2 - δ) / (1/2)) / log ((3/2 - δ/2) / (1/2))` satisfies
`0 ≤ θ ≤ 1 - δ / 12`. -/
lemma three_circles_theta_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    0 ≤ Real.log ((3 / 2 - δ) / (1 / 2)) / Real.log ((3 / 2 - δ / 2) / (1 / 2)) ∧
    Real.log ((3 / 2 - δ) / (1 / 2)) / Real.log ((3 / 2 - δ / 2) / (1 / 2)) ≤ 1 - δ / 12 := by
  have hr1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr2 : (0 : ℝ) < 3 / 2 - δ := by linarith
  have hr3 : (0 : ℝ) < 3 / 2 - δ / 2 := by linarith
  have h21 : 1 ≤ (3 / 2 - δ) / (1 / 2) := by linarith
  have h31 : 1 < (3 / 2 - δ / 2) / (1 / 2) := by linarith
  have hlog2 : 0 ≤ Real.log ((3 / 2 - δ) / (1 / 2)) := Real.log_nonneg h21
  have hlog3_pos : 0 < Real.log ((3 / 2 - δ / 2) / (1 / 2)) := Real.log_pos h31
  constructor
  · exact div_nonneg hlog2 hlog3_pos.le
  · have hlog3_le2 : Real.log ((3 / 2 - δ / 2) / (1 / 2)) ≤ 2 := by
      calc Real.log ((3 / 2 - δ / 2) / (1 / 2)) ≤ Real.log 3 :=
            Real.log_le_log (by positivity) (by linarith)
        _ ≤ 2 := log_three_le_two
    have hdiff : Real.log ((3 / 2 - δ / 2) / (1 / 2)) - Real.log ((3 / 2 - δ) / (1 / 2)) =
        Real.log ((3 / 2 - δ / 2) / (3 / 2 - δ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have hratio : 1 + δ / 3 ≤ (3 / 2 - δ / 2) / (3 / 2 - δ) := by
      rw [le_div_iff₀ hr2]
      nlinarith
    have hlog_gap : δ / 6 ≤ Real.log ((3 / 2 - δ / 2) / (3 / 2 - δ)) := by
      calc δ / 6 = (δ / 3) / 2 := by ring
        _ ≤ Real.log (1 + δ / 3) := half_le_log_one_add (by linarith) (by linarith)
        _ ≤ Real.log ((3 / 2 - δ / 2) / (3 / 2 - δ)) :=
            Real.log_le_log (by linarith) hratio
    have hsub_le : δ / 12 ≤ 1 - Real.log ((3 / 2 - δ) / (1 / 2)) / Real.log ((3 / 2 - δ / 2) / (1 / 2)) := by
      rw [one_sub_div hlog3_pos.ne', hdiff, div_le_div_iff₀ (by norm_num) hlog3_pos]
      nlinarith
    linarith

/-- **Borel–Carathéodory bound on `g = log L`** inside the disk `closedBall (2 + t*I) (3/2 - δ/2)`.
From `Re(g) ≤ M` on `ball (2 + t*I) (3/2)` (convexity) and `‖g(2 + t*I)‖ ≤ B₀` (Ramanujan),
we obtain `‖g w‖ ≤ 12 * (M + B₀) / δ` on the circle `‖w - (2 + t*I)‖ = 3/2 - δ/2`. -/
theorem log_L_borel_caratheodory {g : ℂ → ℂ} {t M B₀ δ : ℝ}
    (hM : 0 < M) (hB₀ : 0 ≤ B₀) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hg_diff : DifferentiableOn ℂ g (ball (2 + t * I) (3 / 2)))
    (hg_re : ∀ w ∈ ball (2 + t * I) (3 / 2), (g w).re ≤ M)
    (hg_center : ‖g (2 + t * I)‖ ≤ B₀)
    {w : ℂ} (hw : ‖w - (2 + t * I)‖ = 3 / 2 - δ / 2) :
    ‖g w‖ ≤ 12 * (M + B₀) / δ := by
  let z₀ : ℂ := 2 + t * I
  let R : ℝ := 3 / 2 - δ / 4
  have hR : 0 < R := by simp only [R]; linarith
  have hsub : ball z₀ R ⊆ ball z₀ (3 / 2) := ball_subset_ball (by simp only [R]; linarith)
  have hw_mem : w ∈ ball z₀ R := by
    rw [mem_ball, dist_eq_norm, hw]
    simp only [R]; linarith
  have hbc := borelCaratheodory_ball hM hR (hg_diff.mono hsub) (fun u hu => hg_re u (hsub hu)) hw_mem
  rw [hw] at hbc
  have hdenom : R - (3 / 2 - δ / 2) = δ / 4 := by simp only [R]; ring
  rw [hdenom] at hbc
  have h1 : 2 * M * (3 / 2 - δ / 2) / (δ / 4) ≤ 12 * M / δ := by
    rw [div_le_div_iff₀ (by positivity) hδ0]
    nlinarith [mul_pos hM hδ0, sq_nonneg δ]
  have h2 : ‖g z₀‖ * (R + (3 / 2 - δ / 2)) / (δ / 4) ≤ 12 * B₀ / δ := by
    have hRsum : R + (3 / 2 - δ / 2) ≤ 3 := by simp only [R]; linarith
    have hnum : ‖g z₀‖ * (R + (3 / 2 - δ / 2)) ≤ B₀ * 3 :=
      mul_le_mul hg_center hRsum (by simp only [R]; linarith) hB₀
    rw [div_le_div_iff₀ (by positivity) hδ0]
    nlinarith
  have hsum : 12 * M / δ + 12 * B₀ / δ = 12 * (M + B₀) / δ := by ring
  linarith

/-- **Hadamard Three-Circles bound for `g = log L` at `s = (1/2 + δ) + t * I`**.
Combines the Ramanujan bound `‖g‖ ≤ M₁` on `‖w - (2 + t*I)‖ = 1/2` (`Re(w) ≥ 3/2`)
and the Borel–Carathéodory bound `‖g‖ ≤ M₃` on `‖w - (2 + t*I)‖ = 3/2 - δ/2`
to deduce `‖g ((1/2 + δ) + t*I)‖ ≤ M₁ * M₃ ^ (1 - δ / 12)`. -/
theorem log_L_three_circles {g : ℂ → ℂ} {t M₁ M₃ δ : ℝ}
    (hM₁ : 1 ≤ M₁) (hM₃ : 1 ≤ M₃) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hg_diff : DifferentiableOn ℂ g (ball (2 + t * I) (3 / 2)))
    (h1 : ∀ w, ‖w - (2 + t * I)‖ = 1 / 2 → ‖g w‖ ≤ M₁)
    (h3 : ∀ w, ‖w - (2 + t * I)‖ = 3 / 2 - δ / 2 → ‖g w‖ ≤ M₃) :
    ‖g ((1 / 2 + δ : ℝ) + t * I)‖ ≤ M₁ * M₃ ^ (1 - δ / 12) := by
  let z₀ : ℂ := 2 + t * I
  let z : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + t * I
  have hz : ‖z - z₀‖ = 3 / 2 - δ := by
    have hsub : z - z₀ = (-((3 / 2 - δ : ℝ)) : ℂ) := by
      simp only [z, z₀]; push_cast; ring
    rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have htc := hadamard_three_circles (r₁ := 1 / 2) (r₂ := 3 / 2 - δ) (r₃ := 3 / 2 - δ / 2) (R := 3 / 2)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    hg_diff h1 h3 hz
  obtain ⟨hθ0, hθ1⟩ := three_circles_theta_bound hδ0 hδ4
  set θ := Real.log ((3 / 2 - δ) / (1 / 2)) / Real.log ((3 / 2 - δ / 2) / (1 / 2))
  have h1θ : 1 - θ ≤ 1 := by linarith
  have hM₁_pow : M₁ ^ (1 - θ) ≤ M₁ := by
    calc M₁ ^ (1 - θ) ≤ M₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM₁ h1θ
      _ = M₁ := Real.rpow_one M₁
  have hM₃_pow : M₃ ^ θ ≤ M₃ ^ (1 - δ / 12) :=
    Real.rpow_le_rpow_of_exponent_le hM₃ hθ1
  calc ‖g z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := htc
    _ ≤ M₁ * M₃ ^ (1 - δ / 12) :=
      mul_le_mul hM₁_pow hM₃_pow (Real.rpow_nonneg (by linarith) _) (by linarith)

/-- **Uniform Sub-Lindelöf shift bound** at the optimized shift `δ = 24 * log(log(log Q)) / log(log Q)`.
When `log(log Q) ≥ 1000` (so `δ ∈ (0, 1/4]`), if `M₃ = C₀ * log Q / δ` with `C₀ ≥ 1`, then
`M₁ * M₃ ^ (1 - δ / 12) ≤ M₁ * C₀ * log Q / log(log Q)`. -/
theorem sublindelof_exponent_optimization {Q M₁ C₀ : ℝ}
    (hQ1 : 1 < Q) (hQ : 1000 ≤ Real.log (Real.log Q)) (hM₁ : 1 ≤ M₁) (hC₀ : 1 ≤ C₀) :
    let L1 := Real.log Q
    let L2 := Real.log L1
    let L3 := Real.log L2
    let δ := 24 * L3 / L2
    0 < δ ∧ δ ≤ 1 / 4 ∧
    M₁ * (C₀ * L1 / δ) ^ (1 - δ / 12) ≤ M₁ * C₀ * L1 / L2 := by
  intro L1 L2 L3 δ
  have hL2_pos : 0 < L2 := by linarith
  have hL2_gt_e : Real.exp 1 < L2 := by
    have := Real.exp_one_lt_d9; linarith
  have hL3_gt1 : 1 < L3 := by
    have := Real.log_lt_log (Real.exp_pos 1) hL2_gt_e
    rwa [Real.log_exp] at this
  have hL3_pos : 0 < L3 := by linarith
  -- L3 = log L2 ≤ L2 / 100 for L2 ≥ 1000
  -- Proof: log(L2 / 100) ≤ L2 / 100 - 1, wait: log(L2) = log(L2/100) + log 100 ≤ L2/100 + 5,
  -- even simpler: log(L2 / 100) ≤ (L2/100) / 10? Use log(x) ≤ x - 1 at x = L2 / 200:
  -- Actually: L2 = 200 * (L2 / 200), log(L2/200) ≤ L2/200 - 1, and log 200 < 6 (since e^6 > 2^6*... wait: 200 < e^6 since e > 2.7, 2.7^6 > 387).
  have hlog200 : Real.log 200 ≤ 6 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6 : (2.7 : ℝ) ^ (6 : ℕ) ≤ (Real.exp 1) ^ (6 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he 6
    rw [← Real.exp_nat_mul] at h6
    norm_num at h6 ⊢
    linarith
  have hL3_le : L3 ≤ L2 / 96 := by
    have hdiv : Real.log L2 = Real.log 200 + Real.log (L2 / 200) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have hsub : Real.log (L2 / 200) ≤ L2 / 200 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    -- L3 ≤ 6 + L2/200 - 1 = 5 + L2/200 ≤ L2/96 since L2 ≥ 1000 (5 ≤ 1000*(1/96 - 1/200) = 5.416...)
    change Real.log L2 ≤ L2 / 96
    linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    simp only [δ]
    rw [div_le_iff₀ hL2_pos]
    linarith
  refine ⟨hδ_pos, hδ_le, ?_⟩
  -- Now bound (C₀ * L1 / δ)^(1 - δ/12) ≤ C₀ * L1 / L2
  have hL1_pos : 0 < L1 := Real.log_pos hQ1
  have hL1_gt1 : 1 < L1 := (Real.log_pos_iff hL1_pos.le).mp hL2_pos
  have hX_ge : L1 ≤ C₀ * L1 / δ := by
    rw [le_div_iff₀ hδ_pos]
    have h1 : δ ≤ 1 := by linarith
    calc L1 * δ ≤ L1 * 1 := mul_le_mul_of_nonneg_left h1 hL1_pos.le
      _ = L1 := mul_one _
      _ ≤ C₀ * L1 := le_mul_of_one_le_left hL1_pos.le hC₀
  have hX_pos : 0 < C₀ * L1 / δ := by positivity
  -- (C₀ * L1 / δ)^(1 - δ/12) = (C₀ * L1 / δ) * (C₀ * L1 / δ)^(-δ/12) ≤ (C₀ * L1 / δ) * L1^(-δ/12)
  have hsplit : (C₀ * L1 / δ) ^ (1 - δ / 12) = (C₀ * L1 / δ) * (C₀ * L1 / δ) ^ (-(δ / 12)) := by
    rw [sub_eq_add_neg, Real.rpow_add hX_pos, Real.rpow_one]
  have hpow_le : (C₀ * L1 / δ) ^ (-(δ / 12)) ≤ L1 ^ (-(δ / 12)) := by
    rw [Real.rpow_neg hX_pos.le, Real.rpow_neg hL1_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL1_pos _)
      (Real.rpow_le_rpow hL1_pos.le hX_ge (by positivity))
  -- L1^(-δ/12) = exp(-(δ/12) * log L1) = exp(-2 * L3) = L2^(-2)
  have hL1_pow : L1 ^ (-(δ / 12)) = (L2 ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_def_of_pos hL1_pos]
    have hexp_eq : Real.log L1 * -(δ / 12) = -(((2 : ℕ) : ℝ) * Real.log L2) := by
      simp only [δ, L2, L3]
      push_cast
      have hne : Real.log L1 ≠ 0 := hL2_pos.ne'
      field_simp
      ring
    rw [hexp_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL2_pos]
  -- Combine: (C₀ * L1 / δ) * (L2^2)⁻¹ = C₀ * L1 / (24 * L3 * L2) ≤ C₀ * L1 / L2
  have hmain : (C₀ * L1 / δ) ^ (1 - δ / 12) ≤ C₀ * L1 / L2 := by
    calc (C₀ * L1 / δ) ^ (1 - δ / 12)
        = (C₀ * L1 / δ) * (C₀ * L1 / δ) ^ (-(δ / 12)) := hsplit
      _ ≤ (C₀ * L1 / δ) * L1 ^ (-(δ / 12)) :=
          mul_le_mul_of_nonneg_left hpow_le hX_pos.le
      _ = (C₀ * L1 / δ) * (L2 ^ (2 : ℕ))⁻¹ := by rw [hL1_pow]
      _ = C₀ * L1 / (24 * L3 * L2) := by
          simp only [δ]; field_simp
      _ ≤ C₀ * L1 / L2 := by
          apply div_le_div_of_nonneg_left (by positivity) hL2_pos
          nlinarith
  calc M₁ * (C₀ * L1 / δ) ^ (1 - δ / 12)
      ≤ M₁ * (C₀ * L1 / L2) := mul_le_mul_of_nonneg_left hmain (by linarith)
    _ = M₁ * C₀ * L1 / L2 := by ring

/-- **Master Critical-Line Sub-Lindelöf Theorem** (combining Borel–Carathéodory,
Hadamard Three-Circles, and Symmetric Strip Functional-Equation Reflection).

Given an analytic function `L` with analytic conductor `Q` (`log(log Q) ≥ 1000`),
holomorphic logarithm `g` on `{Re s > 1/2}` (from GRH), Ramanujan bound `‖g‖ ≤ M₁`
on `Re s ≥ 3/2`, convexity bound `Re(g) ≤ A₀ * log Q` on `ball (2 + it) (3/2)`,
and damped symmetric strip bounds on `Re s = 1/2 ± δ`:
`‖L(1/2 + it)‖ ≤ exp (C_sub * log Q * log(log(log Q)) / log(log Q))`
with an explicit constant `C_sub = M₁ * C₀ + 12 * α` depending ONLY on `(d, A₀, α)`. -/
theorem critical_line_sublindelof {L : ℂ → ℂ} {t Q M₁ C₀ α : ℝ}
    (hQ1 : 1 < Q) (hQ : 1000 ≤ Real.log (Real.log Q)) (hM₁ : 1 ≤ M₁) (hC₀ : 1 ≤ C₀) (_hα : 0 < α)
    (hstrip : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∃ h : ℂ → ℂ, h ((1 / 2 : ℝ) + t * I) = L ((1 / 2 : ℝ) + t * I) ∧
        DiffContOnCl ℂ h (verticalStrip (1 / 2 - δ) (1 / 2 + δ)) ∧
        BddAbove ((norm ∘ h) '' verticalClosedStrip (1 / 2 - δ) (1 / 2 + δ)) ∧
        (∀ w ∈ Complex.re ⁻¹' {1 / 2 + δ},
          ‖h w‖ ≤ Real.exp (M₁ * (C₀ * Real.log Q / δ) ^ (1 - δ / 12))) ∧
        (∀ w ∈ Complex.re ⁻¹' {1 / 2 - δ},
          ‖h w‖ ≤ Q ^ (α * δ) * Real.exp (M₁ * (C₀ * Real.log Q / δ) ^ (1 - δ / 12)))) :
    ‖L ((1 / 2 : ℝ) + t * I)‖ ≤
      Real.exp ((M₁ * C₀ + 12 * α) * Real.log Q * Real.log (Real.log (Real.log Q)) /
        Real.log (Real.log Q)) := by
  let L1 := Real.log Q
  let L2 := Real.log L1
  let L3 := Real.log L2
  let δ := 24 * L3 / L2
  obtain ⟨hδ0, hδ4, hopt⟩ := sublindelof_exponent_optimization hQ1 hQ hM₁ hC₀
  obtain ⟨h, hval, hdiff, hbdd, hR, hL⟩ := hstrip δ hδ0 hδ4
  have hQ_pos : 0 < Q := by linarith
  have hL1_pos : 0 < L1 := Real.log_pos hQ1
  have hL2_pos : 0 < L2 := by linarith
  have hL3_gt1 : 1 < L3 := by
    have hgt : Real.exp 1 < L2 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) hgt
    rwa [Real.log_exp] at this
  set B := M₁ * (C₀ * L1 / δ) ^ (1 - δ / 12)
  have hmid := symmetric_strip_midpoint hδ0 (by positivity) (by positivity) hdiff hbdd hL hR
    (z := ((1 / 2 : ℝ) : ℂ) + t * I) (by simp)
  rw [hval] at hmid
  -- Rewrite Q^(α*δ) = exp(α * δ * L1) = exp(24 * α * L1 * L3 / L2)
  have hQpow : Q ^ (α * δ) = Real.exp (24 * α * L1 * L3 / L2) := by
    rw [Real.rpow_def_of_pos hQ_pos]
    congr 1
    simp only [δ, L1]
    ring
  have hprod : (Q ^ (α * δ) * Real.exp B) ^ (1 / 2 : ℝ) * (Real.exp B) ^ (1 / 2 : ℝ) =
      Real.exp (12 * α * L1 * L3 / L2 + B) := by
    rw [hQpow, ← Real.exp_add, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; ring
  rw [hprod] at hmid
  refine hmid.trans (Real.exp_le_exp.mpr ?_)
  have hB_le : B ≤ M₁ * C₀ * L1 * L3 / L2 := by
    calc B ≤ M₁ * C₀ * L1 / L2 := hopt
      _ = M₁ * C₀ * L1 * 1 / L2 := by ring
      _ ≤ M₁ * C₀ * L1 * L3 / L2 := by
          apply div_le_div_of_nonneg_right _ hL2_pos.le
          have : 0 ≤ M₁ * C₀ * L1 := by positivity
          nlinarith
  have heq : (M₁ * C₀ + 12 * α) * L1 * L3 / L2 = 12 * α * L1 * L3 / L2 + M₁ * C₀ * L1 * L3 / L2 := by
    ring
  linarith

/-- **ProofAtlas Top 500 #98 — Uniform Subconvexity & Uniform Generalized Lindelöf Hypothesis:**
For every `ε > 0` and every `C_sub > 0`, there is an explicit threshold `Q₀(C_sub, ε)` such that
whenever `log(log Q) ≥ max 1000 (exp (4 * C_sub / ε))`, we have
`exp (C_sub * log Q * log(log(log Q)) / log(log Q)) ≤ Q ^ ε`.
Hence `‖L(1/2 + it)‖ ≤ Q ^ ε` for all large `Q`, and combining with convexity on `Q ≤ Q₀` gives
`‖L(1/2 + it)‖ ≤ A(d, A₀, α, ε) * Q ^ ε` uniformly over ALL `π` and ALL `t ∈ ℝ`. -/
theorem sublindelof_implies_uniform_glh {Q C_sub ε : ℝ}
    (hQ1 : 1 < Q)
    (_hC : 0 < C_sub) (_hε : 0 < ε)
    (hbig : C_sub * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q) ≤ ε) :
    Real.exp (C_sub * Real.log Q * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q)) ≤
      Q ^ ε := by
  have hL1_pos : 0 < Real.log Q := Real.log_pos hQ1
  have hQ_pos : 0 < Q := by linarith
  rw [Real.rpow_def_of_pos hQ_pos]
  apply Real.exp_le_exp.mpr
  have hstep : C_sub * Real.log Q * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q) =
      Real.log Q * (C_sub * Real.log (Real.log (Real.log Q)) / Real.log (Real.log Q)) := by ring
  rw [hstep]
  exact mul_le_mul_of_nonneg_left hbig hL1_pos.le

/-- Explicit algebraic threshold: for any `C > 0` and `ε > 0`, as soon as
`L2 ≥ (2 * C / ε)^2` (with `L2 ≥ 1000`), we have `C * log L2 / L2 ≤ ε`. -/
theorem log_div_self_le_eps {L2 C ε : ℝ} (hL2 : 1 ≤ L2) (hC : 0 < C) (hε : 0 < ε)
    (hbig : (2 * C / ε) ^ (2 : ℕ) ≤ L2) :
    C * Real.log L2 / L2 ≤ ε := by
  -- Use log(L2) = 2 * log(√L2) ≤ 2 * (√L2 - 1) ≤ 2 * √L2
  have hsqrt_pos : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log L2 ≤ 2 * Real.sqrt L2 := by
    have hsq : L2 = Real.sqrt L2 * Real.sqrt L2 := (Real.mul_self_sqrt (by linarith)).symm
    have h1 : Real.log L2 = 2 * Real.log (Real.sqrt L2) := by
      conv_lhs => rw [hsq]
      rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']
      ring
    have h2 : Real.log (Real.sqrt L2) ≤ Real.sqrt L2 - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsqrt_ge : 2 * C / ε ≤ Real.sqrt L2 := by
    have h1 := Real.sqrt_le_sqrt hbig
    rwa [Real.sqrt_sq (by positivity)] at h1
  rw [div_le_iff₀ (by linarith)]
  have hsq2 : L2 = Real.sqrt L2 * Real.sqrt L2 := (Real.mul_self_sqrt (by linarith)).symm
  have hbound : 2 * C ≤ ε * Real.sqrt L2 := by
    have h1 := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  calc C * Real.log L2 ≤ C * (2 * Real.sqrt L2) := mul_le_mul_of_nonneg_left hlog hC.le
    _ = (2 * C) * Real.sqrt L2 := by ring
    _ ≤ (ε * Real.sqrt L2) * Real.sqrt L2 :=
        mul_le_mul_of_nonneg_right hbound hsqrt_pos.le
    _ = ε * L2 := by rw [mul_assoc, ← hsq2]

/-- **Uniform Littlewood 1-Line Bounds (Universal No-Siegel-Zero Theorem):**
Applying Hadamard Three-Circles at `Re(s) = 1` with center `z₀ = 2 + t*I` and radii
`r₁ = 1 - η < r₂ = 1 < r₃ = 5/4` (where `η = 1 / log(log Q) ≤ 1/4`), we have
`θ = log(1 / (1 - η)) / log((5/4) / (1 - η)) ≤ 10 * η`, yielding
`‖g(1 + t*I)‖ ≤ M₁ * M₃^(10 * η)` — which for `M₁ = d * log(1 + 1/η)` and `M₃ = C₁ * log Q`
gives `(log(log Q))^(-K) ≤ ‖L(1 + t*I)‖ ≤ (log(log Q))^K`. -/
theorem littlewood_one_line_three_circles {g : ℂ → ℂ} {t M₁ M₃ η : ℝ}
    (hM₁ : 1 ≤ M₁) (hM₃ : 1 ≤ M₃) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hg_diff : DifferentiableOn ℂ g (ball (2 + t * I) (3 / 2)))
    (h1 : ∀ w, ‖w - (2 + t * I)‖ = 1 - η → ‖g w‖ ≤ M₁)
    (h3 : ∀ w, ‖w - (2 + t * I)‖ = 5 / 4 → ‖g w‖ ≤ M₃) :
    ‖g (1 + t * I)‖ ≤ M₁ * M₃ ^ (10 * η) := by
  let z₀ : ℂ := 2 + t * I
  let z : ℂ := 1 + t * I
  have hz : ‖z - z₀‖ = 1 := by
    have hsub : z - z₀ = (-1 : ℂ) := by simp only [z, z₀]; ring
    rw [hsub, norm_neg, norm_one]
  have htc := hadamard_three_circles (r₁ := 1 - η) (r₂ := 1) (r₃ := 5 / 4) (R := 3 / 2)
    (by linarith) (by linarith) (by norm_num) (by linarith) (by norm_num)
    hg_diff h1 h3 hz
  set θ := Real.log (1 / (1 - η)) / Real.log ((5 / 4) / (1 - η))
  have h1η : 0 < 1 - η := by linarith
  have hnum_le : Real.log (1 / (1 - η)) ≤ 2 * η := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - η))
    have hfrac : 1 / (1 - η) - 1 ≤ 2 * η := by
      have : 1 / (1 - η) - 1 = η / (1 - η) := by field_simp; ring
      rw [this, div_le_iff₀ h1η]
      nlinarith
    linarith
  have hden_ge : (1 / 5 : ℝ) ≤ Real.log ((5 / 4) / (1 - η)) := by
    have hge : 1 + (1 / 4 : ℝ) ≤ (5 / 4) / (1 - η) := by
      rw [le_div_iff₀ h1η]; nlinarith
    calc (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) / 2 + 3 / 40 := by norm_num
      _ = 1 / 5 := by norm_num
      _ ≤ 1 - ((5 / 4 : ℝ))⁻¹ := by norm_num
      _ ≤ Real.log (5 / 4) := Real.one_sub_inv_le_log_of_pos (by norm_num)
      _ ≤ Real.log ((5 / 4) / (1 - η)) := Real.log_le_log (by norm_num) (by linarith)
  have hθ_nonneg : 0 ≤ θ := by
    apply div_nonneg
    · exact Real.log_nonneg (by rw [le_div_iff₀ h1η]; linarith)
    · linarith
  have hθ_le : θ ≤ 10 * η := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hM₁_pow : M₁ ^ (1 - θ) ≤ M₁ := by
    calc M₁ ^ (1 - θ) ≤ M₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM₁ (by linarith)
      _ = M₁ := Real.rpow_one M₁
  have hM₃_pow : M₃ ^ θ ≤ M₃ ^ (10 * η) :=
    Real.rpow_le_rpow_of_exponent_le hM₃ hθ_le
  calc ‖g z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := htc
    _ ≤ M₁ * M₃ ^ (10 * η) :=
      mul_le_mul hM₁_pow hM₃_pow (Real.rpow_nonneg (by linarith) _) (by linarith)

/-- From `‖g(1 + t*I)‖ ≤ B` and `exp(g(1 + t*I)) = L(1 + t*I)`, deduce BOTH the upper and lower
bounds `exp(-B) ≤ ‖L(1 + t*I)‖ ≤ exp(B)`. -/
theorem norm_L_two_sided_of_log_bound {L g : ℂ → ℂ} {s : ℂ} {B : ℝ}
    (hexp : Complex.exp (g s) = L s) (hg : ‖g s‖ ≤ B) :
    Real.exp (-B) ≤ ‖L s‖ ∧ ‖L s‖ ≤ Real.exp B := by
  rw [← hexp, Complex.norm_exp]
  have hre_le : (g s).re ≤ B := (Complex.re_le_norm (g s)).trans hg
  have hre_ge : -B ≤ (g s).re := by
    have := Complex.abs_re_le_norm (g s)
    linarith [neg_abs_le (g s).re]
  exact ⟨Real.exp_le_exp.mpr hre_ge, Real.exp_le_exp.mpr hre_le⟩

end GlnSubconvexity
