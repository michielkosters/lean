import Borsuk4D.LargeRadius
import Borsuk4D.JungReduction

/-!
# Borsuk's Conjecture in ℝ⁴ — 5-Ball Cover for `λ_min(M) ≥ 31/400` (`r ∈ [3/8, 2/5]`)

This file proves the **0D purely analytic Branch 1 theorem** for Zone 3 (`3/8 ≤ r ≤ 2/5`):

Given 5 contact points `P : Fin 5 → Fin 4 → ℝ` on the sphere `‖P i‖² = r` with `‖P i - P j‖² ≤ 1`
and convex barycentric weights `λ_i ≥ 0`, `∑ λ_i = 1`, `∑ λ_i P_i = 0`, if the second-moment
quadratic form `Φ(x) = ∑ λ_i ⟨x, P_i⟩²` satisfies the spectral lower bound
  `∀ x, (31 / 400) * ‖x‖² ≤ Φ(x)`
(i.e. `λ_min(M) ≥ 31/400 = 0.0775`), then the 5 Euclidean balls of squared radius `2499 / 10000 < 1/4`
centered at `(9 / 20) • P k` cover the entire contact hull `contactHull P r`.

Consequently, `contactHull P r` admits a uniform 5-part Borsuk cover of squared diameter at most
`4 * (2499 / 10000) = 2499 / 2500 < 1`, with zero grid subdivision and zero case analysis.
-/

namespace Borsuk4D

/-- Triangle-inequality squared bound in `ℝ⁴`:
    `distSq4 x y ≤ 2 * distSq4 x c + 2 * distSq4 y c`. -/
lemma distSq4_le_two_mul_add (x y c : Fin 4 → ℝ) :
    distSq4 x y ≤ 2 * distSq4 x c + 2 * distSq4 y c := by
  unfold distSq4
  nlinarith [sq_nonneg ((x 0 - c 0) + (y 0 - c 0)),
             sq_nonneg ((x 1 - c 1) + (y 1 - c 1)),
             sq_nonneg ((x 2 - c 2) + (y 2 - c 2)),
             sq_nonneg ((x 3 - c 3) + (y 3 - c 3))]

/-- Expansion of `distSq4 x (α • p)`. -/
lemma distSq4_smul_right (x p : Fin 4 → ℝ) (α : ℝ) :
    distSq4 x (α • p) = normSq4 x + α ^ 2 * normSq4 p - 2 * α * dot4 x p := by
  unfold distSq4 normSq4 dot4
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Core 0D polynomial inequality for `α = 9/20`, `λ_min = 31/400`, `R² = 2499/10000`:
    for all `r ∈ [3/8, 2/5]` and `s : ℝ`,
      `(1 - r - s) * (2499 / 10000 - s - (9 / 20)^2 * r) + 4 * (9 / 20) * (31 / 400) * s ≥ 0`. -/
lemma five_balls_poly_nonneg {r s : ℝ} (hr_lo : (3 / 8 : ℝ) ≤ r) (hr_hi : r ≤ 2 / 5) :
    0 ≤ (1 - r - s) * ((2499 / 10000 : ℝ) - s - (9 / 20 : ℝ) ^ 2 * r) +
        4 * (9 / 20 : ℝ) * (31 / 400 : ℝ) * s := by
  let b : ℝ := (1 + (9 / 20 : ℝ) ^ 2) * r + (4 * (9 / 20 : ℝ) * (31 / 400 : ℝ) - 1 - 2499 / 10000)
  have hprod : 0 ≤ (r - 3 / 8) * (2 / 5 - r) :=
    mul_nonneg (sub_nonneg.mpr hr_lo) (sub_nonneg.mpr hr_hi)
  have hdisc : 0 ≤ 4 * ((1 - r) * ((2499 / 10000 : ℝ) - (9 / 20 : ℝ) ^ 2 * r)) - b ^ 2 := by
    dsimp only [b]
    nlinarith
  have hsq : 0 ≤ (s + b / 2) ^ 2 := sq_nonneg _
  have hid :
      (1 - r - s) * ((2499 / 10000 : ℝ) - s - (9 / 20 : ℝ) ^ 2 * r) +
        4 * (9 / 20 : ℝ) * (31 / 400 : ℝ) * s =
      (s + b / 2) ^ 2 +
        (4 * ((1 - r) * ((2499 / 10000 : ℝ) - (9 / 20 : ℝ) ^ 2 * r)) - b ^ 2) / 4 := by
    dsimp only [b]
    ring
  linarith

/-- **Branch 1 (5-Ball Covering Theorem for `λ_min(M) ≥ 31/400`):**
    For any `r ∈ [3/8, 2/5]` and 5 contact points `P : Fin 5 → Fin 4 → ℝ` on `S³(√r)` with
    convex barycentric weights `lam` satisfying `∀ x, (31/400) * ‖x‖² ≤ Φ(x)`,
    the 5 balls of squared radius `2499/10000 < 1/4` centered at `(9/20) • P k` cover
    the entire contact hull `contactHull P r`. -/
theorem borsuk4_five_balls_of_lmin
    (r : ℝ) (hr_lo : (3 / 8 : ℝ) ≤ r) (hr_hi : r ≤ 2 / 5)
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (_hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, (31 / 400 : ℝ) * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    ∃ (α R2 : ℝ), R2 < 1 / 4 ∧
      ∀ x ∈ contactHull P r, ∃ k : Fin 5, distSq4 x (α • P k) ≤ R2 := by
  refine ⟨9 / 20, 2499 / 10000, by norm_num, ?_⟩
  intro x hx
  rcases hx with ⟨hx_norm, hx_diam⟩
  obtain ⟨k, hk_cell⟩ := exists_voronoiCell P x
  refine ⟨k, ?_⟩
  have hPhi_lo : (31 / 400 : ℝ) * normSq4 x ≤ Phi P lam x := hlmin x
  have hPhi_hi : Phi P lam x ≤ ((1 - r - normSq4 x) / 2) * dot4 x (P k) :=
    voronoi_Phi_upper P lam r hlam hsum hzero hnorm k x hk_cell hx_diam
  have hdot_mul : 2 * (31 / 400 : ℝ) * normSq4 x ≤ (1 - r - normSq4 x) * dot4 x (P k) := by
    linarith
  have hden_pos : 0 < 1 - r - normSq4 x := by linarith
  have hpoly : 0 ≤ (1 - r - normSq4 x) *
      ((2499 / 10000 : ℝ) - normSq4 x - (9 / 20 : ℝ) ^ 2 * r) +
      4 * (9 / 20 : ℝ) * (31 / 400 : ℝ) * normSq4 x :=
    five_balls_poly_nonneg hr_lo hr_hi
  rw [distSq4_smul_right, hnorm k]
  have hmul : 0 ≤ (1 - r - normSq4 x) *
      ((2499 / 10000 : ℝ) - (normSq4 x + (9 / 20 : ℝ) ^ 2 * r - 2 * (9 / 20 : ℝ) * dot4 x (P k))) := by
    nlinarith
  have hnonneg : 0 ≤ (2499 / 10000 : ℝ) -
      (normSq4 x + (9 / 20 : ℝ) ^ 2 * r - 2 * (9 / 20 : ℝ) * dot4 x (P k)) :=
    nonneg_of_mul_nonneg_right hmul hden_pos
  linarith

/-- **Instant Corollary (`HasBorsuk5Cover` for `λ_min(M) ≥ 31/400`):**
    Under the hypotheses of `borsuk4_five_balls_of_lmin`, `contactHull P r` admits a
    5-part Borsuk cover with uniform squared diameter `< 1` (using the 5 balls `B((9/20) P k, √R2)`). -/
theorem hasBorsuk5Cover_of_lmin
    (r : ℝ) (hr_lo : (3 / 8 : ℝ) ≤ r) (hr_hi : r ≤ 2 / 5)
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, (31 / 400 : ℝ) * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    HasBorsuk5Cover (contactHull P r) := by
  obtain ⟨α, R2, hR2, hcov⟩ :=
    borsuk4_five_balls_of_lmin r hr_lo hr_hi P lam hlam hsum hzero hnorm hdiam hlmin
  refine ⟨4 * R2, fun k => { x : Fin 4 → ℝ | distSq4 x (α • P k) ≤ R2 }, by linarith, hcov, ?_⟩
  intro k x hx y hy
  simp only [Set.mem_ofPred_eq] at hx hy
  have htri := distSq4_le_two_mul_add x y (α • P k)
  linarith

end Borsuk4D
