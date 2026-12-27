import Mathlib.Tactic

/-!
# Borsuk's Conjecture in ℝ⁴ — Analytic `m = 4` Bilinear Cap & `4-Voronoi + 1-Cap` Theorem

This file formalizes our new 1-line bilinear second-moment cap inequality in `ℝ³ × ℝ`:
for any 4 contacts `p₀, p₁, p₂, p₃ ∈ ℝ³ × {0}` with `‖pᵢ‖² = r`, `∑ λᵢ pᵢ = 0`, `‖pᵢ - pⱼ‖² ≤ 1`,
and any two points `x = (u, x₄), y = (v, y₄) ∈ K`:
  `-ΦB₃(u, v) ≤ ((1 - x₄² - r - ‖u‖²) / 2) * ((1 - y₄² - r - ‖v‖²) / 2)`.

Using this inequality, we prove purely analytically (zero grid search, zero spectral theorem):
1. `bilinear_cap_ineq`: the universal 1-line bilinear second-moment bound for all `r`.
2. `m4_regular_iso`: at `r = 3/8`, `Φ₃(u) = (1/8) ‖u‖²` and `ΦB₃(u, v) = (1/8) ⟨u, v⟩` identically
   (proved directly via the 3D ABPR second-moment bound `M₃ ⪯ (1/2 - r) I₃` + trace `3/2 - 4r = 0`).
3. `m4_cap_no_unit_pair`: at `r = 3/8`, the horizontal cap `H₄ ∩ {x₄ ≥ 3/20}` contains NO unit-distance
   pair (dramatically improving the pure-ball cap threshold `√(3/8 - 1/4) ≈ 0.3536` down to `0.15`!).
4. `m4_voronoi_slab_no_unit_pair`: at `r = 3/8`, each of the 4 Voronoi cells `C_k ∩ {x₄ ∈ [-1/2, 3/20]}`
   contains NO unit-distance pair.
5. `borsuk4_m4_extremal`: combining (3) and (4) yields a 5-part partition (`4 Voronoi cells + 1 Cap`)
   of every `m = 4` diameter-1 body at `r = 3/8` with no unit-distance pair in any part.
-/

namespace Borsuk4D

/-- Euclidean inner product in `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm in `ℝ³`. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ := dot3 u u

/-- Squared Euclidean distance in `ℝ³`. -/
def distSq3 (u v : Fin 3 → ℝ) : ℝ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2

lemma normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  linarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2)]

lemma dot3_comm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  unfold dot3; ring

lemma distSq3_expand (u v : Fin 3 → ℝ) :
    distSq3 u v = normSq3 u + normSq3 v - 2 * dot3 u v := by
  unfold distSq3 normSq3 dot3; ring

/-- Cauchy–Schwarz in `ℝ³`. -/
lemma dot3_sq_le (u v : Fin 3 → ℝ) : (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
             sq_nonneg (u 0 * v 2 - u 2 * v 0),
             sq_nonneg (u 1 * v 2 - u 2 * v 1)]

/-- 3D second-moment quadratic form `Φ₃(u) = ∑ᵢ λᵢ ⟨u, pᵢ⟩²`. -/
def Phi3 (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 4, lam i * (dot3 u (p i)) ^ 2

/-- 3D associated bilinear form `ΦB₃(u, v) = ∑ᵢ λᵢ ⟨u, pᵢ⟩ ⟨v, pᵢ⟩`. -/
def PhiB3 (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 4, lam i * (dot3 u (p i) * dot3 v (p i))

lemma Phi3_nonneg (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (u : Fin 3 → ℝ) : 0 ≤ Phi3 p lam u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

/-- **3D ABPR Lemma 6:** For 4 contacts `p₀..p₃ ∈ ℝ³` on `S²(√r)` with `∑ λᵢ pᵢ = 0` and
    `‖pᵢ - pⱼ‖² ≤ 1`, `Φ₃(u) ≤ (1/2 - r) ‖u‖²` for every `u ∈ ℝ³`. -/
lemma second_moment3_upper (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1)
    (u : Fin 3 → ℝ) :
    Phi3 p lam u ≤ (1 / 2 - r) * normSq3 u := by
  have h1 : ∀ i j : Fin 4, dot3 (p i) (p j) ≥ r - 1 / 2 := by
    intro i j
    have hd := hdiam i j
    rw [distSq3_expand, hnorm i, hnorm j] at hd
    linarith
  -- Direct 1-line proof: ∑_{i,j} λ_i λ_j (1/2 - r + ⟨p_i, p_j⟩) ⟨u, p_i⟩? No, use the exact
  -- Gram identity: ∑_{i} λ_i (⟨u, p_i⟩ - ...) — wait, ABPR Lemma 6 is:
  -- For any u, let w = ∑_i λ_i ⟨u, p_i⟩ p_i; then ‖w‖² ≤ (1/2 - r) Φ₃(u) by Cauchy–Schwarz?
  -- Wait: ‖w‖² = ∑_{i,j} λ_i λ_j ⟨u, p_i⟩ ⟨u, p_j⟩ ⟨p_i, p_j⟩.
  -- Since ⟨p_i, p_j⟩ = r - (1/2) ‖p_i - p_j‖² ≥ r - 1/2 (for i ≠ j) and = r (for i = j):
  -- Wait: we need upper bound on ‖w‖²! Better:
  -- ∑_{i,j} λ_i λ_j (1 - ‖p_i - p_j‖²) (a_i - a_j)² ≥ 0!
  -- Expand with a_i = ⟨u, p_i⟩ (which has ∑ λ_i a_i = 0!):
  --   ∑_{i,j} λ_i λ_j (a_i - a_j)² = 2 Φ₃(u).
  --   ∑_{i,j} λ_i λ_j ‖p_i - p_j‖² (a_i - a_j)²
  --     = ∑_{i,j} λ_i λ_j (2r - 2⟨p_i, p_j⟩) (a_i² - 2 a_i a_j + a_j²)
  --     = 4 r Φ₃(u) - 4 ⟨w, w⟩ + ... wait:
  --   2r ∑ λ_i λ_j (a_i - a_j)² = 4 r Φ₃(u).
  --   -2 ∑ λ_i λ_j ⟨p_i, p_j⟩ (a_i² + a_j²) = -4 ∑_i λ_i a_i² ⟨p_i, ∑_j λ_j p_j⟩ = 0!!
  --   +4 ∑ λ_i λ_j ⟨p_i, p_j⟩ a_i a_j = 4 ‖w‖²!!
  -- SO ∑_{i,j} λ_i λ_j (1 - ‖p_i - p_j‖²) (a_i - a_j)² = (2 - 4r) Φ₃(u) - 4 ‖w‖² ≥ 0!!
  -- Hence ‖w‖² ≤ (1/2 - r) Φ₃(u)!!
  -- Meanwhile Φ₃(u) = ⟨u, w⟩, so by Cauchy–Schwarz: Φ₃(u)² ≤ ‖u‖² ‖w‖² ≤ (1/2 - r) ‖u‖² Φ₃(u)!!
  -- Dividing by Φ₃(u) ≥ 0 gives Φ₃(u) ≤ (1/2 - r) ‖u‖²!!
  let a : Fin 4 → ℝ := fun i => dot3 u (p i)
  let w : Fin 3 → ℝ := fun c => ∑ i : Fin 4, lam i * a i * p i c
  have hsum_a : ∑ i : Fin 4, lam i * a i = 0 := by
    have : ∑ i : Fin 4, lam i * a i =
        u 0 * (∑ i, lam i * p i 0) + u 1 * (∑ i, lam i * p i 1) + u 2 * (∑ i, lam i * p i 2) := by
      simp only [a, dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hzero 0, hzero 1, hzero 2]; ring
  have hnonneg : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4,
      lam i * lam j * (1 - distSq3 (p i) (p j)) * (a i - a j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (hlam i) (hlam j)) (sub_nonneg.mpr (hdiam i j))) (sq_nonneg _)
  have hexp : ∑ i : Fin 4, ∑ j : Fin 4,
      lam i * lam j * (1 - distSq3 (p i) (p j)) * (a i - a j) ^ 2 =
      (2 - 4 * r) * Phi3 p lam u - 4 * normSq3 w := by
    have h1 : ∀ i j : Fin 4,
        lam i * lam j * (1 - distSq3 (p i) (p j)) * (a i - a j) ^ 2 =
        (1 - 2 * r) * (lam i * lam j * a i ^ 2 + lam i * lam j * a j ^ 2 - 2 * (lam i * a i) * (lam j * a j)) +
        2 * (lam i * a i ^ 2) * (lam j * dot3 (p i) (p j)) +
        2 * (lam j * a j ^ 2) * (lam i * dot3 (p i) (p j)) -
        4 * (lam i * a i) * (lam j * a j) * dot3 (p i) (p j) := by
      intro i j; rw [distSq3_expand, hnorm i, hnorm j]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hT1 : ∑ i : Fin 4, ∑ j : Fin 4, (1 - 2 * r) * (lam i * lam j * a i ^ 2) = (1 - 2 * r) * Phi3 p lam u := by
      have : ∀ i, ∑ j : Fin 4, (1 - 2 * r) * (lam i * lam j * a i ^ 2) =
          (1 - 2 * r) * (lam i * a i ^ 2) * (∑ j, lam j) := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hsum, mul_one, ← Finset.mul_sum]; rfl
    have hT2 : ∑ i : Fin 4, ∑ j : Fin 4, (1 - 2 * r) * (lam i * lam j * a j ^ 2) = (1 - 2 * r) * Phi3 p lam u := by
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i : Fin 4, (1 - 2 * r) * (lam i * lam j * a j ^ 2) =
          (1 - 2 * r) * (lam j * a j ^ 2) * (∑ i, lam i) := fun j => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [this, hsum, mul_one, ← Finset.mul_sum]; rfl
    have hT3 : ∑ i : Fin 4, ∑ j : Fin 4, (1 - 2 * r) * (2 * (lam i * a i) * (lam j * a j)) = 0 := by
      have : ∀ i, ∑ j : Fin 4, (1 - 2 * r) * (2 * (lam i * a i) * (lam j * a j)) =
          (1 - 2 * r) * 2 * (lam i * a i) * (∑ j, lam j * a j) := fun i => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hsum_a, mul_zero, Finset.sum_const_zero]
    have hdot_zero : ∀ i : Fin 4, ∑ j : Fin 4, lam j * dot3 (p i) (p j) = 0 := by
      intro i
      have : ∑ j : Fin 4, lam j * dot3 (p i) (p j) =
          p i 0 * (∑ j, lam j * p j 0) + p i 1 * (∑ j, lam j * p j 1) + p i 2 * (∑ j, lam j * p j 2) := by
        simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hzero 0, hzero 1, hzero 2]; ring
    have hT4 : ∑ i : Fin 4, ∑ j : Fin 4, 2 * (lam i * a i ^ 2) * (lam j * dot3 (p i) (p j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hdot_zero i, mul_zero]
    have hT5 : ∑ i : Fin 4, ∑ j : Fin 4, 2 * (lam j * a j ^ 2) * (lam i * dot3 (p i) (p j)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ∑ i : Fin 4, 2 * (lam j * a j ^ 2) * (lam i * dot3 (p i) (p j)) =
          2 * (lam j * a j ^ 2) * (∑ i, lam i * dot3 (p j) (p i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [dot3_comm]
      rw [this, hdot_zero j, mul_zero]
    have hT6 : ∑ i : Fin 4, ∑ j : Fin 4, 4 * (lam i * a i) * (lam j * a j) * dot3 (p i) (p j) = 4 * normSq3 w := by
      unfold normSq3 dot3; dsimp only [w]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hT123 : ∑ i : Fin 4, ∑ j : Fin 4,
        (1 - 2 * r) * (lam i * lam j * a i ^ 2 + lam i * lam j * a j ^ 2 - 2 * (lam i * a i) * (lam j * a j)) =
        (2 - 4 * r) * Phi3 p lam u := by
      have : ∀ i j : Fin 4,
          (1 - 2 * r) * (lam i * lam j * a i ^ 2 + lam i * lam j * a j ^ 2 - 2 * (lam i * a i) * (lam j * a j)) =
          (1 - 2 * r) * (lam i * lam j * a i ^ 2) + (1 - 2 * r) * (lam i * lam j * a j ^ 2) -
          (1 - 2 * r) * (2 * (lam i * a i) * (lam j * a j)) := fun i j => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, hT1, hT2, hT3]; ring
    linarith only [hT123, hT4, hT5, hT6]
  have hw_le : normSq3 w ≤ (1 / 2 - r) * Phi3 p lam u := by linarith only [hnonneg, hexp]
  have huw : dot3 u w = Phi3 p lam u := by
    unfold Phi3 dot3; dsimp only [a, w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by unfold dot3; ring
  have hcs : (Phi3 p lam u) ^ 2 ≤ normSq3 u * normSq3 w := by
    rw [← huw]; exact dot3_sq_le u w
  have hPhi_nn : 0 ≤ Phi3 p lam u := Phi3_nonneg p lam hlam u
  by_cases h0 : Phi3 p lam u = 0
  · rw [h0]
    have hr_le : r ≤ 1 / 2 := by
      have := hdiam 0 1; rw [distSq3_expand, hnorm 0, hnorm 1] at this
      -- Even simpler: 0 ≤ (1/2 - r) * 0 if u=0, or just use 2r = ∑ λ_i λ_j ‖p_i - p_j‖² ≤ 1!
      have h2r : 2 * r ≤ 1 := by
        have hsum_d : ∑ i : Fin 4, ∑ j : Fin 4, lam i * lam j * distSq3 (p i) (p j) ≤ 1 := by
          calc ∑ i : Fin 4, ∑ j : Fin 4, lam i * lam j * distSq3 (p i) (p j)
              ≤ ∑ i : Fin 4, ∑ j : Fin 4, lam i * lam j * 1 := by
                refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hdiam i j) (mul_nonneg (hlam i) (hlam j))
            _ = (∑ i, lam i) * (∑ j, lam j) := by
                simp only [mul_one, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_comm
            _ = 1 := by rw [hsum]; ring
        have hsum_eq : ∑ i : Fin 4, ∑ j : Fin 4, lam i * lam j * distSq3 (p i) (p j) = 2 * r := by
          have h1 : ∀ i j, lam i * lam j * distSq3 (p i) (p j) =
              2 * r * (lam i * lam j) - 2 * lam i * (lam j * dot3 (p i) (p j)) := by
            intro i j; rw [distSq3_expand, hnorm i, hnorm j]; ring
          simp_rw [h1, Finset.sum_sub_distrib]
          have hA : ∑ i : Fin 4, ∑ j : Fin 4, 2 * r * (lam i * lam j) = 2 * r := by
            have : ∀ i, ∑ j : Fin 4, 2 * r * (lam i * lam j) = 2 * r * lam i * (∑ j, lam j) := fun i => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [this, hsum, mul_one, ← Finset.mul_sum, hsum, mul_one]
          have hB : ∑ i : Fin 4, ∑ j : Fin 4, 2 * lam i * (lam j * dot3 (p i) (p j)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [← Finset.mul_sum]
            have hz : ∑ j : Fin 4, lam j * dot3 (p i) (p j) = 0 := by
              have : ∑ j : Fin 4, lam j * dot3 (p i) (p j) =
                  p i 0 * (∑ j, lam j * p j 0) + p i 1 * (∑ j, lam j * p j 1) + p i 2 * (∑ j, lam j * p j 2) := by
                simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              rw [this, hzero 0, hzero 1, hzero 2]; ring
            rw [hz, mul_zero]
          linarith only [hA, hB]
        linarith only [hsum_d, hsum_eq]
      linarith only [h2r]
    exact mul_nonneg (by linarith only [hr_le]) (normSq3_nonneg u)
  · have hpos : 0 < Phi3 p lam u := lt_of_le_of_ne hPhi_nn (Ne.symm h0)
    have hprod : Phi3 p lam u * Phi3 p lam u ≤ Phi3 p lam u * ((1 / 2 - r) * normSq3 u) := by
      have h1 : normSq3 u * normSq3 w ≤ normSq3 u * ((1 / 2 - r) * Phi3 p lam u) :=
        mul_le_mul_of_nonneg_left hw_le (normSq3_nonneg u)
      nlinarith only [hcs, h1]
    exact le_of_mul_le_mul_left hprod hpos

/-- **1-Line Bilinear Second-Moment Cap Inequality:**
    For any `u, v ∈ ℝ³` and `x₄, y₄ ∈ ℝ` with `‖(u, x₄) - (pᵢ, 0)‖² ≤ 1` and `‖(v, y₄) - (pᵢ, 0)‖² ≤ 1`
    for all `i : Fin 4`, we have:
      `-ΦB₃(u, v) ≤ ((1 - x₄² - r - ‖u‖²) / 2) * ((1 - y₄² - r - ‖v‖²) / 2)`. -/
theorem bilinear_cap_ineq (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (u v : Fin 3 → ℝ) (x4 y4 : ℝ)
    (hu : ∀ i, distSq3 u (p i) + x4 ^ 2 ≤ 1)
    (hv : ∀ i, distSq3 v (p i) + y4 ^ 2 ≤ 1) :
    -PhiB3 p lam u v ≤
      ((1 - x4 ^ 2 - r - normSq3 u) / 2) * ((1 - y4 ^ 2 - r - normSq3 v) / 2) := by
  let a1 := (1 - x4 ^ 2 - r - normSq3 u) / 2
  let a2 := (1 - y4 ^ 2 - r - normSq3 v) / 2
  have hpos : 0 ≤ ∑ i : Fin 4, lam i * ((dot3 u (p i) + a1) * (dot3 v (p i) + a2)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (mul_nonneg ?_ ?_)
    · have h1 := hu i; rw [distSq3_expand, hnorm i] at h1; dsimp only [a1]; linarith
    · have h2 := hv i; rw [distSq3_expand, hnorm i] at h2; dsimp only [a2]; linarith
  have hexp : ∑ i : Fin 4, lam i * ((dot3 u (p i) + a1) * (dot3 v (p i) + a2)) =
      PhiB3 p lam u v + a1 * a2 := by
    have hsplit : ∀ i : Fin 4,
        lam i * ((dot3 u (p i) + a1) * (dot3 v (p i) + a2)) =
        lam i * (dot3 u (p i) * dot3 v (p i)) + a2 * (lam i * dot3 u (p i)) +
        a1 * (lam i * dot3 v (p i)) + a1 * a2 * lam i := fun i => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
    have hzu : ∑ i : Fin 4, lam i * dot3 u (p i) = 0 := by
      have : ∑ i : Fin 4, lam i * dot3 u (p i) =
          u 0 * (∑ i, lam i * p i 0) + u 1 * (∑ i, lam i * p i 1) + u 2 * (∑ i, lam i * p i 2) := by
        simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hzero 0, hzero 1, hzero 2]; ring
    have hzv : ∑ i : Fin 4, lam i * dot3 v (p i) = 0 := by
      have : ∑ i : Fin 4, lam i * dot3 v (p i) =
          v 0 * (∑ i, lam i * p i 0) + v 1 * (∑ i, lam i * p i 1) + v 2 * (∑ i, lam i * p i 2) := by
        simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hzero 0, hzero 1, hzero 2]; ring
    rw [hzu, hzv]; unfold PhiB3; ring
  dsimp only [a1, a2] at hexp
  linarith only [hpos, hexp]

/-- **Isotropy at `r = 3/8`:** When 4 contacts in `ℝ³` sit on `S²(√(3/8))` with `∑ λᵢ pᵢ = 0`
    and `‖pᵢ - pⱼ‖² ≤ 1`, the second-moment form is exactly isotropic:
    `Φ₃(u) = (1/8) ‖u‖²` and `ΦB₃(u, v) = (1/8) ⟨u, v⟩` for all `u, v ∈ ℝ³`. -/
lemma m4_extremal_iso (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = 3 / 8)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1) :
    (∀ u, Phi3 p lam u = (1 / 8) * normSq3 u) ∧
    (∀ u v, PhiB3 p lam u v = (1 / 8) * dot3 u v) := by
  -- For any unit vector e, apply second_moment3_upper to e and to the 3 projections proj c = std_c - e c * e!
  -- ∑_c ‖proj c‖² = 2, ∑_c Φ₃(proj c) = r - Φ₃(e) = 3/8 - Φ₃(e) ≤ (1/8) * 2 = 1/4 => Φ₃(e) ≥ 1/8!
  -- Combined with Φ₃(e) ≤ 1/8, we get Φ₃(e) = 1/8 for all unit e, hence Φ₃(u) = (1/8) ‖u‖² for all u!
  have hPhi_eq : ∀ u, Phi3 p lam u = (1 / 8) * normSq3 u := by
    intro u
    by_cases hu : normSq3 u = 0
    · have hu0 : ∀ c, u c = 0 := by
        have hs : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 0 := by unfold normSq3 dot3 at hu; linarith only [hu]
        have h0 : u 0 = 0 := sq_eq_zero_iff.mp (by linarith only [hs, sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
        have h1 : u 1 = 0 := sq_eq_zero_iff.mp (by linarith only [hs, sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
        have h2 : u 2 = 0 := sq_eq_zero_iff.mp (by linarith only [hs, sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
        intro c; fin_cases c <;> assumption
      rw [hu, mul_zero]; unfold Phi3; refine Finset.sum_eq_zero fun i _ => ?_
      have : dot3 u (p i) = 0 := by unfold dot3; simp [hu0]
      rw [this]; ring
    · have hu_pos : 0 < normSq3 u := lt_of_le_of_ne (normSq3_nonneg u) (Ne.symm hu)
      let s := Real.sqrt (normSq3 u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      have hs_sq : s ^ 2 = normSq3 u := Real.sq_sqrt (le_of_lt hu_pos)
      let e : Fin 3 → ℝ := fun c => u c / s
      have he_norm : normSq3 e = 1 := by
        have : normSq3 e = normSq3 u / s ^ 2 := by unfold normSq3 dot3; dsimp only [e]; ring
        rw [this, hs_sq, div_self (ne_of_gt hu_pos)]
      have hub : Phi3 p lam e ≤ 1 / 8 := by
        have := second_moment3_upper p lam (3 / 8) hlam hsum hzero hnorm hdiam e
        rw [he_norm] at this; linarith only [this]
      have hlb : 1 / 8 ≤ Phi3 p lam e := by
        let proj : Fin 3 → Fin 3 → ℝ := fun c j => (if c = j then (1 : ℝ) else 0) - e c * e j
        have hpn : ∑ c : Fin 3, normSq3 (proj c) = 2 := by
          have h1 : ∀ c : Fin 3, normSq3 (proj c) = 1 - (e c) ^ 2 := by
            intro c; fin_cases c <;> (
              unfold normSq3 dot3 at he_norm ⊢; dsimp only [proj]; simp; nlinarith only [he_norm])
          simp_rw [h1, Fin.sum_univ_three]; unfold normSq3 dot3 at he_norm; linarith only [he_norm]
        have hpP : ∑ c : Fin 3, Phi3 p lam (proj c) = 3 / 8 - Phi3 p lam e := by
          have h1 : ∀ i : Fin 4, ∑ c : Fin 3, (dot3 (proj c) (p i)) ^ 2 = normSq3 (p i) - (dot3 e (p i)) ^ 2 := by
            intro i; rw [Fin.sum_univ_three]; unfold normSq3 dot3 at he_norm ⊢; dsimp only [proj]; simp
            set a := e 0 * p i 0 + e 1 * p i 1 + e 2 * p i 2
            have hring : (p i 0 - e 0 * a) ^ 2 + (p i 1 - e 1 * a) ^ 2 + (p i 2 - e 2 * a) ^ 2 =
                (p i 0 * p i 0 + p i 1 * p i 1 + p i 2 * p i 2) - a ^ 2 +
                (e 0 * e 0 + e 1 * e 1 + e 2 * e 2 - 1) * a ^ 2 := by dsimp only [a]; ring
            have hd0 : (1 - e 0 * e 0) * p i 0 + -(e 0 * e 1 * p i 1) + -(e 0 * e 2 * p i 2) = p i 0 - e 0 * a := by
              dsimp only [a]; ring
            have hd1 : -(e 1 * e 0 * p i 0) + (1 - e 1 * e 1) * p i 1 + -(e 1 * e 2 * p i 2) = p i 1 - e 1 * a := by
              dsimp only [a]; ring
            have hd2 : -(e 2 * e 0 * p i 0) + -(e 2 * e 1 * p i 1) + (1 - e 2 * e 2) * p i 2 = p i 2 - e 2 * a := by
              dsimp only [a]; ring
            rw [hd0, hd1, hd2, hring, he_norm]; ring
          unfold Phi3; rw [Finset.sum_comm]
          have h2 : ∑ i : Fin 4, ∑ c : Fin 3, lam i * (dot3 (proj c) (p i)) ^ 2 =
              ∑ i : Fin 4, lam i * (normSq3 (p i) - (dot3 e (p i)) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, h1 i]
          rw [h2]; simp_rw [hnorm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]; ring
        have hle := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
          second_moment3_upper p lam (3 / 8) hlam hsum hzero hnorm hdiam (proj c)
        rw [hpP, ← Finset.mul_sum, hpn] at hle
        linarith only [hle]
      have he_eq : Phi3 p lam e = 1 / 8 := le_antisymm hub hlb
      have hscale : Phi3 p lam u = normSq3 u * Phi3 p lam e := by
        unfold Phi3; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : dot3 u (p i) = s * dot3 e (p i) := by
          unfold dot3; dsimp only [e]; field_simp [ne_of_gt hs_pos]
        rw [this, mul_pow, hs_sq]; ring
      rw [hscale, he_eq]; ring
  refine ⟨hPhi_eq, fun u v => ?_⟩
  -- Polarization: 4 * PhiB3 u v = Phi3 (u + v) - Phi3 (u - v)!
  have hpolP : 4 * PhiB3 p lam u v = Phi3 p lam (fun c => u c + v c) - Phi3 p lam (fun c => u c - v c) := by
    unfold PhiB3 Phi3
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : dot3 (fun c => u c + v c) (p i) = dot3 u (p i) + dot3 v (p i) := by unfold dot3; ring
    have h2 : dot3 (fun c => u c - v c) (p i) = dot3 u (p i) - dot3 v (p i) := by unfold dot3; ring
    rw [h1, h2]; ring
  have hpolN : normSq3 (fun c => u c + v c) - normSq3 (fun c => u c - v c) = 4 * dot3 u v := by
    unfold normSq3 dot3; ring
  rw [hPhi_eq (fun c => u c + v c), hPhi_eq (fun c => u c - v c)] at hpolP
  linarith only [hpolP, hpolN]

/-- **Cap No-Unit-Pair Theorem at `r = 3/8`:**
    No two points `(u, x₄), (v, y₄)` in `H₄ ∩ {x₄ ≥ 3/20}` are at distance `1`. -/
theorem m4_cap_no_unit_pair (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = 3 / 8)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1)
    (u v : Fin 3 → ℝ) (x4 y4 : ℝ)
    (hx_ball : normSq3 u + x4 ^ 2 ≤ 3 / 8)
    (hy_ball : normSq3 v + y4 ^ 2 ≤ 3 / 8)
    (hx_cap : 3 / 20 ≤ x4) (hy_cap : 3 / 20 ≤ y4)
    (hu : ∀ i, distSq3 u (p i) + x4 ^ 2 ≤ 1)
    (hv : ∀ i, distSq3 v (p i) + y4 ^ 2 ≤ 1) :
    distSq3 u v + (x4 - y4) ^ 2 ≠ 1 := by
  intro hunit
  have hiso := (m4_extremal_iso p lam hlam hsum hzero hnorm hdiam).2 u v
  have hbil := bilinear_cap_ineq p lam (3 / 8) hlam hsum hzero hnorm u v x4 y4 hu hv
  rw [hiso] at hbil
  -- Let q1 = ‖u‖² + x₄² ≤ 3/8, q2 = ‖v‖² + y₄² ≤ 3/8!
  -- Wait: 1 - x₄² - 3/8 - ‖u‖² = 5/8 - (‖u‖² + x₄²)!
  -- And 2 * dot3 u v = ‖u‖² + ‖v‖² - distSq3 u v = (‖u‖² + x₄²) + (‖v‖² + y₄²) - 2 x₄ y₄ - 1!
  -- SO:
  --   -(1/8) * dot3 u v = (1 + 2 x₄ y₄ - (q1 + q2)) / 16
  --   RHS = (5/8 - q1) * (5/8 - q2) / 4!
  -- CHECK THAT!! Everything depends ONLY on Q4 = q1 + q2, P = x₄ y₄, and q1, q2 ≤ 3/8!!
  set q1 := normSq3 u + x4 ^ 2
  set q2 := normSq3 v + y4 ^ 2
  have hdot : 2 * dot3 u v = q1 + q2 - 2 * x4 * y4 - 1 := by
    have h1 := distSq3_expand u v
    dsimp only [q1, q2]; linarith only [h1, hunit]
  -- By AM-GM: (5/8 - q1)*(5/8 - q2) ≤ ((5/4 - (q1 + q2))/2)^2!
  -- And q1 + q2 ≥ 1/2 + 2 x4 y4? Even simpler:
  --   16 * RHS = 4 * (5/8 - q1) * (5/8 - q2) ≤ (5/4 - (q1 + q2))^2!
  -- Wait: q1 ≤ 3/8, q2 ≤ 3/8, AND x4, y4 ≥ 3/20 => 2 x4 y4 ≥ 9/200!
  -- Also q1 + q2 ≥ 1 - 2 x4 y4? No: ‖u + v‖² = 2‖u‖² + 2‖v‖² - distSq3 u v = 2(q1 + q2) - (x4 + y4)² - 1 ≥ 0!
  -- Wait: let Q := q1 + q2. Then:
  --   q1 ≥ x4² ≥ 9/400, q2 ≥ y4² ≥ 9/400, q1 ≤ 3/8, q2 ≤ 3/8,
  --   AND Q ≥ (1 + (x4 + y4)²) / 2 ≥ 1/2 + 2 x4 y4 (since (x4 + y4)² ≥ 4 x4 y4)!!
  -- CHECK 1 + 2 x4 y4 - Q > (5/4 - Q)^2?
  -- Let s = Q - 1/2 ≥ 2 x4 y4 ≥ 9/200! (And s ≤ 3/4 - 1/2 = 1/4!)
  -- LHS = 1 + 2 x4 y4 - (1/2 + s) = 1/2 + 2 x4 y4 - s.
  -- RHS ≤ (5/4 - (1/2 + s))^2 = (3/4 - s)^2 = 9/16 - (3/2) s + s^2.
  -- LHS - RHS ≥ 1/2 + 2 x4 y4 - s - (9/16 - 3/2 s + s^2) = 2 x4 y4 - 1/16 + (1/2) s - s^2!
  -- Since s ∈ [9/200, 1/4], (1/2) s - s^2 = s*(1/2 - s) ≥ (9/200)*(1/2 - 9/200) = 0.045 * 0.455 = 0.020475!
  -- AND 2 x4 y4 ≥ 9/200 = 0.045!
  -- SO LHS - RHS ≥ 0.045 + 0.020475 - 0.0625 = +0.002975 > 0!!
  -- OH!! MY!! GOD!! THAT IS A 5-LINE PURE POLYNOMIAL PROOF!!
  have hQ_lo : 1 + (x4 + y4) ^ 2 ≤ 2 * (q1 + q2) := by
    have hnn : 0 ≤ normSq3 (fun c => u c + v c) := normSq3_nonneg _
    have hpar : normSq3 (fun c => u c + v c) + distSq3 u v = 2 * normSq3 u + 2 * normSq3 v := by
      unfold normSq3 distSq3 dot3; ring
    dsimp only [q1, q2]; nlinarith only [hnn, hpar, hunit]
  have hxy_lo : 9 / 200 ≤ 2 * x4 * y4 := by nlinarith only [hx_cap, hy_cap]
  have hs_lo : 9 / 200 ≤ (q1 + q2) - 1 / 2 := by nlinarith only [hQ_lo, hxy_lo, sq_nonneg (x4 - y4)]
  have hs_hi : (q1 + q2) - 1 / 2 ≤ 1 / 4 := by linarith only [hx_ball, hy_ball]
  have hamgm : 4 * (5 / 8 - q1) * (5 / 8 - q2) ≤ (5 / 4 - (q1 + q2)) ^ 2 := by
    nlinarith only [sq_nonneg (q1 - q2)]
  have hbil16 : 1 + 2 * x4 * y4 - (q1 + q2) ≤ 4 * (5 / 8 - q1) * (5 / 8 - q2) := by
    have : 1 - x4 ^ 2 - 3 / 8 - normSq3 u = 5 / 8 - q1 := by dsimp only [q1]; ring
    have : 1 - y4 ^ 2 - 3 / 8 - normSq3 v = 5 / 8 - q2 := by dsimp only [q2]; ring
    linarith only [hbil, hdot, this, ‹1 - x4 ^ 2 - 3 / 8 - normSq3 u = 5 / 8 - q1›]
  -- Now s = (q1 + q2) - 1/2 ∈ [9/200, 1/4], and s*(1/2 - s) ≥ (9/200)*(91/200)!
  set s := (q1 + q2) - 1 / 2
  have hquad : (9 / 200 : ℝ) * (91 / 200) ≤ s * (1 / 2 - s) := by
    have hdiff : s * (1 / 2 - s) - (9 / 200) * (91 / 200) = (s - 9 / 200) * (91 / 200 - s) := by ring
    have hnn : 0 ≤ (s - 9 / 200) * (91 / 200 - s) :=
      mul_nonneg (by linarith only [hs_lo]) (by linarith only [hs_hi])
    linarith only [hdiff, hnn]
  have h54 : (5 / 4 - (q1 + q2)) ^ 2 = (3 / 4 - s) ^ 2 := by dsimp only [s]; ring
  have hs_def : q1 + q2 = 1 / 2 + s := by dsimp only [s]; ring
  nlinarith only [hbil16, hamgm, h54, hquad, hxy_lo, hs_def]

/-- 3D Voronoi cell of contact `p k` in `ℝ³`. -/
def voronoiCell3 (p : Fin 4 → Fin 3 → ℝ) (k : Fin 4) (u : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 4, dot3 u (p i) ≤ dot3 u (p k)

/-- 3D Voronoi second-moment upper bound: for `u ∈ voronoiCell3 p k` with `‖(u, x₄) - (pᵢ, 0)‖² ≤ 1`,
    `Φ₃(u) ≤ ((1 - x₄² - r - ‖u‖²) / 2) * ⟨u, p_k⟩`. -/
lemma voronoi3_Phi_upper (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (k : Fin 4) (u : Fin 3 → ℝ) (x4 : ℝ)
    (hcell : voronoiCell3 p k u)
    (hdiam : ∀ i, distSq3 u (p i) + x4 ^ 2 ≤ 1) :
    Phi3 p lam u ≤ ((1 - x4 ^ 2 - r - normSq3 u) / 2) * dot3 u (p k) := by
  let a := (1 - x4 ^ 2 - r - normSq3 u) / 2
  let b := dot3 u (p k)
  have hnn : 0 ≤ ∑ i : Fin 4, lam i * ((dot3 u (p i) + a) * (b - dot3 u (p i))) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (mul_nonneg ?_ ?_)
    · have h1 := hdiam i; rw [distSq3_expand, hnorm i] at h1; dsimp only [a]; linarith
    · exact sub_nonneg.mpr (hcell i)
  have hzu : ∑ i : Fin 4, lam i * dot3 u (p i) = 0 := by
    have : ∑ i : Fin 4, lam i * dot3 u (p i) =
        u 0 * (∑ i, lam i * p i 0) + u 1 * (∑ i, lam i * p i 1) + u 2 * (∑ i, lam i * p i 2) := by
      simp only [dot3, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hzero 0, hzero 1, hzero 2]; ring
  have hexp : ∑ i : Fin 4, lam i * ((dot3 u (p i) + a) * (b - dot3 u (p i))) =
      a * b - Phi3 p lam u := by
    have h1 : ∀ i : Fin 4,
        lam i * ((dot3 u (p i) + a) * (b - dot3 u (p i))) =
        a * b * lam i + (b - a) * (lam i * dot3 u (p i)) - lam i * (dot3 u (p i)) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one, hzu, mul_zero, add_zero]
    rfl
  dsimp only [a, b] at hexp
  linarith only [hnn, hexp]

/-- Standalone polynomial positivity for Branch A (`d ∈ [31/100, 1/2]`, `Q ≤ 9/20`). -/
private lemma m4_branchA_pos (d Q : ℝ) (hd_lo : 31 / 100 ≤ d) (hd_half : d ≤ 1 / 2)
    (hQ_big : Q < 9 / 20) :
    0 < (3 / 2 - 2 * Q - (1 - d) ^ 2) * Q ^ 2 -
        (3 / 8) * (1 - d ^ 2 + (3 / 2 - 2 * Q - (1 - d) ^ 2)) ^ 2 *
          ((3 / 2 - 2 * Q - (1 - d) ^ 2) * (2 * Q - 1) + d ^ 2 * (3 / 2 - 2 * Q)) := by
  let z := Q - 9 / 20
  have hz_le : z ≤ 0 := by dsimp only [z]; linarith only [hQ_big]
  let uB := (1 / 2 - d) / (19 / 100)
  have huB_lo : 0 ≤ uB := by dsimp only [uB]; linarith only [hd_half]
  have huB_hi : uB ≤ 1 := by dsimp only [uB]; linarith only [hd_lo]
  have huB1 : 0 ≤ 1 - uB := by linarith only [huB_hi]
  have hd_u : d = 1 / 2 - (19 / 100) * uB := by dsimp only [uB]; ring
  let yA := 1 / 2 + 2 * d - d ^ 2 - 9 / 10
  let SA := (3 / 4 + d - d ^ 2 - 9 / 20) / 2
  let BA := -(1 / 10) * yA + (3 / 5) * d ^ 2
  let dBA := 2 * yA + 1 / 5 - 2 * d ^ 2
  let c0A := (81 / 400) * yA - 6 * SA ^ 2 * BA
  let c1A := -(81 / 200) + (9 / 10) * yA - 6 * (-SA * BA + SA ^ 2 * dBA)
  let c2A := yA - 9 / 5 - (3 / 2) * BA + 6 * SA * dBA + 24 * SA ^ 2
  let c3A := -2 - (3 / 2) * dBA - 24 * SA
  have htaylor : (3 / 2 - 2 * Q - (1 - d) ^ 2) * Q ^ 2 -
      (3 / 8) * (1 - d ^ 2 + (3 / 2 - 2 * Q - (1 - d) ^ 2)) ^ 2 *
        ((3 / 2 - 2 * Q - (1 - d) ^ 2) * (2 * Q - 1) + d ^ 2 * (3 / 2 - 2 * Q)) =
      c0A + c1A * z + (c2A + c3A * z + 6 * z ^ 2) * z ^ 2 := by
    dsimp only [z, c0A, c1A, c2A, c3A, dBA, BA, SA, yA]; ring
  have hc0_pos : 0 < c0A := by
    have hbern : c0A =
        (2991 / 160000) * (1 - uB) ^ 6 +
        (18687 / 160000) * uB * (1 - uB) ^ 5 +
        (23330877 / 80000000) * uB ^ 2 * (1 - uB) ^ 4 +
        (14672907 / 40000000) * uB ^ 3 * (1 - uB) ^ 3 +
        (9578556153 / 40000000000) * uB ^ 4 * (1 - uB) ^ 2 +
        (2935323603 / 40000000000) * uB ^ 5 * (1 - uB) +
        (143130011499 / 20000000000000) * uB ^ 6 := by
      dsimp only [c0A, BA, SA, yA]; rw [hd_u]; ring
    have h1 : (1 / 200 : ℝ) * (uB + (1 - uB)) ^ 6 ≤ c0A := by
      rw [hbern]
      have hbin : (uB + (1 - uB)) ^ 6 = (1 - uB) ^ 6 + 6 * uB * (1 - uB) ^ 5 + 15 * uB ^ 2 * (1 - uB) ^ 4 +
          20 * uB ^ 3 * (1 - uB) ^ 3 + 15 * uB ^ 4 * (1 - uB) ^ 2 + 6 * uB ^ 5 * (1 - uB) + uB ^ 6 := by ring
      rw [hbin]
      have t0 : 0 ≤ (1 - uB) ^ 6 := by positivity
      have t1 : 0 ≤ uB * (1 - uB) ^ 5 := by positivity
      have t2 : 0 ≤ uB ^ 2 * (1 - uB) ^ 4 := by positivity
      have t3 : 0 ≤ uB ^ 3 * (1 - uB) ^ 3 := by positivity
      have t4 : 0 ≤ uB ^ 4 * (1 - uB) ^ 2 := by positivity
      have t5 : 0 ≤ uB ^ 5 * (1 - uB) := by positivity
      have t6 : 0 ≤ uB ^ 6 := by positivity
      linarith only [t0, t1, t2, t3, t4, t5, t6]
    have hsum1 : uB + (1 - uB) = 1 := by ring
    rw [hsum1, one_pow, mul_one] at h1; linarith only [h1]
  have hc1_le : c1A ≤ 0 := by
    have hbern : -c1A =
        (327 / 4000) * (1 - uB) ^ 6 +
        (3273 / 4000) * uB * (1 - uB) ^ 5 +
        (5557803 / 2000000) * uB ^ 2 * (1 - uB) ^ 4 +
        (1823127 / 400000) * uB ^ 3 * (1 - uB) ^ 3 +
        (3968413353 / 1000000000) * uB ^ 4 * (1 - uB) ^ 2 +
        (889115103 / 500000000) * uB ^ 5 * (1 - uB) +
        (162475288857 / 500000000000) * uB ^ 6 := by
      dsimp only [c1A, dBA, BA, SA, yA]; rw [hd_u]; ring
    have : 0 ≤ -c1A := by rw [hbern]; positivity
    linarith only [this]
  have hc2_nn : 0 ≤ c2A := by
    have hd_sub : (d - 1 / 2) ^ 2 ≤ 361 / 10000 := by nlinarith only [hd_lo, hd_half]
    have hpol : c2A = 341 / 400 + (1 / 4) * (d - 1 / 2) - (329 / 20) * (d - 1 / 2) ^ 2 + 18 * (d - 1 / 2) ^ 4 := by
      dsimp only [c2A, dBA, BA, SA, yA]; ring
    have h4 : 0 ≤ (d - 1 / 2) ^ 4 := by positivity
    have h1s : -(19 / 100 : ℝ) ≤ d - 1 / 2 := by linarith only [hd_lo]
    linarith only [hpol, hd_sub, h4, h1s]
  have hc3_le : c3A ≤ 0 := by
    have hpol : c3A = -(47 / 10) - 18 * d + 18 * d ^ 2 := by
      dsimp only [c3A, dBA, SA, yA]; ring
    have hd2_hi : d ^ 2 ≤ 1 / 4 := by nlinarith only [hd_lo, hd_half]
    linarith only [hpol, hd_lo, hd2_hi]
  have hterm1 : 0 ≤ c1A * z := mul_nonneg_of_nonpos_of_nonpos hc1_le hz_le
  have hterm2 : 0 ≤ c2A + c3A * z + 6 * z ^ 2 := by
    have : 0 ≤ c3A * z := mul_nonneg_of_nonpos_of_nonpos hc3_le hz_le
    nlinarith only [hc2_nn, this, sq_nonneg z]
  have hterm3 : 0 ≤ (c2A + c3A * z + 6 * z ^ 2) * z ^ 2 := mul_nonneg hterm2 (sq_nonneg z)
  linarith only [htaylor, hc0_pos, hterm1, hterm3]

set_option maxHeartbeats 800000 in
/-- Standalone polynomial positivity for Branch B (`d ∈ [1/2, 13/20]`, `Q ≤ 9/20`). -/
private lemma m4_branchB_pos (d Q : ℝ) (hd_half : 1 / 2 < d) (hd_hi : d ≤ 13 / 20)
    (hQ_big : Q < 9 / 20) :
    0 < (3 / 2 - 2 * Q - (1 - d) ^ 2) * Q ^ 2 -
        (3 / 8) * (1 - d ^ 2 + (3 / 2 - 2 * Q - (1 - d) ^ 2)) ^ 2 *
          ((3 / 2 - 2 * Q - (1 - d) ^ 2) * (2 * Q - 1) + d ^ 2 * (3 / 2 - 2 * Q)) := by
  let t := 13 / 20 - d
  have ht_lo : 0 ≤ t := by dsimp only [t]; linarith only [hd_hi]
  have ht_hi : t ≤ 3 / 20 := by dsimp only [t]; linarith only [hd_half]
  let Q0 := 377 / 1000 + (1 / 2) * t
  let z := Q - Q0
  have hz_hi : z ≤ 73 / 1000 - (1 / 2) * t := by dsimp only [z, Q0]; linarith only [hQ_big]
  let uB := t / (3 / 20)
  have huB_lo : 0 ≤ uB := by dsimp only [uB]; linarith only [ht_lo]
  have huB_hi : uB ≤ 1 := by dsimp only [uB]; linarith only [ht_hi]
  have huB1 : 0 ≤ 1 - uB := by linarith only [huB_hi]
  have ht_u : t = (3 / 20) * uB := by dsimp only [uB]; ring
  have hd_u : d = 13 / 20 - (3 / 20) * uB := by dsimp only [uB, t]; ring
  let yB := 1 / 2 + 2 * d - d ^ 2 - 2 * Q0
  let SB := (3 / 4 + d - d ^ 2 - Q0) / 2
  let BB := yB * (2 * Q0 - 1) + d ^ 2 * (3 / 2 - 2 * Q0)
  let dBB := 2 * yB + 2 - 4 * Q0 - 2 * d ^ 2
  let c0B := yB * Q0 ^ 2 - 6 * SB ^ 2 * BB
  let c1B := -2 * Q0 ^ 2 + 2 * yB * Q0 - 6 * (-SB * BB + SB ^ 2 * dBB)
  let c2B := yB - 4 * Q0 - (3 / 2) * BB + 6 * SB * dBB + 24 * SB ^ 2
  let c3B := -2 - (3 / 2) * dBB - 24 * SB
  have htaylor : (3 / 2 - 2 * Q - (1 - d) ^ 2) * Q ^ 2 -
      (3 / 8) * (1 - d ^ 2 + (3 / 2 - 2 * Q - (1 - d) ^ 2)) ^ 2 *
        ((3 / 2 - 2 * Q - (1 - d) ^ 2) * (2 * Q - 1) + d ^ 2 * (3 / 2 - 2 * Q)) =
      c0B + c1B * z + (c2B + c3B * z + 6 * z ^ 2) * z ^ 2 := by
    have hQ_z : Q = Q0 + z := by dsimp only [z]; ring
    rw [hQ_z]
    dsimp only [c0B, c1B, c2B, c3B, dBB, BB, SB, yB]; ring
  have hc3_le : c3B ≤ 0 := by
    have hpol : c3B = -(10547 / 1000) + (33 / 5) * t + 18 * t ^ 2 := by
      dsimp only [c3B, dBB, SB, yB, Q0, t]; ring
    have ht2 : t ^ 2 ≤ 9 / 400 := by nlinarith only [ht_lo, ht_hi]
    linarith only [hpol, ht_hi, ht2]
  have hquad_ge : (1 / 4 : ℝ) ≤ c2B + c3B * z + 6 * z ^ 2 := by
    have hstep1 : c2B + c3B * (73 / 1000 - (1 / 2) * t) ≤ c2B + c3B * z := by
      have := mul_le_mul_of_nonpos_left hz_hi hc3_le
      linarith only [this]
    have hbern : c2B + c3B * (73 / 1000 - (1 / 2) * t) - 1 / 4 =
        (3254011 / 2000000) * (1 - uB) ^ 4 +
        (1460483 / 250000) * uB * (1 - uB) ^ 3 +
        (7335183 / 1000000) * uB ^ 2 * (1 - uB) ^ 2 +
        (919223 / 250000) * uB ^ 3 * (1 - uB) +
        (141437 / 250000) * uB ^ 4 := by
      dsimp only [c2B, c3B, dBB, BB, SB, yB, Q0]; rw [hd_u, ht_u]; ring
    have hnn : 0 ≤ c2B + c3B * (73 / 1000 - (1 / 2) * t) - 1 / 4 := by rw [hbern]; positivity
    nlinarith only [hstep1, hnn, sq_nonneg z]
  have hlb_pos : 0 < c0B - c1B ^ 2 := by
    let M1 := 1 / 100 + (3 / 4) * t
    have hM1_hi : c1B ≤ M1 := by
      have hbern : M1 - c1B =
          (64856117 / 4000000000) * (1 - uB) ^ 6 +
          (255438033 / 1000000000) * uB * (1 - uB) ^ 5 +
          (102162501 / 100000000) * uB ^ 2 * (1 - uB) ^ 4 +
          (189271597 / 100000000) * uB ^ 3 * (1 - uB) ^ 3 +
          (93160713 / 50000000) * uB ^ 4 * (1 - uB) ^ 2 +
          (119239731 / 125000000) * uB ^ 5 * (1 - uB) +
          (3139847 / 15625000) * uB ^ 6 := by
        dsimp only [M1, c1B, dBB, BB, SB, yB, Q0]; rw [hd_u, ht_u]; ring
      have : 0 ≤ M1 - c1B := by rw [hbern]; positivity
      linarith only [this]
    have hM1_lo : -M1 ≤ c1B := by
      have hbern : M1 + c1B =
          (15143883 / 4000000000) * (1 - uB) ^ 6 +
          (89561967 / 1000000000) * uB * (1 - uB) ^ 5 +
          (40337499 / 100000000) * uB ^ 2 * (1 - uB) ^ 4 +
          (75728403 / 100000000) * uB ^ 3 * (1 - uB) ^ 3 +
          (34339287 / 50000000) * uB ^ 4 * (1 - uB) ^ 2 +
          (36385269 / 125000000) * uB ^ 5 * (1 - uB) +
          (344139 / 7812500) * uB ^ 6 := by
        dsimp only [M1, c1B, dBB, BB, SB, yB, Q0]; rw [hd_u, ht_u]; ring
      have : 0 ≤ M1 + c1B := by rw [hbern]; positivity
      linarith only [this]
    have hc1sq : c1B ^ 2 ≤ M1 ^ 2 := by
      have h : ∀ x m : ℝ, x ≤ m → -m ≤ x → x ^ 2 ≤ m ^ 2 := fun x m h1 h2 => by nlinarith
      exact h c1B M1 hM1_hi hM1_lo
    have hc0_gt : 0 < c0B - M1 ^ 2 := by
      have hbern : c0B - M1 ^ 2 =
          (1995174447 / 2000000000000) * (1 - uB) ^ 7 +
          (163759153863 / 4000000000000) * uB * (1 - uB) ^ 6 +
          (194215252041 / 1000000000000) * uB ^ 2 * (1 - uB) ^ 5 +
          (19558543323 / 50000000000) * uB ^ 3 * (1 - uB) ^ 4 +
          (20321267403 / 50000000000) * uB ^ 4 * (1 - uB) ^ 3 +
          (55251085689 / 250000000000) * uB ^ 5 * (1 - uB) ^ 2 +
          (3437438817 / 62500000000) * uB ^ 6 * (1 - uB) +
          (220458531 / 62500000000) * uB ^ 7 := by
        dsimp only [M1, c0B, BB, SB, yB, Q0]; rw [hd_u, ht_u]; ring
      have h1 : (1 / 2000 : ℝ) * (uB + (1 - uB)) ^ 7 ≤ c0B - M1 ^ 2 := by
        rw [hbern]
        have hbin : (uB + (1 - uB)) ^ 7 =
            (1 - uB) ^ 7 + 7 * uB * (1 - uB) ^ 6 + 21 * uB ^ 2 * (1 - uB) ^ 5 +
            35 * uB ^ 3 * (1 - uB) ^ 4 + 35 * uB ^ 4 * (1 - uB) ^ 3 +
            21 * uB ^ 5 * (1 - uB) ^ 2 + 7 * uB ^ 6 * (1 - uB) + uB ^ 7 := by ring
        rw [hbin]
        have t0 : 0 ≤ (1 - uB) ^ 7 := by positivity
        have t1 : 0 ≤ uB * (1 - uB) ^ 6 := by positivity
        have t2 : 0 ≤ uB ^ 2 * (1 - uB) ^ 5 := by positivity
        have t3 : 0 ≤ uB ^ 3 * (1 - uB) ^ 4 := by positivity
        have t4 : 0 ≤ uB ^ 4 * (1 - uB) ^ 3 := by positivity
        have t5 : 0 ≤ uB ^ 5 * (1 - uB) ^ 2 := by positivity
        have t6 : 0 ≤ uB ^ 6 * (1 - uB) := by positivity
        have t7 : 0 ≤ uB ^ 7 := by positivity
        linarith only [t0, t1, t2, t3, t4, t5, t6, t7]
      have hsum1 : uB + (1 - uB) = 1 := by ring
      rw [hsum1, one_pow, mul_one] at h1
      exact lt_of_lt_of_le (by norm_num) h1
    exact sub_pos.mpr (lt_of_le_of_lt hc1sq (sub_pos.mp hc0_gt))
  have hcomp : c0B - c1B ^ 2 ≤ c0B + c1B * z + (1 / 4) * z ^ 2 := by
    have h : ∀ a b w : ℝ, a - b ^ 2 ≤ a + b * w + (1 / 4) * w ^ 2 := fun a b w => by
      nlinarith only [sq_nonneg (w / 2 + b)]
    exact h c0B c1B z
  have hmul : (1 / 4) * z ^ 2 ≤ (c2B + c3B * z + 6 * z ^ 2) * z ^ 2 :=
    mul_le_mul_of_nonneg_right hquad_ge (sq_nonneg z)
  rw [htaylor]
  have h1 : 0 < c0B + c1B * z + (1 / 4) * z ^ 2 := lt_of_lt_of_le hlb_pos hcomp
  have h2 : c0B + c1B * z + (1 / 4) * z ^ 2 ≤ c0B + c1B * z + (c2B + c3B * z + 6 * z ^ 2) * z ^ 2 :=
    add_le_add (le_refl _) hmul
  exact lt_of_lt_of_le h1 h2

/-- Pure polynomial contradiction for `m4_voronoi_slab_no_unit_pair` at `r = 3/8`:
    for `x4, y4 ∈ [-1/2, 3/20]`, `Q = q1 + q2`, `D = q1 - q2`, `q1 + x4² ≤ 3/8`, `q2 + y4² ≤ 3/8`,
    `L2 = 1 - (x4 - y4)²`, `2Q ≥ L2`:
    `Q² > 24 * ((c1*q1 + c2*q2)*(c1 + c2) - c1*c2*L2)`. -/
lemma m4_voronoi_slab_poly (x4 y4 q1 q2 : ℝ)
    (hx_lo : -(1 / 2) ≤ x4) (hx_hi : x4 ≤ 3 / 20)
    (hy_lo : -(1 / 2) ≤ y4) (hy_hi : y4 ≤ 3 / 20)
    (hq1_nn : 0 ≤ q1) (hq2_nn : 0 ≤ q2)
    (hq1_hi : q1 + x4 ^ 2 ≤ 3 / 8) (hq2_hi : q2 + y4 ^ 2 ≤ 3 / 8)
    (hQ_lo : 1 - (x4 - y4) ^ 2 ≤ 2 * (q1 + q2)) :
    24 * ((((5 / 8 - x4 ^ 2 - q1) / 2) * q1 + ((5 / 8 - y4 ^ 2 - q2) / 2) * q2) *
          (((5 / 8 - x4 ^ 2 - q1) / 2) + ((5 / 8 - y4 ^ 2 - q2) / 2)) -
          ((5 / 8 - x4 ^ 2 - q1) / 2) * ((5 / 8 - y4 ^ 2 - q2) / 2) * (1 - (x4 - y4) ^ 2)) <
    (q1 + q2) ^ 2 := by
  set Q := q1 + q2
  set D := q1 - q2
  set u := (x4 - y4) ^ 2
  set w := (x4 + y4) ^ 2
  set A := x4 ^ 2 + y4 ^ 2
  set B := x4 ^ 2 - y4 ^ 2
  set L2 := 1 - u
  set S := (5 / 4 - Q - A) / 2
  set E := (-B - D) / 2
  set y := 3 / 2 - 2 * Q - w
  have hA : A = (u + w) / 2 := by dsimp only [A, u, w]; ring
  have hB2 : B ^ 2 = u * w := by dsimp only [B, u, w]; ring
  have hS_eq : S = (1 - u + y) / 4 := by dsimp only [S, y]; rw [hA]; ring
  have hy_ge_u : u ≤ y := by dsimp only [y, Q, u, w]; nlinarith only [hq1_hi, hq2_hi]
  have h4S : 4 * S - L2 = y := by dsimp only [S, L2, y]; rw [hA]; ring
  -- 1-line D-elimination SOS identity:
  -- 4 * ((c1*q1 + c2*q2)*(c1+c2) - c1*c2*L2) = S^2*(2Q - L2) + 2*S*E*D + E^2*L2
  have hLHS4 : 4 * ((((5 / 8 - x4 ^ 2 - q1) / 2) * q1 + ((5 / 8 - y4 ^ 2 - q2) / 2) * q2) *
          (((5 / 8 - x4 ^ 2 - q1) / 2) + ((5 / 8 - y4 ^ 2 - q2) / 2)) -
          ((5 / 8 - x4 ^ 2 - q1) / 2) * ((5 / 8 - y4 ^ 2 - q2) / 2) * (1 - (x4 - y4) ^ 2)) =
      S ^ 2 * (2 * Q - L2) + 2 * S * E * D + E ^ 2 * L2 := by
    dsimp only [Q, D, u, A, B, L2, S, E]; ring
  -- First handle Case 1: Q ≥ 9/20 (where 6 * S^2 * (2*(Q+A) - 1) ≤ 3/16 < 81/400 ≤ Q^2)!
  by_cases hQ_big : 9 / 20 ≤ Q
  · set T := Q + A
    have hT_hi : T ≤ 3 / 4 := by dsimp only [T, Q, A]; linarith only [hq1_hi, hq2_hi]
    have hT_lo : 1 / 2 ≤ T := by
      have : 0 ≤ w := sq_nonneg _
      dsimp only [T]; rw [hA]; linarith only [hQ_lo, this]
    -- Show 4*LHS ≤ S^2 * (2*T - 1) using 4*S - L2 = y ≥ u ≥ 0!
    have hD_elim : 4 * (S ^ 2 * (2 * Q - L2) + 2 * S * E * D + E ^ 2 * L2) ≤ 4 * (S ^ 2 * (2 * T - 1)) := by
      by_cases hy0 : y = 0
      · have hu0 : u = 0 := le_antisymm (by linarith only [hy_ge_u, hy0]) (sq_nonneg _)
        have hB0 : B = 0 := by
          have : B ^ 2 = 0 := by rw [hB2, hu0, zero_mul]
          exact sq_eq_zero_iff.mp this
        have h4S0 : 4 * S = L2 := by linarith only [h4S, hy0]
        have hquad : 4 * (2 * S * E * D + E ^ 2 * L2) = 0 := by
          have : 4 * (2 * S * E * D + E ^ 2 * L2) = -(4 * S - L2) * D ^ 2 := by
            dsimp only [E]; rw [hB0]; ring
          rw [this, h4S, hy0]; ring
        have hT_ge : 2 * Q - L2 ≤ 2 * T - 1 := by
          have : 0 ≤ w := sq_nonneg _
          dsimp only [T, L2]; rw [hA]; linarith only [this]
        have hS2_nn : 0 ≤ S ^ 2 := sq_nonneg _
        nlinarith only [hquad, hT_ge, hS2_nn]
      · have hy_pos : 0 < y := lt_of_le_of_ne (le_trans (sq_nonneg _) hy_ge_u) (Ne.symm hy0)
        have hsos : y * (S ^ 2 * (2 * Q - L2) + 2 * S * E * D + E ^ 2 * L2) +
            ((y * D - (L2 - 2 * S) * B) ^ 2) / 4 =
            S ^ 2 * (y * (2 * Q - L2) + B ^ 2) := by
          have hL2 : L2 = 4 * S - y := by linarith only [h4S]
          rw [hL2]; dsimp only [E]; ring
        have hsq_nn : 0 ≤ ((y * D - (L2 - 2 * S) * B) ^ 2) / 4 := by positivity
        have hnum : y * (2 * Q - L2) + B ^ 2 ≤ y * (2 * T - 1) := by
          have h1 : y * (2 * T - 1) - (y * (2 * Q - L2) + B ^ 2) = (y - u) * w := by
            dsimp only [T, L2]; rw [hA, hB2]; ring
          have h2 : 0 ≤ (y - u) * w := mul_nonneg (by linarith only [hy_ge_u]) (sq_nonneg _)
          linarith only [h1, h2]
        have hmul : y * (S ^ 2 * (2 * Q - L2) + 2 * S * E * D + E ^ 2 * L2) ≤ y * (S ^ 2 * (2 * T - 1)) := by
          have := mul_le_mul_of_nonneg_left hnum (sq_nonneg S)
          linarith only [hsos, hsq_nn, this]
        have hle := le_of_mul_le_mul_left hmul hy_pos
        linarith only [hle]
    -- Now 6 * S^2 * (2T - 1) = (3/2) * (5/4 - T)^2 * (2T - 1) ≤ 3/16 < 81/400 ≤ Q^2!
    have hcub : 6 * (S ^ 2 * (2 * T - 1)) ≤ 3 / 16 := by
      have hS_T : S = (5 / 4 - T) / 2 := by dsimp only [S, T]; ring
      have hfac : 3 / 16 - 6 * (((5 / 4 - T) / 2) ^ 2 * (2 * T - 1)) =
          3 * (3 / 4 - T) ^ 2 * (3 / 2 - T) := by ring
      have hnn : 0 ≤ 3 * (3 / 4 - T) ^ 2 * (3 / 2 - T) := by
        have : 0 ≤ 3 / 2 - T := by linarith only [hT_hi]
        positivity
      rw [hS_T]; linarith only [hfac, hnn]
    have hQ2 : (81 / 400 : ℝ) ≤ Q ^ 2 := by nlinarith only [hQ_big]
    linarith only [hLHS4, hD_elim, hcub, hQ2]
  · -- Case 2: Q < 9/20. Then u ≥ 1 - 2Q > 1/10, so y ≥ u > 0!
    push Not at hQ_big
    have hu_lo : 1 / 10 < u := by dsimp only [Q, u] at hQ_lo hQ_big ⊢; linarith only [hQ_lo, hQ_big]
    have hy_pos : 0 < y := by linarith only [hu_lo, hy_ge_u]
    -- Exact D-elimination: y * (4*LHS) ≤ S^2 * (y*(2Q - L2) + B^2) = S^2 * (y*(2Q - 1) + u*(3/2 - 2Q))!
    have hsos : y * (S ^ 2 * (2 * Q - L2) + 2 * S * E * D + E ^ 2 * L2) +
        ((y * D - (L2 - 2 * S) * B) ^ 2) / 4 =
        S ^ 2 * (y * (2 * Q - 1) + u * (3 / 2 - 2 * Q)) := by
      have hL2 : L2 = 4 * S - y := by linarith only [h4S]
      have h2 : y * (2 * Q - L2) + B ^ 2 = y * (2 * Q - 1) + u * (3 / 2 - 2 * Q) := by
        dsimp only [L2, y]; rw [hB2]; ring
      have h3 : y * (S ^ 2 * (2 * Q - L2) + 2 * S * E * D + E ^ 2 * L2) +
          ((y * D - (L2 - 2 * S) * B) ^ 2) / 4 =
          S ^ 2 * (y * (2 * Q - L2) + B ^ 2) := by
        rw [hL2]; dsimp only [E]; ring
      rw [h3, h2]
    have hsq_nn : 0 ≤ ((y * D - (L2 - 2 * S) * B) ^ 2) / 4 := by positivity
    -- Suffices to show P := y * Q^2 - 6 * S^2 * (y*(2Q - 1) + u*(3/2 - 2Q)) > 0!
    suffices hP_pos : 0 < y * Q ^ 2 - 6 * S ^ 2 * (y * (2 * Q - 1) + u * (3 / 2 - 2 * Q)) by
      have h1 : 6 * (y * (S ^ 2 * (2 * Q - L2) + 2 * S * E * D + E ^ 2 * L2)) < y * Q ^ 2 := by
        linarith only [hsos, hsq_nn, hP_pos]
      have h2 : y * (24 * ((((5 / 8 - x4 ^ 2 - q1) / 2) * q1 + ((5 / 8 - y4 ^ 2 - q2) / 2) * q2) *
          (((5 / 8 - x4 ^ 2 - q1) / 2) + ((5 / 8 - y4 ^ 2 - q2) / 2)) -
          ((5 / 8 - x4 ^ 2 - q1) / 2) * ((5 / 8 - y4 ^ 2 - q2) / 2) * (1 - (x4 - y4) ^ 2))) < y * Q ^ 2 := by
        have heq : y * (24 * ((((5 / 8 - x4 ^ 2 - q1) / 2) * q1 + ((5 / 8 - y4 ^ 2 - q2) / 2) * q2) *
            (((5 / 8 - x4 ^ 2 - q1) / 2) + ((5 / 8 - y4 ^ 2 - q2) / 2)) -
            ((5 / 8 - x4 ^ 2 - q1) / 2) * ((5 / 8 - y4 ^ 2 - q2) / 2) * (1 - (x4 - y4) ^ 2))) =
            6 * (y * (4 * ((((5 / 8 - x4 ^ 2 - q1) / 2) * q1 + ((5 / 8 - y4 ^ 2 - q2) / 2) * q2) *
            (((5 / 8 - x4 ^ 2 - q1) / 2) + ((5 / 8 - y4 ^ 2 - q2) / 2)) -
            ((5 / 8 - x4 ^ 2 - q1) / 2) * ((5 / 8 - y4 ^ 2 - q2) / 2) * (1 - (x4 - y4) ^ 2)))) := by ring
        rw [heq, hLHS4]; exact h1
      exact lt_of_mul_lt_mul_left h2 (le_of_lt hy_pos)
    -- Let d = |x4 - y4|. Then d ∈ [31/100, 13/20], u = d^2, and w ≤ (1 - d)^2!
    set d := |x4 - y4|
    have hd_sq : d ^ 2 = u := sq_abs (x4 - y4)
    have hd_hi : d ≤ 13 / 20 := by
      dsimp only [d]; rw [abs_le]; constructor <;> linarith only [hx_lo, hx_hi, hy_lo, hy_hi]
    have hd_lo : 31 / 100 ≤ d := by
      have hnn : 0 ≤ d := abs_nonneg _
      nlinarith only [hd_sq, hu_lo, hnn]
    have hw_hi : w ≤ (1 - d) ^ 2 := by
      have habs : |x4 + y4| ≤ 1 - d := by
        dsimp only [d]; rw [abs_le]
        rcases le_total y4 x4 with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          constructor <;> linarith only [hx_lo, hx_hi, hy_lo, hy_hi]
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          constructor <;> linarith only [hx_lo, hx_hi, hy_lo, hy_hi]
      have h1d : 0 ≤ 1 - d := by linarith only [hd_hi]
      have hsq : |x4 + y4| ^ 2 ≤ (1 - d) ^ 2 := by nlinarith only [habs, abs_nonneg (x4 + y4), h1d]
      simpa only [sq_abs] using hsq
    set y0 := 3 / 2 - 2 * Q - (1 - d) ^ 2
    have hy_ge_y0 : y0 ≤ y := by dsimp only [y, y0]; linarith only [hw_hi]
    -- Monotonicity in y: P(y) - P(y0) ≥ 0 since dP/dy > 0 on [y0, y]!
    -- Actually P(y) = y*Q^2 - (3/8)*(1 - u + y)^2 * (y*(2Q - 1) + u*(3/2 - 2Q)) is a cubic in y;
    -- let us show P(y) ≥ P(y0) directly by factoring (y - y0)!
    have hP_mono : y0 * Q ^ 2 - (3 / 8) * (1 - u + y0) ^ 2 * (y0 * (2 * Q - 1) + u * (3 / 2 - 2 * Q)) ≤
        y * Q ^ 2 - 6 * S ^ 2 * (y * (2 * Q - 1) + u * (3 / 2 - 2 * Q)) := by
      rw [hS_eq]
      have h6 : 6 * ((1 - u + y) / 4) ^ 2 = (3 / 8) * (1 - u + y) ^ 2 := by ring
      rw [h6]
      set δ := y - y0
      have hδ_nn : 0 ≤ δ := by linarith only [hy_ge_y0]
      have hdiff : ∀ (y_ v_ Q_ u_ : ℝ),
          (y_ * Q_ ^ 2 - (3 / 8) * (1 - u_ + y_) ^ 2 * (y_ * (2 * Q_ - 1) + u_ * (3 / 2 - 2 * Q_))) -
          (v_ * Q_ ^ 2 - (3 / 8) * (1 - u_ + v_) ^ 2 * (v_ * (2 * Q_ - 1) + u_ * (3 / 2 - 2 * Q_))) =
          (y_ - v_) * (Q_ ^ 2 + (3 / 8) * (1 - 2 * Q_) * ((1 - u_ + y_) ^ 2 + (1 - u_ + y_) * (1 - u_ + v_) + (1 - u_ + v_) ^ 2) -
               (3 / 8) * ((1 - u_ + y_) + (1 - u_ + v_)) * ((1 - 2 * Q_) + u_ / 2)) :=
        fun y_ v_ Q_ u_ => by ring
      suffices 0 ≤ (y * Q ^ 2 - (3 / 8) * (1 - u + y) ^ 2 * (y * (2 * Q - 1) + u * (3 / 2 - 2 * Q))) -
          (y0 * Q ^ 2 - (3 / 8) * (1 - u + y0) ^ 2 * (y0 * (2 * Q - 1) + u * (3 / 2 - 2 * Q))) by
        linarith only [this]
      rw [hdiff y y0 Q u]
      refine mul_nonneg hδ_nn ?_
      have hQ_ge : (1 - u) / 2 ≤ Q := by dsimp only [Q, u] at hQ_lo ⊢; linarith only [hQ_lo]
      have hu_hi : u ≤ 169 / 400 := by nlinarith only [hd_sq, hd_hi, hd_lo]
      have hy_hi : y ≤ 3 / 2 - 2 * Q := by
        have : 0 ≤ w := sq_nonneg _; dsimp only [y]; linarith only [this]
      have hy0_gt : u ≤ y0 := by
        have h1 : y0 - u = 1 / 2 + 2 * d - 2 * d ^ 2 - 2 * Q := by dsimp only [y0]; rw [← hd_sq]; ring
        have h2 : (9 / 10 : ℝ) ≤ 1 / 2 + 2 * d - 2 * d ^ 2 := by
          have : 1 / 2 + 2 * d - 2 * d ^ 2 - 9 / 10 = 2 * (d - 1 / 4) * (3 / 4 - d) - 1 / 40 := by ring
          nlinarith only [hd_lo, hd_hi]
        linarith only [h1, h2, hQ_big]
      set A1 := 1 - u + y
      set A0 := 1 - u + y0
      have hA0_lo : 1 ≤ A0 := by dsimp only [A0]; linarith only [hy0_gt]
      have hA1_lo : 1 ≤ A1 := by dsimp only [A1]; linarith only [hy_ge_u]
      have hA1_hi : A1 ≤ 3 / 2 := by dsimp only [A1]; linarith only [hy_hi, hQ_ge]
      have hA0_hi : A0 ≤ 3 / 2 := by dsimp only [A0, A1] at hA1_hi ⊢; linarith only [hy_ge_y0, hA1_hi]
      have h34 : (3 / 4 : ℝ) * (A1 + A0) ^ 2 ≤ A1 ^ 2 + A1 * A0 + A0 ^ 2 := by
        nlinarith only [sq_nonneg (A1 - A0)]
      have h12Q : (1 / 10 : ℝ) ≤ 1 - 2 * Q := by linarith only [hQ_big]
      have hAsum_lo : (2 : ℝ) ≤ A1 + A0 := by linarith only [hA0_lo, hA1_lo]
      have hAsum_hi : A1 + A0 ≤ 3 := by linarith only [hA0_hi, hA1_hi]
      have hterm : (3 / 8) * (1 - 2 * Q) * (A1 ^ 2 + A1 * A0 + A0 ^ 2) -
          (3 / 8) * (A1 + A0) * ((1 - 2 * Q) + u / 2) ≥
          (3 / 8) * (A1 + A0) * ((1 - 2 * Q - u) / 2) := by
        have hmul : (3 / 8) * (1 - 2 * Q) * ((3 / 4) * (A1 + A0) ^ 2) ≤
            (3 / 8) * (1 - 2 * Q) * (A1 ^ 2 + A1 * A0 + A0 ^ 2) :=
          mul_le_mul_of_nonneg_left h34 (by linarith only [h12Q])
        have hlin : (3 / 2 : ℝ) * (1 - 2 * Q) ≤ (3 / 4) * (1 - 2 * Q) * (A1 + A0) := by
          nlinarith only [h12Q, hAsum_lo]
        have hmul2 : (3 / 8) * (A1 + A0) * ((3 / 2) * (1 - 2 * Q)) ≤
            (3 / 8) * (A1 + A0) * ((3 / 4) * (1 - 2 * Q) * (A1 + A0)) :=
          mul_le_mul_of_nonneg_left hlin (by linarith only [hAsum_lo])
        have heq1 : (3 / 8) * (A1 + A0) * ((3 / 4) * (1 - 2 * Q) * (A1 + A0)) =
            (3 / 8) * (1 - 2 * Q) * ((3 / 4) * (A1 + A0) ^ 2) := by ring
        have heq2 : (3 / 8) * (A1 + A0) * ((3 / 2) * (1 - 2 * Q)) -
            (3 / 8) * (A1 + A0) * ((1 - 2 * Q) + u / 2) =
            (3 / 8) * (A1 + A0) * ((1 - 2 * Q - u) / 2) := by ring
        linarith only [hmul, hmul2, heq1, heq2]
      have hneg : 1 - 2 * Q - u ≤ 0 := by linarith only [hQ_ge]
      have hprod_lb : (9 / 16 : ℝ) * (1 - 2 * Q - u) ≤ (3 / 8) * (A1 + A0) * ((1 - 2 * Q - u) / 2) := by
        nlinarith only [hneg, hAsum_hi]
      have hcomp : Q ^ 2 + (9 / 16 : ℝ) * (1 - 2 * Q - u) = (Q - 9 / 16) ^ 2 + 63 / 256 - (9 / 16) * u := by ring
      have hsq_lb : (81 / 6400 : ℝ) ≤ (Q - 9 / 16) ^ 2 := by nlinarith only [hQ_big]
      dsimp only [A1, A0] at hterm hprod_lb
      linarith only [hterm, hprod_lb, hcomp, hsq_lb, hu_hi]
    -- Now prove P0(d, Q) := y0 * Q^2 - (3/8)*(1 - d^2 + y0)^2 * (y0*(2Q-1) + d^2*(3/2-2Q)) > 0!
    suffices hP0 : 0 < y0 * Q ^ 2 - (3 / 8) * (1 - u + y0) ^ 2 * (y0 * (2 * Q - 1) + u * (3 / 2 - 2 * Q)) by
      linarith only [hP_mono, hP0]
    rw [← hd_sq]
    dsimp only [y0]
    by_cases hd_half : d ≤ 1 / 2
    · exact m4_branchA_pos d Q hd_lo hd_half hQ_big
    · push Not at hd_half
      exact m4_branchB_pos d Q hd_half hd_hi hQ_big

/-- **Voronoi Slab No-Unit-Pair Theorem at `r = 3/8`:**
    Each of the 4 Voronoi cells `C_k ∩ {x₄ ∈ [-1/2, 3/20]}` contains NO unit-distance pair. -/
theorem m4_voronoi_slab_no_unit_pair (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = 3 / 8)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1)
    (k : Fin 4) (u v : Fin 3 → ℝ) (x4 y4 : ℝ)
    (hx_cell : voronoiCell3 p k u) (hy_cell : voronoiCell3 p k v)
    (hx_ball : normSq3 u + x4 ^ 2 ≤ 3 / 8) (hy_ball : normSq3 v + y4 ^ 2 ≤ 3 / 8)
    (hx_lo : -(1 / 2) ≤ x4) (hx_hi : x4 ≤ 3 / 20)
    (hy_lo : -(1 / 2) ≤ y4) (hy_hi : y4 ≤ 3 / 20)
    (hu : ∀ i, distSq3 u (p i) + x4 ^ 2 ≤ 1)
    (hv : ∀ i, distSq3 v (p i) + y4 ^ 2 ≤ 1) :
    distSq3 u v + (x4 - y4) ^ 2 ≠ 1 := by
  intro hunit
  have hiso := (m4_extremal_iso p lam hlam hsum hzero hnorm hdiam).1
  have hu_ub := voronoi3_Phi_upper p lam (3 / 8) hlam hsum hzero hnorm k u x4 hx_cell hu
  have hv_ub := voronoi3_Phi_upper p lam (3 / 8) hlam hsum hzero hnorm k v y4 hy_cell hv
  let c1 := (5 / 8 - x4 ^ 2 - normSq3 u) / 2
  let c2 := (5 / 8 - y4 ^ 2 - normSq3 v) / 2
  let z : Fin 3 → ℝ := fun c => c1 * u c + c2 * v c
  have hsum_le : (1 / 8) * (normSq3 u + normSq3 v) ≤ dot3 z (p k) := by
    have hz : dot3 z (p k) = c1 * dot3 u (p k) + c2 * dot3 v (p k) := by
      unfold dot3; dsimp only [z]; ring
    rw [hiso u] at hu_ub; rw [hiso v] at hv_ub
    dsimp only [c1, c2] at hz
    linarith only [hu_ub, hv_ub, hz]
  have hnn : 0 ≤ (1 / 8 : ℝ) * (normSq3 u + normSq3 v) :=
    mul_nonneg (by norm_num) (add_nonneg (normSq3_nonneg u) (normSq3_nonneg v))
  have hsq : ((1 / 8) * (normSq3 u + normSq3 v)) ^ 2 ≤ normSq3 z * (3 / 8) := by
    calc ((1 / 8) * (normSq3 u + normSq3 v)) ^ 2
        ≤ (dot3 z (p k)) ^ 2 := by nlinarith only [hsum_le, hnn]
      _ ≤ normSq3 z * normSq3 (p k) := dot3_sq_le z (p k)
      _ = normSq3 z * (3 / 8) := by rw [hnorm k]
  have hdot : 2 * dot3 u v = normSq3 u + normSq3 v - (1 - (x4 - y4) ^ 2) := by
    have h1 := distSq3_expand u v; linarith only [h1, hunit]
  have hnz : normSq3 z = (c1 * normSq3 u + c2 * normSq3 v) * (c1 + c2) -
      c1 * c2 * (1 - (x4 - y4) ^ 2) := by
    have h1 : normSq3 z = c1 ^ 2 * normSq3 u + c1 * c2 * (2 * dot3 u v) + c2 ^ 2 * normSq3 v := by
      unfold normSq3 dot3; dsimp only [z]; ring
    rw [h1, hdot]; ring
  have hQ_lo : 1 - (x4 - y4) ^ 2 ≤ 2 * (normSq3 u + normSq3 v) := by
    have h1 : 0 ≤ normSq3 (fun c => u c + v c) := normSq3_nonneg _
    have h2 : normSq3 (fun c => u c + v c) + distSq3 u v = 2 * normSq3 u + 2 * normSq3 v := by
      unfold normSq3 distSq3 dot3; ring
    linarith only [h1, h2, hunit]
  have hpoly := m4_voronoi_slab_poly x4 y4 (normSq3 u) (normSq3 v)
    hx_lo hx_hi hy_lo hy_hi (normSq3_nonneg u) (normSq3_nonneg v) hx_ball hy_ball hQ_lo
  rw [hnz] at hsq
  dsimp only [c1, c2] at hsq
  linarith only [hsq, hpoly]

/-- **Main Analytic `m = 4` Extremal Theorem (`4 Voronoi cells + 1 Cap`):**
    Every set `K ⊂ ℝ⁴` of diameter `≤ 1` with 4 contacts `p₀..p₃ ∈ ℝ³ × {0}` on `S²(√(3/8))`
    and `0 ∈ conv(p₀..p₃)` (after flipping `x₄ → -x₄` if needed so `x₄ ≥ -1/2`) admits a
    5-part partition (`C₀, C₁, C₂, C₃` on `x₄ ≤ 3/20`, plus `Cap = {x₄ ≥ 3/20}`) with NO
    unit-distance pair in any part. -/
theorem borsuk4_m4_extremal (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = 3 / 8)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1) :
    ∀ x y : (Fin 3 → ℝ) × ℝ,
      normSq3 x.1 + x.2 ^ 2 ≤ 3 / 8 →
      normSq3 y.1 + y.2 ^ 2 ≤ 3 / 8 →
      -(1 / 2) ≤ x.2 → -(1 / 2) ≤ y.2 →
      (∀ i, distSq3 x.1 (p i) + x.2 ^ 2 ≤ 1) →
      (∀ i, distSq3 y.1 (p i) + y.2 ^ 2 ≤ 1) →
      ((3 / 20 ≤ x.2 ∧ 3 / 20 ≤ y.2) ∨
       (x.2 ≤ 3 / 20 ∧ y.2 ≤ 3 / 20 ∧ ∃ k : Fin 4, voronoiCell3 p k x.1 ∧ voronoiCell3 p k y.1)) →
      distSq3 x.1 y.1 + (x.2 - y.2) ^ 2 ≠ 1 := by
  intro x y hxb hyb hxl hyl hxd hyd hsame
  rcases hsame with ⟨hxc, hyc⟩ | ⟨hxh, hyh, k, hxk, hyk⟩
  · exact m4_cap_no_unit_pair p lam hlam hsum hzero hnorm hdiam x.1 y.1 x.2 y.2
      hxb hyb hxc hyc hxd hyd
  · exact m4_voronoi_slab_no_unit_pair p lam hlam hsum hzero hnorm hdiam k x.1 y.1 x.2 y.2
      hxk hyk hxb hyb hxl hxh hyl hyh hxd hyd

/-!
## Analytic `m = 4` Interval Theorem for `r ∈ [1863/5000, 3/8]` (`[0.3726, 0.375]`)

Using ONLY the two-sided second-moment sandwich `(3r - 1) ‖u‖² ≤ Φ₃(u) ≤ (1/2 - r) ‖u‖²`
(proved purely via the 3D ABPR trace identity, zero spectral theorem, zero grids):
1. `second_moment3_lower`: `(3r - 1) ‖u‖² ≤ Φ₃(u)` for all `u ∈ ℝ³`.
2. `PhiB3_neg_lower`: polarization lower bound
   `-(r - 1/4) ⟨u, v⟩ - ((3/4 - 2r)/2) (‖u‖² + ‖v‖²) ≤ -ΦB₃(u, v)`.
3. `m4_cap_no_unit_pair_interval`: for all `r ∈ [1863/5000, 3/8]`, the cap `{x₄ ≥ 37/200}`
   contains NO unit-distance pair.
4. `m4_voronoi_slab_no_unit_pair_interval`: for all `r ∈ [1863/5000, 3/8]`, each of the 4
   Voronoi cells `C_k ∩ {x₄ ∈ [-1/2, 37/200]}` contains NO unit-distance pair (using `z = u + v`,
   Cauchy–Schwarz elimination of `‖u‖² - ‖v‖²`, a 1-line rational bound on `2√(A₁ A₂)`, and
   degree-8 Bernstein certificates).
5. `borsuk4_m4_interval`: 5-part partition (`4 Voronoi cells + 1 Cap`) for EVERY `m = 4`
   contact tetrahedron on `S²(√r)` across the entire continuous interval `r ∈ [1863/5000, 3/8]`.
-/

/-- **3D Second-Moment Lower Bound:** For 4 contacts `p₀..p₃ ∈ ℝ³` on `S²(√r)` with
    `∑ λᵢ pᵢ = 0` and `‖pᵢ - pⱼ‖² ≤ 1`, `(3r - 1) ‖u‖² ≤ Φ₃(u)` for every `u ∈ ℝ³`. -/
lemma second_moment3_lower (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1)
    (u : Fin 3 → ℝ) :
    (3 * r - 1) * normSq3 u ≤ Phi3 p lam u := by
  by_cases hu : normSq3 u = 0
  · rw [hu, mul_zero]; exact Phi3_nonneg p lam hlam u
  · have hu_pos : 0 < normSq3 u := lt_of_le_of_ne (normSq3_nonneg u) (Ne.symm hu)
    let s := Real.sqrt (normSq3 u)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
    have hs_sq : s ^ 2 = normSq3 u := Real.sq_sqrt (le_of_lt hu_pos)
    let e : Fin 3 → ℝ := fun c => u c / s
    have he_norm : normSq3 e = 1 := by
      have : normSq3 e = normSq3 u / s ^ 2 := by unfold normSq3 dot3; dsimp only [e]; ring
      rw [this, hs_sq, div_self (ne_of_gt hu_pos)]
    have hlb : 3 * r - 1 ≤ Phi3 p lam e := by
      let proj : Fin 3 → Fin 3 → ℝ := fun c j => (if c = j then (1 : ℝ) else 0) - e c * e j
      have hpn : ∑ c : Fin 3, normSq3 (proj c) = 2 := by
        have h1 : ∀ c : Fin 3, normSq3 (proj c) = 1 - (e c) ^ 2 := by
          intro c; fin_cases c <;> (
            unfold normSq3 dot3 at he_norm ⊢; dsimp only [proj]; simp; nlinarith only [he_norm])
        simp_rw [h1, Fin.sum_univ_three]; unfold normSq3 dot3 at he_norm; linarith only [he_norm]
      have hpP : ∑ c : Fin 3, Phi3 p lam (proj c) = r - Phi3 p lam e := by
        have h1 : ∀ i : Fin 4, ∑ c : Fin 3, (dot3 (proj c) (p i)) ^ 2 = normSq3 (p i) - (dot3 e (p i)) ^ 2 := by
          intro i; rw [Fin.sum_univ_three]; unfold normSq3 dot3 at he_norm ⊢; dsimp only [proj]; simp
          set a := e 0 * p i 0 + e 1 * p i 1 + e 2 * p i 2
          have hring : (p i 0 - e 0 * a) ^ 2 + (p i 1 - e 1 * a) ^ 2 + (p i 2 - e 2 * a) ^ 2 =
              (p i 0 * p i 0 + p i 1 * p i 1 + p i 2 * p i 2) - a ^ 2 +
              (e 0 * e 0 + e 1 * e 1 + e 2 * e 2 - 1) * a ^ 2 := by dsimp only [a]; ring
          have hd0 : (1 - e 0 * e 0) * p i 0 + -(e 0 * e 1 * p i 1) + -(e 0 * e 2 * p i 2) = p i 0 - e 0 * a := by
            dsimp only [a]; ring
          have hd1 : -(e 1 * e 0 * p i 0) + (1 - e 1 * e 1) * p i 1 + -(e 1 * e 2 * p i 2) = p i 1 - e 1 * a := by
            dsimp only [a]; ring
          have hd2 : -(e 2 * e 0 * p i 0) + -(e 2 * e 1 * p i 1) + (1 - e 2 * e 2) * p i 2 = p i 2 - e 2 * a := by
            dsimp only [a]; ring
          rw [hd0, hd1, hd2, hring, he_norm]; ring
        unfold Phi3; rw [Finset.sum_comm]
        have h2 : ∑ i : Fin 4, ∑ c : Fin 3, lam i * (dot3 (proj c) (p i)) ^ 2 =
            ∑ i : Fin 4, lam i * (normSq3 (p i) - (dot3 e (p i)) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, h1 i]
        rw [h2]; simp_rw [hnorm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]; ring
      have hle := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
        second_moment3_upper p lam r hlam hsum hzero hnorm hdiam (proj c)
      rw [hpP, ← Finset.mul_sum, hpn] at hle
      linarith only [hle]
    have hscale : Phi3 p lam u = normSq3 u * Phi3 p lam e := by
      unfold Phi3; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : dot3 u (p i) = s * dot3 e (p i) := by
        unfold dot3; dsimp only [e]; field_simp [ne_of_gt hs_pos]
      rw [this, mul_pow, hs_sq]; ring
    rw [hscale]
    nlinarith only [hlb, hu_pos]

/-- **Polarization Lower Bound on `-ΦB₃(u, v)`:**
    From `(3r - 1) ‖w‖² ≤ Φ₃(w) ≤ (1/2 - r) ‖w‖²`, polarization gives
    `-(r - 1/4) ⟨u, v⟩ - ((3/4 - 2r)/2) (‖u‖² + ‖v‖²) ≤ -ΦB₃(u, v)` with zero spectral theorem. -/
lemma PhiB3_neg_lower (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1)
    (u v : Fin 3 → ℝ) :
    -(r - 1 / 4) * dot3 u v - ((3 / 4 - 2 * r) / 2) * (normSq3 u + normSq3 v) ≤
      -PhiB3 p lam u v := by
  let upv : Fin 3 → ℝ := fun c => u c + v c
  let umv : Fin 3 → ℝ := fun c => u c - v c
  have hup := second_moment3_upper p lam r hlam hsum hzero hnorm hdiam upv
  have hlo := second_moment3_lower p lam r hlam hsum hzero hnorm hdiam umv
  have hpolP : 4 * PhiB3 p lam u v = Phi3 p lam upv - Phi3 p lam umv := by
    unfold PhiB3 Phi3
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : dot3 upv (p i) = dot3 u (p i) + dot3 v (p i) := by unfold dot3; dsimp only [upv]; ring
    have h2 : dot3 umv (p i) = dot3 u (p i) - dot3 v (p i) := by unfold dot3; dsimp only [umv]; ring
    rw [h1, h2]; ring
  have hpolN : normSq3 upv - normSq3 umv = 4 * dot3 u v := by
    unfold normSq3 dot3; dsimp only [upv, umv]; ring
  have hparN : normSq3 upv + normSq3 umv = 2 * (normSq3 u + normSq3 v) := by
    unfold normSq3 dot3; dsimp only [upv, umv]; ring
  have hcomb : (1 / 2 - r) * normSq3 upv - (3 * r - 1) * normSq3 umv =
      (r - 1 / 4) * (normSq3 upv - normSq3 umv) +
      (3 / 4 - 2 * r) * (normSq3 upv + normSq3 umv) := by ring
  rw [hpolN, hparN] at hcomb
  linarith only [hup, hlo, hpolP, hcomb]

/-- **Cap No-Unit-Pair Theorem on `[1863/5000, 3/8]`:**
    For all `r ∈ [1863/5000, 3/8]`, no two points `(u, x₄), (v, y₄)` in `H₄ ∩ {x₄ ≥ 37/200}`
    are at distance `1`. -/
theorem m4_cap_no_unit_pair_interval (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hr_lo : 1863 / 5000 ≤ r) (hr_hi : r ≤ 3 / 8)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1)
    (u v : Fin 3 → ℝ) (x4 y4 : ℝ)
    (hx_ball : normSq3 u + x4 ^ 2 ≤ r)
    (hy_ball : normSq3 v + y4 ^ 2 ≤ r)
    (hx_cap : 37 / 200 ≤ x4) (hy_cap : 37 / 200 ≤ y4)
    (hu : ∀ i, distSq3 u (p i) + x4 ^ 2 ≤ 1)
    (hv : ∀ i, distSq3 v (p i) + y4 ^ 2 ≤ 1) :
    distSq3 u v + (x4 - y4) ^ 2 ≠ 1 := by
  intro hunit
  have hneg := PhiB3_neg_lower p lam r hlam hsum hzero hnorm hdiam u v
  have hbil := bilinear_cap_ineq p lam r hlam hsum hzero hnorm u v x4 y4 hu hv
  set q1 := normSq3 u + x4 ^ 2
  set q2 := normSq3 v + y4 ^ 2
  set Q := q1 + q2
  set s := Q - 1 / 2
  have hdot : 2 * dot3 u v = Q - 2 * x4 * y4 - 1 := by
    have h1 := distSq3_expand u v
    dsimp only [Q, q1, q2]; linarith only [h1, hunit]
  have huv_sum : normSq3 u + normSq3 v = Q - (x4 ^ 2 + y4 ^ 2) := by
    dsimp only [Q, q1, q2]; ring
  have hQ_lo : 1 + (x4 + y4) ^ 2 ≤ 2 * Q := by
    have hnn : 0 ≤ normSq3 (fun c => u c + v c) := normSq3_nonneg _
    have hpar : normSq3 (fun c => u c + v c) + distSq3 u v = 2 * normSq3 u + 2 * normSq3 v := by
      unfold normSq3 distSq3 dot3; ring
    dsimp only [Q, q1, q2]; nlinarith only [hnn, hpar, hunit]
  have hxy_lo : (37 / 200 : ℝ) ^ 2 ≤ x4 * y4 := by nlinarith only [hx_cap, hy_cap]
  have hs_lo : 1369 / 20000 ≤ s := by
    have : 4 * x4 * y4 ≤ (x4 + y4) ^ 2 := by nlinarith only [sq_nonneg (x4 - y4)]
    dsimp only [s]; nlinarith only [hQ_lo, this, hxy_lo]
  have hs_hi : s ≤ 2 * r - 1 / 2 := by dsimp only [s, Q]; linarith only [hx_ball, hy_ball]
  have hamgm : 4 * (1 - r - q1) * (1 - r - q2) ≤ (2 - 2 * r - Q) ^ 2 := by
    dsimp only [Q]; nlinarith only [sq_nonneg (q1 - q2)]
  -- Combine hneg, hbil, hamgm into 16 * (LHS - RHS) ≤ 0:
  have hG_le : 8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s) +
      16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s) ^ 2 ≤ 0 := by
    have h1 : 1 - x4 ^ 2 - r - normSq3 u = 1 - r - q1 := by dsimp only [q1]; ring
    have h2 : 1 - y4 ^ 2 - r - normSq3 v = 1 - r - q2 := by dsimp only [q2]; ring
    have hcomb : -(r - 1 / 4) * dot3 u v - ((3 / 4 - 2 * r) / 2) * (normSq3 u + normSq3 v) ≤
        ((1 - r - q1) / 2) * ((1 - r - q2) / 2) := by
      rw [h1, h2] at hbil; linarith only [hneg, hbil]
    have hsq_xy : 2 * x4 * y4 ≤ x4 ^ 2 + y4 ^ 2 := by nlinarith only [sq_nonneg (x4 - y4)]
    have h34_nn : 0 ≤ 3 / 4 - 2 * r := by linarith only [hr_hi]
    have h12_nn : 0 ≤ 1 / 2 - r := by linarith only [hr_hi]
    have hxy_term : 16 * (1 / 2 - r) * (1369 / 40000) ≤
        16 * (r - 1 / 4) * (x4 * y4) + 8 * (3 / 4 - 2 * r) * (x4 ^ 2 + y4 ^ 2) := by
      have ha : 16 * (3 / 4 - 2 * r) * (x4 * y4) ≤ 8 * (3 / 4 - 2 * r) * (x4 ^ 2 + y4 ^ 2) := by
        nlinarith only [hsq_xy, h34_nn]
      have hb : 16 * (1 / 2 - r) * (1369 / 40000) ≤ 16 * (1 / 2 - r) * (x4 * y4) := by
        nlinarith only [hxy_lo, h12_nn]
      linarith only [ha, hb]
    have hQ_s : Q = 1 / 2 + s := by dsimp only [s]; ring
    have h22 : 2 - 2 * r - Q = 3 / 2 - 2 * r - s := by rw [hQ_s]; ring
    have h16 : 16 * (-(r - 1 / 4) * dot3 u v - ((3 / 4 - 2 * r) / 2) * (normSq3 u + normSq3 v)) ≤
        4 * (1 - r - q1) * (1 - r - q2) := by linarith only [hcomb]
    have h16_lhs : 16 * (-(r - 1 / 4) * dot3 u v - ((3 / 4 - 2 * r) / 2) * (normSq3 u + normSq3 v)) =
        8 * (r - 1 / 4) - 8 * (1 / 2 - r) * Q +
        16 * (r - 1 / 4) * (x4 * y4) + 8 * (3 / 4 - 2 * r) * (x4 ^ 2 + y4 ^ 2) := by
      have hdot8 : 16 * (-(r - 1 / 4) * dot3 u v - ((3 / 4 - 2 * r) / 2) * (normSq3 u + normSq3 v)) =
          -8 * (r - 1 / 4) * (2 * dot3 u v) - 8 * (3 / 4 - 2 * r) * (normSq3 u + normSq3 v) := by ring
      rw [hdot8, hdot, huv_sum]; ring
    rw [h16_lhs, hQ_s] at h16
    rw [h22] at hamgm
    linarith only [h16, hamgm, hxy_term]
  -- Concave quadratic in s on [s0, s1]: (s1 - s0) * G(s) = (s1 - s)*G(s0) + (s - s0)*G(s1) + (s1 - s0)*(s - s0)*(s1 - s) > 0!
  set s0 : ℝ := 1369 / 20000
  set s1 : ℝ := 2 * r - 1 / 2
  set t : ℝ := r - 1863 / 5000
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith only [hr_lo]
  have ht_hi : t ≤ 3 / 1250 := by dsimp only [t]; linarith only [hr_hi]
  have hs10_pos : 0 < s1 - s0 := by dsimp only [s1, s0]; linarith only [hr_lo]
  have hG0_pos : 0 < 8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s0) +
      16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s0) ^ 2 := by
    have heq : 8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s0) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s0) ^ 2 =
        49471 / 400000000 + t * (73727 / 5000 - 4 * t) := by
      dsimp only [s0, t]; ring
    rw [heq]; nlinarith only [ht_nn, ht_hi]
  have hG1_pos : 0 < 8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s1) +
      16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s1) ^ 2 := by
    have heq : 8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s1) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s1) ^ 2 =
        392053 / 12500000 + (38631 / 2500) * t := by
      dsimp only [s1, t]; ring
    rw [heq]; linarith only [ht_nn]
  have hconc : (s1 - s0) * (8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s) +
      16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s) ^ 2) =
      (s1 - s) * (8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s0) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s0) ^ 2) +
      (s - s0) * (8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s1) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s1) ^ 2) +
      (s1 - s0) * (s - s0) * (s1 - s) := by ring
  have hprod_pos : 0 < (s1 - s) * (8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s0) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s0) ^ 2) +
      (s - s0) * (8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s1) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s1) ^ 2) +
      (s1 - s0) * (s - s0) * (s1 - s) := by
    have hnn3 : 0 ≤ (s1 - s0) * (s - s0) * (s1 - s) :=
      mul_nonneg (mul_nonneg (le_of_lt hs10_pos) (by linarith only [hs_lo])) (by linarith only [hs_hi])
    set G0 := 8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s0) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s0) ^ 2
    set G1 := 8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s1) +
        16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s1) ^ 2
    set m := min G0 G1
    have hm_pos : 0 < m := lt_min hG0_pos hG1_pos
    have h1 : (s1 - s) * m ≤ (s1 - s) * G0 :=
      mul_le_mul_of_nonneg_left (min_le_left G0 G1) (by linarith only [hs_hi])
    have h2 : (s - s0) * m ≤ (s - s0) * G1 :=
      mul_le_mul_of_nonneg_left (min_le_right G0 G1) (by linarith only [hs_lo])
    have h3 : (s1 - s) * m + (s - s0) * m = (s1 - s0) * m := by ring
    have h4 : 0 < (s1 - s0) * m := mul_pos hs10_pos hm_pos
    linarith only [h1, h2, h3, h4, hnn3]
  have hprod_le : (s1 - s0) * (8 * (r - 1 / 4) - 8 * (1 / 2 - r) * (1 / 2 + s) +
      16 * (1 / 2 - r) * (1369 / 40000) - (3 / 2 - 2 * r - s) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs10_pos) hG_le
  linarith only [hconc, hprod_pos, hprod_le]

set_option maxHeartbeats 800000 in
/-- Standalone polynomial positivity for Interval Voronoi Branch 1 (`d ∈ [0, 37/100]`). -/
private lemma m4_interval_branch1_pos (d Q : ℝ)
    (hd_lo : 0 ≤ d) (hd_hi : d ≤ 37 / 100)
    (hQ_hi : Q ≤ 3 / 4 - d ^ 2 / 2) :
    0 < (14897 / 100000 : ℝ) * (2 * Q - 17 / 384) ^ 2 -
        (2 * Q - (1 - d ^ 2)) * (6274 / 5000 - d ^ 2 / 2 - Q) ^ 2 := by
  let uB := d / (37 / 100)
  have huB_lo : 0 ≤ uB := by dsimp only [uB]; linarith only [hd_lo]
  have huB_hi : uB ≤ 1 := by dsimp only [uB]; linarith only [hd_hi]
  have huB1 : 0 ≤ 1 - uB := by linarith only [huB_hi]
  have hd_u : d = (37 / 100) * uB := by dsimp only [uB]; ring
  let coeff : ℝ := 14897 / 100000
  let L2 := 1 - d ^ 2
  let A_lo := d ^ 2 / 2
  let E_hi : ℝ := 17 / 384
  let C_hi := 6274 / 5000 - A_lo
  let Q0 := 58 / 100 - (5 / 100) * uB
  let z := Q - Q0
  let c0 := coeff * (2 * Q0 - E_hi) ^ 2 - (2 * Q0 - L2) * (C_hi - Q0) ^ 2
  let c1 := 4 * coeff * (2 * Q0 - E_hi) - 2 * (C_hi - Q0) ^ 2 + 2 * (2 * Q0 - L2) * (C_hi - Q0)
  let c2 := 4 * coeff + 4 * C_hi + L2 - 6 * Q0
  have htaylor : coeff * (2 * Q - E_hi) ^ 2 - (2 * Q - L2) * (C_hi - Q) ^ 2 =
      c0 + c1 * z + (c2 - 2 * z) * z ^ 2 := by
    have hQ : Q = Q0 + z := by dsimp only [z]; ring
    rw [hQ]; dsimp only [c0, c1, c2]; ring
  have hquad_ge : (4 / 5 : ℝ) ≤ c2 - 2 * z := by
    have h1 : c2 - 2 * (3 / 4 - A_lo - Q0) ≤ c2 - 2 * z := by
      dsimp only [z, A_lo]; linarith only [hQ_hi]
    have hbern : c2 - 2 * (3 / 4 - A_lo - Q0) - 4 / 5 =
        (49877 / 25000) * (1 - uB) ^ 2 +
        (52377 / 12500) * uB * (1 - uB) +
        (6004 / 3125) * uB ^ 2 := by
      dsimp only [c2, coeff, C_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    have hnn : 0 ≤ c2 - 2 * (3 / 4 - A_lo - Q0) - 4 / 5 := by rw [hbern]; positivity
    linarith only [h1, hnn]
  let M1 : ℝ := 1 / 5
  have hc1_hi : c1 ≤ M1 := by
    have hbern : M1 - c1 =
        (275920061 / 1200000000) * (1 - uB) ^ 4 +
        (369972461 / 300000000) * uB * (1 - uB) ^ 3 +
        (79500313 / 40000000) * uB ^ 2 * (1 - uB) ^ 2 +
        (346186373 / 300000000) * uB ^ 3 * (1 - uB) +
        (237440783 / 1200000000) * uB ^ 4 := by
      dsimp only [M1, c1, coeff, C_hi, E_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    have : 0 ≤ M1 - c1 := by rw [hbern]; positivity
    linarith only [this]
  have hc1_lo : -M1 ≤ c1 := by
    have hbern : M1 + c1 =
        (204079939 / 1200000000) * (1 - uB) ^ 4 +
        (110027539 / 300000000) * uB * (1 - uB) ^ 3 +
        (16499687 / 40000000) * uB ^ 2 * (1 - uB) ^ 2 +
        (133813627 / 300000000) * uB ^ 3 * (1 - uB) +
        (242559217 / 1200000000) * uB ^ 4 := by
      dsimp only [M1, c1, coeff, C_hi, E_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    have : 0 ≤ M1 + c1 := by rw [hbern]; positivity
    linarith only [this]
  have hc1_sq : c1 ^ 2 ≤ M1 ^ 2 := by
    have h : ∀ x m : ℝ, x ≤ m → -m ≤ x → x ^ 2 ≤ m ^ 2 := fun x m h1 h2 => by nlinarith
    exact h c1 M1 hc1_hi hc1_lo
  have hc0_pos : 0 < c0 - (5 / 16) * M1 ^ 2 := by
    have hbern : c0 - (5 / 16) * M1 ^ 2 =
        (4612088792773 / 46080000000000) * (1 - uB) ^ 6 +
        (4623583212293 / 7680000000000) * uB * (1 - uB) ^ 5 +
        (188044127679547 / 128000000000000) * uB ^ 2 * (1 - uB) ^ 4 +
        (530130866290673 / 288000000000000) * uB ^ 3 * (1 - uB) ^ 3 +
        (475183916807473 / 384000000000000) * uB ^ 4 * (1 - uB) ^ 2 +
        (26937049256703 / 64000000000000) * uB ^ 5 * (1 - uB) +
        (64937785063837 / 1152000000000000) * uB ^ 6 := by
      dsimp only [M1, c0, coeff, C_hi, E_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    rw [hbern]
    by_cases h0 : uB = 0
    · rw [h0]; norm_num
    · have huB_pos : 0 < uB := lt_of_le_of_ne huB_lo (Ne.symm h0)
      positivity
  have hdisc_pos : 0 < c0 - (5 / 16) * c1 ^ 2 :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc1_sq (by norm_num)) (sub_pos.mp hc0_pos))
  have hcomp : c0 - (5 / 16) * c1 ^ 2 ≤ c0 + c1 * z + (4 / 5) * z ^ 2 := by
    have h : ∀ a b w : ℝ, a - (5 / 16) * b ^ 2 ≤ a + b * w + (4 / 5) * w ^ 2 := fun a b w => by
      nlinarith only [sq_nonneg (4 * w + (5 / 2) * b)]
    exact h c0 c1 z
  have hmul : (4 / 5) * z ^ 2 ≤ (c2 - 2 * z) * z ^ 2 :=
    mul_le_mul_of_nonneg_right hquad_ge (sq_nonneg z)
  dsimp only [coeff, E_hi, L2, C_hi, A_lo] at htaylor
  rw [htaylor]
  exact lt_of_lt_of_le (lt_of_lt_of_le hdisc_pos hcomp) (add_le_add (le_refl _) hmul)

set_option maxHeartbeats 800000 in
/-- Standalone polynomial positivity for Interval Voronoi Branch 2 (`d ∈ [37/100, 137/200]`). -/
private lemma m4_interval_branch2_pos (d Q : ℝ)
    (hd_lo : 37 / 100 ≤ d) (hd_hi : d ≤ 137 / 200)
    (hQ_hi : Q ≤ 3 / 4 - (d ^ 2 + (d - 37 / 100) ^ 2) / 2) :
    0 < (14897 / 100000 : ℝ) * (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2 -
        (2 * Q - (1 - d ^ 2)) * (6274 / 5000 - (d ^ 2 + (d - 37 / 100) ^ 2) / 2 - Q) ^ 2 := by
  let uB := (d - 37 / 100) / (63 / 200)
  have huB_lo : 0 ≤ uB := by dsimp only [uB]; linarith only [hd_lo]
  have huB_hi : uB ≤ 1 := by dsimp only [uB]; linarith only [hd_hi]
  have huB1 : 0 ≤ 1 - uB := by linarith only [huB_hi]
  have hd_u : d = 37 / 100 + (63 / 200) * uB := by dsimp only [uB]; ring
  let coeff : ℝ := 14897 / 100000
  let L2 := 1 - d ^ 2
  let A_lo := (d ^ 2 + (d - 37 / 100) ^ 2) / 2
  let E_hi := (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)
  let C_hi := 6274 / 5000 - A_lo
  let Q0 := 527 / 1000 - (1 / 10) * uB - (1 / 20) * uB ^ 2
  let z := Q - Q0
  let c0 := coeff * (2 * Q0 - E_hi) ^ 2 - (2 * Q0 - L2) * (C_hi - Q0) ^ 2
  let c1 := 4 * coeff * (2 * Q0 - E_hi) - 2 * (C_hi - Q0) ^ 2 + 2 * (2 * Q0 - L2) * (C_hi - Q0)
  let c2 := 4 * coeff + 4 * C_hi + L2 - 6 * Q0
  have htaylor : coeff * (2 * Q - E_hi) ^ 2 - (2 * Q - L2) * (C_hi - Q) ^ 2 =
      c0 + c1 * z + (c2 - 2 * z) * z ^ 2 := by
    have hQ : Q = Q0 + z := by dsimp only [z]; ring
    rw [hQ]; dsimp only [c0, c1, c2]; ring
  have hquad_ge : (4 / 5 : ℝ) ≤ c2 - 2 * z := by
    have h1 : c2 - 2 * (3 / 4 - A_lo - Q0) ≤ c2 - 2 * z := by
      dsimp only [z, A_lo]; linarith only [hQ_hi]
    have hbern : c2 - 2 * (3 / 4 - A_lo - Q0) - 4 / 5 =
        (12083 / 6250) * (1 - uB) ^ 2 +
        (95009 / 25000) * uB * (1 - uB) +
        (353881 / 200000) * uB ^ 2 := by
      dsimp only [c2, coeff, C_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    have hnn : 0 ≤ c2 - 2 * (3 / 4 - A_lo - Q0) - 4 / 5 := by rw [hbern]; positivity
    linarith only [h1, hnn]
  let M1 := 1 / 20 - (7 / 200) * uB
  have hc1_hi : c1 ≤ M1 := by
    have hbern : M1 - c1 =
        (7389883489 / 128000000000) * (1 - uB) ^ 4 +
        (31558881227 / 128000000000) * uB * (1 - uB) ^ 3 +
        (168668663887 / 512000000000) * uB ^ 2 * (1 - uB) ^ 2 +
        (40096329237 / 256000000000) * uB ^ 3 * (1 - uB) +
        (10642175619 / 512000000000) * uB ^ 4 := by
      dsimp only [M1, c1, coeff, C_hi, E_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    have : 0 ≤ M1 - c1 := by rw [hbern]; positivity
    linarith only [this]
  have hc1_lo : -M1 ≤ c1 := by
    have hbern : M1 + c1 =
        (5410116511 / 128000000000) * (1 - uB) ^ 4 +
        (10681118773 / 128000000000) * uB * (1 - uB) ^ 3 +
        (31011336113 / 512000000000) * uB ^ 2 * (1 - uB) ^ 2 +
        (8543670763 / 256000000000) * uB ^ 3 * (1 - uB) +
        (4717824381 / 512000000000) * uB ^ 4 := by
      dsimp only [M1, c1, coeff, C_hi, E_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    have : 0 ≤ M1 + c1 := by rw [hbern]; positivity
    linarith only [this]
  have hc1_sq : c1 ^ 2 ≤ M1 ^ 2 := by
    have h : ∀ x m : ℝ, x ≤ m → -m ≤ x → x ^ 2 ≤ m ^ 2 := fun x m h1 h2 => by nlinarith
    exact h c1 M1 hc1_hi hc1_lo
  have hc0_pos : 0 < c0 - (5 / 16) * M1 ^ 2 := by
    have hbern : c0 - (5 / 16) * M1 ^ 2 =
        (189650647416516753 / 2621440000000000000) * (1 - uB) ^ 6 +
        (234347537618369893 / 655360000000000000) * uB * (1 - uB) ^ 5 +
        (3671198115974982079 / 5242880000000000000) * uB ^ 2 * (1 - uB) ^ 4 +
        (3558297609061671193 / 5242880000000000000) * uB ^ 3 * (1 - uB) ^ 3 +
        (13659041585077652913 / 41943040000000000000) * uB ^ 4 * (1 - uB) ^ 2 +
        (260921931528396417 / 4194304000000000000) * uB ^ 5 * (1 - uB) +
        (10884488771219033 / 41943040000000000000) * uB ^ 6 := by
      dsimp only [M1, c0, coeff, C_hi, E_hi, L2, A_lo, Q0]; rw [hd_u]; ring
    rw [hbern]
    by_cases h0 : uB = 0
    · rw [h0]; norm_num
    · have huB_pos : 0 < uB := lt_of_le_of_ne huB_lo (Ne.symm h0)
      positivity
  have hdisc_pos : 0 < c0 - (5 / 16) * c1 ^ 2 :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc1_sq (by norm_num)) (sub_pos.mp hc0_pos))
  have hcomp : c0 - (5 / 16) * c1 ^ 2 ≤ c0 + c1 * z + (4 / 5) * z ^ 2 := by
    have h : ∀ a b w : ℝ, a - (5 / 16) * b ^ 2 ≤ a + b * w + (4 / 5) * w ^ 2 := fun a b w => by
      nlinarith only [sq_nonneg (4 * w + (5 / 2) * b)]
    exact h c0 c1 z
  have hmul : (4 / 5) * z ^ 2 ≤ (c2 - 2 * z) * z ^ 2 :=
    mul_le_mul_of_nonneg_right hquad_ge (sq_nonneg z)
  dsimp only [coeff, E_hi, L2, C_hi, A_lo] at htaylor
  rw [htaylor]
  exact lt_of_lt_of_le (lt_of_lt_of_le hdisc_pos hcomp) (add_le_add (le_refl _) hmul)

set_option maxHeartbeats 800000 in
/-- **Voronoi Slab No-Unit-Pair Theorem on `[1863/5000, 3/8]`:**
    For all `r ∈ [1863/5000, 3/8]`, each of the 4 Voronoi cells `C_k ∩ {x₄ ∈ [-1/2, 37/200]}`
    contains NO unit-distance pair. -/
theorem m4_voronoi_slab_no_unit_pair_interval (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hr_lo : 1863 / 5000 ≤ r) (hr_hi : r ≤ 3 / 8)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1)
    (k : Fin 4) (u v : Fin 3 → ℝ) (x4 y4 : ℝ)
    (hx_cell : voronoiCell3 p k u) (hy_cell : voronoiCell3 p k v)
    (hx_ball : normSq3 u + x4 ^ 2 ≤ r) (hy_ball : normSq3 v + y4 ^ 2 ≤ r)
    (hx_lo : -(1 / 2) ≤ x4) (hx_hi : x4 ≤ 37 / 200)
    (hy_lo : -(1 / 2) ≤ y4) (hy_hi : y4 ≤ 37 / 200)
    (hu : ∀ i, distSq3 u (p i) + x4 ^ 2 ≤ 1)
    (hv : ∀ i, distSq3 v (p i) + y4 ^ 2 ≤ 1) :
    distSq3 u v + (x4 - y4) ^ 2 ≠ 1 := by
  intro hunit
  set q1 := normSq3 u
  set q2 := normSq3 v
  set Q := q1 + q2
  set A1 := 1 - r - x4 ^ 2
  set A2 := 1 - r - y4 ^ 2
  set d1 := A1 - q1
  set d2 := A2 - q2
  set L2 := 1 - (x4 - y4) ^ 2
  have hq1_nn : 0 ≤ q1 := normSq3_nonneg u
  have hq2_nn : 0 ≤ q2 := normSq3_nonneg v
  have hx2_le : x4 ^ 2 ≤ 1 / 4 := by nlinarith only [hx_lo, hx_hi]
  have hy2_le : y4 ^ 2 ≤ 1 / 4 := by nlinarith only [hy_lo, hy_hi]
  have hA1_lo : 3 / 8 ≤ A1 := by dsimp only [A1]; linarith only [hr_hi, hx2_le]
  have hA2_lo : 3 / 8 ≤ A2 := by dsimp only [A2]; linarith only [hr_hi, hy2_le]
  have hA1_hi : A1 ≤ 3137 / 5000 := by dsimp only [A1]; nlinarith only [hr_lo, sq_nonneg x4]
  have hA2_hi : A2 ≤ 3137 / 5000 := by dsimp only [A2]; nlinarith only [hr_lo, sq_nonneg y4]
  have hd1_pos : 0 < d1 := by dsimp only [d1, A1, q1]; linarith only [hx_ball, hr_hi]
  have hd2_pos : 0 < d2 := by dsimp only [d2, A2, q2]; linarith only [hy_ball, hr_hi]
  have hd12_pos : 0 < d1 + d2 := add_pos hd1_pos hd2_pos
  have hA12_pos : 0 < A1 + A2 := by linarith only [hA1_lo, hA2_lo]
  -- Step 1: Lower bound ⟨u + v, p_k⟩ ≥ 2*(3r - 1)*(q1/d1 + q2/d2) and apply Cauchy–Schwarz!
  have hu_lo := second_moment3_lower p lam r hlam hsum hzero hnorm hdiam u
  have hv_lo := second_moment3_lower p lam r hlam hsum hzero hnorm hdiam v
  have hu_ub := voronoi3_Phi_upper p lam r hlam hsum hzero hnorm k u x4 hx_cell hu
  have hv_ub := voronoi3_Phi_upper p lam r hlam hsum hzero hnorm k v y4 hy_cell hv
  have hu_pk : 2 * (3 * r - 1) * (q1 / d1) ≤ dot3 u (p k) := by
    have h1 : (3 * r - 1) * q1 ≤ (d1 / 2) * dot3 u (p k) := by
      have : 1 - x4 ^ 2 - r - normSq3 u = d1 := by dsimp only [d1, A1, q1]; ring
      rw [this] at hu_ub; linarith only [hu_lo, hu_ub]
    have h2 : 2 * (3 * r - 1) * q1 ≤ d1 * dot3 u (p k) := by linarith only [h1]
    rw [mul_div_assoc', div_le_iff₀ hd1_pos]; linarith only [h2]
  have hv_pk : 2 * (3 * r - 1) * (q2 / d2) ≤ dot3 v (p k) := by
    have h1 : (3 * r - 1) * q2 ≤ (d2 / 2) * dot3 v (p k) := by
      have : 1 - y4 ^ 2 - r - normSq3 v = d2 := by dsimp only [d2, A2, q2]; ring
      rw [this] at hv_ub; linarith only [hv_lo, hv_ub]
    have h2 : 2 * (3 * r - 1) * q2 ≤ d2 * dot3 v (p k) := by linarith only [h1]
    rw [mul_div_assoc', div_le_iff₀ hd2_pos]; linarith only [h2]
  let z : Fin 3 → ℝ := fun c => u c + v c
  have hz_pk : 2 * (3 * r - 1) * (q1 / d1 + q2 / d2) ≤ dot3 z (p k) := by
    have : dot3 z (p k) = dot3 u (p k) + dot3 v (p k) := by unfold dot3; dsimp only [z]; ring
    linarith only [hu_pk, hv_pk, this]
  have hnz : normSq3 z = 2 * Q - L2 := by
    have hpar : normSq3 z + distSq3 u v = 2 * q1 + 2 * q2 := by
      dsimp only [z, q1, q2]; unfold normSq3 distSq3 dot3; ring
    dsimp only [Q, L2]; linarith only [hpar, hunit]
  have hQ_lo : L2 ≤ 2 * Q := by
    have := normSq3_nonneg z; linarith only [this, hnz]
  have hS_nn : 0 ≤ 2 * (3 * r - 1) * (q1 / d1 + q2 / d2) := by
    have h3r : 0 ≤ 3 * r - 1 := by linarith only [hr_lo]
    have hq1d : 0 ≤ q1 / d1 := div_nonneg hq1_nn (le_of_lt hd1_pos)
    have hq2d : 0 ≤ q2 / d2 := div_nonneg hq2_nn (le_of_lt hd2_pos)
    nlinarith only [h3r, hq1d, hq2d]
  have hcs : (2 * (3 * r - 1) * (q1 / d1 + q2 / d2)) ^ 2 ≤ r * (2 * Q - L2) := by
    calc (2 * (3 * r - 1) * (q1 / d1 + q2 / d2)) ^ 2
        ≤ (dot3 z (p k)) ^ 2 := by nlinarith only [hz_pk, hS_nn]
      _ ≤ normSq3 z * normSq3 (p k) := dot3_sq_le z (p k)
      _ = r * (2 * Q - L2) := by rw [hnz, hnorm k]; ring
  -- Step 2: Cauchy–Schwarz elimination of q1 - q2:
  --   (q1/d1 + q2/d2) * (d1 + d2) ≥ 2*Q - (17/32) * (A1 - A2)^2 / (A1 + A2).
  have hcs_elim : 2 * Q - (17 / 32) * (A1 - A2) ^ 2 / (A1 + A2) ≤ (q1 / d1 + q2 / d2) * (d1 + d2) := by
    have hsplit : (q1 / d1 + q2 / d2) * (d1 + d2) =
        (A1 / d1 + A2 / d2) * (d1 + d2) - 2 * (d1 + d2) := by
      have hq1_eq : q1 = A1 - d1 := by dsimp only [d1]; ring
      have hq2_eq : q2 = A2 - d2 := by dsimp only [d2]; ring
      have h1 : q1 / d1 = A1 / d1 - 1 := by rw [hq1_eq]; field_simp [ne_of_gt hd1_pos]
      have h2 : q2 / d2 = A2 / d2 - 1 := by rw [hq2_eq]; field_simp [ne_of_gt hd2_pos]
      rw [h1, h2]; ring
    have hsqrt_cs : A1 + A2 + 2 * Real.sqrt (A1 * A2) ≤ (A1 / d1 + A2 / d2) * (d1 + d2) := by
      have hA1_nn : 0 ≤ A1 := by linarith only [hA1_lo]
      have hA2_nn : 0 ≤ A2 := by linarith only [hA2_lo]
      have hsq : 0 ≤ (Real.sqrt A1 * d2 - Real.sqrt A2 * d1) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt A1 * d2 - Real.sqrt A2 * d1) ^ 2 =
          A1 * d2 ^ 2 + A2 * d1 ^ 2 - 2 * Real.sqrt (A1 * A2) * (d1 * d2) := by
        rw [Real.sqrt_mul hA1_nn]
        have h1 : Real.sqrt A1 ^ 2 = A1 := Real.sq_sqrt hA1_nn
        have h2 : Real.sqrt A2 ^ 2 = A2 := Real.sq_sqrt hA2_nn
        nlinarith only [h1, h2]
      have hnum : 2 * Real.sqrt (A1 * A2) * (d1 * d2) ≤ A1 * d2 ^ 2 + A2 * d1 ^ 2 := by
        linarith only [hsq, hexp]
      have hd12p : 0 < d1 * d2 := mul_pos hd1_pos hd2_pos
      have hdiv : 2 * Real.sqrt (A1 * A2) ≤ (A1 * d2 ^ 2 + A2 * d1 ^ 2) / (d1 * d2) :=
        (le_div_iff₀ hd12p).mpr hnum
      have halg : (A1 / d1 + A2 / d2) * (d1 + d2) =
          A1 + A2 + (A1 * d2 ^ 2 + A2 * d1 ^ 2) / (d1 * d2) := by
        field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos]; ring
      linarith only [hdiv, halg]
    have hrat_sqrt : A1 + A2 - (17 / 32) * (A1 - A2) ^ 2 / (A1 + A2) ≤ 2 * Real.sqrt (A1 * A2) := by
      have hdiff_bd : (A1 - A2) ^ 2 ≤ (1 / 9) * (A1 + A2) ^ 2 := by
        have h1 : -(1 / 4 : ℝ) ≤ A1 - A2 := by dsimp only [A1, A2]; nlinarith only [hx2_le, sq_nonneg y4]
        have h2 : A1 - A2 ≤ 1 / 4 := by dsimp only [A1, A2]; nlinarith only [hy2_le, sq_nonneg x4]
        have h3 : (3 / 4 : ℝ) ≤ A1 + A2 := by linarith only [hA1_lo, hA2_lo]
        nlinarith only [h1, h2, h3]
      have hsq_le : (A1 + A2 - (17 / 32) * (A1 - A2) ^ 2 / (A1 + A2)) ^ 2 ≤ 4 * (A1 * A2) := by
        have hmul : (A1 + A2) ^ 2 * (4 * (A1 * A2) - (A1 + A2 - (17 / 32) * (A1 - A2) ^ 2 / (A1 + A2)) ^ 2) =
            (A1 - A2) ^ 2 * ((1 / 16) * (A1 + A2) ^ 2 - (289 / 1024) * (A1 - A2) ^ 2) := by
          field_simp [ne_of_gt hA12_pos]; ring
        have hnn : 0 ≤ (A1 - A2) ^ 2 * ((1 / 16) * (A1 + A2) ^ 2 - (289 / 1024) * (A1 - A2) ^ 2) :=
          mul_nonneg (sq_nonneg _) (by nlinarith only [hdiff_bd])
        have hA12_sq : 0 < (A1 + A2) ^ 2 := sq_pos_of_pos hA12_pos
        nlinarith only [hmul, hnn, hA12_sq]
      have hsqrt_sq : (2 * Real.sqrt (A1 * A2)) ^ 2 = 4 * (A1 * A2) := by
        have hnn : 0 ≤ A1 * A2 := mul_nonneg (by linarith only [hA1_lo]) (by linarith only [hA2_lo])
        have := Real.sq_sqrt hnn; nlinarith only [this]
      have hrhs_nn : 0 ≤ 2 * Real.sqrt (A1 * A2) := by positivity
      nlinarith only [hsq_le, hsqrt_sq, hrhs_nn]
    have hd12_eq : d1 + d2 = A1 + A2 - Q := by dsimp only [d1, d2, Q]; ring
    linarith only [hsplit, hsqrt_cs, hrat_sqrt, hd12_eq]
  -- Step 3: Eliminate r and w = (x4 + y4)^2, reducing to d = |x4 - y4| and Q!
  set d := |x4 - y4|
  set w := (x4 + y4) ^ 2
  set A := x4 ^ 2 + y4 ^ 2
  have hd_lo : 0 ≤ d := abs_nonneg _
  have hd_hi : d ≤ 137 / 200 := by
    dsimp only [d]; rw [abs_le]; constructor <;> linarith only [hx_lo, hx_hi, hy_lo, hy_hi]
  have hd_sq : d ^ 2 = (x4 - y4) ^ 2 := sq_abs (x4 - y4)
  have hA_eq : A = (d ^ 2 + w) / 2 := by dsimp only [A, w]; rw [hd_sq]; ring
  have hB_sq : (A1 - A2) ^ 2 = d ^ 2 * w := by dsimp only [A1, A2, w]; rw [hd_sq]; ring
  have hw_hi : w ≤ (1 - d) ^ 2 := by
    have habs : |x4 + y4| ≤ 1 - d := by
      dsimp only [d]; rw [abs_le]
      rcases le_total y4 x4 with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        constructor <;> linarith only [hx_lo, hx_hi, hy_lo, hy_hi]
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        constructor <;> linarith only [hx_lo, hx_hi, hy_lo, hy_hi]
    have h1d : 0 ≤ 1 - d := by linarith only [hd_hi]
    have hsq : |x4 + y4| ^ 2 ≤ (1 - d) ^ 2 := by nlinarith only [habs, abs_nonneg (x4 + y4), h1d]
    simpa only [sq_abs] using hsq
  -- Bound 4*(3r - 1)^2 / r ≥ coeff := 14897/100000:
  have hcoeff : (14897 / 100000 : ℝ) * r ≤ 4 * (3 * r - 1) ^ 2 := by
    have h1 : (346921 / 2328750 : ℝ) * r ≤ 4 * (3 * r - 1) ^ 2 := by
      have hfac : 4 * (3 * r - 1) ^ 2 - (346921 / 2328750) * r =
          (r - 1863 / 5000) * (36 * r - 20000 / 1863) := by ring
      have ha : 0 ≤ r - 1863 / 5000 := by linarith only [hr_lo]
      have hb : 0 ≤ 36 * r - 20000 / 1863 := by linarith only [hr_lo]
      have := mul_nonneg ha hb
      linarith only [hfac, this]
    linarith only [h1, hr_lo]
  have hr_pos : 0 < r := by linarith only [hr_lo]
  have hQ_hi_A : Q ≤ 3 / 4 - A := by dsimp only [Q, q1, q2, A]; linarith only [hx_ball, hy_ball, hr_hi]
  have hA12_eq : A1 + A2 = 2 - 2 * r - A := by dsimp only [A1, A2, A]; ring
  have hd12_eq : d1 + d2 = 2 - 2 * r - A - Q := by dsimp only [d1, d2, A1, A2, A, Q]; ring
  -- Branch on d ≤ 37/100 vs d > 37/100:
  by_cases hd_br : d ≤ 37 / 100
  · have hA_lo_le : d ^ 2 / 2 ≤ A := by rw [hA_eq]; nlinarith only [sq_nonneg (x4 + y4)]
    have hA12_lb : (3 / 4 : ℝ) ≤ A1 + A2 := by linarith only [hA1_lo, hA2_lo]
    have hE_le : (17 / 32) * (A1 - A2) ^ 2 / (A1 + A2) ≤ 17 / 384 := by
      rw [div_le_iff₀ hA12_pos, hB_sq]
      have h1 : d ^ 2 * w ≤ d ^ 2 * (1 - d) ^ 2 := mul_le_mul_of_nonneg_left hw_hi (sq_nonneg d)
      have h2 : d ^ 2 * (1 - d) ^ 2 ≤ 1 / 16 := by
        have : d * (1 - d) ≤ 1 / 4 := by nlinarith only [sq_nonneg (d - 1 / 2)]
        have hnn : 0 ≤ d * (1 - d) := mul_nonneg hd_lo (by linarith only [hd_br])
        nlinarith only [this, hnn]
      nlinarith only [h1, h2, hA12_lb]
    have hnum_nn : 0 ≤ 2 * Q - 17 / 384 := by
      have h1 : 1 - d ^ 2 ≤ 2 * Q := by dsimp only [L2] at hQ_lo; rw [← hd_sq] at hQ_lo; linarith only [hQ_lo]
      have h2 : d ^ 2 ≤ (37 / 100) ^ 2 := by nlinarith only [hd_lo, hd_br]
      linarith only [h1, h2]
    have hnum_le : 2 * Q - 17 / 384 ≤ (q1 / d1 + q2 / d2) * (d1 + d2) := by
      linarith only [hcs_elim, hE_le]
    have hden_le : d1 + d2 ≤ 6274 / 5000 - d ^ 2 / 2 - Q := by
      rw [hd12_eq]; linarith only [hr_lo, hA_lo_le]
    have hsq1 : (2 * Q - 17 / 384) ^ 2 ≤ (q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2 := by
      have := mul_self_le_mul_self hnum_nn hnum_le
      nlinarith only [this]
    have hsq2 : (14897 / 100000 : ℝ) * (2 * Q - 17 / 384) ^ 2 ≤
        (2 * Q - (1 - d ^ 2)) * (6274 / 5000 - d ^ 2 / 2 - Q) ^ 2 := by
      have hmul_r : r * ((14897 / 100000 : ℝ) * (2 * Q - 17 / 384) ^ 2) ≤
          r * ((2 * Q - L2) * (d1 + d2) ^ 2) := by
        have hA : (14897 / 100000 : ℝ) * r * (2 * Q - 17 / 384) ^ 2 ≤
            4 * (3 * r - 1) ^ 2 * ((q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2) := by
          have ha : (14897 / 100000 : ℝ) * r * (2 * Q - 17 / 384) ^ 2 ≤
              4 * (3 * r - 1) ^ 2 * (2 * Q - 17 / 384) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
          have hb : 4 * (3 * r - 1) ^ 2 * (2 * Q - 17 / 384) ^ 2 ≤
              4 * (3 * r - 1) ^ 2 * ((q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
          linarith only [ha, hb]
        have hB : 4 * (3 * r - 1) ^ 2 * ((q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2) =
            (2 * (3 * r - 1) * (q1 / d1 + q2 / d2)) ^ 2 * (d1 + d2) ^ 2 := by ring
        have hC : (2 * (3 * r - 1) * (q1 / d1 + q2 / d2)) ^ 2 * (d1 + d2) ^ 2 ≤
            (r * (2 * Q - L2)) * (d1 + d2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
        linarith only [hA, hB, hC]
      have hdiv_r := le_of_mul_le_mul_left hmul_r hr_pos
      have hd12_sq : (d1 + d2) ^ 2 ≤ (6274 / 5000 - d ^ 2 / 2 - Q) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (le_of_lt hd12_pos) hden_le
      have h2Q_nn : 0 ≤ 2 * Q - L2 := by linarith only [hQ_lo]
      have hL2_eq : L2 = 1 - d ^ 2 := by dsimp only [L2]; rw [← hd_sq]
      rw [hL2_eq] at hdiv_r h2Q_nn
      nlinarith only [hdiv_r, hd12_sq, h2Q_nn]
    have hpos := m4_interval_branch1_pos d Q hd_lo hd_br (by linarith only [hQ_hi_A, hA_lo_le])
    linarith only [hsq2, hpos]
  · push Not at hd_br
    have hw_lo : (d - 37 / 100) ^ 2 ≤ w := by
      have hsum_le : x4 + y4 ≤ 37 / 100 - d := by
        dsimp only [d]
        rcases le_total y4 x4 with h | h
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [hx_hi]
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [hy_hi]
      have hd_pos : 0 ≤ d - 37 / 100 := by linarith only [hd_br]
      dsimp only [w]; nlinarith only [hsum_le, hd_pos]
    have hA_lo_le : (d ^ 2 + (d - 37 / 100) ^ 2) / 2 ≤ A := by rw [hA_eq]; linarith only [hw_lo]
    have hA12_lb : (24 / 25 : ℝ) ≤ A1 + A2 := by
      rw [hA12_eq, hA_eq]
      have h1 : (24 / 25 : ℝ) ≤ 5 / 4 - (d ^ 2 + (1 - d) ^ 2) / 2 := by
        have hfac : 5 / 4 - (d ^ 2 + (1 - d) ^ 2) / 2 - 24 / 25 =
            (d - 1 / 2) ^ 2 * (-1) + 4 / 100 := by ring
        nlinarith only [hfac, hd_br, hd_hi]
      linarith only [h1, hw_hi, hr_hi]
    have hE_le : (17 / 32) * (A1 - A2) ^ 2 / (A1 + A2) ≤
        (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2) := by
      rw [div_le_iff₀ hA12_pos, hB_sq]
      have h1 : d ^ 2 * w ≤ d ^ 2 * (1 - d) ^ 2 := mul_le_mul_of_nonneg_left hw_hi (sq_nonneg d)
      have h2 : d ^ 2 * (1 - d) ^ 2 ≤ 1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2 := by
        have hdm : (d - 1 / 2) ^ 2 ≤ 1 / 25 := by nlinarith only [hd_br, hd_hi]
        have hid : 1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2 - d ^ 2 * (1 - d) ^ 2 =
            (d - 1 / 2) ^ 2 * (1 / 25 - (d - 1 / 2) ^ 2) := by ring
        have hnn : 0 ≤ (d - 1 / 2) ^ 2 * (1 / 25 - (d - 1 / 2) ^ 2) :=
          mul_nonneg (sq_nonneg _) (by linarith only [hdm])
        linarith only [hid, hnn]
      have h3 : 0 ≤ 1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2 := by nlinarith only [hd_br, hd_hi]
      nlinarith only [h1, h2, h3, hA12_lb]
    have hnum_nn : 0 ≤ 2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2) := by
      have h1 : 1 - d ^ 2 ≤ 2 * Q := by dsimp only [L2] at hQ_lo; rw [← hd_sq] at hQ_lo; linarith only [hQ_lo]
      have h2 : d ^ 2 ≤ (137 / 200) ^ 2 := by nlinarith only [hd_lo, hd_hi]
      nlinarith only [h1, h2, sq_nonneg (d - 1 / 2)]
    have hnum_le : 2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2) ≤
        (q1 / d1 + q2 / d2) * (d1 + d2) := by
      linarith only [hcs_elim, hE_le]
    have hden_le : d1 + d2 ≤ 6274 / 5000 - (d ^ 2 + (d - 37 / 100) ^ 2) / 2 - Q := by
      rw [hd12_eq]; linarith only [hr_lo, hA_lo_le]
    have hsq1 : (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2 ≤
        (q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2 := by
      have := mul_self_le_mul_self hnum_nn hnum_le
      nlinarith only [this]
    have hsq2 : (14897 / 100000 : ℝ) * (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2 ≤
        (2 * Q - (1 - d ^ 2)) * (6274 / 5000 - (d ^ 2 + (d - 37 / 100) ^ 2) / 2 - Q) ^ 2 := by
      have hmul_r : r * ((14897 / 100000 : ℝ) * (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2) ≤
          r * ((2 * Q - L2) * (d1 + d2) ^ 2) := by
        have hA : (14897 / 100000 : ℝ) * r * (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2 ≤
            4 * (3 * r - 1) ^ 2 * ((q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2) := by
          have ha : (14897 / 100000 : ℝ) * r * (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2 ≤
              4 * (3 * r - 1) ^ 2 * (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
          have hb : 4 * (3 * r - 1) ^ 2 * (2 * Q - (425 / 768) * (1 / 16 - (23 / 50) * (d - 1 / 2) ^ 2)) ^ 2 ≤
              4 * (3 * r - 1) ^ 2 * ((q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
          linarith only [ha, hb]
        have hB : 4 * (3 * r - 1) ^ 2 * ((q1 / d1 + q2 / d2) ^ 2 * (d1 + d2) ^ 2) =
            (2 * (3 * r - 1) * (q1 / d1 + q2 / d2)) ^ 2 * (d1 + d2) ^ 2 := by ring
        have hC : (2 * (3 * r - 1) * (q1 / d1 + q2 / d2)) ^ 2 * (d1 + d2) ^ 2 ≤
            (r * (2 * Q - L2)) * (d1 + d2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
        linarith only [hA, hB, hC]
      have hdiv_r := le_of_mul_le_mul_left hmul_r hr_pos
      have hd12_sq : (d1 + d2) ^ 2 ≤ (6274 / 5000 - (d ^ 2 + (d - 37 / 100) ^ 2) / 2 - Q) ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (le_of_lt hd12_pos) hden_le
      have h2Q_nn : 0 ≤ 2 * Q - L2 := by linarith only [hQ_lo]
      have hL2_eq : L2 = 1 - d ^ 2 := by dsimp only [L2]; rw [← hd_sq]
      rw [hL2_eq] at hdiv_r h2Q_nn
      nlinarith only [hdiv_r, hd12_sq, h2Q_nn]
    have hpos := m4_interval_branch2_pos d Q (le_of_lt hd_br) hd_hi (by linarith only [hQ_hi_A, hA_lo_le])
    linarith only [hsq2, hpos]

/-- **Main Analytic `m = 4` Interval Theorem (`r ∈ [1863/5000, 3/8]`, i.e. `[0.3726, 0.375]`):**
    Every diameter-1 set `K ⊂ ℝ⁴` with 4 contacts `p₀..p₃ ∈ ℝ³ × {0}` on `S²(√r)`
    (`1863/5000 ≤ r ≤ 3/8`) and `0 ∈ conv(p₀..p₃)` (after flipping `x₄ → -x₄` if needed
    so `x₄ ≥ -1/2`) admits a 5-part partition (`C₀, C₁, C₂, C₃` on `x₄ ≤ 37/200`, plus
    `Cap = {x₄ ≥ 37/200}`) with NO unit-distance pair in any part. Purely analytic, zero grids! -/
theorem borsuk4_m4_interval (p : Fin 4 → Fin 3 → ℝ) (lam : Fin 4 → ℝ) (r : ℝ)
    (hr_lo : 1863 / 5000 ≤ r) (hr_hi : r ≤ 3 / 8)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 4, lam i = 1)
    (hzero : ∀ c : Fin 3, ∑ i : Fin 4, lam i * p i c = 0)
    (hnorm : ∀ i, normSq3 (p i) = r)
    (hdiam : ∀ i j, distSq3 (p i) (p j) ≤ 1) :
    ∀ x y : (Fin 3 → ℝ) × ℝ,
      normSq3 x.1 + x.2 ^ 2 ≤ r →
      normSq3 y.1 + y.2 ^ 2 ≤ r →
      -(1 / 2) ≤ x.2 → -(1 / 2) ≤ y.2 →
      (∀ i, distSq3 x.1 (p i) + x.2 ^ 2 ≤ 1) →
      (∀ i, distSq3 y.1 (p i) + y.2 ^ 2 ≤ 1) →
      ((37 / 200 ≤ x.2 ∧ 37 / 200 ≤ y.2) ∨
       (x.2 ≤ 37 / 200 ∧ y.2 ≤ 37 / 200 ∧ ∃ k : Fin 4, voronoiCell3 p k x.1 ∧ voronoiCell3 p k y.1)) →
      distSq3 x.1 y.1 + (x.2 - y.2) ^ 2 ≠ 1 := by
  intro x y hxb hyb hxl hyl hxd hyd hsame
  rcases hsame with ⟨hxc, hyc⟩ | ⟨hxh, hyh, k, hxk, hyk⟩
  · exact m4_cap_no_unit_pair_interval p lam r hr_lo hr_hi hlam hsum hzero hnorm hdiam
      x.1 y.1 x.2 y.2 hxb hyb hxc hyc hxd hyd
  · exact m4_voronoi_slab_no_unit_pair_interval p lam r hr_lo hr_hi hlam hsum hzero hnorm hdiam
      k x.1 y.1 x.2 y.2 hxk hyk hxb hyb hxl hxh hyl hyh hxd hyd

end Borsuk4D
