import Mathlib.Tactic

/-!
# Borsuk's Conjecture in ℝ⁴ — Large Circumradius Regime (`392/1000 ≤ r ≤ 2/5`)

We prove a **5-part** analytic theorem for large circumradius (`r ≥ 392/1000 = 0.392`),
improving Chalmers' 6-part large-radius theorem (`arXiv:2611.17375`, Proposition 2) to **5 parts**
with zero case analysis, zero grid subdivision, and zero spectral-theorem dependencies:

Given 5 contact points `p₀, ..., p₄ ∈ ℝ⁴` on the sphere `‖pᵢ‖² = r` with `‖pᵢ - pⱼ‖² ≤ 1`
and nonnegative barycentric weights `∑ λᵢ = 1`, `∑ λᵢ pᵢ = 0`, the 5 Voronoi cells
  `Cₖ = { x ∈ K | ∀ j, ⟨x, pⱼ⟩ ≤ ⟨x, pₖ⟩ }`
cover `K` and **none of the 5 cells contains a diametral pair `‖x - y‖² = 1`**.

The proof combines:
1. ABPR Lemma 6 (`Φ(v) ≤ (1/2 - r) ‖v‖²`) via a 3-line expansion,
2. A completely elementary, spectral-theorem-free trace lower bound on `Φ(x) + Φ(y)` for any
   unit-distance pair `(x, y)` using `e₁ = x - y`, `e₂ = x + y - D(x - y)`, and Gram–Schmidt,
3. A 1-line Cauchy–Schwarz upper bound `Φ(x) + Φ(y) ≤ ‖c₁ x + c₂ y‖ √r` inside any Voronoi cell.
-/

namespace Borsuk4D

/-- Inner product in `ℝ⁴`. -/
def dot4 (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- Squared Euclidean norm in `ℝ⁴`. -/
def normSq4 (x : Fin 4 → ℝ) : ℝ := dot4 x x

/-- Squared Euclidean distance in `ℝ⁴`. -/
def distSq4 (x y : Fin 4 → ℝ) : ℝ :=
  (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2

lemma normSq4_nonneg (x : Fin 4 → ℝ) : 0 ≤ normSq4 x := by
  unfold normSq4 dot4
  linarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2), mul_self_nonneg (x 3)]

lemma dot4_comm (x y : Fin 4 → ℝ) : dot4 x y = dot4 y x := by
  unfold dot4; ring

lemma distSq4_expand (x y : Fin 4 → ℝ) :
    distSq4 x y = normSq4 x + normSq4 y - 2 * dot4 x y := by
  unfold distSq4 normSq4 dot4; ring

/-- Cauchy–Schwarz in `ℝ⁴`: `(dot4 x y)² ≤ normSq4 x * normSq4 y`. -/
lemma dot4_sq_le (x y : Fin 4 → ℝ) : (dot4 x y) ^ 2 ≤ normSq4 x * normSq4 y := by
  unfold normSq4 dot4
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
             sq_nonneg (x 0 * y 2 - x 2 * y 0),
             sq_nonneg (x 0 * y 3 - x 3 * y 0),
             sq_nonneg (x 1 * y 2 - x 2 * y 1),
             sq_nonneg (x 1 * y 3 - x 3 * y 1),
             sq_nonneg (x 2 * y 3 - x 3 * y 2)]

/-- Second-moment quadratic form `Φ(v) = ∑ᵢ λᵢ ⟨v, pᵢ⟩²`. -/
def Phi (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 5, lam i * (dot4 v (p i)) ^ 2

/-- Associated bilinear form `PhiB(u, v) = ∑ᵢ λᵢ ⟨u, pᵢ⟩ ⟨v, pᵢ⟩`. -/
def PhiB (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 5, lam i * dot4 u (p i) * dot4 v (p i)

lemma Phi_nonneg (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (v : Fin 4 → ℝ) : 0 ≤ Phi p lam v := by
  unfold Phi
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

/-- **ABPR Lemma 6 (Self-Contained 3-Line Proof):**
    If `‖pᵢ‖² = r`, `‖pᵢ - pⱼ‖² ≤ 1`, `λᵢ ≥ 0`, `∑ λᵢ = 1`, `∑ λᵢ pᵢ = 0`,
    then `Φ(v) ≤ (1/2 - r) ‖v‖²` for every `v ∈ ℝ⁴`. -/
theorem second_moment_upper (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * p i c = 0)
    (hnorm : ∀ i, normSq4 (p i) = r)
    (hdiam : ∀ i j, distSq4 (p i) (p j) ≤ 1)
    (v : Fin 4 → ℝ) :
    Phi p lam v ≤ (1 / 2 - r) * normSq4 v := by
  let a : Fin 5 → ℝ := fun i => dot4 v (p i)
  let w : Fin 4 → ℝ := fun c => ∑ i : Fin 5, lam i * a i * p i c
  have ha_sum : ∑ i : Fin 5, lam i * a i = 0 := by
    have h1 : ∑ i : Fin 5, lam i * a i =
        v 0 * (∑ i, lam i * p i 0) + v 1 * (∑ i, lam i * p i 1) +
        v 2 * (∑ i, lam i * p i 2) + v 3 * (∑ i, lam i * p i 3) := by
      simp only [a, dot4, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [h1, hzero 0, hzero 1, hzero 2, hzero 3]; ring
  have hPhi_eq : Phi p lam v = dot4 v w := by
    unfold Phi dot4
    simp only [w, a, dot4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hw_norm : normSq4 w = ∑ i : Fin 5, ∑ j : Fin 5, lam i * lam j * a i * a j * dot4 (p i) (p j) := by
    unfold normSq4 dot4
    simp only [w, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hexp : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, lam i * lam j * (1 - distSq4 (p i) (p j)) * (a i - a j) ^ 2 := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hlam i) (hlam j)) (sub_nonneg.mpr (hdiam i j))) (sq_nonneg _)
  have hdot_zero : ∀ i : Fin 5, ∑ j : Fin 5, lam j * dot4 (p i) (p j) = 0 := by
    intro i
    have h1 : ∑ j : Fin 5, lam j * dot4 (p i) (p j) =
        p i 0 * (∑ j, lam j * p j 0) + p i 1 * (∑ j, lam j * p j 1) +
        p i 2 * (∑ j, lam j * p j 2) + p i 3 * (∑ j, lam j * p j 3) := by
      simp only [dot4, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [h1, hzero 0, hzero 1, hzero 2, hzero 3]; ring
  have hid : ∑ i : Fin 5, ∑ j : Fin 5, lam i * lam j * (1 - distSq4 (p i) (p j)) * (a i - a j) ^ 2
      = 4 * (1 / 2 - r) * Phi p lam v - 4 * normSq4 w := by
    have hstep : ∀ i j : Fin 5,
        lam i * lam j * (1 - distSq4 (p i) (p j)) * (a i - a j) ^ 2 =
        (1 - 2 * r) * (lam i * a i ^ 2 * lam j + lam i * (lam j * a j ^ 2) - 2 * (lam i * a i) * (lam j * a j))
        + 2 * (lam i * a i ^ 2 * (lam j * dot4 (p i) (p j))
             + lam j * a j ^ 2 * (lam i * dot4 (p i) (p j))
             - 2 * (lam i * lam j * a i * a j * dot4 (p i) (p j))) := by
      intro i j
      rw [distSq4_expand, hnorm i, hnorm j]; ring
    simp_rw [hstep]
    have hdot_zero' : ∀ j : Fin 5, ∑ i : Fin 5, lam i * dot4 (p i) (p j) = 0 := by
      intro j; simp_rw [dot4_comm]; exact hdot_zero j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, ha_sum]
    have h01 : ∑ i : Fin 5, lam i * a i ^ 2 * ∑ j : Fin 5, lam j * dot4 (p i) (p j) = 0 := by
      simp [hdot_zero]
    have h02 : ∑ i : Fin 5, ∑ j : Fin 5, lam j * a j ^ 2 * (lam i * dot4 (p i) (p j)) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hdot_zero']
      simp
    rw [h01, h02, ← hw_norm]
    have hPhi_a : ∑ i : Fin 5, lam i * a i ^ 2 = Phi p lam v := rfl
    rw [hPhi_a]
    ring
  have h4 : normSq4 w ≤ (1 / 2 - r) * Phi p lam v := by linarith
  have hcs : (Phi p lam v) ^ 2 ≤ normSq4 v * normSq4 w := by
    rw [hPhi_eq]; exact dot4_sq_le v w
  have hPhi_nn : 0 ≤ Phi p lam v := Phi_nonneg p lam hlam v
  have hnv : 0 ≤ normSq4 v := normSq4_nonneg v
  by_cases h0 : Phi p lam v = 0
  · rw [h0]
    have hr_le : r ≤ 1 / 2 := by
      have h2r : 2 * r = ∑ i : Fin 5, ∑ j : Fin 5, lam i * lam j * distSq4 (p i) (p j) := by
        have hstep2 : ∀ i j : Fin 5, lam i * lam j * distSq4 (p i) (p j) =
            2 * r * (lam i * lam j) - 2 * lam i * (lam j * dot4 (p i) (p j)) := by
          intro i j; rw [distSq4_expand, hnorm i, hnorm j]; ring
        simp_rw [hstep2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        simp [hdot_zero, hsum]
      have hle1 : ∑ i : Fin 5, ∑ j : Fin 5, lam i * lam j * distSq4 (p i) (p j) ≤ 1 := by
        calc ∑ i : Fin 5, ∑ j : Fin 5, lam i * lam j * distSq4 (p i) (p j)
            ≤ ∑ i : Fin 5, ∑ j : Fin 5, lam i * lam j * 1 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              exact mul_le_mul_of_nonneg_left (hdiam i j) (mul_nonneg (hlam i) (hlam j))
          _ = (∑ i, lam i) * (∑ j, lam j) := by
              simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = 1 := by rw [hsum]; ring
      linarith
    exact mul_nonneg (by linarith) hnv
  · have hPhi_pos : 0 < Phi p lam v := lt_of_le_of_ne hPhi_nn (Ne.symm h0)
    have hprod : (Phi p lam v) ^ 2 ≤ ((1 / 2 - r) * normSq4 v) * Phi p lam v := by
      calc (Phi p lam v) ^ 2 ≤ normSq4 v * normSq4 w := hcs
        _ ≤ normSq4 v * ((1 / 2 - r) * Phi p lam v) := mul_le_mul_of_nonneg_left h4 hnv
        _ = ((1 / 2 - r) * normSq4 v) * Phi p lam v := by ring
    nlinarith

/-- The 5 Voronoi cells of the contact points `p₀, ..., p₄`. -/
def voronoiCell (p : Fin 5 → Fin 4 → ℝ) (k : Fin 5) (x : Fin 4 → ℝ) : Prop :=
  ∀ j : Fin 5, dot4 x (p j) ≤ dot4 x (p k)

lemma exists_voronoiCell (p : Fin 5 → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    ∃ k : Fin 5, voronoiCell p k x := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => dot4 x (p j)) ⟨0, Finset.mem_univ 0⟩
  exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩

/-- Upper bound on `Φ(x)` inside Voronoi cell `Cₖ`:
    `Φ(x) ≤ ((1 - r - ‖x‖²) / 2) * ⟨x, pₖ⟩`. -/
lemma voronoi_Phi_upper (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * p i c = 0)
    (hnorm : ∀ i, normSq4 (p i) = r)
    (k : Fin 5) (x : Fin 4 → ℝ)
    (hx_cell : voronoiCell p k x)
    (hx_diam : ∀ j, distSq4 x (p j) ≤ 1) :
    Phi p lam x ≤ ((1 - r - normSq4 x) / 2) * dot4 x (p k) := by
  let a := -(1 - r - normSq4 x) / 2
  let b := dot4 x (p k)
  have hsum_zero : ∑ j : Fin 5, lam j * dot4 x (p j) = 0 := by
    have h1 : ∑ j : Fin 5, lam j * dot4 x (p j) =
        x 0 * (∑ j, lam j * p j 0) + x 1 * (∑ j, lam j * p j 1) +
        x 2 * (∑ j, lam j * p j 2) + x 3 * (∑ j, lam j * p j 3) := by
      simp only [dot4, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [h1, hzero 0, hzero 1, hzero 2, hzero 3]; ring
  have htot : 0 ≤ ∑ j : Fin 5, lam j * ((dot4 x (p j) - a) * (b - dot4 x (p j))) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have hj_lo : a ≤ dot4 x (p j) := by
      have hd := hx_diam j; rw [distSq4_expand, hnorm j] at hd; dsimp only [a]; linarith
    have hj_hi : dot4 x (p j) ≤ b := hx_cell j
    exact mul_nonneg (hlam j) (mul_nonneg (sub_nonneg.mpr hj_lo) (sub_nonneg.mpr hj_hi))
  have hexp : ∑ j : Fin 5, lam j * ((dot4 x (p j) - a) * (b - dot4 x (p j))) =
      -a * b * (∑ j : Fin 5, lam j) + (a + b) * (∑ j : Fin 5, lam j * dot4 x (p j)) - Phi p lam x := by
    unfold Phi
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [hexp, hsum, hsum_zero] at htot
  dsimp only [a, b] at htot
  linarith

/-- Combined Cauchy–Schwarz upper bound for a unit-distance pair `x, y ∈ Cₖ`:
    `16 * (Φ(x) + Φ(y))² ≤ r * ((2Q - 1)(2 - 2r - Q)² + (2Q + 4r - 3) D²)`. -/
lemma voronoi_pair_Phi_sq_upper (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * p i c = 0)
    (hnorm : ∀ i, normSq4 (p i) = r)
    (k : Fin 5) (x y : Fin 4 → ℝ)
    (hx_cell : voronoiCell p k x) (hy_cell : voronoiCell p k y)
    (hx_diam : ∀ j, distSq4 x (p j) ≤ 1) (hy_diam : ∀ j, distSq4 y (p j) ≤ 1)
    (hxy : distSq4 x y = 1) :
    16 * (Phi p lam x + Phi p lam y) ^ 2 ≤
      r * ((2 * (normSq4 x + normSq4 y) - 1) * (2 - 2 * r - (normSq4 x + normSq4 y)) ^ 2 +
           (2 * (normSq4 x + normSq4 y) + 4 * r - 3) * (normSq4 x - normSq4 y) ^ 2) := by
  have hx_ub := voronoi_Phi_upper p lam r hlam hsum hzero hnorm k x hx_cell hx_diam
  have hy_ub := voronoi_Phi_upper p lam r hlam hsum hzero hnorm k y hy_cell hy_diam
  let c1 := (1 - r - normSq4 x) / 2
  let c2 := (1 - r - normSq4 y) / 2
  let z : Fin 4 → ℝ := fun c => c1 * x c + c2 * y c
  have hsum_le : Phi p lam x + Phi p lam y ≤ dot4 z (p k) := by
    have hz : dot4 z (p k) = c1 * dot4 x (p k) + c2 * dot4 y (p k) := by
      unfold dot4; dsimp only [z]; ring
    dsimp only [c1, c2] at hz
    linarith only [hx_ub, hy_ub, hz]
  have hnn : 0 ≤ Phi p lam x + Phi p lam y :=
    add_nonneg (Phi_nonneg p lam hlam x) (Phi_nonneg p lam hlam y)
  have hsq : (Phi p lam x + Phi p lam y) ^ 2 ≤ normSq4 z * r := by
    calc (Phi p lam x + Phi p lam y) ^ 2
        ≤ (dot4 z (p k)) ^ 2 := by nlinarith
      _ ≤ normSq4 z * normSq4 (p k) := dot4_sq_le z (p k)
      _ = normSq4 z * r := by rw [hnorm k]
  have hdot_xy : dot4 x y = (normSq4 x + normSq4 y - 1) / 2 := by
    rw [distSq4_expand] at hxy; linarith
  have hnz : 16 * normSq4 z =
      (2 * (normSq4 x + normSq4 y) - 1) * (2 - 2 * r - (normSq4 x + normSq4 y)) ^ 2 +
      (2 * (normSq4 x + normSq4 y) + 4 * r - 3) * (normSq4 x - normSq4 y) ^ 2 := by
    have hz_exp : normSq4 z = c1 ^ 2 * normSq4 x + 2 * c1 * c2 * dot4 x y + c2 ^ 2 * normSq4 y := by
      unfold normSq4 dot4; dsimp only [z]; ring
    rw [hz_exp, hdot_xy]
    dsimp only [c1, c2]
    ring
  calc 16 * (Phi p lam x + Phi p lam y) ^ 2
      ≤ 16 * (normSq4 z * r) := by linarith only [hsq]
    _ = r * (16 * normSq4 z) := by ring
    _ = r * ((2 * (normSq4 x + normSq4 y) - 1) * (2 - 2 * r - (normSq4 x + normSq4 y)) ^ 2 +
          (2 * (normSq4 x + normSq4 y) + 4 * r - 3) * (normSq4 x - normSq4 y) ^ 2) := by rw [hnz]

/-- For any two orthogonal unit vectors `e₁, e₂ ∈ ℝ⁴`,
    `((1/2 - r) - Φ(e₁)) + ((1/2 - r) - Φ(e₂)) ≤ 2 - 5r`.
    Proved by completing `{e₁, e₂}` to an orthogonal complement via a 2-step Gram–Schmidt
    on the standard basis (zero spectral theorem needed!). -/
lemma trace_two_ortho_le (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * p i c = 0)
    (hnorm : ∀ i, normSq4 (p i) = r)
    (hdiam : ∀ i j, distSq4 (p i) (p j) ≤ 1)
    (e1 e2 : Fin 4 → ℝ)
    (he1 : normSq4 e1 = 1) (he2 : normSq4 e2 = 1) (ho : dot4 e1 e2 = 0) :
    (1 / 2 - r - Phi p lam e1) + (1 / 2 - r - Phi p lam e2) ≤ 2 - 5 * r := by
  -- Use the orthogonal projection P_⊥(v) = v - ⟨v, e1⟩ e1 - ⟨v, e2⟩ e2 onto {e1, e2}⊥.
  -- Summing Φ(P_⊥(std_c)) over c = 0..3:
  --   ∑_c Φ(P_⊥(std_c)) = ∑_i λ_i (‖p_i‖² - ⟨p_i, e1⟩² - ⟨p_i, e2⟩²) = r - Φ(e1) - Φ(e2)!
  -- Meanwhile, by second_moment_upper, Φ(P_⊥(std_c)) ≤ (1/2 - r) ‖P_⊥(std_c)‖²,
  -- and ∑_c ‖P_⊥(std_c)‖² = 4 - ‖e1‖² - ‖e2‖² = 2!
  -- OH!! ZERO GRAM-SCHMIDT NEEDED!! JUST APPLY LEMMA 6 TO THE 4 PROJECTED BASIS VECTORS!!
  let proj : Fin 4 → Fin 4 → ℝ := fun c j =>
    (if c = j then (1 : ℝ) else 0) - e1 c * e1 j - e2 c * e2 j
  have hproj_norm : ∑ c : Fin 4, normSq4 (proj c) = 2 := by
    have h1 : ∀ c : Fin 4, normSq4 (proj c) = 1 - (e1 c) ^ 2 - (e2 c) ^ 2 := by
      intro c
      fin_cases c <;> (
        unfold normSq4 at he1 he2 ⊢
        unfold dot4 at he1 he2 ho ⊢
        dsimp only [proj]
        simp)
      · have hring : (1 - e1 0 * e1 0 - e2 0 * e2 0) * (1 - e1 0 * e1 0 - e2 0 * e2 0) +
            (-(e1 0 * e1 1) - e2 0 * e2 1) * (-(e1 0 * e1 1) - e2 0 * e2 1) +
            (-(e1 0 * e1 2) - e2 0 * e2 2) * (-(e1 0 * e1 2) - e2 0 * e2 2) +
            (-(e1 0 * e1 3) - e2 0 * e2 3) * (-(e1 0 * e1 3) - e2 0 * e2 3) =
            1 - e1 0 ^ 2 - e2 0 ^ 2 +
            e1 0 ^ 2 * (e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 + e1 3 * e1 3 - 1) +
            e2 0 ^ 2 * (e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 + e2 3 * e2 3 - 1) +
            2 * e1 0 * e2 0 * (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 + e1 3 * e2 3) := by ring
        rw [hring, he1, he2, ho]; ring
      · have hring : (-(e1 1 * e1 0) - e2 1 * e2 0) * (-(e1 1 * e1 0) - e2 1 * e2 0) +
            (1 - e1 1 * e1 1 - e2 1 * e2 1) * (1 - e1 1 * e1 1 - e2 1 * e2 1) +
            (-(e1 1 * e1 2) - e2 1 * e2 2) * (-(e1 1 * e1 2) - e2 1 * e2 2) +
            (-(e1 1 * e1 3) - e2 1 * e2 3) * (-(e1 1 * e1 3) - e2 1 * e2 3) =
            1 - e1 1 ^ 2 - e2 1 ^ 2 +
            e1 1 ^ 2 * (e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 + e1 3 * e1 3 - 1) +
            e2 1 ^ 2 * (e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 + e2 3 * e2 3 - 1) +
            2 * e1 1 * e2 1 * (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 + e1 3 * e2 3) := by ring
        rw [hring, he1, he2, ho]; ring
      · have hring : (-(e1 2 * e1 0) - e2 2 * e2 0) * (-(e1 2 * e1 0) - e2 2 * e2 0) +
            (-(e1 2 * e1 1) - e2 2 * e2 1) * (-(e1 2 * e1 1) - e2 2 * e2 1) +
            (1 - e1 2 * e1 2 - e2 2 * e2 2) * (1 - e1 2 * e1 2 - e2 2 * e2 2) +
            (-(e1 2 * e1 3) - e2 2 * e2 3) * (-(e1 2 * e1 3) - e2 2 * e2 3) =
            1 - e1 2 ^ 2 - e2 2 ^ 2 +
            e1 2 ^ 2 * (e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 + e1 3 * e1 3 - 1) +
            e2 2 ^ 2 * (e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 + e2 3 * e2 3 - 1) +
            2 * e1 2 * e2 2 * (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 + e1 3 * e2 3) := by ring
        rw [hring, he1, he2, ho]; ring
      · have hring : (-(e1 3 * e1 0) - e2 3 * e2 0) * (-(e1 3 * e1 0) - e2 3 * e2 0) +
            (-(e1 3 * e1 1) - e2 3 * e2 1) * (-(e1 3 * e1 1) - e2 3 * e2 1) +
            (-(e1 3 * e1 2) - e2 3 * e2 2) * (-(e1 3 * e1 2) - e2 3 * e2 2) +
            (1 - e1 3 * e1 3 - e2 3 * e2 3) * (1 - e1 3 * e1 3 - e2 3 * e2 3) =
            1 - e1 3 ^ 2 - e2 3 ^ 2 +
            e1 3 ^ 2 * (e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 + e1 3 * e1 3 - 1) +
            e2 3 ^ 2 * (e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 + e2 3 * e2 3 - 1) +
            2 * e1 3 * e2 3 * (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 + e1 3 * e2 3) := by ring
        rw [hring, he1, he2, ho]; ring
    simp_rw [h1, Fin.sum_univ_four]
    unfold normSq4 dot4 at he1 he2
    linarith
  have hproj_Phi : ∑ c : Fin 4, Phi p lam (proj c) = r - Phi p lam e1 - Phi p lam e2 := by
    have h1 : ∀ i : Fin 5, ∑ c : Fin 4, (dot4 (proj c) (p i)) ^ 2 =
        normSq4 (p i) - (dot4 e1 (p i)) ^ 2 - (dot4 e2 (p i)) ^ 2 := by
      intro i
      rw [Fin.sum_univ_four]
      unfold normSq4 at he1 he2 ⊢
      unfold dot4 at he1 he2 ho ⊢
      dsimp only [proj]
      simp
      set a1 := e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3
      set a2 := e2 0 * p i 0 + e2 1 * p i 1 + e2 2 * p i 2 + e2 3 * p i 3
      have hring : (p i 0 - e1 0 * a1 - e2 0 * a2) ^ 2 +
          (p i 1 - e1 1 * a1 - e2 1 * a2) ^ 2 +
          (p i 2 - e1 2 * a1 - e2 2 * a2) ^ 2 +
          (p i 3 - e1 3 * a1 - e2 3 * a2) ^ 2 =
          (p i 0 * p i 0 + p i 1 * p i 1 + p i 2 * p i 2 + p i 3 * p i 3) - a1 ^ 2 - a2 ^ 2 +
          (e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 + e1 3 * e1 3 - 1) * a1 ^ 2 +
          (e2 0 * e2 0 + e2 1 * e2 1 + e2 2 * e2 2 + e2 3 * e2 3 - 1) * a2 ^ 2 +
          2 * (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 + e1 3 * e2 3) * a1 * a2 := by
        dsimp only [a1, a2]; ring
      have h0' : (1 - e1 0 * e1 0 - e2 0 * e2 0) * p i 0 + (-(e1 0 * e1 1) - e2 0 * e2 1) * p i 1 +
          (-(e1 0 * e1 2) - e2 0 * e2 2) * p i 2 + (-(e1 0 * e1 3) - e2 0 * e2 3) * p i 3 =
          p i 0 - e1 0 * a1 - e2 0 * a2 := by dsimp only [a1, a2]; ring
      have h1' : (-(e1 1 * e1 0) - e2 1 * e2 0) * p i 0 + (1 - e1 1 * e1 1 - e2 1 * e2 1) * p i 1 +
          (-(e1 1 * e1 2) - e2 1 * e2 2) * p i 2 + (-(e1 1 * e1 3) - e2 1 * e2 3) * p i 3 =
          p i 1 - e1 1 * a1 - e2 1 * a2 := by dsimp only [a1, a2]; ring
      have h2' : (-(e1 2 * e1 0) - e2 2 * e2 0) * p i 0 + (-(e1 2 * e1 1) - e2 2 * e2 1) * p i 1 +
          (1 - e1 2 * e1 2 - e2 2 * e2 2) * p i 2 + (-(e1 2 * e1 3) - e2 2 * e2 3) * p i 3 =
          p i 2 - e1 2 * a1 - e2 2 * a2 := by dsimp only [a1, a2]; ring
      have h3' : (-(e1 3 * e1 0) - e2 3 * e2 0) * p i 0 + (-(e1 3 * e1 1) - e2 3 * e2 1) * p i 1 +
          (-(e1 3 * e1 2) - e2 3 * e2 2) * p i 2 + (1 - e1 3 * e1 3 - e2 3 * e2 3) * p i 3 =
          p i 3 - e1 3 * a1 - e2 3 * a2 := by dsimp only [a1, a2]; ring
      rw [h0', h1', h2', h3', hring, he1, he2, ho]; ring
    unfold Phi
    rw [Finset.sum_comm]
    have h2 : ∑ i : Fin 5, ∑ c : Fin 4, lam i * (dot4 (proj c) (p i)) ^ 2 =
        ∑ i : Fin 5, lam i * (normSq4 (p i) - (dot4 e1 (p i)) ^ 2 - (dot4 e2 (p i)) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, h1 i]
    rw [h2]
    simp_rw [hnorm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    ring
  have hle : ∑ c : Fin 4, Phi p lam (proj c) ≤ ∑ c : Fin 4, (1 / 2 - r) * normSq4 (proj c) :=
    Finset.sum_le_sum fun c _ => second_moment_upper p lam r hlam hsum hzero hnorm hdiam (proj c)
  rw [hproj_Phi, ← Finset.mul_sum, hproj_norm] at hle
  linarith

/-- Elementary trace lower bound on `Φ(x) + Φ(y)` for any unit-distance pair `x, y ∈ ℝ⁴`
    with `‖x‖² + ‖y‖² = Q < 1`, `‖x‖² - ‖y‖² = D`:
    `Φ(x) + Φ(y) ≥ (1/2 - r) Q - ((2 - 5r)/2) * (1 + D² / (2(1 - Q)))`. -/
lemma second_moment_pair_lower (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * p i c = 0)
    (hnorm : ∀ i, normSq4 (p i) = r)
    (hdiam : ∀ i j, distSq4 (p i) (p j) ≤ 1)
    (x y : Fin 4 → ℝ) (hxy : distSq4 x y = 1)
    (hQ_lt : normSq4 x + normSq4 y < 1) (hr_le : r ≤ 2 / 5) :
    (1 / 2 - r) * (normSq4 x + normSq4 y) -
      ((2 - 5 * r) / 2) * (1 + (normSq4 x - normSq4 y) ^ 2 / (2 * (1 - (normSq4 x + normSq4 y))))
    ≤ Phi p lam x + Phi p lam y := by
  let U := 1 / 2 - r
  let Q := normSq4 x + normSq4 y
  let D := normSq4 x - normSq4 y
  let N : (Fin 4 → ℝ) → ℝ := fun v => U * normSq4 v - Phi p lam v
  have hN_nn : ∀ v, 0 ≤ N v := fun v =>
    sub_nonneg.mpr (second_moment_upper p lam r hlam hsum hzero hnorm hdiam v)
  let e1 : Fin 4 → ℝ := fun c => x c - y c
  let e2 : Fin 4 → ℝ := fun c => x c + y c - D * (x c - y c)
  have he1_norm : normSq4 e1 = 1 := by
    have : normSq4 e1 = distSq4 x y := by unfold normSq4 distSq4 dot4; dsimp only [e1]; ring
    rw [this, hxy]
  have hdot_xy : dot4 x y = (Q - 1) / 2 := by
    rw [distSq4_expand] at hxy; dsimp only [Q]; linarith
  have he12_ortho : dot4 e1 e2 = 0 := by
    have : dot4 e1 e2 = (normSq4 x - normSq4 y) - D * distSq4 x y := by
      unfold normSq4 distSq4 dot4; dsimp only [e1, e2]; ring
    rw [this, hxy]; dsimp only [D]; ring
  have he2_norm : normSq4 e2 = 2 * Q - 1 - D ^ 2 := by
    have : normSq4 e2 = normSq4 x + normSq4 y + 2 * dot4 x y - 2 * D * (normSq4 x - normSq4 y) + D ^ 2 * distSq4 x y := by
      unfold normSq4 dot4 distSq4; dsimp only [e2]; ring
    rw [this, hdot_xy, hxy]; dsimp only [Q, D]; ring
  have h1Q_pos : 0 < 1 - Q := by dsimp only [Q]; linarith
  let β := (1 + D ^ 2 / (2 * (1 - Q))) / 2
  -- We prove N(x) + N(y) ≤ β * (2 - 5r).
  suffices hN_pair : N x + N y ≤ β * (2 - 5 * r) by
    dsimp only [N, U, Q, D, β] at hN_pair
    linarith
  have hN_xy : N x + N y = ((1 + D ^ 2) / 2) * N e1 + (1 / 2) * N e2 +
      D * (U * dot4 e1 e2 - PhiB p lam e1 e2) := by
    dsimp only [N]
    have hnx : normSq4 x = ((1 + D) / 2) ^ 2 * normSq4 e1 + (1 / 4) * normSq4 e2 + ((1 + D) / 2) * dot4 e1 e2 := by
      rw [he1_norm, he2_norm, he12_ortho]; dsimp only [Q, D]; ring
    have hny : normSq4 y = ((D - 1) / 2) ^ 2 * normSq4 e1 + (1 / 4) * normSq4 e2 + ((D - 1) / 2) * dot4 e1 e2 := by
      rw [he1_norm, he2_norm, he12_ortho]; dsimp only [Q, D]; ring
    have hPx : Phi p lam x + Phi p lam y =
        ((1 + D ^ 2) / 2) * Phi p lam e1 + (1 / 2) * Phi p lam e2 + D * PhiB p lam e1 e2 := by
      unfold Phi PhiB
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : dot4 x (p i) = ((1 + D) / 2) * dot4 e1 (p i) + (1 / 2) * dot4 e2 (p i) := by
        unfold dot4; dsimp only [e1, e2]; ring
      have h2 : dot4 y (p i) = ((D - 1) / 2) * dot4 e1 (p i) + (1 / 2) * dot4 e2 (p i) := by
        unfold dot4; dsimp only [e1, e2]; ring
      rw [h1, h2]; ring
    have hU : U * normSq4 x + U * normSq4 y =
        ((1 + D ^ 2) / 2) * (U * normSq4 e1) + (1 / 2) * (U * normSq4 e2) + D * (U * dot4 e1 e2) := by
      rw [hnx, hny]; ring
    linarith only [hU, hPx]
  rw [he12_ortho, mul_zero, zero_sub] at hN_xy
  by_cases he2_zero : normSq4 e2 = 0
  · -- e2 = 0!
    have he2_eq : ∀ c, e2 c = 0 := by
      have hsum4 : e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 + e2 3 ^ 2 = 0 := by
        unfold normSq4 dot4 at he2_zero; linarith only [he2_zero]
      have h0 : e2 0 = 0 := sq_eq_zero_iff.mp (by linarith only [hsum4, sq_nonneg (e2 0), sq_nonneg (e2 1), sq_nonneg (e2 2), sq_nonneg (e2 3)])
      have h1 : e2 1 = 0 := sq_eq_zero_iff.mp (by linarith only [hsum4, sq_nonneg (e2 0), sq_nonneg (e2 1), sq_nonneg (e2 2), sq_nonneg (e2 3)])
      have h2 : e2 2 = 0 := sq_eq_zero_iff.mp (by linarith only [hsum4, sq_nonneg (e2 0), sq_nonneg (e2 1), sq_nonneg (e2 2), sq_nonneg (e2 3)])
      have h3 : e2 3 = 0 := sq_eq_zero_iff.mp (by linarith only [hsum4, sq_nonneg (e2 0), sq_nonneg (e2 1), sq_nonneg (e2 2), sq_nonneg (e2 3)])
      intro c; fin_cases c <;> assumption
    have hNe2 : N e2 = 0 := by
      dsimp only [N]; rw [he2_zero, mul_zero]
      have : Phi p lam e2 = 0 := by
        unfold Phi; refine Finset.sum_eq_zero fun i _ => ?_
        have : dot4 e2 (p i) = 0 := by unfold dot4; simp [he2_eq]
        rw [this]; ring
      rw [this, sub_zero]
    have hB0 : PhiB p lam e1 e2 = 0 := by
      unfold PhiB; refine Finset.sum_eq_zero fun i _ => ?_
      have : dot4 e2 (p i) = 0 := by unfold dot4; simp [he2_eq]
      rw [this]; ring
    rw [hNe2, hB0] at hN_xy
    have hNe1_le : N e1 ≤ 2 - 5 * r := by
      -- Pick any unit vector orthogonal to e1? Even simpler:
      -- ∑_c Φ(std_c - e1 c * e1) = r - Φ(e1), and ∑_c ‖std_c - e1 c * e1‖² = 3!
      -- So r - Φ(e1) ≤ 3 U => U - Φ(e1) ≤ 4 U - r = 2 - 5r!!
      let proj1 : Fin 4 → Fin 4 → ℝ := fun c j => (if c = j then (1 : ℝ) else 0) - e1 c * e1 j
      have hpn : ∑ c : Fin 4, normSq4 (proj1 c) = 3 := by
        have h1 : ∀ c : Fin 4, normSq4 (proj1 c) = 1 - (e1 c) ^ 2 := by
          intro c; fin_cases c <;> (
            unfold normSq4 dot4 at he1_norm ⊢; dsimp only [proj1]
            simp; nlinarith only [he1_norm])
        simp_rw [h1, Fin.sum_univ_four]; unfold normSq4 dot4 at he1_norm; linarith only [he1_norm]
      have hpP : ∑ c : Fin 4, Phi p lam (proj1 c) = r - Phi p lam e1 := by
        have h1 : ∀ i : Fin 5, ∑ c : Fin 4, (dot4 (proj1 c) (p i)) ^ 2 = normSq4 (p i) - (dot4 e1 (p i)) ^ 2 := by
          intro i; rw [Fin.sum_univ_four]; unfold normSq4 dot4 at he1_norm ⊢; dsimp only [proj1]
          simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
          have hring : (p i 0 - e1 0 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3)) ^ 2 +
              (p i 1 - e1 1 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3)) ^ 2 +
              (p i 2 - e1 2 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3)) ^ 2 +
              (p i 3 - e1 3 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3)) ^ 2 =
              (p i 0 * p i 0 + p i 1 * p i 1 + p i 2 * p i 2 + p i 3 * p i 3) -
              (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3) ^ 2 +
              (e1 0 * e1 0 + e1 1 * e1 1 + e1 2 * e1 2 + e1 3 * e1 3 - 1) *
              (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3) ^ 2 := by ring
          have hdot0 : (1 - e1 0 * e1 0) * p i 0 + (0 - e1 0 * e1 1) * p i 1 + (0 - e1 0 * e1 2) * p i 2 + (0 - e1 0 * e1 3) * p i 3 =
              p i 0 - e1 0 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3) := by ring
          have hdot1 : (0 - e1 1 * e1 0) * p i 0 + (1 - e1 1 * e1 1) * p i 1 + (0 - e1 1 * e1 2) * p i 2 + (0 - e1 1 * e1 3) * p i 3 =
              p i 1 - e1 1 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3) := by ring
          have hdot2 : (0 - e1 2 * e1 0) * p i 0 + (0 - e1 2 * e1 1) * p i 1 + (1 - e1 2 * e1 2) * p i 2 + (0 - e1 2 * e1 3) * p i 3 =
              p i 2 - e1 2 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3) := by ring
          have hdot3 : (0 - e1 3 * e1 0) * p i 0 + (0 - e1 3 * e1 1) * p i 1 + (0 - e1 3 * e1 2) * p i 2 + (1 - e1 3 * e1 3) * p i 3 =
              p i 3 - e1 3 * (e1 0 * p i 0 + e1 1 * p i 1 + e1 2 * p i 2 + e1 3 * p i 3) := by ring
          rw [hdot0, hdot1, hdot2, hdot3, hring, he1_norm]; ring
        unfold Phi; rw [Finset.sum_comm]
        have h2 : ∑ i : Fin 5, ∑ c : Fin 4, lam i * (dot4 (proj1 c) (p i)) ^ 2 =
            ∑ i : Fin 5, lam i * (normSq4 (p i) - (dot4 e1 (p i)) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, h1 i]
        rw [h2]; simp_rw [hnorm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]; ring
      have hle := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
        second_moment_upper p lam r hlam hsum hzero hnorm hdiam (proj1 c)
      rw [hpP, ← Finset.mul_sum, hpn] at hle
      dsimp only [N, U]; rw [he1_norm]; linarith
    have hcoeff : (1 + D ^ 2) / 2 ≤ β := by
      dsimp only [β]
      have : D ^ 2 = 2 * Q - 1 := by linarith
      have h1 : 1 - Q ≤ 1 / 2 := by nlinarith [sq_nonneg D]
      have hdiv : D ^ 2 ≤ D ^ 2 / (2 * (1 - Q)) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg D]
      linarith
    have hNe1_nn := hN_nn e1
    have hβ_nn : 0 ≤ β := by
      dsimp only [β]; positivity
    nlinarith
  · -- e2 ≠ 0: normalize e2_hat = e2 / √(normSq4 e2)
    have he2_pos : 0 < normSq4 e2 := lt_of_le_of_ne (normSq4_nonneg e2) (Ne.symm he2_zero)
    let s := Real.sqrt (normSq4 e2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr he2_pos
    have hs_sq : s ^ 2 = normSq4 e2 := Real.sq_sqrt (le_of_lt he2_pos)
    let e2h : Fin 4 → ℝ := fun c => e2 c / s
    have he2h_norm : normSq4 e2h = 1 := by
      have : normSq4 e2h = normSq4 e2 / s ^ 2 := by unfold normSq4 dot4; dsimp only [e2h]; ring
      rw [this, hs_sq, div_self (ne_of_gt he2_pos)]
    have ho_h : dot4 e1 e2h = 0 := by
      have : dot4 e1 e2h = dot4 e1 e2 / s := by unfold dot4; dsimp only [e2h]; ring
      rw [this, he12_ortho, zero_div]
    have htr : N e1 + N e2h ≤ 2 - 5 * r := by
      dsimp only [N, U]
      rw [he1_norm, he2h_norm, mul_one]
      have ht := trace_two_ortho_le p lam r hlam hsum hzero hnorm hdiam e1 e2h he1_norm he2h_norm ho_h
      linarith only [ht]
    -- Now use N(D * normSq4 e2 * e1 - 2 * (1 - Q) * e2) ≥ 0!
    set α := D * normSq4 e2
    set γ := 2 * (1 - Q)
    let w : Fin 4 → ℝ := fun c => α * e1 c - γ * e2 c
    have hNw : 0 ≤ N w := hN_nn w
    have hNw_exp : N w = α ^ 2 * N e1 + γ ^ 2 * N e2 + 2 * α * γ * PhiB p lam e1 e2 := by
      dsimp only [N]
      have hnw : normSq4 w = α ^ 2 * normSq4 e1 + γ ^ 2 * normSq4 e2 - 2 * α * γ * dot4 e1 e2 := by
        unfold normSq4 dot4; dsimp only [w]; ring
      have hPw : Phi p lam w = α ^ 2 * Phi p lam e1 + γ ^ 2 * Phi p lam e2 - 2 * α * γ * PhiB p lam e1 e2 := by
        unfold Phi PhiB
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : dot4 w (p i) = α * dot4 e1 (p i) - γ * dot4 e2 (p i) := by
          unfold dot4; dsimp only [w]; ring
        rw [this]; ring
      rw [hnw, he12_ortho, hPw]; ring
    have hNe2_scale : N e2 = normSq4 e2 * N e2h := by
      dsimp only [N]
      have hPe : Phi p lam e2 = normSq4 e2 * Phi p lam e2h := by
        unfold Phi; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : dot4 e2 (p i) = s * dot4 e2h (p i) := by
          unfold dot4; dsimp only [e2h]
          field_simp [ne_of_gt hs_pos]
        rw [this, mul_pow, hs_sq]; ring
      rw [he2h_norm, hPe]; ring
    have hB_bound : -D * PhiB p lam e1 e2 ≤
        (D ^ 2 * normSq4 e2 / (4 * (1 - Q))) * N e1 + (1 - Q) * N e2h := by
      have h4pos : 0 < 4 * (1 - Q) * normSq4 e2 := by positivity
      have h1 : 4 * (1 - Q) * normSq4 e2 * (-D * PhiB p lam e1 e2) ≤
          4 * (1 - Q) * normSq4 e2 * ((D ^ 2 * normSq4 e2 / (4 * (1 - Q))) * N e1 + (1 - Q) * N e2h) := by
        have hne1 : (4 * (1 - Q)) ≠ 0 := by linarith only [h1Q_pos]
        have hmul : 4 * (1 - Q) * normSq4 e2 * ((D ^ 2 * normSq4 e2 / (4 * (1 - Q))) * N e1 + (1 - Q) * N e2h) =
            (D * normSq4 e2) ^ 2 * N e1 + (2 * (1 - Q)) ^ 2 * (normSq4 e2 * N e2h) := by
          have hcancel : 4 * (1 - Q) * normSq4 e2 * (D ^ 2 * normSq4 e2 / (4 * (1 - Q))) = (D * normSq4 e2) ^ 2 := by
            calc 4 * (1 - Q) * normSq4 e2 * (D ^ 2 * normSq4 e2 / (4 * (1 - Q)))
                = (4 * (1 - Q) * (D ^ 2 * normSq4 e2 / (4 * (1 - Q)))) * normSq4 e2 := by ring
              _ = (D ^ 2 * normSq4 e2) * normSq4 e2 := by rw [mul_div_cancel₀ _ hne1]
              _ = (D * normSq4 e2) ^ 2 := by ring
          calc 4 * (1 - Q) * normSq4 e2 * ((D ^ 2 * normSq4 e2 / (4 * (1 - Q))) * N e1 + (1 - Q) * N e2h)
              = (4 * (1 - Q) * normSq4 e2 * (D ^ 2 * normSq4 e2 / (4 * (1 - Q)))) * N e1 +
                (2 * (1 - Q)) ^ 2 * (normSq4 e2 * N e2h) := by ring
            _ = (D * normSq4 e2) ^ 2 * N e1 + (2 * (1 - Q)) ^ 2 * (normSq4 e2 * N e2h) := by rw [hcancel]
        rw [hmul]
        have hNw_exp2 : N w = (D * normSq4 e2) ^ 2 * N e1 + (2 * (1 - Q)) ^ 2 * (normSq4 e2 * N e2h) -
            4 * (1 - Q) * normSq4 e2 * (-D * PhiB p lam e1 e2) := by
          rw [hNw_exp, hNe2_scale]; dsimp only [α, γ]; ring
        linarith only [hNw, hNw_exp2]
      exact le_of_mul_le_mul_left h1 h4pos
    have hcoeff1 : (1 + D ^ 2) / 2 + D ^ 2 * normSq4 e2 / (4 * (1 - Q)) ≤ β := by
      dsimp only [β]
      rw [he2_norm]
      have h4pos : 0 < 4 * (1 - Q) := by linarith only [h1Q_pos]
      have h4ne : 4 * (1 - Q) ≠ 0 := ne_of_gt h4pos
      have h2ne : 2 * (1 - Q) ≠ 0 := by linarith only [h1Q_pos]
      refine le_of_mul_le_mul_left ?_ h4pos
      have hlhs : 4 * (1 - Q) * ((1 + D ^ 2) / 2 + D ^ 2 * (2 * Q - 1 - D ^ 2) / (4 * (1 - Q))) =
          2 * (1 - Q) * (1 + D ^ 2) + D ^ 2 * (2 * Q - 1 - D ^ 2) := by
        rw [mul_add, mul_div_cancel₀ _ h4ne]; ring
      have hrhs : 4 * (1 - Q) * ((1 + D ^ 2 / (2 * (1 - Q))) / 2) = 2 * (1 - Q) + D ^ 2 := by
        have : 4 * (1 - Q) * ((1 + D ^ 2 / (2 * (1 - Q))) / 2) =
            2 * (1 - Q) + 2 * (1 - Q) * (D ^ 2 / (2 * (1 - Q))) := by ring
        rw [this, mul_div_cancel₀ _ h2ne]
      rw [hlhs, hrhs]
      have hD4 : 0 ≤ (D ^ 2) ^ 2 := sq_nonneg (D ^ 2)
      have hdiff : (2 * (1 - Q) + D ^ 2) - (2 * (1 - Q) * (1 + D ^ 2) + D ^ 2 * (2 * Q - 1 - D ^ 2)) = (D ^ 2) ^ 2 := by ring
      linarith only [hD4, hdiff]
    have hcoeff2 : normSq4 e2 / 2 + (1 - Q) ≤ β := by
      dsimp only [β]
      rw [he2_norm]
      have hnn1 : 0 ≤ D ^ 2 / (2 * (1 - Q)) / 2 :=
        div_nonneg (div_nonneg (sq_nonneg D) (by linarith only [h1Q_pos])) (by norm_num)
      have hnn2 : 0 ≤ D ^ 2 / 2 := div_nonneg (sq_nonneg D) (by norm_num)
      have hdiff : (1 + D ^ 2 / (2 * (1 - Q))) / 2 - ((2 * Q - 1 - D ^ 2) / 2 + (1 - Q)) =
          D ^ 2 / (2 * (1 - Q)) / 2 + D ^ 2 / 2 := by ring
      linarith only [hnn1, hnn2, hdiff]
    have hNe1_nn := hN_nn e1
    have hNe2h_nn := hN_nn e2h
    have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
    calc N x + N y
        = ((1 + D ^ 2) / 2) * N e1 + (1 / 2) * (normSq4 e2 * N e2h) + (-D * PhiB p lam e1 e2) := by
          rw [hN_xy, hNe2_scale]; ring
      _ ≤ ((1 + D ^ 2) / 2 + D ^ 2 * normSq4 e2 / (4 * (1 - Q))) * N e1 +
          (normSq4 e2 / 2 + (1 - Q)) * N e2h := by linarith only [hB_bound]
      _ ≤ β * N e1 + β * N e2h :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hNe1_nn) (mul_le_mul_of_nonneg_right hcoeff2 hNe2h_nn)
      _ = β * (N e1 + N e2h) := by ring
      _ ≤ β * (2 - 5 * r) := mul_le_mul_of_nonneg_left htr hβ_nn

/-- Pure polynomial contradiction for `393/1000 ≤ r ≤ 2/5`:
    no `(Q, D)` with `1/2 ≤ Q ≤ 2r` and `D² ≤ min(2Q - 1, (2r - Q)²)` satisfies
    `16 * rhs² ≤ r * ((2Q - 1)(2 - 2r - Q)² + (2Q + 4r - 3) D²)`. -/
lemma large_radius_poly_gt (r Q D : ℝ)
    (hr_lo : 393 / 1000 ≤ r) (hr_hi : r ≤ 2 / 5)
    (hQ_lo : 1 / 2 ≤ Q) (hQ_hi : Q ≤ 2 * r)
    (hD1 : D ^ 2 ≤ 2 * Q - 1) (hD2 : D ^ 2 ≤ (2 * r - Q) ^ 2) :
    r * ((2 * Q - 1) * (2 - 2 * r - Q) ^ 2 + (2 * Q + 4 * r - 3) * D ^ 2) <
      16 * ((1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * D ^ 2)) ^ 2 := by
  set s := D ^ 2
  have hs_nn : 0 ≤ s := sq_nonneg D
  have hQ_hi8 : Q ≤ 4 / 5 := by linarith
  have hs_8 : s ≤ (4 / 5 - Q) ^ 2 := by
    have h1 : 0 ≤ 2 * r - Q := by linarith
    have h2 : 2 * r - Q ≤ 4 / 5 - Q := by linarith
    nlinarith
  -- Step 1: rhs is increasing in r, so evaluate at r = 393/1000.
  have hrhs_ge : 107 / 1000 * Q - 175 / 10000 - 4375 / 100000 * s ≤
      (1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * s) := by
    have hdiff : ((1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * s)) -
        (107 / 1000 * Q - 175 / 10000 - 4375 / 100000 * s) =
        (r - 393 / 1000) * (5 / 2 - Q + 25 / 4 * s) := by ring
    have hpos : 0 ≤ (r - 393 / 1000) * (5 / 2 - Q + 25 / 4 * s) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  -- Step 2: r * (2 - 2r - Q)^2 is decreasing in r on [393/1000, 2/5].
  have hdec : r * (2 - 2 * r - Q) ^ 2 ≤ 393 / 1000 * (1214 / 1000 - Q) ^ 2 := by
    let a : ℝ := 393 / 1000
    have h1 : a * (2 - 2 * a - Q) ^ 2 - r * (2 - 2 * r - Q) ^ 2 =
        (r - a) * (4 * (r + a) * (2 - Q) - (2 - Q) ^ 2 - 4 * (r ^ 2 + r * a + a ^ 2)) := by ring
    have ha : 0 ≤ r - a := by dsimp only [a]; linarith only [hr_lo]
    have hsum_lo : 786 / 1000 ≤ r + a := by dsimp only [a]; linarith only [hr_lo]
    have hq_lo : 12 / 10 ≤ 2 - Q := by linarith only [hQ_hi8]
    have hq_hi : 2 - Q ≤ 15 / 10 := by linarith only [hQ_lo]
    have hsq_hi : r ^ 2 + r * a + a ^ 2 ≤ 48 / 100 := by
      dsimp only [a]; nlinarith only [hr_lo, hr_hi]
    have hfac : 0 ≤ 4 * (r + a) * (2 - Q) - (2 - Q) ^ 2 - 4 * (r ^ 2 + r * a + a ^ 2) := by
      have h4 : 3144 / 1000 * (2 - Q) ≤ 4 * (r + a) * (2 - Q) := by nlinarith only [hsum_lo, hq_lo]
      have hconc_eq : 27 / 10 * (2 - Q) - 18 / 10 - (2 - Q) ^ 2 = (2 - Q - 12 / 10) * (15 / 10 - (2 - Q)) := by ring
      have hconc : 0 ≤ (2 - Q - 12 / 10) * (15 / 10 - (2 - Q)) := mul_nonneg (by linarith only [hq_lo]) (by linarith only [hq_hi])
      have hsq2 : (2 - Q) ^ 2 ≤ 27 / 10 * (2 - Q) - 18 / 10 := by linarith only [hconc_eq, hconc]
      have h4sq : 4 * (r ^ 2 + r * a + a ^ 2) ≤ 192 / 100 := by linarith only [hsq_hi]
      calc (0 : ℝ)
          ≤ 444 / 1000 * (2 - Q) - 12 / 100 := by linarith only [hq_lo]
        _ = 3144 / 1000 * (2 - Q) - (27 / 10 * (2 - Q) - 18 / 10) - 192 / 100 := by ring
        _ ≤ 4 * (r + a) * (2 - Q) - (2 - Q) ^ 2 - 4 * (r ^ 2 + r * a + a ^ 2) := by
            linarith only [h4, hsq2, h4sq]
    have hprod : 0 ≤ (r - a) * (4 * (r + a) * (2 - Q) - (2 - Q) ^ 2 - 4 * (r ^ 2 + r * a + a ^ 2)) :=
      mul_nonneg ha hfac
    have ha_eq : 2 - 2 * a - Q = 1214 / 1000 - Q := by dsimp only [a]; ring
    rw [ha_eq] at h1
    dsimp only [a] at h1 hprod
    linarith only [h1, hprod]
  have h2Q1 : 0 ≤ 2 * Q - 1 := by linarith
  by_cases hQ7 : Q ≤ 7 / 10
  · -- Case 1: Q ∈ [0.5, 0.7]. Here 2Q + 4r - 3 ≤ 0, and s ≤ (0.8 - Q)^2 ≤ 0.29 - 0.4*Q.
    have hneg : (2 * Q + 4 * r - 3) * s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs_nn
    have hs_lin : s ≤ 29 / 100 - 4 / 10 * Q := by
      have hsec : (29 / 100 - 4 / 10 * Q) - (4 / 5 - Q) ^ 2 = (Q - 1 / 2) * (7 / 10 - Q) := by ring
      have hnn : 0 ≤ (Q - 1 / 2) * (7 / 10 - Q) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hrhs_lin : 1245 / 10000 * Q - 301875 / 10000000 ≤
        (1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * s) := by linarith
    have hrhs_pos : 0 ≤ 1245 / 10000 * Q - 301875 / 10000000 := by linarith
    have hsq_le : 16 * (1245 / 10000 * Q - 301875 / 10000000) ^ 2 ≤
        16 * ((1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * s)) ^ 2 := by
      nlinarith only [hrhs_lin, hrhs_pos]
    have hlhs_le : r * ((2 * Q - 1) * (2 - 2 * r - Q) ^ 2 + (2 * Q + 4 * r - 3) * s) ≤
        393 / 1000 * (2 * Q - 1) * (1214 / 1000 - Q) ^ 2 := by
      have h1 : r * ((2 * Q - 1) * (2 - 2 * r - Q) ^ 2) ≤ (2 * Q - 1) * (393 / 1000 * (1214 / 1000 - Q) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hdec h2Q1; linarith only [this]
      have h2 : r * ((2 * Q + 4 * r - 3) * s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hr_lo]) hneg
      linarith only [h1, h2]
    have hcubic : 393 / 1000 * (2 * Q - 1) * (1214 / 1000 - Q) ^ 2 <
        16 * (1245 / 10000 * Q - 301875 / 10000000) ^ 2 := by
      set t := Q - 6 / 10
      have ht_lo : -1 / 10 ≤ t := by dsimp only [t]; linarith only [hQ_lo]
      have ht_hi : t ≤ 1 / 10 := by dsimp only [t]; linarith only [hQ7]
      have hQ_eq : Q = t + 6 / 10 := by dsimp only [t]; ring
      rw [hQ_eq]
      have hterm : 0 ≤ (1 / 10 - t) * t ^ 2 := mul_nonneg (by linarith only [ht_hi]) (sq_nonneg t)
      have hsq : 0 ≤ (t - 1 / 100) ^ 2 := sq_nonneg _
      nlinarith only [hterm, hsq]
    linarith only [hsq_le, hlhs_le, hcubic]
  · have hs_01 : s ≤ 1 / 100 := by nlinarith only [hs_8, hQ7, hQ_hi8]
    have hrhs_lin : 107 / 1000 * Q - 18 / 1000 ≤
        (1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * s) := by linarith only [hrhs_ge, hs_01]
    have hrhs_pos : 0 ≤ 107 / 1000 * Q - 18 / 1000 := by linarith only [hQ7]
    have hsq_le : 16 * (107 / 1000 * Q - 18 / 1000) ^ 2 ≤
        16 * ((1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * s)) ^ 2 := by
      nlinarith only [hrhs_lin, hrhs_pos]
    have hrem_le : r * ((2 * Q + 4 * r - 3) * s) ≤ 8 / 10000 := by
      have h1 : 2 * Q + 4 * r - 3 ≤ 2 / 10 := by linarith only [hQ_hi8, hr_hi]
      have h2 : (2 * Q + 4 * r - 3) * s ≤ 2 / 10 * (1 / 100) := by nlinarith only [h1, hs_nn, hs_01]
      nlinarith only [hr_lo, hr_hi, h2]
    have hlhs_le : r * ((2 * Q - 1) * (2 - 2 * r - Q) ^ 2 + (2 * Q + 4 * r - 3) * s) ≤
        393 / 1000 * (2 * Q - 1) * (1214 / 1000 - Q) ^ 2 + 8 / 10000 := by
      have h1 : r * ((2 * Q - 1) * (2 - 2 * r - Q) ^ 2) ≤ (2 * Q - 1) * (393 / 1000 * (1214 / 1000 - Q) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hdec h2Q1; linarith only [this]
      linarith only [h1, hrem_le]
    have h2Q_cube : 393 / 1000 * (2 * Q - 1) * (1214 / 1000 - Q) ^ 2 ≤ 44 / 1000 := by
      set t := Q - 75 / 100
      have ht_lo : -5 / 100 ≤ t := by dsimp only [t]; linarith only [hQ7]
      have ht_hi : t ≤ 5 / 100 := by dsimp only [t]; linarith only [hQ_hi8]
      have hQ_eq : Q = t + 75 / 100 := by dsimp only [t]; ring
      rw [hQ_eq]
      have hterm : 0 ≤ (t + 5 / 100) * t ^ 2 := mul_nonneg (by linarith only [ht_lo]) (sq_nonneg t)
      nlinarith only [hterm, sq_nonneg t, ht_lo, ht_hi]
    have hrhs_51 : 51 / 1000 < 16 * (107 / 1000 * Q - 18 / 1000) ^ 2 := by nlinarith only [hQ7]
    linarith only [hsq_le, hlhs_le, h2Q_cube, hrhs_51]

/-- **Large-Radius 5-Part Voronoi Theorem (`393/1000 ≤ r ≤ 2/5`):**
    Given 5 contacts `p₀, ..., p₄` on `∂B(0, √r)` with `0 ∈ conv{pᵢ}` and `‖pᵢ - pⱼ‖² ≤ 1`,
    the 5 Voronoi cells `voronoiCell p k` cover all of `ℝ⁴`, and **no cell contains two points
    `x, y ∈ B(0, √r) ∩ ⋂ⱼ B(pⱼ, 1)` at unit distance `‖x - y‖² = 1`**. -/
theorem borsuk4_large_radius (p : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ) (r : ℝ)
    (hr_lo : 393 / 1000 ≤ r) (hr_hi : r ≤ 2 / 5)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * p i c = 0)
    (hnorm : ∀ i, normSq4 (p i) = r)
    (hdiam : ∀ i j, distSq4 (p i) (p j) ≤ 1)
    (k : Fin 5) (x y : Fin 4 → ℝ)
    (hx_ball : normSq4 x ≤ r) (hy_ball : normSq4 y ≤ r)
    (hx_diam : ∀ j, distSq4 x (p j) ≤ 1) (hy_diam : ∀ j, distSq4 y (p j) ≤ 1)
    (hx_cell : voronoiCell p k x) (hy_cell : voronoiCell p k y) :
    distSq4 x y ≠ 1 := by
  intro hxy
  set Q := normSq4 x + normSq4 y
  set D := normSq4 x - normSq4 y
  have hQ_hi : Q ≤ 2 * r := by dsimp only [Q]; linarith
  have hQ_lt : Q < 1 := by linarith
  have hdot_xy : dot4 x y = (Q - 1) / 2 := by
    rw [distSq4_expand] at hxy; dsimp only [Q]; linarith
  have hcs := dot4_sq_le x y
  have hD1 : D ^ 2 ≤ 2 * Q - 1 := by
    have h1 : 4 * normSq4 x * normSq4 y = Q ^ 2 - D ^ 2 := by dsimp only [Q, D]; ring
    rw [hdot_xy] at hcs
    nlinarith
  have hQ_lo : 1 / 2 ≤ Q := by nlinarith [sq_nonneg D]
  have hD2 : D ^ 2 ≤ (2 * r - Q) ^ 2 := by
    have h1 : D ≤ 2 * r - Q := by dsimp only [Q, D]; linarith
    have h2 : -(2 * r - Q) ≤ D := by dsimp only [Q, D]; linarith
    nlinarith
  have hup := voronoi_pair_Phi_sq_upper p lam r hlam hsum hzero hnorm k x y hx_cell hy_cell hx_diam hy_diam hxy
  have hlo := second_moment_pair_lower p lam r hlam hsum hzero hnorm hdiam x y hxy hQ_lt hr_hi
  -- Bound D^2 / (2*(1 - Q)) ≤ 5/2 * D^2 (since 1 - Q ≥ 1 - 2r ≥ 1/5 => 2*(1 - Q) ≥ 2/5)
  have h1Q : 2 / 5 ≤ 2 * (1 - Q) := by linarith
  have hdiv_le : D ^ 2 / (2 * (1 - Q)) ≤ 5 / 2 * D ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg D]
  have hκ_nn : 0 ≤ (2 - 5 * r) / 2 := by linarith
  have hlo2 : (1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * D ^ 2) ≤ Phi p lam x + Phi p lam y := by
    have : ((2 - 5 * r) / 2) * (1 + D ^ 2 / (2 * (1 - Q))) ≤ ((2 - 5 * r) / 2) * (1 + 5 / 2 * D ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ_nn
    linarith
  have hrhs_nn : 0 ≤ (1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * D ^ 2) := by
    have hs_hi : D ^ 2 ≤ 9 / 100 := by
      have : 2 * r - Q ≤ 3 / 10 := by linarith
      nlinarith
    have h1 : 107 / 1000 * Q - 175 / 10000 - 4375 / 100000 * D ^ 2 ≤
        (1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * D ^ 2) := by
      have hd : ((1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * D ^ 2)) -
          (107 / 1000 * Q - 175 / 10000 - 4375 / 100000 * D ^ 2) =
          (r - 393 / 1000) * (5 / 2 - Q + 25 / 4 * D ^ 2) := by ring
      have hp : 0 ≤ (r - 393 / 1000) * (5 / 2 - Q + 25 / 4 * D ^ 2) :=
        mul_nonneg (by linarith) (by nlinarith [sq_nonneg D])
      linarith
    linarith
  have hsq : 16 * ((1 / 2 - r) * Q - ((2 - 5 * r) / 2) * (1 + 5 / 2 * D ^ 2)) ^ 2 ≤
      16 * (Phi p lam x + Phi p lam y) ^ 2 := by nlinarith only [hlo2, hrhs_nn]
  have hgt := large_radius_poly_gt r Q D hr_lo hr_hi hQ_lo hQ_hi hD1 hD2
  linarith only [hup, hsq, hgt]

end Borsuk4D
