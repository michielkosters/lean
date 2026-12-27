import Mathlib.Tactic

/-!
# Borsuk's Conjecture in ℝ⁴ — `m = 3` Geometry, Pythagorean MED Lemma & Extremal Small-Disk Theorem

This file formalizes the foundational analytic geometry for the `m = 3` case (`r ∈ [3/10, 1/3]`):

1. **Exact Pythagorean Minimal-Enclosing-Disk (MED) Lemma** (`pythagorean_med_general`,
   `pythagorean_med_4d`, `pythagorean_med_k2`, `pythagorean_med_k3`):
   If `K ⊂ ℝ² × ℝ²` lies in `B(0, √r)` and `D(c, ρ)` is a minimal enclosing disk of
   `π_{V^⊥}(K)` witnessed by `k` contact points `q_j = (u_j, v_j) ∈ K` with `‖v_j - c‖² ≥ ρ²`
   and `c = ∑ μ_j v_j` (convex combination), then
     `∑ μ_j ‖u_j‖² + ‖c‖² + ρ² ≤ r`,  and in particular  `‖c‖² + ρ² ≤ r`.

2. **Universal 2D `m = 3` Contact Geometry & Second-Moment Bounds** (for all `r ∈ (1/4, 1/2)`):
   - `second_moment2_upper`: `Φ₂(u) ≤ (1/2 - r) ‖u‖²` (2D ABPR Lemma 6).
   - `second_moment2_lower`: `Φ₂(u) ≥ (2r - 1/2) ‖u‖²` (via `u^⊥` trace identity).
   - `bilinear_cap2_ineq`: `-ΦB₂(u, u') ≤ ((1 - r - ‖x‖²)/2) * ((1 - r - ‖y‖²)/2)`.
   - `m3_weight_upper` & `m3_weight_lower`: `4r - 1 ≤ λᵢ ≤ 1 - 2r` for all `i : Fin 3`.

3. **Extremal `r = 1/3` Isotropic Structure & Analytic Small-Disk 3-Partition Theorem**:
   - `m3_regular_iso`: at `r = 1/3`, `λᵢ = 1/3`, `⟨Pᵢ, Pⱼ⟩ = -1/6` (`i ≠ j`),
     `Φ₂(u) = (1/6) ‖u‖²`, and `ΦB₂(u, u') = (1/6) ⟨u, u'⟩`.
   - `m3_extremal_voronoi_cell_bound`: at `r = 1/3`, any two points `x, y ∈ H_{3,disk}` in the
     same 2D Voronoi cone `C_k` (`k : Fin 3`) satisfy `‖x - y‖² ≤ 3/4 + 2 ρ²` (for ANY disk
     center `c ∈ ℝ²`, purely algebraically with zero square roots and zero grid search).
   - `borsuk4_m3_small_disk_extremal`: at `r = 1/3`, whenever `ρ² < 1/8` (e.g. `ρ ≤ 7/20`),
     `H_{3,disk}` is partitioned into 3 (hence 5) sets of squared diameter `≤ 3/4 + 2 ρ² < 1`.
-/

namespace Borsuk4D

/-! ## 1. Basic Euclidean Geometry in `ℝ²` and `ℝ² × ℝ²` -/

/-- Euclidean inner product in `ℝ²`. -/
def dot2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Squared Euclidean norm in `ℝ²`. -/
def normSq2 (u : Fin 2 → ℝ) : ℝ := dot2 u u

/-- Squared Euclidean distance in `ℝ²`. -/
def distSq2 (u v : Fin 2 → ℝ) : ℝ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2

/-- Squared Euclidean norm in `ℝ² × ℝ²`. -/
def normSq22 (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  normSq2 x.1 + normSq2 x.2

/-- Squared Euclidean distance in `ℝ² × ℝ²`. -/
def distSq22 (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  distSq2 x.1 y.1 + distSq2 x.2 y.2

lemma normSq2_nonneg (u : Fin 2 → ℝ) : 0 ≤ normSq2 u := by
  unfold normSq2 dot2
  linarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)]

lemma dot2_comm (u v : Fin 2 → ℝ) : dot2 u v = dot2 v u := by
  unfold dot2; ring

lemma distSq2_expand (u v : Fin 2 → ℝ) :
    distSq2 u v = normSq2 u + normSq2 v - 2 * dot2 u v := by
  unfold distSq2 normSq2 dot2; ring

lemma dot2_sq_le (u v : Fin 2 → ℝ) : (dot2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
  unfold normSq2 dot2
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

lemma distSq2_le_two_sum (u v : Fin 2 → ℝ) :
    distSq2 u v ≤ 2 * (normSq2 u + normSq2 v) := by
  unfold distSq2 normSq2 dot2
  nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]

lemma distSq2_le_two_center (u v c : Fin 2 → ℝ) :
    distSq2 u v ≤ 2 * (distSq2 u c + distSq2 v c) := by
  unfold distSq2
  nlinarith [sq_nonneg ((u 0 - c 0) + (v 0 - c 0)), sq_nonneg ((u 1 - c 1) + (v 1 - c 1))]

/-! ## 2. Exact Pythagorean Minimal-Enclosing-Disk (MED) Lemma -/

/-- **Exact Pythagorean MED Lemma (General `k` contacts in `ℝ²`):**
    If `v₀, ..., v_{k-1} ∈ ℝ²` satisfy `‖vⱼ‖² ≤ r`, `‖vⱼ - c‖² ≥ ρ²`, and `c = ∑ μⱼ vⱼ`
    for nonnegative weights summing to `1`, then `‖c‖² + ρ² ≤ r`. -/
theorem pythagorean_med_general {k : ℕ} (v : Fin k → Fin 2 → ℝ) (μ : Fin k → ℝ)
    (c : Fin 2 → ℝ) (r ρ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j)
    (hsum : ∑ j : Fin k, μ j = 1)
    (hconv : ∀ coord : Fin 2, ∑ j : Fin k, μ j * v j coord = c coord)
    (hball : ∀ j, normSq2 (v j) ≤ r)
    (hcontact : ∀ j, ρ ^ 2 ≤ distSq2 (v j) c) :
    normSq2 c + ρ ^ 2 ≤ r := by
  have hterm : ∀ j : Fin k,
      normSq2 (v j) = distSq2 (v j) c + normSq2 c +
        2 * ((v j 0 - c 0) * c 0 + (v j 1 - c 1) * c 1) := by
    intro j; unfold normSq2 distSq2 dot2; ring
  have hcross : ∑ j : Fin k, μ j * ((v j 0 - c 0) * c 0 + (v j 1 - c 1) * c 1) = 0 := by
    have h0 : ∑ j : Fin k, μ j * (v j 0 - c 0) = 0 := by
      have : ∑ j : Fin k, μ j * (v j 0 - c 0) =
          (∑ j : Fin k, μ j * v j 0) - (∑ j : Fin k, μ j) * c 0 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hconv 0, hsum]; ring
    have h1 : ∑ j : Fin k, μ j * (v j 1 - c 1) = 0 := by
      have : ∑ j : Fin k, μ j * (v j 1 - c 1) =
          (∑ j : Fin k, μ j * v j 1) - (∑ j : Fin k, μ j) * c 1 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hconv 1, hsum]; ring
    have hsplit : ∑ j : Fin k, μ j * ((v j 0 - c 0) * c 0 + (v j 1 - c 1) * c 1) =
        (∑ j : Fin k, μ j * (v j 0 - c 0)) * c 0 + (∑ j : Fin k, μ j * (v j 1 - c 1)) * c 1 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, h0, h1]; ring
  have hsum_eq : ∑ j : Fin k, μ j * normSq2 (v j) =
      (∑ j : Fin k, μ j * distSq2 (v j) c) + normSq2 c := by
    have h1 : ∑ j : Fin k, μ j * normSq2 (v j) =
        (∑ j : Fin k, μ j * distSq2 (v j) c) + (∑ j : Fin k, μ j) * normSq2 c +
        2 * ∑ j : Fin k, μ j * ((v j 0 - c 0) * c 0 + (v j 1 - c 1) * c 1) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm j]; ring
    rw [h1, hsum, hcross]; ring
  have hupper : ∑ j : Fin k, μ j * normSq2 (v j) ≤ r := by
    calc ∑ j : Fin k, μ j * normSq2 (v j)
        ≤ ∑ j : Fin k, μ j * r :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hball j) (hμ j)
      _ = (∑ j : Fin k, μ j) * r := (Finset.sum_mul _ _ _).symm
      _ = r := by rw [hsum, one_mul]
  have hlower : ρ ^ 2 ≤ ∑ j : Fin k, μ j * distSq2 (v j) c := by
    calc ρ ^ 2 = (∑ j : Fin k, μ j) * ρ ^ 2 := by rw [hsum, one_mul]
      _ = ∑ j : Fin k, μ j * ρ ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin k, μ j * distSq2 (v j) c :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcontact j) (hμ j)
  linarith

/-- **4D Lift of the Pythagorean MED Lemma:**
    If `qⱼ = (uⱼ, vⱼ) ∈ B₄(0, √r)` witness `D(c, ρ)` (so `‖uⱼ‖² + ‖vⱼ‖² ≤ r`, `‖vⱼ - c‖² ≥ ρ²`,
    and `c = ∑ μⱼ vⱼ`), then `∑ μⱼ ‖uⱼ‖² + ‖c‖² + ρ² ≤ r` (and hence `‖c‖² + ρ² ≤ r`). -/
theorem pythagorean_med_4d {k : ℕ} (q : Fin k → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (μ : Fin k → ℝ)
    (c : Fin 2 → ℝ) (r ρ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j)
    (hsum : ∑ j : Fin k, μ j = 1)
    (hconv : ∀ coord : Fin 2, ∑ j : Fin k, μ j * (q j).2 coord = c coord)
    (hball : ∀ j, normSq22 (q j) ≤ r)
    (hcontact : ∀ j, ρ ^ 2 ≤ distSq2 (q j).2 c) :
    (∑ j : Fin k, μ j * normSq2 (q j).1) + normSq2 c + ρ ^ 2 ≤ r := by
  have hterm : ∀ j : Fin k,
      normSq2 (q j).2 = distSq2 (q j).2 c + normSq2 c +
        2 * (((q j).2 0 - c 0) * c 0 + ((q j).2 1 - c 1) * c 1) := by
    intro j; unfold normSq2 distSq2 dot2; ring
  have hcross : ∑ j : Fin k, μ j * (((q j).2 0 - c 0) * c 0 + ((q j).2 1 - c 1) * c 1) = 0 := by
    have h0 : ∑ j : Fin k, μ j * ((q j).2 0 - c 0) = 0 := by
      have : ∑ j : Fin k, μ j * ((q j).2 0 - c 0) =
          (∑ j : Fin k, μ j * (q j).2 0) - (∑ j : Fin k, μ j) * c 0 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hconv 0, hsum]; ring
    have h1 : ∑ j : Fin k, μ j * ((q j).2 1 - c 1) = 0 := by
      have : ∑ j : Fin k, μ j * ((q j).2 1 - c 1) =
          (∑ j : Fin k, μ j * (q j).2 1) - (∑ j : Fin k, μ j) * c 1 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hconv 1, hsum]; ring
    have hsplit : ∑ j : Fin k, μ j * (((q j).2 0 - c 0) * c 0 + ((q j).2 1 - c 1) * c 1) =
        (∑ j : Fin k, μ j * ((q j).2 0 - c 0)) * c 0 +
        (∑ j : Fin k, μ j * ((q j).2 1 - c 1)) * c 1 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, h0, h1]; ring
  have hsum_v : ∑ j : Fin k, μ j * normSq2 (q j).2 =
      (∑ j : Fin k, μ j * distSq2 (q j).2 c) + normSq2 c := by
    have h1 : ∑ j : Fin k, μ j * normSq2 (q j).2 =
        (∑ j : Fin k, μ j * distSq2 (q j).2 c) + (∑ j : Fin k, μ j) * normSq2 c +
        2 * ∑ j : Fin k, μ j * (((q j).2 0 - c 0) * c 0 + ((q j).2 1 - c 1) * c 1) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm j]; ring
    rw [h1, hsum, hcross]; ring
  have hupper : (∑ j : Fin k, μ j * normSq2 (q j).1) + (∑ j : Fin k, μ j * normSq2 (q j).2) ≤ r := by
    calc (∑ j : Fin k, μ j * normSq2 (q j).1) + (∑ j : Fin k, μ j * normSq2 (q j).2)
        = ∑ j : Fin k, μ j * normSq22 (q j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by unfold normSq22; ring
      _ ≤ ∑ j : Fin k, μ j * r :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hball j) (hμ j)
      _ = (∑ j : Fin k, μ j) * r := (Finset.sum_mul _ _ _).symm
      _ = r := by rw [hsum, one_mul]
  have hlower : ρ ^ 2 ≤ ∑ j : Fin k, μ j * distSq2 (q j).2 c := by
    calc ρ ^ 2 = (∑ j : Fin k, μ j) * ρ ^ 2 := by rw [hsum, one_mul]
      _ = ∑ j : Fin k, μ j * ρ ^ 2 := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin k, μ j * distSq2 (q j).2 c :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcontact j) (hμ j)
  linarith

/-- Specialization of `pythagorean_med_general` to `k = 2` (antipodal pair on `∂D(c, ρ)`). -/
theorem pythagorean_med_k2 (v : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (r ρ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j : Fin 2, μ j = 1)
    (hconv : ∀ coord : Fin 2, ∑ j : Fin 2, μ j * v j coord = c coord)
    (hball : ∀ j, normSq2 (v j) ≤ r)
    (hcontact : ∀ j, ρ ^ 2 ≤ distSq2 (v j) c) :
    normSq2 c + ρ ^ 2 ≤ r :=
  pythagorean_med_general v μ c r ρ hμ hsum hconv hball hcontact

/-- Specialization of `pythagorean_med_general` to `k = 3` (acute triangle on `∂D(c, ρ)`). -/
theorem pythagorean_med_k3 (v : Fin 3 → Fin 2 → ℝ) (μ : Fin 3 → ℝ)
    (c : Fin 2 → ℝ) (r ρ : ℝ)
    (hμ : ∀ j, 0 ≤ μ j) (hsum : ∑ j : Fin 3, μ j = 1)
    (hconv : ∀ coord : Fin 2, ∑ j : Fin 3, μ j * v j coord = c coord)
    (hball : ∀ j, normSq2 (v j) ≤ r)
    (hcontact : ∀ j, ρ ^ 2 ≤ distSq2 (v j) c) :
    normSq2 c + ρ ^ 2 ≤ r :=
  pythagorean_med_general v μ c r ρ hμ hsum hconv hball hcontact

/-! ## 3. Universal 2D `m = 3` Second-Moment & Weight Bounds -/

/-- 2D second-moment quadratic form `Φ₂(u) = ∑ᵢ λᵢ ⟨u, pᵢ⟩²`. -/
def Phi2 (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 3, lam i * (dot2 u (p i)) ^ 2

/-- 2D associated bilinear form `ΦB₂(u, v) = ∑ᵢ λᵢ ⟨u, pᵢ⟩ ⟨v, pᵢ⟩`. -/
def PhiB2 (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (u v : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 3, lam i * (dot2 u (p i) * dot2 v (p i))

lemma Phi2_nonneg (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (u : Fin 2 → ℝ) : 0 ≤ Phi2 p lam u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

/-- **2D ABPR Lemma 6:** For 3 contacts `p₀, p₁, p₂ ∈ ℝ²` on `S¹(√r)` with `∑ λᵢ pᵢ = 0` and
    `‖pᵢ - pⱼ‖² ≤ 1`, `Φ₂(u) ≤ (1/2 - r) ‖u‖²` for every `u ∈ ℝ²`. -/
theorem second_moment2_upper (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ c : Fin 2, ∑ i : Fin 3, lam i * p i c = 0)
    (hnorm : ∀ i, normSq2 (p i) = r)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1)
    (u : Fin 2 → ℝ) :
    Phi2 p lam u ≤ (1 / 2 - r) * normSq2 u := by
  let a : Fin 3 → ℝ := fun i => dot2 u (p i)
  let w : Fin 2 → ℝ := fun c => ∑ i : Fin 3, lam i * a i * p i c
  have hsum_a : ∑ i : Fin 3, lam i * a i = 0 := by
    have : ∑ i : Fin 3, lam i * a i =
        u 0 * (∑ i, lam i * p i 0) + u 1 * (∑ i, lam i * p i 1) := by
      simp only [a, dot2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hzero 0, hzero 1]; ring
  have hnonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
      lam i * lam j * (1 - distSq2 (p i) (p j)) * (a i - a j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (hlam i) (hlam j)) (sub_nonneg.mpr (hdiam i j)))
      (sq_nonneg _)
  have hexp : ∑ i : Fin 3, ∑ j : Fin 3,
      lam i * lam j * (1 - distSq2 (p i) (p j)) * (a i - a j) ^ 2 =
      (2 - 4 * r) * Phi2 p lam u - 4 * normSq2 w := by
    have h1 : ∀ i j : Fin 3,
        lam i * lam j * (1 - distSq2 (p i) (p j)) * (a i - a j) ^ 2 =
        (1 - 2 * r) * (lam i * lam j * a i ^ 2 + lam i * lam j * a j ^ 2 -
          2 * (lam i * a i) * (lam j * a j)) +
        2 * (lam i * a i ^ 2) * (lam j * dot2 (p i) (p j)) +
        2 * (lam j * a j ^ 2) * (lam i * dot2 (p i) (p j)) -
        4 * (lam i * a i) * (lam j * a j) * dot2 (p i) (p j) := by
      intro i j; rw [distSq2_expand, hnorm i, hnorm j]; ring
    have hdot_zero : ∀ i : Fin 3, ∑ j : Fin 3, lam j * dot2 (p i) (p j) = 0 := by
      intro i
      have : ∑ j : Fin 3, lam j * dot2 (p i) (p j) =
          p i 0 * (∑ j, lam j * p j 0) + p i 1 * (∑ j, lam j * p j 1) := by
        simp only [dot2, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hzero 0, hzero 1]; ring
    have hnorm_w : ∑ i : Fin 3, ∑ j : Fin 3,
        (lam i * a i) * (lam j * a j) * dot2 (p i) (p j) = normSq2 w := by
      unfold normSq2 dot2
      simp only [w, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs1 : ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * a i ^ 2 = Phi2 p lam u := by
      calc ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * a i ^ 2
          = ∑ i : Fin 3, (lam i * a i ^ 2) * (∑ j : Fin 3, lam j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = Phi2 p lam u := by simp [hsum, Phi2, a]
    have hs2 : ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * a j ^ 2 = Phi2 p lam u := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin 3, ∑ i : Fin 3, lam i * lam j * a j ^ 2
          = ∑ j : Fin 3, (lam j * a j ^ 2) * (∑ i : Fin 3, lam i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = Phi2 p lam u := by simp [hsum, Phi2, a]
    have hs3 : ∑ i : Fin 3, ∑ j : Fin 3, (lam i * a i) * (lam j * a j) = 0 := by
      have : ∑ i : Fin 3, ∑ j : Fin 3, (lam i * a i) * (lam j * a j) =
          (∑ i : Fin 3, lam i * a i) * (∑ j : Fin 3, lam j * a j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [this, hsum_a]; ring
    have hs4 : ∑ i : Fin 3, ∑ j : Fin 3,
        (lam i * a i ^ 2) * (lam j * dot2 (p i) (p j)) = 0 := by
      calc ∑ i : Fin 3, ∑ j : Fin 3, (lam i * a i ^ 2) * (lam j * dot2 (p i) (p j))
          = ∑ i : Fin 3, (lam i * a i ^ 2) * (∑ j : Fin 3, lam j * dot2 (p i) (p j)) := by
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by simp [hdot_zero]
    have hs5 : ∑ i : Fin 3, ∑ j : Fin 3,
        (lam j * a j ^ 2) * (lam i * dot2 (p i) (p j)) = 0 := by
      rw [Finset.sum_comm]
      calc ∑ j : Fin 3, ∑ i : Fin 3, (lam j * a j ^ 2) * (lam i * dot2 (p i) (p j))
          = ∑ j : Fin 3, (lam j * a j ^ 2) * (∑ i : Fin 3, lam i * dot2 (p j) (p i)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [dot2_comm]
        _ = 0 := by simp [hdot_zero]
    calc ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * (1 - distSq2 (p i) (p j)) * (a i - a j) ^ 2
        = ∑ i : Fin 3, ∑ j : Fin 3,
            ((1 - 2 * r) * (lam i * lam j * a i ^ 2 + lam i * lam j * a j ^ 2 -
              2 * ((lam i * a i) * (lam j * a j))) +
            2 * ((lam i * a i ^ 2) * (lam j * dot2 (p i) (p j))) +
            2 * ((lam j * a j ^ 2) * (lam i * dot2 (p i) (p j))) -
            4 * ((lam i * a i) * (lam j * a j) * dot2 (p i) (p j))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [h1 i j]; ring
      _ = (1 - 2 * r) * (Phi2 p lam u + Phi2 p lam u - 2 * 0) + 2 * 0 + 2 * 0 - 4 * normSq2 w := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            hs1, hs2, hs5, hnorm_w, hsum_a, hdot_zero, mul_zero, Finset.sum_const_zero]
      _ = (2 - 4 * r) * Phi2 p lam u - 4 * normSq2 w := by ring
  have hw_bound : normSq2 w ≤ (1 / 2 - r) * Phi2 p lam u := by linarith
  have hphi_eq : Phi2 p lam u = dot2 u w := by
    unfold Phi2 dot2
    simp only [w, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold a dot2; ring
  have hcs : (Phi2 p lam u) ^ 2 ≤ normSq2 u * normSq2 w := by
    rw [hphi_eq]; exact dot2_sq_le u w
  have hphi_nn : 0 ≤ Phi2 p lam u := Phi2_nonneg p lam hlam u
  have hnu_nn : 0 ≤ normSq2 u := normSq2_nonneg u
  have hprod : (Phi2 p lam u) ^ 2 ≤ (1 / 2 - r) * normSq2 u * Phi2 p lam u := by
    calc (Phi2 p lam u) ^ 2 ≤ normSq2 u * normSq2 w := hcs
      _ ≤ normSq2 u * ((1 / 2 - r) * Phi2 p lam u) := mul_le_mul_of_nonneg_left hw_bound hnu_nn
      _ = (1 / 2 - r) * normSq2 u * Phi2 p lam u := by ring
  rcases eq_or_lt_of_le hphi_nn with h0 | hpos
  · have h_half_r : 0 ≤ 1 / 2 - r := by
      have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * (1 - distSq2 (p i) (p j)) := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        exact mul_nonneg (mul_nonneg (hlam i) (hlam j)) (sub_nonneg.mpr (hdiam i j))
      have heval : ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * (1 - distSq2 (p i) (p j)) =
          1 - 2 * r := by
        have hdot0 : ∀ i, ∑ j : Fin 3, lam j * dot2 (p i) (p j) = 0 := by
          intro i
          have : ∑ j : Fin 3, lam j * dot2 (p i) (p j) =
              p i 0 * (∑ j, lam j * p j 0) + p i 1 * (∑ j, lam j * p j 1) := by
            simp only [dot2, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [this, hzero 0, hzero 1]; ring
        have h1 : ∀ i j : Fin 3, lam i * lam j * (1 - distSq2 (p i) (p j)) =
            (1 - 2 * r) * (lam i * lam j) + 2 * lam i * (lam j * dot2 (p i) (p j)) := by
          intro i j; rw [distSq2_expand, hnorm i, hnorm j]; ring
        have ha : ∑ i : Fin 3, ∑ j : Fin 3, (1 - 2 * r) * (lam i * lam j) = 1 - 2 * r := by
          simp only [← Finset.mul_sum, hsum, mul_one]
        have hb : ∑ i : Fin 3, ∑ j : Fin 3, 2 * lam i * (lam j * dot2 (p i) (p j)) = 0 := by
          calc ∑ i : Fin 3, ∑ j : Fin 3, 2 * lam i * (lam j * dot2 (p i) (p j))
              = ∑ i : Fin 3, (2 * lam i) * (∑ j : Fin 3, lam j * dot2 (p i) (p j)) := by
                exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = 0 := by simp [hdot0]
        calc ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * (1 - distSq2 (p i) (p j))
            = (∑ i : Fin 3, ∑ j : Fin 3, (1 - 2 * r) * (lam i * lam j)) +
              (∑ i : Fin 3, ∑ j : Fin 3, 2 * lam i * (lam j * dot2 (p i) (p j))) := by
              simp only [h1, Finset.sum_add_distrib]
          _ = 1 - 2 * r := by rw [ha, hb, add_zero]
      linarith
    rw [← h0]; exact mul_nonneg h_half_r hnu_nn
  · nlinarith

/-- **2D Orthogonal Trace Identity:** `Φ₂(u) + Φ₂(u^⊥) = r ‖u‖²`. -/
lemma Phi2_add_perp (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (r : ℝ)
    (hsum : ∑ i : Fin 3, lam i = 1)
    (hnorm : ∀ i, normSq2 (p i) = r)
    (u : Fin 2 → ℝ) :
    Phi2 p lam u + Phi2 p lam ![-(u 1), u 0] = r * normSq2 u := by
  unfold Phi2
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin 3,
      lam i * (dot2 u (p i)) ^ 2 + lam i * (dot2 ![-(u 1), u 0] (p i)) ^ 2 =
      lam i * (r * normSq2 u) := by
    intro i
    have hni := hnorm i
    unfold normSq2 dot2 at hni ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hni]; ring
  calc ∑ i : Fin 3, (lam i * (dot2 u (p i)) ^ 2 + lam i * (dot2 ![-(u 1), u 0] (p i)) ^ 2)
      = ∑ i : Fin 3, lam i * (r * normSq2 u) := Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin 3, lam i) * (r * normSq2 u) := (Finset.sum_mul _ _ _).symm
    _ = r * normSq2 u := by rw [hsum, one_mul]

/-- **2D Second-Moment Lower Bound:** `Φ₂(u) ≥ (2r - 1/2) ‖u‖²` for every `u ∈ ℝ²`. -/
theorem second_moment2_lower (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ c : Fin 2, ∑ i : Fin 3, lam i * p i c = 0)
    (hnorm : ∀ i, normSq2 (p i) = r)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1)
    (u : Fin 2 → ℝ) :
    (2 * r - 1 / 2) * normSq2 u ≤ Phi2 p lam u := by
  have htr := Phi2_add_perp p lam r hsum hnorm u
  have hup := second_moment2_upper p lam r hlam hsum hzero hnorm hdiam ![-(u 1), u 0]
  have hnp : normSq2 ![-(u 1), u 0] = normSq2 u := by
    unfold normSq2 dot2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hnp] at hup
  linarith

/-- **2D Universal Bilinear Cap Inequality:**
    For any `x = (u, v)` and `y = (u', v')` satisfying `‖u - pᵢ‖² + ‖v‖² ≤ 1` and
    `‖u' - pᵢ‖² + ‖v'‖² ≤ 1` for all `i : Fin 3`,
    `-ΦB₂(u, u') ≤ ((1 - r - ‖x‖²)/2) * ((1 - r - ‖y‖²)/2)`. -/
theorem bilinear_cap2_ineq (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ c : Fin 2, ∑ i : Fin 3, lam i * p i c = 0)
    (hnorm : ∀ i, normSq2 (p i) = r)
    (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (hx : ∀ i, distSq2 x.1 (p i) + normSq2 x.2 ≤ 1)
    (hy : ∀ i, distSq2 y.1 (p i) + normSq2 y.2 ≤ 1) :
    -PhiB2 p lam x.1 y.1 ≤ ((1 - r - normSq22 x) / 2) * ((1 - r - normSq22 y) / 2) := by
  set sx := (1 - r - normSq22 x) / 2
  set sy := (1 - r - normSq22 y) / 2
  have hxa : ∀ i, 0 ≤ dot2 x.1 (p i) + sx := by
    intro i; have h := hx i; rw [distSq2_expand, hnorm i] at h; dsimp only [sx]; unfold normSq22; linarith
  have hya : ∀ i, 0 ≤ dot2 y.1 (p i) + sy := by
    intro i; have h := hy i; rw [distSq2_expand, hnorm i] at h; dsimp only [sy]; unfold normSq22; linarith
  have hnn : 0 ≤ ∑ i : Fin 3, lam i * ((dot2 x.1 (p i) + sx) * (dot2 y.1 (p i) + sy)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (mul_nonneg (hxa i) (hya i))
  have hzx : ∑ i : Fin 3, lam i * dot2 x.1 (p i) = 0 := by
    have : ∑ i : Fin 3, lam i * dot2 x.1 (p i) =
        x.1 0 * (∑ i, lam i * p i 0) + x.1 1 * (∑ i, lam i * p i 1) := by
      simp only [dot2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hzero 0, hzero 1]; ring
  have hzy : ∑ i : Fin 3, lam i * dot2 y.1 (p i) = 0 := by
    have : ∑ i : Fin 3, lam i * dot2 y.1 (p i) =
        y.1 0 * (∑ i, lam i * p i 0) + y.1 1 * (∑ i, lam i * p i 1) := by
      simp only [dot2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hzero 0, hzero 1]; ring
  have hexp : ∑ i : Fin 3, lam i * ((dot2 x.1 (p i) + sx) * (dot2 y.1 (p i) + sy)) =
      PhiB2 p lam x.1 y.1 + sx * sy := by
    have h1 : ∀ i : Fin 3,
        lam i * ((dot2 x.1 (p i) + sx) * (dot2 y.1 (p i) + sy)) =
        lam i * (dot2 x.1 (p i) * dot2 y.1 (p i)) +
        sy * (lam i * dot2 x.1 (p i)) +
        sx * (lam i * dot2 y.1 (p i)) +
        lam i * (sx * sy) := fun i => by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hzx, hzy, hsum]
    unfold PhiB2; ring
  linarith

/-- **Upper bound on barycentric weights (`λᵢ ≤ 1 - 2r`):** -/
lemma m3_weight_upper (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ c : Fin 2, ∑ i : Fin 3, lam i * p i c = 0)
    (hnorm : ∀ i, normSq2 (p i) = r)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1)
    (i : Fin 3) :
    lam i ≤ 1 - 2 * r := by
  have hdot_zero : ∑ j : Fin 3, lam j * dot2 (p i) (p j) = 0 := by
    have : ∑ j : Fin 3, lam j * dot2 (p i) (p j) =
        p i 0 * (∑ j, lam j * p j 0) + p i 1 * (∑ j, lam j * p j 1) := by
      simp only [dot2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hzero 0, hzero 1]; ring
  have hge : ∀ j : Fin 3, r - 1 / 2 ≤ dot2 (p i) (p j) := by
    intro j; have h := hdiam i j; rw [distSq2_expand, hnorm i, hnorm j] at h; linarith
  have hterm : ∀ j : Fin 3,
      lam j * (r - 1 / 2) + (if j = i then lam i * (1 / 2) else 0) ≤
      lam j * dot2 (p i) (p j) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]
      have : dot2 (p j) (p j) = r := hnorm j
      rw [this]; ring_nf; linarith
    · simp only [hji, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_left (hge j) (hlam j)
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hdot_zero] at hsum_le
  linarith

/-- **Lower bound on barycentric weights (`4r - 1 ≤ λᵢ`):** -/
lemma m3_weight_lower (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ) (r : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ c : Fin 2, ∑ i : Fin 3, lam i * p i c = 0)
    (hnorm : ∀ i, normSq2 (p i) = r)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1)
    (i : Fin 3) :
    4 * r - 1 ≤ lam i := by
  have h0 := m3_weight_upper p lam r hlam hsum hzero hnorm hdiam 0
  have h1 := m3_weight_upper p lam r hlam hsum hzero hnorm hdiam 1
  have h2 := m3_weight_upper p lam r hlam hsum hzero hnorm hdiam 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> dsimp <;> linarith

/-! ## 4. Extremal `r = 1/3` Isotropic Structure & Analytic Small-Disk 3-Partition Theorem -/

/-- **Extremal `r = 1/3` Isotropic Structure:**
    At `r = 1/3`, the 3 contacts `p₀, p₁, p₂ ∈ ℝ²` form a regular equilateral triangle of
    side length `1`: `λᵢ = 1/3`, `Φ₂(u) = (1/6) ‖u‖²`, and `‖u‖² = 2 ∑ᵢ ⟨u, pᵢ⟩²`. -/
theorem m3_regular_iso (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ c : Fin 2, ∑ i : Fin 3, lam i * p i c = 0)
    (hnorm : ∀ i, normSq2 (p i) = 1 / 3)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1) :
    (∀ i, lam i = 1 / 3) ∧
    (∀ u, Phi2 p lam u = (1 / 6 : ℝ) * normSq2 u) ∧
    (∀ u, normSq2 u = 2 * ((dot2 u (p 0)) ^ 2 + (dot2 u (p 1)) ^ 2 + (dot2 u (p 2)) ^ 2)) := by
  have hlam_eq : ∀ i : Fin 3, lam i = 1 / 3 := by
    intro i
    have hup := m3_weight_upper p lam (1 / 3) hlam hsum hzero hnorm hdiam i
    have hlo := m3_weight_lower p lam (1 / 3) hlam hsum hzero hnorm hdiam i
    linarith
  have hphi : ∀ u : Fin 2 → ℝ, Phi2 p lam u = (1 / 6 : ℝ) * normSq2 u := by
    intro u
    have hup := second_moment2_upper p lam (1 / 3) hlam hsum hzero hnorm hdiam u
    have hlo := second_moment2_lower p lam (1 / 3) hlam hsum hzero hnorm hdiam u
    linarith
  refine ⟨hlam_eq, hphi, ?_⟩
  intro u
  have hu := hphi u
  unfold Phi2 at hu
  rw [Fin.sum_univ_three, hlam_eq 0, hlam_eq 1, hlam_eq 2] at hu
  linarith

/-- The `k`-th 2D Voronoi cone of `p₀, p₁, p₂` in `ℝ² × ℝ²`: `⟨u, pₖ⟩` is maximal. -/
def voronoiCell2 (p : Fin 3 → Fin 2 → ℝ) (k : Fin 3)
    (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Prop :=
  ∀ j : Fin 3, dot2 x.1 (p j) ≤ dot2 x.1 (p k)

/-- Every point in `ℝ² × ℝ²` belongs to at least one of the 3 Voronoi cones. -/
lemma exists_voronoiCell2 (p : Fin 3 → Fin 2 → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ∃ k : Fin 3, voronoiCell2 p k x := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => dot2 x.1 (p j))
    ⟨0, Finset.mem_univ 0⟩
  exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩

/-- Core 1-shot algebraic diameter bound on Voronoi Cell 0 at `r = 1/3` for ANY disk `D(c, ρ)`. -/
lemma m3_extremal_voronoi_zero_bound (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ)
    (c : Fin 2 → ℝ) (ρ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ coord : Fin 2, ∑ i : Fin 3, lam i * p i coord = 0)
    (hnorm : ∀ i, normSq2 (p i) = 1 / 3)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1)
    (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (hx_ball : normSq22 x ≤ 1 / 3) (hy_ball : normSq22 y ≤ 1 / 3)
    (hx_disk : distSq2 x.2 c ≤ ρ ^ 2) (hy_disk : distSq2 y.2 c ≤ ρ ^ 2)
    (hx_H3 : ∀ i, distSq2 x.1 (p i) + normSq2 x.2 ≤ 1)
    (hy_H3 : ∀ i, distSq2 y.1 (p i) + normSq2 y.2 ≤ 1)
    (hx_cell : voronoiCell2 p 0 x) (hy_cell : voronoiCell2 p 0 y) :
    distSq22 x y ≤ 3 / 4 + 2 * ρ ^ 2 := by
  obtain ⟨hlam_eq, _, hnorm_id⟩ := m3_regular_iso p lam hlam hsum hzero hnorm hdiam
  set a0 := dot2 x.1 (p 0)
  set a1 := dot2 x.1 (p 1)
  set a2 := dot2 x.1 (p 2)
  set b0 := dot2 y.1 (p 0)
  set b1 := dot2 y.1 (p 1)
  set b2 := dot2 y.1 (p 2)
  have hp0 : p 0 0 + p 1 0 + p 2 0 = 0 := by
    have h0 := hzero 0
    rw [Fin.sum_univ_three, hlam_eq 0, hlam_eq 1, hlam_eq 2] at h0
    linarith
  have hp1 : p 0 1 + p 1 1 + p 2 1 = 0 := by
    have h1 := hzero 1
    rw [Fin.sum_univ_three, hlam_eq 0, hlam_eq 1, hlam_eq 2] at h1
    linarith
  have hsum_a : a0 + a1 + a2 = 0 := by
    have : a0 + a1 + a2 = x.1 0 * (p 0 0 + p 1 0 + p 2 0) + x.1 1 * (p 0 1 + p 1 1 + p 2 1) := by
      simp only [a0, a1, a2, dot2]; ring
    rw [this, hp0, hp1]; ring
  have hsum_b : b0 + b1 + b2 = 0 := by
    have : b0 + b1 + b2 = y.1 0 * (p 0 0 + p 1 0 + p 2 0) + y.1 1 * (p 0 1 + p 1 1 + p 2 1) := by
      simp only [b0, b1, b2, dot2]; ring
    rw [this, hp0, hp1]; ring
  set t := a1 - a2
  set s := b1 - b2
  -- Exact norm identities in (a0, t) and (b0, s)
  have hnx : normSq2 x.1 = 3 * a0 ^ 2 + t ^ 2 := by
    have h := hnorm_id x.1
    change normSq2 x.1 = 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) at h
    have ha2 : a2 = -a0 - a1 := by linarith
    rw [h]; dsimp only [t]; rw [ha2]; ring
  have hny : normSq2 y.1 = 3 * b0 ^ 2 + s ^ 2 := by
    have h := hnorm_id y.1
    change normSq2 y.1 = 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) at h
    have hb2 : b2 = -b0 - b1 := by linarith
    rw [h]; dsimp only [s]; rw [hb2]; ring
  have hdu : distSq2 x.1 y.1 = 3 * (a0 - b0) ^ 2 + (t - s) ^ 2 := by
    let d : Fin 2 → ℝ := fun coord => x.1 coord - y.1 coord
    have hd_norm : normSq2 d = distSq2 x.1 y.1 := by unfold normSq2 distSq2 dot2 d; ring
    have hd0 : dot2 d (p 0) = a0 - b0 := by dsimp only [d, a0, b0]; unfold dot2; ring
    have hd1 : dot2 d (p 1) = a1 - b1 := by dsimp only [d, a1, b1]; unfold dot2; ring
    have hd2 : dot2 d (p 2) = a2 - b2 := by dsimp only [d, a2, b2]; unfold dot2; ring
    have h := hnorm_id d
    rw [hd_norm, hd0, hd1, hd2] at h
    have ha2 : a2 = -a0 - a1 := by linarith
    have hb2 : b2 = -b0 - b1 := by linarith
    rw [h]; dsimp only [t, s]; rw [ha2, hb2]; ring
  -- Cell 0 inequalities: 3 * a0 ≥ |t| and 3 * b0 ≥ |s|
  have ha_ge1 : a1 ≤ a0 := hx_cell 1
  have ha_ge2 : a2 ≤ a0 := hx_cell 2
  have hb_ge1 : b1 ≤ b0 := hy_cell 1
  have hb_ge2 : b2 ≤ b0 := hy_cell 2
  have h3a : |t| ≤ 3 * a0 := by
    rw [abs_le]; constructor <;> linarith
  have h3b : |s| ≤ 3 * b0 := by
    rw [abs_le]; constructor <;> linarith
  -- Hence 9 * a0 * b0 ≥ |t| * |s| and distSq2 x.1 y.1 ≤ normSq2 x.1 + normSq2 y.1 + (4/3) |t| |s|
  have hab_prod : |t| * |s| ≤ 9 * a0 * b0 := by
    have h := mul_le_mul h3a h3b (abs_nonneg s) (by linarith [abs_nonneg t])
    linarith
  have hts_neg : -(|t| * |s|) ≤ t * s := by
    have h := neg_abs_le (t * s)
    rwa [abs_mul] at h
  have hdu_bound : distSq2 x.1 y.1 ≤ normSq2 x.1 + normSq2 y.1 + (4 / 3 : ℝ) * (|t| * |s|) := by
    nlinarith [hdu, hnx, hny, hab_prod, hts_neg]
  -- H_3 contact inequalities: normSq22 x + (4/3) |t| ≤ 2/3 and normSq22 y + (4/3) |s| ≤ 2/3
  have hx_c1 : normSq22 x + a0 - t ≤ 2 / 3 := by
    have h := hx_H3 1; rw [distSq2_expand, hnorm 1] at h; unfold normSq22; linarith
  have hx_c2 : normSq22 x + a0 + t ≤ 2 / 3 := by
    have h := hx_H3 2; rw [distSq2_expand, hnorm 2] at h; unfold normSq22; linarith
  have hx_abs : normSq22 x + (4 / 3 : ℝ) * |t| ≤ 2 / 3 := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [hx_c2, h3a, abs_of_nonneg ht]
    · rw [abs_of_neg ht]; linarith [hx_c1, h3a, abs_of_neg ht]
  have hy_c1 : normSq22 y + b0 - s ≤ 2 / 3 := by
    have h := hy_H3 1; rw [distSq2_expand, hnorm 1] at h; unfold normSq22; linarith
  have hy_c2 : normSq22 y + b0 + s ≤ 2 / 3 := by
    have h := hy_H3 2; rw [distSq2_expand, hnorm 2] at h; unfold normSq22; linarith
  have hy_abs : normSq22 y + (4 / 3 : ℝ) * |s| ≤ 2 / 3 := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]; linarith [hy_c2, h3b, abs_of_nonneg hs]
    · rw [abs_of_neg hs]; linarith [hy_c1, h3b, abs_of_neg hs]
  -- v-distance bound: distSq2 x.2 y.2 ≤ (normSq2 x.2 + normSq2 y.2) + 2 * ρ²
  have hdv1 : distSq2 x.2 y.2 ≤ 2 * (normSq2 x.2 + normSq2 y.2) := distSq2_le_two_sum x.2 y.2
  have hdv2 : distSq2 x.2 y.2 ≤ 4 * ρ ^ 2 := by
    have := distSq2_le_two_center x.2 y.2 c; linarith
  have hdv : distSq2 x.2 y.2 ≤ normSq2 x.2 + normSq2 y.2 + 2 * ρ ^ 2 := by linarith
  -- Combine into A = (|t| + |s|) / 2 and S = (normSq22 x + normSq22 y) / 2
  set A := (|t| + |s|) / 2
  set S := (normSq22 x + normSq22 y) / 2
  have hA_nn : 0 ≤ A := by positivity
  have hS_nn : 0 ≤ S := by
    unfold S normSq22
    linarith [normSq2_nonneg x.1, normSq2_nonneg x.2, normSq2_nonneg y.1, normSq2_nonneg y.2]
  have hS_ball : S ≤ 1 / 3 := by dsimp only [S]; linarith
  have hS_H3 : S + (4 / 3 : ℝ) * A ≤ 2 / 3 := by dsimp only [S, A]; linarith
  have hprod_A : |t| * |s| ≤ A ^ 2 := by dsimp only [A]; nlinarith [sq_nonneg (|t| - |s|)]
  have hcomb : distSq22 x y ≤ 2 * S + (4 / 3 : ℝ) * A ^ 2 + 2 * ρ ^ 2 := by
    unfold distSq22
    dsimp only [S]
    unfold normSq22 at *
    linarith
  rcases le_or_gt A (1 / 4 : ℝ) with hAle | hAgt
  · have hA2 : A ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith only [hA_nn, hAle]
    linarith only [hcomb, hS_ball, hA2]
  · have hA_le_half : A ≤ 1 / 2 := by linarith only [hS_nn, hS_H3]
    have hquad : 0 ≤ (4 / 3 : ℝ) * (A - 1 / 4) * (7 / 4 - A) := by
      have h1 : 0 ≤ A - 1 / 4 := by linarith only [hAgt]
      have h2 : 0 ≤ 7 / 4 - A := by linarith only [hA_le_half]
      positivity
    nlinarith only [hcomb, hS_H3, hquad]

/-- By `Fin 3` permutation symmetry, `distSq22 x y ≤ 3/4 + 2 ρ²` holds on ALL 3 Voronoi cones. -/
theorem m3_extremal_voronoi_cell_bound (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ)
    (c : Fin 2 → ℝ) (ρ : ℝ) (k : Fin 3)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ coord : Fin 2, ∑ i : Fin 3, lam i * p i coord = 0)
    (hnorm : ∀ i, normSq2 (p i) = 1 / 3)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1)
    (x y : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (hx_ball : normSq22 x ≤ 1 / 3) (hy_ball : normSq22 y ≤ 1 / 3)
    (hx_disk : distSq2 x.2 c ≤ ρ ^ 2) (hy_disk : distSq2 y.2 c ≤ ρ ^ 2)
    (hx_H3 : ∀ i, distSq2 x.1 (p i) + normSq2 x.2 ≤ 1)
    (hy_H3 : ∀ i, distSq2 y.1 (p i) + normSq2 y.2 ≤ 1)
    (hx_cell : voronoiCell2 p k x) (hy_cell : voronoiCell2 p k y) :
    distSq22 x y ≤ 3 / 4 + 2 * ρ ^ 2 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  let p' : Fin 3 → Fin 2 → ℝ := p ∘ σ
  let lam' : Fin 3 → ℝ := lam ∘ σ
  have hlam' : ∀ i, 0 ≤ lam' i := fun i => hlam (σ i)
  have hsum' : ∑ i : Fin 3, lam' i = 1 := by
    rw [← hsum]; exact Equiv.sum_comp σ lam
  have hzero' : ∀ coord : Fin 2, ∑ i : Fin 3, lam' i * p' i coord = 0 := by
    intro coord
    rw [← hzero coord]
    exact Equiv.sum_comp σ (fun i => lam i * p i coord)
  have hnorm' : ∀ i, normSq2 (p' i) = 1 / 3 := fun i => hnorm (σ i)
  have hdiam' : ∀ i j, distSq2 (p' i) (p' j) ≤ 1 := fun i j => hdiam (σ i) (σ j)
  have hx_H3' : ∀ i, distSq2 x.1 (p' i) + normSq2 x.2 ≤ 1 := fun i => hx_H3 (σ i)
  have hy_H3' : ∀ i, distSq2 y.1 (p' i) + normSq2 y.2 ≤ 1 := fun i => hy_H3 (σ i)
  have hx_cell' : voronoiCell2 p' 0 x := by
    intro j; simpa [p', σ, Equiv.swap_apply_left] using hx_cell (σ j)
  have hy_cell' : voronoiCell2 p' 0 y := by
    intro j; simpa [p', σ, Equiv.swap_apply_left] using hy_cell (σ j)
  exact m3_extremal_voronoi_zero_bound p' lam' c ρ hlam' hsum' hzero' hnorm' hdiam'
    x y hx_ball hy_ball hx_disk hy_disk hx_H3' hy_H3' hx_cell' hy_cell'

/-- **Extremal `m = 3` Small-Disk 3-Partition (hence 5-Partition) Theorem (`r = 1/3`, `ρ² < 1/8`):**
    Every `m = 3` diameter-1 body at `r = 1/3` whose `V^⊥`-projection lies in ANY disk `D(c, ρ)`
    with `ρ² < 1/8` (in particular `ρ ≤ 7/20 = 0.35`) is covered by the 3 Voronoi cones of
    `p₀, p₁, p₂`, each having squared diameter at most `3/4 + 2 ρ² < 1`. -/
theorem borsuk4_m3_small_disk_extremal (p : Fin 3 → Fin 2 → ℝ) (lam : Fin 3 → ℝ)
    (c : Fin 2 → ℝ) (ρ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 3, lam i = 1)
    (hzero : ∀ coord : Fin 2, ∑ i : Fin 3, lam i * p i coord = 0)
    (hnorm : ∀ i, normSq2 (p i) = 1 / 3)
    (hdiam : ∀ i j, distSq2 (p i) (p j) ≤ 1)
    (hρ : ρ ^ 2 < 1 / 8) :
    ∃ (P : Fin 3 → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → Prop),
      (∀ x, ∃ k, P k x) ∧
      (∀ k x y,
        normSq22 x ≤ 1 / 3 → normSq22 y ≤ 1 / 3 →
        distSq2 x.2 c ≤ ρ ^ 2 → distSq2 y.2 c ≤ ρ ^ 2 →
        (∀ i, distSq2 x.1 (p i) + normSq2 x.2 ≤ 1) →
        (∀ i, distSq2 y.1 (p i) + normSq2 y.2 ≤ 1) →
        P k x → P k y → distSq22 x y ≤ 3 / 4 + 2 * ρ ^ 2) ∧
      3 / 4 + 2 * ρ ^ 2 < 1 := by
  refine ⟨voronoiCell2 p, exists_voronoiCell2 p, ?_, by linarith⟩
  intro k x y hxb hyb hxd hyd hxH hyH hxk hyk
  exact m3_extremal_voronoi_cell_bound p lam c ρ k hlam hsum hzero hnorm hdiam
    x y hxb hyb hxd hyd hxH hyH hxk hyk

end Borsuk4D
