import Borsuk4D.LargeRadius
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polytope Vertex Certification for Convex Quadratic Forms in `ℝ⁴`

This module provides a self-contained Lean 4 certification toolkit for bounding convex
quadratic forms `f(y, y') = normSq4 (A y - B y')` (including `distSq4 y y'` and
rearrangement forms `f_0, f_1`) over a 4D halfspace polytope
`P = { y : Fin 4 → ℝ | ∀ i : Fin m, dot4 (a i) y ≤ b i }`
by checking only its finite vertex list `V`.

## Main Theorems
1. `convex_quad_le_of_vertices`: If `y, y' ∈ convexHull ℝ V` and
   `∀ v ∈ V, ∀ w ∈ V, normSq4 (A v - B w) ≤ M`, then `normSq4 (A y - B y') ≤ M`.
2. `tangent_halfspace_sound`: Tangent-halfspace outer approximation of quadratic constraints
   `normSq4 (T y) + dot4 p y + c ≤ 0 → 2 * dot4 (T v) (T y) + dot4 p y + c - normSq4 (T v) ≤ 0`.
3. `polytope_subset_convexHull_of_edges`: Simplex-walk / Hahn–Banach vertex-list completeness:
   if `V` is nonempty, every `v ∈ V` has a pointed tight cone, and every extreme edge ray
   at every `v ∈ V` reaches another vertex `w = v + t • d ∈ V` (`t > 0`), then
   `P ⊆ convexHull ℝ (V : Set (Fin 4 → ℝ))`.
-/

namespace Borsuk4D

/-! ### Basic `dot4` and `normSq4` algebraic lemmas -/

lemma dot4_add_left (x y z : Fin 4 → ℝ) : dot4 (x + y) z = dot4 x z + dot4 y z := by
  unfold dot4; simp [Pi.add_apply]; ring

lemma dot4_add_right (x y z : Fin 4 → ℝ) : dot4 x (y + z) = dot4 x y + dot4 x z := by
  unfold dot4; simp [Pi.add_apply]; ring

lemma dot4_sub_left (x y z : Fin 4 → ℝ) : dot4 (x - y) z = dot4 x z - dot4 y z := by
  unfold dot4; simp [Pi.sub_apply]; ring

lemma dot4_sub_right (x y z : Fin 4 → ℝ) : dot4 x (y - z) = dot4 x y - dot4 x z := by
  unfold dot4; simp [Pi.sub_apply]; ring

lemma dot4_smul_left (t : ℝ) (x y : Fin 4 → ℝ) : dot4 (t • x) y = t * dot4 x y := by
  unfold dot4; simp [Pi.smul_apply]; ring

lemma dot4_smul_right (t : ℝ) (x y : Fin 4 → ℝ) : dot4 x (t • y) = t * dot4 x y := by
  unfold dot4; simp [Pi.smul_apply]; ring

lemma dot4_neg_right (x y : Fin 4 → ℝ) : dot4 x (-y) = -dot4 x y := by
  unfold dot4; simp [Pi.neg_apply]; ring

lemma dot4_zero_left (y : Fin 4 → ℝ) : dot4 0 y = 0 := by
  unfold dot4; simp

lemma dot4_zero_right (x : Fin 4 → ℝ) : dot4 x 0 = 0 := by
  unfold dot4; simp

lemma normSq4_sub_eq (x y : Fin 4 → ℝ) :
    normSq4 (x - y) = normSq4 x - 2 * dot4 x y + normSq4 y := by
  unfold normSq4 dot4; simp [Pi.sub_apply]; ring

lemma normSq4_neg (x : Fin 4 → ℝ) : normSq4 (-x) = normSq4 x := by
  unfold normSq4 dot4; simp [Pi.neg_apply]

lemma normSq4_convex_comb_le (u v : Fin 4 → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    normSq4 (a • u + b • v) ≤ a * normSq4 u + b * normSq4 v := by
  have h1d : ∀ x y : ℝ,
      a * (x * x) + b * (y * y) - (a * x + b * y) * (a * x + b * y) =
      a * b * ((x - y) * (x - y)) := by
    intro x y
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  have hdiff : a * normSq4 u + b * normSq4 v - normSq4 (a • u + b • v) =
      a * b * normSq4 (u - v) := by
    unfold normSq4 dot4
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith [h1d (u 0) (v 0), h1d (u 1) (v 1), h1d (u 2) (v 2), h1d (u 3) (v 3)]
  have hnonneg : 0 ≤ a * b * normSq4 (u - v) :=
    mul_nonneg (mul_nonneg ha hb) (normSq4_nonneg (u - v))
  linarith

/-! ### 1. Bilinear / Convex Maximum on a Convex Hull -/

lemma convexOn_normSq4_sub (A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (z : Fin 4 → ℝ) :
    ConvexOn ℝ Set.univ (fun x => normSq4 (A x - z)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hlin : A (a • x + b • y) - z = a • (A x - z) + b • (A y - z) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  dsimp only
  rw [hlin]
  simpa [smul_eq_mul] using normSq4_convex_comb_le (A x - z) (A y - z) ha hb hab

/-- **Bilinear / Convex Quadratic Maximum on a Convex Hull:**
For any linear maps `A, B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)` and any finite vertex set `V`,
if `normSq4 (A v - B w) ≤ M` for all `v, w ∈ V`, then `normSq4 (A y - B y') ≤ M`
for all `y, y' ∈ convexHull ℝ (V : Set (Fin 4 → ℝ))`. -/
theorem convex_quad_le_of_vertices
    (A B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (V : Finset (Fin 4 → ℝ)) (M : ℝ)
    (hV : ∀ v ∈ V, ∀ w ∈ V, normSq4 (A v - B w) ≤ M)
    {y y' : Fin 4 → ℝ}
    (hy : y ∈ convexHull ℝ (V : Set (Fin 4 → ℝ)))
    (hy' : y' ∈ convexHull ℝ (V : Set (Fin 4 → ℝ))) :
    normSq4 (A y - B y') ≤ M := by
  have hstep1 : ∀ v ∈ V, normSq4 (A v - B y') ≤ M := by
    intro v hv
    have hconv : Convex ℝ {w : Fin 4 → ℝ | normSq4 (B w - A v) ≤ M} := by
      have hc := (convexOn_normSq4_sub B (A v)).convex_le M
      simpa [Set.sep_univ] using hc
    have hsub : (V : Set (Fin 4 → ℝ)) ⊆ {w | normSq4 (B w - A v) ≤ M} := by
      intro w hw
      have hvw := hV v hv w hw
      have hsym : normSq4 (B w - A v) = normSq4 (A v - B w) := by
        rw [← normSq4_neg (A v - B w), neg_sub]
      simpa [hsym] using hvw
    have hy'm : normSq4 (B y' - A v) ≤ M := convexHull_min hsub hconv hy'
    have hsym : normSq4 (A v - B y') = normSq4 (B y' - A v) := by
      rw [← normSq4_neg (B y' - A v), neg_sub]
    rw [hsym]
    exact hy'm
  have hconv2 : Convex ℝ {x : Fin 4 → ℝ | normSq4 (A x - B y') ≤ M} := by
    have hc := (convexOn_normSq4_sub A (B y')).convex_le M
    simpa [Set.sep_univ] using hc
  have hsub2 : (V : Set (Fin 4 → ℝ)) ⊆ {x | normSq4 (A x - B y') ≤ M} := fun v hv => hstep1 v hv
  exact convexHull_min hsub2 hconv2 hy

/-- Special case of `convex_quad_le_of_vertices` for squared Euclidean distance `distSq4`. -/
theorem distSq4_le_of_vertices
    (V : Finset (Fin 4 → ℝ)) (M : ℝ)
    (hV : ∀ v ∈ V, ∀ w ∈ V, distSq4 v w ≤ M)
    {y y' : Fin 4 → ℝ}
    (hy : y ∈ convexHull ℝ (V : Set (Fin 4 → ℝ)))
    (hy' : y' ∈ convexHull ℝ (V : Set (Fin 4 → ℝ))) :
    distSq4 y y' ≤ M := by
  have heq : ∀ a b : Fin 4 → ℝ,
      distSq4 a b = normSq4 (LinearMap.id (R := ℝ) a - LinearMap.id (R := ℝ) b) := by
    intro a b; unfold distSq4 normSq4 dot4; simp [Pi.sub_apply]; ring
  rw [heq]
  exact convex_quad_le_of_vertices (LinearMap.id (R := ℝ)) (LinearMap.id (R := ℝ)) V M
    (fun v hv w hw => by rw [← heq]; exact hV v hv w hw) hy hy'

/-! ### 2. Tangent-Halfspace Outer Approximation of Quadratic Balls -/

/-- **Tangent-Halfspace Soundness:**
For any map `T : (Fin 4 → ℝ) → (Fin 4 → ℝ)`, any linear term `p`, constant `c`, and
any tangency point `v : Fin 4 → ℝ`, the quadratic inequality
`normSq4 (T y) + dot4 p y + c ≤ 0` implies the linear halfspace inequality
`2 * dot4 (T v) (T y) + dot4 p y + c - normSq4 (T v) ≤ 0`. -/
theorem tangent_halfspace_sound
    (T : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (p v y : Fin 4 → ℝ) (c : ℝ)
    (hq : normSq4 (T y) + dot4 p y + c ≤ 0) :
    2 * dot4 (T v) (T y) + dot4 p y + c - normSq4 (T v) ≤ 0 := by
  have hnonneg : 0 ≤ normSq4 (T y - T v) := normSq4_nonneg (T y - T v)
  have hexpand : normSq4 (T y - T v) =
      normSq4 (T y) - 2 * dot4 (T v) (T y) + normSq4 (T v) := by
    rw [normSq4_sub_eq, dot4_comm (T y) (T v)]
  linarith

/-- Special case of `tangent_halfspace_sound` with `T = id`. -/
theorem tangent_halfspace_sound_id
    (p v y : Fin 4 → ℝ) (c : ℝ)
    (hq : normSq4 y + dot4 p y + c ≤ 0) :
    2 * dot4 v y + dot4 p y + c - normSq4 v ≤ 0 :=
  tangent_halfspace_sound id p v y c hq

/-! ### 3. Vertex-List Completeness via Simplex Walk / Hahn–Banach Separation -/

/-- The halfspace polytope `{ y : Fin 4 → ℝ | ∀ i : Fin m, dot4 (a i) y ≤ b i }`. -/
def HalfspacePolytope {m : ℕ} (a : Fin m → Fin 4 → ℝ) (b : Fin m → ℝ) : Set (Fin 4 → ℝ) :=
  { y : Fin 4 → ℝ | ∀ i : Fin m, dot4 (a i) y ≤ b i }

/-- A nonzero direction `d` is an extreme edge ray of the tight cone at `v` if
it is feasible for all tight rows at `v` and lies in the 1D kernel of 3 linearly
independent tight rows at `v`. -/
def IsEdgeRay {m : ℕ} (a : Fin m → Fin 4 → ℝ) (b : Fin m → ℝ)
    (v d : Fin 4 → ℝ) : Prop :=
  d ≠ 0 ∧
  (∀ i : Fin m, dot4 (a i) v = b i → dot4 (a i) d ≤ 0) ∧
  ∃ idx : Fin 3 → Fin m,
    (∀ k : Fin 3, dot4 (a (idx k)) v = b (idx k)) ∧
    (∀ k : Fin 3, dot4 (a (idx k)) d = 0) ∧
    LinearIndependent ℝ (fun k : Fin 3 => a (idx k))

/-- Helper: 4 linearly independent tight rows at `v` imply the tight cone at `v` is pointed. -/
lemma pointed_of_four_tight {m : ℕ} (a : Fin m → Fin 4 → ℝ) (b : Fin m → ℝ)
    (v : Fin 4 → ℝ) (idx : Fin 4 → Fin m)
    (htight : ∀ k : Fin 4, dot4 (a (idx k)) v = b (idx k))
    (hli : LinearIndependent ℝ (fun k : Fin 4 => a (idx k))) :
    ∀ d : Fin 4 → ℝ, (∀ i : Fin m, dot4 (a i) v = b i → dot4 (a i) d = 0) → d = 0 := by
  intro d hd
  let hbasis : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hzero : ∀ k : Fin 4, dot4 (hbasis k) d = 0 := fun k => by
    simp only [hbasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact hd (idx k) (htight k)
  have hdot_all : ∀ x : Fin 4 → ℝ, dot4 x d = 0 := by
    intro x
    rw [← hbasis.sum_repr x]
    have hsum : ∀ s : Finset (Fin 4),
        dot4 (∑ k ∈ s, (hbasis.repr x k) • hbasis k) d =
        ∑ k ∈ s, (hbasis.repr x k) * dot4 (hbasis k) d := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [dot4_zero_left]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dot4_add_left, dot4_smul_left, ih]
    rw [hsum]
    exact Finset.sum_eq_zero fun k _ => by rw [hzero k, mul_zero]
  ext j
  have hj := hdot_all (Pi.single j 1)
  fin_cases j <;> simpa [dot4] using hj

/-- Induction lemma: in a pointed polyhedral cone `K = { d | ∀ i ∈ I, dot4 (a i) d ≤ 0 }` in `ℝ⁴`,
if there is a feasible direction `d₀` with `dot4 c d₀ > 0`, then for every `k ≤ 3`
there exists a feasible direction `d` with `dot4 c d > 0` orthogonal to `k` linearly
independent rows in `I`. -/
private lemma exists_feasible_pos_with_rank {m : ℕ}
    (a : Fin m → Fin 4 → ℝ) (I : Finset (Fin m)) (c : Fin 4 → ℝ)
    (hPointed : ∀ u : Fin 4 → ℝ, (∀ i ∈ I, dot4 (a i) u = 0) → u = 0)
    (d₀ : Fin 4 → ℝ) (hd₀_cone : ∀ i ∈ I, dot4 (a i) d₀ ≤ 0) (hd₀_pos : 0 < dot4 c d₀) :
    ∀ k : ℕ, k ≤ 3 →
      ∃ (d : Fin 4 → ℝ) (idx : Fin k → Fin m),
        (∀ i ∈ I, dot4 (a i) d ≤ 0) ∧
        0 < dot4 c d ∧
        (∀ j : Fin k, idx j ∈ I) ∧
        (∀ j : Fin k, dot4 (a (idx j)) d = 0) ∧
        LinearIndependent ℝ (fun j : Fin k => a (idx j)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨d₀, Fin.elim0, hd₀_cone, hd₀_pos, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    exact linearIndependent_empty_type
  | succ k ih =>
    obtain ⟨d, idx, hd_cone, hd_pos, hidx_mem, hidx_orth, hidx_li⟩ := ih (Nat.le_of_succ_le hk)
    -- Define the linear map L : ℝ⁴ → ℝ^(k+1) recording dot4 with a(idx j) and with c.
    let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) :=
      { toFun := fun u => Fin.snoc (fun j : Fin k => dot4 (a (idx j)) u) (dot4 c u)
        map_add' := fun u w => by
          ext r
          refine Fin.lastCases ?_ ?_ r
          · simp [Fin.snoc_last, dot4_add_right]
          · intro j; simp [Fin.snoc_castSucc, dot4_add_right]
        map_smul' := fun t u => by
          ext r
          refine Fin.lastCases ?_ ?_ r
          · simp [Fin.snoc_last, dot4_smul_right]
          · intro j; simp [Fin.snoc_castSucc, dot4_smul_right] }
    -- Since k + 1 ≤ 3 < 4, L is not injective, so ker L has a nonzero vector u₀.
    have hnot_inj : ¬ Function.Injective L := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fin_fun] at hle
      omega
    have hker : ∃ u₀ : Fin 4 → ℝ, u₀ ≠ 0 ∧ L u₀ = 0 := by
      by_contra h
      push Not at h
      apply hnot_inj
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      by_contra hu0
      exact h u hu0 hu
    obtain ⟨u₀, hu₀_ne, hu₀_ker⟩ := hker
    have hu₀_orth : ∀ j : Fin k, dot4 (a (idx j)) u₀ = 0 := by
      intro j
      have h1 := congr_fun hu₀_ker j.castSucc
      simpa [L, Fin.snoc_castSucc] using h1
    have hu₀_c : dot4 c u₀ = 0 := by
      have h1 := congr_fun hu₀_ker (Fin.last k)
      simpa [L, Fin.snoc_last] using h1
    -- By pointedness, some row i₀ ∈ I has dot4 (a i₀) u₀ ≠ 0.
    have hex_nz : ∃ i₀ ∈ I, dot4 (a i₀) u₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hu₀_ne (hPointed u₀ h)
    obtain ⟨i₀, hi₀_mem, hi₀_nz⟩ := hex_nz
    -- Orient u so that dot4 (a i₀) u > 0.
    obtain ⟨u, hu_orth, hu_c, hu_pos_ex⟩ :
        ∃ u : Fin 4 → ℝ,
          (∀ j : Fin k, dot4 (a (idx j)) u = 0) ∧
          dot4 c u = 0 ∧
          ∃ i₁ ∈ I, 0 < dot4 (a i₁) u := by
      rcases lt_or_gt_of_ne hi₀_nz with hlt | hgt
      · refine ⟨-u₀, fun j => by rw [dot4_neg_right, hu₀_orth j, neg_zero],
          by rw [dot4_neg_right, hu₀_c, neg_zero], i₀, hi₀_mem, by rw [dot4_neg_right]; linarith⟩
      · exact ⟨u₀, hu₀_orth, hu₀_c, i₀, hi₀_mem, hgt⟩
    -- Minimize the step length t_i = -dot4 (a i) d / dot4 (a i) u over J = {i ∈ I | dot4 (a i) u > 0}.
    let J : Finset (Fin m) := I.filter (fun i => 0 < dot4 (a i) u)
    have hJ_ne : J.Nonempty := by
      obtain ⟨i₁, hi₁_mem, hi₁_pos⟩ := hu_pos_ex
      exact ⟨i₁, Finset.mem_filter.mpr ⟨hi₁_mem, hi₁_pos⟩⟩
    obtain ⟨i_star, hi_star_J, hi_star_min⟩ :=
      Finset.exists_min_image J (fun i => -dot4 (a i) d / dot4 (a i) u) hJ_ne
    have hi_star_I : i_star ∈ I := (Finset.mem_filter.mp hi_star_J).1
    have hi_star_u : 0 < dot4 (a i_star) u := (Finset.mem_filter.mp hi_star_J).2
    let t_star : ℝ := -dot4 (a i_star) d / dot4 (a i_star) u
    have ht_nonneg : 0 ≤ t_star := by
      apply div_nonneg _ (le_of_lt hi_star_u)
      linarith [hd_cone i_star hi_star_I]
    let d' : Fin 4 → ℝ := d + t_star • u
    let idx' : Fin (k + 1) → Fin m := Fin.snoc idx i_star
    refine ⟨d', idx', ?_, ?_, ?_, ?_, ?_⟩
    · -- d' is feasible in the cone
      intro i hi
      rw [dot4_add_right, dot4_smul_right]
      by_cases hiu : 0 < dot4 (a i) u
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨hi, hiu⟩
        have hle : t_star ≤ -dot4 (a i) d / dot4 (a i) u := hi_star_min i hiJ
        have hmul : t_star * dot4 (a i) u ≤ -dot4 (a i) d :=
          (le_div_iff₀ hiu).mp hle
        linarith
      · push Not at hiu
        have hmul : t_star * dot4 (a i) u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hiu
        linarith [hd_cone i hi]
    · -- dot4 c d' > 0
      rw [dot4_add_right, dot4_smul_right, hu_c, mul_zero, add_zero]
      exact hd_pos
    · -- idx' j ∈ I
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [idx', Fin.snoc_last] using hi_star_I
      · intro j0; simpa [idx', Fin.snoc_castSucc] using hidx_mem j0
    · -- dot4 (a (idx' j)) d' = 0
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [idx', Fin.snoc_last, d', dot4_add_right, dot4_smul_right, t_star]
        have hne : dot4 (a i_star) u ≠ 0 := ne_of_gt hi_star_u
        field_simp [hne]
        ring
      · intro j0
        simp only [idx', Fin.snoc_castSucc, d', dot4_add_right, dot4_smul_right,
          hidx_orth j0, hu_orth j0, mul_zero, add_zero]
    · -- LinearIndependent ℝ (fun j => a (idx' j))
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hdot_sum : ∀ s : Finset (Fin (k + 1)),
          dot4 (∑ j ∈ s, g j • a (idx' j)) u = ∑ j ∈ s, g j * dot4 (a (idx' j)) u := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [dot4_zero_left]
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, dot4_add_left, dot4_smul_left, ih]
      have hlast_zero : g (Fin.last k) = 0 := by
        have h0 : dot4 (∑ j : Fin (k + 1), g j • a (idx' j)) u = 0 := by
          rw [hg, dot4_zero_left]
        rw [hdot_sum, Fin.sum_univ_castSucc] at h0
        have hcast : ∑ j : Fin k, g j.castSucc * dot4 (a (idx' j.castSucc)) u = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp [idx', Fin.snoc_castSucc, hu_orth j]
        rw [hcast, zero_add] at h0
        simp only [idx', Fin.snoc_last] at h0
        exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt hi_star_u)
      have hcast_sum : ∑ j : Fin k, g j.castSucc • a (idx j) = 0 := by
        rw [Fin.sum_univ_castSucc] at hg
        simp only [idx', Fin.snoc_castSucc, Fin.snoc_last, hlast_zero, zero_smul, add_zero] at hg
        exact hg
      have hcast_zero := (Fintype.linearIndependent_iff.mp hidx_li) (fun j => g j.castSucc) hcast_sum
      intro j
      refine Fin.lastCases ?_ ?_ j
      · exact hlast_zero
      · intro j0; exact hcast_zero j0

/-- **Vertex-List Completeness Theorem (Simplex-Walk / Hahn–Banach Proof):**
Let `P = HalfspacePolytope a b` and let `V : Finset (Fin 4 → ℝ)` be nonempty.
Suppose that for every `v ∈ V`:
1. The tight cone at `v` is pointed (`hPointed`), i.e., no nonzero vector is orthogonal
   to all tight rows at `v`; and
2. Every extreme edge ray `d` of the tight cone at `v` leads to another vertex
   `w = v + t • d ∈ V` with `t > 0` (`hEdges`).

Then `P ⊆ convexHull ℝ (V : Set (Fin 4 → ℝ))`. -/
theorem polytope_subset_convexHull_of_edges {m : ℕ}
    (a : Fin m → Fin 4 → ℝ) (b : Fin m → ℝ)
    (V : Finset (Fin 4 → ℝ)) (hV_ne : V.Nonempty)
    (hPointed : ∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m, dot4 (a i) v = b i → dot4 (a i) d = 0) → d = 0)
    (hEdges : ∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a b v d → ∃ w ∈ V, ∃ t : ℝ, 0 < t ∧ w = v + t • d) :
    HalfspacePolytope a b ⊆ convexHull ℝ (V : Set (Fin 4 → ℝ)) := by
  intro y₀ hy₀
  by_contra hy₀_not
  -- 1. Separate y₀ from the compact convex hull of V via Hahn–Banach.
  have hC_conv : Convex ℝ (convexHull ℝ (V : Set (Fin 4 → ℝ))) := convex_convexHull ℝ _
  have hC_closed : IsClosed (convexHull ℝ (V : Set (Fin 4 → ℝ))) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) V.finite_toSet).isClosed
  obtain ⟨f, s, hf_y₀, hs_lt⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hy₀_not
  -- Represent -f as dot4 c so that dot4 c y₀ > -s > dot4 c v for all v ∈ V.
  let c : Fin 4 → ℝ := fun k => -f (Pi.single k 1)
  have hf_eq : ∀ x : Fin 4 → ℝ, -f x = dot4 c x := by
    intro x
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 +
        x 2 • Pi.single 2 1 + x 3 • Pi.single 3 1 := by
      ext j
      fin_cases j <;> simp
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul, dot4, c]
    ring
  -- 2. Pick v ∈ V maximizing dot4 c v.
  obtain ⟨v, hv_V, hv_max⟩ := Finset.exists_max_image V (fun v => dot4 c v) hV_ne
  have hv_C : v ∈ convexHull ℝ (V : Set (Fin 4 → ℝ)) := subset_convexHull ℝ _ hv_V
  have hdiff_pos : 0 < dot4 c (y₀ - v) := by
    rw [dot4_sub_right, ← hf_eq y₀, ← hf_eq v]
    linarith [hs_lt v hv_C]
  -- 3. y₀ - v lies in the tight cone at v.
  let I : Finset (Fin m) := Finset.univ.filter (fun i => dot4 (a i) v = b i)
  have hdiff_cone : ∀ i ∈ I, dot4 (a i) (y₀ - v) ≤ 0 := by
    intro i hi
    have htight : dot4 (a i) v = b i := (Finset.mem_filter.mp hi).2
    rw [dot4_sub_right, htight]
    linarith [hy₀ i]
  have hPointed_I : ∀ u : Fin 4 → ℝ, (∀ i ∈ I, dot4 (a i) u = 0) → u = 0 := by
    intro u hu
    exact hPointed v hv_V u (fun i hi => hu i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  -- 4. Find an extreme edge ray d of the tight cone at v with dot4 c d > 0.
  obtain ⟨d, idx, hd_cone, hd_pos, hidx_I, hidx_orth, hidx_li⟩ :=
    exists_feasible_pos_with_rank a I c hPointed_I (y₀ - v) hdiff_cone hdiff_pos 3 le_rfl
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, dot4_zero_right] at hd_pos
    exact lt_irrefl 0 hd_pos
  have hd_edge : IsEdgeRay a b v d := by
    refine ⟨hd_ne, ?_, idx, ?_, hidx_orth, hidx_li⟩
    · intro i hi
      exact hd_cone i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    · intro k
      exact (Finset.mem_filter.mp (hidx_I k)).2
  -- 5. By edge-completeness, w = v + t • d ∈ V has strictly larger dot4 c w, contradiction!
  obtain ⟨w, hw_V, t, ht_pos, hw_eq⟩ := hEdges v hv_V d hd_edge
  have hw_gt : dot4 c v < dot4 c w := by
    rw [hw_eq, dot4_add_right, dot4_smul_right]
    linarith [mul_pos ht_pos hd_pos]
  linarith [hv_max w hw_V]

/-- Combined certification theorem: if `V` is a pointed, edge-complete vertex list for
`P = HalfspacePolytope a b`, and `normSq4 (A v - B w) ≤ M` for all `v, w ∈ V`,
then `normSq4 (A y - B y') ≤ M` for all `y, y' ∈ P`. -/
theorem convex_quad_le_on_polytope_of_edges {m : ℕ}
    (a : Fin m → Fin 4 → ℝ) (b : Fin m → ℝ)
    (A B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (V : Finset (Fin 4 → ℝ)) (hV_ne : V.Nonempty) (M : ℝ)
    (hPointed : ∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m, dot4 (a i) v = b i → dot4 (a i) d = 0) → d = 0)
    (hEdges : ∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a b v d → ∃ w ∈ V, ∃ t : ℝ, 0 < t ∧ w = v + t • d)
    (hV : ∀ v ∈ V, ∀ w ∈ V, normSq4 (A v - B w) ≤ M)
    {y y' : Fin 4 → ℝ}
    (hy : y ∈ HalfspacePolytope a b) (hy' : y' ∈ HalfspacePolytope a b) :
    normSq4 (A y - B y') ≤ M := by
  have hsub := polytope_subset_convexHull_of_edges a b V hV_ne hPointed hEdges
  exact convex_quad_le_of_vertices A B V M hV (hsub hy) (hsub hy')

end Borsuk4D
