import Mathlib.Tactic

/-!
# Borsuk's Conjecture in ℝ⁴ — Small Circumradius Regime (`r < 3/10`)

Every subset of the 4-dimensional Euclidean ball `B(0, R)` with `R² < 3/10` admits a
partition into 5 sets of squared diameter at most `(10/3) R² < 1`, via the 5 Voronoi
cones of a regular 4-simplex embedded in the zero-sum hyperplane `{z ∈ ℝ⁵ | ∑ zᵢ = 0}`.

The core inequality `‖x - y‖² ≤ (5/3)(‖x‖² + ‖y‖²)` for two points in the same cone
follows from a single exact sum-of-squares identity.
-/

namespace Borsuk4D

/-- Zero-sum hyperplane `H₀ ⊂ ℝ⁵` (isometric to `ℝ⁴`). -/
def H0 (x : Fin 5 → ℝ) : Prop :=
  x 0 + x 1 + x 2 + x 3 + x 4 = 0

/-- Squared Euclidean norm in `ℝ⁵`. -/
def normSq5 (x : Fin 5 → ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2

/-- Squared Euclidean distance in `ℝ⁵`. -/
def distSq5 (x y : Fin 5 → ℝ) : ℝ :=
  (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 + (x 4 - y 4) ^ 2

/-- The `k`-th Voronoi cone of the regular 4-simplex in `H₀`: coordinate `k` is maximal. -/
def simplexCone (k : Fin 5) (x : Fin 5 → ℝ) : Prop :=
  ∀ j : Fin 5, x j ≤ x k

/-- Every point in `H₀` belongs to at least one of the 5 simplex cones. -/
lemma exists_simplexCone (x : Fin 5 → ℝ) : ∃ k : Fin 5, simplexCone k x := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ x ⟨0, Finset.mem_univ 0⟩
  exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩

/-- Core 1-line SOS identity for Cone 0:
    if `x, y ∈ H₀` both have coordinate 0 maximal, then
    `distSq5 x y ≤ (5 / 3) * (normSq5 x + normSq5 y)`. -/
lemma simplexCone_zero_diam_bound (x y : Fin 5 → ℝ)
    (hx0 : H0 x) (hy0 : H0 y)
    (hx : simplexCone 0 x) (hy : simplexCone 0 y) :
    distSq5 x y ≤ (5 / 3 : ℝ) * (normSq5 x + normSq5 y) := by
  have ha1 : 0 ≤ x 0 - x 1 := sub_nonneg.mpr (hx 1)
  have ha2 : 0 ≤ x 0 - x 2 := sub_nonneg.mpr (hx 2)
  have ha3 : 0 ≤ x 0 - x 3 := sub_nonneg.mpr (hx 3)
  have ha4 : 0 ≤ x 0 - x 4 := sub_nonneg.mpr (hx 4)
  have hb1 : 0 ≤ y 0 - y 1 := sub_nonneg.mpr (hy 1)
  have hb2 : 0 ≤ y 0 - y 2 := sub_nonneg.mpr (hy 2)
  have hb3 : 0 ≤ y 0 - y 3 := sub_nonneg.mpr (hy 3)
  have hb4 : 0 ≤ y 0 - y 4 := sub_nonneg.mpr (hy 4)
  unfold H0 at hx0 hy0
  unfold distSq5 normSq5
  set a1 := x 0 - x 1
  set a2 := x 0 - x 2
  set a3 := x 0 - x 3
  set a4 := x 0 - x 4
  set b1 := y 0 - y 1
  set b2 := y 0 - y 2
  set b3 := y 0 - y 3
  set b4 := y 0 - y 4
  set sa := a1 + a2 + a3 + a4
  set sb := b1 + b2 + b3 + b4
  have h1 : 0 ≤ a1 * b1 := mul_nonneg ha1 hb1
  have h2 : 0 ≤ a2 * b2 := mul_nonneg ha2 hb2
  have h3 : 0 ≤ a3 * b3 := mul_nonneg ha3 hb3
  have h4 : 0 ≤ a4 * b4 := mul_nonneg ha4 hb4
  have h_id :
      60 * ((5 / 3 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 + (x 4) ^ 2 +
        ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 + (y 4) ^ 2)) -
        ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 + (x 4 - y 4) ^ 2))
      = 2 * (20 * ((a1 + b1 - (sa + sb) / 4) ^ 2 + (a2 + b2 - (sa + sb) / 4) ^ 2 +
                   (a3 + b3 - (sa + sb) / 4) ^ 2 + (a4 + b4 - (sa + sb) / 4) ^ 2) +
             (sa - sb) ^ 2 + 20 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4)) := by
    have hx_eq : x 0 = sa / 5 := by linarith
    have hy_eq : y 0 = sb / 5 := by linarith
    have hx1 : x 1 = sa / 5 - a1 := by linarith
    have hx2 : x 2 = sa / 5 - a2 := by linarith
    have hx3 : x 3 = sa / 5 - a3 := by linarith
    have hx4 : x 4 = sa / 5 - a4 := by linarith
    have hy1 : y 1 = sb / 5 - b1 := by linarith
    have hy2 : y 2 = sb / 5 - b2 := by linarith
    have hy3 : y 3 = sb / 5 - b3 := by linarith
    have hy4 : y 4 = sb / 5 - b4 := by linarith
    rw [hx_eq, hy_eq, hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4]
    ring
  have hs1 : 0 ≤ (a1 + b1 - (sa + sb) / 4) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (a2 + b2 - (sa + sb) / 4) ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ (a3 + b3 - (sa + sb) / 4) ^ 2 := sq_nonneg _
  have hs4 : 0 ≤ (a4 + b4 - (sa + sb) / 4) ^ 2 := sq_nonneg _
  have hs5 : 0 ≤ (sa - sb) ^ 2 := sq_nonneg _
  linarith

/-- By coordinate permutation symmetry, the bound holds on all 5 simplex cones. -/
theorem simplexCone_diam_bound (k : Fin 5) (x y : Fin 5 → ℝ)
    (hx0 : H0 x) (hy0 : H0 y)
    (hx : simplexCone k x) (hy : simplexCone k y) :
    distSq5 x y ≤ (5 / 3 : ℝ) * (normSq5 x + normSq5 y) := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 k
  let x' : Fin 5 → ℝ := x ∘ σ
  let y' : Fin 5 → ℝ := y ∘ σ
  have hx0' : H0 x' := by
    fin_cases k <;> (unfold H0 at hx0 ⊢; simp [x', σ, Equiv.swap_apply_def] at *; linarith)
  have hy0' : H0 y' := by
    fin_cases k <;> (unfold H0 at hy0 ⊢; simp [y', σ, Equiv.swap_apply_def] at *; linarith)
  have hx' : simplexCone 0 x' := by
    intro j
    simpa [x', σ, Equiv.swap_apply_left] using hx (σ j)
  have hy' : simplexCone 0 y' := by
    intro j
    simpa [y', σ, Equiv.swap_apply_left] using hy (σ j)
  have h := simplexCone_zero_diam_bound x' y' hx0' hy0' hx' hy'
  have hd : distSq5 x' y' = distSq5 x y := by
    fin_cases k <;> (unfold distSq5; simp [x', y', σ, Equiv.swap_apply_def]; try ring)
  have hnx : normSq5 x' = normSq5 x := by
    fin_cases k <;> (unfold normSq5; simp [x', σ, Equiv.swap_apply_def]; try ring)
  have hny : normSq5 y' = normSq5 y := by
    fin_cases k <;> (unfold normSq5; simp [y', σ, Equiv.swap_apply_def]; try ring)
  linarith

/-- **Small-Radius 5-Partition Theorem (`r < 3/10`):**
    Any subset `K ⊆ H₀ ≅ ℝ⁴` contained in the ball of squared radius `r < 3/10`
    is covered by the 5 simplex cones, each having squared diameter at most `(10/3) r < 1`. -/
theorem borsuk4_small_radius (r : ℝ) (hr : r < 3 / 10) :
    ∃ (P : Fin 5 → (Fin 5 → ℝ) → Prop),
      (∀ x, H0 x → ∃ k, P k x) ∧
      (∀ k x y, H0 x → H0 y → normSq5 x ≤ r → normSq5 y ≤ r →
        P k x → P k y → distSq5 x y ≤ (10 / 3 : ℝ) * r) ∧
      (10 / 3 : ℝ) * r < 1 := by
  refine ⟨simplexCone, fun x _ => exists_simplexCone x, ?_, by linarith⟩
  intro k x y hx0 hy0 hnx hny hxk hyk
  have h := simplexCone_diam_bound k x y hx0 hy0 hxk hyk
  linarith

end Borsuk4D
