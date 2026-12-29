import Mathlib.Topology.Clopen
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The Erdős–Ulam Problem (1945) & Uniform Structural Classification of Rational-Distance Sets

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 21 of
`gln_consequences`:
1. **Exact Quadratic-Field Rigidity (`rational_distance_coords_in_quadratic_field`):**
   Given 3 non-collinear points `P₁ = (0, 0)`, `P₂ = (d₁₂, 0)`, `P₃ = (x₃, y₃)` in `ℝ²` with
   rational pairwise distances `d₁₂, d₁₃, d₂₃ ∈ ℚ` (`d₁₂ ≠ 0`, `y₃ ≠ 0`):
   - `x₃ = (d₁₂² + d₁₃² - d₂₃²) / (2 d₁₂) ∈ ℚ` and `y₃² = d₁₃² - x₃² ∈ ℚ_{>0}`;
   - Every point `Q = (x, y) ∈ ℝ²` at rational distances `r₁, r₂, r₃ ∈ ℚ` from `P₁, P₂, P₃`
     has `x ∈ ℚ` and `y / y₃ ∈ ℚ` (hence `Q ∈ ℚ(√D)²` with `D = y₃² ∈ ℚ_{>0}`).
2. **Topological Nowhere-Density (`not_dense_of_subset_finite_closed_empty_interior`):**
   If a set `S` in a nonempty topological space is contained in a finite union of closed
   nowhere-dense subsets (such as real algebraic curves in `ℝ²`), then `S` is NOT dense.
3. **Uniform Structural Decomposition (`uniform_points_outside_lines_circles`):**
   If `S` is covered by a finite union of `m` non-line/non-circle curve components each carrying
   at most `B` points (from `constantterm/gln`'s `UniformBoundedness`), then the number of
   points of `S` outside its line/circle components is at most `m * B`.
-/

namespace ErdosUlam

section QuadraticFieldRigidity

/-- **Anchor Triangle Rationality:**
    If `P₁ = (0,0)`, `P₂ = (d₁₂, 0)` (`d₁₂ ≠ 0`), and `P₃ = (x₃, y₃)` satisfy
    `x₃² + y₃² = d₁₃²` and `(x₃ - d₁₂)² + y₃² = d₂₃²`, then
    `x₃ = (d₁₂² + d₁₃² - d₂₃²) / (2 d₁₂)` and `y₃² = d₁₃² - x₃²`. -/
theorem anchor_triangle_rational
    {d₁₂ d₁₃ d₂₃ x₃ y₃ : ℝ} (hd₁₂ : d₁₂ ≠ 0)
    (h13 : x₃ ^ 2 + y₃ ^ 2 = d₁₃ ^ 2)
    (h23 : (x₃ - d₁₂) ^ 2 + y₃ ^ 2 = d₂₃ ^ 2) :
    x₃ = (d₁₂ ^ 2 + d₁₃ ^ 2 - d₂₃ ^ 2) / (2 * d₁₂) ∧ y₃ ^ 2 = d₁₃ ^ 2 - x₃ ^ 2 := by
  constructor
  · have hsub : 2 * d₁₂ * x₃ = d₁₂ ^ 2 + d₁₃ ^ 2 - d₂₃ ^ 2 := by linarith
    field_simp
    linarith
  · linarith

/-- **Exact Quadratic-Field Rigidity for Rational-Distance Points:**
    With `P₁ = (0,0)`, `P₂ = (d₁₂, 0)` (`d₁₂ ∈ ℚ`, `d₁₂ ≠ 0`), `P₃ = (x₃, y₃)` (`y₃ ≠ 0`,
    `x₃ ∈ ℚ`, `y₃² ∈ ℚ`), every point `Q = (x, y) ∈ ℝ²` at rational distances `r₁, r₂, r₃ ∈ ℚ`
    from `P₁, P₂, P₃` satisfies `x ∈ ℚ` and `y = q * y₃` for an explicit `q ∈ ℚ`!
    Thus every such `Q` is a `ℚ(√D)`-rational point (`D = y₃² ∈ ℚ_{>0}`) on the Shaffaf–Tao
    distance surface. -/
theorem rational_distance_coords_in_quadratic_field
    {d₁₂ d₁₃ d₂₃ r₁ r₂ r₃ : ℚ} (hd₁₂ : (d₁₂ : ℝ) ≠ 0)
    {x₃ y₃ x y : ℝ} (hy₃ : y₃ ≠ 0)
    (h13 : x₃ ^ 2 + y₃ ^ 2 = (d₁₃ : ℝ) ^ 2)
    (h23 : (x₃ - (d₁₂ : ℝ)) ^ 2 + y₃ ^ 2 = (d₂₃ : ℝ) ^ 2)
    (hq1 : x ^ 2 + y ^ 2 = (r₁ : ℝ) ^ 2)
    (hq2 : (x - (d₁₂ : ℝ)) ^ 2 + y ^ 2 = (r₂ : ℝ) ^ 2)
    (hq3 : (x - x₃) ^ 2 + (y - y₃) ^ 2 = (r₃ : ℝ) ^ 2) :
    ∃ (qx qy qD : ℚ),
      x = (qx : ℝ) ∧ y = (qy : ℝ) * y₃ ∧ y₃ ^ 2 = (qD : ℝ) := by
  have hd₁₂_q : d₁₂ ≠ 0 := by exact_mod_cast hd₁₂
  rcases anchor_triangle_rational hd₁₂ h13 h23 with ⟨hx₃_eq, hy₃_sq⟩
  let qx₃ : ℚ := (d₁₂ ^ 2 + d₁₃ ^ 2 - d₂₃ ^ 2) / (2 * d₁₂)
  have hx₃_cast : x₃ = (qx₃ : ℝ) := by
    rw [hx₃_eq]; simp only [qx₃, sq]; push_cast; rfl
  let qD : ℚ := d₁₃ ^ 2 - qx₃ ^ 2
  have hD_cast : y₃ ^ 2 = (qD : ℝ) := by
    rw [hy₃_sq, hx₃_cast]; simp only [qD, sq]; push_cast; rfl
  have hqD_ne : (qD : ℝ) ≠ 0 := by
    rw [← hD_cast]; exact pow_ne_zero 2 hy₃
  let qx : ℚ := (d₁₂ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d₁₂)
  have hx_eq : x = (qx : ℝ) := by
    have hsub : 2 * (d₁₂ : ℝ) * x = (d₁₂ : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2 := by linarith
    simp only [qx, sq]; push_cast
    field_simp
    linarith
  let qy : ℚ := (d₁₃ ^ 2 + r₁ ^ 2 - r₃ ^ 2 - 2 * qx₃ * qx) / (2 * qD)
  have hy_eq : y = (qy : ℝ) * y₃ := by
    have hsub3 : 2 * y₃ * y = (d₁₃ : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (r₃ : ℝ) ^ 2 - 2 * x₃ * x := by
      linarith
    have hmul : (2 * (qD : ℝ)) * y =
        ((d₁₃ : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (r₃ : ℝ) ^ 2 - 2 * (qx₃ : ℝ) * (qx : ℝ)) * y₃ := by
      rw [← hD_cast, ← hx₃_cast, ← hx_eq]
      calc (2 * y₃ ^ 2) * y = (2 * y₃ * y) * y₃ := by ring
        _ = ((d₁₃ : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (r₃ : ℝ) ^ 2 - 2 * x₃ * x) * y₃ := by rw [hsub3]
    simp only [qy, sq]; push_cast
    field_simp
    linarith
  exact ⟨qx, qy, qD, hx_eq, hy_eq, hD_cast⟩

end QuadraticFieldRigidity

section TopologicalNowhereDensity

/-- **Finite Union of Closed Nowhere-Dense Sets is Nowhere Dense (hence Not Dense):**
    In any nonempty topological space `X`, a subset `S` contained in a finite union of closed
    subsets with empty interior (such as finitely many algebraic curves in `ℝ²`) cannot be dense. -/
theorem not_dense_of_subset_finite_closed_empty_interior
    {X : Type*} [TopologicalSpace X] [Nonempty X]
    {ι : Type*} (F : Finset ι) (C : ι → Set X)
    (hclosed : ∀ i ∈ F, IsClosed (C i))
    (hint : ∀ i ∈ F, interior (C i) = ∅)
    {S : Set X} (hsub : S ⊆ ⋃ i ∈ F, C i) :
    ¬ Dense S := by
  classical
  have hU_closed : IsClosed (⋃ i ∈ F, C i) :=
    Set.Finite.isClosed_biUnion F.finite_toSet fun i hi => hclosed i hi
  have hU_int : ∀ G : Finset ι, (∀ i ∈ G, IsClosed (C i)) → (∀ i ∈ G, interior (C i) = ∅) →
      interior (⋃ i ∈ G, C i) = ∅ := by
    intro G
    induction G using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a s ha ih =>
      intro hcl hintG
      have hC_cl : IsClosed (C a) := hcl a (Finset.mem_insert_self a s)
      have hC_int : interior (C a) = ∅ := hintG a (Finset.mem_insert_self a s)
      have hs_int : interior (⋃ i ∈ s, C i) = ∅ :=
        ih (fun i hi => hcl i (Finset.mem_insert_of_mem hi))
           (fun i hi => hintG i (Finset.mem_insert_of_mem hi))
      have hunion : (⋃ i ∈ insert a s, C i) = C a ∪ ⋃ i ∈ s, C i := by
        ext z; simp [Finset.mem_insert]
      rw [hunion, Set.eq_empty_iff_forall_notMem]
      intro x hx
      let V : Set X := interior (C a ∪ ⋃ i ∈ s, C i)
      have hV_open : IsOpen V := isOpen_interior
      have hV_not_sub : ¬ V ⊆ C a := by
        intro hsubC
        have h1 : V ⊆ interior (C a) := interior_maximal hsubC hV_open
        rw [hC_int] at h1
        exact Set.notMem_empty x (h1 hx)
      rcases Set.not_subset.mp hV_not_sub with ⟨y, hyV, hyCa⟩
      have hW_open : IsOpen (V \ C a) := hV_open.sdiff hC_cl
      have hW_sub : V \ C a ⊆ ⋃ i ∈ s, C i := by
        intro z ⟨hzV, hzCa⟩
        have hzU : z ∈ C a ∪ ⋃ i ∈ s, C i := interior_subset hzV
        exact hzU.resolve_left hzCa
      have hy_int : y ∈ interior (⋃ i ∈ s, C i) :=
        interior_maximal hW_sub hW_open ⟨hyV, hyCa⟩
      rw [hs_int] at hy_int
      exact Set.notMem_empty y hy_int
  intro hdense
  have hcl_univ : closure S = Set.univ := hdense.closure_eq
  have hU_univ : (⋃ i ∈ F, C i) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hcl_univ]
    exact closure_minimal hsub hU_closed
  have : interior (Set.univ : Set X) = ∅ := by rw [← hU_univ]; exact hU_int F hclosed hint
  rw [interior_univ] at this
  exact Set.univ_nonempty.ne_empty this

end TopologicalNowhereDensity

section UniformStructure

/-- **Uniform Boundedness Outside Line/Circle Components:**
    If the points of `S` outside lines and circles are covered by `m` curve components each
    containing at most `B` points, then the exceptional set has cardinality at most `m * B`. -/
theorem uniform_points_outside_lines_circles
    {α ι : Type*} [DecidableEq α]
    (comps : Finset ι) (pts : ι → Finset α) (B : ℕ)
    (hbound : ∀ i ∈ comps, (pts i).card ≤ B)
    (E : Finset α) (hcov : E ⊆ comps.biUnion pts) :
    E.card ≤ comps.card * B := by
  calc E.card
      ≤ (comps.biUnion pts).card := Finset.card_le_card hcov
    _ ≤ ∑ i ∈ comps, (pts i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ comps, B := Finset.sum_le_sum hbound
    _ = comps.card * B := by simp

end UniformStructure

end ErdosUlam
