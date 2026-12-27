import Borsuk4D.PolytopeCert
import Borsuk4D.JungReduction

/-!
# Polar-Frame Ordered-Gap Four-Anchors Formalization (`Borsuk4D.FourAnchors`)

This module formalizes the three core mathematical components of Xiang's Polar-Frame
Ordered-Gap Four-Anchors Theorem (`S ≥ 0.3641`) in Lean 4, wired directly into
`Borsuk4D.PolytopeCert`:

1. **Part 1 (Pure Algebra — Ordered-Gap Coordinate Frame & Rearrangement Bounds):**
   - Exact rational Euclidean isometry `iso4` / `horiz4` between `1⊥ × ℝ ⊂ ℝ⁴ × ℝ` and `ℝ⁴`.
   - Ordered-gap matrix `H`, linear maps `gapToPolar` (`A`), `gapToPolarRev0` (`B₀`),
     `gapToPolarRev1` (`B₁`), quadratic form `quadQ y = normSq4 (gapToPolar y)`,
     and rearrangement diameter upper bounds `f0 y y' = normSq4 (gapToPolar y - gapToPolarRev0 y')`
     and `f1 y y' = normSq4 (gapToPolar y - gapToPolarRev1 y')`.
   - Proofs that for any two points `p, p' ∈ ℝ⁴`, `distSq4 p p' ≤ f0 y y'` in the central
     label and `distSq4 p p' ≤ f1 y y'` in any common peripheral label.

2. **Part 2 (Four-Anchors Weight & Deficit Bound — Lemma 2.2):**
   - Exact variance identity `d = (1/2) ∑ (α_i - 1/4)^2 + ∑_{i<j} α_i α_j δ_{ij}`
     for `d = 3/8 - S`.
   - Nonnegativity `0 ≤ d` (`S ≤ 3/8`), weight bounds `6*S - 2 ≤ α_i ≤ 1 - 2*S`,
     `s0 < 1` for `S ≥ 36/100` (in particular `S ≥ 3641/10000`), and the sharp deficit
     bound `s0 ≤ 16 * d / (1 - 8 * d)`.

3. **Part 3 (Tangent-Halfspace Polytope Diameter Certification → `HasBorsuk5Cover`):**
   - Soundness of tangent-halfspace cuts `(halfB0 v + p) · y ≤ quadQ v - c` for
     quadratic contact inequalities `quadQ y + p · y + c ≤ 0`.
   - End-to-end wiring into `PolytopeCert.convex_quad_le_on_polytope_of_edges` showing
     that any edge-complete vertex lists `V₀, V₁` for the central and peripheral
     tangent-halfspace polytopes with `max f_i(v, w) < 1` immediately yield
     `HasBorsuk5Cover K`.
-/

namespace Borsuk4D
noncomputable section

/-! ==========================================================================
    PART 1: Polar-Frame Ordered-Gap Coordinate Transform & Rearrangement Bounds
    ========================================================================== -/

/-- Rational Euclidean isometry from `1⊥ × ℝ` into `ℝ⁴`, using the orthonormal
Haar basis of `1⊥ ⊂ ℝ⁴`. -/
def iso4 (x : Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ
  | 0 => (x 0 + x 1 - x 2 - x 3) / 2
  | 1 => (x 0 - x 1 + x 2 - x 3) / 2
  | 2 => (x 0 - x 1 - x 2 + x 3) / 2
  | 3 => t

/-- Inverse horizontal projection `ℝ⁴ → 1⊥ ⊂ ℝ⁴` associated with `iso4`. -/
def horiz4 (p : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => (p 0 + p 1 + p 2) / 2
  | 1 => (p 0 - p 1 - p 2) / 2
  | 2 => (-p 0 + p 1 - p 2) / 2
  | 3 => (-p 0 - p 1 + p 2) / 2

lemma horiz4_sum_zero (p : Fin 4 → ℝ) :
    horiz4 p 0 + horiz4 p 1 + horiz4 p 2 + horiz4 p 3 = 0 := by
  simp only [horiz4]; ring

lemma iso4_horiz4 (p : Fin 4 → ℝ) : iso4 (horiz4 p) (p 3) = p := by
  ext i
  fin_cases i <;> simp [iso4, horiz4] <;> ring

lemma horiz4_iso4 (x : Fin 4 → ℝ) (t : ℝ) (hx : x 0 + x 1 + x 2 + x 3 = 0) :
    horiz4 (iso4 x t) = x := by
  ext i
  fin_cases i <;> simp [iso4, horiz4] <;> linarith

lemma normSq4_iso4 (x : Fin 4 → ℝ) (t : ℝ) (hx : x 0 + x 1 + x 2 + x 3 = 0) :
    normSq4 (iso4 x t) = normSq4 x + t ^ 2 := by
  unfold normSq4 dot4
  simp only [iso4]
  have hsq : (x 0 + x 1 + x 2 + x 3) ^ 2 = 0 := by rw [hx]; ring
  linarith [show ((x 0 + x 1 - x 2 - x 3) / 2) * ((x 0 + x 1 - x 2 - x 3) / 2) +
      ((x 0 - x 1 + x 2 - x 3) / 2) * ((x 0 - x 1 + x 2 - x 3) / 2) +
      ((x 0 - x 1 - x 2 + x 3) / 2) * ((x 0 - x 1 - x 2 + x 3) / 2) + t * t
      = (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) + t ^ 2 -
        (x 0 + x 1 + x 2 + x 3) ^ 2 / 4 by ring]

lemma normSq4_eq_horiz4 (p : Fin 4 → ℝ) :
    normSq4 p = normSq4 (horiz4 p) + (p 3) ^ 2 := by
  conv_lhs => rw [← iso4_horiz4 p]
  exact normSq4_iso4 (horiz4 p) (p 3) (horiz4_sum_zero p)

lemma distSq4_iso4 (x x' : Fin 4 → ℝ) (t t' : ℝ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (hx' : x' 0 + x' 1 + x' 2 + x' 3 = 0) :
    distSq4 (iso4 x t) (iso4 x' t') = distSq4 x x' + (t - t') ^ 2 := by
  have hsub : iso4 x t - iso4 x' t' = iso4 (x - x') (t - t') := by
    ext i; fin_cases i <;> simp [iso4, Pi.sub_apply] <;> ring
  have hdist : ∀ u v : Fin 4 → ℝ, distSq4 u v = normSq4 (u - v) := by
    intro u v; unfold distSq4 normSq4 dot4; simp [Pi.sub_apply]; ring
  rw [hdist, hsub, normSq4_iso4 (x - x') (t - t'), ← hdist]
  simp only [Pi.sub_apply]
  linarith

lemma distSq4_eq_horiz4 (p p' : Fin 4 → ℝ) :
    distSq4 p p' = distSq4 (horiz4 p) (horiz4 p') + (p 3 - p' 3) ^ 2 := by
  conv_lhs => rw [← iso4_horiz4 p, ← iso4_horiz4 p']
  exact distSq4_iso4 (horiz4 p) (horiz4 p') (p 3) (p' 3)
    (horiz4_sum_zero p) (horiz4_sum_zero p')

/-- Horizontal block `H_x y = 4 x` of Xiang's ordered-gap matrix `H`, where
`y = (z₁, z₂, z₃, t)` and `z_j = x_j - x_{j+1}`. -/
def Hx (y : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => 3 * y 0 + 2 * y 1 + y 2
  | 1 => -y 0 + 2 * y 1 + y 2
  | 2 => -y 0 - 2 * y 1 + y 2
  | 3 => -y 0 - 2 * y 1 - 3 * y 2

/-- Scaled horizontal coordinates `x = H_x y / 4` in `1⊥`. -/
def gapToHoriz (y : Fin 4 → ℝ) : Fin 4 → ℝ := fun i => Hx y i / 4

lemma gapToHoriz_sum_zero (y : Fin 4 → ℝ) :
    gapToHoriz y 0 + gapToHoriz y 1 + gapToHoriz y 2 + gapToHoriz y 3 = 0 := by
  simp only [gapToHoriz, Hx]; ring

lemma gapToHoriz_of_sorted (s : Fin 4 → ℝ) (hs : s 0 + s 1 + s 2 + s 3 = 0) (t : ℝ) :
    gapToHoriz ![s 0 - s 1, s 1 - s 2, s 2 - s 3, t] = s := by
  ext i
  fin_cases i <;> simp [gapToHoriz, Hx] <;> linarith

/-- Reversal permutation `σ₀ = (3, 2, 1, 0)` on horizontal coordinates (central label). -/
def sigma0 : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0

/-- Partial reversal permutation `σ₁ = (0, 3, 2, 1)` fixing the largest coordinate
(peripheral label). -/
def sigma1 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1

lemma gapToHoriz_comp_sigma0_sum_zero (y : Fin 4 → ℝ) :
    gapToHoriz y (sigma0 0) + gapToHoriz y (sigma0 1) +
    gapToHoriz y (sigma0 2) + gapToHoriz y (sigma0 3) = 0 := by
  simp only [sigma0, gapToHoriz, Hx]; ring

lemma gapToHoriz_comp_sigma1_sum_zero (y : Fin 4 → ℝ) :
    gapToHoriz y (sigma1 0) + gapToHoriz y (sigma1 1) +
    gapToHoriz y (sigma1 2) + gapToHoriz y (sigma1 3) = 0 := by
  simp only [sigma1, gapToHoriz, Hx]; ring

/-- Linear map `A : ℝ⁴ → ℝ⁴` sending ordered-gap vector `y = (z₁, z₂, z₃, t)` to
polar coordinates `iso4 (H_x y / 4) t`. -/
def gapToPolar : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun y := iso4 (gapToHoriz y) (y 3)
  map_add' y₁ y₂ := by
    ext i; fin_cases i <;> simp [iso4, gapToHoriz, Hx, Pi.add_apply] <;> ring
  map_smul' c y := by
    ext i; fin_cases i <;> simp [iso4, gapToHoriz, Hx, Pi.smul_apply] <;> ring

/-- Linear map `B₀ : ℝ⁴ → ℝ⁴` sending `y` to `iso4 (σ₀ (H_x y / 4)) t` (central reversal). -/
def gapToPolarRev0 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun y := iso4 (fun i => gapToHoriz y (sigma0 i)) (y 3)
  map_add' y₁ y₂ := by
    ext i; fin_cases i <;> simp [iso4, gapToHoriz, Hx, sigma0, Pi.add_apply] <;> ring
  map_smul' c y := by
    ext i; fin_cases i <;> simp [iso4, gapToHoriz, Hx, sigma0, Pi.smul_apply] <;> ring

/-- Linear map `B₁ : ℝ⁴ → ℝ⁴` sending `y` to `iso4 (σ₁ (H_x y / 4)) t` (peripheral reversal). -/
def gapToPolarRev1 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun y := iso4 (fun i => gapToHoriz y (sigma1 i)) (y 3)
  map_add' y₁ y₂ := by
    ext i; fin_cases i <;> simp [iso4, gapToHoriz, Hx, sigma1, Pi.add_apply] <;> ring
  map_smul' c y := by
    ext i; fin_cases i <;> simp [iso4, gapToHoriz, Hx, sigma1, Pi.smul_apply] <;> ring

/-- Quadratic form `q(y) = (1/4) yᵀ B₀ y = ‖H y‖² / 16 = normSq4 (gapToPolar y)`. -/
def quadQ (y : Fin 4 → ℝ) : ℝ := normSq4 (gapToPolar y)

/-- Explicit closed form of `q(y) = (3 z₁² + 4 z₂² + 3 z₃² + 4 z₁ z₂ + 2 z₁ z₃ + 4 z₂ z₃)/4 + t²`. -/
lemma quadQ_expand (y : Fin 4 → ℝ) :
    quadQ y = (3 * y 0 ^ 2 + 4 * y 1 ^ 2 + 3 * y 2 ^ 2 +
      4 * y 0 * y 1 + 2 * y 0 * y 2 + 4 * y 1 * y 2) / 4 + y 3 ^ 2 := by
  unfold quadQ normSq4 dot4
  simp only [gapToPolar, LinearMap.coe_mk, AddHom.coe_mk, iso4, gapToHoriz, Hx]
  ring

lemma quadQ_nonneg (y : Fin 4 → ℝ) : 0 ≤ quadQ y := normSq4_nonneg _

/-- Central-label rearrangement squared-diameter upper bound
`f₀(y, y') = (1/16) ‖H y - σ₀ H y'‖² = normSq4 (gapToPolar y - gapToPolarRev0 y')`. -/
def f0 (y y' : Fin 4 → ℝ) : ℝ := normSq4 (gapToPolar y - gapToPolarRev0 y')

/-- Peripheral-label rearrangement squared-diameter upper bound
`f₁(y, y') = (1/16) ‖H y - σ₁ H y'‖² = normSq4 (gapToPolar y - gapToPolarRev1 y')`. -/
def f1 (y y' : Fin 4 → ℝ) : ℝ := normSq4 (gapToPolar y - gapToPolarRev1 y')

lemma f0_eq_distSq4 (y y' : Fin 4 → ℝ) :
    f0 y y' = distSq4 (gapToHoriz y) (fun i => gapToHoriz y' (sigma0 i)) + (y 3 - y' 3) ^ 2 := by
  have hdist : ∀ u v : Fin 4 → ℝ, normSq4 (u - v) = distSq4 u v := by
    intro u v; unfold distSq4 normSq4 dot4; simp [Pi.sub_apply]; ring
  unfold f0
  rw [hdist]
  exact distSq4_iso4 (gapToHoriz y) (fun i => gapToHoriz y' (sigma0 i)) (y 3) (y' 3)
    (gapToHoriz_sum_zero y) (gapToHoriz_comp_sigma0_sum_zero y')

lemma f1_eq_distSq4 (y y' : Fin 4 → ℝ) :
    f1 y y' = distSq4 (gapToHoriz y) (fun i => gapToHoriz y' (sigma1 i)) + (y 3 - y' 3) ^ 2 := by
  have hdist : ∀ u v : Fin 4 → ℝ, normSq4 (u - v) = distSq4 u v := by
    intro u v; unfold distSq4 normSq4 dot4; simp [Pi.sub_apply]; ring
  unfold f1
  rw [hdist]
  exact distSq4_iso4 (gapToHoriz y) (fun i => gapToHoriz y' (sigma1 i)) (y 3) (y' 3)
    (gapToHoriz_sum_zero y) (gapToHoriz_comp_sigma1_sum_zero y')

/-- Half of Xiang's quadratic matrix `B₀`: `halfB0 v = (1/2) B₀ v = ∇q(v)`. -/
def halfB0 (v : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => 3 / 2 * v 0 + v 1 + 1 / 2 * v 2
  | 1 => v 0 + 2 * v 1 + v 2
  | 2 => 1 / 2 * v 0 + v 1 + 3 / 2 * v 2
  | 3 => 2 * v 3

lemma two_dot4_gapToPolar_eq (v y : Fin 4 → ℝ) :
    2 * dot4 (gapToPolar v) (gapToPolar y) = dot4 (halfB0 v) y := by
  unfold dot4
  simp only [gapToPolar, LinearMap.coe_mk, AddHom.coe_mk, iso4, gapToHoriz, Hx, halfB0]
  ring

/-! #### Elementary Sorting & Rearrangement Lemmas on `Fin 4` -/

/-- Any vector `x : Fin 4 → ℝ` can be sorted in nonincreasing order by a permutation `π`
whose index `0` is any given maximizer `k` of `x`. -/
lemma exists_sort4_with_max (x : Fin 4 → ℝ) (k : Fin 4) (hk : ∀ i : Fin 4, x i ≤ x k) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = k ∧
      x (π 1) ≤ x (π 0) ∧ x (π 2) ≤ x (π 1) ∧ x (π 3) ≤ x (π 2) := by
  -- Step 1: move `k` to position 0.
  let π₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 k
  have hπ₁0 : π₁ 0 = k := Equiv.swap_apply_left 0 k
  -- Step 2: among positions {1, 2, 3}, pick a maximizer `m` of `x ∘ π₁`.
  let S123 : Finset (Fin 4) := {1, 2, 3}
  have hS_ne : S123.Nonempty := ⟨1, by simp [S123]⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S123 (fun i => x (π₁ i)) hS_ne
  have hm0 : m ≠ 0 := by
    simp only [S123, Finset.mem_insert, Finset.mem_singleton] at hm_mem
    rcases hm_mem with rfl | rfl | rfl <;> decide
  let σ₂ : Equiv.Perm (Fin 4) := (Equiv.swap 1 m).trans π₁
  have hσ₂0 : σ₂ 0 = k := by
    simp only [σ₂, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hm0.symm, hπ₁0]
  have hσ₂1_ge : ∀ j ∈ S123, x (σ₂ j) ≤ x (σ₂ 1) := by
    intro j hj
    have hj0 : j ≠ 0 := by
      simp only [S123, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> decide
    have hswap_mem : Equiv.swap 1 m j ∈ S123 := by
      have hne0 : Equiv.swap 1 m j ≠ 0 := by
        intro h0
        have : j = Equiv.swap 1 m 0 := by
          have := congr_arg (Equiv.swap 1 m) h0
          simpa using this
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) hm0.symm] at this
        exact hj0 this
      have hcases : ∀ u : Fin 4, u ≠ 0 → u ∈ S123 := by
        intro u hu
        fin_cases u
        · exact absurd rfl hu
        · simp [S123]
        · simp [S123]
        · simp [S123]
      exact hcases _ hne0
    simp only [σ₂, Equiv.trans_apply, Equiv.swap_apply_left]
    exact hm_max (Equiv.swap 1 m j) hswap_mem
  -- Step 3: swap positions 2 and 3 if `x (σ₂ 2) < x (σ₂ 3)`.
  by_cases h23 : x (σ₂ 3) ≤ x (σ₂ 2)
  · exact ⟨σ₂, hσ₂0, by rw [hσ₂0]; exact hk _, hσ₂1_ge 2 (by simp [S123]), h23⟩
  · let σ₃ : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans σ₂
    refine ⟨σ₃, ?_, ?_, ?_, ?_⟩
    · simp only [σ₃, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hσ₂0]
    · simp only [σ₃, Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hσ₂0]
      exact hk _
    · simp only [σ₃, Equiv.trans_apply, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact hσ₂1_ge 3 (by simp [S123])
    · simp only [σ₃, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      linarith

/-- Any vector `x : Fin 4 → ℝ` can be sorted in nonincreasing order by some permutation `π`. -/
lemma exists_sort4 (x : Fin 4 → ℝ) :
    ∃ π : Equiv.Perm (Fin 4),
      x (π 1) ≤ x (π 0) ∧ x (π 2) ≤ x (π 1) ∧ x (π 3) ≤ x (π 2) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) x Finset.univ_nonempty
  obtain ⟨π, _, h1, h2, h3⟩ := exists_sort4_with_max x k (fun i => hk i (Finset.mem_univ i))
  exact ⟨π, h1, h2, h3⟩

/-- Nonincreasing 4-element rearrangement inequality via Abel summation:
for `s 0 ≥ s 1 ≥ s 2 ≥ s 3`, `s' 0 ≥ s' 1 ≥ s' 2 ≥ s' 3`, and any `τ : Equiv.Perm (Fin 4)`,
`dot4 s (s' ∘ σ₀) ≤ ∑ i, s i * s' (τ i)`. -/
lemma rearrangement4_le (s s' : Fin 4 → ℝ)
    (hs1 : s 1 ≤ s 0) (hs2 : s 2 ≤ s 1) (hs3 : s 3 ≤ s 2)
    (hs'1 : s' 1 ≤ s' 0) (hs'2 : s' 2 ≤ s' 1) (hs'3 : s' 3 ≤ s' 2)
    (τ : Equiv.Perm (Fin 4)) :
    dot4 s (fun i => s' (sigma0 i)) ≤
      s 0 * s' (τ 0) + s 1 * s' (τ 1) + s 2 * s' (τ 2) + s 3 * s' (τ 3) := by
  have hsum_perm : s' (τ 0) + s' (τ 1) + s' (τ 2) + s' (τ 3) = s' 0 + s' 1 + s' 2 + s' 3 := by
    have h := Equiv.sum_comp τ s'
    simpa [Fin.sum_univ_four] using h
  have hmin : ∀ i : Fin 4, s' 3 ≤ s' i := by
    intro i; match i with | 0 => linarith | 1 => linarith | 2 => linarith | 3 => linarith
  have hmax : ∀ i : Fin 4, s' i ≤ s' 0 := by
    intro i; match i with | 0 => linarith | 1 => linarith | 2 => linarith | 3 => linarith
  have hpair : s' 2 + s' 3 ≤ s' (τ 0) + s' (τ 1) := by
    have hne : τ 0 ≠ τ 1 := fun h => by
      have := τ.injective h; exact absurd this (by decide)
    have hgen : ∀ u v : Fin 4, u ≠ v → s' 2 + s' 3 ≤ s' u + s' v := by
      intro u v huv
      match u, v with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl huv
      | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
        linarith
    exact hgen (τ 0) (τ 1) hne
  have htriple : s' 1 + s' 2 + s' 3 ≤ s' (τ 0) + s' (τ 1) + s' (τ 2) := by
    linarith [hmax (τ 3)]
  have habel :
      (s 0 * s' (τ 0) + s 1 * s' (τ 1) + s 2 * s' (τ 2) + s 3 * s' (τ 3)) -
      dot4 s (fun i => s' (sigma0 i)) =
      (s 0 - s 1) * (s' (τ 0) - s' 3) +
      (s 1 - s 2) * (s' (τ 0) + s' (τ 1) - (s' 2 + s' 3)) +
      (s 2 - s 3) * (s' (τ 0) + s' (τ 1) + s' (τ 2) - (s' 1 + s' 2 + s' 3)) +
      s 3 * ((s' (τ 0) + s' (τ 1) + s' (τ 2) + s' (τ 3)) - (s' 0 + s' 1 + s' 2 + s' 3)) := by
    unfold dot4; simp only [sigma0]; ring
  rw [hsum_perm, sub_self, mul_zero, add_zero] at habel
  have h1 : 0 ≤ (s 0 - s 1) * (s' (τ 0) - s' 3) :=
    mul_nonneg (by linarith) (by linarith [hmin (τ 0)])
  have h2 : 0 ≤ (s 1 - s 2) * (s' (τ 0) + s' (τ 1) - (s' 2 + s' 3)) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (s 2 - s 3) * (s' (τ 0) + s' (τ 1) + s' (τ 2) - (s' 1 + s' 2 + s' 3)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Nonincreasing 3-element rearrangement inequality on indices `{1, 2, 3}` when `τ 0 = 0`:
`dot4 s (s' ∘ σ₁) ≤ ∑ i, s i * s' (τ i)`. -/
lemma rearrangement3_le (s s' : Fin 4 → ℝ)
    (hs2 : s 2 ≤ s 1) (hs3 : s 3 ≤ s 2)
    (hs'2 : s' 2 ≤ s' 1) (hs'3 : s' 3 ≤ s' 2)
    (τ : Equiv.Perm (Fin 4)) (hτ0 : τ 0 = 0) :
    dot4 s (fun i => s' (sigma1 i)) ≤
      s 0 * s' (τ 0) + s 1 * s' (τ 1) + s 2 * s' (τ 2) + s 3 * s' (τ 3) := by
  have hsum_perm : s' (τ 1) + s' (τ 2) + s' (τ 3) = s' 1 + s' 2 + s' 3 := by
    have h := Equiv.sum_comp τ s'
    simp only [Fin.sum_univ_four, hτ0] at h
    linarith
  have hτ_ne0 : ∀ i : Fin 4, i ≠ 0 → τ i ≠ 0 := by
    intro i hi h0
    have : i = 0 := τ.injective (h0.trans hτ0.symm)
    exact hi this
  have hmin : s' 3 ≤ s' (τ 1) := by
    have hgen : ∀ u : Fin 4, u ≠ 0 → s' 3 ≤ s' u := by
      intro u hu
      match u with | 0 => exact absurd rfl hu | 1 => linarith | 2 => linarith | 3 => linarith
    exact hgen (τ 1) (hτ_ne0 1 (by decide))
  have hmax : s' (τ 3) ≤ s' 1 := by
    have hgen : ∀ u : Fin 4, u ≠ 0 → s' u ≤ s' 1 := by
      intro u hu
      match u with | 0 => exact absurd rfl hu | 1 => linarith | 2 => linarith | 3 => linarith
    exact hgen (τ 3) (hτ_ne0 3 (by decide))
  have habel :
      (s 0 * s' (τ 0) + s 1 * s' (τ 1) + s 2 * s' (τ 2) + s 3 * s' (τ 3)) -
      dot4 s (fun i => s' (sigma1 i)) =
      (s 1 - s 2) * (s' (τ 1) - s' 3) +
      (s 2 - s 3) * (s' (τ 1) + s' (τ 2) - (s' 2 + s' 3)) +
      s 3 * ((s' (τ 1) + s' (τ 2) + s' (τ 3)) - (s' 1 + s' 2 + s' 3)) := by
    unfold dot4; simp only [sigma1, hτ0]; ring
  rw [hsum_perm, sub_self, mul_zero, add_zero] at habel
  have h1 : 0 ≤ (s 1 - s 2) * (s' (τ 1) - s' 3) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (s 2 - s 3) * (s' (τ 1) + s' (τ 2) - (s' 2 + s' 3)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Sorted-gap representation `y = (z₁, z₂, z₃, t)` of a point `p ∈ ℝ⁴` via a sorting
permutation `π` of `horiz4 p`. -/
def gapOfPerm (p : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) : Fin 4 → ℝ :=
  ![horiz4 p (π 0) - horiz4 p (π 1),
    horiz4 p (π 1) - horiz4 p (π 2),
    horiz4 p (π 2) - horiz4 p (π 3),
    p 3]

lemma gapOfPerm_3 (p : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    gapOfPerm p π 3 = p 3 := rfl

lemma gapToHoriz_gapOfPerm (p : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    gapToHoriz (gapOfPerm p π) = fun i => horiz4 p (π i) := by
  have hsum : horiz4 p (π 0) + horiz4 p (π 1) + horiz4 p (π 2) + horiz4 p (π 3) = 0 := by
    have h := Equiv.sum_comp π (horiz4 p)
    simp only [Fin.sum_univ_four] at h
    rw [h]
    exact horiz4_sum_zero p
  exact gapToHoriz_of_sorted (fun i => horiz4 p (π i)) hsum (p 3)

lemma quadQ_gapOfPerm (p : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    quadQ (gapOfPerm p π) = normSq4 p := by
  unfold quadQ
  have hsum : horiz4 p (π 0) + horiz4 p (π 1) + horiz4 p (π 2) + horiz4 p (π 3) = 0 := by
    have h := Equiv.sum_comp π (horiz4 p)
    simp only [Fin.sum_univ_four] at h
    rw [h]
    exact horiz4_sum_zero p
  simp only [gapToPolar, LinearMap.coe_mk, AddHom.coe_mk]
  rw [gapToHoriz_gapOfPerm, normSq4_iso4 _ _ hsum]
  have hnorm_perm : normSq4 (fun i => horiz4 p (π i)) = normSq4 (horiz4 p) := by
    have h := Equiv.sum_comp π (fun i => horiz4 p i * horiz4 p i)
    simpa [normSq4, dot4, Fin.sum_univ_four] using h
  rw [hnorm_perm, gapOfPerm_3]
  exact (normSq4_eq_horiz4 p).symm

/-- **Central-label rearrangement bound:** For ANY two points `p, p' ∈ ℝ⁴` and any
sorting permutations `π, π'` of their horizontal coordinates, `distSq4 p p' ≤ f0 y y'`. -/
theorem distSq4_le_f0 (p p' : Fin 4 → ℝ) (π π' : Equiv.Perm (Fin 4))
    (hπ : horiz4 p (π 1) ≤ horiz4 p (π 0) ∧
          horiz4 p (π 2) ≤ horiz4 p (π 1) ∧
          horiz4 p (π 3) ≤ horiz4 p (π 2))
    (hπ' : horiz4 p' (π' 1) ≤ horiz4 p' (π' 0) ∧
           horiz4 p' (π' 2) ≤ horiz4 p' (π' 1) ∧
           horiz4 p' (π' 3) ≤ horiz4 p' (π' 2)) :
    distSq4 p p' ≤ f0 (gapOfPerm p π) (gapOfPerm p' π') := by
  rw [distSq4_eq_horiz4 p p', f0_eq_distSq4, gapToHoriz_gapOfPerm, gapToHoriz_gapOfPerm,
      gapOfPerm_3, gapOfPerm_3]
  rw [distSq4_expand, distSq4_expand]
  have hnorm1 : normSq4 (fun i => horiz4 p (π i)) = normSq4 (horiz4 p) := by
    have h := Equiv.sum_comp π (fun i => horiz4 p i * horiz4 p i)
    simpa [normSq4, dot4, Fin.sum_univ_four] using h
  have hnorm2 : normSq4 (fun i => horiz4 p' (π' (sigma0 i))) = normSq4 (horiz4 p') := by
    have h1 : normSq4 (fun i => horiz4 p' (π' (sigma0 i))) =
        normSq4 (fun i => horiz4 p' (π' i)) := by
      unfold normSq4 dot4; simp only [sigma0]; ring
    rw [h1]
    have h := Equiv.sum_comp π' (fun i => horiz4 p' i * horiz4 p' i)
    simpa [normSq4, dot4, Fin.sum_univ_four] using h
  rw [hnorm1, hnorm2]
  let τ : Equiv.Perm (Fin 4) := π.trans π'.symm
  have hdot : dot4 (horiz4 p) (horiz4 p') =
      horiz4 p (π 0) * horiz4 p' (π' (τ 0)) +
      horiz4 p (π 1) * horiz4 p' (π' (τ 1)) +
      horiz4 p (π 2) * horiz4 p' (π' (τ 2)) +
      horiz4 p (π 3) * horiz4 p' (π' (τ 3)) := by
    have h := Equiv.sum_comp π (fun i => horiz4 p i * horiz4 p' i)
    have hsimp : ∀ i : Fin 4, π' (τ i) = π i := fun i => by
      simp [τ]
    simp only [hsimp]
    simpa [dot4, Fin.sum_univ_four] using h.symm
  have hrearr := rearrangement4_le (fun i => horiz4 p (π i)) (fun i => horiz4 p' (π' i))
    hπ.1 hπ.2.1 hπ.2.2 hπ'.1 hπ'.2.1 hπ'.2.2 τ
  linarith [hdot, hrearr]

/-- **Peripheral-label rearrangement bound:** If `p, p' ∈ ℝ⁴` share a common largest
horizontal coordinate `k` (so `π 0 = k = π' 0`), then `distSq4 p p' ≤ f1 y y'`. -/
theorem distSq4_le_f1 (p p' : Fin 4 → ℝ) (π π' : Equiv.Perm (Fin 4))
    (hmatch : π 0 = π' 0)
    (hπ : horiz4 p (π 1) ≤ horiz4 p (π 0) ∧
          horiz4 p (π 2) ≤ horiz4 p (π 1) ∧
          horiz4 p (π 3) ≤ horiz4 p (π 2))
    (hπ' : horiz4 p' (π' 1) ≤ horiz4 p' (π' 0) ∧
           horiz4 p' (π' 2) ≤ horiz4 p' (π' 1) ∧
           horiz4 p' (π' 3) ≤ horiz4 p' (π' 2)) :
    distSq4 p p' ≤ f1 (gapOfPerm p π) (gapOfPerm p' π') := by
  rw [distSq4_eq_horiz4 p p', f1_eq_distSq4, gapToHoriz_gapOfPerm, gapToHoriz_gapOfPerm,
      gapOfPerm_3, gapOfPerm_3]
  rw [distSq4_expand, distSq4_expand]
  have hnorm1 : normSq4 (fun i => horiz4 p (π i)) = normSq4 (horiz4 p) := by
    have h := Equiv.sum_comp π (fun i => horiz4 p i * horiz4 p i)
    simpa [normSq4, dot4, Fin.sum_univ_four] using h
  have hnorm2 : normSq4 (fun i => horiz4 p' (π' (sigma1 i))) = normSq4 (horiz4 p') := by
    have h1 : normSq4 (fun i => horiz4 p' (π' (sigma1 i))) =
        normSq4 (fun i => horiz4 p' (π' i)) := by
      unfold normSq4 dot4; simp only [sigma1]; ring
    rw [h1]
    have h := Equiv.sum_comp π' (fun i => horiz4 p' i * horiz4 p' i)
    simpa [normSq4, dot4, Fin.sum_univ_four] using h
  rw [hnorm1, hnorm2]
  let τ : Equiv.Perm (Fin 4) := π.trans π'.symm
  have hτ0 : τ 0 = 0 := by
    simp [τ, hmatch]
  have hdot : dot4 (horiz4 p) (horiz4 p') =
      horiz4 p (π 0) * horiz4 p' (π' (τ 0)) +
      horiz4 p (π 1) * horiz4 p' (π' (τ 1)) +
      horiz4 p (π 2) * horiz4 p' (π' (τ 2)) +
      horiz4 p (π 3) * horiz4 p' (π' (τ 3)) := by
    have h := Equiv.sum_comp π (fun i => horiz4 p i * horiz4 p' i)
    have hsimp : ∀ i : Fin 4, π' (τ i) = π i := fun i => by
      simp [τ]
    simp only [hsimp]
    simpa [dot4, Fin.sum_univ_four] using h.symm
  have hrearr := rearrangement3_le (fun i => horiz4 p (π i)) (fun i => horiz4 p' (π' i))
    hπ.2.1 hπ.2.2 hπ'.2.1 hπ'.2.2 τ hτ0
  linarith [hdot, hrearr]

/-! ==========================================================================
    PART 2: Four-Anchors Weight & Deficit Bound (Xiang Lemma 2.2)
    ========================================================================== -/

/-- Sum of pairwise deficits `s₀ = ∑_{i < j ≤ 3} (1 - ‖b_i - b_j‖²)` for 4 anchors. -/
def deficitSum4 (b : Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 - distSq4 (b 0) (b 1)) + (1 - distSq4 (b 0) (b 2)) + (1 - distSq4 (b 0) (b 3)) +
  (1 - distSq4 (b 1) (b 2)) + (1 - distSq4 (b 1) (b 3)) + (1 - distSq4 (b 2) (b 3))

/-- Weighted pairwise deficit sum `∑_{i < j ≤ 3} α_i α_j (1 - ‖b_i - b_j‖²)`. -/
def weightedDeficitSum4 (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) : ℝ :=
  α 0 * α 1 * (1 - distSq4 (b 0) (b 1)) +
  α 0 * α 2 * (1 - distSq4 (b 0) (b 2)) +
  α 0 * α 3 * (1 - distSq4 (b 0) (b 3)) +
  α 1 * α 2 * (1 - distSq4 (b 1) (b 2)) +
  α 1 * α 3 * (1 - distSq4 (b 1) (b 3)) +
  α 2 * α 3 * (1 - distSq4 (b 2) (b 3))

/-- **Four-Anchors Variance Identity:**
If 4 anchors `b₀, b₁, b₂, b₃ ∈ ℝ⁴` lie on the sphere `‖bᵢ‖² = S` with barycentric
weights `∑ αᵢ = 1`, `∑ αᵢ bᵢ = 0`, then for `d = 3/8 - S`:
`d = (1/2) ∑ᵢ (αᵢ - 1/4)² + ∑_{i < j} αᵢ αⱼ (1 - ‖bᵢ - bⱼ‖²)`. -/
theorem four_anchors_variance_identity
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S) :
    3 / 8 - S =
      (1 / 2) * ((α 0 - 1 / 4) ^ 2 + (α 1 - 1 / 4) ^ 2 +
                 (α 2 - 1 / 4) ^ 2 + (α 3 - 1 / 4) ^ 2) +
      weightedDeficitSum4 b α := by
  have hnorm_sum_zero :
      normSq4 (fun c => α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c) = 0 := by
    unfold normSq4 dot4
    dsimp only
    rw [hzero 0, hzero 1, hzero 2, hzero 3]; ring
  have hexpand :
      normSq4 (fun c => α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c) =
      (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 + α 3 ^ 2) * S +
      2 * (α 0 * α 1 * dot4 (b 0) (b 1) + α 0 * α 2 * dot4 (b 0) (b 2) +
           α 0 * α 3 * dot4 (b 0) (b 3) + α 1 * α 2 * dot4 (b 1) (b 2) +
           α 1 * α 3 * dot4 (b 1) (b 3) + α 2 * α 3 * dot4 (b 2) (b 3)) := by
    have h0 := hnorm 0; have h1 := hnorm 1; have h2 := hnorm 2; have h3 := hnorm 3
    unfold normSq4 dot4 at h0 h1 h2 h3 ⊢
    linarith [show
      (α 0 * b 0 0 + α 1 * b 1 0 + α 2 * b 2 0 + α 3 * b 3 0) *
        (α 0 * b 0 0 + α 1 * b 1 0 + α 2 * b 2 0 + α 3 * b 3 0) +
      (α 0 * b 0 1 + α 1 * b 1 1 + α 2 * b 2 1 + α 3 * b 3 1) *
        (α 0 * b 0 1 + α 1 * b 1 1 + α 2 * b 2 1 + α 3 * b 3 1) +
      (α 0 * b 0 2 + α 1 * b 1 2 + α 2 * b 2 2 + α 3 * b 3 2) *
        (α 0 * b 0 2 + α 1 * b 1 2 + α 2 * b 2 2 + α 3 * b 3 2) +
      (α 0 * b 0 3 + α 1 * b 1 3 + α 2 * b 2 3 + α 3 * b 3 3) *
        (α 0 * b 0 3 + α 1 * b 1 3 + α 2 * b 2 3 + α 3 * b 3 3) =
      α 0 ^ 2 * (b 0 0 * b 0 0 + b 0 1 * b 0 1 + b 0 2 * b 0 2 + b 0 3 * b 0 3) +
      α 1 ^ 2 * (b 1 0 * b 1 0 + b 1 1 * b 1 1 + b 1 2 * b 1 2 + b 1 3 * b 1 3) +
      α 2 ^ 2 * (b 2 0 * b 2 0 + b 2 1 * b 2 1 + b 2 2 * b 2 2 + b 2 3 * b 2 3) +
      α 3 ^ 2 * (b 3 0 * b 3 0 + b 3 1 * b 3 1 + b 3 2 * b 3 2 + b 3 3 * b 3 3) +
      2 * (α 0 * α 1 * (b 0 0 * b 1 0 + b 0 1 * b 1 1 + b 0 2 * b 1 2 + b 0 3 * b 1 3) +
           α 0 * α 2 * (b 0 0 * b 2 0 + b 0 1 * b 2 1 + b 0 2 * b 2 2 + b 0 3 * b 2 3) +
           α 0 * α 3 * (b 0 0 * b 3 0 + b 0 1 * b 3 1 + b 0 2 * b 3 2 + b 0 3 * b 3 3) +
           α 1 * α 2 * (b 1 0 * b 2 0 + b 1 1 * b 2 1 + b 1 2 * b 2 2 + b 1 3 * b 2 3) +
           α 1 * α 3 * (b 1 0 * b 3 0 + b 1 1 * b 3 1 + b 1 2 * b 3 2 + b 1 3 * b 3 3) +
           α 2 * α 3 * (b 2 0 * b 3 0 + b 2 1 * b 3 1 + b 2 2 * b 3 2 + b 2 3 * b 3 3)) by ring,
      show α 0 ^ 2 * (b 0 0 * b 0 0 + b 0 1 * b 0 1 + b 0 2 * b 0 2 + b 0 3 * b 0 3) = α 0 ^ 2 * S by rw [h0],
      show α 1 ^ 2 * (b 1 0 * b 1 0 + b 1 1 * b 1 1 + b 1 2 * b 1 2 + b 1 3 * b 1 3) = α 1 ^ 2 * S by rw [h1],
      show α 2 ^ 2 * (b 2 0 * b 2 0 + b 2 1 * b 2 1 + b 2 2 * b 2 2 + b 2 3 * b 2 3) = α 2 ^ 2 * S by rw [h2],
      show α 3 ^ 2 * (b 3 0 * b 3 0 + b 3 1 * b 3 1 + b 3 2 * b 3 2 + b 3 3 * b 3 3) = α 3 ^ 2 * S by rw [h3]]
  have hdot : ∀ i j : Fin 4, 2 * dot4 (b i) (b j) = 2 * S - distSq4 (b i) (b j) := by
    intro i j
    have h := distSq4_expand (b i) (b j)
    rw [hnorm i, hnorm j] at h
    linarith
  have h01 := hdot 0 1; have h02 := hdot 0 2; have h03 := hdot 0 3
  have h12 := hdot 1 2; have h13 := hdot 1 3; have h23 := hdot 2 3
  have hzero_eq : (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 + α 3 ^ 2) * S +
      (α 0 * α 1 * (2 * S - distSq4 (b 0) (b 1)) +
       α 0 * α 2 * (2 * S - distSq4 (b 0) (b 2)) +
       α 0 * α 3 * (2 * S - distSq4 (b 0) (b 3)) +
       α 1 * α 2 * (2 * S - distSq4 (b 1) (b 2)) +
       α 1 * α 3 * (2 * S - distSq4 (b 1) (b 3)) +
       α 2 * α 3 * (2 * S - distSq4 (b 2) (b 3))) = 0 := by
    rw [← h01, ← h02, ← h03, ← h12, ← h13, ← h23]
    linarith [hnorm_sum_zero, hexpand]
  have hsq1 : (α 0 + α 1 + α 2 + α 3) ^ 2 = 1 := by rw [hsum]; ring
  unfold weightedDeficitSum4
  have hid :
      (3 / 8 - S) -
      ((1 / 2) * ((α 0 - 1 / 4) ^ 2 + (α 1 - 1 / 4) ^ 2 +
                  (α 2 - 1 / 4) ^ 2 + (α 3 - 1 / 4) ^ 2) +
       (α 0 * α 1 * (1 - distSq4 (b 0) (b 1)) +
        α 0 * α 2 * (1 - distSq4 (b 0) (b 2)) +
        α 0 * α 3 * (1 - distSq4 (b 0) (b 3)) +
        α 1 * α 2 * (1 - distSq4 (b 1) (b 2)) +
        α 1 * α 3 * (1 - distSq4 (b 1) (b 3)) +
        α 2 * α 3 * (1 - distSq4 (b 2) (b 3)))) =
      -((α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 + α 3 ^ 2) * S +
        (α 0 * α 1 * (2 * S - distSq4 (b 0) (b 1)) +
         α 0 * α 2 * (2 * S - distSq4 (b 0) (b 2)) +
         α 0 * α 3 * (2 * S - distSq4 (b 0) (b 3)) +
         α 1 * α 2 * (2 * S - distSq4 (b 1) (b 2)) +
         α 1 * α 3 * (2 * S - distSq4 (b 1) (b 3)) +
         α 2 * α 3 * (2 * S - distSq4 (b 2) (b 3)))) +
      (S - 1 / 2) * ((α 0 + α 1 + α 2 + α 3) ^ 2 - 1) +
      (1 / 4) * ((α 0 + α 1 + α 2 + α 3) - 1) := by ring
  rw [hzero_eq, hsq1, hsum] at hid
  linarith

/-- Nonnegativity of the deficit `d = 3/8 - S ≥ 0` (Jung's bound in 3D for 4 anchors). -/
theorem four_anchors_deficit_nonneg
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hα : ∀ i : Fin 4, 0 ≤ α i)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j : Fin 4, distSq4 (b i) (b j) ≤ 1) :
    0 ≤ 3 / 8 - S := by
  rw [four_anchors_variance_identity b α S hsum hzero hnorm]
  unfold weightedDeficitSum4
  have hnn : ∀ i j : Fin 4, 0 ≤ α i * α j * (1 - distSq4 (b i) (b j)) := fun i j =>
    mul_nonneg (mul_nonneg (hα i) (hα j)) (sub_nonneg.mpr (hdiam i j))
  linarith [sq_nonneg (α 0 - 1 / 4), sq_nonneg (α 1 - 1 / 4),
            sq_nonneg (α 2 - 1 / 4), sq_nonneg (α 3 - 1 / 4),
            hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 2, hnn 1 3, hnn 2 3]

/-- Upper bound on each barycentric weight: `αᵢ ≤ 1 - 2 S`. -/
theorem four_anchors_weight_upper
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hα : ∀ i : Fin 4, 0 ≤ α i)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j : Fin 4, distSq4 (b i) (b j) ≤ 1)
    (i : Fin 4) :
    α i ≤ 1 - 2 * S := by
  have hrow : dot4 (b i) (fun c => α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c) = 0 := by
    unfold dot4; dsimp only; rw [hzero 0, hzero 1, hzero 2, hzero 3]; ring
  have hexp :
      2 * dot4 (b i) (fun c => α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c) =
      α 0 * (2 * dot4 (b i) (b 0)) + α 1 * (2 * dot4 (b i) (b 1)) +
      α 2 * (2 * dot4 (b i) (b 2)) + α 3 * (2 * dot4 (b i) (b 3)) := by
    unfold dot4; dsimp only; ring
  have hdot : ∀ j : Fin 4, 2 * dot4 (b i) (b j) = 2 * S - distSq4 (b i) (b j) := by
    intro j
    have h := distSq4_expand (b i) (b j)
    rw [hnorm i, hnorm j] at h
    linarith
  have hd0 : distSq4 (b i) (b i) = 0 := by unfold distSq4; ring
  have hle : ∀ j : Fin 4, j ≠ i → α j * (2 * S - 1) ≤ α j * (2 * S - distSq4 (b i) (b j)) := by
    intro j _
    exact mul_le_mul_of_nonneg_left (by linarith [hdiam i j]) (hα j)
  have hsum_mul : (α 0 + α 1 + α 2 + α 3) * (2 * S) = 2 * S := by rw [hsum]; ring
  rw [hdot 0, hdot 1, hdot 2, hdot 3] at hexp
  match i with
  | 0 =>
    rw [hd0] at hexp
    have h0 : α 0 * (2 * S - 0) + α 1 * (2 * S - 1) + α 2 * (2 * S - 1) + α 3 * (2 * S - 1) ≤ 0 := by
      linarith [hrow, hexp, hle 1 (by decide), hle 2 (by decide), hle 3 (by decide)]
    linarith [h0, hsum, hsum_mul]
  | 1 =>
    rw [hd0] at hexp
    have h1 : α 0 * (2 * S - 1) + α 1 * (2 * S - 0) + α 2 * (2 * S - 1) + α 3 * (2 * S - 1) ≤ 0 := by
      linarith [hrow, hexp, hle 0 (by decide), hle 2 (by decide), hle 3 (by decide)]
    linarith [h1, hsum, hsum_mul]
  | 2 =>
    rw [hd0] at hexp
    have h2 : α 0 * (2 * S - 1) + α 1 * (2 * S - 1) + α 2 * (2 * S - 0) + α 3 * (2 * S - 1) ≤ 0 := by
      linarith [hrow, hexp, hle 0 (by decide), hle 1 (by decide), hle 3 (by decide)]
    linarith [h2, hsum, hsum_mul]
  | 3 =>
    rw [hd0] at hexp
    have h3 : α 0 * (2 * S - 1) + α 1 * (2 * S - 1) + α 2 * (2 * S - 1) + α 3 * (2 * S - 0) ≤ 0 := by
      linarith [hrow, hexp, hle 0 (by decide), hle 1 (by decide), hle 2 (by decide)]
    linarith [h3, hsum, hsum_mul]

/-- Lower bound on each barycentric weight: `6 S - 2 ≤ αᵢ`. -/
theorem four_anchors_weight_lower
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hα : ∀ i : Fin 4, 0 ≤ α i)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j : Fin 4, distSq4 (b i) (b j) ≤ 1)
    (i : Fin 4) :
    6 * S - 2 ≤ α i := by
  have hu := four_anchors_weight_upper b α S hα hsum hzero hnorm hdiam
  match i with
  | 0 | 1 | 2 | 3 => linarith [hu 0, hu 1, hu 2, hu 3, hsum]

/-- **Sharp Deficit Bound (Xiang Lemma 2.2):**
If `s₀ = ∑_{i < j} (1 - ‖bᵢ - bⱼ‖²) ≤ 1` and `d = 3/8 - S < 1/8` (i.e. `1 - 8 d > 0`),
then `s₀ ≤ 16 d / (1 - 8 d)`. -/
theorem four_anchors_s0_bound
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hα : ∀ i : Fin 4, 0 ≤ α i)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j : Fin 4, distSq4 (b i) (b j) ≤ 1)
    (hs0_le : deficitSum4 b ≤ 1)
    (hd_lt : 0 < 1 - 8 * (3 / 8 - S)) :
    deficitSum4 b ≤ 16 * (3 / 8 - S) / (1 - 8 * (3 / 8 - S)) := by
  set d : ℝ := 3 / 8 - S
  set s0 : ℝ := deficitSum4 b
  -- Sort α in nonincreasing order: e ≥ c ≥ w ≥ a ≥ 0 (so a, w are the two smallest).
  obtain ⟨π, h1, h2, h3⟩ := exists_sort4 α
  let e := α (π 0)
  let c := α (π 1)
  let w := α (π 2)
  let a := α (π 3)
  have hsum_sorted : e + c + w + a = 1 := by
    have h := Equiv.sum_comp π α
    simp only [Fin.sum_univ_four] at h
    linarith
  have hvar_sorted :
      (α 0 - 1 / 4) ^ 2 + (α 1 - 1 / 4) ^ 2 + (α 2 - 1 / 4) ^ 2 + (α 3 - 1 / 4) ^ 2 =
      (e - 1 / 4) ^ 2 + (c - 1 / 4) ^ 2 + (w - 1 / 4) ^ 2 + (a - 1 / 4) ^ 2 := by
    have h := Equiv.sum_comp π (fun i => (α i - 1 / 4) ^ 2)
    simpa [Fin.sum_univ_four, e, c, w, a] using h.symm
  -- Every pair product αᵢ αⱼ (i ≠ j) is at least a * w.
  have hpair_ge : ∀ i j : Fin 4, i ≠ j → a * w ≤ α i * α j := by
    intro i j hij
    have hgen : ∀ u v : Fin 4, u ≠ v → a * w ≤ α (π u) * α (π v) := by
      intro u v huv
      have ha0 : 0 ≤ a := hα (π 3)
      have hw0 : 0 ≤ w := hα (π 2)
      have hc0 : 0 ≤ c := hα (π 1)
      have he0 : 0 ≤ e := hα (π 0)
      have h1' : c ≤ e := h1
      have h2' : w ≤ c := h2
      have h3' : a ≤ w := h3
      match u, v with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl huv
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 0, 3 | 3, 0
      | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => nlinarith
    have hij' : π.symm i ≠ π.symm j := fun h => hij (by simpa using congr_arg π h)
    have h := hgen (π.symm i) (π.symm j) hij'
    simpa using h
  have hwdef_ge : a * w * s0 ≤ weightedDeficitSum4 b α := by
    unfold s0 deficitSum4 weightedDeficitSum4
    have hmul : ∀ i j : Fin 4, i ≠ j →
        a * w * (1 - distSq4 (b i) (b j)) ≤ α i * α j * (1 - distSq4 (b i) (b j)) :=
      fun i j hij => mul_le_mul_of_nonneg_right (hpair_ge i j hij) (sub_nonneg.mpr (hdiam i j))
    linarith [hmul 0 1 (by decide), hmul 0 2 (by decide), hmul 0 3 (by decide),
              hmul 1 2 (by decide), hmul 1 3 (by decide), hmul 2 3 (by decide)]
  -- Write the two smallest weights as a = 1/4 - z - v, w = 1/4 - z + v.
  let z : ℝ := 1 / 4 - (a + w) / 2
  let v : ℝ := (w - a) / 2
  have hvar_lb : 2 * z ^ 2 + v ^ 2 ≤
      (1 / 2) * ((e - 1 / 4) ^ 2 + (c - 1 / 4) ^ 2 + (w - 1 / 4) ^ 2 + (a - 1 / 4) ^ 2) := by
    have hdiff :
        (1 / 2) * ((e - 1 / 4) ^ 2 + (c - 1 / 4) ^ 2 + (w - 1 / 4) ^ 2 + (a - 1 / 4) ^ 2) -
        (2 * z ^ 2 + v ^ 2) = (e - c) ^ 2 / 4 := by
      dsimp only [z, v]
      rw [show e = 1 - a - w - c by linarith]
      ring
    linarith [sq_nonneg (e - c)]
  have haw : a * w = (1 / 4 - z) ^ 2 - v ^ 2 := by
    dsimp only [z, v]; ring
  have hd_ge : 2 * z ^ 2 + s0 * (1 / 4 - z) ^ 2 + (1 - s0) * v ^ 2 ≤ d := by
    have hid : d = (1 / 2) * ((e - 1 / 4) ^ 2 + (c - 1 / 4) ^ 2 + (w - 1 / 4) ^ 2 + (a - 1 / 4) ^ 2) +
        weightedDeficitSum4 b α := by
      have h := four_anchors_variance_identity b α S hsum hzero hnorm
      rw [hvar_sorted] at h
      exact h
    have hmul_eq : a * w * s0 = s0 * (1 / 4 - z) ^ 2 - s0 * v ^ 2 := by rw [haw]; ring
    linarith [hid, hvar_lb, hwdef_ge, hmul_eq]
  have hs0_nn : 0 ≤ s0 := by
    unfold s0 deficitSum4
    linarith [hdiam 0 1, hdiam 0 2, hdiam 0 3, hdiam 1 2, hdiam 1 3, hdiam 2 3]
  have hv_nn : 0 ≤ (1 - s0) * v ^ 2 := mul_nonneg (by linarith) (sq_nonneg v)
  have hquad : 0 ≤ 8 * (2 + s0) * (2 * z ^ 2 + s0 * (1 / 4 - z) ^ 2) - s0 := by
    have hid : 8 * (2 + s0) * (2 * z ^ 2 + s0 * (1 / 4 - z) ^ 2) - s0 =
        (1 / 2) * (4 * (2 + s0) * z - s0) ^ 2 := by ring
    rw [hid]
    positivity
  have hmain : s0 ≤ (16 + 8 * s0) * d := by
    have h2 : 2 * z ^ 2 + s0 * (1 / 4 - z) ^ 2 ≤ d := by linarith only [hd_ge, hv_nn]
    have hpos : 0 ≤ 8 * (2 + s0) := by linarith only [hs0_nn]
    have hmul := mul_le_mul_of_nonneg_left h2 hpos
    calc s0 ≤ 8 * (2 + s0) * (2 * z ^ 2 + s0 * (1 / 4 - z) ^ 2) := sub_nonneg.mp hquad
      _ ≤ 8 * (2 + s0) * d := hmul
      _ = (16 + 8 * s0) * d := by ring
  rw [le_div_iff₀ hd_lt]
  have hmain' : s0 ≤ 16 * d + 8 * s0 * d := by
    calc s0 ≤ (16 + 8 * s0) * d := hmain
      _ = 16 * d + 8 * s0 * d := by ring
  calc s0 * (1 - 8 * d) = s0 - 8 * s0 * d := by ring
    _ ≤ 16 * d := by linarith only [hmain']

/-- For `S ≥ 36/100` (in particular `S ≥ 3641/10000`), `s₀ < 1` automatically follows from
the variance identity and weight lower bound `αᵢ ≥ 6 S - 2`. -/
theorem four_anchors_s0_lt_one_of_S_ge
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hα : ∀ i : Fin 4, 0 ≤ α i)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j : Fin 4, distSq4 (b i) (b j) ≤ 1)
    (hS : 36 / 100 ≤ S) :
    deficitSum4 b < 1 := by
  have hlo := four_anchors_weight_lower b α S hα hsum hzero hnorm hdiam
  have hm_pos : 0 < 6 * S - 2 := by linarith
  have hpair : ∀ i j : Fin 4, (6 * S - 2) ^ 2 ≤ α i * α j := fun i j => by
    nlinarith [hlo i, hlo j]
  have hwdef : (6 * S - 2) ^ 2 * deficitSum4 b ≤ weightedDeficitSum4 b α := by
    unfold deficitSum4 weightedDeficitSum4
    have hmul : ∀ i j : Fin 4,
        (6 * S - 2) ^ 2 * (1 - distSq4 (b i) (b j)) ≤
        α i * α j * (1 - distSq4 (b i) (b j)) :=
      fun i j => mul_le_mul_of_nonneg_right (hpair i j) (sub_nonneg.mpr (hdiam i j))
    linarith [hmul 0 1, hmul 0 2, hmul 0 3, hmul 1 2, hmul 1 3, hmul 2 3]
  have hid := four_anchors_variance_identity b α S hsum hzero hnorm
  have hvar_nn : 0 ≤ (1 / 2) * ((α 0 - 1 / 4) ^ 2 + (α 1 - 1 / 4) ^ 2 +
      (α 2 - 1 / 4) ^ 2 + (α 3 - 1 / 4) ^ 2) := by
    linarith [sq_nonneg (α 0 - 1 / 4), sq_nonneg (α 1 - 1 / 4),
              sq_nonneg (α 2 - 1 / 4), sq_nonneg (α 3 - 1 / 4)]
  have hle : (6 * S - 2) ^ 2 * deficitSum4 b ≤ 3 / 8 - S := by linarith
  have hgap : 3 / 8 - S < (6 * S - 2) ^ 2 := by
    nlinarith [sq_nonneg (S - 36 / 100)]
  nlinarith

/-- Combined four-anchors deficit corollary for `S ≥ 36/100` (covering `S ≥ 0.3641`):
`0 ≤ d` and `s₀ ≤ 16 d / (1 - 8 d)`. -/
theorem four_anchors_deficit_bounds_of_S_ge
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hα : ∀ i : Fin 4, 0 ≤ α i)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j : Fin 4, distSq4 (b i) (b j) ≤ 1)
    (hS : 36 / 100 ≤ S) :
    0 ≤ 3 / 8 - S ∧ deficitSum4 b ≤ 16 * (3 / 8 - S) / (1 - 8 * (3 / 8 - S)) :=
  ⟨four_anchors_deficit_nonneg b α S hα hsum hzero hnorm hdiam,
   four_anchors_s0_bound b α S hα hsum hzero hnorm hdiam
     (le_of_lt (four_anchors_s0_lt_one_of_S_ge b α S hα hsum hzero hnorm hdiam hS))
     (by linarith)⟩

/-! ==========================================================================
    PART 3: Tangent-Halfspace Polytope Diameter Certification → `HasBorsuk5Cover`
    ========================================================================== -/

/-- **Tangent-Halfspace Soundness for `quadQ` (Xiang eq. 4.2):**
Any quadratic constraint `quadQ y + dot4 p y + c ≤ 0` implies, at any tangency
point `v ∈ ℝ⁴`, the linear halfspace inequality
`dot4 (halfB0 v + p) y ≤ quadQ v - c`. -/
theorem tangent_halfspace_sound_quadQ (p v y : Fin 4 → ℝ) (c : ℝ)
    (hq : quadQ y + dot4 p y + c ≤ 0) :
    dot4 (halfB0 v + p) y ≤ quadQ v - c := by
  have ht := tangent_halfspace_sound gapToPolar p v y c hq
  rw [two_dot4_gapToPolar_eq] at ht
  rw [dot4_add_left]
  unfold quadQ
  linarith

/-- Score function `θ₁ z₁ + θ₂ z₂ + θ₃ z₃ + θ₄` defining the central/peripheral split (4.1). -/
def scoreVal (θ y : Fin 4 → ℝ) : ℝ :=
  θ 0 * y 0 + θ 1 * y 1 + θ 2 * y 2 + θ 3

/-- The 5-part cover induced by score vector `θ`:
- index `4`: central region (`t ≥ scoreVal θ y`),
- index `k < 4`: peripheral region (`t ≤ scoreVal θ y` and `k` maximizes `horiz4 p`). -/
def polarPart (θ : Fin 4 → ℝ) (K : Set (Fin 4 → ℝ)) (i : Fin 5) : Set (Fin 4 → ℝ) :=
  if h : i.val = 4 then
    { p ∈ K | ∃ π : Equiv.Perm (Fin 4),
        horiz4 p (π 1) ≤ horiz4 p (π 0) ∧
        horiz4 p (π 2) ≤ horiz4 p (π 1) ∧
        horiz4 p (π 3) ≤ horiz4 p (π 2) ∧
        scoreVal θ (gapOfPerm p π) ≤ p 3 }
  else
    { p ∈ K | ∃ π : Equiv.Perm (Fin 4),
        π 0 = ⟨i.val, by omega⟩ ∧
        horiz4 p (π 1) ≤ horiz4 p (π 0) ∧
        horiz4 p (π 2) ≤ horiz4 p (π 1) ∧
        horiz4 p (π 3) ≤ horiz4 p (π 2) ∧
        p 3 ≤ scoreVal θ (gapOfPerm p π) }

/-- The 5 parts `polarPart θ K` cover `K`. -/
lemma polarPart_covers (θ : Fin 4 → ℝ) (K : Set (Fin 4 → ℝ)) :
    ∀ p ∈ K, ∃ i : Fin 5, p ∈ polarPart θ K i := by
  intro p hp
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (horiz4 p) Finset.univ_nonempty
  obtain ⟨π, hπ0, h1, h2, h3⟩ :=
    exists_sort4_with_max (horiz4 p) k (fun i => hk i (Finset.mem_univ i))
  by_cases hscore : scoreVal θ (gapOfPerm p π) ≤ p 3
  · refine ⟨⟨4, by decide⟩, ?_⟩
    simp only [polarPart, dite_true]
    exact ⟨hp, π, h1, h2, h3, hscore⟩
  · refine ⟨⟨k.val, by omega⟩, ?_⟩
    have hne4 : k.val ≠ 4 := by omega
    simp only [polarPart, hne4, dite_false]
    exact ⟨hp, π, by simpa using hπ0, h1, h2, h3, le_of_not_ge hscore⟩

/-- **Polytope-Certification Master Theorem for `HasBorsuk5Cover`:**
Given a set `K ⊆ ℝ⁴`, score vector `θ`, and two halfspace polytopes
`P₀ = HalfspacePolytope a₀ b₀` (central) and `P₁ = HalfspacePolytope a₁ b₁` (peripheral)
containing the sorted-gap images of central and peripheral points of `K` respectively:

If `V₀` and `V₁` are nonempty, pointed, edge-complete vertex lists for `P₀` and `P₁`
satisfying `f0 v w ≤ M₀ < 1` on `V₀ × V₀` and `f1 v w ≤ M₁ < 1` on `V₁ × V₁`,
then `HasBorsuk5Cover K` holds! -/
theorem hasBorsuk5Cover_of_polytope_certs {m₀ m₁ : ℕ}
    (K : Set (Fin 4 → ℝ)) (θ : Fin 4 → ℝ)
    (a₀ : Fin m₀ → Fin 4 → ℝ) (b₀ : Fin m₀ → ℝ)
    (a₁ : Fin m₁ → Fin 4 → ℝ) (b₁ : Fin m₁ → ℝ)
    (V₀ V₁ : Finset (Fin 4 → ℝ))
    (hV₀_ne : V₀.Nonempty) (hV₁_ne : V₁.Nonempty)
    (M₀ M₁ : ℝ) (hM₀ : M₀ < 1) (hM₁ : M₁ < 1)
    -- Every sorted-gap vector of a central point of K lies in P₀
    (hK₀ : ∀ p ∈ K, ∀ π : Equiv.Perm (Fin 4),
      horiz4 p (π 1) ≤ horiz4 p (π 0) →
      horiz4 p (π 2) ≤ horiz4 p (π 1) →
      horiz4 p (π 3) ≤ horiz4 p (π 2) →
      scoreVal θ (gapOfPerm p π) ≤ p 3 →
      gapOfPerm p π ∈ HalfspacePolytope a₀ b₀)
    -- Every sorted-gap vector of a peripheral point of K lies in P₁
    (hK₁ : ∀ p ∈ K, ∀ π : Equiv.Perm (Fin 4),
      horiz4 p (π 1) ≤ horiz4 p (π 0) →
      horiz4 p (π 2) ≤ horiz4 p (π 1) →
      horiz4 p (π 3) ≤ horiz4 p (π 2) →
      p 3 ≤ scoreVal θ (gapOfPerm p π) →
      gapOfPerm p π ∈ HalfspacePolytope a₁ b₁)
    -- Vertex-list completeness hypotheses for P₀
    (hPointed₀ : ∀ v ∈ V₀, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m₀, dot4 (a₀ i) v = b₀ i → dot4 (a₀ i) d = 0) → d = 0)
    (hEdges₀ : ∀ v ∈ V₀, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a₀ b₀ v d → ∃ w ∈ V₀, ∃ t : ℝ, 0 < t ∧ w = v + t • d)
    -- Vertex-list completeness hypotheses for P₁
    (hPointed₁ : ∀ v ∈ V₁, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m₁, dot4 (a₁ i) v = b₁ i → dot4 (a₁ i) d = 0) → d = 0)
    (hEdges₁ : ∀ v ∈ V₁, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a₁ b₁ v d → ∃ w ∈ V₁, ∃ t : ℝ, 0 < t ∧ w = v + t • d)
    -- Finite vertex-pair diameter checks
    (hV₀ : ∀ v ∈ V₀, ∀ w ∈ V₀, f0 v w ≤ M₀)
    (hV₁ : ∀ v ∈ V₁, ∀ w ∈ V₁, f1 v w ≤ M₁) :
    HasBorsuk5Cover K := by
  refine ⟨max M₀ M₁, polarPart θ K, max_lt hM₀ hM₁, polarPart_covers θ K, ?_⟩
  intro k p hp p' hp'
  by_cases hk : k.val = 4
  · -- Central part k = 4
    simp only [polarPart, hk, dite_true] at hp hp'
    rcases hp with ⟨hpK, π, h1, h2, h3, hsc⟩
    rcases hp' with ⟨hp'K, π', h1', h2', h3', hsc'⟩
    have hy := hK₀ p hpK π h1 h2 h3 hsc
    have hy' := hK₀ p' hp'K π' h1' h2' h3' hsc'
    have hf0 := convex_quad_le_on_polytope_of_edges a₀ b₀ gapToPolar gapToPolarRev0
      V₀ hV₀_ne M₀ hPointed₀ hEdges₀ hV₀ hy hy'
    have hdist := distSq4_le_f0 p p' π π' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact le_trans (le_trans hdist hf0) (le_max_left M₀ M₁)
  · -- Peripheral part k ∈ {0, 1, 2, 3}
    simp only [polarPart, hk, dite_false] at hp hp'
    rcases hp with ⟨hpK, π, hπ0, h1, h2, h3, hsc⟩
    rcases hp' with ⟨hp'K, π', hπ'0, h1', h2', h3', hsc'⟩
    have hy := hK₁ p hpK π h1 h2 h3 hsc
    have hy' := hK₁ p' hp'K π' h1' h2' h3' hsc'
    have hf1 := convex_quad_le_on_polytope_of_edges a₁ b₁ gapToPolar gapToPolarRev1
      V₁ hV₁_ne M₁ hPointed₁ hEdges₁ hV₁ hy hy'
    have hdist := distSq4_le_f1 p p' π π' (by rw [hπ0, hπ'0]) ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    exact le_trans (le_trans hdist hf1) (le_max_right M₀ M₁)

/-- A single linear halfspace valid on the central (`isCentral = true`) or peripheral
(`isCentral = false`) region, justified either by the initial box bounds, the score
plane (4.1), or a tangent cut to one of the 3 contact inequalities (3.3). -/
inductive ValidCut (C : Fin 3 → Fin 3 → ℝ) (rhs t_lo t_hi : ℝ) (θ : Fin 4 → ℝ) (isCentral : Bool) :
    (Fin 4 → ℝ) → ℝ → Prop where
  | z_nonneg (j : Fin 3) :
      ValidCut C rhs t_lo t_hi θ isCentral (fun i => if i.val = j.val then -1 else 0) 0
  | z_le_one (j : Fin 3) :
      ValidCut C rhs t_lo t_hi θ isCentral (fun i => if i.val = j.val then 1 else 0) 1
  | t_ge :
      ValidCut C rhs t_lo t_hi θ isCentral ![0, 0, 0, -1] (-t_lo)
  | t_le :
      ValidCut C rhs t_lo t_hi θ isCentral ![0, 0, 0, 1] t_hi
  | score_central (h : isCentral = true) :
      ValidCut C rhs t_lo t_hi θ isCentral ![θ 0, θ 1, θ 2, -1] (-θ 3)
  | score_periph (h : isCentral = false) :
      ValidCut C rhs t_lo t_hi θ isCentral ![-θ 0, -θ 1, -θ 2, 1] (θ 3)
  | contact_tangent (k : Fin 3) (v : Fin 4 → ℝ) :
      ValidCut C rhs t_lo t_hi θ isCentral
        (halfB0 v + ![C k 0, C k 1, C k 2, 0]) (quadQ v + rhs)

/-- Soundness of every `ValidCut` for any sorted-gap vector `y` satisfying the box bounds,
the 3 contact inequalities (3.3), and the appropriate side of the score plane (4.1). -/
lemma validCut_sound {C : Fin 3 → Fin 3 → ℝ} {rhs t_lo t_hi : ℝ} {θ : Fin 4 → ℝ}
    {isCentral : Bool} {a : Fin 4 → ℝ} {b : ℝ}
    (hcut : ValidCut C rhs t_lo t_hi θ isCentral a b)
    {y : Fin 4 → ℝ}
    (hz0 : 0 ≤ y 0) (hz1 : 0 ≤ y 1) (hz2 : 0 ≤ y 2)
    (hz0' : y 0 ≤ 1) (hz1' : y 1 ≤ 1) (hz2' : y 2 ≤ 1)
    (ht_lo : t_lo ≤ y 3) (ht_hi : y 3 ≤ t_hi)
    (hscore : if isCentral then scoreVal θ y ≤ y 3 else y 3 ≤ scoreVal θ y)
    (hcontact : ∀ k : Fin 3,
      quadQ y + C k 0 * y 0 + C k 1 * y 1 + C k 2 * y 2 ≤ rhs) :
    dot4 a y ≤ b := by
  cases hcut with
  | z_nonneg j =>
    fin_cases j <;> simp [dot4] <;> linarith
  | z_le_one j =>
    fin_cases j <;> simp [dot4] <;> linarith
  | t_ge =>
    simp [dot4]; linarith
  | t_le =>
    simp [dot4]; linarith
  | score_central h =>
    subst h
    simp only [ite_true, scoreVal] at hscore
    simp [dot4]; linarith
  | score_periph h =>
    subst h
    simp only [Bool.false_eq_true, ite_false, scoreVal] at hscore
    simp [dot4]; linarith
  | contact_tangent k v =>
    have hq : quadQ y + dot4 ![C k 0, C k 1, C k 2, 0] y + (-rhs) ≤ 0 := by
      simp [dot4]
      linarith [hcontact k]
    have ht := tangent_halfspace_sound_quadQ ![C k 0, C k 1, C k 2, 0] v y (-rhs) hq
    linarith

/-- **Four-Anchors Tangent-Halfspace Certification Theorem:**
Given the 3 contact inequalities (3.3) with coefficients `C : Fin 3 → Fin 3 → ℝ` and
right-hand side `rhs` (e.g. `1 - S`), box bounds `y_j ≤ 1` and `t_lo ≤ t ≤ t_hi`,
and score plane `θ`, any pair of tangent-halfspace polytopes `(a₀, b₀)` and `(a₁, b₁)`
whose rows are `ValidCut`s and whose pointed, edge-complete vertex lists `V₀, V₁`
satisfy `f0 ≤ M₀ < 1` and `f1 ≤ M₁ < 1` immediately proves `HasBorsuk5Cover K`. -/
theorem hasBorsuk5Cover_of_four_anchors_cert {m₀ m₁ : ℕ}
    (K : Set (Fin 4 → ℝ)) (C : Fin 3 → Fin 3 → ℝ) (rhs t_lo t_hi : ℝ) (θ : Fin 4 → ℝ)
    -- Every point of K satisfies the box bounds and the 3 contact inequalities (3.3)
    (hK_box : ∀ p ∈ K, ∀ π : Equiv.Perm (Fin 4),
      horiz4 p (π 1) ≤ horiz4 p (π 0) →
      horiz4 p (π 2) ≤ horiz4 p (π 1) →
      horiz4 p (π 3) ≤ horiz4 p (π 2) →
      gapOfPerm p π 0 ≤ 1 ∧ gapOfPerm p π 1 ≤ 1 ∧ gapOfPerm p π 2 ≤ 1 ∧
      t_lo ≤ p 3 ∧ p 3 ≤ t_hi)
    (hK_contact : ∀ p ∈ K, ∀ π : Equiv.Perm (Fin 4),
      horiz4 p (π 1) ≤ horiz4 p (π 0) →
      horiz4 p (π 2) ≤ horiz4 p (π 1) →
      horiz4 p (π 3) ≤ horiz4 p (π 2) →
      ∀ k : Fin 3,
        quadQ (gapOfPerm p π) +
        C k 0 * gapOfPerm p π 0 + C k 1 * gapOfPerm p π 1 + C k 2 * gapOfPerm p π 2 ≤ rhs)
    -- Polytope rows justified by ValidCut
    (a₀ : Fin m₀ → Fin 4 → ℝ) (b₀ : Fin m₀ → ℝ)
    (ha₀ : ∀ i : Fin m₀, ValidCut C rhs t_lo t_hi θ true (a₀ i) (b₀ i))
    (a₁ : Fin m₁ → Fin 4 → ℝ) (b₁ : Fin m₁ → ℝ)
    (ha₁ : ∀ i : Fin m₁, ValidCut C rhs t_lo t_hi θ false (a₁ i) (b₁ i))
    -- Edge-complete vertex lists with max f_i < 1
    (V₀ V₁ : Finset (Fin 4 → ℝ))
    (hV₀_ne : V₀.Nonempty) (hV₁_ne : V₁.Nonempty)
    (M₀ M₁ : ℝ) (hM₀ : M₀ < 1) (hM₁ : M₁ < 1)
    (hPointed₀ : ∀ v ∈ V₀, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m₀, dot4 (a₀ i) v = b₀ i → dot4 (a₀ i) d = 0) → d = 0)
    (hEdges₀ : ∀ v ∈ V₀, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a₀ b₀ v d → ∃ w ∈ V₀, ∃ t : ℝ, 0 < t ∧ w = v + t • d)
    (hPointed₁ : ∀ v ∈ V₁, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m₁, dot4 (a₁ i) v = b₁ i → dot4 (a₁ i) d = 0) → d = 0)
    (hEdges₁ : ∀ v ∈ V₁, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a₁ b₁ v d → ∃ w ∈ V₁, ∃ t : ℝ, 0 < t ∧ w = v + t • d)
    (hV₀ : ∀ v ∈ V₀, ∀ w ∈ V₀, f0 v w ≤ M₀)
    (hV₁ : ∀ v ∈ V₁, ∀ w ∈ V₁, f1 v w ≤ M₁) :
    HasBorsuk5Cover K := by
  refine hasBorsuk5Cover_of_polytope_certs K θ a₀ b₀ a₁ b₁ V₀ V₁ hV₀_ne hV₁_ne M₀ M₁ hM₀ hM₁
    ?_ ?_ hPointed₀ hEdges₀ hPointed₁ hEdges₁ hV₀ hV₁
  · intro p hp π h1 h2 h3 hsc i
    obtain ⟨hz0', hz1', hz2', ht_lo, ht_hi⟩ := hK_box p hp π h1 h2 h3
    have hz0 : 0 ≤ gapOfPerm p π 0 := by simp [gapOfPerm]; linarith
    have hz1 : 0 ≤ gapOfPerm p π 1 := by simp [gapOfPerm]; linarith
    have hz2 : 0 ≤ gapOfPerm p π 2 := by simp [gapOfPerm]; linarith
    have ht : gapOfPerm p π 3 = p 3 := by simp [gapOfPerm]
    exact validCut_sound (ha₀ i) hz0 hz1 hz2 hz0' hz1' hz2'
      (by rwa [ht]) (by rwa [ht]) (by simpa [ht] using hsc) (hK_contact p hp π h1 h2 h3)
  · intro p hp π h1 h2 h3 hsc i
    obtain ⟨hz0', hz1', hz2', ht_lo, ht_hi⟩ := hK_box p hp π h1 h2 h3
    have hz0 : 0 ≤ gapOfPerm p π 0 := by simp [gapOfPerm]; linarith
    have hz1 : 0 ≤ gapOfPerm p π 1 := by simp [gapOfPerm]; linarith
    have hz2 : 0 ≤ gapOfPerm p π 2 := by simp [gapOfPerm]; linarith
    have ht : gapOfPerm p π 3 = p 3 := by simp [gapOfPerm]
    exact validCut_sound (ha₁ i) hz0 hz1 hz2 hz0' hz1' hz2'
      (by rwa [ht]) (by rwa [ht]) (by simpa [ht] using hsc) (hK_contact p hp π h1 h2 h3)

end
end Borsuk4D
