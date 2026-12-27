import Borsuk4D.LargeRadiusBalls

/-!
# Borsuk's Conjecture in ℝ⁴ — General Parameterized 5-Ball Cover for All `r ∈ [1/3, 2/5]`

This file extends `LargeRadiusBalls.lean` from `r ∈ [3/8, 2/5]` to **all `r < 1/2`**
(and specifically all `r ∈ [1/3, 2/5]` and `r ∈ [34/100, 3/8]`) via a single
parameterized 0D algebraic theorem:

For any `r < 1/2`, `0 ≤ α`, `R2 < 1/4`, and `ε : ℝ` satisfying the 1-line quadratic
discriminant condition
```
  ((1 + α ^ 2) * r + 4 * α * ε - 1 - R2) ^ 2 ≤ 4 * (1 - r) * (R2 - α ^ 2 * r),
```
every 5-point contact configuration `P : Fin 5 → Fin 4 → ℝ` on `S³(√r)` with convex
barycentric weights `lam` and spectral lower bound `λ_min(M) ≥ ε` is covered by the
5 Euclidean balls `B(α • P k, √R2)` of squared diameter `4 * R2 < 1`, yielding
`HasBorsuk5Cover (contactHull P r)`.

Because the discriminant `4 * (1 - r) * (R2 - α^2 * r) - ((1 + α^2) * r + 4 * α * ε - 1 - R2)^2`
is a concave quadratic in `r` with leading coefficient `-(1 - α^2)^2 ≤ 0`, any constant
`(α, ε, R2)` verified at the two endpoints `r_lo ≤ r_hi` automatically certifies the
entire interval `[r_lo, r_hi]`.
-/

namespace Borsuk4D

/-- The quadratic discriminant expression
    `4 * (1 - r) * (R2 - α^2 * r) - ((1 + α^2) * r + 4 * α * ε - 1 - R2)^2`
    governing the 5-ball cover polynomial. -/
def fiveBallsDisc (r α ε R2 : ℝ) : ℝ :=
  4 * (1 - r) * (R2 - α ^ 2 * r) - ((1 + α ^ 2) * r + 4 * α * ε - 1 - R2) ^ 2

/-- Core 0D parameterized polynomial inequality: if `fiveBallsDisc r α ε R2 ≥ 0`, then
    for all `s : ℝ`,
      `(1 - r - s) * (R2 - s - α^2 * r) + 4 * α * ε * s ≥ 0`. -/
lemma five_balls_poly_nonneg_general {r α ε R2 s : ℝ}
    (hdisc : ((1 + α ^ 2) * r + 4 * α * ε - 1 - R2) ^ 2 ≤ 4 * (1 - r) * (R2 - α ^ 2 * r)) :
    0 ≤ (1 - r - s) * (R2 - s - α ^ 2 * r) + 4 * α * ε * s := by
  let b : ℝ := (1 + α ^ 2) * r + 4 * α * ε - 1 - R2
  have hsq : 0 ≤ (s + b / 2) ^ 2 := sq_nonneg _
  have hid :
      (1 - r - s) * (R2 - s - α ^ 2 * r) + 4 * α * ε * s =
      (s + b / 2) ^ 2 + (4 * (1 - r) * (R2 - α ^ 2 * r) - b ^ 2) / 4 := by
    dsimp only [b]
    ring
  have hdisc' : 0 ≤ 4 * (1 - r) * (R2 - α ^ 2 * r) - b ^ 2 := by
    dsimp only [b]
    linarith
  linarith

/-- Concavity interpolation for `fiveBallsDisc`: since `fiveBallsDisc r α ε R2` is a
    quadratic in `r` with leading coefficient `-(1 - α^2)^2 ≤ 0`, nonnegativity at
    `r_lo` and `r_hi` implies nonnegativity for all `r ∈ [r_lo, r_hi]`. -/
lemma fiveBallsDisc_nonneg_of_endpoints {r r_lo r_hi α ε R2 : ℝ}
    (hr_lo : r_lo ≤ r) (hr_hi : r ≤ r_hi) (hlt : r_lo < r_hi)
    (hlo : 0 ≤ fiveBallsDisc r_lo α ε R2) (hhi : 0 ≤ fiveBallsDisc r_hi α ε R2) :
    ((1 + α ^ 2) * r + 4 * α * ε - 1 - R2) ^ 2 ≤ 4 * (1 - r) * (R2 - α ^ 2 * r) := by
  have hpos : 0 < r_hi - r_lo := sub_pos.mpr hlt
  have hne : r_hi - r_lo ≠ 0 := ne_of_gt hpos
  have hident :
      fiveBallsDisc r α ε R2 =
      ((r_hi - r) * fiveBallsDisc r_lo α ε R2 + (r - r_lo) * fiveBallsDisc r_hi α ε R2) /
        (r_hi - r_lo) +
      (1 - α ^ 2) ^ 2 * (r - r_lo) * (r_hi - r) := by
    unfold fiveBallsDisc
    field_simp [hne]
    ring
  have h1 : 0 ≤ (r_hi - r) * fiveBallsDisc r_lo α ε R2 :=
    mul_nonneg (sub_nonneg.mpr hr_hi) hlo
  have h2 : 0 ≤ (r - r_lo) * fiveBallsDisc r_hi α ε R2 :=
    mul_nonneg (sub_nonneg.mpr hr_lo) hhi
  have h3 : 0 ≤ ((r_hi - r) * fiveBallsDisc r_lo α ε R2 +
      (r - r_lo) * fiveBallsDisc r_hi α ε R2) / (r_hi - r_lo) :=
    div_nonneg (add_nonneg h1 h2) (le_of_lt hpos)
  have h4 : 0 ≤ (1 - α ^ 2) ^ 2 * (r - r_lo) * (r_hi - r) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr_lo)) (sub_nonneg.mpr hr_hi)
  have hnonneg : 0 ≤ fiveBallsDisc r α ε R2 := by linarith
  unfold fiveBallsDisc at hnonneg
  linarith

/-- **General Parameterized 5-Ball Covering Theorem:**
    For any `r < 1/2`, `0 ≤ α`, `R2 < 1/4`, and `ε : ℝ` satisfying the 1-line quadratic
    discriminant inequality
      `((1 + α^2) * r + 4 * α * ε - 1 - R2)^2 ≤ 4 * (1 - r) * (R2 - α^2 * r)`,
    and any 5 contact points `P : Fin 5 → Fin 4 → ℝ` on `S³(√r)` with convex barycentric
    weights `lam` satisfying `∀ x, ε * ‖x‖² ≤ Φ(x)`, the 5 balls `B(α • P k, √R2)`
    cover the entire contact hull `contactHull P r`. -/
theorem borsuk4_five_balls_general
    (r α ε R2 : ℝ) (hr_lt : r < 1 / 2) (hα : 0 ≤ α) (hR2 : R2 < 1 / 4)
    (hdisc : ((1 + α ^ 2) * r + 4 * α * ε - 1 - R2) ^ 2 ≤ 4 * (1 - r) * (R2 - α ^ 2 * r))
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (_hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, ε * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    R2 < 1 / 4 ∧ ∀ x ∈ contactHull P r, ∃ k : Fin 5, distSq4 x (α • P k) ≤ R2 := by
  refine ⟨hR2, ?_⟩
  intro x hx
  rcases hx with ⟨hx_norm, hx_diam⟩
  obtain ⟨k, hk_cell⟩ := exists_voronoiCell P x
  refine ⟨k, ?_⟩
  have hPhi_lo : ε * normSq4 x ≤ Phi P lam x := hlmin x
  have hPhi_hi : Phi P lam x ≤ ((1 - r - normSq4 x) / 2) * dot4 x (P k) :=
    voronoi_Phi_upper P lam r hlam hsum hzero hnorm k x hk_cell hx_diam
  have hdot_mul : 2 * ε * normSq4 x ≤ (1 - r - normSq4 x) * dot4 x (P k) := by
    linarith
  have hden_pos : 0 < 1 - r - normSq4 x := by linarith
  have hpoly : 0 ≤ (1 - r - normSq4 x) * (R2 - normSq4 x - α ^ 2 * r) +
      4 * α * ε * normSq4 x :=
    five_balls_poly_nonneg_general hdisc
  have h2α : 0 ≤ 2 * α := by linarith
  have hscaled : 4 * α * ε * normSq4 x ≤ 2 * α * ((1 - r - normSq4 x) * dot4 x (P k)) := by
    have := mul_le_mul_of_nonneg_left hdot_mul h2α
    linarith
  rw [distSq4_smul_right, hnorm k]
  have hmul : 0 ≤ (1 - r - normSq4 x) *
      (R2 - (normSq4 x + α ^ 2 * r - 2 * α * dot4 x (P k))) := by
    linarith
  have hnonneg : 0 ≤ R2 - (normSq4 x + α ^ 2 * r - 2 * α * dot4 x (P k)) :=
    nonneg_of_mul_nonneg_right hmul hden_pos
  linarith

/-- **General Parameterized `HasBorsuk5Cover` Corollary:**
    Under the hypotheses of `borsuk4_five_balls_general`, `contactHull P r` admits a
    5-part Borsuk cover with uniform squared diameter `4 * R2 < 1`. -/
theorem hasBorsuk5Cover_five_balls_general
    (r α ε R2 : ℝ) (hr_lt : r < 1 / 2) (hα : 0 ≤ α) (hR2 : R2 < 1 / 4)
    (hdisc : ((1 + α ^ 2) * r + 4 * α * ε - 1 - R2) ^ 2 ≤ 4 * (1 - r) * (R2 - α ^ 2 * r))
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, ε * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    HasBorsuk5Cover (contactHull P r) := by
  obtain ⟨_, hcov⟩ :=
    borsuk4_five_balls_general r α ε R2 hr_lt hα hR2 hdisc P lam hlam hsum hzero hnorm hdiam hlmin
  refine ⟨4 * R2, fun k => { x : Fin 4 → ℝ | distSq4 x (α • P k) ≤ R2 }, by linarith, hcov, ?_⟩
  intro k x hx y hy
  simp only [Set.mem_ofPred_eq] at hx hy
  have htri := distSq4_le_two_mul_add x y (α • P k)
  linarith

/-! ### Concrete Instantiations Across `[1/3, 2/5]` -/

/-- **Mid-Radius 5-Ball Cover (`r ∈ [34/100, 3/8]`):**
    With `ε = 83/1000`, `α = 49/100`, `R2 = 2499/10000`, every `m = 5` contact hull
    with `λ_min(M) ≥ 83/1000` has `HasBorsuk5Cover (contactHull P r)`. -/
theorem hasBorsuk5Cover_of_lmin_mid
    (r : ℝ) (hr_lo : (34 / 100 : ℝ) ≤ r) (hr_hi : r ≤ 3 / 8)
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, (83 / 1000 : ℝ) * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    HasBorsuk5Cover (contactHull P r) :=
  hasBorsuk5Cover_five_balls_general r (49 / 100) (83 / 1000) (2499 / 10000)
    (by linarith) (by norm_num) (by norm_num)
    (fiveBallsDisc_nonneg_of_endpoints hr_lo hr_hi (by norm_num)
      (by unfold fiveBallsDisc; norm_num) (by unfold fiveBallsDisc; norm_num))
    P lam hlam hsum hzero hnorm hdiam hlmin

/-- **All-Radius Uniform 5-Ball Cover (`r ∈ [1/3, 2/5]`):**
    With `ε = 21/250 = 0.084`, `α = 47/100`, `R2 = 2499/10000`, every `m = 5` contact hull
    on the entire non-Jung range `r ∈ [1/3, 2/5]` with `λ_min(M) ≥ 21/250` has
    `HasBorsuk5Cover (contactHull P r)`. -/
theorem hasBorsuk5Cover_of_lmin_all
    (r : ℝ) (hr_lo : (1 / 3 : ℝ) ≤ r) (hr_hi : r ≤ 2 / 5)
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, (21 / 250 : ℝ) * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    HasBorsuk5Cover (contactHull P r) :=
  hasBorsuk5Cover_five_balls_general r (47 / 100) (21 / 250) (2499 / 10000)
    (by linarith) (by norm_num) (by norm_num)
    (fiveBallsDisc_nonneg_of_endpoints hr_lo hr_hi (by norm_num)
      (by unfold fiveBallsDisc; norm_num) (by unfold fiveBallsDisc; norm_num))
    P lam hlam hsum hzero hnorm hdiam hlmin

/-- **Sharp 3-Slice 5-Ball Cover (`r ∈ [1/3, 2/5]`):**
    - `r ∈ [1/3, 7/20]`: `ε = 835/10000`, `α = 49/100`
    - `r ∈ [7/20, 3/8]`: `ε = 813/10000`, `α = 47/100`
    - `r ∈ [3/8, 2/5]`: `ε = 31/400 = 775/10000`, `α = 9/20` -/
theorem hasBorsuk5Cover_of_lmin_sub1
    (r : ℝ) (hr_lo : (1 / 3 : ℝ) ≤ r) (hr_hi : r ≤ 7 / 20)
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, (835 / 10000 : ℝ) * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    HasBorsuk5Cover (contactHull P r) :=
  hasBorsuk5Cover_five_balls_general r (49 / 100) (835 / 10000) (2499 / 10000)
    (by linarith) (by norm_num) (by norm_num)
    (fiveBallsDisc_nonneg_of_endpoints hr_lo hr_hi (by norm_num)
      (by unfold fiveBallsDisc; norm_num) (by unfold fiveBallsDisc; norm_num))
    P lam hlam hsum hzero hnorm hdiam hlmin

theorem hasBorsuk5Cover_of_lmin_sub2
    (r : ℝ) (hr_lo : (7 / 20 : ℝ) ≤ r) (hr_hi : r ≤ 3 / 8)
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, (813 / 10000 : ℝ) * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    HasBorsuk5Cover (contactHull P r) :=
  hasBorsuk5Cover_five_balls_general r (47 / 100) (813 / 10000) (2499 / 10000)
    (by linarith) (by norm_num) (by norm_num)
    (fiveBallsDisc_nonneg_of_endpoints hr_lo hr_hi (by norm_num)
      (by unfold fiveBallsDisc; norm_num) (by unfold fiveBallsDisc; norm_num))
    P lam hlam hsum hzero hnorm hdiam hlmin

theorem hasBorsuk5Cover_of_lmin_sub3
    (r : ℝ) (hr_lo : (3 / 8 : ℝ) ≤ r) (hr_hi : r ≤ 2 / 5)
    (P : Fin 5 → Fin 4 → ℝ) (lam : Fin 5 → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin 5, lam i = 1)
    (hzero : ∀ c : Fin 4, ∑ i : Fin 5, lam i * P i c = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1)
    (hlmin : ∀ x : Fin 4 → ℝ, (31 / 400 : ℝ) * normSq4 x ≤ ∑ i : Fin 5, lam i * (dot4 x (P i)) ^ 2) :
    HasBorsuk5Cover (contactHull P r) :=
  hasBorsuk5Cover_five_balls_general r (9 / 20) (31 / 400) (2499 / 10000)
    (by linarith) (by norm_num) (by norm_num)
    (fiveBallsDisc_nonneg_of_endpoints hr_lo hr_hi (by norm_num)
      (by unfold fiveBallsDisc; norm_num) (by unfold fiveBallsDisc; norm_num))
    P lam hlam hsum hzero hnorm hdiam hlmin

end Borsuk4D
