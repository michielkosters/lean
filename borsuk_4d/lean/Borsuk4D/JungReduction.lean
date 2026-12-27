import Borsuk4D.SmallRadius
import Borsuk4D.LargeRadius
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Borsuk's Conjecture in ℝ⁴ — Jung's Theorem, Minimal Enclosing Ball & Top-Level Reduction

This file establishes the exact geometric reduction for Borsuk's Conjecture in `ℝ⁴`:

1. **Exact Jung Inequality (`jung_radius_le`):**
   If `m ≥ 1` contact points `P₀, ..., P_{m-1} ∈ ℝ⁴` lie on `∂B(0, √r)` with pairwise squared
   distance `≤ 1` and `0 ∈ conv{Pᵢ}`, then `r ≤ (m - 1) / (2m)`, yielding the sharp bounds
   `r = 0` (`m = 1`), `r ≤ 1/4` (`m = 2`), `r ≤ 1/3` (`m = 3`), `r ≤ 3/8` (`m = 4`),
   and `r ≤ 2/5` (`m = 5`).

2. **Existence of Minimal Enclosing Ball & Contact Hull (`exists_meb_contacts`):**
   Every nonempty set `K ⊆ ℝ⁴` of squared diameter `≤ 1` admits a minimal enclosing ball
   `B(c, √r)` with `0 ≤ r ≤ 2/5` such that either `r = 0` or there exist `m ∈ {2, 3, 4, 5}`
   contacts `P₀, ..., P_{m-1} ∈ closure K` on `∂B(c, √r)` with strictly positive barycentric
   weights `∑ wᵢ = 1`, `∑ wᵢ • (Pᵢ - c) = 0`.

3. **Top-Level Borsuk 4D Glue (`borsuk4_from_contacts`):**
   Discharging `r < 3/10` via `SmallRadius.borsuk4_small_radius` (and an explicit Helmert isometry
   `ℝ⁴ → H₀ ⊂ ℝ⁵`) and `r ≥ 393/1000` via `LargeRadius.borsuk4_large_radius` (since `r ≥ 393/1000`
   forces `m = 5`), this reduces `b₄(K) ≤ 5` for every diameter-1 set `K ⊆ ℝ⁴` to partitioning
   the contact hull `Hₘ(P)` for `m ∈ {3, 4, 5}` and `r ∈ [3/10, min((m-1)/(2m), 393/1000))`.
-/

namespace Borsuk4D

/-! ## Section 1: Basic `ℝ⁴` Helpers and Exact Jung Inequality -/

lemma sum_smul_eq_zero_iff {m : ℕ} (P : Fin m → Fin 4 → ℝ) (w : Fin m → ℝ) :
    (∑ i : Fin m, w i • P i = 0) ↔ ∀ c : Fin 4, ∑ i : Fin m, w i * P i c = 0 := by
  constructor
  · intro h c
    have hc := congr_fun h c
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc
  · intro h
    ext c
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h c

lemma distSq4_self (x : Fin 4 → ℝ) : distSq4 x x = 0 := by
  unfold distSq4; ring

lemma distSq4_comm (x y : Fin 4 → ℝ) : distSq4 x y = distSq4 y x := by
  unfold distSq4; ring

lemma distSq4_nonneg (x y : Fin 4 → ℝ) : 0 ≤ distSq4 x y := by
  unfold distSq4
  linarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
            sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]

lemma distSq4_sub_sub (x y c : Fin 4 → ℝ) :
    distSq4 (x - c) (y - c) = distSq4 x y := by
  unfold distSq4
  simp only [Pi.sub_apply]
  ring

lemma normSq4_sub (x c : Fin 4 → ℝ) : normSq4 (x - c) = distSq4 x c := by
  unfold normSq4 dot4 distSq4
  simp only [Pi.sub_apply]
  ring

lemma distSq4_eq_zero_iff (x y : Fin 4 → ℝ) : distSq4 x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold distSq4 at h
    have h0 : (x 0 - y 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
                 sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
    have h1 : (x 1 - y 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
                 sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
    have h2 : (x 2 - y 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
                 sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
    have h3 : (x 3 - y 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
                 sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
    ext i
    fin_cases i
    · change x 0 = y 0; linarith [sq_eq_zero_iff.mp h0]
    · change x 1 = y 1; linarith [sq_eq_zero_iff.mp h1]
    · change x 2 = y 2; linarith [sq_eq_zero_iff.mp h2]
    · change x 3 = y 3; linarith [sq_eq_zero_iff.mp h3]
  · rintro rfl; exact distSq4_self x

lemma continuous_distSq4 : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => distSq4 p.1 p.2) := by
  unfold distSq4
  exact ((((((continuous_apply 0).comp continuous_fst).sub ((continuous_apply 0).comp continuous_snd)).pow 2).add
        ((((continuous_apply 1).comp continuous_fst).sub ((continuous_apply 1).comp continuous_snd)).pow 2)).add
        ((((continuous_apply 2).comp continuous_fst).sub ((continuous_apply 2).comp continuous_snd)).pow 2)).add
        ((((continuous_apply 3).comp continuous_fst).sub ((continuous_apply 3).comp continuous_snd)).pow 2)

lemma continuous_distSq4_left (c : Fin 4 → ℝ) : Continuous (fun x : Fin 4 → ℝ => distSq4 x c) := by
  unfold distSq4
  exact (((((continuous_apply 0).sub continuous_const).pow 2).add
        (((continuous_apply 1).sub continuous_const).pow 2)).add
        (((continuous_apply 2).sub continuous_const).pow 2)).add
        (((continuous_apply 3).sub continuous_const).pow 2)

lemma continuous_dot4_left (v : Fin 4 → ℝ) : Continuous (fun x : Fin 4 → ℝ => dot4 x v) := by
  unfold dot4
  exact ((((continuous_apply 0).mul continuous_const).add
        ((continuous_apply 1).mul continuous_const)).add
        ((continuous_apply 2).mul continuous_const)).add
        ((continuous_apply 3).mul continuous_const)

lemma sq_norm_sub_le_distSq4 (x y : Fin 4 → ℝ) : ‖x - y‖ ^ 2 ≤ distSq4 x y := by
  have h1 : ‖x - y‖ ≤ Real.sqrt (distSq4 x y) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    unfold distSq4
    fin_cases i
    · change (x 0 - y 0) ^ 2 ≤ _; linarith [sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
    · change (x 1 - y 1) ^ 2 ≤ _; linarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
    · change (x 2 - y 2) ^ 2 ≤ _; linarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 3 - y 3)]
    · change (x 3 - y 3) ^ 2 ≤ _; linarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  calc ‖x - y‖ ^ 2 ≤ (Real.sqrt (distSq4 x y)) ^ 2 := by
        nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg (distSq4 x y)]
    _ = distSq4 x y := Real.sq_sqrt (distSq4_nonneg x y)

/-- **Exact Jung Inequality (`jung_radius_le`):**
    If `m ≥ 1` points `P₀, ..., P_{m-1} ∈ ℝ⁴` lie on the sphere `‖Pᵢ‖² = r`, have pairwise
    squared distance `≤ 1`, and satisfy `∑ wᵢ • Pᵢ = 0` for convex weights `wᵢ ≥ 0`, `∑ wᵢ = 1`,
    then `r ≤ (m - 1) / (2 m)`. -/
theorem jung_radius_le {m : ℕ} (hm : 1 ≤ m)
    (P : Fin m → Fin 4 → ℝ) (w : Fin m → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin m, w i = 1)
    (hzero : ∑ i : Fin m, w i • P i = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1) :
    r ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
  have hzero_c := (sum_smul_eq_zero_iff P w).mp hzero
  -- Step 1: 2 * r = ∑ i, ∑ j, w i * w j * distSq4 (P i) (P j)
  have hdot_sum : ∑ i : Fin m, ∑ j : Fin m, w i * w j * dot4 (P i) (P j) = 0 := by
    have h1 : ∑ i : Fin m, ∑ j : Fin m, w i * w j * dot4 (P i) (P j) =
        (∑ i, w i * P i 0) * (∑ j, w j * P j 0) +
        (∑ i, w i * P i 1) * (∑ j, w j * P j 1) +
        (∑ i, w i * P i 2) * (∑ j, w j * P j 2) +
        (∑ i, w i * P i 3) * (∑ j, w j * P j 3) := by
      simp only [dot4, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, hzero_c 0, hzero_c 1, hzero_c 2, hzero_c 3]
    ring
  have h2r_eq : 2 * r = ∑ i : Fin m, ∑ j : Fin m, w i * w j * distSq4 (P i) (P j) := by
    have hexp : ∑ i : Fin m, ∑ j : Fin m, w i * w j * distSq4 (P i) (P j) =
        2 * r * (∑ i : Fin m, w i) * (∑ j : Fin m, w j) -
        2 * ∑ i : Fin m, ∑ j : Fin m, w i * w j * dot4 (P i) (P j) := by
      simp only [distSq4_expand, hnorm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp, hw_sum, hdot_sum]
    ring
  -- Step 2: ∑ i, ∑ j, w i * w j * distSq4 (P i) (P j) ≤ 1 - ∑ i, w i ^ 2
  have hupper : ∑ i : Fin m, ∑ j : Fin m, w i * w j * distSq4 (P i) (P j) ≤
      1 - ∑ i : Fin m, w i ^ 2 := by
    have hstep1 : ∑ i : Fin m, ∑ j : Fin m, w i * w j * distSq4 (P i) (P j) ≤
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else w i * w j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · subst hij; simp [distSq4_self]
      · exact mul_le_of_le_one_right (mul_nonneg (hw i) (hw j)) (hdiam i j)
    have hstep2 : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else w i * w j) =
        (∑ i : Fin m, w i) * (∑ j : Fin m, w j) - ∑ i : Fin m, w i ^ 2 := by
      have hrow : ∀ i : Fin m,
          ∑ j : Fin m, (if i = j then (0 : ℝ) else w i * w j) =
          (∑ j : Fin m, w i * w j) - w i ^ 2 := by
        intro i
        have hsub : ∑ j : Fin m, w i * w j =
            ∑ j : Fin m, ((if i = j then (0 : ℝ) else w i * w j) +
                          (if i = j then w i * w j else (0 : ℝ))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [hsub, Finset.sum_add_distrib]
        have hdiag : ∑ j : Fin m, (if i = j then w i * w j else (0 : ℝ)) = w i ^ 2 := by
          simp [sq]
        linarith
      simp only [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hstep2, hw_sum] at hstep1
    linarith
  -- Step 3: Cauchy–Schwarz: 1 ≤ m * ∑ i, w i ^ 2
  have hcs : 1 ≤ (m : ℝ) * ∑ i : Fin m, w i ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hid : ∑ i : Fin m, ∑ j : Fin m, (w i - w j) ^ 2 =
        2 * (m : ℝ) * (∑ i : Fin m, w i ^ 2) - 2 * (∑ i : Fin m, w i) * (∑ j : Fin m, w j) := by
      have h1 : ∀ i : Fin m, ∑ j : Fin m, (w i - w j) ^ 2 =
          (m : ℝ) * w i ^ 2 - 2 * w i * (∑ j : Fin m, w j) + ∑ j : Fin m, w j ^ 2 := by
        intro i
        have : ∑ j : Fin m, (w i - w j) ^ 2 =
            ∑ j : Fin m, (w i ^ 2 - 2 * w i * w j + w j ^ 2) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [← Finset.mul_sum]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                 ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                 nsmul_eq_mul]
      ring
    rw [hid, hw_sum] at hnn
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma jung_radius_m1 (P : Fin 1 → Fin 4 → ℝ) (w : Fin 1 → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 1, w i = 1)
    (hzero : ∑ i : Fin 1, w i • P i = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1) : r = 0 := by
  have hle := jung_radius_le (by omega) P w r hw hw_sum hzero hnorm hdiam
  have hnn : 0 ≤ r := by rw [← hnorm 0]; exact normSq4_nonneg (P 0)
  norm_num at hle
  linarith

lemma jung_radius_m2 (P : Fin 2 → Fin 4 → ℝ) (w : Fin 2 → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 2, w i = 1)
    (hzero : ∑ i : Fin 2, w i • P i = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1) : r ≤ 1 / 4 := by
  have hle := jung_radius_le (by omega) P w r hw hw_sum hzero hnorm hdiam
  norm_num at hle; exact hle

lemma jung_radius_m3 (P : Fin 3 → Fin 4 → ℝ) (w : Fin 3 → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 3, w i = 1)
    (hzero : ∑ i : Fin 3, w i • P i = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1) : r ≤ 1 / 3 := by
  have hle := jung_radius_le (by omega) P w r hw hw_sum hzero hnorm hdiam
  norm_num at hle; exact hle

lemma jung_radius_m4 (P : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 4, w i = 1)
    (hzero : ∑ i : Fin 4, w i • P i = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1) : r ≤ 3 / 8 := by
  have hle := jung_radius_le (by omega) P w r hw hw_sum hzero hnorm hdiam
  norm_num at hle; exact hle

lemma jung_radius_m5 (P : Fin 5 → Fin 4 → ℝ) (w : Fin 5 → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 5, w i = 1)
    (hzero : ∑ i : Fin 5, w i • P i = 0)
    (hnorm : ∀ i, normSq4 (P i) = r)
    (hdiam : ∀ i j, distSq4 (P i) (P j) ≤ 1) : r ≤ 2 / 5 := by
  have hle := jung_radius_le (by omega) P w r hw hw_sum hzero hnorm hdiam
  norm_num at hle; exact hle

/-! ## Section 2: Existence of Minimal Enclosing Ball & Contact Hull -/

lemma closure_diam_le_one {K : Set (Fin 4 → ℝ)}
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, distSq4 x y ≤ 1) :
    ∀ x ∈ closure K, ∀ y ∈ closure K, distSq4 x y ≤ 1 := by
  have h1 : ∀ y ∈ K, ∀ x ∈ closure K, distSq4 x y ≤ 1 := fun y hy =>
    closure_minimal (fun x hx => hK_diam x hx y hy)
      (isClosed_le (continuous_distSq4_left y) continuous_const)
  intro x hx y hy
  rw [distSq4_comm]
  exact closure_minimal (fun z hz => by show distSq4 z x ≤ 1; rw [distSq4_comm]; exact h1 z hz x hx)
    (isClosed_le (continuous_distSq4_left x) continuous_const) hy

lemma isCompact_closure_of_diam_le_one {K : Set (Fin 4 → ℝ)} (hK_ne : K.Nonempty)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, distSq4 x y ≤ 1) :
    IsCompact (closure K) := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hdiam := closure_diam_le_one hK_diam
  have hsub : closure K ⊆ Metric.closedBall x₀ 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖x - x₀‖ ^ 2 ≤ 1 :=
      (sq_norm_sub_le_distSq4 x x₀).trans (hdiam x hx x₀ (subset_closure hx₀))
    nlinarith [norm_nonneg (x - x₀)]
  exact (isCompact_closedBall x₀ 1).of_isClosed_subset isClosed_closure hsub

/-- Existence of a minimal enclosing ball center `c₀` and squared radius `r` for a nonempty
    compact set `K' ⊆ ℝ⁴` of squared diameter `≤ 1`. -/
lemma exists_meb_center {K' : Set (Fin 4 → ℝ)} (hK'_ne : K'.Nonempty) (hK'_cpt : IsCompact K')
    (hK'_diam : ∀ x ∈ K', ∀ y ∈ K', distSq4 x y ≤ 1) :
    ∃ (c₀ : Fin 4 → ℝ) (r : ℝ),
      0 ≤ r ∧
      (∀ x ∈ K', distSq4 x c₀ ≤ r) ∧
      (∃ x ∈ K', distSq4 x c₀ = r) ∧
      (∀ c : Fin 4 → ℝ, ∃ x ∈ K', r ≤ distSq4 x c) := by
  have ⟨x₀, hx₀⟩ := hK'_ne
  let f : (Fin 4 → ℝ) → ℝ := fun c => sSup ((fun x => distSq4 x c) '' K')
  have hf_attains : ∀ c, ∃ x ∈ K', distSq4 x c = f c := by
    intro c
    have hcont : Continuous (fun x => distSq4 x c) := continuous_distSq4_left c
    obtain ⟨x, hx, hxmax⟩ := hK'_cpt.exists_isMaxOn hK'_ne hcont.continuousOn
    refine ⟨x, hx, le_antisymm ?_ ?_⟩
    · exact le_csSup (hK'_cpt.image hcont).bddAbove ⟨x, hx, rfl⟩
    · exact csSup_le (hK'_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hxmax hy)
  have hf_le : ∀ c, ∀ x ∈ K', distSq4 x c ≤ f c := by
    intro c x hx
    have hcont : Continuous (fun x => distSq4 x c) := continuous_distSq4_left c
    exact le_csSup (hK'_cpt.image hcont).bddAbove ⟨x, hx, rfl⟩
  -- Continuity of f via local Lipschitz bound on K' ⊆ closedBall x₀ 1
  have hK'_bdd : ∀ x ∈ K', ‖x‖ ≤ ‖x₀‖ + 1 := by
    intro x hx
    have h1 : ‖x - x₀‖ ^ 2 ≤ 1 :=
      (sq_norm_sub_le_distSq4 x x₀).trans (hK'_diam x hx x₀ hx₀)
    have h2 : ‖x - x₀‖ ≤ 1 := by nlinarith [norm_nonneg (x - x₀)]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + 1 := by linarith
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro c₂ ε hε
    let L : ℝ := 4 * (2 * (‖x₀‖ + 1) + 2 * ‖c₂‖ + 1)
    have hL_pos : 0 < L := by positivity
    refine ⟨min 1 (ε / (2 * L)), lt_min one_pos (by positivity), ?_⟩
    intro c₁ hc₁
    rw [Real.dist_eq]
    have hc12 : ‖c₁ - c₂‖ < min 1 (ε / (2 * L)) := by simpa [dist_eq_norm] using hc₁
    have hc12_le1 : ‖c₁ - c₂‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hc12 (min_le_left _ _))
    have hc1_norm : ‖c₁‖ ≤ ‖c₂‖ + 1 := by
      calc ‖c₁‖ = ‖(c₁ - c₂) + c₂‖ := by abel_nf
        _ ≤ ‖c₁ - c₂‖ + ‖c₂‖ := norm_add_le _ _
        _ ≤ ‖c₂‖ + 1 := by linarith
    have hpt : ∀ x ∈ K', |distSq4 x c₁ - distSq4 x c₂| ≤ L * ‖c₁ - c₂‖ := by
      intro x hx
      have hx_norm := hK'_bdd x hx
      have hcoord : ∀ i : Fin 4,
          |(x i - c₁ i) ^ 2 - (x i - c₂ i) ^ 2| ≤
            (2 * (‖x₀‖ + 1) + 2 * ‖c₂‖ + 1) * ‖c₁ - c₂‖ := by
        intro i
        have hfac : (x i - c₁ i) ^ 2 - (x i - c₂ i) ^ 2 =
            (2 * x i - c₁ i - c₂ i) * (c₂ i - c₁ i) := by ring
        rw [hfac, abs_mul]
        have hxi : |x i| ≤ ‖x₀‖ + 1 := (norm_le_pi_norm x i).trans hx_norm
        have hc1i : |c₁ i| ≤ ‖c₂‖ + 1 := (norm_le_pi_norm c₁ i).trans hc1_norm
        have hc2i : |c₂ i| ≤ ‖c₂‖ := norm_le_pi_norm c₂ i
        have hdiff : |c₂ i - c₁ i| ≤ ‖c₁ - c₂‖ := by
          rw [abs_sub_comm]
          exact norm_le_pi_norm (c₁ - c₂) i
        have hsum_abs : |2 * x i - c₁ i - c₂ i| ≤ 2 * (‖x₀‖ + 1) + 2 * ‖c₂‖ + 1 := by
          have h1 : |2 * x i - c₁ i - c₂ i| ≤ |2 * x i - c₁ i| + |c₂ i| := abs_sub _ _
          have h2 : |2 * x i - c₁ i| ≤ |2 * x i| + |c₁ i| := abs_sub _ _
          have h3 : |2 * x i| = 2 * |x i| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact mul_le_mul hsum_abs hdiff (abs_nonneg _) (by positivity)
      have hdiff_eq : distSq4 x c₁ - distSq4 x c₂ =
          ((x 0 - c₁ 0) ^ 2 - (x 0 - c₂ 0) ^ 2) +
          ((x 1 - c₁ 1) ^ 2 - (x 1 - c₂ 1) ^ 2) +
          ((x 2 - c₁ 2) ^ 2 - (x 2 - c₂ 2) ^ 2) +
          ((x 3 - c₁ 3) ^ 2 - (x 3 - c₂ 3) ^ 2) := by
        unfold distSq4; ring
      rw [hdiff_eq]
      calc |((x 0 - c₁ 0) ^ 2 - (x 0 - c₂ 0) ^ 2) +
            ((x 1 - c₁ 1) ^ 2 - (x 1 - c₂ 1) ^ 2) +
            ((x 2 - c₁ 2) ^ 2 - (x 2 - c₂ 2) ^ 2) +
            ((x 3 - c₁ 3) ^ 2 - (x 3 - c₂ 3) ^ 2)|
          ≤ |(x 0 - c₁ 0) ^ 2 - (x 0 - c₂ 0) ^ 2| +
            |(x 1 - c₁ 1) ^ 2 - (x 1 - c₂ 1) ^ 2| +
            |(x 2 - c₁ 2) ^ 2 - (x 2 - c₂ 2) ^ 2| +
            |(x 3 - c₁ 3) ^ 2 - (x 3 - c₂ 3) ^ 2| := by
              linarith [abs_add_le
                (((x 0 - c₁ 0) ^ 2 - (x 0 - c₂ 0) ^ 2) + ((x 1 - c₁ 1) ^ 2 - (x 1 - c₂ 1) ^ 2) +
                 ((x 2 - c₁ 2) ^ 2 - (x 2 - c₂ 2) ^ 2))
                ((x 3 - c₁ 3) ^ 2 - (x 3 - c₂ 3) ^ 2),
                abs_add_le
                (((x 0 - c₁ 0) ^ 2 - (x 0 - c₂ 0) ^ 2) + ((x 1 - c₁ 1) ^ 2 - (x 1 - c₂ 1) ^ 2))
                ((x 2 - c₁ 2) ^ 2 - (x 2 - c₂ 2) ^ 2),
                abs_add_le
                ((x 0 - c₁ 0) ^ 2 - (x 0 - c₂ 0) ^ 2)
                ((x 1 - c₁ 1) ^ 2 - (x 1 - c₂ 1) ^ 2)]
        _ ≤ L * ‖c₁ - c₂‖ := by
              have := hcoord 0; have := hcoord 1; have := hcoord 2; have := hcoord 3
              dsimp only [L]; linarith
    obtain ⟨x₁, hx₁, hfx₁⟩ := hf_attains c₁
    obtain ⟨x₂, hx₂, hfx₂⟩ := hf_attains c₂
    have hle1 : f c₁ - f c₂ ≤ L * ‖c₁ - c₂‖ := by
      have h1 := (abs_le.mp (hpt x₁ hx₁)).2
      have h2 := hf_le c₂ x₁ hx₁
      linarith
    have hle2 : f c₂ - f c₁ ≤ L * ‖c₁ - c₂‖ := by
      have h1 := (abs_le.mp (hpt x₂ hx₂)).1
      have h2 := hf_le c₁ x₂ hx₂
      linarith
    have habs : |f c₁ - f c₂| ≤ L * ‖c₁ - c₂‖ := abs_le.mpr ⟨by linarith, hle1⟩
    have hlt : L * ‖c₁ - c₂‖ < ε := by
      have h1 : ‖c₁ - c₂‖ < ε / (2 * L) := lt_of_lt_of_le hc12 (min_le_right _ _)
      have h2 : L * ‖c₁ - c₂‖ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left h1 hL_pos
      have h3 : L * (ε / (2 * L)) = ε / 2 := by field_simp
      linarith
    linarith
  -- Minimize f on the compact ball closedBall x₀ 2
  have hB_cpt : IsCompact (Metric.closedBall x₀ 2) := isCompact_closedBall x₀ 2
  have hB_ne : (Metric.closedBall x₀ 2).Nonempty := ⟨x₀, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hB_cpt.exists_isMinOn hB_ne hf_cont.continuousOn
  have hfx₀_le : f x₀ ≤ 1 := by
    obtain ⟨x, hx, hfx⟩ := hf_attains x₀
    rw [← hfx]
    exact hK'_diam x hx x₀ hx₀
  have hfc₀_le : f c₀ ≤ 1 :=
    (hc₀_min (Metric.mem_closedBall_self (by norm_num))).trans hfx₀_le
  have hglobal : ∀ c, f c₀ ≤ f c := by
    intro c
    by_cases hc : c ∈ Metric.closedBall x₀ 2
    · exact hc₀_min hc
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hc
      have h1 : 4 < distSq4 x₀ c := by
        have h2 := sq_norm_sub_le_distSq4 x₀ c
        rw [norm_sub_rev] at h2
        nlinarith
      have h3 : distSq4 x₀ c ≤ f c := hf_le c x₀ hx₀
      linarith
  refine ⟨c₀, f c₀, ?_, hf_le c₀, hf_attains c₀, ?_⟩
  · exact (distSq4_nonneg x₀ c₀).trans (hf_le c₀ x₀ hx₀)
  · intro c
    obtain ⟨x, hx, hfx⟩ := hf_attains c
    exact ⟨x, hx, hfx ▸ hglobal c⟩

/-- Every continuous linear functional on `Fin 4 → ℝ` is represented by `dot4 · v`. -/
lemma continuousLinearMap_eq_dot4 (L : (Fin 4 → ℝ) →L[ℝ] ℝ) :
    ∃ v : Fin 4 → ℝ, ∀ x : Fin 4 → ℝ, L x = dot4 x v := by
  refine ⟨fun i => L (Pi.single i 1), fun x => ?_⟩
  have hx : x = x 0 • Pi.single (0 : Fin 4) 1 + x 1 • Pi.single (1 : Fin 4) 1 +
                x 2 • Pi.single (2 : Fin 4) 1 + x 3 • Pi.single (3 : Fin 4) 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, dot4]

/-- Geometric separation: the MEB center `c₀` lies in `closure (convexHull ℝ C)` where
    `C = { x ∈ K' | distSq4 x c₀ = r }` is the contact set. -/
lemma center_mem_closure_convexHull_contacts
    {K' : Set (Fin 4 → ℝ)} (hK'_cpt : IsCompact K')
    {c₀ : Fin 4 → ℝ} {r : ℝ} (hr_nn : 0 ≤ r)
    (hball : ∀ x ∈ K', distSq4 x c₀ ≤ r)
    (hmin : ∀ c : Fin 4 → ℝ, ∃ x ∈ K', r ≤ distSq4 x c) :
    c₀ ∈ closure (convexHull ℝ { x ∈ K' | distSq4 x c₀ = r }) := by
  let C : Set (Fin 4 → ℝ) := { x ∈ K' | distSq4 x c₀ = r }
  by_contra hnot
  have hconv : Convex ℝ (closure (convexHull ℝ C)) := (convex_convexHull ℝ C).closure
  obtain ⟨L, u, hLc₀, hLu⟩ :=
    geometric_hahn_banach_point_closed hconv isClosed_closure hnot
  obtain ⟨v, hv⟩ := continuousLinearMap_eq_dot4 L
  set δ := u - dot4 c₀ v
  have hδ : 0 < δ := by
    have := hLc₀; rw [hv c₀] at this; linarith
  have hC_pos : ∀ x ∈ C, δ ≤ dot4 (x - c₀) v := by
    intro x hx
    have hmem : x ∈ closure (convexHull ℝ C) := subset_closure (subset_convexHull ℝ C hx)
    have h1 := hLu x hmem
    rw [hv x] at h1
    have hlin : dot4 (x - c₀) v = dot4 x v - dot4 c₀ v := by
      unfold dot4; simp only [Pi.sub_apply]; ring
    linarith
  -- Show C is nonempty (from hmin c₀) and hence normSq4 v > 0
  have hC_ne : C.Nonempty := by
    obtain ⟨x, hx, hge⟩ := hmin c₀
    exact ⟨x, hx, le_antisymm (hball x hx) hge⟩
  have hnv_pos : 0 < normSq4 v := by
    obtain ⟨x, hx⟩ := hC_ne
    have h1 : 0 < dot4 (x - c₀) v := lt_of_lt_of_le hδ (hC_pos x hx)
    have hcs := dot4_sq_le (x - c₀) v
    have hnx := normSq4_nonneg (x - c₀)
    have hnv := normSq4_nonneg v
    nlinarith
  -- Split K' into S = { x ∈ K' | dot4 (x - c₀) v ≤ δ / 2 } and its complement
  let S : Set (Fin 4 → ℝ) := { x ∈ K' | dot4 (x - c₀) v ≤ δ / 2 }
  have hS_cpt : IsCompact S := by
    have hcont : Continuous (fun x : Fin 4 → ℝ => dot4 (x - c₀) v) :=
      (continuous_dot4_left v).comp (continuous_id.sub continuous_const)
    exact hK'_cpt.of_isClosed_subset (hK'_cpt.isClosed.inter (isClosed_le hcont continuous_const))
      (fun _ hx => hx.1)
  -- Helper identity for shifting c₀ to c₀ + t • v
  have hshift : ∀ (x : Fin 4 → ℝ) (t : ℝ),
      distSq4 x (c₀ + t • v) = distSq4 x c₀ - 2 * t * dot4 (x - c₀) v + t ^ 2 * normSq4 v := by
    intro x t
    unfold distSq4 normSq4 dot4
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  -- Find a small t > 0 such that ∀ x ∈ K', distSq4 x (c₀ + t • v) < r
  have hex_t : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K', distSq4 x (c₀ + t • v) < r := by
    by_cases hS_ne : S.Nonempty
    · have hcont : Continuous (fun x => distSq4 x c₀) := continuous_distSq4_left c₀
      obtain ⟨x₁, hx₁, hx₁_max⟩ := hS_cpt.exists_isMaxOn hS_ne hcont.continuousOn
      set r₁ := distSq4 x₁ c₀
      have hr₁_lt : r₁ < r := by
        have hle := hball x₁ hx₁.1
        have hne : distSq4 x₁ c₀ ≠ r := by
          intro heq
          have h1 := hC_pos x₁ ⟨hx₁.1, heq⟩
          linarith [hx₁.2]
        exact lt_of_le_of_ne hle hne
      let M := r + 2 * normSq4 v
      have hM_pos : 0 < M := by dsimp only [M]; linarith
      let t := min (1 / 2) (min (δ / (2 * normSq4 v)) ((r - r₁) / (2 * M)))
      have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have ht_d : t ≤ δ / (2 * normSq4 v) := (min_le_right _ _).trans (min_le_left _ _)
      have ht_r : t ≤ (r - r₁) / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨t, ht_pos, fun x hx => ?_⟩
      rw [hshift x t]
      by_cases hxS : x ∈ S
      · have hx_r1 : distSq4 x c₀ ≤ r₁ := hx₁_max hxS
        have hneg_dot : -2 * dot4 (x - c₀) v ≤ distSq4 x c₀ + normSq4 v := by
          have h0 : 0 ≤ distSq4 (x - c₀) (-v) := distSq4_nonneg _ _
          have hexp : distSq4 (x - c₀) (-v) = distSq4 x c₀ + normSq4 v + 2 * dot4 (x - c₀) v := by
            unfold distSq4 normSq4 dot4
            simp only [Pi.sub_apply, Pi.neg_apply]
            ring
          linarith
        have hbx : distSq4 x c₀ ≤ r := hball x hx
        have h1 : -2 * t * dot4 (x - c₀) v ≤ t * (r + normSq4 v) := by
          have : -2 * dot4 (x - c₀) v ≤ r + normSq4 v := by linarith
          nlinarith
        have h2 : t ^ 2 * normSq4 v ≤ t * normSq4 v :=
          mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt hnv_pos)
        have h3 : t * M ≤ (r - r₁) / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp ht_r
          linarith
        dsimp only [M] at h3
        linarith
      · have hgt : δ / 2 < dot4 (x - c₀) v := by
          by_contra hle; exact hxS ⟨hx, not_lt.mp hle⟩
        have hbx : distSq4 x c₀ ≤ r := hball x hx
        have h1 : t * normSq4 v ≤ δ / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * normSq4 v)).mp ht_d
          linarith
        nlinarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
      let t := δ / (2 * normSq4 v)
      have ht_pos : 0 < t := by positivity
      refine ⟨t, ht_pos, fun x hx => ?_⟩
      rw [hshift x t]
      have hgt : δ / 2 < dot4 (x - c₀) v := by
        by_contra hle
        have : x ∈ S := ⟨hx, not_lt.mp hle⟩
        rw [hS_ne] at this
        exact this
      have hbx : distSq4 x c₀ ≤ r := hball x hx
      have h1 : t * normSq4 v = δ / 2 := by
        dsimp only [t]; field_simp
      nlinarith
  obtain ⟨t, _, ht⟩ := hex_t
  obtain ⟨x, hx, hge⟩ := hmin (c₀ + t • v)
  linarith [ht x hx]

/-- Carathéodory + compactness in `ℝ⁴`: any point in `closure (convexHull ℝ C)` for compact
    nonempty `C ⊆ ℝ⁴` is a convex combination of `5` points of `C`. -/
lemma mem_closure_convexHull_five {C : Set (Fin 4 → ℝ)} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) {c₀ : Fin 4 → ℝ} (hc₀ : c₀ ∈ closure (convexHull ℝ C)) :
    ∃ (P : Fin 5 → Fin 4 → ℝ) (w : Fin 5 → ℝ),
      (∀ i, P i ∈ C) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 5, w i = 1) ∧
      (∑ i : Fin 5, w i • P i = c₀) := by
  let Δ : Set (Fin 5 → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin 5, w i = 1 }
  let C5 : Set (Fin 5 → Fin 4 → ℝ) := Set.pi Set.univ (fun _ => C)
  let φ : (Fin 5 → ℝ) × (Fin 5 → Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun p => ∑ i : Fin 5, p.1 i • p.2 i
  have hΔ_cpt : IsCompact Δ := by
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed { w : Fin 5 → ℝ | ∀ i, 0 ≤ w i } := by
        have : { w : Fin 5 → ℝ | ∀ i, 0 ≤ w i } = ⋂ i : Fin 5, { w : Fin 5 → ℝ | 0 ≤ w i } := by
          ext w; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed { w : Fin 5 → ℝ | ∑ i : Fin 5, w i = 1 } :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    have hsub : Δ ⊆ Metric.closedBall 0 1 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 i)]
      calc w i ≤ ∑ j : Fin 5, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2
    exact (isCompact_closedBall (0 : Fin 5 → ℝ) 1).of_isClosed_subset hclosed hsub
  have hC5_cpt : IsCompact C5 := isCompact_univ_pi fun _ => hC_cpt
  have hφ_cont : Continuous φ := by
    dsimp only [φ]
    fun_prop
  have hH_cpt : IsCompact (φ '' (Δ ×ˢ C5)) := (hΔ_cpt.prod hC5_cpt).image hφ_cont
  -- Show convexHull ℝ C ⊆ φ '' (Δ ×ˢ C5) via Carathéodory
  have hsub : convexHull ℝ C ⊆ φ '' (Δ ×ˢ C5) := by
    intro y hy
    rw [convexHull_eq_union] at hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨t, ht_sub, ht_indep, hy_hull⟩ := hy
    rw [Finset.convexHull_eq] at hy_hull
    obtain ⟨u, hu_nn, hu_sum, hy_cm⟩ := hy_hull
    have hcard_le : t.card ≤ 5 := by
      have h1 := ht_indep.card_le_finrank_succ
      rw [Fintype.card_coe] at h1
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → Fin 4 → ℝ))) ≤
          Module.finrank ℝ (Fin 4 → ℝ) := Submodule.finrank_le _
      rw [Module.finrank_fin_fun] at h2
      omega
    obtain ⟨x_def, hx_def⟩ := hC_ne
    let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let P : Fin 5 → Fin 4 → ℝ := fun i =>
      if h : i.val < t.card then (e ⟨i.val, h⟩ : Fin 4 → ℝ) else x_def
    let w : Fin 5 → ℝ := fun i =>
      if h : i.val < t.card then u (e ⟨i.val, h⟩) else 0
    refine ⟨(w, P), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i
      dsimp only [w]
      split_ifs with h
      · exact hu_nn _ (e ⟨i.val, h⟩).2
      · exact le_rfl
    · have hsum_eq : ∑ i : Fin 5, w i = ∑ j : Fin t.card, u (e j) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin 5 => i.val < t.card)))]
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab
            exact Fin.ext (by simpa using congr_arg Fin.val hab)
          · intro j _
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩, ?_, ?_⟩
            · simp [j.isLt]
            · ext; rfl
          · intro i hi
            have hlt : i.val < t.card := (Finset.mem_filter.mp hi).2
            simp [w, hlt]
        · intro i _ hi
          have hnot : ¬ (i.val < t.card) := by simpa using hi
          simp [w, hnot]
      rw [hsum_eq, Equiv.sum_comp e (fun x : t => u x), Finset.sum_coe_sort t u, hu_sum]
    · intro i _
      dsimp only [P]
      split_ifs with h
      · exact ht_sub (e ⟨i.val, h⟩).2
      · exact hx_def
    · dsimp only [φ]
      have hcm_eq : ∑ i : Fin 5, w i • P i = ∑ j : Fin t.card, u (e j) • (e j : Fin 4 → ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun i : Fin 5 => i.val < t.card)))]
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab
            exact Fin.ext (by simpa using congr_arg Fin.val hab)
          · intro j _
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩, ?_, ?_⟩
            · simp [j.isLt]
            · ext; rfl
          · intro i hi
            have hlt : i.val < t.card := (Finset.mem_filter.mp hi).2
            simp [w, P, hlt]
        · intro i _ hi
          have hnot : ¬ (i.val < t.card) := by simpa using hi
          simp [w, hnot]
      rw [hcm_eq, Equiv.sum_comp e (fun x : t => u x • (x : Fin 4 → ℝ)),
          Finset.sum_coe_sort t (fun x => u x • x)]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hu_sum] at hy_cm
      simpa using hy_cm
  have hmem : c₀ ∈ φ '' (Δ ×ˢ C5) := closure_minimal hsub hH_cpt.isClosed hc₀
  obtain ⟨⟨w, P⟩, ⟨⟨hw_nn, hw_sum⟩, hP_mem⟩, hφ_eq⟩ := hmem
  exact ⟨P, w, fun i => hP_mem i (Set.mem_univ i), hw_nn, hw_sum, hφ_eq⟩

/-- **Existence of Minimal Enclosing Ball & Contact Hull (`exists_meb_contacts`):**
    For any nonempty set `K ⊆ ℝ⁴` of squared diameter `≤ 1`, there exist a center `c` and
    squared radius `r ∈ [0, 2/5]` enclosing `K` such that either `r = 0` or there exist
    `m ∈ {2, 3, 4, 5}` contacts `P₀, ..., P_{m-1} ∈ closure K` on `∂B(c, √r)` with strictly
    positive weights `wᵢ > 0`, `∑ wᵢ = 1`, `∑ wᵢ • (Pᵢ - c) = 0`. -/
theorem exists_meb_contacts (K : Set (Fin 4 → ℝ)) (hK_ne : K.Nonempty)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, distSq4 x y ≤ 1) :
    ∃ (c : Fin 4 → ℝ) (r : ℝ),
      0 ≤ r ∧ r ≤ 2 / 5 ∧
      (∀ x ∈ K, distSq4 x c ≤ r) ∧
      (r = 0 ∨
        ∃ (m : ℕ) (_ : 2 ≤ m) (_ : m ≤ 5) (P : Fin m → Fin 4 → ℝ) (w : Fin m → ℝ),
          (∀ i, P i ∈ closure K) ∧
          (∀ i, distSq4 (P i) c = r) ∧
          (∀ i j, distSq4 (P i) (P j) ≤ 1) ∧
          (∀ x ∈ K, ∀ i, distSq4 x (P i) ≤ 1) ∧
          (∀ i, 0 < w i) ∧
          (∑ i : Fin m, w i = 1) ∧
          (∑ i : Fin m, w i • (P i - c) = 0)) := by
  have hK'_ne : (closure K).Nonempty := hK_ne.closure
  have hK'_cpt : IsCompact (closure K) := isCompact_closure_of_diam_le_one hK_ne hK_diam
  have hK'_diam : ∀ x ∈ closure K, ∀ y ∈ closure K, distSq4 x y ≤ 1 :=
    closure_diam_le_one hK_diam
  obtain ⟨c, r, hr_nn, hball, hattains, hmin⟩ := exists_meb_center hK'_ne hK'_cpt hK'_diam
  let C : Set (Fin 4 → ℝ) := { x ∈ closure K | distSq4 x c = r }
  have hC_ne : C.Nonempty := hattains
  have hC_cpt : IsCompact C := by
    have hcont : Continuous (fun x => distSq4 x c) := continuous_distSq4_left c
    exact hK'_cpt.of_isClosed_subset
      (isClosed_closure.inter (isClosed_eq hcont continuous_const))
      (fun _ hx => hx.1)
  have hc_mem : c ∈ closure (convexHull ℝ C) :=
    center_mem_closure_convexHull_contacts hK'_cpt hr_nn hball hmin
  obtain ⟨P5, w5, hP5_C, hw5_nn, hw5_sum, hP5_bar⟩ :=
    mem_closure_convexHull_five hC_ne hC_cpt hc_mem
  -- Filter to strictly positive weights
  let s : Finset (Fin 5) := Finset.univ.filter (fun i => 0 < w5 i)
  let m : ℕ := s.card
  have hm_le5 : m ≤ 5 := by
    calc s.card ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_univ s
      _ = 5 := Fintype.card_fin 5
  have hs_sum : ∑ i ∈ s, w5 i = 1 := by
    rw [← hw5_sum]
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
    have hnot : ¬ (0 < w5 i) := by simpa [s] using hi
    linarith [hw5_nn i]
  have hs_bar : ∑ i ∈ s, w5 i • P5 i = c := by
    rw [← hP5_bar]
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
    have hnot : ¬ (0 < w5 i) := by simpa [s] using hi
    have h0 : w5 i = 0 := by linarith [hw5_nn i]
    simp [h0]
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hcard0 : s.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty] at hs_sum
    norm_num at hs_sum
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let P : Fin m → Fin 4 → ℝ := fun i => P5 (e i)
  let w : Fin m → ℝ := fun i => w5 (e i)
  have hw_pos : ∀ i, 0 < w i := fun i => (Finset.mem_filter.mp (e i).2).2
  have hw_nn : ∀ i, 0 ≤ w i := fun i => le_of_lt (hw_pos i)
  have hw_sum : ∑ i : Fin m, w i = 1 := by
    dsimp only [w]
    rw [Equiv.sum_comp e (fun x : s => w5 x), Finset.sum_coe_sort s w5]
    exact hs_sum
  have hP_bar : ∑ i : Fin m, w i • P i = c := by
    dsimp only [w, P]
    rw [Equiv.sum_comp e (fun x : s => w5 x • P5 x),
        Finset.sum_coe_sort s (fun x => w5 x • P5 x)]
    exact hs_bar
  have hP_zero : ∑ i : Fin m, w i • (P i - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hP_bar,
               sub_self]
  have hP_norm : ∀ i, normSq4 (P i - c) = r := fun i => by
    rw [normSq4_sub]; exact (hP5_C (e i)).2
  have hP_diam : ∀ i j, distSq4 (P i - c) (P j - c) ≤ 1 := fun i j => by
    rw [distSq4_sub_sub]
    exact hK'_diam _ (hP5_C (e i)).1 _ (hP5_C (e j)).1
  have hr_jung : r ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) :=
    jung_radius_le hm_pos (fun i => P i - c) w r hw_nn hw_sum hP_zero hP_norm hP_diam
  have hr_le : r ≤ 2 / 5 := by
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hm_r5 : (m : ℝ) ≤ 5 := by exact_mod_cast hm_le5
    have h1 : ((m : ℝ) - 1) / (2 * (m : ℝ)) ≤ 2 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hr_jung.trans h1
  refine ⟨c, r, hr_nn, hr_le, fun x hx => hball x (subset_closure hx), ?_⟩
  by_cases hm1 : m = 1
  · left
    have hle : r ≤ 0 := by
      rw [hm1] at hr_jung
      norm_num at hr_jung
      exact hr_jung
    linarith
  · right
    refine ⟨m, by omega, hm_le5, P, w,
      fun i => (hP5_C (e i)).1,
      fun i => (hP5_C (e i)).2,
      fun i j => hK'_diam _ (hP5_C (e i)).1 _ (hP5_C (e j)).1,
      fun x hx i => hK'_diam x (subset_closure hx) _ (hP5_C (e i)).1,
      hw_pos, hw_sum, hP_zero⟩

/-! ## Section 3: Top-Level Borsuk 4D Glue (`borsuk4_from_contacts`) -/

/-- Explicit Helmert orthonormal isometry `ℝ⁴ → H₀ ⊂ ℝ⁵`. -/
noncomputable def embedH0 (x : Fin 4 → ℝ) : Fin 5 → ℝ :=
  let a0 := x 0 / Real.sqrt 2
  let a1 := x 1 / Real.sqrt 6
  let a2 := x 2 / Real.sqrt 12
  let a3 := x 3 / Real.sqrt 20
  ![a0 + a1 + a2 + a3,
    -a0 + a1 + a2 + a3,
    -2 * a1 + a2 + a3,
    -3 * a2 + a3,
    -4 * a3]

lemma embedH0_H0 (x : Fin 4 → ℝ) : H0 (embedH0 x) := by
  unfold H0 embedH0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma embedH0_normSq5 (x : Fin 4 → ℝ) : normSq5 (embedH0 x) = normSq4 x := by
  unfold normSq5 normSq4 dot4 embedH0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  have hne6 : Real.sqrt 6 ≠ 0 := by positivity
  have hne12 : Real.sqrt 12 ≠ 0 := by positivity
  have hne20 : Real.sqrt 20 ≠ 0 := by positivity
  field_simp
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
             Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
             Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12),
             Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20)]
  ring

lemma embedH0_sub (x y : Fin 4 → ℝ) : embedH0 (x - y) = embedH0 x - embedH0 y := by
  ext i
  fin_cases i <;> (simp [embedH0]; ring)

lemma embedH0_distSq5 (x y : Fin 4 → ℝ) : distSq5 (embedH0 x) (embedH0 y) = distSq4 x y := by
  have h5 : distSq5 (embedH0 x) (embedH0 y) = normSq5 (embedH0 x - embedH0 y) := by
    unfold distSq5 normSq5; simp only [Pi.sub_apply]
  rw [h5, ← embedH0_sub, embedH0_normSq5, normSq4_sub]

/-- A set `S ⊆ ℝ⁴` admits a 5-part Borsuk cover if it is covered by 5 subsets, each with
    squared diameter uniformly bounded by some `d < 1`. -/
def HasBorsuk5Cover (S : Set (Fin 4 → ℝ)) : Prop :=
  ∃ (d : ℝ) (A : Fin 5 → Set (Fin 4 → ℝ)),
    d < 1 ∧
    (∀ x ∈ S, ∃ k : Fin 5, x ∈ A k) ∧
    (∀ k : Fin 5, ∀ x ∈ A k, ∀ y ∈ A k, distSq4 x y ≤ d)

lemma HasBorsuk5Cover.mono {S₁ S₂ : Set (Fin 4 → ℝ)} (hsub : S₁ ⊆ S₂)
    (h : HasBorsuk5Cover S₂) : HasBorsuk5Cover S₁ := by
  obtain ⟨d, A, hd, hcov, hdiam⟩ := h
  exact ⟨d, A, hd, fun x hx => hcov x (hsub hx), hdiam⟩

lemma HasBorsuk5Cover.of_translate {S : Set (Fin 4 → ℝ)} (c : Fin 4 → ℝ)
    (h : HasBorsuk5Cover ((fun x => x - c) '' S)) : HasBorsuk5Cover S := by
  obtain ⟨d, A, hd, hcov, hdiam⟩ := h
  refine ⟨d, fun k => { x | x - c ∈ A k }, hd, ?_, ?_⟩
  · intro x hx
    exact hcov (x - c) ⟨x, hx, rfl⟩
  · intro k x hx y hy
    rw [← distSq4_sub_sub x y c]
    exact hdiam k (x - c) hx (y - c) hy

/-- The contact hull `Hₘ(P) = B(0, √r) ∩ ⋂ᵢ B(Pᵢ, 1)` associated with `m` contacts `Pᵢ`. -/
def contactHull {m : ℕ} (P : Fin m → Fin 4 → ℝ) (r : ℝ) : Set (Fin 4 → ℝ) :=
  { x : Fin 4 → ℝ | normSq4 x ≤ r ∧ ∀ i : Fin m, distSq4 x (P i) ≤ 1 }

/-- Compactness upgrade: if a compact set `S` of squared diameter `≤ 1` is covered by 5 closed
    sets containing no unit-distance pair, then `S` admits a uniform `< 1` 5-part Borsuk cover. -/
lemma hasBorsuk5Cover_of_closed_no_unit_pair {S : Set (Fin 4 → ℝ)} (hS_cpt : IsCompact S)
    (hS_diam : ∀ x ∈ S, ∀ y ∈ S, distSq4 x y ≤ 1)
    (C : Fin 5 → Set (Fin 4 → ℝ))
    (hC_closed : ∀ k, IsClosed (C k))
    (hC_cov : ∀ x ∈ S, ∃ k, x ∈ C k)
    (hC_no1 : ∀ k, ∀ x ∈ S ∩ C k, ∀ y ∈ S ∩ C k, distSq4 x y ≠ 1) :
    HasBorsuk5Cover S := by
  have hpart : ∀ k : Fin 5, ∃ d : ℝ, d < 1 ∧
      ∀ x ∈ S ∩ C k, ∀ y ∈ S ∩ C k, distSq4 x y ≤ d := by
    intro k
    let T := S ∩ C k
    by_cases hT_ne : T.Nonempty
    · have hT_cpt : IsCompact T := hS_cpt.inter_right (hC_closed k)
      by_contra hno
      push Not at hno
      have hex : ∀ n : ℕ, ∃ x ∈ T, ∃ y ∈ T, 1 - 1 / ((n : ℝ) + 1) < distSq4 x y := by
        intro n
        have hlt : 1 - 1 / ((n : ℝ) + 1) < 1 := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        exact hno (1 - 1 / ((n : ℝ) + 1)) hlt
      choose x hxT y hyT hxy_gt using hex
      obtain ⟨x₀, hx₀T, φ, hφ_mono, hx_tend⟩ := hT_cpt.isSeqCompact hxT
      obtain ⟨y₀, hy₀T, ψ, hψ_mono, hy_tend⟩ :=
        hT_cpt.isSeqCompact (fun n => hyT (φ n))
      have hx_tend' : Filter.Tendsto (fun n => x (φ (ψ n))) Filter.atTop (nhds x₀) :=
        hx_tend.comp hψ_mono.tendsto_atTop
      have hcoord : ∀ i : Fin 4,
          Filter.Tendsto (fun n => (x (φ (ψ n)) i - y (φ (ψ n)) i) ^ 2) Filter.atTop
            (nhds ((x₀ i - y₀ i) ^ 2)) := fun i =>
        ((((continuous_apply i).tendsto x₀).comp hx_tend').sub
          (((continuous_apply i).tendsto y₀).comp hy_tend)).pow 2
      have hdist_tend : Filter.Tendsto (fun n => distSq4 (x (φ (ψ n))) (y (φ (ψ n)))) Filter.atTop
          (nhds (distSq4 x₀ y₀)) := by
        unfold distSq4
        exact (((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)
      have hge1 : 1 ≤ distSq4 x₀ y₀ := by
        have hlb_tend : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
          have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub h0
        have hlb_le : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) ≤ distSq4 (x (φ (ψ n))) (y (φ (ψ n))) := by
          intro n
          have hle_nat : n ≤ φ (ψ n) := (hψ_mono.id_le n).trans (hφ_mono.id_le (ψ n))
          have hle_r : (n : ℝ) + 1 ≤ (φ (ψ n) : ℝ) + 1 := by
            have : (n : ℝ) ≤ (φ (ψ n) : ℝ) := Nat.cast_le.mpr hle_nat
            linarith
          have hdiv : 1 / ((φ (ψ n) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hle_r
          linarith [hxy_gt (φ (ψ n))]
        exact le_of_tendsto_of_tendsto hlb_tend hdist_tend (Filter.Eventually.of_forall hlb_le)
      have hle1 : distSq4 x₀ y₀ ≤ 1 := hS_diam x₀ hx₀T.1 y₀ hy₀T.1
      exact hC_no1 k x₀ hx₀T y₀ hy₀T (le_antisymm hle1 hge1)
    · refine ⟨0, zero_lt_one, fun x hx => ?_⟩
      exact (hT_ne ⟨x, hx⟩).elim
  choose d hd_lt hd_le using hpart
  let dmax : ℝ := max (d 0) (max (d 1) (max (d 2) (max (d 3) (d 4))))
  have hdmax_lt : dmax < 1 := by
    dsimp only [dmax]
    exact max_lt (hd_lt 0) (max_lt (hd_lt 1) (max_lt (hd_lt 2) (max_lt (hd_lt 3) (hd_lt 4))))
  have hd_le_max : ∀ k : Fin 5, d k ≤ dmax := by
    intro k; dsimp only [dmax]
    fin_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)
  refine ⟨dmax, fun k => S ∩ C k, hdmax_lt, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := hC_cov x hx
    exact ⟨k, hx, hk⟩
  · intro k x hx y hy
    exact (hd_le k x hx y hy).trans (hd_le_max k)

/-- Small-radius discharge (`r < 3/10`) via `SmallRadius.borsuk4_small_radius` and `embedH0`. -/
lemma hasBorsuk5Cover_of_small_radius {K : Set (Fin 4 → ℝ)} {c : Fin 4 → ℝ} {r : ℝ}
    (hr : r < 3 / 10) (hball : ∀ x ∈ K, distSq4 x c ≤ r) :
    HasBorsuk5Cover K := by
  obtain ⟨P, hP_cov, hP_diam, hlt⟩ := borsuk4_small_radius r hr
  refine ⟨(10 / 3 : ℝ) * r, fun k => { x ∈ K | P k (embedH0 (x - c)) }, hlt, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := hP_cov (embedH0 (x - c)) (embedH0_H0 (x - c))
    exact ⟨k, hx, hk⟩
  · intro k x ⟨hxK, hxk⟩ y ⟨hyK, hyk⟩
    rw [← distSq4_sub_sub x y c, ← embedH0_distSq5]
    exact hP_diam k _ _ (embedH0_H0 _) (embedH0_H0 _)
      (by rw [embedH0_normSq5, normSq4_sub]; exact hball x hxK)
      (by rw [embedH0_normSq5, normSq4_sub]; exact hball y hyK)
      hxk hyk

/-- Large-radius discharge (`393/1000 ≤ r ≤ 2/5`, `m = 5`) via `LargeRadius.borsuk4_large_radius`. -/
lemma hasBorsuk5Cover_of_large_radius {K : Set (Fin 4 → ℝ)} (hK_ne : K.Nonempty)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, distSq4 x y ≤ 1)
    {c : Fin 4 → ℝ} {r : ℝ} (hr_lo : 393 / 1000 ≤ r) (hr_hi : r ≤ 2 / 5)
    (hball : ∀ x ∈ closure K, distSq4 x c ≤ r)
    (P : Fin 5 → Fin 4 → ℝ) (w : Fin 5 → ℝ)
    (hP_mem : ∀ i, P i ∈ closure K)
    (hP_norm : ∀ i, distSq4 (P i) c = r)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : Fin 5, w i = 1)
    (hzero : ∑ i : Fin 5, w i • (P i - c) = 0) :
    HasBorsuk5Cover K := by
  let P' : Fin 5 → Fin 4 → ℝ := fun i => P i - c
  let K'₀ : Set (Fin 4 → ℝ) := (fun x => x - c) '' closure K
  have hK'_cpt : IsCompact (closure K) := isCompact_closure_of_diam_le_one hK_ne hK_diam
  have hK'₀_cpt : IsCompact K'₀ :=
    hK'_cpt.image (continuous_id.sub continuous_const)
  have hK'_diam := closure_diam_le_one hK_diam
  have hK'₀_diam : ∀ x ∈ K'₀, ∀ y ∈ K'₀, distSq4 x y ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [distSq4_sub_sub]
    exact hK'_diam x hx y hy
  have hcov : HasBorsuk5Cover K'₀ := by
    refine hasBorsuk5Cover_of_closed_no_unit_pair hK'₀_cpt hK'₀_diam
      (fun k => { x | voronoiCell P' k x }) ?_ ?_ ?_
    · intro k
      have : { x : Fin 4 → ℝ | voronoiCell P' k x } =
          ⋂ j : Fin 5, { x : Fin 4 → ℝ | dot4 x (P' j) ≤ dot4 x (P' k) } := by
        ext x; simp [voronoiCell]
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_le (continuous_dot4_left (P' j)) (continuous_dot4_left (P' k))
    · intro x _
      exact exists_voronoiCell P' x
    · rintro k _ ⟨⟨x₀, hx₀, rfl⟩, hxk⟩ _ ⟨⟨y₀, hy₀, rfl⟩, hyk⟩
      exact borsuk4_large_radius P' w r hr_lo hr_hi hw_nn hw_sum
        ((sum_smul_eq_zero_iff P' w).mp hzero)
        (fun i => by dsimp only [P']; rw [normSq4_sub]; exact hP_norm i)
        (fun i j => by dsimp only [P']; rw [distSq4_sub_sub]; exact hK'_diam _ (hP_mem i) _ (hP_mem j))
        k (x₀ - c) (y₀ - c)
        (by rw [normSq4_sub]; exact hball x₀ hx₀)
        (by rw [normSq4_sub]; exact hball y₀ hy₀)
        (fun j => by dsimp only [P']; rw [distSq4_sub_sub]; exact hK'_diam x₀ hx₀ _ (hP_mem j))
        (fun j => by dsimp only [P']; rw [distSq4_sub_sub]; exact hK'_diam y₀ hy₀ _ (hP_mem j))
        hxk hyk
  have hsub : (fun x => x - c) '' K ⊆ K'₀ := Set.image_mono subset_closure
  exact (hcov.mono hsub).of_translate c

/-- **Top-Level Borsuk 4D Glue (`borsuk4_from_contacts`):**
    Discharging `r < 3/10` via `SmallRadius.borsuk4_small_radius` and `r ≥ 393/1000` via
    `LargeRadius.borsuk4_large_radius`, this reduces `HasBorsuk5Cover K` for any nonempty
    diameter-1 set `K ⊆ ℝ⁴` to partitioning `contactHull P r` for `m ∈ {3, 4, 5}` and
    `r ∈ [3/10, min((m - 1) / (2m), 393/1000))`. -/
theorem borsuk4_from_contacts
    (hMiddle : ∀ (m : ℕ), (m = 3 ∨ m = 4 ∨ m = 5) →
      ∀ (P : Fin m → Fin 4 → ℝ) (w : Fin m → ℝ) (r : ℝ),
        3 / 10 ≤ r → r ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) → r < 393 / 1000 →
        (∀ i, 0 < w i) → (∑ i : Fin m, w i = 1) → (∑ i : Fin m, w i • P i = 0) →
        (∀ i, normSq4 (P i) = r) → (∀ i j, distSq4 (P i) (P j) ≤ 1) →
        HasBorsuk5Cover (contactHull P r))
    (K : Set (Fin 4 → ℝ)) (hK_ne : K.Nonempty)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, distSq4 x y ≤ 1) :
    HasBorsuk5Cover K := by
  obtain ⟨c, r, hr_nn, hr_hi, hball, hcases⟩ := exists_meb_contacts K hK_ne hK_diam
  by_cases hr_small : r < 3 / 10
  · exact hasBorsuk5Cover_of_small_radius hr_small hball
  · push Not at hr_small
    rcases hcases with rfl | ⟨m, hm2, hm5, P, w, hP_mem, hP_norm, hP_diam, hK_P, hw_pos, hw_sum, hzero⟩
    · linarith
    · let P' : Fin m → Fin 4 → ℝ := fun i => P i - c
      have hP'_norm : ∀ i, normSq4 (P' i) = r := fun i => by
        dsimp only [P']; rw [normSq4_sub]; exact hP_norm i
      have hP'_diam : ∀ i j, distSq4 (P' i) (P' j) ≤ 1 := fun i j => by
        dsimp only [P']; rw [distSq4_sub_sub]; exact hP_diam i j
      have hr_jung : r ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) :=
        jung_radius_le (by omega) P' w r (fun i => le_of_lt (hw_pos i)) hw_sum hzero hP'_norm hP'_diam
      by_cases hr_large : 393 / 1000 ≤ r
      · -- r ≥ 393/1000 forces m = 5 via Jung's inequality
        have hm5_eq : m = 5 := by
          have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · norm_num at hr_jung; linarith
          · norm_num at hr_jung; linarith
          · norm_num at hr_jung; linarith
          · rfl
        subst hm5_eq
        have hball_cl : ∀ x ∈ closure K, distSq4 x c ≤ r :=
          closure_minimal (fun x hx => hball x hx)
            (isClosed_le (continuous_distSq4_left c) continuous_const)
        exact hasBorsuk5Cover_of_large_radius hK_ne hK_diam hr_large hr_hi hball_cl
          P w hP_mem hP_norm (fun i => le_of_lt (hw_pos i)) hw_sum hzero
      · push Not at hr_large
        have hm345 : m = 3 ∨ m = 4 ∨ m = 5 := by
          have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
          rcases this with rfl | h
          · norm_num at hr_jung; linarith
          · exact h
        have hcov_hull : HasBorsuk5Cover (contactHull P' r) :=
          hMiddle m hm345 P' w r hr_small hr_jung hr_large hw_pos hw_sum hzero hP'_norm hP'_diam
        have hsub : (fun x => x - c) '' K ⊆ contactHull P' r := by
          rintro _ ⟨x, hx, rfl⟩
          refine ⟨?_, fun i => ?_⟩
          · rw [normSq4_sub]; exact hball x hx
          · dsimp only [P']; rw [distSq4_sub_sub]; exact hK_P x hx i
        exact (hcov_hull.mono hsub).of_translate c

end Borsuk4D
