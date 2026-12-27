import Borsuk4D.JungReduction
import Mathlib.Order.Zorn

/-!
# Borsuk's Conjecture in ℝ⁴ — Constant-Width-1 Completion & Unit-Chord Geometry

Every nonempty set `K ⊆ ℝ⁴` of squared diameter `≤ 1` is contained in a diametrically maximal
(complete) set `W ⊇ K` of squared diameter `≤ 1` (by Zorn's Lemma). Any such `W` is compact,
and has **constant width 1** in every unit direction `v ∈ S³`: there exist `D₊, D₋ ∈ W` with
`D₊ - D₋ = v` lying on the two supporting hyperplanes orthogonal to `v`.

Immediate consequences for the Borsuk 4D reduction:
- `complete_hasBorsuk5Cover_of_superset`: `b₄(K) ≤ b₄(W)`, so Borsuk's conjecture in `ℝ⁴`
  reduces WLOG to diametrically maximal (constant-width-1) bodies `W`.
- `complete_med_radius_ge_half`: for any 2D coordinate projection `π(W) ⊆ D(c, ρ)`, we have
  `1/2 ≤ ρ` automatically (eliminating all `ρ < 1/2` regimes in `m = 3`).
- `complete_vertical_chord`: along `e₃` (the 4th coordinate), `W` always contains an exact
  vertical diameter `Q₊, Q₋ ∈ W` sharing the same first three coordinates with `Q₊ 3 - Q₋ 3 = 1`
  and `∀ y ∈ W, Q₋ 3 ≤ y 3 ∧ y 3 ≤ Q₊ 3` (eliminating `b - a` case-splitting in `m = 4`).
-/

namespace Borsuk4D

/-- A nonempty set `W ⊆ ℝ⁴` is diametrically maximal (complete) of diameter `1` if its
    squared diameter is `≤ 1` and no point outside `W` can be added without exceeding
    squared distance `1`. -/
def IsCompleteUnitSet (W : Set (Fin 4 → ℝ)) : Prop :=
  W.Nonempty ∧
  (∀ x ∈ W, ∀ y ∈ W, distSq4 x y ≤ 1) ∧
  (∀ z : Fin 4 → ℝ, (∀ y ∈ W, distSq4 z y ≤ 1) → z ∈ W)

/-- Cauchy–Schwarz inequality for `dot4` and `normSq4`. -/
private lemma cw_dot4_sq_le (u v : Fin 4 → ℝ) : (dot4 u v) ^ 2 ≤ normSq4 u * normSq4 v := by
  unfold normSq4
  unfold dot4
  have h :
      (u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3) *
        (v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3) -
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
      (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
             sq_nonneg (u 0 * v 3 - u 3 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1),
             sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]

/-- Theorem 1: Every nonempty diameter-1 set `K ⊆ ℝ⁴` is contained in a diametrically
    maximal (complete) unit-diameter set `W ⊇ K`, via Zorn's Lemma. -/
theorem exists_complete_superset (K : Set (Fin 4 → ℝ)) (hKne : K.Nonempty)
    (hKdiam : ∀ x ∈ K, ∀ y ∈ K, distSq4 x y ≤ 1) :
    ∃ W : Set (Fin 4 → ℝ), K ⊆ W ∧ IsCompleteUnitSet W := by
  let 𝒮 : Set (Set (Fin 4 → ℝ)) :=
    { S | K ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, distSq4 x y ≤ 1 }
  have hK_mem : K ∈ 𝒮 := ⟨Set.Subset.rfl, hKdiam⟩
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hc_sub hc_chain hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hc_ne
      exact (hc_sub hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · intro x hx y hy
      rcases Set.mem_sUnion.mp hx with ⟨s₁, hs₁, hxs₁⟩
      rcases Set.mem_sUnion.mp hy with ⟨s₂, hs₂, hys₂⟩
      rcases hc_chain.total hs₁ hs₂ with h12 | h21
      · exact (hc_sub hs₂).2 x (h12 hxs₁) y hys₂
      · exact (hc_sub hs₁).2 x hxs₁ y (h21 hys₂)
  obtain ⟨W, hKW, hW_max⟩ := zorn_subset_nonempty 𝒮 hchain K hK_mem
  have hW_mem : W ∈ 𝒮 := hW_max.prop
  refine ⟨W, hKW, hKne.mono hKW, hW_mem.2, ?_⟩
  intro z hz
  have h_ins_mem : insert z W ∈ 𝒮 := by
    refine ⟨hKW.trans (Set.subset_insert z W), ?_⟩
    intro a ha b hb
    rcases Set.mem_insert_iff.mp ha with rfl | haW <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbW
    · rw [distSq4_self]; norm_num
    · exact hz b hbW
    · rw [distSq4_comm]; exact hz a haW
    · exact hW_mem.2 a haW b hbW
  have h_eq : insert z W = W :=
    Set.Subset.antisymm (hW_max.le_of_ge h_ins_mem (Set.subset_insert z W))
      (Set.subset_insert z W)
  rw [← h_eq]
  exact Set.mem_insert z W

/-- Continuity of `z ↦ distSq4 z y`. -/
private lemma cw_continuous_distSq4_left (y : Fin 4 → ℝ) :
    Continuous (fun z : Fin 4 → ℝ => distSq4 z y) := by
  unfold distSq4
  fun_prop

/-- Continuity of `z ↦ dot4 z v`. -/
private lemma cw_continuous_dot4_left (v : Fin 4 → ℝ) :
    Continuous (fun z : Fin 4 → ℝ => dot4 z v) := by
  unfold dot4
  fun_prop

/-- Theorem 2: Any diametrically maximal unit-diameter set `W ⊆ ℝ⁴` is compact. -/
theorem complete_isCompact {W : Set (Fin 4 → ℝ)} (hW : IsCompleteUnitSet W) :
    IsCompact W := by
  rcases hW with ⟨⟨x₀, hx₀⟩, hWdiam, hWmax⟩
  have hW_closed : IsClosed W := by
    have hW_eq : W = ⋂ y ∈ W, { z : Fin 4 → ℝ | distSq4 z y ≤ 1 } := by
      ext z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hz y hy => hWdiam z hz y hy, fun h => hWmax z h⟩
    rw [hW_eq]
    exact isClosed_biInter fun y _ => isClosed_le (cw_continuous_distSq4_left y) continuous_const
  have hW_bdd : Bornology.IsBounded W := by
    refine (Metric.isBounded_closedBall (x := x₀) (r := 1)).subset ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    rw [Real.dist_eq]
    have hdz : distSq4 z x₀ ≤ 1 := hWdiam z hz x₀ hx₀
    unfold distSq4 at hdz
    have hi_sq : (z i - x₀ i) ^ 2 ≤ 1 := by
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (z 0 - x₀ 0), sq_nonneg (z 1 - x₀ 1),
                   sq_nonneg (z 2 - x₀ 2), sq_nonneg (z 3 - x₀ 3)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact Metric.isCompact_of_isClosed_isBounded hW_closed hW_bdd

/-- Theorem 3: For any diametrically maximal unit-diameter set `W ⊆ ℝ⁴` and any unit vector
    `v ∈ S³`, there exists `x ∈ W` maximizing `dot4 · v` on `W` such that `x - v ∈ W`. -/
theorem complete_exists_unit_chord {W : Set (Fin 4 → ℝ)} (hW : IsCompleteUnitSet W)
    (v : Fin 4 → ℝ) (hv : normSq4 v = 1) :
    ∃ x ∈ W, (∀ y ∈ W, dot4 y v ≤ dot4 x v) ∧ x - v ∈ W := by
  have hW_cpt : IsCompact W := complete_isCompact hW
  obtain ⟨x, hxW, hx_max⟩ :=
    hW_cpt.exists_isMaxOn hW.1 (cw_continuous_dot4_left v).continuousOn
  refine ⟨x, hxW, fun y hy => hx_max hy, ?_⟩
  apply hW.2.2 (x - v)
  intro y hyW
  by_contra h_gt
  push Not at h_gt
  let d : Fin 4 → ℝ := x - y
  have h_dv_nonneg : 0 ≤ dot4 d v := by
    have hxy : dot4 y v ≤ dot4 x v := hx_max hyW
    have hlin : dot4 d v = dot4 x v - dot4 y v := by
      change dot4 (x - y) v = dot4 x v - dot4 y v
      unfold dot4; simp only [Pi.sub_apply]; ring
    linarith
  have h_d_expand : distSq4 (x - v) y = normSq4 d - 2 * dot4 d v + normSq4 v := by
    change distSq4 (x - v) y = normSq4 (x - y) - 2 * dot4 (x - y) v + normSq4 v
    unfold distSq4 normSq4
    unfold dot4
    simp only [Pi.sub_apply]
    ring
  have h_gap : 2 * dot4 d v < normSq4 d := by linarith
  set δ : ℝ := (normSq4 d - 2 * dot4 d v) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set α : ℝ := dot4 d v + δ
  have hα : 0 < α := by dsimp only [α]; linarith
  set C : ℝ := normSq4 d + α ^ 2
  have hC : 0 < C := by dsimp only [C]; nlinarith [normSq4_nonneg d]
  set t : ℝ := min (1 / 2) (δ / C)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ hC)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_div : t ≤ δ / C := min_le_right _ _
  have htC_le : t * C ≤ δ := (le_div_iff₀ hC).mp ht_le_div
  set s : ℝ := t * α
  have hs_nonneg : 0 ≤ s := mul_nonneg ht_pos.le hα.le
  let m : Fin 4 → ℝ := (1 - t) • x + t • y
  let p : Fin 4 → ℝ := m + s • v
  -- Show p ∈ W via completeness
  have hpW : p ∈ W := by
    apply hW.2.2 p
    intro q hqW
    rw [distSq4_comm]
    have hqx : distSq4 q x ≤ 1 := hW.2.1 q hqW x hxW
    have hqy : distSq4 q y ≤ 1 := hW.2.1 q hqW y hyW
    have h_var :
        distSq4 q m + t * (1 - t) * normSq4 d =
        (1 - t) * distSq4 q x + t * distSq4 q y := by
      change distSq4 q ((1 - t) • x + t • y) + t * (1 - t) * normSq4 (x - y) =
        (1 - t) * distSq4 q x + t * distSq4 q y
      unfold distSq4 normSq4
      unfold dot4
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hqm_le : distSq4 q m ≤ 1 - t * (1 - t) * normSq4 d := by nlinarith
    have hqm_le1 : distSq4 q m ≤ 1 := by
      have hprod : 0 ≤ t * (1 - t) * normSq4 d :=
        mul_nonneg (mul_nonneg ht_pos.le (by linarith)) (normSq4_nonneg d)
      linarith
    have hcs : (dot4 (q - m) v) ^ 2 ≤ 1 := by
      have h1 := cw_dot4_sq_le (q - m) v
      rw [normSq4_sub, hv, mul_one] at h1
      linarith
    have h_inner : -1 ≤ dot4 (q - m) v := by nlinarith
    have hqp_exp :
        distSq4 q p = distSq4 q m - 2 * s * dot4 (q - m) v + s ^ 2 * normSq4 v := by
      change distSq4 q (m + s • v) = distSq4 q m - 2 * s * dot4 (q - m) v + s ^ 2 * normSq4 v
      unfold distSq4 normSq4
      unfold dot4
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have h_alg :
        -t * (1 - t) * normSq4 d + 2 * s + s ^ 2 = -2 * δ * t + C * t ^ 2 := by
      dsimp only [s, C, α, δ]
      ring
    nlinarith [mul_le_mul_of_nonneg_left htC_le ht_pos.le]
  -- Contradiction: dot4 p v > dot4 x v
  have hp_gt : dot4 x v < dot4 p v := by
    have hp_dot : dot4 p v = dot4 x v + t * δ := by
      change dot4 (((1 - t) • x + t • y) + s • v) v = dot4 x v + t * δ
      have h1 : dot4 (((1 - t) • x + t • y) + s • v) v =
          (1 - t) * dot4 x v + t * dot4 y v + s * normSq4 v := by
        unfold normSq4
        unfold dot4
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h2 : dot4 d v = dot4 x v - dot4 y v := by
        change dot4 (x - y) v = dot4 x v - dot4 y v
        unfold dot4; simp only [Pi.sub_apply]; ring
      rw [h1, hv]
      dsimp only [s, α]
      rw [h2]
      ring
    nlinarith
  have hp_le : dot4 p v ≤ dot4 x v := hx_max hpW
  linarith

/-- Corollary 4a (Constant Width 1): Every diametrically maximal unit-diameter set `W ⊆ ℝ⁴`
    admits an exact unit chord `D₊ - D₋ = v` in every unit direction `v ∈ S³`, lying on the
    two parallel supporting hyperplanes orthogonal to `v`. -/
theorem complete_width_one {W : Set (Fin 4 → ℝ)} (hW : IsCompleteUnitSet W)
    (v : Fin 4 → ℝ) (hv : normSq4 v = 1) :
    ∃ D_plus ∈ W, ∃ D_minus ∈ W,
      D_plus - D_minus = v ∧
      ∀ y ∈ W, dot4 D_minus v ≤ dot4 y v ∧ dot4 y v ≤ dot4 D_plus v := by
  obtain ⟨x, hxW, hx_max, hxvW⟩ := complete_exists_unit_chord hW v hv
  refine ⟨x, hxW, x - v, hxvW, ?_, ?_⟩
  · ext i; simp only [Pi.sub_apply]; ring
  · intro y hyW
    refine ⟨?_, hx_max y hyW⟩
    have hcs : (dot4 (x - y) v) ^ 2 ≤ 1 := by
      have h1 := cw_dot4_sq_le (x - y) v
      rw [normSq4_sub, hv, mul_one] at h1
      linarith [hW.2.1 x hxW y hyW]
    have h_le1 : dot4 (x - y) v ≤ 1 := by nlinarith
    have h_diff : dot4 (x - y) v = dot4 x v - dot4 y v := by
      unfold dot4; simp only [Pi.sub_apply]; ring
    have h_minus : dot4 (x - v) v = dot4 x v - normSq4 v := by
      unfold normSq4; unfold dot4; simp only [Pi.sub_apply]; ring
    linarith

/-- Corollary 4b: Borsuk 5-cover transfers downwards from any superset `W ⊇ K`. -/
theorem complete_hasBorsuk5Cover_of_superset {K W : Set (Fin 4 → ℝ)}
    (hsub : K ⊆ W) (hW : HasBorsuk5Cover W) : HasBorsuk5Cover K :=
  hW.mono hsub

/-- Corollary 4c (Eliminates all `ρ < 1/2` regimes in `m = 3`):
    If `W` is diametrically maximal of diameter 1 and its projection onto the last two
    coordinates `(x 2, x 3)` lies in the disk `D((c₂, c₃), ρ)` (`ρ ≥ 0`), then `1/2 ≤ ρ`. -/
theorem complete_med_radius_ge_half {W : Set (Fin 4 → ℝ)} (hW : IsCompleteUnitSet W)
    (c2 c3 ρ : ℝ) (hρ : 0 ≤ ρ)
    (hproj : ∀ x ∈ W, (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ ρ ^ 2) :
    (1 / 2 : ℝ) ≤ ρ := by
  let v : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hv : normSq4 v = 1 := by
    unfold normSq4 dot4
    simp [v]
  obtain ⟨D_plus, hDpW, D_minus, hDmW, hdiff, _⟩ := complete_width_one hW v hv
  have h_gap : D_plus 2 - D_minus 2 = 1 := by
    have h2 := congr_fun hdiff 2
    simpa [v, Pi.sub_apply] using h2
  have hp := hproj D_plus hDpW
  have hm := hproj D_minus hDmW
  have h1 : (D_plus 2 - c2) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg (D_plus 3 - c3)]
  have h2 : (D_minus 2 - c2) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg (D_minus 3 - c3)]
  have h_id :
      ((D_plus 2 - c2) - (D_minus 2 - c2)) ^ 2 +
      ((D_plus 2 - c2) + (D_minus 2 - c2)) ^ 2 =
      2 * (D_plus 2 - c2) ^ 2 + 2 * (D_minus 2 - c2) ^ 2 := by ring
  nlinarith [sq_nonneg ((D_plus 2 - c2) + (D_minus 2 - c2))]

/-- Bonus Corollary (Eliminates `b - a` case-splitting in `m = 4`):
    Along the 4th coordinate `e₃`, `W` always contains an exact vertical diameter
    `Q₊, Q₋ ∈ W` with identical first 3 coordinates, `Q₊ 3 - Q₋ 3 = 1`, and
    `∀ y ∈ W, Q₋ 3 ≤ y 3 ∧ y 3 ≤ Q₊ 3`. -/
theorem complete_vertical_chord {W : Set (Fin 4 → ℝ)} (hW : IsCompleteUnitSet W) :
    ∃ Q_plus ∈ W, ∃ Q_minus ∈ W,
      Q_plus 0 = Q_minus 0 ∧ Q_plus 1 = Q_minus 1 ∧ Q_plus 2 = Q_minus 2 ∧
      Q_plus 3 - Q_minus 3 = 1 ∧
      ∀ y ∈ W, Q_minus 3 ≤ y 3 ∧ y 3 ≤ Q_plus 3 := by
  let v : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hv : normSq4 v = 1 := by
    unfold normSq4 dot4
    simp [v]
  obtain ⟨D_plus, hDpW, D_minus, hDmW, hdiff, hsupp⟩ := complete_width_one hW v hv
  refine ⟨D_plus, hDpW, D_minus, hDmW, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := congr_fun hdiff 0; simp [v, Pi.sub_apply] at h0; linarith
  · have h1 := congr_fun hdiff 1; simp [v, Pi.sub_apply] at h1; linarith
  · have h2 := congr_fun hdiff 2; simp [v, Pi.sub_apply] at h2; linarith
  · have h3 := congr_fun hdiff 3; simpa [v, Pi.sub_apply] using h3
  · intro y hyW
    have h := hsupp y hyW
    unfold dot4 at h
    simpa [v] using h

#print axioms exists_complete_superset
#print axioms complete_isCompact
#print axioms complete_exists_unit_chord
#print axioms complete_width_one
#print axioms complete_hasBorsuk5Cover_of_superset
#print axioms complete_med_radius_ge_half
#print axioms complete_vertical_chord

end Borsuk4D
