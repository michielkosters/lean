module

public import BanaszczykTransference.RigidityAndExtremals
public import BanaszczykTransference.SecondConeAnd4D

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### Part 1: Exact `V(A_5^2)` Covering–Trace Theorem -/

/-- The 5-dimensional zero-sum hyperplane `H_0 = { y ∈ ℝ^6 : ∑ y_k = 0 }`. -/
def IsInH0 (y : Fin 6 → ℝ) : Prop :=
  ∑ k : Fin 6, y k = 0

/-- Membership in the dual lattice `A_5^3 = H_0 ∩ (ℤ^6 ∪ (ℤ + 1/2)^6)`. -/
def IsInA53 (w : Fin 6 → ℝ) : Prop :=
  IsInH0 w ∧ IsInDnDual w

/-- Membership in the third 5D Voronoi perfect cone `V(A_5^2)` (up to `GL_5(ℤ)`):
there exist an injective linear map `M : ℝ^5 → H_0 ⊂ ℝ^6` carrying `ℤ^5` bijectively onto `A_5^3`
and `ℝ^5` onto `H_0`, together with nonnegative ray weights `p i j ≥ 0`, such that
`‖B x‖² = ∑_{0 ≤ i < j ≤ 5} p i j * ((M x)_i + (M x)_j)²`. -/
def IsInA52Cone (B : Matrix (Fin 5) (Fin 5) ℝ) : Prop :=
  ∃ (M : Matrix (Fin 6) (Fin 5) ℝ) (p : Fin 6 → Fin 6 → ℝ),
    Function.Injective M.mulVec ∧
    (∀ x : Fin 5 → ℝ, IsInH0 (M.mulVec x)) ∧
    (∀ i j : Fin 6, 0 ≤ p i j) ∧
    (∀ z : Fin 5 → ℤ, IsInA53 (M.mulVec (intCastVec z))) ∧
    (∀ w : Fin 6 → ℝ, IsInA53 w → ∃ z : Fin 5 → ℤ, M.mulVec (intCastVec z) = w) ∧
    (∀ y : Fin 6 → ℝ, IsInH0 y → ∃ x : Fin 5 → ℝ, M.mulVec x = y) ∧
    ∀ x : Fin 5 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ q ∈ upperPairs 6, p q.1 q.2 * (M.mulVec x q.1 + M.mulVec x q.2) ^ 2

/-- The reduced fundamental polytope `P_- ⊂ H_0` for `A_5^3` Voronoi reduction. -/
def IsInPminus (y : Fin 6 → ℝ) : Prop :=
  IsInH0 y ∧
  (∀ i j : Fin 6, i ≤ j → y j ≤ y i) ∧
  y 0 - y 5 ≤ 1 ∧
  y 0 + y 1 + y 2 ≤ 3 / 4 ∧
  y 0 + y 5 ≤ 0

/-! #### 1.1 Algebraic closure of `H_0`, `D_6^*`, and `A_5^3`, and closest lattice point -/

lemma IsInH0.zero : IsInH0 0 := by
  simp [IsInH0]

lemma IsInH0.add {u v : Fin 6 → ℝ} (hu : IsInH0 u) (hv : IsInH0 v) : IsInH0 (u + v) := by
  unfold IsInH0 at *
  simp [Finset.sum_add_distrib, hu, hv]

lemma IsInH0.sub {u v : Fin 6 → ℝ} (hu : IsInH0 u) (hv : IsInH0 v) : IsInH0 (u - v) := by
  unfold IsInH0 at *
  simp [Finset.sum_sub_distrib, hu, hv]

lemma IsInH0.neg {u : Fin 6 → ℝ} (hu : IsInH0 u) : IsInH0 (-u) := by
  unfold IsInH0 at *
  simp [hu]

lemma IsInH0.comp_perm {u : Fin 6 → ℝ} (hu : IsInH0 u) (σ : Equiv.Perm (Fin 6)) :
    IsInH0 (fun i => u (σ i)) := by
  unfold IsInH0 at *
  rw [Equiv.sum_comp σ u]
  exact hu

lemma IsInDnDual.zero {n : ℕ} : IsInDnDual (0 : Fin n → ℝ) :=
  Or.inl fun _ => ⟨0, by simp⟩

lemma IsInDnDual.neg {n : ℕ} {w : Fin n → ℝ} (hw : IsInDnDual w) : IsInDnDual (-w) := by
  rcases hw with hInt | hHalf
  · left; intro i; obtain ⟨k, hk⟩ := hInt i
    exact ⟨-k, by simp [hk]⟩
  · right; intro i; obtain ⟨k, hk⟩ := hHalf i
    refine ⟨-k - 1, ?_⟩
    simp only [Pi.neg_apply, hk]
    push_cast; ring

lemma IsInDnDual.add {n : ℕ} {u v : Fin n → ℝ} (hu : IsInDnDual u) (hv : IsInDnDual v) :
    IsInDnDual (u + v) := by
  rcases hu with huI | huH <;> rcases hv with hvI | hvH
  · left; intro i; obtain ⟨a, ha⟩ := huI i; obtain ⟨b, hb⟩ := hvI i
    exact ⟨a + b, by simp [ha, hb]⟩
  · right; intro i; obtain ⟨a, ha⟩ := huI i; obtain ⟨b, hb⟩ := hvH i
    refine ⟨a + b, ?_⟩; simp only [Pi.add_apply, ha, hb]; push_cast; ring
  · right; intro i; obtain ⟨a, ha⟩ := huH i; obtain ⟨b, hb⟩ := hvI i
    refine ⟨a + b, ?_⟩; simp only [Pi.add_apply, ha, hb]; push_cast; ring
  · left; intro i; obtain ⟨a, ha⟩ := huH i; obtain ⟨b, hb⟩ := hvH i
    refine ⟨a + b + 1, ?_⟩; simp only [Pi.add_apply, ha, hb]; push_cast; ring

lemma IsInDnDual.comp_perm {n : ℕ} {w : Fin n → ℝ} (hw : IsInDnDual w) (σ : Equiv.Perm (Fin n)) :
    IsInDnDual (fun i => w (σ i)) := by
  rcases hw with hInt | hHalf
  · left; intro i; exact hInt (σ i)
  · right; intro i; exact hHalf (σ i)

lemma IsInA53.zero : IsInA53 0 := ⟨IsInH0.zero, IsInDnDual.zero⟩

lemma IsInA53.add {u v : Fin 6 → ℝ} (hu : IsInA53 u) (hv : IsInA53 v) : IsInA53 (u + v) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

lemma IsInA53.neg {u : Fin 6 → ℝ} (hu : IsInA53 u) : IsInA53 (-u) :=
  ⟨hu.1.neg, hu.2.neg⟩

lemma IsInA53.comp_perm {u : Fin 6 → ℝ} (hu : IsInA53 u) (σ : Equiv.Perm (Fin 6)) :
    IsInA53 (fun i => u (σ i)) :=
  ⟨hu.1.comp_perm σ, hu.2.comp_perm σ⟩

private lemma exists_closest_A53 (y : Fin 6 → ℝ) :
    ∃ Wstar : Fin 6 → ℝ, IsInA53 Wstar ∧ ∀ w : Fin 6 → ℝ, IsInA53 w →
      sqNorm (y - Wstar) ≤ sqNorm (y - w) := by
  let toHalf : (Fin 6 → ℤ) → (Fin 6 → ℝ) := fun z i => (z i : ℝ) / 2
  have hrep : ∀ w : Fin 6 → ℝ, IsInDnDual w → ∃ z : Fin 6 → ℤ, toHalf z = w := by
    intro w hw
    rcases hw with hInt | hHalf
    · refine ⟨fun i => 2 * Classical.choose (hInt i), funext fun i => ?_⟩
      dsimp [toHalf]
      have hk := Classical.choose_spec (hInt i)
      push_cast; linarith
    · refine ⟨fun i => 2 * Classical.choose (hHalf i) + 1, funext fun i => ?_⟩
      dsimp [toHalf]
      have hk := Classical.choose_spec (hHalf i)
      push_cast; linarith
  let R : ℝ := sqNorm y
  let S : Set (Fin 6 → ℤ) := { z : Fin 6 → ℤ | IsInA53 (toHalf z) ∧ sqNorm (y - toHalf z) ≤ R }
  have hSfin : S.Finite := by
    let M : ℤ := ⌈Real.sqrt (16 * R)⌉
    have hsub : S ⊆ Set.pi Set.univ (fun _ : Fin 6 => Set.Icc (-M) M) := by
      intro z hz i _
      have hw : sqNorm (toHalf z) ≤ 4 * R := by
        have h1 : toHalf z = y - (y - toHalf z) := by abel
        rw [h1]
        have h2 := sqNorm_sub_le y (y - toHalf z)
        have h3 : sqNorm (y - toHalf z) ≤ R := hz.2
        dsimp [R] at *
        linarith
      have hi : ((z i : ℝ) / 2) ^ 2 ≤ 4 * R := le_trans (sq_le_sqNorm (toHalf z) i) hw
      have hzi : (z i : ℝ) ^ 2 ≤ 16 * R := by linarith
      have habs : |(z i : ℝ)| ≤ Real.sqrt (16 * R) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hzi
      have hleM : |(z i : ℝ)| ≤ (M : ℝ) := le_trans habs (Int.le_ceil _)
      rw [abs_le] at hleM
      exact ⟨by exact_mod_cast hleM.1, by exact_mod_cast hleM.2⟩
    exact (Set.Finite.pi fun _ => Set.finite_Icc (-M) M).subset hsub
  have h0S : (0 : Fin 6 → ℤ) ∈ S := by
    have h0 : toHalf 0 = 0 := by funext i; simp [toHalf]
    exact ⟨by rw [h0]; exact IsInA53.zero, by simp [h0, R]⟩
  let f : (Fin 6 → ℤ) → ℝ := fun z => sqNorm (y - toHalf z)
  have hFne : hSfin.toFinset.Nonempty := ⟨0, hSfin.mem_toFinset.mpr h0S⟩
  obtain ⟨z0, hz0F, hz0min⟩ := Finset.exists_min_image hSfin.toFinset f hFne
  have hz0S : z0 ∈ S := hSfin.mem_toFinset.mp hz0F
  refine ⟨toHalf z0, hz0S.1, fun w hw => ?_⟩
  obtain ⟨z, rfl⟩ := hrep w hw.2
  by_cases hle : sqNorm (y - toHalf z) ≤ R
  · exact hz0min z (hSfin.mem_toFinset.mpr ⟨hw, hle⟩)
  · exact le_trans hz0S.2 (le_of_not_ge hle)

private lemma exists_perm_antitone (r : Fin 6 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i j : Fin 6, i ≤ j → r (σ j) ≤ r (σ i) := by
  let Φ : Equiv.Perm (Fin 6) → ℝ := fun σ => ∑ i : Fin 6, (i.val : ℝ) * r (σ i)
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin 6))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ Φ hne
  refine ⟨σ, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hle : Φ σ ≤ Φ (σ * Equiv.swap i j) := hmin _ (Finset.mem_univ _)
    have hdiff : Φ (σ * Equiv.swap i j) - Φ σ =
        ((i.val : ℝ) - (j.val : ℝ)) * (r (σ j) - r (σ i)) := by
      dsimp [Φ]
      rw [← Finset.sum_sub_distrib]
      have hneij : i ≠ j := ne_of_lt hlt
      have hsub : ({i, j} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [hneij]), Finset.sum_singleton]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    have hneg : (i.val : ℝ) - (j.val : ℝ) < 0 := by
      have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hlt
      linarith
    nlinarith

/-- **Symmetry Reduction to `P_-`:**
For any `y ∈ H_0`, there exist `W* ∈ A_5^3`, a sign `s ∈ {1, -1}`, and a permutation
`τ ∈ S_6` such that `y'(i) = s * (y(τ i) - W*(τ i))` lies in the fundamental polytope `P_-`. -/
theorem exists_A53_reduced_Pminus {y : Fin 6 → ℝ} (hy : IsInH0 y) :
    ∃ (Wstar : Fin 6 → ℝ) (s : ℝ) (τ : Equiv.Perm (Fin 6)),
      IsInA53 Wstar ∧ (s = 1 ∨ s = -1) ∧
      IsInPminus (fun i => s * (y (τ i) - Wstar (τ i))) := by
  obtain ⟨Wstar, hWstar, hmin⟩ := exists_closest_A53 y
  let r : Fin 6 → ℝ := y - Wstar
  have hrH0 : IsInH0 r := hy.sub hWstar.1
  have hr_vor : ∀ v : Fin 6 → ℝ, IsInA53 v → 2 * dot r v ≤ sqNorm v := by
    intro v hv
    have hle := hmin (Wstar + v) (hWstar.add hv)
    have hsub : y - (Wstar + v) = r - v := by dsimp [r]; abel
    have hle' : sqNorm r ≤ sqNorm r - 2 * dot r v + sqNorm v := by
      rw [← sqNorm_sub r v, ← hsub]
      exact hle
    linarith
  obtain ⟨σ, hσ⟩ := exists_perm_antitone r
  let r1 : Fin 6 → ℝ := fun i => r (σ i)
  have hr1H0 : IsInH0 r1 := hrH0.comp_perm σ
  have hr1_vor : ∀ v : Fin 6 → ℝ, IsInA53 v → 2 * dot r1 v ≤ sqNorm v := by
    intro v hv
    let v' : Fin 6 → ℝ := fun i => v (σ⁻¹ i)
    have hv' : IsInA53 v' := hv.comp_perm σ⁻¹
    have hdot : dot r1 v = dot r v' := by
      unfold dot
      rw [← Equiv.sum_comp σ (fun i => r i * v' i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [r1, v']
    have hsq : sqNorm v' = sqNorm v := by
      unfold sqNorm
      exact Equiv.sum_comp σ⁻¹ (fun i => (v i) ^ 2)
    rw [hdot, ← hsq]
    exact hr_vor v' hv'
  -- Test `v1 = e_0 - e_5 ∈ A_5^3` to get `r1 0 - r1 5 ≤ 1`
  let v1 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, -1]
  have hv1 : IsInA53 v1 := by
    refine ⟨?_, Or.inl fun i => ?_⟩
    · unfold IsInH0; rw [Fin.sum_univ_six]; norm_num [v1]
    · fin_cases i
      · exact ⟨1, by simp [v1]⟩
      · exact ⟨0, by simp [v1]⟩
      · exact ⟨0, by simp [v1]⟩
      · exact ⟨0, by simp [v1]⟩
      · exact ⟨0, by simp [v1]⟩
      · exact ⟨-1, by simp [v1]⟩
  have hspan : r1 0 - r1 5 ≤ 1 := by
    have h := hr1_vor v1 hv1
    have hd : dot r1 v1 = r1 0 - r1 5 := by
      unfold dot; rw [Fin.sum_univ_six]; norm_num [v1]; ring
    have hs : sqNorm v1 = 2 := by
      unfold sqNorm; rw [Fin.sum_univ_six]; norm_num [v1]
    linarith
  -- Test `v2 = (1/2, 1/2, 1/2, -1/2, -1/2, -1/2) ∈ A_5^3` to get `r1 0 + r1 1 + r1 2 ≤ 3/4`
  let v2 : Fin 6 → ℝ := ![1/2, 1/2, 1/2, -1/2, -1/2, -1/2]
  have hv2 : IsInA53 v2 := by
    refine ⟨?_, Or.inr fun i => ?_⟩
    · unfold IsInH0; rw [Fin.sum_univ_six]; norm_num [v2]
    · fin_cases i
      · exact ⟨0, by norm_num [v2]⟩
      · exact ⟨0, by norm_num [v2]⟩
      · exact ⟨0, by norm_num [v2]⟩
      · exact ⟨-1, by norm_num [v2]⟩
      · exact ⟨-1, by norm_num [v2]⟩
      · exact ⟨-1, by norm_num [v2]⟩
  have htop3 : r1 0 + r1 1 + r1 2 ≤ 3 / 4 := by
    have h := hr1_vor v2 hv2
    have hsum1 : r1 0 + r1 1 + r1 2 + r1 3 + r1 4 + r1 5 = 0 := by
      unfold IsInH0 at hr1H0; rw [Fin.sum_univ_six] at hr1H0; exact hr1H0
    have hd : dot r1 v2 = r1 0 + r1 1 + r1 2 := by
      unfold dot; rw [Fin.sum_univ_six]; norm_num [v2]; linarith
    have hs : sqNorm v2 = 3 / 2 := by
      unfold sqNorm; rw [Fin.sum_univ_six]; norm_num [v2]
    linarith
  -- Flip sign & reverse order if `r1 0 + r1 5 > 0`
  by_cases hneg : r1 0 + r1 5 ≤ 0
  · refine ⟨Wstar, 1, σ, hWstar, Or.inl rfl, ?_⟩
    have heq : (fun i => (1 : ℝ) * (y (σ i) - Wstar (σ i))) = r1 := by
      funext i; simp [r1, r]
    rw [heq]
    exact ⟨hr1H0, hσ, hspan, htop3, hneg⟩
  · push Not at hneg
    let rev : Equiv.Perm (Fin 6) := Equiv.ofBijective ![5, 4, 3, 2, 1, 0] (by decide)
    have hrev_anti : ∀ i j : Fin 6, i ≤ j → rev j ≤ rev i := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [rev] at hij ⊢
    refine ⟨Wstar, -1, σ * rev, hWstar, Or.inr rfl, ?_⟩
    have heq : (fun i => (-1 : ℝ) * (y ((σ * rev) i) - Wstar ((σ * rev) i))) =
        fun i => -r1 (rev i) := by
      funext i; simp [r1, r, Equiv.Perm.mul_apply]
    rw [heq]
    have hsum1 : r1 0 + r1 1 + r1 2 + r1 3 + r1 4 + r1 5 = 0 := by
      unfold IsInH0 at hr1H0; rw [Fin.sum_univ_six] at hr1H0; exact hr1H0
    refine ⟨(hr1H0.comp_perm rev).neg, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hle := hσ (rev j) (rev i) (hrev_anti i j hij)
      linarith
    · change -r1 (rev 0) - -r1 (rev 5) ≤ 1
      have h0 : rev 0 = 5 := by decide
      have h5 : rev 5 = 0 := by decide
      rw [h0, h5]; linarith
    · change -r1 (rev 0) + -r1 (rev 1) + -r1 (rev 2) ≤ 3 / 4
      have h0 : rev 0 = 5 := by decide
      have h1 : rev 1 = 4 := by decide
      have h2 : rev 2 = 3 := by decide
      rw [h0, h1, h2]; linarith
    · change -r1 (rev 0) + -r1 (rev 5) ≤ 0
      have h0 : rev 0 = 5 := by decide
      have h5 : rev 5 = 0 := by decide
      rw [h0, h5]; linarith

/-! #### 1.2 Popoviciu variance bound & the 3-case rounding theorem on `P_-` -/

/-- One-line Popoviciu identity/bound: any distribution supported on `{a, a + 1}` with mean `μ`
has variance `(μ - a)(a + 1 - μ) = 1/4 - (μ - a - 1/2)² ≤ 1/4`. -/
private lemma popoviciu_unit_step {ι : Type*} [Fintype ι] (lam z : ι → ℝ) (a μ : ℝ)
    (hsum : ∑ m : ι, lam m = 1)
    (hmean : ∑ m : ι, lam m * z m = μ)
    (hsupp : ∀ m : ι, z m = a ∨ z m = a + 1) :
    ∑ m : ι, lam m * (μ - z m) ^ 2 ≤ 1 / 4 := by
  have hsq : ∀ m : ι, (μ - z m) ^ 2 = (μ ^ 2 - a * (a + 1)) + (2 * a + 1 - 2 * μ) * z m := by
    intro m
    rcases hsupp m with h | h <;> rw [h] <;> ring
  have hcalc : ∑ m : ι, lam m * (μ - z m) ^ 2 = 1 / 4 - (μ - a - 1 / 2) ^ 2 := by
    have hterm : ∀ m : ι, lam m * (μ - z m) ^ 2 =
        lam m * (μ ^ 2 - a * (a + 1)) + lam m * ((2 * a + 1 - 2 * μ) * z m) :=
      fun m => by rw [hsq m]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ m : ι, lam m * (μ ^ 2 - a * (a + 1)) = μ ^ 2 - a * (a + 1) := by
      rw [← Finset.sum_mul, hsum, one_mul]
    have h2 : ∑ m : ι, lam m * ((2 * a + 1 - 2 * μ) * z m) = (2 * a + 1 - 2 * μ) * μ := by
      have : ∀ m : ι, lam m * ((2 * a + 1 - 2 * μ) * z m) =
          (2 * a + 1 - 2 * μ) * (lam m * z m) := fun m => by ring
      simp_rw [this, ← Finset.mul_sum, hmean]
    rw [h1, h2]; ring
  rw [hcalc]
  nlinarith [sq_nonneg (μ - a - 1 / 2)]

private def vec6Z (a0 a1 a2 a3 a4 a5 : ℤ) : Fin 6 → ℤ := fun i =>
  match i.val with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

private lemma isInA53_of_halfInt (w : Fin 6 → ℤ)
    (hsum : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 0)
    (hpar : (∀ i : Fin 6, w i % 2 = 0) ∨ (∀ i : Fin 6, w i % 2 = 1)) :
    IsInA53 (fun i => (w i : ℝ) / 2) := by
  refine ⟨?_, ?_⟩
  · unfold IsInH0
    rw [Fin.sum_univ_six]
    have hR : (w 0 : ℝ) + w 1 + w 2 + w 3 + w 4 + w 5 = 0 := by exact_mod_cast hsum
    linarith
  · rcases hpar with hEven | hOdd
    · left; intro i
      refine ⟨w i / 2, ?_⟩
      have hdiv : 2 * (w i / 2) = w i := by have := hEven i; omega
      have hR : 2 * ((w i / 2 : ℤ) : ℝ) = (w i : ℝ) := by exact_mod_cast hdiv
      linarith
    · right; intro i
      refine ⟨w i / 2, ?_⟩
      have hdiv : 2 * (w i / 2) + 1 = w i := by have := hOdd i; omega
      have hR : 2 * ((w i / 2 : ℤ) : ℝ) + 1 = (w i : ℝ) := by exact_mod_cast hdiv
      linarith

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ m : Fin 10, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have huniv : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private def Wcase1Z2 : Fin 10 → Fin 6 → ℤ := fun m =>
  match m.val with
  | 1 => vec6Z 2 0 0 0 0 (-2)
  | 2 => vec6Z 0 2 0 0 0 (-2)
  | 3 => vec6Z 0 0 2 0 0 (-2)
  | 4 => vec6Z 0 0 0 2 0 (-2)
  | 5 => vec6Z 0 0 0 0 2 (-2)
  | _ => vec6Z 0 0 0 0 0 0

private lemma Wcase1Z2_sum : ∀ m : Fin 10,
    Wcase1Z2 m 0 + Wcase1Z2 m 1 + Wcase1Z2 m 2 + Wcase1Z2 m 3 + Wcase1Z2 m 4 + Wcase1Z2 m 5 = 0 := by
  decide
private lemma Wcase1Z2_par : ∀ m : Fin 10,
    (∀ i : Fin 6, Wcase1Z2 m i % 2 = 0) ∨ (∀ i : Fin 6, Wcase1Z2 m i % 2 = 1) := by decide
private lemma Wcase1Z2_step : ∀ i j : Fin 6, i < j →
    (∀ m : Fin 10, Wcase1Z2 m i + Wcase1Z2 m j = 0 ∨ Wcase1Z2 m i + Wcase1Z2 m j = 2) ∨
    (∀ m : Fin 10, Wcase1Z2 m i + Wcase1Z2 m j = -2 ∨ Wcase1Z2 m i + Wcase1Z2 m j = 0) := by decide

private def Wcase2Z2 : Fin 10 → Fin 6 → ℤ := fun m =>
  match m.val with
  | 1 => vec6Z 2 0 0 0 0 (-2)
  | 2 => vec6Z 0 2 0 0 0 (-2)
  | 3 => vec6Z 1 1 1 (-1) (-1) (-1)
  | 4 => vec6Z 1 1 (-1) 1 (-1) (-1)
  | 5 => vec6Z 1 1 (-1) (-1) 1 (-1)
  | _ => vec6Z 0 0 0 0 0 0

private lemma Wcase2Z2_sum : ∀ m : Fin 10,
    Wcase2Z2 m 0 + Wcase2Z2 m 1 + Wcase2Z2 m 2 + Wcase2Z2 m 3 + Wcase2Z2 m 4 + Wcase2Z2 m 5 = 0 := by
  decide
private lemma Wcase2Z2_par : ∀ m : Fin 10,
    (∀ i : Fin 6, Wcase2Z2 m i % 2 = 0) ∨ (∀ i : Fin 6, Wcase2Z2 m i % 2 = 1) := by decide
private lemma Wcase2Z2_step : ∀ i j : Fin 6, i < j →
    (∀ m : Fin 10, Wcase2Z2 m i + Wcase2Z2 m j = 0 ∨ Wcase2Z2 m i + Wcase2Z2 m j = 2) ∨
    (∀ m : Fin 10, Wcase2Z2 m i + Wcase2Z2 m j = -2 ∨ Wcase2Z2 m i + Wcase2Z2 m j = 0) := by decide

private def cCase3Z4 : Fin 6 → ℤ := vec6Z 1 1 1 1 (-1) (-3)

private def uCase3Z4 : Fin 5 → Fin 6 → ℤ := fun m =>
  match m.val with
  | 0 => vec6Z (-1) (-1) (-1) (-1) 1 3
  | 1 => vec6Z   3  (-1) (-1) (-1) 1 (-1)
  | 2 => vec6Z (-1)   3  (-1) (-1) 1 (-1)
  | 3 => vec6Z (-1) (-1)   3  (-1) 1 (-1)
  | _ => vec6Z (-1) (-1) (-1)   3  1 (-1)

private def Wcase3Z2 : Fin 10 → Fin 6 → ℤ := fun m k =>
  if h : m.val < 5 then (cCase3Z4 k + uCase3Z4 ⟨m.val, h⟩ k) / 2
  else (cCase3Z4 k - uCase3Z4 ⟨m.val - 5, by omega⟩ k) / 2

private lemma Wcase3Z2_sum : ∀ m : Fin 10,
    Wcase3Z2 m 0 + Wcase3Z2 m 1 + Wcase3Z2 m 2 + Wcase3Z2 m 3 + Wcase3Z2 m 4 + Wcase3Z2 m 5 = 0 := by
  decide
private lemma Wcase3Z2_par : ∀ m : Fin 10,
    (∀ i : Fin 6, Wcase3Z2 m i % 2 = 0) ∨ (∀ i : Fin 6, Wcase3Z2 m i % 2 = 1) := by decide
private lemma Wcase3Z2_pos_eq : ∀ (m : Fin 5) (k : Fin 6),
    2 * Wcase3Z2 ⟨m.val, by omega⟩ k = cCase3Z4 k + uCase3Z4 m k := by decide
private lemma Wcase3Z2_neg_eq : ∀ (m : Fin 5) (k : Fin 6),
    2 * Wcase3Z2 ⟨m.val + 5, by omega⟩ k = cCase3Z4 k - uCase3Z4 m k := by decide
private lemma uCase3Z4_dichot : ∀ i j : Fin 6, i < j →
    (∀ m : Fin 5, (uCase3Z4 m i + uCase3Z4 m j) ^ 2 = 4) ∨
    (∃ m0 : Fin 5, ∀ m : Fin 5, uCase3Z4 m i + uCase3Z4 m j = if m = m0 then 4 else 0) := by decide

/-- Consequences of `IsInPminus y`: `y 0 + y 1 ≤ 1`, `y 4 + y 5 ≥ -1`, `1 + y 5 ≥ 0`. -/
private lemma Pminus_props {y : Fin 6 → ℝ} (hy : IsInPminus y) :
    y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = 0 ∧
    y 0 + y 1 ≤ 1 ∧ -1 ≤ y 4 + y 5 ∧ 0 ≤ 1 + y 5 := by
  rcases hy with ⟨hH0, hmono, hspan, htop3, hneg⟩
  have hsum : y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = 0 := by
    unfold IsInH0 at hH0; rw [Fin.sum_univ_six] at hH0; exact hH0
  have h01 : y 1 ≤ y 0 := hmono 0 1 (by decide)
  have h12 : y 2 ≤ y 1 := hmono 1 2 (by decide)
  have h23 : y 3 ≤ y 2 := hmono 2 3 (by decide)
  have h34 : y 4 ≤ y 3 := hmono 3 4 (by decide)
  have h45 : y 5 ≤ y 4 := hmono 4 5 (by decide)
  refine ⟨hsum, by linarith, by linarith, by linarith⟩

/-- Case 1 (`0 ≤ y 4`): 5-simplex `D_1` rounding on `P_-`. -/
private lemma exists_A53_rounding_case1 {y : Fin 6 → ℝ} (hy : IsInPminus y) (hy4 : 0 ≤ y 4) :
    ∃ (W : Fin 10 → (Fin 6 → ℝ)) (lam : Fin 10 → ℝ),
      (∀ m, IsInA53 (W m)) ∧
      (∀ m, 0 ≤ lam m) ∧
      ∑ m : Fin 10, lam m = 1 ∧
      ∀ i j : Fin 6, i < j →
        ∑ m : Fin 10, lam m * ((y i - W m i) + (y j - W m j)) ^ 2 ≤ 1 / 4 := by
  obtain ⟨hsum, _, _, h1y5⟩ := Pminus_props hy
  have hmono := hy.2.1
  let W : Fin 10 → (Fin 6 → ℝ) := fun m i => (Wcase1Z2 m i : ℝ) / 2
  let lam : Fin 10 → ℝ := fun m =>
    match m.val with
    | 0 => 1 + y 5
    | 1 => y 0
    | 2 => y 1
    | 3 => y 2
    | 4 => y 3
    | 5 => y 4
    | _ => 0
  have hW_mem : ∀ m : Fin 10, IsInA53 (W m) :=
    fun m => isInA53_of_halfInt (Wcase1Z2 m) (Wcase1Z2_sum m) (Wcase1Z2_par m)
  have hlam_nn : ∀ m : Fin 10, 0 ≤ lam m := by
    intro m
    have h04 : y 4 ≤ y 0 := hmono 0 4 (by decide)
    have h14 : y 4 ≤ y 1 := hmono 1 4 (by decide)
    have h24 : y 4 ≤ y 2 := hmono 2 4 (by decide)
    have h34 : y 4 ≤ y 3 := hmono 3 4 (by decide)
    fin_cases m <;> simp [lam] <;> linarith
  have hlam_sum : ∑ m : Fin 10, lam m = 1 := by
    rw [sum_fin10]; simp [lam]; linarith
  have hmean : ∀ k : Fin 6, ∑ m : Fin 10, lam m * W m k = y k := by
    intro k
    rw [sum_fin10]
    fin_cases k <;> simp [lam, W, Wcase1Z2, vec6Z]
    linarith
  refine ⟨W, lam, hW_mem, hlam_nn, hlam_sum, fun i j hij => ?_⟩
  have hrew : ∀ m : Fin 10, (y i - W m i) + (y j - W m j) = (y i + y j) - (W m i + W m j) :=
    fun _ => by ring
  simp_rw [hrew]
  have hmean_pair : ∑ m : Fin 10, lam m * (W m i + W m j) = y i + y j := by
    simp_rw [mul_add, Finset.sum_add_distrib, hmean i, hmean j]
  rcases Wcase1Z2_step i j hij with h0 | h1
  · refine popoviciu_unit_step lam (fun m => W m i + W m j) 0 (y i + y j) hlam_sum hmean_pair
      fun m => ?_
    dsimp [W]
    rcases h0 m with hm | hm
    · left; have hR : (Wcase1Z2 m i : ℝ) + Wcase1Z2 m j = 0 := by exact_mod_cast hm
      linarith
    · right; have hR : (Wcase1Z2 m i : ℝ) + Wcase1Z2 m j = 2 := by exact_mod_cast hm
      linarith
  · refine popoviciu_unit_step lam (fun m => W m i + W m j) (-1) (y i + y j) hlam_sum hmean_pair
      fun m => ?_
    dsimp [W]
    rcases h1 m with hm | hm
    · left; have hR : (Wcase1Z2 m i : ℝ) + Wcase1Z2 m j = -2 := by exact_mod_cast hm
      linarith
    · right; have hR : (Wcase1Z2 m i : ℝ) + Wcase1Z2 m j = 0 := by exact_mod_cast hm
      linarith

/-- Case 2 (`y 4 < 0 ∧ y 2 + y 3 ≤ 0`): 5-simplex `D_7` rounding on `P_-`. -/
private lemma exists_A53_rounding_case2 {y : Fin 6 → ℝ} (hy : IsInPminus y)
    (hy23 : y 2 + y 3 ≤ 0) :
    ∃ (W : Fin 10 → (Fin 6 → ℝ)) (lam : Fin 10 → ℝ),
      (∀ m, IsInA53 (W m)) ∧
      (∀ m, 0 ≤ lam m) ∧
      ∑ m : Fin 10, lam m = 1 ∧
      ∀ i j : Fin 6, i < j →
        ∑ m : Fin 10, lam m * ((y i - W m i) + (y j - W m j)) ^ 2 ≤ 1 / 4 := by
  obtain ⟨hsum, hy01, _, _⟩ := Pminus_props hy
  have hmono := hy.2.1
  have hy05 := hy.2.2.2.2
  let W : Fin 10 → (Fin 6 → ℝ) := fun m i => (Wcase2Z2 m i : ℝ) / 2
  let lam : Fin 10 → ℝ := fun m =>
    match m.val with
    | 0 => 1 - y 0 - y 1
    | 1 => -(y 1 + y 5)
    | 2 => -(y 0 + y 5)
    | 3 => -(y 3 + y 4)
    | 4 => -(y 2 + y 4)
    | 5 => -(y 2 + y 3)
    | _ => 0
  have hW_mem : ∀ m : Fin 10, IsInA53 (W m) :=
    fun m => isInA53_of_halfInt (Wcase2Z2 m) (Wcase2Z2_sum m) (Wcase2Z2_par m)
  have hlam_nn : ∀ m : Fin 10, 0 ≤ lam m := by
    intro m
    have h01 : y 1 ≤ y 0 := hmono 0 1 (by decide)
    have h24 : y 4 ≤ y 2 := hmono 2 4 (by decide)
    have h34 : y 4 ≤ y 3 := hmono 3 4 (by decide)
    fin_cases m <;> simp [lam] <;> linarith
  have hlam_sum : ∑ m : Fin 10, lam m = 1 := by
    rw [sum_fin10]; simp [lam]; linarith
  have hmean : ∀ k : Fin 6, ∑ m : Fin 10, lam m * W m k = y k := by
    intro k
    rw [sum_fin10]
    fin_cases k <;> (simp [lam, W, Wcase2Z2, vec6Z]; linarith)
  refine ⟨W, lam, hW_mem, hlam_nn, hlam_sum, fun i j hij => ?_⟩
  have hrew : ∀ m : Fin 10, (y i - W m i) + (y j - W m j) = (y i + y j) - (W m i + W m j) :=
    fun _ => by ring
  simp_rw [hrew]
  have hmean_pair : ∑ m : Fin 10, lam m * (W m i + W m j) = y i + y j := by
    simp_rw [mul_add, Finset.sum_add_distrib, hmean i, hmean j]
  rcases Wcase2Z2_step i j hij with h0 | h1
  · refine popoviciu_unit_step lam (fun m => W m i + W m j) 0 (y i + y j) hlam_sum hmean_pair
      fun m => ?_
    dsimp [W]
    rcases h0 m with hm | hm
    · left; have hR : (Wcase2Z2 m i : ℝ) + Wcase2Z2 m j = 0 := by exact_mod_cast hm
      linarith
    · right; have hR : (Wcase2Z2 m i : ℝ) + Wcase2Z2 m j = 2 := by exact_mod_cast hm
      linarith
  · refine popoviciu_unit_step lam (fun m => W m i + W m j) (-1) (y i + y j) hlam_sum hmean_pair
      fun m => ?_
    dsimp [W]
    rcases h1 m with hm | hm
    · left; have hR : (Wcase2Z2 m i : ℝ) + Wcase2Z2 m j = -2 := by exact_mod_cast hm
      linarith
    · right; have hR : (Wcase2Z2 m i : ℝ) + Wcase2Z2 m j = 0 := by exact_mod_cast hm
      linarith

/-- Case 3 (`y 4 < 0 ∧ 0 < y 2 + y 3`): 5-cross-polytope `D_3` (10-point) rounding on `P_-`. -/
private lemma exists_A53_rounding_case3 {y : Fin 6 → ℝ} (hy : IsInPminus y)
    (hy4 : y 4 < 0) (hy23 : 0 < y 2 + y 3) :
    ∃ (W : Fin 10 → (Fin 6 → ℝ)) (lam : Fin 10 → ℝ),
      (∀ m, IsInA53 (W m)) ∧
      (∀ m, 0 ≤ lam m) ∧
      ∑ m : Fin 10, lam m = 1 ∧
      ∀ i j : Fin 6, i < j →
        ∑ m : Fin 10, lam m * ((y i - W m i) + (y j - W m j)) ^ 2 ≤ 1 / 4 := by
  obtain ⟨hsum, _, hy45, _⟩ := Pminus_props hy
  have hmono := hy.2.1
  have hy05 := hy.2.2.2.2
  let c : Fin 6 → ℝ := fun k => (cCase3Z4 k : ℝ) / 4
  let u : Fin 5 → (Fin 6 → ℝ) := fun m k => (uCase3Z4 m k : ℝ) / 4
  let t : Fin 5 → ℝ := fun m =>
    match m.val with
    | 0 => y 4 + y 5 + 1
    | 1 => y 0 + y 4
    | 2 => y 1 + y 4
    | 3 => y 2 + y 4
    | _ => y 3 + y 4
  have ht0_nn : 0 ≤ t 0 := by simp [t]; linarith
  have ht_l1 : ∑ m : Fin 5, |t m| ≤ 1 := by
    rw [Fin.sum_univ_five]
    have h0 : |t 0| = t 0 := abs_of_nonneg ht0_nn
    rw [h0]
    have h01 : y 1 ≤ y 0 := hmono 0 1 (by decide)
    have h12 : y 2 ≤ y 1 := hmono 1 2 (by decide)
    have h23 : y 3 ≤ y 2 := hmono 2 3 (by decide)
    have h34 : y 4 ≤ y 3 := hmono 3 4 (by decide)
    have h45 : y 5 ≤ y 4 := hmono 4 5 (by decide)
    simp [t]
    by_cases h4 : 0 ≤ y 3 + y 4
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg h4]
      linarith
    · push Not at h4
      by_cases h3 : 0 ≤ y 2 + y 4
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg h3, abs_of_neg h4]
        linarith
      · push Not at h3
        by_cases h2 : 0 ≤ y 1 + y 4
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg h2,
              abs_of_neg h3, abs_of_neg h4]
          linarith
        · push Not at h2
          by_cases h1 : 0 ≤ y 0 + y 4
          · rw [abs_of_nonneg h1, abs_of_neg h2, abs_of_neg h3, abs_of_neg h4]
            linarith
          · push Not at h1
            rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h3, abs_of_neg h4]
            linarith
  let s : ℝ := 1 - ∑ m : Fin 5, |t m|
  let D : ℝ := ∑ m : Fin 5, (|t m| - 1 / 2) ^ 2
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hD_sub_s : D - s = 1 / 4 + ∑ m : Fin 5, (t m) ^ 2 := by
    dsimp [D, s]
    have hexp : ∀ m : Fin 5, (|t m| - 1 / 2) ^ 2 = (t m) ^ 2 - |t m| + 1 / 4 := by
      intro m; rw [sub_sq, sq_abs]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hD_pos : 0 < D := by
    have hsq : 0 ≤ ∑ m : Fin 5, (t m) ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
    linarith
  have hs_div_D_le : s / D ≤ 1 := by
    rw [div_le_one hD_pos]
    have hsq : 0 ≤ ∑ m : Fin 5, (t m) ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
    linarith
  let α : Fin 5 → ℝ := fun m => (s / D) * (|t m| - 1 / 2) ^ 2
  have hα_nn : ∀ m : Fin 5, 0 ≤ α m := fun m =>
    mul_nonneg (div_nonneg hs_nn (le_of_lt hD_pos)) (sq_nonneg _)
  have hα_le : ∀ m : Fin 5, α m ≤ (|t m| - 1 / 2) ^ 2 := fun m => by
    dsimp [α]
    nlinarith [sq_nonneg (|t m| - 1 / 2)]
  have hα_sum : ∑ m : Fin 5, α m = s := by
    dsimp [α]
    rw [← Finset.mul_sum]
    change (s / D) * D = s
    exact div_mul_cancel₀ s (ne_of_gt hD_pos)
  let pPlus : Fin 5 → ℝ := fun m => max (t m) 0 + α m / 2
  let pMinus : Fin 5 → ℝ := fun m => max (-t m) 0 + α m / 2
  have hpPlus_nn : ∀ m : Fin 5, 0 ≤ pPlus m := fun m => by
    dsimp [pPlus]; linarith [le_max_right (t m) 0, hα_nn m]
  have hpMinus_nn : ∀ m : Fin 5, 0 ≤ pMinus m := fun m => by
    dsimp [pMinus]; linarith [le_max_right (-t m) 0, hα_nn m]
  have hp_add : ∀ m : Fin 5, pPlus m + pMinus m = |t m| + α m := by
    intro m; dsimp [pPlus, pMinus]
    by_cases h : 0 ≤ t m
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · push Not at h
      rw [max_eq_right (le_of_lt h), max_eq_left (by linarith), abs_of_neg h]; ring
  have hp_sub : ∀ m : Fin 5, pPlus m - pMinus m = t m := by
    intro m; dsimp [pPlus, pMinus]
    by_cases h : 0 ≤ t m
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · push Not at h
      rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  have hp_tot : ∑ m : Fin 5, (pPlus m + pMinus m) = 1 := by
    simp_rw [hp_add, Finset.sum_add_distrib, hα_sum]
    dsimp [s]; ring
  have hy_rep : ∀ k : Fin 6, c k + ∑ m : Fin 5, t m * u m k = y k := by
    intro k
    rw [Fin.sum_univ_five]
    fin_cases k <;> (simp [c, u, t, cCase3Z4, uCase3Z4, vec6Z]; linarith)
  -- Pack the 10 vertices `c + u m` (indices `0..4`) and `c - u m` (indices `5..9`)
  let W : Fin 10 → (Fin 6 → ℝ) := fun m k => (Wcase3Z2 m k : ℝ) / 2
  let lam : Fin 10 → ℝ := fun m =>
    if h : m.val < 5 then pPlus ⟨m.val, h⟩ else pMinus ⟨m.val - 5, by omega⟩
  have hsum10 : ∀ g : Fin 10 → ℝ,
      ∑ m : Fin 10, g m =
        ∑ m : Fin 5, (g ⟨m.val, by omega⟩ + g ⟨m.val + 5, by omega⟩) := by
    intro g
    rw [sum_fin10, Fin.sum_univ_five]
    change g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 =
      (g 0 + g 5) + (g 1 + g 6) + (g 2 + g 7) + (g 3 + g 8) + (g 4 + g 9)
    ring
  have hW_mem : ∀ m : Fin 10, IsInA53 (W m) :=
    fun m => isInA53_of_halfInt (Wcase3Z2 m) (Wcase3Z2_sum m) (Wcase3Z2_par m)
  have hlam_nn : ∀ m : Fin 10, 0 ≤ lam m := by
    intro m
    dsimp [lam]
    split_ifs with h
    · exact hpPlus_nn ⟨m.val, h⟩
    · exact hpMinus_nn ⟨m.val - 5, by omega⟩
  have hlam_sum : ∑ m : Fin 10, lam m = 1 := by
    rw [hsum10]
    have hterm : ∀ m : Fin 5, lam ⟨m.val, by omega⟩ + lam ⟨m.val + 5, by omega⟩ = pPlus m + pMinus m := by
      intro m
      have h1 : m.val < 5 := m.isLt
      have h2 : ¬ (m.val + 5 < 5) := by omega
      have h3 : (⟨m.val + 5 - 5, by omega⟩ : Fin 5) = m := Fin.ext (by dsimp; omega)
      simp only [lam, h1, h2, ↓reduceDIte, h3]
    simp_rw [hterm]
    exact hp_tot
  refine ⟨W, lam, hW_mem, hlam_nn, hlam_sum, fun i j hij => ?_⟩
  let δ : ℝ := (y i - c i) + (y j - c j)
  let v : Fin 5 → ℝ := fun m => u m i + u m j
  have hδ : ∑ m : Fin 5, t m * v m = δ := by
    dsimp [v, δ]
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith [hy_rep i, hy_rep j]
  have hvar_eq : ∑ m : Fin 10, lam m * ((y i - W m i) + (y j - W m j)) ^ 2 =
      (∑ m : Fin 5, (|t m| + α m) * (v m) ^ 2) - δ ^ 2 := by
    rw [hsum10]
    have hterm : ∀ m : Fin 5,
        lam ⟨m.val, by omega⟩ * ((y i - W ⟨m.val, by omega⟩ i) + (y j - W ⟨m.val, by omega⟩ j)) ^ 2 +
        lam ⟨m.val + 5, by omega⟩ * ((y i - W ⟨m.val + 5, by omega⟩ i) + (y j - W ⟨m.val + 5, by omega⟩ j)) ^ 2 =
        (pPlus m + pMinus m) * δ ^ 2 + (|t m| + α m) * (v m) ^ 2 - 2 * δ * (t m * v m) := by
      intro m
      have h1 : m.val < 5 := m.isLt
      have h2 : ¬ (m.val + 5 < 5) := by omega
      have h3 : (⟨m.val + 5 - 5, by omega⟩ : Fin 5) = m := Fin.ext (by dsimp; omega)
      have hWpos : ∀ k : Fin 6, W ⟨m.val, by omega⟩ k = c k + u m k := by
        intro k
        have hZ : 2 * (Wcase3Z2 ⟨m.val, by omega⟩ k : ℝ) = (cCase3Z4 k : ℝ) + uCase3Z4 m k := by
          exact_mod_cast Wcase3Z2_pos_eq m k
        dsimp [W, c, u]; linarith
      have hWneg : ∀ k : Fin 6, W ⟨m.val + 5, by omega⟩ k = c k - u m k := by
        intro k
        have hZ : 2 * (Wcase3Z2 ⟨m.val + 5, by omega⟩ k : ℝ) = (cCase3Z4 k : ℝ) - uCase3Z4 m k := by
          exact_mod_cast Wcase3Z2_neg_eq m k
        dsimp [W, c, u]; linarith
      have hLpos : lam ⟨m.val, by omega⟩ = pPlus m := by simp only [lam, h1, ↓reduceDIte]
      have hLneg : lam ⟨m.val + 5, by omega⟩ = pMinus m := by simp only [lam, h2, ↓reduceDIte, h3]
      rw [hWpos i, hWpos j, hWneg i, hWneg j, hLpos, hLneg]
      have h1' : (y i - (c i + u m i)) + (y j - (c j + u m j)) = δ - v m := by dsimp [δ, v]; ring
      have h2' : (y i - (c i - u m i)) + (y j - (c j - u m j)) = δ + v m := by dsimp [δ, v]; ring
      rw [h1', h2', ← hp_add m, ← hp_sub m]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hp_tot, hδ]
    ring
  rw [hvar_eq]
  -- Split into the 10 pairs with `4 ∉ {i, j}` (`v m ^ 2 = 1/4`) and 5 pairs with `4 ∈ {i, j}`
  have hpair_dichot :
      (∀ m : Fin 5, (v m) ^ 2 = 1 / 4) ∨
      (∃ m0 : Fin 5, ∀ m : Fin 5, v m = if m = m0 then 1 else 0) := by
    rcases uCase3Z4_dichot i j hij with hflat | ⟨m0, haxis⟩
    · left; intro m; dsimp [v, u]
      have hR : ((uCase3Z4 m i : ℝ) + uCase3Z4 m j) ^ 2 = 4 := by exact_mod_cast hflat m
      linarith [show ((uCase3Z4 m i : ℝ) / 4 + (uCase3Z4 m j : ℝ) / 4) ^ 2 =
        ((uCase3Z4 m i : ℝ) + uCase3Z4 m j) ^ 2 / 16 by ring]
    · right; refine ⟨m0, fun m => ?_⟩
      dsimp [v, u]
      have hm := haxis m
      split_ifs at hm ⊢
      · have hR : (uCase3Z4 m i : ℝ) + uCase3Z4 m j = 4 := by exact_mod_cast hm
        linarith
      · have hR : (uCase3Z4 m i : ℝ) + uCase3Z4 m j = 0 := by exact_mod_cast hm
        linarith
  rcases hpair_dichot with hflat | ⟨m0, haxis⟩
  · have hsum_v : ∑ m : Fin 5, (|t m| + α m) * (v m) ^ 2 = 1 / 4 := by
      simp_rw [hflat, ← Finset.sum_mul]
      have h1 : ∑ m : Fin 5, (|t m| + α m) = 1 := by
        simp_rw [← hp_add]; exact hp_tot
      rw [h1]; ring
    rw [hsum_v]
    nlinarith [sq_nonneg δ]
  · have hδ_eq : δ = t m0 := by
      rw [← hδ]
      simp_rw [haxis]
      rw [Finset.sum_eq_single m0]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ m0) h
    have hsum_v : ∑ m : Fin 5, (|t m| + α m) * (v m) ^ 2 = |t m0| + α m0 := by
      simp_rw [haxis]
      rw [Finset.sum_eq_single m0]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ m0) h
    rw [hsum_v, hδ_eq]
    have hle := hα_le m0
    have habs2 : |t m0| ^ 2 = (t m0) ^ 2 := sq_abs (t m0)
    nlinarith

/-- **Exhaustive 3-Case `A_5^3` Randomized Rounding on `P_-`:**
For every `y ∈ P_-`, there exist 10 lattice points `W m ∈ A_5^3` and convex weights `lam m ≥ 0`
(`∑ lam = 1`) such that for every pair `i < j`, `E[((y_i - W_i) + (y_j - W_j))²] ≤ 1/4`. -/
theorem exists_A53_rounding_var_le_quarter {y : Fin 6 → ℝ} (hy : IsInPminus y) :
    ∃ (W : Fin 10 → (Fin 6 → ℝ)) (lam : Fin 10 → ℝ),
      (∀ m, IsInA53 (W m)) ∧
      (∀ m, 0 ≤ lam m) ∧
      ∑ m : Fin 10, lam m = 1 ∧
      ∀ i j : Fin 6, i < j →
        ∑ m : Fin 10, lam m * ((y i - W m i) + (y j - W m j)) ^ 2 ≤ 1 / 4 := by
  by_cases hy4 : 0 ≤ y 4
  · exact exists_A53_rounding_case1 hy hy4
  · push Not at hy4
    by_cases hy23 : y 2 + y 3 ≤ 0
    · exact exists_A53_rounding_case2 hy hy23
    · push Not at hy23
      exact exists_A53_rounding_case3 hy hy4 hy23

/-- Global `A_5^3` randomized rounding for ANY `y ∈ H_0` (via symmetry reduction to `P_-`). -/
theorem exists_A53_rounding_H0 {y : Fin 6 → ℝ} (hy : IsInH0 y) :
    ∃ (W : Fin 10 → (Fin 6 → ℝ)) (lam : Fin 10 → ℝ),
      (∀ m, IsInA53 (W m)) ∧
      (∀ m, 0 ≤ lam m) ∧
      ∑ m : Fin 10, lam m = 1 ∧
      ∀ i j : Fin 6, i < j →
        ∑ m : Fin 10, lam m * ((y i - W m i) + (y j - W m j)) ^ 2 ≤ 1 / 4 := by
  obtain ⟨Wstar, s, τ, hWstar, hs, hy'⟩ := exists_A53_reduced_Pminus hy
  let y' : Fin 6 → ℝ := fun i => s * (y (τ i) - Wstar (τ i))
  obtain ⟨W', lam, hW'_mem, hlam_nn, hlam_sum, hvar'⟩ := exists_A53_rounding_var_le_quarter hy'
  let W : Fin 10 → (Fin 6 → ℝ) := fun m k => Wstar k + s * W' m (τ⁻¹ k)
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hW_mem : ∀ m : Fin 10, IsInA53 (W m) := by
    intro m
    have hperm : IsInA53 (fun k => W' m (τ⁻¹ k)) := (hW'_mem m).comp_perm τ⁻¹
    have hsmul : IsInA53 (fun k => s * W' m (τ⁻¹ k)) := by
      rcases hs with rfl | rfl
      · simpa using hperm
      · have hneg : (fun k => (-1 : ℝ) * W' m (τ⁻¹ k)) = -(fun k => W' m (τ⁻¹ k)) := by
          funext k; simp
        rw [hneg]
        exact hperm.neg
    exact hWstar.add hsmul
  refine ⟨W, lam, hW_mem, hlam_nn, hlam_sum, fun i j hij => ?_⟩
  have hne' : τ⁻¹ i ≠ τ⁻¹ j := fun h => ne_of_lt hij (τ⁻¹.injective h)
  have hsq_eq : ∀ m : Fin 10,
      ((y i - W m i) + (y j - W m j)) ^ 2 =
      ((y' (τ⁻¹ i) - W' m (τ⁻¹ i)) + (y' (τ⁻¹ j) - W' m (τ⁻¹ j))) ^ 2 := by
    intro m
    have hcoord : ∀ k : Fin 6, y k - W m k = s * (y' (τ⁻¹ k) - W' m (τ⁻¹ k)) := by
      intro k
      dsimp [W, y']
      simp only [Equiv.apply_symm_apply]
      calc y k - (Wstar k + s * W' m (τ⁻¹ k))
          = (s * s) * (y k - Wstar k) - s * W' m (τ⁻¹ k) := by rw [hs_sq, one_mul]; ring
        _ = s * (s * (y k - Wstar k) - W' m (τ⁻¹ k)) := by ring
    rw [hcoord i, hcoord j]
    have hfac : s * (y' (τ⁻¹ i) - W' m (τ⁻¹ i)) + s * (y' (τ⁻¹ j) - W' m (τ⁻¹ j)) =
        s * ((y' (τ⁻¹ i) - W' m (τ⁻¹ i)) + (y' (τ⁻¹ j) - W' m (τ⁻¹ j))) := by ring
    rw [hfac, mul_pow]
    have hs2 : s ^ 2 = 1 := by rw [sq, hs_sq]
    rw [hs2, one_mul]
  simp_rw [hsq_eq]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact hvar' (τ⁻¹ i) (τ⁻¹ j) hlt
  · have hcomm : ∀ m : Fin 10,
        ((y' (τ⁻¹ i) - W' m (τ⁻¹ i)) + (y' (τ⁻¹ j) - W' m (τ⁻¹ j))) ^ 2 =
        ((y' (τ⁻¹ j) - W' m (τ⁻¹ j)) + (y' (τ⁻¹ i) - W' m (τ⁻¹ i))) ^ 2 := fun _ => by ring
    simp_rw [hcomm]
    exact hvar' (τ⁻¹ j) (τ⁻¹ i) hgt

/-! #### 1.3 Primal, Dual, and Transference Theorems for `V(A_5^2)` and the 3 Cones in 5D -/

/-- Covering radius bound in the `A_5^2` Voronoi cone: `μ(Λ)² ≤ S / 4` where `S = ∑_{i < j} p i j`. -/
theorem A52Cone_coveringRadiusSq_le {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : IsUnit B.det)
    {M : Matrix (Fin 6) (Fin 5) ℝ} {p : Fin 6 → Fin 6 → ℝ}
    (hH0 : ∀ x : Fin 5 → ℝ, IsInH0 (M.mulVec x))
    (hnn : ∀ i j : Fin 6, 0 ≤ p i j)
    (hSurj : ∀ w : Fin 6 → ℝ, IsInA53 w → ∃ z : Fin 5 → ℤ, M.mulVec (intCastVec z) = w)
    (hQuad : ∀ x : Fin 5 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ q ∈ upperPairs 6, p q.1 q.2 * (M.mulVec x q.1 + M.mulVec x q.2) ^ 2) :
    coveringRadiusSq B ≤ (∑ q ∈ upperPairs 6, p q.1 q.2) / 4 := by
  rw [coveringRadiusSq_le_iff hB]
  intro t
  let x : Fin 5 → ℝ := B⁻¹.mulVec t
  have hBx : B.mulVec x = t := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  let y : Fin 6 → ℝ := M.mulVec x
  obtain ⟨W, lam, hW_mem, hlam_nn, hlam_sum, hvar⟩ := exists_A53_rounding_H0 (hH0 x)
  let z : Fin 10 → (Fin 5 → ℤ) := fun m => Classical.choose (hSurj (W m) (hW_mem m))
  have hz : ∀ m : Fin 10, M.mulVec (intCastVec (z m)) = W m :=
    fun m => Classical.choose_spec (hSurj (W m) (hW_mem m))
  have hsq : ∀ m : Fin 10,
      sqNorm (t - latticePoint B (z m)) =
        ∑ q ∈ upperPairs 6, p q.1 q.2 * ((y q.1 - W m q.1) + (y q.2 - W m q.2)) ^ 2 := by
    intro m
    have hdiff : t - latticePoint B (z m) = B.mulVec (x - intCastVec (z m)) := by
      rw [← hBx, latticePoint, Matrix.mulVec_sub]
    rw [hdiff, hQuad]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply, hz m]
  calc distSqToLattice B t
      = (∑ m : Fin 10, lam m) * distSqToLattice B t := by rw [hlam_sum, one_mul]
    _ = ∑ m : Fin 10, lam m * distSqToLattice B t := by rw [Finset.sum_mul]
    _ ≤ ∑ m : Fin 10, lam m * sqNorm (t - latticePoint B (z m)) :=
          Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (distSqToLattice_le B t (z m)) (hlam_nn m)
    _ = ∑ q ∈ upperPairs 6,
          p q.1 q.2 * ∑ m : Fin 10, lam m * ((y q.1 - W m q.1) + (y q.2 - W m q.2)) ^ 2 := by
          simp_rw [hsq, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ∑ q ∈ upperPairs 6, p q.1 q.2 * (1 / 4) :=
          Finset.sum_le_sum fun q hq =>
            mul_le_mul_of_nonneg_left (hvar q.1 q.2 (mem_upperPairs.mp hq)) (hnn q.1 q.2)
    _ = (∑ q ∈ upperPairs 6, p q.1 q.2) / 4 := by
          rw [← Finset.sum_mul]; ring

private lemma eq_of_symm_quad_eq' {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) (hC : Cᵀ = C) (h : ∀ x : Fin n → ℝ, dot x (A.mulVec x) = dot x (C.mulVec x)) :
    A = C := by
  have hsingle : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      dot (Pi.single i (1 : ℝ)) (M.mulVec (Pi.single j 1)) = M i j := by
    intro M i j
    simp [dot, Matrix.mulVec, dotProduct, Pi.single_apply]
  ext i j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  simp only [Matrix.mulVec_add, dot_add_left, dot_add_right, hsingle] at h1 h2 h3
  have hAij : A j i = A i j := by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply] using this
  have hCij : C j i = C i j := by
    have := congr_fun (congr_fun hC i) j
    simpa [Matrix.transpose_apply] using this
  linarith

/-- Dual shortest-vector bound in the `A_5^2` Voronoi cone via `rankOne_dualLambda1Sq_le`:
`0 < S` and `λ₁(Λ^*)² ≤ 5 / S`. -/
theorem A52Cone_dualLambda1Sq_le {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : IsUnit B.det)
    {M : Matrix (Fin 6) (Fin 5) ℝ} {p : Fin 6 → Fin 6 → ℝ}
    (hnn : ∀ i j : Fin 6, 0 ≤ p i j)
    (hMem : ∀ z : Fin 5 → ℤ, IsInA53 (M.mulVec (intCastVec z)))
    (hSurjH0 : ∀ y : Fin 6 → ℝ, IsInH0 y → ∃ x : Fin 5 → ℝ, M.mulVec x = y)
    (hQuad : ∀ x : Fin 5 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ q ∈ upperPairs 6, p q.1 q.2 * (M.mulVec x q.1 + M.mulVec x q.2) ^ 2) :
    0 < (∑ q ∈ upperPairs 6, p q.1 q.2) ∧
      lambda1Sq (dualBasis B) ≤ 5 / (∑ q ∈ upperPairs 6, p q.1 q.2) := by
  have hint : ∀ (i j : Fin 6) (k : Fin 5), ∃ m : ℤ, (m : ℝ) = M i k + M j k := by
    intro i j k
    have hcol := (hMem (Pi.single k 1)).2
    have hval : ∀ r : Fin 6, M.mulVec (intCastVec (Pi.single k 1)) r = M r k := by
      intro r
      simp [Matrix.mulVec, dotProduct, intCastVec, Pi.single_apply]
    rcases hcol with hInt | hHalf
    · obtain ⟨mi, hmi⟩ := hInt i
      obtain ⟨mj, hmj⟩ := hInt j
      rw [hval i] at hmi; rw [hval j] at hmj
      exact ⟨mi + mj, by rw [hmi, hmj]; push_cast; ring⟩
    · obtain ⟨mi, hmi⟩ := hHalf i
      obtain ⟨mj, hmj⟩ := hHalf j
      rw [hval i] at hmi; rw [hval j] at hmj
      exact ⟨mi + mj + 1, by rw [hmi, hmj]; push_cast; ring⟩
  let b : Fin 6 → Fin 6 → (Fin 5 → ℤ) := fun i j k => Classical.choose (hint i j k)
  have hb_eq : ∀ i j k, (b i j k : ℝ) = M i k + M j k :=
    fun i j k => Classical.choose_spec (hint i j k)
  have hdot : ∀ i j x, dot (intCastVec (b i j)) x = M.mulVec x i + M.mulVec x j := by
    intro i j x
    unfold dot intCastVec Matrix.mulVec dotProduct
    simp_rw [hb_eq, add_mul, Finset.sum_add_distrib]
  have hb_ne : ∀ {i j : Fin 6}, i ≠ j → b i j ≠ 0 := by
    intro i j hij h0
    have hex_k : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    obtain ⟨k, hki, hkj⟩ := hex_k
    let y : Fin 6 → ℝ := Pi.single i 1 - Pi.single k 1
    have hyH0 : IsInH0 y := by
      unfold IsInH0
      simp [y, Finset.sum_sub_distrib]
    obtain ⟨x, hx⟩ := hSurjH0 y hyH0
    have h1 := hdot i j x
    rw [h0, intCastVec_zero, dot_zero_left, hx] at h1
    simp [y, hki.symm, hij.symm, hkj.symm] at h1
  let ι := { q : Fin 6 × Fin 6 // q ∈ upperPairs 6 }
  let bRay : ι → (Fin 5 → ℤ) := fun r => b r.1.1 r.1.2
  let wRay : ι → ℝ := fun r => p r.1.1 r.1.2
  have hbRay_ne : ∀ r : ι, bRay r ≠ 0 := fun r => hb_ne (ne_of_lt (mem_upperPairs.mp r.2))
  have hwRay_nn : ∀ r : ι, 0 ≤ wRay r := fun r => hnn r.1.1 r.1.2
  have hsum_w : ∑ r : ι, wRay r = ∑ q ∈ upperPairs 6, p q.1 q.2 :=
    Finset.sum_coe_sort (upperPairs 6) (fun q => p q.1 q.2)
  have hgram : gram B =
      ∑ r : ι, wRay r • Matrix.vecMulVec (fun k => (bRay r k : ℝ)) (fun k => (bRay r k : ℝ)) := by
    refine eq_of_symm_quad_eq' ?_ ?_ ?_
    · simp [gram, Matrix.transpose_mul]
    · ext r s
      simp [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        mul_comm]
    · intro x
      rw [← sqNorm_mulVec_eq_dot_gram, hQuad x]
      have hvecMulVec_quad : ∀ (v : Fin 5 → ℝ),
          dot x ((Matrix.vecMulVec v v).mulVec x) = (dot v x) ^ 2 := by
        intro v
        unfold dot Matrix.mulVec dotProduct Matrix.vecMulVec
        simp only [Matrix.of_apply, sq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hmul_sum : (∑ r : ι,
            wRay r • Matrix.vecMulVec (fun k => (bRay r k : ℝ)) (fun k => (bRay r k : ℝ))).mulVec x =
          ∑ r : ι, wRay r • ((Matrix.vecMulVec (fun k => (bRay r k : ℝ))
            (fun k => (bRay r k : ℝ))).mulVec x) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul_sum, dot_sum_right]
      have hterm : ∀ r : ι,
          dot x (wRay r • (Matrix.vecMulVec (fun k => (bRay r k : ℝ))
            (fun k => (bRay r k : ℝ))).mulVec x) =
          wRay r * (dot (intCastVec (bRay r)) x) ^ 2 := by
        intro r
        rw [dot_smul_right, hvecMulVec_quad]; rfl
      simp_rw [hterm]
      rw [Finset.sum_coe_sort (upperPairs 6) (fun q => p q.1 q.2 * (dot (intCastVec (b q.1 q.2)) x) ^ 2)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hdot]
  have hres := rankOne_dualLambda1Sq_le (by omega) hB bRay hbRay_ne wRay hwRay_nn hgram
  rw [hsum_w] at hres
  norm_num at hres ⊢
  exact hres

/-- **Exact `V(A_5^2)` Transference Theorem:**
For every invertible 5D lattice basis `B ∈ V(A_5^2)`, `μ(Λ)² λ₁(Λ^*)² ≤ 5 / 4`. -/
theorem A52Cone_transference_le {B : Matrix (Fin 5) (Fin 5) ℝ}
    (hB : IsUnit B.det) (hA : IsInA52Cone B) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ 5 / 4 := by
  rcases hA with ⟨M, p, _, hH0, hnn, hMem, hSurj, hSurjH0, hQuad⟩
  have hcov := A52Cone_coveringRadiusSq_le hB hH0 hnn hSurj hQuad
  obtain ⟨hSpos, hlam⟩ := A52Cone_dualLambda1Sq_le hB hnn hMem hSurjH0 hQuad
  have hlamNN : 0 ≤ lambda1Sq (dualBasis B) := lambda1Sq_nonneg (by omega) (dualBasis B)
  let S : ℝ := ∑ q ∈ upperPairs 6, p q.1 q.2
  have hSpos' : 0 < S := hSpos
  calc coveringRadiusSq B * lambda1Sq (dualBasis B)
      ≤ (S / 4) * (5 / S) := mul_le_mul hcov hlam hlamNN (by positivity)
    _ = 5 / 4 := by field_simp [ne_of_gt hSpos']

/-- Transference product bound `μ(Λ) λ₁(Λ^*) ≤ √5 / 2` on `V(A_5^2)`. -/
theorem A52Cone_transferenceProduct_le {B : Matrix (Fin 5) (Fin 5) ℝ}
    (hB : IsUnit B.det) (hA : IsInA52Cone B) :
    transferenceProduct B ≤ Real.sqrt 5 / 2 := by
  unfold transferenceProduct
  have h := A52Cone_transference_le hB hA
  have h2 : Real.sqrt 5 / 2 = Real.sqrt (5 / 4) := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_le_sqrt h

/-- **5D Three-Cone Banaszczyk Transference Theorem:**
Every invertible 5D lattice in any of the three 5D Voronoi perfect cones
`V(A_5) ∪ V(D_5) ∪ V(A_5^2)` satisfies `μ(Λ)² λ₁(Λ^*)² ≤ 5 / 4`. -/
theorem banaszczyk_5D_of_three_cones {B : Matrix (Fin 5) (Fin 5) ℝ}
    (hB : IsUnit B.det)
    (hcone : IsVoronoiFirstKind B ∨ IsInDnCone B ∨ IsInA52Cone B) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ 5 / 4 := by
  rcases hcone with hV | hD | hA
  · have h := isVoronoiFirstKind_transference_le (by omega) hB hV
    norm_num at h; exact h
  · have h := DnCone_transference_le (by omega) hB hD
    norm_num at h; exact h
  · exact A52Cone_transference_le hB hA

/-- Transference product version of `banaszczyk_5D_of_three_cones`: `μ(Λ) λ₁(Λ^*) ≤ √5 / 2`. -/
theorem banaszczyk_transferenceProduct_5D_of_three_cones {B : Matrix (Fin 5) (Fin 5) ℝ}
    (hB : IsUnit B.det)
    (hcone : IsVoronoiFirstKind B ∨ IsInDnCone B ∨ IsInA52Cone B) :
    transferenceProduct B ≤ Real.sqrt 5 / 2 := by
  unfold transferenceProduct
  have h := banaszczyk_5D_of_three_cones hB hcone
  have h2 : Real.sqrt 5 / 2 = Real.sqrt (5 / 4) := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_le_sqrt h

/-- **5D Three-Cone Ellipsoidal Flatness Bound:**
Every `ℤ⁵`-free ellipsoid `A(B_2^5) + c` whose inverse `A⁻¹` lies in `V(A_5) ∪ V(D_5) ∪ V(A_5^2)`
has lattice width at most `√5`. -/
theorem ellipsoid_flatness_5D_of_three_cones {A : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : IsUnit A.det) {c : Fin 5 → ℝ} (hfree : IsIntFreeEllipsoid A c)
    (hcone : IsVoronoiFirstKind A⁻¹ ∨ IsInDnCone A⁻¹ ∨ IsInA52Cone A⁻¹) :
    ellipsoidLatticeWidth A ≤ Real.sqrt 5 := by
  have h1 := ellipsoidLatticeWidth_le_two_transference (by omega) hA hfree
  have h2 := banaszczyk_transferenceProduct_5D_of_three_cones (isUnit_det_inv hA) hcone
  linarith

/-! ### Part 2: Universal `n ≥ 6` Strict Lower Bound via `E_6 ⊕ ((√3/2)ℤ)^{n-6}` -/

/-- Block-diagonal direct sum `B_6 ⊕ c • I_{n-6}` on `Fin n` (for `6 ≤ n`). -/
def directSumDiag (B6 : Matrix (Fin 6) (Fin 6) ℝ) (c : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if hi : i.val < 6 then
      if hj : j.val < 6 then B6 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then c else 0

private lemma directSumDiag_transpose (B6 : Matrix (Fin 6) (Fin 6) ℝ) (c : ℝ) (n : ℕ) :
    (directSumDiag B6 c n)ᵀ = directSumDiag B6ᵀ c n := by
  ext i j
  simp only [Matrix.transpose_apply, directSumDiag]
  by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
  · simp [hi, hj]
  · simp [hi, hj]
    intro h; subst h; exact absurd hi hj
  · simp [hi, hj]
    intro h; subst h; exact absurd hj hi
  · simp [hi, hj, eq_comm]

private lemma sum_filter_lt6 {n : ℕ} (hn : 6 ≤ n) (f : Fin n → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < 6), f k =
      ∑ k : Fin 6, f (Fin.castLE hn k) := by
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ h
    exact Fin.ext (congr_arg (Fin.val : Fin 6 → ℕ) h)
  · intro k _
    refine ⟨Fin.castLE hn k, ?_, ?_⟩
    · simp [Fin.castLE, k.isLt]
    · ext; rfl
  · intro k _; rfl

private lemma directSumDiag_mul {n : ℕ} (hn : 6 ≤ n) (A6 B6 : Matrix (Fin 6) (Fin 6) ℝ)
    (a b : ℝ) :
    directSumDiag A6 a n * directSumDiag B6 b n = directSumDiag (A6 * B6) (a * b) n := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < 6
  · by_cases hj : j.val < 6
    · simp only [directSumDiag, hi, hj, ↓reduceDIte]
      rw [← Finset.sum_add_sum_compl (Finset.univ.filter (fun k : Fin n => k.val < 6))]
      have hzero : ∑ k ∈ (Finset.univ.filter (fun k : Fin n => k.val < 6))ᶜ,
          (if hk : k.val < 6 then A6 ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
          (if hk : k.val < 6 then B6 ⟨k.val, hk⟩ ⟨j.val, hj⟩ else if k = j then b else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hge : ¬ k.val < 6 := by
          simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact hk
        simp [hge]
      rw [hzero, add_zero, sum_filter_lt6 hn, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.castLE, k.isLt]
    · simp only [directSumDiag, hi, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < 6
      · simp [hk]
      · simp [hk]
  · by_cases hj : j.val < 6
    · simp only [directSumDiag, hi, hj, ↓reduceDIte]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : i = k
      · subst hki; simp [hi, hne]
      · simp [hki]
    · simp only [directSumDiag, hi, hj, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hki
        simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ i) h

private lemma directSumDiag_one (n : ℕ) :
    directSumDiag (1 : Matrix (Fin 6) (Fin 6) ℝ) 1 n = 1 := by
  ext i j
  simp only [directSumDiag, Matrix.one_apply]
  by_cases hi : i.val < 6
  · by_cases hj : j.val < 6
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin 6) ≠ ⟨j.val, hj⟩ :=
          fun h => hij (Fin.ext (congr_arg (Fin.val : Fin 6 → ℕ) h))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
  · simp [hi]

private lemma isUnit_det_directSumDiag {n : ℕ} (hn : 6 ≤ n)
    {B6 : Matrix (Fin 6) (Fin 6) ℝ} (hB6 : IsUnit B6.det) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (directSumDiag B6 c n).det := by
  have hmul : directSumDiag B6 c n * directSumDiag B6⁻¹ c⁻¹ n = 1 := by
    rw [directSumDiag_mul hn, Matrix.mul_nonsing_inv B6 hB6, mul_inv_cancel₀ hc, directSumDiag_one]
  have hdet : (directSumDiag B6 c n).det * (directSumDiag B6⁻¹ c⁻¹ n).det = 1 := by
    have := congr_arg Matrix.det hmul
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_exists_inv.mpr ⟨(directSumDiag B6⁻¹ c⁻¹ n).det, hdet⟩

private lemma dualBasis_directSumDiag {n : ℕ} (hn : 6 ≤ n)
    {B6 : Matrix (Fin 6) (Fin 6) ℝ} (hB6 : IsUnit B6.det) {c : ℝ} (hc : c ≠ 0) :
    dualBasis (directSumDiag B6 c n) = directSumDiag (dualBasis B6) c⁻¹ n := by
  unfold dualBasis
  rw [directSumDiag_transpose]
  refine Matrix.inv_eq_right_inv ?_
  rw [directSumDiag_mul hn, Matrix.mul_nonsing_inv B6ᵀ (isUnit_det_transpose hB6),
    mul_inv_cancel₀ hc, directSumDiag_one]

private lemma directSumDiag_mulVec_lt {n : ℕ} (hn : 6 ≤ n) (B6 : Matrix (Fin 6) (Fin 6) ℝ)
    (c : ℝ) (x : Fin n → ℝ) (i : Fin n) (hi : i.val < 6) :
    (directSumDiag B6 c n).mulVec x i =
      B6.mulVec (fun k : Fin 6 => x (Fin.castLE hn k)) ⟨i.val, hi⟩ := by
  simp only [Matrix.mulVec, dotProduct, directSumDiag, hi, ↓reduceDIte]
  have hsplit : ∑ k : Fin n, (if hk : k.val < 6 then B6 ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) * x k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < 6),
        (if hk : k.val < 6 then B6 ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) * x k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk]
  rw [hsplit, sum_filter_lt6 hn]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Fin.castLE, k.isLt]

private lemma directSumDiag_mulVec_ge {n : ℕ} (B6 : Matrix (Fin 6) (Fin 6) ℝ)
    (c : ℝ) (x : Fin n → ℝ) (i : Fin n) (hi : ¬ i.val < 6) :
    (directSumDiag B6 c n).mulVec x i = c * x i := by
  simp only [Matrix.mulVec, dotProduct, directSumDiag, hi, ↓reduceDIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma card_filter_lt6 {n : ℕ} (hn : 6 ≤ n) :
    (Finset.univ.filter (fun k : Fin n => k.val < 6)).card = 6 := by
  have h := sum_filter_lt6 hn (fun _ : Fin n => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- **Universal `n ≥ 6` Strict Transference Lower Bound (`E_6 ⊕ ((√3/2)ℤ)^{n-6}`):**
For every dimension `n ≥ 6`, there exists a full-rank `n`-dimensional lattice `Λ_n` satisfying
`μ(Λ_n)² λ₁(Λ_n^*)² ≥ n / 4 + 5 / 18` (hence `μ(Λ_n) λ₁(Λ_n^*) > √n / 2`), which therefore
lies outside both `V(A_n)` (Voronoi's first kind) and `V(D_n)`. -/
theorem exists_lattice_beats_sqrt_n_div_2 {n : ℕ} (hn : 6 ≤ n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      IsUnit B.det ∧
      (n : ℝ) / 4 + 5 / 18 ≤ coveringRadiusSq B * lambda1Sq (dualBasis B) ∧
      Real.sqrt (n : ℝ) / 2 < transferenceProduct B ∧
      ¬ IsVoronoiFirstKind B ∧
      ¬ IsInDnCone B := by
  obtain ⟨B6, hB6, hcov6, hlam6, _, _⟩ := E6_beats_sqrt_n_div_2
  let c : ℝ := Real.sqrt 3 / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hc_sq : c ^ 2 = 3 / 4 := by
    dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcinv_sq : (c⁻¹) ^ 2 = 4 / 3 := by
    rw [inv_pow, hc_sq]; norm_num
  let B : Matrix (Fin n) (Fin n) ℝ := directSumDiag B6 c n
  have hB : IsUnit B.det := isUnit_det_directSumDiag hn hB6 hc_ne
  have hdual : dualBasis B = directSumDiag (dualBasis B6) c⁻¹ n :=
    dualBasis_directSumDiag hn hB6 hc_ne
  let S6 : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < 6)
  have hS6_card : S6.card = 6 := card_filter_lt6 hn
  have hS6c_card : S6ᶜ.card = n - 6 := by
    have h := Finset.card_add_card_compl S6
    rw [Fintype.card_fin, hS6_card] at h
    omega
  -- 1. Dual shortest vector bound: `4 / 3 ≤ lambda1Sq (dualBasis B)`
  have hlam : (4 : ℝ) / 3 ≤ lambda1Sq (dualBasis B) := by
    rw [le_lambda1Sq_iff (by omega)]
    intro z hz
    let z6 : Fin 6 → ℤ := fun k => z (Fin.castLE hn k)
    have hsq_split : sqNorm (latticePoint (dualBasis B) z) =
        sqNorm (latticePoint (dualBasis B6) z6) +
        ∑ i ∈ S6ᶜ, (c⁻¹ * (z i : ℝ)) ^ 2 := by
      unfold sqNorm latticePoint
      rw [← Finset.sum_add_sum_compl S6, hdual]
      congr 1
      · rw [sum_filter_lt6 hn]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hlt : (Fin.castLE hn k).val < 6 := k.isLt
        rw [directSumDiag_mulVec_lt hn _ _ _ _ hlt]
        rfl
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hge : ¬ i.val < 6 := by
          simp only [Finset.mem_compl, S6, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi
        rw [directSumDiag_mulVec_ge _ _ _ _ hge]
        rfl
    rw [hsq_split]
    have hsum_nn : 0 ≤ ∑ i ∈ S6ᶜ, (c⁻¹ * (z i : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    by_cases hz6 : z6 ≠ 0
    · have h1 : (4 : ℝ) / 3 ≤ sqNorm (latticePoint (dualBasis B6) z6) :=
        le_trans hlam6 (lambda1Sq_le (dualBasis B6) hz6)
      linarith
    · push Not at hz6
      have hex : ∃ i : Fin n, z i ≠ 0 := by
        by_contra h; push Not at h; exact hz (funext h)
      obtain ⟨i, hi⟩ := hex
      have hiS6c : i ∈ S6ᶜ := by
        simp only [Finset.mem_compl, S6, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hlt
        have h0 : z6 ⟨i.val, hlt⟩ = 0 := congr_fun hz6 ⟨i.val, hlt⟩
        exact hi h0
      have hzi_sq : (1 : ℝ) ≤ (z i : ℝ) ^ 2 := by
        have h1 : (1 : ℤ) ≤ (z i) ^ 2 := by nlinarith [sq_pos_of_ne_zero hi]
        exact_mod_cast h1
      have hterm : (4 : ℝ) / 3 ≤ (c⁻¹ * (z i : ℝ)) ^ 2 := by
        rw [mul_pow, hcinv_sq]; nlinarith
      have hle_sum : (c⁻¹ * (z i : ℝ)) ^ 2 ≤ ∑ k ∈ S6ᶜ, (c⁻¹ * (z k : ℝ)) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin n => (c⁻¹ * (z k : ℝ)) ^ 2)
          (fun k _ => sq_nonneg _) hiS6c
      linarith [sqNorm_nonneg (latticePoint (dualBasis B6) z6)]
  -- 2. Covering radius bound: `4 / 3 + ((n : ℝ) - 6) * (3 / 16) ≤ coveringRadiusSq B`
  obtain ⟨t6, ht6⟩ := exists_deep_hole hB6
  let t : Fin n → ℝ := fun i => if hi : i.val < 6 then t6 ⟨i.val, hi⟩ else c / 2
  have hcov : (4 : ℝ) / 3 + ((n : ℝ) - 6) * (3 / 16) ≤ coveringRadiusSq B := by
    have hdist : (4 : ℝ) / 3 + ((n : ℝ) - 6) * (3 / 16) ≤ distSqToLattice B t := by
      rw [le_distSqToLattice_iff]
      intro z
      let z6 : Fin 6 → ℤ := fun k => z (Fin.castLE hn k)
      have hsq_split : sqNorm (t - latticePoint B z) =
          sqNorm (t6 - latticePoint B6 z6) +
          ∑ i ∈ S6ᶜ, (c / 2 - c * (z i : ℝ)) ^ 2 := by
        unfold sqNorm latticePoint
        rw [← Finset.sum_add_sum_compl S6]
        congr 1
        · rw [sum_filter_lt6 hn]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hlt : (Fin.castLE hn k).val < 6 := k.isLt
          simp only [Pi.sub_apply, t, hlt, ↓reduceDIte, B]
          rw [directSumDiag_mulVec_lt hn _ _ _ _ hlt]
          rfl
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hge : ¬ i.val < 6 := by
            simp only [Finset.mem_compl, S6, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact hi
          simp only [Pi.sub_apply, t, hge, ↓reduceDIte, B]
          rw [directSumDiag_mulVec_ge _ _ _ _ hge]
          rfl
      rw [hsq_split]
      have hpart1 : (4 : ℝ) / 3 ≤ sqNorm (t6 - latticePoint B6 z6) := by
        have h1 : distSqToLattice B6 t6 ≤ sqNorm (t6 - latticePoint B6 z6) :=
          distSqToLattice_le B6 t6 z6
        rw [ht6] at h1
        exact le_trans hcov6 h1
      have hpart2 : ((n : ℝ) - 6) * (3 / 16) ≤ ∑ i ∈ S6ᶜ, (c / 2 - c * (z i : ℝ)) ^ 2 := by
        have hcoord : ∀ i ∈ S6ᶜ, (3 : ℝ) / 16 ≤ (c / 2 - c * (z i : ℝ)) ^ 2 := by
          intro i _
          have hodd : (1 : ℤ) ≤ (1 - 2 * z i) ^ 2 := by
            have hne : 1 - 2 * z i ≠ 0 := by omega
            nlinarith [sq_pos_of_ne_zero hne]
          have hoddR : (1 : ℝ) ≤ (1 - 2 * (z i : ℝ)) ^ 2 := by exact_mod_cast hodd
          have hfac : (c / 2 - c * (z i : ℝ)) ^ 2 = c ^ 2 * (1 - 2 * (z i : ℝ)) ^ 2 / 4 := by ring
          rw [hfac, hc_sq]
          linarith
        calc ((n : ℝ) - 6) * (3 / 16)
            = ((n - 6 : ℕ) : ℝ) * (3 / 16) := by
                rw [Nat.cast_sub hn]; norm_num
          _ = ∑ _i ∈ S6ᶜ, ((3 : ℝ) / 16) := by
                rw [Finset.sum_const, hS6c_card, nsmul_eq_mul]
          _ ≤ ∑ i ∈ S6ᶜ, (c / 2 - c * (z i : ℝ)) ^ 2 := Finset.sum_le_sum hcoord
      linarith
    exact le_trans hdist (distSqToLattice_le_coveringRadiusSq hB t)
  -- 3. Combine product, strict `√n / 2` bound, and non-membership in `V(A_n)` and `V(D_n)`
  have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : (n : ℝ) / 4 + 5 / 18 ≤ coveringRadiusSq B * lambda1Sq (dualBasis B) := by
    have hmul : ((4 : ℝ) / 3 + ((n : ℝ) - 6) * (3 / 16)) * ((4 : ℝ) / 3) ≤
        coveringRadiusSq B * lambda1Sq (dualBasis B) :=
      mul_le_mul hcov hlam (by positivity) (by linarith [coveringRadiusSq_nonneg hB])
    linarith
  have hgt_sqrt : Real.sqrt (n : ℝ) / 2 < transferenceProduct B := by
    unfold transferenceProduct
    have h2 : Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hnotV : ¬ IsVoronoiFirstKind B := fun hV => by
    have hle := isVoronoiFirstKind_transference_le (by omega) hB hV
    linarith
  have hnotD : ¬ IsInDnCone B := fun hD => by
    have hle := DnCone_transference_le (by omega) hB hD
    linarith
  exact ⟨B, hB, hprod, hgt_sqrt, hnotV, hnotD⟩

/-- **Universal `n ≥ 6` Ellipsoidal Flatness Lower Bound (`Flt(B_2^n) > √n`):**
For every dimension `n ≥ 6`, there exists a `ℤ^n`-free ellipsoid `A(B_2^n) + c` whose
`ℤ^n`-lattice width strictly exceeds `√n`. -/
theorem exists_ellipsoid_flatness_gt_sqrt_n {n : ℕ} (hn : 6 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
      IsUnit A.det ∧
      IsIntFreeEllipsoid A c ∧
      Real.sqrt (n : ℝ) < ellipsoidLatticeWidth A := by
  obtain ⟨B, hB, hprod, hgt, _, _⟩ := exists_lattice_beats_sqrt_n_div_2 hn
  have hlamPos : 0 < lambda1Sq (dualBasis B) := lambda1Sq_pos (by omega) (isUnit_det_dualBasis hB)
  have hcovPos : 0 < coveringRadiusSq B := by
    by_contra h
    push Not at h
    have h0 : coveringRadiusSq B = 0 := le_antisymm h (coveringRadiusSq_nonneg hB)
    rw [h0, zero_mul] at hprod
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  let r : ℝ := Real.sqrt (coveringRadiusSq B)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hcovPos
  have hr_sq : r ^ 2 = coveringRadiusSq B := Real.sq_sqrt (le_of_lt hcovPos)
  let B' : Matrix (Fin n) (Fin n) ℝ := r⁻¹ • B
  have hB' : IsUnit B'.det := isUnit_det_smul (inv_ne_zero (ne_of_gt hr_pos)) hB
  let A : Matrix (Fin n) (Fin n) ℝ := B'⁻¹
  have hA : IsUnit A.det := isUnit_det_inv hB'
  have hAinv : A⁻¹ = B' := Matrix.nonsing_inv_nonsing_inv B' hB'
  obtain ⟨t0, ht0⟩ := exists_deep_hole hB
  let c : Fin n → ℝ := B⁻¹.mulVec t0
  have hfree : IsIntFreeEllipsoid A c := by
    rw [isIntFreeEllipsoid_iff_isLatticeFreeBall, hAinv]
    intro z
    have hAc : B'.mulVec c = r⁻¹ • t0 := by
      dsimp [B', c]
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
    have hdiff : B'.mulVec c - latticePoint B' z = r⁻¹ • (t0 - latticePoint B z) := by
      rw [hAc]
      dsimp [latticePoint, B']
      rw [Matrix.smul_mulVec, smul_sub]
    rw [hdiff, sqNorm_smul, inv_pow, hr_sq, one_pow]
    have hdist : coveringRadiusSq B ≤ sqNorm (t0 - latticePoint B z) := by
      rw [← ht0]; exact distSqToLattice_le B t0 z
    calc (1 : ℝ) = (coveringRadiusSq B)⁻¹ * coveringRadiusSq B := (inv_mul_cancel₀ (ne_of_gt hcovPos)).symm
      _ ≤ (coveringRadiusSq B)⁻¹ * sqNorm (t0 - latticePoint B z) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (le_of_lt hcovPos))
  have hwidth : ellipsoidLatticeWidth A = 2 * transferenceProduct B := by
    rw [ellipsoidLatticeWidth_eq (by omega) hA, hAinv]
    have hB'_sim : B' = r⁻¹ • (1 * B * (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) := by
      simp [B']
    have hdual' := dualBasis_of_similar (inv_pos.mpr hr_pos) (by simp)
      (by rw [Matrix.det_one]; exact isUnit_one) hB hB'_sim
    have h1invT : IsUnit ((1 : Matrix (Fin n) (Fin n) ℤ)⁻¹ᵀ).det := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Matrix.det_one]; exact isUnit_one.ringInverse
    have hlam' := lambda1Sq_of_similar (inv_pos.mpr (inv_pos.mpr hr_pos)) (by simp) h1invT hdual'
    rw [inv_inv, hr_sq] at hlam'
    rw [hlam']
    rfl
  refine ⟨A, c, hA, hfree, ?_⟩
  rw [hwidth]
  linarith

end BanaszczykTransference
