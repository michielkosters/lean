import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stable Lattices, Dual Basis, and Theta Functions

This file defines:
- Euclidean inner product `dot` and squared norm `sqNorm` on `Fin n → ℝ`
- Dual basis `dualBasis B := B⁻¹ᵀ`
- Sublattice squared covolume `subDetSq B M`
- Stability predicates `IsStable` and `IsStrictlyStable`
- Elementary shortest-vector bounds and duality invariance (`isStable_dualBasis`,
  `isStrictlyStable_dualBasis`)
- Lattice theta function `theta`, cubic theta function `thetaZn`, and second moment `M2`.
-/

open scoped BigOperators Matrix

namespace StableTheta

/-! ### Euclidean inner product and squared norm -/

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  dot x x

lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_add_left {n : ℕ} (x y z : Fin n → ℝ) :
    dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_right {n : ℕ} (x y z : Fin n → ℝ) :
    dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_neg_left {n : ℕ} (x y : Fin n → ℝ) : dot (-x) y = -dot x y := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) :
    dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_zero_left {n : ℕ} (y : Fin n → ℝ) : dot 0 y = 0 := by
  simp [dot]

lemma dot_zero_right {n : ℕ} (x : Fin n → ℝ) : dot x 0 = 0 := by
  simp [dot]

lemma sqNorm_eq_sum_sq {n : ℕ} (x : Fin n → ℝ) :
    sqNorm x = ∑ i : Fin n, (x i) ^ 2 := by
  simp only [sqNorm, dot, sq]

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x := by
  rw [sqNorm_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma sqNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : sqNorm x = 0 ↔ x = 0 := by
  rw [sqNorm_eq_sum_sq]
  constructor
  · intro h
    funext i
    have hi : (x i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j => (x j) ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp

lemma sqNorm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < sqNorm x :=
  lt_of_le_of_ne (sqNorm_nonneg x) (Ne.symm (mt (sqNorm_eq_zero_iff x).mp hx))

lemma sqNorm_neg {n : ℕ} (x : Fin n → ℝ) : sqNorm (-x) = sqNorm x := by
  simp [sqNorm_eq_sum_sq]

lemma sqNorm_add {n : ℕ} (x y : Fin n → ℝ) :
    sqNorm (x + y) = sqNorm x + 2 * dot x y + sqNorm y := by
  simp only [sqNorm, dot_add_left, dot_add_right, dot_comm y x]
  ring

lemma dot_mulVec_eq_dot_vecMul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    dot (A.mulVec x) y = dot x (Aᵀ.mulVec y) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ i : Fin m, (∑ j : Fin n, A i j * x j) * y i
        = ∑ i : Fin m, ∑ j : Fin n, A i j * x j * y i := by
          congr 1; ext i; rw [Finset.sum_mul]
    _ = ∑ j : Fin n, ∑ i : Fin m, A i j * x j * y i := Finset.sum_comm
    _ = ∑ j : Fin n, x j * ∑ i : Fin m, A i j * y i := by
          congr 1; ext j; rw [Finset.mul_sum]; congr 1; ext i; ring

/-! ### Dual basis and sublattice covolumes -/

/-- Dual lattice basis matrix `B⁻¹ᵀ`. -/
noncomputable def dualBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  B⁻¹ᵀ

lemma det_dualBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (dualBasis B).det = B.det⁻¹ := by
  simp [dualBasis, Matrix.det_transpose, Matrix.det_nonsing_inv]

lemma abs_det_dualBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    |(dualBasis B).det| = |B.det|⁻¹ := by
  rw [det_dualBasis, abs_inv]

lemma dualBasis_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    (dualBasis B).det ≠ 0 := by
  rw [det_dualBasis]
  exact inv_ne_zero hB

lemma dualBasis_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    dualBasis (dualBasis B) = B := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  simp only [dualBasis]
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.nonsing_inv_nonsing_inv B hunit]

lemma transpose_mul_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    Bᵀ * dualBasis B = 1 := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  rw [dualBasis, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul B hunit, Matrix.transpose_one]

lemma dot_mulVec_dualBasis_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (x y : Fin n → ℝ) :
    dot (B.mulVec x) ((dualBasis B).mulVec y) = dot x y := by
  rw [dot_mulVec_eq_dot_vecMul, Matrix.mulVec_mulVec, transpose_mul_dualBasis hB, Matrix.one_mulVec]

/-- Squared covolume of the rank-`k` sublattice generated by the columns of `B * M`. -/
def subDetSq {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin k) ℤ) : ℝ :=
  ((B * M.map (Int.cast : ℤ → ℝ))ᵀ * (B * M.map (Int.cast : ℤ → ℝ))).det

/-- A unimodular lattice with basis `B` is *stable* if every nontrivial sublattice has covolume ≥ 1. -/
def IsStable (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  |B.det| = 1 ∧
    ∀ (k : ℕ), 1 ≤ k → k < n → ∀ (M : Matrix (Fin n) (Fin k) ℤ),
      subDetSq B M ≠ 0 → 1 ≤ subDetSq B M

/-- A unimodular lattice with basis `B` is *strictly stable* if every proper nontrivial sublattice
has covolume > 1. -/
def IsStrictlyStable (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  |B.det| = 1 ∧
    ∀ (k : ℕ), 1 ≤ k → k < n → ∀ (M : Matrix (Fin n) (Fin k) ℤ),
      subDetSq B M ≠ 0 → 1 < subDetSq B M

lemma IsStrictlyStable.isStable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsStrictlyStable n B) : IsStable n B :=
  ⟨h.1, fun k hk1 hkn M hM => le_of_lt (h.2 k hk1 hkn M hM)⟩

lemma IsStable.det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (h : IsStable n B) :
    B.det ≠ 0 := by
  intro h0
  have := h.1
  rw [h0, abs_zero] at this
  exact zero_ne_one this

/-! ### Shortest-vector bounds from stability -/

private lemma subDetSq_col_eq_sqNorm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    subDetSq B (Matrix.of fun i (_ : Fin 1) => z i) =
      sqNorm (B.mulVec (fun i => (z i : ℝ))) := by
  unfold subDetSq
  rw [Matrix.det_fin_one]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
    sqNorm, dot, Matrix.mulVec, dotProduct]

private lemma mulVec_intCast_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {z : Fin n → ℤ} (hz : z ≠ 0) :
    B.mulVec (fun i => (z i : ℝ)) ≠ 0 := by
  intro h0
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have h1 : (fun i => (z i : ℝ)) = 0 := by
    calc
      (fun i => (z i : ℝ)) = (B⁻¹ * B).mulVec (fun i => (z i : ℝ)) := by
        rw [Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
      _ = B⁻¹.mulVec (B.mulVec (fun i => (z i : ℝ))) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  apply hz
  funext i
  exact Int.cast_eq_zero.mp (congr_fun h1 i)

theorem sqNorm_ge_one_of_isStable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsStable n B) {z : Fin n → ℤ} (hz : z ≠ 0) :
    1 ≤ sqNorm (B.mulVec (fun i => (z i : ℝ))) := by
  rcases n with _ | _ | m
  · exact (hz (Subsingleton.elim z 0)).elim
  · have hdet : |B 0 0| = 1 := by simpa [Matrix.det_fin_one] using hB.1
    have hz0 : z 0 ≠ 0 := by
      intro h0
      apply hz
      funext i
      fin_cases i
      exact h0
    have hzabs : (1 : ℝ) ≤ |(z 0 : ℝ)| := by
      have : (1 : ℤ) ≤ |z 0| := Int.one_le_abs hz0
      exact_mod_cast this
    have hsq : sqNorm (B.mulVec (fun i => (z i : ℝ))) = (B 0 0 * (z 0 : ℝ)) ^ 2 := by
      simp [sqNorm_eq_sum_sq, Matrix.mulVec, dotProduct]
    rw [hsq, ← sq_abs, abs_mul, hdet, one_mul]
    nlinarith
  · have hv : B.mulVec (fun i => (z i : ℝ)) ≠ 0 := mulVec_intCast_ne_zero hB.det_ne_zero hz
    have hpos : 0 < sqNorm (B.mulVec (fun i => (z i : ℝ))) := sqNorm_pos_of_ne_zero hv
    let M : Matrix (Fin (m + 2)) (Fin 1) ℤ := Matrix.of fun i _ => z i
    have hM : subDetSq B M = sqNorm (B.mulVec (fun i => (z i : ℝ))) := subDetSq_col_eq_sqNorm B z
    rw [← hM]
    exact hB.2 1 le_rfl (by omega) M (by rw [hM]; exact ne_of_gt hpos)

theorem sqNorm_gt_one_of_isStrictlyStable {n : ℕ} (hn : 1 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsStrictlyStable n B) {z : Fin n → ℤ} (hz : z ≠ 0) :
    1 < sqNorm (B.mulVec (fun i => (z i : ℝ))) := by
  have hv : B.mulVec (fun i => (z i : ℝ)) ≠ 0 := mulVec_intCast_ne_zero hB.isStable.det_ne_zero hz
  have hpos : 0 < sqNorm (B.mulVec (fun i => (z i : ℝ))) := sqNorm_pos_of_ne_zero hv
  let M : Matrix (Fin n) (Fin 1) ℤ := Matrix.of fun i _ => z i
  have hM : subDetSq B M = sqNorm (B.mulVec (fun i => (z i : ℝ))) := subDetSq_col_eq_sqNorm B z
  rw [← hM]
  exact hB.2 1 le_rfl hn M (by rw [hM]; exact ne_of_gt hpos)

/-! ### Duality invariance of stability -/

/-- Orthogonal complement identity for sublattice covolumes:
For any unimodular `B` and full-rank `M : Matrix (Fin n) (Fin k) ℤ` with `1 ≤ k < n`,
there exist `N : Matrix (Fin n) (Fin (n - k)) ℤ` and a nonzero integer `d` such that
`subDetSq (dualBasis B) M = subDetSq B N * (d : ℝ) ^ 2`. -/
private lemma exists_orth_subDetSq_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hBdet : |B.det| = 1)
    (M : Matrix (Fin n) (Fin k) ℤ) (hM : subDetSq (dualBasis B) M ≠ 0) :
    ∃ (N : Matrix (Fin n) (Fin (n - k)) ℤ) (d : ℤ),
      d ≠ 0 ∧ subDetSq B N ≠ 0 ∧ subDetSq (dualBasis B) M = subDetSq B N * (d : ℝ) ^ 2 := by
  have hBne : B.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hBdet; exact zero_ne_one hBdet
  -- Consider the ℤ-linear map f = Mᵀ : ℤⁿ → ℤᵏ.
  let f : (Fin n → ℤ) →ₗ[ℤ] (Fin k → ℤ) := Mᵀ.mulVecLin
  let K : Submodule ℤ (Fin n → ℤ) := LinearMap.ker f
  let R : Submodule ℤ (Fin k → ℤ) := LinearMap.range f
  -- Free ℤ-bases for K and R via PID theorem.
  obtain ⟨r, bK⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) K
  obtain ⟨s, bR⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin k)) R
  -- Choose preimages p j ∈ ℤⁿ of the basis elements bR j ∈ R.
  have hp_ex : ∀ j : Fin s, ∃ v : Fin n → ℤ, f v = (bR j : Fin k → ℤ) :=
    fun j => (bR j).2
  let p : Fin s → (Fin n → ℤ) := fun j => Classical.choose (hp_ex j)
  have hp_spec : ∀ j : Fin s, f (p j) = (bR j : Fin k → ℤ) :=
    fun j => Classical.choose_spec (hp_ex j)
  -- Right inverse g : R →ₗ[ℤ] (Fin n → ℤ) of f.
  let g : R →ₗ[ℤ] (Fin n → ℤ) := bR.constr ℤ p
  have hfg : ∀ y : R, f (g y) = (y : Fin k → ℤ) := by
    intro y
    have hcomp : f.comp g = R.subtype := by
      apply bR.ext
      intro j
      simp [g, hp_spec j]
    exact LinearMap.congr_fun hcomp y
  -- Build a ℤ-linear equivalence (Fin r ⊕ Fin s → ℤ) ≃ₗ[ℤ] (Fin n → ℤ).
  let toFun : (Fin r ⊕ Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun v =>
        (∑ i : Fin r, v (Sum.inl i) • (bK i : Fin n → ℤ)) +
        (∑ j : Fin s, v (Sum.inr j) • p j)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply,
          smul_add] }
  let invFun : (Fin n → ℤ) → (Fin r ⊕ Fin s → ℤ) := fun x =>
    let y : R := ⟨f x, x, rfl⟩
    let w : K := ⟨x - g y, by simp [K, LinearMap.mem_ker, map_sub, hfg y, y]⟩
    Sum.elim (bK.repr w) (bR.repr y)
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    have hfy : f (toFun v) = ∑ j : Fin s, v (Sum.inr j) • (bR j : Fin k → ℤ) := by
      simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul]
      have hK0 : ∀ i : Fin r, f (bK i : Fin n → ℤ) = 0 := fun i => (bK i).2
      simp [hK0, hp_spec]
    have hy_eq : (⟨f (toFun v), toFun v, rfl⟩ : R) = ∑ j : Fin s, v (Sum.inr j) • bR j := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hfy
    have hgy : g ⟨f (toFun v), toFun v, rfl⟩ = ∑ j : Fin s, v (Sum.inr j) • p j := by
      rw [hy_eq, map_sum]
      simp [g, map_smul]
    have hw_eq : (⟨toFun v - g ⟨f (toFun v), toFun v, rfl⟩,
        by simp [K, LinearMap.mem_ker, map_sub, hfg]⟩ : K) =
        ∑ i : Fin r, v (Sum.inl i) • bK i := by
      apply Subtype.ext
      change toFun v - g ⟨f (toFun v), toFun v, rfl⟩ =
        ((∑ i : Fin r, v (Sum.inl i) • bK i : K) : Fin n → ℤ)
      rw [hgy]
      simp [toFun]
    funext idx
    cases idx with
    | inl i =>
      change bK.repr ⟨toFun v - g ⟨f (toFun v), toFun v, rfl⟩, _⟩ i = v (Sum.inl i)
      rw [hw_eq, map_sum]
      simp [Finsupp.single_apply]
    | inr j =>
      change bR.repr ⟨f (toFun v), toFun v, rfl⟩ j = v (Sum.inr j)
      rw [hy_eq, map_sum]
      simp [Finsupp.single_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro x
    let y : R := ⟨f x, x, rfl⟩
    let w : K := ⟨x - g y, by simp [K, LinearMap.mem_ker, map_sub, hfg y, y]⟩
    have h1 : (∑ i : Fin r, (bK.repr w i) • (bK i : Fin n → ℤ)) = (w : Fin n → ℤ) := by
      have := congrArg Subtype.val (bK.sum_repr w)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
    have h2 : (∑ j : Fin s, (bR.repr y j) • p j) = g y := by
      have := congrArg g (bR.sum_repr y)
      simpa only [map_sum, map_smul, g, Module.Basis.constr_basis] using this
    change (∑ i : Fin r, (bK.repr w i) • (bK i : Fin n → ℤ)) +
      (∑ j : Fin s, (bR.repr y j) • p j) = x
    rw [h1, h2]
    simp [w]
  let eLin : (Fin r ⊕ Fin s → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap toFun
      { toFun := invFun
        map_add' := fun x y => by
          apply hleft.injective
          rw [hright, map_add, hright, hright]
        map_smul' := fun c x => by
          apply hleft.injective
          rw [hright, map_smul, RingHom.id_apply, hright] }
      (LinearMap.ext fun x => hright x)
      (LinearMap.ext fun v => hleft v)
  -- Dimensionality: r + s = n.
  have hrs : r + s = n := by
    have hfr := eLin.finrank_eq
    simp [Fintype.card_sum] at hfr
    exact hfr
  -- Next show s ≤ k.
  have hs_le : s ≤ k := by
    have h1 : Module.finrank ℤ R ≤ Module.finrank ℤ (Fin k → ℤ) :=
      Submodule.finrank_le R
    rw [Module.finrank_eq_card_basis bR, Module.finrank_pi] at h1
    simpa using h1
  -- Matrix U : Fin n × (Fin r ⊕ Fin s) whose columns are bK and p.
  let N₀ : Matrix (Fin n) (Fin r) ℤ := Matrix.of fun i j => (bK j : Fin n → ℤ) i
  let P₀ : Matrix (Fin n) (Fin s) ℤ := Matrix.of fun i j => p j i
  let U : Matrix (Fin n) (Fin r ⊕ Fin s) ℤ :=
    Matrix.of fun i idx => Sum.elim (N₀ i) (P₀ i) idx
  have hU_mulVec : ∀ v, U.mulVec v = eLin v := by
    intro v
    funext i
    simp [U, N₀, P₀, eLin, toFun, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  -- Reindex Fin r ⊕ Fin s ≃ Fin n to get an invertible integer matrix.
  let eIdx : Fin r ⊕ Fin s ≃ Fin n :=
    finSumFinEquiv.trans (Equiv.cast (congrArg Fin hrs))
  let U_sq : Matrix (Fin n) (Fin n) ℤ := U.submatrix id eIdx.symm
  have hU_unit : IsUnit U_sq.det := by
    let ePerm : (Fin n → ℤ) ≃ₗ[ℤ] (Fin r ⊕ Fin s → ℤ) :=
      LinearEquiv.funCongrLeft ℤ ℤ eIdx
    let eTotal : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := ePerm.trans eLin
    have hEq : ∀ v, U_sq.mulVec v = eTotal v := by
      intro v
      funext i
      have h1 : eTotal v i = (U.mulVec (ePerm v)) i := by
        simp [eTotal, hU_mulVec]
      rw [h1]
      simp only [U_sq, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, ePerm,
        LinearEquiv.funCongrLeft_apply]
      rw [← eIdx.sum_comp (fun x => U i (eIdx.symm x) * v x)]
      simp
    let V_sq : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun i j => eTotal.symm (Pi.single j 1) i
    have hUV : U_sq * V_sq = 1 := by
      ext i j
      have hcol : (U_sq * V_sq).mulVec (Pi.single j 1) i = (1 : Matrix (Fin n) (Fin n) ℤ).mulVec (Pi.single j 1) i := by
        rw [← Matrix.mulVec_mulVec, show V_sq.mulVec (Pi.single j 1) = eTotal.symm (Pi.single j 1) by
          funext a; simp [V_sq, Matrix.mulVec, dotProduct, Pi.single_apply],
          hEq, eTotal.apply_symm_apply, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
    have hdet_mul : U_sq.det * V_sq.det = 1 := by
      rw [← Matrix.det_mul, hUV, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨V_sq.det, hdet_mul⟩
  have hU_det_sq : ((U_sq.map (Int.cast : ℤ → ℝ)).det) ^ 2 = 1 := by
    have h2 : (U_sq.det : ℝ) ^ 2 = 1 := by
      have : U_sq.det ^ 2 = 1 := by
        rcases Int.isUnit_iff.mp hU_unit with h | h <;> simp [h]
      exact_mod_cast this
    have hcast : (U_sq.map (Int.cast : ℤ → ℝ)).det = (U_sq.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U_sq).symm
    rw [hcast, h2]
  -- Show s = k by ruling out s < k via kernel of (Mᵀ * P₀)ᵀ over ℝ.
  have hs_eq : s = k := by
    by_contra hne
    have hlt : s < k := lt_of_le_of_ne hs_le hne
    let A : Matrix (Fin s) (Fin k) ℝ := (P₀.map (Int.cast : ℤ → ℝ))ᵀ * M.map (Int.cast : ℤ → ℝ)
    have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp at hle
      omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hcP : A.mulVec c = 0 := hc_mem
    -- Also N₀ᵀ * M = 0 because columns of N₀ are in ker(Mᵀ).
    have hNM : (N₀.map (Int.cast : ℤ → ℝ))ᵀ * M.map (Int.cast : ℤ → ℝ) = 0 := by
      ext i j
      have h0 : (Mᵀ.mulVec (bK i : Fin n → ℤ)) j = 0 := congr_fun (bK i).2 j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, N₀, Matrix.of_apply,
        Matrix.zero_apply]
      have : (∑ l : Fin n, (bK i : Fin n → ℤ) l * M l j) = 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h0
      exact_mod_cast this
    -- Thus Uᵀ * (M_ℝ * c) = 0, hence U_sqᵀ * (M_ℝ * c) = 0, hence M_ℝ * c = 0.
    have hU_Mc : (U_sq.map (Int.cast : ℤ → ℝ))ᵀ.mulVec ((M.map (Int.cast : ℤ → ℝ)).mulVec c) = 0 := by
      funext idx
      rw [Matrix.mulVec_mulVec]
      rcases hidx : eIdx.symm idx with i | j
      · have hrow : ∀ l, ((U_sq.map (Int.cast : ℤ → ℝ))ᵀ * M.map (Int.cast : ℤ → ℝ)) idx l = 0 := by
          intro l
          have h1 := congr_fun (congr_fun hNM i) l
          simpa [U_sq, U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
            Matrix.map_apply, hidx] using h1
        simp [Matrix.mulVec, dotProduct, hrow]
      · have hrow : ((U_sq.map (Int.cast : ℤ → ℝ))ᵀ * M.map (Int.cast : ℤ → ℝ)).mulVec c idx =
            A.mulVec c j := by
          simp [A, U_sq, U, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.submatrix_apply, Matrix.map_apply, hidx]
        rw [hrow, hcP]; rfl
    have hMc : (M.map (Int.cast : ℤ → ℝ)).mulVec c = 0 := by
      have hdetU : ((U_sq.map (Int.cast : ℤ → ℝ))ᵀ).det ≠ 0 := by
        rw [Matrix.det_transpose]
        intro h0; rw [h0, zero_pow two_ne_zero] at hU_det_sq; exact zero_ne_one hU_det_sq
      have hunitU : IsUnit ((U_sq.map (Int.cast : ℤ → ℝ))ᵀ).det := isUnit_iff_ne_zero.mpr hdetU
      calc
        (M.map (Int.cast : ℤ → ℝ)).mulVec c
            = (((U_sq.map (Int.cast : ℤ → ℝ))ᵀ)⁻¹ * (U_sq.map (Int.cast : ℤ → ℝ))ᵀ).mulVec
                ((M.map (Int.cast : ℤ → ℝ)).mulVec c) := by
              rw [Matrix.nonsing_inv_mul _ hunitU, Matrix.one_mulVec]
        _ = ((U_sq.map (Int.cast : ℤ → ℝ))ᵀ)⁻¹.mulVec 0 := by
              rw [← Matrix.mulVec_mulVec, hU_Mc]
        _ = 0 := Matrix.mulVec_zero _
    -- Contradicts subDetSq (dualBasis B) M ≠ 0!
    have hGram0 : (((dualBasis B * M.map (Int.cast : ℤ → ℝ))ᵀ *
        (dualBasis B * M.map (Int.cast : ℤ → ℝ)))).mulVec c = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMc, Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hdet0 : subDetSq (dualBasis B) M = 0 := by
      by_contra hne0
      have hunitG : IsUnit (subDetSq (dualBasis B) M) := isUnit_iff_ne_zero.mpr hne0
      have : c = 0 := by
        calc
          c = (((dualBasis B * M.map (Int.cast : ℤ → ℝ))ᵀ *
                (dualBasis B * M.map (Int.cast : ℤ → ℝ)))⁻¹ *
               ((dualBasis B * M.map (Int.cast : ℤ → ℝ))ᵀ *
                (dualBasis B * M.map (Int.cast : ℤ → ℝ)))).mulVec c := by
            rw [Matrix.nonsing_inv_mul _ hunitG, Matrix.one_mulVec]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, hGram0, Matrix.mulVec_zero]
      exact hc_ne this
    exact hM hdet0
  -- Substitute s = k and r = n - k.
  subst hs_eq
  have hr_eq : r = n - s := by omega
  subst hr_eq
  -- Now N₀ : Matrix (Fin n) (Fin (n - s)) ℤ, P₀ : Matrix (Fin n) (Fin s) ℤ.
  -- Prove the block determinant identity!
  let N_R : Matrix (Fin n) (Fin (n - s)) ℝ := N₀.map (Int.cast : ℤ → ℝ)
  let P_R : Matrix (Fin n) (Fin s) ℝ := P₀.map (Int.cast : ℤ → ℝ)
  let M_R : Matrix (Fin n) (Fin s) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hNM : N_Rᵀ * M_R = 0 := by
    ext i j
    have h0 : (Mᵀ.mulVec (bK i : Fin n → ℤ)) j = 0 := congr_fun (bK i).2 j
    simp only [N_R, M_R, N₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.zero_apply]
    have : (∑ l : Fin n, (bK i : Fin n → ℤ) l * M l j) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h0
    exact_mod_cast this
  have hMN : M_Rᵀ * N_R = 0 := by
    rw [← Matrix.transpose_transpose N_R, ← Matrix.transpose_mul, hNM, Matrix.transpose_zero]
  -- Define X = [B * N_R | dualBasis B * M_R] and Y = [B * N_R | B * P_R] = B * U_R.
  let X : Matrix (Fin n) (Fin (n - s) ⊕ Fin s) ℝ :=
    Matrix.of fun i idx => Sum.elim ((B * N_R) i) ((dualBasis B * M_R) i) idx
  let Y : Matrix (Fin n) (Fin (n - s) ⊕ Fin s) ℝ :=
    Matrix.of fun i idx => Sum.elim ((B * N_R) i) ((B * P_R) i) idx
  have hY_eq : Y.submatrix id eIdx.symm = B * U_sq.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [Y, U_sq, U, N_R, P_R, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
      Matrix.mul_apply, Matrix.map_apply]
    cases eIdx.symm j with
    | inl a => simp [Matrix.mul_apply]
    | inr b => simp [Matrix.mul_apply]
  -- Compute Xᵀ * X as block diagonal.
  have hXtX : Xᵀ * X = Matrix.fromBlocks
      ((B * N_R)ᵀ * (B * N_R)) 0 0 ((dualBasis B * M_R)ᵀ * (dualBasis B * M_R)) := by
    ext idx1 idx2
    have h12 : (B * N_R)ᵀ * (dualBasis B * M_R) = 0 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
        transpose_mul_dualBasis hBne, Matrix.one_mul, hNM]
    have h21 : (dualBasis B * M_R)ᵀ * (B * N_R) = 0 := by
      rw [← Matrix.transpose_transpose (B * N_R), ← Matrix.transpose_mul, h12, Matrix.transpose_zero]
    cases idx1 with
    | inl a =>
      cases idx2 with
      | inl b =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.of_apply, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁]
      | inr b =>
        have := congr_fun (congr_fun h12 a) b
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using this
    | inr a =>
      cases idx2 with
      | inl b =>
        have := congr_fun (congr_fun h21 a) b
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using this
      | inr b =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Matrix.of_apply, Sum.elim_inr,
          Matrix.fromBlocks_apply₂₂]
  -- Compute Yᵀ * X as block lower triangular.
  have hYtX : Yᵀ * X = Matrix.fromBlocks
      ((B * N_R)ᵀ * (B * N_R)) 0 ((B * P_R)ᵀ * (B * N_R)) (P_Rᵀ * M_R) := by
    ext idx1 idx2
    have h12 : (B * N_R)ᵀ * (dualBasis B * M_R) = 0 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
        transpose_mul_dualBasis hBne, Matrix.one_mul, hNM]
    have h22 : (B * P_R)ᵀ * (dualBasis B * M_R) = P_Rᵀ * M_R := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ,
        transpose_mul_dualBasis hBne, Matrix.one_mul]
    cases idx1 with
    | inl a =>
      cases idx2 with
      | inl b =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁]
      | inr b =>
        have := congr_fun (congr_fun h12 a) b
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using this
    | inr a =>
      cases idx2 with
      | inl b =>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply, Sum.elim_inl,
          Sum.elim_inr, Matrix.fromBlocks_apply₂₁]
      | inr b =>
        have := congr_fun (congr_fun h22 a) b
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, X, Y, Matrix.of_apply, Sum.elim_inr,
          Matrix.fromBlocks_apply₂₂] using this
  -- Relate det (Xᵀ * X) and det (Yᵀ * X) via reindexing eIdx.
  let X_sq : Matrix (Fin n) (Fin n) ℝ := X.submatrix id eIdx.symm
  let Y_sq : Matrix (Fin n) (Fin n) ℝ := Y.submatrix id eIdx.symm
  have hdet_XtX : (Xᵀ * X).det = X_sq.det ^ 2 := by
    have hsub : (Xᵀ * X).submatrix eIdx.symm eIdx.symm = X_sqᵀ * X_sq := by
      ext i j; simp [X_sq, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Matrix.det_submatrix_equiv_self eIdx.symm (Xᵀ * X), hsub, Matrix.det_mul,
      Matrix.det_transpose, sq]
  have hdet_YtX : (Yᵀ * X).det = Y_sq.det * X_sq.det := by
    have hsub : (Yᵀ * X).submatrix eIdx.symm eIdx.symm = Y_sqᵀ * X_sq := by
      ext i j; simp [X_sq, Y_sq, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Matrix.det_submatrix_equiv_self eIdx.symm (Yᵀ * X), hsub, Matrix.det_mul,
      Matrix.det_transpose]
  have hY_det_sq : Y_sq.det ^ 2 = 1 := by
    have hB_sq : B.det ^ 2 = 1 := by
      rw [← sq_abs, hBdet, one_pow]
    rw [show Y_sq = B * U_sq.map (Int.cast : ℤ → ℝ) from hY_eq, Matrix.det_mul, mul_pow,
      hB_sq, hU_det_sq, one_mul]
  -- Combine block determinants!
  have hdet1 : (Xᵀ * X).det = subDetSq B N₀ * subDetSq (dualBasis B) M := by
    rw [hXtX, Matrix.det_fromBlocks_zero₁₂]
    rfl
  have hdet2 : (Yᵀ * X).det = subDetSq B N₀ * (P_Rᵀ * M_R).det := by
    rw [hYtX, Matrix.det_fromBlocks_zero₁₂]
    rfl
  have hkey : subDetSq B N₀ * subDetSq (dualBasis B) M =
      subDetSq B N₀ ^ 2 * (P_Rᵀ * M_R).det ^ 2 := by
    calc
      subDetSq B N₀ * subDetSq (dualBasis B) M = (Xᵀ * X).det := hdet1.symm
      _ = X_sq.det ^ 2 := hdet_XtX
      _ = Y_sq.det ^ 2 * X_sq.det ^ 2 := by rw [hY_det_sq, one_mul]
      _ = (Y_sq.det * X_sq.det) ^ 2 := by ring
      _ = (Yᵀ * X).det ^ 2 := by rw [hdet_YtX]
      _ = (subDetSq B N₀ * (P_Rᵀ * M_R).det) ^ 2 := by rw [hdet2]
      _ = subDetSq B N₀ ^ 2 * (P_Rᵀ * M_R).det ^ 2 := by ring
  -- Since subDetSq (dualBasis B) M ≠ 0, we have subDetSq B N₀ ≠ 0 and det (P₀ᵀ * M) ≠ 0.
  let d : ℤ := (P₀ᵀ * M).det
  have hd_cast : (d : ℝ) = (P_Rᵀ * M_R).det := by
    have hmap : (P₀ᵀ * M).map (Int.cast : ℤ → ℝ) = P_Rᵀ * M_R := by
      ext i j
      simp [P_R, M_R, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← hmap]
    exact RingHom.map_det (Int.castRingHom ℝ) (P₀ᵀ * M)
  have hN_ne : subDetSq B N₀ ≠ 0 := by
    intro h0
    -- Prove subDetSq B N₀ ≠ 0 directly from injectivity of B * N_R!
    have hker : ∃ v : Fin (n - s) → ℝ, v ≠ 0 ∧ ((B * N_R)ᵀ * (B * N_R)).mulVec v = 0 := by
      have hdet0 : ((B * N_R)ᵀ * (B * N_R)).det = 0 := h0
      have hne_bot : LinearMap.ker ((B * N_R)ᵀ * (B * N_R)).mulVecLin ≠ ⊥ := by
        intro hbot
        have hinj := LinearMap.ker_eq_bot.mp hbot
        have hsurj := LinearMap.injective_iff_surjective.mp hinj
        let e := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
        let V : Matrix (Fin (n - s)) (Fin (n - s)) ℝ :=
          Matrix.of fun i j => e.symm (Pi.single j 1) i
        have hGV : ((B * N_R)ᵀ * (B * N_R)) * V = 1 := by
          ext i j
          have hcol : (((B * N_R)ᵀ * (B * N_R)) * V).mulVec (Pi.single j 1) i =
              (1 : Matrix (Fin (n - s)) (Fin (n - s)) ℝ).mulVec (Pi.single j 1) i := by
            rw [← Matrix.mulVec_mulVec, show V.mulVec (Pi.single j 1) = e.symm (Pi.single j 1) by
              funext a; simp [V, Matrix.mulVec, dotProduct, Pi.single_apply]]
            have : (((B * N_R)ᵀ * (B * N_R)).mulVec (e.symm (Pi.single j 1))) =
                e (e.symm (Pi.single j 1)) := rfl
            rw [this, e.apply_symm_apply, Matrix.one_mulVec]
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
        have h1 : ((B * N_R)ᵀ * (B * N_R)).det * V.det = 1 := by
          rw [← Matrix.det_mul, hGV, Matrix.det_one]
        rw [hdet0, zero_mul] at h1
        exact zero_ne_one h1
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      exact ⟨v, hv_ne, hv_mem⟩
    obtain ⟨v, hv_ne, hv0⟩ := hker
    have hsq0 : sqNorm ((B * N_R).mulVec v) = 0 := by
      rw [sqNorm, dot_mulVec_eq_dot_vecMul, Matrix.mulVec_mulVec, hv0, dot_zero_right]
    have hBNv : (B * N_R).mulVec v = 0 := (sqNorm_eq_zero_iff _).mp hsq0
    have hNv : N_R.mulVec v = 0 := by
      have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
      calc
        N_R.mulVec v = (B⁻¹ * B).mulVec (N_R.mulVec v) := by
          rw [Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
        _ = B⁻¹.mulVec ((B * N_R).mulVec v) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hBNv, Matrix.mulVec_zero]
    -- Extend v by 0 to Fin (n - s) ⊕ Fin s → ℝ; then U_R * (v, 0) = N_R * v = 0, contradicting U_sq invertible.
    let w : Fin n → ℝ := fun idx => Sum.elim v (0 : Fin s → ℝ) (eIdx.symm idx)
    have hUw : (U_sq.map (Int.cast : ℤ → ℝ)).mulVec w = 0 := by
      funext i
      simp only [U_sq, U, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
      rw [← eIdx.sum_comp (fun x => ((Sum.elim (N₀ i) (P₀ i) (eIdx.symm x) : ℤ) : ℝ) * w x)]
      simp only [Equiv.symm_apply_apply, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      exact congr_fun hNv i
    have hw0 : w = 0 := by
      have hdetU : (U_sq.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
        intro hd0; rw [hd0, zero_pow two_ne_zero] at hU_det_sq; exact zero_ne_one hU_det_sq
      have hunitU : IsUnit (U_sq.map (Int.cast : ℤ → ℝ)).det := isUnit_iff_ne_zero.mpr hdetU
      calc
        w = ((U_sq.map (Int.cast : ℤ → ℝ))⁻¹ * U_sq.map (Int.cast : ℤ → ℝ)).mulVec w := by
          rw [Matrix.nonsing_inv_mul _ hunitU, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hUw, Matrix.mulVec_zero]
    apply hv_ne
    funext i
    have := congr_fun hw0 (eIdx (Sum.inl i))
    simpa [w] using this
  have hfinal : subDetSq (dualBasis B) M = subDetSq B N₀ * (d : ℝ) ^ 2 := by
    rw [hd_cast]
    have hmul : subDetSq B N₀ * subDetSq (dualBasis B) M =
        subDetSq B N₀ * (subDetSq B N₀ * (P_Rᵀ * M_R).det ^ 2) := by
      linarith [hkey]
    exact mul_left_cancel₀ hN_ne hmul
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, Int.cast_zero, zero_pow two_ne_zero, mul_zero] at hfinal
    exact hM hfinal
  exact ⟨N₀, d, hd_ne, hN_ne, hfinal⟩

theorem isStable_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsStable n B) : IsStable n (dualBasis B) := by
  refine ⟨by rw [abs_det_dualBasis, hB.1, inv_one], ?_⟩
  intro k hk1 hkn M hM
  obtain ⟨N, d, hd_ne, hN_ne, hEq⟩ := exists_orth_subDetSq_eq hk1 hkn hB.1 M hM
  have hN_ge : 1 ≤ subDetSq B N := hB.2 (n - k) (by omega) (by omega) N hN_ne
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ d ^ 2 := by nlinarith [Int.one_le_abs hd_ne, sq_abs d]
    exact_mod_cast this
  rw [hEq]
  nlinarith

theorem isStrictlyStable_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsStrictlyStable n B) : IsStrictlyStable n (dualBasis B) := by
  refine ⟨by rw [abs_det_dualBasis, hB.1, inv_one], ?_⟩
  intro k hk1 hkn M hM
  obtain ⟨N, d, hd_ne, hN_ne, hEq⟩ := exists_orth_subDetSq_eq hk1 hkn hB.1 M hM
  have hN_gt : 1 < subDetSq B N := hB.2 (n - k) (by omega) (by omega) N hN_ne
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ d ^ 2 := by nlinarith [Int.one_le_abs hd_ne, sq_abs d]
    exact_mod_cast this
  rw [hEq]
  nlinarith

/-! ### Theta functions and second moment -/

/-- Lattice theta function `Θ_B(t) = ∑_{z ∈ ℤⁿ} exp(-π t ‖Bz‖²)`. -/
noncomputable def theta {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  ∑' z : Fin n → ℤ, Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))))

/-- Cubic lattice theta function `Θ_{ℤⁿ}(t) = (∑_{k ∈ ℤ} exp(-π t k²))ⁿ`. -/
noncomputable def thetaZn (n : ℕ) (t : ℝ) : ℝ :=
  (∑' k : ℤ, Real.exp (-Real.pi * t * (k : ℝ) ^ 2)) ^ n

/-- Normalized second moment `M₂(B, t) = ∑_{z ∈ ℤⁿ} (π t ‖Bz‖²) exp(-π t ‖Bz‖²)`. -/
noncomputable def M2 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  ∑' z : Fin n → ℤ,
    (Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))) *
      Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))))

lemma summable_exp_neg_pi_mul_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * t * (k : ℝ) ^ 2)) := by
  have hre : (0 : ℝ) < (Real.pi * t : ℂ).re := by
    simp [mul_pos Real.pi_pos ht]
  have hbo : (fun x : ℝ => Complex.exp (-(Real.pi * t : ℂ) * (x : ℂ) ^ 2)) =O[Filter.cocompact ℝ]
      fun x : ℝ => |x| ^ (-2 : ℝ) :=
    (isLittleO_exp_neg_mul_sq_cocompact hre (-2)).isBigO
  have hcsum : Summable (fun k : ℤ => Complex.exp (-(Real.pi * t : ℂ) * (k : ℂ) ^ 2)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (hbo.comp_tendsto Int.tendsto_coe_cofinite)
  have hre_sum : Summable (fun k : ℤ => (Complex.exp (-(Real.pi * t : ℂ) * (k : ℂ) ^ 2)).re) :=
    (Complex.reCLM.hasSum hcsum.hasSum).summable
  convert hre_sum using 1
  ext k
  have h1 : (-(Real.pi * t : ℂ) * (k : ℂ) ^ 2) = ((-Real.pi * t * (k : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, ← Complex.ofReal_exp, Complex.ofReal_re]

private def piFinSuccEquiv (m : ℕ) (α : Type*) : (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun z := (z 0, fun j => z j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv z := by funext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp

lemma summable_pi_prod_of_summable_norm {f : ℤ → ℝ} (hf : Summable fun k => ‖f k‖) (m : ℕ) :
    Summable (fun z : Fin m → ℤ => ∏ i : Fin m, f (z i)) := by
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e := piFinSuccEquiv m ℤ
    have hprod : Summable (fun p : ℤ × (Fin m → ℤ) => f p.1 * ∏ j : Fin m, f (p.2 j)) :=
      summable_mul_of_summable_norm (f := f) (g := fun z : Fin m → ℤ => ∏ j : Fin m, f (z j))
        hf ih.norm
    refine (e.symm.summable_iff).mp ?_
    refine hprod.congr fun p => ?_
    simp only [Function.comp_apply, Fin.prod_univ_succ, e, piFinSuccEquiv, Equiv.coe_fn_symm_mk,
      Fin.cons_zero, Fin.cons_succ]

lemma tsum_pi_prod_of_summable_norm {f : ℤ → ℝ} (hf : Summable fun k => ‖f k‖) (m : ℕ) :
    (∑' z : Fin m → ℤ, ∏ i : Fin m, f (z i)) = (∑' k : ℤ, f k) ^ m := by
  induction m with
  | zero => simp [tsum_fintype]
  | succ m ih =>
    let e := piFinSuccEquiv m ℤ
    rw [← e.symm.tsum_eq]
    have hcongr : ∀ p : ℤ × (Fin m → ℤ),
        (∏ i : Fin (m + 1), f (e.symm p i)) = f p.1 * ∏ j : Fin m, f (p.2 j) := by
      intro p
      simp only [Fin.prod_univ_succ, e, piFinSuccEquiv, Equiv.coe_fn_symm_mk,
        Fin.cons_zero, Fin.cons_succ]
    simp_rw [hcongr]
    rw [← tsum_mul_tsum_of_summable_norm (f := f) (g := fun z : Fin m → ℤ => ∏ j : Fin m, f (z j))
      hf (summable_pi_prod_of_summable_norm hf m).norm, ih, pow_succ']

theorem theta_one_eq_thetaZn {n : ℕ} {t : ℝ} (ht : 0 < t) :
    theta (1 : Matrix (Fin n) (Fin n) ℝ) t = thetaZn n t := by
  have hs : Summable (fun k : ℤ => ‖Real.exp (-Real.pi * t * (k : ℝ) ^ 2)‖) :=
    (summable_exp_neg_pi_mul_sq ht).norm
  unfold theta thetaZn
  have hterm : ∀ z : Fin n → ℤ,
      Real.exp (-Real.pi * t * sqNorm ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i => (z i : ℝ)))) =
        ∏ i : Fin n, Real.exp (-Real.pi * t * (z i : ℝ) ^ 2) := by
    intro z
    rw [Matrix.one_mulVec, sqNorm_eq_sum_sq, Finset.mul_sum, Real.exp_sum]
  simp_rw [hterm]
  exact tsum_pi_prod_of_summable_norm hs n

end StableTheta
