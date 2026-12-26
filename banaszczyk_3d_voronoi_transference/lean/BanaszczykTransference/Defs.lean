module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### 1. Euclidean inner product and squared norm on `Fin n → ℝ` -/

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

lemma dot_comm {n : ℕ} (x y : Fin n → ℝ) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma dot_self_eq_sqNorm {n : ℕ} (x : Fin n → ℝ) : dot x x = sqNorm x := by
  unfold dot sqNorm
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma sqNorm_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) : sqNorm x = 0 ↔ x = 0 := by
  unfold sqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl i _
    simp

lemma sqNorm_pos_iff {n : ℕ} (x : Fin n → ℝ) : 0 < sqNorm x ↔ x ≠ 0 := by
  constructor
  · intro h hx
    rw [hx, (sqNorm_eq_zero_iff 0).mpr rfl] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_of_le_of_ne (sqNorm_nonneg x) (Ne.symm ((sqNorm_eq_zero_iff x).not.mpr h))

lemma sq_le_sqNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : (x i) ^ 2 ≤ sqNorm x :=
  Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

@[simp] lemma dot_zero_left {n : ℕ} (y : Fin n → ℝ) : dot 0 y = 0 := by
  simp [dot]

@[simp] lemma dot_zero_right {n : ℕ} (x : Fin n → ℝ) : dot x 0 = 0 := by
  simp [dot]

@[simp] lemma sqNorm_zero {n : ℕ} : sqNorm (0 : Fin n → ℝ) = 0 := by
  simp [sqNorm]

lemma dot_add_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (x y z : Fin n → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {n : ℕ} (x y z : Fin n → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {n : ℕ} (x y z : Fin n → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_neg_left {n : ℕ} (x y : Fin n → ℝ) : dot (-x) y = -dot x y := by
  simp [dot]

lemma dot_neg_right {n : ℕ} (x y : Fin n → ℝ) : dot x (-y) = -dot x y := by
  simp [dot]

lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_smul_right {n : ℕ} (c : ℝ) (x y : Fin n → ℝ) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (y : Fin n → ℝ) :
    dot (∑ k ∈ s, f k) y = ∑ k ∈ s, dot (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

lemma dot_sum_right {n : ℕ} {ι : Type*} (x : Fin n → ℝ) (s : Finset ι) (f : ι → Fin n → ℝ) :
    dot x (∑ k ∈ s, f k) = ∑ k ∈ s, dot x (f k) := by
  rw [dot_comm, dot_sum_left]
  refine Finset.sum_congr rfl fun k _ => dot_comm _ _

lemma sqNorm_neg {n : ℕ} (x : Fin n → ℝ) : sqNorm (-x) = sqNorm x := by
  simp [sqNorm]

lemma sqNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : sqNorm (c • x) = c ^ 2 * sqNorm x := by
  rw [← dot_self_eq_sqNorm, dot_smul_left, dot_smul_right, dot_self_eq_sqNorm]
  ring

lemma sqNorm_add {n : ℕ} (x y : Fin n → ℝ) :
    sqNorm (x + y) = sqNorm x + 2 * dot x y + sqNorm y := by
  rw [← dot_self_eq_sqNorm, dot_add_left, dot_add_right, dot_add_right,
    dot_self_eq_sqNorm, dot_self_eq_sqNorm, dot_comm y x]
  ring

lemma sqNorm_sub {n : ℕ} (x y : Fin n → ℝ) :
    sqNorm (x - y) = sqNorm x - 2 * dot x y + sqNorm y := by
  rw [← dot_self_eq_sqNorm, dot_sub_left, dot_sub_right, dot_sub_right,
    dot_self_eq_sqNorm, dot_self_eq_sqNorm, dot_comm y x]
  ring

lemma sqNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    sqNorm (x + y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  have h : 0 ≤ sqNorm (x - y) := sqNorm_nonneg (x - y)
  rw [sqNorm_sub] at h
  rw [sqNorm_add]
  linarith

lemma sqNorm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    sqNorm (x - y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  have h : 0 ≤ sqNorm (x + y) := sqNorm_nonneg (x + y)
  rw [sqNorm_add] at h
  rw [sqNorm_sub]
  linarith

/-- Cauchy–Schwarz inequality for `dot` and `sqNorm`. -/
lemma dot_sq_le_sqNorm_mul_sqNorm {n : ℕ} (x y : Fin n → ℝ) :
    (dot x y) ^ 2 ≤ sqNorm x * sqNorm y := by
  unfold dot sqNorm
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma abs_dot_le_sqrt_mul_sqrt {n : ℕ} (x y : Fin n → ℝ) :
    |dot x y| ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) := by
  have hcs := dot_sq_le_sqNorm_mul_sqNorm x y
  have h1 : Real.sqrt ((dot x y) ^ 2) ≤ Real.sqrt (sqNorm x * sqNorm y) :=
    Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sqNorm_nonneg x)] at h1
  exact h1

lemma sqrt_sqNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    Real.sqrt (sqNorm (x + y)) ≤ Real.sqrt (sqNorm x) + Real.sqrt (sqNorm y) := by
  have hnonneg : 0 ≤ Real.sqrt (sqNorm x) + Real.sqrt (sqNorm y) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hnonneg, ?_⟩
  rw [sqNorm_add]
  have hcs : dot x y ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) :=
    le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt x y)
  have hsqx : (Real.sqrt (sqNorm x)) ^ 2 = sqNorm x := Real.sq_sqrt (sqNorm_nonneg x)
  have hsqy : (Real.sqrt (sqNorm y)) ^ 2 = sqNorm y := Real.sq_sqrt (sqNorm_nonneg y)
  nlinarith

lemma sqrt_sqNorm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    Real.sqrt (sqNorm (x - y)) ≤ Real.sqrt (sqNorm x) + Real.sqrt (sqNorm y) := by
  have := sqrt_sqNorm_add_le x (-y)
  simpa [sub_eq_add_neg, sqNorm_neg] using this

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := hfa.add hfs
    simpa [Finset.sum_insert ha] using hadd

lemma continuous_sqNorm {n : ℕ} : Continuous (sqNorm (n := n)) := by
  unfold sqNorm
  exact continuous_finset_sum' _ _ fun i _ => (continuous_apply i).pow 2

/-! ### 2. Matrix–vector inner product identities -/

lemma dot_mulVec {m n : ℕ} (x : Fin m → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin n → ℝ) :
    dot x (A.mulVec y) = dot (Aᵀ.mulVec x) y := by
  unfold dot Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.transpose_apply]
  ring

lemma dot_mulVec_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x y : Fin n → ℝ) :
    dot (A.mulVec x) (A.mulVec y) = dot x ((Aᵀ * A).mulVec y) := by
  rw [dot_comm, dot_mulVec, Matrix.mulVec_mulVec, dot_comm]

lemma sqNorm_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    sqNorm (A.mulVec x) ≤ (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * sqNorm x := by
  unfold sqNorm Matrix.mulVec dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x

lemma dot_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (x y : Fin n → ℝ) : dot (Q.mulVec x) (Q.mulVec y) = dot x y := by
  rw [dot_mulVec_mulVec, hQ, Matrix.one_mulVec]

lemma sqNorm_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (x : Fin n → ℝ) : sqNorm (Q.mulVec x) = sqNorm x := by
  rw [← dot_self_eq_sqNorm, dot_orthogonal hQ, dot_self_eq_sqNorm]

/-! ### 3. Full-rank Euclidean lattices, Gram matrices, and dual lattices -/

/-- The `j`-th column of `B`, representing the `j`-th basis vector of the lattice. -/
def basisVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : Fin n → ℝ :=
  fun i => B i j

/-- Coerce an integer coordinate vector `Fin n → ℤ` to `Fin n → ℝ`. -/
def intCastVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i => (z i : ℝ)

@[simp] lemma intCastVec_zero {n : ℕ} : intCastVec (0 : Fin n → ℤ) = 0 := by
  funext i; simp [intCastVec]

lemma intCastVec_add {n : ℕ} (z w : Fin n → ℤ) :
    intCastVec (z + w) = intCastVec z + intCastVec w := by
  funext i; simp [intCastVec]

lemma intCastVec_sub {n : ℕ} (z w : Fin n → ℤ) :
    intCastVec (z - w) = intCastVec z - intCastVec w := by
  funext i; simp [intCastVec]

lemma intCastVec_neg {n : ℕ} (z : Fin n → ℤ) :
    intCastVec (-z) = -intCastVec z := by
  funext i; simp [intCastVec]

lemma intCastVec_injective {n : ℕ} : Function.Injective (intCastVec (n := n)) := by
  intro z w h
  funext i
  exact Int.cast_injective (congr_fun h i)

lemma intCastVec_eq_zero_iff {n : ℕ} (z : Fin n → ℤ) : intCastVec z = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact intCastVec_injective (h.trans intCastVec_zero.symm)
  · rintro rfl
    exact intCastVec_zero

/-- The lattice vector `B z = ∑ j, z_j b_j`. -/
def latticePoint {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) : Fin n → ℝ :=
  B.mulVec (intCastVec z)

lemma latticePoint_eq_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    latticePoint B z = ∑ j : Fin n, (z j : ℝ) • basisVec B j := by
  funext i
  simp [latticePoint, Matrix.mulVec, dotProduct, intCastVec, basisVec, Finset.sum_apply, mul_comm]

@[simp] lemma latticePoint_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    latticePoint B 0 = 0 := by
  simp [latticePoint]

lemma latticePoint_add {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z w : Fin n → ℤ) :
    latticePoint B (z + w) = latticePoint B z + latticePoint B w := by
  simp [latticePoint, intCastVec_add, Matrix.mulVec_add]

lemma latticePoint_sub {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z w : Fin n → ℤ) :
    latticePoint B (z - w) = latticePoint B z - latticePoint B w := by
  simp [latticePoint, intCastVec_sub, Matrix.mulVec_sub]

lemma latticePoint_neg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℤ) :
    latticePoint B (-z) = -latticePoint B z := by
  simp [latticePoint, intCastVec_neg, Matrix.mulVec_neg]

lemma mulVec_intCastVec_map {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    (U.map (Int.cast : ℤ → ℝ)).mulVec (intCastVec z) = intCastVec (U.mulVec z) := by
  funext i
  simp [Matrix.mulVec, dotProduct, intCastVec]

lemma latticePoint_mul_intMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) :
    latticePoint (B * U.map (Int.cast : ℤ → ℝ)) z = latticePoint B (U.mulVec z) := by
  unfold latticePoint
  rw [← Matrix.mulVec_mulVec, mulVec_intCastVec_map]

/-- Gram matrix `G = Bᵀ B`. -/
def gram {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Bᵀ * B

/-- Dual lattice basis matrix `B^* = (Bᵀ)⁻¹`. -/
noncomputable def dualBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Bᵀ)⁻¹

lemma gram_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gram B i j = dot (basisVec B i) (basisVec B j) := by
  simp [gram, Matrix.mul_apply, dot, basisVec]

lemma sqNorm_mulVec_eq_dot_gram {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    sqNorm (B.mulVec x) = dot x ((gram B).mulVec x) := by
  rw [← dot_self_eq_sqNorm, dot_mulVec_mulVec, gram]

lemma isUnit_det_transpose {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    IsUnit Bᵀ.det := by
  simpa [Matrix.det_transpose] using hB

lemma isUnit_det_inv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    IsUnit B⁻¹.det := by
  rw [Matrix.det_nonsing_inv]
  exact hB.ringInverse

lemma isUnit_det_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    IsUnit (dualBasis B).det :=
  isUnit_det_inv (isUnit_det_transpose hB)

lemma isUnit_det_gram {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    IsUnit (gram B).det := by
  rw [gram, Matrix.det_mul, Matrix.det_transpose]
  exact hB.mul hB

lemma dualBasis_transpose_mul {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    (dualBasis B)ᵀ * B = 1 := by
  rw [dualBasis, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  exact Matrix.nonsing_inv_mul B hB

lemma transpose_mul_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    Bᵀ * dualBasis B = 1 :=
  Matrix.mul_nonsing_inv Bᵀ (isUnit_det_transpose hB)

lemma dualBasis_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    dualBasis (dualBasis B) = B := by
  unfold dualBasis
  rw [← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv Bᵀ (isUnit_det_transpose hB),
    Matrix.transpose_transpose]

lemma dot_basisVec_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (i j : Fin n) :
    dot (basisVec B i) (basisVec (dualBasis B) j) = if i = j then 1 else 0 := by
  have h := congr_fun (congr_fun (transpose_mul_dualBasis hB) i) j
  simpa [Matrix.mul_apply, dot, basisVec, Matrix.one_apply] using h

lemma dot_latticePoint_dual {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (z w : Fin n → ℤ) :
    dot (latticePoint B z) (latticePoint (dualBasis B) w) = ((∑ i : Fin n, z i * w i : ℤ) : ℝ) := by
  unfold latticePoint
  rw [dot_mulVec, Matrix.mulVec_mulVec, dualBasis_transpose_mul hB, Matrix.one_mulVec]
  simp [dot, intCastVec]

lemma gram_dualBasis {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    gram (dualBasis B) = (gram B)⁻¹ := by
  have hG : IsUnit (gram B).det := isUnit_det_gram hB
  refine Matrix.inv_eq_right_inv ?_ |>.symm
  calc gram B * gram (dualBasis B)
      = (Bᵀ * B) * ((dualBasis B)ᵀ * dualBasis B) := rfl
    _ = Bᵀ * ((B * (dualBasis B)ᵀ) * dualBasis B) := by simp [Matrix.mul_assoc]
    _ = Bᵀ * (1 * dualBasis B) := by
        have h : B * (dualBasis B)ᵀ = 1 := by
          rw [dualBasis, ← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
          exact Matrix.mul_nonsing_inv B hB
        rw [h]
    _ = 1 := by rw [Matrix.one_mul, transpose_mul_dualBasis hB]

lemma mulVec_injective_of_isUnit_det {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    Function.Injective B.mulVec := by
  intro x y h
  have := congr_arg B⁻¹.mulVec h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB] using this

lemma latticePoint_injective {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    Function.Injective (latticePoint B) :=
  (mulVec_injective_of_isUnit_det hB).comp intCastVec_injective

lemma latticePoint_eq_zero_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (z : Fin n → ℤ) : latticePoint B z = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact latticePoint_injective hB (h.trans (latticePoint_zero B).symm)
  · rintro rfl
    exact latticePoint_zero B

/-- Invertible matrices satisfy a uniform quadratic lower bound `c ‖x‖² ≤ ‖B x‖²`. -/
lemma exists_sqNorm_lower_bound {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * sqNorm x ≤ sqNorm (B.mulVec x) := by
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2 + 1
  have hM : 0 < M := by
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  refine ⟨M⁻¹, inv_pos.mpr hM, fun x => ?_⟩
  have hx : B⁻¹.mulVec (B.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
  have hle : sqNorm x ≤ M * sqNorm (B.mulVec x) := by
    calc sqNorm x = sqNorm (B⁻¹.mulVec (B.mulVec x)) := by rw [hx]
      _ ≤ (∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2) * sqNorm (B.mulVec x) :=
          sqNorm_mulVec_le B⁻¹ (B.mulVec x)
      _ ≤ M * sqNorm (B.mulVec x) := by
          have hsq : 0 ≤ sqNorm (B.mulVec x) := sqNorm_nonneg _
          dsimp [M]
          nlinarith
  rw [inv_mul_le_iff₀ hM]
  exact hle

/-! ### 4. Lattice discreteness, `lambda1Sq`, `distSqToLattice`, `coveringRadiusSq` -/

/-- Every Euclidean ball around any target `t` contains only finitely many lattice points. -/
theorem finite_lattice_points_in_ball {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (t : Fin n → ℝ) (R : ℝ) :
    { z : Fin n → ℤ | sqNorm (t - latticePoint B z) ≤ R }.Finite := by
  obtain ⟨c, hc, hlow⟩ := exists_sqNorm_lower_bound hB
  let M : ℤ := ⌈Real.sqrt (max 0 ((2 * sqNorm t + 2 * R) / c))⌉
  have hsub : { z : Fin n → ℤ | sqNorm (t - latticePoint B z) ≤ R } ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (-M) M) := by
    intro z hz i _
    have hzR : sqNorm (t - latticePoint B z) ≤ R := hz
    have hBz : sqNorm (latticePoint B z) ≤ 2 * sqNorm t + 2 * R := by
      have h1 : latticePoint B z = t - (t - latticePoint B z) := by abel
      rw [h1]
      have h2 := sqNorm_sub_le t (t - latticePoint B z)
      linarith
    have hnorm : c * sqNorm (intCastVec z) ≤ 2 * sqNorm t + 2 * R :=
      le_trans (hlow (intCastVec z)) hBz
    have hzsq : ((z i : ℝ)) ^ 2 ≤ (2 * sqNorm t + 2 * R) / c := by
      rw [le_div_iff₀ hc]
      have hle := sq_le_sqNorm (intCastVec z) i
      dsimp [intCastVec] at hle
      nlinarith
    have habs : |(z i : ℝ)| ≤ Real.sqrt (max 0 ((2 * sqNorm t + 2 * R) / c)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_trans hzsq (le_max_right _ _))
    have hleM : |(z i : ℝ)| ≤ (M : ℝ) := le_trans habs (Int.le_ceil _)
    rw [abs_le] at hleM
    exact ⟨by exact_mod_cast hleM.1, by exact_mod_cast hleM.2⟩
  exact ((Set.Finite.pi fun _ => Set.finite_Icc (-M) M).subset hsub)

/-- Squared first successive minimum `λ₁(Λ)² = inf { ‖v‖² : v ∈ Λ \ {0} }`. -/
noncomputable def lambda1Sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { r : ℝ | ∃ z : Fin n → ℤ, z ≠ 0 ∧ r = sqNorm (latticePoint B z) }

/-- Squared Euclidean distance from `t` to the lattice `Λ = B ℤ^n`. -/
noncomputable def distSqToLattice {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ z : Fin n → ℤ, r = sqNorm (t - latticePoint B z) }

/-- Squared covering radius `μ(Λ)² = sup_t dist(t, Λ)²`. -/
noncomputable def coveringRadiusSq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ t : Fin n → ℝ, r = distSqToLattice B t }

/-- Banaszczyk transference product `μ(Λ) λ₁(Λ^*)`. -/
noncomputable def transferenceProduct {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (coveringRadiusSq B * lambda1Sq (dualBasis B))

theorem exists_shortest_nonzero {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ sqNorm (latticePoint B z) = lambda1Sq B := by
  let e0 : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, hn⟩
    simp [e0] at this
  let R : ℝ := sqNorm (latticePoint B e0)
  let S : Set (Fin n → ℤ) := { z : Fin n → ℤ | z ≠ 0 ∧ sqNorm (latticePoint B z) ≤ R }
  have hSfin : S.Finite := by
    have hball := finite_lattice_points_in_ball hB 0 R
    refine hball.subset fun z hz => ?_
    simpa [sqNorm_neg] using hz.2
  have hSne : S.Nonempty := ⟨e0, he0, le_rfl⟩
  let f : (Fin n → ℤ) → ℝ := fun z => sqNorm (latticePoint B z)
  have hFne : hSfin.toFinset.Nonempty := ⟨e0, hSfin.mem_toFinset.mpr ⟨he0, le_rfl⟩⟩
  obtain ⟨z0, hz0F, hz0min⟩ := Finset.exists_min_image hSfin.toFinset f hFne
  have hz0S : z0 ∈ S := hSfin.mem_toFinset.mp hz0F
  refine ⟨z0, hz0S.1, ?_⟩
  have hall : ∀ z : Fin n → ℤ, z ≠ 0 → f z0 ≤ f z := by
    intro z hz
    by_cases hle : f z ≤ R
    · exact hz0min z (hSfin.mem_toFinset.mpr ⟨hz, hle⟩)
    · exact le_trans hz0S.2 (le_of_not_ge hle)
  apply le_antisymm
  · refine le_csInf ⟨f z0, z0, hz0S.1, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hall z hz
  · exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact sqNorm_nonneg _⟩ ⟨z0, hz0S.1, rfl⟩

lemma lambda1Sq_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {z : Fin n → ℤ} (hz : z ≠ 0) :
    lambda1Sq B ≤ sqNorm (latticePoint B z) :=
  csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact sqNorm_nonneg _⟩ ⟨z, hz, rfl⟩

lemma le_lambda1Sq_iff {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    r ≤ lambda1Sq B ↔ ∀ z : Fin n → ℤ, z ≠ 0 → r ≤ sqNorm (latticePoint B z) := by
  let e0 : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h; have := congr_fun h ⟨0, hn⟩; simp [e0] at this
  constructor
  · intro hr z hz
    exact le_trans hr (lambda1Sq_le B hz)
  · intro h
    refine le_csInf ⟨sqNorm (latticePoint B e0), e0, he0, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

theorem lambda1Sq_pos {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    0 < lambda1Sq B := by
  obtain ⟨z, hz, heq⟩ := exists_shortest_nonzero hn hB
  rw [← heq, sqNorm_pos_iff]
  exact (latticePoint_eq_zero_iff hB z).not.mpr hz

lemma lambda1Sq_nonneg {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ lambda1Sq B :=
  (le_lambda1Sq_iff hn B 0).mpr fun _ _ => sqNorm_nonneg _

theorem exists_closest_latticePoint {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (t : Fin n → ℝ) :
    ∃ z : Fin n → ℤ, sqNorm (t - latticePoint B z) = distSqToLattice B t := by
  let R : ℝ := sqNorm t
  let S : Set (Fin n → ℤ) := { z : Fin n → ℤ | sqNorm (t - latticePoint B z) ≤ R }
  have hSfin : S.Finite := finite_lattice_points_in_ball hB t R
  have hSne : S.Nonempty := ⟨0, by simp [S, R]⟩
  let f : (Fin n → ℤ) → ℝ := fun z => sqNorm (t - latticePoint B z)
  have hFne : hSfin.toFinset.Nonempty := ⟨0, hSfin.mem_toFinset.mpr (by simp [S, R])⟩
  obtain ⟨z0, hz0F, hz0min⟩ := Finset.exists_min_image hSfin.toFinset f hFne
  have hz0S : z0 ∈ S := hSfin.mem_toFinset.mp hz0F
  refine ⟨z0, ?_⟩
  have hall : ∀ z : Fin n → ℤ, f z0 ≤ f z := by
    intro z
    by_cases hle : f z ≤ R
    · exact hz0min z (hSfin.mem_toFinset.mpr hle)
    · exact le_trans hz0S (le_of_not_ge hle)
  apply le_antisymm
  · refine le_csInf ⟨f z0, z0, rfl⟩ ?_
    rintro _ ⟨z, rfl⟩
    exact hall z
  · exact csInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact sqNorm_nonneg _⟩ ⟨z0, rfl⟩

lemma distSqToLattice_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (z : Fin n → ℤ) :
    distSqToLattice B t ≤ sqNorm (t - latticePoint B z) :=
  csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact sqNorm_nonneg _⟩ ⟨z, rfl⟩

lemma le_distSqToLattice_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (r : ℝ) :
    r ≤ distSqToLattice B t ↔ ∀ z : Fin n → ℤ, r ≤ sqNorm (t - latticePoint B z) := by
  constructor
  · intro hr z
    exact le_trans hr (distSqToLattice_le B t z)
  · intro h
    refine le_csInf ⟨sqNorm (t - latticePoint B 0), 0, rfl⟩ ?_
    rintro _ ⟨z, rfl⟩
    exact h z

lemma distSqToLattice_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) :
    0 ≤ distSqToLattice B t :=
  (le_distSqToLattice_iff B t 0).mpr fun _ => sqNorm_nonneg _

lemma distSqToLattice_add_latticePoint {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (w : Fin n → ℤ) :
    distSqToLattice B (t + latticePoint B w) = distSqToLattice B t := by
  unfold distSqToLattice
  congr 1
  ext r
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z - w, ?_⟩
    rw [latticePoint_sub]
    congr 1
    abel
  · rintro ⟨z, rfl⟩
    refine ⟨z + w, ?_⟩
    rw [latticePoint_add]
    congr 1
    abel

lemma distSqToLattice_sub_latticePoint {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (w : Fin n → ℤ) :
    distSqToLattice B (t - latticePoint B w) = distSqToLattice B t := by
  have := distSqToLattice_add_latticePoint B t (-w)
  simpa [sub_eq_add_neg, latticePoint_neg] using this

lemma sqrt_distSqToLattice_sub_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (t s : Fin n → ℝ) :
    |Real.sqrt (distSqToLattice B t) - Real.sqrt (distSqToLattice B s)| ≤
      Real.sqrt (sqNorm (t - s)) := by
  have h1 : ∀ a b : Fin n → ℝ,
      Real.sqrt (distSqToLattice B a) - Real.sqrt (distSqToLattice B b) ≤
        Real.sqrt (sqNorm (a - b)) := by
    intro a b
    obtain ⟨z, hz⟩ := exists_closest_latticePoint hB b
    have hle : distSqToLattice B a ≤ sqNorm (a - latticePoint B z) :=
      distSqToLattice_le B a z
    have htri : Real.sqrt (sqNorm (a - latticePoint B z)) ≤
        Real.sqrt (sqNorm (a - b)) + Real.sqrt (sqNorm (b - latticePoint B z)) := by
      have : a - latticePoint B z = (a - b) + (b - latticePoint B z) := by abel
      rw [this]
      exact sqrt_sqNorm_add_le _ _
    have hsq := Real.sqrt_le_sqrt hle
    rw [hz] at htri
    linarith
  rw [abs_le]
  refine ⟨?_, h1 t s⟩
  have h2 := h1 s t
  have hsymm : sqNorm (s - t) = sqNorm (t - s) := by
    rw [← sqNorm_neg (t - s), neg_sub]
  rw [hsymm] at h2
  linarith

lemma continuous_distSqToLattice {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    Continuous (distSqToLattice B) := by
  have hsqrt : Continuous (fun t => Real.sqrt (distSqToLattice B t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont0 : Continuous (fun s : Fin n → ℝ => Real.sqrt (sqNorm (s - t))) :=
      Real.continuous_sqrt.comp (continuous_sqNorm.comp (continuous_id.sub continuous_const))
    have h0 := (Metric.continuousAt_iff.mp (hcont0.continuousAt (x := t))) ε hε
    obtain ⟨δ, hδ, hball⟩ := h0
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have hval := hball hs
    simp only [sub_self, sqNorm_zero, Real.sqrt_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hval
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (sqrt_distSqToLattice_sub_le hB s t) hval
  have heq : distSqToLattice B = fun t => (Real.sqrt (distSqToLattice B t)) ^ 2 := by
    funext t
    exact (Real.sq_sqrt (distSqToLattice_nonneg B t)).symm
  rw [heq]
  exact hsqrt.pow 2

lemma distSqToLattice_eq_cube_rep {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (t : Fin n → ℝ) :
    ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      distSqToLattice B t = distSqToLattice B (B.mulVec y) := by
  let x : Fin n → ℝ := B⁻¹.mulVec t
  let z : Fin n → ℤ := fun i => ⌊x i⌋
  let y : Fin n → ℝ := fun i => x i - (z i : ℝ)
  refine ⟨y, fun i => ?_, ?_⟩
  · constructor
    · exact sub_nonneg.mpr (Int.floor_le (x i))
    · have h := Int.lt_floor_add_one (x i)
      show x i - (⌊x i⌋ : ℝ) ≤ 1
      linarith
  · have ht : t = B.mulVec y + latticePoint B z := by
      have hxy : x = y + intCastVec z := by
        funext i
        simp [y, intCastVec]
      calc t = B.mulVec x := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
        _ = B.mulVec (y + intCastVec z) := by rw [hxy]
        _ = B.mulVec y + latticePoint B z := by rw [Matrix.mulVec_add, latticePoint]
    conv_lhs => rw [ht]
    exact distSqToLattice_add_latticePoint B (B.mulVec y) z

lemma bddAbove_distSqToLattice {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    BddAbove { r : ℝ | ∃ t : Fin n → ℝ, r = distSqToLattice B t } := by
  refine ⟨(∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2) * (n : ℝ), ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨y, hy, heq⟩ := distSqToLattice_eq_cube_rep hB t
  rw [heq]
  calc distSqToLattice B (B.mulVec y)
      ≤ sqNorm (B.mulVec y - latticePoint B 0) := distSqToLattice_le B (B.mulVec y) 0
    _ = sqNorm (B.mulVec y) := by simp
    _ ≤ (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2) * sqNorm y := sqNorm_mulVec_le B y
    _ ≤ (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2) * (n : ℝ) := by
        have hF : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
        have hySq : sqNorm y ≤ (n : ℝ) := by
          unfold sqNorm
          calc ∑ i : Fin n, (y i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have h0 := (hy i).1
                have h1 := (hy i).2
                nlinarith
            _ = (n : ℝ) := by simp
        exact mul_le_mul_of_nonneg_left hySq hF

theorem exists_deep_hole {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    ∃ t : Fin n → ℝ, distSqToLattice B t = coveringRadiusSq B := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
  have hKcomp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKne : K.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  let g : (Fin n → ℝ) → ℝ := fun y => distSqToLattice B (B.mulVec y)
  have hgcont : Continuous g := by
    have hmul : Continuous (fun y : Fin n → ℝ => B.mulVec y) := by
      refine continuous_pi fun i => ?_
      change Continuous (fun y : Fin n → ℝ => ∑ j : Fin n, B i j * y j)
      exact continuous_finset_sum' Finset.univ (fun j (y : Fin n → ℝ) => B i j * y j)
        fun j _ => continuous_const.mul (continuous_apply j)
    exact (continuous_distSqToLattice hB).comp hmul
  obtain ⟨y0, _, hy0max⟩ := hKcomp.exists_isMaxOn hKne hgcont.continuousOn
  refine ⟨B.mulVec y0, ?_⟩
  have hall : ∀ t : Fin n → ℝ, distSqToLattice B t ≤ g y0 := by
    intro t
    obtain ⟨y, hy, heq⟩ := distSqToLattice_eq_cube_rep hB t
    rw [heq]
    exact hy0max (fun i _ => hy i)
  apply le_antisymm
  · exact le_csSup (bddAbove_distSqToLattice hB) ⟨B.mulVec y0, rfl⟩
  · refine csSup_le ⟨g y0, B.mulVec y0, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact hall t

lemma distSqToLattice_le_coveringRadiusSq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) (t : Fin n → ℝ) :
    distSqToLattice B t ≤ coveringRadiusSq B :=
  le_csSup (bddAbove_distSqToLattice hB) ⟨t, rfl⟩

lemma coveringRadiusSq_le_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) (R : ℝ) :
    coveringRadiusSq B ≤ R ↔ ∀ t : Fin n → ℝ, distSqToLattice B t ≤ R := by
  constructor
  · intro h t
    exact le_trans (distSqToLattice_le_coveringRadiusSq hB t) h
  · intro h
    refine csSup_le ⟨distSqToLattice B 0, 0, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact h t

lemma coveringRadiusSq_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    0 ≤ coveringRadiusSq B :=
  le_trans (distSqToLattice_nonneg B 0) (distSqToLattice_le_coveringRadiusSq hB 0)

/-! ### 5. Lattice similarity and invariance of transference product -/

/-- Two full-rank lattice bases `B₁, B₂` generate similar lattices iff
`B₂ = c Q B₁ U` for some `c > 0`, orthogonal `Q` (`Qᵀ Q = 1`), and unimodular `U ∈ GL_n(ℤ)`. -/
def Similar {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℤ),
    0 < c ∧ Qᵀ * Q = 1 ∧ IsUnit U.det ∧ B₂ = c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))

lemma isUnit_det_map_intCast {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    IsUnit (U.map (Int.cast : ℤ → ℝ)).det := by
  have hcast : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
    simpa using ((Int.castRingHom ℝ).map_det U).symm
  rw [hcast]
  exact hU.map (Int.castRingHom ℝ)

lemma isUnit_det_of_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    IsUnit Q.det := by
  have hdet : Q.det * Q.det = 1 := by
    have := congr_arg Matrix.det hQ
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
  exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet; norm_num at hdet

lemma isUnit_det_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) : IsUnit (c • B).det := by
  rw [Matrix.det_smul, Fintype.card_fin]
  exact ((IsUnit.mk0 c hc).pow n).mul hB

lemma Similar.refl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Similar B B := by
  refine ⟨1, 1, 1, zero_lt_one, by simp, by simp, ?_⟩
  have hmap : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  simp [hmap]

lemma Similar.isUnit_det {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : Similar B₁ B₂) (hB₁ : IsUnit B₁.det) : IsUnit B₂.det := by
  rcases h with ⟨c, Q, U, hc, hQ, hU, rfl⟩
  refine isUnit_det_smul (ne_of_gt hc) ?_
  rw [Matrix.det_mul, Matrix.det_mul]
  exact ((isUnit_det_of_orthogonal hQ).mul hB₁).mul (isUnit_det_map_intCast hU)

lemma mul_transpose_eq_one_of_transpose_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ

lemma map_intCast_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℤ) :
    (U * V).map (Int.cast : ℤ → ℝ) =
      U.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

lemma map_intCast_one {n : ℕ} :
    ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma map_intCast_transpose {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    Uᵀ.map (Int.cast : ℤ → ℝ) = (U.map (Int.cast : ℤ → ℝ))ᵀ := by
  ext i j; simp

lemma Similar.symm {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} (h : Similar B₁ B₂) :
    Similar B₂ B₁ := by
  rcases h with ⟨c, Q, U, hc, hQ, hU, rfl⟩
  have hUinv : IsUnit U⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hU.ringInverse
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hQQt : Q * Qᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hQ
  refine ⟨c⁻¹, Qᵀ, U⁻¹, inv_pos.mpr hc, by simpa [Matrix.transpose_transpose] using hQQt,
    hUinv, ?_⟩
  have hcast : U.map (Int.cast : ℤ → ℝ) * U⁻¹.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, hUU, map_intCast_one]
  calc B₁ = (c⁻¹ * c) • (1 * B₁ * 1) := by simp [ne_of_gt hc]
    _ = (c⁻¹ * c) • ((Qᵀ * Q) * B₁ * (U.map (Int.cast : ℤ → ℝ) * U⁻¹.map (Int.cast : ℤ → ℝ))) := by
        rw [hQ, hcast]
    _ = c⁻¹ • (Qᵀ * (c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))) * U⁻¹.map (Int.cast : ℤ → ℝ)) := by
        simp [smul_smul, Matrix.mul_assoc]

lemma Similar.trans {n : ℕ} {B₁ B₂ B₃ : Matrix (Fin n) (Fin n) ℝ}
    (h₁₂ : Similar B₁ B₂) (h₂₃ : Similar B₂ B₃) : Similar B₁ B₃ := by
  rcases h₁₂ with ⟨c₁, Q₁, U₁, hc₁, hQ₁, hU₁, rfl⟩
  rcases h₂₃ with ⟨c₂, Q₂, U₂, hc₂, hQ₂, hU₂, rfl⟩
  refine ⟨c₂ * c₁, Q₂ * Q₁, U₁ * U₂, mul_pos hc₂ hc₁, ?_, ?_, ?_⟩
  · calc (Q₂ * Q₁)ᵀ * (Q₂ * Q₁) = Q₁ᵀ * (Q₂ᵀ * Q₂) * Q₁ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ₂, Matrix.mul_one, hQ₁]
  · rw [Matrix.det_mul]
    exact hU₁.mul hU₂
  · rw [map_intCast_mul]
    simp [smul_smul, Matrix.mul_assoc]

/-- Gram-matrix characterization of lattice similarity (no polar decomposition needed!). -/
theorem similar_iff_gram {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (hB₁ : IsUnit B₁.det) (hB₂ : IsUnit B₂.det) :
    Similar B₁ B₂ ↔
      ∃ (c : ℝ) (U : Matrix (Fin n) (Fin n) ℤ),
        0 < c ∧ IsUnit U.det ∧
        gram B₂ = (c ^ 2) • ((U.map (Int.cast : ℤ → ℝ))ᵀ * gram B₁ * U.map (Int.cast : ℤ → ℝ)) := by
  constructor
  · rintro ⟨c, Q, U, hc, hQ, hU, rfl⟩
    refine ⟨c, U, hc, hU, ?_⟩
    unfold gram
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq]
    congr 1
    calc (U.map (Int.cast : ℤ → ℝ))ᵀ * (B₁ᵀ * Qᵀ) * (Q * B₁ * U.map (Int.cast : ℤ → ℝ))
        = (U.map (Int.cast : ℤ → ℝ))ᵀ * B₁ᵀ * (Qᵀ * Q) * B₁ * U.map (Int.cast : ℤ → ℝ) := by
            simp [Matrix.mul_assoc]
      _ = (U.map (Int.cast : ℤ → ℝ))ᵀ * (B₁ᵀ * B₁) * U.map (Int.cast : ℤ → ℝ) := by
            rw [hQ, Matrix.mul_one]; simp [Matrix.mul_assoc]
  · rintro ⟨c, U, hc, hU, hG⟩
    let B₁' : Matrix (Fin n) (Fin n) ℝ := c • (B₁ * U.map (Int.cast : ℤ → ℝ))
    have hB₁' : IsUnit B₁'.det := by
      refine isUnit_det_smul (ne_of_gt hc) ?_
      rw [Matrix.det_mul]
      exact hB₁.mul (isUnit_det_map_intCast hU)
    let Q : Matrix (Fin n) (Fin n) ℝ := B₂ * B₁'⁻¹
    have hG' : gram B₁' = gram B₂ := by
      rw [hG]
      unfold gram B₁'
      simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← sq, Matrix.mul_assoc]
    refine ⟨c, Q, U, hc, ?_, hU, ?_⟩
    · calc Qᵀ * Q = (B₁'⁻¹)ᵀ * (B₂ᵀ * B₂) * B₁'⁻¹ := by
            simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (B₁'⁻¹)ᵀ * (B₁'ᵀ * B₁') * B₁'⁻¹ := by rw [← gram, ← hG', gram]
        _ = ((B₁' * B₁'⁻¹)ᵀ) * (B₁' * B₁'⁻¹) := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv B₁' hB₁', Matrix.transpose_one, Matrix.one_mul]
    · calc B₂ = B₂ * (B₁'⁻¹ * B₁') := by rw [Matrix.nonsing_inv_mul B₁' hB₁', Matrix.mul_one]
        _ = Q * B₁' := by simp [Q, Matrix.mul_assoc]
        _ = c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ)) := by
            simp [B₁', Matrix.mul_assoc]

lemma mulVec_unimodular_bijective {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    Function.Bijective U.mulVec := by
  refine ⟨?_, ?_⟩
  · intro x y h
    have := congr_arg U⁻¹.mulVec h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU] using this
  · intro y
    refine ⟨U⁻¹.mulVec y, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU, Matrix.one_mulVec]

lemma sqNorm_latticePoint_of_similar {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hQ : Qᵀ * Q = 1) (hB : B₂ = c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))) (z : Fin n → ℤ) :
    sqNorm (latticePoint B₂ z) = c ^ 2 * sqNorm (latticePoint B₁ (U.mulVec z)) := by
  rw [hB]
  unfold latticePoint
  rw [Matrix.smul_mulVec, sqNorm_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    sqNorm_orthogonal hQ, mulVec_intCastVec_map]

private lemma sInf_image_mul_pos {a : ℝ} (ha : 0 < a) {S : Set ℝ}
    (hS : S.Nonempty) (hbdd : BddBelow S) :
    sInf ((fun x => a * x) '' S) = a * sInf S := by
  apply le_antisymm
  · rw [← div_le_iff₀' ha]
    refine le_csInf hS fun x hx => ?_
    rw [div_le_iff₀' ha]
    obtain ⟨m, hm⟩ := hbdd
    refine csInf_le ⟨a * m, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (hm hy) (le_of_lt ha)
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) (le_of_lt ha)

private lemma sSup_image_mul_pos {a : ℝ} (ha : 0 < a) {S : Set ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove S) :
    sSup ((fun x => a * x) '' S) = a * sSup S := by
  apply le_antisymm
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) (le_of_lt ha)
  · rw [← le_div_iff₀' ha]
    refine csSup_le hS fun x hx => ?_
    rw [le_div_iff₀' ha]
    obtain ⟨M, hM⟩ := hbdd
    refine le_csSup ⟨a * M, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM hy) (le_of_lt ha)

lemma lambda1Sq_of_similar {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hc : 0 < c) (hQ : Qᵀ * Q = 1) (hU : IsUnit U.det)
    (hB : B₂ = c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))) :
    lambda1Sq B₂ = c ^ 2 * lambda1Sq B₁ := by
  have hbij := mulVec_unimodular_bijective hU
  have hset : { r : ℝ | ∃ z : Fin n → ℤ, z ≠ 0 ∧ r = sqNorm (latticePoint B₂ z) } =
      (fun x => c ^ 2 * x) '' { r : ℝ | ∃ w : Fin n → ℤ, w ≠ 0 ∧ r = sqNorm (latticePoint B₁ w) } := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨sqNorm (latticePoint B₁ (U.mulVec z)), ⟨U.mulVec z, ?_, rfl⟩, ?_⟩
      · intro h0
        apply hz
        exact hbij.1 (h0.trans (Matrix.mulVec_zero U).symm)
      · exact (sqNorm_latticePoint_of_similar hQ hB z).symm
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hbij.2 w
      refine ⟨z, ?_, ?_⟩
      · intro h0; apply hw; rw [h0, Matrix.mulVec_zero]
      · exact (sqNorm_latticePoint_of_similar hQ hB z).symm
  unfold lambda1Sq
  rw [hset]
  by_cases hne : ({ r : ℝ | ∃ w : Fin n → ℤ, w ≠ 0 ∧ r = sqNorm (latticePoint B₁ w) }).Nonempty
  · exact sInf_image_mul_pos (sq_pos_of_pos hc) hne
      ⟨0, by rintro _ ⟨w, _, rfl⟩; exact sqNorm_nonneg _⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

lemma distSqToLattice_of_similar {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hc : 0 < c) (hQ : Qᵀ * Q = 1) (hU : IsUnit U.det)
    (hB : B₂ = c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))) (t : Fin n → ℝ) :
    distSqToLattice B₂ (c • Q.mulVec t) = c ^ 2 * distSqToLattice B₁ t := by
  have hbij := mulVec_unimodular_bijective hU
  have hset : { r : ℝ | ∃ z : Fin n → ℤ, r = sqNorm (c • Q.mulVec t - latticePoint B₂ z) } =
      (fun x => c ^ 2 * x) '' { r : ℝ | ∃ w : Fin n → ℤ, r = sqNorm (t - latticePoint B₁ w) } := by
    ext r
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨sqNorm (t - latticePoint B₁ (U.mulVec z)), ⟨U.mulVec z, rfl⟩, ?_⟩
      dsimp only
      rw [hB]
      unfold latticePoint
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        mulVec_intCastVec_map, ← smul_sub, sqNorm_smul, ← Matrix.mulVec_sub, sqNorm_orthogonal hQ]
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hbij.2 w
      refine ⟨z, ?_⟩
      dsimp only
      rw [hB]
      unfold latticePoint
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        mulVec_intCastVec_map, ← smul_sub, sqNorm_smul, ← Matrix.mulVec_sub, sqNorm_orthogonal hQ]
  unfold distSqToLattice
  rw [hset]
  have hne : ({ r : ℝ | ∃ w : Fin n → ℤ, r = sqNorm (t - latticePoint B₁ w) }).Nonempty :=
    ⟨sqNorm (t - latticePoint B₁ 0), 0, rfl⟩
  exact sInf_image_mul_pos (sq_pos_of_pos hc) hne
    ⟨0, by rintro _ ⟨w, rfl⟩; exact sqNorm_nonneg _⟩

lemma coveringRadiusSq_of_similar {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hc : 0 < c) (hQ : Qᵀ * Q = 1) (hU : IsUnit U.det) (hB₁ : IsUnit B₁.det)
    (hB : B₂ = c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))) :
    coveringRadiusSq B₂ = c ^ 2 * coveringRadiusSq B₁ := by
  have hQQt : Q * Qᵀ = 1 := mul_transpose_eq_one_of_transpose_mul hQ
  have hset : { r : ℝ | ∃ s : Fin n → ℝ, r = distSqToLattice B₂ s } =
      (fun x => c ^ 2 * x) '' { r : ℝ | ∃ t : Fin n → ℝ, r = distSqToLattice B₁ t } := by
    ext r
    constructor
    · rintro ⟨s, rfl⟩
      let t : Fin n → ℝ := c⁻¹ • Qᵀ.mulVec s
      have hs : c • Q.mulVec t = s := by
        dsimp [t]
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul,
          Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
      refine ⟨distSqToLattice B₁ t, ⟨t, rfl⟩, ?_⟩
      dsimp only
      rw [← distSqToLattice_of_similar hc hQ hU hB t, hs]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨c • Q.mulVec t, (distSqToLattice_of_similar hc hQ hU hB t).symm⟩
  unfold coveringRadiusSq
  rw [hset]
  have hne : ({ r : ℝ | ∃ t : Fin n → ℝ, r = distSqToLattice B₁ t }).Nonempty :=
    ⟨distSqToLattice B₁ 0, 0, rfl⟩
  exact sSup_image_mul_pos (sq_pos_of_pos hc) hne (bddAbove_distSqToLattice hB₁)

lemma dualBasis_of_similar {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hc : 0 < c) (hQ : Qᵀ * Q = 1) (hU : IsUnit U.det) (hB₁ : IsUnit B₁.det)
    (hB : B₂ = c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))) :
    dualBasis B₂ = c⁻¹ • (Q * dualBasis B₁ * (U⁻¹ᵀ).map (Int.cast : ℤ → ℝ)) := by
  unfold dualBasis
  refine Matrix.inv_eq_right_inv ?_
  calc B₂ᵀ * (c⁻¹ • (Q * (B₁ᵀ)⁻¹ * (U⁻¹ᵀ).map (Int.cast : ℤ → ℝ)))
      = (c⁻¹ * c) • ((U.map (Int.cast : ℤ → ℝ))ᵀ * B₁ᵀ * (Qᵀ * Q) * (B₁ᵀ)⁻¹ *
          (U⁻¹ᵀ).map (Int.cast : ℤ → ℝ)) := by
          rw [hB]
          simp [Matrix.transpose_smul, Matrix.transpose_mul, smul_smul, Matrix.mul_assoc]
    _ = (U.map (Int.cast : ℤ → ℝ))ᵀ * (B₁ᵀ * (B₁ᵀ)⁻¹) * (U⁻¹ᵀ).map (Int.cast : ℤ → ℝ) := by
          rw [inv_mul_cancel₀ (ne_of_gt hc), one_smul, hQ, Matrix.mul_one]
          simp [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv B₁ᵀ (isUnit_det_transpose hB₁), Matrix.mul_one]
          rw [map_intCast_transpose, ← Matrix.transpose_mul, ← map_intCast_mul,
            Matrix.nonsing_inv_mul U hU, map_intCast_one, Matrix.transpose_one]

/-- The squared transference product `μ(Λ)² λ₁(Λ^*)²` is invariant under lattice similarity. -/
theorem Similar.transferenceSq_eq {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : Similar B₁ B₂) (hB₁ : IsUnit B₁.det) :
    coveringRadiusSq B₂ * lambda1Sq (dualBasis B₂) =
      coveringRadiusSq B₁ * lambda1Sq (dualBasis B₁) := by
  rcases h with ⟨c, Q, U, hc, hQ, hU, hB⟩
  have hcov := coveringRadiusSq_of_similar hc hQ hU hB₁ hB
  have hdual := dualBasis_of_similar hc hQ hU hB₁ hB
  have hUinvT : IsUnit (U⁻¹ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact hU.ringInverse
  have hlam := lambda1Sq_of_similar (inv_pos.mpr hc) hQ hUinvT hdual
  rw [hcov, hlam]
  have hcne : c ≠ 0 := ne_of_gt hc
  field_simp [hcne]

/-- The transference product `μ(Λ) λ₁(Λ^*)` is invariant under lattice similarity. -/
theorem Similar.transferenceProduct_eq {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : Similar B₁ B₂) (hB₁ : IsUnit B₁.det) :
    transferenceProduct B₂ = transferenceProduct B₁ := by
  unfold transferenceProduct
  rw [h.transferenceSq_eq hB₁]

/-! ### 6. Universal lower bound and ellipsoidal flatness equivalence -/

/-- Universal transference lower bound: for every `n ≥ 1` and every full-rank lattice `Λ`,
`μ(Λ)² λ₁(Λ^*)² ≥ 1/4` (hence `μ(Λ) λ₁(Λ^*) ≥ 1/2`). -/
theorem transference_lower_bound {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) :
    (1 : ℝ) / 4 ≤ coveringRadiusSq B * lambda1Sq (dualBasis B) := by
  have hBdual : IsUnit (dualBasis B).det := isUnit_det_dualBasis hB
  obtain ⟨w, hw, hwEq⟩ := exists_shortest_nonzero hn hBdual
  let u : Fin n → ℝ := latticePoint (dualBasis B) w
  have huPos : 0 < sqNorm u := by
    rw [hwEq]
    exact lambda1Sq_pos hn hBdual
  let t : Fin n → ℝ := (1 / (2 * sqNorm u)) • u
  have hdist : 1 / (4 * sqNorm u) ≤ distSqToLattice B t := by
    rw [le_distSqToLattice_iff]
    intro z
    have hdot_uz : dot (latticePoint B z) u = ((∑ i : Fin n, z i * w i : ℤ) : ℝ) :=
      dot_latticePoint_dual hB z w
    let k : ℤ := ∑ i : Fin n, z i * w i
    have hdot_t : dot (t - latticePoint B z) u = 1 / 2 - (k : ℝ) := by
      rw [dot_sub_left, dot_smul_left, dot_self_eq_sqNorm, hdot_uz]
      dsimp only [k]
      field_simp [ne_of_gt huPos]
    have habs : (1 : ℝ) / 2 ≤ |1 / 2 - (k : ℝ)| := by
      rcases le_or_gt k 0 with hk | hk
      · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hk)
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hsq : (1 : ℝ) / 4 ≤ (dot (t - latticePoint B z) u) ^ 2 := by
      rw [hdot_t]
      have h1 : ((1 : ℝ) / 2) ^ 2 ≤ (|1 / 2 - (k : ℝ)|) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) habs 2
      rw [sq_abs] at h1
      linarith
    have hcs := dot_sq_le_sqNorm_mul_sqNorm (t - latticePoint B z) u
    have hmul : (1 : ℝ) / 4 ≤ sqNorm (t - latticePoint B z) * sqNorm u := le_trans hsq hcs
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcov : 1 / (4 * sqNorm u) ≤ coveringRadiusSq B :=
    le_trans hdist (distSqToLattice_le_coveringRadiusSq hB t)
  rw [← hwEq]
  have h4 : (1 : ℝ) / 4 = (1 / (4 * sqNorm u)) * sqNorm u := by
    field_simp [ne_of_gt huPos]
  rw [h4]
  exact mul_le_mul_of_nonneg_right hcov (le_of_lt huPos)

theorem transferenceProduct_lower_bound {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) :
    (1 : ℝ) / 2 ≤ transferenceProduct B := by
  unfold transferenceProduct
  have h := transference_lower_bound hn hB
  have h1 : (1 : ℝ) / 2 = Real.sqrt ((1 : ℝ) / 4) := by
    rw [show (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1]
  exact Real.sqrt_le_sqrt h

/-- Open ball of radius `r` centered at `c` contains no lattice points of `Λ = B ℤ^n`. -/
def IsLatticeFreeBall {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (r : ℝ) : Prop :=
  ∀ z : Fin n → ℤ, r ^ 2 ≤ sqNorm (c - latticePoint B z)

/-- Lattice width of a Euclidean ball of radius `r` with respect to `Λ`: `2 r λ₁(Λ^*)`. -/
noncomputable def latticeWidthBall {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : ℝ :=
  2 * r * Real.sqrt (lambda1Sq (dualBasis B))

/-- Ellipsoidal flatness equivalence for a fixed lattice `Λ = B ℤ^n`: the supremum lattice width
of a `Λ`-free Euclidean ball equals `2 μ(Λ) λ₁(Λ^*)`. -/
theorem ellipsoid_flatness_eq_two_transference {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    sSup { w : ℝ | ∃ (c : Fin n → ℝ) (r : ℝ), 0 ≤ r ∧ IsLatticeFreeBall B c r ∧
        w = latticeWidthBall B r } = 2 * transferenceProduct B := by
  have hBdual : IsUnit (dualBasis B).det := isUnit_det_dualBasis hB
  have hlamPos : 0 < lambda1Sq (dualBasis B) := lambda1Sq_pos hn hBdual
  have hcovNN : 0 ≤ coveringRadiusSq B := coveringRadiusSq_nonneg hB
  obtain ⟨t0, ht0⟩ := exists_deep_hole hB
  let r0 : ℝ := Real.sqrt (coveringRadiusSq B)
  have hr0_free : IsLatticeFreeBall B t0 r0 := by
    intro z
    dsimp [r0]
    rw [Real.sq_sqrt hcovNN, ← ht0]
    exact distSqToLattice_le B t0 z
  have hr0_w : latticeWidthBall B r0 = 2 * transferenceProduct B := by
    unfold latticeWidthBall transferenceProduct
    dsimp [r0]
    rw [Real.sqrt_mul hcovNN]
    ring
  have hmem : 2 * transferenceProduct B ∈
      { w : ℝ | ∃ (c : Fin n → ℝ) (r : ℝ), 0 ≤ r ∧ IsLatticeFreeBall B c r ∧
        w = latticeWidthBall B r } :=
    ⟨t0, r0, Real.sqrt_nonneg _, hr0_free, hr0_w.symm⟩
  have hupper : ∀ w ∈ { w : ℝ | ∃ (c : Fin n → ℝ) (r : ℝ), 0 ≤ r ∧ IsLatticeFreeBall B c r ∧
        w = latticeWidthBall B r }, w ≤ 2 * transferenceProduct B := by
    rintro _ ⟨c, r, hr, hfree, rfl⟩
    have hr2 : r ^ 2 ≤ coveringRadiusSq B := by
      have h1 : r ^ 2 ≤ distSqToLattice B c := (le_distSqToLattice_iff B c (r ^ 2)).mpr hfree
      exact le_trans h1 (distSqToLattice_le_coveringRadiusSq hB c)
    have hrle : r ≤ r0 := by
      rw [← Real.sqrt_sq hr]
      exact Real.sqrt_le_sqrt hr2
    rw [← hr0_w]
    unfold latticeWidthBall
    have hsq : 0 ≤ Real.sqrt (lambda1Sq (dualBasis B)) := Real.sqrt_nonneg _
    nlinarith
  apply le_antisymm
  · exact csSup_le ⟨2 * transferenceProduct B, hmem⟩ hupper
  · exact le_csSup ⟨2 * transferenceProduct B, hupper⟩ hmem

/-- Open ellipsoid `{ c + A x : ‖x‖ < 1 }` is `ℤ^n`-free. -/
def IsIntFreeEllipsoid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ z : Fin n → ℤ, 1 ≤ sqNorm (A⁻¹.mulVec (intCastVec z - c))

/-- Lattice width of the ellipsoid `A(B_2^n) + c` with respect to `ℤ^n`:
`inf_{u ∈ ℤ^n \ {0}} 2 ‖Aᵀ u‖_2`. -/
noncomputable def ellipsoidLatticeWidth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf { w : ℝ | ∃ u : Fin n → ℤ, u ≠ 0 ∧ w = 2 * Real.sqrt (sqNorm (Aᵀ.mulVec (intCastVec u))) }

/-- Hollow ellipsoids `A(B_2^n) + c` for `ℤ^n` correspond bijectively to hollow unit balls
`B_2^n + A⁻¹ c` for the lattice `Λ = A⁻¹(ℤ^n)`. -/
theorem isIntFreeEllipsoid_iff_isLatticeFreeBall {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (c : Fin n → ℝ) :
    IsIntFreeEllipsoid A c ↔ IsLatticeFreeBall A⁻¹ (A⁻¹.mulVec c) 1 := by
  unfold IsIntFreeEllipsoid IsLatticeFreeBall latticePoint
  refine forall_congr' fun z => ?_
  have h : A⁻¹.mulVec (intCastVec z - c) = -(A⁻¹.mulVec c - A⁻¹.mulVec (intCastVec z)) := by
    rw [Matrix.mulVec_sub, neg_sub]
  rw [h, sqNorm_neg, one_pow]

/-- The `ℤ^n`-lattice width of `A(B_2^n) + c` equals `2 λ₁((A⁻¹)^*)`. -/
theorem ellipsoidLatticeWidth_eq {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) :
    ellipsoidLatticeWidth A = 2 * Real.sqrt (lambda1Sq (dualBasis A⁻¹)) := by
  have hAinv : IsUnit A⁻¹.det := isUnit_det_inv hA
  have hdual : dualBasis A⁻¹ = Aᵀ := by
    unfold dualBasis
    rw [← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv A hA]
  have hAdual : IsUnit (dualBasis A⁻¹).det := isUnit_det_dualBasis hAinv
  obtain ⟨u0, hu0, hu0Eq⟩ := exists_shortest_nonzero hn hAdual
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨u0, hu0, ?_⟩
    · rintro _ ⟨u, _, rfl⟩; positivity
    · rw [← hu0Eq, hdual]; rfl
  · refine le_csInf ⟨2 * Real.sqrt (sqNorm (Aᵀ.mulVec (intCastVec u0))), u0, hu0, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hle : lambda1Sq (dualBasis A⁻¹) ≤ sqNorm (Aᵀ.mulVec (intCastVec u)) := by
      have := lambda1Sq_le (dualBasis A⁻¹) hu
      simpa [hdual, latticePoint] using this
    have := Real.sqrt_le_sqrt hle
    linarith

/-- Every `ℤ^n`-free ellipsoid `A(B_2^n) + c` has lattice width at most `2 μ(A⁻¹ ℤ^n) λ₁(Aᵀ ℤ^n)`. -/
theorem ellipsoidLatticeWidth_le_two_transference {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) {c : Fin n → ℝ}
    (hfree : IsIntFreeEllipsoid A c) :
    ellipsoidLatticeWidth A ≤ 2 * transferenceProduct A⁻¹ := by
  rw [ellipsoidLatticeWidth_eq hn hA]
  have hAinv : IsUnit A⁻¹.det := isUnit_det_inv hA
  have hball := (isIntFreeEllipsoid_iff_isLatticeFreeBall c).mp hfree
  have h1 : (1 : ℝ) ≤ coveringRadiusSq A⁻¹ := by
    have hd : 1 ≤ distSqToLattice A⁻¹ (A⁻¹.mulVec c) := by
      rw [le_distSqToLattice_iff]
      intro z
      simpa using hball z
    exact le_trans hd (distSqToLattice_le_coveringRadiusSq hAinv _)
  unfold transferenceProduct
  have hlam : 0 ≤ lambda1Sq (dualBasis A⁻¹) := lambda1Sq_nonneg hn _
  have hmul : lambda1Sq (dualBasis A⁻¹) ≤ coveringRadiusSq A⁻¹ * lambda1Sq (dualBasis A⁻¹) := by
    nlinarith
  have := Real.sqrt_le_sqrt hmul
  linarith

/-! ### 7. Upper pairs helper, obtuse superbases, and Voronoi's first kind -/

/-- Ordered pairs `(i, j)` in `Fin m × Fin m` with `i < j`. -/
def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2)

lemma mem_upperPairs {m : ℕ} {p : Fin m × Fin m} :
    p ∈ upperPairs m ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- Double-counting identity for symmetric functions vanishing on the diagonal. -/
lemma two_mul_sum_upperPairs {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 * ∑ p ∈ upperPairs m, f p.1 p.2 = ∑ i : Fin m, ∑ j : Fin m, f i j := by
  have hfull : ∑ i : Fin m, ∑ j : Fin m, f i j =
      ∑ p : Fin m × Fin m, f p.1 p.2 :=
    (Fintype.sum_prod_type (fun p : Fin m × Fin m => f p.1 p.2)).symm
  rw [hfull]
  have hlt : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p _; exact hsymm p.1 p.2
  have hsplit : ∑ p : Fin m × Fin m, f p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), f p.1 p.2 +
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p.1 p.2 +
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), f p.1 p.2 := by
    have hdisj1 : Disjoint
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; exact lt_asymm h1 h2
    have hdisj2 : Disjoint
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
         Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1))
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h
      · exact ne_of_lt h hp2
      · exact ne_of_gt h hp2
    have hunion :
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
         Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) ∪
        Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2) = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hdiagSum : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), f p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, hdiag]
  unfold upperPairs
  linarith

/-- An obtuse superbase for the lattice with basis `B`: vectors `v_0, v_1, ..., v_n`
with `v_{j+1} = b_j`, `∑ v_i = 0`, and `⟨v_i, v_j⟩ ≤ 0` for all `i ≠ j`. -/
structure ObtuseSuperbase {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) where
  v : Fin (n + 1) → (Fin n → ℝ)
  basis_eq : ∀ j : Fin n, v j.succ = basisVec B j
  sum_zero : ∑ i : Fin (n + 1), v i = 0
  obtuse : ∀ i j : Fin (n + 1), i ≠ j → dot (v i) (v j) ≤ 0

/-- A full-rank lattice `Λ = B ℤ^n` is of Voronoi's first kind iff it admits an obtuse
superbase after some unimodular change of basis. -/
def IsVoronoiFirstKind {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧
    Nonempty (ObtuseSuperbase (B * U.map (Int.cast : ℤ → ℝ)))

namespace ObtuseSuperbase

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (S : ObtuseSuperbase B)

/-- Selling conorm `p_{ij} = -⟨v_i, v_j⟩`. -/
def conorm (i j : Fin (n + 1)) : ℝ :=
  -dot (S.v i) (S.v j)

lemma conorm_symm (i j : Fin (n + 1)) : S.conorm i j = S.conorm j i := by
  simp [conorm, dot_comm]

lemma conorm_nonneg {i j : Fin (n + 1)} (hij : i ≠ j) : 0 ≤ S.conorm i j := by
  unfold conorm
  linarith [S.obtuse i j hij]

/-- Total conorm `S(Λ) = ∑_{0 ≤ i < j ≤ n} p_{ij}`. -/
def totalConorm : ℝ :=
  ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2

/-- Key identity: `sqNorm (v i) = ∑_{j ≠ i} p_{ij}`. -/
lemma sqNorm_v_eq_sum_conorm (i : Fin (n + 1)) :
    sqNorm (S.v i) = ∑ j ∈ Finset.univ.erase i, S.conorm i j := by
  have h0 : dot (S.v i) (∑ j : Fin (n + 1), S.v j) = 0 := by
    rw [S.sum_zero, dot_zero_right]
  rw [dot_sum_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), dot_self_eq_sqNorm] at h0
  unfold conorm
  rw [Finset.sum_neg_distrib]
  linarith

/-- Double-counting identity: `2 * totalConorm = ∑_i ‖v_i‖²`. -/
lemma two_mul_totalConorm :
    2 * S.totalConorm = ∑ i : Fin (n + 1), sqNorm (S.v i) := by
  let f : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => if i = j then 0 else S.conorm i j
  have h1 : S.totalConorm = ∑ p ∈ upperPairs (n + 1), f p.1 p.2 := by
    unfold totalConorm
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
    simp [f, hne]
  rw [h1, two_mul_sum_upperPairs f
    (fun i j => by
      by_cases h : i = j
      · subst h; simp [f]
      · have h' : j ≠ i := Ne.symm h
        simp [f, h, h', S.conorm_symm])
    (fun i => by simp [f])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.sqNorm_v_eq_sum_conorm i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [f, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [hne]

lemma totalConorm_pos (hn : 0 < n) (hB : IsUnit B.det) : 0 < S.totalConorm := by
  have h2 := S.two_mul_totalConorm
  let j0 : Fin n := ⟨0, hn⟩
  have hv0 : S.v j0.succ ≠ 0 := by
    rw [S.basis_eq j0]
    intro hzero
    have hlp : latticePoint B (Pi.single j0 1) = 0 := by
      rw [latticePoint_eq_sum]
      simp [Pi.single_apply, hzero]
    have hsingle : (Pi.single j0 (1 : ℤ) : Fin n → ℤ) = 0 :=
      (latticePoint_eq_zero_iff hB _).mp hlp
    have := congr_fun hsingle j0
    simp at this
  have hpos : 0 < sqNorm (S.v j0.succ) := (sqNorm_pos_iff _).mpr hv0
  have hsum : sqNorm (S.v j0.succ) ≤ ∑ i : Fin (n + 1), sqNorm (S.v i) :=
    Finset.single_le_sum (fun i _ => sqNorm_nonneg _) (Finset.mem_univ j0.succ)
  linarith

/-- Cut-norm identity: `‖∑_{i ∈ U} v_i‖² = ∑_{i ∈ U} ∑_{j ∈ Uᶜ} p_{ij}`. -/
theorem sqNorm_subset_sum (U : Finset (Fin (n + 1))) :
    sqNorm (∑ i ∈ U, S.v i) = ∑ i ∈ U, ∑ j ∈ Uᶜ, S.conorm i j := by
  have hcomp : ∑ i ∈ U, S.v i = -(∑ j ∈ Uᶜ, S.v j) := by
    have htot : ∑ i ∈ U, S.v i + ∑ j ∈ Uᶜ, S.v j = 0 := by
      rw [Finset.sum_add_sum_compl, S.sum_zero]
    exact eq_neg_of_add_eq_zero_left htot
  rw [← dot_self_eq_sqNorm]
  conv_lhs => rhs; rw [hcomp]
  rw [dot_neg_right, dot_sum_left]
  simp_rw [dot_sum_right, ← Finset.sum_neg_distrib]
  rfl

/-- Every partial sum `∑_{i ∈ U} v_i` for a proper nonempty subset `U` is a nonzero lattice vector. -/
lemma subset_sum_ne_zero (hB : IsUnit B.det) (U : Finset (Fin (n + 1)))
    (hne : U.Nonempty) (hfull : U ≠ Finset.univ) :
    ∑ i ∈ U, S.v i ≠ 0 := by
  -- Either `0 ∉ U` (so `U` is a nonempty subset of `{1..n}`) or `0 ∈ U` (so `Uᶜ` is a nonempty
  -- subset of `{1..n}` and `∑_{i ∈ U} v_i = -∑_{i ∈ Uᶜ} v_i`).
  have haux : ∀ W : Finset (Fin (n + 1)), W.Nonempty → (0 : Fin (n + 1)) ∉ W →
      ∑ i ∈ W, S.v i ≠ 0 := by
    intro W hWne h0W hzero
    let z : Fin n → ℤ := fun j => if j.succ ∈ W then 1 else 0
    have hz_ne : z ≠ 0 := by
      obtain ⟨w, hwW⟩ := hWne
      have hw0 : w ≠ 0 := fun h => h0W (h ▸ hwW)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hw0
      intro hz0
      have := congr_fun hz0 j
      simp [z, hwW] at this
    have hlp : latticePoint B z = ∑ i ∈ W, S.v i := by
      rw [latticePoint_eq_sum]
      have hWsum : ∑ i ∈ W, S.v i = ∑ j : Fin n, if j.succ ∈ W then basisVec B j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ => i.pred (fun h => h0W (h ▸ ‹_›))) ?_ ?_ ?_ ?_
        · intro i hi
          have hi0 : i ≠ 0 := fun h => h0W (h ▸ hi)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
          exact hi
        · intro i₁ hi₁ i₂ hi₂ h
          have hi₁0 : i₁ ≠ 0 := fun h0 => h0W (h0 ▸ hi₁)
          have hi₂0 : i₂ ≠ 0 := fun h0 => h0W (h0 ▸ hi₂)
          calc i₁ = (i₁.pred hi₁0).succ := (Fin.succ_pred i₁ hi₁0).symm
            _ = (i₂.pred hi₂0).succ := by rw [h]
            _ = i₂ := Fin.succ_pred i₂ hi₂0
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.succ, hj, Fin.pred_succ j⟩
        · intro i hi
          have hi0 : i ≠ 0 := fun h0 => h0W (h0 ▸ hi)
          rw [← S.basis_eq, Fin.succ_pred]
      rw [hWsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.succ ∈ W
      · simp [z, hj]
      · simp [z, hj]
    rw [hzero] at hlp
    exact hz_ne ((latticePoint_eq_zero_iff hB z).mp hlp)
  by_cases h0 : (0 : Fin (n + 1)) ∈ U
  · have hUc_ne : Uᶜ.Nonempty := by
      by_contra h
      apply hfull
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact h ⟨x, Finset.mem_compl.mpr hx⟩
    have h0Uc : (0 : Fin (n + 1)) ∉ Uᶜ := by simp [h0]
    have hcomp : ∑ i ∈ U, S.v i = -(∑ j ∈ Uᶜ, S.v j) := by
      have htot : ∑ i ∈ U, S.v i + ∑ j ∈ Uᶜ, S.v j = 0 := by
        rw [Finset.sum_add_sum_compl, S.sum_zero]
      exact eq_neg_of_add_eq_zero_left htot
    rw [hcomp, neg_ne_zero]
    exact haux Uᶜ hUc_ne h0Uc
  · exact haux U hne h0

/-- Every proper nonempty cut of the obtuse superbase has strictly positive total conorm. -/
theorem cut_conorm_pos (hB : IsUnit B.det) (U : Finset (Fin (n + 1)))
    (hne : U.Nonempty) (hfull : U ≠ Finset.univ) :
    0 < ∑ i ∈ U, ∑ j ∈ Uᶜ, S.conorm i j := by
  rw [← S.sqNorm_subset_sum U, sqNorm_pos_iff]
  exact S.subset_sum_ne_zero hB U hne hfull

/-- Support graph `H(Λ)` on `Fin (n + 1)`: `i ~ j` iff `i ≠ j` and `p_{ij} > 0`. -/
def supportGraph : SimpleGraph (Fin (n + 1)) where
  Adj i j := i ≠ j ∧ 0 < S.conorm i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [S.conorm_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The support graph `H(Λ)` of every full-rank obtuse superbase is connected. -/
theorem supportGraph_connected (hB : IsUnit B.det) : S.supportGraph.Connected := by
  classical
  refine SimpleGraph.Connected.mk fun a b => ?_
  by_contra hnot
  let U : Finset (Fin (n + 1)) := Finset.univ.filter (fun x => S.supportGraph.Reachable a x)
  have haU : a ∈ U := by
    simp [U]
  have hbU : b ∉ U := by
    simp [U, hnot]
  have hUne : U.Nonempty := ⟨a, haU⟩
  have hUfull : U ≠ Finset.univ := by
    intro h
    apply hbU
    rw [h]
    exact Finset.mem_univ b
  have hpos := S.cut_conorm_pos hB U hUne hUfull
  have hzero : ∑ i ∈ U, ∑ j ∈ Uᶜ, S.conorm i j = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := by
      intro heq
      subst heq
      exact (Finset.mem_compl.mp hj) hi
    have hnonneg : 0 ≤ S.conorm i j := S.conorm_nonneg hij
    by_contra hne0
    have hgt : 0 < S.conorm i j := lt_of_le_of_ne hnonneg (Ne.symm hne0)
    have hadj : S.supportGraph.Adj i j := ⟨hij, hgt⟩
    have hri : S.supportGraph.Reachable a i := (Finset.mem_filter.mp hi).2
    have hrj : S.supportGraph.Reachable a j := hri.trans hadj.reachable
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩
    exact (Finset.mem_compl.mp hj) hjU
  linarith

end ObtuseSuperbase

end BanaszczykTransference

