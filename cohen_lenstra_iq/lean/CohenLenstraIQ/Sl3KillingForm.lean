import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The Killing Form on `𝔰𝔩₃`, Determinantal Orthogonality, and the `-3` Witt-Index Jump

This module formalizes the algebraic core of Bhargava's `3-moment-6.tex` parametrization
on the 8-dimensional Lie algebra `V = 𝔰𝔩₃` and explains why the Witt index of the
Killing quadratic form jumps from `3` to `4` precisely when `-3` is a square (e.g. over
`ℚ(√-3)`).

All main identities are proved over an arbitrary commutative ring `R` without dividing
by `2`, using `killingQuad2 X := -(X * X).trace` (which equals `2 * q(X)`):

1. **Traceless `3 × 3` matrices and the Killing form:**
   - `IsTraceless`, `killingBilin`, `killingQuad2`, `conjGL`.
   - `killingBilin_symm`, `killingBilin_self`, bilinearity and quadratic scaling lemmas.
   - `GL₃(R)`-conjugation invariance of `IsTraceless`, `killingBilin`, `killingQuad2`,
     and `det (s • X + t • Y + u • 1)`.
2. **Determinantal ternary cubic orthogonality identity:**
   - `minor2Sum` (sum of `2 × 2` principal minors).
   - `det_add_scalar_one : (A + u • 1).det = A.det + u * minor2Sum A + u ^ 2 * A.trace + u ^ 3`.
   - `two_mul_minor2Sum : 2 * minor2Sum A = A.trace ^ 2 - (A * A).trace`.
   - `two_mul_det_smul_add_smul_add_scalar`: for traceless, pairwise Killing-orthogonal,
     isotropic `X, Y ∈ M₃(R)`,
     `2 * (s • X + t • Y + u • 1).det = 2 * (s • X + t • Y).det + 2 * u ^ 3`.
   - Exact versions without the factor of `2` over any ring where `2` is regular
     (`∀ x : R, 2 * x = 0 → x = 0`), invertible (`[Invertible (2 : R)]`), or an integral
     domain of characteristic `≠ 2`.
3. **Explicit 4-dimensional totally isotropic subspace over `R` with `ω² + ω + 1 = 0`:**
   - Strictly upper-triangular matrix units `e12`, `e13`, `e23` and
     `diagOmega ω := Matrix.diagonal ![1, ω, ω ^ 2]`.
   - All four are traceless, isotropic, and pairwise Killing-orthogonal, so every linear
     combination `isoVec ω a b c d` is traceless and isotropic.
   - `isoVec_eq_zero_iff` and `linearIndependent_isoBasis` prove `R`-linear independence.
   - Corollary combining parts 2 and 3: any two matrices in this 4D subspace satisfy the
     ternary cubic orthogonality identity.
4. **Why `-3` controls the Witt-index jump:**
   - On the Cartan subalgebra spanned by `h1 = diag(1, -1, 0)` and `h2 = diag(0, 1, -1)`,
     the Gram matrix of `killingBilin` is `!![-2, 1; 1, -2]` with determinant `3`
     (quadratic form discriminant `-3`).
   - `killingQuad2 (a • h1 + b • h2) = -2 * (a ^ 2 - a * b + b ^ 2)`, with identity
     `4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2`.
   - Over any field `F` with `(2 : F) ≠ 0`, the Cartan plane admits a nonzero isotropic
     vector if and only if `IsSquare (-3 : F)`.
   - `killingQuad2_decomp` exhibits the orthogonal decomposition of `𝔰𝔩₃` into the
     Cartan plane and the three hyperbolic root planes `span{eᵢⱼ, eⱼᵢ}`.
-/

namespace CohenLenstraIQ.Sl3KillingForm

open Matrix

section CommRing

variable {R : Type*} [CommRing R]

/-! ### 1. Traceless `3 × 3` matrices and the Killing form -/

/-- A `3 × 3` matrix is traceless (lies in `𝔰𝔩₃(R)`). -/
def IsTraceless (X : Matrix (Fin 3) (Fin 3) R) : Prop :=
  X.trace = 0

/-- The normalized Killing bilinear form `B(X, Y) = -tr(X Y)` on `M₃(R)`. -/
def killingBilin (X Y : Matrix (Fin 3) (Fin 3) R) : R :=
  -(X * Y).trace

/-- Twice the normalized Killing quadratic form: `killingQuad2 X = -tr(X²) = 2 q(X)`.
Defined without dividing by `2` so that it works over an arbitrary commutative ring `R`. -/
def killingQuad2 (X : Matrix (Fin 3) (Fin 3) R) : R :=
  -(X * X).trace

/-- Conjugation action of `GL₃(R)` on `M₃(R)`: `g · X = g X g⁻¹`. -/
def conjGL (g : GL (Fin 3) R) (X : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  g.1 * X * (g⁻¹ : GL (Fin 3) R).1

theorem isTraceless_zero : IsTraceless (0 : Matrix (Fin 3) (Fin 3) R) := by
  simp [IsTraceless]

theorem isTraceless_add {X Y : Matrix (Fin 3) (Fin 3) R}
    (hX : IsTraceless X) (hY : IsTraceless Y) : IsTraceless (X + Y) := by
  unfold IsTraceless at hX hY ⊢
  simp [hX, hY]

theorem isTraceless_neg {X : Matrix (Fin 3) (Fin 3) R}
    (hX : IsTraceless X) : IsTraceless (-X) := by
  unfold IsTraceless at hX ⊢
  simp [hX]

theorem isTraceless_sub {X Y : Matrix (Fin 3) (Fin 3) R}
    (hX : IsTraceless X) (hY : IsTraceless Y) : IsTraceless (X - Y) := by
  unfold IsTraceless at hX hY ⊢
  simp [hX, hY]

theorem isTraceless_smul (c : R) {X : Matrix (Fin 3) (Fin 3) R}
    (hX : IsTraceless X) : IsTraceless (c • X) := by
  unfold IsTraceless at hX ⊢
  simp [hX]

/-- Symmetry of the Killing bilinear form. -/
theorem killingBilin_symm (X Y : Matrix (Fin 3) (Fin 3) R) :
    killingBilin X Y = killingBilin Y X := by
  rw [killingBilin, killingBilin, Matrix.trace_mul_comm]

/-- Consistency between `killingBilin` and `killingQuad2`. -/
theorem killingBilin_self (X : Matrix (Fin 3) (Fin 3) R) :
    killingBilin X X = killingQuad2 X := rfl

@[simp]
theorem killingBilin_zero_left (Y : Matrix (Fin 3) (Fin 3) R) :
    killingBilin 0 Y = 0 := by
  simp [killingBilin]

@[simp]
theorem killingBilin_zero_right (X : Matrix (Fin 3) (Fin 3) R) :
    killingBilin X 0 = 0 := by
  simp [killingBilin]

theorem killingBilin_add_left (X₁ X₂ Y : Matrix (Fin 3) (Fin 3) R) :
    killingBilin (X₁ + X₂) Y = killingBilin X₁ Y + killingBilin X₂ Y := by
  simp [killingBilin, add_mul]
  ring

theorem killingBilin_add_right (X Y₁ Y₂ : Matrix (Fin 3) (Fin 3) R) :
    killingBilin X (Y₁ + Y₂) = killingBilin X Y₁ + killingBilin X Y₂ := by
  simp [killingBilin, mul_add]
  ring

theorem killingBilin_smul_left (c : R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    killingBilin (c • X) Y = c * killingBilin X Y := by
  simp [killingBilin]

theorem killingBilin_smul_right (c : R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    killingBilin X (c • Y) = c * killingBilin X Y := by
  simp [killingBilin]

@[simp]
theorem killingQuad2_zero : killingQuad2 (0 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  simp [killingQuad2]

theorem killingQuad2_smul (c : R) (X : Matrix (Fin 3) (Fin 3) R) :
    killingQuad2 (c • X) = c ^ 2 * killingQuad2 X := by
  simp [killingQuad2]
  ring

theorem killingQuad2_add (X Y : Matrix (Fin 3) (Fin 3) R) :
    killingQuad2 (X + Y) = killingQuad2 X + 2 * killingBilin X Y + killingQuad2 Y := by
  simp only [killingQuad2, killingBilin, add_mul, mul_add, Matrix.trace_add]
  rw [Matrix.trace_mul_comm Y X]
  ring

/-- `trace` is invariant under `GL₃(R)`-conjugation. -/
theorem trace_conjGL (g : GL (Fin 3) R) (X : Matrix (Fin 3) (Fin 3) R) :
    (conjGL g X).trace = X.trace := by
  unfold conjGL
  rw [Matrix.trace_mul_comm (g.1 * X) (g⁻¹ : GL (Fin 3) R).1, ← Matrix.mul_assoc]
  have hinv : (g⁻¹ : GL (Fin 3) R).1 * g.1 = 1 :=
    congrArg Units.val (inv_mul_cancel g)
  rw [hinv, Matrix.one_mul]

/-- `IsTraceless` is preserved by `GL₃(R)`-conjugation. -/
theorem isTraceless_conjGL_iff (g : GL (Fin 3) R) (X : Matrix (Fin 3) (Fin 3) R) :
    IsTraceless (conjGL g X) ↔ IsTraceless X := by
  simp [IsTraceless, trace_conjGL]

theorem isTraceless_conjGL (g : GL (Fin 3) R) {X : Matrix (Fin 3) (Fin 3) R}
    (hX : IsTraceless X) : IsTraceless (conjGL g X) :=
  (isTraceless_conjGL_iff g X).mpr hX

theorem conjGL_mul (g : GL (Fin 3) R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    conjGL g X * conjGL g Y = conjGL g (X * Y) := by
  unfold conjGL
  have hinv : (g⁻¹ : GL (Fin 3) R).1 * g.1 = 1 :=
    congrArg Units.val (inv_mul_cancel g)
  calc
    (g.1 * X * (g⁻¹ : GL (Fin 3) R).1) * (g.1 * Y * (g⁻¹ : GL (Fin 3) R).1)
        = g.1 * X * ((g⁻¹ : GL (Fin 3) R).1 * g.1) * Y * (g⁻¹ : GL (Fin 3) R).1 := by
            simp [Matrix.mul_assoc]
    _ = g.1 * (X * Y) * (g⁻¹ : GL (Fin 3) R).1 := by
            rw [hinv, Matrix.mul_one]
            simp [Matrix.mul_assoc]

theorem conjGL_add (g : GL (Fin 3) R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    conjGL g (X + Y) = conjGL g X + conjGL g Y := by
  simp [conjGL, mul_add, add_mul]

theorem conjGL_smul (g : GL (Fin 3) R) (c : R) (X : Matrix (Fin 3) (Fin 3) R) :
    conjGL g (c • X) = c • conjGL g X := by
  simp [conjGL]

theorem conjGL_one (g : GL (Fin 3) R) :
    conjGL g 1 = 1 := by
  unfold conjGL
  rw [Matrix.mul_one]
  exact congrArg Units.val (mul_inv_cancel g)

/-- `GL₃(R)`-conjugation invariance of `killingBilin`. -/
theorem killingBilin_conjGL (g : GL (Fin 3) R) (X Y : Matrix (Fin 3) (Fin 3) R) :
    killingBilin (conjGL g X) (conjGL g Y) = killingBilin X Y := by
  simp [killingBilin, conjGL_mul, trace_conjGL]

/-- `GL₃(R)`-conjugation invariance of `killingQuad2`. -/
theorem killingQuad2_conjGL (g : GL (Fin 3) R) (X : Matrix (Fin 3) (Fin 3) R) :
    killingQuad2 (conjGL g X) = killingQuad2 X :=
  killingBilin_conjGL g X X

/-- `det` is invariant under `GL₃(R)`-conjugation. -/
theorem det_conjGL (g : GL (Fin 3) R) (X : Matrix (Fin 3) (Fin 3) R) :
    (conjGL g X).det = X.det := by
  unfold conjGL
  rw [Matrix.det_mul, Matrix.det_mul]
  have hinv : g.1.det * (g⁻¹ : GL (Fin 3) R).1.det = 1 := by
    rw [← Matrix.det_mul]
    have hmul : g.1 * (g⁻¹ : GL (Fin 3) R).1 = 1 :=
      congrArg Units.val (mul_inv_cancel g)
    rw [hmul, Matrix.det_one]
  calc
    g.1.det * X.det * (g⁻¹ : GL (Fin 3) R).1.det
        = (g.1.det * (g⁻¹ : GL (Fin 3) R).1.det) * X.det := by ring
    _ = X.det := by rw [hinv, one_mul]

/-- `GL₃(R)`-conjugation invariance of the ternary cubic `det (s • X + t • Y + u • 1)`. -/
theorem det_linearComb_conjGL (g : GL (Fin 3) R)
    (X Y : Matrix (Fin 3) (Fin 3) R) (s t u : R) :
    (s • conjGL g X + t • conjGL g Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      (s • X + t • Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det := by
  have h :
      s • conjGL g X + t • conjGL g Y + u • (1 : Matrix (Fin 3) (Fin 3) R) =
        conjGL g (s • X + t • Y + u • 1) := by
    rw [conjGL_add, conjGL_add, conjGL_smul, conjGL_smul, conjGL_smul, conjGL_one]
  rw [h, det_conjGL]

/-! ### 2. Determinantal Ternary Cubic Orthogonality Identity -/

/-- Sum of the three `2 × 2` principal minors of a `3 × 3` matrix `A`. -/
def minor2Sum (A : Matrix (Fin 3) (Fin 3) R) : R :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
  (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
  (A 1 1 * A 2 2 - A 1 2 * A 2 1)

/-- Characteristic polynomial expansion of `det (A + u • 1)` for `A ∈ M₃(R)`. -/
theorem det_add_scalar_one (A : Matrix (Fin 3) (Fin 3) R) (u : R) :
    (A + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      A.det + u * minor2Sum A + u ^ 2 * A.trace + u ^ 3 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three, minor2Sum]
  simp [Matrix.add_apply, Matrix.smul_apply]
  ring

/-- Newton's identity for `3 × 3` matrices over any commutative ring `R`:
`2 * minor2Sum A = (trace A)² - trace(A²)`. -/
theorem two_mul_minor2Sum (A : Matrix (Fin 3) (Fin 3) R) :
    2 * minor2Sum A = A.trace ^ 2 - (A * A).trace := by
  rw [minor2Sum, Matrix.trace_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Twice the characteristic polynomial expansion expressed purely via `det`, `trace`,
and `trace(A²)`. -/
theorem two_mul_det_add_scalar_one (A : Matrix (Fin 3) (Fin 3) R) (u : R) :
    2 * (A + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      2 * A.det + u * (A.trace ^ 2 - (A * A).trace) + 2 * u ^ 2 * A.trace + 2 * u ^ 3 := by
  rw [det_add_scalar_one]
  linear_combination u * two_mul_minor2Sum A

/-- If `A ∈ 𝔰𝔩₃(R)` is Killing-isotropic (`killingQuad2 A = 0`), then
`2 * det (A + u • 1) = 2 * det A + 2 * u³`. -/
theorem two_mul_det_add_scalar_of_isotropic (A : Matrix (Fin 3) (Fin 3) R) (u : R)
    (htr : IsTraceless A) (hiso : killingQuad2 A = 0) :
    2 * (A + u • (1 : Matrix (Fin 3) (Fin 3) R)).det = 2 * A.det + 2 * u ^ 3 := by
  have hAA : (A * A).trace = 0 := by
    have h := hiso
    unfold killingQuad2 at h
    exact neg_eq_zero.mp h
  rw [two_mul_det_add_scalar_one, htr, hAA]
  ring

/-- **Determinantal Ternary Cubic Orthogonality Identity** (over any commutative ring `R`):
for traceless `X, Y ∈ M₃(R)` with `tr(X²) = tr(Y²) = tr(XY) = 0`,
`2 * det (s • X + t • Y + u • 1) = 2 * det (s • X + t • Y) + 2 * u³`. -/
theorem two_mul_det_smul_add_smul_add_scalar
    (X Y : Matrix (Fin 3) (Fin 3) R) (s t u : R)
    (hX : X.trace = 0) (hY : Y.trace = 0)
    (hXX : (X * X).trace = 0) (hYY : (Y * Y).trace = 0) (hXY : (X * Y).trace = 0) :
    2 * (s • X + t • Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      2 * (s • X + t • Y).det + 2 * u ^ 3 := by
  apply two_mul_det_add_scalar_of_isotropic
  · exact isTraceless_add (isTraceless_smul s hX) (isTraceless_smul t hY)
  · rw [killingQuad2_add, killingQuad2_smul, killingQuad2_smul,
        killingBilin_smul_left, killingBilin_smul_right]
    simp [killingQuad2, killingBilin, hXX, hYY, hXY]

/-- Reformulation of `two_mul_det_smul_add_smul_add_scalar` using `IsTraceless`,
`killingQuad2`, and `killingBilin`. -/
theorem two_mul_det_smul_add_smul_add_scalar_of_killing
    (X Y : Matrix (Fin 3) (Fin 3) R) (s t u : R)
    (hX : IsTraceless X) (hY : IsTraceless Y)
    (hXX : killingQuad2 X = 0) (hYY : killingQuad2 Y = 0) (hXY : killingBilin X Y = 0) :
    2 * (s • X + t • Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      2 * (s • X + t • Y).det + 2 * u ^ 3 := by
  apply two_mul_det_smul_add_smul_add_scalar X Y s t u hX hY
  · exact neg_eq_zero.mp hXX
  · exact neg_eq_zero.mp hYY
  · exact neg_eq_zero.mp hXY

/-- Exact ternary cubic orthogonality identity whenever `2` is a non-zero-divisor in `R`. -/
theorem det_smul_add_smul_add_scalar_of_two_regular
    (h2 : ∀ x : R, 2 * x = 0 → x = 0)
    (X Y : Matrix (Fin 3) (Fin 3) R) (s t u : R)
    (hX : X.trace = 0) (hY : Y.trace = 0)
    (hXX : (X * X).trace = 0) (hYY : (Y * Y).trace = 0) (hXY : (X * Y).trace = 0) :
    (s • X + t • Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      (s • X + t • Y).det + u ^ 3 := by
  have h := two_mul_det_smul_add_smul_add_scalar X Y s t u hX hY hXX hYY hXY
  have hsub : 2 * ((s • X + t • Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det -
      ((s • X + t • Y).det + u ^ 3)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp (h2 _ hsub)

/-- Exact ternary cubic orthogonality identity when `2` is invertible in `R`. -/
theorem det_smul_add_smul_add_scalar_of_invertible [Invertible (2 : R)]
    (X Y : Matrix (Fin 3) (Fin 3) R) (s t u : R)
    (hX : X.trace = 0) (hY : Y.trace = 0)
    (hXX : (X * X).trace = 0) (hYY : (Y * Y).trace = 0) (hXY : (X * Y).trace = 0) :
    (s • X + t • Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      (s • X + t • Y).det + u ^ 3 := by
  apply det_smul_add_smul_add_scalar_of_two_regular _ X Y s t u hX hY hXX hYY hXY
  intro x hx
  have := congrArg (fun z => ⅟(2 : R) * z) hx
  simpa [← mul_assoc] using this

/-- Exact ternary cubic orthogonality identity over any integral domain with `2 ≠ 0`. -/
theorem det_smul_add_smul_add_scalar_of_ne_zero [IsDomain R] (h2 : (2 : R) ≠ 0)
    (X Y : Matrix (Fin 3) (Fin 3) R) (s t u : R)
    (hX : X.trace = 0) (hY : Y.trace = 0)
    (hXX : (X * X).trace = 0) (hYY : (Y * Y).trace = 0) (hXY : (X * Y).trace = 0) :
    (s • X + t • Y + u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      (s • X + t • Y).det + u ^ 3 := by
  apply det_smul_add_smul_add_scalar_of_two_regular _ X Y s t u hX hY hXX hYY hXY
  intro x hx
  exact (mul_eq_zero.mp hx).resolve_left h2

/-! ### 3. Explicit 4-Dimensional Totally Isotropic Subspace over `R` with `ω² + ω + 1 = 0` -/

/-- Strictly upper-triangular matrix unit `E₁₂ ∈ 𝔰𝔩₃(R)`. -/
def e12 : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- Strictly upper-triangular matrix unit `E₁₃ ∈ 𝔰𝔩₃(R)`. -/
def e13 : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- Strictly upper-triangular matrix unit `E₂₃ ∈ 𝔰𝔩₃(R)`. -/
def e23 : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 0; 0, 0, 1; 0, 0, 0]

/-- Diagonal Cartan element `diag(1, ω, ω²) ∈ 𝔰𝔩₃(R)` for `ω² + ω + 1 = 0`. -/
def diagOmega (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, ω, ω ^ 2]

/-- General element `a E₁₂ + b E₁₃ + c E₂₃ + d diag(1, ω, ω²)` of the 4-dimensional
totally isotropic subspace. -/
def isoVec (ω a b c d : R) : Matrix (Fin 3) (Fin 3) R :=
  a • e12 + b • e13 + c • e23 + d • diagOmega ω

theorem isTraceless_e12 : IsTraceless (e12 : Matrix (Fin 3) (Fin 3) R) := by
  simp [IsTraceless, e12, Matrix.trace_fin_three]

theorem isTraceless_e13 : IsTraceless (e13 : Matrix (Fin 3) (Fin 3) R) := by
  simp [IsTraceless, e13, Matrix.trace_fin_three]

theorem isTraceless_e23 : IsTraceless (e23 : Matrix (Fin 3) (Fin 3) R) := by
  simp [IsTraceless, e23, Matrix.trace_fin_three]

theorem isTraceless_diagOmega {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsTraceless (diagOmega ω) := by
  rw [IsTraceless, diagOmega, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hω

theorem killingQuad2_e12 : killingQuad2 (e12 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  simp [killingQuad2, e12, Matrix.trace_fin_three]

theorem killingQuad2_e13 : killingQuad2 (e13 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  simp [killingQuad2, e13, Matrix.trace_fin_three]

theorem killingQuad2_e23 : killingQuad2 (e23 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  simp [killingQuad2, e23, Matrix.trace_fin_three]

theorem killingQuad2_diagOmega {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    killingQuad2 (diagOmega ω) = 0 := by
  rw [killingQuad2, diagOmega, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -(ω ^ 2 - ω + 1) * hω

theorem killingBilin_e12_e13 :
    killingBilin (e12 : Matrix (Fin 3) (Fin 3) R) e13 = 0 := by
  simp [killingBilin, e12, e13, Matrix.trace_fin_three]

theorem killingBilin_e12_e23 :
    killingBilin (e12 : Matrix (Fin 3) (Fin 3) R) e23 = 0 := by
  simp [killingBilin, e12, e23, Matrix.trace_fin_three]

theorem killingBilin_e13_e23 :
    killingBilin (e13 : Matrix (Fin 3) (Fin 3) R) e23 = 0 := by
  simp [killingBilin, e13, e23, Matrix.trace_fin_three]

theorem killingBilin_e12_diagOmega (ω : R) :
    killingBilin (e12 : Matrix (Fin 3) (Fin 3) R) (diagOmega ω) = 0 := by
  rw [killingBilin, Matrix.trace_fin_three]
  simp [e12, diagOmega, Matrix.mul_apply, Fin.sum_univ_three]

theorem killingBilin_e13_diagOmega (ω : R) :
    killingBilin (e13 : Matrix (Fin 3) (Fin 3) R) (diagOmega ω) = 0 := by
  rw [killingBilin, Matrix.trace_fin_three]
  simp [e13, diagOmega, Matrix.mul_apply, Fin.sum_univ_three]

theorem killingBilin_e23_diagOmega (ω : R) :
    killingBilin (e23 : Matrix (Fin 3) (Fin 3) R) (diagOmega ω) = 0 := by
  rw [killingBilin, Matrix.trace_fin_three]
  simp [e23, diagOmega, Matrix.mul_apply, Fin.sum_univ_three]

/-- Every linear combination `isoVec ω a b c d` is traceless. -/
theorem isTraceless_isoVec {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b c d : R) :
    IsTraceless (isoVec ω a b c d) := by
  unfold isoVec
  exact isTraceless_add
    (isTraceless_add
      (isTraceless_add (isTraceless_smul a isTraceless_e12) (isTraceless_smul b isTraceless_e13))
      (isTraceless_smul c isTraceless_e23))
    (isTraceless_smul d (isTraceless_diagOmega hω))

/-- The 4-dimensional subspace spanned by `e12, e13, e23, diagOmega ω` is totally
isotropic under `killingBilin`. -/
theorem killingBilin_isoVec {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    killingBilin (isoVec ω a₁ b₁ c₁ d₁) (isoVec ω a₂ b₂ c₂ d₂) = 0 := by
  simp only [isoVec, killingBilin_add_left, killingBilin_add_right,
             killingBilin_smul_left, killingBilin_smul_right]
  have h21_13 : killingBilin (e13 : Matrix (Fin 3) (Fin 3) R) e12 = 0 := by
    rw [killingBilin_symm]; exact killingBilin_e12_e13
  have h23_12 : killingBilin (e23 : Matrix (Fin 3) (Fin 3) R) e12 = 0 := by
    rw [killingBilin_symm]; exact killingBilin_e12_e23
  have h23_13 : killingBilin (e23 : Matrix (Fin 3) (Fin 3) R) e13 = 0 := by
    rw [killingBilin_symm]; exact killingBilin_e13_e23
  have hD_12 : killingBilin (diagOmega ω) e12 = 0 := by
    rw [killingBilin_symm]; exact killingBilin_e12_diagOmega ω
  have hD_13 : killingBilin (diagOmega ω) e13 = 0 := by
    rw [killingBilin_symm]; exact killingBilin_e13_diagOmega ω
  have hD_23 : killingBilin (diagOmega ω) e23 = 0 := by
    rw [killingBilin_symm]; exact killingBilin_e23_diagOmega ω
  rw [killingBilin_self, killingBilin_self, killingBilin_self, killingBilin_self,
      killingQuad2_e12, killingQuad2_e13, killingQuad2_e23, killingQuad2_diagOmega hω,
      killingBilin_e12_e13, killingBilin_e12_e23, killingBilin_e13_e23,
      killingBilin_e12_diagOmega, killingBilin_e13_diagOmega, killingBilin_e23_diagOmega,
      h21_13, h23_12, h23_13, hD_12, hD_13, hD_23]
  ring

/-- Every element `isoVec ω a b c d` is isotropic (`killingQuad2 = 0`). -/
theorem killingQuad2_isoVec {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b c d : R) :
    killingQuad2 (isoVec ω a b c d) = 0 :=
  killingBilin_isoVec hω a b c d a b c d

/-- Explicit linear independence criterion: `isoVec ω a b c d = 0` iff `a = b = c = d = 0`. -/
theorem isoVec_eq_zero_iff (ω a b c d : R) :
    isoVec ω a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h02 := congrFun (congrFun h 0) 2
    have h12 := congrFun (congrFun h 1) 2
    have h00 := congrFun (congrFun h 0) 0
    simp only [isoVec, e12, e13, e23, diagOmega, Matrix.add_apply, Matrix.smul_apply,
               Matrix.zero_apply, Matrix.diagonal_apply, smul_eq_mul,
               Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h02 h12 h00
    exact ⟨by simpa using h01, by simpa using h02, by simpa using h12, by simpa using h00⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [isoVec]

/-- The 4 matrices `![e12, e13, e23, diagOmega ω]` are `R`-linearly independent. -/
theorem linearIndependent_isoBasis (ω : R) :
    LinearIndependent R ![(e12 : Matrix (Fin 3) (Fin 3) R), e13, e23, diagOmega ω] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : isoVec ω (g 0) (g 1) (g 2) (g 3) = 0 := by
    rw [isoVec]
    simpa [Fin.sum_univ_four, add_assoc] using hg
  obtain ⟨h0, h1, h2, h3⟩ := (isoVec_eq_zero_iff ω (g 0) (g 1) (g 2) (g 3)).mp hsum
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Any two elements of the 4-dimensional totally isotropic subspace satisfy the
determinantal ternary cubic orthogonality identity. -/
theorem two_mul_det_isoVec_add_scalar {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ s t u : R) :
    2 * (s • isoVec ω a₁ b₁ c₁ d₁ + t • isoVec ω a₂ b₂ c₂ d₂ +
          u • (1 : Matrix (Fin 3) (Fin 3) R)).det =
      2 * (s • isoVec ω a₁ b₁ c₁ d₁ + t • isoVec ω a₂ b₂ c₂ d₂).det + 2 * u ^ 3 :=
  two_mul_det_smul_add_smul_add_scalar_of_killing _ _ s t u
    (isTraceless_isoVec hω a₁ b₁ c₁ d₁)
    (isTraceless_isoVec hω a₂ b₂ c₂ d₂)
    (killingQuad2_isoVec hω a₁ b₁ c₁ d₁)
    (killingQuad2_isoVec hω a₂ b₂ c₂ d₂)
    (killingBilin_isoVec hω a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)

/-! ### 4. Why `-3` Controls the Witt-Index Jump (Cartan Gram Determinant) -/

/-- First standard Cartan basis vector `h₁ = diag(1, -1, 0) ∈ 𝔰𝔩₃(R)`. -/
def h1 : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, -1, 0]

/-- Second standard Cartan basis vector `h₂ = diag(0, 1, -1) ∈ 𝔰𝔩₃(R)`. -/
def h2 : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![0, 1, -1]

/-- The `2 × 2` Gram matrix of `killingBilin` on the Cartan basis `![h₁, h₂]`. -/
def cartanGram : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => killingBilin (![(h1 : Matrix (Fin 3) (Fin 3) R), h2] i) (![h1, h2] j)

theorem isTraceless_h1 : IsTraceless (h1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [IsTraceless, h1, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp

theorem isTraceless_h2 : IsTraceless (h2 : Matrix (Fin 3) (Fin 3) R) := by
  rw [IsTraceless, h2, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp

/-- Connection between `diagOmega ω` and the Cartan basis `{h₁, h₂}`:
`diag(1, ω, ω²) = h₁ + (-ω²) h₂` when `ω² + ω + 1 = 0`. -/
theorem diagOmega_eq_cartan {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    diagOmega ω = h1 + (-ω ^ 2) • h2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagOmega, h1, h2]
  linear_combination hω

theorem killingBilin_h1_h1 :
    killingBilin (h1 : Matrix (Fin 3) (Fin 3) R) h1 = -2 := by
  rw [killingBilin, h1, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  norm_num

theorem killingBilin_h1_h2 :
    killingBilin (h1 : Matrix (Fin 3) (Fin 3) R) h2 = 1 := by
  rw [killingBilin, h1, h2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  norm_num

theorem killingBilin_h2_h1 :
    killingBilin (h2 : Matrix (Fin 3) (Fin 3) R) h1 = 1 := by
  rw [killingBilin_symm]; exact killingBilin_h1_h2

theorem killingBilin_h2_h2 :
    killingBilin (h2 : Matrix (Fin 3) (Fin 3) R) h2 = -2 := by
  rw [killingBilin, h2, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]
  norm_num

/-- The Gram matrix of `killingBilin` on `{h₁, h₂}` is `!![-2, 1; 1, -2]`. -/
theorem cartanGram_eq :
    (cartanGram : Matrix (Fin 2) (Fin 2) R) = !![(-2 : R), 1; 1, -2] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact killingBilin_h1_h1
  · exact killingBilin_h1_h2
  · exact killingBilin_h2_h1
  · exact killingBilin_h2_h2

/-- The Gram determinant of `killingBilin` on the Cartan subalgebra is `3`. -/
theorem det_cartanGram : (cartanGram : Matrix (Fin 2) (Fin 2) R).det = 3 := by
  rw [cartanGram_eq, Matrix.det_fin_two]
  norm_num

/-- The discriminant of the Cartan quadratic form `q(a h₁ + b h₂) = -(a² - ab + b²)` is `-3`
(equivalently `-det cartanGram = -3`). -/
theorem neg_det_cartanGram : -(cartanGram : Matrix (Fin 2) (Fin 2) R).det = -3 := by
  rw [det_cartanGram]

theorem cartan_disc_eq_neg_three : (1 : R) ^ 2 - 4 * (-1) * (-1) = -3 := by
  norm_num

/-- Evaluation of `killingQuad2` on the Cartan subalgebra:
`killingQuad2 (a h₁ + b h₂) = -2 * (a² - a b + b²)`. -/
theorem killingQuad2_cartan (a b : R) :
    killingQuad2 (a • (h1 : Matrix (Fin 3) (Fin 3) R) + b • h2) =
      -2 * (a ^ 2 - a * b + b ^ 2) := by
  rw [killingQuad2_add, killingQuad2_smul, killingQuad2_smul,
      killingBilin_smul_left, killingBilin_smul_right,
      ← killingBilin_self h1, ← killingBilin_self h2,
      killingBilin_h1_h1, killingBilin_h1_h2, killingBilin_h2_h2]
  ring

/-- Completing-the-square identity showing why `-3` controls isotropy of the Cartan plane. -/
theorem four_mul_norm_eq (a b : R) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by
  ring

/-- Linear independence of the Cartan basis `![h₁, h₂]`. -/
theorem linearIndependent_cartanBasis :
    LinearIndependent R ![(h1 : Matrix (Fin 3) (Fin 3) R), h2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (h1 : Matrix (Fin 3) (Fin 3) R) + g 1 • h2 = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have h00 := congrFun (congrFun hsum 0) 0
  have h22 := congrFun (congrFun hsum 2) 2
  simp [h1, h2] at h00 h22
  intro i
  fin_cases i
  · exact h00
  · exact h22

/-- Orthogonal decomposition of `killingQuad2` on any traceless `X ∈ 𝔰𝔩₃(R)` into the
Cartan plane and the three hyperbolic root planes `span{Eᵢⱼ, Eⱼᵢ}`. -/
theorem killingQuad2_decomp {X : Matrix (Fin 3) (Fin 3) R} (hX : IsTraceless X) :
    killingQuad2 X =
      killingQuad2 (X 0 0 • (h1 : Matrix (Fin 3) (Fin 3) R) + (X 0 0 + X 1 1) • h2) -
        2 * (X 0 1 * X 1 0 + X 0 2 * X 2 0 + X 1 2 * X 2 1) := by
  have h22 : X 2 2 = -(X 0 0 + X 1 1) := by
    rw [IsTraceless, Matrix.trace_fin_three] at hX
    linear_combination hX
  rw [killingQuad2_cartan, killingQuad2, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  rw [h22]
  ring

/-- When `2` is a non-zero-divisor in `R`, `a h₁ + b h₂` is Killing-isotropic iff
`a² - a b + b² = 0`. -/
theorem cartan_isotropic_iff_of_two_regular (htwo : ∀ x : R, 2 * x = 0 → x = 0) (a b : R) :
    killingQuad2 (a • (h1 : Matrix (Fin 3) (Fin 3) R) + b • h2) = 0 ↔
      a ^ 2 - a * b + b ^ 2 = 0 := by
  rw [killingQuad2_cartan]
  constructor
  · intro h
    apply htwo
    linear_combination -h
  · intro h
    rw [h, mul_zero]

/-- Over an integral domain with `2 ≠ 0`, `a h₁ + b h₂` is Killing-isotropic iff
`a² - a b + b² = 0`. -/
theorem cartan_isotropic_iff [IsDomain R] (htwo : (2 : R) ≠ 0) (a b : R) :
    killingQuad2 (a • (h1 : Matrix (Fin 3) (Fin 3) R) + b • h2) = 0 ↔
      a ^ 2 - a * b + b ^ 2 = 0 :=
  cartan_isotropic_iff_of_two_regular (fun _ hx => (mul_eq_zero.mp hx).resolve_left htwo) a b

end CommRing

section Field

variable {F : Type*} [Field F]

/-- **Witt-Index-Jump Criterion:** over any field `F` with `char F ≠ 2`, the 2-dimensional
Cartan subalgebra of `𝔰𝔩₃(F)` contains a nonzero Killing-isotropic vector if and only if
`-3` is a square in `F`. Thus the Witt index of `(𝔰𝔩₃(F), killingQuad2)` jumps from `3`
(coming from the three hyperbolic root planes) to `4` precisely when `√-3 ∈ F`. -/
theorem exists_nonzero_cartan_isotropic_iff_isSquare_neg_three (htwo : (2 : F) ≠ 0) :
    (∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧
      killingQuad2 (a • (h1 : Matrix (Fin 3) (Fin 3) F) + b • h2) = 0) ↔
    IsSquare (-3 : F) := by
  constructor
  · rintro ⟨a, b, hne, hiso⟩
    have hnorm : a ^ 2 - a * b + b ^ 2 = 0 := (cartan_isotropic_iff htwo a b).mp hiso
    have hb : b ≠ 0 := by
      intro hb0
      subst hb0
      have ha2 : a ^ 2 = 0 := by simpa using hnorm
      have ha0 : a = 0 := sq_eq_zero_iff.mp ha2
      exact hne.elim (fun ha => ha ha0) (fun hb => hb rfl)
    have hsq : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by
      rw [← four_mul_norm_eq, hnorm, mul_zero]
    refine ⟨(2 * a - b) / b, ?_⟩
    field_simp [hb]
    linear_combination -hsq
  · rintro ⟨r, hr⟩
    refine ⟨(r + 1) / 2, 1, Or.inr one_ne_zero, ?_⟩
    rw [cartan_isotropic_iff htwo]
    have h4 : (4 : F) ≠ 0 := by
      have h4eq : (4 : F) = 2 * 2 := by norm_num
      rw [h4eq]
      exact mul_ne_zero htwo htwo
    have h4norm : 4 * (((r + 1) / 2) ^ 2 - (r + 1) / 2 * 1 + 1 ^ 2) = 0 := by
      rw [four_mul_norm_eq]
      have h2a : 2 * ((r + 1) / 2) - 1 = r := by
        field_simp [htwo]
        ring
      rw [h2a]
      linear_combination -hr
    exact (mul_eq_zero.mp h4norm).resolve_left h4

end Field

end CohenLenstraIQ.Sl3KillingForm
