import CohenLenstraIQ.Sl3KillingForm
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# $\mathrm{Spin}_8$-Triality, Okubo Multiplication, and the 5 Nilpotent 2-Plane Orbits

This module formalizes the algebraic centerpiece of Section 3 (`Theorem 3.2` and
`Proposition 3.4`) and the admissible `4`-space determinant formula from `paper.tex`,
over an arbitrary commutative ring `R` equipped with a cube root of unity `ω` satisfying
`ω ^ 2 + ω + 1 = 0`.

To stay valid over arbitrary commutative rings (including `ℤ[ω]`, where `3` is not a unit),
we define both the cleared-denominator Okubo product
`threeOkuboMul ω A B := 3 • (ω • (A * B) - ω ^ 2 • (B * A)) - (ω - ω ^ 2) • (A * B).trace • 1`
and, whenever `[Invertible (3 : R)]`, the exact Okubo product of `paper.tex` eq. `(eq:okubo)`:
`okuboMul ω A B := ω • (A * B) - ω ^ 2 • (B * A) - ((ω - ω ^ 2) * ⅟(3 : R)) • (A * B).trace • 1`.

Contents:
1. **Cube-root-of-unity helpers & diagonal/cyclic `GL₃(R)` elements.**
2. **Okubo multiplication (`threeOkuboMul`, `okuboMul`), tracelessness, `GL₃(R)`-equivariance,
   and `ω ↔ ω²` opposite symmetry.**
3. **The 5 rational nilpotent `2`-plane orbits (`Proposition 3.4`):**
   - `Rank1-row`: `span(E₁₂, E₁₃)`
   - `Rank1-col`: `span(E₁₃, E₂₃)`
   - `Fam1a`: `span(E₁₂ + E₂₃, E₁₃)`
   - `Fam2`: `span(E₁₂ + E₂₃, E₂₁ - E₃₂)`
   - `Fam1b`: `span(E₁₂, E₂₃)`
   For every orbit we prove nilpotency of `P₂` (traceless, totally Killing-isotropic, `det ≡ 0`),
   exact left/right Okubo-kernel membership of `P₂⁺` and `P₂⁻`, tracelessness and total
   Killing-isotropy of `P₂±`, and the exact determinant restriction (`≡ 0` for the first four
   orbits, and `det (s • D_{ω∓¹} + t • E₁₃) = s³` for `Fam1b`).
4. **Admissible `4`-space `U₄⁺(D_{ω²})`:**
   Every `M = a • E₁₂ + b • E₂₃ + c • E₃₁ + x • D_ω` is traceless, lies in the right Okubo
   kernel of `D_{ω²}`, is totally Killing-isotropic (hence `killingQuad2 M = 0`), and satisfies
   `det M = a * b * c + x³`.
5. **Spinor cubic determinant identity (`Theorem 3.2`):**
   Explicit matrices `V₀±`, `D₀`, `D_k`, `C`, `P`, and `U_k±` (both adjugate/cleared-denominator
   form and exact `P⁻¹` form). We prove `P = D₀ (a C + (d/a) C²) D₀⁻¹`, zero sum
   `U₀± + U₁± + U₂± = 0`, conjugation covariance `C V₀⁺ C⁻¹ = D₂ V₀⁺ D₂⁻¹` and
   `C V₀⁻ C⁻¹ = D₁ V₀⁻ D₁⁻¹`, tracelessness, total isotropy, Okubo kernel membership for every
   traceless diagonal `M`, vanishing `det U_k± = 0`, and the exact binary cubic formula
   `det (s • U₀± + t • U₁±) = -3 (ω - ω²) det(P)⁻¹ s t (s - t)` in cleared-denominator form.
-/

namespace CohenLenstraIQ.TrialityOrbits

open Matrix CohenLenstraIQ.Sl3KillingForm

section CommRing

variable {R : Type*} [CommRing R]

/-! ### 1. Cube-root-of-unity helpers and basic matrices -/

theorem omega_sq_eq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 = -ω - 1 := by
  linear_combination hω

theorem omega_cube {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

theorem omega_pow_four {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 4 = ω := by
  linear_combination (ω ^ 2 - ω) * hω

theorem omega_sq_sq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : (ω ^ 2) ^ 2 = ω := by
  rw [show (ω ^ 2) ^ 2 = ω ^ 4 by ring, omega_pow_four hω]

theorem omega_mul_four {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω * ω * (ω * ω) = ω := by
  rw [show ω * ω * (ω * ω) = ω ^ 4 by ring, omega_pow_four hω]

theorem omega_sq_root {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
  rw [omega_sq_sq hω]
  linear_combination hω

theorem omega_sub_sq_sq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    (ω - ω ^ 2) ^ 2 = -3 := by
  rw [show (ω - ω ^ 2) ^ 2 = ω ^ 2 - 2 * ω ^ 3 + ω ^ 4 by ring,
      omega_pow_four hω, omega_cube hω, omega_sq_eq hω]
  ring

private theorem omega_pow_add_three {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (n : ℕ) :
    ω ^ (n + 3) = ω ^ n := by
  rw [pow_add, omega_cube hω, mul_one]

private theorem omega_pow_five {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 5 = ω ^ 2 := by
  rw [show (5 : ℕ) = 2 + 3 by rfl, omega_pow_add_three hω]

private theorem omega_pow_six {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 + 3 by rfl, omega_pow_add_three hω, omega_cube hω]

private theorem omega_pow_seven {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 7 = ω := by
  rw [show (7 : ℕ) = 4 + 3 by rfl, omega_pow_add_three hω, omega_pow_four hω]

private theorem omega_pow_eight {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 8 = ω ^ 2 := by
  rw [show (8 : ℕ) = 5 + 3 by rfl, omega_pow_add_three hω, omega_pow_five hω]

private theorem omega_pow_nine {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 9 = 1 := by
  rw [show (9 : ℕ) = 6 + 3 by rfl, omega_pow_add_three hω, omega_pow_six hω]

private theorem omega_pow_ten {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 10 = ω := by
  rw [show (10 : ℕ) = 7 + 3 by rfl, omega_pow_add_three hω, omega_pow_seven hω]

private theorem omega_pow_eleven {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 11 = ω ^ 2 := by
  rw [show (11 : ℕ) = 8 + 3 by rfl, omega_pow_add_three hω, omega_pow_eight hω]

private theorem omega_pow_twelve {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 12 = 1 := by
  rw [show (12 : ℕ) = 9 + 3 by rfl, omega_pow_add_three hω, omega_pow_nine hω]

private theorem omega_sq_mul_sq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 * ω ^ 2 = ω := by
  rw [← pow_two, omega_sq_sq hω]

/-- Reduce any polynomial identity modulo `ω² + ω + 1 = 0` cleanly. -/
local macro "omega_red" hω:term : tactic =>
  `(tactic| (
    try ring_nf
    try simp only [
      omega_pow_twelve $hω, omega_pow_eleven $hω, omega_pow_ten $hω,
      omega_pow_nine $hω, omega_pow_eight $hω, omega_pow_seven $hω,
      omega_pow_six $hω, omega_pow_five $hω,
      omega_pow_four $hω, omega_cube $hω, omega_sq_eq $hω]
    try ring))

private theorem diagonal_fin_three (a b c : R) :
    Matrix.diagonal ![a, b, c] = !![a, 0, 0; 0, b, 0; 0, 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Lower-triangular matrix unit `E₂₁ ∈ 𝔰𝔩₃(R)`. -/
def e21 : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- Lower-triangular matrix unit `E₃₁ ∈ 𝔰𝔩₃(R)`. -/
def e31 : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 0; 0, 0, 0; 1, 0, 0]

/-- Lower-triangular matrix unit `E₃₂ ∈ 𝔰𝔩₃(R)`. -/
def e32 : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 0; 0, 0, 0; 0, 1, 0]

/-- Diagonal Cartan element `D_{ω²} = diag(1, ω², ω) ∈ 𝔰𝔩₃(R)`. -/
def diagOmega2 (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![1, ω ^ 2, ω]

theorem diagOmega2_eq_diagOmega_sq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    diagOmega2 ω = diagOmega (ω ^ 2) := by
  unfold diagOmega2 diagOmega
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omega_sq_sq hω]

theorem isTraceless_diagOmega2 {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsTraceless (diagOmega2 ω) := by
  rw [diagOmega2_eq_diagOmega_sq hω]
  exact isTraceless_diagOmega (omega_sq_root hω)

theorem killingQuad2_diagOmega2 {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    killingQuad2 (diagOmega2 ω) = 0 := by
  rw [diagOmega2_eq_diagOmega_sq hω]
  exact killingQuad2_diagOmega (omega_sq_root hω)

/-- Unit corresponding to `ω` when `ω² + ω + 1 = 0`. -/
def omegaUnit {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : Rˣ where
  val := ω
  inv := ω ^ 2
  val_inv := by
    rw [show ω * ω ^ 2 = ω ^ 3 by ring, omega_cube hω]
  inv_val := by
    rw [show ω ^ 2 * ω = ω ^ 3 by ring, omega_cube hω]

/-- Diagonal matrix as an element of `GL₃(R)`. -/
def diagGL (a b c : Rˣ) : GL (Fin 3) R where
  val := Matrix.diagonal ![a.1, b.1, c.1]
  inv := Matrix.diagonal ![(a⁻¹ : Rˣ).1, (b⁻¹ : Rˣ).1, (c⁻¹ : Rˣ).1]
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- `D₁ = diag(1, ω, ω²) ∈ GL₃(R)`. -/
def d1GL {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : GL (Fin 3) R :=
  diagGL 1 (omegaUnit hω) (omegaUnit hω * omegaUnit hω)

/-- `D₂ = diag(1, ω², ω) ∈ GL₃(R)`. -/
def d2GL {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : GL (Fin 3) R :=
  diagGL 1 (omegaUnit hω * omegaUnit hω) (omegaUnit hω)

/-- `D_k = diag(1, ω^k, ω^{2k}) ∈ GL₃(R)` for `k : ℕ`. -/
def dkGL {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (k : ℕ) : GL (Fin 3) R :=
  diagGL 1 (omegaUnit hω ^ k) (omegaUnit hω ^ (2 * k))

theorem dkGL_zero {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : dkGL hω 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dkGL, diagGL]

theorem dkGL_one {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : dkGL hω 1 = d1GL hω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dkGL, d1GL, diagGL, pow_two]

theorem dkGL_two {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : dkGL hω 2 = d2GL hω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dkGL, d2GL, diagGL, omegaUnit, pow_two, omega_pow_four hω]

/-- Cyclic shift matrix `C = !![0,1,0; 0,0,1; 1,0,0]`. -/
def shiftC : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- Cyclic shift matrix `C ∈ GL₃(R)`. -/
def shiftCGL : GL (Fin 3) R where
  val := shiftC
  inv := shiftC * shiftC
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shiftC, Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shiftC, Matrix.mul_apply, Fin.sum_univ_three]

theorem diagGL_comm_diagonal (a b c : Rˣ) (d : Fin 3 → R) :
    conjGL (diagGL a b c) (Matrix.diagonal d) = Matrix.diagonal d := by
  have hinv : ((diagGL a b c)⁻¹ : GL (Fin 3) R).1 =
      Matrix.diagonal ![(a⁻¹ : Rˣ).1, (b⁻¹ : Rˣ).1, (c⁻¹ : Rˣ).1] := rfl
  unfold conjGL
  rw [hinv]
  change Matrix.diagonal ![a.1, b.1, c.1] * Matrix.diagonal d *
      Matrix.diagonal ![(a⁻¹ : Rˣ).1, (b⁻¹ : Rˣ).1, (c⁻¹ : Rˣ).1] = Matrix.diagonal d
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm, mul_assoc]

/-! ### 2. Okubo multiplication -/

/-- Three times the Okubo product on `M₃(R)` (valid over any commutative ring `R`,
no division by `3` required):
`threeOkuboMul ω A B = 3 (ω A B - ω² B A) - (ω - ω²) tr(A B) I₃`. -/
def threeOkuboMul (ω : R) (A B : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  (3 : R) • (ω • (A * B) - ω ^ 2 • (B * A)) -
    ((ω - ω ^ 2) * (A * B).trace) • (1 : Matrix (Fin 3) (Fin 3) R)

/-- The exact Okubo product of `paper.tex` eq. `(eq:okubo)`:
`u * v = ω u v - ω² v u - ((ω - ω²) / 3) tr(u v) I₃`. -/
def okuboMul [Invertible (3 : R)] (ω : R) (A B : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  ω • (A * B) - ω ^ 2 • (B * A) -
    ((ω - ω ^ 2) * ⅟(3 : R) * (A * B).trace) • (1 : Matrix (Fin 3) (Fin 3) R)

theorem three_smul_okuboMul [Invertible (3 : R)] (ω : R) (A B : Matrix (Fin 3) (Fin 3) R) :
    (3 : R) • okuboMul ω A B = threeOkuboMul ω A B := by
  unfold okuboMul threeOkuboMul
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have h3 : (3 : R) * ⅟(3 : R) = 1 := mul_invOf_self (3 : R)
  linear_combination -((ω - ω ^ 2) * (A * B).trace * (1 : Matrix (Fin 3) (Fin 3) R) i j) * h3

theorem okuboMul_eq_invOf_three_smul [Invertible (3 : R)] (ω : R)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    okuboMul ω A B = ⅟(3 : R) • threeOkuboMul ω A B := by
  rw [← three_smul_okuboMul ω A B, smul_smul, invOf_mul_self, one_smul]

theorem okuboMul_eq_zero_iff [Invertible (3 : R)] (ω : R) (A B : Matrix (Fin 3) (Fin 3) R) :
    okuboMul ω A B = 0 ↔ threeOkuboMul ω A B = 0 := by
  constructor
  · intro h
    rw [← three_smul_okuboMul ω A B, h, smul_zero]
  · intro h
    rw [okuboMul_eq_invOf_three_smul ω A B, h, smul_zero]

/-- `threeOkuboMul ω A B` is always traceless. -/
theorem isTraceless_threeOkuboMul (ω : R) (A B : Matrix (Fin 3) (Fin 3) R) :
    IsTraceless (threeOkuboMul ω A B) := by
  unfold IsTraceless threeOkuboMul
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_mul_comm B A]
  simp only [smul_eq_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  ring

/-- `okuboMul ω A B` is always traceless (when `3` is invertible). -/
theorem isTraceless_okuboMul [Invertible (3 : R)] (ω : R) (A B : Matrix (Fin 3) (Fin 3) R) :
    IsTraceless (okuboMul ω A B) := by
  rw [okuboMul_eq_invOf_three_smul]
  exact isTraceless_smul _ (isTraceless_threeOkuboMul ω A B)

/-- `threeOkuboMul` is equivariant under `GL₃(R)`-conjugation. -/
theorem threeOkuboMul_conjGL (ω : R) (g : GL (Fin 3) R) (A B : Matrix (Fin 3) (Fin 3) R) :
    threeOkuboMul ω (conjGL g A) (conjGL g B) = conjGL g (threeOkuboMul ω A B) := by
  unfold threeOkuboMul
  rw [conjGL_mul, conjGL_mul, trace_conjGL]
  have hsub : ∀ X Y : Matrix (Fin 3) (Fin 3) R, conjGL g (X - Y) = conjGL g X - conjGL g Y := by
    intro X Y; simp [conjGL, mul_sub, sub_mul]
  rw [hsub, conjGL_smul, hsub, conjGL_smul, conjGL_smul, conjGL_smul, conjGL_one]

/-- `okuboMul` is equivariant under `GL₃(R)`-conjugation. -/
theorem okuboMul_conjGL [Invertible (3 : R)] (ω : R) (g : GL (Fin 3) R)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    okuboMul ω (conjGL g A) (conjGL g B) = conjGL g (okuboMul ω A B) := by
  rw [okuboMul_eq_invOf_three_smul, okuboMul_eq_invOf_three_smul,
      threeOkuboMul_conjGL, conjGL_smul]

/-- Replacing `ω` by `ω²` negates and reverses the Okubo product:
`threeOkuboMul (ω²) B A = -threeOkuboMul ω A B`. -/
theorem threeOkuboMul_swap_omega {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    threeOkuboMul (ω ^ 2) B A = -threeOkuboMul ω A B := by
  unfold threeOkuboMul
  rw [Matrix.trace_mul_comm B A, omega_sq_sq hω]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem threeOkuboMul_swap_eq_zero_iff {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    threeOkuboMul (ω ^ 2) B A = 0 ↔ threeOkuboMul ω A B = 0 := by
  rw [threeOkuboMul_swap_omega hω, neg_eq_zero]

theorem okuboMul_swap_omega [Invertible (3 : R)] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    okuboMul (ω ^ 2) B A = -okuboMul ω A B := by
  rw [okuboMul_eq_invOf_three_smul, okuboMul_eq_invOf_three_smul,
      threeOkuboMul_swap_omega hω, smul_neg]

theorem threeOkuboMul_add_left (ω : R) (A₁ A₂ B : Matrix (Fin 3) (Fin 3) R) :
    threeOkuboMul ω (A₁ + A₂) B = threeOkuboMul ω A₁ B + threeOkuboMul ω A₂ B := by
  unfold threeOkuboMul
  simp only [add_mul, mul_add, Matrix.trace_add]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem threeOkuboMul_add_right (ω : R) (A B₁ B₂ : Matrix (Fin 3) (Fin 3) R) :
    threeOkuboMul ω A (B₁ + B₂) = threeOkuboMul ω A B₁ + threeOkuboMul ω A B₂ := by
  unfold threeOkuboMul
  simp only [add_mul, mul_add, Matrix.trace_add]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem threeOkuboMul_smul_left (ω c : R) (A B : Matrix (Fin 3) (Fin 3) R) :
    threeOkuboMul ω (c • A) B = c • threeOkuboMul ω A B := by
  unfold threeOkuboMul
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem threeOkuboMul_smul_right (ω c : R) (A B : Matrix (Fin 3) (Fin 3) R) :
    threeOkuboMul ω A (c • B) = c • threeOkuboMul ω A B := by
  unfold threeOkuboMul
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### 3. The 5 nilpotent 2-plane orbits (`Proposition 3.4`) -/

/-- Convenience predicate: `(A, B)` spans a traceless totally Killing-isotropic `2`-plane. -/
def IsIsoPair (A B : Matrix (Fin 3) (Fin 3) R) : Prop :=
  IsTraceless A ∧ IsTraceless B ∧
    killingQuad2 A = 0 ∧ killingQuad2 B = 0 ∧ killingBilin A B = 0

/-- Convenience predicate: `(U, V)` lies in the left Okubo kernel of `(A, B)`
(using `threeOkuboMul`, hence valid over any `CommRing R`). -/
def IsLeftOkuboKernelPair (ω : R) (U V A B : Matrix (Fin 3) (Fin 3) R) : Prop :=
  threeOkuboMul ω U A = 0 ∧ threeOkuboMul ω U B = 0 ∧
    threeOkuboMul ω V A = 0 ∧ threeOkuboMul ω V B = 0

/-- Convenience predicate: `(U, V)` lies in the right Okubo kernel of `(A, B)`
(using `threeOkuboMul`, hence valid over any `CommRing R`). -/
def IsRightOkuboKernelPair (ω : R) (A B U V : Matrix (Fin 3) (Fin 3) R) : Prop :=
  threeOkuboMul ω A U = 0 ∧ threeOkuboMul ω B U = 0 ∧
    threeOkuboMul ω A V = 0 ∧ threeOkuboMul ω B V = 0

/-- Convenience predicate: `(A, B)` spans a nilpotent `2`-plane
(traceless, totally Killing-isotropic, and `det (s • A + t • B) = 0` for all `s, t`). -/
def IsNilpotentPair (A B : Matrix (Fin 3) (Fin 3) R) : Prop :=
  IsIsoPair A B ∧ ∀ s t : R, (s • A + t • B).det = 0

/-- Every element of a left Okubo kernel pair annihilates the whole span of `(A, B)`. -/
theorem isLeftOkuboKernelPair_span {ω : R} {U V A B : Matrix (Fin 3) (Fin 3) R}
    (h : IsLeftOkuboKernelPair ω U V A B) (s t u v : R) :
    threeOkuboMul ω (s • U + t • V) (u • A + v • B) = 0 := by
  obtain ⟨hUA, hUB, hVA, hVB⟩ := h
  simp [threeOkuboMul_add_left, threeOkuboMul_add_right,
        threeOkuboMul_smul_left, threeOkuboMul_smul_right,
        hUA, hUB, hVA, hVB]

/-- Every element of a right Okubo kernel pair is annihilated by the whole span of `(A, B)`. -/
theorem isRightOkuboKernelPair_span {ω : R} {A B U V : Matrix (Fin 3) (Fin 3) R}
    (h : IsRightOkuboKernelPair ω A B U V) (s t u v : R) :
    threeOkuboMul ω (s • A + t • B) (u • U + v • V) = 0 := by
  obtain ⟨hAU, hBU, hAV, hBV⟩ := h
  simp [threeOkuboMul_add_left, threeOkuboMul_add_right,
        threeOkuboMul_smul_left, threeOkuboMul_smul_right,
        hAU, hBU, hAV, hBV]

/-- `ω ↔ ω²` duality turns a left Okubo kernel pair into a right Okubo kernel pair. -/
theorem isRightOkuboKernelPair_of_left_swap {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    {U V A B : Matrix (Fin 3) (Fin 3) R}
    (h : IsLeftOkuboKernelPair (ω ^ 2) U V A B) :
    IsRightOkuboKernelPair ω A B U V := by
  obtain ⟨hUA, hUB, hVA, hVB⟩ := h
  exact ⟨(threeOkuboMul_swap_eq_zero_iff hω A U).mp hUA,
         (threeOkuboMul_swap_eq_zero_iff hω B U).mp hUB,
         (threeOkuboMul_swap_eq_zero_iff hω A V).mp hVA,
         (threeOkuboMul_swap_eq_zero_iff hω B V).mp hVB⟩

-- Orbit 1: `Rank1-row` = span(E₁₂, E₁₃), P₂⁺ = P₂⁻ = span(E₁₂, E₁₃)

theorem isNilpotentPair_rank1Row :
    IsNilpotentPair (e12 : Matrix (Fin 3) (Fin 3) R) e13 := by
  refine ⟨⟨isTraceless_e12, isTraceless_e13, killingQuad2_e12, killingQuad2_e13,
           killingBilin_e12_e13⟩, fun s t => ?_⟩
  rw [Matrix.det_fin_three]
  simp [e12, e13]

theorem rank1Row_pos_kernel (ω : R) :
    IsLeftOkuboKernelPair ω (e12 : Matrix (Fin 3) (Fin 3) R) e13 e12 e13 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeOkuboMul, e12, e13, Matrix.trace_fin_three]

theorem rank1Row_neg_kernel (ω : R) :
    IsRightOkuboKernelPair ω (e12 : Matrix (Fin 3) (Fin 3) R) e13 e12 e13 := by
  obtain ⟨h1, h2, h3, h4⟩ := rank1Row_pos_kernel (R := R) ω
  exact ⟨h1, h3, h2, h4⟩

-- Orbit 2: `Rank1-col` = span(E₁₃, E₂₃), P₂⁺ = P₂⁻ = span(E₁₃, E₂₃)

theorem isNilpotentPair_rank1Col :
    IsNilpotentPair (e13 : Matrix (Fin 3) (Fin 3) R) e23 := by
  refine ⟨⟨isTraceless_e13, isTraceless_e23, killingQuad2_e13, killingQuad2_e23,
           killingBilin_e13_e23⟩, fun s t => ?_⟩
  rw [Matrix.det_fin_three]
  simp [e13, e23]

theorem rank1Col_pos_kernel (ω : R) :
    IsLeftOkuboKernelPair ω (e13 : Matrix (Fin 3) (Fin 3) R) e23 e13 e23 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeOkuboMul, e13, e23, Matrix.trace_fin_three]

theorem rank1Col_neg_kernel (ω : R) :
    IsRightOkuboKernelPair ω (e13 : Matrix (Fin 3) (Fin 3) R) e23 e13 e23 := by
  obtain ⟨h1, h2, h3, h4⟩ := rank1Col_pos_kernel (R := R) ω
  exact ⟨h1, h3, h2, h4⟩

-- Orbit 3: `Fam1a` = span(E₁₂ + E₂₃, E₁₃)
--   P₂⁺ = span(E₁₃, ω E₁₂ + E₂₃),  P₂⁻ = span(E₁₃, ω² E₁₂ + E₂₃)

/-- Second basis vector of `Fam1a`'s spinor plane `P₂⁺`: `ω E₁₂ + E₂₃`. -/
def fam1aSpinPos (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  ω • e12 + e23

/-- Second basis vector of `Fam1a`'s spinor plane `P₂⁻`: `ω² E₁₂ + E₂₃`. -/
def fam1aSpinNeg (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  ω ^ 2 • e12 + e23

theorem isNilpotentPair_fam1a :
    IsNilpotentPair (e12 + e23 : Matrix (Fin 3) (Fin 3) R) e13 := by
  refine ⟨⟨?_, isTraceless_e13, ?_, killingQuad2_e13, ?_⟩, fun s t => ?_⟩
  · exact isTraceless_add isTraceless_e12 isTraceless_e23
  · rw [killingQuad2_add, killingQuad2_e12, killingQuad2_e23, killingBilin_e12_e23]; ring
  · rw [killingBilin_add_left, killingBilin_e12_e13,
        killingBilin_symm e23 e13, killingBilin_e13_e23]; ring
  · rw [Matrix.det_fin_three]; simp [e12, e13, e23]

theorem isNilpotentPair_fam1a_pos (ω : R) :
    IsNilpotentPair (e13 : Matrix (Fin 3) (Fin 3) R) (fam1aSpinPos ω) := by
  refine ⟨⟨isTraceless_e13,
           isTraceless_add (isTraceless_smul ω isTraceless_e12) isTraceless_e23,
           killingQuad2_e13, ?_, ?_⟩, fun s t => ?_⟩
  · rw [fam1aSpinPos, killingQuad2_add, killingQuad2_smul, killingQuad2_e12,
        killingQuad2_e23, killingBilin_smul_left, killingBilin_e12_e23]; ring
  · rw [fam1aSpinPos, killingBilin_add_right, killingBilin_smul_right,
        killingBilin_symm e13 e12, killingBilin_e12_e13, killingBilin_e13_e23]; ring
  · rw [Matrix.det_fin_three]; simp [fam1aSpinPos, e12, e13, e23]

theorem isNilpotentPair_fam1a_neg (ω : R) :
    IsNilpotentPair (e13 : Matrix (Fin 3) (Fin 3) R) (fam1aSpinNeg ω) :=
  isNilpotentPair_fam1a_pos (ω ^ 2)

theorem fam1a_pos_kernel (ω : R) :
    IsLeftOkuboKernelPair ω e13 (fam1aSpinPos ω) (e12 + e23) e13 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeOkuboMul, fam1aSpinPos, e12, e13, e23, Matrix.trace_fin_three] <;>
      ring

theorem fam1a_neg_kernel {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsRightOkuboKernelPair ω (e12 + e23) e13 e13 (fam1aSpinNeg ω) :=
  isRightOkuboKernelPair_of_left_swap hω (fam1a_pos_kernel (ω ^ 2))

-- Orbit 4: `Fam2` = span(E₁₂ + E₂₃, E₂₁ - E₃₂)  (matches `paper.tex` line 476 verbatim)
--   P₂⁺ = span(ω E₁₂ + E₂₃, -ω² E₂₁ + E₃₂),  P₂⁻ = span(ω² E₁₂ + E₂₃, -ω E₂₁ + E₃₂)

/-- Second basis vector of `Fam2`: `E₂₁ - E₃₂`. -/
def fam2B : Matrix (Fin 3) (Fin 3) R :=
  e21 - e32

/-- Second basis vector of `Fam2`'s spinor plane `P₂⁺`: `-ω² E₂₁ + E₃₂`. -/
def fam2SpinPos (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  -(ω ^ 2) • e21 + e32

/-- Second basis vector of `Fam2`'s spinor plane `P₂⁻`: `-ω E₂₁ + E₃₂`. -/
def fam2SpinNeg (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  -ω • e21 + e32

theorem isNilpotentPair_fam2 :
    IsNilpotentPair (e12 + e23 : Matrix (Fin 3) (Fin 3) R) fam2B := by
  refine ⟨⟨isTraceless_add isTraceless_e12 isTraceless_e23, ?_, ?_, ?_, ?_⟩, fun s t => ?_⟩
  · simp [IsTraceless, fam2B, e21, e32, Matrix.trace_fin_three]
  · rw [killingQuad2_add, killingQuad2_e12, killingQuad2_e23, killingBilin_e12_e23]; ring
  · simp [killingQuad2, fam2B, e21, e32, Matrix.trace_fin_three]
  · simp [killingBilin, fam2B, e12, e23, e21, e32, Matrix.trace_fin_three]
  · rw [Matrix.det_fin_three]
    simp [fam2B, e12, e23, e21, e32]

theorem isNilpotentPair_fam2_pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsNilpotentPair (fam1aSpinPos ω) (fam2SpinPos ω) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun s t => ?_⟩
  · exact isTraceless_add (isTraceless_smul ω isTraceless_e12) isTraceless_e23
  · simp [IsTraceless, fam2SpinPos, e21, e32, Matrix.trace_fin_three]
  · simp [killingQuad2, fam1aSpinPos, e12, e23, Matrix.trace_fin_three]
  · simp [killingQuad2, fam2SpinPos, e21, e32, Matrix.trace_fin_three]
  · simp [killingBilin, fam1aSpinPos, fam2SpinPos, e12, e23, e21, e32, Matrix.trace_fin_three]
    rw [show ω * ω ^ 2 = ω ^ 3 by ring, omega_cube hω]; ring
  · rw [Matrix.det_fin_three]
    simp [fam1aSpinPos, fam2SpinPos, e12, e23, e21, e32]

theorem isNilpotentPair_fam2_neg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsNilpotentPair (fam1aSpinNeg ω) (fam2SpinNeg ω) := by
  have h := isNilpotentPair_fam2_pos (R := R) (omega_sq_root hω)
  have h1 : fam1aSpinPos (ω ^ 2) = fam1aSpinNeg ω := rfl
  have h2 : fam2SpinPos (ω ^ 2) = fam2SpinNeg ω := by
    unfold fam2SpinPos fam2SpinNeg
    rw [omega_sq_sq hω]
  rwa [h1, h2] at h

theorem fam2_pos_kernel {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsLeftOkuboKernelPair ω (fam1aSpinPos ω) (fam2SpinPos ω) (e12 + e23) fam2B := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeOkuboMul, fam1aSpinPos, fam2SpinPos, fam2B, e12, e23, e21, e32,
            Matrix.trace_fin_three] <;>
      try omega_red hω

theorem fam2_neg_kernel {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsRightOkuboKernelPair ω (e12 + e23) fam2B (fam1aSpinNeg ω) (fam2SpinNeg ω) := by
  have h := fam2_pos_kernel (R := R) (omega_sq_root hω)
  have h1 : fam1aSpinPos (ω ^ 2) = fam1aSpinNeg ω := rfl
  have h2 : fam2SpinPos (ω ^ 2) = fam2SpinNeg ω := by
    unfold fam2SpinPos fam2SpinNeg
    rw [omega_sq_sq hω]
  rw [h1, h2] at h
  exact isRightOkuboKernelPair_of_left_swap hω h

-- Orbit 5: `Fam1b` = span(E₁₂, E₂₃)
--   P₂⁺ = span(D_{ω²}, E₁₃),  P₂⁻ = span(D_ω, E₁₃),  det(s D_{ω∓¹} + t E₁₃) = s³

theorem isNilpotentPair_fam1b :
    IsNilpotentPair (e12 : Matrix (Fin 3) (Fin 3) R) e23 := by
  refine ⟨⟨isTraceless_e12, isTraceless_e23, killingQuad2_e12, killingQuad2_e23,
           killingBilin_e12_e23⟩, fun s t => ?_⟩
  rw [Matrix.det_fin_three]; simp [e12, e23]

theorem isIsoPair_fam1b_pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsIsoPair (diagOmega2 ω) e13 := by
  refine ⟨isTraceless_diagOmega2 hω, isTraceless_e13, killingQuad2_diagOmega2 hω,
          killingQuad2_e13, ?_⟩
  rw [diagOmega2_eq_diagOmega_sq hω, killingBilin_symm]
  exact killingBilin_e13_diagOmega (ω ^ 2)

theorem isIsoPair_fam1b_neg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsIsoPair (diagOmega ω) e13 :=
  ⟨isTraceless_diagOmega hω, isTraceless_e13, killingQuad2_diagOmega hω,
   killingQuad2_e13, by rw [killingBilin_symm]; exact killingBilin_e13_diagOmega ω⟩

theorem fam1b_pos_kernel {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsLeftOkuboKernelPair ω (diagOmega2 ω) e13 e12 e23 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [threeOkuboMul, diagOmega2, diagonal_fin_three, e12, e13, e23,
            Matrix.trace_fin_three] <;>
      try omega_red hω

theorem fam1b_neg_kernel {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsRightOkuboKernelPair ω e12 e23 (diagOmega ω) e13 := by
  have h := fam1b_pos_kernel (R := R) (omega_sq_root hω)
  have hd : diagOmega2 (ω ^ 2) = diagOmega ω := by
    rw [diagOmega2_eq_diagOmega_sq (omega_sq_root hω), omega_sq_sq hω]
  rw [hd] at h
  exact isRightOkuboKernelPair_of_left_swap hω h

theorem det_fam1b_pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (s t : R) :
    (s • diagOmega2 ω + t • (e13 : Matrix (Fin 3) (Fin 3) R)).det = s ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [diagOmega2, e13]
  omega_red hω

theorem det_fam1b_neg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (s t : R) :
    (s • diagOmega ω + t • (e13 : Matrix (Fin 3) (Fin 3) R)).det = s ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [diagOmega, e13]
  omega_red hω

/-! ### 4. Admissible 4-space `U₄⁺(D_{ω²})` determinant formula -/

/-- General element `a • E₁₂ + b • E₂₃ + c • E₃₁ + x • D_ω` of the admissible `4`-space
`U₄⁺(D_{ω²}) = {M ∈ 𝔰𝔩₃(R) : D_{ω²} * M = 0}`. -/
def u4PosDiagOmega2 (ω a b c x : R) : Matrix (Fin 3) (Fin 3) R :=
  a • e12 + b • e23 + c • e31 + x • diagOmega ω

theorem isTraceless_u4PosDiagOmega2 {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b c x : R) :
    IsTraceless (u4PosDiagOmega2 ω a b c x) := by
  unfold u4PosDiagOmega2
  have he31 : IsTraceless (e31 : Matrix (Fin 3) (Fin 3) R) := by
    simp [IsTraceless, e31, Matrix.trace_fin_three]
  exact isTraceless_add
    (isTraceless_add
      (isTraceless_add (isTraceless_smul a isTraceless_e12) (isTraceless_smul b isTraceless_e23))
      (isTraceless_smul c he31))
    (isTraceless_smul x (isTraceless_diagOmega hω))

theorem threeOkuboMul_diagOmega2_u4Pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b c x : R) :
    threeOkuboMul ω (diagOmega2 ω) (u4PosDiagOmega2 ω a b c x) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [threeOkuboMul, diagOmega2, u4PosDiagOmega2, diagOmega, diagonal_fin_three,
          e12, e23, e31, Matrix.trace_fin_three] <;>
    try omega_red hω

theorem okuboMul_diagOmega2_u4Pos [Invertible (3 : R)] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a b c x : R) :
    okuboMul ω (diagOmega2 ω) (u4PosDiagOmega2 ω a b c x) = 0 :=
  (okuboMul_eq_zero_iff ω _ _).mpr (threeOkuboMul_diagOmega2_u4Pos hω a b c x)

theorem killingBilin_u4PosDiagOmega2 {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a₁ b₁ c₁ x₁ a₂ b₂ c₂ x₂ : R) :
    killingBilin (u4PosDiagOmega2 ω a₁ b₁ c₁ x₁) (u4PosDiagOmega2 ω a₂ b₂ c₂ x₂) = 0 := by
  rw [killingBilin, Matrix.trace_fin_three]
  simp [u4PosDiagOmega2, diagOmega, e12, e23, e31, Matrix.mul_apply, Fin.sum_univ_three]
  omega_red hω

theorem killingQuad2_u4PosDiagOmega2 {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b c x : R) :
    killingQuad2 (u4PosDiagOmega2 ω a b c x) = 0 :=
  killingBilin_u4PosDiagOmega2 hω a b c x a b c x

/-- Determinant cubic formula on the admissible `4`-space `U₄⁺(D_{ω²})`:
`det (a E₁₂ + b E₂₃ + c E₃₁ + x D_ω) = a b c + x³`. -/
theorem det_u4PosDiagOmega2 {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b c x : R) :
    (u4PosDiagOmega2 ω a b c x).det = a * b * c + x ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [u4PosDiagOmega2, diagOmega, e12, e23, e31]
  omega_red hω

/-! ### 5. Spinor cubic determinant identity (`Theorem 3.2`) -/

/-- Constant traceless matrix `V₀⁺ = !![0, 1, -ω; -1, 0, ω; ω², -ω², 0]` from `paper.tex`. -/
def v0Pos (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, -ω; -1, 0, ω; ω ^ 2, -(ω ^ 2), 0]

/-- Constant traceless matrix `V₀⁻ = !![0, 1, -ω²; -1, 0, ω²; ω, -ω, 0]` from `paper.tex`. -/
def v0Neg (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, -(ω ^ 2); -1, 0, ω ^ 2; ω, -ω, 0]

theorem v0Pos_swap_omega {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    v0Pos (ω ^ 2) = v0Neg ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v0Pos, v0Neg, omega_sq_sq hω]

theorem isTraceless_v0Pos (ω : R) : IsTraceless (v0Pos ω) := by
  simp [IsTraceless, v0Pos, Matrix.trace_fin_three]

theorem isTraceless_v0Neg (ω : R) : IsTraceless (v0Neg ω) := by
  simp [IsTraceless, v0Neg, Matrix.trace_fin_three]

theorem det_v0Pos (ω : R) : (v0Pos ω).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [v0Pos]

theorem det_v0Neg (ω : R) : (v0Neg ω).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [v0Neg]

/-- Normalized cyclic matrix `Q(x, y) = x C + y C²`. -/
def qNorm (x y : R) : Matrix (Fin 3) (Fin 3) R :=
  x • shiftC + y • (shiftC * shiftC)

theorem det_qNorm (x y : R) : (qNorm x y).det = x ^ 3 + y ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [qNorm, shiftC]
  ring

private theorem qNorm_adjugate (x y : R) :
    (qNorm x y).adjugate =
      !![-(x * y), y ^ 2, x ^ 2; x ^ 2, -(x * y), y ^ 2; y ^ 2, x ^ 2, -(x * y)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, qNorm, shiftC] <;> ring

/-- Diagonal matrix `D₀ = diag(1, a/p₁, p₃/a) ∈ GL₃(R)` from `paper.tex` line 408. -/
def d0GL (a p₁ p₃ : Rˣ) : GL (Fin 3) R :=
  diagGL 1 (a * p₁⁻¹) (p₃ * a⁻¹)

/-- Explicit matrix `P` from `paper.tex` line 404 (with `p₂ = a³ / (p₁ p₃)`). -/
def matrixP (a p₁ p₃ : Rˣ) (d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, p₁.1, d * (p₃⁻¹ : Rˣ).1;
     d * (p₁⁻¹ : Rˣ).1, 0, (a ^ 3 * (p₁ * p₃)⁻¹).1;
     p₃.1, d * ((a ^ 3 * (p₁ * p₃)⁻¹)⁻¹ : Rˣ).1, 0]

/-- Factorization `paper.tex` eq. `(eq:P-conj)`: `P = D₀ (a C + (d/a) C²) D₀⁻¹`. -/
theorem matrixP_eq_conjGL_qNorm (a p₁ p₃ : Rˣ) (d : R) :
    matrixP a p₁ p₃ d = conjGL (d0GL a p₁ p₃) (qNorm a.1 (d * (a⁻¹ : Rˣ).1)) := by
  have hinv : ((d0GL a p₁ p₃)⁻¹ : GL (Fin 3) R).1 =
      Matrix.diagonal ![1, (p₁ * a⁻¹ : Rˣ).1, (a * p₃⁻¹ : Rˣ).1] := by
    change Matrix.diagonal ![((1 : Rˣ)⁻¹ : Rˣ).1, ((a * p₁⁻¹)⁻¹ : Rˣ).1, ((p₃ * a⁻¹)⁻¹ : Rˣ).1] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  unfold conjGL
  rw [hinv]
  have hd0 : (d0GL a p₁ p₃).1 = Matrix.diagonal ![1, a.1 * (p₁⁻¹ : Rˣ).1, p₃.1 * (a⁻¹ : Rˣ).1] := rfl
  rw [hd0, diagonal_fin_three, diagonal_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixP, qNorm, shiftC, pow_succ, mul_assoc] <;>
    (try ring_nf) <;>
    first
    | ring
    | (rw [show a.1 * p₁.1 * (a⁻¹ : Rˣ).1 = p₁.1 * (a.1 * (a⁻¹ : Rˣ).1) by ring,
           a.mul_inv, mul_one])
    | (rw [mul_assoc (d * (p₁⁻¹ : Rˣ).1), a.mul_inv, mul_one])

private theorem omegaUnit_inv_val {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ((omegaUnit hω)⁻¹ : Rˣ).1 = ω ^ 2 := rfl

private theorem d1GL_inv_val {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ((d1GL hω)⁻¹ : GL (Fin 3) R).1 = Matrix.diagonal ![1, ω ^ 2, ω] := by
  change Matrix.diagonal ![((1 : Rˣ)⁻¹ : Rˣ).1, ((omegaUnit hω)⁻¹ : Rˣ).1,
    ((omegaUnit hω * omegaUnit hω)⁻¹ : Rˣ).1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omegaUnit_inv_val hω, omega_sq_mul_sq hω]

private theorem d2GL_inv_val {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    ((d2GL hω)⁻¹ : GL (Fin 3) R).1 = Matrix.diagonal ![1, ω, ω ^ 2] := by
  change Matrix.diagonal ![((1 : Rˣ)⁻¹ : Rˣ).1, ((omegaUnit hω * omegaUnit hω)⁻¹ : Rˣ).1,
    ((omegaUnit hω)⁻¹ : Rˣ).1] = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omegaUnit_inv_val hω, omega_sq_mul_sq hω]

private theorem conjGL_d1_v0Pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    conjGL (d1GL hω) (v0Pos ω) = !![0, ω ^ 2, -(ω ^ 2); -ω, 0, 1; ω, -1, 0] := by
  unfold conjGL
  rw [d1GL_inv_val hω]
  have hd1 : (d1GL hω).1 = Matrix.diagonal ![1, ω, ω ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d1GL, diagGL, omegaUnit, pow_two]
  rw [hd1, diagonal_fin_three, diagonal_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v0Pos] <;> omega_red hω

private theorem conjGL_d2_v0Pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    conjGL (d2GL hω) (v0Pos ω) = !![0, ω, -1; -(ω ^ 2), 0, ω ^ 2; 1, -ω, 0] := by
  unfold conjGL
  rw [d2GL_inv_val hω]
  have hd2 : (d2GL hω).1 = Matrix.diagonal ![1, ω ^ 2, ω] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d2GL, diagGL, omegaUnit, pow_two]
  rw [hd2, diagonal_fin_three, diagonal_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v0Pos] <;> omega_red hω

private theorem conjGL_d1_v0Neg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    conjGL (d1GL hω) (v0Neg ω) = !![0, ω ^ 2, -1; -ω, 0, ω; 1, -(ω ^ 2), 0] := by
  unfold conjGL
  rw [d1GL_inv_val hω]
  have hd1 : (d1GL hω).1 = Matrix.diagonal ![1, ω, ω ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d1GL, diagGL, omegaUnit, pow_two]
  rw [hd1, diagonal_fin_three, diagonal_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v0Neg] <;> omega_red hω

/-- Zero sum of the three rotated matrices `∑_{k=0}^2 D_k V₀⁺ D_k⁻¹ = 0`. -/
theorem sum_dk_v0Pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    conjGL (dkGL hω 0) (v0Pos ω) +
      conjGL (dkGL hω 1) (v0Pos ω) +
      conjGL (dkGL hω 2) (v0Pos ω) = 0 := by
  rw [dkGL_zero, dkGL_one, dkGL_two, conjGL_d1_v0Pos hω, conjGL_d2_v0Pos hω]
  have h0 : conjGL (1 : GL (Fin 3) R) (v0Pos ω) = v0Pos ω := by simp [conjGL]
  rw [h0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v0Pos] <;> omega_red hω

theorem sum_dk_v0Neg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    conjGL (dkGL hω 0) (v0Neg ω) +
      conjGL (dkGL hω 1) (v0Neg ω) +
      conjGL (dkGL hω 2) (v0Neg ω) = 0 := by
  have h := sum_dk_v0Pos (R := R) (omega_sq_root hω)
  rw [v0Pos_swap_omega hω] at h
  have hd1 : dkGL (omega_sq_root hω) 1 = dkGL hω 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dkGL, diagGL, omegaUnit, omega_sq_sq hω]
    omega_red hω
  have hd2 : dkGL (omega_sq_root hω) 2 = dkGL hω 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dkGL, diagGL, omegaUnit, omega_sq_sq hω]
    omega_red hω
  have hd0 : dkGL (omega_sq_root hω) 0 = dkGL hω 0 := by
    rw [dkGL_zero, dkGL_zero]
  rw [hd0, hd1, hd2] at h
  simpa [add_comm, add_left_comm, add_assoc] using h

/-- Conjugation covariance `paper.tex` eq. `(eq:C-cov)` for `V₀⁺`:
`C V₀⁺ C⁻¹ = D₂ V₀⁺ D₂⁻¹`. -/
theorem shiftC_conj_v0Pos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    conjGL shiftCGL (v0Pos ω) = conjGL (d2GL hω) (v0Pos ω) := by
  rw [conjGL_d2_v0Pos hω]
  have hsc : (shiftCGL⁻¹ : GL (Fin 3) R).1 = shiftC * shiftC := rfl
  unfold conjGL
  rw [hsc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shiftCGL, shiftC, v0Pos]

/-- Conjugation covariance `paper.tex` eq. `(eq:C-cov)` for `V₀⁻`:
`C V₀⁻ C⁻¹ = D₁ V₀⁻ D₁⁻¹`. -/
theorem shiftC_conj_v0Neg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    conjGL shiftCGL (v0Neg ω) = conjGL (d1GL hω) (v0Neg ω) := by
  have h := shiftC_conj_v0Pos (R := R) (omega_sq_root hω)
  rw [v0Pos_swap_omega hω] at h
  have hd : d2GL (omega_sq_root hω) = d1GL hω := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d2GL, d1GL, diagGL, omegaUnit, omega_sq_mul_sq hω, omega_sq_sq hω]
    omega_red hω
  rwa [hd] at h

/-- Core Okubo kernel identity for `V₀⁺` (cleared denominators using `adjugate`):
`threeOkuboMul ω (V₀⁺ * Q(x,y).adjugate) (diag(m₁, m₂, -m₁ - m₂) * Q(x,y).adjugate) = 0`. -/
theorem threeOkuboMul_v0Pos_qNorm_adj {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y m₁ m₂ : R) :
    threeOkuboMul ω (v0Pos ω * (qNorm x y).adjugate)
      (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] * (qNorm x y).adjugate) = 0 := by
  rw [qNorm_adjugate, diagonal_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [threeOkuboMul, v0Pos, Matrix.trace_fin_three] <;>
    omega_red hω

/-- Core Okubo kernel identity for `V₀⁻` (cleared denominators using `adjugate`):
`threeOkuboMul ω (diag(m₁, m₂, -m₁ - m₂) * Q(x,y).adjugate) (V₀⁻ * Q(x,y).adjugate) = 0`. -/
theorem threeOkuboMul_qNorm_adj_v0Neg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y m₁ m₂ : R) :
    threeOkuboMul ω (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] * (qNorm x y).adjugate)
      (v0Neg ω * (qNorm x y).adjugate) = 0 := by
  have h := threeOkuboMul_v0Pos_qNorm_adj (R := R) (omega_sq_root hω) x y m₁ m₂
  rw [v0Pos_swap_omega hω] at h
  exact (threeOkuboMul_swap_eq_zero_iff hω _ _).mp h

/-- Exact spinor binary cubic determinant for `V₀⁺`:
`det (s V₀⁺ + t (D₁ V₀⁺ D₁⁻¹)) = -3 (ω - ω²) s t (s - t)`. -/
theorem det_v0Pos_pencil {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (s t : R) :
    (s • v0Pos ω + t • conjGL (d1GL hω) (v0Pos ω)).det =
      -3 * (ω - ω ^ 2) * s * t * (s - t) := by
  rw [conjGL_d1_v0Pos hω, Matrix.det_fin_three]
  simp [v0Pos]
  omega_red hω

/-- Exact spinor binary cubic determinant for `V₀⁻`:
`det (s V₀⁻ + t (D₁ V₀⁻ D₁⁻¹)) = -3 (ω - ω²) s t (s - t)`. -/
theorem det_v0Neg_pencil {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (s t : R) :
    (s • v0Neg ω + t • conjGL (d1GL hω) (v0Neg ω)).det =
      -3 * (ω - ω ^ 2) * s * t * (s - t) := by
  rw [conjGL_d1_v0Neg hω, Matrix.det_fin_three]
  simp [v0Neg]
  omega_red hω

/-- Cleared-denominator spinor vectors `U_k⁺,adj := (D₀ D_k) V₀⁺ (D₀ D_k)⁻¹ · P.adjugate`. -/
def uAdjPos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R) (P : Matrix (Fin 3) (Fin 3) R)
    (k : ℕ) : Matrix (Fin 3) (Fin 3) R :=
  conjGL (D₀ * dkGL hω k) (v0Pos ω) * P.adjugate

/-- Cleared-denominator spinor vectors `U_k⁻,adj := (D₀ D_k) V₀⁻ (D₀ D_k)⁻¹ · P.adjugate`. -/
def uAdjNeg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R) (P : Matrix (Fin 3) (Fin 3) R)
    (k : ℕ) : Matrix (Fin 3) (Fin 3) R :=
  conjGL (D₀ * dkGL hω k) (v0Neg ω) * P.adjugate

/-- Exact spinor vectors `U_k⁺ := (D₀ D_k) V₀⁺ (D₀ D_k)⁻¹ · P⁻¹` for `P ∈ GL₃(R)`. -/
def uVecPos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) (k : ℕ) :
    Matrix (Fin 3) (Fin 3) R :=
  conjGL (D₀ * dkGL hω k) (v0Pos ω) * (P⁻¹ : GL (Fin 3) R).1

/-- Exact spinor vectors `U_k⁻ := (D₀ D_k) V₀⁻ (D₀ D_k)⁻¹ · P⁻¹` for `P ∈ GL₃(R)`. -/
def uVecNeg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) (k : ℕ) :
    Matrix (Fin 3) (Fin 3) R :=
  conjGL (D₀ * dkGL hω k) (v0Neg ω) * (P⁻¹ : GL (Fin 3) R).1

theorem isTraceless_v0Pos_qNorm_adj {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y : R) :
    IsTraceless (v0Pos ω * (qNorm x y).adjugate) := by
  rw [IsTraceless, qNorm_adjugate, Matrix.trace_fin_three]
  simp [v0Pos]
  omega_red hω

theorem isTraceless_v0Neg_qNorm_adj {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y : R) :
    IsTraceless (v0Neg ω * (qNorm x y).adjugate) := by
  rw [IsTraceless, qNorm_adjugate, Matrix.trace_fin_three]
  simp [v0Neg]
  omega_red hω

private theorem conjGL_adjugate (g : GL (Fin 3) R) (A : Matrix (Fin 3) (Fin 3) R) :
    (conjGL g A).adjugate = conjGL g A.adjugate := by
  have hg : g.1.det * (g⁻¹ : GL (Fin 3) R).1.det = 1 := by
    rw [← Matrix.det_mul, show g.1 * (g⁻¹ : GL (Fin 3) R).1 = 1 from
      congrArg Units.val (mul_inv_cancel g), Matrix.det_one]
  unfold conjGL
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  have h1 : g.1.adjugate = g.1.det • (g⁻¹ : GL (Fin 3) R).1 := by
    calc g.1.adjugate = g.1.adjugate * (g.1 * (g⁻¹ : GL (Fin 3) R).1) := by
            rw [show g.1 * (g⁻¹ : GL (Fin 3) R).1 = 1 from
              congrArg Units.val (mul_inv_cancel g), Matrix.mul_one]
      _ = (g.1.adjugate * g.1) * (g⁻¹ : GL (Fin 3) R).1 := by rw [Matrix.mul_assoc]
      _ = g.1.det • (g⁻¹ : GL (Fin 3) R).1 := by
            rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h2 : (g⁻¹ : GL (Fin 3) R).1.adjugate = (g⁻¹ : GL (Fin 3) R).1.det • g.1 := by
    calc (g⁻¹ : GL (Fin 3) R).1.adjugate
        = (g⁻¹ : GL (Fin 3) R).1.adjugate * ((g⁻¹ : GL (Fin 3) R).1 * g.1) := by
            rw [show (g⁻¹ : GL (Fin 3) R).1 * g.1 = 1 from
              congrArg Units.val (inv_mul_cancel g), Matrix.mul_one]
      _ = ((g⁻¹ : GL (Fin 3) R).1.adjugate * (g⁻¹ : GL (Fin 3) R).1) * g.1 := by
            rw [Matrix.mul_assoc]
      _ = (g⁻¹ : GL (Fin 3) R).1.det • g.1 := by
            rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, h2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [hg, one_smul]

private theorem conjGL_inv_dkGL_qNorm {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y : R) (k : ℕ) :
    conjGL ((dkGL hω k)⁻¹) (qNorm x y) = qNorm (ω ^ k * x) (ω ^ (2 * k) * y) := by
  have hω3 : ω ^ 3 = 1 := omega_cube hω
  have hpow : ∀ n : ℕ, (ω ^ n) ^ 3 = 1 := fun n => by
    rw [← pow_mul, mul_comm n 3, pow_mul, hω3, one_pow]
  have h1 : (ω ^ (2 * k) : R) = ω ^ k * ω ^ k := by rw [two_mul, pow_add]
  have h3 : (ω ^ k : R) * (ω ^ (2 * k) : R) = 1 := by
    rw [h1, show ω ^ k * (ω ^ k * ω ^ k) = (ω ^ k) ^ 3 by ring, hpow k]
  have hinv_k_u : (omegaUnit hω ^ k)⁻¹ = omegaUnit hω ^ (2 * k) := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    exact h3
  have hinv_2k_u : (omegaUnit hω ^ (2 * k))⁻¹ = omegaUnit hω ^ k := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    rw [mul_comm]
    exact h3
  have hinv_k : ((omegaUnit hω ^ k)⁻¹ : Rˣ).1 = ω ^ (2 * k) := congrArg Units.val hinv_k_u
  have hinv_2k : ((omegaUnit hω ^ (2 * k))⁻¹ : Rˣ).1 = ω ^ k := congrArg Units.val hinv_2k_u
  unfold conjGL
  simp only [inv_inv]
  change Matrix.diagonal ![1, ((omegaUnit hω ^ k)⁻¹ : Rˣ).1, ((omegaUnit hω ^ (2 * k))⁻¹ : Rˣ).1] *
      qNorm x y * Matrix.diagonal ![1, (omegaUnit hω ^ k).1, (omegaUnit hω ^ (2 * k)).1] =
    qNorm (ω ^ k * x) (ω ^ (2 * k) * y)
  have hval_k : (omegaUnit hω ^ k).1 = ω ^ k := rfl
  have hval_2k : (omegaUnit hω ^ (2 * k)).1 = ω ^ (2 * k) := rfl
  rw [hinv_k, hinv_2k, hval_k, hval_2k, h1, diagonal_fin_three, diagonal_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qNorm, shiftC] <;>
    ring_nf
  simp only [show ω ^ (k * 4) = ω ^ k by
    rw [show k * 4 = k + 3 * k by ring, pow_add, pow_mul, hω3, one_pow, mul_one]]

private theorem conjGL_mul_GL (g h : GL (Fin 3) R) (A : Matrix (Fin 3) (Fin 3) R) :
    conjGL (g * h) A = conjGL g (conjGL h A) := by
  unfold conjGL
  rw [_root_.mul_inv_rev]
  simp only [Units.val_mul, Matrix.mul_assoc]

private theorem conjGL_zero (g : GL (Fin 3) R) :
    conjGL g (0 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  simp [conjGL]

private theorem conjGL_qNorm_adj_eq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (x y : R) (k : ℕ) :
    (conjGL D₀ (qNorm x y)).adjugate =
      conjGL (D₀ * dkGL hω k) (qNorm (ω ^ k * x) (ω ^ (2 * k) * y)).adjugate := by
  rw [conjGL_adjugate, ← conjGL_inv_dkGL_qNorm hω x y k, conjGL_adjugate, conjGL_mul_GL]
  congr 1
  rw [← conjGL_mul_GL, mul_inv_cancel]
  simp [conjGL]

private theorem uAdjPos_eq_conjGL {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (x y : R) (k : ℕ) :
    uAdjPos hω D₀ (conjGL D₀ (qNorm x y)) k =
      conjGL (D₀ * dkGL hω k) (v0Pos ω * (qNorm (ω ^ k * x) (ω ^ (2 * k) * y)).adjugate) := by
  rw [uAdjPos, conjGL_qNorm_adj_eq hω D₀ x y k, conjGL_mul]

private theorem uAdjNeg_eq_conjGL {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (x y : R) (k : ℕ) :
    uAdjNeg hω D₀ (conjGL D₀ (qNorm x y)) k =
      conjGL (D₀ * dkGL hω k) (v0Neg ω * (qNorm (ω ^ k * x) (ω ^ (2 * k) * y)).adjugate) := by
  rw [uAdjNeg, conjGL_qNorm_adj_eq hω D₀ x y k, conjGL_mul]

/-- Every `U_k⁺,adj` is traceless for all `k : ℕ`. -/
theorem isTraceless_uAdjPos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (x y : R) (k : ℕ) :
    IsTraceless (uAdjPos hω D₀ (conjGL D₀ (qNorm x y)) k) := by
  rw [uAdjPos_eq_conjGL]
  exact isTraceless_conjGL _ (isTraceless_v0Pos_qNorm_adj hω _ _)

/-- Every `U_k⁻,adj` is traceless for all `k : ℕ`. -/
theorem isTraceless_uAdjNeg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (x y : R) (k : ℕ) :
    IsTraceless (uAdjNeg hω D₀ (conjGL D₀ (qNorm x y)) k) := by
  rw [uAdjNeg_eq_conjGL]
  exact isTraceless_conjGL _ (isTraceless_v0Neg_qNorm_adj hω _ _)

/-- Exact Okubo kernel membership for `U_k⁺,adj` (`Theorem 3.2(2)`, cleared denominators):
for any diagonal `D₀ = diagGL u₀ u₁ u₂` and `P = D₀ Q(x, y) D₀⁻¹`,
`threeOkuboMul ω (U_k⁺,adj) (M * P.adjugate) = 0` for every traceless diagonal `M`. -/
theorem threeOkuboMul_uAdjPos_diag {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (u₀ u₁ u₂ : Rˣ) (x y m₁ m₂ : R) (k : ℕ) :
    threeOkuboMul ω
      (uAdjPos hω (diagGL u₀ u₁ u₂) (conjGL (diagGL u₀ u₁ u₂) (qNorm x y)) k)
      (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] *
        (conjGL (diagGL u₀ u₁ u₂) (qNorm x y)).adjugate) = 0 := by
  rw [uAdjPos_eq_conjGL]
  have hM : Matrix.diagonal ![m₁, m₂, -m₁ - m₂] *
        (conjGL (diagGL u₀ u₁ u₂) (qNorm x y)).adjugate =
      conjGL (diagGL u₀ u₁ u₂ * dkGL hω k)
        (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] *
          (qNorm (ω ^ k * x) (ω ^ (2 * k) * y)).adjugate) := by
    rw [conjGL_qNorm_adj_eq hω (diagGL u₀ u₁ u₂) x y k, ← conjGL_mul]
    congr 1
    rw [conjGL_mul_GL]
    have h1 : conjGL (dkGL hω k) (Matrix.diagonal ![m₁, m₂, -m₁ - m₂]) =
        Matrix.diagonal ![m₁, m₂, -m₁ - m₂] := diagGL_comm_diagonal _ _ _ _
    rw [h1, diagGL_comm_diagonal]
  rw [hM, threeOkuboMul_conjGL, threeOkuboMul_v0Pos_qNorm_adj hω, conjGL_zero]

/-- Exact Okubo kernel membership for `U_k⁻,adj` (`Theorem 3.2(2)`, cleared denominators):
for any diagonal `D₀ = diagGL u₀ u₁ u₂` and `P = D₀ Q(x, y) D₀⁻¹`,
`threeOkuboMul ω (M * P.adjugate) (U_k⁻,adj) = 0` for every traceless diagonal `M`. -/
theorem threeOkuboMul_uAdjNeg_diag {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (u₀ u₁ u₂ : Rˣ) (x y m₁ m₂ : R) (k : ℕ) :
    threeOkuboMul ω
      (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] *
        (conjGL (diagGL u₀ u₁ u₂) (qNorm x y)).adjugate)
      (uAdjNeg hω (diagGL u₀ u₁ u₂) (conjGL (diagGL u₀ u₁ u₂) (qNorm x y)) k) = 0 := by
  rw [uAdjNeg_eq_conjGL]
  have hM : Matrix.diagonal ![m₁, m₂, -m₁ - m₂] *
        (conjGL (diagGL u₀ u₁ u₂) (qNorm x y)).adjugate =
      conjGL (diagGL u₀ u₁ u₂ * dkGL hω k)
        (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] *
          (qNorm (ω ^ k * x) (ω ^ (2 * k) * y)).adjugate) := by
    rw [conjGL_qNorm_adj_eq hω (diagGL u₀ u₁ u₂) x y k, ← conjGL_mul]
    congr 1
    rw [conjGL_mul_GL]
    have h1 : conjGL (dkGL hω k) (Matrix.diagonal ![m₁, m₂, -m₁ - m₂]) =
        Matrix.diagonal ![m₁, m₂, -m₁ - m₂] := diagGL_comm_diagonal _ _ _ _
    rw [h1, diagGL_comm_diagonal]
  rw [hM, threeOkuboMul_conjGL, threeOkuboMul_qNorm_adj_v0Neg hω, conjGL_zero]

/-- Corollary for the explicit `matrixP a p₁ p₃ d` and `d0GL a p₁ p₃` from `paper.tex`. -/
theorem threeOkuboMul_uAdjPos_matrixP {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a p₁ p₃ : Rˣ) (d m₁ m₂ : R) (k : ℕ) :
    threeOkuboMul ω
      (uAdjPos hω (d0GL a p₁ p₃) (matrixP a p₁ p₃ d) k)
      (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] * (matrixP a p₁ p₃ d).adjugate) = 0 := by
  rw [matrixP_eq_conjGL_qNorm]
  exact threeOkuboMul_uAdjPos_diag hω 1 (a * p₁⁻¹) (p₃ * a⁻¹) a.1 (d * (a⁻¹ : Rˣ).1) m₁ m₂ k

theorem threeOkuboMul_uAdjNeg_matrixP {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a p₁ p₃ : Rˣ) (d m₁ m₂ : R) (k : ℕ) :
    threeOkuboMul ω
      (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] * (matrixP a p₁ p₃ d).adjugate)
      (uAdjNeg hω (d0GL a p₁ p₃) (matrixP a p₁ p₃ d) k) = 0 := by
  rw [matrixP_eq_conjGL_qNorm]
  exact threeOkuboMul_uAdjNeg_diag hω 1 (a * p₁⁻¹) (p₃ * a⁻¹) a.1 (d * (a⁻¹ : Rˣ).1) m₁ m₂ k

theorem okuboMul_uAdjPos_matrixP [Invertible (3 : R)] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a p₁ p₃ : Rˣ) (d m₁ m₂ : R) (k : ℕ) :
    okuboMul ω
      (uAdjPos hω (d0GL a p₁ p₃) (matrixP a p₁ p₃ d) k)
      (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] * (matrixP a p₁ p₃ d).adjugate) = 0 :=
  (okuboMul_eq_zero_iff ω _ _).mpr (threeOkuboMul_uAdjPos_matrixP hω a p₁ p₃ d m₁ m₂ k)

theorem okuboMul_uAdjNeg_matrixP [Invertible (3 : R)] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a p₁ p₃ : Rˣ) (d m₁ m₂ : R) (k : ℕ) :
    okuboMul ω
      (Matrix.diagonal ![m₁, m₂, -m₁ - m₂] * (matrixP a p₁ p₃ d).adjugate)
      (uAdjNeg hω (d0GL a p₁ p₃) (matrixP a p₁ p₃ d) k) = 0 :=
  (okuboMul_eq_zero_iff ω _ _).mpr (threeOkuboMul_uAdjNeg_matrixP hω a p₁ p₃ d m₁ m₂ k)

/-- Zero sum for `U_k⁺,adj`: `U₀⁺,adj + U₁⁺,adj + U₂⁺,adj = 0`. -/
theorem sum_uAdjPos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (P : Matrix (Fin 3) (Fin 3) R) :
    uAdjPos hω D₀ P 0 + uAdjPos hω D₀ P 1 + uAdjPos hω D₀ P 2 = 0 := by
  unfold uAdjPos
  rw [← add_mul, ← add_mul,
      conjGL_mul_GL, conjGL_mul_GL, conjGL_mul_GL,
      ← conjGL_add, ← conjGL_add, sum_dk_v0Pos hω, conjGL_zero, Matrix.zero_mul]

/-- Zero sum for `U_k⁻,adj`: `U₀⁻,adj + U₁⁻,adj + U₂⁻,adj = 0`. -/
theorem sum_uAdjNeg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (P : Matrix (Fin 3) (Fin 3) R) :
    uAdjNeg hω D₀ P 0 + uAdjNeg hω D₀ P 1 + uAdjNeg hω D₀ P 2 = 0 := by
  unfold uAdjNeg
  rw [← add_mul, ← add_mul,
      conjGL_mul_GL, conjGL_mul_GL, conjGL_mul_GL,
      ← conjGL_add, ← conjGL_add, sum_dk_v0Neg hω, conjGL_zero, Matrix.zero_mul]

/-- Zero sum for exact `U_k⁺`: `U₀⁺ + U₁⁺ + U₂⁺ = 0`. -/
theorem sum_uVecPos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) :
    uVecPos hω D₀ P 0 + uVecPos hω D₀ P 1 + uVecPos hω D₀ P 2 = 0 := by
  unfold uVecPos
  rw [← add_mul, ← add_mul,
      conjGL_mul_GL, conjGL_mul_GL, conjGL_mul_GL,
      ← conjGL_add, ← conjGL_add, sum_dk_v0Pos hω, conjGL_zero, Matrix.zero_mul]

/-- Zero sum for exact `U_k⁻`: `U₀⁻ + U₁⁻ + U₂⁻ = 0`. -/
theorem sum_uVecNeg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) :
    uVecNeg hω D₀ P 0 + uVecNeg hω D₀ P 1 + uVecNeg hω D₀ P 2 = 0 := by
  unfold uVecNeg
  rw [← add_mul, ← add_mul,
      conjGL_mul_GL, conjGL_mul_GL, conjGL_mul_GL,
      ← conjGL_add, ← conjGL_add, sum_dk_v0Neg hω, conjGL_zero, Matrix.zero_mul]

/-- Total Killing-isotropy of the spinor `2`-plane `(V₀⁺ Q.adj, D₁ V₀⁺ D₁⁻¹ Q.adj)`. -/
theorem killingBilin_v0Pos_qNorm_adj_pair {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y : R) :
    killingQuad2 (v0Pos ω * (qNorm x y).adjugate) = 0 ∧
    killingQuad2 (conjGL (d1GL hω) (v0Pos ω) * (qNorm x y).adjugate) = 0 ∧
    killingBilin (v0Pos ω * (qNorm x y).adjugate)
      (conjGL (d1GL hω) (v0Pos ω) * (qNorm x y).adjugate) = 0 := by
  rw [qNorm_adjugate, conjGL_d1_v0Pos hω]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [killingQuad2, killingBilin]
    rw [Matrix.trace_fin_three]
    simp [v0Pos]
    omega_red hω

/-- Total Killing-isotropy of the spinor `2`-plane `(V₀⁻ Q.adj, D₁ V₀⁻ D₁⁻¹ Q.adj)`. -/
theorem killingBilin_v0Neg_qNorm_adj_pair {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (x y : R) :
    killingQuad2 (v0Neg ω * (qNorm x y).adjugate) = 0 ∧
    killingQuad2 (conjGL (d1GL hω) (v0Neg ω) * (qNorm x y).adjugate) = 0 ∧
    killingBilin (v0Neg ω * (qNorm x y).adjugate)
      (conjGL (d1GL hω) (v0Neg ω) * (qNorm x y).adjugate) = 0 := by
  rw [qNorm_adjugate, conjGL_d1_v0Neg hω]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [killingQuad2, killingBilin]
    rw [Matrix.trace_fin_three]
    simp [v0Neg]
    omega_red hω

/-- Vanishing of `det U_k⁺,adj = 0` for all `k : ℕ`. -/
theorem det_uAdjPos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (P : Matrix (Fin 3) (Fin 3) R) (k : ℕ) :
    (uAdjPos hω D₀ P k).det = 0 := by
  rw [uAdjPos, Matrix.det_mul, det_conjGL, det_v0Pos, zero_mul]

/-- Vanishing of `det U_k⁻,adj = 0` for all `k : ℕ`. -/
theorem det_uAdjNeg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (P : Matrix (Fin 3) (Fin 3) R) (k : ℕ) :
    (uAdjNeg hω D₀ P k).det = 0 := by
  rw [uAdjNeg, Matrix.det_mul, det_conjGL, det_v0Neg, zero_mul]

/-- Vanishing of `det U_k⁺ = 0` for all `k : ℕ`. -/
theorem det_uVecPos {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) (k : ℕ) :
    (uVecPos hω D₀ P k).det = 0 := by
  rw [uVecPos, Matrix.det_mul, det_conjGL, det_v0Pos, zero_mul]

/-- Vanishing of `det U_k⁻ = 0` for all `k : ℕ`. -/
theorem det_uVecNeg {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) (k : ℕ) :
    (uVecNeg hω D₀ P k).det = 0 := by
  rw [uVecNeg, Matrix.det_mul, det_conjGL, det_v0Neg, zero_mul]

/-- **Spinor cubic determinant identity (`Theorem 3.2(3)`, adjugate/polynomial form) for `+`:**
`det (s U₀⁺,adj + t U₁⁺,adj) = -3 (ω - ω²) s t (s - t) · (det P)²`. -/
theorem det_uAdjPos_pencil {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (P : Matrix (Fin 3) (Fin 3) R) (s t : R) :
    (s • uAdjPos hω D₀ P 0 + t • uAdjPos hω D₀ P 1).det =
      -3 * (ω - ω ^ 2) * s * t * (s - t) * P.det ^ 2 := by
  unfold uAdjPos
  rw [dkGL_zero, dkGL_one, mul_one, conjGL_mul_GL]
  have hfactor :
      s • (conjGL D₀ (v0Pos ω) * P.adjugate) +
        t • (conjGL D₀ (conjGL (d1GL hω) (v0Pos ω)) * P.adjugate) =
      conjGL D₀ (s • v0Pos ω + t • conjGL (d1GL hω) (v0Pos ω)) * P.adjugate := by
    rw [conjGL_add, conjGL_smul, conjGL_smul, add_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [hfactor, Matrix.det_mul, det_conjGL, det_v0Pos_pencil hω,
      Matrix.det_adjugate, Fintype.card_fin]

/-- **Spinor cubic determinant identity (`Theorem 3.2(3)`, adjugate/polynomial form) for `-`:**
`det (s U₀⁻,adj + t U₁⁻,adj) = -3 (ω - ω²) s t (s - t) · (det P)²`. -/
theorem det_uAdjNeg_pencil {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ : GL (Fin 3) R)
    (P : Matrix (Fin 3) (Fin 3) R) (s t : R) :
    (s • uAdjNeg hω D₀ P 0 + t • uAdjNeg hω D₀ P 1).det =
      -3 * (ω - ω ^ 2) * s * t * (s - t) * P.det ^ 2 := by
  unfold uAdjNeg
  rw [dkGL_zero, dkGL_one, mul_one, conjGL_mul_GL]
  have hfactor :
      s • (conjGL D₀ (v0Neg ω) * P.adjugate) +
        t • (conjGL D₀ (conjGL (d1GL hω) (v0Neg ω)) * P.adjugate) =
      conjGL D₀ (s • v0Neg ω + t • conjGL (d1GL hω) (v0Neg ω)) * P.adjugate := by
    rw [conjGL_add, conjGL_smul, conjGL_smul, add_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [hfactor, Matrix.det_mul, det_conjGL, det_v0Neg_pencil hω,
      Matrix.det_adjugate, Fintype.card_fin]

/-- **Spinor cubic determinant identity (`Theorem 3.2(3)`, cleared-denominator form) for `+`:**
`det(P) · det (s U₀⁺ + t U₁⁺) = -3 (ω - ω²) s t (s - t)`. -/
theorem det_uVecPos_pencil {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) (s t : R) :
    P.1.det * (s • uVecPos hω D₀ P 0 + t • uVecPos hω D₀ P 1).det =
      -3 * (ω - ω ^ 2) * s * t * (s - t) := by
  unfold uVecPos
  rw [dkGL_zero, dkGL_one, mul_one, conjGL_mul_GL]
  have hfactor :
      s • (conjGL D₀ (v0Pos ω) * (P⁻¹ : GL (Fin 3) R).1) +
        t • (conjGL D₀ (conjGL (d1GL hω) (v0Pos ω)) * (P⁻¹ : GL (Fin 3) R).1) =
      conjGL D₀ (s • v0Pos ω + t • conjGL (d1GL hω) (v0Pos ω)) * (P⁻¹ : GL (Fin 3) R).1 := by
    rw [conjGL_add, conjGL_smul, conjGL_smul, add_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [hfactor, Matrix.det_mul, det_conjGL, det_v0Pos_pencil hω]
  have hdet : P.1.det * (P⁻¹ : GL (Fin 3) R).1.det = 1 := by
    rw [← Matrix.det_mul, show P.1 * (P⁻¹ : GL (Fin 3) R).1 = 1 from
      congrArg Units.val (mul_inv_cancel P), Matrix.det_one]
  linear_combination (-3 * (ω - ω ^ 2) * s * t * (s - t)) * hdet

/-- **Spinor cubic determinant identity (`Theorem 3.2(3)`, cleared-denominator form) for `-`:**
`det(P) · det (s U₀⁻ + t U₁⁻) = -3 (ω - ω²) s t (s - t)`. -/
theorem det_uVecNeg_pencil {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (D₀ P : GL (Fin 3) R) (s t : R) :
    P.1.det * (s • uVecNeg hω D₀ P 0 + t • uVecNeg hω D₀ P 1).det =
      -3 * (ω - ω ^ 2) * s * t * (s - t) := by
  unfold uVecNeg
  rw [dkGL_zero, dkGL_one, mul_one, conjGL_mul_GL]
  have hfactor :
      s • (conjGL D₀ (v0Neg ω) * (P⁻¹ : GL (Fin 3) R).1) +
        t • (conjGL D₀ (conjGL (d1GL hω) (v0Neg ω)) * (P⁻¹ : GL (Fin 3) R).1) =
      conjGL D₀ (s • v0Neg ω + t • conjGL (d1GL hω) (v0Neg ω)) * (P⁻¹ : GL (Fin 3) R).1 := by
    rw [conjGL_add, conjGL_smul, conjGL_smul, add_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [hfactor, Matrix.det_mul, det_conjGL, det_v0Neg_pencil hω]
  have hdet : P.1.det * (P⁻¹ : GL (Fin 3) R).1.det = 1 := by
    rw [← Matrix.det_mul, show P.1 * (P⁻¹ : GL (Fin 3) R).1 = 1 from
      congrArg Units.val (mul_inv_cancel P), Matrix.det_one]
  linear_combination (-3 * (ω - ω ^ 2) * s * t * (s - t)) * hdet

end CommRing

end CohenLenstraIQ.TrialityOrbits
