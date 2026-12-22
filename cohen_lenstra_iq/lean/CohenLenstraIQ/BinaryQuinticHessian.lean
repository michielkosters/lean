import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

/-!
# Binary Quintic Forms and Their Normalized Hessian

A classically integral binary quintic over a commutative ring `R` is
$$Q(x, y) = \sum_{k=0}^5 \binom{5}{k} a_k x^{5-k} y^k.$$
Its Hessian determinant $\det(\partial_i \partial_j Q)$ is divisible by $400$ in
$\mathbb{Z}[a_0, \dots, a_5, x, y]$, yielding a division-free normalized Hessian
binary sextic `normHess Q : BinarySextic R`.

This file proves:
1. `hessian_eq_400_mul_normHess`: the exact identity relating the formal second
   partial derivatives of `Q` to `400 * (normHess Q).eval x y`.
2. `normHess_quinticOfLinear`: for a sum of two fifth powers
   `Q(x, y) = α (p₁ x + q₁ y)^5 + β (p₂ x + q₂ y)^5`,
   `normHess Q = (α β (p₁ q₂ - p₂ q₁)^2) • H^3` where
   `H(x, y) = (p₁ x + q₁ y)(p₂ x + q₂ y)`.
3. `norm_cancellation`: over any field `K`, if `Nα = u * m^5` with `u ≠ 0` and
   `m ≠ 0`, then `Nα⁻¹ * (m^2 * dH) * m^3 = u⁻¹ * dH`.
-/

namespace CohenLenstraIQ

/-- A classically integral binary quintic form
`Q(x, y) = a₀ x⁵ + 5 a₁ x⁴ y + 10 a₂ x³ y² + 10 a₃ x² y³ + 5 a₄ x y⁴ + a₅ y⁵`. -/
@[ext]
structure BinaryQuintic (R : Type*) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R
  a4 : R
  a5 : R

/-- A binary sextic form
`H(x, y) = h₀ x⁶ + h₁ x⁵ y + h₂ x⁴ y² + h₃ x³ y³ + h₄ x² y⁴ + h₅ x y⁵ + h₆ y⁶`. -/
@[ext]
structure BinarySextic (R : Type*) where
  h0 : R
  h1 : R
  h2 : R
  h3 : R
  h4 : R
  h5 : R
  h6 : R

section CommRing

variable {R : Type*} [CommRing R]

/-- Evaluation of a classically integral binary quintic at `(x, y)`. -/
def BinaryQuintic.eval (Q : BinaryQuintic R) (x y : R) : R :=
  Q.a0 * x ^ 5 + 5 * Q.a1 * x ^ 4 * y + 10 * Q.a2 * x ^ 3 * y ^ 2 +
    10 * Q.a3 * x ^ 2 * y ^ 3 + 5 * Q.a4 * x * y ^ 4 + Q.a5 * y ^ 5

/-- Formal second partial derivative `∂²Q/∂x²` evaluated at `(x, y)`. -/
def BinaryQuintic.dxx (Q : BinaryQuintic R) (x y : R) : R :=
  20 * (Q.a0 * x ^ 3 + 3 * Q.a1 * x ^ 2 * y + 3 * Q.a2 * x * y ^ 2 + Q.a3 * y ^ 3)

/-- Formal mixed partial derivative `∂²Q/∂x∂y` evaluated at `(x, y)`. -/
def BinaryQuintic.dxy (Q : BinaryQuintic R) (x y : R) : R :=
  20 * (Q.a1 * x ^ 3 + 3 * Q.a2 * x ^ 2 * y + 3 * Q.a3 * x * y ^ 2 + Q.a4 * y ^ 3)

/-- Formal second partial derivative `∂²Q/∂y²` evaluated at `(x, y)`. -/
def BinaryQuintic.dyy (Q : BinaryQuintic R) (x y : R) : R :=
  20 * (Q.a2 * x ^ 3 + 3 * Q.a3 * x ^ 2 * y + 3 * Q.a4 * x * y ^ 2 + Q.a5 * y ^ 3)

/-- Evaluation of a binary sextic at `(x, y)`. -/
def BinarySextic.eval (H : BinarySextic R) (x y : R) : R :=
  H.h0 * x ^ 6 + H.h1 * x ^ 5 * y + H.h2 * x ^ 4 * y ^ 2 +
    H.h3 * x ^ 3 * y ^ 3 + H.h4 * x ^ 2 * y ^ 4 + H.h5 * x * y ^ 5 + H.h6 * y ^ 6

/-- Scalar multiplication of a binary quintic form. -/
def scaleQ (s : R) (Q : BinaryQuintic R) : BinaryQuintic R :=
  ⟨s * Q.a0, s * Q.a1, s * Q.a2, s * Q.a3, s * Q.a4, s * Q.a5⟩

@[simp]
theorem eval_scaleQ (s : R) (Q : BinaryQuintic R) (x y : R) :
    (scaleQ s Q).eval x y = s * Q.eval x y := by
  unfold BinaryQuintic.eval scaleQ
  ring

/-- Scalar multiplication of a binary sextic. -/
def scaleSextic (s : R) (H : BinarySextic R) : BinarySextic R :=
  ⟨s * H.h0, s * H.h1, s * H.h2, s * H.h3, s * H.h4, s * H.h5, s * H.h6⟩

theorem scaleSextic_scaleSextic (s t : R) (H : BinarySextic R) :
    scaleSextic s (scaleSextic t H) = scaleSextic (s * t) H := by
  ext <;> simp [scaleSextic] <;> ring

@[simp]
theorem eval_scaleSextic (s : R) (H : BinarySextic R) (x y : R) :
    (scaleSextic s H).eval x y = s * H.eval x y := by
  unfold BinarySextic.eval scaleSextic
  ring

/-- The normalized Hessian `(1 / 400) * det(∂ᵢ∂ⱼ Q)` of a classically integral
binary quintic, defined division-free over any commutative ring `R`. -/
def normHess (Q : BinaryQuintic R) : BinarySextic R where
  h0 := Q.a0 * Q.a2 - Q.a1 ^ 2
  h1 := 3 * Q.a0 * Q.a3 - 3 * Q.a1 * Q.a2
  h2 := 3 * Q.a0 * Q.a4 + 3 * Q.a1 * Q.a3 - 6 * Q.a2 ^ 2
  h3 := Q.a0 * Q.a5 + 7 * Q.a1 * Q.a4 - 8 * Q.a2 * Q.a3
  h4 := 3 * Q.a1 * Q.a5 + 3 * Q.a2 * Q.a4 - 6 * Q.a3 ^ 2
  h5 := 3 * Q.a2 * Q.a5 - 3 * Q.a3 * Q.a4
  h6 := Q.a3 * Q.a5 - Q.a4 ^ 2

/-- Homogeneity of degree 2 for the normalized Hessian. -/
theorem normHess_scaleQ (s : R) (Q : BinaryQuintic R) :
    normHess (scaleQ s Q) = scaleSextic (s ^ 2) (normHess Q) := by
  ext <;> simp [normHess, scaleQ, scaleSextic] <;> ring

/-- The classical Hessian determinant equals `400 * normHess Q`. -/
theorem hessian_eq_400_mul_normHess (Q : BinaryQuintic R) (x y : R) :
    Q.dxx x y * Q.dyy x y - (Q.dxy x y) ^ 2 = 400 * (normHess Q).eval x y := by
  unfold BinaryQuintic.dxx BinaryQuintic.dxy BinaryQuintic.dyy BinarySextic.eval normHess
  ring

/-- The cube of the binary quadratic form `A x² + B x y + C y²`. -/
def cubeQuad (A B C : R) : BinarySextic R where
  h0 := A ^ 3
  h1 := 3 * A ^ 2 * B
  h2 := 3 * A ^ 2 * C + 3 * A * B ^ 2
  h3 := 6 * A * B * C + B ^ 3
  h4 := 3 * A * C ^ 2 + 3 * B ^ 2 * C
  h5 := 3 * B * C ^ 2
  h6 := C ^ 3

theorem eval_cubeQuad (A B C x y : R) :
    (cubeQuad A B C).eval x y = (A * x ^ 2 + B * x * y + C * y ^ 2) ^ 3 := by
  unfold BinarySextic.eval cubeQuad
  ring

/-- The sum of two fifth powers `Q(x, y) = α (p₁ x + q₁ y)⁵ + β (p₂ x + q₂ y)⁵`
in classically integral binomial coordinates. -/
def quinticOfLinear (α β p1 q1 p2 q2 : R) : BinaryQuintic R where
  a0 := α * p1 ^ 5 + β * p2 ^ 5
  a1 := α * p1 ^ 4 * q1 + β * p2 ^ 4 * q2
  a2 := α * p1 ^ 3 * q1 ^ 2 + β * p2 ^ 3 * q2 ^ 2
  a3 := α * p1 ^ 2 * q1 ^ 3 + β * p2 ^ 2 * q2 ^ 3
  a4 := α * p1 * q1 ^ 4 + β * p2 * q2 ^ 4
  a5 := α * q1 ^ 5 + β * q2 ^ 5

theorem eval_quinticOfLinear (α β p1 q1 p2 q2 x y : R) :
    (quinticOfLinear α β p1 q1 p2 q2).eval x y =
      α * (p1 * x + q1 * y) ^ 5 + β * (p2 * x + q2 * y) ^ 5 := by
  unfold BinaryQuintic.eval quinticOfLinear
  ring

/-- Exact normalized Hessian identity for a sum of two fifth powers over any
commutative ring `R`:
`normHess (α L₁⁵ + β L₂⁵) = α β (p₁ q₂ - p₂ q₁)² • (L₁ L₂)³`. -/
theorem normHess_quinticOfLinear (α β p1 q1 p2 q2 : R) :
    normHess (quinticOfLinear α β p1 q1 p2 q2) =
      scaleSextic (α * β * (p1 * q2 - p2 * q1) ^ 2)
        (cubeQuad (p1 * p2) (p1 * q2 + p2 * q1) (q1 * q2)) := by
  ext <;> simp [normHess, quinticOfLinear, scaleSextic, cubeQuad] <;> ring

/-- Evaluation form of `normHess_quinticOfLinear`. -/
theorem eval_normHess_quinticOfLinear (α β p1 q1 p2 q2 x y : R) :
    (normHess (quinticOfLinear α β p1 q1 p2 q2)).eval x y =
      α * β * (p1 * q2 - p2 * q1) ^ 2 *
        ((p1 * x + q1 * y) * (p2 * x + q2 * y)) ^ 3 := by
  rw [normHess_quinticOfLinear, eval_scaleSextic, eval_cubeQuad]
  ring

end CommRing

section NormCancellation

/-- Exact norm cancellation over any field `K`: if `Nα = u * m⁵` with `u ≠ 0` and
`m ≠ 0`, then `Nα⁻¹ * (m² * dH) * m³ = u⁻¹ * dH`. -/
theorem norm_cancellation {K : Type*} [Field K] {Nα u m dH : K}
    (hN : Nα = u * m ^ 5) (hu : u ≠ 0) (hm : m ≠ 0) :
    Nα⁻¹ * (m ^ 2 * dH) * m ^ 3 = u⁻¹ * dH := by
  have _ := hu
  subst hN
  have hm5 : m ^ 5 ≠ 0 := pow_ne_zero 5 hm
  have h1 : (m ^ 5)⁻¹ * m ^ 2 * m ^ 3 = 1 := by
    rw [mul_assoc, ← pow_add]
    exact inv_mul_cancel₀ hm5
  rw [mul_inv]
  calc
    u⁻¹ * (m ^ 5)⁻¹ * (m ^ 2 * dH) * m ^ 3
        = u⁻¹ * ((m ^ 5)⁻¹ * m ^ 2 * m ^ 3) * dH := by ring
    _ = u⁻¹ * 1 * dH := by rw [h1]
    _ = u⁻¹ * dH := by ring

/-- Sextic corollary of `norm_cancellation`, matching
`normHess Q = u⁻¹ * disc(H) * H³`. -/
theorem norm_cancellation_sextic {K : Type*} [Field K] {Nα u m dH : K}
    (hN : Nα = u * m ^ 5) (hu : u ≠ 0) (hm : m ≠ 0) (H3 : BinarySextic K) :
    scaleSextic (Nα⁻¹ * (m ^ 2 * dH)) (scaleSextic (m ^ 3) H3) =
      scaleSextic (u⁻¹ * dH) H3 := by
  have h := norm_cancellation (dH := dH) hN hu hm
  ext <;> simp [scaleSextic] <;> rw [← mul_assoc, h]

/-- Scaling the quadratic form `A x² + B x y + C y²` by `m` scales its cube by `m³`. -/
theorem cubeQuad_scale {R : Type*} [CommRing R] (m A B C : R) :
    cubeQuad (m * A) (m * B) (m * C) = scaleSextic (m ^ 3) (cubeQuad A B C) := by
  ext <;> simp [cubeQuad, scaleSextic] <;> ring

/-- End-to-end connected theorem for the normalized Hessian of the ideal quintic
`Q = Nα⁻¹ • (α L₁⁵ + β L₂⁵)` over any field `K`.
When `α * β = Nα = u * m⁵` (`u ≠ 0`, `m ≠ 0`) and `L₁ L₂ = m (A x² + B x y + C y²)`,
the normalized Hessian simplifies directly to `u⁻¹ * (B² - 4 A C) • (A x² + B x y + C y²)³`. -/
theorem normHess_ideal_quintic {K : Type*} [Field K]
    {α β Nα u m p1 q1 p2 q2 A B C : K}
    (hαβ : α * β = Nα)
    (hN : Nα = u * m ^ 5) (hu : u ≠ 0) (hm : m ≠ 0)
    (hA : p1 * p2 = m * A)
    (hB : p1 * q2 + p2 * q1 = m * B)
    (hC : q1 * q2 = m * C) :
    normHess (scaleQ Nα⁻¹ (quinticOfLinear α β p1 q1 p2 q2)) =
      scaleSextic (u⁻¹ * (B ^ 2 - 4 * A * C)) (cubeQuad A B C) := by
  have hNne : Nα ≠ 0 := by
    rw [hN]
    exact mul_ne_zero hu (pow_ne_zero 5 hm)
  have hdisc : (p1 * q2 - p2 * q1) ^ 2 = m ^ 2 * (B ^ 2 - 4 * A * C) := by
    calc (p1 * q2 - p2 * q1) ^ 2
        = (p1 * q2 + p2 * q1) ^ 2 - 4 * (p1 * p2) * (q1 * q2) := by ring
      _ = (m * B) ^ 2 - 4 * (m * A) * (m * C) := by rw [hA, hB, hC]
      _ = m ^ 2 * (B ^ 2 - 4 * A * C) := by ring
  rw [normHess_scaleQ, normHess_quinticOfLinear, scaleSextic_scaleSextic,
      hA, hB, hC, cubeQuad_scale, hαβ, hdisc]
  have hcoeff : Nα⁻¹ ^ 2 * (Nα * (m ^ 2 * (B ^ 2 - 4 * A * C))) =
      Nα⁻¹ * (m ^ 2 * (B ^ 2 - 4 * A * C)) := by
    calc Nα⁻¹ ^ 2 * (Nα * (m ^ 2 * (B ^ 2 - 4 * A * C)))
        = (Nα⁻¹ * Nα) * Nα⁻¹ * (m ^ 2 * (B ^ 2 - 4 * A * C)) := by ring
      _ = 1 * Nα⁻¹ * (m ^ 2 * (B ^ 2 - 4 * A * C)) := by rw [inv_mul_cancel₀ hNne]
      _ = Nα⁻¹ * (m ^ 2 * (B ^ 2 - 4 * A * C)) := by ring
  rw [hcoeff]
  exact norm_cancellation_sextic hN hu hm (cubeQuad A B C)

end NormCancellation

end CohenLenstraIQ
