import Mathlib

/-!
# Supersingular Traces & Galois Prime-Power Identities (Sections 4 & 5 of `paper.tex`)

Formalizes two arithmetic identities over cyclic Galois extensions `L/ℚ` of degree `d`:
1. **Supersingular trace parity:** If `E/ℚ` is supersingular at an unramified prime `P > 3`
   (Frobenius eigenvalues `π, -π`), then `π^f + (-π)^f = 0` for odd `f` and `2 * π^f` for even `f`.
2. **Galois prime-power weight identity (`g_p * f_p = d`):**
   For an unramified rational prime `p` splitting into `g_p` places of residue degree `f_p`
   in a Galois extension `L/ℚ` of degree `d`, `d * log p = g_p * log (p^{f_p})`.
-/

set_option autoImplicit false

namespace AbelianBSD.EulerFactor

/-- If `π, -π` are opposite Frobenius eigenvalues (supersingular prime `a_P = 0`),
then for every ODD residue degree `f`, `π^f + (-π)^f = 0`. -/
theorem supersingular_trace_odd_degree {R : Type*} [CommRing R] (π : R) {f : ℕ} (hf : Odd f) :
    π ^ f + (-π) ^ f = 0 := by
  rw [hf.neg_pow]
  ring

/-- For an EVEN residue degree `f = 2k`, `π^f + (-π)^f = 2 * π^f` (nonzero when `2 * π^f ≠ 0`),
witnessing why `f = 2, 4` break supersingular trace cancellation. -/
theorem supersingular_trace_even_degree {R : Type*} [CommRing R] (π : R) {f : ℕ} (hf : Even f) :
    π ^ f + (-π) ^ f = 2 * π ^ f := by
  rw [hf.neg_pow]
  ring

/-- Exact prime-power log-weight identity for an unramified prime `p` in a Galois extension
of degree `d` with `g_p` places of residue degree `f_p` (`g_p * f_p = d`):
  `d * log p = g_p * log (p ^ f_p)`. -/
theorem galois_prime_log_weight (d g_p f_p : ℕ) (p : ℝ)
    (hgf : g_p * f_p = d) :
    (d : ℝ) * Real.log p = (g_p : ℝ) * Real.log (p ^ f_p) := by
  rw [Real.log_pow, ← mul_assoc]
  have hcast : (d : ℝ) = (g_p : ℝ) * (f_p : ℝ) := by exact_mod_cast hgf.symm
  rw [hcast]

/-- Exact prime-power norm-exponent identity: `(p ^ f_p) ^ m = p ^ (m * f_p)`. -/
theorem galois_prime_norm_pow (p : ℝ) (f_p m : ℕ) :
    (p ^ f_p) ^ m = p ^ (m * f_p) := by
  rw [← pow_mul, mul_comm]

end AbelianBSD.EulerFactor
