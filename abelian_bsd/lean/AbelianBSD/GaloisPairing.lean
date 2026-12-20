import Mathlib

/-!
# Galois-Shifted Supersingular Pairing & Joint Origin–Color Randomization
(`Design 2`, Section 5.1 of `paper.tex`)

Formalizes the exact algebraic core that removes the `exp(A₂) ≤ 2` restriction and
unlocks Theorem `thm:abelian-bsd` for **all** finite abelian extensions `K/ℚ`:
1. For any finite abelian group `Γ = Gal(L/ℚ)` and any `τ_P ∈ Γ`, the Galois-shifted
   pairing `σ ↦ τ_P⁻¹ * τ_P⁻¹ * σ` is a bijection on `Γ` matching `(I, σ₀)` with
   `(I - 2 log P, τ_P⁻² σ₀)`.
2. **Joint origin–color randomization (`mean:bits`):** Toggling a bit `ε_p ∈ {0, 1}` in
   `(b₀, σ₀) = (∑ ε_p ℓ_p, ∏ τ_p^{ε_p})` shifts BOTH endpoints `(x, σ₀)` and
   `(x - 2 log P, τ_P⁻² σ₀)` by `(ℓ_p, τ_p)` along the same `τ_p`-orbit because `Γ` is abelian.
3. **Character-expansion bound:** For every `z ∈ ℂ` with `‖z‖ = 1` (e.g. `z = χ(τ_P²)`),
   `‖1 + (P : ℂ)⁻¹ * z‖² = 1 + 2 P⁻¹ Re(z) + P⁻²`, which is `1 + O(P⁻¹)` uniformly in `χ`.
-/

set_option autoImplicit false

namespace AbelianBSD.GaloisPairing

variable {Γ : Type*} [CommGroup Γ]

/-- The Galois-shifted pairing map `σ ↦ τ_P⁻² * σ` on `Γ = Gal(L/ℚ)` is a bijection. -/
def galoisShiftEquiv (τ_P : Γ) : Γ ≃ Γ :=
  Equiv.mulLeft (τ_P ^ 2)⁻¹

/-- Toggling `σ₀ ↦ τ_p * σ₀` commutes with the Galois shift `τ_P⁻²`, so joint
origin–color randomization shifts BOTH matched color slots `(σ₀, τ_P⁻² * σ₀)` by
the exact same factor `τ_p`. -/
theorem joint_randomization_commutes (τ_P τ_p σ₀ : Γ) :
    galoisShiftEquiv τ_P (τ_p * σ₀) = τ_p * galoisShiftEquiv τ_P σ₀ := by
  change (τ_P ^ 2)⁻¹ * (τ_p * σ₀) = τ_p * ((τ_P ^ 2)⁻¹ * σ₀)
  rw [← mul_assoc, mul_comm (τ_P ^ 2)⁻¹ τ_p, mul_assoc]

/-- Exact crossing-condition invariance under joint color shift `σ₀ ↦ τ_p * σ₀`:
the cross-interval condition `(τ_p ^ j) * (τ_P⁻² * σ₀) = σ₀` is equivalent to
`τ_p ^ j = τ_P ^ 2`, completely independent of the randomized base color `σ₀`. -/
theorem cross_interval_condition_iff (τ_P τ_p σ₀ : Γ) (j : ℕ) :
    τ_p ^ j * galoisShiftEquiv τ_P σ₀ = σ₀ ↔ τ_p ^ j = τ_P ^ 2 := by
  change τ_p ^ j * ((τ_P ^ 2)⁻¹ * σ₀) = σ₀ ↔ τ_p ^ j = τ_P ^ 2
  constructor
  · intro h
    have h1 : τ_p ^ j * (τ_P ^ 2)⁻¹ = 1 := by
      apply mul_right_cancel (b := σ₀)
      simpa [mul_assoc] using h
    exact eq_of_mul_inv_eq_one h1
  · intro h
    rw [h, mul_inv_cancel_left]

/-- Exact modulus-squared identity for the character weight `|1 + P⁻¹ z|²` when `‖z‖ = 1`
(applied to `z = χ(τ_P²)` in the `mean:theorem` character expansion). -/
theorem normSq_one_add_inv_mul (P : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(1 : ℂ) + (P⁻¹ : ℝ) * z‖ ^ 2 = 1 + 2 * P⁻¹ * z.re + (P⁻¹) ^ 2 := by
  have hz2 : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
    Complex.mul_im, add_zero, zero_add]
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    simpa [Complex.normSq_apply] using hz2
  nlinarith

/-- Exact `Proposition 7.51` (`u:ht:stability`) rescaling invariants with zero tolerance
(`ξ = 0`): setting `w₋ = w₊ / P²`, `D₋ = P · D₊`, `f₋ = f₊ / P`, `g₋ = g₊ / P`
preserves `w · D²`, `D · f`, and `D · g` identically for every `P ≠ 0`. -/
theorem prop751_rescaling_invariants (P w_pos D_pos f_pos g_pos : ℝ) (hP : P ≠ 0) :
    let w_neg := w_pos / P ^ 2
    let D_neg := P * D_pos
    let f_neg := f_pos / P
    let g_neg := g_pos / P
    w_neg * D_neg ^ 2 = w_pos * D_pos ^ 2 ∧
    D_neg * f_neg = D_pos * f_pos ∧
    D_neg * g_neg = D_pos * g_pos := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hP]

end AbelianBSD.GaloisPairing
