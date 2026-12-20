import Mathlib

/-!
# Single-Color Wave Interface (`eq:single-color`, Section 4 of `paper.tex`)

Formalizes the exact normalization and prime-power selection identities for
single-color waves `P(t, γ, ζ) = d · 1_{ζ = 1}(ζ) · P₀(t, γ)` on `ℝ × G × Γ`,
where `Γ = Gal(L/ℚ)` is a finite cyclic group of order `d`.
-/

set_option autoImplicit false

namespace AbelianBSD.SingleColor

open scoped BigOperators

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- The single-color weight `w(ζ) = d · 1_{ζ = 1}` on a finite group `Γ` of order `d`. -/
def singleColorWeight (ζ : Γ) : ℝ :=
  if ζ = 1 then (Fintype.card Γ : ℝ) else 0

/-- Averaging the single-color weight against uniform Haar probability measure `(1/d) ∑_ζ`
yields `1` identically, proving `μ(P) = μ₀(P₀)`, `ν(P) = ν₀(P₀)`, and `q(P) = q₀(P₀)`. -/
theorem avg_singleColorWeight :
    ((Fintype.card Γ : ℝ)⁻¹) * ∑ ζ : Γ, singleColorWeight ζ = 1 := by
  have hpos : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Γ)
  unfold singleColorWeight
  simp [hpos]

/-- Reversal invariance: `singleColorWeight (ζ⁻¹) = singleColorWeight ζ`, so reversal
`(x, γ, ζ) ↦ (-x, γ⁻¹, ζ⁻¹)` preserves the single-color subspace. -/
theorem singleColorWeight_inv (ζ : Γ) :
    singleColorWeight ζ⁻¹ = singleColorWeight ζ := by
  unfold singleColorWeight
  simp [inv_eq_one]

/-- Prime-power selection identity: averaging `w(ζ) · w(ζ · g)` over Haar probability
measure on `Γ` equals `d` if `g = 1` (i.e., `f_p ∣ j` when `g = Frob_p^j`) and `0`
otherwise. Since `g_p · f_p = d` for unramified primes in a Galois extension of degree `d`,
this recovers the exact prime-power weights of `ζ_L(s)` and `L(E/L, s)`. -/
theorem avg_singleColorWeight_mul (g : Γ) :
    ((Fintype.card Γ : ℝ)⁻¹) * ∑ ζ : Γ, singleColorWeight ζ * singleColorWeight (ζ * g) =
      if g = 1 then (Fintype.card Γ : ℝ) else 0 := by
  have hpos : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Γ)
  unfold singleColorWeight
  rw [Finset.sum_eq_single (1 : Γ)]
  · by_cases hg : g = 1
    · subst hg
      simp only [mul_one, ↓reduceIte]
      field_simp [hpos]
    · simp [hg]
  · intro ζ _ hζ
    simp [hζ]
  · intro h
    exact absurd (Finset.mem_univ 1) h

end AbelianBSD.SingleColor
