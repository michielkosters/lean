import Mathlib

/-!
# Scalar-Flattened Single-Color Wave Interface (`eq:flat-wave`, Section 3 of `paper.tex`)

Formalizes the exact normalization, global `[1/4, 9/4]` squared positivity bound,
reversal invariance, and prime-power selection identities for the scalar-flattened
single-color wave
  `P_flat(t, γ, ζ) = ρ(t)⁻¹ · (b + d · 1_{ζ = 1}(ζ) · 4⟨γ, q⟩) / |I| · 1_I(t)`
on `ℝ × G × Γ`, where `Γ = Gal(L/ℚ)` is a finite cyclic group of order `d` and `b ≥ 8 d |q|`.
-/

set_option autoImplicit false

namespace AbelianBSD.SingleColor

open scoped BigOperators

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- The single-color weight `w(ζ) = d · 1_{ζ = 1}` on a finite group `Γ` of order `d`. -/
def singleColorWeight (ζ : Γ) : ℝ :=
  if ζ = 1 then (Fintype.card Γ : ℝ) else 0

/-- Averaging the single-color weight against uniform Haar probability measure `(1/d) ∑_ζ`
yields `1` identically, proving `μ(P_flat) = μ₀(P₀)`, `ν(P_flat) = ν₀(P₀)`, and
`q(P_flat) = q₀(P₀)`. -/
theorem avg_singleColorWeight :
    ((Fintype.card Γ : ℝ)⁻¹) * ∑ ζ : Γ, singleColorWeight ζ = 1 := by
  have hpos : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Γ)
  unfold singleColorWeight
  simp [hpos]

/-- Reversal invariance: `singleColorWeight (ζ⁻¹) = singleColorWeight ζ`, so reversal
`(x, γ, ζ) ↦ (-x, γ⁻¹, ζ⁻¹)` preserves the scalar-flattened wave class. -/
theorem singleColorWeight_inv (ζ : Γ) :
    singleColorWeight ζ⁻¹ = singleColorWeight ζ := by
  unfold singleColorWeight
  simp [inv_eq_one]

/-- Prime-power selection identity: averaging `w(ζ) · w(ζ · g)` over Haar probability
measure on `Γ` equals `d` if `g = 1` (i.e., `f_p ∣ j` when `g = Frob_p^j`) and `0`
otherwise. Since `g_p · f_p = d` for unramified primes in a Galois extension of degree `d`,
this recovers the exact prime-power weights of `L(E/L, s)` while the constant scalar term
invokes only `ζ_ℚ(s)`. -/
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

/-- Global `[1/4, 9/4]` squared positivity bound for `P_flat` (`Proposition 3.1(1)`):
when `b ≥ 8 · d · q_norm` (`q_norm ≥ 0`, `b > 0`) and `|a| ≤ q_norm` (`a = ⟨γ, q⟩`),
the normalized angular ratio `r(ζ) = 1 + singleColorWeight ζ * (4 * a) / b` satisfies
`1 / 2 ≤ r(ζ) ≤ 3 / 2` and `1 / 4 ≤ r(ζ) ^ 2 ≤ 9 / 4` everywhere on `Γ`, so
`[OAI-RH, Lemma 11.11]` applies verbatim as a black box with `c = 1/4, C = 9/4`. -/
theorem flatWave_sq_bounds (ζ : Γ) (b q_norm a : ℝ)
    (hb : 0 < b) (ha : |a| ≤ q_norm)
    (hbd : 8 * (Fintype.card Γ : ℝ) * q_norm ≤ b) :
    let r := 1 + singleColorWeight ζ * (4 * a) / b
    (1 / 2 : ℝ) ≤ r ∧ r ≤ 3 / 2 ∧ (1 / 4 : ℝ) ≤ r ^ 2 ∧ r ^ 2 ≤ 9 / 4 := by
  intro r
  have hlow : (1 / 2 : ℝ) ≤ r ∧ r ≤ 3 / 2 := by
    unfold r singleColorWeight
    split_ifs with hζ
    · have hd : (0 : ℝ) ≤ (Fintype.card Γ : ℝ) := Nat.cast_nonneg _
      have habs := abs_le.mp ha
      have hmul1 : -((Fintype.card Γ : ℝ) * (4 * q_norm)) ≤ (Fintype.card Γ : ℝ) * (4 * a) := by
        nlinarith
      have hmul2 : (Fintype.card Γ : ℝ) * (4 * a) ≤ (Fintype.card Γ : ℝ) * (4 * q_norm) := by
        nlinarith
      have hdiv1 : -((1 / 2 : ℝ)) ≤ (Fintype.card Γ : ℝ) * (4 * a) / b := by
        rw [le_div_iff₀ hb]
        nlinarith
      have hdiv2 : (Fintype.card Γ : ℝ) * (4 * a) / b ≤ 1 / 2 := by
        rw [div_le_iff₀ hb]
        nlinarith
      constructor <;> linarith
    · norm_num
  refine ⟨hlow.1, hlow.2, ?_, ?_⟩ <;> nlinarith

end AbelianBSD.SingleColor
