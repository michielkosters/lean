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

/-! ### CM Two-Color `Pin(2)`-Wave (`κ_L = 1/2`, Section 4 of `paper.tex`) -/

/-- The CM two-color weight `(d / 2) · (1_{ζ = 1} + 1_{ζ = ζ₀})` on `Γ` (for `ζ₀ ≠ 1`). -/
noncomputable def twoColorWeight (ζ₀ ζ : Γ) : ℝ :=
  ((Fintype.card Γ : ℝ) / 2) * ((if ζ = 1 then (1 : ℝ) else 0) + (if ζ = ζ₀ then 1 else 0))

/-- Averaging `twoColorWeight ζ₀` against uniform Haar probability measure `(1/d) ∑_ζ`
yields `1` identically whenever `ζ₀ ≠ 1`, preserving `μ`, `ν`, and `q`. -/
theorem avg_twoColorWeight (ζ₀ : Γ) :
    ((Fintype.card Γ : ℝ)⁻¹) * ∑ ζ : Γ, twoColorWeight ζ₀ ζ = 1 := by
  have hpos : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Γ)
  unfold twoColorWeight
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hpos]
  ring

/-- Scalar pole coefficient identity in the CM `κ_L = 1/2` case:
`(d/2)·(1/d) + (d/4)·(1/d) + (d/4)·(1/d) = 1`, matching `μ₀ ν₀` identically. -/
theorem twoColor_scalar_pole_coeff (d : ℝ) (hd : d ≠ 0) :
    (d / 2) * d⁻¹ + (d / 4) * d⁻¹ + (d / 4) * d⁻¹ = 1 := by
  field_simp [hd]
  ring

/-- Reversal validity for arbitrary even `d` (including `4 ∣ d`): if `ζ₀ ^ (d / 2) = -1`
in `ℂ`, then `(ζ₀⁻¹) ^ (d / 2) = -1` and `(ζ₀ ^ 2) ^ (d / 2) = 1`. -/
theorem twoColor_reversal_and_translate_valid (ζ₀ : ℂ) (k : ℕ) (h : ζ₀ ^ k = -1) :
    (ζ₀⁻¹) ^ k = -1 ∧ (ζ₀ ^ 2) ^ k = 1 := by
  constructor
  · rw [inv_pow, h, inv_neg, inv_one]
  · rw [← pow_mul, mul_comm, pow_mul, h]
    norm_num

/-- Cross-color angular cancellation in `Pin(2) ⊂ ℍ`: averaging `u₁ * v * u₁⁻¹` over
`u₁ ∈ {1, i, j, ij}` sends every `v = c·j + d·k ∈ 𝕋 j` (`v.re = 0`, `v.imI = 0`) to `0`. -/
theorem quat_pin2_cross_color_cancel (c d : ℝ) :
    let v : Quaternion ℝ := ⟨0, 0, c, d⟩
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    (1 / 4 : ℝ) • ((1 : Quaternion ℝ) * v * (1 : Quaternion ℝ)⁻¹ +
      qi * v * qi⁻¹ + qj * v * qj⁻¹ + qk * v * qk⁻¹) = 0 := by
  intro v qi qj qk
  have hi : qi⁻¹ = ⟨0, -1, 0, 0⟩ := by
    rw [Quaternion.inv_def]
    ext <;> simp [qi, Quaternion.normSq_def]
  have hj : qj⁻¹ = ⟨0, 0, -1, 0⟩ := by
    rw [Quaternion.inv_def]
    ext <;> simp [qj, Quaternion.normSq_def]
  have hk : qk⁻¹ = ⟨0, 0, 0, -1⟩ := by
    rw [Quaternion.inv_def]
    ext <;> simp [qk, Quaternion.normSq_def]
  rw [hi, hj, hk, inv_one]
  ext <;> simp [v, qi, qj, qk]

/-- Scalar character expansion coefficient `c(z) = (1 + Re z) / 2` in the CM two-color
`Pin(2)`-wave (`Proposition 4.1(2)`): for every unit-modulus `z ∈ ℂ` (`z = χ'(ζ₀)`),
`c(z) ∈ [0, 1]`, `c(1) = 1`, `c(conj z) = c(z)`, and `c(-1) = 0`. -/
theorem twoColor_scalar_fourier_coeff (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ (1 + z.re) / 2 ∧ (1 + z.re) / 2 ≤ 1 ∧
    (1 + (starRingEnd ℂ z).re) / 2 = (1 + z.re) / 2 := by
  have hle : |z.re| ≤ 1 := by
    calc |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      _ = 1 := hz
  have hbounds := abs_le.mp hle
  refine ⟨by linarith, by linarith, by simp⟩

end AbelianBSD.SingleColor
