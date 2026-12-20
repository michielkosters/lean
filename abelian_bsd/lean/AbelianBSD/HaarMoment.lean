import Mathlib

/-!
# Hilbert-Space & Finite-Group Haar Tensor-Moment Collapse (Theorem `thm:joint-haar`)

Formalizes the algebraic and finite-group Haar tensor-moment collapse identity used in
Theorem `thm:joint-haar` (Section 3 of `paper.tex`):
1. Abstract Hilbert-space marginal-difference reduction (`inner_sub_eq_marginal_diff` and
   `moment_eq_of_marginal_eq`).
2. Complete finite-group Haar tensor-moment theorem (`subgroupAvg_eq_groupAvg_of_marginal_eq`):
   for any finite subgroup `H ≤ G` and any map `Φ : G → E` into a complex Hilbert space `E`
   with right-invariant kernel `⟨Φ g, Φ k⟩ = φ (g * k⁻¹)`, equality of the scalar marginal
   `subgroupAvg H φ = groupAvg φ` implies `subgroupAvg H Φ = groupAvg Φ`.
-/

set_option autoImplicit false

namespace AbelianBSD.HaarMoment

open MeasureTheory
open scoped RealInnerProductSpace

section AlgebraicReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- If the four double integrals in `⟨u - v, u - v⟩` satisfy:
- `⟨u, u⟩ = I_σ` (from right-invariance of `σ` on `H`),
- `⟨u, v⟩ = I_ω` (from right-invariance of `ω` on `G̃` and `H ⊆ G̃`),
- `⟨v, v⟩ = I_ω` (from right-invariance of `ω` on `G̃`),
then `⟨u - v, u - v⟩ = I_σ - I_ω`. -/
theorem inner_sub_eq_marginal_diff
    (u v : E) (I_σ I_ω : ℂ)
    (huu : @inner ℂ E _ u u = I_σ)
    (huv : @inner ℂ E _ u v = I_ω)
    (hvv : @inner ℂ E _ v v = I_ω) :
    @inner ℂ E _ (u - v) (u - v) = I_σ - I_ω := by
  have hvu : @inner ℂ E _ v u = I_ω := by
    rw [← inner_conj_symm, huv, ← hvv, inner_self_conj]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, huu, huv, hvu, hvv]
  ring

/-- Consequently, equality of the scalar marginal `I_σ = I_ω` forces `u = v`
(i.e. `∫ Φ dσ = ∫ Φ dω`). -/
theorem moment_eq_of_marginal_eq
    (u v : E) (I_σ I_ω : ℂ)
    (huu : @inner ℂ E _ u u = I_σ)
    (huv : @inner ℂ E _ u v = I_ω)
    (hvv : @inner ℂ E _ v v = I_ω)
    (hmarg : I_σ = I_ω) :
    u = v := by
  have h0 : @inner ℂ E _ (u - v) (u - v) = 0 := by
    rw [inner_sub_eq_marginal_diff u v I_σ I_ω huu huv hvv, hmarg, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

end AlgebraicReduction

section FiniteGroupHaar

open scoped BigOperators

variable {G : Type*} [Group G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Uniform Haar average of a function `f : G → M` over a finite subgroup `H ≤ G`. -/
noncomputable def subgroupAvg (H : Subgroup G) [Fintype H] {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (f : G → M) : M :=
  ((Fintype.card H : ℂ)⁻¹) • ∑ h : H, f (h : G)

/-- Uniform Haar average of a function `f : G → M` over the full finite group `G`. -/
noncomputable def groupAvg [Fintype G] {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (f : G → M) : M :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, f g

/-- Right-invariance of `subgroupAvg H` under multiplication by any `k ∈ H`. -/
theorem subgroupAvg_mul_right (H : Subgroup G) [Fintype H] {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (f : G → M) (k : H) :
    subgroupAvg H (fun g => f (g * (k : G))) = subgroupAvg H f := by
  unfold subgroupAvg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun h => ?_
  rfl

/-- Right-invariance of `groupAvg` under ANY `k : G`. -/
theorem groupAvg_mul_right [Fintype G] {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (f : G → M) (k : G) :
    groupAvg (fun g => f (g * k)) = groupAvg f := by
  unfold groupAvg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
  rfl

/-- Exact inner-product reduction for Haar averages on `H ≤ G`:
If `⟨Φ g, Φ k⟩ = φ (g * k⁻¹)` for all `g, k : G`, then `⟨avg_H Φ, avg_H Φ⟩ = avg_H φ`. -/
theorem inner_subgroupAvg_subgroupAvg
    (H : Subgroup G) [Fintype H]
    (Φ : G → E) (φ : G → ℂ)
    (hker : ∀ g k : G, @inner ℂ E _ (Φ g) (Φ k) = φ (g * k⁻¹)) :
    @inner ℂ E _ (subgroupAvg H Φ) (subgroupAvg H Φ) = subgroupAvg H φ := by
  have hHne : (Fintype.card H : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := H)
  unfold subgroupAvg
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, hker]
  have hshift : ∀ k : H, ∑ h : H, φ ((h : G) * (k : G)⁻¹) = ∑ h : H, φ (h : G) := by
    intro k
    refine Fintype.sum_equiv (Equiv.mulRight k⁻¹) _ _ fun h => ?_
    rfl
  rw [Finset.sum_comm]
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hconj : starRingEnd ℂ ((Fintype.card H : ℂ)⁻¹) = (Fintype.card H : ℂ)⁻¹ := by
    simp
  rw [hconj, smul_eq_mul]
  field_simp [hHne]

/-- Exact inner-product reduction on the full group `G`: `⟨avg_G Φ, avg_G Φ⟩ = avg_G φ`. -/
theorem inner_groupAvg_groupAvg [Fintype G]
    (Φ : G → E) (φ : G → ℂ)
    (hker : ∀ g k : G, @inner ℂ E _ (Φ g) (Φ k) = φ (g * k⁻¹)) :
    @inner ℂ E _ (groupAvg Φ) (groupAvg Φ) = groupAvg φ := by
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := G)
  unfold groupAvg
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, hker]
  have hshift : ∀ k : G, ∑ g : G, φ (g * k⁻¹) = ∑ g : G, φ g := by
    intro k
    refine Fintype.sum_equiv (Equiv.mulRight k⁻¹) _ _ fun g => ?_
    rfl
  rw [Finset.sum_comm]
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hconj : starRingEnd ℂ ((Fintype.card G : ℂ)⁻¹) = (Fintype.card G : ℂ)⁻¹ := by
    simp
  rw [hconj, smul_eq_mul]
  field_simp [hGne]

/-- Exact cross inner-product reduction: `⟨avg_H Φ, avg_G Φ⟩ = avg_G φ`. -/
theorem inner_subgroupAvg_groupAvg [Fintype G]
    (H : Subgroup G) [Fintype H]
    (Φ : G → E) (φ : G → ℂ)
    (hker : ∀ g k : G, @inner ℂ E _ (Φ g) (Φ k) = φ (g * k⁻¹)) :
    @inner ℂ E _ (subgroupAvg H Φ) (groupAvg Φ) = groupAvg φ := by
  have hHne : (Fintype.card H : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := H)
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := G)
  unfold subgroupAvg groupAvg
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, hker]
  have hshift : ∀ h : H, ∑ k : G, φ ((h : G) * k⁻¹) = ∑ k : G, φ k := by
    intro h
    let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft (h : G))
    refine Fintype.sum_equiv e _ _ fun k => ?_
    rfl
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hconj : starRingEnd ℂ ((Fintype.card H : ℂ)⁻¹) = (Fintype.card H : ℂ)⁻¹ := by
    simp
  rw [hconj, smul_eq_mul]
  field_simp [hHne, hGne]

/-- Complete discrete Haar tensor-moment theorem: if `avg_H φ = avg_G φ`, then `avg_H Φ = avg_G Φ`. -/
theorem subgroupAvg_eq_groupAvg_of_marginal_eq [Fintype G]
    (H : Subgroup G) [Fintype H]
    (Φ : G → E) (φ : G → ℂ)
    (hker : ∀ g k : G, @inner ℂ E _ (Φ g) (Φ k) = φ (g * k⁻¹))
    (hmarg : subgroupAvg H φ = groupAvg φ) :
    subgroupAvg H Φ = groupAvg Φ :=
  moment_eq_of_marginal_eq
    (subgroupAvg H Φ) (groupAvg Φ)
    (subgroupAvg H φ) (groupAvg φ)
    (inner_subgroupAvg_subgroupAvg H Φ φ hker)
    (inner_subgroupAvg_groupAvg H Φ φ hker)
    (inner_groupAvg_groupAvg Φ φ hker)
    hmarg

end FiniteGroupHaar

end AbelianBSD.HaarMoment
