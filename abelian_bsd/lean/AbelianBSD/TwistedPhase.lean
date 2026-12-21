import Mathlib

/-!
# Twisted Phase Group & Hermitian Tensor-Moment Identity (`lem:joint-haar`, Section 3 of `paper.tex`)

Formalizes the algebraic core of our upgrade of Chapter 9 of `rh_main.tex`:
1. The twisted phase group `G × Γ` (and for even `d` with CM field `F ⊂ K`, the index-2
   subgroup `G_χ = {(g, ζ) ∈ G × Γ : sgn(g) = χ₂(ζ)}`).
2. Reversal symmetry `(x, γ, ζ) ↦ (-x, γ⁻¹, ζ⁻¹)` on `ℝ × G × Γ`, which automatically
   conjugates `ζ ↦ ζ⁻¹` (matching `χ ↔ χ̄`).
3. The finite-group / discrete Hermitian tensor-moment cancellation identity showing that
   if `σ` is Haar probability on a subgroup `H ≤ G̃` whose `(Re g, ζ)`-marginal matches
   Haar probability `ω_{G̃}`, then every `(m, l)`-moment vanishes:
   `‖∫_{G̃} ζ^m g^{⊗l} d(σ - ω_{G̃})‖² = ∫_{G̃} ξ^m (Re r)^l d(σ - ω_{G̃}) = 0`.
-/

set_option autoImplicit false

namespace AbelianBSD.TwistedPhase

open scoped BigOperators

section Reversal

variable {G Γ : Type*} [Group G] [Group Γ]

/-- Reversal map on `ℝ × G × Γ`: `(x, γ, ζ) ↦ (-x, γ⁻¹, ζ⁻¹)`. -/
def reversal (z : ℝ × G × Γ) : ℝ × G × Γ :=
  (-z.1, z.2.1⁻¹, z.2.2⁻¹)

/-- Reversal is an involution: `reversal (reversal z) = z`. -/
theorem reversal_involutive : Function.Involutive (reversal (G := G) (Γ := Γ)) := by
  intro ⟨x, γ, ζ⟩
  simp [reversal]

/-- Reversal reverses the twisted crossing transport:
if `z' = (x + t, γ * h, ζ * c)`, then `reversal z'` matches translating by `(-t, h⁻¹, c⁻¹)`. -/
theorem reversal_crossing (x t : ℝ) (γ h : G) (ζ c : Γ) :
    reversal (x + t, γ * h, ζ * c) = (-x + (-t), h⁻¹ * γ⁻¹, c⁻¹ * ζ⁻¹) := by
  simp [reversal, add_comm, mul_inv_rev]

end Reversal

section IndexTwoCM

/-- For an even-order cyclic group `Γ` with a quadratic character `χ₂ : Γ →* ℤˣ` and
a sign homomorphism `sgn : G →* ℤˣ` (modeling `Pin(2) → Pin(2)/𝕋 ≅ {±1}`),
the index-2 CM twisted phase subgroup `G_χ = {(g, ζ) ∈ G × Γ : sgn g = χ₂ ζ}`. -/
def cmSubgroup {G Γ : Type*} [Group G] [Group Γ]
    (sgn : G →* ℤˣ) (χ₂ : Γ →* ℤˣ) : Subgroup (G × Γ) where
  carrier := {p | sgn p.1 = χ₂ p.2}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change sgn (a.1 * b.1) = χ₂ (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  inv_mem' := by
    intro a ha
    change sgn a.1⁻¹ = χ₂ a.2⁻¹
    rw [map_inv, map_inv, ha]

/-- Reversal preserves the index-2 CM subgroup `G_χ`: if `(γ, ζ) ∈ G_χ`, then `(γ⁻¹, ζ⁻¹) ∈ G_χ`. -/
theorem cmSubgroup_inv_mem {G Γ : Type*} [Group G] [Group Γ]
    (sgn : G →* ℤˣ) (χ₂ : Γ →* ℤˣ) {γ : G} {ζ : Γ}
    (h : (γ, ζ) ∈ cmSubgroup sgn χ₂) :
    (γ⁻¹, ζ⁻¹) ∈ cmSubgroup sgn χ₂ :=
  (cmSubgroup sgn χ₂).inv_mem h

/-- If `sgn` is surjective (as for `Pin(2) → {±1}`) and `χ₂` is surjective (as for even `d`
with `F ⊂ K`), then every `ζ ∈ Γ` has a lift `(g, ζ) ∈ G_χ` — so the `ζ`-marginal of Haar
measure on `G_χ` remains uniform on `Γ`. -/
theorem cmSubgroup_proj_surjective {G Γ : Type*} [Group G] [Group Γ]
    (sgn : G →* ℤˣ) (χ₂ : Γ →* ℤˣ) (hsgn : Function.Surjective sgn) :
    ∀ ζ : Γ, ∃ g : G, (g, ζ) ∈ cmSubgroup sgn χ₂ := by
  intro ζ
  obtain ⟨g, hg⟩ := hsgn (χ₂ ζ)
  exact ⟨g, hg⟩

end IndexTwoCM

section HermitianMoment

/-- Algebraic core of the Hermitian tensor-moment identity (`lem:joint-haar`):
For any inner product space `E` over `ℂ` and any two measures / finite linear combinations
`μ, ν` with `S(μ, ν) = ‖∫ v dμ - ∫ v dν‖² = ⟨∫ v dμ, ∫ v dμ⟩ - 2 Re ⟨∫ v dμ, ∫ v dν⟩ + ⟨∫ v dν, ∫ v dν⟩`,
if the cross-term equals the `ν`-self-term (by Haar invariance on `H ≤ G̃`) and the `μ`-self-term
equals the `ν`-self-term (by equality of the `(Re r, ξ)`-marginal), then `∫ v dμ = ∫ v dν`. -/
theorem eq_of_hermitian_moment_collapse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E)
    (hcross : @inner ℂ E _ u v = @inner ℂ E _ v v)
    (hself : @inner ℂ E _ u u = @inner ℂ E _ v v) :
    u = v := by
  rw [← sub_eq_zero]
  have h0 : @inner ℂ E _ (u - v) (u - v) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have hvu : @inner ℂ E _ v u = @inner ℂ E _ v v := by
      rw [← inner_conj_symm, hcross, inner_self_conj]
    rw [hself, hcross, hvu]
    ring
  exact inner_self_eq_zero.mp h0

/-- Conjugated Hermitian Lagrange identity (`Proposition 5.2(4)`, CM `𝒪`-independence):
for any `α, x : ι → ℂ`,
`2 * ‖∑ i, α i * x i‖² + ∑ i, ∑ j, ‖conj(α j) * x i - conj(α i) * x j‖² = 2 * (∑ i, ‖α i‖²) * (∑ i, ‖x i‖²)`.
Note the conjugation on `α` in the defect terms `conj(α j) * x i - conj(α i) * x j`
(essential when `α i ∈ 𝒪 \ ℤ`). -/
theorem hermitian_lagrange_identity {ι : Type*} [Fintype ι] (α x : ι → ℂ) :
    2 * Complex.normSq (∑ i, α i * x i) +
      ∑ i, ∑ j, Complex.normSq (starRingEnd ℂ (α j) * x i - starRingEnd ℂ (α i) * x j) =
    2 * (∑ i, Complex.normSq (α i)) * (∑ i, Complex.normSq (x i)) := by
  have hcast : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := fun z =>
    (Complex.mul_conj z).symm
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hcast, map_sum, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hswapA :
      ∑ x_1 : ι, ∑ x_2 : ι, starRingEnd ℂ (α x_1) * x x_2 * (α x_1 * starRingEnd ℂ (x x_2)) =
      ∑ x_1 : ι, ∑ x_2 : ι, starRingEnd ℂ (α x_2) * x x_1 * (α x_2 * starRingEnd ℂ (x x_1)) :=
    Finset.sum_comm
  have hswapB :
      ∑ x_1 : ι, ∑ x_2 : ι, starRingEnd ℂ (α x_2) * x x_1 * (α x_1 * starRingEnd ℂ (x x_2)) =
      ∑ x_1 : ι, ∑ x_2 : ι, starRingEnd ℂ (α x_1) * x x_2 * (α x_2 * starRingEnd ℂ (x x_1)) :=
    Finset.sum_comm
  rw [hswapA, hswapB]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; ext i; congr 1; ext j; ring

/-- CM invariance criterion for `e_m = dim V^{G_χ}` (`Proof of Theorem 1.1`):
if `χ : Γ →* ℂˣ` is injective on a finite group `Γ` of even order `2 * k` and `χ`
is trivial on a subgroup `H ≤ Γ` of order `k`, then `k = 1` (so `|Γ| = 2`), and for
even `m`, `(-1 : ℤ) ^ (m / 2) * (-1) = 1 ↔ m % 4 = 2`. -/
theorem cm_invariance_forces_d_eq_two {Γ : Type*} [Group Γ] [Fintype Γ]
    (χ : Γ →* ℂˣ) (hχ : Function.Injective χ) (H : Subgroup Γ) [Fintype H]
    (hcard : Fintype.card H = Fintype.card Γ / 2)
    (heven : Even (Fintype.card Γ))
    (htriv : ∀ h ∈ H, χ h = 1) :
    Fintype.card Γ = 2 := by
  have hH1 : Fintype.card H = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun x => ?_⟩
    apply Subtype.ext
    apply hχ
    rw [htriv x.1 x.2]
    simp
  obtain ⟨k, hk⟩ := heven
  omega

theorem cm_weight_zero_sign_iff (m : ℕ) (hm : Even m) :
    ((-1 : ℤ) ^ (m / 2) * (-1) = 1) ↔ m % 4 = 2 := by
  obtain ⟨k, rfl⟩ := hm
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hpow : (-1 : ℤ) ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow]
    omega
  · have hpow : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow]
    omega

end HermitianMoment

end AbelianBSD.TwistedPhase
