import Mathlib

/-!
# Twisted Phase Group & Hermitian Tensor-Moment Identity (`Theorem 2.2`, Section 2 of `paper.tex`)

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

/-- Algebraic core of the CM `K⁺`-doubling argument (`Theorem 1.3`, Step (6)):
if `c` is a linear involution on a `ℚ`-vector space `V` (`c ∘ c = id`) and `φ` is an
invertible linear map anti-commuting with `c` (`c ∘ φ = -φ ∘ c`), then `φ` restricts to
a linear equivalence between the `+1`-eigenspace (`E(K⁺) ⊗ ℚ`) and `-1`-eigenspace
(`(E(K) ⊗ ℚ)[c = -1]`), and `V` decomposes as their direct sum, so
`finrank ℚ V = 2 * finrank ℚ (ker (c - 1))`. -/
theorem cm_involution_rank_doubling {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (c : V →ₗ[ℚ] V) (hc : c.comp c = LinearMap.id)
    (φ : V ≃ₗ[ℚ] V) (hanti : ∀ v, c (φ v) = -φ (c v)) :
    Module.finrank ℚ V = 2 * Module.finrank ℚ (LinearMap.ker (c - LinearMap.id)) := by
  let Vplus := LinearMap.ker (c - LinearMap.id)
  let Vminus := LinearMap.ker (c + LinearMap.id)
  have hdisj : Disjoint Vplus Vminus := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have h1 : c x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx1)
    have h2 : c x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx2)
    have h2x : (2 : ℚ) • x = 0 := by
      have : x + x = 0 := by
        calc x + x = c x + x := by rw [h1]
          _ = -x + x := by rw [h2]
          _ = 0 := neg_add_cancel x
      simpa [two_smul] using this
    exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
  have hsup : Vplus ⊔ Vminus = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hcc : c (c x) = x := LinearMap.congr_fun hc x
    have hp : ((1 / 2 : ℚ) • (x + c x)) ∈ Vplus := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, hcc,
        add_comm (c x) x, sub_self]
    have hm : ((1 / 2 : ℚ) • (x - c x)) ∈ Vminus := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hcc]
      rw [← smul_add]; simp
    have hsum : (1 / 2 : ℚ) • (x + c x) + (1 / 2 : ℚ) • (x - c x) = x := by
      rw [← smul_add]
      have : (x + c x) + (x - c x) = (2 : ℚ) • x := by
        rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    rw [← hsum]
    exact Submodule.add_mem_sup hp hm
  have hmap : Vplus.map φ.toLinearMap = Vminus := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : c x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
      change c (φ x) + φ x = 0
      rw [hanti x, hx', neg_add_cancel]
    · intro hy
      have hy' : c y = -y := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hy)
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      change φ.symm y ∈ LinearMap.ker (c - LinearMap.id)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      apply φ.injective
      rw [map_sub, map_zero, sub_eq_zero]
      have h1 := hanti (φ.symm y)
      rw [φ.apply_symm_apply, hy'] at h1
      have h2 := congrArg Neg.neg h1
      simpa using h2.symm
  have hdim_eq : Module.finrank ℚ Vminus = Module.finrank ℚ Vplus := by
    rw [← hmap]
    exact LinearEquiv.finrank_map_eq φ Vplus
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq Vplus Vminus
  rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hdim_eq, ← two_mul] at hdim_sum
  exact hdim_sum

end HermitianMoment

end AbelianBSD.TwistedPhase
