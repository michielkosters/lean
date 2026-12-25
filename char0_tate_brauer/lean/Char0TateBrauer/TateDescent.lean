module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Galois Descent and Very-General Specialization for the Characteristic-Zero Tate Conjecture

This module mechanizes the algebraic and Galois-descent cores of Theorem A
(the Tate conjecture for divisors over arbitrary finitely generated fields of
characteristic zero):

1. `intrinsic_of_very_general`: Any intrinsic property implied by `Conclusions True s`
   at a single embedding `s` follows from the existence of a very-general locus
   `GenericOn` (as output by `MumfordTate.Spec.Claim.Theorem.assembled`).
2. `subspace_eq_fixedSubspace_of_torsion_cokernel`: If `W ≤ V^G` in a `ℚ`-vector space
   `V` and every `G`-invariant vector has a nonzero integer multiple in `W` (mirroring
   the torsion cokernel of `Pic(X) → NS(X_{Kbar})^{G_K}`), then `W = V^G`.
3. `baseChange_fixed_iff_mem_span`: For a finite group `G` acting `ℚ`-linearly on `V`
   and any field extension `E / ℚ` (e.g. `E = ℚ_ℓ`), the Reynolds average proves
   `(E ⊗_ℚ V)^G = span_E(1 ⊗ V^G)`.
4. `tate_divisors_descent_core`: Combines (2) and (3) to descend the `G_F`-invariant
   Tate isomorphism `NS(X_{Kbar}) ⊗ ℚ_ℓ ≃ H^2_et(X_{Kbar}, ℚ_ℓ(1))^{G_F}` from a
   finite Galois splitting field `F/K` back to `K`.
-/

@[expose] public section

set_option autoImplicit false

namespace Char0TateBrauer

section VeryGeneralSpecialization

/-- Abstract formulation of `GenericOn` from `MumfordTate.Spec.Claim`:
a family of bad prime ideals `E` in a ring `R` with at least one point outside all `I ∈ E`,
such that every such point induces an embedding `s` satisfying `P s`. -/
def VeryGeneralWitness (R F Emb : Type*) [CommRing R] [CommRing F] (P : Emb → Prop) : Prop :=
  ∃ E : Set (Ideal R),
    (∃ x : R →+* F, ∀ I ∈ E, ¬ I ≤ RingHom.ker x) ∧
    (∀ x : R →+* F, (∀ I ∈ E, ¬ I ≤ RingHom.ker x) → ∃ s : Emb, P s)

/-- Because the Tate conjecture for divisors over `K` is an intrinsic property `Q`
independent of the complex embedding `s : K ↪ ℂ`, a single very-general embedding
suffices to establish `Q` unconditionally over `K`. -/
theorem intrinsic_of_very_general {R F Emb : Type*} [CommRing R] [CommRing F]
    {P : Emb → Prop} {Q : Prop}
    (hgen : VeryGeneralWitness R F Emb P)
    (himp : ∀ s : Emb, P s → Q) : Q := by
  obtain ⟨_, ⟨x, hx⟩, hind⟩ := hgen
  obtain ⟨s, hs⟩ := hind x hx
  exact himp s hs

end VeryGeneralSpecialization

section TorsionCokernel

/-- Fixed-point subspace of a `ℚ`-linear group action. -/
def fixedSubspace {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : G →* (V →ₗ[ℚ] V)) : Submodule ℚ V where
  carrier := {v | ∀ g : G, ρ g v = v}
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  zero_mem' g := map_zero (ρ g)
  smul_mem' c {x} hx g := by rw [map_smul, hx g]

/-- If `W ≤ V^G` is a `ℚ`-subspace and every `G`-invariant vector in `V` has a nonzero
integer multiple lying in `W` (as holds for `NS(X) ⊗ ℚ ⊆ NS(X_{Kbar})^{G_K} ⊗ ℚ`
because both `Br(K)` and `H^1(G_K, Pic^0)` are torsion), then `W = V^G`. -/
theorem subspace_eq_fixedSubspace_of_torsion_cokernel
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]
    (ρ : G →* (V →ₗ[ℚ] V))
    (W : Submodule ℚ V)
    (hle : W ≤ fixedSubspace ρ)
    (htors : ∀ v ∈ fixedSubspace ρ, ∃ m : ℤ, m ≠ 0 ∧ (m : ℚ) • v ∈ W) :
    W = fixedSubspace ρ := by
  apply le_antisymm hle
  intro v hv
  obtain ⟨m, hm, hmv⟩ := htors v hv
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hinv := W.smul_mem ((m : ℚ)⁻¹) hmv
  rwa [smul_smul, inv_mul_cancel₀ hmQ, one_smul] at hinv

end TorsionCokernel

section FiniteGaloisDescent

open scoped TensorProduct BigOperators

variable {G : Type*} [Group G] [Fintype G]
variable {E : Type*} [Field E] [Algebra ℚ E]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Reynolds averaging operator on `V` for a finite group action. -/
noncomputable def reynolds (ρ : G →* (V →ₗ[ℚ] V)) : V →ₗ[ℚ] V :=
  ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, ρ g

/-- Base-changed `E`-linear action of `G` on `E ⊗_ℚ V`. -/
noncomputable def baseChangeAction (ρ : G →* (V →ₗ[ℚ] V)) :
    G →* ((E ⊗[ℚ] V) →ₗ[E] (E ⊗[ℚ] V)) where
  toFun g := (ρ g).baseChange E
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp [LinearMap.baseChange_tmul, map_mul]

/-- The Reynolds average of any vector in `V` is `G`-invariant. -/
theorem reynolds_fixed (ρ : G →* (V →ₗ[ℚ] V)) (v : V) (h : G) :
    ρ h (reynolds ρ v) = reynolds ρ v := by
  simp only [reynolds, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  have hmul : ∀ g : G, ρ h (ρ g v) = ρ (h * g) v := fun g => by
    rw [map_mul]; rfl
  simp_rw [hmul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)

/-- Every vector in the image of `reynolds ρ` lies in `fixedSubspace ρ`. -/
theorem reynolds_mem_fixed (ρ : G →* (V →ₗ[ℚ] V)) (v : V) :
    reynolds ρ v ∈ fixedSubspace ρ :=
  fun h => reynolds_fixed ρ v h

/-- On `E ⊗_ℚ V`, the base-changed Reynolds operator fixes every `G`-invariant vector. -/
theorem baseChange_reynolds_of_fixed (ρ : G →* (V →ₗ[ℚ] V))
    (x : E ⊗[ℚ] V) (hx : ∀ g : G, baseChangeAction (E := E) ρ g x = x) :
    (reynolds ρ).baseChange E x = x := by
  have hcardE : (Fintype.card G : E) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ E)]
    exact (map_ne_zero (algebraMap ℚ E)).mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hlin : (reynolds ρ).baseChange E =
      ((Fintype.card G : E)⁻¹) • ∑ g : G, baseChangeAction (E := E) ρ g := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      simp only [reynolds, LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.sum_apply,
        baseChangeAction, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [TensorProduct.tmul_smul, TensorProduct.tmul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def,
        map_inv₀, map_natCast, smul_eq_mul]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
  rw [hlin, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E, smul_smul,
    inv_mul_cancel₀ hcardE, one_smul]

/-- The image of the base-changed Reynolds operator lies in the `E`-span of
`{1 ⊗ v | v ∈ V^G}`. -/
theorem baseChange_reynolds_mem_span (ρ : G →* (V →ₗ[ℚ] V)) (x : E ⊗[ℚ] V) :
    (reynolds ρ).baseChange E x ∈
      Submodule.span E ((fun v : V => (1 : E) ⊗ₜ[ℚ] v) '' (fixedSubspace ρ : Set V)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [LinearMap.baseChange_tmul]
    have hsmul : c ⊗ₜ[ℚ] reynolds ρ v = c • ((1 : E) ⊗ₜ[ℚ] reynolds ρ v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨reynolds ρ v, reynolds_mem_fixed ρ v, rfl⟩)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- **Finite Galois Descent for Rational Subspaces (`(E ⊗_ℚ V)^G = span_E(V^G)`):**
Every `G`-invariant element of `E ⊗_ℚ V` lies in the `E`-linear span of `1 ⊗ V^G`,
and conversely every element of that span is `G`-invariant. -/
theorem baseChange_fixed_iff_mem_span (ρ : G →* (V →ₗ[ℚ] V)) (x : E ⊗[ℚ] V) :
    (∀ g : G, baseChangeAction (E := E) ρ g x = x) ↔
      x ∈ Submodule.span E ((fun v : V => (1 : E) ⊗ₜ[ℚ] v) '' (fixedSubspace ρ : Set V)) := by
  constructor
  · intro hx
    rw [← baseChange_reynolds_of_fixed ρ x hx]
    exact baseChange_reynolds_mem_span ρ x
  · intro hx g
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨v, hv, rfl⟩
      simp [baseChangeAction, LinearMap.baseChange_tmul, hv g]
    | zero => exact map_zero _
    | add y z _ _ hy hz => rw [map_add, hy, hz]
    | smul c y _ hy => rw [map_smul, hy]

/-- **Core of Theorem A (Galois Descent for the Characteristic-Zero Tate Conjecture):**
Suppose `W ≤ V^G` has torsion cokernel in `V^G` (representing `NS(X) ⊗ ℚ ⊆ NS(X_{Kbar})^{G_K} ⊗ ℚ`).
Then an element of `E ⊗_ℚ V` (representing `H^2_et(X_{Kbar}, ℚ_ℓ(1))^{G_F} = NS(X_{Kbar}) ⊗ ℚ_ℓ`)
is `Gal(F/K)`-invariant if and only if it lies in the `E`-linear span of `W` (`NS(X) ⊗ ℚ_ℓ`). -/
theorem tate_divisors_descent_core (ρ : G →* (V →ₗ[ℚ] V))
    (W : Submodule ℚ V)
    (hle : W ≤ fixedSubspace ρ)
    (htors : ∀ v ∈ fixedSubspace ρ, ∃ m : ℤ, m ≠ 0 ∧ (m : ℚ) • v ∈ W)
    (x : E ⊗[ℚ] V) :
    (∀ g : G, baseChangeAction (E := E) ρ g x = x) ↔
      x ∈ Submodule.span E ((fun v : V => (1 : E) ⊗ₜ[ℚ] v) '' (W : Set V)) := by
  rw [baseChange_fixed_iff_mem_span, subspace_eq_fixedSubspace_of_torsion_cokernel ρ W hle htors]

end FiniteGaloisDescent

end Char0TateBrauer
