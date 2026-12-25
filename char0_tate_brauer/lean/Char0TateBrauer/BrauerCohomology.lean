module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Tactic.Abel

/-!
# Brauer Cohomology, Free-NS Inflation Injectivity, and Finite `d_2` Decidability Core

This module mechanizes the Galois-cohomological cores of Theorems B and C under
the sharp hypothesis `H^1_et(X_{Kbar}, ℚ/ℤ) = 0` (equivalently `q(X) = 0` and
`NS(X_{Kbar})_tors = 0`, so `Pic(X_{Kbar}) = NS(X_{Kbar}) ≅ ℤ^ρ` is free of finite rank):

1. `hom_compact_to_discrete_torsionFree_eq_zero`: Every continuous group homomorphism
   from a compact (in particular profinite) group `N = G_L` to a discrete torsion-free
   abelian group `M` (such as `NS(X_{Kbar}) ≅ ℤ^ρ`) is identically zero!
   (Contrast with Enriques surfaces where `NS_tors = ℤ/2` gives infinite `H^1(K, ℤ/2)`!)
2. `inflation_injective_of_trivial_hom`: Explicit cocycle-level proof of the
   inflation-restriction theorem: for a surjective homomorphism `π : G_K →* G` with
   kernel `N = G_L` acting trivially on `M`, if `Hom_cont(N, M) = 0`, then a 2-cocycle
   `c : G × G → M` inflated along `π` is a continuous `G_K`-coboundary **if and only if**
   `c` is a finite-group `G`-coboundary!
   Consequently `d_2(α) = 0 ∈ H^2(G_K, NS)` is **decided** by checking whether the
   explicit Morita-bimodule 2-cocycle `[L_{σ,τ}]` is a `Gal(L/K)`-coboundary.
3. `finite_ses_bound`: Exact cardinality and exponent propagation across a short exact
   sequence `0 → A → B → C → 0` of abelian groups (applied to
   `0 → Br_1(X)/Br_0(X) → Br(X)/Br_0(X) → Br(X)/Br_1(X) → 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace Char0TateBrauer

section CompactToFree

/-- **Vanishing of `H^1(G_L, NS(X_{Kbar}))` for Torsion-Free `NS`:**
Let `N` be a compact topological group (e.g. the profinite group `G_L = Gal(Kbar/L)`)
and `M` a discrete torsion-free abelian group (e.g. `NS(X_{Kbar}) ≅ ℤ^ρ`).
Then every continuous homomorphism `f : N → M` is identically zero! -/
theorem hom_compact_to_discrete_torsionFree_eq_zero
    {N M : Type*} [Group N] [TopologicalSpace N] [CompactSpace N]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    (htf : ∀ (k : ℕ) (m : M), 0 < k → k • m = 0 → m = 0)
    (f : N → M) (hcont : Continuous f)
    (hmul : ∀ x y : N, f (x * y) = f x + f y) :
    ∀ x : N, f x = 0 := by
  have hfin : (Set.range f).Finite :=
    (isCompact_range hcont).finite_of_discrete
  have hpow : ∀ (x : N) (k : ℕ), f (x ^ k) = k • f x := by
    intro x k
    induction k with
    | zero =>
      have h1 : f 1 = 0 := by
        have h := hmul 1 1
        rw [one_mul] at h
        have hsub : f 1 - f 1 = (f 1 + f 1) - f 1 := congrArg (· - f 1) h
        simpa using hsub.symm
      simpa using h1
    | succ k ih =>
      rw [pow_succ, hmul, ih, succ_nsmul]
  intro x
  have hnotinj : ¬ Function.Injective (fun k : ℕ => f (x ^ k)) := by
    intro hinj
    have hsub : Set.range (fun k : ℕ => f (x ^ k)) ⊆ Set.range f := by
      rintro _ ⟨k, rfl⟩; exact ⟨x ^ k, rfl⟩
    exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, heq, hne⟩ := hnotinj
  wlog hij : i < j generalizing i j
  · exact this j i heq.symm hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  have hsub_zero : (j - i) • f x = 0 := by
    have h1 : i • f x = j • f x := by rwa [hpow x i, hpow x j] at heq
    have h2 : (j - i) • f x + i • f x = j • f x := by
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hij)]
    rw [← h1] at h2
    have h3 : ((j - i) • f x + i • f x) - i • f x = i • f x - i • f x :=
      congrArg (· - i • f x) h2
    simpa using h3
  exact htf (j - i) (f x) (Nat.sub_pos_of_lt hij) hsub_zero

/-- Specialization to `Fin ρ → ℤ` (a free finite-rank Néron–Severi lattice `NS(X_{Kbar}) ≅ ℤ^ρ`). -/
theorem hom_compact_to_free_int_eq_zero
    {N : Type*} [Group N] [TopologicalSpace N] [CompactSpace N]
    {ρ : ℕ} (f : N → (Fin ρ → ℤ))
    (hcont : Continuous f)
    (hmul : ∀ x y : N, f (x * y) = f x + f y) :
    ∀ x : N, f x = 0 := by
  refine hom_compact_to_discrete_torsionFree_eq_zero ?_ f hcont hmul
  intro k m hk hkm
  ext i
  have hi := congrFun hkm i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))

end CompactToFree

section InflationInjectivity

variable {GK G M : Type*} [Group GK] [Group G] [AddCommGroup M]

/-- Explicit 2-coboundary predicate for a group `H` acting additively on `M`. -/
def IsCoboundary {H : Type*} [Group H] [DistribMulAction H M] (c : H → H → M) : Prop :=
  ∃ b : H → M, ∀ σ τ : H, c σ τ = σ • b τ - b (σ * τ) + b σ

/-- Continuous 2-coboundary predicate for a group `GK` acting on `M` via `π : GK →* G`. -/
def IsContCoboundaryVia [TopologicalSpace GK] [TopologicalSpace M]
    [DistribMulAction G M] (π : GK →* G) (c : GK → GK → M) : Prop :=
  ∃ b : GK → M, Continuous b ∧ ∀ σ τ : GK, c σ τ = (π σ) • b τ - b (σ * τ) + b σ

/-- **Explicit Cocycle-Level Inflation Injectivity (`H^2(Gal(L/K), NS) ↪ H^2(G_K, NS)`):**
Let `π : GK →* G` be a surjective continuous homomorphism (e.g. `G_K → Gal(L/K)`),
let `G` act additively on `M = NS(X_{Kbar})`, and suppose every continuous homomorphism
`ker π → M` is `0` (proved above for `M = ℤ^ρ` and compact `ker π`!).
Let `c : G × G → M` be any normalized 2-cocycle (`c 1 1 = 0`).
Then the inflated 2-cocycle `(σ, τ) ↦ c (π σ) (π τ)` is a continuous `GK`-coboundary
**if and only if** `c` is a finite-group `G`-coboundary! -/
theorem inflation_injective_of_trivial_hom
    [TopologicalSpace GK] [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M]
    (π : GK →* G) (hπ_surj : Function.Surjective π) (hπ_cont : Continuous π)
    (hh1_zero : ∀ f : π.ker → M,
      Continuous f →
      (∀ x y : π.ker, f ⟨x.1 * y.1, π.ker.mul_mem x.2 y.2⟩ = f x + f y) →
      ∀ x : π.ker, f x = 0)
    (c : G → G → M) (hc_one : c 1 1 = 0) :
    IsContCoboundaryVia π (fun σ τ => c (π σ) (π τ)) ↔ IsCoboundary c := by
  constructor
  · rintro ⟨b, hb_cont, hb_eq⟩
    have hb1 : b 1 = 0 := by
      have h := hb_eq 1 1
      simp only [map_one, hc_one, mul_one, one_smul, sub_self, zero_add] at h
      exact h.symm
    have hb_ker : ∀ x : π.ker, b x.1 = 0 := by
      apply hh1_zero (fun x => b x.1) (hb_cont.comp continuous_subtype_val)
      intro x y
      have h := hb_eq x.1 y.1
      have hx : π x.1 = 1 := x.2
      have hy : π y.1 = 1 := y.2
      simp only [hx, hy, hc_one, one_smul] at h
      have h' : b (x.1 * y.1) = b y.1 + b x.1 := by
        calc
          b (x.1 * y.1) = (b y.1 - b (x.1 * y.1) + b x.1) + b (x.1 * y.1) := by
            rw [← h, zero_add]
          _ = b y.1 + b x.1 := by abel
      rw [h', add_comm]
    have hc_right_one : ∀ g : G, c g 1 = 0 := by
      intro g
      obtain ⟨σ, rfl⟩ := hπ_surj g
      have h := hb_eq σ 1
      simp only [map_one, mul_one, hb1, smul_zero, zero_sub, neg_add_cancel] at h
      exact h
    have hb_fiber : ∀ σ₁ σ₂ : GK, π σ₁ = π σ₂ → b σ₁ = b σ₂ := by
      intro σ₁ σ₂ hπ_eq
      let k : GK := σ₁⁻¹ * σ₂
      have hk : k ∈ π.ker := by
        change π (σ₁⁻¹ * σ₂) = 1
        rw [map_mul, map_inv, hπ_eq, inv_mul_cancel]
      have h := hb_eq σ₁ k
      dsimp only at h
      have hk_one : π k = 1 := hk
      have hbk : b k = 0 := hb_ker ⟨k, hk⟩
      have hmul_k : σ₁ * k = σ₂ := mul_inv_cancel_left σ₁ σ₂
      rw [hk_one, hc_right_one (π σ₁), hbk, smul_zero, zero_sub, hmul_k] at h
      calc
        b σ₁ = (-b σ₂ + b σ₁) + b σ₂ := by abel
        _ = 0 + b σ₂ := by rw [← h]
        _ = b σ₂ := zero_add _
    choose s hs using hπ_surj
    refine ⟨fun g => b (s g), fun g₁ g₂ => ?_⟩
    have h := hb_eq (s g₁) (s g₂)
    dsimp only at h
    have hprod : π (s g₁ * s g₂) = π (s (g₁ * g₂)) := by
      rw [map_mul, hs g₁, hs g₂, hs (g₁ * g₂)]
    rw [hs g₁, hs g₂, hb_fiber (s g₁ * s g₂) (s (g₁ * g₂)) hprod] at h
    exact h
  · rintro ⟨b, hb⟩
    refine ⟨b ∘ π, (continuous_of_discreteTopology).comp hπ_cont, fun σ τ => ?_⟩
    simpa [Function.comp_apply, map_mul] using hb (π σ) (π τ)

/-- **Coboundary Invariance Under Morita-Bimodule Twisting (`M_σ ↦ N_σ ⊗ M_σ`):**
Shifting a 2-cocycle `c` by the 2-coboundary `σ • d τ - d (σ * τ) + d σ` preserves
the coboundary predicate `IsCoboundary`. -/
theorem isCoboundary_shift_iff {H : Type*} [Group H] [DistribMulAction H M]
    (c : H → H → M) (d : H → M) :
    IsCoboundary (fun σ τ => c σ τ + (σ • d τ - d (σ * τ) + d σ)) ↔ IsCoboundary c := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun σ => b σ - d σ, fun σ τ => ?_⟩
    have h : c σ τ + (σ • d τ - d (σ * τ) + d σ) = σ • b τ - b (σ * τ) + b σ := hb σ τ
    rw [smul_sub]
    calc
      c σ τ = (c σ τ + (σ • d τ - d (σ * τ) + d σ)) - (σ • d τ - d (σ * τ) + d σ) := by abel
      _ = (σ • b τ - b (σ * τ) + b σ) - (σ • d τ - d (σ * τ) + d σ) := by rw [h]
      _ = (σ • b τ - σ • d τ) - (b (σ * τ) - d (σ * τ)) + (b σ - d σ) := by abel
  · rintro ⟨b, hb⟩
    refine ⟨fun σ => b σ + d σ, fun σ τ => ?_⟩
    dsimp only
    rw [hb σ τ, smul_add]
    abel

end InflationInjectivity

section BrauerSESBounds

/-- **Finite Short Exact Sequence Cardinality & Exponent Propagation:**
Given a short exact sequence `0 → A → B → C → 0` of abelian groups (modeling
`0 → Br_1(X)/Br_0(X) → Br(X)/Br_0(X) → Br(X)/Br_1(X) → 0` when `H^1(X_{Kbar}, ℚ/ℤ) = 0`),
if `A` and `C` are finite with exponents `eA, eC`, then `B` is finite,
`Nat.card B = Nat.card A * Nat.card C`, and `(eA * eC) • b = 0` for all `b : B`. -/
theorem finite_ses_bound
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ι : A →+ B) (π : B →+ C)
    (hι : Function.Injective ι)
    (hπ : Function.Surjective π)
    (hexact : ∀ b : B, π b = 0 ↔ ∃ a : A, ι a = b)
    [Finite A] [Finite C]
    {eA eC : ℕ} (heA : ∀ a : A, eA • a = 0) (heC : ∀ c : C, eC • c = 0) :
    Finite B ∧
    Nat.card B = Nat.card A * Nat.card C ∧
    ∀ b : B, (eA * eC) • b = 0 := by
  choose sec hsec using hπ
  let equiv : A × C ≃ B :=
    { toFun := fun p => ι p.1 + sec p.2
      invFun := fun b =>
        ⟨Classical.choose ((hexact (b - sec (π b))).mp (by simp [hsec])), π b⟩
      left_inv := fun ⟨a, c⟩ => by
        have hπ_ac : π (ι a + sec c) = c := by
          rw [map_add, (hexact (ι a)).mpr ⟨a, rfl⟩, zero_add, hsec c]
        ext
        · dsimp
          apply hι
          have hch := Classical.choose_spec
            ((hexact (ι a + sec c - sec (π (ι a + sec c)))).mp (by simp [hsec]))
          rw [hch, hπ_ac, add_sub_cancel_right]
        · exact hπ_ac
      right_inv := fun b => by
        dsimp
        have hch := Classical.choose_spec
          ((hexact (b - sec (π b))).mp (by simp [hsec]))
        rw [hch, sub_add_cancel] }
  have hfinB : Finite B := Finite.of_equiv (A × C) equiv
  have hcard : Nat.card B = Nat.card A * Nat.card C := by
    rw [← Nat.card_congr equiv, Nat.card_prod]
  refine ⟨hfinB, hcard, fun b => ?_⟩
  have h0 : π (eC • b) = 0 := by rw [map_nsmul, heC (π b)]
  obtain ⟨a, ha⟩ := (hexact (eC • b)).mp h0
  calc
    (eA * eC) • b = (eC * eA) • b := by rw [mul_comm]
    _ = eA • (eC • b) := mul_nsmul b eC eA
    _ = eA • (ι a) := by rw [← ha]
    _ = ι (eA • a) := (map_nsmul ι eA a).symm
    _ = ι 0 := by rw [heA a]
    _ = 0 := map_zero ι

end BrauerSESBounds

end Char0TateBrauer
