/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Decidability and Uniform Computable Bounds on Mixed Shimura Varieties

This module formalizes the OAI `EffectiveZilberPink.lean` interface for mixed Shimura varieties
equipped with a projective immersion $j : S \hookrightarrow \mathbb{P}^n_{\overline{\mathbb{Q}}}$
and derives four main results:

1. **OAI Interface (`OAI.MixedShimuraModel`, `OAI.MixedShimuraCoding`,
   `OAI.ComputableDegreeBound`, `OAI.ComputableOptimalListing`)**:
   A mixed Shimura variety model `(S, IsSpecial, specialClosure, dim, deg, defect, IsOptimal)`
   carrying the projective Zariski topology induced by $j : S \hookrightarrow \mathbb{P}^n$
   over $\overline{\mathbb{Q}}$, together with the effective Zilber–Pink degree bound and optimal
   listing hypotheses.

2. **Exact Bijection Theorem (`maxSpec_iff_optimal_defect_zero`)**:
   Unconditionally from the mixed Shimura axioms, for every locally closed $X \subseteq S$ and
   every $Z \subseteq S$,
   `IsMaximalSpecial X Z ↔ IsOptimal X Z ∧ defect Z = 0`.

3. **Uniform Computable André–Oort / Maximal-Special Cardinality Bounds**
   (`uniform_computable_maxSpec_bound`, `uniform_computable_specialPoints_bound`):
   Assuming `OAI.ComputableDegreeBound`, there is a `Computable` function `F : ℕ → ℕ` such that
   for every irreducible locally closed $Y \subseteq S$ of degree $\le d$, `MaxSpec(Y)` is finite
   and
   `MaxSpec(Y).ncard ≤ ∑ Z ∈ MaxSpec(Y), deg Z ≤ F d`.
   As a corollary, if $Y$ contains no positive-dimensional special subvarieties, the set of
   special points in $Y$ is finite of cardinality at most `F d`.

4. **Computable Decision Procedures**
   (`hasSpecial_computable`, `maxSpecCount_computable`, `hasAtypicalDefectLt_computable`,
   `minDefect_computable`):
   Assuming `OAI.ComputableOptimalListing`, we construct genuine `Computable` functions (via
   Mathlib's `Primrec` / `Computable` API) deciding special-subvariety existence, counting
   maximal special subvarieties, deciding atypical defect $< \delta$, and computing the minimal
   optimal defect on any coded locally closed set $X_p$.
-/

@[expose] public section

namespace TensorConsequences.MixedShimuraDecidability

/-! ## 1. Projective Zariski Topology over `ℚ̄` -/

section ProjectiveZariski

noncomputable section

/-- The algebraic closure $\overline{\mathbb{Q}}$. -/
abbrev QBar : Type := AlgebraicClosure ℚ

/-- Projective space $\mathbb{P}^n_{\overline{\mathbb{Q}}}$. -/
abbrev ProjSpace (n : ℕ) : Type :=
  Projectivization QBar (Fin (n + 1) → QBar)

/-- Homogeneous multivariate polynomials in `n + 1` variables over $\overline{\mathbb{Q}}$. -/
abbrev HomogPoly (n : ℕ) : Type :=
  Σ d : ℕ, { P : MvPolynomial (Fin (n + 1)) QBar // P.IsHomogeneous d }

/-- Vanishing of a homogeneous polynomial at a point of $\mathbb{P}^n_{\overline{\mathbb{Q}}}$. -/
def evalVanishes {n : ℕ} (P : HomogPoly n) (x : ProjSpace n) : Prop :=
  Projectivization.lift
    (fun v => MvPolynomial.eval v.1 P.2.1 = 0)
    (fun v w t ht => by
      have ht_ne : t ≠ 0 := by
        intro ht0
        apply v.2
        rw [ht, ht0, zero_smul]
      have hEval : MvPolynomial.eval v.1 P.2.1 =
          t ^ P.1 * MvPolynomial.eval w.1 P.2.1 := by
        rw [ht]
        exact P.2.2.eval_smul t w.1
      rw [hEval]
      exact propext (mul_eq_zero_iff_left (pow_ne_zero P.1 ht_ne)))
    x

lemma evalVanishes_mk {n : ℕ} (P : HomogPoly n) (v : Fin (n + 1) → QBar) (hv : v ≠ 0) :
    evalVanishes P (Projectivization.mk QBar v hv) ↔ MvPolynomial.eval v P.2.1 = 0 := by
  change Projectivization.lift _ _ (Projectivization.mk QBar v hv) ↔ _
  rw [Projectivization.lift_mk]

/-- Projective zero locus of a set of homogeneous polynomials. -/
def projZeroLocus {n : ℕ} (I : Set (HomogPoly n)) : Set (ProjSpace n) :=
  { x | ∀ P ∈ I, evalVanishes P x }

lemma projZeroLocus_one (n : ℕ) :
    projZeroLocus {⟨0, 1, MvPolynomial.isHomogeneous_one (Fin (n + 1)) QBar⟩} = ∅ := by
  ext x
  induction x using Projectivization.ind with | h v hv =>
  simp [projZeroLocus, evalVanishes_mk]

lemma projZeroLocus_union {n : ℕ} (I₁ I₂ : Set (HomogPoly n)) :
    projZeroLocus I₁ ∪ projZeroLocus I₂ =
      projZeroLocus { P : HomogPoly n | ∃ Q₁ ∈ I₁, ∃ Q₂ ∈ I₂,
        P = ⟨Q₁.1 + Q₂.1, Q₁.2.1 * Q₂.2.1, Q₁.2.2.mul Q₂.2.2⟩ } := by
  ext x
  induction x using Projectivization.ind with | h v hv =>
  simp only [Set.mem_union, projZeroLocus, Set.mem_ofPred_eq, evalVanishes_mk]
  constructor
  · rintro (h₁ | h₂)
    · rintro _ ⟨Q₁, hQ₁, Q₂, _, rfl⟩
      simp [MvPolynomial.eval_mul, h₁ Q₁ hQ₁]
    · rintro _ ⟨Q₁, _, Q₂, hQ₂, rfl⟩
      simp [MvPolynomial.eval_mul, h₂ Q₂ hQ₂]
  · intro h
    by_cases h₁ : ∀ Q₁ ∈ I₁, MvPolynomial.eval v Q₁.2.1 = 0
    · exact Or.inl h₁
    · right
      push Not at h₁
      rcases h₁ with ⟨Q₁, hQ₁, hne⟩
      intro Q₂ hQ₂
      have hmul := h ⟨Q₁.1 + Q₂.1, Q₁.2.1 * Q₂.2.1, Q₁.2.2.mul Q₂.2.2⟩ ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩
      simp only [MvPolynomial.eval_mul, mul_eq_zero] at hmul
      exact hmul.resolve_left hne

/-- The projective Zariski topology on $\mathbb{P}^n_{\overline{\mathbb{Q}}}$. -/
@[instance_reducible]
def projZariskiTopology (n : ℕ) : TopologicalSpace (ProjSpace n) :=
  TopologicalSpace.ofClosed
    { s : Set (ProjSpace n) | ∃ I : Set (HomogPoly n), s = projZeroLocus I }
    ⟨{⟨0, 1, MvPolynomial.isHomogeneous_one (Fin (n + 1)) QBar⟩}, (projZeroLocus_one n).symm⟩
    (by
      intro C hC
      choose I hI using fun s : C => hC s.2
      refine ⟨⋃ s : C, I s, ?_⟩
      ext x
      simp only [Set.mem_sInter, projZeroLocus, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hx P ⟨s, hs⟩
        have hxs : x ∈ s.1 := hx s.1 s.2
        rw [hI s] at hxs
        exact hxs P hs
      · intro hx t ht
        have ht' : t = projZeroLocus (I ⟨t, ht⟩) := hI ⟨t, ht⟩
        rw [ht']
        intro P hP
        exact hx P ⟨⟨t, ht⟩, hP⟩)
    (by
      rintro s₁ ⟨I₁, rfl⟩ s₂ ⟨I₂, rfl⟩
      exact ⟨_, projZeroLocus_union I₁ I₂⟩)

/-- Every singleton in $\mathbb{P}^n_{\overline{\mathbb{Q}}}$ is Zariski closed. -/
lemma isClosed_singleton_projZariski (n : ℕ) (x : ProjSpace n) :
    @IsClosed (ProjSpace n) (projZariskiTopology n) {x} := by
  refine @IsClosed.mk (ProjSpace n) (projZariskiTopology n) {x} ?_
  change ({x}ᶜ)ᶜ ∈ { s : Set (ProjSpace n) | ∃ I : Set (HomogPoly n), s = projZeroLocus I }
  rw [compl_compl]
  induction x using Projectivization.ind with | h v hv =>
  have hv_ne : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := Function.ne_iff.mp hv
  rcases hv_ne with ⟨i₀, hi₀⟩
  let linForm : Fin (n + 1) → HomogPoly n := fun i =>
    ⟨1, MvPolynomial.C (v i₀) * MvPolynomial.X i - MvPolynomial.C (v i) * MvPolynomial.X i₀,
      (MvPolynomial.isHomogeneous_C_mul_X (v i₀) i).sub
        (MvPolynomial.isHomogeneous_C_mul_X (v i) i₀)⟩
  refine ⟨Set.range linForm, ?_⟩
  ext y
  induction y using Projectivization.ind with | h w hw =>
  simp only [Set.mem_singleton_iff, projZeroLocus, Set.mem_ofPred_eq, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, evalVanishes_mk]
  constructor
  · intro hy
    rw [Projectivization.mk_eq_mk_iff'] at hy
    rcases hy with ⟨a, rfl⟩
    intro i
    simp only [linForm, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.smul_apply, smul_eq_mul]
    ring
  · intro hlin
    rw [Projectivization.mk_eq_mk_iff']
    have hwi : ∀ i, v i₀ * w i = v i * w i₀ := fun i => by
      have hi := hlin i
      simp only [linForm, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        sub_eq_zero] at hi
      exact hi
    refine ⟨w i₀ / v i₀, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hi := hwi i
    field_simp [hi₀]
    linear_combination -hi

/-- Zariski topology on `S` induced by a projective immersion `j : S ↪ ℙ^n`. -/
@[instance_reducible]
def inducedZariskiTopology {S : Type} {n : ℕ} (j : S ↪ ProjSpace n) :
    TopologicalSpace S :=
  TopologicalSpace.induced j (projZariskiTopology n)

/-- Every singleton `{s}` in `S` is Zariski closed under the induced topology. -/
lemma isClosed_singleton_induced {S : Type} {n : ℕ} (j : S ↪ ProjSpace n) (s : S) :
    @IsClosed S (inducedZariskiTopology j) {s} := by
  have hpre : ({s} : Set S) = j ⁻¹' {j s} := by
    ext t
    simp [j.injective.eq_iff]
  rw [hpre]
  exact @IsClosed.preimage S (ProjSpace n) (inducedZariskiTopology j) (projZariskiTopology n)
    j (@continuous_induced_dom S (ProjSpace n) j (projZariskiTopology n)) {j s}
    (isClosed_singleton_projZariski n (j s))

/-- A subset `Z ⊆ S` is an irreducible (closed) subvariety under `j : S ↪ ℙ^n`. -/
def IsIrredSubvarietyOn {S : Type} {n : ℕ} (j : S ↪ ProjSpace n) (Z : Set S) : Prop :=
  @IsClosed S (inducedZariskiTopology j) Z ∧ @IsIrreducible S (inducedZariskiTopology j) Z

lemma isIrredSubvarietyOn_singleton {S : Type} {n : ℕ} (j : S ↪ ProjSpace n) (s : S) :
    IsIrredSubvarietyOn j {s} :=
  ⟨isClosed_singleton_induced j s, @isIrreducible_singleton S (inducedZariskiTopology j) s⟩

end

end ProjectiveZariski

/-! ## 2. OAI Interface (`EffectiveZilberPink.lean`) -/

namespace OAI

noncomputable section

/-- Exact structure of a mixed Shimura variety model `(S, IsSpecial, specialClosure, dim, deg,
defect, IsOptimal)` equipped with a projective immersion `j : S ↪ ℙ^n` over `ℚ̄`. -/
structure MixedShimuraModel where
  /-- Points of the mixed Shimura variety `S`. -/
  S : Type
  /-- Ambient projective dimension `n` for `j : S ↪ ℙ^n`. -/
  projDim : ℕ
  /-- Projective immersion `j : S ↪ ℙ^n(ℚ̄)`. -/
  immersion : S ↪ ProjSpace projDim
  /-- Special subvarieties of `S`. -/
  IsSpecial : Set S → Prop
  /-- Smallest special subvariety containing `Z`. -/
  specialClosure : Set S → Set S
  /-- Algebraic dimension of a subvariety. -/
  dim : Set S → ℕ
  /-- Projective degree of a subvariety with respect to `j : S ↪ ℙ^n`. -/
  deg : Set S → ℕ
  /-- Every special subvariety is an irreducible closed subvariety of `S`. -/
  isSpecial_irred : ∀ {Z}, IsSpecial Z → IsIrredSubvarietyOn immersion Z
  /-- `Z ⊆ specialClosure Z` for every irreducible subvariety `Z`. -/
  subset_specialClosure : ∀ {Z}, IsIrredSubvarietyOn immersion Z → Z ⊆ specialClosure Z
  /-- `specialClosure Z` is special for every irreducible subvariety `Z`. -/
  isSpecial_specialClosure : ∀ {Z}, IsIrredSubvarietyOn immersion Z → IsSpecial (specialClosure Z)
  /-- Minimality of `specialClosure Z` among special subvarieties containing `Z`. -/
  specialClosure_minimal : ∀ {Z W}, IsIrredSubvarietyOn immersion Z → IsSpecial W →
    Z ⊆ W → specialClosure Z ⊆ W
  /-- Strict containment of irreducible subvarieties strictly increases dimension. -/
  dim_lt_of_ssubset : ∀ {Z Z'}, IsIrredSubvarietyOn immersion Z →
    IsIrredSubvarietyOn immersion Z' → Z ⊂ Z' → dim Z < dim Z'
  /-- Every irreducible subvariety has dimension at most `projDim`. -/
  dim_le_projDim : ∀ {Z}, IsIrredSubvarietyOn immersion Z → dim Z ≤ projDim
  /-- Points (singletons) have dimension `0`. -/
  dim_singleton : ∀ x : S, dim {x} = 0
  /-- Every nonempty irreducible subvariety has degree at least `1`. -/
  one_le_deg : ∀ {Z}, IsIrredSubvarietyOn immersion Z → 1 ≤ deg Z

namespace MixedShimuraModel

/-- Zariski topology on `M.S` induced by `M.immersion`. -/
@[instance_reducible]
def zariskiTopology (M : MixedShimuraModel) : TopologicalSpace M.S :=
  inducedZariskiTopology M.immersion

/-- Irreducible closed subvariety of `M.S`. -/
def IsIrredSubvariety (M : MixedShimuraModel) (Z : Set M.S) : Prop :=
  IsIrredSubvarietyOn M.immersion Z

/-- Locally closed subset of `M.S` in the Zariski topology. -/
def IsLocallyClosedSubvariety (M : MixedShimuraModel) (X : Set M.S) : Prop :=
  @IsLocallyClosed M.S M.zariskiTopology X

/-- Irreducible locally closed subvariety of `M.S`. -/
def IsIrredLocallyClosed (M : MixedShimuraModel) (Y : Set M.S) : Prop :=
  @IsIrreducible M.S M.zariskiTopology Y ∧ @IsLocallyClosed M.S M.zariskiTopology Y

/-- Special defect `defect Z := dim (specialClosure Z) - dim Z`. -/
def defect (M : MixedShimuraModel) (Z : Set M.S) : ℕ :=
  M.dim (M.specialClosure Z) - M.dim Z

/-- `Z` is optimal in `X` (`IsOptimal X Z`) if `Z` is an irreducible subvariety contained in `X`
and every strictly larger irreducible subvariety `Z' ⊆ X` has strictly larger defect. -/
def IsOptimal (M : MixedShimuraModel) (X Z : Set M.S) : Prop :=
  M.IsIrredSubvariety Z ∧ Z ⊆ X ∧
    ∀ Z', M.IsIrredSubvariety Z' → Z ⊂ Z' → Z' ⊆ X → M.defect Z < M.defect Z'

/-- `Z` is maximal special in `X` (`IsMaximalSpecial X Z`) if `Z` is special, `Z ⊆ X`,
and no strictly larger special subvariety `Z'` is contained in `X`. -/
def IsMaximalSpecial (M : MixedShimuraModel) (X Z : Set M.S) : Prop :=
  M.IsSpecial Z ∧ Z ⊆ X ∧ ∀ Z', M.IsSpecial Z' → Z ⊂ Z' → ¬ (Z' ⊆ X)

/-- Set of optimal subvarieties of `X`. -/
def Opt (M : MixedShimuraModel) (X : Set M.S) : Set (Set M.S) :=
  { Z | M.IsOptimal X Z }

/-- Set of maximal special subvarieties of `X`. -/
def MaxSpec (M : MixedShimuraModel) (X : Set M.S) : Set (Set M.S) :=
  { Z | M.IsMaximalSpecial X Z }

/-- `x : M.S` is a special point if `{x}` is a special subvariety. -/
def IsSpecialPoint (M : MixedShimuraModel) (x : M.S) : Prop :=
  M.IsSpecial {x}

/-- Set of special points contained in `X`. -/
def specialPoints (M : MixedShimuraModel) (X : Set M.S) : Set M.S :=
  { x ∈ X | M.IsSpecialPoint x }

lemma isIrredSubvariety_singleton (M : MixedShimuraModel) (x : M.S) :
    M.IsIrredSubvariety {x} :=
  isIrredSubvarietyOn_singleton M.immersion x

lemma isSpecial_iff_specialClosure_eq (M : MixedShimuraModel) {Z : Set M.S}
    (hZ : M.IsIrredSubvariety Z) :
    M.IsSpecial Z ↔ M.specialClosure Z = Z := by
  constructor
  · intro hsp
    exact Set.Subset.antisymm (M.specialClosure_minimal hZ hsp Set.Subset.rfl)
      (M.subset_specialClosure hZ)
  · intro heq
    rw [← heq]
    exact M.isSpecial_specialClosure hZ

lemma dim_le_specialClosure (M : MixedShimuraModel) {Z : Set M.S}
    (hZ : M.IsIrredSubvariety Z) :
    M.dim Z ≤ M.dim (M.specialClosure Z) := by
  by_cases heq : Z = M.specialClosure Z
  · rw [← heq]
  · have hss : Z ⊂ M.specialClosure Z :=
      ssubset_iff_subset_ne.mpr ⟨M.subset_specialClosure hZ, heq⟩
    exact (M.dim_lt_of_ssubset hZ (M.isSpecial_irred (M.isSpecial_specialClosure hZ)) hss).le

lemma defect_eq_zero_iff_isSpecial (M : MixedShimuraModel) {Z : Set M.S}
    (hZ : M.IsIrredSubvariety Z) :
    M.defect Z = 0 ↔ M.IsSpecial Z := by
  rw [M.isSpecial_iff_specialClosure_eq hZ]
  constructor
  · intro hdef
    have hle : M.dim (M.specialClosure Z) ≤ M.dim Z := Nat.sub_eq_zero_iff_le.mp hdef
    by_contra hne
    have hss : Z ⊂ M.specialClosure Z :=
      ssubset_iff_subset_ne.mpr ⟨M.subset_specialClosure hZ, fun h => hne h.symm⟩
    have hlt := M.dim_lt_of_ssubset hZ (M.isSpecial_irred (M.isSpecial_specialClosure hZ)) hss
    omega
  · intro heq
    simp [defect, heq]

lemma defect_pos_iff_not_isSpecial (M : MixedShimuraModel) {Z : Set M.S}
    (hZ : M.IsIrredSubvariety Z) :
    0 < M.defect Z ↔ ¬ M.IsSpecial Z := by
  rw [Nat.pos_iff_ne_zero, ne_eq, M.defect_eq_zero_iff_isSpecial hZ]

end MixedShimuraModel

/-- Effective coding data for locally closed formulas and irreducible subvarieties of `M`. -/
structure MixedShimuraCoding (M : MixedShimuraModel) where
  FormulaCode : Type
  SubvarietyCode : Type
  [formulaPrimcodable : Primcodable FormulaCode]
  [subvarietyPrimcodable : Primcodable SubvarietyCode]
  evalFormula : FormulaCode → Set M.S
  evalSubvariety : SubvarietyCode → Set M.S
  evalFormula_locallyClosed : ∀ p, M.IsLocallyClosedSubvariety (evalFormula p)
  evalSubvariety_irred : ∀ c, M.IsIrredSubvariety (evalSubvariety c)

attribute [instance] MixedShimuraCoding.formulaPrimcodable MixedShimuraCoding.subvarietyPrimcodable

/-- **Effective Zilber–Pink Degree Bound (`OAI.ComputableDegreeBound`)**:
There exists a `Computable` function `F : ℕ → ℕ` such that for every irreducible locally closed
`Y ⊆ S` with `deg Y ≤ d`, `Opt(Y)` is finite and `∑ Z ∈ Opt(Y), deg Z ≤ F d`. -/
def ComputableDegreeBound (M : MixedShimuraModel) : Prop :=
  ∃ F : ℕ → ℕ, Computable F ∧
    ∀ (Y : Set M.S) (d : ℕ), M.IsIrredLocallyClosed Y → M.deg Y ≤ d →
      ∃ hfin : (M.Opt Y).Finite, ∑ Z ∈ hfin.toFinset, M.deg Z ≤ F d

/-- **Effective Optimal Subvariety Listing (`OAI.ComputableOptimalListing`)**:
There exists a `Computable` function `listOpt` returning a duplicate-free list of triples
`(Z, defect Z, specialClosure Z)` in exact bijection with `Opt(X_p)` for every `FormulaCode p`. -/
def ComputableOptimalListing (M : MixedShimuraModel) (C : MixedShimuraCoding M) : Prop :=
  ∃ listOpt : C.FormulaCode → List (C.SubvarietyCode × ℕ × C.SubvarietyCode),
    Computable listOpt ∧
    ∀ p : C.FormulaCode,
      (listOpt p).Nodup ∧
      (∀ e ∈ listOpt p,
        M.IsOptimal (C.evalFormula p) (C.evalSubvariety e.1) ∧
        e.2.1 = M.defect (C.evalSubvariety e.1) ∧
        C.evalSubvariety e.2.2 = M.specialClosure (C.evalSubvariety e.1)) ∧
      (∀ Z : Set M.S, M.IsOptimal (C.evalFormula p) Z →
        ∃! e, e ∈ listOpt p ∧ C.evalSubvariety e.1 = Z)

end

end OAI

open OAI

/-! ## 3. Exact Bijection Theorem (`maxSpec_iff_optimal_defect_zero`) -/

section BijectionTheorem

noncomputable section

/-- **Exact Bijection Theorem**:
Unconditionally from the mixed Shimura axioms, for any locally closed `X ⊆ S` (in fact any
subset `X : Set M.S`) and any `Z : Set M.S`,
`IsMaximalSpecial X Z ↔ IsOptimal X Z ∧ defect Z = 0`. -/
theorem maxSpec_iff_optimal_defect_zero (M : MixedShimuraModel)
    {X : Set M.S} (_hX : M.IsLocallyClosedSubvariety X) (Z : Set M.S) :
    M.IsMaximalSpecial X Z ↔ M.IsOptimal X Z ∧ M.defect Z = 0 := by
  constructor
  · rintro ⟨hsp, hZX, hmax⟩
    have hZ_irred : M.IsIrredSubvariety Z := M.isSpecial_irred hsp
    have hdef0 : M.defect Z = 0 := (M.defect_eq_zero_iff_isSpecial hZ_irred).mpr hsp
    refine ⟨⟨hZ_irred, hZX, fun Z' hZ'_irred hss hZ'X => ?_⟩, hdef0⟩
    rw [hdef0]
    by_contra hle
    have hdef0' : M.defect Z' = 0 := by omega
    have hsp' : M.IsSpecial Z' := (M.defect_eq_zero_iff_isSpecial hZ'_irred).mp hdef0'
    exact hmax Z' hsp' hss hZ'X
  · rintro ⟨⟨hZ_irred, hZX, hopt⟩, hdef0⟩
    have hsp : M.IsSpecial Z := (M.defect_eq_zero_iff_isSpecial hZ_irred).mp hdef0
    refine ⟨hsp, hZX, fun Z' hsp' hss hZ'X => ?_⟩
    have hZ'_irred : M.IsIrredSubvariety Z' := M.isSpecial_irred hsp'
    have hlt := hopt Z' hZ'_irred hss hZ'X
    have hdef0' : M.defect Z' = 0 := (M.defect_eq_zero_iff_isSpecial hZ'_irred).mpr hsp'
    omega

/-- Unconditional version of `maxSpec_iff_optimal_defect_zero` without requiring a local
closedness proof on `X`. -/
theorem maxSpec_iff_optimal_defect_zero' (M : MixedShimuraModel)
    (X Z : Set M.S) :
    M.IsMaximalSpecial X Z ↔ M.IsOptimal X Z ∧ M.defect Z = 0 := by
  constructor
  · rintro ⟨hsp, hZX, hmax⟩
    have hZ_irred : M.IsIrredSubvariety Z := M.isSpecial_irred hsp
    have hdef0 : M.defect Z = 0 := (M.defect_eq_zero_iff_isSpecial hZ_irred).mpr hsp
    refine ⟨⟨hZ_irred, hZX, fun Z' hZ'_irred hss hZ'X => ?_⟩, hdef0⟩
    rw [hdef0]
    by_contra hle
    have hdef0' : M.defect Z' = 0 := by omega
    have hsp' : M.IsSpecial Z' := (M.defect_eq_zero_iff_isSpecial hZ'_irred).mp hdef0'
    exact hmax Z' hsp' hss hZ'X
  · rintro ⟨⟨hZ_irred, hZX, hopt⟩, hdef0⟩
    have hsp : M.IsSpecial Z := (M.defect_eq_zero_iff_isSpecial hZ_irred).mp hdef0
    refine ⟨hsp, hZX, fun Z' hsp' hss hZ'X => ?_⟩
    have hZ'_irred : M.IsIrredSubvariety Z' := M.isSpecial_irred hsp'
    have hlt := hopt Z' hZ'_irred hss hZ'X
    have hdef0' : M.defect Z' = 0 := (M.defect_eq_zero_iff_isSpecial hZ'_irred).mpr hsp'
    omega

lemma maxSpec_eq_opt_defect_zero (M : MixedShimuraModel) (X : Set M.S) :
    M.MaxSpec X = { Z ∈ M.Opt X | M.defect Z = 0 } := by
  ext Z
  exact maxSpec_iff_optimal_defect_zero' M X Z

lemma maxSpec_subset_opt (M : MixedShimuraModel) (X : Set M.S) :
    M.MaxSpec X ⊆ M.Opt X := by
  intro Z hZ
  exact ((maxSpec_iff_optimal_defect_zero' M X Z).mp hZ).1

private lemma exists_maximal_special_extending (M : MixedShimuraModel) (X : Set M.S) :
    ∀ k : ℕ, ∀ Z : Set M.S, M.IsSpecial Z → Z ⊆ X → M.projDim - M.dim Z ≤ k →
      ∃ Z', M.IsMaximalSpecial X Z' := by
  intro k
  induction k with
  | zero =>
    intro Z hsp hZX hk
    have hdim_eq : M.dim Z = M.projDim := by
      have hle := M.dim_le_projDim (M.isSpecial_irred hsp)
      omega
    refine ⟨Z, hsp, hZX, fun Z' hsp' hss _ => ?_⟩
    have hlt := M.dim_lt_of_ssubset (M.isSpecial_irred hsp) (M.isSpecial_irred hsp') hss
    have hle' := M.dim_le_projDim (M.isSpecial_irred hsp')
    omega
  | succ k ih =>
    intro Z hsp hZX hk
    by_cases hmax : M.IsMaximalSpecial X Z
    · exact ⟨Z, hmax⟩
    · have hnot : ¬ ∀ Z', M.IsSpecial Z' → Z ⊂ Z' → ¬ (Z' ⊆ X) := by
        intro hall
        exact hmax ⟨hsp, hZX, hall⟩
      push Not at hnot
      rcases hnot with ⟨Z', hsp', hss, hZ'X⟩
      have hlt := M.dim_lt_of_ssubset (M.isSpecial_irred hsp) (M.isSpecial_irred hsp') hss
      have hle' := M.dim_le_projDim (M.isSpecial_irred hsp')
      exact ih Z' hsp' hZ'X (by omega)

/-- Any special subvariety contained in `X` extends to a maximal special subvariety in `X`,
since ascending chains of irreducible subvarieties have length bounded by `projDim`. -/
lemma exists_special_iff_exists_maxSpec (M : MixedShimuraModel) (X : Set M.S) :
    (∃ Z : Set M.S, Z ⊆ X ∧ M.IsSpecial Z) ↔ (∃ Z : Set M.S, M.IsMaximalSpecial X Z) := by
  constructor
  · rintro ⟨Z, hZX, hsp⟩
    exact exists_maximal_special_extending M X (M.projDim - M.dim Z) Z hsp hZX le_rfl
  · rintro ⟨Z, hsp, hZX, _⟩
    exact ⟨Z, hZX, hsp⟩

/-- Existence of a special subvariety in `X` is equivalent to existence of an optimal subvariety
of `X` with defect `0`. -/
lemma exists_special_iff_exists_opt_defect_zero (M : MixedShimuraModel) (X : Set M.S) :
    (∃ Z : Set M.S, Z ⊆ X ∧ M.IsSpecial Z) ↔
      (∃ Z ∈ M.Opt X, M.defect Z = 0) := by
  rw [exists_special_iff_exists_maxSpec]
  constructor
  · rintro ⟨Z, hZ⟩
    exact ⟨Z, (maxSpec_iff_optimal_defect_zero' M X Z).mp hZ⟩
  · rintro ⟨Z, hZ⟩
    exact ⟨Z, (maxSpec_iff_optimal_defect_zero' M X Z).mpr hZ⟩

end

end BijectionTheorem

/-! ## 4. Uniform Computable André–Oort / Maximal-Special Cardinality Bounds -/

section UniformBounds

noncomputable section

/-- **Uniform Computable Maximal-Special Cardinality Bound (André–Oort for Mixed Shimura)**:
Assuming `OAI.ComputableDegreeBound`, there is a `Computable` function `F : ℕ → ℕ` such that for
every irreducible locally closed `Y ⊆ S` with `deg Y ≤ d`, `MaxSpec(Y)` is finite and
`MaxSpec(Y).ncard ≤ ∑ Z ∈ MaxSpec(Y), deg Z ≤ F d`. -/
theorem uniform_computable_maxSpec_bound (M : MixedShimuraModel)
    (hdeg : ComputableDegreeBound M) :
    ∃ F : ℕ → ℕ, Computable F ∧
      ∀ (Y : Set M.S) (d : ℕ), M.IsIrredLocallyClosed Y → M.deg Y ≤ d →
        ∃ hfin : (M.MaxSpec Y).Finite,
          (M.MaxSpec Y).ncard ≤ ∑ Z ∈ hfin.toFinset, M.deg Z ∧
          ∑ Z ∈ hfin.toFinset, M.deg Z ≤ F d := by
  rcases hdeg with ⟨F, hF_comp, hF_bound⟩
  refine ⟨F, hF_comp, fun Y d hY hd => ?_⟩
  rcases hF_bound Y d hY hd with ⟨hfin_opt, hsum_opt⟩
  have hsub : M.MaxSpec Y ⊆ M.Opt Y := maxSpec_subset_opt M Y
  have hfin_max : (M.MaxSpec Y).Finite := hfin_opt.subset hsub
  refine ⟨hfin_max, ?_, ?_⟩
  · have hncard : (M.MaxSpec Y).ncard = hfin_max.toFinset.card :=
      Set.ncard_eq_toFinset_card (M.MaxSpec Y) hfin_max
    rw [hncard, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun Z hZ => ?_
    have hZ_max : M.IsMaximalSpecial Y Z := (hfin_max.mem_toFinset).mp hZ
    exact M.one_le_deg (M.isSpecial_irred hZ_max.1)
  · have hfinset_sub : hfin_max.toFinset ⊆ hfin_opt.toFinset := by
      intro Z hZ
      exact hfin_opt.mem_toFinset.mpr (hsub (hfin_max.mem_toFinset.mp hZ))
    exact (Finset.sum_le_sum_of_subset hfinset_sub).trans hsum_opt

/-- **Uniform Computable Special-Points Corollary**:
Assuming `OAI.ComputableDegreeBound`, there is a `Computable` function `F : ℕ → ℕ` such that for
every irreducible locally closed `Y ⊆ S` with `deg Y ≤ d` that contains no positive-dimensional
special subvarieties, the set of special points in `Y` is finite with cardinality at most `F d`. -/
theorem uniform_computable_specialPoints_bound (M : MixedShimuraModel)
    (hdeg : ComputableDegreeBound M) :
    ∃ F : ℕ → ℕ, Computable F ∧
      ∀ (Y : Set M.S) (d : ℕ), M.IsIrredLocallyClosed Y → M.deg Y ≤ d →
        (∀ Z : Set M.S, M.IsSpecial Z → Z ⊆ Y → M.dim Z = 0) →
        (M.specialPoints Y).Finite ∧ (M.specialPoints Y).ncard ≤ F d := by
  rcases uniform_computable_maxSpec_bound M hdeg with ⟨F, hF_comp, hF_bound⟩
  refine ⟨F, hF_comp, fun Y d hY hd hnopos => ?_⟩
  rcases hF_bound Y d hY hd with ⟨hfin_max, hncard_le, hsum_le⟩
  have hmap_mem : ∀ x ∈ M.specialPoints Y, ({x} : Set M.S) ∈ M.MaxSpec Y := by
    rintro x ⟨hxY, hxsp⟩
    refine ⟨hxsp, Set.singleton_subset_iff.mpr hxY, fun Z' hZ'sp hss hZ'Y => ?_⟩
    have hlt := M.dim_lt_of_ssubset (M.isIrredSubvariety_singleton x) (M.isSpecial_irred hZ'sp) hss
    have hdim0 := hnopos Z' hZ'sp hZ'Y
    omega
  have himg_sub : (fun x : M.S => ({x} : Set M.S)) '' M.specialPoints Y ⊆ M.MaxSpec Y := by
    rintro Z ⟨x, hx, rfl⟩
    exact hmap_mem x hx
  have hfin_img : ((fun x : M.S => ({x} : Set M.S)) '' M.specialPoints Y).Finite :=
    hfin_max.subset himg_sub
  have hfin_pts : (M.specialPoints Y).Finite :=
    hfin_img.of_finite_image (Set.singleton_injective.injOn)
  have hcard_pts : (M.specialPoints Y).ncard ≤ (M.MaxSpec Y).ncard := by
    rw [← Set.ncard_image_of_injective (M.specialPoints Y) Set.singleton_injective]
    exact Set.ncard_le_ncard himg_sub hfin_max
  exact ⟨hfin_pts, hcard_pts.trans (hncard_le.trans hsum_le)⟩

end

end UniformBounds

/-! ## 5. Computable Decision Procedures via Mathlib `Primrec` / `Computable` -/

section ComputableDecisionProcedures

section ListCombinators

variable {SubCode : Type} [Primcodable SubCode]

/-- Pure list decision predicate: whether any optimal entry has defect `0`. -/
def hasSpecialList (L : List (SubCode × ℕ × SubCode)) : Bool :=
  L.any (fun e => decide (e.2.1 = 0))

/-- Pure list counter: number of optimal entries with defect `0`. -/
def maxSpecCountList (L : List (SubCode × ℕ × SubCode)) : ℕ :=
  (L.filter (fun e => decide (e.2.1 = 0))).length

/-- Pure list decision predicate: whether any optimal entry has defect strictly below `δ`. -/
def hasAtypicalDefectLtList (p : List (SubCode × ℕ × SubCode) × ℕ) : Bool :=
  p.1.any (fun e => decide (e.2.1 < p.2))

/-- Pure list fold computing the minimum defect among optimal entries. -/
def minDefectList (L : List (SubCode × ℕ × SubCode)) : Option ℕ :=
  L.foldl (fun acc e => match acc with | none => some e.2.1 | some m => some (min m e.2.1)) none

private lemma primrec_entry_defect :
    Primrec (fun e : SubCode × ℕ × SubCode => e.2.1) :=
  Primrec.fst.comp Primrec.snd

lemma hasSpecialList_primrec : Primrec (hasSpecialList (SubCode := SubCode)) := by
  unfold hasSpecialList
  refine Primrec.list_any Primrec.id ?_
  exact Primrec.to₂ <|
    Primrec.beq.comp (primrec_entry_defect.comp Primrec.snd) (Primrec.const 0)

lemma maxSpecCountList_primrec : Primrec (maxSpecCountList (SubCode := SubCode)) := by
  unfold maxSpecCountList
  refine Primrec.list_length.comp ?_
  have hpred : PrimrecPred (fun e : SubCode × ℕ × SubCode => e.2.1 = 0) :=
    PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const 0)) primrec_entry_defect
  exact (Primrec.listFilter hpred).of_eq fun L => by simp

lemma hasAtypicalDefectLtList_primrec : Primrec (hasAtypicalDefectLtList (SubCode := SubCode)) := by
  unfold hasAtypicalDefectLtList
  refine Primrec.list_any Primrec.fst ?_
  have hlt : PrimrecPred (fun (p : (List (SubCode × ℕ × SubCode) × ℕ) × (SubCode × ℕ × SubCode)) =>
      p.2.2.1 < p.1.2) :=
    Primrec.nat_lt.comp (primrec_entry_defect.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  exact Primrec.to₂ hlt.decide

lemma minDefectList_primrec : Primrec (minDefectList (SubCode := SubCode)) := by
  have hstep : Primrec (fun p : Option ℕ × (SubCode × ℕ × SubCode) =>
      Option.casesOn (motive := fun _ => Option ℕ) p.1 (some p.2.2.1) (fun m => some (min m p.2.2.1))) :=
    Primrec.option_casesOn Primrec.fst
      (Primrec.option_some.comp (primrec_entry_defect.comp Primrec.snd))
      (Primrec.to₂ <| Primrec.option_some.comp <|
        Primrec.nat_min.comp Primrec.snd (primrec_entry_defect.comp (Primrec.snd.comp Primrec.fst)))
  refine (Primrec.list_foldl (Primrec.id (α := List (SubCode × ℕ × SubCode)))
    (Primrec.const (none : Option ℕ)) (Primrec.to₂ (hstep.comp Primrec.snd))).of_eq fun L => ?_
  dsimp [minDefectList]
  congr 1
  ext acc e
  cases acc <;> rfl

/-- Decision procedure from a listing function: `hasSpecial`. -/
def hasSpecialOfList {FormulaCode : Type}
    (listOpt : FormulaCode → List (SubCode × ℕ × SubCode)) (p : FormulaCode) : Bool :=
  hasSpecialList (listOpt p)

/-- Counter from a listing function: `maxSpecCount`. -/
def maxSpecCountOfList {FormulaCode : Type}
    (listOpt : FormulaCode → List (SubCode × ℕ × SubCode)) (p : FormulaCode) : ℕ :=
  maxSpecCountList (listOpt p)

/-- Atypical-defect decision procedure from a listing function: `hasAtypicalDefectLt`. -/
def hasAtypicalDefectLtOfList {FormulaCode : Type}
    (listOpt : FormulaCode → List (SubCode × ℕ × SubCode)) (p : FormulaCode) (δ : ℕ) : Bool :=
  hasAtypicalDefectLtList (listOpt p, δ)

/-- Minimal-defect procedure from a listing function: `minDefect`. -/
def minDefectOfList {FormulaCode : Type}
    (listOpt : FormulaCode → List (SubCode × ℕ × SubCode)) (p : FormulaCode) : Option ℕ :=
  minDefectList (listOpt p)

lemma hasSpecialOfList_computable {FormulaCode : Type} [Primcodable FormulaCode]
    {listOpt : FormulaCode → List (SubCode × ℕ × SubCode)} (hlist : Computable listOpt) :
    Computable (hasSpecialOfList listOpt) :=
  (Primrec.to_comp hasSpecialList_primrec).comp hlist

lemma maxSpecCountOfList_computable {FormulaCode : Type} [Primcodable FormulaCode]
    {listOpt : FormulaCode → List (SubCode × ℕ × SubCode)} (hlist : Computable listOpt) :
    Computable (maxSpecCountOfList listOpt) :=
  (Primrec.to_comp maxSpecCountList_primrec).comp hlist

lemma hasAtypicalDefectLtOfList_computable {FormulaCode : Type} [Primcodable FormulaCode]
    {listOpt : FormulaCode → List (SubCode × ℕ × SubCode)} (hlist : Computable listOpt) :
    Computable₂ (hasAtypicalDefectLtOfList listOpt) :=
  (Primrec.to_comp hasAtypicalDefectLtList_primrec).comp ((hlist.comp Computable.fst).pair Computable.snd)

lemma minDefectOfList_computable {FormulaCode : Type} [Primcodable FormulaCode]
    {listOpt : FormulaCode → List (SubCode × ℕ × SubCode)} (hlist : Computable listOpt) :
    Computable (minDefectOfList listOpt) :=
  (Primrec.to_comp minDefectList_primrec).comp hlist

end ListCombinators

section CorrectnessHelpers

private lemma list_foldl_min_spec {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ),
      (l.foldl (fun acc x => min acc (f x)) a ≤ a) ∧
      (∀ x ∈ l, l.foldl (fun acc x => min acc (f x)) a ≤ f x) ∧
      (l.foldl (fun acc x => min acc (f x)) a = a ∨
        ∃ x ∈ l, l.foldl (fun acc x => min acc (f x)) a = f x)
  | [], a => ⟨le_rfl, fun _ hx => by simp at hx, Or.inl rfl⟩
  | x :: xs, a => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := list_foldl_min_spec f xs (min a (f x))
    refine ⟨h1.trans (min_le_left _ _), ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact h1.trans (min_le_right _ _)
      · exact h2 y hmem
    · rcases h3 with heq | ⟨y, hy, heq⟩
      · rw [heq]
        rcases min_choice a (f x) with hmin | hmin
        · exact Or.inl hmin
        · exact Or.inr ⟨x, List.mem_cons_self, hmin⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, heq⟩

private lemma foldl_option_min_eq_foldl_min {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ),
      l.foldl (fun acc x => match acc with | none => some (f x) | some m => some (min m (f x)))
          (some a) =
        some (l.foldl (fun acc x => min acc (f x)) a)
  | [], _ => rfl
  | x :: xs, a => by
    simp only [List.foldl_cons]
    exact foldl_option_min_eq_foldl_min f xs (min a (f x))

private lemma minDefectList_eq_none_iff {SubCode : Type}
    (L : List (SubCode × ℕ × SubCode)) :
    minDefectList L = none ↔ L = [] := by
  cases L with
  | nil => simp [minDefectList]
  | cons e L =>
    simp only [minDefectList, List.foldl_cons, List.cons_ne_nil, iff_false]
    rw [foldl_option_min_eq_foldl_min (fun e : SubCode × ℕ × SubCode => e.2.1) L e.2.1]
    simp

private lemma minDefectList_eq_some_iff {SubCode : Type}
    (L : List (SubCode × ℕ × SubCode)) (m : ℕ) :
    minDefectList L = some m ↔
      (∃ e ∈ L, e.2.1 = m) ∧ (∀ e ∈ L, m ≤ e.2.1) := by
  cases L with
  | nil =>
    simp [minDefectList]
  | cons e₀ L =>
    simp only [minDefectList, List.foldl_cons]
    rw [foldl_option_min_eq_foldl_min (fun e : SubCode × ℕ × SubCode => e.2.1) L e₀.2.1]
    simp only [Option.some.injEq]
    obtain ⟨h1, h2, h3⟩ := list_foldl_min_spec (fun e : SubCode × ℕ × SubCode => e.2.1) L e₀.2.1
    set m₀ := L.foldl (fun acc e => min acc e.2.1) e₀.2.1
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rcases h3 with heq | ⟨e, he, heq⟩
        · exact ⟨e₀, List.mem_cons_self, heq.symm⟩
        · exact ⟨e, List.mem_cons_of_mem e₀ he, heq.symm⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact h1
        · exact h2 e hmem
    · rintro ⟨⟨e, he, rfl⟩, hle⟩
      apply le_antisymm
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact h1
        · exact h2 e hmem
      · rcases h3 with heq | ⟨e', he', heq⟩
        · rw [heq]
          exact hle e₀ List.mem_cons_self
        · rw [heq]
          exact hle e' (List.mem_cons_of_mem e₀ he')

private lemma ncard_eq_length_of_nodup_bij {α β : Type} (l : List α) (hl : l.Nodup)
    (f : α → β) (s : Set β)
    (hmem : ∀ x ∈ l, f x ∈ s)
    (huniq : ∀ y ∈ s, ∃! x, x ∈ l ∧ f x = y) :
    s.Finite ∧ s.ncard = l.length := by
  classical
  have himg_eq : ((l.map f).toFinset : Set β) = s := by
    ext y
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hmem x hx
    · intro hy
      obtain ⟨x, ⟨hx, hfx⟩, _⟩ := huniq y hy
      exact ⟨x, hx, hfx⟩
  have hfin : s.Finite := by
    rw [← himg_eq]
    exact Finset.finite_toSet _
  have hnodup_map : (l.map f).Nodup := by
    refine hl.map_on ?_
    intro x hx y hy hxy
    obtain ⟨z, ⟨_, _⟩, hz_uniq⟩ := huniq (f x) (hmem x hx)
    have hxz : x = z := hz_uniq x ⟨hx, rfl⟩
    have hyz : y = z := hz_uniq y ⟨hy, hxy.symm⟩
    exact hxz.trans hyz.symm
  refine ⟨hfin, ?_⟩
  rw [← himg_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_map, List.length_map]

end CorrectnessHelpers

noncomputable section

/-- **Computable Special-Subvariety Decision Procedure (`hasSpecial_computable`)**:
Assuming `OAI.ComputableOptimalListing`, there exists a `Computable` function
`hasSpecial : FormulaCode → Bool` deciding `∃ Z ⊆ X_p, IsSpecial Z`. -/
theorem hasSpecial_computable (M : MixedShimuraModel) (C : MixedShimuraCoding M)
    (hlist : ComputableOptimalListing M C) :
    ∃ hasSpecial : C.FormulaCode → Bool, Computable hasSpecial ∧
      ∀ p : C.FormulaCode, hasSpecial p = true ↔ ∃ Z : Set M.S, Z ⊆ C.evalFormula p ∧ M.IsSpecial Z := by
  rcases hlist with ⟨listOpt, hlist_comp, hlist_spec⟩
  refine ⟨hasSpecialOfList listOpt, hasSpecialOfList_computable hlist_comp, fun p => ?_⟩
  rcases hlist_spec p with ⟨_, hmem, huniq⟩
  rw [exists_special_iff_exists_opt_defect_zero]
  simp only [hasSpecialOfList, hasSpecialList, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, he0⟩
    obtain ⟨hopt, hdef, _⟩ := hmem e he
    exact ⟨C.evalSubvariety e.1, hopt, by rw [← hdef, he0]⟩
  · rintro ⟨Z, hopt, hdef0⟩
    obtain ⟨e, ⟨he, rfl⟩, _⟩ := huniq Z hopt
    obtain ⟨_, hdef, _⟩ := hmem e he
    exact ⟨e, he, by rw [hdef, hdef0]⟩

/-- **Computable Maximal-Special Cardinality Counter (`maxSpecCount_computable`)**:
Assuming `OAI.ComputableOptimalListing`, there exists a `Computable` function
`maxSpecCount : FormulaCode → ℕ` computing `(MaxSpec (X_p)).ncard`. -/
theorem maxSpecCount_computable (M : MixedShimuraModel) (C : MixedShimuraCoding M)
    (hlist : ComputableOptimalListing M C) :
    ∃ maxSpecCount : C.FormulaCode → ℕ, Computable maxSpecCount ∧
      ∀ p : C.FormulaCode,
        (M.MaxSpec (C.evalFormula p)).Finite ∧
        maxSpecCount p = (M.MaxSpec (C.evalFormula p)).ncard := by
  rcases hlist with ⟨listOpt, hlist_comp, hlist_spec⟩
  refine ⟨maxSpecCountOfList listOpt, maxSpecCountOfList_computable hlist_comp, fun p => ?_⟩
  rcases hlist_spec p with ⟨hnodup, hmem, huniq⟩
  let l := (listOpt p).filter (fun e => decide (e.2.1 = 0))
  have hl_nodup : l.Nodup := hnodup.filter _
  have hl_mem : ∀ e ∈ l, C.evalSubvariety e.1 ∈ M.MaxSpec (C.evalFormula p) := by
    intro e he
    simp only [l, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨hopt, hdef, _⟩ := hmem e he.1
    exact (maxSpec_iff_optimal_defect_zero' M (C.evalFormula p) (C.evalSubvariety e.1)).mpr
      ⟨hopt, by rw [← hdef, he.2]⟩
  have hl_uniq : ∀ Z ∈ M.MaxSpec (C.evalFormula p),
      ∃! e, e ∈ l ∧ C.evalSubvariety e.1 = Z := by
    intro Z hZ
    obtain ⟨hopt, hdef0⟩ := (maxSpec_iff_optimal_defect_zero' M (C.evalFormula p) Z).mp hZ
    obtain ⟨e, ⟨he, rfl⟩, he_uniq⟩ := huniq Z hopt
    obtain ⟨_, hdef, _⟩ := hmem e he
    refine ⟨e, ⟨?_, rfl⟩, fun e' ⟨he', hsub'⟩ => he_uniq e' ⟨(List.mem_filter.mp he').1, hsub'⟩⟩
    exact List.mem_filter.mpr ⟨he, decide_eq_true (by rw [hdef, hdef0])⟩
  obtain ⟨hfin, hcard⟩ := ncard_eq_length_of_nodup_bij l hl_nodup (fun e => C.evalSubvariety e.1)
    (M.MaxSpec (C.evalFormula p)) hl_mem hl_uniq
  exact ⟨hfin, hcard.symm⟩

/-- **Computable Atypical-Defect Decision Procedure (`hasAtypicalDefectLt_computable`)**:
Assuming `OAI.ComputableOptimalListing`, there exists a `Computable₂` function
`hasAtypicalDefectLt : FormulaCode → ℕ → Bool` deciding `∃ Z ∈ Opt(X_p), defect Z < δ`. -/
theorem hasAtypicalDefectLt_computable (M : MixedShimuraModel) (C : MixedShimuraCoding M)
    (hlist : ComputableOptimalListing M C) :
    ∃ hasAtypicalDefectLt : C.FormulaCode → ℕ → Bool,
      Computable₂ hasAtypicalDefectLt ∧
      (∀ δ : ℕ, Computable (fun p => hasAtypicalDefectLt p δ)) ∧
      ∀ p : C.FormulaCode, ∀ δ : ℕ,
        hasAtypicalDefectLt p δ = true ↔
          ∃ Z ∈ M.Opt (C.evalFormula p), M.defect Z < δ := by
  rcases hlist with ⟨listOpt, hlist_comp, hlist_spec⟩
  have hcomp2 : Computable₂ (hasAtypicalDefectLtOfList listOpt) :=
    hasAtypicalDefectLtOfList_computable hlist_comp
  refine ⟨hasAtypicalDefectLtOfList listOpt, hcomp2,
    fun δ => hcomp2.comp Computable.id (Computable.const δ), fun p δ => ?_⟩
  rcases hlist_spec p with ⟨_, hmem, huniq⟩
  simp only [hasAtypicalDefectLtOfList, hasAtypicalDefectLtList, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, hlt⟩
    obtain ⟨hopt, hdef, _⟩ := hmem e he
    exact ⟨C.evalSubvariety e.1, hopt, by rw [← hdef]; exact hlt⟩
  · rintro ⟨Z, hopt, hlt⟩
    obtain ⟨e, ⟨he, rfl⟩, _⟩ := huniq Z hopt
    obtain ⟨_, hdef, _⟩ := hmem e he
    exact ⟨e, he, by rw [hdef]; exact hlt⟩

/-- **Computable Minimal-Defect Procedure (`minDefect_computable`)**:
Assuming `OAI.ComputableOptimalListing`, there exists a `Computable` function
`minDefect : FormulaCode → Option ℕ` computing `min_{Z ∈ Opt(X_p)} defect Z`. -/
theorem minDefect_computable (M : MixedShimuraModel) (C : MixedShimuraCoding M)
    (hlist : ComputableOptimalListing M C) :
    ∃ minDefect : C.FormulaCode → Option ℕ, Computable minDefect ∧
      ∀ p : C.FormulaCode,
        (minDefect p = none ↔ M.Opt (C.evalFormula p) = ∅) ∧
        (∀ m : ℕ, minDefect p = some m ↔
          (∃ Z ∈ M.Opt (C.evalFormula p), M.defect Z = m) ∧
          (∀ Z ∈ M.Opt (C.evalFormula p), m ≤ M.defect Z)) := by
  rcases hlist with ⟨listOpt, hlist_comp, hlist_spec⟩
  refine ⟨minDefectOfList listOpt, minDefectOfList_computable hlist_comp, fun p => ?_⟩
  rcases hlist_spec p with ⟨_, hmem, huniq⟩
  constructor
  · rw [minDefectOfList, minDefectList_eq_none_iff]
    constructor
    · intro hnil
      ext Z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hopt
      obtain ⟨e, ⟨he, _⟩, _⟩ := huniq Z hopt
      rw [hnil] at he
      simp at he
    · intro hemp
      cases hL : listOpt p with
      | nil => rfl
      | cons e es =>
        exfalso
        have he : e ∈ listOpt p := by rw [hL]; exact List.mem_cons_self
        have hopt : C.evalSubvariety e.1 ∈ M.Opt (C.evalFormula p) := (hmem e he).1
        rw [hemp] at hopt
        exact hopt
  · intro m
    rw [minDefectOfList, minDefectList_eq_some_iff]
    constructor
    · rintro ⟨⟨e, he, heq⟩, hle⟩
      obtain ⟨hopt, hdef, _⟩ := hmem e he
      refine ⟨⟨C.evalSubvariety e.1, hopt, by rw [← hdef, heq]⟩, fun Z hZ => ?_⟩
      obtain ⟨e', ⟨he', rfl⟩, _⟩ := huniq Z hZ
      obtain ⟨_, hdef', _⟩ := hmem e' he'
      rw [← hdef']
      exact hle e' he'
    · rintro ⟨⟨Z, hZ, hdefZ⟩, hle⟩
      obtain ⟨e, ⟨he, rfl⟩, _⟩ := huniq Z hZ
      obtain ⟨_, hdef, _⟩ := hmem e he
      refine ⟨⟨e, he, by rw [hdef, hdefZ]⟩, fun e' he' => ?_⟩
      obtain ⟨hopt', hdef', _⟩ := hmem e' he'
      rw [hdef']
      exact hle (C.evalSubvariety e'.1) hopt'

end

end ComputableDecisionProcedures

end TensorConsequences.MixedShimuraDecidability
