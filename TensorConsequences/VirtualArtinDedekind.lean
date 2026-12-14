module

public import Mathlib

/-!
# Virtual Artin L-Functions, Unconditional Off-Line Dedekind Conjecture, Monomial Holomorphy,
# and Logarithmic Derivatives (Family 384: `HeckeArtin.lean`)

Conditional on OpenAI's Family 384 `HeckeArtin.lean` interface (`OAI.HeckeArtinPackage`),
we formalize four major consequences in the analytic theory of Artin and Dedekind `L`-functions:

1. **Part 1 — Virtual Artin `L`-Function Group Homomorphism
   (`virtualArtinL_hom`, `virtualArtinL_regularOffCriticalLine`):**
   We construct the Grothendieck group `VirtualRep G` of finite-dimensional complex representations
   of a finite group `G`, prove direct-sum multiplicativity and isomorphism invariance of
   `artinL` on `1 < Re(s)` directly from the local Euler-factor block-diagonal determinant
   (`LinearMap.det_prodMap`, `LinearMap.det_conj`) and `HasProd.mul`, extend them across
   `0 < Re(s)` via the meromorphic identity principle to all of `offCriticalLine`, and deduce
   that `χ ↦ L_S(·, χ)` defines a group homomorphism `R(G) → Oˣ(Ω_off)` into holomorphic
   nonvanishing functions on `offCriticalLine`.

2. **Part 2 — Unconditional Off-Line Dedekind Conjecture for ALL Finite Extensions
   (`permRep_iso_trivial_add_compl`, `dedekind_quotient_regularOffCriticalLine`):**
   For any finite extension `K ⊆ E` of number fields (Galois or non-Galois!), embedding `E` into
   its Galois closure `F/K` with `G = Gal(F/K)` and `H = Gal(F/E)`, we construct an explicit
   averaging projection `1/|G| ∑ g` splitting the permutation representation
   `ℂ[G/H] ≅ Ind_H^G 1` as `1 ⊕ ρ_{E/K}`, and deduce that `ζ_E(s) / ζ_K(s) = L(s, ρ_{E/K})`
   is holomorphic and nonvanishing on all of `offCriticalLine`.

3. **Part 3 — Full-Strip Artin Holomorphy for Monomial Representations
   (`monomial_artinL_analyticOn_criticalStrip`, `monomial_artinL_zeros_on_criticalLine`):**
   For any representation `ρ` decomposing as a finite direct sum of induced `1`-dimensional
   characters, `artinL S ρ` is analytic on the entire critical strip `{0 < Re(s) < 1}`
   (including on the critical line `Re(s) = 1/2`), and all of its zeros in `criticalStrip`
   lie on `Re(s) = 1/2`.

4. **Part 4 — Holomorphic Continuation of the Artin Logarithmic Derivative
   (`artinLogDeriv_analyticOn_gt_half`):**
   For every finite-dimensional representation `ρ`, the logarithmic derivative
   `- deriv (artinL S ρ) s / artinL S ρ s` is analytic on `{1/2 < Re(s) < 1} ∪ {Re(s) > 1}`.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.VirtualArtinDedekind

open Complex Filter Topology Set
open IsDedekindDomain NumberField
open scoped Pointwise

/-! ## Section 1: Analytic Domains, Regularity, and Meromorphic Identity Principle -/

section AnalyticDomains

/-- The off-line critical strip `{s : ℂ | 0 < Re(s) < 1 ∧ Re(s) ≠ 1/2}`. -/
def offCriticalLine : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ s.re ≠ 1 / 2}

/-- The open critical strip `{s : ℂ | 0 < Re(s) < 1}`. -/
def criticalStrip : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}

/-- The half-plane of absolute Euler-product convergence `{s : ℂ | 1 < Re(s)}`. -/
def halfPlaneGtOne : Set ℂ := {s : ℂ | 1 < s.re}

/-- The open right half-plane `{s : ℂ | 0 < Re(s)}`. -/
def rightHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

/-- The half-plane `{s : ℂ | 1/2 < Re(s)}`. -/
def halfPlaneGtHalf : Set ℂ := {s : ℂ | 1 / 2 < s.re}

/-- The off-line right-half-strip union `{1/2 < Re(s) < 1} ∪ {Re(s) > 1}`. -/
def rightOfHalfOffLine : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.re < 1} ∪ halfPlaneGtOne

/-- A complex function is regular off the critical line if it is analytic and nonvanishing on
`offCriticalLine`. -/
def RegularOffCriticalLine (L : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ L offCriticalLine ∧ ∀ s ∈ offCriticalLine, L s ≠ 0

lemma isOpen_offCriticalLine : IsOpen offCriticalLine := by
  have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {s : ℂ | s.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {s : ℂ | s.re ≠ (1 / 2 : ℝ)} :=
    isOpen_ne.preimage Complex.continuous_re
  exact h1.inter (h2.inter h3)

lemma isOpen_criticalStrip : IsOpen criticalStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma isOpen_halfPlaneGtOne : IsOpen halfPlaneGtOne :=
  isOpen_lt continuous_const Complex.continuous_re

lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

lemma isOpen_rightOfHalfOffLine : IsOpen rightOfHalfOffLine :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).union isOpen_halfPlaneGtOne

lemma offCriticalLine_subset_criticalStrip : offCriticalLine ⊆ criticalStrip :=
  fun _ hs => ⟨hs.1, hs.2.1⟩

lemma offCriticalLine_subset_rightHalfPlane : offCriticalLine ⊆ rightHalfPlane :=
  fun _ hs => hs.1

lemma criticalStrip_subset_rightHalfPlane : criticalStrip ⊆ rightHalfPlane :=
  fun _ hs => hs.1

lemma halfPlaneGtOne_subset_rightHalfPlane : halfPlaneGtOne ⊆ rightHalfPlane :=
  fun _ hs => show 0 < _ from lt_trans zero_lt_one hs

lemma rightOfHalfOffLine_subset_union :
    rightOfHalfOffLine ⊆ offCriticalLine ∪ halfPlaneGtOne := by
  rintro s (⟨hs1, hs2⟩ | hs)
  · left
    exact ⟨lt_trans (by norm_num) hs1, hs2, ne_of_gt hs1⟩
  · right
    exact hs

lemma two_mem_halfPlaneGtOne : (2 : ℂ) ∈ halfPlaneGtOne := by
  simp [halfPlaneGtOne]

lemma convex_rightHalfPlane : Convex ℝ rightHalfPlane := by
  intro x hx y hy a b ha hb hab
  simp only [rightHalfPlane, Set.mem_ofPred_eq, smul_re, smul_eq_mul, add_re] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · have : 0 < a * x.re := mul_pos ha_pos hx
    have : 0 ≤ b * y.re := mul_nonneg hb (le_of_lt hy)
    linarith

lemma isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  convex_rightHalfPlane.isPreconnected

/-- **Meromorphic Identity Principle on `{Re(s) > 0}`**:
if two functions are meromorphic on `rightHalfPlane` and agree on `halfPlaneGtOne`,
then they agree on a punctured neighborhood of every point of `rightHalfPlane`. -/
theorem meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_halfPlaneGtOne {f g : ℂ → ℂ}
    (hf : MeromorphicOn f rightHalfPlane) (hg : MeromorphicOn g rightHalfPlane)
    (hfg : Set.EqOn f g halfPlaneGtOne) :
    ∀ x ∈ rightHalfPlane, f =ᶠ[𝓝[≠] x] g := by
  let W : Set ℂ := {x ∈ rightHalfPlane | f =ᶠ[𝓝[≠] x] g}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hx, hfx⟩
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hfx)
    refine ⟨U ∩ rightHalfPlane, ?_, hU_open.inter isOpen_rightHalfPlane, ⟨hxU, hx⟩⟩
    rintro y ⟨hyU, hyR⟩
    refine ⟨hyR, ?_⟩
    by_cases hyx : y = x
    · subst hyx
      exact hfx
    · refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [(hU_open.mem_nhds hyU), eventually_ne_nhds hyx] with z hzU hzx _
      exact hU_sub hzU hzx
  have h2W : (2 : ℂ) ∈ W := by
    refine ⟨halfPlaneGtOne_subset_rightHalfPlane two_mem_halfPlaneGtOne, ?_⟩
    exact eventually_nhdsWithin_of_eventually_nhds
      (Filter.eventually_of_mem (isOpen_halfPlaneGtOne.mem_nhds two_mem_halfPlaneGtOne) hfg)
  have hW_closed : closure W ∩ rightHalfPlane ⊆ W := by
    rintro x ⟨hx_cl, hx_R⟩
    by_contra hxW
    have hfreq : ∃ᶠ z in 𝓝[≠] x, f z = g z := by
      rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
      intro U hU
      obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU
      obtain ⟨y, hyV, hyW⟩ := mem_closure_iff_nhds.mp hx_cl V (hV_open.mem_nhds hxV)
      have hyx : y ≠ x := fun h => hxW (h ▸ hyW)
      have hU_nhds : U \ {x} ∈ 𝓝 y :=
        Filter.mem_of_superset ((hV_open.sdiff isClosed_singleton).mem_nhds ⟨hyV, hyx⟩)
          (Set.sdiff_subset_sdiff_left hVU)
      have hy_eq : f =ᶠ[𝓝[≠] y] g := hyW.2
      have h_ev : ∃ᶠ z in 𝓝[≠] y, f z = g z ∧ z ∈ U \ {x} :=
        (hy_eq.and (eventually_nhdsWithin_of_eventually_nhds hU_nhds)).frequently
      obtain ⟨z, hzf, hzU, hzx⟩ := h_ev.exists
      exact ⟨z, hzU, hzf, hzx⟩
    exact hxW ⟨hx_R, ((hf x hx_R).frequently_eq_iff_eventuallyEq (hg x hx_R)).mp hfreq⟩
  have h_sub : rightHalfPlane ⊆ W :=
    isPreconnected_rightHalfPlane.subset_of_closure_inter_subset hW_open
      ⟨2, halfPlaneGtOne_subset_rightHalfPlane two_mem_halfPlaneGtOne, h2W⟩ hW_closed
  exact fun x hx => (h_sub hx).2

/-- Two functions meromorphic on `rightHalfPlane` that agree on `halfPlaneGtOne` agree at every
point of `rightHalfPlane` where both are analytic. -/
theorem eq_of_meromorphicOn_of_eqOn_halfPlaneGtOne {f g : ℂ → ℂ}
    (hf : MeromorphicOn f rightHalfPlane) (hg : MeromorphicOn g rightHalfPlane)
    (hfg : Set.EqOn f g halfPlaneGtOne) {x : ℂ} (hx : x ∈ rightHalfPlane)
    (hf_an : AnalyticAt ℂ f x) (hg_an : AnalyticAt ℂ g x) : f x = g x := by
  have hne := meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_halfPlaneGtOne hf hg hfg x hx
  have htend_f : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
    hf_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_g : Tendsto g (𝓝[≠] x) (𝓝 (g x)) :=
    hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (htend_f.congr' hne) htend_g

/-- If `f` is meromorphic in normal form on `rightHalfPlane`, `g` is meromorphic on `rightHalfPlane`,
`f = g` on `halfPlaneGtOne`, and `g` is analytic at `x ∈ rightHalfPlane`, then `f =ᶠ[𝓝 x] g`,
so `f` is analytic at `x` and `f x = g x`. -/
theorem analyticAt_and_eq_of_meromorphicNFOn_of_eqOn_halfPlaneGtOne {f g : ℂ → ℂ}
    (hf : MeromorphicNFOn f rightHalfPlane) (hg : MeromorphicOn g rightHalfPlane)
    (hfg : Set.EqOn f g halfPlaneGtOne) {x : ℂ} (hx : x ∈ rightHalfPlane)
    (hg_an : AnalyticAt ℂ g x) :
    AnalyticAt ℂ f x ∧ f x = g x := by
  have hne := meromorphicOn_eventuallyEq_nhdsNE_of_eqOn_halfPlaneGtOne
    hf.meromorphicOn hg hfg x hx
  have hev : f =ᶠ[𝓝 x] g :=
    ((hf hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg_an.meromorphicNFAt).mp hne
  exact ⟨(analyticAt_congr hev).mpr hg_an, hev.eq_of_nhds⟩

end AnalyticDomains

/-! ## Section 2: Finite-Dimensional Complex Representations and Grothendieck Group `VirtualRep G` -/

section Representations

/-- A finite-dimensional complex representation of a group `G`. -/
structure FinDimRep (G : Type) [Group G] where
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module ℂ V]
  [finiteDimensional : FiniteDimensional ℂ V]
  rep : Representation ℂ G V

attribute [instance] FinDimRep.addCommGroup FinDimRep.module FinDimRep.finiteDimensional

namespace FinDimRep

variable {G : Type} [Group G]

/-- The zero-dimensional representation of `G`. -/
def zero (G : Type) [Group G] : FinDimRep G where
  V := Fin 0 → ℂ
  rep := 1

/-- The `1`-dimensional trivial representation of `G`. -/
def trivial (G : Type) [Group G] : FinDimRep G where
  V := ℂ
  rep := 1

/-- The `1`-dimensional representation attached to a character `ψ : G →* ℂˣ`. -/
def ofChar (G : Type) [Group G] (ψ : G →* ℂˣ) : FinDimRep G where
  V := ℂ
  rep := {
    toFun := fun g => (ψ g : ℂ) • LinearMap.id
    map_one' := by ext; simp
    map_mul' := fun g₁ g₂ => by ext; simp [mul_comm]
  }

/-- Direct sum of two finite-dimensional representations of `G`. -/
def directSum (ρ₁ ρ₂ : FinDimRep G) : FinDimRep G where
  V := ρ₁.V × ρ₂.V
  rep := {
    toFun := fun g => LinearMap.prodMap (ρ₁.rep g) (ρ₂.rep g)
    map_one' := by ext <;> simp
    map_mul' := fun g₁ g₂ => by ext <;> simp
  }

/-- Finite direct sum of an indexed family `Fin n → FinDimRep G`. -/
def finDirectSum : ∀ {n : ℕ}, (Fin n → FinDimRep G) → FinDimRep G
  | 0, _ => zero G
  | _ + 1, f => (f 0).directSum (finDirectSum (fun i => f i.succ))

/-- Equivariant isomorphism between two finite-dimensional representations of `G`. -/
structure Iso (ρ₁ ρ₂ : FinDimRep G) where
  toLinearEquiv : ρ₁.V ≃ₗ[ℂ] ρ₂.V
  intertwines' : ∀ (g : G) (v : ρ₁.V), toLinearEquiv (ρ₁.rep g v) = ρ₂.rep g (toLinearEquiv v)

namespace Iso

def refl (ρ : FinDimRep G) : Iso ρ ρ where
  toLinearEquiv := LinearEquiv.refl ℂ ρ.V
  intertwines' _ _ := rfl

def symm {ρ₁ ρ₂ : FinDimRep G} (e : Iso ρ₁ ρ₂) : Iso ρ₂ ρ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  intertwines' g v := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, e.intertwines', e.toLinearEquiv.apply_symm_apply]

def trans {ρ₁ ρ₂ ρ₃ : FinDimRep G} (e₁ : Iso ρ₁ ρ₂) (e₂ : Iso ρ₂ ρ₃) : Iso ρ₁ ρ₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  intertwines' g v := by
    simp [e₁.intertwines', e₂.intertwines']

def directSumCongr {ρ₁ ρ₂ σ₁ σ₂ : FinDimRep G} (e₁ : Iso ρ₁ ρ₂) (e₂ : Iso σ₁ σ₂) :
    Iso (ρ₁.directSum σ₁) (ρ₂.directSum σ₂) where
  toLinearEquiv := LinearEquiv.prodCongr e₁.toLinearEquiv e₂.toLinearEquiv
  intertwines' g v := by
    apply Prod.ext
    · exact e₁.intertwines' g v.1
    · exact e₂.intertwines' g v.2

def directSumAssoc (ρ₁ ρ₂ ρ₃ : FinDimRep G) :
    Iso ((ρ₁.directSum ρ₂).directSum ρ₃) (ρ₁.directSum (ρ₂.directSum ρ₃)) where
  toLinearEquiv := LinearEquiv.prodAssoc ℂ ρ₁.V ρ₂.V ρ₃.V
  intertwines' _ _ := rfl

def directSumComm (ρ₁ ρ₂ : FinDimRep G) :
    Iso (ρ₁.directSum ρ₂) (ρ₂.directSum ρ₁) where
  toLinearEquiv := LinearEquiv.prodComm ℂ ρ₁.V ρ₂.V
  intertwines' _ _ := rfl

def zeroDirectSum (ρ : FinDimRep G) : Iso ((zero G).directSum ρ) ρ where
  toLinearEquiv := {
    toFun := fun x => x.2
    invFun := fun y => (0, y)
    left_inv := fun ⟨x, y⟩ => by
      apply Prod.ext
      · funext i; exact Fin.elim0 i
      · rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  intertwines' _ _ := rfl

def directSumZero (ρ : FinDimRep G) : Iso (ρ.directSum (zero G)) ρ :=
  (directSumComm ρ (zero G)).trans (zeroDirectSum ρ)

end Iso

/-- Equivalence relation defining the Grothendieck group `R(G)` on pairs of representations:
`(ρ₁, ρ₂) ~ (σ₁, σ₂) ↔ ∃ τ, Iso (ρ₁ ⊕ σ₂ ⊕ τ) (σ₁ ⊕ ρ₂ ⊕ τ)`. -/
def virtualRel (G : Type) [Group G] (p q : FinDimRep G × FinDimRep G) : Prop :=
  ∃ τ : FinDimRep G, Nonempty (Iso ((p.1.directSum q.2).directSum τ) ((q.1.directSum p.2).directSum τ))

lemma virtualRel_equivalence (G : Type) [Group G] : Equivalence (virtualRel G) where
  refl p := ⟨zero G, ⟨Iso.refl _⟩⟩
  symm := fun ⟨τ, ⟨e⟩⟩ => ⟨τ, ⟨e.symm⟩⟩
  trans := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ ⟨τ₁, ⟨e₁⟩⟩ ⟨τ₂, ⟨e₂⟩⟩
    refine ⟨((b₁.directSum b₂).directSum τ₁).directSum τ₂, ⟨?_⟩⟩
    -- Rearrange `((a₁ ⊕ c₂) ⊕ (b₁ ⊕ b₂ ⊕ τ₁ ⊕ τ₂))` into `((a₁ ⊕ b₂ ⊕ τ₁) ⊕ (b₁ ⊕ c₂ ⊕ τ₂))`,
    -- apply `e₁ ⊕ e₂`, and rearrange back.
    have step1 : Iso (((a₁.directSum c₂).directSum (((b₁.directSum b₂).directSum τ₁).directSum τ₂)))
        (((a₁.directSum b₂).directSum τ₁).directSum ((b₁.directSum c₂).directSum τ₂)) :=
      { toLinearEquiv :=
          { toFun := fun ⟨⟨x₁, y₂⟩, ⟨⟨⟨u₁, u₂⟩, t₁⟩, t₂⟩⟩ => ⟨⟨⟨x₁, u₂⟩, t₁⟩, ⟨⟨u₁, y₂⟩, t₂⟩⟩
            invFun := fun ⟨⟨⟨x₁, u₂⟩, t₁⟩, ⟨⟨u₁, y₂⟩, t₂⟩⟩ => ⟨⟨x₁, y₂⟩, ⟨⟨⟨u₁, u₂⟩, t₁⟩, t₂⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        intertwines' := fun _ _ => rfl }
    have step2 : Iso (((b₁.directSum a₂).directSum τ₁).directSum ((c₁.directSum b₂).directSum τ₂))
        (((c₁.directSum a₂).directSum (((b₁.directSum b₂).directSum τ₁).directSum τ₂))) :=
      { toLinearEquiv :=
          { toFun := fun ⟨⟨⟨u₁, y₂⟩, t₁⟩, ⟨⟨z₁, u₂⟩, t₂⟩⟩ => ⟨⟨z₁, y₂⟩, ⟨⟨⟨u₁, u₂⟩, t₁⟩, t₂⟩⟩
            invFun := fun ⟨⟨z₁, y₂⟩, ⟨⟨⟨u₁, u₂⟩, t₁⟩, t₂⟩⟩ => ⟨⟨⟨u₁, y₂⟩, t₁⟩, ⟨⟨z₁, u₂⟩, t₂⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        intertwines' := fun _ _ => rfl }
    exact (step1.trans (Iso.directSumCongr e₁ e₂)).trans step2

def virtualSetoid (G : Type) [Group G] : Setoid (FinDimRep G × FinDimRep G) where
  r := virtualRel G
  iseqv := virtualRel_equivalence G

end FinDimRep

/-- The Grothendieck group (representation ring additive group) `R(G)` of virtual finite-dimensional
complex representations of `G`. -/
def VirtualRep (G : Type) [Group G] : Type 1 :=
  Quotient (FinDimRep.virtualSetoid G)

namespace VirtualRep

variable {G : Type} [Group G]

/-- Embed a genuine representation `ρ` into `VirtualRep G`. -/
def ofRep (ρ : FinDimRep G) : VirtualRep G :=
  ⟦(ρ, FinDimRep.zero G)⟧

def addAux (p q : FinDimRep G × FinDimRep G) : VirtualRep G :=
  ⟦(p.1.directSum q.1, p.2.directSum q.2)⟧

lemma addAux_respects {p₁ p₂ q₁ q₂ : FinDimRep G × FinDimRep G}
    (hp : FinDimRep.virtualRel G p₁ p₂) (hq : FinDimRep.virtualRel G q₁ q₂) :
    FinDimRep.virtualRel G (p₁.1.directSum q₁.1, p₁.2.directSum q₁.2)
      (p₂.1.directSum q₂.1, p₂.2.directSum q₂.2) := by
  obtain ⟨τ₁, ⟨e₁⟩⟩ := hp
  obtain ⟨τ₂, ⟨e₂⟩⟩ := hq
  refine ⟨τ₁.directSum τ₂, ⟨?_⟩⟩
  have step1 : FinDimRep.Iso
      (((p₁.1.directSum q₁.1).directSum (p₂.2.directSum q₂.2)).directSum (τ₁.directSum τ₂))
      (((p₁.1.directSum p₂.2).directSum τ₁).directSum ((q₁.1.directSum q₂.2).directSum τ₂)) :=
    { toLinearEquiv :=
        { toFun := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨t₁, t₂⟩⟩ => ⟨⟨⟨a, c⟩, t₁⟩, ⟨⟨b, d⟩, t₂⟩⟩
          invFun := fun ⟨⟨⟨a, c⟩, t₁⟩, ⟨⟨b, d⟩, t₂⟩⟩ => ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨t₁, t₂⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      intertwines' := fun _ _ => rfl }
  have step2 : FinDimRep.Iso
      (((p₂.1.directSum p₁.2).directSum τ₁).directSum ((q₂.1.directSum q₁.2).directSum τ₂))
      (((p₂.1.directSum q₂.1).directSum (p₁.2.directSum q₁.2)).directSum (τ₁.directSum τ₂)) :=
    { toLinearEquiv :=
        { toFun := fun ⟨⟨⟨a, c⟩, t₁⟩, ⟨⟨b, d⟩, t₂⟩⟩ => ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨t₁, t₂⟩⟩
          invFun := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨t₁, t₂⟩⟩ => ⟨⟨⟨a, c⟩, t₁⟩, ⟨⟨b, d⟩, t₂⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      intertwines' := fun _ _ => rfl }
  exact (step1.trans (FinDimRep.Iso.directSumCongr e₁ e₂)).trans step2

def negAux (p : FinDimRep G × FinDimRep G) : VirtualRep G :=
  ⟦(p.2, p.1)⟧

lemma negAux_respects {p₁ p₂ : FinDimRep G × FinDimRep G}
    (hp : FinDimRep.virtualRel G p₁ p₂) :
    FinDimRep.virtualRel G (p₁.2, p₁.1) (p₂.2, p₂.1) := by
  obtain ⟨τ, ⟨e⟩⟩ := hp
  refine ⟨τ, ⟨?_⟩⟩
  have s1 : FinDimRep.Iso ((p₁.2.directSum p₂.1).directSum τ)
      ((p₂.1.directSum p₁.2).directSum τ) :=
    FinDimRep.Iso.directSumCongr (FinDimRep.Iso.directSumComm _ _) (FinDimRep.Iso.refl _)
  have s2 : FinDimRep.Iso ((p₁.1.directSum p₂.2).directSum τ)
      ((p₂.2.directSum p₁.1).directSum τ) :=
    FinDimRep.Iso.directSumCongr (FinDimRep.Iso.directSumComm _ _) (FinDimRep.Iso.refl _)
  exact (s1.trans e.symm).trans s2

instance : Zero (VirtualRep G) := ⟨⟦(FinDimRep.zero G, FinDimRep.zero G)⟧⟩

instance : Add (VirtualRep G) :=
  ⟨Quotient.lift₂ addAux (fun _ _ _ _ hp hq => Quotient.sound (addAux_respects hp hq))⟩

instance : Neg (VirtualRep G) :=
  ⟨Quotient.lift negAux (fun _ _ hp => Quotient.sound (negAux_respects hp))⟩

instance : Sub (VirtualRep G) := ⟨fun x y => x + -y⟩

lemma add_assoc_aux (x y z : VirtualRep G) : x + y + z = x + (y + z) := by
  refine Quotient.inductionOn₃ (s₁ := FinDimRep.virtualSetoid G)
    (s₂ := FinDimRep.virtualSetoid G) (s₃ := FinDimRep.virtualSetoid G) x y z fun a b c =>
    Quotient.sound (s := FinDimRep.virtualSetoid G) ?_
  refine ⟨FinDimRep.zero G, ⟨?_⟩⟩
  exact FinDimRep.Iso.directSumCongr
    (FinDimRep.Iso.directSumCongr (FinDimRep.Iso.directSumAssoc _ _ _)
      (FinDimRep.Iso.directSumAssoc _ _ _).symm)
    (FinDimRep.Iso.refl _)

lemma zero_add_aux (x : VirtualRep G) : 0 + x = x := by
  refine Quotient.inductionOn (s := FinDimRep.virtualSetoid G) x fun a =>
    Quotient.sound (s := FinDimRep.virtualSetoid G) ?_
  refine ⟨FinDimRep.zero G, ⟨?_⟩⟩
  exact FinDimRep.Iso.directSumCongr
    (FinDimRep.Iso.directSumCongr (FinDimRep.Iso.zeroDirectSum _)
      (FinDimRep.Iso.zeroDirectSum _).symm)
    (FinDimRep.Iso.refl _)

lemma add_comm_aux (x y : VirtualRep G) : x + y = y + x := by
  refine Quotient.inductionOn₂ (s₁ := FinDimRep.virtualSetoid G)
    (s₂ := FinDimRep.virtualSetoid G) x y fun a b =>
    Quotient.sound (s := FinDimRep.virtualSetoid G) ?_
  refine ⟨FinDimRep.zero G, ⟨?_⟩⟩
  exact FinDimRep.Iso.directSumCongr
    (FinDimRep.Iso.directSumCongr (FinDimRep.Iso.directSumComm _ _)
      (FinDimRep.Iso.directSumComm _ _))
    (FinDimRep.Iso.refl _)

lemma add_zero_aux (x : VirtualRep G) : x + 0 = x := by
  rw [add_comm_aux, zero_add_aux]

lemma neg_add_cancel_aux (x : VirtualRep G) : -x + x = 0 := by
  refine Quotient.inductionOn (s := FinDimRep.virtualSetoid G) x fun ⟨a₁, a₂⟩ =>
    Quotient.sound (s := FinDimRep.virtualSetoid G) ?_
  refine ⟨FinDimRep.zero G, ⟨{
    toLinearEquiv :=
      { toFun := fun ⟨⟨⟨y, x⟩, z₁⟩, z₂⟩ => ⟨⟨z₁, ⟨x, y⟩⟩, z₂⟩
        invFun := fun ⟨⟨z₁, ⟨x, y⟩⟩, z₂⟩ => ⟨⟨⟨y, x⟩, z₁⟩, z₂⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    intertwines' := fun _ _ => rfl }⟩⟩

instance : AddCommGroup (VirtualRep G) where
  add := (· + ·)
  add_assoc := add_assoc_aux
  zero := 0
  zero_add := zero_add_aux
  add_zero := add_zero_aux
  neg := (- ·)
  sub := fun x y => x + -y
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel := neg_add_cancel_aux
  add_comm := add_comm_aux
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma mk_eq_ofRep_sub_ofRep (ρ₁ ρ₂ : FinDimRep G) :
    (⟦(ρ₁, ρ₂)⟧ : VirtualRep G) = ofRep ρ₁ - ofRep ρ₂ := by
  apply Quotient.sound (s := FinDimRep.virtualSetoid G)
  refine ⟨FinDimRep.zero G, ⟨{
    toLinearEquiv :=
      { toFun := fun ⟨⟨x, ⟨z₁, y⟩⟩, t⟩ => ⟨⟨⟨x, z₁⟩, y⟩, t⟩
        invFun := fun ⟨⟨⟨x, z₁⟩, y⟩, t⟩ => ⟨⟨x, ⟨z₁, y⟩⟩, t⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    intertwines' := fun _ _ => rfl }⟩⟩

lemma eq_ofRep_sub_ofRep (χ : VirtualRep G) :
    ∃ ρ₁ ρ₂ : FinDimRep G, χ = ofRep ρ₁ - ofRep ρ₂ := by
  refine Quotient.inductionOn (s := FinDimRep.virtualSetoid G) χ fun ⟨ρ₁, ρ₂⟩ =>
    ⟨ρ₁, ρ₂, mk_eq_ofRep_sub_ofRep ρ₁ ρ₂⟩

lemma ofRep_directSum (ρ₁ ρ₂ : FinDimRep G) :
    ofRep (ρ₁.directSum ρ₂) = ofRep ρ₁ + ofRep ρ₂ := by
  apply Quotient.sound (s := FinDimRep.virtualSetoid G)
  refine ⟨FinDimRep.zero G, ⟨{
    toLinearEquiv :=
      { toFun := fun ⟨⟨⟨x, y⟩, ⟨z₁, z₂⟩⟩, t⟩ => ⟨⟨⟨x, y⟩, z₁⟩, t⟩
        invFun := fun ⟨⟨⟨x, y⟩, z₁⟩, t⟩ => ⟨⟨⟨x, y⟩, ⟨z₁, 0⟩⟩, t⟩
        left_inv := fun ⟨⟨⟨x, y⟩, ⟨z₁, z₂⟩⟩, t⟩ =>
          Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => Fin.elim0 i))) rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    intertwines' := fun _ _ => rfl }⟩⟩

lemma ofRep_eq_of_iso {ρ₁ ρ₂ : FinDimRep G} (h : Nonempty (FinDimRep.Iso ρ₁ ρ₂)) :
    ofRep ρ₁ = ofRep ρ₂ := by
  obtain ⟨e⟩ := h
  apply Quotient.sound (s := FinDimRep.virtualSetoid G)
  refine ⟨FinDimRep.zero G, ⟨?_⟩⟩
  exact FinDimRep.Iso.directSumCongr
    (FinDimRep.Iso.directSumCongr e (FinDimRep.Iso.refl _))
    (FinDimRep.Iso.refl _)

end VirtualRep

/-! ### Induced Representations and Permutation Representations -/

section InducedAndPermutation

/-- Underlying vector space of the induced representation `Ind_H^G σ` for a finite group `G`
and subgroup `H ≤ G`: functions `f : G → σ.V` satisfying `f (g * h) = σ.rep h⁻¹ (f g)`. -/
def IndSpace {G : Type} [Group G] (H : Subgroup G) (σ : FinDimRep H) : Submodule ℂ (G → σ.V) where
  carrier := {f : G → σ.V | ∀ (g : G) (h : H), f (g * h) = σ.rep h⁻¹ (f g)}
  add_mem' {f₁ f₂} hf₁ hf₂ g h := by simp [hf₁ g h, hf₂ g h]
  zero_mem' g h := by simp
  smul_mem' c {f} hf g h := by simp [hf g h]

/-- Induced representation `Ind_H^G σ` of `σ : FinDimRep H` to a finite group `G`. -/
def indRep (G : Type) [Group G] [Finite G] (H : Subgroup G) (σ : FinDimRep H) : FinDimRep G where
  V := IndSpace H σ
  rep := {
    toFun := fun g₀ =>
      { toFun := fun f =>
          ⟨fun g => f.1 (g₀⁻¹ * g), fun g h => by
            simpa [mul_assoc] using f.2 (g₀⁻¹ * g) h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    map_one' := by ext f g; simp
    map_mul' := fun g₁ g₂ => by ext f g; simp [mul_assoc] }

/-- Permutation representation `ℂ[G/H]` of `G` acting by left translation on `G ⧸ H → ℂ`. -/
def permRep (G : Type) [Group G] [Finite G] (H : Subgroup G) : FinDimRep G where
  V := G ⧸ H → ℂ
  rep := {
    toFun := fun g₀ =>
      { toFun := fun f x => f (g₀⁻¹ • x)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    map_one' := by ext f x; simp
    map_mul' := fun g₁ g₂ => by ext f x; simp [mul_smul] }

/-- Equivariant isomorphism `ℂ[G/H] ≅ Ind_H^G 1_H`. -/
def permRep_iso_ind_trivial (G : Type) [Group G] [Finite G] (H : Subgroup G) :
    FinDimRep.Iso (permRep G H) (indRep G H (FinDimRep.trivial H)) where
  toLinearEquiv :=
    { toFun := fun f =>
        ⟨fun g => f (g : G ⧸ H), fun g h => by
          change f ((g * h : G) : G ⧸ H) = f (g : G ⧸ H)
          congr 1
          exact QuotientGroup.eq.mpr (by simp [h.2])⟩
      invFun := fun f x => Quotient.liftOn x f.1 (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        have h := f.2 g₁ ⟨g₁⁻¹ * g₂, hmem⟩
        change f.1 (g₁ * (g₁⁻¹ * g₂)) = f.1 g₁ at h
        rw [mul_inv_cancel_left] at h
        exact h.symm)
      left_inv := fun f => by funext x; refine Quotient.inductionOn x fun g => rfl
      right_inv := fun f => by apply Subtype.ext; funext g; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  intertwines' := fun g₀ f => by
    apply Subtype.ext
    funext g
    rfl

/-- Equivariant isomorphism `Ind_G^G 1_G ≅ 1_G`. -/
def ind_top_trivial_iso_trivial (G : Type) [Group G] [Finite G] :
    FinDimRep.Iso (indRep G (⊤ : Subgroup G) (FinDimRep.trivial (⊤ : Subgroup G)))
      (FinDimRep.trivial G) where
  toLinearEquiv :=
    { toFun := fun f => f.1 1
      invFun := fun c => ⟨fun _ => c, fun _ _ => rfl⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext g
        have h := f.2 1 ⟨g, Subgroup.mem_top g⟩
        change f.1 (1 * g) = f.1 1 at h
        rw [one_mul] at h
        exact h.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  intertwines' := fun g₀ f => by
    have h1 := f.2 1 ⟨g₀⁻¹, Subgroup.mem_top g₀⁻¹⟩
    change f.1 (1 * g₀⁻¹) = f.1 1 at h1
    rw [one_mul] at h1
    change f.1 (g₀⁻¹ * 1) = f.1 1
    rw [mul_one]
    exact h1

/-- Explicit `G`-equivariant averaging projection `f ↦ (1 / |G|) ∑ g : G, f (⟦g⟧)` on `ℂ[G/H]`. -/
def permAvgProj (G : Type) [Group G] [Finite G] (H : Subgroup G) : (G ⧸ H → ℂ) →ₗ[ℂ] ℂ :=
  letI := Fintype.ofFinite G
  { toFun := fun f => (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g : G ⧸ H)
    map_add' := fun f₁ f₂ => by simp [Finset.sum_add_distrib, mul_add]
    map_smul' := fun c f => by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
      ring }

lemma permAvgProj_const (G : Type) [Group G] [Finite G] (H : Subgroup G) (c : ℂ) :
    permAvgProj G H (fun _ => c) = c := by
  let _ := Fintype.ofFinite G
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [permAvgProj, Finset.sum_const, nsmul_eq_mul]

lemma permAvgProj_equivariant (G : Type) [Group G] [Finite G] (H : Subgroup G) (g₀ : G)
    (f : G ⧸ H → ℂ) :
    permAvgProj G H ((permRep G H).rep g₀ f) = permAvgProj G H f := by
  let _ := Fintype.ofFinite G
  simp only [permAvgProj, LinearMap.coe_mk, AddHom.coe_mk, permRep]
  congr 1
  refine Fintype.sum_bijective (g₀⁻¹ * ·) (Group.mulLeft_bijective g₀⁻¹) _ _ fun g => ?_
  rfl

/-- The `G`-invariant complement `ker (permAvgProj G H) ≤ ℂ[G/H]` of the trivial subrepresentation. -/
def permCompl (G : Type) [Group G] [Finite G] (H : Subgroup G) : FinDimRep G where
  V := LinearMap.ker (permAvgProj G H)
  finiteDimensional :=
    haveI : FiniteDimensional ℂ (G ⧸ H → ℂ) := inferInstance
    inferInstance
  rep := {
    toFun := fun g₀ =>
      { toFun := fun w => ⟨fun x => w.1 (g₀⁻¹ • x), by
          rw [LinearMap.mem_ker]
          change permAvgProj G H ((permRep G H).rep g₀ w.1) = 0
          rw [permAvgProj_equivariant]
          exact LinearMap.mem_ker.mp w.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    map_one' := by
      ext w x
      simp
    map_mul' := fun g₁ g₂ => by
      ext w x
      simp [mul_smul] }

/-- **Permutation Representation Splitting** via explicit averaging projection `1/|G| ∑ g`:
`ℂ[G/H] ≅ 1 ⊕ ρ_{E/K}` for every subgroup `H ≤ G`. -/
theorem permRep_iso_trivial_add_compl (G : Type) [Group G] [Finite G] (H : Subgroup G) :
    Nonempty (FinDimRep.Iso (permRep G H) ((FinDimRep.trivial G).directSum (permCompl G H))) := by
  refine ⟨{
    toLinearEquiv :=
      ( { toFun := fun f : G ⧸ H → ℂ =>
            (permAvgProj G H f, (⟨f - fun _ : G ⧸ H => permAvgProj G H f, by
              rw [LinearMap.mem_ker, map_sub, permAvgProj_const, sub_self]⟩ :
                LinearMap.ker (permAvgProj G H)))
          invFun := fun p : ℂ × LinearMap.ker (permAvgProj G H) => (fun _ : G ⧸ H => p.1) + p.2.1
          left_inv := fun f => by ext x; simp
          right_inv := fun ⟨c, w⟩ => by
            apply Prod.ext
            · simp [map_add, permAvgProj_const, LinearMap.mem_ker.mp w.2]
            · apply Subtype.ext
              funext x
              simp [map_add, permAvgProj_const, LinearMap.mem_ker.mp w.2]
          map_add' := fun f₁ f₂ => by
            apply Prod.ext
            · simp [map_add]
            · apply Subtype.ext
              funext x
              simp [map_add]
              ring
          map_smul' := fun c f => by
            apply Prod.ext
            · simp [map_smul]
            · apply Subtype.ext
              funext x
              simp [map_smul]
              ring } : (G ⧸ H → ℂ) ≃ₗ[ℂ] (ℂ × LinearMap.ker (permAvgProj G H)) )
    intertwines' := fun g₀ (f : G ⧸ H → ℂ) => by
      apply Prod.ext
      · exact permAvgProj_equivariant G H g₀ f
      · apply Subtype.ext
        funext x
        change ((permRep G H).rep g₀ f x - permAvgProj G H ((permRep G H).rep g₀ f)) =
          ((permRep G H).rep g₀ f x - permAvgProj G H f)
        rw [permAvgProj_equivariant] }⟩

end InducedAndPermutation

end Representations

/-! ## Section 3: Local Euler Factors and `OAI.HeckeArtinPackage` -/

section EulerAndOAI

/-- A `1`-dimensional (unitary/bounded) Hecke character on a number field `E`, recorded by its
local values at finite places of `E`. -/
structure HeckeChar (E : Type) [Field E] [NumberField E] where
  val : HeightOneSpectrum (𝓞 E) → ℂ
  norm_le_one : ∀ v, ‖val v‖ ≤ 1

/-- The trivial Hecke character on `E`. -/
def HeckeChar.trivial (E : Type) [Field E] [NumberField E] : HeckeChar E where
  val _ := 1
  norm_le_one _ := by simp

/-- For a finite Galois extension `F/K` and a finite place `v` of `K`, choose a prime `Q` of `𝓞 F`
lying over `v.asIdeal`. -/
noncomputable def primeOver (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] (v : HeightOneSpectrum (𝓞 K)) :
    {Q : Ideal (𝓞 F) // Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧ Q ≠ ⊥} := by
  have h_exists : ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Q.LiesOver v.asIdeal := by
    have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    obtain ⟨Q, hQmax, hQ_over⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := 𝓞 K) (S := 𝓞 F) v.asIdeal
        (by simp [RingOfIntegers.ker_algebraMap_eq_bot K F])
    exact ⟨Q, hQmax.isPrime, ⟨hQ_over.symm⟩⟩
  refine ⟨h_exists.choose, h_exists.choose_spec.1, h_exists.choose_spec.2, ?_⟩
  intro hbot
  have hunder := h_exists.choose_spec.2.over
  rw [hbot] at hunder
  have hker : (⊥ : Ideal (𝓞 F)).under (𝓞 K) = ⊥ := by
    change Ideal.comap (algebraMap (𝓞 K) (𝓞 F)) ⊥ = ⊥
    exact RingOfIntegers.ker_algebraMap_eq_bot K F
  rw [hker] at hunder
  exact v.ne_bot hunder

@[instance_reducible]
noncomputable def mulSemiringActionGal (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F] :
    MulSemiringAction (F ≃ₐ[K] F) (𝓞 F) :=
  IsIntegralClosure.MulSemiringAction (𝓞 K) K F (𝓞 F)

lemma smulCommClassGal (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F] :
    letI := mulSemiringActionGal K F
    SMulCommClass (F ≃ₐ[K] F) (𝓞 K) (𝓞 F) := by
  let _ := mulSemiringActionGal K F
  refine ⟨fun g a x => ?_⟩
  change galRestrict (𝓞 K) K F (𝓞 F) g (a • x) = a • galRestrict (𝓞 K) K F (𝓞 F) g x
  exact map_smul (galRestrict (𝓞 K) K F (𝓞 F) g) a x

attribute [local instance] mulSemiringActionGal

/-- Local inertia subgroup `I_v ≤ Gal(F/K)` at a chosen prime `Q ∣ v`. -/
noncomputable def localInertia (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) : Subgroup (F ≃ₐ[K] F) :=
  (primeOver K F v).1.inertia (F ≃ₐ[K] F)

/-- Local arithmetic Frobenius element `Frob_v ∈ Gal(F/K)` at a chosen prime `Q ∣ v`. -/
noncomputable def localFrob (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) : F ≃ₐ[K] F :=
  haveI : SMulCommClass (F ≃ₐ[K] F) (𝓞 K) (𝓞 F) := smulCommClassGal K F
  haveI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  haveI : (primeOver K F v).1.IsPrime := (primeOver K F v).2.1
  haveI : Ring.HasFiniteQuotients (𝓞 F) := .of_module_finite ℤ (𝓞 F)
  haveI : Finite (𝓞 F ⧸ (primeOver K F v).1) :=
    Ring.HasFiniteQuotients.finiteQuotient (primeOver K F v).2.2.2
  haveI : Algebra.IsInvariant (𝓞 K) (𝓞 F) (F ≃ₐ[K] F) :=
    Algebra.isInvariant_of_isGalois (𝓞 K) K F (𝓞 F)
  arithFrobAt (𝓞 K) (F ≃ₐ[K] F) (primeOver K F v).1

lemma localFrob_mem_stabilizer (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) :
    localFrob K F v ∈ MulAction.stabilizer (F ≃ₐ[K] F) (primeOver K F v).1 := by
  have : SMulCommClass (F ≃ₐ[K] F) (𝓞 K) (𝓞 F) := smulCommClassGal K F
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have : (primeOver K F v).1.IsPrime := (primeOver K F v).2.1
  have : Ring.HasFiniteQuotients (𝓞 F) := .of_module_finite ℤ (𝓞 F)
  have : Finite (𝓞 F ⧸ (primeOver K F v).1) :=
    Ring.HasFiniteQuotients.finiteQuotient (primeOver K F v).2.2.2
  have : Algebra.IsInvariant (𝓞 K) (𝓞 F) (F ≃ₐ[K] F) :=
    Algebra.isInvariant_of_isGalois (𝓞 K) K F (𝓞 F)
  unfold localFrob
  exact IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) (F ≃ₐ[K] F) (primeOver K F v).1

/-- Subspace `V^{I}` of `I`-invariant vectors for a subgroup `I ≤ G`. -/
def inertiaFixedSubspace {G : Type} [Group G] (ρ : FinDimRep G) (I : Subgroup G) :
    Submodule ℂ ρ.V where
  carrier := {x : ρ.V | ∀ σ ∈ I, ρ.rep σ x = x}
  add_mem' {x y} hx hy σ hσ := by simp [hx σ hσ, hy σ hσ]
  zero_mem' σ _ := by simp
  smul_mem' c {x} hx σ hσ := by simp [hx σ hσ]

lemma inertiaFixedSubspace_frob_invariant (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) (ρ : FinDimRep (F ≃ₐ[K] F)) :
    inertiaFixedSubspace ρ (localInertia K F v) ≤
      (inertiaFixedSubspace ρ (localInertia K F v)).comap (ρ.rep (localFrob K F v)) := by
  intro x hx
  rw [Submodule.mem_comap]
  intro σ hσ
  have hstab := localFrob_mem_stabilizer K F v
  have hconj : (localFrob K F v)⁻¹ * σ * localFrob K F v ∈ localInertia K F v := by
    intro a
    have ha : σ • (localFrob K F v • a) - localFrob K F v • a ∈ (primeOver K F v).1 :=
      hσ (localFrob K F v • a)
    have hmem : (localFrob K F v)⁻¹ • (σ • (localFrob K F v • a) - localFrob K F v • a) ∈
        (localFrob K F v)⁻¹ • (primeOver K F v).1 :=
      Ideal.smul_mem_pointwise_smul _ _ _ ha
    have hstab_inv : (localFrob K F v)⁻¹ ∈ MulAction.stabilizer (F ≃ₐ[K] F) (primeOver K F v).1 :=
      (MulAction.stabilizer (F ≃ₐ[K] F) (primeOver K F v).1).inv_mem hstab
    rw [MulAction.mem_stabilizer_iff.mp hstab_inv] at hmem
    simpa [smul_sub, mul_smul] using hmem
  have h1 := hx ((localFrob K F v)⁻¹ * σ * localFrob K F v) hconj
  calc ρ.rep σ (ρ.rep (localFrob K F v) x)
      = ρ.rep (localFrob K F v * ((localFrob K F v)⁻¹ * σ * localFrob K F v)) x := by
          simp [mul_assoc]
    _ = ρ.rep (localFrob K F v) (ρ.rep ((localFrob K F v)⁻¹ * σ * localFrob K F v) x) := by
          rw [map_mul, mul_apply_eq_comp]
    _ = ρ.rep (localFrob K F v) x := by rw [h1]

/-- Restriction of `ρ(Frob_v)` to the inertia-fixed subspace `V^{I_v}`. -/
noncomputable def localFrobMap (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) (ρ : FinDimRep (F ≃ₐ[K] F)) :
    Module.End ℂ (inertiaFixedSubspace ρ (localInertia K F v)) :=
  (ρ.rep (localFrob K F v)).restrict (inertiaFixedSubspace_frob_invariant K F v ρ)

/-- The local Artin Euler factor `det(I - N(v)^{-s} ρ(Frob_v) | V^{I_v})⁻¹` at a finite place `v`. -/
noncomputable def artinEulerFactor (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) (ρ : FinDimRep (F ≃ₐ[K] F)) (s : ℂ) : ℂ :=
  (LinearMap.det
    (LinearMap.id - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) • localFrobMap K F v ρ))⁻¹

/-- Local Artin Euler factors are invariant under representation isomorphism, proved directly
via `LinearMap.det_conj`. -/
theorem artinEulerFactor_iso {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) {ρ₁ ρ₂ : FinDimRep (F ≃ₐ[K] F)}
    (e : FinDimRep.Iso ρ₁ ρ₂) (s : ℂ) :
    artinEulerFactor K F v ρ₁ s = artinEulerFactor K F v ρ₂ s := by
  unfold artinEulerFactor
  congr 1
  let eqv : inertiaFixedSubspace ρ₁ (localInertia K F v) ≃ₗ[ℂ]
      inertiaFixedSubspace ρ₂ (localInertia K F v) :=
    { toFun := fun ⟨x, hx⟩ => ⟨e.toLinearEquiv x, fun σ hσ => by
        rw [← e.intertwines', hx σ hσ]⟩
      invFun := fun ⟨y, hy⟩ => ⟨e.toLinearEquiv.symm y, fun σ hσ =>
        (e.symm.intertwines' σ y).symm.trans (congrArg e.toLinearEquiv.symm (hy σ hσ))⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp
      right_inv := fun ⟨y, _⟩ => by ext; simp
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hconj :
      (eqv : inertiaFixedSubspace ρ₁ (localInertia K F v) →ₗ[ℂ]
        inertiaFixedSubspace ρ₂ (localInertia K F v)) ∘ₗ
      (LinearMap.id - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) • localFrobMap K F v ρ₁) ∘ₗ
      (eqv.symm : inertiaFixedSubspace ρ₂ (localInertia K F v) →ₗ[ℂ]
        inertiaFixedSubspace ρ₁ (localInertia K F v)) =
      LinearMap.id - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) • localFrobMap K F v ρ₂ := by
    refine LinearMap.ext fun ⟨y, hy⟩ => Subtype.ext ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, localFrobMap, LinearMap.restrict_apply, map_sub, map_smul]
    simp [eqv, e.intertwines']
  rw [← hconj, LinearMap.det_conj]

/-- Local Artin Euler factors are multiplicative on direct sums, proved directly via
block-diagonal determinant `LinearMap.det_prodMap` and `LinearMap.det_conj`. -/
theorem artinEulerFactor_directSum {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (v : HeightOneSpectrum (𝓞 K)) (ρ₁ ρ₂ : FinDimRep (F ≃ₐ[K] F)) (s : ℂ) :
    artinEulerFactor K F v (ρ₁.directSum ρ₂) s =
      artinEulerFactor K F v ρ₁ s * artinEulerFactor K F v ρ₂ s := by
  unfold artinEulerFactor
  rw [← mul_inv]
  congr 1
  let eqv : inertiaFixedSubspace (ρ₁.directSum ρ₂) (localInertia K F v) ≃ₗ[ℂ]
      inertiaFixedSubspace ρ₁ (localInertia K F v) ×
      inertiaFixedSubspace ρ₂ (localInertia K F v) :=
    { toFun := fun ⟨⟨x₁, x₂⟩, hx⟩ =>
        (⟨x₁, fun σ hσ => congrArg Prod.fst (hx σ hσ)⟩,
         ⟨x₂, fun σ hσ => congrArg Prod.snd (hx σ hσ)⟩)
      invFun := fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ =>
        ⟨(x₁, x₂), fun σ hσ => Prod.ext (hx₁ σ hσ) (hx₂ σ hσ)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconj :
      (eqv : inertiaFixedSubspace (ρ₁.directSum ρ₂) (localInertia K F v) →ₗ[ℂ]
        inertiaFixedSubspace ρ₁ (localInertia K F v) ×
        inertiaFixedSubspace ρ₂ (localInertia K F v)) ∘ₗ
      (LinearMap.id - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) •
        localFrobMap K F v (ρ₁.directSum ρ₂)) ∘ₗ
      (eqv.symm : inertiaFixedSubspace ρ₁ (localInertia K F v) ×
        inertiaFixedSubspace ρ₂ (localInertia K F v) →ₗ[ℂ]
        inertiaFixedSubspace (ρ₁.directSum ρ₂) (localInertia K F v)) =
      LinearMap.prodMap
        (LinearMap.id - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) • localFrobMap K F v ρ₁)
        (LinearMap.id - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) • localFrobMap K F v ρ₂) := by
    refine LinearMap.ext fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  rw [← LinearMap.det_prodMap, ← hconj, LinearMap.det_conj]

end EulerAndOAI

namespace OAI

/-- Faithful interface packaging OpenAI's Family 384 `HeckeArtin.lean`
(`exists_artinLFunction` and `exists_heckeLFunction`).

Note that isomorphism invariance and direct-sum multiplicativity of `artinL` are NOT assumed on
`offCriticalLine` (nor even on `halfPlaneGtOne`!): they are proved below from `artinL_hasProd`,
`LinearMap.det_prodMap`, `HasProd.mul`, and the meromorphic identity theorem across `0 < Re(s)`. -/
structure HeckeArtinPackage where
  /-- Artin `L`-function `L_S(s, ρ)` for a Galois extension `F/K`. -/
  artinL :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F],
      Finset (HeightOneSpectrum (𝓞 K)) → FinDimRep (F ≃ₐ[K] F) → ℂ → ℂ
  /-- `artinL` is meromorphic in normal form on `0 < Re(s)`. -/
  artinL_meromorphicNFOn :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F] S ρ,
      MeromorphicNFOn (artinL K F S ρ) rightHalfPlane
  /-- `artinL` is analytic and nonvanishing on `offCriticalLine` (`exists_artinLFunction`). -/
  artinL_regularOffCriticalLine :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F] S ρ,
      RegularOffCriticalLine (artinL K F S ρ)
  /-- `artinL` is analytic and nonvanishing on `1 < Re(s)`. -/
  artinL_analyticOn_halfPlaneGtOne :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F] (_S : Finset (HeightOneSpectrum (𝓞 K)))
      (_ρ : FinDimRep (F ≃ₐ[K] F)),
      AnalyticOnNhd ℂ (artinL K F _S _ρ) halfPlaneGtOne
  artinL_ne_zero_halfPlaneGtOne :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F] S ρ s,
      s ∈ halfPlaneGtOne → artinL K F S ρ s ≠ 0
  /-- Euler product identity for `artinL` on `1 < Re(s)`. -/
  artinL_hasProd :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F] S ρ s,
      s ∈ halfPlaneGtOne →
      HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        artinEulerFactor K F v.1 ρ s) (artinL K F S ρ s)
  /-- `1`-dimensional Hecke `L`-function `L_{S_E}(s, χ)` (`exists_heckeLFunction`). -/
  heckeL :
    ∀ (E : Type) [Field E] [NumberField E],
      Finset (HeightOneSpectrum (𝓞 E)) → HeckeChar E → ℂ → ℂ
  /-- Hecke `L`-functions are analytic on the full critical strip `{0 < Re(s) < 1}`. -/
  heckeL_analyticOn_criticalStrip :
    ∀ (E : Type) [Field E] [NumberField E] S_E χ,
      AnalyticOnNhd ℂ (heckeL E S_E χ) criticalStrip
  /-- Hecke `L`-functions are regular (analytic and nonvanishing) on `offCriticalLine`. -/
  heckeL_regularOffCriticalLine :
    ∀ (E : Type) [Field E] [NumberField E] S_E χ,
      RegularOffCriticalLine (heckeL E S_E χ)
  /-- Hecke `L`-functions are meromorphic on `0 < Re(s)` and analytic, nonvanishing on `1 < Re(s)`. -/
  heckeL_meromorphicOn :
    ∀ (E : Type) [Field E] [NumberField E] S_E χ,
      MeromorphicOn (heckeL E S_E χ) rightHalfPlane
  heckeL_analyticOn_halfPlaneGtOne :
    ∀ (E : Type) [Field E] [NumberField E] (_S_E : Finset (HeightOneSpectrum (𝓞 E)))
      (_χ : HeckeChar E),
      AnalyticOnNhd ℂ (heckeL E _S_E _χ) halfPlaneGtOne
  heckeL_ne_zero_halfPlaneGtOne :
    ∀ (E : Type) [Field E] [NumberField E] S_E χ s,
      s ∈ halfPlaneGtOne → heckeL E S_E χ s ≠ 0
  /-- The trivial Hecke `L`-function agrees with `NumberField.dedekindZeta` on `1 < Re(s)`. -/
  heckeL_trivial_eq_dedekindZeta :
    ∀ (E : Type) [Field E] [NumberField E] s,
      s ∈ halfPlaneGtOne →
      heckeL E ∅ (HeckeChar.trivial E) s = NumberField.dedekindZeta E s
  /-- Artin induction & reciprocity for `1`-dimensional characters on `1 < Re(s)`. -/
  artinL_ind_ofChar_eq_heckeL :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F]
      (S : Finset (HeightOneSpectrum (𝓞 K)))
      (H : Subgroup (F ≃ₐ[K] F)) (ψ : H →* ℂˣ),
      ∃ (S_E : Finset (HeightOneSpectrum (𝓞 (IntermediateField.fixedField H))))
        (χ : HeckeChar (IntermediateField.fixedField H)),
        Set.EqOn
          (artinL K F S (indRep (F ≃ₐ[K] F) H (FinDimRep.ofChar H ψ)))
          (heckeL (IntermediateField.fixedField H) S_E χ)
          halfPlaneGtOne
  /-- Artin induction for the trivial character at `S = ∅` matches `dedekindZeta` on `1 < Re(s)`. -/
  artinL_ind_trivial_eq_dedekindZeta :
    ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F]
      (H : Subgroup (F ≃ₐ[K] F)) (s : ℂ),
      s ∈ halfPlaneGtOne →
      artinL K F ∅ (indRep (F ≃ₐ[K] F) H (FinDimRep.trivial H)) s =
        NumberField.dedekindZeta (IntermediateField.fixedField H) s

end OAI

/-! ## Section 4: Part 1 — Virtual Artin `L`-Function Group Homomorphism -/

section Part1VirtualArtinL

variable (pkg : OAI.HeckeArtinPackage)

lemma artinL_analyticOn_offCriticalLine_union (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ : FinDimRep (F ≃ₐ[K] F)) :
    AnalyticOnNhd ℂ (pkg.artinL K F S ρ) (offCriticalLine ∪ halfPlaneGtOne) := by
  rintro s (hs | hs)
  · exact (pkg.artinL_regularOffCriticalLine K F S ρ).1 s hs
  · exact pkg.artinL_analyticOn_halfPlaneGtOne K F S ρ s hs

lemma artinL_ne_zero_offCriticalLine_union (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ : FinDimRep (F ≃ₐ[K] F))
    {s : ℂ} (hs : s ∈ offCriticalLine ∪ halfPlaneGtOne) :
    pkg.artinL K F S ρ s ≠ 0 := by
  rcases hs with hs | hs
  · exact (pkg.artinL_regularOffCriticalLine K F S ρ).2 s hs
  · exact pkg.artinL_ne_zero_halfPlaneGtOne K F S ρ s hs

/-- Isomorphism invariance of `artinL` on `1 < Re(s)`, proved directly from the Euler product
and `LinearMap.det_conj`. -/
theorem artinL_eq_of_iso_on_halfPlaneGtOne (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {ρ₁ ρ₂ : FinDimRep (F ≃ₐ[K] F)}
    (hiso : Nonempty (FinDimRep.Iso ρ₁ ρ₂)) :
    Set.EqOn (pkg.artinL K F S ρ₁) (pkg.artinL K F S ρ₂) halfPlaneGtOne := by
  obtain ⟨e⟩ := hiso
  intro s hs
  have hp₁ := pkg.artinL_hasProd K F S ρ₁ s hs
  have hp₂ := pkg.artinL_hasProd K F S ρ₂ s hs
  have hcongr : (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} => artinEulerFactor K F v.1 ρ₁ s) =
      (fun v => artinEulerFactor K F v.1 ρ₂ s) := by
    ext v
    exact artinEulerFactor_iso v.1 e s
  rw [hcongr] at hp₁
  exact hp₁.unique hp₂

/-- Direct-sum multiplicativity of `artinL` on `1 < Re(s)`, proved directly from the Euler product,
block-diagonal determinant `LinearMap.det_prodMap`, and `HasProd.mul`. -/
theorem artinL_directSum_on_halfPlaneGtOne (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ₁ ρ₂ : FinDimRep (F ≃ₐ[K] F)) :
    Set.EqOn (pkg.artinL K F S (ρ₁.directSum ρ₂))
      (fun s => pkg.artinL K F S ρ₁ s * pkg.artinL K F S ρ₂ s) halfPlaneGtOne := by
  intro s hs
  have hp₁ := pkg.artinL_hasProd K F S ρ₁ s hs
  have hp₂ := pkg.artinL_hasProd K F S ρ₂ s hs
  have hp₁₂ := pkg.artinL_hasProd K F S (ρ₁.directSum ρ₂) s hs
  have hmul : HasProd
      (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} =>
        artinEulerFactor K F v.1 (ρ₁.directSum ρ₂) s)
      (pkg.artinL K F S ρ₁ s * pkg.artinL K F S ρ₂ s) := by
    convert hp₁.mul hp₂ using 1
    ext v
    exact artinEulerFactor_directSum v.1 ρ₁ ρ₂ s
  exact hp₁₂.unique hmul

/-- Isomorphism invariance of `artinL` on `offCriticalLine ∪ halfPlaneGtOne`, proved via the
meromorphic identity theorem on `0 < Re(s)` (not assumed!). -/
theorem artinL_eq_of_iso_on_offCriticalLine_union (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {ρ₁ ρ₂ : FinDimRep (F ≃ₐ[K] F)}
    (hiso : Nonempty (FinDimRep.Iso ρ₁ ρ₂)) :
    Set.EqOn (pkg.artinL K F S ρ₁) (pkg.artinL K F S ρ₂) (offCriticalLine ∪ halfPlaneGtOne) := by
  intro s hs
  have hsR : s ∈ rightHalfPlane := by
    rcases hs with hs | hs
    · exact offCriticalLine_subset_rightHalfPlane hs
    · exact halfPlaneGtOne_subset_rightHalfPlane hs
  exact eq_of_meromorphicOn_of_eqOn_halfPlaneGtOne
    (pkg.artinL_meromorphicNFOn K F S ρ₁).meromorphicOn
    (pkg.artinL_meromorphicNFOn K F S ρ₂).meromorphicOn
    (artinL_eq_of_iso_on_halfPlaneGtOne pkg K F S hiso)
    hsR
    (artinL_analyticOn_offCriticalLine_union pkg K F S ρ₁ s hs)
    (artinL_analyticOn_offCriticalLine_union pkg K F S ρ₂ s hs)

/-- Direct-sum multiplicativity of `artinL` on `offCriticalLine ∪ halfPlaneGtOne`, proved via the
meromorphic identity theorem on `0 < Re(s)` (not assumed!). -/
theorem artinL_directSum_on_offCriticalLine_union (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ₁ ρ₂ : FinDimRep (F ≃ₐ[K] F)) :
    Set.EqOn (pkg.artinL K F S (ρ₁.directSum ρ₂))
      (fun s => pkg.artinL K F S ρ₁ s * pkg.artinL K F S ρ₂ s)
      (offCriticalLine ∪ halfPlaneGtOne) := by
  intro s hs
  have hsR : s ∈ rightHalfPlane := by
    rcases hs with hs | hs
    · exact offCriticalLine_subset_rightHalfPlane hs
    · exact halfPlaneGtOne_subset_rightHalfPlane hs
  have hg_mero : MeromorphicOn (fun z => pkg.artinL K F S ρ₁ z * pkg.artinL K F S ρ₂ z)
      rightHalfPlane :=
    (pkg.artinL_meromorphicNFOn K F S ρ₁).meromorphicOn.mul
      (pkg.artinL_meromorphicNFOn K F S ρ₂).meromorphicOn
  have hg_an : AnalyticAt ℂ (fun z => pkg.artinL K F S ρ₁ z * pkg.artinL K F S ρ₂ z) s :=
    (artinL_analyticOn_offCriticalLine_union pkg K F S ρ₁ s hs).mul
      (artinL_analyticOn_offCriticalLine_union pkg K F S ρ₂ s hs)
  exact eq_of_meromorphicOn_of_eqOn_halfPlaneGtOne
    (pkg.artinL_meromorphicNFOn K F S (ρ₁.directSum ρ₂)).meromorphicOn
    hg_mero
    (artinL_directSum_on_halfPlaneGtOne pkg K F S ρ₁ ρ₂)
    hsR
    (artinL_analyticOn_offCriticalLine_union pkg K F S (ρ₁.directSum ρ₂) s hs)
    hg_an

/-- Artin `L`-function of a virtual representation `χ ∈ VirtualRep G`, defined via a chosen
representative `(ρ₁, ρ₂)` as `L_S(s, ρ₁) / L_S(s, ρ₂)`. -/
def virtualArtinL (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (χ : VirtualRep (F ≃ₐ[K] F)) (s : ℂ) : ℂ :=
  pkg.artinL K F S χ.out.1 s / pkg.artinL K F S χ.out.2 s

lemma virtualArtinL_eq_div_of_mk (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ₁ ρ₂ : FinDimRep (F ≃ₐ[K] F))
    {s : ℂ} (hs : s ∈ offCriticalLine ∪ halfPlaneGtOne) :
    virtualArtinL pkg K F S ⟦(ρ₁, ρ₂)⟧ s =
      pkg.artinL K F S ρ₁ s / pkg.artinL K F S ρ₂ s := by
  have hrel : FinDimRep.virtualRel (F ≃ₐ[K] F)
      (Quotient.out (s := FinDimRep.virtualSetoid (F ≃ₐ[K] F))
        (⟦(ρ₁, ρ₂)⟧ : VirtualRep (F ≃ₐ[K] F))) (ρ₁, ρ₂) :=
    Quotient.exact (s := FinDimRep.virtualSetoid (F ≃ₐ[K] F)) (Quotient.out_eq _)
  obtain ⟨τ, ⟨e⟩⟩ := hrel
  set σ₁ := (Quotient.out (s := FinDimRep.virtualSetoid (F ≃ₐ[K] F))
    (⟦(ρ₁, ρ₂)⟧ : VirtualRep (F ≃ₐ[K] F))).1
  set σ₂ := (Quotient.out (s := FinDimRep.virtualSetoid (F ≃ₐ[K] F))
    (⟦(ρ₁, ρ₂)⟧ : VirtualRep (F ≃ₐ[K] F))).2
  have heq : pkg.artinL K F S ((σ₁.directSum ρ₂).directSum τ) s =
      pkg.artinL K F S ((ρ₁.directSum σ₂).directSum τ) s :=
    artinL_eq_of_iso_on_offCriticalLine_union pkg K F S ⟨e⟩ hs
  rw [artinL_directSum_on_offCriticalLine_union pkg K F S _ τ hs,
      artinL_directSum_on_offCriticalLine_union pkg K F S _ τ hs] at heq
  dsimp only at heq
  rw [artinL_directSum_on_offCriticalLine_union pkg K F S σ₁ ρ₂ hs,
      artinL_directSum_on_offCriticalLine_union pkg K F S ρ₁ σ₂ hs] at heq
  have hτ : pkg.artinL K F S τ s ≠ 0 := artinL_ne_zero_offCriticalLine_union pkg K F S τ hs
  have hσ₂ : pkg.artinL K F S σ₂ s ≠ 0 := artinL_ne_zero_offCriticalLine_union pkg K F S σ₂ hs
  have hρ₂ : pkg.artinL K F S ρ₂ s ≠ 0 := artinL_ne_zero_offCriticalLine_union pkg K F S ρ₂ hs
  have heq' : pkg.artinL K F S σ₁ s * pkg.artinL K F S ρ₂ s =
      pkg.artinL K F S ρ₁ s * pkg.artinL K F S σ₂ s :=
    mul_right_cancel₀ hτ heq
  change pkg.artinL K F S σ₁ s / pkg.artinL K F S σ₂ s =
    pkg.artinL K F S ρ₁ s / pkg.artinL K F S ρ₂ s
  rw [div_eq_div_iff hσ₂ hρ₂]
  exact heq'

/-- For every virtual representation `χ ∈ VirtualRep G`, `virtualArtinL pkg K F S χ` is
holomorphic and nonvanishing on `offCriticalLine`. -/
theorem virtualArtinL_regularOffCriticalLine (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (χ : VirtualRep (F ≃ₐ[K] F)) :
    RegularOffCriticalLine (virtualArtinL pkg K F S χ) := by
  have h1 := (pkg.artinL_regularOffCriticalLine K F S χ.out.1)
  have h2 := (pkg.artinL_regularOffCriticalLine K F S χ.out.2)
  refine ⟨fun s hs => (h1.1 s hs).div (h2.1 s hs) (h2.2 s hs), ?_⟩
  intro s hs
  exact div_ne_zero (h1.2 s hs) (h2.2 s hs)

theorem virtualArtinL_ofRep (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ : FinDimRep (F ≃ₐ[K] F))
    {s : ℂ} (hs : s ∈ offCriticalLine ∪ halfPlaneGtOne) :
    virtualArtinL pkg K F S (VirtualRep.ofRep ρ) s = pkg.artinL K F S ρ s := by
  rw [VirtualRep.ofRep, virtualArtinL_eq_div_of_mk pkg K F S ρ (FinDimRep.zero _) hs]
  have h0 : pkg.artinL K F S (FinDimRep.zero _) s = 1 := by
    have hmul := artinL_directSum_on_offCriticalLine_union pkg K F S (FinDimRep.zero _) (FinDimRep.zero _) hs
    have hiso := artinL_eq_of_iso_on_offCriticalLine_union pkg K F S
      ⟨FinDimRep.Iso.zeroDirectSum (FinDimRep.zero _)⟩ hs
    have hne := artinL_ne_zero_offCriticalLine_union pkg K F S (FinDimRep.zero _) hs
    rw [hmul] at hiso
    simpa [hne] using mul_right_cancel₀ hne (hiso.trans (one_mul _).symm)
  rw [h0, div_one]

theorem virtualArtinL_zero (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {s : ℂ} (hs : s ∈ offCriticalLine ∪ halfPlaneGtOne) :
    virtualArtinL pkg K F S 0 s = 1 := by
  change virtualArtinL pkg K F S
    (⟦(FinDimRep.zero (F ≃ₐ[K] F), FinDimRep.zero (F ≃ₐ[K] F))⟧ : VirtualRep (F ≃ₐ[K] F)) s = 1
  rw [virtualArtinL_eq_div_of_mk pkg K F S _ _ hs]
  exact div_self (artinL_ne_zero_offCriticalLine_union pkg K F S _ hs)

theorem virtualArtinL_add (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (χ₁ χ₂ : VirtualRep (F ≃ₐ[K] F))
    {s : ℂ} (hs : s ∈ offCriticalLine ∪ halfPlaneGtOne) :
    virtualArtinL pkg K F S (χ₁ + χ₂) s =
      virtualArtinL pkg K F S χ₁ s * virtualArtinL pkg K F S χ₂ s := by
  induction χ₁ using Quotient.inductionOn (s := FinDimRep.virtualSetoid (F ≃ₐ[K] F)) with
  | _ p =>
    induction χ₂ using Quotient.inductionOn (s := FinDimRep.virtualSetoid (F ≃ₐ[K] F)) with
    | _ q =>
      change virtualArtinL pkg K F S
        (⟦(p.1.directSum q.1, p.2.directSum q.2)⟧ : VirtualRep (F ≃ₐ[K] F)) s =
        virtualArtinL pkg K F S (⟦p⟧ : VirtualRep (F ≃ₐ[K] F)) s *
        virtualArtinL pkg K F S (⟦q⟧ : VirtualRep (F ≃ₐ[K] F)) s
      rw [virtualArtinL_eq_div_of_mk pkg K F S (p.1.directSum q.1) (p.2.directSum q.2) hs,
          virtualArtinL_eq_div_of_mk pkg K F S p.1 p.2 hs,
          virtualArtinL_eq_div_of_mk pkg K F S q.1 q.2 hs,
          artinL_directSum_on_offCriticalLine_union pkg K F S p.1 q.1 hs,
          artinL_directSum_on_offCriticalLine_union pkg K F S p.2 q.2 hs,
          div_mul_div_comm]

theorem virtualArtinL_neg (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (χ : VirtualRep (F ≃ₐ[K] F))
    {s : ℂ} (hs : s ∈ offCriticalLine ∪ halfPlaneGtOne) :
    virtualArtinL pkg K F S (-χ) s = (virtualArtinL pkg K F S χ s)⁻¹ := by
  induction χ using Quotient.inductionOn (s := FinDimRep.virtualSetoid (F ≃ₐ[K] F)) with
  | _ p =>
    change virtualArtinL pkg K F S (⟦(p.2, p.1)⟧ : VirtualRep (F ≃ₐ[K] F)) s =
      (virtualArtinL pkg K F S (⟦p⟧ : VirtualRep (F ≃ₐ[K] F)) s)⁻¹
    rw [virtualArtinL_eq_div_of_mk pkg K F S p.2 p.1 hs,
        virtualArtinL_eq_div_of_mk pkg K F S p.1 p.2 hs,
        inv_div]

open scoped Classical in
/-- The group `Oˣ(Ω_off)` of holomorphic nonvanishing functions on `offCriticalLine`. -/
def HolomorphicUnitsOffCriticalLine : Type :=
  { f : offCriticalLine → ℂˣ //
    AnalyticOnNhd ℂ (fun s => if hs : s ∈ offCriticalLine then (f ⟨s, hs⟩ : ℂ) else 0)
      offCriticalLine }

namespace HolomorphicUnitsOffCriticalLine

open scoped Classical in
def extFn (f : offCriticalLine → ℂˣ) (s : ℂ) : ℂ :=
  if hs : s ∈ offCriticalLine then (f ⟨s, hs⟩ : ℂ) else 0

open scoped Classical in
lemma analyticOnNhd_extFn_mul {f g : offCriticalLine → ℂˣ}
    (hf : AnalyticOnNhd ℂ (extFn f) offCriticalLine)
    (hg : AnalyticOnNhd ℂ (extFn g) offCriticalLine) :
    AnalyticOnNhd ℂ (extFn (f * g)) offCriticalLine := by
  intro s hs
  have hev : extFn (f * g) =ᶠ[𝓝 s] fun z => extFn f z * extFn g z := by
    filter_upwards [isOpen_offCriticalLine.mem_nhds hs] with z hz
    simp only [extFn, hz, ↓reduceDIte, Pi.mul_apply, Units.val_mul]
  exact (analyticAt_congr hev).mpr ((hf s hs).mul (hg s hs))

open scoped Classical in
lemma analyticOnNhd_extFn_one :
    AnalyticOnNhd ℂ (extFn (1 : offCriticalLine → ℂˣ)) offCriticalLine := by
  intro s hs
  have hev : extFn (1 : offCriticalLine → ℂˣ) =ᶠ[𝓝 s] fun _ => (1 : ℂ) := by
    filter_upwards [isOpen_offCriticalLine.mem_nhds hs] with z hz
    simp only [extFn, hz, ↓reduceDIte, Pi.one_apply, Units.val_one]
  exact (analyticAt_congr hev).mpr analyticAt_const

open scoped Classical in
lemma analyticOnNhd_extFn_inv {f : offCriticalLine → ℂˣ}
    (hf : AnalyticOnNhd ℂ (extFn f) offCriticalLine) :
    AnalyticOnNhd ℂ (extFn f⁻¹) offCriticalLine := by
  intro s hs
  have hev : extFn f⁻¹ =ᶠ[𝓝 s] fun z => (extFn f z)⁻¹ := by
    filter_upwards [isOpen_offCriticalLine.mem_nhds hs] with z hz
    simp only [extFn, hz, ↓reduceDIte, Pi.inv_apply, Units.val_inv_eq_inv_val]
  have hnz : extFn f s ≠ 0 := by
    simp only [extFn, hs, ↓reduceDIte]
    exact Units.ne_zero _
  exact (analyticAt_congr hev).mpr ((hf s hs).inv hnz)

instance : CommGroup HolomorphicUnitsOffCriticalLine where
  mul f g := ⟨f.1 * g.1, analyticOnNhd_extFn_mul f.2 g.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, analyticOnNhd_extFn_one⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv f := ⟨f.1⁻¹, analyticOnNhd_extFn_inv f.2⟩
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)

@[simp]
lemma coe_apply (f : HolomorphicUnitsOffCriticalLine) (s : offCriticalLine) :
    (f.1 s : ℂ) = f.1 s := rfl

end HolomorphicUnitsOffCriticalLine

open scoped Classical in
/-- **Part 1 Main Theorem**: The virtual Artin `L`-function map `χ ↦ L_S(·, χ)` is a group
homomorphism `R(G) → Oˣ(Ω_off)` into holomorphic nonvanishing functions on `offCriticalLine`. -/
def virtualArtinL_hom (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Multiplicative (VirtualRep (F ≃ₐ[K] F)) →* HolomorphicUnitsOffCriticalLine where
  toFun χ :=
    let χ' : VirtualRep (F ≃ₐ[K] F) := Multiplicative.toAdd χ
    let hreg := virtualArtinL_regularOffCriticalLine pkg K F S χ'
    ⟨fun s => Units.mk0 (virtualArtinL pkg K F S χ' s.1) (hreg.2 s.1 s.2), by
      intro s hs
      have hev : (fun z => if hz : z ∈ offCriticalLine then
          (Units.mk0 (virtualArtinL pkg K F S χ' z) (hreg.2 z hz) : ℂ) else 0) =ᶠ[𝓝 s]
          virtualArtinL pkg K F S χ' := by
        filter_upwards [isOpen_offCriticalLine.mem_nhds hs] with z hz
        simp only [hz, ↓reduceDIte, Units.val_mk0]
      exact (analyticAt_congr hev).mpr (hreg.1 s hs)⟩
  map_one' := by
    apply Subtype.ext
    ext s
    exact virtualArtinL_zero pkg K F S (Or.inl s.2)
  map_mul' x y := by
    apply Subtype.ext
    ext s
    exact virtualArtinL_add pkg K F S (Multiplicative.toAdd x) (Multiplicative.toAdd y) (Or.inl s.2)

lemma virtualArtinL_hom_apply (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (χ : VirtualRep (F ≃ₐ[K] F))
    {s : ℂ} (hs : s ∈ offCriticalLine) :
    ((virtualArtinL_hom pkg K F S (Multiplicative.ofAdd χ)).1 ⟨s, hs⟩ : ℂ) =
      virtualArtinL pkg K F S χ s :=
  rfl

end Part1VirtualArtinL

/-! ## Section 5: Part 2 — Unconditional Off-Line Dedekind Conjecture -/

section Part2DedekindConjecture

variable (pkg : OAI.HeckeArtinPackage)

/-- `NumberField.dedekindZeta` is invariant under field ring isomorphism `E₁ ≃+* E₂`. -/
theorem dedekindZeta_eq_of_ringEquiv {E₁ E₂ : Type} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (e : E₁ ≃+* E₂) (s : ℂ) :
    NumberField.dedekindZeta E₁ s = NumberField.dedekindZeta E₂ s := by
  unfold NumberField.dedekindZeta LSeries
  congr 1
  ext n
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    congr 2
    let eO : 𝓞 E₁ ≃+* 𝓞 E₂ := RingOfIntegers.mapRingEquiv e
    have h_card : Nat.card {I : Ideal (𝓞 E₁) // Ideal.absNorm I = n} =
        Nat.card {J : Ideal (𝓞 E₂) // Ideal.absNorm J = n} := by
      refine Nat.card_congr {
        toFun := fun ⟨I, hI⟩ => ⟨I.map eO.toRingHom, by
          let qEquiv : (𝓞 E₁ ⧸ I) ≃ (𝓞 E₂ ⧸ I.map eO.toRingHom) :=
            { toFun := Ideal.Quotient.lift I
                ((Ideal.Quotient.mk (I.map eO.toRingHom)).comp eO.toRingHom)
                fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
              invFun := Ideal.Quotient.lift (I.map eO.toRingHom)
                ((Ideal.Quotient.mk I).comp eO.symm.toRingHom) fun b hb => by
                  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
                  obtain ⟨a, ha, rfl⟩ :=
                    (Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective).mp hb
                  simpa using ha
              left_inv := fun x => Quotient.inductionOn x fun a => by
                change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk I a)) = _
                rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk,
                  RingHom.comp_apply]
                simp
                rfl
              right_inv := fun y => Quotient.inductionOn y fun b => by
                change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ b)) = _
                rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk,
                  RingHom.comp_apply]
                simp
                rfl }
          rw [Ideal.absNorm_eq_natCard, ← Nat.card_congr qEquiv, ← Ideal.absNorm_eq_natCard, hI]⟩
        invFun := fun ⟨J, hJ⟩ => ⟨J.map eO.symm.toRingHom, by
          let qEquiv : (𝓞 E₂ ⧸ J) ≃ (𝓞 E₁ ⧸ J.map eO.symm.toRingHom) :=
            { toFun := Ideal.Quotient.lift J
                ((Ideal.Quotient.mk (J.map eO.symm.toRingHom)).comp eO.symm.toRingHom)
                fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)
              invFun := Ideal.Quotient.lift (J.map eO.symm.toRingHom)
                ((Ideal.Quotient.mk J).comp eO.toRingHom) fun a ha => by
                  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
                  obtain ⟨b, hb, rfl⟩ :=
                    (Ideal.mem_map_iff_of_surjective eO.symm.toRingHom eO.symm.surjective).mp ha
                  simpa using hb
              left_inv := fun y => Quotient.inductionOn y fun b => by
                change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk J b)) = _
                rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk,
                  RingHom.comp_apply]
                simp
                rfl
              right_inv := fun x => Quotient.inductionOn x fun a => by
                change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ a)) = _
                rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk,
                  RingHom.comp_apply]
                simp
                rfl }
          rw [Ideal.absNorm_eq_natCard, ← Nat.card_congr qEquiv, ← Ideal.absNorm_eq_natCard, hJ]⟩
        left_inv := fun ⟨I, _⟩ => by
          ext1
          dsimp only
          rw [Ideal.map_map]
          have hcomp : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id _ := by
            ext x; simp
          rw [hcomp, Ideal.map_id]
        right_inv := fun ⟨J, _⟩ => by
          ext1
          dsimp only
          rw [Ideal.map_map]
          have hcomp : eO.toRingHom.comp eO.symm.toRingHom = RingHom.id _ := by
            ext y; simp
          rw [hcomp, Ideal.map_id] }
    rw [h_card]

/-- Canonical meromorphic/analytic continuation of `NumberField.dedekindZeta E` given by the
trivial Hecke `L`-function `heckeL E ∅ 1`. -/
def dedekindZetaCont (E : Type) [Field E] [NumberField E] (s : ℂ) : ℂ :=
  pkg.heckeL E ∅ (HeckeChar.trivial E) s

lemma dedekindZetaCont_eq_dedekindZeta (E : Type) [Field E] [NumberField E] :
    Set.EqOn (dedekindZetaCont pkg E) (NumberField.dedekindZeta E) halfPlaneGtOne :=
  fun s hs => pkg.heckeL_trivial_eq_dedekindZeta E s hs

lemma dedekindZetaCont_regularOffCriticalLine (E : Type) [Field E] [NumberField E] :
    RegularOffCriticalLine (dedekindZetaCont pkg E) :=
  pkg.heckeL_regularOffCriticalLine E ∅ (HeckeChar.trivial E)

lemma dedekindZetaCont_analyticOn_criticalStrip (E : Type) [Field E] [NumberField E] :
    AnalyticOnNhd ℂ (dedekindZetaCont pkg E) criticalStrip :=
  pkg.heckeL_analyticOn_criticalStrip E ∅ (HeckeChar.trivial E)

lemma dedekindZetaCont_analyticOn_union (E : Type) [Field E] [NumberField E] :
    AnalyticOnNhd ℂ (dedekindZetaCont pkg E) (offCriticalLine ∪ halfPlaneGtOne) := by
  rintro s (hs | hs)
  · exact (dedekindZetaCont_regularOffCriticalLine pkg E).1 s hs
  · exact pkg.heckeL_analyticOn_halfPlaneGtOne E ∅ (HeckeChar.trivial E) s hs

lemma dedekindZetaCont_ne_zero_union (E : Type) [Field E] [NumberField E]
    {s : ℂ} (hs : s ∈ offCriticalLine ∪ halfPlaneGtOne) :
    dedekindZetaCont pkg E s ≠ 0 := by
  rcases hs with hs | hs
  · exact (dedekindZetaCont_regularOffCriticalLine pkg E).2 s hs
  · exact pkg.heckeL_ne_zero_halfPlaneGtOne E ∅ (HeckeChar.trivial E) s hs

/-- For a tower `K ⊆ E ⊆ F` with `F/K` Galois, let `H = Gal(F/E) ≤ Gal(F/K)` be the fixing
subgroup of the image of `E` in `F`, and `ρ_{E/K} = permCompl (Gal(F/K)) H`. Then
`ζ_E(s) / ζ_K(s) = L(s, ρ_{E/K})` on `offCriticalLine ∪ halfPlaneGtOne`. -/
theorem dedekind_quotient_eq_artinL_of_tower (K E F : Type)
    [Field K] [NumberField K] [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F] [IsGalois K F] :
    let E' : IntermediateField K F := AlgHom.fieldRange (IsScalarTower.toAlgHom K E F)
    let H : Subgroup (F ≃ₐ[K] F) := E'.fixingSubgroup
    Set.EqOn
      (fun s => dedekindZetaCont pkg E s / dedekindZetaCont pkg K s)
      (pkg.artinL K F ∅ (permCompl (F ≃ₐ[K] F) H))
      (offCriticalLine ∪ halfPlaneGtOne) := by
  intro E' H s hs
  have hsR : s ∈ rightHalfPlane := by
    rcases hs with hs | hs
    · exact offCriticalLine_subset_rightHalfPlane hs
    · exact halfPlaneGtOne_subset_rightHalfPlane hs
  -- First establish `dedekindZetaCont pkg E z = dedekindZetaCont pkg K z * artinL K F ∅ (permCompl _ H) z`
  -- on `halfPlaneGtOne`.
  have h_gt1 : Set.EqOn (dedekindZetaCont pkg E)
      (fun z => dedekindZetaCont pkg K z * pkg.artinL K F ∅ (permCompl (F ≃ₐ[K] F) H) z)
      halfPlaneGtOne := by
    intro z hz
    dsimp only
    have hE_eq : dedekindZetaCont pkg E z =
        pkg.artinL K F ∅ (permRep (F ≃ₐ[K] F) H) z := by
      rw [dedekindZetaCont_eq_dedekindZeta pkg E hz]
      have h_iso := artinL_eq_of_iso_on_halfPlaneGtOne pkg K F ∅
        ⟨permRep_iso_ind_trivial (F ≃ₐ[K] F) H⟩ hz
      rw [h_iso, pkg.artinL_ind_trivial_eq_dedekindZeta K F H z hz]
      have hfix : IntermediateField.fixedField H = E' :=
        IsGalois.fixedField_fixingSubgroup E'
      let eE : IntermediateField.fixedField H ≃+* E :=
        ((IntermediateField.equivOfEq hfix).trans
          (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K E F)).symm).toRingEquiv
      exact (dedekindZeta_eq_of_ringEquiv eE z).symm
    have hK_eq : dedekindZetaCont pkg K z =
        pkg.artinL K F ∅ (FinDimRep.trivial (F ≃ₐ[K] F)) z := by
      rw [dedekindZetaCont_eq_dedekindZeta pkg K hz]
      have h_iso := artinL_eq_of_iso_on_halfPlaneGtOne pkg K F ∅
        ⟨(ind_top_trivial_iso_trivial (F ≃ₐ[K] F)).symm⟩ hz
      rw [h_iso, pkg.artinL_ind_trivial_eq_dedekindZeta K F ⊤ z hz]
      have hfix : IntermediateField.fixedField (⊤ : Subgroup (F ≃ₐ[K] F)) = ⊥ := by
        rw [← IntermediateField.fixingSubgroup_bot]
        exact IsGalois.fixedField_fixingSubgroup ⊥
      let eK : IntermediateField.fixedField (⊤ : Subgroup (F ≃ₐ[K] F)) ≃+* K :=
        ((IntermediateField.equivOfEq hfix).trans (IntermediateField.botEquiv K F)).toRingEquiv
      exact (dedekindZeta_eq_of_ringEquiv eK z).symm
    rw [hE_eq, hK_eq]
    have hsplit := artinL_eq_of_iso_on_halfPlaneGtOne pkg K F ∅
      (permRep_iso_trivial_add_compl (F ≃ₐ[K] F) H) hz
    rw [hsplit]
    exact artinL_directSum_on_halfPlaneGtOne pkg K F ∅
      (FinDimRep.trivial (F ≃ₐ[K] F)) (permCompl (F ≃ₐ[K] F) H) hz
  -- Extend from `halfPlaneGtOne` to `offCriticalLine ∪ halfPlaneGtOne` via meromorphic identity.
  have h_prod : dedekindZetaCont pkg E s =
      dedekindZetaCont pkg K s * pkg.artinL K F ∅ (permCompl (F ≃ₐ[K] F) H) s := by
    refine eq_of_meromorphicOn_of_eqOn_halfPlaneGtOne
      (pkg.heckeL_meromorphicOn E ∅ (HeckeChar.trivial E))
      ((pkg.heckeL_meromorphicOn K ∅ (HeckeChar.trivial K)).mul
        (pkg.artinL_meromorphicNFOn K F ∅ (permCompl (F ≃ₐ[K] F) H)).meromorphicOn)
      h_gt1 hsR
      (dedekindZetaCont_analyticOn_union pkg E s hs)
      ((dedekindZetaCont_analyticOn_union pkg K s hs).mul
        (artinL_analyticOn_offCriticalLine_union pkg K F ∅ (permCompl (F ≃ₐ[K] F) H) s hs))
  change dedekindZetaCont pkg E s / dedekindZetaCont pkg K s =
    pkg.artinL K F ∅ (permCompl (F ≃ₐ[K] F) H) s
  rw [h_prod]
  have hK_nz : dedekindZetaCont pkg K s ≠ 0 := dedekindZetaCont_ne_zero_union pkg K hs
  field_simp [hK_nz]

/-- **Part 2 (Tower Version)**: For any tower `K ⊆ E ⊆ F` with `F/K` Galois,
`ζ_E / ζ_K` is holomorphic and nonvanishing on `offCriticalLine`. -/
theorem dedekind_quotient_regularOffCriticalLine_of_tower (K E F : Type)
    [Field K] [NumberField K] [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F] [IsGalois K F] :
    RegularOffCriticalLine (fun s => dedekindZetaCont pkg E s / dedekindZetaCont pkg K s) := by
  let E' : IntermediateField K F := AlgHom.fieldRange (IsScalarTower.toAlgHom K E F)
  let H : Subgroup (F ≃ₐ[K] F) := E'.fixingSubgroup
  have heq := dedekind_quotient_eq_artinL_of_tower pkg K E F
  have hreg := pkg.artinL_regularOffCriticalLine K F ∅ (permCompl (F ≃ₐ[K] F) H)
  refine ⟨?_, ?_⟩
  · intro s hs
    have hev : (fun z => dedekindZetaCont pkg E z / dedekindZetaCont pkg K z) =ᶠ[𝓝 s]
        pkg.artinL K F ∅ (permCompl (F ≃ₐ[K] F) H) := by
      filter_upwards [isOpen_offCriticalLine.mem_nhds hs] with z hz
      exact heq (Or.inl hz)
    exact (analyticAt_congr hev).mpr (hreg.1 s hs)
  · intro s hs
    rw [heq (Or.inl hs)]
    exact hreg.2 s hs

/-- **Part 2 Main Theorem (Unconditional Off-Line Dedekind Conjecture for ALL Finite
Extensions, Including Non-Galois)**:
For ANY finite extension `E / K` of number fields (without assuming `E / K` is Galois!),
embedding `E` into its Galois closure `F = normalClosure K E (AlgebraicClosure E)`,
the Dedekind zeta quotient `ζ_E(s) / ζ_K(s)` equals an Artin `L`-function `L(s, ρ_{E/K})`
on `offCriticalLine ∪ halfPlaneGtOne` and is holomorphic and nonvanishing on all of
`offCriticalLine`. -/
theorem dedekind_quotient_regularOffCriticalLine (K E : Type)
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] :
    RegularOffCriticalLine (fun s => dedekindZetaCont pkg E s / dedekindZetaCont pkg K s) ∧
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : Algebra E F)
      (_ : IsScalarTower K E F) (_ : IsGalois K F) (ρ : FinDimRep (F ≃ₐ[K] F)),
      Set.EqOn (fun s => dedekindZetaCont pkg E s / dedekindZetaCont pkg K s)
        (pkg.artinL K F ∅ ρ) (offCriticalLine ∪ halfPlaneGtOne) := by
  let F : Type := IntermediateField.normalClosure K E (AlgebraicClosure E)
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have : FiniteDimensional K F := normalClosure.is_finiteDimensional K E (AlgebraicClosure E)
  have : FiniteDimensional ℚ F := Module.Finite.trans K F
  have : NumberField F := {}
  have : IsGalois K F := IsGalois.normalClosure K E (AlgebraicClosure E)
  let E' : IntermediateField K F := AlgHom.fieldRange (IsScalarTower.toAlgHom K E F)
  let H : Subgroup (F ≃ₐ[K] F) := E'.fixingSubgroup
  refine ⟨dedekind_quotient_regularOffCriticalLine_of_tower pkg K E F,
    F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    permCompl (F ≃ₐ[K] F) H, dedekind_quotient_eq_artinL_of_tower pkg K E F⟩

end Part2DedekindConjecture

/-! ## Section 6: Part 3 — Full-Strip Artin Holomorphy for Monomial Representations -/

section Part3MonomialHolomorphy

variable (pkg : OAI.HeckeArtinPackage)

/-- A representation `ρ` of a finite group `G` is **monomial** if it is isomorphic to a finite
direct sum of representations induced from `1`-dimensional characters of subgroups of `G`. -/
def IsMonomial {G : Type} [Group G] [Finite G] (ρ : FinDimRep G) : Prop :=
  ∃ (n : ℕ) (H : Fin n → Subgroup G) (ψ : ∀ i, H i →* ℂˣ),
    Nonempty (FinDimRep.Iso ρ
      (FinDimRep.finDirectSum fun i => indRep G (H i) (FinDimRep.ofChar (H i) (ψ i))))

lemma artinL_finDirectSum_on_halfPlaneGtOne (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∀ (n : ℕ) (f : Fin n → FinDimRep (F ≃ₐ[K] F)),
      Set.EqOn (pkg.artinL K F S (FinDimRep.finDirectSum f))
        (fun s => ∏ i : Fin n, pkg.artinL K F S (f i) s) halfPlaneGtOne
  | 0, _ => fun s hs => by
      simp only [FinDimRep.finDirectSum, Finset.univ_eq_empty, Finset.prod_empty]
      have hmul := artinL_directSum_on_halfPlaneGtOne pkg K F S (FinDimRep.zero _) (FinDimRep.zero _) hs
      have hiso := artinL_eq_of_iso_on_halfPlaneGtOne pkg K F S
        ⟨FinDimRep.Iso.zeroDirectSum (FinDimRep.zero _)⟩ hs
      have hne := pkg.artinL_ne_zero_halfPlaneGtOne K F S (FinDimRep.zero _) s hs
      rw [hmul] at hiso
      simpa [hne] using mul_right_cancel₀ hne (hiso.trans (one_mul _).symm)
  | n + 1, f => fun s hs => by
      simp only [FinDimRep.finDirectSum, Fin.prod_univ_succ]
      rw [artinL_directSum_on_halfPlaneGtOne pkg K F S (f 0) _ hs]
      dsimp only
      congr 1
      exact artinL_finDirectSum_on_halfPlaneGtOne K F S n (fun i => f i.succ) hs

/-- **Part 3 Main Theorem 1 (Full-Strip Artin Holomorphy for Monomial Representations)**:
for every monomial representation `ρ`, `artinL S ρ` is analytic on the entire open critical
strip `criticalStrip = {0 < Re(s) < 1}` (with no poles even on `Re(s) = 1/2`). -/
theorem monomial_artinL_analyticOn_criticalStrip (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {ρ : FinDimRep (F ≃ₐ[K] F)}
    (hmono : IsMonomial ρ) :
    AnalyticOnNhd ℂ (pkg.artinL K F S ρ) criticalStrip := by
  obtain ⟨n, H, ψ, ⟨e⟩⟩ := hmono
  have hhecke : ∀ i : Fin n,
      ∃ (S_E : Finset (HeightOneSpectrum (𝓞 (IntermediateField.fixedField (H i)))))
        (χ : HeckeChar (IntermediateField.fixedField (H i))),
        Set.EqOn
          (pkg.artinL K F S (indRep (F ≃ₐ[K] F) (H i) (FinDimRep.ofChar (H i) (ψ i))))
          (pkg.heckeL (IntermediateField.fixedField (H i)) S_E χ)
          halfPlaneGtOne :=
    fun i => pkg.artinL_ind_ofChar_eq_heckeL K F S (H i) (ψ i)
  choose S_E χ h_eq using hhecke
  let g : ℂ → ℂ := fun s => ∏ i : Fin n, pkg.heckeL (IntermediateField.fixedField (H i)) (S_E i) (χ i) s
  have hfg : Set.EqOn (pkg.artinL K F S ρ) g halfPlaneGtOne := by
    intro s hs
    rw [artinL_eq_of_iso_on_halfPlaneGtOne pkg K F S ⟨e⟩ hs,
        artinL_finDirectSum_on_halfPlaneGtOne pkg K F S n _ hs]
    exact Finset.prod_congr rfl fun i _ => h_eq i hs
  have hg_mero : MeromorphicOn g rightHalfPlane :=
    MeromorphicOn.fun_prod fun i _ =>
      pkg.heckeL_meromorphicOn (IntermediateField.fixedField (H i)) (S_E i) (χ i)
  have hg_an : AnalyticOnNhd ℂ g criticalStrip := by
    intro s hs
    exact Finset.analyticAt_fun_prod Finset.univ fun i _ =>
      pkg.heckeL_analyticOn_criticalStrip (IntermediateField.fixedField (H i)) (S_E i) (χ i) s hs
  intro s hs
  exact (analyticAt_and_eq_of_meromorphicNFOn_of_eqOn_halfPlaneGtOne
    (pkg.artinL_meromorphicNFOn K F S ρ) hg_mero hfg
    (criticalStrip_subset_rightHalfPlane hs) (hg_an s hs)).1

/-- **Part 3 Main Theorem 2 (Critical-Line Zero Location for Monomial Representations)**:
every zero of `artinL S ρ` in `criticalStrip` for a monomial representation `ρ` satisfies
`s.re = 1 / 2`. -/
theorem monomial_artinL_zeros_on_criticalLine (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {ρ : FinDimRep (F ≃ₐ[K] F)}
    (hmono : IsMonomial ρ) {s : ℂ} (hs : s ∈ criticalStrip)
    (hzero : pkg.artinL K F S ρ s = 0) :
    s.re = 1 / 2 := by
  obtain ⟨n, H, ψ, ⟨e⟩⟩ := hmono
  have hhecke : ∀ i : Fin n,
      ∃ (S_E : Finset (HeightOneSpectrum (𝓞 (IntermediateField.fixedField (H i)))))
        (χ : HeckeChar (IntermediateField.fixedField (H i))),
        Set.EqOn
          (pkg.artinL K F S (indRep (F ≃ₐ[K] F) (H i) (FinDimRep.ofChar (H i) (ψ i))))
          (pkg.heckeL (IntermediateField.fixedField (H i)) S_E χ)
          halfPlaneGtOne :=
    fun i => pkg.artinL_ind_ofChar_eq_heckeL K F S (H i) (ψ i)
  choose S_E χ h_eq using hhecke
  let g : ℂ → ℂ := fun z => ∏ i : Fin n, pkg.heckeL (IntermediateField.fixedField (H i)) (S_E i) (χ i) z
  have hfg : Set.EqOn (pkg.artinL K F S ρ) g halfPlaneGtOne := by
    intro z hz
    rw [artinL_eq_of_iso_on_halfPlaneGtOne pkg K F S ⟨e⟩ hz,
        artinL_finDirectSum_on_halfPlaneGtOne pkg K F S n _ hz]
    exact Finset.prod_congr rfl fun i _ => h_eq i hz
  have hg_mero : MeromorphicOn g rightHalfPlane :=
    MeromorphicOn.fun_prod fun i _ =>
      pkg.heckeL_meromorphicOn (IntermediateField.fixedField (H i)) (S_E i) (χ i)
  have hg_an : AnalyticAt ℂ g s :=
    Finset.analyticAt_fun_prod Finset.univ fun i _ =>
      pkg.heckeL_analyticOn_criticalStrip (IntermediateField.fixedField (H i)) (S_E i) (χ i) s hs
  have hval := (analyticAt_and_eq_of_meromorphicNFOn_of_eqOn_halfPlaneGtOne
    (pkg.artinL_meromorphicNFOn K F S ρ) hg_mero hfg
    (criticalStrip_subset_rightHalfPlane hs) hg_an).2
  rw [hzero] at hval
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hval.symm
  by_contra hne
  have hs_off : s ∈ offCriticalLine := ⟨hs.1, hs.2, hne⟩
  exact (pkg.heckeL_regularOffCriticalLine (IntermediateField.fixedField (H i)) (S_E i) (χ i)).2
    s hs_off hi

end Part3MonomialHolomorphy

/-! ## Section 7: Part 4 — Holomorphic Continuation of the Artin Logarithmic Derivative -/

section Part4LogDeriv

variable (pkg : OAI.HeckeArtinPackage)

/-- The Artin logarithmic derivative `- L_S'(s, ρ) / L_S(s, ρ)`. -/
def artinLogDeriv (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ : FinDimRep (F ≃ₐ[K] F)) (s : ℂ) : ℂ :=
  - deriv (pkg.artinL K F S ρ) s / pkg.artinL K F S ρ s

/-- **Part 4 Main Theorem**: For every representation `ρ`, `- deriv (artinL S ρ) s / artinL S ρ s`
is analytic on `{1/2 < Re(s) < 1} ∪ {Re(s) > 1}`. -/
theorem artinLogDeriv_analyticOn_gt_half (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (ρ : FinDimRep (F ≃ₐ[K] F)) :
    AnalyticOnNhd ℂ (artinLogDeriv pkg K F S ρ) rightOfHalfOffLine := by
  have han_U : AnalyticOnNhd ℂ (pkg.artinL K F S ρ) rightOfHalfOffLine :=
    (artinL_analyticOn_offCriticalLine_union pkg K F S ρ).mono rightOfHalfOffLine_subset_union
  have hdiff_deriv : DifferentiableOn ℂ (deriv (pkg.artinL K F S ρ)) rightOfHalfOffLine :=
    han_U.differentiableOn.deriv isOpen_rightOfHalfOffLine
  have han_deriv : AnalyticOnNhd ℂ (deriv (pkg.artinL K F S ρ)) rightOfHalfOffLine :=
    hdiff_deriv.analyticOnNhd isOpen_rightOfHalfOffLine
  intro s hs
  have hnz : pkg.artinL K F S ρ s ≠ 0 :=
    artinL_ne_zero_offCriticalLine_union pkg K F S ρ (rightOfHalfOffLine_subset_union hs)
  exact ((han_deriv s hs).neg).div (han_U s hs) hnz

end Part4LogDeriv

end TensorConsequences.VirtualArtinDedekind
