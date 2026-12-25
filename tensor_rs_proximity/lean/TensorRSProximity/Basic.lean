module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Finset

namespace TensorRSProximity

section BasicDefs

variable {F : Type*} [Field F]
variable {I : Type*} [Fintype I]

/-- A linear code `C ⊆ (I → F)` has minimum Hamming distance at least `d`. -/
def MinDistGe (C : Submodule F (I → F)) (d : ℕ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c

lemma hammingDist_eq_hammingNorm_sub (u v : I → F) :
    hammingDist u v = hammingNorm (u - v) := by
  simp [hammingDist, hammingNorm, sub_ne_zero]

lemma minDistGe_dist {C : Submodule F (I → F)} {d : ℕ}
    (hd : MinDistGe C d) {c₁ c₂ : I → F}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    d ≤ hammingDist c₁ c₂ := by
  rw [hammingDist_eq_hammingNorm_sub]
  exact hd (c₁ - c₂) (C.sub_mem hc₁ hc₂) (sub_ne_zero.mpr hne)

/-- Unique decoding: within radius `e` satisfying `2 * e < d`, the closest codeword is unique. -/
lemma unique_decoding_eq {C : Submodule F (I → F)} {d e : ℕ}
    (hd : MinDistGe C d) (he : 2 * e < d) {u c₁ c₂ : I → F}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : hammingDist u c₁ ≤ e) (h₂ : hammingDist u c₂ ≤ e) :
    c₁ = c₂ := by
  by_contra hne
  have hdist : d ≤ hammingDist c₁ c₂ := minDistGe_dist hd hc₁ hc₂ hne
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ u + hammingDist u c₂ :=
    hammingDist_triangle c₁ u c₂
  rw [hammingDist_comm c₁ u] at htri
  omega

/-- Evaluation linear map from polynomials of degree `< k` to functions on `D`. -/
noncomputable def rsEval (D : Finset F) (k : ℕ) : Polynomial.degreeLT F k →ₗ[F] (D → F) where
  toFun p x := p.1.eval x.1
  map_add' p q := by ext x; simp
  map_smul' a p := by ext x; simp

/-- Reed–Solomon code `RS[F, D, k]`: evaluations of polynomials of degree `< k` on `D`. -/
noncomputable def rsCode (D : Finset F) (k : ℕ) : Submodule F (D → F) :=
  LinearMap.range (rsEval D k)

lemma mem_rsCode_iff_degreeLT {D : Finset F} {k : ℕ} {u : D → F} :
    u ∈ rsCode D k ↔ ∃ p ∈ Polynomial.degreeLT F k, ∀ x : D, p.eval x.1 = u x := by
  simp only [rsCode, LinearMap.mem_range, rsEval, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨p, hp⟩, hpu⟩
    exact ⟨p, hp, fun x => congr_fun hpu x⟩
  · rintro ⟨p, hp, hpu⟩
    exact ⟨⟨p, hp⟩, funext hpu⟩

lemma mem_rsCode_iff {D : Finset F} {k : ℕ} (hk : 1 ≤ k) {u : D → F} :
    u ∈ rsCode D k ↔ ∃ p : F[X], p.natDegree < k ∧ ∀ x : D, p.eval x.1 = u x := by
  rw [mem_rsCode_iff_degreeLT]
  constructor
  · rintro ⟨p, hp, hpu⟩
    refine ⟨p, ?_, hpu⟩
    rw [Polynomial.mem_degreeLT] at hp
    by_cases hp0 : p = 0
    · subst hp0; simp; omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  · rintro ⟨p, hp, hpu⟩
    refine ⟨p, ?_, hpu⟩
    rw [Polynomial.mem_degreeLT]
    by_cases hp0 : p = 0
    · subst hp0; exact WithBot.bot_lt_coe k
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mp hp

lemma poly_eq_zero_of_eval_eq_zero_on {p : F[X]} {T : Finset F}
    (hp : p ∈ Polynomial.degreeLT F T.card) (hzero : ∀ x ∈ T, p.eval x = 0) :
    p = 0 := by
  by_contra hp0
  have hsub : T ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    exact hzero x hx
  have hcard : T.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hroots : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  rw [Polynomial.mem_degreeLT] at hp
  have hdeg : p.natDegree < T.card := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  omega

/-- Minimum distance of Reed–Solomon code `RS[F, D, k]` is at least `D.card - k + 1`. -/
lemma rsCode_minDist (D : Finset F) {k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D.card) :
    MinDistGe (rsCode D k) (D.card - k + 1) := by
  intro c hc hc0
  rw [mem_rsCode_iff hk] at hc
  rcases hc with ⟨p, hpdeg, hpeval⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hc0
    ext x
    simpa using (hpeval x).symm
  have hzeros : (Finset.univ.filter (fun x : D => c x = 0)).card ≤ p.natDegree := by
    let Z : Finset F := (Finset.univ.filter (fun x : D => c x = 0)).image Subtype.val
    have hZcard : Z.card = (Finset.univ.filter (fun x : D => c x = 0)).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hZsub : Z ⊆ p.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hpeval x]
      exact hx.2
    calc (Finset.univ.filter (fun x : D => c x = 0)).card
        = Z.card := hZcard.symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hZsub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  have hpart :
      (Finset.univ.filter (fun x : D => c x ≠ 0)).card +
      (Finset.univ.filter (fun x : D => c x = 0)).card = D.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
      (fun x : D => c x ≠ 0)
    simp only [not_not, Finset.card_univ, Fintype.card_coe] at h1
    exact h1
  change D.card - k + 1 ≤ (Finset.univ.filter (fun x : D => c x ≠ 0)).card
  omega

/-- Restriction of a Reed–Solomon codeword from `D` to a subset `T ⊆ D`. -/
lemma rsCode_restrict {D T : Finset F} (hTD : T ⊆ D) {k : ℕ} {g : D → F}
    (hg : g ∈ rsCode D k) :
    (fun x : T => g ⟨x.1, hTD x.2⟩) ∈ rsCode T k := by
  rw [mem_rsCode_iff_degreeLT] at hg ⊢
  rcases hg with ⟨p, hp, hpeval⟩
  exact ⟨p, hp, fun x => hpeval ⟨x.1, hTD x.2⟩⟩

/-- Uniqueness of Reed–Solomon codewords agreeing on a subset `T ⊆ D` of size `≥ k`. -/
lemma rsCode_punctured_eq {D T : Finset F} (hTD : T ⊆ D) {k : ℕ} (hkT : k ≤ T.card)
    {u v : D → F} (hu : u ∈ rsCode D k) (hv : v ∈ rsCode D k)
    (hagree : ∀ x : T, u ⟨x.1, hTD x.2⟩ = v ⟨x.1, hTD x.2⟩) :
    u = v := by
  have hdiff : u - v ∈ rsCode D k := (rsCode D k).sub_mem hu hv
  rw [mem_rsCode_iff_degreeLT] at hdiff
  rcases hdiff with ⟨p, hp, hpeval⟩
  have hpT : p ∈ Polynomial.degreeLT F T.card := by
    rw [Polynomial.mem_degreeLT] at hp ⊢
    exact lt_of_lt_of_le hp (Nat.cast_le.mpr hkT)
  have hp0 : p = 0 := poly_eq_zero_of_eval_eq_zero_on hpT (fun x hx => by
    have := hpeval ⟨x, hTD hx⟩
    simp only [Pi.sub_apply] at this
    rw [this, hagree ⟨x, hx⟩, sub_self])
  ext x
  have := hpeval x
  rw [hp0, Polynomial.eval_zero, Pi.sub_apply] at this
  exact sub_eq_zero.mp this.symm

/-- Unique extension of a punctured Reed–Solomon codeword from `T ⊆ D` (`k ≤ T.card`) to `D`. -/
lemma rsCode_punctured_extend {D T : Finset F} (hTD : T ⊆ D) {k : ℕ} (hkT : k ≤ T.card)
    {f : T → F} (hf : f ∈ rsCode T k) :
    ∃! g : D → F, g ∈ rsCode D k ∧ ∀ x : T, g ⟨x.1, hTD x.2⟩ = f x := by
  rw [mem_rsCode_iff_degreeLT] at hf
  rcases hf with ⟨p, hp, hpeval⟩
  refine ⟨fun x => p.eval x.1, ⟨?_, fun x => hpeval x⟩, ?_⟩
  · rw [mem_rsCode_iff_degreeLT]
    exact ⟨p, hp, fun _ => rfl⟩
  · rintro g ⟨hg, hgf⟩
    exact rsCode_punctured_eq hTD hkT hg
      (mem_rsCode_iff_degreeLT.mpr ⟨p, hp, fun _ => rfl⟩)
      (fun x => by rw [hgf x, hpeval x])

/-- Every Reed–Solomon code `RS[F, D, k]` (`1 ≤ k ≤ D.card`) contains a codeword of exact
minimum weight `D.card - k + 1`. -/
lemma rsCode_exists_minWeight (D : Finset F) {k : ℕ} (hk : 1 ≤ k) (hkD : k ≤ D.card) :
    ∃ c ∈ rsCode D k, hammingNorm c = D.card - k + 1 := by
  have hk1 : k - 1 ≤ D.card := by omega
  rcases Finset.exists_subset_card_eq hk1 with ⟨S, hSD, hScard⟩
  let p : F[X] := ∏ a ∈ S, (X - C a)
  have hpdeg : p.natDegree = S.card := by
    simp [p, Polynomial.natDegree_prod_of_monic, Polynomial.monic_X_sub_C]
  have hp_lt : p.natDegree < k := by omega
  refine ⟨fun x : D => p.eval x.1, ?_, ?_⟩
  · exact (mem_rsCode_iff hk).mpr ⟨p, hp_lt, fun _ => rfl⟩
  · have hzero : ∀ x : D, p.eval x.1 = 0 ↔ x.1 ∈ S := by
      intro x
      simp [p, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    have hcard :
        (Finset.univ.filter (fun x : D => p.eval x.1 ≠ 0)).card =
        (D \ S).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_sdiff]
        exact ⟨x.2, mt (hzero x).mpr hx.2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro y hy
        rw [Finset.mem_sdiff] at hy
        refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, mt (hzero ⟨y, hy.1⟩).mp hy.2⟩
    change (Finset.univ.filter (fun x : D => p.eval x.1 ≠ 0)).card = D.card - k + 1
    rw [hcard, Finset.card_sdiff_of_subset hSD, hScard]
    omega

end BasicDefs

section TensorCode

variable {F : Type*} [Field F]
variable {I₁ I₂ : Type*}

/-- Tensor product of two linear codes `C₁ ⊆ (I₁ → F)` and `C₂ ⊆ (I₂ → F)`. -/
def tensorCode (C₁ : Submodule F (I₁ → F)) (C₂ : Submodule F (I₂ → F)) :
    Submodule F (I₁ × I₂ → F) where
  carrier := {M | (∀ i : I₁, (fun j : I₂ => M (i, j)) ∈ C₂) ∧
                  (∀ j : I₂, (fun i : I₁ => M (i, j)) ∈ C₁)}
  add_mem' := by
    rintro M N ⟨hMr, hMc⟩ ⟨hNr, hNc⟩
    exact ⟨fun i => C₂.add_mem (hMr i) (hNr i), fun j => C₁.add_mem (hMc j) (hNc j)⟩
  zero_mem' := ⟨fun _ => C₂.zero_mem, fun _ => C₁.zero_mem⟩
  smul_mem' := by
    rintro a M ⟨hMr, hMc⟩
    exact ⟨fun i => C₂.smul_mem a (hMr i), fun j => C₁.smul_mem a (hMc j)⟩

lemma mem_tensorCode {C₁ : Submodule F (I₁ → F)} {C₂ : Submodule F (I₂ → F)}
    {M : I₁ × I₂ → F} :
    M ∈ tensorCode C₁ C₂ ↔
      (∀ i : I₁, (fun j : I₂ => M (i, j)) ∈ C₂) ∧
      (∀ j : I₂, (fun i : I₁ => M (i, j)) ∈ C₁) :=
  Iff.rfl

/-- Rank-one tensor product of two vectors. -/
def rankOneWord (c₁ : I₁ → F) (c₂ : I₂ → F) : I₁ × I₂ → F :=
  fun p => c₁ p.1 * c₂ p.2

lemma rankOneWord_mem_tensorCode {C₁ : Submodule F (I₁ → F)} {C₂ : Submodule F (I₂ → F)}
    {c₁ : I₁ → F} {c₂ : I₂ → F} (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂) :
    rankOneWord c₁ c₂ ∈ tensorCode C₁ C₂ := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have : (fun j : I₂ => rankOneWord c₁ c₂ (i, j)) = c₁ i • c₂ := funext fun _ => rfl
    rw [this]; exact C₂.smul_mem (c₁ i) hc₂
  · have : (fun i : I₁ => rankOneWord c₁ c₂ (i, j)) = c₂ j • c₁ :=
      funext fun i => mul_comm (c₁ i) (c₂ j)
    rw [this]; exact C₁.smul_mem (c₂ j) hc₁

section TensorFinite

variable [Fintype I₁] [Fintype I₂]

omit [Field F] in
lemma hammingDist_prod (M N : I₁ × I₂ → F) :
    hammingDist M N = ∑ i : I₁, hammingDist (fun j : I₂ => M (i, j)) (fun j : I₂ => N (i, j)) := by
  simp only [hammingDist]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp]
  · intro p₁ _ p₂ _ h
    cases p₁; cases p₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
    exact ⟨(i, j), by simp [h], rfl⟩

lemma hammingNorm_prod (M : I₁ × I₂ → F) :
    hammingNorm M = ∑ i : I₁, hammingNorm (fun j : I₂ => M (i, j)) := by
  have h := hammingDist_prod M (0 : I₁ × I₂ → F)
  simp only [hammingDist_zero_right] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rfl

/-- Minimum distance of `tensorCode C₁ C₂` is at least `d₁ * d₂`. -/
lemma tensorCode_minDist {C₁ : Submodule F (I₁ → F)} {C₂ : Submodule F (I₂ → F)}
    {d₁ d₂ : ℕ} (hd₁ : MinDistGe C₁ d₁) (hd₂ : MinDistGe C₂ d₂) :
    MinDistGe (tensorCode C₁ C₂) (d₁ * d₂) := by
  intro M hM hM0
  have hex : ∃ p : I₁ × I₂, M p ≠ 0 := by
    by_contra h
    push Not at h
    exact hM0 (funext h)
  rcases hex with ⟨⟨i₀, j₀⟩, hne⟩
  have hcol0 : (fun i : I₁ => M (i, j₀)) ≠ 0 := fun h => hne (congr_fun h i₀)
  have hcol_wt : d₁ ≤ hammingNorm (fun i : I₁ => M (i, j₀)) :=
    hd₁ _ (hM.2 j₀) hcol0
  let R : Finset I₁ := Finset.univ.filter (fun i : I₁ => M (i, j₀) ≠ 0)
  have hRcard : d₁ ≤ R.card := hcol_wt
  have hrow_wt : ∀ i ∈ R, d₂ ≤ hammingNorm (fun j : I₂ => M (i, j)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact hd₂ _ (hM.1 i) (fun h => hi.2 (congr_fun h j₀))
  rw [hammingNorm_prod]
  calc d₁ * d₂
      ≤ R.card * d₂ := Nat.mul_le_mul_right d₂ hRcard
    _ = ∑ _i ∈ R, d₂ := by simp
    _ ≤ ∑ i ∈ R, hammingNorm (fun j : I₂ => M (i, j)) := Finset.sum_le_sum hrow_wt
    _ ≤ ∑ i : I₁, hammingNorm (fun j : I₂ => M (i, j)) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

lemma hammingNorm_rankOneWord (c₁ : I₁ → F) (c₂ : I₂ → F) :
    hammingNorm (rankOneWord c₁ c₂) = hammingNorm c₁ * hammingNorm c₂ := by
  simp only [hammingNorm, rankOneWord]
  rw [← Finset.card_product]
  congr 1
  ext ⟨i, j⟩
  simp

end TensorFinite

end TensorCode

section CorrelatedAgreement

variable {F : Type*} [Field F] [Fintype F]
variable {I : Type*} [Fintype I]

/-- Correlated agreement for affine lines `U₀ + α • U₁` at radius `e` with threshold `M`. -/
def HasLineCA (C : Submodule F (I → F)) (e M : ℕ) : Prop :=
  ∀ U₀ U₁ : I → F,
    M < (Finset.univ.filter (fun α : F =>
      ∃ P ∈ C, hammingDist (U₀ + α • U₁) P ≤ e)).card →
    ∃ P₀ ∈ C, ∃ P₁ ∈ C,
      (Finset.univ.filter (fun i : I => U₀ i ≠ P₀ i ∨ U₁ i ≠ P₁ i)).card ≤ e

/-- Correlated agreement for degree-`ℓ` parameterized curves `∑ r, α^r • U r` at radius `e`
with threshold `M`. -/
def HasCurveCA (C : Submodule F (I → F)) (ℓ e M : ℕ) : Prop :=
  ∀ U : Fin (ℓ + 1) → (I → F),
    M < (Finset.univ.filter (fun α : F =>
      ∃ P ∈ C, hammingDist (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) P ≤ e)).card →
    ∃ P : Fin (ℓ + 1) → (I → F), (∀ r, P r ∈ C) ∧
      (Finset.univ.filter (fun i : I => ∃ r : Fin (ℓ + 1), U r i ≠ P r i)).card ≤ e

/-- Correlated agreement for `s`-dimensional affine subspaces `U₀ + ∑ r, α r • U r` at radius `e`
with threshold `M * q^(s - 1)` (independent of `s`). -/
def HasAffineCA (C : Submodule F (I → F)) (s e M : ℕ) : Prop :=
  ∀ (U₀ : I → F) (U : Fin s → (I → F)),
    M * (Fintype.card F) ^ (s - 1) <
      (Finset.univ.filter (fun α : Fin s → F =>
        ∃ P ∈ C, hammingDist (U₀ + ∑ r : Fin s, α r • U r) P ≤ e)).card →
    ∃ P₀ ∈ C, ∃ P : Fin s → (I → F), (∀ r, P r ∈ C) ∧
      (Finset.univ.filter (fun i : I => U₀ i ≠ P₀ i ∨ ∃ r : Fin s, U r i ≠ P r i)).card ≤ e

/-- Diamond–Posen logarithmic-randomness multilinear tensor combination. -/
def tensorBatch {ℓ : ℕ} (U : (Fin ℓ → Bool) → (I → F)) (r : Fin ℓ → F) : I → F :=
  ∑ b : Fin ℓ → Bool, (∏ j : Fin ℓ, if b j then r j else 1 - r j) • U b

/-- Correlated agreement for Diamond–Posen `ℓ`-variable tensor batching with threshold
`ℓ * M * q^(ℓ - 1)`. -/
def HasTensorBatchCA (C : Submodule F (I → F)) (ℓ e M : ℕ) : Prop :=
  ∀ U : (Fin ℓ → Bool) → (I → F),
    ℓ * M * (Fintype.card F) ^ (ℓ - 1) <
      (Finset.univ.filter (fun r : Fin ℓ → F =>
        ∃ P ∈ C, hammingDist (tensorBatch U r) P ≤ e)).card →
    ∃ P : (Fin ℓ → Bool) → (I → F), (∀ b, P b ∈ C) ∧
      (Finset.univ.filter (fun i : I => ∃ b : Fin ℓ → Bool, U b i ≠ P b i)).card ≤ e

lemma hasLineCA_mono {C : Submodule F (I → F)} {e M M' : ℕ}
    (hMM' : M ≤ M') (h : HasLineCA C e M) : HasLineCA C e M' :=
  fun U₀ U₁ hcard => h U₀ U₁ (lt_of_le_of_lt hMM' hcard)

lemma hasCurveCA_mono {C : Submodule F (I → F)} {ℓ e M M' : ℕ}
    (hMM' : M ≤ M') (h : HasCurveCA C ℓ e M) : HasCurveCA C ℓ e M' :=
  fun U hcard => h U (lt_of_le_of_lt hMM' hcard)

lemma hasLineCA_iff_hasCurveCA_one {C : Submodule F (I → F)} {e M : ℕ} :
    HasLineCA C e M ↔ HasCurveCA C 1 e M := by
  constructor
  · intro h U hcard
    have hsum : ∀ α : F,
        (∑ r : Fin 2, α ^ (r : ℕ) • U r) = U 0 + α • U 1 := by
      intro α
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one]
    simp_rw [hsum] at hcard
    rcases h (U 0) (U 1) hcard with ⟨P₀, hP₀, P₁, hP₁, hE⟩
    refine ⟨fun r => if r = 0 then P₀ else P₁, ?_, ?_⟩
    · intro r; fin_cases r <;> simp [hP₀, hP₁]
    · refine le_trans (Finset.card_le_card ?_) hE
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨r, hr⟩
      fin_cases r
      · exact Or.inl (by simpa using hr)
      · exact Or.inr (by simpa using hr)
  · intro h U₀ U₁ hcard
    let U : Fin 2 → (I → F) := fun r => if r = 0 then U₀ else U₁
    have hsum : ∀ α : F,
        (∑ r : Fin 2, α ^ (r : ℕ) • U r) = U₀ + α • U₁ := by
      intro α
      rw [Fin.sum_univ_two]
      simp [U]
    have hcard' : M < (Finset.univ.filter (fun α : F =>
        ∃ P ∈ C, hammingDist (∑ r : Fin 2, α ^ (r : ℕ) • U r) P ≤ e)).card := by
      simpa [hsum] using hcard
    rcases h U hcard' with ⟨P, hP, hE⟩
    refine ⟨P 0, hP 0, P 1, hP 1, le_trans (Finset.card_le_card ?_) hE⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with h0 | h1
    · exact ⟨0, by simpa [U] using h0⟩
    · exact ⟨1, by simpa [U] using h1⟩

/-- Helper: an affine-linear form `c₀ + ∑ r, α r * c r` over `F^s` with not all coefficients
zero vanishes on at most `q^(s - 1)` points of `F^s`. -/
private lemma card_affine_linear_zeros_le {s : ℕ}
    (c₀ : F) (c : Fin s → F) (hne : c₀ ≠ 0 ∨ ∃ r : Fin s, c r ≠ 0) :
    (Finset.univ.filter (fun α : Fin s → F => c₀ + ∑ r : Fin s, α r * c r = 0)).card ≤
      (Fintype.card F) ^ (s - 1) := by
  by_cases hc : ∃ r : Fin s, c r ≠ 0
  · rcases hc with ⟨r₀, hr₀⟩
    let S := Finset.univ.filter (fun α : Fin s → F => c₀ + ∑ r : Fin s, α r * c r = 0)
    have hinj : Set.InjOn (fun (α : Fin s → F) (j : {r : Fin s // r ≠ r₀}) => α j.1) (S : Set _) := by
      intro α₁ hα₁ α₂ hα₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hα₁ hα₂
      have hother : ∀ r : Fin s, r ≠ r₀ → α₁ r = α₂ r := fun r hr =>
        congr_fun heq ⟨r, hr⟩
      ext r
      by_cases hr : r = r₀
      · rw [hr]
        have h1 := hα₁.2
        have h2 := hα₂.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at h1 h2
        have hsum_eq :
            ∑ x ∈ Finset.univ.erase r₀, α₁ x * c x =
            ∑ x ∈ Finset.univ.erase r₀, α₂ x * c x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hother x (Finset.ne_of_mem_erase hx)]
        rw [hsum_eq] at h1
        have hmul : α₁ r₀ * c r₀ = α₂ r₀ * c r₀ := by
          linear_combination h1 - h2
        exact mul_right_cancel₀ hr₀ hmul
      · exact hother r hr
    have hcard_sub : Fintype.card {r : Fin s // r ≠ r₀} = s - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {r : Fin s // r = r₀} = 1 := Fintype.card_unique
      rw [h1]
    calc S.card
        = (S.image (fun (α : Fin s → F) (j : {r : Fin s // r ≠ r₀}) => α j.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({r : Fin s // r ≠ r₀} → F) := Finset.card_le_univ _
      _ = (Fintype.card F) ^ (s - 1) := by
            rw [Fintype.card_fun, hcard_sub]
  · push Not at hc
    have hc0 : c₀ ≠ 0 := hne.resolve_right (by push Not; exact hc)
    have hempty :
        Finset.univ.filter (fun α : Fin s → F => c₀ + ∑ r : Fin s, α r * c r = 0) = ∅ := by
      ext α
      simp [hc, hc0]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Universal black-box Line-to-Affine-Subspace Correlated Agreement theorem:
for ANY linear code `C` with unique decoding (`2 * e < d`) and Line CA threshold `M ≥ e`,
correlated agreement holds on ALL `s`-dimensional affine subspaces (`s ≥ 1`) with the
`s`-independent threshold `M * q^(s - 1)`. -/
theorem hasAffineCA_of_hasLineCA {C : Submodule F (I → F)} {d e M : ℕ}
    (hd : MinDistGe C d) (he : 2 * e < d) (hM : e ≤ M)
    (hline : HasLineCA C e M) :
    ∀ s : ℕ, 1 ≤ s → HasAffineCA C s e M := by
  suffices h : ∀ m : ℕ, HasAffineCA C (m + 1) e M by
    intro s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
    exact h m
  intro m
  induction m with
  | zero =>
    intro U₀ U hcard
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one] at hcard
    have hcard' : M < (Finset.univ.filter (fun α : F =>
        ∃ P ∈ C, hammingDist (U₀ + α • U 0) P ≤ e)).card := by
      refine lt_of_lt_of_le hcard ?_
      refine Finset.card_le_card_of_injOn (fun (α : Fin 1 → F) => α 0) ?_ ?_
      · intro α hα
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        simpa only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hα
      · intro α₁ _ α₂ _ h
        ext r; fin_cases r; exact h
    rcases hline U₀ (U 0) hcard' with ⟨P₀, hP₀, P₁, hP₁, hE⟩
    refine ⟨P₀, hP₀, fun _ => P₁, fun _ => hP₁, le_trans (Finset.card_le_card ?_) hE⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with h0 | ⟨r, hr⟩
    · exact Or.inl h0
    · fin_cases r; exact Or.inr hr
  | succ m ih =>
    intro U₀ U hcard
    by_cases hM0 : M = 0
    · subst hM0
      have he0 : e = 0 := by omega
      subst he0
      have hmem : ∀ v : I → F, v ∈ C := by
        intro v
        have hpos : 0 < (Finset.univ.filter (fun α : F =>
            ∃ P ∈ C, hammingDist ((0 : I → F) + α • v) P ≤ 0)).card := by
          refine Finset.card_pos.mpr ⟨0, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_smul, add_zero]
          exact ⟨0, C.zero_mem, by simp⟩
        rcases hline 0 v hpos with ⟨P₀, _, P₁, hP₁, hE⟩
        have hv : v = P₁ := by
          ext i
          by_contra hne
          have hp : 0 < (Finset.univ.filter (fun i : I => (0 : I → F) i ≠ P₀ i ∨ v i ≠ P₁ i)).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hne⟩⟩
          omega
        rw [hv]; exact hP₁
      refine ⟨U₀, hmem U₀, U, fun r => hmem (U r), ?_⟩
      simp
    have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have hs1 : 1 ≤ m + 1 := Nat.succ_pos m
    set q := Fintype.card F
    have hq_pos : 0 < q := Fintype.card_pos
    let Uhead : Fin (m + 1) → (I → F) := fun r => U r.castSucc
    let Ulast : I → F := U (Fin.last (m + 1))
    let G : Finset ((Fin (m + 1) → F) × F) := Finset.univ.filter (fun p =>
      ∃ P ∈ C, hammingDist ((U₀ + p.2 • Ulast) + ∑ r : Fin (m + 1), p.1 r • Uhead r) P ≤ e)
    have hGcard : M * q ^ (m + 1) < G.card := by
      have hcard_eq :
          G.card = (Finset.univ.filter (fun α : Fin (m + 1 + 1) → F =>
            ∃ P ∈ C, hammingDist (U₀ + ∑ r : Fin (m + 1 + 1), α r • U r) P ≤ e)).card := by
        refine Finset.card_bij (fun (p : (Fin (m + 1) → F) × F) _ => Fin.snoc (α := fun _ => F) p.1 p.2) ?_ ?_ ?_
        · intro p hp
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          have hsum :
              U₀ + ∑ r : Fin (m + 1 + 1), Fin.snoc (α := fun _ => F) p.1 p.2 r • U r =
              (U₀ + p.2 • Ulast) + ∑ r : Fin (m + 1), p.1 r • Uhead r := by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Uhead, Ulast]
            abel
          rw [hsum]; exact hp
        · intro p₁ _ p₂ _ h
          ext i
          · simpa using congr_fun h i.castSucc
          · simpa using congr_fun h (Fin.last (m + 1))
        · intro α hα
          refine ⟨(fun r => α r.castSucc, α (Fin.last (m + 1))), ?_, ?_⟩
          · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
            have hsum :
                (U₀ + α (Fin.last (m + 1)) • Ulast) + ∑ r : Fin (m + 1), α r.castSucc • Uhead r =
                U₀ + ∑ r : Fin (m + 1 + 1), α r • U r := by
              rw [Fin.sum_univ_castSucc (n := m + 1)]
              simp only [Uhead, Ulast]
              abel
            rw [hsum]; exact hα
          · ext r
            refine Fin.lastCases ?_ ?_ r
            · simp
            · intro j; simp
      rw [hcard_eq]
      simpa [q] using hcard
    have hMq : M < q := by
      have hGle : G.card ≤ q ^ (m + 1 + 1) := by
        calc G.card ≤ Fintype.card ((Fin (m + 1) → F) × F) := Finset.card_le_univ _
          _ = q ^ (m + 1) * q := by simp [q]
          _ = q ^ (m + 1 + 1) := by ring
      have hlt : M * q ^ (m + 1) < q * q ^ (m + 1) := by
        rw [mul_comm q (q ^ (m + 1)), ← pow_succ]
        exact lt_of_lt_of_le hGcard hGle
      exact Nat.lt_of_mul_lt_mul_right hlt
    -- Step 1: Pigeonhole over `β : F`
    have hsum_beta :
        ∑ β : F, (Finset.univ.filter (fun α : Fin (m + 1) → F => (α, β) ∈ G)).card = G.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        exact hx
      · intro x₁ _ x₂ _ h
        cases x₁; cases x₂
        simp only [Prod.mk.injEq] at h
        cases h.1; cases h.2; rfl
      · intro p hp
        refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
        simp [hp]
    have hex_beta :
        ∃ β₀ : F, M * q ^ (m + 1 - 1) <
          (Finset.univ.filter (fun α : Fin (m + 1) → F => (α, β₀) ∈ G)).card := by
      by_contra hall
      push Not at hall
      have hle : G.card ≤ M * q ^ (m + 1) := by
        rw [← hsum_beta]
        calc ∑ β : F, (Finset.univ.filter (fun α : Fin (m + 1) → F => (α, β) ∈ G)).card
            ≤ ∑ _β : F, M * q ^ (m + 1 - 1) := Finset.sum_le_sum (fun β _ => hall β)
          _ = q * (M * q ^ (m + 1 - 1)) := by simp [q]
          _ = M * (q * q ^ (m + 1 - 1)) := by ring
          _ = M * q ^ (m + 1) := by
                have : m + 1 - 1 + 1 = m + 1 := Nat.sub_add_cancel hs1
                rw [mul_comm q, ← pow_succ, this]
      omega
    rcases hex_beta with ⟨β₀, hβ₀⟩
    -- Step 2: Apply IH to `U₀ + β₀ • Ulast` and `Uhead`
    have hβ₀' : M * q ^ (m + 1 - 1) <
        (Finset.univ.filter (fun α : Fin (m + 1) → F =>
          ∃ P ∈ C, hammingDist ((U₀ + β₀ • Ulast) + ∑ r : Fin (m + 1), α r • Uhead r) P ≤ e)).card := by
      have heq_set :
          Finset.univ.filter (fun α : Fin (m + 1) → F => (α, β₀) ∈ G) =
          Finset.univ.filter (fun α : Fin (m + 1) → F =>
            ∃ P ∈ C, hammingDist ((U₀ + β₀ • Ulast) + ∑ r : Fin (m + 1), α r • Uhead r) P ≤ e) := by
        ext α; simp [G]
      rw [← heq_set]
      exact hβ₀
    rcases ih (U₀ + β₀ • Ulast) Uhead hβ₀' with ⟨Q₀, hQ₀, Q, hQ, hEs⟩
    -- Step 3: Re-center and shift by codewords
    let V₀ : I → F := U₀ + β₀ • Ulast - Q₀
    let V : Fin (m + 1) → (I → F) := fun r => Uhead r - Q r
    let Es : Finset I := Finset.univ.filter (fun i : I => V₀ i ≠ 0 ∨ ∃ r : Fin (m + 1), V r i ≠ 0)
    have hEs_card : Es.card ≤ e := by
      refine le_trans (Finset.card_le_card ?_) hEs
      intro i hi
      simp only [Es, V₀, V, Finset.mem_filter, Finset.mem_univ, true_and,
        Pi.sub_apply, sub_ne_zero] at hi ⊢
      exact hi
    -- Step 4: Find `α₀ : Fin (m + 1) → F` such that `V₀ i + ∑ r, α₀ r * V r i ≠ 0` for all `i ∈ Es`
    have hex_alpha0 :
        ∃ α₀ : Fin (m + 1) → F, ∀ i ∈ Es, V₀ i + ∑ r : Fin (m + 1), α₀ r * V r i ≠ 0 := by
      let bad : Finset (Fin (m + 1) → F) :=
        Es.biUnion (fun i => Finset.univ.filter (fun α : Fin (m + 1) → F =>
          V₀ i + ∑ r : Fin (m + 1), α r * V r i = 0))
      have hbad_le : bad.card ≤ Es.card * q ^ (m + 1 - 1) := by
        calc bad.card
            ≤ ∑ i ∈ Es, (Finset.univ.filter (fun α : Fin (m + 1) → F =>
                V₀ i + ∑ r : Fin (m + 1), α r * V r i = 0)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Es, q ^ (m + 1 - 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact card_affine_linear_zeros_le (V₀ i) (fun r => V r i) hi
          _ = Es.card * q ^ (m + 1 - 1) := by simp
      have hbad_lt : bad.card < Fintype.card (Fin (m + 1) → F) := by
        have h1 : Es.card < q := lt_of_le_of_lt (le_trans hEs_card hM) hMq
        calc bad.card
            ≤ Es.card * q ^ (m + 1 - 1) := hbad_le
          _ < q * q ^ (m + 1 - 1) := Nat.mul_lt_mul_of_pos_right h1 (pow_pos hq_pos _)
          _ = q ^ (m + 1) := by
                have : m + 1 - 1 + 1 = m + 1 := Nat.sub_add_cancel hs1
                rw [mul_comm q, ← pow_succ, this]
          _ = Fintype.card (Fin (m + 1) → F) := by simp [q]
      have hne : (Finset.univ \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      rcases hne with ⟨α₀, hα₀⟩
      rw [Finset.mem_sdiff] at hα₀
      refine ⟨α₀, fun i hi hzero => hα₀.2 ?_⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
    rcases hex_alpha0 with ⟨α₀, hα₀⟩
    -- Step 5: Partition `G \ {β = β₀}` into `q^(m + 1)` lines `L_m(t) = (α₀ + t • m, β₀ + t)`
    let Gplus : Finset ((Fin (m + 1) → F) × F) := G.filter (fun p => p.2 ≠ β₀)
    have hGplus_card : (M - 1) * q ^ (m + 1) < Gplus.card := by
      have hpart : Gplus.card + (G.filter (fun p => p.2 = β₀)).card = G.card := by
        have h1 := Finset.card_filter_add_card_filter_not (s := G)
          (fun p : (Fin (m + 1) → F) × F => p.2 ≠ β₀)
        simpa [Gplus] using h1
      have hslice_le : (G.filter (fun p => p.2 = β₀)).card ≤ q ^ (m + 1) := by
        calc (G.filter (fun p => p.2 = β₀)).card
            ≤ ((Finset.univ : Finset (Fin (m + 1) → F)).image (fun α => (α, β₀))).card := by
                refine Finset.card_le_card fun p hp => ?_
                simp only [Finset.mem_filter] at hp
                exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2.symm⟩
          _ ≤ (Finset.univ : Finset (Fin (m + 1) → F)).card := Finset.card_image_le
          _ = q ^ (m + 1) := by simp [q]
      have hsub_mul : (M - 1) * q ^ (m + 1) + q ^ (m + 1) = M * q ^ (m + 1) := by
        calc (M - 1) * q ^ (m + 1) + q ^ (m + 1) = (M - 1 + 1) * q ^ (m + 1) := by ring
          _ = M * q ^ (m + 1) := by rw [Nat.sub_add_cancel hM_pos]
      omega
    have hsum_m :
        ∑ m_dir : Fin (m + 1) → F,
          (Finset.univ.filter (fun t : F => t ≠ 0 ∧ (α₀ + t • m_dir, β₀ + t) ∈ G)).card =
        Gplus.card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun x _ => (α₀ + x.2 • x.1, β₀ + x.2)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        simp only [Gplus, Finset.mem_filter]
        exact ⟨hx.2, by simpa using hx.1⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx₁ hx₂
        simp only [Prod.mk.injEq] at heq
        have ht : x₁.2 = x₂.2 := add_left_cancel heq.2
        have hm : x₁.1 = x₂.1 := by
          have h1 : x₁.2 • x₁.1 = x₁.2 • x₂.1 := by
            rw [← ht] at heq
            exact add_left_cancel heq.1
          exact smul_right_injective (Fin (m + 1) → F) hx₁.1 h1
        cases x₁; cases x₂
        simp only at hm ht
        subst hm; subst ht; rfl
      · intro p hp
        simp only [Gplus, Finset.mem_filter] at hp
        set t := p.2 - β₀
        have ht0 : t ≠ 0 := sub_ne_zero.mpr hp.2
        set m_dir : Fin (m + 1) → F := t⁻¹ • (p.1 - α₀)
        refine ⟨⟨m_dir, t⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          refine ⟨ht0, ?_⟩
          have h1 : α₀ + t • m_dir = p.1 := by
            simp [m_dir, smul_smul, mul_inv_cancel₀ ht0]
          have h2 : β₀ + t = p.2 := by simp [t]
          rw [h1, h2]; exact hp.1
        · ext i
          · simp [m_dir, smul_smul, mul_inv_cancel₀ ht0]
          · simp [t]
    have hex_m :
        ∃ m_dir : Fin (m + 1) → F, M ≤
          (Finset.univ.filter (fun t : F => t ≠ 0 ∧ (α₀ + t • m_dir, β₀ + t) ∈ G)).card := by
      by_contra hall
      push Not at hall
      have hle : Gplus.card ≤ (M - 1) * q ^ (m + 1) := by
        rw [← hsum_m]
        calc ∑ m_dir : Fin (m + 1) → F,
              (Finset.univ.filter (fun t : F => t ≠ 0 ∧ (α₀ + t • m_dir, β₀ + t) ∈ G)).card
            ≤ ∑ _m_dir : Fin (m + 1) → F, (M - 1) :=
                Finset.sum_le_sum (fun m_dir _ => Nat.le_sub_one_of_lt (hall m_dir))
          _ = q ^ (m + 1) * (M - 1) := by simp [q]
          _ = (M - 1) * q ^ (m + 1) := mul_comm _ _
      omega
    rcases hex_m with ⟨m_dir, hm_dir⟩
    -- Step 6: Apply Line CA
    let W0 : I → F := V₀ + ∑ r : Fin (m + 1), α₀ r • V r
    let W1 : I → F := (∑ r : Fin (m + 1), m_dir r • V r) + Ulast
    have hW0_norm : hammingNorm W0 ≤ e := by
      refine le_trans (Finset.card_le_card ?_) hEs_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W0, Es] at hi ⊢
      by_contra hnot
      push Not at hnot
      apply hi
      simp [hnot.1, hnot.2]
    have hline_card :
        M < (Finset.univ.filter (fun t : F =>
          ∃ P ∈ C, hammingDist (W0 + t • W1) P ≤ e)).card := by
      let S_nz := Finset.univ.filter (fun t : F => t ≠ 0 ∧ (α₀ + t • m_dir, β₀ + t) ∈ G)
      let S_all := Finset.univ.filter (fun t : F =>
        ∃ P ∈ C, hammingDist (W0 + t • W1) P ≤ e)
      have h0_mem : (0 : F) ∈ S_all := by
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, zero_smul, add_zero]
        exact ⟨0, C.zero_mem, by simpa [hammingDist_zero_right] using hW0_norm⟩
      have h0_not : (0 : F) ∉ S_nz := by simp [S_nz]
      have hsub : insert (0 : F) S_nz ⊆ S_all := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact h0_mem
        · simp only [S_nz, G, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rcases ht.2 with ⟨P, hP, hdist⟩
          simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
          let Qlin : I → F := Q₀ + ∑ r : Fin (m + 1), (α₀ r + t * m_dir r) • Q r
          have hQlin : Qlin ∈ C :=
            C.add_mem hQ₀ (C.sum_mem fun r _ => C.smul_mem _ (hQ r))
          refine ⟨P - Qlin, C.sub_mem hP hQlin, ?_⟩
          have heq :
              (W0 + t • W1) - (P - Qlin) =
              ((U₀ + (β₀ + t) • Ulast) + ∑ r : Fin (m + 1), (α₀ + t • m_dir) r • Uhead r) - P := by
            ext i
            simp only [W0, W1, V₀, V, Qlin, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
              Finset.sum_apply, smul_eq_mul]
            have hsum_r :
                ∑ r : Fin (m + 1), α₀ r * (Uhead r i - Q r i) +
                  t * ∑ r : Fin (m + 1), m_dir r * (Uhead r i - Q r i) +
                  ∑ r : Fin (m + 1), (α₀ r + t * m_dir r) * Q r i =
                ∑ r : Fin (m + 1), (α₀ r + t * m_dir r) * Uhead r i := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
            linear_combination hsum_r
          rw [hammingDist_eq_hammingNorm_sub, heq, ← hammingDist_eq_hammingNorm_sub]
          exact hdist
      calc M < S_nz.card + 1 := Nat.lt_succ_of_le hm_dir
        _ = (insert (0 : F) S_nz).card := (Finset.card_insert_of_notMem h0_not).symm
        _ ≤ S_all.card := Finset.card_le_card hsub
    rcases hline W0 W1 hline_card with ⟨R₀, hR₀, Rlast, hRlast, hER⟩
    have hR0_dist : hammingDist W0 R₀ ≤ e := by
      refine le_trans (Finset.card_le_card ?_) hER
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Or.inl hi
    have hR0_zero : R₀ = 0 :=
      unique_decoding_eq hd he hR₀ C.zero_mem hR0_dist (by simpa [hammingDist_zero_right] using hW0_norm)
    subst hR0_zero
    let P₀ : I → F := Q₀ - β₀ • Rlast
    let P : Fin (m + 1 + 1) → (I → F) := Fin.snoc (α := fun _ => I → F) Q Rlast
    have hP₀ : P₀ ∈ C := C.sub_mem hQ₀ (C.smul_mem β₀ hRlast)
    have hP : ∀ r : Fin (m + 1 + 1), P r ∈ C := by
      intro r
      refine Fin.lastCases ?_ ?_ r
      · simpa [P] using hRlast
      · intro j; simpa [P] using hQ j
    refine ⟨P₀, hP₀, P, hP, le_trans (Finset.card_le_card ?_) hER⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply] at hi ⊢
    by_cases hiEs : i ∈ Es
    · left
      have hne := hα₀ i hiEs
      simpa [W0, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hne
    · right
      simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_ne_iff] at hiEs
      have hV0i : V₀ i = 0 := hiEs.1
      have hVi : ∀ r : Fin (m + 1), V r i = 0 := hiEs.2
      have hUlast_ne : Ulast i ≠ Rlast i := by
        intro heq
        rcases hi with h0 | ⟨r, hr⟩
        · apply h0
          have : U₀ i + β₀ * Ulast i - Q₀ i = 0 := hV0i
          simp only [P₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [← heq]; linear_combination this
        · refine Fin.lastCases (motive := fun r => U r i ≠ P r i → False) ?_ ?_ r hr
          · simp [P, Ulast, heq]
          · intro j hj
            apply hj
            have := hVi j
            simp only [V, Uhead, P, Fin.snoc_castSucc, Pi.sub_apply, sub_eq_zero] at this ⊢
            exact this
      have hW1i : W1 i = Ulast i := by
        simp [W1, hVi]
      rw [hW1i]
      exact hUlast_ne

/-- Multilinear zero bound: a nonzero multilinear function `∑ b, (∏ j, if b j then r j else 1 - r j) * c b`
in `ℓ` variables vanishes on at most `ℓ * q^(ℓ - 1)` points of `F^ℓ`. -/
lemma card_multilinear_zeros_le :
    ∀ {ℓ : ℕ} (c : (Fin ℓ → Bool) → F), (∃ b, c b ≠ 0) →
      (Finset.univ.filter (fun r : Fin ℓ → F =>
        ∑ b : Fin ℓ → Bool, (∏ j : Fin ℓ, if b j then r j else 1 - r j) * c b = 0)).card ≤
        ℓ * (Fintype.card F) ^ (ℓ - 1)
  | 0, c, ⟨b, hb⟩ => by
    have hne : (Finset.univ.filter (fun r : Fin 0 → F =>
        ∑ b' : Fin 0 → Bool, (∏ j : Fin 0, if b' j then r j else 1 - r j) * c b' = 0)) = ∅ := by
      ext r
      have hsum :
          (∑ b' : Fin 0 → Bool, (∏ j : Fin 0, if b' j then r j else 1 - r j) * c b') = c b := by
        have h1 : ∀ b' : Fin 0 → Bool, b' = b := fun b' => funext (fun j => Fin.elim0 j)
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hne'; exact absurd (h1 b') hne'
        · intro h; exact absurd (Finset.mem_univ b) h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [hsum]; exact hb
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _
  | ℓ + 1, c, ⟨b₀, hb₀⟩ => by
    set q := Fintype.card F
    let cF : (Fin ℓ → Bool) → F := fun b' => c (Fin.cons false b')
    let cT : (Fin ℓ → Bool) → F := fun b' => c (Fin.cons true b')
    let evalF : (Fin ℓ → F) → F := fun r' =>
      ∑ b' : Fin ℓ → Bool, (∏ j : Fin ℓ, if b' j then r' j else 1 - r' j) * cF b'
    let evalT : (Fin ℓ → F) → F := fun r' =>
      ∑ b' : Fin ℓ → Bool, (∏ j : Fin ℓ, if b' j then r' j else 1 - r' j) * cT b'
    have hsplit : ∀ (r₀ : F) (r' : Fin ℓ → F),
        (∑ b : Fin (ℓ + 1) → Bool,
          (∏ j : Fin (ℓ + 1), if b j then Fin.cons (α := fun _ => F) r₀ r' j else 1 - Fin.cons (α := fun _ => F) r₀ r' j) * c b) =
        (1 - r₀) * evalF r' + r₀ * evalT r' := by
      intro r₀ r'
      let e : (Bool × (Fin ℓ → Bool)) ≃ (Fin (ℓ + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun b => (b 0, fun j => b j.succ)
          left_inv := fun ⟨a, b'⟩ => by ext <;> simp
          right_inv := fun b => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
      rw [← Equiv.sum_comp e]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Bool.false_eq_true, ↓reduceIte, mul_assoc, ← Finset.mul_sum, evalF, evalT, cF, cT]
      ring
    let Z := Finset.univ.filter (fun p : F × (Fin ℓ → F) =>
      (1 - p.1) * evalF p.2 + p.1 * evalT p.2 = 0)
    have hcard_eq :
        (Finset.univ.filter (fun r : Fin (ℓ + 1) → F =>
          ∑ b : Fin (ℓ + 1) → Bool,
            (∏ j : Fin (ℓ + 1), if b j then r j else 1 - r j) * c b = 0)).card = Z.card := by
      refine Finset.card_bij (fun r _ => (r 0, fun j => r j.succ)) ?_ ?_ ?_
      · intro r hr
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hr_eq : Fin.cons (r 0) (fun j => r j.succ) = r := by
          ext j; refine Fin.cases ?_ ?_ j <;> simp
        rw [← hsplit (r 0) (fun j => r j.succ), hr_eq]
        exact hr
      · intro r₁ _ r₂ _ h
        simp only [Prod.mk.injEq] at h
        ext j; refine Fin.cases ?_ ?_ j
        · exact h.1
        · intro k; exact congr_fun h.2 k
      · intro p hp
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Fin.cons p.1 p.2, ?_, by ext <;> simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsplit p.1 p.2]
        exact hp
    rw [hcard_eq]
    let Z_bad : Finset (Fin ℓ → F) := Finset.univ.filter (fun r' => evalF r' = 0 ∧ evalT r' = 0)
    have hZ_sum :
        Z.card = ∑ r' : Fin ℓ → F,
          (Finset.univ.filter (fun r₀ : F => (1 - r₀) * evalF r' + r₀ * evalT r' = 0)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · intro p hp; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.2 h.1
      · rintro ⟨r', r₀⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
        exact ⟨(r₀, r'), by simp [Z, h], rfl⟩
    have hslice_le : ∀ r' : Fin ℓ → F,
        (Finset.univ.filter (fun r₀ : F => (1 - r₀) * evalF r' + r₀ * evalT r' = 0)).card ≤
          if r' ∈ Z_bad then q else 1 := by
      intro r'
      split_ifs with hr'
      · exact Finset.card_le_univ _
      · simp only [Z_bad, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hr'
        by_cases hdiff : evalT r' - evalF r' = 0
        · have heq : evalT r' = evalF r' := sub_eq_zero.mp hdiff
          have hne : evalF r' ≠ 0 := by
            rcases hr' with h | h
            · exact h
            · rw [← heq]; exact h
          have hemp : Finset.univ.filter (fun r₀ : F => (1 - r₀) * evalF r' + r₀ * evalT r' = 0) = ∅ := by
            ext r₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rw [heq]
            have : (1 - r₀) * evalF r' + r₀ * evalF r' = evalF r' := by ring
            rw [this]; exact hne
          rw [hemp]; simp
        · refine Finset.card_le_one.mpr ?_
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hmul : (a - b) * (evalT r' - evalF r') = 0 := by linear_combination ha - hb
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff)
    have hZbad_le : Z_bad.card ≤ ℓ * q ^ (ℓ - 1) := by
      cases hb0_head : b₀ 0
      · have hcF : ∃ b', cF b' ≠ 0 := by
          refine ⟨fun j => b₀ j.succ, ?_⟩
          have : Fin.cons false (fun j => b₀ j.succ) = b₀ := by
            ext j; refine Fin.cases ?_ ?_ j
            · simp [hb0_head]
            · simp
          simpa [cF, this] using hb₀
        refine le_trans (Finset.card_le_card ?_) (card_multilinear_zeros_le cF hcF)
        intro r' hr'
        simp only [Z_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
        exact hr'.1
      · have hcT : ∃ b', cT b' ≠ 0 := by
          refine ⟨fun j => b₀ j.succ, ?_⟩
          have : Fin.cons true (fun j => b₀ j.succ) = b₀ := by
            ext j; refine Fin.cases ?_ ?_ j
            · simp [hb0_head]
            · simp
          simpa [cT, this] using hb₀
        refine le_trans (Finset.card_le_card ?_) (card_multilinear_zeros_le cT hcT)
        intro r' hr'
        simp only [Z_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
        exact hr'.2
    rw [hZ_sum]
    calc ∑ r' : Fin ℓ → F,
          (Finset.univ.filter (fun r₀ : F => (1 - r₀) * evalF r' + r₀ * evalT r' = 0)).card
        ≤ ∑ r' : Fin ℓ → F, (if r' ∈ Z_bad then q else 1) :=
            Finset.sum_le_sum (fun r' _ => hslice_le r')
      _ ≤ ∑ r' : Fin ℓ → F, ((if r' ∈ Z_bad then q else 0) + 1) := by
            refine Finset.sum_le_sum fun r' _ => ?_
            split_ifs <;> omega
      _ = Z_bad.card * q + q ^ ℓ := by
            rw [Finset.sum_add_distrib]
            simp [q]
      _ ≤ (ℓ * q ^ (ℓ - 1)) * q + q ^ ℓ := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_right q hZbad_le) _
      _ = (ℓ + 1) * q ^ ℓ := by
            cases ℓ with
            | zero => simp
            | succ k =>
              simp only [Nat.add_sub_cancel]
              rw [mul_assoc, ← pow_succ]
              ring

/-- Universal black-box Line-to-Diamond–Posen Tensor Batching Correlated Agreement theorem:
for ANY linear code `C` with unique decoding (`2 * e < d`) and Line CA threshold `M`
(with `e = 0 ∨ e + 1 ≤ M`), Diamond–Posen `ℓ`-variable tensor batching (`ℓ ≥ 1`) achieves
correlated agreement with threshold `ℓ * M * q^(ℓ - 1)`. -/
theorem hasTensorBatchCA_of_hasLineCA {C : Submodule F (I → F)} {d e M : ℕ}
    (hd : MinDistGe C d) (he : 2 * e < d) (hM : e = 0 ∨ e + 1 ≤ M)
    (hline : HasLineCA C e M) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → HasTensorBatchCA C ℓ e M := by
  suffices h : ∀ m : ℕ, HasTensorBatchCA C (m + 1) e M by
    intro ℓ hℓ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
    exact h m
  intro m
  induction m with
  | zero =>
    intro U hcard
    simp only [Nat.zero_add, one_mul, Nat.sub_self, pow_zero, mul_one] at hcard
    let U₀ : I → F := U (fun _ => false)
    let U₁ : I → F := U (fun _ => true)
    have hbatch : ∀ r : Fin 1 → F, tensorBatch U r = U₀ + r 0 • (U₁ - U₀) := by
      intro r
      unfold tensorBatch
      let eB : Bool ≃ (Fin 1 → Bool) :=
        { toFun := fun b _ => b
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun j => by fin_cases j; rfl }
      rw [← Equiv.sum_comp eB, Fintype.sum_bool]
      ext i
      simp only [eB, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
        Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, U₀, U₁]
      ring
    have hcard' : M < (Finset.univ.filter (fun α : F =>
        ∃ P ∈ C, hammingDist (U₀ + α • (U₁ - U₀)) P ≤ e)).card := by
      refine lt_of_lt_of_le hcard ?_
      refine Finset.card_le_card_of_injOn (fun (r : Fin 1 → F) => r 0) ?_ ?_
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← hbatch r]; exact hr
      · intro r₁ _ r₂ _ h
        ext j; fin_cases j; exact h
    rcases hline U₀ (U₁ - U₀) hcard' with ⟨P₀, hP₀, Pdiff, hPdiff, hE⟩
    let P : (Fin 1 → Bool) → (I → F) := fun b => if b 0 then P₀ + Pdiff else P₀
    refine ⟨P, ?_, le_trans (Finset.card_le_card ?_) hE⟩
    · intro b
      dsimp only [P]
      split_ifs
      · exact C.add_mem hP₀ hPdiff
      · exact hP₀
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rcases hi with ⟨b, hb⟩
      by_cases hb0 : b 0 = true
      · have hbeq : b = (fun _ => true) := funext (fun j => by fin_cases j; exact hb0)
        subst hbeq
        simp only [P, ↓reduceIte, Pi.add_apply] at hb
        by_contra hnot
        push Not at hnot
        apply hb
        have h1 : U₀ i = P₀ i := hnot.1
        have h2 : U₁ i - U₀ i = Pdiff i := hnot.2
        change U₁ i = P₀ i + Pdiff i
        linear_combination h1 + h2
      · have hbf : b 0 = false := Bool.eq_false_iff.mpr hb0
        have hbeq : b = (fun _ => false) := funext (fun j => by fin_cases j; exact hbf)
        subst hbeq
        simp only [P, Bool.false_eq_true, ↓reduceIte] at hb
        exact Or.inl hb
  | succ m ih =>
    intro U hcard
    have hℓ1 : 1 ≤ m + 1 := Nat.succ_pos m
    set q := Fintype.card F
    let Uf : (Fin (m + 1) → Bool) → (I → F) := fun b' => U (Fin.cons false b')
    let Ut : (Fin (m + 1) → Bool) → (I → F) := fun b' => U (Fin.cons true b')
    have hsplit_batch : ∀ (r₀ : F) (r' : Fin (m + 1) → F),
        tensorBatch U (Fin.cons (α := fun _ => F) r₀ r') =
          tensorBatch Uf r' + r₀ • (tensorBatch Ut r' - tensorBatch Uf r') := by
      intro r₀ r'
      unfold tensorBatch
      let eB : (Bool × (Fin (m + 1) → Bool)) ≃ (Fin (m + 1 + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun b => (b 0, fun j => b j.succ)
          left_inv := fun ⟨a, b'⟩ => by ext <;> simp
          right_inv := fun b => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
      rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Fintype.sum_bool]
      ext i
      simp only [eB, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Bool.false_eq_true, ↓reduceIte, Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Uf, Ut, mul_assoc, ← Finset.mul_sum]
      ring
    let G : Finset (F × (Fin (m + 1) → F)) := Finset.univ.filter (fun p =>
      ∃ P ∈ C, hammingDist (tensorBatch U (Fin.cons (α := fun _ => F) p.1 p.2)) P ≤ e)
    have hGcard : (m + 1 + 1) * M * q ^ (m + 1) < G.card := by
      have hcard_eq :
          G.card = (Finset.univ.filter (fun r : Fin (m + 1 + 1) → F =>
            ∃ P ∈ C, hammingDist (tensorBatch U r) P ≤ e)).card := by
        refine Finset.card_bij (fun (p : F × (Fin (m + 1) → F)) _ => Fin.cons (α := fun _ => F) p.1 p.2) ?_ ?_ ?_
        · intro p hp; simpa [G] using hp
        · intro p₁ _ p₂ _ h
          refine Prod.ext ?_ (funext fun j => ?_)
          · simpa using congr_fun h 0
          · simpa using congr_fun h j.succ
        · intro r hr
          refine ⟨(r 0, fun j => r j.succ), ?_, ?_⟩
          · have hcons : Fin.cons (α := fun _ => F) (r 0) (fun j => r j.succ) = r := by
              ext j; refine Fin.cases ?_ ?_ j <;> simp
            simpa [G, hcons] using hr
          · ext j; refine Fin.cases ?_ ?_ j <;> simp
      rw [hcard_eq]
      simpa [q] using hcard
    let H : Finset (Fin (m + 1) → F) := Finset.univ.filter (fun r' =>
      M < (Finset.univ.filter (fun r₀ : F => (r₀, r') ∈ G)).card)
    have hHcard : (m + 1) * M * q ^ (m + 1 - 1) < H.card := by
      have hsum :
          G.card = ∑ r' : Fin (m + 1) → F,
            (Finset.univ.filter (fun r₀ : F => (r₀, r') ∈ G)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro p hp; simp [hp]
        · intro p₁ _ p₂ _ h
          cases p₁; cases p₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.2 h.1
        · rintro ⟨r', r₀⟩ h
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
          exact ⟨(r₀, r'), h, rfl⟩
      have hle : G.card ≤ H.card * q + q ^ (m + 1) * M := by
        rw [hsum]
        calc ∑ r' : Fin (m + 1) → F, (Finset.univ.filter (fun r₀ : F => (r₀, r') ∈ G)).card
            ≤ ∑ r' : Fin (m + 1) → F, ((if r' ∈ H then q else 0) + M) := by
                refine Finset.sum_le_sum fun r' _ => ?_
                by_cases hr' : r' ∈ H
                · simp only [hr', ↓reduceIte]
                  exact le_trans (Finset.card_le_univ _) (Nat.le_add_right q M)
                · simp only [hr', ↓reduceIte, zero_add]
                  simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr'
                  exact hr'
          _ = H.card * q + q ^ (m + 1) * M := by
                rw [Finset.sum_add_distrib]
                simp [q]
      have hmul_lt : (m + 1) * M * q ^ (m + 1) < H.card * q := by
        have h1 : (m + 1 + 1) * M * q ^ (m + 1) = (m + 1) * M * q ^ (m + 1) + q ^ (m + 1) * M := by ring
        omega
      have hpow : q ^ (m + 1) = q ^ (m + 1 - 1) * q := by
        have : m + 1 - 1 + 1 = m + 1 := Nat.sub_add_cancel hℓ1
        rw [← pow_succ, this]
      rw [hpow, ← mul_assoc] at hmul_lt
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hH_close : ∀ r' ∈ H,
        ∃ Qf ∈ C, ∃ Qt ∈ C,
          (Finset.univ.filter (fun i : I =>
            tensorBatch Uf r' i ≠ Qf i ∨ tensorBatch Ut r' i ≠ Qt i)).card ≤ e := by
      intro r' hr'
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      have hline_arg :
          M < (Finset.univ.filter (fun r₀ : F =>
            ∃ P ∈ C, hammingDist (tensorBatch Uf r' + r₀ • (tensorBatch Ut r' - tensorBatch Uf r')) P ≤ e)).card := by
        have heq_set :
            Finset.univ.filter (fun r₀ : F => (r₀, r') ∈ G) =
            Finset.univ.filter (fun r₀ : F =>
              ∃ P ∈ C, hammingDist (tensorBatch Uf r' + r₀ • (tensorBatch Ut r' - tensorBatch Uf r')) P ≤ e) := by
          ext r₀; simp [G, hsplit_batch]
        rw [← heq_set]
        exact hr'
      rcases hline (tensorBatch Uf r') (tensorBatch Ut r' - tensorBatch Uf r') hline_arg with
        ⟨Qf, hQf, Qdiff, hQdiff, hE⟩
      refine ⟨Qf, hQf, Qf + Qdiff, C.add_mem hQf hQdiff, le_trans (Finset.card_le_card ?_) hE⟩
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.sub_apply] at hi ⊢
      by_contra hnot
      push Not at hnot
      rcases hi with hf | ht
      · exact hf hnot.1
      · apply ht
        linear_combination hnot.1 + hnot.2
    have hHf : (m + 1) * M * q ^ (m + 1 - 1) <
        (Finset.univ.filter (fun r' : Fin (m + 1) → F =>
          ∃ P ∈ C, hammingDist (tensorBatch Uf r') P ≤ e)).card := by
      refine lt_of_lt_of_le hHcard (Finset.card_le_card fun r' hr' => ?_)
      rcases hH_close r' hr' with ⟨Qf, hQf, _, _, hE⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Qf, hQf, le_trans (Finset.card_le_card ?_) hE⟩
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Or.inl hi
    have hHt : (m + 1) * M * q ^ (m + 1 - 1) <
        (Finset.univ.filter (fun r' : Fin (m + 1) → F =>
          ∃ P ∈ C, hammingDist (tensorBatch Ut r') P ≤ e)).card := by
      refine lt_of_lt_of_le hHcard (Finset.card_le_card fun r' hr' => ?_)
      rcases hH_close r' hr' with ⟨_, _, Qt, hQt, hE⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Qt, hQt, le_trans (Finset.card_le_card ?_) hE⟩
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Or.inr hi
    rcases ih Uf hHf with ⟨Pf, hPf, hEf⟩
    rcases ih Ut hHt with ⟨Pt, hPt, hEt⟩
    let P : (Fin (m + 1 + 1) → Bool) → (I → F) := fun b =>
      if b 0 then Pt (fun j => b j.succ) else Pf (fun j => b j.succ)
    have hP : ∀ b, P b ∈ C := by
      intro b
      dsimp only [P]
      split_ifs
      · exact hPt _
      · exact hPf _
    refine ⟨P, hP, ?_⟩
    by_contra hEgt
    push Not at hEgt
    rcases hM with rfl | hM_ge
    · have hEf0 : ∀ i : I, ∀ b' : Fin (m + 1) → Bool, Uf b' i = Pf b' i := by
        intro i b'
        by_contra hne
        have hpos : 0 < (Finset.univ.filter (fun i : I => ∃ b', Uf b' i ≠ Pf b' i)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b', hne⟩⟩⟩
        omega
      have hEt0 : ∀ i : I, ∀ b' : Fin (m + 1) → Bool, Ut b' i = Pt b' i := by
        intro i b'
        by_contra hne
        have hpos : 0 < (Finset.univ.filter (fun i : I => ∃ b', Ut b' i ≠ Pt b' i)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b', hne⟩⟩⟩
        omega
      have hemp : Finset.univ.filter (fun i : I => ∃ b : Fin (m + 1 + 1) → Bool, U b i ≠ P b i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨b, hb⟩
        apply hb
        cases hb0 : b 0
        · have hcons : Fin.cons false (fun j => b j.succ) = b := by
            ext j; refine Fin.cases ?_ ?_ j <;> simp [hb0]
          simpa [P, hb0, Uf, hcons] using hEf0 i (fun j => b j.succ)
        · have hcons : Fin.cons true (fun j => b j.succ) = b := by
            ext j; refine Fin.cases ?_ ?_ j <;> simp [hb0]
          simpa [P, hb0, Ut, hcons] using hEt0 i (fun j => b j.succ)
      rw [hemp, Finset.card_empty] at hEgt
      omega
    · rcases Finset.exists_subset_card_eq hEgt with ⟨S, hSE, hScard⟩
      have hS_side : ∀ i ∈ S,
          (∃ b' : Fin (m + 1) → Bool, Uf b' i ≠ Pf b' i) ∨
          (∃ b' : Fin (m + 1) → Bool, Ut b' i ≠ Pt b' i) := by
        intro i hi
        have hiE := hSE hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiE
        rcases hiE with ⟨b, hb⟩
        cases hb0 : b 0
        · left
          refine ⟨fun j => b j.succ, ?_⟩
          have hcons : Fin.cons false (fun j => b j.succ) = b := by
            ext j; refine Fin.cases ?_ ?_ j <;> simp [hb0]
          simpa [Uf, hcons, P, hb0] using hb
        · right
          refine ⟨fun j => b j.succ, ?_⟩
          have hcons : Fin.cons true (fun j => b j.succ) = b := by
            ext j; refine Fin.cases ?_ ?_ j <;> simp [hb0]
          simpa [Ut, hcons, P, hb0] using hb
      let bad : Finset (Fin (m + 1) → F) :=
        S.biUnion (fun i => Finset.univ.filter (fun r' : Fin (m + 1) → F =>
          tensorBatch Uf r' i = tensorBatch Pf r' i ∧
          tensorBatch Ut r' i = tensorBatch Pt r' i))
      have hbad_le : bad.card ≤ (e + 1) * ((m + 1) * q ^ (m + 1 - 1)) := by
        calc bad.card
            ≤ ∑ i ∈ S, (Finset.univ.filter (fun r' : Fin (m + 1) → F =>
                tensorBatch Uf r' i = tensorBatch Pf r' i ∧
                tensorBatch Ut r' i = tensorBatch Pt r' i)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ S, ((m + 1) * q ^ (m + 1 - 1)) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rcases hS_side i hi with ⟨b', hb'⟩ | ⟨b', hb'⟩
                · refine le_trans (Finset.card_le_card ?_)
                    (card_multilinear_zeros_le (fun b => Uf b i - Pf b i) ⟨b', sub_ne_zero.mpr hb'⟩)
                  intro r' hr'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
                  have := congr_arg (fun x => x - tensorBatch Pf r' i) hr'.1
                  simp only [sub_self, tensorBatch, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    ← Finset.sum_sub_distrib, ← mul_sub] at this
                  exact this
                · refine le_trans (Finset.card_le_card ?_)
                    (card_multilinear_zeros_le (fun b => Ut b i - Pt b i) ⟨b', sub_ne_zero.mpr hb'⟩)
                  intro r' hr'
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
                  have := congr_arg (fun x => x - tensorBatch Pt r' i) hr'.2
                  simp only [sub_self, tensorBatch, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    ← Finset.sum_sub_distrib, ← mul_sub] at this
                  exact this
          _ = (e + 1) * ((m + 1) * q ^ (m + 1 - 1)) := by rw [Finset.sum_const, smul_eq_mul, hScard]
      have hbad_lt : bad.card < H.card := by
        calc bad.card
            ≤ (e + 1) * ((m + 1) * q ^ (m + 1 - 1)) := hbad_le
          _ = (m + 1) * (e + 1) * q ^ (m + 1 - 1) := by ring
          _ ≤ (m + 1) * M * q ^ (m + 1 - 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (m + 1) hM_ge)
          _ < H.card := hHcard
      have hne : (H \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      rcases hne with ⟨r', hr'⟩
      rw [Finset.mem_sdiff] at hr'
      rcases hH_close r' hr'.1 with ⟨Qf, hQf, Qt, hQt, hE_r'⟩
      have hPf_mem : tensorBatch Pf r' ∈ C :=
        C.sum_mem fun b' _ => C.smul_mem _ (hPf b')
      have hPt_mem : tensorBatch Pt r' ∈ C :=
        C.sum_mem fun b' _ => C.smul_mem _ (hPt b')
      have hdist_Pf : hammingDist (tensorBatch Uf r') (tensorBatch Pf r') ≤ e := by
        refine le_trans (Finset.card_le_card ?_) hEf
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hnot; push Not at hnot; apply hi
        simp only [tensorBatch, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun b' _ => by rw [hnot b']
      have hdist_Pt : hammingDist (tensorBatch Ut r') (tensorBatch Pt r') ≤ e := by
        refine le_trans (Finset.card_le_card ?_) hEt
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hnot; push Not at hnot; apply hi
        simp only [tensorBatch, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun b' _ => by rw [hnot b']
      have hdist_Qf : hammingDist (tensorBatch Uf r') Qf ≤ e := by
        refine le_trans (Finset.card_le_card ?_) hE_r'
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inl hi
      have hdist_Qt : hammingDist (tensorBatch Ut r') Qt ≤ e := by
        refine le_trans (Finset.card_le_card ?_) hE_r'
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inr hi
      have hQf_eq : Qf = tensorBatch Pf r' :=
        unique_decoding_eq hd he hQf hPf_mem hdist_Qf hdist_Pf
      have hQt_eq : Qt = tensorBatch Pt r' :=
        unique_decoding_eq hd he hQt hPt_mem hdist_Qt hdist_Pt
      rw [hQf_eq, hQt_eq] at hE_r'
      have hS_sub : S ⊆ Finset.univ.filter (fun i : I =>
          tensorBatch Uf r' i ≠ tensorBatch Pf r' i ∨
          tensorBatch Ut r' i ≠ tensorBatch Pt r' i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hnot
        push Not at hnot
        exact hr'.2 (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩)
      have hle := le_trans (Finset.card_le_card hS_sub) hE_r'
      rw [hScard] at hle
      omega

end CorrelatedAgreement

end TensorRSProximity
