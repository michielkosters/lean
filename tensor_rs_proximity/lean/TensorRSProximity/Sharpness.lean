module

public import TensorRSProximity.MultiDimTensor

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open Finset

namespace TensorRSProximity

section Sharpness

variable {F : Type*} [Field F]

/-- **Sharpness Witness 1 (Uniqueness of Correlated Agreement Breaks at `e = d / 2`):**
For ANY linear code `C ⊆ (I → F)` containing a codeword `cStar ∈ C` of exact even Hamming weight
`2 * e` (`e ≥ 1`), splitting `supp(cStar) = A ⊔ B` (`|A| = |B| = e`) and setting
`U₀ = cStar|_A`, `U₁ = cStar|_B` produces a line `U₀ + α • U₁` where:
1. Every single point `α ∈ F` on the line has distance `≤ e` from `C`;
2. BOTH `(cStar, 0)` and `(0, cStar)` are valid correlated-agreement pairs in `C × C` with
   joint disagreement size `= e`;
3. `(cStar, 0) ≠ (0, cStar)` since `cStar ≠ 0`. -/
theorem uniqueness_breaks_at_half_minDist {I : Type*} [Fintype I]
    {C : Submodule F (I → F)} {e : ℕ} (he : 1 ≤ e)
    {cStar : I → F} (hcStar : cStar ∈ C) (hwt : hammingNorm cStar = 2 * e) :
    ∃ U₀ U₁ : I → F,
      (∀ α : F, ∃ P ∈ C, hammingDist (U₀ + α • U₁) P ≤ e) ∧
      ∃ P₀ ∈ C, ∃ P₁ ∈ C, ∃ Q₀ ∈ C, ∃ Q₁ ∈ C,
        (P₀ ≠ Q₀ ∨ P₁ ≠ Q₁) ∧
        (Finset.univ.filter (fun i : I => U₀ i ≠ P₀ i ∨ U₁ i ≠ P₁ i)).card = e ∧
        (Finset.univ.filter (fun i : I => U₀ i ≠ Q₀ i ∨ U₁ i ≠ Q₁ i)).card = e := by
  let supp : Finset I := Finset.univ.filter (fun i : I => cStar i ≠ 0)
  have hsupp_card : supp.card = 2 * e := hwt
  have he_le : e ≤ supp.card := by omega
  rcases Finset.exists_subset_card_eq he_le with ⟨A, hAsupp, hAcard⟩
  let B : Finset I := supp \ A
  have hBcard : B.card = e := by
    rw [Finset.card_sdiff_of_subset hAsupp, hsupp_card, hAcard]; omega
  let U₀ : I → F := fun i => if i ∈ A then cStar i else 0
  let U₁ : I → F := fun i => if i ∈ B then cStar i else 0
  have hcStar_ne : cStar ≠ 0 := by
    intro h0
    rw [h0] at hwt
    simp at hwt
    omega
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = supp := Finset.union_sdiff_of_subset hAsupp
  have hE1 : Finset.univ.filter (fun i : I => U₀ i ≠ cStar i ∨ U₁ i ≠ (0 : I → F) i) = B := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, U₀, U₁]
    constructor
    · rintro (h0 | h1)
      · by_cases hiA : i ∈ A
        · simp [hiA] at h0
        · simp only [hiA, ↓reduceIte] at h0
          have hisupp : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h0⟩
          exact Finset.mem_sdiff.mpr ⟨hisupp, hiA⟩
      · by_contra hiB
        simp [hiB] at h1
    · intro hiB
      right
      simp only [hiB, ↓reduceIte]
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiB).1).2
  have hE2 : Finset.univ.filter (fun i : I => U₀ i ≠ (0 : I → F) i ∨ U₁ i ≠ cStar i) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, U₀, U₁]
    constructor
    · rintro (h0 | h1)
      · by_contra hiA
        simp [hiA] at h0
      · by_cases hiB : i ∈ B
        · simp [hiB] at h1
        · simp only [hiB, ↓reduceIte] at h1
          have hisupp : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm h1⟩
          rw [← hunion, Finset.mem_union] at hisupp
          exact hisupp.resolve_right hiB
    · intro hiA
      left
      simp only [hiA, ↓reduceIte]
      exact (Finset.mem_filter.mp (hAsupp hiA)).2
  refine ⟨U₀, U₁, ?_, cStar, hcStar, 0, C.zero_mem, 0, C.zero_mem, cStar, hcStar,
    Or.inl hcStar_ne, by rw [hE1, hBcard], by rw [hE2, hAcard]⟩
  intro α
  refine ⟨cStar, hcStar, ?_⟩
  have hsub : Finset.univ.filter (fun i : I => (U₀ + α • U₁) i ≠ cStar i) ⊆ B := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    by_contra hiB
    apply hi
    by_cases hiA : i ∈ A
    · simp [U₀, U₁, hiA, hiB]
    · have hnotS : i ∉ supp := by
        rw [← hunion, Finset.mem_union]; push Not; exact ⟨hiA, hiB⟩
      have h0 : cStar i = 0 := by
        by_contra hne; exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [U₀, U₁, hiA, hiB, h0]
  calc hammingDist (U₀ + α • U₁) cStar
      ≤ B.card := Finset.card_le_card hsub
    _ = e := hBcard

/-- **Instantiation of Sharpness Witness 1 for EVERY `m`-Fold RS Tensor Code with Even Minimum Distance:**
For any `c : RSChain F m` whose minimum distance `c.totalDist = ∏ d_r` is even (`2 * e`),
uniqueness of correlated agreement breaks at `e = c.totalDist / 2`! -/
theorem multiDimTensorRS_uniqueness_breaks_at_half_dist {m : ℕ} (c : RSChain F m)
    {e : ℕ} (heven : c.totalDist = 2 * e) :
    ∃ U₀ U₁ : c.Idx → F,
      (∀ α : F, ∃ P ∈ c.code, hammingDist (U₀ + α • U₁) P ≤ e) ∧
      ∃ P₀ ∈ c.code, ∃ P₁ ∈ c.code, ∃ Q₀ ∈ c.code, ∃ Q₁ ∈ c.code,
        (P₀ ≠ Q₀ ∨ P₁ ≠ Q₁) ∧
        (Finset.univ.filter (fun i : c.Idx => U₀ i ≠ P₀ i ∨ U₁ i ≠ P₁ i)).card = e ∧
        (Finset.univ.filter (fun i : c.Idx => U₀ i ≠ Q₀ i ∨ U₁ i ≠ Q₁ i)).card = e := by
  have he1 : 1 ≤ e := by have := c.totalDist_pos; omega
  rcases c.exists_minWeight with ⟨cStar, hcStar, hwt⟩
  exact uniqueness_breaks_at_half_minDist he1 hcStar (hwt.trans heven)

/-- **Sharpness Witness 2 (Lower Bound `M ≥ e + 1` is Necessary for EVERY Linear Code):**
For ANY linear code `C ⊆ (I → F)` of minimum distance `≥ d` with `2 * e < d` and `1 ≤ e`,
provided `e + 1 ≤ |I|` and `e + 1 ≤ |F|`, there exist words `U₀, U₁ : I → F` such that:
1. At least `e + 1` distinct points `α ∈ F` satisfy `dist(U₀ + α • U₁, C) ≤ e`;
2. NO codeword pair `(P₀, P₁) ∈ C × C` achieves joint disagreement `≤ e`.
Therefore ANY valid Line CA threshold `M` MUST satisfy `M ≥ e + 1`! -/
theorem threshold_ge_e_add_one_necessary [Fintype F] {I : Type*} [Fintype I]
    {C : Submodule F (I → F)} {d e : ℕ}
    (hd : MinDistGe C d) (he : 2 * e < d) (he1 : 1 ≤ e)
    (hI : e + 1 ≤ Fintype.card I) (hF : e + 1 ≤ Fintype.card F) :
    ∃ U₀ U₁ : I → F,
      e + 1 ≤ (Finset.univ.filter (fun α : F =>
        ∃ P ∈ C, hammingDist (U₀ + α • U₁) P ≤ e)).card ∧
      ∀ P₀ ∈ C, ∀ P₁ ∈ C,
        e < (Finset.univ.filter (fun i : I => U₀ i ≠ P₀ i ∨ U₁ i ≠ P₁ i)).card := by
  have hI' : e + 1 ≤ (Finset.univ : Finset I).card := by simpa using hI
  have hF' : e + 1 ≤ (Finset.univ : Finset F).card := by simpa using hF
  rcases Finset.exists_subset_card_eq hI' with ⟨S, _, hScard⟩
  rcases Finset.exists_subset_card_eq hF' with ⟨A, _, hAcard⟩
  let eS : Fin (e + 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let eA : Fin (e + 1) ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).symm
  let s_pt : Fin (e + 1) → I := fun r => (eS r).1
  let α_pt : Fin (e + 1) → F := fun r => (eA r).1
  have hs_inj : Function.Injective s_pt := fun r₁ r₂ h => eS.injective (Subtype.ext h)
  have hα_inj : Function.Injective α_pt := fun r₁ r₂ h => eA.injective (Subtype.ext h)
  let U₀ : I → F := fun i => if hi : i ∈ S then α_pt (eS.symm ⟨i, hi⟩) else 0
  let U₁ : I → F := fun i => if i ∈ S then -1 else 0
  refine ⟨U₀, U₁, ?_, ?_⟩
  · -- Part 1: Every `α ∈ A` (`|A| = e + 1`) gives `hammingDist (U₀ + α • U₁) 0 ≤ e`!
    have hA_sub : A ⊆ Finset.univ.filter (fun α : F =>
        ∃ P ∈ C, hammingDist (U₀ + α • U₁) P ≤ e) := by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨0, C.zero_mem, ?_⟩
      let r : Fin (e + 1) := eA.symm ⟨α, hα⟩
      have hα_eq : α_pt r = α := by simp [α_pt, r]
      have hsub : Finset.univ.filter (fun i : I => (U₀ + α • U₁) i ≠ (0 : I → F) i) ⊆
          S.erase (s_pt r) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at hi
        by_cases hiS : i ∈ S
        · refine Finset.mem_erase.mpr ⟨?_, hiS⟩
          intro hieq
          apply hi
          have hsymm : eS.symm ⟨i, hiS⟩ = r := by
            apply eS.injective
            rw [Equiv.apply_symm_apply]
            exact Subtype.ext hieq
          simp only [U₀, U₁, hiS, ↓reduceDIte, ↓reduceIte, hsymm, hα_eq]
          ring
        · exfalso; apply hi; simp [U₀, U₁, hiS]
      calc hammingDist (U₀ + α • U₁) 0
          ≤ (S.erase (s_pt r)).card := Finset.card_le_card hsub
        _ = e := by rw [Finset.card_erase_of_mem (eS r).2, hScard]; omega
    rw [← hAcard]
    exact Finset.card_le_card hA_sub
  · -- Part 2: No `(P₀, P₁) ∈ C × C` can have joint disagreement `|E| ≤ e`!
    intro P₀ hP₀ P₁ hP₁
    by_contra hle
    push Not at hle
    let E : Finset I := Finset.univ.filter (fun i : I => U₀ i ≠ P₀ i ∨ U₁ i ≠ P₁ i)
    have hE_le : E.card ≤ e := hle
    -- For ANY `r : Fin (e + 1)`, `P₀ + α_pt r • P₁ = 0` because its support has size `≤ 2 * e < d`!
    have hlin0 : ∀ r : Fin (e + 1), P₀ + α_pt r • P₁ = 0 := by
      intro r
      have hnorm : hammingNorm (P₀ + α_pt r • P₁) ≤ 2 * e := by
        by_cases hrE : s_pt r ∈ E
        · have hsub : Finset.univ.filter (fun i : I => (P₀ + α_pt r • P₁) i ≠ 0) ⊆ S ∪ E := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            by_contra hnot
            rw [Finset.mem_union] at hnot
            push Not at hnot
            have hnotE : U₀ i = P₀ i ∧ U₁ i = P₁ i := by
              have := hnot.2
              simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at this
              exact this
            apply hi
            simp [← hnotE.1, ← hnotE.2, U₀, U₁, hnot.1]
          have hinter : 1 ≤ (S ∩ E).card :=
            Finset.card_pos.mpr ⟨s_pt r, Finset.mem_inter.mpr ⟨(eS r).2, hrE⟩⟩
          have hunion_card := Finset.card_union_add_card_inter S E
          calc hammingNorm (P₀ + α_pt r • P₁)
              ≤ (S ∪ E).card := Finset.card_le_card hsub
            _ ≤ 2 * e := by omega
        · have hsub : Finset.univ.filter (fun i : I => (P₀ + α_pt r • P₁) i ≠ 0) ⊆
              (S ∪ E).erase (s_pt r) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hieq
              subst hieq
              have heqE : U₀ (s_pt r) = P₀ (s_pt r) ∧ U₁ (s_pt r) = P₁ (s_pt r) := by
                simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hrE
                exact hrE
              apply hi
              have hsr : s_pt r ∈ S := (eS r).2
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← heqE.1, ← heqE.2,
                U₀, U₁, hsr, ↓reduceDIte, ↓reduceIte]
              have hsymm : eS.symm ⟨s_pt r, hsr⟩ = r := eS.symm_apply_apply r
              rw [hsymm]; ring
            · by_contra hnot
              rw [Finset.mem_union] at hnot
              push Not at hnot
              have hnotE : U₀ i = P₀ i ∧ U₁ i = P₁ i := by
                have := hnot.2
                simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at this
                exact this
              apply hi
              simp [← hnotE.1, ← hnotE.2, U₀, U₁, hnot.1]
          have hmem_union : s_pt r ∈ S ∪ E := Finset.mem_union_left E (eS r).2
          have hunion_le : (S ∪ E).card ≤ S.card + E.card := Finset.card_union_le S E
          calc hammingNorm (P₀ + α_pt r • P₁)
              ≤ ((S ∪ E).erase (s_pt r)).card := Finset.card_le_card hsub
            _ = (S ∪ E).card - 1 := Finset.card_erase_of_mem hmem_union
            _ ≤ 2 * e := by omega
      by_contra hne
      have hd_le := hd _ (C.add_mem hP₀ (C.smul_mem (α_pt r) hP₁)) hne
      omega
    -- Apply `hlin0` to two distinct indices `r₀ = 0` and `r₁ = 1` (`1 ≤ e ⇒ 1 < e + 1`)!
    let r₀ : Fin (e + 1) := ⟨0, Nat.zero_lt_succ e⟩
    let r₁ : Fin (e + 1) := ⟨1, by omega⟩
    have hr_ne : r₀ ≠ r₁ := fun h => by have := congr_arg Fin.val h; simp [r₀, r₁] at this
    have hα_ne : α_pt r₁ - α_pt r₀ ≠ 0 := sub_ne_zero.mpr (fun h => hr_ne (hα_inj h).symm)
    have hP₁_zero : P₁ = 0 := by
      have h0 := hlin0 r₀
      have h1 := hlin0 r₁
      have hdiff : (α_pt r₁ - α_pt r₀) • P₁ = 0 := by
        calc (α_pt r₁ - α_pt r₀) • P₁ = (P₀ + α_pt r₁ • P₁) - (P₀ + α_pt r₀ • P₁) := by
              ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
          _ = 0 - 0 := by rw [h1, h0]
          _ = 0 := sub_self 0
      exact (smul_eq_zero.mp hdiff).resolve_left hα_ne
    -- Since `P₁ = 0`, `S ⊆ E`, giving `e + 1 ≤ e`!
    have hS_sub_E : S ⊆ E := by
      intro i hiS
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      right
      simp [U₁, hiS, hP₁_zero]
    have hle_card := Finset.card_le_card hS_sub_E
    omega

/-- **Instantiation of Sharpness Witness 2 for `m`-Fold RS Tensor Codes:**
`M ≥ e + 1` is necessary for EVERY `m`-fold RS tensor code (`1 ≤ e`, `2 * e < c.totalDist`,
`e + 1 ≤ |F|`). -/
theorem multiDimTensorRS_threshold_ge_e_add_one_necessary [Fintype F]
    {m : ℕ} (c : RSChain F m) {e : ℕ}
    (he : 2 * e < c.totalDist) (he1 : 1 ≤ e) (hF : e + 1 ≤ Fintype.card F) :
    ∃ U₀ U₁ : c.Idx → F,
      e + 1 ≤ (Finset.univ.filter (fun α : F =>
        ∃ P ∈ c.code, hammingDist (U₀ + α • U₁) P ≤ e)).card ∧
      ∀ P₀ ∈ c.code, ∀ P₁ ∈ c.code,
        e < (Finset.univ.filter (fun i : c.Idx => U₀ i ≠ P₀ i ∨ U₁ i ≠ P₁ i)).card := by
  have hI : e + 1 ≤ Fintype.card c.Idx := by
    rw [c.card_idx]
    have := c.totalDist_le_totalLen
    omega
  exact threshold_ge_e_add_one_necessary c.minDist he he1 hI hF

end Sharpness

end TensorRSProximity
