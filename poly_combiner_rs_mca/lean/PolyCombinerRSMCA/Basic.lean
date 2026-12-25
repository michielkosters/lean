module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace PolyCombinerRSMCA

open Polynomial Finset BigOperators

section BasicFieldDefs

variable {F : Type*} [Field F]

/-- Build a polynomial of degree at most `t` from its `t + 1` coefficients. -/
noncomputable def polyFromCoeffs (t : ℕ) (c : Fin (t + 1) → F) : Polynomial F :=
  ∑ i : Fin (t + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

lemma coeff_polyFromCoeffs (t : ℕ) (c : Fin (t + 1) → F) (m : ℕ) :
    (polyFromCoeffs t c).coeff m = if h : m < t + 1 then c ⟨m, h⟩ else 0 := by
  unfold polyFromCoeffs
  change (Polynomial.lcoeff F m) (∑ i : Fin (t + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      have hne : m ≠ (b : ℕ) := by
        intro heq
        apply hb
        exact Fin.ext heq.symm
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro b _
    have hne : m ≠ (b : ℕ) := by omega
    simp [hne]

lemma polyFromCoeffs_injective (t : ℕ) :
    Function.Injective (polyFromCoeffs (F := F) t) := by
  intro c₁ c₂ h
  funext i
  have hc := congr_arg (fun P => P.coeff (i : ℕ)) h
  simpa [coeff_polyFromCoeffs, i.isLt] using hc

lemma natDegree_polyFromCoeffs_le (t : ℕ) (c : Fin (t + 1) → F) :
    (polyFromCoeffs t c).natDegree ≤ t := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [coeff_polyFromCoeffs]
  have : ¬ m < t + 1 := by omega
  simp [this]

lemma polyFromCoeffs_coeff (t : ℕ) {P : Polynomial F} (hP : P.natDegree ≤ t) :
    polyFromCoeffs t (fun i : Fin (t + 1) => P.coeff (i : ℕ)) = P := by
  ext m
  rw [coeff_polyFromCoeffs]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

section DecidableFieldDefs

variable {F : Type*} [Field F] [DecidableEq F]

/-- The agreement set of a function `u : F → F` with a polynomial `h` on domain `D`. -/
def agreeSet (D : Finset F) (u : F → F) (h : Polynomial F) : Finset F :=
  D.filter (fun x => u x = h.eval x)

lemma mem_agreeSet {D : Finset F} {u : F → F} {h : Polynomial F} {x : F} :
    x ∈ agreeSet D u h ↔ x ∈ D ∧ u x = h.eval x := by
  simp [agreeSet]

lemma agreeSet_subset (D : Finset F) (u : F → F) (h : Polynomial F) :
    agreeSet D u h ⊆ D :=
  Finset.filter_subset _ _

/-- The polynomial combination `f(x) + P(x) * g(x)`. -/
def comb (f g : F → F) (P : Polynomial F) : F → F :=
  fun x => f x + P.eval x * g x

/-- Mutual Correlated Agreement on `D` with degree parameters `(k + t - 1, k - 1)` and size `B`. -/
def HasMCA (D : Finset F) (k t B : ℕ) (f g : F → F) : Prop :=
  ∃ (p r : Polynomial F),
    p.natDegree ≤ k + t - 1 ∧
    r.natDegree ≤ k - 1 ∧
    B ≤ (D.filter (fun x => f x = p.eval x ∧ g x = r.eval x)).card

/-- Out-of-Domain (OOD) / evaluation-constrained Mutual Correlated Agreement on `D`:
`(p, r) ∈ RS[D, k + t] × RS[D, k]` agree with `(f, g)` on at least `B` points of `D`
and satisfy the claimed evaluations `p(z j) = v j`, `r(z j) = w j` for all `j : Fin s`. -/
def HasOODMCA {s : ℕ} (D : Finset F) (k t B : ℕ) (f g : F → F) (z v w : Fin s → F) : Prop :=
  ∃ (p r : Polynomial F),
    p.natDegree ≤ k + t - 1 ∧
    r.natDegree ≤ k - 1 ∧
    B ≤ (D.filter (fun x => f x = p.eval x ∧ g x = r.eval x)).card ∧
    ∀ j : Fin s, p.eval (z j) = v j ∧ r.eval (z j) = w j

/-- A polynomial of `natDegree ≤ d` with more than `d` zeros in `S` must be `0`. -/
lemma eq_zero_of_eval_eq_zero_on_finset {P : Polynomial F} {S : Finset F} {d : ℕ}
    (hdeg : P.natDegree ≤ d) (hcard : d < S.card) (heval : ∀ x ∈ S, P.eval x = 0) :
    P = 0 := by
  by_contra hP
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact heval x hx
  have h1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
  have h3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Two polynomials of `natDegree ≤ d` agreeing on more than `d` points are equal. -/
lemma eq_of_eval_eq_on_finset {P Q : Polynomial F} {S : Finset F} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hcard : d < S.card)
    (heval : ∀ x ∈ S, P.eval x = Q.eval x) : P = Q := by
  have hsub : (P - Q).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le P Q) (max_le hP hQ)
  have h0 : P - Q = 0 := eq_zero_of_eval_eq_zero_on_finset hsub hcard (fun x hx => by
    simp [heval x hx])
  exact sub_eq_zero.mp h0

end DecidableFieldDefs

end BasicFieldDefs

section FiniteFieldDefs

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The finset of all polynomials over `F` of `natDegree ≤ t`. -/
noncomputable def polyLe (t : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (polyFromCoeffs (F := F) t)

lemma mem_polyLe {t : ℕ} {P : Polynomial F} :
    P ∈ polyLe (F := F) t ↔ P.natDegree ≤ t := by
  unfold polyLe
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨c, _, rfl⟩
    exact natDegree_polyFromCoeffs_le t c
  · intro h
    exact Finset.mem_image.mpr ⟨fun i => P.coeff (i : ℕ), Finset.mem_univ _,
      polyFromCoeffs_coeff t h⟩

lemma card_polyLe (t : ℕ) :
    (polyLe (F := F) t).card = (Fintype.card F) ^ (t + 1) := by
  unfold polyLe
  rw [Finset.card_image_of_injective _ (polyFromCoeffs_injective t), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

lemma zero_mem_polyLe (t : ℕ) : (0 : Polynomial F) ∈ polyLe (F := F) t := by
  rw [mem_polyLe]
  simp

/-- Combiners `P ∈ polyLe t` whose combination `f + P * g` agrees with some `h ∈ polyLe d`
on at least `A` points of `D`. -/
noncomputable def badCombiners (D : Finset F) (d t A : ℕ) (f g : F → F) :
    Finset (Polynomial F) := by
  classical
  exact (polyLe (F := F) t).filter (fun P =>
    ∃ h ∈ polyLe (F := F) d, A ≤ (agreeSet D (comb f g P) h).card)

lemma mem_badCombiners {D : Finset F} {d t A : ℕ} {f g : F → F} {P : Polynomial F} :
    P ∈ badCombiners D d t A f g ↔
      P ∈ polyLe (F := F) t ∧ ∃ h ∈ polyLe (F := F) d, A ≤ (agreeSet D (comb f g P) h).card := by
  classical
  simp [badCombiners]

/-- Out-of-Domain (OOD) / evaluation-constrained bad combiners: `P ∈ polyLe t` whose combination
`f + P * g` agrees with some `h ∈ polyLe d` on at least `A` points of `D` such that `h` also
satisfies the combined evaluation constraints `h(z j) = v j + P(z j) * w j` for all `j : Fin s`. -/
noncomputable def badCombinersOOD {s : ℕ} (D : Finset F) (d t A : ℕ) (f g : F → F)
    (z v w : Fin s → F) : Finset (Polynomial F) := by
  classical
  exact (polyLe (F := F) t).filter (fun P =>
    ∃ h ∈ polyLe (F := F) d,
      A ≤ (agreeSet D (comb f g P) h).card ∧
      ∀ j : Fin s, h.eval (z j) = v j + P.eval (z j) * w j)

lemma mem_badCombinersOOD {s : ℕ} {D : Finset F} {d t A : ℕ} {f g : F → F}
    {z v w : Fin s → F} {P : Polynomial F} :
    P ∈ badCombinersOOD D d t A f g z v w ↔
      P ∈ polyLe (F := F) t ∧
      ∃ h ∈ polyLe (F := F) d,
        A ≤ (agreeSet D (comb f g P) h).card ∧
        ∀ j : Fin s, h.eval (z j) = v j + P.eval (z j) * w j := by
  classical
  simp [badCombinersOOD]

lemma badCombinersOOD_subset_badCombiners {s : ℕ} (D : Finset F) (d t A : ℕ)
    (f g : F → F) (z v w : Fin s → F) :
    badCombinersOOD D d t A f g z v w ⊆ badCombiners D d t A f g := by
  intro P hP
  rw [mem_badCombinersOOD] at hP
  rw [mem_badCombiners]
  rcases hP.2 with ⟨h, hh, hag, _⟩
  exact ⟨hP.1, h, hh, hag⟩

/-- Evaluation on any `(t + 1)`-element set is injective on `polyLe t`. -/
lemma eval_injOn_polyLe {t : ℕ} {T : Finset F} (hT : T.card = t + 1) :
    Set.InjOn (fun (P : Polynomial F) (x : T) => P.eval x.1)
      (polyLe (F := F) t : Set (Polynomial F)) := by
  intro P hP Q hQ heq
  rw [Finset.mem_coe, mem_polyLe] at hP hQ
  apply eq_of_eval_eq_on_finset (S := T) hP hQ (by omega)
  intro x hx
  exact congr_fun heq ⟨x, hx⟩

/-- **Lagrange `(t + 1)`-wise Counting Lemma**:
Given `U : Finset F` and nonzero polynomials `Φ x` of degree `≤ r` for each `x ∈ U`,
the number of `P ∈ polyLe t` satisfying `(Φ x).eval (P.eval x) = 0` for at least `t + 1`
points `x ∈ U` is at most `U.card.choose (t + 1) * r ^ (t + 1)`. -/
theorem card_polyLe_hit_ge_le (t r : ℕ) (U : Finset F) (Φ : F → Polynomial F)
    (hΦ : ∀ x ∈ U, Φ x ≠ 0 ∧ (Φ x).natDegree ≤ r) :
    ((polyLe (F := F) t).filter (fun P =>
      t + 1 ≤ (U.filter (fun x => (Φ x).eval (P.eval x) = 0)).card)).card ≤
      U.card.choose (t + 1) * r ^ (t + 1) := by
  classical
  set S_bad := (polyLe (F := F) t).filter (fun P =>
    t + 1 ≤ (U.filter (fun x => (Φ x).eval (P.eval x) = 0)).card)
  set F_T : Finset F → Finset (Polynomial F) := fun T =>
    (polyLe (F := F) t).filter (fun P => ∀ x ∈ T, (Φ x).eval (P.eval x) = 0)
  have hsub : S_bad ⊆ (U.powersetCard (t + 1)).biUnion F_T := by
    intro P hP
    simp only [S_bad, Finset.mem_filter] at hP
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hP.2
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hTsub (Finset.filter_subset _ _), hTcard⟩, ?_⟩
    simp only [F_T, Finset.mem_filter]
    refine ⟨hP.1, fun x hx => (Finset.mem_filter.mp (hTsub hx)).2⟩
  calc
    S_bad.card ≤ ((U.powersetCard (t + 1)).biUnion F_T).card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ U.powersetCard (t + 1), (F_T T).card := Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ U.powersetCard (t + 1), r ^ (t + 1) := by
      apply Finset.sum_le_sum
      intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hinj : Set.InjOn (fun (P : Polynomial F) (x : T) => P.eval x.1)
          (F_T T : Set (Polynomial F)) := by
        apply Set.InjOn.mono _ (eval_injOn_polyLe hT.2)
        intro P hP
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).1
      have hmaps : Finset.image (fun (P : Polynomial F) (x : T) => P.eval x.1) (F_T T) ⊆
          Fintype.piFinset (fun x : T => (Φ x.1).roots.toFinset) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨P, hP, rfl⟩
        rw [Fintype.mem_piFinset]
        intro x
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hΦ x.1 (hT.1 x.2)).1]
        exact (Finset.mem_filter.mp hP).2 x.1 x.2
      calc
        (F_T T).card = (Finset.image (fun (P : Polynomial F) (x : T) => P.eval x.1) (F_T T)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Fintype.piFinset (fun x : T => (Φ x.1).roots.toFinset)).card :=
          Finset.card_le_card hmaps
        _ = ∏ x : T, ((Φ x.1).roots.toFinset).card := Fintype.card_piFinset _
        _ ≤ ∏ _x : T, r := by
          apply Finset.prod_le_prod
          intro x _
          exact le_trans (Multiset.toFinset_card_le _)
            (le_trans (Polynomial.card_roots' _) (hΦ x.1 (hT.1 x.2)).2)
        _ = r ^ (t + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hT.2]
    _ = U.card.choose (t + 1) * r ^ (t + 1) := by
      rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- Corollary of `card_polyLe_hit_ge_le` for hitting a single bad value `y x` at each `x ∈ U`. -/
theorem card_polyLe_hit_val_ge_le (t : ℕ) (U : Finset F) (y : F → F) :
    ((polyLe (F := F) t).filter (fun P =>
      t + 1 ≤ (U.filter (fun x => P.eval x = y x)).card)).card ≤
      U.card.choose (t + 1) := by
  have h := card_polyLe_hit_ge_le (F := F) t 1 U (fun x => Polynomial.X - Polynomial.C (y x))
    (fun x _ => ⟨Polynomial.X_sub_C_ne_zero (y x), by simp⟩)
  simpa [sub_eq_zero] using h

/-- Exact `(t + 1)`-wise independence: for any `T` of size `≤ t + 1` and target `c : F → F`,
exactly `q ^ (t + 1 - T.card)` polynomials in `polyLe t` satisfy `∀ x ∈ T, P.eval x = c x`. -/
theorem card_polyLe_eq_on_subset (t : ℕ) (T : Finset F) (hT : T.card ≤ t + 1) (c : F → F) :
    ((polyLe (F := F) t).filter (fun P => ∀ x ∈ T, P.eval x = c x)).card =
      (Fintype.card F) ^ (t + 1 - T.card) := by
  classical
  let ev : (Fin (t + 1) → F) →ₗ[F] (T → F) :=
    { toFun := fun a x => (polyFromCoeffs t a).eval x.1
      map_add' := fun a b => by
        funext x
        simp only [polyFromCoeffs, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
          Polynomial.eval_add]
      map_smul' := fun r a => by
        funext x
        simp only [polyFromCoeffs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
          mul_assoc, ← Finset.mul_sum, Polynomial.eval_mul, Polynomial.eval_C] }
  have hsurj : Function.Surjective ev := by
    intro w
    let L : T → Polynomial F := fun x₀ =>
      Polynomial.C ((∏ y ∈ T.erase x₀.1, (x₀.1 - y))⁻¹) *
        ∏ y ∈ T.erase x₀.1, (Polynomial.X - Polynomial.C y)
    let P : Polynomial F := ∑ x₀ : T, Polynomial.C (w x₀) * L x₀
    have hLdeg : ∀ x₀ : T, (L x₀).natDegree ≤ t := by
      intro x₀
      have hprod_deg : (∏ y ∈ T.erase x₀.1, (Polynomial.X - Polynomial.C y)).natDegree ≤
          (T.erase x₀.1).card := by
        calc
          (∏ y ∈ T.erase x₀.1, (Polynomial.X - Polynomial.C y)).natDegree
              ≤ ∑ y ∈ T.erase x₀.1, (Polynomial.X - Polynomial.C y).natDegree :=
            Polynomial.natDegree_prod_le _ _
          _ = (T.erase x₀.1).card := by simp
      have hcard_erase : (T.erase x₀.1).card ≤ t := by
        rw [Finset.card_erase_of_mem x₀.2]
        omega
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans hprod_deg hcard_erase)
    have hPdeg : P.natDegree ≤ t := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro x₀ _
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hLdeg x₀)
    refine ⟨fun i => P.coeff (i : ℕ), ?_⟩
    funext x
    change (polyFromCoeffs t (fun i => P.coeff (i : ℕ))).eval x.1 = w x
    rw [polyFromCoeffs_coeff t hPdeg]
    change (Polynomial.evalRingHom x.1) P = w x
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single x]
    · have hprod_ne : (∏ y ∈ T.erase x.1, (x.1 - y)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro y hy
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm
      simp [L, Polynomial.eval_prod, hprod_ne]
    · intro x₀ _ hne
      have hx_mem : x.1 ∈ T.erase x₀.1 :=
        Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), x.2⟩
      have hprod_zero : (∏ y ∈ T.erase x₀.1, (Polynomial.X - Polynomial.C y)).eval x.1 = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hx_mem (by simp)
      simp [L, hprod_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  obtain ⟨a₀, ha₀⟩ := hsurj (fun x : T => c x.1)
  have hbi : ((polyLe (F := F) t).filter (fun P => ∀ x ∈ T, P.eval x = c x)).card =
      (Finset.univ.filter (fun a : Fin (t + 1) → F => ev a = fun x : T => c x.1)).card := by
    symm
    apply Finset.card_bij (fun a _ => polyFromCoeffs t a)
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨mem_polyLe.mpr (natDegree_polyFromCoeffs_le t a), fun x hx => ?_⟩
      exact congr_fun ha.2 ⟨x, hx⟩
    · intro a₁ _ a₂ _ h
      exact polyFromCoeffs_injective t h
    · intro P hP
      rw [Finset.mem_filter, mem_polyLe] at hP
      refine ⟨fun i => P.coeff (i : ℕ), ?_, polyFromCoeffs_coeff t hP.1⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext x
      change (polyFromCoeffs t (fun i => P.coeff (i : ℕ))).eval x.1 = c x.1
      rw [polyFromCoeffs_coeff t hP.1]
      exact hP.2 x.1 x.2
  rw [hbi]
  have hker_card : (Finset.univ.filter (fun a : Fin (t + 1) → F => ev a = fun x : T => c x.1)).card =
      Fintype.card (LinearMap.ker ev) := by
    rw [← Finset.card_univ]
    symm
    apply Finset.card_bij (fun v _ => a₀ + v.1)
    · intro v _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, ha₀, LinearMap.mem_ker.mp v.2, add_zero]
    · intro v₁ _ v₂ _ h
      exact Subtype.ext (add_left_cancel h)
    · intro a ha
      rw [Finset.mem_filter] at ha
      have hmem : a - a₀ ∈ LinearMap.ker ev := by
        rw [LinearMap.mem_ker, map_sub, ha.2, ha₀, sub_self]
      exact ⟨⟨a - a₀, hmem⟩, Finset.mem_univ _, add_sub_cancel a₀ a⟩
  rw [hker_card]
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_coe] at hrn
  have hker_rank : Module.finrank F (LinearMap.ker ev) = t + 1 - T.card := by omega
  rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker ev), hker_rank]

end FiniteFieldDefs

/-- Elementary real bound: `(n.choose m) * r ^ m / q ^ m ≤ (r ^ m / m!) * (n / q) ^ m`. -/
lemma choose_mul_pow_div_le (n m r q : ℕ) (hq : 0 < q) :
    ((n.choose m : ℝ) * (r : ℝ) ^ m) / (q : ℝ) ^ m ≤
      ((r : ℝ) ^ m / (m.factorial : ℝ)) * ((n : ℝ) / (q : ℝ)) ^ m := by
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdesc : (n.choose m : ℕ) * m.factorial ≤ n ^ m := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n m
  have hdesc_r : (n.choose m : ℝ) * (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by
    exact_mod_cast hdesc
  have hchoose_le : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdesc_r
  rw [div_pow]
  calc
    ((n.choose m : ℝ) * (r : ℝ) ^ m) / (q : ℝ) ^ m
        ≤ (((n : ℝ) ^ m / (m.factorial : ℝ)) * (r : ℝ) ^ m) / (q : ℝ) ^ m := by
          gcongr
    _ = ((r : ℝ) ^ m / (m.factorial : ℝ)) * ((n : ℝ) ^ m / (q : ℝ) ^ m) := by ring

end PolyCombinerRSMCA
