import Mathlib

/-!
# Rationality over Cyclic Extensions (Lemma `lem:rationality-L`)

Formalizes the group-theoretic core of our replacement for Lemma `st:15.10` of
`bsd_main.tex`: for a normal subgroup `H_L ◁ G` of a finite group `G` and a subgroup
`H_F ≤ H_L` of index `d' = [H_L : H_F]`, if every `G`-conjugacy class `C ⊆ H_L`
satisfies the averaged fixed-point lower bound `0.98 * d' ≤ (1/|C|) ∑_{c ∈ C} |Fix(c)|`,
then `d' = 1` (i.e., `H_F = H_L`, hence `α ∈ L`).
-/

set_option autoImplicit false

namespace AbelianBSD.Rationality

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Burnside's lemma on a transitive left action of a finite group `H` on `H ⧸ K`:
the sum of fixed-point counts over all `h ∈ H` equals `|H|`. -/
theorem sum_card_fixedBy_quotient (H : Type*) [Group H] [Fintype H]
    (K : Subgroup H) [DecidablePred (· ∈ K)] [DecidableEq H] :
    (∑ h : H, Fintype.card (MulAction.fixedBy (H ⧸ K) h)) = Fintype.card H := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (H ⧸ K)
  have htrans : ∀ x y : H ⧸ K, ∃ g : H, g • x = y := by
    intro x y
    refine Quotient.inductionOn₂' x y fun a b => ?_
    refine ⟨b * a⁻¹, ?_⟩
    change ((b * a⁻¹ * a : H) : H ⧸ K) = (b : H ⧸ K)
    simp
  have hsub : Subsingleton (Quotient (MulAction.orbitRel H (H ⧸ K))) := by
    refine ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun x y => ?_⟩
    obtain ⟨g, hg⟩ := htrans y x
    exact Quotient.sound ⟨g, hg⟩
  have horb : Fintype.card (Quotient (MulAction.orbitRel H (H ⧸ K))) = 1 :=
    @Fintype.card_unique _ (uniqueOfSubsingleton (Quotient.mk _ ((1 : H) : H ⧸ K))) _
  simpa [horb] using hburn

/-- Core rationality inequality: if a finite group `H` acts transitively on `H ⧸ K`
(of cardinality `d' = [H : K]`) and the average number of fixed points over `H` is
at least `(98 / 100) * d'`, then `d' = 1` (so `K = ⊤`). -/
theorem index_eq_one_of_avg_fixedBy_ge
    (H : Type*) [Group H] [Fintype H]
    (K : Subgroup H)
    [DecidablePred (· ∈ K)] [DecidableEq H]
    (havg : (98 : ℚ) / 100 * (Fintype.card (H ⧸ K) : ℚ) * (Fintype.card H : ℚ) ≤
      ∑ h : H, (Fintype.card (MulAction.fixedBy (H ⧸ K) h) : ℚ)) :
    Fintype.card (H ⧸ K) = 1 := by
  classical
  have hsum_nat := sum_card_fixedBy_quotient H K
  have hsum : (∑ h : H, (Fintype.card (MulAction.fixedBy (H ⧸ K) h) : ℚ)) = (Fintype.card H : ℚ) := by
    exact_mod_cast hsum_nat
  rw [hsum] at havg
  have hHpos : (0 : ℚ) < (Fintype.card H : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := H)
  have hbound : (98 : ℚ) / 100 * (Fintype.card (H ⧸ K) : ℚ) ≤ 1 := by
    nlinarith
  have hd_pos : 1 ≤ Fintype.card (H ⧸ K) := Fintype.card_pos (α := H ⧸ K)
  have hd_lt : Fintype.card (H ⧸ K) < 2 := by
    by_contra hge
    have hge2 : 2 ≤ Fintype.card (H ⧸ K) := Nat.le_of_not_lt hge
    have hge_q : (2 : ℚ) ≤ (Fintype.card (H ⧸ K) : ℚ) := by exact_mod_cast hge2
    linarith
  omega

/-- If `H_L ◁ G` and every `G`-conjugacy class `C ⊆ H_L` satisfies the averaged
fixed-point bound `0.98 * d' * |C| ≤ ∑_{c ∈ C} |Fix(c)|`, then `d' = [H_L : H_F] = 1`.
This directly bridges Chebotarev's density theorem on `G`-conjugacy classes inside `H_L`
to `α ∈ L` in Lemma `lem:rationality-L`. -/
theorem rationality_of_conjugacy_class_bound
    (H_L : Subgroup G) [H_L.Normal] [DecidablePred (· ∈ H_L)]
    (H_F : Subgroup H_L) [DecidablePred (· ∈ H_F)]
    (hconj : ∀ h : H_L,
      haveI := Classical.decPred (fun c : H_L => IsConj (c : G) (h : G))
      let C : Finset H_L := Finset.univ.filter (fun c : H_L => IsConj (c : G) (h : G))
      (98 : ℚ) / 100 * (Fintype.card (H_L ⧸ H_F) : ℚ) * (C.card : ℚ) ≤
        ∑ c ∈ C, (Fintype.card (MulAction.fixedBy (H_L ⧸ H_F) c) : ℚ)) :
    Fintype.card (H_L ⧸ H_F) = 1 := by
  classical
  apply index_eq_one_of_avg_fixedBy_ge H_L H_F
  let s : Setoid H_L :=
    ⟨fun a b => IsConj (a : G) (b : G),
     ⟨fun a => IsConj.refl (a : G), fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  have hpart : ∀ q : Quotient s,
      (98 : ℚ) / 100 * (Fintype.card (H_L ⧸ H_F) : ℚ) *
        ((Finset.univ.filter (fun c : H_L => Quotient.mk s c = q)).card : ℚ) ≤
      ∑ c ∈ Finset.univ.filter (fun c : H_L => Quotient.mk s c = q),
        (Fintype.card (MulAction.fixedBy (H_L ⧸ H_F) c) : ℚ) := by
    intro q
    induction q using Quotient.ind with
    | _ h =>
      have hfilt : Finset.univ.filter (fun c : H_L => Quotient.mk s c = Quotient.mk s h) =
          Finset.univ.filter (fun c : H_L => IsConj (c : G) (h : G)) := by
        ext c
        simp [Quotient.eq, s]
      rw [hfilt]
      have hcard_eq :
          (Finset.univ.filter (fun c : H_L => IsConj (c : G) (h : G))).card =
          (@Finset.filter H_L (fun c : H_L => IsConj (c : G) (h : G))
            (Classical.decPred _) Finset.univ).card := by
        congr 1; ext c; simp
      have hsum_eq :
          ∑ c ∈ Finset.univ.filter (fun c : H_L => IsConj (c : G) (h : G)),
            (Fintype.card (MulAction.fixedBy (H_L ⧸ H_F) c) : ℚ) =
          ∑ c ∈ @Finset.filter H_L (fun c : H_L => IsConj (c : G) (h : G))
            (Classical.decPred _) Finset.univ,
            (Fintype.card (MulAction.fixedBy (H_L ⧸ H_F) c) : ℚ) := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext c; simp
      rw [hcard_eq, hsum_eq]
      exact hconj h
  have hsum_ineq := Finset.sum_le_sum (s := (Finset.univ : Finset (Quotient s))) (fun q _ => hpart q)
  have hLHS : ∑ q : Quotient s,
      (98 : ℚ) / 100 * (Fintype.card (H_L ⧸ H_F) : ℚ) *
        ((Finset.univ.filter (fun c : H_L => Quotient.mk s c = q)).card : ℚ) =
      (98 : ℚ) / 100 * (Fintype.card (H_L ⧸ H_F) : ℚ) * (Fintype.card H_L : ℚ) := by
    rw [← Finset.mul_sum]
    congr 1
    have hcard : ∑ q : Quotient s,
        (Finset.univ.filter (fun c : H_L => Quotient.mk s c = q)).card = Fintype.card H_L := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s)
        (s := (Finset.univ : Finset H_L)) (t := (Finset.univ : Finset (Quotient s)))
        (fun _ _ => Finset.mem_univ _)).symm
    exact_mod_cast hcard
  have hRHS : ∑ q : Quotient s,
      ∑ c ∈ Finset.univ.filter (fun c : H_L => Quotient.mk s c = q),
        (Fintype.card (MulAction.fixedBy (H_L ⧸ H_F) c) : ℚ) =
      ∑ c : H_L, (Fintype.card (MulAction.fixedBy (H_L ⧸ H_F) c) : ℚ) := by
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  linarith

end AbelianBSD.Rationality
