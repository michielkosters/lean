module

public import PolyCombinerRSMCA.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

set_option autoImplicit false

namespace PolyCombinerRSMCA

open Polynomial Finset BigOperators

section RationalRigidity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Helper: if `E₁, E₂, E₃ ⊆ S` with cardinalities `≥ c₁, c₂, c₃`, then
`c₁ + c₂ + c₃ ≤ (E₁ ∩ E₂ ∩ E₃).card + 2 * S.card`. -/
lemma card_inter_three_add_two_mul {α : Type*} [DecidableEq α]
    {S E₁ E₂ E₃ : Finset α} (h₁ : E₁ ⊆ S) (h₂ : E₂ ⊆ S) (h₃ : E₃ ⊆ S) :
    E₁.card + E₂.card + E₃.card ≤ (E₁ ∩ E₂ ∩ E₃).card + 2 * S.card := by
  have h12 : E₁.card + E₂.card ≤ (E₁ ∩ E₂).card + S.card := by
    have hu := Finset.card_union_add_card_inter E₁ E₂
    have hsub : (E₁ ∪ E₂).card ≤ S.card := Finset.card_le_card (Finset.union_subset h₁ h₂)
    omega
  have h123 : (E₁ ∩ E₂).card + E₃.card ≤ (E₁ ∩ E₂ ∩ E₃).card + S.card := by
    have hu := Finset.card_union_add_card_inter (E₁ ∩ E₂) E₃
    have hsub : ((E₁ ∩ E₂) ∪ E₃).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset (Finset.Subset.trans Finset.inter_subset_left h₁) h₃)
    omega
  omega

/-- Helper: if `B` is a finset of `Polynomial F` with `natDegree ≤ t` all sharing the same
`t`-th coefficient as `P₁` (with `P₁.natDegree ≤ t`), then `B.card ≤ q ^ t`. -/
lemma card_le_pow_of_same_coeff_t {t : ℕ} (ht : 1 ≤ t) {B : Finset (Polynomial F)}
    {P₁ : Polynomial F} (hP₁ : P₁.natDegree ≤ t)
    (hB : ∀ P ∈ B, P.natDegree ≤ t ∧ P.coeff t = P₁.coeff t) :
    B.card ≤ (Fintype.card F) ^ t := by
  have hsub : B ⊆ (polyLe (F := F) (t - 1)).image (fun Q => P₁ + Q) := by
    intro P hP
    rw [Finset.mem_image]
    refine ⟨P - P₁, ?_, by ring⟩
    rw [mem_polyLe]
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [Polynomial.coeff_sub]
    by_cases hmt : m = t
    · subst hmt
      rw [(hB P hP).2, sub_self]
    · have hgt : t < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hB P hP).1 hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP₁ hgt), sub_self]
  calc
    B.card ≤ ((polyLe (F := F) (t - 1)).image (fun Q => P₁ + Q)).card := Finset.card_le_card hsub
    _ ≤ (polyLe (F := F) (t - 1)).card := Finset.card_image_le
    _ = (Fintype.card F) ^ ((t - 1) + 1) := card_polyLe (t - 1)
    _ = (Fintype.card F) ^ t := by congr 1; omega

/-- **Three-Combiner Rational Rigidity Dichotomy**:
Given any subset `B_good ⊆ polyLe t` and degree-`≤ d` witnesses `h P` such that every triple
`P₁, P₂, P₃ ∈ B_good` has strictly more than `d + t` simultaneous agreement points with
`comb f g`, either `B_good.card ≤ q ^ t` or there exist `F_poly ∈ polyLe d` and
`U ∈ polyLe (k - 1)` such that `h P = F_poly + P * U` for every `P ∈ B_good`. -/
theorem rational_rigidity_dichotomy
    (D : Finset F) (k t d : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (f g : F → F) (B_good : Finset (Polynomial F)) (h : Polynomial F → Polynomial F)
    (hB_deg : ∀ P ∈ B_good, P ∈ polyLe (F := F) t)
    (h_deg : ∀ P ∈ B_good, h P ∈ polyLe (F := F) d)
    (h3 : ∀ P₁ ∈ B_good, ∀ P₂ ∈ B_good, ∀ P₃ ∈ B_good,
      d + t < (agreeSet D (comb f g P₁) (h P₁) ∩
        agreeSet D (comb f g P₂) (h P₂) ∩
        agreeSet D (comb f g P₃) (h P₃)).card) :
    B_good.card ≤ (Fintype.card F) ^ t ∨
      ∃ (F_poly U : Polynomial F),
        F_poly.natDegree ≤ d ∧ U.natDegree ≤ k - 1 ∧
        ∀ P ∈ B_good, h P = F_poly + P * U := by
  classical
  -- Edge case: `B_good.card ≤ 1`
  by_cases hcard : B_good.card ≤ 1
  · left
    have hq : 1 ≤ (Fintype.card F) ^ t := Nat.one_le_pow t _ Fintype.card_pos
    exact le_trans hcard hq
  -- Otherwise pick two distinct elements `P₁, P₂ ∈ B_good`.
  have hgt1 : 1 < B_good.card := by omega
  obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp hgt1
  have hP₁_deg : P₁.natDegree ≤ t := mem_polyLe.mp (hB_deg P₁ hP₁)
  have hP₂_deg : P₂.natDegree ≤ t := mem_polyLe.mp (hB_deg P₂ hP₂)
  have hh₁_deg : (h P₁).natDegree ≤ d := mem_polyLe.mp (h_deg P₁ hP₁)
  have hh₂_deg : (h P₂).natDegree ≤ d := mem_polyLe.mp (h_deg P₂ hP₂)
  -- Key 3-way polynomial identity for every `P₃ ∈ B_good`:
  -- `(h P₁ - h P₂) * (P₁ - P₃) = (h P₁ - h P₃) * (P₁ - P₂)`.
  have hident : ∀ P₃ ∈ B_good,
      (h P₁ - h P₂) * (P₁ - P₃) = (h P₁ - h P₃) * (P₁ - P₂) := by
    intro P₃ hP₃
    have hP₃_deg : P₃.natDegree ≤ t := mem_polyLe.mp (hB_deg P₃ hP₃)
    have hh₃_deg : (h P₃).natDegree ≤ d := mem_polyLe.mp (h_deg P₃ hP₃)
    have hdegL : ((h P₁ - h P₂) * (P₁ - P₃)).natDegree ≤ d + t := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      exact Nat.add_le_add
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hh₁_deg hh₂_deg))
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hP₁_deg hP₃_deg))
    have hdegR : ((h P₁ - h P₃) * (P₁ - P₂)).natDegree ≤ d + t := by
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      exact Nat.add_le_add
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hh₁_deg hh₃_deg))
        (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hP₁_deg hP₂_deg))
    apply eq_of_eval_eq_on_finset hdegL hdegR (h3 P₁ hP₁ P₂ hP₂ P₃ hP₃)
    intro x hx
    simp only [Finset.mem_inter, mem_agreeSet, comb] at hx
    rcases hx with ⟨⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩, ⟨_, hx₃⟩⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_sub]
    rw [← hx₁, ← hx₂, ← hx₃]
    ring
  -- Reduce `(h P₁ - h P₂) / (P₁ - P₂)` to lowest terms `U / V`.
  set Δh : Polynomial F := h P₁ - h P₂
  set ΔP : Polynomial F := P₁ - P₂
  have hΔP_ne : ΔP ≠ 0 := sub_ne_zero.mpr hne
  set G : Polynomial F := EuclideanDomain.gcd Δh ΔP
  have hG_dvd_h : G ∣ Δh := EuclideanDomain.gcd_dvd_left Δh ΔP
  have hG_dvd_P : G ∣ ΔP := EuclideanDomain.gcd_dvd_right Δh ΔP
  have hG_ne : G ≠ 0 := by
    intro hG0
    rw [hG0, zero_dvd_iff] at hG_dvd_P
    exact hΔP_ne hG_dvd_P
  obtain ⟨U, hU⟩ := hG_dvd_h
  obtain ⟨V, hV⟩ := hG_dvd_P
  have hV_ne : V ≠ 0 := by
    intro hV0
    rw [hV0, mul_zero] at hV
    exact hΔP_ne hV
  -- Prove `IsCoprime U V` using Bézout's identity for `G = gcd Δh ΔP`.
  have hcop : IsCoprime U V := by
    set a := EuclideanDomain.gcdA Δh ΔP
    set b := EuclideanDomain.gcdB Δh ΔP
    refine ⟨a, b, ?_⟩
    have hbez : G = Δh * a + ΔP * b := EuclideanDomain.gcd_eq_gcd_ab Δh ΔP
    rw [hU, hV] at hbez
    have hbez' : G * 1 = G * (a * U + b * V) := by
      calc
        G * 1 = G := mul_one G
        _ = G * U * a + G * V * b := hbez
        _ = G * (a * U + b * V) := by ring
    exact (mul_left_cancel₀ hG_ne hbez').symm
  -- Cancelled identity for every `P₃ ∈ B_good`: `U * (P₁ - P₃) = (h P₁ - h P₃) * V`.
  have hUV_ident : ∀ P₃ ∈ B_good, U * (P₁ - P₃) = (h P₁ - h P₃) * V := by
    intro P₃ hP₃
    have hid := hident P₃ hP₃
    change Δh * (P₁ - P₃) = (h P₁ - h P₃) * ΔP at hid
    rw [hU, hV] at hid
    have hid' : G * (U * (P₁ - P₃)) = G * ((h P₁ - h P₃) * V) := by
      calc
        G * (U * (P₁ - P₃)) = G * U * (P₁ - P₃) := by ring
        _ = (h P₁ - h P₃) * (G * V) := hid
        _ = G * ((h P₁ - h P₃) * V) := by ring
    exact mul_left_cancel₀ hG_ne hid'
  -- Split into Subcase 5a (`1 ≤ V.natDegree`) and Subcase 5b (`V.natDegree = 0`).
  by_cases hVdeg : 1 ≤ V.natDegree
  · -- Subcase 5a: `V ∣ (P₁ - P₃)` for all `P₃ ∈ B_good`, giving `B_good.card ≤ q ^ t`.
    left
    have hsub : B_good ⊆ (polyLe (F := F) (t - 1)).image (fun Q => P₁ - V * Q) := by
      intro P₃ hP₃
      have hdvd_mul : V ∣ U * (P₁ - P₃) := ⟨h P₁ - h P₃, by rw [hUV_ident P₃ hP₃, mul_comm]⟩
      have hdvd : V ∣ (P₁ - P₃) := hcop.symm.dvd_of_dvd_mul_left hdvd_mul
      obtain ⟨Q, hQ⟩ := hdvd
      rw [Finset.mem_image]
      refine ⟨Q, ?_, by rw [← hQ]; ring⟩
      rw [mem_polyLe]
      by_cases hQ0 : Q = 0
      · subst hQ0; simp
      · have hP₃_deg : P₃.natDegree ≤ t := mem_polyLe.mp (hB_deg P₃ hP₃)
        have hsub_deg : (P₁ - P₃).natDegree ≤ t :=
          le_trans (Polynomial.natDegree_sub_le P₁ P₃) (max_le hP₁_deg hP₃_deg)
        rw [hQ, Polynomial.natDegree_mul hV_ne hQ0] at hsub_deg
        omega
    calc
      B_good.card ≤ ((polyLe (F := F) (t - 1)).image (fun Q => P₁ - V * Q)).card :=
        Finset.card_le_card hsub
      _ ≤ (polyLe (F := F) (t - 1)).card := Finset.card_image_le
      _ = (Fintype.card F) ^ ((t - 1) + 1) := card_polyLe (t - 1)
      _ = (Fintype.card F) ^ t := by congr 1; omega
  · -- Subcase 5b: `V.natDegree = 0`, so `V = C c` with `c ≠ 0`.
    have hV0 : V.natDegree = 0 := by omega
    have hV_eq : V = Polynomial.C (V.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hV0
    set c : F := V.coeff 0
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hV_ne
      rw [hV_eq, hc0, map_zero]
    set R_poly : Polynomial F := Polynomial.C c⁻¹ * U
    have hR_ident : ∀ P₃ ∈ B_good, h P₁ - h P₃ = R_poly * (P₁ - P₃) := by
      intro P₃ hP₃
      have hid := hUV_ident P₃ hP₃
      rw [hV_eq] at hid
      calc
        h P₁ - h P₃ = Polynomial.C (c⁻¹ * c) * (h P₁ - h P₃) := by
          rw [inv_mul_cancel₀ hc_ne, map_one, one_mul]
        _ = Polynomial.C c⁻¹ * ((h P₁ - h P₃) * Polynomial.C c) := by
          rw [map_mul]; ring
        _ = Polynomial.C c⁻¹ * (U * (P₁ - P₃)) := by rw [← hid]
        _ = R_poly * (P₁ - P₃) := by simp only [R_poly, mul_assoc]
    -- Sub-subcase 5b(i): all `P₃ ∈ B_good` have `P₃.coeff t = P₁.coeff t`.
    by_cases hall_coeff : ∀ P₃ ∈ B_good, P₃.coeff t = P₁.coeff t
    · left
      exact card_le_pow_of_same_coeff_t ht hP₁_deg
        (fun P hP => ⟨mem_polyLe.mp (hB_deg P hP), hall_coeff P hP⟩)
    · -- Sub-subcase 5b(ii): some `P₃ ∈ B_good` has `P₃.coeff t ≠ P₁.coeff t`.
      right
      push Not at hall_coeff
      obtain ⟨P₃, hP₃, hcoeff_ne⟩ := hall_coeff
      have hP₃_deg : P₃.natDegree ≤ t := mem_polyLe.mp (hB_deg P₃ hP₃)
      have hh₃_deg : (h P₃).natDegree ≤ d := mem_polyLe.mp (h_deg P₃ hP₃)
      have hdiff_coeff : (P₁ - P₃).coeff t ≠ 0 := by
        rw [Polynomial.coeff_sub]
        exact sub_ne_zero.mpr hcoeff_ne.symm
      have hdiff_ne : P₁ - P₃ ≠ 0 := by
        intro h0
        apply hdiff_coeff
        rw [h0, Polynomial.coeff_zero]
      have hdiff_deg_ge : t ≤ (P₁ - P₃).natDegree := Polynomial.le_natDegree_of_ne_zero hdiff_coeff
      have hdiff_deg_le : (P₁ - P₃).natDegree ≤ t :=
        le_trans (Polynomial.natDegree_sub_le P₁ P₃) (max_le hP₁_deg hP₃_deg)
      have hdiff_deg : (P₁ - P₃).natDegree = t := le_antisymm hdiff_deg_le hdiff_deg_ge
      -- Deduce `R_poly.natDegree ≤ k - 1`.
      have hR_deg : R_poly.natDegree ≤ k - 1 := by
        by_cases hR0 : R_poly = 0
        · rw [hR0]; simp
        · have hprod_deg : (R_poly * (P₁ - P₃)).natDegree ≤ d := by
            rw [← hR_ident P₃ hP₃]
            exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le hh₁_deg hh₃_deg)
          rw [Polynomial.natDegree_mul hR0 hdiff_ne, hdiff_deg] at hprod_deg
          omega
      -- Define `F_poly := h P₁ - P₁ * R_poly`, verify `F_poly.natDegree ≤ d`.
      set F_poly : Polynomial F := h P₁ - P₁ * R_poly
      have hF_deg : F_poly.natDegree ≤ d := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hh₁_deg ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_
        omega
      -- For every `P ∈ B_good`, `h P = F_poly + P * R_poly`.
      have hh_eq : ∀ P ∈ B_good, h P = F_poly + P * R_poly := by
        intro P hP
        have hid := hR_ident P hP
        calc
          h P = h P₁ - (h P₁ - h P) := by ring
          _ = h P₁ - R_poly * (P₁ - P) := by rw [hid]
          _ = F_poly + P * R_poly := by simp only [F_poly]; ring
      exact ⟨F_poly, R_poly, hF_deg, hR_deg, hh_eq⟩

/-- Helper: if every `P ∈ B_good ⊆ polyLe t` has affine witness `h P = F_poly + P * R_poly`
agreeing with `comb f g P` on at least `A` points of `D`, and the mutual agreement set of
`(f, g)` with `(F_poly, R_poly)` has size `< A - t`, then `B_good.card ≤ D.card.choose (t + 1)`. -/
lemma card_le_choose_of_affine_witness
    (D : Finset F) (t A : ℕ) (f g : F → F)
    (B_good : Finset (Polynomial F)) (h : Polynomial F → Polynomial F)
    (F_poly R_poly : Polynomial F)
    (hB_deg : ∀ P ∈ B_good, P ∈ polyLe (F := F) t)
    (h_ag : ∀ P ∈ B_good, A ≤ (agreeSet D (comb f g P) (h P)).card)
    (hh_eq : ∀ P ∈ B_good, h P = F_poly + P * R_poly)
    (hS_mut_lt : (D.filter (fun x => f x = F_poly.eval x ∧ g x = R_poly.eval x)).card < A - t) :
    B_good.card ≤ D.card.choose (t + 1) := by
  classical
  set S_mut : Finset F := D.filter (fun x => f x = F_poly.eval x ∧ g x = R_poly.eval x)
  have hS_mut_add : S_mut.card + (t + 1) ≤ A := by omega
  set U : Finset F := D.filter (fun x => g x ≠ R_poly.eval x)
  set y : F → F := fun x => (F_poly.eval x - f x) * (g x - R_poly.eval x)⁻¹
  have hB_sub_hit : B_good ⊆ (polyLe (F := F) t).filter (fun P =>
      t + 1 ≤ (U.filter (fun x => P.eval x = y x)).card) := by
    intro P hP
    rw [Finset.mem_filter]
    refine ⟨hB_deg P hP, ?_⟩
    set E := agreeSet D (comb f g P) (h P)
    have hE_card : A ≤ E.card := h_ag P hP
    have hsub_hit : E \ S_mut ⊆ U.filter (fun x => P.eval x = y x) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases hx with ⟨hxE, hxNot⟩
      rw [mem_agreeSet] at hxE
      have heq : f x + P.eval x * g x = F_poly.eval x + P.eval x * R_poly.eval x := by
        have := hxE.2
        rw [hh_eq P hP] at this
        simpa [comb, Polynomial.eval_add, Polynomial.eval_mul] using this
      have hg_ne : g x ≠ R_poly.eval x := by
        intro hg_eq
        apply hxNot
        rw [Finset.mem_filter]
        refine ⟨hxE.1, ?_, hg_eq⟩
        rw [hg_eq] at heq
        exact add_right_cancel heq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.mpr ⟨hxE.1, hg_ne⟩, ?_⟩
      have hsub_ne : g x - R_poly.eval x ≠ 0 := sub_ne_zero.mpr hg_ne
      have hmul_eq : P.eval x * (g x - R_poly.eval x) = F_poly.eval x - f x := by
        linear_combination heq
      dsimp only [y]
      rw [← hmul_eq, mul_assoc, mul_inv_cancel₀ hsub_ne, mul_one]
    have hsdiff_card : E.card - S_mut.card ≤ (E \ S_mut).card :=
      Finset.le_card_sdiff S_mut E
    have hle1 : t + 1 ≤ (E \ S_mut).card := by omega
    exact le_trans hle1 (Finset.card_le_card hsub_hit)
  calc
    B_good.card ≤ ((polyLe (F := F) t).filter (fun P =>
        t + 1 ≤ (U.filter (fun x => P.eval x = y x)).card)).card :=
      Finset.card_le_card hB_sub_hit
    _ ≤ U.card.choose (t + 1) := card_polyLe_hit_val_ge_le t U y
    _ ≤ D.card.choose (t + 1) :=
      Nat.choose_le_choose (t + 1) (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Step 5 (Unified Rational Rigidity Bound)**:
Given any subset `B_good ⊆ polyLe t` with degree-`≤ d` witnesses `h P` agreeing with
`comb f g P` on at least `A` points of `D`, such that every triple `P₁, P₂, P₃ ∈ B_good`
has strictly more than `d + t` simultaneous agreement points, if `¬ HasMCA D k t (A - t) f g`
then `B_good.card ≤ max (q ^ t) (D.card.choose (t + 1))`. -/
theorem rational_rigidity_card_bound
    (D : Finset F) (k t d A : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (f g : F → F) (B_good : Finset (Polynomial F)) (h : Polynomial F → Polynomial F)
    (hB_deg : ∀ P ∈ B_good, P ∈ polyLe (F := F) t)
    (h_wit : ∀ P ∈ B_good, h P ∈ polyLe (F := F) d ∧ A ≤ (agreeSet D (comb f g P) (h P)).card)
    (h3 : ∀ P₁ ∈ B_good, ∀ P₂ ∈ B_good, ∀ P₃ ∈ B_good,
      d + t < (agreeSet D (comb f g P₁) (h P₁) ∩
        agreeSet D (comb f g P₂) (h P₂) ∩
        agreeSet D (comb f g P₃) (h P₃)).card)
    (hno : ¬ HasMCA D k t (A - t) f g) :
    B_good.card ≤ max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) := by
  rcases rational_rigidity_dichotomy D k t d hk ht hd f g B_good h hB_deg
      (fun P hP => (h_wit P hP).1) h3 with hq | ⟨F_poly, R_poly, hF_deg, hR_deg, hh_eq⟩
  · exact le_trans hq (le_max_left _ _)
  · have hS_mut_lt :
        (D.filter (fun x => f x = F_poly.eval x ∧ g x = R_poly.eval x)).card < A - t := by
      by_contra hge
      push Not at hge
      exact hno ⟨F_poly, R_poly, by omega, hR_deg, hge⟩
    exact le_trans
      (card_le_choose_of_affine_witness D t A f g B_good h F_poly R_poly hB_deg
        (fun P hP => (h_wit P hP).2) hh_eq hS_mut_lt)
      (le_max_right _ _)

/-- **Step 5 (Out-of-Domain / Evaluation-Constrained Rational Rigidity Bound)**:
Under the same triple-intersection hypothesis, if every `h P` also satisfies the evaluation
constraints `∀ j, (h P).eval (z j) = v j + P.eval (z j) * w j`, and
`¬ HasOODMCA D k t (A - t) f g z v w`, then
`B_good.card ≤ max (q ^ t) (D.card.choose (t + 1))` with **zero** dependence on `s`. -/
theorem rational_rigidity_ood_card_bound
    {s : ℕ} (D : Finset F) (k t d A : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (f g : F → F) (z v w : Fin s → F)
    (B_good : Finset (Polynomial F)) (h : Polynomial F → Polynomial F)
    (hB_deg : ∀ P ∈ B_good, P ∈ polyLe (F := F) t)
    (h_wit : ∀ P ∈ B_good,
      h P ∈ polyLe (F := F) d ∧
      A ≤ (agreeSet D (comb f g P) (h P)).card ∧
      ∀ j : Fin s, (h P).eval (z j) = v j + P.eval (z j) * w j)
    (h3 : ∀ P₁ ∈ B_good, ∀ P₂ ∈ B_good, ∀ P₃ ∈ B_good,
      d + t < (agreeSet D (comb f g P₁) (h P₁) ∩
        agreeSet D (comb f g P₂) (h P₂) ∩
        agreeSet D (comb f g P₃) (h P₃)).card)
    (hno : ¬ HasOODMCA D k t (A - t) f g z v w) :
    B_good.card ≤ max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) := by
  classical
  rcases rational_rigidity_dichotomy D k t d hk ht hd f g B_good h hB_deg
      (fun P hP => (h_wit P hP).1) h3 with hq | ⟨F_poly, R_poly, hF_deg, hR_deg, hh_eq⟩
  · exact le_trans hq (le_max_left _ _)
  · by_cases hS_mut_lt :
        (D.filter (fun x => f x = F_poly.eval x ∧ g x = R_poly.eval x)).card < A - t
    · exact le_trans
        (card_le_choose_of_affine_witness D t A f g B_good h F_poly R_poly hB_deg
          (fun P hP => (h_wit P hP).2.1) hh_eq hS_mut_lt)
        (le_max_right _ _)
    · push Not at hS_mut_lt
      have hnot_ood : ¬ ∀ j : Fin s, F_poly.eval (z j) = v j ∧ R_poly.eval (z j) = w j := by
        intro hood
        exact hno ⟨F_poly, R_poly, by omega, hR_deg, hS_mut_lt, hood⟩
      push Not at hnot_ood
      obtain ⟨j, hj⟩ := hnot_ood
      -- Every `P ∈ B_good` satisfies `P(z j) * (R_poly(z j) - w j) = v j - F_poly(z j)`.
      have hlin : ∀ P ∈ B_good,
          P.eval (z j) * (R_poly.eval (z j) - w j) = v j - F_poly.eval (z j) := by
        intro P hP
        have hev := (h_wit P hP).2.2 j
        rw [hh_eq P hP, Polynomial.eval_add, Polynomial.eval_mul] at hev
        linear_combination hev
      by_cases hRw : R_poly.eval (z j) = w j
      · -- `R_poly(z j) = w j` forces `F_poly(z j) ≠ v j`, so `B_good = ∅`.
        have hFv : F_poly.eval (z j) ≠ v j := by
          intro hEq
          exact hj hEq hRw
        have hempty : B_good = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro P hP
          have h0 := hlin P hP
          rw [hRw, sub_self, mul_zero] at h0
          exact hFv (sub_eq_zero.mp h0.symm).symm
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · -- `R_poly(z j) ≠ w j` uniquely pins `P(z j)`, giving `B_good.card ≤ q ^ t`.
        have hsub_ne : R_poly.eval (z j) - w j ≠ 0 := sub_ne_zero.mpr hRw
        set c₀ : F := (v j - F_poly.eval (z j)) * (R_poly.eval (z j) - w j)⁻¹
        have hB_sub : B_good ⊆
            (polyLe (F := F) t).filter (fun P => ∀ x ∈ ({z j} : Finset F), P.eval x = c₀) := by
          intro P hP
          rw [Finset.mem_filter]
          refine ⟨hB_deg P hP, fun x hx => ?_⟩
          rw [Finset.mem_singleton.mp hx]
          have h1 := hlin P hP
          dsimp only [c₀]
          rw [← h1, mul_assoc, mul_inv_cancel₀ hsub_ne, mul_one]
        have hcard_eq := card_polyLe_eq_on_subset (F := F) t {z j}
          (by simp) (fun _ => c₀)
        simp only [Finset.card_singleton, Nat.add_sub_cancel] at hcard_eq
        have hle_qt : B_good.card ≤ (Fintype.card F) ^ t := by
          calc
            B_good.card ≤ ((polyLe (F := F) t).filter
                (fun P => ∀ x ∈ ({z j} : Finset F), P.eval x = c₀)).card :=
              Finset.card_le_card hB_sub
            _ = (Fintype.card F) ^ t := hcard_eq
        exact le_trans hle_qt (le_max_left _ _)

/-- **Theorem A (`1/3`-Distance Regime)**:
If `2 * D.card + d + t < 3 * A` (i.e. `A > (2n + d + t) / 3`) and `¬ HasMCA D k t (A - t) f g`,
then `(badCombiners D d t A f g).card ≤ max (q ^ t) (D.card.choose (t + 1))`. -/
theorem theorem_A_third_distance
    (D : Finset F) (k t d A : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (f g : F → F)
    (hA : 2 * D.card + d + t < 3 * A)
    (hno : ¬ HasMCA D k t (A - t) f g) :
    (badCombiners D d t A f g).card ≤ max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) := by
  classical
  let h : Polynomial F → Polynomial F := fun P =>
    if hP : P ∈ badCombiners D d t A f g then
      Classical.choose (mem_badCombiners.mp hP).2
    else 0
  have hh_wit : ∀ P ∈ badCombiners D d t A f g,
      h P ∈ polyLe (F := F) d ∧ A ≤ (agreeSet D (comb f g P) (h P)).card := by
    intro P hP
    simp only [h, hP, ↓reduceDIte]
    exact Classical.choose_spec (mem_badCombiners.mp hP).2
  apply rational_rigidity_card_bound D k t d A hk ht hd f g (badCombiners D d t A f g) h
  · intro P hP
    exact (mem_badCombiners.mp hP).1
  · exact hh_wit
  · intro P₁ hP₁ P₂ hP₂ P₃ hP₃
    have h1 := (hh_wit P₁ hP₁).2
    have h2 := (hh_wit P₂ hP₂).2
    have h3 := (hh_wit P₃ hP₃).2
    have hinter := card_inter_three_add_two_mul
      (agreeSet_subset D (comb f g P₁) (h P₁))
      (agreeSet_subset D (comb f g P₂) (h P₂))
      (agreeSet_subset D (comb f g P₃) (h P₃))
    omega
  · exact hno

/-- Real probability form of Theorem A. -/
theorem theorem_A_third_distance_prob
    (D : Finset F) (k t d A : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (f g : F → F)
    (hA : 2 * D.card + d + t < 3 * A)
    (hno : ¬ HasMCA D k t (A - t) f g) :
    ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) ≤
      max (1 / (Fintype.card F : ℝ))
        ((1 / ((t + 1).factorial : ℝ)) * ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1)) := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq_r : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hq_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (t + 1) := pow_pos hq_r (t + 1)
  have hcard := theorem_A_third_distance D k t d A hk ht hd f g hA hno
  rw [le_max_iff]
  rcases le_max_iff.mp hcard with h1 | h2
  · left
    have h1r : ((badCombiners D d t A f g).card : ℝ) ≤ (Fintype.card F : ℝ) ^ t := by
      exact_mod_cast h1
    calc
      ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1)
          ≤ (Fintype.card F : ℝ) ^ t / (Fintype.card F : ℝ) ^ (t + 1) :=
            div_le_div_of_nonneg_right h1r hpow_pos.le
      _ = 1 / (Fintype.card F : ℝ) := by
          rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero t hq_r.ne')]
  · right
    have h2r : ((badCombiners D d t A f g).card : ℝ) ≤ (D.card.choose (t + 1) : ℝ) := by
      exact_mod_cast h2
    have hch := choose_mul_pow_div_le D.card (t + 1) 1 (Fintype.card F) hq_pos
    simp only [Nat.cast_one, one_pow, mul_one] at hch
    exact le_trans (div_le_div_of_nonneg_right h2r hpow_pos.le) hch

end RationalRigidity

end PolyCombinerRSMCA
