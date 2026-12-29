module

public import PicardWeil.ShapeParameter
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Abstract Fourier-Inversion Group Generation Theorem

This module proves that if character sums over a finite set `X` with coordinate map `t : X → G`
and class map `φ : X → H` satisfy a uniform bound `W`, and a subset `U ⊆ G` carries a test function
`f` whose Fourier `L¹/L∞` ratio (equivalently, `sh U`) is small enough, then:
1. There exists `x₀ : X` with `t x₀ ∈ U`;
2. The differences `{φ x - φ x₀ | t x ∈ U}` generate the entire finite abelian group `H`.
-/

@[expose] public section

noncomputable section

open Finset BigOperators

namespace PicardWeil

/-- Pontryagin duality for proper subgroups of a finite abelian group:
every proper subgroup `K ≠ ⊤` lies in the kernel of a nontrivial additive character `χ : AddChar H ℂ`. -/
lemma exists_addChar_ne_zero_of_ne_top {H : Type*} [AddCommGroup H] [Finite H]
    {K : AddSubgroup H} (hK : K ≠ ⊤) :
    ∃ χ : AddChar H ℂ, χ ≠ 0 ∧ ∀ k ∈ K, χ k = 1 := by
  have hnot : ¬ ∀ h : H, h ∈ K := fun hall => hK (eq_top_iff.mpr fun h _ => hall h)
  push Not at hnot
  obtain ⟨h₀, hh₀⟩ := hnot
  have hq_ne : (QuotientAddGroup.mk h₀ : H ⧸ K) ≠ 0 := by
    intro h
    exact hh₀ ((QuotientAddGroup.eq_zero_iff h₀).mp h)
  obtain ⟨χ', hχ'⟩ := AddChar.exists_apply_ne_zero.mpr hq_ne
  refine ⟨χ'.compAddMonoidHom (QuotientAddGroup.mk' K), ?_, ?_⟩
  · intro hzero
    apply hχ'
    have := DFunLike.congr_fun hzero h₀
    simpa using this
  · intro k hk
    have hmk : QuotientAddGroup.mk' K k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk
    simp [hmk]

/-- Main Fourier-inversion group generation theorem (explicit test function form). -/
theorem fourier_generation
    {G H X : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype X]
    (t : X → G) (φ : X → H) (U : Finset G) (f : G → ℂ)
    (hsupp : IsSupportedOn f U) (h0 : fourierCoeff f 0 ≠ 0)
    {W : ℝ} (hW : 0 ≤ W)
    (hchar : ∀ (χ : AddChar H ℂ) (ψ : AddChar G ℂ), χ ≠ 0 →
      ‖∑ x : X, ψ (t x) * χ (φ x)‖ ≤ W)
    (htriv : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ x : X, ψ (t x)‖ ≤ W)
    (hbound : 2 * W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) / ‖fourierCoeff f 0‖ <
      (Fintype.card X : ℝ)) :
    (∃ x₀ : X, t x₀ ∈ U) ∧
    (∀ x₀ : X, t x₀ ∈ U →
      AddSubgroup.closure { h : H | ∃ x : X, t x ∈ U ∧ h = φ x - φ x₀ } = ⊤) := by
  have h0_pos : 0 < ‖fourierCoeff f 0‖ := norm_pos_iff.mpr h0
  have hbound' : 2 * W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) <
      (Fintype.card X : ℝ) * ‖fourierCoeff f 0‖ := by
    rwa [div_lt_iff₀ h0_pos] at hbound
  have hcardG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Fourier expansion of weighted character sums
  have hexp : ∀ χ : AddChar H ℂ,
      (Fintype.card G : ℂ) * ∑ x : X, f (t x) * χ (φ x) =
        ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ∑ x : X, ψ (t x) * χ (φ x) := by
    intro χ
    rw [Finset.mul_sum]
    calc
      ∑ x : X, (Fintype.card G : ℂ) * (f (t x) * χ (φ x))
          = ∑ x : X, (∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ (t x)) * χ (φ x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← mul_assoc, fourier_inversion]
      _ = ∑ x : X, ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * (ψ (t x) * χ (φ x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Finset.sum_mul, mul_assoc]
      _ = ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ∑ x : X, ψ (t x) * χ (φ x) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ψ _ => (Finset.mul_sum _ _ _).symm
  -- Lower bound on the trivial-character sum
  have hmain : (Fintype.card X : ℝ) * ‖fourierCoeff f 0‖ -
      W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) ≤
        (Fintype.card G : ℝ) * ‖∑ x : X, f (t x)‖ := by
    have htriv_exp := hexp 0
    simp only [AddChar.zero_apply, mul_one] at htriv_exp
    have hsplit : ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ∑ x : X, ψ (t x) =
        fourierCoeff f 0 * (Fintype.card X : ℂ) +
          ∑ ψ ∈ Finset.univ.erase 0, fourierCoeff f ψ * ∑ x : X, ψ (t x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))]
      simp
    have herr : ‖∑ ψ ∈ Finset.univ.erase 0, fourierCoeff f ψ * ∑ x : X, ψ (t x)‖ ≤
        W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) := by
      calc
        ‖∑ ψ ∈ Finset.univ.erase 0, fourierCoeff f ψ * ∑ x : X, ψ (t x)‖
            ≤ ∑ ψ ∈ Finset.univ.erase 0, ‖fourierCoeff f ψ * ∑ x : X, ψ (t x)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ ψ ∈ Finset.univ.erase 0, ‖fourierCoeff f ψ‖ * W := by
              refine Finset.sum_le_sum fun ψ hψ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (htriv ψ (Finset.ne_of_mem_erase hψ)) (norm_nonneg _)
        _ ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ * W :=
              Finset.sum_le_univ_sum_of_nonneg fun ψ => mul_nonneg (norm_nonneg _) hW
        _ = W * ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ := by
              rw [← Finset.sum_mul, mul_comm]
    have htri : ‖fourierCoeff f 0 * (Fintype.card X : ℂ)‖ ≤
        ‖(Fintype.card G : ℂ) * ∑ x : X, f (t x)‖ +
          ‖∑ ψ ∈ Finset.univ.erase 0, fourierCoeff f ψ * ∑ x : X, ψ (t x)‖ := by
      have heq : fourierCoeff f 0 * (Fintype.card X : ℂ) =
          (Fintype.card G : ℂ) * ∑ x : X, f (t x) -
            ∑ ψ ∈ Finset.univ.erase 0, fourierCoeff f ψ * ∑ x : X, ψ (t x) := by
        rw [htriv_exp, hsplit, add_sub_cancel_right]
      rw [heq]
      exact norm_sub_le _ _
    simp only [norm_mul, Complex.norm_natCast] at htri
    linarith
  -- Upper bound on every nontrivial-character sum
  have hnontriv : ∀ χ : AddChar H ℂ, χ ≠ 0 →
      (Fintype.card G : ℝ) * ‖∑ x : X, f (t x) * χ (φ x)‖ ≤
        W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) := by
    intro χ hχ
    have h1 := congrArg norm (hexp χ)
    simp only [norm_mul, Complex.norm_natCast] at h1
    rw [h1]
    calc
      ‖∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ∑ x : X, ψ (t x) * χ (φ x)‖
          ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ * ∑ x : X, ψ (t x) * χ (φ x)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ * W := by
            refine Finset.sum_le_sum fun ψ _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hchar χ ψ hχ) (norm_nonneg _)
      _ = W * ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ := by
            rw [← Finset.sum_mul, mul_comm]
  -- Strict inequality between nontrivial and trivial sums
  have hsum_pos : 0 < ‖∑ x : X, f (t x)‖ := by
    have hnn : 0 ≤ W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) :=
      mul_nonneg hW (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    nlinarith
  have hstrict : ∀ χ : AddChar H ℂ, χ ≠ 0 →
      ‖∑ x : X, f (t x) * χ (φ x)‖ < ‖∑ x : X, f (t x)‖ := by
    intro χ hχ
    have hle := hnontriv χ hχ
    nlinarith
  constructor
  · -- Part 1: Nonemptiness
    by_contra hnone
    push Not at hnone
    have hzero : ∑ x : X, f (t x) = 0 :=
      Finset.sum_eq_zero fun x _ => hsupp (t x) (hnone x)
    rw [hzero, norm_zero] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  · -- Part 2: Subgroup generation
    intro x₀ _
    by_contra hne
    obtain ⟨χ, hχ_ne, hχ_ker⟩ := exists_addChar_ne_zero_of_ne_top hne
    have hconst : ∀ x : X, f (t x) * χ (φ x) = f (t x) * χ (φ x₀) := by
      intro x
      by_cases hxU : t x ∈ U
      · have hmem : φ x - φ x₀ ∈
            AddSubgroup.closure { h : H | ∃ y : X, t y ∈ U ∧ h = φ y - φ x₀ } :=
          AddSubgroup.subset_closure ⟨x, hxU, rfl⟩
        have h1 : χ (φ x - φ x₀) = 1 := hχ_ker _ hmem
        have h2 : χ (φ x) = χ (φ x₀) := by
          calc
            χ (φ x) = χ ((φ x - φ x₀) + φ x₀) := by rw [sub_add_cancel]
            _ = χ (φ x - φ x₀) * χ (φ x₀) := AddChar.map_add_eq_mul _ _ _
            _ = χ (φ x₀) := by rw [h1, one_mul]
        rw [h2]
      · simp [hsupp (t x) hxU]
    have hsame : ‖∑ x : X, f (t x) * χ (φ x)‖ = ‖∑ x : X, f (t x)‖ := by
      calc
        ‖∑ x : X, f (t x) * χ (φ x)‖
            = ‖∑ x : X, f (t x) * χ (φ x₀)‖ := by
              rw [Finset.sum_congr rfl fun x _ => hconst x]
        _ = ‖(∑ x : X, f (t x)) * χ (φ x₀)‖ := by rw [← Finset.sum_mul]
        _ = ‖∑ x : X, f (t x)‖ := by rw [norm_mul, AddChar.norm_apply, mul_one]
    exact lt_irrefl _ (hsame ▸ hstrict χ hχ_ne)

/-- Shape-parameter corollary: if `U` is nonempty and
`2 * W * sh U * |G| / |U| < |X|`, then `U` captures a generating set of `H`. -/
theorem fourier_generation_of_sh
    {G H X : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype X]
    (t : X → G) (φ : X → H) (U : Finset G) (hU : U.Nonempty)
    {W : ℝ} (hW : 0 ≤ W)
    (hchar : ∀ (χ : AddChar H ℂ) (ψ : AddChar G ℂ), χ ≠ 0 →
      ‖∑ x : X, ψ (t x) * χ (φ x)‖ ≤ W)
    (htriv : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖∑ x : X, ψ (t x)‖ ≤ W)
    (hsh : 2 * W * sh U * (Fintype.card G : ℝ) / (U.card : ℝ) < (Fintype.card X : ℝ)) :
    (∃ x₀ : X, t x₀ ∈ U) ∧
    (∀ x₀ : X, t x₀ ∈ U →
      AddSubgroup.closure { h : H | ∃ x : X, t x ∈ U ∧ h = φ x - φ x₀ } = ⊤) := by
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases hW.eq_or_lt with rfl | hW_pos
  · obtain ⟨_, f, hsupp, h0, _⟩ := shSet_nonempty_of_nonempty hU
    refine fourier_generation t φ U f hsupp h0 le_rfl hchar htriv ?_
    simpa using hsh
  · have hlt : sh U < (Fintype.card X : ℝ) * (U.card : ℝ) / (2 * W * (Fintype.card G : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [div_lt_iff₀ hU_pos] at hsh
      linarith
    obtain ⟨r, ⟨f, hsupp, h0, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (shSet_nonempty_of_nonempty hU) hlt
    exact fourier_generation t φ U f hsupp h0 hW hchar htriv (by
      rw [lt_div_iff₀ (by positivity)] at hr
      unfold shWeight at hr
      have hcardG : (Fintype.card G : ℝ) ≠ 0 := hG_pos.ne'
      have h0_pos : 0 < ‖fourierCoeff f 0‖ := norm_pos_iff.mpr h0
      rw [div_lt_iff₀ h0_pos]
      have hrew : ((U.card : ℝ) / (Fintype.card G : ℝ) *
          (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) / ‖fourierCoeff f 0‖) *
          (2 * W * (Fintype.card G : ℝ)) =
          (2 * W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) / ‖fourierCoeff f 0‖) * (U.card : ℝ) := by
        field_simp [hcardG, h0_pos.ne']
      rw [hrew] at hr
      have hr' : 2 * W * (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) / ‖fourierCoeff f 0‖ <
          (Fintype.card X : ℝ) := lt_of_mul_lt_mul_right hr hU_pos.le
      rwa [div_lt_iff₀ h0_pos] at hr')

end PicardWeil
