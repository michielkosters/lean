module

public import RingSumcheckHensel.UniversalMGF

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace RingSumcheckHensel

/-! ## Theorem 4a: Variable-Ordering Asymmetry in Actual Sumcheck -/

section OrderingAsymmetry

/-- Exact value `maxWinProb (ZMod 27) [1, 2] 1 = 25 / 81`. -/
theorem maxWinProb_Z27_1_2 : maxWinProb (ZMod 27) [1, 2] 1 = 25 / 81 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (3 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (3 ^ 3)) [1, 2] 1 = 25 / 81
  have hds : ∀ d ∈ ([1, 2] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (3 ^ 3)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (3 ^ 3))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 3) 3 [1, 2] 0]
  have hz : (W_capTableZ 3 3 [1, 2]).getD 0 (((3 : ℕ) : ℤ) ^ (3 * [1, 2].length)) = 225 := by decide
  rw [hz]; norm_num

/-- Exact value `maxWinProb (ZMod 27) [2, 1] 1 = 23 / 81`. -/
theorem maxWinProb_Z27_2_1 : maxWinProb (ZMod 27) [2, 1] 1 = 23 / 81 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (3 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (3 ^ 3)) [2, 1] 1 = 23 / 81
  have hds : ∀ d ∈ ([2, 1] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (3 ^ 3)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (3 ^ 3))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 3) 3 [2, 1] 0]
  have hz : (W_capTableZ 3 3 [2, 1]).getD 0 (((3 : ℕ) : ℤ) ^ (3 * [2, 1].length)) = 207 := by decide
  rw [hz]; norm_num

/-- **Theorem 4a (Part 1 — Variable-Ordering Asymmetry over `ZMod 27`, `d ≤ q`):**
`maxWinProb (ZMod 27) [1, 2] 1 = 25/81 > 23/81 = maxWinProb (ZMod 27) [2, 1] 1`. -/
theorem variable_ordering_asymmetry_Z27 :
    maxWinProb (ZMod 27) [1, 2] 1 = 25 / 81 ∧
    maxWinProb (ZMod 27) [2, 1] 1 = 23 / 81 ∧
    maxWinProb (ZMod 27) [2, 1] 1 < maxWinProb (ZMod 27) [1, 2] 1 := by
  refine ⟨maxWinProb_Z27_1_2, maxWinProb_Z27_2_1, ?_⟩
  rw [maxWinProb_Z27_1_2, maxWinProb_Z27_2_1]
  norm_num

/-- Exact value `maxWinProb (ZMod 27) [2, 3] 1 = 42 / 81` (`= 14 / 27`). -/
theorem maxWinProb_Z27_2_3 : maxWinProb (ZMod 27) [2, 3] 1 = 42 / 81 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (3 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (3 ^ 3)) [2, 3] 1 = 42 / 81
  have hds : ∀ d ∈ ([2, 3] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (3 ^ 3)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (3 ^ 3))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 3) 3 [2, 3] 0]
  have hz : (W_capTableZ 3 3 [2, 3]).getD 0 (((3 : ℕ) : ℤ) ^ (3 * [2, 3].length)) = 378 := by decide
  rw [hz]; norm_num

/-- Exact value `maxWinProb (ZMod 27) [3, 2] 1 = 43 / 81`. -/
theorem maxWinProb_Z27_3_2 : maxWinProb (ZMod 27) [3, 2] 1 = 43 / 81 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (3 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (3 ^ 3)) [3, 2] 1 = 43 / 81
  have hds : ∀ d ∈ ([3, 2] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (3 ^ 3)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (3 ^ 3))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 3) 3 [3, 2] 0]
  have hz : (W_capTableZ 3 3 [3, 2]).getD 0 (((3 : ℕ) : ℤ) ^ (3 * [3, 2].length)) = 387 := by decide
  rw [hz]; norm_num

/-- **Same-Ring Bidirectional Variable-Ordering Reversal over `ZMod 27` (`d ≤ q`):**
On the exact same ring `ZMod 27` (`q = 3`, `L = 3`), decreasing `[2, 1]` strictly beats
ascending `[1, 2]` (`23/81 < 25/81`), whereas ascending `[2, 3]` strictly beats decreasing
`[3, 2]` (`42/81 = 14/27 < 43/81`). -/
theorem bidirectional_ordering_reversal_Z27 :
    maxWinProb (ZMod 27) [2, 1] 1 = 23 / 81 ∧
    maxWinProb (ZMod 27) [1, 2] 1 = 25 / 81 ∧
    maxWinProb (ZMod 27) [2, 1] 1 < maxWinProb (ZMod 27) [1, 2] 1 ∧
    maxWinProb (ZMod 27) [2, 3] 1 = 42 / 81 ∧
    maxWinProb (ZMod 27) [3, 2] 1 = 43 / 81 ∧
    maxWinProb (ZMod 27) [2, 3] 1 < maxWinProb (ZMod 27) [3, 2] 1 := by
  refine ⟨maxWinProb_Z27_2_1, maxWinProb_Z27_1_2, ?_,
    maxWinProb_Z27_2_3, maxWinProb_Z27_3_2, ?_⟩
  · rw [maxWinProb_Z27_2_1, maxWinProb_Z27_1_2]; norm_num
  · rw [maxWinProb_Z27_2_3, maxWinProb_Z27_3_2]; norm_num

private lemma list_length_le_sum_of_pos : ∀ {L : List ℕ}, (∀ c ∈ L, 1 ≤ c) → L.length ≤ L.sum
  | [], _ => le_rfl
  | x :: xs, hpos => by
      simp only [List.length_cons, List.sum_cons]
      have hx : 1 ≤ x := hpos x (by simp)
      have hxs := list_length_le_sum_of_pos (L := xs) (fun y hy => hpos y (by simp [hy]))
      omega

/-- When `d ≤ s₁` and `d ≤ s₂`, the branch-count cap never binds, so `bestGain s₁ d = bestGain s₂ d`. -/
lemma bestGain_eq_of_d_le {s₁ s₂ d : ℕ} (hd1 : d ≤ s₁) (hd2 : d ≤ s₂) (gain : ℕ → ℝ) :
    bestGain s₁ d gain = bestGain s₂ d gain := by
  apply le_antisymm
  · obtain ⟨L, _, hpos, hsum, heq⟩ := exists_list_eq_bestGain s₁ d gain
    rw [← heq]
    have hlen : L.length ≤ s₂ := le_trans (list_length_le_sum_of_pos hpos) (le_trans hsum hd2)
    exact list_gain_le_bestGain hlen hpos hsum
  · obtain ⟨L, _, hpos, hsum, heq⟩ := exists_list_eq_bestGain s₂ d gain
    rw [← heq]
    have hlen : L.length ≤ s₁ := le_trans (list_length_le_sum_of_pos hpos) (le_trans hsum hd1)
    exact list_gain_le_bestGain hlen hpos hsum

/-- Strictly below `q` (`d < q`), level-0 root-capping never binds: `PhiCap q k d φ = Phi q k d φ`. -/
lemma PhiCap_eq_Phi_of_lt_q {q k d : ℕ} (hd : d < q) (φ : ℕ → ℝ) :
    PhiCap q k d φ = Phi q k d φ := by
  cases k with
  | zero => rw [PhiCap_zero, Phi_zero]
  | succ k =>
      simp only [PhiCap, PhiWithCap, Phi]
      rw [bestGain_eq_of_d_le (by omega : d ≤ q - 1) (by omega : d ≤ q)]

/-- Strictly below `q` (`∀ d ∈ ds, d < q`), the capped and uncapped multi-round DPs coincide
identically: `W_cap q k ds v = W_uncap q k ds v`. -/
theorem W_cap_eq_W_uncap_of_lt_q {q k : ℕ} {ds : List ℕ}
    (hds : ∀ d ∈ ds, d < q) (v : ℕ) :
    W_cap q k ds v = W_uncap q k ds v := by
  induction ds generalizing v with
  | nil => rfl
  | cons d ds ih =>
      simp only [W_cap, W_uncap]
      split_ifs with hkv
      · rfl
      · have hd : d < q := hds d (by simp)
        have hds' : ∀ d' ∈ ds, d' < q := fun d' hd' => hds d' (by simp [hd'])
        have hfun : (fun t => W_cap q k ds (v + t)) = (fun t => W_uncap q k ds (v + t)) :=
          funext fun t => ih hds' (v + t)
        rw [hfun, PhiCap_eq_Phi_of_lt_q hd]

/-- In the strict sub-`q` regime (`1 ≤ d_i < q`), root-capping never activates, so exact adaptive
Sumcheck soundness equals BOTH `W_cap` and `W_uncap` identically. -/
theorem adaptive_sumcheck_eq_W_uncap_of_lt_q
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d ∧ d < FiniteChainRing.q R) (Δ : R) :
    maxWinProb R ds Δ =
      W_uncap (FiniteChainRing.q R) (FiniteChainRing.len R) ds (FiniteChainRing.val Δ) := by
  have hle : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ FiniteChainRing.q R := fun d hd =>
    ⟨(hds d hd).1, le_of_lt (hds d hd).2⟩
  rw [(adaptive_sumcheck_exact_of_le_q hle Δ).1,
      W_cap_eq_W_uncap_of_lt_q (fun d hd => (hds d hd).2)]

/-- Exact value `maxWinProb (ZMod 25) [1, 2] 1 = 33 / 125` (strictly sub-`q`, `W_cap = W_uncap`). -/
theorem maxWinProb_Z25_1_2 : maxWinProb (ZMod 25) [1, 2] 1 = 33 / 125 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero (2 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (5 ^ 2)) [1, 2] 1 = 33 / 125
  have hds : ∀ d ∈ ([1, 2] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (5 ^ 2)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (5 ^ 2))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 5) 2 [1, 2] 0]
  have hz : (W_capTableZ 5 2 [1, 2]).getD 0 (((5 : ℕ) : ℤ) ^ (2 * [1, 2].length)) = 165 := by decide
  rw [hz]; norm_num

/-- Exact value `maxWinProb (ZMod 25) [2, 1] 1 = 29 / 125` (strictly sub-`q`, `W_cap = W_uncap`). -/
theorem maxWinProb_Z25_2_1 : maxWinProb (ZMod 25) [2, 1] 1 = 29 / 125 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero (2 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (5 ^ 2)) [2, 1] 1 = 29 / 125
  have hds : ∀ d ∈ ([2, 1] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (5 ^ 2)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (5 ^ 2))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 5) 2 [2, 1] 0]
  have hz : (W_capTableZ 5 2 [2, 1]).getD 0 (((5 : ℕ) : ℤ) ^ (2 * [2, 1].length)) = 145 := by decide
  rw [hz]; norm_num

/-- Exact value `maxWinProb (ZMod 25) [2, 3] 1 = 52 / 125` (strictly sub-`q`, `W_cap = W_uncap`). -/
theorem maxWinProb_Z25_2_3 : maxWinProb (ZMod 25) [2, 3] 1 = 52 / 125 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero (2 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (5 ^ 2)) [2, 3] 1 = 52 / 125
  have hds : ∀ d ∈ ([2, 3] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (5 ^ 2)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (5 ^ 2))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 5) 2 [2, 3] 0]
  have hz : (W_capTableZ 5 2 [2, 3]).getD 0 (((5 : ℕ) : ℤ) ^ (2 * [2, 3].length)) = 260 := by decide
  rw [hz]; norm_num

/-- Exact value `maxWinProb (ZMod 25) [3, 2] 1 = 53 / 125` (strictly sub-`q`, `W_cap = W_uncap`). -/
theorem maxWinProb_Z25_3_2 : maxWinProb (ZMod 25) [3, 2] 1 = 53 / 125 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero (2 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (5 ^ 2)) [3, 2] 1 = 53 / 125
  have hds : ∀ d ∈ ([3, 2] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (5 ^ 2)) := by
    intro d hd
    rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (5 ^ 2))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 5) 2 [3, 2] 0]
  have hz : (W_capTableZ 5 2 [3, 2]).getD 0 (((5 : ℕ) : ℤ) ^ (2 * [3, 2].length)) = 265 := by decide
  rw [hz]; norm_num

/-- **Strict-Sub-`q` Uncapped Bidirectional Variable-Ordering Reversal over `ZMod 25`:**
Over `ZMod 25` (`q = 5`, `L = 2`), all degrees satisfy `d_i < q` so root-capping never
activates (`maxWinProb = W_cap = W_uncap`), yet on the exact same ring:
- Decreasing `[2, 1]` beats ascending `[1, 2]` (`29/125 < 33/125`);
- Ascending `[2, 3]` beats decreasing `[3, 2]` (`52/125 < 53/125`). -/
theorem bidirectional_ordering_reversal_Z25_sub_q :
    maxWinProb (ZMod 25) [2, 1] 1 = 29 / 125 ∧
    maxWinProb (ZMod 25) [1, 2] 1 = 33 / 125 ∧
    maxWinProb (ZMod 25) [2, 1] 1 < maxWinProb (ZMod 25) [1, 2] 1 ∧
    maxWinProb (ZMod 25) [2, 3] 1 = 52 / 125 ∧
    maxWinProb (ZMod 25) [3, 2] 1 = 53 / 125 ∧
    maxWinProb (ZMod 25) [2, 3] 1 < maxWinProb (ZMod 25) [3, 2] 1 ∧
    W_uncap 5 2 [2, 3] 0 = 52 / 125 ∧
    W_uncap 5 2 [3, 2] 0 = 53 / 125 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : NeZero (2 : ℕ) := ⟨by omega⟩
  have hu23 : W_uncap 5 2 [2, 3] 0 = 52 / 125 := by
    have hlt : ∀ d ∈ ([2, 3] : List ℕ), 1 ≤ d ∧ d < FiniteChainRing.q (ZMod (5 ^ 2)) := by
      intro d hd; rw [zmodPow_q]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega
    have h := adaptive_sumcheck_eq_W_uncap_of_lt_q (R := ZMod (5 ^ 2)) hlt 1
    rw [zmodPow_q, zmodPow_len, FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one] at h
    exact h.symm.trans maxWinProb_Z25_2_3
  have hu32 : W_uncap 5 2 [3, 2] 0 = 53 / 125 := by
    have hlt : ∀ d ∈ ([3, 2] : List ℕ), 1 ≤ d ∧ d < FiniteChainRing.q (ZMod (5 ^ 2)) := by
      intro d hd; rw [zmodPow_q]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega
    have h := adaptive_sumcheck_eq_W_uncap_of_lt_q (R := ZMod (5 ^ 2)) hlt 1
    rw [zmodPow_q, zmodPow_len, FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one] at h
    exact h.symm.trans maxWinProb_Z25_3_2
  refine ⟨maxWinProb_Z25_2_1, maxWinProb_Z25_1_2, ?_,
    maxWinProb_Z25_2_3, maxWinProb_Z25_3_2, ?_, hu23, hu32⟩
  · rw [maxWinProb_Z25_2_1, maxWinProb_Z25_1_2]; norm_num
  · rw [maxWinProb_Z25_2_3, maxWinProb_Z25_3_2]; norm_num

/-- Exact value `maxWinProb (ZMod 8) [3, 1] 1 = 9 / 16`. -/
theorem maxWinProb_Z8_3_1 : maxWinProb (ZMod 8) [3, 1] 1 = 9 / 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (3 : ℕ) := ⟨by omega⟩
  have hW : W_cap 2 3 [3, 1] 0 = 9 / 16 := by
    rw [← W_capTableZ_getD_cast (by omega : 0 < 2) 3 [3, 1] 0]
    have hz : (W_capTableZ 2 3 [3, 1]).getD 0 (((2 : ℕ) : ℤ) ^ (3 * [3, 1].length)) = 36 := by decide
    rw [hz]; norm_num
  apply le_antisymm
  · have hpos : ∀ d ∈ ([3, 1] : List ℕ), 1 ≤ d := by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega
    refine maxWinProb_le ⟨trivialProver [3, 1] hpos 1⟩ fun P => ?_
    cases P with
    | cons poly₁ hdeg₁ hsum₁ next₁ =>
        rw [winProb_cons]
        have hRpos : (0 : ℝ) < Fintype.card (ZMod (2 ^ 3)) := Nat.cast_pos.2 Fintype.card_pos
        have hds2 : ∀ d ∈ ([1] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (2 ^ 3)) := by
          intro d hd; rw [zmodPow_q]; simp only [List.mem_singleton] at hd; subst hd; omega
        have hstep : (∑ r₁ : ZMod (2 ^ 3), winProb (next₁ r₁)) / (Fintype.card (ZMod (2 ^ 3)) : ℝ) ≤
            (∑ r₁ : ZMod (2 ^ 3), W_cap 2 3 [1] (FiniteChainRing.val (poly₁.eval r₁))) /
              (Fintype.card (ZMod (2 ^ 3)) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
          refine Finset.sum_le_sum fun r₁ _ => ?_
          have h2 := winProb_le_W_cap_of_le_q (R := ZMod (2 ^ 3)) hds2 (next₁ r₁)
          simpa only [zmodPow_q, zmodPow_len] using h2
        refine le_trans hstep ?_
        have h1ne : (1 : ZMod (2 ^ 3)) ≠ 0 := by decide
        have hval1 : FiniteChainRing.val (1 : ZMod (2 ^ 3)) = 0 :=
          FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one
        have hle := single_round_le_drop_bound (R := ZMod (2 ^ 3)) (d := 3)
          h1ne hdeg₁ hsum₁ (W_cap_monotone (by omega : 0 < 2) 3 [1])
          (B := W_cap 2 3 [3, 1] 0) ?_ ?_
        · exact le_trans hle (le_of_eq hW)
        · rw [zmodPow_q, zmodPow_len, hval1, Nat.sub_zero]
          conv_rhs => unfold W_cap
          have h03 : ¬ (3 ≤ (0 : ℕ)) := by omega
          simp only [h03, ↓reduceIte, Nat.sub_zero]
          exact le_rfl
        · intro u hu
          rw [hval1] at hu
          omega
  · rw [← hW]
    have hpos : ∀ d ∈ ([3, 1] : List ℕ), 1 ≤ d := by
      intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> omega
    have hlow := W_cap_le_maxWinProb (R := ZMod (2 ^ 3)) [3, 1] hpos 1
    rwa [zmodPow_q, zmodPow_len, FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one] at hlow

/-- **Theorem 4a (Part 2 — Variable-Ordering Asymmetry over `ZMod 8`):**
`maxWinProb (ZMod 8) [1, 3] 1 = 5/8 > 9/16 = maxWinProb (ZMod 8) [3, 1] 1`. -/
theorem variable_ordering_asymmetry_Z8 :
    maxWinProb (ZMod 8) [1, 3] 1 = 5 / 8 ∧
    maxWinProb (ZMod 8) [3, 1] 1 = 9 / 16 ∧
    maxWinProb (ZMod 8) [3, 1] 1 < maxWinProb (ZMod 8) [1, 3] 1 := by
  refine ⟨maxWinProb_Z8_1_3, maxWinProb_Z8_3_1, ?_⟩
  rw [maxWinProb_Z8_1_3, maxWinProb_Z8_3_1]
  norm_num

private lemma ofFn_9_eq (f : Fin 9 → ℤ) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℤ)
    (h0 : f 0 = a0) (h1 : f 1 = a1) (h2 : f 2 = a2) (h3 : f 3 = a3) (h4 : f 4 = a4)
    (h5 : f 5 = a5) (h6 : f 6 = a6) (h7 : f 7 = a7) (h8 : f 8 = a8) :
    List.ofFn f = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one]
  exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2
    (congrArg₂ List.cons h3 (congrArg₂ List.cons h4 (congrArg₂ List.cons h5
      (congrArg₂ List.cons h6 (congrArg₂ List.cons h7 (congrArg₂ List.cons h8 rfl))))))))

private lemma PhiCapZ_2_8_2_eq (φ : ℕ → ℤ) (a7 a6 : ℤ)
    (h7 : PhiZ 2 7 1 (fun t => φ (min 8 (1 + t))) = a7)
    (h6 : PhiZ 2 6 2 (fun t => φ (min 8 (2 + t))) = a6) :
    PhiCapZ 2 8 2 φ =
      2 ^ 8 * φ 0 + maxZ (maxZ 0 (a7 - 2 ^ 7 * φ 0)) (2 * a6 - 2 ^ 7 * φ 0) := by
  simp only [PhiCapZ, bestGainZ, maxOverIccZ, h7, h6]
  norm_num

/-- Exact 4-round value `maxWinProb (ZMod 256) [2, 2, 1, 1] 1 = 349 / 1024`. -/
theorem maxWinProb_Z256_2_2_1_1 : maxWinProb (ZMod 256) [2, 2, 1, 1] 1 = 349 / 1024 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (8 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (2 ^ 8)) [2, 2, 1, 1] 1 = 349 / 1024
  have hds : ∀ d ∈ ([2, 2, 1, 1] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (2 ^ 8)) := by
    intro d hd; rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (2 ^ 8))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 2) 8 [2, 2, 1, 1] 0]
  have h1 : W_capTableZ 2 8 [1] = [1, 2, 4, 8, 16, 32, 64, 128, 256] := by decide
  have h2 : W_capTableZ 2 8 [1, 1] =
      [1280, 2304, 4096, 7168, 12288, 20480, 32768, 49152, 65536] := by
    conv_lhs => unfold W_capTableZ
    rw [h1]; decide
  have h3 : W_capTableZ 2 8 [2, 1, 1] =
      [2654208, 3637248, 4980736, 6684672, 8912896, 11010048, 12582912, 14680064, 16777216] := by
    conv_lhs => unfold W_capTableZ
    rw [h2]
    exact ofFn_9_eq _ _ _ _ _ _ _ _ _ _
      (by
        have h08 : ¬ (8 ≤ (0 : ℕ)) := by omega
        simp only [Fin.val_zero, h08, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, zero_add]
        rw [PhiCapZ_2_8_2_eq _ 753664 1245184 (by decide) (by decide)]
        decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h4 : (W_capTableZ 2 8 [2, 2, 1, 1]).getD 0 (((2 : ℕ) : ℤ) ^ (8 * [2, 2, 1, 1].length)) =
      1463812096 := by
    conv_lhs => unfold W_capTableZ
    rw [h3]
    have h08 : ¬ (8 ≤ (0 : ℕ)) := by omega
    have h09 : (0 : ℕ) < 8 + 1 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h09, ↓reduceDIte,
      Option.getD_some, h08, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, zero_add]
    rw [PhiCapZ_2_8_2_eq _ 671088640 562036736 (by decide) (by decide)]
    decide
  rw [h4]; norm_num

/-- Exact 4-round value `maxWinProb (ZMod 256) [1, 1, 2, 2] 1 = 391 / 1024`. -/
theorem maxWinProb_Z256_1_1_2_2 : maxWinProb (ZMod 256) [1, 1, 2, 2] 1 = 391 / 1024 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (8 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (2 ^ 8)) [1, 1, 2, 2] 1 = 391 / 1024
  have hds : ∀ d ∈ ([1, 1, 2, 2] : List ℕ), 1 ≤ d ∧ d ≤ FiniteChainRing.q (ZMod (2 ^ 8)) := by
    intro d hd; rw [zmodPow_q]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  rw [(adaptive_sumcheck_exact_of_le_q hds (1 : ZMod (2 ^ 8))).1,
      zmodPow_q, zmodPow_len,
      FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
      ← W_capTableZ_getD_cast (by omega : 0 < 2) 8 [1, 1, 2, 2] 0]
  have h0 : W_capTableZ 2 8 [] = [0, 0, 0, 0, 0, 0, 0, 0, 1] := by decide
  have h1 : W_capTableZ 2 8 [2] = [16, 32, 32, 64, 64, 128, 128, 128, 256] := by
    conv_lhs => unfold W_capTableZ
    rw [h0]
    exact ofFn_9_eq _ _ _ _ _ _ _ _ _ _
      (by
        have h08 : ¬ (8 ≤ (0 : ℕ)) := by omega
        simp only [Fin.val_zero, h08, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, zero_add]
        rw [PhiCapZ_2_8_2_eq _ 1 8 (by decide) (by decide)]
        decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h2 : W_capTableZ 2 8 [2, 2] =
      [13312, 20480, 22528, 32768, 32768, 49152, 49152, 49152, 65536] := by
    conv_lhs => unfold W_capTableZ
    rw [h1]
    exact ofFn_9_eq _ _ _ _ _ _ _ _ _ _
      (by
        have h08 : ¬ (8 ≤ (0 : ℕ)) := by omega
        simp only [Fin.val_zero, h08, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero, zero_add]
        rw [PhiCapZ_2_8_2_eq _ 5760 5632 (by decide) (by decide)]
        decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have h3 : W_capTableZ 2 8 [1, 2, 2] =
      [4931584, 6455296, 7667712, 9568256, 10747904, 13107200, 13631488, 14680064, 16777216] := by
    conv_lhs => unfold W_capTableZ
    rw [h2]; decide
  have h4 : (W_capTableZ 2 8 [1, 1, 2, 2]).getD 0 (((2 : ℕ) : ℤ) ^ (8 * [1, 1, 2, 2].length)) =
      1639972864 := by
    conv_lhs => unfold W_capTableZ
    rw [h3]; decide
  rw [h4]; norm_num

/-- **Theorem 4a (Part 3 — 4-Round Variable-Ordering Asymmetry over `ZMod 256`):**
`maxWinProb (ZMod 256) [2, 2, 1, 1] 1 = 349/1024 < 391/1024 = maxWinProb (ZMod 256) [1, 1, 2, 2] 1`. -/
theorem variable_ordering_asymmetry_Z256 :
    maxWinProb (ZMod 256) [2, 2, 1, 1] 1 = 349 / 1024 ∧
    maxWinProb (ZMod 256) [1, 1, 2, 2] 1 = 391 / 1024 ∧
    maxWinProb (ZMod 256) [2, 2, 1, 1] 1 < maxWinProb (ZMod 256) [1, 1, 2, 2] 1 := by
  refine ⟨maxWinProb_Z256_2_2_1_1, maxWinProb_Z256_1_1_2_2, ?_⟩
  rw [maxWinProb_Z256_2_2_1_1, maxWinProb_Z256_1_1_2_2]
  norm_num

end OrderingAsymmetry

/-! ## Theorem 4b: Universal Symmetry Lemma & Strict Adaptive-vs-Static Separation -/

section AdaptiveVsStatic

/-- Evaluation of a bivariate polynomial `F ∈ R[X][Y]` at `(x, y) ∈ R × R`. -/
noncomputable def evalBivar {R : Type*} [CommRing R] (F : (R[X])[X]) (x y : R) : R :=
  (F.map (Polynomial.evalRingHom x)).eval y

lemma evalBivar_eq_eval_eval {R : Type*} [CommRing R] (F : (R[X])[X]) (x y : R) :
    evalBivar F x y = (F.eval (Polynomial.C y)).eval x := by
  unfold evalBivar
  change (F.map (Polynomial.evalRingHom x)).eval y =
    (Polynomial.evalRingHom x) (F.eval (Polynomial.C y))
  have h := Polynomial.eval_map_apply (p := F) (Polynomial.evalRingHom x) (Polynomial.C y)
  simpa using h

/-- A static (non-interactive) bivariate Sumcheck prover over `R` sending a single bivariate
polynomial `F(X, Y)` of bidegree `(d₁, d₂)` whose Boolean-hypercube sum equals `Δ`. -/
structure StaticBivarProver (R : Type*) [CommRing R] (d₁ d₂ : ℕ) (Δ : R) where
  F : (R[X])[X]
  hdegY : F.natDegree ≤ d₂
  hdegX : ∀ j : ℕ, (F.coeff j).natDegree ≤ d₁
  hsum : evalBivar F 0 0 + evalBivar F 0 1 + evalBivar F 1 0 + evalBivar F 1 1 = Δ

/-- Exact winning probability of a static bivariate prover under `(r₁, r₂) ∼ Unif(R²)`. -/
noncomputable def staticWinProb {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {d₁ d₂ : ℕ} {Δ : R} (S : StaticBivarProver R d₁ d₂ Δ) : ℝ :=
  (∑ r₁ : R, ∑ r₂ : R, if evalBivar S.F r₁ r₂ = 0 then (1 : ℝ) else 0) /
    ((Fintype.card R : ℝ) ^ 2)

/-- Embed any static bivariate prover `S` of bidegree `(d₁, d₂)` as an adaptive `[d₁, d₂]` prover
with identical winning probability. -/
noncomputable def staticToAdaptive {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {Δ : R}
    (S : StaticBivarProver R d₁ d₂ Δ) : AdaptiveProver R [d₁, d₂] Δ :=
  let e₁ : R[X] := S.F.eval (Polynomial.C 0) + S.F.eval (Polynomial.C 1)
  have heval_deg : ∀ c : R, (S.F.eval (Polynomial.C c)).natDegree ≤ d₁ := by
    intro c
    rw [Polynomial.eval_eq_sum_range]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    calc
      (S.F.coeff j * (Polynomial.C c) ^ j).natDegree
          = (Polynomial.C (c ^ j) * S.F.coeff j).natDegree := by rw [← map_pow, mul_comm]
      _ ≤ (S.F.coeff j).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ d₁ := S.hdegX j
  have he₁_deg : e₁.natDegree ≤ d₁ :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (heval_deg 0) (heval_deg 1))
  have he₁_eval : ∀ r₁ : R, e₁.eval r₁ = evalBivar S.F r₁ 0 + evalBivar S.F r₁ 1 := by
    intro r₁
    dsimp [e₁]
    rw [Polynomial.eval_add, evalBivar_eq_eval_eval, evalBivar_eq_eval_eval]
  have he₁_sum : e₁.eval 0 + e₁.eval 1 = Δ := by
    calc
      e₁.eval 0 + e₁.eval 1
          = (evalBivar S.F 0 0 + evalBivar S.F 0 1) +
            (evalBivar S.F 1 0 + evalBivar S.F 1 1) := by rw [he₁_eval 0, he₁_eval 1]
      _ = evalBivar S.F 0 0 + evalBivar S.F 0 1 + evalBivar S.F 1 0 + evalBivar S.F 1 1 := by ring
      _ = Δ := S.hsum
  .cons e₁ he₁_deg he₁_sum fun r₁ =>
    let e₂ : R[X] := S.F.map (Polynomial.evalRingHom r₁)
    have he₂_deg : e₂.natDegree ≤ d₂ := le_trans Polynomial.natDegree_map_le S.hdegY
    have he₂_sum : e₂.eval 0 + e₂.eval 1 = e₁.eval r₁ := by
      rw [he₁_eval r₁]
      rfl
    .cons e₂ he₂_deg he₂_sum (fun _ => .nil _)

lemma winProb_staticToAdaptive {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {d₁ d₂ : ℕ} {Δ : R} (S : StaticBivarProver R d₁ d₂ Δ) :
    winProb (staticToAdaptive S) = staticWinProb S := by
  unfold staticToAdaptive staticWinProb
  simp only [winProb_cons, winProb_nil]
  have h1 : (∑ r₁ : R, (∑ r₂ : R,
      if (S.F.map (Polynomial.evalRingHom r₁)).eval r₂ = 0 then (1 : ℝ) else 0) /
        (Fintype.card R : ℝ)) / (Fintype.card R : ℝ) =
      (∑ r₁ : R, ∑ r₂ : R, if evalBivar S.F r₁ r₂ = 0 then (1 : ℝ) else 0) /
        ((Fintype.card R : ℝ) ^ 2) := by
    simp only [evalBivar, div_eq_mul_inv, ← Finset.sum_mul, sq, mul_inv, mul_assoc]
    rfl
  exact h1

/-- Transpose a bivariate polynomial `F(X, Y) ↦ F(Y, X)` of bidegree `(d₁, d₂)` to `(d₂, d₁)`. -/
noncomputable def swapBivar {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (F : (R[X])[X]) : (R[X])[X] :=
  ∑ i ∈ Finset.range (d₁ + 1),
    Polynomial.monomial i (∑ j ∈ Finset.range (d₂ + 1), Polynomial.monomial j ((F.coeff j).coeff i))

lemma swapBivar_coeff {R : Type*} [CommRing R] (d₁ d₂ : ℕ) (F : (R[X])[X]) (i : ℕ) :
    (swapBivar d₁ d₂ F).coeff i =
      if i ≤ d₁ then ∑ j ∈ Finset.range (d₂ + 1), Polynomial.monomial j ((F.coeff j).coeff i)
      else 0 := by
  change (Polynomial.lcoeff (R[X]) i) (swapBivar d₁ d₂ F) = _
  unfold swapBivar
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hi : i ≤ d₁
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hni; exact absurd (Finset.mem_range.2 (by omega)) hni
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < d₁ + 1 := Finset.mem_range.1 hk
    have hki : k ≠ i := by omega
    simp [hki]

lemma evalBivar_swapBivar {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {F : (R[X])[X]}
    (hdegY : F.natDegree ≤ d₂) (hdegX : ∀ j, (F.coeff j).natDegree ≤ d₁) (x y : R) :
    evalBivar (swapBivar d₁ d₂ F) y x = evalBivar F x y := by
  unfold evalBivar
  have h1 : ((swapBivar d₁ d₂ F).map (Polynomial.evalRingHom y)).eval x =
      ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
        ((F.coeff j).coeff i) * y ^ j * x ^ i := by
    have hdeg_map : ((swapBivar d₁ d₂ F).map (Polynomial.evalRingHom y)).natDegree ≤ d₁ := by
      refine le_trans Polynomial.natDegree_map_le ?_
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [swapBivar_coeff]
      have hnot : ¬ i ≤ d₁ := by omega
      simp [hnot]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i ≤ d₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Polynomial.coeff_map, swapBivar_coeff]
    simp only [hil, ↓reduceIte]
    change (Polynomial.evalRingHom y)
        (∑ j ∈ Finset.range (d₂ + 1), Polynomial.monomial j ((F.coeff j).coeff i)) * x ^ i = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Polynomial.monomial j ((F.coeff j).coeff i)).eval y * x ^ i = _
    rw [Polynomial.eval_monomial]
  have h2 : (F.map (Polynomial.evalRingHom x)).eval y =
      ∑ j ∈ Finset.range (d₂ + 1), ∑ i ∈ Finset.range (d₁ + 1),
        ((F.coeff j).coeff i) * y ^ j * x ^ i := by
    have hdeg_map : (F.map (Polynomial.evalRingHom x)).natDegree ≤ d₂ :=
      le_trans Polynomial.natDegree_map_le hdegY
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map]
    change (F.coeff j).eval x * y ^ j = _
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdegX j)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, h2, Finset.sum_comm]

/-- Swap the variables of a `StaticBivarProver` from bidegree `(d₁, d₂)` to `(d₂, d₁)`. -/
noncomputable def swapStaticProver {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {Δ : R}
    (S : StaticBivarProver R d₁ d₂ Δ) : StaticBivarProver R d₂ d₁ Δ where
  F := swapBivar d₁ d₂ S.F
  hdegY := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [swapBivar_coeff]
    have hnot : ¬ i ≤ d₁ := by omega
    simp [hnot]
  hdegX := by
    intro i
    rw [swapBivar_coeff]
    split_ifs
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      exact le_trans (Polynomial.natDegree_monomial_le ((S.F.coeff j).coeff i))
        (by have := Finset.mem_range.1 hj; omega)
    · simp
  hsum := by
    calc
      evalBivar (swapBivar d₁ d₂ S.F) 0 0 + evalBivar (swapBivar d₁ d₂ S.F) 0 1 +
          evalBivar (swapBivar d₁ d₂ S.F) 1 0 + evalBivar (swapBivar d₁ d₂ S.F) 1 1
          = evalBivar S.F 0 0 + evalBivar S.F 1 0 + evalBivar S.F 0 1 + evalBivar S.F 1 1 := by
              rw [evalBivar_swapBivar S.hdegY S.hdegX, evalBivar_swapBivar S.hdegY S.hdegX,
                  evalBivar_swapBivar S.hdegY S.hdegX, evalBivar_swapBivar S.hdegY S.hdegX]
      _ = evalBivar S.F 0 0 + evalBivar S.F 0 1 + evalBivar S.F 1 0 + evalBivar S.F 1 1 := by ring
      _ = Δ := S.hsum

lemma staticWinProb_swap {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {d₁ d₂ : ℕ} {Δ : R} (S : StaticBivarProver R d₁ d₂ Δ) :
    staticWinProb (swapStaticProver S) = staticWinProb S := by
  unfold staticWinProb swapStaticProver
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  rw [evalBivar_swapBivar S.hdegY S.hdegX]

/-- **Universal Symmetry Lemma (`staticWinProb_le_min_adaptive`):**
For ANY finite commutative ring `R` and ANY static bivariate Sumcheck prover `S` of bidegree
`(d₁, d₂)`, its winning probability is at most `min(maxWinProb R [d₁, d₂] Δ, maxWinProb R [d₂, d₁] Δ)`. -/
theorem staticWinProb_le_min_adaptive
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    {d₁ d₂ : ℕ} {Δ : R} (S : StaticBivarProver R d₁ d₂ Δ) :
    staticWinProb S ≤ min (maxWinProb R [d₁, d₂] Δ) (maxWinProb R [d₂, d₁] Δ) := by
  refine le_min ?_ ?_
  · rw [← winProb_staticToAdaptive S]
    exact winProb_le_maxWinProb (staticToAdaptive S)
  · rw [← staticWinProb_swap S, ← winProb_staticToAdaptive (swapStaticProver S)]
    exact winProb_le_maxWinProb (staticToAdaptive (swapStaticProver S))

/-- **Theorem 4b (Part 1 — Strict Adaptive-vs-Static Separation over `ZMod 27`):**
Every static bivariate prover of bidegree `(1, 2)` over `ZMod 27` wins with probability
`≤ 23/81`, strictly below `maxWinProb (ZMod 27) [1, 2] 1 = 25/81`. -/
theorem adaptive_beats_static_Z27 (S : StaticBivarProver (ZMod 27) 1 2 1) :
    staticWinProb S ≤ 23 / 81 ∧ staticWinProb S < maxWinProb (ZMod 27) [1, 2] 1 := by
  have hle := le_trans (staticWinProb_le_min_adaptive S) (min_le_right _ _)
  rw [maxWinProb_Z27_2_1] at hle
  refine ⟨hle, ?_⟩
  rw [maxWinProb_Z27_1_2]
  linarith

/-- **Theorem 4b (Part 2 — Strict Adaptive-vs-Static Separation over `ZMod 8`):**
Every static bivariate prover of bidegree `(1, 3)` over `ZMod 8` wins with probability
`≤ 9/16`, strictly below `maxWinProb (ZMod 8) [1, 3] 1 = 5/8`. -/
theorem adaptive_beats_static_Z8 (S : StaticBivarProver (ZMod 8) 1 3 1) :
    staticWinProb S ≤ 9 / 16 ∧ staticWinProb S < maxWinProb (ZMod 8) [1, 3] 1 := by
  have hle := le_trans (staticWinProb_le_min_adaptive S) (min_le_right _ _)
  rw [maxWinProb_Z8_3_1] at hle
  refine ⟨hle, ?_⟩
  rw [maxWinProb_Z8_1_3]
  linarith

/-- **Theorem 4b (Part 3 — Strict Adaptive-vs-Static Separation on a Decreasing Schedule over `ZMod 27`):**
By the bidirectional reversal `maxWinProb (ZMod 27) [2, 3] 1 = 42/81 < 43/81 = maxWinProb (ZMod 27) [3, 2] 1`
and universal bivariate transpose symmetry, every static bivariate prover of bidegree `(3, 2)`
over `ZMod 27` wins with probability `≤ 42/81 = 14/27`, strictly below adaptive `[3, 2]`. -/
theorem adaptive_beats_static_Z27_3_2 (S : StaticBivarProver (ZMod 27) 3 2 1) :
    staticWinProb S ≤ 42 / 81 ∧ staticWinProb S < maxWinProb (ZMod 27) [3, 2] 1 := by
  have hle := le_trans (staticWinProb_le_min_adaptive S) (min_le_right _ _)
  rw [maxWinProb_Z27_2_3] at hle
  refine ⟨hle, ?_⟩
  rw [maxWinProb_Z27_3_2]
  linarith

/-- **Theorem 4b (Part 4 — Strict Adaptive-vs-Static Separation Strictly Below `q` over `ZMod 25`):**
Even strictly below `q = 5` (no root-capping, `maxWinProb = W_cap = W_uncap`) and on a decreasing
schedule `(3, 2)`, every static `(3, 2)` prover over `ZMod 25` wins with probability `≤ 52/125`,
strictly below `maxWinProb (ZMod 25) [3, 2] 1 = 53/125`. -/
theorem adaptive_beats_static_Z25_3_2 (S : StaticBivarProver (ZMod 25) 3 2 1) :
    staticWinProb S ≤ 52 / 125 ∧ staticWinProb S < maxWinProb (ZMod 25) [3, 2] 1 := by
  have hle := le_trans (staticWinProb_le_min_adaptive S) (min_le_right _ _)
  rw [maxWinProb_Z25_2_3] at hle
  refine ⟨hle, ?_⟩
  rw [maxWinProb_Z25_3_2]
  linarith

end AdaptiveVsStatic

/-! ## Theorem 4c: Zero-Range-Proof Modulus-Lifted `ℤ_{2^64}` Multiplication Soundness -/

section ModulusLiftedMul

/-- **Theorem 4c (General Modulus-Lifted Multiplication Soundness, Zero Range Proofs):**
For ANY bit-width `k₀ ≥ 1`, ANY lifting margin `ℓ ≥ 1`, and ANY `a, b, c, q_w ∈ ZMod (2^(k₀ + ℓ))`:
if `(a * b : ZMod (2^k₀)) ≠ (c : ZMod (2^k₀))` under the canonical projection, then for **EVERY**
un-range-checked wrap witness `q_w`, the lifted constraint `z = a * b - c - 2^k₀ * q_w` has
2-adic valuation strictly less than `k₀`, preserving the FULL guard gap `t = (k₀ + ℓ) - val z ≥ ℓ + 1`! -/
theorem modulus_lift_mul_soundness
    {k₀ ℓ : ℕ} (hk₀ : 1 ≤ k₀) (hℓ : 1 ≤ ℓ)
    (a b c q_w : ZMod (2 ^ (k₀ + ℓ)))
    (hne : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k₀ ℓ)) (ZMod (2 ^ k₀)) a *
           ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k₀ ℓ)) (ZMod (2 ^ k₀)) b ≠
           ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k₀ ℓ)) (ZMod (2 ^ k₀)) c) :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : NeZero (k₀ + ℓ) := ⟨by omega⟩
    let z : ZMod (2 ^ (k₀ + ℓ)) := a * b - c - (2 : ZMod (2 ^ (k₀ + ℓ))) ^ k₀ * q_w
    FiniteChainRing.val z < k₀ ∧
    ℓ + 1 ≤ FiniteChainRing.len (R := ZMod (2 ^ (k₀ + ℓ))) - FiniteChainRing.val z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (k₀ + ℓ) := ⟨by omega⟩
  intro z
  let proj : ZMod (2 ^ (k₀ + ℓ)) →+* ZMod (2 ^ k₀) :=
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right k₀ ℓ)) (ZMod (2 ^ k₀))
  have hproj_2pow : proj ((2 : ZMod (2 ^ (k₀ + ℓ))) ^ k₀) = 0 := by
    have h2 : (2 : ZMod (2 ^ (k₀ + ℓ))) = ((2 : ℕ) : ZMod (2 ^ (k₀ + ℓ))) := rfl
    rw [h2, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hlt : FiniteChainRing.val z < k₀ := by
    by_contra hge
    have hk₀_le : k₀ ≤ FiniteChainRing.val z := by omega
    have hk₀_len : k₀ ≤ FiniteChainRing.len (R := ZMod (2 ^ (k₀ + ℓ))) := by
      rw [zmodPow_len]; omega
    obtain ⟨w, hw⟩ := (FiniteChainRing.le_val_iff_exists_mul_pow hk₀_len).1 hk₀_le
    rw [zmodPow_π] at hw
    have hp1 : proj z = 0 := by
      rw [hw, map_mul]
      change proj ((2 : ZMod (2 ^ (k₀ + ℓ))) ^ k₀) * proj w = 0
      rw [hproj_2pow, zero_mul]
    have hp2 : proj z = proj a * proj b - proj c := by
      dsimp [z]
      rw [map_sub, map_sub, map_mul, map_mul, hproj_2pow, zero_mul, sub_zero]
    rw [hp2, sub_eq_zero] at hp1
    exact hne hp1
  refine ⟨hlt, ?_⟩
  rw [zmodPow_len]
  omega

/-- **Theorem 4c (Concrete `ℤ_{2^64}` Instantiation):**
Zero-range-proof modulus-lifted 64-bit multiplication over `ZMod (2^(64 + ℓ))`:
any invalid 64-bit product preserves `val z < 64` and guard gap `≥ ℓ + 1` for EVERY
un-range-checked wrap witness `q_w`! -/
theorem modulus_lift_mul_soundness_64
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (a b c q_w : ZMod (2 ^ (64 + ℓ)))
    (hne : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 ℓ)) (ZMod (2 ^ 64)) a *
           ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 ℓ)) (ZMod (2 ^ 64)) b ≠
           ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 ℓ)) (ZMod (2 ^ 64)) c) :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : NeZero (64 + ℓ) := ⟨by omega⟩
    let z : ZMod (2 ^ (64 + ℓ)) := a * b - c - (2 : ZMod (2 ^ (64 + ℓ))) ^ 64 * q_w
    FiniteChainRing.val z < 64 ∧
    ℓ + 1 ≤ FiniteChainRing.len (R := ZMod (2 ^ (64 + ℓ))) - FiniteChainRing.val z :=
  modulus_lift_mul_soundness (by omega) hℓ a b c q_w hne

/-- End-to-end soundness corollary: combining Theorem 4c with Theorem 2b (`adaptive_sumcheck_closed_form`)
for an `m`-round adaptive Sumcheck of degree `≤ d` over `ZMod (2^(64 + ℓ))` checking a false
64-bit multiplication with an un-range-checked wrap witness `q_w`. -/
theorem modulus_lift_64_sumcheck_soundness
    {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d)
    {ds : List ℕ} (hm : 1 ≤ ds.length) (hds : ∀ dᵢ ∈ ds, dᵢ ≤ d)
    (hside : ds.length * d ≤ ℓ + 1)
    (a b c q_w : ZMod (2 ^ (64 + ℓ)))
    (hne : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 ℓ)) (ZMod (2 ^ 64)) a *
           ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 ℓ)) (ZMod (2 ^ 64)) b ≠
           ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right 64 ℓ)) (ZMod (2 ^ 64)) c)
    (P : AdaptiveProver (ZMod (2 ^ (64 + ℓ))) ds
      (a * b - c - (2 : ZMod (2 ^ (64 + ℓ))) ^ 64 * q_w)) :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : NeZero (64 + ℓ) := ⟨by omega⟩
    let z : ZMod (2 ^ (64 + ℓ)) := a * b - c - (2 : ZMod (2 ^ (64 + ℓ))) ^ 64 * q_w
    let m : ℕ := ds.length
    let t : ℕ := FiniteChainRing.len (R := ZMod (2 ^ (64 + ℓ))) - FiniteChainRing.val z
    ℓ + 1 ≤ t ∧
    winProb P ≤
      ((1 - 1 / (2 : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (m * d : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (t : ℝ)) ^ ((t : ℝ) / (d : ℝ))) *
      ((2 : ℝ) ^ (-(t : ℝ) / (d : ℝ))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (64 + ℓ) := ⟨by omega⟩
  have hmul := modulus_lift_mul_soundness_64 hℓ a b c q_w hne
  refine ⟨hmul.2, ?_⟩
  have hbound := adaptive_sumcheck_closed_form (R := ZMod (2 ^ (64 + ℓ))) hd hm hds
    (by have := hmul.2; omega)
    (by rw [zmodPow_q]; have := hmul.2; omega) P
  simpa only [zmodPow_q, Nat.cast_ofNat] using hbound

end ModulusLiftedMul

end RingSumcheckHensel
