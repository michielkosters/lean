module

public import RingSumcheckHensel.ChainRing
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace RingSumcheckHensel

/-! ## Knapsack / Branch-Budget Optimization (`maxOverIcc`, `bestGain`) -/

/-- Maximum of `init` and `{f c | 1 ≤ c ≤ d}`, computed by elementary recursion on `d`. -/
def maxOverIcc : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, init, _ => init
  | d + 1, init, f => max (maxOverIcc d init f) (f (d + 1))

lemma le_maxOverIcc_init (d : ℕ) (init : ℝ) (f : ℕ → ℝ) :
    init ≤ maxOverIcc d init f := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans ih (le_max_left _ _)

lemma le_maxOverIcc {d c : ℕ} (hc1 : 1 ≤ c) (hcd : c ≤ d) (init : ℝ) (f : ℕ → ℝ) :
    f c ≤ maxOverIcc d init f := by
  induction d with
  | zero => omega
  | succ d ih =>
      unfold maxOverIcc
      by_cases h : c = d + 1
      · rw [h]; exact le_max_right _ _
      · exact le_trans (ih (by omega)) (le_max_left _ _)

lemma maxOverIcc_le {d : ℕ} {init B : ℝ} {f : ℕ → ℝ}
    (hinit : init ≤ B) (hf : ∀ c, 1 ≤ c → c ≤ d → f c ≤ B) :
    maxOverIcc d init f ≤ B := by
  induction d with
  | zero => exact hinit
  | succ d ih =>
      unfold maxOverIcc
      exact max_le (ih (fun c hc1 hcd => hf c hc1 (by omega))) (hf (d + 1) (by omega) le_rfl)

lemma maxOverIcc_eq_init_or_exists (d : ℕ) (init : ℝ) (f : ℕ → ℝ) :
    maxOverIcc d init f = init ∨ ∃ c, 1 ≤ c ∧ c ≤ d ∧ maxOverIcc d init f = f c := by
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih =>
      unfold maxOverIcc
      rcases max_choice (maxOverIcc d init f) (f (d + 1)) with h | h
      · rw [h]
        rcases ih with h0 | ⟨c, hc1, hcd, hfc⟩
        · exact Or.inl h0
        · exact Or.inr ⟨c, hc1, by omega, hfc⟩
      · exact Or.inr ⟨d + 1, by omega, le_rfl, h⟩

/-- Maximum total gain `∑_{j=1}^s gain(c_j)` over `0 ≤ s ≤ sMax`, `c_j ≥ 1`, `∑ c_j ≤ d`. -/
def bestGain : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | s + 1, d, gain =>
      maxOverIcc d (bestGain s d gain) (fun c => gain c + bestGain s (d - c) gain)

lemma bestGain_nonneg (s d : ℕ) (gain : ℕ → ℝ) : 0 ≤ bestGain s d gain := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact le_trans ih (le_maxOverIcc_init _ _ _)

lemma bestGain_mono_s {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (d : ℕ) (gain : ℕ → ℝ) :
    bestGain s₁ d gain ≤ bestGain s₂ d gain := by
  induction hs with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (le_maxOverIcc_init _ _ _)

lemma bestGain_mono_d (s : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (gain : ℕ → ℝ) :
    bestGain s d₁ gain ≤ bestGain s d₂ gain := by
  induction s generalizing d₁ d₂ with
  | zero => exact le_rfl
  | succ s ih =>
      unfold bestGain
      refine maxOverIcc_le (le_trans (ih hd) (le_maxOverIcc_init _ _ _)) ?_
      intro c hc1 hcd1
      have hsub : d₁ - c ≤ d₂ - c := Nat.sub_le_sub_right hd c
      have hstep : bestGain s (d₁ - c) gain ≤ bestGain s (d₂ - c) gain := ih hsub
      have hmax : gain c + bestGain s (d₂ - c) gain ≤
          maxOverIcc d₂ (bestGain s d₂ gain) (fun c => gain c + bestGain s (d₂ - c) gain) :=
        le_maxOverIcc hc1 (le_trans hcd1 hd) (bestGain s d₂ gain)
          (fun c => gain c + bestGain s (d₂ - c) gain)
      linarith

lemma sum_gain_le_bestGain {α : Type*} [DecidableEq α]
    {s d : ℕ} {S : Finset α} {c : α → ℕ} {gain : ℕ → ℝ}
    (hcard : S.card ≤ s) (hpos : ∀ a ∈ S, 1 ≤ c a) (hsum : ∑ a ∈ S, c a ≤ d) :
    ∑ a ∈ S, gain (c a) ≤ bestGain s d gain := by
  induction s generalizing S d with
  | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
      rw [hS, Finset.sum_empty]
      exact le_rfl
  | succ s ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨a, ha⟩ := hS
        have hcard' : (S.erase a).card ≤ s := by
          rw [Finset.card_erase_of_mem ha]
          omega
        have hpos' : ∀ b ∈ S.erase a, 1 ≤ c b := fun b hb => hpos b (Finset.mem_of_mem_erase hb)
        have hca_pos : 1 ≤ c a := hpos a ha
        have hsum_split : c a + ∑ b ∈ S.erase a, c b = ∑ b ∈ S, c b := Finset.add_sum_erase S c ha
        have hca_le : c a ≤ d := by omega
        have hsum' : ∑ b ∈ S.erase a, c b ≤ d - c a := by omega
        have hgain_split : gain (c a) + ∑ b ∈ S.erase a, gain (c b) = ∑ b ∈ S, gain (c b) :=
          Finset.add_sum_erase S (fun x => gain (c x)) ha
        have hih := ih hcard' hpos' hsum'
        have hmax : gain (c a) + bestGain s (d - c a) gain ≤ bestGain (s + 1) d gain :=
          le_maxOverIcc hca_pos hca_le (bestGain s d gain)
            (fun x => gain x + bestGain s (d - x) gain)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS, Finset.sum_empty]
        exact bestGain_nonneg _ _ _

lemma list_gain_le_bestGain {s d : ℕ} {L : List ℕ} {gain : ℕ → ℝ}
    (hlen : L.length ≤ s) (hpos : ∀ c ∈ L, 1 ≤ c) (hsum : L.sum ≤ d) :
    (L.map gain).sum ≤ bestGain s d gain := by
  induction s generalizing L d with
  | zero =>
      cases L with
      | nil => exact le_rfl
      | cons _ _ => simp at hlen
  | succ s ih =>
      cases L with
      | nil => exact bestGain_nonneg _ _ _
      | cons c L' =>
          simp only [List.length_cons, List.sum_cons, List.map_cons] at hlen hsum ⊢
          have hc1 : 1 ≤ c := hpos c (by simp)
          have hcd : c ≤ d := by omega
          have hpos' : ∀ x ∈ L', 1 ≤ x := fun x hx => hpos x (by simp [hx])
          have hih := ih (d := d - c) (by omega) hpos' (by omega)
          have hmax : gain c + bestGain s (d - c) gain ≤ bestGain (s + 1) d gain :=
            le_maxOverIcc hc1 hcd (bestGain s d gain) (fun x => gain x + bestGain s (d - x) gain)
          linarith

lemma exists_list_eq_bestGain (s d : ℕ) (gain : ℕ → ℝ) :
    ∃ L : List ℕ, L.length ≤ s ∧ (∀ c ∈ L, 1 ≤ c) ∧ L.sum ≤ d ∧
      (L.map gain).sum = bestGain s d gain := by
  induction s generalizing d with
  | zero => exact ⟨[], le_rfl, by simp, Nat.zero_le _, rfl⟩
  | succ s ih =>
      unfold bestGain
      rcases maxOverIcc_eq_init_or_exists d (bestGain s d gain)
          (fun c => gain c + bestGain s (d - c) gain) with h0 | ⟨c, hc1, hcd, hfc⟩
      · obtain ⟨L, hlen, hpos, hsum, heq⟩ := ih d
        exact ⟨L, by omega, hpos, hsum, heq.trans h0.symm⟩
      · obtain ⟨L', hlen', hpos', hsum', heq'⟩ := ih (d - c)
        refine ⟨c :: L', by simp; omega, ?_, by simp; omega, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hc1
          · exact hpos' x hx'
        · simp only [List.map_cons, List.sum_cons]
          rw [heq', ← hfc]

/-- Superadditivity bound: if `gain 0 = 0`, `gain` is non-decreasing on `[0, d]`, and
`gain a + gain b ≤ gain (a + b)` for `a + b ≤ d`, then `bestGain s d gain ≤ gain d`. -/
lemma bestGain_le_of_superadditive {s d : ℕ} {gain : ℕ → ℝ}
    (h0 : gain 0 = 0)
    (hmono : ∀ a b, a ≤ b → b ≤ d → gain a ≤ gain b)
    (hsup : ∀ a b, a + b ≤ d → gain a + gain b ≤ gain (a + b)) :
    bestGain s d gain ≤ gain d := by
  induction s generalizing d with
  | zero =>
      unfold bestGain
      rw [← h0]
      exact hmono 0 d (Nat.zero_le d) le_rfl
  | succ s ih =>
      unfold bestGain
      refine maxOverIcc_le (ih hmono hsup) ?_
      intro c hc1 hcd
      have ih' : bestGain s (d - c) gain ≤ gain (d - c) :=
        ih (fun a b hab hbd => hmono a b hab (by omega))
           (fun a b hab => hsup a b (by omega))
      have hsup' : gain c + gain (d - c) ≤ gain (c + (d - c)) := hsup c (d - c) (by omega)
      rw [Nat.add_sub_of_le hcd] at hsup'
      linarith

/-! ## Exact Hensel-Tree Recursion (`Phi` and `PhiCap`) -/

/-- The exact Hensel-tree recursion `Phi q k d φ` giving the sharp maximum of
`𝔼_{r ∼ Unif(R)} [φ (min k (val (f r)))]` over all primitive `f ∈ R[X]` with `deg (red f) ≤ d`. -/
noncomputable def Phi (q : ℕ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, φ => φ 0
  | k + 1, d, φ =>
      φ 0 + bestGain q d (fun c =>
        if c = 0 then 0
        else Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) / (q : ℝ)

/-- Generalized level-0 capped Hensel-tree recursion `PhiWithCap q sMax k d φ`. -/
noncomputable def PhiWithCap (q sMax : ℕ) : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, φ => φ 0
  | k + 1, d, φ =>
      φ 0 + bestGain sMax d (fun c =>
        if c = 0 then 0
        else Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) / (q : ℝ)

/-- The level-0 capped Hensel-tree recursion `PhiCap q k d φ` (branching `s ≤ min d (q - 1)`
at level 0), governing primitive Sumcheck polynomials with `IsUnit (f(0) + f(1))`. -/
noncomputable def PhiCap (q : ℕ) (k d : ℕ) (φ : ℕ → ℝ) : ℝ :=
  PhiWithCap q (q - 1) k d φ

lemma Phi_zero (q d : ℕ) (φ : ℕ → ℝ) : Phi q 0 d φ = φ 0 := by
  simp [Phi]

lemma Phi_succ (q k d : ℕ) (φ : ℕ → ℝ) :
    Phi q (k + 1) d φ =
      φ 0 + bestGain q d (fun c =>
        if c = 0 then 0
        else Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) / (q : ℝ) := by
  simp [Phi]

lemma Phi_eq_PhiWithCap (q k d : ℕ) (φ : ℕ → ℝ) :
    Phi q k d φ = PhiWithCap q q k d φ := by
  cases k with
  | zero => simp [Phi_zero, PhiWithCap]
  | succ k => simp [Phi_succ, PhiWithCap]

lemma PhiCap_zero (q d : ℕ) (φ : ℕ → ℝ) : PhiCap q 0 d φ = φ 0 := rfl

lemma PhiCap_succ (q k d : ℕ) (φ : ℕ → ℝ) :
    PhiCap q (k + 1) d φ =
      φ 0 + bestGain (q - 1) d (fun c =>
        if c = 0 then 0
        else Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) / (q : ℝ) := rfl

/-- Algebraic rewrite connecting `φ 0 + (∑_{c ∈ L} (F c - φ 0)) / q` to the weighted average
`((q - |L|) / q) * φ 0 + (∑_{c ∈ L} F c) / q`. -/
lemma branch_list_sum_eq {q : ℕ} (hq : (q : ℝ) ≠ 0) (base : ℝ) (F : ℕ → ℝ) (L : List ℕ) :
    base + (L.map (fun c => F c - base)).sum / (q : ℝ) =
      (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * base + (L.map F).sum / (q : ℝ) := by
  have hmap : (L.map (fun c => F c - base)).sum = (L.map F).sum - (L.length : ℝ) * base := by
    induction L with
    | nil => simp
    | cons c L' ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  rw [hmap]
  field_simp [hq]
  ring

lemma Phi_succ_le_of_list {q k d : ℕ} (hq : 0 < q) (φ : ℕ → ℝ) {L : List ℕ}
    (hlen : L.length ≤ q) (hpos : ∀ c ∈ L, 1 ≤ c) (hsum : L.sum ≤ d) :
    (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * φ 0 +
      (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ) ≤
      Phi q (k + 1) d φ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  rw [← branch_list_sum_eq hq0, Phi_succ]
  have hmap_eq : L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) =
      L.map (fun c => if c = 0 then 0 else
        Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) := by
    refine List.map_congr_left fun c hc => ?_
    have hc1 := hpos c hc
    have hc0 : c ≠ 0 := by omega
    simp [hc0]
  rw [hmap_eq]
  have hbg := list_gain_le_bestGain (gain := fun c => if c = 0 then 0 else
    Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) hlen hpos hsum
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hdiv := div_le_div_of_nonneg_right hbg hqnn
  linarith

lemma exists_list_Phi_succ {q k d : ℕ} (hq : 0 < q) (φ : ℕ → ℝ) :
    ∃ L : List ℕ, L.length ≤ q ∧ (∀ c ∈ L, 1 ≤ c) ∧ L.sum ≤ d ∧
      (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * φ 0 +
        (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ) =
      Phi q (k + 1) d φ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_eq_bestGain q d
    (fun c => if c = 0 then 0 else
      Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0)
  refine ⟨L, hlen, hpos, hsum, ?_⟩
  rw [← branch_list_sum_eq hq0, Phi_succ]
  have hmap_eq : L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) =
      L.map (fun c => if c = 0 then 0 else
        Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) := by
    refine List.map_congr_left fun c hc => ?_
    have hc1 := hpos c hc
    have hc0 : c ≠ 0 := by omega
    simp [hc0]
  rw [hmap_eq, heq]

lemma PhiCap_succ_le_of_list {q k d : ℕ} (hq : 0 < q) (φ : ℕ → ℝ) {L : List ℕ}
    (hlen : L.length ≤ q - 1) (hpos : ∀ c ∈ L, 1 ≤ c) (hsum : L.sum ≤ d) :
    (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * φ 0 +
      (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ) ≤
      PhiCap q (k + 1) d φ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  rw [← branch_list_sum_eq hq0, PhiCap_succ]
  have hmap_eq : L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) =
      L.map (fun c => if c = 0 then 0 else
        Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) := by
    refine List.map_congr_left fun c hc => ?_
    have hc1 := hpos c hc
    have hc0 : c ≠ 0 := by omega
    simp [hc0]
  rw [hmap_eq]
  have hbg := list_gain_le_bestGain (gain := fun c => if c = 0 then 0 else
    Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) hlen hpos hsum
  have hdiv := div_le_div_of_nonneg_right hbg (Nat.cast_nonneg q)
  linarith

lemma exists_list_PhiCap_succ {q k d : ℕ} (hq : 0 < q) (φ : ℕ → ℝ) :
    ∃ L : List ℕ, L.length ≤ q - 1 ∧ (∀ c ∈ L, 1 ≤ c) ∧ L.sum ≤ d ∧
      (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * φ 0 +
        (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ) =
      PhiCap q (k + 1) d φ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_eq_bestGain (q - 1) d
    (fun c => if c = 0 then 0 else
      Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0)
  refine ⟨L, hlen, hpos, hsum, ?_⟩
  rw [← branch_list_sum_eq hq0, PhiCap_succ]
  have hmap_eq : L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) =
      L.map (fun c => if c = 0 then 0 else
        Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0) := by
    refine List.map_congr_left fun c hc => ?_
    have hc1 := hpos c hc
    have hc0 : c ≠ 0 := by omega
    simp [hc0]
  rw [hmap_eq, heq]

lemma PhiCap_le_Phi (q k d : ℕ) (φ : ℕ → ℝ) : PhiCap q k d φ ≤ Phi q k d φ := by
  cases k with
  | zero => rw [PhiCap_zero, Phi_zero]
  | succ k =>
      rw [PhiCap_succ, Phi_succ]
      have hbg := bestGain_mono_s (Nat.sub_le q 1) d (fun c =>
        if c = 0 then 0
        else Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0)
      have hdiv := div_le_div_of_nonneg_right hbg (Nat.cast_nonneg q)
      linarith

lemma Phi_mono_d (q k : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (φ : ℕ → ℝ) :
    Phi q k d₁ φ ≤ Phi q k d₂ φ := by
  cases k with
  | zero => rw [Phi_zero, Phi_zero]
  | succ k =>
      rw [Phi_succ, Phi_succ]
      have hbg := bestGain_mono_d q hd (fun c =>
        if c = 0 then 0
        else Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0)
      have hdiv := div_le_div_of_nonneg_right hbg (Nat.cast_nonneg q)
      linarith

lemma PhiCap_mono_d (q k : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (φ : ℕ → ℝ) :
    PhiCap q k d₁ φ ≤ PhiCap q k d₂ φ := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
      rw [PhiCap_succ, PhiCap_succ]
      have hbg := bestGain_mono_d (q - 1) hd (fun c =>
        if c = 0 then 0
        else Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))) - φ 0)
      have hdiv := div_le_div_of_nonneg_right hbg (Nat.cast_nonneg q)
      linarith

lemma Phi_mono_phi {q : ℕ} (hq : 0 < q) (k d : ℕ) {φ ψ : ℕ → ℝ}
    (h : ∀ t ≤ k, φ t ≤ ψ t) : Phi q k d φ ≤ Phi q k d ψ := by
  induction k using Nat.strong_induction_on generalizing d φ ψ with
  | _ k ih =>
      cases k with
      | zero => rw [Phi_zero, Phi_zero]; exact h 0 le_rfl
      | succ k =>
          obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_Phi_succ (k := k) (d := d) hq φ
          rw [← heq]
          refine le_trans ?_ (Phi_succ_le_of_list hq ψ hlen hpos hsum)
          have hq_nonneg : (0 : ℝ) ≤ ((q : ℝ) - (L.length : ℝ)) / (q : ℝ) := by
            have h1 : (L.length : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 hlen
            exact div_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg q)
          have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
          have hsum_le :
              (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))))).sum ≤
              (L.map (fun c => Phi q (k + 1 - c) c (fun t => ψ (min (k + 1) (c + t))))).sum := by
            clear hlen hsum heq hq_nonneg
            induction L with
            | nil => exact le_rfl
            | cons c L' ihL =>
                simp only [List.map_cons, List.sum_cons]
                have hc1 : 1 ≤ c := hpos c (by simp)
                have hlt : k + 1 - c < k + 1 := by omega
                have hbranch := ih (k + 1 - c) hlt c
                  (fun t _ => h (min (k + 1) (c + t)) (min_le_left _ _))
                exact add_le_add hbranch (ihL (fun x hx => hpos x (by simp [hx])))
          exact add_le_add (mul_le_mul_of_nonneg_left (h 0 (Nat.zero_le _)) hq_nonneg)
            (div_le_div_of_nonneg_right hsum_le (le_of_lt hqpos))

lemma PhiCap_mono_phi {q : ℕ} (hq : 0 < q) (k d : ℕ) {φ ψ : ℕ → ℝ}
    (h : ∀ t ≤ k, φ t ≤ ψ t) : PhiCap q k d φ ≤ PhiCap q k d ψ := by
  cases k with
  | zero => exact h 0 le_rfl
  | succ k =>
      obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_PhiCap_succ (k := k) (d := d) hq φ
      rw [← heq]
      refine le_trans ?_ (PhiCap_succ_le_of_list hq ψ hlen hpos hsum)
      have hq_nonneg : (0 : ℝ) ≤ ((q : ℝ) - (L.length : ℝ)) / (q : ℝ) := by
        have h1 : (L.length : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 (le_trans hlen (Nat.sub_le q 1))
        exact div_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg q)
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
      have hsum_le :
          (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t))))).sum ≤
          (L.map (fun c => Phi q (k + 1 - c) c (fun t => ψ (min (k + 1) (c + t))))).sum := by
        clear hlen hsum heq hq_nonneg
        induction L with
        | nil => exact le_rfl
        | cons c L' ihL =>
            simp only [List.map_cons, List.sum_cons]
            have hbranch := Phi_mono_phi hq (k + 1 - c) c
              (fun t _ => h (min (k + 1) (c + t)) (min_le_left _ _))
            exact add_le_add hbranch (ihL (fun x hx => hpos x (by simp [hx])))
      exact add_le_add (mul_le_mul_of_nonneg_left (h 0 (Nat.zero_le _)) hq_nonneg)
        (div_le_div_of_nonneg_right hsum_le (le_of_lt hqpos))

lemma Phi_congr {q : ℕ} (hq : 0 < q) (k d : ℕ) {φ ψ : ℕ → ℝ}
    (h : ∀ t ≤ k, φ t = ψ t) : Phi q k d φ = Phi q k d ψ :=
  le_antisymm (Phi_mono_phi hq k d (fun t ht => le_of_eq (h t ht)))
              (Phi_mono_phi hq k d (fun t ht => le_of_eq (h t ht).symm))

lemma Phi_const {q : ℕ} (hq : 0 < q) (k d : ℕ) (C : ℝ) :
    Phi q k d (fun _ => C) = C := by
  induction k using Nat.strong_induction_on generalizing d with
  | _ k ih =>
      cases k with
      | zero => rw [Phi_zero]
      | succ k =>
          apply le_antisymm
          · obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_Phi_succ (k := k) (d := d) hq (fun _ => C)
            rw [← heq]
            have hmap : (L.map (fun c => Phi q (k + 1 - c) c (fun _ => C))).sum = (L.length : ℝ) * C := by
              clear hlen hsum heq
              induction L with
              | nil => simp
              | cons c L' ihL =>
                  have hc1 : 1 ≤ c := hpos c (by simp)
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                  rw [ih (k + 1 - c) (by omega) c, ihL (fun x hx => hpos x (by simp [hx]))]
                  ring
            rw [hmap]
            have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
            have hcalc : (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * C +
                (L.length : ℝ) * C / (q : ℝ) = C := by
              field_simp [hq0]; ring
            linarith
          · rw [Phi_succ]
            have := bestGain_nonneg q d (fun c => if c = 0 then 0 else
              Phi q (k + 1 - c) c (fun _ => C) - C)
            linarith [div_nonneg this (Nat.cast_nonneg q)]

lemma Phi_le_top {q : ℕ} (hq : 0 < q) (k d : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    Phi q k d φ ≤ φ k := by
  calc
    Phi q k d φ ≤ Phi q k d (fun _ => φ k) := Phi_mono_phi hq k d (fun t ht => hmono ht)
    _ = φ k := Phi_const hq k d (φ k)

lemma le_Phi_zero {q : ℕ} (hq : 0 < q) (k d : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    φ 0 ≤ Phi q k d φ := by
  calc
    φ 0 = Phi q k d (fun _ => φ 0) := (Phi_const hq k d (φ 0)).symm
    _ ≤ Phi q k d φ := Phi_mono_phi hq k d (fun t _ => hmono (Nat.zero_le t))

lemma Phi_scale {q : ℕ} (hq : 0 < q) (k d : ℕ) {a : ℝ} (ha : 0 ≤ a) (φ : ℕ → ℝ) :
    Phi q k d (fun t => a * φ t) = a * Phi q k d φ := by
  induction k using Nat.strong_induction_on generalizing d φ with
  | _ k ih =>
      cases k with
      | zero => rw [Phi_zero, Phi_zero]
      | succ k =>
          apply le_antisymm
          · obtain ⟨L, hlen, hpos, hsum, heq⟩ :=
              exists_list_Phi_succ (k := k) (d := d) hq (fun t => a * φ t)
            rw [← heq]
            have hmap : (L.map (fun c => Phi q (k + 1 - c) c
                (fun t => a * φ (min (k + 1) (c + t))))).sum =
                a * (L.map (fun c => Phi q (k + 1 - c) c
                  (fun t => φ (min (k + 1) (c + t))))).sum := by
              clear hlen hsum heq
              induction L with
              | nil => simp
              | cons c L' ihL =>
                  have hc1 : 1 ≤ c := hpos c (by simp)
                  simp only [List.map_cons, List.sum_cons]
                  rw [ih (k + 1 - c) (by omega) c (fun t => φ (min (k + 1) (c + t))),
                      ihL (fun x hx => hpos x (by simp [hx])), mul_add]
            rw [hmap]
            have hle := Phi_succ_le_of_list (k := k) (d := d) hq φ hlen hpos hsum
            have hlin : (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * (a * φ 0) +
                a * (L.map (fun c => Phi q (k + 1 - c) c
                  (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ) =
                a * ((((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * φ 0 +
                  (L.map (fun c => Phi q (k + 1 - c) c
                    (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ)) := by ring
            rw [hlin]
            exact mul_le_mul_of_nonneg_left hle ha
          · obtain ⟨L, hlen, hpos, hsum, heq⟩ :=
              exists_list_Phi_succ (k := k) (d := d) hq φ
            rw [← heq]
            have hle := Phi_succ_le_of_list (k := k) (d := d) hq (fun t => a * φ t) hlen hpos hsum
            have hmap : (L.map (fun c => Phi q (k + 1 - c) c
                (fun t => a * φ (min (k + 1) (c + t))))).sum =
                a * (L.map (fun c => Phi q (k + 1 - c) c
                  (fun t => φ (min (k + 1) (c + t))))).sum := by
              clear hlen hsum heq hle
              induction L with
              | nil => simp
              | cons c L' ihL =>
                  have hc1 : 1 ≤ c := hpos c (by simp)
                  simp only [List.map_cons, List.sum_cons]
                  rw [ih (k + 1 - c) (by omega) c (fun t => φ (min (k + 1) (c + t))),
                      ihL (fun x hx => hpos x (by simp [hx])), mul_add]
            rw [hmap] at hle
            have hlin : (((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * (a * φ 0) +
                a * (L.map (fun c => Phi q (k + 1 - c) c
                  (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ) =
                a * ((((q : ℝ) - (L.length : ℝ)) / (q : ℝ)) * φ 0 +
                  (L.map (fun c => Phi q (k + 1 - c) c
                    (fun t => φ (min (k + 1) (c + t))))).sum / (q : ℝ)) := by ring
            linarith

/-- Depth-shift monotonicity of `Phi`: shifting the payoff up by `δ` while decreasing depth
by `δ` never decreases `Phi`. Crucial for monotonicity of `W_uncap` and `W_cap` in `v`. -/
lemma Phi_depth_shift_le {q : ℕ} (hq : 0 < q) (k δ d : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    Phi q (k + δ) d φ ≤ Phi q k d (fun t => φ (t + δ)) := by
  induction k using Nat.strong_induction_on generalizing d φ with
  | _ k ih =>
      cases k with
      | zero =>
          rw [zero_add, Phi_zero, zero_add]
          exact Phi_le_top hq δ d hmono
      | succ k =>
          have hkd : k + 1 + δ = (k + δ) + 1 := by omega
          rw [hkd]
          obtain ⟨L, hlen, hpos, hsum, heq⟩ :=
            exists_list_Phi_succ (k := k + δ) (d := d) hq φ
          rw [← heq]
          refine le_trans ?_
            (Phi_succ_le_of_list (k := k) (d := d) hq (fun t => φ (t + δ)) hlen hpos hsum)
          have hq_nonneg : (0 : ℝ) ≤ ((q : ℝ) - (L.length : ℝ)) / (q : ℝ) :=
            div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hlen)) (Nat.cast_nonneg q)
          have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
          have hbase : φ 0 ≤ φ (0 + δ) := hmono (Nat.zero_le _)
          have hsum_le :
              (L.map (fun c => Phi q (k + δ + 1 - c) c (fun t => φ (min (k + δ + 1) (c + t))))).sum ≤
              (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t) + δ)))).sum := by
            clear hlen hsum heq hq_nonneg
            induction L with
            | nil => exact le_rfl
            | cons c L' ihL =>
                simp only [List.map_cons, List.sum_cons]
                have hc1 : 1 ≤ c := hpos c (by simp)
                have hbranch :
                    Phi q (k + δ + 1 - c) c (fun t => φ (min (k + δ + 1) (c + t))) ≤
                    Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t) + δ)) := by
                  by_cases hck : k + 1 ≤ c
                  · have h0 : k + 1 - c = 0 := by omega
                    rw [h0, Phi_zero]
                    have hmin_eq : min (k + 1) (c + 0) + δ = k + δ + 1 := by omega
                    rw [hmin_eq]
                    calc
                      Phi q (k + δ + 1 - c) c (fun t => φ (min (k + δ + 1) (c + t)))
                          ≤ φ (min (k + δ + 1) (c + (k + δ + 1 - c))) :=
                            Phi_le_top hq _ _ (fun a b hab => hmono (by omega))
                      _ ≤ φ (k + δ + 1) := hmono (min_le_left _ _)
                  · have hsub : k + δ + 1 - c = (k + 1 - c) + δ := by omega
                    rw [hsub]
                    have hlt : k + 1 - c < k + 1 := by omega
                    have hstep := ih (k + 1 - c) hlt c
                      (φ := fun t => φ (min (k + δ + 1) (c + t)))
                      (fun a b hab => hmono (by omega))
                    refine le_trans hstep ?_
                    refine Phi_mono_phi hq (k + 1 - c) c fun t _ => ?_
                    exact hmono (by omega)
                exact add_le_add hbranch (ihL (fun x hx => hpos x (by simp [hx])))
          exact add_le_add (mul_le_mul_of_nonneg_left hbase hq_nonneg)
            (div_le_div_of_nonneg_right hsum_le (le_of_lt hqpos))

lemma PhiCap_depth_shift_le {q : ℕ} (hq : 0 < q) (k δ d : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    PhiCap q (k + δ) d φ ≤ PhiCap q k d (fun t => φ (t + δ)) := by
  cases k with
  | zero =>
      rw [zero_add, PhiCap_zero, zero_add]
      exact le_trans (PhiCap_le_Phi q δ d φ) (Phi_le_top hq δ d hmono)
  | succ k =>
      have hkd : k + 1 + δ = (k + δ) + 1 := by omega
      rw [hkd]
      obtain ⟨L, hlen, hpos, hsum, heq⟩ :=
        exists_list_PhiCap_succ (k := k + δ) (d := d) hq φ
      rw [← heq]
      refine le_trans ?_
        (PhiCap_succ_le_of_list (k := k) (d := d) hq (fun t => φ (t + δ)) hlen hpos hsum)
      have hq_nonneg : (0 : ℝ) ≤ ((q : ℝ) - (L.length : ℝ)) / (q : ℝ) :=
        div_nonneg (sub_nonneg.2 (Nat.cast_le.2 (le_trans hlen (Nat.sub_le q 1)))) (Nat.cast_nonneg q)
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
      have hbase : φ 0 ≤ φ (0 + δ) := hmono (Nat.zero_le _)
      have hsum_le :
          (L.map (fun c => Phi q (k + δ + 1 - c) c (fun t => φ (min (k + δ + 1) (c + t))))).sum ≤
          (L.map (fun c => Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t) + δ)))).sum := by
        clear hlen hsum heq hq_nonneg
        induction L with
        | nil => exact le_rfl
        | cons c L' ihL =>
            simp only [List.map_cons, List.sum_cons]
            have hc1 : 1 ≤ c := hpos c (by simp)
            have hbranch :
                Phi q (k + δ + 1 - c) c (fun t => φ (min (k + δ + 1) (c + t))) ≤
                Phi q (k + 1 - c) c (fun t => φ (min (k + 1) (c + t) + δ)) := by
              by_cases hck : k + 1 ≤ c
              · have h0 : k + 1 - c = 0 := by omega
                rw [h0, Phi_zero]
                have hmin_eq : min (k + 1) (c + 0) + δ = k + δ + 1 := by omega
                rw [hmin_eq]
                calc
                  Phi q (k + δ + 1 - c) c (fun t => φ (min (k + δ + 1) (c + t)))
                      ≤ φ (min (k + δ + 1) (c + (k + δ + 1 - c))) :=
                        Phi_le_top hq _ _ (fun a b hab => hmono (by omega))
                  _ ≤ φ (k + δ + 1) := hmono (min_le_left _ _)
              · have hsub : k + δ + 1 - c = (k + 1 - c) + δ := by omega
                rw [hsub]
                refine le_trans (Phi_depth_shift_le hq (k + 1 - c) δ c
                  (fun a b hab => hmono (by omega))) ?_
                exact Phi_mono_phi hq (k + 1 - c) c fun t _ => hmono (by omega)
            exact add_le_add hbranch (ihL (fun x hx => hpos x (by simp [hx])))
      exact add_le_add (mul_le_mul_of_nonneg_left hbase hq_nonneg)
        (div_le_div_of_nonneg_right hsum_le (le_of_lt hqpos))

lemma bestGain_deg_one {s : ℕ} (hs : 1 ≤ s) (gain : ℕ → ℝ) :
    bestGain s 1 gain = max 0 (gain 1) := by
  induction s with
  | zero => omega
  | succ s ih =>
      unfold bestGain maxOverIcc
      simp only [Nat.sub_self]
      have h0 : bestGain s 0 gain = 0 := by
        clear ih hs
        induction s with
        | zero => rfl
        | succ s ihs =>
            unfold bestGain maxOverIcc
            exact ihs
      rw [h0, add_zero]
      by_cases hs0 : s = 0
      · subst hs0; rfl
      · rw [ih (by omega)]
        exact max_eq_left (le_max_right 0 (gain 1))

lemma Phi_deg_one_eq_PhiCap {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (φ : ℕ → ℝ) :
    Phi q k 1 φ = PhiCap q k 1 φ := by
  cases k with
  | zero => rw [Phi_zero, PhiCap_zero]
  | succ k =>
      rw [Phi_succ, PhiCap_succ]
      rw [bestGain_deg_one (by omega : 1 ≤ q), bestGain_deg_one (by omega : 1 ≤ q - 1)]

lemma Phi_deg_one_succ {q : ℕ} (hq : 0 < q) (k : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    Phi q (k + 1) 1 φ =
      (((q : ℝ) - 1) / (q : ℝ)) * φ 0 +
      (1 / (q : ℝ)) * Phi q k 1 (fun t => φ (t + 1)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  rw [Phi_succ, bestGain_deg_one (by omega : 1 ≤ q)]
  simp only [Nat.add_sub_cancel, one_ne_zero, ↓reduceIte]
  have hcongr : Phi q k 1 (fun t => φ (min (k + 1) (1 + t))) =
      Phi q k 1 (fun t => φ (t + 1)) := by
    refine Phi_congr hq k 1 fun t ht => ?_
    congr 1; omega
  rw [hcongr]
  have hge : φ 0 ≤ Phi q k 1 (fun t => φ (t + 1)) := by
    calc
      φ 0 ≤ φ (0 + 1) := hmono (Nat.zero_le 1)
      _ ≤ Phi q k 1 (fun t => φ (t + 1)) :=
          le_Phi_zero hq k 1 (φ := fun t => φ (t + 1)) (fun a b hab => hmono (by omega))
  rw [max_eq_right (sub_nonneg.2 hge)]
  field_simp [hq0]
  ring

/-! ## Theorem 1a & 1c (Upper Bounds): `hensel_expectation_le_Phi` & `hensel_expectation_le_PhiCap` -/

section Theorem1

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]

open FiniteChainRing

/-- Helper: sum of root multiplicities of a nonzero polynomial over the field `F` is at most
its degree. -/
lemma sum_rootMultiplicity_le_natDegree {p : (F (R := R))[X]} (hp : p ≠ 0) :
    ∑ α ∈ Finset.univ.filter (fun α : F (R := R) => p.IsRoot α), p.rootMultiplicity α ≤
      p.natDegree := by
  have hcard_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  refine le_trans ?_ hcard_le
  have hcount : ∀ α : F (R := R), p.rootMultiplicity α = p.roots.count α :=
    fun α => (Polynomial.count_roots p).symm
  simp_rw [hcount]
  have hsub : Finset.univ.filter (fun α : F (R := R) => p.IsRoot α) ⊆ p.roots.toFinset := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hα.2
  calc
    ∑ α ∈ Finset.univ.filter (fun α : F (R := R) => p.IsRoot α), p.roots.count α
        ≤ ∑ α ∈ p.roots.toFinset, p.roots.count α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = p.roots.card := Multiset.toFinset_sum_count_eq p.roots

/-- Unified upper bound with an explicit cap `sMax` on the number of distinct roots of `redPoly f`
in `F`. Setting `sMax = q R` gives Theorem 1a (`Phi`); setting `sMax = q R - 1` gives Theorem 1c
(`PhiCap`). -/
lemma hensel_expectation_le_PhiWithCap
    {k d sMax : ℕ} (hk : k ≤ len (R := R))
    {f : R[X]} (hf : IsPrimitive f) (hdeg : (redPoly f).natDegree ≤ d)
    (hroots : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card ≤ sMax)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) ≤
      PhiWithCap (q R) sMax k d φ := by
  induction k using Nat.strong_induction_on generalizing d sMax f φ with
  | _ k ih =>
      cases k with
      | zero =>
          simp only [Nat.zero_min, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PhiWithCap]
          have hR0 : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (card_R_pos (R := R)))
          rw [mul_div_cancel_left₀ _ hR0]
      | succ k' =>
          have hqpos : 0 < q R := q_pos (R := R)
          have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
          have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
          let S : Finset (F (R := R)) := Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)
          let T : Finset (F (R := R)) := Finset.univ.filter (fun α : F (R := R) => ¬ (redPoly f).IsRoot α)
          rw [avg_eq_sum_fibers]
          have hsplit : ∑ α : F (R := R),
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = α), φ (min (k' + 1) (val (f.eval r)))) /
                (Fintype.card R : ℝ) =
              (∑ α ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                  φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ)) +
              (∑ α ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                  φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ)) := by
            have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (F (R := R)))
              (fun α : F (R := R) => (redPoly f).IsRoot α)
              (fun α => (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ))).symm
            exact h1.trans (add_comm _ _)
          rw [hsplit]
          have hT_eq : ∀ α ∈ T,
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) =
              φ 0 / (q R : ℝ) := by
            intro α hα
            have hnotroot : (redPoly f).eval α ≠ 0 := (Finset.mem_filter.1 hα).2
            have hval0 : ∀ r ∈ Finset.univ.filter (fun r : R => red r = α),
                min (k' + 1) (val (f.eval r)) = 0 := by
              intro r hr
              have hred_r : red r = α := (Finset.mem_filter.1 hr).2
              have hred_fr : red (f.eval r) ≠ 0 := by
                have hev : red (f.eval r) = (redPoly f).eval (red r) :=
                  (Polynomial.eval_map_apply red r).symm
                rw [hev, hred_r]
                exact hnotroot
              rw [val_eq_zero_iff_red_ne_zero.2 hred_fr, Nat.min_eq_right (Nat.zero_le _)]
            have hcard := card_fiber_mul_q (R := R) α
            have hfib_ne : ((Finset.univ.filter (fun r : R => red r = α)).card : ℝ) ≠ 0 := by
              intro hz
              rw [hz, mul_zero] at hcard
              linarith
            calc
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                  φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ)
                  = (∑ _r ∈ Finset.univ.filter (fun r : R => red r = α), φ 0) /
                    (Fintype.card R : ℝ) := by
                      congr 1; exact Finset.sum_congr rfl (fun r hr => by rw [hval0 r hr])
              _ = ((Finset.univ.filter (fun r : R => red r = α)).card : ℝ) * φ 0 /
                  (Fintype.card R : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = φ 0 / (q R : ℝ) := by
                    rw [← hcard]
                    field_simp [hq0, hfib_ne]
          have hS_step : ∀ α ∈ S,
              ∃ c : ℕ, 1 ≤ c ∧ c ≤ k' + 1 ∧ c ≤ (redPoly f).rootMultiplicity α ∧
                (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                  φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) ≤
                Phi (q R) (k' + 1 - c) c (fun t => φ (min (k' + 1) (c + t))) / (q R : ℝ) := by
            intro α hα
            have hroot : (redPoly f).IsRoot α := (Finset.mem_filter.1 hα).2
            obtain ⟨a, ha⟩ := red_surjective (R := R) α
            obtain ⟨c, hc1, hck, hcm, hcase⟩ :=
              hensel_hasse_factorization hf (Nat.succ_pos k') hk hroot ha
            refine ⟨c, hc1, hck, hcm, ?_⟩
            rw [avg_fiber_eq_shift_avg ha]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
            rcases hcase with ⟨rfl, hge⟩ | ⟨hclt, G, hG_prim, hG_deg, hG_eval⟩
            · rw [Nat.sub_self, Phi_zero]
              have hconst : ∀ y : R,
                  φ (min (k' + 1) (val (f.eval (a + (π (R := R)) * y)))) =
                  φ (min (k' + 1) (k' + 1 + 0)) := by
                intro y
                have := hge y
                congr 1; omega
              simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
            · have hrew : ∀ y : R,
                  min (k' + 1) (val (f.eval (a + (π (R := R)) * y))) =
                  min (k' + 1) (c + min (k' + 1 - c) (val (G.eval y))) := by
                intro y
                rw [hG_eval y, val_pow_π_mul]
                omega
              simp_rw [hrew]
              have hG_roots : (Finset.univ.filter (fun β : F (R := R) => (redPoly G).IsRoot β)).card ≤ q R :=
                Finset.card_le_univ _
              have hih := ih (k' + 1 - c) (by omega) (by omega) hG_prim hG_deg hG_roots
                (φ := fun t => φ (min (k' + 1) (c + t)))
                (fun x y hxy => hmono (by omega))
              rwa [← Phi_eq_PhiWithCap] at hih
          let cFun : F (R := R) → ℕ := fun α =>
            if hα : α ∈ S then Classical.choose (hS_step α hα) else 1
          have hc_spec : ∀ α (hα : α ∈ S),
              1 ≤ cFun α ∧ cFun α ≤ k' + 1 ∧ cFun α ≤ (redPoly f).rootMultiplicity α ∧
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) ≤
              Phi (q R) (k' + 1 - cFun α) (cFun α)
                (fun t => φ (min (k' + 1) (cFun α + t))) / (q R : ℝ) := by
            intro α hα
            simp only [cFun, hα, ↓reduceDIte]
            exact Classical.choose_spec (hS_step α hα)
          have hT_sum : (∑ α ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
              φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ)) =
              (T.card : ℝ) * (φ 0 / (q R : ℝ)) := by
            rw [Finset.sum_congr rfl hT_eq, Finset.sum_const, nsmul_eq_mul]
          have hST_card : S.card + T.card = q R := by
            have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (F (R := R)))
              (fun α => (redPoly f).IsRoot α) (fun _ => (1 : ℕ))
            simpa [S, T, q] using h1
          have hS_sum_le :
              (∑ α ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ)) ≤
              (∑ α ∈ S, Phi (q R) (k' + 1 - cFun α) (cFun α)
                (fun t => φ (min (k' + 1) (cFun α + t)))) / (q R : ℝ) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_le_sum fun α hα => ?_
            rw [← div_eq_mul_inv]
            exact (hc_spec α hα).2.2.2
          have hsum_c : ∑ α ∈ S, cFun α ≤ d := by
            calc
              ∑ α ∈ S, cFun α ≤ ∑ α ∈ S, (redPoly f).rootMultiplicity α :=
                Finset.sum_le_sum fun α hα => (hc_spec α hα).2.2.1
              _ ≤ (redPoly f).natDegree := sum_rootMultiplicity_le_natDegree hf
              _ ≤ d := hdeg
          have hgain_le := sum_gain_le_bestGain (S := S) (c := cFun) (s := sMax) (d := d)
            (gain := fun c => if c = 0 then 0 else
              Phi (q R) (k' + 1 - c) c (fun t => φ (min (k' + 1) (c + t))) - φ 0)
            hroots (fun α hα => (hc_spec α hα).1) hsum_c
          have hgain_rew :
              ∑ α ∈ S, (if cFun α = 0 then 0 else
                Phi (q R) (k' + 1 - cFun α) (cFun α)
                  (fun t => φ (min (k' + 1) (cFun α + t))) - φ 0) =
              (∑ α ∈ S, Phi (q R) (k' + 1 - cFun α) (cFun α)
                (fun t => φ (min (k' + 1) (cFun α + t)))) - (S.card : ℝ) * φ 0 := by
            have h1 : ∀ α ∈ S, (if cFun α = 0 then 0 else
                Phi (q R) (k' + 1 - cFun α) (cFun α)
                  (fun t => φ (min (k' + 1) (cFun α + t))) - φ 0) =
                Phi (q R) (k' + 1 - cFun α) (cFun α)
                  (fun t => φ (min (k' + 1) (cFun α + t))) - φ 0 := by
              intro α hα
              have hc1 := (hc_spec α hα).1
              have hc0 : cFun α ≠ 0 := by omega
              simp [hc0]
            rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hgain_rew] at hgain_le
          have hT_card_cast : (T.card : ℝ) = (q R : ℝ) - (S.card : ℝ) := by
            have : (S.card : ℝ) + (T.card : ℝ) = (q R : ℝ) := by exact_mod_cast hST_card
            linarith
          rw [hT_sum, hT_card_cast]
          change ((q R : ℝ) - (S.card : ℝ)) * (φ 0 / (q R : ℝ)) + _ ≤
            φ 0 + bestGain sMax d (fun c => if c = 0 then 0 else
              Phi (q R) (k' + 1 - c) c (fun t => φ (min (k' + 1) (c + t))) - φ 0) / (q R : ℝ)
          have hdiv_le := div_le_div_of_nonneg_right hgain_le (Nat.cast_nonneg (q R))
          have halg : ((q R : ℝ) - (S.card : ℝ)) * (φ 0 / (q R : ℝ)) +
              (∑ α ∈ S, Phi (q R) (k' + 1 - cFun α) (cFun α)
                (fun t => φ (min (k' + 1) (cFun α + t)))) / (q R : ℝ) =
              φ 0 + ((∑ α ∈ S, Phi (q R) (k' + 1 - cFun α) (cFun α)
                (fun t => φ (min (k' + 1) (cFun α + t)))) - (S.card : ℝ) * φ 0) / (q R : ℝ) := by
            field_simp [hq0]; ring
          linarith

/-- **Theorem 1a (Monotone-Payoff Hensel–Hasse Upper Bound):**
For ANY finite chain ring `R`, `k ≤ len R`, primitive `f ∈ R[X]` with `deg (red f) ≤ d`,
and monotone non-decreasing payoff `φ : ℕ → ℝ`:
`𝔼_{r ∼ Unif(R)} [φ (min k (val (f r)))] ≤ Phi (q R) k d φ`. -/
theorem hensel_expectation_le_Phi
    {k d : ℕ} (hk : k ≤ len (R := R))
    {f : R[X]} (hf : IsPrimitive f) (hdeg : (redPoly f).natDegree ≤ d)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) ≤ Phi (q R) k d φ := by
  rw [Phi_eq_PhiWithCap]
  exact hensel_expectation_le_PhiWithCap (sMax := q R) hk hf hdeg (Finset.card_le_univ _) hmono

/-- **Theorem 1c — Upper Bound (Level-0 Sumcheck Capped Variant):**
If `f ∈ R[X]` is primitive with `deg (red f) ≤ d` and `IsUnit (f.eval 0 + f.eval 1)`,
then at least one of `0, 1 ∈ F` is NOT a root of `redPoly f`, so level-0 branching is capped
at `q - 1` and `𝔼_{r ∼ Unif(R)} [φ (min k (val (f r)))] ≤ PhiCap (q R) k d φ`. -/
theorem hensel_expectation_le_PhiCap
    {k d : ℕ} (hk : k ≤ len (R := R))
    {f : R[X]} (hf : IsPrimitive f) (hdeg : (redPoly f).natDegree ≤ d)
    (hunit : IsUnit (f.eval 0 + f.eval 1))
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) ≤ PhiCap (q R) k d φ := by
  have hred_ne : red (f.eval 0 + f.eval 1) ≠ 0 := isUnit_iff_red_ne_zero.1 hunit
  have hnot_both : ¬ ((redPoly f).IsRoot 0 ∧ (redPoly f).IsRoot 1) := by
    rintro ⟨h0, h1⟩
    apply hred_ne
    rw [map_add]
    have he0 : red (f.eval 0) = (redPoly f).eval 0 := by simp [redPoly]
    have he1 : red (f.eval 1) = (redPoly f).eval 1 := by simp [redPoly]
    rw [he0, he1, h0, h1, add_zero]
  have hroots : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card ≤ q R - 1 := by
    have hlt : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card < q R := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_univ_iff]
      intro hall
      apply hnot_both
      constructor
      · have hmem : (0 : F (R := R)) ∈ Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α) := by
          rw [hall]; exact Finset.mem_univ _
        exact (Finset.mem_filter.1 hmem).2
      · have hmem : (1 : F (R := R)) ∈ Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α) := by
          rw [hall]; exact Finset.mem_univ _
        exact (Finset.mem_filter.1 hmem).2
    omega
  exact hensel_expectation_le_PhiWithCap (sMax := q R - 1) hk hf hdeg hroots hmono

/-! ## Theorem 1b & 1c (Exact Matching Lower Bounds via `henselLift`) -/

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ j : Fin L.length, f L[j] := by
  induction L with
  | nil => simp
  | cons a L' ih =>
      simp only [List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.length_cons]
      rw [ih]
      rfl

omit [Fintype R] [DecidableEq R] [FiniteChainRing R] in
private lemma natDegree_C_mul_of_isUnit {u : R} (hu : IsUnit u) (p : R[X]) :
    (Polynomial.C u * p).natDegree = p.natDegree := by
  obtain ⟨w, hw⟩ := hu
  apply le_antisymm
  · exact Polynomial.natDegree_C_mul_le u p
  · have hinv : p = Polynomial.C ((w⁻¹ : Rˣ) : R) * (Polynomial.C u * p) := by
      rw [← mul_assoc, ← map_mul, ← hw, Units.inv_mul, map_one, one_mul]
    conv_lhs => rw [hinv]
    exact Polynomial.natDegree_C_mul_le _ _

omit [Fintype R] [DecidableEq R] [FiniteChainRing R] in
private lemma prod_monic_and_natDegree {s : ℕ} (h : Fin s → R[X]) (c : Fin s → ℕ)
    (hmon : ∀ j, (h j).Monic) (hdeg : ∀ j, (h j).natDegree = c j) :
    (∏ j : Fin s, h j).Monic ∧ (∏ j : Fin s, h j).natDegree = ∑ j : Fin s, c j := by
  have h1 : ∀ (S : Finset (Fin s)),
      (∏ j ∈ S, h j).Monic ∧ (∏ j ∈ S, h j).natDegree = ∑ j ∈ S, c j := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simp [Polynomial.monic_one]
    · intro j S' hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      refine ⟨(hmon j).mul ih.1, ?_⟩
      rw [(hmon j).natDegree_mul ih.1, hdeg j, ih.2]
  exact h1 Finset.univ

/-- Core matching-polynomial builder: given a nonempty list `L` (`1 ≤ s = L.length ≤ q R`,
`∀ c ∈ L, 1 ≤ c`, `L.sum ≤ d`), distinct residue points `α : Fin s → F`, lifts `a : Fin s → R`,
and monic sub-polynomials `g_j` of degree `c_j` achieving `Phi (q R) (k' + 1 - c_j) c_j ...`,
the monic polynomial `f = (X - a 0)^δ * ∏ j, henselLift (a j) c_j g_j` has exact degree `d`,
reduces to `(X - α 0)^δ * ∏ j, (X - α j)^c_j`, and has expectation at least the list score. -/
private lemma build_monic_from_list
    {k' d : ℕ} (hk : k' + 1 ≤ len (R := R)) {φ : ℕ → ℝ} (hmono : Monotone φ)
    {L : List ℕ} (hL_ne : L ≠ []) (hsum : L.sum ≤ d)
    (α : Fin L.length → F (R := R)) (hα_inj : Function.Injective α)
    (a : Fin L.length → R) (ha : ∀ j, red (a j) = α j)
    (g : Fin L.length → R[X])
    (hg_mon : ∀ j, (g j).Monic)
    (hg_deg : ∀ j, (g j).natDegree = L[j])
    (hg_avg : ∀ j,
      (∑ y : R, φ (min (k' + 1) (L[j] + min (k' + 1 - L[j]) (val ((g j).eval y))))) /
        (Fintype.card R : ℝ) =
      Phi (q R) (k' + 1 - L[j]) L[j] (fun t => φ (min (k' + 1) (L[j] + t)))) :
    let j0 : Fin L.length := ⟨0, List.length_pos_of_ne_nil hL_ne⟩
    let δ : ℕ := d - L.sum
    let f : R[X] := (Polynomial.X - Polynomial.C (a j0)) ^ δ *
      ∏ j : Fin L.length, henselLift (a j) L[j] (g j)
    f.Monic ∧ f.natDegree = d ∧
    redPoly f = (Polynomial.X - Polynomial.C (α j0)) ^ δ *
      ∏ j : Fin L.length, (Polynomial.X - Polynomial.C (α j)) ^ L[j] ∧
    (((q R : ℝ) - (L.length : ℝ)) / (q R : ℝ)) * φ 0 +
      (L.map (fun c => Phi (q R) (k' + 1 - c) c (fun t => φ (min (k' + 1) (c + t))))).sum /
        (q R : ℝ) ≤
    (∑ r : R, φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) := by
  intro j0 δ f
  have hqpos : 0 < q R := q_pos (R := R)
  have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  let h : Fin L.length → R[X] := fun j => henselLift (a j) L[j] (g j)
  have hh_props : ∀ j, (h j).Monic ∧ (h j).natDegree = L[j] :=
    fun j => henselLift_monic_and_natDegree (hg_mon j) (hg_deg j)
  have hprod_props := prod_monic_and_natDegree h (fun j => L[j])
    (fun j => (hh_props j).1) (fun j => (hh_props j).2)
  have hpow_mon : ((Polynomial.X - Polynomial.C (a j0)) ^ δ).Monic :=
    (Polynomial.monic_X_sub_C _).pow δ
  have hpow_deg : ((Polynomial.X - Polynomial.C (a j0)) ^ δ).natDegree = δ := by
    rw [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hf_mon : f.Monic := hpow_mon.mul hprod_props.1
  have hsum_fin : ∑ j : Fin L.length, L[j] = L.sum := Fin.sum_univ_getElem L
  have hf_deg : f.natDegree = d := by
    change ((Polynomial.X - Polynomial.C (a j0)) ^ δ * ∏ j : Fin L.length, h j).natDegree = d
    rw [hpow_mon.natDegree_mul hprod_props.1, hpow_deg, hprod_props.2, hsum_fin]
    omega
  have hf_red : redPoly f = (Polynomial.X - Polynomial.C (α j0)) ^ δ *
      ∏ j : Fin L.length, (Polynomial.X - Polynomial.C (α j)) ^ L[j] := by
    dsimp [redPoly, f]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, ha j0, Polynomial.map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have := redPoly_henselLift (a := a j) (hg_mon j) (hg_deg j)
    rw [ha j] at this
    exact this
  refine ⟨hf_mon, hf_deg, hf_red, ?_⟩
  let S : Finset (F (R := R)) := Finset.univ.image α
  let T : Finset (F (R := R)) := Finset.univ \ S
  have hS_card : S.card = L.length := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin]
  have hT_card : (T.card : ℝ) = (q R : ℝ) - (L.length : ℝ) := by
    have h1 : T.card = Fintype.card (F (R := R)) - S.card := by
      dsimp [T]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : S.card ≤ Fintype.card (F (R := R)) := Finset.card_le_univ S
    rw [h1, hS_card]
    have hle' : L.length ≤ q R := by rwa [← hS_card]
    exact Nat.cast_sub hle'
  rw [avg_eq_sum_fibers]
  have hsplit : ∑ β : F (R := R),
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = β), φ (min (k' + 1) (val (f.eval r)))) /
        (Fintype.card R : ℝ) =
      (∑ β ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
          φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ)) +
      (∑ β ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
          φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ)) := by
    have hunion : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S T := disjoint_sdiff_self_right
    have h1 := Finset.sum_union hdisj (f := fun β : F (R := R) =>
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ))
    rw [hunion] at h1
    exact h1.trans (add_comm _ _)
  rw [hsplit]
  have hT_ge : (((q R : ℝ) - (L.length : ℝ)) / (q R : ℝ)) * φ 0 ≤
      ∑ β ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) := by
    have hterm : ∀ β ∈ T, φ 0 / (q R : ℝ) ≤
        (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
          φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) := by
      intro β _
      have hcard := card_fiber_mul_q (R := R) β
      have hfib_ne : ((Finset.univ.filter (fun r : R => red r = β)).card : ℝ) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hcard
        linarith
      calc
        φ 0 / (q R : ℝ)
            = ((Finset.univ.filter (fun r : R => red r = β)).card : ℝ) * φ 0 /
              (Fintype.card R : ℝ) := by
                rw [← hcard]; field_simp [hq0, hfib_ne]
        _ = (∑ _r ∈ Finset.univ.filter (fun r : R => red r = β), φ 0) /
              (Fintype.card R : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
              φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
                exact Finset.sum_le_sum fun r _ => hmono (Nat.zero_le _)
    calc
      (((q R : ℝ) - (L.length : ℝ)) / (q R : ℝ)) * φ 0
          = (T.card : ℝ) * (φ 0 / (q R : ℝ)) := by rw [hT_card]; ring
      _ = ∑ _β ∈ T, (φ 0 / (q R : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ β ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
            φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) := Finset.sum_le_sum hterm
  have hS_ge :
      (L.map (fun c => Phi (q R) (k' + 1 - c) c (fun t => φ (min (k' + 1) (c + t))))).sum /
        (q R : ℝ) ≤
      ∑ β ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min (k' + 1) (val (f.eval r)))) / (Fintype.card R : ℝ) := by
    rw [Finset.sum_image (fun i _ j _ hij => hα_inj hij)]
    rw [list_map_sum_eq_fin_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← div_eq_mul_inv, avg_fiber_eq_shift_avg (ha j), ← hg_avg j]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
    refine Finset.sum_le_sum fun y _ => ?_
    have hval_f : min (len (R := R)) (L[j] + val ((g j).eval y)) ≤
        val (f.eval (a j + (π (R := R)) * y)) := by
      have hev_f : f.eval (a j + (π (R := R)) * y) =
          ((Polynomial.X - Polynomial.C (a j0)) ^ δ).eval (a j + (π (R := R)) * y) *
          ∏ i : Fin L.length, (h i).eval (a j + (π (R := R)) * y) := by
        dsimp [f, h]
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hprod_split : ∏ i : Fin L.length, (h i).eval (a j + (π (R := R)) * y) =
          (h j).eval (a j + (π (R := R)) * y) *
          ∏ i ∈ Finset.univ.erase j, (h i).eval (a j + (π (R := R)) * y) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hev_f, hprod_split]
      have hhj : (h j).eval (a j + (π (R := R)) * y) = (π (R := R)) ^ L[j] * (g j).eval y :=
        eval_henselLift_shift (le_of_eq (hg_deg j)) y
      rw [val_mul, val_mul, hhj, val_pow_π_mul]
      omega
    exact hmono (by omega)
  exact add_le_add hT_ge hS_ge

/-- **Theorem 1b (Strengthened with Root at `0`):**
For ANY finite chain ring `R`, `k ≤ len R`, `1 ≤ d`, and monotone `φ : ℕ → ℝ`,
there exists a **monic** polynomial `f ∈ R[X]` of exact degree `d` with **`f.eval 0 = 0`**
achieving exact equality `𝔼_{r ∼ Unif(R)} [φ (min k (val (f r)))] = Phi (q R) k d φ`. -/
theorem exists_monic_poly_eq_Phi_eval_zero
    {k d : ℕ} (hk : k ≤ len (R := R)) (hd : 1 ≤ d)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    ∃ f : R[X], f.Monic ∧ f.natDegree = d ∧ f.eval 0 = 0 ∧
      (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) = Phi (q R) k d φ := by
  induction k using Nat.strong_induction_on generalizing d φ with
  | _ k ih =>
      have hqpos : 0 < q R := q_pos (R := R)
      have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
      have hXd0 : (Polynomial.X ^ d : R[X]).eval 0 = 0 := by
        rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]
      cases k with
      | zero =>
          refine ⟨Polynomial.X ^ d, Polynomial.monic_X_pow d, Polynomial.natDegree_X_pow d, hXd0, ?_⟩
          simp only [Nat.zero_min, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Phi_zero]
          rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
      | succ k' =>
          obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_Phi_succ (k := k') (d := d) hqpos φ
          by_cases hL : L = []
          · subst hL
            simp only [List.length_nil, Nat.cast_zero, sub_zero, List.map_nil, List.sum_nil,
              zero_div, add_zero] at heq
            have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
            rw [div_self hq0, one_mul] at heq
            refine ⟨Polynomial.X ^ d, Polynomial.monic_X_pow d, Polynomial.natDegree_X_pow d, hXd0, ?_⟩
            apply le_antisymm
            · exact hensel_expectation_le_Phi hk (isPrimitive_of_monic (Polynomial.monic_X_pow d))
                (by
                  have h1 : (redPoly (Polynomial.X ^ d : R[X])).natDegree ≤
                      (Polynomial.X ^ d : R[X]).natDegree := Polynomial.natDegree_map_le
                  rwa [Polynomial.natDegree_X_pow] at h1) hmono
            · rw [← heq]
              calc
                φ 0 = (∑ _r : R, φ 0) / (Fintype.card R : ℝ) := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                          mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
                _ ≤ (∑ r : R, φ (min (k' + 1) (val ((Polynomial.X ^ d).eval r)))) /
                      (Fintype.card R : ℝ) := by
                      refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
                      exact Finset.sum_le_sum fun r _ => hmono (Nat.zero_le _)
          · let F_ne0 : Finset (F (R := R)) := Finset.univ.erase (0 : F (R := R))
            have hF_ne0_card : F_ne0.card = q R - 1 := by
              dsimp [F_ne0]
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            let eRest : Fin F_ne0.card ≃ {x : F (R := R) // x ∈ F_ne0} :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe F_ne0)).symm
            let α : Fin L.length → F (R := R) := fun j =>
              if hj : j.1 = 0 then 0
              else (eRest ⟨j.1 - 1, by have := j.2; omega⟩).1
            have hα_inj : Function.Injective α := by
              intro i j hij
              dsimp [α] at hij
              split_ifs at hij with hi hj
              · exact Fin.ext (by omega)
              · exfalso
                have hmem := (eRest ⟨j.1 - 1, by have := j.2; omega⟩).2
                exact (Finset.mem_erase.1 hmem).1 hij.symm
              · exfalso
                have hmem := (eRest ⟨i.1 - 1, by have := i.2; omega⟩).2
                exact (Finset.mem_erase.1 hmem).1 hij
              · have hsub : eRest ⟨i.1 - 1, by have := i.2; omega⟩ =
                    eRest ⟨j.1 - 1, by have := j.2; omega⟩ := Subtype.ext hij
                have hfin := eRest.injective hsub
                have hval := Fin.mk.inj hfin
                exact Fin.ext (by omega)
            let a : Fin L.length → R := fun j =>
              if hj : j.1 = 0 then 0 else Classical.choose (red_surjective (R := R) (α j))
            have ha : ∀ j, red (a j) = α j := by
              intro j
              dsimp [a, α]
              split_ifs with hj
              · exact map_zero red
              · exact Classical.choose_spec (red_surjective (R := R) _)
            have hg_ex : ∀ j : Fin L.length,
                ∃ g : R[X], g.Monic ∧ g.natDegree = L[j] ∧ g.eval 0 = 0 ∧
                  (∑ y : R, φ (min (k' + 1) (L[j] + min (k' + 1 - L[j]) (val (g.eval y))))) /
                    (Fintype.card R : ℝ) =
                  Phi (q R) (k' + 1 - L[j]) L[j] (fun t => φ (min (k' + 1) (L[j] + t))) := by
              intro j
              have hcj : 1 ≤ L[j] := hpos L[j] (List.getElem_mem j.2)
              exact ih (k' + 1 - L[j]) (by omega) (by omega) hcj
                (φ := fun t => φ (min (k' + 1) (L[j] + t)))
                (fun x y hxy => hmono (by omega))
            let g : Fin L.length → R[X] := fun j => Classical.choose (hg_ex j)
            have hg_mon : ∀ j, (g j).Monic := fun j => (Classical.choose_spec (hg_ex j)).1
            have hg_deg : ∀ j, (g j).natDegree = L[j] := fun j => (Classical.choose_spec (hg_ex j)).2.1
            have hg_ev0 : ∀ j, (g j).eval 0 = 0 := fun j => (Classical.choose_spec (hg_ex j)).2.2.1
            have hg_avg : ∀ j,
                (∑ y : R, φ (min (k' + 1) (L[j] + min (k' + 1 - L[j]) (val ((g j).eval y))))) /
                  (Fintype.card R : ℝ) =
                Phi (q R) (k' + 1 - L[j]) L[j] (fun t => φ (min (k' + 1) (L[j] + t))) :=
              fun j => (Classical.choose_spec (hg_ex j)).2.2.2
            have hbuild := build_monic_from_list hk hmono hL hsum α hα_inj a ha g hg_mon hg_deg hg_avg
            obtain ⟨hf_mon, hf_deg, _, hf_ge⟩ := hbuild
            set j0 : Fin L.length := ⟨0, List.length_pos_of_ne_nil hL⟩
            have hf_ev0 :
                ((Polynomial.X - Polynomial.C (a j0)) ^ (d - L.sum) *
                  ∏ j : Fin L.length, henselLift (a j) L[j] (g j)).eval 0 = 0 := by
              rw [Polynomial.eval_mul, Polynomial.eval_prod]
              have haj0 : a j0 = 0 := by simp [a, j0]
              have hfac0 : (henselLift (a j0) L[j0] (g j0)).eval 0 = 0 := by
                have hsh := eval_henselLift_shift (a := a j0) (c := L[j0]) (g := g j0)
                  (le_of_eq (hg_deg j0)) 0
                rw [haj0, mul_zero, add_zero, hg_ev0 j0, mul_zero] at hsh
                exact hsh
              rw [Finset.prod_eq_zero (Finset.mem_univ j0) hfac0, mul_zero]
            refine ⟨_, hf_mon, hf_deg, hf_ev0, le_antisymm ?_ (heq ▸ hf_ge)⟩
            exact hensel_expectation_le_Phi hk (isPrimitive_of_monic hf_mon)
              (le_trans Polynomial.natDegree_map_le (le_of_eq hf_deg)) hmono

/-- **Theorem 1b (Exact Matching Monic Lower Bound for `Phi`):**
For ANY finite chain ring `R`, `k ≤ len R`, `1 ≤ d`, and monotone `φ : ℕ → ℝ`,
there exists a **monic** polynomial `f ∈ R[X]` of exact degree `d` achieving exact equality
`𝔼_{r ∼ Unif(R)} [φ (min k (val (f r)))] = Phi (q R) k d φ`. -/
theorem exists_monic_poly_eq_Phi
    {k d : ℕ} (hk : k ≤ len (R := R)) (hd : 1 ≤ d)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    ∃ f : R[X], f.Monic ∧ f.natDegree = d ∧
      (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) = Phi (q R) k d φ := by
  obtain ⟨f, hf_mon, hf_deg, _, hf_avg⟩ := exists_monic_poly_eq_Phi_eval_zero hk hd hmono
  exact ⟨f, hf_mon, hf_deg, hf_avg⟩

/-- **Theorem 1c — Exact Matching Lower Bound (Level-0 Sumcheck Capped Variant):**
For ANY finite chain ring `R`, `k ≤ len R`, `1 ≤ d`, monotone `φ : ℕ → ℝ`, and ANY unit
`u : R` (`IsUnit u`), there exists a primitive polynomial `f ∈ R[X]` with `f.natDegree = d`,
`f.eval 0 + f.eval 1 = u`, and exact equality
`𝔼_{r ∼ Unif(R)} [φ (min k (val (f r)))] = PhiCap (q R) k d φ`. -/
theorem exists_sumcheck_poly_eq_PhiCap
    {k d : ℕ} (hk : k ≤ len (R := R)) (hd : 1 ≤ d)
    {u : R} (hu : IsUnit u)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    ∃ f : R[X], IsPrimitive f ∧ f.natDegree = d ∧ f.eval 0 + f.eval 1 = u ∧
      (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) = PhiCap (q R) k d φ := by
  have hqpos : 0 < q R := q_pos (R := R)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  have hCXd : ∀ (v : R), IsUnit v →
      IsPrimitive (Polynomial.C v * Polynomial.X ^ d) ∧
      (Polynomial.C v * Polynomial.X ^ d).natDegree = d ∧
      (Polynomial.C v * Polynomial.X ^ d).eval 0 + (Polynomial.C v * Polynomial.X ^ d).eval 1 = v := by
    intro v hv
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun p : (F (R := R))[X] => p.coeff d) h0
      simp only [redPoly, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        Polynomial.coeff_zero] at h1
      exact isUnit_iff_red_ne_zero.1 hv h1
    · rw [natDegree_C_mul_of_isUnit hv, Polynomial.natDegree_X_pow]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (by omega), mul_zero, zero_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          one_pow, mul_one]
  cases k with
  | zero =>
      obtain ⟨hprim, hdeg, hsum01⟩ := hCXd u hu
      refine ⟨Polynomial.C u * Polynomial.X ^ d, hprim, hdeg, hsum01, ?_⟩
      simp only [Nat.zero_min, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PhiCap_zero]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
  | succ k' =>
      obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_PhiCap_succ (k := k') (d := d) hqpos φ
      by_cases hL : L = []
      · subst hL
        simp only [List.length_nil, Nat.cast_zero, sub_zero, List.map_nil, List.sum_nil,
          zero_div, add_zero] at heq
        have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
        rw [div_self hq0, one_mul] at heq
        obtain ⟨hprim, hdeg, hsum01⟩ := hCXd u hu
        refine ⟨Polynomial.C u * Polynomial.X ^ d, hprim, hdeg, hsum01, le_antisymm ?_ ?_⟩
        · exact hensel_expectation_le_PhiCap hk hprim
            (le_trans Polynomial.natDegree_map_le (le_of_eq hdeg)) (hsum01.symm ▸ hu) hmono
        · rw [← heq]
          have hconst : φ 0 = (∑ _r : R, φ 0) / (Fintype.card R : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
          rw [hconst]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
          exact Finset.sum_le_sum fun r _ => hmono (Nat.zero_le _)
      · let F_ne1 : Finset (F (R := R)) := Finset.univ.erase (1 : F (R := R))
        have hF_ne1_card : F_ne1.card = q R - 1 := by
          dsimp [F_ne1]
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have h0_mem : (0 : F (R := R)) ∈ F_ne1 :=
          Finset.mem_erase.2 ⟨zero_ne_one, Finset.mem_univ _⟩
        let F_rest : Finset (F (R := R)) := F_ne1.erase (0 : F (R := R))
        have hF_rest_card : F_rest.card = q R - 2 := by
          dsimp [F_rest]
          rw [Finset.card_erase_of_mem h0_mem, hF_ne1_card]
          omega
        let eRest : Fin F_rest.card ≃ {x : F (R := R) // x ∈ F_rest} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe F_rest)).symm
        let α : Fin L.length → F (R := R) := fun j =>
          if hj : j.1 = 0 then 0
          else (eRest ⟨j.1 - 1, by have := j.2; omega⟩).1
        have hα0 : α ⟨0, List.length_pos_of_ne_nil hL⟩ = 0 := by simp [α]
        have hα_ne1 : ∀ j : Fin L.length, α j ≠ 1 := by
          intro j
          dsimp [α]
          split_ifs with hj
          · exact zero_ne_one
          · have hmem := (eRest ⟨j.1 - 1, by have := j.2; omega⟩).2
            exact (Finset.mem_erase.1 (Finset.mem_erase.1 hmem).2).1
        have hα_inj : Function.Injective α := by
          intro i j hij
          dsimp [α] at hij
          split_ifs at hij with hi hj
          · exact Fin.ext (by omega)
          · exfalso
            have hmem := (eRest ⟨j.1 - 1, by have := j.2; omega⟩).2
            exact (Finset.mem_erase.1 hmem).1 hij.symm
          · exfalso
            have hmem := (eRest ⟨i.1 - 1, by have := i.2; omega⟩).2
            exact (Finset.mem_erase.1 hmem).1 hij
          · have hsub : eRest ⟨i.1 - 1, by have := i.2; omega⟩ =
                eRest ⟨j.1 - 1, by have := j.2; omega⟩ := Subtype.ext hij
            have hfin := eRest.injective hsub
            have hval := Fin.mk.inj hfin
            exact Fin.ext (by omega)
        let a : Fin L.length → R := fun j => Classical.choose (red_surjective (R := R) (α j))
        have ha : ∀ j, red (a j) = α j :=
          fun j => Classical.choose_spec (red_surjective (R := R) (α j))
        have hg_ex : ∀ j : Fin L.length,
            ∃ g : R[X], g.Monic ∧ g.natDegree = L[j] ∧
              (∑ y : R, φ (min (k' + 1) (L[j] + min (k' + 1 - L[j]) (val (g.eval y))))) /
                (Fintype.card R : ℝ) =
              Phi (q R) (k' + 1 - L[j]) L[j] (fun t => φ (min (k' + 1) (L[j] + t))) := by
          intro j
          have hcj : 1 ≤ L[j] := hpos L[j] (List.getElem_mem j.2)
          exact exists_monic_poly_eq_Phi (k := k' + 1 - L[j]) (d := L[j])
            (by omega) hcj (φ := fun t => φ (min (k' + 1) (L[j] + t)))
            (fun x y hxy => hmono (by omega))
        let g : Fin L.length → R[X] := fun j => Classical.choose (hg_ex j)
        have hg_mon : ∀ j, (g j).Monic := fun j => (Classical.choose_spec (hg_ex j)).1
        have hg_deg : ∀ j, (g j).natDegree = L[j] := fun j => (Classical.choose_spec (hg_ex j)).2.1
        have hg_avg : ∀ j,
            (∑ y : R, φ (min (k' + 1) (L[j] + min (k' + 1 - L[j]) (val ((g j).eval y))))) /
              (Fintype.card R : ℝ) =
            Phi (q R) (k' + 1 - L[j]) L[j] (fun t => φ (min (k' + 1) (L[j] + t))) :=
          fun j => (Classical.choose_spec (hg_ex j)).2.2
        have hbuild := build_monic_from_list hk hmono hL hsum α hα_inj a ha g hg_mon hg_deg hg_avg
        set j0 : Fin L.length := ⟨0, List.length_pos_of_ne_nil hL⟩
        set f₀ : R[X] := (Polynomial.X - Polynomial.C (a j0)) ^ (d - L.sum) *
          ∏ j : Fin L.length, henselLift (a j) L[j] (g j)
        obtain ⟨hf₀_mon, hf₀_deg, hf₀_red, hf₀_ge⟩ := hbuild
        have hw_unit : IsUnit (f₀.eval 0 + f₀.eval 1) := by
          rw [isUnit_iff_red_ne_zero, map_add]
          have he0 : red (f₀.eval 0) = (redPoly f₀).eval 0 := by simp [redPoly]
          have he1 : red (f₀.eval 1) = (redPoly f₀).eval 1 := by simp [redPoly]
          rw [he0, he1, hf₀_red]
          have heval0 : ((Polynomial.X - Polynomial.C (α j0)) ^ (d - L.sum) *
              ∏ j : Fin L.length, (Polynomial.X - Polynomial.C (α j)) ^ L[j]).eval 0 = 0 := by
            rw [Polynomial.eval_mul, Polynomial.eval_prod]
            have hfac0 : ((Polynomial.X - Polynomial.C (α j0)) ^ L[j0]).eval 0 = 0 := by
              rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                  hα0, sub_self, zero_pow (by have := hpos L[j0] (List.getElem_mem j0.2); omega)]
            rw [Finset.prod_eq_zero (Finset.mem_univ j0) hfac0, mul_zero]
          have heval1 : ((Polynomial.X - Polynomial.C (α j0)) ^ (d - L.sum) *
              ∏ j : Fin L.length, (Polynomial.X - Polynomial.C (α j)) ^ L[j]).eval 1 ≠ 0 := by
            rw [Polynomial.eval_mul, Polynomial.eval_prod]
            apply mul_ne_zero
            · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm (hα_ne1 j0)))
            · refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
              rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
              exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm (hα_ne1 j)))
          rw [heval0, zero_add]
          exact heval1
        obtain ⟨uw, huw⟩ := hw_unit
        set scale : R := u * (uw⁻¹ : Rˣ)
        have hscale_unit : IsUnit scale := hu.mul uw⁻¹.isUnit
        set f : R[X] := Polynomial.C scale * f₀
        have hf_prim : IsPrimitive f := by
          intro h0
          apply isPrimitive_of_monic hf₀_mon
          have hred_scale : red scale ≠ 0 := isUnit_iff_red_ne_zero.1 hscale_unit
          have h1 : Polynomial.C (red scale) * redPoly f₀ = 0 := by
            simpa [redPoly, f, Polynomial.map_mul, Polynomial.map_C] using h0
          rcases mul_eq_zero.1 h1 with hc | hred0
          · exfalso; exact hred_scale (Polynomial.C_eq_zero.1 hc)
          · exact hred0
        have hf_deg : f.natDegree = d := by
          rw [natDegree_C_mul_of_isUnit hscale_unit, hf₀_deg]
        have hf_sum01 : f.eval 0 + f.eval 1 = u := by
          have he0 : f.eval 0 = scale * f₀.eval 0 := by simp [f]
          have he1 : f.eval 1 = scale * f₀.eval 1 := by simp [f]
          rw [he0, he1, ← mul_add, ← huw]
          dsimp [scale]
          rw [mul_assoc, Units.inv_mul, mul_one]
        have hf_val : ∀ r : R, val (f.eval r) = val (f₀.eval r) := by
          intro r
          have he : f.eval r = scale * f₀.eval r := by simp [f]
          rw [he, val_mul, val_eq_zero_iff_isUnit.2 hscale_unit, zero_add,
              Nat.min_eq_right (val_le_len _)]
        refine ⟨f, hf_prim, hf_deg, hf_sum01, le_antisymm ?_ ?_⟩
        · exact hensel_expectation_le_PhiCap hk hf_prim
            (le_trans Polynomial.natDegree_map_le (le_of_eq hf_deg)) (hf_sum01.symm ▸ hu) hmono
        · simp_rw [hf_val]
          rw [← heq]
          exact hf₀_ge

/-- Companion to `exists_sumcheck_poly_eq_PhiCap` with prescribed unit value at `0` (`f.eval 0 = u`):
for ANY finite chain ring `R`, `k ≤ len R`, `d : ℕ` (including `d = 0`), unit `u : R`, and monotone `φ`,
there exists a primitive polynomial `f ∈ R[X]` with `f.natDegree ≤ d`, `f.eval 0 = u`, and
`𝔼_{r ∼ Unif(R)} [φ (min k (val (f r)))] = PhiCap (q R) k d φ`. -/
theorem exists_poly_at0_unit_eq_PhiCap
    {k d : ℕ} (hk : k ≤ len (R := R))
    {u : R} (hu : IsUnit u)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    ∃ f : R[X], IsPrimitive f ∧ f.natDegree ≤ d ∧ f.eval 0 = u ∧
      (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) = PhiCap (q R) k d φ := by
  have hqpos : 0 < q R := q_pos (R := R)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  have hCu_prim : IsPrimitive (Polynomial.C u) := by
    intro h0
    have h1 := congrArg (fun p : (F (R := R))[X] => p.coeff 0) h0
    simp only [redPoly, Polynomial.map_C, Polynomial.coeff_C_zero, Polynomial.coeff_zero] at h1
    exact isUnit_iff_red_ne_zero.1 hu h1
  have hCu_eval : ∀ r : R, val ((Polynomial.C u).eval r) = 0 := by
    intro r
    rw [Polynomial.eval_C, val_eq_zero_iff_isUnit]
    exact hu
  cases k with
  | zero =>
      refine ⟨Polynomial.C u, hCu_prim, by simp, by simp, ?_⟩
      simp only [Nat.zero_min, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PhiCap_zero]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
  | succ k' =>
      obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_PhiCap_succ (k := k') (d := d) hqpos φ
      by_cases hL : L = []
      · subst hL
        simp only [List.length_nil, Nat.cast_zero, sub_zero, List.map_nil, List.sum_nil,
          zero_div, add_zero] at heq
        have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
        rw [div_self hq0, one_mul] at heq
        refine ⟨Polynomial.C u, hCu_prim, by simp, by simp, ?_⟩
        simp_rw [hCu_eval, Nat.min_eq_right (Nat.zero_le _), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hRpos), heq]
      · let F_ne0 : Finset (F (R := R)) := Finset.univ.erase (0 : F (R := R))
        have hF_ne0_card : F_ne0.card = q R - 1 := by
          dsimp [F_ne0]
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        let eRest : Fin F_ne0.card ≃ {x : F (R := R) // x ∈ F_ne0} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe F_ne0)).symm
        let α : Fin L.length → F (R := R) := fun j =>
          (eRest ⟨j.1, by have := j.2; omega⟩).1
        have hα_ne0 : ∀ j : Fin L.length, α j ≠ 0 := by
          intro j
          exact (Finset.mem_erase.1 (eRest ⟨j.1, by have := j.2; omega⟩).2).1
        have hα_inj : Function.Injective α := by
          intro i j hij
          have hsub : eRest ⟨i.1, by have := i.2; omega⟩ =
              eRest ⟨j.1, by have := j.2; omega⟩ := Subtype.ext hij
          exact Fin.ext (Fin.mk.inj (eRest.injective hsub))
        let a : Fin L.length → R := fun j => Classical.choose (red_surjective (R := R) (α j))
        have ha : ∀ j, red (a j) = α j :=
          fun j => Classical.choose_spec (red_surjective (R := R) (α j))
        have hg_ex : ∀ j : Fin L.length,
            ∃ g : R[X], g.Monic ∧ g.natDegree = L[j] ∧
              (∑ y : R, φ (min (k' + 1) (L[j] + min (k' + 1 - L[j]) (val (g.eval y))))) /
                (Fintype.card R : ℝ) =
              Phi (q R) (k' + 1 - L[j]) L[j] (fun t => φ (min (k' + 1) (L[j] + t))) := by
          intro j
          have hcj : 1 ≤ L[j] := hpos L[j] (List.getElem_mem j.2)
          exact exists_monic_poly_eq_Phi (k := k' + 1 - L[j]) (d := L[j])
            (by omega) hcj (φ := fun t => φ (min (k' + 1) (L[j] + t)))
            (fun x y hxy => hmono (by omega))
        let g : Fin L.length → R[X] := fun j => Classical.choose (hg_ex j)
        have hg_mon : ∀ j, (g j).Monic := fun j => (Classical.choose_spec (hg_ex j)).1
        have hg_deg : ∀ j, (g j).natDegree = L[j] := fun j => (Classical.choose_spec (hg_ex j)).2.1
        have hg_avg : ∀ j,
            (∑ y : R, φ (min (k' + 1) (L[j] + min (k' + 1 - L[j]) (val ((g j).eval y))))) /
              (Fintype.card R : ℝ) =
            Phi (q R) (k' + 1 - L[j]) L[j] (fun t => φ (min (k' + 1) (L[j] + t))) :=
          fun j => (Classical.choose_spec (hg_ex j)).2.2
        have hbuild := build_monic_from_list hk hmono hL hsum α hα_inj a ha g hg_mon hg_deg hg_avg
        set j0 : Fin L.length := ⟨0, List.length_pos_of_ne_nil hL⟩
        set f₀ : R[X] := (Polynomial.X - Polynomial.C (a j0)) ^ (d - L.sum) *
          ∏ j : Fin L.length, henselLift (a j) L[j] (g j)
        obtain ⟨hf₀_mon, hf₀_deg, hf₀_red, hf₀_ge⟩ := hbuild
        have hw_unit : IsUnit (f₀.eval 0) := by
          rw [isUnit_iff_red_ne_zero]
          have he0 : red (f₀.eval 0) = (redPoly f₀).eval 0 := by simp [redPoly]
          rw [he0, hf₀_red, Polynomial.eval_mul, Polynomial.eval_prod]
          apply mul_ne_zero
          · rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
            exact pow_ne_zero _ (neg_ne_zero.2 (hα_ne0 j0))
          · refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
            rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
            exact pow_ne_zero _ (neg_ne_zero.2 (hα_ne0 j))
        obtain ⟨uw, huw⟩ := hw_unit
        set scale : R := u * (uw⁻¹ : Rˣ)
        have hscale_unit : IsUnit scale := hu.mul uw⁻¹.isUnit
        set f : R[X] := Polynomial.C scale * f₀
        have hf_prim : IsPrimitive f := by
          intro h0
          apply isPrimitive_of_monic hf₀_mon
          have hred_scale : red scale ≠ 0 := isUnit_iff_red_ne_zero.1 hscale_unit
          have h1 : Polynomial.C (red scale) * redPoly f₀ = 0 := by
            simpa [redPoly, f, Polynomial.map_mul, Polynomial.map_C] using h0
          rcases mul_eq_zero.1 h1 with hc | hred0
          · exfalso; exact hred_scale (Polynomial.C_eq_zero.1 hc)
          · exact hred0
        have hf_deg : f.natDegree = d := by
          rw [natDegree_C_mul_of_isUnit hscale_unit, hf₀_deg]
        have hf_ev0 : f.eval 0 = u := by
          have he0 : f.eval 0 = scale * f₀.eval 0 := by simp [f]
          rw [he0, ← huw]
          dsimp [scale]
          rw [mul_assoc, Units.inv_mul, mul_one]
        have hf_val : ∀ r : R, val (f.eval r) = val (f₀.eval r) := by
          intro r
          have he : f.eval r = scale * f₀.eval r := by simp [f]
          rw [he, val_mul, val_eq_zero_iff_isUnit.2 hscale_unit, zero_add,
              Nat.min_eq_right (val_le_len _)]
        have hnotroot0 : ¬ (redPoly f).IsRoot 0 := by
          intro h0
          have he0 : red (f.eval 0) = (redPoly f).eval 0 := by simp [redPoly]
          have hred_ne : red (f.eval 0) ≠ 0 := by rw [hf_ev0]; exact isUnit_iff_red_ne_zero.1 hu
          exact hred_ne (he0.trans h0)
        have hroots : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card ≤ q R - 1 := by
          have hlt : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card < q R := by
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_univ_iff]
            intro hall
            have hmem : (0 : F (R := R)) ∈ Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α) := by
              rw [hall]; exact Finset.mem_univ _
            exact hnotroot0 (Finset.mem_filter.1 hmem).2
          omega
        refine ⟨f, hf_prim, le_of_eq hf_deg, hf_ev0, le_antisymm ?_ ?_⟩
        · exact hensel_expectation_le_PhiWithCap (sMax := q R - 1) hk hf_prim
            (le_trans Polynomial.natDegree_map_le (le_of_eq hf_deg)) hroots hmono
        · simp_rw [hf_val]
          rw [← heq]
          exact hf₀_ge

end Theorem1

end RingSumcheckHensel
