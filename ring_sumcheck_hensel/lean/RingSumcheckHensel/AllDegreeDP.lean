module

public import RingSumcheckHensel.AdaptiveSumcheck

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace RingSumcheckHensel

/-! ## Range & Nonempty-Interval Max Helpers (`maxOverRange`, `maxOverIcc1`) -/

/-- Maximum of `init` and `{f u | u < n}`, computed by elementary recursion on `n`. -/
def maxOverRange : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, init, _ => init
  | n + 1, init, f => max (maxOverRange n init f) (f n)

lemma le_maxOverRange_init (n : ℕ) (init : ℝ) (f : ℕ → ℝ) :
    init ≤ maxOverRange n init f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans ih (le_max_left _ _)

lemma le_maxOverRange {n u : ℕ} (hu : u < n) (init : ℝ) (f : ℕ → ℝ) :
    f u ≤ maxOverRange n init f := by
  induction n with
  | zero => omega
  | succ n ih =>
      unfold maxOverRange
      by_cases h : u = n
      · rw [h]; exact le_max_right _ _
      · exact le_trans (ih (by omega)) (le_max_left _ _)

lemma maxOverRange_le {n : ℕ} {init B : ℝ} {f : ℕ → ℝ}
    (hinit : init ≤ B) (hf : ∀ u < n, f u ≤ B) :
    maxOverRange n init f ≤ B := by
  induction n with
  | zero => exact hinit
  | succ n ih =>
      unfold maxOverRange
      exact max_le (ih (fun u hu => hf u (by omega))) (hf n (Nat.lt_succ_self n))

lemma maxOverRange_eq_init_or_exists (n : ℕ) (init : ℝ) (f : ℕ → ℝ) :
    maxOverRange n init f = init ∨ ∃ u < n, maxOverRange n init f = f u := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      unfold maxOverRange
      rcases max_choice (maxOverRange n init f) (f n) with h | h
      · rw [h]
        rcases ih with h0 | ⟨u, hu, hfu⟩
        · exact Or.inl h0
        · exact Or.inr ⟨u, by omega, hfu⟩
      · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩

/-- Maximum of `{f c | 1 ≤ c ≤ n}` for `1 ≤ n` (seeded at `f 1`). -/
def maxOverIcc1 (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  maxOverIcc n (f 1) f

lemma le_maxOverIcc1 {n c : ℕ} (hc1 : 1 ≤ c) (hcn : c ≤ n) (f : ℕ → ℝ) :
    f c ≤ maxOverIcc1 n f :=
  le_maxOverIcc hc1 hcn (f 1) f

lemma maxOverIcc1_le {n : ℕ} {B : ℝ} {f : ℕ → ℝ} (hn : 1 ≤ n)
    (hf : ∀ c, 1 ≤ c → c ≤ n → f c ≤ B) :
    maxOverIcc1 n f ≤ B :=
  maxOverIcc_le (hf 1 le_rfl hn) hf

lemma exists_eq_maxOverIcc1 {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∃ c, 1 ≤ c ∧ c ≤ n ∧ maxOverIcc1 n f = f c := by
  rcases maxOverIcc_eq_init_or_exists n (f 1) f with h0 | ⟨c, hc1, hcn, hfc⟩
  · exact ⟨1, le_rfl, hn, h0⟩
  · exact ⟨c, hc1, hcn, hfc⟩

/-! ## Exact All-Degree Single-Round DPs (`PhiAt0`, `valCon`, `PhiSum`) and Multi-Round `W_exact` -/

/-- Contribution of the `sMax` unconstrained non-special residue fibers when content is `u`
and remaining degree budget on those fibers is `rem`. -/
noncomputable def otherFibers (q sMax k u rem : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ((sMax : ℝ) / (q : ℝ)) * φ u +
    bestGain sMax rem (fun c =>
      if c = 0 then 0
      else Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u) / (q : ℝ)

lemma otherFibers_mono_phi {q : ℕ} (hq : 0 < q) (sMax k u rem : ℕ) (hu : u ≤ k)
    {φ ψ : ℕ → ℝ} (h : ∀ t ≤ k, φ t ≤ ψ t) :
    otherFibers q sMax k u rem φ ≤ otherFibers q sMax k u rem ψ := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  unfold otherFibers
  obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_eq_bestGain sMax rem
    (fun c => if c = 0 then 0 else Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u)
  rw [← heq]
  have hmap_φ : L.map (fun c => if c = 0 then 0 else
      Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u) =
      L.map (fun c => Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u) := by
    refine List.map_congr_left fun c hc => ?_
    have hc1 := hpos c hc
    have hc0 : c ≠ 0 := by omega
    simp [hc0]
  have hmap_ψ : L.map (fun c => if c = 0 then 0 else
      Phi q (k - (u + c)) c (fun t => ψ (min k (u + c + t))) - ψ u) =
      L.map (fun c => Phi q (k - (u + c)) c (fun t => ψ (min k (u + c + t))) - ψ u) := by
    refine List.map_congr_left fun c hc => ?_
    have hc1 := hpos c hc
    have hc0 : c ≠ 0 := by omega
    simp [hc0]
  have hbg_ψ := list_gain_le_bestGain (s := sMax) (d := rem)
    (gain := fun c => if c = 0 then 0 else
      Phi q (k - (u + c)) c (fun t => ψ (min k (u + c + t))) - ψ u) hlen hpos hsum
  rw [hmap_φ]
  rw [hmap_ψ] at hbg_ψ
  have hrew : ∀ (F : ℕ → ℝ) (base : ℝ),
      ((sMax : ℝ) / (q : ℝ)) * base + (L.map (fun c => F c - base)).sum / (q : ℝ) =
      (((sMax : ℝ) - (L.length : ℝ)) / (q : ℝ)) * base + (L.map F).sum / (q : ℝ) := by
    intro F base
    have hL : (L.map (fun c => F c - base)).sum = (L.map F).sum - (L.length : ℝ) * base := by
      clear hlen hpos hsum heq hbg_ψ hmap_φ hmap_ψ
      induction L with
      | nil => simp
      | cons c L' ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
    rw [hL]
    field_simp [hq0]
    ring
  have hle_rhs :
      (((sMax : ℝ) - (L.length : ℝ)) / (q : ℝ)) * ψ u +
        (L.map (fun c => Phi q (k - (u + c)) c (fun t => ψ (min k (u + c + t))))).sum / (q : ℝ) ≤
      ((sMax : ℝ) / (q : ℝ)) * ψ u +
        bestGain sMax rem (fun c => if c = 0 then 0 else
          Phi q (k - (u + c)) c (fun t => ψ (min k (u + c + t))) - ψ u) / (q : ℝ) := by
    rw [← hrew]
    have hdiv := div_le_div_of_nonneg_right hbg_ψ (Nat.cast_nonneg q)
    linarith
  refine le_trans ?_ hle_rhs
  rw [hrew]
  have hcoef : 0 ≤ ((sMax : ℝ) - (L.length : ℝ)) / (q : ℝ) :=
    div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hlen)) (Nat.cast_nonneg q)
  have hsum_le :
      (L.map (fun c => Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t))))).sum ≤
      (L.map (fun c => Phi q (k - (u + c)) c (fun t => ψ (min k (u + c + t))))).sum := by
    clear hlen hsum heq hbg_ψ hmap_φ hmap_ψ hrew hle_rhs hcoef
    induction L with
    | nil => exact le_rfl
    | cons c L' ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add
          (Phi_mono_phi hq (k - (u + c)) c (fun t _ => h (min k (u + c + t)) (min_le_left _ _)))
          (ih (fun x hx => hpos x (by simp [hx])))
  exact add_le_add (mul_le_mul_of_nonneg_left (h u hu) hcoef)
    (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg q))

lemma otherFibers_const {q : ℕ} (hq : 0 < q) (sMax k u rem : ℕ) (C : ℝ) :
    otherFibers q sMax k u rem (fun _ => C) = ((sMax : ℝ) / (q : ℝ)) * C := by
  unfold otherFibers
  have hgain0 : (fun c => if c = 0 then (0 : ℝ)
      else Phi q (k - (u + c)) c (fun _ => C) - C) = fun _ => 0 := by
    funext c
    split_ifs
    · rfl
    · rw [Phi_const hq, sub_self]
  rw [hgain0]
  have hbg0 : bestGain sMax rem (fun _ => (0 : ℝ)) = 0 := by
    apply le_antisymm
    · obtain ⟨L, _, _, _, heq⟩ := exists_list_eq_bestGain sMax rem (fun _ => (0 : ℝ))
      rw [← heq]
      clear heq
      induction L with
      | nil => simp
      | cons _ L' _ => simp
    · exact bestGain_nonneg _ _ _
  rw [hbg0, zero_div, add_zero]

lemma otherFibers_mono_rem (q sMax k u : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (φ : ℕ → ℝ) :
    otherFibers q sMax k u r₁ φ ≤ otherFibers q sMax k u r₂ φ := by
  unfold otherFibers
  have hbg := bestGain_mono_d sMax hr (fun c =>
    if c = 0 then 0 else Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u)
  have hdiv := div_le_div_of_nonneg_right hbg (Nat.cast_nonneg q)
  linarith

/-- Exact all-degree point-constrained Hensel–Hasse DP `PhiAt0 q k d w φ`:
equals `max E_{r ∼ R}[φ (min k (val (e r)))]` over ALL polynomials `e ∈ R[X]` with
`deg e ≤ d` and `min k (val (e 0)) = w`.
Well-founded recursion on `k`: every recursive call strictly decreases `k` via `k - (u + c)`
with `1 ≤ c`. -/
noncomputable def PhiAt0 (q : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _, φ => φ 0
  | k' + 1, d, w, φ =>
      if k' + 1 ≤ w then φ (k' + 1)
      else if d = 0 then φ w
      else
        maxOverRange w
          (PhiCap q (k' + 1 - w) d (fun t => φ (min (k' + 1) (w + t))))
          (fun u =>
            maxOverIcc1 d (fun c0 =>
              otherFibers q (q - 1) (k' + 1) u (d - c0) φ +
                maxOverIcc1 (min c0 (w - u)) (fun c =>
                  if _ : 1 ≤ c then
                    PhiAt0 q (k' + 1 - (u + c)) (if c = c0 then c0 else c - 1) (w - (u + c))
                      (fun t => φ (min (k' + 1) (u + c + t)))
                  else φ 0) / (q : ℝ)))
termination_by k => k
decreasing_by omega

/-- Unified constrained fiber value `valCon q k u c0 w φ`: maximum over Hasse contents
`1 ≤ c ≤ min c0 (w - u)` of `PhiAt0 q (k - (u + c)) (if c = c0 then c0 else c - 1) (w - (u + c))`. -/
noncomputable def valCon (q k u c0 w : ℕ) (φ : ℕ → ℝ) : ℝ :=
  maxOverIcc1 (min c0 (w - u)) (fun c =>
    if 1 ≤ c then
      PhiAt0 q (k - (u + c)) (if c = c0 then c0 else c - 1) (w - (u + c))
        (fun t => φ (min k (u + c + t)))
    else φ 0)

lemma PhiAt0_zero_k (q d w : ℕ) (φ : ℕ → ℝ) : PhiAt0 q 0 d w φ = φ 0 := by
  simp [PhiAt0]

lemma PhiAt0_of_ge {q k d w : ℕ} (hw : k ≤ w) (φ : ℕ → ℝ) : PhiAt0 q k d w φ = φ k := by
  cases k with
  | zero => exact PhiAt0_zero_k q d w φ
  | succ k' =>
      rw [PhiAt0]
      simp [hw]

lemma PhiAt0_zero_d {q k w : ℕ} (hw : w < k) (φ : ℕ → ℝ) : PhiAt0 q k 0 w φ = φ w := by
  cases k with
  | zero => omega
  | succ k' =>
      rw [PhiAt0]
      have hnot : ¬ k' + 1 ≤ w := by omega
      simp [hnot]

lemma PhiAt0_eq_max {q k d w : ℕ} (hw : w < k) (hd : 1 ≤ d) (φ : ℕ → ℝ) :
    PhiAt0 q k d w φ =
      maxOverRange w
        (PhiCap q (k - w) d (fun t => φ (min k (w + t))))
        (fun u =>
          maxOverIcc1 d (fun c0 =>
            otherFibers q (q - 1) k u (d - c0) φ + valCon q k u c0 w φ / (q : ℝ))) := by
  cases k with
  | zero => omega
  | succ k' =>
      rw [PhiAt0]
      have hnot : ¬ k' + 1 ≤ w := by omega
      have hd0 : d ≠ 0 := by omega
      simp only [hnot, hd0, ↓reduceIte]
      rfl

lemma PhiAt0_zero_w_eq_PhiCap (q k d : ℕ) (φ : ℕ → ℝ) :
    PhiAt0 q k d 0 φ = PhiCap q k d φ := by
  cases k with
  | zero => rw [PhiAt0_zero_k, PhiCap_zero]
  | succ k' =>
      by_cases hd : d = 0
      · subst hd
        rw [PhiAt0_zero_d (Nat.succ_pos k'), PhiCap_succ]
        have hbg0 : bestGain (q - 1) 0 (fun c => if c = 0 then 0 else
            Phi q (k' + 1 - c) c (fun t => φ (min (k' + 1) (c + t))) - φ 0) = 0 := by
          induction (q - 1) with
          | zero => rfl
          | succ s ih => unfold bestGain maxOverIcc; exact ih
        rw [hbg0, zero_div, add_zero]
      · rw [PhiAt0_eq_max (Nat.succ_pos k') (by omega)]
        simp only [maxOverRange, Nat.sub_zero, zero_add]
        have hfun : (fun t => φ (min (k' + 1) t)) = fun t => φ (min (k' + 1) t) := rfl
        cases k' with
        | zero =>
            simp only [PhiCap_succ]
            congr 1
            congr 1
            congr 1
            funext c
            split_ifs with hc0
            · rfl
            · have hsub : 1 - c = 0 := by omega
              simp only [hsub, Phi_zero, add_zero, min_eq_left (by omega : 1 ≤ c),
                min_eq_right (Nat.zero_le 1), Nat.succ_eq_add_one, Nat.zero_add, min_self]
        | succ k'' =>
            have hq_case : ∀ (f : ℕ → ℝ), (∀ t ≤ k'' + 2, f t = φ t) →
                PhiCap q (k'' + 2) d f = PhiCap q (k'' + 2) d φ := by
              intro f hf
              simp only [PhiCap_succ, hf 0 (Nat.zero_le _)]
              congr 2
              congr 1
              funext c
              split_ifs with hc0
              · rfl
              · congr 1
                by_cases hq0 : q = 0
                · subst hq0
                  cases hsub : k'' + 2 - c with
                  | zero =>
                      simp only [Phi_zero, add_zero]
                      exact hf (min (k'' + 2) c) (min_le_left _ _)
                  | succ m =>
                      -- Wait: Phi 0 ... still agrees because f agrees on ≤ k'' + 2!
                      have heq_f : (fun t => f (min (k'' + 2) (c + t))) =
                          (fun t => φ (min (k'' + 2) (c + t))) := by
                        funext t; exact hf _ (min_le_left _ _)
                      rw [heq_f]
                · exact Phi_congr (by omega) _ _ fun t _ => hf _ (min_le_left _ _)
            exact hq_case _ fun t ht => by rw [Nat.min_eq_right ht]

lemma PhiAt0_mono_phi {q : ℕ} (hq : 0 < q) (k d w : ℕ) {φ ψ : ℕ → ℝ}
    (h : ∀ t ≤ k, φ t ≤ ψ t) : PhiAt0 q k d w φ ≤ PhiAt0 q k d w ψ := by
  induction k using Nat.strong_induction_on generalizing d w φ ψ with
  | _ k ih =>
      by_cases hwk : k ≤ w
      · rw [PhiAt0_of_ge hwk, PhiAt0_of_ge hwk]; exact h k le_rfl
      · have hw : w < k := by omega
        by_cases hd : d = 0
        · subst hd
          rw [PhiAt0_zero_d hw, PhiAt0_zero_d hw]; exact h w (le_of_lt hw)
        · have hd1 : 1 ≤ d := by omega
          rw [PhiAt0_eq_max hw hd1, PhiAt0_eq_max hw hd1]
          refine maxOverRange_le ?_ ?_
          · refine le_trans ?_ (le_maxOverRange_init _ _ _)
            exact PhiCap_mono_phi hq (k - w) d fun t _ => h (min k (w + t)) (min_le_left _ _)
          · intro u hu
            refine le_trans ?_ (le_maxOverRange hu _ _)
            refine maxOverIcc1_le hd1 fun c0 hc01 hc0d => ?_
            refine le_trans ?_ (le_maxOverIcc1 hc01 hc0d _)
            refine add_le_add (otherFibers_mono_phi hq (q - 1) k u (d - c0) (by omega) h) ?_
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
            have hmin : 1 ≤ min c0 (w - u) := by omega
            refine maxOverIcc1_le hmin fun c hc1 hcm => ?_
            refine le_trans ?_ (le_maxOverIcc1 hc1 hcm _)
            simp only [hc1, ↓reduceIte]
            exact ih (k - (u + c)) (by omega) _ _ fun t _ => h (min k (u + c + t)) (min_le_left _ _)

lemma PhiAt0_congr {q : ℕ} (hq : 0 < q) (k d w : ℕ) {φ ψ : ℕ → ℝ}
    (h : ∀ t ≤ k, φ t = ψ t) : PhiAt0 q k d w φ = PhiAt0 q k d w ψ :=
  le_antisymm (PhiAt0_mono_phi hq k d w fun t ht => le_of_eq (h t ht))
              (PhiAt0_mono_phi hq k d w fun t ht => le_of_eq (h t ht).symm)

lemma PhiAt0_const {q : ℕ} (hq : 2 ≤ q) (k d w : ℕ) (C : ℝ) :
    PhiAt0 q k d w (fun _ => C) = C := by
  have hqpos : 0 < q := by omega
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
  induction k using Nat.strong_induction_on generalizing d w with
  | _ k ih =>
      by_cases hwk : k ≤ w
      · rw [PhiAt0_of_ge hwk]
      · have hw : w < k := by omega
        by_cases hd : d = 0
        · subst hd; rw [PhiAt0_zero_d hw]
        · have hd1 : 1 ≤ d := by omega
          rw [PhiAt0_eq_max hw hd1]
          have hcap : PhiCap q (k - w) d (fun _ => C) = C := by
            apply le_antisymm
            · exact le_trans (PhiCap_le_Phi q (k - w) d _) (le_of_eq (Phi_const hqpos _ _ C))
            · cases hk' : k - w with
              | zero => rw [PhiCap_zero]
              | succ m =>
                  rw [PhiCap_succ]
                  have := bestGain_nonneg (q - 1) d (fun c => if c = 0 then 0 else
                    Phi q (m + 1 - c) c (fun _ => C) - C)
                  linarith [div_nonneg this (Nat.cast_nonneg q)]
          apply le_antisymm
          · refine maxOverRange_le (le_of_eq hcap) fun u hu => ?_
            refine maxOverIcc1_le hd1 fun c0 hc01 hc0d => ?_
            rw [otherFibers_const hqpos]
            have hvc : valCon q k u c0 w (fun _ => C) ≤ C := by
              refine maxOverIcc1_le (by omega) fun c hc1 hcm => ?_
              simp only [hc1, ↓reduceIte]
              exact le_of_eq (ih (k - (u + c)) (by omega) _ _)
            have hdiv := div_le_div_of_nonneg_right hvc (Nat.cast_nonneg q)
            have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            rw [hcast]
            have halg : ((q : ℝ) - 1) / (q : ℝ) * C + C / (q : ℝ) = C := by
              field_simp [hq0]; ring
            linarith
          · conv_lhs => rw [← hcap]
            exact le_maxOverRange_init _ _ _

lemma PhiAt0_le_top {q : ℕ} (hq : 2 ≤ q) (k d w : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    PhiAt0 q k d w φ ≤ φ k := by
  calc
    PhiAt0 q k d w φ ≤ PhiAt0 q k d w (fun _ => φ k) :=
      PhiAt0_mono_phi (by omega) k d w (fun t ht => hmono ht)
    _ = φ k := PhiAt0_const hq k d w (φ k)

lemma le_PhiAt0_base {q : ℕ} (hq : 2 ≤ q) (k d w : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    φ (min k w) ≤ PhiAt0 q k d w φ := by
  by_cases hwk : k ≤ w
  · rw [Nat.min_eq_left hwk, PhiAt0_of_ge hwk]
  · have hw : w < k := by omega
    rw [Nat.min_eq_right (le_of_lt hw)]
    by_cases hd : d = 0
    · subst hd; rw [PhiAt0_zero_d hw]
    · rw [PhiAt0_eq_max hw (by omega)]
      refine le_trans ?_ (le_maxOverRange_init _ _ _)
      calc
        φ w = PhiCap q (k - w) d (fun _ => φ w) := by
              rw [← PhiAt0_zero_w_eq_PhiCap, PhiAt0_const hq]
        _ ≤ PhiCap q (k - w) d (fun t => φ (min k (w + t))) :=
              PhiCap_mono_phi (by omega) (k - w) d (fun t _ => hmono (by omega))

/-- **Key Monotonicity Lemma (`PhiAt0_mono_w`):**
For `2 ≤ q` and any monotone non-decreasing payoff `φ`, `PhiAt0 q k d w φ` is monotone
non-decreasing in the target valuation `w` at `0`! -/
theorem PhiAt0_mono_w {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    PhiAt0 q k d w₁ φ ≤ PhiAt0 q k d w₂ φ := by
  have hqpos : 0 < q := by omega
  induction k using Nat.strong_induction_on generalizing d w₁ w₂ φ with
  | _ k ih =>
      by_cases h₂ : k ≤ w₂
      · rw [PhiAt0_of_ge h₂]
        exact PhiAt0_le_top hq k d w₁ hmono
      · have hw₂ : w₂ < k := by omega
        have hw₁ : w₁ < k := by omega
        by_cases hd : d = 0
        · subst hd
          rw [PhiAt0_zero_d hw₁, PhiAt0_zero_d hw₂]
          exact hmono hw
        · have hd1 : 1 ≤ d := by omega
          rw [PhiAt0_eq_max hw₁ hd1, PhiAt0_eq_max hw₂ hd1]
          refine maxOverRange_le ?_ ?_
          · refine le_trans ?_ (le_maxOverRange_init _ _ _)
            have hsplit : k - w₁ = (k - w₂) + (w₂ - w₁) := by omega
            rw [hsplit]
            refine le_trans (PhiCap_depth_shift_le hqpos (k - w₂) (w₂ - w₁) d
              (fun a b hab => hmono (by omega))) ?_
            exact PhiCap_mono_phi hqpos (k - w₂) d fun t _ => hmono (by omega)
          · intro u hu
            have hu₂ : u < w₂ := by omega
            refine le_trans ?_ (le_maxOverRange hu₂ _ _)
            refine maxOverIcc1_le hd1 fun c0 hc01 hc0d => ?_
            refine le_trans ?_ (le_maxOverIcc1 hc01 hc0d _)
            refine add_le_add le_rfl ?_
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
            refine maxOverIcc1_le (by omega) fun c hc1 hcm => ?_
            refine le_trans ?_ (le_maxOverIcc1 hc1 (by omega : c ≤ min c0 (w₂ - u)) _)
            simp only [hc1, ↓reduceIte]
            exact ih (k - (u + c)) (by omega) _ (by omega : w₁ - (u + c) ≤ w₂ - (u + c))
              (fun a b hab => hmono (by omega))

lemma valCon_mono_w {q : ℕ} (hq : 2 ≤ q) (k u c0 : ℕ) (hc0 : 1 ≤ c0)
    {w₁ w₂ : ℕ} (hu₁ : u < w₁) (hw : w₁ ≤ w₂) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    valCon q k u c0 w₁ φ ≤ valCon q k u c0 w₂ φ := by
  unfold valCon
  refine maxOverIcc1_le (by omega) fun c hc1 hcm => ?_
  refine le_trans ?_ (le_maxOverIcc1 hc1 (by omega : c ≤ min c0 (w₂ - u)) _)
  simp only [hc1, ↓reduceIte]
  exact PhiAt0_mono_w hq _ _ (by omega) (fun a b hab => hmono (by omega))

lemma valCon_mono_phi {q : ℕ} (hq : 0 < q) (k u c0 w : ℕ) (hc0 : 1 ≤ c0) (hu : u < w)
    {φ ψ : ℕ → ℝ} (h : ∀ t ≤ k, φ t ≤ ψ t) :
    valCon q k u c0 w φ ≤ valCon q k u c0 w ψ := by
  unfold valCon
  refine maxOverIcc1_le (by omega) fun c hc1 hcm => ?_
  refine le_trans ?_ (le_maxOverIcc1 hc1 hcm _)
  simp only [hc1, ↓reduceIte]
  exact PhiAt0_mono_phi hq _ _ _ fun t _ => h (min k (u + c + t)) (min_le_left _ _)

lemma valCon_le_top {q : ℕ} (hq : 2 ≤ q) (k u c0 w : ℕ) (hc0 : 1 ≤ c0) (hu : u < w)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    valCon q k u c0 w φ ≤ φ k := by
  unfold valCon
  refine maxOverIcc1_le (by omega) fun c hc1 hcm => ?_
  simp only [hc1, ↓reduceIte]
  refine le_trans (PhiAt0_le_top hq _ _ _ (fun a b hab => hmono (by omega))) ?_
  exact hmono (min_le_left _ _)

/-- Shifting the content baseline up by `u ≤ w < k` restricts the allowed drops in `PhiAt0`
to `[u, w]`, so `PhiAt0 q (k - u) d (w - u) (shift φ u) ≤ PhiAt0 q k d w φ`. -/
lemma PhiAt0_shift_le {q : ℕ} (hq : 0 < q) {k d u w : ℕ} (huw : u ≤ w) (hwk : w < k)
    (φ : ℕ → ℝ) :
    PhiAt0 q (k - u) d (w - u) (fun t => φ (min k (u + t))) ≤ PhiAt0 q k d w φ := by
  have hw_sub : w - u < k - u := by omega
  by_cases hd : d = 0
  · subst hd
    rw [PhiAt0_zero_d hw_sub, PhiAt0_zero_d hwk]
    have hmin : min k (u + (w - u)) = w := by omega
    rw [hmin]
  · have hd1 : 1 ≤ d := by omega
    rw [PhiAt0_eq_max hw_sub hd1, PhiAt0_eq_max hwk hd1]
    refine maxOverRange_le ?_ ?_
    · refine le_trans ?_ (le_maxOverRange_init _ _ _)
      have hsub : k - u - (w - u) = k - w := by omega
      rw [hsub]
      refine PhiCap_mono_phi hq (k - w) d fun t _ => ?_
      have hmin : min k (u + min (k - u) (w - u + t)) = min k (w + t) := by omega
      rw [hmin]
    · intro u' hu'
      have hu_tot : u + u' < w := by omega
      refine le_trans ?_ (le_maxOverRange hu_tot _ _)
      refine maxOverIcc1_le hd1 fun c0 hc01 hc0d => ?_
      refine le_trans ?_ (le_maxOverIcc1 hc01 hc0d _)
      have hoth : otherFibers q (q - 1) (k - u) u' (d - c0) (fun t => φ (min k (u + t))) =
          otherFibers q (q - 1) k (u + u') (d - c0) φ := by
        unfold otherFibers
        dsimp only
        have hmin0 : min k (u + u') = u + u' := by omega
        rw [hmin0]
        congr 2
        congr 1
        funext c
        split_ifs with hc0
        · rfl
        · congr 1
          have hsub : k - u - (u' + c) = k - (u + u' + c) := by omega
          rw [hsub]
          refine Phi_congr hq _ _ fun t _ => ?_
          congr 1; omega
      have hvc : valCon q (k - u) u' c0 (w - u) (fun t => φ (min k (u + t))) =
          valCon q k (u + u') c0 w φ := by
        unfold valCon maxOverIcc1
        have hsubw : w - u - u' = w - (u + u') := by omega
        rw [hsubw]
        have hterm : ∀ c, 1 ≤ c →
            (if 1 ≤ c then
              PhiAt0 q (k - u - (u' + c)) (if c = c0 then c0 else c - 1) (w - u - (u' + c))
                (fun t => φ (min k (u + min (k - u) (u' + c + t))))
             else φ (min k (u + 0))) =
            (if 1 ≤ c then
              PhiAt0 q (k - (u + u' + c)) (if c = c0 then c0 else c - 1) (w - (u + u' + c))
                (fun t => φ (min k (u + u' + c + t)))
             else φ 0) := by
          intro c hc1
          simp only [hc1, ↓reduceIte]
          have hsub1 : k - u - (u' + c) = k - (u + u' + c) := by omega
          have hsub2 : w - u - (u' + c) = w - (u + u' + c) := by omega
          rw [hsub1, hsub2]
          refine PhiAt0_congr hq _ _ _ fun t _ => ?_
          congr 1; omega
        have hcongr : ∀ (n : ℕ) (i₁ i₂ : ℝ) (f₁ f₂ : ℕ → ℝ),
            i₁ = i₂ → (∀ c, 1 ≤ c → c ≤ n → f₁ c = f₂ c) →
            maxOverIcc n i₁ f₁ = maxOverIcc n i₂ f₂ := by
          intro n i₁ i₂ f₁ f₂ hi hf
          induction n with
          | zero => exact hi
          | succ n ihn =>
              unfold maxOverIcc
              rw [ihn (fun c hc1 hcn => hf c hc1 (by omega)), hf (n + 1) (by omega) le_rfl]
        exact hcongr _ _ _ _ _ (hterm 1 le_rfl) (fun c hc1 _ => hterm c hc1)
      rw [hoth, hvc]

/-- Exact all-degree single-round Sumcheck DP `PhiSum q k d v0 φ`:
equals `max E_{r ∼ R}[φ (min k (val (e r)))]` over ALL polynomials `e ∈ R[X]` with
`deg e ≤ d` and `min k (val (e 0 + e 1)) = v0` (for `1 ≤ d`). -/
noncomputable def PhiSum (q k d v0 : ℕ) (φ : ℕ → ℝ) : ℝ :=
  if k ≤ v0 then φ k
  else if d = 0 then φ v0
  else
    maxOverRange v0
      (PhiCap q (k - v0) d (fun t => φ (min k (v0 + t))))
      (fun u =>
        maxOverIcc d (φ u) (fun c0 =>
          maxOverIcc (d - c0) (φ u) (fun c1 =>
            otherFibers q (q - 2) k u (d - c0 - c1) φ +
              (Phi q (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) +
                valCon q k u c1 v0 φ) / (q : ℝ))))

lemma PhiSum_of_ge {q k d v0 : ℕ} (hv : k ≤ v0) (φ : ℕ → ℝ) : PhiSum q k d v0 φ = φ k := by
  simp [PhiSum, hv]

lemma PhiSum_eq_max {q k d v0 : ℕ} (hv : v0 < k) (hd : 1 ≤ d) (φ : ℕ → ℝ) :
    PhiSum q k d v0 φ =
      maxOverRange v0
        (PhiCap q (k - v0) d (fun t => φ (min k (v0 + t))))
        (fun u =>
          maxOverIcc d (φ u) (fun c0 =>
            maxOverIcc (d - c0) (φ u) (fun c1 =>
              otherFibers q (q - 2) k u (d - c0 - c1) φ +
                (Phi q (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) +
                  valCon q k u c1 v0 φ) / (q : ℝ)))) := by
  unfold PhiSum
  have hnot : ¬ k ≤ v0 := by omega
  have hd0 : d ≠ 0 := by omega
  simp [hnot, hd0]

lemma PhiCap_le_PhiSum {q k d v0 : ℕ} (hv : v0 < k) (hd : 1 ≤ d) (φ : ℕ → ℝ) :
    PhiCap q (k - v0) d (fun t => φ (min k (v0 + t))) ≤ PhiSum q k d v0 φ := by
  rw [PhiSum_eq_max hv hd]
  exact le_maxOverRange_init _ _ _

lemma PhiSum_mono_phi {q : ℕ} (hq : 0 < q) (k d v0 : ℕ) {φ ψ : ℕ → ℝ}
    (h : ∀ t ≤ k, φ t ≤ ψ t) : PhiSum q k d v0 φ ≤ PhiSum q k d v0 ψ := by
  by_cases hvk : k ≤ v0
  · rw [PhiSum_of_ge hvk, PhiSum_of_ge hvk]; exact h k le_rfl
  · have hv : v0 < k := by omega
    by_cases hd : d = 0
    · subst hd; simp [PhiSum, hvk]; exact h v0 (le_of_lt hv)
    · have hd1 : 1 ≤ d := by omega
      rw [PhiSum_eq_max hv hd1, PhiSum_eq_max hv hd1]
      refine maxOverRange_le ?_ ?_
      · refine le_trans ?_ (le_maxOverRange_init _ _ _)
        exact PhiCap_mono_phi hq (k - v0) d fun t _ => h (min k (v0 + t)) (min_le_left _ _)
      · intro u hu
        refine le_trans ?_ (le_maxOverRange hu _ _)
        refine maxOverIcc_le (le_trans (h u (by omega)) (le_maxOverIcc_init _ _ _))
          fun c0 hc01 hc0d => ?_
        refine le_trans ?_ (le_maxOverIcc hc01 hc0d _ _)
        refine maxOverIcc_le (le_trans (h u (by omega)) (le_maxOverIcc_init _ _ _))
          fun c1 hc11 hc1d => ?_
        refine le_trans ?_ (le_maxOverIcc hc11 hc1d _ _)
        refine add_le_add (otherFibers_mono_phi hq (q - 2) k u (d - c0 - c1) (by omega) h) ?_
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
        exact add_le_add
          (Phi_mono_phi hq _ _ fun t _ => h (min k (u + c0 + t)) (min_le_left _ _))
          (valCon_mono_phi hq k u c1 v0 hc11 hu h)

lemma PhiSum_const {q : ℕ} (hq : 2 ≤ q) (k d v0 : ℕ) (C : ℝ) :
    PhiSum q k d v0 (fun _ => C) = C := by
  have hqpos : 0 < q := by omega
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
  by_cases hvk : k ≤ v0
  · rw [PhiSum_of_ge hvk]
  · have hv : v0 < k := by omega
    by_cases hd : d = 0
    · subst hd; simp [PhiSum, hvk]
    · have hd1 : 1 ≤ d := by omega
      rw [PhiSum_eq_max hv hd1]
      have hcap : PhiCap q (k - v0) d (fun _ => C) = C := by
        rw [← PhiAt0_zero_w_eq_PhiCap, PhiAt0_const hq]
      apply le_antisymm
      · refine maxOverRange_le (le_of_eq hcap) fun u hu => ?_
        refine maxOverIcc_le le_rfl fun c0 hc01 hc0d => ?_
        refine maxOverIcc_le le_rfl fun c1 hc11 hc1d => ?_
        rw [otherFibers_const hqpos, Phi_const hqpos]
        have hvc : valCon q k u c1 v0 (fun _ => C) ≤ C := valCon_le_top hq k u c1 v0 hc11 hu (fun _ _ _ => le_rfl)
        have hcast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
          rw [Nat.cast_sub hq, Nat.cast_ofNat]
        rw [hcast]
        have hdiv : (C + valCon q k u c1 v0 (fun _ => C)) / (q : ℝ) ≤ (C + C) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg q)
        have halg : ((q : ℝ) - 2) / (q : ℝ) * C + (C + C) / (q : ℝ) = C := by
          field_simp [hq0]; ring
        linarith
      · conv_lhs => rw [← hcap]
        exact le_maxOverRange_init _ _ _

lemma PhiSum_le_top {q : ℕ} (hq : 2 ≤ q) (k d v0 : ℕ) {φ : ℕ → ℝ} (hmono : Monotone φ) :
    PhiSum q k d v0 φ ≤ φ k := by
  calc
    PhiSum q k d v0 φ ≤ PhiSum q k d v0 (fun _ => φ k) :=
      PhiSum_mono_phi (by omega) k d v0 (fun t ht => hmono ht)
    _ = φ k := PhiSum_const hq k d v0 (φ k)

lemma PhiSum_mono_v0 {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) {v₁ v₂ : ℕ} (hv : v₁ ≤ v₂)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    PhiSum q k d v₁ φ ≤ PhiSum q k d v₂ φ := by
  have hqpos : 0 < q := by omega
  by_cases h₂ : k ≤ v₂
  · rw [PhiSum_of_ge h₂]; exact PhiSum_le_top hq k d v₁ hmono
  · have hv₂ : v₂ < k := by omega
    have hv₁ : v₁ < k := by omega
    by_cases hd : d = 0
    · subst hd
      have hnot₁ : ¬ k ≤ v₁ := by omega
      simp [PhiSum, hnot₁, h₂]
      exact hmono hv
    · have hd1 : 1 ≤ d := by omega
      rw [PhiSum_eq_max hv₁ hd1, PhiSum_eq_max hv₂ hd1]
      refine maxOverRange_le ?_ ?_
      · refine le_trans ?_ (le_maxOverRange_init _ _ _)
        have hsplit : k - v₁ = (k - v₂) + (v₂ - v₁) := by omega
        rw [hsplit]
        refine le_trans (PhiCap_depth_shift_le hqpos (k - v₂) (v₂ - v₁) d
          (fun a b hab => hmono (by omega))) ?_
        exact PhiCap_mono_phi hqpos (k - v₂) d fun t _ => hmono (by omega)
      · intro u hu
        have hu₂ : u < v₂ := by omega
        refine le_trans ?_ (le_maxOverRange hu₂ _ _)
        refine maxOverIcc_le (le_maxOverIcc_init _ _ _) fun c0 hc01 hc0d => ?_
        refine le_trans ?_ (le_maxOverIcc hc01 hc0d _ _)
        refine maxOverIcc_le (le_maxOverIcc_init _ _ _) fun c1 hc11 hc1d => ?_
        refine le_trans ?_ (le_maxOverIcc hc11 hc1d _ _)
        refine add_le_add le_rfl ?_
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
        exact add_le_add le_rfl (valCon_mono_w hq k u c1 hc11 hu hv hmono)

/-- **Exact All-Degree Multi-Round Adaptive Sumcheck DP `W_exact`:**
Computes the exact optimal winning probability `maxWinProb R ds Δ` for EVERY finite chain ring `R`
and EVERY degree schedule `ds` (`∀ d ∈ ds, 1 ≤ d`), including the valuation-dropping phase `d_i > q`. -/
noncomputable def W_exact (q k : ℕ) : List ℕ → ℕ → ℝ
  | [], v => if k ≤ v then 1 else 0
  | d :: ds, v =>
      if k ≤ v then 1
      else PhiSum q k d v (fun t => W_exact q k ds t)

lemma W_exact_nonneg {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    0 ≤ W_exact q k ds v := by
  induction ds generalizing v with
  | nil => unfold W_exact; split_ifs <;> norm_num
  | cons d ds ih =>
      unfold W_exact
      split_ifs
      · norm_num
      · calc
          (0 : ℝ) = PhiSum q k d v (fun _ => 0) := (PhiSum_const hq k d v 0).symm
          _ ≤ PhiSum q k d v (fun t => W_exact q k ds t) :=
              PhiSum_mono_phi (by omega) k d v (fun t _ => ih t)

lemma W_exact_le_one {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    W_exact q k ds v ≤ 1 := by
  induction ds generalizing v with
  | nil => unfold W_exact; split_ifs <;> norm_num
  | cons d ds ih =>
      unfold W_exact
      split_ifs
      · exact le_rfl
      · calc
          PhiSum q k d v (fun t => W_exact q k ds t)
              ≤ PhiSum q k d v (fun _ => 1) :=
                PhiSum_mono_phi (by omega) k d v (fun t _ => ih t)
          _ = 1 := PhiSum_const hq k d v 1

lemma W_exact_monotone {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (ds : List ℕ) :
    Monotone (W_exact q k ds) := by
  induction ds with
  | nil =>
      intro v₁ v₂ hv
      unfold W_exact
      split_ifs <;> norm_num
      omega
  | cons d ds ih =>
      intro v₁ v₂ hv
      unfold W_exact
      by_cases h₂ : k ≤ v₂
      · simp only [h₂, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · calc
            PhiSum q k d v₁ (fun t => W_exact q k ds t)
                ≤ PhiSum q k d v₁ (fun _ => 1) :=
                  PhiSum_mono_phi (by omega) k d v₁ (fun t _ => W_exact_le_one hq k ds t)
            _ = 1 := PhiSum_const hq k d v₁ 1
      · have h₁ : ¬ k ≤ v₁ := by omega
        simp only [h₁, h₂, ↓reduceIte]
        exact PhiSum_mono_v0 hq k d hv ih

lemma W_exact_of_ge {q k : ℕ} (ds : List ℕ) {v : ℕ} (hv : k ≤ v) :
    W_exact q k ds v = 1 := by
  cases ds <;> simp [W_exact, hv]

lemma W_cap_le_W_exact {q : ℕ} (hq : 2 ≤ q) (k : ℕ) {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d) (v : ℕ) :
    W_cap q k ds v ≤ W_exact q k ds v := by
  induction ds generalizing v with
  | nil => exact le_rfl
  | cons d ds ih =>
      have hd1 : 1 ≤ d := hds d (by simp)
      have hds' : ∀ x ∈ ds, 1 ≤ x := fun x hx => hds x (by simp [hx])
      unfold W_cap W_exact
      split_ifs with hkv
      · exact le_rfl
      · have hv : v < k := by omega
        calc
          PhiCap q (k - v) d (fun t => W_cap q k ds (v + t))
              ≤ PhiCap q (k - v) d (fun t => W_exact q k ds (min k (v + t))) := by
                refine PhiCap_mono_phi (by omega) (k - v) d fun t ht => ?_
                have hmin : min k (v + t) = v + t := by omega
                rw [hmin]
                exact ih hds' (v + t)
          _ ≤ PhiSum q k d v (fun t => W_exact q k ds t) := PhiCap_le_PhiSum hv hd1 _

/-! ## Exact Single-Round Upper & Lower Bounds over Any `FiniteChainRing R` -/

section ChainRingAllDegree

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]

open FiniteChainRing

/-- Helper: increasing branch multiplicity from `c` to `c0` never decreases the free fiber bound. -/
private lemma Phi_branch_le_of_le {q : ℕ} (hq : 0 < q) {k u c c0 : ℕ} (hcc0 : c ≤ c0)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t))) ≤
      Phi q (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) := by
  by_cases hge : k ≤ u + c0
  · have h0 : k - (u + c0) = 0 := by omega
    rw [h0, Phi_zero]
    have hmin : min k (u + c0 + 0) = k := by omega
    rw [hmin]
    calc
      Phi q (k - (u + c)) c (fun t => φ (min k (u + c + t)))
          ≤ φ (min k (u + c + (k - (u + c)))) :=
            Phi_le_top hq _ _ (fun a b hab => hmono (by omega))
      _ ≤ φ k := hmono (min_le_left _ _)
  · have hsplit : k - (u + c) = (k - (u + c0)) + (c0 - c) := by omega
    rw [hsplit]
    calc
      Phi q ((k - (u + c0)) + (c0 - c)) c (fun t => φ (min k (u + c + t)))
          ≤ Phi q (k - (u + c0)) c (fun t => φ (min k (u + c + (t + (c0 - c))))) :=
            Phi_depth_shift_le hq (k - (u + c0)) (c0 - c) c (fun a b hab => hmono (by omega))
      _ ≤ Phi q (k - (u + c0)) c (fun t => φ (min k (u + c0 + t))) :=
            Phi_mono_phi hq _ _ fun t _ => hmono (by omega)
      _ ≤ Phi q (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) :=
            Phi_mono_d q _ hcc0 _

/-- Helper: sum of root multiplicities over a subset `S'` of roots of `redPoly f` excluding a
set of distinguished roots is bounded by `deg (redPoly f)` minus their multiplicities. -/
private lemma sum_rootMult_erase {p : (F (R := R))[X]} (hp : p ≠ 0) (α₀ : F (R := R)) :
    p.rootMultiplicity α₀ +
      ∑ α ∈ (Finset.univ.filter (fun α : F (R := R) => p.IsRoot α)).erase α₀,
        p.rootMultiplicity α ≤ p.natDegree := by
  by_cases h0 : p.IsRoot α₀
  · have hmem : α₀ ∈ Finset.univ.filter (fun α : F (R := R) => p.IsRoot α) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
    rw [Finset.add_sum_erase (Finset.univ.filter (fun α : F (R := R) => p.IsRoot α))
        (fun α => p.rootMultiplicity α) hmem]
    exact sum_rootMultiplicity_le_natDegree hp
  · have hmult0 : p.rootMultiplicity α₀ = 0 := Polynomial.rootMultiplicity_eq_zero h0
    rw [hmult0, zero_add]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Nat.zero_le _)) (sum_rootMultiplicity_le_natDegree hp)

/-- Helper: non-special fibers of a primitive polynomial `f` (excluding `Excl ⊆ F` with
`|F \ Excl| = sMax`) contribute at most `otherFibers (q R) sMax k u rem φ` when scaled by `π^u`
and the remaining root multiplicities sum to `≤ rem`. -/
private lemma non_excl_fibers_le_otherFibers
    {k u rem : ℕ} (hk : k ≤ len (R := R)) (huk : u < k)
    {f : R[X]} (hf : IsPrimitive f)
    {Excl : Finset (F (R := R))}
    (hrem : ∑ α ∈ (Finset.univ \ Excl).filter (fun α : F (R := R) => (redPoly f).IsRoot α),
      (redPoly f).rootMultiplicity α ≤ rem)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    ∑ α ∈ Finset.univ \ Excl,
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) ≤
      otherFibers (q R) (Finset.univ \ Excl).card k u rem φ := by
  have hqpos : 0 < q R := q_pos (R := R)
  have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  set Rest : Finset (F (R := R)) := Finset.univ \ Excl
  set S : Finset (F (R := R)) := Rest.filter (fun α : F (R := R) => (redPoly f).IsRoot α)
  set T : Finset (F (R := R)) := Rest.filter (fun α : F (R := R) => ¬ (redPoly f).IsRoot α)
  have hsplit : ∑ α ∈ Rest,
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) =
      (∑ α ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)) +
      (∑ α ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Rest
      (fun α : F (R := R) => (redPoly f).IsRoot α)
      (fun α => (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ))).symm
    exact h1.trans (add_comm _ _)
  rw [hsplit]
  have hT_eq : ∀ α ∈ T,
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) = φ u / (q R : ℝ) := by
    intro α hα
    have hnotroot : (redPoly f).eval α ≠ 0 := (Finset.mem_filter.1 hα).2
    have hval0 : ∀ r ∈ Finset.univ.filter (fun r : R => red r = α),
        min k (u + val (f.eval r)) = u := by
      intro r hr
      have hred_r : red r = α := (Finset.mem_filter.1 hr).2
      have hred_fr : red (f.eval r) ≠ 0 := by
        have hev : red (f.eval r) = (redPoly f).eval (red r) :=
          (Polynomial.eval_map_apply red r).symm
        rw [hev, hred_r]
        exact hnotroot
      rw [val_eq_zero_iff_red_ne_zero.2 hred_fr, add_zero, Nat.min_eq_right (le_of_lt huk)]
    have hcard := card_fiber_mul_q (R := R) α
    have hfib_ne : ((Finset.univ.filter (fun r : R => red r = α)).card : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hcard; linarith
    calc
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
          φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)
          = (∑ _r ∈ Finset.univ.filter (fun r : R => red r = α), φ u) / (Fintype.card R : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun r hr => by rw [hval0 r hr]
      _ = ((Finset.univ.filter (fun r : R => red r = α)).card : ℝ) * φ u / (Fintype.card R : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = φ u / (q R : ℝ) := by rw [← hcard]; field_simp [hq0, hfib_ne]
  have hS_step : ∀ α ∈ S,
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ (redPoly f).rootMultiplicity α ∧
        (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
          φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) ≤
        Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))) / (q R : ℝ) := by
    intro α hα
    have hroot : (redPoly f).IsRoot α := (Finset.mem_filter.1 hα).2
    obtain ⟨a, ha⟩ := red_surjective (R := R) α
    obtain ⟨c, hc1, hck, hcm, hcase⟩ :=
      hensel_hasse_factorization hf (by omega : 1 ≤ k - u) (by omega : k - u ≤ len (R := R)) hroot ha
    refine ⟨c, hc1, hcm, ?_⟩
    rw [avg_fiber_eq_shift_avg ha]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
    rcases hcase with ⟨hck_eq, hge⟩ | ⟨hclt, G, hG_prim, hG_deg, hG_eval⟩
    · have hsub0 : k - (u + c) = 0 := by omega
      rw [hsub0, Phi_zero]
      have hconst : ∀ y : R,
          φ (min k (u + val (f.eval (a + (π (R := R)) * y)))) = φ (min k (u + c + 0)) := by
        intro y; have := hge y; congr 1; omega
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
    · have hrew : ∀ y : R,
          min k (u + val (f.eval (a + (π (R := R)) * y))) =
          min k (u + c + min (k - (u + c)) (val (G.eval y))) := by
        intro y
        rw [hG_eval y, val_pow_π_mul]
        omega
      simp_rw [hrew]
      exact hensel_expectation_le_Phi (k := k - (u + c)) (d := c) (by omega) hG_prim hG_deg
        (φ := fun t => φ (min k (u + c + t))) (fun a b hab => hmono (by omega))
  let cFun : F (R := R) → ℕ := fun α => if hα : α ∈ S then Classical.choose (hS_step α hα) else 1
  have hc_spec : ∀ α (hα : α ∈ S),
      1 ≤ cFun α ∧ cFun α ≤ (redPoly f).rootMultiplicity α ∧
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) ≤
      Phi (q R) (k - (u + cFun α)) (cFun α) (fun t => φ (min k (u + cFun α + t))) / (q R : ℝ) := by
    intro α hα
    simp only [cFun, hα, ↓reduceDIte]
    exact Classical.choose_spec (hS_step α hα)
  have hT_sum : (∑ α ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
      φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)) =
      (T.card : ℝ) * (φ u / (q R : ℝ)) := by
    rw [Finset.sum_congr rfl hT_eq, Finset.sum_const, nsmul_eq_mul]
  have hST_card : S.card + T.card = Rest.card := by
    have h1 := Finset.sum_filter_add_sum_filter_not Rest
      (fun α => (redPoly f).IsRoot α) (fun _ => (1 : ℕ))
    simpa [S, T] using h1
  have hS_sum_le :
      (∑ α ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
        φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)) ≤
      (∑ α ∈ S, Phi (q R) (k - (u + cFun α)) (cFun α)
        (fun t => φ (min k (u + cFun α + t)))) / (q R : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun α hα => ?_
    rw [← div_eq_mul_inv]
    exact (hc_spec α hα).2.2
  have hsum_c : ∑ α ∈ S, cFun α ≤ rem := by
    calc
      ∑ α ∈ S, cFun α ≤ ∑ α ∈ S, (redPoly f).rootMultiplicity α :=
        Finset.sum_le_sum fun α hα => (hc_spec α hα).2.1
      _ ≤ rem := hrem
  have hS_card_le : S.card ≤ Rest.card := Finset.card_filter_le _ _
  have hgain_le := sum_gain_le_bestGain (S := S) (c := cFun) (s := Rest.card) (d := rem)
    (gain := fun c => if c = 0 then 0 else
      Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u)
    hS_card_le (fun α hα => (hc_spec α hα).1) hsum_c
  have hgain_rew :
      ∑ α ∈ S, (if cFun α = 0 then 0 else
        Phi (q R) (k - (u + cFun α)) (cFun α) (fun t => φ (min k (u + cFun α + t))) - φ u) =
      (∑ α ∈ S, Phi (q R) (k - (u + cFun α)) (cFun α)
        (fun t => φ (min k (u + cFun α + t)))) - (S.card : ℝ) * φ u := by
    have h1 : ∀ α ∈ S, (if cFun α = 0 then 0 else
        Phi (q R) (k - (u + cFun α)) (cFun α) (fun t => φ (min k (u + cFun α + t))) - φ u) =
        Phi (q R) (k - (u + cFun α)) (cFun α) (fun t => φ (min k (u + cFun α + t))) - φ u := by
      intro α hα
      have hc1 := (hc_spec α hα).1
      have hc0 : cFun α ≠ 0 := by omega
      simp [hc0]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hgain_rew] at hgain_le
  have hT_card_cast : (T.card : ℝ) = (Rest.card : ℝ) - (S.card : ℝ) := by
    have : (S.card : ℝ) + (T.card : ℝ) = (Rest.card : ℝ) := by exact_mod_cast hST_card
    linarith
  rw [hT_sum, hT_card_cast]
  unfold otherFibers
  have hdiv_le := div_le_div_of_nonneg_right hgain_le (Nat.cast_nonneg (q R))
  have halg : ((Rest.card : ℝ) - (S.card : ℝ)) * (φ u / (q R : ℝ)) +
      (∑ α ∈ S, Phi (q R) (k - (u + cFun α)) (cFun α)
        (fun t => φ (min k (u + cFun α + t)))) / (q R : ℝ) =
      ((Rest.card : ℝ) / (q R : ℝ)) * φ u +
      ((∑ α ∈ S, Phi (q R) (k - (u + cFun α)) (cFun α)
        (fun t => φ (min k (u + cFun α + t)))) - (S.card : ℝ) * φ u) / (q R : ℝ) := by
    field_simp [hq0]; ring
  linarith

/-- Primitive point-constrained upper bound at `a ∈ R` (generalizing `a = 0` and `a = 1`!):
for ANY primitive `f` with `(redPoly f).natDegree ≤ d` and `w = min k (val (f.eval a))`,
`E_{r ∼ R}[φ (min k (val (f r)))] ≤ PhiAt0 (q R) k d w φ`. -/
theorem expectation_at_point_prim_le_PhiAt0
    {k d : ℕ} (hk : k ≤ len (R := R))
    {a : R} {f : R[X]} (hf : IsPrimitive f) (hdeg : (redPoly f).natDegree ≤ d)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) ≤
      PhiAt0 (q R) k d (min k (val (f.eval a))) φ := by
  induction k using Nat.strong_induction_on generalizing d a f φ with
  | _ k ih =>
      have hqpos : 0 < q R := q_pos (R := R)
      have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
      set w := min k (val (f.eval a))
      by_cases hwk : k ≤ w
      · rw [PhiAt0_of_ge hwk]
        calc
          (∑ r : R, φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ)
              ≤ (∑ _r : R, φ k) / (Fintype.card R : ℝ) := by
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
                exact Finset.sum_le_sum fun r _ => hmono (min_le_left _ _)
          _ = φ k := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                    mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
      · have hw : w < k := by omega
        have hval_a : val (f.eval a) = w := by omega
        by_cases hw0 : w = 0
        · rw [hw0, PhiAt0_zero_w_eq_PhiCap]
          have hnotroot : ¬ (redPoly f).IsRoot (red a) := by
            intro hroot
            have hred : red (f.eval a) = 0 := by
              have := (Polynomial.eval_map_apply (p := f) red a).symm
              rw [this]; exact hroot
            have hval0 : val (f.eval a) = 0 := by omega
            exact (val_eq_zero_iff_red_ne_zero.1 hval0) hred
          have hroots : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card ≤ q R - 1 := by
            have hlt : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card < q R := by
              refine Finset.card_lt_card ?_
              rw [Finset.ssubset_univ_iff]
              intro hall
              have hmem : red a ∈ Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α) := by
                rw [hall]; exact Finset.mem_univ _
              exact hnotroot (Finset.mem_filter.1 hmem).2
            omega
          exact hensel_expectation_le_PhiWithCap (sMax := q R - 1) hk hf hdeg hroots hmono
        · have hw_pos : 1 ≤ w := by omega
          have hroot_a : (redPoly f).IsRoot (red a) := by
            change (redPoly f).eval (red a) = 0
            rw [redPoly, Polynomial.eval_map_apply]
            by_contra hne
            have := val_eq_zero_iff_red_ne_zero.2 hne
            omega
          set c0 := (redPoly f).rootMultiplicity (red a)
          have hc0_pos : 1 ≤ c0 := by
            have := (Polynomial.rootMultiplicity_pos hf).2 hroot_a; omega
          have hc0_le_d : c0 ≤ d := by
            have h1 := sum_rootMult_erase hf (red a)
            omega
          have hd1 : 1 ≤ d := by omega
          rw [PhiAt0_eq_max hw hd1]
          refine le_trans ?_ (le_maxOverRange (by omega : 0 < w) _ _)
          refine le_trans ?_ (le_maxOverIcc1 hc0_pos hc0_le_d _)
          rw [avg_eq_sum_fibers]
          set Excl : Finset (F (R := R)) := {red a}
          have hsplit : ∑ α : F (R := R),
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) =
              (∑ α ∈ Finset.univ \ Excl,
                (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                  φ (min k (0 + val (f.eval r)))) / (Fintype.card R : ℝ)) +
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = red a),
                φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) := by
            have hadd := Finset.add_sum_erase (Finset.univ : Finset (F (R := R)))
              (fun α => (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ)) (Finset.mem_univ (red a))
            have herase : (Finset.univ : Finset (F (R := R))).erase (red a) = Finset.univ \ Excl := by
              ext x; simp [Excl]
            rw [← hadd, herase, add_comm]
            simp only [zero_add]
          rw [hsplit]
          have hcard_rest : (Finset.univ \ Excl).card = q R - 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
          have hrem : ∑ α ∈ (Finset.univ \ Excl).filter (fun α : F (R := R) => (redPoly f).IsRoot α),
              (redPoly f).rootMultiplicity α ≤ d - c0 := by
            have hsub_eq : (Finset.univ \ Excl).filter (fun α : F (R := R) => (redPoly f).IsRoot α) =
                (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).erase (red a) := by
              ext x; simp [Excl, and_comm]
            rw [hsub_eq]
            have h1 := sum_rootMult_erase hf (red a)
            omega
          have hrest_le := non_excl_fibers_le_otherFibers (u := 0) (rem := d - c0) hk (by omega) hf hrem hmono
          rw [hcard_rest] at hrest_le
          -- Now bound the `red a` fiber using `hensel_hasse_factorization_strict`!
          have ha_fiber_le :
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = red a),
                φ (min k (val (f.eval r)))) / (Fintype.card R : ℝ) ≤
              valCon (q R) k 0 c0 w φ / (q R : ℝ) := by
            rw [avg_fiber_eq_shift_avg rfl]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
            obtain ⟨c, hc1, hck, hcm, hcase⟩ :=
              hensel_hasse_factorization_strict hf (by omega : 1 ≤ k) hk hroot_a rfl
            rcases hcase with ⟨rfl, hge⟩ | ⟨hclt, G, hG_prim, hG_deg, hG_eval⟩
            · exfalso
              have h0 := hge 0
              rw [mul_zero, add_zero] at h0
              omega
            · have hG0 : val (f.eval a) = min (len (R := R)) (c + val (G.eval 0)) := by
                have h0 := hG_eval 0
                rw [mul_zero, add_zero] at h0
                rw [h0, val_pow_π_mul]
              have hcw : c ≤ w := by omega
              have hval_G0 : min (k - (0 + c)) (val (G.eval 0)) = w - (0 + c) := by omega
              have hrew : ∀ y : R,
                  min k (val (f.eval (a + (π (R := R)) * y))) =
                  min k (0 + c + min (k - (0 + c)) (val (G.eval y))) := by
                intro y
                rw [hG_eval y, val_pow_π_mul]
                omega
              simp_rw [hrew]
              have hih := ih (k - (0 + c)) (by omega) (by omega) (a := 0) hG_prim hG_deg
                (φ := fun t => φ (min k (0 + c + t))) (fun x y hxy => hmono (by omega))
              rw [hval_G0] at hih
              refine le_trans hih ?_
              have hle_vc := le_maxOverIcc1 hc1 (by omega : c ≤ min c0 (w - 0))
                (fun c' => if 1 ≤ c' then
                  PhiAt0 (q R) (k - (0 + c')) (if c' = c0 then c0 else c' - 1) (w - (0 + c'))
                    (fun t => φ (min k (0 + c' + t))) else φ 0)
              simpa [valCon, hc1] using hle_vc
          exact add_le_add hrest_le ha_fiber_le

/-- General point-constrained upper bound (allowing arbitrary content `u ≤ w`):
for ANY polynomial `e : R[X]` with `e.natDegree ≤ d` and any point `a : R`,
`E_{r ∼ R}[φ (min k (val (e r)))] ≤ PhiAt0 (q R) k d (min k (val (e.eval a))) φ`. -/
theorem expectation_at_point_le_PhiAt0
    {k d : ℕ} (hk : k ≤ len (R := R))
    {a : R} {e : R[X]} (hdeg : e.natDegree ≤ d)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) ≤
      PhiAt0 (q R) k d (min k (val (e.eval a))) φ := by
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  set w := min k (val (e.eval a))
  by_cases hwk : k ≤ w
  · rw [PhiAt0_of_ge hwk]
    calc
      (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ)
          ≤ (∑ _r : R, φ k) / (Fintype.card R : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
            exact Finset.sum_le_sum fun r _ => hmono (min_le_left _ _)
      _ = φ k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
  · have hw : w < k := by omega
    have he_ne : e ≠ 0 := by
      intro h0; subst h0; dsimp [w] at hw; simp only [Polynomial.eval_zero, val_zero] at hw; omega
    obtain ⟨u, f, hu_lt, hf_prim, hf_deg, he_eq, hu_le⟩ := exists_content_factorization he_ne
    have huw : u ≤ w := by have := hu_le a; omega
    have hrew : ∀ r : R,
        min k (val (e.eval r)) = min k (u + min (k - u) (val (f.eval r))) := by
      intro r
      rw [he_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]
      omega
    have hval_fa : min (k - u) (val (f.eval a)) = w - u := by
      have := hrew a; omega
    simp_rw [hrew]
    have hprim := expectation_at_point_prim_le_PhiAt0 (k := k - u) (d := d) (a := a)
      (by omega) hf_prim (le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg))
      (φ := fun t => φ (min k (u + t))) (fun x y hxy => hmono (by omega))
    rw [hval_fa] at hprim
    exact le_trans hprim (PhiAt0_shift_le (q_pos (R := R)) huw hw φ)

/-- Helper: product of `henselLift (a j) L[j] (g j)` over distinct points `α j` avoiding a set of
points, giving degree `≤ L.sum`, unit values on points not in `image α`, and lower bounds on
every root fiber. -/
private lemma build_other_prod
    {L : List ℕ}
    (α : Fin L.length → F (R := R))
    (a : Fin L.length → R) (ha : ∀ j, red (a j) = α j)
    (g : Fin L.length → R[X])
    (hg_mon : ∀ j, (g j).Monic)
    (hg_deg : ∀ j, (g j).natDegree = L[j]) :
    let H : R[X] := ∏ j : Fin L.length, henselLift (a j) L[j] (g j)
    H.Monic ∧ H.natDegree = L.sum ∧
    (∀ x : R, (∀ j, red x ≠ α j) → IsUnit (H.eval x)) ∧
    (∀ j : Fin L.length, ∀ y : R,
      min (len (R := R)) (L[j] + val ((g j).eval y)) ≤ val (H.eval (a j + (π (R := R)) * y))) := by
  intro H
  let h : Fin L.length → R[X] := fun j => henselLift (a j) L[j] (g j)
  have hh_props : ∀ j, (h j).Monic ∧ (h j).natDegree = L[j] :=
    fun j => henselLift_monic_and_natDegree (hg_mon j) (hg_deg j)
  have h1 : ∀ (S : Finset (Fin L.length)),
      (∏ j ∈ S, h j).Monic ∧ (∏ j ∈ S, h j).natDegree = ∑ j ∈ S, L[j] := by
    intro S
    refine Finset.induction_on S (by simp [Polynomial.monic_one]) fun j S' hj ih => ?_
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine ⟨(hh_props j).1.mul ih.1, ?_⟩
    rw [(hh_props j).1.natDegree_mul ih.1, (hh_props j).2, ih.2]
  have hprod := h1 Finset.univ
  have hsum_fin : ∑ j : Fin L.length, L[j] = L.sum := Fin.sum_univ_getElem L
  refine ⟨hprod.1, hprod.2.trans hsum_fin, ?_, ?_⟩
  · intro x hx
    rw [isUnit_iff_red_ne_zero]
    have hredH : redPoly H = ∏ j : Fin L.length, (Polynomial.X - Polynomial.C (α j)) ^ L[j] := by
      dsimp [redPoly, H]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      have := redPoly_henselLift (a := a j) (hg_mon j) (hg_deg j)
      rw [ha j] at this; exact this
    have hev : red (H.eval x) = (redPoly H).eval (red x) :=
      (Polynomial.eval_map_apply (p := H) red x).symm
    rw [hev, hredH, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 (hx j))
  · intro j y
    have hsplit : H.eval (a j + (π (R := R)) * y) =
        (h j).eval (a j + (π (R := R)) * y) *
        ∏ i ∈ Finset.univ.erase j, (h i).eval (a j + (π (R := R)) * y) := by
      dsimp [H, h]
      rw [Polynomial.eval_prod]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit, val_mul]
    have hhj : (h j).eval (a j + (π (R := R)) * y) = (π (R := R)) ^ L[j] * (g j).eval y :=
      eval_henselLift_shift (le_of_eq (hg_deg j)) y
    rw [hhj, val_pow_π_mul]
    omega

/-- Helper: averaging `e` over `Rest = univ \ Excl` when `e = C (π^u) * P * H` with `H` from
`build_other_prod` achieves at least `otherFibers` evaluated at the list `L`. -/
private lemma avg_rest_ge_list
    {k u : ℕ} (hk : k ≤ len (R := R)) (huk : u < k) {φ : ℕ → ℝ} (hmono : Monotone φ)
    {Excl : Finset (F (R := R))}
    {L : List ℕ} (hpos : ∀ c ∈ L, 1 ≤ c)
    (α : Fin L.length → F (R := R)) (hα_inj : Function.Injective α)
    (hα_rest : ∀ j, α j ∈ Finset.univ \ Excl)
    (a : Fin L.length → R) (ha : ∀ j, red (a j) = α j)
    (g : Fin L.length → R[X])
    (hg_avg : ∀ j,
      (∑ y : R, φ (min k (u + L[j] + min (k - (u + L[j])) (val ((g j).eval y))))) /
        (Fintype.card R : ℝ) =
      Phi (q R) (k - (u + L[j])) L[j] (fun t => φ (min k (u + L[j] + t))))
    {e : R[X]}
    (he_ge_u : ∀ r : R, u ≤ val (e.eval r))
    (he_fiber : ∀ j : Fin L.length, ∀ y : R,
      min (len (R := R)) (u + L[j] + val ((g j).eval y)) ≤
        val (e.eval (a j + (π (R := R)) * y))) :
    (((Finset.univ \ Excl).card : ℝ) / (q R : ℝ)) * φ u +
      (L.map (fun c => if c = 0 then 0 else
        Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u)).sum / (q R : ℝ) ≤
    ∑ β ∈ Finset.univ \ Excl,
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
  have hqpos : 0 < q R := q_pos (R := R)
  have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  set Rest : Finset (F (R := R)) := Finset.univ \ Excl
  set S : Finset (F (R := R)) := Finset.univ.image α
  have hS_sub : S ⊆ Rest := by
    intro β hβ
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hβ
    exact hα_rest j
  set T : Finset (F (R := R)) := Rest \ S
  have hS_card : S.card = L.length := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin]
  have hT_card : (T.card : ℝ) = (Rest.card : ℝ) - (L.length : ℝ) := by
    have h1 : T.card = Rest.card - S.card := Finset.card_sdiff_of_subset hS_sub
    have hle : S.card ≤ Rest.card := Finset.card_le_card hS_sub
    rw [h1, hS_card]
    exact Nat.cast_sub (by rwa [← hS_card])
  have hsplit : ∑ β ∈ Rest,
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) =
      (∑ β ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ)) +
      (∑ β ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ)) := by
    have hunion : S ∪ T = Rest := Finset.union_sdiff_of_subset hS_sub
    have hdisj : Disjoint S T := disjoint_sdiff_self_right
    have h1 := Finset.sum_union hdisj (f := fun β : F (R := R) =>
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ))
    rw [hunion] at h1
    exact h1.trans (add_comm _ _)
  rw [hsplit]
  have hmap_rew : (L.map (fun c => if c = 0 then 0 else
      Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u)).sum =
      (L.map (fun c => Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))))).sum -
      (L.length : ℝ) * φ u := by
    have h1 : L.map (fun c => if c = 0 then 0 else
        Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u) =
        L.map (fun c => Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u) := by
      refine List.map_congr_left fun c hc => ?_
      have hc1 := hpos c hc
      have hc0 : c ≠ 0 := by omega
      simp [hc0]
    rw [h1]
    have hsub_sum : ∀ (M : List ℕ) (F : ℕ → ℝ) (base : ℝ),
        (M.map (fun c => F c - base)).sum = (M.map F).sum - (M.length : ℝ) * base := by
      intro M F base
      induction M with
      | nil => simp
      | cons c M' ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
    exact hsub_sum L _ _
  have hlhs_rew :
      ((Rest.card : ℝ) / (q R : ℝ)) * φ u +
        (L.map (fun c => if c = 0 then 0 else
          Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))) - φ u)).sum / (q R : ℝ) =
      (T.card : ℝ) * (φ u / (q R : ℝ)) +
        (L.map (fun c => Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))))).sum /
          (q R : ℝ) := by
    rw [hmap_rew, hT_card]
    field_simp [hq0]; ring
  rw [hlhs_rew]
  have hT_ge : (T.card : ℝ) * (φ u / (q R : ℝ)) ≤
      ∑ β ∈ T, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun β _ => ?_
    have hcard := card_fiber_mul_q (R := R) β
    have hfib_ne : ((Finset.univ.filter (fun r : R => red r = β)).card : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hcard; linarith
    calc
      φ u / (q R : ℝ)
          = ((Finset.univ.filter (fun r : R => red r = β)).card : ℝ) * φ u / (Fintype.card R : ℝ) := by
            rw [← hcard]; field_simp [hq0, hfib_ne]
      _ = (∑ _r ∈ Finset.univ.filter (fun r : R => red r = β), φ u) / (Fintype.card R : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
            φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
            refine Finset.sum_le_sum fun r _ => hmono ?_
            have := he_ge_u r; omega
  have hS_ge :
      (L.map (fun c => Phi (q R) (k - (u + c)) c (fun t => φ (min k (u + c + t))))).sum / (q R : ℝ) ≤
      ∑ β ∈ S, (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
    rw [Finset.sum_image (fun i _ j _ hij => hα_inj hij)]
    have hlist_fin : ∀ (M : List ℕ) (f : ℕ → ℝ), (M.map f).sum = ∑ j : Fin M.length, f M[j] := by
      intro M f
      induction M with
      | nil => simp
      | cons c M' ih =>
          simp only [List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.length_cons]
          rw [ih]; rfl
    rw [hlist_fin L, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← div_eq_mul_inv, avg_fiber_eq_shift_avg (ha j), ← hg_avg j]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
    refine Finset.sum_le_sum fun y _ => hmono ?_
    have := he_fiber j y
    omega
  exact add_le_add hT_ge hS_ge

/-- **Exact Constructive Lower Bound for `PhiAt0`:**
For ANY finite chain ring `R`, `k ≤ len R`, `d : ℕ`, target value `z₀ : R`, and monotone `φ`,
there exists `e ∈ R[X]` with `e.natDegree ≤ d`, `e.eval 0 = z₀`, and exact equality
`E_{r ∼ R}[φ (min k (val (e r)))] = PhiAt0 (q R) k d (min k (val z₀)) φ`. -/
theorem exists_poly_at0_eq_PhiAt0
    {k d : ℕ} (hk : k ≤ len (R := R)) (z₀ : R)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    ∃ e : R[X], e.natDegree ≤ d ∧ e.eval 0 = z₀ ∧
      (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) =
        PhiAt0 (q R) k d (min k (val z₀)) φ := by
  induction k using Nat.strong_induction_on generalizing d z₀ φ with
  | _ k ih =>
      have hqpos : 0 < q R := q_pos (R := R)
      have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
      set w := min k (val z₀)
      by_cases hwk : k ≤ w
      · refine ⟨Polynomial.C z₀, by simp, by simp, ?_⟩
        rw [PhiAt0_of_ge hwk]
        have hmin : ∀ r : R, min k (val ((Polynomial.C z₀).eval r)) = k := by
          intro r; simp only [Polynomial.eval_C]; omega
        simp_rw [hmin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
      · have hw : w < k := by omega
        have hval_z0 : val z₀ = w := by omega
        by_cases hd : d = 0
        · subst hd
          refine ⟨Polynomial.C z₀, by simp, by simp, ?_⟩
          rw [PhiAt0_zero_d hw]
          have hmin : ∀ r : R, min k (val ((Polynomial.C z₀).eval r)) = w := by
            intro r; simp only [Polynomial.eval_C]; omega
          simp_rw [hmin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
        · have hd1 : 1 ≤ d := by omega
          have hz0_ne : z₀ ≠ 0 := by
            intro h0; subst h0; rw [val_zero] at hval_z0; omega
          have hmax_eq := PhiAt0_eq_max (q := q R) hw hd1 φ
          rcases maxOverRange_eq_init_or_exists w
              (PhiCap (q R) (k - w) d (fun t => φ (min k (w + t))))
              (fun u => maxOverIcc1 d (fun c0 =>
                otherFibers (q R) (q R - 1) k u (d - c0) φ + valCon (q R) k u c0 w φ / (q R : ℝ)))
            with hopt1 | ⟨u, hu, hopt2⟩
          · -- Option 1: content `u = w`
            obtain ⟨u₀, hu₀, hz₀_eq⟩ := exists_unit_mul_pow_val hz0_ne
            rw [hval_z0] at hz₀_eq
            obtain ⟨f, _, hf_deg, hf_ev0, hf_avg⟩ :=
              exists_poly_at0_unit_eq_PhiCap (k := k - w) (d := d) (by omega) hu₀
                (φ := fun t => φ (min k (w + t))) (fun a b hab => hmono (by omega))
            set e : R[X] := Polynomial.C ((π (R := R)) ^ w) * f
            refine ⟨e, le_trans (Polynomial.natDegree_C_mul_le _ _) hf_deg, ?_, ?_⟩
            · simp [e, hf_ev0, ← hz₀_eq]
            · rw [hmax_eq, hopt1, ← hf_avg]
              congr 1
              refine Finset.sum_congr rfl fun r _ => ?_
              have hev : e.eval r = (π (R := R)) ^ w * f.eval r := by simp [e]
              rw [hev, val_pow_π_mul]
              congr 1; omega
          · -- Option 2: content `0 ≤ u < w`
            obtain ⟨c0, hc01, hc0d, hc0_eq⟩ := exists_eq_maxOverIcc1 hd1
              (fun c0 => otherFibers (q R) (q R - 1) k u (d - c0) φ +
                valCon (q R) k u c0 w φ / (q R : ℝ))
            obtain ⟨c, hc1, hcm, hc_eq⟩ := exists_eq_maxOverIcc1 (by omega : 1 ≤ min c0 (w - u))
              (fun c => if 1 ≤ c then
                PhiAt0 (q R) (k - (u + c)) (if c = c0 then c0 else c - 1) (w - (u + c))
                  (fun t => φ (min k (u + c + t))) else φ 0)
            have htarget_eq : PhiAt0 (q R) k d w φ =
                otherFibers (q R) (q R - 1) k u (d - c0) φ +
                PhiAt0 (q R) (k - (u + c)) (if c = c0 then c0 else c - 1) (w - (u + c))
                  (fun t => φ (min k (u + c + t))) / (q R : ℝ) := by
              rw [hmax_eq, hopt2, hc0_eq]; unfold valCon; rw [hc_eq]; simp [hc1]
            -- Build other-fiber product `H` on `F \ {0}`
            obtain ⟨L, hLlen, hLpos, hLsum, hLeq⟩ := exists_list_eq_bestGain (q R - 1) (d - c0)
              (fun c' => if c' = 0 then 0 else
                Phi (q R) (k - (u + c')) c' (fun t => φ (min k (u + c' + t))) - φ u)
            set Excl : Finset (F (R := R)) := {0}
            have hRest_card : (Finset.univ \ Excl).card = q R - 1 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]
            let eRest : Fin (Finset.univ \ Excl).card ≃ {x : F (R := R) // x ∈ Finset.univ \ Excl} :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
            let α : Fin L.length → F (R := R) := fun j =>
              (eRest ⟨j.1, by have := j.2; omega⟩).1
            have hα_rest : ∀ j, α j ∈ Finset.univ \ Excl := fun j => (eRest ⟨j.1, _⟩).2
            have hα_ne0 : ∀ j, α j ≠ 0 := fun j => by
              have hmem := hα_rest j
              rw [Finset.mem_sdiff, Finset.mem_singleton] at hmem
              exact hmem.2
            have hα_inj : Function.Injective α := by
              intro i j hij
              exact Fin.ext (Fin.mk.inj (eRest.injective (Subtype.ext hij)))
            let a : Fin L.length → R := fun j => Classical.choose (red_surjective (R := R) (α j))
            have ha : ∀ j, red (a j) = α j :=
              fun j => Classical.choose_spec (red_surjective (R := R) (α j))
            have hg_ex : ∀ j : Fin L.length,
                ∃ g : R[X], g.Monic ∧ g.natDegree = L[j] ∧
                  (∑ y : R, φ (min k (u + L[j] + min (k - (u + L[j])) (val (g.eval y))))) /
                    (Fintype.card R : ℝ) =
                  Phi (q R) (k - (u + L[j])) L[j] (fun t => φ (min k (u + L[j] + t))) := by
              intro j
              have hcj : 1 ≤ L[j] := hLpos L[j] (List.getElem_mem j.2)
              exact exists_monic_poly_eq_Phi (k := k - (u + L[j])) (d := L[j])
                (by omega) hcj (φ := fun t => φ (min k (u + L[j] + t)))
                (fun x y hxy => hmono (by omega))
            let g : Fin L.length → R[X] := fun j => Classical.choose (hg_ex j)
            have hg_mon : ∀ j, (g j).Monic := fun j => (Classical.choose_spec (hg_ex j)).1
            have hg_deg : ∀ j, (g j).natDegree = L[j] := fun j => (Classical.choose_spec (hg_ex j)).2.1
            have hg_avg : ∀ j,
                (∑ y : R, φ (min k (u + L[j] + min (k - (u + L[j])) (val ((g j).eval y))))) /
                  (Fintype.card R : ℝ) =
                Phi (q R) (k - (u + L[j])) L[j] (fun t => φ (min k (u + L[j] + t))) :=
              fun j => (Classical.choose_spec (hg_ex j)).2.2
            set H : R[X] := ∏ j : Fin L.length, henselLift (a j) L[j] (g j)
            obtain ⟨_, hH_deg, hH_unit, hH_fib⟩ :=
              build_other_prod α a ha g hg_mon hg_deg
            have hH0_unit : IsUnit (H.eval 0) :=
              hH_unit 0 fun j => by rw [map_zero]; exact Ne.symm (hα_ne0 j)
            obtain ⟨uH, huH⟩ := hH0_unit
            set z0' : R := z₀ * (uH⁻¹ : Rˣ)
            have hval_z0' : val z0' = w := by
              dsimp [z0']
              rw [val_mul, val_eq_zero_iff_isUnit.2 uH⁻¹.isUnit, add_zero,
                  Nat.min_eq_right (val_le_len _), hval_z0]
            have hm_le_val : u + c ≤ val z0' := by omega
            obtain ⟨z₁, hz₁⟩ := (le_val_iff_exists_mul_pow (by omega : u + c ≤ len (R := R))).1 hm_le_val
            have hval_z1 : min (k - (u + c)) (val z₁) = w - (u + c) := by
              have h1 := congrArg val hz₁
              rw [val_pow_π_mul, hval_z0'] at h1
              omega
            set d0 : ℕ := if c = c0 then c0 else c - 1
            have hd0_le_c : d0 ≤ c := by dsimp [d0]; split_ifs <;> omega
            obtain ⟨g0, hg0_deg, hg0_ev0, hg0_avg⟩ :=
              ih (k - (u + c)) (by omega) (d := d0) (by omega) z₁
                (φ := fun t => φ (min k (u + c + t))) (fun x y hxy => hmono (by omega))
            rw [hval_z1] at hg0_avg
            set F0 : R[X] := henselLift 0 c g0
            set e : R[X] := Polynomial.C ((π (R := R)) ^ u) * (F0 * H)
            have he_deg : e.natDegree ≤ d := by
              calc
                e.natDegree ≤ (F0 * H).natDegree := Polynomial.natDegree_C_mul_le _ _
                _ ≤ F0.natDegree + H.natDegree := Polynomial.natDegree_mul_le
                _ ≤ c + L.sum := Nat.add_le_add (henselLift_natDegree_le 0 c g0) (le_of_eq hH_deg)
                _ ≤ d := by omega
            have he_ev0 : e.eval 0 = z₀ := by
              have hF0_0 : F0.eval 0 = (π (R := R)) ^ c * z₁ := by
                have hsh := eval_henselLift_shift (a := (0 : R)) (c := c) (g := g0)
                  (le_trans hg0_deg hd0_le_c) 0
                rw [mul_zero, add_zero, hg0_ev0] at hsh
                exact hsh
              have hev : e.eval 0 = (π (R := R)) ^ u * (F0.eval 0 * H.eval 0) := by
                simp only [e, Polynomial.eval_mul, Polynomial.eval_C]
              calc
                e.eval 0 = (π (R := R)) ^ u * ((π (R := R)) ^ c * z₁ * H.eval 0) := by
                    rw [hev, hF0_0]
                _ = ((π (R := R)) ^ (u + c) * z₁) * H.eval 0 := by rw [pow_add]; ring
                _ = z0' * (uH : R) := by rw [← hz₁, ← huH]
                _ = z₀ := by dsimp [z0']; rw [mul_assoc, Units.inv_mul, mul_one]
            refine ⟨e, he_deg, he_ev0, le_antisymm ?_ ?_⟩
            · have hle := expectation_at_point_le_PhiAt0 (a := 0) hk he_deg hmono
              rwa [he_ev0] at hle
            · rw [htarget_eq, avg_eq_sum_fibers]
              have hsplit : ∑ β : F (R := R),
                  (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
                    φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) =
                  (∑ β ∈ Finset.univ \ Excl,
                    (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
                      φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ)) +
                  (∑ r ∈ Finset.univ.filter (fun r : R => red r = 0),
                    φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
                have hadd := Finset.add_sum_erase (Finset.univ : Finset (F (R := R)))
                  (fun β => (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
                    φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ)) (Finset.mem_univ 0)
                have herase : (Finset.univ : Finset (F (R := R))).erase 0 = Finset.univ \ Excl := by
                  ext x; simp [Excl]
                rw [← hadd, herase, add_comm]
              rw [hsplit]
              have hrest_ge : otherFibers (q R) (q R - 1) k u (d - c0) φ ≤
                  ∑ β ∈ Finset.univ \ Excl,
                    (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
                      φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
                unfold otherFibers
                rw [← hLeq, ← hRest_card]
                refine avg_rest_ge_list hk (by omega) hmono hLpos α hα_inj hα_rest a ha g hg_avg ?_ ?_
                · intro r
                  have hev : e.eval r = (π (R := R)) ^ u * (F0.eval r * H.eval r) := by
                    simp only [e, Polynomial.eval_mul, Polynomial.eval_C]
                  rw [hev, val_pow_π_mul]; omega
                · intro j y
                  have hev : e.eval (a j + (π (R := R)) * y) =
                      (π (R := R)) ^ u * (F0.eval (a j + (π (R := R)) * y) *
                        H.eval (a j + (π (R := R)) * y)) := by
                    simp only [e, Polynomial.eval_mul, Polynomial.eval_C]
                  rw [hev, val_pow_π_mul, val_mul]
                  have hfib : min (len (R := R)) (L[j] + val ((g j).eval y)) ≤
                      val (H.eval (a j + (π (R := R)) * y)) := hH_fib j y
                  omega
              have h0_ge : PhiAt0 (q R) (k - (u + c)) d0 (w - (u + c))
                    (fun t => φ (min k (u + c + t))) / (q R : ℝ) ≤
                  (∑ r ∈ Finset.univ.filter (fun r : R => red r = 0),
                    φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
                rw [avg_fiber_eq_shift_avg (a := (0 : R)) (map_zero red), ← hg0_avg]
                refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
                refine Finset.sum_le_sum fun y _ => hmono ?_
                have hF0_y : F0.eval (0 + (π (R := R)) * y) = (π (R := R)) ^ c * g0.eval y :=
                  eval_henselLift_shift (le_trans hg0_deg hd0_le_c) y
                have hHy_unit : IsUnit (H.eval (0 + (π (R := R)) * y)) :=
                  hH_unit _ fun j => by
                    rw [zero_add, map_mul, red_π, zero_mul]; exact Ne.symm (hα_ne0 j)
                have hev : e.eval (0 + (π (R := R)) * y) =
                    (π (R := R)) ^ (u + c) * (g0.eval y * H.eval (0 + (π (R := R)) * y)) := by
                  simp only [e, Polynomial.eval_mul, Polynomial.eval_C, hF0_y, pow_add]
                  ring
                rw [hev, val_pow_π_mul, val_mul, val_eq_zero_iff_isUnit.2 hHy_unit, add_zero,
                    Nat.min_eq_right (val_le_len _)]
                omega
              exact add_le_add hrest_ge h0_ge

/-- **Exact Single-Round All-Degree Upper Bound (`sumcheck_step_le_PhiSum`):**
For ANY finite chain ring `R`, `k ≤ len R`, `1 ≤ d`, `Δ : R`, ANY polynomial `e ∈ R[X]` with
`e.natDegree ≤ d` and `e.eval 0 + e.eval 1 = Δ`, and ANY monotone `φ`:
`E_{r ∼ R}[φ (min k (val (e r)))] ≤ PhiSum (q R) k d (min k (val Δ)) φ`. -/
theorem sumcheck_step_le_PhiSum
    {k d : ℕ} (hk : k ≤ len (R := R)) (hd : 1 ≤ d)
    {Δ : R} {e : R[X]} (hdeg : e.natDegree ≤ d) (hsum : e.eval 0 + e.eval 1 = Δ)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) ≤
      PhiSum (q R) k d (min k (val Δ)) φ := by
  have hqpos : 0 < q R := q_pos (R := R)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  set v0 := min k (val Δ)
  by_cases hvk : k ≤ v0
  · rw [PhiSum_of_ge hvk]
    calc
      (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ)
          ≤ (∑ _r : R, φ k) / (Fintype.card R : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
            exact Finset.sum_le_sum fun r _ => hmono (min_le_left _ _)
      _ = φ k := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
  · have hv : v0 < k := by omega
    have hval_Δ : val Δ = v0 := by omega
    have hΔ_ne : Δ ≠ 0 := by intro h0; subst h0; rw [val_zero] at hval_Δ; omega
    have he_ne : e ≠ 0 := by
      intro h0; rw [h0, Polynomial.eval_zero, Polynomial.eval_zero, add_zero] at hsum
      exact hΔ_ne hsum.symm
    obtain ⟨u, f, hu_lt, hf_prim, hf_deg, he_eq, hu_le⟩ := exists_content_factorization he_ne
    have hu_le_v0 : u ≤ v0 := by
      have h1 : min (val (e.eval 0)) (val (e.eval 1)) ≤ val Δ := by
        rw [← hsum]; exact val_add_ge_min _ _
      have := hu_le 0; have := hu_le 1; omega
    have hf_red_deg : (redPoly f).natDegree ≤ d :=
      le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg)
    by_cases huv : u = v0
    · -- Case 1: content `u = v0`, so `f(0) + f(1)` is a unit
      subst huv
      have hunit : IsUnit (f.eval 0 + f.eval 1) := by
        rw [← val_eq_zero_iff_isUnit]
        have h1 : Δ = (π (R := R)) ^ v0 * (f.eval 0 + f.eval 1) := by
          rw [← hsum, he_eq, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_C, ← mul_add]
        have h2 := congrArg val h1
        rw [val_pow_π_mul] at h2
        omega
      have hrew : ∀ r : R,
          min k (val (e.eval r)) = min k (v0 + min (k - v0) (val (f.eval r))) := by
        intro r; rw [he_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]; omega
      simp_rw [hrew]
      refine le_trans (hensel_expectation_le_PhiCap (k := k - v0) (d := d) (by omega)
        hf_prim hf_red_deg hunit (φ := fun t => φ (min k (v0 + t)))
        (fun a b hab => hmono (by omega))) ?_
      exact PhiCap_le_PhiSum hv hd φ
    · -- Case 2: content `0 ≤ u < v0`
      have hu_lt_v0 : u < v0 := by omega
      have hsum_red0 : (redPoly f).eval 0 + (redPoly f).eval 1 = 0 := by
        have h1 : Δ = (π (R := R)) ^ u * (f.eval 0 + f.eval 1) := by
          rw [← hsum, he_eq, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_C, ← mul_add]
        have h2 := congrArg val h1
        rw [val_pow_π_mul] at h2
        have hval_pos : 1 ≤ val (f.eval 0 + f.eval 1) := by omega
        have hred0 : red (f.eval 0 + f.eval 1) = 0 := by
          by_contra hne
          have := val_eq_zero_iff_red_ne_zero.2 hne; omega
        rw [map_add] at hred0
        have he0 : red (f.eval 0) = (redPoly f).eval 0 := by simp [redPoly]
        have he1 : red (f.eval 1) = (redPoly f).eval 1 := by simp [redPoly]
        rwa [← he0, ← he1]
      by_cases hroot0 : (redPoly f).IsRoot 0
      · -- Subcase 2b: BOTH `0` and `1` are roots of `redPoly f`!
        have hroot1 : (redPoly f).IsRoot 1 := by
          change (redPoly f).eval 1 = 0
          have h0 : (redPoly f).eval 0 = 0 := hroot0
          rw [h0, zero_add] at hsum_red0
          exact hsum_red0
        set c0 := (redPoly f).rootMultiplicity 0
        set c1 := (redPoly f).rootMultiplicity 1
        have hc0_pos : 1 ≤ c0 := by have := (Polynomial.rootMultiplicity_pos hf_prim).2 hroot0; omega
        have hc1_pos : 1 ≤ c1 := by have := (Polynomial.rootMultiplicity_pos hf_prim).2 hroot1; omega
        set Excl : Finset (F (R := R)) := {0, 1}
        have h01 : (0 : F (R := R)) ≠ 1 := zero_ne_one
        have hExcl_card : Excl.card = 2 := Finset.card_pair h01
        have hRest_card : (Finset.univ \ Excl).card = q R - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hExcl_card]
        have hsum_mult :
            c0 + c1 +
              ∑ α ∈ (Finset.univ \ Excl).filter (fun α : F (R := R) => (redPoly f).IsRoot α),
                (redPoly f).rootMultiplicity α ≤ d := by
          set S := Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)
          have h0S : (0 : F (R := R)) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hroot0⟩
          have h1S : (1 : F (R := R)) ∈ S.erase 0 :=
            Finset.mem_erase.2 ⟨Ne.symm h01, Finset.mem_filter.2 ⟨Finset.mem_univ _, hroot1⟩⟩
          have hS_eq : (Finset.univ \ Excl).filter (fun α : F (R := R) => (redPoly f).IsRoot α) =
              (S.erase 0).erase 1 := by
            ext x; simp [S, Excl]; tauto
          rw [hS_eq]
          have h1 := Finset.add_sum_erase S (fun α => (redPoly f).rootMultiplicity α) h0S
          have h2 := Finset.add_sum_erase (S.erase 0) (fun α => (redPoly f).rootMultiplicity α) h1S
          have htot : ∑ α ∈ S, (redPoly f).rootMultiplicity α ≤ (redPoly f).natDegree :=
            sum_rootMultiplicity_le_natDegree hf_prim
          omega
        have hc01_le : c0 + c1 ≤ d := by omega
        -- Split `avg` into `Rest = univ \ {0, 1}`, fiber `0`, and fiber `1`
        have hsplit_all :
            (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) =
            (∑ α ∈ Finset.univ \ Excl,
              (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
                φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)) +
            ((∑ r ∈ Finset.univ.filter (fun r : R => red r = 0),
                φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) +
             (∑ r ∈ Finset.univ.filter (fun r : R => red r = 1),
                φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)) := by
          have hrew_r : ∀ r : R, min k (val (e.eval r)) = min k (u + val (f.eval r)) := by
            intro r; rw [he_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]; omega
          simp_rw [hrew_r]
          rw [avg_eq_sum_fibers]
          have h1 := Finset.add_sum_erase (Finset.univ : Finset (F (R := R)))
            (fun α => (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
              φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ)) (Finset.mem_univ 0)
          have h2 := Finset.add_sum_erase ((Finset.univ : Finset (F (R := R))).erase 0)
            (fun α => (∑ r ∈ Finset.univ.filter (fun r : R => red r = α),
              φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ))
            (Finset.mem_erase.2 ⟨Ne.symm h01, Finset.mem_univ 1⟩)
          have herase : ((Finset.univ : Finset (F (R := R))).erase 0).erase 1 = Finset.univ \ Excl := by
            ext x; simp [Excl]; tauto
          rw [herase] at h2
          linarith
        have hrest_le := non_excl_fibers_le_otherFibers (u := u) (rem := d - c0 - c1)
          (Excl := Excl) hk (by omega) hf_prim (by omega) hmono
        rw [hRest_card] at hrest_le
        -- Helper: free bound on fiber `a ∈ {0, 1}`
        have hfree_bound : ∀ (a : R), (redPoly f).IsRoot (red a) →
            (∑ r ∈ Finset.univ.filter (fun r : R => red r = red a),
              φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) ≤
            Phi (q R) (k - (u + (redPoly f).rootMultiplicity (red a)))
              ((redPoly f).rootMultiplicity (red a))
              (fun t => φ (min k (u + (redPoly f).rootMultiplicity (red a) + t))) / (q R : ℝ) := by
          intro a hroot_a
          rw [avg_fiber_eq_shift_avg rfl]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
          obtain ⟨c, hc1, hck, hcm, hcase⟩ :=
            hensel_hasse_factorization hf_prim (by omega : 1 ≤ k - u) (by omega) hroot_a rfl
          refine le_trans ?_ (Phi_branch_le_of_le hqpos hcm hmono)
          rcases hcase with ⟨hck_eq, hge⟩ | ⟨hclt, G, hG_prim, hG_deg, hG_eval⟩
          · have hsub0 : k - (u + c) = 0 := by omega
            rw [hsub0, Phi_zero]
            have hconst : ∀ y : R,
                φ (min k (u + val (f.eval (a + (π (R := R)) * y)))) = φ (min k (u + c + 0)) := by
              intro y; have := hge y; congr 1; omega
            simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
          · have hrew : ∀ y : R,
                min k (u + val (f.eval (a + (π (R := R)) * y))) =
                min k (u + c + min (k - (u + c)) (val (G.eval y))) := by
              intro y; rw [hG_eval y, val_pow_π_mul]; omega
            simp_rw [hrew]
            exact hensel_expectation_le_Phi (k := k - (u + c)) (d := c) (by omega)
              hG_prim hG_deg (φ := fun t => φ (min k (u + c + t)))
              (fun x y hxy => hmono (by omega))
        -- Helper: constrained bound on fiber `a ∈ {0, 1}` whenever `val (e.eval a) ≤ v0`
        have hcon_bound : ∀ (a : R), (redPoly f).IsRoot (red a) → val (e.eval a) ≤ v0 →
            (∑ r ∈ Finset.univ.filter (fun r : R => red r = red a),
              φ (min k (u + val (f.eval r)))) / (Fintype.card R : ℝ) ≤
            valCon (q R) k u ((redPoly f).rootMultiplicity (red a)) v0 φ / (q R : ℝ) := by
          intro a hroot_a hwa
          set ca := (redPoly f).rootMultiplicity (red a)
          have hca_pos : 1 ≤ ca := by have := (Polynomial.rootMultiplicity_pos hf_prim).2 hroot_a; omega
          set wa := val (e.eval a)
          have hwa_gt_u : u < wa := by
            have hfa : red (f.eval a) = 0 := by
              have := (Polynomial.eval_map_apply (p := f) red a).symm
              rw [this]; exact hroot_a
            have hval_fa : 1 ≤ val (f.eval a) := by
              by_contra hlt
              have hv0 : val (f.eval a) = 0 := by omega
              exact (val_eq_zero_iff_red_ne_zero.1 hv0) hfa
            have hev : e.eval a = (π (R := R)) ^ u * f.eval a := by simp [he_eq]
            dsimp [wa]; rw [hev, val_pow_π_mul]; omega
          rw [avg_fiber_eq_shift_avg rfl]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
          obtain ⟨c, hc1, hck, hcm, hcase⟩ :=
            hensel_hasse_factorization_strict hf_prim (by omega : 1 ≤ k - u) (by omega) hroot_a rfl
          rcases hcase with ⟨hck_eq, hge⟩ | ⟨hclt, G, hG_prim, hG_deg, hG_eval⟩
          · exfalso
            have h0 := hge 0
            rw [mul_zero, add_zero] at h0
            have hev : e.eval a = (π (R := R)) ^ u * f.eval a := by simp [he_eq]
            have hwa_eq : wa = min (len (R := R)) (u + val (f.eval a)) := by
              dsimp [wa]; rw [hev, val_pow_π_mul]
            omega
          · have hev0 : e.eval a = (π (R := R)) ^ (u + c) * G.eval 0 := by
              have h0 := hG_eval 0
              rw [mul_zero, add_zero] at h0
              rw [he_eq, Polynomial.eval_mul, Polynomial.eval_C, h0, ← mul_assoc, ← pow_add]
            have hwa_eq : wa = min (len (R := R)) (u + c + val (G.eval 0)) := by
              dsimp [wa]; rw [hev0, val_pow_π_mul]
            have hcw : u + c ≤ wa := by omega
            have hval_G0 : min (k - (u + c)) (val (G.eval 0)) = wa - (u + c) := by omega
            have hrew : ∀ y : R,
                min k (u + val (f.eval (a + (π (R := R)) * y))) =
                min k (u + c + min (k - (u + c)) (val (G.eval y))) := by
              intro y; rw [hG_eval y, val_pow_π_mul]; omega
            simp_rw [hrew]
            have hih := expectation_at_point_prim_le_PhiAt0 (k := k - (u + c)) (a := 0)
              (by omega) hG_prim hG_deg (φ := fun t => φ (min k (u + c + t)))
              (fun x y hxy => hmono (by omega))
            rw [hval_G0] at hih
            refine le_trans hih ?_
            refine le_trans ?_ (valCon_mono_w (two_le_q (R := R)) k u ca hca_pos hwa_gt_u hwa hmono)
            have hle_vc := le_maxOverIcc1 hc1 (by omega : c ≤ min ca (wa - u))
              (fun c' => if 1 ≤ c' then
                PhiAt0 (q R) (k - (u + c')) (if c' = ca then ca else c' - 1) (wa - (u + c'))
                  (fun t => φ (min k (u + c' + t))) else φ 0)
            simpa [valCon, hc1] using hle_vc
        -- By ultrametric inequality on `e(0) + e(1) = Δ`, at least one of `val (e 0), val (e 1)` is `≤ v0`!
        have hor : val (e.eval 1) ≤ v0 ∨ val (e.eval 0) ≤ v0 := by
          by_contra hboth
          push Not at hboth
          have hmin := val_add_ge_min (e.eval 0) (e.eval 1)
          rw [hsum, hval_Δ] at hmin
          omega
        rw [PhiSum_eq_max hv hd, hsplit_all]
        refine le_trans ?_ (le_maxOverRange hu_lt_v0 _ _)
        rcases hor with hw1 | hw0
        · refine le_trans ?_ (le_maxOverIcc hc0_pos (by omega : c0 ≤ d) _ _)
          refine le_trans ?_ (le_maxOverIcc hc1_pos (by omega : c1 ≤ d - c0) _ _)
          have hf0 := hfree_bound 0 (by simpa [map_zero] using hroot0)
          have hc1_b := hcon_bound 1 (by simpa [map_one] using hroot1) hw1
          simp only [map_zero, map_one] at hf0 hc1_b
          rw [add_div]
          linarith
        · refine le_trans ?_ (le_maxOverIcc hc1_pos (by omega : c1 ≤ d) _ _)
          refine le_trans ?_ (le_maxOverIcc hc0_pos (by omega : c0 ≤ d - c1) _ _)
          have hsub_comm : d - c1 - c0 = d - c0 - c1 := by omega
          rw [hsub_comm]
          have hf1 := hfree_bound 1 (by simpa [map_one] using hroot1)
          have hc0_b := hcon_bound 0 (by simpa [map_zero] using hroot0) hw0
          simp only [map_zero, map_one] at hf1 hc0_b
          rw [add_div]
          linarith
      · -- Subcase 2a: `0` is NOT a root of `redPoly f`, so `redPoly f` has `≤ q - 1` roots!
        -- Automatically bounded by Option 1 (`PhiCap`) via `PhiCap_depth_shift_le`!
        have hroots : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card ≤ q R - 1 := by
          have hlt : (Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)).card < q R := by
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_univ_iff]
            intro hall
            have hmem : (0 : F (R := R)) ∈ Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α) := by
              rw [hall]; exact Finset.mem_univ _
            exact hroot0 (Finset.mem_filter.1 hmem).2
          omega
        have hrew : ∀ r : R,
            min k (val (e.eval r)) = min k (u + min (k - u) (val (f.eval r))) := by
          intro r; rw [he_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]; omega
        simp_rw [hrew]
        have hcap_u := hensel_expectation_le_PhiWithCap (sMax := q R - 1) (k := k - u) (d := d)
          (by omega) hf_prim hf_red_deg hroots (φ := fun t => φ (min k (u + t)))
          (fun a b hab => hmono (by omega))
        have hsplit_k : k - u = (k - v0) + (v0 - u) := by omega
        change _ ≤ _
        refine le_trans hcap_u ?_
        change PhiCap (q R) (k - u) d (fun t => φ (min k (u + t))) ≤ _
        rw [hsplit_k]
        refine le_trans (PhiCap_depth_shift_le hqpos (k - v0) (v0 - u) d
          (fun a b hab => hmono (by omega))) ?_
        refine le_trans (PhiCap_mono_phi hqpos (k - v0) d
          (ψ := fun t => φ (min k (v0 + t))) fun t _ => hmono (by omega)) ?_
        exact PhiCap_le_PhiSum hv hd φ

/-- Helper for Option 2b of `exists_sumcheck_poly_eq_PhiSum`: constructs an explicit polynomial
`e = C (π^u) * (F0 * F1 * H)` with `e.natDegree ≤ d` and `e.eval 0 + e.eval 1 = Δ` whose
expectation is at least the `(u, c0, c1, c)` branch score. -/
private lemma exists_sumcheck_poly_opt2b
    {k d u c0 c1 c : ℕ} (hk : k ≤ len (R := R))
    {Δ : R} (hv : min k (val Δ) < k) (hu : u < min k (val Δ))
    (hc01 : 1 ≤ c0) (hc01d : c0 + c1 ≤ d)
    (hc1 : 1 ≤ c) (hcm : c ≤ min c1 (min k (val Δ) - u))
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    let v0 := min k (val Δ)
    ∃ e : R[X], e.natDegree ≤ d ∧ e.eval 0 + e.eval 1 = Δ ∧
      otherFibers (q R) (q R - 2) k u (d - c0 - c1) φ +
        (Phi (q R) (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) +
          PhiAt0 (q R) (k - (u + c)) (if c = c1 then c1 else c - 1) (v0 - (u + c))
            (fun t => φ (min k (u + c + t)))) / (q R : ℝ) ≤
      (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
  intro v0
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  have hval_Δ : val Δ = v0 := by omega
  -- 1. Build other-fiber product `H` on `F \ {0, 1}`
  obtain ⟨L, hLlen, hLpos, hLsum, hLeq⟩ := exists_list_eq_bestGain (q R - 2) (d - c0 - c1)
    (fun c' => if c' = 0 then 0 else
      Phi (q R) (k - (u + c')) c' (fun t => φ (min k (u + c' + t))) - φ u)
  set Excl : Finset (F (R := R)) := {0, 1}
  have h01 : (0 : F (R := R)) ≠ 1 := zero_ne_one
  have hRest_card : (Finset.univ \ Excl).card = q R - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair h01]
  let eRest : Fin (Finset.univ \ Excl).card ≃ {x : F (R := R) // x ∈ Finset.univ \ Excl} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let α : Fin L.length → F (R := R) := fun j =>
    (eRest ⟨j.1, by have := j.2; omega⟩).1
  have hα_rest : ∀ j, α j ∈ Finset.univ \ Excl := fun j => (eRest ⟨j.1, _⟩).2
  have hα_ne01 : ∀ j, α j ≠ 0 ∧ α j ≠ 1 := fun j => by
    have hmem := hα_rest j
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hmem
    tauto
  have hα_inj : Function.Injective α := by
    intro i j hij
    exact Fin.ext (Fin.mk.inj (eRest.injective (Subtype.ext hij)))
  let a : Fin L.length → R := fun j => Classical.choose (red_surjective (R := R) (α j))
  have ha : ∀ j, red (a j) = α j :=
    fun j => Classical.choose_spec (red_surjective (R := R) (α j))
  have hg_ex : ∀ j : Fin L.length,
      ∃ g : R[X], g.Monic ∧ g.natDegree = L[j] ∧
        (∑ y : R, φ (min k (u + L[j] + min (k - (u + L[j])) (val (g.eval y))))) /
          (Fintype.card R : ℝ) =
        Phi (q R) (k - (u + L[j])) L[j] (fun t => φ (min k (u + L[j] + t))) := by
    intro j
    have hcj : 1 ≤ L[j] := hLpos L[j] (List.getElem_mem j.2)
    exact exists_monic_poly_eq_Phi (k := k - (u + L[j])) (d := L[j])
      (by omega) hcj (φ := fun t => φ (min k (u + L[j] + t)))
      (fun x y hxy => hmono (by omega))
  let g : Fin L.length → R[X] := fun j => Classical.choose (hg_ex j)
  have hg_mon : ∀ j, (g j).Monic := fun j => (Classical.choose_spec (hg_ex j)).1
  have hg_deg : ∀ j, (g j).natDegree = L[j] := fun j => (Classical.choose_spec (hg_ex j)).2.1
  have hg_avg : ∀ j,
      (∑ y : R, φ (min k (u + L[j] + min (k - (u + L[j])) (val ((g j).eval y))))) /
        (Fintype.card R : ℝ) =
      Phi (q R) (k - (u + L[j])) L[j] (fun t => φ (min k (u + L[j] + t))) :=
    fun j => (Classical.choose_spec (hg_ex j)).2.2
  set H : R[X] := ∏ j : Fin L.length, henselLift (a j) L[j] (g j)
  obtain ⟨_, hH_deg, hH_unit, hH_fib⟩ := build_other_prod α a ha g hg_mon hg_deg
  -- 2. Build 0-coset factor `F0 = henselLift 0 c0 g0` with `g0.eval 0 = 0`, so `F0.eval 0 = 0`!
  obtain ⟨g0, hg0_mon, hg0_deg, hg0_ev0, hg0_avg⟩ :=
    exists_monic_poly_eq_Phi_eval_zero (R := R) (k := k - (u + c0)) (d := c0)
      (by omega) hc01 (φ := fun t => φ (min k (u + c0 + t)))
      (fun x y hxy => hmono (by omega))
  set F0 : R[X] := henselLift 0 c0 g0
  have hF0_deg : F0.natDegree = c0 := (henselLift_monic_and_natDegree hg0_mon hg0_deg).2
  have hF0_red : redPoly F0 = (Polynomial.X - Polynomial.C (0 : F (R := R))) ^ c0 := by
    have := redPoly_henselLift (a := (0 : R)) hg0_mon hg0_deg
    rwa [map_zero] at this
  have hF0_ev0 : F0.eval 0 = 0 := by
    have hsh := eval_henselLift_shift (a := (0 : R)) (c := c0) (g := g0) (le_of_eq hg0_deg) 0
    rw [mul_zero, add_zero, hg0_ev0, mul_zero] at hsh
    exact hsh
  have hF0_1_unit : ∀ y : R, IsUnit (F0.eval (1 + (π (R := R)) * y)) := by
    intro y
    rw [isUnit_iff_red_ne_zero]
    have hev : red (F0.eval (1 + (π (R := R)) * y)) =
        (redPoly F0).eval (red (1 + (π (R := R)) * y)) :=
      (Polynomial.eval_map_apply (p := F0) red _).symm
    rw [hev, hF0_red, map_add, map_one, map_mul, red_π, zero_mul, add_zero]
    simp
  -- 3. Build 1-coset factor `F1 = henselLift 1 c g1` with `e(1) = Δ`!
  have hH1_unit : ∀ y : R, IsUnit (H.eval (1 + (π (R := R)) * y)) := fun y =>
    hH_unit _ fun j => by
      rw [map_add, map_one, map_mul, red_π, zero_mul, add_zero]
      exact Ne.symm (hα_ne01 j).2
  have hF0H1_unit : IsUnit (F0.eval 1 * H.eval 1) := by
    have h1 := hF0_1_unit 0
    have h2 := hH1_unit 0
    rw [mul_zero, add_zero] at h1 h2
    exact h1.mul h2
  obtain ⟨u1, hu1⟩ := hF0H1_unit
  set Δ' : R := Δ * (u1⁻¹ : Rˣ)
  have hval_Δ' : val Δ' = v0 := by
    dsimp [Δ']
    rw [val_mul, val_eq_zero_iff_isUnit.2 u1⁻¹.isUnit, add_zero,
        Nat.min_eq_right (val_le_len _), hval_Δ]
  have hm_le : u + c ≤ val Δ' := by omega
  obtain ⟨z₁, hz₁⟩ := (le_val_iff_exists_mul_pow (by omega : u + c ≤ len (R := R))).1 hm_le
  have hval_z1 : min (k - (u + c)) (val z₁) = v0 - (u + c) := by
    have h1 := congrArg val hz₁
    rw [val_pow_π_mul, hval_Δ'] at h1
    omega
  set d1 : ℕ := if c = c1 then c1 else c - 1
  have hd1_le_c : d1 ≤ c := by dsimp [d1]; split_ifs <;> omega
  obtain ⟨g1, hg1_deg, hg1_ev0, hg1_avg⟩ :=
    exists_poly_at0_eq_PhiAt0 (k := k - (u + c)) (d := d1) (by omega) z₁
      (φ := fun t => φ (min k (u + c + t))) (fun x y hxy => hmono (by omega))
  rw [hval_z1] at hg1_avg
  set F1 : R[X] := henselLift 1 c g1
  set e : R[X] := Polynomial.C ((π (R := R)) ^ u) * (F0 * F1 * H)
  have he_deg : e.natDegree ≤ d := by
    calc
      e.natDegree ≤ (F0 * F1 * H).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ (F0 * F1).natDegree + H.natDegree := Polynomial.natDegree_mul_le
      _ ≤ F0.natDegree + F1.natDegree + H.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ c0 + c + L.sum :=
            Nat.add_le_add (Nat.add_le_add (le_of_eq hF0_deg) (henselLift_natDegree_le 1 c g1))
              (le_of_eq hH_deg)
      _ ≤ d := by omega
  have he_sum : e.eval 0 + e.eval 1 = Δ := by
    have he0 : e.eval 0 = 0 := by
      simp only [e, Polynomial.eval_mul, Polynomial.eval_C, hF0_ev0, zero_mul, mul_zero]
    have hF1_1 : F1.eval 1 = (π (R := R)) ^ c * z₁ := by
      have hsh := eval_henselLift_shift (a := (1 : R)) (c := c) (g := g1)
        (le_trans hg1_deg hd1_le_c) 0
      rw [mul_zero, add_zero, hg1_ev0] at hsh
      exact hsh
    have he1 : e.eval 1 = Δ := by
      calc
        e.eval 1 = (π (R := R)) ^ u * (F0.eval 1 * F1.eval 1 * H.eval 1) := by
              simp only [e, Polynomial.eval_mul, Polynomial.eval_C]
        _ = ((π (R := R)) ^ u * (π (R := R)) ^ c * z₁) * (F0.eval 1 * H.eval 1) := by
              rw [hF1_1]; ring
        _ = ((π (R := R)) ^ (u + c) * z₁) * (F0.eval 1 * H.eval 1) := by rw [pow_add]
        _ = Δ' * (u1 : R) := by rw [← hz₁, ← hu1]
        _ = Δ := by dsimp [Δ']; rw [mul_assoc, Units.inv_mul, mul_one]
    rw [he0, zero_add, he1]
  refine ⟨e, he_deg, he_sum, ?_⟩
  rw [avg_eq_sum_fibers]
  have hgen : ∀ (fβ : F (R := R) → ℝ),
      (∑ β : F (R := R), fβ β) = (∑ β ∈ Finset.univ \ Excl, fβ β) + (fβ 0 + fβ 1) := by
    intro fβ
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (F (R := R))) fβ (Finset.mem_univ 0)
    have h2 := Finset.add_sum_erase ((Finset.univ : Finset (F (R := R))).erase 0) fβ
      (Finset.mem_erase.2 ⟨Ne.symm h01, Finset.mem_univ 1⟩)
    have herase : ((Finset.univ : Finset (F (R := R))).erase 0).erase 1 = Finset.univ \ Excl := by
      ext x; simp [Excl]; tauto
    rw [herase] at h2
    rw [← h1, ← h2]
    ring
  rw [hgen]
  have hrest_ge : otherFibers (q R) (q R - 2) k u (d - c0 - c1) φ ≤
      ∑ β ∈ Finset.univ \ Excl,
        (∑ r ∈ Finset.univ.filter (fun r : R => red r = β),
          φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
    unfold otherFibers
    rw [← hLeq, ← hRest_card]
    refine avg_rest_ge_list hk (by omega) hmono hLpos α hα_inj hα_rest a ha g hg_avg ?_ ?_
    · intro r
      have hev : e.eval r = (π (R := R)) ^ u * (F0.eval r * F1.eval r * H.eval r) := by
        simp only [e, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hev, val_pow_π_mul]; omega
    · intro j y
      have hev : e.eval (a j + (π (R := R)) * y) =
          (π (R := R)) ^ u * (F0.eval (a j + (π (R := R)) * y) *
            F1.eval (a j + (π (R := R)) * y) *
            H.eval (a j + (π (R := R)) * y)) := by
        simp only [e, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hev, val_pow_π_mul, val_mul, val_mul]
      have hfib : min (len (R := R)) (L[j] + val ((g j).eval y)) ≤
          val (H.eval (a j + (π (R := R)) * y)) := hH_fib j y
      omega
  have h0_ge : Phi (q R) (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) / (q R : ℝ) ≤
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = 0),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
    rw [avg_fiber_eq_shift_avg (a := (0 : R)) (map_zero red), ← hg0_avg]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
    refine Finset.sum_le_sum fun y _ => hmono ?_
    have hF0_y : F0.eval (0 + (π (R := R)) * y) = (π (R := R)) ^ c0 * g0.eval y :=
      eval_henselLift_shift (le_of_eq hg0_deg) y
    have hev : e.eval (0 + (π (R := R)) * y) =
        (π (R := R)) ^ (u + c0) * (g0.eval y *
          (F1.eval (0 + (π (R := R)) * y) * H.eval (0 + (π (R := R)) * y))) := by
      simp only [e, Polynomial.eval_mul, Polynomial.eval_C, hF0_y, pow_add]; ring
    rw [hev, val_pow_π_mul, val_mul]
    omega
  have h1_ge : PhiAt0 (q R) (k - (u + c)) d1 (v0 - (u + c))
        (fun t => φ (min k (u + c + t))) / (q R : ℝ) ≤
      (∑ r ∈ Finset.univ.filter (fun r : R => red r = 1),
        φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) := by
    rw [avg_fiber_eq_shift_avg (a := (1 : R)) (map_one red), ← hg1_avg]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
    refine Finset.sum_le_sum fun y _ => hmono ?_
    have hF1_y : F1.eval (1 + (π (R := R)) * y) = (π (R := R)) ^ c * g1.eval y :=
      eval_henselLift_shift (le_trans hg1_deg hd1_le_c) y
    have hunit_y : IsUnit (F0.eval (1 + (π (R := R)) * y) * H.eval (1 + (π (R := R)) * y)) :=
      (hF0_1_unit y).mul (hH1_unit y)
    have hev : e.eval (1 + (π (R := R)) * y) =
        (π (R := R)) ^ (u + c) * (g1.eval y *
          (F0.eval (1 + (π (R := R)) * y) * H.eval (1 + (π (R := R)) * y))) := by
      simp only [e, Polynomial.eval_mul, Polynomial.eval_C, hF1_y, pow_add]; ring
    rw [hev, val_pow_π_mul, val_mul, val_eq_zero_iff_isUnit.2 hunit_y, add_zero,
        Nat.min_eq_right (val_le_len _)]
    omega
  rw [add_div]
  linarith

/-- **Exact Single-Round All-Degree Constructive Lower Bound (`exists_sumcheck_poly_eq_PhiSum`):**
For ANY finite chain ring `R`, `k ≤ len R`, `1 ≤ d`, `Δ : R`, and monotone `φ`, there exists
`e ∈ R[X]` with `e.natDegree ≤ d`, `e.eval 0 + e.eval 1 = Δ`, and exact equality
`E_{r ∼ R}[φ (min k (val (e r)))] = PhiSum (q R) k d (min k (val Δ)) φ`. -/
theorem exists_sumcheck_poly_eq_PhiSum
    {k d : ℕ} (hk : k ≤ len (R := R)) (hd : 1 ≤ d) (Δ : R)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    ∃ e : R[X], e.natDegree ≤ d ∧ e.eval 0 + e.eval 1 = Δ ∧
      (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) =
        PhiSum (q R) k d (min k (val Δ)) φ := by
  have hqpos : 0 < q R := q_pos (R := R)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  set v0 := min k (val Δ)
  by_cases hvk : k ≤ v0
  · set e : R[X] := Polynomial.C Δ * Polynomial.X
    have he_deg : e.natDegree ≤ d :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le hd)
    refine ⟨e, he_deg, by simp [e], ?_⟩
    rw [PhiSum_of_ge hvk]
    have hmin : ∀ r : R, min k (val (e.eval r)) = k := by
      intro r
      have hev : e.eval r = Δ * r := by simp [e]
      rw [hev, val_mul]; omega
    simp_rw [hmin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
  · have hv : v0 < k := by omega
    have hval_Δ : val Δ = v0 := by omega
    have hΔ_ne : Δ ≠ 0 := by intro h0; subst h0; rw [val_zero] at hval_Δ; omega
    have hmax_eq := PhiSum_eq_max (q := q R) hv hd φ
    have hopt1_poly : ∃ e : R[X], e.natDegree ≤ d ∧ e.eval 0 + e.eval 1 = Δ ∧
        (∑ r : R, φ (min k (val (e.eval r)))) / (Fintype.card R : ℝ) =
          PhiCap (q R) (k - v0) d (fun t => φ (min k (v0 + t))) := by
      obtain ⟨u₀, hu₀, hΔ_eq⟩ := exists_unit_mul_pow_val hΔ_ne
      rw [hval_Δ] at hΔ_eq
      obtain ⟨f, _, hf_deg, hf_sum, hf_avg⟩ :=
        exists_sumcheck_poly_eq_PhiCap (k := k - v0) (d := d) (by omega) hd hu₀
          (φ := fun t => φ (min k (v0 + t))) (fun a b hab => hmono (by omega))
      set e : R[X] := Polynomial.C ((π (R := R)) ^ v0) * f
      refine ⟨e, le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hf_deg), ?_, ?_⟩
      · have he0 : e.eval 0 = (π (R := R)) ^ v0 * f.eval 0 := by simp [e]
        have he1 : e.eval 1 = (π (R := R)) ^ v0 * f.eval 1 := by simp [e]
        rw [he0, he1, ← mul_add, hf_sum, ← hΔ_eq]
      · rw [← hf_avg]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hev : e.eval r = (π (R := R)) ^ v0 * f.eval r := by simp [e]
        rw [hev, val_pow_π_mul]; congr 1; omega
    have hphi_u_le_opt1 : ∀ u < v0, φ u ≤ PhiCap (q R) (k - v0) d (fun t => φ (min k (v0 + t))) := by
      intro u hu
      calc
        φ u ≤ φ v0 := hmono (le_of_lt hu)
        _ = PhiAt0 (q R) (k - v0) d 0 (fun _ => φ v0) := (PhiAt0_const (two_le_q (R := R)) _ _ _ _).symm
        _ = PhiCap (q R) (k - v0) d (fun _ => φ v0) := PhiAt0_zero_w_eq_PhiCap _ _ _ _
        _ ≤ PhiCap (q R) (k - v0) d (fun t => φ (min k (v0 + t))) :=
              PhiCap_mono_phi hqpos (k - v0) d (fun t _ => hmono (by omega))
    rcases maxOverRange_eq_init_or_exists v0
        (PhiCap (q R) (k - v0) d (fun t => φ (min k (v0 + t))))
        (fun u => maxOverIcc d (φ u) (fun c0 =>
          maxOverIcc (d - c0) (φ u) (fun c1 =>
            otherFibers (q R) (q R - 2) k u (d - c0 - c1) φ +
              (Phi (q R) (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) +
                valCon (q R) k u c1 v0 φ) / (q R : ℝ))))
      with hopt1 | ⟨u, hu, hopt2⟩
    · obtain ⟨e, he_deg, he_sum, he_avg⟩ := hopt1_poly
      exact ⟨e, he_deg, he_sum, by rw [he_avg, hmax_eq, hopt1]⟩
    · rcases maxOverIcc_eq_init_or_exists d (φ u)
          (fun c0 => maxOverIcc (d - c0) (φ u) (fun c1 =>
            otherFibers (q R) (q R - 2) k u (d - c0 - c1) φ +
              (Phi (q R) (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) +
                valCon (q R) k u c1 v0 φ) / (q R : ℝ)))
        with hinit0 | ⟨c0, hc01, hc0d, hc0_eq⟩
      · obtain ⟨e, he_deg, he_sum, he_avg⟩ := hopt1_poly
        refine ⟨e, he_deg, he_sum, le_antisymm ?_ ?_⟩
        · exact sumcheck_step_le_PhiSum hk hd he_deg he_sum hmono
        · rw [he_avg, hmax_eq, hopt2, hinit0]; exact hphi_u_le_opt1 u hu
      · rcases maxOverIcc_eq_init_or_exists (d - c0) (φ u)
            (fun c1 => otherFibers (q R) (q R - 2) k u (d - c0 - c1) φ +
              (Phi (q R) (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) +
                valCon (q R) k u c1 v0 φ) / (q R : ℝ))
          with hinit1 | ⟨c1, hc11, hc1d, hc1_eq⟩
        · obtain ⟨e, he_deg, he_sum, he_avg⟩ := hopt1_poly
          refine ⟨e, he_deg, he_sum, le_antisymm ?_ ?_⟩
          · exact sumcheck_step_le_PhiSum hk hd he_deg he_sum hmono
          · rw [he_avg, hmax_eq, hopt2, hc0_eq, hinit1]; exact hphi_u_le_opt1 u hu
        · obtain ⟨c, hc1, hcm, hc_eq⟩ := exists_eq_maxOverIcc1 (by omega : 1 ≤ min c1 (v0 - u))
            (fun c => if 1 ≤ c then
              PhiAt0 (q R) (k - (u + c)) (if c = c1 then c1 else c - 1) (v0 - (u + c))
                (fun t => φ (min k (u + c + t))) else φ 0)
          obtain ⟨e, he_deg, he_sum, he_ge⟩ :=
            exists_sumcheck_poly_opt2b (d := d) hk hv hu hc01 (by omega) hc1 hcm hmono
          refine ⟨e, he_deg, he_sum, le_antisymm ?_ ?_⟩
          · exact sumcheck_step_le_PhiSum hk hd he_deg he_sum hmono
          · rw [hmax_eq, hopt2, hc0_eq, hc1_eq]
            unfold valCon
            rw [hc_eq]
            simpa only [hc1, ↓reduceIte] using he_ge

/-! ## Landmark Theorem: Exact All-Degree Adaptive Ring Sumcheck (`W_exact`) -/

/-- Upper bound for ALL degree schedules `ds` (`∀ d ∈ ds, 1 ≤ d`, including `d_i > q`!):
every adaptive prover obeys `winProb P ≤ W_exact (q R) (len R) ds (val Δ)`. -/
theorem winProb_le_W_exact
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d)
    {Δ : R} (P : AdaptiveProver R ds Δ) :
    winProb P ≤ W_exact (q R) (len (R := R)) ds (val Δ) := by
  induction P with
  | nil Δ =>
      rw [winProb_nil]
      unfold W_exact
      by_cases hΔ : Δ = 0
      · subst hΔ; simp [val_zero]
      · have hlt := val_lt_len_of_ne_zero hΔ
        have hnot : ¬ len (R := R) ≤ val Δ := by omega
        simp [hΔ, hnot]
  | cons poly hdeg hsum next ih =>
      rename_i d ds Δ
      have hd1 : 1 ≤ d := hds d (by simp)
      have hds' : ∀ x ∈ ds, 1 ≤ x := fun x hx => hds x (by simp [hx])
      rw [winProb_cons]
      unfold W_exact
      by_cases hlen : len (R := R) ≤ val Δ
      · simp only [hlen, ↓reduceIte]
        have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
        rw [div_le_one hRpos]
        calc
          ∑ r : R, winProb (next r) ≤ ∑ _r : R, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ => winProb_le_one (next r)
          _ = (Fintype.card R : ℝ) := by simp
      · simp only [hlen, ↓reduceIte]
        have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
        have hstep : (∑ r : R, winProb (next r)) / (Fintype.card R : ℝ) ≤
            (∑ r : R, W_exact (q R) (len (R := R)) ds
              (min (len (R := R)) (val (poly.eval r)))) / (Fintype.card R : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
          refine Finset.sum_le_sum fun r _ => ?_
          rw [Nat.min_eq_right (val_le_len _)]
          exact ih r hds'
        refine le_trans hstep ?_
        have hle := sumcheck_step_le_PhiSum (k := len (R := R)) (d := d) le_rfl hd1 hdeg hsum
          (W_exact_monotone (two_le_q (R := R)) (len (R := R)) ds)
        rwa [Nat.min_eq_right (val_le_len Δ)] at hle

/-- Constructive matching adaptive prover achieving `W_exact` for ALL degree schedules `ds`
(`∀ d ∈ ds, 1 ≤ d`, including `d_i > q`!). -/
theorem exists_adaptive_prover_eq_W_exact
    (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) (Δ : R) :
    ∃ P : AdaptiveProver R ds Δ, winProb P = W_exact (q R) (len (R := R)) ds (val Δ) := by
  induction ds generalizing Δ with
  | nil =>
      refine ⟨.nil Δ, ?_⟩
      rw [winProb_nil]
      unfold W_exact
      by_cases hΔ : Δ = 0
      · subst hΔ; simp [val_zero]
      · have hlt := val_lt_len_of_ne_zero hΔ
        have hnot : ¬ len (R := R) ≤ val Δ := by omega
        simp [hΔ, hnot]
  | cons d ds ih =>
      have hd1 : 1 ≤ d := hds d (by simp)
      have hds' : ∀ x ∈ ds, 1 ≤ x := fun x hx => hds x (by simp [hx])
      by_cases hΔ : Δ = 0
      · subst hΔ
        refine ⟨zeroProver (d :: ds), ?_⟩
        rw [winProb_zeroProver]
        unfold W_exact
        simp only [val_zero, le_rfl, ↓reduceIte]
      · have hv_lt : val Δ < len (R := R) := val_lt_len_of_ne_zero hΔ
        have hv_not : ¬ len (R := R) ≤ val Δ := by omega
        obtain ⟨poly, hdeg, hsum, havg⟩ :=
          exists_sumcheck_poly_eq_PhiSum (k := len (R := R)) (d := d) le_rfl hd1 Δ
            (W_exact_monotone (two_le_q (R := R)) (len (R := R)) ds)
        let next : ∀ r : R, AdaptiveProver R ds (poly.eval r) :=
          fun r => Classical.choose (ih hds' (poly.eval r))
        have hnext : ∀ r : R,
            winProb (next r) = W_exact (q R) (len (R := R)) ds (val (poly.eval r)) :=
          fun r => Classical.choose_spec (ih hds' (poly.eval r))
        refine ⟨.cons poly hdeg hsum next, ?_⟩
        rw [winProb_cons]
        unfold W_exact
        simp only [hv_not, ↓reduceIte]
        simp_rw [hnext]
        have hrew : (∑ r : R, W_exact (q R) (len (R := R)) ds (val (poly.eval r))) =
            ∑ r : R, W_exact (q R) (len (R := R)) ds
              (min (len (R := R)) (val (poly.eval r))) :=
          Finset.sum_congr rfl fun r _ => by rw [Nat.min_eq_right (val_le_len _)]
        rw [hrew, havg, Nat.min_eq_right (val_le_len Δ)]

/-- **Exact All-Degree Adaptive Ring Sumcheck Theorem (`adaptive_sumcheck_exact_all_degrees`):**
For EVERY finite chain ring `R` (mixed-characteristic `ZMod (p^k)`, Galois rings `GR(p^k, r)`,
and equal-characteristic `TruncPoly F k = F[T]/(T^k)`), EVERY degree schedule `ds` with
`∀ d ∈ ds, 1 ≤ d` (**with ZERO `d_i ≤ q` restriction!**), and EVERY initial discrepancy `Δ : R`:
`maxWinProb R ds Δ = W_exact (q R) (len R) ds (val Δ)`, attained by an explicit adaptive prover. -/
theorem adaptive_sumcheck_exact_all_degrees
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d) (Δ : R) :
    maxWinProb R ds Δ = W_exact (q R) (len (R := R)) ds (val Δ) ∧
    ∃ P : AdaptiveProver R ds Δ, winProb P = W_exact (q R) (len (R := R)) ds (val Δ) := by
  refine ⟨le_antisymm ?_ ?_, exists_adaptive_prover_eq_W_exact ds hds Δ⟩
  · exact maxWinProb_le ⟨trivialProver ds hds Δ⟩ (fun P => winProb_le_W_exact hds P)
  · obtain ⟨P, hP⟩ := exists_adaptive_prover_eq_W_exact ds hds Δ
    rw [← hP]
    exact winProb_le_maxWinProb P

/-- **Exact Ring-Independent Invariance (`maxWinProb_eq_of_q_len_val`):**
Any two finite chain rings `R₁, R₂` with identical residue field cardinality `q`, nilpotency length
`L`, and initial valuation `val` (for example mixed-characteristic `ZMod (p^k)` vs.
equal-characteristic `TruncPoly (ZMod p) k = 𝔽_p[T]/(T^k)`) have IDENTICAL adaptive Sumcheck
soundness for EVERY degree schedule `ds` (`∀ d ∈ ds, 1 ≤ d`)! -/
theorem maxWinProb_eq_of_q_len_val
    {R₁ R₂ : Type*}
    [CommRing R₁] [Fintype R₁] [DecidableEq R₁] [FiniteChainRing R₁]
    [CommRing R₂] [Fintype R₂] [DecidableEq R₂] [FiniteChainRing R₂]
    (hq : FiniteChainRing.q R₁ = FiniteChainRing.q R₂)
    (hlen : FiniteChainRing.len (R := R₁) = FiniteChainRing.len (R := R₂))
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d)
    {Δ₁ : R₁} {Δ₂ : R₂} (hv : FiniteChainRing.val Δ₁ = FiniteChainRing.val Δ₂) :
    maxWinProb R₁ ds Δ₁ = maxWinProb R₂ ds Δ₂ := by
  rw [(adaptive_sumcheck_exact_all_degrees (R := R₁) hds Δ₁).1,
      (adaptive_sumcheck_exact_all_degrees (R := R₂) hds Δ₂).1, hq, hlen, hv]

/-- Specialization: on any finite chain ring `R` with `1 ≤ d_i ≤ q R`, `W_exact` collapses
identically to `W_cap`. -/
theorem W_exact_eq_W_cap_of_le_q_ring
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ q R) (Δ : R) :
    W_exact (q R) (len (R := R)) ds (val Δ) = W_cap (q R) (len (R := R)) ds (val Δ) := by
  rw [← (adaptive_sumcheck_exact_all_degrees (R := R) (fun d hd => (hds d hd).1) Δ).1,
      (adaptive_sumcheck_exact_of_le_q hds Δ).1]

/-- Universal sandwich `W_cap ≤ W_exact ≤ W_uncap` on every finite chain ring `R`. -/
theorem W_exact_le_W_uncap_ring
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d) (Δ : R) :
    W_exact (q R) (len (R := R)) ds (val Δ) ≤ W_uncap (q R) (len (R := R)) ds (val Δ) := by
  obtain ⟨P, hP⟩ := exists_adaptive_prover_eq_W_exact (R := R) ds hds Δ
  rw [← hP]
  exact adaptive_sumcheck_le_uncapped_DP P

end ChainRingAllDegree

/-! ## Computable Integer-Scaled Evaluator for `PhiAt0`, `PhiSum`, and `W_exact` -/

/-- Pure `ℤ` mirror of `maxOverRange`. -/
def maxOverRangeZ : ℕ → ℤ → (ℕ → ℤ) → ℤ
  | 0, init, _ => init
  | n + 1, init, f => maxZ (maxOverRangeZ n init f) (f n)

lemma maxOverRangeZ_cast_div (n : ℕ) (init : ℤ) (f : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (maxOverRangeZ n init f : ℝ) / S =
      maxOverRange n ((init : ℝ) / S) (fun u => (f u : ℝ) / S) := by
  have hmax_div : ∀ x y : ℝ, max x y / S = max (x / S) (y / S) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hS))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hS))]
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold maxOverRangeZ maxOverRange
      rw [maxZ_cast, hmax_div, ih]

/-- Pure `ℤ` mirror of `maxOverIcc1`. -/
def maxOverIcc1Z (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  maxOverIccZ n (f 1) f

lemma maxOverIcc1Z_cast_div (n : ℕ) (f : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (maxOverIcc1Z n f : ℝ) / S = maxOverIcc1 n (fun c => (f c : ℝ) / S) :=
  maxOverIccZ_cast_div n (f 1) f hS

/-- Pure `ℤ` mirror of `q^k * otherFibers q sMax k u rem (φ / S)` (when `k ≥ 1`). -/
def otherFibersZ (q sMax k u rem : ℕ) (φ : ℕ → ℤ) : ℤ :=
  (sMax : ℤ) * (q : ℤ) ^ (k - 1) * φ u +
    bestGainZ sMax rem (fun c =>
      if c = 0 then 0
      else if k ≤ u + c then (q : ℤ) ^ (k - 1) * (φ k - φ u)
      else (q : ℤ) ^ (u + c - 1) * PhiZ q (k - (u + c)) c (fun t => φ (min k (u + c + t))) -
        (q : ℤ) ^ (k - 1) * φ u)

lemma otherFibersZ_cast_div {q : ℕ} (hq : 0 < q) (sMax : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (u rem : ℕ) (φ : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (otherFibersZ q sMax k u rem φ : ℝ) / ((q : ℝ) ^ k * S) =
      otherFibers q sMax k u rem (fun t => (φ t : ℝ) / S) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hden_pos : 0 < (q : ℝ) ^ (k - 1) * S := mul_pos (pow_pos hqpos _) hS
  unfold otherFibersZ otherFibers
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hpowk : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hsplit : ((sMax : ℝ) * (q : ℝ) ^ (k - 1) * (φ u : ℝ) +
      (bestGainZ sMax rem (fun c =>
        if c = 0 then 0
        else if k ≤ u + c then (q : ℤ) ^ (k - 1) * (φ k - φ u)
        else (q : ℤ) ^ (u + c - 1) * PhiZ q (k - (u + c)) c (fun t => φ (min k (u + c + t))) -
          (q : ℤ) ^ (k - 1) * φ u) : ℝ)) / ((q : ℝ) ^ k * S) =
      ((sMax : ℝ) / (q : ℝ)) * ((φ u : ℝ) / S) +
      ((bestGainZ sMax rem (fun c =>
        if c = 0 then 0
        else if k ≤ u + c then (q : ℤ) ^ (k - 1) * (φ k - φ u)
        else (q : ℤ) ^ (u + c - 1) * PhiZ q (k - (u + c)) c (fun t => φ (min k (u + c + t))) -
          (q : ℤ) ^ (k - 1) * φ u) : ℝ) / ((q : ℝ) ^ (k - 1) * S)) / (q : ℝ) := by
    rw [hpowk]
    have hqk1 : (q : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hq0
    field_simp [hq0, hqk1, ne_of_gt hS]
  rw [hsplit, bestGainZ_cast_div _ _ _ hden_pos]
  congr 2
  congr 1
  funext c
  by_cases hc0 : c = 0
  · simp [hc0]
  · simp only [hc0, ↓reduceIte]
    by_cases hle : k ≤ u + c
    · have hsub0 : k - (u + c) = 0 := by omega
      have hmin : min k (u + c + 0) = k := by omega
      simp only [hle, ↓reduceIte, hsub0, Phi_zero, hmin,
        Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub]
      have hqk1 : (q : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hq0
      field_simp [hqk1, ne_of_gt hS]
    · simp only [hle, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have hih := PhiZ_cast_div hq (k - (u + c)) c (fun t => φ (min k (u + c + t))) hS
      rw [← hih]
      have hexp : (q : ℝ) ^ (k - 1) = (q : ℝ) ^ (u + c - 1) * (q : ℝ) ^ (k - (u + c)) := by
        rw [← pow_add]; congr 1; omega
      rw [hexp]
      have h1 : (q : ℝ) ^ (u + c - 1) ≠ 0 := pow_ne_zero _ hq0
      have h2 : (q : ℝ) ^ (k - (u + c)) ≠ 0 := pow_ne_zero _ hq0
      field_simp [h1, h2, ne_of_gt hS]

/-- Kernel-reducible integer-scaled mirror of `q^k * PhiAt0 q k d w (φ / S)`. -/
def PhiAt0ZAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, _, _, _, φ => φ 0
  | fuel + 1, k, d, w, φ =>
      if k = 0 then φ 0
      else if k ≤ w then (q : ℤ) ^ k * φ k
      else if d = 0 then (q : ℤ) ^ k * φ w
      else
        maxOverRangeZ w
          ((q : ℤ) ^ w * PhiCapZ q (k - w) d (fun t => φ (min k (w + t))))
          (fun u =>
            maxOverIcc1Z d (fun c0 =>
              otherFibersZ q (q - 1) k u (d - c0) φ +
                maxOverIcc1Z (min c0 (w - u)) (fun c =>
                  if 1 ≤ c then
                    if k ≤ u + c then (q : ℤ) ^ (k - 1) * φ k
                    else (q : ℤ) ^ (u + c - 1) *
                      PhiAt0ZAux q fuel (k - (u + c)) (if c = c0 then c0 else c - 1) (w - (u + c))
                        (fun t => φ (min k (u + c + t)))
                  else (q : ℤ) ^ (k - 1) * φ 0)))

lemma PhiAt0ZAux_cast_div {q : ℕ} (hq : 0 < q) :
    ∀ (fuel k d w : ℕ), k ≤ fuel → ∀ (φ : ℕ → ℤ) {S : ℝ}, 0 < S →
      (PhiAt0ZAux q fuel k d w φ : ℝ) / ((q : ℝ) ^ k * S) =
        PhiAt0 q k d w (fun t => (φ t : ℝ) / S)
  | 0, k, d, w, hk, φ, S, hS => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp [PhiAt0ZAux, PhiAt0_zero_k]
  | fuel + 1, k, d, w, hk, φ, S, hS => by
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
      have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
      cases k with
      | zero => simp [PhiAt0ZAux, PhiAt0_zero_k]
      | succ k' =>
          have hden_pos : 0 < (q : ℝ) ^ (k' + 1) * S := mul_pos (pow_pos hqpos _) hS
          unfold PhiAt0ZAux
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          by_cases hwk : k' + 1 ≤ w
          · simp only [hwk, ↓reduceIte, PhiAt0_of_ge hwk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            have hqk : (q : ℝ) ^ (k' + 1) ≠ 0 := pow_ne_zero _ hq0
            field_simp [hqk, ne_of_gt hS]
          · have hw : w < k' + 1 := by omega
            simp only [hwk, ↓reduceIte]
            by_cases hd : d = 0
            · subst hd
              simp only [↓reduceIte, PhiAt0_zero_d hw, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
              have hqk : (q : ℝ) ^ (k' + 1) ≠ 0 := pow_ne_zero _ hq0
              field_simp [hqk, ne_of_gt hS]
            · have hd1 : 1 ≤ d := by omega
              simp only [hd, ↓reduceIte]
              rw [PhiAt0_eq_max hw hd1, maxOverRangeZ_cast_div _ _ _ hden_pos]
              congr 1
              · simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                have hcap := PhiCapZ_cast_div hq (k' + 1 - w) d (fun t => φ (min (k' + 1) (w + t))) hS
                rw [← hcap]
                have hexp : (q : ℝ) ^ (k' + 1) = (q : ℝ) ^ w * (q : ℝ) ^ (k' + 1 - w) := by
                  rw [← pow_add]; congr 1; omega
                rw [hexp]
                have hqw : (q : ℝ) ^ w ≠ 0 := pow_ne_zero _ hq0
                have hqkw : (q : ℝ) ^ (k' + 1 - w) ≠ 0 := pow_ne_zero _ hq0
                field_simp [hqw, hqkw, ne_of_gt hS]
              · funext u
                rw [maxOverIcc1Z_cast_div _ _ hden_pos]
                congr 1
                funext c0
                rw [Int.cast_add, add_div,
                    otherFibersZ_cast_div hq (q - 1) (Nat.succ_pos k') u (d - c0) φ hS]
                congr 1
                have hpowk : (q : ℝ) ^ (k' + 1) * S = ((q : ℝ) ^ k' * S) * (q : ℝ) := by
                  rw [pow_succ]; ring
                rw [hpowk, ← div_div, maxOverIcc1Z_cast_div _ _ (mul_pos (pow_pos hqpos k') hS)]
                congr 1
                unfold valCon
                congr 1
                funext c
                by_cases hc1 : 1 ≤ c
                · simp only [hc1, ↓reduceIte, Nat.add_sub_cancel]
                  by_cases hle : k' + 1 ≤ u + c
                  · have hsub0 : k' + 1 - (u + c) = 0 := by omega
                    have hmin : min (k' + 1) (u + c + 0) = k' + 1 := by omega
                    simp only [hle, ↓reduceIte, hsub0, PhiAt0_zero_k, hmin,
                      Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                    have hqk : (q : ℝ) ^ k' ≠ 0 := pow_ne_zero _ hq0
                    field_simp [hqk, ne_of_gt hS]
                  · simp only [hle, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                    have hih := PhiAt0ZAux_cast_div hq fuel (k' + 1 - (u + c))
                      (if c = c0 then c0 else c - 1) (w - (u + c)) (by omega)
                      (fun t => φ (min (k' + 1) (u + c + t))) hS
                    rw [← hih]
                    have hexp : (q : ℝ) ^ k' = (q : ℝ) ^ (u + c - 1) * (q : ℝ) ^ (k' + 1 - (u + c)) := by
                      rw [← pow_add]; congr 1; omega
                    rw [hexp]
                    have h1 : (q : ℝ) ^ (u + c - 1) ≠ 0 := pow_ne_zero _ hq0
                    have h2 : (q : ℝ) ^ (k' + 1 - (u + c)) ≠ 0 := pow_ne_zero _ hq0
                    field_simp [h1, h2, ne_of_gt hS]
                · simp only [hc1, ↓reduceIte, Nat.add_sub_cancel, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                  have hqk : (q : ℝ) ^ k' ≠ 0 := pow_ne_zero _ hq0
                  field_simp [hqk, ne_of_gt hS]

/-- Integer-scaled evaluator for `PhiAt0`: `(PhiAt0Z q k d w φ : ℝ) / (q^k * S) = PhiAt0 q k d w (φ / S)`. -/
def PhiAt0Z (q k d w : ℕ) (φ : ℕ → ℤ) : ℤ := PhiAt0ZAux q k k d w φ

lemma PhiAt0Z_cast_div {q : ℕ} (hq : 0 < q) (k d w : ℕ) (φ : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (PhiAt0Z q k d w φ : ℝ) / ((q : ℝ) ^ k * S) = PhiAt0 q k d w (fun t => (φ t : ℝ) / S) :=
  PhiAt0ZAux_cast_div hq k k d w le_rfl φ hS

/-- Integer-scaled evaluator for `q^k * PhiSum q k d v0 (φ / S)`. -/
def PhiSumZ (q k d v0 : ℕ) (φ : ℕ → ℤ) : ℤ :=
  if k ≤ v0 then (q : ℤ) ^ k * φ k
  else if d = 0 then (q : ℤ) ^ k * φ v0
  else
    maxOverRangeZ v0
      ((q : ℤ) ^ v0 * PhiCapZ q (k - v0) d (fun t => φ (min k (v0 + t))))
      (fun u =>
        maxOverIccZ d ((q : ℤ) ^ k * φ u) (fun c0 =>
          maxOverIccZ (d - c0) ((q : ℤ) ^ k * φ u) (fun c1 =>
            otherFibersZ q (q - 2) k u (d - c0 - c1) φ +
              ((if k ≤ u + c0 then (q : ℤ) ^ (k - 1) * φ k
                else (q : ℤ) ^ (u + c0 - 1) *
                  PhiZ q (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t)))) +
               maxOverIcc1Z (min c1 (v0 - u)) (fun c =>
                 if 1 ≤ c then
                   if k ≤ u + c then (q : ℤ) ^ (k - 1) * φ k
                   else (q : ℤ) ^ (u + c - 1) *
                     PhiAt0Z q (k - (u + c)) (if c = c1 then c1 else c - 1) (v0 - (u + c))
                       (fun t => φ (min k (u + c + t)))
                 else (q : ℤ) ^ (k - 1) * φ 0)))))

private lemma maxOverIcc_congr (d : ℕ) {init₁ init₂ : ℝ} (hi : init₁ = init₂)
    {f g : ℕ → ℝ} (hfg : ∀ c, 1 ≤ c → c ≤ d → f c = g c) :
    maxOverIcc d init₁ f = maxOverIcc d init₂ g := by
  induction d with
  | zero => exact hi
  | succ d ih =>
      unfold maxOverIcc
      rw [ih (fun c hc1 hcd => hfg c hc1 (by omega)), hfg (d + 1) (by omega) le_rfl]

lemma PhiSumZ_cast_div {q : ℕ} (hq : 0 < q) (k d v0 : ℕ) (φ : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (PhiSumZ q k d v0 φ : ℝ) / ((q : ℝ) ^ k * S) = PhiSum q k d v0 (fun t => (φ t : ℝ) / S) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hden_pos : 0 < (q : ℝ) ^ k * S := mul_pos (pow_pos hqpos _) hS
  unfold PhiSumZ
  by_cases hvk : k ≤ v0
  · simp only [hvk, ↓reduceIte, PhiSum_of_ge hvk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have hqk : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ hq0
    field_simp [hqk, ne_of_gt hS]
  · have hv : v0 < k := by omega
    have hk1 : 1 ≤ k := by omega
    simp only [hvk, ↓reduceIte]
    by_cases hd : d = 0
    · subst hd
      simp only [↓reduceIte, PhiSum, hvk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have hqk : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ hq0
      field_simp [hqk, ne_of_gt hS]
    · have hd1 : 1 ≤ d := by omega
      simp only [hd, ↓reduceIte]
      rw [PhiSum_eq_max hv hd1, maxOverRangeZ_cast_div _ _ _ hden_pos]
      congr 1
      · simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        have hcap := PhiCapZ_cast_div hq (k - v0) d (fun t => φ (min k (v0 + t))) hS
        rw [← hcap]
        have hexp : (q : ℝ) ^ k = (q : ℝ) ^ v0 * (q : ℝ) ^ (k - v0) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]
        have h1 : (q : ℝ) ^ v0 ≠ 0 := pow_ne_zero _ hq0
        have h2 : (q : ℝ) ^ (k - v0) ≠ 0 := pow_ne_zero _ hq0
        field_simp [h1, h2, ne_of_gt hS]
      · funext u
        rw [maxOverIccZ_cast_div _ _ _ hden_pos]
        refine maxOverIcc_congr d ?_ fun c0 hc01 _ => ?_
        · simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
          have hqk : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ hq0
          field_simp [hqk, ne_of_gt hS]
        · rw [maxOverIccZ_cast_div _ _ _ hden_pos]
          refine maxOverIcc_congr (d - c0) ?_ fun c1 _ _ => ?_
          · simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            have hqk : (q : ℝ) ^ k ≠ 0 := pow_ne_zero _ hq0
            field_simp [hqk, ne_of_gt hS]
          · rw [Int.cast_add, add_div,
                otherFibersZ_cast_div hq (q - 2) hk1 u (d - c0 - c1) φ hS]
            congr 1
            have hpowk : (q : ℝ) ^ k * S = ((q : ℝ) ^ (k - 1) * S) * (q : ℝ) := by
              have h1 : (q : ℝ) ^ k = (q : ℝ) ^ (k - 1) * (q : ℝ) := by
                rw [← pow_succ, Nat.sub_add_cancel hk1]
              rw [h1]; ring
            have hden1_pos : 0 < (q : ℝ) ^ (k - 1) * S := mul_pos (pow_pos hqpos _) hS
            rw [hpowk, ← div_div, Int.cast_add, add_div]
            congr 1
            congr 1
            · by_cases hle : k ≤ u + c0
              · have hsub0 : k - (u + c0) = 0 := by omega
                have hmin : min k (u + c0 + 0) = k := by omega
                simp only [hle, ↓reduceIte, hsub0, Phi_zero, hmin,
                  Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                have hqk1 : (q : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hq0
                field_simp [hqk1, ne_of_gt hS]
              · simp only [hle, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                have hih := PhiZ_cast_div hq (k - (u + c0)) c0 (fun t => φ (min k (u + c0 + t))) hS
                rw [← hih]
                have hexp : (q : ℝ) ^ (k - 1) = (q : ℝ) ^ (u + c0 - 1) * (q : ℝ) ^ (k - (u + c0)) := by
                  rw [← pow_add]; congr 1; omega
                rw [hexp]
                have h1 : (q : ℝ) ^ (u + c0 - 1) ≠ 0 := pow_ne_zero _ hq0
                have h2 : (q : ℝ) ^ (k - (u + c0)) ≠ 0 := pow_ne_zero _ hq0
                field_simp [h1, h2, ne_of_gt hS]
            · rw [maxOverIcc1Z_cast_div _ _ hden1_pos]
              unfold valCon
              congr 1
              funext c
              by_cases hc1 : 1 ≤ c
              · simp only [hc1, ↓reduceIte]
                by_cases hle : k ≤ u + c
                · have hsub0 : k - (u + c) = 0 := by omega
                  have hmin : min k (u + c + 0) = k := by omega
                  simp only [hle, ↓reduceIte, hsub0, PhiAt0_zero_k, hmin,
                    Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                  have hqk1 : (q : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hq0
                  field_simp [hqk1, ne_of_gt hS]
                · simp only [hle, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                  have hih := PhiAt0Z_cast_div hq (k - (u + c))
                    (if c = c1 then c1 else c - 1) (v0 - (u + c))
                    (fun t => φ (min k (u + c + t))) hS
                  rw [← hih]
                  have hexp : (q : ℝ) ^ (k - 1) = (q : ℝ) ^ (u + c - 1) * (q : ℝ) ^ (k - (u + c)) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hexp]
                  have h1 : (q : ℝ) ^ (u + c - 1) ≠ 0 := pow_ne_zero _ hq0
                  have h2 : (q : ℝ) ^ (k - (u + c)) ≠ 0 := pow_ne_zero _ hq0
                  field_simp [h1, h2, ne_of_gt hS]
              · simp only [hc1, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                have hqk1 : (q : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hq0
                field_simp [hqk1, ne_of_gt hS]

/-- Memoized table-based integer evaluator for `W_exact`: entry `v` equals
`q^(k * ds.length) * W_exact q k ds v` (kernel-reducible by `decide`!). -/
def W_exactTableZ (q k : ℕ) : List ℕ → List ℤ
  | [] => List.ofFn (fun v : Fin (k + 1) => if k ≤ v.1 then 1 else 0)
  | d :: ds =>
      let prev := W_exactTableZ q k ds
      let lookup : ℕ → ℤ := fun u => prev.getD u ((q : ℤ) ^ (k * ds.length))
      List.ofFn (fun v : Fin (k + 1) =>
        if k ≤ v.1 then (q : ℤ) ^ (k * (ds.length + 1))
        else PhiSumZ q k d v.1 lookup)

lemma W_exactTableZ_getD_cast {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    ((W_exactTableZ q k ds).getD v ((q : ℤ) ^ (k * ds.length)) : ℝ) /
      ((q : ℝ) ^ (k * ds.length)) = W_exact q k ds v := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  induction ds generalizing v with
  | nil =>
      unfold W_exactTableZ W_exact
      simp only [List.length_nil, mul_zero, pow_zero, div_one]
      by_cases hv : v < k + 1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv]),
            Option.getD_some, List.getElem_ofFn]
        split_ifs <;> simp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        have hkv : k ≤ v := by omega
        simp [hkv]
  | cons d ds ih =>
      unfold W_exactTableZ W_exact
      simp only [List.length_cons]
      by_cases hv : v < k + 1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv]),
            Option.getD_some, List.getElem_ofFn]
        by_cases hkv : k ≤ v
        · simp only [hkv, ↓reduceIte, Int.cast_pow, Int.cast_natCast]
          exact div_self (pow_ne_zero _ hq0)
        · simp only [hkv, ↓reduceIte]
          have hS : (0 : ℝ) < (q : ℝ) ^ (k * ds.length) := pow_pos hqpos _
          have hphi := PhiSumZ_cast_div hq k d v
            (fun u => (W_exactTableZ q k ds).getD u ((q : ℤ) ^ (k * ds.length))) hS
          simp_rw [ih] at hphi
          rw [← hphi]
          have hexp : (q : ℝ) ^ (k * (ds.length + 1)) =
              (q : ℝ) ^ k * (q : ℝ) ^ (k * ds.length) := by
            rw [← pow_add]; congr 1; ring
          rw [hexp]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        have hkv : k ≤ v := by omega
        simp only [hkv, ↓reduceIte, Int.cast_pow, Int.cast_natCast]
        exact div_self (pow_ne_zero _ hq0)

/-! ## Concrete Kernel-Certified All-Degree & Equal-Characteristic Theorems -/

/-- Exact kernel-certified evaluation of `W_exact 2 3 [1, 3] 0 = 5 / 8`, recovering the
valuation-dropping optimum over both `ZMod 8` and `𝔽_2[T]/(T^3)`! -/
theorem W_exact_2_3_1_3 : W_exact 2 3 [1, 3] 0 = 5 / 8 := by
  rw [← W_exactTableZ_getD_cast (by omega : 0 < 2) 3 [1, 3] 0]
  have hz : (W_exactTableZ 2 3 [1, 3]).getD 0 (((2 : ℕ) : ℤ) ^ (3 * [1, 3].length)) = 40 := by
    decide
  rw [hz]; norm_num

/-- Exact kernel-certified evaluation of `W_exact 2 3 [3, 1] 0 = 9 / 16`. -/
theorem W_exact_2_3_3_1 : W_exact 2 3 [3, 1] 0 = 9 / 16 := by
  rw [← W_exactTableZ_getD_cast (by omega : 0 < 2) 3 [3, 1] 0]
  have hz : (W_exactTableZ 2 3 [3, 1]).getD 0 (((2 : ℕ) : ℤ) ^ (3 * [3, 1].length)) = 36 := by
    decide
  rw [hz]; norm_num

/-- **Equal-Characteristic `𝔽_2[T]/(T^3)` Valuation-Dropping Phase Transition:**
Over the equal-characteristic chain ring `TruncPoly (ZMod 2) 3 ≅ 𝔽_2[T]/(T^3)`, exact adaptive
Sumcheck soundness on `[1, 3]` equals `5/8` and on `[3, 1]` equals `9/16` — identically matching
mixed-characteristic `ZMod 8`! -/
theorem maxWinProb_F2T3_1_3_and_3_1 :
    maxWinProb (TruncPoly (ZMod 2) 3) [1, 3] 1 = 5 / 8 ∧
    maxWinProb (TruncPoly (ZMod 2) 3) [3, 1] 1 = 9 / 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (3 : ℕ) := ⟨by omega⟩
  have h13 : ∀ d ∈ ([1, 3] : List ℕ), 1 ≤ d := by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  have h31 : ∀ d ∈ ([3, 1] : List ℕ), 1 ≤ d := by
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> omega
  constructor
  · rw [(adaptive_sumcheck_exact_all_degrees (R := TruncPoly (ZMod 2) 3) h13 1).1,
        truncPoly_q, ZMod.card, truncPoly_len,
        FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one, W_exact_2_3_1_3]
  · rw [(adaptive_sumcheck_exact_all_degrees (R := TruncPoly (ZMod 2) 3) h31 1).1,
        truncPoly_q, ZMod.card, truncPoly_len,
        FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one, W_exact_2_3_3_1]

/-- **Equal-Characteristic `𝔽_3[T]/(T^2)` All-Degree (`d = 4 > q = 3`) Exact Soundness:**
Direct kernel-certified evaluation of `maxWinProb (TruncPoly (ZMod 3) 2) [4] 1` and
`maxWinProb (ZMod 9) [4] 1`, proving identical exact soundness across both mixed- and
equal-characteristic chain rings at `q = 3, L = 2, d = 4 > q`. -/
theorem maxWinProb_Z9_eq_F3T2_deg4 :
    maxWinProb (ZMod 9) [4] 1 = maxWinProb (TruncPoly (ZMod 3) 2) [4] 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : NeZero (2 : ℕ) := ⟨by omega⟩
  change maxWinProb (ZMod (3 ^ 2)) [4] 1 = maxWinProb (TruncPoly (ZMod 3) 2) [4] 1
  exact maxWinProb_eq_of_q_len_val
    (R₁ := ZMod (3 ^ 2)) (R₂ := TruncPoly (ZMod 3) 2)
    (by rw [zmodPow_q, truncPoly_q, ZMod.card])
    (by rw [zmodPow_len, truncPoly_len])
    (by intro d hd; simp only [List.mem_singleton] at hd; omega)
    (by rw [FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one,
            FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one])

end RingSumcheckHensel
