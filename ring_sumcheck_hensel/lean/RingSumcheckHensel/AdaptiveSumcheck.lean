module

public import RingSumcheckHensel.HenselDP
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace RingSumcheckHensel

/-! ## Exact `m`-Round Adaptive Sumcheck Game over Arbitrary Finite Commutative Rings -/

/-- An adaptive Sumcheck prover over a commutative ring `R` for degree schedule `ds`
and initial discrepancy `Δ`. In each round `d :: ds`, the prover chooses ANY error polynomial
`poly ∈ R[X]` of degree `≤ d` with `poly(0) + poly(1) = Δ` (with NO content/valuation restriction,
faithfully modeling valuation-dropping!), and an arbitrary continuation strategy `next r`
for each verifier challenge `r : R`. -/
inductive AdaptiveProver (R : Type*) [CommRing R] : List ℕ → R → Type _
  | nil (Δ : R) : AdaptiveProver R [] Δ
  | cons {d : ℕ} {ds : List ℕ} {Δ : R}
      (poly : R[X])
      (hdeg : poly.natDegree ≤ d)
      (hsum : poly.eval 0 + poly.eval 1 = Δ)
      (next : ∀ r : R, AdaptiveProver R ds (poly.eval r)) :
      AdaptiveProver R (d :: ds) Δ

/-- Cast an adaptive prover along an equality of initial discrepancies. -/
def castProver {R : Type*} [CommRing R] {ds : List ℕ} {Δ₁ Δ₂ : R}
    (h : Δ₁ = Δ₂) (P : AdaptiveProver R ds Δ₁) : AdaptiveProver R ds Δ₂ :=
  h ▸ P

/-- Exact winning probability of an adaptive prover `P` under uniform verifier challenges in `R`. -/
noncomputable def winProb {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] :
    ∀ {ds : List ℕ} {Δ : R}, AdaptiveProver R ds Δ → ℝ
  | [], Δ, .nil _ => if Δ = 0 then 1 else 0
  | _ :: _, _, .cons _ _ _ next =>
      (∑ r : R, winProb (next r)) / (Fintype.card R : ℝ)

@[simp]
lemma winProb_nil {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] (Δ : R) :
    winProb (AdaptiveProver.nil Δ) = if Δ = 0 then 1 else 0 := rfl

@[simp]
lemma winProb_cons {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {d : ℕ} {ds : List ℕ} {Δ : R}
    (poly : R[X]) (hdeg : poly.natDegree ≤ d) (hsum : poly.eval 0 + poly.eval 1 = Δ)
    (next : ∀ r : R, AdaptiveProver R ds (poly.eval r)) :
    winProb (AdaptiveProver.cons poly hdeg hsum next) =
      (∑ r : R, winProb (next r)) / (Fintype.card R : ℝ) := rfl

@[simp]
lemma winProb_castProver {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {ds : List ℕ} {Δ₁ Δ₂ : R} (h : Δ₁ = Δ₂) (P : AdaptiveProver R ds Δ₁) :
    winProb (castProver h P) = winProb P := by
  subst h; rfl

lemma winProb_nonneg {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {ds : List ℕ} {Δ : R} (P : AdaptiveProver R ds Δ) :
    0 ≤ winProb P := by
  induction P with
  | nil Δ =>
      rw [winProb_nil]
      split_ifs <;> norm_num
  | cons _ _ _ _ ih =>
      rw [winProb_cons]
      exact div_nonneg (Finset.sum_nonneg fun r _ => ih r) (Nat.cast_nonneg _)

lemma winProb_le_one {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    {ds : List ℕ} {Δ : R} (P : AdaptiveProver R ds Δ) :
    winProb P ≤ 1 := by
  induction P with
  | nil Δ =>
      rw [winProb_nil]
      split_ifs <;> norm_num
  | cons _ _ _ _ ih =>
      rw [winProb_cons]
      have hpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
      rw [div_le_one hpos]
      calc
        ∑ r : R, winProb _ ≤ ∑ _r : R, (1 : ℝ) := Finset.sum_le_sum fun r _ => ih r
        _ = (Fintype.card R : ℝ) := by simp

/-- Trivial valid prover for any schedule with `∀ d ∈ ds, 1 ≤ d`, sending `C Δ * X` each round. -/
noncomputable def trivialProver {R : Type*} [CommRing R] :
    ∀ (ds : List ℕ), (∀ d ∈ ds, 1 ≤ d) → ∀ (Δ : R), AdaptiveProver R ds Δ
  | [], _, Δ => .nil Δ
  | d :: ds, hds, Δ =>
      have hd1 : 1 ≤ d := hds d (by simp)
      have hdeg : (Polynomial.C Δ * Polynomial.X).natDegree ≤ d := by
        calc
          (Polynomial.C Δ * Polynomial.X).natDegree
              ≤ (Polynomial.X : R[X]).natDegree := Polynomial.natDegree_C_mul_le Δ Polynomial.X
          _ ≤ 1 := Polynomial.natDegree_X_le
          _ ≤ d := hd1
      have hsum : (Polynomial.C Δ * Polynomial.X).eval 0 +
          (Polynomial.C Δ * Polynomial.X).eval 1 = Δ := by
        simp
      .cons (Polynomial.C Δ * Polynomial.X) hdeg hsum
        (fun r => trivialProver ds (fun x hx => hds x (by simp [hx]))
          ((Polynomial.C Δ * Polynomial.X).eval r))

/-- Zero-discrepancy winning prover: when `Δ = 0`, sending `0` every round wins with probability `1`. -/
noncomputable def zeroProver {R : Type*} [CommRing R] : ∀ (ds : List ℕ), AdaptiveProver R ds 0
  | [] => .nil 0
  | _ :: ds =>
      .cons 0 (by simp) (by simp) (fun r =>
        castProver (Polynomial.eval_zero (x := r)).symm (zeroProver ds))

lemma winProb_zeroProver {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    (ds : List ℕ) :
    winProb (zeroProver (R := R) ds) = 1 := by
  induction ds with
  | nil => simp [zeroProver]
  | cons d ds ih =>
      simp only [zeroProver, winProb_cons, winProb_castProver, ih,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
      exact div_self (ne_of_gt hpos)

/-- Exact supremum winning probability over all adaptive provers for `(R, ds, Δ)`. -/
noncomputable def maxWinProb (R : Type*) [CommRing R] [Fintype R] [DecidableEq R]
    (ds : List ℕ) (Δ : R) : ℝ :=
  sSup (Set.range (winProb (R := R) (ds := ds) (Δ := Δ)))

lemma winProb_le_maxWinProb {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    {ds : List ℕ} {Δ : R} (P : AdaptiveProver R ds Δ) :
    winProb P ≤ maxWinProb R ds Δ := by
  refine le_csSup ?_ ⟨P, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨Q, rfl⟩
  exact winProb_le_one Q

lemma maxWinProb_le {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    {ds : List ℕ} {Δ : R} {B : ℝ}
    (hne : Nonempty (AdaptiveProver R ds Δ))
    (hB : ∀ P : AdaptiveProver R ds Δ, winProb P ≤ B) :
    maxWinProb R ds Δ ≤ B := by
  obtain ⟨P₀⟩ := hne
  refine csSup_le ⟨winProb P₀, ⟨P₀, rfl⟩⟩ ?_
  rintro _ ⟨P, rfl⟩
  exact hB P

lemma maxWinProb_nonneg {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    {ds : List ℕ} {Δ : R} (hne : Nonempty (AdaptiveProver R ds Δ)) :
    0 ≤ maxWinProb R ds Δ := by
  obtain ⟨P₀⟩ := hne
  exact le_trans (winProb_nonneg P₀) (winProb_le_maxWinProb P₀)

lemma maxWinProb_zero_eq_one {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    (ds : List ℕ) :
    maxWinProb R ds 0 = 1 := by
  apply le_antisymm
  · exact maxWinProb_le ⟨zeroProver ds⟩ (fun P => winProb_le_one P)
  · rw [← winProb_zeroProver (R := R) ds]
    exact winProb_le_maxWinProb (zeroProver ds)

/-- Transport an adaptive prover across a ring isomorphism `e : R ≃+* S`. -/
noncomputable def mapProver {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ∀ {ds : List ℕ} {Δ : R}, AdaptiveProver R ds Δ → AdaptiveProver S ds (e Δ)
  | [], Δ, .nil _ => .nil (e Δ)
  | _ :: _, _, .cons poly hdeg hsum next =>
      .cons (poly.map e.toRingHom)
        (le_trans Polynomial.natDegree_map_le hdeg)
        (by
          have h0 : (poly.map e.toRingHom).eval 0 = e (poly.eval 0) := by simp
          have h1 : (poly.map e.toRingHom).eval 1 = e (poly.eval 1) := by simp
          rw [h0, h1, ← map_add, hsum])
        (fun s =>
          have hev : e (poly.eval (e.symm s)) = (poly.map e.toRingHom).eval s := by
            have := Polynomial.eval_map_apply (p := poly) e.toRingHom (e.symm s)
            simpa using this.symm
          castProver hev (mapProver e (next (e.symm s))))

lemma winProb_mapProver {R S : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    [CommRing S] [Fintype S] [DecidableEq S] (e : R ≃+* S)
    {ds : List ℕ} {Δ : R} (P : AdaptiveProver R ds Δ) :
    winProb (mapProver e P) = winProb P := by
  induction P with
  | nil Δ =>
      simp only [mapProver, winProb_nil]
      have hiff : e Δ = 0 ↔ Δ = 0 := map_eq_zero_iff e.toRingHom e.injective
      simp [hiff]
  | cons poly hdeg hsum next ih =>
      simp only [mapProver, winProb_cons, winProb_castProver, ih]
      have hcard : Fintype.card S = Fintype.card R := Fintype.card_congr e.symm.toEquiv
      rw [hcard]
      congr 1
      exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun _ => rfl)

lemma maxWinProb_ringEquiv {R S : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    [CommRing S] [Fintype S] [DecidableEq S] [Nonempty S]
    (e : R ≃+* S) (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) (Δ : R) :
    maxWinProb R ds Δ = maxWinProb S ds (e Δ) := by
  apply le_antisymm
  · refine maxWinProb_le ⟨trivialProver ds hds Δ⟩ fun P => ?_
    rw [← winProb_mapProver e P]
    exact winProb_le_maxWinProb (mapProver e P)
  · refine maxWinProb_le ⟨trivialProver ds hds (e Δ)⟩ fun Q => ?_
    let Q' : AdaptiveProver R ds Δ := castProver (e.symm_apply_apply Δ) (mapProver e.symm Q)
    have hprob : winProb Q' = winProb Q := by
      dsimp [Q']
      rw [winProb_castProver, winProb_mapProver]
    rw [← hprob]
    exact winProb_le_maxWinProb Q'

/-! ## Uncapped and Capped Valuation-Drift Dynamic Programs (`W_uncap`, `W_cap`) -/

/-- Uncapped adaptive Sumcheck DP: universal upper bound for ALL degree schedules `d_1, ..., d_m ≥ 1`,
including when valuation-dropping occurs (`d_i > q`). -/
noncomputable def W_uncap (q k : ℕ) : List ℕ → ℕ → ℝ
  | [], v => if k ≤ v then 1 else 0
  | d :: ds, v =>
      if k ≤ v then 1
      else Phi q (k - v) d (fun t => W_uncap q k ds (v + t))

/-- Level-0 capped adaptive Sumcheck DP: exact winning probability whenever `1 ≤ d_i ≤ q` for all `i`. -/
noncomputable def W_cap (q k : ℕ) : List ℕ → ℕ → ℝ
  | [], v => if k ≤ v then 1 else 0
  | d :: ds, v =>
      if k ≤ v then 1
      else PhiCap q (k - v) d (fun t => W_cap q k ds (v + t))

lemma W_uncap_nonneg {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    0 ≤ W_uncap q k ds v := by
  induction ds generalizing v with
  | nil =>
      unfold W_uncap
      split_ifs <;> norm_num
  | cons d ds ih =>
      unfold W_uncap
      split_ifs
      · norm_num
      · calc
          (0 : ℝ) = Phi q (k - v) d (fun _ => 0) := (Phi_const hq (k - v) d 0).symm
          _ ≤ Phi q (k - v) d (fun t => W_uncap q k ds (v + t)) :=
              Phi_mono_phi hq (k - v) d (fun t _ => ih (v + t))

lemma W_uncap_le_one {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    W_uncap q k ds v ≤ 1 := by
  induction ds generalizing v with
  | nil =>
      unfold W_uncap
      split_ifs <;> norm_num
  | cons d ds ih =>
      unfold W_uncap
      split_ifs
      · exact le_rfl
      · calc
          Phi q (k - v) d (fun t => W_uncap q k ds (v + t))
              ≤ Phi q (k - v) d (fun _ => 1) :=
                Phi_mono_phi hq (k - v) d (fun t _ => ih (v + t))
          _ = 1 := Phi_const hq (k - v) d 1

lemma W_uncap_monotone {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) :
    Monotone (W_uncap q k ds) := by
  induction ds with
  | nil =>
      intro v₁ v₂ hv
      unfold W_uncap
      split_ifs <;> norm_num
      omega
  | cons d ds ih =>
      intro v₁ v₂ hv
      unfold W_uncap
      by_cases h₂ : k ≤ v₂
      · simp only [h₂, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · calc
            Phi q (k - v₁) d (fun t => W_uncap q k ds (v₁ + t))
                ≤ Phi q (k - v₁) d (fun _ => 1) :=
                  Phi_mono_phi hq (k - v₁) d (fun t _ => W_uncap_le_one hq k ds _)
            _ = 1 := Phi_const hq (k - v₁) d 1
      · have h₁ : ¬ k ≤ v₁ := by omega
        simp only [h₁, h₂, ↓reduceIte]
        have hsplit : k - v₁ = (k - v₂) + (v₂ - v₁) := by omega
        rw [hsplit]
        refine le_trans (Phi_depth_shift_le hq (k - v₂) (v₂ - v₁) d
          (fun a b hab => ih (by omega))) ?_
        refine Phi_mono_phi hq (k - v₂) d fun t _ => ?_
        exact ih (by omega)

lemma W_cap_le_one {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    W_cap q k ds v ≤ 1 := by
  induction ds generalizing v with
  | nil =>
      unfold W_cap
      split_ifs <;> norm_num
  | cons d ds ih =>
      unfold W_cap
      split_ifs
      · exact le_rfl
      · calc
          PhiCap q (k - v) d (fun t => W_cap q k ds (v + t))
              ≤ Phi q (k - v) d (fun t => W_cap q k ds (v + t)) := PhiCap_le_Phi _ _ _ _
          _ ≤ Phi q (k - v) d (fun _ => 1) :=
                Phi_mono_phi hq (k - v) d (fun t _ => ih (v + t))
          _ = 1 := Phi_const hq (k - v) d 1

lemma W_cap_monotone {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) :
    Monotone (W_cap q k ds) := by
  induction ds with
  | nil =>
      intro v₁ v₂ hv
      unfold W_cap
      split_ifs <;> norm_num
      omega
  | cons d ds ih =>
      intro v₁ v₂ hv
      unfold W_cap
      by_cases h₂ : k ≤ v₂
      · simp only [h₂, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · calc
            PhiCap q (k - v₁) d (fun t => W_cap q k ds (v₁ + t))
                ≤ Phi q (k - v₁) d (fun t => W_cap q k ds (v₁ + t)) := PhiCap_le_Phi _ _ _ _
            _ ≤ Phi q (k - v₁) d (fun _ => 1) :=
                  Phi_mono_phi hq (k - v₁) d (fun t _ => W_cap_le_one hq k ds _)
            _ = 1 := Phi_const hq (k - v₁) d 1
      · have h₁ : ¬ k ≤ v₁ := by omega
        simp only [h₁, h₂, ↓reduceIte]
        have hsplit : k - v₁ = (k - v₂) + (v₂ - v₁) := by omega
        rw [hsplit]
        refine le_trans (PhiCap_depth_shift_le hq (k - v₂) (v₂ - v₁) d
          (fun a b hab => ih (by omega))) ?_
        refine PhiCap_mono_phi hq (k - v₂) d fun t _ => ?_
        exact ih (by omega)

lemma W_cap_le_W_uncap {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    W_cap q k ds v ≤ W_uncap q k ds v := by
  induction ds generalizing v with
  | nil => exact le_rfl
  | cons d ds ih =>
      unfold W_cap W_uncap
      split_ifs
      · exact le_rfl
      · calc
          PhiCap q (k - v) d (fun t => W_cap q k ds (v + t))
              ≤ Phi q (k - v) d (fun t => W_cap q k ds (v + t)) := PhiCap_le_Phi _ _ _ _
          _ ≤ Phi q (k - v) d (fun t => W_uncap q k ds (v + t)) :=
              Phi_mono_phi hq (k - v) d (fun t _ => ih (v + t))

/-! ## Computable Integer-Scaled Evaluator for `Phi`, `PhiCap`, and `W_cap` -/

/-- Pure `ℤ` maximum (kernel-reducible under `decide`). -/
def maxZ (a b : ℤ) : ℤ := if a ≤ b then b else a

lemma maxZ_cast (a b : ℤ) : (maxZ a b : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold maxZ
  split_ifs with h
  · have hR : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.2 h
    exact (max_eq_right hR).symm
  · have hR : (b : ℝ) ≤ (a : ℝ) := Int.cast_le.2 (by omega)
    exact (max_eq_left hR).symm

/-- Pure `ℤ` mirror of `maxOverIcc`. -/
def maxOverIccZ : ℕ → ℤ → (ℕ → ℤ) → ℤ
  | 0, init, _ => init
  | d + 1, init, f => maxZ (maxOverIccZ d init f) (f (d + 1))

lemma maxOverIccZ_cast_div (d : ℕ) (init : ℤ) (f : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (maxOverIccZ d init f : ℝ) / S =
      maxOverIcc d ((init : ℝ) / S) (fun c => (f c : ℝ) / S) := by
  have hmax_div : ∀ x y : ℝ, max x y / S = max (x / S) (y / S) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hS))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hS))]
  induction d with
  | zero => rfl
  | succ d ih =>
      unfold maxOverIccZ maxOverIcc
      rw [maxZ_cast, hmax_div, ih]

/-- Pure `ℤ` mirror of `bestGain`. -/
def bestGainZ : ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, _, _ => 0
  | s + 1, d, gain =>
      maxOverIccZ d (bestGainZ s d gain) (fun c => gain c + bestGainZ s (d - c) gain)

lemma bestGainZ_cast_div (s d : ℕ) (gain : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (bestGainZ s d gain : ℝ) / S = bestGain s d (fun c => (gain c : ℝ) / S) := by
  induction s generalizing d with
  | zero => simp [bestGainZ, bestGain]
  | succ s ih =>
      unfold bestGainZ bestGain
      rw [maxOverIccZ_cast_div _ _ _ hS, ih]
      congr 1
      funext c
      rw [Int.cast_add, add_div, ih]

/-- Structurally recursive integer-scaled mirror of `q^k * Phi q k d φ` (kernel-reducible by `decide`!). -/
def PhiZAux (q : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℤ) → ℤ
  | 0, _, _, φ => φ 0
  | fuel + 1, k, d, φ =>
      if k = 0 then φ 0
      else (q : ℤ) ^ k * φ 0 + bestGainZ q d (fun c =>
        if c = 0 then 0
        else if k ≤ c then (q : ℤ) ^ (k - 1) * (φ k - φ 0)
        else (q : ℤ) ^ (c - 1) * PhiZAux q fuel (k - c) c (fun t => φ (min k (c + t))) -
          (q : ℤ) ^ (k - 1) * φ 0)

lemma PhiZAux_cast_div {q : ℕ} (hq : 0 < q) :
    ∀ (fuel k d : ℕ), k ≤ fuel → ∀ (φ : ℕ → ℤ) {S : ℝ}, 0 < S →
      (PhiZAux q fuel k d φ : ℝ) / ((q : ℝ) ^ k * S) =
        Phi q k d (fun t => (φ t : ℝ) / S)
  | 0, k, d, hk, φ, S, hS => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp [PhiZAux, Phi_zero]
  | fuel + 1, k, d, hk, φ, S, hS => by
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
      have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
      cases k with
      | zero => simp [PhiZAux, Phi_zero]
      | succ k' =>
          have hden_pos : 0 < (q : ℝ) ^ k' * S := mul_pos (pow_pos hqpos k') hS
          have hden_ne : (q : ℝ) ^ k' * S ≠ 0 := ne_of_gt hden_pos
          simp only [PhiZAux, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Phi_succ, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
          have hsplit : ((q : ℝ) ^ (k' + 1) * (φ 0 : ℝ) +
              (bestGainZ q d (fun c =>
                if c = 0 then 0
                else if k' + 1 ≤ c then (q : ℤ) ^ k' * (φ (k' + 1) - φ 0)
                else (q : ℤ) ^ (c - 1) * PhiZAux q fuel (k' + 1 - c) c
                  (fun t => φ (min (k' + 1) (c + t))) - (q : ℤ) ^ k' * φ 0) : ℝ)) /
              ((q : ℝ) ^ (k' + 1) * S) =
              (φ 0 : ℝ) / S +
              ((bestGainZ q d (fun c =>
                if c = 0 then 0
                else if k' + 1 ≤ c then (q : ℤ) ^ k' * (φ (k' + 1) - φ 0)
                else (q : ℤ) ^ (c - 1) * PhiZAux q fuel (k' + 1 - c) c
                  (fun t => φ (min (k' + 1) (c + t))) - (q : ℤ) ^ k' * φ 0) : ℝ) /
                ((q : ℝ) ^ k' * S)) / (q : ℝ) := by
            rw [pow_succ]
            field_simp [hq0, ne_of_gt hS]
          simp only [Nat.add_sub_cancel]
          rw [hsplit, bestGainZ_cast_div _ _ _ hden_pos]
          congr 2
          congr 1
          funext c
          by_cases hc0 : c = 0
          · simp [hc0]
          · simp only [hc0, ↓reduceIte]
            by_cases hck : k' + 1 ≤ c
            · have hsub0 : k' + 1 - c = 0 := by omega
              have hmin : min (k' + 1) (c + 0) = k' + 1 := by omega
              simp only [hck, ↓reduceIte, hsub0, Phi_zero, hmin,
                Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub]
              field_simp [hq0, ne_of_gt hS]
            · simp only [hck, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
              have hih := PhiZAux_cast_div hq fuel (k' + 1 - c) c (by omega)
                (fun t => φ (min (k' + 1) (c + t))) hS
              rw [← hih]
              have hexp : (q : ℝ) ^ k' = (q : ℝ) ^ (c - 1) * (q : ℝ) ^ (k' + 1 - c) := by
                rw [← pow_add]; congr 1; omega
              rw [hexp]
              have hqc : (q : ℝ) ^ (c - 1) ≠ 0 := pow_ne_zero _ hq0
              have hqkc : (q : ℝ) ^ (k' + 1 - c) ≠ 0 := pow_ne_zero _ hq0
              field_simp [hqc, hqkc, ne_of_gt hS]

/-- Integer-scaled evaluator for `Phi`: `(PhiZ q k d φ : ℝ) / (q^k * S) = Phi q k d (φ / S)`. -/
def PhiZ (q k d : ℕ) (φ : ℕ → ℤ) : ℤ := PhiZAux q k k d φ

lemma PhiZ_cast_div {q : ℕ} (hq : 0 < q) (k d : ℕ) (φ : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (PhiZ q k d φ : ℝ) / ((q : ℝ) ^ k * S) = Phi q k d (fun t => (φ t : ℝ) / S) :=
  PhiZAux_cast_div hq k k d le_rfl φ hS

/-- Integer-scaled evaluator for `PhiCap`: `(PhiCapZ q k d φ : ℝ) / (q^k * S) = PhiCap q k d (φ / S)`. -/
def PhiCapZ (q k d : ℕ) (φ : ℕ → ℤ) : ℤ :=
  if k = 0 then φ 0
  else (q : ℤ) ^ k * φ 0 + bestGainZ (q - 1) d (fun c =>
    if c = 0 then 0
    else if k ≤ c then (q : ℤ) ^ (k - 1) * (φ k - φ 0)
    else (q : ℤ) ^ (c - 1) * PhiZ q (k - c) c (fun t => φ (min k (c + t))) -
      (q : ℤ) ^ (k - 1) * φ 0)

lemma PhiCapZ_cast_div {q : ℕ} (hq : 0 < q) (k d : ℕ) (φ : ℕ → ℤ) {S : ℝ} (hS : 0 < S) :
    (PhiCapZ q k d φ : ℝ) / ((q : ℝ) ^ k * S) = PhiCap q k d (fun t => (φ t : ℝ) / S) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  cases k with
  | zero => simp [PhiCapZ, PhiCap_zero]
  | succ k' =>
      have hden_pos : 0 < (q : ℝ) ^ k' * S := mul_pos (pow_pos hqpos k') hS
      simp only [PhiCapZ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        PhiCap_succ, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Nat.add_sub_cancel]
      have hsplit : ((q : ℝ) ^ (k' + 1) * (φ 0 : ℝ) +
          (bestGainZ (q - 1) d (fun c =>
            if c = 0 then 0
            else if k' + 1 ≤ c then (q : ℤ) ^ k' * (φ (k' + 1) - φ 0)
            else (q : ℤ) ^ (c - 1) * PhiZ q (k' + 1 - c) c
              (fun t => φ (min (k' + 1) (c + t))) - (q : ℤ) ^ k' * φ 0) : ℝ)) /
          ((q : ℝ) ^ (k' + 1) * S) =
          (φ 0 : ℝ) / S +
          ((bestGainZ (q - 1) d (fun c =>
            if c = 0 then 0
            else if k' + 1 ≤ c then (q : ℤ) ^ k' * (φ (k' + 1) - φ 0)
            else (q : ℤ) ^ (c - 1) * PhiZ q (k' + 1 - c) c
              (fun t => φ (min (k' + 1) (c + t))) - (q : ℤ) ^ k' * φ 0) : ℝ) /
            ((q : ℝ) ^ k' * S)) / (q : ℝ) := by
        rw [pow_succ]
        field_simp [hq0, ne_of_gt hS]
      rw [hsplit, bestGainZ_cast_div _ _ _ hden_pos]
      congr 2
      congr 1
      funext c
      by_cases hc0 : c = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte]
        by_cases hck : k' + 1 ≤ c
        · have hsub0 : k' + 1 - c = 0 := by omega
          have hmin : min (k' + 1) (c + 0) = k' + 1 := by omega
          simp only [hck, ↓reduceIte, hsub0, Phi_zero, hmin,
            Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub]
          field_simp [hq0, ne_of_gt hS]
        · simp only [hck, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
          have hih := PhiZ_cast_div hq (k' + 1 - c) c (fun t => φ (min (k' + 1) (c + t))) hS
          rw [← hih]
          have hexp : (q : ℝ) ^ k' = (q : ℝ) ^ (c - 1) * (q : ℝ) ^ (k' + 1 - c) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]
          have hqc : (q : ℝ) ^ (c - 1) ≠ 0 := pow_ne_zero _ hq0
          have hqkc : (q : ℝ) ^ (k' + 1 - c) ≠ 0 := pow_ne_zero _ hq0
          field_simp [hqc, hqkc, ne_of_gt hS]

/-- Memoized table-based integer evaluator for `W_cap`: entry `v` equals `q^(k * ds.length) * W_cap q k ds v`.
Because each round builds a flat `List ℤ` of length `k + 1`, `decide` reduces even deep 4-round
`ZMod 256` schedules in milliseconds! -/
def W_capTableZ (q k : ℕ) : List ℕ → List ℤ
  | [] => List.ofFn (fun v : Fin (k + 1) => if k ≤ v.1 then 1 else 0)
  | d :: ds =>
      let prev := W_capTableZ q k ds
      let lookup : ℕ → ℤ := fun u => prev.getD u ((q : ℤ) ^ (k * ds.length))
      List.ofFn (fun v : Fin (k + 1) =>
        if k ≤ v.1 then (q : ℤ) ^ (k * (ds.length + 1))
        else (q : ℤ) ^ v.1 * PhiCapZ q (k - v.1) d (fun t => lookup (v.1 + t)))

lemma W_capTableZ_length (q k : ℕ) (ds : List ℕ) : (W_capTableZ q k ds).length = k + 1 := by
  cases ds <;> simp [W_capTableZ]

lemma W_capTableZ_getD_cast {q : ℕ} (hq : 0 < q) (k : ℕ) (ds : List ℕ) (v : ℕ) :
    ((W_capTableZ q k ds).getD v ((q : ℤ) ^ (k * ds.length)) : ℝ) /
      ((q : ℝ) ^ (k * ds.length)) = W_cap q k ds v := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  induction ds generalizing v with
  | nil =>
      unfold W_capTableZ W_cap
      simp only [List.length_nil, mul_zero, pow_zero, div_one]
      by_cases hv : v < k + 1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv]),
            Option.getD_some, List.getElem_ofFn]
        split_ifs <;> simp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        have hkv : k ≤ v := by omega
        simp [hkv]
  | cons d ds ih =>
      unfold W_capTableZ W_cap
      simp only [List.length_cons]
      by_cases hv : v < k + 1
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hv]),
            Option.getD_some, List.getElem_ofFn]
        by_cases hkv : k ≤ v
        · simp only [hkv, ↓reduceIte, Int.cast_pow, Int.cast_natCast]
          exact div_self (pow_ne_zero _ hq0)
        · simp only [hkv, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
          have hS : (0 : ℝ) < (q : ℝ) ^ (k * ds.length) := pow_pos hqpos _
          have hphi := PhiCapZ_cast_div hq (k - v) d
            (fun t => (W_capTableZ q k ds).getD (v + t) ((q : ℤ) ^ (k * ds.length))) hS
          simp_rw [ih] at hphi
          rw [← hphi]
          have hexp : (q : ℝ) ^ (k * (ds.length + 1)) =
              (q : ℝ) ^ v * ((q : ℝ) ^ (k - v) * (q : ℝ) ^ (k * ds.length)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            have : k * (ds.length + 1) = k + k * ds.length := by ring
            omega
          rw [hexp]
          have hqv : (q : ℝ) ^ v ≠ 0 := pow_ne_zero _ hq0
          field_simp [hqv, ne_of_gt hS]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
        have hkv : k ≤ v := by omega
        simp only [hkv, ↓reduceIte, Int.cast_pow, Int.cast_natCast]
        exact div_self (pow_ne_zero _ hq0)

/-! ## Theorem 3a & 3b over Any `FiniteChainRing R` -/

section ChainRingSumcheck

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]

open FiniteChainRing

/-- **Theorem 3a (Universal Uncapped Upper Bound for ALL `d_1, ..., d_m`):**
Even when the adaptive prover arbitrarily drops valuations (`u_i < v_{i-1}`), its winning
probability is bounded by `W_uncap (q R) (len R) ds (val Δ)`. -/
theorem adaptive_sumcheck_le_uncapped_DP
    {ds : List ℕ} {Δ : R} (P : AdaptiveProver R ds Δ) :
    winProb P ≤ W_uncap (q R) (len (R := R)) ds (val Δ) := by
  induction P with
  | nil Δ =>
      rw [winProb_nil]
      unfold W_uncap
      by_cases hΔ : Δ = 0
      · subst hΔ
        simp [val_zero]
      · have hlt : val Δ < len (R := R) := val_lt_len_of_ne_zero hΔ
        have hnot : ¬ len (R := R) ≤ val Δ := by omega
        simp [hΔ, hnot]
  | cons poly hdeg hsum next ih =>
      rename_i d ds Δ
      rw [winProb_cons]
      unfold W_uncap
      by_cases hlen : len (R := R) ≤ val Δ
      · simp only [hlen, ↓reduceIte]
        have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
        rw [div_le_one hRpos]
        calc
          ∑ r : R, winProb (next r) ≤ ∑ _r : R, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ => winProb_le_one (next r)
          _ = (Fintype.card R : ℝ) := by simp
      · simp only [hlen, ↓reduceIte]
        have hΔ_ne : Δ ≠ 0 := by
          intro h0; rw [h0, val_zero] at hlen; exact hlen le_rfl
        have hpoly_ne : poly ≠ 0 := by
          intro h0; rw [h0, Polynomial.eval_zero, Polynomial.eval_zero, add_zero] at hsum
          exact hΔ_ne hsum.symm
        obtain ⟨u, f, hu_lt, hf_prim, hf_deg, hpoly_eq, hu_le_eval⟩ :=
          exists_content_factorization hpoly_ne
        have hu_le_v : u ≤ val Δ := by
          rw [← hsum]
          exact le_trans (le_min (hu_le_eval 0) (hu_le_eval 1)) (val_add_ge_min _ _)
        have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
        have hstep : (∑ r : R, winProb (next r)) / (Fintype.card R : ℝ) ≤
            (∑ r : R, W_uncap (q R) (len (R := R)) ds
              (val Δ + min (len (R := R) - val Δ) (val (f.eval r)))) / (Fintype.card R : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
          refine Finset.sum_le_sum fun r _ => ?_
          refine le_trans (ih r) ?_
          refine W_uncap_monotone (q_pos (R := R)) (len (R := R)) ds ?_
          rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]
          omega
        refine le_trans hstep ?_
        exact hensel_expectation_le_Phi (k := len (R := R) - val Δ) (d := d)
          (Nat.sub_le _ _) hf_prim (le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg))
          (fun a b hab => W_uncap_monotone (q_pos (R := R)) (len (R := R)) ds (by omega))

/-- General matching prover achieving `W_cap`: for ANY degree schedule `ds` with `∀ d ∈ ds, 1 ≤ d`
and ANY initial discrepancy `Δ : R`, there exists an adaptive prover achieving `W_cap`. -/
theorem exists_adaptive_prover_eq_W_cap
    (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) (Δ : R) :
    ∃ P : AdaptiveProver R ds Δ, winProb P = W_cap (q R) (len (R := R)) ds (val Δ) := by
  induction ds generalizing Δ with
  | nil =>
      refine ⟨.nil Δ, ?_⟩
      rw [winProb_nil]
      unfold W_cap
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
        unfold W_cap
        simp [val_zero]
      · have hv_lt : val Δ < len (R := R) := val_lt_len_of_ne_zero hΔ
        have hv_not : ¬ len (R := R) ≤ val Δ := by omega
        obtain ⟨u, hu, hΔ_eq⟩ := exists_unit_mul_pow_val hΔ
        obtain ⟨f, hf_prim, hf_deg, hf_sum, hf_avg⟩ :=
          exists_sumcheck_poly_eq_PhiCap (k := len (R := R) - val Δ) (d := d)
            (Nat.sub_le _ _) hd1 hu
            (φ := fun t => W_cap (q R) (len (R := R)) ds (val Δ + t))
            (fun a b hab => W_cap_monotone (q_pos (R := R)) (len (R := R)) ds (by omega))
        set poly : R[X] := Polynomial.C ((π (R := R)) ^ val Δ) * f
        have hpoly_deg : poly.natDegree ≤ d :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hf_deg)
        have hpoly_sum : poly.eval 0 + poly.eval 1 = Δ := by
          have he0 : poly.eval 0 = (π (R := R)) ^ val Δ * f.eval 0 := by simp [poly]
          have he1 : poly.eval 1 = (π (R := R)) ^ val Δ * f.eval 1 := by simp [poly]
          rw [he0, he1, ← mul_add, hf_sum, ← hΔ_eq]
        let next : ∀ r : R, AdaptiveProver R ds (poly.eval r) :=
          fun r => Classical.choose (ih hds' (poly.eval r))
        have hnext : ∀ r : R, winProb (next r) = W_cap (q R) (len (R := R)) ds (val (poly.eval r)) :=
          fun r => Classical.choose_spec (ih hds' (poly.eval r))
        refine ⟨.cons poly hpoly_deg hpoly_sum next, ?_⟩
        rw [winProb_cons]
        unfold W_cap
        simp only [hv_not, ↓reduceIte]
        simp_rw [hnext]
        have hval_rew : ∀ r : R,
            val (poly.eval r) = val Δ + min (len (R := R) - val Δ) (val (f.eval r)) := by
          intro r
          have he : poly.eval r = (π (R := R)) ^ val Δ * f.eval r := by simp [poly]
          rw [he, val_pow_π_mul]
          omega
        simp_rw [hval_rew]
        exact hf_avg

lemma W_cap_le_maxWinProb (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) (Δ : R) :
    W_cap (q R) (len (R := R)) ds (val Δ) ≤ maxWinProb R ds Δ := by
  obtain ⟨P, hP⟩ := exists_adaptive_prover_eq_W_cap (R := R) ds hds Δ
  rw [← hP]
  exact winProb_le_maxWinProb P

/-- Key single-round lemma for `d ≤ q`: valuation-dropping `u < v` CANNOT beat `PhiCap`! -/
lemma single_round_le_PhiCap_of_le_q
    {d : ℕ} (hd1 : 1 ≤ d) (hdq : d ≤ q R)
    {Δ : R} (hΔ : Δ ≠ 0)
    {poly : R[X]} (hdeg : poly.natDegree ≤ d) (hsum : poly.eval 0 + poly.eval 1 = Δ)
    {φ : ℕ → ℝ} (hmono : Monotone φ) :
    (∑ r : R, φ (val (poly.eval r))) / (Fintype.card R : ℝ) ≤
      PhiCap (q R) (len (R := R) - val Δ) d (fun t => φ (val Δ + t)) := by
  have hv_lt : val Δ < len (R := R) := val_lt_len_of_ne_zero hΔ
  have hpoly_ne : poly ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero, Polynomial.eval_zero, add_zero] at hsum
    exact hΔ hsum.symm
  obtain ⟨u, f, hu_lt, hf_prim, hf_deg, hpoly_eq, hu_le_eval⟩ :=
    exists_content_factorization hpoly_ne
  have hu_le_v : u ≤ val Δ := by
    rw [← hsum]
    exact le_trans (le_min (hu_le_eval 0) (hu_le_eval 1)) (val_add_ge_min _ _)
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
  have hqpos : 0 < q R := q_pos (R := R)
  have hq0 : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hqpos)
  by_cases huv : u = val Δ
  · have hunit : IsUnit (f.eval 0 + f.eval 1) := by
      rw [← val_eq_zero_iff_isUnit]
      have he0 : poly.eval 0 = (π (R := R)) ^ val Δ * f.eval 0 := by
        rw [hpoly_eq, huv, Polynomial.eval_mul, Polynomial.eval_C]
      have he1 : poly.eval 1 = (π (R := R)) ^ val Δ * f.eval 1 := by
        rw [hpoly_eq, huv, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 : Δ = (π (R := R)) ^ val Δ * (f.eval 0 + f.eval 1) :=
        calc
          Δ = poly.eval 0 + poly.eval 1 := hsum.symm
          _ = (π (R := R)) ^ val Δ * f.eval 0 + (π (R := R)) ^ val Δ * f.eval 1 := by rw [he0, he1]
          _ = (π (R := R)) ^ val Δ * (f.eval 0 + f.eval 1) := (mul_add _ _ _).symm
      have h2 := congrArg val h1
      rw [val_pow_π_mul] at h2
      omega
    have hrew : ∀ r : R, val (poly.eval r) = val Δ + min (len (R := R) - val Δ) (val (f.eval r)) := by
      intro r
      rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C, huv, val_pow_π_mul]
      omega
    simp_rw [hrew]
    exact hensel_expectation_le_PhiCap (k := len (R := R) - val Δ) (d := d)
      (Nat.sub_le _ _) hf_prim (le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg)) hunit
      (fun a b hab => hmono (by omega))
  · have hu_lt_v : u + 1 ≤ val Δ := by omega
    let S : Finset (F (R := R)) := Finset.univ.filter (fun α : F (R := R) => (redPoly f).IsRoot α)
    by_cases hS : S.card ≤ q R - 1
    · have hstep : (∑ r : R, φ (val (poly.eval r))) / (Fintype.card R : ℝ) ≤
          (∑ r : R, φ (val Δ + min (len (R := R) - val Δ) (val (f.eval r)))) /
            (Fintype.card R : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
        refine Finset.sum_le_sum fun r _ => ?_
        refine hmono ?_
        rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]
        omega
      refine le_trans hstep ?_
      exact hensel_expectation_le_PhiWithCap (sMax := q R - 1) (k := len (R := R) - val Δ) (d := d)
        (Nat.sub_le _ _) hf_prim (le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg)) hS
        (fun a b hab => hmono (by omega))
    · have hS_eq : S = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : S.card ≤ q R := Finset.card_le_univ S
        change S.card = q R
        omega
      have hall_roots : ∀ α : F (R := R), (redPoly f).IsRoot α := by
        intro α
        have hmem : α ∈ S := by rw [hS_eq]; exact Finset.mem_univ α
        exact (Finset.mem_filter.1 hmem).2
      have hmult_pos : ∀ α : F (R := R), 1 ≤ (redPoly f).rootMultiplicity α := by
        intro α
        have := (Polynomial.rootMultiplicity_pos hf_prim).2 (hall_roots α)
        omega
      have hmult_sum : ∑ α : F (R := R), (redPoly f).rootMultiplicity α ≤ q R := by
        calc
          ∑ α : F (R := R), (redPoly f).rootMultiplicity α
              = ∑ α ∈ S, (redPoly f).rootMultiplicity α := by rw [hS_eq]
          _ ≤ (redPoly f).natDegree := sum_rootMultiplicity_le_natDegree hf_prim
          _ ≤ d := le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg)
          _ ≤ q R := hdq
      have hmult_one : ∀ α : F (R := R), (redPoly f).rootMultiplicity α = 1 := by
        intro α
        by_contra hne
        have hge2 : 2 ≤ (redPoly f).rootMultiplicity α := by have := hmult_pos α; omega
        have hsum_ge : q R + 1 ≤ ∑ β : F (R := R), (redPoly f).rootMultiplicity β := by
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun β : F (R := R) => (redPoly f).rootMultiplicity β) (Finset.mem_univ α)
          have herase : q R - 1 ≤ ∑ β ∈ Finset.univ.erase α, (redPoly f).rootMultiplicity β := by
            calc
              q R - 1 = (Finset.univ.erase α).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ α), Finset.card_univ]
              _ = ∑ _β ∈ Finset.univ.erase α, 1 := by simp
              _ ≤ ∑ β ∈ Finset.univ.erase α, (redPoly f).rootMultiplicity β :=
                Finset.sum_le_sum fun β _ => hmult_pos β
          have := two_le_q (R := R)
          omega
        omega
      have hfiber_le : ∀ α : F (R := R),
          (∑ r ∈ Finset.univ.filter (fun r : R => red r = α), φ (val (poly.eval r))) /
            (Fintype.card R : ℝ) ≤
          Phi (q R) (len (R := R) - val Δ) 1 (fun t => φ (val Δ + t)) / (q R : ℝ) := by
        intro α
        obtain ⟨a, ha⟩ := red_surjective (R := R) α
        rw [avg_fiber_eq_shift_avg ha]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (q R))
        obtain ⟨c, hc1, hck, hcm, hcase⟩ :=
          hensel_hasse_factorization hf_prim (k := len (R := R) - u)
            (by omega) (Nat.sub_le _ _) (hall_roots α) ha
        rw [hmult_one α] at hcm
        have hc_eq1 : c = 1 := by omega
        rcases hcase with ⟨hck_eq, _⟩ | ⟨_, G, hG_prim, hG_deg, hG_eval⟩
        · omega
        · rw [hc_eq1] at hG_deg hG_eval
          have hstep_y : (∑ y : R, φ (val (poly.eval (a + (π (R := R)) * y)))) / (Fintype.card R : ℝ) ≤
              (∑ y : R, φ (val Δ + min (len (R := R) - val Δ) (val (G.eval y)))) /
                (Fintype.card R : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
            refine Finset.sum_le_sum fun y _ => ?_
            refine hmono ?_
            have heval : poly.eval (a + (π (R := R)) * y) =
                (π (R := R)) ^ (u + 1) * G.eval y := by
              rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C, hG_eval y,
                  pow_one, ← mul_assoc, ← pow_succ]
            rw [heval, val_pow_π_mul]
            omega
          refine le_trans hstep_y ?_
          exact hensel_expectation_le_Phi (k := len (R := R) - val Δ) (d := 1)
            (Nat.sub_le _ _) hG_prim hG_deg (fun a b hab => hmono (by omega))
      rw [avg_eq_sum_fibers]
      calc
        ∑ α : F (R := R),
            (∑ r ∈ Finset.univ.filter (fun r : R => red r = α), φ (val (poly.eval r))) /
              (Fintype.card R : ℝ)
            ≤ ∑ _α : F (R := R),
                Phi (q R) (len (R := R) - val Δ) 1 (fun t => φ (val Δ + t)) / (q R : ℝ) :=
              Finset.sum_le_sum fun α _ => hfiber_le α
        _ = (q R : ℝ) * (Phi (q R) (len (R := R) - val Δ) 1 (fun t => φ (val Δ + t)) / (q R : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = Phi (q R) (len (R := R) - val Δ) 1 (fun t => φ (val Δ + t)) := mul_div_cancel₀ _ hq0
        _ = PhiCap (q R) (len (R := R) - val Δ) 1 (fun t => φ (val Δ + t)) :=
              Phi_deg_one_eq_PhiCap (two_le_q (R := R)) _ _
        _ ≤ PhiCap (q R) (len (R := R) - val Δ) d (fun t => φ (val Δ + t)) :=
              PhiCap_mono_d (q R) _ hd1 _

/-- Upper bound for `d_i ≤ q`: every adaptive prover obeys `winProb P ≤ W_cap`. -/
theorem winProb_le_W_cap_of_le_q
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ q R)
    {Δ : R} (P : AdaptiveProver R ds Δ) :
    winProb P ≤ W_cap (q R) (len (R := R)) ds (val Δ) := by
  induction P with
  | nil Δ =>
      rw [winProb_nil]
      unfold W_cap
      by_cases hΔ : Δ = 0
      · subst hΔ; simp [val_zero]
      · have hlt := val_lt_len_of_ne_zero hΔ
        have hnot : ¬ len (R := R) ≤ val Δ := by omega
        simp [hΔ, hnot]
  | cons poly hdeg hsum next ih =>
      rename_i d ds Δ
      have hd1 : 1 ≤ d := (hds d (by simp)).1
      have hdq : d ≤ q R := (hds d (by simp)).2
      have hds' : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ q R := fun x hx => hds x (by simp [hx])
      rw [winProb_cons]
      unfold W_cap
      by_cases hlen : len (R := R) ≤ val Δ
      · simp only [hlen, ↓reduceIte]
        have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
        rw [div_le_one hRpos]
        calc
          ∑ r : R, winProb (next r) ≤ ∑ _r : R, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ => winProb_le_one (next r)
          _ = (Fintype.card R : ℝ) := by simp
      · simp only [hlen, ↓reduceIte]
        have hΔ_ne : Δ ≠ 0 := by
          intro h0; rw [h0, val_zero] at hlen; exact hlen le_rfl
        have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (card_R_pos (R := R))
        have hstep : (∑ r : R, winProb (next r)) / (Fintype.card R : ℝ) ≤
            (∑ r : R, W_cap (q R) (len (R := R)) ds (val (poly.eval r))) / (Fintype.card R : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
          exact Finset.sum_le_sum fun r _ => ih r hds'
        refine le_trans hstep ?_
        exact single_round_le_PhiCap_of_le_q hd1 hdq hΔ_ne hdeg hsum
          (W_cap_monotone (q_pos (R := R)) (len (R := R)) ds)

/-- **Theorem 3b (Sharp Exactness for `1 ≤ d_i ≤ q`):**
Whenever every round degree satisfies `1 ≤ d_i ≤ q`, valuation-dropping NEVER helps,
and the exact maximum adaptive Sumcheck winning probability equals `W_cap`, attained by
an explicit adaptive prover. -/
theorem adaptive_sumcheck_exact_of_le_q
    {ds : List ℕ} (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ q R) (Δ : R) :
    maxWinProb R ds Δ = W_cap (q R) (len (R := R)) ds (val Δ) ∧
    ∃ P : AdaptiveProver R ds Δ, winProb P = W_cap (q R) (len (R := R)) ds (val Δ) := by
  have hpos : ∀ d ∈ ds, 1 ≤ d := fun d hd => (hds d hd).1
  refine ⟨le_antisymm ?_ (W_cap_le_maxWinProb ds hpos Δ),
          exists_adaptive_prover_eq_W_cap ds hpos Δ⟩
  exact maxWinProb_le ⟨trivialProver ds hpos Δ⟩ (fun P => winProb_le_W_cap_of_le_q hds P)

/-- Sharper single-round bound taking the max over all valid content drops `u ≤ val Δ`:
for `u = val Δ` we get `PhiCap (q R) (len - val Δ) d`, and for each `u < val Δ` we get
`Phi (q R) (len - u) d (fun t => φ (u + t))`. -/
lemma single_round_le_drop_bound
    {d : ℕ} {Δ : R} (hΔ : Δ ≠ 0)
    {poly : R[X]} (hdeg : poly.natDegree ≤ d) (hsum : poly.eval 0 + poly.eval 1 = Δ)
    {φ : ℕ → ℝ} (hmono : Monotone φ) {B : ℝ}
    (hcap : PhiCap (q R) (len (R := R) - val Δ) d (fun t => φ (val Δ + t)) ≤ B)
    (hdrop : ∀ u < val Δ, Phi (q R) (len (R := R) - u) d (fun t => φ (u + t)) ≤ B) :
    (∑ r : R, φ (val (poly.eval r))) / (Fintype.card R : ℝ) ≤ B := by
  have hv_lt : val Δ < len (R := R) := val_lt_len_of_ne_zero hΔ
  have hpoly_ne : poly ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero, Polynomial.eval_zero, add_zero] at hsum
    exact hΔ hsum.symm
  obtain ⟨u, f, hu_lt, hf_prim, hf_deg, hpoly_eq, hu_le_eval⟩ :=
    exists_content_factorization hpoly_ne
  have hu_le_v : u ≤ val Δ := by
    rw [← hsum]
    exact le_trans (le_min (hu_le_eval 0) (hu_le_eval 1)) (val_add_ge_min _ _)
  have hrew : ∀ r : R, val (poly.eval r) = u + min (len (R := R) - u) (val (f.eval r)) := by
    intro r
    rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]
    omega
  simp_rw [hrew]
  by_cases huv : u = val Δ
  · subst huv
    have hunit : IsUnit (f.eval 0 + f.eval 1) := by
      rw [← val_eq_zero_iff_isUnit]
      have he0 : poly.eval 0 = (π (R := R)) ^ val Δ * f.eval 0 := by
        rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
      have he1 : poly.eval 1 = (π (R := R)) ^ val Δ * f.eval 1 := by
        rw [hpoly_eq, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 : Δ = (π (R := R)) ^ val Δ * (f.eval 0 + f.eval 1) :=
        calc
          Δ = poly.eval 0 + poly.eval 1 := hsum.symm
          _ = (π (R := R)) ^ val Δ * f.eval 0 + (π (R := R)) ^ val Δ * f.eval 1 := by rw [he0, he1]
          _ = (π (R := R)) ^ val Δ * (f.eval 0 + f.eval 1) := (mul_add _ _ _).symm
      have h2 := congrArg val h1
      rw [val_pow_π_mul] at h2
      omega
    exact le_trans (hensel_expectation_le_PhiCap (k := len (R := R) - val Δ) (d := d)
      (Nat.sub_le _ _) hf_prim (le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg)) hunit
      (fun a b hab => hmono (by omega))) hcap
  · exact le_trans (hensel_expectation_le_Phi (k := len (R := R) - u) (d := d)
      (Nat.sub_le _ _) hf_prim (le_trans Polynomial.natDegree_map_le (le_trans hf_deg hdeg))
      (fun a b hab => hmono (by omega))) (hdrop u (by omega))

end ChainRingSumcheck

/-! ## Theorem 3c (Phase Transition at `d > q`: Explicit Valuation-Dropping over `ZMod 8`) -/

section PhaseTransitionZ8

lemma PhiCap_2_2_3_ind :
    PhiCap 2 2 3 (fun t => if 2 ≤ t then (1 : ℝ) else 0) = 1 / 2 := by
  have hfn : (fun t => if 2 ≤ t then (1 : ℝ) else 0) =
      (fun t => ((if 2 ≤ t then (1 : ℤ) else 0 : ℤ) : ℝ) / 1) := by
    funext t; split_ifs <;> simp
  rw [hfn, ← PhiCapZ_cast_div (by omega : 0 < 2) 2 3 _ one_pos]
  have hz : PhiCapZ 2 2 3 (fun t => if 2 ≤ t then 1 else 0) = 2 := by decide
  rw [hz]; norm_num

lemma PhiCap_2_3_3_ind :
    PhiCap 2 3 3 (fun t => if 3 ≤ t then (1 : ℝ) else 0) = 1 / 2 := by
  have hfn : (fun t => if 3 ≤ t then (1 : ℝ) else 0) =
      (fun t => ((if 3 ≤ t then (1 : ℤ) else 0 : ℤ) : ℝ) / 1) := by
    funext t; split_ifs <;> simp
  rw [hfn, ← PhiCapZ_cast_div (by omega : 0 < 2) 3 3 _ one_pos]
  have hz : PhiCapZ 2 3 3 (fun t => if 3 ≤ t then 1 else 0) = 4 := by decide
  rw [hz]; norm_num

lemma PhiCap_2_1_3_ind :
    PhiCap 2 1 3 (fun t => if 1 ≤ t then (1 : ℝ) else 0) = 1 / 2 := by
  have hfn : (fun t => if 1 ≤ t then (1 : ℝ) else 0) =
      (fun t => ((if 1 ≤ t then (1 : ℤ) else 0 : ℤ) : ℝ) / 1) := by
    funext t; split_ifs <;> simp
  rw [hfn, ← PhiCapZ_cast_div (by omega : 0 < 2) 1 3 _ one_pos]
  have hz : PhiCapZ 2 1 3 (fun t => if 1 ≤ t then 1 else 0) = 1 := by decide
  rw [hz]; norm_num

lemma Phi_2_3_3_ind :
    Phi 2 3 3 (fun t => if 3 ≤ t then (1 : ℝ) else 0) = 5 / 8 := by
  have hfn : (fun t => if 3 ≤ t then (1 : ℝ) else 0) =
      (fun t => ((if 3 ≤ t then (1 : ℤ) else 0 : ℤ) : ℝ) / 1) := by
    funext t; split_ifs <;> simp
  rw [hfn, ← PhiZ_cast_div (by omega : 0 < 2) 3 3 _ one_pos]
  have hz : PhiZ 2 3 3 (fun t => if 3 ≤ t then 1 else 0) = 5 := by decide
  rw [hz]; norm_num

lemma Phi_2_2_3_ind :
    Phi 2 2 3 (fun t => if 2 ≤ t then (1 : ℝ) else 0) = 3 / 4 := by
  have hfn : (fun t => if 2 ≤ t then (1 : ℝ) else 0) =
      (fun t => ((if 2 ≤ t then (1 : ℤ) else 0 : ℤ) : ℝ) / 1) := by
    funext t; split_ifs <;> simp
  rw [hfn, ← PhiZ_cast_div (by omega : 0 < 2) 2 3 _ one_pos]
  have hz : PhiZ 2 2 3 (fun t => if 2 ≤ t then 1 else 0) = 3 := by decide
  rw [hz]; norm_num

lemma W_cap_2_3_1_3 : W_cap 2 3 [1, 3] 0 = 9 / 16 := by
  rw [← W_capTableZ_getD_cast (by omega : 0 < 2) 3 [1, 3] 0]
  have hz : (W_capTableZ 2 3 [1, 3]).getD 0 (((2 : ℕ) : ℤ) ^ (3 * [1, 3].length)) = 36 := by decide
  rw [hz]; norm_num

/-- The explicit valuation-dropping polynomial `e(X) = 2*X + X^2 - X^3` over `ZMod 8`. -/
noncomputable def dropPolyZ8 : (ZMod 8)[X] :=
  Polynomial.C (2 : ZMod 8) * Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3

lemma dropPolyZ8_natDegree : dropPolyZ8.natDegree ≤ 3 := by
  dsimp [dropPolyZ8]
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le (by omega))
    · exact le_trans Polynomial.natDegree_pow_le (by have := Polynomial.natDegree_X_le (R := ZMod 8); omega)
  · exact le_trans Polynomial.natDegree_pow_le (by have := Polynomial.natDegree_X_le (R := ZMod 8); omega)

lemma dropPolyZ8_sum01 : dropPolyZ8.eval 0 + dropPolyZ8.eval 1 = (2 : ZMod 8) := by
  dsimp [dropPolyZ8]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  decide

lemma dropPolyZ8_eval (x : ZMod 8) :
    dropPolyZ8.eval x = 2 * x + x ^ 2 - x ^ 3 := by
  dsimp [dropPolyZ8]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

/-- **Theorem 3c (Part 1 — Single-Round Valuation-Dropping over `ZMod 8`):**
`e(X) = 2*X + X^2 - X^3` has degree `≤ 3`, satisfies `e(0) + e(1) = 2`, and vanishes on
`5/8` of `ZMod 8`, strictly beating the capped DP value `PhiCap 2 2 3 (1_{≥ 2}) = 1/2`. -/
theorem valuation_drop_single_round_Z8 :
    dropPolyZ8.natDegree ≤ 3 ∧
    dropPolyZ8.eval 0 + dropPolyZ8.eval 1 = (2 : ZMod 8) ∧
    (∑ r : ZMod 8, if dropPolyZ8.eval r = 0 then (1 : ℝ) else 0) /
      (Fintype.card (ZMod 8) : ℝ) = 5 / 8 ∧
    PhiCap 2 2 3 (fun t => if 2 ≤ t then (1 : ℝ) else 0) <
      (∑ r : ZMod 8, if dropPolyZ8.eval r = 0 then (1 : ℝ) else 0) /
        (Fintype.card (ZMod 8) : ℝ) := by
  have hcount : (∑ r : ZMod 8, if dropPolyZ8.eval r = 0 then (1 : ℝ) else 0) = 5 := by
    let fNat : ZMod 8 → ℕ := fun r => if 2 * r + r ^ 2 - r ^ 3 = 0 then 1 else 0
    have htotal : (∑ r : ZMod 8, fNat r) = 5 := by decide
    have hcast : (∑ r : ZMod 8, if dropPolyZ8.eval r = 0 then (1 : ℝ) else 0) =
        ((∑ r : ZMod 8, fNat r : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dropPolyZ8_eval]
      dsimp [fNat]
      split_ifs <;> simp
    rw [hcast, htotal]
    norm_num
  have havg : (∑ r : ZMod 8, if dropPolyZ8.eval r = 0 then (1 : ℝ) else 0) /
      (Fintype.card (ZMod 8) : ℝ) = 5 / 8 := by
    rw [hcount, ZMod.card]
    norm_num
  refine ⟨dropPolyZ8_natDegree, dropPolyZ8_sum01, havg, ?_⟩
  rw [havg, PhiCap_2_2_3_ind]
  norm_num

/-- Explicit Round-2 polynomial for any `Δ : ZMod 8` of degree `≤ 3` achieving optimal win rate. -/
noncomputable def bestDeg3Z8 (Δ : ZMod 8) : (ZMod 8)[X] :=
  if Δ = 0 then 0
  else if Δ = 2 then dropPolyZ8
  else if Δ = 6 then Polynomial.C (3 : ZMod 8) * dropPolyZ8
  else if Δ = 4 then Polynomial.C (2 : ZMod 8) * dropPolyZ8
  else Polynomial.C Δ * Polynomial.X ^ 3

lemma bestDeg3Z8_natDegree (Δ : ZMod 8) : (bestDeg3Z8 Δ).natDegree ≤ 3 := by
  unfold bestDeg3Z8
  split_ifs
  · simp
  · exact dropPolyZ8_natDegree
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) dropPolyZ8_natDegree
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) dropPolyZ8_natDegree
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans Polynomial.natDegree_pow_le (by have := Polynomial.natDegree_X_le (R := ZMod 8); omega))

lemma bestDeg3Z8_sum01 (Δ : ZMod 8) :
    (bestDeg3Z8 Δ).eval 0 + (bestDeg3Z8 Δ).eval 1 = Δ := by
  unfold bestDeg3Z8
  split_ifs with h0 h2 h6 h4
  · simp [h0]
  · rw [h2]; exact dropPolyZ8_sum01
  · rw [h6]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_add, dropPolyZ8_sum01]
    decide
  · rw [h4]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_add, dropPolyZ8_sum01]
    decide
  · simp

/-- Explicit 2-round adaptive prover over `ZMod 8` for schedule `[1, 3]` and `Δ = 1`
winning with probability `5 / 8`. -/
noncomputable def proverZ8_1_3 : AdaptiveProver (ZMod 8) [1, 3] 1 :=
  .cons Polynomial.X Polynomial.natDegree_X_le (by simp) fun r₁ =>
    .cons (bestDeg3Z8 (Polynomial.X.eval r₁))
      (bestDeg3Z8_natDegree _) (bestDeg3Z8_sum01 _)
      (fun r₂ => .nil _)

lemma bestDeg3Z8_eval_eq (Δ r : ZMod 8) :
    (bestDeg3Z8 Δ).eval r =
      if Δ = 0 then 0
      else if Δ = 2 then 2 * r + r ^ 2 - r ^ 3
      else if Δ = 6 then 3 * (2 * r + r ^ 2 - r ^ 3)
      else if Δ = 4 then 2 * (2 * r + r ^ 2 - r ^ 3)
      else Δ * r ^ 3 := by
  unfold bestDeg3Z8
  split_ifs
  · simp
  · exact dropPolyZ8_eval r
  · rw [Polynomial.eval_mul, Polynomial.eval_C, dropPolyZ8_eval]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, dropPolyZ8_eval]
  · simp

lemma winProb_proverZ8_1_3 : winProb proverZ8_1_3 = 5 / 8 := by
  -- Evaluate the exact count of zeros using a computable `ℕ` sum!
  let fNat : ZMod 8 → ZMod 8 → ℕ := fun Δ r =>
    if (if Δ = 0 then (0 : ZMod 8)
        else if Δ = 2 then 2 * r + r ^ 2 - r ^ 3
        else if Δ = 6 then 3 * (2 * r + r ^ 2 - r ^ 3)
        else if Δ = 4 then 2 * (2 * r + r ^ 2 - r ^ 3)
        else Δ * r ^ 3) = 0 then 1 else 0
  have htotal : (∑ r₁ : ZMod 8, ∑ r₂ : ZMod 8, fNat r₁ r₂) = 40 := by decide
  unfold proverZ8_1_3
  simp only [winProb_cons, winProb_nil, Polynomial.eval_X, ZMod.card]
  have hcast : ∀ r₁ : ZMod 8,
      (∑ r₂ : ZMod 8, if (bestDeg3Z8 r₁).eval r₂ = 0 then (1 : ℝ) else 0) =
      ((∑ r₂ : ZMod 8, fNat r₁ r₂ : ℕ) : ℝ) := by
    intro r₁
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [bestDeg3Z8_eval_eq]
    dsimp [fNat]
    split_ifs <;> simp
  simp_rw [hcast]
  simp only [Nat.cast_ofNat]
  have hsum : (∑ r₁ : ZMod 8, ((∑ r₂ : ZMod 8, fNat r₁ r₂ : ℕ) : ℝ) / (8 : ℝ)) / (8 : ℝ) =
      ((∑ r₁ : ZMod 8, ∑ r₂ : ZMod 8, fNat r₁ r₂ : ℕ) : ℝ) / 64 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
    ring
  rw [hsum, htotal]
  norm_num

/-- Exact value of `maxWinProb (ZMod 8) [1, 3] 1 = 5 / 8`. -/
theorem maxWinProb_Z8_1_3 : maxWinProb (ZMod 8) [1, 3] 1 = 5 / 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (3 : ℕ) := ⟨by omega⟩
  apply le_antisymm
  · refine maxWinProb_le ⟨proverZ8_1_3⟩ fun P => ?_
    cases P with
    | cons poly₁ hdeg₁ hsum₁ next₁ =>
        let φ_Z8 : ℕ → ℝ := fun v =>
          if 3 ≤ v then 1
          else if v = 2 then 3 / 4
          else if v = 1 then 5 / 8
          else 1 / 2
        have hφ_mono : Monotone φ_Z8 := by
          intro a b hab
          dsimp [φ_Z8]
          split_ifs <;> norm_num <;> omega
        have hround2 : ∀ (Δ₁ : ZMod (2 ^ 3)) (Q : AdaptiveProver (ZMod (2 ^ 3)) [3] Δ₁),
            winProb Q ≤ φ_Z8 (FiniteChainRing.val Δ₁) := by
          intro Δ₁ Q
          cases Q with
          | cons poly₂ hdeg₂ hsum₂ next₂ =>
              have hwin : winProb (.cons poly₂ hdeg₂ hsum₂ next₂) =
                  (∑ r₂ : ZMod (2 ^ 3),
                    (if 3 ≤ FiniteChainRing.val (poly₂.eval r₂) then (1 : ℝ) else 0)) /
                  (Fintype.card (ZMod (2 ^ 3)) : ℝ) := by
                rw [winProb_cons]
                congr 1
                refine Finset.sum_congr rfl fun r₂ _ => ?_
                cases next₂ r₂ with
                | nil _ =>
                    rw [winProb_nil]
                    by_cases h0 : poly₂.eval r₂ = 0
                    · rw [h0, FiniteChainRing.val_zero, zmodPow_len]
                      simp
                    · have hlt := FiniteChainRing.val_lt_len_of_ne_zero h0
                      rw [zmodPow_len] at hlt
                      have hnot : ¬ 3 ≤ FiniteChainRing.val (poly₂.eval r₂) := by omega
                      simp [h0, hnot]
              rw [hwin]
              by_cases hΔ₁ : Δ₁ = 0
              · subst hΔ₁
                have hle1 := winProb_le_one (.cons poly₂ hdeg₂ hsum₂ next₂)
                rw [hwin] at hle1
                rw [FiniteChainRing.val_zero, zmodPow_len]
                simpa [φ_Z8] using hle1
              · have hv_lt : FiniteChainRing.val Δ₁ < 3 := by
                  have := FiniteChainRing.val_lt_len_of_ne_zero hΔ₁
                  rwa [zmodPow_len] at this
                refine single_round_le_drop_bound (R := ZMod (2 ^ 3)) (d := 3)
                  hΔ₁ hdeg₂ hsum₂
                  (φ := fun t => if 3 ≤ t then (1 : ℝ) else 0)
                  (fun a b hab => by dsimp only; split_ifs <;> norm_num; omega) ?_ ?_
                · rw [zmodPow_q, zmodPow_len]
                  interval_cases hv : FiniteChainRing.val Δ₁
                  · simp only [Nat.sub_zero, zero_add, φ_Z8, ↓reduceIte,
                      show ¬ (3 ≤ (0 : ℕ)) by omega]
                    exact le_of_eq PhiCap_2_3_3_ind
                  · have hcongr : (fun t => if 3 ≤ 1 + t then (1 : ℝ) else 0) =
                        (fun t => if 2 ≤ t then (1 : ℝ) else 0) := by
                      funext t; congr 1; exact propext (by omega)
                    rw [show 3 - 1 = 2 by rfl, hcongr, PhiCap_2_2_3_ind]
                    dsimp [φ_Z8]; norm_num
                  · have hcongr : (fun t => if 3 ≤ 2 + t then (1 : ℝ) else 0) =
                        (fun t => if 1 ≤ t then (1 : ℝ) else 0) := by
                      funext t; congr 1; exact propext (by omega)
                    rw [show 3 - 2 = 1 by rfl, hcongr, PhiCap_2_1_3_ind]
                    dsimp [φ_Z8]; norm_num
                · intro u hu
                  rw [zmodPow_q, zmodPow_len]
                  interval_cases hv : FiniteChainRing.val Δ₁
                  · omega
                  · have hu0 : u = 0 := by omega
                    subst hu0
                    simp only [Nat.sub_zero, zero_add]
                    rw [Phi_2_3_3_ind]
                    dsimp [φ_Z8]; norm_num
                  · interval_cases u
                    · simp only [Nat.sub_zero, zero_add]
                      rw [Phi_2_3_3_ind]
                      dsimp [φ_Z8]; norm_num
                    · have hcongr : (fun t => if 3 ≤ 1 + t then (1 : ℝ) else 0) =
                          (fun t => if 2 ≤ t then (1 : ℝ) else 0) := by
                        funext t; congr 1; exact propext (by omega)
                      rw [show 3 - 1 = 2 by rfl, hcongr, Phi_2_2_3_ind]
                      dsimp [φ_Z8]; norm_num
        rw [winProb_cons]
        have hRpos : (0 : ℝ) < Fintype.card (ZMod (2 ^ 3)) := Nat.cast_pos.2 Fintype.card_pos
        have hstep : (∑ r₁ : ZMod (2 ^ 3), winProb (next₁ r₁)) / (Fintype.card (ZMod (2 ^ 3)) : ℝ) ≤
            (∑ r₁ : ZMod (2 ^ 3), φ_Z8 (FiniteChainRing.val (poly₁.eval r₁))) /
              (Fintype.card (ZMod (2 ^ 3)) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hRpos)
          exact Finset.sum_le_sum fun r₁ _ => hround2 (poly₁.eval r₁) (next₁ r₁)
        refine le_trans hstep ?_
        have h1ne : (1 : ZMod (2 ^ 3)) ≠ 0 := by decide
        have hval1 : FiniteChainRing.val (1 : ZMod (2 ^ 3)) = 0 :=
          FiniteChainRing.val_eq_zero_iff_isUnit.2 isUnit_one
        have hle := single_round_le_PhiCap_of_le_q (R := ZMod (2 ^ 3)) (d := 1)
          le_rfl (by rw [zmodPow_q]; omega) h1ne hdeg₁ hsum₁ hφ_mono
        refine le_trans hle ?_
        rw [zmodPow_q, zmodPow_len, hval1, Nat.sub_zero]
        have hφ_cast : (fun t => φ_Z8 (0 + t)) =
            (fun t => ((if 3 ≤ t then (8 : ℤ) else if t = 2 then 6 else if t = 1 then 5 else 4 : ℤ) : ℝ) / 8) := by
          funext t
          simp only [zero_add, φ_Z8]
          split_ifs <;> norm_num
        rw [hφ_cast, ← PhiCapZ_cast_div (by omega : 0 < 2) 3 1 _ (by norm_num : (0 : ℝ) < 8)]
        have hz : PhiCapZ 2 3 1 (fun t =>
            if 3 ≤ t then (8 : ℤ) else if t = 2 then 6 else if t = 1 then 5 else 4) = 40 := by
          decide
        rw [hz]; norm_num
  · rw [← winProb_proverZ8_1_3]
    exact winProb_le_maxWinProb proverZ8_1_3

/-- **Theorem 3c (Part 2 — 2-Round Valuation-Dropping Separation over `ZMod 8`):**
For 2-round adaptive Sumcheck over `ZMod 8` with schedule `(1, 3)` and `Δ = 1`,
an explicit adaptive prover wins with probability `5/8`, strictly beating `W_cap = 9/16`. -/
theorem valuation_drop_beats_capped_Z8 :
    W_cap 2 3 [1, 3] 0 = 9 / 16 ∧
    (∃ P : AdaptiveProver (ZMod 8) [1, 3] 1, winProb P = 5 / 8) ∧
    W_cap 2 3 [1, 3] 0 < maxWinProb (ZMod 8) [1, 3] 1 := by
  refine ⟨W_cap_2_3_1_3, ⟨proverZ8_1_3, winProb_proverZ8_1_3⟩, ?_⟩
  rw [W_cap_2_3_1_3, maxWinProb_Z8_1_3]
  norm_num

end PhaseTransitionZ8

/-! ## Theorem 3d (CRT Product Factorization over Finite Product Rings) -/

section CRTFactorization

/-- Combine two polynomials `p₁ : R₁[X]` and `p₂ : R₂[X]` coefficientwise into `(R₁ × R₂)[X]`. -/
noncomputable def prodPoly {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (p₁ : R₁[X]) (p₂ : R₂[X]) : (R₁ × R₂)[X] :=
  ∑ i ∈ Finset.range (max p₁.natDegree p₂.natDegree + 1),
    Polynomial.monomial i (p₁.coeff i, p₂.coeff i)

lemma prodPoly_natDegree_le {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (p₁ : R₁[X]) (p₂ : R₂[X]) :
    (prodPoly p₁ p₂).natDegree ≤ max p₁.natDegree p₂.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  change (Polynomial.lcoeff (R₁ × R₂) i) (prodPoly p₁ p₂) = 0
  unfold prodPoly
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjlt : j < max p₁.natDegree p₂.natDegree + 1 := Finset.mem_range.1 hj
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  have hji : j ≠ i := by omega
  simp [hji]

lemma prodPoly_eval {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (p₁ : R₁[X]) (p₂ : R₂[X]) (r₁ : R₁) (r₂ : R₂) :
    (prodPoly p₁ p₂).eval (r₁, r₂) = (p₁.eval r₁, p₂.eval r₂) := by
  change (Polynomial.evalRingHom (r₁, r₂)) (prodPoly p₁ p₂) = _
  unfold prodPoly
  rw [map_sum]
  have h1 : p₁.eval r₁ = ∑ i ∈ Finset.range (max p₁.natDegree p₂.natDegree + 1),
      p₁.coeff i * r₁ ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_left _ _)) r₁
  have h2 : p₂.eval r₂ = ∑ i ∈ Finset.range (max p₁.natDegree p₂.natDegree + 1),
      p₂.coeff i * r₂ ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right _ _)) r₂
  rw [h1, h2]
  ext
  · simp only [Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((Polynomial.monomial i (p₁.coeff i, p₂.coeff i)).eval (r₁, r₂)).1 = _
    rw [Polynomial.eval_monomial]
    rfl
  · simp only [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((Polynomial.monomial i (p₁.coeff i, p₂.coeff i)).eval (r₁, r₂)).2 = _
    rw [Polynomial.eval_monomial]
    rfl

/-- Combine two independent adaptive provers `P₁` over `R₁` and `P₂` over `R₂` into a product
prover over `R₁ × R₂`. -/
noncomputable def prodProver {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] :
    ∀ {ds : List ℕ} {Δ₁ : R₁} {Δ₂ : R₂},
      AdaptiveProver R₁ ds Δ₁ → AdaptiveProver R₂ ds Δ₂ → AdaptiveProver (R₁ × R₂) ds (Δ₁, Δ₂)
  | [], Δ₁, Δ₂, .nil _, .nil _ => .nil (Δ₁, Δ₂)
  | _ :: _, _, _, .cons p₁ hd₁ hs₁ n₁, .cons p₂ hd₂ hs₂ n₂ =>
      .cons (prodPoly p₁ p₂)
        (le_trans (prodPoly_natDegree_le p₁ p₂) (max_le hd₁ hd₂))
        (by
          rw [show (0 : R₁ × R₂) = (0, 0) from rfl, show (1 : R₁ × R₂) = (1, 1) from rfl,
              prodPoly_eval, prodPoly_eval, Prod.mk_add_mk, hs₁, hs₂])
        (fun r =>
          castProver (prodPoly_eval p₁ p₂ r.1 r.2).symm (prodProver (n₁ r.1) (n₂ r.2)))

lemma winProb_prodProver {R₁ R₂ : Type*} [CommRing R₁] [Fintype R₁] [DecidableEq R₁]
    [CommRing R₂] [Fintype R₂] [DecidableEq R₂]
    {ds : List ℕ} {Δ₁ : R₁} {Δ₂ : R₂}
    (P₁ : AdaptiveProver R₁ ds Δ₁) (P₂ : AdaptiveProver R₂ ds Δ₂) :
    winProb (prodProver P₁ P₂) = winProb P₁ * winProb P₂ := by
  induction P₁ generalizing Δ₂ with
  | nil Δ₁ =>
      cases P₂ with
      | nil Δ₂ =>
          simp only [prodProver, winProb_nil]
          by_cases h1 : Δ₁ = 0 <;> by_cases h2 : Δ₂ = 0 <;> simp [h1, h2]
  | cons p₁ hd₁ hs₁ n₁ ih =>
      cases P₂ with
      | cons p₂ hd₂ hs₂ n₂ =>
          simp only [prodProver, winProb_cons, winProb_castProver]
          have hcard : (Fintype.card (R₁ × R₂) : ℝ) = (Fintype.card R₁ : ℝ) * (Fintype.card R₂ : ℝ) := by
            rw [Fintype.card_prod, Nat.cast_mul]
          rw [hcard, Fintype.sum_prod_type]
          simp_rw [ih]
          rw [← Finset.sum_mul_sum, mul_div_mul_comm]

/-- Given any valid polynomial `p` for `(R, d, Δ)`, the expected `maxWinProb` of `p.eval r`
is `≤ maxWinProb R (d :: ds) Δ`. -/
lemma avg_maxWinProb_le {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nonempty R]
    {d : ℕ} {ds : List ℕ} (hds : ∀ x ∈ ds, 1 ≤ x) {Δ : R}
    {poly : R[X]} (hdeg : poly.natDegree ≤ d) (hsum : poly.eval 0 + poly.eval 1 = Δ) :
    (∑ r : R, maxWinProb R ds (poly.eval r)) / (Fintype.card R : ℝ) ≤
      maxWinProb R (d :: ds) Δ := by
  have hRpos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hchoose : ∀ r : R, ∃ Q : AdaptiveProver R ds (poly.eval r),
      maxWinProb R ds (poly.eval r) - ε < winProb Q := by
    intro r
    have hne : (Set.range (winProb (R := R) (ds := ds) (Δ := poly.eval r))).Nonempty :=
      ⟨winProb (trivialProver ds hds (poly.eval r)), ⟨_, rfl⟩⟩
    obtain ⟨_, ⟨Q, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
    exact ⟨Q, hlt⟩
  let next : ∀ r : R, AdaptiveProver R ds (poly.eval r) := fun r => Classical.choose (hchoose r)
  have hnext : ∀ r : R, maxWinProb R ds (poly.eval r) - ε ≤ winProb (next r) :=
    fun r => le_of_lt (Classical.choose_spec (hchoose r))
  let P : AdaptiveProver R (d :: ds) Δ := .cons poly hdeg hsum next
  have hP := winProb_le_maxWinProb P
  have hsum_le : (∑ r : R, maxWinProb R ds (poly.eval r)) / (Fintype.card R : ℝ) - ε ≤ winProb P := by
    have hPeq : winProb P = (∑ r : R, winProb (next r)) / (Fintype.card R : ℝ) := rfl
    rw [hPeq]
    have h1 : (∑ r : R, (maxWinProb R ds (poly.eval r) - ε)) / (Fintype.card R : ℝ) ≤
        (∑ r : R, winProb (next r)) / (Fintype.card R : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hnext r) (le_of_lt hRpos)
    have h2 : (∑ r : R, (maxWinProb R ds (poly.eval r) - ε)) / (Fintype.card R : ℝ) =
        (∑ r : R, maxWinProb R ds (poly.eval r)) / (Fintype.card R : ℝ) - ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          sub_div, mul_div_cancel_left₀ _ (ne_of_gt hRpos)]
    linarith
  linarith

/-- **Theorem 3d (Part 1 — Binary CRT Product Factorization):**
For any two finite commutative rings `R₁, R₂`, degree schedule `ds` (`∀ d ∈ ds, 1 ≤ d`),
and initial discrepancy `(Δ₁, Δ₂) : R₁ × R₂`:
`maxWinProb (R₁ × R₂) ds (Δ₁, Δ₂) = maxWinProb R₁ ds Δ₁ * maxWinProb R₂ ds Δ₂`. -/
theorem maxWinProb_prod {R₁ R₂ : Type*}
    [CommRing R₁] [Fintype R₁] [DecidableEq R₁] [Nonempty R₁]
    [CommRing R₂] [Fintype R₂] [DecidableEq R₂] [Nonempty R₂]
    (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) (Δ₁ : R₁) (Δ₂ : R₂) :
    maxWinProb (R₁ × R₂) ds (Δ₁, Δ₂) = maxWinProb R₁ ds Δ₁ * maxWinProb R₂ ds Δ₂ := by
  induction ds generalizing Δ₁ Δ₂ with
  | nil =>
      have h1 : maxWinProb R₁ [] Δ₁ = if Δ₁ = 0 then 1 else 0 := by
        apply le_antisymm
        · exact maxWinProb_le ⟨.nil Δ₁⟩ fun P => by cases P; exact le_rfl
        · exact winProb_le_maxWinProb (.nil Δ₁)
      have h2 : maxWinProb R₂ [] Δ₂ = if Δ₂ = 0 then 1 else 0 := by
        apply le_antisymm
        · exact maxWinProb_le ⟨.nil Δ₂⟩ fun P => by cases P; exact le_rfl
        · exact winProb_le_maxWinProb (.nil Δ₂)
      have h12 : maxWinProb (R₁ × R₂) [] (Δ₁, Δ₂) = if (Δ₁, Δ₂) = (0, 0) then 1 else 0 := by
        apply le_antisymm
        · exact maxWinProb_le ⟨.nil (Δ₁, Δ₂)⟩ fun P => by cases P; exact le_rfl
        · exact winProb_le_maxWinProb (.nil (Δ₁, Δ₂))
      rw [h1, h2, h12]
      by_cases a : Δ₁ = 0 <;> by_cases b : Δ₂ = 0 <;> simp [a, b]
  | cons d ds ih =>
      have hds' : ∀ x ∈ ds, 1 ≤ x := fun x hx => hds x (by simp [hx])
      apply le_antisymm
      · refine maxWinProb_le ⟨trivialProver (d :: ds) hds (Δ₁, Δ₂)⟩ fun P => ?_
        cases P with
        | cons poly hdeg hsum next =>
            let p₁ : R₁[X] := poly.map (RingHom.fst R₁ R₂)
            let p₂ : R₂[X] := poly.map (RingHom.snd R₁ R₂)
            have hp₁_deg : p₁.natDegree ≤ d := le_trans Polynomial.natDegree_map_le hdeg
            have hp₂_deg : p₂.natDegree ≤ d := le_trans Polynomial.natDegree_map_le hdeg
            have hp_eval : ∀ r₁ : R₁, ∀ r₂ : R₂,
                poly.eval (r₁, r₂) = (p₁.eval r₁, p₂.eval r₂) := by
              intro r₁ r₂
              ext
              · exact (Polynomial.eval_map_apply (p := poly) (RingHom.fst R₁ R₂) (r₁, r₂)).symm
              · exact (Polynomial.eval_map_apply (p := poly) (RingHom.snd R₁ R₂) (r₁, r₂)).symm
            have hp₁_sum : p₁.eval 0 + p₁.eval 1 = Δ₁ := by
              have h := congrArg Prod.fst hsum
              have h0 : (poly.eval 0).1 = p₁.eval 0 := by
                simpa [show (0 : R₁ × R₂) = (0, 0) from rfl] using congrArg Prod.fst (hp_eval 0 0)
              have h1 : (poly.eval 1).1 = p₁.eval 1 := by
                simpa [show (1 : R₁ × R₂) = (1, 1) from rfl] using congrArg Prod.fst (hp_eval 1 1)
              rw [Prod.fst_add, h0, h1] at h
              exact h
            have hp₂_sum : p₂.eval 0 + p₂.eval 1 = Δ₂ := by
              have h := congrArg Prod.snd hsum
              have h0 : (poly.eval 0).2 = p₂.eval 0 := by
                simpa [show (0 : R₁ × R₂) = (0, 0) from rfl] using congrArg Prod.snd (hp_eval 0 0)
              have h1 : (poly.eval 1).2 = p₂.eval 1 := by
                simpa [show (1 : R₁ × R₂) = (1, 1) from rfl] using congrArg Prod.snd (hp_eval 1 1)
              rw [Prod.snd_add, h0, h1] at h
              exact h
            rw [winProb_cons]
            have hcard : (Fintype.card (R₁ × R₂) : ℝ) =
                (Fintype.card R₁ : ℝ) * (Fintype.card R₂ : ℝ) := by
              rw [Fintype.card_prod, Nat.cast_mul]
            rw [hcard, Fintype.sum_prod_type]
            have hR1pos : (0 : ℝ) < Fintype.card R₁ := Nat.cast_pos.2 Fintype.card_pos
            have hR2pos : (0 : ℝ) < Fintype.card R₂ := Nat.cast_pos.2 Fintype.card_pos
            have hsum_le :
                (∑ r₁ : R₁, ∑ r₂ : R₂, winProb (next (r₁, r₂))) ≤
                (∑ r₁ : R₁, maxWinProb R₁ ds (p₁.eval r₁)) *
                (∑ r₂ : R₂, maxWinProb R₂ ds (p₂.eval r₂)) := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => ?_
              calc
                winProb (next (r₁, r₂))
                    ≤ maxWinProb (R₁ × R₂) ds (poly.eval (r₁, r₂)) := winProb_le_maxWinProb _
                _ = maxWinProb (R₁ × R₂) ds (p₁.eval r₁, p₂.eval r₂) := by rw [hp_eval r₁ r₂]
                _ = maxWinProb R₁ ds (p₁.eval r₁) * maxWinProb R₂ ds (p₂.eval r₂) :=
                      ih hds' (p₁.eval r₁) (p₂.eval r₂)
            have hdiv :
                (∑ r₁ : R₁, ∑ r₂ : R₂, winProb (next (r₁, r₂))) /
                  ((Fintype.card R₁ : ℝ) * (Fintype.card R₂ : ℝ)) ≤
                ((∑ r₁ : R₁, maxWinProb R₁ ds (p₁.eval r₁)) / (Fintype.card R₁ : ℝ)) *
                ((∑ r₂ : R₂, maxWinProb R₂ ds (p₂.eval r₂)) / (Fintype.card R₂ : ℝ)) := by
              rw [← mul_div_mul_comm]
              exact div_le_div_of_nonneg_right hsum_le (le_of_lt (mul_pos hR1pos hR2pos))
            refine le_trans hdiv ?_
            have havg₁ := avg_maxWinProb_le hds' hp₁_deg hp₁_sum
            have havg₂ := avg_maxWinProb_le hds' hp₂_deg hp₂_sum
            have hnn₁ : 0 ≤ (∑ r₁ : R₁, maxWinProb R₁ ds (p₁.eval r₁)) / (Fintype.card R₁ : ℝ) :=
              div_nonneg (Finset.sum_nonneg fun r₁ _ =>
                maxWinProb_nonneg ⟨trivialProver ds hds' _⟩) (le_of_lt hR1pos)
            exact mul_le_mul havg₁ havg₂
              (div_nonneg (Finset.sum_nonneg fun r₂ _ =>
                maxWinProb_nonneg ⟨trivialProver ds hds' _⟩) (le_of_lt hR2pos))
              (le_trans hnn₁ havg₁)
      · have h1_nonneg : 0 ≤ maxWinProb R₁ (d :: ds) Δ₁ :=
          maxWinProb_nonneg ⟨trivialProver (d :: ds) hds Δ₁⟩
        have h2_nonneg : 0 ≤ maxWinProb R₂ (d :: ds) Δ₂ :=
          maxWinProb_nonneg ⟨trivialProver (d :: ds) hds Δ₂⟩
        by_cases h10 : maxWinProb R₁ (d :: ds) Δ₁ = 0
        · rw [h10, zero_mul]
          exact maxWinProb_nonneg ⟨trivialProver (d :: ds) hds (Δ₁, Δ₂)⟩
        by_cases h20 : maxWinProb R₂ (d :: ds) Δ₂ = 0
        · rw [h20, mul_zero]
          exact maxWinProb_nonneg ⟨trivialProver (d :: ds) hds (Δ₁, Δ₂)⟩
        have h1_pos : 0 < maxWinProb R₁ (d :: ds) Δ₁ := lt_of_le_of_ne h1_nonneg (Ne.symm h10)
        have h2_pos : 0 < maxWinProb R₂ (d :: ds) Δ₂ := lt_of_le_of_ne h2_nonneg (Ne.symm h20)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        set M₁ := maxWinProb R₁ (d :: ds) Δ₁
        set M₂ := maxWinProb R₂ (d :: ds) Δ₂
        set δ := min (min (M₁ / 2) (M₂ / 2)) (ε / (M₁ + M₂ + 1))
        have hδ_pos : 0 < δ := by
          dsimp [δ]
          refine lt_min (lt_min (half_pos h1_pos) (half_pos h2_pos)) ?_
          exact div_pos hε (by linarith)
        have hne₁ : (Set.range (winProb (R := R₁) (ds := d :: ds) (Δ := Δ₁))).Nonempty :=
          ⟨winProb (trivialProver (d :: ds) hds Δ₁), ⟨_, rfl⟩⟩
        have hne₂ : (Set.range (winProb (R := R₂) (ds := d :: ds) (Δ := Δ₂))).Nonempty :=
          ⟨winProb (trivialProver (d :: ds) hds Δ₂), ⟨_, rfl⟩⟩
        obtain ⟨_, ⟨P₁, rfl⟩, hP₁⟩ := exists_lt_of_lt_csSup hne₁ (sub_lt_self M₁ hδ_pos)
        obtain ⟨_, ⟨P₂, rfl⟩, hP₂⟩ := exists_lt_of_lt_csSup hne₂ (sub_lt_self M₂ hδ_pos)
        have hprod := winProb_le_maxWinProb (prodProver P₁ P₂)
        rw [winProb_prodProver] at hprod
        have hM₁_sub : 0 ≤ M₁ - δ := by
          have : δ ≤ M₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
          linarith
        have hM₂_sub : 0 ≤ M₂ - δ := by
          have : δ ≤ M₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        have hmul_le : (M₁ - δ) * (M₂ - δ) ≤ winProb P₁ * winProb P₂ :=
          mul_le_mul (le_of_lt hP₁) (le_of_lt hP₂) hM₂_sub (winProb_nonneg P₁)
        have hδ_bound : δ * (M₁ + M₂) ≤ ε := by
          have h1 : δ ≤ ε / (M₁ + M₂ + 1) := min_le_right _ _
          have hden : (0 : ℝ) < M₁ + M₂ + 1 := by linarith
          have h2 : δ * (M₁ + M₂ + 1) ≤ ε := (le_div_iff₀ hden).1 h1
          have h3 : δ * (M₁ + M₂) ≤ δ * (M₁ + M₂ + 1) := by nlinarith
          linarith
        have hsq : 0 ≤ δ * δ := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hδ_pos)
        nlinarith

/-- **Theorem 3d (Part 2 — Multi-Factor CRT Product Factorization over `∀ j : Fin r, R j`):**
Over any finite product of finite commutative rings `Π j : Fin r, R j`, adaptive Sumcheck
soundness factors as the exact product `∏ j, maxWinProb (R j) ds (Δ j)`.
(Factors with `Δ j = 0` contribute `1` via `maxWinProb_zero_eq_one`.) -/
theorem crt_sumcheck_factorization :
    ∀ {r : ℕ} (R : Fin r → Type*)
      [∀ j, CommRing (R j)] [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)] [∀ j, Nonempty (R j)]
      (ds : List ℕ), (∀ d ∈ ds, 1 ≤ d) → ∀ (Δ : ∀ j : Fin r, R j),
      maxWinProb (∀ j : Fin r, R j) ds Δ = ∏ j : Fin r, maxWinProb (R j) ds (Δ j)
  | 0, R, _, _, _, _, ds, _, Δ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hΔ0 : Δ = 0 := by ext j; exact Fin.elim0 j
      rw [hΔ0]
      exact maxWinProb_zero_eq_one ds
  | r + 1, R, _, _, _, _, ds, hds, Δ => by
      let e : (∀ j : Fin (r + 1), R j) ≃+* (R 0 × ∀ j : Fin r, R j.succ) :=
        { toFun := fun x => (x 0, fun j => x j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => by
            ext j
            refine Fin.cases ?_ ?_ j <;> simp
          right_inv := fun p => by
            ext
            · simp
            · simp
          map_mul' := fun x y => by ext <;> rfl
          map_add' := fun x y => by ext <;> rfl }
      rw [maxWinProb_ringEquiv e ds hds Δ]
      change maxWinProb (R 0 × ∀ j : Fin r, R j.succ) ds (Δ 0, fun j => Δ j.succ) = _
      rw [maxWinProb_prod (R₁ := R 0) (R₂ := ∀ j : Fin r, R j.succ) ds hds (Δ 0) (fun j => Δ j.succ),
          crt_sumcheck_factorization (fun j : Fin r => R j.succ) ds hds (fun j => Δ j.succ),
          Fin.prod_univ_succ]

/-- **Theorem 3d (Part 3 — Concrete `ZMod (m * n)` CRT Factorization):**
For coprime positive moduli `m, n`, adaptive Sumcheck over `ZMod (m * n)` factors as the
exact product of adaptive Sumchecks over `ZMod m` and `ZMod n`. -/
theorem crt_sumcheck_zmod_coprime {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (ds : List ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) (Δ : ZMod (m * n)) :
    maxWinProb (ZMod (m * n)) ds Δ =
      maxWinProb (ZMod m) ds (ZMod.castHom (dvd_mul_right m n) (ZMod m) Δ) *
      maxWinProb (ZMod n) ds (ZMod.castHom (dvd_mul_left n m) (ZMod n) Δ) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  rw [maxWinProb_ringEquiv (R := ZMod (m * n)) (S := ZMod m × ZMod n) e ds hds Δ]
  have he : e Δ = (ZMod.castHom (dvd_mul_right m n) (ZMod m) Δ,
      ZMod.castHom (dvd_mul_left n m) (ZMod n) Δ) := by
    change (ZMod.chineseRemainder hcop) Δ = _
    ext <;> simp [ZMod.chineseRemainder]
  rw [he]
  exact maxWinProb_prod (R₁ := ZMod m) (R₂ := ZMod n) ds hds _ _

end CRTFactorization

end RingSumcheckHensel
