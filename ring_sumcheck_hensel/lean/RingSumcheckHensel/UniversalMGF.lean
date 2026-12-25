module

public import RingSumcheckHensel.AdaptiveSumcheck
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace RingSumcheckHensel

/-! ## Theorem 2a: 4-Line Superadditivity Miracle & Universal MGF Bound -/

/-- **4-Line Superadditivity Lemma (`mgf_kernel_superadditive`):**
For `q > 0`, `λ ≥ 1`, and `a, b : ℕ` with `λ ^ (a + b) < q`, the MGF branch kernel
`g(x) := q * (λ^x - 1) / (q - λ^x)` satisfies `g(a) + g(b) ≤ g(a + b)`. -/
theorem mgf_kernel_superadditive {q lam : ℝ} (hq : 0 < q) (hlam : 1 ≤ lam)
    {a b : ℕ} (hlt : lam ^ (a + b) < q) :
    q * (lam ^ a - 1) / (q - lam ^ a) + q * (lam ^ b - 1) / (q - lam ^ b) ≤
      q * (lam ^ (a + b) - 1) / (q - lam ^ (a + b)) := by
  have hua : 1 ≤ lam ^ a := one_le_pow₀ hlam
  have hub : 1 ≤ lam ^ b := one_le_pow₀ hlam
  have hab : lam ^ (a + b) = lam ^ a * lam ^ b := pow_add lam a b
  have hden_ab : 0 < q - lam ^ (a + b) := sub_pos.2 hlt
  have hle_a : lam ^ a ≤ lam ^ (a + b) := by rw [hab]; nlinarith
  have hle_b : lam ^ b ≤ lam ^ (a + b) := by rw [hab]; nlinarith
  have h1 : (lam ^ a - 1) / (q - lam ^ a) ≤ (lam ^ a - 1) / (q - lam ^ (a + b)) :=
    div_le_div_of_nonneg_left (by linarith) hden_ab (by linarith)
  have h2 : (lam ^ b - 1) / (q - lam ^ b) ≤ (lam ^ b - 1) / (q - lam ^ (a + b)) :=
    div_le_div_of_nonneg_left (by linarith) hden_ab (by linarith)
  have h3 : 0 ≤ (lam ^ a - 1) * (lam ^ b - 1) / (q - lam ^ (a + b)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hden_ab)
  have hsum : (lam ^ a - 1) / (q - lam ^ a) + (lam ^ b - 1) / (q - lam ^ b) ≤
      (lam ^ (a + b) - 1) / (q - lam ^ (a + b)) := by
    have halg : (lam ^ a - 1) / (q - lam ^ (a + b)) + (lam ^ b - 1) / (q - lam ^ (a + b)) +
        (lam ^ a - 1) * (lam ^ b - 1) / (q - lam ^ (a + b)) =
        (lam ^ (a + b) - 1) / (q - lam ^ (a + b)) := by
      rw [← add_div, ← add_div, hab]; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hq)
  simpa only [mul_add, mul_div_assoc] using hmul

/-- The universal MGF constant `M(q, d, λ) := (1 - 1/q) / (1 - λ^d / q)`. -/
noncomputable def mgfConst (q d : ℕ) (lam : ℝ) : ℝ :=
  (1 - 1 / (q : ℝ)) / (1 - lam ^ d / (q : ℝ))

lemma mgfConst_eq {q : ℕ} (hq : 0 < q) (d : ℕ) (lam : ℝ) :
    mgfConst q d lam = ((q : ℝ) - 1) / ((q : ℝ) - lam ^ d) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  unfold mgfConst
  field_simp [hq0]

lemma one_le_mgfConst {q d : ℕ} (hq : 2 ≤ q) {lam : ℝ} (hlam : 1 ≤ lam)
    (hlt : lam ^ d < (q : ℝ)) :
    1 ≤ mgfConst q d lam := by
  rw [mgfConst_eq (by omega)]
  have hden : 0 < (q : ℝ) - lam ^ d := sub_pos.2 hlt
  rw [one_le_div hden]
  have hpow : 1 ≤ lam ^ d := one_le_pow₀ hlam
  linarith

/-- **Theorem 2a (DP Form — Universal MGF Bound for `Phi`):**
For `q ≥ 2`, `1 ≤ λ`, `λ^d < q`, and ANY depth `k : ℕ`:
`Phi q k d (fun t => λ^t) ≤ (1 - 1/q) / (1 - λ^d / q)`. -/
theorem Phi_mgf_le {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) {lam : ℝ}
    (hlam : 1 ≤ lam) (hlt : lam ^ d < (q : ℝ)) :
    Phi q k d (fun t => lam ^ t) ≤ mgfConst q d lam := by
  have hqpos : 0 < q := by omega
  have hqRpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hqpos
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqRpos
  induction k using Nat.strong_induction_on generalizing d with
  | _ k ih =>
      cases k with
      | zero =>
          rw [Phi_zero, pow_zero]
          exact one_le_mgfConst hq hlam hlt
      | succ k' =>
          rw [Phi_succ, pow_zero]
          let g : ℕ → ℝ := fun c => (q : ℝ) * (lam ^ c - 1) / ((q : ℝ) - lam ^ c)
          -- Show every branch gain `≤ g c` for `1 ≤ c ≤ d`
          have hbranch_le : ∀ c, 1 ≤ c → c ≤ d →
              (if c = 0 then 0
               else Phi q (k' + 1 - c) c (fun t => lam ^ (min (k' + 1) (c + t))) - 1) ≤ g c := by
            intro c hc1 hcd
            have hc0 : c ≠ 0 := by omega
            simp only [hc0, ↓reduceIte]
            have hpow_le : lam ^ c ≤ lam ^ d := pow_le_pow_right₀ hlam hcd
            have hlt_c : lam ^ c < (q : ℝ) := lt_of_le_of_lt hpow_le hlt
            have hden_c : (q : ℝ) - lam ^ c ≠ 0 := ne_of_gt (sub_pos.2 hlt_c)
            have hstep1 : Phi q (k' + 1 - c) c (fun t => lam ^ (min (k' + 1) (c + t))) ≤
                lam ^ c * Phi q (k' + 1 - c) c (fun t => lam ^ t) := by
              rw [← Phi_scale hqpos (k' + 1 - c) c (pow_nonneg (by linarith) c)]
              refine Phi_mono_phi hqpos (k' + 1 - c) c fun t _ => ?_
              rw [← pow_add]
              exact pow_le_pow_right₀ hlam (min_le_right _ _)
            have hih := ih (k' + 1 - c) (by omega) c hlt_c
            have hstep2 : lam ^ c * Phi q (k' + 1 - c) c (fun t => lam ^ t) ≤
                lam ^ c * mgfConst q c lam :=
              mul_le_mul_of_nonneg_left hih (pow_nonneg (by linarith) c)
            have halg : lam ^ c * mgfConst q c lam - 1 = g c := by
              rw [mgfConst_eq hqpos c lam]
              dsimp [g]
              field_simp [hden_c]
              ring
            linarith
          -- Lift pointwise bound on `[1, d]` to `bestGain`
          have hbg_le :
              bestGain q d (fun c => if c = 0 then 0 else
                Phi q (k' + 1 - c) c (fun t => lam ^ (min (k' + 1) (c + t))) - 1) ≤
              bestGain q d g := by
            obtain ⟨L, hlen, hpos, hsum, heq⟩ := exists_list_eq_bestGain q d
              (fun c => if c = 0 then 0 else
                Phi q (k' + 1 - c) c (fun t => lam ^ (min (k' + 1) (c + t))) - 1)
            rw [← heq]
            refine le_trans ?_ (list_gain_le_bestGain hlen hpos hsum)
            have hle_list : ∀ (M : List ℕ), (∀ c ∈ M, 1 ≤ c) → M.sum ≤ d →
                (M.map (fun c => if c = 0 then 0 else
                  Phi q (k' + 1 - c) c (fun t => lam ^ (min (k' + 1) (c + t))) - 1)).sum ≤
                (M.map g).sum := by
              intro M hMpos hMsum
              induction M with
              | nil => exact le_rfl
              | cons c M' ihM =>
                  simp only [List.map_cons, List.sum_cons] at hMsum ⊢
                  have hc1 : 1 ≤ c := hMpos c (by simp)
                  have hcd : c ≤ d := by omega
                  exact add_le_add (hbranch_le c hc1 hcd)
                    (ihM (fun x hx => hMpos x (by simp [hx])) (by omega))
            exact hle_list L hpos hsum
          -- Apply superadditivity of `g` on `[0, d]`
          have hg0 : g 0 = 0 := by simp [g]
          have hg_mono : ∀ a b, a ≤ b → b ≤ d → g a ≤ g b := by
            intro a b hab hbd
            dsimp [g]
            have hpa : 1 ≤ lam ^ a := one_le_pow₀ hlam
            have hpb : lam ^ a ≤ lam ^ b := pow_le_pow_right₀ hlam hab
            have hlt_b : lam ^ b < (q : ℝ) := lt_of_le_of_lt (pow_le_pow_right₀ hlam hbd) hlt
            have hden_b : 0 < (q : ℝ) - lam ^ b := sub_pos.2 hlt_b
            have hstep : (lam ^ a - 1) / ((q : ℝ) - lam ^ a) ≤
                (lam ^ b - 1) / ((q : ℝ) - lam ^ b) := by
              calc
                (lam ^ a - 1) / ((q : ℝ) - lam ^ a)
                    ≤ (lam ^ a - 1) / ((q : ℝ) - lam ^ b) :=
                      div_le_div_of_nonneg_left (by linarith) hden_b (by linarith)
                _ ≤ (lam ^ b - 1) / ((q : ℝ) - lam ^ b) :=
                      div_le_div_of_nonneg_right (by linarith) (le_of_lt hden_b)
            have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hqRpos)
            simpa only [mul_div_assoc] using hmul
          have hg_sup : ∀ a b, a + b ≤ d → g a + g b ≤ g (a + b) := by
            intro a b hab
            exact mgf_kernel_superadditive hqRpos hlam
              (lt_of_le_of_lt (pow_le_pow_right₀ hlam hab) hlt)
          have hbg_g : bestGain q d g ≤ g d :=
            bestGain_le_of_superadditive hg0 hg_mono hg_sup
          have hcomb : 1 + g d / (q : ℝ) = mgfConst q d lam := by
            rw [mgfConst_eq hqpos d lam]
            dsimp [g]
            have hden_d : (q : ℝ) - lam ^ d ≠ 0 := ne_of_gt (sub_pos.2 hlt)
            field_simp [hq0, hden_d]
            ring
          have hdiv_le :
              bestGain q d (fun c => if c = 0 then 0 else
                Phi q (k' + 1 - c) c (fun t => lam ^ (min (k' + 1) (c + t))) - 1) / (q : ℝ) ≤
              g d / (q : ℝ) :=
            div_le_div_of_nonneg_right (le_trans hbg_le hbg_g) (le_of_lt hqRpos)
          linarith

/-- **Theorem 2a (Ring Form — Universal MGF Bound):**
For EVERY finite chain ring `R`, `k ≤ len R`, primitive `f ∈ R[X]` with `deg (red f) ≤ d`,
and `1 ≤ λ` with `λ^d < q`:
`𝔼_{r ∼ Unif(R)} [λ ^ (min k (val (f r)))] ≤ (1 - 1/q) / (1 - λ^d / q)`. -/
theorem hensel_mgf_le {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]
    {k d : ℕ} (hk : k ≤ FiniteChainRing.len (R := R))
    {f : R[X]} (hf : FiniteChainRing.IsPrimitive f) (hdeg : (FiniteChainRing.redPoly f).natDegree ≤ d)
    {lam : ℝ} (hlam : 1 ≤ lam) (hlt : lam ^ d < (FiniteChainRing.q R : ℝ)) :
    (∑ r : R, lam ^ (min k (FiniteChainRing.val (f.eval r)))) / (Fintype.card R : ℝ) ≤
      (1 - 1 / (FiniteChainRing.q R : ℝ)) / (1 - lam ^ d / (FiniteChainRing.q R : ℝ)) := by
  refine le_trans (hensel_expectation_le_Phi hk hf hdeg (fun a b hab => pow_le_pow_right₀ hlam hab)) ?_
  exact Phi_mgf_le (FiniteChainRing.two_le_q (R := R)) k d hlam hlt

/-! ## Theorem 2b: Closed-Form `m`-Round Adaptive Sumcheck & Schwartz–Zippel Bound -/

/-- **Heterogeneous-Degree Product MGF Bound (`W_uncap_le_prod_mgf`):**
For `q ≥ 2`, ANY degree schedule `ds : List ℕ`, and ANY `λ ≥ 1` satisfying `λ ^ dᵢ < q` for every
`dᵢ ∈ ds`,
`W_uncap q k ds v ≤ (ds.map (fun dᵢ => mgfConst q dᵢ lam)).prod * (lam ^ v / lam ^ k)`. -/
theorem W_uncap_le_prod_mgf {q : ℕ} (hq : 2 ≤ q) (k : ℕ)
    {ds : List ℕ} {lam : ℝ} (hlam : 1 ≤ lam)
    (hlt : ∀ dᵢ ∈ ds, lam ^ dᵢ < (q : ℝ)) (v : ℕ) :
    W_uncap q k ds v ≤
      (ds.map (fun dᵢ => mgfConst q dᵢ lam)).prod * (lam ^ v / lam ^ k) := by
  have hqpos : 0 < q := by omega
  have hlam_pos : 0 < lam := by linarith
  have hprod_ge1 : ∀ (l : List ℕ), (∀ dᵢ ∈ l, lam ^ dᵢ < (q : ℝ)) →
      1 ≤ (l.map (fun dᵢ => mgfConst q dᵢ lam)).prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l' ihl =>
        simp only [List.map_cons, List.prod_cons]
        have ha : 1 ≤ mgfConst q a lam := one_le_mgfConst hq hlam (hl a (by simp))
        have hl' : 1 ≤ (l'.map (fun dᵢ => mgfConst q dᵢ lam)).prod :=
          ihl (fun x hx => hl x (by simp [hx]))
        nlinarith
  induction ds generalizing v with
  | nil =>
      unfold W_uncap
      simp only [List.map_nil, List.prod_nil, one_mul]
      split_ifs with hkv
      · rw [one_le_div (pow_pos hlam_pos k)]
        exact pow_le_pow_right₀ hlam hkv
      · exact div_nonneg (pow_nonneg (le_of_lt hlam_pos) v) (pow_nonneg (le_of_lt hlam_pos) k)
  | cons dᵢ ds ih =>
      have hlt_i : lam ^ dᵢ < (q : ℝ) := hlt dᵢ (by simp)
      have hlt_tail : ∀ x ∈ ds, lam ^ x < (q : ℝ) := fun x hx => hlt x (by simp [hx])
      unfold W_uncap
      simp only [List.map_cons, List.prod_cons]
      split_ifs with hkv
      · have h1 : 1 ≤ mgfConst q dᵢ lam * (ds.map (fun x => mgfConst q x lam)).prod := by
          have ha : 1 ≤ mgfConst q dᵢ lam := one_le_mgfConst hq hlam hlt_i
          have hb : 1 ≤ (ds.map (fun x => mgfConst q x lam)).prod := hprod_ge1 ds hlt_tail
          nlinarith
        have h2 : 1 ≤ lam ^ v / lam ^ k := by
          rw [one_le_div (pow_pos hlam_pos k)]
          exact pow_le_pow_right₀ hlam hkv
        nlinarith
      · have hprod_nn : 0 ≤ (ds.map (fun x => mgfConst q x lam)).prod :=
          le_trans zero_le_one (hprod_ge1 ds hlt_tail)
        have hscale_nn : 0 ≤ (ds.map (fun x => mgfConst q x lam)).prod * (lam ^ v / lam ^ k) :=
          mul_nonneg hprod_nn
            (div_nonneg (pow_nonneg (le_of_lt hlam_pos) _) (pow_nonneg (le_of_lt hlam_pos) _))
        calc
          Phi q (k - v) dᵢ (fun t => W_uncap q k ds (v + t))
              ≤ Phi q (k - v) dᵢ (fun t =>
                  ((ds.map (fun x => mgfConst q x lam)).prod * (lam ^ v / lam ^ k)) * lam ^ t) := by
                refine Phi_mono_phi hqpos (k - v) dᵢ fun t _ => ?_
                have hstep := ih hlt_tail (v + t)
                rw [pow_add] at hstep
                have halg : (ds.map (fun x => mgfConst q x lam)).prod * (lam ^ v * lam ^ t / lam ^ k) =
                    (ds.map (fun x => mgfConst q x lam)).prod * (lam ^ v / lam ^ k) * lam ^ t := by ring
                linarith
          _ = ((ds.map (fun x => mgfConst q x lam)).prod * (lam ^ v / lam ^ k)) *
                Phi q (k - v) dᵢ (fun t => lam ^ t) :=
                Phi_scale hqpos (k - v) dᵢ hscale_nn _
          _ ≤ ((ds.map (fun x => mgfConst q x lam)).prod * (lam ^ v / lam ^ k)) * mgfConst q dᵢ lam :=
                mul_le_mul_of_nonneg_left (Phi_mgf_le hq (k - v) dᵢ hlam hlt_i) hscale_nn
          _ = mgfConst q dᵢ lam * (ds.map (fun x => mgfConst q x lam)).prod * (lam ^ v / lam ^ k) := by
                ring

/-- **Heterogeneous-Degree Product MGF Bound for Adaptive Sumcheck:**
For ANY finite chain ring `R`, ANY degree schedule `ds : List ℕ`, ANY initial discrepancy `Δ : R`,
ANY adaptive prover `P`, and ANY `λ ≥ 1` with `λ ^ dᵢ < q R` for all `dᵢ ∈ ds`,
`winProb P ≤ (∏ᵢ mgfConst (q R) dᵢ λ) * (λ ^ (len R - val Δ))⁻¹`. -/
theorem adaptive_sumcheck_le_prod_mgf
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]
    {ds : List ℕ} {Δ : R} (P : AdaptiveProver R ds Δ)
    {lam : ℝ} (hlam : 1 ≤ lam)
    (hlt : ∀ dᵢ ∈ ds, lam ^ dᵢ < (FiniteChainRing.q R : ℝ)) :
    winProb P ≤
      (ds.map (fun dᵢ => mgfConst (FiniteChainRing.q R) dᵢ lam)).prod *
        (lam ^ (FiniteChainRing.len (R := R) - FiniteChainRing.val Δ))⁻¹ := by
  have hlam_pos : 0 < lam := by linarith
  have hle : FiniteChainRing.val Δ ≤ FiniteChainRing.len (R := R) :=
    FiniteChainRing.val_le_len Δ
  have hratio : lam ^ (FiniteChainRing.val Δ) / lam ^ (FiniteChainRing.len (R := R)) =
      (lam ^ (FiniteChainRing.len (R := R) - FiniteChainRing.val Δ))⁻¹ := by
    have hlen : FiniteChainRing.len (R := R) =
        FiniteChainRing.val Δ + (FiniteChainRing.len (R := R) - FiniteChainRing.val Δ) := by omega
    conv_lhs => rw [hlen, pow_add]
    rw [div_mul_eq_div_div, div_self (pow_ne_zero _ (ne_of_gt hlam_pos)), one_div]
  rw [← hratio]
  exact le_trans (adaptive_sumcheck_le_uncapped_DP P)
    (W_uncap_le_prod_mgf (FiniteChainRing.two_le_q (R := R)) _ hlam hlt _)

/-- **Batched R1CS Zero-Check Product MGF Bound (`adaptive_sumcheck_batched_zerocheck_mgf`):**
For ANY finite chain ring `R`, `m : ℕ`, initial discrepancy `Δ : R` with guard gap
`t = len R - val Δ`, ANY `2m`-round adaptive prover `P` on the batched zero-check schedule
`(1^m, 3^m)`, and ANY `λ ≥ 1` with `λ ^ 3 < q R`,
`winProb P ≤ (mgfConst (q R) 1 λ) ^ m * (mgfConst (q R) 3 λ) ^ m * (λ ^ t)⁻¹`. -/
theorem adaptive_sumcheck_batched_zerocheck_mgf
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]
    (m : ℕ) {Δ : R}
    (P : AdaptiveProver R (List.replicate m 1 ++ List.replicate m 3) Δ)
    {lam : ℝ} (hlam : 1 ≤ lam) (hlt3 : lam ^ 3 < (FiniteChainRing.q R : ℝ)) :
    winProb P ≤
      (mgfConst (FiniteChainRing.q R) 1 lam) ^ m *
      (mgfConst (FiniteChainRing.q R) 3 lam) ^ m *
      (lam ^ (FiniteChainRing.len (R := R) - FiniteChainRing.val Δ))⁻¹ := by
  have hlt : ∀ dᵢ ∈ List.replicate m 1 ++ List.replicate m 3,
      lam ^ dᵢ < (FiniteChainRing.q R : ℝ) := by
    intro dᵢ hdᵢ
    rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hdᵢ
    rcases hdᵢ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact lt_of_le_of_lt (pow_le_pow_right₀ hlam (by omega : 1 ≤ 3)) hlt3
    · exact hlt3
  have h := adaptive_sumcheck_le_prod_mgf P hlam hlt
  simpa only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate] using h

/-- Multi-round Chernoff bound on `W_uncap`: for any `λ ≥ 1` with `λ^d < q` and any schedule
with `∀ dᵢ ∈ ds, dᵢ ≤ d`, `W_uncap q k ds v ≤ (mgfConst q d λ)^m * λ^(-(k - v))`. -/
theorem W_uncap_chernoff_le {q : ℕ} (hq : 2 ≤ q) (k d : ℕ)
    {ds : List ℕ} (hds : ∀ dᵢ ∈ ds, dᵢ ≤ d)
    {lam : ℝ} (hlam : 1 ≤ lam) (hlt : lam ^ d < (q : ℝ)) (v : ℕ) :
    W_uncap q k ds v ≤ (mgfConst q d lam) ^ ds.length * (lam ^ v / lam ^ k) := by
  have hqpos : 0 < q := by omega
  have hlam_pos : 0 < lam := by linarith
  have hM_ge1 : 1 ≤ mgfConst q d lam := one_le_mgfConst hq hlam hlt
  induction ds generalizing v with
  | nil =>
      unfold W_uncap
      simp only [List.length_nil, pow_zero, one_mul]
      split_ifs with hkv
      · rw [one_le_div (pow_pos hlam_pos k)]
        exact pow_le_pow_right₀ hlam hkv
      · exact div_nonneg (pow_nonneg (le_of_lt hlam_pos) v) (pow_nonneg (le_of_lt hlam_pos) k)
  | cons dᵢ ds ih =>
      have hdᵢ : dᵢ ≤ d := hds dᵢ (by simp)
      have hds' : ∀ x ∈ ds, x ≤ d := fun x hx => hds x (by simp [hx])
      unfold W_uncap
      simp only [List.length_cons]
      split_ifs with hkv
      · have h1 : 1 ≤ (mgfConst q d lam) ^ (ds.length + 1) := one_le_pow₀ hM_ge1
        have h2 : 1 ≤ lam ^ v / lam ^ k := by
          rw [one_le_div (pow_pos hlam_pos k)]
          exact pow_le_pow_right₀ hlam hkv
        nlinarith
      · have hscale_nn : 0 ≤ (mgfConst q d lam) ^ ds.length * (lam ^ v / lam ^ k) :=
          mul_nonneg (pow_nonneg (by linarith) _)
            (div_nonneg (pow_nonneg (le_of_lt hlam_pos) _) (pow_nonneg (le_of_lt hlam_pos) _))
        calc
          Phi q (k - v) dᵢ (fun t => W_uncap q k ds (v + t))
              ≤ Phi q (k - v) dᵢ (fun t =>
                  ((mgfConst q d lam) ^ ds.length * (lam ^ v / lam ^ k)) * lam ^ t) := by
                refine Phi_mono_phi hqpos (k - v) dᵢ fun t _ => ?_
                have hstep := ih hds' (v + t)
                rw [pow_add] at hstep
                have halg : (mgfConst q d lam) ^ ds.length * (lam ^ v * lam ^ t / lam ^ k) =
                    (mgfConst q d lam) ^ ds.length * (lam ^ v / lam ^ k) * lam ^ t := by ring
                linarith
          _ = ((mgfConst q d lam) ^ ds.length * (lam ^ v / lam ^ k)) *
                Phi q (k - v) dᵢ (fun t => lam ^ t) :=
                Phi_scale hqpos (k - v) dᵢ hscale_nn _
          _ ≤ ((mgfConst q d lam) ^ ds.length * (lam ^ v / lam ^ k)) *
                Phi q (k - v) d (fun t => lam ^ t) :=
                mul_le_mul_of_nonneg_left (Phi_mono_d q (k - v) hdᵢ _) hscale_nn
          _ ≤ ((mgfConst q d lam) ^ ds.length * (lam ^ v / lam ^ k)) * mgfConst q d lam :=
                mul_le_mul_of_nonneg_left (Phi_mgf_le hq (k - v) d hlam hlt) hscale_nn
          _ = (mgfConst q d lam) ^ (ds.length + 1) * (lam ^ v / lam ^ k) := by
                rw [pow_succ]; ring

/-- **Theorem 2b (DP Closed-Form Soundness Bound, incorporating Hostile Referee W3-A side condition):**
For `q ≥ 2`, uniform degree bound `d ≥ 1`, `m = ds.length ≥ 1`, guard gap `t = k - v ≥ 1`,
and the mandatory side condition **`m * d ≤ t * (q - 1)`**:
`W_uncap q k ds v ≤ (1 - 1/q)^m * ((t + md)/(md))^m * ((t + md)/t)^(t/d) * q^(-t/d)`. -/
theorem W_uncap_closed_form {q k v d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    {ds : List ℕ} (hm : 1 ≤ ds.length) (hds : ∀ dᵢ ∈ ds, dᵢ ≤ d)
    (ht : 1 ≤ k - v)
    (hside : ds.length * d ≤ (k - v) * (q - 1)) :
    let m : ℕ := ds.length
    let t : ℕ := k - v
    W_uncap q k ds v ≤
      ((1 - 1 / (q : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (m * d : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (t : ℝ)) ^ ((t : ℝ) / (d : ℝ))) *
      ((q : ℝ) ^ (-(t : ℝ) / (d : ℝ))) := by
  intro m t
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have hmd_pos : (0 : ℝ) < (m : ℝ) * (d : ℝ) := mul_pos hmpos hdpos
  have htmd_pos : (0 : ℝ) < (t : ℝ) + (m : ℝ) * (d : ℝ) := by linarith
  set A : ℝ := (t : ℝ) * (q : ℝ) / ((t : ℝ) + (m : ℝ) * (d : ℝ))
  have hA_ge1 : 1 ≤ A := by
    dsimp [A]
    rw [one_le_div htmd_pos]
    have hsideR : (m : ℝ) * (d : ℝ) ≤ (t : ℝ) * ((q : ℝ) - 1) := by
      have h1 : ((m * d : ℕ) : ℝ) ≤ (((t * (q - 1) : ℕ) : ℝ)) := Nat.cast_le.2 hside
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1
      exact h1
    linarith
  have hA_pos : 0 < A := by linarith
  have hA_lt_q : A < (q : ℝ) := by
    dsimp [A]
    rw [div_lt_iff₀ htmd_pos]
    nlinarith
  set lam : ℝ := A ^ (1 / (d : ℝ))
  have hlam_ge1 : 1 ≤ lam := Real.one_le_rpow hA_ge1 (by positivity)
  have hlam_pos : 0 < lam := by linarith
  have hlam_pow_d : lam ^ d = A := by
    dsimp [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA_pos)]
    have h1 : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hdpos)
    rw [h1, Real.rpow_one]
  have hlam_lt_q : lam ^ d < (q : ℝ) := hlam_pow_d.symm ▸ hA_lt_q
  have hchern := W_uncap_chernoff_le hq k d hds hlam_ge1 hlam_lt_q v
  -- Simplify `mgfConst q d lam`
  have hM_eq : mgfConst q d lam = (1 - 1 / (q : ℝ)) * (((t : ℝ) + (m : ℝ) * (d : ℝ)) / ((m : ℝ) * (d : ℝ))) := by
    unfold mgfConst
    rw [hlam_pow_d]
    dsimp [A]
    field_simp [ne_of_gt hqpos, ne_of_gt htmd_pos, ne_of_gt hmd_pos]
    ring
  -- Simplify `lam ^ v / lam ^ k = ((t + m*d) / t) ^ (t / d) * q ^ (-t / d)`
  have hvk : v ≤ k := by omega
  have hlam_ratio : lam ^ v / lam ^ k =
      (((t : ℝ) + (m : ℝ) * (d : ℝ)) / (t : ℝ)) ^ ((t : ℝ) / (d : ℝ)) *
      ((q : ℝ) ^ (-(t : ℝ) / (d : ℝ))) := by
    have hk_eq : k = v + t := by omega
    have h1 : lam ^ v / lam ^ k = (lam ^ t)⁻¹ := by
      rw [hk_eq, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero v (ne_of_gt hlam_pos)), one_div]
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hlam_pos)]
    dsimp [lam]
    rw [← Real.rpow_mul (le_of_lt hA_pos)]
    have hexp : 1 / (d : ℝ) * -((t : ℝ)) = -(t : ℝ) / (d : ℝ) := by ring
    rw [hexp]
    dsimp [A]
    have hfrac : (t : ℝ) * (q : ℝ) / ((t : ℝ) + (m : ℝ) * (d : ℝ)) =
        (((t : ℝ) + (m : ℝ) * (d : ℝ)) / (t : ℝ))⁻¹ * (q : ℝ) := by
      field_simp [ne_of_gt htpos, ne_of_gt htmd_pos]
    rw [hfrac, Real.mul_rpow (inv_nonneg.2 (div_nonneg (le_of_lt htmd_pos) (le_of_lt htpos)))
          (le_of_lt hqpos),
        Real.inv_rpow (div_nonneg (le_of_lt htmd_pos) (le_of_lt htpos)),
        ← Real.rpow_neg (div_nonneg (le_of_lt htmd_pos) (le_of_lt htpos))]
    congr 2
    ring
  refine le_trans hchern ?_
  rw [hM_eq, mul_pow, hlam_ratio]
  have heq :
      (1 - 1 / (q : ℝ)) ^ m * (((t : ℝ) + (m : ℝ) * (d : ℝ)) / ((m : ℝ) * (d : ℝ))) ^ m *
        ((((t : ℝ) + (m : ℝ) * (d : ℝ)) / (t : ℝ)) ^ ((t : ℝ) / (d : ℝ)) *
          (q : ℝ) ^ (-(t : ℝ) / (d : ℝ))) =
      ((1 - 1 / (q : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (m * d : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (t : ℝ)) ^ ((t : ℝ) / (d : ℝ))) *
      ((q : ℝ) ^ (-(t : ℝ) / (d : ℝ))) := by
    ring
  exact le_of_eq heq

/-- **Theorem 2b (Adaptive Sumcheck Closed-Form Soundness Bound):**
For ANY finite chain ring `R`, ANY adaptive `m`-round Sumcheck prover `P` (EVEN ONE THAT
ARBITRARILY DROPS VALUATIONS `u_i < v_{i-1}`!) with `m ≥ 1`, uniform degree bound `d ≥ 1`,
guard gap `t = len R - val Δ ≥ 1`, and side condition **`m * d ≤ t * (q R - 1)`**:
`winProb P ≤ (1 - 1/q)^m * ((t + md)/(md))^m * ((t + md)/t)^(t/d) * q^(-t/d)`. -/
theorem adaptive_sumcheck_closed_form
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]
    {d : ℕ} (hd : 1 ≤ d)
    {ds : List ℕ} (hm : 1 ≤ ds.length) (hds : ∀ dᵢ ∈ ds, dᵢ ≤ d)
    {Δ : R} (ht : 1 ≤ FiniteChainRing.len (R := R) - FiniteChainRing.val Δ)
    (hside : ds.length * d ≤ (FiniteChainRing.len (R := R) - FiniteChainRing.val Δ) *
      (FiniteChainRing.q R - 1))
    (P : AdaptiveProver R ds Δ) :
    let m : ℕ := ds.length
    let t : ℕ := FiniteChainRing.len (R := R) - FiniteChainRing.val Δ
    winProb P ≤
      ((1 - 1 / (FiniteChainRing.q R : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (m * d : ℝ)) ^ m) *
      (((t + m * d : ℝ) / (t : ℝ)) ^ ((t : ℝ) / (d : ℝ))) *
      ((FiniteChainRing.q R : ℝ) ^ (-(t : ℝ) / (d : ℝ))) :=
  le_trans (adaptive_sumcheck_le_uncapped_DP P)
    (W_uncap_closed_form (FiniteChainRing.two_le_q (R := R)) hd hm hds ht hside)

/-! ## Theorem 2c: Exact Multilinear (`d = 1`) Closed Form — Negative-Binomial Tail -/

/-- The exact negative-binomial tail probability `P[G_1 + ... + G_m ≥ t]` where
`G_i ∼ Geometric(1 - 1/q)` on `ℕ` (`P[G_i = j] = (1 - 1/q) * q^(-j)`):
`negBinTail q m t = ∑_{j=0}^{m-1} C(t + j - 1, j) * (1 - 1/q)^j * (1/q)^t` for `t ≥ 1`,
and `1` for `t = 0`. -/
noncomputable def negBinTail (q m t : ℕ) : ℝ :=
  if t = 0 then 1
  else ∑ j ∈ Finset.range m,
    ((Nat.choose (t + j - 1) j : ℕ) : ℝ) * (1 - 1 / (q : ℝ)) ^ j * (1 / (q : ℝ)) ^ t

lemma negBinTail_zero_t (q m : ℕ) : negBinTail q m 0 = 1 := by
  simp [negBinTail]

lemma negBinTail_zero_m {t : ℕ} (ht : 1 ≤ t) (q : ℕ) : negBinTail q 0 t = 0 := by
  have ht0 : t ≠ 0 := by omega
  simp [negBinTail, ht0]

lemma negBinTail_recurrence (q m t : ℕ) :
    negBinTail q (m + 1) (t + 1) =
      (1 - 1 / (q : ℝ)) * negBinTail q m (t + 1) + (1 / (q : ℝ)) * negBinTail q (m + 1) t := by
  cases t with
  | zero =>
      simp only [negBinTail, one_ne_zero, ↓reduceIte,
        Nat.zero_add, Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, one_mul, pow_one,
        mul_one]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
  | succ t' =>
      simp only [negBinTail, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Finset.mul_sum]
      rw [Finset.sum_range_succ' (fun j =>
        ((Nat.choose (t' + 1 + 1 + j - 1) j : ℕ) : ℝ) * (1 - 1 / (q : ℝ)) ^ j *
          (1 / (q : ℝ)) ^ (t' + 1 + 1))]
      rw [Finset.sum_range_succ' (fun j =>
        (1 / (q : ℝ)) * (((Nat.choose (t' + 1 + j - 1) j : ℕ) : ℝ) * (1 - 1 / (q : ℝ)) ^ j *
          (1 / (q : ℝ)) ^ (t' + 1)))]
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
      have hterm0 : (1 / (q : ℝ)) ^ (t' + 1 + 1) = (1 / (q : ℝ)) * (1 / (q : ℝ)) ^ (t' + 1) :=
        pow_succ' (1 / (q : ℝ)) (t' + 1)
      have hsum_eq :
          ∑ k ∈ Finset.range m,
            ((Nat.choose (t' + 1 + 1 + (k + 1) - 1) (k + 1) : ℕ) : ℝ) *
              (1 - 1 / (q : ℝ)) ^ (k + 1) * (1 / (q : ℝ)) ^ (t' + 1 + 1) =
          (∑ k ∈ Finset.range m,
            (1 - 1 / (q : ℝ)) * (((Nat.choose (t' + 1 + 1 + k - 1) k : ℕ) : ℝ) *
              (1 - 1 / (q : ℝ)) ^ k * (1 / (q : ℝ)) ^ (t' + 1 + 1))) +
          (∑ k ∈ Finset.range m,
            (1 / (q : ℝ)) * (((Nat.choose (t' + 1 + (k + 1) - 1) (k + 1) : ℕ) : ℝ) *
              (1 - 1 / (q : ℝ)) ^ (k + 1) * (1 / (q : ℝ)) ^ (t' + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpascal : Nat.choose (t' + 1 + 1 + (k + 1) - 1) (k + 1) =
            Nat.choose (t' + 1 + 1 + k - 1) k + Nat.choose (t' + 1 + (k + 1) - 1) (k + 1) := by
          have h1 : t' + 1 + 1 + (k + 1) - 1 = (t' + k + 1) + 1 := by omega
          have h2 : t' + 1 + 1 + k - 1 = t' + k + 1 := by omega
          have h3 : t' + 1 + (k + 1) - 1 = t' + k + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        rw [hpascal, Nat.cast_add, pow_succ (1 - 1 / (q : ℝ)) k, pow_succ' (1 / (q : ℝ)) (t' + 1)]
        ring
      rw [hsum_eq, hterm0]
      ring

/-- Helper: `Phi q t 1 (fun u => negBinTail q m (t - u)) = negBinTail q (m + 1) t`. -/
lemma Phi_deg_one_negBinTail {q : ℕ} (hq : 0 < q) (m t : ℕ) :
    Phi q t 1 (fun u => negBinTail q m (t - u)) = negBinTail q (m + 1) t := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hq)
  induction t with
  | zero =>
      rw [Phi_zero, Nat.sub_zero, negBinTail_zero_t, negBinTail_zero_t]
  | succ t ih =>
      have hmono : Monotone (fun u => negBinTail q m (t + 1 - u)) := by
        -- Show `negBinTail q m` is antitone in `t`
        have hanti : ∀ (a b : ℕ), a ≤ b → negBinTail q m b ≤ negBinTail q m a := by
          intro a b hab
          -- Induction on `m` using `negBinTail_recurrence`
          clear ih
          induction m generalizing a b with
          | zero =>
              cases a with
              | zero =>
                  rw [negBinTail_zero_t]
                  cases b with
                  | zero => rw [negBinTail_zero_t]
                  | succ b' => rw [negBinTail_zero_m (Nat.succ_pos _)]; norm_num
              | succ a' =>
                  rw [negBinTail_zero_m (Nat.succ_pos _), negBinTail_zero_m (by omega)]
          | succ m ihm =>
              have hstep : ∀ s : ℕ, negBinTail q (m + 1) (s + 1) ≤ negBinTail q (m + 1) s := by
                intro s
                induction s with
                | zero =>
                    rw [negBinTail_zero_t, negBinTail_recurrence q m 0, negBinTail_zero_t]
                    have hle1 : negBinTail q m 1 ≤ 1 := by
                      have := ihm 0 1 (Nat.zero_le 1)
                      rwa [negBinTail_zero_t] at this
                    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 hq
                    have h1sub : 0 ≤ 1 - 1 / (q : ℝ) := by
                      rw [sub_nonneg, div_le_one (Nat.cast_pos.2 hq)]; exact hq_ge1
                    nlinarith
                | succ s ihs =>
                    conv_lhs => rw [negBinTail_recurrence q m (s + 1)]
                    conv_rhs => rw [negBinTail_recurrence q m s]
                    have h1 := ihm (s + 1) (s + 2) (by omega)
                    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.2 hq
                    have h1sub : 0 ≤ 1 - 1 / (q : ℝ) := by
                      rw [sub_nonneg, div_le_one (Nat.cast_pos.2 hq)]; exact hq_ge1
                    have hinv : 0 ≤ 1 / (q : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg q)
                    nlinarith
              induction hab with
              | refl => exact le_rfl
              | step _ ihb => exact le_trans (hstep _) ihb
        intro a b hab
        exact hanti (t + 1 - b) (t + 1 - a) (Nat.sub_le_sub_left hab (t + 1))
      rw [Phi_deg_one_succ hq t hmono, Nat.sub_zero]
      have hsub : (fun u => negBinTail q m (t + 1 - (u + 1))) =
          (fun u => negBinTail q m (t - u)) := by
        funext u; congr 1; omega
      rw [hsub, ih, negBinTail_recurrence q m t]
      have hqsub : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by
        field_simp [hq0]
      rw [hqsub]

/-- Exact multilinear equality on `W_cap`: for `q ≥ 2`, `W_cap q k (replicate m 1) v = negBinTail q m (k - v)`. -/
theorem W_cap_multilinear_eq_negBinTail {q : ℕ} (hq : 2 ≤ q) (k m v : ℕ) :
    W_cap q k (List.replicate m 1) v = negBinTail q m (k - v) := by
  have hqpos : 0 < q := by omega
  induction m generalizing v with
  | zero =>
      simp only [List.replicate_zero, W_cap]
      by_cases hkv : k ≤ v
      · have h0 : k - v = 0 := by omega
        rw [h0, negBinTail_zero_t]
        simp [hkv]
      · have hpos : 1 ≤ k - v := by omega
        rw [negBinTail_zero_m hpos]
        simp [hkv]
  | succ m ih =>
      simp only [List.replicate_succ, W_cap]
      by_cases hkv : k ≤ v
      · have h0 : k - v = 0 := by omega
        rw [h0, negBinTail_zero_t]
        simp [hkv]
      · simp only [hkv, ↓reduceIte]
        rw [← Phi_deg_one_eq_PhiCap hq]
        have hfn : (fun t => W_cap q k (List.replicate m 1) (v + t)) =
            (fun t => negBinTail q m (k - v - t)) := by
          funext t
          rw [ih (v + t)]
          congr 1; omega
        rw [hfn]
        exact Phi_deg_one_negBinTail hqpos m (k - v)

/-- **Theorem 2c (Exact Multilinear Closed Form):**
For ANY finite chain ring `R`, ANY number of rounds `m : ℕ`, and ANY initial discrepancy `Δ : R`,
the exact adaptive Sumcheck winning probability for multilinear (`d_i = 1`) Sumcheck equals the
exact negative-binomial tail `negBinTail (q R) m (len R - val Δ)`. -/
theorem multilinear_exact_negbin
    {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]
    (m : ℕ) (Δ : R) :
    maxWinProb R (List.replicate m 1) Δ =
      negBinTail (FiniteChainRing.q R) m (FiniteChainRing.len (R := R) - FiniteChainRing.val Δ) := by
  have hds : ∀ d ∈ List.replicate m 1, 1 ≤ d ∧ d ≤ FiniteChainRing.q R := by
    intro d hd
    rw [List.mem_replicate] at hd
    rw [hd.2]
    exact ⟨le_rfl, by have := FiniteChainRing.two_le_q (R := R); omega⟩
  rw [(adaptive_sumcheck_exact_of_le_q hds Δ).1]
  exact W_cap_multilinear_eq_negBinTail (FiniteChainRing.two_le_q (R := R)) _ m _

end RingSumcheckHensel
