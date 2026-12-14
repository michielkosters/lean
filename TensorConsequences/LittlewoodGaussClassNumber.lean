module

public import Mathlib

/-!
# Littlewood's Conditional Bounds on `|L(1, χ)|` and Gauss's Class Number Lower Bound

Under OpenAI's **Generalized Riemann Hypothesis (`GRH`)** (Family 384), we prove:

1. **Part 1 — Littlewood's (1928) Effective Bounds on `|L(1, χ)|`:**
   - Upper bound: `‖DirichletCharacter.LFunction χ 1‖ ≤ C₂ * Real.log (Real.log q)`
   - Lower bound: `C₁ / Real.log (Real.log q) ≤ ‖DirichletCharacter.LFunction χ 1‖`
   for every nontrivial (in particular, primitive) Dirichlet character `χ` mod `q` (`q ≥ 3`).
   The proof constructs a holomorphic branch of `log L(s, χ)` on `ball 2 (3 / 2)` from `GRH`,
   applies Mathlib's `Complex.borelCaratheodory` on `ball 2 (11 / 8)` using a partial-summation
   bound `‖L(s, χ)‖ ≤ C * q`, bounds `deriv (log L)` via Cauchy's integral formula, interpolates
   between `1 + δ` and `3 / 4` via Hadamard's Three-Circles Theorem, and integrates over `[1, 1 + δ]`
   against Mertens' prime-reciprocal bound.

2. **Part 2 — Gauss's Effective Imaginary Quadratic Class Number Lower Bound:**
   - For every imaginary quadratic field `K` (`finrank ℚ K = 2`, `discr K = -D < 0`), we construct
     the primitive quadratic character `χ_{-D}`, prove the Dedekind zeta factorization
     `dedekindZeta K s = riemannZeta s * LFunction χ_{-D} s` for `1 < s.re` via Kummer–Dedekind,
     and deduce Dirichlet's class number formula from `NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`.
   - Combining with Littlewood's lower bound yields
     `classNumber K ≥ c * Real.sqrt D / Real.log (Real.log D)`
     and an explicit effective threshold `D₀(h₀)` solving Gauss's class number problem under `GRH`.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.LittlewoodGaussClassNumber

open Complex DirichletCharacter ZMod Filter Topology Metric Set Real

/-! ## Section 1: Generalized Riemann Hypothesis (GRH) and Nonvanishing on `Re(s) > 1/2` -/

/-- **Generalized Riemann Hypothesis (`GRH`)** (OpenAI Family 384 interface):
for every modulus `q ≥ 1` and every primitive Dirichlet character `χ : DirichletCharacter ℂ q`,
`DirichletCharacter.LFunction χ s ≠ 0` throughout the open strip `1 / 2 < s.re < 1`.
(For `q = 1`, `LFunction` is `riemannZeta`, so this includes the Riemann Hypothesis.) -/
def GRH : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ {s : ℂ}, 1 / 2 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s ≠ 0

/-- Under `GRH`, every Dirichlet L-function is nonvanishing on the entire open half-plane
`1 / 2 < s.re` (away from the pole `s = 1` when `χ = 1`). -/
theorem LFunction_ne_zero_of_half_lt_re (hGRH : GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hs1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs hs1
  · push Not at hs1
    have hneq1 : s ≠ 1 := by
      intro h
      rw [h, one_re] at hs1
      linarith
    have hcond_nz : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hfac := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
      χ.primitiveCharacter (.inr hneq1)
    rw [χ.changeLevel_primitiveCharacter] at hfac
    rw [hfac]
    refine mul_ne_zero (hGRH χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hs hs1) ?_
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_two : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hnorm_lt : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul]
      calc ‖χ.primitiveCharacter p‖ * ‖(p : ℂ) ^ (-s)‖
          ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
            mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one _) (norm_nonneg _)
        _ = (p : ℝ) ^ (-s.re) := by
            rw [one_mul, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
            simp
        _ < 1 := by
            rw [Real.rpow_neg (by positivity)]
            refine inv_lt_one_of_one_lt₀ ?_
            exact Real.one_lt_rpow (by linarith) (by linarith)
    intro hzero
    have h1 : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
    rw [h1, norm_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt

/-! ## Section 2: Partial Summation Continuation and Convexity-Free Strip Bound -/

/-- Partial sums of a nontrivial Dirichlet character mod `q` are bounded in norm by `q`. -/
private lemma norm_sum_character_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ m‖ ≤ (q : ℝ) := by
  have hsum_q : ∑ a : ZMod q, χ a = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ k : ℕ, ∑ m ∈ Finset.Ico (k * q) ((k + 1) * q), χ m = 0 := by
    intro k
    have hshift : ∑ m ∈ Finset.Ico (k * q) ((k + 1) * q), χ (m : ZMod q) =
        ∑ r ∈ Finset.range q, χ ((k * q + r : ℕ) : ZMod q) := by
      rw [show (k + 1) * q = k * q + q by ring]
      refine Finset.sum_bij (fun m _ => m - k * q) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_Ico] at hm₁ hm₂
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        exact ⟨k * q + r, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        congr 2
        omega
    rw [hshift]
    have hmod : ∀ r : ℕ, χ ((k * q + r : ℕ) : ZMod q) = χ (r : ZMod q) := by
      intro r
      push_cast
      simp
    simp_rw [hmod]
    have hbij : ∑ r ∈ Finset.range q, χ (r : ZMod q) = ∑ a : ZMod q, χ a := by
      refine Finset.sum_bij (fun r _ => (r : ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ hr₁ r₂ hr₂ h
        rw [Finset.mem_range] at hr₁ hr₂
        have hv : ((r₁ : ZMod q).val) = ((r₂ : ZMod q).val) := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at hv
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), by simp⟩
      · intro _ _; rfl
    rw [hbij]
    exact hsum_q
  let k := n / q
  have hk : k * q ≤ n := Nat.div_mul_le_self n q
  have hk1 : n < (k + 1) * q := by
    rw [Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (NeZero.pos q)
  have hsplit : ∑ m ∈ Finset.Ico 0 (n + 1), χ m =
      ∑ j ∈ Finset.range k, ∑ m ∈ Finset.Ico (j * q) ((j + 1) * q), χ m +
      ∑ m ∈ Finset.Ico (k * q) (n + 1), χ m := by
    have hfull : ∀ K : ℕ, ∑ m ∈ Finset.Ico 0 (K * q), χ m =
        ∑ j ∈ Finset.range K, ∑ m ∈ Finset.Ico (j * q) ((j + 1) * q), χ m := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive]
        · exact Nat.zero_le _
        · exact Nat.mul_le_mul_right q K.le_succ
    rw [← hfull k, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
  have hzero_cast : (∑ m ∈ Finset.Ico 0 (n + 1), χ m) = ∑ m ∈ Finset.Icc 1 n, χ m := by
    rw [← Finset.range_eq_Ico, Finset.sum_range_eq_add_Ico _ (by omega)]
    have hq1 : q ≠ 1 := by
      intro hq1
      subst hq1
      apply hχ
      ext a
      rw [Subsingleton.elim a 1, Units.val_one, map_one, map_one]
    have h0 : χ (0 : ZMod q) = 0 := by
      have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq1
      exact χ.map_nonunit not_isUnit_zero
    have hIco : Finset.Ico (0 + 1) (n + 1) = Finset.Icc 1 n := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [Nat.cast_zero, h0, zero_add, hIco]
  rw [← hzero_cast, hsplit]
  have hblocks0 : ∑ j ∈ Finset.range k, ∑ m ∈ Finset.Ico (j * q) ((j + 1) * q), χ m = 0 :=
    Finset.sum_eq_zero fun j _ => hblock j
  rw [hblocks0, zero_add]
  have hcard : n + 1 - k * q ≤ q := by
    have : n + 1 ≤ k * q + q := by linarith [show (k + 1) * q = k * q + q by ring]
    omega
  calc ‖∑ m ∈ Finset.Ico (k * q) (n + 1), χ m‖
      ≤ ∑ m ∈ Finset.Ico (k * q) (n + 1), ‖χ (m : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Ico (k * q) (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => χ.norm_le_one _
    _ = ((n + 1 - k * q : ℕ) : ℝ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast hcard

/-- Difference bound `‖n^(-s) - (n+1)^(-s)‖ ≤ ‖s‖ * n^(-s.re - 1)` for `n ≥ 1` and `0 ≤ s.re + 1`. -/
private lemma norm_natCast_cpow_neg_sub_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 ≤ s.re + 1) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  let g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hle : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
  have hdiff : ∀ t ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      HasDerivWithinAt g (-s * (t : ℂ) ^ (-s - 1)) (Set.Icc (n : ℝ) (n + 1 : ℝ)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast hn) ht.1
    have hc : HasDerivAt (fun x : ℂ => x ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      refine (Complex.hasStrictDerivAt_cpow_const
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht_pos)))).hasDerivAt.congr_deriv ?_
      ring
    exact hc.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
      ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast hn) ht.1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [sub_re, neg_re, one_re]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    rw [show -s.re - 1 = -(s.re + 1) by ring, Real.rpow_neg ht_pos.le,
      Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_le_rpow hn_pos.le ht.1 hs)
  have hmvt := (convex_Icc (n : ℝ) (n + 1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
  have hnorm_sub : ‖(n + 1 : ℝ) - (n : ℝ)‖ = 1 := by norm_num
  have hgn : g (n : ℝ) = (n : ℂ) ^ (-s) := rfl
  have hgn1 : g (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by simp [g]
  rw [hnorm_sub, mul_one, norm_sub_rev, hgn, hgn1] at hmvt
  exact hmvt

/-- Partial summation series representing `DirichletCharacter.LFunction χ s` for `s.re > 0`. -/
private def partialSumLSeries {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (∑ m ∈ Finset.Icc 1 (n + 1), χ m) *
    (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))

/-- Finite partial summation identity for Dirichlet character sums. -/
private lemma sum_Icc_character_div_cpow_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 (N + 1), χ n * (n : ℂ) ^ (-s) =
      (∑ m ∈ Finset.Icc 1 (N + 1), χ m) * ((N + 1 : ℕ) : ℂ) ^ (-s) +
      ∑ n ∈ Finset.range N, (∑ m ∈ Finset.Icc 1 (n + 1), χ m) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    have hS : ∑ m ∈ Finset.Icc 1 (N + 1 + 1), χ m =
        (∑ m ∈ Finset.Icc 1 (N + 1), χ m) + χ ((N + 2 : ℕ) : ZMod q) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hS, show N + 1 + 1 = N + 2 by omega]
    ring

/-- On `1 < s.re`, `LFunction χ s = partialSumLSeries χ s` for nontrivial `χ`. -/
private lemma LFunction_eq_partialSumLSeries_of_one_lt_re {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = partialSumLSeries χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm : ∀ n : ℕ, LSeries.term (χ ·) s n = if n = 0 then 0 else χ n * (n : ℂ) ^ (-s) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, cpow_neg, div_eq_mul_inv]
  have h1 : HasSum (fun n : ℕ => LSeries.term (χ ·) s n) (LSeries (χ ·) s) := hsum.LSeriesHasSum
  have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 (N + 1), χ n * (n : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (χ ·) s)) := by
    have hlim0 := h1.tendsto_sum_nat
    have hcomp := hlim0.comp (tendsto_add_atTop_nat 2)
    refine hcomp.congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_eq_add_Ico _ (by omega)]
    simp only [hterm 0, ↓reduceIte, zero_add]
    have hIco : Finset.Ico (0 + 1) (N + 2) = Finset.Icc 1 (N + 1) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    simp only [hterm n, hn0, ↓reduceIte]
  have hS_lim : Tendsto (fun N : ℕ =>
      (∑ m ∈ Finset.Icc 1 (N + 1), χ m) * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re))
      (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp only [neg_re]
      exact mul_le_mul_of_nonneg_right (norm_sum_character_le hχ (N + 1)) (by positivity)
    · have ht := (tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp
        ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
      simpa using ht.const_mul (q : ℝ)
  have hps_summable : Summable (fun n : ℕ => (∑ m ∈ Finset.Icc 1 (n + 1), χ m) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
        (q : ℝ) * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) ?_ fun n => ?_
    · have hsr : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re - 1)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      exact ((summable_nat_add_iff 1).mpr hsr).mul_left ((q : ℝ) * ‖s‖)
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul (norm_sum_character_le hχ (n + 1))
        (norm_natCast_cpow_neg_sub_le (by omega) (by linarith))
        (norm_nonneg _) (by positivity)
  have hlim2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 (N + 1), χ n * (n : ℂ) ^ (-s))
      atTop (𝓝 (0 + partialSumLSeries χ s)) := by
    simp_rw [sum_Icc_character_div_cpow_eq]
    exact hS_lim.add hps_summable.hasSum.tendsto_sum_nat
  rw [zero_add] at hlim2
  exact tendsto_nhds_unique hlim1 hlim2

/-- Locally uniform convergence and analyticity of `partialSumLSeries χ` on `1 / 2 < s.re`,
yielding `LFunction χ s = partialSumLSeries χ s` on `1 / 2 < s.re`. -/
private lemma LFunction_eq_partialSumLSeries {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.LFunction χ s = partialSumLSeries χ s := by
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUp : IsPreconnected U :=
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  let f : ℕ → ℂ → ℂ := fun n z => (∑ m ∈ Finset.Icc 1 (n + 1), χ m) *
    (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  have hloc : SummableLocallyUniformlyOn f U := by
    refine summableLocallyUniformlyOn_of_of_forall_exists_nhds fun x hx => ?_
    have hx' : 1 / 2 < x.re := hx
    let δ : ℝ := (x.re - 1 / 2) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨closedBall x δ, nhdsWithin_le_nhds (closedBall_mem_nhds x hδ), ?_⟩
    let r : ℝ := x.re - δ
    have hr : 1 / 2 < r := by dsimp [r, δ]; linarith
    let u : ℕ → ℝ := fun n => (q : ℝ) * (‖x‖ + δ) * ((n + 1 : ℕ) : ℝ) ^ (-r - 1)
    have hu : Summable u := by
      have hsr : Summable (fun n : ℕ => (n : ℝ) ^ (-r - 1)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      exact ((summable_nat_add_iff 1).mpr hsr).mul_left ((q : ℝ) * (‖x‖ + δ))
    have htu : TendstoUniformlyOn (fun (s : Finset ℕ) (z : ℂ) => ∑ n ∈ s, f n z)
        (fun z => ∑' n, f n z) atTop (closedBall x δ) := by
      refine tendstoUniformlyOn_tsum hu fun n z hz => ?_
      have hdist : dist z x ≤ δ := mem_closedBall.mp hz
      have hz_norm : ‖z‖ ≤ ‖x‖ + δ := by
        calc ‖z‖ = ‖(z - x) + x‖ := by ring_nf
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ δ + ‖x‖ := by rw [← Complex.dist_eq]; linarith
          _ = ‖x‖ + δ := by ring
      have hz_re : r ≤ z.re := by
        have h1 : |z.re - x.re| ≤ dist z x := by
          rw [Complex.dist_eq]
          simpa using Complex.abs_re_le_norm (z - x)
        linarith [(abs_le.mp (h1.trans hdist)).1]
      have hpow_le : ((n + 1 : ℕ) : ℝ) ^ (-z.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-r - 1) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
        linarith
      calc ‖f n z‖
          = ‖∑ m ∈ Finset.Icc 1 (n + 1), χ m‖ *
              ‖((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)‖ := norm_mul _ _
        _ ≤ (q : ℝ) * (‖z‖ * ((n + 1 : ℕ) : ℝ) ^ (-z.re - 1)) :=
            mul_le_mul (norm_sum_character_le hχ (n + 1))
              (norm_natCast_cpow_neg_sub_le (by omega) (by linarith)) (norm_nonneg _) (by positivity)
        _ ≤ (q : ℝ) * ((‖x‖ + δ) * ((n + 1 : ℕ) : ℝ) ^ (-r - 1)) := by gcongr
        _ = u n := by simp [u, mul_assoc]
    exact (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr htu).summableUniformlyOn
  have hdiff_ps : DifferentiableOn ℂ (partialSumLSeries χ) U := by
    refine hloc.differentiableOn hUo fun n z _ => ?_
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.sub ?_ ?_
    · exact ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_cast)))
    · exact ((differentiableAt_id.neg).const_cpow (Or.inl (by norm_cast)))
  have hdiff_L : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (analyticOnNhd_univ_iff_differentiable.mpr (DirichletCharacter.differentiable_LFunction hχ)).mono
      (Set.subset_univ _)
  have hana_ps : AnalyticOnNhd ℂ (partialSumLSeries χ) U :=
    hdiff_ps.analyticOnNhd hUo
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] partialSumLSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hV] with z hz
    exact LFunction_eq_partialSumLSeries_of_one_lt_re hχ hz
  exact hdiff_L.eqOn_of_preconnected_of_eventuallyEq hana_ps hUp (by simp [U]; norm_num) hev hs

/-- Explicit bound on `‖LFunction χ s‖` on `closedBall (2 : ℂ) (11 / 8)`:
since `5 / 8 ≤ s.re` and `‖s‖ ≤ 27 / 8`, we have `‖LFunction χ s‖ ≤ C_L * q`. -/
private lemma norm_LFunction_le_of_mem_closedBall {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ closedBall (2 : ℂ) (11 / 8)) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * (27 / 8) *
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ))) := by
  have hdist : dist s 2 ≤ 11 / 8 := mem_closedBall.mp hs
  have hsre : 5 / 8 ≤ s.re := by
    have h1 : |s.re - 2| ≤ dist s 2 := by
      rw [Complex.dist_eq]
      simpa using Complex.abs_re_le_norm (s - 2)
    linarith [(abs_le.mp (h1.trans hdist)).1]
  have hs12 : 1 / 2 < s.re := by linarith
  have hsnorm : ‖s‖ ≤ 27 / 8 := by
    calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = dist s 2 + 2 := by rw [Complex.dist_eq]; simp
      _ ≤ 11 / 8 + 2 := by linarith
      _ = 27 / 8 := by norm_num
  rw [LFunction_eq_partialSumLSeries hχ hs12, partialSumLSeries]
  have hsumm : Summable (fun n : ℕ => ((q : ℝ) * (27 / 8)) * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ))) := by
    have hsr : Summable (fun n : ℕ => (n : ℝ) ^ (-(13 / 8 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr hsr).mul_left ((q : ℝ) * (27 / 8))
  have hle : ∀ n : ℕ, ‖(∑ m ∈ Finset.Icc 1 (n + 1), χ m) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      ((q : ℝ) * (27 / 8)) * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) := by
    intro n
    rw [norm_mul, mul_assoc]
    have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
      linarith
    calc ‖∑ m ∈ Finset.Icc 1 (n + 1), χ m‖ *
          ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
        ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul (norm_sum_character_le hχ (n + 1))
            (norm_natCast_cpow_neg_sub_le (by omega) (by linarith)) (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) * ((27 / 8) * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ))) := by gcongr
  calc ‖∑' n : ℕ, (∑ m ∈ Finset.Icc 1 (n + 1), χ m) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖(∑ m ∈ Finset.Icc 1 (n + 1), χ m) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm (hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
    _ ≤ ∑' n : ℕ, ((q : ℝ) * (27 / 8)) * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) :=
        Summable.tsum_le_tsum hle (hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hsumm
    _ = (q : ℝ) * (27 / 8) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ))) := by
        rw [tsum_mul_left]

/-! ## Section 3: Analytic Logarithm of `L(s, χ)`, Borel–Carathéodory, and Cauchy Derivative Bound -/

/-- Auxiliary bound: for `‖z‖ ≤ 1 / 2`, `‖Complex.log (1 - z) + z‖ ≤ 2 * ‖z‖ ^ 2`. -/
private lemma norm_log_one_sub_add_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z) + z‖ ≤ 2 * ‖z‖ ^ 2 := by
  let g : ℝ → ℂ := fun t => Complex.log (1 - (t : ℂ) * z) + (t : ℂ) * z
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (-((t : ℂ) * z ^ 2) / (1 - (t : ℂ) * z)) (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have htz_norm : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
    have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : |(1 - (t : ℂ) * z).re - 1| ≤ 1 / 2 := by
        have h1 : (1 - (t : ℂ) * z).re - 1 = -((t : ℂ) * z).re := by simp
        rw [h1, abs_neg]
        exact (Complex.abs_re_le_norm _).trans htz_norm
      linarith [(abs_le.mp hre).1]
    have h1 : HasDerivAt (fun x : ℝ => 1 - (x : ℂ) * z) (-z) t := by
      have hc : HasDerivAt (fun x : ℂ => 1 - x * z) (-z) (t : ℂ) := by
        refine ((hasDerivAt_id (t : ℂ)).mul_const z).const_sub 1 |>.congr_deriv ?_
        ring
      exact hc.comp_ofReal
    have hlog : HasDerivAt (fun x : ℝ => Complex.log (1 - (x : ℂ) * z))
        ((-z) / (1 - (t : ℂ) * z)) t := by
      have hc := (Complex.hasStrictDerivAt_log hslit).hasDerivAt.comp t h1
      refine hc.congr_deriv ?_
      have hne : 1 - (t : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero hslit
      field_simp [hne]
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
      have hc : HasDerivAt (fun x : ℂ => x * z) z (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const z
      exact hc.comp_ofReal
    have hsum := hlog.add hlin
    refine hsum.hasDerivWithinAt.congr_deriv ?_
    have hne : 1 - z * (t : ℂ) ≠ 0 := by
      rw [mul_comm]
      exact Complex.slitPlane_ne_zero hslit
    field_simp [hne]
    ring_nf
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖-((t : ℂ) * z ^ 2) / (1 - (t : ℂ) * z)‖ ≤ 2 * ‖z‖ ^ 2 := by
    intro t ht
    have htz_norm : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
    have hden : 1 / 2 ≤ ‖1 - (t : ℂ) * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
      rw [norm_one] at this
      linarith
    rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ^ 2 / ‖1 - (t : ℂ) * z‖
        ≤ 1 * ‖z‖ ^ 2 / (1 / 2) := by
          gcongr
          exact ht.2
      _ = 2 * ‖z‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [g] using hmvt

/-- For `‖z‖ ≤ 1 / 2`, `‖-Complex.log (1 - z)‖ ≤ ‖z‖ + 2 * ‖z‖ ^ 2`. -/
private lemma norm_neg_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z)‖ ≤ ‖z‖ + 2 * ‖z‖ ^ 2 := by
  rw [norm_neg]
  calc ‖Complex.log (1 - z)‖
      = ‖(Complex.log (1 - z) + z) - z‖ := by ring_nf
    _ ≤ ‖Complex.log (1 - z) + z‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ 2 * ‖z‖ ^ 2 + ‖z‖ := by linarith [norm_log_one_sub_add_le hz]
    _ = ‖z‖ + 2 * ‖z‖ ^ 2 := by ring

/-- Euler-product logarithm series on `1 < s.re`. -/
private def eulerLogL {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - χ p * (p : ℂ) ^ (-s))

/-- Bound on `‖eulerLogL χ s‖` for `1 + δ ≤ s.re` (`0 < δ`). -/
private lemma norm_eulerLogL_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hs : 1 + δ ≤ s.re) :
    ‖eulerLogL χ s‖ ≤
      (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ))) +
      2 * (∑' p : Nat.Primes, (p : ℝ) ^ (-2 : ℝ)) := by
  have hs1 : 1 < s.re := by linarith
  have hsum1 : Summable (fun p : Nat.Primes => (p : ℝ) ^ (-(1 + δ))) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hsum2 : Summable (fun p : Nat.Primes => 2 * (p : ℝ) ^ (-2 : ℝ)) :=
    (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 2
  have hterm : ∀ p : Nat.Primes,
      ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖ ≤
        (p : ℝ) ^ (-(1 + δ)) + 2 * (p : ℝ) ^ (-2 : ℝ) := by
    intro p
    have hp_two : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have hp_pos : (0 : ℝ) < (p : ℕ) := by positivity
    have hzn : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-s.re) := by
      rw [norm_mul]
      calc ‖χ p‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖
          ≤ 1 * ‖((p : ℕ) : ℂ) ^ (-s)‖ :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
        _ = ((p : ℕ) : ℝ) ^ (-s.re) := by
            rw [one_mul, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp
    have hzn_half : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      calc ‖χ p * (p : ℂ) ^ (-s)‖
          ≤ ((p : ℕ) : ℝ) ^ (-s.re) := hzn
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
            calc ((p : ℕ) : ℝ) ^ (-s.re)
                ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one, Real.rpow_neg_one]
                  exact inv_anti₀ (by norm_num) hp_two
        _ = 1 / 2 := by norm_num
    have hle1 : ((p : ℕ) : ℝ) ^ (-s.re) ≤ ((p : ℕ) : ℝ) ^ (-(1 + δ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hle2 : (((p : ℕ) : ℝ) ^ (-s.re)) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hp_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      norm_num
      linarith
    calc ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖
        ≤ ‖χ p * (p : ℂ) ^ (-s)‖ + 2 * ‖χ p * (p : ℂ) ^ (-s)‖ ^ 2 :=
          norm_neg_log_one_sub_le hzn_half
      _ ≤ ((p : ℕ) : ℝ) ^ (-s.re) + 2 * (((p : ℕ) : ℝ) ^ (-s.re)) ^ 2 := by gcongr
      _ ≤ ((p : ℕ) : ℝ) ^ (-(1 + δ)) + 2 * ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by gcongr
  have hsum_lhs : Summable (fun p : Nat.Primes => ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖) :=
    (hsum1.add hsum2).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  calc ‖eulerLogL χ s‖
      ≤ ∑' p : Nat.Primes, ‖-Complex.log (1 - χ p * (p : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsum_lhs
    _ ≤ ∑' p : Nat.Primes, ((p : ℝ) ^ (-(1 + δ)) + 2 * (p : ℝ) ^ (-2 : ℝ)) :=
        hsum_lhs.tsum_le_tsum hterm (hsum1.add hsum2)
    _ = (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ))) +
          2 * (∑' p : Nat.Primes, (p : ℝ) ^ (-2 : ℝ)) := by
        rw [hsum1.tsum_add hsum2, tsum_mul_left]

/-- Continuity of `eulerLogL χ` on `{s : ℂ | 1 < s.re}`. -/
private lemma continuousOn_eulerLogL {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ContinuousOn (eulerLogL χ) {s : ℂ | 1 < s.re} := by
  let U : Set ℂ := {s : ℂ | 1 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  let f : Nat.Primes → ℂ → ℂ := fun p s => -Complex.log (1 - χ p * (p : ℂ) ^ (-s))
  have hloc : SummableLocallyUniformlyOn f U := by
    refine summableLocallyUniformlyOn_of_of_forall_exists_nhds fun x hx => ?_
    have hx' : 1 < x.re := hx
    let δ : ℝ := (x.re - 1) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨closedBall x δ, nhdsWithin_le_nhds (closedBall_mem_nhds x hδ), ?_⟩
    let r : ℝ := 1 + δ
    have hr : 1 < r := by dsimp [r]; linarith
    let u : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-r) + 2 * (p : ℝ) ^ (-2 : ℝ)
    have hu : Summable u :=
      (Nat.Primes.summable_rpow.mpr (by linarith)).add
        ((Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left 2)
    have htu : TendstoUniformlyOn (fun (s : Finset Nat.Primes) (z : ℂ) => ∑ p ∈ s, f p z)
        (fun z => ∑' p, f p z) atTop (closedBall x δ) := by
      refine tendstoUniformlyOn_tsum hu fun p z hz => ?_
      have hdist : dist z x ≤ δ := mem_closedBall.mp hz
      have hz_re : r ≤ z.re := by
        have h1 : |z.re - x.re| ≤ dist z x := by
          rw [Complex.dist_eq]
          simpa using Complex.abs_re_le_norm (z - x)
        have h2 : x.re - δ ≤ z.re := by linarith [(abs_le.mp (h1.trans hdist)).1]
        dsimp [r, δ] at *; linarith
      have hp_two : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
      have hp_pos : (0 : ℝ) < (p : ℕ) := by positivity
      have hzn : ‖χ p * (p : ℂ) ^ (-z)‖ ≤ ((p : ℕ) : ℝ) ^ (-z.re) := by
        rw [norm_mul]
        calc ‖χ p‖ * ‖((p : ℕ) : ℂ) ^ (-z)‖
            ≤ 1 * ‖((p : ℕ) : ℂ) ^ (-z)‖ :=
              mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
          _ = ((p : ℕ) : ℝ) ^ (-z.re) := by
              rw [one_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
              simp
      have hzn_half : ‖χ p * (p : ℂ) ^ (-z)‖ ≤ 1 / 2 := by
        calc ‖χ p * (p : ℂ) ^ (-z)‖ ≤ ((p : ℕ) : ℝ) ^ (-z.re) := hzn
          _ ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ (by norm_num) hp_two
          _ = 1 / 2 := by norm_num
      have hle1 : ((p : ℕ) : ℝ) ^ (-z.re) ≤ ((p : ℕ) : ℝ) ^ (-r) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hle2 : (((p : ℕ) : ℝ) ^ (-z.re)) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast (((p : ℕ) : ℝ) ^ (-z.re)) 2, ← Real.rpow_mul hp_pos.le]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        norm_num
        linarith
      calc ‖f p z‖
          ≤ ‖χ p * (p : ℂ) ^ (-z)‖ + 2 * ‖χ p * (p : ℂ) ^ (-z)‖ ^ 2 :=
            norm_neg_log_one_sub_le hzn_half
        _ ≤ ((p : ℕ) : ℝ) ^ (-z.re) + 2 * (((p : ℕ) : ℝ) ^ (-z.re)) ^ 2 := by gcongr
        _ ≤ u p := by dsimp [u]; gcongr
    exact (hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr htu).summableUniformlyOn
  refine hloc.hasSumLocallyUniformlyOn.continuousOn ?_
  refine Filter.Frequently.of_forall fun s => ?_
  refine s.induction_on (by simpa using continuousOn_const) fun p t hp ih => ?_
  simp only [Finset.sum_insert hp]
  refine ContinuousOn.add ?_ ih
  refine ContinuousOn.neg ?_
  refine ContinuousOn.clog ?_ fun z hz => ?_
  · refine continuousOn_const.sub (continuousOn_const.mul ?_)
    exact (continuousOn_const.cpow continuousOn_id.neg (fun z _ =>
      Or.inl (by exact_mod_cast p.prop.pos)))
  · rw [Complex.mem_slitPlane_iff]
    left
    have hz' : 1 < z.re := hz
    have hp_two : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have hp_pos : (0 : ℝ) < (p : ℕ) := by positivity
    have hzn : ‖χ p * (p : ℂ) ^ (-z)‖ ≤ 1 / 2 := by
      rw [norm_mul]
      calc ‖χ p‖ * ‖((p : ℕ) : ℂ) ^ (-z)‖
          ≤ 1 * ((p : ℕ) : ℝ) ^ (-z.re) := by
            refine mul_le_mul (χ.norm_le_one _) ?_ (norm_nonneg _) zero_le_one
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
            rw [one_mul]
            calc ((p : ℕ) : ℝ) ^ (-z.re) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ (by norm_num) hp_two
        _ = 1 / 2 := by norm_num
    have hre : |(1 - χ p * (p : ℂ) ^ (-z)).re - 1| ≤ 1 / 2 := by
      have h1 : (1 - χ p * (p : ℂ) ^ (-z)).re - 1 = -(χ p * (p : ℂ) ^ (-z)).re := by simp
      rw [h1, abs_neg]
      exact (Complex.abs_re_le_norm _).trans hzn
    linarith [(abs_le.mp hre).1]

/-- Under `GRH`, for any nontrivial `χ`, there exists a holomorphic branch `logL : ℂ → ℂ`
of `log L(s, χ)` on `ball (2 : ℂ) (3 / 2)` agreeing with `eulerLogL χ` on `{s | 1 < s.re}`. -/
private lemma exists_logL_on_ball (hGRH : GRH) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ logL : ℂ → ℂ,
      DifferentiableOn ℂ logL (ball (2 : ℂ) (3 / 2)) ∧
      (∀ s ∈ ball (2 : ℂ) (3 / 2), Complex.exp (logL s) = DirichletCharacter.LFunction χ s) ∧
      (∀ s ∈ ball (2 : ℂ) (3 / 2),
        HasDerivAt logL (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) s) ∧
      (∀ s ∈ ball (2 : ℂ) (3 / 2), 1 < s.re → logL s = eulerLogL χ s) := by
  let B := ball (2 : ℂ) (3 / 2)
  have hB_re : ∀ s ∈ B, 1 / 2 < s.re := by
    intro s hs
    have hdist : dist s 2 < 3 / 2 := mem_ball.mp hs
    have h1 : |s.re - 2| ≤ dist s 2 := by
      rw [Complex.dist_eq]
      simpa using Complex.abs_re_le_norm (s - 2)
    linarith [(abs_lt.mp (h1.trans_lt hdist)).1]
  have hL_ne : ∀ s ∈ B, DirichletCharacter.LFunction χ s ≠ 0 :=
    fun s hs => LFunction_ne_zero_of_half_lt_re hGRH χ (Or.inl hχ) (hB_re s hs)
  have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  let g : ℂ → ℂ := fun s => deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
  have hg_diff : DifferentiableOn ℂ g B := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    have hderiv_diff : DifferentiableAt ℂ (deriv (DirichletCharacter.LFunction χ)) s :=
      ((analyticOnNhd_univ_iff_differentiable.mpr hL_diff).deriv s (Set.mem_univ s)).differentiableAt
    exact hderiv_diff.div (hL_diff s) (hL_ne s hs)
  obtain ⟨F, hF⟩ := hg_diff.isExactOn_ball
  let logL : ℂ → ℂ := fun s => F s - F 2 + eulerLogL χ 2
  have hlogL_deriv : ∀ s ∈ B, HasDerivAt logL (g s) s := by
    intro s hs
    simpa [logL] using ((hF s hs).sub_const (F 2)).add_const (eulerLogL χ 2)
  have hlogL_diff : DifferentiableOn ℂ logL B :=
    fun s hs => (hlogL_deriv s hs).differentiableAt.differentiableWithinAt
  have h2_mem : (2 : ℂ) ∈ B := mem_ball_self (by norm_num)
  have h2_exp : Complex.exp (logL 2) = DirichletCharacter.LFunction χ 2 := by
    simp only [logL, sub_self, zero_add, eulerLogL]
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    exact DirichletCharacter.LSeries_eulerProduct_exp_log χ (by norm_num)
  have h_exp : ∀ s ∈ B, Complex.exp (logL s) = DirichletCharacter.LFunction χ s := by
    let Q : ℂ → ℂ := fun s => Complex.exp (-logL s) * DirichletCharacter.LFunction χ s
    have hQ_deriv : ∀ s ∈ B, HasDerivAt Q 0 s := by
      intro s hs
      have h1 : HasDerivAt (fun x => Complex.exp (-logL x))
          ((-g s) * Complex.exp (-logL s)) s := by
        simpa [mul_comm] using (hlogL_deriv s hs).neg.cexp
      have h2 := h1.mul (hL_diff s).hasDerivAt
      refine h2.congr_deriv ?_
      have hne := hL_ne s hs
      dsimp [g]
      field_simp [hne]
      ring
    have hQ_const : ∀ s ∈ B, Q s = Q 2 := fun s hs =>
      (convex_ball (2 : ℂ) (3 / 2)).is_const_of_fderivWithin_eq_zero
        (fun x hx => (hQ_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hx)
            (hQ_deriv x hx).differentiableAt]
          ext
          simp [(hQ_deriv x hx).hasFDerivAt.fderiv])
        hs h2_mem
    intro s hs
    have hQs := hQ_const s hs
    have hQ2 : Q 2 = 1 := by
      dsimp [Q]
      rw [Complex.exp_neg, h2_exp, inv_mul_cancel₀ (hL_ne 2 h2_mem)]
    rw [hQ2] at hQs
    dsimp [Q] at hQs
    rw [Complex.exp_neg] at hQs
    calc Complex.exp (logL s)
        = Complex.exp (logL s) * ( (Complex.exp (logL s))⁻¹ * DirichletCharacter.LFunction χ s) := by
          rw [hQs, mul_one]
      _ = DirichletCharacter.LFunction χ s := by
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
  have h_eq_euler : ∀ s ∈ B, 1 < s.re → logL s = eulerLogL χ s := by
    let U₁ : Set ℂ := B ∩ {s : ℂ | 1 < s.re}
    have hU₁_conn : IsPreconnected U₁ :=
      ((convex_ball (2 : ℂ) (3 / 2)).inter (convex_halfSpace_re_gt 1)).isPreconnected
    have hdiff_cont : ContinuousOn (fun s => (logL s - eulerLogL χ s) / (2 * Real.pi * Complex.I)) U₁ := by
      refine ContinuousOn.div_const ?_ _
      exact (hlogL_diff.continuousOn.mono Set.inter_subset_left).sub
        ((continuousOn_eulerLogL χ).mono Set.inter_subset_right)
    have hint : ∀ s ∈ U₁, ∃ k : ℤ,
        (logL s - eulerLogL χ s) / (2 * Real.pi * Complex.I) = (k : ℂ) := by
      intro s hs
      have h1 : Complex.exp (logL s) = Complex.exp (eulerLogL χ s) := by
        rw [h_exp s hs.1, DirichletCharacter.LFunction_eq_LSeries χ hs.2]
        exact (DirichletCharacter.LSeries_eulerProduct_exp_log χ hs.2).symm
      rw [Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hk]
      field_simp [hpi]
      ring
    have hconst : ∀ s ∈ U₁,
        (logL s - eulerLogL χ s) / (2 * Real.pi * Complex.I) =
        (logL 2 - eulerLogL χ 2) / (2 * Real.pi * Complex.I) := by
      intro s hs
      let Fdiff := fun z => (logL z - eulerLogL χ z) / (2 * Real.pi * Complex.I)
      have hconn_img : IsPreconnected (Fdiff '' U₁) := hU₁_conn.image _ hdiff_cont
      have h2U : (2 : ℂ) ∈ U₁ := ⟨h2_mem, by simp⟩
      have h20 : Fdiff 2 = 0 := by simp [Fdiff, logL]
      have hcover : Fdiff '' U₁ ⊆ ball (0 : ℂ) (1 / 2) ∪ {w : ℂ | 1 / 2 < ‖w‖} := by
        rintro y ⟨z, hz, rfl⟩
        obtain ⟨k, hk⟩ := hint z hz
        dsimp only [Fdiff]
        rw [hk]
        rcases eq_or_ne k 0 with rfl | hk0
        · left; simp [mem_ball]
        · right
          change 1 / 2 < ‖(k : ℂ)‖
          rw [Complex.norm_intCast]
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
          linarith
      have hsub_ball : Fdiff '' U₁ ⊆ ball (0 : ℂ) (1 / 2) := by
        refine hconn_img.subset_left_of_subset_union isOpen_ball
          (isOpen_lt continuous_const continuous_norm) ?_ hcover ?_
        · rw [Set.disjoint_iff_inter_eq_empty]
          ext w
          simp only [Set.mem_inter_iff, mem_ball, dist_zero_right, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          change 1 / 2 < ‖w‖ at h2
          linarith
        · exact ⟨0, ⟨2, h2U, h20⟩, mem_ball_self (by norm_num)⟩
      obtain ⟨k, hk⟩ := hint s hs
      have hsk : Fdiff s ∈ ball (0 : ℂ) (1 / 2) := hsub_ball ⟨s, hs, rfl⟩
      dsimp only [Fdiff] at hsk
      rw [mem_ball, dist_zero_right, hk, Complex.norm_intCast] at hsk
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        linarith
      change (logL s - eulerLogL χ s) / (2 * Real.pi * Complex.I) = Fdiff 2
      rw [hk, hk0, Int.cast_zero, h20]
    intro s hs hs1
    have hc := hconst s ⟨hs, hs1⟩
    have h20 : logL 2 - eulerLogL χ 2 = 0 := by simp [logL]
    rw [h20, zero_div] at hc
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [div_eq_zero_iff] at hc
    exact sub_eq_zero.mp (hc.resolve_right hpi)
  exact ⟨logL, hlogL_diff, h_exp, hlogL_deriv, h_eq_euler⟩

/-- Cauchy's derivative bound on a smaller ball from a uniform bound on a larger ball. -/
private lemma norm_deriv_le_of_norm_le_on_closedBall {f : ℂ → ℂ} {c w : ℂ} {R r M : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hr : 0 < r) (hw : dist w c + r < R)
    (hM : ∀ z ∈ closedBall w r, ‖f z‖ ≤ M) :
    ‖deriv f w‖ ≤ M / r := by
  have hsub : closedBall w r ⊆ ball c R := by
    intro z hz
    rw [mem_ball]
    calc dist z c ≤ dist z w + dist w c := dist_triangle z w c
      _ ≤ r + dist w c := by gcongr; exact mem_closedBall.mp hz
      _ < R := by linarith
  have hdiff_cl : DiffContOnCl ℂ f (ball w r) :=
    (hf.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hint : CircleIntegrable f w r :=
    (hdiff_cl.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hw_not_sphere : w ∉ sphere w |r| := by
    simp [abs_of_pos hr, hr.ne]
  have hformula : (fun z => (2 * Real.pi * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ) =ᶠ[𝓝 w] f := by
    filter_upwards [ball_mem_nhds w hr] with z hz
    exact hdiff_cl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
  have hderiv_int : HasDerivAt (fun z => (2 * Real.pi * Complex.I)⁻¹ •
      ∮ ζ in C(w, r), (ζ - z)⁻¹ • f ζ)
      ((2 * Real.pi * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - w) ^ (-2 : ℤ) • f ζ) w :=
    HasDerivAt.const_smul ((2 * Real.pi * Complex.I)⁻¹)
      (Complex.hasDerivAt_circleIntegral_sub_inv_smul hint hw_not_sphere)
  have hderiv_f : HasDerivAt f
      ((2 * Real.pi * Complex.I)⁻¹ • ∮ ζ in C(w, r), (ζ - w) ^ (-2 : ℤ) • f ζ) w :=
    hderiv_int.congr_of_eventuallyEq hformula.symm
  rw [hderiv_f.deriv, smul_eq_mul, norm_mul, norm_inv]
  have h2pi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    simp
  have hcircle : ‖∮ ζ in C(w, r), (ζ - w) ^ (-2 : ℤ) • f ζ‖ ≤ 2 * Real.pi * r * (M / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun ζ hζ => ?_
    have hζ_mem : ζ ∈ closedBall w r := sphere_subset_closedBall hζ
    have hdist : ‖ζ - w‖ = r := by simpa [mem_sphere_iff_norm] using hζ
    rw [smul_eq_mul, norm_mul, norm_zpow, hdist]
    have hr2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by norm_num
    rw [hr2, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM ζ hζ_mem) (by positivity)
  rw [h2pi]
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(w, r), (ζ - w) ^ (-2 : ℤ) • f ζ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / r ^ 2)) := by
        gcongr
    _ = M / r := by
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        field_simp [hpi, hr.ne']

/-! ## Section 4: Hadamard's Three-Circles Theorem on Concentric Discs -/

/-- **Hadamard's Three-Circles Theorem** for a function holomorphic on `ball c R`. -/
private lemma hadamard_three_circles {g : ℂ → ℂ} {c : ℂ} {R r₁ r₂ r₃ M₁ M₃ : ℝ}
    (hg : DifferentiableOn ℂ g (ball c R))
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂₃ : r₂ ≤ r₃) (hr₃R : r₃ < R)
    (hM₁ : 0 < M₁) (hM₃ : 0 < M₃)
    (hb₁ : ∀ z ∈ sphere c r₁, ‖g z‖ ≤ M₁)
    (hb₃ : ∀ z ∈ sphere c r₃, ‖g z‖ ≤ M₃)
    {w : ℂ} (hw : w ∈ sphere c r₂) :
    ‖g w‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  rcases eq_or_lt_of_le hr₁₂ with rfl | hr₁₂_lt
  · rw [div_self hr₁.ne', Real.log_one, zero_div, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
    exact hb₁ w hw
  rcases eq_or_lt_of_le hr₂₃ with rfl | hr₂₃_lt
  · have hlog_ne : Real.log (r₂ / r₁) ≠ 0 :=
      (Real.log_pos ((one_lt_div hr₁).mpr hr₁₂_lt)).ne'
    rw [div_self hlog_ne, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
    exact hb₃ w hw
  have hr₁₃_lt : r₁ < r₃ := hr₁₂_lt.trans hr₂₃_lt
  rcases eq_or_ne (g w) 0 with hgw0 | hgw_ne
  · rw [hgw0, norm_zero]
    positivity
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂_lt
  have hr₃ : 0 < r₃ := hr₂.trans hr₂₃_lt
  have hlog31 : 0 < Real.log (r₃ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₃_lt)
  let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  let A : ℝ := -(Real.log (M₃ / M₁) / Real.log (r₃ / r₁))
  let S : Set ℂ := {z : ℂ | r₁ < dist z c ∧ dist z c < r₃}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_subset_ball c]
    exact ⟨r₃, fun z hz => hz.2⟩
  have hS_sub : closure S ⊆ {z : ℂ | r₁ ≤ dist z c ∧ dist z c ≤ r₃} := by
    refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_
    exact (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hS_ball : closure S ⊆ ball c R := fun z hz =>
    lt_of_le_of_lt (hS_sub hz).2 hr₃R
  have hS_front : frontier S ⊆ sphere c r₁ ∪ sphere c r₃ := by
    intro z hz
    have hcl := hS_sub hz.1
    have hnot : ¬ (r₁ < dist z c ∧ dist z c < r₃) := by
      rw [frontier] at hz
      simp only [Set.mem_sdiff, hS_open.interior_eq] at hz
      exact hz.2
    rcases eq_or_lt_of_le hcl.1 with h1 | h1
    · exact Or.inl (mem_sphere.mpr h1.symm)
    · have h3 : dist z c = r₃ := by
        by_contra hne
        exact hnot ⟨h1, lt_of_le_of_ne hcl.2 hne⟩
      exact Or.inr (mem_sphere.mpr h3)
  have hw_mem : w ∈ S := by
    have hdw : dist w c = r₂ := mem_sphere.mp hw
    exact ⟨hdw ▸ hr₁₂_lt, hdw ▸ hr₂₃_lt⟩
  have hmain : ∀ k : ℕ, 1 ≤ k →
      Real.log ‖g w‖ ≤ (1 - θ) * Real.log M₁ + θ * Real.log M₃ +
        (|Real.log r₁| + |Real.log r₂| + |Real.log r₃|) / k := by
    intro k hk
    let m : ℤ := ⌊(k : ℝ) * A⌋
    let F : ℂ → ℂ := fun z => g z ^ k * (z - c) ^ m
    have hF_diff : DifferentiableOn ℂ F S := by
      intro z hz
      refine (((hg z (hS_ball (subset_closure hz))).mono (subset_closure.trans hS_ball)).pow k).mul ?_
      refine (DifferentiableAt.zpow (differentiableAt_id.sub_const c) ?_).differentiableWithinAt
      left
      exact sub_ne_zero.mpr (dist_pos.mp (hr₁.trans hz.1))
    have hF_cont : ContinuousOn F (closure S) := by
      refine (hg.continuousOn.mono hS_ball).pow k |>.mul ?_
      refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m fun z hz => ?_
      left
      exact sub_ne_zero.mpr (dist_pos.mp (hr₁.trans_le (hS_sub hz).1))
    let B₁ : ℝ := M₁ ^ k * r₁ ^ m
    let B₃ : ℝ := M₃ ^ k * r₃ ^ m
    have hB_front : ∀ z ∈ frontier S, ‖F z‖ ≤ max B₁ B₃ := by
      intro z hz
      rcases hS_front hz with hz₁ | hz₃
      · refine le_trans ?_ (le_max_left B₁ B₃)
        have hdz : ‖z - c‖ = r₁ := by simpa [mem_sphere_iff_norm] using hz₁
        rw [norm_mul, norm_pow, norm_zpow, hdz]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb₁ z hz₁) k)
          (by positivity)
      · refine le_trans ?_ (le_max_right B₁ B₃)
        have hdz : ‖z - c‖ = r₃ := by simpa [mem_sphere_iff_norm] using hz₃
        rw [norm_mul, norm_pow, norm_zpow, hdz]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb₃ z hz₃) k)
          (by positivity)
    have hFw : ‖F w‖ ≤ max B₁ B₃ :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hS_bdd ⟨hF_diff, hF_cont⟩ hB_front (subset_closure hw_mem)
    have hdw : ‖w - c‖ = r₂ := by simpa [mem_sphere_iff_norm] using hw
    have hFw_eq : ‖F w‖ = ‖g w‖ ^ k * r₂ ^ m := by
      rw [norm_mul, norm_pow, norm_zpow, hdw]
    rw [hFw_eq] at hFw
    have hlog_w : Real.log (‖g w‖ ^ k * r₂ ^ m) ≤ Real.log (max B₁ B₃) :=
      Real.log_le_log (mul_pos (pow_pos (norm_pos_iff.mpr hgw_ne) k) (zpow_pos hr₂ m)) hFw
    rw [Real.log_mul (pow_pos (norm_pos_iff.mpr hgw_ne) k).ne' (zpow_pos hr₂ m).ne',
      Real.log_pow, Real.log_zpow] at hlog_w
    have hm_le : (m : ℝ) / k ≤ A := by
      rw [div_le_iff₀ (by exact_mod_cast hk), mul_comm A]
      exact Int.floor_le ((k : ℝ) * A)
    have hm_ge : A - 1 / (k : ℝ) < (m : ℝ) / k := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hk0, mul_comm A]
      exact Int.lt_floor_add_one ((k : ℝ) * A)
    have hA_eq : Real.log M₁ + A * Real.log r₁ = Real.log M₃ + A * Real.log r₃ := by
      have hsub : Real.log r₃ - Real.log r₁ = Real.log (r₃ / r₁) :=
        (Real.log_div hr₃.ne' hr₁.ne').symm
      have hM_sub : Real.log M₃ - Real.log M₁ = Real.log (M₃ / M₁) :=
        (Real.log_div hM₃.ne' hM₁.ne').symm
      dsimp [A]
      rw [← hM_sub, ← hsub]
      have hne : Real.log r₃ - Real.log r₁ ≠ 0 := by
        rw [hsub]; exact hlog31.ne'
      field_simp [hne]
      ring
    have hB_log : Real.log (max B₁ B₃) / k ≤
        Real.log M₁ + A * Real.log r₁ + (|Real.log r₁| + |Real.log r₃|) / k := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      rcases le_total B₁ B₃ with h13 | h31
      · rw [max_eq_right h13, Real.log_mul (pow_pos hM₃ k).ne' (zpow_pos hr₃ m).ne',
          Real.log_pow, Real.log_zpow, add_div, mul_div_cancel_left₀ _ hk0.ne',
          ← div_mul_eq_mul_div]
        have hdiff : ((m : ℝ) / k - A) * Real.log r₃ ≤ |Real.log r₃| / k := by
          calc ((m : ℝ) / k - A) * Real.log r₃
              ≤ |(m : ℝ) / k - A| * |Real.log r₃| := le_abs_self _ |>.trans (by rw [abs_mul])
            _ ≤ (1 / (k : ℝ)) * |Real.log r₃| := by
                gcongr
                rw [abs_le]
                constructor <;> linarith
            _ = |Real.log r₃| / k := by ring
        rw [sub_mul] at hdiff
        rw [add_div]
        linarith [hA_eq, div_nonneg (abs_nonneg (Real.log r₁)) hk0.le, hdiff]
      · rw [max_eq_left h31, Real.log_mul (pow_pos hM₁ k).ne' (zpow_pos hr₁ m).ne',
          Real.log_pow, Real.log_zpow, add_div, mul_div_cancel_left₀ _ hk0.ne',
          ← div_mul_eq_mul_div]
        have hdiff : ((m : ℝ) / k - A) * Real.log r₁ ≤ |Real.log r₁| / k := by
          calc ((m : ℝ) / k - A) * Real.log r₁
              ≤ |(m : ℝ) / k - A| * |Real.log r₁| := le_abs_self _ |>.trans (by rw [abs_mul])
            _ ≤ (1 / (k : ℝ)) * |Real.log r₁| := by
                gcongr
                rw [abs_le]
                constructor <;> linarith
            _ = |Real.log r₁| / k := by ring
        rw [sub_mul] at hdiff
        rw [add_div]
        linarith [div_nonneg (abs_nonneg (Real.log r₃)) hk0.le, hdiff]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hdiv : Real.log ‖g w‖ + ((m : ℝ) / k) * Real.log r₂ ≤ Real.log (max B₁ B₃) / k := by
      have := div_le_div_of_nonneg_right hlog_w hk0.le
      rwa [add_div, mul_div_cancel_left₀ _ hk0.ne', ← div_mul_eq_mul_div] at this
    have hdiff2 : A * Real.log r₂ - ((m : ℝ) / k) * Real.log r₂ ≤ |Real.log r₂| / k := by
      rw [← sub_mul]
      calc (A - (m : ℝ) / k) * Real.log r₂
          ≤ |A - (m : ℝ) / k| * |Real.log r₂| := le_abs_self _ |>.trans (by rw [abs_mul])
        _ ≤ (1 / (k : ℝ)) * |Real.log r₂| := by
            gcongr
            rw [abs_le]
            constructor <;> linarith
        _ = |Real.log r₂| / k := by ring
    have hcomb : Real.log M₁ + A * Real.log r₁ - A * Real.log r₂ =
        (1 - θ) * Real.log M₁ + θ * Real.log M₃ := by
      have hsub21 : Real.log r₂ - Real.log r₁ = Real.log (r₂ / r₁) :=
        (Real.log_div hr₂.ne' hr₁.ne').symm
      have hsub31 : Real.log r₃ - Real.log r₁ = Real.log (r₃ / r₁) :=
        (Real.log_div hr₃.ne' hr₁.ne').symm
      have hM_sub : Real.log M₃ - Real.log M₁ = Real.log (M₃ / M₁) :=
        (Real.log_div hM₃.ne' hM₁.ne').symm
      dsimp [A, θ]
      rw [← hsub21, ← hM_sub]
      have hne : Real.log (r₃ / r₁) ≠ 0 := hlog31.ne'
      field_simp [hne]
      ring
    rw [add_div] at hB_log
    rw [add_div, add_div]
    linarith [hcomb, hdiv, hB_log, hdiff2]
  have hlog_bound : Real.log ‖g w‖ ≤ (1 - θ) * Real.log M₁ + θ * Real.log M₃ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let C := |Real.log r₁| + |Real.log r₂| + |Real.log r₃|
    obtain ⟨k, hk⟩ := exists_nat_gt (C / ε)
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      have hC0 : 0 ≤ C := by positivity
      linarith [div_nonneg hC0 hε.le]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hC_lt : C / k < ε := by
      rw [div_lt_iff₀ hk_pos]
      rw [div_lt_iff₀ hε] at hk
      linarith
    exact (hmain k hk1).trans (by linarith)
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (norm_pos_iff.mpr hgw_ne), Real.exp_add,
    mul_comm (1 - θ) (Real.log M₁), mul_comm θ (Real.log M₃),
    Real.exp_mul, Real.exp_mul, Real.exp_log hM₁, Real.exp_log hM₃] at hexp
  simpa [Real.rpow_def_of_pos hM₁, Real.rpow_def_of_pos hM₃] using hexp

/-! ## Section 5: Mertens' Prime Bound and Estimates on `Re(s) > 1` -/

/-- Dyadic grouping bound: `∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ 2 / (δ * Real.log 2)`
for `0 < δ ≤ 1`. -/
private lemma tsum_nat_rpow_neg_one_add_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ 2 / (δ * Real.log 2) := by
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) := by
    have hsr : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff 1).mpr hsr
  have h2δ_lt : (2 : ℝ) ^ (-δ) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hδ)
  have hblock : ∀ k : ℕ,
      ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
        ((2 : ℝ) ^ (-δ)) ^ k := by
    intro k
    have hk_le : 2 ^ k - 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) k.le_succ
      omega
    have hterm_le : ∀ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1),
        ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ ((2 ^ k : ℕ) : ℝ) ^ (-(1 + δ)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have h2k_pos : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
      have hle : 2 ^ k ≤ n + 1 := by omega
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by linarith))
    have hcard : (Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
      rw [Nat.card_Ico]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    calc ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))
        ≤ ∑ _n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ((2 ^ k : ℕ) : ℝ) ^ (-(1 + δ)) :=
          Finset.sum_le_sum hterm_le
      _ = (2 ^ k : ℝ) * ((2 ^ k : ℝ) ^ (-(1 + δ))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = ((2 : ℝ) ^ k) ^ (-δ) := by
          nth_rw 1 [← Real.rpow_one ((2 : ℝ) ^ k)]
          rw [← Real.rpow_add (by positivity)]
          congr 1
          ring
      _ = ((2 : ℝ) ^ (-δ)) ^ k := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul (by norm_num), mul_comm]
  have hpart : ∀ K : ℕ,
      ∑ n ∈ Finset.range (2 ^ K - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
        (1 - (2 : ℝ) ^ (-δ))⁻¹ := by
    intro K
    have hsplit : ∑ n ∈ Finset.range (2 ^ K - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) =
        ∑ k ∈ Finset.range K,
          ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.sum_Ico_consecutive]
        · exact Nat.zero_le _
        · have : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) K.le_succ
          omega
    rw [hsplit]
    calc ∑ k ∈ Finset.range K,
          ∑ n ∈ Finset.Ico (2 ^ k - 1) (2 ^ (k + 1) - 1), ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))
        ≤ ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (-δ)) ^ k :=
          Finset.sum_le_sum fun k _ => hblock k
      _ ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-δ)) ^ k :=
          (summable_geometric_of_lt_one (by positivity) h2δ_lt).sum_le_tsum _
            (fun k _ => by positivity)
      _ = (1 - (2 : ℝ) ^ (-δ))⁻¹ := tsum_geometric_of_lt_one (by positivity) h2δ_lt
  have htsum_le : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤ (1 - (2 : ℝ) ^ (-δ))⁻¹ := by
    refine le_of_tendsto hsumm.hasSum.tendsto_sum_nat ?_
    have hmono : Monotone (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
      fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _ => by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨1, fun N _ => ?_⟩
    have hN : N ≤ 2 ^ N - 1 := by
      have h1 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
      omega
    exact (hmono hN).trans (hpart N)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1_sub : δ * Real.log 2 / 2 ≤ 1 - (2 : ℝ) ^ (-δ) := by
    have hexp : 1 + δ * Real.log 2 ≤ (2 : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) δ]
      linarith [Real.add_one_le_exp (δ * Real.log 2)]
    have h2δ_le : (2 : ℝ) ^ (-δ) ≤ (1 + δ * Real.log 2)⁻¹ := by
      rw [Real.rpow_neg zero_le_two]
      exact inv_anti₀ (by positivity) hexp
    have h2 : δ * Real.log 2 ≤ 1 := by nlinarith [Real.log_two_lt_d9]
    have h3 : (1 + δ * Real.log 2)⁻¹ ≤ 1 - δ * Real.log 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hnonneg : 0 ≤ δ * Real.log 2 * (1 - δ * Real.log 2) :=
        mul_nonneg (mul_nonneg hδ.le hlog2.le) (sub_nonneg.mpr h2)
      nlinarith
    linarith
  have hinv : (1 - (2 : ℝ) ^ (-δ))⁻¹ ≤ 2 / (δ * Real.log 2) := by
    rw [show 2 / (δ * Real.log 2) = (δ * Real.log 2 / 2)⁻¹ by ring]
    exact inv_anti₀ (by positivity) h1_sub
  exact htsum_le.trans hinv

/-- Elementary Mertens first upper bound: `∑ p ∈ primesBelow (n + 1), Real.log p / p ≤ Real.log n + (Real.log 4 + 4)` for `1 ≤ n`. -/
private lemma sum_primes_log_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤ Real.log n + (Real.log 4 + 4) := by
  have hlog_fac : ∑ m ∈ Finset.Icc 1 n, Real.log m =
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k * ((n / k : ℕ) : ℝ) := by
    have h1 : ∀ m ∈ Finset.Icc 1 n,
        Real.log m = ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt k := by
      intro m hm
      rw [ArithmeticFunction.vonMangoldt_sum]
    rw [Finset.sum_congr rfl h1]
    have hswap : ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ Finset.Icc 1 n, ∑ _m ∈ (Finset.Icc 1 n).filter (fun m => k ∣ m),
          ArithmeticFunction.vonMangoldt k := by
      have hdiv_eq : ∀ m ∈ Finset.Icc 1 n,
          ∑ k ∈ m.divisors, ArithmeticFunction.vonMangoldt k =
          ∑ k ∈ Finset.Icc 1 n, if k ∣ m then ArithmeticFunction.vonMangoldt k else 0 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hkm, _⟩
          have hk0 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkm hm.1
          have hkn : k ≤ n := (Nat.le_of_dvd hm.1 hkm).trans hm.2
          exact ⟨⟨hk0, hkn⟩, hkm⟩
        · rintro ⟨_, hkm⟩
          exact ⟨hkm, by omega⟩
      rw [Finset.sum_congr rfl hdiv_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_filter]
    rw [hswap]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [Finset.mem_Icc] at hk
    have hk_ne : k ≠ 0 := by omega
    have hcard : ((Finset.Icc 1 n).filter (fun m => k ∣ m)).card = n / k := by
      have heq : (Finset.Icc 1 n).filter (fun m => k ∣ m) =
          (Finset.Icc 1 (n / k)).image (fun j => k * j) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm1, hmn⟩, j, rfl⟩
          refine ⟨j, ⟨?_, ?_⟩, rfl⟩
          · by_contra hj0
            have : j = 0 := by omega
            subst this; simp at hm1
          · exact Nat.le_div_iff_mul_le hk.1 |>.mpr (by linarith)
        · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
          refine ⟨⟨by nlinarith, ?_⟩, j, rfl⟩
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hk.1).mp hjn
      rw [heq, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ hk_ne h)]
      simp
    exact_mod_cast hcard
  have hfac_le : ∑ m ∈ Finset.Icc 1 n, Real.log m ≤ (n : ℝ) * Real.log n := by
    calc ∑ m ∈ Finset.Icc 1 n, Real.log m
        ≤ ∑ _m ∈ Finset.Icc 1 n, Real.log n := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          exact Real.log_le_log (by exact_mod_cast hm.1) (by exact_mod_cast hm.2)
      _ = (n : ℝ) * Real.log n := by simp
  have hfloor_ge : ∀ k ∈ Finset.Icc 1 n,
      (n : ℝ) / k - 1 ≤ ((n / k : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hdiv : (n : ℝ) < ((n / k + 1 : ℕ) : ℝ) * k := by
      have : n < (n / k + 1) * k := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add hk.1
      exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hdiv
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
    linarith
  have hlower : (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k / k -
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k * ((n / k : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    have hf := hfloor_ge k hk
    nlinarith [show (n : ℝ) * (ArithmeticFunction.vonMangoldt k / k) - ArithmeticFunction.vonMangoldt k =
      ArithmeticFunction.vonMangoldt k * ((n : ℝ) / k - 1) by ring]
  have hpsi : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤ (Real.log 4 + 4) * n := by
    have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
      intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    have hle1 : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hpsi' : ∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k = Chebyshev.psi n := by
      have hIco : Finset.Ico 0 (n + 1) = Finset.Icc 0 n := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [Chebyshev.psi_eq_sum_Icc (n : ℝ), Nat.floor_natCast, Finset.range_eq_Ico, hIco]
    rw [hpsi'] at hle1
    exact hle1.trans (Chebyshev.psi_le_const_mul_self (by positivity))
  have hprimes_le : ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p ≤
      ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k / k := by
    have hsub : Nat.primesBelow (n + 1) ⊆ Finset.Icc 1 n := by
      intro p hp
      rw [Nat.mem_primesBelow] at hp
      rw [Finset.mem_Icc]
      exact ⟨hp.2.pos, by omega⟩
    calc ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p
        = ∑ p ∈ Nat.primesBelow (n + 1), ArithmeticFunction.vonMangoldt p / p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Nat.mem_primesBelow] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfinal : (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k / k ≤
      (n : ℝ) * (Real.log n + (Real.log 4 + 4)) := by
    linarith [hlog_fac, hfac_le, hlower, hpsi]
  exact hprimes_le.trans (le_of_mul_le_mul_left hfinal hn_pos)

/-- Summation by parts on `Finset.Ico 3 (N + 1)`. -/
private lemma sum_by_parts_Ico (M f : ℕ → ℝ) {N : ℕ} (hN : 3 ≤ N) :
    ∑ n ∈ Finset.Ico 3 (N + 1), (M n - M (n - 1)) * f n =
      M N * f N - M 2 * f 3 + ∑ n ∈ Finset.Ico 3 N, M n * (f n - f (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hk]
    simp only [Nat.add_sub_cancel]
    ring

/-- Telescoping rearrangement for `(Real.log n + C₀) * (f n - f (n + 1))`. -/
private lemma telescope_log_mul_add (C₀ : ℝ) (f : ℕ → ℝ) {N : ℕ} (hN : 3 ≤ N) :
    (Real.log N + C₀) * f N +
        ∑ n ∈ Finset.Ico 3 N, (Real.log n + C₀) * (f n - f (n + 1)) =
      (Real.log 3 + C₀) * f 3 +
        ∑ n ∈ Finset.Ico 3 N, (Real.log (n + 1) - Real.log n) * f (n + 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk]
    have hstep : (Real.log ((k + 1 : ℕ) : ℝ) + C₀) * f (k + 1) +
        ((Real.log k + C₀) * (f k - f (k + 1)) +
          ∑ n ∈ Finset.Ico 3 k, (Real.log n + C₀) * (f n - f (n + 1))) =
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) * f (k + 1) +
        ((Real.log k + C₀) * f k +
          ∑ n ∈ Finset.Ico 3 k, (Real.log n + C₀) * (f n - f (n + 1))) := by
      ring
    push_cast at hstep ⊢
    linarith [ih, hstep]

/-- Telescoping sum of `log (log n) - log (log (n - 1))` on `Ico 3 K`. -/
private lemma telescope_loglog {K : ℕ} (hK : 3 ≤ K) :
    ∑ n ∈ Finset.Ico 3 K, (Real.log (Real.log n) - Real.log (Real.log (n - 1))) =
      Real.log (Real.log ((K - 1 : ℕ) : ℝ)) - Real.log (Real.log 2) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, Nat.add_sub_cancel]
    have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]
    ring

/-- Mertens' Dirichlet-series prime bound with exact leading coefficient `1`:
for `0 < δ ≤ 1`, `∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ)) ≤ Real.log (1 / δ) + C_M`. -/
private lemma tsum_primes_rpow_neg_one_add_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + δ)) ≤
      Real.log (1 / δ) +
        (1 / 2 + (Real.log 3 + (Real.log 4 + 4)) / Real.log 3 + Real.log 2 -
          Real.log (Real.log 2) + 2 / Real.log 2) := by
  let C₀ := Real.log 4 + 4
  let M : ℕ → ℝ := fun n => ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p
  let f : ℕ → ℝ := fun n => if n ≤ 2 then 0 else ((n : ℝ) ^ δ * Real.log n)⁻¹
  have hf_pos : ∀ n : ℕ, 3 ≤ n → 0 < f n := by
    intro n hn
    simp only [f, show ¬ (n ≤ 2) by omega, ↓reduceIte, inv_pos]
    exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  have hf_anti : ∀ n : ℕ, 3 ≤ n → f (n + 1) ≤ f n := by
    intro n hn
    simp only [f, show ¬ (n ≤ 2) by omega, show ¬ (n + 1 ≤ 2) by omega, ↓reduceIte]
    refine inv_anti₀ (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))) ?_
    refine mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) hδ.le)
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast Nat.le_succ n))
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  have hM_le : ∀ n : ℕ, 1 ≤ n → M n ≤ Real.log n + C₀ := fun n hn => sum_primes_log_div_le hn
  have hpart : ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ Nat.primesBelow (N + 1), (p : ℝ) ^ (-(1 + δ)) ≤
        1 / 2 + (Real.log 3 + C₀) / Real.log 3 +
          ∑ n ∈ Finset.Ico 3 N, (Real.log (n + 1) - Real.log n) * f (n + 1) := by
    intro N hN
    have hsplit_p : Nat.primesBelow (N + 1) =
        insert 2 ((Nat.primesBelow (N + 1)).filter (fun p => 3 ≤ p)) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · rintro ⟨hpN, hp⟩
        rcases eq_or_lt_of_le hp.two_le with rfl | hp2
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hpN, hp⟩, hp2⟩
      · rintro (rfl | ⟨⟨hpN, hp⟩, _⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨hpN, hp⟩
    have h2_not : 2 ∉ (Nat.primesBelow (N + 1)).filter (fun p => 3 ≤ p) := by simp
    rw [hsplit_p, Finset.sum_insert h2_not]
    have h2_le' : (2 : ℝ) ^ (-(1 + δ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg zero_le_two, show (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 : ℝ))⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    have hge3_eq : ∑ p ∈ (Nat.primesBelow (N + 1)).filter (fun p => 3 ≤ p), (p : ℝ) ^ (-(1 + δ)) =
        ∑ n ∈ Finset.Ico 3 (N + 1), (M n - M (n - 1)) * f n := by
      have hMn : ∀ n : ℕ, 3 ≤ n →
          M n - M (n - 1) = if n.Prime then Real.log n / n else 0 := by
        intro n hn
        dsimp [M]
        rw [show n - 1 + 1 = n by omega]
        by_cases hnp : n.Prime
        · have hsub : Nat.primesBelow (n + 1) = insert n (Nat.primesBelow n) := by
            ext p; simp only [Finset.mem_insert, Nat.mem_primesBelow]
            constructor
            · rintro ⟨hp1, hp2⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp1) with hlt | rfl
              · exact Or.inr ⟨hlt, hp2⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨hp1, hp2⟩)
              · exact ⟨Nat.lt_succ_self _, hnp⟩
              · exact ⟨Nat.lt_succ_of_lt hp1, hp2⟩
          have hn_not : n ∉ Nat.primesBelow n := by simp [Nat.mem_primesBelow]
          rw [hsub, Finset.sum_insert hn_not, add_sub_cancel_right]
          simp only [hnp, ↓reduceIte]
        · have heq : Nat.primesBelow (n + 1) = Nat.primesBelow n := by
            ext p; simp only [Nat.mem_primesBelow]
            constructor
            · rintro ⟨hp1, hp2⟩
              refine ⟨?_, hp2⟩
              by_contra hge
              have hpn : p = n := by omega
              subst hpn; exact hnp hp2
            · rintro ⟨hp1, hp2⟩; exact ⟨by omega, hp2⟩
          rw [heq, sub_self]
          simp only [hnp, ↓reduceIte]
      have hsum_eq : ∑ n ∈ Finset.Ico 3 (N + 1), (M n - M (n - 1)) * f n =
          ∑ n ∈ (Finset.Ico 3 (N + 1)).filter Nat.Prime, (n : ℝ) ^ (-(1 + δ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        rw [hMn n hn.1]
        split_ifs with hnp
        · simp only [f, show ¬ (n ≤ 2) by omega, ↓reduceIte]
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hlog_ne : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
          rw [Real.rpow_neg hn_pos.le, Real.rpow_add hn_pos, Real.rpow_one]
          field_simp [hn_pos.ne', hlog_ne]
        · simp
      rw [hsum_eq]
      congr 1
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_Ico]
      tauto
    have hsbp : ∑ n ∈ Finset.Ico 3 (N + 1), (M n - M (n - 1)) * f n =
        M N * f N - M 2 * f 3 + ∑ n ∈ Finset.Ico 3 N, M n * (f n - f (n + 1)) :=
      sum_by_parts_Ico M f hN
    have hM_nonneg : ∀ n, 0 ≤ M n := fun n =>
      Finset.sum_nonneg fun p hp => div_nonneg
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le))
        (Nat.cast_nonneg _)
    have hupper : M N * f N - M 2 * f 3 + ∑ n ∈ Finset.Ico 3 N, M n * (f n - f (n + 1)) ≤
        (Real.log N + C₀) * f N + ∑ n ∈ Finset.Ico 3 N, (Real.log n + C₀) * (f n - f (n + 1)) := by
      have h1 : M N * f N ≤ (Real.log N + C₀) * f N :=
        mul_le_mul_of_nonneg_right (hM_le N (by omega)) (hf_pos N hN).le
      have h2 : 0 ≤ M 2 * f 3 := mul_nonneg (hM_nonneg 2) (hf_pos 3 le_rfl).le
      have h3 : ∑ n ∈ Finset.Ico 3 N, M n * (f n - f (n + 1)) ≤
          ∑ n ∈ Finset.Ico 3 N, (Real.log n + C₀) * (f n - f (n + 1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        exact mul_le_mul_of_nonneg_right (hM_le n (by omega)) (sub_nonneg.mpr (hf_anti n hn.1))
      linarith
    have htel : (Real.log N + C₀) * f N +
        ∑ n ∈ Finset.Ico 3 N, (Real.log n + C₀) * (f n - f (n + 1)) =
        (Real.log 3 + C₀) * f 3 +
          ∑ n ∈ Finset.Ico 3 N, (Real.log (n + 1) - Real.log n) * f (n + 1) :=
      telescope_log_mul_add C₀ f hN
    have hf3_le : (Real.log 3 + C₀) * f 3 ≤ (Real.log 3 + C₀) / Real.log 3 := by
      simp only [f, show ¬ (3 ≤ 2) by omega, ↓reduceIte]
      rw [← div_eq_mul_inv]
      refine div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by norm_num)) ?_
      have h31 : 1 ≤ ((3 : ℕ) : ℝ) ^ δ :=
        Real.one_le_rpow (by norm_num) hδ.le
      calc Real.log 3 = 1 * Real.log 3 := (one_mul _).symm
        _ ≤ ((3 : ℕ) : ℝ) ^ δ * Real.log 3 :=
            mul_le_mul_of_nonneg_right h31 (Real.log_nonneg (by norm_num))
    linarith [h2_le', hge3_eq, hsbp, hupper, htel, hf3_le]
  have hterm_log : ∀ n : ℕ, 3 ≤ n →
      (Real.log (n + 1) - Real.log n) * f (n + 1) ≤
        ((n : ℝ) ^ δ)⁻¹ * (Real.log (Real.log n) - Real.log (Real.log (n - 1))) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hlog_sub : Real.log (n + 1) - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by positivity) hn_pos.ne']
      calc Real.log ((n + 1 : ℝ) / n)
          ≤ (n + 1 : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / n := by field_simp [hn_pos.ne']; ring
    have hinv_n : 1 / (n : ℝ) ≤ Real.log n - Real.log ((n - 1 : ℕ) : ℝ) := by
      have h1 : (1 - 1 / (n : ℝ)) = ((n - 1 : ℕ) : ℝ) / n := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hn_pos.ne']
      have h2 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      rw [Real.log_div hn1_pos.ne' hn_pos.ne', ← h1] at h2
      linarith
    have hlog_n_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_n1_pos : 0 < Real.log ((n - 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n - 1))
    have hloglog : (Real.log n - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log n ≤
        Real.log (Real.log n) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
      have h2 := Real.log_le_sub_one_of_pos (div_pos hlog_n1_pos hlog_n_pos)
      rw [Real.log_div hlog_n1_pos.ne' hlog_n_pos.ne'] at h2
      have h3 : Real.log ((n - 1 : ℕ) : ℝ) / Real.log n - 1 =
          -((Real.log n - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log n) := by
        field_simp [hlog_n_pos.ne']; ring
      linarith
    simp only [f, show ¬ (n + 1 ≤ 2) by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hf_le : (((n : ℝ) + 1) ^ δ * Real.log ((n : ℝ) + 1))⁻¹ ≤
        ((n : ℝ) ^ δ * Real.log n)⁻¹ := by
      refine inv_anti₀ (mul_pos (by positivity) hlog_n_pos) ?_
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith) hδ.le)
        (Real.log_le_log hn_pos (by linarith)) hlog_n_pos.le (by positivity)
    calc (Real.log ((n : ℝ) + 1) - Real.log n) * (((n : ℝ) + 1) ^ δ * Real.log ((n : ℝ) + 1))⁻¹
        ≤ (1 / n) * ((n : ℝ) ^ δ * Real.log n)⁻¹ := by
          exact mul_le_mul hlog_sub hf_le
            (inv_nonneg.mpr (mul_nonneg (by positivity)
              (hlog_n_pos.le.trans (Real.log_le_log hn_pos (by linarith)))))
            (one_div_nonneg.mpr hn_pos.le)
      _ = ((n : ℝ) ^ δ)⁻¹ * ((1 / n) / Real.log n) := by ring
      _ ≤ ((n : ℝ) ^ δ)⁻¹ * ((Real.log n - Real.log ((n - 1 : ℕ) : ℝ)) / Real.log n) := by
          gcongr
      _ ≤ ((n : ℝ) ^ δ)⁻¹ * (Real.log (Real.log n) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) := by
          gcongr
      _ = ((n : ℝ) ^ δ)⁻¹ * (Real.log (Real.log n) - Real.log (Real.log (n - 1))) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
  let n₀ : ℕ := max 3 ⌈Real.exp (1 / δ)⌉₊
  have hn₀_3 : 3 ≤ n₀ := le_max_left _ _
  have htail_bound : ∀ N : ℕ, 3 ≤ N →
      ∑ n ∈ Finset.Ico 3 N, (Real.log (n + 1) - Real.log n) * f (n + 1) ≤
        Real.log (1 / δ) + Real.log 2 - Real.log (Real.log 2) + 2 / Real.log 2 := by
    intro N hN
    let K := min N n₀
    have hK3 : 3 ≤ K := le_min hN hn₀_3
    have hKN : K ≤ N := min_le_left _ _
    rw [← Finset.sum_Ico_consecutive _ hK3 hKN]
    have h1_part : ∑ n ∈ Finset.Ico 3 K, (Real.log (n + 1) - Real.log n) * f (n + 1) ≤
        Real.log (1 / δ) + Real.log 2 - Real.log (Real.log 2) := by
      have htel_sum : ∑ n ∈ Finset.Ico 3 K, (Real.log (n + 1) - Real.log n) * f (n + 1) ≤
          ∑ n ∈ Finset.Ico 3 K, (Real.log (Real.log n) - Real.log (Real.log (n - 1))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        have hle := hterm_log n hn.1
        have hnd : ((n : ℝ) ^ δ)⁻¹ ≤ 1 := by
          rw [inv_le_one₀ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _)]
          exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hδ.le
        have hloglog_nonneg : 0 ≤ Real.log (Real.log n) - Real.log (Real.log (n - 1)) := by
          have h2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
          have h2' : (2 : ℝ) ≤ (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one] at h2; exact h2
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hlog_n1_pos : 0 < Real.log ((n : ℝ) - 1) :=
            hlog2_pos.trans_le (Real.log_le_log zero_lt_two h2')
          exact sub_nonneg.mpr (Real.log_le_log hlog_n1_pos (Real.log_le_log (by linarith) (by linarith)))
        exact hle.trans (mul_le_of_le_one_left hloglog_nonneg hnd)
      have htel_eq : ∑ n ∈ Finset.Ico 3 K, (Real.log (Real.log n) - Real.log (Real.log (n - 1))) =
          Real.log (Real.log ((K - 1 : ℕ) : ℝ)) - Real.log (Real.log 2) :=
        telescope_loglog hK3
      have hK_le_n₀ : K - 1 ≤ n₀ := (Nat.sub_le _ _).trans (min_le_right _ _)
      have hlogK_le : Real.log (Real.log ((K - 1 : ℕ) : ℝ)) ≤ Real.log (1 / δ) + Real.log 2 := by
        have hn₀_le : (n₀ : ℝ) ≤ 2 * Real.exp (1 / δ) := by
          have hexp_ge : 2 ≤ Real.exp (1 / δ) := by
            have h1d : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
            linarith [Real.add_one_le_exp (1 / δ)]
          have hceil : (⌈Real.exp (1 / δ)⌉₊ : ℝ) < Real.exp (1 / δ) + 1 :=
            Nat.ceil_lt_add_one (Real.exp_pos _).le
          calc (n₀ : ℝ) = max (3 : ℝ) (⌈Real.exp (1 / δ)⌉₊ : ℝ) := by
                dsimp [n₀]; push_cast; rfl
            _ ≤ 2 * Real.exp (1 / δ) := max_le (by linarith) (by linarith)
        have hK1_pos : (0 : ℝ) < (K - 1 : ℕ) := by exact_mod_cast (by omega : 0 < K - 1)
        have hK1_ge2 : (2 : ℝ) ≤ (K - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ K - 1)
        have hlogK_pos : 0 < Real.log (K - 1 : ℕ) :=
          (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two hK1_ge2)
        calc Real.log (Real.log ((K - 1 : ℕ) : ℝ))
            ≤ Real.log (Real.log (2 * Real.exp (1 / δ))) := by
              refine Real.log_le_log hlogK_pos (Real.log_le_log hK1_pos ?_)
              exact (by exact_mod_cast hK_le_n₀ : ((K - 1 : ℕ) : ℝ) ≤ n₀).trans hn₀_le
          _ = Real.log (Real.log 2 + 1 / δ) := by
              rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ Real.log (2 * (1 / δ)) := by
              refine Real.log_le_log (by positivity) ?_
              have : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
              have : 1 ≤ 1 / δ := (one_le_div hδ).mpr hδ1
              linarith
          _ = Real.log (1 / δ) + Real.log 2 := by
              rw [Real.log_mul two_ne_zero (one_div_pos.mpr hδ).ne']
              ring
      rw [htel_eq] at htel_sum
      linarith [hlogK_le]
    have h2_part : ∑ n ∈ Finset.Ico K N, (Real.log (n + 1) - Real.log n) * f (n + 1) ≤
        2 / Real.log 2 := by
      have hterm2 : ∀ n ∈ Finset.Ico K N,
          (Real.log (n + 1) - Real.log n) * f (n + 1) ≤
            δ * ((n : ℝ) ^ (-(1 + δ))) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn_ge_n0 : n₀ ≤ n := by
          by_contra hlt
          have hKn0 : K = N := by
            have hlt' : n < n₀ := Nat.lt_of_not_le hlt
            have hNlt : N ≤ n₀ := by omega
            exact min_eq_left hNlt
          omega
        have hexp_le : Real.exp (1 / δ) ≤ n :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hn_ge_n0)
        have h1d_le_log : 1 / δ ≤ Real.log n := by
          rw [← Real.log_exp (1 / δ)]
          exact Real.log_le_log (Real.exp_pos _) hexp_le
        have hinv_log : (Real.log ((n : ℝ) + 1))⁻¹ ≤ δ := by
          have h1 : 1 / δ ≤ Real.log ((n : ℝ) + 1) :=
            h1d_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith))
          calc (Real.log ((n : ℝ) + 1))⁻¹ ≤ (1 / δ)⁻¹ := inv_anti₀ (one_div_pos.mpr hδ) h1
            _ = δ := by simp
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hlog_sub : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
          rw [← Real.log_div (by positivity) hn_pos.ne']
          calc Real.log ((n + 1 : ℝ) / n)
              ≤ (n + 1 : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
            _ = 1 / n := by field_simp [hn_pos.ne']; ring
        have hpow_le : ((n : ℝ) + 1) ^ (-δ) ≤ (n : ℝ) ^ (-δ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hn_pos.le (by linarith) hδ.le)
        simp only [f, show ¬ (n + 1 ≤ 2) by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)])
        calc (Real.log ((n : ℝ) + 1) - Real.log n) * (((n : ℝ) + 1) ^ δ * Real.log ((n : ℝ) + 1))⁻¹
            = (Real.log ((n : ℝ) + 1) - Real.log n) * ((n : ℝ) + 1) ^ (-δ) * (Real.log ((n : ℝ) + 1))⁻¹ := by
              rw [Real.rpow_neg (by positivity), mul_inv]; ring
          _ ≤ (1 / n) * (n : ℝ) ^ (-δ) * δ := by
              gcongr
          _ = δ * ((n : ℝ) ^ (-(1 + δ))) := by
              rw [one_div, ← Real.rpow_neg_one]
              calc (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-δ) * δ
                  = δ * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-δ)) := by ring
                _ = δ * (n : ℝ) ^ ((-1 : ℝ) + (-δ)) := by rw [← Real.rpow_add hn_pos]
                _ = δ * (n : ℝ) ^ (-(1 + δ)) := by ring_nf
      calc ∑ n ∈ Finset.Ico K N, (Real.log (n + 1) - Real.log n) * f (n + 1)
          ≤ ∑ n ∈ Finset.Ico K N, δ * ((n : ℝ) ^ (-(1 + δ))) := Finset.sum_le_sum hterm2
        _ = δ * ∑ n ∈ Finset.Ico K N, ((n : ℝ) ^ (-(1 + δ))) := (Finset.mul_sum _ _ _).symm
        _ ≤ δ * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ.le
            have hsr : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
              (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
            have hshift : ∑ n ∈ Finset.Ico K N, ((n : ℝ) ^ (-(1 + δ))) =
                ∑ m ∈ Finset.Ico (K - 1) (N - 1), ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
              refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
              · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
              · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
              · intro m hm; rw [Finset.mem_Ico] at hm
                exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn; rw [Finset.mem_Ico] at hn
                have hsub : n - 1 + 1 = n := by omega
                rw [hsub]
            rw [hshift]
            exact hsr.sum_le_tsum _ (fun _ _ => by positivity)
        _ ≤ δ * (2 / (δ * Real.log 2)) :=
            mul_le_mul_of_nonneg_left (tsum_nat_rpow_neg_one_add_le hδ hδ1) hδ.le
        _ = 2 / Real.log 2 := by
            field_simp [hδ.ne']
    linarith
  have hfin : ∀ s : Finset Nat.Primes,
      ∑ p ∈ s, ((p : ℝ) ^ (-(1 + δ))) ≤
        Real.log (1 / δ) +
          (1 / 2 + (Real.log 3 + C₀) / Real.log 3 + Real.log 2 -
            Real.log (Real.log 2) + 2 / Real.log 2) := by
    intro s
    let N := max 3 (s.sup (fun p => (p : ℕ)))
    have hN : 3 ≤ N := le_max_left _ _
    have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Nat.primesBelow (N + 1) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [Nat.mem_primesBelow]
      exact ⟨Nat.lt_succ_of_le ((Finset.le_sup hp).trans (le_max_right _ _)), p.prop⟩
    have hsum_s : ∑ p ∈ s, ((p : ℝ) ^ (-(1 + δ))) =
        ∑ x ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (x : ℝ) ^ (-(1 + δ)) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Subtype.ext hab
    rw [hsum_s]
    have hle_N := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (hpart N hN)
    linarith [htail_bound N hN]
  exact (Nat.Primes.summable_rpow.mpr (by linarith)).tsum_le_of_sum_le hfin

/-- Upper bound `‖deriv (logL) w‖ ≤ C_dlog / δ` for `1 + δ ≤ w.re` (`0 < δ ≤ 1`, `w ∈ ball 2 (3 / 2)`). -/
private lemma norm_deriv_LFunction_div_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : 1 + δ ≤ w.re) :
    ‖deriv (DirichletCharacter.LFunction χ) w / DirichletCharacter.LFunction χ w‖ ≤
      (6 * (Real.log 4 + 4) / Real.log 2) / δ := by
  have hw1 : 1 < w.re := by linarith
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hw1,
    DirichletCharacter.LFunction_eq_LSeries χ hw1,
    ← norm_neg, ← neg_div,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hw1]
  have hsumm : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + δ))) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((1 + δ : ℝ) : ℂ)) (by simpa)).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        div_eq_mul_inv, mul_comm, ← Real.rpow_neg hn_pos.le]
      simp [add_re, one_re, ofReal_re, mul_comm]
  have hnorm_le : ‖LSeries ((fun n : ℕ => χ (n : ZMod q)) *
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) w‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + δ)) := by
    rw [LSeries]
    have hLsum := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hw1).norm
    refine (norm_tsum_le_tsum_norm hLsum).trans (hLsum.tsum_le_tsum (fun n => ?_) hsumm)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
      rw [norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      refine mul_le_mul (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))
        (by
          rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) hw))
        (by positivity) ArithmeticFunction.vonMangoldt_nonneg
  let C₀ := Real.log 4 + 4
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k
  have hS_le : ∀ n : ℕ, S n ≤ C₀ * n := by
    intro n
    dsimp [S]
    have hsub : Finset.Icc 1 n ⊆ Finset.Icc 0 n := Finset.Icc_subset_Icc_left (Nat.zero_le 1)
    have hle : S n ≤ ∑ k ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hpsi : ∑ k ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt k = Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_sum_Icc (n : ℝ), Nat.floor_natCast]
    rw [hpsi] at hle
    exact hle.trans (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n))
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + δ)) ≤
      (6 * C₀ / Real.log 2) / δ := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN
    · simp; positivity
    have hpart : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + δ)) =
        S N * (N : ℝ) ^ (-(1 + δ)) +
        ∑ n ∈ Finset.Ico 1 N, S n * ((n : ℝ) ^ (-(1 + δ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) := by
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      clear hS_le hnorm_le hsumm hN
      induction N, hN1 using Nat.le_induction with
      | base => simp [S]
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hk]
        have hSk : S (k + 1) = S k + ArithmeticFunction.vonMangoldt (k + 1) := by
          dsimp [S]; rw [Finset.sum_Icc_succ_top (by omega)]
        rw [hSk]
        ring
    have hdiff_le : ∀ n ∈ Finset.Ico 1 N,
        (n : ℝ) ^ (-(1 + δ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
          (1 + δ) * (n : ℝ) ^ (-(2 + δ)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn.1
      let g : ℝ → ℝ := fun t => t ^ (-(1 + δ))
      have hd : ∀ t ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
          HasDerivWithinAt g (-(1 + δ) * t ^ (-(1 + δ) - 1)) (Set.Icc (n : ℝ) (n + 1 : ℝ)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
        exact (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt
      have hb : ∀ t ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
          ‖-(1 + δ) * t ^ (-(1 + δ) - 1)‖ ≤ (1 + δ) * (n : ℝ) ^ (-(2 + δ)) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith),
          abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [show -(1 + δ) - 1 = -(2 + δ) by ring, Real.rpow_neg ht_pos.le, Real.rpow_neg hn_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hn_pos.le ht.1 (by linarith))
      have hmvt := (convex_Icc (n : ℝ) (n + 1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        hd hb (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      rw [Real.norm_eq_abs ((n : ℝ) + 1 - n), abs_of_nonneg (by linarith)] at hmvt
      have hsub : ‖g (n + 1 : ℝ) - g (n : ℝ)‖ = g (n : ℝ) - g (n + 1 : ℝ) := by
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg]
        dsimp [g]
        rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by positivity)]
        exact sub_nonneg.mpr (inv_anti₀ (by positivity) (Real.rpow_le_rpow hn_pos.le (by linarith) (by linarith)))
      dsimp [g] at hsub hmvt
      rw [hsub] at hmvt
      simp only [add_sub_cancel_left, mul_one] at hmvt
      simpa [Nat.cast_add, Nat.cast_one] using hmvt
    have hbound1 : S N * (N : ℝ) ^ (-(1 + δ)) ≤ C₀ := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
      calc S N * (N : ℝ) ^ (-(1 + δ))
          ≤ (C₀ * N) * (N : ℝ) ^ (-(1 + δ)) :=
            mul_le_mul_of_nonneg_right (hS_le N) (by positivity)
        _ = C₀ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 + δ))) := by rw [Real.rpow_one]; ring
        _ = C₀ * (N : ℝ) ^ (-δ) := by
            rw [← Real.rpow_add (by positivity)]
            congr 2; ring
        _ ≤ C₀ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by dsimp [C₀]; positivity)
            rw [Real.rpow_neg (by positivity), inv_le_one₀ (by positivity)]
            exact Real.one_le_rpow hN1 hδ.le
        _ = C₀ := mul_one _
    have hbound2 : ∑ n ∈ Finset.Ico 1 N, S n * ((n : ℝ) ^ (-(1 + δ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) ≤
        2 * C₀ * (2 / (δ * Real.log 2)) := by
      have hsum_le : ∑ n ∈ Finset.Ico 1 N, S n * ((n : ℝ) ^ (-(1 + δ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ))) ≤
          (2 * C₀) * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 + δ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hS_pos : 0 ≤ S n := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        calc S n * ((n : ℝ) ^ (-(1 + δ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + δ)))
            ≤ (C₀ * n) * ((1 + δ) * (n : ℝ) ^ (-(2 + δ))) :=
              mul_le_mul (hS_le n) (hdiff_le n hn) (by
                rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by positivity)]
                exact sub_nonneg.mpr (inv_anti₀ (by positivity)
                  (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by linarith))))
                (by dsimp [C₀]; positivity)
          _ = C₀ * (1 + δ) * ((n : ℝ) ^ (-(1 + δ))) := by
              have hpow : (n : ℝ) * (n : ℝ) ^ (-(2 + δ)) = (n : ℝ) ^ (-(1 + δ)) := by
                calc (n : ℝ) * (n : ℝ) ^ (-(2 + δ))
                    = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 + δ)) := by rw [Real.rpow_one]
                  _ = (n : ℝ) ^ ((1 : ℝ) + -(2 + δ)) := (Real.rpow_add hn_pos _ _).symm
                  _ = (n : ℝ) ^ (-(1 + δ)) := by congr 1; ring
              calc (C₀ * n) * ((1 + δ) * (n : ℝ) ^ (-(2 + δ)))
                  = C₀ * (1 + δ) * ((n : ℝ) * (n : ℝ) ^ (-(2 + δ))) := by ring
                _ = C₀ * (1 + δ) * (n : ℝ) ^ (-(1 + δ)) := by rw [hpow]
          _ ≤ (2 * C₀) * (n : ℝ) ^ (-(1 + δ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hC0_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
              nlinarith
      have hsr : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))) :=
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
      have hIco_le : ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 + δ)) ≤
          ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
        have heq : ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 + δ)) =
            ∑ m ∈ Finset.range (N - 1), ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
          refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
          · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn; rw [Finset.mem_Ico] at hn
            have hsub : n - 1 + 1 = n := by omega
            rw [hsub]
        rw [heq]
        exact hsr.sum_le_tsum _ (fun _ _ => by positivity)
      exact hsum_le.trans (mul_le_mul_of_nonneg_left (hIco_le.trans (tsum_nat_rpow_neg_one_add_le hδ hδ1))
        (by dsimp [C₀]; positivity))
    have hrange_le : ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + δ)) ≤
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + δ)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN)]
      simp only [ArithmeticFunction.map_zero, zero_mul, zero_add]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Icc_self) (fun _ _ _ => by positivity)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hC0_le : C₀ ≤ 2 * C₀ / (δ * Real.log 2) := by
      have : δ * Real.log 2 ≤ 1 := by nlinarith [Real.log_two_lt_d9]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show 0 ≤ C₀ by dsimp [C₀]; positivity]
    have htot : C₀ + 2 * C₀ * (2 / (δ * Real.log 2)) ≤ (6 * C₀ / Real.log 2) / δ := by
      have h1 : 2 * C₀ * (2 / (δ * Real.log 2)) = (4 * C₀ / Real.log 2) / δ := by ring
      have h2 : C₀ ≤ (2 * C₀ / Real.log 2) / δ := by
        simpa [div_div, mul_comm δ (Real.log 2)] using hC0_le
      calc C₀ + 2 * C₀ * (2 / (δ * Real.log 2))
          ≤ (2 * C₀ / Real.log 2) / δ + (4 * C₀ / Real.log 2) / δ := add_le_add h2 h1.le
        _ = (6 * C₀ / Real.log 2) / δ := by ring
    exact hrange_le.trans (by linarith [hpart, hbound1, hbound2, htot])
  have htsum_bound : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 + δ)) ≤
      (6 * C₀ / Real.log 2) / δ :=
    le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hfin)
  simpa [norm_neg, C₀] using hnorm_le.trans htsum_bound

/-! ## Section 6: Littlewood's Effective Upper and Lower Bounds on `|L(1, χ)|` -/

private def C_zeta138 : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ))
private def C_L : ℝ := (27 / 8 : ℝ) * C_zeta138
private def C_primes2 : ℝ := ∑' p : Nat.Primes, (p : ℝ) ^ (-2 : ℝ)
private def C_log2 : ℝ := 3 * C_primes2
private def C_deriv : ℝ := 16 * (42 * (1 + Real.log C_L + 1) + 43 * C_log2)
private def C_dlog : ℝ := 6 * (Real.log 4 + 4) / Real.log 2
private def C_exp : ℝ := Real.exp ((2 / Real.log (5 / 4)) * (|Real.log C_deriv| + 1))
private def C_Mertens : ℝ :=
  1 / 2 + (Real.log 3 + (Real.log 4 + 4)) / Real.log 3 + Real.log 2 -
    Real.log (Real.log 2) + 2 / Real.log 2
private def C_total : ℝ :=
  C_dlog * C_exp + C_Mertens + 2 * C_primes2 + Real.log (2 / Real.log (Real.log 3))

private lemma one_lt_C_L : 1 < C_L := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
  have h0 : (1 : ℝ) ≤ C_zeta138 := by
    have := hsum.le_tsum 0 (fun _ _ => by positivity)
    simpa [C_zeta138] using this
  dsimp [C_L]
  linarith

private lemma C_dlog_pos : 0 < C_dlog := by
  dsimp [C_dlog]
  have h1 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

private lemma C_deriv_pos : 0 < C_deriv := by
  have hC_L : 0 < Real.log C_L := Real.log_pos one_lt_C_L
  have hC_log2 : 0 ≤ C_log2 := by
    dsimp [C_log2, C_primes2]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  dsimp [C_deriv]
  linarith

private lemma log_log_three_pos : 0 < Real.log (Real.log 3) := by
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h3
  exact Real.log_pos hlog3

/-- Core logarithmic bound under `GRH`: for any `q ≥ 3` and nontrivial `χ : DirichletCharacter ℂ q`,
there is `logL_one : ℂ` with `Complex.exp logL_one = DirichletCharacter.LFunction χ 1` and
`‖logL_one‖ ≤ Real.log (Real.log (Real.log q)) + C_total`. -/
private lemma exists_log_LFunction_one_norm_le (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ z : ℂ, Complex.exp z = DirichletCharacter.LFunction χ 1 ∧
      ‖z‖ ≤ Real.log (Real.log (Real.log q)) + C_total := by
  obtain ⟨logL, hlogL_diff, h_exp, hlogL_deriv, h_eq_euler⟩ := exists_logL_on_ball hGRH hχ
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_q_gt_one : 1 < Real.log q := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hq_real)
  have hlog_log_q_pos : 0 < Real.log (Real.log q) := Real.log_pos hlog_q_gt_one
  let M : ℝ := Real.log q + Real.log C_L + 1
  have hM_pos : 0 < M := by
    have h1 : 0 < Real.log C_L := Real.log_pos one_lt_C_L
    dsimp [M]; linarith
  have hre_bound : ∀ z ∈ ball (0 : ℂ) (11 / 8), (logL (2 + z)).re ≤ M := by
    intro z hz
    have hz_norm : ‖z‖ < 11 / 8 := by simpa [mem_ball, dist_zero_right] using hz
    have h2z_mem : 2 + z ∈ ball (2 : ℂ) (3 / 2) := by
      rw [mem_ball, dist_eq_norm]
      have : ‖2 + z - 2‖ = ‖z‖ := by ring_nf
      rw [this]; linarith
    have h2z_cl : 2 + z ∈ closedBall (2 : ℂ) (11 / 8) := by
      rw [mem_closedBall, dist_eq_norm]
      have : ‖2 + z - 2‖ = ‖z‖ := by ring_nf
      rw [this]; linarith
    have hexp_norm : Real.exp (logL (2 + z)).re = ‖DirichletCharacter.LFunction χ (2 + z)‖ := by
      rw [← h_exp (2 + z) h2z_mem, Complex.norm_exp]
    have hL_le : ‖DirichletCharacter.LFunction χ (2 + z)‖ ≤ (q : ℝ) * C_L := by
      have hb := norm_LFunction_le_of_mem_closedBall hχ h2z_cl
      dsimp [C_L, C_zeta138]
      linarith [hb]
    have hL_pos : 0 < ‖DirichletCharacter.LFunction χ (2 + z)‖ := by
      rw [← hexp_norm]; exact Real.exp_pos _
    rw [← Real.log_exp (logL (2 + z)).re, hexp_norm]
    calc Real.log ‖DirichletCharacter.LFunction χ (2 + z)‖
        ≤ Real.log ((q : ℝ) * C_L) := Real.log_le_log hL_pos hL_le
      _ = Real.log q + Real.log C_L :=
          Real.log_mul (by positivity) (one_lt_C_L.trans' zero_lt_one).ne'
      _ ≤ M := by dsimp [M]; linarith
  have hf_diff : DifferentiableOn ℂ (fun z => logL (2 + z)) (ball (0 : ℂ) (11 / 8)) := by
    refine hlogL_diff.comp (differentiable_const (2 : ℂ) |>.add differentiable_id).differentiableOn ?_
    intro z hz
    have hz_norm : ‖z‖ < 11 / 8 := by simpa [mem_ball, dist_zero_right] using hz
    rw [mem_ball, dist_eq_norm]
    have : ‖2 + z - 2‖ = ‖z‖ := by ring_nf
    rw [this]; linarith
  have hlog2_norm : ‖logL 2‖ ≤ C_log2 := by
    rw [h_eq_euler 2 (mem_ball_self (by norm_num)) (by norm_num)]
    have h := norm_eulerLogL_le χ zero_lt_one (s := 2) (by norm_num)
    have h11 : -(1 + 1 : ℝ) = (-2 : ℝ) := by norm_num
    rw [h11] at h
    dsimp [C_log2, C_primes2]
    linarith
  have hBC : ∀ z ∈ closedBall (2 : ℂ) (21 / 16), ‖logL z‖ ≤ 42 * M + 43 * C_log2 := by
    intro z hz
    have hw_ball : z - 2 ∈ ball (0 : ℂ) (11 / 8) := by
      rw [mem_ball, dist_zero_right]
      rw [mem_closedBall, dist_eq_norm] at hz
      linarith
    have hbc := Complex.borelCaratheodory hM_pos hf_diff hre_bound (by norm_num) hw_ball
    have hsub : 2 + (z - 2) = z := by ring
    have h0 : 2 + (0 : ℂ) = 2 := by ring
    rw [hsub, h0] at hbc
    have hzn : ‖z - 2‖ ≤ 21 / 16 := by
      rw [mem_closedBall, dist_eq_norm] at hz; exact hz
    have hden_ge : 1 / 16 ≤ 11 / 8 - ‖z - 2‖ := by linarith
    have hC_log2_nn : 0 ≤ C_log2 := by
      dsimp [C_log2, C_primes2]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
    have hterm1 : 2 * M * ‖z - 2‖ / (11 / 8 - ‖z - 2‖) ≤ 42 * M := by
      calc 2 * M * ‖z - 2‖ / (11 / 8 - ‖z - 2‖)
          ≤ 2 * M * (21 / 16) / (1 / 16) := by gcongr
        _ = 42 * M := by ring
    have hterm2 : ‖logL 2‖ * (11 / 8 + ‖z - 2‖) / (11 / 8 - ‖z - 2‖) ≤ 43 * C_log2 := by
      calc ‖logL 2‖ * (11 / 8 + ‖z - 2‖) / (11 / 8 - ‖z - 2‖)
          ≤ C_log2 * (11 / 8 + 21 / 16) / (1 / 16) := by gcongr
        _ = 43 * C_log2 := by ring
    linarith
  have hderiv_ball : ∀ w ∈ closedBall (2 : ℂ) (5 / 4), ‖deriv logL w‖ ≤ C_deriv * Real.log q := by
    intro w hw
    have hw_dist : dist w 2 + 1 / 16 < 3 / 2 := by
      rw [mem_closedBall] at hw; linarith
    have hsub_cl : ∀ z ∈ closedBall w (1 / 16), ‖logL z‖ ≤ 42 * M + 43 * C_log2 := by
      intro z hz
      apply hBC
      rw [mem_closedBall] at hw hz ⊢
      calc dist z 2 ≤ dist z w + dist w 2 := dist_triangle z w 2
        _ ≤ 1 / 16 + 5 / 4 := by linarith
        _ = 21 / 16 := by norm_num
    have hcauchy := norm_deriv_le_of_norm_le_on_closedBall hlogL_diff (by norm_num) hw_dist hsub_cl
    have hnum : (42 * M + 43 * C_log2) / (1 / 16) ≤ C_deriv * Real.log q := by
      have hC_log2_nn : 0 ≤ C_log2 := by
        dsimp [C_log2, C_primes2]
        exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
      have hC_L_pos : 0 < Real.log C_L := Real.log_pos one_lt_C_L
      calc (42 * M + 43 * C_log2) / (1 / 16)
          = 16 * (42 * (Real.log q + (Real.log C_L + 1)) + 43 * C_log2) := by
            dsimp [M]; ring
        _ ≤ 16 * (42 * (Real.log q + (Real.log C_L + 1) * Real.log q) + 43 * C_log2 * Real.log q) := by
            have h1 : Real.log C_L + 1 ≤ (Real.log C_L + 1) * Real.log q :=
              le_mul_of_one_le_right (by positivity) hlog_q_gt_one.le
            have h2 : 43 * C_log2 ≤ 43 * C_log2 * Real.log q :=
              le_mul_of_one_le_right (by positivity) hlog_q_gt_one.le
            linarith
        _ = C_deriv * Real.log q := by dsimp [C_deriv]; ring
    exact hcauchy.trans hnum
  let δ : ℝ := min (1 / 2) (1 / Real.log (Real.log q))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr hlog_log_q_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_loglog : δ ≤ 1 / Real.log (Real.log q) := min_le_right _ _
  have hδ_le_one : δ ≤ 1 := hδ_le_half.trans (by norm_num)
  have hderiv_logL_diff : DifferentiableOn ℂ (deriv logL) (ball (2 : ℂ) (3 / 2)) := by
    have hana : AnalyticOnNhd ℂ logL (ball (2 : ℂ) (3 / 2)) :=
      hlogL_diff.analyticOnNhd isOpen_ball
    exact hana.deriv.differentiableOn
  have h_three_circles : ∀ σ : ℝ, σ ∈ Set.Icc 1 (1 + δ) →
      ‖deriv logL (σ : ℂ)‖ ≤ (C_dlog * C_exp) / δ := by
    intro σ hσ
    let r₁ : ℝ := 1 - δ
    let r₂ : ℝ := 2 - σ
    let r₃ : ℝ := 5 / 4
    have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
    have hr₁₂ : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith [hσ.2]
    have hr₂₃ : r₂ ≤ r₃ := by dsimp [r₂, r₃]; linarith [hσ.1]
    have hb₁ : ∀ z ∈ sphere (2 : ℂ) r₁, ‖deriv logL z‖ ≤ C_dlog / δ := by
      intro z hz
      have hz_mem : z ∈ ball (2 : ℂ) (3 / 2) := by
        rw [mem_ball]; rw [mem_sphere.mp hz]; dsimp [r₁]; linarith
      have hz_re : 1 + δ ≤ z.re := by
        have h1 : |z.re - 2| ≤ dist z 2 := by
          rw [Complex.dist_eq]; simpa using Complex.abs_re_le_norm (z - 2)
        rw [mem_sphere.mp hz] at h1
        dsimp [r₁] at h1
        linarith [(abs_le.mp h1).1]
      rw [(hlogL_deriv z hz_mem).deriv]
      exact norm_deriv_LFunction_div_le hδ_pos hδ_le_one hz_re
    have hb₃ : ∀ z ∈ sphere (2 : ℂ) r₃, ‖deriv logL z‖ ≤ C_deriv * Real.log q :=
      fun z hz => hderiv_ball z (sphere_subset_closedBall hz)
    have hw_mem : (σ : ℂ) ∈ sphere (2 : ℂ) r₂ := by
      rw [mem_sphere, Complex.dist_eq]
      have : (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonpos (by linarith [hσ.2])]
      dsimp [r₂]; ring
    have hM₁_pos : 0 < C_dlog / δ := div_pos C_dlog_pos hδ_pos
    have hM₃_pos : 0 < C_deriv * Real.log q := mul_pos C_deriv_pos (by linarith)
    have h3c := hadamard_three_circles hderiv_logL_diff hr₁_pos hr₁₂ hr₂₃ (by norm_num)
      hM₁_pos hM₃_pos hb₁ hb₃ hw_mem
    let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
    have hr₁₃ : r₁ < r₃ := by dsimp [r₁, r₃]; linarith
    have hlog31_ge : Real.log (5 / 4) ≤ Real.log (r₃ / r₁) := by
      refine Real.log_le_log (by norm_num) ?_
      dsimp [r₃, r₁]
      rw [le_div_iff₀ hr₁_pos]
      nlinarith
    have hlog31_pos : 0 < Real.log (r₃ / r₁) :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4)).trans_le hlog31_ge
    have hlog21_nn : 0 ≤ Real.log (r₂ / r₁) :=
      Real.log_nonneg ((one_le_div hr₁_pos).mpr hr₁₂)
    have hθ_nn : 0 ≤ θ := div_nonneg hlog21_nn hlog31_pos.le
    have hθ_le_one : θ ≤ 1 := by
      rw [div_le_one hlog31_pos]
      exact Real.log_le_log (div_pos (by linarith) hr₁_pos) (div_le_div_of_nonneg_right hr₂₃ hr₁_pos.le)
    have hθ_le : θ ≤ (2 / Real.log (5 / 4)) * δ := by
      have h21_le : r₂ / r₁ ≤ 1 + 2 * δ := by
        dsimp [r₂, r₁]
        have h1d : 1 / 2 ≤ 1 - δ := by linarith
        rw [div_le_iff₀ hr₁_pos]
        nlinarith [hσ.1]
      have hlog21_le : Real.log (r₂ / r₁) ≤ 2 * δ := by
        calc Real.log (r₂ / r₁) ≤ Real.log (1 + 2 * δ) :=
              Real.log_le_log (div_pos (by linarith) hr₁_pos) h21_le
          _ ≤ (1 + 2 * δ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = 2 * δ := by ring
      have hlog54_pos : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
      calc θ = Real.log (r₂ / r₁) / Real.log (r₃ / r₁) := rfl
        _ ≤ (2 * δ) / Real.log (r₃ / r₁) := div_le_div_of_nonneg_right hlog21_le hlog31_pos.le
        _ ≤ (2 * δ) / Real.log (5 / 4) := div_le_div_of_nonneg_left (by positivity) hlog54_pos hlog31_ge
        _ = (2 / Real.log (5 / 4)) * δ := by ring
    have hM₁_ge_one : 1 ≤ C_dlog / δ := by
      rw [one_le_div hδ_pos]
      have hlog2_lt : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h1 : 1 ≤ C_dlog := by
        dsimp [C_dlog]
        rw [le_div_iff₀ (Real.log_pos one_lt_two)]
        linarith
      linarith
    have hpow1 : (C_dlog / δ) ^ (1 - θ) ≤ C_dlog / δ := by
      calc (C_dlog / δ) ^ (1 - θ) ≤ (C_dlog / δ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM₁_ge_one (by linarith)
        _ = C_dlog / δ := Real.rpow_one _
    have hpow3 : (C_deriv * Real.log q) ^ θ ≤ C_exp := by
      rw [Real.rpow_def_of_pos hM₃_pos]
      refine Real.exp_le_exp.mpr ?_
      have hM3_ge_1 : 1 ≤ C_deriv * Real.log q := by
        have hC_ge_1 : 1 ≤ C_deriv := by
          have hC_L : 0 < Real.log C_L := Real.log_pos one_lt_C_L
          have hC_log2 : 0 ≤ C_log2 := by
            dsimp [C_log2, C_primes2]
            exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
          dsimp [C_deriv]; linarith
        exact one_le_mul_of_one_le_of_one_le hC_ge_1 hlog_q_gt_one.le
      have hlogM3_nn : 0 ≤ Real.log (C_deriv * Real.log q) := Real.log_nonneg hM3_ge_1
      have hδ_logM3 : δ * Real.log (C_deriv * Real.log q) ≤ |Real.log C_deriv| + 1 := by
        rw [Real.log_mul C_deriv_pos.ne' (by linarith)]
        have h1 : δ * Real.log C_deriv ≤ |Real.log C_deriv| := by
          calc δ * Real.log C_deriv ≤ δ * |Real.log C_deriv| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
            _ ≤ 1 * |Real.log C_deriv| := mul_le_mul_of_nonneg_right hδ_le_one (abs_nonneg _)
            _ = |Real.log C_deriv| := one_mul _
        have h2 : δ * Real.log (Real.log q) ≤ 1 := by
          calc δ * Real.log (Real.log q)
              ≤ (1 / Real.log (Real.log q)) * Real.log (Real.log q) :=
                mul_le_mul_of_nonneg_right hδ_le_loglog hlog_log_q_pos.le
            _ = 1 := one_div_mul_cancel hlog_log_q_pos.ne'
        rw [mul_add]
        linarith
      calc Real.log (C_deriv * Real.log q) * θ
          ≤ Real.log (C_deriv * Real.log q) * ((2 / Real.log (5 / 4)) * δ) :=
            mul_le_mul_of_nonneg_left hθ_le hlogM3_nn
        _ = (2 / Real.log (5 / 4)) * (δ * Real.log (C_deriv * Real.log q)) := by ring
        _ ≤ (2 / Real.log (5 / 4)) * (|Real.log C_deriv| + 1) :=
            mul_le_mul_of_nonneg_left hδ_logM3 (div_nonneg zero_le_two (Real.log_pos (by norm_num)).le)
    calc ‖deriv logL (σ : ℂ)‖
        ≤ (C_dlog / δ) ^ (1 - θ) * (C_deriv * Real.log q) ^ θ := h3c
      _ ≤ (C_dlog / δ) * C_exp := mul_le_mul hpow1 hpow3 (by positivity) (by positivity)
      _ = (C_dlog * C_exp) / δ := by ring
  have hmvt_diff : ‖logL (1 + δ : ℝ) - logL (1 : ℝ)‖ ≤ C_dlog * C_exp := by
    let g : ℝ → ℂ := fun σ => logL (σ : ℂ)
    have hdiff_g : ∀ σ ∈ Set.Icc (1 : ℝ) (1 + δ),
        HasDerivWithinAt g (deriv logL (σ : ℂ)) (Set.Icc (1 : ℝ) (1 + δ)) σ := by
      intro σ hσ
      have hmem : (σ : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
        rw [mem_ball, Complex.dist_eq]
        have : (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hσ.1, hσ.2]
      have hana : AnalyticAt ℂ logL (σ : ℂ) :=
        (hlogL_diff.analyticOnNhd isOpen_ball) (σ : ℂ) hmem
      exact (hana.differentiableAt.hasDerivAt.comp_ofReal).hasDerivWithinAt
    have hmvt := (convex_Icc (1 : ℝ) (1 + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff_g h_three_circles (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    have hnorm_sub : ‖(1 + δ : ℝ) - (1 : ℝ)‖ = δ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      ring
    rw [hnorm_sub] at hmvt
    have hmul : (C_dlog * C_exp) / δ * δ = C_dlog * C_exp := by field_simp [hδ_pos.ne']
    rw [hmul] at hmvt
    exact hmvt
  have hlog_1d : ‖logL (1 + δ : ℝ)‖ ≤ Real.log (1 / δ) + C_Mertens + 2 * C_primes2 := by
    have hmem : ((1 + δ : ℝ) : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
      rw [mem_ball, Complex.dist_eq]
      have : ((1 + δ : ℝ) : ℂ) - 2 = ((δ - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    rw [h_eq_euler _ hmem (by simp; exact hδ_pos)]
    have hb := norm_eulerLogL_le χ hδ_pos (s := ((1 + δ : ℝ) : ℂ)) (by simp)
    have hm := tsum_primes_rpow_neg_one_add_le hδ_pos hδ_le_one
    dsimp [C_Mertens, C_primes2]
    linarith
  have h1d_le : 1 / δ ≤ (2 / Real.log (Real.log 3)) * Real.log (Real.log q) := by
    have hlog3_gt1 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    have hlog3_le : Real.log (Real.log 3) ≤ Real.log (Real.log q) :=
      Real.log_le_log (by linarith [hlog3_gt1]) (Real.log_le_log (by norm_num) hq_real)
    have hinv_eq : 1 / δ = max 2 (Real.log (Real.log q)) := by
      dsimp [δ]
      rcases le_total (1 / 2) (1 / Real.log (Real.log q)) with h | h
      · rw [min_eq_left h]
        have hle2 : Real.log (Real.log q) ≤ 2 := by
          rw [← one_div_le_one_div (by norm_num) hlog_log_q_pos]
          linarith
        rw [max_eq_left hle2]; norm_num
      · rw [min_eq_right h]
        have h2le : 2 ≤ Real.log (Real.log q) := by
          rw [← one_div_le_one_div hlog_log_q_pos (by norm_num)]
          linarith
        rw [max_eq_right h2le, one_div_one_div]
    rw [hinv_eq]
    refine max_le ?_ ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ log_log_three_pos]
      nlinarith [hlog3_le]
    · have h2 : Real.log (Real.log 3) ≤ 2 := by
        have h1 : Real.log (Real.log 3) ≤ Real.log 3 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith [hlog3_gt1])
        have h2' : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        linarith
      calc Real.log (Real.log q) = 1 * Real.log (Real.log q) := (one_mul _).symm
        _ ≤ (2 / Real.log (Real.log 3)) * Real.log (Real.log q) := by
            gcongr
            exact (one_le_div log_log_three_pos).mpr h2
  have hlog_1d_le : Real.log (1 / δ) ≤
      Real.log (Real.log (Real.log q)) + Real.log (2 / Real.log (Real.log 3)) := by
    calc Real.log (1 / δ)
        ≤ Real.log ((2 / Real.log (Real.log 3)) * Real.log (Real.log q)) :=
          Real.log_le_log (one_div_pos.mpr hδ_pos) h1d_le
      _ = Real.log (2 / Real.log (Real.log 3)) + Real.log (Real.log (Real.log q)) :=
          Real.log_mul (div_pos two_pos log_log_three_pos).ne' hlog_log_q_pos.ne'
      _ = Real.log (Real.log (Real.log q)) + Real.log (2 / Real.log (Real.log 3)) := add_comm _ _
  have h1_mem : (1 : ℂ) ∈ ball (2 : ℂ) (3 / 2) := by
    rw [mem_ball, Complex.dist_eq]; norm_num
  refine ⟨logL 1, h_exp 1 h1_mem, ?_⟩
  calc ‖logL 1‖
      = ‖logL (1 + δ : ℝ) - (logL (1 + δ : ℝ) - logL (1 : ℝ))‖ := by norm_cast; ring_nf
    _ ≤ ‖logL (1 + δ : ℝ)‖ + ‖logL (1 + δ : ℝ) - logL (1 : ℝ)‖ := norm_sub_le _ _
    _ ≤ (Real.log (1 / δ) + C_Mertens + 2 * C_primes2) + C_dlog * C_exp := by linarith
    _ ≤ Real.log (Real.log (Real.log q)) + C_total := by dsimp [C_total]; linarith

/-- **Littlewood (1928) Upper Bound on `|L(1, χ)|` under GRH**:
there exists an absolute effective constant `C₂ > 0` such that for every modulus `q ≥ 3` and
every nontrivial Dirichlet character `χ : DirichletCharacter ℂ q` (in particular, every primitive
character mod `q ≥ 3`),
`‖DirichletCharacter.LFunction χ 1‖ ≤ C₂ * Real.log (Real.log q)`. -/
theorem littlewood_upper_bound (hGRH : GRH) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ‖DirichletCharacter.LFunction χ 1‖ ≤ C₂ * Real.log (Real.log q) := by
  refine ⟨Real.exp C_total, Real.exp_pos _, fun q _ hq χ hχ => ?_⟩
  obtain ⟨z, hz_exp, hz_norm⟩ := exists_log_LFunction_one_norm_le hGRH hq hχ
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_q_gt_one : 1 < Real.log q := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hq_real)
  have hlog_log_q_pos : 0 < Real.log (Real.log q) := Real.log_pos hlog_q_gt_one
  rw [← hz_exp, Complex.norm_exp]
  have hre : z.re ≤ Real.log (Real.log (Real.log q)) + C_total :=
    (Complex.re_le_norm z).trans hz_norm
  calc Real.exp z.re
      ≤ Real.exp (Real.log (Real.log (Real.log q)) + C_total) := Real.exp_le_exp.mpr hre
    _ = Real.exp (Real.log (Real.log (Real.log q))) * Real.exp C_total := Real.exp_add _ _
    _ = Real.exp C_total * Real.log (Real.log q) := by
        rw [Real.exp_log hlog_log_q_pos, mul_comm]

/-- **Littlewood (1928) Lower Bound on `|L(1, χ)|` under GRH**:
there exists an absolute effective constant `C₁ > 0` such that for every modulus `q ≥ 3` and
every nontrivial Dirichlet character `χ : DirichletCharacter ℂ q` (in particular, every primitive
character mod `q ≥ 3`),
`C₁ / Real.log (Real.log q) ≤ ‖DirichletCharacter.LFunction χ 1‖`. -/
theorem littlewood_lower_bound (hGRH : GRH) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        C₁ / Real.log (Real.log q) ≤ ‖DirichletCharacter.LFunction χ 1‖ := by
  refine ⟨Real.exp (-C_total), Real.exp_pos _, fun q _ hq χ hχ => ?_⟩
  obtain ⟨z, hz_exp, hz_norm⟩ := exists_log_LFunction_one_norm_le hGRH hq hχ
  have hq_real : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_q_gt_one : 1 < Real.log q := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hq_real)
  have hlog_log_q_pos : 0 < Real.log (Real.log q) := Real.log_pos hlog_q_gt_one
  rw [← hz_exp, Complex.norm_exp]
  have hre : -(Real.log (Real.log (Real.log q)) + C_total) ≤ z.re := by
    have := (Complex.abs_re_le_norm z).trans hz_norm
    linarith [(abs_le.mp this).1]
  calc Real.exp (-C_total) / Real.log (Real.log q)
      = (Real.log (Real.log q))⁻¹ * Real.exp (-C_total) := by ring
    _ = (Real.exp (Real.log (Real.log (Real.log q))))⁻¹ * Real.exp (-C_total) := by
        rw [Real.exp_log hlog_log_q_pos]
    _ = Real.exp (-Real.log (Real.log (Real.log q))) * Real.exp (-C_total) := by
        rw [← Real.exp_neg]
    _ = Real.exp (-(Real.log (Real.log (Real.log q)) + C_total)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp z.re := Real.exp_le_exp.mpr hre

/-- Primitive-character version of Littlewood's upper and lower bounds on `|L(1, χ)|` under GRH. -/
theorem littlewood_primitive_bounds (hGRH : GRH) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
        C₁ / Real.log (Real.log q) ≤ ‖DirichletCharacter.LFunction χ 1‖ ∧
        ‖DirichletCharacter.LFunction χ 1‖ ≤ C₂ * Real.log (Real.log q) := by
  obtain ⟨C₁, hC₁, hl⟩ := littlewood_lower_bound hGRH
  obtain ⟨C₂, hC₂, hu⟩ := littlewood_upper_bound hGRH
  refine ⟨C₁, C₂, hC₁, hC₂, fun q _ hq χ hprim => ?_⟩
  have hne : χ ≠ 1 := by
    intro h1
    rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at hprim
    omega
  exact ⟨hl q hq χ hne, hu q hq χ hne⟩

/-! ## Section 7: Imaginary Quadratic Fields, Quadratic Characters, and Dedekind Zeta Factorization -/

open scoped NumberTheorySymbols NumberField Polynomial
open NumberField.InfinitePlace

section ImaginaryQuadraticStructure

/-- For an imaginary quadratic field (`finrank ℚ K = 2`, `discr K < 0`), there is `1` complex
infinite place and `0` real infinite places. -/
private lemma imagQuad_places {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K < 0) :
    nrComplexPlaces K = 1 ∧ nrRealPlaces K = 0 := by
  have hsign := NumberField.sign_discr K
  rw [Int.sign_eq_neg_one_of_neg hdiscr] at hsign
  have hne0 : nrComplexPlaces K ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hsign
    norm_num at hsign
  have hrank := card_add_two_mul_card_eq_rank K
  rw [hdeg] at hrank
  omega

/-- The regulator of an imaginary quadratic field is `1`. -/
private lemma imagQuad_regulator_eq_one {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K < 0) :
    NumberField.Units.regulator K = 1 := by
  classical
  obtain ⟨hc, hr⟩ := imagQuad_places hdeg hdiscr
  have hrank : NumberField.Units.rank K = 0 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, hr, hc]
  have hEmptyFin : IsEmpty (Fin (NumberField.Units.rank K)) := by
    rw [hrank]; infer_instance
  have hEmptyW : IsEmpty {w : NumberField.InfinitePlace K // w ≠ NumberField.Units.dirichletUnitTheorem.w₀} :=
    (NumberField.Units.equivFinRank K).symm.isEmpty
  rw [NumberField.Units.regulator_eq_det', Matrix.det_isEmpty, abs_one]

/-- Every number field has torsion order at least `2` (since `-1` is a root of unity). -/
private lemma two_le_torsionOrder (K : Type*) [Field K] [NumberField K] :
    2 ≤ NumberField.Units.torsionOrder K := by
  have heven := NumberField.Units.even_torsionOrder K
  have hpos := NumberField.Units.torsionOrder_pos K
  obtain ⟨k, hk⟩ := heven
  omega

private lemma quad_basis_discr {A : Type*} [CommRing A]
    (B : Module.Basis (Fin 2) ℤ A) {a b : ℤ} {θ : A}
    (h0 : B 0 = 1) (h1 : B 1 = θ)
    (hsq : θ * θ = algebraMap ℤ A a + b • θ) :
    Algebra.discr ℤ B = QuadraticAlgebra.discr a b := by
  have htrace1 : Algebra.trace ℤ A 1 = 2 := by
    simpa using Algebra.trace_algebraMap_of_basis B 1
  have htraceθ : Algebra.trace ℤ A θ = b := by
    rw [Algebra.trace_eq_matrix_trace B, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change (B.repr (θ * B 0)) 0 + (B.repr (θ * B 1)) 1 = b
    have h00 : (B.repr (θ * B 0)) 0 = 0 := by
      rw [h0, mul_one, ← h1, B.repr_self]
      simp
    have h11 : (B.repr (θ * B 1)) 1 = b := by
      rw [h1, hsq, map_add, Algebra.algebraMap_eq_smul_one, map_zsmul, map_zsmul,
        ← h0, ← h1, B.repr_self, B.repr_self]
      simp
    rw [h00, h11, zero_add]
  have htraceθ2 : Algebra.trace ℤ A (θ * θ) = 2 * a + b ^ 2 := by
    rw [hsq, map_add, Algebra.algebraMap_eq_smul_one, map_zsmul, map_zsmul,
      htrace1, htraceθ, smul_eq_mul, smul_eq_mul]
    ring
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h0, h1, mul_one, one_mul,
    htrace1, htraceθ, htraceθ2, QuadraticAlgebra.discr_def]
  ring

/-- Every quadratic number field has an integral power basis `![1, θ]` of `𝓞 K`, giving
`NumberField.discr K = QuadraticAlgebra.discr a b` and `Int.IsFundamentalDiscr (NumberField.discr K)`. -/
private lemma imagQuad_exists_integral_basis {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ (a b : ℤ) (θ : 𝓞 K),
      θ * θ = algebraMap ℤ (𝓞 K) a + b • θ ∧
      (∀ c : ℤ, θ + algebraMap ℤ (𝓞 K) c ≠ 0) ∧
      Algebra.adjoin ℤ {θ} = ⊤ ∧
      NumberField.discr K = QuadraticAlgebra.discr a b ∧
      Int.IsFundamentalDiscr (NumberField.discr K) := by
  let B₀ := NumberField.RingOfIntegers.basis K
  have hcardB₀ : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_basis B₀, NumberField.RingOfIntegers.rank, hdeg]
  let B : Module.Basis (Fin 2) ℤ (𝓞 K) := B₀.reindex (Fintype.equivFinOfCardEq hcardB₀)
  let c₀ : ℤ := B.repr 1 0
  let c₁ : ℤ := B.repr 1 1
  have h1_eq : (1 : 𝓞 K) = c₀ • B 0 + c₁ • B 1 := by
    simpa [c₀, c₁, Fin.sum_univ_two] using (B.sum_repr 1).symm
  have hgcd : Int.gcd c₀ c₁ = 1 := by
    let g : ℕ := Int.gcd c₀ c₁
    have hg0 : g ≠ 0 := by
      intro h0
      have hc0 : c₀ = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
      have hc1 : c₁ = 0 := Int.gcd_eq_zero_iff.mp h0 |>.2
      rw [hc0, hc1, zero_smul, zero_smul, add_zero] at h1_eq
      exact one_ne_zero h1_eq
    obtain ⟨d₀, hd₀⟩ := Int.gcd_dvd_left c₀ c₁
    obtain ⟨d₁, hd₁⟩ := Int.gcd_dvd_right c₀ c₁
    let y : 𝓞 K := d₀ • B 0 + d₁ • B 1
    have hgy : (g : ℤ) • y = 1 := by
      calc (g : ℤ) • y
          = ((g : ℤ) * d₀) • B 0 + ((g : ℤ) * d₁) • B 1 := by
            simp only [y, smul_add, smul_smul]
        _ = c₀ • B 0 + c₁ • B 1 := by rw [← hd₀, ← hd₁]
        _ = 1 := h1_eq.symm
    have hy_eq : (y : K) = algebraMap ℚ K ((g : ℚ)⁻¹) := by
      have hgq : (g : K) ≠ 0 := Nat.cast_ne_zero.mpr hg0
      apply mul_left_cancel₀ hgq
      have h1K : ((g : ℤ) : K) * (y : K) = 1 := by
        have := congr_arg (algebraMap (𝓞 K) K) hgy
        simpa [Algebra.smul_def, map_one] using this
      calc (g : K) * (y : K) = ((g : ℤ) : K) * (y : K) := by norm_cast
        _ = 1 := h1K
        _ = algebraMap ℚ K ((g : ℚ) * (g : ℚ)⁻¹) := by
            rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hg0), map_one]
        _ = (g : K) * algebraMap ℚ K ((g : ℚ)⁻¹) := by
            rw [map_mul, map_natCast]
    have hint_inv : IsIntegral ℤ ((g : ℚ)⁻¹) := by
      rw [← isIntegral_algebraMap_iff (A := ℚ) (B := K), ← hy_eq]
      exact y.2
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_inv
    have hrg : r * (g : ℤ) = 1 := by
      apply (Int.cast_injective (α := ℚ))
      push_cast
      rw [eq_intCast] at hr
      rw [hr, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hg0)]
    have hg1 : ((g : ℤ)).natAbs = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hrg with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    simpa [g] using hg1
  have hbez : (1 : ℤ) = c₀ * Int.gcdA c₀ c₁ + c₁ * Int.gcdB c₀ c₁ := by
    have h := Int.gcd_eq_gcd_ab c₀ c₁
    rw [hgcd] at h
    exact mod_cast h
  let u : ℤ := Int.gcdA c₀ c₁
  let v : ℤ := Int.gcdB c₀ c₁
  have huv : c₀ * u + c₁ * v = 1 := hbez.symm
  let θ : 𝓞 K := (-v) • B 0 + u • B 1
  have hB0 : B 0 = u • (1 : 𝓞 K) - c₁ • θ := by
    rw [h1_eq]
    dsimp [θ]
    have hz : c₁ * u - u * c₁ = 0 := by ring
    calc B 0 = (c₀ * u + c₁ * v) • B 0 + (c₁ * u - u * c₁) • B 1 := by
          rw [huv, hz, one_smul, zero_smul, add_zero]
      _ = u • (c₀ • B 0 + c₁ • B 1) - c₁ • ((-v) • B 0 + u • B 1) := by
          module
  have hB1 : B 1 = v • (1 : 𝓞 K) + c₀ • θ := by
    rw [h1_eq]
    dsimp [θ]
    have hz : c₀ * v - v * c₀ = 0 := by ring
    calc B 1 = (c₀ * v - v * c₀) • B 0 + (c₀ * u + c₁ * v) • B 1 := by
          rw [huv, hz, one_smul, zero_smul, zero_add]
      _ = v • (c₀ • B 0 + c₁ • B 1) + c₀ • ((-v) • B 0 + u • B 1) := by
          module
  have hli : LinearIndependent ℤ ![1, θ] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα i
    have hlin : (α 0 * c₀ - α 1 * v) • B 0 + (α 0 * c₁ + α 1 * u) • B 1 = 0 := by
      have hsum : α 0 • (1 : 𝓞 K) + α 1 • θ = 0 := by
        simpa [Fin.sum_univ_two] using hα
      rw [h1_eq] at hsum
      dsimp [θ] at hsum
      convert hsum using 1
      module
    have hc := (Fintype.linearIndependent_iff.mp B.linearIndependent)
      ![α 0 * c₀ - α 1 * v, α 0 * c₁ + α 1 * u] (by simpa [Fin.sum_univ_two] using hlin)
    have h0' : α 0 * c₀ - α 1 * v = 0 := hc 0
    have h1' : α 0 * c₁ + α 1 * u = 0 := hc 1
    fin_cases i
    · have : α 0 = (α 0 * c₀ - α 1 * v) * u + (α 0 * c₁ + α 1 * u) * v := by
        calc α 0 = α 0 * (c₀ * u + c₁ * v) := by rw [huv, mul_one]
          _ = (α 0 * c₀ - α 1 * v) * u + (α 0 * c₁ + α 1 * u) * v := by ring
      rw [h0', h1'] at this
      simpa using this
    · have : α 1 = (α 0 * c₁ + α 1 * u) * c₀ - (α 0 * c₀ - α 1 * v) * c₁ := by
        calc α 1 = α 1 * (c₀ * u + c₁ * v) := by rw [huv, mul_one]
          _ = (α 0 * c₁ + α 1 * u) * c₀ - (α 0 * c₀ - α 1 * v) * c₁ := by ring
      rw [h0', h1'] at this
      simpa using this
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range ![1, θ]) := by
    rw [← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1_mem : (1 : 𝓞 K) ∈ Submodule.span ℤ (Set.range ![1, θ]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hθ_mem : θ ∈ Submodule.span ℤ (Set.range ![1, θ]) :=
      Submodule.subset_span ⟨1, rfl⟩
    fin_cases i
    · dsimp; rw [hB0]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h1_mem) (Submodule.smul_mem _ _ hθ_mem)
    · dsimp; rw [hB1]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1_mem) (Submodule.smul_mem _ _ hθ_mem)
  let B₁ : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.mk hli hspan
  have hB₁0 : B₁ 0 = 1 := Module.Basis.mk_apply hli hspan 0
  have hB₁1 : B₁ 1 = θ := Module.Basis.mk_apply hli hspan 1
  let a : ℤ := B₁.repr (θ * θ) 0
  let b : ℤ := B₁.repr (θ * θ) 1
  have hθ_sq : θ * θ = algebraMap ℤ (𝓞 K) a + b • θ := by
    have hs := (B₁.sum_repr (θ * θ)).symm
    rw [Fin.sum_univ_two, hB₁0, hB₁1] at hs
    simpa [a, b, Algebra.algebraMap_eq_smul_one] using hs
  have hadj : Algebra.adjoin ℤ {θ} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← B₁.sum_repr x, Fin.sum_univ_two, hB₁0, hB₁1]
    exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Algebra.adjoin ℤ {θ}).one_mem _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
  have hθ_not_int : ∀ c : ℤ, θ + algebraMap ℤ (𝓞 K) c ≠ 0 := by
    intro c hc
    have hsum : c • B₁ 0 + (1 : ℤ) • B₁ 1 = 0 := by
      rw [hB₁0, hB₁1, one_smul, ← Algebra.algebraMap_eq_smul_one, add_comm]
      exact hc
    have hc1 := (Fintype.linearIndependent_iff.mp B₁.linearIndependent) ![c, 1]
      (by simpa [Fin.sum_univ_two] using hsum) 1
    norm_num at hc1
  have hdiscr_eq : NumberField.discr K = QuadraticAlgebra.discr a b := by
    rw [← NumberField.discr_eq_discr K B₁]
    exact quad_basis_discr B₁ hB₁0 hB₁1 hθ_sq
  have hfund : Int.IsFundamentalDiscr (NumberField.discr K) := by
    rw [hdiscr_eq, ← QuadraticAlgebra.Int.isIntegralClosure_iff, isIntegralClosure_iff]
    let φO : QuadraticAlgebra ℤ a b →ₐ[ℤ] 𝓞 K :=
      QuadraticAlgebra.lift ⟨θ, by simpa [Algebra.algebraMap_eq_smul_one] using hθ_sq⟩
    let hθK_sq : (θ : K) * (θ : K) = (a : ℚ) • (1 : K) + (b : ℚ) • (θ : K) := by
      have := congr_arg (algebraMap (𝓞 K) K) hθ_sq
      simpa [Algebra.smul_def, map_add, map_mul, map_zsmul, map_one] using this
    let φK : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨(θ : K), hθK_sq⟩
    let BK : Module.Basis (Fin 2) ℚ K := B₁.localizationLocalization ℚ (nonZeroDivisors ℤ) K
    have hB₁_K : LinearIndependent ℚ ![((B₁ 0 : 𝓞 K) : K), ((B₁ 1 : 𝓞 K) : K)] := by
      convert BK.linearIndependent
      ext i
      fin_cases i <;> simp [BK, Module.Basis.localizationLocalization_apply]
    have hφK_bij : Function.Bijective φK := by
      refine ⟨(QuadraticAlgebra.lift_injective_iff _).mpr ?_,
        (QuadraticAlgebra.lift_surjective_iff _).mpr ?_⟩
      · simpa [hB₁0, hB₁1] using hB₁_K
      · rw [eq_top_iff]
        intro x _
        rw [← BK.sum_repr x, Fin.sum_univ_two]
        have hBK0 : BK 0 = (1 : K) := by
          simp [BK, Module.Basis.localizationLocalization_apply, hB₁0]
        have hBK1 : BK 1 = (θ : K) := by
          simp [BK, Module.Basis.localizationLocalization_apply, hB₁1]
        rw [hBK0, hBK1]
        exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Algebra.adjoin ℚ {(θ : K)}).one_mem _)
          (Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _)
    let eK : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) ≃ₐ[ℚ] K := AlgEquiv.ofBijective φK hφK_bij
    have hcompat : ∀ u : QuadraticAlgebra ℤ a b,
        eK (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) u) =
          (φO u : K) := by
      intro u
      change φK (algebraMap (QuadraticAlgebra ℤ a b) (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) u) =
        (φO u : K)
      calc φK ⟨u.re, u.im⟩
          = (u.re : ℚ) • (1 : K) + (u.im : ℚ) • (θ : K) := rfl
        _ = ((u.re • (1 : 𝓞 K) + u.im • θ : 𝓞 K) : K) := by
            simp [Algebra.smul_def]
        _ = (φO u : K) := rfl
    intro z
    constructor
    · intro hz
      have hzK : IsIntegral ℤ (eK z) := hz.map (eK.toAlgHom.restrictScalars ℤ)
      let w : 𝓞 K := ⟨eK z, hzK⟩
      have hw : (w : K) = eK z := rfl
      have hφO_surj : Function.Surjective φO := by
        intro y
        refine ⟨⟨B₁.repr y 0, B₁.repr y 1⟩, ?_⟩
        have hs := (B₁.sum_repr y).symm
        rw [Fin.sum_univ_two, hB₁0, hB₁1] at hs
        exact hs.symm
      obtain ⟨u, hu⟩ := hφO_surj w
      refine ⟨u, eK.injective ?_⟩
      rw [hcompat u, hu, hw]
    · rintro ⟨u, rfl⟩
      have hOK : IsIntegral ℤ ((φO u : 𝓞 K) : K) := (φO u).2
      rw [← hcompat u] at hOK
      simpa using hOK.map (eK.symm.toAlgHom.restrictScalars ℤ)
  exact ⟨a, b, θ, hθ_sq, hθ_not_int, hadj, hdiscr_eq, hfund⟩

/-- The discriminant of any quadratic number field is a fundamental discriminant. -/
theorem imagQuad_discr_isFundamental {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    Int.IsFundamentalDiscr (NumberField.discr K) :=
  (imagQuad_exists_integral_basis hdeg).choose_spec.choose_spec.choose_spec.2.2.2.2

/-- Minimal polynomial of the canonical integral generator `θ` over `ℤ`. -/
private lemma minpoly_imagQuad_gen {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} {θ : 𝓞 K}
    (hθ_sq : θ * θ = algebraMap ℤ (𝓞 K) a + b • θ)
    (hθ_not_int : ∀ c : ℤ, θ + algebraMap ℤ (𝓞 K) c ≠ 0) :
    minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C a := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C a
  have hP_monic : P.Monic := by
    dsimp [P]
    monicity!
  have hP_deg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
  have hP_eval : Polynomial.aeval θ P = 0 := by
    dsimp [P]
    rw [Polynomial.aeval_sub, Polynomial.aeval_sub, Polynomial.aeval_X_pow,
      Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      sq, hθ_sq, algebraMap_int_eq, eq_intCast]
    simp [zsmul_eq_mul]
  have hdvd : minpoly ℤ θ ∣ P := minpoly.isIntegrallyClosed_dvd θ.isIntegral hP_eval
  have hm_monic : (minpoly ℤ θ).Monic := minpoly.monic θ.isIntegral
  have hm_deg_le : (minpoly ℤ θ).natDegree ≤ 2 :=
    hP_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hP_monic.ne_zero
  have hm_deg_pos : 0 < (minpoly ℤ θ).natDegree :=
    minpoly.natDegree_pos θ.isIntegral
  have hm_deg_ne1 : (minpoly ℤ θ).natDegree ≠ 1 := by
    intro h1
    have hlin : minpoly ℤ θ = Polynomial.X + Polynomial.C ((minpoly ℤ θ).coeff 0) := by
      have hdeg1 : (minpoly ℤ θ).degree = 1 := by
        rw [Polynomial.degree_eq_natDegree hm_monic.ne_zero, h1]; rfl
      have h := Polynomial.eq_X_add_C_of_degree_eq_one hdeg1
      rw [show (minpoly ℤ θ).leadingCoeff = 1 from hm_monic, Polynomial.C_1, one_mul] at h
      exact h
    have hev := minpoly.aeval ℤ θ
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    exact hθ_not_int _ hev
  have hm_deg : (minpoly ℤ θ).natDegree = 2 := by omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm_monic hP_monic hdvd
    (by rw [hP_deg, hm_deg])).symm

end ImaginaryQuadraticStructure

section QuadCharacter

/-- Integer-valued Kronecker character `x ↦ χ_{-D}(x)` for positive fundamental discriminant `-D`. -/
def quadCharInt (D : ℕ) (x : ℤ) : ℤ :=
  if D % 4 = 3 then J(x | D)
  else if (D / 4) % 4 = 1 then ZMod.χ₄ x * J(x | D / 4)
  else if (D / 8) % 4 = 1 then ZMod.χ₈' x * J(x | D / 8)
  else ZMod.χ₈ x * J(x | D / 8)

private lemma quadCharInt_one (D : ℕ) : quadCharInt D 1 = 1 := by
  unfold quadCharInt
  split_ifs <;> simp

private lemma quadCharInt_mul (D : ℕ) (x y : ℤ) :
    quadCharInt D (x * y) = quadCharInt D x * quadCharInt D y := by
  unfold quadCharInt
  split_ifs <;> simp only [Int.cast_mul, map_mul, jacobiSym.mul_left] <;> ring

private lemma quadCharInt_mod {D : ℕ} (hfund : Int.IsFundamentalDiscr (-(D : ℤ))) (x : ℤ) :
    quadCharInt D (x % (D : ℤ)) = quadCharInt D x := by
  have he4 := hfund.emod_four_eq_zero_or_one
  have hD4 : D % 4 = 0 ∨ D % 4 = 3 := by omega
  unfold quadCharInt
  split_ifs with h1 h2 h3
  · exact (jacobiSym.mod_left x D).symm
  · have h4 : (4 : ℤ) ∣ D := by omega
    have hm : (D / 4 : ℕ) ∣ D := by
      have : D = 4 * (D / 4) := by omega
      exact ⟨4, by linarith⟩
    have hχ4 : ZMod.χ₄ (x % (D : ℤ)) = ZMod.χ₄ x := by
      rw [ZMod.χ₄_int_mod_four, Int.emod_emod_of_dvd x h4, ← ZMod.χ₄_int_mod_four]
    have hJ : J(x % (D : ℤ) | D / 4) = J(x | D / 4) := by
      rw [jacobiSym.mod_left (x % (D : ℤ)),
        Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr hm), ← jacobiSym.mod_left]
    rw [hχ4, hJ]
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have h8 : (8 : ℤ) ∣ D := by omega
    have hm : (D / 8 : ℕ) ∣ D := by
      have : D = 8 * (D / 8) := by omega
      exact ⟨8, by linarith⟩
    have hχ8' : ZMod.χ₈' (x % (D : ℤ)) = ZMod.χ₈' x := by
      have hcoe : ((x % (D : ℤ) : ℤ) : ZMod 8) = (x : ZMod 8) := by
        rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]
        exact Int.emod_emod_of_dvd x (by exact_mod_cast h8)
      rw [hcoe]
    have hJ : J(x % (D : ℤ) | D / 8) = J(x | D / 8) := by
      rw [jacobiSym.mod_left (x % (D : ℤ)),
        Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr hm), ← jacobiSym.mod_left]
    rw [hχ8', hJ]
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have h8 : (8 : ℤ) ∣ D := by omega
    have hm : (D / 8 : ℕ) ∣ D := by
      have : D = 8 * (D / 8) := by omega
      exact ⟨8, by linarith⟩
    have hχ8 : ZMod.χ₈ (x % (D : ℤ)) = ZMod.χ₈ x := by
      rw [ZMod.χ₈_int_mod_eight, Int.emod_emod_of_dvd x h8, ← ZMod.χ₈_int_mod_eight]
    have hJ : J(x % (D : ℤ) | D / 8) = J(x | D / 8) := by
      rw [jacobiSym.mod_left (x % (D : ℤ)),
        Int.emod_emod_of_dvd x (Int.natCast_dvd_natCast.mpr hm), ← jacobiSym.mod_left]
    rw [hχ8, hJ]

private lemma quadCharInt_nonunit {D : ℕ} (hD : 0 < D)
    (hfund : Int.IsFundamentalDiscr (-(D : ℤ)))
    {a : ZMod D} (ha : ¬ IsUnit a) :
    quadCharInt D (a.val : ℤ) = 0 := by
  have : NeZero D := ⟨hD.ne'⟩
  have hnc : ¬ Nat.Coprime a.val D := by
    intro hcop
    exact ha (by simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val D).mpr hcop)
  have he4 := hfund.emod_four_eq_zero_or_one
  have hD4 : D % 4 = 0 ∨ D % 4 = 3 := by omega
  unfold quadCharInt
  split_ifs with h1 h2 h3
  · have hng : Int.gcd (a.val : ℤ) D ≠ 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hnc
    exact (jacobiSym.eq_zero_iff_not_coprime).mpr hng
  · have hD_eq : D = 4 * (D / 4) := by omega
    have hnc' : ¬ Nat.Coprime a.val (4 * (D / 4)) := hD_eq ▸ hnc
    rw [Nat.coprime_mul_iff_right] at hnc'
    rcases not_and_or.mp hnc' with hc4 | hcm
    · have h2dvd : a.val % 2 = 0 := by
        by_contra hodd
        have hc2 : Nat.Coprime a.val 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
        exact hc4 (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact hc2.pow_right 2)
      have hχ0 : ZMod.χ₄ (a.val : ℤ) = 0 := by
        rw [ZMod.χ₄_int_mod_four]
        rcases (by omega : (a.val : ℤ) % 4 = 0 ∨ (a.val : ℤ) % 4 = 2) with h | h <;>
          rw [h] <;> decide
      rw [hχ0, zero_mul]
    · have : NeZero (D / 4) := ⟨by omega⟩
      have hng : Int.gcd (a.val : ℤ) (D / 4) ≠ 1 := by
        rw [show (D : ℤ) / 4 = ((D / 4 : ℕ) : ℤ) by omega, Int.gcd_natCast_natCast]
        exact hcm
      rw [(jacobiSym.eq_zero_iff_not_coprime).mpr hng, mul_zero]
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have hD_eq : D = 8 * (D / 8) := by omega
    have hnc' : ¬ Nat.Coprime a.val (8 * (D / 8)) := hD_eq ▸ hnc
    rw [Nat.coprime_mul_iff_right] at hnc'
    rcases not_and_or.mp hnc' with hc8 | hcm
    · have h2dvd : a.val % 2 = 0 := by
        by_contra hodd
        have hc2 : Nat.Coprime a.val 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
        exact hc8 (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact hc2.pow_right 3)
      have hχ0 : ZMod.χ₈' (a.val : ℤ) = 0 := by
        have hcoe : ((a.val : ℤ) : ZMod 8) = (((a.val : ℤ) % 8 : ℤ) : ZMod 8) := by
          rw [ZMod.intCast_eq_intCast_iff, Int.ModEq]
          omega
        rw [hcoe]
        rcases (by omega : (a.val : ℤ) % 8 = 0 ∨ (a.val : ℤ) % 8 = 2 ∨
            (a.val : ℤ) % 8 = 4 ∨ (a.val : ℤ) % 8 = 6) with h | h | h | h <;>
          rw [h] <;> decide
      rw [hχ0, zero_mul]
    · have : NeZero (D / 8) := ⟨by omega⟩
      have hng : Int.gcd (a.val : ℤ) (D / 8) ≠ 1 := by
        rw [show (D : ℤ) / 8 = ((D / 8 : ℕ) : ℤ) by omega, Int.gcd_natCast_natCast]
        exact hcm
      rw [(jacobiSym.eq_zero_iff_not_coprime).mpr hng, mul_zero]
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have hD_eq : D = 8 * (D / 8) := by omega
    have hnc' : ¬ Nat.Coprime a.val (8 * (D / 8)) := hD_eq ▸ hnc
    rw [Nat.coprime_mul_iff_right] at hnc'
    rcases not_and_or.mp hnc' with hc8 | hcm
    · have h2dvd : a.val % 2 = 0 := by
        by_contra hodd
        have hc2 : Nat.Coprime a.val 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
        exact hc8 (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact hc2.pow_right 3)
      have hχ0 : ZMod.χ₈ (a.val : ℤ) = 0 := by
        rw [ZMod.χ₈_int_mod_eight]
        rcases (by omega : (a.val : ℤ) % 8 = 0 ∨ (a.val : ℤ) % 8 = 2 ∨
            (a.val : ℤ) % 8 = 4 ∨ (a.val : ℤ) % 8 = 6) with h | h | h | h <;>
          rw [h] <;> decide
      rw [hχ0, zero_mul]
    · have : NeZero (D / 8) := ⟨by omega⟩
      have hng : Int.gcd (a.val : ℤ) (D / 8) ≠ 1 := by
        rw [show (D : ℤ) / 8 = ((D / 8 : ℕ) : ℤ) by omega, Int.gcd_natCast_natCast]
        exact hcm
      rw [(jacobiSym.eq_zero_iff_not_coprime).mpr hng, mul_zero]

/-- The quadratic Dirichlet character `χ_{-D} : DirichletCharacter ℂ D` attached to a positive
fundamental negative discriminant `-D`. -/
def quadChar {D : ℕ} (hD : 0 < D) (hfund : Int.IsFundamentalDiscr (-(D : ℤ))) :
    DirichletCharacter ℂ D where
  toFun a := (quadCharInt D (a.val : ℤ) : ℂ)
  map_one' := by
    have : NeZero D := ⟨hD.ne'⟩
    have h1 : ((1 : ZMod D).val : ℤ) % (D : ℤ) = 1 % (D : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff', Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
    rw [← quadCharInt_mod hfund, h1, quadCharInt_mod hfund, quadCharInt_one]
    simp
  map_mul' a b := by
    have : NeZero D := ⟨hD.ne'⟩
    have hm : ((a * b : ZMod D).val : ℤ) % (D : ℤ) = ((a.val : ℤ) * (b.val : ℤ)) % (D : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff', Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    rw [← quadCharInt_mod hfund, hm, quadCharInt_mod hfund, quadCharInt_mul]
    simp
  map_nonunit' a ha := by
    rw [quadCharInt_nonunit hD hfund ha, Int.cast_zero]

private lemma quadChar_intCast {D : ℕ} (hD : 0 < D) (hfund : Int.IsFundamentalDiscr (-(D : ℤ)))
    (x : ℤ) :
    quadChar hD hfund (x : ZMod D) = (quadCharInt D x : ℂ) := by
  have : NeZero D := ⟨hD.ne'⟩
  change (quadCharInt D (((x : ZMod D).val : ℤ)) : ℂ) = _
  have hm : (((x : ZMod D).val : ℤ)) % (D : ℤ) = x % (D : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff', Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← quadCharInt_mod hfund (((x : ZMod D).val : ℤ)), hm, quadCharInt_mod hfund]

private lemma quadChar_natCast {D : ℕ} (hD : 0 < D) (hfund : Int.IsFundamentalDiscr (-(D : ℤ)))
    (n : ℕ) :
    quadChar hD hfund (n : ZMod D) = (quadCharInt D (n : ℤ) : ℂ) := by
  simpa using quadChar_intCast hD hfund (n : ℤ)

private lemma quadChar_neg_one {D : ℕ} (hD : 0 < D) (hfund : Int.IsFundamentalDiscr (-(D : ℤ))) :
    quadChar hD hfund (-1 : ZMod D) = -1 := by
  have hm := hfund.emod_four_eq_zero_or_one
  rw [show (-1 : ZMod D) = ((-1 : ℤ) : ZMod D) by simp, quadChar_intCast hD hfund]
  suffices h : quadCharInt D (-1) = -1 by rw [h]; norm_num
  unfold quadCharInt
  split_ifs with h1 h2 h3
  · rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four h1]
  · rw [ZMod.χ₄_int_three_mod_four (by norm_num),
      jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four h2]
    norm_num
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have hm8_odd : _root_.Odd (D / 8) := Nat.odd_iff.mpr (by omega)
    rw [show ZMod.χ₈' (-1 : ℤ) = -1 by decide, jacobiSym.at_neg_one hm8_odd,
      ZMod.χ₄_nat_one_mod_four h3]
    norm_num
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have hm8_3 : (D / 8) % 4 = 3 := by omega
    have hm8_odd : _root_.Odd (D / 8) := Nat.odd_iff.mpr (by omega)
    rw [show ZMod.χ₈ (-1 : ℤ) = 1 by decide, jacobiSym.at_neg_one hm8_odd,
      ZMod.χ₄_nat_three_mod_four hm8_3]
    norm_num

private lemma quadChar_ne_one {D : ℕ} (hD3 : 3 ≤ D) (hfund : Int.IsFundamentalDiscr (-(D : ℤ))) :
    quadChar (by omega : 0 < D) hfund ≠ 1 := by
  intro h1
  have hneg := quadChar_neg_one (by omega : 0 < D) hfund
  rw [h1] at hneg
  have hu : IsUnit (-1 : ZMod D) := isUnit_one.neg
  rw [MulChar.one_apply hu] at hneg
  norm_num at hneg

private lemma quadCharInt_prime_odd {D : ℕ} (_hD : 0 < D) (hfund : Int.IsFundamentalDiscr (-(D : ℤ)))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    quadCharInt D (p : ℤ) = J(-(D : ℤ) | p) := by
  have hp_odd : _root_.Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have hm := hfund.emod_four_eq_zero_or_one
  have hD4 : D % 4 = 0 ∨ D % 4 = 3 := by omega
  unfold quadCharInt
  split_ifs with h1 h2 h3
  · have hD_odd : _root_.Odd D := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.neg (D : ℤ) hp_odd]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp_odd) with hp1 | hp3
    · rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four hp1 hD_odd]
    · rw [ZMod.χ₄_nat_three_mod_four hp3,
        jacobiSym.quadratic_reciprocity_three_mod_four hp3 h1]
      ring
  · have hm4 : D = 4 * (D / 4) := by omega
    have hm_odd : _root_.Odd (D / 4) := Nat.odd_iff.mpr (by omega)
    calc ZMod.χ₄ (p : ℤ) * J((p : ℤ) | D / 4)
        = ZMod.χ₄ (p : ℕ) * J((D / 4 : ℕ) | p) := by
          rw [Int.cast_natCast, jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd h2]
      _ = J(-((D / 4 : ℕ) : ℤ) | p) := (jacobiSym.neg ((D / 4 : ℕ) : ℤ) hp_odd).symm
      _ = J((4 : ℤ) | p) * J(-((D / 4 : ℕ) : ℤ) | p) := by
          rw [jacobiSym.at_four hp_odd, one_mul]
      _ = J(-(D : ℤ) | p) := by
          rw [← jacobiSym.mul_left]
          congr 1
          omega
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have hm8_eq : D = 8 * (D / 8) := by omega
    have hm8_odd : _root_.Odd (D / 8) := Nat.odd_iff.mpr (by omega)
    calc ZMod.χ₈' (p : ℤ) * J((p : ℤ) | D / 8)
        = (ZMod.χ₄ (p : ℤ) * ZMod.χ₈ (p : ℤ)) * J((D / 8 : ℕ) | p) := by
          rw [ZMod.χ₈'_int_eq_χ₄_mul_χ₈, jacobiSym.quadratic_reciprocity_one_mod_four' hp_odd h3]
      _ = ZMod.χ₄ (p : ℕ) * (J((2 : ℤ) | p) * J((D / 8 : ℕ) | p)) := by
          rw [Int.cast_natCast, Int.cast_natCast, ← jacobiSym.at_two hp_odd]; ring
      _ = ZMod.χ₄ (p : ℕ) * J((2 : ℤ) * (D / 8 : ℕ) | p) := by
          rw [← jacobiSym.mul_left]
      _ = J(-((2 : ℤ) * (D / 8 : ℕ)) | p) := (jacobiSym.neg _ hp_odd).symm
      _ = J((4 : ℤ) | p) * J(-((2 : ℤ) * (D / 8 : ℕ)) | p) := by
          rw [jacobiSym.at_four hp_odd, one_mul]
      _ = J(-(D : ℤ) | p) := by
          rw [← jacobiSym.mul_left]
          congr 1
          omega
  · have hm4 : (D / 4) % 4 = 2 := by
      have hfm := Int.isFundamentalDiscr_four_mul.mp (show Int.IsFundamentalDiscr (4 * (-(D / 4 : ℤ))) by
        have : (4 : ℤ) * (-(D / 4 : ℤ)) = -(D : ℤ) := by omega
        rwa [this])
      omega
    have hm8_eq : D = 8 * (D / 8) := by omega
    have hm8_3 : (D / 8) % 4 = 3 := by omega
    have hm8_odd : _root_.Odd (D / 8) := Nat.odd_iff.mpr (by omega)
    have hmid : ZMod.χ₈ (p : ℤ) * J((p : ℤ) | D / 8) =
        ZMod.χ₄ (p : ℕ) * J((2 : ℤ) * (D / 8 : ℕ) | p) := by
      rw [Int.cast_natCast, ← jacobiSym.at_two hp_odd, jacobiSym.mul_left]
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp_odd) with hp1 | hp3
      · rw [ZMod.χ₄_nat_one_mod_four hp1, one_mul,
          jacobiSym.quadratic_reciprocity_one_mod_four hp1 hm8_odd]
      · rw [ZMod.χ₄_nat_three_mod_four hp3,
          jacobiSym.quadratic_reciprocity_three_mod_four hp3 hm8_3]
        ring
    calc ZMod.χ₈ (p : ℤ) * J((p : ℤ) | D / 8)
        = ZMod.χ₄ (p : ℕ) * J((2 : ℤ) * (D / 8 : ℕ) | p) := hmid
      _ = J(-((2 : ℤ) * (D / 8 : ℕ)) | p) := (jacobiSym.neg _ hp_odd).symm
      _ = J((4 : ℤ) | p) * J(-((2 : ℤ) * (D / 8 : ℕ)) | p) := by
          rw [jacobiSym.at_four hp_odd, one_mul]
      _ = J(-(D : ℤ) | p) := by
          rw [← jacobiSym.mul_left]
          congr 1
          omega

private lemma quadCharInt_two {D : ℕ} (_hD : 0 < D) (hfund : Int.IsFundamentalDiscr (-(D : ℤ))) :
    quadCharInt D 2 =
      if D % 4 = 0 then 0 else if D % 8 = 7 then 1 else -1 := by
  have hm := hfund.emod_four_eq_zero_or_one
  have hD4 : D % 4 = 0 ∨ D % 4 = 3 := by omega
  unfold quadCharInt
  split_ifs with h1 h2 h3 h4 h5 <;> try omega
  · have hD_odd : _root_.Odd D := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_two hD_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show D % 2 ≠ 0 by omega, show D % 8 = 1 ∨ D % 8 = 7 from Or.inr h3]
  · have hD_odd : _root_.Odd D := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_two hD_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    have hD8 : D % 8 = 3 := by omega
    simp [show D % 2 ≠ 0 by omega, hD8]
  · rw [show ZMod.χ₄ (2 : ℤ) = 0 by decide, zero_mul]
  · rw [show ZMod.χ₈' (2 : ℤ) = 0 by decide, zero_mul]
  · rw [show ZMod.χ₈ (2 : ℤ) = 0 by decide, zero_mul]

end QuadCharacter

section DedekindZetaFactorization

/-- Number of ideals in `𝓞 K` with absolute norm equal to `n`. -/
private def idealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private lemma idealNormCount_zero (K : Type*) [Field K] [NumberField K] :
    idealNormCount K 0 = 1 := by
  unfold idealNormCount
  have hsub : {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⊥, Ideal.absNorm_bot⟩
      left_inv := fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr hsub, Nat.card_unique]

private lemma idealNormCount_one (K : Type*) [Field K] [NumberField K] :
    idealNormCount K 1 = 1 := by
  unfold idealNormCount
  have hsub : {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨⊤, Ideal.absNorm_top⟩
      left_inv := fun I => Subtype.ext (Ideal.absNorm_eq_one_iff.mp I.2).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr hsub, Nat.card_unique]

/-- Multiplicativity of the ideal-norm counting function for coprime positive integers. -/
private lemma idealNormCount_mul_of_coprime (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    idealNormCount K (m * n) = idealNormCount K m * idealNormCount K n := by
  unfold idealNormCount
  rw [← Nat.card_prod]
  have hcop_int : IsCoprime (m : ℤ) (n : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
  obtain ⟨u, v, huv⟩ := hcop_int
  have hspan_top : Ideal.span {(m : 𝓞 K)} ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ := by
    rw [eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, Submodule.mem_sup]
    refine ⟨(u : 𝓞 K) * (m : 𝓞 K), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      (v : 𝓞 K) * (n : 𝓞 K), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    exact_mod_cast huv
  have hI_prod : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = m * n →
      (I ⊔ Ideal.span {(m : 𝓞 K)}) * (I ⊔ Ideal.span {(n : 𝓞 K)}) = I := by
    intro I hI
    refine le_antisymm ?_ ?_
    · simp only [Ideal.mul_sup, Ideal.sup_mul]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_right)
        (sup_le Ideal.mul_le_left ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_le, Set.singleton_subset_iff]
      rw [← Nat.cast_mul, ← hI]
      exact Ideal.absNorm_mem I
    · intro x hx
      have hx_eq : x = x * ((u : 𝓞 K) * (m : 𝓞 K)) + x * ((v : 𝓞 K) * (n : 𝓞 K)) := by
        have huvK : (u : 𝓞 K) * (m : 𝓞 K) + (v : 𝓞 K) * (n : 𝓞 K) = 1 := by exact_mod_cast huv
        calc x = x * 1 := (mul_one x).symm
          _ = x * ((u : 𝓞 K) * (m : 𝓞 K) + (v : 𝓞 K) * (n : 𝓞 K)) := by rw [huvK]
          _ = _ := by ring
      rw [hx_eq]
      refine Ideal.add_mem _ ?_ ?_
      · rw [mul_comm x ((u : 𝓞 K) * (m : 𝓞 K))]
        exact Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
          (Ideal.mem_sup_left hx)
      · exact Ideal.mul_mem_mul (Ideal.mem_sup_left hx)
          (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
  have hright1 : ∀ I₁ I₂ : Ideal (𝓞 K), Ideal.absNorm I₁ = m → Ideal.absNorm I₂ = n →
      (I₁ * I₂) ⊔ Ideal.span {(m : 𝓞 K)} = I₁ := by
    intro I₁ I₂ h1 h2
    have h1le : Ideal.span {(m : 𝓞 K)} ≤ I₁ := by
      rw [← h1]; exact Ideal.span_singleton_absNorm_le I₁
    have h2le : Ideal.span {(n : 𝓞 K)} ≤ I₂ := by
      rw [← h2]; exact Ideal.span_singleton_absNorm_le I₂
    apply le_antisymm
    · exact sup_le Ideal.mul_le_left h1le
    · have hsup : I₂ ⊔ Ideal.span {(m : 𝓞 K)} = ⊤ := by
        rw [eq_top_iff, ← hspan_top, sup_comm]
        exact sup_le_sup h2le le_rfl
      calc I₁ = I₁ * 1 := (mul_one I₁).symm
        _ = I₁ * ⊤ := by rw [Ideal.one_eq_top]
        _ = I₁ * (I₂ ⊔ Ideal.span {(m : 𝓞 K)}) := by rw [hsup]
        _ = I₁ * I₂ ⊔ I₁ * Ideal.span {(m : 𝓞 K)} := Ideal.mul_sup _ _ _
        _ ≤ I₁ * I₂ ⊔ Ideal.span {(m : 𝓞 K)} := sup_le_sup_left Ideal.mul_le_right _
  have hright2 : ∀ I₁ I₂ : Ideal (𝓞 K), Ideal.absNorm I₁ = m → Ideal.absNorm I₂ = n →
      (I₁ * I₂) ⊔ Ideal.span {(n : 𝓞 K)} = I₂ := by
    intro I₁ I₂ h1 h2
    have h1le : Ideal.span {(m : 𝓞 K)} ≤ I₁ := by
      rw [← h1]; exact Ideal.span_singleton_absNorm_le I₁
    have h2le : Ideal.span {(n : 𝓞 K)} ≤ I₂ := by
      rw [← h2]; exact Ideal.span_singleton_absNorm_le I₂
    apply le_antisymm
    · exact sup_le Ideal.mul_le_right h2le
    · have hsup : I₁ ⊔ Ideal.span {(n : 𝓞 K)} = ⊤ := by
        rw [eq_top_iff, ← hspan_top]
        exact sup_le_sup h1le le_rfl
      calc I₂ = 1 * I₂ := (one_mul I₂).symm
        _ = ⊤ * I₂ := by rw [Ideal.one_eq_top]
        _ = (I₁ ⊔ Ideal.span {(n : 𝓞 K)}) * I₂ := by rw [hsup]
        _ = I₁ * I₂ ⊔ Ideal.span {(n : 𝓞 K)} * I₂ := Ideal.sup_mul _ _ _
        _ ≤ I₁ * I₂ ⊔ Ideal.span {(n : 𝓞 K)} := sup_le_sup_left Ideal.mul_le_left _
  let equiv : {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} ≃
      {I₁ : Ideal (𝓞 K) // Ideal.absNorm I₁ = m} × {I₂ : Ideal (𝓞 K) // Ideal.absNorm I₂ = n} :=
    { toFun := fun I =>
        let I₁ := I.1 ⊔ Ideal.span {(m : 𝓞 K)}
        let I₂ := I.1 ⊔ Ideal.span {(n : 𝓞 K)}
        have hI_eq : I₁ * I₂ = I.1 := hI_prod I.1 I.2
        have hnorm_prod : Ideal.absNorm I₁ * Ideal.absNorm I₂ = m * n := by
          rw [← map_mul, hI_eq, I.2]
        have hd1 : Ideal.absNorm I₁ ∣ m ^ Module.finrank ℤ (𝓞 K) := by
          rw [← Ideal.absNorm_span_natCast m]
          exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
        have hd2 : Ideal.absNorm I₂ ∣ n ^ Module.finrank ℤ (𝓞 K) := by
          rw [← Ideal.absNorm_span_natCast n]
          exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
        have hcop_1n : Nat.Coprime (Ideal.absNorm I₁) n :=
          (hcop.pow_left (Module.finrank ℤ (𝓞 K))).coprime_dvd_left hd1
        have hcop_2m : Nat.Coprime (Ideal.absNorm I₂) m :=
          (hcop.symm.pow_left (Module.finrank ℤ (𝓞 K))).coprime_dvd_left hd2
        have hm1 : Ideal.absNorm I₁ ∣ m :=
          hcop_1n.dvd_of_dvd_mul_right ⟨Ideal.absNorm I₂, hnorm_prod.symm⟩
        have hn2 : Ideal.absNorm I₂ ∣ n :=
          hcop_2m.dvd_of_dvd_mul_left ⟨Ideal.absNorm I₁, by linarith⟩
        have hle1 : Ideal.absNorm I₁ ≤ m := Nat.le_of_dvd hm hm1
        have hle2 : Ideal.absNorm I₂ ≤ n := Nat.le_of_dvd hn hn2
        have h1eq : Ideal.absNorm I₁ = m := by
          by_contra hne1
          have hlt1 : Ideal.absNorm I₁ < m := lt_of_le_of_ne hle1 hne1
          nlinarith
        have h2eq : Ideal.absNorm I₂ = n := by
          rw [h1eq] at hnorm_prod
          exact mul_left_cancel₀ (by omega) hnorm_prod
        (⟨I₁, h1eq⟩, ⟨I₂, h2eq⟩)
      invFun := fun ⟨I₁, I₂⟩ => ⟨I₁.1 * I₂.1, by rw [map_mul, I₁.2, I₂.2]⟩
      left_inv := fun I => Subtype.ext (hI_prod I.1 I.2)
      right_inv := fun ⟨I₁, I₂⟩ => Prod.ext
        (Subtype.ext (hright1 I₁.1 I₂.1 I₁.2 I₂.2))
        (Subtype.ext (hright2 I₁.1 I₂.1 I₁.2 I₂.2)) }
  exact Nat.card_congr equiv

/-- Every prime factor of a nonzero ideal of `𝓞 K` with norm `p ^ k` lies over `span {(p : ℤ)}`. -/
private lemma mem_primesOver_of_mem_normalizedFactors_absNorm_prime_pow
    (K : Type*) [Field K] [NumberField K] {p k : ℕ} [hp : Fact p.Prime]
    {I P : Ideal (𝓞 K)} (hI : Ideal.absNorm I = p ^ k)
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) :
    P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.absNorm_bot] at hI
    exact (pow_pos hp.out.pos k).ne hI
  have hP_prime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI_ne).mp hP |>.1
  have hIP : I ≤ P := (Ideal.mem_normalizedFactors_iff hI_ne).mp hP |>.2
  have hP_ne : P ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne
  obtain ⟨q, n, hn, hqP, hq_prime, hP_norm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hdvd : P.absNorm ∣ I.absNorm := Ideal.absNorm_dvd_absNorm_of_le hIP
  rw [hP_norm, hI] at hdvd
  have hqp_pow : q ∣ p ^ k := (dvd_pow_self q hn.ne').trans hdvd
  have hqp : q ∣ p := hq_prime.dvd_of_dvd_pow hqp_pow
  have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp.out).mp hqp
  rw [hq_eq] at hqP
  refine ⟨hP_prime, ⟨?_⟩⟩
  have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hle : Ideal.span {(p : ℤ)} ≤ P.comap (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    exact hqP
  exact hp_max.eq_of_le (Ideal.comap_ne_top _ hP_prime.ne_top) hle

/-- For a monic quadratic polynomial `fp = X^2 - b*X - a` over `ZMod p` with `b^2 + 4*a = -D`,
characterizes `normalizedFactors fp` in terms of `quadChar D p`. -/
private lemma monicFactorsMod_imagQuad {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} {θ : 𝓞 K} {D : ℕ} (hD : 0 < D)
    (hfund : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hdiscr : QuadraticAlgebra.discr a b = -(D : ℤ))
    (hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C a)
    {p : ℕ} [hp : Fact p.Prime] :
    (quadChar hD hfund p = 0 ∧
      ∃ Q : (ZMod p)[X], NumberField.RingOfIntegers.monicFactorsMod θ p = {Q} ∧ Q.natDegree = 1) ∨
    (quadChar hD hfund p = -1 ∧
      ∃ Q : (ZMod p)[X], NumberField.RingOfIntegers.monicFactorsMod θ p = {Q} ∧ Q.natDegree = 2) ∨
    (quadChar hD hfund p = 1 ∧
      ∃ Q₁ Q₂ : (ZMod p)[X], Q₁ ≠ Q₂ ∧
        NumberField.RingOfIntegers.monicFactorsMod θ p = {Q₁, Q₂} ∧
        Q₁.natDegree = 1 ∧ Q₂.natDegree = 1) := by
  let fp : (ZMod p)[X] := (minpoly ℤ θ).map (Int.castRingHom (ZMod p))
  have hfp_eq : fp = Polynomial.X ^ 2 - Polynomial.C (b : ZMod p) * Polynomial.X - Polynomial.C (a : ZMod p) := by
    simp [fp, hmin]
  have hfp_monic : fp.Monic := (minpoly.monic θ.isIntegral).map _
  have hfp_deg : fp.natDegree = 2 := by
    rw [hfp_eq]
    compute_degree!
  have hdiscr_mod : (b : ZMod p) ^ 2 + 4 * (a : ZMod p) = (-(D : ℤ) : ZMod p) := by
    have := congr_arg (Int.castRingHom (ZMod p)) hdiscr
    simpa [QuadraticAlgebra.discr_def] using this
  have hmf_single_linear : ∀ r : ZMod p, fp = (Polynomial.X - Polynomial.C r) ^ 2 →
      NumberField.RingOfIntegers.monicFactorsMod θ p = {Polynomial.X - Polynomial.C r} := by
    intro r hsq
    have hirr : Irreducible (Polynomial.X - Polynomial.C r) := Polynomial.irreducible_X_sub_C r
    have hnf : UniqueFactorizationMonoid.normalizedFactors fp =
        Multiset.replicate 2 (Polynomial.X - Polynomial.C r) := by
      rw [hsq, UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
        (Polynomial.monic_X_sub_C r).normalize_eq_self, Multiset.nsmul_singleton]
    change (UniqueFactorizationMonoid.normalizedFactors fp).toFinset = _
    rw [hnf]
    ext Q
    simp
  have hmf_irred : Irreducible fp →
      NumberField.RingOfIntegers.monicFactorsMod θ p = {fp} := by
    intro hirr
    change (UniqueFactorizationMonoid.normalizedFactors fp).toFinset = _
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, hfp_monic.normalize_eq_self]
    simp
  have hmf_two : ∀ r₁ r₂ : ZMod p, r₁ ≠ r₂ →
      fp = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) →
      NumberField.RingOfIntegers.monicFactorsMod θ p =
        {Polynomial.X - Polynomial.C r₁, Polynomial.X - Polynomial.C r₂} := by
    intro r₁ r₂ hne hprod
    have h1 : Irreducible (Polynomial.X - Polynomial.C r₁) := Polynomial.irreducible_X_sub_C r₁
    have h2 : Irreducible (Polynomial.X - Polynomial.C r₂) := Polynomial.irreducible_X_sub_C r₂
    have hnf : UniqueFactorizationMonoid.normalizedFactors fp =
        {Polynomial.X - Polynomial.C r₁, Polynomial.X - Polynomial.C r₂} := by
      rw [hprod, UniqueFactorizationMonoid.normalizedFactors_mul h1.ne_zero h2.ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_irreducible h1,
        UniqueFactorizationMonoid.normalizedFactors_irreducible h2,
        (Polynomial.monic_X_sub_C r₁).normalize_eq_self,
        (Polynomial.monic_X_sub_C r₂).normalize_eq_self]
      rfl
    change (UniqueFactorizationMonoid.normalizedFactors fp).toFinset = _
    rw [hnf]
    ext Q
    simp
  have hlin_ne : ∀ r₁ r₂ : ZMod p, r₁ ≠ r₂ →
      Polynomial.X - Polynomial.C r₁ ≠ Polynomial.X - Polynomial.C r₂ := by
    intro r₁ r₂ hne h
    have := congr_arg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_inj] at this
    exact hne this
  have hirr_of_no_root : (∀ r : ZMod p, ¬ fp.IsRoot r) → Irreducible fp := by
    intro hnr
    refine _root_.irreducible_iff.mpr ⟨fun hu => ?_, fun {u v} huv => ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hu0 : u ≠ 0 := by rintro rfl; simp only [zero_mul] at huv; exact hfp_monic.ne_zero huv
      have hv0 : v ≠ 0 := by rintro rfl; simp only [mul_zero] at huv; exact hfp_monic.ne_zero huv
      have hdeg_sum : u.natDegree + v.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hfp_deg]
      by_contra hboth
      push Not at hboth
      have hu_pos : 0 < u.natDegree := by
        by_contra hu0'
        have huz : u.natDegree = 0 := by omega
        have hudeg : u.degree = 0 := by rw [Polynomial.degree_eq_natDegree hu0, huz]; rfl
        exact hboth.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr hudeg)
      have hv_pos : 0 < v.natDegree := by
        by_contra hv0'
        have hvz : v.natDegree = 0 := by omega
        have hvdeg : v.degree = 0 := by rw [Polynomial.degree_eq_natDegree hv0, hvz]; rfl
        exact hboth.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr hvdeg)
      have hu1 : u.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hu1
      exact hnr r (by rw [huv, Polynomial.IsRoot.def, Polynomial.eval_mul, hr.eq_zero, zero_mul])
  by_cases hp2 : p = 2
  · subst hp2
    have hquad2 : quadChar hD hfund (2 : ℕ) = ((quadCharInt D 2 : ℤ) : ℂ) := by
      simpa using quadChar_natCast hD hfund 2
    rw [quadCharInt_two hD hfund] at hquad2
    rw [QuadraticAlgebra.discr_def] at hdiscr
    have he4 := hfund.emod_four_eq_zero_or_one
    have hdiscr_mod4 : (b ^ 2 + 4 * a) % 4 = (-D : ℤ) % 4 := by rw [hdiscr]
    split_ifs at hquad2 with hD4 hD8
    · left
      refine ⟨by simpa using hquad2, Polynomial.X - Polynomial.C (a : ZMod 2),
        hmf_single_linear (a : ZMod 2) ?_, by compute_degree!⟩
      have hb_even : 2 ∣ b := by
        have hb2_4 : b ^ 2 % 4 = 0 := by omega
        by_contra hb_odd
        have hbmod : b % 2 = 1 ∨ b % 2 = -1 := by omega
        have : b ^ 2 % 4 = 1 := by
          have : b % 2 = 1 := by omega
          obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
          ring_nf; omega
        omega
      have hbZ : (b : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mpr (by exact_mod_cast hb_even)
      have ha_cases : (a : ZMod 2) = 0 ∨ (a : ZMod 2) = 1 := by
        rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h
        · left; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast Int.dvd_of_emod_eq_zero h
        · right; exact (ZMod.intCast_eq_intCast_iff a 1 2).mpr (by change a % (2 : ℕ) = 1 % (2 : ℕ); omega)
      rw [hfp_eq, hbZ, Polynomial.C_0, zero_mul, sub_zero]
      rcases ha_cases with ha0 | ha1
      · rw [ha0, Polynomial.C_0, sub_zero, sub_zero]
      · rw [ha1, Polynomial.C_1]
        have h2zero : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
        have hneg1 : (-1 : ZMod 2) = 1 := by
          apply neg_eq_iff_add_eq_zero.mpr
          calc (1 : ZMod 2) + 1 = 2 := one_add_one_eq_two
            _ = 0 := h2zero
        have hX2 : (2 : (ZMod 2)[X]) * Polynomial.X * 1 = 0 := by
          ext n; simp [h2zero]
        have hXneg1 : -(1 : (ZMod 2)[X]) = 1 := by
          ext n
          simp only [Polynomial.coeff_neg, Polynomial.coeff_one]
          split_ifs <;> simp [hneg1]
        calc Polynomial.X ^ 2 - (1 : (ZMod 2)[X])
            = Polynomial.X ^ 2 + (1 : (ZMod 2)[X]) := by
              rw [sub_eq_add_neg, hXneg1]
          _ = (Polynomial.X - 1) ^ 2 := by
              rw [sub_sq, one_pow, hX2, sub_zero]
    · right; right
      refine ⟨by simpa using hquad2, Polynomial.X - Polynomial.C 0, Polynomial.X - Polynomial.C 1,
        hlin_ne 0 1 zero_ne_one, hmf_two 0 1 zero_ne_one ?_, by compute_degree!, by compute_degree!⟩
      have hb_odd : b % 2 = 1 := by
        have hD4n : D = 4 * (D / 4) + 3 := by omega
        have hb2_eq : b ^ 2 = 4 * (-((D / 4 : ℕ) : ℤ) - 1 - a) + 1 := by
          have : (D : ℤ) = 4 * (D / 4 : ℕ) + 3 := by exact_mod_cast hD4n
          linarith
        have hb2 : b ^ 2 % 4 = 1 := by rw [hb2_eq]; omega
        by_contra hbe
        have h2b : b % 2 = 0 := by omega
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
        ring_nf at hb2; omega
      have hb2_8 : ∃ q : ℤ, b ^ 2 = 8 * q + 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
        rcases Int.emod_two_eq_zero_or_one t with ht0 | ht1
        · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
          exact ⟨k * (2 * k + 1), by ring⟩
        · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
          exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have ha_even : a % 2 = 0 := by
        obtain ⟨q, hq⟩ := hb2_8
        have hdiscr_lin : 8 * q + 1 + 4 * a = -(D : ℤ) := by linarith
        have hD8n : D = 8 * (D / 8) + 7 := by omega
        have hD8i : -(D : ℤ) = 8 * (-((D / 8 : ℕ) : ℤ) - 1) + 1 := by
          have : (D : ℤ) = 8 * (D / 8 : ℕ) + 7 := by exact_mod_cast hD8n
          linarith
        rw [hD8i] at hdiscr_lin
        omega
      have hbZ : (b : ZMod 2) = 1 :=
        (ZMod.intCast_eq_intCast_iff b 1 2).mpr (by change b % (2 : ℕ) = 1 % (2 : ℕ); omega)
      have haZ : (a : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr (by exact_mod_cast Int.dvd_of_emod_eq_zero ha_even)
      rw [hfp_eq, hbZ, haZ, Polynomial.C_0, Polynomial.C_1, one_mul, sub_zero, sub_zero]
      ring
    · right; left
      refine ⟨by simpa using hquad2, fp, hmf_irred (hirr_of_no_root ?_), hfp_deg⟩
      have hb_odd : b % 2 = 1 := by
        have hD3 : D % 4 = 3 := by omega
        have hD4n : D = 4 * (D / 4) + 3 := by omega
        have hb2_eq : b ^ 2 = 4 * (-((D / 4 : ℕ) : ℤ) - 1 - a) + 1 := by
          have : (D : ℤ) = 4 * (D / 4 : ℕ) + 3 := by exact_mod_cast hD4n
          linarith
        have hb2 : b ^ 2 % 4 = 1 := by rw [hb2_eq]; omega
        by_contra hbe
        have h2b : b % 2 = 0 := by omega
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t := ⟨b / 2, by omega⟩
        ring_nf at hb2; omega
      have hb2_8 : ∃ q : ℤ, b ^ 2 = 8 * q + 1 := by
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
        rcases Int.emod_two_eq_zero_or_one t with ht0 | ht1
        · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
          exact ⟨k * (2 * k + 1), by ring⟩
        · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
          exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have ha_odd : a % 2 = 1 := by
        obtain ⟨q, hq⟩ := hb2_8
        have hdiscr_lin : 8 * q + 1 + 4 * a = -(D : ℤ) := by linarith
        have hD8' : D % 8 = 3 := by omega
        have hD8n : D = 8 * (D / 8) + 3 := by omega
        have hD8i : -(D : ℤ) = 8 * (-((D / 8 : ℕ) : ℤ) - 1) + 5 := by
          have : (D : ℤ) = 8 * (D / 8 : ℕ) + 3 := by exact_mod_cast hD8n
          linarith
        rw [hD8i] at hdiscr_lin
        omega
      have hbZ : (b : ZMod 2) = 1 :=
        (ZMod.intCast_eq_intCast_iff b 1 2).mpr (by change b % (2 : ℕ) = 1 % (2 : ℕ); omega)
      have haZ : (a : ZMod 2) = 1 :=
        (ZMod.intCast_eq_intCast_iff a 1 2).mpr (by change a % (2 : ℕ) = 1 % (2 : ℕ); omega)
      intro r hr
      rw [Polynomial.IsRoot.def, hfp_eq, hbZ, haZ] at hr
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C, one_mul] at hr
      rcases (by fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl] : r = (0 : ZMod 2) ∨ r = 1) with rfl | rfl
      · norm_num at hr
      · rw [one_pow, sub_self, zero_sub, neg_eq_zero] at hr
        exact one_ne_zero hr
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.out.ne_one)
    have hquadp : quadChar hD hfund p = (J(-(D : ℤ) | p) : ℂ) := by
      rw [quadChar_natCast, quadCharInt_prime_odd hD hfund hp.out hp2]
    rcases jacobiSym.trichotomy (-(D : ℤ)) p with hJ0 | hJ1 | hJneg
    · left
      refine ⟨by rw [hquadp, hJ0, Int.cast_zero],
        Polynomial.X - Polynomial.C ((b : ZMod p) * (2 : ZMod p)⁻¹),
        hmf_single_linear ((b : ZMod p) * (2 : ZMod p)⁻¹) ?_, by compute_degree!⟩
      have hD0 : (-(D : ℤ) : ZMod p) = 0 := by
        have hnc : Int.gcd (-(D : ℤ)) p ≠ 1 := jacobiSym.eq_zero_iff_not_coprime.mp hJ0
        have hdvd : (p : ℤ) ∣ -(D : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (-(D : ℤ)) (p : ℤ) :=
            ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).coprime_iff_not_dvd.mpr hnd).symm
          exact hnc (Int.isCoprime_iff_gcd_eq_one.mp hcop)
        exact (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (-(D : ℤ)) p).mpr hdvd)
      rw [hD0] at hdiscr_mod
      have ha_eq : (a : ZMod p) = -(((b : ZMod p) * (2 : ZMod p)⁻¹) ^ 2) := by
        have : (4 : ZMod p) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 * 2 by norm_num]
          exact mul_ne_zero h2ne h2ne
        apply mul_left_cancel₀ this
        calc (4 : ZMod p) * (a : ZMod p) = -((b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_right hdiscr_mod
          _ = -(b : ZMod p) ^ 2 * (2 * (2 : ZMod p)⁻¹) ^ 2 := by
              rw [mul_inv_cancel₀ h2ne, one_pow, mul_one]
          _ = (4 : ZMod p) * (-(((b : ZMod p) * (2 : ZMod p)⁻¹) ^ 2)) := by
              rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]; ring
      rw [hfp_eq, ha_eq]
      have h2b : 2 * ((b : ZMod p) * (2 : ZMod p)⁻¹) = (b : ZMod p) := by
        calc 2 * ((b : ZMod p) * (2 : ZMod p)⁻¹) = (b : ZMod p) * (2 * (2 : ZMod p)⁻¹) := by ring
          _ = (b : ZMod p) := by rw [mul_inv_cancel₀ h2ne, mul_one]
      calc Polynomial.X ^ 2 - Polynomial.C (b : ZMod p) * Polynomial.X -
            Polynomial.C (-((b : ZMod p) * (2 : ZMod p)⁻¹) ^ 2)
          = Polynomial.X ^ 2 - Polynomial.C (2 * ((b : ZMod p) * (2 : ZMod p)⁻¹)) * Polynomial.X +
            Polynomial.C (((b : ZMod p) * (2 : ZMod p)⁻¹) ^ 2) := by
            rw [h2b, Polynomial.C_neg, sub_neg_eq_add]
        _ = (Polynomial.X - Polynomial.C ((b : ZMod p) * (2 : ZMod p)⁻¹)) ^ 2 := by
            simp only [map_mul, map_pow, map_ofNat]
            ring
    · right; right
      obtain ⟨u, hu⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ1
      have hu0 : u ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hu
        have hdvd : (p : ℤ) ∣ -(D : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu
        have hp_dvd_gcd : p ∣ Int.gcd (-(D : ℤ)) p := by
          simpa using Int.dvd_gcd hdvd (dvd_refl (p : ℤ))
        have hnc : Int.gcd (-(D : ℤ)) p ≠ 1 := fun h1 => hp.out.not_dvd_one (h1 ▸ hp_dvd_gcd)
        have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hnc
        omega
      let r₁ : ZMod p := ((b : ZMod p) + u) * (2 : ZMod p)⁻¹
      let r₂ : ZMod p := ((b : ZMod p) - u) * (2 : ZMod p)⁻¹
      have hr_ne : r₁ ≠ r₂ := by
        intro heq
        have : r₁ - r₂ = 0 := sub_eq_zero.mpr heq
        have hsub : r₁ - r₂ = u := by
          dsimp [r₁, r₂]
          calc ((b : ZMod p) + u) * (2 : ZMod p)⁻¹ - ((b : ZMod p) - u) * (2 : ZMod p)⁻¹
              = u * (2 * (2 : ZMod p)⁻¹) := by ring
            _ = u := by rw [mul_inv_cancel₀ h2ne, mul_one]
        rw [hsub] at this
        exact hu0 this
      refine ⟨by rw [hquadp, hJ1, Int.cast_one], Polynomial.X - Polynomial.C r₁,
        Polynomial.X - Polynomial.C r₂, hlin_ne r₁ r₂ hr_ne, hmf_two r₁ r₂ hr_ne ?_, by simp, by simp⟩
      have hsum : r₁ + r₂ = (b : ZMod p) := by
        dsimp [r₁, r₂]
        calc ((b : ZMod p) + u) * (2 : ZMod p)⁻¹ + ((b : ZMod p) - u) * (2 : ZMod p)⁻¹
            = (b : ZMod p) * (2 * (2 : ZMod p)⁻¹) := by ring
          _ = (b : ZMod p) := by rw [mul_inv_cancel₀ h2ne, mul_one]
      have hprod : r₁ * r₂ = -(a : ZMod p) := by
        have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
        apply mul_left_cancel₀ h4
        have hu' : -((D : ZMod p)) = u * u := by simpa using hu
        calc (4 : ZMod p) * (r₁ * r₂)
            = ((b : ZMod p) + u) * ((b : ZMod p) - u) * (2 * (2 : ZMod p)⁻¹) * (2 * (2 : ZMod p)⁻¹) := by
              dsimp [r₁, r₂]; ring
          _ = ((b : ZMod p) + u) * ((b : ZMod p) - u) := by
              rw [mul_inv_cancel₀ h2ne, mul_one, mul_one]
          _ = (b : ZMod p) ^ 2 - u * u := by ring
          _ = (b : ZMod p) ^ 2 - (-((D : ZMod p))) := by rw [hu']
          _ = (4 : ZMod p) * (-(a : ZMod p)) := by
              have hdm : (b : ZMod p) ^ 2 + 4 * (a : ZMod p) = -((D : ZMod p)) := by
                simpa using hdiscr_mod
              rw [← hdm]; ring
      have hprod' : (a : ZMod p) = -(r₁ * r₂) := by rw [hprod, neg_neg]
      rw [hfp_eq]
      calc Polynomial.X ^ 2 - Polynomial.C (b : ZMod p) * Polynomial.X - Polynomial.C (a : ZMod p)
          = Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
            rw [hsum, hprod', Polynomial.C_neg, sub_neg_eq_add]
        _ = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
            simp only [map_add, map_mul]
            ring
    · right; left
      refine ⟨by rw [hquadp, hJneg, Int.cast_neg, Int.cast_one],
        fp, hmf_irred (hirr_of_no_root ?_), hfp_deg⟩
      have hnsq : ¬ IsSquare (-((D : ZMod p))) := by
        simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hJneg
      intro r hr
      rw [Polynomial.IsRoot.def, hfp_eq] at hr
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C] at hr
      apply hnsq
      refine ⟨2 * r - (b : ZMod p), ?_⟩
      calc -((D : ZMod p)) = (b : ZMod p) ^ 2 + 4 * (a : ZMod p) := by simpa using hdiscr_mod.symm
        _ = 4 * (r ^ 2 - (b : ZMod p) * r - (a : ZMod p)) + ((b : ZMod p) ^ 2 + 4 * (a : ZMod p)) := by
            rw [hr, mul_zero, zero_add]
        _ = (2 * r - (b : ZMod p)) * (2 * r - (b : ZMod p)) := by ring

/-- Exact formula for `idealNormCount K (p ^ k)` in an imaginary quadratic field. -/
private lemma idealNormCount_prime_pow {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K < 0)
    (p k : ℕ) [hp : Fact p.Prime] :
    (idealNormCount K (p ^ k) : ℂ) =
      ∑ j ∈ Finset.range (k + 1),
        (quadChar (Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne))
          (by
            have hfund := imagQuad_discr_isFundamental hdeg
            have heq : -((-NumberField.discr K).natAbs : ℤ) = NumberField.discr K := by omega
            rwa [heq]) p) ^ j := by
  classical
  obtain ⟨a, b, θ, hθ_sq, hθ_not_int, hadj, hdiscr_ab, hfund_discr⟩ :=
    imagQuad_exists_integral_basis hdeg
  let D : ℕ := (-NumberField.discr K).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)
  have hD_eq : -(D : ℤ) = NumberField.discr K := by dsimp [D]; omega
  have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := hD_eq ▸ hfund_discr
  have hdiscr_negD : QuadraticAlgebra.discr a b = -(D : ℤ) := by linarith [hdiscr_ab, hD_eq]
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C a :=
    minpoly_imagQuad_gen hθ_sq hθ_not_int
  have hexp1 : NumberField.RingOfIntegers.exponent θ = 1 :=
    NumberField.RingOfIntegers.exponent_eq_one_iff.mpr hadj
  have hp_not_dvd : ¬ p ∣ NumberField.RingOfIntegers.exponent θ := by
    rw [hexp1]
    exact hp.out.not_dvd_one
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp_not_dvd
  have hP_norm : ∀ (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)),
      Ideal.absNorm (P : Ideal (𝓞 K)) =
        p ^ (e P : (ZMod p)[X]).natDegree := by
    intro P
    have : (P : Ideal (𝓞 K)).IsPrime := P.prop.1
    have : (P : Ideal (𝓞 K)).LiesOver (Ideal.span {(p : ℤ)}) := P.prop.2
    rw [← Ideal.pow_inertiaDeg p (P : Ideal (𝓞 K)),
      NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hp_not_dvd P]
  have hP_irred : ∀ {P : Ideal (𝓞 K)}, P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) → Irreducible P := by
    intro P hP
    have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (by simp [hp.out.ne_zero]) hP
    exact UniqueFactorizationMonoid.irreducible_iff_prime.mpr (Ideal.prime_of_isPrime hP_ne hP.1)
  have hsum_neg_one : ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j = if _root_.Even m then 1 else 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.even_add_one]
      split_ifs with h
      · have hodd : _root_.Odd (m + 1) := h.add_one
        rw [hodd.neg_one_pow]; ring
      · have heven : _root_.Even (m + 1) := (Nat.not_even_iff_odd.mp h).add_one
        rw [heven.neg_one_pow]; ring
  have hsum_zero : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (0 : ℂ) ^ j = 1 := by
    intro m
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), pow_zero]
    have h0 : ∑ j ∈ Finset.Ico 1 (m + 1), (0 : ℂ) ^ j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hj0 : j ≠ 0 := by rw [Finset.mem_Ico] at hj; omega
        exact zero_pow hj0
    rw [h0, add_zero]
  rcases monicFactorsMod_imagQuad hD_pos hfund hdiscr_negD hmin (p := p) with
      ⟨hχ, Q, hmf, hQdeg⟩ | ⟨hχ, Q, hmf, hQdeg⟩ | ⟨hχ, Q₁, Q₂, hQne, hmf, hQ1deg, hQ2deg⟩
  · have hQ_mem : Q ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by rw [hmf]; simp
    let P₀ : Ideal (𝓞 K) := (e.symm ⟨Q, hQ_mem⟩ : Ideal (𝓞 K))
    have hP₀_norm : Ideal.absNorm P₀ = p := by
      have hn := hP_norm (e.symm ⟨Q, hQ_mem⟩)
      rw [Equiv.apply_symm_apply] at hn
      simpa [hQdeg] using hn
    have huniq : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P = P₀ := by
      intro P hP
      have heP : (e ⟨P, hP⟩ : (ZMod p)[X]) = Q := by
        have hm : (e ⟨P, hP⟩ : (ZMod p)[X]) ∈ ({Q} : Finset _) := by
          rw [← hmf]; exact (e ⟨P, hP⟩).prop
        exact Finset.mem_singleton.mp hm
      have : (⟨P, hP⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = e.symm ⟨Q, hQ_mem⟩ :=
        e.injective (Subtype.ext (by simp [heP]))
      exact congr_arg Subtype.val this
    have hI_eq : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ k → I = P₀ ^ k := by
      intro I hI
      have hI_ne : I ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot] at hI
        exact (pow_pos hp.out.pos k).ne hI
      have hnf_sub : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, P = P₀ := fun P hP =>
        huniq P (mem_primesOver_of_mem_normalizedFactors_absNorm_prime_pow K hI hP)
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors I =
          Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors I).card P₀ :=
        Multiset.eq_replicate_card.mpr hnf_sub
      have hI_pow : I = P₀ ^ (UniqueFactorizationMonoid.normalizedFactors I).card := by
        have hp' := Ideal.prod_normalizedFactors_eq_self hI_ne
        rw [hnf_eq, Multiset.prod_replicate] at hp'
        exact hp'.symm
      have hcard_eq : (UniqueFactorizationMonoid.normalizedFactors I).card = k := by
        have h1 : p ^ (UniqueFactorizationMonoid.normalizedFactors I).card = p ^ k := by
          calc p ^ (UniqueFactorizationMonoid.normalizedFactors I).card
              = (Ideal.absNorm P₀) ^ (UniqueFactorizationMonoid.normalizedFactors I).card := by rw [hP₀_norm]
            _ = Ideal.absNorm (P₀ ^ (UniqueFactorizationMonoid.normalizedFactors I).card) := (map_pow _ _ _).symm
            _ = Ideal.absNorm I := by rw [← hI_pow]
            _ = p ^ k := hI
        exact Nat.pow_right_injective hp.out.two_le h1
      rw [hI_pow, hcard_eq]
    have heqv : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨P₀ ^ k, by rw [map_pow, hP₀_norm]⟩
        left_inv := fun I => Subtype.ext (hI_eq I.1 I.2).symm
        right_inv := fun _ => rfl }
    have hcard : idealNormCount K (p ^ k) = 1 := by
      unfold idealNormCount
      rw [Nat.card_congr heqv, Nat.card_unique]
    rw [hcard, Nat.cast_one]
    have hsum0 : ∑ j ∈ Finset.range (k + 1),
        (quadChar (Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)) hfund p) ^ j = 1 := by
      have : ∀ j ∈ Finset.range (k + 1),
          (quadChar (Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)) hfund p) ^ j = (0 : ℂ) ^ j := fun j _ =>
        congrArg (· ^ j) hχ
      rw [Finset.sum_congr rfl this, hsum_zero k]
    exact hsum0.symm
  · have hQ_mem : Q ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by rw [hmf]; simp
    let P₀ : Ideal (𝓞 K) := (e.symm ⟨Q, hQ_mem⟩ : Ideal (𝓞 K))
    have hP₀_norm : Ideal.absNorm P₀ = p ^ 2 := by
      have hn := hP_norm (e.symm ⟨Q, hQ_mem⟩)
      rw [Equiv.apply_symm_apply] at hn
      simpa [hQdeg] using hn
    have huniq : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P = P₀ := by
      intro P hP
      have heP : (e ⟨P, hP⟩ : (ZMod p)[X]) = Q := by
        have hm : (e ⟨P, hP⟩ : (ZMod p)[X]) ∈ ({Q} : Finset _) := by
          rw [← hmf]; exact (e ⟨P, hP⟩).prop
        exact Finset.mem_singleton.mp hm
      have : (⟨P, hP⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = e.symm ⟨Q, hQ_mem⟩ :=
        e.injective (Subtype.ext (by simp [heP]))
      exact congr_arg Subtype.val this
    have hI_pow : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ k →
        ∃ m : ℕ, I = P₀ ^ m ∧ 2 * m = k := by
      intro I hI
      have hI_ne : I ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot] at hI
        exact (pow_pos hp.out.pos k).ne hI
      have hnf_sub : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, P = P₀ := fun P hP =>
        huniq P (mem_primesOver_of_mem_normalizedFactors_absNorm_prime_pow K hI hP)
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors I =
          Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors I).card P₀ :=
        Multiset.eq_replicate_card.mpr hnf_sub
      refine ⟨(UniqueFactorizationMonoid.normalizedFactors I).card, ?_, ?_⟩
      · have hp' := Ideal.prod_normalizedFactors_eq_self hI_ne
        rw [hnf_eq, Multiset.prod_replicate] at hp'
        exact hp'.symm
      · have h1 : p ^ (2 * (UniqueFactorizationMonoid.normalizedFactors I).card) = p ^ k := by
          calc p ^ (2 * (UniqueFactorizationMonoid.normalizedFactors I).card)
              = (p ^ 2) ^ (UniqueFactorizationMonoid.normalizedFactors I).card := pow_mul p 2 _
            _ = Ideal.absNorm P₀ ^ (UniqueFactorizationMonoid.normalizedFactors I).card := by rw [hP₀_norm]
            _ = Ideal.absNorm (P₀ ^ (UniqueFactorizationMonoid.normalizedFactors I).card) := (map_pow _ _ _).symm
            _ = Ideal.absNorm I := by
                have hp' := Ideal.prod_normalizedFactors_eq_self hI_ne
                rw [hnf_eq, Multiset.prod_replicate] at hp'
                rw [hp']
            _ = p ^ k := hI
        exact Nat.pow_right_injective hp.out.two_le h1
    have hsum_eq : ∑ j ∈ Finset.range (k + 1),
        (quadChar (Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)) hfund p) ^ j = if Even k then (1 : ℂ) else 0 := by
      have : ∀ j ∈ Finset.range (k + 1),
          (quadChar (Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)) hfund p) ^ j = (-1 : ℂ) ^ j := fun j _ =>
        congrArg (· ^ j) hχ
      rw [Finset.sum_congr rfl this, hsum_neg_one k]
    rw [hsum_eq]
    by_cases hk_even : Even k
    · obtain ⟨m, rfl⟩ := hk_even
      have heqv : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ (m + m)} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨P₀ ^ m, by rw [map_pow, hP₀_norm, ← pow_mul]; congr 1; omega⟩
          left_inv := fun I => by
            obtain ⟨m', hm', h2m⟩ := hI_pow I.1 I.2
            have : m' = m := by omega
            subst this
            exact Subtype.ext hm'.symm
          right_inv := fun _ => rfl }
      have hcard : idealNormCount K (p ^ (m + m)) = 1 := by
        unfold idealNormCount
        rw [Nat.card_congr heqv, Nat.card_unique]
      have hev : Even (m + m) := ⟨m, rfl⟩
      simp only [hev, ↓reduceIte, hcard, Nat.cast_one]
    · have himp : IsEmpty {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} :=
        ⟨fun I => by
          obtain ⟨m, _, h2m⟩ := hI_pow I.1 I.2
          exact hk_even ⟨m, by omega⟩⟩
      have hcard : idealNormCount K (p ^ k) = 0 := by
        unfold idealNormCount
        simp
      simp only [hk_even, ↓reduceIte, hcard, Nat.cast_zero]
  · have hQ1_mem : Q₁ ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by rw [hmf]; simp
    have hQ2_mem : Q₂ ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := by rw [hmf]; simp
    let P₁ : Ideal (𝓞 K) := (e.symm ⟨Q₁, hQ1_mem⟩ : Ideal (𝓞 K))
    let P₂ : Ideal (𝓞 K) := (e.symm ⟨Q₂, hQ2_mem⟩ : Ideal (𝓞 K))
    have hP1_mem : P₁ ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := (e.symm ⟨Q₁, hQ1_mem⟩).prop
    have hP2_mem : P₂ ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := (e.symm ⟨Q₂, hQ2_mem⟩).prop
    have hP1_irred : Irreducible P₁ := hP_irred hP1_mem
    have hP2_irred : Irreducible P₂ := hP_irred hP2_mem
    have hP12_ne : P₁ ≠ P₂ := by
      intro heq
      have hsub : (e.symm ⟨Q₁, hQ1_mem⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) =
          e.symm ⟨Q₂, hQ2_mem⟩ := Subtype.ext heq
      have := e.symm.injective hsub
      exact hQne (congr_arg Subtype.val this)
    have hP1_norm : Ideal.absNorm P₁ = p := by
      have hn := hP_norm (e.symm ⟨Q₁, hQ1_mem⟩)
      rw [Equiv.apply_symm_apply] at hn
      simpa [hQ1deg] using hn
    have hP2_norm : Ideal.absNorm P₂ = p := by
      have hn := hP_norm (e.symm ⟨Q₂, hQ2_mem⟩)
      rw [Equiv.apply_symm_apply] at hn
      simpa [hQ2deg] using hn
    have hmem_two : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P = P₁ ∨ P = P₂ := by
      intro P hP
      have hm : (e ⟨P, hP⟩ : (ZMod p)[X]) ∈ ({Q₁, Q₂} : Finset _) := by
        rw [← hmf]; exact (e ⟨P, hP⟩).prop
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · left
        have : (⟨P, hP⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = e.symm ⟨Q₁, hQ1_mem⟩ :=
          e.injective (Subtype.ext (by simp [h1]))
        exact congr_arg Subtype.val this
      · right
        have : (⟨P, hP⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) = e.symm ⟨Q₂, hQ2_mem⟩ :=
          e.injective (Subtype.ext (by simp [h2]))
        exact congr_arg Subtype.val this
    have hI_form : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ k →
        ∃ j : Fin (k + 1), I = P₁ ^ (j : ℕ) * P₂ ^ (k - j) := by
      intro I hI
      have hI_ne : I ≠ ⊥ := by
        intro hbot
        rw [hbot, Ideal.absNorm_bot] at hI
        exact (pow_pos hp.out.pos k).ne hI
      let j := (UniqueFactorizationMonoid.normalizedFactors I).count P₁
      let m := (UniqueFactorizationMonoid.normalizedFactors I).count P₂
      have hnf_eq : UniqueFactorizationMonoid.normalizedFactors I =
          Multiset.replicate j P₁ + Multiset.replicate m P₂ := by
        ext R
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases hR1 : R = P₁
        · subst hR1; simp [j, hP12_ne.symm]
        · by_cases hR2 : R = P₂
          · subst hR2; simp [m, hP12_ne]
          · simp only [Ne.symm hR1, Ne.symm hR2, ↓reduceIte, add_zero]
            refine Multiset.count_eq_zero.mpr fun hR_mem => ?_
            rcases hmem_two R (mem_primesOver_of_mem_normalizedFactors_absNorm_prime_pow K hI hR_mem) with rfl | rfl
            · exact hR1 rfl
            · exact hR2 rfl
      have hI_eq : I = P₁ ^ j * P₂ ^ m := by
        have hp' := Ideal.prod_normalizedFactors_eq_self hI_ne
        rw [hnf_eq, Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate] at hp'
        exact hp'.symm
      have hjm : j + m = k := by
        have h1 : p ^ (j + m) = p ^ k := by
          calc p ^ (j + m) = p ^ j * p ^ m := pow_add p j m
            _ = Ideal.absNorm P₁ ^ j * Ideal.absNorm P₂ ^ m := by rw [hP1_norm, hP2_norm]
            _ = Ideal.absNorm (P₁ ^ j * P₂ ^ m) := by rw [map_mul, map_pow, map_pow]
            _ = Ideal.absNorm I := by rw [← hI_eq]
            _ = p ^ k := hI
        exact Nat.pow_right_injective hp.out.two_le h1
      rw [show m = k - j by omega] at hI_eq
      exact ⟨⟨j, by omega⟩, hI_eq⟩
    have hnorm_ideal : ∀ P : Ideal (𝓞 K), normalize P = P := fun P => by
      rw [normalize_apply, Subsingleton.elim (normUnit P) 1, Units.val_one, mul_one]
    have hnf_pow_mul : ∀ j m : ℕ,
        UniqueFactorizationMonoid.normalizedFactors (P₁ ^ j * P₂ ^ m) =
          Multiset.replicate j P₁ + Multiset.replicate m P₂ := by
      intro j m
      have hP1j_ne : P₁ ^ j ≠ 0 := pow_ne_zero j hP1_irred.ne_zero
      have hP2m_ne : P₂ ^ m ≠ 0 := pow_ne_zero m hP2_irred.ne_zero
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hP1j_ne hP2m_ne,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP1_irred,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hP2_irred,
        hnorm_ideal P₁, hnorm_ideal P₂,
        Multiset.nsmul_singleton, Multiset.nsmul_singleton]
    have heqv : Fin (k + 1) ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} :=
      { toFun := fun j => ⟨P₁ ^ (j : ℕ) * P₂ ^ (k - j), by
          rw [map_mul, map_pow, map_pow, hP1_norm, hP2_norm, ← pow_add,
            Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)]⟩
        invFun := fun I => ⟨min k ((UniqueFactorizationMonoid.normalizedFactors I.1).count P₁),
          Nat.lt_succ_of_le (min_le_left _ _)⟩
        left_inv := fun j => by
          ext1
          dsimp
          rw [hnf_pow_mul, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
          simp [hP12_ne.symm, Nat.lt_succ_iff.mp j.isLt]
        right_inv := fun I => by
          ext1
          dsimp
          obtain ⟨j₀, hj₀⟩ := hI_form I.1 I.2
          have hc : (UniqueFactorizationMonoid.normalizedFactors I.1).count P₁ = j₀ := by
            rw [hj₀, hnf_pow_mul, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
            simp only [hP12_ne.symm, ↓reduceIte, add_zero]
          rw [hc, min_eq_right (Nat.lt_succ_iff.mp j₀.isLt)]
          exact hj₀.symm }
    have hcard : idealNormCount K (p ^ k) = k + 1 := by
      unfold idealNormCount
      rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard, Nat.cast_add, Nat.cast_one]
    have hsum1 : ∑ j ∈ Finset.range (k + 1),
        (quadChar (Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)) hfund p) ^ j = (k : ℂ) + 1 := by
      have : ∀ j ∈ Finset.range (k + 1),
          (quadChar (Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)) hfund p) ^ j = 1 := fun j _ => by
        rw [hχ, one_pow]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
    exact hsum1.symm

/-- Two multiplicative functions on `ℕ` agreeing at `1` and all prime powers agree for all `n ≥ 1`. -/
private lemma eq_of_multiplicative_of_eq_prime_pow {f g : ℕ → ℂ}
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf_mul : ∀ {m n}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n)
    (hg_mul : ∀ {m n}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n)
    (hprime_pow : ∀ (p k : ℕ), p.Prime → f (p ^ k) = g (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → f n = g n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn1
    · rw [hf1, hg1]
    · let p := n.minFac
      let k := n.factorization p
      let m := n / p ^ k
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have hm_pos : 1 ≤ m := by
        have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) hpk_pos
      have hmul : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hn_ne : n ≠ 0 := by omega
      have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn_ne).pow_left k
      have hk_pos : 1 ≤ k := hp.factorization_pos_of_dvd hn_ne hpdvd
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := calc
        m = 1 * m := (one_mul m).symm
        _ < p ^ k * m := mul_lt_mul_of_pos_right hpk_gt1 hm_pos
        _ = n := hmul
      rw [← hmul, hf_mul hpk_pos hm_pos hcop, hg_mul hpk_pos hm_pos hcop,
        hprime_pow p k hp, ih m hm_lt hm_pos]

/-- **Factorization of the Dedekind Zeta Function of an Imaginary Quadratic Field**:
for every imaginary quadratic field `K` (`finrank ℚ K = 2`, `discr K < 0`), writing
`D := (-NumberField.discr K).natAbs`, for all `s : ℂ` with `1 < s.re`:
`NumberField.dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction (quadChar ...) s`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K < 0)
    {s : ℂ} (hs : 1 < s.re) :
    let D := (-NumberField.discr K).natAbs
    have hD : 0 < D := Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)
    have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := by
      have hfund0 := imagQuad_discr_isFundamental hdeg
      have heq : -(D : ℤ) = NumberField.discr K := by dsimp [D]; omega
      rwa [heq]
    NumberField.dedekindZeta K s =
      riemannZeta s * @DirichletCharacter.LFunction D ⟨hD.ne'⟩ (quadChar hD hfund) s := by
  dsimp only
  let D := (-NumberField.discr K).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)
  have : NeZero D := ⟨hD.ne'⟩
  have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := by
    have hfund0 := imagQuad_discr_isFundamental hdeg
    have heq : -(D : ℤ) = NumberField.discr K := by dsimp [D]; omega
    rwa [heq]
  let χ := quadChar hD hfund
  let f : ℕ → ℂ := fun n => (idealNormCount K n : ℂ)
  let g : ℕ → ℂ := LSeries.convolution (1 : ℕ → ℂ) (fun n => χ n)
  have hf1 : f 1 = 1 := by simp [f, idealNormCount_one]
  have hg1 : g 1 = 1 := by
    simp [g, LSeries.convolution_def, Nat.divisorsAntidiagonal_one]
  have hf_mul : ∀ {m n}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hm hn hcop
    dsimp [f]
    rw [idealNormCount_mul_of_coprime K hm hn hcop, Nat.cast_mul]
  have hg_mul : ∀ {m n}, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n _ _ hcop
    let oneA : ArithmeticFunction ℂ := toArithmeticFunction (1 : ℕ → ℂ)
    let χA : ArithmeticFunction ℂ := toArithmeticFunction (fun k => χ k)
    have honeA_mul : oneA.IsMultiplicative := by
      refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, fun {a b} ha hb _ => ?_⟩
      · simp [oneA, toArithmeticFunction]
      · simp [oneA, toArithmeticFunction, ha, hb]
    have hχA_mul : χA.IsMultiplicative :=
      DirichletCharacter.isMultiplicative_toArithmeticFunction χ
    have hconv : ArithmeticFunction.IsMultiplicative (oneA * χA) :=
      honeA_mul.mul hχA_mul
    change (oneA * χA) (m * n) = (oneA * χA) m * (oneA * χA) n
    exact hconv.map_mul_of_coprime hcop
  have hpp : ∀ p k : ℕ, p.Prime → f (p ^ k) = g (p ^ k) := by
    intro p k hp
    have : Fact p.Prime := ⟨hp⟩
    have hf_pp := idealNormCount_prime_pow hdeg hdiscr p k
    have hg_pp : g (p ^ k) = ∑ j ∈ Finset.range (k + 1), (χ p) ^ j := by
      dsimp [g]
      rw [LSeries.convolution_def]
      dsimp only
      have hbij : (p ^ k).divisorsAntidiagonal =
          (Finset.range (k + 1)).image (fun j => (p ^ (k - j), p ^ j)) := by
        ext ⟨a, b⟩
        simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hab, hpk0⟩
          have ha_dvd : a ∣ p ^ k := ⟨b, hab.symm⟩
          have hb_dvd : b ∣ p ^ k := ⟨a, by rw [mul_comm] at hab; exact hab.symm⟩
          obtain ⟨ja, hja, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
          obtain ⟨jb, hjb, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
          have hj_eq : ja + jb = k := by
            rw [← pow_add] at hab
            exact Nat.pow_right_injective hp.two_le hab
          refine ⟨jb, by omega, by simp [show k - jb = ja by omega]⟩
        · rintro ⟨j, hj, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          refine ⟨?_, (pow_pos hp.pos k).ne'⟩
          rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hj)]
      rw [hbij, Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [map_pow]
      · intro j₁ _ j₂ _ heq
        have h2 : p ^ j₁ = p ^ j₂ := (Prod.ext_iff.mp heq).2
        exact Nat.pow_right_injective hp.two_le h2
    dsimp [f]
    rw [hf_pp, hg_pp]
  have hfg : ∀ n : ℕ, 1 ≤ n → f n = g n :=
    eq_of_multiplicative_of_eq_prime_pow hf1 hg1 hf_mul hg_mul hpp
  have hL_eq : NumberField.dedekindZeta K s = LSeries g s := by
    rw [NumberField.dedekindZeta, LSeries]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn]
      congr 1
      exact hfg n (Nat.one_le_iff_ne_zero.mpr hn)
  have hs1 : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp) hs
  have hsχ : LSeriesSummable (fun n => χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  rw [hL_eq, LSeries_convolution' hs1 hsχ, DirichletCharacter.LFunction_eq_LSeries χ hs]
  congr 1
  rw [zeta_eq_tsum_one_div_nat_cpow hs, LSeries]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
  · simp [LSeries.term_of_ne_zero hn]

end DedekindZetaFactorization

/-! ## Section 8: Dirichlet Class Number Formula and Gauss's Effective Lower Bound under GRH -/

section GaussClassNumber

/-- **Dirichlet's Class Number Formula for Imaginary Quadratic Fields**:
for any imaginary quadratic field `K` (`finrank ℚ K = 2`, `discr K < 0`), writing
`D := (-NumberField.discr K).natAbs`,
`2 * π * classNumber K / (torsionOrder K * √D) = ‖LFunction χ_{-D} 1‖`. -/
theorem dirichlet_class_number_formula {K : Type*} [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K < 0) :
    let D := (-NumberField.discr K).natAbs
    have hD : 0 < D := Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)
    have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := by
      have hfund0 := imagQuad_discr_isFundamental hdeg
      have heq : -(D : ℤ) = NumberField.discr K := by dsimp [D]; omega
      rwa [heq]
    2 * Real.pi * (NumberField.classNumber K : ℝ) /
        ((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt D) =
      ‖@DirichletCharacter.LFunction D ⟨hD.ne'⟩ (quadChar hD hfund) 1‖ := by
  dsimp only
  let D := (-NumberField.discr K).natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)
  have : NeZero D := ⟨hD.ne'⟩
  have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := by
    have hfund0 := imagQuad_discr_isFundamental hdeg
    have heq : -(D : ℤ) = NumberField.discr K := by dsimp [D]; omega
    rwa [heq]
  let χ := quadChar hD hfund
  have hD3 : 3 ≤ D := by
    have hab := NumberField.abs_discr_gt_two (by omega : 1 < Module.finrank ℚ K)
    rw [abs_of_neg hdiscr] at hab
    dsimp [D]
    omega
  have hχ_ne : χ ≠ 1 := quadChar_ne_one hD3 hfund
  have hlim1 : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * NumberField.dedekindZeta K s)
      (𝓝[>] (1 : ℝ)) (𝓝 ((NumberField.dedekindZeta_residue K : ℝ) : ℂ)) :=
    NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hlim_zeta : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hof : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun s hs => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_one]
        exact ne_of_gt hs
    exact riemannZeta_residue_one.comp hof
  have hlim_L : Tendsto (fun s : ℝ => DirichletCharacter.LFunction χ (s : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) := by
    have hdiff := DirichletCharacter.differentiable_LFunction hχ_ne
    exact hdiff.continuous.continuousAt.tendsto.comp
      Complex.continuous_ofReal.continuousWithinAt.tendsto
  have hlim2 : Tendsto (fun s : ℝ => ((s : ℂ) - 1) * NumberField.dedekindZeta K s)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) := by
    have hprod : Tendsto (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)) *
        DirichletCharacter.LFunction χ (s : ℂ)) (𝓝[>] (1 : ℝ))
        (𝓝 (1 * DirichletCharacter.LFunction χ 1)) := hlim_zeta.mul hlim_L
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [dedekindZeta_eq_riemannZeta_mul_LFunction hdeg hdiscr (by simpa using hs), mul_assoc]
  have hres_eq : ((NumberField.dedekindZeta_residue K : ℝ) : ℂ) =
      DirichletCharacter.LFunction χ 1 :=
    tendsto_nhds_unique hlim1 hlim2
  have hres_norm : NumberField.dedekindZeta_residue K = ‖DirichletCharacter.LFunction χ 1‖ := by
    rw [← hres_eq, Complex.norm_real, Real.norm_of_nonneg (NumberField.dedekindZeta_residue_pos K).le]
  rw [← hres_norm, NumberField.dedekindZeta_residue_def]
  obtain ⟨hc, hr⟩ := imagQuad_places hdeg hdiscr
  have hreg := imagQuad_regulator_eq_one hdeg hdiscr
  have hD_abs : |(NumberField.discr K : ℝ)| = (D : ℝ) := by
    have hD_int : (D : ℤ) = -NumberField.discr K := by dsimp [D]; omega
    rw [abs_of_neg (by exact_mod_cast hdiscr), ← Int.cast_neg, ← hD_int, Int.cast_natCast]
  rw [hr, hc, hreg, hD_abs, pow_zero, pow_one, one_mul, mul_one]

/-- **Gauss's Effective Imaginary Quadratic Class Number Lower Bound under GRH**:
assuming `GRH`, there exists an effective constant `c > 0` such that every imaginary quadratic
field `K` (`finrank ℚ K = 2`, `discr K < 0`) satisfies
`c * √D / log (log D) ≤ classNumber K`, where `D = |discr K|`. -/
theorem gauss_classNumber_lower_bound (hGRH : GRH) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type*) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
        let D := (-NumberField.discr K).natAbs
        c * (Real.sqrt D / Real.log (Real.log D)) ≤ (NumberField.classNumber K : ℝ) := by
  obtain ⟨C₁, hC₁, hlow⟩ := littlewood_lower_bound hGRH
  refine ⟨C₁ / Real.pi, div_pos hC₁ Real.pi_pos, fun K _ _ hdeg hdiscr => ?_⟩
  dsimp only
  let D := (-NumberField.discr K).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)
  have hD3 : 3 ≤ D := by
    have hab := NumberField.abs_discr_gt_two (by omega : 1 < Module.finrank ℚ K)
    rw [abs_of_neg hdiscr] at hab
    dsimp [D]
    omega
  have hfund : Int.IsFundamentalDiscr (-(D : ℤ)) := by
    have hfund0 := imagQuad_discr_isFundamental hdeg
    have heq : -(D : ℤ) = NumberField.discr K := by dsimp [D]; omega
    rwa [heq]
  let χ := quadChar hD_pos hfund
  have : NeZero D := ⟨hD_pos.ne'⟩
  have hχ_ne : χ ≠ 1 := quadChar_ne_one hD3 hfund
  have hL_low : C₁ / Real.log (Real.log D) ≤ ‖DirichletCharacter.LFunction χ 1‖ :=
    hlow D hD3 χ hχ_ne
  have hcnf := dirichlet_class_number_formula hdeg hdiscr
  have htor : (2 : ℝ) ≤ NumberField.Units.torsionOrder K := by
    exact_mod_cast two_le_torsionOrder K
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD_pos)
  have hD_real : (3 : ℝ) ≤ D := by exact_mod_cast hD3
  have hlogD_gt1 : 1 < Real.log D := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hD_real)
  have hloglogD_pos : 0 < Real.log (Real.log D) := Real.log_pos hlogD_gt1
  calc (C₁ / Real.pi) * (Real.sqrt D / Real.log (Real.log D))
      = (Real.sqrt D / Real.pi) * (C₁ / Real.log (Real.log D)) := by ring
    _ ≤ (Real.sqrt D / Real.pi) * ‖DirichletCharacter.LFunction χ 1‖ := by
        exact mul_le_mul_of_nonneg_left hL_low (by positivity)
    _ = (2 * Real.sqrt D / (2 * Real.pi)) * ‖DirichletCharacter.LFunction χ 1‖ := by ring
    _ ≤ ((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt D / (2 * Real.pi)) *
          ‖DirichletCharacter.LFunction χ 1‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        gcongr
    _ = (NumberField.classNumber K : ℝ) := by
        dsimp only [D] at hcnf hsqrt_pos ⊢
        rw [← hcnf]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have htor_ne : (NumberField.Units.torsionOrder K : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_ne_zero K)
        field_simp [hpi_ne, hsqrt_pos.ne', htor_ne]

/-- Canonical imaginary quadratic field `ℚ(√-D)` associated to a positive fundamental
discriminant `-D`. -/
abbrev ImaginaryQuadraticField (D : ℕ) : Type :=
  QuadraticAlgebra ℚ ((-((D : ℤ) - (D % 2 : ℤ) ^ 2) / 4 : ℤ) : ℚ) ((D % 2 : ℕ) : ℚ)

section ConcreteFundamental

private lemma imagQuadField_discr_params {D : ℕ} (hfund : Int.IsFundamentalDiscr (-(D : ℤ))) :
    QuadraticAlgebra.discr ((-((D : ℤ) - (D % 2 : ℤ) ^ 2) / 4 : ℤ)) ((D % 2 : ℕ) : ℤ) =
      -(D : ℤ) := by
  have he4 := hfund.emod_four_eq_zero_or_one
  have hD4 : D % 4 = 0 ∨ D % 4 = 3 := by omega
  rw [QuadraticAlgebra.discr_def]
  rcases hD4 with h0 | h3
  · have hD2 : (D % 2 : ℕ) = 0 := by omega
    have hD2z : (D : ℤ) % 2 = 0 := by omega
    simp only [hD2, hD2z, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, zero_add]
    omega
  · have hD2 : (D % 2 : ℕ) = 1 := by omega
    have hD2z : (D : ℤ) % 2 = 1 := by omega
    simp only [hD2, hD2z, Nat.cast_one, one_pow]
    omega

private lemma imagQuadField_not_isSquare {D : ℕ} (hD : 0 < D)
    (hfund : Int.IsFundamentalDiscr (-(D : ℤ))) :
    ¬ IsSquare (QuadraticAlgebra.discr (((-((D : ℤ) - (D % 2 : ℤ) ^ 2) / 4 : ℤ) : ℚ))
      (((D % 2 : ℕ) : ℤ) : ℚ)) := by
  have hdiscr : QuadraticAlgebra.discr ((-((D : ℤ) - (D % 2 : ℤ) ^ 2) / 4 : ℤ)) ((D % 2 : ℕ) : ℤ) =
      -(D : ℤ) := imagQuadField_discr_params hfund
  rw [QuadraticAlgebra.discr_intCast, hdiscr]
  rintro ⟨r, hr⟩
  have hneg : -(D : ℚ) < 0 := by exact_mod_cast (by omega : -(D : ℤ) < 0)
  have hsq : 0 ≤ r * r := mul_self_nonneg r
  simp only [Int.cast_neg, Int.cast_natCast] at hr
  linarith

/-- Gauss's effective class number lower bound stated directly for every negative fundamental
discriminant `-D < 0` (constructing the imaginary quadratic field `K = ℚ(√-D)` with
`NumberField.discr K = -D`). -/
theorem gauss_fundamentalDiscr_classNumber_lower_bound (hGRH : GRH) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℕ), 0 < D → Int.IsFundamentalDiscr (-(D : ℤ)) →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K),
        Module.finrank ℚ K = 2 ∧ NumberField.discr K = -(D : ℤ) ∧
        c * (Real.sqrt D / Real.log (Real.log D)) ≤ (NumberField.classNumber K : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := gauss_classNumber_lower_bound hGRH
  refine ⟨c, hc, fun D hD hfund => ?_⟩
  let a : ℤ := -((D : ℤ) - (D % 2 : ℤ) ^ 2) / 4
  let b : ℤ := ((D % 2 : ℕ) : ℤ)
  have hnotSq : ¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ)) :=
    imagQuadField_not_isSquare hD hfund
  have hfact : Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ))) := ⟨hnotSq⟩
  have hnf : NumberField (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) := ⟨⟩
  let K := ImaginaryQuadraticField D
  have hdeg : Module.finrank ℚ (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) = 2 :=
    QuadraticAlgebra.finrank_eq_two (a : ℚ) (b : ℚ)
  have hdiscr_ab : QuadraticAlgebra.discr a b = -(D : ℤ) := imagQuadField_discr_params hfund
  have hfund_ab : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b) := by
    rw [hdiscr_ab]; exact hfund
  let eO : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] 𝓞 (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) :=
    QuadraticAlgebra.Int.algEquivIntegralClosure hfund_ab
  let θ : 𝓞 (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) := eO QuadraticAlgebra.omega
  have hω_sq : (QuadraticAlgebra.omega : QuadraticAlgebra ℤ a b) * QuadraticAlgebra.omega =
      algebraMap ℤ (QuadraticAlgebra ℤ a b) a + b • QuadraticAlgebra.omega := by
    ext <;> simp [QuadraticAlgebra.omega]
  have hθ_sq : θ * θ = algebraMap ℤ _ a + b • θ := by
    have := congr_arg eO hω_sq
    simpa [θ, map_add, map_mul, map_zsmul] using this
  have hli : LinearIndependent ℤ ![1, θ] := by
    rw [Fintype.linearIndependent_iff]
    intro α hα i
    have hsum : α 0 • (1 : QuadraticAlgebra ℤ a b) + α 1 • QuadraticAlgebra.omega = 0 := by
      apply eO.injective
      simpa [θ, Fin.sum_univ_two, map_add, map_zsmul, map_one, map_zero] using hα
    have hre : α 0 = 0 := by
      simpa [QuadraticAlgebra.re_omega] using congr_arg QuadraticAlgebra.re hsum
    have him : α 1 = 0 := by
      simpa [QuadraticAlgebra.im_omega] using congr_arg QuadraticAlgebra.im hsum
    fin_cases i
    · exact hre
    · exact him
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range ![1, θ]) := by
    intro x _
    let z := eO.symm x
    have hz : z = z.re • (1 : QuadraticAlgebra ℤ a b) + z.im • QuadraticAlgebra.omega := by
      ext <;> simp [QuadraticAlgebra.omega]
    have hx : x = z.re • (1 : 𝓞 (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ))) + z.im • θ := by
      have := congr_arg eO hz
      simpa [z, θ, map_add, map_zsmul, map_one] using this
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B₁ : Module.Basis (Fin 2) ℤ (𝓞 (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ))) :=
    Module.Basis.mk hli hspan
  have hB₁0 : B₁ 0 = 1 := Module.Basis.mk_apply hli hspan 0
  have hB₁1 : B₁ 1 = θ := Module.Basis.mk_apply hli hspan 1
  have hdiscr_K : NumberField.discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) = -(D : ℤ) := by
    rw [← NumberField.discr_eq_discr _ B₁, quad_basis_discr B₁ hB₁0 hB₁1 hθ_sq, hdiscr_ab]
  have hdiscr_neg : NumberField.discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) < 0 := by
    rw [hdiscr_K]; omega
  have h := hbound (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) hdeg hdiscr_neg
  have hDeq : (-NumberField.discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ))).natAbs = D := by
    rw [hdiscr_K]; omega
  refine ⟨QuadraticAlgebra ℚ (a : ℚ) (b : ℚ), inferInstance, inferInstance, hdeg, hdiscr_K, ?_⟩
  simpa [hDeq] using h

end ConcreteFundamental

/-- **Effective Solution to Gauss's Class Number Problem under GRH**:
given `GRH`, for every target class number `h₀ : ℕ`, there is an explicit threshold `D₀`
(effectively computable from Littlewood's constant) such that every imaginary quadratic field `K`
with `D₀ < (-NumberField.discr K).natAbs` satisfies `h₀ < NumberField.classNumber K`. -/
theorem gauss_class_number_problem_effective (hGRH : GRH) :
    ∃ D₀ : ℕ → ℕ, ∀ (h₀ : ℕ) (K : Type*) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → NumberField.discr K < 0 →
        D₀ h₀ < (-NumberField.discr K).natAbs →
        h₀ < NumberField.classNumber K := by
  obtain ⟨c, hc, hbound⟩ := gauss_classNumber_lower_bound hGRH
  refine ⟨fun h₀ => Nat.ceil ((4 * ((h₀ : ℝ) + 1) / c) ^ 4) + 3,
    fun h₀ K _ _ hdeg hdiscr hD_gt => ?_⟩
  let D := (-NumberField.discr K).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (neg_ne_zero.mpr hdiscr.ne)
  have hD3 : 3 ≤ D := by
    dsimp only [D] at hD_gt ⊢
    omega
  have hD_real : (3 : ℝ) ≤ D := by exact_mod_cast hD3
  have hlogD_gt1 : 1 < Real.log D := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hD_real)
  have hloglogD_pos : 0 < Real.log (Real.log D) := Real.log_pos hlogD_gt1
  have hlog_le_rpow : Real.log (Real.log D) ≤ 4 * (D : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (Real.log D) ≤ Real.log D :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : Real.log D = 4 * Real.log ((D : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow (by exact_mod_cast hD_pos)]
      ring
    have h3 : Real.log ((D : ℝ) ^ (1 / 4 : ℝ)) ≤ (D : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    linarith
  have hlow := hbound K hdeg hdiscr
  change c * (Real.sqrt D / Real.log (Real.log D)) ≤ (NumberField.classNumber K : ℝ) at hlow
  have hsqrt_eq : Real.sqrt D / (D : ℝ) ^ (1 / 4 : ℝ) = (D : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (D : ℝ) ^ (1 / 2 : ℝ) / (D : ℝ) ^ (1 / 4 : ℝ)
        = (D : ℝ) ^ ((1 / 2 : ℝ) - (1 / 4 : ℝ)) :=
          (Real.rpow_sub (by exact_mod_cast hD_pos) (1 / 2) (1 / 4)).symm
      _ = (D : ℝ) ^ (1 / 4 : ℝ) := by norm_num
  have hrpow_gt : 4 * ((h₀ : ℝ) + 1) / c < (D : ℝ) ^ (1 / 4 : ℝ) := by
    have hD_ceil : (4 * ((h₀ : ℝ) + 1) / c) ^ 4 < (D : ℝ) := by
      have h1 : ((Nat.ceil ((4 * ((h₀ : ℝ) + 1) / c) ^ 4) : ℕ) : ℝ) < (D : ℝ) := by
        exact_mod_cast (by dsimp only [D] at hD_gt ⊢; omega : Nat.ceil ((4 * ((h₀ : ℝ) + 1) / c) ^ 4) < D)
      exact (Nat.le_ceil _).trans_lt h1
    have hpow := Real.rpow_lt_rpow (by positivity) hD_ceil (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast (4 * ((h₀ : ℝ) + 1) / c) 4, ← Real.rpow_mul (by positivity)] at hpow
    simpa using hpow
  have hclass_gt : (h₀ : ℝ) < (NumberField.classNumber K : ℝ) := by
    calc (h₀ : ℝ) < (h₀ : ℝ) + 1 := by linarith
      _ = (c / 4) * (4 * ((h₀ : ℝ) + 1) / c) := by field_simp [hc.ne']
      _ < (c / 4) * (D : ℝ) ^ (1 / 4 : ℝ) := mul_lt_mul_of_pos_left hrpow_gt (by positivity)
      _ = (c / 4) * (Real.sqrt D / (D : ℝ) ^ (1 / 4 : ℝ)) := by rw [hsqrt_eq]
      _ = c * (Real.sqrt D / (4 * (D : ℝ) ^ (1 / 4 : ℝ))) := by ring
      _ ≤ c * (Real.sqrt D / Real.log (Real.log D)) := by
          gcongr
      _ ≤ (NumberField.classNumber K : ℝ) := hlow
  exact Nat.cast_lt.mp hclass_gt

end GaussClassNumber

end TensorConsequences.LittlewoodGaussClassNumber

