module

public import Mathlib

/-!
# Ankeny–Montgomery, Miller's Deterministic Primality Test, and Titchmarsh–Linnik under GRH

Conditional on OpenAI's Generalized Riemann Hypothesis (`OAI.GeneralizedRiemannHypothesis`,
matching `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` from
`lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean`), we prove three landmark theorems:

1. **Ankeny–Montgomery Least Character Nonresidue & Least Quadratic Nonresidue**
   (`ankeny_montgomery`, `least_quadratic_nonresidue`):
   For every nontrivial primitive Dirichlet character `χ` mod `q` (`q ≥ 2`), there exists
   `a ≥ 1` with `χ a ≠ 0`, `χ a ≠ 1`, and `a ≤ C * (log q)^2 * (log (log (q + 16)))^4`
   (with explicit `C = 2^60`). In particular, for every odd prime `p`, the least quadratic
   nonresidue `a` satisfies `a ≤ C * (log p)^2 * (log (log (p + 16)))^4`.
2. **Miller's Deterministic Primality Test (`PRIMES ∈ P` under GRH)**
   (`millerTest`, `miller_test_iff_prime`):
   An explicit computable test `millerTest (C n : ℕ) : Bool` checking Miller–Rabin strong
   probable prime conditions for bases `2 ≤ a ≤ min (n - 1) (millerBound C n)` with
   `millerBound C n = O((log n)^2 (log log (n + 16))^4)` such that for `C = 2^60`,
   `millerTest C n = true ↔ Nat.Prime n`.
3. **Titchmarsh–Linnik under GRH** (`titchmarsh_linnik`):
   For every `q ≥ 2` and `a` coprime to `q`, there exists a prime `p ≡ a [MOD q]` with
   `p ≤ C * φ(q)^2 * (log q)^6` (with explicit `C = 2^64`).
-/

@[expose] public section

namespace TensorConsequences.MillerAnkenyLinnik

open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology Set
open scoped Real ArithmeticFunction.Moebius LSeries.notation FourierTransform RealInnerProductSpace Interval

/-! ## Verbatim OAI Interface -/

namespace OAI

open scoped Classical

/-- Let `χ` be a Dirichlet character, `trivialZeros` is the set of trivial zeros of the
Dirichlet `L`-function of `χ` which is always a set of non-positive integers. -/
noncomputable def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

/-- Exact statement of `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`
from `ComparatorChallenges/ExtendedRiemannHypothesis.lean`. -/
def GeneralizedRiemannHypothesis : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ (s : ℂ), χ.LFunction s = 0 →
      s ∉ Int.cast '' trivialZeros χ → s.re = 1 / 2

end OAI

/-! ## Computable Miller–Rabin Primality Test Definitions -/

section MillerComputable

/-- Factor out all powers of `2` from a natural number `m`: returns `(s, d)` with
`m = 2 ^ s * d` and `Odd d` (for `m > 0`). -/
def splitTwoPow (m : ℕ) : ℕ × ℕ :=
  if h : m = 0 then (0, 0)
  else if m % 2 = 0 then
    let p := splitTwoPow (m / 2)
    (p.1 + 1, p.2)
  else (0, m)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)

/-- Fast binary modular exponentiation `a ^ e % n`. -/
def powMod (a e n : ℕ) : ℕ :=
  if he : e = 0 then 1 % n
  else
    let half := powMod a (e / 2) n
    let sq := (half * half) % n
    if e % 2 = 0 then sq else (a * sq) % n
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num)

/-- Computable Miller–Rabin strong probable prime test for base `a` modulo `n`. -/
def isStrongProbablePrime (n a : ℕ) : Bool :=
  if n ≤ 1 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else
    let sd := splitTwoPow (n - 1)
    let s := sd.1
    let d := sd.2
    powMod a d n == 1 || (List.range s).any (fun r => powMod a (2 ^ r * d) n == n - 1)

/-- Computable base bound `C * (log2 n + 1)^2 * (log2 (log2 (n + 16) + 2) + 1)^4`,
satisfying `millerBound C n = O((log n)^2 (log log (n + 16))^4)`. -/
def millerBound (C n : ℕ) : ℕ :=
  C * (Nat.log2 n + 1) ^ 2 * (Nat.log2 (Nat.log2 (n + 16) + 2) + 1) ^ 4

/-- Computable deterministic Miller primality test (testing strong probable prime bases
`2 ≤ a ≤ min (n - 1) (millerBound C n)`). -/
def millerTest (C n : ℕ) : Bool :=
  if n ≤ 1 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else (List.range (min (n - 1) (millerBound C n) + 1)).all (fun a =>
    if a < 2 then true else isStrongProbablePrime n a)

end MillerComputable

noncomputable section

/-! ## Part 1: Elementary `L(s, χ)` Growth on `Re s ≥ 1/4` -/

section LFunctionGrowth

/-- Partial sums of a nontrivial Dirichlet character mod `q` (`q ≥ 2`) are bounded in norm by `q`. -/
lemma norm_sum_Icc_dirichletChar_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ q := by
  have hsum_full : ∑ r ∈ Finset.range q, χ r = 0 := by
    have h0 : ∑ r : ZMod q, χ r = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have hq0 : 0 < q := NeZero.pos q
    rw [← h0]
    refine (Finset.sum_bij (fun (r : ZMod q) _ => r.val)
      (fun r _ => Finset.mem_range.mpr (ZMod.val_lt r))
      (fun r₁ _ r₂ _ h => ZMod.val_injective q h)
      (fun b hb => ⟨(b : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩)
      (fun r _ => by rw [ZMod.natCast_zmod_val])).symm
  have h_period : ∀ m : ℕ, ∑ k ∈ Finset.Ico m (m + q), χ k = 0 := by
    intro m
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h0 : ∑ r : ZMod q, χ r = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    have h1 : ∑ j ∈ Finset.range q, χ ((m + j : ℕ) : ZMod q) =
        ∑ r : ZMod q, χ ((m : ZMod q) + r) := by
      refine Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod q))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1' : (j₁ : ZMod q).val = (j₂ : ZMod q).val := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at h1')
        (fun r _ => ⟨r.val, Finset.mem_range.mpr (ZMod.val_lt r), by simp⟩)
        (fun j _ => by simp [Nat.cast_add])
    have h2 : ∑ r : ZMod q, χ ((m : ZMod q) + r) = ∑ r : ZMod q, χ r :=
      Fintype.sum_equiv (Equiv.addLeft (m : ZMod q))
        (fun r : ZMod q => χ ((m : ZMod q) + r)) (fun r : ZMod q => χ r) (fun _ => rfl)
    rw [h1, h2]
    exact h0
  have hχ0 : χ (0 : ℕ) = 0 := by
    have hq1 : q ≠ 1 := by omega
    simpa using χ.map_zero' hq1
  have h_range : ∑ k ∈ Finset.Icc 1 N, χ k = ∑ k ∈ Finset.range (N + 1), χ k := by
    have hset : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext; simp
    rw [hset, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), hχ0, zero_add]
  rw [h_range]
  have h_rem : ∑ k ∈ Finset.range (N + 1), χ k =
      ∑ k ∈ Finset.Ico (q * ((N + 1) / q)) (N + 1), χ k := by
    have h_split : ∀ t : ℕ, ∑ k ∈ Finset.range (q * t), χ k = 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [mul_add, mul_one, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le (q * t)) (Nat.le_add_right _ _),
          ← Finset.range_eq_Ico, ih, zero_add]
        exact h_period (q * t)
    have hle : q * ((N + 1) / q) ≤ N + 1 := Nat.mul_div_le (N + 1) q
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle,
      ← Finset.range_eq_Ico, h_split, zero_add]
  rw [h_rem]
  calc ‖∑ k ∈ Finset.Ico (q * ((N + 1) / q)) (N + 1), χ k‖
      ≤ ∑ k ∈ Finset.Ico (q * ((N + 1) / q)) (N + 1), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (q * ((N + 1) / q)) (N + 1), (1 : ℝ) := by
        gcongr with k _
        exact χ.norm_le_one k
    _ = ((N + 1 - q * ((N + 1) / q) : ℕ) : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        norm_cast
        have hq0 : 0 < q := by omega
        have := Nat.mod_lt (N + 1) hq0
        have := Nat.div_add_mod (N + 1) q
        omega

/-- Integral representation of `χ.LFunction` on `0 < s.re` for `q ≥ 2`, `χ ≠ 1`. -/
lemma LFunction_eq_mul_integral_of_re_pos {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s =
      s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k
  let G : ℂ → ℝ → ℂ := fun z t => S t * (t : ℂ) ^ (-(z + 1))
  let F : ℂ → ℂ := fun z => z * ∫ t in Set.Ioi (1 : ℝ), G z t
  have hS_bound : ∀ t : ℝ, ‖S t‖ ≤ q := fun t => norm_sum_Icc_dirichletChar_le hq hχ ⌊t⌋₊
  have hS_meas : Measurable S :=
    (measurable_of_countable (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, χ k)).comp Nat.measurable_floor
  have hG_meas : ∀ z : ℂ, AEStronglyMeasurable (G z) (volume.restrict (Set.Ioi (1 : ℝ))) := fun z =>
    (hS_meas.mul (by fun_prop)).aestronglyMeasurable
  have hG_int : ∀ z : ℂ, 0 < z.re → IntegrableOn (G z) (Set.Ioi (1 : ℝ)) := by
    intro z hz
    have h_dom : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-z.re - 1)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) zero_lt_one).const_mul _
    refine h_dom.mono' (hG_meas z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [neg_re, add_re, one_re, neg_add_rev]
    rw [show -1 + -z.re = -z.re - 1 by ring]
    exact mul_le_mul_of_nonneg_right (hS_bound t) (Real.rpow_nonneg ht0.le _)
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro z₀ hz₀
    have hz₀_re : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr_pos : 0 < r := by positivity
    let U : Set ℂ := Metric.ball z₀ r
    have hU_mem : U ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr_pos
    have hU_re : ∀ z ∈ U, r < z.re := by
      intro z hz
      have hdist : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have := (Complex.abs_re_le_norm (z - z₀)).trans_lt hdist
      rw [Complex.sub_re] at this
      linarith [(abs_lt.mp this).1, show r = z₀.re / 2 from rfl]
    let G' : ℂ → ℝ → ℂ := fun z t => S t * (-(Complex.log t) * (t : ℂ) ^ (-(z + 1)))
    have hG'_meas : AEStronglyMeasurable (G' z₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
      refine (hS_meas.mul ?_).aestronglyMeasurable
      have h_log_meas : Measurable (fun t : ℝ => Complex.log (t : ℂ)) :=
        Complex.measurable_log.comp Complex.continuous_ofReal.measurable
      exact h_log_meas.neg.mul (by fun_prop)
    -- Bound `(log t) * t^(-r/2)` by `1 / (r/2)` on `t > 1`
    let bound : ℝ → ℝ := fun t => (q : ℝ) * (2 / r) * t ^ (-r / 2 - 1)
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -r / 2 - 1 < -1) zero_lt_one).const_mul _
    have h_meas_near : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (G z) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      Eventually.of_forall fun z => hG_meas z
    have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ∀ z ∈ U, ‖G' z t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hlog_le : Real.log t ≤ t ^ (r / 2) / (r / 2) :=
        Real.log_le_rpow_div ht0.le (by positivity)
      have hz_re : r < z.re := hU_re z hz
      have h_cpow : ‖(t : ℂ) ^ (-(z + 1))‖ = t ^ (-z.re - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp [sub_eq_add_neg, add_comm]
      have h_logc : ‖-(Complex.log (t : ℂ))‖ = Real.log t := by
        rw [norm_neg, ← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hlog_nonneg]
      calc ‖G' z t‖
          = ‖S t‖ * (‖-(Complex.log (t : ℂ))‖ * ‖(t : ℂ) ^ (-(z + 1))‖) := by
              simp only [G', norm_mul]
        _ = ‖S t‖ * (Real.log t * t ^ (-z.re - 1)) := by rw [h_logc, h_cpow]
        _ ≤ (q : ℝ) * (Real.log t * t ^ (-z.re - 1)) := by
              gcongr
              exact hS_bound t
        _ ≤ (q : ℝ) * ((t ^ (r / 2) / (r / 2)) * t ^ (-r - 1)) := by
              have h_exp : t ^ (-z.re - 1) ≤ t ^ (-r - 1) :=
                Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
              gcongr
        _ = (q : ℝ) * (2 / r) * (t ^ (r / 2) * t ^ (-r - 1)) := by ring
        _ = bound t := by
              rw [← Real.rpow_add ht0]
              congr 2
              ring_nf
    have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ∀ z ∈ U, HasDerivAt (G · t) (G' z t) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have h1 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) z :=
        ((hasDerivAt_id z).add_const (1 : ℂ)).neg
      have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
          ((t : ℂ) ^ (-(z + 1)) * Complex.log t * (-1)) z :=
        h1.const_cpow (Or.inl ht_ne)
      refine (h2.const_mul (S t)).congr_deriv ?_
      simp only [G']
      ring
    have h_int_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hU_mem h_meas_near (hG_int z₀ hz₀_re) hG'_meas h_bound hbound_int h_diff).2
    exact ((hasDerivAt_id z₀).mul h_int_deriv).differentiableAt.differentiableWithinAt
  have h_eq_gt_one : ∀ z : ℂ, 1 < z.re → χ.LFunction z = F z := by
    intro z hz
    rw [LFunction_eq_LSeries χ hz]
    refine LSeries_eq_mul_integral (fun n => χ n) le_rfl (by linarith)
      (LSeriesSummable_of_one_lt_re χ hz) ?_
    refine Asymptotics.isBigO_iff.mpr ⟨(q : ℝ), Eventually.of_forall fun n => ?_⟩
    simpa using norm_sum_Icc_dirichletChar_le hq hχ n
  have h_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have h_conn : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have h_ev : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] F := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by simp : (1 : ℝ) < (2 : ℂ).re)) ?_
    intro z hz
    exact h_eq_gt_one z hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_LFunction hχ).differentiableOn.analyticOnNhd h_open)
    (hF_diff.analyticOnNhd h_open) h_conn (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) h_ev hs

/-- Elementary polynomial bound `‖χ.LFunction s‖ ≤ 4 * q * (‖s‖ + 1)` on `1/4 ≤ s.re`. -/
lemma norm_LFunction_le_of_one_fourth_le_re {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 4 * (q : ℝ) * (‖s‖ + 1) := by
  have hs_pos : 0 < s.re := by linarith
  rw [LFunction_eq_mul_integral_of_re_pos hq hχ hs_pos, norm_mul]
  have hint : ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖
      ≤ (q : ℝ) * (1 / s.re) := by
    have hrpow_eq : (q : ℝ) * (1 / s.re) = ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-s.re - 1) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one]
      simp only [Real.one_rpow]
      have hne : s.re ≠ 0 := hs_pos.ne'
      have hsub : -s.re - 1 + 1 = -s.re := by ring
      rw [hsub]
      field_simp
    rw [hrpow_eq]
    refine norm_integral_le_of_norm_le
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [neg_re, add_re, one_re, neg_add_rev]
    rw [show -1 + -s.re = -s.re - 1 by ring]
    exact mul_le_mul_of_nonneg_right (norm_sum_Icc_dirichletChar_le hq hχ ⌊t⌋₊)
      (Real.rpow_nonneg ht0.le _)
  calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * ((q : ℝ) * (1 / s.re)) := by gcongr
    _ ≤ ‖s‖ * ((q : ℝ) * 4) := by
        gcongr
        rw [one_div]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    _ ≤ 4 * (q : ℝ) * (‖s‖ + 1) := by
        have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        nlinarith [norm_nonneg s]

end LFunctionGrowth

/-! ## Part 2: GRH Zero-Freeness, Borel–Carathéodory, and Log-Derivative Bound -/

section LogDerivBound

/-- Under GRH, the L-function of any primitive character does not vanish on `1/2 < s.re`. -/
lemma LFunction_ne_zero_of_one_half_lt_re (hGRH : OAI.GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ_prim : χ.IsPrimitive)
    {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 := by
  intro h0
  have hs_not_triv : s ∉ Int.cast '' OAI.trivialZeros χ := by
    rintro ⟨n, hn, rfl⟩
    have hn_le : n ≤ 0 := by
      simp only [OAI.trivialZeros] at hn
      split_ifs at hn
      · rcases hn with ⟨m, rfl⟩; omega
      · rcases hn with ⟨m, rfl⟩; omega
      · rcases hn with ⟨m, rfl⟩; omega
    have hre : ((n : ℤ) : ℂ).re ≤ 0 := by
      simpa using (Int.cast_nonpos.mpr hn_le : (n : ℝ) ≤ 0)
    linarith
  have := hGRH q χ hχ_prim s h0 hs_not_triv
  linarith

/-- On `Re s = 2`, `‖χ.LFunction s‖ ≥ 1 / 2` (using `L(χ, s)⁻¹ = L(χ * μ, s)`). -/
lemma half_le_norm_LFunction_two_add {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (1 / 2 : ℝ) ≤ ‖χ.LFunction (2 + I * t)‖ := by
  have hs_re : (1 : ℝ) < (2 + I * t).re := by simp
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs_re
  rw [← LFunction_eq_LSeries χ hs_re] at hmul
  have hinv_norm : ‖LSeries (↗χ * ↗μ) (2 + I * t)‖ ≤ 2 := by
    have hsumm : LSeriesSummable (↗χ * ↗μ) (2 + I * t) := by
      refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs_re
      simp only [Pi.mul_apply, norm_mul]
      have h1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
      have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
        norm_cast
        exact ArithmeticFunction.abs_moebius_le_one
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    have hsum_inv : Summable (fun n : ℕ => ‖LSeries.term (↗χ * ↗μ) (2 + I * t) n‖) :=
      Summable.norm hsumm
    have h_zeta2 : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ (2 : ℕ)) := by
      have hz := Real.summable_one_div_nat_pow.mpr one_lt_two
      refine hz.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) ^ (2 : ℕ) := by positivity
      split_ifs <;> linarith
    calc ‖LSeries (↗χ * ↗μ) (2 + I * t)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (↗χ * ↗μ) (2 + I * t) n‖ :=
            norm_tsum_le_tsum_norm hsum_inv
      _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else 1 / (n : ℝ) ^ (2 : ℕ)) := by
            refine Summable.tsum_le_tsum (fun n => ?_) hsum_inv h_zeta2
            rcases eq_or_ne n 0 with rfl | hn
            · simp
            · rw [LSeries.term_of_ne_zero hn, norm_div,
                Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
              simp only [hn, ↓reduceIte, Pi.mul_apply, norm_mul, add_re, re_ofNat, mul_re, I_re, zero_mul,
                I_im, ofReal_re, ofReal_im, mul_zero, sub_self, add_zero, Real.rpow_two]
              have h1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
              have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
                norm_cast
                exact ArithmeticFunction.abs_moebius_le_one
              have h12 : ‖χ n‖ * ‖((μ n : ℤ) : ℂ)‖ ≤ 1 :=
                (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
              exact div_le_div_of_nonneg_right h12 (by positivity)
      _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 : ℕ) := by
            refine Summable.tsum_le_tsum (fun n => ?_) h_zeta2
              (Real.summable_one_div_nat_pow.mpr one_lt_two)
            have hpos : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) ^ (2 : ℕ) := by positivity
            split_ifs <;> linarith
      _ = Real.pi ^ 2 / 6 := by
            simpa using hasSum_zeta_two.tsum_eq
      _ ≤ 2 := by
            have hpi1 : 0 ≤ Real.pi := Real.pi_pos.le
            have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
            nlinarith
  have h1 : (1 : ℝ) = ‖χ.LFunction (2 + I * t)‖ *
      ‖LSeries (↗χ * ↗μ) (2 + I * t)‖ := by
    rw [← norm_mul, hmul, norm_one]
  have hLpos : 0 < ‖χ.LFunction (2 + I * t)‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  nlinarith

/-- Under GRH, Cauchy + Borel–Carathéodory bound on `-(L'/L)(s, χ)` on `1/2 + eps ≤ s.re ≤ 2`. -/
lemma norm_logDeriv_LFunction_le_of_le_two (hGRH : OAI.GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ_prim : χ.IsPrimitive)
    (hχ : χ ≠ 1) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1 / 2)
    {s : ℂ} (hs1 : 1 / 2 + eps ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ 48 * Real.log (40 * q * (|s.im| + 2)) / eps ^ 2 := by
  let t : ℝ := s.im
  let s₀ : ℂ := 2 + I * t
  set R : ℝ := 3 / 2 - eps / 4
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_gt : 1 < R := by dsimp only [R]; linarith
  have hU_simp : IsSimplyConnected (Metric.ball s₀ R) :=
    @SimplyConnectedSpace.ofContractible _ _
      ((convex_ball s₀ R).contractibleSpace (Metric.nonempty_ball.mpr hR_pos))
  have hU_open : IsOpen (Metric.ball s₀ R) := Metric.isOpen_ball
  have hU_ne0 : (0 : ℂ) ∉ χ.LFunction '' Metric.ball s₀ R := by
    rintro ⟨z, hz, hz0⟩
    have hre : 1 / 2 < z.re := by
      have hd : ‖z - s₀‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have := (Complex.abs_re_le_norm (z - s₀)).trans_lt hd
      rw [Complex.sub_re] at this
      have hs₀re : s₀.re = 2 := by simp [s₀]
      dsimp only [R] at this
      linarith [(abs_lt.mp this).1]
    exact LFunction_ne_zero_of_one_half_lt_re hGRH hχ_prim hre hz0
  obtain ⟨g, hg_cont, hg_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU_simp hU_open
    (differentiable_LFunction hχ).continuous.continuousOn hU_ne0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball s₀ R) := by
    intro z₀ hz₀
    have hL_ne : χ.LFunction z₀ ≠ 0 := fun h0 => hU_ne0 ⟨z₀, hz₀, h0⟩
    have h_ball_nhds : Metric.ball s₀ R ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds hz₀
    have h_cont_at : ContinuousAt (fun z => g z - g z₀) z₀ :=
      ((hg_cont.continuousAt h_ball_nhds).sub continuousAt_const)
    have h_small : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball s₀ R ∧ ‖g z - g z₀‖ < 1 := by
      have h_tend : Tendsto (fun z => g z - g z₀) (𝓝 z₀) (𝓝 0) := by
        simpa using h_cont_at.tendsto
      have h_mem := h_tend (Metric.ball_mem_nhds 0 zero_lt_one)
      filter_upwards [h_ball_nhds, h_mem] with z hz1 hz2
      exact ⟨hz1, by simpa [Metric.mem_ball, dist_eq_norm] using hz2⟩
    have h_eq_nhds : g =ᶠ[𝓝 z₀] fun z => g z₀ + Complex.log (χ.LFunction z / χ.LFunction z₀) := by
      filter_upwards [h_small] with z ⟨hz_ball, hz_norm⟩
      have hexp1 : Complex.exp (g z) = χ.LFunction z := hg_exp hz_ball
      have hexp2 : Complex.exp (g z₀) = χ.LFunction z₀ := hg_exp hz₀
      have hexp : Complex.exp (g z - g z₀) = χ.LFunction z / χ.LFunction z₀ := by
        rw [Complex.exp_sub, hexp1, hexp2]
      have him_lt : -Real.pi < (g z - g z₀).im ∧ (g z - g z₀).im ≤ Real.pi := by
        have habs : |(g z - g z₀).im| ≤ ‖g z - g z₀‖ := Complex.abs_im_le_norm _
        have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
        constructor <;> linarith [abs_le.mp (habs.trans hz_norm.le)]
      rw [← hexp, Complex.log_exp him_lt.1 him_lt.2]
      ring
    have h_diff_log : DifferentiableAt ℂ (fun z => g z₀ + Complex.log (χ.LFunction z / χ.LFunction z₀)) z₀ := by
      refine DifferentiableAt.const_add _ ?_
      have hdiv : DifferentiableAt ℂ (fun z => χ.LFunction z / χ.LFunction z₀) z₀ :=
        (differentiable_LFunction hχ z₀).div_const _
      have hslit : χ.LFunction z₀ / χ.LFunction z₀ ∈ Complex.slitPlane := by
        rw [div_self hL_ne]
        exact Complex.one_mem_slitPlane
      exact (Complex.differentiableAt_log hslit).comp z₀ hdiv
    exact (h_diff_log.congr_of_eventuallyEq h_eq_nhds).differentiableWithinAt
  let h : ℂ → ℂ := fun w => g (s₀ + w) - g s₀
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R) := by
    intro w hw
    have hw' : s₀ + w ∈ Metric.ball s₀ R := by simpa [Metric.mem_ball] using hw
    have hadd : HasDerivAt (fun x : ℂ => s₀ + x) 1 w := (hasDerivAt_id w).const_add s₀
    have hg_at : DifferentiableAt ℂ g (s₀ + w) :=
      (hg_diff (s₀ + w) hw').differentiableAt (Metric.isOpen_ball.mem_nhds hw')
    exact ((hg_at.comp w hadd.differentiableAt).sub_const (g s₀)).differentiableWithinAt
  have hh0 : h 0 = 0 := by simp [h]
  set M : ℝ := Real.log (40 * q * (|t| + 2))
  have hM_pos : 0 < M := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have : (0 : ℝ) ≤ |t| := abs_nonneg t
    nlinarith
  have hh_re : Set.MapsTo h (Metric.ball 0 R) {z : ℂ | z.re ≤ M} := by
    intro w hw
    have hw' : s₀ + w ∈ Metric.ball s₀ R := by simpa [Metric.mem_ball] using hw
    have hre_ge : 1 / 4 ≤ (s₀ + w).re := by
      have hd : ‖w‖ < R := mem_ball_zero_iff.mp hw
      have := (Complex.abs_re_le_norm w).trans_lt hd
      have hs₀re : s₀.re = 2 := by simp [s₀]
      rw [Complex.add_re, hs₀re]
      dsimp only [R] at this
      linarith [(abs_lt.mp this).1]
    have hnorm_bound : ‖χ.LFunction (s₀ + w)‖ ≤ 4 * (q : ℝ) * (‖s₀ + w‖ + 1) :=
      norm_LFunction_le_of_one_fourth_le_re hq hχ hre_ge
    have hs₀_norm : ‖s₀‖ ≤ 2 + |t| := by
      calc ‖(2 : ℂ) + I * t‖ ≤ ‖(2 : ℂ)‖ + ‖I * t‖ := norm_add_le _ _
        _ = 2 + |t| := by simp [Complex.norm_real, Real.norm_eq_abs]
    have hnorm_sum : ‖s₀ + w‖ + 1 ≤ 5 * (|t| + 2) := by
      have hw_lt : ‖w‖ < 3 / 2 := by
        have := mem_ball_zero_iff.mp hw
        dsimp only [R] at this
        linarith
      calc ‖s₀ + w‖ + 1 ≤ ‖s₀‖ + ‖w‖ + 1 := by gcongr; exact norm_add_le _ _
        _ ≤ (2 + |t|) + 3 / 2 + 1 := by linarith
        _ ≤ 5 * (|t| + 2) := by linarith [abs_nonneg t]
    have hexp_h : Complex.exp (h w) = χ.LFunction (s₀ + w) / χ.LFunction s₀ := by
      simp only [h, Complex.exp_sub]
      have hexp1 : Complex.exp (g (s₀ + w)) = χ.LFunction (s₀ + w) := hg_exp hw'
      have hexp2 : Complex.exp (g s₀) = χ.LFunction s₀ := hg_exp (Metric.mem_ball_self hR_pos)
      rw [hexp1, hexp2]
    have hLs₀_ge : (1 / 2 : ℝ) ≤ ‖χ.LFunction s₀‖ := half_le_norm_LFunction_two_add χ t
    have h_ratio : ‖χ.LFunction (s₀ + w) / χ.LFunction s₀‖ ≤ 40 * (q : ℝ) * (|t| + 2) := by
      rw [norm_div]
      calc ‖χ.LFunction (s₀ + w)‖ / ‖χ.LFunction s₀‖
          ≤ (4 * (q : ℝ) * (‖s₀ + w‖ + 1)) / (1 / 2) := by gcongr
        _ ≤ (4 * (q : ℝ) * (5 * (|t| + 2))) / (1 / 2) := by
              have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
              gcongr
        _ = 40 * (q : ℝ) * (|t| + 2) := by ring
    have h_exp_re : Real.exp (h w).re = ‖χ.LFunction (s₀ + w) / χ.LFunction s₀‖ := by
      rw [← Complex.norm_exp, hexp_h]
    simp only [Set.mem_ofPred_eq]
    rw [← Real.exp_le_exp, h_exp_re]
    calc ‖χ.LFunction (s₀ + w) / χ.LFunction s₀‖
        ≤ 40 * (q : ℝ) * (|t| + 2) := h_ratio
      _ = Real.exp M := (Real.exp_log (by
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq
          have : (0 : ℝ) ≤ |t| := abs_nonneg t
          positivity)).symm
  let c : ℂ := s - s₀
  have hc_norm : ‖c‖ ≤ 3 / 2 - eps := by
    have him : c.im = 0 := by simp [c, s₀, t]
    have hre : c.re = s.re - 2 := by simp [c, s₀]
    rw [← Complex.re_add_im c, him, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_real, Real.norm_eq_abs, hre, abs_of_nonpos (by linarith)]
    linarith
  have hsub : Metric.ball c (eps / 2) ⊆ Metric.ball 0 R := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hdist : ‖w - c‖ < eps / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    dsimp only [R]
    calc ‖w‖ = ‖(w - c) + c‖ := by ring_nf
      _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
      _ < eps / 2 + (3 / 2 - eps) := by linarith
      _ < 3 / 2 - eps / 4 := by linarith
  have hh_bound : ∀ w ∈ Metric.ball c (eps / 2), ‖h w‖ ≤ 12 * M / eps := by
    intro w hw
    have hw_R : w ∈ Metric.ball 0 R := hsub hw
    have hdist : ‖w - c‖ < eps / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
    have hw_le : ‖w‖ ≤ 3 / 2 - eps / 2 := by
      calc ‖w‖ ≤ ‖w - c‖ + ‖c‖ := by simpa using norm_add_le (w - c) c
        _ ≤ eps / 2 + (3 / 2 - eps) := by linarith
        _ = 3 / 2 - eps / 2 := by ring
    have hR_sub : eps / 4 ≤ R - ‖w‖ := by dsimp only [R]; linarith
    have hbc := Complex.borelCaratheodory_zero hM_pos hh_diff hh_re hR_pos hw_R hh0
    calc ‖h w‖ ≤ 2 * M * ‖w‖ / (R - ‖w‖) := hbc
      _ ≤ 2 * M * (3 / 2) / (eps / 4) := by
          gcongr
          · linarith
      _ = 12 * M / eps := by ring
  have h_maps_ball : Set.MapsTo h (Metric.ball c (eps / 2)) (Metric.closedBall (h c) (24 * M / eps)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hw1 := hh_bound w hw
    have hc1 := hh_bound c (Metric.mem_ball_self (by positivity))
    calc ‖h w - h c‖ ≤ ‖h w‖ + ‖h c‖ := norm_sub_le _ _
      _ ≤ 12 * M / eps + 12 * M / eps := add_le_add hw1 hc1
      _ = 24 * M / eps := by ring
  have h_deriv_le : ‖deriv h c‖ ≤ 48 * M / eps ^ 2 := by
    have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball (hh_diff.mono hsub) h_maps_ball (by positivity)
    calc ‖deriv h c‖ ≤ (24 * M / eps) / (eps / 2) := hsch
      _ = 48 * M / eps ^ 2 := by ring
  have h_deriv_eq : deriv h c = deriv χ.LFunction s / χ.LFunction s := by
    have hs_ball : s ∈ Metric.ball s₀ R := by
      have : c ∈ Metric.ball 0 R := hsub (Metric.mem_ball_self (by positivity))
      simpa [c, Metric.mem_ball, dist_eq_norm] using this
    have hg_at : DifferentiableAt ℂ g s :=
      (hg_diff s hs_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hs_ball)
    have hsc : s₀ + c = s := by simp [c]
    have h_comp : HasDerivAt (fun w : ℂ => g (s₀ + w) - g s₀) (deriv g s) c := by
      have hadd : HasDerivAt (fun w : ℂ => s₀ + w) 1 c := (hasDerivAt_id c).const_add s₀
      have hg_at' : DifferentiableAt ℂ g (s₀ + c) := by simpa [hsc] using hg_at
      have h1 : HasDerivAt (g ∘ fun w : ℂ => s₀ + w) (deriv g (s₀ + c) * 1) c :=
        hg_at'.hasDerivAt.comp c hadd
      simpa [Function.comp_def, hsc] using h1.sub_const (g s₀)
    have h_exp_nhds : (Complex.exp ∘ g) =ᶠ[𝓝 s] χ.LFunction := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs_ball] with z hz
      exact hg_exp hz
    have h_exp_deriv : deriv g s * Complex.exp (g s) = deriv χ.LFunction s := by
      have h1 : HasDerivAt (Complex.exp ∘ g) (Complex.exp (g s) * deriv g s) s :=
        (Complex.hasDerivAt_exp (g s)).comp s hg_at.hasDerivAt
      have h2 := h1.congr_of_eventuallyEq h_exp_nhds.symm
      rw [h2.deriv]
      ring
    have hLs_ne : χ.LFunction s ≠ 0 := fun h0 => hU_ne0 ⟨s, hs_ball, h0⟩
    have hexp_s : Complex.exp (g s) = χ.LFunction s := hg_exp hs_ball
    rw [h_comp.deriv, ← h_exp_deriv, hexp_s, mul_div_cancel_right₀ _ hLs_ne]
  simpa [h_deriv_eq, M, t] using h_deriv_le

end LogDerivBound

/-! ## Part 3: Smoothed Perron Kernel, Fourier Inversion, and Contour Shift -/

section PerronShift

/-- Smoothed Perron kernel `K(s) = 2 / (s * (s + 1) * (s + 2))` (inverse Mellin transform of `(1 - u)_+^2`). -/
def perronKernel (s : ℂ) : ℂ := 2 / (s * (s + 1) * (s + 2))

lemma perronKernel_eq_partial_frac {s : ℂ} (h0 : s ≠ 0) (h1 : s + 1 ≠ 0) (h2 : s + 2 ≠ 0) :
    perronKernel s = 1 / s - 2 / (s + 1) + 1 / (s + 2) := by
  simp only [perronKernel]
  field_simp
  ring

lemma norm_perronKernel_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖perronKernel s‖ ≤ 4 / (1 + s.im ^ 2) ^ (3 / 2 : ℝ) := by
  have hs0 : (1 / 2 : ℝ) ≤ ‖s‖ := by
    calc (1 / 2 : ℝ) ≤ s.re := hs
      _ ≤ |s.re| := le_abs_self _
      _ ≤ ‖s‖ := Complex.abs_re_le_norm s
  have h1 : 1 + s.im ^ 2 ≤ 4 * ‖s‖ ^ 2 := by
    have hnorm_sq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith
  have h2 : 1 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    have hnorm_sq : ‖s + 1‖ ^ 2 = (s.re + 1) ^ 2 + s.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hs1 : (1 : ℝ) ≤ s.re + 1 := by linarith
    nlinarith
  have h3 : 1 + s.im ^ 2 ≤ ‖s + 2‖ ^ 2 := by
    have hnorm_sq : ‖s + 2‖ ^ 2 = (s.re + 2) ^ 2 + s.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have hs2 : (1 : ℝ) ≤ s.re + 2 := by linarith
    nlinarith
  have hsq1 : (1 + s.im ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * ‖s‖ := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (1 + s.im ^ 2) ≤ Real.sqrt ((2 * ‖s‖) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * ‖s‖ := Real.sqrt_sq (by positivity)
  have hsq2 : (1 + s.im ^ 2) ^ (1 / 2 : ℝ) ≤ ‖s + 1‖ := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (1 + s.im ^ 2) ≤ Real.sqrt (‖s + 1‖ ^ 2) := Real.sqrt_le_sqrt h2
      _ = ‖s + 1‖ := Real.sqrt_sq (norm_nonneg _)
  have hsq3 : (1 + s.im ^ 2) ^ (1 / 2 : ℝ) ≤ ‖s + 2‖ := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (1 + s.im ^ 2) ≤ Real.sqrt (‖s + 2‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = ‖s + 2‖ := Real.sqrt_sq (norm_nonneg _)
  have hprod_ge : (1 + s.im ^ 2) ^ (3 / 2 : ℝ) ≤ 2 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖) := by
    have hpos : 0 < 1 + s.im ^ 2 := by positivity
    have hpow : (1 + s.im ^ 2) ^ (3 / 2 : ℝ) =
        (1 + s.im ^ 2) ^ (1 / 2 : ℝ) * (1 + s.im ^ 2) ^ (1 / 2 : ℝ) * (1 + s.im ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
      norm_num
    rw [hpow]
    have := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    have := mul_le_mul this hsq3 (by positivity) (by positivity)
    linarith
  have hden_pos : 0 < ‖s‖ * ‖s + 1‖ * ‖s + 2‖ := by
    have h_s0 : 0 < ‖s‖ := by linarith
    have h_s1 : 0 < ‖s + 1‖ := by linarith [hsq2, show 0 < (1 + s.im ^ 2) ^ (1 / 2 : ℝ) by positivity]
    have h_s2 : 0 < ‖s + 2‖ := by linarith [hsq3, show 0 < (1 + s.im ^ 2) ^ (1 / 2 : ℝ) by positivity]
    positivity
  rw [perronKernel, norm_div, Complex.norm_ofNat, norm_mul, norm_mul]
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  linarith

lemma norm_perronKernel_le_inv_sq {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖perronKernel s‖ ≤ 4 / (1 + s.im ^ 2) := by
  have h1 : 1 ≤ 1 + s.im ^ 2 := by linarith [sq_nonneg s.im]
  have hpow : 1 + s.im ^ 2 ≤ (1 + s.im ^ 2) ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (1 + s.im ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  exact (norm_perronKernel_le hs).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)

/-- Exact inverse Mellin transform of `perronKernel` via Fourier inversion on `ℝ` (for `1/2 ≤ σ`). -/
lemma invMellin_perronKernel {σ u : ℝ} (hσ : 1 / 2 ≤ σ) (hu : 0 < u) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (u : ℂ) ^ (σ + I * t) * perronKernel (σ + I * t) =
      if 1 ≤ u then (((1 - u⁻¹) ^ 2 : ℝ) : ℂ) else 0 := by
  have hσ_pos : 0 < σ := by linarith
  let φ : ℝ → ℂ := fun y =>
    if 0 ≤ y then (((1 - Real.exp (-y)) ^ 2 * Real.exp (-σ * y) : ℝ) : ℂ) else 0
  have hφ_nonpos : ∀ y : ℝ, y ≤ 0 → φ y = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy with rfl | hy'
    · simp [φ]
    · simp [φ, not_le.mpr hy']
  have hφ_cont : Continuous φ := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id fun y hy => ?_
    subst hy
    simp
  have hφ_int : Integrable φ := by
    rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 by ext x; simp,
      integrableOn_union]
    constructor
    · refine ((integrable_zero (ℝ) ℂ volume).integrableOn (s := Set.Iic 0)).congr_fun
        (fun y hy => (hφ_nonpos y hy).symm) measurableSet_Iic
    · refine (integrableOn_exp_mul_Ioi (by linarith : -σ < 0) 0).mono'
        hφ_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 ≤ y := le_of_lt hy
      simp only [φ, hy0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      have hexp_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
      have hsq : (1 - Real.exp (-y)) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (Real.exp_pos _).le hsq
  have hF_eq : ∀ w : ℝ, 𝓕 φ w = perronKernel (σ + 2 * Real.pi * I * w) := by
    intro w
    rw [Real.fourier_eq']
    have h_Ioi : (∫ y : ℝ, Complex.exp ((↑(-2 * Real.pi * ⟪y, w⟫)) * I) • φ y) =
        ∫ y in Set.Ioi (0 : ℝ), Complex.exp ((↑(-2 * Real.pi * ⟪y, w⟫)) * I) • φ y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      rw [Set.mem_Ioi, not_lt] at hy
      simp [hφ_nonpos y hy]
    rw [h_Ioi]
    let a₀ : ℂ := σ + 2 * Real.pi * I * w
    let a₁ : ℂ := σ + 1 + 2 * Real.pi * I * w
    let a₂ : ℂ := σ + 2 + 2 * Real.pi * I * w
    have ha₀ : (-a₀).re < 0 := by simp [a₀]; linarith
    have ha₁ : (-a₁).re < 0 := by simp [a₁]; linarith
    have ha₂ : (-a₂).re < 0 := by simp [a₂]; linarith
    have hint₀ := integrableOn_exp_mul_complex_Ioi ha₀ 0
    have hint₁ := integrableOn_exp_mul_complex_Ioi ha₁ 0
    have hint₂ := integrableOn_exp_mul_complex_Ioi ha₂ 0
    have h_eqOn : Set.EqOn
        (fun y : ℝ => Complex.exp ((↑(-2 * Real.pi * ⟪y, w⟫)) * I) • φ y)
        (fun y : ℝ => Complex.exp (-a₀ * y) - 2 * Complex.exp (-a₁ * y) + Complex.exp (-a₂ * y))
        (Set.Ioi (0 : ℝ)) := by
      intro y hy
      have hy0 : 0 ≤ y := le_of_lt hy
      have h_in : ⟪y, w⟫ = w * y := by simp [RCLike.inner_apply]
      simp only [φ, hy0, ↓reduceIte, smul_eq_mul, h_in]
      push_cast
      have h_alg : ((1 - Complex.exp (-(y : ℂ))) ^ 2 * Complex.exp (-(σ : ℂ) * y)) =
          Complex.exp (-(σ : ℂ) * y) - 2 * Complex.exp (-((σ : ℂ) + 1) * y) +
            Complex.exp (-((σ : ℂ) + 2) * y) := by
        have he1 : Complex.exp (-(y : ℂ)) ^ 2 = Complex.exp (-(2 : ℂ) * y) := by
          rw [sq, ← Complex.exp_add]; ring_nf
        have h_exp_split1 : Complex.exp (-((σ : ℂ) + 1) * y) = Complex.exp (-(y : ℂ)) * Complex.exp (-(σ : ℂ) * y) := by
          rw [← Complex.exp_add]; ring_nf
        have h_exp_split2 : Complex.exp (-((σ : ℂ) + 2) * y) = Complex.exp (-(2 : ℂ) * y) * Complex.exp (-(σ : ℂ) * y) := by
          rw [← Complex.exp_add]; ring_nf
        rw [sub_sq, one_pow, mul_one, he1, h_exp_split1, h_exp_split2, ← he1]
        ring
      rw [h_alg]
      have hm0 : Complex.exp (-(2 : ℂ) * Real.pi * (w * y) * I) * Complex.exp (-(σ : ℂ) * y) =
          Complex.exp (-a₀ * y) := by
        rw [← Complex.exp_add]; congr 1; simp only [a₀]; ring
      have hm1 : Complex.exp (-(2 : ℂ) * Real.pi * (w * y) * I) * (2 * Complex.exp (-((σ : ℂ) + 1) * y)) =
          2 * Complex.exp (-a₁ * y) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; simp only [a₁]; ring
      have hm2 : Complex.exp (-(2 : ℂ) * Real.pi * (w * y) * I) * Complex.exp (-((σ : ℂ) + 2) * y) =
          Complex.exp (-a₂ * y) := by
        rw [← Complex.exp_add]; congr 1; simp only [a₂]; ring
      have h_neg2 : ((-2 : ℂ) * Real.pi * (w * y) * I) = -(2 : ℂ) * Real.pi * (w * y) * I := by ring
      rw [h_neg2, mul_add, mul_sub, hm0, hm1, hm2]
    rw [setIntegral_congr_fun measurableSet_Ioi h_eqOn]
    have h_split_int :
        ∫ y in Set.Ioi (0 : ℝ), (Complex.exp (-a₀ * y) - 2 * Complex.exp (-a₁ * y) + Complex.exp (-a₂ * y)) =
          (∫ y in Set.Ioi (0 : ℝ), Complex.exp (-a₀ * y)) -
            2 * (∫ y in Set.Ioi (0 : ℝ), Complex.exp (-a₁ * y)) +
            (∫ y in Set.Ioi (0 : ℝ), Complex.exp (-a₂ * y)) := by
      have h_add := integral_add (f := fun y : ℝ => Complex.exp (-a₀ * y) - 2 * Complex.exp (-a₁ * y))
        (g := fun y : ℝ => Complex.exp (-a₂ * y)) (hint₀.sub (hint₁.const_mul 2)) hint₂
      have h_sub := integral_sub (f := fun y : ℝ => Complex.exp (-a₀ * y))
        (g := fun y : ℝ => 2 * Complex.exp (-a₁ * y)) hint₀ (hint₁.const_mul 2)
      rw [← integral_const_mul]
      simpa only [Pi.add_apply, Pi.sub_apply] using h_add.trans (congrArg (· + _) h_sub)
    rw [h_split_int]
    rw [integral_exp_mul_complex_Ioi ha₀ 0, integral_exp_mul_complex_Ioi ha₁ 0,
      integral_exp_mul_complex_Ioi ha₂ 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
    have hs0 : (σ : ℂ) + 2 * Real.pi * I * w ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hs1 : (σ : ℂ) + 2 * Real.pi * I * w + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hs2 : (σ : ℂ) + 2 * Real.pi * I * w + 2 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    rw [perronKernel_eq_partial_frac hs0 hs1 hs2]
    simp only [a₀, a₁, a₂]
    ring_nf
  have hF_int : Integrable (𝓕 φ) := by
    have h_dom : Integrable (fun w : ℝ => (4 : ℝ) * (1 + w ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 4
    have hF_meas : AEStronglyMeasurable (𝓕 φ) volume :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hφ_int).aestronglyMeasurable
    refine h_dom.mono' hF_meas (Eventually.of_forall fun w => ?_)
    rw [hF_eq w]
    have hre : 1 / 2 ≤ ((σ : ℂ) + 2 * Real.pi * I * w).re := by
      simpa using hσ
    have hkern := norm_perronKernel_le_inv_sq hre
    have him : ((σ : ℂ) + 2 * Real.pi * I * w).im = 2 * Real.pi * w := by
      simp [mul_assoc]
    rw [him] at hkern
    have hpi1 : 1 ≤ (2 * Real.pi) ^ 2 := by
      have := Real.two_le_pi
      nlinarith
    have hsq_le : 1 + w ^ 2 ≤ 1 + (2 * Real.pi * w) ^ 2 := by
      nlinarith [sq_nonneg w]
    calc ‖perronKernel (↑σ + 2 * ↑Real.pi * I * ↑w)‖
        ≤ 4 / (1 + (2 * Real.pi * w) ^ 2) := hkern
      _ ≤ 4 / (1 + w ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq_le
      _ = 4 * (1 + w ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hinv := hφ_cont.fourierInv_fourier_eq hφ_int hF_int
  have hinv_at := congrArg (fun f : ℝ → ℂ => f (Real.log u)) hinv
  rw [Real.fourierInv_eq'] at hinv_at
  simp_rw [hF_eq] at hinv_at
  have h_chg : ∫ w : ℝ, Complex.exp ((↑(2 * Real.pi * ⟪w, Real.log u⟫)) * I) •
      perronKernel (↑σ + 2 * ↑Real.pi * I * ↑w) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp ((Real.log u : ℂ) * (I * t)) * perronKernel (↑σ + I * t) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h_eq_integrand : ∀ w : ℝ,
        Complex.exp ((↑(2 * Real.pi * ⟪w, Real.log u⟫)) * I) • perronKernel (↑σ + 2 * ↑Real.pi * I * ↑w) =
        Complex.exp ((Real.log u : ℂ) * (I * ((2 * Real.pi * w : ℝ) : ℂ))) *
          perronKernel (↑σ + I * ((2 * Real.pi * w : ℝ) : ℂ)) := by
      intro w
      have h_in : ⟪w, Real.log u⟫ = Real.log u * w := by simp [RCLike.inner_apply]
      rw [smul_eq_mul, h_in]
      push_cast
      congr 2 <;> ring
    simp_rw [h_eq_integrand]
    rw [Measure.integral_comp_mul_left
      (fun t : ℝ => Complex.exp ((Real.log u : ℂ) * (I * t)) * perronKernel (↑σ + I * t))
      (2 * Real.pi)]
    rw [abs_inv, abs_of_pos h2pi_pos, inv_eq_one_div, Complex.real_smul]
  rw [h_chg] at hinv_at
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have h_mul_u : (u : ℂ) ^ (σ : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp ((Real.log u : ℂ) * (I * t)) * perronKernel (↑σ + I * t)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (u : ℂ) ^ (σ + I * t) * perronKernel (σ + I * t) := by
    rw [mul_left_comm, ← integral_const_mul]
    congr 2
    ext t
    rw [← mul_assoc, Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hu_ne,
      Complex.ofReal_log hu.le, ← Complex.exp_add]
    congr 2
    ring
  rw [← h_mul_u, hinv_at]
  by_cases hu1 : 1 ≤ u
  · have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    simp only [hu1, ↓reduceIte, φ, hlog0]
    rw [← Complex.ofReal_cpow hu.le, ← Complex.ofReal_mul]
    congr 1
    rw [Real.rpow_def_of_pos hu, Real.exp_neg (Real.log u), Real.exp_log hu]
    have hexp_cancel : Real.exp (Real.log u * σ) * Real.exp (-σ * Real.log u) = 1 := by
      rw [← Real.exp_add, show Real.log u * σ + -σ * Real.log u = 0 by ring, Real.exp_zero]
    calc Real.exp (Real.log u * σ) * ((1 - u⁻¹) ^ 2 * Real.exp (-σ * Real.log u))
        = (1 - u⁻¹) ^ 2 * (Real.exp (Real.log u * σ) * Real.exp (-σ * Real.log u)) := by ring
      _ = (1 - u⁻¹) ^ 2 := by rw [hexp_cancel, mul_one]
  · have hlog_neg : ¬ (0 ≤ Real.log u) := by
      rw [not_le]
      exact Real.log_neg hu (lt_of_not_ge hu1)
    simp only [hu1, ↓reduceIte, φ, hlog_neg, mul_zero]

/-- Smoothed Perron representation for `∑_{n ≤ X} χ(n) Λ(n) (1 - n / X)^2` along `Re s = 2`. -/
lemma perron_dirichlet_logDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, χ n * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(deriv χ.LFunction (2 + I * t) / χ.LFunction (2 + I * t)) *
          (X : ℂ) ^ (2 + I * t) * perronKernel (2 + I * t) := by
  have hX0 : 0 < X := by linarith
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX0.ne'
  let f : ℕ → ℝ → ℂ := fun n t =>
    LSeries.term (↗χ * ↗Λ) (2 + I * t) n * (X : ℂ) ^ (2 + I * t) * perronKernel (2 + I * t)
  have h_eq_integrand : ∀ t : ℝ,
      -(deriv χ.LFunction (2 + I * t) / χ.LFunction (2 + I * t)) *
        (X : ℂ) ^ (2 + I * t) * perronKernel (2 + I * t) = ∑' n : ℕ, f n t := by
    intro t
    have hs1 : (1 : ℝ) < (2 + I * t).re := by simp
    rw [deriv_LFunction_eq_deriv_LSeries χ hs1, LFunction_eq_LSeries χ hs1]
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
    have hneg : -(deriv (LSeries ↗χ) (2 + I * t) / LSeries ↗χ (2 + I * t)) =
        LSeries (↗χ * ↗Λ) (2 + I * t) := by
      rw [hL]; ring
    rw [hneg, LSeries, ← tsum_mul_right, ← tsum_mul_right]
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) volume := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [f, LSeries.term_zero, zero_mul]
      exact aestronglyMeasurable_const
    · have hcont : Continuous (fun t : ℝ => f n t) := by
        simp only [f, LSeries.term_of_ne_zero hn, perronKernel]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have h_pow1 : Continuous (fun t : ℝ => (n : ℂ) ^ (2 + I * t)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)
        have h_pow2 : Continuous (fun t : ℝ => (X : ℂ) ^ (2 + I * t)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl hX_ne)
        have h_ne0 : ∀ t : ℝ, (n : ℂ) ^ (2 + I * t) ≠ 0 := fun t =>
          Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
        have h_neK : ∀ t : ℝ, (2 + I * (t : ℂ)) * (2 + I * t + 1) * (2 + I * t + 2) ≠ 0 := by
          intro t h0
          rcases mul_eq_zero.mp h0 with h01 | h2
          · rcases mul_eq_zero.mp h01 with h0' | h1
            · have := congrArg Complex.re h0'; simp at this
            · have := congrArg Complex.re h1; simp at this; linarith
          · have := congrArg Complex.re h2; simp at this
        exact ((continuous_const.div h_pow1 h_ne0).mul h_pow2).mul
          (continuous_const.div (by fun_prop) h_neK)
      exact hcont.aestronglyMeasurable
  have h_inv_int : Integrable (fun t : ℝ => (4 : ℝ) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul 4
  have h_inv_lint_lt : (∫⁻ t : ℝ, ‖(4 : ℝ) * (1 + t ^ 2)⁻¹‖ₑ) < ⊤ :=
    h_inv_int.hasFiniteIntegral
  have h_lamm_summ : LSeriesSummable ↗Λ (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp : (1 : ℝ) < (2 : ℂ).re)
  have hf_norm_le : ∀ (n : ℕ) (t : ℝ),
      ‖f n t‖ₑ ≤ ENNReal.ofReal (X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖) * ‖(4 : ℝ) * (1 + t ^ 2)⁻¹‖ₑ := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hk : ‖perronKernel (2 + I * t)‖ ≤ 4 * (1 + t ^ 2)⁻¹ := by
        have hre : 1 / 2 ≤ (2 + I * t).re := by simp; norm_num
        simpa [div_eq_mul_inv] using norm_perronKernel_le_inv_sq hre
      have hXpow : ‖(X : ℂ) ^ (2 + I * t)‖ = X ^ 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
        simp
      have hterm : ‖LSeries.term (↗χ * ↗Λ) (2 + I * t) n‖ ≤ ‖LSeries.term ↗Λ (2 : ℂ) n‖ := by
        rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
          Complex.norm_natCast_cpow_of_pos hn0, Complex.norm_natCast_cpow_of_pos hn0]
        simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, add_re, re_ofNat, mul_re, I_re,
          zero_mul, I_im, ofReal_re, ofReal_im, mul_zero, sub_self, add_zero, Complex.re_ofNat,
          Real.rpow_two]
        have h_den_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        refine div_le_div_of_nonneg_right ?_ h_den_pos.le
        exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one n)
      have hprod : ‖f n t‖ ≤ (X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖) * ((4 : ℝ) * (1 + t ^ 2)⁻¹) := by
        simp only [f, norm_mul, hXpow]
        calc ‖LSeries.term (↗χ * ↗Λ) (2 + I * t) n‖ * X ^ 2 * ‖perronKernel (2 + I * t)‖
            ≤ (‖LSeries.term ↗Λ (2 : ℂ) n‖ * X ^ 2) * (4 * (1 + t ^ 2)⁻¹) := by
                gcongr
          _ = (X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖) * ((4 : ℝ) * (1 + t ^ 2)⁻¹) := by ring
      rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal hprod).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  have hf_tsum_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ, ‖f n t‖ₑ) ≠ ⊤ := by
    have h_le : ∀ n : ℕ, (∫⁻ t : ℝ, ‖f n t‖ₑ) ≤
        ENNReal.ofReal (X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖) * ∫⁻ t : ℝ, ‖(4 : ℝ) * (1 + t ^ 2)⁻¹‖ₑ := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono (hf_norm_le n)
    have h_sum_lt : (∑' n : ℕ, ENNReal.ofReal (X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖)) < ⊤ := by
      have hsumm_real : Summable (fun n : ℕ => X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖) :=
        h_lamm_summ.norm.mul_left _
      have h_eq : (∑' n : ℕ, ENNReal.ofReal (X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖)) =
          ENNReal.ofReal (∑' n : ℕ, X ^ 2 * ‖LSeries.term ↗Λ (2 : ℂ) n‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm_real).symm
      rw [h_eq]
      exact ENNReal.ofReal_lt_top
    refine ne_of_lt ((tsum_le_tsum h_le).trans_lt ?_)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top h_sum_lt h_inv_lint_lt
  simp_rw [h_eq_integrand]
  rw [integral_tsum hf_meas hf_tsum_ne_top, ← tsum_mul_left]
  have h_term_eval : ∀ n : ℕ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, f n t =
        if n ∈ Finset.Ioc 0 ⌊X⌋₊ then χ n * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hu_pos : 0 < X / n := div_pos hX0 hn_pos
      have h_integrand_n : ∀ t : ℝ,
          f n t = (χ n * (Λ n : ℂ)) * (((X / n : ℝ) : ℂ) ^ (2 + I * t) * perronKernel (2 + I * t)) := by
        intro t
        simp only [f, LSeries.term_of_ne_zero hn, Pi.mul_apply]
        have h_n_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have h_div_cpow : (X : ℂ) ^ (2 + I * t) / (n : ℂ) ^ (2 + I * t) = ((X / n : ℝ) : ℂ) ^ (2 + I * t) := by
          rw [Complex.cpow_def_of_ne_zero hX_ne,
            Complex.cpow_def_of_ne_zero h_n_ne,
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
            ← Complex.exp_sub, ← Complex.ofReal_log hX0.le, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hn_pos.le, ← Complex.ofReal_log hu_pos.le,
            Real.log_div hX0.ne' hn_pos.ne']
          push_cast
          congr 1
          ring
        rw [div_eq_mul_inv, mul_assoc, mul_assoc]
        congr 1
        rw [mul_left_comm, ← mul_assoc, ← div_eq_mul_inv, h_div_cpow]
      simp_rw [h_integrand_n]
      rw [integral_const_mul, mul_left_comm]
      have hM := invMellin_perronKernel (σ := 2) (u := X / n) (by norm_num) hu_pos
      simp only [Complex.ofReal_ofNat] at hM
      rw [hM]
      by_cases hle : n ≤ ⌊X⌋₊
      · have hu1 : 1 ≤ X / n := (one_le_div hn_pos).mpr ((Nat.le_floor_iff hX0.le).mp hle)
        have hmem : n ∈ Finset.Ioc 0 ⌊X⌋₊ := Finset.mem_Ioc.mpr ⟨hn0, hle⟩
        simp only [hu1, ↓reduceIte, hmem, inv_div]
      · have hnot : ¬ (1 ≤ X / n) := by
          rw [not_le, div_lt_one hn_pos]
          by_contra! hle'
          exact hle ((Nat.le_floor_iff hX0.le).mpr hle')
        have hnotmem : n ∉ Finset.Ioc 0 ⌊X⌋₊ := fun hm => hle (Finset.mem_Ioc.mp hm).2
        simp only [hnot, ↓reduceIte, hnotmem, mul_zero]
  simp_rw [h_term_eval]
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊X⌋₊) (fun n hn => by simp [hn])]
  exact (Finset.sum_congr rfl fun n hn => by simp [hn]).symm

private lemma log_mul_div_one_add_sq_rpow_le {q : ℕ} (hq : 2 ≤ q) (t : ℝ) :
    Real.log (40 * q * (|t| + 2)) / (1 + t ^ 2) ^ (3 / 2 : ℝ) ≤
      (Real.log (40 * q) + 4) * (1 + t ^ 2)⁻¹ := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.log_mul (by positivity) (by positivity), div_eq_mul_inv]
  have h_den : (1 + t ^ 2) ^ (3 / 2 : ℝ) = (1 + t ^ 2) * (1 + t ^ 2) ^ (1 / 2 : ℝ) := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [← Real.rpow_one_add' hpos.le (by norm_num)]
    norm_num
  have h_inv_le : ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    conv_lhs => rw [← Real.rpow_one (1 + t ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t]) (by norm_num)
  have hlog_t : Real.log (|t| + 2) ≤ 4 * (1 + t ^ 2) ^ (1 / 2 : ℝ) := by
    have h1 : Real.log (|t| + 2) ≤ (|t| + 2) ^ (1 / 2 : ℝ) / (1 / 2) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have h2 : |t| + 2 ≤ 4 * (1 + t ^ 2) := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have h3 : (|t| + 2) ^ (1 / 2 : ℝ) ≤ (4 * (1 + t ^ 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have h4 : (4 * (1 + t ^ 2)) ^ (1 / 2 : ℝ) = 2 * (1 + t ^ 2) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      norm_num
    linarith
  have h_t_rat : Real.log (|t| + 2) * ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ ≤ 4 * (1 + t ^ 2)⁻¹ := by
    rw [h_den, mul_inv, ← mul_assoc]
    calc Real.log (|t| + 2) * (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) ^ (1 / 2 : ℝ))⁻¹
        ≤ (4 * (1 + t ^ 2) ^ (1 / 2 : ℝ)) * (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) ^ (1 / 2 : ℝ))⁻¹ := by
            gcongr
      _ = 4 * (1 + t ^ 2)⁻¹ * ((1 + t ^ 2) ^ (1 / 2 : ℝ) * ((1 + t ^ 2) ^ (1 / 2 : ℝ))⁻¹) := by ring
      _ = 4 * (1 + t ^ 2)⁻¹ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
  have h40q : 0 ≤ Real.log (40 * (q : ℝ)) := Real.log_nonneg (by linarith)
  calc (Real.log (40 * q) + Real.log (|t| + 2)) * ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹
      = Real.log (40 * q) * ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ +
          Real.log (|t| + 2) * ((1 + t ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by ring
    _ ≤ Real.log (40 * q) * (1 + t ^ 2)⁻¹ + 4 * (1 + t ^ 2)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left h_inv_le h40q) h_t_rat
    _ = (Real.log (40 * q) + 4) * (1 + t ^ 2)⁻¹ := by ring

/-- Under GRH, shifting the Perron contour to `Re s = 1/2 + 1 / log X` gives the key character-weighted
von Mangoldt upper bound. -/
lemma perron_contour_shift (hGRH : OAI.GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hχ_prim : χ.IsPrimitive)
    (hχ : χ ≠ 1) {X : ℝ} (hX : 14 ≤ X) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, χ n * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)‖ ≤
      3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Real.log q := by
  have hX0 : 0 < X := by linarith
  have hX_gt_one : 1 < X := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have hexp2 : Real.exp 2 < 14 := by
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.lt_log_iff_exp_lt hX0).mpr (lt_of_lt_of_le hexp2 hX)
  set eps : ℝ := 1 / Real.log X
  have heps0 : 0 < eps := by positivity
  have heps1 : eps ≤ 1 / 2 := by
    dsimp only [eps]
    rw [one_div, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  set σ₁ : ℝ := 1 / 2 + eps
  have hσ₁_gt : 1 / 2 < σ₁ := by dsimp only [σ₁]; linarith
  have hσ₁_le : σ₁ ≤ 1 := by dsimp only [σ₁]; linarith
  let F : ℂ → ℂ := fun s => -(deriv χ.LFunction s / χ.LFunction s) * (X : ℂ) ^ s * perronKernel s
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hL_ne : χ.LFunction s ≠ 0 := LFunction_ne_zero_of_one_half_lt_re hGRH hχ_prim hs
    have hL_diff : DifferentiableAt ℂ χ.LFunction s := differentiable_LFunction hχ s
    have hd_diff : DifferentiableAt ℂ (deriv χ.LFunction) s :=
      (differentiable_LFunction hχ).deriv s
    have hX_diff : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
      (differentiableAt_id).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX0.ne'))
    have hs0 : s ≠ 0 := fun h => by subst h; simp at hs; linarith
    have hs1 : s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [show (1/2 : ℝ) < s.re from hs]
    have hs2 : s + 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [show (1/2 : ℝ) < s.re from hs]
    have hK_diff : DifferentiableAt ℂ perronKernel s := by
      refine (differentiableAt_const _).div ?_ (mul_ne_zero (mul_ne_zero hs0 hs1) hs2)
      fun_prop
    exact (((hd_diff.div hL_diff hL_ne).neg.mul hX_diff).mul hK_diff).differentiableWithinAt
  have hF_strip_bound : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 2 →
      ‖F s‖ ≤ (48 * Real.log (40 * q * (|s.im| + 2)) / eps ^ 2) * X ^ s.re *
        (4 / (1 + s.im ^ 2) ^ (3 / 2 : ℝ)) := by
    intro s hs1 hs2
    have hld := norm_logDeriv_LFunction_le_of_le_two hGRH hq hχ_prim hχ heps0 heps1 hs1 hs2
    have hXpow : ‖(X : ℂ) ^ s‖ = X ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos hX0 s
    have hK := norm_perronKernel_le (by linarith : 1 / 2 ≤ s.re)
    have hlog_nn : 0 ≤ Real.log (40 * q * (|s.im| + 2)) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have : 0 ≤ |s.im| := abs_nonneg _
      nlinarith
    simp only [F, norm_mul, norm_neg, hXpow]
    gcongr
  have hF_vert_int : ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 2 → Integrable (fun t : ℝ => F (σ + I * t)) := by
    intro σ hσ1 hσ2
    have h_meas : AEStronglyMeasurable (fun t : ℝ => F (σ + I * t)) volume := by
      have h_cont : Continuous (fun t : ℝ => F (σ + I * t)) := by
        refine hF_diff.continuousOn.comp_continuous (by fun_prop) fun t => ?_
        simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
          ofReal_im, mul_zero, sub_self, add_zero]
        linarith
      exact h_cont.aestronglyMeasurable
    set C_dom : ℝ := (48 * (Real.log (40 * q) + 4) / eps ^ 2) * X ^ σ * 4
    have h_dom : Integrable (fun t : ℝ => C_dom * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul C_dom
    refine h_dom.mono' h_meas (Eventually.of_forall fun t => ?_)
    have hre : (σ + I * t).re = σ := by simp
    have him : (σ + I * t).im = t := by simp
    have hb := hF_strip_bound (σ + I * t) (by linarith) (by linarith)
    rw [hre, him] at hb
    have hlog_rat := log_mul_div_one_add_sq_rpow_le hq t
    calc ‖F (σ + I * t)‖
        ≤ (48 * Real.log (40 * q * (|t| + 2)) / eps ^ 2) * X ^ σ *
            (4 / (1 + t ^ 2) ^ (3 / 2 : ℝ)) := hb
      _ = (48 / eps ^ 2 * X ^ σ * 4) * (Real.log (40 * q * (|t| + 2)) / (1 + t ^ 2) ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (48 / eps ^ 2 * X ^ σ * 4) * ((Real.log (40 * q) + 4) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hlog_rat (by positivity)
      _ = C_dom * (1 + t ^ 2)⁻¹ := by dsimp only [C_dom]; ring
  have h_rect : ∀ T : ℝ, 0 ≤ T →
      ((∫ x : ℝ in σ₁..2, F (x + (-T) * I)) - (∫ x : ℝ in σ₁..2, F (x + T * I)) +
        I • (∫ t : ℝ in -T..T, F (2 + t * I)) - I • (∫ t : ℝ in -T..T, F (σ₁ + t * I))) = 0 := by
    intro T hT
    have hdiff_rect : DifferentiableOn ℂ F ([[(σ₁ - I * T).re, (2 + I * T).re]] ×ℂ
        [[(σ₁ - I * T).im, (2 + I * T).im]]) := by
      refine hF_diff.mono fun z hz => ?_
      rw [Complex.mem_reProdIm] at hz
      have hre_mem := hz.1
      simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
        sub_zero, add_re, re_ofNat, add_zero] at hre_mem
      have hle : σ₁ ≤ (2 : ℝ) := by linarith
      rw [Set.uIcc_of_le hle] at hre_mem
      exact lt_of_lt_of_le hσ₁_gt hre_mem.1
    simpa [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (σ₁ - I * T) (2 + I * T) hdiff_rect
  have h_horiz_zero : ∀ b : ℝ, b = 1 ∨ b = -1 →
      Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..2, F (x + (b : ℂ) * (T : ℂ) * I)) atTop (𝓝 0) := by
    intro b hb
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h_bound_T : ∀ᶠ T : ℝ in atTop,
        ‖∫ x : ℝ in σ₁..2, F (x + (b : ℂ) * (T : ℂ) * I)‖ ≤
          2 * (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ 2 * (4 / (1 + T ^ 2)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
      have hle : σ₁ ≤ (2 : ℝ) := by linarith
      have h_int_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := 2)
        (f := fun x : ℝ => F (x + (b : ℂ) * (T : ℂ) * I))
        (C := (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ 2 * (4 / (1 + T ^ 2)))
        fun x hx => by
          rw [Set.uIoc_of_le hle] at hx
          have hre : (x + (b : ℂ) * (T : ℂ) * I).re = x := by simp
          have him : (x + (b : ℂ) * (T : ℂ) * I).im = b * T := by simp
          have him_abs : |(x + (b : ℂ) * (T : ℂ) * I).im| = T := by
            rw [him, abs_mul]
            rcases hb with rfl | rfl <;> simp [abs_of_nonneg (by linarith : 0 ≤ T)]
          have him_sq : (x + (b : ℂ) * (T : ℂ) * I).im ^ 2 = T ^ 2 := by
            rw [him, mul_pow]
            rcases hb with rfl | rfl <;> ring
          have hb_strip := hF_strip_bound (x + (b : ℂ) * (T : ℂ) * I) (by linarith [hx.1]) (by linarith [hx.2])
          rw [hre, him_abs, him_sq] at hb_strip
          have hX_mono : X ^ x ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt_one.le hx.2
          have hX_mono' : X ^ x ≤ X ^ (2 : ℕ) := by simpa [Real.rpow_two] using hX_mono
          have h_kern_mono : 4 / (1 + T ^ 2) ^ (3 / 2 : ℝ) ≤ 4 / (1 + T ^ 2) := by
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            conv_lhs => rw [← Real.rpow_one (1 + T ^ 2)]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg T]) (by norm_num)
          have hlog_pos : 0 ≤ Real.log (40 * q * (T + 2)) := by
            apply Real.log_nonneg
            have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
            have hT0 : 0 ≤ T := by linarith
            nlinarith
          calc ‖F (x + (b : ℂ) * (T : ℂ) * I)‖
              ≤ (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ x *
                  (4 / (1 + T ^ 2) ^ (3 / 2 : ℝ)) := hb_strip
            _ ≤ (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ (2 : ℕ) * (4 / (1 + T ^ 2)) := by
                  gcongr
      calc ‖∫ x : ℝ in σ₁..2, F (x + (b : ℂ) * (T : ℂ) * I)‖
          ≤ (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ 2 * (4 / (1 + T ^ 2)) * |2 - σ₁| := h_int_norm
        _ ≤ (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ 2 * (4 / (1 + T ^ 2)) * 2 := by
              have hC_nn : 0 ≤ 48 * Real.log (40 * q * (T + 2)) / eps ^ 2 * X ^ 2 * (4 / (1 + T ^ 2)) := by
                have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
                have hT0 : 0 ≤ T := by linarith
                have h1 : 0 ≤ Real.log (40 * (q : ℝ) * (T + 2)) := Real.log_nonneg (by nlinarith)
                positivity
              gcongr
              rw [abs_of_nonneg (by linarith)]
              linarith
        _ = 2 * (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ 2 * (4 / (1 + T ^ 2)) := by ring
    have h_tend_bound : Tendsto
        (fun T : ℝ => 2 * (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ 2 * (4 / (1 + T ^ 2)))
        atTop (𝓝 0) := by
      have h_log_tend : Tendsto (fun T : ℝ => Real.log (40 * q * (T + 2)) / (1 + T ^ 2)) atTop (𝓝 0) := by
        have h_sub2 : ∀ᶠ T : ℝ in atTop,
            0 ≤ Real.log (40 * q * (T + 2)) / (1 + T ^ 2) ∧
            Real.log (40 * q * (T + 2)) / (1 + T ^ 2) ≤ (Real.log (40 * q) + 8) * T⁻¹ := by
          filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT2
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
          refine ⟨div_nonneg (Real.log_nonneg (by nlinarith)) (by positivity), ?_⟩
          rw [Real.log_mul (by positivity) (by positivity)]
          have hl : Real.log (T + 2) ≤ 2 * (T + 2) ^ (1 / 2 : ℝ) := by
            linarith [Real.log_le_rpow_div (by positivity : 0 ≤ T + 2) (by norm_num : (0 : ℝ) < 1 / 2)]
          have hsq : (T + 2) ^ (1 / 2 : ℝ) ≤ 2 * T := by
            rw [← Real.sqrt_eq_rpow]
            calc Real.sqrt (T + 2) ≤ Real.sqrt ((2 * T) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = 2 * T := Real.sqrt_sq (by linarith)
          have hnum : Real.log (40 * q) + Real.log (T + 2) ≤ (Real.log (40 * q) + 8) * T := by
            have : Real.log (40 * (q : ℝ)) ≥ 0 := Real.log_nonneg (by linarith)
            nlinarith
          have hden : T ^ 2 ≤ 1 + T ^ 2 := by linarith
          calc (Real.log (40 * q) + Real.log (T + 2)) / (1 + T ^ 2)
              ≤ ((Real.log (40 * q) + 8) * T) / (T ^ 2) := by
                  gcongr
                  exact mul_nonneg (by have : 0 ≤ Real.log (40 * (q : ℝ)) := Real.log_nonneg (by linarith); linarith) (by linarith)
            _ = (Real.log (40 * q) + 8) * T⁻¹ := by
                  have hTne : T ≠ 0 := by linarith
                  field_simp
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
          (h_sub2.mono fun _ h => h.1) (h_sub2.mono fun _ h => h.2)
        have h_mul0 : Tendsto (fun T : ℝ => (Real.log (40 * q) + 8) * T⁻¹) atTop
            (𝓝 ((Real.log (40 * q) + 8) * 0)) :=
          tendsto_const_nhds.mul tendsto_inv_atTop_zero
        simpa using h_mul0
      have h_eq : (fun T : ℝ => 2 * (48 * Real.log (40 * q * (T + 2)) / eps ^ 2) * X ^ 2 * (4 / (1 + T ^ 2))) =
          fun T : ℝ => (2 * 48 / eps ^ 2 * X ^ 2 * 4) * (Real.log (40 * q * (T + 2)) / (1 + T ^ 2)) := by
        ext T; ring
      rw [h_eq]
      simpa using (tendsto_const_nhds.mul h_log_tend)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend_bound
      (Eventually.of_forall fun _ => norm_nonneg _) h_bound_T
  have h_vert_2 : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, F (2 + t * I)) atTop
      (𝓝 (∫ t : ℝ, F (2 + I * t))) := by
    have h_eq : (fun t : ℝ => F (2 + I * t)) = fun t : ℝ => F (2 + t * I) := by
      ext t; ring_nf
    rw [h_eq]
    refine intervalIntegral_tendsto_integral ?_ tendsto_neg_atTop_atBot tendsto_id
    simpa [mul_comm I] using hF_vert_int 2 (by linarith) le_rfl
  have h_vert_1 : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, F (σ₁ + t * I)) atTop
      (𝓝 (∫ t : ℝ, F (σ₁ + I * t))) := by
    have h_eq : (fun t : ℝ => F (σ₁ + I * t)) = fun t : ℝ => F (σ₁ + t * I) := by
      ext t; ring_nf
    rw [h_eq]
    refine intervalIntegral_tendsto_integral ?_ tendsto_neg_atTop_atBot tendsto_id
    simpa [mul_comm I] using hF_vert_int σ₁ le_rfl (by linarith)
  have h_eq_integrals : ∫ t : ℝ, F (2 + I * t) = ∫ t : ℝ, F (σ₁ + I * t) := by
    let I₂ := ∫ t : ℝ, F (2 + I * t)
    let I₁ := ∫ t : ℝ, F (σ₁ + I * t)
    have h_h1 : Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..2, F (x + (-1 : ℂ) * (T : ℂ) * I)) atTop (𝓝 0) :=
      by simpa using h_horiz_zero (-1) (Or.inr rfl)
    have h_h2 : Tendsto (fun T : ℝ => ∫ x : ℝ in σ₁..2, F (x + (1 : ℂ) * (T : ℂ) * I)) atTop (𝓝 0) :=
      by simpa using h_horiz_zero 1 (Or.inl rfl)
    have h_v2 : Tendsto (fun T : ℝ => I • ∫ t : ℝ in -T..T, F (2 + t * I)) atTop (𝓝 (I • I₂)) :=
      tendsto_const_nhds.smul h_vert_2
    have h_v1 : Tendsto (fun T : ℝ => I • ∫ t : ℝ in -T..T, F (σ₁ + t * I)) atTop (𝓝 (I • I₁)) :=
      tendsto_const_nhds.smul h_vert_1
    have h_12 : Tendsto (fun T : ℝ => (∫ x : ℝ in σ₁..2, F (x + (-1 : ℂ) * (T : ℂ) * I)) -
        (∫ x : ℝ in σ₁..2, F (x + (1 : ℂ) * (T : ℂ) * I))) atTop (𝓝 (0 - 0)) :=
      h_h1.sub h_h2
    have h_123 : Tendsto (fun T : ℝ => ((∫ x : ℝ in σ₁..2, F (x + (-1 : ℂ) * (T : ℂ) * I)) -
        (∫ x : ℝ in σ₁..2, F (x + (1 : ℂ) * (T : ℂ) * I))) +
        I • ∫ t : ℝ in -T..T, F (2 + t * I)) atTop (𝓝 (0 - 0 + I • I₂)) :=
      h_12.add h_v2
    have h_comb : Tendsto (fun T : ℝ => (((∫ x : ℝ in σ₁..2, F (x + (-1 : ℂ) * (T : ℂ) * I)) -
        (∫ x : ℝ in σ₁..2, F (x + (1 : ℂ) * (T : ℂ) * I))) +
        I • ∫ t : ℝ in -T..T, F (2 + t * I)) -
        I • ∫ t : ℝ in -T..T, F (σ₁ + t * I)) atTop (𝓝 (0 - 0 + I • I₂ - I • I₁)) :=
      h_123.sub h_v1
    have h_const0 : (fun T : ℝ => (((∫ x : ℝ in σ₁..2, F (x + (-1 : ℂ) * (T : ℂ) * I)) -
        (∫ x : ℝ in σ₁..2, F (x + (1 : ℂ) * (T : ℂ) * I))) +
        I • ∫ t : ℝ in -T..T, F (2 + t * I)) -
        I • ∫ t : ℝ in -T..T, F (σ₁ + t * I)) =ᶠ[atTop] fun _ => (0 : ℂ) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hr := h_rect T hT
      simpa [neg_one_mul, one_mul] using hr
    have h0 := tendsto_nhds_unique (h_comb.congr' h_const0) tendsto_const_nhds
    simp only [sub_zero, zero_add, sub_eq_zero, smul_eq_mul] at h0
    exact mul_left_cancel₀ I_ne_zero h0
  rw [perron_dirichlet_logDeriv χ (by linarith), show
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (2 + I * t) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (σ₁ + I * t) from congrArg _ h_eq_integrals]
  have hX_sigma : X ^ σ₁ = X ^ (1 / 2 : ℝ) * Real.exp 1 := by
    dsimp only [σ₁, eps]
    rw [Real.rpow_add hX0]
    congr 1
    rw [Real.rpow_def_of_pos hX0, mul_one_div, div_self (by linarith : Real.log X ≠ 0)]
  have h_integrand_bound : ∀ t : ℝ,
      ‖F (σ₁ + I * t)‖ ≤
        (192 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log (40 * q) + 4)) *
          (1 + t ^ 2)⁻¹ := by
    intro t
    have hb := hF_strip_bound (σ₁ + I * t) (by simp) (by simp; linarith)
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, add_im, mul_im, one_mul, zero_add] at hb
    rw [hX_sigma] at hb
    have h_eps_sq : (1 : ℝ) / eps ^ 2 = (Real.log X) ^ 2 := by
      simp [eps]
    have hlog_rat := log_mul_div_one_add_sq_rpow_le hq t
    calc ‖F (σ₁ + I * t)‖
        ≤ (48 * Real.log (40 * q * (|t| + 2)) / eps ^ 2) * (X ^ (1 / 2 : ℝ) * Real.exp 1) *
            (4 / (1 + t ^ 2) ^ (3 / 2 : ℝ)) := hb
      _ = (192 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (1 / eps ^ 2)) *
            (Real.log (40 * q * (|t| + 2)) / (1 + t ^ 2) ^ (3 / 2 : ℝ)) := by ring
      _ = (192 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) *
            (Real.log (40 * q * (|t| + 2)) / (1 + t ^ 2) ^ (3 / 2 : ℝ)) := by rw [h_eps_sq]
      _ ≤ (192 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2) *
            ((Real.log (40 * q) + 4) * (1 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hlog_rat (by positivity)
      _ = (192 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log (40 * q) + 4)) *
            (1 + t ^ 2)⁻¹ := by ring
  set C_final : ℝ := 192 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log (40 * q) + 4)
  have h_int_norm : ‖∫ t : ℝ, F (σ₁ + I * t)‖ ≤ C_final * Real.pi := by
    have h_pi : C_final * Real.pi = ∫ t : ℝ, C_final * (1 + t ^ 2)⁻¹ := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    rw [h_pi]
    exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C_final)
      (Eventually.of_forall h_integrand_bound)
  have h_2pi : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlog_q_le : Real.log (40 * q) + 4 ≤ 13 * Real.log q := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hlog2 : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    have hlogq : 0.69 < Real.log q := hlog2.trans_le (Real.log_le_log (by norm_num) hq2)
    have hlog40 : Real.log 40 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h27 : 2.71 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (40 : ℝ) < (2.71 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 := by gcongr
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hexp1_le : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [norm_mul, h_2pi]
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, F (σ₁ + I * t)‖
      ≤ (1 / (2 * Real.pi)) * (C_final * Real.pi) := by gcongr
    _ = C_final / 2 := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
    _ = 96 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log (40 * q) + 4) := by
        dsimp only [C_final]; ring
    _ ≤ 96 * 2.72 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (13 * Real.log q) := by
        have h1 : 0 ≤ Real.log (40 * (q : ℝ)) + 4 := by
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq
          have : 0 ≤ Real.log (40 * (q : ℝ)) := Real.log_nonneg (by linarith)
          linarith
        have h_nonneg : 0 ≤ 96 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by positivity
        have hexp_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
        have hstep1 : 96 * Real.exp 1 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log (40 * q) + 4) ≤
            96 * 2.72 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log (40 * q) + 4) := by
          gcongr
        have hstep2 : 96 * 2.72 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (Real.log (40 * q) + 4) ≤
            96 * 2.72 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * (13 * Real.log q) := by
          gcongr
        exact hstep1.trans hstep2
    _ = (96 * 2.72 * 13) * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Real.log q) := by ring
    _ ≤ 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Real.log q := by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
        have h_prod_nn : 0 ≤ X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Real.log q := by positivity
        have h_coeff : (96 * 2.72 * 13 : ℝ) ≤ 3500 := by norm_num
        calc (96 * 2.72 * 13) * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Real.log q)
            ≤ 3500 * (X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Real.log q) :=
              mul_le_mul_of_nonneg_right h_coeff h_prod_nn
          _ = 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Real.log q := by ring

end PerronShift

/-! ## Part 4: Elementary Lower Bound on Weighted `ψ` and Coprime Loss -/

section WeightedPsi

/-- Elementary Chebyshev lower bound: for `X ≥ 14`,
`(log 2 / 16) * X ≤ ∑_{n ≤ X} Λ(n) * (1 - n / X)^2`. -/
lemma weighted_psi_ge {X : ℝ} (hX : 14 ≤ X) :
    (Real.log 2 / 16) * X ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have h_half_ge : 7 ≤ ⌊X / 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  have h_sub : Finset.Ioc 0 ⌊X / 2⌋₊ ⊆ Finset.Ioc 0 ⌊X⌋₊ :=
    Finset.Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))
  have h_sum_ge : ∑ n ∈ Finset.Ioc 0 ⌊X / 2⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 ≤
      ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub fun n _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have h_term_ge : ∑ n ∈ Finset.Ioc 0 ⌊X / 2⌋₊, (1 / 4 : ℝ) * Λ n ≤
      ∑ n ∈ Finset.Ioc 0 ⌊X / 2⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_le : (n : ℝ) ≤ X / 2 :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by positivity))
    have h_ratio : (n : ℝ) / X ≤ 1 / 2 := (div_le_iff₀ hX0).mpr (by linarith)
    have h_sq : (1 / 4 : ℝ) ≤ (1 - (n : ℝ) / X) ^ 2 := by nlinarith
    rw [mul_comm (1 / 4 : ℝ) (Λ n)]
    exact mul_le_mul_of_nonneg_left h_sq ArithmeticFunction.vonMangoldt_nonneg
  have h_psi_eq : ∑ n ∈ Finset.Ioc 0 ⌊X / 2⌋₊, Λ n = Chebyshev.psi (⌊X / 2⌋₊ : ℕ) := by
    simp [Chebyshev.psi]
  have h_cheb := Chebyshev.psi_ge_of_seven_le h_half_ge
  have h_floor_gt : X / 4 ≤ (⌊X / 2⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor (X / 2)
    linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc (Real.log 2 / 16) * X = (1 / 4) * ((X / 4) * Real.log 2) := by ring
    _ ≤ (1 / 4) * ((⌊X / 2⌋₊ : ℝ) * Real.log 2) := by gcongr
    _ ≤ (1 / 4) * Chebyshev.psi (⌊X / 2⌋₊ : ℕ) := by gcongr
    _ = ∑ n ∈ Finset.Ioc 0 ⌊X / 2⌋₊, (1 / 4 : ℝ) * Λ n := by
        rw [← Finset.mul_sum, h_psi_eq]
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊X / 2⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 := h_term_ge
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 := h_sum_ge

/-- Bound on the contribution of `n` not coprime to `q` to `∑_{n ≤ X} Λ(n) * (1 - n / X)^2`. -/
lemma weighted_psi_noncoprime_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) {X : ℝ} (hX : 2 ≤ X) :
    ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
        Λ n * (1 - (n : ℝ) / X) ^ 2 ≤
      (Real.log X / Real.log 2) * Real.log q := by
  have hX0 : 0 < X := by linarith
  have hq0 : 0 < q := by omega
  have h_term_le : ∀ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
      Λ n * (1 - (n : ℝ) / X) ^ 2 ≤ Λ n := by
    intro n hn
    have hn_le : (n : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2).trans (Nat.floor_le hX0.le)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h_ratio0 : 0 ≤ (n : ℝ) / X := by positivity
    have h_ratio1 : (n : ℝ) / X ≤ 1 := (div_le_one hX0).mpr hn_le
    have h_sq1 : (1 - (n : ℝ) / X) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg h_sq1
  -- Embed `{n ∈ Ioc 0 ⌊X⌋₊ | ¬ Coprime n q ∧ IsPrimePow n}` into `q.primeFactors ×ˢ Icc 1 ⌊log X / log 2⌋₊`
  let S := (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q ∧ IsPrimePow n)
  have h_sub_sum : ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q), Λ n =
      ∑ n ∈ S, Λ n := by
    rw [← Finset.sum_filter_of_ne (p := fun n => IsPrimePow n)]
    · simp only [S, Finset.filter_filter]
    · intro n _ hn
      by_contra hnp
      exact hn (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp)
  let T := q.primeFactors ×ˢ Finset.Icc 1 ⌊Real.log X / Real.log 2⌋₊
  have h_inj : ∀ n ∈ S, ∃ p ∈ q.primeFactors, ∃ k ∈ Finset.Icc 1 ⌊Real.log X / Real.log 2⌋₊,
      p ^ k = n := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn.2.2 with ⟨p, k, hp, hk, rfl⟩
    have hp_nat : p.Prime := hp.nat_prime
    have hp_dvd : p ∣ q := by
      have hnot : ¬ Nat.Coprime (p ^ k) q := hn.2.1
      rw [Nat.coprime_pow_left_iff hk] at hnot
      exact hp_nat.dvd_iff_not_coprime.mpr hnot
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_nat, hp_dvd, hq0.ne'⟩
    have hpk_le : ((p ^ k : ℕ) : ℝ) ≤ X :=
      (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le hX0.le)
    have h2_le : (2 : ℝ) ^ k ≤ X := by
      calc (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := by
            gcongr; exact_mod_cast hp_nat.two_le
        _ ≤ X := by simpa using hpk_le
    have hk_le : k ≤ ⌊Real.log X / Real.log 2⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))]
      rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
      exact Real.log_le_log (by positivity) h2_le
    exact ⟨p, hp_mem, k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩
  have hS_le_T : ∑ n ∈ S, Λ n ≤ ∑ pk ∈ T, Real.log pk.1 := by
    have h_bij : ∑ n ∈ S, Λ n ≤ ∑ n ∈ T.image (fun pk => pk.1 ^ pk.2), Λ n := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      intro n hn
      obtain ⟨p, hp, k, hk, rfl⟩ := h_inj n hn
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨hp, hk⟩, rfl⟩
    refine h_bij.trans ?_
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    refine Finset.sum_le_sum fun pk hpk => ?_
    rw [Finset.mem_product] at hpk
    have hp_prime := Nat.prime_of_mem_primeFactors hpk.1
    have hk_pos : 0 < pk.2 := (Finset.mem_Icc.mp hpk.2).1
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
  have hT_eq : ∑ pk ∈ T, Real.log pk.1 =
      (⌊Real.log X / Real.log 2⌋₊ : ℝ) * ∑ p ∈ q.primeFactors, Real.log p := by
    simp only [T, Finset.sum_product, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have h_sum_pf : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    have h_prod_pos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have h_prod_eq : ∑ p ∈ q.primeFactors, Real.log p =
        Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
      rw [Real.log_prod fun p hp => (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    rw [h_prod_eq]
    refine Real.log_le_log h_prod_pos ?_
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)
  have h_floor_le : (⌊Real.log X / Real.log 2⌋₊ : ℝ) ≤ Real.log X / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))
  calc ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
        Λ n * (1 - (n : ℝ) / X) ^ 2
      ≤ ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q), Λ n :=
        Finset.sum_le_sum h_term_le
    _ = ∑ n ∈ S, Λ n := h_sub_sum
    _ ≤ ∑ pk ∈ T, Real.log pk.1 := hS_le_T
    _ = (⌊Real.log X / Real.log 2⌋₊ : ℝ) * ∑ p ∈ q.primeFactors, Real.log p := hT_eq
    _ ≤ (Real.log X / Real.log 2) * Real.log q := by
        have h_pf_nonneg : 0 ≤ ∑ p ∈ q.primeFactors, Real.log p :=
          Finset.sum_nonneg fun p hp => Real.log_nonneg (by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
        exact mul_le_mul h_floor_le h_sum_pf h_pf_nonneg
          (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num)))

end WeightedPsi

/-! ## Part 5: Ankeny–Montgomery & Least Quadratic Nonresidue under GRH -/

section AnkenyMontgomery

/-- Elementary lower bound `1 < log (log (q + 16))` for `q ≥ 2`. -/
lemma one_lt_log_log_add_sixteen {q : ℕ} (hq : 2 ≤ q) :
    1 < Real.log (Real.log ((q : ℝ) + 16)) := by
  have h1 : Real.exp 1 < (11 / 4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp (11 / 4 : ℝ) < 18 := by
    have hpow : (Real.exp (11 / 4 : ℝ)) ^ 4 < (18 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (11 / 4 : ℝ) = (11 : ℕ) * (1 : ℝ) by norm_num,
        Real.exp_nat_mul]
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc (Real.exp 1) ^ 11 < (2.72 : ℝ) ^ 11 := by
            exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < (18 : ℝ) ^ 4 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow
  have hq18 : (18 : ℝ) ≤ (q : ℝ) + 16 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h_log_gt_e : Real.exp 1 < Real.log ((q : ℝ) + 16) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le (lt_trans (Real.exp_lt_exp.mpr h1) h2) hq18)
  exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) h_log_gt_e)).mpr h_log_gt_e

/-- **Theorem 1a (Ankeny–Montgomery, explicit constant `2^60`)**:
Assuming `OAI.GeneralizedRiemannHypothesis`, for every `q ≥ 2` and every nontrivial primitive
Dirichlet character `χ` mod `q`, there exists `a ≥ 1` such that `χ a ≠ 0`, `χ a ≠ 1`, and
`a ≤ 2^60 * (log q)^2 * (log (log (q + 16)))^4`. -/
theorem ankeny_montgomery (hGRH : OAI.GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ_prim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ∃ a : ℕ, 1 ≤ a ∧ χ a ≠ 0 ∧ χ a ≠ 1 ∧
      (a : ℝ) ≤ (2 ^ 60 : ℝ) * (Real.log q) ^ 2 * (Real.log (Real.log ((q : ℝ) + 16))) ^ 4 := by
  set L₁ : ℝ := Real.log q
  set L₂ : ℝ := Real.log (Real.log ((q : ℝ) + 16))
  set X : ℝ := (2 ^ 60 : ℝ) * L₁ ^ 2 * L₂ ^ 4
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL₁_gt : 0.69 < L₁ := (Real.log_two_gt_d9.trans' (by norm_num)).trans_le
    (Real.log_le_log (by norm_num) hq2)
  have hL₂_gt : 1 < L₂ := one_lt_log_log_add_sixteen hq
  have hX_ge : 14 ≤ X := by
    dsimp only [X]
    have hL₁_sq : 0.69 ^ 2 ≤ L₁ ^ 2 := by nlinarith
    have hL₂_4 : 1 ≤ L₂ ^ 4 := by
      have : 1 ≤ L₂ ^ 2 := by nlinarith
      nlinarith
    have hmul : (2 ^ 60 : ℝ) * 0.69 ^ 2 * 1 ≤ (2 ^ 60 : ℝ) * L₁ ^ 2 * L₂ ^ 4 := by gcongr
    linarith [show (14 : ℝ) ≤ (2 ^ 60 : ℝ) * 0.69 ^ 2 * 1 by norm_num]
  have hX_pos : 0 < X := by linarith
  have hlogX_le : Real.log X ≤ 48 * L₂ := by
    have h_eq : Real.log X = Real.log (2 ^ 60 : ℝ) + 2 * Real.log L₁ + 4 * Real.log L₂ := by
      dsimp only [X]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      simp_rw [Real.log_pow]
      push_cast
      ring
    have h_c : Real.log (2 ^ 60 : ℝ) ≤ 42 * L₂ := by
      rw [show (2 ^ 60 : ℝ) = (2 : ℝ) ^ (60 : ℕ) by norm_num, Real.log_pow]
      push_cast
      have h2_lt : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
      linarith
    have h_l1 : Real.log L₁ ≤ L₂ := by
      dsimp only [L₂, L₁]
      exact Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith))
    have h_l2 : Real.log L₂ ≤ L₂ := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L₂)]
    linarith
  by_contra! h_none
  have h_cop_eq : ∀ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      χ n = if Nat.Coprime n q then 1 else 0 := by
    intro n hn
    have hn_mem := Finset.mem_Ioc.mp hn
    have hn_le : (n : ℝ) ≤ X := (Nat.cast_le.mpr hn_mem.2).trans (Nat.floor_le hX_pos.le)
    by_cases hcop : Nat.Coprime n q
    · split_ifs
      have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcop
      have hne0 : χ n ≠ 0 := by
        obtain ⟨u, hu_eq⟩ := hu
        rw [← hu_eq]
        intro h0
        have hnorm := congrArg norm h0
        rw [χ.unit_norm_eq_one u, norm_zero] at hnorm
        norm_num at hnorm
      by_contra h1
      exact absurd (h_none n hn_mem.1 hne0 h1) (not_lt.mpr hn_le)
    · split_ifs
      have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcop ((ZMod.isUnit_iff_coprime n q).mp hu)
      exact χ.map_nonunit hnu
  have h_sum_real : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, χ n * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) =
      (((∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => Nat.Coprime n q),
        Λ n * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) := by
    have h_cong : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, χ n * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
          if Nat.Coprime n q then (((Λ n * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [h_cop_eq n hn]
      split_ifs <;> simp
    rw [h_cong, ← Finset.sum_filter, Complex.ofReal_sum]
  have h_split : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 =
      ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => Nat.Coprime n q), Λ n * (1 - (n : ℝ) / X) ^ 2 +
      ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q), Λ n * (1 - (n : ℝ) / X) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h_cop_ge : (Real.log 2 / 16) * X - (Real.log X / Real.log 2) * L₁ ≤
      ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => Nat.Coprime n q), Λ n * (1 - (n : ℝ) / X) ^ 2 := by
    have h1 := weighted_psi_ge hX_ge
    have h2 := weighted_psi_noncoprime_le hq (by linarith : 2 ≤ X)
    linarith
  have h_perron := perron_contour_shift hGRH hq hχ_prim hχ hX_ge
  rw [h_sum_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))] at h_perron
  have h_main_ineq : (Real.log 2 / 16) * X ≤
      3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * L₁ + (Real.log X / Real.log 2) * L₁ := by
    linarith
  have hX_sqrt : X ^ (1 / 2 : ℝ) = (2 ^ 30 : ℝ) * L₁ * L₂ ^ 2 := by
    have h_sq : X = ((2 ^ 30 : ℝ) * L₁ * L₂ ^ 2) ^ 2 := by
      dsimp only [X]; ring
    rw [h_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have h_err1 : 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * L₁ ≤ (3500 * 48 ^ 2 / 2 ^ 30 : ℝ) * X := by
    rw [hX_sqrt]
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have h1 : (Real.log X) ^ 2 ≤ (48 * L₂) ^ 2 := pow_le_pow_left₀ hlogX_nn hlogX_le 2
    calc 3500 * ((2 ^ 30 : ℝ) * L₁ * L₂ ^ 2) * (Real.log X) ^ 2 * L₁
        ≤ 3500 * ((2 ^ 30 : ℝ) * L₁ * L₂ ^ 2) * (48 * L₂) ^ 2 * L₁ := by gcongr
      _ = (3500 * 48 ^ 2 / 2 ^ 30 : ℝ) * ((2 ^ 60 : ℝ) * L₁ ^ 2 * L₂ ^ 4) := by ring
      _ = (3500 * 48 ^ 2 / 2 ^ 30 : ℝ) * X := rfl
  have h_err2 : (Real.log X / Real.log 2) * L₁ ≤ (48 / (0.69 * 0.69 * 2 ^ 60) : ℝ) * X := by
    have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    have hL₁_sq : 1 ≤ L₁ / 0.69 := (one_le_div (by norm_num)).mpr hL₁_gt.le
    have hL₂_3 : 1 ≤ L₂ ^ 3 := by
      have : 1 ≤ L₂ ^ 2 := by nlinarith
      nlinarith
    calc (Real.log X / Real.log 2) * L₁
        ≤ ((48 * L₂) / 0.69) * L₁ := by gcongr
      _ = (48 / 0.69) * L₁ * L₂ := by ring
      _ ≤ (48 / 0.69) * (L₁ * (L₁ / 0.69)) * (L₂ * L₂ ^ 3) := by
            have h1 : 0 ≤ (48 / 0.69 : ℝ) * L₁ := by positivity
            have h2 : L₁ ≤ L₁ * (L₁ / 0.69) := le_mul_of_one_le_right (by linarith) hL₁_sq
            have h3 : L₂ ≤ L₂ * L₂ ^ 3 := le_mul_of_one_le_right (by linarith) hL₂_3
            calc (48 / 0.69) * L₁ * L₂
                ≤ (48 / 0.69) * (L₁ * (L₁ / 0.69)) * L₂ := by gcongr
              _ ≤ (48 / 0.69) * (L₁ * (L₁ / 0.69)) * (L₂ * L₂ ^ 3) := by gcongr
      _ = (48 / (0.69 * 0.69 * 2 ^ 60) : ℝ) * X := by dsimp only [X]; ring
  have h_lhs : (0.69 / 16 : ℝ) * X ≤ (Real.log 2 / 16) * X := by
    have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    gcongr
  have h_num : (3500 * 48 ^ 2 / 2 ^ 30 : ℝ) + (48 / (0.69 * 0.69 * 2 ^ 60) : ℝ) < 0.69 / 16 := by
    norm_num
  have h_comb : (0.69 / 16 : ℝ) * X ≤ ((3500 * 48 ^ 2 / 2 ^ 30 : ℝ) + (48 / (0.69 * 0.69 * 2 ^ 60) : ℝ)) * X := by
    linarith
  nlinarith

/-- **Theorem 1b (Least Quadratic Nonresidue under GRH)**:
For every odd prime `p`, there exists a quadratic nonresidue `a ≥ 1` mod `p` with
`a ≤ 2^60 * (log p)^2 * (log (log (p + 16)))^4`. -/
theorem least_quadratic_nonresidue (hGRH : OAI.GeneralizedRiemannHypothesis)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, 1 ≤ a ∧ ¬ p ∣ a ∧ ¬ IsSquare (a : ZMod p) ∧
      (a : ℝ) ≤ (2 ^ 60 : ℝ) * (Real.log p) ^ 2 * (Real.log (Real.log ((p : ℝ) + 16))) ^ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_ge : 2 ≤ p := hp.two_le
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  have hχ_ne1 : χ ≠ 1 := by
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hrc
    intro h1
    have hval : χ x = 1 := by
      rw [h1]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (by
        intro hx0; subst hx0; exact hx IsSquare.zero))
    have hqval : quadraticChar (ZMod p) x = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hx
    have h_eq : χ x = -1 := by
      simp only [χ, MulChar.ringHomComp_apply, hqval, map_neg, map_one]
    rw [hval] at h_eq
    norm_num at h_eq
  have hχ_prim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : χ.conductor ∣ p := χ.conductor_dvd_level
    have hne1 : χ.conductor ≠ 1 := fun hc =>
      hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc)
    exact (Nat.dvd_prime hp).mp hdvd |>.resolve_left hne1
  obtain ⟨a, ha1, ha_ne0, ha_ne1, ha_le⟩ := ankeny_montgomery hGRH hp_ge hχ_prim hχ_ne1
  refine ⟨a, ha1, ?_, ?_, ha_le⟩
  · intro hdvd
    apply ha_ne0
    have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hdvd
    rw [ha0]
    exact χ.map_zero' (by omega)
  · intro hsq
    apply ha_ne1
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      apply ha_ne0
      rw [h0]
      exact χ.map_zero' (by omega)
    have hq1 : quadraticChar (ZMod p) (a : ZMod p) = 1 :=
      (quadraticChar_one_iff_isSquare ha0).mpr hsq
    simp only [χ, MulChar.ringHomComp_apply, hq1, map_one]

end AnkenyMontgomery

/-! ## Part 6: Miller's Deterministic Primality Test (`PRIMES ∈ P` under GRH) -/

section MillerTest

lemma splitTwoPow_spec (m : ℕ) (hm : 0 < m) :
    m = 2 ^ (splitTwoPow m).1 * (splitTwoPow m).2 ∧ Odd (splitTwoPow m).2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm0 : m ≠ 0 := hm.ne'
    unfold splitTwoPow
    by_cases hmod : m % 2 = 0
    · simp only [hm0, ↓reduceDIte, hmod, ↓reduceIte]
      have hm2_pos : 0 < m / 2 := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hmod)) (by norm_num)
      have hm2_lt : m / 2 < m := Nat.div_lt_self hm (by norm_num)
      obtain ⟨h_eq, h_odd⟩ := ih (m / 2) hm2_lt hm2_pos
      refine ⟨?_, h_odd⟩
      rw [pow_succ', mul_assoc, ← h_eq]
      exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm
    · simp only [hm0, ↓reduceDIte, hmod, ↓reduceIte]
      exact ⟨by simp, Nat.odd_iff.mpr (by omega)⟩

lemma powMod_eq (a e n : ℕ) : powMod a e n = a ^ e % n := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    unfold powMod
    by_cases he : e = 0
    · subst he; simp
    · simp only [he, ↓reduceDIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num)
      rw [ih (e / 2) hlt]
      by_cases hmod : e % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have he_eq : e = e / 2 + e / 2 := by omega
        calc (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n
            = (a ^ (e / 2) * a ^ (e / 2)) % n := by simp [Nat.mul_mod]
          _ = a ^ (e / 2 + e / 2) % n := by rw [← pow_add]
          _ = a ^ e % n := by rw [← he_eq]
      · simp only [hmod, ↓reduceIte]
        have he_eq : e = e / 2 + e / 2 + 1 := by omega
        calc (a * (a ^ (e / 2) % n * (a ^ (e / 2) % n) % n)) % n
            = (a * (a ^ (e / 2) * a ^ (e / 2))) % n := by simp [Nat.mul_mod]
          _ = (a * a ^ (e / 2 + e / 2)) % n := by rw [pow_add]
          _ = a ^ (e / 2 + e / 2 + 1) % n := by rw [mul_comm, ← pow_succ]
          _ = a ^ e % n := by rw [← he_eq]

lemma isStrongProbablePrime_iff {n a : ℕ} (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1) :
    isStrongProbablePrime n a = true ↔
      (a ^ (splitTwoPow (n - 1)).2 % n = 1 ∨
        ∃ r < (splitTwoPow (n - 1)).1, a ^ (2 ^ r * (splitTwoPow (n - 1)).2) % n = n - 1) := by
  unfold isStrongProbablePrime
  have h1 : ¬ n ≤ 1 := by omega
  have h2 : (n == 2) = false := beq_false_of_ne (by omega)
  have h3 : (n % 2 == 0) = false := beq_false_of_ne (by omega)
  simp only [h1, ↓reduceIte, h2, h3, Bool.false_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, List.mem_range, powMod_eq]

lemma coprime_of_isStrongProbablePrime {n a : ℕ} (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1)
    (ha : isStrongProbablePrime n a = true) : Nat.Coprime a n := by
  rw [isStrongProbablePrime_iff hn3 hn_odd] at ha
  have hm_pos : 0 < n - 1 := by omega
  obtain ⟨h_eq, _⟩ := splitTwoPow_spec (n - 1) hm_pos
  set s := (splitTwoPow (n - 1)).1
  set d := (splitTwoPow (n - 1)).2
  have hpow1 : a ^ (n - 1) % n = 1 := by
    have hpow_zmod : ((a : ZMod n) ^ (n - 1)) = 1 := by
      rcases ha with hd | ⟨r, hr, hr_eq⟩
      · have hdz : ((a : ZMod n) ^ d) = 1 := by
          rw [← Nat.cast_pow, ← ZMod.natCast_mod, hd, Nat.cast_one]
        rw [h_eq, mul_comm, pow_mul, hdz, one_pow]
      · have hrz : ((a : ZMod n) ^ (2 ^ r * d)) = -1 := by
          rw [← Nat.cast_pow, ← ZMod.natCast_mod, hr_eq, Nat.cast_sub (by omega : 1 ≤ n),
            ZMod.natCast_self, zero_sub, Nat.cast_one]
        have h_sub : 1 ≤ s - r := by omega
        have h_exp : n - 1 = 2 ^ r * d * 2 ^ (s - r) := by
          rw [h_eq]; rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hr.le]
        rw [h_exp, pow_mul, hrz]
        have h_even : _root_.Even (2 ^ (s - r)) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        exact h_even.neg_one_pow
    have h_mod := congrArg ZMod.val hpow_zmod
    have : NeZero n := ⟨by omega⟩
    have h1_val : (1 : ZMod n).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    rw [← Nat.cast_pow, ZMod.val_natCast, h1_val] at h_mod
    exact h_mod
  have hdvd_one : Nat.gcd a n ∣ 1 := by
    have hn0 : n - 1 ≠ 0 := by omega
    have hg_dvd_a : Nat.gcd a n ∣ a ^ (n - 1) := dvd_pow (Nat.gcd_dvd_left a n) hn0
    have hg_dvd_n : Nat.gcd a n ∣ n := Nat.gcd_dvd_right a n
    have h_eq1 : a ^ (n - 1) = n * (a ^ (n - 1) / n) + 1 := by
      have hdm := Nat.div_add_mod (a ^ (n - 1)) n
      rw [hpow1] at hdm
      exact hdm.symm
    have hg_dvd_sum : Nat.gcd a n ∣ 1 :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_dvd_n (a ^ (n - 1) / n))).mp (h_eq1 ▸ hg_dvd_a)
    exact hg_dvd_sum
  exact Nat.dvd_one.mp hdvd_one

/-- For `n ≥ 2` prime, `millerTest C n = true` for any `C`. -/
lemma millerTest_of_prime (C : ℕ) {n : ℕ} (hn : n.Prime) : millerTest C n = true := by
  unfold millerTest
  have h1 : ¬ n ≤ 1 := by have := hn.two_le; omega
  by_cases hn2 : n = 2
  · subst hn2; simp
  · have hn3 : 3 ≤ n := by have := hn.two_le; omega
    have hn_odd : n % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
      · exfalso; exact hn2 (hn.eq_two_or_odd.resolve_right (by omega))
      · exact h1'
    have hb2 : (n == 2) = false := beq_false_of_ne hn2
    have hb3 : (n % 2 == 0) = false := beq_false_of_ne (by omega)
    simp only [h1, ↓reduceIte, hb2, hb3, Bool.false_eq_true, List.all_eq_true, List.mem_range,
      Nat.lt_succ_iff]
    intro a ha_le
    by_cases ha2 : a < 2
    · have : a ≤ 1 := by omega
      simp only [this, ↓reduceIte]
    · simp only [show ¬ a ≤ 1 by omega, ↓reduceIte]
      have ha_ge : 2 ≤ a := by omega
      have ha_lt_n : a < n := by omega
      rw [isStrongProbablePrime_iff hn3 hn_odd]
      have : Fact n.Prime := ⟨hn⟩
      have : NeZero n := ⟨hn.ne_zero⟩
      have : Fact (1 < n) := ⟨by omega⟩
      set s := (splitTwoPow (n - 1)).1
      set d := (splitTwoPow (n - 1)).2
      obtain ⟨h_eq, _⟩ := splitTwoPow_spec (n - 1) (by omega)
      have ha_ne0 : (a : ZMod n) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hflt : (a : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
      by_cases hd1 : (a : ZMod n) ^ d = 1
      · left
        have h1_val : (1 : ZMod n).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
        have := congrArg ZMod.val hd1
        rwa [← Nat.cast_pow, ZMod.val_natCast, h1_val] at this
      · right
        have hs_pos : 0 < s := by
          by_contra! hs0
          have hs_eq0 : s = 0 := by omega
          rw [show (splitTwoPow (n - 1)).1 = 0 from hs_eq0, pow_zero, one_mul] at h_eq
          dsimp only [d] at hd1
          rw [← h_eq] at hd1
          exact hd1 hflt
        -- Let `P r := (a : ZMod n) ^ (2 ^ r * d) = 1`; `¬ P 0` and `P s`
        have hPs : (a : ZMod n) ^ (2 ^ s * d) = 1 := by
          dsimp only [s, d]
          rwa [← h_eq]
        let S := (Finset.range (s + 1)).filter (fun r => (a : ZMod n) ^ (2 ^ r * d) ≠ 1)
        have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hd1⟩
        have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
        let r := S.max' hS_ne
        have hr_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
        have hr_lt_s : r < s := by
          have hr_le : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem.1)
          rcases eq_or_lt_of_le hr_le with heq | hlt
          · rw [← heq] at hPs
            exact absurd hPs hr_mem.2
          · exact hlt
        have hr1_eq1 : (a : ZMod n) ^ (2 ^ (r + 1) * d) = 1 := by
          by_contra hne
          have hmem' : r + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
          have := S.le_max' (r + 1) hmem'
          omega
        have hsq : ((a : ZMod n) ^ (2 ^ r * d)) ^ 2 = 1 := by
          rw [← pow_mul, show 2 ^ r * d * 2 = 2 ^ (r + 1) * d by ring]
          exact hr1_eq1
        have hpm : (a : ZMod n) ^ (2 ^ r * d) = 1 ∨ (a : ZMod n) ^ (2 ^ r * d) = -1 :=
          sq_eq_one_iff.mp hsq
        have hneg1 : (a : ZMod n) ^ (2 ^ r * d) = -1 := hpm.resolve_left hr_mem.2
        refine ⟨r, hr_lt_s, ?_⟩
        have hval := congrArg ZMod.val hneg1
        rw [← Nat.cast_pow, ZMod.val_natCast] at hval
        have hneg1_val : (-1 : ZMod n).val = n - 1 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          exact ZMod.val_neg_one k
        rwa [hneg1_val] at hval

/-- Helper: character duality for a proper subgroup `H` of `(ZMod n)ˣ` gives a nontrivial
Dirichlet character `ψ` mod `n` trivial on `H`. -/
lemma exists_dirichletChar_ne_one_of_subgroup_ne_top {n : ℕ} [NeZero n]
    {H : Subgroup (ZMod n)ˣ} (hH : H ≠ ⊤) :
    ∃ ψ : DirichletCharacter ℂ n, ψ ≠ 1 ∧ ∀ u ∈ H, ψ u = 1 := by
  let D := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ H).ofDual
  have hcard : Nat.card D = Nat.card ((ZMod n)ˣ ⧸ H) :=
    MulChar.card_subgroupOrderIsoSubgroupMulChar
  have : Fintype ((ZMod n)ˣ ⧸ H) := Fintype.ofFinite _
  have : Fintype D := Fintype.ofFinite _
  have hq_nontriv : 1 < Nat.card ((ZMod n)ˣ ⧸ H) := by
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
    obtain ⟨u, hu⟩ : ∃ u : (ZMod n)ˣ, u ∉ H := by
      by_contra! hall
      exact hH (by ext x; simp [hall x])
    refine ⟨1, QuotientGroup.mk u, ?_⟩
    intro heq
    apply hu
    have := (QuotientGroup.eq_one_iff u).mp heq.symm
    exact this
  rw [← hcard, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff] at hq_nontriv
  obtain ⟨ψ₁, ψ₂, hne⟩ := hq_nontriv
  by_cases h1 : (ψ₁ : DirichletCharacter ℂ n) = 1
  · refine ⟨ψ₂, fun h2 => hne (Subtype.ext (h1.trans h2.symm)), ?_⟩
    exact (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff).mp ψ₂.2
  · refine ⟨ψ₁, h1, ?_⟩
    exact (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff).mp ψ₁.2

/-- Key Miller witness construction: for every odd composite `n ≥ 3`, there exist `q ∣ n` (`2 ≤ q`)
and a nontrivial primitive character `χ : DirichletCharacter ℂ q` that evaluates to `1` on every
strong probable prime base `a` modulo `n`. -/
lemma exists_nontrivial_char_of_odd_composite {n : ℕ} (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1)
    (hn_comp : ¬ n.Prime) :
    ∃ (q : ℕ) (_ : NeZero q), 2 ≤ q ∧ q ∣ n ∧
      ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧
        ∀ a : ℕ, isStrongProbablePrime n a = true → χ a = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h_lift : ∃ ψ : DirichletCharacter ℂ n, ψ ≠ 1 ∧
      ∀ a : ℕ, isStrongProbablePrime n a = true → ψ a = 1 := by
    let H₁ : Subgroup (ZMod n)ˣ :=
      { carrier := {u : (ZMod n)ˣ | u ^ (n - 1) = 1}
        mul_mem' := fun {u v} hu hv => by simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [mul_pow, hu, hv, mul_one]
        one_mem' := by simp
        inv_mem' := fun {u} hu => by simp only [Set.mem_ofPred_eq] at hu ⊢; rw [inv_pow, hu, inv_one] }
    by_cases hH₁ : H₁ ≠ ⊤
    · obtain ⟨ψ, hψ_ne, hψ_triv⟩ := exists_dirichletChar_ne_one_of_subgroup_ne_top hH₁
      refine ⟨ψ, hψ_ne, fun a ha => ?_⟩
      have hcop := coprime_of_isStrongProbablePrime hn3 hn_odd ha
      have hu_unit : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
      obtain ⟨u, hu_eq⟩ := hu_unit
      have hu_mem : u ∈ H₁ := by
        rw [isStrongProbablePrime_iff hn3 hn_odd] at ha
        obtain ⟨h_eq, _⟩ := splitTwoPow_spec (n - 1) (by omega)
        set s := (splitTwoPow (n - 1)).1
        set d := (splitTwoPow (n - 1)).2
        have hu_pow : (u : ZMod n) ^ (n - 1) = 1 := by
          rw [hu_eq]
          rcases ha with hd | ⟨r, hr, hr_eq⟩
          · have hdz : ((a : ZMod n) ^ d) = 1 := by
              rw [← Nat.cast_pow, ← ZMod.natCast_mod, hd, Nat.cast_one]
            rw [h_eq, mul_comm, pow_mul, hdz, one_pow]
          · have hrz : ((a : ZMod n) ^ (2 ^ r * d)) = -1 := by
              rw [← Nat.cast_pow, ← ZMod.natCast_mod, hr_eq, Nat.cast_sub (by omega : 1 ≤ n),
                ZMod.natCast_self, zero_sub, Nat.cast_one]
            have h_exp : n - 1 = 2 ^ r * d * 2 ^ (s - r) := by
              rw [h_eq, mul_right_comm, ← pow_add, Nat.add_sub_of_le hr.le]
            rw [h_exp, pow_mul, hrz]
            exact (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))).neg_one_pow
        exact Units.ext (by simpa using hu_pow)
      rw [← hu_eq]
      exact hψ_triv u hu_mem
    · -- Case 2: Carmichael case (`∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1`)
      have h_all_fermat : ∀ u : (ZMod n)ˣ, u ^ (n - 1) = 1 := by
        intro u
        have htop : H₁ = ⊤ := not_not.mp hH₁
        have : u ∈ H₁ := htop ▸ Subgroup.mem_top u
        exact this
      -- Step 2a: `n` must be squarefree
      have h_sqfree : Squarefree n := by
        rw [Nat.squarefree_iff_prime_squarefree]
        rintro p hp ⟨k, hk⟩
        have hp_pos : 0 < p := hp.pos
        have hp2 : 2 ≤ p := hp.two_le
        let m := p * k
        have hm_eq : n = p * m := by rw [hk]; ring
        have hm_pos : 0 < m := by
          by_contra! hm0
          have : m = 0 := by omega
          rw [this, mul_zero] at hm_eq
          omega
        have hm_lt : m < n := by
          rw [hm_eq]
          exact lt_mul_of_one_lt_left hm_pos hp.one_lt
        have hcop_1m : Nat.Coprime (1 + m) n := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hgcd
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hgcd
          have hq_dvd_1m : q ∣ 1 + m := hq_dvd.trans (Nat.gcd_dvd_left _ _)
          have hq_dvd_n : q ∣ n := hq_dvd.trans (Nat.gcd_dvd_right _ _)
          have hq_dvd_m : q ∣ m := by
            rw [hm_eq] at hq_dvd_n
            rcases hq_prime.dvd_mul.mp hq_dvd_n with hqp | hqm
            · exact dvd_trans hqp (dvd_mul_right p k)
            · exact hqm
          have hq_dvd_1 : q ∣ 1 := (Nat.dvd_add_left hq_dvd_m).mp hq_dvd_1m
          exact hq_prime.not_dvd_one hq_dvd_1
        have hn_dvd_m2 : n ∣ m ^ 2 := by
          refine ⟨k, ?_⟩
          rw [hm_eq, sq]
          dsimp only [m]
          ring
        have h_pow_mod : ∀ t : ℕ, ((1 + m : ℕ) : ZMod n) ^ t = 1 + t * (m : ZMod n) := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
            have hm2_zero : (m : ZMod n) * (m : ZMod n) = 0 := by
              rw [← Nat.cast_mul, ← sq, ZMod.natCast_eq_zero_iff]
              exact hn_dvd_m2
            calc (1 + (t : ZMod n) * m) * (1 + m)
                = 1 + ((t : ZMod n) + 1) * m + (t : ZMod n) * (m * m) := by ring
              _ = 1 + ((t + 1 : ℕ) : ZMod n) * m := by rw [hm2_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
        obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime (1 + m) n).mpr hcop_1m
        have h_u_eq1 := congrArg Units.val (h_all_fermat u)
        rw [Units.val_pow_eq_pow_val, hu_eq, h_pow_mod (n - 1), Units.val_one] at h_u_eq1
        have hm_zero : ((n - 1 : ℕ) : ZMod n) * m = 0 := by
          linear_combination h_u_eq1
        have hm_eq_neg : ((n - 1 : ℕ) : ZMod n) * m = -(m : ZMod n) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub, Nat.cast_one]
          ring
        rw [hm_eq_neg, neg_eq_zero] at hm_zero
        have hn_dvd_m : n ∣ m := (ZMod.natCast_eq_zero_iff m n).mp hm_zero
        exact absurd (Nat.le_of_dvd hm_pos hn_dvd_m) (not_le.mpr hm_lt)
      -- Step 2b: `n` has at least two distinct prime factors
      have hpf_card : 2 ≤ n.primeFactors.card := by
        by_contra! hlt
        have hne_empty : n.primeFactors.Nonempty := by
          rw [Nat.nonempty_primeFactors]; omega
        rw [Nat.lt_succ_iff] at hlt
        have hcard1 : n.primeFactors.card = 1 := le_antisymm hlt hne_empty.card_pos
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        have hn_eq_p : n = p := by
          have hprod := Nat.prod_primeFactors_of_squarefree h_sqfree
          rw [hp, Finset.prod_singleton] at hprod
          exact hprod.symm
        exact hn_comp (hn_eq_p ▸ hp_prime)
      -- Step 2c: For each `p ∈ n.primeFactors`, `p - 1 ∣ n - 1`
      have hp_dvd_n1 : ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 := by
        intro p hp_mem
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
        have : Fact p.Prime := ⟨hp_prime⟩
        have : NeZero p := ⟨hp_prime.ne_zero⟩
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hp_dvd g
        have hu_pow := congrArg (ZMod.unitsMap hp_dvd) (h_all_fermat u)
        rw [map_pow, hu, map_one] at hu_pow
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
        rw [← hord]
        exact orderOf_dvd_of_pow_eq_one hu_pow
      -- Step 2d: Minimum 2-adic valuation of `p - 1` over `p ∈ n.primeFactors`
      have hpf_ne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      let v2 : ℕ → ℕ := fun p => (splitTwoPow (p - 1)).1
      obtain ⟨p₁, hp₁_mem, hp₁_min⟩ := Finset.exists_min_image n.primeFactors v2 hpf_ne
      obtain ⟨p₂, hp₂_mem, hp₂_ne⟩ : ∃ p₂ ∈ n.primeFactors, p₂ ≠ p₁ := by
        by_contra! hall
        have hsub : n.primeFactors ⊆ {p₁} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        omega
      have hp₁_prime := Nat.prime_of_mem_primeFactors hp₁_mem
      have hp₂_prime := Nat.prime_of_mem_primeFactors hp₂_mem
      have hp₁_odd : p₁ % 2 = 1 := by
        have h_dvd : p₁ ∣ n := Nat.dvd_of_mem_primeFactors hp₁_mem
        by_contra h0
        have hev : p₁ % 2 = 0 := by omega
        have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero hev) h_dvd
        omega
      have hp₂_odd : p₂ % 2 = 1 := by
        have h_dvd : p₂ ∣ n := Nat.dvd_of_mem_primeFactors hp₂_mem
        by_contra h0
        have hev : p₂ % 2 = 0 := by omega
        have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero hev) h_dvd
        omega
      have hp₁_ge3 : 3 ≤ p₁ := by have := hp₁_prime.two_le; omega
      have hp₂_ge3 : 3 ≤ p₂ := by have := hp₂_prime.two_le; omega
      obtain ⟨h_n_eq, h_d_odd⟩ := splitTwoPow_spec (n - 1) (by omega)
      set s := (splitTwoPow (n - 1)).1
      set d := (splitTwoPow (n - 1)).2
      obtain ⟨h_p1_eq, h_m1_odd⟩ := splitTwoPow_spec (p₁ - 1) (by omega)
      set r := (splitTwoPow (p₁ - 1)).1
      set m₁ := (splitTwoPow (p₁ - 1)).2
      have hr_pos : 1 ≤ r := by
        by_contra! hr0
        have hr_eq0 : r = 0 := by omega
        rw [hr_eq0, pow_zero, one_mul] at h_p1_eq
        have heven : (p₁ - 1) % 2 = 0 := by omega
        have hmod := Nat.odd_iff.mp h_m1_odd
        omega
      have hr_le_s : r ≤ s := by
        have hdvd := hp_dvd_n1 p₁ hp₁_mem
        rw [h_p1_eq, h_n_eq] at hdvd
        have h2r_dvd : 2 ^ r ∣ 2 ^ s * d := dvd_trans (dvd_mul_right (2 ^ r) m₁) hdvd
        have hcop_2d : Nat.Coprime (2 ^ r) d :=
          (Nat.odd_iff.mp h_d_odd |> fun h => Nat.coprime_two_left.mpr h_d_odd).pow_left r
        have h2r_dvd_2s : 2 ^ r ∣ 2 ^ s := hcop_2d.dvd_of_dvd_mul_right h2r_dvd
        exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2r_dvd_2s
      have hm₁_dvd_d : m₁ ∣ d := by
        have hdvd := hp_dvd_n1 p₁ hp₁_mem
        rw [h_p1_eq, h_n_eq] at hdvd
        have hm₁_dvd : m₁ ∣ 2 ^ s * d := dvd_trans (dvd_mul_left m₁ (2 ^ r)) hdvd
        have hcop_m1_2s : Nat.Coprime m₁ (2 ^ s) :=
          (Nat.coprime_two_right.mpr h_m1_odd).pow_right s
        exact hcop_m1_2s.dvd_of_dvd_mul_left hm₁_dvd
      let e := 2 ^ (r - 1) * d
      let H₂ : Subgroup (ZMod n)ˣ :=
        { carrier := {u : (ZMod n)ˣ | u ^ e = 1 ∨ u ^ e = -1}
          mul_mem' := fun {u v} hu hv => by
            simp only [Set.mem_ofPred_eq] at hu hv ⊢
            rw [mul_pow]
            rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv]
          one_mem' := by simp
          inv_mem' := fun {u} hu => by
            simp only [Set.mem_ofPred_eq] at hu ⊢
            rw [inv_pow]
            rcases hu with hu | hu <;> simp [hu] }
      have hH₂ : H₂ ≠ ⊤ := by
        intro htop
        have hp₁_dvd_n : p₁ ∣ n := Nat.dvd_of_mem_primeFactors hp₁_mem
        have hp₂_dvd_n : p₂ ∣ n := Nat.dvd_of_mem_primeFactors hp₂_mem
        have h_prod_eq : p₁ * (n / p₁) = n := Nat.mul_div_cancel' hp₁_dvd_n
        have hcop_p1_rem : Nat.Coprime p₁ (n / p₁) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hgcd
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hgcd
          have hq_p1 : q ∣ p₁ := hq_dvd.trans (Nat.gcd_dvd_left _ _)
          have hq_rem : q ∣ n / p₁ := hq_dvd.trans (Nat.gcd_dvd_right _ _)
          have hq_eq : q = p₁ := (Nat.dvd_prime hp₁_prime).mp hq_p1 |>.resolve_left hq_prime.ne_one
          subst hq_eq
          have hp₁_sq : q * q ∣ n := by
            rw [← h_prod_eq]
            exact mul_dvd_mul_left q hq_rem
          exact (Nat.squarefree_iff_prime_squarefree.mp h_sqfree) q hq_prime hp₁_sq
        have : Fact p₁.Prime := ⟨hp₁_prime⟩
        have : NeZero p₁ := ⟨hp₁_prime.ne_zero⟩
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p₁)ˣ)
        have hord : orderOf g = p₁ - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
        have hg_half : g ^ ((p₁ - 1) / 2) = -1 := by
          have hsq : (g ^ ((p₁ - 1) / 2)) ^ 2 = 1 := by
            rw [← pow_mul, show (p₁ - 1) / 2 * 2 = p₁ - 1 by omega]
            rw [← hord, pow_orderOf_eq_one]
          have hne1 : g ^ ((p₁ - 1) / 2) ≠ 1 := by
            intro h1
            have hdvd := orderOf_dvd_of_pow_eq_one h1
            rw [hord] at hdvd
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          have h_zmod := sq_eq_one_iff.mp (congrArg Units.val hsq)
          exact Units.ext (h_zmod.resolve_left (fun h => hne1 (Units.ext h)))
        have h_half_eq : (p₁ - 1) / 2 = 2 ^ (r - 1) * m₁ := by
          have : p₁ - 1 = 2 * (2 ^ (r - 1) * m₁) := by
            rw [h_p1_eq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr_pos]
          omega
        have hg_e : g ^ e = -1 := by
          obtain ⟨k, hk⟩ := hm₁_dvd_d
          have hk_odd : _root_.Odd k := by
            by_contra hk_ev
            have hk2 : 2 ∣ k := (Nat.not_odd_iff_even.mp hk_ev).two_dvd
            have : 2 ∣ d := hk ▸ dvd_mul_of_dvd_right hk2 m₁
            exact (Nat.not_even_iff_odd.mpr h_d_odd) (even_iff_two_dvd.mpr this)
          have he_eq : e = (p₁ - 1) / 2 * k := by
            dsimp only [e]
            rw [hk, h_half_eq]
            ring
          rw [he_eq, pow_mul, hg_half, hk_odd.neg_one_pow]
        let cr := Nat.chineseRemainder hcop_p1_rem (g : ZMod p₁).val 1
        let a := cr.1
        have ha_mod_p1 : a ≡ (g : ZMod p₁).val [MOD p₁] := cr.2.1
        have ha_mod_rem : a ≡ 1 [MOD (n / p₁)] := cr.2.2
        have ha_p1 : (a : ZMod p₁) = (g : ZMod p₁) := by
          rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ha_mod_p1, ZMod.natCast_zmod_val]
        have ha_rem : (a : ZMod (n / p₁)) = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha_mod_rem
        have hcop_a_p1 : Nat.Coprime a p₁ := by
          rw [← ZMod.isUnit_iff_coprime, ha_p1]
          exact g.isUnit
        have hcop_a_rem : Nat.Coprime a (n / p₁) := by
          have : 0 < n / p₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hp₁_dvd_n) hp₁_prime.pos
          have : NeZero (n / p₁) := ⟨by omega⟩
          rw [← ZMod.isUnit_iff_coprime, ha_rem]
          exact isUnit_one
        have hcop_a_n : Nat.Coprime a n := by
          rw [← h_prod_eq]
          exact hcop_a_p1.mul_right hcop_a_rem
        obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime a n).mpr hcop_a_n
        have hu_mem : u ∈ H₂ := htop ▸ Subgroup.mem_top u
        have hp₂_dvd_rem : p₂ ∣ n / p₁ := by
          have : p₂ ∣ p₁ * (n / p₁) := h_prod_eq.symm ▸ hp₂_dvd_n
          exact (hp₂_prime.dvd_mul.mp this).resolve_left fun h =>
            hp₂_ne ((Nat.dvd_prime hp₁_prime).mp h |>.resolve_left hp₂_prime.ne_one)
        rcases hu_mem with hu1 | hu_neg1
        · have h_cast := congrArg (ZMod.castHom hp₁_dvd_n (ZMod p₁)) (congrArg Units.val hu1)
          simp only [Units.val_pow_eq_pow_val, hu_eq, Units.val_one, map_pow, map_natCast,
            map_one, ha_p1] at h_cast
          have hg_val : (g : ZMod p₁) ^ e = -1 := by
            rw [← Units.val_pow_eq_pow_val, hg_e]; simp
          rw [hg_val] at h_cast
          have h2_eq0 : (2 : ZMod p₁) = 0 := by
            rw [show (2 : ZMod p₁) = 1 - (-1) by ring, h_cast, sub_self]
          have : p₁ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p₁).mp h2_eq0
          exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
        · have h_cast := congrArg (ZMod.castHom hp₂_dvd_n (ZMod p₂)) (congrArg Units.val hu_neg1)
          simp only [Units.val_pow_eq_pow_val, hu_eq, Units.val_neg, Units.val_one, map_pow,
            map_natCast, map_neg, map_one] at h_cast
          have ha_p2 : (a : ZMod p₂) = 1 := by
            have h1 := congrArg (ZMod.castHom hp₂_dvd_rem (ZMod p₂)) ha_rem
            simpa only [map_natCast, map_one] using h1
          rw [ha_p2, one_pow] at h_cast
          have h2_eq0 : (2 : ZMod p₂) = 0 := by
            rw [show (2 : ZMod p₂) = 1 - (-1) by ring, ← h_cast, sub_self]
          have : p₂ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p₂).mp h2_eq0
          exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      obtain ⟨ψ, hψ_ne, hψ_triv⟩ := exists_dirichletChar_ne_one_of_subgroup_ne_top hH₂
      refine ⟨ψ, hψ_ne, fun a ha => ?_⟩
      have hcop := coprime_of_isStrongProbablePrime hn3 hn_odd ha
      obtain ⟨u, hu_eq⟩ := (ZMod.isUnit_iff_coprime a n).mpr hcop
      have hu_mem : u ∈ H₂ := by
        rw [isStrongProbablePrime_iff hn3 hn_odd] at ha
        rcases ha with hd | ⟨j, hj, hj_eq⟩
        · left
          have hdz : ((a : ZMod n) ^ d) = 1 := by
            rw [← Nat.cast_pow, ← ZMod.natCast_mod, hd, Nat.cast_one]
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, hu_eq, Units.val_one]
          dsimp only [e]
          rw [mul_comm, pow_mul, hdz, one_pow]
        · have hj_le : j ≤ r - 1 := by
            by_contra! hj_gt
            have hr_le_j : r ≤ j := by omega
            have hp₁_dvd_exp : p₁ - 1 ∣ 2 ^ j * d := by
              rw [h_p1_eq]
              exact mul_dvd_mul (Nat.pow_dvd_pow 2 hr_le_j) hm₁_dvd_d
            have h_neg1_zmod : ((a : ZMod n) ^ (2 ^ j * d)) = -1 := by
              rw [← Nat.cast_pow, ← ZMod.natCast_mod, hj_eq, Nat.cast_sub (by omega : 1 ≤ n),
                ZMod.natCast_self, zero_sub, Nat.cast_one]
            have h_cast := congrArg (ZMod.castHom (Nat.dvd_of_mem_primeFactors hp₁_mem) (ZMod p₁)) h_neg1_zmod
            simp only [map_pow, map_natCast, map_neg, map_one] at h_cast
            have ha_p1_ne0 : (a : ZMod p₁) ≠ 0 := by
              rw [Ne, ZMod.natCast_eq_zero_iff]
              intro hdvd
              have : ¬ Nat.Coprime a n := by
                intro hc
                have : p₁ ∣ Nat.gcd a n := Nat.dvd_gcd hdvd (Nat.dvd_of_mem_primeFactors hp₁_mem)
                rw [hc] at this
                exact hp₁_prime.not_dvd_one this
              exact this hcop
            have : Fact p₁.Prime := ⟨hp₁_prime⟩
            have hflt1 : (a : ZMod p₁) ^ (p₁ - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_p1_ne0
            obtain ⟨t, ht⟩ := hp₁_dvd_exp
            have h_eq1 : (a : ZMod p₁) ^ (2 ^ j * d) = 1 := by
              rw [ht, pow_mul, hflt1, one_pow]
            rw [h_eq1] at h_cast
            have h2_eq0 : (2 : ZMod p₁) = 0 := by
              calc (2 : ZMod p₁) = 1 - (-1) := by ring
                _ = 1 - 1 := by rw [← h_cast]
                _ = 0 := sub_self 1
            have : p₁ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p₁).mp h2_eq0
            exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
          rcases eq_or_lt_of_le hj_le with rfl | hj_lt
          · right
            apply Units.ext
            rw [Units.val_pow_eq_pow_val, hu_eq, Units.val_neg, Units.val_one]
            dsimp only [e]
            rw [← Nat.cast_pow, ← ZMod.natCast_mod, hj_eq, Nat.cast_sub (by omega : 1 ≤ n),
              ZMod.natCast_self, zero_sub, Nat.cast_one]
          · left
            have hrz : ((a : ZMod n) ^ (2 ^ j * d)) = -1 := by
              rw [← Nat.cast_pow, ← ZMod.natCast_mod, hj_eq, Nat.cast_sub (by omega : 1 ≤ n),
                ZMod.natCast_self, zero_sub, Nat.cast_one]
            have he_eq : e = 2 ^ j * d * 2 ^ (r - 1 - j) := by
              dsimp only [e]
              rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hj_lt.le]
            apply Units.ext
            rw [Units.val_pow_eq_pow_val, hu_eq, Units.val_one, he_eq, pow_mul, hrz]
            exact (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))).neg_one_pow
      rw [← hu_eq]
      exact hψ_triv u hu_mem
  obtain ⟨ψ, hψ_ne, hψ_triv⟩ := h_lift
  let q := ψ.conductor
  have hq_dvd : q ∣ n := ψ.conductor_dvd_level
  have hq_ne1 : q ≠ 1 := fun hq1 => hψ_ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hq1)
  have hq_ne0 : q ≠ 0 := ψ.conductor_ne_zero
  have : NeZero q := ⟨hq_ne0⟩
  have hq_ge2 : 2 ≤ q := by omega
  let χ := ψ.primitiveCharacter
  have hχ_prim : χ.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    apply hq_ne1
    have h_prim := hχ_prim
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at h_prim
    exact h_prim.symm
  refine ⟨q, ‹NeZero q›, hq_ge2, hq_dvd, χ, hχ_prim, hχ_ne1, fun a ha => ?_⟩
  have hcop := coprime_of_isStrongProbablePrime hn3 hn_odd ha
  have h_prim : χ a = ψ a := by
    dsimp only [χ]
    simpa only [Int.cast_natCast] using
      DirichletCharacter.primitiveCharacter_apply_of_isCoprime ψ (Nat.isCoprime_iff_coprime.mpr hcop)
  exact h_prim.trans (hψ_triv a ha)

/-- **Theorem 2 (Miller's Deterministic Primality Test under GRH, `PRIMES ∈ P`)**:
1. Assuming `OAI.GeneralizedRiemannHypothesis`, `millerTest (2 ^ 60) n = true ↔ Nat.Prime n`.
2. Moreover, `millerBound (2 ^ 60) n = O((log n)^2 (log log (n + 16))^4)` unconditionally. -/
theorem miller_test_iff_prime (hGRH : OAI.GeneralizedRiemannHypothesis) (n : ℕ) :
    millerTest (2 ^ 60) n = true ↔ Nat.Prime n := by
  constructor
  · intro hm
    by_contra hnp
    by_cases hn1 : n ≤ 1
    · unfold millerTest at hm
      simp [hn1] at hm
    · by_cases hn2 : n = 2
      · subst hn2; exact hnp Nat.prime_two
      · by_cases hmod : n % 2 = 0
        · unfold millerTest at hm
          have hb1 : ¬ n ≤ 1 := hn1
          have hb2 : (n == 2) = false := beq_false_of_ne hn2
          have hb3 : (n % 2 == 0) = true := beq_iff_eq.mpr hmod
          simp [hb1, hb2, hb3] at hm
        · have hn3 : 3 ≤ n := by omega
          have hn_odd : n % 2 = 1 := by omega
          obtain ⟨q, hq_ne0, hq2, hq_dvd, χ, hχ_prim, hχ_ne1, hχ_witness⟩ :=
            exists_nontrivial_char_of_odd_composite hn3 hn_odd hnp
          obtain ⟨a, ha1, ha_ne0, ha_ne1, ha_le⟩ :=
            ankeny_montgomery hGRH hq2 hχ_prim hχ_ne1
          let a' := a % q
          have hq_pos : 0 < q := NeZero.pos q
          have ha'_lt_q : a' < q := Nat.mod_lt a hq_pos
          have ha'_eq : (a' : ZMod q) = (a : ZMod q) := ZMod.natCast_mod a q
          have ha'_ne0 : a' ≠ 0 := by
            intro h0
            apply ha_ne0
            rw [← ha'_eq, h0, Nat.cast_zero]
            exact χ.map_zero' (by omega)
          have ha'_ne1 : a' ≠ 1 := by
            intro h1
            apply ha_ne1
            rw [← ha'_eq, h1, Nat.cast_one, map_one]
          have ha'_ge2 : 2 ≤ a' := by omega
          have ha'_le_n1 : a' ≤ n - 1 := by
            have := Nat.le_of_dvd (by omega) hq_dvd
            omega
          have hq_le_n : q ≤ n := Nat.le_of_dvd (by omega) hq_dvd
          have hlog_q_le : Real.log q ≤ (Nat.log2 n + 1 : ℕ) := by
            have hn_lt : n < 2 ^ (Nat.log2 n + 1) := by
              rw [Nat.log2_eq_log_two]
              exact Nat.lt_pow_succ_log_self (by norm_num) n
            have hq_lt : (q : ℝ) < (2 : ℝ) ^ (Nat.log2 n + 1) := by
              exact_mod_cast lt_of_le_of_lt hq_le_n hn_lt
            have hlog_lt := Real.log_lt_log (by exact_mod_cast hq_pos) hq_lt
            rw [Real.log_pow] at hlog_lt
            have h2_lt1 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
            have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            nlinarith [show 0 ≤ ((Nat.log2 n + 1 : ℕ) : ℝ) by positivity]
          have hloglog_le : Real.log (Real.log ((q : ℝ) + 16)) ≤
              (Nat.log2 (Nat.log2 (n + 16) + 2) + 1 : ℕ) := by
            have hm1 : n + 16 < 2 ^ (Nat.log2 (n + 16) + 1) := by
              rw [Nat.log2_eq_log_two]
              exact Nat.lt_pow_succ_log_self (by norm_num) (n + 16)
            have hm1' : (q : ℝ) + 16 < (2 : ℝ) ^ (Nat.log2 (n + 16) + 2) := by
              have h1 : q + 16 ≤ n + 16 := by omega
              have h2 : 2 ^ (Nat.log2 (n + 16) + 1) ≤ 2 ^ (Nat.log2 (n + 16) + 2) :=
                Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast lt_of_le_of_lt h1 (lt_of_lt_of_le hm1 h2)
            have h_inner : Real.log ((q : ℝ) + 16) < ((Nat.log2 (n + 16) + 2 : ℕ) : ℝ) := by
              have hlt := Real.log_lt_log (by positivity) hm1'
              rw [Real.log_pow] at hlt
              have h2_lt1 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
              nlinarith [show 0 ≤ ((Nat.log2 (n + 16) + 2 : ℕ) : ℝ) by positivity]
            let M := Nat.log2 (n + 16) + 2
            have hm2 : M < 2 ^ (Nat.log2 M + 1) := by
              rw [Nat.log2_eq_log_two]
              exact Nat.lt_pow_succ_log_self (by norm_num) M
            have h_outer : Real.log (M : ℝ) < ((Nat.log2 M + 1 : ℕ) : ℝ) := by
              have hM_pos : (0 : ℝ) < M := by positivity
              have hlt := Real.log_lt_log hM_pos (by exact_mod_cast hm2 : (M : ℝ) < (2 : ℝ) ^ (Nat.log2 M + 1))
              rw [Real.log_pow] at hlt
              have h2_lt1 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
              nlinarith [show 0 ≤ ((Nat.log2 M + 1 : ℕ) : ℝ) by positivity]
            have hlog_q16_pos : 0 < Real.log ((q : ℝ) + 16) := by
              refine Real.log_pos ?_
              have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
              linarith
            exact (Real.log_lt_log hlog_q16_pos h_inner).trans h_outer |>.le
          have ha'_le_bound : a' ≤ millerBound (2 ^ 60) n := by
            have ha'_le_a : (a' : ℝ) ≤ a := by exact_mod_cast Nat.mod_le a q
            have h_real : (a' : ℝ) ≤ (millerBound (2 ^ 60) n : ℝ) := by
              have hL1_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
              have hL2_nn : 0 ≤ Real.log (Real.log ((q : ℝ) + 16)) :=
                (one_lt_log_log_add_sixteen hq2).le.trans' (by norm_num)
              have hbound_eq : (millerBound (2 ^ 60) n : ℝ) =
                  (2 ^ 60 : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) ^ 2 *
                    ((Nat.log2 (Nat.log2 (n + 16) + 2) + 1 : ℕ) : ℝ) ^ 4 := by
                simp only [millerBound, Nat.cast_mul, Nat.cast_pow]
                norm_num
              rw [hbound_eq]
              calc (a' : ℝ) ≤ a := ha'_le_a
                _ ≤ (2 ^ 60 : ℝ) * (Real.log q) ^ 2 * (Real.log (Real.log ((q : ℝ) + 16))) ^ 4 := ha_le
                _ ≤ (2 ^ 60 : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) ^ 2 *
                      ((Nat.log2 (Nat.log2 (n + 16) + 2) + 1 : ℕ) : ℝ) ^ 4 := by gcongr
            exact_mod_cast h_real
          unfold millerTest at hm
          have hb1 : ¬ n ≤ 1 := hn1
          have hb2 : (n == 2) = false := beq_false_of_ne hn2
          have hb3 : (n % 2 == 0) = false := beq_false_of_ne (by omega)
          simp only [hb1, ↓reduceIte, hb2, hb3, Bool.false_eq_true, List.all_eq_true,
            List.mem_range, Nat.lt_succ_iff] at hm
          have ha'_spp : isStrongProbablePrime n a' = true := by
            have := hm a' (le_min ha'_le_n1 ha'_le_bound)
            have hnot : ¬ a' ≤ 1 := by omega
            simpa only [hnot, ↓reduceIte] using this
          have h_one := hχ_witness a' ha'_spp
          rw [ha'_eq] at h_one
          exact ha_ne1 h_one
  · intro hp
    exact millerTest_of_prime (2 ^ 60) hp

/-- Asymptotic complexity bound for `millerBound C n`:
`millerBound C n = O((log n)^2 (log log (n + 16))^4)` for all `n ≥ 16`. -/
lemma millerBound_le (C : ℕ) {n : ℕ} (hn : 16 ≤ n) :
    (millerBound C n : ℝ) ≤
      (C : ℝ) * (3 * Real.log n) ^ 2 * (5 * Real.log (Real.log ((n : ℝ) + 16))) ^ 4 := by
  have hn_pos : 0 < n := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog_n_ge : 2 ≤ Real.log n := by
    have : Real.exp 2 < 16 := by
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_lt_of_le this (by exact_mod_cast hn)) |>.le
  have h_log2_n : (Nat.log2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log2 n) ≤ n := by
      rw [Nat.log2_eq_log_two]
      exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have h_factor1 : ((Nat.log2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log n := by
    push_cast
    have : Real.log n / Real.log 2 ≤ (1 / 0.69) * Real.log n := by
      rw [div_eq_mul_inv, mul_comm (1 / 0.69)]
      gcongr
      rw [one_div]
      exact inv_anti₀ (by norm_num) hlog2_gt.le
    linarith
  have hLL_gt1 : 1 < Real.log (Real.log ((n : ℝ) + 16)) := one_lt_log_log_add_sixteen (by omega)
  have h_log2_n16 : (Nat.log2 (n + 16) : ℝ) ≤ Real.log ((n : ℝ) + 16) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log2 (n + 16)) ≤ (n : ℝ) + 16 := by
      rw [Nat.log2_eq_log_two]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  let M := Nat.log2 (n + 16) + 2
  have hM_le : (M : ℝ) ≤ 3 * Real.log ((n : ℝ) + 16) := by
    dsimp only [M]
    push_cast
    have h1 : Real.log ((n : ℝ) + 16) / Real.log 2 ≤ (1 / 0.69) * Real.log ((n : ℝ) + 16) := by
      rw [div_eq_mul_inv, mul_comm (1 / 0.69)]
      gcongr
      · exact Real.log_nonneg (by linarith [show (16 : ℝ) ≤ n by exact_mod_cast hn])
      · rw [one_div]
        exact inv_anti₀ (by norm_num) hlog2_gt.le
    have h2 : 2 ≤ Real.log ((n : ℝ) + 16) := by
      have : Real.log n ≤ Real.log ((n : ℝ) + 16) := Real.log_le_log (by positivity) (by linarith)
      linarith
    linarith
  have h_log2_M : (Nat.log2 M : ℝ) ≤ Real.log M / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log2 M) ≤ M := by
      rw [Nat.log2_eq_log_two]
      exact_mod_cast Nat.pow_log_le_self 2 (by dsimp only [M]; omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have h_factor2 : ((Nat.log2 M + 1 : ℕ) : ℝ) ≤ 5 * Real.log (Real.log ((n : ℝ) + 16)) := by
    push_cast
    have hlogM : Real.log (M : ℝ) ≤ Real.log (3 * Real.log ((n : ℝ) + 16)) :=
      Real.log_le_log (by dsimp only [M]; positivity) hM_le
    rw [Real.log_mul (by norm_num) (by linarith [Real.log_pos (by linarith [show (16 : ℝ) ≤ n by exact_mod_cast hn] : 1 < (n : ℝ) + 16)])] at hlogM
    have hlog3 : Real.log 3 < 3 / 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h27 : 2.71 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
      have hpow : (3 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        calc (3 : ℝ) ^ 2 < (2.71 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow
    have h_log2_M' : (Nat.log2 M : ℝ) ≤ (Real.log 3 + Real.log (Real.log ((n : ℝ) + 16))) / Real.log 2 :=
      h_log2_M.trans (div_le_div_of_nonneg_right hlogM hlog2_pos.le)
    have hM_nn : 0 ≤ Real.log 3 + Real.log (Real.log ((n : ℝ) + 16)) := by
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      linarith
    have h_div : (Real.log 3 + Real.log (Real.log ((n : ℝ) + 16))) / Real.log 2 ≤
        (5 / 2 * Real.log (Real.log ((n : ℝ) + 16))) / 0.69 := by
      gcongr
      linarith
    have h_num : (5 / 2 : ℝ) / 0.69 + 1 ≤ 5 := by norm_num
    nlinarith [show (5 / 2 * Real.log (Real.log ((n : ℝ) + 16))) / 0.69 =
        (5 / 2 / 0.69) * Real.log (Real.log ((n : ℝ) + 16)) by ring]
  have hm_eq : (millerBound C n : ℝ) =
      (C : ℝ) * ((Nat.log2 n + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log2 M + 1 : ℕ) : ℝ) ^ 4 := by
    simp only [millerBound, M, Nat.cast_mul, Nat.cast_pow]
  rw [hm_eq]
  gcongr

end MillerTest

/-! ## Part 7: Titchmarsh–Linnik under GRH -/

section TitchmarshLinnik

/-- Elementary bound on the prime-power (non-prime) contribution to `∑_{n ≤ X} Λ(n) * (1 - n / X)^2`. -/
lemma weighted_psi_nonprime_le {X : ℝ} (hX : 2 ≤ X) :
    ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        Λ n * (1 - (n : ℝ) / X) ^ 2 ≤
      (Real.sqrt X * (Real.log X) ^ 2) / Real.log 2 := by
  have hX0 : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  let S := (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have h_term_le : ∀ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
      Λ n * (1 - (n : ℝ) / X) ^ 2 ≤ Λ n := by
    intro n hn
    have hn_le : (n : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2).trans (Nat.floor_le hX0.le)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h_ratio0 : 0 ≤ (n : ℝ) / X := by positivity
    have h_ratio1 : (n : ℝ) / X ≤ 1 := (div_le_one hX0).mpr hn_le
    have h_sq1 : (1 - (n : ℝ) / X) ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg h_sq1
  have h_sub_sum : ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime), Λ n =
      ∑ n ∈ S, Λ n := by
    rw [← Finset.sum_filter_of_ne (p := fun n => IsPrimePow n)]
    · simp only [S, Finset.filter_filter]
    · intro n _ hn
      by_contra hnp
      exact hn (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp)
  let T := Finset.Icc 1 ⌊Real.sqrt X⌋₊ ×ˢ Finset.Icc 1 ⌊Real.log X / Real.log 2⌋₊
  have hS_sub : S ⊆ T.image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn.2.2 with ⟨p, k, hp, hk, rfl⟩
    have hp_nat : p.Prime := hp.nat_prime
    have hk_ge2 : 2 ≤ k := by
      by_contra! hk1
      have hk_eq1 : k = 1 := by omega
      rw [hk_eq1, pow_one] at hn
      exact hn.2.1 hp_nat
    have hpk_le : ((p ^ k : ℕ) : ℝ) ≤ X :=
      (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le hX0.le)
    have hp_sq_le : (p : ℝ) ^ 2 ≤ X := by
      calc (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k :=
            pow_le_pow_right₀ (by exact_mod_cast hp_nat.one_le) hk_ge2
        _ ≤ X := by simpa using hpk_le
    have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt X := (Real.le_sqrt (by positivity) hX0.le).mpr hp_sq_le
    have hp_mem : p ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊ :=
      Finset.mem_Icc.mpr ⟨hp_nat.one_le, (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr hp_le_sqrt⟩
    have h2_le : (2 : ℝ) ^ k ≤ X := by
      calc (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := by gcongr; exact_mod_cast hp_nat.two_le
        _ ≤ X := by simpa using hpk_le
    have hk_le : k ≤ ⌊Real.log X / Real.log 2⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg hlogX_nn hlog2_pos.le), le_div_iff₀ hlog2_pos, ← Real.log_pow]
      exact Real.log_le_log (by positivity) h2_le
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hk, hk_le⟩⟩, rfl⟩
  have hS_card : (S.card : ℝ) ≤ Real.sqrt X * (Real.log X / Real.log 2) := by
    have hcard_le : S.card ≤ (T.image (fun pk => pk.1 ^ pk.2)).card := Finset.card_le_card hS_sub
    have himg : (T.image (fun pk => pk.1 ^ pk.2)).card ≤ T.card := Finset.card_image_le
    have hT : T.card = ⌊Real.sqrt X⌋₊ * ⌊Real.log X / Real.log 2⌋₊ := by
      simp [T, Finset.card_product, Nat.card_Icc]
    have hnat : (S.card : ℝ) ≤ (⌊Real.sqrt X⌋₊ : ℝ) * (⌊Real.log X / Real.log 2⌋₊ : ℝ) := by
      exact_mod_cast (hcard_le.trans himg).trans_eq hT
    have h1 : (⌊Real.sqrt X⌋₊ : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
    have h2 : (⌊Real.log X / Real.log 2⌋₊ : ℝ) ≤ Real.log X / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogX_nn hlog2_pos.le)
    exact hnat.trans (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg X))
  have hS_sum : ∑ n ∈ S, Λ n ≤ (S.card : ℝ) * Real.log X := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_mem.1
    have hn_le : (n : ℝ) ≤ X := (Nat.cast_le.mpr hn_mem.2).trans (Nat.floor_le hX0.le)
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_le)
  calc ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime), Λ n * (1 - (n : ℝ) / X) ^ 2
      ≤ ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime), Λ n := Finset.sum_le_sum h_term_le
    _ = ∑ n ∈ S, Λ n := h_sub_sum
    _ ≤ (S.card : ℝ) * Real.log X := hS_sum
    _ ≤ (Real.sqrt X * (Real.log X / Real.log 2)) * Real.log X :=
          mul_le_mul_of_nonneg_right hS_card hlogX_nn
    _ = (Real.sqrt X * (Real.log X) ^ 2) / Real.log 2 := by ring

/-- **Theorem 3 (Titchmarsh–Linnik under GRH, explicit constant `2^64`)**:
Assuming `OAI.GeneralizedRiemannHypothesis`, for every `q ≥ 2` and `Nat.Coprime a q`, there exists
a prime `p ≡ a [MOD q]` with `p ≤ 2^64 * φ(q)^2 * (log q)^6`. -/
theorem titchmarsh_linnik (hGRH : OAI.GeneralizedRiemannHypothesis)
    {q a : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime a q) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧
      (p : ℝ) ≤ (2 ^ 64 : ℝ) * (q.totient : ℝ) ^ 2 * (Real.log q) ^ 6 := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr hq0
  have hphi_ge1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast hphi_pos
  have hphi_le : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  set Lq := Real.log q
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL_gt : 0.69 < Lq := (Real.log_two_gt_d9.trans' (by norm_num)).trans_le
    (Real.log_le_log (by norm_num) hq2)
  have hL_pos : 0 < Lq := by linarith
  set X : ℝ := (2 ^ 64 : ℝ) * (q.totient : ℝ) ^ 2 * Lq ^ 6
  have hX_ge : 14 ≤ X := by
    dsimp only [X]
    have hL6 : 0.69 ^ 6 ≤ Lq ^ 6 := pow_le_pow_left₀ (by norm_num) hL_gt.le 6
    have hphi2 : 1 ≤ (q.totient : ℝ) ^ 2 := one_le_pow₀ hphi_ge1
    have hmul : (2 ^ 64 : ℝ) * 1 * 0.69 ^ 6 ≤ (2 ^ 64 : ℝ) * (q.totient : ℝ) ^ 2 * Lq ^ 6 := by gcongr
    linarith [show (14 : ℝ) ≤ (2 ^ 64 : ℝ) * 1 * 0.69 ^ 6 by norm_num]
  have hX_pos : 0 < X := by linarith
  have hlogX_le : Real.log X ≤ 73 * Lq := by
    have h_eq : Real.log X = Real.log (2 ^ 64 : ℝ) + 2 * Real.log (q.totient : ℝ) + 6 * Real.log Lq := by
      dsimp only [X]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      simp_rw [Real.log_pow]
      push_cast
      ring
    have h_c : Real.log (2 ^ 64 : ℝ) ≤ 65 * Lq := by
      rw [show (2 ^ 64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) by norm_num, Real.log_pow]
      push_cast
      have h2_lt : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
      linarith
    have h_phi : Real.log (q.totient : ℝ) ≤ Lq := Real.log_le_log (by positivity) hphi_le
    have h_L : Real.log Lq ≤ Lq := by linarith [Real.log_le_sub_one_of_pos hL_pos]
    linarith
  by_contra! h_no_prime
  let A : ∀ {m : ℕ}, DirichletCharacter ℂ m → ℂ := fun {_} η =>
    ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, η n * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)
  let S : ℝ :=
    ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => n ≡ a [MOD q]),
      Λ n * (1 - (n : ℝ) / X) ^ 2
  have hS_le_nonprime : S ≤ (Real.sqrt X * (Real.log X) ^ 2) / Real.log 2 := by
    have hsub : (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => n ≡ a [MOD q]) ⊆
        (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, fun hp => ?_⟩
      have hn_le : (n : ℝ) ≤ X :=
        (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn.1).2).trans (Nat.floor_le hX_pos.le)
      exact absurd (h_no_prime n hp hn.2) (not_lt.mpr hn_le)
    have hle : S ≤ ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ n.Prime),
        Λ n * (1 - (n : ℝ) / X) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
    exact hle.trans (weighted_psi_nonprime_le (by linarith : 2 ≤ X))
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have ha_inv_unit : IsUnit ((a : ZMod q)⁻¹) := by
    refine isUnit_iff_exists_inv'.mpr ⟨(a : ZMod q), ?_⟩
    rw [mul_comm]
    exact (ZMod.inv_mul_eq_one_of_isUnit ha_unit (a : ZMod q)).mpr rfl
  have h_ortho : (q.totient : ℂ) * (S : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * A χ := by
    simp only [A, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    have h_each : ∀ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        (∑ χ : DirichletCharacter ℂ q,
          χ (a : ZMod q)⁻¹ * (χ n * ((Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)))) =
        if n ≡ a [MOD q] then
          (q.totient : ℂ) * ((Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) else 0 := by
      intro n _
      have hfactor : (∑ χ : DirichletCharacter ℂ q,
            χ (a : ZMod q)⁻¹ * (χ n * ((Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)))) =
          (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ n) *
            ((Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => by ring
      rw [hfactor, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
      have hiff : ((a : ZMod q) = (n : ZMod q)) ↔ n ≡ a [MOD q] := by
        rw [eq_comm, ZMod.natCast_eq_natCast_iff]
      by_cases hmod : n ≡ a [MOD q]
      · have heq : (a : ZMod q) = (n : ZMod q) := hiff.mpr hmod
        simp only [heq, ↓reduceIte, hmod]
      · have hne : (a : ZMod q) ≠ (n : ZMod q) := fun h => hmod (hiff.mp h)
        simp only [hne, ↓reduceIte, hmod, zero_mul]
    calc (q.totient : ℂ) * (S : ℂ)
        = ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => n ≡ a [MOD q]),
            (q.totient : ℂ) * ((Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) := by
          simp only [S, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      _ = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
            if n ≡ a [MOD q] then
              (q.totient : ℂ) * ((Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
            ∑ χ : DirichletCharacter ℂ q,
              χ (a : ZMod q)⁻¹ * (χ n * ((Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ))) := by
          refine Finset.sum_congr rfl fun n hn => (h_each n hn).symm
  have hA_one : A (1 : DirichletCharacter ℂ q) =
      (((∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => Nat.Coprime n q),
        Λ n * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) := by
    have h_cong : A (1 : DirichletCharacter ℂ q) = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊,
        if Nat.Coprime n q then (((Λ n * (1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)) else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hcn : Nat.Coprime n q
      · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcn
        split_ifs
        simp only [MulChar.one_apply hu, one_mul, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast]
      · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcn ((ZMod.isUnit_iff_coprime n q).mp hu)
        split_ifs
        simp only [MulChar.map_nonunit _ hnu, zero_mul]
    rw [h_cong, ← Finset.sum_filter, Complex.ofReal_sum]
  have hA_ne_bound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖A χ‖ ≤ 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq + (Real.log X / Real.log 2) * Lq := by
    intro χ hχ_ne1
    let d := χ.conductor
    have hd_dvd : d ∣ q := χ.conductor_dvd_level
    have hd_ne1 : d ≠ 1 := fun hd1 => hχ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd1)
    have hd_ne0 : d ≠ 0 := χ.conductor_ne_zero
    have : NeZero d := ⟨hd_ne0⟩
    have hd_ge2 : 2 ≤ d := by omega
    have hd_le_q : d ≤ q := Nat.le_of_dvd hq0 hd_dvd
    let ψ := χ.primitiveCharacter
    have hψ_prim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hψ_ne1 : ψ ≠ 1 := by
      intro h1
      apply hd_ne1
      have hp := hψ_prim
      rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hp
      exact hp.symm
    have h_diff_le : ‖A χ - A ψ‖ ≤ (Real.log X / Real.log 2) * Lq := by
      have h_eq_diff : A χ - A ψ =
          ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
            (-ψ n) * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ) := by
        simp only [A, ← Finset.sum_sub_distrib]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hcn : Nat.Coprime n q
        · have h_prim_eq : ψ n = χ n := by
            dsimp only [ψ]
            simpa only [Int.cast_natCast] using
              DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ
                (Nat.isCoprime_iff_coprime.mpr hcn)
          simp [hcn, h_prim_eq]
        · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hcn ((ZMod.isUnit_iff_coprime n q).mp hu)
          simp [hcn, MulChar.map_nonunit _ hnu]
      rw [h_eq_diff]
      refine (norm_sum_le _ _).trans ?_
      have h_each_norm : ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
            ‖(-ψ n) * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)‖ ≤
          ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q),
            Λ n * (1 - (n : ℝ) / X) ^ 2 := by
        refine Finset.sum_le_sum fun n _ => ?_
        calc ‖(-ψ n) * (Λ n : ℂ) * (((1 - (n : ℝ) / X) ^ 2 : ℝ) : ℂ)‖
            = ‖ψ n‖ * (Λ n * (1 - (n : ℝ) / X) ^ 2) := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg (sq_nonneg _),
                mul_assoc]
          _ ≤ 1 * (Λ n * (1 - (n : ℝ) / X) ^ 2) :=
              mul_le_mul_of_nonneg_right (ψ.norm_le_one n)
                (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))
          _ = Λ n * (1 - (n : ℝ) / X) ^ 2 := one_mul _
      exact h_each_norm.trans (weighted_psi_noncoprime_le hq (by linarith : 2 ≤ X))
    have hψ_perron := perron_contour_shift hGRH hd_ge2 hψ_prim hψ_ne1 hX_ge
    have h_log_d_le : Real.log d ≤ Lq := Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd_le_q)
    have hψ_bound : ‖A ψ‖ ≤ 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq := by
      refine hψ_perron.trans ?_
      have h_nn : 0 ≤ 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left h_log_d_le h_nn
    calc ‖A χ‖ = ‖A ψ + (A χ - A ψ)‖ := by ring_nf
      _ ≤ ‖A ψ‖ + ‖A χ - A ψ‖ := norm_add_le _ _
      _ ≤ 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq + (Real.log X / Real.log 2) * Lq :=
            add_le_add hψ_bound h_diff_le
  -- Take real parts in `h_ortho` and separate `χ = 1` from `χ ≠ 1`
  have h_re_ortho : (q.totient : ℝ) * S =
      (A (1 : DirichletCharacter ℂ q)).re +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (χ (a : ZMod q)⁻¹ * A χ).re := by
    have h1 := congrArg Complex.re h_ortho
    have h_lhs : ((q.totient : ℂ) * (S : ℂ)).re = (q.totient : ℝ) * S := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h_lhs] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
      Complex.add_re, Complex.re_sum] at h1
    have h1_unit : (1 : DirichletCharacter ℂ q) (a : ZMod q)⁻¹ = 1 :=
      MulChar.one_apply ha_inv_unit
    simp only [h1_unit, one_mul] at h1
    exact h1
  have hA1_re : (Real.log 2 / 16) * X - (Real.log X / Real.log 2) * Lq ≤
      (A (1 : DirichletCharacter ℂ q)).re := by
    rw [hA_one, Complex.ofReal_re]
    have h_split : ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, Λ n * (1 - (n : ℝ) / X) ^ 2 =
        ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => Nat.Coprime n q), Λ n * (1 - (n : ℝ) / X) ^ 2 +
        ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬ Nat.Coprime n q), Λ n * (1 - (n : ℝ) / X) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 := weighted_psi_ge hX_ge
    have h2 := weighted_psi_noncoprime_le hq (by linarith : 2 ≤ X)
    linarith
  have h_erase_card : ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) = (q.totient : ℝ) - 1 := by
    have hcard : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h_e := Finset.card_erase_of_mem (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    rw [hcard] at h_e
    have hge1 : 1 ≤ q.totient := hphi_pos
    rw [h_e, Nat.cast_sub hge1, Nat.cast_one]
  have h_sum_ne_re : -(((q.totient : ℝ) - 1) * (3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq +
        (Real.log X / Real.log 2) * Lq)) ≤
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (χ (a : ZMod q)⁻¹ * A χ).re := by
    have h_abs : |∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), (χ (a : ZMod q)⁻¹ * A χ).re| ≤
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖χ (a : ZMod q)⁻¹ * A χ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun χ _ => Complex.abs_re_le_norm _
    have h_terms : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ‖χ (a : ZMod q)⁻¹ * A χ‖ ≤
        ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) *
          (3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq + (Real.log X / Real.log 2) * Lq) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun χ hχ => ?_
      have hχ_ne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
      have h_norm_inv : ‖χ (a : ZMod q)⁻¹‖ = 1 := by
        obtain ⟨u, hu⟩ := ha_inv_unit
        rw [← hu]
        exact χ.unit_norm_eq_one u
      rw [norm_mul, h_norm_inv, one_mul]
      exact hA_ne_bound χ hχ_ne
    have h_bnd := h_abs.trans h_terms
    rw [h_erase_card] at h_bnd
    exact (abs_le.mp h_bnd).1
  have h_main_ineq : (Real.log 2 / 16) * X ≤
      (q.totient : ℝ) * (3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq +
        (Real.log X / Real.log 2) * Lq + (Real.sqrt X * (Real.log X) ^ 2) / Real.log 2) := by
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_nonneg1 : 0 ≤ 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hX_pos.le _)) (sq_nonneg _)) hL_pos.le
    have h_nonneg2 : 0 ≤ (Real.log X / Real.log 2) * Lq :=
      mul_nonneg (div_nonneg hlogX_nn hlog2_pos.le) hL_pos.le
    have h_phiS : (q.totient : ℝ) * S ≤
        (q.totient : ℝ) * ((Real.sqrt X * (Real.log X) ^ 2) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hS_le_nonprime (by positivity)
    set E₁ := 3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq
    set E₂ := (Real.log X / Real.log 2) * Lq
    have h_step : (Real.log 2 / 16) * X ≤ (q.totient : ℝ) * S + (q.totient : ℝ) * (E₁ + E₂) := by
      nlinarith
    have h_step2 : (q.totient : ℝ) * S + (q.totient : ℝ) * (E₁ + E₂) ≤
        (q.totient : ℝ) * (E₁ + E₂ + (Real.sqrt X * (Real.log X) ^ 2) / Real.log 2) := by
      linarith
    exact h_step.trans h_step2
  have hX_sqrt : X ^ (1 / 2 : ℝ) = (2 ^ 32 : ℝ) * (q.totient : ℝ) * Lq ^ 3 := by
    have h_sq : X = ((2 ^ 32 : ℝ) * (q.totient : ℝ) * Lq ^ 3) ^ 2 := by
      dsimp only [X]; ring
    rw [h_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hX_sqrt' : Real.sqrt X = (2 ^ 32 : ℝ) * (q.totient : ℝ) * Lq ^ 3 := by
    rw [Real.sqrt_eq_rpow, hX_sqrt]
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have h_err1 : (q.totient : ℝ) * (3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq) ≤
      (3500 * 73 ^ 2 / 2 ^ 32 : ℝ) * X := by
    rw [hX_sqrt]
    have h1 : (Real.log X) ^ 2 ≤ (73 * Lq) ^ 2 := pow_le_pow_left₀ hlogX_nn hlogX_le 2
    calc (q.totient : ℝ) * (3500 * ((2 ^ 32 : ℝ) * (q.totient : ℝ) * Lq ^ 3) * (Real.log X) ^ 2 * Lq)
        ≤ (q.totient : ℝ) * (3500 * ((2 ^ 32 : ℝ) * (q.totient : ℝ) * Lq ^ 3) * (73 * Lq) ^ 2 * Lq) := by gcongr
      _ = (3500 * 73 ^ 2 / 2 ^ 32 : ℝ) * ((2 ^ 64 : ℝ) * (q.totient : ℝ) ^ 2 * Lq ^ 6) := by ring
      _ = (3500 * 73 ^ 2 / 2 ^ 32 : ℝ) * X := rfl
  have hlog2_gt : 0.69 < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hL_ge1 : 1 ≤ Lq / 0.69 := (one_le_div (by norm_num)).mpr hL_gt.le
  have h_err2 : (q.totient : ℝ) * ((Real.log X / Real.log 2) * Lq) ≤
      (73 / (0.69 ^ 5 * 2 ^ 64) : ℝ) * X := by
    have h_phi_up : (q.totient : ℝ) ≤ (q.totient : ℝ) ^ 2 := by nlinarith
    have hL2_up : Lq ^ 2 ≤ Lq ^ 2 * (Lq / 0.69) ^ 4 := by
      have h1 : 1 ≤ (Lq / 0.69) ^ 4 := one_le_pow₀ hL_ge1
      nlinarith
    calc (q.totient : ℝ) * ((Real.log X / Real.log 2) * Lq)
        ≤ (q.totient : ℝ) * (((73 * Lq) / 0.69) * Lq) := by gcongr
      _ = (73 / 0.69) * (q.totient : ℝ) * Lq ^ 2 := by ring
      _ ≤ (73 / 0.69) * (q.totient : ℝ) ^ 2 * (Lq ^ 2 * (Lq / 0.69) ^ 4) := by gcongr
      _ = (73 / (0.69 ^ 5 * 2 ^ 64) : ℝ) * X := by dsimp only [X]; ring
  have h_err3 : (q.totient : ℝ) * ((Real.sqrt X * (Real.log X) ^ 2) / Real.log 2) ≤
      (73 ^ 2 / (0.69 ^ 2 * 2 ^ 32) : ℝ) * X := by
    rw [hX_sqrt']
    have h1 : (Real.log X) ^ 2 ≤ (73 * Lq) ^ 2 := pow_le_pow_left₀ hlogX_nn hlogX_le 2
    have hL5_up : Lq ^ 5 ≤ Lq ^ 5 * (Lq / 0.69) := by nlinarith [show 0 ≤ Lq ^ 5 by positivity]
    calc (q.totient : ℝ) * ((((2 ^ 32 : ℝ) * (q.totient : ℝ) * Lq ^ 3) * (Real.log X) ^ 2) / Real.log 2)
        ≤ (q.totient : ℝ) * ((((2 ^ 32 : ℝ) * (q.totient : ℝ) * Lq ^ 3) * (73 * Lq) ^ 2) / 0.69) := by gcongr
      _ = (73 ^ 2 * 2 ^ 32 / 0.69) * (q.totient : ℝ) ^ 2 * Lq ^ 5 := by ring
      _ ≤ (73 ^ 2 * 2 ^ 32 / 0.69) * (q.totient : ℝ) ^ 2 * (Lq ^ 5 * (Lq / 0.69)) := by gcongr
      _ = (73 ^ 2 / (0.69 ^ 2 * 2 ^ 32) : ℝ) * X := by dsimp only [X]; ring
  have h_lhs : (0.69 / 16 : ℝ) * X ≤ (Real.log 2 / 16) * X := by gcongr
  have h_num : (3500 * 73 ^ 2 / 2 ^ 32 : ℝ) + (73 / (0.69 ^ 5 * 2 ^ 64) : ℝ) +
      (73 ^ 2 / (0.69 ^ 2 * 2 ^ 32) : ℝ) < 0.69 / 16 := by
    norm_num
  have h_comb : (0.69 / 16 : ℝ) * X ≤
      ((3500 * 73 ^ 2 / 2 ^ 32 : ℝ) + (73 / (0.69 ^ 5 * 2 ^ 64) : ℝ) +
        (73 ^ 2 / (0.69 ^ 2 * 2 ^ 32) : ℝ)) * X := by
    calc (0.69 / 16 : ℝ) * X ≤ (Real.log 2 / 16) * X := h_lhs
      _ ≤ (q.totient : ℝ) * (3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq +
          (Real.log X / Real.log 2) * Lq + (Real.sqrt X * (Real.log X) ^ 2) / Real.log 2) := h_main_ineq
      _ = (q.totient : ℝ) * (3500 * X ^ (1 / 2 : ℝ) * (Real.log X) ^ 2 * Lq) +
          (q.totient : ℝ) * ((Real.log X / Real.log 2) * Lq) +
          (q.totient : ℝ) * ((Real.sqrt X * (Real.log X) ^ 2) / Real.log 2) := by ring
      _ ≤ (3500 * 73 ^ 2 / 2 ^ 32 : ℝ) * X + (73 / (0.69 ^ 5 * 2 ^ 64) : ℝ) * X +
          (73 ^ 2 / (0.69 ^ 2 * 2 ^ 32) : ℝ) * X := add_le_add (add_le_add h_err1 h_err2) h_err3
      _ = _ := by ring
  nlinarith

end TitchmarshLinnik

end

end TensorConsequences.MillerAnkenyLinnik
