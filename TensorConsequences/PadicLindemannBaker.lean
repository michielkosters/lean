module

public import Mathlib

/-!
# Unified $p$-adic Lindemann–Weierstrass–Baker Theorem

This file formalizes the **Unified $p$-adic Lindemann–Weierstrass–Baker Theorem**
and the standalone **$p$-adic Lindemann–Weierstrass Theorem** over $\overline{\mathbb{Q}} \subseteq \mathbb{C}_p$,
conditional on OpenAI's `ComparatorChallenges/PadicSchanuel.lean` (`trdeg_ge_rationalRank`)
and `ComparatorChallenges/PadicLogarithms.lean` (`algebraicIndependent_logarithms`).

## Main Results

- `TensorConsequences.PadicLindemannBaker.padic_lindemann_weierstrass`:
  If $\alpha_1, \dots, \alpha_r \in \overline{\mathbb{Q}} \subseteq \mathbb{C}_p$ lie in the
  convergence disk of $\exp_p$ and are $\mathbb{Q}$-linearly independent, then
  $\exp_p(\alpha_1), \dots, \exp_p(\alpha_r)$ are algebraically independent over $\overline{\mathbb{Q}}$.
- `TensorConsequences.PadicLindemannBaker.padic_lindemann_weierstrass_baker`:
  If $\alpha_1, \dots, \alpha_r \in \overline{\mathbb{Q}}$ lie in the convergence disk of $\exp_p$
  and are $\mathbb{Q}$-linearly independent, and $\beta_1, \dots, \beta_s \in \overline{\mathbb{Q}}^\times$
  have $\mathbb{Q}$-linearly independent $p$-adic logarithms $\log_p(\beta_1), \dots, \log_p(\beta_s)$,
  then $\exp_p(\alpha_1), \dots, \exp_p(\alpha_r), \log_p(\beta_1), \dots, \log_p(\beta_s)$ are
  jointly algebraically independent over $\overline{\mathbb{Q}}$.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace TensorConsequences.PadicLindemannBaker

namespace OAI

open PadicComplex NormedSpace

/-- The radius of convergence of the $p$-adic exponential
(`PadicComplex.expRadius` from `PadicSchanuel.lean` / `PadicLogarithms.lean`). -/
def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

/-- Rational rank of a finite tuple
(`OAI.NumberTheory.Transcendence.PadicSchanuel.rationalRank`). -/
def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The $p$-adic exponential on `ℂ_[p]` (`NormedSpace.exp` used in `PadicSchanuel.lean`). -/
abbrev padicExp {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  NormedSpace.exp

/-- The normalized $p$-adic logarithm specification
(`PadicComplex.IsLog` from `PadicLogarithms.lean`). -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n + 1) / ((n : K) + 1)) (f (1 + x))

/-- The normalized $p$-adic logarithm on `ℂ_[p]`
(`PadicComplex.log` from `PadicLogarithms.lean`). -/
def padicLog {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

/-- The algebraic numbers, realized inside `ℂ_[p]`
(`OAI.NumberTheory.Transcendence.PadicLogarithms.cpAlg`). -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank`. -/
def trdeg_ge_rationalRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]),
    (∀ i, ‖z i‖ < expRadius p) →
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (padicExp ∘ z)))

/-- Verbatim statement of
`OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms`. -/
def algebraicIndependent_logarithms : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (padicLog ∘ a) →
    AlgebraicIndependent (cpAlg p) (padicLog ∘ a)

end OAI

open OAI

section UltrametricHelpers

variable {p : ℕ} [hp : Fact p.Prime]

private lemma p_gt_one_real : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

private lemma p_pos_real : (0 : ℝ) < p := by
  exact_mod_cast hp.out.pos

private lemma p_cp_ne_zero : (p : ℂ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

private lemma pow_multiplicity_dvd_nat (n : ℕ) (hn : n ≠ 0) :
    p ^ multiplicity p n ∣ n :=
  (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hn).mpr le_rfl

private lemma norm_p_cp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h : (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) := by simp
  rw [h, PadicComplex.norm_extends', Padic.norm_p]

private lemma norm_rat_cp (q : ℚ) : ‖(q : ℂ_[p])‖ = ‖(q : ℚ_[p])‖ := by
  have h : (q : ℂ_[p]) = ((q : ℚ_[p]) : ℂ_[p]) := by
    rw [← map_ratCast (algebraMap ℚ_[p] ℂ_[p]) q]
    rfl
  rw [h, PadicComplex.norm_extends']

private lemma norm_int_le_one_cp (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  have h : (z : ℂ_[p]) = ((z : ℚ_[p]) : ℂ_[p]) := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]) z]
    rfl
  rw [h, PadicComplex.norm_extends']
  exact Padic.norm_int_le_one z

private lemma norm_nat_le_one_cp (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using norm_int_le_one_cp (p := p) (n : ℤ)

private lemma norm_inv_nat_le_cp (n : ℕ) (hn : 0 < n) :
    ‖(n : ℂ_[p])⁻¹‖ ≤ n := by
  have h : (n : ℂ_[p]) = ((n : ℚ_[p]) : ℂ_[p]) := by simp
  rw [norm_inv, h, PadicComplex.norm_extends']
  have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Padic.norm_eq_zpow_neg_valuation hn0, Padic.valuation_natCast, zpow_neg, zpow_natCast,
    inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_multiplicity_dvd_nat n hn.ne')

private lemma norm_inv_nat_le_p_pow_cp (n : ℕ) (hn : 0 < n) :
    ‖(n : ℂ_[p])⁻¹‖ ≤ (p : ℝ) ^ n := by
  refine (norm_inv_nat_le_cp n hn).trans ?_
  have h2 : ∀ k : ℕ, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      calc k + 1 ≤ 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
  have hpow : (2 : ℝ) ^ n ≤ (p : ℝ) ^ n := by
    gcongr
    exact_mod_cast hp.out.two_le
  exact (Nat.cast_le (α := ℝ).mpr (h2 n)).trans (by simpa using hpow)

private lemma norm_inv_factorial_le_p_pow_cp (n : ℕ) :
    ‖(n.factorial : ℂ_[p])⁻¹‖ ≤ (p : ℝ) ^ n := by
  have h : (n.factorial : ℂ_[p]) = ((n.factorial : ℚ_[p]) : ℂ_[p]) := by simp
  rw [norm_inv, h, PadicComplex.norm_extends']
  have hn0 : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Padic.norm_eq_zpow_neg_valuation hn0, Padic.valuation_natCast, zpow_neg, zpow_natCast,
    inv_inv]
  exact_mod_cast Nat.pow_le_pow_right hp.out.pos (multiplicity_factorial_le p n)

private lemma norm_sum_le_const {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) (C : ℝ)
    (hC0 : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_one_add_eq_one {x : ℂ_[p]} (hx : ‖x‖ < 1) : ‖1 + x‖ = 1 := by
  have hlt : ‖x‖ < ‖(1 : ℂ_[p])‖ := by simpa using hx
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : ℂ_[p])) (y := x) hlt.ne'
  rw [norm_one, max_eq_left hx.le] at h
  exact h

private lemma norm_eval₂_rat_le {P : Polynomial ℚ} {z : ℂ_[p]} (hz : ‖z‖ ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hP : ∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ C) :
    ‖P.eval₂ (algebraMap ℚ ℂ_[p]) z‖ ≤ C := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine norm_sum_le_const _ _ C hC0 fun i _ => ?_
  rw [norm_mul, norm_pow]
  have hzpow : ‖z‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  calc ‖(algebraMap ℚ ℂ_[p] (P.coeff i))‖ * ‖z‖ ^ i
      ≤ C * 1 := mul_le_mul (by simpa using hP i) hzpow (pow_nonneg (norm_nonneg z) _) hC0
    _ = C := mul_one C

end UltrametricHelpers

section PadicLogExistence

variable {p : ℕ} [hp : Fact p.Prime]

private def logTerm (x : ℂ_[p]) (n : ℕ) : ℂ_[p] :=
  (-1) ^ n * x ^ (n + 1) / ((n : ℂ_[p]) + 1)

private def logOne (x : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, logTerm x n

private lemma norm_logTerm_le {x : ℂ_[p]} (n : ℕ) :
    ‖logTerm x n‖ ≤ ((n : ℝ) + 1) * ‖x‖ ^ (n + 1) := by
  rw [logTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_pow]
  have hn : 0 < n + 1 := Nat.succ_pos n
  have hcast : (n : ℂ_[p]) + 1 = ((n + 1 : ℕ) : ℂ_[p]) := by push_cast; ring
  have hinv : ‖((n + 1 : ℕ) : ℂ_[p])⁻¹‖ ≤ ((n + 1 : ℕ) : ℝ) :=
    norm_inv_nat_le_cp (p := p) (n + 1) hn
  rw [hcast]
  calc ‖x‖ ^ (n + 1) * ‖((n + 1 : ℕ) : ℂ_[p])⁻¹‖
      ≤ ‖x‖ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) := by gcongr
    _ = ((n : ℝ) + 1) * ‖x‖ ^ (n + 1) := by push_cast; ring

private lemma summable_logTerm {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (logTerm x) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) + 1) * ‖x‖ ^ (n + 1)) ?_ ?_
  · have hsum := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := ‖x‖)
      (by simpa using hx)
    have hsum' : Summable (fun n : ℕ => (n : ℝ) * ‖x‖ ^ n) := by
      simpa [pow_one] using hsum
    have h1 : Summable (fun n : ℕ => (n : ℝ) * ‖x‖ ^ n * ‖x‖) := hsum'.mul_right ‖x‖
    have h2 : Summable (fun n : ℕ => ‖x‖ ^ n * ‖x‖) :=
      (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_right ‖x‖
    convert h1.add h2 using 1
    ext n
    ring
  · intro n
    exact norm_logTerm_le n

private lemma logOne_hasSum {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    HasSum (logTerm x) (logOne x) :=
  (summable_logTerm hx).hasSum

private lemma logOne_zero : logOne (0 : ℂ_[p]) = 0 := by
  simp [logOne, logTerm]

private def logPoly (N : ℕ) : Polynomial ℚ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) N, Polynomial.C ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * Polynomial.X ^ n

private lemma logPoly_eval_cp (N : ℕ) (x : ℂ_[p]) :
    (logPoly N).eval₂ (algebraMap ℚ ℂ_[p]) x =
      ∑ n ∈ Finset.range N, logTerm x n := by
  change Polynomial.eval₂RingHom (algebraMap ℚ ℂ_[p]) x (logPoly N) = _
  simp only [logPoly, map_sum, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hIcc : Finset.Icc (1 : ℕ) N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm1, hmN⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨x, hx, rfl⟩
      omega
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [logTerm, Function.Embedding.coeFn_mk, map_div₀, map_pow, map_neg, map_one,
    map_natCast, Nat.add_sub_cancel]
  push_cast
  ring

private lemma one_add_X_mul_derivative_logPoly (N : ℕ) :
    (1 + Polynomial.X) * (logPoly N).derivative = 1 - (-Polynomial.X) ^ N := by
  have hIcc : Finset.Icc (1 : ℕ) N = (Finset.range N).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm1, hmN⟩
      exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨x, hx, rfl⟩
      omega
  have hderiv : (logPoly N).derivative = ∑ n ∈ Finset.range N, (-Polynomial.X) ^ n := by
    simp only [logPoly, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
    rw [← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hn0, Polynomial.C_pow,
      Polynomial.C_neg, map_one, ← mul_pow]
    congr 1
    ring
  rw [hderiv]
  have hg := geom_sum_mul (-(Polynomial.X : Polynomial ℚ)) N
  rw [mul_comm, show (1 : Polynomial ℚ) + Polynomial.X = -((-Polynomial.X) - 1) by ring,
    mul_neg, hg, neg_sub]

private def logAddMulPoly (N : ℕ) : Polynomial (Polynomial ℚ) :=
  let L : Polynomial (Polynomial ℚ) := (logPoly N).map Polynomial.C
  let q : Polynomial (Polynomial ℚ) :=
    Polynomial.C Polynomial.X + (1 + Polynomial.C Polynomial.X) * Polynomial.X
  L.comp q - L - Polynomial.C (logPoly N)

private lemma logAddMulPoly_dvd (N : ℕ) :
    ∀ a ≤ N, (Polynomial.X : Polynomial ℚ) ^ (N + 1 - a) ∣ (logAddMulPoly N).coeff a := by
  let R := Polynomial ℚ
  let Y : R := Polynomial.X
  let X' : Polynomial R := Polynomial.X
  let L : Polynomial R := (logPoly N).map (Polynomial.C : ℚ →+* R)
  let q : Polynomial R := Polynomial.C Y + (1 + Polynomial.C Y) * X'
  change ∀ a ≤ N, Y ^ (N + 1 - a) ∣ (L.comp q - L - Polynomial.C (logPoly N)).coeff a
  set P : Polynomial R := L.comp q - L - Polynomial.C (logPoly N)
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hev : P.eval 0 = L.eval Y - L.eval 0 - logPoly N := by
      simp [P, q, X', Polynomial.eval_X]
    have hL0 : L.eval (0 : R) = 0 := by
      change Polynomial.evalRingHom (0 : R) L = 0
      simp only [L, logPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [zero_pow (Nat.ne_of_gt hn.1), mul_zero]
    have hLY : L.eval Y = logPoly N := by
      change Polynomial.evalRingHom Y L = logPoly N
      simp only [L, logPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Y]
    rw [hev, hLY, hL0, sub_zero, sub_self]
  have h1X_L : (1 + X') * L.derivative = 1 - (-X') ^ N := by
    have h1 := congrArg (Polynomial.map (Polynomial.C : ℚ →+* R))
      (one_add_X_mul_derivative_logPoly N)
    simpa [L, X', Polynomial.derivative_map] using h1
  have hderivP : (1 + X') * P.derivative = (-X') ^ N - (-q) ^ N := by
    have hq_deriv : q.derivative = 1 + Polynomial.C Y := by simp [q, X']
    have hcomp : (L.comp q).derivative = (1 + Polynomial.C Y) * (L.derivative.comp q) := by
      rw [Polynomial.derivative_comp, hq_deriv, mul_comm]
    have h1q : (1 + X') * (1 + Polynomial.C Y) = 1 + q := by simp only [q, X']; ring
    have hLcomp : (1 + q) * (L.derivative.comp q) = 1 - (-q) ^ N := by
      have := congrArg (fun f : Polynomial R => f.comp q) h1X_L
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp, X',
        Polynomial.X_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.neg_comp] at this
      exact this
    calc (1 + X') * P.derivative
        = (1 + X') * ((L.comp q).derivative - L.derivative) := by
          simp [P, Polynomial.derivative_sub, Polynomial.derivative_C]
      _ = ((1 + X') * (1 + Polynomial.C Y)) * (L.derivative.comp q) - (1 + X') * L.derivative := by
          rw [hcomp]; ring
      _ = (1 + q) * (L.derivative.comp q) - (1 + X') * L.derivative := by rw [h1q]
      _ = (1 - (-q) ^ N) - (1 - (-X') ^ N) := by rw [hLcomp, h1X_L]
      _ = (-X') ^ N - (-q) ^ N := by ring
  have hnegPow : ∀ u : Polynomial R, (-u) ^ N = Polynomial.C ((-1 : R) ^ N) * u ^ N := by
    intro u
    calc (-u) ^ N = ((-1 : Polynomial R) * u) ^ N := by congr 1; ring
      _ = (-1 : Polynomial R) ^ N * u ^ N := mul_pow _ _ N
      _ = Polynomial.C ((-1 : R) ^ N) * u ^ N := by simp [Polynomial.C_pow]
  have hdvd_deriv : ∀ m < N, Y ^ (N - m) ∣ ((1 + X') * P.derivative).coeff m := by
    intro m hm
    rw [hderivP, Polynomial.coeff_sub]
    have hm1 : ((-X') ^ N).coeff m = 0 := by
      rw [hnegPow X', Polynomial.coeff_C_mul_X_pow]
      simp [hm.ne]
    rw [hm1, zero_sub, dvd_neg, hnegPow q, Polynomial.coeff_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    have hq_eq : q = (1 + Polynomial.C Y) * X' + Polynomial.C Y := by simp [q]; ring
    rw [hq_eq, add_pow, Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun k _ => ?_
    have hterm : ((1 + Polynomial.C Y) * X') ^ k * Polynomial.C Y ^ (N - k) * ↑(N.choose k) =
        Polynomial.C ((1 + Y) ^ k * Y ^ (N - k) * (N.choose k : R)) * X' ^ k := by
      rw [mul_pow]
      simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_add, map_one,
        Polynomial.C_eq_natCast]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hkm
    · subst hkm
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
    · exact dvd_zero _
  intro a ha
  induction a with
  | zero =>
    rw [hP0]
    exact dvd_zero _
  | succ m ih =>
    have hmN : m < N := ha
    have ih' := ih hmN.le
    have hcoeff : ((1 + X') * P.derivative).coeff m =
        ((m + 1 : ℕ) : R) * P.coeff (m + 1) + (m : R) * P.coeff m := by
      rw [add_mul, one_mul, Polynomial.coeff_add]
      rcases m with _ | k
      · dsimp only [X']
        rw [Polynomial.coeff_X_mul_zero, add_zero, Polynomial.coeff_derivative]
        push_cast; ring
      · simp only [X', Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast; ring
    have hd1 : Y ^ (N - m) ∣ (m : R) * P.coeff m := by
      have hsub : N + 1 - m = (N - m) + 1 := by omega
      rw [hsub, pow_succ] at ih'
      exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_right _ _) ih') _
    have hd2 : Y ^ (N - m) ∣ Polynomial.C ((m + 1 : ℕ) : ℚ) * P.coeff (m + 1) := by
      have := hdvd_deriv m hmN
      rw [hcoeff] at this
      simpa [Polynomial.C_eq_natCast] using (dvd_add_left hd1).mp this
    have hinv : P.coeff (m + 1) =
        Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) *
          (Polynomial.C ((m + 1 : ℕ) : ℚ) * P.coeff (m + 1)) := by
      rw [← mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one, one_mul]
    rw [hinv]
    simpa [Nat.succ_sub_succ] using dvd_mul_of_dvd_right hd2 _

private lemma logOne_mul_add {x y : ℂ_[p]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    logOne (x + y + x * y) = logOne x + logOne y := by
  have hxy_norm : ‖x + y + x * y‖ ≤ max ‖x‖ ‖y‖ := by
    refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ ?_)
    · exact PadicComplex.isNonarchimedean p x y
    · rw [norm_mul]
      calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
        _ ≤ max ‖x‖ ‖y‖ := le_max_right _ _
  have hxy : ‖x + y + x * y‖ < 1 := hxy_norm.trans_lt (max_lt hx hy)
  set r : ℝ := max ‖x‖ ‖y‖
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg x)
  have hr1 : r < 1 := max_lt hx hy
  have hx_r : ‖x‖ ≤ r := le_max_left _ _
  have hy_r : ‖y‖ ≤ r := le_max_right _ _
  have h_tendsto : Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, logTerm (x + y + x * y) n) -
        (∑ n ∈ Finset.range N, logTerm x n) -
        (∑ n ∈ Finset.range N, logTerm y n))
      Filter.atTop (𝓝 (logOne (x + y + x * y) - logOne x - logOne y)) :=
    ((logOne_hasSum hxy).tendsto_sum_nat.sub
      (logOne_hasSum hx).tendsto_sum_nat).sub (logOne_hasSum hy).tendsto_sum_nat
  have h_bound : ∀ N : ℕ, 1 ≤ N →
      ‖(∑ n ∈ Finset.range N, logTerm (x + y + x * y) n) -
        (∑ n ∈ Finset.range N, logTerm x n) -
        (∑ n ∈ Finset.range N, logTerm y n)‖ ≤ (N : ℝ) * r ^ (N + 1) := by
    intro N _
    let R := Polynomial ℚ
    let Y : R := Polynomial.X
    let X' : Polynomial R := Polynomial.X
    let L : Polynomial R := (logPoly N).map (Polynomial.C : ℚ →+* R)
    let q : Polynomial R := Polynomial.C Y + (1 + Polynomial.C Y) * X'
    let P : Polynomial R := logAddMulPoly N
    let evY : R →+* ℂ_[p] := Polynomial.eval₂RingHom (algebraMap ℚ ℂ_[p]) y
    have hevY_comp : evY.comp (Polynomial.C : ℚ →+* R) = algebraMap ℚ ℂ_[p] := by
      ext q0; simp [evY]
    have hevY_Y : evY Y = y := by
      change Polynomial.eval₂ (algebraMap ℚ ℂ_[p]) y Polynomial.X = y
      simp
    have heval :
        (∑ n ∈ Finset.range N, logTerm (x + y + x * y) n) -
          (∑ n ∈ Finset.range N, logTerm x n) -
          (∑ n ∈ Finset.range N, logTerm y n) =
        (P.map evY).eval x := by
      rw [← logPoly_eval_cp N (x + y + x * y), ← logPoly_eval_cp N x,
        ← logPoly_eval_cp N y]
      have hmapL : L.map evY = (logPoly N).map (algebraMap ℚ ℂ_[p]) := by
        rw [Polynomial.map_map, hevY_comp]
      have hmapq : q.map evY = Polynomial.C y + (1 + Polynomial.C y) * Polynomial.X := by
        simp [q, X', hevY_Y]
      have hmapC : (Polynomial.C (logPoly N)).map evY =
          Polynomial.C ((logPoly N).eval₂ (algebraMap ℚ ℂ_[p]) y) := by
        rw [Polynomial.map_C]
        rfl
      have hP_def : P = L.comp q - L - Polynomial.C (logPoly N) := rfl
      rw [hP_def, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_comp,
        hmapL, hmapq, hmapC, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_map,
        Polynomial.eval_map, Polynomial.eval_C]
      have harg : y + (1 + y) * x = x + y + x * y := by ring
      rw [harg]
    rw [heval]
    have hP_deg : P.natDegree ≤ N := by
      have hL_deg : (logPoly N).natDegree ≤ N := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using hn.2)
      have hL'_deg : L.natDegree ≤ N := (Polynomial.natDegree_map_le).trans hL_deg
      have h1Y_deg : (1 + Polynomial.C Y : Polynomial R).natDegree = 0 := by
        rw [← Polynomial.C_1, ← Polynomial.C_add, Polynomial.natDegree_C]
      have hq_deg : q.natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [h1Y_deg, zero_add]
        simp [X']
      have hcomp_deg : (L.comp q).natDegree ≤ N := by
        refine (Polynomial.natDegree_comp_le).trans ?_
        calc L.natDegree * q.natDegree ≤ N * 1 := Nat.mul_le_mul hL'_deg hq_deg
          _ = N := mul_one N
      change (L.comp q - L - Polynomial.C (logPoly N)).natDegree ≤ N
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le hcomp_deg hL'_deg)
    have hP_sum : (P.map evY).eval x =
        ∑ a ∈ Finset.range (N + 1), evY (P.coeff a) * x ^ a := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt ((Polynomial.natDegree_map_le).trans hP_deg)
        (Nat.lt_succ_self N))]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    rw [hP_sum]
    refine norm_sum_le_const _ _ ((N : ℝ) * r ^ (N + 1)) (by positivity) fun a ha => ?_
    have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    obtain ⟨Qa, hQa⟩ := logAddMulPoly_dvd N a haN
    have hcoeff_bound : ∀ b : ℕ, ‖((P.coeff a).coeff b : ℂ_[p])‖ ≤ N := by
      intro b
      let qZ : Polynomial (Polynomial ℤ) :=
        Polynomial.C Polynomial.X + (1 + Polynomial.C Polynomial.X) * Polynomial.X
      let XZ : Polynomial (Polynomial ℤ) := Polynomial.X
      let YZ : Polynomial ℤ := Polynomial.X
      let iR : Polynomial ℤ →+* R := Polynomial.mapRingHom (Int.castRingHom ℚ)
      let iPR : Polynomial (Polynomial ℤ) →+* Polynomial R := Polynomial.mapRingHom iR
      have hiR_X : iR Polynomial.X = Y := by
        dsimp only [iR]
        rw [Polynomial.coe_mapRingHom, Polynomial.map_X]
      have hiPR_q : iPR qZ = q := by
        dsimp only [iPR]
        rw [Polynomial.coe_mapRingHom]
        simp [qZ, q, X', hiR_X]
      have hiPR_X : iPR XZ = X' := by
        dsimp only [iPR]
        rw [Polynomial.coe_mapRingHom]
        simp [XZ, X']
      have hiPR_C : iPR (Polynomial.C YZ) = Polynomial.C Y := by
        dsimp only [iPR]
        rw [Polynomial.coe_mapRingHom]
        simp [YZ, hiR_X]
      have hP_eq : P = ∑ n ∈ Finset.Icc (1 : ℕ) N,
          Polynomial.C (Polynomial.C ((-1 : ℚ) ^ (n - 1) / (n : ℚ))) *
            (q ^ n - X' ^ n - Polynomial.C (Y ^ n)) := by
        have h1 : L.comp q = ∑ n ∈ Finset.Icc (1 : ℕ) N,
            Polynomial.C (Polynomial.C ((-1 : ℚ) ^ (n - 1) / (n : ℚ))) * q ^ n := by
          simp only [L, logPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.sum_comp, Polynomial.mul_comp,
            Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        have h2 : L = ∑ n ∈ Finset.Icc (1 : ℕ) N,
            Polynomial.C (Polynomial.C ((-1 : ℚ) ^ (n - 1) / (n : ℚ))) * X' ^ n := by
          simp only [L, logPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, X']
        have h3 : Polynomial.C (logPoly N) = ∑ n ∈ Finset.Icc (1 : ℕ) N,
            Polynomial.C (Polynomial.C ((-1 : ℚ) ^ (n - 1) / (n : ℚ))) * Polynomial.C (Y ^ n) := by
          simp only [logPoly, map_sum, map_mul, Polynomial.C_pow, Y]
        change L.comp q - L - Polynomial.C (logPoly N) = _
        rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hP_eq, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Rat.cast_sum]
      refine norm_sum_le_const _ _ (N : ℝ) (by positivity) fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hpoly_int : q ^ n - X' ^ n - Polynomial.C (Y ^ n) =
          iPR (qZ ^ n - XZ ^ n - Polynomial.C (YZ ^ n)) := by
        simp [map_sub, map_pow, hiPR_q, hiPR_X, hiPR_C]
      rw [Polynomial.coeff_C_mul, hpoly_int, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        Polynomial.coeff_C_mul]
      dsimp only [iR]
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Int.coe_castRingHom]
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
        Rat.cast_natCast, Rat.cast_intCast, norm_mul]
      have hnorm_rat : ‖(-1 : ℂ_[p]) ^ (n - 1) / (n : ℂ_[p])‖ ≤ N := by
        rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact (norm_inv_nat_le_cp n hn.1).trans (by exact_mod_cast hn.2)
      calc ‖(-1 : ℂ_[p]) ^ (n - 1) / (n : ℂ_[p])‖ *
              ‖(((qZ ^ n - XZ ^ n - Polynomial.C (YZ ^ n)).coeff a).coeff b : ℂ_[p])‖
          ≤ N * 1 := mul_le_mul hnorm_rat (norm_int_le_one_cp _) (norm_nonneg _) (by positivity)
        _ = N := mul_one _
    have hQa_bound : ∀ j : ℕ, ‖(Qa.coeff j : ℂ_[p])‖ ≤ N := by
      intro j
      have hshift : Qa.coeff j = (P.coeff a).coeff (j + (N + 1 - a)) := by
        rw [hQa, mul_comm, Polynomial.coeff_mul_X_pow]
      rw [hshift]
      exact hcoeff_bound _
    have hev_Qa : ‖evY Qa‖ ≤ N :=
      norm_eval₂_rat_le hy.le (by positivity) hQa_bound
    have hev_Pa : evY (P.coeff a) = y ^ (N + 1 - a) * evY Qa := by
      rw [hQa, map_mul, map_pow, hevY_Y]
    rw [hev_Pa, norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖y‖ ^ (N + 1 - a) * ‖evY Qa‖ * ‖x‖ ^ a
        ≤ r ^ (N + 1 - a) * N * r ^ a := by gcongr
      _ = N * (r ^ (N + 1 - a) * r ^ a) := by ring
      _ = N * r ^ (N + 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h_zero : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) Filter.atTop (𝓝 0) := by
    have hsum := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := r)
      (abs_lt.mpr ⟨by linarith, hr1⟩)
    have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) Filter.atTop (𝓝 0) := by
      simpa [pow_one] using hsum.tendsto_atTop_zero
    have h2 : (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) = (fun N : ℕ => (N : ℝ) * r ^ N * r) := by
      ext N; ring
    rw [h2]
    simpa using htend.mul_const r
  have h_le_zero : ‖logOne (x + y + x * y) - logOne x - logOne y‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' h_tendsto.norm h_zero fun N => by
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · exact h_bound N (Nat.pos_of_ne_zero hN)
  have h0 : logOne (x + y + x * y) - logOne x - logOne y = 0 := norm_le_zero_iff.mp h_le_zero
  linear_combination h0

private theorem isLog_exists : ∃ f : ℂ_[p] → ℂ_[p], IsLog p f := by
  classical
  let H1 : Subgroup ℂ_[p]ˣ := {
    carrier := {u : ℂ_[p]ˣ | ‖(u : ℂ_[p]) - 1‖ < 1}
    one_mem' := by simp
    mul_mem' := by
      intro u v hu hv
      have hv1 : ‖(v : ℂ_[p])‖ = 1 := by simpa using norm_one_add_eq_one (p := p) hv
      have heq : ((u * v : ℂ_[p]ˣ) : ℂ_[p]) - 1 =
          ((u : ℂ_[p]) - 1) * (v : ℂ_[p]) + ((v : ℂ_[p]) - 1) := by
        push_cast; ring
      rw [Set.mem_ofPred_eq, heq]
      refine (PadicComplex.isNonarchimedean p _ _).trans_lt (max_lt ?_ hv)
      rw [norm_mul, hv1, mul_one]
      exact hu
    inv_mem' := by
      intro u hu
      have hu1 : ‖(u : ℂ_[p])‖ = 1 := by simpa using norm_one_add_eq_one (p := p) hu
      have hinv1 : ‖((u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])‖ = 1 := by
        rw [Units.val_inv_eq_inv_val, norm_inv, hu1, inv_one]
      have heq : ((u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) - 1 =
          -((u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * ((u : ℂ_[p]) - 1) := by
        rw [Units.val_inv_eq_inv_val]
        have hu0 : (u : ℂ_[p]) ≠ 0 := u.ne_zero
        field_simp
        ring
      rw [Set.mem_ofPred_eq, heq, norm_mul, norm_neg, hinv1, one_mul]
      exact hu
  }
  let pUnit : ℂ_[p]ˣ := Units.mk0 (p : ℂ_[p]) p_cp_ne_zero
  let H : Subgroup ℂ_[p]ˣ := H1 ⊔ Subgroup.zpowers pUnit
  have hH_decomp : ∀ x ∈ H, ∃ u : H1, ∃ k : ℤ, x = u.1 * pUnit ^ k := by
    intro x hx
    rw [Subgroup.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [Subgroup.mem_zpowers_iff] at hv
    obtain ⟨k, rfl⟩ := hv
    exact ⟨⟨u, hu⟩, k, rfl⟩
  have hH_unique : ∀ {u1 u2 : H1} {k1 k2 : ℤ},
      u1.1 * pUnit ^ k1 = u2.1 * pUnit ^ k2 → u1 = u2 ∧ k1 = k2 := by
    intro u1 u2 k1 k2 heq
    have hnorm1 : ‖(u1.1 : ℂ_[p])‖ = 1 := by simpa using norm_one_add_eq_one (p := p) u1.2
    have hnorm2 : ‖(u2.1 : ℂ_[p])‖ = 1 := by simpa using norm_one_add_eq_one (p := p) u2.2
    have hnorm_eq := congrArg (fun z : ℂ_[p]ˣ => ‖(z : ℂ_[p])‖) heq
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, norm_mul, norm_zpow, hnorm1, hnorm2,
      one_mul, pUnit, Units.val_mk0, norm_p_cp, inv_zpow, ← zpow_neg] at hnorm_eq
    have hk : k1 = k2 := by
      have hinj := (zpow_right_strictMono₀ (p_gt_one_real (p := p))).injective
      exact neg_injective (hinj hnorm_eq)
    subst hk
    exact ⟨Subtype.ext (mul_right_cancel heq), rfl⟩
  let H_add : AddSubgroup (Additive ℂ_[p]ˣ) := {
    carrier := {x : Additive ℂ_[p]ˣ | x.toMul ∈ H}
    zero_mem' := H.one_mem
    add_mem' := fun {a b} ha hb => H.mul_mem ha hb
    neg_mem' := fun {a} ha => H.inv_mem ha
  }
  let getU (x : H_add) : H1 := Classical.choose (hH_decomp x.1.toMul x.2)
  let getK (x : H_add) : ℤ := Classical.choose (Classical.choose_spec (hH_decomp x.1.toMul x.2))
  have hget : ∀ x : H_add, x.1.toMul = (getU x).1 * pUnit ^ (getK x) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hH_decomp x.1.toMul x.2))
  let φ : H_add →+ ℂ_[p] := {
    toFun := fun x => logOne (((getU x).1 : ℂ_[p]) - 1)
    map_zero' := by
      have hu : getU 0 = 1 := by
        have h0 := hget 0
        have : (1 : ℂ_[p]ˣ) = (1 : H1).1 * pUnit ^ (0 : ℤ) := by simp
        exact (hH_unique (h0.symm.trans this)).1
      simp [hu, logOne_zero]
    map_add' := fun a b => by
      have hadd := hget (a + b)
      have ha := hget a
      have hb := hget b
      have hmul : (a + b).1.toMul = ((getU a).1 * (getU b).1) * pUnit ^ (getK a + getK b) := by
        change a.1.toMul * b.1.toMul = _
        rw [ha, hb, zpow_add]
        ac_rfl
      have hu_eq : getU (a + b) = getU a * getU b :=
        (hH_unique (hadd.symm.trans hmul)).1
      rw [hu_eq]
      have heq : (((getU a * getU b).1 : ℂ_[p]ˣ) : ℂ_[p]) - 1 =
          (((getU a).1 : ℂ_[p]) - 1) + (((getU b).1 : ℂ_[p]) - 1) +
            (((getU a).1 : ℂ_[p]) - 1) * (((getU b).1 : ℂ_[p]) - 1) := by
        push_cast; ring
      rw [heq]
      exact logOne_mul_add (getU a).2 (getU b).2
  }
  let _ : DivisibleBy ℂ_[p] ℤ := {
    div := fun x n => (n : ℂ_[p])⁻¹ * x
    div_zero := fun x => by simp
    div_cancel := fun {n} x hn => by
      simp only [zsmul_eq_mul]
      have hn' : (n : ℂ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hn
      rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  }
  have hinj : Module.Injective ℤ ℂ_[p] := (Module.Baer.of_divisible ℂ_[p]).injective
  obtain ⟨ψ, hψ⟩ := hinj.out H_add.subtype.toIntLinearMap Subtype.coe_injective φ.toIntLinearMap
  let f : ℂ_[p] → ℂ_[p] := fun x =>
    if hx : x = 0 then 0 else ψ (Additive.ofMul (Units.mk0 x hx))
  refine ⟨f, ?_⟩
  refine { at_zero := ?_, mul := ?_, at_p := ?_, series := ?_ }
  · simp [f]
  · intro x y hx hy
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [f, hxy, hx, hy, ↓reduceDIte]
    have hmk : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by
      ext; rfl
    rw [hmk, ofMul_mul, map_add]
  · have hp0 : (p : ℂ_[p]) ≠ 0 := p_cp_ne_zero
    simp only [f, hp0, ↓reduceDIte]
    have hp_mem : Additive.ofMul (Units.mk0 (p : ℂ_[p]) hp0) ∈ H_add := by
      change pUnit ∈ H
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers pUnit)
    have h1 := hψ ⟨Additive.ofMul (Units.mk0 (p : ℂ_[p]) hp0), hp_mem⟩
    change ψ (H_add.subtype.toIntLinearMap ⟨Additive.ofMul (Units.mk0 (p : ℂ_[p]) hp0), hp_mem⟩) = 0
    rw [h1]
    have hu : getU ⟨Additive.ofMul (Units.mk0 (p : ℂ_[p]) hp0), hp_mem⟩ = 1 := by
      have h0 := hget ⟨Additive.ofMul (Units.mk0 (p : ℂ_[p]) hp0), hp_mem⟩
      have hp1 : pUnit = (1 : H1).1 * pUnit ^ (1 : ℤ) := by simp
      exact (hH_unique (h0.symm.trans hp1)).1
    simp [φ, hu, logOne_zero]
  · intro x hx
    have h1x_norm : ‖1 + x‖ = 1 := norm_one_add_eq_one hx
    have h1x_ne : 1 + x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1x_norm
      exact one_ne_zero h1x_norm.symm
    have h1x_mem : Additive.ofMul (Units.mk0 (1 + x) h1x_ne) ∈ H_add := by
      change (Units.mk0 (1 + x) h1x_ne : ℂ_[p]ˣ) ∈ H
      refine Subgroup.mem_sup_left ?_
      change ‖1 + x - 1‖ < 1
      simpa using hx
    have hval : f (1 + x) = logOne x := by
      simp only [f, h1x_ne, ↓reduceDIte]
      have h1 := hψ ⟨Additive.ofMul (Units.mk0 (1 + x) h1x_ne), h1x_mem⟩
      change ψ (H_add.subtype.toIntLinearMap
        ⟨Additive.ofMul (Units.mk0 (1 + x) h1x_ne), h1x_mem⟩) = logOne x
      rw [h1]
      have hu : getU ⟨Additive.ofMul (Units.mk0 (1 + x) h1x_ne), h1x_mem⟩ =
          ⟨Units.mk0 (1 + x) h1x_ne, by change ‖1 + x - 1‖ < 1; simpa using hx⟩ := by
        have h0 := hget ⟨Additive.ofMul (Units.mk0 (1 + x) h1x_ne), h1x_mem⟩
        have h0' : Units.mk0 (1 + x) h1x_ne =
            (getU ⟨Additive.ofMul (Units.mk0 (1 + x) h1x_ne), h1x_mem⟩).1 *
              pUnit ^ (getK ⟨Additive.ofMul (Units.mk0 (1 + x) h1x_ne), h1x_mem⟩) := h0
        have heq : Units.mk0 (1 + x) h1x_ne =
            Units.mk0 (1 + x) h1x_ne * pUnit ^ (0 : ℤ) := by simp
        exact (hH_unique (h0'.symm.trans heq)).1
      simp [φ, hu]
    rw [hval]
    exact logOne_hasSum hx

private lemma isLog_padicLog : IsLog p (padicLog (p := p)) :=
  Classical.epsilon_spec (isLog_exists (p := p))

private lemma padicLog_pow {x : ℂ_[p]} (hx : x ≠ 0) (n : ℕ) :
    padicLog (x ^ n) = (n : ℂ_[p]) * padicLog x := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have h := (isLog_padicLog (p := p)).mul one_ne_zero one_ne_zero
    rw [one_mul] at h
    exact add_eq_left.mp h.symm
  | succ n ih =>
    rw [pow_succ, (isLog_padicLog (p := p)).mul (pow_ne_zero n hx) hx, ih]
    push_cast; ring

private lemma padicLog_zpow {x : ℂ_[p]} (hx : x ≠ 0) (z : ℤ) :
    padicLog (x ^ z) = (z : ℂ_[p]) * padicLog x := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa using padicLog_pow hx n
  · rw [zpow_neg, zpow_natCast]
    have hpow0 : x ^ n ≠ 0 := pow_ne_zero n hx
    have hinv0 : (x ^ n)⁻¹ ≠ 0 := inv_ne_zero hpow0
    have h := (isLog_padicLog (p := p)).mul hinv0 hpow0
    rw [inv_mul_cancel₀ hpow0] at h
    have h1 : padicLog (1 : ℂ_[p]) = 0 := by simpa using padicLog_pow one_ne_zero 0
    rw [h1, padicLog_pow hx n] at h
    push_cast
    linear_combination -h

private lemma padicLog_eq_logOne {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    padicLog (1 + x) = logOne x :=
  ((isLog_padicLog (p := p)).series hx).tsum_eq.symm

end PadicLogExistence

section PadicExpLogAlgebraicity

variable {p : ℕ} [hp : Fact p.Prime]

private lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos p_pos_real _

private lemma expRadius_le_one : expRadius p < 1 := by
  rw [expRadius]
  refine Real.rpow_lt_one_of_one_lt_of_neg p_gt_one_real ?_
  rw [neg_div, neg_lt_zero]
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr p_gt_one_real
  positivity

private lemma p_pow_neg_three_lt_expRadius : (p : ℝ) ^ (-3 : ℤ) < expRadius p := by
  rw [expRadius, ← Real.rpow_intCast]
  refine Real.rpow_lt_rpow_of_exponent_lt p_gt_one_real ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have h1 : -1 ≤ -1 / ((p : ℝ) - 1) := by
    rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]
    exact hp1
  linarith

private lemma expRadius_le_expSeries_radius :
    ENNReal.ofReal (expRadius p) ≤ (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius := by
  let r0 : NNReal := ⟨expRadius p, expRadius_pos.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal expRadius_pos.le]
  change (r0 : ENNReal) ≤ (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [NormedSpace.expSeries, norm_smul]
  have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] n ℂ_[p]‖ ≤ 1 := by
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
    simp only [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul]
    refine (List.norm_prod_le _).trans ?_
    rw [List.ofFn_eq_map, List.map_map]
    rfl
  have hfac : ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (expRadius p)⁻¹ ^ n := by
    have hn0 : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hn0, Padic.valuation_natCast, zpow_neg,
      zpow_natCast, inv_inv]
    have hm : (p - 1) * multiplicity p n.factorial ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn).le
    have hm_real : ((multiplicity p n.factorial : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr p_gt_one_real
      rw [le_div_iff₀ hp1, mul_comm]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hm
    have hpow1 : (p : ℝ) ^ multiplicity p n.factorial =
        (p : ℝ) ^ ((multiplicity p n.factorial : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
    have hpow2 : (expRadius p)⁻¹ ^ n = (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) := by
      rw [expRadius, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul p_pos_real.le,
        ← Real.rpow_neg p_pos_real.le]
      congr 1
      ring
    rw [hpow1, hpow2]
    exact Real.rpow_le_rpow_of_exponent_le p_gt_one_real.le hm_real
  have hr0_eq : (r0 : ℝ) = expRadius p := rfl
  rw [hr0_eq]
  calc ‖(n.factorial : ℚ_[p])⁻¹‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] n ℂ_[p]‖ *
          (expRadius p) ^ n
      ≤ (expRadius p)⁻¹ ^ n * 1 * (expRadius p) ^ n := by
        gcongr
        · exact pow_nonneg expRadius_pos.le _
        · exact pow_nonneg (inv_nonneg.mpr expRadius_pos.le) _
    _ = 1 := by
        rw [mul_one, ← mul_pow, inv_mul_cancel₀ expRadius_pos.ne', one_pow]

private lemma mem_eball_expSeries_of_lt_expRadius {z : ℂ_[p]} (hz : ‖z‖ < expRadius p) :
    z ∈ Metric.eball (0 : ℂ_[p]) (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius := by
  rw [Metric.mem_eball, edist_zero_right]
  calc ‖z‖ₑ < ENNReal.ofReal (expRadius p) := by
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff expRadius_pos).mpr hz
    _ ≤ (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius := expRadius_le_expSeries_radius

private lemma padicExp_add {x y : ℂ_[p]} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    padicExp (x + y) = padicExp x * padicExp y :=
  NormedSpace.exp_add_of_mem_ball (𝕂 := ℚ_[p])
    (mem_eball_expSeries_of_lt_expRadius hx) (mem_eball_expSeries_of_lt_expRadius hy)

private lemma padicExp_nat_mul {z : ℂ_[p]} (hz : ‖z‖ < expRadius p) (n : ℕ) :
    padicExp ((n : ℂ_[p]) * z) = (padicExp z) ^ n := by
  induction n with
  | zero => simp [padicExp, NormedSpace.exp_zero]
  | succ n ih =>
    have hn_norm : ‖(n : ℂ_[p]) * z‖ < expRadius p := by
      rw [norm_mul]
      calc ‖(n : ℂ_[p])‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact norm_nat_le_one_cp n
        _ = ‖z‖ := one_mul _
        _ < expRadius p := hz
    push_cast
    rw [add_mul, one_mul, padicExp_add hn_norm hz, ih, pow_succ]

private def expPoly (N : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (N + 1), Polynomial.C ((m.factorial : ℚ)⁻¹) * Polynomial.X ^ m

private lemma expPoly_eval_cp (N : ℕ) (u : ℂ_[p]) :
    (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) u =
      ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℂ_[p])⁻¹) * u ^ m := by
  change Polynomial.eval₂RingHom (algebraMap ℚ ℂ_[p]) u (expPoly N) = _
  simp only [expPoly, map_sum, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, map_inv₀, map_natCast]

private lemma derivative_expPoly (N : ℕ) :
    (expPoly N).derivative = expPoly N - Polynomial.C ((N.factorial : ℚ)⁻¹) * Polynomial.X ^ N := by
  simp only [expPoly, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Polynomial.C_0, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_range_succ, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, ← Polynomial.C_mul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  field_simp

private lemma expPoly_comp_logPoly_coeff_eq_zero (N : ℕ) :
    ∀ k ≤ N, ((expPoly N).comp (logPoly N) - (1 + Polynomial.X)).coeff k = 0 := by
  set R := (expPoly N).comp (logPoly N) - (1 + Polynomial.X)
  have hR0 : R.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hL0 : (logPoly N).eval 0 = 0 := by
      change Polynomial.evalRingHom 0 (logPoly N) = 0
      simp only [logPoly, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [zero_pow (Nat.ne_of_gt hn.1), mul_zero]
    have hE0 : (expPoly N).eval 0 = 1 := by
      change Polynomial.evalRingHom 0 (expPoly N) = 1
      simp only [expPoly, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_range_succ']
      have h0 : ∑ x ∈ Finset.range N, ((x + 1).factorial : ℚ)⁻¹ * (0 : ℚ) ^ (x + 1) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp
      rw [h0, zero_add]
      simp
    simp [R, hL0, hE0]
  have hX_dvd_L : Polynomial.X ∣ logPoly N := by
    simp only [logPoly]
    refine Finset.dvd_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.ne_of_gt hn.1)) _
  have hXN_dvd : Polynomial.X ^ N ∣
      ((1 + Polynomial.X) * R.derivative - R) := by
    have hderiv : R.derivative =
        (logPoly N).derivative * ((expPoly N).derivative.comp (logPoly N)) - 1 := by
      simp [R, Polynomial.derivative_sub, Polynomial.derivative_comp]
    have h1X_L := one_add_X_mul_derivative_logPoly N
    have hE_deriv := derivative_expPoly N
    have hcomp_deriv : (expPoly N).derivative.comp (logPoly N) =
        (R + (1 + Polynomial.X)) -
          Polynomial.C ((N.factorial : ℚ)⁻¹) * (logPoly N) ^ N := by
      rw [hE_deriv, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      simp [R]
    have hmul : (1 + Polynomial.X) * R.derivative - R =
        (-Polynomial.X) ^ N * (-(R + (1 + Polynomial.X))) -
          (1 - (-Polynomial.X) ^ N) * Polynomial.C ((N.factorial : ℚ)⁻¹) * (logPoly N) ^ N := by
      rw [hderiv, mul_sub, mul_one, ← mul_assoc, h1X_L, hcomp_deriv]
      ring
    rw [hmul]
    refine dvd_sub ?_ ?_
    · rw [neg_eq_neg_one_mul, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX_dvd_L N) _
  intro k hk
  induction k with
  | zero => exact hR0
  | succ m ih =>
    have hmN : m < N := hk
    have ih' := ih hmN.le
    have hcoeff0 : ((1 + Polynomial.X) * R.derivative - R).coeff m = 0 := by
      obtain ⟨Q, hQ⟩ := hXN_dvd
      rw [hQ, Polynomial.coeff_X_pow_mul']
      simp [hmN]
    have hcoeff_eq : ((1 + Polynomial.X) * R.derivative - R).coeff m =
        ((m + 1 : ℕ) : ℚ) * R.coeff (m + 1) + ((m : ℚ) - 1) * R.coeff m := by
      rw [Polynomial.coeff_sub, add_mul, one_mul, Polynomial.coeff_add,
        Polynomial.coeff_derivative]
      rcases m with _ | k
      · simp only [Polynomial.coeff_X_mul_zero, add_zero, Nat.cast_zero, zero_add, one_mul,
          zero_sub, neg_mul]
        ring
      · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast; ring
    rw [hcoeff_eq, ih', mul_zero, add_zero] at hcoeff0
    exact (mul_eq_zero.mp hcoeff0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

private lemma norm_poly_mul_p_pow_le {f g : Polynomial ℚ}
    (hf : ∀ j, ‖(f.coeff j : ℂ_[p])‖ ≤ (p : ℝ) ^ j)
    (hg : ∀ j, ‖(g.coeff j : ℂ_[p])‖ ≤ (p : ℝ) ^ j) :
    ∀ k, ‖((f * g).coeff k : ℂ_[p])‖ ≤ (p : ℝ) ^ k := by
  intro k
  rw [Polynomial.coeff_mul, Rat.cast_sum]
  refine norm_sum_le_const _ _ ((p : ℝ) ^ k) (by positivity) fun ij hij => ?_
  have hij_eq : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [Rat.cast_mul, norm_mul]
  calc ‖(f.coeff ij.1 : ℂ_[p])‖ * ‖(g.coeff ij.2 : ℂ_[p])‖
      ≤ (p : ℝ) ^ ij.1 * (p : ℝ) ^ ij.2 := by gcongr; exact hf ij.1; exact hg ij.2
    _ = (p : ℝ) ^ (ij.1 + ij.2) := by rw [← pow_add]
    _ = (p : ℝ) ^ k := by rw [hij_eq]

private lemma norm_logOne_le_of_le_p_neg_three {y : ℂ_[p]} (hy : ‖y‖ ≤ (p : ℝ) ^ (-3 : ℤ)) :
    ‖logOne y‖ ≤ ‖y‖ := by
  have hy1 : ‖y‖ < 1 :=
    hy.trans_lt (p_pow_neg_three_lt_expRadius.trans expRadius_le_one)
  have hterm : ∀ n : ℕ, ‖logTerm y n‖ ≤ ‖y‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [logTerm]
    · have h1 := norm_logTerm_le (p := p) (x := y) n
      have h2 : ∀ k : ℕ, k ≤ 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          calc k + 1 ≤ 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
      have hnp1 : (n : ℝ) + 1 ≤ (p : ℝ) ^ (n + 1) := by
        exact_mod_cast (h2 (n + 1)).trans (Nat.pow_le_pow_left hp.out.two_le _)
      have hpow : ‖y‖ ^ n ≤ (p : ℝ) ^ (-3 * (n : ℤ)) := by
        calc ‖y‖ ^ n ≤ ((p : ℝ) ^ (-3 : ℤ)) ^ n := pow_le_pow_left₀ (norm_nonneg y) hy n
          _ = (p : ℝ) ^ (-3 * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      have hexp : (p : ℝ) ^ (n + 1) * (p : ℝ) ^ (-3 * (n : ℤ)) ≤ 1 := by
        rw [← zpow_natCast (p : ℝ) (n + 1), ← zpow_add₀ p_pos_real.ne']
        exact zpow_le_one_of_nonpos₀ p_gt_one_real.le (by omega)
      calc ‖logTerm y n‖ ≤ ((n : ℝ) + 1) * ‖y‖ ^ (n + 1) := h1
        _ = ((n : ℝ) + 1) * ‖y‖ ^ n * ‖y‖ := by rw [pow_succ']; ring
        _ ≤ ((p : ℝ) ^ (n + 1) * (p : ℝ) ^ (-3 * (n : ℤ))) * ‖y‖ := by gcongr
        _ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
  have hsum_le : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, logTerm y n‖ ≤ ‖y‖ := fun N =>
    norm_sum_le_const _ _ ‖y‖ (norm_nonneg y) fun n _ => hterm n
  exact le_of_tendsto (logOne_hasSum hy1).tendsto_sum_nat.norm (Filter.Eventually.of_forall hsum_le)

private lemma exp_logOne_eq_one_add {y : ℂ_[p]} (hy : ‖y‖ ≤ (p : ℝ) ^ (-3 : ℤ)) :
    padicExp (logOne y) = 1 + y := by
  have hy1 : ‖y‖ < 1 := hy.trans_lt (p_pow_neg_three_lt_expRadius.trans expRadius_le_one)
  set u : ℂ_[p] := logOne y
  have hu_norm : ‖u‖ ≤ (p : ℝ) ^ (-3 : ℤ) :=
    (norm_logOne_le_of_le_p_neg_three hy).trans hy
  have hu_rad : ‖u‖ < expRadius p := hu_norm.trans_lt p_pow_neg_three_lt_expRadius
  let uSeq : ℕ → ℂ_[p] := fun N => (logPoly N).eval₂ (algebraMap ℚ ℂ_[p]) y
  have huSeq_norm : ∀ N, ‖uSeq N‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by
    intro N
    rw [show uSeq N = ∑ n ∈ Finset.range N, logTerm y n from logPoly_eval_cp N y]
    refine (norm_sum_le_const _ _ ‖y‖ (norm_nonneg y) fun n _ => ?_).trans hy
    rcases eq_or_ne n 0 with rfl | hn
    · simp [logTerm]
    · have h1 := norm_logTerm_le (p := p) (x := y) n
      have h2 : ∀ k : ℕ, k ≤ 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          calc k + 1 ≤ 2 ^ k + 2 ^ k := by omega
            _ = 2 ^ (k + 1) := by ring
      have hnp1 : (n : ℝ) + 1 ≤ (p : ℝ) ^ (n + 1) := by
        exact_mod_cast (h2 (n + 1)).trans (Nat.pow_le_pow_left hp.out.two_le _)
      have hpow : ‖y‖ ^ n ≤ (p : ℝ) ^ (-3 * (n : ℤ)) := by
        calc ‖y‖ ^ n ≤ ((p : ℝ) ^ (-3 : ℤ)) ^ n := pow_le_pow_left₀ (norm_nonneg y) hy n
          _ = (p : ℝ) ^ (-3 * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      have hexp : (p : ℝ) ^ (n + 1) * (p : ℝ) ^ (-3 * (n : ℤ)) ≤ 1 := by
        rw [← zpow_natCast (p : ℝ) (n + 1), ← zpow_add₀ p_pos_real.ne']
        exact zpow_le_one_of_nonpos₀ p_gt_one_real.le (by omega)
      calc ‖logTerm y n‖ ≤ ((n : ℝ) + 1) * ‖y‖ ^ (n + 1) := h1
        _ = ((n : ℝ) + 1) * ‖y‖ ^ n * ‖y‖ := by rw [pow_succ']; ring
        _ ≤ ((p : ℝ) ^ (n + 1) * (p : ℝ) ^ (-3 * (n : ℤ))) * ‖y‖ := by gcongr
        _ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
  have huSeq_tendsto : Filter.Tendsto uSeq Filter.atTop (𝓝 u) := by
    simp only [uSeq, logPoly_eval_cp]
    exact (logOne_hasSum hy1).tendsto_sum_nat
  have hE_u_tendsto : Filter.Tendsto
      (fun N : ℕ => (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) u) Filter.atTop (𝓝 (padicExp u)) := by
    simp only [expPoly_eval_cp]
    have hsum := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℚ_[p]) u
      (mem_eball_expSeries_of_lt_expRadius hu_rad)
    have hsum' : HasSum (fun m : ℕ => ((m.factorial : ℂ_[p])⁻¹) * u ^ m) (padicExp u) := by
      refine hsum.congr_fun fun m => ?_
      rw [Algebra.smul_def]
      congr 1
      simp
    exact hsum'.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have hE_diff_tendsto : Filter.Tendsto
      (fun N : ℕ => (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) (uSeq N) -
        (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) u) Filter.atTop (𝓝 0) := by
    have h_bound : ∀ N : ℕ,
        ‖(expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) (uSeq N) -
          (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) u‖ ≤ (p : ℝ) ^ (3 : ℕ) * ‖uSeq N - u‖ := by
      intro N
      simp only [expPoly_eval_cp, ← Finset.sum_sub_distrib]
      refine norm_sum_le_const _ _ ((p : ℝ) ^ (3 : ℕ) * ‖uSeq N - u‖) (by positivity) fun m _ => ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp only [pow_zero, sub_self, norm_zero]
        positivity
      · rw [← mul_sub]
        have hfac : uSeq N ^ m - u ^ m =
            (uSeq N - u) * ∑ j ∈ Finset.range m, uSeq N ^ j * u ^ (m - 1 - j) := by
          rw [mul_comm, ← geom_sum₂_mul]
        have hsum_pow : ‖∑ j ∈ Finset.range m, uSeq N ^ j * u ^ (m - 1 - j)‖ ≤
            (p : ℝ) ^ (-3 * ((m - 1 : ℕ) : ℤ)) := by
          refine norm_sum_le_const _ _ _ (by positivity) fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖uSeq N‖ ^ j * ‖u‖ ^ (m - 1 - j)
              ≤ ((p : ℝ) ^ (-3 : ℤ)) ^ j * ((p : ℝ) ^ (-3 : ℤ)) ^ (m - 1 - j) := by
                gcongr
                · exact huSeq_norm N
            _ = (p : ℝ) ^ (-3 * ((j + (m - 1 - j) : ℕ) : ℤ)) := by
                rw [← pow_add, ← zpow_natCast, ← zpow_mul]
            _ = (p : ℝ) ^ (-3 * ((m - 1 : ℕ) : ℤ)) := by
                congr 2
                omega
        have hfac_norm : ‖((m.factorial : ℂ_[p])⁻¹)‖ ≤ (p : ℝ) ^ m :=
          norm_inv_factorial_le_p_pow_cp (p := p) m
        rw [norm_mul, hfac, norm_mul]
        have hpow_le : (p : ℝ) ^ m * (p : ℝ) ^ (-3 * ((m - 1 : ℕ) : ℤ)) ≤ (p : ℝ) ^ (3 : ℕ) := by
          rw [← zpow_natCast (p : ℝ) m, ← zpow_natCast (p : ℝ) 3, ← zpow_add₀ p_pos_real.ne']
          refine zpow_le_zpow_right₀ p_gt_one_real.le ?_
          omega
        calc ‖((m.factorial : ℂ_[p])⁻¹)‖ *
                (‖uSeq N - u‖ * ‖∑ j ∈ Finset.range m, uSeq N ^ j * u ^ (m - 1 - j)‖)
            ≤ (p : ℝ) ^ m * (‖uSeq N - u‖ * (p : ℝ) ^ (-3 * ((m - 1 : ℕ) : ℤ))) := by gcongr
          _ = ((p : ℝ) ^ m * (p : ℝ) ^ (-3 * ((m - 1 : ℕ) : ℤ))) * ‖uSeq N - u‖ := by ring
          _ ≤ (p : ℝ) ^ (3 : ℕ) * ‖uSeq N - u‖ := by gcongr
    have h_zero : Filter.Tendsto (fun N : ℕ => (p : ℝ) ^ (3 : ℕ) * ‖uSeq N - u‖)
        Filter.atTop (𝓝 0) := by
      have hsub : Filter.Tendsto (fun N : ℕ => uSeq N - u) Filter.atTop (𝓝 0) := by
        simpa using huSeq_tendsto.sub (tendsto_const_nhds (x := u))
      simpa using (tendsto_const_nhds.mul hsub.norm)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) h_bound h_zero)
  have hE_uSeq_tendsto : Filter.Tendsto
      (fun N : ℕ => (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) (uSeq N))
      Filter.atTop (𝓝 (padicExp u)) := by
    have h := hE_diff_tendsto.add hE_u_tendsto
    simpa using h
  have h_one_add_tendsto : Filter.Tendsto
      (fun N : ℕ => (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) (uSeq N) - (1 + y))
      Filter.atTop (𝓝 0) := by
    have h_bound : ∀ N : ℕ,
        ‖(expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) (uSeq N) - (1 + y)‖ ≤
          (p : ℝ) ^ (-(N + 1 : ℤ)) := by
      intro N
      let R := (expPoly N).comp (logPoly N) - (1 + Polynomial.X)
      have hev : (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) (uSeq N) - (1 + y) =
          R.eval₂ (algebraMap ℚ ℂ_[p]) y := by
        change (Polynomial.eval₂RingHom (algebraMap ℚ ℂ_[p]) (uSeq N)) (expPoly N) - (1 + y) =
          (Polynomial.eval₂RingHom (algebraMap ℚ ℂ_[p]) y) R
        simp only [R, uSeq, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp,
          map_add, map_one, Polynomial.eval₂_X]
      rw [hev, Polynomial.eval₂_eq_sum_range]
      refine norm_sum_le_const _ _ ((p : ℝ) ^ (-(N + 1 : ℤ))) (by positivity) fun k _ => ?_
      by_cases hk : k ≤ N
      · rw [expPoly_comp_logPoly_coeff_eq_zero N k hk]
        simp only [map_zero, zero_mul, norm_zero]
        positivity
      · have hL_bound : ∀ j : ℕ, ‖((logPoly N).coeff j : ℂ_[p])‖ ≤ (p : ℝ) ^ j := by
          intro j
          by_cases hj : j ∈ Finset.Icc (1 : ℕ) N
          · have hcoeff : (logPoly N).coeff j = (-1 : ℚ) ^ (j - 1) / (j : ℚ) := by
              simp only [logPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
              rw [Finset.sum_eq_single j]
              · simp
              · intro b _ hbj
                split_ifs with h
                · exact absurd h hbj.symm
                · rfl
              · intro h; exact absurd hj h
            rw [hcoeff]
            simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_pow, Rat.cast_neg,
              Rat.cast_one, Rat.cast_natCast, div_eq_mul_inv, norm_mul, norm_pow, norm_neg,
              norm_one, one_pow, one_mul]
            exact norm_inv_nat_le_p_pow_cp j (Finset.mem_Icc.mp hj).1
          · have hcoeff : (logPoly N).coeff j = 0 := by
              simp only [logPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
              refine Finset.sum_eq_zero fun b hb => ?_
              have hjb : b ≠ j := fun h => hj (h ▸ hb)
              split_ifs with h
              · exact absurd h hjb.symm
              · rfl
            rw [hcoeff]
            simp only [Rat.cast_zero, norm_zero]
            positivity
        have hLpow_bound : ∀ m j : ℕ, ‖(((logPoly N) ^ m).coeff j : ℂ_[p])‖ ≤ (p : ℝ) ^ j := by
          intro m
          induction m with
          | zero =>
            intro j
            rcases eq_or_ne j 0 with rfl | hj
            · simp
            · simp only [pow_zero, Polynomial.coeff_one, hj, ↓reduceIte, Rat.cast_zero, norm_zero]
              positivity
          | succ m ih =>
            rw [pow_succ]
            exact norm_poly_mul_p_pow_le ih hL_bound
        have hX_dvd_L : Polynomial.X ∣ logPoly N := by
          simp only [logPoly]
          refine Finset.dvd_sum fun n hn => ?_
          exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)) _
        have hR_bound : ‖(R.coeff k : ℂ_[p])‖ ≤ (p : ℝ) ^ (2 * k) := by
          have h1X_bound : ‖(((1 + Polynomial.X : Polynomial ℚ).coeff k) : ℂ_[p])‖ ≤
              (p : ℝ) ^ (2 * k) := by
            have hcoeff1X : ‖(((1 + Polynomial.X : Polynomial ℚ).coeff k) : ℂ_[p])‖ ≤ 1 := by
              rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
              rcases eq_or_ne k 0 with rfl | hk0
              · simp
              · rcases eq_or_ne k 1 with rfl | hk1
                · simp
                · simp only [hk0, hk1.symm, ↓reduceIte, add_zero, Rat.cast_zero, norm_zero,
                    zero_le_one]
            exact hcoeff1X.trans (one_le_pow₀ p_gt_one_real.le)
          have hneg1X : ‖-(((1 + Polynomial.X : Polynomial ℚ).coeff k) : ℂ_[p])‖ ≤
              (p : ℝ) ^ (2 * k) := by
            rw [norm_neg]
            exact h1X_bound
          have hR_eq : R = (∑ m ∈ Finset.range (N + 1),
              Polynomial.C ((m.factorial : ℚ)⁻¹) * (logPoly N) ^ m) - (1 + Polynomial.X) := by
            simp only [R, expPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp]
          rw [hR_eq, Polynomial.coeff_sub, Rat.cast_sub, sub_eq_add_neg]
          refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ hneg1X)
          rw [Polynomial.finsetSum_coeff, Rat.cast_sum]
          refine norm_sum_le_const _ _ ((p : ℝ) ^ (2 * k)) (by positivity) fun m _ => ?_
          rw [Polynomial.coeff_C_mul, Rat.cast_mul, norm_mul]
          by_cases hkm : k < m
          · have h0 : ((logPoly N) ^ m).coeff k = 0 := by
              obtain ⟨Q, hQ⟩ := pow_dvd_pow_of_dvd hX_dvd_L m
              rw [hQ, Polynomial.coeff_X_pow_mul']
              simp [hkm]
            rw [h0]
            simp only [Rat.cast_zero, norm_zero, mul_zero]
            positivity
          · have hmk : m ≤ k := by omega
            have hfac : ‖((m.factorial : ℂ_[p])⁻¹)‖ ≤ (p : ℝ) ^ m :=
              norm_inv_factorial_le_p_pow_cp (p := p) m
            simp only [Rat.cast_inv, Rat.cast_natCast]
            calc ‖((m.factorial : ℂ_[p])⁻¹)‖ * ‖(((logPoly N) ^ m).coeff k : ℂ_[p])‖
                ≤ (p : ℝ) ^ m * (p : ℝ) ^ k := by
                  gcongr
                  exact hLpow_bound m k
              _ ≤ (p : ℝ) ^ k * (p : ℝ) ^ k := by
                  gcongr
                  exact Nat.one_le_cast.mpr hp.out.pos
              _ = (p : ℝ) ^ (2 * k) := by rw [← pow_add, two_mul]
        rw [norm_mul, norm_pow]
        have hy_pow : ‖y‖ ^ k ≤ (p : ℝ) ^ (-3 * (k : ℤ)) := by
          calc ‖y‖ ^ k ≤ ((p : ℝ) ^ (-3 : ℤ)) ^ k := pow_le_pow_left₀ (norm_nonneg y) hy k
            _ = (p : ℝ) ^ (-3 * (k : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
        calc ‖(algebraMap ℚ ℂ_[p]) (R.coeff k)‖ * ‖y‖ ^ k
            ≤ (p : ℝ) ^ (2 * k) * (p : ℝ) ^ (-3 * (k : ℤ)) := by
              gcongr
              simpa using hR_bound
          _ = (p : ℝ) ^ (-(k : ℤ)) := by
              rw [← zpow_natCast (p : ℝ) (2 * k), ← zpow_add₀ p_pos_real.ne']
              congr 1; omega
          _ ≤ (p : ℝ) ^ (-(N + 1 : ℤ)) := by
              refine zpow_le_zpow_right₀ p_gt_one_real.le ?_
              omega
    have h_zero : Filter.Tendsto (fun N : ℕ => (p : ℝ) ^ (-(N + 1 : ℤ)))
        Filter.atTop (𝓝 0) := by
      have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ p_gt_one_real)
      have h2 : (fun N : ℕ => (p : ℝ) ^ (-(N + 1 : ℤ))) =
          (fun N : ℕ => ((p : ℝ)⁻¹) ^ N * (p : ℝ)⁻¹) := by
        ext N
        rw [zpow_neg, zpow_add₀ p_pos_real.ne', zpow_natCast, zpow_one, mul_inv, ← inv_pow]
      rw [h2]
      simpa using hgeom.mul_const (p : ℝ)⁻¹
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) h_bound h_zero)
  have h_one_add : Filter.Tendsto
      (fun N : ℕ => (expPoly N).eval₂ (algebraMap ℚ ℂ_[p]) (uSeq N))
      Filter.atTop (𝓝 (1 + y)) := by
    have h := h_one_add_tendsto.add (tendsto_const_nhds (x := 1 + y))
    simpa using h
  exact tendsto_nhds_unique hE_uSeq_tendsto h_one_add

private lemma exists_pow_norm_eq_p_zpow {β : ℂ_[p]} (hβ0 : β ≠ 0) (hβ_alg : IsAlgebraic ℚ β) :
    ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ ‖β‖ ^ b = ‖(p : ℂ_[p])‖ ^ a := by
  obtain ⟨P, hP0, hP_eval⟩ := hβ_alg
  have hsum : ∑ i ∈ P.support, (P.coeff i : ℂ_[p]) * β ^ i = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum] at hP_eval
    exact hP_eval
  have hS_ne : P.support.Nonempty := Polynomial.support_nonempty.mpr hP0
  obtain ⟨i0, hi0_mem, hi0_max⟩ :=
    Finset.exists_max_image P.support (fun i => ‖(P.coeff i : ℂ_[p]) * β ^ i‖) hS_ne
  have hi0_pos : 0 < ‖(P.coeff i0 : ℂ_[p]) * β ^ i0‖ := by
    rw [norm_mul, norm_pow]
    have hc : (P.coeff i0 : ℂ_[p]) ≠ 0 :=
      Rat.cast_ne_zero.mpr (Polynomial.mem_support_iff.mp hi0_mem)
    exact mul_pos (norm_pos_iff.mpr hc) (pow_pos (norm_pos_iff.mpr hβ0) _)
  have h_second : ∃ j0 ∈ P.support, j0 ≠ i0 ∧
      ‖(P.coeff j0 : ℂ_[p]) * β ^ j0‖ = ‖(P.coeff i0 : ℂ_[p]) * β ^ i0‖ := by
    by_contra hno
    push Not at hno
    have hlt : ∀ j ∈ P.support.erase i0,
        ‖(P.coeff j : ℂ_[p]) * β ^ j‖ < ‖(P.coeff i0 : ℂ_[p]) * β ^ i0‖ := by
      intro j hj
      rw [Finset.mem_erase] at hj
      exact lt_of_le_of_ne (hi0_max j hj.2) (hno j hj.2 hj.1)
    have hsum_erase : ‖∑ j ∈ P.support.erase i0, (P.coeff j : ℂ_[p]) * β ^ j‖ <
        ‖(P.coeff i0 : ℂ_[p]) * β ^ i0‖ := by
      rcases (P.support.erase i0).eq_empty_or_nonempty with hemp | hne
      · simpa [hemp] using hi0_pos
      · obtain ⟨k0, hk0_mem, hk0_max⟩ :=
          Finset.exists_max_image (P.support.erase i0)
            (fun j => ‖(P.coeff j : ℂ_[p]) * β ^ j‖) hne
        have hle := norm_sum_le_const (P.support.erase i0)
          (fun j => (P.coeff j : ℂ_[p]) * β ^ j)
          ‖(P.coeff k0 : ℂ_[p]) * β ^ k0‖ (norm_nonneg _) hk0_max
        exact hle.trans_lt (hlt k0 hk0_mem)
    have hsplit : ∑ i ∈ P.support, (P.coeff i : ℂ_[p]) * β ^ i =
        (P.coeff i0 : ℂ_[p]) * β ^ i0 +
          ∑ j ∈ P.support.erase i0, (P.coeff j : ℂ_[p]) * β ^ j :=
      (Finset.add_sum_erase _ _ hi0_mem).symm
    rw [hsplit] at hsum
    have hnorm_eq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsum_erase.ne'
    rw [hsum, norm_zero, max_eq_left hsum_erase.le] at hnorm_eq
    linarith
  obtain ⟨j0, hj0_mem, hj0_ne, hj0_eq⟩ := h_second
  have hpair : ∃ i j : ℕ, i ∈ P.support ∧ j ∈ P.support ∧ i < j ∧
      ‖(P.coeff i : ℂ_[p]) * β ^ i‖ = ‖(P.coeff j : ℂ_[p]) * β ^ j‖ := by
    rcases lt_or_gt_of_ne hj0_ne with h | h
    · exact ⟨j0, i0, hj0_mem, hi0_mem, h, hj0_eq⟩
    · exact ⟨i0, j0, hi0_mem, hj0_mem, h, hj0_eq.symm⟩
  obtain ⟨i1, j1, hi1_mem, hj1_mem, hij, heq_norm⟩ := hpair
  have hi_ne : P.coeff i1 ≠ 0 := Polynomial.mem_support_iff.mp hi1_mem
  have hj_ne : P.coeff j1 ≠ 0 := Polynomial.mem_support_iff.mp hj1_mem
  let q : ℚ := P.coeff i1 / P.coeff j1
  have hq0 : q ≠ 0 := div_ne_zero hi_ne hj_ne
  have hpow_eq : ‖β‖ ^ (j1 - i1) = ‖(q : ℂ_[p])‖ := by
    have h1 : ‖(P.coeff j1 : ℂ_[p])‖ * ‖β‖ ^ j1 = ‖(P.coeff i1 : ℂ_[p])‖ * ‖β‖ ^ i1 := by
      simpa [norm_mul, norm_pow] using heq_norm.symm
    have hj_cp : ‖(P.coeff j1 : ℂ_[p])‖ ≠ 0 := norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr hj_ne)
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    have hβi_ne : ‖β‖ ^ i1 ≠ 0 := pow_ne_zero _ hβ_pos.ne'
    have hq_norm : ‖(q : ℂ_[p])‖ = ‖(P.coeff i1 : ℂ_[p])‖ / ‖(P.coeff j1 : ℂ_[p])‖ := by
      simp [q, norm_div]
    rw [hq_norm, eq_div_iff hj_cp]
    calc ‖β‖ ^ (j1 - i1) * ‖(P.coeff j1 : ℂ_[p])‖
        = (‖(P.coeff j1 : ℂ_[p])‖ * (‖β‖ ^ (j1 - i1) * ‖β‖ ^ i1)) / ‖β‖ ^ i1 := by
          field_simp
      _ = (‖(P.coeff j1 : ℂ_[p])‖ * ‖β‖ ^ j1) / ‖β‖ ^ i1 := by
          rw [← pow_add, Nat.sub_add_cancel hij.le]
      _ = (‖(P.coeff i1 : ℂ_[p])‖ * ‖β‖ ^ i1) / ‖β‖ ^ i1 := by rw [h1]
      _ = ‖(P.coeff i1 : ℂ_[p])‖ := mul_div_cancel_right₀ _ hβi_ne
  have hq_cp : ‖(q : ℂ_[p])‖ = ‖(p : ℂ_[p])‖ ^ padicValRat p q := by
    rw [norm_rat_cp, Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq0),
      Padic.valuation_ratCast, norm_p_cp, inv_zpow, ← zpow_neg]
  exact ⟨padicValRat p q, j1 - i1, Nat.sub_pos_of_lt hij, hpow_eq.trans hq_cp⟩

private lemma exists_pow_sub_one_lt_one {u : ℂ_[p]} (hu_norm : ‖u‖ = 1) (hu_alg : IsAlgebraic ℚ u) :
    ∃ m : ℕ, 0 < m ∧ ‖u ^ m - 1‖ < 1 := by
  let O : Subring ℂ_[p] := {
    carrier := {x : ℂ_[p] | ‖x‖ ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    add_mem' := fun {a b} ha hb =>
      (PadicComplex.isNonarchimedean p a b).trans (max_le ha hb)
    neg_mem' := fun {a} ha => by simpa using ha
    mul_mem' := fun {a b} ha hb => by
      rw [Set.mem_ofPred_eq, norm_mul]
      have ha' : ‖a‖ ≤ 1 := ha
      have hb' : ‖b‖ ≤ 1 := hb
      calc ‖a‖ * ‖b‖ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
  }
  let M : Ideal O := {
    carrier := {x : O | ‖(x : ℂ_[p])‖ < 1}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb =>
      (PadicComplex.isNonarchimedean p (a : ℂ_[p]) (b : ℂ_[p])).trans_lt (max_lt ha hb)
    smul_mem' := fun r {x} hx => by
      change ‖(r : ℂ_[p]) * (x : ℂ_[p])‖ < 1
      rw [norm_mul]
      calc ‖(r : ℂ_[p])‖ * ‖(x : ℂ_[p])‖ ≤ 1 * ‖(x : ℂ_[p])‖ := by gcongr; exact r.2
        _ = ‖(x : ℂ_[p])‖ := one_mul _
        _ < 1 := hx
  }
  let R := O ⧸ M
  let π : O →+* R := Ideal.Quotient.mk M
  have hp_mem_M : (p : O) ∈ M := by
    change ‖(p : ℂ_[p])‖ < 1
    rw [norm_p_cp]
    exact inv_lt_one_of_one_lt₀ p_gt_one_real
  have hπ_p : π (p : O) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem_M
  let toZModAdd : ZMod p →+ R := ZMod.lift p ⟨(Int.castRingHom R).toAddMonoidHom, by
    change (((p : ℕ) : ℤ) : R) = 0
    rw [Int.cast_natCast]
    have hcoe : ((p : ℕ) : R) = π (p : O) := (map_natCast π p).symm
    rw [hcoe, hπ_p]⟩
  let toZMod : ZMod p →+* R := {
    toAddMonoidHom := toZModAdd
    map_one' := by
      have h1 : toZModAdd (1 : ZMod p) = 1 := by
        rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) from by simp]
        dsimp only [toZModAdd]
        rw [ZMod.lift_coe]
        simp
      exact h1
    map_mul' := fun a b => by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
      rw [← Int.cast_mul]
      change (ZMod.lift p ⟨(Int.castRingHom R).toAddMonoidHom, _⟩) ((a * b : ℤ) : ZMod p) =
        (ZMod.lift p ⟨(Int.castRingHom R).toAddMonoidHom, _⟩) (a : ZMod p) *
        (ZMod.lift p ⟨(Int.castRingHom R).toAddMonoidHom, _⟩) (b : ZMod p)
      rw [ZMod.lift_coe, ZMod.lift_coe, ZMod.lift_coe]
      simp
  }
  obtain ⟨P0, hP0_ne, hP0_eval⟩ := hu_alg
  let D : ℤ := ∏ i ∈ P0.support, (P0.coeff i).den
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Int.natCast_ne_zero.mpr (P0.coeff i).den_nz
  let P1 : Polynomial ℤ :=
    ∑ i ∈ P0.support, Polynomial.C ((P0.coeff i).num * (D / (P0.coeff i).den)) * Polynomial.X ^ i
  have hP1_map : P1.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * P0 := by
    ext i
    simp only [P1, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ P0.support
    · rw [Finset.sum_eq_single i]
      · simp only [Polynomial.coeff_X_pow, ↓reduceIte, mul_one, eq_intCast, Int.cast_mul]
        have hdvd : ((P0.coeff i).den : ℤ) ∣ D := Finset.dvd_prod_of_mem _ hi
        have hden0 : ((P0.coeff i).den : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (P0.coeff i).den_nz
        rw [Int.cast_div hdvd hden0, Int.cast_natCast]
        have := Rat.num_div_den (P0.coeff i)
        calc ((P0.coeff i).num : ℚ) * ((D : ℚ) / (P0.coeff i).den)
            = (D : ℚ) * ((P0.coeff i).num / (P0.coeff i).den) := by ring
          _ = (D : ℚ) * P0.coeff i := by rw [this]
      · intro b _ hbi
        rw [Polynomial.coeff_X_pow]
        split_ifs with h
        · exact absurd h hbi.symm
        · simp
      · intro h; exact absurd hi h
    · have h0 : P0.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hbi : b ≠ i := fun h => hi (h ▸ ‹_›)
      rw [Polynomial.coeff_X_pow]
      split_ifs with h
      · exact absurd h hbi.symm
      · simp
  have hP1_ne : P1 ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
    rw [Polynomial.map_zero, hP1_map, mul_eq_zero] at this
    rcases this with hD0 | hP0'
    · exact hD_ne (Int.cast_eq_zero.mp (Polynomial.C_eq_zero.mp hD0))
    · exact hP0_ne hP0'
  have hP1_eval : Polynomial.aeval u P1 = 0 := by
    have h : P1.eval₂ (Int.castRingHom ℂ_[p]) u =
        (P1.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ ℂ_[p]) u := by
      rw [Polynomial.eval₂_map]
      congr 1
      ext n; simp
    have hring : algebraMap ℤ ℂ_[p] = Int.castRingHom ℂ_[p] := RingHom.ext_int _ _
    rw [Polynomial.aeval_def, hring, h, hP1_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hP0' : P0.eval₂ (algebraMap ℚ ℂ_[p]) u = 0 := by simpa [Polynomial.aeval_def] using hP0_eval
    rw [hP0', mul_zero]
  let v : ℕ := Finset.inf' P1.support (Polynomial.support_nonempty.mpr hP1_ne)
    (fun i => multiplicity p (P1.coeff i).natAbs)
  have hv_dvd : ∀ i, (p : ℤ) ^ v ∣ P1.coeff i := by
    intro i
    by_cases hi : i ∈ P1.support
    · have hv_le : v ≤ multiplicity p (P1.coeff i).natAbs := Finset.inf'_le _ hi
      have hne0 : (P1.coeff i).natAbs ≠ 0 :=
        Int.natAbs_ne_zero.mpr (Polynomial.mem_support_iff.mp hi)
      have h1 : p ^ v ∣ (P1.coeff i).natAbs :=
        (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hne0).mpr hv_le
      exact Int.natCast_dvd.mpr h1
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact dvd_zero _
  let P2 : Polynomial ℤ :=
    ∑ i ∈ P1.support, Polynomial.C (P1.coeff i / (p : ℤ) ^ v) * Polynomial.X ^ i
  have hP2_mul : Polynomial.C ((p : ℤ) ^ v) * P2 = P1 := by
    ext i
    simp only [P2, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hi : i ∈ P1.support
    · rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_X_pow]
        simp only [↓reduceIte, mul_one]
        exact Int.mul_ediv_cancel' (hv_dvd i)
      · intro b _ hbi
        rw [Polynomial.coeff_X_pow]
        split_ifs with h
        · exact absurd h hbi.symm
        · simp
      · intro h; exact absurd hi h
    · rw [Polynomial.notMem_support_iff.mp hi]
      have : (∑ b ∈ P1.support, P1.coeff b / (p : ℤ) ^ v * (Polynomial.X ^ b).coeff i) =
          0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbi : b ≠ i := fun h => hi (h ▸ hb)
        rw [Polynomial.coeff_X_pow]
        split_ifs with h
        · exact absurd h hbi.symm
        · simp
      rw [this, mul_zero]
  have hP2_eval : Polynomial.aeval u P2 = 0 := by
    have h : (p : ℂ_[p]) ^ v * Polynomial.aeval u P2 = 0 := by
      have hm := congrArg (Polynomial.aeval u) hP2_mul
      rw [map_mul, Polynomial.aeval_C, hP1_eval] at hm
      simpa using hm
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero v p_cp_ne_zero)
  have hP2_not_dvd : ∃ i0 ∈ P1.support, ¬ (p : ℤ) ∣ P2.coeff i0 := by
    obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image P1.support
      (fun i => multiplicity p (P1.coeff i).natAbs) (Polynomial.support_nonempty.mpr hP1_ne)
    have hv_eq : v = multiplicity p (P1.coeff i0).natAbs :=
      le_antisymm (Finset.inf'_le _ hi0_mem) (Finset.le_inf' _ _ fun j hj => hi0_min j hj)
    refine ⟨i0, hi0_mem, fun hdvd => ?_⟩
    have hcoeff : P2.coeff i0 = P1.coeff i0 / (p : ℤ) ^ v := by
      simp only [P2, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro b _ hbi
        split_ifs with h
        · exact absurd h hbi.symm
        · rfl
      · intro h; exact absurd hi0_mem h
    have hpv1 : (p : ℤ) ^ (v + 1) ∣ P1.coeff i0 := by
      rw [pow_succ']
      obtain ⟨c, hc⟩ := hdvd
      rw [hcoeff] at hc
      have hmul := congrArg (fun z => (p : ℤ) ^ v * z) hc
      rw [Int.mul_ediv_cancel' (hv_dvd i0)] at hmul
      exact ⟨c, by rw [hmul]; ring⟩
    have hnat_dvd : p ^ (v + 1) ∣ (P1.coeff i0).natAbs := Int.natCast_dvd.mp hpv1
    have hne0 : (P1.coeff i0).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Polynomial.mem_support_iff.mp hi0_mem)
    have hle : v + 1 ≤ multiplicity p (P1.coeff i0).natAbs :=
      (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hne0).mp hnat_dvd
    omega
  let Pbar : Polynomial (ZMod p) := P2.map (Int.castRingHom (ZMod p))
  have hPbar_ne : Pbar ≠ 0 := by
    obtain ⟨i0, _, hndvd⟩ := hP2_not_dvd
    intro h0
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff i0) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (P2.coeff i0) p).mp hc)
  let uO : O := ⟨u, hu_norm.le⟩
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  let uInvO : O := ⟨u⁻¹, by change ‖u⁻¹‖ ≤ 1; rw [norm_inv, hu_norm, inv_one]⟩
  have hu_inv : π uO * π uInvO = 1 := by
    have hmul_u : uO * uInvO = 1 := Subtype.ext (mul_inv_cancel₀ hu_ne)
    rw [← map_mul, hmul_u, map_one]
  have hπu_eval : Pbar.eval₂ toZMod (π uO) = 0 := by
    have hO_eval : P2.eval₂ (Int.castRingHom O) uO = 0 := by
      ext
      have h1 : ((P2.eval₂ (Int.castRingHom O) uO : O) : ℂ_[p]) =
          P2.eval₂ (Int.castRingHom ℂ_[p]) u := by
        change O.subtype (P2.eval₂ (Int.castRingHom O) uO) = _
        rw [Polynomial.hom_eval₂, RingHom.ext_int (O.subtype.comp (Int.castRingHom O))
          (Int.castRingHom ℂ_[p])]
        rfl
      rw [h1]
      have hring : algebraMap ℤ ℂ_[p] = Int.castRingHom ℂ_[p] := RingHom.ext_int _ _
      rw [Polynomial.aeval_def, hring] at hP2_eval
      exact hP2_eval
    have hR_eval := congrArg π hO_eval
    rw [map_zero, Polynomial.hom_eval₂] at hR_eval
    have hcomp : π.comp (Int.castRingHom O) = toZMod.comp (Int.castRingHom (ZMod p)) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval₂_map] at hR_eval
    exact hR_eval
  let f : ℕ → {q : Polynomial (ZMod p) // q.natDegree ≤ Pbar.natDegree} := fun n =>
    ⟨(Polynomial.X ^ n) % Pbar, by
      rcases eq_or_ne ((Polynomial.X ^ n : Polynomial (ZMod p)) % Pbar) 0 with h0 | hne
      · simp [h0]
      · have hdeg := Polynomial.degree_mod_lt (Polynomial.X ^ n : Polynomial (ZMod p)) hPbar_ne
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hPbar_ne] at hdeg
        exact (Nat.cast_lt (α := WithBot ℕ).mp hdeg).le⟩
  have hfin : Finite {q : Polynomial (ZMod p) // q.natDegree ≤ Pbar.natDegree} := by
    let g : {q : Polynomial (ZMod p) // q.natDegree ≤ Pbar.natDegree} →
        (Fin (Pbar.natDegree + 1) → ZMod p) := fun q i => q.1.coeff i.1
    refine Finite.of_injective g fun a b hab => ?_
    ext1
    ext k
    by_cases hk : k ≤ Pbar.natDegree
    · exact congrFun hab ⟨k, Nat.lt_succ_of_le hk⟩
    · have ha : a.1.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hb : b.1.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [ha, hb]
  obtain ⟨n1, n2, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hpair_n : ∃ a b : ℕ, a < b ∧
      (Polynomial.X ^ b : Polynomial (ZMod p)) % Pbar =
        (Polynomial.X ^ a : Polynomial (ZMod p)) % Pbar := by
    have heq : (Polynomial.X ^ n1 : Polynomial (ZMod p)) % Pbar =
        (Polynomial.X ^ n2 : Polynomial (ZMod p)) % Pbar :=
      congrArg Subtype.val hfeq
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨n1, n2, h, heq.symm⟩
    · exact ⟨n2, n1, h, heq⟩
  obtain ⟨m1, m2, hm12, hmod_eq⟩ := hpair_n
  have hdvd : Pbar ∣ Polynomial.X ^ m2 - Polynomial.X ^ m1 := by
    have hdiv1 := EuclideanDomain.div_add_mod (Polynomial.X ^ m1 : Polynomial (ZMod p)) Pbar
    have hdiv2 := EuclideanDomain.div_add_mod (Polynomial.X ^ m2 : Polynomial (ZMod p)) Pbar
    refine ⟨Polynomial.X ^ m2 / Pbar - Polynomial.X ^ m1 / Pbar, ?_⟩
    calc
      (Polynomial.X ^ m2 : Polynomial (ZMod p)) - Polynomial.X ^ m1
        = (Pbar * (Polynomial.X ^ m2 / Pbar) + Polynomial.X ^ m2 % Pbar) -
            (Pbar * (Polynomial.X ^ m1 / Pbar) + Polynomial.X ^ m1 % Pbar) := by
              conv_lhs => rw [← hdiv2, ← hdiv1]
      _ = Pbar * (Polynomial.X ^ m2 / Pbar - Polynomial.X ^ m1 / Pbar) := by
              rw [hmod_eq]; ring
  have hfactor : Polynomial.X ^ m2 - Polynomial.X ^ m1 =
      Polynomial.X ^ m1 * (Polynomial.X ^ (m2 - m1) - (1 : Polynomial (ZMod p))) := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hm12.le]
  rw [hfactor] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have heval_prod :
      (π uO) ^ m1 * ((π uO) ^ (m2 - m1) - 1) = 0 := by
    have h1 := congrArg (fun g : Polynomial (ZMod p) => g.eval₂ toZMod (π uO)) hQ
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_one, hπu_eval, zero_mul] at h1
    exact h1
  have hpow_sub : (π uO) ^ (m2 - m1) - 1 = 0 := by
    have hmul := congrArg (fun z : R => (π uInvO) ^ m1 * z) heval_prod
    rw [mul_zero, ← mul_assoc, ← mul_pow, mul_comm (π uInvO) (π uO), hu_inv, one_pow,
      one_mul] at hmul
    exact hmul
  have hu_mem : ⟨u ^ (m2 - m1) - 1, O.sub_mem (O.pow_mem hu_norm.le _) O.one_mem⟩ ∈ M := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (uO ^ (m2 - m1) - 1) = 0
    simpa [map_sub, map_pow, map_one] using hpow_sub
  exact ⟨m2 - m1, Nat.sub_pos_of_lt hm12, hu_mem⟩

private lemma norm_pow_p_pow_sub_one_le {w : ℂ_[p]} (hw : ‖w - 1‖ < 1) :
    ∀ k : ℕ, ‖w ^ (p ^ k) - 1‖ ≤ (max ‖w - 1‖ (p : ℝ)⁻¹) ^ k * ‖w - 1‖ := by
  set c : ℝ := max ‖w - 1‖ (p : ℝ)⁻¹
  have hc0 : 0 ≤ c := le_max_of_le_left (norm_nonneg _)
  have hc1 : c < 1 := max_lt hw (inv_lt_one_of_one_lt₀ p_gt_one_real)
  have hstep : ∀ z : ℂ_[p], ‖z - 1‖ ≤ c → ‖z ^ p - 1‖ ≤ c * ‖z - 1‖ := by
    intro z hz
    have hzp : z ^ p - 1 =
        (z - 1) ^ p + ∑ i ∈ Finset.Ioo 0 p, (Nat.choose p i : ℂ_[p]) * (z - 1) ^ i := by
      have hadd := add_pow (z - 1) (1 : ℂ_[p]) p
      rw [sub_add_cancel, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hadd
      simp only [one_pow, mul_one] at hadd
      have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
      rw [← Finset.add_sum_erase _ _ h0] at hadd
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at hadd
      have herase : (Finset.range p).erase 0 = Finset.Ioo 0 p := by
        ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
      rw [herase] at hadd
      have hsum_eq : ∑ x ∈ Finset.Ioo 0 p, (z - 1) ^ x * ↑(p.choose x) =
          ∑ i ∈ Finset.Ioo 0 p, ↑(p.choose i) * (z - 1) ^ i := by
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hsum_eq] at hadd
      linear_combination hadd
    rw [hzp]
    refine (PadicComplex.isNonarchimedean p _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]
      have hp2 : 2 ≤ p := hp.out.two_le
      have hpow_le : ‖z - 1‖ ^ p ≤ ‖z - 1‖ ^ 2 :=
        pow_le_pow_of_le_one (norm_nonneg _) (hz.trans hc1.le) hp2
      calc ‖z - 1‖ ^ p ≤ ‖z - 1‖ ^ 2 := hpow_le
        _ = ‖z - 1‖ * ‖z - 1‖ := sq _
        _ ≤ c * ‖z - 1‖ := by gcongr
    · refine norm_sum_le_const _ _ (c * ‖z - 1‖) (mul_nonneg hc0 (norm_nonneg _)) fun i hi => ?_
      rw [Finset.mem_Ioo] at hi
      rw [norm_mul, norm_pow]
      have hdvd : p ∣ Nat.choose p i := hp.out.dvd_choose_self hi.1.ne' hi.2
      obtain ⟨q, hq⟩ := hdvd
      have hchoose : ‖(Nat.choose p i : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        rw [hq, Nat.cast_mul, norm_mul, norm_p_cp]
        calc (p : ℝ)⁻¹ * ‖(q : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 := by
              gcongr; exact norm_nat_le_one_cp q
          _ = (p : ℝ)⁻¹ := mul_one _
      have hpow_le : ‖z - 1‖ ^ i ≤ ‖z - 1‖ := by
        have := pow_le_pow_of_le_one (norm_nonneg (z - 1)) (hz.trans hc1.le) hi.1
        simpa using this
      calc ‖(Nat.choose p i : ℂ_[p])‖ * ‖z - 1‖ ^ i
          ≤ (p : ℝ)⁻¹ * ‖z - 1‖ := mul_le_mul hchoose hpow_le (pow_nonneg (norm_nonneg _) _)
              (by positivity)
        _ ≤ c * ‖z - 1‖ := by gcongr; exact le_max_right _ _
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_succ', mul_assoc]
    have hle : ‖w ^ p ^ k - 1‖ ≤ c := by
      refine ih.trans ?_
      calc c ^ k * ‖w - 1‖ ≤ 1 * ‖w - 1‖ := by
            gcongr; exact pow_le_one₀ hc0 hc1.le
        _ = ‖w - 1‖ := one_mul _
        _ ≤ c := le_max_left _ _
    exact (hstep (w ^ p ^ k) hle).trans (mul_le_mul_of_nonneg_left ih hc0)

private lemma exists_p_pow_mul_log_good {s : ℕ} (β : Fin s → ℂ_[p])
    (hβ_ne : ∀ j, β j ≠ 0) (hβ_alg : ∀ j, IsAlgebraic ℚ (β j)) :
    ∃ k : ℕ, ∀ j : Fin s,
      ‖(p : ℂ_[p]) ^ k * padicLog (β j)‖ < expRadius p ∧
      IsAlgebraic ℚ (padicExp ((p : ℂ_[p]) ^ k * padicLog (β j))) := by
  have hsingle : ∀ j : Fin s, ∃ (N : ℕ) (w : ℂ_[p]) (K : ℕ),
      0 < N ∧ w ≠ 0 ∧ IsAlgebraic ℚ w ∧ ‖w - 1‖ < 1 ∧
      padicLog w = (N : ℂ_[p]) * padicLog (β j) ∧
      ∀ k : ℕ, K ≤ k →
        ‖(p : ℂ_[p]) ^ k * padicLog (β j)‖ < expRadius p ∧
        ‖w ^ (p ^ k) - 1‖ ≤ (p : ℝ) ^ (-3 : ℤ) := by
    intro j
    obtain ⟨a, b, hb_pos, hnorm_eq⟩ := exists_pow_norm_eq_p_zpow (hβ_ne j) (hβ_alg j)
    let u : ℂ_[p] := β j ^ b * (p : ℂ_[p]) ^ (-a)
    have hu_ne : u ≠ 0 := mul_ne_zero (pow_ne_zero _ (hβ_ne j)) (zpow_ne_zero _ p_cp_ne_zero)
    have hu_norm : ‖u‖ = 1 := by
      rw [show u = β j ^ b * (p : ℂ_[p]) ^ (-a) from rfl, norm_mul, norm_pow, norm_zpow,
        hnorm_eq, zpow_neg]
      exact mul_inv_cancel₀ (zpow_ne_zero _ (norm_ne_zero_iff.mpr p_cp_ne_zero))
    have hu_alg : IsAlgebraic ℚ u := by
      have hpz : IsAlgebraic ℚ ((p : ℂ_[p]) ^ (-a)) := by
        have : (p : ℂ_[p]) ^ (-a) = algebraMap ℚ ℂ_[p] ((p : ℚ) ^ (-a)) := by
          simp [map_zpow₀]
        rw [this]
        exact isAlgebraic_algebraMap _
      exact ((hβ_alg j).pow b).mul hpz
    obtain ⟨m, hm_pos, hm_norm⟩ := exists_pow_sub_one_lt_one hu_norm hu_alg
    let w : ℂ_[p] := u ^ m
    have hw_ne : w ≠ 0 := pow_ne_zero m hu_ne
    have hw_alg : IsAlgebraic ℚ w := hu_alg.pow m
    have hw_log : padicLog w = ((b * m : ℕ) : ℂ_[p]) * padicLog (β j) := by
      have hu_log : padicLog u = (b : ℂ_[p]) * padicLog (β j) := by
        rw [show u = β j ^ b * (p : ℂ_[p]) ^ (-a) from rfl,
          (isLog_padicLog (p := p)).mul (pow_ne_zero _ (hβ_ne j)) (zpow_ne_zero _ p_cp_ne_zero),
          padicLog_pow (hβ_ne j) b, padicLog_zpow p_cp_ne_zero (-a),
          (isLog_padicLog (p := p)).at_p, mul_zero, add_zero]
      rw [show w = u ^ m from rfl, padicLog_pow hu_ne m, hu_log]
      push_cast; ring
    let c : ℝ := max ‖w - 1‖ (p : ℝ)⁻¹
    have hc0 : 0 ≤ c := le_max_of_le_left (norm_nonneg _)
    have hc1 : c < 1 := max_lt hm_norm (inv_lt_one_of_one_lt₀ p_gt_one_real)
    have hN_pos : 0 < b * m := Nat.mul_pos hb_pos hm_pos
    have hN_cp_pos : 0 < ‖((b * m : ℕ) : ℂ_[p])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hN_pos.ne')
    let δ : ℝ := min ((p : ℝ) ^ (-3 : ℤ)) (‖((b * m : ℕ) : ℂ_[p])‖ * expRadius p / 2)
    have hδ_pos : 0 < δ :=
      lt_min (zpow_pos p_pos_real (-3)) (div_pos (mul_pos hN_cp_pos expRadius_pos) two_pos)
    have htend : Filter.Tendsto (fun k : ℕ => c ^ k * ‖w - 1‖) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖w - 1‖
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop'.mp htend) _ (Metric.ball_mem_nhds 0 hδ_pos)
    refine ⟨b * m, w, K, hN_pos, hw_ne, hw_alg, hm_norm, hw_log, fun k hk => ?_⟩
    have hK_lt : c ^ k * ‖w - 1‖ < δ := by
      have := hK k hk
      simpa [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hc0 k) (norm_nonneg _))] using this
    have hwk_bound : ‖w ^ (p ^ k) - 1‖ ≤ c ^ k * ‖w - 1‖ :=
      norm_pow_p_pow_sub_one_le hm_norm k
    have hwk_p3 : ‖w ^ (p ^ k) - 1‖ ≤ (p : ℝ) ^ (-3 : ℤ) :=
      hwk_bound.trans (hK_lt.trans_le (min_le_left _ _)).le
    have hwk_rad : ‖w ^ (p ^ k) - 1‖ < ‖((b * m : ℕ) : ℂ_[p])‖ * expRadius p := by
      refine hwk_bound.trans_lt (hK_lt.trans_le ((min_le_right _ _).trans ?_))
      have : 0 < ‖((b * m : ℕ) : ℂ_[p])‖ * expRadius p := mul_pos hN_cp_pos expRadius_pos
      linarith
    have hlog_wk : padicLog (w ^ (p ^ k)) =
        ((b * m : ℕ) : ℂ_[p]) * ((p : ℂ_[p]) ^ k * padicLog (β j)) := by
      rw [padicLog_pow hw_ne (p ^ k), hw_log]
      push_cast; ring
    have hlog_wk_norm : ‖padicLog (w ^ (p ^ k))‖ ≤ ‖w ^ (p ^ k) - 1‖ := by
      have heq : w ^ (p ^ k) = 1 + (w ^ (p ^ k) - 1) := by ring
      have hlt1 : ‖w ^ (p ^ k) - 1‖ < 1 :=
        hwk_p3.trans_lt (p_pow_neg_three_lt_expRadius.trans expRadius_le_one)
      calc ‖padicLog (w ^ (p ^ k))‖
          = ‖padicLog (1 + (w ^ (p ^ k) - 1))‖ := by rw [← heq]
        _ = ‖logOne (w ^ (p ^ k) - 1)‖ := by rw [padicLog_eq_logOne hlt1]
        _ ≤ ‖w ^ (p ^ k) - 1‖ := norm_logOne_le_of_le_p_neg_three hwk_p3
    have hz_norm : ‖(p : ℂ_[p]) ^ k * padicLog (β j)‖ < expRadius p := by
      rw [hlog_wk, norm_mul] at hlog_wk_norm
      have hmul_lt : ‖((b * m : ℕ) : ℂ_[p])‖ * ‖(p : ℂ_[p]) ^ k * padicLog (β j)‖ <
          ‖((b * m : ℕ) : ℂ_[p])‖ * expRadius p := hlog_wk_norm.trans_lt hwk_rad
      exact lt_of_mul_lt_mul_left hmul_lt (norm_nonneg _)
    exact ⟨hz_norm, hwk_p3⟩
  choose N w K hN_pos hw_ne hw_alg hm_norm hw_log hK using hsingle
  let k : ℕ := Finset.univ.sup K
  refine ⟨k, fun j => ?_⟩
  have hkj : K j ≤ k := Finset.le_sup (Finset.mem_univ j)
  obtain ⟨hz_rad, hwk_p3⟩ := hK j k hkj
  refine ⟨hz_rad, ?_⟩
  have hpow_exp : (padicExp ((p : ℂ_[p]) ^ k * padicLog (β j))) ^ N j = (w j) ^ (p ^ k) := by
    rw [← padicExp_nat_mul hz_rad (N j)]
    have harg : (N j : ℂ_[p]) * ((p : ℂ_[p]) ^ k * padicLog (β j)) =
        padicLog ((w j) ^ (p ^ k)) := by
      rw [padicLog_pow (hw_ne j) (p ^ k), hw_log j]
      push_cast; ring
    rw [harg]
    have heq : (w j) ^ (p ^ k) = 1 + ((w j) ^ (p ^ k) - 1) := by ring
    have hlt1 : ‖(w j) ^ (p ^ k) - 1‖ < 1 :=
      hwk_p3.trans_lt (p_pow_neg_three_lt_expRadius.trans expRadius_le_one)
    calc padicExp (padicLog ((w j) ^ (p ^ k)))
        = padicExp (padicLog (1 + ((w j) ^ (p ^ k) - 1))) := by rw [← heq]
      _ = padicExp (logOne ((w j) ^ (p ^ k) - 1)) := by rw [padicLog_eq_logOne hlt1]
      _ = 1 + ((w j) ^ (p ^ k) - 1) := exp_logOne_eq_one_add hwk_p3
      _ = (w j) ^ (p ^ k) := heq.symm
  have halg_pow : IsAlgebraic ℚ ((padicExp ((p : ℂ_[p]) ^ k * padicLog (β j))) ^ N j) := by
    rw [hpow_exp]
    exact (hw_alg j).pow (p ^ k)
  exact halg_pow.of_pow (hN_pos j)

end PadicExpLogAlgebraicity

section TranscendenceHelpers

open IntermediateField

private lemma trdeg_le_of_le_cp {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ ℂ_[p]}
    (hKL : K ≤ L) : Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L :=
  trdeg_le_of_injective (IntermediateField.inclusion hKL)
    (IntermediateField.inclusion_injective hKL)

private lemma trdeg_adjoin_eq_of_isAlgebraic_cp {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ ℂ_[p]) (T : Set ℂ_[p]) (hT : ∀ w ∈ T, IsAlgebraic K w) :
    Algebra.trdeg ℚ ((IntermediateField.adjoin K T).restrictScalars ℚ) = Algebra.trdeg ℚ K := by
  let M : IntermediateField ℚ ℂ_[p] := (IntermediateField.adjoin K T).restrictScalars ℚ
  have hKM : K ≤ M := fun x hx =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin K T) ⟨x, hx⟩
  let _ : Algebra K M := (IntermediateField.inclusion hKM).toAlgebra
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul ℚ K :=
    (faithfulSMul_iff_algebraMap_injective ℚ K).mpr (algebraMap ℚ K).injective
  have : FaithfulSMul K M :=
    (faithfulSMul_iff_algebraMap_injective K M).mpr (algebraMap K M).injective
  have halg : Algebra.IsAlgebraic K (IntermediateField.adjoin K T) :=
    IntermediateField.isAlgebraic_adjoin fun w hw => (hT w hw).isIntegral
  have halgM : Algebra.IsAlgebraic K M :=
    ⟨fun x => halg.isAlgebraic (⟨x.1, x.2⟩ : IntermediateField.adjoin K T)⟩
  have hsum := trdeg_add_eq ℚ ↥K (A := ↥M)
  rw [trdeg_eq_zero (R := K) (A := M), add_zero] at hsum
  exact hsum.symm

private lemma algebraicIndependent_cpAlg_of_padicSchanuel {p : ℕ} [Fact p.Prime]
    (hPS : trdeg_ge_rationalRank) {n : ℕ}
    (z : Fin n → ℂ_[p]) (hz_rad : ∀ i, ‖z i‖ < expRadius p) (hz_lin : LinearIndependent ℚ z)
    (y : Fin n → ℂ_[p])
    (halg : ∀ w ∈ Set.range z ∪ Set.range (padicExp ∘ z),
      IsAlgebraic (IntermediateField.adjoin (cpAlg p) (Set.range y)) w) :
    AlgebraicIndependent (cpAlg p) y := by
  let K : IntermediateField (cpAlg p) ℂ_[p] := IntermediateField.adjoin (cpAlg p) (Set.range y)
  let K' : IntermediateField ℚ ℂ_[p] := K.restrictScalars ℚ
  let T : Set ℂ_[p] := Set.range z ∪ Set.range (padicExp ∘ z)
  let Kz : IntermediateField ℚ ℂ_[p] := IntermediateField.adjoin ℚ T
  let M : IntermediateField ℚ ℂ_[p] := (IntermediateField.adjoin K' T).restrictScalars ℚ
  have hKzM : Kz ≤ M := IntermediateField.adjoin_le_iff.mpr fun _ hw =>
    IntermediateField.subset_adjoin K' T hw
  have hrank : rationalRank z = n := by
    rw [rationalRank, finrank_span_eq_card hz_lin, Fintype.card_fin]
  have halgK' : ∀ w ∈ T, IsAlgebraic K' w := fun w hw => halg w hw
  have hcard : (n : Cardinal) ≤ Algebra.trdeg ℚ K' := by
    calc (n : Cardinal) = (rationalRank z : Cardinal) := by rw [hrank]
      _ ≤ Algebra.trdeg ℚ Kz := hPS p n z hz_rad
      _ ≤ Algebra.trdeg ℚ M := trdeg_le_of_le_cp hKzM
      _ = Algebra.trdeg ℚ K' := trdeg_adjoin_eq_of_isAlgebraic_cp K' T halgK'
  have hcard_qbar : (n : Cardinal) ≤ Algebra.trdeg (cpAlg p) K := by
    have : IsScalarTower ℚ (cpAlg p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FaithfulSMul ℚ (cpAlg p) :=
      (faithfulSMul_iff_algebraMap_injective ℚ (cpAlg p)).mpr (algebraMap ℚ (cpAlg p)).injective
    have : FaithfulSMul (cpAlg p) K :=
      (faithfulSMul_iff_algebraMap_injective (cpAlg p) K).mpr (algebraMap (cpAlg p) K).injective
    have halg_qbar : Algebra.IsAlgebraic ℚ (cpAlg p) := algebraicClosure.isAlgebraic ℚ ℂ_[p]
    have hsum := trdeg_add_eq ℚ ↥(cpAlg p) (A := ↥K)
    rw [trdeg_eq_zero (R := ℚ) (A := ↥(cpAlg p)), zero_add] at hsum
    exact hcard.trans_eq hsum.symm
  let y' : Fin n → K := fun i =>
    ⟨y i, IntermediateField.subset_adjoin (cpAlg p) (Set.range y) ⟨i, rfl⟩⟩
  let A0 : Subalgebra (cpAlg p) K := Algebra.adjoin (cpAlg p) (Set.range y')
  have hmap : A0.map K.val = Algebra.adjoin (cpAlg p) (Set.range y) := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext x
    simp [y']
  have halgK : Algebra.IsAlgebraic A0 K := by
    refine ⟨fun x => ?_⟩
    have hxmem : (x : ℂ_[p]) ∈ IntermediateField.adjoin (cpAlg p) (Set.range y) := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hxmem
    obtain ⟨r, hr, s, hs, hxeq⟩ := hxmem
    by_cases hs0 : s = 0
    · have hx0 : x = 0 := Subtype.ext (by simp [hxeq, hs0])
      rw [hx0]
      exact isAlgebraic_zero
    · rw [← hmap, Subalgebra.mem_map] at hr hs
      obtain ⟨r', hr', rfl⟩ := hr
      obtain ⟨s', hs', hseq⟩ := hs
      have hs'0 : (⟨s', hs'⟩ : A0) ≠ 0 := by
        intro h0
        apply hs0
        have := congrArg (fun a : A0 => (a.1 : ℂ_[p])) h0
        simpa [show (s' : ℂ_[p]) = s from hseq] using this
      have hmul : (⟨s', hs'⟩ : A0) • x = r' := by
        apply Subtype.ext
        change (s' : ℂ_[p]) * (x : ℂ_[p]) = (r' : ℂ_[p])
        have hs1 : (s' : ℂ_[p]) = s := hseq
        have hr1 : (r' : ℂ_[p]) = K.val r' := rfl
        rw [hs1, hxeq, mul_div_cancel₀ _ hs0, hr1]
      refine ⟨Polynomial.C ⟨s', hs'⟩ * Polynomial.X - Polynomial.C ⟨r', hr'⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun q : Polynomial A0 => q.coeff 1) h0
        simp [hs'0] at this
      · simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C,
          Polynomial.aeval_X]
        change (⟨s', hs'⟩ : A0) • x - r' = 0
        rw [hmul, sub_self]
  have : FaithfulSMul (cpAlg p) K :=
    (faithfulSMul_iff_algebraMap_injective (cpAlg p) K).mpr (algebraMap (cpAlg p) K).injective
  have htb : IsTranscendenceBasis (cpAlg p) y' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (cpAlg p) y'
      (by simpa using hcard_qbar)
  exact htb.1.map' (f := K.val) K.val.injective

private lemma linearIndependent_append_p_pow_log {p : ℕ} [hp : Fact p.Prime]
    (hPL : algebraicIndependent_logarithms)
    {r s : ℕ} (α : Fin r → ℂ_[p]) (hα_alg : ∀ i, IsAlgebraic ℚ (α i))
    (hα_lin : LinearIndependent ℚ α)
    (β : Fin s → ℂ_[p]) (hβ_ne : ∀ j, β j ≠ 0) (hβ_alg : ∀ j, IsAlgebraic ℚ (β j))
    (hβ_lin : LinearIndependent ℚ (padicLog ∘ β)) (k : ℕ) :
    LinearIndependent ℚ (Fin.append α (fun j => (p : ℂ_[p]) ^ k * padicLog (β j))) := by
  have h_log_ind : AlgebraicIndependent (cpAlg p) (padicLog ∘ β) :=
    hPL p (Fin s) β hβ_ne hβ_alg hβ_lin
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_add] at hc
  simp only [Fin.append_left, Fin.append_right, Rat.smul_def] at hc
  let c1 : Fin r → ℚ := fun i => c (Fin.castAdd s i)
  let c2 : Fin s → ℚ := fun j => c (Fin.natAdd r j)
  let d : Fin s → ℚ := fun j => (p : ℚ) ^ k * c2 j
  let A : ℂ_[p] := -∑ i : Fin r, (c1 i : ℂ_[p]) * α i
  have hA_alg : IsAlgebraic ℚ A := by
    have hmem : ∑ i : Fin r, (c1 i : ℂ_[p]) * α i ∈ cpAlg p := by
      refine Subalgebra.sum_mem _ fun i _ => ?_
      have hαi : α i ∈ cpAlg p := mem_algebraicClosure_iff.mpr (hα_alg i)
      exact (cpAlg p).mul_mem ((cpAlg p).algebraMap_mem (c1 i)) hαi
    exact mem_algebraicClosure_iff.mp ((cpAlg p).neg_mem hmem)
  have hA_eq : ∑ j : Fin s, (d j : ℂ_[p]) * padicLog (β j) = A := by
    have hsum : ∑ j : Fin s, (d j : ℂ_[p]) * padicLog (β j) =
        ∑ j : Fin s, (c2 j : ℂ_[p]) * ((p : ℂ_[p]) ^ k * padicLog (β j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [d]
      push_cast; ring
    rw [hsum]
    exact eq_neg_of_add_eq_zero_right hc
  have hd0 : ∀ j : Fin s, d j = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨j0, hj0⟩ := hne
    let A_alg : cpAlg p := ⟨A, mem_algebraicClosure_iff.mpr hA_alg⟩
    let P : MvPolynomial (Fin s) (cpAlg p) :=
      (∑ j : Fin s, MvPolynomial.C (algebraMap ℚ (cpAlg p) (d j)) * MvPolynomial.X j) -
        MvPolynomial.C A_alg
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun q : MvPolynomial (Fin s) (cpAlg p) =>
        q.coeff (Finsupp.single j0 1)) h0
      rw [AddMonoidAlgebra.coeff_zero] at hcoeff
      have hsingle_ne0 : (Finsupp.single j0 1 : Fin s →₀ ℕ) ≠ 0 := by
        intro h
        have := congrArg (fun f : Fin s →₀ ℕ => f j0) h
        simp at this
      have hC0 : (MvPolynomial.C A_alg).coeff (Finsupp.single j0 1) = 0 := by
        rw [MvPolynomial.coeff_C, ite_eq_right]
        intro h
        exact hsingle_ne0 h.symm
      have hsum_coeff : (∑ j : Fin s,
          (MvPolynomial.C (algebraMap ℚ (cpAlg p) (d j)) * MvPolynomial.X j).coeff
            (Finsupp.single j0 1)) = algebraMap ℚ (cpAlg p) (d j0) := by
        rw [Finset.sum_eq_single j0]
        · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        · intro b _ hbj
          have hne_single : Finsupp.single b 1 ≠ Finsupp.single j0 1 := by
            intro h
            have := congrArg (fun f : Fin s →₀ ℕ => f b) h
            simp [hbj] at this
          simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne_single]
        · simp
      have hsub_coeff : P.coeff (Finsupp.single j0 1) =
          (∑ j : Fin s,
            (MvPolynomial.C (algebraMap ℚ (cpAlg p) (d j)) * MvPolynomial.X j).coeff
              (Finsupp.single j0 1)) -
          (MvPolynomial.C A_alg).coeff (Finsupp.single j0 1) := by
        simp only [P, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
      rw [hsub_coeff, hC0, sub_zero, hsum_coeff] at hcoeff
      exact hj0 ((algebraMap ℚ (cpAlg p)).injective (by simpa using hcoeff))
    have hP_eval : MvPolynomial.aeval (padicLog ∘ β) P = 0 := by
      simp only [P, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Function.comp_apply]
      have h1 : ∀ j : Fin s, algebraMap (cpAlg p) ℂ_[p] (algebraMap ℚ (cpAlg p) (d j)) =
          (d j : ℂ_[p]) := fun j => rfl
      simp_rw [h1]
      change (∑ j : Fin s, (d j : ℂ_[p]) * padicLog (β j)) - A = 0
      rw [hA_eq, sub_self]
    exact hP_ne (algebraicIndependent_iff_injective_aeval.mp h_log_ind (by simpa using hP_eval))
  have hc2 : ∀ j : Fin s, c2 j = 0 := by
    intro j
    have hdj := hd0 j
    simp only [d, mul_eq_zero, pow_eq_zero_iff', Nat.cast_eq_zero, hp.out.ne_zero, false_and,
      false_or] at hdj
    exact hdj
  rw [Fintype.linearIndependent_iff] at hα_lin
  have hc1 : ∀ i : Fin r, c1 i = 0 := by
    refine hα_lin c1 ?_
    simp only [Rat.smul_def]
    have h0 : ∑ j : Fin s, (c2 j : ℂ_[p]) * ((p : ℂ_[p]) ^ k * padicLog (β j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hc2 j]
    change ∑ i : Fin r, (c (Fin.castAdd s i) : ℂ_[p]) * α i = 0
    rw [h0, add_zero] at hc
    exact hc
  intro i
  refine Fin.addCases hc1 hc2 i

end TranscendenceHelpers

section MainTheorems

/-- **Standalone $p$-adic Lindemann–Weierstrass Theorem** (conditional on `PadicSchanuel`):
If $\alpha_1, \dots, \alpha_r \in \overline{\mathbb{Q}} \subseteq \mathbb{C}_p$ lie in the
convergence disk `‖α i‖ < expRadius p` and are $\mathbb{Q}$-linearly independent, then
$\exp_p(\alpha_1), \dots, \exp_p(\alpha_r)$ are algebraically independent over $\overline{\mathbb{Q}}$. -/
theorem padic_lindemann_weierstrass {p : ℕ} [Fact p.Prime]
    (hPS : trdeg_ge_rationalRank)
    {r : ℕ} (α : Fin r → ℂ_[p])
    (hα_alg : ∀ i, IsAlgebraic ℚ (α i))
    (hα_rad : ∀ i, ‖α i‖ < expRadius p)
    (hα_lin : LinearIndependent ℚ α) :
    AlgebraicIndependent (cpAlg p) (padicExp ∘ α) := by
  refine algebraicIndependent_cpAlg_of_padicSchanuel hPS α hα_rad hα_lin (padicExp ∘ α) ?_
  rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact (hα_alg i).tower_top _
  · exact isAlgebraic_algebraMap (⟨padicExp (α i),
      IntermediateField.subset_adjoin (cpAlg p) (Set.range (padicExp ∘ α)) ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin (cpAlg p) (Set.range (padicExp ∘ α)))

/-- **Unified $p$-adic Lindemann–Weierstrass–Baker Theorem** (conditional on `PadicSchanuel`
and `PadicLogarithms`):
If $\alpha_1, \dots, \alpha_r \in \overline{\mathbb{Q}} \subseteq \mathbb{C}_p$ lie in the
convergence disk `‖α i‖ < expRadius p` and are $\mathbb{Q}$-linearly independent, and
$\beta_1, \dots, \beta_s \in \overline{\mathbb{Q}}^\times$ have $\mathbb{Q}$-linearly
independent $p$-adic logarithms $\log_p(\beta_1), \dots, \log_p(\beta_s)$, then the $r + s$
numbers $\exp_p(\alpha_1), \dots, \exp_p(\alpha_r), \log_p(\beta_1), \dots, \log_p(\beta_s)$
are jointly algebraically independent over $\overline{\mathbb{Q}}$. -/
theorem padic_lindemann_weierstrass_baker {p : ℕ} [Fact p.Prime]
    (hPS : trdeg_ge_rationalRank)
    (hPL : algebraicIndependent_logarithms)
    {r s : ℕ} (α : Fin r → ℂ_[p])
    (hα_alg : ∀ i, IsAlgebraic ℚ (α i))
    (hα_rad : ∀ i, ‖α i‖ < expRadius p)
    (hα_lin : LinearIndependent ℚ α)
    (β : Fin s → ℂ_[p])
    (hβ_ne : ∀ j, β j ≠ 0)
    (hβ_alg : ∀ j, IsAlgebraic ℚ (β j))
    (hβ_lin : LinearIndependent ℚ (padicLog ∘ β)) :
    AlgebraicIndependent (cpAlg p) (Sum.elim (padicExp ∘ α) (padicLog ∘ β)) := by
  obtain ⟨k, hk⟩ := exists_p_pow_mul_log_good β hβ_ne hβ_alg
  let z : Fin (r + s) → ℂ_[p] :=
    Fin.append α (fun j => (p : ℂ_[p]) ^ k * padicLog (β j))
  let y : Fin (r + s) → ℂ_[p] :=
    Fin.append (padicExp ∘ α) (padicLog ∘ β)
  have hz_rad : ∀ i : Fin (r + s), ‖z i‖ < expRadius p := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [z] using hα_rad i
    | right j => simpa [z] using (hk j).1
  have hz_lin : LinearIndependent ℚ z :=
    linearIndependent_append_p_pow_log hPL α hα_alg hα_lin β hβ_ne hβ_alg hβ_lin k
  have hy_ind : AlgebraicIndependent (cpAlg p) y := by
    refine algebraicIndependent_cpAlg_of_padicSchanuel hPS z hz_rad hz_lin y ?_
    let K := IntermediateField.adjoin (cpAlg p) (Set.range y)
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · induction i using Fin.addCases with
      | left i =>
        simpa [z] using (hα_alg i).tower_top K
      | right j =>
        have hlog_mem : padicLog (β j) ∈ K :=
          IntermediateField.subset_adjoin (cpAlg p) (Set.range y)
            ⟨Fin.natAdd r j, by simp [y]⟩
        have hp_mem : (p : ℂ_[p]) ^ k ∈ K := by
          simpa using K.pow_mem (K.algebraMap_mem (p : cpAlg p)) k
        have hmem : (p : ℂ_[p]) ^ k * padicLog (β j) ∈ K := K.mul_mem hp_mem hlog_mem
        change IsAlgebraic K (z (Fin.natAdd r j))
        rw [show z (Fin.natAdd r j) = (p : ℂ_[p]) ^ k * padicLog (β j) by simp [z]]
        exact isAlgebraic_algebraMap (⟨_, hmem⟩ : K)
    · induction i using Fin.addCases with
      | left i =>
        have hexp_mem : padicExp (α i) ∈ K :=
          IntermediateField.subset_adjoin (cpAlg p) (Set.range y)
            ⟨Fin.castAdd s i, by simp [y]⟩
        change IsAlgebraic K (padicExp (z (Fin.castAdd s i)))
        rw [show z (Fin.castAdd s i) = α i by simp [z]]
        exact isAlgebraic_algebraMap (⟨padicExp (α i), hexp_mem⟩ : K)
      | right j =>
        simpa [z] using (hk j).2.tower_top K
  refine (algebraicIndependent_equiv' (R := cpAlg p) finSumFinEquiv ?_).mpr hy_ind
  ext x
  rcases x with i | j <;> simp [y]

end MainTheorems

end TensorConsequences.PadicLindemannBaker
