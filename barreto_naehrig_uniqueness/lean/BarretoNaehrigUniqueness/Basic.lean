module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace BarretoNaehrigUniqueness

open Polynomial

/-- An ideal (`ρ = 1`) pairing-friendly family of polynomials over `ℚ[X]` with embedding
degree `k ≥ 1` and CM discriminant parameter `D > 0`. -/
structure IdealPairingFamily (k : ℕ) (D : ℕ) where
  t : Polynomial ℚ
  y : Polynomial ℚ
  r : Polynomial ℚ
  q : Polynomial ℚ
  hk : 1 ≤ k
  hD : 0 < D
  hCM : (4 : Polynomial ℚ) * q = t ^ 2 + (D : Polynomial ℚ) * y ^ 2
  hr_irred : Irreducible r
  hr_dvd_order : r ∣ (q + 1 - t)
  hr_dvd_cyclo : r ∣ (Polynomial.cyclotomic k ℚ).comp (t - 1)
  hrho : r.natDegree = q.natDegree
  hr_deg_pos : 0 < r.natDegree
  hq_not_const_sq : ∀ (c : ℚ) (g : Polynomial ℚ), q ≠ Polynomial.C c * g ^ 2

/-! ### Elementary Arithmetic Helpers -/

/-- No prime number is a rational square. -/
theorem not_sq_of_prime (p : ℕ) (hp : Nat.Prime p) (q : ℚ) : q ^ 2 ≠ (p : ℚ) := by
  intro h
  have hnum : (q.num : ℚ) ^ 2 = (p : ℚ) * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    rw [← hq, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at h
    exact h
  have hint : q.num ^ 2 = (p : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat : q.num.natAbs ^ 2 = p * q.den ^ 2 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using this
  have hp_num : p ∣ q.num.natAbs := hp.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  have ⟨k, hk⟩ := hp_num
  have hden2 : p ∣ q.den ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    have : p * (p * k ^ 2) = p * q.den ^ 2 := by
      calc p * (p * k ^ 2) = (p * k) ^ 2 := by ring
        _ = q.num.natAbs ^ 2 := by rw [← hk]
        _ = p * q.den ^ 2 := hnat
    exact Nat.eq_of_mul_eq_mul_left hp.pos this.symm
  have hp_den : p ∣ q.den := hp.dvd_of_dvd_pow hden2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hp_num hp_den
  exact hp.not_dvd_one h1

/-- Every positive natural number factors as `D₀ * m ^ 2` with `Squarefree D₀`, `0 < D₀`, `0 < m`. -/
theorem exists_squarefree_mul_sq {D : ℕ} (hD : 0 < D) :
    ∃ D₀ m : ℕ, Squarefree D₀ ∧ 0 < D₀ ∧ 0 < m ∧ D = D₀ * m ^ 2 := by
  induction D using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, hD, Nat.one_pos, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, hpp⟩ := hsf
      obtain ⟨d, hd⟩ := hpp
      have hp2 : 1 < p * p := by
        have := hp.two_le
        nlinarith
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · simp at hd; omega
        · exact hpos
      have hd_lt : d < n := by nlinarith
      obtain ⟨D₀, m, hsf₀, hD₀, hm, hdeq⟩ := ih d hd_lt hd_pos
      refine ⟨D₀, m * p, hsf₀, hD₀, Nat.mul_pos hm hp.pos, ?_⟩
      calc n = p * p * d := hd
        _ = p * p * (D₀ * m ^ 2) := by rw [hdeq]
        _ = D₀ * (m * p) ^ 2 := by ring

/-- If `D₀, D₁ > 0` are squarefree and `(D₀ : ℚ) * q^2 = D₁`, then `D₀ = D₁`. -/
theorem squarefree_eq_of_mul_rat_sq {D₀ D₁ : ℕ} (h₀ : Squarefree D₀) (h₁ : Squarefree D₁)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) {q : ℚ} (hq : (D₀ : ℚ) * q ^ 2 = (D₁ : ℚ)) :
    D₀ = D₁ := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq' : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  rw [← hq', div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden)] at hq
  have hint : (D₀ : ℤ) * q.num ^ 2 = (D₁ : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hnat : D₀ * q.num.natAbs ^ 2 = D₁ * q.den ^ 2 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hqnum_ne : q.num.natAbs ≠ 0 := by
    intro h0
    rw [h0] at hnat
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hnat
    have : D₁ * q.den ^ 2 ≠ 0 := mul_ne_zero hD₁.ne' (pow_ne_zero 2 q.den_nz)
    exact this hnat.symm
  have hfac_eq : D₀.factorization = D₁.factorization := by
    ext p
    by_cases hp : Nat.Prime p
    · have h1 := congrArg (fun x => x.factorization p) hnat
      rw [Nat.factorization_mul hD₀.ne' (pow_ne_zero 2 hqnum_ne),
          Nat.factorization_mul hD₁.ne' (pow_ne_zero 2 q.den_nz),
          Nat.factorization_pow, Nat.factorization_pow] at h1
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have hsf₀ : D₀.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd : p ^ 2 ∣ D₀ := (hp.pow_dvd_iff_le_factorization hD₀.ne').mpr hgt
        have : p * p ∣ D₀ := by simpa [sq] using hdvd
        exact hp.not_isUnit (h₀ p this)
      have hsf₁ : D₁.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd : p ^ 2 ∣ D₁ := (hp.pow_dvd_iff_le_factorization hD₁.ne').mpr hgt
        have : p * p ∣ D₁ := by simpa [sq] using hdvd
        exact hp.not_isUnit (h₁ p this)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.eq_of_factorization_eq hD₀.ne' hD₁.ne' (fun p => congrArg (fun f => f p) hfac_eq)

/-! ### Explicit Low-Degree Cyclotomic Polynomials over `ℚ` -/

lemma cyclotomic_1 : Polynomial.cyclotomic 1 ℚ = X - 1 := Polynomial.cyclotomic_one ℚ
lemma cyclotomic_2 : Polynomial.cyclotomic 2 ℚ = X + 1 := Polynomial.cyclotomic_two ℚ
lemma cyclotomic_3 : Polynomial.cyclotomic 3 ℚ = X ^ 2 + X + 1 := Polynomial.cyclotomic_three ℚ
lemma cyclotomic_4 : Polynomial.cyclotomic 4 ℚ = X ^ 2 + 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by norm_num : 0 < 4) ℚ
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv] at hprod
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, cyclotomic_1, cyclotomic_2] at hprod
  have hne : (X - 1 : Polynomial ℚ) * (X + 1) ≠ 0 := by
    intro h0; have := congrArg (eval 2) h0; norm_num at this
  have hmul : ((X - 1 : Polynomial ℚ) * (X + 1)) * Polynomial.cyclotomic 4 ℚ =
      ((X - 1 : Polynomial ℚ) * (X + 1)) * (X ^ 2 + 1) := by
    calc _ = (X - 1) * ((X + 1) * Polynomial.cyclotomic 4 ℚ) := by ring
      _ = X ^ 4 - 1 := hprod
      _ = _ := by ring
  exact mul_left_cancel₀ hne hmul

lemma cyclotomic_6 : Polynomial.cyclotomic 6 ℚ = X ^ 2 - X + 1 := Polynomial.cyclotomic_six ℚ

lemma cyclotomic_5 : Polynomial.cyclotomic 5 ℚ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := Polynomial.cyclotomic_prime ℚ 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h]; ring

lemma cyclotomic_8 : Polynomial.cyclotomic 8 ℚ = X ^ 4 + 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by norm_num : 0 < 8) ℚ
  have hdiv : Nat.divisors 8 = {1, 2, 4, 8} := by decide
  rw [hdiv] at hprod
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true,
    cyclotomic_1, cyclotomic_2, cyclotomic_4] at hprod
  have hfac : (X - 1 : Polynomial ℚ) * ((X + 1) * ((X ^ 2 + 1) * (X ^ 4 + 1))) = X ^ 8 - 1 := by
    ring
  have hne : (X - 1 : Polynomial ℚ) * ((X + 1) * (X ^ 2 + 1)) ≠ 0 := by
    intro h0
    have := congrArg (eval 2) h0
    norm_num at this
  have hmul : ((X - 1 : Polynomial ℚ) * ((X + 1) * (X ^ 2 + 1))) * Polynomial.cyclotomic 8 ℚ =
      ((X - 1 : Polynomial ℚ) * ((X + 1) * (X ^ 2 + 1))) * (X ^ 4 + 1) := by
    calc _ = (X - 1) * ((X + 1) * ((X ^ 2 + 1) * Polynomial.cyclotomic 8 ℚ)) := by ring
      _ = X ^ 8 - 1 := hprod
      _ = (X - 1) * ((X + 1) * ((X ^ 2 + 1) * (X ^ 4 + 1))) := hfac.symm
      _ = _ := by ring
  exact mul_left_cancel₀ hne hmul

lemma cyclotomic_10 : Polynomial.cyclotomic 10 ℚ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by norm_num : 0 < 10) ℚ
  have hdiv : Nat.divisors 10 = {1, 2, 5, 10} := by decide
  rw [hdiv] at hprod
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true,
    cyclotomic_1, cyclotomic_2, cyclotomic_5] at hprod
  have hfac : (X - 1 : Polynomial ℚ) * ((X + 1) * ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
      (X ^ 4 - X ^ 3 + X ^ 2 - X + 1))) = X ^ 10 - 1 := by ring
  have hne : (X - 1 : Polynomial ℚ) * ((X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) ≠ 0 := by
    intro h0
    have := congrArg (eval 2) h0
    norm_num at this
  have hmul : ((X - 1 : Polynomial ℚ) * ((X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1))) *
      Polynomial.cyclotomic 10 ℚ =
      ((X - 1 : Polynomial ℚ) * ((X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1))) *
      (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) := by
    calc _ = (X - 1) * ((X + 1) * ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
              Polynomial.cyclotomic 10 ℚ)) := by ring
      _ = X ^ 10 - 1 := hprod
      _ = (X - 1) * ((X + 1) * ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
              (X ^ 4 - X ^ 3 + X ^ 2 - X + 1))) := hfac.symm
      _ = _ := by ring
  exact mul_left_cancel₀ hne hmul

lemma cyclotomic_12 : Polynomial.cyclotomic 12 ℚ = X ^ 4 - X ^ 2 + 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by norm_num : 0 < 12) ℚ
  have hdiv : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  rw [hdiv] at hprod
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true,
    cyclotomic_1, cyclotomic_2, cyclotomic_3, cyclotomic_4, cyclotomic_6] at hprod
  have hfac : (X - 1 : Polynomial ℚ) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) *
      ((X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1))))) = X ^ 12 - 1 := by ring
  have hne : (X - 1 : Polynomial ℚ) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) *
      (X ^ 2 - X + 1)))) ≠ 0 := by
    intro h0
    have := congrArg (eval 2) h0
    norm_num at this
  have hmul : ((X - 1 : Polynomial ℚ) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) *
      (X ^ 2 - X + 1))))) * Polynomial.cyclotomic 12 ℚ =
      ((X - 1 : Polynomial ℚ) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) *
      (X ^ 2 - X + 1))))) * (X ^ 4 - X ^ 2 + 1) := by
    calc _ = (X - 1) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) *
              ((X ^ 2 - X + 1) * Polynomial.cyclotomic 12 ℚ)))) := by ring
      _ = X ^ 12 - 1 := hprod
      _ = (X - 1) * ((X + 1) * ((X ^ 2 + X + 1) * ((X ^ 2 + 1) *
              ((X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1))))) := hfac.symm
      _ = _ := by ring
  exact mul_left_cancel₀ hne hmul

/-! ### Basic Structural Lemmas for `IdealPairingFamily` -/

namespace IdealPairingFamily

variable {k D : ℕ} (f : IdealPairingFamily k D)

/-- Reduce any `IdealPairingFamily k D` to `IdealPairingFamily k D₀` with `D = D₀ * m^2`,
preserving `t`, `r`, and `q`. -/
noncomputable def ofFactorSq {D₀ m : ℕ} (hD₀ : 0 < D₀) (hfac : D = D₀ * m ^ 2) :
    IdealPairingFamily k D₀ where
  t := f.t
  y := C (m : ℚ) * f.y
  r := f.r
  q := f.q
  hk := f.hk
  hD := hD₀
  hCM := by
    have hDcast : (D : Polynomial ℚ) = (D₀ : Polynomial ℚ) * C (m : ℚ) ^ 2 := by
      rw [hfac]
      push_cast
      simp
    calc (4 : Polynomial ℚ) * f.q
        = f.t ^ 2 + (D : Polynomial ℚ) * f.y ^ 2 := f.hCM
      _ = f.t ^ 2 + (D₀ : Polynomial ℚ) * C (m : ℚ) ^ 2 * f.y ^ 2 := by rw [hDcast]
      _ = f.t ^ 2 + (D₀ : Polynomial ℚ) * (C (m : ℚ) * f.y) ^ 2 := by ring
  hr_irred := f.hr_irred
  hr_dvd_order := f.hr_dvd_order
  hr_dvd_cyclo := f.hr_dvd_cyclo
  hrho := f.hrho
  hr_deg_pos := f.hr_deg_pos
  hq_not_const_sq := f.hq_not_const_sq

/-- `f.t` and `f.y` cannot satisfy any nontrivial `ℚ`-linear relation. -/
theorem not_linear_dep_t_y (a b : ℚ) (hab : a ≠ 0 ∨ b ≠ 0) :
    C a * f.t ≠ C b * f.y := by
  intro heq
  rcases hab with ha | hb
  · have ht : f.t = C (b / a) * f.y := by
      have : C a * f.t = C a * (C (b / a) * f.y) := by
        rw [heq, ← mul_assoc, ← map_mul, mul_div_cancel₀ b ha]
      exact mul_left_cancel₀ (C_ne_zero.mpr ha) this
    have hq : f.q = C (((b / a) ^ 2 + (D : ℚ)) / 4) * f.y ^ 2 := by
      have h4 : (4 : Polynomial ℚ) * f.q =
          (4 : Polynomial ℚ) * (C (((b / a) ^ 2 + (D : ℚ)) / 4) * f.y ^ 2) := by
        rw [f.hCM, ht]
        have hD' : (D : Polynomial ℚ) = C (D : ℚ) := by simp
        have h4' : (4 : Polynomial ℚ) = C (4 : ℚ) := by exact (map_ofNat C 4).symm
        rw [hD', h4', mul_pow, ← map_pow]
        calc C ((b / a) ^ 2) * f.y ^ 2 + C (D : ℚ) * f.y ^ 2
            = (C ((b / a) ^ 2) + C (D : ℚ)) * f.y ^ 2 := by ring
          _ = C ((b / a) ^ 2 + (D : ℚ)) * f.y ^ 2 := by rw [map_add]
          _ = C (4 : ℚ) * (C (((b / a) ^ 2 + (D : ℚ)) / 4) * f.y ^ 2) := by
              rw [← mul_assoc, ← map_mul]; ring_nf
      exact mul_left_cancel₀ (by norm_num : (4 : Polynomial ℚ) ≠ 0) h4
    exact f.hq_not_const_sq _ _ hq
  · have hy : f.y = C (a / b) * f.t := by
      have : C b * f.y = C b * (C (a / b) * f.t) := by
        rw [← heq, ← mul_assoc, ← map_mul, mul_div_cancel₀ a hb]
      exact mul_left_cancel₀ (C_ne_zero.mpr hb) this
    have hq : f.q = C ((1 + (D : ℚ) * (a / b) ^ 2) / 4) * f.t ^ 2 := by
      have h4 : (4 : Polynomial ℚ) * f.q =
          (4 : Polynomial ℚ) * (C ((1 + (D : ℚ) * (a / b) ^ 2) / 4) * f.t ^ 2) := by
        rw [f.hCM, hy]
        have hD' : (D : Polynomial ℚ) = C (D : ℚ) := by simp
        have h4' : (4 : Polynomial ℚ) = C (4 : ℚ) := by exact (map_ofNat C 4).symm
        rw [hD', h4', mul_pow, ← map_pow]
        calc f.t ^ 2 + C (D : ℚ) * (C ((a / b) ^ 2) * f.t ^ 2)
            = (C (1 : ℚ) + C (D : ℚ) * C ((a / b) ^ 2)) * f.t ^ 2 := by rw [map_one]; ring
          _ = C (1 + (D : ℚ) * (a / b) ^ 2) * f.t ^ 2 := by rw [← map_mul, ← map_add]
          _ = C (4 : ℚ) * (C ((1 + (D : ℚ) * (a / b) ^ 2) / 4) * f.t ^ 2) := by
              rw [← mul_assoc, ← map_mul]; ring_nf
      exact mul_left_cancel₀ (by norm_num : (4 : Polynomial ℚ) ≠ 0) h4
    exact f.hq_not_const_sq _ _ hq

theorem t_ne_zero : f.t ≠ 0 := by
  intro ht
  have := f.not_linear_dep_t_y 1 0 (Or.inl one_ne_zero)
  simp [ht] at this

theorem y_ne_zero : f.y ≠ 0 := by
  intro hy
  have := f.not_linear_dep_t_y 0 1 (Or.inr one_ne_zero)
  simp [hy] at this

theorem q_ne_zero : f.q ≠ 0 := by
  intro hq
  have h := f.hr_deg_pos
  rw [f.hrho, hq, natDegree_zero] at h
  omega

theorem r_ne_zero : f.r ≠ 0 := f.hr_irred.ne_zero

/-- Leading terms of `t^2` and `D * y^2` are strictly positive over `ℚ`, so they cannot cancel:
`q.natDegree = 2 * max t.natDegree y.natDegree`. -/
theorem q_natDegree_eq_two_mul_max :
    f.q.natDegree = 2 * max f.t.natDegree f.y.natDegree := by
  set d := max f.t.natDegree f.y.natDegree
  have ht_le : (f.t ^ 2).natDegree ≤ 2 * d := by
    rw [natDegree_pow]; omega
  have hy_le : ((D : Polynomial ℚ) * f.y ^ 2).natDegree ≤ 2 * d := by
    have hD' : (D : Polynomial ℚ) = C (D : ℚ) := by simp
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr f.hD.ne'
    rw [hD', natDegree_C_mul hDne, natDegree_pow]; omega
  have h4q_deg : ((4 : Polynomial ℚ) * f.q).natDegree = f.q.natDegree := by
    have h4' : (4 : Polynomial ℚ) = C (4 : ℚ) := (map_ofNat C 4).symm
    rw [h4', natDegree_C_mul (by norm_num)]
  have hle : f.q.natDegree ≤ 2 * d := by
    rw [← h4q_deg, f.hCM]
    exact (natDegree_add_le _ _).trans (max_le ht_le hy_le)
  have hcoeff_pos : 0 < ((4 : Polynomial ℚ) * f.q).coeff (2 * d) := by
    rw [f.hCM, coeff_add]
    have hD' : (D : Polynomial ℚ) = C (D : ℚ) := by simp
    rw [hD', coeff_C_mul]
    have ht_nonneg : 0 ≤ (f.t ^ 2).coeff (2 * d) := by
      by_cases htd : f.t.natDegree = d
      · have : (f.t ^ 2).natDegree = 2 * d := by rw [natDegree_pow, htd]
        rw [← this, ← leadingCoeff, leadingCoeff_pow]
        exact sq_nonneg _
      · have : (f.t ^ 2).natDegree < 2 * d := by
          rw [natDegree_pow]; have : f.t.natDegree ≤ d := le_max_left _ _; omega
        rw [coeff_eq_zero_of_natDegree_lt this]
    have hy_nonneg : 0 ≤ (D : ℚ) * (f.y ^ 2).coeff (2 * d) := by
      apply mul_nonneg (Nat.cast_nonneg D)
      by_cases hyd : f.y.natDegree = d
      · have : (f.y ^ 2).natDegree = 2 * d := by rw [natDegree_pow, hyd]
        rw [← this, ← leadingCoeff, leadingCoeff_pow]
        exact sq_nonneg _
      · have : (f.y ^ 2).natDegree < 2 * d := by
          rw [natDegree_pow]; have : f.y.natDegree ≤ d := le_max_right _ _; omega
        rw [coeff_eq_zero_of_natDegree_lt this]
    rcases max_choice f.t.natDegree f.y.natDegree with hd | hd
    · have htd : f.t.natDegree = d := hd.symm
      have ht_pos : 0 < (f.t ^ 2).coeff (2 * d) := by
        have : (f.t ^ 2).natDegree = 2 * d := by rw [natDegree_pow, htd]
        rw [← this, ← leadingCoeff, leadingCoeff_pow]
        exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr f.t_ne_zero)
      linarith
    · have hyd : f.y.natDegree = d := hd.symm
      have hy_pos : 0 < (D : ℚ) * (f.y ^ 2).coeff (2 * d) := by
        have : (f.y ^ 2).natDegree = 2 * d := by rw [natDegree_pow, hyd]
        rw [← this, ← leadingCoeff, leadingCoeff_pow]
        have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr f.hD
        exact mul_pos hDpos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr f.y_ne_zero))
      linarith
  have hge : 2 * d ≤ f.q.natDegree := by
    rw [← h4q_deg]
    exact le_natDegree_of_ne_zero hcoeff_pos.ne'
  omega

theorem even_q_natDegree : Even f.q.natDegree := by
  rw [f.q_natDegree_eq_two_mul_max]
  exact ⟨max f.t.natDegree f.y.natDegree, by ring⟩

theorem even_r_natDegree : Even f.r.natDegree := by
  rw [f.hrho]; exact f.even_q_natDegree

theorem two_le_r_natDegree : 2 ≤ f.r.natDegree := by
  obtain ⟨m, hm⟩ := f.even_r_natDegree
  have := f.hr_deg_pos
  omega

theorem two_le_q_natDegree : 2 ≤ f.q.natDegree := by
  rw [← f.hrho]; exact f.two_le_r_natDegree

theorem two_mul_t_natDegree_le : 2 * f.t.natDegree ≤ f.q.natDegree := by
  rw [f.q_natDegree_eq_two_mul_max]
  exact Nat.mul_le_mul_left 2 (le_max_left _ _)

theorem two_mul_y_natDegree_le : 2 * f.y.natDegree ≤ f.q.natDegree := by
  rw [f.q_natDegree_eq_two_mul_max]
  exact Nat.mul_le_mul_left 2 (le_max_right _ _)

theorem t_natDegree_lt_r : f.t.natDegree < f.r.natDegree := by
  have h1 := f.two_mul_t_natDegree_le
  have h2 := f.two_le_r_natDegree
  have h3 := f.hrho
  omega

theorem y_natDegree_lt_r : f.y.natDegree < f.r.natDegree := by
  have h1 := f.two_mul_y_natDegree_le
  have h2 := f.two_le_r_natDegree
  have h3 := f.hrho
  omega

/-- Algebraic identity: `4 * (q + 1 - t) = (t - 2)^2 + D * y^2`. -/
theorem four_mul_order_eq :
    (4 : Polynomial ℚ) * (f.q + 1 - f.t) = (f.t - 2) ^ 2 + (D : Polynomial ℚ) * f.y ^ 2 := by
  have h := f.hCM
  linear_combination h

/-- `q + 1 - t` has the same degree as `q` (and hence as `r`), so it is a nonzero rational
constant multiple of `r`. -/
theorem order_eq_C_mul_r :
    ∃ c : ℚ, c ≠ 0 ∧ f.q + 1 - f.t = C c * f.r := by
  have hdeg_lt : (1 - f.t).natDegree < f.q.natDegree := by
    have ht := f.t_natDegree_lt_r
    rw [f.hrho] at ht
    calc (1 - f.t).natDegree
        ≤ max (1 : Polynomial ℚ).natDegree f.t.natDegree := natDegree_sub_le 1 f.t
      _ = f.t.natDegree := by simp
      _ < f.q.natDegree := ht
  have hdeg_eq : (f.q + 1 - f.t).natDegree = f.q.natDegree := by
    have : f.q + 1 - f.t = f.q + (1 - f.t) := by ring
    rw [this, natDegree_add_eq_left_of_natDegree_lt hdeg_lt]
  have hne : f.q + 1 - f.t ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg_eq
    have := f.two_le_q_natDegree
    omega
  obtain ⟨u, hu⟩ := f.hr_dvd_order
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hu; exact hne hu
  have hu_deg : u.natDegree = 0 := by
    have h1 := congrArg natDegree hu
    rw [natDegree_mul f.r_ne_zero hu_ne, hdeg_eq, f.hrho] at h1
    omega
  refine ⟨u.coeff 0, ?_, ?_⟩
  · intro hc
    apply hu_ne
    rw [eq_C_of_natDegree_eq_zero hu_deg, hc, map_zero]
  · rw [hu, mul_comm]
    congr 1
    exact eq_C_of_natDegree_eq_zero hu_deg

end IdealPairingFamily

/-! ### The Barreto--Naehrig Family `bnFamily : IdealPairingFamily 12 3` -/

/-- Barreto--Naehrig trace polynomial `t_BN(u) = 6u² + 1`. -/
noncomputable def tBN : Polynomial ℚ := 6 * X ^ 2 + 1

/-- Barreto--Naehrig CM auxiliary polynomial `y_BN(u) = 6u² + 4u + 1`. -/
noncomputable def yBN : Polynomial ℚ := 6 * X ^ 2 + 4 * X + 1

/-- Barreto--Naehrig prime-field polynomial `q_BN(u) = 36u⁴ + 36u³ + 24u² + 6u + 1`. -/
noncomputable def qBN : Polynomial ℚ := 36 * X ^ 4 + 36 * X ^ 3 + 24 * X ^ 2 + 6 * X + 1

/-- Barreto--Naehrig subgroup-order polynomial `r_BN(u) = 36u⁴ + 36u³ + 18u² + 6u + 1`. -/
noncomputable def rBN : Polynomial ℚ := 36 * X ^ 4 + 36 * X ^ 3 + 18 * X ^ 2 + 6 * X + 1

/-- Auxiliary monic quartic `P_BN(Y) = Y⁴ + 6Y³ + 18Y² + 36Y + 36 = 36 * rBN(Y / 6)`. -/
private noncomputable def pBN : Polynomial ℚ := X ^ 4 + 6 * X ^ 3 + 18 * X ^ 2 + 36 * X + 36

private lemma pBN_natDegree : pBN.natDegree = 4 := by
  unfold pBN
  compute_degree!

private lemma pBN_monic : pBN.Monic := by
  rw [Monic, leadingCoeff, pBN_natDegree]
  unfold pBN
  simp [coeff_X_pow, coeff_X]

private lemma pBN_eval_pos (y : ℚ) : 0 < pBN.eval y := by
  have h : pBN.eval y = (y ^ 2 + 3 * y) ^ 2 + 9 * (y + 2) ^ 2 := by
    unfold pBN; simp; ring
  rw [h]
  by_contra hle
  push Not at hle
  have h1 : y + 2 = 0 := by nlinarith
  have h2 : y ^ 2 + 3 * y = 0 := by nlinarith
  nlinarith

private lemma irreducible_pBN : Irreducible pBN := by
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [pBN_natDegree] at h0
    omega
  · intro f g hfg
    have hf_ne : f ≠ 0 := by rintro rfl; simp [pBN_monic.ne_zero] at hfg
    have hg_ne : g ≠ 0 := by rintro rfl; simp [pBN_monic.ne_zero] at hfg
    have hdeg : f.natDegree + g.natDegree = 4 := by
      rw [← natDegree_mul hf_ne hg_ne, ← hfg, pBN_natDegree]
    have no_deg1 : ∀ h : Polynomial ℚ, h ∣ pBN → h.natDegree ≠ 1 := by
      intro h hdvd h1
      obtain ⟨k, hk⟩ := hdvd
      have hroot : pBN.eval (-h.coeff 0 / h.coeff 1) = 0 := by
        rw [hk, eval_mul]
        have hlin : h = C (h.coeff 1) * X + C (h.coeff 0) := by
          ext n
          match n with
          | 0 => simp
          | 1 => simp
          | n + 2 =>
            rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 2)]
            simp
        have hc1 : h.coeff 1 ≠ 0 := by
          rw [← h1]; exact leadingCoeff_ne_zero.mpr (by intro h0; rw [h0] at h1; simp at h1)
        have : h.eval (-h.coeff 0 / h.coeff 1) = 0 := by
          rw [hlin]; simp; field_simp; ring
        rw [this, zero_mul]
      linarith [pBN_eval_pos (-h.coeff 0 / h.coeff 1)]
    by_cases hf0 : f.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero hf0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc; apply hf_ne; rw [eq_C_of_natDegree_eq_zero hf0, hc, map_zero]))
    · by_cases hg0 : g.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hg0]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hg_ne; rw [eq_C_of_natDegree_eq_zero hg0, hc, map_zero]))
      · exfalso
        have hf1 : f.natDegree ≠ 1 := no_deg1 f ⟨g, hfg⟩
        have hg1 : g.natDegree ≠ 1 := no_deg1 g ⟨f, mul_comm f g ▸ hfg⟩
        have hf2 : f.natDegree = 2 := by omega
        have hg2 : g.natDegree = 2 := by omega
        set cf := f.leadingCoeff
        set cg := g.leadingCoeff
        have hcf : cf ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
        have hcg : cg ≠ 0 := leadingCoeff_ne_zero.mpr hg_ne
        have hcfg : cf * cg = 1 := by
          have := congrArg leadingCoeff hfg
          rw [pBN_monic.leadingCoeff, leadingCoeff_mul] at this
          exact this.symm
        set f' := C cf⁻¹ * f
        set g' := C cg⁻¹ * g
        have hfg' : pBN = f' * g' := by
          calc pBN = f * g := hfg
            _ = C (cf⁻¹ * cg⁻¹) * (C (cf * cg) * (f * g)) := by
                rw [hcfg, map_one, one_mul]
                have : cf⁻¹ * cg⁻¹ = 1 := by
                  rw [← mul_inv, hcfg, inv_one]
                rw [this, map_one, one_mul]
            _ = f' * g' := by
                rw [hcfg, map_one, one_mul, map_mul]
                ring
        have hf'2 : f'.natDegree = 2 := by
          rw [natDegree_C_mul (inv_ne_zero hcf), hf2]
        have hg'2 : g'.natDegree = 2 := by
          rw [natDegree_C_mul (inv_ne_zero hcg), hg2]
        have hf'lc : f'.coeff 2 = 1 := by
          rw [coeff_C_mul, ← hf2, ← leadingCoeff, inv_mul_cancel₀ hcf]
        have hg'lc : g'.coeff 2 = 1 := by
          rw [coeff_C_mul, ← hg2, ← leadingCoeff, inv_mul_cancel₀ hcg]
        set a := f'.coeff 1
        set b := f'.coeff 0
        set c := g'.coeff 1
        set d := g'.coeff 0
        have hf'eq : f' = X ^ 2 + C a * X + C b := by
          ext n
          match n with
          | 0 => simp [b]
          | 1 => simp [a]
          | 2 => simp [hf'lc]
          | n + 3 =>
            rw [coeff_eq_zero_of_natDegree_lt (by omega : f'.natDegree < n + 3)]
            simp [coeff_X_pow]
        have hg'eq : g' = X ^ 2 + C c * X + C d := by
          ext n
          match n with
          | 0 => simp [d]
          | 1 => simp [c]
          | 2 => simp [hg'lc]
          | n + 3 =>
            rw [coeff_eq_zero_of_natDegree_lt (by omega : g'.natDegree < n + 3)]
            simp [coeff_X_pow]
        have hprod_eq : pBN = X ^ 4 + C (a + c) * X ^ 3 + C (b + d + a * c) * X ^ 2 +
            C (a * d + b * c) * X + C (b * d) := by
          rw [hfg', hf'eq, hg'eq]
          simp only [map_add, map_mul]
          ring
        have hcoeff_poly : ∀ (p3 p2 p1 p0 : ℚ),
            (X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 : Polynomial ℚ).coeff 3 = p3 ∧
            (X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 : Polynomial ℚ).coeff 2 = p2 ∧
            (X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 : Polynomial ℚ).coeff 1 = p1 ∧
            (X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 : Polynomial ℚ).coeff 0 = p0 := by
          intro p3 p2 p1 p0
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
        have hpBN_form : pBN = X ^ 4 + C 6 * X ^ 3 + C 18 * X ^ 2 + C 36 * X + C 36 := by
          unfold pBN
          simp only [map_ofNat]
        rw [hpBN_form] at hprod_eq
        have hl := hcoeff_poly 6 18 36 36
        have hr := hcoeff_poly (a + c) (b + d + a * c) (a * d + b * c) (b * d)
        have hc3 : a + c = 6 := by
          have := congrArg (fun p => p.coeff 3) hprod_eq
          rw [hl.1, hr.1] at this; exact this.symm
        have hc2 : b + d + a * c = 18 := by
          have := congrArg (fun p => p.coeff 2) hprod_eq
          rw [hl.2.1, hr.2.1] at this; exact this.symm
        have hc1 : a * d + b * c = 36 := by
          have := congrArg (fun p => p.coeff 1) hprod_eq
          rw [hl.2.2.1, hr.2.2.1] at this; exact this.symm
        have hc0 : b * d = 36 := by
          have := congrArg (fun p => p.coeff 0) hprod_eq
          rw [hl.2.2.2, hr.2.2.2] at this; exact this.symm
        set s := b + d
        have hpoly : (s - 12) * (6 * s - s ^ 2) = 0 := by
          have hA : a * (d - b) = 6 * (6 - b) := by linear_combination hc1 - b * hc3
          have hC : c * (b - d) = 6 * (6 - d) := by linear_combination hc1 - d * hc3
          have hmul : -a * c * (d - b) ^ 2 = 36 * (6 - b) * (6 - d) := by
            calc -a * c * (d - b) ^ 2 = (a * (d - b)) * (c * (b - d)) := by ring
              _ = (6 * (6 - b)) * (6 * (6 - d)) := by rw [hA, hC]
              _ = 36 * (6 - b) * (6 - d) := by ring
          have hdb2 : (d - b) ^ 2 = s ^ 2 - 144 := by
            dsimp [s]; linear_combination -4 * hc0
          have hac : a * c = 18 - s := by dsimp [s]; linarith
          have hrhs : 36 * (6 - b) * (6 - d) = 216 * (12 - s) := by
            dsimp [s]; linear_combination 36 * hc0
          have hmul' : -(18 - s) * (s ^ 2 - 144) = 216 * (12 - s) := by
            calc -(18 - s) * (s ^ 2 - 144) = -a * c * (d - b) ^ 2 := by rw [← hac, ← hdb2]; ring
              _ = 36 * (6 - b) * (6 - d) := hmul
              _ = 216 * (12 - s) := hrhs
          linear_combination -hmul'
        have hcases : s = 12 ∨ s = 0 ∨ s = 6 := by
          have h1 : (s - 12) * s * (6 - s) = 0 := by linear_combination hpoly
          rcases mul_eq_zero.mp h1 with h2 | h3
          · rcases mul_eq_zero.mp h2 with h4 | h5
            · left; linarith
            · right; left; exact h5
          · right; right; linarith
        rcases hcases with hs12 | hs0 | hs6
        · have hb6 : b = 6 := by
            have h0 : (b - 6) ^ 2 = 0 := by
              dsimp [s] at hs12
              linear_combination b * hs12 - hc0
            have h1 : b - 6 = 0 := sq_eq_zero_iff.mp h0
            linarith
          have hd6 : d = 6 := by dsimp [s] at hs12; linarith
          have hsq3 : (a - 3) ^ 2 = 3 := by
            have hac : a * c = 6 := by dsimp [s] at hs12; linarith
            linear_combination a * hc3 - hac
          exact not_sq_of_prime 3 Nat.prime_three (a - 3) (by norm_num; exact hsq3)
        · have h0 : b ^ 2 + 36 = 0 := by dsimp [s] at hs0; linear_combination b * hs0 - hc0
          have hsq : 0 ≤ b ^ 2 := sq_nonneg b
          linarith
        · have h0 : (b - 3) ^ 2 + 27 = 0 := by dsimp [s] at hs6; linear_combination b * hs6 - hc0
          have hsq : 0 ≤ (b - 3) ^ 2 := sq_nonneg (b - 3)
          linarith

/-- Irreducibility of `rBN` over `ℚ`. -/
theorem irreducible_rBN : Irreducible rBN := by
  have hrel : rBN = C ((1 : ℚ) / 36) * pBN.comp (C 6 * X) := by
    have hmul : (36 : Polynomial ℚ) * rBN = pBN.comp (C 6 * X) := by
      unfold rBN pBN
      simp only [add_comp, mul_comp, pow_comp, X_comp, ofNat_comp]
      rw [map_ofNat C 6]
      ring
    have h36 : C ((1 : ℚ) / 36) * (36 : Polynomial ℚ) = 1 := by
      rw [← map_ofNat C 36, ← map_mul]; norm_num
    calc rBN = 1 * rBN := (one_mul _).symm
      _ = (C ((1 : ℚ) / 36) * (36 : Polynomial ℚ)) * rBN := by rw [h36]
      _ = C ((1 : ℚ) / 36) * ((36 : Polynomial ℚ) * rBN) := by ring
      _ = C ((1 : ℚ) / 36) * pBN.comp (C 6 * X) := by rw [hmul]
  rw [hrel]
  have hC : IsUnit (C ((1 : ℚ) / 36)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have hcomp_irred : Irreducible (pBN.comp (C 6 * X)) := by
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := natDegree_eq_zero_of_isUnit hu
      have hdeg : (pBN.comp (C 6 * X)).natDegree = 4 := by
        rw [natDegree_comp, pBN_natDegree, natDegree_C_mul_X _ (by norm_num)]
      omega
    · intro f g hfg
      have hinv : pBN = f.comp (C ((1 : ℚ) / 6) * X) * g.comp (C ((1 : ℚ) / 6) * X) := by
        rw [← mul_comp, ← hfg, comp_assoc]
        have : (C (6 : ℚ) * X).comp (C ((1 : ℚ) / 6) * X) = X := by
          simp [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
        rw [this, comp_X]
      rcases irreducible_pBN.isUnit_or_isUnit hinv with hf | hg
      · left
        have h0 := natDegree_eq_zero_of_isUnit hf
        rw [natDegree_comp, natDegree_C_mul_X _ (by norm_num), mul_one] at h0
        have hne : f ≠ 0 := by
          intro h; rw [h, zero_comp] at hf; exact not_isUnit_zero hf
        rw [eq_C_of_natDegree_eq_zero h0]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hne; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
      · right
        have h0 := natDegree_eq_zero_of_isUnit hg
        rw [natDegree_comp, natDegree_C_mul_X _ (by norm_num), mul_one] at h0
        have hne : g ≠ 0 := by
          intro h; rw [h, zero_comp] at hg; exact not_isUnit_zero hg
        rw [eq_C_of_natDegree_eq_zero h0]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hne; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
  have hassoc : Associated (pBN.comp (C 6 * X)) (C ((1 : ℚ) / 36) * pBN.comp (C 6 * X)) :=
    ⟨hC.unit, mul_comm _ _⟩
  exact hassoc.irreducible hcomp_irred

lemma qBN_natDegree : qBN.natDegree = 4 := by
  unfold qBN; compute_degree!

lemma rBN_natDegree : rBN.natDegree = 4 := by
  unfold rBN; compute_degree!

/-- The Barreto--Naehrig family is a valid `IdealPairingFamily 12 3`. -/
noncomputable def bnFamily : IdealPairingFamily 12 3 where
  t := tBN
  y := yBN
  r := rBN
  q := qBN
  hk := by omega
  hD := by omega
  hCM := by unfold qBN tBN yBN; ring
  hr_irred := irreducible_rBN
  hr_dvd_order := by
    refine ⟨1, ?_⟩
    unfold qBN tBN rBN
    ring
  hr_dvd_cyclo := by
    rw [cyclotomic_12]
    refine ⟨36 * X ^ 4 - 36 * X ^ 3 + 18 * X ^ 2 - 6 * X + 1, ?_⟩
    unfold tBN rBN
    simp [add_comp, sub_comp, pow_comp, X_comp]
    ring
  hrho := by rw [rBN_natDegree, qBN_natDegree]
  hr_deg_pos := by rw [rBN_natDegree]; omega
  hq_not_const_sq := by
    intro c g hq
    have h0 : qBN.eval 0 = c * (g.eval 0) ^ 2 := by
      rw [hq]; simp
    have hm1 : qBN.eval (-1) = c * (g.eval (-1)) ^ 2 := by
      rw [hq]; simp
    have hq0 : qBN.eval 0 = 1 := by unfold qBN; simp
    have hqm1 : qBN.eval (-1) = 19 := by unfold qBN; simp; norm_num
    rw [hq0] at h0
    rw [hqm1] at hm1
    have hg0 : g.eval 0 ≠ 0 := by intro h; rw [h] at h0; norm_num at h0
    have hsq19 : (g.eval (-1) / g.eval 0) ^ 2 = 19 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hg0)]
      have hc : c ≠ 0 := by intro h; rw [h] at h0; norm_num at h0
      nlinarith
    exact not_sq_of_prime 19 (by decide) (g.eval (-1) / g.eval 0) (by norm_num; exact hsq19)

end BarretoNaehrigUniqueness
