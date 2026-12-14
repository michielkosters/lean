module

public import EffectiveRoth.RadicalBound

/-!
# Effective Roth Theorem (#178) from Effective `abc`

Given OpenAI's Effective `abc` bound (`OAI.NumberTheory.ABC.Effective.explicit_abc_bound`),
we construct an explicit bound `effectiveRothBound (f : Polynomial ℤ) (L U ε : ℚ) : ℕ`
and prove that for every real algebraic number `α` vanishing at `f` (with `2 ≤ f.natDegree`
and `L ≤ α ≤ U`) and every positive rational `ε > 0`, every reduced rational `p / q`
(`q ≥ 1`, `Nat.Coprime p.natAbs q`) satisfying `|α - p / q| < q ^ (-2 - ε)` satisfies
`q ≤ effectiveRothBound f L U ε`.
-/

@[expose] public section

noncomputable section

namespace EffectiveRoth

open Polynomial Belyi RadicalBound

/-! ## Helper lemmas for polynomial evaluation coercions -/

private lemma aeval_real_to_complex (f : Polynomial ℤ) (x : ℝ) :
    aeval (x : ℂ) f = ((aeval x f : ℝ) : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma aeval_int_map_rat (f : Polynomial ℤ) (z : ℂ) :
    aeval z (f.map (Int.castRingHom ℚ)) = aeval z f := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma radical_dvd_of_dvd {a b : ℕ} (hb : 0 < b) (h : a ∣ b) :
    radical a ≤ radical b := by
  have hsub : a.primeFactors ⊆ b.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans h, hb.ne'⟩
  have hdvd : radical a ∣ radical b :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  exact Nat.le_of_dvd (radical_pos b) hdvd

/-! ## Elementary polynomial Lipschitz bound (no calculus required) -/

/-- Explicit Lipschitz constant for an integer polynomial `R` on `[-|B|-1, |B|+1]`. -/
def polyLipschitz (R : Polynomial ℤ) (B : ℚ) : ℚ :=
  (∑ i ∈ Finset.range (R.natDegree + 1),
    ((R.coeff i).natAbs : ℚ) * (i : ℚ) * (|B| + 1) ^ (i - 1)) + 1

lemma one_le_polyLipschitz (R : Polynomial ℤ) (B : ℚ) : (1 : ℚ) ≤ polyLipschitz R B := by
  unfold polyLipschitz
  have hsum : (0 : ℚ) ≤ ∑ i ∈ Finset.range (R.natDegree + 1),
      ((R.coeff i).natAbs : ℚ) * (i : ℚ) * (|B| + 1) ^ (i - 1) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  linarith

lemma polyLipschitz_pos (R : Polynomial ℤ) (B : ℚ) : (0 : ℝ) < (polyLipschitz R B : ℝ) := by
  have h1 : (1 : ℝ) ≤ (polyLipschitz R B : ℝ) := by exact_mod_cast one_le_polyLipschitz R B
  linarith

lemma abs_pow_sub_pow_le {t α M : ℝ} (hM : 0 ≤ M) (ht : |t| ≤ M) (hα : |α| ≤ M) (i : ℕ) :
    |t ^ i - α ^ i| ≤ (i : ℝ) * M ^ (i - 1) * |t - α| := by
  cases i with
  | zero => simp
  | succ k =>
    have hgeom : t ^ (k + 1) - α ^ (k + 1) =
        (t - α) * ∑ j ∈ Finset.range (k + 1), t ^ j * α ^ (k - j) := by
      have h := geom_sum₂_mul t α (k + 1)
      simp only [Nat.add_sub_cancel] at h
      rw [mul_comm] at h
      exact h.symm
    rw [hgeom, abs_mul, mul_comm |t - α|]
    gcongr
    calc |∑ j ∈ Finset.range (k + 1), t ^ j * α ^ (k - j)|
        ≤ ∑ j ∈ Finset.range (k + 1), |t ^ j * α ^ (k - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), M ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [abs_mul, abs_pow, abs_pow]
          calc |t| ^ j * |α| ^ (k - j)
              ≤ M ^ j * M ^ (k - j) := by gcongr
            _ = M ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp

lemma abs_aeval_le_polyLipschitz {R : Polynomial ℤ} {α t : ℝ} {B : ℚ}
    (hRα : aeval α R = 0) (hα : |α| ≤ (|B| : ℝ)) (ht : |t - α| ≤ 1) :
    |aeval t R| ≤ (polyLipschitz R B : ℝ) * |t - α| := by
  have hM : (0 : ℝ) ≤ (|B| : ℝ) + 1 := by positivity
  have hαM : |α| ≤ (|B| : ℝ) + 1 := by linarith
  have htM : |t| ≤ (|B| : ℝ) + 1 := by
    have := abs_add_le (t - α) α
    have heq : t - α + α = t := by ring
    rw [heq] at this
    linarith
  have hsub : aeval t R = aeval t R - aeval α R := by rw [hRα, sub_zero]
  rw [hsub, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  simp only [zsmul_eq_mul]
  calc |∑ i ∈ Finset.range (R.natDegree + 1),
        ((R.coeff i : ℝ) * t ^ i - (R.coeff i : ℝ) * α ^ i)|
      ≤ ∑ i ∈ Finset.range (R.natDegree + 1),
          |(R.coeff i : ℝ) * (t ^ i - α ^ i)| := by
        calc _ ≤ ∑ i ∈ Finset.range (R.natDegree + 1),
              |(R.coeff i : ℝ) * t ^ i - (R.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by apply Finset.sum_congr rfl; intro i _; ring_nf
    _ ≤ ∑ i ∈ Finset.range (R.natDegree + 1),
          ((R.coeff i).natAbs : ℝ) * ((i : ℝ) * ((|B| : ℝ) + 1) ^ (i - 1) * |t - α|) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        gcongr
        exact abs_pow_sub_pow_le hM htM hαM i
    _ = (∑ i ∈ Finset.range (R.natDegree + 1),
          ((R.coeff i).natAbs : ℝ) * (i : ℝ) * ((|B| : ℝ) + 1) ^ (i - 1)) * |t - α| := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; ring
    _ ≤ (polyLipschitz R B : ℝ) * |t - α| := by
        have hsum_le : (∑ i ∈ Finset.range (R.natDegree + 1),
            ((R.coeff i).natAbs : ℝ) * (i : ℝ) * ((|B| : ℝ) + 1) ^ (i - 1)) ≤
            (polyLipschitz R B : ℝ) := by
          unfold polyLipschitz
          push_cast
          linarith
        gcongr

/-! ## GCD bound for `homog A N p q` and `q^N` -/

lemma gcd_homog_pow_dvd_lc_pow (A : Polynomial ℤ) (hA : A ≠ 0) (hN : 1 ≤ A.natDegree)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    Nat.gcd (homog A A.natDegree p q).natAbs (q ^ A.natDegree) ∣
      A.leadingCoeff.natAbs ^ A.natDegree := by
  set N := A.natDegree
  set d := Nat.gcd (homog A N p q).natAbs (q ^ N)
  have hlc_pos : 0 < A.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA)
  have hlc_pow_pos : 0 < A.leadingCoeff.natAbs ^ N := pow_pos hlc_pos N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (pow_pos hq N)
  rw [← Nat.factorization_le_iff_dvd hd_pos.ne' hlc_pow_pos.ne']
  intro ℓ
  by_cases hℓ : ℓ.Prime
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    set v := A.leadingCoeff.natAbs.factorization ℓ
    by_cases hq_le : q.factorization ℓ ≤ v
    · have hd_le_qN : d.factorization ℓ ≤ (q ^ N).factorization ℓ :=
        (Nat.factorization_le_iff_dvd hd_pos.ne' (pow_pos hq N).ne').mpr (Nat.gcd_dvd_right _ _) ℓ
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hd_le_qN
      exact hd_le_qN.trans (Nat.mul_le_mul_left N hq_le)
    · push Not at hq_le
      have hℓq : ℓ ^ (v + 1) ∣ q :=
        (hℓ.pow_dvd_iff_le_factorization hq.ne').mpr hq_le
      have hℓ_dvd_q : ℓ ∣ q := (dvd_pow_self ℓ (Nat.succ_ne_zero v)).trans hℓq
      have hℓ_not_p : ¬ ℓ ∣ p.natAbs := by
        intro hℓp
        have := Nat.dvd_gcd hℓp hℓ_dvd_q
        rw [hcop.gcd_eq_one] at this
        exact hℓ.not_dvd_one this
      have hℓ_not_lc : ¬ ℓ ^ (v + 1) ∣ A.leadingCoeff.natAbs := by
        rw [hℓ.pow_dvd_iff_le_factorization hlc_pos.ne']
        omega
      have hℓ_not_lead : ¬ ℓ ^ (v + 1) ∣ A.leadingCoeff.natAbs * p.natAbs ^ N := by
        intro hdvd
        have hcop_pow : Nat.Coprime (ℓ ^ (v + 1)) (p.natAbs ^ N) :=
          ((hℓ.coprime_iff_not_dvd.mpr hℓ_not_p).pow_left (v + 1)).pow_right N
        exact hℓ_not_lc (hcop_pow.dvd_of_dvd_mul_right hdvd)
      have hℓ_not_homog : ¬ ℓ ^ (v + 1) ∣ (homog A N p q).natAbs := by
        intro hdvd_abs
        have hdvd_int : ((ℓ ^ (v + 1) : ℕ) : ℤ) ∣ homog A N p q := Int.natCast_dvd.mpr hdvd_abs
        have hsplit : homog A N p q =
            A.leadingCoeff * p ^ N +
            ∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i) := by
          unfold homog
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
          rfl
        have hdvd_sum : ((ℓ ^ (v + 1) : ℕ) : ℤ) ∣
            ∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i) := by
          apply Finset.dvd_sum
          intro i hi
          have hid : i < N := Finset.mem_range.mp hi
          have hpos : 0 < N - i := by omega
          have hq_int : ((ℓ ^ (v + 1) : ℕ) : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hℓq
          exact dvd_mul_of_dvd_right (hq_int.trans (dvd_pow_self (q : ℤ) hpos.ne')) _
        have hdvd_lead_int : ((ℓ ^ (v + 1) : ℕ) : ℤ) ∣ A.leadingCoeff * p ^ N := by
          have : A.leadingCoeff * p ^ N =
              homog A N p q - ∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i) := by
            linarith
          rw [this]
          exact dvd_sub hdvd_int hdvd_sum
        have hdvd_lead_nat : ℓ ^ (v + 1) ∣ A.leadingCoeff.natAbs * p.natAbs ^ N := by
          rw [← Int.natAbs_pow, ← Int.natAbs_mul]
          exact Int.natCast_dvd.mp hdvd_lead_int
        exact hℓ_not_lead hdvd_lead_nat
      have hd_le_v : d.factorization ℓ ≤ v := by
        by_contra hgt
        push Not at hgt
        have : ℓ ^ (v + 1) ∣ d := (hℓ.pow_dvd_iff_le_factorization hd_pos.ne').mpr hgt
        exact hℓ_not_homog (this.trans (Nat.gcd_dvd_left _ _))
      exact hd_le_v.trans (Nat.le_mul_of_pos_left v (by omega))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hℓ]

/-! ## Signed integer `abc` wrapper -/

lemma abc_signed_bound (hABC : OAI.ExplicitABCBound) {δ : ℝ} (hδ : 0 < δ)
    {x y : ℤ} {z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z) (hsum : x + y = (z : ℤ)) :
    ((z : ℝ) / ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℝ)) ≤
      (OAI.cutoff δ : ℝ) * (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + δ) := by
  set g := Nat.gcd x.natAbs y.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hx)
  have hgx : g ∣ x.natAbs := Nat.gcd_dvd_left _ _
  have hgy : g ∣ y.natAbs := Nat.gcd_dvd_right _ _
  have hgz : g ∣ z := by
    have hx' : (g : ℤ) ∣ x := Int.natCast_dvd.mpr hgx
    have hy' : (g : ℤ) ∣ y := Int.natCast_dvd.mpr hgy
    have := dvd_add hx' hy'
    rw [hsum] at this
    exact Int.natCast_dvd_natCast.mp this
  set a := x.natAbs / g
  set b := y.natAbs / g
  set c := z / g
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hgx) hg_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hy) hgy) hg_pos
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hz hgz) hg_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrad_le : (radical (a * b * c) : ℝ) ≤ (radical (x.natAbs * y.natAbs * z) : ℝ) := by
    exact_mod_cast radical_dvd_of_dvd
      (mul_pos (mul_pos (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)) hz)
      (mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgx) (Nat.div_dvd_of_dvd hgy))
        (Nat.div_dvd_of_dvd hgz))
  have hzc : (z : ℝ) / (g : ℝ) = (c : ℝ) := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hg_pos.ne')]
    exact_mod_cast (Nat.div_mul_cancel hgz).symm
  rw [hzc]
  have h1δ : (0 : ℝ) ≤ 1 + δ := by linarith
  have hpow_le : (radical (a * b * c) : ℝ) ^ (1 + δ) ≤
      (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + δ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le h1δ
  have hmul_c : (OAI.cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) ≤
      (OAI.cutoff δ : ℝ) * (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + δ) := by
    gcongr
  have hga : g * a = x.natAbs := Nat.mul_div_cancel' hgx
  have hgb : g * b = y.natAbs := Nat.mul_div_cancel' hgy
  have hgc : g * c = z := Nat.mul_div_cancel' hgz
  by_cases hx0 : 0 < x
  · by_cases hy0 : 0 < y
    · have habc : a + b = c := by
        have : g * (a + b) = g * c := by
          rw [mul_add, hga, hgb, hgc]
          zify
          rw [abs_of_pos hx0, abs_of_pos hy0, hsum]
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
      exact (hABC δ hδ a b c ha_pos hb_pos habc hcop).trans hmul_c
    · have hy_neg : y < 0 := lt_of_le_of_ne (not_lt.mp hy0) hy
      have hbca : b + c = a := by
        have : g * (b + c) = g * a := by
          rw [mul_add, hgb, hgc, hga]
          zify
          rw [abs_of_pos hx0, abs_of_neg hy_neg]
          linarith
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
      have hcop_bc : Nat.Coprime b c := by
        have : Nat.Coprime b (b + c) := hbca ▸ hcop.symm
        simpa [Nat.coprime_self_add_right] using this
      have hca : (c : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : c ≤ a)
      have habc := hABC δ hδ b c a hb_pos hc_pos hbca hcop_bc
      have hcomm : b * c * a = a * b * c := by ring
      rw [hcomm] at habc
      exact hca.trans (habc.trans hmul_c)
  · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hx
    have hy0 : 0 < y := by linarith
    have hacb : a + c = b := by
      have : g * (a + c) = g * b := by
        rw [mul_add, hga, hgc, hgb]
        zify
        rw [abs_of_neg hx_neg, abs_of_pos hy0]
        linarith
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    have hcop_ac : Nat.Coprime a c := by
      have : Nat.Coprime a (a + c) := hacb ▸ hcop
      simpa [Nat.coprime_self_add_right] using this
    have hcb : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : c ≤ b)
    have habc := hABC δ hδ a c b ha_pos hc_pos hacb hcop_ac
    have hcomm : a * c * b = a * b * c := by ring
    rw [hcomm] at habc
    exact hcb.trans (habc.trans hmul_c)

/-! ## Final exponent cancellation helper -/

private lemma roth_exponent_finish {q N K_nat : ℕ} {ε' : ℚ} {C_rad K_abc : ℝ}
    (hq1 : 1 ≤ q) (hN2 : 2 ≤ N) (hε'_pos : (0 : ℚ) < ε') (hε'_le_1 : ε' ≤ 1)
    (hC_rad : (1 : ℝ) ≤ C_rad) (hK_abc : 0 ≤ K_abc)
    (hK_le : K_abc * C_rad ^ 2 ≤ (K_nat : ℝ))
    (hqN : (q : ℝ) ^ N ≤ K_abc * (C_rad * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ))) ^
      (1 + ((ε' : ℝ) / (2 * (N : ℝ))))) :
    q ≤ K_nat ^ ⌈(2 : ℚ) / ε'⌉₊ := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε'R_pos : (0 : ℝ) < (ε' : ℝ) := by exact_mod_cast hε'_pos
  have hε'R_le1 : (ε' : ℝ) ≤ 1 := by exact_mod_cast hε'_le_1
  set δR : ℝ := (ε' : ℝ) / (2 * (N : ℝ))
  have hδ_pos : 0 < δR := div_pos hε'R_pos (by positivity)
  have hδ_le1 : δR ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hC_pow : C_rad ^ (1 + δR) ≤ C_rad ^ 2 := by
    rw [← Real.rpow_natCast C_rad 2]
    exact Real.rpow_le_rpow_of_exponent_le hC_rad (by push_cast; linarith)
  have hexp_le : ((N : ℝ) - (ε' : ℝ)) * (1 + δR) ≤ (N : ℝ) - (ε' : ℝ) / 2 := by
    have hsq : 0 ≤ (ε' : ℝ) ^ 2 / (2 * (N : ℝ)) := by positivity
    have hcalc : ((N : ℝ) - (ε' : ℝ)) * (1 + (ε' : ℝ) / (2 * (N : ℝ))) =
        (N : ℝ) - (ε' : ℝ) / 2 - (ε' : ℝ) ^ 2 / (2 * (N : ℝ)) := by
      field_simp; ring
    linarith
  have hqN_bound : (q : ℝ) ^ (N : ℝ) ≤ (K_nat : ℝ) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ) / 2) := by
    rw [Real.rpow_natCast]
    calc (q : ℝ) ^ N
        ≤ K_abc * (C_rad * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ))) ^ (1 + δR) := hqN
      _ = K_abc * (C_rad ^ (1 + δR) * ((q : ℝ) ^ ((N : ℝ) - (ε' : ℝ))) ^ (1 + δR)) := by
          rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hqR_pos.le _)]
      _ = K_abc * (C_rad ^ (1 + δR) * (q : ℝ) ^ (((N : ℝ) - (ε' : ℝ)) * (1 + δR))) := by
          rw [← Real.rpow_mul hqR_pos.le]
      _ ≤ K_abc * (C_rad ^ 2 * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ) / 2)) := by
          gcongr
      _ = (K_abc * C_rad ^ 2) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ) / 2) := by ring
      _ ≤ (K_nat : ℝ) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ) / 2) := by gcongr
  have hq_eps : (q : ℝ) ^ ((ε' : ℝ) / 2) ≤ (K_nat : ℝ) := by
    have hsplit : (q : ℝ) ^ (N : ℝ) =
        (q : ℝ) ^ ((ε' : ℝ) / 2) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ) / 2) := by
      rw [← Real.rpow_add hqR_pos]
      congr 1; ring
    rw [hsplit] at hqN_bound
    exact le_of_mul_le_mul_right hqN_bound (Real.rpow_pos_of_pos hqR_pos _)
  set k_exp := ⌈(2 : ℚ) / ε'⌉₊
  have hk_pos : 0 < k_exp := Nat.ceil_pos.mpr (div_pos (by norm_num) hε'_pos)
  have hinv_le : (1 : ℝ) / (k_exp : ℝ) ≤ (ε' : ℝ) / 2 := by
    have hk_ge : (2 : ℚ) / ε' ≤ (k_exp : ℚ) := Nat.le_ceil _
    have hk_geR : (2 : ℝ) / (ε' : ℝ) ≤ (k_exp : ℝ) := by exact_mod_cast hk_ge
    have hkR : (0 : ℝ) < (k_exp : ℝ) := Nat.cast_pos.mpr hk_pos
    rw [div_le_div_iff₀ hkR (by norm_num)]
    have := (div_le_iff₀ hε'R_pos).mp hk_geR
    linarith
  have h1 : (q : ℝ) ^ ((1 : ℝ) / (k_exp : ℝ)) ≤ (K_nat : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hqR_ge1 hinv_le).trans hq_eps
  have h2 : ((q : ℝ) ^ ((1 : ℝ) / (k_exp : ℝ))) ^ k_exp ≤ (K_nat : ℝ) ^ k_exp :=
    pow_le_pow_left₀ (Real.rpow_nonneg hqR_pos.le _) h1 k_exp
  have h3 : ((q : ℝ) ^ ((1 : ℝ) / (k_exp : ℝ))) ^ k_exp = (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqR_pos.le]
    have hk0 : (k_exp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [one_div_mul_cancel hk0, Real.rpow_one]
  rw [h3] at h2
  exact_mod_cast h2

/-! ## Explicit Effective Roth Bound and Main Theorem (#178) -/

/-- Explicit integer denominator bound `Q = effectiveRothBound f L U ε` for Roth's theorem. -/
def effectiveRothBound (f : Polynomial ℤ) (L U ε : ℚ) : ℕ :=
  let P := belyiPolyQ f
  let N := P.natDegree
  let C₀ := clearDenomNat P
  let A := clearDenomPoly P
  let R_Q := sqfreePartQ P
  let R₀ := clearDenomPoly R_Q
  let Q_poly := P * (1 - P)
  let K_Q := (R_Q ^ (2 * N)) / Q_poly
  let D_K := clearDenomNat K_Q
  let B_int := max |L| |U|
  let M₁ := polyLipschitz R₀ B_int
  let ε' := min ε 1
  let δ : ℚ := ε' / (2 * (N : ℚ))
  let K_nat : ℕ := ⌈(((A.leadingCoeff.natAbs ^ N : ℕ) : ℚ) * (cutoffQ δ : ℚ) *
      ((C₀ : ℚ) * (D_K : ℚ) * M₁) ^ 2)⌉₊ + 1
  let k_exp : ℕ := ⌈(2 : ℚ) / ε'⌉₊
  max (max A.leadingCoeff.natAbs 1) (K_nat ^ k_exp)

lemma effectiveRothBound_pos (f : Polynomial ℤ) (L U ε : ℚ) :
    1 ≤ effectiveRothBound f L U ε := by
  unfold effectiveRothBound
  exact le_trans (le_max_right _ _) (le_max_left _ _)

/-- **Top 500 `#178` — Effective Roth Theorem** (from OpenAI's Effective `abc` Theorem).

Given an integer polynomial `f` of degree `≥ 2`, a real root `α` in `[L, U]`, and a
positive rational `ε > 0`, every reduced rational `p / q` (`q ≥ 1`, `gcd(|p|, q) = 1`)
satisfying `|α - p / q| < q ^ (-2 - ε)` satisfies `q ≤ effectiveRothBound f L U ε`.
-/
theorem effective_roth_theorem
    (hABC : OAI.ExplicitABCBound)
    (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (α : ℝ) (hα_root : aeval α f = 0)
    (L U : ℚ) (hL : (L : ℝ) ≤ α) (hU : α ≤ (U : ℝ))
    (ε : ℚ) (hε : 0 < ε) :
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(2 : ℝ) - (ε : ℝ)) →
      q ≤ effectiveRothBound f L U ε := by
  intro p q hq1 hcop happrox
  set P := belyiPolyQ f
  set N := P.natDegree
  set C₀ := clearDenomNat P
  set A := clearDenomPoly P
  set B := C (C₀ : ℤ) - A
  set R_Q := sqfreePartQ P
  set R₀ := clearDenomPoly R_Q
  set Q_poly := P * (1 - P)
  set K_Q := (R_Q ^ (2 * N)) / Q_poly
  set D_K := clearDenomNat K_Q
  set K_Z := clearDenomPoly K_Q
  set D_0 := clearDenomNat R_Q
  set B_int := max |L| |U|
  set M₁ := polyLipschitz R₀ B_int
  set ε' := min ε 1
  set δ : ℚ := ε' / (2 * (N : ℚ))
  set K_nat : ℕ := ⌈(((A.leadingCoeff.natAbs ^ N : ℕ) : ℚ) * (cutoffQ δ : ℚ) *
      ((C₀ : ℚ) * (D_K : ℚ) * M₁) ^ 2)⌉₊ + 1
  set k_exp : ℕ := ⌈(2 : ℚ) / ε'⌉₊
  -- Short-circuit if `q ≤ max A.leadingCoeff.natAbs 1`
  by_cases hq_small : q ≤ max A.leadingCoeff.natAbs 1
  · exact hq_small.trans (le_max_left _ _)
  push Not at hq_small
  have hq_gt_lc : A.leadingCoeff.natAbs < q := lt_of_le_of_lt (le_max_left _ _) hq_small
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  -- Extract Belyi properties of `P`
  have hBelyi := belyiPolyQ_spec f hf
  dsimp only at hBelyi
  obtain ⟨hN2, hP_root, hP_crit⟩ := hBelyi
  change 2 ≤ N at hN2
  have hC₀_pos : 0 < C₀ := clearDenomNat_pos P
  have hD_K_pos : 0 < D_K := clearDenomNat_pos K_Q
  have hD_0_pos : 0 < D_0 := clearDenomNat_pos R_Q
  have hA_deg : A.natDegree = N := clearDenomPoly_natDegree P
  have hA_ne : A ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hA_deg; omega
  have hB_deg : B.natDegree = N := by
    have hC_lt : (C (C₀ : ℤ)).natDegree < (-A).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_neg, hA_deg]; omega
    rw [show B = C (C₀ : ℤ) + (-A) from sub_eq_add_neg _ _,
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hC_lt, Polynomial.natDegree_neg, hA_deg]
  have hB_ne : B ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hB_deg; omega
  have hB_lc : B.leadingCoeff.natAbs = A.leadingCoeff.natAbs := by
    have hC_lt : (C (C₀ : ℤ)).natDegree < (-A).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_neg, hA_deg]; omega
    rw [show B = C (C₀ : ℤ) + (-A) from sub_eq_add_neg _ _,
      Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hC_lt),
      Polynomial.leadingCoeff_neg, Int.natAbs_neg]
  -- Extract squarefree radical properties of `R_Q` and `R₀`
  have hSq := sqfreePartQ_spec hN2 hP_crit
  dsimp only at hSq
  obtain ⟨hRQ_deg, hRQ_ne, hRQ_root, hQdvd⟩ := hSq
  change R_Q.natDegree ≤ N + 1 at hRQ_deg
  change R_Q ≠ 0 at hRQ_ne
  change Q_poly ∣ R_Q ^ (2 * N) at hQdvd
  have hR₀_deg : R₀.natDegree ≤ N + 1 := by
    rw [clearDenomPoly_natDegree]; exact hRQ_deg
  have hαC_root : aeval (α : ℂ) f = 0 := by
    rw [aeval_real_to_complex, hα_root, Complex.ofReal_zero]
  have hR₀_root : aeval α R₀ = 0 := by
    have hR_Q_α : aeval (α : ℂ) R_Q = 0 := hRQ_root (α : ℂ) (hP_root (α : ℂ) hαC_root)
    have hR₀_C : aeval (α : ℂ) R₀ = 0 := by
      rw [← aeval_int_map_rat, clearDenomPoly_map, map_mul, hR_Q_α, mul_zero]
    rw [aeval_real_to_complex] at hR₀_C
    exact Complex.ofReal_eq_zero.mp hR₀_C
  -- Nonvanishing of `homog A N p q` and `homog B N p q`
  have hAx_ne : homog A N p q ≠ 0 := by
    rw [← hA_deg]; exact homog_ne_zero_of_lt_q A hA_ne p hcop hq_gt_lc
  have hBx_ne : homog B N p q ≠ 0 := by
    rw [← hB_deg]; exact homog_ne_zero_of_lt_q B hB_ne p hcop (hB_lc ▸ hq_gt_lc)
  -- Sum identity: `homog A N p q + homog B N p q = C₀ * q^N`
  set x := homog A N p q
  set y := homog B N p q
  set z := C₀ * q ^ N
  set g := Nat.gcd x.natAbs y.natAbs
  have hz_pos : 0 < z := mul_pos hC₀_pos (pow_pos hq_pos N)
  have hsum : x + y = (z : ℤ) := by
    show homog A N p q + homog B N p q = ((C₀ * q ^ N : ℕ) : ℤ)
    rw [← homog_add, show A + B = C (C₀ : ℤ) by simp [B], homog_C]
    push_cast; rfl
  -- Bound `g ≤ C₀ * A.leadingCoeff.natAbs ^ N`
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hAx_ne)
  have hlc_pos : 0 < A.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
  have hg_le : g ≤ C₀ * A.leadingCoeff.natAbs ^ N := by
    have hgx : g ∣ x.natAbs := Nat.gcd_dvd_left _ _
    have hgy : g ∣ y.natAbs := Nat.gcd_dvd_right _ _
    have hgz : g ∣ C₀ * q ^ N := by
      have := dvd_add (Int.natCast_dvd.mpr hgx) (Int.natCast_dvd.mpr hgy)
      rw [hsum] at this
      exact Int.natCast_dvd_natCast.mp this
    have hg_dvd_mul_gcd : g ∣ C₀ * Nat.gcd g (q ^ N) := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd (dvd_mul_left g C₀) hgz
    have hgcd_dvd : Nat.gcd g (q ^ N) ∣ A.leadingCoeff.natAbs ^ N := by
      have h1 : Nat.gcd g (q ^ N) ∣ Nat.gcd x.natAbs (q ^ N) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hgx) (Nat.gcd_dvd_right _ _)
      have hA1 : 1 ≤ A.natDegree := by omega
      have h2 := gcd_homog_pow_dvd_lc_pow A hA_ne hA1 p hq_pos hcop
      rw [hA_deg] at h2
      exact h1.trans h2
    exact Nat.le_of_dvd (mul_pos hC₀_pos (pow_pos hlc_pos N))
      (hg_dvd_mul_gcd.trans (mul_dvd_mul_left C₀ hgcd_dvd))
  -- Polynomial divisibility identity in `ℤ[X]` giving the radical bound
  have hQ_deg : Q_poly.natDegree = 2 * N := Q_natDegree hN2
  have hQ_ne : Q_poly ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hQ_deg; omega
  have hKQ_mul : Q_poly * K_Q = R_Q ^ (2 * N) :=
    EuclideanDomain.mul_div_cancel' hQ_ne hQdvd
  have hKZ_deg : K_Z.natDegree ≤ 2 * N * N := by
    rw [clearDenomPoly_natDegree]
    have hdeg_eq : (Q_poly * K_Q).natDegree = (R_Q ^ (2 * N)).natDegree :=
      congr_arg Polynomial.natDegree hKQ_mul
    have hKQ_ne : K_Q ≠ 0 := by
      intro h; rw [h, mul_zero] at hKQ_mul
      exact pow_ne_zero (2 * N) hRQ_ne hKQ_mul.symm
    rw [Polynomial.natDegree_mul hQ_ne hKQ_ne, hQ_deg] at hdeg_eq
    have hRpow_le : (R_Q ^ (2 * N)).natDegree ≤ 2 * N * (N + 1) :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (2 * N) hRQ_deg)
    have hmul_id : 2 * N * (N + 1) = 2 * N + 2 * N * N := by ring
    omega
  have hpoly_id : C ((C₀ ^ 2 * D_K : ℕ) : ℤ) * R₀ ^ (2 * N) =
      C ((D_0 ^ (2 * N) : ℕ) : ℤ) * (A * B) * K_Z := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hA_map : A.map (Int.castRingHom ℚ) = C (C₀ : ℚ) * P := clearDenomPoly_map P
    have hB_map : B.map (Int.castRingHom ℚ) = C (C₀ : ℚ) * (1 - P) := by
      simp [B, hA_map, mul_sub]
    have hR₀_map : R₀.map (Int.castRingHom ℚ) = C (D_0 : ℚ) * R_Q := clearDenomPoly_map R_Q
    have hKZ_map : K_Z.map (Int.castRingHom ℚ) = C (D_K : ℚ) * K_Q := clearDenomPoly_map K_Q
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom,
      hA_map, hB_map, hR₀_map, hKZ_map]
    push_cast
    rw [mul_pow, ← map_pow, ← hKQ_mul]
    simp only [Q_poly, map_mul, map_pow]
    ring
  -- Homogenize `hpoly_id` at `(p, q)` of degree `2 * N * (N + 1)`
  have hhomog_id : ((C₀ ^ 2 * D_K : ℕ) : ℤ) * (homog R₀ (N + 1) p q) ^ (2 * N) =
      ((D_0 ^ (2 * N) : ℕ) : ℤ) * x * y * homog K_Z (2 * N * N) p q := by
    have hdeg_Rpow : (R₀ ^ (2 * N)).natDegree ≤ 2 * N * (N + 1) :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (2 * N) hR₀_deg)
    have hdeg_AB : (A * B).natDegree ≤ N + N :=
      (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hA_deg.le hB_deg.le)
    have hdeg_sum : N + N + 2 * N * N = 2 * N * (N + 1) := by ring
    have hLHS : homog (C ((C₀ ^ 2 * D_K : ℕ) : ℤ) * R₀ ^ (2 * N)) (2 * N * (N + 1)) p q =
        ((C₀ ^ 2 * D_K : ℕ) : ℤ) * (homog R₀ (N + 1) p q) ^ (2 * N) := by
      have := homog_mul (C ((C₀ ^ 2 * D_K : ℕ) : ℤ)) (R₀ ^ (2 * N))
        (Polynomial.natDegree_C _).le hdeg_Rpow p hq_pos
      rw [zero_add, homog_C, pow_zero, mul_one, homog_pow R₀ hR₀_deg (2 * N) p hq_pos] at this
      exact this
    have hRHS : homog (C ((D_0 ^ (2 * N) : ℕ) : ℤ) * (A * B) * K_Z) (2 * N * (N + 1)) p q =
        ((D_0 ^ (2 * N) : ℕ) : ℤ) * x * y * homog K_Z (2 * N * N) p q := by
      have hdeg_CAB : (C ((D_0 ^ (2 * N) : ℕ) : ℤ) * (A * B)).natDegree ≤ N + N := by
        calc (C ((D_0 ^ (2 * N) : ℕ) : ℤ) * (A * B)).natDegree
            ≤ (C ((D_0 ^ (2 * N) : ℕ) : ℤ)).natDegree + (A * B).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 0 + (N + N) := Nat.add_le_add (Polynomial.natDegree_C _).le hdeg_AB
          _ = N + N := zero_add _
      have h1 := homog_mul (C ((D_0 ^ (2 * N) : ℕ) : ℤ) * (A * B)) K_Z hdeg_CAB hKZ_deg p hq_pos
      have h2 := homog_mul (C ((D_0 ^ (2 * N) : ℕ) : ℤ)) (A * B)
        (Polynomial.natDegree_C _).le hdeg_AB p hq_pos
      have h3 := homog_mul A B hA_deg.le hB_deg.le p hq_pos
      rw [hdeg_sum] at h1
      rw [zero_add, homog_C, pow_zero, mul_one, h3] at h2
      rw [h1, h2]
      ring
    rw [← hLHS, ← hRHS, hpoly_id]
  -- Nonvanishing of `homog R₀ (N + 1) p q`
  have hR₀x_ne : homog R₀ (N + 1) p q ≠ 0 := by
    intro h0
    have hR₀_eval : aeval ((p : ℝ) / (q : ℝ)) R₀ = 0 := by
      have hcast := homog_cast_real R₀ hR₀_deg p hq_pos
      rw [h0, Int.cast_zero] at hcast
      exact (mul_eq_zero.mp hcast.symm).resolve_left (pow_ne_zero _ hqR_pos.ne')
    have hR₀_C : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) R₀ = 0 := by
      rw [aeval_real_to_complex, hR₀_eval, Complex.ofReal_zero]
    have hQ_eval : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) Q_poly = 0 := by
      have hRQ_eval : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) R_Q = 0 := by
        have h1 : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) (C (D_0 : ℚ) * R_Q) = 0 := by
          rw [← clearDenomPoly_map R_Q, aeval_int_map_rat]
          exact hR₀_C
        rw [map_mul, aeval_C] at h1
        exact (mul_eq_zero.mp h1).resolve_left
          (Rat.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_0_pos.ne'))
      have hG := EuclideanDomain.mul_div_cancel'
        (show EuclideanDomain.gcd Q_poly Q_poly.derivative ≠ 0 by
          intro hg0
          have := EuclideanDomain.gcd_dvd_left Q_poly Q_poly.derivative
          rw [hg0, zero_dvd_iff] at this
          exact hQ_ne this)
        (EuclideanDomain.gcd_dvd_left Q_poly Q_poly.derivative)
      have hmul0 : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)
          (EuclideanDomain.gcd Q_poly Q_poly.derivative *
            (Q_poly / EuclideanDomain.gcd Q_poly Q_poly.derivative)) = 0 := by
        rw [map_mul]
        exact mul_eq_zero_of_right _ hRQ_eval
      rwa [hG] at hmul0
    have hAB_eval : aeval ((p : ℝ) / (q : ℝ)) A = 0 ∨ aeval ((p : ℝ) / (q : ℝ)) B = 0 := by
      have hAB_C : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) (A * B) = 0 := by
        rw [← aeval_int_map_rat, Polynomial.map_mul, clearDenomPoly_map P]
        have hmapB : B.map (Int.castRingHom ℚ) = C (C₀ : ℚ) * (1 - P) := by
          rw [show B = C (C₀ : ℤ) - A from rfl, Polynomial.map_sub, Polynomial.map_C,
            clearDenomPoly_map P]
          simp [C₀, mul_sub]
        rw [hmapB]
        have : C (C₀ : ℚ) * P * (C (C₀ : ℚ) * (1 - P)) = C ((C₀ : ℚ) ^ 2) * Q_poly := by
          simp [Q_poly]; ring
        rw [this, map_mul, hQ_eval, mul_zero]
      rw [map_mul, mul_eq_zero] at hAB_C
      rcases hAB_C with hA0 | hB0
      · left; rw [aeval_real_to_complex] at hA0; exact Complex.ofReal_eq_zero.mp hA0
      · right; rw [aeval_real_to_complex] at hB0; exact Complex.ofReal_eq_zero.mp hB0
    rcases hAB_eval with hA0 | hB0
    · apply hAx_ne
      have hcast := homog_cast_real A hA_deg.le p hq_pos
      rw [hA0, mul_zero] at hcast
      exact_mod_cast hcast
    · apply hBx_ne
      have hcast := homog_cast_real B hB_deg.le p hq_pos
      rw [hB0, mul_zero] at hcast
      exact_mod_cast hcast
  -- Radical bound: `radical (|x| * |y| * z) ≤ C₀ * D_K * q * |homog R₀ (N + 1) p q|`
  have hrad_bound : radical (x.natAbs * y.natAbs * z) ≤
      C₀ * D_K * q * (homog R₀ (N + 1) p q).natAbs := by
    have hrhs_pos : 0 < C₀ * D_K * q * (homog R₀ (N + 1) p q).natAbs :=
      mul_pos (mul_pos (mul_pos hC₀_pos hD_K_pos) hq_pos) (Int.natAbs_pos.mpr hR₀x_ne)
    apply radical_le_of_prime_dvd hrhs_pos
    intro ℓ hℓ hdvd
    rw [hℓ.dvd_mul] at hdvd
    rcases hdvd with hxy | hz'
    · have hdiv_lhs : ℓ ∣ (C₀ ^ 2 * D_K) * (homog R₀ (N + 1) p q).natAbs ^ (2 * N) := by
        have hnat : (C₀ ^ 2 * D_K) * (homog R₀ (N + 1) p q).natAbs ^ (2 * N) =
            (D_0 ^ (2 * N)) * (x.natAbs * y.natAbs) * (homog K_Z (2 * N * N) p q).natAbs := by
          have h := congr_arg Int.natAbs hhomog_id
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
          linarith [show D_0 ^ (2 * N) * x.natAbs * y.natAbs * (homog K_Z (2 * N * N) p q).natAbs =
              D_0 ^ (2 * N) * (x.natAbs * y.natAbs) * (homog K_Z (2 * N * N) p q).natAbs by ring]
        rw [hnat]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxy _) _
      rw [hℓ.dvd_mul] at hdiv_lhs
      rcases hdiv_lhs with hCD | hRpow
      · rw [hℓ.dvd_mul] at hCD
        rcases hCD with hC2 | hDK
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hC2) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hDK _) _) _
      · exact dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hRpow) _
    · rw [hℓ.dvd_mul] at hz'
      rcases hz' with hC0 | hqN
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hC0 _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hℓ.dvd_of_dvd_pow hqN) _) _
  -- Apply `abc_signed_bound` with `δ = ε' / (2 * N)`
  have hε'_pos : (0 : ℚ) < ε' := lt_min hε zero_lt_one
  have hε'_le_ε : ε' ≤ ε := min_le_left ε 1
  have hε'_le_1 : ε' ≤ 1 := min_le_right ε 1
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by
    have : (0 : ℚ) < δ := div_pos hε'_pos (by positivity)
    exact_mod_cast this
  have habc := abc_signed_bound hABC hδ_pos hAx_ne hBx_ne hz_pos hsum
  rw [← cutoffQ_eq_cutoff δ] at habc
  have hLHS_le : (q : ℝ) ^ N / ((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) ≤ (z : ℝ) / (g : ℝ) := by
    have hgR : (g : ℝ) ≤ (C₀ : ℝ) * ((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) := by exact_mod_cast hg_le
    have hlcR : (0 : ℝ) < ((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hlc_pos N)
    rw [div_le_div_iff₀ hlcR (Nat.cast_pos.mpr hg_pos)]
    have hzR : (z : ℝ) = (C₀ : ℝ) * (q : ℝ) ^ N := by push_cast [z]; rfl
    rw [hzR]
    nlinarith [pow_nonneg hqR_pos.le N]
  -- Lipschitz bound on `|homog R₀ (N+1) p q|`
  have happrox' : |(p : ℝ) / (q : ℝ) - α| < (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ)) := by
    rw [abs_sub_comm]
    calc |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(2 : ℝ) - (ε : ℝ)) := happrox
      _ ≤ (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hqR_ge1
        have : (ε' : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε'_le_ε
        linarith
  have happrox_le1 : |(p : ℝ) / (q : ℝ) - α| ≤ 1 := by
    have h1 : (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ)) ≤ 1 := by
      have : -(2 : ℝ) - (ε' : ℝ) ≤ 0 := by
        have : (0 : ℝ) < (ε' : ℝ) := by exact_mod_cast hε'_pos
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hqR_ge1 this
    exact happrox'.le.trans h1
  have hα_le_B : |α| ≤ (|B_int| : ℝ) := by
    have hB_nonneg : (0 : ℝ) ≤ (B_int : ℝ) := by
      exact_mod_cast le_trans (abs_nonneg L) (le_max_left _ _)
    rw [show (|B_int| : ℝ) = |(B_int : ℝ)| by exact_mod_cast rfl, abs_of_nonneg hB_nonneg, abs_le]
    have h1 : -(|L| : ℝ) ≤ (L : ℝ) := by exact_mod_cast neg_abs_le L
    have h2 : (U : ℝ) ≤ (|U| : ℝ) := by exact_mod_cast le_abs_self U
    have h3 : (|L| : ℝ) ≤ (B_int : ℝ) := by exact_mod_cast le_max_left |L| |U|
    have h4 : (|U| : ℝ) ≤ (B_int : ℝ) := by exact_mod_cast le_max_right |L| |U|
    constructor <;> linarith
  have hR₀_lip : |aeval ((p : ℝ) / (q : ℝ)) R₀| ≤ (M₁ : ℝ) * |(p : ℝ) / (q : ℝ) - α| :=
    abs_aeval_le_polyLipschitz hR₀_root hα_le_B happrox_le1
  have hhomog_R₀_bound : ((homog R₀ (N + 1) p q).natAbs : ℝ) ≤
      (M₁ : ℝ) * (q : ℝ) ^ (N + 1) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ)) := by
    have hcast := homog_cast_real R₀ hR₀_deg p hq_pos
    have habs : ((homog R₀ (N + 1) p q).natAbs : ℝ) = |(homog R₀ (N + 1) p q : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs, hcast, abs_mul, abs_of_nonneg (pow_nonneg hqR_pos.le (N + 1))]
    have hM₁_pos := polyLipschitz_pos R₀ B_int
    calc (q : ℝ) ^ (N + 1) * |aeval ((p : ℝ) / (q : ℝ)) R₀|
        ≤ (q : ℝ) ^ (N + 1) * ((M₁ : ℝ) * |(p : ℝ) / (q : ℝ) - α|) := by gcongr
      _ ≤ (q : ℝ) ^ (N + 1) * ((M₁ : ℝ) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ))) := by gcongr
      _ = (M₁ : ℝ) * (q : ℝ) ^ (N + 1) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ)) := by ring
  have hrad_real : (radical (x.natAbs * y.natAbs * z) : ℝ) ≤
      ((C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ)) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ)) := by
    have h1 : (radical (x.natAbs * y.natAbs * z) : ℝ) ≤
        (C₀ : ℝ) * (D_K : ℝ) * (q : ℝ) * ((homog R₀ (N + 1) p q).natAbs : ℝ) := by
      exact_mod_cast hrad_bound
    have hpow_combine : (q : ℝ) * ((q : ℝ) ^ (N + 1) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ))) =
        (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ)) := by
      have h1 : (q : ℝ) * ((q : ℝ) ^ (N + 1) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ))) =
          (q : ℝ) ^ (N + 2) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ)) := by ring
      rw [h1, ← Real.rpow_natCast _ (N + 2), ← Real.rpow_add hqR_pos]
      congr 1; push_cast; ring
    calc (radical (x.natAbs * y.natAbs * z) : ℝ)
        ≤ (C₀ : ℝ) * (D_K : ℝ) * (q : ℝ) * ((homog R₀ (N + 1) p q).natAbs : ℝ) := h1
      _ ≤ (C₀ : ℝ) * (D_K : ℝ) * (q : ℝ) *
            ((M₁ : ℝ) * (q : ℝ) ^ (N + 1) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ))) := by gcongr
      _ = ((C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ)) *
            ((q : ℝ) * ((q : ℝ) ^ (N + 1) * (q : ℝ) ^ (-(2 : ℝ) - (ε' : ℝ)))) := by ring
      _ = ((C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ)) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ)) := by rw [hpow_combine]
  -- Finish via `roth_exponent_finish`
  have hCDM_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ) := by
    have hC1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_pos
    have hD1 : (1 : ℝ) ≤ (D_K : ℝ) := by exact_mod_cast hD_K_pos
    have hM1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast one_le_polyLipschitz R₀ B_int
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ (C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ) := by gcongr
  have hK_abc_nonneg : (0 : ℝ) ≤ ((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (cutoffQ δ : ℝ) := by
    positivity
  have hK_le : (((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (cutoffQ δ : ℝ)) *
      ((C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ)) ^ 2 ≤ (K_nat : ℝ) := by
    have hceil : (((A.leadingCoeff.natAbs ^ N : ℕ) : ℚ) * (cutoffQ δ : ℚ) *
        ((C₀ : ℚ) * (D_K : ℚ) * M₁) ^ 2) ≤
        (⌈(((A.leadingCoeff.natAbs ^ N : ℕ) : ℚ) * (cutoffQ δ : ℚ) *
          ((C₀ : ℚ) * (D_K : ℚ) * M₁) ^ 2)⌉₊ : ℚ) := Nat.le_ceil _
    have hceilR : ((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (cutoffQ δ : ℝ) *
        ((C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ)) ^ 2 ≤
        (⌈(((A.leadingCoeff.natAbs ^ N : ℕ) : ℚ) * (cutoffQ δ : ℚ) *
          ((C₀ : ℚ) * (D_K : ℚ) * M₁) ^ 2)⌉₊ : ℝ) := by exact_mod_cast hceil
    have hK_eq : (K_nat : ℝ) =
        (⌈(((A.leadingCoeff.natAbs ^ N : ℕ) : ℚ) * (cutoffQ δ : ℚ) *
          ((C₀ : ℚ) * (D_K : ℚ) * M₁) ^ 2)⌉₊ : ℝ) + 1 := by
      unfold K_nat; push_cast; rfl
    linarith
  have hqN_ineq : (q : ℝ) ^ N ≤ (((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (cutoffQ δ : ℝ)) *
      (((C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ)) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ))) ^
        (1 + ((ε' : ℝ) / (2 * (N : ℝ)))) := by
    have hlcR : (0 : ℝ) < ((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (pow_pos hlc_pos N)
    have hδ_eq : (δ : ℝ) = (ε' : ℝ) / (2 * (N : ℝ)) := by push_cast [δ]; rfl
    have h1 := (div_le_iff₀ hlcR).mp (hLHS_le.trans habc)
    have h1δ_pos : (0 : ℝ) ≤ 1 + (δ : ℝ) := by linarith
    have h2 : (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + (δ : ℝ)) ≤
        (((C₀ : ℝ) * (D_K : ℝ) * (M₁ : ℝ)) * (q : ℝ) ^ ((N : ℝ) - (ε' : ℝ))) ^ (1 + (δ : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_real h1δ_pos
    rw [← hδ_eq]
    calc (q : ℝ) ^ N
        ≤ (cutoffQ δ : ℝ) * (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + (δ : ℝ)) *
            ((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) := h1
      _ = (((A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (cutoffQ δ : ℝ)) *
            (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + (δ : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have hq_le_Kpow : q ≤ K_nat ^ k_exp :=
    roth_exponent_finish hq1 hN2 hε'_pos hε'_le_1 hCDM_ge1 hK_abc_nonneg hK_le hqN_ineq
  exact hq_le_Kpow.trans (le_max_right _ _)

end EffectiveRoth
