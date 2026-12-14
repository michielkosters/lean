module

public import Mathlib

@[expose] public section

/-!
# Consequences of the Four Exponentials Conjecture

Proves two open conjectures from `google-deepmind/formal-conjectures` assuming
`FourExponentialsConjecture`, matching `openai/math`
(`OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture`):
- `FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean`:
  `alaoglu_erdos_prime_powers_rational_conjecture`
- `FormalConjectures/Wikipedia/Exponentials.lean`:
  `two_pow_three_pow_transcendental`
-/

namespace FormalConjecturesProofs

open Complex

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture`
from `openai/math/lean/ComparatorChallenges/FourExponentials.lean`. -/
def FourExponentialsConjecture : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

section ExponentialHelpers

/-- For any irrational real `x`, `![(1 : ℂ), (x : ℂ)]` is `ℚ`-linearly independent. -/
private theorem linearIndependent_one_real {x : ℝ} (hx : Irrational x) :
    LinearIndependent ℚ ![(1 : ℂ), (x : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hre : (c 0 : ℝ) + (c 1 : ℝ) * x = 0 := by
    simpa [Algebra.smul_def] using congrArg Complex.re hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hx
    refine ⟨-c 0 / c 1, ?_⟩
    have hc1r : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    push_cast
    field_simp
    linarith [hre]
  have hc0 : c 0 = 0 := by
    simp [hc1] at hre
    exact Rat.cast_injective hre
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- If `p` and `q` are distinct primes, then `(p : ℚ) ^ a * (q : ℚ) ^ b = 1` with `a, b : ℤ`
forces `a = 0` and `b = 0`. -/
private theorem zpow_prime_mul_zpow_prime_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {a b : ℤ} (h : (p : ℚ) ^ a * (q : ℚ) ^ b = 1) : a = 0 ∧ b = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have pow_eq_pow_imp {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v)
      {m n : ℕ} (hm : 0 < m) (heq : u ^ m = v ^ n) : False := by
    have hdvd : u ∣ v ^ n := heq ▸ dvd_pow_self u hm.ne'
    have hduv : u ∣ v := hu.dvd_of_dvd_pow hdvd
    rcases (Nat.dvd_prime hv).mp hduv with h1 | h2
    · exact hu.ne_one h1
    · exact huv h2
  have pow_eq_one_imp {u : ℕ} (hu : u.Prime) {m : ℕ} (h1 : u ^ m = 1) : m = 0 := by
    by_contra hm
    have hlt := Nat.one_lt_pow hm hu.one_lt
    omega
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · have hnat : p ^ a.toNat * q ^ b.toNat = 1 := by
      have hq' : ((p ^ a.toNat * q ^ b.toNat : ℕ) : ℚ) = 1 := by
        push_cast
        rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
        exact h
      exact Nat.cast_injective hq'
    have ha0 : a.toNat = 0 := pow_eq_one_imp hp (Nat.eq_one_of_dvd_one ⟨q ^ b.toNat, hnat.symm⟩)
    have hb0 : b.toNat = 0 :=
      pow_eq_one_imp hq (Nat.eq_one_of_dvd_one ⟨p ^ a.toNat, by rw [mul_comm, ← hnat]⟩)
    exact ⟨by omega, by omega⟩
  · have heq : (p : ℚ) ^ a.toNat = (q : ℚ) ^ (-b).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg (by omega : 0 ≤ -b)]
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_left h
    have hnat : p ^ a.toNat = q ^ (-b).toNat := by exact_mod_cast heq
    exfalso
    exact pow_eq_pow_imp hq hp hpq.symm (by omega) hnat.symm
  · have heq : (q : ℚ) ^ b.toNat = (p : ℚ) ^ (-a).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg hb, Int.toNat_of_nonneg (by omega : 0 ≤ -a)]
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_right h
    have hnat : q ^ b.toNat = p ^ (-a).toNat := by exact_mod_cast heq
    exfalso
    exact pow_eq_pow_imp hp hq hpq (by omega) hnat.symm
  · have heq : (p : ℚ) ^ (-a).toNat * (q : ℚ) ^ (-b).toNat = 1 := by
      rw [← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -a),
        Int.toNat_of_nonneg (by omega : 0 ≤ -b), zpow_neg, zpow_neg, ← mul_inv, inv_eq_one]
      exact h
    have hnat : p ^ (-a).toNat * q ^ (-b).toNat = 1 := by exact_mod_cast heq
    have ha0 : (-a).toNat = 0 :=
      pow_eq_one_imp hp (Nat.eq_one_of_dvd_one ⟨q ^ (-b).toNat, hnat.symm⟩)
    omega

/-- For distinct primes `p ≠ q`, `![(Real.log p : ℂ), (Real.log q : ℂ)]` is `ℚ`-linearly
independent. -/
private theorem linearIndependent_log_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : LinearIndependent ℚ ![(Real.log p : ℂ), (Real.log q : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hre : (c 0 : ℝ) * Real.log p + (c 1 : ℝ) * Real.log q = 0 := by
    have h := congrArg Complex.re hc
    have hqC (r : ℚ) : algebraMap ℚ ℂ r = ((r : ℝ) : ℂ) := by simp
    have hv0 : ![(Real.log p : ℂ), (Real.log q : ℂ)] 0 = (Real.log p : ℂ) := rfl
    have hv1 : ![(Real.log p : ℂ), (Real.log q : ℂ)] 1 = (Real.log q : ℂ) := rfl
    rw [Complex.add_re, Algebra.smul_def, Algebra.smul_def, hv0, hv1, hqC, hqC,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
      Complex.zero_re] at h
    exact h
  let a : ℤ := (c 0).num * ((c 1).den : ℤ)
  let b : ℤ := (c 1).num * ((c 0).den : ℤ)
  have hd0 : ((c 0).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c 0).den_nz
  have hd1 : ((c 1).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c 1).den_nz
  have hmul : (a : ℝ) * Real.log p + (b : ℝ) * Real.log q = 0 := by
    have hc0 : (c 0 : ℝ) * ((c 0).den : ℝ) = ((c 0).num : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hd0]
    have hc1 : (c 1 : ℝ) * ((c 1).den : ℝ) = ((c 1).num : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hd1]
    have h0 := congrArg (· * (((c 0).den : ℝ) * ((c 1).den : ℝ))) hre
    rw [zero_mul] at h0
    calc (a : ℝ) * Real.log p + (b : ℝ) * Real.log q
        = ((c 0).num : ℝ) * ((c 1).den : ℝ) * Real.log p +
            ((c 1).num : ℝ) * ((c 0).den : ℝ) * Real.log q := by
          simp only [a, b]; push_cast; ring
      _ = ((c 0 : ℝ) * Real.log p + (c 1 : ℝ) * Real.log q) *
            (((c 0).den : ℝ) * ((c 1).den : ℝ)) := by
          rw [← hc0, ← hc1]; ring
      _ = 0 := h0
  have hexp : Real.exp ((a : ℝ) * Real.log p + (b : ℝ) * Real.log q) = 1 := by
    rw [hmul, Real.exp_zero]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  rw [Real.exp_add, mul_comm (a : ℝ), mul_comm (b : ℝ),
    ← Real.rpow_def_of_pos hp_pos, ← Real.rpow_def_of_pos hq_pos,
    Real.rpow_intCast, Real.rpow_intCast] at hexp
  have hq_eq : (p : ℚ) ^ a * (q : ℚ) ^ b = 1 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hexp
  obtain ⟨ha0, hb0⟩ := zpow_prime_mul_zpow_prime_eq_one hp hq hpq hq_eq
  have hc0 : c 0 = 0 := by
    rw [← Rat.num_eq_zero]
    have : (c 0).num * ((c 1).den : ℤ) = 0 := ha0
    exact (mul_eq_zero.mp this).resolve_right (Int.natCast_ne_zero.mpr (c 1).den_nz)
  have hc1 : c 1 = 0 := by
    rw [← Rat.num_eq_zero]
    have : (c 1).num * ((c 0).den : ℤ) = 0 := hb0
    exact (mul_eq_zero.mp this).resolve_right (Int.natCast_ne_zero.mpr (c 0).den_nz)
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- If `p` is prime and `(p : ℝ) ^ (a : ℝ) = (r : ℝ)` for `a, r : ℚ`, then `a` is an integer. -/
private theorem rat_eq_int_of_prime_rpow_eq_rat {p : ℕ} (hp : p.Prime) {a r : ℚ}
    (h : (p : ℝ) ^ (a : ℝ) = (r : ℝ)) : ∃ k : ℤ, a = k := by
  let d : ℕ := a.den
  let m : ℤ := a.num
  have hd_pos : 0 < d := a.pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hr_pos : (0 : ℚ) < r := by
    rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero, ← h]
    exact Real.rpow_pos_of_pos hp_pos _
  have hpowR : (p : ℝ) ^ (m : ℤ) = (r : ℝ) ^ d := by
    calc (p : ℝ) ^ (m : ℤ) = (p : ℝ) ^ (m : ℝ) := (Real.rpow_intCast _ _).symm
      _ = (p : ℝ) ^ ((a : ℝ) * (d : ℝ)) := by
        congr 1
        rw [Rat.cast_def, div_mul_cancel₀ _ hd_ne]
      _ = ((p : ℝ) ^ (a : ℝ)) ^ (d : ℝ) := Real.rpow_mul hp_pos.le _ _
      _ = ((p : ℝ) ^ (a : ℝ)) ^ d := Real.rpow_natCast _ _
      _ = (r : ℝ) ^ d := by rw [h]
  have hpowQ : (p : ℚ) ^ m = r ^ d := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hpowR
  have hdvd : d ∣ m.natAbs := by
    have hnat_pow : ∃ s : ℚ, 0 < s ∧ (p : ℚ) ^ m.natAbs = s ^ d := by
      rcases le_or_gt 0 m with hm | hm
      · refine ⟨r, hr_pos, ?_⟩
        rw [← zpow_natCast, Int.ofNat_natAbs_of_nonneg hm]
        exact hpowQ
      · refine ⟨r⁻¹, inv_pos.mpr hr_pos, ?_⟩
        rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hm.le, zpow_neg, hpowQ, inv_pow]
    obtain ⟨s, hs_pos, hs_eq⟩ := hnat_pow
    let u : ℕ := s.num.natAbs
    let v : ℕ := s.den
    have hs_num_pos : 0 < s.num := Rat.num_pos.mpr hs_pos
    have hs_def : s = (u : ℚ) / (v : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den s]
      congr 1
      have : (u : ℤ) = s.num := Int.ofNat_natAbs_of_nonneg hs_num_pos.le
      exact_mod_cast this.symm
    have huv : Nat.Coprime u v := s.reduced
    have hnat : p ^ m.natAbs * v ^ d = u ^ d := by
      apply Nat.cast_injective (R := ℚ)
      push_cast
      rw [hs_eq, hs_def, div_pow, div_mul_cancel₀ _ (pow_ne_zero d (Nat.cast_ne_zero.mpr s.den_nz))]
    have hv_dvd : v ^ d ∣ u ^ d := ⟨p ^ m.natAbs, by rw [← hnat, mul_comm]⟩
    have hv_eq : v ^ d = 1 := (huv.pow d d).symm.eq_one_of_dvd hv_dvd
    have hv1 : v = 1 := by
      by_contra hv_ne
      have hv_gt : 1 < v := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨s.den_nz, hv_ne⟩
      have hlt := Nat.one_lt_pow hd_pos.ne' hv_gt
      omega
    rw [hv1, one_pow, mul_one] at hnat
    have hfac := congrArg (fun n : ℕ ↦ n.factorization p) hnat
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hp.factorization_self, mul_one] at hfac
    exact ⟨u.factorization p, hfac⟩
  have hcop : Nat.Coprime m.natAbs d := a.reduced
  have hd1 : d = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hdvd dvd_rfl)
  refine ⟨m, ?_⟩
  rw [← Rat.num_div_den a]
  change (m : ℚ) / (d : ℚ) = (m : ℚ)
  rw [hd1, Nat.cast_one, div_one]

end ExponentialHelpers

namespace ColossallyAbundantNumber

/-- **Alaoglu–Erdős Rational Prime-Powers Conjecture** [AE44]: if $p \ne q$ are primes and
$x \in \mathbb{R}$ satisfies $p^x \in \mathbb{Q}$ and $q^x \in \mathbb{Q}$, then
$x \in \mathbb{Z}$. -/
theorem alaoglu_erdos_prime_powers_rational_conjecture (hFEC : FourExponentialsConjecture)
    (p q : ℕ) (x : ℝ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr₁ : ∃ r₁ : ℚ, (p : ℝ) ^ x = r₁) (hr₂ : ∃ r₂ : ℚ, (q : ℝ) ^ x = r₂) :
    ∃ k : ℤ, x = k := by
  by_cases hx : Irrational x
  · exfalso
    obtain ⟨r₁, hr₁⟩ := hr₁
    obtain ⟨r₂, hr₂⟩ := hr₂
    have hx_li : LinearIndependent ℚ ![(1 : ℂ), (x : ℂ)] := linearIndependent_one_real hx
    have hy_li : LinearIndependent ℚ ![(Real.log p : ℂ), (Real.log q : ℂ)] :=
      linearIndependent_log_primes hp hq hpq
    obtain ⟨i, j, hij⟩ := hFEC ![(1 : ℂ), (x : ℂ)] ![(Real.log p : ℂ), (Real.log q : ℂ)] hx_li hy_li
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hexp_p : Complex.exp ((Real.log p : ℂ)) = (p : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hp_pos, Complex.ofReal_natCast]
    have hexp_q : Complex.exp ((Real.log q : ℂ)) = (q : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hq_pos, Complex.ofReal_natCast]
    have hexp_px : Complex.exp ((x : ℂ) * (Real.log p : ℂ)) = (r₁ : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm,
        ← Real.rpow_def_of_pos hp_pos, hr₁, Complex.ofReal_ratCast]
    have hexp_qx : Complex.exp ((x : ℂ) * (Real.log q : ℂ)) = (r₂ : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm,
        ← Real.rpow_def_of_pos hq_pos, hr₂, Complex.ofReal_ratCast]
    fin_cases i <;> fin_cases j
    · change Transcendental ℚ (Complex.exp (1 * (Real.log p : ℂ))) at hij
      rw [one_mul, hexp_p] at hij
      exact hij (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (p : ℚ))
    · change Transcendental ℚ (Complex.exp (1 * (Real.log q : ℂ))) at hij
      rw [one_mul, hexp_q] at hij
      exact hij (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (q : ℚ))
    · change Transcendental ℚ (Complex.exp ((x : ℂ) * (Real.log p : ℂ))) at hij
      rw [hexp_px] at hij
      exact hij (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r₁)
    · change Transcendental ℚ (Complex.exp ((x : ℂ) * (Real.log q : ℂ))) at hij
      rw [hexp_qx] at hij
      exact hij (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r₂)
  · rw [Irrational, not_not] at hx
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨r₁, hr₁⟩ := hr₁
    obtain ⟨k, rfl⟩ := rat_eq_int_of_prime_rpow_eq_rat hp hr₁
    exact ⟨k, by norm_cast⟩

end ColossallyAbundantNumber

namespace Exponentials

/--
The four exponential conjecture would imply that for any irrational number $t$,
at least one of the numbers $2^t$ and $3^t$ is transcendental.
-/
theorem two_pow_three_pow_transcendental (hFEC : FourExponentialsConjecture)
    (t : ℝ) (h : Irrational t) :
    Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ) := by
  by_contra hnot
  rw [not_or, Transcendental, not_not, Transcendental, not_not] at hnot
  rcases hnot with ⟨h2_alg, h3_alg⟩
  have h2C : IsAlgebraic ℚ ((2 ^ t : ℝ) : ℂ) := h2_alg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have h3C : IsAlgebraic ℚ ((3 ^ t : ℝ) : ℂ) := h3_alg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have hx_li : LinearIndependent ℚ ![(1 : ℂ), (t : ℂ)] := linearIndependent_one_real h
  have hy_li : LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
    simpa using linearIndependent_log_primes Nat.prime_two Nat.prime_three (by decide)
  obtain ⟨i, j, hij⟩ :=
    hFEC ![(1 : ℂ), (t : ℂ)] ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] hx_li hy_li
  have hexp_2 : Complex.exp ((Real.log 2 : ℂ)) = (2 : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hexp_3 : Complex.exp ((Real.log 3 : ℂ)) = (3 : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  have hexp_2t : Complex.exp ((t : ℂ) * (Real.log 2 : ℂ)) = ((2 ^ t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
  have hexp_3t : Complex.exp ((t : ℂ) * (Real.log 3 : ℂ)) = ((3 ^ t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by norm_num)]
  fin_cases i <;> fin_cases j
  · change Transcendental ℚ (Complex.exp (1 * (Real.log 2 : ℂ))) at hij
    rw [one_mul, hexp_2] at hij
    exact hij (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  · change Transcendental ℚ (Complex.exp (1 * (Real.log 3 : ℂ))) at hij
    rw [one_mul, hexp_3] at hij
    exact hij (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (3 : ℚ))
  · change Transcendental ℚ (Complex.exp ((t : ℂ) * (Real.log 2 : ℂ))) at hij
    rw [hexp_2t] at hij
    exact hij h2C
  · change Transcendental ℚ (Complex.exp ((t : ℂ) * (Real.log 3 : ℂ))) at hij
    rw [hexp_3t] at hij
    exact hij h3C

end Exponentials

end FormalConjecturesProofs
