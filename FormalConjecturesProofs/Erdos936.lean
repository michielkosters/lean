/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import EffectiveRoth.ABCInterface

@[expose] public section

/-!
# Conditional Proof of Erdős Problem 936 Variants

Proves all four open variants of Erdős Problem 936 from
`FormalConjectures/ErdosProblems/936.lean` assuming `EffectiveRoth.OAI.ExplicitABCBound`:
- `erdos_936.variants.two_pow_add_one`
- `erdos_936.variants.two_pow_sub_one`
- `erdos_936.variants.factorial_add_one`
- `erdos_936.variants.factorial_sub_one`
-/

namespace Nat

/--
A natural number $n$ is said to be $k$-full (or $k$-powerful) if for every prime factor $p$ of $n$,
the $k$-th power $p^k$ also divides $n$.
-/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/--
A [Powerful number](https://en.wikipedia.org/wiki/Powerful_number) is a natural number $n$ where
for every prime divisor $p$, $p^2$ divides $n$.
Powerful numbers are also known as "squareful", "square-full", or "$2$-full".
-/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace Erdos936

open Filter Nat EffectiveRoth

/--
The predicate that `a n` is only powerful for finitely many `n`.
-/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ (a n).Powerful)

section Helpers

private lemma radical_sq_le_of_powerful {m : ℕ} (hm : 0 < m) (hpow : m.Powerful) :
    (radical m) ^ 2 ≤ m := by
  unfold radical
  rw [← Finset.prod_pow]
  calc
    ∏ p ∈ m.primeFactors, p ^ 2
        ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hdvd : p ^ 2 ∣ m := hpow p hp
          have hle : 2 ≤ m.factorization p :=
            (hp_prime.pow_dvd_iff_le_factorization hm.ne').mp hdvd
          exact Nat.pow_le_pow_right hp_prime.pos hle
    _ = m := (Nat.prod_primeFactors_pow_factorization hm.ne').symm

private lemma radical_mul_le_mul_radical {b c R m : ℕ} (hR : 0 < R) (hm : 0 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 1 * b * c → p ∣ R * m) :
    radical (1 * b * c) ≤ R * radical m := by
  refine radical_le_of_prime_dvd (Nat.mul_pos hR (radical_pos m)) fun p hp hpdvd => ?_
  rcases hp.dvd_mul.mp (hprime p hp hpdvd) with hpR | hpm
  · exact dvd_mul_of_dvd_left hpR (radical m)
  · have hpm' : p ∣ radical m := by
      unfold radical
      exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩)
    exact dvd_mul_of_dvd_right hpm' R

private lemma abc_powerful_bound (hABC : OAI.ExplicitABCBound) {b c R m : ℕ}
    (hb : 0 < b) (hbc : b + 1 = c) (hR : 0 < R) (hm : 0 < m) (hmc : m ≤ c)
    (hpow : m.Powerful) (hprime : ∀ p : ℕ, p.Prime → p ∣ 1 * b * c → p ∣ R * m) :
    (c : ℝ) ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * (R : ℝ) ^ 4 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have habc := hABC (1 / 3) (by norm_num) 1 b c one_pos hb (by omega) (Nat.coprime_one_left b)
  have hpow3 : (c : ℝ) ^ 3 ≤
      ((OAI.cutoff (1 / 3) : ℝ) * (radical (1 * b * c) : ℝ) ^ (1 + (1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) habc 3
  have hrpow : ((radical (1 * b * c) : ℝ) ^ (1 + (1 : ℝ) / 3)) ^ 3 =
      (radical (1 * b * c) : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [mul_pow, hrpow] at hpow3
  have hrad_le : radical (1 * b * c) ≤ R * radical m :=
    radical_mul_le_mul_radical hR hm hprime
  have hrad_sq : (radical m) ^ 2 ≤ c := (radical_sq_le_of_powerful hm hpow).trans hmc
  have hrad_real : (radical (1 * b * c) : ℝ) ^ 4 ≤ (R : ℝ) ^ 4 * (c : ℝ) ^ 2 := by
    calc
      (radical (1 * b * c) : ℝ) ^ 4
          ≤ ((R * radical m : ℕ) : ℝ) ^ 4 := by
            gcongr
      _ = (R : ℝ) ^ 4 * ((radical m : ℝ) ^ 2) ^ 2 := by
            push_cast
            ring
      _ ≤ (R : ℝ) ^ 4 * (c : ℝ) ^ 2 := by
            have hsq_real : (radical m : ℝ) ^ 2 ≤ (c : ℝ) := by exact_mod_cast hrad_sq
            gcongr
  have hcubic : (c : ℝ) ^ 3 ≤ ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * (R : ℝ) ^ 4) * (c : ℝ) ^ 2 := by
    calc
      (c : ℝ) ^ 3 ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * (radical (1 * b * c) : ℝ) ^ 4 := hpow3
      _ ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * ((R : ℝ) ^ 4 * (c : ℝ) ^ 2) := by gcongr
      _ = ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * (R : ℝ) ^ 4) * (c : ℝ) ^ 2 := by ring
  have hc2_pos : (0 : ℝ) < (c : ℝ) ^ 2 := sq_pos_of_pos hc_pos
  nlinarith

private lemma radical_factorial_prime_dvd {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n !) :
    p ∣ primorial n :=
  hp.dvd_primorial_iff.mpr (hp.dvd_factorial.mp hpn)

private lemma mul_pow_256_lt_factorial (M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M * 256 ^ n < n ! := by
  refine ⟨512 + 4096 + M, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 512 + k := ⟨n - 512, by omega⟩
  have hk : 4096 + M ≤ k := by omega
  have hfact_ge : 512 ^ k ≤ (512 + k)! := by
    clear hk hn
    induction k with
    | zero =>
      exact Nat.factorial_pos 512
    | succ k ih =>
      rw [← add_assoc, Nat.factorial_succ, _root_.pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  have hpow2 : 256 ^ 512 * M < 2 ^ k := by
    have h4096 : (2 : ℕ) ^ 4096 = 256 ^ 512 := by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    calc
      256 ^ 512 * M < 256 ^ 512 * 2 ^ M := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (4096 + M) := by rw [pow_add, h4096]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  calc
    M * 256 ^ (512 + k) = (256 ^ 512 * M) * 256 ^ k := by
      rw [pow_add, ← mul_assoc, mul_comm M (256 ^ 512)]
    _ < 2 ^ k * 256 ^ k := Nat.mul_lt_mul_of_pos_right hpow2 (by positivity)
    _ = 512 ^ k := by
      rw [← mul_pow, show 2 * 256 = 512 by norm_num]
    _ ≤ (512 + k)! := hfact_ge

end Helpers

/-- Is $2^n + 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.two_pow_add_one (hABC : OAI.ExplicitABCBound) :
    EventuallyNotPowerful (2 ^ · + 1) := by
  rw [EventuallyNotPowerful, eventually_atTop]
  refine ⟨Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) + 1, fun n hn hpow => ?_⟩
  have hc_le : ((2 ^ n + 1 : ℕ) : ℝ) ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * (2 : ℝ) ^ 4 := by
    refine abc_powerful_bound hABC (by positivity) rfl (by positivity) (by positivity) le_rfl hpow ?_
    intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with h1 | hc
    · rcases hp.dvd_mul.mp h1 with h1' | h2n
      · exact absurd (Nat.dvd_one.mp h1') hp.ne_one
      · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h2n) _
    · exact dvd_mul_of_dvd_right hc _
  have hn_lt : ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) < ((2 ^ n + 1 : ℕ) : ℝ) := by
    have h1 : (OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16 ≤ (Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h3 : (n : ℝ) < ((2 ^ n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_add_right _ 1)
    linarith
  push_cast at hc_le hn_lt
  norm_num at hc_le
  linarith

/-- Is $2^n - 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.two_pow_sub_one (hABC : OAI.ExplicitABCBound) :
    EventuallyNotPowerful (2 ^ · - 1) := by
  rw [EventuallyNotPowerful, eventually_atTop]
  refine ⟨max 2 (Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) + 1), fun n hn hpow => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have h2n_ge : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc_le : ((2 ^ n : ℕ) : ℝ) ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * (2 : ℝ) ^ 4 := by
    refine abc_powerful_bound hABC (by omega) (Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n))
      (by positivity) (by omega) (Nat.sub_le _ _) hpow ?_
    intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with h1 | h2n
    · rcases hp.dvd_mul.mp h1 with h1' | hb
      · exact absurd (Nat.dvd_one.mp h1') hp.ne_one
      · exact dvd_mul_of_dvd_right hb _
    · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h2n) _
  have hn_lt : ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) < ((2 ^ n : ℕ) : ℝ) := by
    have h1 : (OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16 ≤ (Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3 * 16) : ℝ) < (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have h3 : (n : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  push_cast at hc_le hn_lt
  norm_num at hc_le
  linarith

/-- Is $n! + 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.factorial_add_one (hABC : OAI.ExplicitABCBound) :
    EventuallyNotPowerful (·! + 1) := by
  rw [EventuallyNotPowerful, eventually_atTop]
  set M : ℕ := Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3)
  obtain ⟨N, hN⟩ := mul_pow_256_lt_factorial M
  refine ⟨N, fun n hn hpow => ?_⟩
  have hc_le : ((n ! + 1 : ℕ) : ℝ) ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * ((primorial n : ℕ) : ℝ) ^ 4 := by
    refine abc_powerful_bound hABC (Nat.factorial_pos n) rfl (primorial_pos n) (by positivity) le_rfl hpow ?_
    intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with h1 | hc
    · rcases hp.dvd_mul.mp h1 with h1' | hfact
      · exact absurd (Nat.dvd_one.mp h1') hp.ne_one
      · exact dvd_mul_of_dvd_left (radical_factorial_prime_dvd hp hfact) _
    · exact dvd_mul_of_dvd_right hc _
  have hprim : ((primorial n : ℕ) : ℝ) ^ 4 ≤ (256 ^ n : ℝ) := by
    have h1 : (primorial n : ℝ) ≤ (4 ^ n : ℝ) := by exact_mod_cast primorial_le_four_pow n
    calc
      (primorial n : ℝ) ^ 4 ≤ (4 ^ n : ℝ) ^ 4 := by gcongr
      _ = (256 ^ n : ℝ) := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
  have hM_le : (OAI.cutoff (1 / 3) : ℝ) ^ 3 ≤ (M : ℝ) := Nat.le_ceil _
  have hlt : (M : ℝ) * (256 ^ n : ℝ) < ((n ! + 1 : ℕ) : ℝ) := by
    have hnat : M * 256 ^ n < n ! + 1 := Nat.lt_of_lt_of_le (hN n hn) (Nat.le_add_right _ 1)
    exact_mod_cast hnat
  have hle : ((n ! + 1 : ℕ) : ℝ) ≤ (M : ℝ) * (256 ^ n : ℝ) := by
    calc
      ((n ! + 1 : ℕ) : ℝ) ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * (primorial n : ℝ) ^ 4 := hc_le
      _ ≤ (M : ℝ) * (256 ^ n : ℝ) := by gcongr
  linarith

/-- Is $n! - 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.factorial_sub_one (hABC : OAI.ExplicitABCBound) :
    EventuallyNotPowerful (·! - 1) := by
  rw [EventuallyNotPowerful, eventually_atTop]
  set M : ℕ := Nat.ceil ((OAI.cutoff (1 / 3) : ℝ) ^ 3)
  obtain ⟨N, hN⟩ := mul_pow_256_lt_factorial M
  refine ⟨max 2 N, fun n hn hpow => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hfact2 : 2 ≤ n ! := by
    calc
      2 = 2 ! := by decide
      _ ≤ n ! := Nat.factorial_le hn2
  have hc_le : ((n ! : ℕ) : ℝ) ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * ((primorial n : ℕ) : ℝ) ^ 4 := by
    refine abc_powerful_bound hABC (by omega) (Nat.sub_add_cancel (by omega : 1 ≤ n !))
      (primorial_pos n) (by omega) (Nat.sub_le _ _) hpow ?_
    intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with h1 | hfact
    · rcases hp.dvd_mul.mp h1 with h1' | hb
      · exact absurd (Nat.dvd_one.mp h1') hp.ne_one
      · exact dvd_mul_of_dvd_right hb _
    · exact dvd_mul_of_dvd_left (radical_factorial_prime_dvd hp hfact) _
  have hprim : ((primorial n : ℕ) : ℝ) ^ 4 ≤ (256 ^ n : ℝ) := by
    have h1 : (primorial n : ℝ) ≤ (4 ^ n : ℝ) := by exact_mod_cast primorial_le_four_pow n
    calc
      (primorial n : ℝ) ^ 4 ≤ (4 ^ n : ℝ) ^ 4 := by gcongr
      _ = (256 ^ n : ℝ) := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
  have hM_le : (OAI.cutoff (1 / 3) : ℝ) ^ 3 ≤ (M : ℝ) := Nat.le_ceil _
  have hlt : (M : ℝ) * (256 ^ n : ℝ) < ((n ! : ℕ) : ℝ) := by
    exact_mod_cast hN n (le_trans (le_max_right _ _) hn)
  have hle : ((n ! : ℕ) : ℝ) ≤ (M : ℝ) * (256 ^ n : ℝ) := by
    calc
      ((n ! : ℕ) : ℝ) ≤ (OAI.cutoff (1 / 3) : ℝ) ^ 3 * (primorial n : ℝ) ^ 4 := hc_le
      _ ≤ (M : ℝ) * (256 ^ n : ℝ) := by gcongr
  linarith

end Erdos936
