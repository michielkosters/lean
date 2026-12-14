/-
Copyright 2026 The Formal Conjectures Authors.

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
public import FormalConjecturesProofs.Erdos936

@[expose] public section

/-!
# Conditional Proof of Erdős Problem 977 Factorial Variant

Proves `erdos_977.variants.factorial` from `FormalConjectures/ErdosProblems/977.lean` assuming
`EffectiveRoth.OAI.ExplicitABCBound`:
`P(n! + 1) / n → ∞` as `n → ∞`, where `P = Nat.maxPrimeFac`.
-/

namespace Erdos977

open Filter Nat EffectiveRoth
open scoped Nat

section Helpers

private lemma mul_pow_lt_factorial (M K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M * K ^ n < n ! := by
  set K' : ℕ := max 1 K
  have hK : K ≤ K' := le_max_right 1 K
  have hK'_pos : 0 < K' := lt_of_lt_of_le Nat.one_pos (le_max_left 1 K)
  set B : ℕ := 2 * K'
  have hB_ge : 2 ≤ B := by omega
  refine ⟨B + M * K' ^ B, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = B + k := ⟨n - B, by omega⟩
  have hk : M * K' ^ B ≤ k := by omega
  have hfact_ge : B ^ k ≤ (B + k)! := by
    clear hk hn
    induction k with
    | zero => exact Nat.factorial_pos B
    | succ k ih =>
      rw [← add_assoc, Nat.factorial_succ, _root_.pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  have hpow2 : M * K' ^ B < 2 ^ k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hk)
  calc
    M * K ^ (B + k) ≤ M * K' ^ (B + k) := by
      gcongr
    _ = (M * K' ^ B) * K' ^ k := by
      rw [pow_add, mul_assoc]
    _ < 2 ^ k * K' ^ k := Nat.mul_lt_mul_of_pos_right hpow2 (pow_pos hK'_pos k)
    _ = B ^ k := by
      rw [← mul_pow]
    _ ≤ (B + k)! := hfact_ge

private lemma maxPrimeFac_factorial_add_one_gt (hABC : OAI.ExplicitABCBound) (C : ℕ)
    (hC : 1 ≤ C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → C * n < Nat.maxPrimeFac (n.factorial + 1) := by
  set M : ℕ := OAI.cutoff 1
  set K : ℕ := 16 ^ C
  obtain ⟨N0, hN0⟩ := mul_pow_lt_factorial M K
  refine ⟨max 1 N0, le_max_left 1 N0, fun n hn => ?_⟩
  by_contra hle
  have hle' : Nat.maxPrimeFac (n.factorial + 1) ≤ C * n := Nat.not_lt.mp hle
  have hrad_le : radical (1 * n.factorial * (n.factorial + 1)) ≤ primorial (C * n) := by
    refine radical_le_of_prime_dvd (primorial_pos (C * n)) fun p hp hpdvd => ?_
    refine hp.dvd_primorial_iff.mpr ?_
    rcases hp.dvd_mul.mp hpdvd with h1 | hsucc
    · rcases hp.dvd_mul.mp h1 with h1' | hfact
      · exact absurd (Nat.dvd_one.mp h1') hp.ne_one
      · exact (hp.dvd_factorial.mp hfact).trans (Nat.le_mul_of_pos_left n hC)
    · exact (Nat.le_maxPrimeFac (Nat.succ_ne_zero _) hp hsucc).trans hle'
  have hrad_pow : radical (1 * n.factorial * (n.factorial + 1)) ≤ 4 ^ (C * n) :=
    hrad_le.trans (primorial_le_four_pow (C * n))
  have habc := hABC 1 one_pos 1 n.factorial (n.factorial + 1) one_pos
    (Nat.factorial_pos n) (Nat.add_comm 1 _) (Nat.coprime_one_left _)
  have hsq : ((radical (1 * n.factorial * (n.factorial + 1)) : ℕ) : ℝ) ^ (1 + (1 : ℝ)) ≤
      ((K ^ n : ℕ) : ℝ) := by
    have h11 : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
    rw [h11, Real.rpow_natCast]
    have hnat : radical (1 * n.factorial * (n.factorial + 1)) ^ 2 ≤ K ^ n := by
      calc
        radical (1 * n.factorial * (n.factorial + 1)) ^ 2
            ≤ (4 ^ (C * n)) ^ 2 := Nat.pow_le_pow_left hrad_pow 2
        _ = (4 ^ 2) ^ (C * n) := by rw [← pow_mul, mul_comm (C * n) 2, pow_mul]
        _ = 16 ^ (C * n) := by norm_num
        _ = K ^ n := by rw [pow_mul]
    exact_mod_cast hnat
  have hbound : ((n.factorial + 1 : ℕ) : ℝ) ≤ ((M * K ^ n : ℕ) : ℝ) := by
    calc
      ((n.factorial + 1 : ℕ) : ℝ)
          ≤ (M : ℝ) * (radical (1 * n.factorial * (n.factorial + 1)) : ℝ) ^ (1 + (1 : ℝ)) := habc
      _ ≤ (M : ℝ) * ((K ^ n : ℕ) : ℝ) := by gcongr
      _ = ((M * K ^ n : ℕ) : ℝ) := by push_cast; rfl
  have hnat_bound : n.factorial + 1 ≤ M * K ^ n := by exact_mod_cast hbound
  have hlt := hN0 n (le_trans (le_max_right 1 N0) hn)
  omega

end Helpers

/--
In [Er65b] Erdős also asks about $P(n!+1)$: is it true that $P(n!+1)/n\to\infty$? This appears to
be open still. Murty and Wong [MuWo02] proved that $P(n!+1)>(1+o(1))n\log n$ assuming the abc
conjecture.
-/
theorem erdos_977.variants.factorial (hABC : EffectiveRoth.OAI.ExplicitABCBound) :
    Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  set C : ℕ := max 1 (Nat.ceil b)
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hbC : b ≤ (C : ℝ) :=
    (Nat.le_ceil b).trans (by exact_mod_cast le_max_right 1 (Nat.ceil b))
  obtain ⟨N, hN1, hN⟩ := maxPrimeFac_factorial_add_one_gt hABC C hC1
  refine ⟨N, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_pos (hN1.trans hn))
  have hlt : (C : ℝ) * (n : ℝ) < (Nat.maxPrimeFac (n.factorial + 1) : ℝ) := by
    exact_mod_cast hN n hn
  have hdiv : (C : ℝ) ≤ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n := by
    rw [le_div_iff₀ hn_pos]
    exact hlt.le
  exact hbC.trans hdiv

end Erdos977
