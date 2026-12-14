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
# Conditional Proof of Erdős Problem 393

Proves `erdos_393` from `FormalConjectures/ErdosProblems/393.lean` assuming
`EffectiveRoth.OAI.ExplicitABCBound`: `f n → ∞` as `n → ∞`, where `f n` is the
minimal `m ≥ 1` such that `n! = a₁ ⋯ aₜ` with `a₁ < ⋯ < aₜ = a₁ + m`.
-/

open Filter
open scoped Nat

namespace Erdos393

/-- Distinct factors of `n!` with exact positive diameter `m`.
Both endpoints are used. Interior integers may be omitted. Positivity of every
factor follows from the nonzero factorial product. -/
def HasWidth (n m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ a : ℕ, ∃ s : Finset ℕ, s ⊆ Finset.Icc a (a + m) ∧
    a ∈ s ∧ a + m ∈ s ∧ s.prod id = n.factorial

/--
`f n` is $f(n)$, the minimal $m \geq 1$ such that $n! = a_1 \cdots a_t$ with
$a_1 < \cdots < a_t = a_1 + m$. The factors are recorded as a finite set
$s \subseteq [a, a + m]$ of natural numbers that contains $a = a_1$ and $a + m = a_t$. Since
$m \geq 1$ there are at least two factors, and they are positive because $n! \neq 0$.

Such a factorisation exists for $n \geq 2$. For $n \leq 1$ there is none, since $n! = 1$, and
`f n` is the junk value `0`.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
    ∏ i ∈ s, i = n !}

section Helpers

open EffectiveRoth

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

private lemma hasWidth_exists (n : ℕ) (hn : 2 ≤ n) : ∃ m, HasWidth n m := by
  have hp : (Finset.Ico 1 (n + 1)).prod id = n.factorial :=
    Finset.prod_Ico_id_eq_factorial n
  refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hp⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
  · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

private lemma f_hasWidth (n : ℕ) (hn : 2 ≤ n) : HasWidth n (f n) :=
  Nat.sInf_mem (show {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m),
    a ∈ s ∧ a + m ∈ s ∧ ∏ i ∈ s, i = n !}.Nonempty from hasWidth_exists n hn)

end Helpers

/--
Let $f(n)$ denote the minimal $m\geq 1$ such that
$$n! = a_1\cdots a_t$$
with $a_1<\cdots <a_t=a_1+m$. What is the behaviour of $f(n)$?

We formalise the question as: does $f(n) \to \infty$? A result of Luca [Lu02] implies a positive
answer, conditional on the $abc$ conjecture (see `Erdos393.erdos_393.variants.luca`).
-/
theorem erdos_393 (hABC : EffectiveRoth.OAI.ExplicitABCBound) : Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set K0 : ℕ := M ^ 3 * EffectiveRoth.OAI.cutoff 1
  obtain ⟨N0, hN0⟩ := mul_pow_lt_factorial (K0 ^ (M + 1)) (16 ^ (M + 1))
  refine ⟨max 2 N0, fun n hn => ?_⟩
  by_contra hlt
  have hm_le : f n ≤ M := Nat.le_of_lt (Nat.not_le.mp hlt)
  have hn2 : 2 ≤ n := le_trans (le_max_left 2 N0) hn
  obtain ⟨hm1, a, s, hs_sub, ha_mem, ham_mem, hs_prod⟩ := f_hasWidth n hn2
  set m : ℕ := f n
  have hM1 : 1 ≤ M := hm1.trans hm_le
  have ha_dvd : a ∣ n ! := by
    rw [← hs_prod]
    exact Finset.dvd_prod_of_mem id ha_mem
  have ham_dvd : a + m ∣ n ! := by
    rw [← hs_prod]
    exact Finset.dvd_prod_of_mem id ham_mem
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 => by
    rw [ha0, zero_dvd_iff] at ha_dvd
    exact Nat.factorial_ne_zero n ha_dvd
  set g : ℕ := Nat.gcd a m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hm1
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right a m
  have hg_le_m : g ≤ m := Nat.le_of_dvd hm1 hg_dvd_m
  set A : ℕ := a / g
  set B : ℕ := m / g
  set C : ℕ := (a + m) / g
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd ha_pos hg_dvd_a) hg_pos
  have hB_pos : 0 < B := Nat.div_pos hg_le_m hg_pos
  have hABC_sum : A + B = C := (Nat.add_div_of_dvd_left hg_dvd_m).symm
  have hAB_cop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd hg_pos
  have hA_dvd : A ∣ n ! := (Nat.div_dvd_of_dvd hg_dvd_a).trans ha_dvd
  have hB_dvd : B ∣ m := Nat.div_dvd_of_dvd hg_dvd_m
  have hC_dvd : C ∣ n ! := (Nat.div_dvd_of_dvd (Nat.dvd_add hg_dvd_a hg_dvd_m)).trans ham_dvd
  have hrad_le : EffectiveRoth.radical (A * B * C) ≤ m * primorial n := by
    refine EffectiveRoth.radical_le_of_prime_dvd (Nat.mul_pos hm1 (primorial_pos n)) ?_
    intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hAB | hC
    · rcases hp.dvd_mul.mp hAB with hA | hB
      · exact dvd_mul_of_dvd_right
          (hp.dvd_primorial_iff.mpr (hp.dvd_factorial.mp (hA.trans hA_dvd))) m
      · exact dvd_mul_of_dvd_left (hB.trans hB_dvd) _
    · exact dvd_mul_of_dvd_right
        (hp.dvd_primorial_iff.mpr (hp.dvd_factorial.mp (hC.trans hC_dvd))) m
  have hrad_bound : EffectiveRoth.radical (A * B * C) ≤ M * 4 ^ n :=
    hrad_le.trans (Nat.mul_le_mul hm_le (primorial_le_four_pow n))
  have habc := hABC 1 one_pos A B C hA_pos hB_pos hABC_sum hAB_cop
  have hC_real : (C : ℝ) ≤ (EffectiveRoth.OAI.cutoff 1 : ℝ) * ((M * 4 ^ n : ℕ) : ℝ) ^ 2 := by
    have h11 : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
    rw [h11, Real.rpow_natCast] at habc
    calc
      (C : ℝ) ≤ (EffectiveRoth.OAI.cutoff 1 : ℝ) *
          (EffectiveRoth.radical (A * B * C) : ℝ) ^ 2 := habc
      _ ≤ (EffectiveRoth.OAI.cutoff 1 : ℝ) * ((M * 4 ^ n : ℕ) : ℝ) ^ 2 := by
          gcongr
  have ham_eq : g * C = a + m := Nat.mul_div_cancel' (Nat.dvd_add hg_dvd_a hg_dvd_m)
  have ham_real : ((a + m : ℕ) : ℝ) ≤ ((K0 * 16 ^ n : ℕ) : ℝ) := by
    calc
      ((a + m : ℕ) : ℝ) = (g : ℝ) * (C : ℝ) := by exact_mod_cast ham_eq.symm
      _ ≤ (M : ℝ) * ((EffectiveRoth.OAI.cutoff 1 : ℝ) * ((M * 4 ^ n : ℕ) : ℝ) ^ 2) := by
          have hgM : (g : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hg_le_m.trans hm_le)
          gcongr
      _ = ((K0 * 16 ^ n : ℕ) : ℝ) := by
          push_cast [K0]
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, pow_right_comm]
          ring
  have ham_le : a + m ≤ K0 * 16 ^ n := by exact_mod_cast ham_real
  have hcard : s.card ≤ M + 1 := by
    calc
      s.card ≤ (Finset.Icc a (a + m)).card := Finset.card_le_card hs_sub
      _ = m + 1 := by rw [Nat.card_Icc]; omega
      _ ≤ M + 1 := Nat.add_le_add_right hm_le 1
  have hfact_le : n ! ≤ (a + m) ^ (M + 1) := by
    calc
      n ! = ∏ i ∈ s, i := hs_prod.symm
      _ ≤ ∏ _i ∈ s, (a + m) := by
          refine Finset.prod_le_prod fun i hi => ?_
          exact (Finset.mem_Icc.mp (hs_sub hi)).2
      _ = (a + m) ^ s.card := Finset.prod_const (a + m)
      _ ≤ (a + m) ^ (M + 1) := Nat.pow_le_pow_right (by omega) hcard
  have hfact_lt : n ! < n ! := by
    calc
      n ! ≤ (a + m) ^ (M + 1) := hfact_le
      _ ≤ (K0 * 16 ^ n) ^ (M + 1) := Nat.pow_le_pow_left ham_le (M + 1)
      _ = K0 ^ (M + 1) * (16 ^ (M + 1)) ^ n := by
          rw [mul_pow, pow_right_comm]
      _ < n ! := hN0 n (le_trans (le_max_right 2 N0) hn)
  exact lt_irrefl _ hfact_lt

end Erdos393
