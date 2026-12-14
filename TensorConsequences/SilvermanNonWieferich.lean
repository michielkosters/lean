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

/-!
# Silverman's Quantitative Non-Wieferich and Non-Wall–Sun–Sun Theorems

Assuming `EffectiveRoth.OAI.ExplicitABCBound` (Family 383), we prove:

1. **Silverman's (1988) Quantitative Non-Wieferich Primes Theorem**
   (`silverman_nonWieferich_quantitative`, `silverman_infinitely_many_nonWieferich`):
   For every integer `a ≥ 2`, there exist explicit positive constants `c > 0` and `X₀` such that
   for all `X ≥ X₀`,
   $$\#\{p \le X : p \text{ prime},\; p \nmid a,\; p^2 \nmid a^{p-1} - 1\} \ge c \log X.$$
   In particular, there are infinitely many non-Wieferich primes base `a`.

2. **Quantitative Non-Wall–Sun–Sun (Fibonacci–Wieferich) Primes Theorem**
   (`silverman_nonWallSunSun_quantitative`, `silverman_infinitely_many_nonWallSunSun`):
   There exist explicit positive constants `c > 0` and `X₀` such that for all `X ≥ X₀`,
   $$\#\{p \le X : p \text{ prime},\; p \neq 2, 5,\; p^2 \nmid F_{p - (p/5)}\} \ge c \log X.$$
   In particular, there are infinitely many non-Wall–Sun–Sun primes.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.SilvermanNonWieferich

open EffectiveRoth

/-! ## Part 1: Shared Decomposition, Nilpotent Binomial Lemma, and Divisor-Sum Density -/

section SharedHelpers

/-- The product of primes dividing `n` to the first power (`p ∣ n` and `¬ p ^ 2 ∣ n`). -/
def unitExponentPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ^ 2 ∣ n), p

lemma unitExponentPart_pos (n : ℕ) : 0 < unitExponentPart n := by
  unfold unitExponentPart
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma unitExponentPart_dvd (n : ℕ) : unitExponentPart n ∣ n := by
  unfold unitExponentPart
  have hsub : n.primeFactors.filter (fun p => ¬ p ^ 2 ∣ n) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)

private lemma prime_dvd_finset_prod_nat_iff {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime) :
    p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha, hp.dvd_mul, ih hs_prime, Finset.mem_insert]
    exact ⟨fun h => h.imp (fun hpa => (Nat.prime_dvd_prime_iff_eq hp ha_prime).mp hpa) id,
      fun h => h.imp (fun hpa => by rw [hpa]) id⟩

private lemma prod_prime_pow_dvd {s : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ (∀ q ∈ s, q ≠ p → Nat.Coprime (f p) (f q)) ∧ f p ∣ n) :
    ∏ p ∈ s, f p ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_spec := hs a (Finset.mem_insert_self a s)
    have hs_dvd : ∏ p ∈ s, f p ∣ n := ih fun p hp =>
      hs p (Finset.mem_insert_of_mem hp) |> fun ⟨hp', hcop, hd⟩ =>
        ⟨hp', fun q hq hne => hcop q (Finset.mem_insert_of_mem hq) hne, hd⟩
    have hcop_prod : Nat.Coprime (f a) (∏ p ∈ s, f p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      exact ha_spec.2.1 p (Finset.mem_insert_of_mem hp) (fun heq => ha (heq ▸ hp))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd ha_spec.2.2 hs_dvd

lemma prime_dvd_unitExponentPart_iff {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    p ∣ unitExponentPart n ↔ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
  unfold unitExponentPart
  have hs : ∀ q ∈ n.primeFactors.filter (fun q => ¬ q ^ 2 ∣ n), q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [prime_dvd_finset_prod_nat_iff hp hs, Finset.mem_filter, Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.1.2.1, h.2⟩, fun h => ⟨⟨hp, h.1, hn.ne'⟩, h.2⟩⟩

lemma radical_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    radical (a * b) ≤ radical a * radical b := by
  unfold radical
  have hsub : (a * b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp.1.dvd_mul.mp hp.2.1 with hpa | hpb
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp.1, hpa, ha.ne'⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.1, hpb, hb.ne'⟩)
  have hdvd1 : (a * b).primeFactors.prod id ∣ (a.primeFactors ∪ b.primeFactors).prod id :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hdvd2 : (a.primeFactors ∪ b.primeFactors).prod id ∣
      a.primeFactors.prod id * b.primeFactors.prod id := by
    have := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
    rw [← this]
    exact dvd_mul_right _ _
  exact Nat.le_of_dvd (Nat.mul_pos (radical_pos a) (radical_pos b)) (hdvd1.trans hdvd2)

lemma radical_pow_le (a k : ℕ) (ha : 0 < a) : radical (a ^ k) ≤ radical a := by
  refine radical_le_of_prime_dvd (radical_pos a) fun p hp hpdvd => ?_
  have hpa : p ∣ a := hp.dvd_of_dvd_pow hpdvd
  unfold radical
  exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.ne'⟩)

lemma radical_le_self (a : ℕ) (ha : 0 < a) : radical a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

lemma sq_radical_div_le (n : ℕ) (hn : 0 < n) :
    (radical (n / unitExponentPart n)) ^ 2 ≤ n / unitExponentPart n := by
  set u := unitExponentPart n
  set v := n / u
  have hu_pos : 0 < u := unitExponentPart_pos n
  have hu_dvd : u ∣ n := unitExponentPart_dvd n
  have huv : u * v = n := Nat.mul_div_cancel' hu_dvd
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hn hu_dvd) hu_pos
  have hdvd_sq : (radical v) ^ 2 ∣ v := by
    unfold radical
    rw [← Finset.prod_pow]
    refine prod_prime_pow_dvd fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpv : p ∣ v := (Nat.mem_primeFactors.mp hp).2.1
    have hpn : p ∣ n := hpv.trans (Nat.div_dvd_of_dvd hu_dvd)
    have hpsq_n : p ^ 2 ∣ n := by
      by_contra hnsq
      have hpu : p ∣ u := (prime_dvd_unitExponentPart_iff hn hp').mpr ⟨hpn, hnsq⟩
      have hp2_mul : p ^ 2 ∣ u * v := by
        rw [sq]
        exact mul_dvd_mul hpu hpv
      rw [huv] at hp2_mul
      exact hnsq hp2_mul
    have hnot_u : ¬ p ∣ u := by
      intro hpu
      exact ((prime_dvd_unitExponentPart_iff hn hp').mp hpu).2 hpsq_n
    have hcop_v : p ^ 2 ∣ v := by
      have hcop : Nat.Coprime (p ^ 2) u := (hp'.coprime_iff_not_dvd.mpr hnot_u).pow_left 2
      rw [← huv] at hpsq_n
      exact hcop.dvd_of_dvd_mul_left hpsq_n
    refine ⟨hp', fun q hq hpq => ?_, hcop_v⟩
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact (hp'.coprime_iff_not_dvd.mpr fun h =>
      hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h).symm).pow 2 2
  exact Nat.le_of_dvd hv_pos hdvd_sq

lemma sq_radical_le_unitExponentPart_mul (n : ℕ) (hn : 0 < n) :
    (radical n) ^ 2 ≤ unitExponentPart n * n := by
  set u := unitExponentPart n
  set v := n / u
  have hu_pos : 0 < u := unitExponentPart_pos n
  have hu_dvd : u ∣ n := unitExponentPart_dvd n
  have huv : u * v = n := Nat.mul_div_cancel' hu_dvd
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hn hu_dvd) hu_pos
  have hrad_le : radical n ≤ u * radical v := by
    calc radical n = radical (u * v) := by rw [huv]
      _ ≤ radical u * radical v := radical_mul_le u v hu_pos hv_pos
      _ ≤ u * radical v := Nat.mul_le_mul_right _ (radical_le_self u hu_pos)
  calc (radical n) ^ 2 ≤ (u * radical v) ^ 2 := Nat.pow_le_pow_left hrad_le 2
    _ = u ^ 2 * (radical v) ^ 2 := by ring
    _ ≤ u ^ 2 * v := Nat.mul_le_mul_left _ (sq_radical_div_le n hn)
    _ = u * (u * v) := by ring
    _ = u * n := by rw [huv]

/-- Binomial expansion when the perturbation squares to zero. -/
lemma add_pow_of_sq_eq_zero {R : Type*} [CommRing R] {c x : R} (hx : x ^ 2 = 0) :
    ∀ m : ℕ, (c + x) ^ m = c ^ m + (m : R) * c ^ (m - 1) * x
  | 0 => by simp
  | k + 1 => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp only [Nat.add_sub_cancel] at *
      have hmul : (c ^ (k + 1) + ((k + 1 : ℕ) : R) * c ^ k * x) * (c + x) =
          c ^ (k + 2) + ((k + 2 : ℕ) : R) * c ^ (k + 1) * x +
            ((k + 1 : ℕ) : R) * c ^ k * x ^ 2 := by
        push_cast
        ring
      rw [hmul, hx, mul_zero, add_zero]

/-- Elementary bound `∑ k ∈ Icc 1 N, (1 : ℚ) / k ^ 2 ≤ 2`. -/
private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · suffices hstrong : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 1 M, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 2 - 1 / (M : ℚ) by
      have h1 := hstrong N (Nat.pos_of_ne_zero hN0)
      have hpos : (0 : ℚ) ≤ 1 / (N : ℚ) := by positivity
      linarith
    intro M hM
    induction M with
    | zero => omega
    | succ M ihM =>
      rcases eq_or_ne M 0 with rfl | hM0
      · norm_num
      · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
        have hs : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : M + 1 ∉ Finset.Icc 1 M := by simp only [Finset.mem_Icc]; omega
        rw [hs, Finset.sum_insert hnm]
        have hIH := ihM hM1
        have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM1
        have h1 : (M : ℚ) * ((M : ℚ) + 1) ≤ ((M : ℚ) + 1) ^ 2 := by nlinarith
        have hrecip : (1 : ℚ) / ((M + 1 : ℕ) : ℚ) ^ 2 ≤
            1 / ((M : ℚ) * ((M : ℚ) + 1)) := by
          push_cast
          exact one_div_le_one_div_of_le (by positivity) h1
        have htele : 1 / ((M : ℚ) * ((M : ℚ) + 1)) =
            1 / (M : ℚ) - 1 / ((M + 1 : ℕ) : ℚ) := by
          push_cast
          field_simp
          ring
        linarith

/-- Sum of `1 / m ^ 2` over `5 ≤ m ≤ N` coprime to `6` is less than `1 / 7`. -/
private lemma sum_inv_sq_coprime6_lt (N : ℕ) :
    ∑ m ∈ (Finset.Icc 5 N).filter (fun m => Nat.Coprime m 6), (1 : ℚ) / (m : ℚ) ^ 2 < 1 / 7 := by
  let S1 : Finset ℕ := (Finset.Icc 1 N).image (fun k : ℕ => 6 * k - 1)
  let S2 : Finset ℕ := (Finset.Icc 1 N).image (fun k : ℕ => 6 * k + 1)
  have hsub : (Finset.Icc 5 N).filter (fun m => Nat.Coprime m 6) ⊆ S1 ∪ S2 := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hcop : m % 6 = 1 ∨ m % 6 = 5 := by
      have hm6 : Nat.gcd m 6 = 1 := hm.2
      have h2 : ¬ 2 ∣ m := fun h => by
        have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
        omega
      have h3 : ¬ 3 ∣ m := fun h => by
        have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
        omega
      omega
    rw [Finset.mem_union]
    rcases hcop with h1 | h5
    · right
      exact Finset.mem_image.mpr ⟨m / 6, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · left
      exact Finset.mem_image.mpr ⟨(m + 1) / 6, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hle1 : ∑ m ∈ (Finset.Icc 5 N).filter (fun m => Nat.Coprime m 6), (1 : ℚ) / (m : ℚ) ^ 2 ≤
      ∑ m ∈ S1 ∪ S2, (1 : ℚ) / (m : ℚ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hle2 : ∑ m ∈ S1 ∪ S2, (1 : ℚ) / (m : ℚ) ^ 2 ≤
      ∑ m ∈ S1, (1 : ℚ) / (m : ℚ) ^ 2 + ∑ m ∈ S2, (1 : ℚ) / (m : ℚ) ^ 2 := by
    have h := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun m : ℕ => (1 : ℚ) / (m : ℚ) ^ 2)
    have hnn : 0 ≤ ∑ m ∈ S1 ∩ S2, (1 : ℚ) / (m : ℚ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hA : ∑ m ∈ S1, (1 : ℚ) / (m : ℚ) ^ 2 ≤
      (1 / 25 : ℚ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (k : ℚ) ^ 2 := by
    calc ∑ m ∈ S1, (1 : ℚ) / (m : ℚ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / ((6 * k - 1 : ℕ) : ℚ) ^ 2 :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (25 * (k : ℚ) ^ 2) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have h5k : 5 * k ≤ 6 * k - 1 := by omega
          have h5k_q : (5 : ℚ) * (k : ℚ) ≤ ((6 * k - 1 : ℕ) : ℚ) := by exact_mod_cast h5k
          have hpos : (0 : ℚ) < (5 : ℚ) * (k : ℚ) := by positivity
          have hsq : 25 * (k : ℚ) ^ 2 ≤ ((6 * k - 1 : ℕ) : ℚ) ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by positivity) hsq
      _ = (1 / 25 : ℚ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (k : ℚ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
  have hB : ∑ m ∈ S2, (1 : ℚ) / (m : ℚ) ^ 2 ≤
      (1 / 36 : ℚ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (k : ℚ) ^ 2 := by
    calc ∑ m ∈ S2, (1 : ℚ) / (m : ℚ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / ((6 * k + 1 : ℕ) : ℚ) ^ 2 :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (36 * (k : ℚ) ^ 2) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have h6k : 6 * k ≤ 6 * k + 1 := by omega
          have h6k_q : (6 : ℚ) * (k : ℚ) ≤ ((6 * k + 1 : ℕ) : ℚ) := by exact_mod_cast h6k
          have hpos : (0 : ℚ) < (6 : ℚ) * (k : ℚ) := by positivity
          have hsq : 36 * (k : ℚ) ^ 2 ≤ ((6 * k + 1 : ℕ) : ℚ) ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by positivity) hsq
      _ = (1 / 36 : ℚ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℚ) / (k : ℚ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
  have hsum2 := sum_inv_sq_le_two N
  linarith

/-- Sum of proper divisors of `n`. -/
def properDivisorSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

/-- Good indices `n ∈ [n₀, N]` coprime to `6` with `3 * properDivisorSum n ≤ 2 * n`. -/
def goodCoprime6Set (n₀ N : ℕ) : Finset ℕ :=
  (Finset.Icc n₀ N).filter (fun n => 1 ≤ n ∧ Nat.Coprime n 6 ∧ 3 * properDivisorSum n ≤ 2 * n)

/-- Density lower bound: at least `N / 14` indices in `goodCoprime6Set n₀ N` once `N ≥ 21 * (n₀ + 2)`. -/
lemma card_goodCoprime6Set_ge (n₀ N : ℕ) (hN : 21 * (n₀ + 2) ≤ N) :
    ((N : ℝ) / 14) ≤ ((goodCoprime6Set n₀ N).card : ℝ) := by
  set S : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Nat.Coprime n 6)
  set bad : Finset ℕ := S.filter (fun n => 2 * n < 3 * properDivisorSum n)
  set good : Finset ℕ := S.filter (fun n => 3 * properDivisorSum n ≤ 2 * n)
  -- Step 1: lower bound S.card ≥ 2 * (N / 6)
  have hS_card : 2 * (N / 6) ≤ S.card := by
    let f1 : ℕ → ℕ := fun k => 6 * k + 1
    let f5 : ℕ → ℕ := fun k => 6 * k + 5
    have hdiv6 : 6 * (N / 6) ≤ N := Nat.mul_div_le N 6
    have hcop1 : ∀ k, Nat.Coprime (6 * k + 1) 6 := fun k =>
      Nat.coprime_of_dvd fun p hp hpa hpb => by
        have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpb k)).mp hpa
        exact hp.not_dvd_one h1
    have hcop5 : ∀ k, Nat.Coprime (6 * k + 5) 6 := fun k =>
      Nat.coprime_of_dvd fun p hp hpa hpb => by
        have h5 : p ∣ 5 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpb k)).mp hpa
        have h1 : p ∣ 1 := by simpa using Nat.dvd_gcd hpb h5
        exact hp.not_dvd_one h1
    have himg1 : (Finset.range (N / 6)).image f1 ⊆ S := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hk6 : 6 * (k + 1) ≤ 6 * (N / 6) := Nat.mul_le_mul_left 6 hk
      dsimp [f1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop1 k⟩
    have himg5 : (Finset.range (N / 6)).image f5 ⊆ S := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hk6 : 6 * (k + 1) ≤ 6 * (N / 6) := Nat.mul_le_mul_left 6 hk
      dsimp [f5]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop5 k⟩
    have hdisj : Disjoint ((Finset.range (N / 6)).image f1) ((Finset.range (N / 6)).image f5) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx5
      rcases Finset.mem_image.mp hx1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hx5 with ⟨k5, _, heq⟩
      dsimp [f1, f5] at heq
      omega
    have hcard1 : ((Finset.range (N / 6)).image f1).card = N / 6 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by dsimp [f1] at h; omega),
        Finset.card_range]
    have hcard5 : ((Finset.range (N / 6)).image f5).card = N / 6 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by dsimp [f5] at h; omega),
        Finset.card_range]
    calc 2 * (N / 6) = N / 6 + N / 6 := by ring
      _ = ((Finset.range (N / 6)).image f1 ∪ (Finset.range (N / 6)).image f5).card := by
          rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard5]
      _ ≤ S.card := Finset.card_le_card (Finset.union_subset himg1 himg5)
  -- Step 2: upper bound ∑ n ∈ S, (properDivisorSum n : ℚ) / n ≤ N / 7
  have hsum_ratio : ∑ n ∈ S, (properDivisorSum n : ℚ) / (n : ℚ) ≤ (N : ℚ) / 7 := by
    let M : Finset ℕ := (Finset.Icc 5 N).filter (fun m => Nat.Coprime m 6)
    have hsingle : ∀ n ∈ S, (properDivisorSum n : ℚ) / (n : ℚ) =
        ∑ m ∈ M.filter (fun m => m ∣ n), (1 : ℚ) / (m : ℚ) := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn_mem.1).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_mem.1).2
      have hn_cop : Nat.Coprime n 6 := hn_mem.2
      unfold properDivisorSum
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Nat.mem_properDivisors] at hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hn_pos
        have hm_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd.1
        have hm_cop : Nat.Coprime (n / d) 6 := hn_cop.coprime_dvd_left hm_dvd
        have hm_ge2 : 2 ≤ n / d := by
          have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd.1).symm
          by_contra hm_lt
          have hm_lt' : n / d < 2 := Nat.lt_of_not_le hm_lt
          cases hnd : n / d with
          | zero => rw [hnd, mul_zero] at hmul; omega
          | succ m =>
            cases m with
            | zero => rw [hnd, Nat.zero_add, mul_one] at hmul; exact hd.2.ne hmul.symm
            | succ _ => omega
        have hm_ge5 : 5 ≤ n / d := by
          have hdvd2 : ¬ 2 ∣ n / d := fun h => by
            have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
            rw [hm_cop.gcd_eq_one] at this; omega
          have hdvd3 : ¬ 3 ∣ n / d := fun h => by
            have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
            rw [hm_cop.gcd_eq_one] at this; omega
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hm_ge5, (Nat.div_le_self n d).trans hn_le⟩, hm_cop⟩, hm_dvd⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Nat.mem_properDivisors] at hd₁ hd₂
        have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁.1
        have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂.1
        have hm_pos : 0 < n / d₂ := Nat.div_pos hd₂.2.le (Nat.pos_of_dvd_of_pos hd₂.1 hn_pos)
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right hm_pos (h1.trans h2.symm)
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hm
        have hm_ge5 : 5 ≤ m := hm.1.1.1
        have hm_dvd : m ∣ n := hm.2
        refine ⟨n / m, Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hm_dvd, ?_⟩, ?_⟩
        · exact Nat.div_lt_self hn_pos (by omega)
        · exact Nat.div_div_self hm_dvd hn_pos.ne'
      · intro d hd
        rw [Nat.mem_properDivisors] at hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hn_pos
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1
        have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        have hmq : ((n / d : ℕ) : ℚ) ≠ 0 := by
          have : 0 < n / d := Nat.div_pos hd.2.le hd_pos
          exact_mod_cast this.ne'
        have hmul_q : (d : ℚ) * ((n / d : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hmul
        field_simp
        linarith
    have hswap : ∑ n ∈ S, (properDivisorSum n : ℚ) / (n : ℚ) =
        ∑ m ∈ M, ((S.filter (fun n => m ∣ n)).card : ℚ) * ((1 : ℚ) / (m : ℚ)) := by
      calc ∑ n ∈ S, (properDivisorSum n : ℚ) / (n : ℚ)
          = ∑ n ∈ S, ∑ m ∈ M.filter (fun m => m ∣ n), (1 : ℚ) / (m : ℚ) :=
            Finset.sum_congr rfl hsingle
        _ = ∑ n ∈ S, ∑ m ∈ M, (if m ∣ n then (1 : ℚ) / (m : ℚ) else 0) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.sum_filter]
        _ = ∑ m ∈ M, ∑ n ∈ S, (if m ∣ n then (1 : ℚ) / (m : ℚ) else 0) :=
            Finset.sum_comm
        _ = ∑ m ∈ M, ((S.filter (fun n => m ∣ n)).card : ℚ) * ((1 : ℚ) / (m : ℚ)) := by
            apply Finset.sum_congr rfl
            intro m _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hcard_mult : ∀ m ∈ M, ((S.filter (fun n => m ∣ n)).card : ℚ) ≤ (N : ℚ) / (m : ℚ) := by
      intro m hm
      have hm_pos : 0 < m := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        omega
      have hsub : S.filter (fun n => m ∣ n) ⊆ (Finset.Icc 1 (N / m)).image (fun k => m * k) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_image]
        refine ⟨n / m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hn.2⟩
        · exact Nat.div_pos (Nat.le_of_dvd hn.1.1.1 hn.2) hm_pos
        · exact Nat.div_le_div_right hn.1.1.2
      have hle_nat : (S.filter (fun n => m ∣ n)).card ≤ N / m := by
        calc (S.filter (fun n => m ∣ n)).card
            ≤ ((Finset.Icc 1 (N / m)).image (fun k => m * k)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (N / m)).card := Finset.card_image_le
          _ = N / m := by simp [Nat.card_Icc]
      have hle_q : ((S.filter (fun n => m ∣ n)).card : ℚ) ≤ ((N / m : ℕ) : ℚ) := by
        exact_mod_cast hle_nat
      have hdiv_q : ((N / m : ℕ) : ℚ) ≤ (N : ℚ) / (m : ℚ) := by
        have hmul : (N / m) * m ≤ N := Nat.div_mul_le_self N m
        have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
        rw [le_div_iff₀ hm_q]
        exact_mod_cast hmul
      exact hle_q.trans hdiv_q
    calc ∑ m ∈ M, ((S.filter (fun n => m ∣ n)).card : ℚ) * ((1 : ℚ) / (m : ℚ))
        ≤ ∑ m ∈ M, ((N : ℚ) / (m : ℚ)) * ((1 : ℚ) / (m : ℚ)) := by
          apply Finset.sum_le_sum
          intro m hm
          gcongr
          exact hcard_mult m hm
      _ = (N : ℚ) * ∑ m ∈ M, (1 : ℚ) / (m : ℚ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ ≤ (N : ℚ) * (1 / 7) := by
          gcongr
          exact (sum_inv_sq_coprime6_lt N).le
      _ = (N : ℚ) / 7 := by ring
  -- Step 3: Markov inequality on bad
  have hbad_card : (bad.card : ℚ) ≤ (3 / 14 : ℚ) * (N : ℚ) := by
    have hbad_sum : (bad.card : ℚ) * (2 / 3 : ℚ) ≤
        ∑ n ∈ bad, (properDivisorSum n : ℚ) / (n : ℚ) := by
      calc (bad.card : ℚ) * (2 / 3 : ℚ)
          = ∑ _n ∈ bad, (2 / 3 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ bad, (properDivisorSum n : ℚ) / (n : ℚ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn_mem := Finset.mem_filter.mp hn
            have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_mem.1).1).1
            have hn_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
            rw [div_le_div_iff₀ (by norm_num) hn_q]
            have hlt : 2 * n ≤ properDivisorSum n * 3 := by
              have := hn_mem.2
              omega
            exact_mod_cast hlt
    have hsub_sum : ∑ n ∈ bad, (properDivisorSum n : ℚ) / (n : ℚ) ≤
        ∑ n ∈ S, (properDivisorSum n : ℚ) / (n : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    linarith
  -- Step 4: combine to bound goodCoprime6Set n₀ N
  have hpart : good.card + bad.card = S.card := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      omega
    have hunion : good ∪ bad = S := by
      ext x
      simp only [good, bad, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases le_or_gt (3 * properDivisorSum x) (2 * x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hgood_filter : (good.filter (fun n => n₀ ≤ n)) ⊆ goodCoprime6Set n₀ N := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn.2, hn.1.1.1.2⟩,
      ⟨hn.1.1.1.1, hn.1.1.2, hn.1.2⟩⟩
  have hsmall_card : (good.filter (fun n => ¬ n₀ ≤ n)).card ≤ n₀ := by
    have hsub : good.filter (fun n => ¬ n₀ ≤ n) ⊆ Finset.range n₀ := by
      intro n hn
      rw [Finset.mem_filter] at hn
      exact Finset.mem_range.mpr (by omega)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hgood_split : (good.filter (fun n => n₀ ≤ n)).card +
      (good.filter (fun n => ¬ n₀ ≤ n)).card = good.card := by
    have hdisj : Disjoint (good.filter (fun n => n₀ ≤ n)) (good.filter (fun n => ¬ n₀ ≤ n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    have hunion : good.filter (fun n => n₀ ≤ n) ∪ good.filter (fun n => ¬ n₀ ≤ n) = good := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS_q : (N : ℚ) / 3 - 2 ≤ (S.card : ℚ) := by
    have hdiv : N < 6 * (N / 6 + 1) := Nat.lt_mul_div_succ N (by norm_num)
    have hdiv_q : (N : ℚ) < 6 * ((N / 6 : ℕ) : ℚ) + 6 := by exact_mod_cast hdiv
    have hS_q' : 2 * ((N / 6 : ℕ) : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS_card
    linarith
  have hgood_ge_q : (N : ℚ) / 14 ≤ ((goodCoprime6Set n₀ N).card : ℚ) := by
    have h1 : (good.card : ℚ) + (bad.card : ℚ) = (S.card : ℚ) := by exact_mod_cast hpart
    have h2 : ((good.filter (fun n => n₀ ≤ n)).card : ℚ) +
        ((good.filter (fun n => ¬ n₀ ≤ n)).card : ℚ) = (good.card : ℚ) := by
      exact_mod_cast hgood_split
    have h3 : ((good.filter (fun n => ¬ n₀ ≤ n)).card : ℚ) ≤ (n₀ : ℚ) := by
      exact_mod_cast hsmall_card
    have h4 : ((good.filter (fun n => n₀ ≤ n)).card : ℚ) ≤
        ((goodCoprime6Set n₀ N).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hgood_filter
    have hN_q : (21 : ℚ) * ((n₀ : ℚ) + 2) ≤ (N : ℚ) := by exact_mod_cast hN
    linarith
  have hgood_r := (Rat.cast_le (K := ℝ)).mpr hgood_ge_q
  push_cast at hgood_r
  exact hgood_r

end SharedHelpers

/-! ## Part 2: Silverman's (1988) Quantitative Non-Wieferich Primes Theorem -/

section NonWieferich

/-- A prime `p` is non-Wieferich base `a` if `p ∤ a` and `p ^ 2 ∤ a ^ (p - 1) - 1`. -/
def IsNonWieferich (a p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ a ∧ ¬ (p ^ 2 ∣ a ^ (p - 1) - 1)

/-- Number of non-Wieferich primes `p ≤ X` base `a`. -/
def nonWieferichCount (a X : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter (fun p =>
    p.Prime ∧ ¬ p ∣ a ∧ ¬ (p ^ 2 ∣ a ^ (p - 1) - 1))).card

private lemma pow_sub_one_dvd_pow_sub_one {a d n : ℕ} (hd : d ∣ n) :
    a ^ d - 1 ∣ a ^ n - 1 := by
  rcases hd with ⟨k, rfl⟩
  rw [pow_mul]
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [zero_pow hd0]
      cases k with
      | zero => simp
      | succ k => simp
  · rcases eq_or_ne (a ^ d) 0 with h0 | hpos
    · have : a ^ d ≥ 1 := Nat.one_le_pow d a (Nat.pos_of_ne_zero ha)
      omega
    · rw [← Int.natCast_dvd_natCast]
      have h1 : 1 ≤ a ^ d := Nat.one_le_pow d a (Nat.pos_of_ne_zero ha)
      have h2 : 1 ≤ (a ^ d) ^ k := Nat.one_le_pow k _ h1
      push_cast [h1, h2]
      simpa using sub_dvd_pow_sub_pow ((a ^ d : ℕ) : ℤ) 1 k

/-- Core divisibility lemma: any prime `p` dividing `a ^ n - 1` to the first power
(`p ∣ a ^ n - 1` and `¬ p ^ 2 ∣ a ^ n - 1`) is non-Wieferich base `a`. -/
lemma isNonWieferich_of_prime_dvd_pow_sub_one
    {a n p : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hp : p.Prime)
    (hdvd : p ∣ a ^ n - 1) (hnsq : ¬ p ^ 2 ∣ a ^ n - 1) :
    IsNonWieferich a p := by
  have hp_pos : 0 < p := hp.pos
  have ha_pow_pos : 1 ≤ a ^ n := Nat.one_le_pow n a ha
  have hnot_a : ¬ p ∣ a := by
    intro hpa
    have hpan : p ∣ a ^ n := hpa.pow (Nat.ne_of_gt hn)
    have hp1 : p ∣ 1 := by
      have hadd : a ^ n - 1 + 1 = a ^ n := Nat.sub_add_cancel ha_pow_pos
      exact (Nat.dvd_add_right hdvd).mp (hadd ▸ hpan)
    exact hp.not_dvd_one hp1
  refine ⟨hp, hnot_a, ?_⟩
  intro hW
  have : Fact p.Prime := ⟨hp⟩
  set d : ℕ := orderOf (a : ZMod p)
  have han_zmod : (a : ZMod p) ^ n = 1 := by
    have h0 : ((a ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a ^ n - 1) p).mpr hdvd
    have hadd : (a ^ n - 1 : ℕ) + 1 = a ^ n := Nat.sub_add_cancel ha_pow_pos
    have h1 := congrArg (fun x : ℕ => (x : ZMod p)) hadd
    push_cast at h1
    rw [h0, zero_add] at h1
    exact h1.symm
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one han_zmod
  have hd_pos : 0 < d := by
    have hfin : IsOfFinOrder (a : ZMod p) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, han_zmod⟩
    exact hfin.orderOf_pos
  have ha_ne_zmod : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact hnot_a
  have hflt : (a : ZMod p) ^ (p - 1) = 1 := by
    simpa [Nat.card_zmod] using ZMod.pow_card_sub_one_eq_one ha_ne_zmod
  have hd_dvd_p1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have had_dvd_an : a ^ d - 1 ∣ a ^ n - 1 := pow_sub_one_dvd_pow_sub_one hd_dvd_n
  have hnsq_d : ¬ p ^ 2 ∣ a ^ d - 1 := fun h => hnsq (h.trans had_dvd_an)
  have hdvd_d : p ∣ a ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have had_pos : 1 ≤ a ^ d := Nat.one_le_pow d a ha
    have hpow : (a : ZMod p) ^ d = 1 := pow_orderOf_eq_one (a : ZMod p)
    have hadd : (a ^ d - 1 : ℕ) + 1 = a ^ d := Nat.sub_add_cancel had_pos
    have h1 := congrArg (fun x : ℕ => (x : ZMod p)) hadd
    push_cast at h1
    rw [← h1] at hpow
    exact add_right_cancel (b := (1 : ZMod p)) (hpow.trans (zero_add 1).symm)
  set k : ℕ := (a ^ d - 1) / p
  have had_eq : a ^ d = 1 + p * k := by
    have had_pos : 1 ≤ a ^ d := Nat.one_le_pow d a ha
    have hpk : p * k = a ^ d - 1 := Nat.mul_div_cancel' hdvd_d
    omega
  have hnot_k : ¬ p ∣ k := by
    intro hpk
    apply hnsq_d
    rcases hpk with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hpk' : p * k = a ^ d - 1 := Nat.mul_div_cancel' hdvd_d
    rw [← hpk', ht]
    ring
  set m : ℕ := (p - 1) / d
  have hm_eq : d * m = p - 1 := Nat.mul_div_cancel' hd_dvd_p1
  have hm_pos : 1 ≤ m := by
    have hp2 : 2 ≤ p := hp.two_le
    by_contra hm0
    have hm_zero : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hm0)
    rw [hm_zero, mul_zero] at hm_eq
    omega
  have hm_lt : m < p := by
    have hp2 : 2 ≤ p := hp.two_le
    have hle : m ≤ p - 1 := hm_eq ▸ Nat.le_mul_of_pos_left m hd_pos
    omega
  have hnot_m : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm_pos hm_lt
  let x : ZMod (p ^ 2) := (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))
  have hx2 : x ^ 2 = 0 := by
    have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    calc x ^ 2 = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 := by
          dsimp [x]; push_cast; ring
      _ = 0 := by rw [h0, zero_mul]
  have had_zmod : (a : ZMod (p ^ 2)) ^ d = 1 + x := by
    have h := congrArg (fun t : ℕ => (t : ZMod (p ^ 2))) had_eq
    push_cast at h
    simpa [x] using h
  have hap1_zmod : (a : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    have ha_p1_pos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a ha
    have h0 : ((a ^ (p - 1) - 1 : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff (a ^ (p - 1) - 1) (p ^ 2)).mpr hW
    have hadd : (a ^ (p - 1) - 1 : ℕ) + 1 = a ^ (p - 1) := Nat.sub_add_cancel ha_p1_pos
    have h1 := congrArg (fun t : ℕ => (t : ZMod (p ^ 2))) hadd
    push_cast at h1
    rw [h0, zero_add] at h1
    exact h1.symm
  have hpow_zmod : (a : ZMod (p ^ 2)) ^ (p - 1) = 1 + (m : ZMod (p ^ 2)) * x := by
    rw [← hm_eq, pow_mul, had_zmod, add_pow_of_sq_eq_zero hx2 m, one_pow, one_pow, mul_one]
  have hmx_zero : ((m * p * k : ℕ) : ZMod (p ^ 2)) = 0 := by
    have h1 : (1 : ZMod (p ^ 2)) + (m : ZMod (p ^ 2)) * x = 1 := hpow_zmod.symm.trans hap1_zmod
    have h2 : (m : ZMod (p ^ 2)) * x = 0 :=
      add_left_cancel (a := (1 : ZMod (p ^ 2))) (h1.trans (add_zero 1).symm)
    simpa [x, mul_assoc] using h2
  have hp2_dvd : p ^ 2 ∣ m * p * k := (ZMod.natCast_eq_zero_iff (m * p * k) (p ^ 2)).mp hmx_zero
  have hp_dvd_mk : p ∣ m * k := by
    have hrew : m * p * k = p * (m * k) := by ring
    rw [sq, hrew] at hp2_dvd
    exact (Nat.mul_dvd_mul_iff_left hp_pos).mp hp2_dvd
  rcases hp.dvd_mul.mp hp_dvd_mk with hpm | hpk
  · exact hnot_m hpm
  · exact hnot_k hpk

/-- ABC lower bound on `unitExponentPart (a ^ n - 1)`. -/
private lemma abc_unitExponentPart_pow_sub_one (hABC : OAI.ExplicitABCBound)
    {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    ((a ^ n : ℕ) : ℝ) ^ 3 ≤
      (OAI.cutoff (1 / 7) : ℝ) ^ 7 * (a : ℝ) ^ 8 * (unitExponentPart (a ^ n - 1) : ℝ) ^ 4 := by
  have han_gt1 : 1 < a ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn) (by omega)
  have han_sub_pos : 0 < a ^ n - 1 := Nat.sub_pos_of_lt han_gt1
  have habc := hABC (1 / 7) (by norm_num) 1 (a ^ n - 1) (a ^ n)
    Nat.one_pos han_sub_pos (Nat.add_sub_of_le han_gt1.le) (Nat.coprime_one_left _)
  have hrad_le : radical (1 * (a ^ n - 1) * a ^ n) ≤ radical (a ^ n - 1) * a := by
    rw [one_mul]
    calc radical ((a ^ n - 1) * a ^ n)
        ≤ radical (a ^ n - 1) * radical (a ^ n) :=
          radical_mul_le (a ^ n - 1) (a ^ n) han_sub_pos (by positivity)
      _ ≤ radical (a ^ n - 1) * radical a :=
          Nat.mul_le_mul_left _ (radical_pow_le a n (by omega))
      _ ≤ radical (a ^ n - 1) * a :=
          Nat.mul_le_mul_left _ (radical_le_self a (by omega))
  set C : ℝ := (OAI.cutoff (1 / 7) : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have habc' : ((a ^ n : ℕ) : ℝ) ≤
      C * ((radical (a ^ n - 1) : ℝ) * (a : ℝ)) ^ ((8 : ℝ) / 7) := by
    have hexp : (1 : ℝ) + 1 / 7 = (8 : ℝ) / 7 := by norm_num
    rw [hexp] at habc
    refine habc.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
    gcongr
    exact_mod_cast hrad_le
  have hpow7 : ((a ^ n : ℕ) : ℝ) ^ 7 ≤
      C ^ 7 * ((radical (a ^ n - 1) : ℝ) * (a : ℝ)) ^ 8 := by
    have h1 := pow_le_pow_left₀ (by positivity) habc' 7
    rw [mul_pow] at h1
    have hrad_nn : 0 ≤ (radical (a ^ n - 1) : ℝ) * (a : ℝ) := by positivity
    have hrpow : (((radical (a ^ n - 1) : ℝ) * (a : ℝ)) ^ ((8 : ℝ) / 7)) ^ (7 : ℕ) =
        ((radical (a ^ n - 1) : ℝ) * (a : ℝ)) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrad_nn]
      norm_num
    simpa [hrpow] using h1
  have hsq_rad : ((radical (a ^ n - 1) : ℝ) ^ 2) ≤
      (unitExponentPart (a ^ n - 1) : ℝ) * ((a ^ n : ℕ) : ℝ) := by
    have h1 := sq_radical_le_unitExponentPart_mul (a ^ n - 1) han_sub_pos
    have h2 : unitExponentPart (a ^ n - 1) * (a ^ n - 1) ≤
        unitExponentPart (a ^ n - 1) * a ^ n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact_mod_cast h1.trans h2
  have hpow8 : (radical (a ^ n - 1) : ℝ) ^ 8 ≤
      (unitExponentPart (a ^ n - 1) : ℝ) ^ 4 * ((a ^ n : ℕ) : ℝ) ^ 4 := by
    have h4 := pow_le_pow_left₀ (by positivity) hsq_rad 4
    have hlhs : ((radical (a ^ n - 1) : ℝ) ^ 2) ^ 4 = (radical (a ^ n - 1) : ℝ) ^ 8 := by ring
    have hrhs : ((unitExponentPart (a ^ n - 1) : ℝ) * ((a ^ n : ℕ) : ℝ)) ^ 4 =
        (unitExponentPart (a ^ n - 1) : ℝ) ^ 4 * ((a ^ n : ℕ) : ℝ) ^ 4 := by ring
    linarith [h4]
  have hcomb : ((a ^ n : ℕ) : ℝ) ^ 7 ≤
      C ^ 7 * (a : ℝ) ^ 8 * (unitExponentPart (a ^ n - 1) : ℝ) ^ 4 * ((a ^ n : ℕ) : ℝ) ^ 4 := by
    calc ((a ^ n : ℕ) : ℝ) ^ 7
        ≤ C ^ 7 * ((radical (a ^ n - 1) : ℝ) ^ 8 * (a : ℝ) ^ 8) := by
          simpa [mul_pow] using hpow7
      _ ≤ C ^ 7 * (((unitExponentPart (a ^ n - 1) : ℝ) ^ 4 * ((a ^ n : ℕ) : ℝ) ^ 4) *
            (a : ℝ) ^ 8) := by
          gcongr
      _ = C ^ 7 * (a : ℝ) ^ 8 * (unitExponentPart (a ^ n - 1) : ℝ) ^ 4 * ((a ^ n : ℕ) : ℝ) ^ 4 := by
          ring
  have han4_pos : 0 < ((a ^ n : ℕ) : ℝ) ^ 4 := by positivity
  have hsplit : ((a ^ n : ℕ) : ℝ) ^ 7 = ((a ^ n : ℕ) : ℝ) ^ 3 * ((a ^ n : ℕ) : ℝ) ^ 4 := by ring
  rw [hsplit] at hcomb
  exact le_of_mul_le_mul_right hcomb han4_pos

private lemma primitive_prime_exists_nonWieferich (hABC : OAI.ExplicitABCBound)
    {a : ℕ} (ha : 2 ≤ a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 3 * properDivisorSum n ≤ 2 * n →
      ∃ p : ℕ, p ∣ unitExponentPart (a ^ n - 1) ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧
        ¬ p ^ 2 ∣ a ^ n - 1 ∧ ∀ d ∈ n.properDivisors, ¬ p ∣ a ^ d - 1 := by
  set C : ℝ := (OAI.cutoff (1 / 7) : ℝ)
  set M : ℕ := ⌈(C ^ 7 * (a : ℝ) ^ 8) ^ 3⌉₊ + 1
  refine ⟨Nat.clog 2 M + 1, fun n hn hD => ?_⟩
  have hn_pos : 1 ≤ n := by omega
  have han_gt1 : 1 < a ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn_pos) (by omega)
  have han_sub_pos : 0 < a ^ n - 1 := Nat.sub_pos_of_lt han_gt1
  set u := unitExponentPart (a ^ n - 1)
  by_contra hno
  push Not at hno
  have hu_le : u ≤ a ^ properDivisorSum n := by
    have hu_dvd_prod : u ∣ ∏ d ∈ n.properDivisors, (a ^ d - 1) := by
      unfold u unitExponentPart
      refine prod_prime_pow_dvd fun p hp => ?_
      have hp_mem := Finset.mem_filter.mp hp
      have hp' := Nat.prime_of_mem_primeFactors hp_mem.1
      have hpdvd_an : p ∣ a ^ n - 1 := (Nat.mem_primeFactors.mp hp_mem.1).2.1
      have hpu : p ∣ u := (prime_dvd_unitExponentPart_iff han_sub_pos hp').mpr ⟨hpdvd_an, hp_mem.2⟩
      obtain ⟨d, hd, hpd⟩ := hno p hpu hp' hpdvd_an hp_mem.2
      refine ⟨hp', fun q hq hpq => ?_, hpd.trans (Finset.dvd_prod_of_mem _ hd)⟩
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact hp'.coprime_iff_not_dvd.mpr fun h =>
        hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h).symm
    have hprod_pos : 0 < ∏ d ∈ n.properDivisors, (a ^ d - 1) := by
      apply Finset.prod_pos
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 (by omega)
      exact Nat.sub_pos_of_lt (Nat.one_lt_pow hd_pos.ne' (by omega))
    have hle1 : u ≤ ∏ d ∈ n.properDivisors, (a ^ d - 1) := Nat.le_of_dvd hprod_pos hu_dvd_prod
    have hle2 : ∏ d ∈ n.properDivisors, (a ^ d - 1) ≤ ∏ d ∈ n.properDivisors, a ^ d :=
      Finset.prod_le_prod fun d _ => Nat.sub_le _ _
    have hle3 : ∏ d ∈ n.properDivisors, a ^ d = a ^ properDivisorSum n := by
      unfold properDivisorSum
      rw [Finset.prod_pow_eq_pow_sum]
    exact hle1.trans (hle2.trans hle3.le)
  have habc := abc_unitExponentPart_pow_sub_one hABC ha hn_pos
  have hu_r : (u : ℝ) ≤ (a : ℝ) ^ properDivisorSum n := by exact_mod_cast hu_le
  have hpow_le : (a : ℝ) ^ (3 * n) ≤ C ^ 7 * (a : ℝ) ^ 8 * (a : ℝ) ^ (4 * properDivisorSum n) := by
    calc (a : ℝ) ^ (3 * n)
        = ((a ^ n : ℕ) : ℝ) ^ 3 := by push_cast; ring
      _ ≤ C ^ 7 * (a : ℝ) ^ 8 * (u : ℝ) ^ 4 := habc
      _ ≤ C ^ 7 * (a : ℝ) ^ 8 * ((a : ℝ) ^ properDivisorSum n) ^ 4 := by gcongr
      _ = C ^ 7 * (a : ℝ) ^ 8 * (a : ℝ) ^ (4 * properDivisorSum n) := by
          rw [← pow_mul]; ring
  have hexp_diff : n ≤ 3 * (3 * n - 4 * properDivisorSum n) := by omega
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have h4D_le : 4 * properDivisorSum n ≤ 3 * n := by omega
  have hdiff_r : (a : ℝ) ^ (3 * n - 4 * properDivisorSum n) ≤ C ^ 7 * (a : ℝ) ^ 8 := by
    have hmul : (a : ℝ) ^ (3 * n - 4 * properDivisorSum n) * (a : ℝ) ^ (4 * properDivisorSum n) =
        (a : ℝ) ^ (3 * n) := by
      rw [← pow_add, Nat.sub_add_cancel h4D_le]
    have hpos_pow : 0 < (a : ℝ) ^ (4 * properDivisorSum n) := by positivity
    rw [← hmul] at hpow_le
    exact le_of_mul_le_mul_right hpow_le hpos_pow
  have hpow3 : (a : ℝ) ^ n ≤ (C ^ 7 * (a : ℝ) ^ 8) ^ 3 := by
    calc (a : ℝ) ^ n
        ≤ (a : ℝ) ^ (3 * (3 * n - 4 * properDivisorSum n)) := pow_le_pow_right₀ ha_ge1 hexp_diff
      _ = ((a : ℝ) ^ (3 * n - 4 * properDivisorSum n)) ^ 3 := by rw [← pow_mul]; ring
      _ ≤ (C ^ 7 * (a : ℝ) ^ 8) ^ 3 := pow_le_pow_left₀ (by positivity) hdiff_r 3
  have h2n_lt : (M : ℝ) ≤ (a : ℝ) ^ n := by
    have hM_le_2n : M ≤ 2 ^ n := by
      have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) M
      exact hclog.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2n_le_an : (2 : ℝ) ^ n ≤ (a : ℝ) ^ n := by
      exact_mod_cast Nat.pow_le_pow_left ha n
    have hM_le_2nr : (M : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hM_le_2n
    exact hM_le_2nr.trans h2n_le_an
  have hceil : (C ^ 7 * (a : ℝ) ^ 8) ^ 3 < (M : ℝ) := by
    have h1 := Nat.le_ceil ((C ^ 7 * (a : ℝ) ^ 8) ^ 3)
    have h2 : (⌈(C ^ 7 * (a : ℝ) ^ 8) ^ 3⌉₊ : ℝ) < (M : ℝ) := by
      have hlt : ⌈(C ^ 7 * (a : ℝ) ^ 8) ^ 3⌉₊ < M := Nat.lt_succ_self _
      exact_mod_cast hlt
    linarith
  linarith

/-- **Silverman's (1988) Quantitative Non-Wieferich Primes Theorem** from `ExplicitABCBound`:
for every `a ≥ 2`, there exist explicit `c > 0` and `X₀` such that for all `X ≥ X₀`,
`nonWieferichCount a X ≥ c * Real.log X`. -/
theorem silverman_nonWieferich_quantitative (hABC : OAI.ExplicitABCBound)
    {a : ℕ} (ha : 2 ≤ a) :
    ∃ (c : ℝ) (X₀ : ℕ), 0 < c ∧
      ∀ X ≥ X₀, c * Real.log (X : ℝ) ≤ (nonWieferichCount a X : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := primitive_prime_exists_nonWieferich hABC ha
  set N₀ : ℕ := max (21 * (n₀ + 2)) 1
  set X₀ : ℕ := a ^ N₀
  refine ⟨1 / (28 * Real.log (a : ℝ)), X₀, ?_, ?_⟩
  · have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    positivity
  · intro X hX
    have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos (by omega) N₀) hX
    set N : ℕ := Nat.log a X
    have hN_ge : N₀ ≤ N := Nat.le_log_of_pow_le (by omega) hX
    have hN_ge21 : 21 * (n₀ + 2) ≤ N := le_trans (le_max_left _ _) hN_ge
    have haN_le : a ^ N ≤ X := Nat.pow_log_le_self a hX_pos.ne'
    have hX_lt : X < a ^ (N + 1) := Nat.lt_pow_succ_log_self (by omega) X
    have hpick : ∀ n ∈ goodCoprime6Set n₀ N,
        ∃ p : ℕ, IsNonWieferich a p ∧ p ≤ X ∧ orderOf (a : ZMod p) = n := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn_ge : n₀ ≤ n := (Finset.mem_Icc.mp hn_mem.1).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_mem.1).2
      have hn_pos : 1 ≤ n := hn_mem.2.1
      have hn_D : 3 * properDivisorSum n ≤ 2 * n := hn_mem.2.2.2
      obtain ⟨p, _, hp, hpdvd, hnsq, hprim⟩ := hn₀ n hn_ge hn_D
      have hnw : IsNonWieferich a p :=
        isNonWieferich_of_prime_dvd_pow_sub_one (by omega) hn_pos hp hpdvd hnsq
      have han_gt1 : 1 < a ^ n := Nat.one_lt_pow (Nat.ne_of_gt hn_pos) (by omega)
      have hp_le : p ≤ X := by
        have h1 : p ≤ a ^ n - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt han_gt1) hpdvd
        have h2 : a ^ n ≤ a ^ N := Nat.pow_le_pow_right (by omega) hn_le
        omega
      have hord : orderOf (a : ZMod p) = n := by
        have : Fact p.Prime := ⟨hp⟩
        have han_zmod : (a : ZMod p) ^ n = 1 := by
          have h0 : ((a ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a ^ n - 1) p).mpr hpdvd
          have hadd : (a ^ n - 1 : ℕ) + 1 = a ^ n := Nat.sub_add_cancel han_gt1.le
          have h1 := congrArg (fun x : ℕ => (x : ZMod p)) hadd
          push_cast at h1
          rw [h0, zero_add] at h1
          exact h1.symm
        have hdvd_n : orderOf (a : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one han_zmod
        have hord_pos : 0 < orderOf (a : ZMod p) :=
          (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, han_zmod⟩).orderOf_pos
        by_contra hne
        have hlt : orderOf (a : ZMod p) < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd_n) hne
        have hd_mem : orderOf (a : ZMod p) ∈ n.properDivisors :=
          Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt⟩
        apply hprim (orderOf (a : ZMod p)) hd_mem
        rw [← ZMod.natCast_eq_zero_iff]
        have hpow : (a : ZMod p) ^ orderOf (a : ZMod p) = 1 := pow_orderOf_eq_one (a : ZMod p)
        have had_pos : 1 ≤ a ^ orderOf (a : ZMod p) := Nat.one_le_pow _ a (by omega)
        have hadd : (a ^ orderOf (a : ZMod p) - 1 : ℕ) + 1 = a ^ orderOf (a : ZMod p) :=
          Nat.sub_add_cancel had_pos
        have h1 := congrArg (fun x : ℕ => (x : ZMod p)) hadd
        push_cast at h1
        rw [← h1] at hpow
        exact add_right_cancel (b := (1 : ZMod p)) (hpow.trans (zero_add 1).symm)
      exact ⟨p, hnw, hp_le, hord⟩
    choose f hf_nw hf_le hf_ord using fun (n : ℕ) (hn : n ∈ goodCoprime6Set n₀ N) => hpick n hn
    have hinj : ∀ n₁ ∈ goodCoprime6Set n₀ N, ∀ n₂ ∈ goodCoprime6Set n₀ N,
        (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0) n₁ =
        (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0) n₂ → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ heq
      simp only [hn₁, hn₂, ↓reduceDIte] at heq
      have h1 := hf_ord n₁ hn₁
      have h2 := hf_ord n₂ hn₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have himg : (goodCoprime6Set n₀ N).image
        (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0) ⊆
        (Finset.range (X + 1)).filter (fun p =>
          p.Prime ∧ ¬ p ∣ a ∧ ¬ (p ^ 2 ∣ a ^ (p - 1) - 1)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
      simp only [hn, ↓reduceDIte]
      have hnw := hf_nw n hn
      have hle := hf_le n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnw⟩
    have hcard_le : (goodCoprime6Set n₀ N).card ≤ nonWieferichCount a X := by
      unfold nonWieferichCount
      calc (goodCoprime6Set n₀ N).card
          = ((goodCoprime6Set n₀ N).image
              (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card himg
    have hgood_ge := card_goodCoprime6Set_ge n₀ N hN_ge21
    have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN_ge
    have hlog_bound : Real.log (X : ℝ) ≤ 2 * (N : ℝ) * Real.log (a : ℝ) := by
      have hX_lt_r : (X : ℝ) < (a : ℝ) ^ (N + 1) := by exact_mod_cast hX_lt
      have hX_rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
      have h1 : Real.log (X : ℝ) ≤ Real.log ((a : ℝ) ^ (N + 1)) :=
        Real.log_le_log hX_rpos hX_lt_r.le
      rw [Real.log_pow] at h1
      have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : N + 1 ≤ 2 * N := by omega
        exact_mod_cast this
      have hloga_nn : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
      calc Real.log (X : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * Real.log (a : ℝ) := h1
        _ ≤ 2 * (N : ℝ) * Real.log (a : ℝ) := mul_le_mul_of_nonneg_right hN1 hloga_nn
    have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    have hcount_r : ((goodCoprime6Set n₀ N).card : ℝ) ≤ (nonWieferichCount a X : ℝ) := by
      exact_mod_cast hcard_le
    calc (1 / (28 * Real.log (a : ℝ))) * Real.log (X : ℝ)
        ≤ (1 / (28 * Real.log (a : ℝ))) * (2 * (N : ℝ) * Real.log (a : ℝ)) := by
          gcongr
      _ = (N : ℝ) / 14 := by
          field_simp
          ring
      _ ≤ ((goodCoprime6Set n₀ N).card : ℝ) := hgood_ge
      _ ≤ (nonWieferichCount a X : ℝ) := hcount_r

/-- Corollary: assuming `ExplicitABCBound`, for every `a ≥ 2` there are infinitely many
non-Wieferich primes base `a`. -/
theorem silverman_infinitely_many_nonWieferich (hABC : OAI.ExplicitABCBound)
    {a : ℕ} (ha : 2 ≤ a) :
    { p : ℕ | IsNonWieferich a p }.Infinite := by
  obtain ⟨c, X₀, hc, hbound⟩ := silverman_nonWieferich_quantitative hABC ha
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨X, hXc⟩ := exists_nat_gt (max (X₀ : ℝ) (Real.exp (((B : ℝ) + 2) / c)))
  have hX_ge : X₀ ≤ X := by
    have : (X₀ : ℝ) < (X : ℝ) := lt_of_le_of_lt (le_max_left _ _) hXc
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hlog_gt : ((B : ℝ) + 2) / c < Real.log (X : ℝ) := by
    have h1 : Real.exp (((B : ℝ) + 2) / c) < (X : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hXc
    rw [← Real.log_exp (((B : ℝ) + 2) / c)]
    exact Real.log_lt_log (Real.exp_pos _) h1
  have hcount_gt : (B : ℝ) + 1 < (nonWieferichCount a X : ℝ) := by
    have hb := hbound X hX_ge
    have hcm : (B : ℝ) + 2 < c * Real.log (X : ℝ) := by
      have := mul_lt_mul_of_pos_left hlog_gt hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hB1_lt : B + 1 < nonWieferichCount a X := by exact_mod_cast hcount_gt
  set F := (Finset.range (X + 1)).filter (fun p =>
    p.Prime ∧ ¬ p ∣ a ∧ ¬ (p ^ 2 ∣ a ^ (p - 1) - 1))
  have hnot_sub : ¬ F ⊆ Finset.range (B + 1) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    change nonWieferichCount a X ≤ B + 1 at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨p, hpF, hp_nmem⟩ := hnot_sub
  rw [Finset.mem_filter] at hpF
  rw [Finset.mem_range] at hp_nmem
  exact ⟨p, hpF.2, by omega⟩

end NonWieferich

/-! ## Part 3: Quadratic Extension `R[φ]` and Fibonacci/Wall–Sun–Sun Arithmetic -/

section FibonacciExtension

/-- Quadratic ring `R[φ]` where `φ^2 = φ + 1`, represented as pairs `(a, b)` for `a + b * φ`. -/
@[ext]
private structure FibExt (R : Type*) where
  a : R
  b : R
  deriving DecidableEq

private def fibExtZero {R : Type*} [Zero R] : FibExt R := ⟨0, 0⟩
private def fibExtOne {R : Type*} [Zero R] [One R] : FibExt R := ⟨1, 0⟩

private def fibExtAdd {R : Type*} [Add R] (x y : FibExt R) : FibExt R :=
  ⟨x.a + y.a, x.b + y.b⟩

private def fibExtNeg {R : Type*} [Neg R] (x : FibExt R) : FibExt R :=
  ⟨-x.a, -x.b⟩

private def fibExtSub {R : Type*} [Sub R] (x y : FibExt R) : FibExt R :=
  ⟨x.a - y.a, x.b - y.b⟩

private def fibExtMul {R : Type*} [CommRing R] (x y : FibExt R) : FibExt R :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

private def fibExtNsmul {R : Type*} [CommRing R] : ℕ → FibExt R → FibExt R
  | 0, _ => fibExtZero
  | n + 1, x => fibExtAdd (fibExtNsmul n x) x

private def fibExtZsmul {R : Type*} [CommRing R] : ℤ → FibExt R → FibExt R
  | .ofNat n, x => fibExtNsmul n x
  | .negSucc n, x => fibExtNeg (fibExtNsmul (n + 1) x)

private def fibExtNpow {R : Type*} [CommRing R] : ℕ → FibExt R → FibExt R
  | 0, _ => fibExtOne
  | n + 1, x => fibExtMul (fibExtNpow n x) x

private instance {R : Type*} [CommRing R] : CommRing (FibExt R) where
  zero := fibExtZero
  one := fibExtOne
  add := fibExtAdd
  neg := fibExtNeg
  sub := fibExtSub
  mul := fibExtMul
  nsmul := fibExtNsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := fibExtZsmul
  zsmul_zero' _ := rfl
  zsmul_succ' n x := by
    change fibExtZsmul (.ofNat (n + 1)) x = fibExtAdd (fibExtZsmul (.ofNat n) x) x
    rfl
  zsmul_neg' n x := by
    change fibExtZsmul (.negSucc n) x = fibExtNeg (fibExtZsmul (.ofNat (n + 1)) x)
    rfl
  npow := fibExtNpow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  add_assoc x y z := by
    change fibExtAdd (fibExtAdd x y) z = fibExtAdd x (fibExtAdd y z)
    ext <;> dsimp [fibExtAdd] <;> ring
  zero_add x := by
    change fibExtAdd fibExtZero x = x
    ext <;> dsimp [fibExtAdd, fibExtZero] <;> ring
  add_zero x := by
    change fibExtAdd x fibExtZero = x
    ext <;> dsimp [fibExtAdd, fibExtZero] <;> ring
  neg_add_cancel x := by
    change fibExtAdd (fibExtNeg x) x = fibExtZero
    ext <;> dsimp [fibExtAdd, fibExtNeg, fibExtZero] <;> ring
  add_comm x y := by
    change fibExtAdd x y = fibExtAdd y x
    ext <;> dsimp [fibExtAdd] <;> ring
  mul_assoc x y z := by
    change fibExtMul (fibExtMul x y) z = fibExtMul x (fibExtMul y z)
    ext <;> dsimp [fibExtMul] <;> ring
  one_mul x := by
    change fibExtMul fibExtOne x = x
    ext <;> dsimp [fibExtMul, fibExtOne] <;> ring
  mul_one x := by
    change fibExtMul x fibExtOne = x
    ext <;> dsimp [fibExtMul, fibExtOne] <;> ring
  left_distrib x y z := by
    change fibExtMul x (fibExtAdd y z) = fibExtAdd (fibExtMul x y) (fibExtMul x z)
    ext <;> dsimp [fibExtAdd, fibExtMul] <;> ring
  right_distrib x y z := by
    change fibExtMul (fibExtAdd x y) z = fibExtAdd (fibExtMul x z) (fibExtMul y z)
    ext <;> dsimp [fibExtAdd, fibExtMul] <;> ring
  zero_mul x := by
    change fibExtMul fibExtZero x = fibExtZero
    ext <;> dsimp [fibExtMul, fibExtZero] <;> ring
  mul_zero x := by
    change fibExtMul x fibExtZero = fibExtZero
    ext <;> dsimp [fibExtMul, fibExtZero] <;> ring
  mul_comm x y := by
    change fibExtMul x y = fibExtMul y x
    ext <;> dsimp [fibExtMul] <;> ring
  sub_eq_add_neg x y := by
    change fibExtSub x y = fibExtAdd x (fibExtNeg y)
    ext <;> dsimp [fibExtSub, fibExtAdd, fibExtNeg] <;> ring

@[simp] private lemma fibExt_zero_a {R : Type*} [CommRing R] : (0 : FibExt R).a = 0 := rfl
@[simp] private lemma fibExt_zero_b {R : Type*} [CommRing R] : (0 : FibExt R).b = 0 := rfl
@[simp] private lemma fibExt_one_a {R : Type*} [CommRing R] : (1 : FibExt R).a = 1 := rfl
@[simp] private lemma fibExt_one_b {R : Type*} [CommRing R] : (1 : FibExt R).b = 0 := rfl
@[simp] private lemma fibExt_add_a {R : Type*} [CommRing R] (x y : FibExt R) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma fibExt_add_b {R : Type*} [CommRing R] (x y : FibExt R) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma fibExt_neg_a {R : Type*} [CommRing R] (x : FibExt R) : (-x).a = -x.a := rfl
@[simp] private lemma fibExt_neg_b {R : Type*} [CommRing R] (x : FibExt R) : (-x).b = -x.b := rfl
@[simp] private lemma fibExt_sub_a {R : Type*} [CommRing R] (x y : FibExt R) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma fibExt_sub_b {R : Type*} [CommRing R] (x y : FibExt R) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma fibExt_mul_a {R : Type*} [CommRing R] (x y : FibExt R) :
    (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] private lemma fibExt_mul_b {R : Type*} [CommRing R] (x y : FibExt R) :
    (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl

private def scalar {R : Type*} [Zero R] (r : R) : FibExt R := ⟨r, 0⟩

@[simp] private lemma scalar_zero {R : Type*} [CommRing R] : (scalar (0 : R)) = 0 := rfl
@[simp] private lemma scalar_one {R : Type*} [CommRing R] : (scalar (1 : R)) = 1 := rfl
@[simp] private lemma scalar_add {R : Type*} [CommRing R] (r s : R) :
    scalar (r + s) = scalar r + scalar s := by ext <;> simp [scalar]
@[simp] private lemma scalar_neg {R : Type*} [CommRing R] (r : R) :
    scalar (-r) = -scalar r := by ext <;> simp [scalar]
@[simp] private lemma scalar_sub {R : Type*} [CommRing R] (r s : R) :
    scalar (r - s) = scalar r - scalar s := by ext <;> simp [scalar]
@[simp] private lemma scalar_mul {R : Type*} [CommRing R] (r s : R) :
    scalar (r * s) = scalar r * scalar s := by ext <;> simp [scalar]
@[simp] private lemma scalar_pow {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    scalar (r ^ n) = (scalar r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

private lemma fibExt_natCast {R : Type*} [CommRing R] (n : ℕ) :
    (n : FibExt R) = scalar (n : R) := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, scalar_zero]
  | succ n ih =>
    rw [Nat.cast_succ, ih, Nat.cast_succ, scalar_add, scalar_one]

private instance fibExt_charP {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (FibExt R) p where
  cast_eq_zero_iff n := by
    rw [fibExt_natCast, FibExt.ext_iff]
    simp [scalar, CharP.cast_eq_zero_iff R p]

private def phi {R : Type*} [CommRing R] : FibExt R := ⟨0, 1⟩
private def psi {R : Type*} [CommRing R] : FibExt R := ⟨1, -1⟩
private def delta {R : Type*} [CommRing R] : FibExt R := ⟨-1, 2⟩

private lemma phi_sq {R : Type*} [CommRing R] : (phi : FibExt R) ^ 2 = phi + 1 := by
  ext <;> simp [phi, pow_two]

private lemma phi_mul_phi_sub_one {R : Type*} [CommRing R] :
    (phi : FibExt R) * (phi - 1) = 1 := by
  ext <;> simp [phi]

private lemma phi_mul_psi {R : Type*} [CommRing R] : (phi : FibExt R) * psi = -1 := by
  ext <;> simp [phi, psi]

private lemma delta_eq {R : Type*} [CommRing R] : (delta : FibExt R) = 2 * phi - 1 := by
  rw [show (2 : FibExt R) = ((2 : ℕ) : FibExt R) by norm_num, fibExt_natCast 2]
  ext <;> simp [delta, phi, scalar]

private lemma delta_sq {R : Type*} [CommRing R] : (delta : FibExt R) ^ 2 = scalar 5 := by
  rw [pow_two]
  ext <;> simp [delta, scalar] <;> norm_num

private lemma phi_pow_eq {R : Type*} [CommRing R] :
    ∀ n : ℕ, 1 ≤ n → (phi : FibExt R) ^ n = ⟨(Nat.fib (n - 1) : R), (Nat.fib n : R)⟩
  | 0, h => by omega
  | 1, _ => by simp [phi]
  | n + 2, _ => by
    have ih := phi_pow_eq (R := R) (n + 1) (by omega)
    rw [pow_succ, ih]
    ext
    · simp [phi]
    · simp [phi, Nat.fib_add_two]

private lemma psi_pow_eq {R : Type*} [CommRing R] :
    ∀ n : ℕ, 1 ≤ n → (psi : FibExt R) ^ n = ⟨(Nat.fib (n + 1) : R), -(Nat.fib n : R)⟩
  | 0, h => by omega
  | 1, _ => by simp [psi]
  | n + 2, _ => by
    have ih := psi_pow_eq (R := R) (n + 1) (by omega)
    rw [pow_succ, ih]
    ext
    · simp only [fibExt_mul_a, psi, Nat.fib_add_two, Nat.cast_add]; ring
    · simp only [fibExt_mul_b, psi, Nat.fib_add_two, Nat.cast_add]; ring

/-- Lucas numbers `L_n = F_{n+1} + F_{n-1}` for `n ≥ 1`, `L_0 = 2`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | n + 1 => Nat.fib (n + 2) + Nat.fib n

lemma lucas_sq_add_four_of_odd {n : ℕ} (hn_pos : 1 ≤ n) (hn_odd : n % 2 = 1) :
    (lucas n) ^ 2 + 4 = 5 * (Nat.fib n) ^ 2 := by
  have hphi := phi_pow_eq (R := ℤ) n hn_pos
  have hpsi := psi_pow_eq (R := ℤ) n hn_pos
  have hadd : (phi : FibExt ℤ) ^ n + psi ^ n = scalar (lucas n : ℤ) := by
    rw [hphi, hpsi]
    cases n with
    | zero => omega
    | succ k =>
      ext
      · simp only [fibExt_add_a, scalar, lucas, Nat.add_sub_cancel]
        rw [add_comm]
        push_cast
        rfl
      · simp [scalar]
  have hsub : (phi : FibExt ℤ) ^ n - psi ^ n = scalar (Nat.fib n : ℤ) * delta := by
    rw [hphi, hpsi]
    have hfib_sub : (Nat.fib (n - 1) : ℤ) - (Nat.fib (n + 1) : ℤ) = -(Nat.fib n : ℤ) := by
      cases n with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.fib_add_two, Nat.cast_add]
        ring
    ext
    · simp only [fibExt_sub_a, fibExt_mul_a, scalar, delta]
      rw [hfib_sub]; ring
    · simp only [fibExt_sub_b, fibExt_mul_b, scalar, delta]
      ring
  have hid : ((phi : FibExt ℤ) ^ n + psi ^ n) ^ 2 - ((phi : FibExt ℤ) ^ n - psi ^ n) ^ 2 =
      4 * ((phi : FibExt ℤ) * psi) ^ n := by ring
  rw [hadd, hsub, phi_mul_psi] at hid
  have hneg : (-1 : FibExt ℤ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hn_odd)
  rw [hneg] at hid
  have hlhs_sq : (scalar (Nat.fib n : ℤ) * (delta : FibExt ℤ)) ^ 2 =
      scalar (5 * (Nat.fib n : ℤ) ^ 2) := by
    rw [mul_pow, delta_sq, ← scalar_pow, ← scalar_mul]
    ring_nf
  have hrhs_4 : (4 : FibExt ℤ) * (-1) = scalar (-4 : ℤ) := by
    rw [show (4 : FibExt ℤ) = ((4 : ℕ) : FibExt ℤ) by norm_num,
      fibExt_natCast 4, ← scalar_one, ← scalar_neg, ← scalar_mul]
    norm_num
  rw [hlhs_sq, ← scalar_pow, ← scalar_sub, hrhs_4] at hid
  have ha := congrArg FibExt.a hid
  have ha' : (lucas n : ℤ) ^ 2 - 5 * (Nat.fib n : ℤ) ^ 2 = -4 := by
    simpa [scalar] using ha
  have hint : ((lucas n : ℤ) ^ 2 + 4) = (5 * (Nat.fib n : ℤ) ^ 2) := by
    linarith
  exact_mod_cast hint

lemma fib_mod_two_iff_not_dvd_three : ∀ n : ℕ, Nat.fib n % 2 = 0 ↔ 3 ∣ n := by
  intro n
  have hmod3 : ∀ k : ℕ,
      Nat.fib (3 * k) % 2 = 0 ∧ Nat.fib (3 * k + 1) % 2 = 1 ∧ Nat.fib (3 * k + 2) % 2 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h0 : Nat.fib (3 * (k + 1)) = Nat.fib (3 * k + 1) + Nat.fib (3 * k + 2) := by
        rw [show 3 * (k + 1) = (3 * k + 1) + 2 by ring, Nat.fib_add_two]
      have h1 : Nat.fib (3 * (k + 1) + 1) = Nat.fib (3 * k + 2) + Nat.fib (3 * (k + 1)) := by
        rw [show 3 * (k + 1) + 1 = (3 * k + 2) + 2 by ring, Nat.fib_add_two]
        ring_nf
      have h2 : Nat.fib (3 * (k + 1) + 2) = Nat.fib (3 * (k + 1)) + Nat.fib (3 * (k + 1) + 1) := by
        rw [Nat.fib_add_two]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  have hq := hmod3 (n / 3)
  have hr : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
  · rw [hr, h0, add_zero]
    constructor
    · intro _; exact Nat.dvd_mul_right 3 _
    · intro _; exact hq.1
  · rw [hr, h1]
    constructor
    · intro heq; omega
    · intro hdvd; omega
  · rw [hr, h2]
    constructor
    · intro heq; omega
    · intro hdvd; omega

lemma factPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Wall–Sun–Sun index `p - (p / 5)`. -/
def wallSunSunIndex (p : ℕ) : ℕ :=
  ((p : ℤ) - @legendreSym 5 factPrime5 (p : ℤ)).toNat

lemma wallSunSunIndex_eq_cases {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    (@legendreSym 5 factPrime5 (p : ℤ) = 1 ∧ wallSunSunIndex p = p - 1) ∨
      (@legendreSym 5 factPrime5 (p : ℤ) = -1 ∧ wallSunSunIndex p = p + 1) := by
  have : Fact (Nat.Prime 5) := factPrime5
  have hp_mod5 : ((p : ℤ) : ZMod 5) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h5p : 5 ∣ p := Int.natCast_dvd_natCast.mp h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p).symm
  rcases @legendreSym.eq_one_or_neg_one 5 factPrime5 (p : ℤ) hp_mod5 with h1 | hm1
  · left
    refine ⟨h1, ?_⟩
    unfold wallSunSunIndex
    rw [h1]
    have hp_ge1 : 1 ≤ p := hp.one_le
    omega
  · right
    refine ⟨hm1, ?_⟩
    unfold wallSunSunIndex
    rw [hm1]
    omega

lemma prime_dvd_fib_wallSunSunIndex {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    p ∣ Nat.fib (wallSunSunIndex p) := by
  have hfp : Fact p.Prime := ⟨hp⟩
  have hf5 : Fact (Nat.Prime 5) := factPrime5
  have hqr : legendreSym p 5 = @legendreSym 5 factPrime5 (p : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hp2
  have hpow5 : ((5 : ZMod p) ^ (p / 2)) = (@legendreSym 5 factPrime5 (p : ℤ) : ZMod p) := by
    rw [← hqr]
    exact_mod_cast (legendreSym.eq_pow p 5).symm
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_div : 2 * (p / 2) + 1 = p := by omega
  have hdelta_p : (delta : FibExt (ZMod p)) ^ p =
      scalar (@legendreSym 5 factPrime5 (p : ℤ) : ZMod p) * delta := by
    calc (delta : FibExt (ZMod p)) ^ p
        = delta ^ (2 * (p / 2) + 1) := by rw [hp_div]
      _ = (delta ^ 2) ^ (p / 2) * delta := by rw [pow_add, pow_mul, pow_one]
      _ = (scalar (5 : ZMod p)) ^ (p / 2) * delta := by rw [delta_sq]
      _ = scalar ((5 : ZMod p) ^ (p / 2)) * delta := by rw [scalar_pow]
      _ = scalar (@legendreSym 5 factPrime5 (p : ℤ) : ZMod p) * delta := by rw [hpow5]
  have hdelta_frob : (delta : FibExt (ZMod p)) ^ p = 2 * (phi : FibExt (ZMod p)) ^ p - 1 := by
    rw [delta_eq, sub_eq_add_neg, add_pow_char]
    have h2p : (2 * (phi : FibExt (ZMod p))) ^ p = 2 * (phi : FibExt (ZMod p)) ^ p := by
      rw [mul_pow, show (2 : FibExt (ZMod p)) = ((2 : ℕ) : FibExt (ZMod p)) by norm_num,
        fibExt_natCast 2, ← scalar_pow]
      have h2mod : ((2 : ℕ) : ZMod p) ^ p = ((2 : ℕ) : ZMod p) := ZMod.pow_card 2
      rw [h2mod, ← fibExt_natCast 2]
    have hm1p : (-1 : FibExt (ZMod p)) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hp_odd)
    rw [h2p, hm1p, ← sub_eq_add_neg]
  have htwo_unit : IsUnit ((2 : ℕ) : ZMod p) := by
    have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      intro h2p
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p)
    exact h2ne.isUnit
  have htwo_cancel : ∀ x y : FibExt (ZMod p), 2 * x = 2 * y → x = y := by
    intro x y hxy
    have hmul := congrArg (fun z => scalar ((2 : ℕ) : ZMod p)⁻¹ * z) hxy
    have hinv : scalar ((2 : ℕ) : ZMod p)⁻¹ * (2 : FibExt (ZMod p)) = 1 := by
      rw [show (2 : FibExt (ZMod p)) = ((2 : ℕ) : FibExt (ZMod p)) by norm_num,
        fibExt_natCast 2, ← scalar_mul, ZMod.inv_mul_of_unit _ htwo_unit, scalar_one]
    simpa only [← mul_assoc, hinv, one_mul] using hmul
  rcases wallSunSunIndex_eq_cases hp hp2 hp5 with ⟨h1, hidx⟩ | ⟨hm1, hidx⟩
  · have hphip : (phi : FibExt (ZMod p)) ^ p = phi := by
      apply htwo_cancel
      have heq := hdelta_frob.symm.trans hdelta_p
      rw [h1, Int.cast_one, scalar_one, one_mul, delta_eq] at heq
      exact sub_left_inj.mp heq
    have hphi_p1 : (phi : FibExt (ZMod p)) ^ (p - 1) = 1 := by
      have hp_ge1 : 1 ≤ p := hp.one_le
      have hmul : (phi : FibExt (ZMod p)) ^ p * (phi - 1) = phi * (phi - 1) := by
        rw [hphip]
      have hp_pow : (phi : FibExt (ZMod p)) ^ p = (phi : FibExt (ZMod p)) ^ (p - 1 + 1) :=
        congrArg (fun e : ℕ => (phi : FibExt (ZMod p)) ^ e) (Nat.sub_add_cancel hp_ge1).symm
      rw [hp_pow, pow_succ, mul_assoc, phi_mul_phi_sub_one, mul_one] at hmul
      exact hmul
    rw [hidx]
    have hp2_le : 2 ≤ p := hp.two_le
    have hpow := phi_pow_eq (R := ZMod p) (p - 1) (by omega)
    rw [hphi_p1] at hpow
    have hb := congrArg FibExt.b hpow
    simp only [fibExt_one_b] at hb
    exact (ZMod.natCast_eq_zero_iff (Nat.fib (p - 1)) p).mp hb.symm
  · have hphip : (phi : FibExt (ZMod p)) ^ p = psi := by
      apply htwo_cancel
      have heq := hdelta_frob.symm.trans hdelta_p
      rw [hm1, Int.cast_neg, Int.cast_one, scalar_neg, scalar_one, neg_one_mul, delta_eq] at heq
      have hpsi_rel : -(2 * (phi : FibExt (ZMod p)) - 1) = 2 * psi - 1 := by
        rw [show (2 : FibExt (ZMod p)) = ((2 : ℕ) : FibExt (ZMod p)) by norm_num, fibExt_natCast 2]
        ext <;> simp [phi, psi, scalar]; ring
      rw [hpsi_rel] at heq
      exact sub_left_inj.mp heq
    have hphi_p1 : (phi : FibExt (ZMod p)) ^ (p + 1) = -1 := by
      rw [pow_succ', hphip, phi_mul_psi]
    rw [hidx]
    have hpow := phi_pow_eq (R := ZMod p) (p + 1) (by omega)
    rw [hphi_p1] at hpow
    have hb := congrArg FibExt.b hpow
    simp only [fibExt_neg_b, fibExt_one_b, neg_zero] at hb
    exact (ZMod.natCast_eq_zero_iff (Nat.fib (p + 1)) p).mp hb.symm

end FibonacciExtension

/-! ## Part 4: Quantitative Non-Wall–Sun–Sun (Fibonacci–Wieferich) Primes Theorem -/

section NonWallSunSun

/-- A prime `p` is non-Wall–Sun–Sun if `p ≠ 2, 5` and `p ^ 2 ∤ F_{p - (p/5)}`. -/
def IsNonWallSunSun (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ (p ^ 2 ∣ Nat.fib (wallSunSunIndex p))

/-- Number of non-Wall–Sun–Sun primes `p ≤ X`. -/
def nonWallSunSunCount (X : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter (fun p =>
    p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ (p ^ 2 ∣ Nat.fib (wallSunSunIndex p)))).card

private def rankOfApparition (p : ℕ) : ℕ :=
  open Classical in if h : ∃ k : ℕ, 0 < k ∧ p ∣ Nat.fib k then Nat.find h else 0

private lemma rankOfApparition_spec {p n : ℕ} (hn : 0 < n) (hdvd : p ∣ Nat.fib n) :
    0 < rankOfApparition p ∧ p ∣ Nat.fib (rankOfApparition p) ∧
      ∀ k : ℕ, 0 < k → p ∣ Nat.fib k → rankOfApparition p ∣ k := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ p ∣ Nat.fib k := ⟨n, hn, hdvd⟩
  have hr_eq : rankOfApparition p = Nat.find hex := by
    simp only [rankOfApparition, hex, ↓reduceDIte]
  have hspec := Nat.find_spec hex
  rw [← hr_eq] at hspec
  refine ⟨hspec.1, hspec.2, fun k hk hpk => ?_⟩
  have hgcd_pos : 0 < Nat.gcd (rankOfApparition p) k := Nat.gcd_pos_of_pos_left k hspec.1
  have hgcd_dvd : p ∣ Nat.fib (Nat.gcd (rankOfApparition p) k) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hspec.2 hpk
  have hmin : rankOfApparition p ≤ Nat.gcd (rankOfApparition p) k := by
    rw [hr_eq]
    exact Nat.find_min' hex ⟨by rwa [← hr_eq], by rwa [← hr_eq]⟩
  have hle : Nat.gcd (rankOfApparition p) k ≤ rankOfApparition p :=
    Nat.gcd_le_left k hspec.1
  have heq : Nat.gcd (rankOfApparition p) k = rankOfApparition p := le_antisymm hle hmin
  rw [← heq]
  exact Nat.gcd_dvd_right (rankOfApparition p) k

/-- Core Wall–Sun–Sun divisibility lemma: any prime `p ≠ 2, 5` dividing `F_n` to the first
power (`p ∣ F_n` and `¬ p ^ 2 ∣ F_n`) is non-Wall–Sun–Sun. -/
lemma isNonWallSunSun_of_prime_dvd_fib
    {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hdvd : p ∣ Nat.fib n) (hnsq : ¬ p ^ 2 ∣ Nat.fib n) :
    IsNonWallSunSun p := by
  refine ⟨hp, hp2, hp5, ?_⟩
  intro hWSS
  set m := wallSunSunIndex p
  have hm_ge2 : 2 ≤ m := by
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · have := hp.two_le; omega
    rcases wallSunSunIndex_eq_cases hp hp2 hp5 with ⟨_, hidx⟩ | ⟨_, hidx⟩ <;> omega
  have hm_dvd : p ∣ Nat.fib m := prime_dvd_fib_wallSunSunIndex hp hp2 hp5
  obtain ⟨hd_pos, hd_dvd_fib, hd_min⟩ := rankOfApparition_spec (by omega : 0 < n) hdvd
  set d := rankOfApparition p
  have hd_dvd_n : d ∣ n := hd_min n (by omega) hdvd
  have hd_dvd_m : d ∣ m := hd_min m (by omega) hm_dvd
  have hfib_d_dvd_n : Nat.fib d ∣ Nat.fib n := Nat.fib_dvd _ _ hd_dvd_n
  have hnsq_d : ¬ p ^ 2 ∣ Nat.fib d := fun h => hnsq (h.trans hfib_d_dvd_n)
  set q := m / d
  have hqm : d * q = m := Nat.mul_div_cancel' hd_dvd_m
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_zero : q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le hq0)
    rw [hq_zero, mul_zero] at hqm
    omega
  have hnot_q : ¬ p ∣ q := by
    intro hpq
    have hpm : p ∣ m := hpq.trans ⟨d, by linarith⟩
    rcases wallSunSunIndex_eq_cases hp hp2 hp5 with ⟨_, hidx⟩ | ⟨_, hidx⟩
    · dsimp [m] at hpm
      rw [hidx] at hpm
      have hp_pos : 0 < p := hp.pos
      have hlt : p - 1 < p := by omega
      exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hpm
    · dsimp [m] at hpm
      rw [hidx] at hpm
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hpm
      exact hp.not_dvd_one hp1
  have hnot_c : ¬ p ∣ Nat.fib (d - 1) := by
    have hcop : Nat.Coprime (Nat.fib (d - 1)) (Nat.fib d) := by
      have := Nat.fib_coprime_fib_succ (d - 1)
      rwa [Nat.sub_add_cancel hd_pos] at this
    intro hpc
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpc hd_dvd_fib)
  set k := Nat.fib d / p
  have hfib_d_eq : Nat.fib d = p * k := (Nat.mul_div_cancel' hd_dvd_fib).symm
  have hnot_k : ¬ p ∣ k := by
    intro hpk
    apply hnsq_d
    rcases hpk with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hfib_d_eq, ht]
    ring
  let c : FibExt (ZMod (p ^ 2)) := scalar (Nat.fib (d - 1) : ZMod (p ^ 2))
  let x : FibExt (ZMod (p ^ 2)) := ⟨0, (p * k : ZMod (p ^ 2))⟩
  have hx2 : x ^ 2 = 0 := by
    have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    have hpk2 : ((p * k : ZMod (p ^ 2)) * (p * k : ZMod (p ^ 2))) = 0 := by
      have hrew : (p : ZMod (p ^ 2)) * k * ((p : ZMod (p ^ 2)) * k) =
          ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) ^ 2 := by
        push_cast; ring
      rw [hrew, h0, zero_mul]
    rw [pow_two x]
    ext
    · simp only [fibExt_mul_a, x, zero_mul, zero_add, fibExt_zero_a]
      exact hpk2
    · simp only [fibExt_mul_b, x, zero_mul, mul_zero, add_zero, zero_add, fibExt_zero_b]
      exact hpk2
  have hphi_d : (phi : FibExt (ZMod (p ^ 2))) ^ d = c + x := by
    rw [phi_pow_eq d hd_pos]
    ext
    · simp [c, x, scalar]
    · simp [c, x, scalar, hfib_d_eq]
  have hphi_m : (phi : FibExt (ZMod (p ^ 2))) ^ m =
      c ^ q + (q : FibExt (ZMod (p ^ 2))) * c ^ (q - 1) * x := by
    rw [← hqm, pow_mul, hphi_d, add_pow_of_sq_eq_zero hx2 q]
  have hfib_m_zero : ((Nat.fib m : ℕ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff (Nat.fib m) (p ^ 2)).mpr hWSS
  have hb := congrArg FibExt.b hphi_m
  rw [phi_pow_eq m (by omega)] at hb
  simp only [fibExt_add_b] at hb
  have hc_pow : (c ^ (q - 1)).a = (Nat.fib (d - 1) : ZMod (p ^ 2)) ^ (q - 1) ∧
      (c ^ (q - 1)).b = 0 := by
    have : c ^ (q - 1) = scalar ((Nat.fib (d - 1) : ZMod (p ^ 2)) ^ (q - 1)) := by
      dsimp [c]; rw [← scalar_pow]
    rw [this]; exact ⟨rfl, rfl⟩
  have hcq_b : (c ^ q).b = 0 := by
    have : c ^ q = scalar ((Nat.fib (d - 1) : ZMod (p ^ 2)) ^ q) := by
      dsimp [c]; rw [← scalar_pow]
    rw [this]; rfl
  have hqc_eq : ((q : FibExt (ZMod (p ^ 2))) * c ^ (q - 1) * x).b =
      ((q * (Nat.fib (d - 1)) ^ (q - 1) * p * k : ℕ) : ZMod (p ^ 2)) := by
    rw [fibExt_natCast q]
    have hqcb := hc_pow.2
    have hqca := hc_pow.1
    simp only [fibExt_mul_b, fibExt_mul_a, scalar, x, hqca, hqcb]
    push_cast
    ring
  rw [hcq_b, zero_add, hqc_eq, hfib_m_zero] at hb
  have hp2_dvd : p ^ 2 ∣ q * (Nat.fib (d - 1)) ^ (q - 1) * p * k :=
    (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp hb.symm
  have hp_dvd_prod : p ∣ q * (Nat.fib (d - 1)) ^ (q - 1) * k := by
    have hrew : q * (Nat.fib (d - 1)) ^ (q - 1) * p * k =
        p * (q * (Nat.fib (d - 1)) ^ (q - 1) * k) := by ring
    rw [sq, hrew] at hp2_dvd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_dvd
  rcases hp.dvd_mul.mp hp_dvd_prod with hpqc | hpk
  · rcases hp.dvd_mul.mp hpqc with hpq | hpc_pow
    · exact hnot_q hpq
    · exact hnot_c (hp.dvd_of_dvd_pow hpc_pow)
  · exact hnot_k hpk

/-- ABC lower bound on `unitExponentPart (Nat.fib n)` for `1 ≤ n` with `Nat.Coprime n 6`. -/
private lemma abc_unitExponentPart_fib (hABC : OAI.ExplicitABCBound)
    {n : ℕ} (hn : 1 ≤ n) (hcop6 : Nat.Coprime n 6) :
    ((Nat.fib n : ℕ) : ℝ) ^ 6 ≤
      (OAI.cutoff (1 / 15) : ℝ) ^ 15 * (500 : ℝ) ^ 8 * (unitExponentPart (Nat.fib n) : ℝ) ^ 8 := by
  have hn_odd : n % 2 = 1 := by
    by_contra hev
    have h2n : 2 ∣ n := by omega
    have := Nat.dvd_gcd h2n (by decide : 2 ∣ 6)
    rw [hcop6.gcd_eq_one] at this; omega
  have hn_not3 : ¬ 3 ∣ n := by
    intro h3n
    have := Nat.dvd_gcd h3n (by decide : 3 ∣ 6)
    rw [hcop6.gcd_eq_one] at this; omega
  have hfib_odd : Nat.fib n % 2 = 1 := by
    have hne : Nat.fib n % 2 ≠ 0 := fun h => hn_not3 ((fib_mod_two_iff_not_dvd_three n).mp h)
    omega
  have hfib_pos : 0 < Nat.fib n := Nat.fib_pos.mpr hn
  have hluc_eq : (lucas n) ^ 2 + 4 = 5 * (Nat.fib n) ^ 2 :=
    lucas_sq_add_four_of_odd hn hn_odd
  have hluc_odd : lucas n % 2 = 1 := by
    have hfib_sq_mod : (Nat.fib n) ^ 2 % 2 = 1 := by
      rw [sq, Nat.mul_mod, hfib_odd]
    have h5f_mod : (5 * (Nat.fib n) ^ 2) % 2 = 1 := by
      rw [Nat.mul_mod, hfib_sq_mod]
    have hsq : ((lucas n) ^ 2) % 2 = 1 := by omega
    rw [sq, Nat.mul_mod] at hsq
    rcases Nat.mod_two_eq_zero_or_one (lucas n) with h0 | h1
    · rw [h0] at hsq; simp at hsq
    · exact h1
  have hluc_pos : 0 < lucas n := by
    by_contra hl0
    have : lucas n = 0 := by omega
    rw [this] at hluc_odd
    omega
  have hcop_luc4 : Nat.Coprime (lucas n ^ 2) 4 := by
    refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
    have hp_ge : 2 ≤ p := hp.two_le
    have hp_le : p ≤ 4 := Nat.le_of_dvd (by decide) hpb
    have hp2 : p = 2 := by
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
      · rfl
      · revert hpb; decide
      · exfalso; exact absurd hp (by decide)
    subst hp2
    have h2l : 2 ∣ lucas n := hp.dvd_of_dvd_pow hpa
    omega
  have habc := hABC (1 / 15) (by norm_num) (lucas n ^ 2) 4 (5 * (Nat.fib n) ^ 2)
    (pow_pos hluc_pos 2) (by decide) hluc_eq hcop_luc4
  have hrad_le : radical (lucas n ^ 2 * 4 * (5 * (Nat.fib n) ^ 2)) ≤
      10 * lucas n * radical (Nat.fib n) := by
    have h4 : radical 4 = 2 := by
      have hpf : (4 : ℕ).primeFactors = {2} := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 (by decide),
          Nat.Prime.primeFactors Nat.prime_two]
      simp [radical, hpf]
    have h5 : radical 5 = 5 := by
      have hpf : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by decide)
      simp [radical, hpf]
    calc radical (lucas n ^ 2 * 4 * (5 * (Nat.fib n) ^ 2))
        ≤ radical (lucas n ^ 2 * 4) * radical (5 * (Nat.fib n) ^ 2) :=
          radical_mul_le _ _ (by positivity) (by positivity)
      _ ≤ (radical (lucas n ^ 2) * radical 4) * (radical 5 * radical ((Nat.fib n) ^ 2)) :=
          Nat.mul_le_mul (radical_mul_le _ _ (by positivity) (by decide))
            (radical_mul_le _ _ (by decide) (by positivity))
      _ ≤ (radical (lucas n) * 2) * (5 * radical (Nat.fib n)) := by
          rw [h4, h5]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_right 2 (radical_pow_le (lucas n) 2 hluc_pos))
            (Nat.mul_le_mul_left 5 (radical_pow_le (Nat.fib n) 2 hfib_pos))
      _ ≤ (lucas n * 2) * (5 * radical (Nat.fib n)) := by
          gcongr
          exact radical_le_self (lucas n) hluc_pos
      _ = 10 * lucas n * radical (Nat.fib n) := by ring
  set C : ℝ := (OAI.cutoff (1 / 15) : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have habc' : ((5 * (Nat.fib n) ^ 2 : ℕ) : ℝ) ≤
      C * (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ ((16 : ℝ) / 15) := by
    have hexp : (1 : ℝ) + 1 / 15 = (16 : ℝ) / 15 := by norm_num
    rw [hexp] at habc
    refine habc.trans (mul_le_mul_of_nonneg_left ?_ hC_nn)
    gcongr
    exact_mod_cast hrad_le
  have hpow15 : (5 : ℝ) ^ 15 * (Nat.fib n : ℝ) ^ 30 ≤
      C ^ 15 * (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ 16 := by
    have h1 := pow_le_pow_left₀ (by positivity) habc' 15
    have hrad_nn : 0 ≤ 10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ) := by positivity
    have hrpow : ((10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ ((16 : ℝ) / 15)) ^ (15 : ℕ) =
        (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ (16 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrad_nn]
      norm_num
    rw [mul_pow, hrpow] at h1
    have hlhs : ((5 * (Nat.fib n) ^ 2 : ℕ) : ℝ) ^ 15 =
        (5 : ℝ) ^ 15 * (Nat.fib n : ℝ) ^ 30 := by
      push_cast; ring
    linarith [h1]
  have hsq_rad : (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ 2 ≤
      500 * (unitExponentPart (Nat.fib n) : ℝ) * (Nat.fib n : ℝ) ^ 3 := by
    have hluc_le : (lucas n : ℝ) ^ 2 ≤ 5 * (Nat.fib n : ℝ) ^ 2 := by
      have : (lucas n) ^ 2 ≤ 5 * (Nat.fib n) ^ 2 := by omega
      exact_mod_cast this
    have hrad_sq : (radical (Nat.fib n) : ℝ) ^ 2 ≤
        (unitExponentPart (Nat.fib n) : ℝ) * (Nat.fib n : ℝ) := by
      exact_mod_cast sq_radical_le_unitExponentPart_mul (Nat.fib n) hfib_pos
    calc (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ 2
        = 100 * (lucas n : ℝ) ^ 2 * (radical (Nat.fib n) : ℝ) ^ 2 := by ring
      _ ≤ 100 * (5 * (Nat.fib n : ℝ) ^ 2) * ((unitExponentPart (Nat.fib n) : ℝ) * (Nat.fib n : ℝ)) := by
          gcongr
      _ = 500 * (unitExponentPart (Nat.fib n) : ℝ) * (Nat.fib n : ℝ) ^ 3 := by ring
  have hpow16 : (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ 16 ≤
      (500 : ℝ) ^ 8 * (unitExponentPart (Nat.fib n) : ℝ) ^ 8 * (Nat.fib n : ℝ) ^ 24 := by
    have h8 := pow_le_pow_left₀ (by positivity) hsq_rad 8
    have hlhs : ((10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ 2) ^ 8 =
        (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ 16 := by ring
    have hrhs : (500 * (unitExponentPart (Nat.fib n) : ℝ) * (Nat.fib n : ℝ) ^ 3) ^ 8 =
        (500 : ℝ) ^ 8 * (unitExponentPart (Nat.fib n) : ℝ) ^ 8 * (Nat.fib n : ℝ) ^ 24 := by ring
    linarith [h8]
  have hcomb : (5 : ℝ) ^ 15 * (Nat.fib n : ℝ) ^ 30 ≤
      C ^ 15 * (500 : ℝ) ^ 8 * (unitExponentPart (Nat.fib n) : ℝ) ^ 8 * (Nat.fib n : ℝ) ^ 24 := by
    calc (5 : ℝ) ^ 15 * (Nat.fib n : ℝ) ^ 30
        ≤ C ^ 15 * (10 * (lucas n : ℝ) * (radical (Nat.fib n) : ℝ)) ^ 16 := hpow15
      _ ≤ C ^ 15 * ((500 : ℝ) ^ 8 * (unitExponentPart (Nat.fib n) : ℝ) ^ 8 * (Nat.fib n : ℝ) ^ 24) := by
          gcongr
      _ = C ^ 15 * (500 : ℝ) ^ 8 * (unitExponentPart (Nat.fib n) : ℝ) ^ 8 * (Nat.fib n : ℝ) ^ 24 := by
          ring
  have hfib_rpos : 0 < (Nat.fib n : ℝ) ^ 24 := by positivity
  have h1_le_5 : (Nat.fib n : ℝ) ^ 30 ≤ (5 : ℝ) ^ 15 * (Nat.fib n : ℝ) ^ 30 := by
    have : (1 : ℝ) ≤ (5 : ℝ) ^ 15 := by norm_num
    nlinarith [show (0 : ℝ) ≤ (Nat.fib n : ℝ) ^ 30 by positivity]
  have hsplit : (Nat.fib n : ℝ) ^ 30 = (Nat.fib n : ℝ) ^ 6 * (Nat.fib n : ℝ) ^ 24 := by ring
  have hcomb' := h1_le_5.trans hcomb
  rw [hsplit] at hcomb'
  exact le_of_mul_le_mul_right hcomb' hfib_rpos

private def phiReal : ℝ := (1 + Real.sqrt 5) / 2

private lemma phiReal_sq : phiReal ^ 2 = phiReal + 1 := by
  unfold phiReal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma one_lt_phiReal : 1 < phiReal := by
  unfold phiReal
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma phiReal_lt_two : phiReal < 2 := by
  unfold phiReal
  have h5 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma two_lt_phiReal_sq : 2 < phiReal ^ 2 := by
  rw [phiReal_sq]
  linarith [one_lt_phiReal]

private lemma fib_le_phiReal_pow : ∀ n : ℕ, (Nat.fib n : ℝ) ≤ phiReal ^ n
  | 0 => by simp
  | 1 => by simp; linarith [one_lt_phiReal]
  | n + 2 => by
    have ih1 := fib_le_phiReal_pow n
    have ih2 := fib_le_phiReal_pow (n + 1)
    rw [Nat.fib_add_two, Nat.cast_add]
    calc (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ)
        ≤ phiReal ^ n + phiReal ^ (n + 1) := add_le_add ih1 ih2
      _ = phiReal ^ n * (1 + phiReal) := by ring
      _ = phiReal ^ n * phiReal ^ 2 := by rw [add_comm 1 phiReal, ← phiReal_sq]
      _ = phiReal ^ (n + 2) := by ring

private lemma phiReal_pow_sub_two_le_fib : ∀ k : ℕ, phiReal ^ k ≤ (Nat.fib (k + 2) : ℝ)
  | 0 => by simp
  | 1 => by
    have h3 : Nat.fib 3 = 2 := by decide
    simp only [pow_one, Nat.reduceAdd, h3, Nat.cast_ofNat]
    linarith [phiReal_lt_two]
  | k + 2 => by
    have ih1 := phiReal_pow_sub_two_le_fib k
    have ih2 := phiReal_pow_sub_two_le_fib (k + 1)
    have hfib : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have hpow : phiReal ^ (k + 2) = phiReal ^ k + phiReal ^ (k + 1) := by
      calc phiReal ^ (k + 2) = phiReal ^ k * phiReal ^ 2 := by ring
        _ = phiReal ^ k * (phiReal + 1) := by rw [phiReal_sq]
        _ = phiReal ^ k + phiReal ^ (k + 1) := by ring
    rw [show k + 2 + 2 = k + 4 by ring, hfib, Nat.cast_add, hpow]
    linarith

private lemma primitive_prime_exists_nonWallSunSun (hABC : OAI.ExplicitABCBound) :
    ∃ n₀ : ℕ, 6 ≤ n₀ ∧ ∀ n ≥ n₀, Nat.Coprime n 6 → 3 * properDivisorSum n ≤ 2 * n →
      ∃ p : ℕ, p ∣ unitExponentPart (Nat.fib n) ∧ p.Prime ∧ p ∣ Nat.fib n ∧
        ¬ p ^ 2 ∣ Nat.fib n ∧ p ≠ 2 ∧ p ≠ 5 ∧
        ∀ d ∈ n.properDivisors, ¬ p ∣ Nat.fib d := by
  set C : ℝ := (OAI.cutoff (1 / 15) : ℝ)
  set K : ℝ := (C ^ 15 * (500 : ℝ) ^ 8 * phiReal ^ 12) ^ 3
  set M : ℕ := ⌈K⌉₊ + 1
  set n₀ : ℕ := max 6 (Nat.clog 2 M + 1)
  refine ⟨n₀, le_max_left _ _, fun n hn hcop6 hD => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 1 ≤ n := by omega
  have hfib_pos : 0 < Nat.fib n := Nat.fib_pos.mpr hn_pos
  set u := unitExponentPart (Nat.fib n)
  -- First show there is a primitive prime divisor of u (not dividing F_d for proper divisors d ∣ n)
  have hex_prim : ∃ p : ℕ, p ∣ u ∧ p.Prime ∧ p ∣ Nat.fib n ∧
      ¬ p ^ 2 ∣ Nat.fib n ∧ ∀ d ∈ n.properDivisors, ¬ p ∣ Nat.fib d := by
    by_contra hno
    push Not at hno
    have hu_le : (u : ℝ) ≤ phiReal ^ properDivisorSum n := by
      have hu_dvd_prod : u ∣ ∏ d ∈ n.properDivisors, Nat.fib d := by
        unfold u unitExponentPart
        refine prod_prime_pow_dvd fun p hp => ?_
        have hp_mem := Finset.mem_filter.mp hp
        have hp' := Nat.prime_of_mem_primeFactors hp_mem.1
        have hpdvd_fn : p ∣ Nat.fib n := (Nat.mem_primeFactors.mp hp_mem.1).2.1
        have hpu : p ∣ u := (prime_dvd_unitExponentPart_iff hfib_pos hp').mpr ⟨hpdvd_fn, hp_mem.2⟩
        obtain ⟨d, hd, hpd⟩ := hno p hpu hp' hpdvd_fn hp_mem.2
        refine ⟨hp', fun q hq hpq => ?_, hpd.trans (Finset.dvd_prod_of_mem _ hd)⟩
        have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        exact hp'.coprime_iff_not_dvd.mpr fun h =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h).symm
      have hprod_pos : 0 < ∏ d ∈ n.properDivisors, Nat.fib d := by
        apply Finset.prod_pos
        intro d hd
        exact Nat.fib_pos.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hd).1 hn_pos)
      have hle1 : (u : ℝ) ≤ ((∏ d ∈ n.properDivisors, Nat.fib d : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hprod_pos hu_dvd_prod
      have hle2 : ((∏ d ∈ n.properDivisors, Nat.fib d : ℕ) : ℝ) ≤
          ∏ d ∈ n.properDivisors, phiReal ^ d := by
        push_cast
        classical
        induction n.properDivisors using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (fib_le_phiReal_pow a) ih
            (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            (pow_nonneg (by linarith [one_lt_phiReal]) a)
      have hle3 : ∏ d ∈ n.properDivisors, phiReal ^ d = phiReal ^ properDivisorSum n := by
        unfold properDivisorSum
        rw [Finset.prod_pow_eq_pow_sum]
      exact hle1.trans (hle2.trans hle3.le)
    have habc := abc_unitExponentPart_fib hABC hn_pos hcop6
    have hphi_pos : 0 < phiReal := by linarith [one_lt_phiReal]
    have hfib_lb : phiReal ^ (n - 2) ≤ (Nat.fib n : ℝ) := by
      have h := phiReal_pow_sub_two_le_fib (n - 2)
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
    have hpow6 : phiReal ^ (6 * (n - 2)) ≤ (Nat.fib n : ℝ) ^ 6 := by
      calc phiReal ^ (6 * (n - 2)) = (phiReal ^ (n - 2)) ^ 6 := by rw [← pow_mul]; ring
        _ ≤ (Nat.fib n : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hfib_lb 6
    have h6n_eq : 6 * (n - 2) + 12 = 6 * n := by omega
    have hcomb : phiReal ^ (6 * n) ≤
        C ^ 15 * (500 : ℝ) ^ 8 * phiReal ^ 12 * phiReal ^ (8 * properDivisorSum n) := by
      calc phiReal ^ (6 * n) = phiReal ^ (6 * (n - 2)) * phiReal ^ 12 := by
            rw [← pow_add, h6n_eq]
        _ ≤ (Nat.fib n : ℝ) ^ 6 * phiReal ^ 12 := by gcongr
        _ ≤ (C ^ 15 * (500 : ℝ) ^ 8 * (u : ℝ) ^ 8) * phiReal ^ 12 := by gcongr
        _ ≤ (C ^ 15 * (500 : ℝ) ^ 8 * (phiReal ^ properDivisorSum n) ^ 8) * phiReal ^ 12 := by
            gcongr
        _ = C ^ 15 * (500 : ℝ) ^ 8 * phiReal ^ 12 * phiReal ^ (8 * properDivisorSum n) := by
            rw [← pow_mul]; ring
    have h8D_le : 8 * properDivisorSum n ≤ 6 * n := by omega
    have hdiff_le : phiReal ^ (6 * n - 8 * properDivisorSum n) ≤
        C ^ 15 * (500 : ℝ) ^ 8 * phiReal ^ 12 := by
      have hmul : phiReal ^ (6 * n - 8 * properDivisorSum n) * phiReal ^ (8 * properDivisorSum n) =
          phiReal ^ (6 * n) := by
        rw [← pow_add, Nat.sub_add_cancel h8D_le]
      rw [← hmul] at hcomb
      exact le_of_mul_le_mul_right hcomb (by positivity)
    have hexp_2n : 2 * n ≤ 3 * (6 * n - 8 * properDivisorSum n) := by omega
    have hphi2_le : (2 : ℝ) ^ n ≤ K := by
      calc (2 : ℝ) ^ n
          ≤ (phiReal ^ 2) ^ n := pow_le_pow_left₀ (by norm_num) two_lt_phiReal_sq.le n
        _ = phiReal ^ (2 * n) := by rw [← pow_mul]
        _ ≤ phiReal ^ (3 * (6 * n - 8 * properDivisorSum n)) :=
            pow_le_pow_right₀ one_lt_phiReal.le hexp_2n
        _ = (phiReal ^ (6 * n - 8 * properDivisorSum n)) ^ 3 := by rw [← pow_mul]; ring
        _ ≤ K := pow_le_pow_left₀ (by positivity) hdiff_le 3
    have hM_le_2n : (M : ℝ) ≤ (2 : ℝ) ^ n := by
      have hclog := Nat.le_pow_clog (by norm_num : 1 < 2) M
      have hclog_le : Nat.clog 2 M ≤ n := by
        have h' : Nat.clog 2 M + 1 ≤ n := le_trans (le_max_right 6 (Nat.clog 2 M + 1)) hn
        omega
      have hle : M ≤ 2 ^ n := hclog.trans (Nat.pow_le_pow_right (by norm_num) hclog_le)
      exact_mod_cast hle
    have hK_lt_M : K < (M : ℝ) := by
      have h1 := Nat.le_ceil K
      have h2 : (⌈K⌉₊ : ℝ) < (M : ℝ) := by
        have hlt : ⌈K⌉₊ < M := Nat.lt_succ_self _
        exact_mod_cast hlt
      linarith
    linarith
  obtain ⟨p, hpu, hp, hpdvd, hnsq, hprim⟩ := hex_prim
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h3n : 3 ∣ n := (fib_mod_two_iff_not_dvd_three n).mp (Nat.dvd_iff_mod_eq_zero.mp hpdvd)
    have := Nat.dvd_gcd h3n (by decide : 3 ∣ 6)
    rw [hcop6.gcd_eq_one] at this
    omega
  have hp5 : p ≠ 5 := by
    intro h5
    subst h5
    have h5gcd : 5 ∣ Nat.fib (Nat.gcd 5 n) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd (by decide : 5 ∣ Nat.fib 5) hpdvd
    have hgcd_ne1 : Nat.gcd 5 n ≠ 1 := by
      intro h1
      rw [h1, Nat.fib_one] at h5gcd
      revert h5gcd; decide
    have h5n : 5 ∣ n := by
      have hd := Nat.gcd_dvd_left 5 n
      have h5prime : Nat.Prime 5 := by decide
      rcases h5prime.eq_one_or_self_of_dvd _ hd with h1 | h5'
      · exact absurd h1 hgcd_ne1
      · rw [← h5']; exact Nat.gcd_dvd_right 5 n
    have h5mem : 5 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h5n, by omega⟩
    exact hprim 5 h5mem (by decide)
  exact ⟨p, hpu, hp, hpdvd, hnsq, hp2, hp5, hprim⟩

/-- **Quantitative Non-Wall–Sun–Sun (Fibonacci–Wieferich) Primes Theorem** from `ExplicitABCBound`:
there exist explicit `c > 0` and `X₀` such that for all `X ≥ X₀`,
`nonWallSunSunCount X ≥ c * Real.log X`. -/
theorem silverman_nonWallSunSun_quantitative (hABC : OAI.ExplicitABCBound) :
    ∃ (c : ℝ) (X₀ : ℕ), 0 < c ∧
      ∀ X ≥ X₀, c * Real.log (X : ℝ) ≤ (nonWallSunSunCount X : ℝ) := by
  obtain ⟨n₀, hn₀6, hn₀⟩ := primitive_prime_exists_nonWallSunSun hABC
  set N₀ : ℕ := max (21 * (n₀ + 2)) 1
  set X₀ : ℕ := 2 ^ N₀
  refine ⟨1 / (28 * Real.log 2), X₀, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · intro X hX
    have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos (by decide) N₀) hX
    set N : ℕ := Nat.log 2 X
    have hN_ge : N₀ ≤ N := Nat.le_log_of_pow_le (by decide) hX
    have hN_ge21 : 21 * (n₀ + 2) ≤ N := le_trans (le_max_left _ _) hN_ge
    have h2N_le : 2 ^ N ≤ X := Nat.pow_log_le_self 2 hX_pos.ne'
    have hX_lt : X < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hpick : ∀ n ∈ goodCoprime6Set n₀ N,
        ∃ p : ℕ, IsNonWallSunSun p ∧ p ≤ X ∧ rankOfApparition p = n := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn_ge : n₀ ≤ n := (Finset.mem_Icc.mp hn_mem.1).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn_mem.1).2
      have hn_pos : 1 ≤ n := hn_mem.2.1
      have hn_cop6 : Nat.Coprime n 6 := hn_mem.2.2.1
      have hn_D : 3 * properDivisorSum n ≤ 2 * n := hn_mem.2.2.2
      obtain ⟨p, _, hp, hpdvd, hnsq, hp2, hp5, hprim⟩ := hn₀ n hn_ge hn_cop6 hn_D
      have hnwss : IsNonWallSunSun p :=
        isNonWallSunSun_of_prime_dvd_fib hn_pos hp hp2 hp5 hpdvd hnsq
      have hp_le : p ≤ X := by
        have hfib_pos : 0 < Nat.fib n := Nat.fib_pos.mpr hn_pos
        have h1 : (p : ℝ) ≤ (Nat.fib n : ℝ) := by exact_mod_cast Nat.le_of_dvd hfib_pos hpdvd
        have h2 : (Nat.fib n : ℝ) ≤ phiReal ^ n := fib_le_phiReal_pow n
        have h3 : phiReal ^ n ≤ (2 : ℝ) ^ n :=
          pow_le_pow_left₀ (by linarith [one_lt_phiReal]) phiReal_lt_two.le n
        have h4 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N :=
          pow_le_pow_right₀ (by norm_num) hn_le
        have h5 : ((2 ^ N : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2N_le
        have hpr : (p : ℝ) ≤ (X : ℝ) := by
          have h2N_eq : ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N := by push_cast; rfl
          linarith [h1, h2, h3, h4, h5, h2N_eq]
        exact_mod_cast hpr
      have hrank : rankOfApparition p = n := by
        obtain ⟨hr_pos, hr_dvd, hr_min⟩ := rankOfApparition_spec hn_pos hpdvd
        have hr_dvd_n : rankOfApparition p ∣ n := hr_min n hn_pos hpdvd
        by_contra hne
        have hlt : rankOfApparition p < n :=
          lt_of_le_of_ne (Nat.le_of_dvd hn_pos hr_dvd_n) hne
        exact hprim (rankOfApparition p) (Nat.mem_properDivisors.mpr ⟨hr_dvd_n, hlt⟩) hr_dvd
      exact ⟨p, hnwss, hp_le, hrank⟩
    choose f hf_nwss hf_le hf_rank using fun (n : ℕ) (hn : n ∈ goodCoprime6Set n₀ N) => hpick n hn
    have hinj : ∀ n₁ ∈ goodCoprime6Set n₀ N, ∀ n₂ ∈ goodCoprime6Set n₀ N,
        (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0) n₁ =
        (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0) n₂ → n₁ = n₂ := by
      intro n₁ hn₁ n₂ hn₂ heq
      simp only [hn₁, hn₂, ↓reduceDIte] at heq
      have h1 := hf_rank n₁ hn₁
      have h2 := hf_rank n₂ hn₂
      rw [heq] at h1
      exact h1.symm.trans h2
    have himg : (goodCoprime6Set n₀ N).image
        (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0) ⊆
        (Finset.range (X + 1)).filter (fun p =>
          p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ (p ^ 2 ∣ Nat.fib (wallSunSunIndex p))) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
      simp only [hn, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hf_le n hn; omega), hf_nwss n hn⟩
    have hcard_le : (goodCoprime6Set n₀ N).card ≤ nonWallSunSunCount X := by
      unfold nonWallSunSunCount
      calc (goodCoprime6Set n₀ N).card
          = ((goodCoprime6Set n₀ N).image
              (fun n => if hn : n ∈ goodCoprime6Set n₀ N then f n hn else 0)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card himg
    have hgood_ge := card_goodCoprime6Set_ge n₀ N hN_ge21
    have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN_ge
    have hlog_bound : Real.log (X : ℝ) ≤ 2 * (N : ℝ) * Real.log 2 := by
      have hX_lt_r : (X : ℝ) < (2 : ℝ) ^ (N + 1) := by exact_mod_cast hX_lt
      have hX_rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
      have h1 : Real.log (X : ℝ) ≤ Real.log ((2 : ℝ) ^ (N + 1)) :=
        Real.log_le_log hX_rpos hX_lt_r.le
      rw [Real.log_pow] at h1
      have hN1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : N + 1 ≤ 2 * N := by omega
        exact_mod_cast this
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc Real.log (X : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * Real.log 2 := h1
        _ ≤ 2 * (N : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hN1 hlog2_nn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcount_r : ((goodCoprime6Set n₀ N).card : ℝ) ≤ (nonWallSunSunCount X : ℝ) := by
      exact_mod_cast hcard_le
    calc (1 / (28 * Real.log 2)) * Real.log (X : ℝ)
        ≤ (1 / (28 * Real.log 2)) * (2 * (N : ℝ) * Real.log 2) := by gcongr
      _ = (N : ℝ) / 14 := by field_simp; ring
      _ ≤ ((goodCoprime6Set n₀ N).card : ℝ) := hgood_ge
      _ ≤ (nonWallSunSunCount X : ℝ) := hcount_r

/-- Corollary: assuming `ExplicitABCBound`, there are infinitely many non-Wall–Sun–Sun primes. -/
theorem silverman_infinitely_many_nonWallSunSun (hABC : OAI.ExplicitABCBound) :
    { p : ℕ | IsNonWallSunSun p }.Infinite := by
  obtain ⟨c, X₀, hc, hbound⟩ := silverman_nonWallSunSun_quantitative hABC
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨X, hXc⟩ := exists_nat_gt (max (X₀ : ℝ) (Real.exp (((B : ℝ) + 2) / c)))
  have hX_ge : X₀ ≤ X := by
    have : (X₀ : ℝ) < (X : ℝ) := lt_of_le_of_lt (le_max_left _ _) hXc
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hlog_gt : ((B : ℝ) + 2) / c < Real.log (X : ℝ) := by
    have h1 : Real.exp (((B : ℝ) + 2) / c) < (X : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hXc
    rw [← Real.log_exp (((B : ℝ) + 2) / c)]
    exact Real.log_lt_log (Real.exp_pos _) h1
  have hcount_gt : (B : ℝ) + 1 < (nonWallSunSunCount X : ℝ) := by
    have hb := hbound X hX_ge
    have hcm : (B : ℝ) + 2 < c * Real.log (X : ℝ) := by
      have := mul_lt_mul_of_pos_left hlog_gt hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith
  have hB1_lt : B + 1 < nonWallSunSunCount X := by exact_mod_cast hcount_gt
  set F := (Finset.range (X + 1)).filter (fun p =>
    p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ (p ^ 2 ∣ Nat.fib (wallSunSunIndex p)))
  have hnot_sub : ¬ F ⊆ Finset.range (B + 1) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    change nonWallSunSunCount X ≤ B + 1 at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨p, hpF, hp_nmem⟩ := hnot_sub
  rw [Finset.mem_filter] at hpF
  rw [Finset.mem_range] at hp_nmem
  exact ⟨p, hpF.2, by omega⟩

end NonWallSunSun

end TensorConsequences.SilvermanNonWieferich
