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
# Effective Erdős Problem #850 and the Full Erdős–Woods Conjecture

Assuming `EffectiveRoth.OAI.ExplicitABCBound`, we prove:

1. **Effective Langevin $k = 3$ Bound & Erdős Problem #850 Finiteness**
   (`radical_triple_le_sub`, `erdos_850_effective_bound`, `erdos_850_finite`):
   Every pair `1 ≤ x < y` sharing prime factors on `{x, x + 1, x + 2}` and `{y, y + 1, y + 2}`
   satisfies `y < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2`. No solutions have `x = 0` or `y = 0`,
   so the set of distinct pairs `(x, y)` solving `Erdos850` is finite.

2. **Full Erdős–Woods Conjecture (1981)**
   (`erdos_woods_conjecture`, `erdos_woods_conjecture_computable`, `erdos_woods_1981`):
   With the explicit threshold `k = 2 * (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 + 3`
   (which equals the computable `2 * (EffectiveRoth.cutoffQ (1 / 2)) ^ 2 + 3`), for all
   `x y : ℕ`, if `(x + i).primeFactors = (y + i).primeFactors` for all `i < k`, then `x = y`.
-/

@[expose] public section

namespace TensorConsequences.ErdosWoods

open EffectiveRoth

lemma cutoffQ_half_eq :
    EffectiveRoth.cutoffQ (1 / 2) = EffectiveRoth.OAI.cutoff (1 / 2) := by
  have hq : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [← hq, EffectiveRoth.cutoffQ_eq_cutoff]

lemma erdosWoods_threshold_eq :
    2 * (EffectiveRoth.cutoffQ (1 / 2)) ^ 2 + 3 =
      2 * (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 + 3 :=
  congrArg (fun n => 2 * n ^ 2 + 3) cutoffQ_half_eq

section Helpers

private lemma zero_not_sol_triple {y : ℕ} (hy : 0 < y)
    (h0 : (0 : ℕ).primeFactors = y.primeFactors)
    (h1 : (0 + 1 : ℕ).primeFactors = (y + 1).primeFactors) : False := by
  have hy_empty : y.primeFactors = ∅ := by
    simpa [Nat.primeFactors_zero] using h0.symm
  have hy1 : y = 1 := by
    rw [Nat.primeFactors_eq_empty] at hy_empty
    omega
  subst hy1
  have h2 : 2 ∈ (1 + 1 : ℕ).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_refl 2, by omega⟩
  rw [← h1] at h2
  simp at h2

end Helpers

/-- **Key radical lemma**: if `1 ≤ x < y` and `x + i` has the same prime factors as `y + i`
for `i ∈ {0, 1, 2}`, then every prime dividing `y * (y + 1) * (y + 2)` divides `y - x`,
hence `radical (y * (y + 1) * (y + 2)) ≤ y - x`. -/
lemma radical_triple_le_sub {x y : ℕ} (_hx : 1 ≤ x) (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    EffectiveRoth.radical (y * (y + 1) * (y + 2)) ≤ y - x := by
  refine EffectiveRoth.radical_le_of_prime_dvd (by omega) fun p hp hpdvd => ?_
  rcases hp.dvd_mul.mp hpdvd with hp01 | hp2
  · rcases hp.dvd_mul.mp hp01 with hp0 | hp1
    · have hmem : p ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp0, by omega⟩
      have hpx : p ∣ x := (Nat.mem_primeFactors.mp (h0 ▸ hmem)).2.1
      exact Nat.dvd_sub hp0 hpx
    · have hmem : p ∈ (y + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp1, by omega⟩
      have hpx : p ∣ x + 1 := (Nat.mem_primeFactors.mp (h1 ▸ hmem)).2.1
      simpa [Nat.add_sub_add_right] using Nat.dvd_sub hp1 hpx
  · have hmem : p ∈ (y + 2).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp2, by omega⟩
    have hpx : p ∣ x + 2 := (Nat.mem_primeFactors.mp (h2 ▸ hmem)).2.1
    simpa [Nat.add_sub_add_right] using Nat.dvd_sub hp2 hpx

/-- **Effective Langevin `k = 3` bound**: assuming `EffectiveRoth.OAI.ExplicitABCBound`,
any `1 ≤ x < y` sharing prime factors on `{x, x + 1, x + 2}` and `{y, y + 1, y + 2}`
satisfies `y < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2`. -/
theorem erdos_850_effective_bound (hABC : EffectiveRoth.OAI.ExplicitABCBound)
    {x y : ℕ} (hx : 1 ≤ x) (hxy : x < y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    y < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 := by
  have hy_pos : 0 < y := by omega
  have habc := hABC (1 / 2) (by norm_num) 1 (y * (y + 2)) ((y + 1) ^ 2)
    Nat.one_pos (Nat.mul_pos hy_pos (by omega)) (by ring) (Nat.coprime_one_left _)
  have hrad_eq_triple :
      EffectiveRoth.radical (1 * (y * (y + 2)) * (y + 1) ^ 2) =
        EffectiveRoth.radical (y * (y + 1) * (y + 2)) := by
    unfold EffectiveRoth.radical
    congr 1
    ext p
    simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hp, hpdvd, _⟩
      refine ⟨hp, ?_, by positivity⟩
      rcases hp.dvd_mul.mp hpdvd with hp12 | hpsq
      · rcases hp.dvd_mul.mp hp12 with hp1 | hp02
        · exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
        · rcases hp.dvd_mul.mp hp02 with hp0 | hp2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp0 _) _
          · exact dvd_mul_of_dvd_right hp2 _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpsq) _) _
    · rintro ⟨hp, hpdvd, _⟩
      refine ⟨hp, ?_, by positivity⟩
      rcases hp.dvd_mul.mp hpdvd with hp01 | hp2
      · rcases hp.dvd_mul.mp hp01 with hp0 | hp1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hp0 _) _) _
        · exact dvd_mul_of_dvd_right (dvd_pow hp1 (by norm_num)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp2 _) _) _
  have hrad_lt_y : EffectiveRoth.radical (1 * (y * (y + 2)) * (y + 1) ^ 2) < y := by
    have hle := hrad_eq_triple.le.trans (radical_triple_le_sub hx hxy h0 h1 h2)
    omega
  have hrad_le_y : (EffectiveRoth.radical (1 * (y * (y + 2)) * (y + 1) ^ 2) : ℝ) ≤ (y : ℝ) := by
    exact_mod_cast hrad_lt_y.le
  set C : ℝ := (EffectiveRoth.OAI.cutoff (1 / 2) : ℝ)
  have hy_rpos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
  have hy_rnn : (0 : ℝ) ≤ (y : ℝ) := hy_rpos.le
  have hsq_lt : (y : ℝ) ^ 2 < (((y + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (show y ^ 2 < (y + 1) ^ 2 by nlinarith)
  have hexp : (1 : ℝ) + 1 / 2 = (3 / 2 : ℝ) := by norm_num
  have hrhs_le :
      C * (EffectiveRoth.radical (1 * (y * (y + 2)) * (y + 1) ^ 2) : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤
        C * (y : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hexp]
    gcongr
  have hpow_lt : (y : ℝ) ^ 2 < C * (y : ℝ) ^ (3 / 2 : ℝ) :=
    lt_of_lt_of_le hsq_lt (habc.trans hrhs_le)
  have hsplit : (y : ℝ) ^ 2 = (y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hy_rpos]
    have h2 : (1 / 2 : ℝ) + (3 / 2 : ℝ) = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]
  have hy32_pos : (0 : ℝ) < (y : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy_rpos _
  have hhalf_lt : (y : ℝ) ^ (1 / 2 : ℝ) < C := by
    rw [hsplit] at hpow_lt
    exact lt_of_mul_lt_mul_right hpow_lt hy32_pos.le
  have hhalf_nn : (0 : ℝ) ≤ (y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy_rnn _
  have hsq_half : ((y : ℝ) ^ (1 / 2 : ℝ)) ^ 2 < C ^ 2 := by
    nlinarith
  have hy_eq : ((y : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (y : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_rnn]
    norm_num
  rw [hy_eq] at hsq_half
  have hcast_lt : (y : ℝ) < (((EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 : ℕ) : ℝ) := by
    simpa [C] using hsq_half
  exact_mod_cast hcast_lt

private lemma erdos_850_pair_bound (hABC : EffectiveRoth.OAI.ExplicitABCBound)
    {x y : ℕ} (hne : x ≠ y)
    (h0 : x.primeFactors = y.primeFactors)
    (h1 : (x + 1).primeFactors = (y + 1).primeFactors)
    (h2 : (x + 2).primeFactors = (y + 2).primeFactors) :
    x < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 ∧
      y < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 := by
  have go : ∀ a b : ℕ, a < b →
      a.primeFactors = b.primeFactors →
      (a + 1).primeFactors = (b + 1).primeFactors →
      (a + 2).primeFactors = (b + 2).primeFactors →
      a < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 ∧
        b < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 := by
    intro a b hab ha0 ha1 ha2
    by_cases ha_zero : a = 0
    · subst ha_zero
      exact absurd (zero_not_sol_triple hab ha0 ha1) id
    · have hb_lt := erdos_850_effective_bound hABC (by omega) hab ha0 ha1 ha2
      exact ⟨hab.trans hb_lt, hb_lt⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact go x y hxy h0 h1 h2
  · exact (hne rfl).elim
  · have h := go y x hyx h0.symm h1.symm h2.symm
    exact ⟨h.2, h.1⟩

/-- **Erdős Problem #850 Finiteness**: assuming `EffectiveRoth.OAI.ExplicitABCBound`,
the set of pairs `(x, y)` with `x ≠ y` and `(x + i).primeFactors = (y + i).primeFactors`
for `i ∈ {0, 1, 2}` is finite. -/
theorem erdos_850_finite (hABC : EffectiveRoth.OAI.ExplicitABCBound) :
    { p : ℕ × ℕ | p.1 ≠ p.2 ∧ p.1.primeFactors = p.2.primeFactors
      ∧ (p.1 + 1).primeFactors = (p.2 + 1).primeFactors
      ∧ (p.1 + 2).primeFactors = (p.2 + 2).primeFactors }.Finite := by
  set N : ℕ := (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2
  refine ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset ?_
  intro p hp
  rcases hp with ⟨hne, h0, h1, h2⟩
  exact erdos_850_pair_bound hABC hne h0 h1 h2

/-- **Full Erdős–Woods Conjecture (1981)** with explicit threshold
`K = 2 * (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 + 3`:
assuming `EffectiveRoth.OAI.ExplicitABCBound`, for all `x y : ℕ`, if
`(x + i).primeFactors = (y + i).primeFactors` for all `i < K`, then `x = y`. -/
theorem erdos_woods_conjecture (hABC : EffectiveRoth.OAI.ExplicitABCBound) :
    ∀ x y : ℕ,
      (∀ i < 2 * (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 + 3,
        (x + i).primeFactors = (y + i).primeFactors) →
      x = y := by
  intro x y h
  by_contra hne
  set K : ℕ := 2 * (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 + 3
  have go : ∀ a b : ℕ, a < b →
      (∀ i < K, (a + i).primeFactors = (b + i).primeFactors) → False := by
    intro a b hab hi_eq
    have h0 : a.primeFactors = b.primeFactors := by simpa using hi_eq 0 (by omega)
    have h1 : (a + 1).primeFactors = (b + 1).primeFactors := hi_eq 1 (by omega)
    have h2 : (a + 2).primeFactors = (b + 2).primeFactors := hi_eq 2 (by omega)
    by_cases ha_zero : a = 0
    · subst ha_zero
      exact zero_not_sol_triple hab h0 h1
    · have hb_lt : b < (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 :=
        erdos_850_effective_bound hABC (by omega) hab h0 h1 h2
      obtain ⟨p, hp_prime, hbp, hp2b⟩ :=
        Nat.exists_prime_lt_and_le_two_mul b (by omega)
      set i : ℕ := p - a
      have hi_lt : i < K := by omega
      have hai : a + i = p := by omega
      have hbi : b + i = p + (b - a) := by omega
      have hp_mem_a : p ∈ (a + i).primeFactors := by
        rw [hai, Nat.mem_primeFactors]
        exact ⟨hp_prime, dvd_refl p, hp_prime.ne_zero⟩
      have hp_mem_b : p ∈ (b + i).primeFactors := (hi_eq i hi_lt) ▸ hp_mem_a
      have hp_dvd : p ∣ b + i := (Nat.mem_primeFactors.mp hp_mem_b).2.1
      rcases hp_dvd with ⟨m, hm⟩
      have hm_gt1 : 1 < m := by
        by_contra hm_le
        have hm_le1 : m ≤ 1 := Nat.not_lt.mp hm_le
        have hle : b + i ≤ p := by
          calc
            b + i = p * m := hm
            _ ≤ p * 1 := Nat.mul_le_mul_left p hm_le1
            _ = p := mul_one p
        omega
      have hge2p : 2 * p ≤ b + i := by
        calc
          2 * p = p * 2 := by ring
          _ ≤ p * m := Nat.mul_le_mul_left p hm_gt1
          _ = b + i := hm.symm
      omega
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact go x y hxy h
  · exact hne rfl
  · exact go y x hyx (fun i hi => (h i hi).symm)

/-- Computable `cutoffQ` form of the Erdős–Woods conjecture. -/
theorem erdos_woods_conjecture_computable (hABC : EffectiveRoth.OAI.ExplicitABCBound) :
    ∀ x y : ℕ,
      (∀ i < 2 * (EffectiveRoth.cutoffQ (1 / 2)) ^ 2 + 3,
        (x + i).primeFactors = (y + i).primeFactors) →
      x = y := by
  intro x y h
  exact erdos_woods_conjecture hABC x y (fun i hi => h i (erdosWoods_threshold_eq ▸ hi))

/-- Existential statement of the Erdős–Woods conjecture (1981). -/
theorem erdos_woods_1981 (hABC : EffectiveRoth.OAI.ExplicitABCBound) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ x y : ℕ,
      (∀ i < k, (x + i).primeFactors = (y + i).primeFactors) → x = y :=
  ⟨2 * (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 + 3, by omega, erdos_woods_conjecture hABC⟩

end TensorConsequences.ErdosWoods
