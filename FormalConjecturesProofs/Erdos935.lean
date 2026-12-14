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

@[expose] public section

/-!
# Conditional Proof of Erdős Problem 935 Part (iii)

Proves `erdos_935.parts.iii` from `FormalConjectures/ErdosProblems/935.lean` assuming
`EffectiveRoth.OAI.ExplicitABCBound`: for every `ℓ ≥ 2`,
`Q_2(n(n+1)⋯(n+ℓ)) / n^(ℓ+1) → 0` as `n → ∞`, where `Q_2 = Erdos367.B 2` is the powerful
(2-full) part.
-/

namespace Erdos367

/--
`B r n` is the $r$-full part of $n$: the product of prime powers $p^a \| n$ with $a \geq r$.
-/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

end Erdos367

namespace Erdos935

open Filter EffectiveRoth

section Helpers

private lemma B_pos (r n : ℕ) : 0 < Erdos367.B r n := by
  unfold Erdos367.B
  refine Finset.prod_pos fun p hp => ?_
  have hp_mem := (Finset.mem_filter.mp hp).1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp_mem)
  exact pow_pos hp_prime.pos _

private lemma factorization_B (r n p : ℕ) :
    (Erdos367.B r n).factorization p = if r ≤ n.factorization p then n.factorization p else 0 := by
  unfold Erdos367.B
  rw [Nat.factorization_prod]
  · simp only [Finset.sum_apply']
    have hsum :
        (∑ i ∈ n.factorization.support with r ≤ n.factorization i,
          (i ^ n.factorization i).factorization p) =
        ∑ i ∈ n.factorization.support with r ≤ n.factorization i,
          if i = p then n.factorization i else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_mem := (Finset.mem_filter.mp hi).1
      have hi_prime : i.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hi_mem)
      rw [hi_prime.factorization_pow, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Finset.mem_filter.mp h1).2 h2
    · by_cases hsupp : p ∈ n.factorization.support
      · exact absurd (Finset.mem_filter.mpr ⟨hsupp, h2⟩) h1
      · simp [Finsupp.notMem_support_iff.mp hsupp]
    · rfl
  · intro i hi
    have hi_mem := (Finset.mem_filter.mp hi).1
    have hi_prime : i.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hi_mem)
    exact (pow_pos hi_prime.pos _).ne'

private lemma radical_sq_mul_B_two_le (m : ℕ) (hm : 0 < m) :
    (radical m) ^ 2 * Erdos367.B 2 m ≤ m ^ 2 := by
  unfold radical Erdos367.B
  rw [← Nat.support_factorization m, ← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
  have hm_sq : m ^ 2 = ∏ p ∈ m.factorization.support, (p ^ m.factorization p) ^ 2 := by
    conv_lhs =>
      rw [Nat.prod_primeFactors_pow_factorization hm.ne', ← Nat.support_factorization m,
        ← Finset.prod_pow]
  rw [hm_sq]
  refine Finset.prod_le_prod fun p hp => ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)
  have he_pos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  simp only [id_eq]
  split_ifs with h2
  · rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right hp_prime.pos (by omega)
  · have he1 : m.factorization p = 1 := by omega
    rw [mul_one, he1, pow_one]

private lemma prod_Icc_split (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∏ m ∈ Finset.Icc n (n + ℓ), m =
      (n * (n + 1) * (n + 2)) * ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m := by
  have hunion : Finset.Icc n (n + ℓ) = Finset.Icc n (n + 2) ∪ Finset.Icc (n + 3) (n + ℓ) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc n (n + 2)) (Finset.Icc (n + 3) (n + ℓ)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2
    omega
  have h3 : ∏ m ∈ Finset.Icc n (n + 2), m = n * (n + 1) * (n + 2) := by
    have hset : Finset.Icc n (n + 2) = {n, n + 1, n + 2} := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hset, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
    ring
  rw [hunion, Finset.prod_union hdisj, h3]

private lemma B_two_prod_Icc_le (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤
      primorial ℓ * Erdos367.B 2 (n * (n + 1) * (n + 2)) *
        ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m := by
  set M := n * (n + 1) * (n + 2)
  set R := ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m
  have hM_pos : 0 < M := by positivity
  have hR_pos : 0 < R := Finset.prod_pos fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hMR_pos : 0 < M * R := Nat.mul_pos hM_pos hR_pos
  have hB_MR_pos : 0 < Erdos367.B 2 (M * R) := B_pos 2 (M * R)
  have hRHS_pos : 0 < primorial ℓ * Erdos367.B 2 M * R :=
    Nat.mul_pos (Nat.mul_pos (primorial_pos ℓ) (B_pos 2 M)) hR_pos
  rw [prod_Icc_split n ℓ hℓ]
  refine Nat.le_of_dvd hRHS_pos ((Nat.factorization_le_iff_dvd hB_MR_pos.ne' hRHS_pos.ne').mp ?_)
  intro p
  rw [factorization_B 2 (M * R) p]
  split_ifs with h2
  · have hp_supp : p ∈ (M * R).factorization.support :=
      Finsupp.mem_support_iff.mpr (by omega)
    have hp_prime : p.Prime :=
      Nat.prime_of_mem_primeFactors (Nat.support_factorization (M * R) ▸ hp_supp)
    rw [Nat.factorization_mul hM_pos.ne' hR_pos.ne', Finsupp.coe_add, Pi.add_apply]
    rw [Nat.factorization_mul (Nat.mul_pos (primorial_pos ℓ) (B_pos 2 M)).ne' hR_pos.ne',
      Nat.factorization_mul (primorial_pos ℓ).ne' (B_pos 2 M).ne',
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
      factorization_B 2 M p]
    rcases Nat.lt_trichotomy (M.factorization p) 1 with hM0 | hM1 | hM2
    · have hM0' : M.factorization p = 0 := by omega
      rw [hM0']
      omega
    · have hp_dvd_M : p ∣ M := hp_prime.dvd_iff_one_le_factorization hM_pos.ne' |>.mpr (by omega)
      have hR_ge1 : 1 ≤ R.factorization p := by
        rw [Nat.factorization_mul hM_pos.ne' hR_pos.ne', Finsupp.coe_add, Pi.add_apply] at h2
        omega
      have hp_dvd_R : p ∣ R := hp_prime.dvd_iff_one_le_factorization hR_pos.ne' |>.mpr hR_ge1
      have hp_dvd_Icc1 : p ∣ ∏ m ∈ Finset.Icc n (n + 2), m := by
        have h3 : ∏ m ∈ Finset.Icc n (n + 2), m = M := by
          have hset : Finset.Icc n (n + 2) = {n, n + 1, n + 2} := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
          rw [hset, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
          simp [M, mul_assoc]
        rwa [h3]
      obtain ⟨m₁, hm₁_mem, hm₁_dvd⟩ := (hp_prime.prime.dvd_finsetProd_iff id).mp hp_dvd_Icc1
      obtain ⟨m₂, hm₂_mem, hm₂_dvd⟩ := (hp_prime.prime.dvd_finsetProd_iff id).mp hp_dvd_R
      have hm₁_bounds := Finset.mem_Icc.mp hm₁_mem
      have hm₂_bounds := Finset.mem_Icc.mp hm₂_mem
      have hdiff_pos : 0 < m₂ - m₁ := by omega
      have hdiff_le : m₂ - m₁ ≤ ℓ := by omega
      have hp_dvd_diff : p ∣ m₂ - m₁ := Nat.dvd_sub hm₂_dvd hm₁_dvd
      have hp_le_ell : p ≤ ℓ := (Nat.le_of_dvd hdiff_pos hp_dvd_diff).trans hdiff_le
      have hp_dvd_prim : p ∣ primorial ℓ := hp_prime.dvd_primorial_iff.mpr hp_le_ell
      have hprim_ge1 : 1 ≤ (primorial ℓ).factorization p :=
        hp_prime.dvd_iff_one_le_factorization (primorial_pos ℓ).ne' |>.mp hp_dvd_prim
      omega
    · have h2M : 2 ≤ M.factorization p := hM2
      simp only [h2M, ↓reduceIte]
      omega
  · exact Nat.zero_le _

private lemma B_two_triple_bound (hABC : OAI.ExplicitABCBound) {n : ℕ} (hn : 1 ≤ n) :
    ((Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℕ) : ℝ) ^ 3 ≤
      (OAI.cutoff (1 / 5) : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 8 := by
  set M := n * (n + 1) * (n + 2)
  have hM_pos : 0 < M := by positivity
  have hab : n * (n + 2) + 1 = (n + 1) ^ 2 := by ring
  have habc := hABC (1 / 5) (by norm_num) 1 (n * (n + 2)) ((n + 1) ^ 2)
    one_pos (by positivity) (by omega) (Nat.coprime_one_left _)
  have hrad_le : radical (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ radical M := by
    refine radical_le_of_prime_dvd (radical_pos M) fun p hp hpdvd => ?_
    have hp_M : p ∣ M := by
      rcases hp.dvd_mul.mp hpdvd with h1 | hc
      · rcases hp.dvd_mul.mp h1 with h1' | hb
        · exact absurd (Nat.dvd_one.mp h1') hp.ne_one
        · rcases hp.dvd_mul.mp hb with hn_dvd | hn2_dvd
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn_dvd _) _
          · exact dvd_mul_of_dvd_right hn2_dvd _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hc) _) _
    unfold radical
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hp_M, hM_pos.ne'⟩)
  have hpow5 : (((n + 1) ^ 2 : ℕ) : ℝ) ^ 5 ≤
      ((OAI.cutoff (1 / 5) : ℝ) * (radical M : ℝ) ^ (1 + (1 : ℝ) / 5)) ^ 5 := by
    calc
      (((n + 1) ^ 2 : ℕ) : ℝ) ^ 5
          ≤ ((OAI.cutoff (1 / 5) : ℝ) * (radical (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^
              (1 + (1 : ℝ) / 5)) ^ 5 := pow_le_pow_left₀ (by positivity) habc 5
      _ ≤ ((OAI.cutoff (1 / 5) : ℝ) * (radical M : ℝ) ^ (1 + (1 : ℝ) / 5)) ^ 5 := by
            gcongr
  have hrpow : ((radical M : ℝ) ^ (1 + (1 : ℝ) / 5)) ^ 5 = (radical M : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [mul_pow, hrpow] at hpow5
  have hcast_lhs : (((n + 1) ^ 2 : ℕ) : ℝ) ^ 5 = ((n + 1 : ℕ) : ℝ) ^ 10 := by
    push_cast
    ring
  rw [hcast_lhs] at hpow5
  have hBM : (radical M) ^ 2 * Erdos367.B 2 M ≤ M ^ 2 := radical_sq_mul_B_two_le M hM_pos
  have hM_le : M ≤ (n + 1) ^ 3 := by
    have h1 : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
    calc
      M = (n * (n + 2)) * (n + 1) := by ring
      _ ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) h1
      _ = (n + 1) ^ 3 := by ring
  have hrad_B_real : ((radical M : ℝ) ^ 2 * (Erdos367.B 2 M : ℝ)) ^ 3 ≤ ((n + 1 : ℕ) : ℝ) ^ 18 := by
    have h1 : ((radical M : ℝ) ^ 2 * (Erdos367.B 2 M : ℝ)) ≤ (M : ℝ) ^ 2 := by
      exact_mod_cast hBM
    have h2 : (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hM_le
    calc
      ((radical M : ℝ) ^ 2 * (Erdos367.B 2 M : ℝ)) ^ 3
          ≤ ((M : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = (M : ℝ) ^ 6 := by ring
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ 3) ^ 6 := pow_le_pow_left₀ (by positivity) h2 6
      _ = ((n + 1 : ℕ) : ℝ) ^ 18 := by ring
  have hstep : ((n + 1 : ℕ) : ℝ) ^ 10 * (Erdos367.B 2 M : ℝ) ^ 3 ≤
      (OAI.cutoff (1 / 5) : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 18 := by
    calc
      ((n + 1 : ℕ) : ℝ) ^ 10 * (Erdos367.B 2 M : ℝ) ^ 3
          ≤ ((OAI.cutoff (1 / 5) : ℝ) ^ 5 * (radical M : ℝ) ^ 6) * (Erdos367.B 2 M : ℝ) ^ 3 := by
            gcongr
      _ = (OAI.cutoff (1 / 5) : ℝ) ^ 5 * ((radical M : ℝ) ^ 2 * (Erdos367.B 2 M : ℝ)) ^ 3 := by
            ring
      _ ≤ (OAI.cutoff (1 / 5) : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 18 := by
            gcongr
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 10 := by positivity
  have hdiff : ((n + 1 : ℕ) : ℝ) ^ 10 * (Erdos367.B 2 M : ℝ) ^ 3 ≤
      ((n + 1 : ℕ) : ℝ) ^ 10 * ((OAI.cutoff (1 / 5) : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 8) := by
    calc
      ((n + 1 : ℕ) : ℝ) ^ 10 * (Erdos367.B 2 M : ℝ) ^ 3
          ≤ (OAI.cutoff (1 / 5) : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 18 := hstep
      _ = ((n + 1 : ℕ) : ℝ) ^ 10 * ((OAI.cutoff (1 / 5) : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 8) := by
            ring
  exact le_of_mul_le_mul_left hdiff hn1_pos

end Helpers

/--
For any integer $n=\prod p^{k_p}$ let $Q_2(n)$ be the powerful part of $n$, so that
$$Q_2(n) = \prod_{\substack{p\\ k_p\geq 2}}p^{k_p}.$$
If $\ell\geq 2$ then is
$$\lim_{n\to \infty}\frac{Q_2(n(n+1)\cdots(n+\ell))}{n^{\ell+1}}=0?$$
-/
theorem erdos_935.parts.iii (hABC : OAI.ExplicitABCBound) :
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0) := by
  intro ℓ hℓ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := (OAI.cutoff (1 / 5) : ℝ) ^ 5
  set C : ℝ := (primorial ℓ : ℝ) ^ 3 * K * (2 : ℝ) ^ (3 * ℓ + 2)
  have hK_nonneg : 0 ≤ K := by positivity
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨max ℓ (Nat.ceil (C / ε ^ 3) + 1), fun n hn => ?_⟩
  have hn_ge_ell : ℓ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 1 ≤ n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hB_le := B_two_prod_Icc_le n ℓ hn_pos hℓ
  have hR_le : (∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m) ≤ (n + ℓ) ^ (ℓ - 2) := by
    calc
      ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m
          ≤ ∏ _m ∈ Finset.Icc (n + 3) (n + ℓ), (n + ℓ) := by
            refine Finset.prod_le_prod fun m hm => (Finset.mem_Icc.mp hm).2
      _ = (n + ℓ) ^ (Finset.Icc (n + 3) (n + ℓ)).card := Finset.prod_const _
      _ = (n + ℓ) ^ (ℓ - 2) := by
            congr 1
            rw [Nat.card_Icc]
            omega
  have hB_triple := B_two_triple_bound hABC hn_pos
  have hcube :
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ^ 3 ≤
        C * (n : ℝ) ^ (3 * ℓ + 2) := by
    have hB_real : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
        (primorial ℓ : ℝ) * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) *
          ((n + ℓ : ℕ) : ℝ) ^ (ℓ - 2) := by
      have h1 : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
          ((primorial ℓ * Erdos367.B 2 (n * (n + 1) * (n + 2)) *
            ∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m : ℕ) : ℝ) := by
        exact_mod_cast hB_le
      have h2 : ((∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m : ℕ) : ℝ) ≤ ((n + ℓ : ℕ) : ℝ) ^ (ℓ - 2) := by
        exact_mod_cast hR_le
      calc
        ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ)
            ≤ (primorial ℓ : ℝ) * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) *
                ((∏ m ∈ Finset.Icc (n + 3) (n + ℓ), m : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_mul] at h1
              exact h1
        _ ≤ (primorial ℓ : ℝ) * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) *
              ((n + ℓ : ℕ) : ℝ) ^ (ℓ - 2) := by
            gcongr
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * n)
    have hnℓ_le : ((n + ℓ : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : n + ℓ ≤ 2 * n)
    calc
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ^ 3
          ≤ ((primorial ℓ : ℝ) * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) *
              ((n + ℓ : ℕ) : ℝ) ^ (ℓ - 2)) ^ 3 := pow_le_pow_left₀ (by positivity) hB_real 3
      _ = (primorial ℓ : ℝ) ^ 3 * (Erdos367.B 2 (n * (n + 1) * (n + 2)) : ℝ) ^ 3 *
            ((n + ℓ : ℕ) : ℝ) ^ (3 * (ℓ - 2)) := by ring
      _ ≤ (primorial ℓ : ℝ) ^ 3 * (K * ((n + 1 : ℕ) : ℝ) ^ 8) *
            ((n + ℓ : ℕ) : ℝ) ^ (3 * (ℓ - 2)) := by gcongr
      _ ≤ (primorial ℓ : ℝ) ^ 3 * (K * (2 * (n : ℝ)) ^ 8) *
            (2 * (n : ℝ)) ^ (3 * (ℓ - 2)) := by gcongr
      _ = (primorial ℓ : ℝ) ^ 3 * K * (2 : ℝ) ^ (8 + 3 * (ℓ - 2)) *
            (n : ℝ) ^ (8 + 3 * (ℓ - 2)) := by ring
      _ = C * (n : ℝ) ^ (3 * ℓ + 2) := by
            have hexp : 8 + 3 * (ℓ - 2) = 3 * ℓ + 2 := by omega
            rw [hexp]
  have hval_nonneg : 0 ≤
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nonneg]
  have hdiv_cube :
      (((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1)) ^ 3 ≤
        C / (n : ℝ) := by
    rw [div_pow, ← pow_mul]
    calc
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ ((ℓ + 1) * 3)
          ≤ (C * (n : ℝ) ^ (3 * ℓ + 2)) / (n : ℝ) ^ ((ℓ + 1) * 3) := by gcongr
      _ = C / (n : ℝ) := by
            have hexp : (ℓ + 1) * 3 = (3 * ℓ + 2) + 1 := by ring
            rw [hexp, pow_succ]
            calc
              C * (n : ℝ) ^ (3 * ℓ + 2) / ((n : ℝ) ^ (3 * ℓ + 2) * (n : ℝ))
                  = (C / (n : ℝ)) * ((n : ℝ) ^ (3 * ℓ + 2) / (n : ℝ) ^ (3 * ℓ + 2)) := by ring
              _ = C / (n : ℝ) := by
                  rw [div_self (pow_ne_zero _ hn_real_pos.ne'), mul_one]
  have hC_lt : C / (n : ℝ) < ε ^ 3 := by
    have hceil : C / ε ^ 3 ≤ (Nat.ceil (C / ε ^ 3) : ℝ) := Nat.le_ceil _
    have hn_gt : (Nat.ceil (C / ε ^ 3) : ℝ) < (n : ℝ) := by
      exact_mod_cast (by
        have := le_trans (le_max_right ℓ (Nat.ceil (C / ε ^ 3) + 1)) hn
        omega : Nat.ceil (C / ε ^ 3) < n)
    have hlt1 : C / ε ^ 3 < (n : ℝ) := lt_of_le_of_lt hceil hn_gt
    rw [div_lt_iff₀ hn_real_pos]
    calc
      C = (C / ε ^ 3) * ε ^ 3 := by field_simp [hε.ne']
      _ < (n : ℝ) * ε ^ 3 := by gcongr
      _ = ε ^ 3 * (n : ℝ) := mul_comm _ _
  by_contra hnot
  push Not at hnot
  have hge : ε ^ 3 ≤
      (((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1)) ^ 3 :=
    pow_le_pow_left₀ hε.le hnot 3
  linarith

end Erdos935
