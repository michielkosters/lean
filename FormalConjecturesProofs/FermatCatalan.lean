module

public import Mathlib
public import EffectiveRoth.ABCInterface

@[expose] public section

/-!
# Fermat–Catalan Conjecture from Effective ABC

We derive `FermatCatalanConjecture.fermat_catalan` (matching
`FormalConjectures/Wikipedia/FermatCatalanConjecture.lean`) from
`EffectiveRoth.OAI.ExplicitABCBound`.
-/

open scoped Function

namespace FermatCatalanConjecture

/--
The set of solutions to the Fermat-Catalan Conjecture, i.e. the
set of solutions $(a,b,c,m,n,k)$ to the equation $a^m + b^n = c^k$
where $\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
def FermatCatalanSet' : Set (Fin 6 → ℕ) :=
    { f : Fin 6 → ℕ |
        (∀ i, 0 < f i) ∧
        (({0, 1, 2} : Set <| Fin 6).Pairwise (Nat.Coprime on f)) ∧
        (f 0) ^ (f 3) + (f 1) ^ (f 4) = (f 2) ^ (f 5) ∧
        ∑ i ∈ Finset.Icc 3 5, (1 / f i : ℝ) < 1 }

def FermatCatalanSet : Set (ℕ × ℕ × ℕ) :=
    (fun f => ((f 0) ^ (f 3), (f 1) ^ (f 4), (f 2) ^ (f 5))) '' FermatCatalanSet'

/-- The proposition that the Fermat-Catalan Conjecture is true. -/
def fermatCatalanConjecture : Prop :=
  FermatCatalanSet.Finite

private lemma recip_sum_ordered_le (m n k : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hmn : m ≤ n) (hnk : n ≤ k) (hsum : (1 : ℝ) / m + 1 / n + 1 / k < 1) :
    (1 : ℝ) / m + 1 / n + 1 / k ≤ 41 / 42 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  by_cases hm3 : 3 ≤ m
  · have hn3 : 3 ≤ n := hm3.trans hmn
    have hk3 : 3 ≤ k := hn3.trans hnk
    by_cases hm4 : 4 ≤ m
    · have h1 : (1 : ℝ) / m ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm4)
      have h2 : (1 : ℝ) / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm4.trans hmn)
      have h3 : (1 : ℝ) / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hm4.trans hmn).trans hnk)
      linarith
    · have hm_eq : m = 3 := by omega
      subst hm_eq
      by_cases hn4 : 4 ≤ n
      · have h2 : (1 : ℝ) / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
        have h3 : (1 : ℝ) / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4.trans hnk)
        push_cast at *
        linarith
      · have hn_eq : n = 3 := by omega
        subst hn_eq
        have hk4 : 4 ≤ k := by
          by_contra hk4
          have hk_eq : k = 3 := by omega
          subst hk_eq
          norm_num at hsum
        have h3 : (1 : ℝ) / k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk4)
        push_cast at *
        linarith
  · have hm_eq : m = 2 := by omega
    subst hm_eq
    by_cases hn3 : n = 2
    · subst hn3
      push_cast at hsum
      have : (0 : ℝ) < 1 / k := by positivity
      linarith
    · by_cases hn4 : n = 3
      · subst hn4
        have hk7 : 7 ≤ k := by
          by_contra hk7
          have hle : (1 : ℝ) / 6 ≤ 1 / k := by
            apply one_div_le_one_div_of_le hk_pos
            exact_mod_cast (by omega : k ≤ 6)
          push_cast at hsum
          linarith
        have h3 : (1 : ℝ) / k ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk7)
        push_cast at *
        linarith
      · by_cases hn5 : n = 4
        · subst hn5
          have hk5 : 5 ≤ k := by
            by_contra hk5
            have hle : (1 : ℝ) / 4 ≤ 1 / k := by
              apply one_div_le_one_div_of_le hk_pos
              exact_mod_cast (by omega : k ≤ 4)
            push_cast at hsum
            linarith
          have h3 : (1 : ℝ) / k ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk5)
          push_cast at *
          linarith
        · have hn5' : 5 ≤ n := by omega
          have hk5' : 5 ≤ k := hn5'.trans hnk
          have h2 : (1 : ℝ) / n ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn5')
          have h3 : (1 : ℝ) / k ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk5')
          push_cast at *
          linarith

private lemma recip_sum_le_41_42 (m n k : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hsum : (1 : ℝ) / m + 1 / n + 1 / k < 1) :
    (1 : ℝ) / m + 1 / n + 1 / k ≤ 41 / 42 := by
  have hm2 : 2 ≤ m := by
    by_contra hm2
    have hm1 : m = 1 := by omega
    subst hm1
    have h1 : (0 : ℝ) < 1 / n := by positivity
    have h2 : (0 : ℝ) < 1 / k := by positivity
    push_cast at hsum
    linarith
  have hn2 : 2 ≤ n := by
    by_contra hn2
    have hn1 : n = 1 := by omega
    subst hn1
    have h1 : (0 : ℝ) < 1 / m := by positivity
    have h2 : (0 : ℝ) < 1 / k := by positivity
    push_cast at hsum
    linarith
  have hk2 : 2 ≤ k := by
    by_contra hk2
    have hk1 : k = 1 := by omega
    subst hk1
    have h1 : (0 : ℝ) < 1 / m := by positivity
    have h2 : (0 : ℝ) < 1 / n := by positivity
    push_cast at hsum
    linarith
  by_cases hmn : m ≤ n <;> by_cases hnk : n ≤ k <;> by_cases hmk : m ≤ k
  · exact recip_sum_ordered_le m n k hm2 hn2 hk2 hmn hnk hsum
  · exfalso; omega
  · have h := recip_sum_ordered_le m k n hm2 hk2 hn2 hmk (by omega) (by linarith)
    linarith
  · have h := recip_sum_ordered_le k m n hk2 hm2 hn2 (by omega) hmn (by linarith)
    linarith
  · have h := recip_sum_ordered_le n m k hn2 hm2 hk2 (by omega) hmk (by linarith)
    linarith
  · have h := recip_sum_ordered_le n k m hn2 hk2 hm2 hnk (by omega) (by linarith)
    linarith
  · exfalso; omega
  · have h := recip_sum_ordered_le k n m hk2 hn2 hm2 (by omega) (by omega) (by linarith)
    linarith

/--
The **Fermat–Catalan conjecture** states that the equation
$a^m + b^n = c^k$ has only finitely many solutions $(a,b,c,m,n,k)$ with distinct triplets of values
$(a^m, b^n, c^k)$ where $a, b, c$ are positive coprime integers and $m, n, k$ are positive integers satisfying
$\frac 1 m + \frac 1 n + \frac 1 k < 1$.
-/
theorem fermat_catalan (hABC : EffectiveRoth.OAI.ExplicitABCBound) : fermatCatalanConjecture := by
  let M : ℕ := EffectiveRoth.OAI.cutoff (1 / 83 : ℝ) ^ 83
  refine Set.Finite.subset ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))) ?_
  rintro _ ⟨f, hf, rfl⟩
  rcases hf with ⟨hpos, hcop, heq, hsum⟩
  set a := f 0
  set b := f 1
  set c := f 2
  set m := f 3
  set n := f 4
  set k := f 5
  have ha : 0 < a := hpos 0
  have hb : 0 < b := hpos 1
  have hc : 0 < c := hpos 2
  have hm : 0 < m := hpos 3
  have hn : 0 < n := hpos 4
  have hk : 0 < k := hpos 5
  have hsum' : (1 : ℝ) / m + 1 / n + 1 / k < 1 := by
    have hIcc : Finset.Icc (3 : Fin 6) 5 = {3, 4, 5} := by decide
    rw [hIcc] at hsum
    simpa [m, n, k, add_assoc] using hsum
  have h41 : (1 : ℝ) / m + 1 / n + 1 / k ≤ 41 / 42 :=
    recip_sum_le_41_42 m n k hm hn hk hsum'
  have hcop_ab : Nat.Coprime a b :=
    hcop (by simp) (by simp) (by decide)
  have hA_pos : 0 < a ^ m := pow_pos ha m
  have hB_pos : 0 < b ^ n := pow_pos hb n
  have hC_pos : 0 < c ^ k := pow_pos hc k
  have hAB_cop : Nat.Coprime (a ^ m) (b ^ n) := hcop_ab.pow m n
  have hABC_bound := hABC (1 / 83) (by positivity) (a ^ m) (b ^ n) (c ^ k)
    hA_pos hB_pos heq hAB_cop
  have hrad_le : EffectiveRoth.radical (a ^ m * b ^ n * c ^ k) ≤ a * b * c := by
    apply EffectiveRoth.radical_le_of_prime_dvd (by positivity)
    intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with hdvd1 | hdvd_c
    · rcases hp.dvd_mul.mp hdvd1 with hdvd_a | hdvd_b
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hdvd_a) b) c
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hdvd_b) a) c
    · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hdvd_c) (a * b)
  set C_r : ℝ := ((c ^ k : ℕ) : ℝ)
  have hC_r_pos : 0 < C_r := by positivity
  have hC_r_ge1 : 1 ≤ C_r := by dsimp only [C_r]; exact_mod_cast hC_pos
  have ha_le : (a : ℝ) ≤ C_r ^ ((1 : ℝ) / m) := by
    have hpow_le : (a : ℝ) ^ (m : ℝ) ≤ C_r := by
      have : a ^ m ≤ c ^ k := by omega
      dsimp only [C_r]; exact_mod_cast this
    calc (a : ℝ) = ((a : ℝ) ^ (m : ℝ)) ^ ((1 : ℝ) / m) := by
            rw [← Real.rpow_mul (by positivity)]
            have hm_ne : (m : ℝ) ≠ 0 := by positivity
            simp [hm_ne]
      _ ≤ C_r ^ ((1 : ℝ) / m) :=
            Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  have hb_le : (b : ℝ) ≤ C_r ^ ((1 : ℝ) / n) := by
    have hpow_le : (b : ℝ) ^ (n : ℝ) ≤ C_r := by
      have : b ^ n ≤ c ^ k := by omega
      dsimp only [C_r]; exact_mod_cast this
    calc (b : ℝ) = ((b : ℝ) ^ (n : ℝ)) ^ ((1 : ℝ) / n) := by
            rw [← Real.rpow_mul (by positivity)]
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            simp [hn_ne]
      _ ≤ C_r ^ ((1 : ℝ) / n) :=
            Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  have hc_le : (c : ℝ) ≤ C_r ^ ((1 : ℝ) / k) := by
    have hpow_le : (c : ℝ) ^ (k : ℝ) ≤ C_r := by
      dsimp only [C_r]; exact_mod_cast (le_rfl : c ^ k ≤ c ^ k)
    calc (c : ℝ) = ((c : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) := by
            rw [← Real.rpow_mul (by positivity)]
            have hk_ne : (k : ℝ) ≠ 0 := by positivity
            simp [hk_ne]
      _ ≤ C_r ^ ((1 : ℝ) / k) :=
            Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
  have habc_le : ((a * b * c : ℕ) : ℝ) ≤ C_r ^ ((41 : ℝ) / 42) := by
    calc ((a * b * c : ℕ) : ℝ)
        = (a : ℝ) * (b : ℝ) * (c : ℝ) := by push_cast; ring
      _ ≤ C_r ^ ((1 : ℝ) / m) * C_r ^ ((1 : ℝ) / n) * C_r ^ ((1 : ℝ) / k) := by
            gcongr
      _ = C_r ^ ((1 : ℝ) / m + 1 / n + 1 / k) := by
            rw [Real.rpow_add hC_r_pos, Real.rpow_add hC_r_pos]
      _ ≤ C_r ^ ((41 : ℝ) / 42) :=
            Real.rpow_le_rpow_of_exponent_le hC_r_ge1 h41
  have hrad_rpow : (EffectiveRoth.radical (a ^ m * b ^ n * c ^ k) : ℝ) ^ (1 + (1 : ℝ) / 83) ≤
      C_r ^ ((82 : ℝ) / 83) := by
    have h1 : (EffectiveRoth.radical (a ^ m * b ^ n * c ^ k) : ℝ) ≤ C_r ^ ((41 : ℝ) / 42) :=
      le_trans (by exact_mod_cast hrad_le) habc_le
    calc (EffectiveRoth.radical (a ^ m * b ^ n * c ^ k) : ℝ) ^ (1 + (1 : ℝ) / 83)
        ≤ (C_r ^ ((41 : ℝ) / 42)) ^ (1 + (1 : ℝ) / 83) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = C_r ^ (((41 : ℝ) / 42) * (1 + (1 : ℝ) / 83)) :=
          (Real.rpow_mul (by positivity) _ _).symm
      _ = C_r ^ ((82 : ℝ) / 83) := by norm_num
  have hC_step : C_r ≤ (EffectiveRoth.OAI.cutoff (1 / 83 : ℝ) : ℝ) * C_r ^ ((82 : ℝ) / 83) :=
    le_trans hABC_bound (mul_le_mul_of_nonneg_left hrad_rpow (by positivity))
  have hC_split : C_r ^ ((1 : ℝ) / 83) * C_r ^ ((82 : ℝ) / 83) = C_r := by
    rw [← Real.rpow_add hC_r_pos]
    norm_num
  have hC_root : C_r ^ ((1 : ℝ) / 83) ≤ (EffectiveRoth.OAI.cutoff (1 / 83 : ℝ) : ℝ) := by
    have hpos82 : 0 < C_r ^ ((82 : ℝ) / 83) := Real.rpow_pos_of_pos hC_r_pos _
    nlinarith
  have hC_pow : C_r ≤ (M : ℝ) := by
    have h1 : (C_r ^ ((1 : ℝ) / 83)) ^ (83 : ℕ) ≤
        ((EffectiveRoth.OAI.cutoff (1 / 83 : ℝ) : ℝ)) ^ (83 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hC_root 83
    have hlhs : (C_r ^ ((1 : ℝ) / 83)) ^ (83 : ℕ) = C_r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs] at h1
    simpa [M] using h1
  have hC_le : c ^ k ≤ M := by dsimp only [C_r] at hC_pow; exact_mod_cast hC_pow
  refine ⟨?_, ?_, hC_le⟩
  · exact (by omega : a ^ m ≤ M)
  · exact (by omega : b ^ n ≤ M)

end FermatCatalanConjecture
