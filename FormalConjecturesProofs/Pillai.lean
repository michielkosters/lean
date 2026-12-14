module

public import Mathlib
public import EffectiveRoth.ABCInterface

@[expose] public section

/-!
# Pillai's Conjecture from Effective ABC

We derive `Catalan.pillais_conjecture` (matching
`FormalConjectures/Wikipedia/Catalan.lean`) from `EffectiveRoth.OAI.ExplicitABCBound`.
-/

namespace Catalan

private lemma recip_pair_le_five_sixths {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hne : (m, n) ≠ (2, 2)) :
    (1 : ℝ) / n + 1 / m ≤ 5 / 6 := by
  by_cases hm2 : m = 2
  · subst hm2
    have hn3 : 3 ≤ n := by
      by_contra h
      have : n = 2 := by omega
      exact hne (by simp [this])
    have h1 : (1 : ℝ) / n ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn3)
    push_cast
    linarith
  · have hm3 : 3 ≤ m := by omega
    have hn2 : 2 ≤ n := by omega
    have h1 : (1 : ℝ) / m ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm3)
    have h2 : (1 : ℝ) / n ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
    linarith

/--
For positive integers a, b, and c, there are only finitely many positive solutions (x, y, m, n) to the
equation $ax^n - by^m = c$ where $(m, n) \neq (2, 2)$ and $x, y > 1$.
-/
theorem pillais_conjecture (hABC : EffectiveRoth.OAI.ExplicitABCBound)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x^n - b * y^m = c }.Finite := by
  let M : ℕ := (c * EffectiveRoth.OAI.cutoff (1 / 11 : ℝ) * (a * b * c) ^ 2) ^ 11
  refine Set.Finite.subset
    ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod (Set.finite_Iic M)))) ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hne, heq⟩
  have hadd : b * y ^ m + c = a * x ^ n := by omega
  have hby_pos : 0 < b * y ^ m := mul_pos hb (pow_pos (by omega) m)
  have hax_pos : 0 < a * x ^ n := mul_pos ha (pow_pos (by omega) n)
  set g := Nat.gcd (b * y ^ m) c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hc
  have hg_le_c : g ≤ c := Nat.le_of_dvd hc (Nat.gcd_dvd_right _ _)
  have hg_dvd_left : g ∣ b * y ^ m := Nat.gcd_dvd_left _ _
  have hg_dvd_right : g ∣ c := Nat.gcd_dvd_right _ _
  have hg_dvd_top : g ∣ a * x ^ n := by
    rw [← hadd]
    exact dvd_add hg_dvd_left hg_dvd_right
  set A' := (b * y ^ m) / g
  set B' := c / g
  set C' := (a * x ^ n) / g
  have hA'_pos : 0 < A' := Nat.div_pos (Nat.le_of_dvd hby_pos hg_dvd_left) hg_pos
  have hB'_pos : 0 < B' := Nat.div_pos hg_le_c hg_pos
  have hsum_eq : A' + B' = C' := by
    have hmul : g * (A' + B') = g * C' := by
      rw [mul_add, Nat.mul_div_cancel' hg_dvd_left, Nat.mul_div_cancel' hg_dvd_right,
        Nat.mul_div_cancel' hg_dvd_top, hadd]
    exact Nat.mul_left_cancel hg_pos hmul
  have hAB'_cop : Nat.Coprime A' B' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hABC_bound := hABC (1 / 11) (by positivity) A' B' C' hA'_pos hB'_pos hsum_eq hAB'_cop
  have hrad_le : EffectiveRoth.radical (A' * B' * C') ≤ a * b * c * x * y := by
    have hprod_pos : 0 < a * b * c * x * y := by positivity
    apply EffectiveRoth.radical_le_of_prime_dvd hprod_pos
    intro p hp hdvd
    have hA'_dvd : A' ∣ b * y ^ m := Nat.div_dvd_of_dvd hg_dvd_left
    have hB'_dvd : B' ∣ c := Nat.div_dvd_of_dvd hg_dvd_right
    have hC'_dvd : C' ∣ a * x ^ n := Nat.div_dvd_of_dvd hg_dvd_top
    rcases hp.dvd_mul.mp hdvd with hdvd1 | hdvdC
    · rcases hp.dvd_mul.mp hdvd1 with hdvdA | hdvdB
      · rcases hp.dvd_mul.mp (hdvdA.trans hA'_dvd) with hp_b | hp_ym
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hp_b a) c) x) y
        · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hp_ym) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (hdvdB.trans hB'_dvd) (a * b)) x) y
    · rcases hp.dvd_mul.mp (hdvdC.trans hC'_dvd) with hp_a | hp_xn
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hp_a b) c) x) y
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hp_xn) _) y
  set Z : ℝ := ((a * x ^ n : ℕ) : ℝ)
  have hZ_pos : 0 < Z := by positivity
  have hZ_ge1 : 1 ≤ Z := by dsimp only [Z]; exact_mod_cast hax_pos
  have hx_le : (x : ℝ) ≤ Z ^ ((1 : ℝ) / n) := by
    have hpow : (x : ℝ) ^ (n : ℝ) ≤ Z := by
      have : x ^ n ≤ a * x ^ n := Nat.le_mul_of_pos_left _ ha
      dsimp only [Z]; exact_mod_cast this
    calc (x : ℝ) = ((x : ℝ) ^ (n : ℝ)) ^ ((1 : ℝ) / n) := by
            rw [← Real.rpow_mul (by positivity)]
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            simp [hn_ne]
      _ ≤ Z ^ ((1 : ℝ) / n) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have hy_le : (y : ℝ) ≤ Z ^ ((1 : ℝ) / m) := by
    have hpow : (y : ℝ) ^ (m : ℝ) ≤ Z := by
      have : y ^ m ≤ a * x ^ n := le_trans (Nat.le_mul_of_pos_left _ hb) (by omega)
      dsimp only [Z]; exact_mod_cast this
    calc (y : ℝ) = ((y : ℝ) ^ (m : ℝ)) ^ ((1 : ℝ) / m) := by
            rw [← Real.rpow_mul (by positivity)]
            have hm_ne : (m : ℝ) ≠ 0 := by positivity
            simp [hm_ne]
      _ ≤ Z ^ ((1 : ℝ) / m) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have h56 : (1 : ℝ) / n + 1 / m ≤ 5 / 6 := recip_pair_le_five_sixths hm hn hne
  have hxy_le : (x : ℝ) * (y : ℝ) ≤ Z ^ ((5 : ℝ) / 6) := by
    calc (x : ℝ) * (y : ℝ)
        ≤ Z ^ ((1 : ℝ) / n) * Z ^ ((1 : ℝ) / m) := by gcongr
      _ = Z ^ ((1 : ℝ) / n + 1 / m) := (Real.rpow_add hZ_pos _ _).symm
      _ ≤ Z ^ ((5 : ℝ) / 6) := Real.rpow_le_rpow_of_exponent_le hZ_ge1 h56
  have habc_ge1 : (1 : ℝ) ≤ (a * b * c : ℕ) := by
    exact_mod_cast (by positivity : 0 < a * b * c)
  have hrad_real : (EffectiveRoth.radical (A' * B' * C') : ℝ) ≤
      ((a * b * c : ℕ) : ℝ) * Z ^ ((5 : ℝ) / 6) := by
    have h1 : (EffectiveRoth.radical (A' * B' * C') : ℝ) ≤ ((a * b * c * x * y : ℕ) : ℝ) := by
      exact_mod_cast hrad_le
    calc (EffectiveRoth.radical (A' * B' * C') : ℝ)
        ≤ ((a * b * c * x * y : ℕ) : ℝ) := h1
      _ = ((a * b * c : ℕ) : ℝ) * ((x : ℝ) * (y : ℝ)) := by push_cast; ring
      _ ≤ ((a * b * c : ℕ) : ℝ) * Z ^ ((5 : ℝ) / 6) := by gcongr
  have hrad_rpow : (EffectiveRoth.radical (A' * B' * C') : ℝ) ^ (1 + (1 : ℝ) / 11) ≤
      ((a * b * c : ℕ) : ℝ) ^ (2 : ℝ) * Z ^ ((10 : ℝ) / 11) := by
    have h1 := Real.rpow_le_rpow (by positivity) hrad_real (by positivity : (0 : ℝ) ≤ 1 + 1 / 11)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h1
    have h2 : ((a * b * c : ℕ) : ℝ) ^ (1 + (1 : ℝ) / 11) ≤ ((a * b * c : ℕ) : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le habc_ge1 (by norm_num)
    have h3 : (Z ^ ((5 : ℝ) / 6)) ^ (1 + (1 : ℝ) / 11) = Z ^ ((10 : ℝ) / 11) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [h3] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hC'_ge : Z / (c : ℝ) ≤ (C' : ℝ) := by
    have hgc : (g : ℝ) ≤ c := by exact_mod_cast hg_le_c
    have hmul : (g : ℝ) * C' = Z := by
      have : g * C' = a * x ^ n := Nat.mul_div_cancel' hg_dvd_top
      dsimp only [Z]; exact_mod_cast this
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c)]
    calc Z = (C' : ℝ) * g := by linarith
      _ ≤ (C' : ℝ) * c := by gcongr
  have hZ_step : Z ≤ ((c * EffectiveRoth.OAI.cutoff (1 / 11 : ℝ) * (a * b * c) ^ 2 : ℕ) : ℝ) *
      Z ^ ((10 : ℝ) / 11) := by
    have hcut : Z / (c : ℝ) ≤ (EffectiveRoth.OAI.cutoff (1 / 11 : ℝ) : ℝ) *
        (((a * b * c : ℕ) : ℝ) ^ (2 : ℝ) * Z ^ ((10 : ℝ) / 11)) :=
      le_trans hC'_ge (le_trans hABC_bound (mul_le_mul_of_nonneg_left hrad_rpow (by positivity)))
    have hc_pos_r : (0 : ℝ) < c := by positivity
    have hZ_mul : Z ≤ (c : ℝ) * ((EffectiveRoth.OAI.cutoff (1 / 11 : ℝ) : ℝ) *
        (((a * b * c : ℕ) : ℝ) ^ (2 : ℝ) * Z ^ ((10 : ℝ) / 11))) :=
      (div_le_iff₀ hc_pos_r).mp hcut |>.trans (by ring_nf; exact le_rfl)
    calc Z ≤ (c : ℝ) * ((EffectiveRoth.OAI.cutoff (1 / 11 : ℝ) : ℝ) *
          (((a * b * c : ℕ) : ℝ) ^ (2 : ℝ) * Z ^ ((10 : ℝ) / 11))) := hZ_mul
      _ = ((c * EffectiveRoth.OAI.cutoff (1 / 11 : ℝ) * (a * b * c) ^ 2 : ℕ) : ℝ) *
          Z ^ ((10 : ℝ) / 11) := by
          norm_num [Real.rpow_two]
          ring
  have hZ_split : Z ^ ((1 : ℝ) / 11) * Z ^ ((10 : ℝ) / 11) = Z := by
    rw [← Real.rpow_add hZ_pos]
    norm_num
  have hZ_root : Z ^ ((1 : ℝ) / 11) ≤
      ((c * EffectiveRoth.OAI.cutoff (1 / 11 : ℝ) * (a * b * c) ^ 2 : ℕ) : ℝ) := by
    have hpos10 : 0 < Z ^ ((10 : ℝ) / 11) := Real.rpow_pos_of_pos hZ_pos _
    nlinarith
  have hZ_pow : Z ≤ (M : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hZ_root 11
    have hlhs : (Z ^ ((1 : ℝ) / 11)) ^ (11 : ℕ) = Z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hlhs] at h1
    simpa [M] using h1
  have hax_le : a * x ^ n ≤ M := by dsimp only [Z] at hZ_pow; exact_mod_cast hZ_pow
  have hxn_le : x ^ n ≤ M := le_trans (Nat.le_mul_of_pos_left _ ha) hax_le
  have hym_le : y ^ m ≤ M := le_trans (Nat.le_mul_of_pos_left _ hb) (by omega)
  have hx_le_M : x ≤ M := le_trans (Nat.le_self_pow (by omega) x) hxn_le
  have hy_le_M : y ≤ M := le_trans (Nat.le_self_pow (by omega) y) hym_le
  have hm_le_M : m ≤ M := by
    have h2m : 2 ^ m ≤ y ^ m := Nat.pow_le_pow_left (by omega) m
    exact le_trans (Nat.lt_two_pow_self.le) (le_trans h2m hym_le)
  have hn_le_M : n ≤ M := by
    have h2n : 2 ^ n ≤ x ^ n := Nat.pow_le_pow_left (by omega) n
    exact le_trans (Nat.lt_two_pow_self.le) (le_trans h2n hxn_le)
  exact ⟨hx_le_M, hy_le_M, hm_le_M, hn_le_M⟩

end Catalan
