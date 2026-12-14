module

public import Mathlib
public import EffectiveRoth.ABCInterface

@[expose] public section

/-!
# Weak Hall's Conjecture from Effective ABC

We derive `Hall.weak_hall_conjecture` (matching
`FormalConjectures/Wikipedia/Hall.lean`) from `EffectiveRoth.OAI.ExplicitABCBound`.
-/

open Real

namespace Hall

def HallIneq (C : ℝ) (e : ℝ) : Prop :=
  ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |y ^ 2 - x ^ 3| > C * (|x| : ℝ) ^ e

def HallConjectureExp (e : ℝ) : Prop := ∃ C : ℝ, C > 0 ∧ HallIneq C e

/--
Weak form of Hall's conjecture: relax the exponent from $1/2$ to $1/2 - \varepsilon$.
-/
theorem weak_hall_conjecture (hABC : EffectiveRoth.OAI.ExplicitABCBound)
    (ε : ℝ) (hε : ε > 0) : HallConjectureExp (2⁻¹ - ε) := by
  let δ : ℝ := min (ε / 3) (1 / 6)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : 3 * δ ≤ ε := by
    have h1 : δ ≤ ε / 3 := min_le_left _ _
    linarith
  have hδ_le_sixth : δ ≤ 1 / 6 := min_le_right _ _
  let K_cut : ℝ := (EffectiveRoth.OAI.cutoff δ : ℝ)
  have hcut_ge1 : 1 ≤ EffectiveRoth.OAI.cutoff δ := by
    unfold EffectiveRoth.OAI.cutoff
    exact Nat.one_le_pow _ _ (by decide)
  have hK_cut_ge1 : 1 ≤ K_cut := by
    dsimp [K_cut]
    exact_mod_cast hcut_ge1
  have hK_cut_pos : 0 < K_cut := by linarith
  let C : ℝ := 1 / (4 * K_cut)
  have hC_pos : 0 < C := by positivity
  have hC_le_quarter : C ≤ 1 / 4 := by
    dsimp [C]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro x y hne
  dsimp [HallIneq] at *
  rw [gt_iff_lt, Int.cast_abs]
  push_cast
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hX_ge1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast hx_neg)]
      exact_mod_cast (by omega : (1 : ℤ) ≤ -x)
    have hx3_neg : (x : ℝ) ^ 3 = -(|(x : ℝ)| ^ 3) := by
      rw [abs_of_neg (by exact_mod_cast hx_neg)]
      ring
    have hdiff_ge : |(x : ℝ)| ^ 3 ≤ |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
      rw [hx3_neg]
      have hy2 : (0 : ℝ) ≤ (y : ℝ) ^ 2 := sq_nonneg _
      have hx3 : (0 : ℝ) ≤ |(x : ℝ)| ^ 3 := by positivity
      rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg hy2 hx3)]
      linarith
    have hexp_le : 2⁻¹ - ε ≤ (3 : ℝ) := by linarith
    have hpow_le : |(x : ℝ)| ^ (2⁻¹ - ε) ≤ |(x : ℝ)| ^ 3 := by
      calc |(x : ℝ)| ^ (2⁻¹ - ε)
          ≤ |(x : ℝ)| ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le
        _ = |(x : ℝ)| ^ 3 := by norm_cast
    have hpow_pos : 0 < |(x : ℝ)| ^ (2⁻¹ - ε) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      abs_zero]
    have hy_ne : y ≠ 0 := by
      intro hy0
      subst hy0
      exact hne rfl
    have hy2_ge1 : (1 : ℝ) ≤ |(y : ℝ) ^ 2| := by
      have h1 : (1 : ℤ) ≤ y ^ 2 := by
        have : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
        omega
      rw [abs_of_nonneg (sq_nonneg _)]
      exact_mod_cast h1
    have hzero_le1 : (0 : ℝ) ^ (2⁻¹ - ε) ≤ 1 := by
      by_cases he : 2⁻¹ - ε = 0
      · simp [he]
      · simp [Real.zero_rpow he]
    nlinarith
  · set X : ℕ := x.natAbs
    set Y : ℕ := y.natAbs
    set K : ℕ := (y ^ 2 - x ^ 3).natAbs
    have hX_pos : 0 < X := Int.natAbs_pos.mpr (by omega)
    have hK_pos : 0 < K := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hX_cast : (X : ℝ) = |(x : ℝ)| := by
      have hx_nonneg : 0 ≤ x := by omega
      rw [abs_of_nonneg (by exact_mod_cast hx_nonneg)]
      have h1 : (X : ℤ) = x := Int.natAbs_of_nonneg hx_nonneg
      exact_mod_cast h1
    have hK_cast : (K : ℝ) = |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
      have hK_int : (K : ℤ) = |y ^ 2 - x ^ 3| := by
        dsimp only [K]
        exact Int.natCast_natAbs _
      have h1 : (K : ℝ) = ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by exact_mod_cast hK_int
      rw [Int.cast_abs] at h1
      push_cast at h1
      exact h1
    rw [← hX_cast, ← hK_cast]
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_pos
    have hX_real_pos : (0 : ℝ) < (X : ℝ) := by linarith
    have hexp_le : 2⁻¹ - ε ≤ (3 : ℝ) := by linarith
    by_cases hbig : X ^ 3 ≤ 2 * K
    · have hK_ge : (X : ℝ) ^ 3 / 2 ≤ (K : ℝ) := by
        have h1 : ((X ^ 3 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hbig
        push_cast at h1
        linarith
      have hpow_le : (X : ℝ) ^ (2⁻¹ - ε) ≤ (X : ℝ) ^ 3 := by
        calc (X : ℝ) ^ (2⁻¹ - ε)
            ≤ (X : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le
          _ = (X : ℝ) ^ 3 := by norm_cast
      have hpow_pos : 0 < (X : ℝ) ^ (2⁻¹ - ε) := Real.rpow_pos_of_pos hX_real_pos _
      nlinarith
    · have h2K_lt : 2 * K < X ^ 3 := by omega
      have hX3_eq : (X : ℤ) ^ 3 = x ^ 3 := by
        have : (X : ℤ) = x := Int.natAbs_of_nonneg (by omega)
        rw [this]
      have hY2_eq : (Y : ℤ) ^ 2 = y ^ 2 := Int.natAbs_sq y
      have hK_int : (K : ℤ) = |y ^ 2 - x ^ 3| := by
        dsimp only [K]
        exact Int.natCast_natAbs _
      have hY2_ne : Y ^ 2 ≠ X ^ 3 := by
        intro heq
        apply hne
        rw [← hY2_eq, ← hX3_eq]
        exact_mod_cast heq
      have hY2_lt_2X3 : Y ^ 2 < 2 * X ^ 3 := by
        have hsub : K < X ^ 3 := by omega
        have h1 : |((Y : ℤ) ^ 2 - (X : ℤ) ^ 3)| < (X : ℤ) ^ 3 := by
          have h1' : (K : ℤ) < (X : ℤ) ^ 3 := by exact_mod_cast hsub
          rwa [hK_int, ← hY2_eq, ← hX3_eq] at h1'
        have h2 : (Y : ℤ) ^ 2 < 2 * (X : ℤ) ^ 3 := by
          linarith [le_abs_self ((Y : ℤ) ^ 2 - (X : ℤ) ^ 3)]
        exact_mod_cast h2
      have hY_pos : 0 < Y := by
        by_contra hY0
        have hY_eq0 : Y = 0 := by omega
        have hK_eq_X3 : K = X ^ 3 := by
          have : (K : ℤ) = (X : ℤ) ^ 3 := by
            rw [hK_int, ← hY2_eq, ← hX3_eq, hY_eq0]
            simp [abs_of_nonneg (by positivity : (0 : ℤ) ≤ (X : ℤ) ^ 3)]
          exact_mod_cast this
        omega
      let A : ℕ := min (X ^ 3) (Y ^ 2)
      let C₀ : ℕ := max (X ^ 3) (Y ^ 2)
      have hA_pos : 0 < A := lt_min (pow_pos hX_pos 3) (pow_pos hY_pos 2)
      have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hA_pos min_le_max
      have hAC_sum : A + K = C₀ := by
        rcases lt_or_gt_of_ne hY2_ne with hlt | hgt
        · have hA : A = Y ^ 2 := min_eq_right hlt.le
          have hC : C₀ = X ^ 3 := max_eq_left hlt.le
          have hK_nat : (K : ℤ) = (X : ℤ) ^ 3 - (Y : ℤ) ^ 2 := by
            rw [hK_int, ← hY2_eq, ← hX3_eq]
            have : (Y : ℤ) ^ 2 - (X : ℤ) ^ 3 ≤ 0 := by
              have : (Y : ℤ) ^ 2 < (X : ℤ) ^ 3 := by exact_mod_cast hlt
              linarith
            rw [abs_of_nonpos this]
            ring
          have hK_eq : K = X ^ 3 - Y ^ 2 := by
            have : (K : ℤ) = ((X ^ 3 - Y ^ 2 : ℕ) : ℤ) := by
              rw [Int.ofNat_sub hlt.le]
              exact_mod_cast hK_nat
            exact_mod_cast this
          rw [hA, hC, hK_eq]
          omega
        · have hA : A = X ^ 3 := min_eq_left hgt.le
          have hC : C₀ = Y ^ 2 := max_eq_right hgt.le
          have hK_nat : (K : ℤ) = (Y : ℤ) ^ 2 - (X : ℤ) ^ 3 := by
            rw [hK_int, ← hY2_eq, ← hX3_eq]
            have : 0 ≤ (Y : ℤ) ^ 2 - (X : ℤ) ^ 3 := by
              have : (X : ℤ) ^ 3 < (Y : ℤ) ^ 2 := by exact_mod_cast hgt
              linarith
            exact abs_of_nonneg this
          have hK_eq : K = Y ^ 2 - X ^ 3 := by
            have : (K : ℤ) = ((Y ^ 2 - X ^ 3 : ℕ) : ℤ) := by
              rw [Int.ofNat_sub hgt.le]
              exact_mod_cast hK_nat
            exact_mod_cast this
          rw [hA, hC, hK_eq]
          omega
      set g := Nat.gcd A K
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hK_pos
      have hg_dvd_A : g ∣ A := Nat.gcd_dvd_left _ _
      have hg_dvd_K : g ∣ K := Nat.gcd_dvd_right _ _
      have hg_dvd_C₀ : g ∣ C₀ := by
        rw [← hAC_sum]
        exact dvd_add hg_dvd_A hg_dvd_K
      set A' := A / g
      set K' := K / g
      set C' := C₀ / g
      have hA'_pos : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA_pos hg_dvd_A) hg_pos
      have hK'_pos : 0 < K' := Nat.div_pos (Nat.le_of_dvd hK_pos hg_dvd_K) hg_pos
      have hsum' : A' + K' = C' := by
        have hmul : g * (A' + K') = g * C' := by
          rw [mul_add, Nat.mul_div_cancel' hg_dvd_A, Nat.mul_div_cancel' hg_dvd_K,
            Nat.mul_div_cancel' hg_dvd_C₀, hAC_sum]
        exact Nat.mul_left_cancel hg_pos hmul
      have hcop' : Nat.Coprime A' K' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hABC_bound := hABC δ hδ_pos A' K' C' hA'_pos hK'_pos hsum' hcop'
      have hrad_le : EffectiveRoth.radical (A' * K' * C') ≤ X * Y * K' := by
        have hprod_pos : 0 < X * Y * K' := by positivity
        apply EffectiveRoth.radical_le_of_prime_dvd hprod_pos
        intro p hp hdvd
        have hAC_dvd_XY : ∀ M, (M = X ^ 3 ∨ M = Y ^ 2) → p ∣ M → p ∣ X * Y := by
          intro M hM hpM
          rcases hM with rfl | rfl
          · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpM) Y
          · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hpM) X
        have hA_cases : A = X ^ 3 ∨ A = Y ^ 2 := min_choice (X ^ 3) (Y ^ 2)
        have hC_cases : C₀ = X ^ 3 ∨ C₀ = Y ^ 2 := max_choice (X ^ 3) (Y ^ 2)
        rcases hp.dvd_mul.mp hdvd with hdvd1 | hdvdC
        · rcases hp.dvd_mul.mp hdvd1 with hdvdA | hdvdK
          · exact dvd_mul_of_dvd_left (hAC_dvd_XY A hA_cases (hdvdA.trans (Nat.div_dvd_of_dvd hg_dvd_A))) K'
          · exact dvd_mul_of_dvd_right hdvdK (X * Y)
        · exact dvd_mul_of_dvd_left (hAC_dvd_XY C₀ hC_cases (hdvdC.trans (Nat.div_dvd_of_dvd hg_dvd_C₀))) K'
      have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      have hg_pos_r : (0 : ℝ) < (g : ℝ) := by linarith
      have hg_le_rpow : (g : ℝ) ≤ (g : ℝ) ^ (1 + δ) := by
        calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (g : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hg_ge1 (by linarith)
      have hC₀_bound : (C₀ : ℝ) ≤ K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) := by
        have hC'_cast : (g : ℝ) * (C' : ℝ) = (C₀ : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hg_dvd_C₀
        have hK'_cast : (g : ℝ) * (K' : ℝ) = (K : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hg_dvd_K
        have hK'_eq : (K' : ℝ) = (K : ℝ) / (g : ℝ) := by
          field_simp [hg_pos_r.ne']
          linarith
        have hrad_r : (EffectiveRoth.radical (A' * K' * C') : ℝ) ≤
            (X : ℝ) * (Y : ℝ) * (K : ℝ) / (g : ℝ) := by
          have h1 : (EffectiveRoth.radical (A' * K' * C') : ℝ) ≤ ((X * Y * K' : ℕ) : ℝ) := by
            exact_mod_cast hrad_le
          push_cast at h1
          rw [hK'_eq] at h1
          linarith [show (X : ℝ) * (Y : ℝ) * ((K : ℝ) / (g : ℝ)) =
            (X : ℝ) * (Y : ℝ) * (K : ℝ) / (g : ℝ) by ring]
        have hrad_pow : (EffectiveRoth.radical (A' * K' * C') : ℝ) ^ (1 + δ) ≤
            ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) / (g : ℝ) ^ (1 + δ) := by
          have h1 := Real.rpow_le_rpow (by positivity) hrad_r (by linarith : (0 : ℝ) ≤ 1 + δ)
          rw [Real.div_rpow (by positivity) (by positivity)] at h1
          exact h1
        have hC'_step : (C' : ℝ) ≤
            K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) / (g : ℝ) ^ (1 + δ) := by
          calc (C' : ℝ)
              ≤ K_cut * (EffectiveRoth.radical (A' * K' * C') : ℝ) ^ (1 + δ) := hABC_bound
            _ ≤ K_cut * (((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) / (g : ℝ) ^ (1 + δ)) := by gcongr
            _ = K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) / (g : ℝ) ^ (1 + δ) := by ring
        calc (C₀ : ℝ) = (g : ℝ) * (C' : ℝ) := hC'_cast.symm
          _ ≤ (g : ℝ) * (K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) / (g : ℝ) ^ (1 + δ)) := by gcongr
          _ = (K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ)) * ((g : ℝ) / (g : ℝ) ^ (1 + δ)) := by ring
          _ ≤ (K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ)) * 1 := by
              gcongr
              exact (div_le_one (Real.rpow_pos_of_pos hg_pos_r _)).mpr hg_le_rpow
          _ = K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) := by ring
      have hX3_le_C₀ : (X : ℝ) ^ 3 ≤ (C₀ : ℝ) := by
        have h1 : X ^ 3 ≤ C₀ := le_max_left _ _
        exact_mod_cast h1
      have hY_le : (Y : ℝ) ≤ Real.sqrt 2 * (X : ℝ) ^ ((3 : ℝ) / 2) := by
        have hY2_r : (Y : ℝ) ^ 2 ≤ 2 * (X : ℝ) ^ 3 := by
          have : (Y ^ 2 : ℕ) ≤ 2 * X ^ 3 := hY2_lt_2X3.le
          exact_mod_cast this
        have hsqrt_le : (Y : ℝ) ≤ Real.sqrt (2 * (X : ℝ) ^ 3) := by
          calc (Y : ℝ) = Real.sqrt ((Y : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (2 * (X : ℝ) ^ 3) := Real.sqrt_le_sqrt hY2_r
        have hsqrt_eq : Real.sqrt (2 * (X : ℝ) ^ 3) = Real.sqrt 2 * (X : ℝ) ^ ((3 : ℝ) / 2) := by
          calc Real.sqrt (2 * (X : ℝ) ^ 3)
              = Real.sqrt 2 * Real.sqrt ((X : ℝ) ^ 3) := Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 2 * ((X : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 2) := by
                rw [Real.sqrt_eq_rpow ((X : ℝ) ^ 3), ← Real.rpow_natCast (X : ℝ) 3]
                norm_cast
            _ = Real.sqrt 2 * (X : ℝ) ^ ((3 : ℝ) / 2) := by
                rw [← Real.rpow_mul (by positivity)]
                norm_num
        linarith
      have hXYK_le : (X : ℝ) * (Y : ℝ) * (K : ℝ) ≤
          Real.sqrt 2 * (X : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ) := by
        calc (X : ℝ) * (Y : ℝ) * (K : ℝ)
            ≤ (X : ℝ) * (Real.sqrt 2 * (X : ℝ) ^ ((3 : ℝ) / 2)) * (K : ℝ) := by gcongr
          _ = Real.sqrt 2 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2)) * (K : ℝ) := by
              rw [Real.rpow_one]; ring
          _ = Real.sqrt 2 * (X : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ) := by
              rw [← Real.rpow_add hX_real_pos]
              norm_num
      have hX3_bound : (X : ℝ) ^ (3 : ℝ) ≤
          K_cut * (Real.sqrt 2) ^ (1 + δ) * (X : ℝ) ^ ((5 : ℝ) / 2 * (1 + δ)) * (K : ℝ) ^ (1 + δ) := by
        have h1 : ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) ≤
            (Real.sqrt 2) ^ (1 + δ) * (X : ℝ) ^ ((5 : ℝ) / 2 * (1 + δ)) * (K : ℝ) ^ (1 + δ) := by
          calc ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ)
              ≤ (Real.sqrt 2 * (X : ℝ) ^ ((5 : ℝ) / 2) * (K : ℝ)) ^ (1 + δ) :=
                Real.rpow_le_rpow (by positivity) hXYK_le (by linarith)
            _ = (Real.sqrt 2 * (X : ℝ) ^ ((5 : ℝ) / 2)) ^ (1 + δ) * (K : ℝ) ^ (1 + δ) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (Real.sqrt 2) ^ (1 + δ) * ((X : ℝ) ^ ((5 : ℝ) / 2)) ^ (1 + δ) * (K : ℝ) ^ (1 + δ) := by
                rw [Real.mul_rpow (by positivity) (by positivity)]
            _ = (Real.sqrt 2) ^ (1 + δ) * (X : ℝ) ^ ((5 : ℝ) / 2 * (1 + δ)) * (K : ℝ) ^ (1 + δ) := by
                rw [← Real.rpow_mul (by positivity)]
        have hX3_r : (X : ℝ) ^ (3 : ℝ) ≤ (X : ℝ) ^ 3 := by norm_cast
        calc (X : ℝ) ^ (3 : ℝ)
            ≤ (C₀ : ℝ) := le_trans hX3_r hX3_le_C₀
          _ ≤ K_cut * ((X : ℝ) * (Y : ℝ) * (K : ℝ)) ^ (1 + δ) := hC₀_bound
          _ ≤ K_cut * ((Real.sqrt 2) ^ (1 + δ) * (X : ℝ) ^ ((5 : ℝ) / 2 * (1 + δ)) * (K : ℝ) ^ (1 + δ)) := by gcongr
          _ = K_cut * (Real.sqrt 2) ^ (1 + δ) * (X : ℝ) ^ ((5 : ℝ) / 2 * (1 + δ)) * (K : ℝ) ^ (1 + δ) := by ring
      have h1d_pos : 0 < 1 + δ := by linarith
      have h_iso : (X : ℝ) ^ (3 - (5 : ℝ) / 2 * (1 + δ)) ≤
          K_cut * (Real.sqrt 2) ^ (1 + δ) * (K : ℝ) ^ (1 + δ) := by
        have hpos_Xp : 0 < (X : ℝ) ^ ((5 : ℝ) / 2 * (1 + δ)) := Real.rpow_pos_of_pos hX_real_pos _
        rw [Real.rpow_sub hX_real_pos]
        rw [div_le_iff₀ hpos_Xp]
        linarith
      have h_root := Real.rpow_le_rpow (by positivity) h_iso (by positivity : (0 : ℝ) ≤ 1 / (1 + δ))
      rw [← Real.rpow_mul (by positivity)] at h_root
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)] at h_root
      have h_id1 : (1 + δ) * (1 / (1 + δ)) = 1 := mul_one_div_cancel h1d_pos.ne'
      rw [h_id1, Real.rpow_one, Real.rpow_one] at h_root
      have h_const_le : K_cut ^ (1 / (1 + δ)) * Real.sqrt 2 ≤ 2 * K_cut := by
        have h1 : K_cut ^ (1 / (1 + δ)) ≤ K_cut := by
          calc K_cut ^ (1 / (1 + δ))
              ≤ K_cut ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK_cut_ge1
                ((div_le_one h1d_pos).mpr (by linarith))
            _ = K_cut := Real.rpow_one _
        have h2 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        calc K_cut ^ (1 / (1 + δ)) * Real.sqrt 2
            ≤ K_cut * 2 := by gcongr
          _ = 2 * K_cut := by ring
      have hexp_ge : 2⁻¹ - ε ≤ (3 - (5 : ℝ) / 2 * (1 + δ)) * (1 / (1 + δ)) := by
        have h_eq : (3 - (5 : ℝ) / 2 * (1 + δ)) * (1 / (1 + δ)) = 2⁻¹ - (3 * δ) / (1 + δ) := by
          field_simp [h1d_pos.ne']
          ring
        rw [h_eq]
        have h_div : (3 * δ) / (1 + δ) ≤ 3 * δ := div_le_self (by positivity) (by linarith)
        linarith
      have hX_eps_le : (X : ℝ) ^ (2⁻¹ - ε) ≤
          (X : ℝ) ^ ((3 - (5 : ℝ) / 2 * (1 + δ)) * (1 / (1 + δ))) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_ge
      have hK_ge_half : (X : ℝ) ^ (2⁻¹ - ε) ≤ (2 * K_cut) * (K : ℝ) := by
        calc (X : ℝ) ^ (2⁻¹ - ε)
            ≤ (X : ℝ) ^ ((3 - (5 : ℝ) / 2 * (1 + δ)) * (1 / (1 + δ))) := hX_eps_le
          _ ≤ K_cut ^ (1 / (1 + δ)) * Real.sqrt 2 * (K : ℝ) := h_root
          _ ≤ (2 * K_cut) * (K : ℝ) := by gcongr
      have hX_eps_pos : 0 < (X : ℝ) ^ (2⁻¹ - ε) := Real.rpow_pos_of_pos hX_real_pos _
      have hK_pos_r : 0 < (K : ℝ) := by exact_mod_cast hK_pos
      have hC_lt : C * (X : ℝ) ^ (2⁻¹ - ε) < (1 / (2 * K_cut)) * (X : ℝ) ^ (2⁻¹ - ε) := by
        have hC_eq : C = 1 / (4 * K_cut) := rfl
        have : C < 1 / (2 * K_cut) := by
          rw [hC_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact mul_lt_mul_of_pos_right this hX_eps_pos
      have h_final : (1 / (2 * K_cut)) * (X : ℝ) ^ (2⁻¹ - ε) ≤ (K : ℝ) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
      linarith

end Hall
