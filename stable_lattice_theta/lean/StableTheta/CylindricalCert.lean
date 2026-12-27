import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Exact Cylindrical `(2, 1)` Certificates for `n = 8, ..., 24`

This module is 100% self-contained and uses ONLY standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound` — zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms).

Contents:
1. **Elementary Lemma 1** (`theta_le_of_M2_bounds`, `theta_lt_thetaZn_of_L_gt_L1`):
   Rules out `L > L_1(n)` in 3 lines from `M_2 + M_2^* = (n/2) Θ` and
   `M_2, M_2^* ≥ π L^2 (Θ - 1)`.
2. **Fixed-point interval arithmetic** (`Ival`, scale `S = 10^12`) with sound
   bounds on `π` (from `Real.pi_gt_d20` / `Real.pi_lt_d20`) and `exp(-x)`
   (from `Real.exp_bound'` and `Real.sum_le_exp_of_nonneg`), plus the certified
   lower bound `10864348 / 10^7 < 1 + 2 e^{-π} + 2 e^{-4π}`.
3. **Centered Taylor degree-≤4 polynomial lower bound & adaptive bisection**.
4. **Exact `(2, 1)` cylindrical certificate verifier** (`Cert21`, `checkCert21`)
   and its **Master Soundness Theorem** (`cert21_sound`).
5. **All 75 exact rational certificates** covering `n = 8, ..., 24` on `[1, L_end n]`,
   all kernel-checked via `decide`, plus `L_end n > L_1(n)` and the unified theorem
   `no_interior_global_max_8_to_24`.
-/

namespace StableTheta.CylindricalCert

open Real

/-! ## Section 1: Elementary Lemma 1 -/

/-- Elementary 3-line upper bound on `Θ` from second-moment bounds:
if `M2 + M2s = (n/2) * Θ`, `M2 ≥ π L^2 (Θ - 1)`, `M2s ≥ π L^2 (Θ - 1)`,
and `(4π / n) L^2 > 1`, then `Θ ≤ 1 + 1 / ((4π / n) L^2 - 1)`. -/
theorem theta_le_of_M2_bounds {n : ℕ} (hn : 1 ≤ n) {L Θ M2 M2s : ℝ}
    (hsum : M2 + M2s = (n : ℝ) / 2 * Θ)
    (hM2 : Real.pi * L ^ 2 * (Θ - 1) ≤ M2)
    (hM2s : Real.pi * L ^ 2 * (Θ - 1) ≤ M2s)
    (hL : 1 < 4 * Real.pi / (n : ℝ) * L ^ 2) :
    Θ ≤ 1 + 1 / (4 * Real.pi / (n : ℝ) * L ^ 2 - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 2 * Real.pi * L ^ 2 * (Θ - 1) ≤ (n : ℝ) / 2 * Θ := by linarith
  have h2 : (4 * Real.pi / (n : ℝ) * L ^ 2 - 1) * (Θ - 1) ≤ 1 := by
    have hmul : (n : ℝ) * ((4 * Real.pi / (n : ℝ) * L ^ 2 - 1) * (Θ - 1)) ≤ (n : ℝ) * 1 := by
      have heq : (n : ℝ) * ((4 * Real.pi / (n : ℝ) * L ^ 2 - 1) * (Θ - 1)) =
          4 * Real.pi * L ^ 2 * (Θ - 1) - (n : ℝ) * (Θ - 1) := by
        field_simp
      rw [heq]
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  have hden : 0 < 4 * Real.pi / (n : ℝ) * L ^ 2 - 1 := by linarith
  have h3 : Θ - 1 ≤ 1 / (4 * Real.pi / (n : ℝ) * L ^ 2 - 1) :=
    (le_div_iff₀ hden).mpr (by linarith)
  linarith

/-- Consequence of Elementary Lemma 1: if `L^2 > (n / (4π)) * (1 + 1 / (θ^n - 1))`
for any `θ > 1`, then `Θ < θ^n`. -/
theorem theta_lt_thetaZn_of_L_gt_L1 {n : ℕ} (hn : 1 ≤ n) {L Θ M2 M2s θ : ℝ}
    (hθ : 1 < θ)
    (hsum : M2 + M2s = (n : ℝ) / 2 * Θ)
    (hM2 : Real.pi * L ^ 2 * (Θ - 1) ≤ M2)
    (hM2s : Real.pi * L ^ 2 * (Θ - 1) ≤ M2s)
    (hL2 : (n : ℝ) / (4 * Real.pi) * (1 + 1 / (θ ^ n - 1)) < L ^ 2) :
    Θ < θ ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hθn : 1 < θ ^ n := one_lt_pow₀ hθ (by omega)
  have hθn_sub : 0 < θ ^ n - 1 := by linarith
  have h4pi_n : 0 < 4 * Real.pi / (n : ℝ) := by positivity
  have hstep : 1 + 1 / (θ ^ n - 1) < 4 * Real.pi / (n : ℝ) * L ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hL2 h4pi_n
    have heq : 4 * Real.pi / (n : ℝ) * ((n : ℝ) / (4 * Real.pi) * (1 + 1 / (θ ^ n - 1))) =
        1 + 1 / (θ ^ n - 1) := by
      field_simp
    linarith
  have hinv_pos : 0 < 1 / (θ ^ n - 1) := by positivity
  have hL : 1 < 4 * Real.pi / (n : ℝ) * L ^ 2 := by linarith
  have hbound := theta_le_of_M2_bounds hn hsum hM2 hM2s hL
  have hden : 1 / (θ ^ n - 1) < 4 * Real.pi / (n : ℝ) * L ^ 2 - 1 := by linarith
  have hrecip : 1 / (4 * Real.pi / (n : ℝ) * L ^ 2 - 1) < θ ^ n - 1 := by
    have h1 := one_div_lt_one_div_of_lt hinv_pos hden
    rw [one_div_one_div] at h1
    exact h1
  linarith

/-! ## Section 2: Fixed-Point Interval Arithmetic (`S = 10^12`) -/

/-- Fixed-point scale `S = 10^12`. -/
def S : ℤ := 1000000000000

lemma S_pos : (0 : ℤ) < S := by decide
lemma S_pos_real : (0 : ℝ) < (S : ℝ) := by norm_num [S]

/-- Floor division `⌊a / b⌋` for `b > 0`. -/
@[inline] def divFloor (a b : ℤ) : ℤ := a / b

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
@[inline] def divCeil (a b : ℤ) : ℤ := -((-a) / b)

lemma divFloor_le_div (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((divFloor a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]
  have h : (a / b) * b ≤ a := by
    have := Int.mul_ediv_add_emod a b
    have hmod : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  exact_mod_cast h

lemma div_le_divCeil (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : ℤ) : ℝ) := by
  have h := divFloor_le_div (-a) hb
  simp only [divFloor, divCeil, Int.cast_neg, neg_div] at h ⊢
  linarith

/-- A closed interval `[lo / S, hi / S]`. -/
structure Ival where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

/-- Membership of `x : ℝ` in `[I.lo / S, I.hi / S]`. -/
def Ival.mem (I : Ival) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

@[inline] def Ival.ofInt (k : ℤ) : Ival := ⟨k * S, k * S⟩

lemma Ival.ofInt_mem (k : ℤ) : (Ival.ofInt k).mem (k : ℝ) := by
  simp only [Ival.mem, Ival.ofInt, Int.cast_mul]
  have hS : (S : ℝ) ≠ 0 := ne_of_gt S_pos_real
  constructor <;> rw [mul_div_cancel_right₀ _ hS]

@[inline] def Ival.ofRat (num : ℤ) (den : ℤ) : Ival :=
  ⟨divFloor (num * S) den, divCeil (num * S) den⟩

lemma Ival.ofRat_mem (num : ℤ) {den : ℤ} (hd : 0 < den) :
    (Ival.ofRat num den).mem ((num : ℝ) / (den : ℝ)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have h1 := divFloor_le_div (num * S) hd
  have h2 := div_le_divCeil (num * S) hd
  simp only [Ival.mem, Ival.ofRat]
  constructor
  · rw [div_le_iff₀ hS]
    calc ((divFloor (num * S) den : ℤ) : ℝ)
        ≤ ((num * S : ℤ) : ℝ) / (den : ℝ) := h1
      _ = (num : ℝ) / (den : ℝ) * (S : ℝ) := by push_cast; ring
  · rw [le_div_iff₀ hS]
    calc (num : ℝ) / (den : ℝ) * (S : ℝ)
        = ((num * S : ℤ) : ℝ) / (den : ℝ) := by push_cast; ring
      _ ≤ ((divCeil (num * S) den : ℤ) : ℝ) := h2

@[inline] def Ival.ofQ (q : ℚ) : Ival :=
  Ival.ofRat q.num (q.den : ℤ)

lemma Ival.ofQ_mem (q : ℚ) : (Ival.ofQ q).mem (q : ℝ) := by
  have hd : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have h := Ival.ofRat_mem q.num hd
  have hq : ((q.num : ℝ) / ((q.den : ℤ) : ℝ)) = (q : ℝ) := by
    rw [Int.cast_natCast, ← Rat.cast_def]
  rwa [hq] at h

@[inline] def Ival.add (a b : Ival) : Ival := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] def Ival.sub (a b : Ival) : Ival := ⟨a.lo - b.hi, a.hi - b.lo⟩
@[inline] def Ival.neg (a : Ival) : Ival := ⟨-a.hi, -a.lo⟩

lemma Ival.add_mem {a b : Ival} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  simp only [Ival.mem, Ival.add, Int.cast_add, add_div] at *
  exact ⟨by linarith, by linarith⟩

lemma Ival.sub_mem {a b : Ival} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by
  simp only [Ival.mem, Ival.sub, Int.cast_sub, sub_div] at *
  exact ⟨by linarith, by linarith⟩

lemma Ival.neg_mem {a : Ival} {x : ℝ} (hx : a.mem x) :
    a.neg.mem (-x) := by
  simp only [Ival.mem, Ival.neg, Int.cast_neg, neg_div] at *
  exact ⟨by linarith, by linarith⟩

@[inline] def Ival.mul (a b : Ival) : Ival :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨divFloor mn S, divCeil mx S⟩

lemma Ival.mul_mem {a b : Ival} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := by positivity
  set p1 := a.lo * b.lo
  set p2 := a.lo * b.hi
  set p3 := a.hi * b.lo
  set p4 := a.hi * b.hi
  set mn := min (min p1 p2) (min p3 p4)
  set mx := max (max p1 p2) (max p3 p4)
  have hmn1 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by
    exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
  have hmn2 : (mn : ℝ) ≤ (a.lo : ℝ) * (b.hi : ℝ) := by
    exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
  have hmn3 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.lo : ℝ) := by
    exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
  have hmn4 : (mn : ℝ) ≤ (a.hi : ℝ) * (b.hi : ℝ) := by
    exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
  have hmx1 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
  have hmx2 : (a.lo : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
  have hmx3 : (a.hi : ℝ) * (b.lo : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hmx4 : (a.hi : ℝ) * (b.hi : ℝ) ≤ (mx : ℝ) := by
    exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
  have hx1 : (a.lo : ℝ) ≤ x * (S : ℝ) := (div_le_iff₀ hS).mp hx.1
  have hx2 : x * (S : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ hS).mp hx.2
  have hy1 : (b.lo : ℝ) ≤ y * (S : ℝ) := (div_le_iff₀ hS).mp hy.1
  have hy2 : y * (S : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ hS).mp hy.2
  have hprod_lo : (mn : ℝ) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) := by
    rcases le_or_gt 0 (x * (S : ℝ)) with hx0 | hx0
    · rcases le_or_gt 0 (y * (S : ℝ)) with hy0 | hy0
      · have h1 : (a.lo : ℝ) * (y * (S : ℝ)) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hx1 hy0
        rcases le_or_gt 0 (a.lo : ℝ) with ha0 | ha0
        · exact le_trans hmn1 (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) h1)
        · exact le_trans hmn2 (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_lt ha0)) h1)
      · have h1 : (a.hi : ℝ) * (y * (S : ℝ)) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonpos_right hx2 (le_of_lt hy0)
        have ha0 : 0 ≤ (a.hi : ℝ) := le_trans hx0 hx2
        exact le_trans hmn3 (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) h1)
    · rcases le_or_gt 0 (y * (S : ℝ)) with hy0 | hy0
      · have h1 : (a.lo : ℝ) * (y * (S : ℝ)) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hx1 hy0
        have ha0 : (a.lo : ℝ) ≤ 0 := le_trans hx1 (le_of_lt hx0)
        exact le_trans hmn2 (le_trans (mul_le_mul_of_nonpos_left hy2 ha0) h1)
      · have h1 : (a.hi : ℝ) * (y * (S : ℝ)) ≤ (x * (S : ℝ)) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonpos_right hx2 (le_of_lt hy0)
        rcases le_or_gt 0 (a.hi : ℝ) with ha0 | ha0
        · exact le_trans hmn3 (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) h1)
        · exact le_trans hmn4 (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_lt ha0)) h1)
  have hprod_hi : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (mx : ℝ) := by
    rcases le_or_gt 0 (x * (S : ℝ)) with hx0 | hx0
    · rcases le_or_gt 0 (y * (S : ℝ)) with hy0 | hy0
      · have h1 : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (a.hi : ℝ) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hx2 hy0
        have ha0 : 0 ≤ (a.hi : ℝ) := le_trans hx0 hx2
        exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy2 ha0) hmx4)
      · have h1 : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (a.lo : ℝ) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonpos_right hx1 (le_of_lt hy0)
        rcases le_or_gt 0 (a.lo : ℝ) with ha0 | ha0
        · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy2 ha0) hmx2)
        · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_lt ha0)) hmx1)
    · rcases le_or_gt 0 (y * (S : ℝ)) with hy0 | hy0
      · have h1 : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (a.hi : ℝ) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hx2 hy0
        rcases le_or_gt 0 (a.hi : ℝ) with ha0 | ha0
        · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hy2 ha0) hmx4)
        · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hy1 (le_of_lt ha0)) hmx3)
      · have h1 : (x * (S : ℝ)) * (y * (S : ℝ)) ≤ (a.lo : ℝ) * (y * (S : ℝ)) :=
          mul_le_mul_of_nonpos_right hx1 (le_of_lt hy0)
        have ha0 : (a.lo : ℝ) ≤ 0 := le_trans hx1 (le_of_lt hx0)
        exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hy1 ha0) hmx1)
  simp only [Ival.mem, Ival.mul]
  constructor
  · have hfl := divFloor_le_div mn S_pos
    calc ((divFloor mn S : ℤ) : ℝ) / (S : ℝ)
        ≤ ((mn : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
      _ = (mn : ℝ) / ((S : ℝ) * (S : ℝ)) := by ring
      _ ≤ (x * (S : ℝ)) * (y * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) := by gcongr
      _ = x * y := by field_simp
  · have hcl := div_le_divCeil mx S_pos
    calc x * y
        = (x * (S : ℝ)) * (y * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) := by field_simp
      _ ≤ (mx : ℝ) / ((S : ℝ) * (S : ℝ)) := by gcongr
      _ = ((mx : ℝ) / (S : ℝ)) / (S : ℝ) := by ring
      _ ≤ ((divCeil mx S : ℤ) : ℝ) / (S : ℝ) := by gcongr

@[inline] def Ival.divNat (a : Ival) (k : ℤ) : Ival :=
  ⟨divFloor a.lo k, divCeil a.hi k⟩

lemma Ival.divNat_mem {a : Ival} {x : ℝ} (hx : a.mem x) {k : ℤ} (hk : 0 < k) :
    (a.divNat k).mem (x / (k : ℝ)) := by
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  simp only [Ival.mem, Ival.divNat]
  constructor
  · calc ((divFloor a.lo k : ℤ) : ℝ) / (S : ℝ)
        ≤ ((a.lo : ℝ) / (k : ℝ)) / (S : ℝ) := by gcongr; exact divFloor_le_div a.lo hk
      _ = ((a.lo : ℝ) / (S : ℝ)) / (k : ℝ) := by ring
      _ ≤ x / (k : ℝ) := by gcongr; exact hx.1
  · calc x / (k : ℝ)
        ≤ ((a.hi : ℝ) / (S : ℝ)) / (k : ℝ) := by gcongr; exact hx.2
      _ = ((a.hi : ℝ) / (k : ℝ)) / (S : ℝ) := by ring
      _ ≤ ((divCeil a.hi k : ℤ) : ℝ) / (S : ℝ) := by gcongr; exact div_le_divCeil a.hi hk

@[inline] def Ival.invPos (a : Ival) : Ival :=
  ⟨divFloor (S * S) a.hi, divCeil (S * S) a.lo⟩

lemma Ival.invPos_mem {a : Ival} {x : ℝ} (hx : a.mem x) (hlo : 0 < a.lo) :
    a.invPos.mem (1 / x) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hlor : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast hlo
  have hloS : 0 < (a.lo : ℝ) / (S : ℝ) := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hloS hx.1
  have hhi_pos : 0 < a.hi := by
    have : (a.lo : ℝ) / (S : ℝ) ≤ (a.hi : ℝ) / (S : ℝ) := le_trans hx.1 hx.2
    have : (a.lo : ℝ) ≤ (a.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast lt_of_lt_of_le hlor this
  have hhir : (0 : ℝ) < (a.hi : ℝ) := by exact_mod_cast hhi_pos
  simp only [Ival.mem, Ival.invPos]
  constructor
  · calc ((divFloor (S * S) a.hi : ℤ) : ℝ) / (S : ℝ)
        ≤ (((S * S : ℤ) : ℝ) / (a.hi : ℝ)) / (S : ℝ) := by gcongr; exact divFloor_le_div (S * S) hhi_pos
      _ = 1 / ((a.hi : ℝ) / (S : ℝ)) := by push_cast; field_simp
      _ ≤ 1 / x := one_div_le_one_div_of_le hx_pos hx.2
  · calc 1 / x
        ≤ 1 / ((a.lo : ℝ) / (S : ℝ)) := one_div_le_one_div_of_le hloS hx.1
      _ = (((S * S : ℤ) : ℝ) / (a.lo : ℝ)) / (S : ℝ) := by push_cast; field_simp
      _ ≤ ((divCeil (S * S) a.lo : ℤ) : ℝ) / (S : ℝ) := by gcongr; exact div_le_divCeil (S * S) hlo

def Ival.pow (a : Ival) : ℕ → Ival
  | 0 => Ival.ofInt 1
  | k + 1 => (a.pow k).mul a

lemma Ival.pow_mem {a : Ival} {x : ℝ} (hx : a.mem x) : ∀ k : ℕ, (a.pow k).mem (x ^ k)
  | 0 => by simpa [Ival.pow] using Ival.ofInt_mem 1
  | k + 1 => by
    rw [pow_succ, Ival.pow]
    exact Ival.mul_mem (Ival.pow_mem hx k) hx

@[inline] def Ival.absHi (a : Ival) : ℤ := max (-a.lo) a.hi

lemma Ival.abs_le_absHi {a : Ival} {x : ℝ} (hx : a.mem x) :
    |x| ≤ (a.absHi : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  rw [abs_le]
  have h1 : (-a.lo : ℝ) ≤ (a.absHi : ℝ) := by exact_mod_cast le_max_left (-a.lo) a.hi
  have h2 : (a.hi : ℝ) ≤ (a.absHi : ℝ) := by exact_mod_cast le_max_right (-a.lo) a.hi
  constructor
  · have : -((a.absHi : ℝ) / (S : ℝ)) ≤ (a.lo : ℝ) / (S : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hS)
    exact le_trans this hx.1
  · exact le_trans hx.2 (div_le_div_of_nonneg_right h2 (le_of_lt hS))

/-- Tight rational interval for `π` from Mathlib's `pi_gt_d20` and `pi_lt_d20`. -/
def piIval : Ival := ⟨3141592653589, 3141592653590⟩

lemma piIval_mem : piIval.mem Real.pi := by
  simp only [Ival.mem, piIval, S]
  constructor
  · linarith [Real.pi_gt_d20]
  · linarith [Real.pi_lt_d20]

/-- Sound interval for `exp(-x)` when `0 ≤ xlo ≤ x * S ≤ xhi ≤ 16 * S`.
Uses `exp(-x) = 1 / (exp(x / 16))^16` and degree-7 Taylor with `Real.exp_bound'`. -/
def expNegIval (xlo xhi : ℤ) : Ival :=
  let y : Ival := ⟨divFloor xlo 16, divCeil xhi 16⟩
  let y1 := y
  let y2 := y1.mul y
  let y3 := y2.mul y
  let y4 := y3.mul y
  let y5 := y4.mul y
  let y6 := y5.mul y
  let y7 := y6.mul y
  let y8 := y7.mul y
  let s := ((((((Ival.ofInt 1).add y1).add (y2.divNat 2)).add (y3.divNat 6)).add
    (y4.divNat 24)).add (y5.divNat 120)).add (y6.divNat 720) |>.add (y7.divNat 5040)
  let remHi := divCeil (y8.hi * 9) 322560
  let ey : Ival := ⟨s.lo, s.hi + remHi⟩
  let e2 := ey.mul ey
  let e4 := e2.mul e2
  let e8 := e4.mul e4
  let e16 := e8.mul e8
  e16.invPos

lemma expNegIval_mem {xlo xhi : ℤ} {x : ℝ}
    (hx : (Ival.mk xlo xhi).mem x) (hlo : 0 ≤ xlo) (hhi : xhi ≤ 16 * S) :
    (expNegIval xlo xhi).mem (Real.exp (-x)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  set y : ℝ := x / 16
  have hy_nonneg : 0 ≤ y := by
    have : (0 : ℝ) ≤ (xlo : ℝ) / (S : ℝ) := by
      have : (0 : ℝ) ≤ (xlo : ℝ) := by exact_mod_cast hlo
      positivity
    simp only [y]; linarith [hx.1]
  have hy_le_one : y ≤ 1 := by
    have : (xhi : ℝ) / (S : ℝ) ≤ 16 := by
      rw [div_le_iff₀ hS]
      have : (xhi : ℝ) ≤ 16 * (S : ℝ) := by exact_mod_cast hhi
      linarith
    simp only [y]; linarith [hx.2]
  set yI : Ival := ⟨divFloor xlo 16, divCeil xhi 16⟩
  have hyI : yI.mem y := Ival.divNat_mem hx (by decide : (0 : ℤ) < 16)
  have hy2 : (yI.mul yI).mem (y * y) := Ival.mul_mem hyI hyI
  have hy3 : ((yI.mul yI).mul yI).mem (y * y * y) := Ival.mul_mem hy2 hyI
  have hy4 : (((yI.mul yI).mul yI).mul yI).mem (y * y * y * y) := Ival.mul_mem hy3 hyI
  have hy5 : ((((yI.mul yI).mul yI).mul yI).mul yI).mem (y * y * y * y * y) := Ival.mul_mem hy4 hyI
  have hy6 : (((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).mem (y * y * y * y * y * y) :=
    Ival.mul_mem hy5 hyI
  have hy7 : ((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).mul yI).mem
      (y * y * y * y * y * y * y) := Ival.mul_mem hy6 hyI
  have hy8 : (((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).mul yI).mul yI).mem
      (y * y * y * y * y * y * y * y) := Ival.mul_mem hy7 hyI
  set sI := ((((((Ival.ofInt 1).add yI).add ((yI.mul yI).divNat 2)).add
    (((yI.mul yI).mul yI).divNat 6)).add ((((yI.mul yI).mul yI).mul yI).divNat 24)).add
    (((((yI.mul yI).mul yI).mul yI).mul yI).divNat 120)).add
    ((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).divNat 720) |>.add
    (((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).mul yI).divNat 5040)
  have hsI : sI.mem (∑ m ∈ Finset.range 8, y ^ m / (m.factorial : ℝ)) := by
    have hsum_eq : (∑ m ∈ Finset.range 8, y ^ m / (m.factorial : ℝ)) =
        (((((((1 : ℝ) + y) + y * y / (2 : ℤ)) + y * y * y / (6 : ℤ)) +
          y * y * y * y / (24 : ℤ)) + y * y * y * y * y / (120 : ℤ)) +
          y * y * y * y * y * y / (720 : ℤ)) +
          y * y * y * y * y * y * y / (5040 : ℤ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      push_cast; ring
    rw [hsum_eq]
    exact Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem
      (Ival.add_mem (Ival.add_mem (by simpa using Ival.ofInt_mem 1) hyI)
        (Ival.divNat_mem hy2 (by decide)))
        (Ival.divNat_mem hy3 (by decide)))
        (Ival.divNat_mem hy4 (by decide)))
        (Ival.divNat_mem hy5 (by decide)))
        (Ival.divNat_mem hy6 (by decide)))
        (Ival.divNat_mem hy7 (by decide))
  set y8I := ((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).mul yI).mul yI
  set remHi : ℤ := divCeil (y8I.hi * 9) 322560
  set eyI : Ival := ⟨sI.lo, sI.hi + remHi⟩
  have heyI : eyI.mem (Real.exp y) := by
    constructor
    · exact le_trans hsI.1 (Real.sum_le_exp_of_nonneg hy_nonneg 8)
    · have hup := Real.exp_bound' hy_nonneg hy_le_one (n := 8) (by norm_num)
      have hy8_eq : y ^ 8 = y * y * y * y * y * y * y * y := by ring
      have hrem : y ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) ≤
          (remHi : ℝ) / (S : ℝ) := by
        have hfact : ((Nat.factorial 8 : ℝ) * (8 : ℕ)) = 322560 := by
          have : Nat.factorial 8 = 40320 := by decide
          rw [this]; norm_num
        rw [hfact, hy8_eq]
        have hcl := div_le_divCeil (y8I.hi * 9) (by decide : (0 : ℤ) < 322560)
        calc (y * y * y * y * y * y * y * y) * ((8 : ℕ) + 1) / 322560
            ≤ ((y8I.hi : ℝ) / (S : ℝ)) * 9 / 322560 := by
              have := hy8.2
              norm_num; linarith
          _ = (((y8I.hi * 9 : ℤ) : ℝ) / (322560 : ℤ)) / (S : ℝ) := by push_cast; ring
          _ ≤ (remHi : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcl (le_of_lt hS)
      calc Real.exp y
          ≤ (∑ m ∈ Finset.range 8, y ^ m / (m.factorial : ℝ)) +
              y ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) := hup
        _ ≤ (sI.hi : ℝ) / (S : ℝ) + (remHi : ℝ) / (S : ℝ) := add_le_add hsI.2 hrem
        _ = ((sI.hi + remHi : ℤ) : ℝ) / (S : ℝ) := by push_cast; ring
  set e2I := eyI.mul eyI
  set e4I := e2I.mul e2I
  set e8I := e4I.mul e4I
  set e16I := e8I.mul e8I
  have he2 : e2I.mem (Real.exp y * Real.exp y) := Ival.mul_mem heyI heyI
  have he4 : e4I.mem ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) := Ival.mul_mem he2 he2
  have he8 : e8I.mem (((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
      ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y))) := Ival.mul_mem he4 he4
  have he16 : e16I.mem (Real.exp x) := by
    have hmul := Ival.mul_mem he8 he8
    have hexp : (((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
        ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y))) *
        (((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y)) *
        ((Real.exp y * Real.exp y) * (Real.exp y * Real.exp y))) = Real.exp x := by
      simp only [← Real.exp_add]
      congr 1; simp only [y]; ring
    rwa [hexp] at hmul
  -- Show e16I.lo > 0 so invPos_mem applies
  have hyI_lo : 0 ≤ yI.lo := by
    change 0 ≤ xlo / 16
    exact Int.ediv_nonneg hlo (by decide)
  have hmul_nonneg : ∀ a b : Ival, 0 ≤ a.lo → a.lo ≤ a.hi → 0 ≤ b.lo → b.lo ≤ b.hi →
      0 ≤ (a.mul b).lo ∧ (a.mul b).lo ≤ (a.mul b).hi := by
    intro a b ha1 ha2 hb1 hb2
    have h1 : 0 ≤ a.lo * b.lo := mul_nonneg ha1 hb1
    have h2 : 0 ≤ a.lo * b.hi := mul_nonneg ha1 (le_trans hb1 hb2)
    have h3 : 0 ≤ a.hi * b.lo := mul_nonneg (le_trans ha1 ha2) hb1
    have h4 : 0 ≤ a.hi * b.hi := mul_nonneg (le_trans ha1 ha2) (le_trans hb1 hb2)
    have hmn : 0 ≤ min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) :=
      le_min (le_min h1 h2) (le_min h3 h4)
    have hmnmx : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤
        max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) :=
      le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    constructor
    · exact Int.ediv_nonneg hmn (le_of_lt S_pos)
    · have hfl := divFloor_le_div (min (min (a.lo * b.lo) (a.lo * b.hi))
        (min (a.hi * b.lo) (a.hi * b.hi))) S_pos
      have hcl := div_le_divCeil (max (max (a.lo * b.lo) (a.lo * b.hi))
        (max (a.hi * b.lo) (a.hi * b.hi))) S_pos
      have hle : ((min (min (a.lo * b.lo) (a.lo * b.hi))
          (min (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (S : ℝ) ≤
          ((max (max (a.lo * b.lo) (a.lo * b.hi))
          (max (a.hi * b.lo) (a.hi * b.hi)) : ℤ) : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmnmx) (le_of_lt hS)
      exact_mod_cast le_trans hfl (le_trans hle hcl)
  have hle_of_mem : ∀ {I : Ival} {z : ℝ}, I.mem z → I.lo ≤ I.hi := by
    intro I z hz
    have : (I.lo : ℝ) / (S : ℝ) ≤ (I.hi : ℝ) / (S : ℝ) := le_trans hz.1 hz.2
    have : (I.lo : ℝ) ≤ (I.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast this
  have hmul_ge_S : ∀ a : Ival, S ≤ a.lo → a.lo ≤ a.hi → S ≤ (a.mul a).lo := by
    intro a ha1 ha2
    have h1 : S * S ≤ a.lo * a.lo := mul_le_mul ha1 ha1 (le_of_lt S_pos) (le_trans (le_of_lt S_pos) ha1)
    have h2 : S * S ≤ a.lo * a.hi := mul_le_mul ha1 (le_trans ha1 ha2) (le_of_lt S_pos) (le_trans (le_of_lt S_pos) ha1)
    have h3 : S * S ≤ a.hi * a.lo := mul_le_mul (le_trans ha1 ha2) ha1 (le_of_lt S_pos) (le_trans (le_of_lt S_pos) (le_trans ha1 ha2))
    have h4 : S * S ≤ a.hi * a.hi := mul_le_mul (le_trans ha1 ha2) (le_trans ha1 ha2) (le_of_lt S_pos) (le_trans (le_of_lt S_pos) (le_trans ha1 ha2))
    have hmn : S * S ≤ min (min (a.lo * a.lo) (a.lo * a.hi)) (min (a.hi * a.lo) (a.hi * a.hi)) :=
      le_min (le_min h1 h2) (le_min h3 h4)
    have hdiv := Int.ediv_le_ediv S_pos hmn
    simpa [Ival.mul, divFloor, Int.mul_ediv_cancel _ (ne_of_gt S_pos)] using hdiv
  have hy2_nn := hmul_nonneg yI yI hyI_lo (hle_of_mem hyI) hyI_lo (hle_of_mem hyI)
  have hy3_nn := hmul_nonneg _ yI hy2_nn.1 hy2_nn.2 hyI_lo (hle_of_mem hyI)
  have hy4_nn := hmul_nonneg _ yI hy3_nn.1 hy3_nn.2 hyI_lo (hle_of_mem hyI)
  have hy5_nn := hmul_nonneg _ yI hy4_nn.1 hy4_nn.2 hyI_lo (hle_of_mem hyI)
  have hy6_nn := hmul_nonneg _ yI hy5_nn.1 hy5_nn.2 hyI_lo (hle_of_mem hyI)
  have hy7_nn := hmul_nonneg _ yI hy6_nn.1 hy6_nn.2 hyI_lo (hle_of_mem hyI)
  have hey_ge_S : S ≤ eyI.lo := by
    have hd2 : 0 ≤ ((yI.mul yI).divNat 2).lo := Int.ediv_nonneg hy2_nn.1 (by decide)
    have hd3 : 0 ≤ (((yI.mul yI).mul yI).divNat 6).lo := Int.ediv_nonneg hy3_nn.1 (by decide)
    have hd4 : 0 ≤ ((((yI.mul yI).mul yI).mul yI).divNat 24).lo := Int.ediv_nonneg hy4_nn.1 (by decide)
    have hd5 : 0 ≤ (((((yI.mul yI).mul yI).mul yI).mul yI).divNat 120).lo := Int.ediv_nonneg hy5_nn.1 (by decide)
    have hd6 : 0 ≤ ((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).divNat 720).lo := Int.ediv_nonneg hy6_nn.1 (by decide)
    have hd7 : 0 ≤ (((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).mul yI).divNat 5040).lo := Int.ediv_nonneg hy7_nn.1 (by decide)
    have heylo : eyI.lo = 1 * S + yI.lo + ((yI.mul yI).divNat 2).lo + (((yI.mul yI).mul yI).divNat 6).lo +
      ((((yI.mul yI).mul yI).mul yI).divNat 24).lo + (((((yI.mul yI).mul yI).mul yI).mul yI).divNat 120).lo +
      ((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).divNat 720).lo +
      (((((((yI.mul yI).mul yI).mul yI).mul yI).mul yI).mul yI).divNat 5040).lo := rfl
    linarith
  have he2_ge_S : S ≤ e2I.lo := hmul_ge_S eyI hey_ge_S (hle_of_mem heyI)
  have he4_ge_S : S ≤ e4I.lo := hmul_ge_S e2I he2_ge_S (hle_of_mem he2)
  have he8_ge_S : S ≤ e8I.lo := hmul_ge_S e4I he4_ge_S (hle_of_mem he4)
  have he16_ge_S : S ≤ e16I.lo := hmul_ge_S e8I he8_ge_S (hle_of_mem he8)
  have hinv := Ival.invPos_mem he16 (lt_of_lt_of_le S_pos he16_ge_S)
  rwa [one_div, ← Real.exp_neg] at hinv

/-- Certified rational lower bound on `θ_3(i) ≥ 1 + 2 e^{-π} + 2 e^{-4π} > 10864348 / 10^7`. -/
def theta0Q : ℚ := 10864348 / 10000000

theorem theta3_gt_theta0 :
    (theta0Q : ℝ) < 1 + 2 * Real.exp (-Real.pi) + 2 * Real.exp (-4 * Real.pi) := by
  have h1 : (expNegIval piIval.lo piIval.hi).mem (Real.exp (-Real.pi)) :=
    expNegIval_mem piIval_mem (by decide) (by decide)
  have h4pi : (Ival.mk (4 * piIval.lo) (4 * piIval.hi)).mem (4 * Real.pi) := by
    have hp := piIval_mem
    simp only [Ival.mem] at hp ⊢
    push_cast
    constructor <;> (rw [mul_div_assoc]; linarith)
  have h4 := expNegIval_mem h4pi (by decide) (by decide)
  have hchk : (1086434800000 : ℤ) < S + 2 * (expNegIval piIval.lo piIval.hi).lo +
      2 * (expNegIval (4 * piIval.lo) (4 * piIval.hi)).lo := by decide
  have hchkR : (1086434800000 : ℝ) < (S : ℝ) +
      2 * ((expNegIval piIval.lo piIval.hi).lo : ℝ) +
      2 * ((expNegIval (4 * piIval.lo) (4 * piIval.hi)).lo : ℝ) := by exact_mod_cast hchk
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have heq : (theta0Q : ℝ) = (1086434800000 : ℝ) / (S : ℝ) := by
    norm_num [theta0Q, S]
  rw [heq]
  have hlo1 := h1.1
  have hlo4 := h4.1
  have h4eq : Real.exp (-(4 * Real.pi)) = Real.exp (-4 * Real.pi) := by ring_nf
  rw [h4eq] at hlo4
  have hsum : ((S : ℝ) + 2 * ((expNegIval piIval.lo piIval.hi).lo : ℝ) +
      2 * ((expNegIval (4 * piIval.lo) (4 * piIval.hi)).lo : ℝ)) / (S : ℝ) ≤
      1 + 2 * Real.exp (-Real.pi) + 2 * Real.exp (-4 * Real.pi) := by
    have : ((S : ℝ) + 2 * ((expNegIval piIval.lo piIval.hi).lo : ℝ) +
        2 * ((expNegIval (4 * piIval.lo) (4 * piIval.hi)).lo : ℝ)) / (S : ℝ) =
        1 + 2 * (((expNegIval piIval.lo piIval.hi).lo : ℝ) / (S : ℝ)) +
        2 * (((expNegIval (4 * piIval.lo) (4 * piIval.hi)).lo : ℝ) / (S : ℝ)) := by
      field_simp
    linarith
  have hlt : (1086434800000 : ℝ) / (S : ℝ) <
      ((S : ℝ) + 2 * ((expNegIval piIval.lo piIval.hi).lo : ℝ) +
      2 * ((expNegIval (4 * piIval.lo) (4 * piIval.hi)).lo : ℝ)) / (S : ℝ) := by
    exact div_lt_div_of_pos_right hchkR hS
  linarith

/-! ## Section 3: Centered Taylor Degree-≤4 Polynomial Lower Bound & Bisection -/

/-- Degree-≤4 polynomial with interval coefficients `c0 + c1 x + c2 x^2 + c3 x^3 + c4 x^4`. -/
structure Poly4 where
  c0 : Ival
  c1 : Ival
  c2 : Ival
  c3 : Ival
  c4 : Ival

def Poly4.mem (p : Poly4) (a0 a1 a2 a3 a4 : ℝ) : Prop :=
  p.c0.mem a0 ∧ p.c1.mem a1 ∧ p.c2.mem a2 ∧ p.c3.mem a3 ∧ p.c4.mem a4

/-- Centered Taylor lower bound of a degree-≤4 polynomial on `[lo / S, hi / S]`. -/
def Poly4.centeredLo (p : Poly4) (lo hi : ℤ) : ℤ :=
  let m : Ival := ⟨divFloor (lo + hi) 2, divCeil (lo + hi) 2⟩
  let h : ℤ := divCeil (hi - lo) 2
  let m2 := m.mul m
  let m3 := m2.mul m
  let m4 := m3.mul m
  let d4 := p.c4
  let d3 := p.c3.add ((Ival.ofInt 4).mul (m.mul p.c4))
  let d2 := (p.c2.add ((Ival.ofInt 3).mul (m.mul p.c3))).add ((Ival.ofInt 6).mul (m2.mul p.c4))
  let d1 := ((p.c1.add ((Ival.ofInt 2).mul (m.mul p.c2))).add
    ((Ival.ofInt 3).mul (m2.mul p.c3))).add ((Ival.ofInt 4).mul (m3.mul p.c4))
  let d0 := (((p.c0.add (m.mul p.c1)).add (m2.mul p.c2)).add (m3.mul p.c3)).add (m4.mul p.c4)
  let h2 := divCeil (h * h) S
  let h3 := divCeil (h2 * h) S
  let h4 := divCeil (h3 * h) S
  let t1 := -divCeil (d1.absHi * h) S
  let t2 := if d2.lo < 0 then divFloor (d2.lo * h2) S else 0
  let t3 := -divCeil (d3.absHi * h3) S
  let t4 := if d4.lo < 0 then divFloor (d4.lo * h4) S else 0
  d0.lo + t1 + t2 + t3 + t4

lemma Poly4.centeredLo_le {p : Poly4} {a0 a1 a2 a3 a4 : ℝ}
    (hp : p.mem a0 a1 a2 a3 a4) {lo hi : ℤ} {x : ℝ}
    (hx : (lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (hi : ℝ) / (S : ℝ)) :
    ((p.centeredLo lo hi : ℤ) : ℝ) / (S : ℝ) ≤
      a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4 := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hlohi : (lo : ℝ) ≤ (hi : ℝ) :=
    (div_le_div_iff_of_pos_right hS).mp (le_trans hx.1 hx.2)
  set mr : ℝ := ((lo : ℝ) + (hi : ℝ)) / (2 * (S : ℝ))
  set δ : ℝ := x - mr
  set mI : Ival := ⟨divFloor (lo + hi) 2, divCeil (lo + hi) 2⟩
  have hmI : mI.mem mr := by
    constructor
    · calc ((divFloor (lo + hi) 2 : ℤ) : ℝ) / (S : ℝ)
          ≤ (((lo + hi : ℤ) : ℝ) / (2 : ℤ)) / (S : ℝ) := by
            gcongr; exact divFloor_le_div (lo + hi) (by decide)
        _ = mr := by push_cast; ring
    · calc mr
          = (((lo + hi : ℤ) : ℝ) / (2 : ℤ)) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (lo + hi) 2 : ℤ) : ℝ) / (S : ℝ) := by
            gcongr; exact div_le_divCeil (lo + hi) (by decide)
  set h : ℤ := divCeil (hi - lo) 2
  have hδ : |δ| ≤ (h : ℝ) / (S : ℝ) := by
    have hcl := div_le_divCeil (hi - lo) (by decide : (0 : ℤ) < 2)
    have hhr : ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ)) ≤ (h : ℝ) / (S : ℝ) := by
      calc ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ))
          = (((hi - lo : ℤ) : ℝ) / (2 : ℤ)) / (S : ℝ) := by push_cast; ring
        _ ≤ (h : ℝ) / (S : ℝ) := by gcongr
    rw [abs_le]
    have hlo_eq : (lo : ℝ) / (S : ℝ) = mr - ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ)) := by
      simp only [mr]; ring
    have hhi_eq : (hi : ℝ) / (S : ℝ) = mr + ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ)) := by
      simp only [mr]; ring
    constructor
    · simp only [δ]; linarith [hx.1]
    · simp only [δ]; linarith [hx.2]
  have hh_nonneg : 0 ≤ (h : ℝ) / (S : ℝ) := le_trans (abs_nonneg δ) hδ
  set h2 := divCeil (h * h) S
  set h3 := divCeil (h2 * h) S
  set h4 := divCeil (h3 * h) S
  have hh2 : ((h : ℝ) / (S : ℝ)) ^ 2 ≤ (h2 : ℝ) / (S : ℝ) := by
    have hcl := div_le_divCeil (h * h) S_pos
    calc ((h : ℝ) / (S : ℝ)) ^ 2
        = (((h * h : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (h2 : ℝ) / (S : ℝ) := by gcongr
  have hh3 : ((h : ℝ) / (S : ℝ)) ^ 3 ≤ (h3 : ℝ) / (S : ℝ) := by
    have hcl := div_le_divCeil (h2 * h) S_pos
    calc ((h : ℝ) / (S : ℝ)) ^ 3
        = ((h : ℝ) / (S : ℝ)) ^ 2 * ((h : ℝ) / (S : ℝ)) := by ring
      _ ≤ ((h2 : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) := by gcongr
      _ = (((h2 * h : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (h3 : ℝ) / (S : ℝ) := by gcongr
  have hh4 : ((h : ℝ) / (S : ℝ)) ^ 4 ≤ (h4 : ℝ) / (S : ℝ) := by
    have hcl := div_le_divCeil (h3 * h) S_pos
    calc ((h : ℝ) / (S : ℝ)) ^ 4
        = ((h : ℝ) / (S : ℝ)) ^ 3 * ((h : ℝ) / (S : ℝ)) := by ring
      _ ≤ ((h3 : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) := by gcongr
      _ = (((h3 * h : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ (h4 : ℝ) / (S : ℝ) := by gcongr
  have hδ2 : δ ^ 2 ≤ (h2 : ℝ) / (S : ℝ) := by
    calc δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
      _ ≤ ((h : ℝ) / (S : ℝ)) ^ 2 := by gcongr
      _ ≤ (h2 : ℝ) / (S : ℝ) := hh2
  have hδ3 : |δ ^ 3| ≤ (h3 : ℝ) / (S : ℝ) := by
    calc |δ ^ 3| = |δ| ^ 3 := abs_pow δ 3
      _ ≤ ((h : ℝ) / (S : ℝ)) ^ 3 := by gcongr
      _ ≤ (h3 : ℝ) / (S : ℝ) := hh3
  have hδ4 : δ ^ 4 ≤ (h4 : ℝ) / (S : ℝ) := by
    calc δ ^ 4 = |δ| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ ≤ ((h : ℝ) / (S : ℝ)) ^ 4 := by gcongr
      _ ≤ (h4 : ℝ) / (S : ℝ) := hh4
  -- Shifted Taylor coefficients
  set b4 := a4
  set b3 := a3 + 4 * (mr * a4)
  set b2 := (a2 + 3 * (mr * a3)) + 6 * (mr * mr * a4)
  set b1 := ((a1 + 2 * (mr * a2)) + 3 * (mr * mr * a3)) + 4 * (mr * mr * mr * a4)
  set b0 := (((a0 + mr * a1) + mr * mr * a2) + mr * mr * mr * a3) + mr * mr * mr * mr * a4
  have hshift : a0 + a1 * x + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4 =
      b0 + b1 * δ + b2 * δ ^ 2 + b3 * δ ^ 3 + b4 * δ ^ 4 := by
    have hxmr : x = mr + δ := by simp only [δ]; ring
    rw [hxmr]
    simp only [b0, b1, b2, b3, b4]
    ring
  rw [hshift]
  have hm2 := Ival.mul_mem hmI hmI
  have hm3 := Ival.mul_mem hm2 hmI
  have hm4 := Ival.mul_mem hm3 hmI
  have hd4 : p.c4.mem b4 := hp.2.2.2.2
  have hd3 : (p.c3.add ((Ival.ofInt 4).mul (mI.mul p.c4))).mem b3 :=
    Ival.add_mem hp.2.2.2.1 (Ival.mul_mem (by simpa using Ival.ofInt_mem 4) (Ival.mul_mem hmI hp.2.2.2.2))
  have hd2 : ((p.c2.add ((Ival.ofInt 3).mul (mI.mul p.c3))).add
      ((Ival.ofInt 6).mul ((mI.mul mI).mul p.c4))).mem b2 :=
    Ival.add_mem (Ival.add_mem hp.2.2.1 (Ival.mul_mem (by simpa using Ival.ofInt_mem 3)
      (Ival.mul_mem hmI hp.2.2.2.1)))
      (Ival.mul_mem (by simpa using Ival.ofInt_mem 6) (Ival.mul_mem hm2 hp.2.2.2.2))
  have hd1 : (((p.c1.add ((Ival.ofInt 2).mul (mI.mul p.c2))).add
      ((Ival.ofInt 3).mul ((mI.mul mI).mul p.c3))).add
      ((Ival.ofInt 4).mul (((mI.mul mI).mul mI).mul p.c4))).mem b1 :=
    Ival.add_mem (Ival.add_mem (Ival.add_mem hp.2.1 (Ival.mul_mem (by simpa using Ival.ofInt_mem 2)
      (Ival.mul_mem hmI hp.2.2.1)))
      (Ival.mul_mem (by simpa using Ival.ofInt_mem 3) (Ival.mul_mem hm2 hp.2.2.2.1)))
      (Ival.mul_mem (by simpa using Ival.ofInt_mem 4) (Ival.mul_mem hm3 hp.2.2.2.2))
  have hd0 : ((((p.c0.add (mI.mul p.c1)).add ((mI.mul mI).mul p.c2)).add
      (((mI.mul mI).mul mI).mul p.c3)).add ((((mI.mul mI).mul mI).mul mI).mul p.c4)).mem b0 :=
    Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem hp.1 (Ival.mul_mem hmI hp.2.1))
      (Ival.mul_mem hm2 hp.2.2.1)) (Ival.mul_mem hm3 hp.2.2.2.1)) (Ival.mul_mem hm4 hp.2.2.2.2)
  -- Helper lemmas for odd and even terms
  have hodd : ∀ {I : Ival} {b d : ℝ} {hk : ℤ}, I.mem b → |d| ≤ (hk : ℝ) / (S : ℝ) →
      -((divCeil (I.absHi * hk) S : ℤ) : ℝ) / (S : ℝ) ≤ b * d := by
    intro I b d hk hI hd_le
    have hab := Ival.abs_le_absHi hI
    have hcl := div_le_divCeil (I.absHi * hk) S_pos
    have hbd : |b * d| ≤ ((divCeil (I.absHi * hk) S : ℤ) : ℝ) / (S : ℝ) := by
      rw [abs_mul]
      calc |b| * |d|
          ≤ ((I.absHi : ℝ) / (S : ℝ)) * ((hk : ℝ) / (S : ℝ)) :=
            mul_le_mul hab hd_le (abs_nonneg d) (le_trans (abs_nonneg b) hab)
        _ = (((I.absHi * hk : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (I.absHi * hk) S : ℤ) : ℝ) / (S : ℝ) := by gcongr
    have := (abs_le.mp hbd).1
    rw [neg_div]
    linarith
  have heven : ∀ {I : Ival} {b d : ℝ} {hk : ℤ}, I.mem b → 0 ≤ d → d ≤ (hk : ℝ) / (S : ℝ) →
      ((if I.lo < 0 then divFloor (I.lo * hk) S else 0 : ℤ) : ℝ) / (S : ℝ) ≤ b * d := by
    intro I b d hk hI hd0 hd_le
    split_ifs with hneg
    · have hfl := divFloor_le_div (I.lo * hk) S_pos
      have hlo_neg : (I.lo : ℝ) / (S : ℝ) ≤ 0 := by
        have : (I.lo : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hneg
        exact div_nonpos_of_nonpos_of_nonneg this (le_of_lt hS)
      calc ((divFloor (I.lo * hk) S : ℤ) : ℝ) / (S : ℝ)
          ≤ (((I.lo * hk : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
        _ = ((I.lo : ℝ) / (S : ℝ)) * ((hk : ℝ) / (S : ℝ)) := by push_cast; ring
        _ ≤ ((I.lo : ℝ) / (S : ℝ)) * d := mul_le_mul_of_nonpos_left hd_le hlo_neg
        _ ≤ b * d := mul_le_mul_of_nonneg_right hI.1 hd0
    · push Not at hneg
      have hb0 : 0 ≤ b := le_trans (div_nonneg (by exact_mod_cast hneg) (le_of_lt hS)) hI.1
      simp only [Int.cast_zero, zero_div]
      exact mul_nonneg hb0 hd0
  have ht0 := hd0.1
  have ht1 := hodd hd1 hδ
  have ht2 := heven hd2 (sq_nonneg δ) hδ2
  have ht3 := hodd hd3 hδ3
  have ht4 := heven hd4 (by positivity) hδ4
  have hsum_div : ((p.centeredLo lo hi : ℤ) : ℝ) / (S : ℝ) =
      ((((p.c0.add (mI.mul p.c1)).add ((mI.mul mI).mul p.c2)).add
        (((mI.mul mI).mul mI).mul p.c3)).add ((((mI.mul mI).mul mI).mul mI).mul p.c4)).lo / (S : ℝ) +
      (-((divCeil ((((p.c1.add ((Ival.ofInt 2).mul (mI.mul p.c2))).add
        ((Ival.ofInt 3).mul ((mI.mul mI).mul p.c3))).add
        ((Ival.ofInt 4).mul (((mI.mul mI).mul mI).mul p.c4))).absHi * h) S : ℤ) : ℝ) / (S : ℝ)) +
      ((if ((p.c2.add ((Ival.ofInt 3).mul (mI.mul p.c3))).add
          ((Ival.ofInt 6).mul ((mI.mul mI).mul p.c4))).lo < 0 then
          divFloor (((p.c2.add ((Ival.ofInt 3).mul (mI.mul p.c3))).add
            ((Ival.ofInt 6).mul ((mI.mul mI).mul p.c4))).lo * h2) S else 0 : ℤ) : ℝ) / (S : ℝ) +
      (-((divCeil ((p.c3.add ((Ival.ofInt 4).mul (mI.mul p.c4))).absHi * h3) S : ℤ) : ℝ) / (S : ℝ)) +
      ((if p.c4.lo < 0 then divFloor (p.c4.lo * h4) S else 0 : ℤ) : ℝ) / (S : ℝ) := by
    simp only [Poly4.centeredLo, mI, h, h2, h3, h4]
    push_cast; ring
  rw [hsum_div]
  linarith

/-- Generic adaptive bisection checker on `[lo / S, hi / S]`. -/
def bisectCheck : ℕ → (ℤ → ℤ → Bool) → ℤ → ℤ → Bool
  | 0, pred, lo, hi => pred lo hi
  | fuel + 1, pred, lo, hi =>
    if pred lo hi then true
    else
      let mid := (lo + hi) / 2
      bisectCheck fuel pred lo mid && bisectCheck fuel pred mid hi

lemma bisectCheck_sound {P : ℝ → Prop} {pred : ℤ → ℤ → Bool}
    (hpred : ∀ lo hi : ℤ, pred lo hi = true →
      ∀ x : ℝ, (lo : ℝ) / (S : ℝ) ≤ x → x ≤ (hi : ℝ) / (S : ℝ) → P x) :
    ∀ (fuel : ℕ) (lo hi : ℤ), bisectCheck fuel pred lo hi = true →
      ∀ x : ℝ, (lo : ℝ) / (S : ℝ) ≤ x → x ≤ (hi : ℝ) / (S : ℝ) → P x
  | 0, lo, hi, h, x, h1, h2 => hpred lo hi h x h1 h2
  | fuel + 1, lo, hi, h, x, h1, h2 => by
    simp only [bisectCheck] at h
    split_ifs at h with hp
    · exact hpred lo hi hp x h1 h2
    · simp only [Bool.and_eq_true] at h
      set mid := (lo + hi) / 2
      rcases le_or_gt x ((mid : ℝ) / (S : ℝ)) with hxm | hxm
      · exact bisectCheck_sound hpred fuel lo mid h.1 x h1 hxm
      · exact bisectCheck_sound hpred fuel mid hi h.2 x (le_of_lt hxm) h2

/-- Closed-form check that a quadratic `q0 + q1 s + q2 s^2 ≥ 0` for all `s ≥ s2`. -/
def checkQuadGe (q0 q1 q2 s2 : Ival) : Bool :=
  let r0 := q0.add (s2.mul (q1.add (s2.mul q2)))
  let r1 := q1.add ((Ival.ofInt 2).mul (q2.mul s2))
  let r2 := q2
  if decide (0 ≤ r2.lo) && decide (0 ≤ r0.lo) then
    if decide (0 ≤ r1.lo) then true
    else
      let disc := ((Ival.ofInt 4).mul (r0.mul r2)).sub (r1.mul r1)
      decide (0 ≤ disc.lo)
  else false

lemma checkQuadGe_sound {q0I q1I q2I s2I : Ival} {q0 q1 q2 s2 : ℝ}
    (hq0 : q0I.mem q0) (hq1 : q1I.mem q1) (hq2 : q2I.mem q2) (hs2 : s2I.mem s2)
    (hchk : checkQuadGe q0I q1I q2I s2I = true) :
    ∀ s : ℝ, s2 ≤ s → 0 ≤ q0 + q1 * s + q2 * s ^ 2 := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  set r0 := q0 + s2 * (q1 + s2 * q2)
  set r1 := q1 + 2 * (q2 * s2)
  set r2 := q2
  have hr0I : (q0I.add (s2I.mul (q1I.add (s2I.mul q2I)))).mem r0 :=
    Ival.add_mem hq0 (Ival.mul_mem hs2 (Ival.add_mem hq1 (Ival.mul_mem hs2 hq2)))
  have hr1I : (q1I.add ((Ival.ofInt 2).mul (q2I.mul s2I))).mem r1 :=
    Ival.add_mem hq1 (Ival.mul_mem (by simpa using Ival.ofInt_mem 2) (Ival.mul_mem hq2 hs2))
  simp only [checkQuadGe] at hchk
  split_ifs at hchk with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have hr2_nn : 0 ≤ r2 := le_trans (div_nonneg (by exact_mod_cast h1.1) (le_of_lt hS)) hq2.1
    have hr0_nn : 0 ≤ r0 := le_trans (div_nonneg (by exact_mod_cast h1.2) (le_of_lt hS)) hr0I.1
    have hr1_nn : 0 ≤ r1 := le_trans (div_nonneg (by exact_mod_cast h2) (le_of_lt hS)) hr1I.1
    intro s hs
    have hx : 0 ≤ s - s2 := by linarith
    have heq : q0 + q1 * s + q2 * s ^ 2 = r0 + r1 * (s - s2) + r2 * (s - s2) ^ 2 := by
      simp only [r0, r1, r2]; ring
    rw [heq]
    nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 hchk
    have hr2_nn : 0 ≤ r2 := le_trans (div_nonneg (by exact_mod_cast h1.1) (le_of_lt hS)) hq2.1
    have hr0_nn : 0 ≤ r0 := le_trans (div_nonneg (by exact_mod_cast h1.2) (le_of_lt hS)) hr0I.1
    have hdiscI : (((Ival.ofInt 4).mul ((q0I.add (s2I.mul (q1I.add (s2I.mul q2I)))).mul q2I)).sub
        ((q1I.add ((Ival.ofInt 2).mul (q2I.mul s2I))).mul
         (q1I.add ((Ival.ofInt 2).mul (q2I.mul s2I))))).mem (4 * (r0 * r2) - r1 * r1) :=
      Ival.sub_mem (Ival.mul_mem (by simpa using Ival.ofInt_mem 4) (Ival.mul_mem hr0I hq2))
        (Ival.mul_mem hr1I hr1I)
    have hdisc_nn : 0 ≤ 4 * (r0 * r2) - r1 * r1 :=
      le_trans (div_nonneg (by exact_mod_cast hchk) (le_of_lt hS)) hdiscI.1
    intro s hs
    have heq : q0 + q1 * s + q2 * s ^ 2 = r0 + r1 * (s - s2) + r2 * (s - s2) ^ 2 := by
      simp only [r0, r1, r2]; ring
    rw [heq]
    rcases eq_or_lt_of_le hr2_nn with hr2_zero | hr2_pos
    · rw [← hr2_zero] at hdisc_nn ⊢
      have hr1_zero : r1 = 0 := by nlinarith
      rw [hr1_zero]; linarith
    · have hsq : 0 ≤ (2 * r2 * (s - s2) + r1) ^ 2 := sq_nonneg _
      have h4 : 4 * r2 * (r0 + r1 * (s - s2) + r2 * (s - s2) ^ 2) =
          (2 * r2 * (s - s2) + r1) ^ 2 + (4 * (r0 * r2) - r1 * r1) := by ring
      nlinarith

/-! ## Section 4: Exact `(2, 1)` Cylindrical Basis, `Cert21`, and Master Soundness -/

/-- Exact normalized axial Laguerre polynomials `L_a^{(-1/2)}(2π s)` for `a ∈ {0, 1, 2}`. -/
noncomputable def lagZ : Fin 3 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, s => 1 - 4 * Real.pi * s
  | ⟨2, _⟩, s => 1 - 8 * Real.pi * s + (16 / 3 : ℝ) * Real.pi ^ 2 * s ^ 2

/-- Exact normalized transverse Laguerre polynomials `L_b^{((n-3)/2)}(2π t)` for `b ∈ {0, 1}`. -/
noncomputable def lagRho (n : ℕ) : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, t => 1 - 4 * Real.pi / ((n : ℝ) - 1) * t

/-- The 6 cylindrical `(2, 1)` basis polynomials `P_{a,b}(s, t)`. -/
noncomputable def basisPoly (n : ℕ) (a : Fin 3) (b : Fin 2) (s t : ℝ) : ℝ :=
  lagZ a s * lagRho n b t

/-- Fourier transform eigenvalue sign `(-1)^{a+b}` of `basisPoly n a b * exp(-π(s+t))`. -/
def basisSign (a : Fin 3) (b : Fin 2) : ℝ := (-1 : ℝ) ^ (a.val + b.val)

/-- Hessian kernel `K_H(s, t)` for axial-transverse stretch `X_v`. -/
noncomputable def KH (n : ℕ) (s t : ℝ) : ℝ :=
  4 * Real.pi * (Real.pi * (((n : ℝ) - 1) / (n : ℝ) * s - 1 / (n : ℝ) * t) ^ 2 -
    (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * s - 1 / (n : ℝ) ^ 2 * t)

/-- Criticality kernel `K_E(s, t)` for axial-transverse stretch `X_v`. -/
noncomputable def KE (n : ℕ) (s t : ℝ) : ℝ :=
  ((n : ℝ) - 1) / (n : ℝ) * s - 1 / (n : ℝ) * t

/-- Exact rational number represented as `num / den` (`den > 0`), for fast pure-`ℤ` kernel `decide`. -/
structure QPair where
  num : ℤ
  den : ℤ
  deriving DecidableEq, Repr

/-- Real value of a `QPair`. -/
noncomputable def QPair.toReal (q : QPair) : ℝ := (q.num : ℝ) / (q.den : ℝ)

@[inline] def QPair.le (a b : QPair) : Bool := decide (a.num * b.den ≤ b.num * a.den)
@[inline] def Ival.ofQP (q : QPair) : Ival := Ival.ofRat q.num q.den

lemma Ival.ofQP_mem {q : QPair} (hd : 0 < q.den) : (Ival.ofQP q).mem q.toReal :=
  Ival.ofRat_mem q.num hd

lemma QPair.le_sound {a b : QPair} (ha : 0 < a.den) (hb : 0 < b.den)
    (h : QPair.le a b = true) : a.toReal ≤ b.toReal := by
  simp only [QPair.le, decide_eq_true_eq] at h
  have har : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hbr : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  simp only [QPair.toReal]
  rw [div_le_div_iff₀ har hbr]
  exact_mod_cast h

/-- Exact rational `(2, 1)` cylindrical certificate on `L ∈ [La, Lb]`. -/
structure Cert21 where
  n : ℕ
  La : QPair
  Lb : QPair
  mu : QPair
  gamma : QPair
  c00 : QPair
  c01 : QPair
  c10 : QPair
  c11 : QPair
  c20 : QPair
  c21 : QPair
  deriving DecidableEq, Repr

/-- Coefficient lookup by `(a, b) : Fin 3 × Fin 2`. -/
def Cert21.coeff (c : Cert21) : Fin 3 → Fin 2 → QPair
  | ⟨0, _⟩, ⟨0, _⟩ => c.c00
  | ⟨0, _⟩, ⟨1, _⟩ => c.c01
  | ⟨1, _⟩, ⟨0, _⟩ => c.c10
  | ⟨1, _⟩, ⟨1, _⟩ => c.c11
  | ⟨2, _⟩, ⟨0, _⟩ => c.c20
  | ⟨2, _⟩, ⟨1, _⟩ => c.c21

/-- Primal auxiliary polynomial `P(s, t) = ∑_{a,b} c_{a,b} L_a(s) M_b(t)`. -/
noncomputable def Cert21.P (c : Cert21) (s t : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal * basisPoly c.n a b s t

/-- Dual auxiliary polynomial `P̂(s, t) = ∑_{a,b} (-1)^{a+b} c_{a,b} L_a(s) M_b(t)`. -/
noncomputable def Cert21.Phat (c : Cert21) (s t : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 2, basisSign a b * (c.coeff a b).toReal * basisPoly c.n a b s t

/-- Full primal polynomial `Q_p(s, t) = K_H(s, t) + μ K_E(s, t) + P(s, t) - γ`. -/
noncomputable def Cert21.Qp (c : Cert21) (s t : ℝ) : ℝ :=
  KH c.n s t + c.mu.toReal * KE c.n s t + c.P s t - c.gamma.toReal

/-- Full dual polynomial `Q_d(s, t) = -P̂(s, t)`. -/
noncomputable def Cert21.Qd (c : Cert21) (s t : ℝ) : ℝ :=
  -c.Phat s t

-- Explicit polynomial coefficients A, B(s), Cp(s), D(s), E(s) in ℝ
noncomputable def Cert21.A (c : Cert21) : ℝ :=
  4 * Real.pi ^ 2 / (c.n : ℝ) ^ 2

noncomputable def Cert21.B0 (c : Cert21) : ℝ :=
  -(4 * Real.pi / ((c.n : ℝ) - 1)) * (c.c01.toReal + c.c11.toReal + c.c21.toReal) -
    4 * Real.pi / (c.n : ℝ) ^ 2 - c.mu.toReal / (c.n : ℝ)

noncomputable def Cert21.B1 (c : Cert21) : ℝ :=
  -(4 * Real.pi / ((c.n : ℝ) - 1)) * (-4 * c.c11.toReal - 8 * c.c21.toReal) * Real.pi -
    8 * ((c.n : ℝ) - 1) / (c.n : ℝ) ^ 2 * Real.pi ^ 2

noncomputable def Cert21.B2 (c : Cert21) : ℝ :=
  -(4 * Real.pi / ((c.n : ℝ) - 1)) * ((16 / 3 : ℝ) * c.c21.toReal) * Real.pi ^ 2

noncomputable def Cert21.B (c : Cert21) (s : ℝ) : ℝ :=
  c.B0 + c.B1 * s + c.B2 * s ^ 2

noncomputable def Cert21.Cp0 (c : Cert21) : ℝ :=
  (c.c00.toReal + c.c01.toReal) + (c.c10.toReal + c.c11.toReal) + (c.c20.toReal + c.c21.toReal) -
    c.gamma.toReal

noncomputable def Cert21.Cp1 (c : Cert21) : ℝ :=
  (-4 * (c.c10.toReal + c.c11.toReal) - 8 * (c.c20.toReal + c.c21.toReal)) * Real.pi -
    4 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2 * Real.pi + c.mu.toReal * (((c.n : ℝ) - 1) / (c.n : ℝ))

noncomputable def Cert21.Cp (c : Cert21) (s : ℝ) : ℝ :=
  c.Cp0 + c.Cp1 * s

noncomputable def Cert21.D0 (c : Cert21) : ℝ :=
  (4 * Real.pi / ((c.n : ℝ) - 1)) * (-c.c01.toReal + c.c11.toReal - c.c21.toReal)

noncomputable def Cert21.D1 (c : Cert21) : ℝ :=
  (4 * Real.pi / ((c.n : ℝ) - 1)) * (-4 * c.c11.toReal + 8 * c.c21.toReal) * Real.pi

noncomputable def Cert21.D2 (c : Cert21) : ℝ :=
  (4 * Real.pi / ((c.n : ℝ) - 1)) * (-(16 / 3 : ℝ) * c.c21.toReal) * Real.pi ^ 2

noncomputable def Cert21.D (c : Cert21) (s : ℝ) : ℝ :=
  c.D0 + c.D1 * s + c.D2 * s ^ 2

noncomputable def Cert21.E0 (c : Cert21) : ℝ :=
  -(c.c00.toReal - c.c01.toReal) + (c.c10.toReal - c.c11.toReal) - (c.c20.toReal - c.c21.toReal)

noncomputable def Cert21.E1 (c : Cert21) : ℝ :=
  (-4 * (c.c10.toReal - c.c11.toReal) + 8 * (c.c20.toReal - c.c21.toReal)) * Real.pi

noncomputable def Cert21.E2 (c : Cert21) : ℝ :=
  -(16 / 3 : ℝ) * (c.c20.toReal - c.c21.toReal) * Real.pi ^ 2

noncomputable def Cert21.E (c : Cert21) (s : ℝ) : ℝ :=
  c.E0 + c.E1 * s + c.E2 * s ^ 2

lemma Cert21.Qp_eq (c : Cert21)
    (hc2R : c.c20.toReal + c.c21.toReal = -(3 : ℝ) / 4 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2)
    (s t : ℝ) :
    c.Qp s t = c.A * t ^ 2 + c.B s * t + c.Cp s := by
  simp only [Cert21.Qp, Cert21.P, Cert21.A, Cert21.B, Cert21.B0, Cert21.B1, Cert21.B2,
    Cert21.Cp, Cert21.Cp0, Cert21.Cp1, KH, KE, Fin.sum_univ_three, Fin.sum_univ_two,
    Cert21.coeff, basisPoly, lagZ, lagRho]
  have hcancel : (c.c20.toReal + c.c21.toReal) * (16 / 3 : ℝ) * Real.pi ^ 2 * s ^ 2 +
      4 * Real.pi ^ 2 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2 * s ^ 2 = 0 := by
    rw [hc2R]; ring
  linear_combination hcancel

lemma Cert21.Qd_eq (c : Cert21) (s t : ℝ) :
    c.Qd s t = c.D s * t + c.E s := by
  simp only [Cert21.Qd, Cert21.Phat, Cert21.D, Cert21.D0, Cert21.D1, Cert21.D2,
    Cert21.E, Cert21.E0, Cert21.E1, Cert21.E2, Fin.sum_univ_three, Fin.sum_univ_two,
    Cert21.coeff, basisPoly, basisSign, lagZ, lagRho]
  norm_num; ring

lemma Cert21.P_sub_Phat_zero (c : Cert21) :
    c.P 0 0 - c.Phat 0 0 = 2 * (c.c01.toReal + c.c10.toReal + c.c21.toReal) := by
  simp only [Cert21.P, Cert21.Phat, Fin.sum_univ_three, Fin.sum_univ_two,
    Cert21.coeff, basisPoly, basisSign, lagZ, lagRho]
  norm_num; ring

/-- Precomputed interval enclosures for the 12 polynomial coefficients of a `Cert21`. -/
structure CertCoeffsI where
  A : Ival
  B0 : Ival
  B1 : Ival
  B2 : Ival
  Cp0 : Ival
  Cp1 : Ival
  D0 : Ival
  D1 : Ival
  D2 : Ival
  E0 : Ival
  E1 : Ival
  E2 : Ival

def certCoeffsI (c : Cert21) : CertCoeffsI :=
  let pi := piIval
  let pi2 := pi.mul pi
  let mu := Ival.ofQP c.mu
  let gam := Ival.ofQP c.gamma
  let c00 := Ival.ofQP c.c00
  let c01 := Ival.ofQP c.c01
  let c10 := Ival.ofQP c.c10
  let c11 := Ival.ofQP c.c11
  let c20 := Ival.ofQP c.c20
  let c21 := Ival.ofQP c.c21
  let nI : ℤ := (c.n : ℤ)
  let nm1 : ℤ := nI - 1
  let ct := (Ival.ofRat (-4) nm1).mul pi
  let mct := (Ival.ofRat 4 nm1).mul pi
  let s0 := c00.add c01
  let s1 := c10.add c11
  let s2c := c20.add c21
  let e0c := (c00.sub c01).neg
  let e1c := c10.sub c11
  let e2c := (c20.sub c21).neg
  { A := (Ival.ofRat 4 (nI * nI)).mul pi2
    B0 := ((ct.mul ((c01.add c11).add c21)).sub ((Ival.ofRat 4 (nI * nI)).mul pi)).sub
      (mu.mul (Ival.ofRat 1 nI))
    B1 := ((ct.mul (((Ival.ofInt (-4)).mul c11).sub ((Ival.ofInt 8).mul c21))).mul pi).sub
      ((Ival.ofRat (8 * nm1) (nI * nI)).mul pi2)
    B2 := (ct.mul ((Ival.ofRat 16 3).mul c21)).mul pi2
    Cp0 := ((s0.add s1).add s2c).sub gam
    Cp1 := (((((Ival.ofInt (-4)).mul s1).sub ((Ival.ofInt 8).mul s2c)).mul pi).sub
      ((Ival.ofRat (4 * nm1 * nm1) (nI * nI)).mul pi)).add (mu.mul (Ival.ofRat nm1 nI))
    D0 := mct.mul ((c01.neg.add c11).sub c21)
    D1 := (mct.mul (((Ival.ofInt (-4)).mul c11).add ((Ival.ofInt 8).mul c21))).mul pi
    D2 := (mct.mul ((Ival.ofRat (-16) 3).mul c21)).mul pi2
    E0 := (e0c.add e1c).add e2c
    E1 := (((Ival.ofInt (-4)).mul e1c).add ((Ival.ofInt (-8)).mul e2c)).mul pi
    E2 := ((Ival.ofRat 16 3).mul e2c).mul pi2 }

def Cert21.densPos (c : Cert21) : Bool :=
  decide (0 < c.La.den) && decide (0 < c.Lb.den) && decide (0 < c.mu.den) &&
  decide (0 < c.gamma.den) && decide (0 < c.c00.den) && decide (0 < c.c01.den) &&
  decide (0 < c.c10.den) && decide (0 < c.c11.den) && decide (0 < c.c20.den) &&
  decide (0 < c.c21.den)

lemma certCoeffsI_mem (c : Cert21) (hn : 2 ≤ c.n) (hd : c.densPos = true) :
    let K := certCoeffsI c
    K.A.mem c.A ∧ K.B0.mem c.B0 ∧ K.B1.mem c.B1 ∧ K.B2.mem c.B2 ∧
    K.Cp0.mem c.Cp0 ∧ K.Cp1.mem c.Cp1 ∧
    K.D0.mem c.D0 ∧ K.D1.mem c.D1 ∧ K.D2.mem c.D2 ∧
    K.E0.mem c.E0 ∧ K.E1.mem c.E1 ∧ K.E2.mem c.E2 := by
  simp only [Cert21.densPos, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hdmu⟩, hdgam⟩, hdc00⟩, hdc01⟩, hdc10⟩, hdc11⟩, hdc20⟩, hdc21⟩ := hd
  have hn_pos : (0 : ℤ) < (c.n : ℤ) := by omega
  have hnm1_pos : (0 : ℤ) < (c.n : ℤ) - 1 := by omega
  have hnn_pos : (0 : ℤ) < (c.n : ℤ) * (c.n : ℤ) := by positivity
  have hpi : piIval.mem Real.pi := piIval_mem
  have hpi2 : (piIval.mul piIval).mem (Real.pi ^ 2) := by simpa [sq] using Ival.mul_mem hpi hpi
  have hmu := Ival.ofQP_mem hdmu
  have hgam := Ival.ofQP_mem hdgam
  have hc00 := Ival.ofQP_mem hdc00
  have hc01 := Ival.ofQP_mem hdc01
  have hc10 := Ival.ofQP_mem hdc10
  have hc11 := Ival.ofQP_mem hdc11
  have hc20 := Ival.ofQP_mem hdc20
  have hc21 := Ival.ofQP_mem hdc21
  have hm4 : (Ival.ofInt (-4)).mem (-4 : ℝ) := by simpa using Ival.ofInt_mem (-4)
  have h8 : (Ival.ofInt 8).mem (8 : ℝ) := by simpa using Ival.ofInt_mem 8
  have hm8 : (Ival.ofInt (-8)).mem (-8 : ℝ) := by simpa using Ival.ofInt_mem (-8)
  have h16_3 : (Ival.ofRat 16 3).mem ((16 : ℝ) / 3) := by
    simpa using Ival.ofRat_mem 16 (by decide : (0 : ℤ) < 3)
  have hm16_3 : (Ival.ofRat (-16) 3).mem ((-16 : ℝ) / 3) := by
    simpa using Ival.ofRat_mem (-16) (by decide : (0 : ℤ) < 3)
  have hct : ((Ival.ofRat (-4) ((c.n : ℤ) - 1)).mul piIval).mem (-(4 * Real.pi / ((c.n : ℝ) - 1))) := by
    convert Ival.mul_mem (Ival.ofRat_mem (-4) hnm1_pos) hpi using 1; push_cast; ring
  have hmct : ((Ival.ofRat 4 ((c.n : ℤ) - 1)).mul piIval).mem (4 * Real.pi / ((c.n : ℝ) - 1)) := by
    convert Ival.mul_mem (Ival.ofRat_mem 4 hnm1_pos) hpi using 1; push_cast; ring
  have hs0 := Ival.add_mem hc00 hc01
  have hs1 := Ival.add_mem hc10 hc11
  have hs2c := Ival.add_mem hc20 hc21
  have he0c := Ival.neg_mem (Ival.sub_mem hc00 hc01)
  have he1c := Ival.sub_mem hc10 hc11
  have he2c := Ival.neg_mem (Ival.sub_mem hc20 hc21)
  dsimp only [certCoeffsI]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert Ival.mul_mem (Ival.ofRat_mem 4 hnn_pos) hpi2 using 1; simp [Cert21.A]; ring
  · convert Ival.sub_mem (Ival.sub_mem (Ival.mul_mem hct (Ival.add_mem (Ival.add_mem hc01 hc11) hc21))
      (Ival.mul_mem (Ival.ofRat_mem 4 hnn_pos) hpi)) (Ival.mul_mem hmu (Ival.ofRat_mem 1 hn_pos)) using 1
    simp [Cert21.B0]; ring
  · convert Ival.sub_mem (Ival.mul_mem (Ival.mul_mem hct (Ival.sub_mem (Ival.mul_mem hm4 hc11)
      (Ival.mul_mem h8 hc21))) hpi) (Ival.mul_mem (Ival.ofRat_mem (8 * ((c.n : ℤ) - 1)) hnn_pos) hpi2) using 1
    simp [Cert21.B1]; ring
  · convert Ival.mul_mem (Ival.mul_mem hct (Ival.mul_mem h16_3 hc21)) hpi2 using 1
    simp [Cert21.B2]
  · convert Ival.sub_mem (Ival.add_mem (Ival.add_mem hs0 hs1) hs2c) hgam using 1
    simp [Cert21.Cp0]
  · convert Ival.add_mem (Ival.sub_mem (Ival.mul_mem (Ival.sub_mem (Ival.mul_mem hm4 hs1)
      (Ival.mul_mem h8 hs2c)) hpi) (Ival.mul_mem (Ival.ofRat_mem (4 * ((c.n : ℤ) - 1) * ((c.n : ℤ) - 1)) hnn_pos) hpi))
      (Ival.mul_mem hmu (Ival.ofRat_mem ((c.n : ℤ) - 1) hn_pos)) using 1
    simp [Cert21.Cp1]; ring
  · convert Ival.mul_mem hmct (Ival.sub_mem (Ival.add_mem (Ival.neg_mem hc01) hc11) hc21) using 1
    simp [Cert21.D0]
  · convert Ival.mul_mem (Ival.mul_mem hmct (Ival.add_mem (Ival.mul_mem hm4 hc11)
      (Ival.mul_mem h8 hc21))) hpi using 1
    simp [Cert21.D1]
  · convert Ival.mul_mem (Ival.mul_mem hmct (Ival.mul_mem hm16_3 hc21)) hpi2 using 1
    simp [Cert21.D2]; ring
  · convert Ival.add_mem (Ival.add_mem he0c he1c) he2c using 1; simp [Cert21.E0]; ring
  · convert Ival.mul_mem (Ival.add_mem (Ival.mul_mem hm4 he1c) (Ival.mul_mem hm8 he2c)) hpi using 1
    simp [Cert21.E1]; ring
  · convert Ival.mul_mem (Ival.mul_mem h16_3 he2c) hpi2 using 1
    simp [Cert21.E2]; ring

/-- Pure-`ℤ` precondition check for `Cert21`. -/
def Cert21.precond (c : Cert21) : Bool :=
  let nI : ℤ := (c.n : ℤ)
  c.densPos && decide (2 ≤ c.n) && decide (c.La.den ≤ c.La.num) &&
  QPair.le c.La c.Lb && decide (0 ≤ c.gamma.num) &&
  decide (4 * nI * nI * (c.c20.num * c.c21.den + c.c21.num * c.c20.den) =
    -3 * (nI - 1) * (nI - 1) * (c.c20.den * c.c21.den))

/-- Pure-`ℤ` computable kernel-checkable verifier for a `(2, 1)` certificate. -/
def checkCert21 (c : Cert21) : Bool :=
  if !c.precond then false
  else
    let K := certCoeffsI c
    let La2I := Ival.ofRat (c.La.num * c.La.num) (c.La.den * c.La.den)
    let Lb2I := Ival.ofRat (c.Lb.num * c.Lb.num) (c.Lb.den * c.Lb.den)
    let zeroI := Ival.ofInt 0
    -- 1. Dual m = 0
    let ok_dm0 := decide (0 ≤ K.D0.lo) && decide (0 ≤ ((K.D0.mul La2I).add K.E0).lo)
    -- 2. Dual m >= 2
    let s2I := Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)
    let ok_dm2 := checkQuadGe K.D0 K.D1 K.D2 s2I && checkQuadGe K.E0 K.E1 K.E2 s2I
    -- 3. Dual m = 1
    let Dp : Poly4 := ⟨K.D0, K.D1, K.D2, zeroI, zeroI⟩
    let Pm1 : Poly4 := ⟨K.D0, K.D1.add K.E0, (K.D2.sub K.D0).add K.E1, K.D1.neg.add K.E2, K.D2.neg⟩
    let u_lo := (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo
    let u_hi := (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi
    let ok_dm1 := bisectCheck 12 (fun lo hi =>
      decide (0 ≤ Dp.centeredLo lo hi) && decide (0 ≤ Pm1.centeredLo lo hi)) u_lo u_hi
    -- 4. Primal [10, inf)
    let S10 := Ival.ofInt 10
    let B10 := K.B0.add (S10.mul (K.B1.add (S10.mul K.B2)))
    let Bp10 := K.B1.add ((Ival.ofInt 20).mul K.B2)
    let Cp10 := K.Cp0.add (K.Cp1.mul S10)
    let ok_pinf := decide (0 ≤ K.B2.lo) && decide (0 ≤ B10.lo) && decide (0 ≤ Bp10.lo) &&
      decide (0 ≤ K.Cp1.lo) && decide (0 ≤ Cp10.lo)
    -- 5. Primal [0, La^2]
    let qb : Poly4 := ⟨
      ((K.A.mul La2I).mul La2I).add ((K.B0.mul La2I).add K.Cp0),
      ((((Ival.ofInt (-2)).mul K.A).mul La2I).add (K.B1.mul La2I)).sub K.B0 |>.add K.Cp1,
      (K.A.add (K.B2.mul La2I)).sub K.B1,
      K.B2.neg,
      zeroI⟩
    let sw : Poly4 := ⟨((Ival.ofInt 2).mul (K.A.mul La2I)).add K.B0,
      K.B1.sub ((Ival.ofInt 2).mul K.A), K.B2, zeroI, zeroI⟩
    let disc : Poly4 := ⟨
      ((Ival.ofInt 4).mul (K.A.mul K.Cp0)).sub (K.B0.mul K.B0),
      ((Ival.ofInt 4).mul (K.A.mul K.Cp1)).sub ((Ival.ofInt 2).mul (K.B0.mul K.B1)),
      ((K.B1.mul K.B1).add ((Ival.ofInt 2).mul (K.B0.mul K.B2))).neg,
      ((Ival.ofInt 2).mul (K.B1.mul K.B2)).neg,
      (K.B2.mul K.B2).neg⟩
    let ok_p1 := bisectCheck 12 (fun lo hi =>
      (decide (0 ≤ sw.centeredLo lo hi) && decide (0 ≤ qb.centeredLo lo hi)) ||
      decide (0 ≤ disc.centeredLo lo hi)) 0 La2I.hi
    -- 6. Primal [La^2, 10]
    let Bp : Poly4 := ⟨K.B0, K.B1, K.B2, zeroI, zeroI⟩
    let Cpp : Poly4 := ⟨K.Cp0, K.Cp1, zeroI, zeroI, zeroI⟩
    let ok_p2 := bisectCheck 12 (fun lo hi =>
      (decide (0 ≤ Bp.centeredLo lo hi) && decide (0 ≤ Cpp.centeredLo lo hi)) ||
      decide (0 ≤ disc.centeredLo lo hi)) La2I.lo (10 * S)
    -- 7. Objective on [La^2, Lb^2]
    let p0_diff := (Ival.ofInt 2).mul (((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c21))
    let th0n := (Ival.ofRat 10864348 10000000).pow c.n
    let gam_term := (Ival.ofQP c.gamma).mul (th0n.sub (Ival.ofInt 1))
    let ok_obj := bisectCheck 10 (fun lo hi =>
      let sI : Ival := ⟨lo, hi⟩
      let cpI := K.Cp0.add (K.Cp1.mul sI)
      let pis := piIval.mul sI
      let expI := expNegIval pis.lo pis.hi
      let objI := (p0_diff.add ((Ival.ofInt 2).mul (cpI.mul expI))).add gam_term
      decide (0 ≤ pis.lo) && decide (pis.hi ≤ 16 * S) && decide (0 < objI.lo)) La2I.lo Lb2I.hi
    ok_dm0 && ok_dm2 && ok_dm1 && ok_pinf && ok_p1 && ok_p2 && ok_obj

/-! ### Soundness of `checkCert21` -/

lemma div_nonneg_of_int {z : ℤ} (h : 0 ≤ z) : (0 : ℝ) ≤ (z : ℝ) / (S : ℝ) :=
  div_nonneg (by exact_mod_cast h) (le_of_lt S_pos_real)

set_option maxHeartbeats 800000 in
lemma checkCert21_sound_all (c : Cert21) (hchk : checkCert21 c = true) :
    2 ≤ c.n ∧ (1 : ℝ) ≤ c.La.toReal ∧ c.La.toReal ≤ c.Lb.toReal ∧ (0 : ℝ) ≤ c.gamma.toReal ∧
    c.c20.toReal + c.c21.toReal = -(3 : ℝ) / 4 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2 ∧
    (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, max 0 (c.La.toReal ^ 2 - s) ≤ t → 0 ≤ c.Qp s t) ∧
    (∀ L : ℝ, c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      ∀ m : ℕ, ∀ t : ℝ, max 0 (L ^ 2 - (m : ℝ) ^ 2 / L ^ 2) ≤ t →
        0 ≤ c.Qd ((m : ℝ) ^ 2 / L ^ 2) t) ∧
    (∀ L : ℝ, c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      0 < (c.P 0 0 - c.Phat 0 0) + 2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) +
        c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  unfold checkCert21 at hchk
  have hpre : c.precond = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hpre_un := hpre
  simp only [Cert21.precond, Bool.and_eq_true, decide_eq_true_eq] at hpre_un
  obtain ⟨⟨⟨⟨⟨hdens, hn2⟩, hLa1I⟩, hLaLbB⟩, hgam0I⟩, hc2I⟩ := hpre_un
  have hdens_un := hdens
  simp only [Cert21.densPos, Bool.and_eq_true, decide_eq_true_eq] at hdens_un
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdLa, hdLb⟩, hdmu⟩, hdgam⟩, hdc00⟩, hdc01⟩, hdc10⟩, hdc11⟩, hdc20⟩, hdc21⟩ := hdens_un
  have hLa1 : (1 : ℝ) ≤ c.La.toReal := by
    simp only [QPair.toReal]
    rw [le_div_iff₀ (by exact_mod_cast hdLa : (0 : ℝ) < (c.La.den : ℝ))]
    simpa using (show (c.La.den : ℝ) ≤ (c.La.num : ℝ) by exact_mod_cast hLa1I)
  have hLaLb : c.La.toReal ≤ c.Lb.toReal := QPair.le_sound hdLa hdLb hLaLbB
  have hgam0 : (0 : ℝ) ≤ c.gamma.toReal :=
    div_nonneg (by exact_mod_cast hgam0I) (le_of_lt (by exact_mod_cast hdgam))
  have hc2R : c.c20.toReal + c.c21.toReal = -(3 : ℝ) / 4 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2 := by
    have hR : (4 : ℝ) * (c.n : ℝ) * (c.n : ℝ) *
        ((c.c20.num : ℝ) * (c.c21.den : ℝ) + (c.c21.num : ℝ) * (c.c20.den : ℝ)) =
        -3 * ((c.n : ℝ) - 1) * ((c.n : ℝ) - 1) * ((c.c20.den : ℝ) * (c.c21.den : ℝ)) := by
      exact_mod_cast hc2I
    have hn0 : (c.n : ℝ) ≠ 0 := by positivity
    have hd20 : (c.c20.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdc20)
    have hd21 : (c.c21.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdc21)
    simp only [QPair.toReal]
    field_simp
    linarith
  have hLa_num_pos : (0 : ℤ) < c.La.num := lt_of_lt_of_le hdLa hLa1I
  have hLb_num_pos : (0 : ℤ) < c.Lb.num := by
    have : (0 : ℝ) < c.Lb.toReal := lt_of_lt_of_le (by linarith) hLaLb
    simp only [QPair.toReal] at this
    have hpos : (0 : ℝ) < (c.Lb.num : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hdLb)).mp this
    exact_mod_cast hpos
  set K := certCoeffsI c
  obtain ⟨hA, hB0, hB1, hB2, hCp0, hCp1, hD0, hD1, hD2, hE0, hE1, hE2⟩ := certCoeffsI_mem c hn2 hdens
  set La2I := Ival.ofRat (c.La.num * c.La.num) (c.La.den * c.La.den)
  set Lb2I := Ival.ofRat (c.Lb.num * c.Lb.num) (c.Lb.den * c.Lb.den)
  have hLa2 : La2I.mem (c.La.toReal ^ 2) := by
    convert Ival.ofRat_mem (c.La.num * c.La.num) (mul_pos hdLa hdLa) using 1
    simp [QPair.toReal]; ring
  have hLb2 : Lb2I.mem (c.Lb.toReal ^ 2) := by
    convert Ival.ofRat_mem (c.Lb.num * c.Lb.num) (mul_pos hdLb hdLb) using 1
    simp [QPair.toReal]; ring
  have hzero : (Ival.ofInt 0).mem (0 : ℝ) := by simpa using Ival.ofInt_mem 0
  have h2I : (Ival.ofInt 2).mem (2 : ℝ) := by simpa using Ival.ofInt_mem 2
  have hm2I : (Ival.ofInt (-2)).mem (-2 : ℝ) := by simpa using Ival.ofInt_mem (-2)
  have h4I : (Ival.ofInt 4).mem (4 : ℝ) := by simpa using Ival.ofInt_mem 4
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hok_dm0, hok_dm2⟩, hok_dm1⟩, hok_pinf⟩, hok_p1⟩, hok_p2⟩, hok_obj⟩ := hchk
  refine ⟨hn2, hLa1, hLaLb, hgam0, hc2R, ?_, ?_, ?_⟩
  · -- PRIMAL POSITIVITY
    have hA_pos : 0 < c.A := by
      simp only [Cert21.A]
      have : (0 : ℝ) < (c.n : ℝ) := by exact_mod_cast (by omega : 0 < c.n)
      positivity
    have hqbP : Poly4.mem ⟨
        ((K.A.mul La2I).mul La2I).add ((K.B0.mul La2I).add K.Cp0),
        ((((Ival.ofInt (-2)).mul K.A).mul La2I).add (K.B1.mul La2I)).sub K.B0 |>.add K.Cp1,
        (K.A.add (K.B2.mul La2I)).sub K.B1, K.B2.neg, Ival.ofInt 0⟩
        (c.A * c.La.toReal ^ 2 * c.La.toReal ^ 2 + (c.B0 * c.La.toReal ^ 2 + c.Cp0))
        ((-2 * c.A * c.La.toReal ^ 2 + c.B1 * c.La.toReal ^ 2) - c.B0 + c.Cp1)
        ((c.A + c.B2 * c.La.toReal ^ 2) - c.B1) (-c.B2) 0 :=
      ⟨Ival.add_mem (Ival.mul_mem (Ival.mul_mem hA hLa2) hLa2) (Ival.add_mem (Ival.mul_mem hB0 hLa2) hCp0),
       Ival.add_mem (Ival.sub_mem (Ival.add_mem (Ival.mul_mem (Ival.mul_mem hm2I hA) hLa2)
         (Ival.mul_mem hB1 hLa2)) hB0) hCp1,
       Ival.sub_mem (Ival.add_mem hA (Ival.mul_mem hB2 hLa2)) hB1, Ival.neg_mem hB2, hzero⟩
    have hswP : Poly4.mem ⟨((Ival.ofInt 2).mul (K.A.mul La2I)).add K.B0,
        K.B1.sub ((Ival.ofInt 2).mul K.A), K.B2, Ival.ofInt 0, Ival.ofInt 0⟩
        (2 * (c.A * c.La.toReal ^ 2) + c.B0) (c.B1 - 2 * c.A) c.B2 0 0 :=
      ⟨Ival.add_mem (Ival.mul_mem h2I (Ival.mul_mem hA hLa2)) hB0,
       Ival.sub_mem hB1 (Ival.mul_mem h2I hA), hB2, hzero, hzero⟩
    have hdiscP : Poly4.mem ⟨
        ((Ival.ofInt 4).mul (K.A.mul K.Cp0)).sub (K.B0.mul K.B0),
        ((Ival.ofInt 4).mul (K.A.mul K.Cp1)).sub ((Ival.ofInt 2).mul (K.B0.mul K.B1)),
        ((K.B1.mul K.B1).add ((Ival.ofInt 2).mul (K.B0.mul K.B2))).neg,
        ((Ival.ofInt 2).mul (K.B1.mul K.B2)).neg, (K.B2.mul K.B2).neg⟩
        (4 * (c.A * c.Cp0) - c.B0 * c.B0) (4 * (c.A * c.Cp1) - 2 * (c.B0 * c.B1))
        (-(c.B1 * c.B1 + 2 * (c.B0 * c.B2))) (-(2 * (c.B1 * c.B2))) (-(c.B2 * c.B2)) :=
      ⟨Ival.sub_mem (Ival.mul_mem h4I (Ival.mul_mem hA hCp0)) (Ival.mul_mem hB0 hB0),
       Ival.sub_mem (Ival.mul_mem h4I (Ival.mul_mem hA hCp1)) (Ival.mul_mem h2I (Ival.mul_mem hB0 hB1)),
       Ival.neg_mem (Ival.add_mem (Ival.mul_mem hB1 hB1) (Ival.mul_mem h2I (Ival.mul_mem hB0 hB2))),
       Ival.neg_mem (Ival.mul_mem h2I (Ival.mul_mem hB1 hB2)),
       Ival.neg_mem (Ival.mul_mem hB2 hB2)⟩
    have hdisc_eq : ∀ s : ℝ,
        (4 * (c.A * c.Cp0) - c.B0 * c.B0) + (4 * (c.A * c.Cp1) - 2 * (c.B0 * c.B1)) * s +
        (-(c.B1 * c.B1 + 2 * (c.B0 * c.B2))) * s ^ 2 + (-(2 * (c.B1 * c.B2))) * s ^ 3 +
        (-(c.B2 * c.B2)) * s ^ 4 = 4 * c.A * c.Cp s - (c.B s) ^ 2 := by
      intro s; simp only [Cert21.B, Cert21.Cp]; ring
    intro s hs t ht
    rw [c.Qp_eq hc2R s t]
    by_cases hs1 : s ≤ c.La.toReal ^ 2
    · have ht_ge : c.La.toReal ^ 2 - s ≤ t := le_trans (le_max_right _ _) ht
      have hbis := bisectCheck_sound (P := fun x =>
          (0 ≤ 2 * c.A * (c.La.toReal ^ 2 - x) + c.B x ∧
           0 ≤ c.A * (c.La.toReal ^ 2 - x) ^ 2 + c.B x * (c.La.toReal ^ 2 - x) + c.Cp x) ∨
          0 ≤ 4 * c.A * c.Cp x - (c.B x) ^ 2) (by
        intro lo hi hpr x hx1 hx2
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpr
        rcases hpr with ⟨hsw_ge, hqb_ge⟩ | hdisc_ge
        · left
          refine ⟨?_, ?_⟩
          · have hle := Poly4.centeredLo_le hswP ⟨hx1, hx2⟩
            have heq : 2 * c.A * (c.La.toReal ^ 2 - x) + c.B x =
                (2 * (c.A * c.La.toReal ^ 2) + c.B0) + (c.B1 - 2 * c.A) * x + c.B2 * x ^ 2 +
                0 * x ^ 3 + 0 * x ^ 4 := by simp only [Cert21.B]; ring
            rw [heq]; exact le_trans (div_nonneg_of_int hsw_ge) hle
          · have hle := Poly4.centeredLo_le hqbP ⟨hx1, hx2⟩
            have heq : c.A * (c.La.toReal ^ 2 - x) ^ 2 + c.B x * (c.La.toReal ^ 2 - x) + c.Cp x =
                (c.A * c.La.toReal ^ 2 * c.La.toReal ^ 2 + (c.B0 * c.La.toReal ^ 2 + c.Cp0)) +
                ((-2 * c.A * c.La.toReal ^ 2 + c.B1 * c.La.toReal ^ 2) - c.B0 + c.Cp1) * x +
                ((c.A + c.B2 * c.La.toReal ^ 2) - c.B1) * x ^ 2 + (-c.B2) * x ^ 3 + 0 * x ^ 4 := by
              simp only [Cert21.B, Cert21.Cp]; ring
            rw [heq]; exact le_trans (div_nonneg_of_int hqb_ge) hle
        · right
          have hle := Poly4.centeredLo_le hdiscP ⟨hx1, hx2⟩
          rw [hdisc_eq] at hle
          exact le_trans (div_nonneg_of_int hdisc_ge) hle) 12 0 La2I.hi hok_p1 s (by simpa using hs) (le_trans hs1 hLa2.2)
      rcases hbis with ⟨hsw_nn, hqb_nn⟩ | hdisc_nn
      · set t0 := c.La.toReal ^ 2 - s
        have heq : c.A * t ^ 2 + c.B s * t + c.Cp s =
            c.A * (t - t0) ^ 2 + (2 * c.A * t0 + c.B s) * (t - t0) +
            (c.A * t0 ^ 2 + c.B s * t0 + c.Cp s) := by ring
        rw [heq]
        have hdt : 0 ≤ t - t0 := by linarith
        nlinarith [sq_nonneg (t - t0)]
      · have h4 : 4 * c.A * (c.A * t ^ 2 + c.B s * t + c.Cp s) =
            (2 * c.A * t + c.B s) ^ 2 + (4 * c.A * c.Cp s - (c.B s) ^ 2) := by ring
        nlinarith [sq_nonneg (2 * c.A * t + c.B s)]
    · push Not at hs1
      have ht_ge : 0 ≤ t := le_trans (le_max_left _ _) ht
      by_cases hs2 : s ≤ 10
      · have hBP : Poly4.mem ⟨K.B0, K.B1, K.B2, Ival.ofInt 0, Ival.ofInt 0⟩ c.B0 c.B1 c.B2 0 0 :=
          ⟨hB0, hB1, hB2, hzero, hzero⟩
        have hCpP : Poly4.mem ⟨K.Cp0, K.Cp1, Ival.ofInt 0, Ival.ofInt 0, Ival.ofInt 0⟩ c.Cp0 c.Cp1 0 0 0 :=
          ⟨hCp0, hCp1, hzero, hzero, hzero⟩
        have hbis := bisectCheck_sound (P := fun x =>
            (0 ≤ c.B x ∧ 0 ≤ c.Cp x) ∨ 0 ≤ 4 * c.A * c.Cp x - (c.B x) ^ 2) (by
          intro lo hi hpr x hx1 hx2
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpr
          rcases hpr with ⟨hB_ge, hCp_ge⟩ | hdisc_ge
          · left
            refine ⟨?_, ?_⟩
            · have hle := Poly4.centeredLo_le hBP ⟨hx1, hx2⟩
              have heq : c.B x = c.B0 + c.B1 * x + c.B2 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
                simp only [Cert21.B]; ring
              rw [heq]; exact le_trans (div_nonneg_of_int hB_ge) hle
            · have hle := Poly4.centeredLo_le hCpP ⟨hx1, hx2⟩
              have heq : c.Cp x = c.Cp0 + c.Cp1 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
                simp only [Cert21.Cp]; ring
              rw [heq]; exact le_trans (div_nonneg_of_int hCp_ge) hle
          · right
            have hle := Poly4.centeredLo_le hdiscP ⟨hx1, hx2⟩
            rw [hdisc_eq] at hle
            exact le_trans (div_nonneg_of_int hdisc_ge) hle) 12 La2I.lo (10 * S) hok_p2 s
          (le_trans hLa2.1 (le_of_lt hs1)) (by
            have : ((10 * S : ℤ) : ℝ) / (S : ℝ) = 10 := by push_cast; field_simp
            linarith)
        rcases hbis with ⟨hB_nn, hCp_nn⟩ | hdisc_nn
        · nlinarith [sq_nonneg t]
        · have h4 : 4 * c.A * (c.A * t ^ 2 + c.B s * t + c.Cp s) =
              (2 * c.A * t + c.B s) ^ 2 + (4 * c.A * c.Cp s - (c.B s) ^ 2) := by ring
          nlinarith [sq_nonneg (2 * c.A * t + c.B s)]
      · push Not at hs2
        simp only [decide_eq_true_eq] at hok_pinf
        obtain ⟨⟨⟨⟨hB2_lo, hB10_lo⟩, hBp10_lo⟩, hCp1_lo⟩, hCp10_lo⟩ := hok_pinf
        have h10I : (Ival.ofInt 10).mem (10 : ℝ) := by simpa using Ival.ofInt_mem 10
        have h20I : (Ival.ofInt 20).mem (20 : ℝ) := by simpa using Ival.ofInt_mem 20
        have hB10I := Ival.add_mem hB0 (Ival.mul_mem h10I (Ival.add_mem hB1 (Ival.mul_mem h10I hB2)))
        have hBp10I := Ival.add_mem hB1 (Ival.mul_mem h20I hB2)
        have hCp10I := Ival.add_mem hCp0 (Ival.mul_mem hCp1 h10I)
        have hB2_nn : 0 ≤ c.B2 := le_trans (div_nonneg_of_int hB2_lo) hB2.1
        have hB10_nn : 0 ≤ c.B0 + 10 * (c.B1 + 10 * c.B2) := le_trans (div_nonneg_of_int hB10_lo) hB10I.1
        have hBp10_nn : 0 ≤ c.B1 + 20 * c.B2 := le_trans (div_nonneg_of_int hBp10_lo) hBp10I.1
        have hCp1_nn : 0 ≤ c.Cp1 := le_trans (div_nonneg_of_int hCp1_lo) hCp1.1
        have hCp10_nn : 0 ≤ c.Cp0 + c.Cp1 * 10 := le_trans (div_nonneg_of_int hCp10_lo) hCp10I.1
        have hB_nn : 0 ≤ c.B s := by
          have heq : c.B s = (c.B0 + 10 * (c.B1 + 10 * c.B2)) +
              (c.B1 + 20 * c.B2) * (s - 10) + c.B2 * (s - 10) ^ 2 := by simp only [Cert21.B]; ring
          rw [heq]; nlinarith [sq_nonneg (s - 10)]
        have hCp_nn : 0 ≤ c.Cp s := by
          have heq : c.Cp s = (c.Cp0 + c.Cp1 * 10) + c.Cp1 * (s - 10) := by simp only [Cert21.Cp]; ring
          rw [heq]; nlinarith
        nlinarith [sq_nonneg t]
  · -- DUAL POSITIVITY
    intro L hLaL hLLb m t ht
    rw [c.Qd_eq]
    have hL1 : (1 : ℝ) ≤ L := le_trans hLa1 hLaL
    have hL_pos : 0 < L := by linarith
    have hL2_ge : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
    have hL2_le : L ^ 2 ≤ c.Lb.toReal ^ 2 := by nlinarith
    have hLb_pos : 0 < c.Lb.toReal := by linarith
    match m with
    | 0 =>
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at ht ⊢
      have ht_ge : c.La.toReal ^ 2 ≤ t := le_trans hL2_ge (le_trans (le_max_right _ _) ht)
      simp only [decide_eq_true_eq] at hok_dm0
      have hD0_nn : 0 ≤ c.D0 := le_trans (div_nonneg_of_int hok_dm0.1) hD0.1
      have hDE0I := Ival.add_mem (Ival.mul_mem hD0 hLa2) hE0
      have hDE0_nn : 0 ≤ c.D0 * c.La.toReal ^ 2 + c.E0 := le_trans (div_nonneg_of_int hok_dm0.2) hDE0I.1
      simp only [Cert21.D, Cert21.E]; ring_nf
      nlinarith
    | 1 =>
      simp only [Nat.cast_one, one_pow] at ht ⊢
      set u : ℝ := 1 / L ^ 2
      have hu_pos : 0 < u := by positivity
      have hu_lo_mem : (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).mem (1 / c.Lb.toReal ^ 2) := by
        convert Ival.ofRat_mem (c.Lb.den * c.Lb.den) (mul_pos hLb_num_pos hLb_num_pos) using 1
        have h1 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
        have h2 : (c.Lb.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLb_num_pos)
        simp only [QPair.toReal]; push_cast; field_simp
      have hu_hi_mem : (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).mem (1 / c.La.toReal ^ 2) := by
        convert Ival.ofRat_mem (c.La.den * c.La.den) (mul_pos hLa_num_pos hLa_num_pos) using 1
        have h1 : (c.La.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLa)
        have h2 : (c.La.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLa_num_pos)
        simp only [QPair.toReal]; push_cast; field_simp
      have hu_lo : ((Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo : ℝ) / (S : ℝ) ≤ u :=
        le_trans hu_lo_mem.1 (one_div_le_one_div_of_le (by positivity) hL2_le)
      have hu_hi : u ≤ ((Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi : ℝ) / (S : ℝ) :=
        le_trans (one_div_le_one_div_of_le (by positivity) hL2_ge) hu_hi_mem.2
      have hDP : Poly4.mem ⟨K.D0, K.D1, K.D2, Ival.ofInt 0, Ival.ofInt 0⟩ c.D0 c.D1 c.D2 0 0 :=
        ⟨hD0, hD1, hD2, hzero, hzero⟩
      have hPm1P : Poly4.mem ⟨K.D0, K.D1.add K.E0, (K.D2.sub K.D0).add K.E1,
          K.D1.neg.add K.E2, K.D2.neg⟩
          c.D0 (c.D1 + c.E0) (c.D2 - c.D0 + c.E1) (-c.D1 + c.E2) (-c.D2) :=
        ⟨hD0, Ival.add_mem hD1 hE0, Ival.add_mem (Ival.sub_mem hD2 hD0) hE1,
         Ival.add_mem (Ival.neg_mem hD1) hE2, Ival.neg_mem hD2⟩
      have hbis := bisectCheck_sound (P := fun x =>
          0 ≤ c.D x ∧ 0 ≤ c.D x * (1 - x ^ 2) + x * c.E x) (by
        intro lo hi hpr x hx1 hx2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
        refine ⟨?_, ?_⟩
        · have hle := Poly4.centeredLo_le hDP ⟨hx1, hx2⟩
          have heq : c.D x = c.D0 + c.D1 * x + c.D2 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
            simp only [Cert21.D]; ring
          rw [heq]; exact le_trans (div_nonneg_of_int hpr.1) hle
        · have hle := Poly4.centeredLo_le hPm1P ⟨hx1, hx2⟩
          have heq : c.D x * (1 - x ^ 2) + x * c.E x =
              c.D0 + (c.D1 + c.E0) * x + (c.D2 - c.D0 + c.E1) * x ^ 2 +
              (-c.D1 + c.E2) * x ^ 3 + (-c.D2) * x ^ 4 := by
            simp only [Cert21.D, Cert21.E]; ring
          rw [heq]; exact le_trans (div_nonneg_of_int hpr.2) hle) 12
        (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo
        (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi hok_dm1 u hu_lo hu_hi
      have ht_ge : L ^ 2 - u ≤ t := le_trans (le_max_right _ _) ht
      have hLu : L ^ 2 = 1 / u := by simp only [u, one_div_one_div]
      have h1 : c.D u * (L ^ 2 - u) + c.E u ≤ c.D u * t + c.E u := by nlinarith [hbis.1]
      have h2 : c.D u * (L ^ 2 - u) + c.E u = (c.D u * (1 - u ^ 2) + u * c.E u) / u := by
        rw [hLu]; field_simp
      have h3 : 0 ≤ (c.D u * (1 - u ^ 2) + u * c.E u) / u := div_nonneg hbis.2 (le_of_lt hu_pos)
      linarith
    | k + 2 =>
      have ht_ge : 0 ≤ t := le_trans (le_max_left _ _) ht
      have hs2I : (Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).mem (4 / c.Lb.toReal ^ 2) := by
        convert Ival.ofRat_mem (4 * c.Lb.den * c.Lb.den) (mul_pos hLb_num_pos hLb_num_pos) using 1
        have h1 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
        have h2 : (c.Lb.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLb_num_pos)
        simp only [QPair.toReal]; push_cast; field_simp
      have hD_ge := checkQuadGe_sound hD0 hD1 hD2 hs2I hok_dm2.1
      have hE_ge := checkQuadGe_sound hE0 hE1 hE2 hs2I hok_dm2.2
      have hs_ge : 4 / c.Lb.toReal ^ 2 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2 := by
        have hk2 : (4 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
          nlinarith
        calc 4 / c.Lb.toReal ^ 2
            ≤ 4 / L ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2_le
          _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2 := div_le_div_of_nonneg_right hk2 (by positivity)
      have hDs : 0 ≤ c.D (((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2) := hD_ge _ hs_ge
      have hEs : 0 ≤ c.E (((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2) := hE_ge _ hs_ge
      nlinarith
  · -- STRICT POSITIVE OBJECTIVE
    intro L hLaL hLLb
    have hL1 : (1 : ℝ) ≤ L := le_trans hLa1 hLaL
    have hL2_ge : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
    have hL2_le : L ^ 2 ≤ c.Lb.toReal ^ 2 := by nlinarith
    rw [c.P_sub_Phat_zero, c.Qp_eq hc2R (L ^ 2) 0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_add]
    have hp0I : ((Ival.ofInt 2).mul (((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c21))).mem
        (2 * (c.c01.toReal + c.c10.toReal + c.c21.toReal)) :=
      Ival.mul_mem h2I (Ival.add_mem (Ival.add_mem (Ival.ofQP_mem hdc01) (Ival.ofQP_mem hdc10)) (Ival.ofQP_mem hdc21))
    have hth0_mem : (Ival.ofRat 10864348 10000000).mem (theta0Q : ℝ) := by
      convert Ival.ofRat_mem 10864348 (by decide : (0 : ℤ) < 10000000) using 1
      norm_num [theta0Q]
    have hth0n : ((Ival.ofRat 10864348 10000000).pow c.n).mem ((theta0Q : ℝ) ^ c.n) :=
      Ival.pow_mem hth0_mem c.n
    have h1I : (Ival.ofInt 1).mem (1 : ℝ) := by simpa using Ival.ofInt_mem 1
    have hgamT : ((Ival.ofQP c.gamma).mul (((Ival.ofRat 10864348 10000000).pow c.n).sub (Ival.ofInt 1))).mem
        (c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1)) :=
      Ival.mul_mem (Ival.ofQP_mem hdgam) (Ival.sub_mem hth0n h1I)
    have hbis := bisectCheck_sound (P := fun x =>
        0 < 2 * (c.c01.toReal + c.c10.toReal + c.c21.toReal) +
          2 * c.Cp x * Real.exp (-Real.pi * x) + c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1)) (by
      intro lo hi hpr x hx1 hx2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
      obtain ⟨⟨hpis_lo, hpis_hi⟩, hobj_pos⟩ := hpr
      have hsI : (Ival.mk lo hi).mem x := ⟨hx1, hx2⟩
      have hcpI : (K.Cp0.add (K.Cp1.mul ⟨lo, hi⟩)).mem (c.Cp x) := Ival.add_mem hCp0 (Ival.mul_mem hCp1 hsI)
      have hpis := Ival.mul_mem piIval_mem hsI
      have hexpI := expNegIval_mem hpis hpis_lo hpis_hi
      have hobjI := Ival.add_mem (Ival.add_mem hp0I (Ival.mul_mem h2I (Ival.mul_mem hcpI hexpI))) hgamT
      have hpos : (0 : ℝ) < ((_ : ℤ) : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hobj_pos) hS
      have h1 := hobjI.1
      have hneg : 2 * (c.Cp x * Real.exp (-(Real.pi * x))) = 2 * c.Cp x * Real.exp (-Real.pi * x) := by
        rw [show -(Real.pi * x) = -Real.pi * x by ring]; ring
      rw [hneg] at h1
      exact lt_of_lt_of_le hpos h1) 10 La2I.lo Lb2I.hi hok_obj (L ^ 2) (le_trans hLa2.1 hL2_ge) (le_trans hL2_le hLb2.2)
    exact hbis

/-- Primal positivity extracted from `checkCert21`. -/
theorem cert21_primal_nonneg (c : Cert21) (hchk : checkCert21 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) :
    ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, max 0 (L ^ 2 - s) ≤ t → 0 ≤ c.Qp s t := by
  have hall := checkCert21_sound_all c hchk
  have hLa1 := hall.2.1
  have hL2 : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
  intro s hs t ht
  apply hall.2.2.2.2.2.1 s hs t
  exact le_trans (max_le_max_left 0 (by linarith)) ht

/-- Dual positivity extracted from `checkCert21`. -/
theorem cert21_dual_nonneg (c : Cert21) (hchk : checkCert21 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) (hLb : L ≤ c.Lb.toReal) :
    ∀ m : ℕ, ∀ t : ℝ, max 0 (L ^ 2 - (m : ℝ) ^ 2 / L ^ 2) ≤ t →
      0 ≤ c.Qd ((m : ℝ) ^ 2 / L ^ 2) t :=
  (checkCert21_sound_all c hchk).2.2.2.2.2.2.1 L hLa hLb

/-- Strict positive objective extracted from `checkCert21`. -/
theorem cert21_obj_pos (c : Cert21) (hchk : checkCert21 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) (hLb : L ≤ c.Lb.toReal) :
    0 < (c.P 0 0 - c.Phat 0 0) + 2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) +
      c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1) :=
  (checkCert21_sound_all c hchk).2.2.2.2.2.2.2 L hLa hLb

/-- **Master Soundness Theorem (`cert21_sound`)**:
Given a valid `(2, 1)` certificate `c` with `checkCert21 c = true` and any `L ∈ [c.La, c.Lb]`,
there is NO tuple of primal/dual sums satisfying the Poisson identity for the 6 basis functions,
criticality (`KE_sum = 0`), nonpositive Hessian (`KH_sum ≤ 0`), `Θ ≥ (10864348 / 10^7)^n`,
primal support `r ≥ L` with a forced pair `(±L, 0)`, and dual support `r* ≥ L, z* ∈ ℤ/L`. -/
theorem cert21_sound (c : Cert21) (hchk : checkCert21 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) (hLb : L ≤ c.Lb.toReal)
    {Θ KH_sum KE_sum : ℝ}
    {P_basis_sum Phat_basis_sum : Fin 3 → Fin 2 → ℝ}
    (hPoisson : ∀ a : Fin 3, ∀ b : Fin 2,
      1 + P_basis_sum a b = basisSign a b * (1 + Phat_basis_sum a b))
    (hKH : KH_sum ≤ 0)
    (hKE : KE_sum = 0)
    (hΘ : (theta0Q : ℝ) ^ c.n ≤ Θ)
    (hPrimal : 2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) ≤
      KH_sum + c.mu.toReal * KE_sum +
        (∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal * P_basis_sum a b) -
        c.gamma.toReal * (Θ - 1))
    (hDual : 0 ≤ -(∑ a : Fin 3, ∑ b : Fin 2,
        basisSign a b * (c.coeff a b).toReal * Phat_basis_sum a b)) :
    False := by
  have hall := checkCert21_sound_all c hchk
  have hgam : 0 ≤ c.gamma.toReal := hall.2.2.2.1
  have hobj := cert21_obj_pos c hchk hLa hLb
  have hP0 : c.P 0 0 = ∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal := by
    simp only [Cert21.P, basisPoly, lagZ, lagRho, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  have hPhat0 : c.Phat 0 0 = ∑ a : Fin 3, ∑ b : Fin 2, basisSign a b * (c.coeff a b).toReal := by
    simp only [Cert21.Phat, basisPoly, lagZ, lagRho, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  have hPois_lin :
      (∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal * P_basis_sum a b) -
      (∑ a : Fin 3, ∑ b : Fin 2, basisSign a b * (c.coeff a b).toReal * Phat_basis_sum a b) =
      -(c.P 0 0 - c.Phat 0 0) := by
    rw [hP0, hPhat0]
    have hterm : ∀ a : Fin 3, ∀ b : Fin 2,
        (c.coeff a b).toReal * P_basis_sum a b -
        basisSign a b * (c.coeff a b).toReal * Phat_basis_sum a b =
        -((c.coeff a b).toReal - basisSign a b * (c.coeff a b).toReal) := by
      intro a b
      have h := hPoisson a b
      linear_combination (c.coeff a b).toReal * h
    simp only [Fin.sum_univ_three, Fin.sum_univ_two] at hterm ⊢
    linear_combination hterm 0 0 + hterm 0 1 + hterm 1 0 + hterm 1 1 + hterm 2 0 + hterm 2 1
  have hgam_le : c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1) ≤ c.gamma.toReal * (Θ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hgam
  rw [hKE, mul_zero] at hPrimal
  linarith

/-! ## Section 5: All 75 Exact Rational Certificates (`n = 8, ..., 24`) -/

/-- Endpoint `L_end n > L_1(n)` for each `n ∈ {8, ..., 24}`. -/
def L_end : ℕ → QPair
  | 8 => ⟨573, 500⟩
  | 9 => ⟨1459, 1250⟩
  | 10 => ⟨2971, 2500⟩
  | 11 => ⟨12097, 10000⟩
  | 12 => ⟨1231, 1000⟩
  | 13 => ⟨3131, 2500⟩
  | 14 => ⟨6369, 5000⟩
  | 15 => ⟨1619, 1250⟩
  | 16 => ⟨6583, 5000⟩
  | 17 => ⟨669, 500⟩
  | 18 => ⟨6797, 5000⟩
  | 19 => ⟨863, 625⟩
  | 20 => ⟨7011, 5000⟩
  | 21 => ⟨3559, 2500⟩
  | 22 => ⟨14449, 10000⟩
  | 23 => ⟨7331, 5000⟩
  | 24 => ⟨74371, 50000⟩
  | _ => ⟨1, 1⟩

def certs_8 : List Cert21 := [
  ⟨8, ⟨1, 1⟩, ⟨573, 500⟩, ⟨12537, 1000⟩, ⟨1731, 1250⟩, ⟨9673, 5000⟩, ⟨-877, 1000⟩, ⟨339, 625⟩, ⟨819, 5000⟩, ⟨-85059, 160000⟩, ⟨-213, 5000⟩⟩
]

def certs_9 : List Cert21 := [
  ⟨9, ⟨1, 1⟩, ⟨1459, 1250⟩, ⟨57227, 5000⟩, ⟨2843, 2500⟩, ⟨8421, 5000⟩, ⟨-437, 500⟩, ⟨1293, 2500⟩, ⟨213, 1250⟩, ⟨-36733, 67500⟩, ⟨-121, 2500⟩⟩
]

def certs_10 : List Cert21 := [
  ⟨10, ⟨1, 1⟩, ⟨2971, 2500⟩, ⟨524993, 50000⟩, ⟨459, 500⟩, ⟨147501, 100000⟩, ⟨-43431, 50000⟩, ⟨609, 1250⟩, ⟨2173, 12500⟩, ⟨-27743, 50000⟩, ⟨-329, 6250⟩⟩
]

def certs_11 : List Cert21 := [
  ⟨11, ⟨1, 1⟩, ⟨12097, 10000⟩, ⟨24067, 2500⟩, ⟨1773, 2500⟩, ⟨1287, 1000⟩, ⟨-2109, 2500⟩, ⟨2253, 5000⟩, ⟨887, 5000⟩, ⟨-338821, 605000⟩, ⟨-299, 5000⟩⟩
]

def certs_12 : List Cert21 := [
  ⟨12, ⟨1, 1⟩, ⟨1231, 1000⟩, ⟨5378, 625⟩, ⟨1389, 2500⟩, ⟨5681, 5000⟩, ⟨-529, 625⟩, ⟨83, 200⟩, ⟨112, 625⟩, ⟨-68089, 120000⟩, ⟨-157, 2500⟩⟩
]

def certs_13 : List Cert21 := [
  ⟨13, ⟨1, 1⟩, ⟨3083, 2500⟩, ⟨1103, 125⟩, ⟨413, 1000⟩, ⟨1047, 1000⟩, ⟨-831, 1000⟩, ⟨17, 40⟩, ⟨181, 1000⟩, ⟨-96677, 169000⟩, ⟨-67, 1000⟩⟩,
  ⟨13, ⟨3083, 2500⟩, ⟨3131, 2500⟩, ⟨34967, 5000⟩, ⟨17331, 10000⟩, ⟨18281, 10000⟩, ⟨-1637, 1250⟩, ⟨3041, 10000⟩, ⟨987, 5000⟩, ⟨-1050763, 1690000⟩, ⟨-173, 10000⟩⟩
]

def certs_14 : List Cert21 := [
  ⟨14, ⟨1, 1⟩, ⟨1529, 1250⟩, ⟨23491, 2500⟩, ⟨837, 2500⟩, ⟨5033, 5000⟩, ⟨-2107, 2500⟩, ⟨2331, 5000⟩, ⟨927, 5000⟩, ⟨-283163, 490000⟩, ⟨-43, 625⟩⟩,
  ⟨14, ⟨1529, 1250⟩, ⟨6369, 5000⟩, ⟨793, 125⟩, ⟨323, 250⟩, ⟨192, 125⟩, ⟨-151, 125⟩, ⟨7, 25⟩, ⟨47, 250⟩, ⟨-61023, 98000⟩, ⟨-3, 125⟩⟩
]

def certs_15 : List Cert21 := [
  ⟨15, ⟨1, 1⟩, ⟨12139, 10000⟩, ⟨1248, 125⟩, ⟨677, 2500⟩, ⟨2431, 2500⟩, ⟨-853, 1000⟩, ⟨1261, 2500⟩, ⟨949, 5000⟩, ⟨-1093, 1875⟩, ⟨-44, 625⟩⟩,
  ⟨15, ⟨12139, 10000⟩, ⟨1619, 1250⟩, ⟨29241, 5000⟩, ⟨4259, 5000⟩, ⟨5, 4⟩, ⟨-9769, 10000⟩, ⟨317, 1250⟩, ⟨1727, 10000⟩, ⟨-4603, 7500⟩, ⟨-99, 2500⟩⟩
]

def certs_16 : List Cert21 := [
  ⟨16, ⟨1, 1⟩, ⟨3013, 2500⟩, ⟨13553, 1250⟩, ⟨511, 2500⟩, ⟨4721, 5000⟩, ⟨-423, 500⟩, ⟨539, 1000⟩, ⟨963, 5000⟩, ⟨-375283, 640000⟩, ⟨-91, 1250⟩⟩,
  ⟨16, ⟨3013, 2500⟩, ⟨6583, 5000⟩, ⟨133, 25⟩, ⟨1491, 2500⟩, ⟨5347, 5000⟩, ⟨-2209, 2500⟩, ⟨221, 1000⟩, ⟨213, 1250⟩, ⟨-78103, 128000⟩, ⟨-49, 1000⟩⟩
]

def certs_17 : List Cert21 := [
  ⟨17, ⟨1, 1⟩, ⟨11971, 10000⟩, ⟨113, 10⟩, ⟨171, 1000⟩, ⟨1153, 1250⟩, ⟨-4347, 5000⟩, ⟨1437, 2500⟩, ⟨489, 2500⟩, ⟨-428269, 722500⟩, ⟨-179, 2500⟩⟩,
  ⟨17, ⟨11971, 10000⟩, ⟨13289, 10000⟩, ⟨4837, 1000⟩, ⟨217, 500⟩, ⟨951, 1000⟩, ⟨-107, 125⟩, ⟨207, 1000⟩, ⟨43, 250⟩, ⟨-21977, 36125⟩, ⟨-7, 125⟩⟩,
  ⟨17, ⟨13289, 10000⟩, ⟨669, 500⟩, ⟨403221, 100000⟩, ⟨108629, 100000⟩, ⟨66077, 50000⟩, ⟨-116397, 100000⟩, ⟨14211, 100000⟩, ⟨5063, 25000⟩, ⟨-18598591, 28900000⟩, ⟨-2081, 100000⟩⟩
]

def certs_18 : List Cert21 := [
  ⟨18, ⟨1, 1⟩, ⟨1487, 1250⟩, ⟨58707, 5000⟩, ⟨707, 5000⟩, ⟨2251, 2500⟩, ⟨-443, 500⟩, ⟨1517, 2500⟩, ⟨499, 2500⟩, ⟨-161131, 270000⟩, ⟨-361, 5000⟩⟩,
  ⟨18, ⟨1487, 1250⟩, ⟨6539, 5000⟩, ⟨6833, 1250⟩, ⟨1843, 5000⟩, ⟨1159, 1250⟩, ⟨-2201, 2500⟩, ⟨667, 2500⟩, ⟨223, 1250⟩, ⟨-32939, 54000⟩, ⟨-59, 1000⟩⟩,
  ⟨18, ⟨6539, 5000⟩, ⟨6797, 5000⟩, ⟨1727, 500⟩, ⟨98, 125⟩, ⟨561, 500⟩, ⟨-571, 500⟩, ⟨59, 500⟩, ⟨49, 250⟩, ⟨-34829, 54000⟩, ⟨-3, 125⟩⟩
]

def certs_19 : List Cert21 := [
  ⟨19, ⟨1, 1⟩, ⟨739, 625⟩, ⟨62103, 5000⟩, ⟨69, 625⟩, ⟨4433, 5000⟩, ⟨-4483, 5000⟩, ⟨399, 625⟩, ⟨251, 1250⟩, ⟨-271621, 451250⟩, ⟨-89, 1250⟩⟩,
  ⟨19, ⟨739, 625⟩, ⟨12879, 10000⟩, ⟨30489, 5000⟩, ⟨391, 1250⟩, ⟨566, 625⟩, ⟨-1127, 1250⟩, ⟨81, 250⟩, ⟨923, 5000⟩, ⟨-220257, 361000⟩, ⟨-63, 1000⟩⟩,
  ⟨19, ⟨12879, 10000⟩, ⟨863, 625⟩, ⟨2049, 625⟩, ⟨211, 500⟩, ⟨4481, 5000⟩, ⟨-1101, 1250⟩, ⟨97, 1000⟩, ⟨843, 5000⟩, ⟨-113197, 180500⟩, ⟨-23, 500⟩⟩
]

def certs_20 : List Cert21 := [
  ⟨20, ⟨1, 1⟩, ⟨11757, 10000⟩, ⟨1619, 125⟩, ⟨11, 125⟩, ⟨87, 100⟩, ⟨-453, 500⟩, ⟨333, 500⟩, ⟨51, 250⟩, ⟨-4839, 8000⟩, ⟨-9, 125⟩⟩,
  ⟨20, ⟨11757, 10000⟩, ⟨6347, 5000⟩, ⟨8331, 1250⟩, ⟨167, 625⟩, ⟨4421, 5000⟩, ⟨-577, 625⟩, ⟨1889, 5000⟩, ⟨481, 2500⟩, ⟨-4871, 8000⟩, ⟨-17, 250⟩⟩,
  ⟨20, ⟨6347, 5000⟩, ⟨673, 500⟩, ⟨10297, 2500⟩, ⟨1701, 5000⟩, ⟨7, 8⟩, ⟨-2191, 2500⟩, ⟨913, 5000⟩, ⟨879, 5000⟩, ⟨-24811, 40000⟩, ⟨-283, 5000⟩⟩,
  ⟨20, ⟨673, 500⟩, ⟨7011, 5000⟩, ⟨1356, 625⟩, ⟨352, 625⟩, ⟨4761, 5000⟩, ⟨-5403, 5000⟩, ⟨11, 250⟩, ⟨489, 2500⟩, ⟨-5207, 8000⟩, ⟨-13, 500⟩⟩
]

def certs_21 : List Cert21 := [
  ⟨21, ⟨1, 1⟩, ⟨11693, 10000⟩, ⟨33341, 2500⟩, ⟨181, 2500⟩, ⟨4271, 5000⟩, ⟨-577, 625⟩, ⟨1737, 2500⟩, ⟨1039, 5000⟩, ⟨-223393, 367500⟩, ⟨-181, 2500⟩⟩,
  ⟨21, ⟨11693, 10000⟩, ⟨12519, 10000⟩, ⟨9293, 1250⟩, ⟨553, 2500⟩, ⟨4357, 5000⟩, ⟨-4669, 5000⟩, ⟨2157, 5000⟩, ⟨983, 5000⟩, ⟨-8971, 14700⟩, ⟨-7, 100⟩⟩,
  ⟨21, ⟨12519, 10000⟩, ⟨6577, 5000⟩, ⟨513, 100⟩, ⟨1403, 5000⟩, ⟨108, 125⟩, ⟨-112, 125⟩, ⟨263, 1000⟩, ⟨911, 5000⟩, ⟨-91033, 147000⟩, ⟨-61, 1000⟩⟩,
  ⟨21, ⟨6577, 5000⟩, ⟨1373, 1000⟩, ⟨3313, 1000⟩, ⟨3391, 10000⟩, ⟨8527, 10000⟩, ⟨-4479, 5000⟩, ⟨1247, 10000⟩, ⟨109, 625⟩, ⟨-928117, 1470000⟩, ⟨-489, 10000⟩⟩,
  ⟨21, ⟨1373, 1000⟩, ⟨3559, 2500⟩, ⟨791, 500⟩, ⟨64, 125⟩, ⟨451, 500⟩, ⟨-543, 500⟩, ⟨1, 250⟩, ⟨101, 500⟩, ⟨-12059, 18375⟩, ⟨-3, 125⟩⟩
]

def certs_22 : List Cert21 := [
  ⟨22, ⟨1, 1⟩, ⟨11633, 10000⟩, ⟨6913, 500⟩, ⟨29, 500⟩, ⟨421, 500⟩, ⟨-469, 500⟩, ⟨361, 500⟩, ⟨21, 100⟩, ⟨-147951, 242000⟩, ⟨-9, 125⟩⟩,
  ⟨22, ⟨11633, 10000⟩, ⟨2473, 2000⟩, ⟨42037, 5000⟩, ⟨1729, 10000⟩, ⟨4297, 5000⟩, ⟨-2287, 2500⟩, ⟨597, 1250⟩, ⟨399, 2000⟩, ⟨-73673, 121000⟩, ⟨-149, 2000⟩⟩,
  ⟨22, ⟨2473, 2000⟩, ⟨1611, 1250⟩, ⟨29747, 5000⟩, ⟨1193, 5000⟩, ⟨2137, 2500⟩, ⟨-2331, 2500⟩, ⟨421, 1250⟩, ⟨237, 1250⟩, ⟨-750161, 1210000⟩, ⟨-317, 5000⟩⟩,
  ⟨22, ⟨1611, 1250⟩, ⟨2663, 2000⟩, ⟨22741, 5000⟩, ⟨671, 2500⟩, ⟨2107, 2500⟩, ⟨-2237, 2500⟩, ⟨227, 1000⟩, ⟨181, 1000⟩, ⟨-754759, 1210000⟩, ⟨-149, 2500⟩⟩,
  ⟨22, ⟨2663, 2000⟩, ⟨857, 625⟩, ⟨2029, 625⟩, ⟨1551, 5000⟩, ⟨4183, 5000⟩, ⟨-4563, 5000⟩, ⟨667, 5000⟩, ⟨891, 5000⟩, ⟨-768069, 1210000⟩, ⟨-243, 5000⟩⟩,
  ⟨22, ⟨857, 625⟩, ⟨2831, 2000⟩, ⟨1247, 625⟩, ⟨1837, 5000⟩, ⟨4157, 5000⟩, ⟨-4849, 5000⟩, ⟨171, 5000⟩, ⟨927, 5000⟩, ⟨-157147, 242000⟩, ⟨-17, 500⟩⟩,
  ⟨22, ⟨2831, 2000⟩, ⟨14449, 10000⟩, ⟨491, 500⟩, ⟨123, 250⟩, ⟨87, 100⟩, ⟨-1029, 1000⟩, ⟨-19, 500⟩, ⟨101, 500⟩, ⟨-6373, 9680⟩, ⟨-1, 40⟩⟩
]

def certs_23 : List Cert21 := [
  ⟨23, ⟨1, 1⟩, ⟨579, 500⟩, ⟨700281, 50000⟩, ⟨4973, 100000⟩, ⟨82687, 100000⟩, ⟨-4793, 5000⟩, ⟨18667, 25000⟩, ⟨10687, 50000⟩, ⟨-3248591, 5290000⟩, ⟨-721, 10000⟩⟩,
  ⟨23, ⟨579, 500⟩, ⟨12243, 10000⟩, ⟨1143, 125⟩, ⟨1409, 10000⟩, ⟨8501, 10000⟩, ⟨-2299, 2500⟩, ⟨519, 1000⟩, ⟨2021, 10000⟩, ⟨-808577, 1322500⟩, ⟨-187, 2500⟩⟩,
  ⟨23, ⟨12243, 10000⟩, ⟨12667, 10000⟩, ⟨16641, 2500⟩, ⟨251, 1250⟩, ⟨4191, 5000⟩, ⟨-4737, 5000⟩, ⟨199, 500⟩, ⟨124, 625⟩, ⟨-813867, 1322500⟩, ⟨-177, 2500⟩⟩,
  ⟨23, ⟨12667, 10000⟩, ⟨12991, 10000⟩, ⟨27883, 5000⟩, ⟨1113, 5000⟩, ⟨4181, 5000⟩, ⟨-4619, 5000⟩, ⟨391, 1250⟩, ⟨189, 1000⟩, ⟨-1645191, 2645000⟩, ⟨-321, 5000⟩⟩,
  ⟨23, ⟨12991, 10000⟩, ⟨6629, 5000⟩, ⟨473, 100⟩, ⟨299, 1250⟩, ⟨4143, 5000⟩, ⟨-2253, 2500⟩, ⟨49, 200⟩, ⟨229, 1250⟩, ⟨-330731, 529000⟩, ⟨-61, 1000⟩⟩,
  ⟨23, ⟨6629, 5000⟩, ⟨2699, 2000⟩, ⟨49689, 12500⟩, ⟨12937, 50000⟩, ⟨20597, 25000⟩, ⟨-22543, 25000⟩, ⟨18831, 100000⟩, ⟨8997, 50000⟩, ⟨-33395261, 52900000⟩, ⟨-5491, 100000⟩⟩,
  ⟨23, ⟨2699, 2000⟩, ⟨549, 400⟩, ⟨32157, 10000⟩, ⟨1407, 5000⟩, ⟨512, 625⟩, ⟨-229, 250⟩, ⟨1353, 10000⟩, ⟨901, 5000⟩, ⟨-3375551, 5290000⟩, ⟨-481, 10000⟩⟩,
  ⟨23, ⟨549, 400⟩, ⟨13969, 10000⟩, ⟨10043, 4000⟩, ⟨1913, 6250⟩, ⟨81377, 100000⟩, ⟨-23383, 25000⟩, ⟨8037, 100000⟩, ⟨9133, 50000⟩, ⟨-6830981, 10580000⟩, ⟨-811, 20000⟩⟩,
  ⟨23, ⟨13969, 10000⟩, ⟨7131, 5000⟩, ⟨1991, 1250⟩, ⟨869, 2500⟩, ⟨4053, 5000⟩, ⟨-199, 200⟩, ⟨39, 2500⟩, ⟨969, 5000⟩, ⟨-1734063, 2645000⟩, ⟨-153, 5000⟩⟩,
  ⟨23, ⟨7131, 5000⟩, ⟨7331, 5000⟩, ⟨2841, 5000⟩, ⟨239, 625⟩, ⟨791, 1000⟩, ⟨-627, 625⟩, ⟨-171, 2500⟩, ⟨501, 2500⟩, ⟨-218411, 330625⟩, ⟨-16, 625⟩⟩
]

def certs_24 : List Cert21 := [
  ⟨24, ⟨1, 1⟩, ⟨11479, 10000⟩, ⟨360397, 25000⟩, ⟨176, 3125⟩, ⟨82491, 100000⟩, ⟨-99391, 100000⟩, ⟨7893, 10000⟩, ⟨682, 3125⟩, ⟨-1482701, 2400000⟩, ⟨-7101, 100000⟩⟩,
  ⟨24, ⟨11479, 10000⟩, ⟨12103, 10000⟩, ⟨50367, 5000⟩, ⟨553, 5000⟩, ⟨843, 1000⟩, ⟨-923, 1000⟩, ⟨354, 625⟩, ⟨128, 625⟩, ⟨-294529, 480000⟩, ⟨-47, 625⟩⟩,
  ⟨24, ⟨12103, 10000⟩, ⟨12451, 10000⟩, ⟨31139, 4000⟩, ⟨15763, 100000⟩, ⟨41681, 50000⟩, ⟨-11761, 12500⟩, ⟨23079, 50000⟩, ⟨20183, 100000⟩, ⟨-1476077, 2400000⟩, ⟨-7377, 100000⟩⟩,
  ⟨24, ⟨12451, 10000⟩, ⟨12691, 10000⟩, ⟨329177, 50000⟩, ⟨18353, 100000⟩, ⟨82669, 100000⟩, ⟨-47403, 50000⟩, ⟨4937, 12500⟩, ⟨19849, 100000⟩, ⟨-1483349, 2400000⟩, ⟨-3537, 50000⟩⟩,
  ⟨24, ⟨12691, 10000⟩, ⟨1609, 1250⟩, ⟨593977, 100000⟩, ⟨9789, 50000⟩, ⟨82463, 100000⟩, ⟨-93731, 100000⟩, ⟨34709, 100000⟩, ⟨19353, 100000⟩, ⟨-1491461, 2400000⟩, ⟨-421, 6250⟩⟩,
  ⟨24, ⟨1609, 1250⟩, ⟨6507, 5000⟩, ⟨547183, 100000⟩, ⟨20467, 100000⟩, ⟨82267, 100000⟩, ⟨-46419, 50000⟩, ⟨31041, 100000⟩, ⟨2373, 12500⟩, ⟨-299713, 480000⟩, ⟨-161, 2500⟩⟩,
  ⟨24, ⟨6507, 5000⟩, ⟨13129, 10000⟩, ⟨51051, 10000⟩, ⟨527, 2500⟩, ⟨8189, 10000⟩, ⟨-4583, 5000⟩, ⟨2807, 10000⟩, ⟨1873, 10000⟩, ⟨-300193, 480000⟩, ⟨-317, 5000⟩⟩,
  ⟨24, ⟨13129, 10000⟩, ⟨6613, 5000⟩, ⟨2979, 625⟩, ⟨273, 1250⟩, ⟨2043, 2500⟩, ⟨-9173, 10000⟩, ⟨2571, 10000⟩, ⟨929, 5000⟩, ⟨-301441, 480000⟩, ⟨-38, 625⟩⟩,
  ⟨24, ⟨6613, 5000⟩, ⟨13309, 10000⟩, ⟨225543, 50000⟩, ⟨22399, 100000⟩, ⟨8157, 10000⟩, ⟨-45763, 50000⟩, ⟨23687, 100000⟩, ⟨576, 3125⟩, ⟨-1512461, 2400000⟩, ⟨-5861, 100000⟩⟩,
  ⟨24, ⟨13309, 10000⟩, ⟨13383, 10000⟩, ⟨21277, 5000⟩, ⟨2301, 10000⟩, ⟨4071, 5000⟩, ⟨-367, 400⟩, ⟨2193, 10000⟩, ⟨919, 5000⟩, ⟨-60701, 96000⟩, ⟨-113, 2000⟩⟩,
  ⟨24, ⟨13383, 10000⟩, ⟨269, 200⟩, ⟨20299, 5000⟩, ⟨1173, 5000⟩, ⟨8127, 10000⟩, ⟨-2291, 2500⟩, ⟨1017, 5000⟩, ⟨183, 1000⟩, ⟨-304369, 480000⟩, ⟨-547, 10000⟩⟩,
  ⟨24, ⟨269, 200⟩, ⟨1689, 1250⟩, ⟨48137, 12500⟩, ⟨23917, 100000⟩, ⟨81051, 100000⟩, ⟨-45797, 50000⟩, ⟨9433, 50000⟩, ⟨1827, 10000⟩, ⟨-1524797, 2400000⟩, ⟨-5347, 100000⟩⟩,
  ⟨24, ⟨1689, 1250⟩, ⟨13571, 10000⟩, ⟨45993, 12500⟩, ⟨24407, 100000⟩, ⟨8097, 10000⟩, ⟨-22973, 25000⟩, ⟨4379, 25000⟩, ⟨1141, 6250⟩, ⟨-1529981, 2400000⟩, ⟨-5131, 100000⟩⟩,
  ⟨24, ⟨13571, 10000⟩, ⟨13627, 10000⟩, ⟨34749, 10000⟩, ⟨499, 2000⟩, ⟨8083, 10000⟩, ⟨-9231, 10000⟩, ⟨81, 500⟩, ⟨183, 1000⟩, ⟨-306769, 480000⟩, ⟨-497, 10000⟩⟩,
  ⟨24, ⟨13627, 10000⟩, ⟨13683, 10000⟩, ⟨166041, 50000⟩, ⟨12663, 50000⟩, ⟨80649, 100000⟩, ⟨-46153, 50000⟩, ⟨7461, 50000⟩, ⟨18287, 100000⟩, ⟨-61493, 96000⟩, ⟨-193, 4000⟩⟩,
  ⟨24, ⟨13683, 10000⟩, ⟨687, 500⟩, ⟨63039, 20000⟩, ⟨12877, 50000⟩, ⟨5029, 6250⟩, ⟨-4621, 5000⟩, ⟨426, 3125⟩, ⟨18303, 100000⟩, ⟨-1540709, 2400000⟩, ⟨-1171, 25000⟩⟩,
  ⟨24, ⟨687, 500⟩, ⟨6899, 5000⟩, ⟨295611, 100000⟩, ⟨26341, 100000⟩, ⟨80331, 100000⟩, ⟨-18603, 20000⟩, ⟨1231, 10000⟩, ⟨9197, 50000⟩, ⟨-1545221, 2400000⟩, ⟨-281, 6250⟩⟩,
  ⟨24, ⟨6899, 5000⟩, ⟨13859, 10000⟩, ⟨27869, 10000⟩, ⟨2683, 10000⟩, ⟨4007, 5000⟩, ⟨-4663, 5000⟩, ⟨1093, 10000⟩, ⟨461, 2500⟩, ⟨-309841, 480000⟩, ⟨-433, 10000⟩⟩,
  ⟨24, ⟨13859, 10000⟩, ⟨6957, 5000⟩, ⟨12931, 5000⟩, ⟨1389, 5000⟩, ⟨4011, 5000⟩, ⟨-943, 1000⟩, ⟨121, 1250⟩, ⟨931, 5000⟩, ⟨-310849, 480000⟩, ⟨-103, 2500⟩⟩,
  ⟨24, ⟨6957, 5000⟩, ⟨2797, 2000⟩, ⟨47873, 20000⟩, ⟨28057, 100000⟩, ⟨7979, 10000⟩, ⟨-94453, 100000⟩, ⟨8117, 100000⟩, ⟨9343, 50000⟩, ⟨-311617, 480000⟩, ⟨-99, 2500⟩⟩,
  ⟨24, ⟨2797, 2000⟩, ⟨14061, 10000⟩, ⟨217921, 100000⟩, ⟨14489, 50000⟩, ⟨19923, 25000⟩, ⟨-11929, 12500⟩, ⟨201, 3125⟩, ⟨4723, 25000⟩, ⟨-1564229, 2400000⟩, ⟨-463, 12500⟩⟩,
  ⟨24, ⟨14061, 10000⟩, ⟨14127, 10000⟩, ⟨194051, 100000⟩, ⟨15309, 50000⟩, ⟨16007, 20000⟩, ⟨-97493, 100000⟩, ⟨4913, 100000⟩, ⟨1931, 10000⟩, ⟨-1571741, 2400000⟩, ⟨-3391, 100000⟩⟩,
  ⟨24, ⟨14127, 10000⟩, ⟨7117, 5000⟩, ⟨16511, 10000⟩, ⟨619, 2000⟩, ⟨3963, 5000⟩, ⟨-4917, 5000⟩, ⟨131, 5000⟩, ⟨1953, 10000⟩, ⟨-315409, 480000⟩, ⟨-317, 10000⟩⟩,
  ⟨24, ⟨7117, 5000⟩, ⟨3577, 2500⟩, ⟨6839, 5000⟩, ⟨861, 2500⟩, ⟨4027, 5000⟩, ⟨-1031, 1000⟩, ⟨41, 5000⟩, ⟨1027, 5000⟩, ⟨-317857, 480000⟩, ⟨-133, 5000⟩⟩,
  ⟨24, ⟨3577, 2500⟩, ⟨7233, 5000⟩, ⟨979, 1000⟩, ⟨3397, 10000⟩, ⟨3939, 5000⟩, ⟨-10247, 10000⟩, ⟨-121, 5000⟩, ⟨1029, 5000⟩, ⟨-318337, 480000⟩, ⟨-16, 625⟩⟩,
  ⟨24, ⟨7233, 5000⟩, ⟨918, 625⟩, ⟨45571, 100000⟩, ⟨34301, 100000⟩, ⟨38397, 50000⟩, ⟨-49407, 50000⟩, ⟨-6911, 100000⟩, ⟨10133, 50000⟩, ⟨-1590509, 2400000⟩, ⟨-2609, 100000⟩⟩,
  ⟨24, ⟨918, 625⟩, ⟨74371, 50000⟩, ⟨163, 2000⟩, ⟨463, 1250⟩, ⟨191, 250⟩, ⟨-9463, 10000⟩, ⟨-1077, 10000⟩, ⟨1997, 10000⟩, ⟨-317857, 480000⟩, ⟨-133, 5000⟩⟩
]

def certsForN : ℕ → List Cert21
  | 8 => certs_8
  | 9 => certs_9
  | 10 => certs_10
  | 11 => certs_11
  | 12 => certs_12
  | 13 => certs_13
  | 14 => certs_14
  | 15 => certs_15
  | 16 => certs_16
  | 17 => certs_17
  | 18 => certs_18
  | 19 => certs_19
  | 20 => certs_20
  | 21 => certs_21
  | 22 => certs_22
  | 23 => certs_23
  | 24 => certs_24
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_8_valid : certs_8.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_9_valid : certs_9.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_10_valid : certs_10.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_11_valid : certs_11.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_12_valid : certs_12.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_13_valid : certs_13.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_14_valid : certs_14.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_15_valid : certs_15.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_16_valid : certs_16.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_17_valid : certs_17.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_18_valid : certs_18.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_19_valid : certs_19.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_20_valid : certs_20.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_21_valid : certs_21.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_22_valid : certs_22.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem certs_23_valid : certs_23.all checkCert21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem certs_24_valid : certs_24.all checkCert21 = true := by decide

theorem all_certs_8_24_valid : ∀ n : ℕ, 8 ≤ n → n ≤ 24 → (certsForN n).all checkCert21 = true := by
  intro n hn1 hn2
  interval_cases n
  · exact certs_8_valid
  · exact certs_9_valid
  · exact certs_10_valid
  · exact certs_11_valid
  · exact certs_12_valid
  · exact certs_13_valid
  · exact certs_14_valid
  · exact certs_15_valid
  · exact certs_16_valid
  · exact certs_17_valid
  · exact certs_18_valid
  · exact certs_19_valid
  · exact certs_20_valid
  · exact certs_21_valid
  · exact certs_22_valid
  · exact certs_23_valid
  · exact certs_24_valid

/-- Pure-`ℤ` check that a nonempty list of certificates covers `[a, b]` with `c.n = n`. -/
def coversInterval (n : ℕ) (a b : QPair) : List Cert21 → Bool
  | [] => false
  | [c] => decide (c.n = n) && decide (0 < a.den) && decide (0 < b.den) &&
           decide (0 < c.La.den) && decide (0 < c.Lb.den) &&
           QPair.le c.La a && QPair.le b c.Lb
  | c :: rest =>
    decide (c.n = n) && decide (0 < a.den) && decide (0 < c.La.den) && decide (0 < c.Lb.den) &&
    QPair.le c.La a && coversInterval n c.Lb b rest

lemma coversInterval_sound {n : ℕ} {a b : QPair} {cs : List Cert21}
    (hcov : coversInterval n a b cs = true)
    (hval : cs.all checkCert21 = true)
    {L : ℝ} (ha : a.toReal ≤ L) (hb : L ≤ b.toReal) :
    ∃ c ∈ cs, c.n = n ∧ checkCert21 c = true ∧ c.La.toReal ≤ L ∧ L ≤ c.Lb.toReal := by
  induction cs generalizing a with
  | nil => simp [coversInterval] at hcov
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [coversInterval, Bool.and_eq_true, decide_eq_true_eq] at hcov
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hval
      obtain ⟨⟨⟨⟨⟨⟨hcn, hda⟩, hdb⟩, hdLa⟩, hdLb⟩, hLaa⟩, hbLb⟩ := hcov
      exact ⟨c, List.mem_cons_self, hcn, hval,
        le_trans (QPair.le_sound hdLa hda hLaa) ha,
        le_trans hb (QPair.le_sound hdb hdLb hbLb)⟩
    | cons c2 rest2 =>
      simp only [coversInterval, Bool.and_eq_true, decide_eq_true_eq] at hcov
      have hval' : checkCert21 c = true ∧ (c2 :: rest2).all checkCert21 = true := by
        simpa [List.all_cons, Bool.and_eq_true] using hval
      obtain ⟨⟨⟨⟨⟨hcn, hda⟩, hdLa⟩, hdLb⟩, hLaa⟩, hrest⟩ := hcov
      rcases le_or_gt L c.Lb.toReal with hLb | hLb
      · exact ⟨c, List.mem_cons_self, hcn, hval'.1, le_trans (QPair.le_sound hdLa hda hLaa) ha, hLb⟩
      · obtain ⟨c', hc', h1, h2, h3, h4⟩ := ih hrest hval'.2 (le_of_lt hLb)
        exact ⟨c', List.mem_cons_of_mem c hc', h1, h2, h3, h4⟩

theorem all_certs_8_24_cover : ∀ n : ℕ, 8 ≤ n → n ≤ 24 →
    coversInterval n ⟨1, 1⟩ (L_end n) (certsForN n) = true := by
  intro n hn1 hn2
  interval_cases n <;> decide

/-- Pure-`ℤ` check that `(L_end n)^2 > (n / (4 * piLo)) * (1 + 1 / (theta0Q^n - 1))`. -/
def checkLendGtL1 (n : ℕ) : Bool :=
  let L := L_end n
  let thN : ℤ := (10864348 : ℤ) ^ n
  let tenN : ℤ := (10000000 : ℤ) ^ n
  decide (0 < L.den) && decide (tenN < thN) &&
  decide ((n : ℤ) * 1000000000 * thN * (L.den * L.den) <
    4 * 3141592653 * (thN - tenN) * (L.num * L.num))

theorem all_L_end_gt_L1_check : ∀ n : ℕ, 8 ≤ n → n ≤ 24 → checkLendGtL1 n = true := by
  intro n hn1 hn2
  interval_cases n <;> decide

/-- For every `n ∈ {8, ..., 24}`, `(L_end n)^2 > (n / (4π)) * (1 + 1 / (theta0Q^n - 1))`,
so Elementary Lemma 1 rules out all `L ≥ L_end n`! -/
theorem L_end_gt_L1 {n : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 24) :
    (n : ℝ) / (4 * Real.pi) * (1 + 1 / ((theta0Q : ℝ) ^ n - 1)) < (L_end n).toReal ^ 2 := by
  have hchk := all_L_end_gt_L1_check n hn1 hn2
  unfold checkLendGtL1 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hdL, hth_gt⟩, hineq⟩ := hchk
  have hdLr : (0 : ℝ) < ((L_end n).den : ℝ) := by exact_mod_cast hdL
  have hten_pos : (0 : ℝ) < (10000000 : ℝ) ^ n := by positivity
  have hth_sub : (0 : ℝ) < (10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n := by
    have : ((10000000 : ℤ) ^ n : ℝ) < ((10864348 : ℤ) ^ n : ℝ) := by exact_mod_cast hth_gt
    push_cast at this; linarith
  have hineqR : (n : ℝ) * 1000000000 * (10864348 : ℝ) ^ n * (((L_end n).den : ℝ) * ((L_end n).den : ℝ)) <
      4 * 3141592653 * ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n) * (((L_end n).num : ℝ) * ((L_end n).num : ℝ)) := by
    have := (show (((n : ℤ) * 1000000000 * (10864348 : ℤ) ^ n * ((L_end n).den * (L_end n).den) : ℤ) : ℝ) <
        ((4 * 3141592653 * ((10864348 : ℤ) ^ n - (10000000 : ℤ) ^ n) * ((L_end n).num * (L_end n).num) : ℤ) : ℝ)
        by exact_mod_cast hineq)
    push_cast at this; linarith
  have htheta_eq : 1 + 1 / ((theta0Q : ℝ) ^ n - 1) =
      (10864348 : ℝ) ^ n / ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n) := by
    have hq : (theta0Q : ℝ) = (10864348 : ℝ) / 10000000 := by norm_num [theta0Q]
    rw [hq, div_pow]
    have hne : (10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n ≠ 0 := ne_of_gt hth_sub
    have hne2 : (10000000 : ℝ) ^ n ≠ 0 := ne_of_gt hten_pos
    field_simp
    ring
  rw [htheta_eq]
  have hpi : (3141592653 : ℝ) / 1000000000 < Real.pi := by linarith [Real.pi_gt_d20]
  have h1 : (n : ℝ) / (4 * ((3141592653 : ℝ) / 1000000000)) *
      ((10864348 : ℝ) ^ n / ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n)) < (L_end n).toReal ^ 2 := by
    simp only [QPair.toReal, div_pow]
    rw [show (n : ℝ) / (4 * ((3141592653 : ℝ) / 1000000000)) *
        ((10864348 : ℝ) ^ n / ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n)) =
        ((n : ℝ) * 1000000000 * (10864348 : ℝ) ^ n) /
        (4 * 3141592653 * ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n)) by
          have hne : (10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n ≠ 0 := ne_of_gt hth_sub
          field_simp]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq1 : ((L_end n).den : ℝ) ^ 2 = ((L_end n).den : ℝ) * ((L_end n).den : ℝ) := sq _
    have hsq2 : ((L_end n).num : ℝ) ^ 2 = ((L_end n).num : ℝ) * ((L_end n).num : ℝ) := sq _
    rw [hsq1, hsq2]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv : (n : ℝ) / (4 * Real.pi) < (n : ℝ) / (4 * ((3141592653 : ℝ) / 1000000000)) :=
    div_lt_div_of_pos_left hn_pos (by positivity) (by linarith)
  have hmul := mul_lt_mul_of_pos_right hdiv (div_pos (by positivity : (0 : ℝ) < (10864348 : ℝ) ^ n) hth_sub)
  linarith

/-- **Unified Theorem (`no_interior_global_max_8_to_24`)**:
For every dimension `n ∈ {8, ..., 24}` and every `L ∈ [1, L_end n]`, there exists a
kernel-verified `(2, 1)` certificate `c` covering `L`, ruling out any critical lattice
with `H(X_v, X_v; 1) ≤ 0`, `Θ ≥ (10864348 / 10^7)^n`, primal support `r ≥ L` with a
forced pair `(±L, 0)`, and dual support `r* ≥ L, z* ∈ ℤ/L`. -/
theorem no_interior_global_max_8_to_24 {n : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 24)
    {L : ℝ} (hL1 : 1 ≤ L) (hLend : L ≤ (L_end n).toReal)
    {Θ KH_sum KE_sum : ℝ}
    {P_basis_sum Phat_basis_sum : Fin 3 → Fin 2 → ℝ}
    (hPoisson : ∀ a : Fin 3, ∀ b : Fin 2,
      1 + P_basis_sum a b = basisSign a b * (1 + Phat_basis_sum a b))
    (hKH : KH_sum ≤ 0)
    (hKE : KE_sum = 0)
    (hΘ : (theta0Q : ℝ) ^ n ≤ Θ)
    (hPrimal : ∀ c : Cert21, c.n = n → checkCert21 c = true →
      c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) ≤
        KH_sum + c.mu.toReal * KE_sum +
          (∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal * P_basis_sum a b) -
          c.gamma.toReal * (Θ - 1))
    (hDual : ∀ c : Cert21, c.n = n → checkCert21 c = true →
      c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      0 ≤ -(∑ a : Fin 3, ∑ b : Fin 2,
          basisSign a b * (c.coeff a b).toReal * Phat_basis_sum a b)) :
    False := by
  have hcov := all_certs_8_24_cover n hn1 hn2
  have hval := all_certs_8_24_valid n hn1 hn2
  have h1 : (QPair.mk 1 1).toReal ≤ L := by simpa [QPair.toReal] using hL1
  obtain ⟨c, _, hcn, hchk, hLa, hLb⟩ := coversInterval_sound hcov hval h1 hLend
  have hΘ' : (theta0Q : ℝ) ^ c.n ≤ Θ := by rwa [hcn]
  exact cert21_sound c hchk hLa hLb hPoisson hKH hKE hΘ'
    (hPrimal c hcn hchk hLa hLb) (hDual c hcn hchk hLa hLb)

end StableTheta.CylindricalCert
