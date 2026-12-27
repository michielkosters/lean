import Borsuk4D.FourAnchorsCert
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Matrix.Basic

/-!
# Polar Representation, Sixth-Order Enclosure, and End-to-End Four-Anchors Theorem (`S ≥ 3641/10000`)

This module completes the unconditional, end-to-end Lean 4 proof of Xiang's Four-Anchors
Theorem (`S ≥ 3641 / 10000`) by bridging raw 4-anchor geometry in `ℝ⁴` directly into the
kernel-checked polytope certificate `Borsuk4D.FourAnchorsCert.hasBorsuk5Cover_of_S_ge_3641`.
-/

namespace Borsuk4D.PolarFrame

open scoped BigOperators
open Matrix

noncomputable section

/-! ==========================================================================
    PART 1: Binomial Power Series `c_i = binom(1/2, i)` and `d_i = binom(-1/2, i)`
    ========================================================================== -/

/-- Binomial coefficient `c_i = binom(1/2, i)`. -/
def cBinom (i : ℕ) : ℝ := Ring.choose (1 / 2 : ℝ) i

/-- Binomial coefficient `d_i = binom(-1/2, i)`. -/
def dBinom (i : ℕ) : ℝ := Ring.choose (-(1 / 2 : ℝ)) i

lemma cBinom_zero : cBinom 0 = 1 := by simp [cBinom]

lemma dBinom_zero : dBinom 0 = 1 := by simp [dBinom]

lemma ring_choose_succ_real (r : ℝ) (i : ℕ) :
    Ring.choose r (i + 1) = Ring.choose r i * (r - (i : ℝ)) / ((i : ℝ) + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
      Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      pow_one, pow_zero, smul_eq_mul, smul_eq_mul, Nat.factorial_succ]
  push_cast
  have hfac : ((i.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma cBinom_succ (i : ℕ) :
    cBinom (i + 1) = cBinom i * ((1 / 2 : ℝ) - (i : ℝ)) / ((i : ℝ) + 1) :=
  ring_choose_succ_real (1 / 2 : ℝ) i

lemma dBinom_succ (i : ℕ) :
    dBinom (i + 1) = dBinom i * (-(1 / 2 : ℝ) - (i : ℝ)) / ((i : ℝ) + 1) :=
  ring_choose_succ_real (-(1 / 2 : ℝ)) i

/-- Key identity `d_i = 2 (i + 1) c_{i+1}`, i.e. `binom(-1/2, i) = 2 (i + 1) binom(1/2, i + 1)`. -/
lemma dBinom_eq_two_mul_cBinom (i : ℕ) :
    dBinom i = 2 * ((i : ℝ) + 1) * cBinom (i + 1) := by
  induction i with
  | zero =>
    rw [dBinom_zero, cBinom_succ, cBinom_zero]
    norm_num
  | succ n ih =>
    rw [dBinom_succ, ih, cBinom_succ (n + 1)]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma cBinom_values :
    cBinom 1 = 1 / 2 ∧ cBinom 2 = -(1 / 8) ∧ cBinom 3 = 1 / 16 ∧
    cBinom 4 = -(5 / 128) ∧ cBinom 5 = 7 / 256 ∧ cBinom 6 = -(21 / 1024) := by
  have h1 : cBinom 1 = 1 / 2 := by rw [cBinom_succ, cBinom_zero]; norm_num
  have h2 : cBinom 2 = -(1 / 8) := by rw [cBinom_succ, h1]; norm_num
  have h3 : cBinom 3 = 1 / 16 := by rw [cBinom_succ, h2]; norm_num
  have h4 : cBinom 4 = -(5 / 128) := by rw [cBinom_succ, h3]; norm_num
  have h5 : cBinom 5 = 7 / 256 := by rw [cBinom_succ, h4]; norm_num
  have h6 : cBinom 6 = -(21 / 1024) := by rw [cBinom_succ, h5]; norm_num
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma abs_cBinom_le_one (i : ℕ) : |cBinom i| ≤ 1 := by
  induction i with
  | zero => simp [cBinom_zero]
  | succ n ih =>
    rw [cBinom_succ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hnum : |(1 / 2 : ℝ) - (n : ℝ)| ≤ (n : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |cBinom n| * |(1 / 2 : ℝ) - (n : ℝ)| / ((n : ℝ) + 1)
        ≤ 1 * ((n : ℝ) + 1) / ((n : ℝ) + 1) := by gcongr
      _ = 1 := by field_simp

lemma abs_dBinom_le_one (i : ℕ) : |dBinom i| ≤ 1 := by
  induction i with
  | zero => simp [dBinom_zero]
  | succ n ih =>
    rw [dBinom_succ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hnum : |-(1 / 2 : ℝ) - (n : ℝ)| ≤ (n : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |dBinom n| * |-(1 / 2 : ℝ) - (n : ℝ)| / ((n : ℝ) + 1)
        ≤ 1 * ((n : ℝ) + 1) / ((n : ℝ) + 1) := by gcongr
      _ = 1 := by field_simp

lemma cBinom_sign (i : ℕ) : (-1 : ℝ) ^ (i + 1) * cBinom (i + 1) ≤ 0 := by
  induction i with
  | zero =>
    rw [cBinom_succ, cBinom_zero]; norm_num
  | succ n ih =>
    rw [pow_succ, cBinom_succ]
    have hneg : (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have h1 : 0 ≤ (-1 : ℝ) ^ (n + 1) * cBinom (n + 1) * ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
      mul_nonneg_of_nonpos_of_nonpos ih hneg
    have h2 : (-1 : ℝ) ^ (n + 1) * (-1) *
        (cBinom (n + 1) * ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1)) =
        -((-1 : ℝ) ^ (n + 1) * cBinom (n + 1) * ((1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) + 1)) := by ring
    rw [h2]
    exact neg_nonpos.mpr (div_nonneg h1 (le_of_lt hpos))

lemma abs_cBinom_succ (i : ℕ) : |cBinom (i + 1)| = -((-1 : ℝ) ^ (i + 1) * cBinom (i + 1)) := by
  have h := cBinom_sign i
  have habs : |(-1 : ℝ) ^ (i + 1) * cBinom (i + 1)| = |cBinom (i + 1)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonpos h]

lemma dBinom_sign (i : ℕ) : 0 ≤ (-1 : ℝ) ^ i * dBinom i := by
  rw [dBinom_eq_two_mul_cBinom]
  have h := cBinom_sign i
  have heq : (-1 : ℝ) ^ i * (2 * ((i : ℝ) + 1) * cBinom (i + 1)) =
      -(2 * ((i : ℝ) + 1)) * ((-1 : ℝ) ^ (i + 1) * cBinom (i + 1)) := by
    rw [pow_succ]; ring
  rw [heq]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h

lemma abs_dBinom_eq (i : ℕ) : |dBinom i| = (-1 : ℝ) ^ i * dBinom i := by
  have h := dBinom_sign i
  have habs : |(-1 : ℝ) ^ i * dBinom i| = |dBinom i| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg h]

/-- HasSum for `(1 + x)^a` on `|x| < 1` from `Real.one_add_rpow_hasFPowerSeriesOnBall_zero`. -/
lemma hasSum_one_add_rpow (a x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => Ring.choose a n * x ^ n) ((1 + x) ^ a) := by
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hx
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hball
  have hcoeff : ∀ n : ℕ, (binomialSeries ℝ a) n (fun _ => x) = Ring.choose a n * x ^ n := by
    intro n
    rw [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate]
  simp_rw [hcoeff] at hs
  simpa [zero_add] using hs

lemma hasSum_cBinom_neg (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun i : ℕ => |cBinom (i + 1)| * s ^ (i + 1)) (1 - Real.sqrt (1 - s)) := by
  have hlt : |-s| < 1 := by rw [abs_neg, abs_of_nonneg hs0]; exact hs1
  have hs := hasSum_one_add_rpow (1 / 2 : ℝ) (-s) hlt
  have hsqrt : (1 + -s) ^ (1 / 2 : ℝ) = Real.sqrt (1 - s) := by
    rw [Real.sqrt_eq_rpow]; ring_nf
  rw [hsqrt] at hs
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, pow_zero, mul_one, Ring.choose_zero_right] at hs
  have hneg := hs.neg
  have hEq : (fun i : ℕ => -(Ring.choose (1 / 2 : ℝ) (i + 1) * (-s) ^ (i + 1))) =
      (fun i : ℕ => |cBinom (i + 1)| * s ^ (i + 1)) := by
    ext i
    rw [abs_cBinom_succ, cBinom]
    have hp : (-s) ^ (i + 1) = (-1 : ℝ) ^ (i + 1) * s ^ (i + 1) := by rw [← mul_pow]; ring_nf
    rw [hp]; ring
  rw [hEq] at hneg
  simpa [neg_sub] using hneg

lemma hasSum_dBinom_neg (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun i : ℕ => |dBinom i| * s ^ i) (Real.sqrt (1 - s))⁻¹ := by
  have hlt : |-s| < 1 := by rw [abs_neg, abs_of_nonneg hs0]; exact hs1
  have hs := hasSum_one_add_rpow (-(1 / 2 : ℝ)) (-s) hlt
  have hsqrt : (1 + -s) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - s))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 - s)]; ring_nf
  rw [hsqrt] at hs
  have hEq : (fun i : ℕ => Ring.choose (-(1 / 2 : ℝ)) i * (-s) ^ i) =
      (fun i : ℕ => |dBinom i| * s ^ i) := by
    ext i
    rw [abs_dBinom_eq, dBinom]
    have hp : (-s) ^ i = (-1 : ℝ) ^ i * s ^ i := by rw [← mul_pow]; ring_nf
    rw [hp]; ring
  rwa [hEq] at hs

/-- Tail sum identity for `cBinom` after degree 6. -/
lemma tsum_cBinom_tail6 (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∑' i : ℕ, |cBinom (i + 7)| * s ^ (i + 7) =
      1 - Real.sqrt (1 - s) - ∑ i ∈ Finset.range 6, |cBinom (i + 1)| * s ^ (i + 1) := by
  have hs := hasSum_cBinom_neg s hs0 hs1
  have hshift := (hasSum_nat_add_iff' 6 (f := fun i => |cBinom (i + 1)| * s ^ (i + 1))).mpr hs
  have hEq : (fun i : ℕ => |cBinom (i + 6 + 1)| * s ^ (i + 6 + 1)) =
      (fun i : ℕ => |cBinom (i + 7)| * s ^ (i + 7)) := by
    ext i; congr 1
  rw [hEq] at hshift
  exact hshift.tsum_eq

/-- Tail sum identity for `dBinom` after degree 5. -/
lemma tsum_dBinom_tail6 (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∑' i : ℕ, |dBinom (i + 6)| * s ^ (i + 6) =
      (Real.sqrt (1 - s))⁻¹ - ∑ i ∈ Finset.range 6, |dBinom i| * s ^ i := by
  have hs := hasSum_dBinom_neg s hs0 hs1
  have hshift := (hasSum_nat_add_iff' 6 (f := fun i => |dBinom i| * s ^ i)).mpr hs
  exact hshift.tsum_eq

/-- Vandermonde identity for `Ring.choose` on `ℝ`, from `Ring.add_choose_eq`. -/
lemma ring_choose_add (a b : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Ring.choose a k * Ring.choose b (n - k) =
      Ring.choose (a + b) n := by
  rw [Ring.add_choose_eq n (Commute.all a b)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => Ring.choose a k * Ring.choose b l)]

lemma cBinom_cauchy_sq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), cBinom k * cBinom (n - k) =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  have h := ring_choose_add (1 / 2 : ℝ) (1 / 2 : ℝ) n
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = (1 : ℕ) := by norm_num
  rw [hhalf, Ring.choose_natCast] at h
  change ∑ k ∈ Finset.range (n + 1), Ring.choose (1 / 2 : ℝ) k * Ring.choose (1 / 2 : ℝ) (n - k) = _
  rw [h]
  match n with
  | 0 => simp
  | 1 => simp
  | k + 2 => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]

lemma cBinom_dBinom_cauchy (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), cBinom k * dBinom (n - k) =
      if n = 0 then 1 else 0 := by
  have h := ring_choose_add (1 / 2 : ℝ) (-(1 / 2 : ℝ)) n
  have hzero : (1 / 2 : ℝ) + -(1 / 2 : ℝ) = (0 : ℕ) := by norm_num
  rw [hzero, Ring.choose_natCast] at h
  change ∑ k ∈ Finset.range (n + 1), Ring.choose (1 / 2 : ℝ) k * Ring.choose (-(1 / 2 : ℝ)) (n - k) = _
  rw [h]
  match n with
  | 0 => simp
  | k + 1 => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]

/-! ==========================================================================
    PART 2: Projection `P`, Deficit Matrix `Δ`, Operator Norms, and `A`, `A⁻¹`
    ========================================================================== -/

/-- Uniform vector `e = (1/4, 1/4, 1/4, 1/4)`. -/
def eVec : Fin 4 → ℝ := fun _ => 1 / 4

/-- Orthogonal projection `P = I - (1/4) 1 1^T` onto `1^⊥ ⊂ ℝ⁴`. -/
def PMat : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (if i = j then 1 else 0) - 1 / 4

/-- Deficit matrix `Δ_{ij} = 1 - ‖b_i - b_j‖²` for `i ≠ j`, `0` on the diagonal. -/
def ΔMat (b : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then 0 else 1 - distSq4 (b i) (b j)

/-- Centered deficit operator `M = P Δ P`. -/
def MMat (b : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  PMat * ΔMat b * PMat

/-- Drift vector `v = P Δ e`. -/
def vVec (b : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  PMat.mulVec ((ΔMat b).mulVec eVec)

lemma PMat_transpose : PMatᵀ = PMat := by
  ext i j; simp [PMat, eq_comm]

lemma PMat_mul_self : PMat * PMat = PMat := by
  ext i j
  simp only [Matrix.mul_apply, PMat, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num

lemma PMat_mulVec_sum_zero (x : Fin 4 → ℝ) :
    PMat.mulVec x 0 + PMat.mulVec x 1 + PMat.mulVec x 2 + PMat.mulVec x 3 = 0 := by
  simp only [Matrix.mulVec, dotProduct, PMat, Fin.sum_univ_four]
  norm_num; ring

lemma PMat_mulVec_of_sum_zero (x : Fin 4 → ℝ) (hx : x 0 + x 1 + x 2 + x 3 = 0) :
    PMat.mulVec x = x := by
  ext i
  fin_cases i <;> (simp only [Matrix.mulVec, dotProduct, PMat, Fin.sum_univ_four]; norm_num; linarith)

lemma PMat_mulVec_eVec : PMat.mulVec eVec = 0 := by
  ext i; fin_cases i <;> (simp [Matrix.mulVec, dotProduct, PMat, eVec, Fin.sum_univ_four]; norm_num)

lemma normSq4_PMat_mulVec_le (x : Fin 4 → ℝ) :
    normSq4 (PMat.mulVec x) ≤ normSq4 x := by
  have hid : normSq4 x - normSq4 (PMat.mulVec x) = (x 0 + x 1 + x 2 + x 3) ^ 2 / 4 := by
    unfold normSq4 dot4
    simp only [Matrix.mulVec, dotProduct, PMat, Fin.sum_univ_four]
    norm_num; ring
  have hnn : 0 ≤ (x 0 + x 1 + x 2 + x 3) ^ 2 / 4 := by positivity
  linarith

lemma dot4_mulVec_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    dot4 x (A.mulVec y) = dot4 (Aᵀ.mulVec x) y := by
  unfold dot4
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

lemma ΔMat_transpose (b : Fin 4 → Fin 4 → ℝ) : (ΔMat b)ᵀ = ΔMat b := by
  ext i j
  simp only [Matrix.transpose_apply, ΔMat]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h', distSq4_comm]

lemma MMat_transpose (b : Fin 4 → Fin 4 → ℝ) : (MMat b)ᵀ = MMat b := by
  unfold MMat
  rw [Matrix.transpose_mul, Matrix.transpose_mul, PMat_transpose, ΔMat_transpose, Matrix.mul_assoc]

lemma MMat_pow_transpose (b : Fin 4 → Fin 4 → ℝ) (k : ℕ) : (MMat b ^ k)ᵀ = MMat b ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, MMat_transpose, ← pow_succ']
    rfl

lemma PMat_mul_MMat (b : Fin 4 → Fin 4 → ℝ) : PMat * MMat b = MMat b := by
  unfold MMat
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, PMat_mul_self]

lemma MMat_mul_PMat (b : Fin 4 → Fin 4 → ℝ) : MMat b * PMat = MMat b := by
  unfold MMat
  rw [Matrix.mul_assoc, PMat_mul_self]

lemma MMat_pow_comm_PMat (b : Fin 4 → Fin 4 → ℝ) (k : ℕ) :
    MMat b ^ k * PMat = PMat * MMat b ^ k := by
  induction k with
  | zero => simp
  | succ n _ =>
    calc MMat b ^ (n + 1) * PMat = MMat b ^ n * (MMat b * PMat) := by rw [pow_succ, Matrix.mul_assoc]
      _ = MMat b ^ n * MMat b := by rw [MMat_mul_PMat]
      _ = MMat b * MMat b ^ n := by rw [← pow_succ, pow_succ']
      _ = (PMat * MMat b) * MMat b ^ n := by rw [PMat_mul_MMat]
      _ = PMat * MMat b ^ (n + 1) := by rw [Matrix.mul_assoc, ← pow_succ']

lemma MMat_pow_mulVec_PMat (b : Fin 4 → Fin 4 → ℝ) (i : ℕ) (x : Fin 4 → ℝ) :
    (MMat b ^ (i + 1)).mulVec (PMat.mulVec x) =
      ((PMat * ΔMat b) ^ (i + 1)).mulVec (PMat.mulVec x) := by
  induction i with
  | zero =>
    simp only [zero_add, pow_one, MMat, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc (PMat * ΔMat b), PMat_mul_self]
  | succ n ih =>
    rw [pow_succ' (MMat b) (n + 1), pow_succ' (PMat * ΔMat b) (n + 1),
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
    have hleft : PMat * (PMat * ΔMat b) ^ (n + 1) = (PMat * ΔMat b) ^ (n + 1) := by
      rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, PMat_mul_self, Matrix.mul_assoc]
    have hM : MMat b * (PMat * ΔMat b) ^ (n + 1) = (PMat * ΔMat b) * (PMat * ΔMat b) ^ (n + 1) := by
      unfold MMat
      rw [Matrix.mul_assoc (PMat * ΔMat b) PMat, hleft]
    rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]

lemma MMat_pow_mulVec_vVec (b : Fin 4 → Fin 4 → ℝ) (i : ℕ) :
    (MMat b ^ i).mulVec (vVec b) = ((PMat * ΔMat b) ^ (i + 1)).mulVec eVec := by
  induction i with
  | zero =>
    simp [vVec, Matrix.mulVec_mulVec]
  | succ n ih =>
    rw [pow_succ' (MMat b) n, ← Matrix.mulVec_mulVec, ih]
    have hleft : PMat * (PMat * ΔMat b) ^ (n + 1) = (PMat * ΔMat b) ^ (n + 1) := by
      rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, PMat_mul_self, Matrix.mul_assoc]
    have hM : MMat b * (PMat * ΔMat b) ^ (n + 1) = (PMat * ΔMat b) ^ (n + 1 + 1) := by
      unfold MMat
      rw [Matrix.mul_assoc (PMat * ΔMat b) PMat, hleft, ← pow_succ']
    rw [Matrix.mulVec_mulVec, hM]

lemma ΔMat_nonneg (b : Fin 4 → Fin 4 → ℝ) (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1)
    (i j : Fin 4) : 0 ≤ ΔMat b i j := by
  unfold ΔMat
  split_ifs
  · exact le_rfl
  · linarith [hdiam i j]

lemma ΔMat_row_sum_le (b : Fin 4 → Fin 4 → ℝ) (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1)
    (i : Fin 4) : ∑ j : Fin 4, ΔMat b i j ≤ deficitSum4 b := by
  have hnn : ∀ u v : Fin 4, 0 ≤ 1 - distSq4 (b u) (b v) := fun u v => sub_nonneg.mpr (hdiam u v)
  have hc10 : distSq4 (b 1) (b 0) = distSq4 (b 0) (b 1) := distSq4_comm _ _
  have hc20 : distSq4 (b 2) (b 0) = distSq4 (b 0) (b 2) := distSq4_comm _ _
  have hc30 : distSq4 (b 3) (b 0) = distSq4 (b 0) (b 3) := distSq4_comm _ _
  have hc21 : distSq4 (b 2) (b 1) = distSq4 (b 1) (b 2) := distSq4_comm _ _
  have hc31 : distSq4 (b 3) (b 1) = distSq4 (b 1) (b 3) := distSq4_comm _ _
  have hc32 : distSq4 (b 3) (b 2) = distSq4 (b 2) (b 3) := distSq4_comm _ _
  unfold deficitSum4
  match i with
  | 0 => simp [Fin.sum_univ_four, ΔMat]; linarith [hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 2, hnn 1 3, hnn 2 3]
  | 1 => simp [Fin.sum_univ_four, ΔMat]; linarith [hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 2, hnn 1 3, hnn 2 3, hc10]
  | 2 => simp [Fin.sum_univ_four, ΔMat]; linarith [hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 2, hnn 1 3, hnn 2 3, hc20, hc21]
  | 3 => simp [Fin.sum_univ_four, ΔMat]; linarith [hnn 0 1, hnn 0 2, hnn 0 3, hnn 1 2, hnn 1 3, hnn 2 3, hc30, hc31, hc32]

lemma deficitSum4_nonneg (b : Fin 4 → Fin 4 → ℝ) (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) :
    0 ≤ deficitSum4 b := by
  unfold deficitSum4
  linarith [hdiam 0 1, hdiam 0 2, hdiam 0 3, hdiam 1 2, hdiam 1 3, hdiam 2 3]

/-- Elementary Schur's test for `ΔMat b`: `‖Δ x‖² ≤ s₀² ‖x‖²`. -/
lemma normSq4_ΔMat_mulVec_le (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (x : Fin 4 → ℝ) :
    normSq4 ((ΔMat b).mulVec x) ≤ (deficitSum4 b) ^ 2 * normSq4 x := by
  set s0 := deficitSum4 b
  have hs0 : 0 ≤ s0 := deficitSum4_nonneg b hdiam
  have hΔ_nn : ∀ i j, 0 ≤ ΔMat b i j := ΔMat_nonneg b hdiam
  -- Cauchy-Schwarz per row: (∑_j Δ_{ij} x_j)^2 ≤ (∑_j Δ_{ij}) (∑_j Δ_{ij} x_j^2)
  have hrow : ∀ i : Fin 4,
      ((ΔMat b).mulVec x i) ^ 2 ≤ s0 * ∑ j : Fin 4, ΔMat b i j * (x j) ^ 2 := by
    intro i
    have hcs : (∑ j : Fin 4, ΔMat b i j * x j) ^ 2 ≤
        (∑ j : Fin 4, ΔMat b i j) * (∑ j : Fin 4, ΔMat b i j * (x j) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
        (fun j => Real.sqrt (ΔMat b i j)) (fun j => Real.sqrt (ΔMat b i j) * x j)
      have h1 : ∑ j : Fin 4, Real.sqrt (ΔMat b i j) * (Real.sqrt (ΔMat b i j) * x j) =
          ∑ j : Fin 4, ΔMat b i j * x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hΔ_nn i j)]
      have h2 : ∑ j : Fin 4, Real.sqrt (ΔMat b i j) ^ 2 = ∑ j : Fin 4, ΔMat b i j :=
        Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hΔ_nn i j)
      have h3 : ∑ j : Fin 4, (Real.sqrt (ΔMat b i j) * x j) ^ 2 =
          ∑ j : Fin 4, ΔMat b i j * (x j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (hΔ_nn i j)]
      rwa [h1, h2, h3] at h
    have hsum_nn : 0 ≤ ∑ j : Fin 4, ΔMat b i j * (x j) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hΔ_nn i j) (sq_nonneg _)
    calc ((ΔMat b).mulVec x i) ^ 2
        = (∑ j : Fin 4, ΔMat b i j * x j) ^ 2 := rfl
      _ ≤ (∑ j : Fin 4, ΔMat b i j) * (∑ j : Fin 4, ΔMat b i j * (x j) ^ 2) := hcs
      _ ≤ s0 * (∑ j : Fin 4, ΔMat b i j * (x j) ^ 2) :=
          mul_le_mul_of_nonneg_right (ΔMat_row_sum_le b hdiam i) hsum_nn
  have hnorm : ∀ y : Fin 4 → ℝ, normSq4 y = ∑ i : Fin 4, (y i) ^ 2 := by
    intro y; unfold normSq4 dot4; simp [Fin.sum_univ_four, sq]
  rw [hnorm, hnorm]
  calc ∑ i : Fin 4, ((ΔMat b).mulVec x i) ^ 2
      ≤ ∑ i : Fin 4, s0 * ∑ j : Fin 4, ΔMat b i j * (x j) ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = s0 * ∑ i : Fin 4, ∑ j : Fin 4, ΔMat b i j * (x j) ^ 2 := by rw [← Finset.mul_sum]
    _ = s0 * ∑ j : Fin 4, (∑ i : Fin 4, ΔMat b i j) * (x j) ^ 2 := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ ≤ s0 * ∑ j : Fin 4, s0 * (x j) ^ 2 := by
        gcongr with j _
        have hsym : ∑ i : Fin 4, ΔMat b i j = ∑ i : Fin 4, ΔMat b j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun (ΔMat_transpose b) j) i
        rw [hsym]
        exact ΔMat_row_sum_le b hdiam j
    _ = s0 ^ 2 * ∑ j : Fin 4, (x j) ^ 2 := by rw [← Finset.mul_sum]; ring

lemma normSq4_MMat_mulVec_le (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (x : Fin 4 → ℝ) :
    normSq4 ((MMat b).mulVec x) ≤ (deficitSum4 b) ^ 2 * normSq4 x := by
  unfold MMat
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  calc normSq4 (PMat.mulVec ((ΔMat b).mulVec (PMat.mulVec x)))
      ≤ normSq4 ((ΔMat b).mulVec (PMat.mulVec x)) := normSq4_PMat_mulVec_le _
    _ ≤ (deficitSum4 b) ^ 2 * normSq4 (PMat.mulVec x) := normSq4_ΔMat_mulVec_le b hdiam _
    _ ≤ (deficitSum4 b) ^ 2 * normSq4 x := by gcongr; exact normSq4_PMat_mulVec_le x

lemma normSq4_MMat_pow_mulVec_le (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (k : ℕ) (x : Fin 4 → ℝ) :
    normSq4 ((MMat b ^ k).mulVec x) ≤ (deficitSum4 b) ^ (2 * k) * normSq4 x := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc normSq4 ((MMat b).mulVec ((MMat b ^ n).mulVec x))
        ≤ (deficitSum4 b) ^ 2 * normSq4 ((MMat b ^ n).mulVec x) :=
          normSq4_MMat_mulVec_le b hdiam _
      _ ≤ (deficitSum4 b) ^ 2 * ((deficitSum4 b) ^ (2 * n) * normSq4 x) := by gcongr
      _ = (deficitSum4 b) ^ (2 * (n + 1)) * normSq4 x := by ring

/-- Popoviciu variance bound for `v = P Δ e`: `‖v‖² ≤ (s₀ / 4)²`. -/
lemma normSq4_vVec_le (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) :
    normSq4 (vVec b) ≤ (deficitSum4 b / 4) ^ 2 := by
  set s0 := deficitSum4 b
  set r : Fin 4 → ℝ := fun i => ∑ j : Fin 4, ΔMat b i j
  have hr_lo : ∀ i : Fin 4, 0 ≤ r i := fun i =>
    Finset.sum_nonneg fun j _ => ΔMat_nonneg b hdiam i j
  have hr_hi : ∀ i : Fin 4, r i ≤ s0 := ΔMat_row_sum_le b hdiam
  have hv_eq : ∀ i : Fin 4, vVec b i = (r i - (r 0 + r 1 + r 2 + r 3) / 4) / 4 := by
    intro i
    fin_cases i <;>
      (simp only [vVec, r, Matrix.mulVec, dotProduct, PMat, eVec, Fin.sum_univ_four]; norm_num; ring)
  have hpop : (r 0 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 +
      (r 1 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 +
      (r 2 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 +
      (r 3 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 ≤ s0 ^ 2 := by
    have hid : (r 0 - s0 / 2) ^ 2 + (r 1 - s0 / 2) ^ 2 + (r 2 - s0 / 2) ^ 2 + (r 3 - s0 / 2) ^ 2 -
        ((r 0 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 +
         (r 1 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 +
         (r 2 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 +
         (r 3 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2) =
        4 * ((r 0 + r 1 + r 2 + r 3) / 4 - s0 / 2) ^ 2 := by ring
    have hsq : ∀ i : Fin 4, (r i - s0 / 2) ^ 2 ≤ (s0 / 2) ^ 2 := by
      intro i
      nlinarith [hr_lo i, hr_hi i]
    nlinarith [hsq 0, hsq 1, hsq 2, hsq 3, sq_nonneg ((r 0 + r 1 + r 2 + r 3) / 4 - s0 / 2)]
  unfold normSq4 dot4
  rw [hv_eq 0, hv_eq 1, hv_eq 2, hv_eq 3]
  have hsq_eq : (r 0 - (r 0 + r 1 + r 2 + r 3) / 4) / 4 * ((r 0 - (r 0 + r 1 + r 2 + r 3) / 4) / 4) +
      (r 1 - (r 0 + r 1 + r 2 + r 3) / 4) / 4 * ((r 1 - (r 0 + r 1 + r 2 + r 3) / 4) / 4) +
      (r 2 - (r 0 + r 1 + r 2 + r 3) / 4) / 4 * ((r 2 - (r 0 + r 1 + r 2 + r 3) / 4) / 4) +
      (r 3 - (r 0 + r 1 + r 2 + r 3) / 4) / 4 * ((r 3 - (r 0 + r 1 + r 2 + r 3) / 4) / 4) =
      ((r 0 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 + (r 1 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 +
       (r 2 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2 + (r 3 - (r 0 + r 1 + r 2 + r 3) / 4) ^ 2) / 16 := by ring
  linarith

lemma abs_dot4_le_sqrt_mul_sqrt (x y : Fin 4 → ℝ) :
    |dot4 x y| ≤ Real.sqrt (normSq4 x) * Real.sqrt (normSq4 y) := by
  have hcs : (dot4 x y) ^ 2 ≤ normSq4 x * normSq4 y := by
    unfold normSq4 dot4
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
               sq_nonneg (x 0 * y 3 - x 3 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
               sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hnn : 0 ≤ Real.sqrt (normSq4 x) * Real.sqrt (normSq4 y) := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (normSq4_nonneg x)]
  exact Real.sqrt_le_sqrt hcs

lemma abs_dot4_MMat_pow_le (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (k : ℕ) (y x : Fin 4 → ℝ) :
    |dot4 y ((MMat b ^ k).mulVec x)| ≤
      Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (deficitSum4 b) ^ k := by
  have hs0 : 0 ≤ deficitSum4 b := deficitSum4_nonneg b hdiam
  have h1 := abs_dot4_le_sqrt_mul_sqrt y ((MMat b ^ k).mulVec x)
  have h2 : Real.sqrt (normSq4 ((MMat b ^ k).mulVec x)) ≤
      (deficitSum4 b) ^ k * Real.sqrt (normSq4 x) := by
    have hpow : (deficitSum4 b) ^ (2 * k) = ((deficitSum4 b) ^ k) ^ 2 := by ring
    calc Real.sqrt (normSq4 ((MMat b ^ k).mulVec x))
        ≤ Real.sqrt ((deficitSum4 b) ^ (2 * k) * normSq4 x) :=
          Real.sqrt_le_sqrt (normSq4_MMat_pow_mulVec_le b hdiam k x)
      _ = Real.sqrt (((deficitSum4 b) ^ k) ^ 2) * Real.sqrt (normSq4 x) := by
          rw [hpow, Real.sqrt_mul (sq_nonneg _)]
      _ = (deficitSum4 b) ^ k * Real.sqrt (normSq4 x) := by
          rw [Real.sqrt_sq (pow_nonneg hs0 k)]
  calc |dot4 y ((MMat b ^ k).mulVec x)|
      ≤ Real.sqrt (normSq4 y) * Real.sqrt (normSq4 ((MMat b ^ k).mulVec x)) := h1
    _ ≤ Real.sqrt (normSq4 y) * ((deficitSum4 b) ^ k * Real.sqrt (normSq4 x)) := by gcongr
    _ = Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (deficitSum4 b) ^ k := by ring

lemma abs_MMat_pow_entry_le (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (k : ℕ) (r c : Fin 4) :
    |(MMat b ^ k) r c| ≤ (deficitSum4 b) ^ k := by
  have h := abs_dot4_MMat_pow_le b hdiam k (Pi.single r 1) (Pi.single c 1)
  have hnr : normSq4 (Pi.single r (1 : ℝ)) = 1 := by
    fin_cases r <;> simp [normSq4, dot4, Pi.single_apply]
  have hnc : normSq4 (Pi.single c (1 : ℝ)) = 1 := by
    fin_cases c <;> simp [normSq4, dot4, Pi.single_apply]
  have hdot : dot4 (Pi.single r (1 : ℝ)) ((MMat b ^ k).mulVec (Pi.single c 1)) = (MMat b ^ k) r c := by
    fin_cases r <;> fin_cases c <;> simp [dot4, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.sum_univ_four]
  rw [hdot, hnr, hnc, Real.sqrt_one, mul_one, one_mul] at h
  exact h

/-- Power-series square root `A = (I + M)^{1/2} = ∑_{i=0}^∞ c_i M^i`. -/
def AMat (b : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r c => ∑' i : ℕ, cBinom i * (MMat b ^ i) r c

/-- Power-series inverse square root `A⁻¹ = (I + M)^{-1/2} = ∑_{i=0}^∞ d_i M^i`. -/
def AinvMat (b : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun r c => ∑' i : ℕ, dBinom i * (MMat b ^ i) r c

lemma summable_cBinom_MMat_entry (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) (r c : Fin 4) :
    Summable (fun i : ℕ => cBinom i * (MMat b ^ i) r c) := by
  refine Summable.of_norm_bounded (g := fun i => (deficitSum4 b) ^ i)
    (summable_geometric_of_lt_one (deficitSum4_nonneg b hdiam) hs0) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |cBinom i| * |(MMat b ^ i) r c|
      ≤ 1 * (deficitSum4 b) ^ i :=
        mul_le_mul (abs_cBinom_le_one i) (abs_MMat_pow_entry_le b hdiam i r c)
          (abs_nonneg _) zero_le_one
    _ = (deficitSum4 b) ^ i := one_mul _

lemma summable_dBinom_MMat_entry (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) (r c : Fin 4) :
    Summable (fun i : ℕ => dBinom i * (MMat b ^ i) r c) := by
  refine Summable.of_norm_bounded (g := fun i => (deficitSum4 b) ^ i)
    (summable_geometric_of_lt_one (deficitSum4_nonneg b hdiam) hs0) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |dBinom i| * |(MMat b ^ i) r c|
      ≤ 1 * (deficitSum4 b) ^ i :=
        mul_le_mul (abs_dBinom_le_one i) (abs_MMat_pow_entry_le b hdiam i r c)
          (abs_nonneg _) zero_le_one
    _ = (deficitSum4 b) ^ i := one_mul _

lemma AMat_transpose (b : Fin 4 → Fin 4 → ℝ) : (AMat b)ᵀ = AMat b := by
  ext r c
  simp only [Matrix.transpose_apply, AMat]
  congr 1; ext i
  have h := congr_fun (congr_fun (MMat_pow_transpose b i) r) c
  simp only [Matrix.transpose_apply] at h
  rw [h]

lemma AinvMat_transpose (b : Fin 4 → Fin 4 → ℝ) : (AinvMat b)ᵀ = AinvMat b := by
  ext r c
  simp only [Matrix.transpose_apply, AinvMat]
  congr 1; ext i
  have h := congr_fun (congr_fun (MMat_pow_transpose b i) r) c
  simp only [Matrix.transpose_apply] at h
  rw [h]

/-- Generic Cauchy-product multiplication of two entrywise power series in `M`. -/
lemma powerSeries_mul_eq (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1)
    (α β : ℕ → ℝ) (hα : ∀ i, |α i| ≤ 1) (hβ : ∀ i, |β i| ≤ 1) :
    (Matrix.of fun r c => ∑' i : ℕ, α i * (MMat b ^ i) r c) *
    (Matrix.of fun r c => ∑' i : ℕ, β i * (MMat b ^ i) r c) =
    Matrix.of fun r c => ∑' n : ℕ,
      (∑ k ∈ Finset.range (n + 1), α k * β (n - k)) * (MMat b ^ n) r c := by
  have hs_nn := deficitSum4_nonneg b hdiam
  have hsum_α : ∀ r k, Summable (fun i => ‖α i * (MMat b ^ i) r k‖) := fun r k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |α i| * |(MMat b ^ i) r k| ≤ 1 * (deficitSum4 b) ^ i :=
            mul_le_mul (hα i) (abs_MMat_pow_entry_le b hdiam i r k) (abs_nonneg _) zero_le_one
        _ = (deficitSum4 b) ^ i := one_mul _)
      (summable_geometric_of_lt_one hs_nn hs0)
  have hsum_β : ∀ k c, Summable (fun j => ‖β j * (MMat b ^ j) k c‖) := fun k c =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |β j| * |(MMat b ^ j) k c| ≤ 1 * (deficitSum4 b) ^ j :=
            mul_le_mul (hβ j) (abs_MMat_pow_entry_le b hdiam j k c) (abs_nonneg _) zero_le_one
        _ = (deficitSum4 b) ^ j := one_mul _)
      (summable_geometric_of_lt_one hs_nn hs0)
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hterm : ∀ k : Fin 4,
      (∑' i : ℕ, α i * (MMat b ^ i) r k) * (∑' j : ℕ, β j * (MMat b ^ j) k c) =
      ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n,
        (α p.1 * (MMat b ^ p.1) r k) * (β p.2 * (MMat b ^ p.2) k c) :=
    fun k => tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum_α r k) (hsum_β k c)
  simp_rw [hterm]
  have hsum_n : ∀ k : Fin 4, Summable (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n,
      (α p.1 * (MMat b ^ p.1) r k) * (β p.2 * (MMat b ^ p.2) k c)) := by
    intro k
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) + 1) * (deficitSum4 b) ^ n) ?_ fun n => ?_
    · have hgeom := summable_geometric_of_lt_one hs_nn hs0
      have h1 : Summable (fun n : ℕ => (n : ℝ) * (deficitSum4 b) ^ n) := by
        simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
          (by rw [Real.norm_eq_abs, abs_of_nonneg hs_nn]; exact hs0)
      have hadd := h1.add hgeom
      exact hadd.congr fun n => by ring
    · calc ‖∑ p ∈ Finset.antidiagonal n, (α p.1 * (MMat b ^ p.1) r k) * (β p.2 * (MMat b ^ p.2) k c)‖
          ≤ ∑ p ∈ Finset.antidiagonal n, ‖(α p.1 * (MMat b ^ p.1) r k) * (β p.2 * (MMat b ^ p.2) k c)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _p ∈ Finset.antidiagonal n, (deficitSum4 b) ^ n := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 : |α p.1| * |(MMat b ^ p.1) r k| ≤ (deficitSum4 b) ^ p.1 := by
              calc |α p.1| * |(MMat b ^ p.1) r k| ≤ 1 * (deficitSum4 b) ^ p.1 :=
                    mul_le_mul (hα p.1) (abs_MMat_pow_entry_le b hdiam p.1 r k) (abs_nonneg _) zero_le_one
                _ = (deficitSum4 b) ^ p.1 := one_mul _
            have h2 : |β p.2| * |(MMat b ^ p.2) k c| ≤ (deficitSum4 b) ^ p.2 := by
              calc |β p.2| * |(MMat b ^ p.2) k c| ≤ 1 * (deficitSum4 b) ^ p.2 :=
                    mul_le_mul (hβ p.2) (abs_MMat_pow_entry_le b hdiam p.2 k c) (abs_nonneg _) zero_le_one
                _ = (deficitSum4 b) ^ p.2 := one_mul _
            calc (|α p.1| * |(MMat b ^ p.1) r k|) * (|β p.2| * |(MMat b ^ p.2) k c|)
                ≤ (deficitSum4 b) ^ p.1 * (deficitSum4 b) ^ p.2 :=
                  mul_le_mul h1 h2 (by positivity) (pow_nonneg hs_nn _)
              _ = (deficitSum4 b) ^ (p.1 + p.2) := (pow_add _ _ _).symm
              _ = (deficitSum4 b) ^ n := by rw [Finset.mem_antidiagonal.mp hp]
        _ = ((n : ℝ) + 1) * (deficitSum4 b) ^ n := by
            rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; rfl
  rw [← Summable.tsum_finsetSum (fun k _ => hsum_n k)]
  congr 1; ext n
  have hant : ∀ k : Fin 4,
      ∑ p ∈ Finset.antidiagonal n, (α p.1 * (MMat b ^ p.1) r k) * (β p.2 * (MMat b ^ p.2) k c) =
      ∑ j ∈ Finset.range (n + 1), (α j * (MMat b ^ j) r k) * (β (n - j) * (MMat b ^ (n - j)) k c) :=
    fun k => Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a d => (α a * (MMat b ^ a) r k) * (β d * (MMat b ^ d) k c)) n
  rw [Finset.sum_congr rfl fun k _ => hant k, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : MMat b ^ j * MMat b ^ (n - j) = MMat b ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hj_le]
  have hentry : ∑ k : Fin 4, (MMat b ^ j) r k * (MMat b ^ (n - j)) k c = (MMat b ^ n) r c := by
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hpow r) c
  calc ∑ k : Fin 4, (α j * (MMat b ^ j) r k) * (β (n - j) * (MMat b ^ (n - j)) k c)
      = α j * β (n - j) * ∑ k : Fin 4, (MMat b ^ j) r k * (MMat b ^ (n - j)) k c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = α j * β (n - j) * (MMat b ^ n) r c := by rw [hentry]

lemma AMat_mul_AMat (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) :
    AMat b * AMat b = 1 + MMat b := by
  have h := powerSeries_mul_eq b hdiam hs0 cBinom cBinom abs_cBinom_le_one abs_cBinom_le_one
  change AMat b * AMat b = _ at h
  rw [h]
  ext r c
  simp only [Matrix.of_apply, Matrix.add_apply, cBinom_cauchy_sq]
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [pow_zero, pow_one]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2]

lemma AMat_mul_AinvMat (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) :
    AMat b * AinvMat b = 1 := by
  have h := powerSeries_mul_eq b hdiam hs0 cBinom dBinom abs_cBinom_le_one abs_dBinom_le_one
  change AMat b * AinvMat b = _ at h
  rw [h]
  ext r c
  simp only [Matrix.of_apply, cBinom_dBinom_cauchy]
  rw [tsum_eq_single 0]
  · simp [pow_zero]
  · intro n hn; simp [hn]

lemma AinvMat_mul_AMat (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) :
    AinvMat b * AMat b = 1 := by
  have h := congr_arg Matrix.transpose (AMat_mul_AinvMat b hdiam hs0)
  rw [Matrix.transpose_mul, AMat_transpose, AinvMat_transpose, Matrix.transpose_one] at h
  exact h

lemma AMat_comm_PMat (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) :
    AMat b * PMat = PMat * AMat b := by
  ext r c
  simp only [Matrix.mul_apply, AMat]
  have hL : ∀ k, Summable (fun i => cBinom i * (MMat b ^ i) r k * PMat k c) := fun k =>
    (summable_cBinom_MMat_entry b hdiam hs0 r k).mul_right _
  have hR : ∀ k, Summable (fun i => PMat r k * (cBinom i * (MMat b ^ i) k c)) := fun k =>
    (summable_cBinom_MMat_entry b hdiam hs0 k c).mul_left _
  simp_rw [← tsum_mul_right, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ => hL k), ← Summable.tsum_finsetSum (fun k _ => hR k)]
  congr 1; ext i
  have hc := congr_fun (congr_fun (MMat_pow_comm_PMat b i) r) c
  simp only [Matrix.mul_apply] at hc
  calc ∑ k : Fin 4, cBinom i * (MMat b ^ i) r k * PMat k c
      = cBinom i * ∑ k : Fin 4, (MMat b ^ i) r k * PMat k c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = cBinom i * ∑ k : Fin 4, PMat r k * (MMat b ^ i) k c := by rw [hc]
    _ = ∑ k : Fin 4, PMat r k * (cBinom i * (MMat b ^ i) k c) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

lemma AinvMat_comm_PMat (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) :
    AinvMat b * PMat = PMat * AinvMat b := by
  ext r c
  simp only [Matrix.mul_apply, AinvMat]
  have hL : ∀ k, Summable (fun i => dBinom i * (MMat b ^ i) r k * PMat k c) := fun k =>
    (summable_dBinom_MMat_entry b hdiam hs0 r k).mul_right _
  have hR : ∀ k, Summable (fun i => PMat r k * (dBinom i * (MMat b ^ i) k c)) := fun k =>
    (summable_dBinom_MMat_entry b hdiam hs0 k c).mul_left _
  simp_rw [← tsum_mul_right, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun k _ => hL k), ← Summable.tsum_finsetSum (fun k _ => hR k)]
  congr 1; ext i
  have hc := congr_fun (congr_fun (MMat_pow_comm_PMat b i) r) c
  simp only [Matrix.mul_apply] at hc
  calc ∑ k : Fin 4, dBinom i * (MMat b ^ i) r k * PMat k c
      = dBinom i * ∑ k : Fin 4, (MMat b ^ i) r k * PMat k c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = dBinom i * ∑ k : Fin 4, PMat r k * (MMat b ^ i) k c := by rw [hc]
    _ = ∑ k : Fin 4, PMat r k * (dBinom i * (MMat b ^ i) k c) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

lemma dot4_AMat_mulVec_tsum (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1)
    (y x : Fin 4 → ℝ) :
    dot4 y ((AMat b).mulVec x) = ∑' i : ℕ, cBinom i * dot4 y ((MMat b ^ i).mulVec x) := by
  have hdot : ∀ u v : Fin 4 → ℝ, dot4 u v = ∑ r : Fin 4, u r * v r := by
    intro u v; unfold dot4; simp [Fin.sum_univ_four]
  rw [hdot]
  have hterm : ∀ r : Fin 4, y r * (AMat b).mulVec x r =
      ∑' i : ℕ, ∑ c : Fin 4, y r * (cBinom i * (MMat b ^ i) r c * x c) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, AMat]
    have hsum_c : ∀ c : Fin 4, Summable (fun i => y r * (cBinom i * (MMat b ^ i) r c * x c)) :=
      fun c => ((summable_cBinom_MMat_entry b hdiam hs0 r c).mul_right (x c)).mul_left (y r)
    rw [Finset.mul_sum]
    simp_rw [← tsum_mul_right, ← tsum_mul_left]
    exact (Summable.tsum_finsetSum (fun c _ => hsum_c c)).symm
  simp_rw [hterm]
  have hsum_r : ∀ r : Fin 4, Summable (fun i => ∑ c : Fin 4, y r * (cBinom i * (MMat b ^ i) r c * x c)) :=
    fun r => summable_sum fun c _ =>
      ((summable_cBinom_MMat_entry b hdiam hs0 r c).mul_right (x c)).mul_left (y r)
  rw [← Summable.tsum_finsetSum (fun r _ => hsum_r r)]
  congr 1; ext i
  rw [hdot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma dot4_AinvMat_mulVec_tsum (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1)
    (y x : Fin 4 → ℝ) :
    dot4 y ((AinvMat b).mulVec x) = ∑' i : ℕ, dBinom i * dot4 y ((MMat b ^ i).mulVec x) := by
  have hdot : ∀ u v : Fin 4 → ℝ, dot4 u v = ∑ r : Fin 4, u r * v r := by
    intro u v; unfold dot4; simp [Fin.sum_univ_four]
  rw [hdot]
  have hterm : ∀ r : Fin 4, y r * (AinvMat b).mulVec x r =
      ∑' i : ℕ, ∑ c : Fin 4, y r * (dBinom i * (MMat b ^ i) r c * x c) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, AinvMat]
    have hsum_c : ∀ c : Fin 4, Summable (fun i => y r * (dBinom i * (MMat b ^ i) r c * x c)) :=
      fun c => ((summable_dBinom_MMat_entry b hdiam hs0 r c).mul_right (x c)).mul_left (y r)
    rw [Finset.mul_sum]
    simp_rw [← tsum_mul_right, ← tsum_mul_left]
    exact (Summable.tsum_finsetSum (fun c _ => hsum_c c)).symm
  simp_rw [hterm]
  have hsum_r : ∀ r : Fin 4, Summable (fun i => ∑ c : Fin 4, y r * (dBinom i * (MMat b ^ i) r c * x c)) :=
    fun r => summable_sum fun c _ =>
      ((summable_dBinom_MMat_entry b hdiam hs0 r c).mul_right (x c)).mul_left (y r)
  rw [← Summable.tsum_finsetSum (fun r _ => hsum_r r)]
  congr 1; ext i
  rw [hdot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

/-- Tail bound for `y^T A x` after degree 6 (first term of Xiang Eq. 3.5). -/
lemma dot4_AMat_tail6_bound (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) {s : ℝ} (hs0_le : deficitSum4 b ≤ s) (hs1 : s < 1)
    (y x : Fin 4 → ℝ) :
    |dot4 y ((AMat b).mulVec x) - ∑ i ∈ Finset.range 7, cBinom i * dot4 y ((MMat b ^ i).mulVec x)| ≤
      Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) *
        (1 - Real.sqrt (1 - s) - ∑ i ∈ Finset.range 6, |cBinom (i + 1)| * s ^ (i + 1)) := by
  have hs0_nn := deficitSum4_nonneg b hdiam
  have hs0_lt : deficitSum4 b < 1 := lt_of_le_of_lt hs0_le hs1
  have hs_nn : 0 ≤ s := le_trans hs0_nn hs0_le
  rw [dot4_AMat_mulVec_tsum b hdiam hs0_lt y x]
  have hsum_f : Summable (fun i : ℕ => cBinom i * dot4 y ((MMat b ^ i).mulVec x)) := by
    refine Summable.of_norm_bounded (g := fun i => Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * s ^ i)
      ((summable_geometric_of_lt_one hs_nn hs1).mul_left _) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |cBinom i| * |dot4 y ((MMat b ^ i).mulVec x)|
        ≤ 1 * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (deficitSum4 b) ^ i) :=
          mul_le_mul (abs_cBinom_le_one i) (abs_dot4_MMat_pow_le b hdiam i y x) (abs_nonneg _) zero_le_one
      _ ≤ Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * s ^ i := by
          rw [one_mul]; gcongr
  rw [← hsum_f.sum_add_tsum_nat_add 7, add_sub_cancel_left]
  have hsum_g : Summable (fun i : ℕ =>
      Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (|cBinom (i + 7)| * s ^ (i + 7))) := by
    have h1 : Summable (fun i : ℕ => |cBinom (i + 6 + 1)| * s ^ (i + 6 + 1)) :=
      ((hasSum_cBinom_neg s hs_nn hs1).summable).comp_injective (add_left_injective 6)
    have h2 : Summable (fun i : ℕ => |cBinom (i + 7)| * s ^ (i + 7)) :=
      h1.congr fun i => by rfl
    exact h2.mul_left _
  have hsum_f_shift : Summable (fun i : ℕ => ‖cBinom (i + 7) * dot4 y ((MMat b ^ (i + 7)).mulVec x)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hsum_g
    rw [Real.norm_eq_abs, abs_mul]
    calc |cBinom (i + 7)| * |dot4 y ((MMat b ^ (i + 7)).mulVec x)|
        ≤ |cBinom (i + 7)| * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (deficitSum4 b) ^ (i + 7)) := by
          gcongr; exact abs_dot4_MMat_pow_le b hdiam (i + 7) y x
      _ ≤ |cBinom (i + 7)| * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * s ^ (i + 7)) := by gcongr
      _ = Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (|cBinom (i + 7)| * s ^ (i + 7)) := by ring
  calc |∑' i : ℕ, cBinom (i + 7) * dot4 y ((MMat b ^ (i + 7)).mulVec x)|
      ≤ ∑' i : ℕ, ‖cBinom (i + 7) * dot4 y ((MMat b ^ (i + 7)).mulVec x)‖ :=
        norm_tsum_le_tsum_norm hsum_f_shift
    _ ≤ ∑' i : ℕ, Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (|cBinom (i + 7)| * s ^ (i + 7)) := by
        refine Summable.tsum_le_tsum (fun i => ?_) hsum_f_shift hsum_g
        rw [Real.norm_eq_abs, abs_mul]
        calc |cBinom (i + 7)| * |dot4 y ((MMat b ^ (i + 7)).mulVec x)|
            ≤ |cBinom (i + 7)| * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (deficitSum4 b) ^ (i + 7)) := by
              gcongr; exact abs_dot4_MMat_pow_le b hdiam (i + 7) y x
          _ ≤ |cBinom (i + 7)| * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * s ^ (i + 7)) := by gcongr
          _ = Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * (|cBinom (i + 7)| * s ^ (i + 7)) := by ring
    _ = Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) * ∑' i : ℕ, |cBinom (i + 7)| * s ^ (i + 7) := by
        rw [tsum_mul_left]
    _ = Real.sqrt (normSq4 y) * Real.sqrt (normSq4 x) *
          (1 - Real.sqrt (1 - s) - ∑ i ∈ Finset.range 6, |cBinom (i + 1)| * s ^ (i + 1)) := by
        rw [tsum_cBinom_tail6 s hs_nn hs1]

/-- Tail bound for `y^T A⁻¹ v` after degree 5 (second term of Xiang Eq. 3.5). -/
lemma dot4_AinvMat_vVec_tail6_bound (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) {s : ℝ} (hs0_le : deficitSum4 b ≤ s) (hs1 : s < 1)
    (y : Fin 4 → ℝ) :
    |dot4 y ((AinvMat b).mulVec (vVec b)) - ∑ i ∈ Finset.range 6, dBinom i * dot4 y ((MMat b ^ i).mulVec (vVec b))| ≤
      Real.sqrt (normSq4 y) * (s / 4) *
        ((Real.sqrt (1 - s))⁻¹ - ∑ i ∈ Finset.range 6, |dBinom i| * s ^ i) := by
  have hs0_nn := deficitSum4_nonneg b hdiam
  have hs0_lt : deficitSum4 b < 1 := lt_of_le_of_lt hs0_le hs1
  have hs_nn : 0 ≤ s := le_trans hs0_nn hs0_le
  have hv_norm : Real.sqrt (normSq4 (vVec b)) ≤ s / 4 := by
    calc Real.sqrt (normSq4 (vVec b))
        ≤ Real.sqrt ((deficitSum4 b / 4) ^ 2) := Real.sqrt_le_sqrt (normSq4_vVec_le b hdiam)
      _ = deficitSum4 b / 4 := Real.sqrt_sq (by linarith)
      _ ≤ s / 4 := by linarith
  rw [dot4_AinvMat_mulVec_tsum b hdiam hs0_lt y (vVec b)]
  have hsum_f : Summable (fun i : ℕ => dBinom i * dot4 y ((MMat b ^ i).mulVec (vVec b))) := by
    refine Summable.of_norm_bounded (g := fun i => Real.sqrt (normSq4 y) * (s / 4) * s ^ i)
      ((summable_geometric_of_lt_one hs_nn hs1).mul_left _) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |dBinom i| * |dot4 y ((MMat b ^ i).mulVec (vVec b))|
        ≤ 1 * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 (vVec b)) * (deficitSum4 b) ^ i) :=
          mul_le_mul (abs_dBinom_le_one i) (abs_dot4_MMat_pow_le b hdiam i y (vVec b)) (abs_nonneg _) zero_le_one
      _ ≤ Real.sqrt (normSq4 y) * (s / 4) * s ^ i := by
          rw [one_mul]; gcongr
  rw [← hsum_f.sum_add_tsum_nat_add 6, add_sub_cancel_left]
  have hsum_g : Summable (fun i : ℕ =>
      Real.sqrt (normSq4 y) * (s / 4) * (|dBinom (i + 6)| * s ^ (i + 6))) :=
    (((hasSum_dBinom_neg s hs_nn hs1).summable).comp_injective (add_left_injective 6)).mul_left _
  have hsum_f_shift : Summable (fun i : ℕ => ‖dBinom (i + 6) * dot4 y ((MMat b ^ (i + 6)).mulVec (vVec b))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hsum_g
    rw [Real.norm_eq_abs, abs_mul]
    calc |dBinom (i + 6)| * |dot4 y ((MMat b ^ (i + 6)).mulVec (vVec b))|
        ≤ |dBinom (i + 6)| * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 (vVec b)) * (deficitSum4 b) ^ (i + 6)) := by
          gcongr; exact abs_dot4_MMat_pow_le b hdiam (i + 6) y (vVec b)
      _ ≤ |dBinom (i + 6)| * (Real.sqrt (normSq4 y) * (s / 4) * s ^ (i + 6)) := by gcongr
      _ = Real.sqrt (normSq4 y) * (s / 4) * (|dBinom (i + 6)| * s ^ (i + 6)) := by ring
  calc |∑' i : ℕ, dBinom (i + 6) * dot4 y ((MMat b ^ (i + 6)).mulVec (vVec b))|
      ≤ ∑' i : ℕ, ‖dBinom (i + 6) * dot4 y ((MMat b ^ (i + 6)).mulVec (vVec b))‖ :=
        norm_tsum_le_tsum_norm hsum_f_shift
    _ ≤ ∑' i : ℕ, Real.sqrt (normSq4 y) * (s / 4) * (|dBinom (i + 6)| * s ^ (i + 6)) := by
        refine Summable.tsum_le_tsum (fun i => ?_) hsum_f_shift hsum_g
        rw [Real.norm_eq_abs, abs_mul]
        calc |dBinom (i + 6)| * |dot4 y ((MMat b ^ (i + 6)).mulVec (vVec b))|
            ≤ |dBinom (i + 6)| * (Real.sqrt (normSq4 y) * Real.sqrt (normSq4 (vVec b)) * (deficitSum4 b) ^ (i + 6)) := by
              gcongr; exact abs_dot4_MMat_pow_le b hdiam (i + 6) y (vVec b)
          _ ≤ |dBinom (i + 6)| * (Real.sqrt (normSq4 y) * (s / 4) * s ^ (i + 6)) := by gcongr
          _ = Real.sqrt (normSq4 y) * (s / 4) * (|dBinom (i + 6)| * s ^ (i + 6)) := by ring
    _ = Real.sqrt (normSq4 y) * (s / 4) * ∑' i : ℕ, |dBinom (i + 6)| * s ^ (i + 6) := by
        rw [tsum_mul_left]
    _ = Real.sqrt (normSq4 y) * (s / 4) *
          ((Real.sqrt (1 - s))⁻¹ - ∑ i ∈ Finset.range 6, |dBinom i| * s ^ i) := by
        rw [tsum_dBinom_tail6 s hs_nn hs1]

/-! ==========================================================================
    PART 3: Polar Representation & Explicit 4D Linear Isometry (`exists_polar_frame`)
    ========================================================================== -/

/-- Polar-frame horizontal column `B_i = (A P e_i + A⁻¹ v) / √2 ∈ 1^⊥ ⊂ ℝ⁴`. -/
def BCol (b : Fin 4 → Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  (1 / Real.sqrt 2) • ((AMat b).mulVec (PMat.mulVec (Pi.single i 1)) +
    (AinvMat b).mulVec (vVec b))

lemma normSq4_eq_zero_iff (x : Fin 4 → ℝ) : normSq4 x = 0 ↔ x = 0 := by
  have h : normSq4 x = distSq4 x 0 := by
    unfold normSq4 dot4 distSq4; simp; ring
  rw [h, distSq4_eq_zero_iff]

lemma BCol_sum_zero (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (hs0 : deficitSum4 b < 1) (i : Fin 4) :
    BCol b i 0 + BCol b i 1 + BCol b i 2 + BCol b i 3 = 0 := by
  have hP : PMat.mulVec (BCol b i) = BCol b i := by
    unfold BCol vVec
    rw [Matrix.mulVec_smul, Matrix.mulVec_add]
    have h1 : PMat.mulVec ((AMat b).mulVec (PMat.mulVec (Pi.single i 1))) =
        (AMat b).mulVec (PMat.mulVec (Pi.single i 1)) := by
      rw [Matrix.mulVec_mulVec, ← AMat_comm_PMat b hdiam hs0, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, PMat_mul_self, ← Matrix.mulVec_mulVec]
    have h2 : PMat.mulVec ((AinvMat b).mulVec (PMat.mulVec ((ΔMat b).mulVec eVec))) =
        (AinvMat b).mulVec (PMat.mulVec ((ΔMat b).mulVec eVec)) := by
      rw [Matrix.mulVec_mulVec, ← AinvMat_comm_PMat b hdiam hs0, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, PMat_mul_self, ← Matrix.mulVec_mulVec]
    rw [h1, h2]
  rw [← hP]
  exact PMat_mulVec_sum_zero _

/-- Polar representation formula (Xiang Eq. 3.1):
for any weight vector `w` with `∑ w_i = 1`, `√2 (B w) = A P w + A⁻¹ v`. -/
lemma sqrt2_smul_BCol_comb (b : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ)
    (hw : w 0 + w 1 + w 2 + w 3 = 1) :
    Real.sqrt 2 • (∑ i : Fin 4, w i • BCol b i) =
      (AMat b).mulVec (PMat.mulVec w) + (AinvMat b).mulVec (vVec b) := by
  have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hw_eq : ∑ i : Fin 4, w i • Pi.single i (1 : ℝ) = w := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_four, Pi.single_apply]
  have hlin : ∑ i : Fin 4, w i • ((AMat b).mulVec (PMat.mulVec (Pi.single i 1))) =
      (AMat b).mulVec (PMat.mulVec w) := by
    conv_rhs => rw [← hw_eq]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hsum_w : ∑ i : Fin 4, w i = 1 := by simpa [Fin.sum_univ_four] using hw
  calc Real.sqrt 2 • (∑ i : Fin 4, w i • BCol b i)
      = ∑ i : Fin 4, w i • (Real.sqrt 2 • BCol b i) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    _ = ∑ i : Fin 4, w i • ((AMat b).mulVec (PMat.mulVec (Pi.single i 1)) +
          (AinvMat b).mulVec (vVec b)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        unfold BCol
        rw [smul_smul, mul_one_div_cancel hsq2, one_smul]
    _ = (∑ i : Fin 4, w i • (AMat b).mulVec (PMat.mulVec (Pi.single i 1))) +
          (∑ i : Fin 4, w i • (AinvMat b).mulVec (vVec b)) := by
        simp only [smul_add, Finset.sum_add_distrib]
    _ = (AMat b).mulVec (PMat.mulVec w) + (AinvMat b).mulVec (vVec b) := by
        rw [hlin, ← Finset.sum_smul, hsum_w, one_smul]

lemma BCol_sub_mean (b : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    BCol b i - (∑ j : Fin 4, eVec j • BCol b j) =
      (1 / Real.sqrt 2) • (AMat b).mulVec (PMat.mulVec (Pi.single i 1)) := by
  have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hmean := sqrt2_smul_BCol_comb b eVec (by simp [eVec]; norm_num)
  rw [PMat_mulVec_eVec, Matrix.mulVec_zero, zero_add] at hmean
  have hmean' : ∑ j : Fin 4, eVec j • BCol b j =
      (1 / Real.sqrt 2) • (AinvMat b).mulVec (vVec b) := by
    rw [← hmean, smul_smul, one_div_mul_cancel hsq2, one_smul]
  rw [hmean']
  unfold BCol
  rw [smul_add, add_sub_cancel_right]

/-- Exact Gram matrix identity `dot4 (BCol b i) (BCol b j) = dot4 (b i) (b j)`. -/
lemma dot4_BCol_eq (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1)
    (hs0 : deficitSum4 b < 1) :
    ∀ i j : Fin 4, dot4 (BCol b i) (BCol b j) = dot4 (b i) (b j) := by
  let bMean : Fin 4 → ℝ := ∑ k : Fin 4, eVec k • b k
  let BMean : Fin 4 → ℝ := ∑ k : Fin 4, eVec k • BCol b k
  have hsq2_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]
  -- Step 1: Gram matrix of `b` is G_{ij} = (S - 1/2) + (1/2)(δ_{ij} + Δ_{ij})
  have hG : ∀ i j : Fin 4, dot4 (b i) (b j) =
      (S - 1 / 2) + (1 / 2) * ((if i = j then (1 : ℝ) else 0) + ΔMat b i j) := by
    intro i j
    by_cases h : i = j
    · subst h
      have hn := hnorm i
      unfold normSq4 at hn
      simp [ΔMat, hn]
    · have hd : distSq4 (b i) (b j) = normSq4 (b i) + normSq4 (b j) - 2 * dot4 (b i) (b j) := by
        unfold distSq4 normSq4 dot4; ring
      rw [hnorm i, hnorm j] at hd
      simp only [ΔMat, h, ↓reduceIte]
      linarith
  -- Step 2: Centered inner products match: (B_i - BMean) · (B_j - BMean) = (b_i - bMean) · (b_j - bMean)
  have hcent : ∀ i j : Fin 4,
      dot4 (BCol b i - BMean) (BCol b j - BMean) = dot4 (b i - bMean) (b j - bMean) := by
    intro i j
    rw [BCol_sub_mean b i, BCol_sub_mean b j, dot4_smul_left, dot4_smul_right]
    rw [← mul_assoc, hsq2_sq]
    rw [dot4_mulVec_transpose, AMat_transpose, Matrix.mulVec_mulVec, AMat_mul_AMat b hdiam hs0]
    rw [dot4_mulVec_transpose, PMat_transpose, Matrix.mulVec_mulVec]
    have hPMP : PMat * (1 + MMat b) * PMat = PMat + PMat * ΔMat b * PMat := by
      rw [mul_add, mul_one, add_mul, PMat_mul_self, PMat_mul_MMat, MMat_mul_PMat]; rfl
    rw [Matrix.mulVec_mulVec, hPMP]
    -- Expand both sides in terms of `G` and `ΔMat b`
    have hL : dot4 ((PMat + PMat * ΔMat b * PMat).mulVec (Pi.single i 1)) (Pi.single j 1) =
        (PMat + PMat * ΔMat b * PMat) j i := by
      fin_cases i <;> fin_cases j <;>
        simp [dot4, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.sum_univ_four]
    have hL_sym : (PMat + PMat * ΔMat b * PMat) j i = (PMat + PMat * ΔMat b * PMat) i j := by
      have htr : (PMat + PMat * ΔMat b * PMat)ᵀ = PMat + PMat * ΔMat b * PMat := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
            PMat_transpose, ΔMat_transpose, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun htr i) j
    rw [hL, hL_sym]
    have hR : dot4 (b i - bMean) (b j - bMean) =
        ∑ r : Fin 4, ∑ c : Fin 4, PMat i r * dot4 (b r) (b c) * PMat c j := by
      have hsub : ∀ k : Fin 4, b k - bMean = ∑ r : Fin 4, PMat k r • b r := by
        intro k; ext t
        fin_cases k <;>
          (simp only [bMean, PMat, eVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Fin.sum_univ_four]; norm_num; ring)
      rw [hsub i, hsub j]
      have hdot_sum : ∀ (u v : Fin 4 → Fin 4 → ℝ),
          dot4 (∑ r : Fin 4, u r) (∑ c : Fin 4, v c) = ∑ r : Fin 4, ∑ c : Fin 4, dot4 (u r) (v c) := by
        intro u v; unfold dot4
        simp only [Finset.sum_apply, Fin.sum_univ_four]; ring
      rw [hdot_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [dot4_smul_left, dot4_smul_right]
      have hPsym : PMat j c = PMat c j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun PMat_transpose c) j
      rw [hPsym]; ring
    rw [hR]
    simp_rw [hG]
    have hPsum' : ∀ k : Fin 4, ∑ c : Fin 4, PMat c k = 0 := by
      intro k; fin_cases k <;> simp [PMat]; all_goals norm_num
    have hconst : ∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (S - 1 / 2) * PMat c j = 0 := by
      have : ∀ r : Fin 4, ∑ c : Fin 4, PMat i r * (S - 1 / 2) * PMat c j =
          PMat i r * (S - 1 / 2) * ∑ c : Fin 4, PMat c j := fun r => by rw [Finset.mul_sum]
      simp_rw [this, hPsum' j, mul_zero, Finset.sum_const_zero]
    have hsplit : ∑ r : Fin 4, ∑ c : Fin 4,
        PMat i r * ((S - 1 / 2) + 1 / 2 * ((if r = c then (1 : ℝ) else 0) + ΔMat b r c)) * PMat c j =
        (∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (S - 1 / 2) * PMat c j) +
        (1 / 2) * ((∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (if r = c then (1 : ℝ) else 0) * PMat c j) +
                   (∑ r : Fin 4, ∑ c : Fin 4, PMat i r * ΔMat b r c * PMat c j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, hconst, zero_add]
    congr 1
    simp only [Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · have hId : ∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (if r = c then (1 : ℝ) else 0) * PMat c j =
          (PMat * PMat) i j := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro c _ hcr; simp [Ne.symm hcr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hId, PMat_mul_self]
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
  -- Step 3: Cross inner products match: (B_i - BMean) · BMean = (b_i - bMean) · bMean
  have hcross : ∀ i : Fin 4,
      dot4 (BCol b i - BMean) BMean = dot4 (b i - bMean) bMean := by
    intro i
    have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hBM : BMean = (1 / Real.sqrt 2) • (AinvMat b).mulVec (vVec b) := by
      have hmean := sqrt2_smul_BCol_comb b eVec (by simp [eVec]; norm_num)
      rw [PMat_mulVec_eVec, Matrix.mulVec_zero, zero_add] at hmean
      change ∑ k : Fin 4, eVec k • BCol b k = _
      rw [← hmean, smul_smul, one_div_mul_cancel hsq2, one_smul]
    rw [BCol_sub_mean b i, hBM, dot4_smul_left, dot4_smul_right, ← mul_assoc, hsq2_sq]
    rw [dot4_mulVec_transpose, AinvMat_transpose, Matrix.mulVec_mulVec, AinvMat_mul_AMat b hdiam hs0]
    rw [Matrix.one_mulVec]
    have hcomm_d : ∀ u v : Fin 4 → ℝ, dot4 u v = dot4 v u := fun u v => by unfold dot4; ring
    rw [hcomm_d, dot4_mulVec_transpose, PMat_transpose]
    unfold vVec
    rw [Matrix.mulVec_mulVec, PMat_mul_self, hcomm_d]
    have hL : dot4 (Pi.single i (1 : ℝ)) (PMat.mulVec ((ΔMat b).mulVec eVec)) =
        ∑ r : Fin 4, ∑ c : Fin 4, PMat i r * ΔMat b r c * eVec c := by
      have h1 : dot4 (Pi.single i (1 : ℝ)) (PMat.mulVec ((ΔMat b).mulVec eVec)) =
          PMat.mulVec ((ΔMat b).mulVec eVec) i := by
        fin_cases i <;> simp [dot4, Pi.single_apply]
      rw [h1]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hL]
    have hR : dot4 (b i - bMean) bMean =
        ∑ r : Fin 4, ∑ c : Fin 4, PMat i r * dot4 (b r) (b c) * eVec c := by
      have hsub : b i - bMean = ∑ r : Fin 4, PMat i r • b r := by
        ext t; fin_cases i <;>
          (simp only [bMean, PMat, eVec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Fin.sum_univ_four]; norm_num; ring)
      rw [hsub]
      have hdot_sum : ∀ (u v : Fin 4 → Fin 4 → ℝ),
          dot4 (∑ r : Fin 4, u r) (∑ c : Fin 4, v c) = ∑ r : Fin 4, ∑ c : Fin 4, dot4 (u r) (v c) := by
        intro u v; unfold dot4
        simp only [Finset.sum_apply, Fin.sum_univ_four]; ring
      change dot4 (∑ r : Fin 4, PMat i r • b r) (∑ c : Fin 4, eVec c • b c) = _
      rw [hdot_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [dot4_smul_left, dot4_smul_right]; ring
    rw [hR]
    simp_rw [hG]
    have hPsum : ∑ r : Fin 4, PMat i r = 0 := by
      fin_cases i <;> simp [PMat]; all_goals norm_num
    have hconst : ∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (S - 1 / 2) * eVec c = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      calc ∑ r : Fin 4, PMat i r * (S - 1 / 2) * eVec c
          = (∑ r : Fin 4, PMat i r) * ((S - 1 / 2) * eVec c) := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hPsum, zero_mul]
    have hdiag : ∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (if r = c then (1 : ℝ) else 0) * eVec c = 0 := by
      have : ∀ r : Fin 4, ∑ c : Fin 4, PMat i r * (if r = c then (1 : ℝ) else 0) * eVec c =
          PMat i r * (1 / 4) := fun r => by
        rw [Finset.sum_eq_single r]
        · simp [eVec]
        · intro c _ hcr; simp [Ne.symm hcr]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      simp_rw [this, ← Finset.sum_mul, hPsum, zero_mul]
    have hsplit : ∑ r : Fin 4, ∑ c : Fin 4,
        PMat i r * ((S - 1 / 2) + 1 / 2 * ((if r = c then (1 : ℝ) else 0) + ΔMat b r c)) * eVec c =
        (∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (S - 1 / 2) * eVec c) +
        (1 / 2) * (∑ r : Fin 4, ∑ c : Fin 4, PMat i r * (if r = c then (1 : ℝ) else 0) * eVec c) +
        (1 / 2) * (∑ r : Fin 4, ∑ c : Fin 4, PMat i r * ΔMat b r c * eVec c) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, hconst, hdiag, zero_add, mul_zero, zero_add]
  -- Step 4: ∑ α_k B_k = 0 (since it lies in 1^⊥ and is orthogonal to all B_i - BMean)
  have hsum_α : ∑ k : Fin 4, α k = 1 := by simpa [Fin.sum_univ_four] using hsum
  have hzero_vec : ∑ k : Fin 4, α k • b k = 0 := by
    ext c; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four] using hzero c
  have hBzero : ∑ k : Fin 4, α k • BCol b k = 0 := by
    set Z : Fin 4 → ℝ := ∑ k : Fin 4, α k • BCol b k
    have hZ_sum : Z 0 + Z 1 + Z 2 + Z 3 = 0 := by
      have hZ_i := fun k => BCol_sum_zero b hdiam hs0 k
      have hZ_app : ∀ t : Fin 4, Z t = α 0 * BCol b 0 t + α 1 * BCol b 1 t + α 2 * BCol b 2 t + α 3 * BCol b 3 t := by
        intro t; simp [Z, Fin.sum_univ_four]
      rw [hZ_app 0, hZ_app 1, hZ_app 2, hZ_app 3]
      linear_combination α 0 * hZ_i 0 + α 1 * hZ_i 1 + α 2 * hZ_i 2 + α 3 * hZ_i 3
    have hZ_orth : ∀ i : Fin 4, dot4 (BCol b i - BMean) Z = 0 := by
      intro i
      have h1 : Z = (∑ k : Fin 4, α k • (BCol b k - BMean)) + BMean := by
        simp only [Z, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_α, one_smul, sub_add_cancel]
      have h2 : (0 : Fin 4 → ℝ) = (∑ k : Fin 4, α k • (b k - bMean)) + bMean := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_α, one_smul, sub_add_cancel, hzero_vec]
      have hdot_add : ∀ u v w : Fin 4 → ℝ, dot4 u (v + w) = dot4 u v + dot4 u w := by
        intro u v w; unfold dot4; simp [Pi.add_apply]; ring
      have hdot_sum_r : ∀ (u : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ),
          dot4 u (∑ k : Fin 4, f k) = ∑ k : Fin 4, dot4 u (f k) := by
        intro u f; unfold dot4; simp [Finset.sum_apply, Fin.sum_univ_four]; ring
      rw [h1, hdot_add, hdot_sum_r]
      have h3 : dot4 (b i - bMean) ((∑ k : Fin 4, α k • (b k - bMean)) + bMean) = 0 := by
        rw [← h2]; unfold dot4; simp
      rw [hdot_add, hdot_sum_r] at h3
      have heq_sum : ∑ k : Fin 4, dot4 (BCol b i - BMean) (α k • (BCol b k - BMean)) =
          ∑ k : Fin 4, dot4 (b i - bMean) (α k • (b k - bMean)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dot4_smul_right, dot4_smul_right, hcent i k]
      rw [heq_sum, hcross i, h3]
    -- Since Z ∈ 1^⊥, Z = P A (A⁻¹ Z), so ‖Z‖² = dot4 (A⁻¹ Z) (A P Z) = ∑ (A⁻¹ Z)_i * √2 * dot4 (B_i - BMean) Z = 0
    set y := (AinvMat b).mulVec Z
    have hnormZ : normSq4 Z = 0 := by
      have hPZ : PMat.mulVec Z = Z := PMat_mulVec_of_sum_zero Z hZ_sum
      have hZ_eq : Z = (AMat b).mulVec (PMat.mulVec y) := by
        simp only [y]
        rw [Matrix.mulVec_mulVec, AMat_comm_PMat b hdiam hs0, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, AMat_mul_AinvMat b hdiam hs0, Matrix.mul_one, hPZ]
      have hAPy : (AMat b).mulVec (PMat.mulVec y) =
          Real.sqrt 2 • ∑ i : Fin 4, y i • (BCol b i - BMean) := by
        have hy_eq : ∑ i : Fin 4, y i • Pi.single i (1 : ℝ) = y := by
          ext j; fin_cases j <;> simp [Pi.single_apply]
        have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        conv_lhs => rw [← hy_eq]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [BCol_sub_mean b i, smul_comm (Real.sqrt 2) (y i),
            smul_smul (Real.sqrt 2) (1 / Real.sqrt 2), mul_one_div_cancel hsq2, one_smul]
      unfold normSq4
      conv_lhs => arg 1; rw [hZ_eq, hAPy]
      rw [dot4_smul_left]
      have hdot_sum_l : ∀ (f : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ),
          dot4 (∑ i : Fin 4, f i) v = ∑ i : Fin 4, dot4 (f i) v := by
        intro f v; unfold dot4; simp [Finset.sum_apply, Fin.sum_univ_four]; ring
      rw [hdot_sum_l]
      have h0 : ∑ i : Fin 4, dot4 (y i • (BCol b i - BMean)) Z = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [dot4_smul_left, hZ_orth i, mul_zero]
      rw [h0, mul_zero]
    exact (normSq4_eq_zero_iff Z).mp hnormZ
  -- Step 5: Match ‖BMean‖² = ‖bMean‖²
  have hmean_norm : dot4 BMean BMean = dot4 bMean bMean := by
    have hBMean_eq : BMean = -(∑ k : Fin 4, α k • (BCol b k - BMean)) := by
      have hsub : ∑ k : Fin 4, α k • (BCol b k - BMean) = (∑ k : Fin 4, α k • BCol b k) - BMean := by
        calc ∑ k : Fin 4, α k • (BCol b k - BMean)
            = ∑ k : Fin 4, (α k • BCol b k - α k • BMean) :=
              Finset.sum_congr rfl fun k _ => smul_sub _ _ _
          _ = (∑ k : Fin 4, α k • BCol b k) - ∑ k : Fin 4, α k • BMean := by rw [Finset.sum_sub_distrib]
          _ = (∑ k : Fin 4, α k • BCol b k) - (∑ k : Fin 4, α k) • BMean := by rw [← Finset.sum_smul]
          _ = (∑ k : Fin 4, α k • BCol b k) - BMean := by rw [hsum_α, one_smul]
      rw [hsub, hBzero, zero_sub, neg_neg]
    have hbMean_eq : bMean = -(∑ k : Fin 4, α k • (b k - bMean)) := by
      have hsub : ∑ k : Fin 4, α k • (b k - bMean) = (∑ k : Fin 4, α k • b k) - bMean := by
        calc ∑ k : Fin 4, α k • (b k - bMean)
            = ∑ k : Fin 4, (α k • b k - α k • bMean) :=
              Finset.sum_congr rfl fun k _ => smul_sub _ _ _
          _ = (∑ k : Fin 4, α k • b k) - ∑ k : Fin 4, α k • bMean := by rw [Finset.sum_sub_distrib]
          _ = (∑ k : Fin 4, α k • b k) - (∑ k : Fin 4, α k) • bMean := by rw [← Finset.sum_smul]
          _ = (∑ k : Fin 4, α k • b k) - bMean := by rw [hsum_α, one_smul]
      rw [hsub, hzero_vec, zero_sub, neg_neg]
    have hdot_neg_l : ∀ u v : Fin 4 → ℝ, dot4 (-u) v = -dot4 u v := by
      intro u v; unfold dot4; simp [Pi.neg_apply]; ring
    have hdot_sum_l : ∀ (f : Fin 4 → Fin 4 → ℝ) (v : Fin 4 → ℝ),
        dot4 (∑ k : Fin 4, f k) v = ∑ k : Fin 4, dot4 (f k) v := by
      intro f v; unfold dot4; simp [Finset.sum_apply, Fin.sum_univ_four]; ring
    conv_lhs => arg 1; rw [hBMean_eq]
    conv_rhs => arg 1; rw [hbMean_eq]
    rw [hdot_neg_l, hdot_neg_l, hdot_sum_l, hdot_sum_l]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    rw [dot4_smul_left, dot4_smul_left, hcross k]
  -- Step 6: Combine Steps 2, 3, 5 to get dot4 (BCol b i) (BCol b j) = dot4 (b i) (b j)
  intro i j
  have hexp : ∀ u v m : Fin 4 → ℝ,
      dot4 u v = dot4 (u - m) (v - m) + dot4 (u - m) m + dot4 (v - m) m + dot4 m m := by
    intro u v m; unfold dot4; simp [Pi.sub_apply]; ring
  rw [hexp (BCol b i) (BCol b j) BMean, hexp (b i) (b j) bMean,
      hcent i j, hcross i, hcross j, hmean_norm]

/-- 4D cross product of three vectors in `ℝ⁴`. -/
def cross3R (u v w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let d3 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :=
    a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)
  ![ d3 (u 1) (u 2) (u 3) (v 1) (v 2) (v 3) (w 1) (w 2) (w 3),
    -d3 (u 0) (u 2) (u 3) (v 0) (v 2) (v 3) (w 0) (w 2) (w 3),
     d3 (u 0) (u 1) (u 3) (v 0) (v 1) (v 3) (w 0) (w 1) (w 3),
    -d3 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)]

lemma dot4_cross3R_orth (u v w : Fin 4 → ℝ) :
    dot4 (cross3R u v w) u = 0 ∧ dot4 (cross3R u v w) v = 0 ∧ dot4 (cross3R u v w) w = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold dot4 cross3R; simp; ring)

/-- Lagrange / Cauchy-Binet identity in `ℝ⁴`: `‖cross3R u v w‖² = det(Gram(u, v, w))`. -/
lemma normSq4_cross3R_eq_gram_det (u v w : Fin 4 → ℝ) :
    normSq4 (cross3R u v w) =
      dot4 u u * (dot4 v v * dot4 w w - dot4 v w * dot4 v w) -
      dot4 u v * (dot4 u v * dot4 w w - dot4 v w * dot4 u w) +
      dot4 u w * (dot4 u v * dot4 v w - dot4 v v * dot4 u w) := by
  unfold normSq4 dot4 cross3R
  simp
  ring

/-- **Existence of Polar-Frame Linear Isometry (`exists_polar_frame`):**
Given 4 anchor points `b : Fin 4 → Fin 4 → ℝ` on `S³(√S)` with `0 ∈ conv(b)` and `s₀ < 1`,
there exists a bijection `Φ : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ)` preserving `distSq4` and `normSq4`
such that `Φ (b i) = iso4 (BCol b i) 0` for all `i : Fin 4`. -/
theorem exists_polar_frame
    (b : Fin 4 → Fin 4 → ℝ) (α : Fin 4 → ℝ) (S : ℝ)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ c : Fin 4, α 0 * b 0 c + α 1 * b 1 c + α 2 * b 2 c + α 3 * b 3 c = 0)
    (hnorm : ∀ i : Fin 4, normSq4 (b i) = S)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1)
    (hs0 : deficitSum4 b < 1) :
    ∃ Φ : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ),
      (∀ p q, distSq4 (Φ p) (Φ q) = distSq4 p q) ∧
      (∀ p, normSq4 (Φ p) = normSq4 p) ∧
      (∀ i : Fin 4, Φ (b i) = iso4 (BCol b i) 0) := by
  have hgram := dot4_BCol_eq b α S hsum hzero hnorm hdiam hs0
  let B' : Fin 4 → Fin 4 → ℝ := fun i => iso4 (BCol b i) 0
  have hB'_dot : ∀ i j : Fin 4, dot4 (B' i) (B' j) = dot4 (b i) (b j) := by
    intro i j
    have hpol : ∀ u v : Fin 4 → ℝ, 2 * dot4 u v = normSq4 u + normSq4 v - distSq4 u v := by
      intro u v; unfold normSq4 dot4 distSq4; ring
    have hi := BCol_sum_zero b hdiam hs0 i
    have hj := BCol_sum_zero b hdiam hs0 j
    have hn_i : normSq4 (B' i) = normSq4 (BCol b i) := by
      dsimp only [B']; rw [normSq4_iso4 (BCol b i) 0 hi]; ring
    have hn_j : normSq4 (B' j) = normSq4 (BCol b j) := by
      dsimp only [B']; rw [normSq4_iso4 (BCol b j) 0 hj]; ring
    have hd_ij : distSq4 (B' i) (B' j) = distSq4 (BCol b i) (BCol b j) := by
      dsimp only [B']; rw [distSq4_iso4 (BCol b i) (BCol b j) 0 0 hi hj]; ring
    have h1 := hpol (B' i) (B' j)
    have h2 := hpol (BCol b i) (BCol b j)
    linarith [hgram i j]
  let u1 := b 1 - b 0; let u2 := b 2 - b 0; let u3 := b 3 - b 0
  let w1 := B' 1 - B' 0; let w2 := B' 2 - B' 0; let w3 := B' 3 - B' 0
  have huw_dot : ∀ i j : Fin 4, dot4 (b i - b 0) (b j - b 0) = dot4 (B' i - B' 0) (B' j - B' 0) := by
    intro i j
    have hexp : ∀ x y z : Fin 4 → ℝ, dot4 (x - z) (y - z) = dot4 x y - dot4 x z - dot4 z y + dot4 z z := by
      intro x y z; unfold dot4; simp [Pi.sub_apply]; ring
    rw [hexp, hexp, hB'_dot i j, hB'_dot i 0, hB'_dot 0 j, hB'_dot 0 0]
  -- Check that `n_raw = cross3R u1 u2 u3` is nonzero (by matching Gram determinant with `w1, w2, w3`)
  let n_raw := cross3R u1 u2 u3
  have hn_pos : 0 < normSq4 n_raw := by
    have hdet_eq : normSq4 n_raw = normSq4 (cross3R w1 w2 w3) := by
      rw [normSq4_cross3R_eq_gram_det, normSq4_cross3R_eq_gram_det]
      simp only [u1, u2, u3, w1, w2, w3, huw_dot]
    rw [hdet_eq]
    -- `w1, w2, w3` have 4th coordinate 0, so `cross3R w1 w2 w3` is `(0, 0, 0, -det3(w1, w2, w3))`.
    -- Even better: `w1, w2, w3` span `ℝ³ × {0}`, so `cross3R w1 w2 w3 = 0` would imply `w1, w2, w3` linearly dependent!
    by_contra hle
    push_neg at hle
    have h0 : normSq4 (cross3R w1 w2 w3) = 0 := le_antisymm hle (normSq4_nonneg _)
    have hcw0 : cross3R w1 w2 w3 = 0 := (normSq4_eq_zero_iff _).mp h0
    -- Show w1, w2, w3 are linearly independent: any `c1 w1 + c2 w2 + c3 w3 = 0` implies `c1 = c2 = c3 = 0`
    have hli : ∀ c1 c2 c3 : ℝ, c1 • w1 + c2 • w2 + c3 • w3 = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
      intro c1 c2 c3 hc
      have hB_diff : ∀ k : Fin 4, BCol b k - BCol b 0 =
          (1 / Real.sqrt 2) • (AMat b).mulVec (PMat.mulVec (Pi.single k 1 - Pi.single 0 1)) := by
        intro k
        unfold BCol
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, smul_add, smul_add]
        ext t; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
      let z : Fin 4 → ℝ := c1 • (Pi.single 1 1 - Pi.single 0 1) +
        c2 • (Pi.single 2 1 - Pi.single 0 1) + c3 • (Pi.single 3 1 - Pi.single 0 1)
      have hz_sum : z 0 + z 1 + z 2 + z 3 = 0 := by
        simp [z, Pi.single_apply]; ring
      have hhoriz : horiz4 (c1 • w1 + c2 • w2 + c3 • w3) =
          (1 / Real.sqrt 2) • (AMat b).mulVec (PMat.mulVec z) := by
        have hwi : ∀ k : Fin 4, horiz4 (B' k - B' 0) = BCol b k - BCol b 0 := by
          intro k
          have hsub : B' k - B' 0 = iso4 (BCol b k - BCol b 0) 0 := by
            ext t; fin_cases t <;> simp [B', iso4, Pi.sub_apply] <;> ring
          rw [hsub]
          refine horiz4_iso4 _ 0 ?_
          have hk := BCol_sum_zero b hdiam hs0 k
          have h0' := BCol_sum_zero b hdiam hs0 0
          simp [Pi.sub_apply]; linarith
        have hhl : ∀ x y : Fin 4 → ℝ, horiz4 (x + y) = horiz4 x + horiz4 y := by
          intro x y; ext t; fin_cases t <;> simp [horiz4, Pi.add_apply] <;> ring
        have hhs : ∀ (r : ℝ) (x : Fin 4 → ℝ), horiz4 (r • x) = r • horiz4 x := by
          intro r x; ext t; fin_cases t <;> simp [horiz4, Pi.smul_apply] <;> ring
        rw [hhl, hhl, hhs, hhs, hhs, hwi 1, hwi 2, hwi 3, hB_diff 1, hB_diff 2, hB_diff 3]
        simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_comm _ (1 / Real.sqrt 2)]
      rw [hc] at hhoriz
      have hhoriz0 : horiz4 (0 : Fin 4 → ℝ) = 0 := by ext t; fin_cases t <;> simp [horiz4]
      rw [hhoriz0] at hhoriz
      have hsq2 : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      have hAz0 : (AMat b).mulVec (PMat.mulVec z) = 0 := by
        have h1 := congr_arg (fun v => Real.sqrt 2 • v) hhoriz.symm
        rw [smul_zero, smul_smul, mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), one_smul] at h1
        exact h1
      have hPz0 : PMat.mulVec z = 0 := by
        have h1 := congr_arg (AinvMat b).mulVec hAz0
        rw [Matrix.mulVec_mulVec, AinvMat_mul_AMat b hdiam hs0, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      rw [PMat_mulVec_of_sum_zero z hz_sum] at hPz0
      have hz1 := congr_fun hPz0 1
      have hz2 := congr_fun hPz0 2
      have hz3 := congr_fun hPz0 3
      simp [z] at hz1 hz2 hz3
      exact ⟨hz1, hz2, hz3⟩
    -- On the other hand, `cross3R w1 w2 w3 = 0` means the 3×3 determinant of the first 3 coords of `w1, w2, w3` is 0!
    have hdet3_zero :
        w1 0 * (w2 1 * w3 2 - w2 2 * w3 1) -
        w1 1 * (w2 0 * w3 2 - w2 2 * w3 0) +
        w1 2 * (w2 0 * w3 1 - w2 1 * w3 0) = 0 := by
      have h3 := congr_fun hcw0 3
      simp [cross3R] at h3
      linarith
    have hw_3 : w1 3 = 0 ∧ w2 3 = 0 ∧ w3 3 = 0 := by
      simp [w1, w2, w3, B', iso4]
    -- A 3×3 matrix with determinant 0 has a nontrivial kernel vector `(c1, c2, c3)`!
    let M3 : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![w1 0, w2 0, w3 0], ![w1 1, w2 1, w3 1], ![w1 2, w2 2, w3 2]]
    have hM3_det : M3.det = 0 := by
      rw [Matrix.det_fin_three]
      simp [M3]
      linarith
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM3_det
    have hc_eq : v 0 • w1 + v 1 • w2 + v 2 • w3 = 0 := by
      ext t
      fin_cases t
      · have h := congr_fun hv_ker 0
        simp [M3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
        simp; linarith
      · have h := congr_fun hv_ker 1
        simp [M3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
        simp; linarith
      · have h := congr_fun hv_ker 2
        simp [M3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
        simp; linarith
      · simp [hw_3.1, hw_3.2.1, hw_3.2.2]
    obtain ⟨h0, h1, h2⟩ := hli (v 0) (v 1) (v 2) hc_eq
    apply hv_ne
    ext t; fin_cases t <;> assumption
  -- Normalize `n = n_raw / √(normSq4 n_raw)`
  let n : Fin 4 → ℝ := (1 / Real.sqrt (normSq4 n_raw)) • n_raw
  have hn_norm : normSq4 n = 1 := by
    unfold normSq4 n
    rw [dot4_smul_left, dot4_smul_right, ← mul_assoc, one_div_mul_one_div, ← sq,
        Real.sq_sqrt (le_of_lt hn_pos), one_div]
    exact inv_mul_cancel₀ (ne_of_gt hn_pos)
  have hn_orth : dot4 n u1 = 0 ∧ dot4 n u2 = 0 ∧ dot4 n u3 = 0 := by
    obtain ⟨h1, h2, h3⟩ := dot4_cross3R_orth u1 u2 u3
    exact ⟨by simp only [n, dot4_smul_left]; rw [h1, mul_zero],
           by simp only [n, dot4_smul_left]; rw [h2, mul_zero],
           by simp only [n, dot4_smul_left]; rw [h3, mul_zero]⟩
  -- Define the explicit linear isometry `Ψ : ℝ⁴ →ₗ[ℝ] ℝ⁴` mapping `w_k ↦ u_k` and `e_3 ↦ n`
  let Ψ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun p =>
        let z := Real.sqrt 2 • (AinvMat b).mulVec (horiz4 p)
        z 1 • u1 + z 2 • u2 + z 3 • u3 + p 3 • n
      map_add' := fun p q => by
        have hhl : horiz4 (p + q) = horiz4 p + horiz4 q := by
          ext t; fin_cases t <;> simp [horiz4, Pi.add_apply] <;> ring
        simp only [hhl, Matrix.mulVec_add, smul_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun r p => by
        have hhs : horiz4 (r • p) = r • horiz4 p := by
          ext t; fin_cases t <;> simp [horiz4, Pi.smul_apply] <;> ring
        simp only [hhs, Matrix.mulVec_smul, smul_comm (Real.sqrt 2) r, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  -- Key expansion of `p` in the basis `(w1, w2, w3, e3)`
  have hp_expand : ∀ p : Fin 4 → ℝ,
      let z := Real.sqrt 2 • (AinvMat b).mulVec (horiz4 p)
      p = z 1 • w1 + z 2 • w2 + z 3 • w3 + p 3 • ![0, 0, 0, 1] := by
    intro p
    dsimp only
    set z := Real.sqrt 2 • (AinvMat b).mulVec (horiz4 p)
    have hz_P : PMat.mulVec z = z := by
      simp only [z, Matrix.mulVec_smul]
      rw [Matrix.mulVec_mulVec, ← AinvMat_comm_PMat b hdiam hs0, ← Matrix.mulVec_mulVec,
        PMat_mulVec_of_sum_zero (horiz4 p) (horiz4_sum_zero p)]
    have hz_sum : z 0 + z 1 + z 2 + z 3 = 0 := by rw [← hz_P]; exact PMat_mulVec_sum_zero z
    have hz_decomp : z = z 1 • (Pi.single 1 1 - Pi.single 0 1) +
        z 2 • (Pi.single 2 1 - Pi.single 0 1) + z 3 • (Pi.single 3 1 - Pi.single 0 1) := by
      ext t; fin_cases t <;> simp <;> linarith
    have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hhoriz_eq : horiz4 p = (1 / Real.sqrt 2) • (AMat b).mulVec (PMat.mulVec z) := by
      rw [hz_P]
      simp only [z, Matrix.mulVec_smul, smul_smul, one_div_mul_cancel hsq2, one_smul]
      rw [Matrix.mulVec_mulVec, AMat_mul_AinvMat b hdiam hs0, Matrix.one_mulVec]
    have hB_diff : ∀ k : Fin 4, BCol b k - BCol b 0 =
        (1 / Real.sqrt 2) • (AMat b).mulVec (PMat.mulVec (Pi.single k 1 - Pi.single 0 1)) := by
      intro k; unfold BCol
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, smul_add, smul_add]
      ext t; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
    have hhoriz_lin : horiz4 p =
        z 1 • (BCol b 1 - BCol b 0) + z 2 • (BCol b 2 - BCol b 0) + z 3 • (BCol b 3 - BCol b 0) := by
      rw [hhoriz_eq]
      conv_lhs => rw [hz_decomp]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
      rw [smul_comm (1 / Real.sqrt 2) (z 1), smul_comm (1 / Real.sqrt 2) (z 2),
          smul_comm (1 / Real.sqrt 2) (z 3), ← hB_diff 1, ← hB_diff 2, ← hB_diff 3]
    conv_lhs => rw [← iso4_horiz4 p, hhoriz_lin]
    ext t; fin_cases t <;> simp [iso4, w1, w2, w3, B', Pi.add_apply, Pi.sub_apply, Pi.smul_apply] <;> ring
  -- `Ψ` preserves `dot4`
  have hΨ_dot : ∀ p q : Fin 4 → ℝ, dot4 (Ψ p) (Ψ q) = dot4 p q := by
    intro p q
    set zp := Real.sqrt 2 • (AinvMat b).mulVec (horiz4 p)
    set zq := Real.sqrt 2 • (AinvMat b).mulVec (horiz4 q)
    have hpe := hp_expand p
    have hqe := hp_expand q
    have hw_e3 : dot4 w1 ![0, 0, 0, 1] = 0 ∧ dot4 w2 ![0, 0, 0, 1] = 0 ∧ dot4 w3 ![0, 0, 0, 1] = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> (unfold dot4; simp [w1, w2, w3, B', iso4])
    have he3_norm : dot4 (![0, 0, 0, 1] : Fin 4 → ℝ) ![0, 0, 0, 1] = 1 := by
      unfold dot4; simp
    have hbilin : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) (v1 v2 v3 v4 : Fin 4 → ℝ),
        dot4 (a1 • v1 + a2 • v2 + a3 • v3 + a4 • v4) (b1 • v1 + b2 • v2 + b3 • v3 + b4 • v4) =
        a1 * b1 * dot4 v1 v1 + a1 * b2 * dot4 v1 v2 + a1 * b3 * dot4 v1 v3 + a1 * b4 * dot4 v1 v4 +
        a2 * b1 * dot4 v2 v1 + a2 * b2 * dot4 v2 v2 + a2 * b3 * dot4 v2 v3 + a2 * b4 * dot4 v2 v4 +
        a3 * b1 * dot4 v3 v1 + a3 * b2 * dot4 v3 v2 + a3 * b3 * dot4 v3 v3 + a3 * b4 * dot4 v3 v4 +
        a4 * b1 * dot4 v4 v1 + a4 * b2 * dot4 v4 v2 + a4 * b3 * dot4 v4 v3 + a4 * b4 * dot4 v4 v4 := by
      intro a1 a2 a3 a4 b1 b2 b3 b4 v1 v2 v3 v4
      unfold dot4; simp [Pi.add_apply, Pi.smul_apply]; ring
    have hcomm : ∀ x y : Fin 4 → ℝ, dot4 x y = dot4 y x := by
      intro x y; unfold dot4; ring
    conv_rhs => rw [hpe, hqe]
    change dot4 (zp 1 • u1 + zp 2 • u2 + zp 3 • u3 + p 3 • n)
                (zq 1 • u1 + zq 2 • u2 + zq 3 • u3 + q 3 • n) = _
    rw [hbilin, hbilin]
    simp only [u1, u2, u3, w1, w2, w3, huw_dot, hn_orth.1, hn_orth.2.1, hn_orth.2.2,
      hw_e3.1, hw_e3.2.1, hw_e3.2.2, he3_norm]
    have hnu1 : dot4 (b 1 - b 0) n = 0 := by rw [hcomm]; exact hn_orth.1
    have hnu2 : dot4 (b 2 - b 0) n = 0 := by rw [hcomm]; exact hn_orth.2.1
    have hnu3 : dot4 (b 3 - b 0) n = 0 := by rw [hcomm]; exact hn_orth.2.2
    have hwe1 : dot4 (![0, 0, 0, 1] : Fin 4 → ℝ) (B' 1 - B' 0) = 0 := by rw [hcomm]; exact hw_e3.1
    have hwe2 : dot4 (![0, 0, 0, 1] : Fin 4 → ℝ) (B' 2 - B' 0) = 0 := by rw [hcomm]; exact hw_e3.2.1
    have hwe3 : dot4 (![0, 0, 0, 1] : Fin 4 → ℝ) (B' 3 - B' 0) = 0 := by rw [hcomm]; exact hw_e3.2.2
    have hnn : dot4 n n = 1 := hn_norm
    rw [hnu1, hnu2, hnu3, hwe1, hwe2, hwe3, hnn]
  -- `Ψ` is injective, hence bijective (finite-dimensional `Fin 4 → ℝ`)
  have hΨ_inj : Function.Injective Ψ := by
    intro p q hpq
    have h0 : normSq4 (p - q) = 0 := by
      have : Ψ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      unfold normSq4
      rw [← hΨ_dot (p - q) (p - q), this]
      unfold dot4; simp
    exact sub_eq_zero.mp ((normSq4_eq_zero_iff (p - q)).mp h0)
  have hΨ_bij : Function.Bijective Ψ :=
    ⟨hΨ_inj, LinearMap.injective_iff_surjective.mp hΨ_inj⟩
  -- `Ψ (B' i) = b i` for all `i : Fin 4`
  have hΨ_B' : ∀ i : Fin 4, Ψ (B' i) = b i := by
    have hΨ_w : Ψ w1 = u1 ∧ Ψ w2 = u2 ∧ Ψ w3 = u3 := by
      have h_on_w : ∀ k : Fin 4, k ≠ 0 → Ψ (B' k - B' 0) = b k - b 0 := by
        intro k hk
        have hhoriz_w : horiz4 (B' k - B' 0) =
            (1 / Real.sqrt 2) • (AMat b).mulVec (PMat.mulVec (Pi.single k 1 - Pi.single 0 1)) := by
          have hsub : B' k - B' 0 = iso4 (BCol b k - BCol b 0) 0 := by
            ext t; fin_cases t <;> simp [B', iso4, Pi.sub_apply] <;> ring
          rw [hsub, horiz4_iso4 _ 0 (by
            have hk' := BCol_sum_zero b hdiam hs0 k
            have h0' := BCol_sum_zero b hdiam hs0 0
            simp [Pi.sub_apply]; linarith)]
          unfold BCol
          rw [Matrix.mulVec_sub, Matrix.mulVec_sub, smul_add, smul_add]
          ext t; simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]; ring
        have hz_w : Real.sqrt 2 • (AinvMat b).mulVec (horiz4 (B' k - B' 0)) =
            Pi.single k 1 - Pi.single 0 1 := by
          rw [hhoriz_w, Matrix.mulVec_smul, smul_smul,
              mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))), one_smul]
          rw [Matrix.mulVec_mulVec, AinvMat_mul_AMat b hdiam hs0, Matrix.one_mulVec]
          refine PMat_mulVec_of_sum_zero _ ?_
          fin_cases k <;> simp [Pi.single_apply]
        have h3_w : (B' k - B' 0) 3 = 0 := by simp [B', iso4]
        change (Real.sqrt 2 • (AinvMat b).mulVec (horiz4 (B' k - B' 0))) 1 • u1 +
               (Real.sqrt 2 • (AinvMat b).mulVec (horiz4 (B' k - B' 0))) 2 • u2 +
               (Real.sqrt 2 • (AinvMat b).mulVec (horiz4 (B' k - B' 0))) 3 • u3 +
               (B' k - B' 0) 3 • n = b k - b 0
        rw [hz_w, h3_w, zero_smul, add_zero]
        fin_cases k
        · exact absurd rfl hk
        · simp [u1]
        · simp [u2]
        · simp [u3]
      exact ⟨h_on_w 1 (by decide), h_on_w 2 (by decide), h_on_w 3 (by decide)⟩
    have hΨ_diff : ∀ i : Fin 4, Ψ (B' i) - Ψ (B' 0) = b i - b 0 := by
      intro i
      rw [← map_sub]
      fin_cases i
      · simp
      · exact hΨ_w.1
      · exact hΨ_w.2.1
      · exact hΨ_w.2.2
    -- Use `∑ α_i b_i = 0` and `∑ α_i B'_i = 0` (since `dot4 (B' i) (B' j) = dot4 (b i) (b j)`)
    have hB'zero : ∑ i : Fin 4, α i • B' i = 0 := by
      have hnorm0 : normSq4 (∑ i : Fin 4, α i • B' i) = 0 := by
        have hdot_sum : ∀ (f : Fin 4 → Fin 4 → ℝ),
            normSq4 (∑ i : Fin 4, f i) = ∑ i : Fin 4, ∑ j : Fin 4, dot4 (f i) (f j) := by
          intro f; unfold normSq4 dot4; simp [Finset.sum_apply, Fin.sum_univ_four]; ring
        rw [hdot_sum]
        have heq : ∑ i : Fin 4, ∑ j : Fin 4, dot4 (α i • B' i) (α j • B' j) =
            ∑ i : Fin 4, ∑ j : Fin 4, dot4 (α i • b i) (α j • b j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [dot4_smul_left, dot4_smul_right, dot4_smul_left, dot4_smul_right, hB'_dot i j]
        rw [heq, ← hdot_sum]
        have hb0 : ∑ i : Fin 4, α i • b i = 0 := by
          ext c; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four] using hzero c
        rw [hb0]; unfold normSq4 dot4; simp
      exact (normSq4_eq_zero_iff _).mp hnorm0
    have hΨ_0 : Ψ (B' 0) = b 0 := by
      have hsum_α : ∑ i : Fin 4, α i = 1 := by simpa [Fin.sum_univ_four] using hsum
      have h1 : ∑ i : Fin 4, α i • (Ψ (B' i) - Ψ (B' 0)) = -Ψ (B' 0) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_α, one_smul]
        have hsum_Ψ : ∑ i : Fin 4, α i • Ψ (B' i) = 0 := by
          calc ∑ i : Fin 4, α i • Ψ (B' i)
              = ∑ i : Fin 4, Ψ (α i • B' i) := Finset.sum_congr rfl fun i _ => (map_smul Ψ _ _).symm
            _ = Ψ (∑ i : Fin 4, α i • B' i) := (map_sum Ψ _ _).symm
            _ = Ψ 0 := by rw [hB'zero]
            _ = 0 := map_zero Ψ
        rw [hsum_Ψ, zero_sub]
      have h2 : ∑ i : Fin 4, α i • (b i - b 0) = -b 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_α, one_smul]
        have hb0 : ∑ i : Fin 4, α i • b i = 0 := by
          ext c; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four] using hzero c
        rw [hb0, zero_sub]
      have h3 : -Ψ (B' 0) = -b 0 := by
        rw [← h1, ← h2]
        exact Finset.sum_congr rfl fun i _ => by rw [hΨ_diff i]
      exact neg_inj.mp h3
    intro i
    have h := hΨ_diff i
    rw [hΨ_0] at h
    exact sub_eq_iff_eq_add.mp h |>.trans (sub_add_cancel _ _)
  -- Invert `Ψ` to get `Φ`!
  let Φ_equiv : (Fin 4 → ℝ) ≃ (Fin 4 → ℝ) := (Equiv.ofBijective Ψ hΨ_bij).symm
  refine ⟨Φ_equiv, ?_, ?_, ?_⟩
  · intro p q
    have hdist : ∀ x y : Fin 4 → ℝ, distSq4 x y = dot4 (x - y) (x - y) := by
      intro x y; unfold distSq4 dot4; simp [Pi.sub_apply]; ring
    rw [hdist, hdist, ← hΨ_dot (Φ_equiv p - Φ_equiv q) (Φ_equiv p - Φ_equiv q), map_sub]
    have hpp : Ψ (Φ_equiv p) = p := Equiv.ofBijective_apply_symm_apply Ψ hΨ_bij p
    have hqq : Ψ (Φ_equiv q) = q := Equiv.ofBijective_apply_symm_apply Ψ hΨ_bij q
    rw [hpp, hqq]
  · intro p
    unfold normSq4
    rw [← hΨ_dot (Φ_equiv p) (Φ_equiv p)]
    have hpp : Ψ (Φ_equiv p) = p := Equiv.ofBijective_apply_symm_apply Ψ hΨ_bij p
    rw [hpp]
  · intro i
    exact (Equiv.ofBijective Ψ hΨ_bij).symm_apply_eq.mpr (hΨ_B' i).symm

end -- noncomputable section

/-! ==========================================================================
    PART 4A: Computable Sixth-Order Trie & Kernel-Checked `decide` Certificates
    ========================================================================== -/

/-- Exact 4D integer vector for the sixth-order sampling-without-replacement DP. -/
structure Vec4P where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

def Vec4P.zero : Vec4P := ⟨0, 0, 0, 0⟩
def Vec4P.add (a b : Vec4P) : Vec4P := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩
def Vec4P.smul (c : Int) (a : Vec4P) : Vec4P := ⟨c * a.x0, c * a.x1, c * a.x2, c * a.x3⟩
def Vec4P.dot (a b : Vec4P) : Int := a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def stepEdge0 (u : Vec4P) : Vec4P := let s := u.x0+u.x1+u.x2+u.x3; ⟨4*u.x1-s, 4*u.x0-s, 0, 0⟩
def stepEdge1 (u : Vec4P) : Vec4P := let s := u.x0+u.x1+u.x2+u.x3; ⟨4*u.x2-s, 0, 4*u.x0-s, 0⟩
def stepEdge2 (u : Vec4P) : Vec4P := let s := u.x0+u.x1+u.x2+u.x3; ⟨4*u.x3-s, 0, 0, 4*u.x0-s⟩
def stepEdge3 (u : Vec4P) : Vec4P := let s := u.x0+u.x1+u.x2+u.x3; ⟨0, 4*u.x2-s, 4*u.x1-s, 0⟩
def stepEdge4 (u : Vec4P) : Vec4P := let s := u.x0+u.x1+u.x2+u.x3; ⟨0, 4*u.x3-s, 0, 4*u.x1-s⟩
def stepEdge5 (u : Vec4P) : Vec4P := let s := u.x0+u.x1+u.x2+u.x3; ⟨0, 0, 4*u.x3-s, 4*u.x2-s⟩

abbrev Trie6 := List (List (List (List (List (List Vec4P)))))

def getT (t : Trie6) (c0 c1 c2 c3 c4 c5 : Nat) : Vec4P :=
  (((((t.getD c0 []).getD c1 []).getD c2 []).getD c3 []).getD c4 []).getD c5 Vec4P.zero

def trieU0 : Trie6 :=
  [[[[[[⟨3,-1,-1,-1⟩,⟨0,0,-4,-4⟩,⟨0,0,-8,-8⟩,⟨0,0,-16,-16⟩,⟨0,0,-32,-32⟩,⟨0,0,-64,-64⟩,⟨0,0,-128,-128⟩],[⟨0,-4,0,-4⟩,⟨0,-8,-8,16⟩,⟨0,-16,64,-16⟩,⟨0,-32,-96,256⟩,⟨0,-64,896,-448⟩,⟨0,-128,-2176,3328⟩],[⟨0,-8,0,-8⟩,⟨0,64,-16,-16⟩,⟨0,-96,-96,-192⟩,⟨0,896,-384,-256⟩,⟨0,-2176,-1280,-2432⟩],[⟨0,-16,0,-16⟩,⟨0,-96,-32,256⟩,⟨0,-384,896,-256⟩,⟨0,-1280,-1280,6656⟩],[⟨0,-32,0,-32⟩,⟨0,896,-64,-448⟩,⟨0,-1280,-2176,-2432⟩],[⟨0,-64,0,-64⟩,⟨0,-2176,-128,3328⟩],[⟨0,-128,0,-128⟩]],[[⟨0,-4,-4,0⟩,⟨0,-8,16,-8⟩,⟨0,-16,-16,64⟩,⟨0,-32,256,-96⟩,⟨0,-64,-448,896⟩,⟨0,-128,3328,-2176⟩],[⟨0,16,-8,-8⟩,⟨0,-64,-64,-64⟩,⟨0,448,-160,-160⟩,⟨0,-1024,-1024,-1024⟩,⟨0,6400,-1664,-1664⟩],[⟨0,-16,-16,64⟩,⟨0,-160,448,-160⟩,⟨0,-768,-768,3328⟩,⟨0,-2816,14848,-5888⟩],[⟨0,256,-32,-96⟩,⟨0,-1024,-1024,-1024⟩,⟨0,14848,-2816,-5888⟩],[⟨0,-448,-64,896⟩,⟨0,-1664,6400,-1664⟩],[⟨0,3328,-128,-2176⟩]],[[⟨0,-8,-8,0⟩,⟨0,64,-16,-16⟩,⟨0,-96,-192,-96⟩,⟨0,896,-256,-384⟩,⟨0,-2176,-2432,-1280⟩],[⟨0,-16,64,-16⟩,⟨0,-160,-160,448⟩,⟨0,-768,3328,-768⟩,⟨0,-2816,-5888,14848⟩],[⟨0,-192,-96,-96⟩,⟨0,3328,-768,-768⟩,⟨0,-9728,-9728,-9728⟩],[⟨0,-256,896,-384⟩,⟨0,-5888,-2816,14848⟩],[⟨0,-2432,-2176,-1280⟩]],[[⟨0,-16,-16,0⟩,⟨0,-96,256,-32⟩,⟨0,-384,-256,896⟩,⟨0,-1280,6656,-1280⟩],[⟨0,256,-96,-32⟩,⟨0,-1024,-1024,-1024⟩,⟨0,14848,-5888,-2816⟩],[⟨0,-256,-384,896⟩,⟨0,-5888,14848,-2816⟩],[⟨0,6656,-1280,-1280⟩]],[[⟨0,-32,-32,0⟩,⟨0,896,-448,-64⟩,⟨0,-1280,-2432,-2176⟩],[⟨0,-448,896,-64⟩,⟨0,-1664,-1664,6400⟩],[⟨0,-2432,-1280,-2176⟩]],[[⟨0,-64,-64,0⟩,⟨0,-2176,3328,-128⟩],[⟨0,3328,-2176,-128⟩]],[[⟨0,-128,-128,0⟩]]],[[[⟨-4,0,0,12⟩,⟨-8,0,40,0⟩,⟨-16,0,-32,144⟩,⟨-32,0,480,-192⟩,⟨-64,0,-1024,1728⟩,⟨-128,0,6272,-4608⟩],[⟨-8,40,0,0⟩,⟨64,-32,-32,-64⟩,⟨-96,480,-192,-192⟩,⟨896,-1024,-768,-1152⟩,⟨-2176,6272,-2560,-2048⟩],[⟨-16,-32,0,144⟩,⟨-96,-192,480,-192⟩,⟨-384,-768,-768,4224⟩,⟨-1280,-2560,14592,-7680⟩],[⟨-32,480,0,-192⟩,⟨896,-768,-1024,-1152⟩,⟨-1280,14592,-2560,-7680⟩],[⟨-64,-1024,0,1728⟩,⟨-2176,-2560,6272,-2048⟩],[⟨-128,6272,0,-4608⟩]],[[⟨8,-8,-8,8⟩,⟨-32,128,0,-32⟩,⟨224,-224,-288,-96⟩,⟨-512,1664,-256,-896⟩,⟨3200,-4736,-4224,-1408⟩],[⟨-32,0,128,-32⟩,⟨-64,-256,-256,1088⟩,⟨-768,-768,5760,-2176⟩,⟨-1024,-4608,-12800,30720⟩],[⟨224,-288,-224,-96⟩,⟨-768,5760,-768,-2176⟩,⟨11520,-16128,-16128,-12032⟩],[⟨-512,-256,1664,-896⟩,⟨-1024,-12800,-4608,30720⟩],[⟨3200,-4224,-4736,-1408⟩]],[[⟨16,-32,-32,16⟩,⟨-96,-64,544,-128⟩,⟨0,-768,-1280,2304⟩,⟨-1792,-1024,15616,-5632⟩],[⟨-96,544,-64,-128⟩,⟨1664,-2304,-2304,-1152⟩,⟨-4864,29952,-5632,-10240⟩],[⟨0,-1280,-768,2304⟩,⟨-4864,-5632,29952,-10240⟩],[⟨-1792,15616,-1024,-5632⟩]],[[⟨32,-96,-96,32⟩,⟨-256,1920,-256,-384⟩,⟨3328,-5376,-5888,-2304⟩],[⟨-256,-256,1920,-384⟩,⟨-1024,-7680,-7680,16384⟩],[⟨3328,-5888,-5376,-2304⟩]],[[⟨64,-256,-256,64⟩,⟨-640,-2048,7296,-1024⟩],[⟨-640,7296,-2048,-1024⟩]],[[⟨128,-640,-640,128⟩]]],[[[⟨40,0,0,-24⟩,⟨-32,0,-112,-80⟩,⟨480,0,-96,-384⟩,⟨-1024,0,-1536,-768⟩,⟨6272,0,256,-3712⟩],[⟨-32,-112,0,-80⟩,⟨-192,-96,-96,768⟩,⟨-768,-1536,2688,-1152⟩,⟨-2560,256,-3840,20480⟩],[⟨480,-96,0,-384⟩,⟨-768,2688,-1536,-1152⟩,⟨14592,-3840,-3840,-14592⟩],[⟨-1024,-1536,0,-768⟩,⟨-2560,-3840,256,20480⟩],[⟨6272,256,0,-3712⟩]],[[⟨32,-16,-16,32⟩,⟨-192,-224,320,-288⟩,⟨0,-384,-768,2944⟩,⟨-3584,-2816,13312,-6912⟩],[⟨-192,320,-224,-288⟩,⟨3840,-1536,-1536,-1792⟩,⟨-10752,21504,-11520,-13568⟩],[⟨0,-768,-384,2944⟩,⟨-10752,-11520,21504,-13568⟩],[⟨-3584,13312,-2816,-6912⟩]],[[⟨96,-96,-96,96⟩,⟨-768,1664,-128,-1024⟩,⟨8960,-4864,-7168,-512⟩],[⟨-768,-128,1664,-1024⟩,⟨-512,-8960,-8960,24576⟩],[⟨8960,-7168,-4864,-512⟩]],[[⟨256,-384,-384,256⟩,⟨-2560,-256,8192,-3328⟩],[⟨-2560,8192,-256,-3328⟩]],[[⟨640,-1280,-1280,640⟩]]],[[[⟨-112,0,0,144⟩,⟨-96,0,544,64⟩,⟨-1536,0,-256,3584⟩,⟨256,0,12544,-3584⟩],[⟨-96,544,0,64⟩,⟨2688,-256,-256,-2176⟩,⟨-3840,12544,-8704,-5120⟩],[⟨-1536,-256,0,3584⟩,⟨-3840,-8704,12544,-5120⟩],[⟨256,12544,0,-3584⟩]],[[⟨96,-32,-32,96⟩,⟨-768,1664,-256,-640⟩,⟨9984,-2816,-4352,-2816⟩],[⟨-768,-256,1664,-640⟩,⟨-6144,-3584,-3584,29696⟩],[⟨9984,-4352,-2816,-2816⟩]],[[⟨384,-256,-256,384⟩,⟨-3840,-1024,7936,-4096⟩],[⟨-3840,7936,-1024,-4096⟩]],[[⟨1280,-1280,-1280,1280⟩]]],[[[⟨544,0,0,-480⟩,⟨-256,0,-1984,-960⟩,⟨12544,0,-640,-12672⟩],[⟨-256,-1984,0,-960⟩,⟨-8704,-640,-640,17152⟩],[⟨12544,-640,0,-12672⟩]],[[⟨256,-64,-64,256⟩,⟨-2560,-4736,3840,-3712⟩],[⟨-2560,3840,-4736,-3712⟩]],[[⟨1280,-640,-640,1280⟩]]],[[[⟨-1984,0,0,2112⟩,⟨-640,0,8320,2048⟩],[⟨-640,8320,0,2048⟩]],[[⟨640,-128,-128,640⟩]]],[[[⟨8320,0,0,-8064⟩]]]],[[[[⟨-4,0,12,0⟩,⟨-8,0,0,40⟩,⟨-16,0,144,-32⟩,⟨-32,0,-192,480⟩,⟨-64,0,1728,-1024⟩,⟨-128,0,-4608,6272⟩],[⟨8,-8,8,-8⟩,⟨-32,128,-32,0⟩,⟨224,-224,-96,-288⟩,⟨-512,1664,-896,-256⟩,⟨3200,-4736,-1408,-4224⟩],[⟨16,-32,16,-32⟩,⟨-96,-64,-128,544⟩,⟨0,-768,2304,-1280⟩,⟨-1792,-1024,-5632,15616⟩],[⟨32,-96,32,-96⟩,⟨-256,1920,-384,-256⟩,⟨3328,-5376,-2304,-5888⟩],[⟨64,-256,64,-256⟩,⟨-640,-2048,-1024,7296⟩],[⟨128,-640,128,-640⟩]],[[⟨-8,40,0,0⟩,⟨64,-32,-64,-32⟩,⟨-96,480,-192,-192⟩,⟨896,-1024,-1152,-768⟩,⟨-2176,6272,-2048,-2560⟩],[⟨-32,0,-32,128⟩,⟨-64,-256,1088,-256⟩,⟨-768,-768,-2176,5760⟩,⟨-1024,-4608,30720,-12800⟩],[⟨-96,544,-128,-64⟩,⟨1664,-2304,-1152,-2304⟩,⟨-4864,29952,-10240,-5632⟩],[⟨-256,-256,-384,1920⟩,⟨-1024,-7680,16384,-7680⟩],[⟨-640,7296,-1024,-2048⟩]],[[⟨-16,-32,144,0⟩,⟨-96,-192,-192,480⟩,⟨-384,-768,4224,-768⟩,⟨-1280,-2560,-7680,14592⟩],[⟨224,-288,-96,-224⟩,⟨-768,5760,-2176,-768⟩,⟨11520,-16128,-12032,-16128⟩],[⟨0,-1280,2304,-768⟩,⟨-4864,-5632,-10240,29952⟩],[⟨3328,-5888,-2304,-5376⟩]],[[⟨-32,480,-192,0⟩,⟨896,-768,-1152,-1024⟩,⟨-1280,14592,-7680,-2560⟩],[⟨-512,-256,-896,1664⟩,⟨-1024,-12800,30720,-4608⟩],[⟨-1792,15616,-5632,-1024⟩]],[[⟨-64,-1024,1728,0⟩,⟨-2176,-2560,-2048,6272⟩],[⟨3200,-4224,-1408,-4736⟩]],[[⟨-128,6272,-4608,0⟩]]],[[[⟨-16,0,-24,-24⟩,⟨256,0,-96,-96⟩,⟨-448,0,-608,-608⟩,⟨3328,0,-1152,-1152⟩,⟨-9472,0,-6528,-6528⟩],[⟨-64,-32,-64,96⟩,⟨-128,-448,768,-448⟩,⟨-1536,-768,-1920,6272⟩,⟨-2048,-5632,28672,-12800⟩],[⟨-192,448,-160,32⟩,⟨3840,-1536,-384,-2944⟩,⟨-10752,23040,-14592,-5888⟩],[⟨-512,0,-384,1920⟩,⟨-4096,-10752,12288,-9728⟩],[⟨-1280,6656,-896,-384⟩]],[[⟨-64,-32,96,-64⟩,⟨-128,-448,-448,768⟩,⟨-1536,-768,6272,-1920⟩,⟨-2048,-5632,-12800,28672⟩],[⟨896,-384,-256,-256⟩,⟨-3072,6656,-3328,-3328⟩,⟨41984,-19456,-20480,-20480⟩],[⟨-1024,-1792,2944,-2176⟩,⟨-10240,-10752,-16896,54272⟩],[⟨13312,-9216,-3072,-7168⟩]],[[⟨-192,448,32,-160⟩,⟨3840,-1536,-2944,-384⟩,⟨-10752,23040,-5888,-14592⟩],[⟨-1024,-1792,-2176,2944⟩,⟨-10240,-10752,54272,-16896⟩],[⟨-6656,27648,-5376,-5376⟩]],[[⟨-512,0,1920,-384⟩,⟨-4096,-10752,-9728,12288⟩],[⟨13312,-9216,-7168,-3072⟩]],[[⟨-1280,6656,-384,-896⟩]]],[[[⟨-48,0,144,0⟩,⟨-672,0,0,1440⟩,⟨-1152,0,6912,-896⟩,⟨-8448,0,-9216,35072⟩],[⟨672,-96,96,-288⟩,⟨-2304,4992,-2688,-1024⟩,⟨34560,-8448,-5376,-22784⟩],[⟨0,-1536,1920,-1664⟩,⟨-16128,-3072,-7680,46336⟩],[⟨9984,-5376,-768,-7936⟩]],[[⟨-288,480,0,-192⟩,⟨4992,-768,-1920,-256⟩,⟨-14592,22784,-9728,-17920⟩],[⟨-1536,-768,-1152,5504⟩,⟨-15360,-12800,57344,-20992⟩],[⟨-9984,28928,-6656,-7168⟩]],[[⟨-1152,0,2304,-896⟩,⟨-768,-9728,-11776,25344⟩],[⟨20736,-10496,-7936,-2304⟩]],[[⟨-3840,8960,1024,-3072⟩]]],[[[⟨-128,0,-480,-288⟩,⟨6656,0,-1152,-4480⟩,⟨-11264,0,-26880,-15104⟩],[⟨-2048,-256,-896,3200⟩,⟨-4096,-18944,23552,-12800⟩],[⟨-7168,12800,-7936,256⟩]],[[⟨-1024,-1024,1152,-1152⟩,⟨-4096,-5632,-6656,24576⟩],[⟨26624,-6144,-4096,-10240⟩]],[[⟨-5120,6656,-768,-4864⟩]]],[[[⟨-320,0,2112,384⟩,⟨-23680,0,1536,31872⟩],[⟨16000,-640,2176,-10368⟩]],[[⟨-3200,6272,-1536,-2048⟩]]],[[[⟨-768,0,-8064,-3456⟩]]]],[[[[⟨40,0,-24,0⟩,⟨-32,0,-80,-112⟩,⟨480,0,-384,-96⟩,⟨-1024,0,-768,-1536⟩,⟨6272,0,-3712,256⟩],[⟨32,-16,32,-16⟩,⟨-192,-224,-288,320⟩,⟨0,-384,2944,-768⟩,⟨-3584,-2816,-6912,13312⟩],[⟨96,-96,96,-96⟩,⟨-768,1664,-1024,-128⟩,⟨8960,-4864,-512,-7168⟩],[⟨256,-384,256,-384⟩,⟨-2560,-256,-3328,8192⟩],[⟨640,-1280,640,-1280⟩]],[[⟨-32,-112,-80,0⟩,⟨-192,-96,768,-96⟩,⟨-768,-1536,-1152,2688⟩,⟨-2560,256,20480,-3840⟩],[⟨-192,320,-288,-224⟩,⟨3840,-1536,-1792,-1536⟩,⟨-10752,21504,-13568,-11520⟩],[⟨-768,-128,-1024,1664⟩,⟨-512,-8960,24576,-8960⟩],[⟨-2560,8192,-3328,-256⟩]],[[⟨480,-96,-384,0⟩,⟨-768,2688,-1152,-1536⟩,⟨14592,-3840,-14592,-3840⟩],[⟨0,-768,2944,-384⟩,⟨-10752,-11520,-13568,21504⟩],[⟨8960,-7168,-512,-4864⟩]],[[⟨-1024,-1536,-768,0⟩,⟨-2560,-3840,20480,256⟩],[⟨-3584,13312,-6912,-2816⟩]],[[⟨6272,256,-3712,0⟩]]],[[[⟨-48,0,0,144⟩,⟨-672,0,1440,0⟩,⟨-1152,0,-896,6912⟩,⟨-8448,0,35072,-9216⟩],[⟨-288,480,-192,0⟩,⟨4992,-768,-256,-1920⟩,⟨-14592,22784,-17920,-9728⟩],[⟨-1152,0,-896,2304⟩,⟨-768,-9728,25344,-11776⟩],[⟨-3840,8960,-3072,1024⟩]],[[⟨672,-96,-288,96⟩,⟨-2304,4992,-1024,-2688⟩,⟨34560,-8448,-22784,-5376⟩],[⟨-1536,-768,5504,-1152⟩,⟨-15360,-12800,-20992,57344⟩],[⟨20736,-10496,-2304,-7936⟩]],[[⟨0,-1536,-1664,1920⟩,⟨-16128,-3072,46336,-7680⟩],[⟨-9984,28928,-7168,-6656⟩]],[[⟨9984,-5376,-7936,-768⟩]]],[[[⟨960,0,-288,-288⟩,⟨-1536,0,-4992,-4992⟩,⟨45568,0,-17920,-17920⟩],[⟨0,-1536,2304,-1536⟩,⟨-19456,-8448,-13568,39424⟩],[⟨17920,-5376,1280,-10240⟩]],[[⟨0,-1536,-1536,2304⟩,⟨-19456,-8448,39424,-13568⟩],[⟨-13312,19968,-13568,-13568⟩]],[[⟨17920,-5376,-10240,1280⟩]]],[[[⟨-2560,0,384,3456⟩,⟨-14080,0,38144,5632⟩],[⟨-8960,12544,-8192,-512⟩]],[[⟨16640,256,-3328,768⟩]]],[[[⟨18816,0,-3456,-11520⟩]]]],[[[[⟨-112,0,144,0⟩,⟨-96,0,64,544⟩,⟨-1536,0,3584,-256⟩,⟨256,0,-3584,12544⟩],[⟨96,-32,96,-32⟩,⟨-768,1664,-640,-256⟩,⟨9984,-2816,-2816,-4352⟩],[⟨384,-256,384,-256⟩,⟨-3840,-1024,-4096,7936⟩],[⟨1280,-1280,1280,-1280⟩]],[[⟨-96,544,64,0⟩,⟨2688,-256,-2176,-256⟩,⟨-3840,12544,-5120,-8704⟩],[⟨-768,-256,-640,1664⟩,⟨-6144,-3584,29696,-3584⟩],[⟨-3840,7936,-4096,-1024⟩]],[[⟨-1536,-256,3584,0⟩,⟨-3840,-8704,-5120,12544⟩],[⟨9984,-4352,-2816,-2816⟩]],[[⟨256,12544,-3584,0⟩]]],[[[⟨-128,0,-288,-480⟩,⟨6656,0,-4480,-1152⟩,⟨-11264,0,-15104,-26880⟩],[⟨-1024,-1024,-1152,1152⟩,⟨-4096,-5632,24576,-6656⟩],[⟨-5120,6656,-4864,-768⟩]],[[⟨-2048,-256,3200,-896⟩,⟨-4096,-18944,-12800,23552⟩],[⟨26624,-6144,-10240,-4096⟩]],[[⟨-7168,12800,256,-7936⟩]]],[[[⟨-2560,0,3456,384⟩,⟨-14080,0,5632,38144⟩],[⟨16640,256,768,-3328⟩]],[[⟨-8960,12544,-512,-8192⟩]]],[[[⟨512,0,-11520,-11520⟩]]]],[[[[⟨544,0,-480,0⟩,⟨-256,0,-960,-1984⟩,⟨12544,0,-12672,-640⟩],[⟨256,-64,256,-64⟩,⟨-2560,-4736,-3712,3840⟩],[⟨1280,-640,1280,-640⟩]],[[⟨-256,-1984,-960,0⟩,⟨-8704,-640,17152,-640⟩],[⟨-2560,3840,-3712,-4736⟩]],[[⟨12544,-640,-12672,0⟩]]],[[[⟨-320,0,384,2112⟩,⟨-23680,0,31872,1536⟩],[⟨-3200,6272,-2048,-1536⟩]],[[⟨16000,-640,-10368,2176⟩]]],[[[⟨18816,0,-11520,-3456⟩]]]],[[[[⟨-1984,0,2112,0⟩,⟨-640,0,2048,8320⟩],[⟨640,-128,640,-128⟩]],[[⟨-640,8320,2048,0⟩]]],[[[⟨-768,0,-3456,-8064⟩]]]],[[[[⟨8320,0,-8064,0⟩]]]]],[[[[[⟨-4,12,0,0⟩,⟨8,8,-8,-8⟩,⟨16,16,-32,-32⟩,⟨32,32,-96,-96⟩,⟨64,64,-256,-256⟩,⟨128,128,-640,-640⟩],[⟨-8,0,0,40⟩,⟨-32,-32,128,0⟩,⟨-96,-128,-64,544⟩,⟨-256,-384,1920,-256⟩,⟨-640,-1024,-2048,7296⟩],[⟨-16,144,0,-32⟩,⟨224,-96,-224,-288⟩,⟨0,2304,-768,-1280⟩,⟨3328,-2304,-5376,-5888⟩],[⟨-32,-192,0,480⟩,⟨-512,-896,1664,-256⟩,⟨-1792,-5632,-1024,15616⟩],[⟨-64,1728,0,-1024⟩,⟨3200,-1408,-4736,-4224⟩],[⟨-128,-4608,0,6272⟩]],[[⟨-8,0,40,0⟩,⟨-32,-32,0,128⟩,⟨-96,-128,544,-64⟩,⟨-256,-384,-256,1920⟩,⟨-640,-1024,7296,-2048⟩],[⟨64,-64,-32,-32⟩,⟨-64,1088,-256,-256⟩,⟨1664,-1152,-2304,-2304⟩,⟨-1024,16384,-7680,-7680⟩],[⟨-96,-192,480,-192⟩,⟨-768,-2176,-768,5760⟩,⟨-4864,-10240,29952,-5632⟩],[⟨896,-1152,-1024,-768⟩,⟨-1024,30720,-4608,-12800⟩],[⟨-2176,-2048,6272,-2560⟩]],[[⟨-16,144,-32,0⟩,⟨224,-96,-288,-224⟩,⟨0,2304,-1280,-768⟩,⟨3328,-2304,-5888,-5376⟩],[⟨-96,-192,-192,480⟩,⟨-768,-2176,5760,-768⟩,⟨-4864,-10240,-5632,29952⟩],[⟨-384,4224,-768,-768⟩,⟨11520,-12032,-16128,-16128⟩],[⟨-1280,-7680,-2560,14592⟩]],[[⟨-32,-192,480,0⟩,⟨-512,-896,-256,1664⟩,⟨-1792,-5632,15616,-1024⟩],[⟨896,-1152,-768,-1024⟩,⟨-1024,30720,-12800,-4608⟩],[⟨-1280,-7680,14592,-2560⟩]],[[⟨-64,1728,-1024,0⟩,⟨3200,-1408,-4224,-4736⟩],[⟨-2176,-2048,-2560,6272⟩]],[[⟨-128,-4608,6272,0⟩]]],[[[⟨-16,-24,0,-24⟩,⟨-64,-64,-32,96⟩,⟨-192,-160,448,32⟩,⟨-512,-384,0,1920⟩,⟨-1280,-896,6656,-384⟩],[⟨256,-96,0,-96⟩,⟨-128,768,-448,-448⟩,⟨3840,-384,-1536,-2944⟩,⟨-4096,12288,-10752,-9728⟩],[⟨-448,-608,0,-608⟩,⟨-1536,-1920,-768,6272⟩,⟨-10752,-14592,23040,-5888⟩],[⟨3328,-1152,0,-1152⟩,⟨-2048,28672,-5632,-12800⟩],[⟨-9472,-6528,0,-6528⟩]],[[⟨-64,96,-32,-64⟩,⟨896,-256,-384,-256⟩,⟨-1024,2944,-1792,-2176⟩,⟨13312,-3072,-9216,-7168⟩],[⟨-128,-448,-448,768⟩,⟨-3072,-3328,6656,-3328⟩,⟨-10240,-16896,-10752,54272⟩],[⟨-1536,6272,-768,-1920⟩,⟨41984,-20480,-19456,-20480⟩],[⟨-2048,-12800,-5632,28672⟩]],[[⟨-192,32,448,-160⟩,⟨-1024,-2176,-1792,2944⟩,⟨-6656,-5376,27648,-5376⟩],[⟨3840,-2944,-1536,-384⟩,⟨-10240,54272,-10752,-16896⟩],[⟨-10752,-5888,23040,-14592⟩]],[[⟨-512,1920,0,-384⟩,⟨13312,-7168,-9216,-3072⟩],[⟨-4096,-9728,-10752,12288⟩]],[[⟨-1280,-384,6656,-896⟩]]],[[[⟨-48,144,0,0⟩,⟨672,96,-96,-288⟩,⟨0,1920,-1536,-1664⟩,⟨9984,-768,-5376,-7936⟩],[⟨-672,0,0,1440⟩,⟨-2304,-2688,4992,-1024⟩,⟨-16128,-7680,-3072,46336⟩],[⟨-1152,6912,0,-896⟩,⟨34560,-5376,-8448,-22784⟩],[⟨-8448,-9216,0,35072⟩]],[[⟨-288,0,480,-192⟩,⟨-1536,-1152,-768,5504⟩,⟨-9984,-6656,28928,-7168⟩],[⟨4992,-1920,-768,-256⟩,⟨-15360,57344,-12800,-20992⟩],[⟨-14592,-9728,22784,-17920⟩]],[[⟨-1152,2304,0,-896⟩,⟨20736,-7936,-10496,-2304⟩],[⟨-768,-11776,-9728,25344⟩]],[[⟨-3840,1024,8960,-3072⟩]]],[[[⟨-128,-480,0,-288⟩,⟨-2048,-896,-256,3200⟩,⟨-7168,-7936,12800,256⟩],[⟨6656,-1152,0,-4480⟩,⟨-4096,23552,-18944,-12800⟩],[⟨-11264,-26880,0,-15104⟩]],[[⟨-1024,1152,-1024,-1152⟩,⟨26624,-4096,-6144,-10240⟩],[⟨-4096,-6656,-5632,24576⟩]],[[⟨-5120,-768,6656,-4864⟩]]],[[[⟨-320,2112,0,384⟩,⟨16000,2176,-640,-10368⟩],[⟨-23680,1536,0,31872⟩]],[[⟨-3200,-1536,6272,-2048⟩]]],[[[⟨-768,-8064,0,-3456⟩]]]],[[[[⟨-16,-24,-24,0⟩,⟨-64,-64,96,-32⟩,⟨-192,-160,32,448⟩,⟨-512,-384,1920,0⟩,⟨-1280,-896,-384,6656⟩],[⟨-64,96,-64,-32⟩,⟨896,-256,-256,-384⟩,⟨-1024,2944,-2176,-1792⟩,⟨13312,-3072,-7168,-9216⟩],[⟨-192,32,-160,448⟩,⟨-1024,-2176,2944,-1792⟩,⟨-6656,-5376,-5376,27648⟩],[⟨-512,1920,-384,0⟩,⟨13312,-7168,-3072,-9216⟩],[⟨-1280,-384,-896,6656⟩]],[[⟨256,-96,-96,0⟩,⟨-128,768,-448,-448⟩,⟨3840,-384,-2944,-1536⟩,⟨-4096,12288,-9728,-10752⟩],[⟨-128,-448,768,-448⟩,⟨-3072,-3328,-3328,6656⟩,⟨-10240,-16896,54272,-10752⟩],[⟨3840,-2944,-384,-1536⟩,⟨-10240,54272,-16896,-10752⟩],[⟨-4096,-9728,12288,-10752⟩]],[[⟨-448,-608,-608,0⟩,⟨-1536,-1920,6272,-768⟩,⟨-10752,-14592,-5888,23040⟩],[⟨-1536,6272,-1920,-768⟩,⟨41984,-20480,-20480,-19456⟩],[⟨-10752,-5888,-14592,23040⟩]],[[⟨3328,-1152,-1152,0⟩,⟨-2048,28672,-12800,-5632⟩],[⟨-2048,-12800,28672,-5632⟩]],[[⟨-9472,-6528,-6528,0⟩]]],[[[⟨192,0,0,0⟩,⟨-192,960,-384,-384⟩,⟨4992,-128,-2432,-2432⟩,⟨-3072,12288,-12800,-12800⟩],[⟨-192,-384,960,-384⟩,⟨-4608,-1792,-1792,11264⟩,⟨-15360,-17920,58368,-12800⟩],[⟨4992,-2432,-128,-2432⟩,⟨-15360,58368,-17920,-12800⟩],[⟨-3072,-12800,12288,-12800⟩]],[[⟨-192,-384,-384,960⟩,⟨-4608,-1792,11264,-1792⟩,⟨-15360,-17920,-12800,58368⟩],[⟨-4608,11264,-1792,-1792⟩,⟨89088,-29696,-29696,-29696⟩],[⟨-15360,-12800,-17920,58368⟩]],[[⟨4992,-2432,-2432,-128⟩,⟨-15360,58368,-12800,-17920⟩],[⟨-15360,-12800,58368,-17920⟩]],[[⟨-3072,-12800,-12800,12288⟩]]],[[[⟨-384,-288,-288,576⟩,⟨-3072,-3456,4992,-1536⟩,⟨-19456,-9472,-1792,43008⟩],[⟨-3072,4992,-3456,-1536⟩,⟨83968,-11264,-11264,-43008⟩],[⟨-19456,-1792,-9472,43008⟩]],[[⟨7680,-1920,-1920,-768⟩,⟨-20480,40960,-25088,-32256⟩],[⟨-20480,-25088,40960,-32256⟩]],[[⟨-1024,-15616,-15616,19968⟩]]],[[[⟨4480,384,384,-1152⟩,⟨-5120,25600,-16896,-11776⟩],[⟨-5120,-16896,25600,-11776⟩]],[[⟨-10240,-4608,-4608,27648⟩]]],[[[⟨-13056,-3456,-3456,13824⟩]]]],[[[[⟨-48,144,0,0⟩,⟨672,96,-288,-96⟩,⟨0,1920,-1664,-1536⟩,⟨9984,-768,-7936,-5376⟩],[⟨-288,0,-192,480⟩,⟨-1536,-1152,5504,-768⟩,⟨-9984,-6656,-7168,28928⟩],[⟨-1152,2304,-896,0⟩,⟨20736,-7936,-2304,-10496⟩],[⟨-3840,1024,-3072,8960⟩]],[[⟨-672,0,1440,0⟩,⟨-2304,-2688,-1024,4992⟩,⟨-16128,-7680,46336,-3072⟩],[⟨4992,-1920,-256,-768⟩,⟨-15360,57344,-20992,-12800⟩],[⟨-768,-11776,25344,-9728⟩]],[[⟨-1152,6912,-896,0⟩,⟨34560,-5376,-22784,-8448⟩],[⟨-14592,-9728,-17920,22784⟩]],[[⟨-8448,-9216,35072,0⟩]]],[[[⟨-384,-288,576,-288⟩,⟨-3072,-3456,-1536,4992⟩,⟨-19456,-9472,43008,-1792⟩],[⟨7680,-1920,-768,-1920⟩,⟨-20480,40960,-32256,-25088⟩],[⟨-1024,-15616,19968,-15616⟩]],[[⟨-3072,4992,-1536,-3456⟩,⟨83968,-11264,-43008,-11264⟩],[⟨-20480,-25088,-32256,40960⟩]],[[⟨-19456,-1792,43008,-9472⟩]]],[[[⟨-1920,3456,-1152,-1152⟩,⟨57600,5376,-13056,-13056⟩],[⟨-26880,-3072,-9216,42240⟩]],[[⟨-26880,-3072,42240,-9216⟩]]],[[[⟨-7680,-11520,13824,-6912⟩]]]],[[[[⟨-128,-480,-288,0⟩,⟨-2048,-896,3200,-256⟩,⟨-7168,-7936,256,12800⟩],[⟨-1024,1152,-1152,-1024⟩,⟨26624,-4096,-10240,-6144⟩],[⟨-5120,-768,-4864,6656⟩]],[[⟨6656,-1152,-4480,0⟩,⟨-4096,23552,-12800,-18944⟩],[⟨-4096,-6656,24576,-5632⟩]],[[⟨-11264,-26880,-15104,0⟩]]],[[[⟨4480,384,-1152,384⟩,⟨-5120,25600,-11776,-16896⟩],[⟨-10240,-4608,27648,-4608⟩]],[[⟨-5120,-16896,-11776,25600⟩]]],[[[⟨-7680,-11520,-6912,13824⟩]]]],[[[[⟨-320,2112,384,0⟩,⟨16000,2176,-10368,-640⟩],[⟨-3200,-1536,-2048,6272⟩]],[[⟨-23680,1536,31872,0⟩]]],[[[⟨-13056,-3456,13824,-3456⟩]]]],[[[[⟨-768,-8064,-3456,0⟩]]]]],[[[[[⟨40,-24,0,0⟩,⟨32,32,-16,-16⟩,⟨96,96,-96,-96⟩,⟨256,256,-384,-384⟩,⟨640,640,-1280,-1280⟩],[⟨-32,-80,0,-112⟩,⟨-192,-288,-224,320⟩,⟨-768,-1024,1664,-128⟩,⟨-2560,-3328,-256,8192⟩],[⟨480,-384,0,-96⟩,⟨0,2944,-384,-768⟩,⟨8960,-512,-4864,-7168⟩],[⟨-1024,-768,0,-1536⟩,⟨-3584,-6912,-2816,13312⟩],[⟨6272,-3712,0,256⟩]],[[⟨-32,-80,-112,0⟩,⟨-192,-288,320,-224⟩,⟨-768,-1024,-128,1664⟩,⟨-2560,-3328,8192,-256⟩],[⟨-192,768,-96,-96⟩,⟨3840,-1792,-1536,-1536⟩,⟨-512,24576,-8960,-8960⟩],[⟨-768,-1152,-1536,2688⟩,⟨-10752,-13568,21504,-11520⟩],[⟨-2560,20480,256,-3840⟩]],[[⟨480,-384,-96,0⟩,⟨0,2944,-768,-384⟩,⟨8960,-512,-7168,-4864⟩],[⟨-768,-1152,2688,-1536⟩,⟨-10752,-13568,-11520,21504⟩],[⟨14592,-14592,-3840,-3840⟩]],[[⟨-1024,-768,-1536,0⟩,⟨-3584,-6912,13312,-2816⟩],[⟨-2560,20480,-3840,256⟩]],[[⟨6272,-3712,256,0⟩]]],[[[⟨-48,0,0,144⟩,⟨-288,-192,480,0⟩,⟨-1152,-896,0,2304⟩,⟨-3840,-3072,8960,1024⟩],[⟨-672,1440,0,0⟩,⟨4992,-256,-768,-1920⟩,⟨-768,25344,-9728,-11776⟩],[⟨-1152,-896,0,6912⟩,⟨-14592,-17920,22784,-9728⟩],[⟨-8448,35072,0,-9216⟩]],[[⟨672,-288,-96,96⟩,⟨-1536,5504,-768,-1152⟩,⟨20736,-2304,-10496,-7936⟩],[⟨-2304,-1024,4992,-2688⟩,⟨-15360,-20992,-12800,57344⟩],[⟨34560,-22784,-8448,-5376⟩]],[[⟨0,-1664,-1536,1920⟩,⟨-9984,-7168,28928,-6656⟩],[⟨-16128,46336,-3072,-7680⟩]],[[⟨9984,-7936,-5376,-768⟩]]],[[[⟨960,-288,0,-288⟩,⟨0,2304,-1536,-1536⟩,⟨17920,1280,-5376,-10240⟩],[⟨-1536,-4992,0,-4992⟩,⟨-19456,-13568,-8448,39424⟩],[⟨45568,-17920,0,-17920⟩]],[[⟨0,-1536,-1536,2304⟩,⟨-13312,-13568,19968,-13568⟩],[⟨-19456,39424,-8448,-13568⟩]],[[⟨17920,-10240,-5376,1280⟩]]],[[[⟨-2560,384,0,3456⟩,⟨-8960,-8192,12544,-512⟩],[⟨-14080,38144,0,5632⟩]],[[⟨16640,-3328,256,768⟩]]],[[[⟨18816,-3456,0,-11520⟩]]]],[[[[⟨-48,0,144,0⟩,⟨-288,-192,0,480⟩,⟨-1152,-896,2304,0⟩,⟨-3840,-3072,1024,8960⟩],[⟨672,-288,96,-96⟩,⟨-1536,5504,-1152,-768⟩,⟨20736,-2304,-7936,-10496⟩],[⟨0,-1664,1920,-1536⟩,⟨-9984,-7168,-6656,28928⟩],[⟨9984,-7936,-768,-5376⟩]],[[⟨-672,1440,0,0⟩,⟨4992,-256,-1920,-768⟩,⟨-768,25344,-11776,-9728⟩],[⟨-2304,-1024,-2688,4992⟩,⟨-15360,-20992,57344,-12800⟩],[⟨-16128,46336,-7680,-3072⟩]],[[⟨-1152,-896,6912,0⟩,⟨-14592,-17920,-9728,22784⟩],[⟨34560,-22784,-5376,-8448⟩]],[[⟨-8448,35072,-9216,0⟩]]],[[[⟨-384,576,-288,-288⟩,⟨7680,-768,-1920,-1920⟩,⟨-1024,19968,-15616,-15616⟩],[⟨-3072,-1536,-3456,4992⟩,⟨-20480,-32256,40960,-25088⟩],[⟨-19456,43008,-9472,-1792⟩]],[[⟨-3072,-1536,4992,-3456⟩,⟨-20480,-32256,-25088,40960⟩],[⟨83968,-43008,-11264,-11264⟩]],[[⟨-19456,43008,-1792,-9472⟩]]],[[[⟨-1920,-1152,3456,-1152⟩,⟨-26880,-9216,-3072,42240⟩],[⟨57600,-13056,5376,-13056⟩]],[[⟨-26880,42240,-3072,-9216⟩]]],[[[⟨-7680,13824,-11520,-6912⟩]]]],[[[[⟨960,-288,-288,0⟩,⟨0,2304,-1536,-1536⟩,⟨17920,1280,-10240,-5376⟩],[⟨0,-1536,2304,-1536⟩,⟨-13312,-13568,-13568,19968⟩],[⟨17920,-10240,1280,-5376⟩]],[[⟨-1536,-4992,-4992,0⟩,⟨-19456,-13568,39424,-8448⟩],[⟨-19456,39424,-13568,-8448⟩]],[[⟨45568,-17920,-17920,0⟩]]],[[[⟨-1920,-1152,-1152,3456⟩,⟨-26880,-9216,42240,-3072⟩],[⟨-26880,42240,-9216,-3072⟩]],[[⟨57600,-13056,-13056,5376⟩]]],[[[⟨43776,-6912,-6912,-6912⟩]]]],[[[[⟨-2560,384,3456,0⟩,⟨-8960,-8192,-512,12544⟩],[⟨16640,-3328,768,256⟩]],[[⟨-14080,38144,5632,0⟩]]],[[[⟨-7680,13824,-6912,-11520⟩]]]],[[[[⟨18816,-3456,-11520,0⟩]]]]],[[[[[⟨-112,144,0,0⟩,⟨96,96,-32,-32⟩,⟨384,384,-256,-256⟩,⟨1280,1280,-1280,-1280⟩],[⟨-96,64,0,544⟩,⟨-768,-640,1664,-256⟩,⟨-3840,-4096,-1024,7936⟩],[⟨-1536,3584,0,-256⟩,⟨9984,-2816,-2816,-4352⟩],[⟨256,-3584,0,12544⟩]],[[⟨-96,64,544,0⟩,⟨-768,-640,-256,1664⟩,⟨-3840,-4096,7936,-1024⟩],[⟨2688,-2176,-256,-256⟩,⟨-6144,29696,-3584,-3584⟩],[⟨-3840,-5120,12544,-8704⟩]],[[⟨-1536,3584,-256,0⟩,⟨9984,-2816,-4352,-2816⟩],[⟨-3840,-5120,-8704,12544⟩]],[[⟨256,-3584,12544,0⟩]]],[[[⟨-128,-288,0,-480⟩,⟨-1024,-1152,-1024,1152⟩,⟨-5120,-4864,6656,-768⟩],[⟨6656,-4480,0,-1152⟩,⟨-4096,24576,-5632,-6656⟩],[⟨-11264,-15104,0,-26880⟩]],[[⟨-2048,3200,-256,-896⟩,⟨26624,-10240,-6144,-4096⟩],[⟨-4096,-12800,-18944,23552⟩]],[[⟨-7168,256,12800,-7936⟩]]],[[[⟨-2560,3456,0,384⟩,⟨16640,768,256,-3328⟩],[⟨-14080,5632,0,38144⟩]],[[⟨-8960,-512,12544,-8192⟩]]],[[[⟨512,-11520,0,-11520⟩]]]],[[[[⟨-128,-288,-480,0⟩,⟨-1024,-1152,1152,-1024⟩,⟨-5120,-4864,-768,6656⟩],[⟨-2048,3200,-896,-256⟩,⟨26624,-10240,-4096,-6144⟩],[⟨-7168,256,-7936,12800⟩]],[[⟨6656,-4480,-1152,0⟩,⟨-4096,24576,-6656,-5632⟩],[⟨-4096,-12800,23552,-18944⟩]],[[⟨-11264,-15104,-26880,0⟩]]],[[[⟨4480,-1152,384,384⟩,⟨-10240,27648,-4608,-4608⟩],[⟨-5120,-11776,25600,-16896⟩]],[[⟨-5120,-11776,-16896,25600⟩]]],[[[⟨-7680,-6912,-11520,13824⟩]]]],[[[[⟨-2560,3456,384,0⟩,⟨16640,768,-3328,256⟩],[⟨-8960,-512,-8192,12544⟩]],[[⟨-14080,5632,38144,0⟩]]],[[[⟨-7680,-6912,13824,-11520⟩]]]],[[[[⟨512,-11520,-11520,0⟩]]]]],[[[[[⟨544,-480,0,0⟩,⟨256,256,-64,-64⟩,⟨1280,1280,-640,-640⟩],[⟨-256,-960,0,-1984⟩,⟨-2560,-3712,-4736,3840⟩],[⟨12544,-12672,0,-640⟩]],[[⟨-256,-960,-1984,0⟩,⟨-2560,-3712,3840,-4736⟩],[⟨-8704,17152,-640,-640⟩]],[[⟨12544,-12672,-640,0⟩]]],[[[⟨-320,384,0,2112⟩,⟨-3200,-2048,6272,-1536⟩],[⟨-23680,31872,0,1536⟩]],[[⟨16000,-10368,-640,2176⟩]]],[[[⟨18816,-11520,0,-3456⟩]]]],[[[[⟨-320,384,2112,0⟩,⟨-3200,-2048,-1536,6272⟩],[⟨16000,-10368,2176,-640⟩]],[[⟨-23680,31872,1536,0⟩]]],[[[⟨-13056,13824,-3456,-3456⟩]]]],[[[[⟨18816,-11520,-3456,0⟩]]]]],[[[[[⟨-1984,2112,0,0⟩,⟨640,640,-128,-128⟩],[⟨-640,2048,0,8320⟩]],[[⟨-640,2048,8320,0⟩]]],[[[⟨-768,-3456,0,-8064⟩]]]],[[[[⟨-768,-3456,-8064,0⟩]]]]],[[[[[⟨8320,-8064,0,0⟩]]]]]]

def trieU1 : Trie6 :=
  [[[[[[⟨2,2,-2,-2⟩,⟨0,0,-8,-8⟩,⟨0,0,-16,-16⟩,⟨0,0,-32,-32⟩,⟨0,0,-64,-64⟩,⟨0,0,-128,-128⟩,⟨0,0,-256,-256⟩],[⟨0,-8,0,8⟩,⟨0,-16,32,16⟩,⟨0,-32,32,128⟩,⟨0,-64,384,64⟩,⟨0,-128,-128,1280⟩,⟨0,-256,4096,-1280⟩],[⟨0,32,0,-32⟩,⟨0,32,-128,-96⟩,⟨0,384,-192,-576⟩,⟨0,-128,-1920,-1024⟩,⟨0,4096,-1024,-6144⟩],[⟨0,-128,0,128⟩,⟨0,-192,512,320⟩,⟨0,-1920,640,3328⟩,⟨0,-1024,11264,3072⟩],[⟨0,512,0,-512⟩,⟨0,640,-2048,-1408⟩,⟨0,11264,-2816,-15104⟩],[⟨0,-2048,0,2048⟩,⟨0,-2816,8192,5376⟩],[⟨0,8192,0,-8192⟩]],[[⟨0,-8,8,0⟩,⟨0,-16,16,32⟩,⟨0,-32,128,32⟩,⟨0,-64,64,384⟩,⟨0,-128,1280,-128⟩,⟨0,-256,-1280,4096⟩],[⟨0,0,-32,-32⟩,⟨0,192,-160,-160⟩,⟨0,0,-768,-768⟩,⟨0,2304,-2176,-2176⟩,⟨0,-3072,-8192,-8192⟩],[⟨0,-64,128,64⟩,⟨0,-832,448,1280⟩,⟨0,-1920,6144,2432⟩,⟨0,-11264,5632,29184⟩],[⟨0,128,-512,-384⟩,⟨0,5632,-2176,-5504⟩,⟨0,3584,-29696,-20992⟩],[⟨0,-768,2048,1280⟩,⟨0,-25344,7936,30208⟩],[⟨0,2560,-8192,-5632⟩]],[[⟨0,32,-32,0⟩,⟨0,32,-96,-128⟩,⟨0,384,-576,-192⟩,⟨0,-128,-1024,-1920⟩,⟨0,4096,-6144,-1024⟩],[⟨0,-64,64,128⟩,⟨0,-832,1280,448⟩,⟨0,-1920,2432,6144⟩,⟨0,-11264,29184,5632⟩],[⟨0,768,-384,-384⟩,⟨0,1792,-5760,-5760⟩,⟨0,35840,-27648,-27648⟩],[⟨0,-2816,1280,3072⟩,⟨0,-19968,35328,20480⟩],[⟨0,16384,-5632,-12800⟩]],[[⟨0,-128,128,0⟩,⟨0,-192,320,512⟩,⟨0,-1920,3328,640⟩,⟨0,-1024,3072,11264⟩],[⟨0,128,-384,-512⟩,⟨0,5632,-5504,-2176⟩,⟨0,3584,-20992,-29696⟩],[⟨0,-2816,3072,1280⟩,⟨0,-19968,20480,35328⟩],[⟨0,7168,-12800,-12800⟩]],[[⟨0,512,-512,0⟩,⟨0,640,-1408,-2048⟩,⟨0,11264,-15104,-2816⟩],[⟨0,-768,1280,2048⟩,⟨0,-25344,30208,7936⟩],[⟨0,16384,-12800,-5632⟩]],[[⟨0,-2048,2048,0⟩,⟨0,-2816,5376,8192⟩],[⟨0,2560,-5632,-8192⟩]],[[⟨0,8192,-8192,0⟩]]],[[[⟨-8,0,0,8⟩,⟨-16,0,32,16⟩,⟨-32,0,32,128⟩,⟨-64,0,384,64⟩,⟨-128,0,-128,1280⟩,⟨-256,0,4096,-1280⟩],[⟨32,32,0,0⟩,⟨32,32,-64,-128⟩,⟨384,384,-384,-384⟩,⟨-128,-128,-1536,-2304⟩,⟨4096,4096,-5120,-4096⟩],[⟨-128,-64,0,64⟩,⟨-192,-384,384,576⟩,⟨-1920,-1536,1920,3072⟩,⟨-1024,-5120,10752,12800⟩],[⟨512,384,0,-128⟩,⟨640,1920,-1280,-3328⟩,⟨11264,10752,-11264,-12800⟩],[⟨-2048,-1280,0,768⟩,⟨-2816,-11264,5632,15104⟩],[⟨8192,5632,0,-2560⟩]],[[⟨0,0,0,0⟩,⟨96,96,-32,-32⟩,⟨0,0,-384,-384⟩,⟨1152,1152,-1152,-1152⟩,⟨-1536,-1536,-5632,-5632⟩],[⟨-64,-64,64,64⟩,⟨-512,-384,512,640⟩,⟨-1536,-2304,3840,4096⟩,⟨-6656,-6656,15872,17920⟩],[⟨128,384,-128,-384⟩,⟨4224,3456,-3456,-3200⟩,⟨3072,18432,-21504,-34816⟩],[⟨-768,-2304,768,2304⟩,⟨-19968,-16896,18944,17920⟩],[⟨2560,11776,-2560,-11776⟩]],[[⟨0,0,0,0⟩,⟨-320,-256,256,192⟩,⟨-384,-768,1664,1536⟩,⟨-4608,-4608,8704,7680⟩],[⟨384,256,-256,-128⟩,⟨896,2688,-2560,-3072⟩,⟨17920,15360,-23552,-19968⟩],[⟨-1536,-1280,1536,768⟩,⟨-13312,-25088,16384,29184⟩],[⟨10752,6656,-9216,-6144⟩]],[[⟨0,0,0,0⟩,⟨1408,1152,-896,-640⟩,⟨512,4608,-8704,-6656⟩],[⟨-1280,-1280,768,768⟩,⟨-6656,-11776,16896,9728⟩],[⟨3584,10752,-4608,-5632⟩]],[[⟨0,0,0,0⟩,⟨-5376,-4608,3584,2816⟩],[⟨5632,4096,-4096,-2560⟩]],[[⟨0,0,0,0⟩]]],[[[⟨32,0,0,-32⟩,⟨32,0,-128,-96⟩,⟨384,0,-192,-576⟩,⟨-128,0,-1920,-1024⟩,⟨4096,0,-1024,-6144⟩],[⟨-64,-128,0,64⟩,⟨-384,-192,384,576⟩,⟨-1536,-1920,1920,3072⟩,⟨-5120,-1024,10752,12800⟩],[⟨384,384,0,-768⟩,⟨1920,1920,-3072,-2304⟩,⟨10752,10752,-7680,-29184⟩],[⟨-1280,-3072,0,2816⟩,⟨-11264,-7680,12800,15360⟩],[⟨5632,12800,0,-16384⟩]],[[⟨0,0,0,0⟩,⟨-256,-320,192,256⟩,⟨-768,-384,1536,1664⟩,⟨-4608,-4608,7680,8704⟩],[⟨256,128,-384,-256⟩,⟨2304,2304,-1920,-4736⟩,⟨12288,10752,-26112,-19456⟩],[⟨-1536,-768,1536,1280⟩,⟨-13824,-27648,13824,32768⟩],[⟨9216,6144,-10752,-6656⟩]],[[⟨0,0,0,0⟩,⟨896,896,-1152,-1152⟩,⟨4096,4096,-7680,-7680⟩],[⟨-768,-1280,768,1280⟩,⟨-10240,-9728,16384,12800⟩],[⟨3584,10752,-3584,-10752⟩]],[[⟨0,0,0,0⟩,⟨-3584,-4096,4096,4608⟩],[⟨4096,3072,-5120,-4096⟩]],[[⟨0,0,0,0⟩]]],[[[⟨-128,0,0,128⟩,⟨-192,0,512,320⟩,⟨-1920,0,640,3328⟩,⟨-1024,0,11264,3072⟩],[⟨384,512,0,-128⟩,⟨1920,640,-1280,-3328⟩,⟨10752,11264,-11264,-12800⟩],[⟨-3072,-1280,0,2816⟩,⟨-7680,-11264,12800,15360⟩],[⟨12800,12800,0,-7168⟩]],[[⟨0,0,0,0⟩,⟨1152,1408,-640,-896⟩,⟨4608,512,-6656,-8704⟩],[⟨-768,-768,1280,1280⟩,⟨-16896,-7680,8704,19968⟩],[⟨4608,5632,-3584,-10752⟩]],[[⟨0,0,0,0⟩,⟨-4096,-3584,4608,4096⟩],[⟨5120,4096,-4096,-3072⟩]],[[⟨0,0,0,0⟩]]],[[[⟨512,0,0,-512⟩,⟨640,0,-2048,-1408⟩,⟨11264,0,-2816,-15104⟩],[⟨-1280,-2048,0,768⟩,⟨-11264,-2816,5632,15104⟩],[⟨12800,5632,0,-16384⟩]],[[⟨0,0,0,0⟩,⟨-4608,-5376,2816,3584⟩],[⟨4096,2560,-5632,-4096⟩]],[[⟨0,0,0,0⟩]]],[[[⟨-2048,0,0,2048⟩,⟨-2816,0,8192,5376⟩],[⟨5632,8192,0,-2560⟩]],[[⟨0,0,0,0⟩]]],[[[⟨8192,0,0,-8192⟩]]]],[[[[⟨-8,0,8,0⟩,⟨-16,0,16,32⟩,⟨-32,0,128,32⟩,⟨-64,0,64,384⟩,⟨-128,0,1280,-128⟩,⟨-256,0,-1280,4096⟩],[⟨0,0,0,0⟩,⟨96,96,-32,-32⟩,⟨0,0,-384,-384⟩,⟨1152,1152,-1152,-1152⟩,⟨-1536,-1536,-5632,-5632⟩],[⟨0,0,0,0⟩,⟨-320,-256,192,256⟩,⟨-384,-768,1536,1664⟩,⟨-4608,-4608,7680,8704⟩],[⟨0,0,0,0⟩,⟨1408,1152,-640,-896⟩,⟨512,4608,-6656,-8704⟩],[⟨0,0,0,0⟩,⟨-5376,-4608,2816,3584⟩],[⟨0,0,0,0⟩]],[[⟨32,32,0,0⟩,⟨32,32,-128,-64⟩,⟨384,384,-384,-384⟩,⟨-128,-128,-2304,-1536⟩,⟨4096,4096,-4096,-5120⟩],[⟨-64,-64,64,64⟩,⟨-512,-384,640,512⟩,⟨-1536,-2304,4096,3840⟩,⟨-6656,-6656,17920,15872⟩],[⟨384,256,-128,-256⟩,⟨896,2688,-3072,-2560⟩,⟨17920,15360,-19968,-23552⟩],[⟨-1280,-1280,768,768⟩,⟨-6656,-11776,9728,16896⟩],[⟨5632,4096,-2560,-4096⟩]],[[⟨-128,-64,64,0⟩,⟨-192,-384,576,384⟩,⟨-1920,-1536,3072,1920⟩,⟨-1024,-5120,12800,10752⟩],[⟨128,384,-384,-128⟩,⟨4224,3456,-3200,-3456⟩,⟨3072,18432,-34816,-21504⟩],[⟨-1536,-1280,768,1536⟩,⟨-13312,-25088,29184,16384⟩],[⟨3584,10752,-5632,-4608⟩]],[[⟨512,384,-128,0⟩,⟨640,1920,-3328,-1280⟩,⟨11264,10752,-12800,-11264⟩],[⟨-768,-2304,2304,768⟩,⟨-19968,-16896,17920,18944⟩],[⟨10752,6656,-6144,-9216⟩]],[[⟨-2048,-1280,768,0⟩,⟨-2816,-11264,15104,5632⟩],[⟨2560,11776,-11776,-2560⟩]],[[⟨8192,5632,-2560,0⟩]]],[[[⟨0,0,-32,-32⟩,⟨192,0,-160,-160⟩,⟨0,0,-768,-768⟩,⟨2304,0,-2176,-2176⟩,⟨-3072,0,-8192,-8192⟩],[⟨-64,-64,64,64⟩,⟨-384,-512,512,640⟩,⟨-2304,-1536,3840,4096⟩,⟨-6656,-6656,15872,17920⟩],[⟨128,256,-384,-256⟩,⟨2304,2304,-1920,-4736⟩,⟨10752,12288,-26112,-19456⟩],[⟨-768,-768,1280,1280⟩,⟨-7680,-16896,8704,19968⟩],[⟨2560,4096,-5632,-4096⟩]],[[⟨-64,-64,64,64⟩,⟨-384,-512,640,512⟩,⟨-2304,-1536,4096,3840⟩,⟨-6656,-6656,17920,15872⟩],[⟨512,512,-512,-512⟩,⟨3584,3584,-6656,-6656⟩,⟨22528,22528,-40960,-40960⟩],[⟨-1792,-3328,1792,3328⟩,⟨-23040,-26112,40448,33280⟩],[⟨7168,17408,-7168,-17408⟩]],[[⟨128,256,-256,-384⟩,⟨2304,2304,-4736,-1920⟩,⟨10752,12288,-19456,-26112⟩],[⟨-1792,-3328,3328,1792⟩,⟨-23040,-26112,33280,40448⟩],[⟨13312,14336,-18944,-18944⟩]],[[⟨-768,-768,1280,1280⟩,⟨-7680,-16896,19968,8704⟩],[⟨7168,17408,-17408,-7168⟩]],[[⟨2560,4096,-4096,-5632⟩]]],[[[⟨-64,0,128,64⟩,⟨-832,0,448,1280⟩,⟨-1920,0,6144,2432⟩,⟨-11264,0,5632,29184⟩],[⟨384,128,-128,-384⟩,⟨3456,4224,-3456,-3200⟩,⟨18432,3072,-21504,-34816⟩],[⟨-768,-1536,1536,1280⟩,⟨-27648,-13824,13824,32768⟩],[⟨5632,4608,-3584,-10752⟩]],[[⟨256,384,-128,-256⟩,⟨2688,896,-3072,-2560⟩,⟨15360,17920,-19968,-23552⟩],[⟨-3328,-1792,1792,3328⟩,⟨-26112,-23040,40448,33280⟩],[⟨18944,18944,-13312,-14336⟩]],[[⟨-1280,-768,1280,768⟩,⟨-9728,-10240,12800,16384⟩],[⟨10240,10240,-10240,-10240⟩]],[[⟨4096,5120,-3072,-4096⟩]]],[[[⟨128,0,-512,-384⟩,⟨5632,0,-2176,-5504⟩,⟨3584,0,-29696,-20992⟩],[⟨-2304,-768,768,2304⟩,⟨-16896,-19968,18944,17920⟩],[⟨6144,9216,-10752,-6656⟩]],[[⟨-1280,-1280,768,768⟩,⟨-11776,-6656,9728,16896⟩],[⟨17408,7168,-7168,-17408⟩]],[[⟨3072,4096,-4096,-5120⟩]]],[[[⟨-768,0,2048,1280⟩,⟨-25344,0,7936,30208⟩],[⟨11776,2560,-2560,-11776⟩]],[[⟨4096,5632,-2560,-4096⟩]]],[[[⟨2560,0,-8192,-5632⟩]]]],[[[[⟨32,0,-32,0⟩,⟨32,0,-96,-128⟩,⟨384,0,-576,-192⟩,⟨-128,0,-1024,-1920⟩,⟨4096,0,-6144,-1024⟩],[⟨0,0,0,0⟩,⟨-256,-320,256,192⟩,⟨-768,-384,1664,1536⟩,⟨-4608,-4608,8704,7680⟩],[⟨0,0,0,0⟩,⟨896,896,-1152,-1152⟩,⟨4096,4096,-7680,-7680⟩],[⟨0,0,0,0⟩,⟨-3584,-4096,4608,4096⟩],[⟨0,0,0,0⟩]],[[⟨-64,-128,64,0⟩,⟨-384,-192,576,384⟩,⟨-1536,-1920,3072,1920⟩,⟨-5120,-1024,12800,10752⟩],[⟨256,128,-256,-384⟩,⟨2304,2304,-4736,-1920⟩,⟨12288,10752,-19456,-26112⟩],[⟨-768,-1280,1280,768⟩,⟨-10240,-9728,12800,16384⟩],[⟨4096,3072,-4096,-5120⟩]],[[⟨384,384,-768,0⟩,⟨1920,1920,-2304,-3072⟩,⟨10752,10752,-29184,-7680⟩],[⟨-1536,-768,1280,1536⟩,⟨-13824,-27648,32768,13824⟩],[⟨3584,10752,-10752,-3584⟩]],[[⟨-1280,-3072,2816,0⟩,⟨-11264,-7680,15360,12800⟩],[⟨9216,6144,-6656,-10752⟩]],[[⟨5632,12800,-16384,0⟩]]],[[[⟨-64,0,64,128⟩,⟨-832,0,1280,448⟩,⟨-1920,0,2432,6144⟩,⟨-11264,0,29184,5632⟩],[⟨256,384,-256,-128⟩,⟨2688,896,-2560,-3072⟩,⟨15360,17920,-23552,-19968⟩],[⟨-1280,-768,768,1280⟩,⟨-9728,-10240,16384,12800⟩],[⟨4096,5120,-4096,-3072⟩]],[[⟨384,128,-384,-128⟩,⟨3456,4224,-3200,-3456⟩,⟨18432,3072,-34816,-21504⟩],[⟨-3328,-1792,3328,1792⟩,⟨-26112,-23040,33280,40448⟩],[⟨10240,10240,-10240,-10240⟩]],[[⟨-768,-1536,1280,1536⟩,⟨-27648,-13824,32768,13824⟩],[⟨18944,18944,-14336,-13312⟩]],[[⟨5632,4608,-10752,-3584⟩]]],[[[⟨768,0,-384,-384⟩,⟨1792,0,-5760,-5760⟩,⟨35840,0,-27648,-27648⟩],[⟨-1280,-1536,1536,768⟩,⟨-25088,-13312,16384,29184⟩],[⟨10752,3584,-3584,-10752⟩]],[[⟨-1280,-1536,768,1536⟩,⟨-25088,-13312,29184,16384⟩],[⟨14336,13312,-18944,-18944⟩]],[[⟨10752,3584,-10752,-3584⟩]]],[[[⟨-2816,0,1280,3072⟩,⟨-19968,0,35328,20480⟩],[⟨6656,10752,-9216,-6144⟩]],[[⟨10752,3584,-5632,-4608⟩]]],[[[⟨16384,0,-5632,-12800⟩]]]],[[[[⟨-128,0,128,0⟩,⟨-192,0,320,512⟩,⟨-1920,0,3328,640⟩,⟨-1024,0,3072,11264⟩],[⟨0,0,0,0⟩,⟨1152,1408,-896,-640⟩,⟨4608,512,-8704,-6656⟩],[⟨0,0,0,0⟩,⟨-4096,-3584,4096,4608⟩],[⟨0,0,0,0⟩]],[[⟨384,512,-128,0⟩,⟨1920,640,-3328,-1280⟩,⟨10752,11264,-12800,-11264⟩],[⟨-768,-768,1280,1280⟩,⟨-16896,-7680,19968,8704⟩],[⟨5120,4096,-3072,-4096⟩]],[[⟨-3072,-1280,2816,0⟩,⟨-7680,-11264,15360,12800⟩],[⟨4608,5632,-10752,-3584⟩]],[[⟨12800,12800,-7168,0⟩]]],[[[⟨128,0,-384,-512⟩,⟨5632,0,-5504,-2176⟩,⟨3584,0,-20992,-29696⟩],[⟨-1280,-1280,768,768⟩,⟨-11776,-6656,16896,9728⟩],[⟨3072,4096,-5120,-4096⟩]],[[⟨-2304,-768,2304,768⟩,⟨-16896,-19968,17920,18944⟩],[⟨17408,7168,-17408,-7168⟩]],[[⟨6144,9216,-6656,-10752⟩]]],[[[⟨-2816,0,3072,1280⟩,⟨-19968,0,20480,35328⟩],[⟨10752,3584,-4608,-5632⟩]],[[⟨6656,10752,-6144,-9216⟩]]],[[[⟨7168,0,-12800,-12800⟩]]]],[[[[⟨512,0,-512,0⟩,⟨640,0,-1408,-2048⟩,⟨11264,0,-15104,-2816⟩],[⟨0,0,0,0⟩,⟨-4608,-5376,3584,2816⟩],[⟨0,0,0,0⟩]],[[⟨-1280,-2048,768,0⟩,⟨-11264,-2816,15104,5632⟩],[⟨4096,2560,-4096,-5632⟩]],[[⟨12800,5632,-16384,0⟩]]],[[[⟨-768,0,1280,2048⟩,⟨-25344,0,30208,7936⟩],[⟨4096,5632,-4096,-2560⟩]],[[⟨11776,2560,-11776,-2560⟩]]],[[[⟨16384,0,-12800,-5632⟩]]]],[[[[⟨-2048,0,2048,0⟩,⟨-2816,0,5376,8192⟩],[⟨0,0,0,0⟩]],[[⟨5632,8192,-2560,0⟩]]],[[[⟨2560,0,-5632,-8192⟩]]]],[[[[⟨8192,0,-8192,0⟩]]]]],[[[[[⟨8,8,0,0⟩,⟨16,16,-16,-16⟩,⟨32,32,-64,-64⟩,⟨64,64,-192,-192⟩,⟨128,128,-512,-512⟩,⟨256,256,-1280,-1280⟩],[⟨-32,-16,0,16⟩,⟨-96,-96,96,96⟩,⟨-256,-320,384,576⟩,⟨-640,-896,1920,1664⟩,⟨-1536,-2304,4608,6912⟩],[⟨128,96,0,-32⟩,⟨320,576,-320,-576⟩,⟨1920,2304,-2304,-2944⟩,⟨2560,7680,-10752,-13824⟩],[⟨-512,-320,0,192⟩,⟨-1408,-2944,1408,2944⟩,⟨-9728,-12800,11776,15872⟩],[⟨2048,1408,0,-640⟩,⟨5376,14592,-5376,-14592⟩],[⟨-8192,-5376,0,2816⟩]],[[⟨-32,-16,16,0⟩,⟨-96,-96,96,96⟩,⟨-256,-320,576,384⟩,⟨-640,-896,1664,1920⟩,⟨-1536,-2304,6912,4608⟩],[⟨64,128,-32,-32⟩,⟨896,896,-640,-640⟩,⟨1536,3840,-4736,-4736⟩,⟨11264,13312,-20480,-20480⟩],[⟨-384,-576,192,384⟩,⟨-4224,-5248,4224,4224⟩,⟨-14336,-29696,28160,37376⟩],[⟨1280,3328,-640,-1920⟩,⟨24576,25600,-21504,-24576⟩],[⟨-5632,-15104,2816,11264⟩]],[[⟨128,96,-32,0⟩,⟨320,576,-576,-320⟩,⟨1920,2304,-2944,-2304⟩,⟨2560,7680,-13824,-10752⟩],[⟨-384,-576,384,192⟩,⟨-4224,-5248,4224,4224⟩,⟨-14336,-29696,37376,28160⟩],[⟨3072,2304,-1920,-1920⟩,⟨16896,45568,-29184,-29184⟩],[⟨-12800,-15360,11264,7680⟩]],[[⟨-512,-320,192,0⟩,⟨-1408,-2944,2944,1408⟩,⟨-9728,-12800,15872,11776⟩],[⟨1280,3328,-1920,-640⟩,⟨24576,25600,-24576,-21504⟩],[⟨-12800,-15360,7680,11264⟩]],[[⟨2048,1408,-640,0⟩,⟨5376,14592,-14592,-5376⟩],[⟨-5632,-15104,11264,2816⟩]],[[⟨-8192,-5376,2816,0⟩]]],[[[⟨-16,-32,0,16⟩,⟨-96,-96,96,96⟩,⟨-320,-256,384,576⟩,⟨-896,-640,1920,1664⟩,⟨-2304,-1536,4608,6912⟩],[⟨160,160,0,-192⟩,⟨640,640,-896,-896⟩,⟨3456,3456,-3072,-5888⟩,⟨8192,8192,-21504,-19456⟩],[⟨-448,-1280,0,832⟩,⟨-4224,-4224,4224,5248⟩,⟨-18432,-30720,19968,40448⟩],[⟨2176,5504,0,-5632⟩,⟨21504,24576,-24576,-25600⟩],[⟨-7936,-30208,0,25344⟩]],[[⟨32,32,-96,-96⟩,⟨640,640,-640,-640⟩,⟨1920,1920,-3968,-3968⟩,⟨10240,10240,-16384,-16384⟩],[⟨-512,-640,512,384⟩,⟨-4864,-7936,4864,7936⟩,⟨-28160,-32256,47616,41472⟩],[⟨3456,3200,-4224,-3456⟩,⟨30720,63488,-30720,-63488⟩],[⟨-18944,-17920,19968,16896⟩]],[[⟨-192,-256,256,320⟩,⟨-2176,-3712,3712,2176⟩,⟨-13312,-15360,20480,23552⟩],[⟨1920,4736,-2304,-2304⟩,⟨30720,33792,-43008,-41984⟩],[⟨-13824,-32768,13824,27648⟩]],[[⟨640,896,-1152,-1408⟩,⟨9216,19456,-19456,-9216⟩],[⟨-8704,-19968,16896,7680⟩]],[[⟨-2816,-3584,4608,5376⟩]]],[[[⟨96,128,0,-32⟩,⟨576,320,-320,-576⟩,⟨2304,1920,-2304,-2944⟩,⟨7680,2560,-10752,-13824⟩],[⟨-1280,-448,0,832⟩,⟨-4224,-4224,4224,5248⟩,⟨-30720,-18432,19968,40448⟩],[⟨5760,5760,0,-1792⟩,⟨29184,29184,-16896,-45568⟩],[⟨-35328,-20480,0,19968⟩]],[[⟨-256,-192,320,256⟩,⟨-3712,-2176,2176,3712⟩,⟨-15360,-13312,23552,20480⟩],[⟨2560,3072,-896,-2688⟩,⟨43008,41984,-30720,-33792⟩],[⟨-16384,-29184,13312,25088⟩]],[[⟨1152,1152,-896,-896⟩,⟨12800,12800,-12800,-12800⟩],[⟨-16384,-12800,10240,9728⟩]],[[⟨-4608,-4096,4096,3584⟩]]],[[[⟨-320,-512,0,192⟩,⟨-2944,-1408,1408,2944⟩,⟨-12800,-9728,11776,15872⟩],[⟨5504,2176,0,-5632⟩,⟨24576,21504,-24576,-25600⟩],[⟨-20480,-35328,0,19968⟩]],[[⟨896,640,-1408,-1152⟩,⟨19456,9216,-9216,-19456⟩],[⟨-16896,-9728,6656,11776⟩]],[[⟨-4096,-4608,3584,4096⟩]]],[[[⟨1408,2048,0,-640⟩,⟨14592,5376,-5376,-14592⟩],[⟨-30208,-7936,0,25344⟩]],[[⟨-3584,-2816,5376,4608⟩]]],[[[⟨-5376,-8192,0,2816⟩]]]],[[[[⟨-16,-32,16,0⟩,⟨-96,-96,96,96⟩,⟨-320,-256,576,384⟩,⟨-896,-640,1664,1920⟩,⟨-2304,-1536,6912,4608⟩],[⟨32,32,-96,-96⟩,⟨640,640,-640,-640⟩,⟨1920,1920,-3968,-3968⟩,⟨10240,10240,-16384,-16384⟩],[⟨-192,-256,320,256⟩,⟨-2176,-3712,2176,3712⟩,⟨-13312,-15360,23552,20480⟩],[⟨640,896,-1408,-1152⟩,⟨9216,19456,-9216,-19456⟩],[⟨-2816,-3584,5376,4608⟩]],[[⟨160,160,-192,0⟩,⟨640,640,-896,-896⟩,⟨3456,3456,-5888,-3072⟩,⟨8192,8192,-19456,-21504⟩],[⟨-512,-640,384,512⟩,⟨-4864,-7936,7936,4864⟩,⟨-28160,-32256,41472,47616⟩],[⟨1920,4736,-2304,-2304⟩,⟨30720,33792,-41984,-43008⟩],[⟨-8704,-19968,7680,16896⟩]],[[⟨-448,-1280,832,0⟩,⟨-4224,-4224,5248,4224⟩,⟨-18432,-30720,40448,19968⟩],[⟨3456,3200,-3456,-4224⟩,⟨30720,63488,-63488,-30720⟩],[⟨-13824,-32768,27648,13824⟩]],[[⟨2176,5504,-5632,0⟩,⟨21504,24576,-25600,-24576⟩],[⟨-18944,-17920,16896,19968⟩]],[[⟨-7936,-30208,25344,0⟩]]],[[[⟨128,64,-32,-32⟩,⟨896,896,-640,-640⟩,⟨3840,1536,-4736,-4736⟩,⟨13312,11264,-20480,-20480⟩],[⟨-640,-512,512,384⟩,⟨-7936,-4864,4864,7936⟩,⟨-32256,-28160,47616,41472⟩],[⟨3072,2560,-896,-2688⟩,⟨41984,43008,-30720,-33792⟩],[⟨-9728,-16896,6656,11776⟩]],[[⟨-640,-512,384,512⟩,⟨-7936,-4864,7936,4864⟩,⟨-32256,-28160,41472,47616⟩],[⟨6656,6656,-3584,-3584⟩,⟨59392,59392,-59392,-59392⟩],[⟨-40448,-33280,23040,26112⟩]],[[⟨3072,2560,-2688,-896⟩,⟨41984,43008,-33792,-30720⟩],[⟨-40448,-33280,26112,23040⟩]],[[⟨-9728,-16896,11776,6656⟩]]],[[[⟨-576,-384,192,384⟩,⟨-5248,-4224,4224,4224⟩,⟨-29696,-14336,28160,37376⟩],[⟨3200,3456,-4224,-3456⟩,⟨63488,30720,-30720,-63488⟩],[⟨-29184,-16384,13312,25088⟩]],[[⟨4736,1920,-2304,-2304⟩,⟨33792,30720,-41984,-43008⟩],[⟨-33280,-40448,23040,26112⟩]],[[⟨-12800,-16384,9728,10240⟩]]],[[[⟨3328,1280,-640,-1920⟩,⟨25600,24576,-21504,-24576⟩],[⟨-17920,-18944,19968,16896⟩]],[[⟨-19968,-8704,7680,16896⟩]]],[[[⟨-15104,-5632,2816,11264⟩]]]],[[[[⟨96,128,-32,0⟩,⟨576,320,-576,-320⟩,⟨2304,1920,-2944,-2304⟩,⟨7680,2560,-13824,-10752⟩],[⟨-256,-192,256,320⟩,⟨-3712,-2176,3712,2176⟩,⟨-15360,-13312,20480,23552⟩],[⟨1152,1152,-896,-896⟩,⟨12800,12800,-12800,-12800⟩],[⟨-4608,-4096,3584,4096⟩]],[[⟨-1280,-448,832,0⟩,⟨-4224,-4224,5248,4224⟩,⟨-30720,-18432,40448,19968⟩],[⟨2560,3072,-2688,-896⟩,⟨43008,41984,-33792,-30720⟩],[⟨-16384,-12800,9728,10240⟩]],[[⟨5760,5760,-1792,0⟩,⟨29184,29184,-45568,-16896⟩],[⟨-16384,-29184,25088,13312⟩]],[[⟨-35328,-20480,19968,0⟩]]],[[[⟨-576,-384,384,192⟩,⟨-5248,-4224,4224,4224⟩,⟨-29696,-14336,37376,28160⟩],[⟨4736,1920,-2304,-2304⟩,⟨33792,30720,-43008,-41984⟩],[⟨-12800,-16384,10240,9728⟩]],[[⟨3200,3456,-3456,-4224⟩,⟨63488,30720,-63488,-30720⟩],[⟨-33280,-40448,26112,23040⟩]],[[⟨-29184,-16384,25088,13312⟩]]],[[[⟨2304,3072,-1920,-1920⟩,⟨45568,16896,-29184,-29184⟩],[⟨-32768,-13824,13824,27648⟩]],[[⟨-32768,-13824,27648,13824⟩]]],[[[⟨-15360,-12800,11264,7680⟩]]]],[[[[⟨-320,-512,192,0⟩,⟨-2944,-1408,2944,1408⟩,⟨-12800,-9728,15872,11776⟩],[⟨896,640,-1152,-1408⟩,⟨19456,9216,-19456,-9216⟩],[⟨-4096,-4608,4096,3584⟩]],[[⟨5504,2176,-5632,0⟩,⟨24576,21504,-25600,-24576⟩],[⟨-16896,-9728,11776,6656⟩]],[[⟨-20480,-35328,19968,0⟩]]],[[[⟨3328,1280,-1920,-640⟩,⟨25600,24576,-24576,-21504⟩],[⟨-19968,-8704,16896,7680⟩]],[[⟨-17920,-18944,16896,19968⟩]]],[[[⟨-15360,-12800,7680,11264⟩]]]],[[[[⟨1408,2048,-640,0⟩,⟨14592,5376,-14592,-5376⟩],[⟨-3584,-2816,4608,5376⟩]],[[⟨-30208,-7936,25344,0⟩]]],[[[⟨-15104,-5632,11264,2816⟩]]]],[[[[⟨-5376,-8192,2816,0⟩]]]]],[[[[[⟨16,16,0,0⟩,⟨64,64,-32,-32⟩,⟨192,192,-192,-192⟩,⟨512,512,-768,-768⟩,⟨1280,1280,-2560,-2560⟩],[⟨-32,-128,0,32⟩,⟨-384,-576,256,320⟩,⟨-1664,-2176,1664,2176⟩,⟨-5632,-7168,8704,9216⟩],[⟨192,576,0,-384⟩,⟨2304,2944,-1920,-2304⟩,⟨10240,17408,-10240,-17408⟩],[⟨-640,-3328,0,1920⟩,⟨-11776,-15872,9728,12800⟩],[⟨2816,15104,0,-11264⟩]],[[⟨-32,-128,32,0⟩,⟨-384,-576,320,256⟩,⟨-1664,-2176,2176,1664⟩,⟨-5632,-7168,9216,8704⟩],[⟨384,384,-384,-384⟩,⟨3072,5888,-3456,-3456⟩,⟨19456,23552,-24576,-24576⟩],[⟨-1920,-3072,1920,1536⟩,⟨-19968,-40448,18432,30720⟩],[⟨11264,12800,-11264,-10752⟩]],[[⟨192,576,-384,0⟩,⟨2304,2944,-2304,-1920⟩,⟨10240,17408,-17408,-10240⟩],[⟨-1920,-3072,1536,1920⟩,⟨-19968,-40448,30720,18432⟩],[⟨7680,29184,-10752,-10752⟩]],[[⟨-640,-3328,1920,0⟩,⟨-11776,-15872,12800,9728⟩],[⟨11264,12800,-10752,-11264⟩]],[[⟨2816,15104,-11264,0⟩]]],[[[⟨-128,-32,0,32⟩,⟨-576,-384,256,320⟩,⟨-2176,-1664,1664,2176⟩,⟨-7168,-5632,8704,9216⟩],[⟨768,768,0,0⟩,⟨4736,4736,-1536,-3840⟩,⟨24576,24576,-19456,-23552⟩],[⟨-6144,-2432,0,1920⟩,⟨-28160,-37376,14336,29696⟩],[⟨29696,20992,0,-3584⟩]],[[⟨384,384,0,0⟩,⟨3968,3968,-1920,-1920⟩,⟨18432,18432,-18432,-18432⟩],[⟨-3840,-4096,1536,2304⟩,⟨-47616,-41472,28160,32256⟩],[⟨21504,34816,-3072,-18432⟩]],[[⟨-1536,-1664,768,384⟩,⟨-23552,-20480,15360,13312⟩],[⟨26112,19456,-12288,-10752⟩]],[[⟨6656,8704,-4608,-512⟩]]],[[[⟨576,192,0,-384⟩,⟨2944,2304,-1920,-2304⟩,⟨17408,10240,-10240,-17408⟩],[⟨-2432,-6144,0,1920⟩,⟨-37376,-28160,14336,29696⟩],[⟨27648,27648,0,-35840⟩]],[[⟨-1664,-1536,384,768⟩,⟨-20480,-23552,13312,15360⟩],[⟨23552,19968,-17920,-15360⟩]],[[⟨7680,7680,-4096,-4096⟩]]],[[[⟨-3328,-640,0,1920⟩,⟨-15872,-11776,9728,12800⟩],[⟨20992,29696,0,-3584⟩]],[[⟨8704,6656,-512,-4608⟩]]],[[[⟨15104,2816,0,-11264⟩]]]],[[[[⟨-128,-32,32,0⟩,⟨-576,-384,320,256⟩,⟨-2176,-1664,2176,1664⟩,⟨-7168,-5632,9216,8704⟩],[⟨384,384,0,0⟩,⟨3968,3968,-1920,-1920⟩,⟨18432,18432,-18432,-18432⟩],[⟨-1536,-1664,384,768⟩,⟨-23552,-20480,13312,15360⟩],[⟨6656,8704,-512,-4608⟩]],[[⟨768,768,0,0⟩,⟨4736,4736,-3840,-1536⟩,⟨24576,24576,-23552,-19456⟩],[⟨-3840,-4096,2304,1536⟩,⟨-47616,-41472,32256,28160⟩],[⟨26112,19456,-10752,-12288⟩]],[[⟨-6144,-2432,1920,0⟩,⟨-28160,-37376,29696,14336⟩],[⟨21504,34816,-18432,-3072⟩]],[[⟨29696,20992,-3584,0⟩]]],[[[⟨384,384,-384,-384⟩,⟨5888,3072,-3456,-3456⟩,⟨23552,19456,-24576,-24576⟩],[⟨-4096,-3840,1536,2304⟩,⟨-41472,-47616,28160,32256⟩],[⟨19968,23552,-17920,-15360⟩]],[[⟨-4096,-3840,2304,1536⟩,⟨-41472,-47616,32256,28160⟩],[⟨40960,40960,-22528,-22528⟩]],[[⟨19968,23552,-15360,-17920⟩]]],[[[⟨-3072,-1920,1920,1536⟩,⟨-40448,-19968,18432,30720⟩],[⟨34816,21504,-3072,-18432⟩]],[[⟨19456,26112,-10752,-12288⟩]]],[[[⟨12800,11264,-11264,-10752⟩]]]],[[[[⟨576,192,-384,0⟩,⟨2944,2304,-2304,-1920⟩,⟨17408,10240,-17408,-10240⟩],[⟨-1664,-1536,768,384⟩,⟨-20480,-23552,15360,13312⟩],[⟨7680,7680,-4096,-4096⟩]],[[⟨-2432,-6144,1920,0⟩,⟨-37376,-28160,29696,14336⟩],[⟨23552,19968,-15360,-17920⟩]],[[⟨27648,27648,-35840,0⟩]]],[[[⟨-3072,-1920,1536,1920⟩,⟨-40448,-19968,30720,18432⟩],[⟨19456,26112,-12288,-10752⟩]],[[⟨34816,21504,-18432,-3072⟩]]],[[[⟨29184,7680,-10752,-10752⟩]]]],[[[[⟨-3328,-640,1920,0⟩,⟨-15872,-11776,12800,9728⟩],[⟨8704,6656,-4608,-512⟩]],[[⟨20992,29696,-3584,0⟩]]],[[[⟨12800,11264,-10752,-11264⟩]]]],[[[[⟨15104,2816,-11264,0⟩]]]]],[[[[[⟨32,32,0,0⟩,⟨192,192,-64,-64⟩,⟨768,768,-512,-512⟩,⟨2560,2560,-2560,-2560⟩],[⟨-384,-64,0,64⟩,⟨-1920,-1664,640,896⟩,⟨-8704,-9216,5632,7168⟩],[⟨1920,1024,0,128⟩,⟨10752,13824,-2560,-7680⟩],[⟨-11264,-3072,0,1024⟩]],[[⟨-384,-64,64,0⟩,⟨-1920,-1664,896,640⟩,⟨-8704,-9216,7168,5632⟩],[⟨1536,2304,128,128⟩,⟨21504,19456,-8192,-8192⟩],[⟨-10752,-12800,1024,5120⟩]],[[⟨1920,1024,128,0⟩,⟨10752,13824,-7680,-2560⟩],[⟨-10752,-12800,5120,1024⟩]],[[⟨-11264,-3072,1024,0⟩]]],[[[⟨-64,-384,0,64⟩,⟨-1664,-1920,640,896⟩,⟨-9216,-8704,5632,7168⟩],[⟨2176,2176,0,-2304⟩,⟨20480,20480,-11264,-13312⟩],[⟨-5632,-29184,0,11264⟩]],[[⟨1152,1152,-1152,-1152⟩,⟨16384,16384,-10240,-10240⟩],[⟨-15872,-17920,6656,6656⟩]],[[⟨-7680,-8704,4608,4608⟩]]],[[[⟨1024,1920,0,128⟩,⟨13824,10752,-2560,-7680⟩],[⟨-29184,-5632,0,11264⟩]],[[⟨-8704,-7680,4608,4608⟩]]],[[[⟨-3072,-11264,0,1024⟩]]]],[[[[⟨-64,-384,64,0⟩,⟨-1664,-1920,896,640⟩,⟨-9216,-8704,7168,5632⟩],[⟨1152,1152,-1152,-1152⟩,⟨16384,16384,-10240,-10240⟩],[⟨-7680,-8704,4608,4608⟩]],[[⟨2176,2176,-2304,0⟩,⟨20480,20480,-13312,-11264⟩],[⟨-15872,-17920,6656,6656⟩]],[[⟨-5632,-29184,11264,0⟩]]],[[[⟨2304,1536,128,128⟩,⟨19456,21504,-8192,-8192⟩],[⟨-17920,-15872,6656,6656⟩]],[[⟨-17920,-15872,6656,6656⟩]]],[[[⟨-12800,-10752,1024,5120⟩]]]],[[[[⟨1024,1920,128,0⟩,⟨13824,10752,-7680,-2560⟩],[⟨-8704,-7680,4608,4608⟩]],[[⟨-29184,-5632,11264,0⟩]]],[[[⟨-12800,-10752,5120,1024⟩]]]],[[[[⟨-3072,-11264,1024,0⟩]]]]],[[[[[⟨64,64,0,0⟩,⟨512,512,-128,-128⟩,⟨2560,2560,-1280,-1280⟩],[⟨128,-1280,0,128⟩,⟨-4608,-6912,1536,2304⟩],[⟨1024,6144,0,-4096⟩]],[[⟨128,-1280,128,0⟩,⟨-4608,-6912,2304,1536⟩],[⟨5120,4096,-4096,-4096⟩]],[[⟨1024,6144,-4096,0⟩]]],[[[⟨-1280,128,0,128⟩,⟨-6912,-4608,1536,2304⟩],[⟨8192,8192,0,3072⟩]],[[⟨5632,5632,1536,1536⟩]]],[[[⟨6144,1024,0,-4096⟩]]]],[[[[⟨-1280,128,128,0⟩,⟨-6912,-4608,2304,1536⟩],[⟨5632,5632,1536,1536⟩]],[[⟨8192,8192,3072,0⟩]]],[[[⟨4096,5120,-4096,-4096⟩]]]],[[[[⟨6144,1024,-4096,0⟩]]]]],[[[[[⟨128,128,0,0⟩,⟨1280,1280,-256,-256⟩],[⟨-4096,1280,0,256⟩]],[[⟨-4096,1280,256,0⟩]]],[[[⟨1280,-4096,0,256⟩]]]],[[[[⟨1280,-4096,256,0⟩]]]]],[[[[[⟨256,256,0,0⟩]]]]]]

def trieU2 : Trie6 :=
  [[[[[[⟨1,1,1,-3⟩,⟨0,0,-12,4⟩,⟨0,0,24,-40⟩,⟨0,0,-144,112⟩,⟨0,0,480,-544⟩,⟨0,0,-2112,1984⟩,⟨0,0,8064,-8320⟩],[⟨0,-12,0,4⟩,⟨0,24,24,16⟩,⟨0,-144,0,48⟩,⟨0,480,288,128⟩,⟨0,-2112,-384,320⟩,⟨0,8064,3456,768⟩],[⟨0,24,0,-40⟩,⟨0,0,-144,48⟩,⟨0,288,288,-960⟩,⟨0,-384,-3456,2560⟩,⟨0,3456,11520,-18816⟩],[⟨0,-144,0,112⟩,⟨0,288,480,128⟩,⟨0,-3456,-384,2560⟩,⟨0,11520,11520,-512⟩],[⟨0,480,0,-544⟩,⟨0,-384,-2112,320⟩,⟨0,11520,3456,-18816⟩],[⟨0,-2112,0,1984⟩,⟨0,3456,8064,768⟩],[⟨0,8064,0,-8320⟩]],[[⟨0,4,4,0⟩,⟨0,-40,0,8⟩,⟨0,112,80,32⟩,⟨0,-544,-64,96⟩,⟨0,1984,960,256⟩,⟨0,-8320,-2048,640⟩],[⟨0,0,-40,8⟩,⟨0,96,96,-256⟩,⟨0,0,-1440,672⟩,⟨0,1152,4480,-6656⟩,⟨0,-1536,-31872,23680⟩],[⟨0,80,112,32⟩,⟨0,-1440,0,672⟩,⟨0,4992,4992,1536⟩,⟨0,-38144,-5632,14080⟩],[⟨0,-64,-544,96⟩,⟨0,4480,1152,-6656⟩,⟨0,-5632,-38144,14080⟩],[⟨0,960,1984,256⟩,⟨0,-31872,-1536,23680⟩],[⟨0,-2048,-8320,640⟩]],[[⟨0,8,8,0⟩,⟨0,32,-144,16⟩,⟨0,96,384,-480⟩,⟨0,256,-3584,1536⟩,⟨0,640,12672,-12544⟩],[⟨0,-144,32,16⟩,⟨0,608,608,448⟩,⟨0,-6912,896,1152⟩,⟨0,26880,15104,11264⟩],[⟨0,384,96,-480⟩,⟨0,896,-6912,1152⟩,⟨0,17920,17920,-45568⟩],[⟨0,-3584,256,1536⟩,⟨0,15104,26880,11264⟩],[⟨0,12672,640,-12544⟩]],[[⟨0,16,16,0⟩,⟨0,-480,192,32⟩,⟨0,1536,768,1024⟩,⟨0,-12544,3584,-256⟩],[⟨0,192,-480,32⟩,⟨0,1152,1152,-3328⟩,⟨0,9216,-35072,8448⟩],[⟨0,768,1536,1024⟩,⟨0,-35072,9216,8448⟩],[⟨0,3584,-12544,-256⟩]],[[⟨0,32,32,0⟩,⟨0,1024,-1728,64⟩,⟨0,-256,3712,-6272⟩],[⟨0,-1728,1024,64⟩,⟨0,6528,6528,9472⟩],[⟨0,3712,-256,-6272⟩]],[[⟨0,64,64,0⟩,⟨0,-6272,4608,128⟩],[⟨0,4608,-6272,128⟩]],[[⟨0,128,128,0⟩]]],[[[⟨-12,0,0,4⟩,⟨24,0,24,16⟩,⟨-144,0,0,48⟩,⟨480,0,288,128⟩,⟨-2112,0,-384,320⟩,⟨8064,0,3456,768⟩],[⟨24,24,0,16⟩,⟨0,0,0,-192⟩,⟨288,288,-576,384⟩,⟨-384,-384,1152,-4480⟩,⟨3456,3456,-13824,13056⟩],[⟨-144,0,0,48⟩,⟨288,-576,288,384⟩,⟨-3456,1152,1152,1920⟩,⟨11520,-13824,6912,7680⟩],[⟨480,288,0,128⟩,⟨-384,1152,-384,-4480⟩,⟨11520,6912,-13824,7680⟩],[⟨-2112,-384,0,320⟩,⟨3456,-13824,3456,13056⟩],[⟨8064,3456,0,768⟩]],[[⟨-8,8,8,-8⟩,⟨64,32,-96,64⟩,⟨-96,96,288,-672⟩,⟨896,256,-3200,2048⟩,⟨-2176,640,10368,-16000⟩],[⟨64,-96,32,64⟩,⟨-960,384,384,192⟩,⟨3456,-4992,1536,3072⟩,⟨-25600,16896,11776,5120⟩],[⟨-96,288,96,-672⟩,⟨3456,1536,-4992,3072⟩,⟨-5376,13056,13056,-57600⟩],[⟨896,-3200,256,2048⟩,⟨-25600,11776,16896,5120⟩],[⟨-2176,10368,640,-16000⟩]],[[⟨-16,32,32,-16⟩,⟨160,-448,-32,192⟩,⟨-1920,1536,1664,0⟩,⟨7936,-12800,-256,7168⟩],[⟨160,-32,-448,192⟩,⟨128,2432,2432,-4992⟩,⟨9472,1792,-43008,19456⟩],[⟨-1920,1664,1536,0⟩,⟨9472,-43008,1792,19456⟩],[⟨7936,-256,-12800,7168⟩]],[[⟨-32,96,96,-32⟩,⟨384,0,-1920,512⟩,⟨768,5376,7936,-9984⟩],[⟨384,-1920,0,512⟩,⟨-12288,12800,12800,3072⟩],[⟨768,7936,5376,-9984⟩]],[[⟨-64,256,256,-64⟩,⟨896,-6656,384,1280⟩],[⟨896,384,-6656,1280⟩]],[[⟨-128,640,640,-128⟩]]],[[[⟨24,0,0,-40⟩,⟨0,0,-144,48⟩,⟨288,0,288,-960⟩,⟨-384,0,-3456,2560⟩,⟨3456,0,11520,-18816⟩],[⟨0,-144,0,48⟩,⟨-576,288,288,384⟩,⟨1152,-3456,1152,1920⟩,⟨-13824,11520,6912,7680⟩],[⟨288,288,0,-960⟩,⟨1152,1152,-3456,1920⟩,⟨6912,6912,6912,-43776⟩],[⟨-384,-3456,0,2560⟩,⟨-13824,6912,11520,7680⟩],[⟨3456,11520,0,-18816⟩]],[[⟨-32,16,16,-32⟩,⟨192,-480,0,288⟩,⟨-2304,1536,1536,0⟩,⟨8192,-12544,512,8960⟩],[⟨192,0,-480,288⟩,⟨768,1920,1920,-7680⟩,⟨9216,3072,-42240,26880⟩],[⟨-2304,1536,1536,0⟩,⟨9216,-42240,3072,26880⟩],[⟨8192,512,-12544,8960⟩]],[[⟨-96,96,96,-96⟩,⟨896,0,-2304,1152⟩,⟨-1280,5376,10240,-17920⟩],[⟨896,-2304,0,1152⟩,⟨-19968,15616,15616,1024⟩],[⟨-1280,10240,5376,-17920⟩]],[[⟨-256,384,384,-256⟩,⟨3072,-8960,-1024,3840⟩],[⟨3072,-1024,-8960,3840⟩]],[[⟨-640,1280,1280,-640⟩]]],[[[⟨-144,0,0,112⟩,⟨288,0,480,128⟩,⟨-3456,0,-384,2560⟩,⟨11520,0,11520,-512⟩],[⟨288,480,0,128⟩,⟨1152,-384,-384,-4480⟩,⟨6912,11520,-13824,7680⟩],[⟨-3456,-384,0,2560⟩,⟨6912,-13824,11520,7680⟩],[⟨11520,11520,0,-512⟩]],[[⟨-96,32,32,-96⟩,⟨1152,1024,-1152,1024⟩,⟨-768,-256,3328,-16640⟩],[⟨1152,-1152,1024,1024⟩,⟨-27648,4608,4608,10240⟩],[⟨-768,3328,-256,-16640⟩]],[[⟨-384,256,256,-384⟩,⟨4864,-6656,768,5120⟩],[⟨4864,768,-6656,5120⟩]],[[⟨-1280,1280,1280,-1280⟩]]],[[[⟨480,0,0,-544⟩,⟨-384,0,-2112,320⟩,⟨11520,0,3456,-18816⟩],[⟨-384,-2112,0,320⟩,⟨-13824,3456,3456,13056⟩],[⟨11520,3456,0,-18816⟩]],[[⟨-256,64,64,-256⟩,⟨2048,-6272,1536,3200⟩],[⟨2048,1536,-6272,3200⟩]],[[⟨-1280,640,640,-1280⟩]]],[[[⟨-2112,0,0,1984⟩,⟨3456,0,8064,768⟩],[⟨3456,8064,0,768⟩]],[[⟨-640,128,128,-640⟩]]],[[[⟨8064,0,0,-8320⟩]]]],[[[[⟨4,0,4,0⟩,⟨-40,0,0,8⟩,⟨112,0,80,32⟩,⟨-544,0,-64,96⟩,⟨1984,0,960,256⟩,⟨-8320,0,-2048,640⟩],[⟨8,-8,8,-8⟩,⟨32,64,-96,64⟩,⟨96,-96,288,-672⟩,⟨256,896,-3200,2048⟩,⟨640,-2176,10368,-16000⟩],[⟨16,-32,16,-32⟩,⟨-480,192,0,288⟩,⟨1536,-2304,1536,0⟩,⟨-12544,8192,512,8960⟩],[⟨32,-96,32,-96⟩,⟨1024,1152,-1152,1024⟩,⟨-256,-768,3328,-16640⟩],[⟨64,-256,64,-256⟩,⟨-6272,2048,1536,3200⟩],[⟨128,-640,128,-640⟩]],[[⟨8,8,-16,0⟩,⟨32,32,64,-64⟩,⟨96,96,-768,192⟩,⟨256,256,2176,-2688⟩,⟨640,640,-17152,8704⟩],[⟨-128,32,0,32⟩,⟨448,-768,448,128⟩,⟨-4992,2688,1024,2304⟩,⟨18944,-23552,12800,4096⟩],[⟨224,288,-320,192⟩,⟨768,256,1920,-4992⟩,⟨8448,13568,-39424,19456⟩],[⟨-1664,640,256,768⟩,⟨5632,-24576,6656,4096⟩],[⟨4736,3712,-3840,2560⟩]],[[⟨16,-64,16,0⟩,⟨-480,192,192,96⟩,⟨1536,-2688,1152,768⟩,⟨-12544,8704,5120,3840⟩],[⟨224,96,288,-224⟩,⟨768,1920,-6272,1536⟩,⟨8448,5376,22784,-34560⟩],[⟨384,-2944,768,0⟩,⟨-22784,17920,9728,14592⟩],[⟨2816,2816,4352,-9984⟩]],[[⟨32,96,-256,0⟩,⟨1024,768,1152,-896⟩,⟨-256,3840,-20480,2560⟩],[⟨-1664,896,256,512⟩,⟨5632,-28672,12800,2048⟩],[⟨2816,6912,-13312,3584⟩]],[[⟨64,-896,448,0⟩,⟨-6272,2560,2048,2176⟩],[⟨4736,1408,4224,-3200⟩]],[[⟨128,2176,-3328,0⟩]]],[[[⟨0,0,-40,8⟩,⟨96,0,96,-256⟩,⟨0,0,-1440,672⟩,⟨1152,0,4480,-6656⟩,⟨-1536,0,-31872,23680⟩],[⟨-96,64,32,64⟩,⟨384,-960,384,192⟩,⟨-4992,3456,1536,3072⟩,⟨16896,-25600,11776,5120⟩],[⟨0,192,-480,288⟩,⟨1920,768,1920,-7680⟩,⟨3072,9216,-42240,26880⟩],[⟨-1152,1152,1024,1024⟩,⟨4608,-27648,4608,10240⟩],[⟨1536,2048,-6272,3200⟩]],[[⟨32,-128,0,32⟩,⟨-768,448,448,128⟩,⟨2688,-4992,1024,2304⟩,⟨-23552,18944,12800,4096⟩],[⟨256,256,384,-896⟩,⟨1792,1792,-11264,4608⟩,⟨11264,11264,43008,-83968⟩],[⟨1152,-5504,768,1536⟩,⟨-40960,32256,25088,20480⟩],[⟨4096,10240,6144,-26624⟩]],[[⟨128,64,-544,96⟩,⟨384,1536,2944,-3840⟩,⟨7680,3072,-46336,16128⟩],[⟨-2944,2176,1792,1024⟩,⟨17920,-58368,12800,15360⟩],[⟨6656,7168,-28928,9984⟩]],[[⟨384,-1920,256,256⟩,⟨-12288,10752,9728,4096⟩],[⟨3072,7168,9216,-13312⟩]],[[⟨1024,2048,-7296,640⟩]]],[[[⟨80,0,112,32⟩,⟨-1440,0,0,672⟩,⟨4992,0,4992,1536⟩,⟨-38144,0,-5632,14080⟩],[⟨288,-96,96,-672⟩,⟨1536,3456,-4992,3072⟩,⟨13056,-5376,13056,-57600⟩],[⟨1536,-2304,1536,0⟩,⟨-42240,9216,3072,26880⟩],[⟨3328,-768,-256,-16640⟩]],[[⟨288,224,-320,192⟩,⟨256,768,1920,-4992⟩,⟨13568,8448,-39424,19456⟩],[⟨-5504,1152,768,1536⟩,⟨32256,-40960,25088,20480⟩],[⟨13568,13568,-19968,13312⟩]],[[⟨1024,-1664,128,768⟩,⟨-25344,9728,11776,768⟩],[⟨2304,7936,10496,-20736⟩]],[[⟨3328,256,-8192,2560⟩]]],[[[⟨-64,0,-544,96⟩,⟨4480,0,1152,-6656⟩,⟨-5632,0,-38144,14080⟩],[⟨-3200,896,256,2048⟩,⟨11776,-25600,16896,5120⟩],[⟨512,8192,-12544,8960⟩]],[[⟨640,-1664,256,768⟩,⟨-24576,5632,6656,4096⟩],[⟨10240,4096,6144,-26624⟩]],[[⟨4096,1024,-7936,3840⟩]]],[[[⟨960,0,1984,256⟩,⟨-31872,0,-1536,23680⟩],[⟨10368,-2176,640,-16000⟩]],[[⟨3712,4736,-3840,2560⟩]]],[[[⟨-2048,0,-8320,640⟩]]]],[[[[⟨8,0,8,0⟩,⟨32,0,-144,16⟩,⟨96,0,384,-480⟩,⟨256,0,-3584,1536⟩,⟨640,0,12672,-12544⟩],[⟨32,-16,32,-16⟩,⟨-448,160,-32,192⟩,⟨1536,-1920,1664,0⟩,⟨-12800,7936,-256,7168⟩],[⟨96,-96,96,-96⟩,⟨0,896,-2304,1152⟩,⟨5376,-1280,10240,-17920⟩],[⟨256,-384,256,-384⟩,⟨-6656,4864,768,5120⟩],[⟨640,-1280,640,-1280⟩]],[[⟨-64,16,16,0⟩,⟨192,-480,192,96⟩,⟨-2688,1536,1152,768⟩,⟨8704,-12544,5120,3840⟩],[⟨64,128,-544,96⟩,⟨1536,384,2944,-3840⟩,⟨3072,7680,-46336,16128⟩],[⟨-1664,1024,128,768⟩,⟨9728,-25344,11776,768⟩],[⟨1024,4096,-7936,3840⟩]],[[⟨96,96,192,0⟩,⟨768,768,-4224,384⟩,⟨3840,3840,14592,-14592⟩],[⟨768,-2304,1280,0⟩,⟨-23040,14592,5888,10752⟩],[⟨4864,512,7168,-8960⟩]],[[⟨-896,384,256,0⟩,⟨2560,-14592,7680,1280⟩],[⟨1024,5632,-15616,1792⟩]],[[⟨2176,1280,2432,0⟩]]],[[[⟨-144,0,32,16⟩,⟨608,0,608,448⟩,⟨-6912,0,896,1152⟩,⟨26880,0,15104,11264⟩],[⟨-32,160,-448,192⟩,⟨2432,128,2432,-4992⟩,⟨1792,9472,-43008,19456⟩],[⟨-2304,896,0,1152⟩,⟨15616,-19968,15616,1024⟩],[⟨768,4864,-6656,5120⟩]],[[⟨96,224,288,-224⟩,⟨1920,768,-6272,1536⟩,⟨5376,8448,22784,-34560⟩],[⟨2176,-2944,1792,1024⟩,⟨-58368,17920,12800,15360⟩],[⟨7936,2304,10496,-20736⟩]],[[⟨-2304,768,1280,0⟩,⟨14592,-23040,5888,10752⟩],[⟨5376,5376,-27648,6656⟩]],[[⟨2304,5376,5888,-3328⟩]]],[[[⟨384,0,96,-480⟩,⟨896,0,-6912,1152⟩,⟨17920,0,17920,-45568⟩],[⟨1664,-1920,1536,0⟩,⟨-43008,9472,1792,19456⟩],[⟨10240,-1280,5376,-17920⟩]],[[⟨-2944,384,768,0⟩,⟨17920,-22784,9728,14592⟩],[⟨7168,6656,-28928,9984⟩]],[[⟨512,4864,7168,-8960⟩]]],[[[⟨-3584,0,256,1536⟩,⟨15104,0,26880,11264⟩],[⟨-256,7936,-12800,7168⟩]],[[⟨2816,2816,4352,-9984⟩]]],[[[⟨12672,0,640,-12544⟩]]]],[[[[⟨16,0,16,0⟩,⟨-480,0,192,32⟩,⟨1536,0,768,1024⟩,⟨-12544,0,3584,-256⟩],[⟨96,-32,96,-32⟩,⟨0,384,-1920,512⟩,⟨5376,768,7936,-9984⟩],[⟨384,-256,384,-256⟩,⟨-8960,3072,-1024,3840⟩],[⟨1280,-1280,1280,-1280⟩]],[[⟨96,32,-256,0⟩,⟨768,1024,1152,-896⟩,⟨3840,-256,-20480,2560⟩],[⟨-1920,384,256,256⟩,⟨10752,-12288,9728,4096⟩],[⟨256,3328,-8192,2560⟩]],[[⟨384,-896,256,0⟩,⟨-14592,2560,7680,1280⟩],[⟨5376,2304,5888,-3328⟩]],[[⟨1280,1280,-6656,0⟩]]],[[[⟨192,0,-480,32⟩,⟨1152,0,1152,-3328⟩,⟨9216,0,-35072,8448⟩],[⟨-1920,384,0,512⟩,⟨12800,-12288,12800,3072⟩],[⟨-1024,3072,-8960,3840⟩]],[[⟨896,-1664,256,512⟩,⟨-28672,5632,12800,2048⟩],[⟨7168,3072,9216,-13312⟩]],[[⟨5632,1024,-15616,1792⟩]]],[[[⟨768,0,1536,1024⟩,⟨-35072,0,9216,8448⟩],[⟨7936,768,5376,-9984⟩]],[[⟨6912,2816,-13312,3584⟩]]],[[[⟨3584,0,-12544,-256⟩]]]],[[[[⟨32,0,32,0⟩,⟨1024,0,-1728,64⟩,⟨-256,0,3712,-6272⟩],[⟨256,-64,256,-64⟩,⟨-6656,896,384,1280⟩],[⟨1280,-640,1280,-640⟩]],[[⟨-896,64,448,0⟩,⟨2560,-6272,2048,2176⟩],[⟨2048,1024,-7296,640⟩]],[[⟨1280,2176,2432,0⟩]]],[[[⟨-1728,0,1024,64⟩,⟨6528,0,6528,9472⟩],[⟨384,896,-6656,1280⟩]],[[⟨1408,4736,4224,-3200⟩]]],[[[⟨3712,0,-256,-6272⟩]]]],[[[[⟨64,0,64,0⟩,⟨-6272,0,4608,128⟩],[⟨640,-128,640,-128⟩]],[[⟨2176,128,-3328,0⟩]]],[[[⟨4608,0,-6272,128⟩]]]],[[[[⟨128,0,128,0⟩]]]]],[[[[[⟨4,4,0,0⟩,⟨8,8,-8,-8⟩,⟨16,16,-32,-32⟩,⟨32,32,-96,-96⟩,⟨64,64,-256,-256⟩,⟨128,128,-640,-640⟩],[⟨-40,0,0,8⟩,⟨32,-96,64,64⟩,⟨-480,0,192,288⟩,⟨1024,-1152,1152,1024⟩,⟨-6272,1536,2048,3200⟩],[⟨112,80,0,32⟩,⟨96,288,-96,-672⟩,⟨1536,1536,-2304,0⟩,⟨-256,3328,-768,-16640⟩],[⟨-544,-64,0,96⟩,⟨256,-3200,896,2048⟩,⟨-12544,512,8192,8960⟩],[⟨1984,960,0,256⟩,⟨640,10368,-2176,-16000⟩],[⟨-8320,-2048,0,640⟩]],[[⟨8,-16,8,0⟩,⟨-128,0,32,32⟩,⟨224,-320,288,192⟩,⟨-1664,256,640,768⟩,⟨4736,-3840,3712,2560⟩],[⟨32,64,32,-64⟩,⟨448,448,-768,128⟩,⟨768,1920,256,-4992⟩,⟨5632,6656,-24576,4096⟩],[⟨96,-768,96,192⟩,⟨-4992,1024,2688,2304⟩,⟨8448,-39424,13568,19456⟩],[⟨256,2176,256,-2688⟩,⟨18944,12800,-23552,4096⟩],[⟨640,-17152,640,8704⟩]],[[⟨16,16,-64,0⟩,⟨224,288,96,-224⟩,⟨384,768,-2944,0⟩,⟨2816,4352,2816,-9984⟩],[⟨-480,192,192,96⟩,⟨768,-6272,1920,1536⟩,⟨-22784,9728,17920,14592⟩],[⟨1536,1152,-2688,768⟩,⟨8448,22784,5376,-34560⟩],[⟨-12544,5120,8704,3840⟩]],[[⟨32,-256,96,0⟩,⟨-1664,256,896,512⟩,⟨2816,-13312,6912,3584⟩],[⟨1024,1152,768,-896⟩,⟨5632,12800,-28672,2048⟩],[⟨-256,-20480,3840,2560⟩]],[[⟨64,448,-896,0⟩,⟨4736,4224,1408,-3200⟩],[⟨-6272,2048,2560,2176⟩]],[[⟨128,-3328,2176,0⟩]]],[[[⟨0,-40,0,8⟩,⟨-96,32,64,64⟩,⟨0,-480,192,288⟩,⟨-1152,1024,1152,1024⟩,⟨1536,-6272,2048,3200⟩],[⟨96,96,0,-256⟩,⟨384,384,-960,192⟩,⟨1920,1920,768,-7680⟩,⟨4608,4608,-27648,10240⟩],[⟨0,-1440,0,672⟩,⟨-4992,1536,3456,3072⟩,⟨3072,-42240,9216,26880⟩],[⟨1152,4480,0,-6656⟩,⟨16896,11776,-25600,5120⟩],[⟨-1536,-31872,0,23680⟩]],[[⟨32,0,-128,32⟩,⟨256,384,256,-896⟩,⟨1152,768,-5504,1536⟩,⟨4096,6144,10240,-26624⟩],[⟨-768,448,448,128⟩,⟨1792,-11264,1792,4608⟩,⟨-40960,25088,32256,20480⟩],[⟨2688,1024,-4992,2304⟩,⟨11264,43008,11264,-83968⟩],[⟨-23552,12800,18944,4096⟩]],[[⟨128,-544,64,96⟩,⟨-2944,1792,2176,1024⟩,⟨6656,-28928,7168,9984⟩],[⟨384,2944,1536,-3840⟩,⟨17920,12800,-58368,15360⟩],[⟨7680,-46336,3072,16128⟩]],[[⟨384,256,-1920,256⟩,⟨3072,9216,7168,-13312⟩],[⟨-12288,9728,10752,4096⟩]],[[⟨1024,-7296,2048,640⟩]]],[[[⟨80,112,0,32⟩,⟨288,96,-96,-672⟩,⟨1536,1536,-2304,0⟩,⟨3328,-256,-768,-16640⟩],[⟨-1440,0,0,672⟩,⟨1536,-4992,3456,3072⟩,⟨-42240,3072,9216,26880⟩],[⟨4992,4992,0,1536⟩,⟨13056,13056,-5376,-57600⟩],[⟨-38144,-5632,0,14080⟩]],[[⟨288,-320,224,192⟩,⟨-5504,768,1152,1536⟩,⟨13568,-19968,13568,13312⟩],[⟨256,1920,768,-4992⟩,⟨32256,25088,-40960,20480⟩],[⟨13568,-39424,8448,19456⟩]],[[⟨1024,128,-1664,768⟩,⟨2304,10496,7936,-20736⟩],[⟨-25344,11776,9728,768⟩]],[[⟨3328,-8192,256,2560⟩]]],[[[⟨-64,-544,0,96⟩,⟨-3200,256,896,2048⟩,⟨512,-12544,8192,8960⟩],[⟨4480,1152,0,-6656⟩,⟨11776,16896,-25600,5120⟩],[⟨-5632,-38144,0,14080⟩]],[[⟨640,256,-1664,768⟩,⟨10240,6144,4096,-26624⟩],[⟨-24576,6656,5632,4096⟩]],[[⟨4096,-7936,1024,3840⟩]]],[[[⟨960,1984,0,256⟩,⟨10368,640,-2176,-16000⟩],[⟨-31872,-1536,0,23680⟩]],[[⟨3712,-3840,4736,2560⟩]]],[[[⟨-2048,-8320,0,640⟩]]]],[[[[⟨-16,8,8,0⟩,⟨0,-128,32,32⟩,⟨-320,224,288,192⟩,⟨256,-1664,640,768⟩,⟨-3840,4736,3712,2560⟩],[⟨0,32,-128,32⟩,⟨384,256,256,-896⟩,⟨768,1152,-5504,1536⟩,⟨6144,4096,10240,-26624⟩],[⟨-320,288,224,192⟩,⟨768,-5504,1152,1536⟩,⟨-19968,13568,13568,13312⟩],[⟨256,640,-1664,768⟩,⟨6144,10240,4096,-26624⟩],[⟨-3840,3712,4736,2560⟩]],[[⟨64,64,64,0⟩,⟨256,256,-1088,64⟩,⟨1536,1536,1792,-3840⟩,⟨3584,3584,-29696,6144⟩],[⟨256,-1088,256,64⟩,⟨-6656,3328,3328,3072⟩,⟨12800,-57344,20992,15360⟩],[⟨1536,1792,1536,-3840⟩,⟨12800,20992,-57344,15360⟩],[⟨3584,-29696,3584,6144⟩]],[[⟨-448,160,160,0⟩,⟨768,-5760,2176,768⟩,⟨-21504,11520,13568,10752⟩],[⟨768,2176,-5760,768⟩,⟨19456,20480,20480,-41984⟩],[⟨-21504,13568,11520,10752⟩]],[[⟨1024,1024,1024,0⟩,⟨4608,12800,-30720,1024⟩],[⟨4608,-30720,12800,1024⟩]],[[⟨-6400,1664,1664,0⟩]]],[[[⟨64,32,32,-64⟩,⟨448,448,-768,128⟩,⟨1920,768,256,-4992⟩,⟨6656,5632,-24576,4096⟩],[⟨448,-768,448,128⟩,⟨-11264,1792,1792,4608⟩,⟨25088,-40960,32256,20480⟩],[⟨1920,256,768,-4992⟩,⟨25088,32256,-40960,20480⟩],[⟨6656,-24576,5632,4096⟩]],[[⟨-1088,256,256,64⟩,⟨3328,-6656,3328,3072⟩,⟨-57344,12800,20992,15360⟩],[⟨3328,3328,-6656,3072⟩,⟨29696,29696,29696,-89088⟩],[⟨-57344,20992,12800,15360⟩]],[[⟨1152,2304,2304,-1664⟩,⟨16896,10752,-54272,10240⟩],[⟨16896,-54272,10752,10240⟩]],[[⟨-16384,7680,7680,1024⟩]]],[[[⟨-768,96,96,192⟩,⟨1024,-4992,2688,2304⟩,⟨-39424,8448,13568,19456⟩],[⟨1024,2688,-4992,2304⟩,⟨43008,11264,11264,-83968⟩],[⟨-39424,13568,8448,19456⟩]],[[⟨1792,1536,1536,-3840⟩,⟨20992,12800,-57344,15360⟩],[⟨20992,-57344,12800,15360⟩]],[[⟨-24576,8960,8960,512⟩]]],[[[⟨2176,256,256,-2688⟩,⟨12800,18944,-23552,4096⟩],[⟨12800,-23552,18944,4096⟩]],[[⟨-29696,3584,3584,6144⟩]]],[[[⟨-17152,640,640,8704⟩]]]],[[[[⟨16,16,-64,0⟩,⟨288,224,96,-224⟩,⟨768,384,-2944,0⟩,⟨4352,2816,2816,-9984⟩],[⟨-544,128,64,96⟩,⟨1792,-2944,2176,1024⟩,⟨-28928,6656,7168,9984⟩],[⟨128,1024,-1664,768⟩,⟨10496,2304,7936,-20736⟩],[⟨-7936,4096,1024,3840⟩]],[[⟨160,-448,160,0⟩,⟨-5760,768,2176,768⟩,⟨11520,-21504,13568,10752⟩],[⟨2304,1152,2304,-1664⟩,⟨10752,16896,-54272,10240⟩],[⟨8960,-24576,8960,512⟩]],[[⟨768,768,-3328,0⟩,⟨16128,16128,12032,-11520⟩],[⟨-29952,10240,5632,4864⟩]],[[⟨2816,-14848,5888,0⟩]]],[[[⟨192,-480,192,96⟩,⟨-6272,768,1920,1536⟩,⟨9728,-22784,17920,14592⟩],[⟨2944,384,1536,-3840⟩,⟨12800,17920,-58368,15360⟩],[⟨11776,-25344,9728,768⟩]],[[⟨2176,768,-5760,768⟩,⟨20480,19456,20480,-41984⟩],[⟨-54272,16896,10752,10240⟩]],[[⟨10240,-29952,5632,4864⟩]]],[[[⟨1152,1536,-2688,768⟩,⟨22784,8448,5376,-34560⟩],[⟨-46336,7680,3072,16128⟩]],[[⟨13568,-21504,11520,10752⟩]]],[[[⟨5120,-12544,8704,3840⟩]]]],[[[[⟨-256,32,96,0⟩,⟨256,-1664,896,512⟩,⟨-13312,2816,6912,3584⟩],[⟨256,384,-1920,256⟩,⟨9216,3072,7168,-13312⟩],[⟨-8192,3328,256,2560⟩]],[[⟨1024,1024,1024,0⟩,⟨12800,4608,-30720,1024⟩],[⟨7680,-16384,7680,1024⟩]],[[⟨-14848,2816,5888,0⟩]]],[[[⟨1152,1024,768,-896⟩,⟨12800,5632,-28672,2048⟩],[⟨9728,-12288,10752,4096⟩]],[[⟨-30720,4608,12800,1024⟩]]],[[[⟨-20480,-256,3840,2560⟩]]]],[[[[⟨448,64,-896,0⟩,⟨4224,4736,1408,-3200⟩],[⟨-7296,1024,2048,640⟩]],[[⟨1664,-6400,1664,0⟩]]],[[[⟨2048,-6272,2560,2176⟩]]]],[[[[⟨-3328,128,2176,0⟩]]]]],[[[[[⟨8,8,0,0⟩,⟨32,32,-16,-16⟩,⟨96,96,-96,-96⟩,⟨256,256,-384,-384⟩,⟨640,640,-1280,-1280⟩],[⟨32,-144,0,16⟩,⟨-448,-32,160,192⟩,⟨0,-2304,896,1152⟩,⟨-6656,768,4864,5120⟩],[⟨96,384,0,-480⟩,⟨1536,1664,-1920,0⟩,⟨5376,10240,-1280,-17920⟩],[⟨256,-3584,0,1536⟩,⟨-12800,-256,7936,7168⟩],[⟨640,12672,0,-12544⟩]],[[⟨-64,16,16,0⟩,⟨64,-544,128,96⟩,⟨-1664,128,1024,768⟩,⟨1024,-7936,4096,3840⟩],[⟨192,192,-480,96⟩,⟨1536,2944,384,-3840⟩,⟨9728,11776,-25344,768⟩],[⟨-2688,1152,1536,768⟩,⟨3072,-46336,7680,16128⟩],[⟨8704,5120,-12544,3840⟩]],[[⟨96,192,96,0⟩,⟨768,1280,-2304,0⟩,⟨4864,7168,512,-8960⟩],[⟨768,-4224,768,384⟩,⟨-23040,5888,14592,10752⟩],[⟨3840,14592,3840,-14592⟩]],[[⟨-896,256,384,0⟩,⟨1024,-15616,5632,1792⟩],[⟨2560,7680,-14592,1280⟩]],[[⟨2176,2432,1280,0⟩]]],[[[⟨-144,32,0,16⟩,⟨-32,-448,160,192⟩,⟨-2304,0,896,1152⟩,⟨768,-6656,4864,5120⟩],[⟨608,608,0,448⟩,⟨2432,2432,128,-4992⟩,⟨15616,15616,-19968,1024⟩],[⟨-6912,896,0,1152⟩,⟨1792,-43008,9472,19456⟩],[⟨26880,15104,0,11264⟩]],[[⟨96,288,224,-224⟩,⟨2176,1792,-2944,1024⟩,⟨7936,10496,2304,-20736⟩],[⟨1920,-6272,768,1536⟩,⟨-58368,12800,17920,15360⟩],[⟨5376,22784,8448,-34560⟩]],[[⟨-2304,1280,768,0⟩,⟨5376,-27648,5376,6656⟩],[⟨14592,5888,-23040,10752⟩]],[[⟨2304,5888,5376,-3328⟩]]],[[[⟨384,96,0,-480⟩,⟨1664,1536,-1920,0⟩,⟨10240,5376,-1280,-17920⟩],[⟨896,-6912,0,1152⟩,⟨-43008,1792,9472,19456⟩],[⟨17920,17920,0,-45568⟩]],[[⟨-2944,768,384,0⟩,⟨7168,-28928,6656,9984⟩],[⟨17920,9728,-22784,14592⟩]],[[⟨512,7168,4864,-8960⟩]]],[[[⟨-3584,256,0,1536⟩,⟨-256,-12800,7936,7168⟩],[⟨15104,26880,0,11264⟩]],[[⟨2816,4352,2816,-9984⟩]]],[[[⟨12672,640,0,-12544⟩]]]],[[[[⟨16,-64,16,0⟩,⟨-544,64,128,96⟩,⟨128,-1664,1024,768⟩,⟨-7936,1024,4096,3840⟩],[⟨288,96,224,-224⟩,⟨1792,2176,-2944,1024⟩,⟨10496,7936,2304,-20736⟩],[⟨768,-2944,384,0⟩,⟨-28928,7168,6656,9984⟩],[⟨4352,2816,2816,-9984⟩]],[[⟨160,160,-448,0⟩,⟨2304,2304,1152,-1664⟩,⟨8960,8960,-24576,512⟩],[⟨-5760,2176,768,768⟩,⟨10752,-54272,16896,10240⟩],[⟨11520,13568,-21504,10752⟩]],[[⟨768,-3328,768,0⟩,⟨-29952,5632,10240,4864⟩],[⟨16128,12032,16128,-11520⟩]],[[⟨2816,5888,-14848,0⟩]]],[[[⟨192,192,-480,96⟩,⟨2944,1536,384,-3840⟩,⟨11776,9728,-25344,768⟩],[⟨-6272,1920,768,1536⟩,⟨12800,-58368,17920,15360⟩],[⟨9728,17920,-22784,14592⟩]],[[⟨2176,-5760,768,768⟩,⟨-54272,10752,16896,10240⟩],[⟨20480,20480,19456,-41984⟩]],[[⟨10240,5632,-29952,4864⟩]]],[[[⟨1152,-2688,1536,768⟩,⟨-46336,3072,7680,16128⟩],[⟨22784,5376,8448,-34560⟩]],[[⟨13568,11520,-21504,10752⟩]]],[[[⟨5120,8704,-12544,3840⟩]]]],[[[[⟨192,96,96,0⟩,⟨1280,768,-2304,0⟩,⟨7168,4864,512,-8960⟩],[⟨1280,-2304,768,0⟩,⟨-27648,5376,5376,6656⟩],[⟨7168,512,4864,-8960⟩]],[[⟨-3328,768,768,0⟩,⟨5632,-29952,10240,4864⟩],[⟨5632,10240,-29952,4864⟩]],[[⟨9728,9728,9728,0⟩]]],[[[⟨-4224,768,768,384⟩,⟨5888,-23040,14592,10752⟩],[⟨5888,14592,-23040,10752⟩]],[[⟨12032,16128,16128,-11520⟩]]],[[[⟨14592,3840,3840,-14592⟩]]]],[[[[⟨256,-896,384,0⟩,⟨-15616,1024,5632,1792⟩],[⟨5888,2304,5376,-3328⟩]],[[⟨5888,2816,-14848,0⟩]]],[[[⟨7680,2560,-14592,1280⟩]]]],[[[[⟨2432,2176,1280,0⟩]]]]],[[[[[⟨16,16,0,0⟩,⟨96,96,-32,-32⟩,⟨384,384,-256,-256⟩,⟨1280,1280,-1280,-1280⟩],[⟨-480,192,0,32⟩,⟨0,-1920,384,512⟩,⟨-8960,-1024,3072,3840⟩],[⟨1536,768,0,1024⟩,⟨5376,7936,768,-9984⟩],[⟨-12544,3584,0,-256⟩]],[[⟨96,-256,32,0⟩,⟨-1920,256,384,256⟩,⟨256,-8192,3328,2560⟩],[⟨768,1152,1024,-896⟩,⟨10752,9728,-12288,4096⟩],[⟨3840,-20480,-256,2560⟩]],[[⟨384,256,-896,0⟩,⟨5376,5888,2304,-3328⟩],[⟨-14592,7680,2560,1280⟩]],[[⟨1280,-6656,1280,0⟩]]],[[[⟨192,-480,0,32⟩,⟨-1920,0,384,512⟩,⟨-1024,-8960,3072,3840⟩],[⟨1152,1152,0,-3328⟩,⟨12800,12800,-12288,3072⟩],[⟨9216,-35072,0,8448⟩]],[[⟨896,256,-1664,512⟩,⟨7168,9216,3072,-13312⟩],[⟨-28672,12800,5632,2048⟩]],[[⟨5632,-15616,1024,1792⟩]]],[[[⟨768,1536,0,1024⟩,⟨7936,5376,768,-9984⟩],[⟨-35072,9216,0,8448⟩]],[[⟨6912,-13312,2816,3584⟩]]],[[[⟨3584,-12544,0,-256⟩]]]],[[[[⟨-256,96,32,0⟩,⟨256,-1920,384,256⟩,⟨-8192,256,3328,2560⟩],[⟨256,896,-1664,512⟩,⟨9216,7168,3072,-13312⟩],[⟨-13312,6912,2816,3584⟩]],[[⟨1024,1024,1024,0⟩,⟨7680,7680,-16384,1024⟩],[⟨12800,-30720,4608,1024⟩]],[[⟨-14848,5888,2816,0⟩]]],[[[⟨1152,768,1024,-896⟩,⟨9728,10752,-12288,4096⟩],[⟨12800,-28672,5632,2048⟩]],[[⟨-30720,12800,4608,1024⟩]]],[[[⟨-20480,3840,-256,2560⟩]]]],[[[[⟨256,384,-896,0⟩,⟨5888,5376,2304,-3328⟩],[⟨-15616,5632,1024,1792⟩]],[[⟨5888,-14848,2816,0⟩]]],[[[⟨7680,-14592,2560,1280⟩]]]],[[[[⟨-6656,1280,1280,0⟩]]]]],[[[[[⟨32,32,0,0⟩,⟨256,256,-64,-64⟩,⟨1280,1280,-640,-640⟩],[⟨1024,-1728,0,64⟩,⟨-6656,384,896,1280⟩],[⟨-256,3712,0,-6272⟩]],[[⟨-896,448,64,0⟩,⟨2048,-7296,1024,640⟩],[⟨2560,2048,-6272,2176⟩]],[[⟨1280,2432,2176,0⟩]]],[[[⟨-1728,1024,0,64⟩,⟨384,-6656,896,1280⟩],[⟨6528,6528,0,9472⟩]],[[⟨1408,4224,4736,-3200⟩]]],[[[⟨3712,-256,0,-6272⟩]]]],[[[[⟨448,-896,64,0⟩,⟨-7296,2048,1024,640⟩],[⟨4224,1408,4736,-3200⟩]],[[⟨1664,1664,-6400,0⟩]]],[[[⟨2048,2560,-6272,2176⟩]]]],[[[[⟨2432,1280,2176,0⟩]]]]],[[[[[⟨64,64,0,0⟩,⟨640,640,-128,-128⟩],[⟨-6272,4608,0,128⟩]],[[⟨2176,-3328,128,0⟩]]],[[[⟨4608,-6272,0,128⟩]]]],[[[[⟨-3328,2176,128,0⟩]]]]],[[[[[⟨128,128,0,0⟩]]]]]]

def trieU : Fin 3 → Trie6
  | 0 => trieU0
  | 1 => trieU1
  | 2 => trieU2

def X4P : Fin 3 → Vec4P
  | 0 => ⟨3, -1, -1, -1⟩
  | 1 => ⟨2, 2, -2, -2⟩
  | 2 => ⟨1, 1, 1, -3⟩

def rhs12P (k : Fin 3) (i : Nat) : Vec4P :=
  let c : Int := 3 * (2 * (i : Int) - 1)
  match k with
  | 0 => ⟨c, c, c, 12 + c⟩
  | 1 => ⟨c, c, 6 + c, 6 + c⟩
  | 2 => ⟨c, 4 + c, 4 + c, 4 + c⟩

def checkRec (t : Trie6) (u0 : Vec4P) : Bool :=
  (List.range 7).all fun c0 =>
    (List.range (7 - c0)).all fun c1 =>
      (List.range (7 - c0 - c1)).all fun c2 =>
        (List.range (7 - c0 - c1 - c2)).all fun c3 =>
          (List.range (7 - c0 - c1 - c2 - c3)).all fun c4 =>
            (List.range (7 - c0 - c1 - c2 - c3 - c4)).all fun c5 =>
              let got := getT t c0 c1 c2 c3 c4 c5
              if c0 + c1 + c2 + c3 + c4 + c5 == 0 then got == u0
              else
                let a0 := match c0 with | 0 => Vec4P.zero | n+1 => stepEdge0 (getT t n c1 c2 c3 c4 c5)
                let a1 := match c1 with | 0 => Vec4P.zero | n+1 => stepEdge1 (getT t c0 n c2 c3 c4 c5)
                let a2 := match c2 with | 0 => Vec4P.zero | n+1 => stepEdge2 (getT t c0 c1 n c3 c4 c5)
                let a3 := match c3 with | 0 => Vec4P.zero | n+1 => stepEdge3 (getT t c0 c1 c2 n c4 c5)
                let a4 := match c4 with | 0 => Vec4P.zero | n+1 => stepEdge4 (getT t c0 c1 c2 c3 n c5)
                let a5 := match c5 with | 0 => Vec4P.zero | n+1 => stepEdge5 (getT t c0 c1 c2 c3 c4 n)
                got == (a0.add a1).add ((a2.add a3).add (a4.add a5))

def ffP : Nat → Nat → Int
  | _, 0 => 1
  | m, 1 => m
  | m, 2 => m * (m - 1)
  | m, 3 => m * (m - 1) * (m - 2)
  | m, 4 => m * (m - 1) * (m - 2) * (m - 3)
  | m, 5 => m * (m - 1) * (m - 2) * (m - 3) * (m - 4)
  | m, 6 => m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5)
  | _, _ => 0

def W1 : Int := 59204929098953169960960
def W2 : Int := -141396522168840830976
def W3 : Int := 844227701380568064
def W4 : Int := -8400965842324160
def W5 : Int := 140445594603272
def W6 : Int := -5031300332523
def D_COMMON : Int := 713952783168763422918574080

def U_NUM : Fin 3 → Fin 3 → Int
  | 0, 0 => 8478107 | 0, 1 => 5029459 | 0, 2 => 1580811
  | 1, 0 => 4943130 | 1, 1 => 2620388 | 1, 2 => 2358706
  | 2, 0 => 3767782 | 2, 1 => 3785576 | 2, 2 => 2670718

structure Vec6P where
  v1 : Vec4P
  v2 : Vec4P
  v3 : Vec4P
  v4 : Vec4P
  v5 : Vec4P
  v6 : Vec4P

def sumSub (t : Trie6) (m0 m1 m2 m3 m4 m5 : Nat) : Vec6P :=
  (List.range (m0 + 1)).foldl (fun acc c0 =>
    let f0 := ffP m0 c0
    let t1 := t.getD c0 []
    (List.range (m1 + 1)).foldl (fun acc c1 =>
      let f1 := f0 * ffP m1 c1
      let t2 := t1.getD c1 []
      (List.range (m2 + 1)).foldl (fun acc c2 =>
        let f2 := f1 * ffP m2 c2
        let t3 := t2.getD c2 []
        (List.range (m3 + 1)).foldl (fun acc c3 =>
          let f3 := f2 * ffP m3 c3
          let t4 := t3.getD c3 []
          (List.range (m4 + 1)).foldl (fun acc c4 =>
            let f4 := f3 * ffP m4 c4
            let t5 := t4.getD c4 []
            (List.range (m5 + 1)).foldl (fun acc c5 =>
              let sz := c0 + c1 + c2 + c3 + c4 + c5
              if sz == 0 then acc else
              let f5 := f4 * ffP m5 c5
              let w := Vec4P.smul f5 (t5.getD c5 Vec4P.zero)
              match sz with
              | 1 => { acc with v1 := acc.v1.add w }
              | 2 => { acc with v2 := acc.v2.add w }
              | 3 => { acc with v3 := acc.v3.add w }
              | 4 => { acc with v4 := acc.v4.add w }
              | 5 => { acc with v5 := acc.v5.add w }
              | _ => { acc with v6 := acc.v6.add w }
            ) acc) acc) acc) acc) acc)
    ⟨Vec4P.zero, Vec4P.zero, Vec4P.zero, Vec4P.zero, Vec4P.zero, Vec4P.zero⟩

def checkBoundJ (j : Fin 3) : Bool :=
  let t := trieU j
  let r01 := rhs12P 0 1; let r02 := rhs12P 0 2; let r03 := rhs12P 0 3
  let r04 := rhs12P 0 4; let r05 := rhs12P 0 5; let r06 := rhs12P 0 6
  let r11 := rhs12P 1 1; let r12 := rhs12P 1 2; let r13 := rhs12P 1 3
  let r14 := rhs12P 1 4; let r15 := rhs12P 1 5; let r16 := rhs12P 1 6
  let r21 := rhs12P 2 1; let r22 := rhs12P 2 2; let r23 := rhs12P 2 3
  let r24 := rhs12P 2 4; let r25 := rhs12P 2 5; let r26 := rhs12P 2 6
  let b0 := U_NUM 0 j * D_COMMON
  let b1 := U_NUM 1 j * D_COMMON
  let b2 := U_NUM 2 j * D_COMMON
  (List.range 7).all fun m0 =>
    (List.range (7 - m0)).all fun m1 =>
      (List.range (7 - m0 - m1)).all fun m2 =>
        (List.range (7 - m0 - m1 - m2)).all fun m3 =>
          (List.range (7 - m0 - m1 - m2 - m3)).all fun m4 =>
            (List.range (7 - m0 - m1 - m2 - m3 - m4)).all fun m5 =>
              let vs := sumSub t m0 m1 m2 m3 m4 m5
              let s0 := W1 * vs.v1.dot r01 + W2 * vs.v2.dot r02 + W3 * vs.v3.dot r03 +
                        W4 * vs.v4.dot r04 + W5 * vs.v5.dot r05 + W6 * vs.v6.dot r06
              let s1 := W1 * vs.v1.dot r11 + W2 * vs.v2.dot r12 + W3 * vs.v3.dot r13 +
                        W4 * vs.v4.dot r14 + W5 * vs.v5.dot r15 + W6 * vs.v6.dot r16
              let s2 := W1 * vs.v1.dot r21 + W2 * vs.v2.dot r22 + W3 * vs.v3.dot r23 +
                        W4 * vs.v4.dot r24 + W5 * vs.v5.dot r25 + W6 * vs.v6.dot r26
              100000000 * s0 ≤ b0 && 100000000 * s1 ≤ b1 && 100000000 * s2 ≤ b2

theorem cert_rec0 : checkRec trieU0 (X4P 0) = true := by decide
theorem cert_rec1 : checkRec trieU1 (X4P 1) = true := by decide
theorem cert_rec2 : checkRec trieU2 (X4P 2) = true := by decide

set_option maxHeartbeats 600000 in
theorem cert_bound0 : checkBoundJ 0 = true := by decide
set_option maxHeartbeats 600000 in
theorem cert_bound1 : checkBoundJ 1 = true := by decide
set_option maxHeartbeats 600000 in
theorem cert_bound2 : checkBoundJ 2 = true := by decide

/-! ==========================================================================
    PART 4B: Soundness of `checkRec`/`checkBoundJ`, Lemma 3.1, and `C3641` Bound
    ========================================================================== -/

noncomputable section

def Vec4P.toReal (u : Vec4P) : Fin 4 → ℝ
  | 0 => (u.x0 : ℝ)
  | 1 => (u.x1 : ℝ)
  | 2 => (u.x2 : ℝ)
  | 3 => (u.x3 : ℝ)

lemma Vec4P.zero_toReal : Vec4P.zero.toReal = 0 := by
  ext i; fin_cases i <;> simp [Vec4P.toReal, Vec4P.zero]

lemma Vec4P.add_toReal (a b : Vec4P) : (a.add b).toReal = a.toReal + b.toReal := by
  ext i; fin_cases i <;> simp [Vec4P.toReal, Vec4P.add]

lemma Vec4P.smul_toReal (c : Int) (a : Vec4P) : (a.smul c).toReal = (c : ℝ) • a.toReal := by
  ext i; fin_cases i <;> simp [Vec4P.toReal, Vec4P.smul]

lemma Vec4P.dot_toReal (a b : Vec4P) : (a.dot b : ℝ) = dot4 a.toReal b.toReal := by
  unfold Vec4P.dot dot4
  simp [Vec4P.toReal]

/-- Gap basis vectors `X_j = P ∑_{r ≤ j} e_r` (`j = 0, 1, 2`). -/
def XVec (j : Fin 3) : Fin 4 → ℝ := (1 / 4 : ℝ) • (X4P j).toReal

/-- Trailing uniform weight vectors `w_k` (`k = 0, 1, 2`, giving weight `1/(k+1)` to the last `k+1` coords). -/
def wVec : Fin 3 → Fin 4 → ℝ
  | 0 => ![0, 0, 0, 1]
  | 1 => ![0, 0, 1 / 2, 1 / 2]
  | 2 => ![0, 1 / 3, 1 / 3, 1 / 3]

lemma wVec_sum_one (k : Fin 3) : wVec k 0 + wVec k 1 + wVec k 2 + wVec k 3 = 1 := by
  fin_cases k <;> simp [wVec] <;> norm_num

lemma wVec_nonneg (k : Fin 3) (i : Fin 4) : 0 ≤ wVec k i := by
  fin_cases k <;> fin_cases i <;> simp [wVec] <;> norm_num

lemma normSq4_XVec_le_one (j : Fin 3) : normSq4 (XVec j) ≤ 1 := by
  fin_cases j <;> (simp [normSq4, dot4, XVec, X4P, Vec4P.toReal]; norm_num)

lemma normSq4_PMat_wVec_le_one (k : Fin 3) : normSq4 (PMat.mulVec (wVec k)) ≤ 1 := by
  fin_cases k <;>
    (simp [normSq4, dot4, Matrix.mulVec, dotProduct, PMat, wVec, Fin.sum_univ_four]; norm_num)

lemma rhs12P_toReal (k : Fin 3) (i : ℕ) :
    (rhs12P k i).toReal = (12 : ℝ) • (wVec k + (2 * (i : ℝ) - 1) • eVec) := by
  ext t
  change (rhs12P k i).toReal t = 12 * (wVec k t + (2 * (i : ℝ) - 1) * eVec t)
  fin_cases k <;> fin_cases t <;>
    (simp [rhs12P, Vec4P.toReal, wVec, eVec]; ring)

/-- Exact base value `X_j^T P w_k = max(k + j - 2, 0) / (k + 1) - (j + 1) / 4`. -/
def baseVal : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -(1 / 4) | 0, 1 => -(1 / 2) | 0, 2 => -(3 / 4)
  | 1, 0 => -(1 / 4) | 1, 1 => -(1 / 2) | 1, 2 => -(1 / 4)
  | 2, 0 => -(1 / 4) | 2, 1 => -(1 / 6) | 2, 2 => -(1 / 12)

lemma dot4_XVec_PMat_wVec (k j : Fin 3) :
    dot4 (XVec j) (PMat.mulVec (wVec k)) = baseVal k j := by
  fin_cases k <;> fin_cases j <;>
    (simp [dot4, Matrix.mulVec, dotProduct, XVec, X4P, Vec4P.toReal, PMat, wVec, baseVal,
      Fin.sum_univ_four]; norm_num)

/-- Expansion of any zero-sum vector `x ∈ 1^⊥` in the gap basis `X_0, X_1, X_2`. -/
lemma horiz_eq_gap_comb (x : Fin 4 → ℝ) (hx : x 0 + x 1 + x 2 + x 3 = 0) :
    x = (x 0 - x 1) • XVec 0 + (x 1 - x 2) • XVec 1 + (x 2 - x 3) • XVec 2 := by
  ext i
  fin_cases i <;>
    (simp [XVec, X4P, Vec4P.toReal, Pi.add_apply, Pi.smul_apply]; linarith)

/-- The 6 symmetric edge adjacency matrices `E_f` on `Fin 4`. -/
def edgeMat (f : Fin 6) : Matrix (Fin 4) (Fin 4) ℝ :=
  match f with
  | 0 => fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  | 1 => fun i j => if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  | 2 => fun i j => if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0
  | 3 => fun i j => if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0
  | 4 => fun i j => if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1 else 0
  | 5 => fun i j => if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

/-- The 7 draw matrices: `E_0, ..., E_5` and `E_6 = 0`. -/
def E7 (t : Fin 7) : Matrix (Fin 4) (Fin 4) ℝ :=
  if h : t.val < 6 then edgeMat ⟨t.val, h⟩ else 0

def PE4Mat (f : Fin 6) : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • (PMat * edgeMat f)

def PE4Mat7 (t : Fin 7) : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ) • (PMat * E7 t)

def stepEdge (f : Fin 6) (u : Vec4P) : Vec4P :=
  match f with
  | 0 => stepEdge0 u
  | 1 => stepEdge1 u
  | 2 => stepEdge2 u
  | 3 => stepEdge3 u
  | 4 => stepEdge4 u
  | 5 => stepEdge5 u

lemma stepEdge_toReal (f : Fin 6) (u : Vec4P) :
    (stepEdge f u).toReal = (PE4Mat f)ᵀ.mulVec u.toReal := by
  ext i
  simp only [PE4Mat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases f <;> fin_cases i <;>
    simp [stepEdge, stepEdge0, stepEdge1, stepEdge2, stepEdge3, stepEdge4, stepEdge5,
      Vec4P.toReal, PMat, edgeMat] <;> ring

/-- The 6 edge deficits `δ_f = 1 - distSq4 (b u) (b v)`. -/
def δEdge (b : Fin 4 → Fin 4 → ℝ) : Fin 6 → ℝ
  | 0 => 1 - distSq4 (b 0) (b 1)
  | 1 => 1 - distSq4 (b 0) (b 2)
  | 2 => 1 - distSq4 (b 0) (b 3)
  | 3 => 1 - distSq4 (b 1) (b 2)
  | 4 => 1 - distSq4 (b 1) (b 3)
  | 5 => 1 - distSq4 (b 2) (b 3)

lemma δEdge_nonneg (b : Fin 4 → Fin 4 → ℝ) (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1) (f : Fin 6) :
    0 ≤ δEdge b f := by
  fin_cases f <;> (simp [δEdge]; linarith [hdiam 0 1, hdiam 0 2, hdiam 0 3, hdiam 1 2, hdiam 1 3, hdiam 2 3])

lemma sum_δEdge (b : Fin 4 → Fin 4 → ℝ) : ∑ f : Fin 6, δEdge b f = deficitSum4 b := by
  simp [Fin.sum_univ_six, δEdge, deficitSum4]

lemma ΔMat_eq_sum_edgeMat (b : Fin 4 → Fin 4 → ℝ) :
    ΔMat b = ∑ f : Fin 6, δEdge b f • edgeMat f := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp [ΔMat, δEdge, edgeMat] <;> exact distSq4_comm _ _

/-- Soundness of `checkRec`: extracts the exact recurrence for every `c0+...+c5 ≤ 6`. -/
lemma checkRec_sound (t : Trie6) (u0 : Vec4P) (h : checkRec t u0 = true) :
    (getT t 0 0 0 0 0 0 = u0) ∧
    (∀ c0 c1 c2 c3 c4 c5 : ℕ, c0 + c1 + c2 + c3 + c4 + c5 ≤ 6 →
      0 < c0 + c1 + c2 + c3 + c4 + c5 →
      (getT t c0 c1 c2 c3 c4 c5).toReal =
        (if c0 > 0 then (PE4Mat 0)ᵀ.mulVec (getT t (c0 - 1) c1 c2 c3 c4 c5).toReal else 0) +
        (if c1 > 0 then (PE4Mat 1)ᵀ.mulVec (getT t c0 (c1 - 1) c2 c3 c4 c5).toReal else 0) +
        (if c2 > 0 then (PE4Mat 2)ᵀ.mulVec (getT t c0 c1 (c2 - 1) c3 c4 c5).toReal else 0) +
        (if c3 > 0 then (PE4Mat 3)ᵀ.mulVec (getT t c0 c1 c2 (c3 - 1) c4 c5).toReal else 0) +
        (if c4 > 0 then (PE4Mat 4)ᵀ.mulVec (getT t c0 c1 c2 c3 (c4 - 1) c5).toReal else 0) +
        (if c5 > 0 then (PE4Mat 5)ᵀ.mulVec (getT t c0 c1 c2 c3 c4 (c5 - 1)).toReal else 0)) := by
  have hall : ∀ c0 c1 c2 c3 c4 c5 : ℕ, c0 + c1 + c2 + c3 + c4 + c5 ≤ 6 →
      let got := getT t c0 c1 c2 c3 c4 c5
      (if c0 + c1 + c2 + c3 + c4 + c5 == 0 then got == u0
       else
         let a0 := match c0 with | 0 => Vec4P.zero | n+1 => stepEdge0 (getT t n c1 c2 c3 c4 c5)
         let a1 := match c1 with | 0 => Vec4P.zero | n+1 => stepEdge1 (getT t c0 n c2 c3 c4 c5)
         let a2 := match c2 with | 0 => Vec4P.zero | n+1 => stepEdge2 (getT t c0 c1 n c3 c4 c5)
         let a3 := match c3 with | 0 => Vec4P.zero | n+1 => stepEdge3 (getT t c0 c1 c2 n c4 c5)
         let a4 := match c4 with | 0 => Vec4P.zero | n+1 => stepEdge4 (getT t c0 c1 c2 c3 n c5)
         let a5 := match c5 with | 0 => Vec4P.zero | n+1 => stepEdge5 (getT t c0 c1 c2 c3 c4 n)
         got == (a0.add a1).add ((a2.add a3).add (a4.add a5))) = true := by
    intro c0 c1 c2 c3 c4 c5 hsum
    unfold checkRec at h
    rw [List.all_eq_true] at h
    have h0 := h c0 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h0
    have h1 := h0 c1 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 c2 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h2
    have h3 := h2 c3 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h3
    have h4 := h3 c4 (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h4
    exact h4 c5 (List.mem_range.mpr (by omega))
  constructor
  · have h0 := hall 0 0 0 0 0 0 (by omega)
    simpa using h0
  · intro c0 c1 c2 c3 c4 c5 hle hpos
    have hc := hall c0 c1 c2 c3 c4 c5 hle
    have hne : (c0 + c1 + c2 + c3 + c4 + c5 == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
    rw [hc, Vec4P.add_toReal, Vec4P.add_toReal, Vec4P.add_toReal, Vec4P.add_toReal, Vec4P.add_toReal]
    have hstep : ∀ (f : Fin 6) (c : ℕ) (v : ℕ → Vec4P),
        (match c with | 0 => Vec4P.zero | n + 1 => stepEdge f (v n)).toReal =
        if c > 0 then (PE4Mat f)ᵀ.mulVec (v (c - 1)).toReal else 0 := by
      intro f c v
      cases c with
      | zero => simp [Vec4P.zero_toReal]
      | succ n => simp [stepEdge_toReal]
    have h0 := hstep 0 c0 (fun n => getT t n c1 c2 c3 c4 c5)
    have h1 := hstep 1 c1 (fun n => getT t c0 n c2 c3 c4 c5)
    have h2 := hstep 2 c2 (fun n => getT t c0 c1 n c3 c4 c5)
    have h3 := hstep 3 c3 (fun n => getT t c0 c1 c2 n c4 c5)
    have h4 := hstep 4 c4 (fun n => getT t c0 c1 c2 c3 n c5)
    have h5 := hstep 5 c5 (fun n => getT t c0 c1 c2 c3 c4 n)
    simp only [stepEdge] at h0 h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, h4, h5]
    abel

/-- Mathematical 6-fold multiset sum matching `sumSub`. -/
def multisetSum (t : Trie6) (i : ℕ) (m : Fin 6 → ℕ) : Fin 4 → ℝ :=
  ∑ c0 ∈ Finset.range (m 0 + 1),
  ∑ c1 ∈ Finset.range (m 1 + 1),
  ∑ c2 ∈ Finset.range (m 2 + 1),
  ∑ c3 ∈ Finset.range (m 3 + 1),
  ∑ c4 ∈ Finset.range (m 4 + 1),
  ∑ c5 ∈ Finset.range (m 5 + 1),
    if c0 + c1 + c2 + c3 + c4 + c5 = i then
      ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
        (getT t c0 c1 c2 c3 c4 c5).toReal
    else 0

/-- Generic `List.foldl` over `List.range n` for an additive projection into `Fin 4 → ℝ`. -/
lemma foldl_range_proj {α : Type} (proj : α → Fin 4 → ℝ) (step : α → ℕ → α) (g : ℕ → Fin 4 → ℝ)
    (hstep : ∀ acc k, proj (step acc k) = proj acc + g k) (n : ℕ) (init : α) :
    proj ((List.range n).foldl step init) = proj init + ∑ k ∈ Finset.range n, g k := by
  induction n generalizing init with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep, ih,
        Finset.sum_range_succ, add_assoc]

lemma sumSub_proj_toReal (t : Trie6) (m : Fin 6 → ℕ) (hm : ∑ f : Fin 6, m f ≤ 6) :
    (sumSub t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)).v1.toReal = multisetSum t 1 m ∧
    (sumSub t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)).v2.toReal = multisetSum t 2 m ∧
    (sumSub t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)).v3.toReal = multisetSum t 3 m ∧
    (sumSub t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)).v4.toReal = multisetSum t 4 m ∧
    (sumSub t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)).v5.toReal = multisetSum t 5 m ∧
    (sumSub t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)).v6.toReal = multisetSum t 6 m := by
  have hm_sum : m 0 + m 1 + m 2 + m 3 + m 4 + m 5 ≤ 6 := by
    simpa [Fin.sum_univ_six, add_assoc] using hm
  have hgen : ∀ (idx : ℕ) (proj : Vec6P → Vec4P),
      1 ≤ idx → idx ≤ 6 →
      proj ⟨Vec4P.zero, Vec4P.zero, Vec4P.zero, Vec4P.zero, Vec4P.zero, Vec4P.zero⟩ = Vec4P.zero →
      (∀ (acc : Vec6P) (sz : ℕ) (w : Vec4P), sz ≤ 6 →
        (proj (if sz == 0 then acc else match sz with
          | 1 => { acc with v1 := acc.v1.add w }
          | 2 => { acc with v2 := acc.v2.add w }
          | 3 => { acc with v3 := acc.v3.add w }
          | 4 => { acc with v4 := acc.v4.add w }
          | 5 => { acc with v5 := acc.v5.add w }
          | _ => { acc with v6 := acc.v6.add w })).toReal =
        (proj acc).toReal + (if sz = idx then w.toReal else 0)) →
      (proj (sumSub t (m 0) (m 1) (m 2) (m 3) (m 4) (m 5))).toReal = multisetSum t idx m := by
    intro idx proj h1 h6 hzero hupd
    unfold sumSub multisetSum
    -- Peel off the 6 nested `List.foldl`s using `foldl_range_proj`!
    have hfold : ∀ (n : ℕ) (f : Vec6P → ℕ → Vec6P) (g : ℕ → Fin 4 → ℝ) (init : Vec6P),
        (∀ acc k, k < n → (proj (f acc k)).toReal = (proj acc).toReal + g k) →
        (proj ((List.range n).foldl f init)).toReal = (proj init).toReal + ∑ k ∈ Finset.range n, g k := by
      intro n f g init hf
      induction n generalizing init with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            hf _ k (Nat.lt_succ_self k), ih init (fun acc j hj => hf acc j (Nat.lt_succ_of_lt hj)),
            Finset.sum_range_succ, add_assoc]
    rw [hfold (m 0 + 1) _ (fun c0 =>
        ∑ c1 ∈ Finset.range (m 1 + 1), ∑ c2 ∈ Finset.range (m 2 + 1),
        ∑ c3 ∈ Finset.range (m 3 + 1), ∑ c4 ∈ Finset.range (m 4 + 1),
        ∑ c5 ∈ Finset.range (m 5 + 1),
          if c0 + c1 + c2 + c3 + c4 + c5 = idx then
            ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
              (getT t c0 c1 c2 c3 c4 c5).toReal else 0)]
    · rw [hzero, Vec4P.zero_toReal, zero_add]
    · intro acc0 c0 hc0
      rw [hfold (m 1 + 1) _ (fun c1 =>
          ∑ c2 ∈ Finset.range (m 2 + 1), ∑ c3 ∈ Finset.range (m 3 + 1),
          ∑ c4 ∈ Finset.range (m 4 + 1), ∑ c5 ∈ Finset.range (m 5 + 1),
            if c0 + c1 + c2 + c3 + c4 + c5 = idx then
              ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
                (getT t c0 c1 c2 c3 c4 c5).toReal else 0)]
      intro acc1 c1 hc1
      rw [hfold (m 2 + 1) _ (fun c2 =>
          ∑ c3 ∈ Finset.range (m 3 + 1), ∑ c4 ∈ Finset.range (m 4 + 1),
          ∑ c5 ∈ Finset.range (m 5 + 1),
            if c0 + c1 + c2 + c3 + c4 + c5 = idx then
              ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
                (getT t c0 c1 c2 c3 c4 c5).toReal else 0)]
      intro acc2 c2 hc2
      rw [hfold (m 3 + 1) _ (fun c3 =>
          ∑ c4 ∈ Finset.range (m 4 + 1), ∑ c5 ∈ Finset.range (m 5 + 1),
            if c0 + c1 + c2 + c3 + c4 + c5 = idx then
              ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
                (getT t c0 c1 c2 c3 c4 c5).toReal else 0)]
      intro acc3 c3 hc3
      rw [hfold (m 4 + 1) _ (fun c4 =>
          ∑ c5 ∈ Finset.range (m 5 + 1),
            if c0 + c1 + c2 + c3 + c4 + c5 = idx then
              ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
                (getT t c0 c1 c2 c3 c4 c5).toReal else 0)]
      intro acc4 c4 hc4
      rw [hfold (m 5 + 1) _ (fun c5 =>
          if c0 + c1 + c2 + c3 + c4 + c5 = idx then
            ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
              (getT t c0 c1 c2 c3 c4 c5).toReal else 0)]
      intro acc5 c5 hc5
      have hsz_le : c0 + c1 + c2 + c3 + c4 + c5 ≤ 6 := by omega
      have h := hupd acc5 (c0 + c1 + c2 + c3 + c4 + c5)
        (Vec4P.smul (ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5)
          (getT t c0 c1 c2 c3 c4 c5)) hsz_le
      simpa [getT, Vec4P.smul_toReal] using h
  refine ⟨hgen 1 Vec6P.v1 (by omega) (by omega) rfl ?_,
          hgen 2 Vec6P.v2 (by omega) (by omega) rfl ?_,
          hgen 3 Vec6P.v3 (by omega) (by omega) rfl ?_,
          hgen 4 Vec6P.v4 (by omega) (by omega) rfl ?_,
          hgen 5 Vec6P.v5 (by omega) (by omega) rfl ?_,
          hgen 6 Vec6P.v6 (by omega) (by omega) rfl ?_⟩
  all_goals
    intro acc sz w hsz
    interval_cases sz <;> simp [Vec4P.add_toReal]

/-- Falling factorial recurrence `m * ffP (m - 1) c = ffP m (c + 1)` for `m ≤ 6`, `c < m`. -/
lemma mul_ffP_pred (m c : ℕ) (hm : m ≤ 6) (hcm : c < m) :
    (m : ℤ) * ffP (m - 1) c = ffP m (c + 1) := by
  interval_cases m <;> interval_cases c <;> decide

/-- Edge-type count vector of a draw sequence `w : Fin n → Fin 7`. -/
def countVec {n : ℕ} (w : Fin n → Fin 7) (f : Fin 6) : ℕ :=
  (Finset.univ.filter fun r : Fin n => w r = ⟨f.val, by omega⟩).card

lemma sum_countVec_le {n : ℕ} (w : Fin n → Fin 7) : ∑ f : Fin 6, countVec w f ≤ n := by
  have hcard : ∑ f : Fin 6, (Finset.univ.filter fun r : Fin n => w r = ⟨f.val, by omega⟩).card =
      (Finset.univ.biUnion fun f : Fin 6 => Finset.univ.filter fun r : Fin n => w r = ⟨f.val, by omega⟩).card := by
    symm
    refine Finset.card_biUnion fun f1 _ f2 _ hne => ?_
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    have hval : f1.val = f2.val := by
      have := congr_arg Fin.val (hr1.symm.trans hr2)
      simpa using this
    exact hne (Fin.ext hval)
  calc ∑ f : Fin 6, countVec w f
      = (Finset.univ.biUnion fun f : Fin 6 => Finset.univ.filter fun r : Fin n => w r = ⟨f.val, by omega⟩).card := hcard
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- Injection `Fin n → Fin (n + 1)` skipping `a`, matching `Equiv.Perm.decomposeFin.symm`. -/
def skipA {n : ℕ} (a : Fin (n + 1)) (r : Fin n) : Fin (n + 1) :=
  Equiv.swap 0 a r.succ

lemma skipA_injective {n : ℕ} (a : Fin (n + 1)) : Function.Injective (skipA a) :=
  (Equiv.swap 0 a).injective.comp (Fin.succ_injective n)

lemma skipA_ne {n : ℕ} (a : Fin (n + 1)) (r : Fin n) : skipA a r ≠ a := by
  intro h
  have h1 : (Equiv.swap 0 a) r.succ = (Equiv.swap 0 a) 0 := by simpa [skipA] using h
  have h2 := (Equiv.swap 0 a).injective h1
  exact Fin.succ_ne_zero r h2

lemma exists_skipA_eq {n : ℕ} {a x : Fin (n + 1)} (h : x ≠ a) : ∃ r : Fin n, skipA a r = x := by
  have hne0 : (Equiv.swap 0 a) x ≠ 0 := by
    intro h0
    have h1 := congr_arg (Equiv.swap 0 a) h0
    simp at h1
    exact h h1
  obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero hne0
  refine ⟨r, ?_⟩
  unfold skipA
  rw [hr]
  simp

lemma countVec_skipA {n : ℕ} (w : Fin (n + 1) → Fin 7) (a : Fin (n + 1)) (f0 : Fin 6)
    (ha : w a = ⟨f0.val, by omega⟩) (f : Fin 6) :
    countVec (w ∘ skipA a) f = if f = f0 then countVec w f - 1 else countVec w f := by
  unfold countVec
  have himg : (Finset.univ.filter fun r : Fin n => w (skipA a r) = ⟨f.val, by omega⟩).map
      ⟨skipA a, skipA_injective a⟩ =
      (Finset.univ.filter fun r : Fin (n + 1) => w r = ⟨f.val, by omega⟩).erase a := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_erase]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨skipA_ne a r, hr⟩
    · rintro ⟨hne, hx⟩
      obtain ⟨r, rfl⟩ := exists_skipA_eq hne
      exact ⟨r, hx, rfl⟩
  have hcard : (Finset.univ.filter fun r : Fin n => w (skipA a r) = ⟨f.val, by omega⟩).card =
      ((Finset.univ.filter fun r : Fin (n + 1) => w r = ⟨f.val, by omega⟩).erase a).card := by
    rw [← himg, Finset.card_map]
  simp only [Function.comp_apply, hcard]
  split_ifs with hff
  · subst hff
    exact Finset.card_erase_of_mem (by simp [ha])
  · rw [Finset.erase_eq_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha]
    intro heq
    exact hff (Fin.ext (by simpa using congr_arg Fin.val heq)).symm

/-- Ordered product of the first `i` draw matrices `(4 P E7(w(σ 0))) * ... * (4 P E7(w(σ (i-1))))`. -/
def drawProd {n : ℕ} (w : Fin n → Fin 7) (σ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i ≤ n) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (List.ofFn fun r : Fin i => PE4Mat7 (w (σ ⟨r.val, lt_of_lt_of_le r.isLt hi⟩))).prod

set_option maxHeartbeats 600000 in
/-- **Core Permutation-Averaging Identity (Xiang Lemma 3.1):**
For every `j : Fin 3`, `i ≤ n ≤ 6`, and `w : Fin n → Fin 7`,
`∑_{σ ∈ S_n} (drawProd w σ i)ᵀ *ᵥ (X4P j) = (n - i)! • multisetSum (trieU j) i (countVec w)`. -/
lemma permSum_eq_multisetSum (j : Fin 3) (i : ℕ) :
    ∀ {n : ℕ} (hi : i ≤ n) (hn : n ≤ 6) (w : Fin n → Fin 7),
      ∑ σ : Equiv.Perm (Fin n), (drawProd w σ i hi)ᵀ.mulVec (X4P j).toReal =
        ((Nat.factorial (n - i) : ℕ) : ℝ) • multisetSum (trieU j) i (countVec w) := by
  have hrec : checkRec (trieU j) (X4P j) = true := by
    fin_cases j
    · exact cert_rec0
    · exact cert_rec1
    · exact cert_rec2
  obtain ⟨hrec0, hrec_step⟩ := checkRec_sound (trieU j) (X4P j) hrec
  induction i with
  | zero =>
    intro n _ hn w
    have hprod0 : ∀ σ : Equiv.Perm (Fin n), drawProd w σ 0 (Nat.zero_le n) = 1 := by
      intro σ; simp [drawProd]
    simp only [hprod0, Matrix.transpose_one, Matrix.one_mulVec, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.sub_zero]
    -- Show `multisetSum (trieU j) 0 (countVec w) = (X4P j).toReal`
    have hms0 : multisetSum (trieU j) 0 (countVec w) = (X4P j).toReal := by
      unfold multisetSum
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 0]
            · rw [Finset.sum_eq_single 0]
              · rw [Finset.sum_eq_single 0]
                · simp [ffP, hrec0]
                · intro c5 _ hc5; exact if_neg (by omega)
                · simp
              · intro c4 _ hc4
                exact Finset.sum_eq_zero fun c5 _ => if_neg (by omega)
              · simp
            · intro c3 _ hc3
              exact Finset.sum_eq_zero fun c4 _ => Finset.sum_eq_zero fun c5 _ => if_neg (by omega)
            · simp
          · intro c2 _ hc2
            exact Finset.sum_eq_zero fun c3 _ => Finset.sum_eq_zero fun c4 _ =>
              Finset.sum_eq_zero fun c5 _ => if_neg (by omega)
          · simp
        · intro c1 _ hc1
          exact Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun c3 _ =>
            Finset.sum_eq_zero fun c4 _ => Finset.sum_eq_zero fun c5 _ => if_neg (by omega)
        · simp
      · intro c0 _ hc0
        exact Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ =>
          Finset.sum_eq_zero fun c3 _ => Finset.sum_eq_zero fun c4 _ =>
          Finset.sum_eq_zero fun c5 _ => if_neg (by omega)
      · simp
    rw [hms0]
    ext t; simp [Pi.smul_apply]
  | succ k ih =>
    intro n hi hn w
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hk_le : k ≤ n' := by omega
    have hn'_le : n' ≤ 6 := by omega
    -- Reindex `σ : Perm (Fin (n'+1))` by `cyc := (⟨k, hi⟩ : Fin (n'+1)).cycleRange`!
    let cyc : Equiv.Perm (Fin (n' + 1)) := (⟨k, hi⟩ : Fin (n' + 1)).cycleRange
    have hreidx :
        ∑ σ : Equiv.Perm (Fin (n' + 1)), (drawProd w σ (k + 1) hi)ᵀ.mulVec (X4P j).toReal =
        ∑ a : Fin (n' + 1), ∑ τ : Equiv.Perm (Fin n'),
          (PE4Mat7 (w a))ᵀ.mulVec ((drawProd (w ∘ skipA a) τ k hk_le)ᵀ.mulVec (X4P j).toReal) := by
      let ePerm : Equiv.Perm (Fin (n' + 1)) ≃ Fin (n' + 1) × Equiv.Perm (Fin n') :=
        (Equiv.mulRight cyc⁻¹).trans Equiv.Perm.decomposeFin
      rw [← Equiv.sum_comp ePerm.symm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ => ?_
      set σ : Equiv.Perm (Fin (n' + 1)) := ePerm.symm (a, τ)
      have hσ_app : ∀ x : Fin (n' + 1), σ x = (Equiv.Perm.decomposeFin.symm (a, τ)) (cyc x) := by
        intro x
        simp only [σ, ePerm, Equiv.symm_trans_apply, Equiv.mulRight_symm, Equiv.coe_mulRight,
          inv_inv, Equiv.Perm.coe_mul, Function.comp_apply]
      have hσ_k : σ ⟨k, hi⟩ = a := by
        rw [hσ_app, Fin.cycleRange_self]
        exact Equiv.Perm.decomposeFin_symm_apply_zero a τ
      have hσ_lt : ∀ r : Fin k, σ ⟨r.val, by omega⟩ = skipA a (τ ⟨r.val, by omega⟩) := by
        intro r
        have hlt : (⟨r.val, by omega⟩ : Fin (n' + 1)) < ⟨k, hi⟩ := r.isLt
        have hcyc : cyc ⟨r.val, by omega⟩ = (⟨r.val, by omega⟩ : Fin n').succ := by
          have h := Fin.cycleRange_of_lt hlt
          apply Fin.ext
          have hv : ((⟨r.val, by omega⟩ : Fin (n' + 1)) + 1).val = r.val + 1 := by
            rw [Fin.val_add_one_of_lt (by show r.val < n'; omega)]
          simpa [cyc, hv] using congr_arg Fin.val h
        rw [hσ_app, hcyc]
        exact Equiv.Perm.decomposeFin_symm_apply_succ τ a ⟨r.val, by omega⟩
      have hprod_split : drawProd w σ (k + 1) hi =
          drawProd (w ∘ skipA a) τ k hk_le * PE4Mat7 (w a) := by
        unfold drawProd
        rw [List.ofFn_succ' (f := fun r : Fin (k + 1) => PE4Mat7 (w (σ ⟨r.val, lt_of_lt_of_le r.isLt hi⟩)))]
        rw [List.prod_concat]
        have hlist : (fun r : Fin k => PE4Mat7 (w (σ ⟨r.castSucc.val, lt_of_lt_of_le r.castSucc.isLt hi⟩))) =
            (fun r : Fin k => PE4Mat7 ((w ∘ skipA a) (τ ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩))) := by
          funext r
          simp only [Fin.coe_castSucc, Function.comp_apply, hσ_lt r]
        rw [hlist]
        have hlast : PE4Mat7 (w (σ ⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hi⟩)) = PE4Mat7 (w a) := by
          simp only [Fin.val_last, hσ_k]
        rw [hlast]
      rw [hprod_split, Matrix.transpose_mul, Matrix.mulVec_mulVec]
    rw [hreidx]
    -- Apply IH to the inner sum over `τ`!
    have hinner : ∀ a : Fin (n' + 1),
        ∑ τ : Equiv.Perm (Fin n'),
          (PE4Mat7 (w a))ᵀ.mulVec ((drawProd (w ∘ skipA a) τ k hk_le)ᵀ.mulVec (X4P j).toReal) =
        ((Nat.factorial (n' - k) : ℕ) : ℝ) •
          (PE4Mat7 (w a))ᵀ.mulVec (multisetSum (trieU j) k (countVec (w ∘ skipA a))) := by
      intro a
      rw [← Matrix.mulVec_sum, ih hk_le hn'_le (w ∘ skipA a), Matrix.mulVec_smul]
    simp_rw [hinner, ← Finset.smul_sum]
    have hsub_eq : n' + 1 - (k + 1) = n' - k := by omega
    rw [hsub_eq]
    congr 1
    -- Partition `a : Fin (n'+1)` by `w a = f` (`f : Fin 6`); `w a = 6` contributes `0`!
    set m := countVec w
    have hm_le : m 0 + m 1 + m 2 + m 3 + m 4 + m 5 ≤ 6 := by
      have h1 := sum_countVec_le w
      simp only [Fin.sum_univ_six, add_assoc] at h1
      change m 0 + (m 1 + (m 2 + (m 3 + (m 4 + m 5)))) ≤ n' + 1 at h1
      omega
    have hpart :
        ∑ a : Fin (n' + 1), (PE4Mat7 (w a))ᵀ.mulVec (multisetSum (trieU j) k (countVec (w ∘ skipA a))) =
        ∑ f : Fin 6, ((m f : ℕ) : ℝ) •
          (PE4Mat f)ᵀ.mulVec (multisetSum (trieU j) k (fun g => if g = f then m g - 1 else m g)) := by
      have hwa_zero : ∀ a : Fin (n' + 1), w a = ⟨6, by decide⟩ →
          (PE4Mat7 (w a))ᵀ.mulVec (multisetSum (trieU j) k (countVec (w ∘ skipA a))) = 0 := by
        intro a ha
        simp [ha, PE4Mat7, E7]
      have hsplit : ∑ a : Fin (n' + 1),
          (PE4Mat7 (w a))ᵀ.mulVec (multisetSum (trieU j) k (countVec (w ∘ skipA a))) =
          ∑ t : Fin 7, ∑ a ∈ Finset.univ.filter (fun a : Fin (n' + 1) => w a = t),
            (PE4Mat7 (w a))ᵀ.mulVec (multisetSum (trieU j) k (countVec (w ∘ skipA a))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := w) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [hsplit]
      rw [Fin.sum_univ_castSucc]
      have hlast : ∑ a ∈ Finset.univ.filter (fun a : Fin (n' + 1) => w a = Fin.last 6),
          (PE4Mat7 (w a))ᵀ.mulVec (multisetSum (trieU j) k (countVec (w ∘ skipA a))) = 0 :=
        Finset.sum_eq_zero fun a ha => hwa_zero a (Finset.mem_filter.mp ha).2
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin (n' + 1) => w a = f.castSucc),
          (PE4Mat7 (w a))ᵀ.mulVec (multisetSum (trieU j) k (countVec (w ∘ skipA a))) =
          (PE4Mat f)ᵀ.mulVec (multisetSum (trieU j) k (fun g => if g = f then m g - 1 else m g)) := by
        intro a ha
        have hwa : w a = ⟨f.val, by omega⟩ := (Finset.mem_filter.mp ha).2
        have hPE : PE4Mat7 (w a) = PE4Mat f := by simp [PE4Mat7, PE4Mat, E7, hwa, f.isLt]
        have hcnt : countVec (w ∘ skipA a) = fun g => if g = f then m g - 1 else m g := by
          ext g; exact countVec_skipA w a f hwa g
        rw [hPE, hcnt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun a : Fin (n' + 1) => w a = f.castSucc)).card = m f := rfl
      rw [hcard]
      ext t; simp [Pi.smul_apply]
    rw [hpart]
    -- Now match each `f : Fin 6` term with the `c_f > 0` part of `multisetSum (trieU j) (k + 1) m`!
    have hshift : ∀ (f : Fin 6),
        ((m f : ℕ) : ℝ) •
          (PE4Mat f)ᵀ.mulVec (multisetSum (trieU j) k (fun g => if g = f then m g - 1 else m g)) =
        ∑ c0 ∈ Finset.range (m 0 + 1), ∑ c1 ∈ Finset.range (m 1 + 1),
        ∑ c2 ∈ Finset.range (m 2 + 1), ∑ c3 ∈ Finset.range (m 3 + 1),
        ∑ c4 ∈ Finset.range (m 4 + 1), ∑ c5 ∈ Finset.range (m 5 + 1),
          if c0 + c1 + c2 + c3 + c4 + c5 = k + 1 then
            ((ffP (m 0) c0 * ffP (m 1) c1 * ffP (m 2) c2 * ffP (m 3) c3 * ffP (m 4) c4 * ffP (m 5) c5 : ℤ) : ℝ) •
              (match f with
               | 0 => if c0 > 0 then (PE4Mat 0)ᵀ.mulVec (getT (trieU j) (c0 - 1) c1 c2 c3 c4 c5).toReal else 0
               | 1 => if c1 > 0 then (PE4Mat 1)ᵀ.mulVec (getT (trieU j) c0 (c1 - 1) c2 c3 c4 c5).toReal else 0
               | 2 => if c2 > 0 then (PE4Mat 2)ᵀ.mulVec (getT (trieU j) c0 c1 (c2 - 1) c3 c4 c5).toReal else 0
               | 3 => if c3 > 0 then (PE4Mat 3)ᵀ.mulVec (getT (trieU j) c0 c1 c2 (c3 - 1) c4 c5).toReal else 0
               | 4 => if c4 > 0 then (PE4Mat 4)ᵀ.mulVec (getT (trieU j) c0 c1 c2 c3 (c4 - 1) c5).toReal else 0
               | 5 => if c5 > 0 then (PE4Mat 5)ᵀ.mulVec (getT (trieU j) c0 c1 c2 c3 c4 (c5 - 1)).toReal else 0)
          else 0 := by
      intro f
      unfold multisetSum
      simp only [Matrix.mulVec_sum, Finset.smul_sum]
      match f with
      | 0 =>
        simp only [↓reduceIte, Fin.reduceEq]
        by_cases hm0 : m 0 = 0
        · simp [hm0]
        · obtain ⟨m0', hm0'⟩ : ∃ m0', m 0 = m0' + 1 := ⟨m 0 - 1, by omega⟩
          rw [hm0', Nat.add_sub_cancel, Finset.sum_range_succ' (n := m0' + 1)]
          simp only [lt_self_iff_false, ↓reduceIte, smul_zero, ite_self, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun c0 hc0 => Finset.sum_congr rfl fun c1 _ =>
            Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun c3 _ =>
            Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c5 _ => ?_
          have hcm : c0 < m0' + 1 := Finset.mem_range.mp hc0
          have hff := mul_ffP_pred (m0' + 1) c0 (by omega) hcm
          by_cases h1 : c0 + c1 + c2 + c3 + c4 + c5 = k
          · have h2 : c0 + 1 + c1 + c2 + c3 + c4 + c5 = k + 1 := by omega
            simp only [h1, h2, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Matrix.mulVec_smul, smul_smul]
            congr 1
            have hff' : (((m0' + 1 : ℕ) : ℝ) * (ffP m0' c0 : ℝ)) = (ffP (m0' + 1) (c0 + 1) : ℝ) := by
              exact_mod_cast (by simpa using hff : ((m0' + 1 : ℕ) : ℤ) * ffP m0' c0 = ffP (m0' + 1) (c0 + 1))
            simp only [Int.cast_mul]; rw [← hff']; ring
          · have h2 : ¬(c0 + 1 + c1 + c2 + c3 + c4 + c5 = k + 1) := by omega
            simp [h1, h2]
      | 1 =>
        simp only [↓reduceIte, Fin.reduceEq]
        by_cases hm1 : m 1 = 0
        · simp [hm1]
        · obtain ⟨m1', hm1'⟩ : ∃ m1', m 1 = m1' + 1 := ⟨m 1 - 1, by omega⟩
          rw [hm1', Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun c0 _ => ?_
          rw [Finset.sum_range_succ' (n := m1' + 1)]
          simp only [lt_self_iff_false, ↓reduceIte, smul_zero, ite_self, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun c1 hc1 => Finset.sum_congr rfl fun c2 _ =>
            Finset.sum_congr rfl fun c3 _ => Finset.sum_congr rfl fun c4 _ =>
            Finset.sum_congr rfl fun c5 _ => ?_
          have hcm : c1 < m1' + 1 := Finset.mem_range.mp hc1
          have hff := mul_ffP_pred (m1' + 1) c1 (by omega) hcm
          by_cases h1 : c0 + c1 + c2 + c3 + c4 + c5 = k
          · have h2 : c0 + (c1 + 1) + c2 + c3 + c4 + c5 = k + 1 := by omega
            simp only [h1, h2, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Matrix.mulVec_smul, smul_smul]
            congr 1
            have hff' : (((m1' + 1 : ℕ) : ℝ) * (ffP m1' c1 : ℝ)) = (ffP (m1' + 1) (c1 + 1) : ℝ) := by
              exact_mod_cast (by simpa using hff : ((m1' + 1 : ℕ) : ℤ) * ffP m1' c1 = ffP (m1' + 1) (c1 + 1))
            simp only [Int.cast_mul]; rw [← hff']; ring
          · have h2 : ¬(c0 + (c1 + 1) + c2 + c3 + c4 + c5 = k + 1) := by omega
            simp [h1, h2]
      | 2 =>
        simp only [↓reduceIte, Fin.reduceEq]
        by_cases hm2 : m 2 = 0
        · simp [hm2]
        · obtain ⟨m2', hm2'⟩ : ∃ m2', m 2 = m2' + 1 := ⟨m 2 - 1, by omega⟩
          rw [hm2', Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ => ?_
          rw [Finset.sum_range_succ' (n := m2' + 1)]
          simp only [lt_self_iff_false, ↓reduceIte, smul_zero, ite_self, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun c2 hc2 => Finset.sum_congr rfl fun c3 _ =>
            Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c5 _ => ?_
          have hcm : c2 < m2' + 1 := Finset.mem_range.mp hc2
          have hff := mul_ffP_pred (m2' + 1) c2 (by omega) hcm
          by_cases h1 : c0 + c1 + c2 + c3 + c4 + c5 = k
          · have h2 : c0 + c1 + (c2 + 1) + c3 + c4 + c5 = k + 1 := by omega
            simp only [h1, h2, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Matrix.mulVec_smul, smul_smul]
            congr 1
            have hff' : (((m2' + 1 : ℕ) : ℝ) * (ffP m2' c2 : ℝ)) = (ffP (m2' + 1) (c2 + 1) : ℝ) := by
              exact_mod_cast (by simpa using hff : ((m2' + 1 : ℕ) : ℤ) * ffP m2' c2 = ffP (m2' + 1) (c2 + 1))
            simp only [Int.cast_mul]; rw [← hff']; ring
          · have h2 : ¬(c0 + c1 + (c2 + 1) + c3 + c4 + c5 = k + 1) := by omega
            simp [h1, h2]
      | 3 =>
        simp only [↓reduceIte, Fin.reduceEq]
        by_cases hm3 : m 3 = 0
        · simp [hm3]
        · obtain ⟨m3', hm3'⟩ : ∃ m3', m 3 = m3' + 1 := ⟨m 3 - 1, by omega⟩
          rw [hm3', Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
            Finset.sum_congr rfl fun c2 _ => ?_
          rw [Finset.sum_range_succ' (n := m3' + 1)]
          simp only [lt_self_iff_false, ↓reduceIte, smul_zero, ite_self, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun c3 hc3 => Finset.sum_congr rfl fun c4 _ =>
            Finset.sum_congr rfl fun c5 _ => ?_
          have hcm : c3 < m3' + 1 := Finset.mem_range.mp hc3
          have hff := mul_ffP_pred (m3' + 1) c3 (by omega) hcm
          by_cases h1 : c0 + c1 + c2 + c3 + c4 + c5 = k
          · have h2 : c0 + c1 + c2 + (c3 + 1) + c4 + c5 = k + 1 := by omega
            simp only [h1, h2, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Matrix.mulVec_smul, smul_smul]
            congr 1
            have hff' : (((m3' + 1 : ℕ) : ℝ) * (ffP m3' c3 : ℝ)) = (ffP (m3' + 1) (c3 + 1) : ℝ) := by
              exact_mod_cast (by simpa using hff : ((m3' + 1 : ℕ) : ℤ) * ffP m3' c3 = ffP (m3' + 1) (c3 + 1))
            simp only [Int.cast_mul]; rw [← hff']; ring
          · have h2 : ¬(c0 + c1 + c2 + (c3 + 1) + c4 + c5 = k + 1) := by omega
            simp [h1, h2]
      | 4 =>
        simp only [↓reduceIte, Fin.reduceEq]
        by_cases hm4 : m 4 = 0
        · simp [hm4]
        · obtain ⟨m4', hm4'⟩ : ∃ m4', m 4 = m4' + 1 := ⟨m 4 - 1, by omega⟩
          rw [hm4', Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
            Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun c3 _ => ?_
          rw [Finset.sum_range_succ' (n := m4' + 1)]
          simp only [lt_self_iff_false, ↓reduceIte, smul_zero, ite_self, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun c4 hc4 => Finset.sum_congr rfl fun c5 _ => ?_
          have hcm : c4 < m4' + 1 := Finset.mem_range.mp hc4
          have hff := mul_ffP_pred (m4' + 1) c4 (by omega) hcm
          by_cases h1 : c0 + c1 + c2 + c3 + c4 + c5 = k
          · have h2 : c0 + c1 + c2 + c3 + (c4 + 1) + c5 = k + 1 := by omega
            simp only [h1, h2, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Matrix.mulVec_smul, smul_smul]
            congr 1
            have hff' : (((m4' + 1 : ℕ) : ℝ) * (ffP m4' c4 : ℝ)) = (ffP (m4' + 1) (c4 + 1) : ℝ) := by
              exact_mod_cast (by simpa using hff : ((m4' + 1 : ℕ) : ℤ) * ffP m4' c4 = ffP (m4' + 1) (c4 + 1))
            simp only [Int.cast_mul]; rw [← hff']; ring
          · have h2 : ¬(c0 + c1 + c2 + c3 + (c4 + 1) + c5 = k + 1) := by omega
            simp [h1, h2]
      | 5 =>
        simp only [↓reduceIte, Fin.reduceEq]
        by_cases hm5 : m 5 = 0
        · simp [hm5]
        · obtain ⟨m5', hm5'⟩ : ∃ m5', m 5 = m5' + 1 := ⟨m 5 - 1, by omega⟩
          rw [hm5', Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun c1 _ =>
            Finset.sum_congr rfl fun c2 _ => Finset.sum_congr rfl fun c3 _ =>
            Finset.sum_congr rfl fun c4 _ => ?_
          rw [Finset.sum_range_succ' (n := m5' + 1)]
          simp only [lt_self_iff_false, ↓reduceIte, smul_zero, ite_self, add_zero]
          refine Finset.sum_congr rfl fun c5 hc5 => ?_
          have hcm : c5 < m5' + 1 := Finset.mem_range.mp hc5
          have hff := mul_ffP_pred (m5' + 1) c5 (by omega) hcm
          by_cases h1 : c0 + c1 + c2 + c3 + c4 + c5 = k
          · have h2 : c0 + c1 + c2 + c3 + c4 + (c5 + 1) = k + 1 := by omega
            simp only [h1, h2, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Matrix.mulVec_smul, smul_smul]
            congr 1
            have hff' : (((m5' + 1 : ℕ) : ℝ) * (ffP m5' c5 : ℝ)) = (ffP (m5' + 1) (c5 + 1) : ℝ) := by
              exact_mod_cast (by simpa using hff : ((m5' + 1 : ℕ) : ℤ) * ffP m5' c5 = ffP (m5' + 1) (c5 + 1))
            simp only [Int.cast_mul]; rw [← hff']; ring
          · have h2 : ¬(c0 + c1 + c2 + c3 + c4 + (c5 + 1) = k + 1) := by omega
            simp [h1, h2]
    simp_rw [hshift, Fin.sum_univ_six]
    unfold multisetSum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c0 hc0 => Finset.sum_congr rfl fun c1 hc1 =>
      Finset.sum_congr rfl fun c2 hc2 => Finset.sum_congr rfl fun c3 hc3 =>
      Finset.sum_congr rfl fun c4 hc4 => Finset.sum_congr rfl fun c5 hc5 => ?_
    by_cases hsum : c0 + c1 + c2 + c3 + c4 + c5 = k + 1
    · simp only [hsum, ↓reduceIte]
      have hle6 : c0 + c1 + c2 + c3 + c4 + c5 ≤ 6 := by
        have := Finset.mem_range.mp hc0; have := Finset.mem_range.mp hc1
        have := Finset.mem_range.mp hc2; have := Finset.mem_range.mp hc3
        have := Finset.mem_range.mp hc4; have := Finset.mem_range.mp hc5
        omega
      have hpos : 0 < c0 + c1 + c2 + c3 + c4 + c5 := by omega
      rw [hrec_step c0 c1 c2 c3 c4 c5 hle6 hpos]
      simp only [smul_add]
    · simp only [hsum, ↓reduceIte, add_zero]

/-- Exact rational upper bound `s_max = 218 / 1141` for `S ≥ 3641 / 10000`. -/
def sMax : ℝ := 218 / 1141

/-- Soundness of `checkBoundJ`: for every `k, j : Fin 3` and `m : Fin 6 → ℕ` with `∑ m ≤ 6`,
the sixth-order sampling-without-replacement average is bounded by `U_NUM k j / 10^8`. -/
lemma checkBoundJ_sound (k j : Fin 3) (m : Fin 6 → ℕ) (hm : ∑ f : Fin 6, m f ≤ 6) :
    ∑ i ∈ Finset.range 6,
      cBinom (i + 1) * sMax ^ (i + 1) *
        (dot4 (multisetSum (trieU j) (i + 1) m) (rhs12P k (i + 1)).toReal /
          (48 * 4 ^ (i + 1) * (720 / (Nat.factorial (6 - (i + 1)) : ℝ)))) ≤
      (U_NUM k j : ℝ) / 100000000 := by
  have hcert : checkBoundJ j = true := by
    fin_cases j
    · exact cert_bound0
    · exact cert_bound1
    · exact cert_bound2
  have hm_sum : m 0 + m 1 + m 2 + m 3 + m 4 + m 5 ≤ 6 := by
    simpa [Fin.sum_univ_six, add_assoc] using hm
  unfold checkBoundJ at hcert
  rw [List.all_eq_true] at hcert
  have h0 := hcert (m 0) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h0
  have h1 := h0 (m 1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (m 2) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 (m 3) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h3
  have h4 := h3 (m 4) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h4
  have h5 := h4 (m 5) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
  set vs := sumSub (trieU j) (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
  have hint : 100000000 *
      (W1 * vs.v1.dot (rhs12P k 1) + W2 * vs.v2.dot (rhs12P k 2) + W3 * vs.v3.dot (rhs12P k 3) +
       W4 * vs.v4.dot (rhs12P k 4) + W5 * vs.v5.dot (rhs12P k 5) + W6 * vs.v6.dot (rhs12P k 6)) ≤
      U_NUM k j * D_COMMON := by
    fin_cases k
    · exact h5.1.1
    · exact h5.1.2
    · exact h5.2
  have hreal : (100000000 : ℝ) *
      ((W1 : ℝ) * dot4 vs.v1.toReal (rhs12P k 1).toReal +
       (W2 : ℝ) * dot4 vs.v2.toReal (rhs12P k 2).toReal +
       (W3 : ℝ) * dot4 vs.v3.toReal (rhs12P k 3).toReal +
       (W4 : ℝ) * dot4 vs.v4.toReal (rhs12P k 4).toReal +
       (W5 : ℝ) * dot4 vs.v5.toReal (rhs12P k 5).toReal +
       (W6 : ℝ) * dot4 vs.v6.toReal (rhs12P k 6).toReal) ≤
      (U_NUM k j : ℝ) * (D_COMMON : ℝ) := by
    have hcast : ((100000000 *
      (W1 * vs.v1.dot (rhs12P k 1) + W2 * vs.v2.dot (rhs12P k 2) + W3 * vs.v3.dot (rhs12P k 3) +
       W4 * vs.v4.dot (rhs12P k 4) + W5 * vs.v5.dot (rhs12P k 5) + W6 * vs.v6.dot (rhs12P k 6)) : ℤ) : ℝ) ≤
      ((U_NUM k j * D_COMMON : ℤ) : ℝ) := by exact_mod_cast hint
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Vec4P.dot_toReal] using hcast
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6⟩ := sumSub_proj_toReal (trieU j) m hm
  rw [hv1, hv2, hv3, hv4, hv5, hv6] at hreal
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := cBinom_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  have hD_pos : (0 : ℝ) < (D_COMMON : ℝ) := by unfold D_COMMON; norm_num
  have hdiv :
      (W1 : ℝ) / (D_COMMON : ℝ) = (1 / 2 : ℝ) * sMax ^ 1 / (48 * 4 ^ 1 * (720 / (Nat.factorial 5 : ℝ))) ∧
      (W2 : ℝ) / (D_COMMON : ℝ) = (-(1 / 8) : ℝ) * sMax ^ 2 / (48 * 4 ^ 2 * (720 / (Nat.factorial 4 : ℝ))) ∧
      (W3 : ℝ) / (D_COMMON : ℝ) = (1 / 16 : ℝ) * sMax ^ 3 / (48 * 4 ^ 3 * (720 / (Nat.factorial 3 : ℝ))) ∧
      (W4 : ℝ) / (D_COMMON : ℝ) = (-(5 / 128) : ℝ) * sMax ^ 4 / (48 * 4 ^ 4 * (720 / (Nat.factorial 2 : ℝ))) ∧
      (W5 : ℝ) / (D_COMMON : ℝ) = (7 / 256 : ℝ) * sMax ^ 5 / (48 * 4 ^ 5 * (720 / (Nat.factorial 1 : ℝ))) ∧
      (W6 : ℝ) / (D_COMMON : ℝ) = (-(21 / 1024) : ℝ) * sMax ^ 6 / (48 * 4 ^ 6 * (720 / (Nat.factorial 0 : ℝ))) := by
    unfold W1 W2 W3 W4 W5 W6 D_COMMON sMax Nat.factorial
    norm_num
  have hbound :
      (W1 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 1 m) (rhs12P k 1).toReal +
      (W2 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 2 m) (rhs12P k 2).toReal +
      (W3 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 3 m) (rhs12P k 3).toReal +
      (W4 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 4 m) (rhs12P k 4).toReal +
      (W5 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 5 m) (rhs12P k 5).toReal +
      (W6 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 6 m) (rhs12P k 6).toReal ≤
      (U_NUM k j : ℝ) / 100000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
    have hmul : (W1 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 1 m) (rhs12P k 1).toReal +
        (W2 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 2 m) (rhs12P k 2).toReal +
        (W3 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 3 m) (rhs12P k 3).toReal +
        (W4 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 4 m) (rhs12P k 4).toReal +
        (W5 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 5 m) (rhs12P k 5).toReal +
        (W6 : ℝ) / (D_COMMON : ℝ) * dot4 (multisetSum (trieU j) 6 m) (rhs12P k 6).toReal =
        ((W1 : ℝ) * dot4 (multisetSum (trieU j) 1 m) (rhs12P k 1).toReal +
         (W2 : ℝ) * dot4 (multisetSum (trieU j) 2 m) (rhs12P k 2).toReal +
         (W3 : ℝ) * dot4 (multisetSum (trieU j) 3 m) (rhs12P k 3).toReal +
         (W4 : ℝ) * dot4 (multisetSum (trieU j) 4 m) (rhs12P k 4).toReal +
         (W5 : ℝ) * dot4 (multisetSum (trieU j) 5 m) (rhs12P k 5).toReal +
         (W6 : ℝ) * dot4 (multisetSum (trieU j) 6 m) (rhs12P k 6).toReal) / (D_COMMON : ℝ) := by ring
    rw [hmul, div_mul_eq_mul_div, div_le_iff₀ hD_pos]
    linarith
  rw [hdiv.1, hdiv.2.1, hdiv.2.2.1, hdiv.2.2.2.1, hdiv.2.2.2.2.1, hdiv.2.2.2.2.2] at hbound
  convert hbound using 1
  ring

/-- **Xiang Lemma 3.1 (Sixth-Order Truncation Bound):**
For any 4 anchors `b` with `distSq4 (b i) (b j) ≤ 1` and `deficitSum4 b ≤ sMax = 218/1141`,
`∑_{i=1}^6 c_i X_j^T (P Δ)^i (w_k + (2i - 1)e) ≤ U_NUM k j / 10^8`. -/
lemma trunc6_le_U (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1)
    (hs0_le : deficitSum4 b ≤ sMax) (k j : Fin 3) :
    ∑ i ∈ Finset.range 6,
      cBinom (i + 1) * dot4 (XVec j) (((PMat * ΔMat b) ^ (i + 1)).mulVec
        (wVec k + (2 * ((i + 1 : ℕ) : ℝ) - 1) • eVec)) ≤
      (U_NUM k j : ℝ) / 100000000 := by
  have hs_pos : (0 : ℝ) < sMax := by unfold sMax; norm_num
  let p : Fin 7 → ℝ := fun t =>
    if h : t.val < 6 then δEdge b ⟨t.val, h⟩ / sMax
    else 1 - deficitSum4 b / sMax
  have hp_nn : ∀ t : Fin 7, 0 ≤ p t := by
    intro t; dsimp only [p]
    split_ifs with h
    · exact div_nonneg (δEdge_nonneg b hdiam ⟨t.val, h⟩) (le_of_lt hs_pos)
    · have : deficitSum4 b / sMax ≤ 1 := (div_le_one hs_pos).mpr hs0_le
      linarith
  have hp_sum : ∑ t : Fin 7, p t = 1 := by
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ f : Fin 6, p f.castSucc = deficitSum4 b / sMax := by
      simp only [p, Fin.coe_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
      rw [← Finset.sum_div, sum_δEdge]
    have hlast : p (Fin.last 6) = 1 - deficitSum4 b / sMax := by
      simp [p, Fin.last]
    rw [hfirst, hlast]; ring
  have hPΔ : PMat * ΔMat b = (sMax / 4) • ∑ t : Fin 7, p t • PE4Mat7 t := by
    rw [ΔMat_eq_sum_edgeMat, Matrix.mul_sum]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast : p (Fin.last 6) • PE4Mat7 (Fin.last 6) = 0 := by simp [PE4Mat7, E7, Fin.last]
    rw [hlast, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hpf : p f.castSucc = δEdge b f / sMax := by simp [p, f.isLt]
    have hPE : PE4Mat7 f.castSucc = (4 : ℝ) • (PMat * edgeMat f) := by simp [PE4Mat7, E7, f.isLt]
    rw [hpf, hPE, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; field_simp
  have hpow_expand : ∀ (i : ℕ) (hi : i + 1 ≤ 6),
      (PMat * ΔMat b) ^ (i + 1) =
        ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) •
          ((sMax / 4) ^ (i + 1) • drawProd w 1 (i + 1) hi) := by
    intro i hi
    have hsum_pow : ∀ (m : ℕ),
        (∑ t : Fin 7, p t • PE4Mat7 t) ^ m =
          ∑ v : Fin m → Fin 7, (∏ r : Fin m, p (v r)) •
            (List.ofFn fun r : Fin m => PE4Mat7 (v r)).prod := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ih, Finset.sum_mul]
        have hre : ∀ t : Fin 7,
            (p t • PE4Mat7 t) * ∑ v : Fin r → Fin 7, (∏ q : Fin r, p (v q)) •
              (List.ofFn fun q : Fin r => PE4Mat7 (v q)).prod =
            ∑ v : Fin r → Fin 7, (p t * ∏ q : Fin r, p (v q)) •
              (PE4Mat7 t * (List.ofFn fun q : Fin r => PE4Mat7 (v q)).prod) := by
          intro t
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp_rw [hre]
        rw [← Fintype.sum_prod_type']
        let eCons : (Fin 7 × (Fin r → Fin 7)) ≃ (Fin (r + 1) → Fin 7) :=
          (Fin.consEquiv (fun _ : Fin (r + 1) => Fin 7))
        rw [← Equiv.sum_comp eCons.symm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hv0 : (eCons.symm v).1 = v 0 := rfl
        have hv1 : (eCons.symm v).2 = fun q : Fin r => v q.succ := rfl
        rw [hv0, hv1, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
    rw [hPΔ, smul_pow, hsum_pow (i + 1), Finset.smul_sum]
    have hsplit : ∀ (v : Fin (i + 1) → Fin 7),
        ∑ u : Fin (6 - (i + 1)) → Fin 7, ∏ r : Fin (6 - (i + 1)), p (u r) = 1 := by
      intro _
      rw [← Fintype.prod_sum]
      simp [hp_sum]
    let eFin : Fin 6 ≃ Fin (i + 1) ⊕ Fin (6 - (i + 1)) :=
      (finCongr (by omega : 6 = (i + 1) + (6 - (i + 1)))).trans finSumFinEquiv.symm
    let eFun : (Fin 6 → Fin 7) ≃ (Fin (i + 1) → Fin 7) × (Fin (6 - (i + 1)) → Fin 7) :=
      (Equiv.arrowCongr eFin (Equiv.refl (Fin 7))).trans (Equiv.sumArrowEquivProdArrow _ _ _)
    rw [← Equiv.sum_comp eFun.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm : ∀ u : Fin (6 - (i + 1)) → Fin 7,
        (∏ r : Fin 6, p (eFun.symm (v, u) r)) • ((sMax / 4) ^ (i + 1) • drawProd (eFun.symm (v, u)) 1 (i + 1) hi) =
        (∏ r : Fin (6 - (i + 1)), p (u r)) • ((sMax / 4) ^ (i + 1) • ((∏ r : Fin (i + 1), p (v r)) •
          (List.ofFn fun r : Fin (i + 1) => PE4Mat7 (v r)).prod)) := by
      intro u
      have hprod_p : ∏ r : Fin 6, p (eFun.symm (v, u) r) =
          (∏ r : Fin (i + 1), p (v r)) * (∏ r : Fin (6 - (i + 1)), p (u r)) := by
        rw [← Equiv.prod_comp eFin.symm, Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          simp [eFun, eFin]
        · refine Finset.prod_congr rfl fun r _ => ?_
          simp [eFun, eFin]
      have hdraw : drawProd (eFun.symm (v, u)) 1 (i + 1) hi =
          (List.ofFn fun r : Fin (i + 1) => PE4Mat7 (v r)).prod := by
        unfold drawProd
        refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
        have hr : eFin ⟨r.val, lt_of_lt_of_le r.isLt hi⟩ = Sum.inl r := by
          simp only [eFin, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          ext; simp [finSumFinEquiv_apply_left]
        refine congrArg PE4Mat7 ?_
        simp [eFun, hr]
      rw [hprod_p, hdraw, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    simp_rw [hterm, ← Finset.sum_smul, hsplit v, one_smul]
  let g : (Fin 6 → Fin 7) → ℝ := fun w =>
    ∑ i : Fin 6,
      cBinom (i.val + 1) * (sMax / 4) ^ (i.val + 1) *
        dot4 (XVec j) ((drawProd w 1 (i.val + 1) (by omega)).mulVec
          (wVec k + (2 * ((i.val + 1 : ℕ) : ℝ) - 1) • eVec))
  have hlhs_eq :
      ∑ i ∈ Finset.range 6,
        cBinom (i + 1) * dot4 (XVec j) (((PMat * ΔMat b) ^ (i + 1)).mulVec
          (wVec k + (2 * ((i + 1 : ℕ) : ℝ) - 1) • eVec)) =
      ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g w := by
    rw [← Fin.sum_univ_eq_sum_range]
    have hstep : ∀ i : Fin 6,
        cBinom (i.val + 1) * dot4 (XVec j) (((PMat * ΔMat b) ^ (i.val + 1)).mulVec
          (wVec k + (2 * ((i.val + 1 : ℕ) : ℝ) - 1) • eVec)) =
        ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) *
          (cBinom (i.val + 1) * (sMax / 4) ^ (i.val + 1) *
            dot4 (XVec j) ((drawProd w 1 (i.val + 1) (by omega)).mulVec
              (wVec k + (2 * ((i.val + 1 : ℕ) : ℝ) - 1) • eVec))) := by
      intro i
      have hi6 : i.val + 1 ≤ 6 := by omega
      rw [hpow_expand i.val hi6, Matrix.sum_mulVec]
      have hdot_sum : ∀ (u : Fin 4 → ℝ) (f : (Fin 6 → Fin 7) → Fin 4 → ℝ),
          dot4 u (∑ w : Fin 6 → Fin 7, f w) = ∑ w : Fin 6 → Fin 7, dot4 u (f w) := by
        intro u f; unfold dot4; simp [Finset.sum_apply, Fin.sum_univ_four, Finset.mul_sum, Finset.sum_add_distrib]
      rw [hdot_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, dot4_smul_right, dot4_smul_right]; ring
    rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
  rw [hlhs_eq]
  have havg :
      ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g w =
      ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * ((∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ)) / 720) := by
    have hperm : ∀ σ : Equiv.Perm (Fin 6),
        ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g w =
        ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g (w ∘ σ) := by
      intro σ
      let eW : (Fin 6 → Fin 7) ≃ (Fin 6 → Fin 7) := Equiv.arrowCongr σ (Equiv.refl (Fin 7))
      rw [← Equiv.sum_comp eW.symm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have heW : eW.symm w = w ∘ σ := rfl
      rw [heW]
      congr 1
      exact Equiv.prod_comp σ (fun r => p (w r))
    have hsum_σ : ∑ _σ : Equiv.Perm (Fin 6), ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g w =
        ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * ∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ) := by
      calc ∑ σ : Equiv.Perm (Fin 6), ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g w
          = ∑ σ : Equiv.Perm (Fin 6), ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g (w ∘ σ) :=
            Finset.sum_congr rfl fun σ _ => hperm σ
        _ = ∑ w : Fin 6 → Fin 7, ∑ σ : Equiv.Perm (Fin 6), (∏ r : Fin 6, p (w r)) * g (w ∘ σ) :=
            Finset.sum_comm
        _ = ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * ∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ) :=
            Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    have hcard : (Fintype.card (Equiv.Perm (Fin 6)) : ℝ) = 720 := by
      rw [Fintype.card_perm, Fintype.card_fin]; norm_num
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum_σ
    calc ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g w
        = (720 * ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * g w) / 720 := by ring
      _ = (∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * ∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ)) / 720 := by
          rw [hsum_σ]
      _ = ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * ((∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ)) / 720) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun w _ => by ring
  rw [havg]
  have hpoint : ∀ w : Fin 6 → Fin 7,
      (∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ)) / 720 ≤ (U_NUM k j : ℝ) / 100000000 := by
    intro w
    have havg_eq : (∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ)) / 720 =
        ∑ i ∈ Finset.range 6,
          cBinom (i + 1) * sMax ^ (i + 1) *
            (dot4 (multisetSum (trieU j) (i + 1) (countVec w)) (rhs12P k (i + 1)).toReal /
              (48 * 4 ^ (i + 1) * (720 / (Nat.factorial (6 - (i + 1)) : ℝ)))) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [g]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi6 : i.val + 1 ≤ 6 := by omega
      have hsum_σ : ∑ σ : Equiv.Perm (Fin 6),
          cBinom (i.val + 1) * (sMax / 4) ^ (i.val + 1) *
            dot4 (XVec j) ((drawProd (w ∘ σ) 1 (i.val + 1) hi6).mulVec
              (wVec k + (2 * ((i.val + 1 : ℕ) : ℝ) - 1) • eVec)) =
          cBinom (i.val + 1) * (sMax / 4) ^ (i.val + 1) *
            dot4 (∑ σ : Equiv.Perm (Fin 6), (drawProd w σ (i.val + 1) hi6)ᵀ.mulVec (X4P j).toReal)
              ((rhs12P k (i.val + 1)).toReal) / 48 := by
        rw [← Finset.mul_sum]
        have hdot_term : ∀ σ : Equiv.Perm (Fin 6),
            dot4 (XVec j) ((drawProd (w ∘ σ) 1 (i.val + 1) hi6).mulVec
              (wVec k + (2 * ((i.val + 1 : ℕ) : ℝ) - 1) • eVec)) =
            dot4 ((drawProd w σ (i.val + 1) hi6)ᵀ.mulVec (X4P j).toReal)
              ((rhs12P k (i.val + 1)).toReal) / 48 := by
          intro σ
          have hdraw_eq : drawProd (w ∘ σ) 1 (i.val + 1) hi6 = drawProd w σ (i.val + 1) hi6 := rfl
          rw [hdraw_eq, dot4_mulVec_transpose]
          have hrhs : wVec k + (2 * ((i.val + 1 : ℕ) : ℝ) - 1) • eVec = (1 / 12 : ℝ) • (rhs12P k (i.val + 1)).toReal := by
            rw [rhs12P_toReal, smul_smul]; norm_num
          rw [hrhs, XVec, Matrix.mulVec_smul, dot4_smul_left, dot4_smul_right]; ring
        simp_rw [hdot_term, ← Finset.sum_div]
        have hdot_sum_l : ∀ (f : Equiv.Perm (Fin 6) → Fin 4 → ℝ) (v : Fin 4 → ℝ),
            ∑ σ : Equiv.Perm (Fin 6), dot4 (f σ) v = dot4 (∑ σ : Equiv.Perm (Fin 6), f σ) v := by
          intro f v; unfold dot4
          simp [Finset.sum_apply, Fin.sum_univ_four, Finset.sum_mul, Finset.sum_add_distrib]
        rw [hdot_sum_l]; ring
      rw [hsum_σ, permSum_eq_multisetSum j (i.val + 1) hi6 le_rfl w, dot4_smul_left]
      have hfac_ne : (Nat.factorial (6 - (i.val + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_pow]
      field_simp
    rw [havg_eq]
    exact checkBoundJ_sound k j (countVec w) (sum_countVec_le w)
  have hprob_sum : ∑ w : Fin 6 → Fin 7, ∏ r : Fin 6, p (w r) = 1 := by
    rw [← Fintype.prod_sum]; simp [hp_sum]
  calc ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * ((∑ σ : Equiv.Perm (Fin 6), g (w ∘ σ)) / 720)
      ≤ ∑ w : Fin 6 → Fin 7, (∏ r : Fin 6, p (w r)) * ((U_NUM k j : ℝ) / 100000000) := by
        refine Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hpoint w) (Finset.prod_nonneg fun r _ => hp_nn (w r))
    _ = (∑ w : Fin 6 → Fin 7, ∏ r : Fin 6, p (w r)) * ((U_NUM k j : ℝ) / 100000000) :=
        (Finset.sum_mul _ _ _).symm
    _ = (U_NUM k j : ℝ) / 100000000 := by rw [hprob_sum, one_mul]

/-- **Main Sixth-Order Enclosure Bound (`C3641`):**
For any 4 anchors `b` with `distSq4 (b i) (b j) ≤ 1` and `deficitSum4 b ≤ sMax = 218/1141`,
`FourAnchorsCert.C3641 k j ≤ -2 * dot4 (XVec j) (∑ i, wVec k i • BCol b i)` for all `k, j : Fin 3`. -/
theorem C3641_le_neg_two_dot4 (b : Fin 4 → Fin 4 → ℝ)
    (hdiam : ∀ i j, distSq4 (b i) (b j) ≤ 1)
    (hs0_le : deficitSum4 b ≤ sMax) (k j : Fin 3) :
    FourAnchorsCert.C3641 k j ≤ -2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i) := by
  have hs1 : sMax < 1 := by unfold sMax; norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpolar : Real.sqrt 2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i) =
      dot4 (XVec j) ((AMat b).mulVec (PMat.mulVec (wVec k))) +
      dot4 (XVec j) ((AinvMat b).mulVec (vVec b)) := by
    rw [← dot4_smul_right, sqrt2_smul_BCol_comb b (wVec k) (wVec_sum_one k)]
    unfold dot4; simp [Pi.add_apply]; ring
  have htrunc_eq :
      (∑ i ∈ Finset.range 7, cBinom i * dot4 (XVec j) ((MMat b ^ i).mulVec (PMat.mulVec (wVec k)))) +
      (∑ i ∈ Finset.range 6, dBinom i * dot4 (XVec j) ((MMat b ^ i).mulVec (vVec b))) =
      baseVal k j +
      ∑ i ∈ Finset.range 6,
        cBinom (i + 1) * dot4 (XVec j) (((PMat * ΔMat b) ^ (i + 1)).mulVec
          (wVec k + (2 * ((i + 1 : ℕ) : ℝ) - 1) • eVec)) := by
    rw [Finset.sum_range_succ' (n := 6), cBinom_zero, pow_zero, Matrix.one_mulVec, one_mul,
        dot4_XVec_PMat_wVec, add_comm _ (baseVal k j), add_assoc]
    refine congrArg (baseVal k j + ·) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MMat_pow_mulVec_PMat, MMat_pow_mulVec_vVec, dBinom_eq_two_mul_cBinom]
    have hPw : PMat.mulVec (wVec k) = wVec k - eVec := by
      ext t; fin_cases k <;> fin_cases t <;>
        simp [Matrix.mulVec, dotProduct, PMat, wVec, eVec, Fin.sum_univ_four] <;> norm_num
    rw [hPw]
    have hlin : ((PMat * ΔMat b) ^ (i + 1)).mulVec (wVec k + (2 * ((i + 1 : ℕ) : ℝ) - 1) • eVec) =
        ((PMat * ΔMat b) ^ (i + 1)).mulVec (wVec k - eVec) +
        (2 * ((i : ℝ) + 1)) • ((PMat * ΔMat b) ^ (i + 1)).mulVec eVec := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add]
      congr 1; ext t; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; push_cast; ring
    rw [hlin]
    have hdot_add : ∀ u a c : Fin 4 → ℝ, dot4 u (a + c) = dot4 u a + dot4 u c := by
      intro u a c; unfold dot4; simp [Pi.add_apply]; ring
    rw [hdot_add, dot4_smul_right]; ring
  have htail1 := dot4_AMat_tail6_bound b hdiam hs0_le hs1 (XVec j) (PMat.mulVec (wVec k))
  have htail2 := dot4_AinvMat_vVec_tail6_bound b hdiam hs0_le hs1 (XVec j)
  have hX_le : Real.sqrt (normSq4 (XVec j)) ≤ 1 := by
    calc Real.sqrt (normSq4 (XVec j)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (normSq4_XVec_le_one j)
      _ = 1 := Real.sqrt_one
  have hPw_le : Real.sqrt (normSq4 (PMat.mulVec (wVec k))) ≤ 1 := by
    calc Real.sqrt (normSq4 (PMat.mulVec (wVec k))) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (normSq4_PMat_wVec_le_one k)
      _ = 1 := Real.sqrt_one
  have hsqrt_1ms : (179882131 / 200000000 : ℝ) ≤ Real.sqrt (1 - sMax) := by
    rw [Real.le_sqrt (by norm_num) (by unfold sMax; norm_num)]
    unfold sMax; norm_num
  have hsqrt_1ms_pos : (0 : ℝ) < Real.sqrt (1 - sMax) := lt_of_lt_of_le (by norm_num) hsqrt_1ms
  have hinv_1ms : (Real.sqrt (1 - sMax))⁻¹ ≤ (200000000 / 179882131 : ℝ) := by
    rw [inv_le_comm₀ hsqrt_1ms_pos (by norm_num)]
    simpa using hsqrt_1ms
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := cBinom_values
  have ht1_nn : 0 ≤ 1 - Real.sqrt (1 - sMax) - ∑ i ∈ Finset.range 6, |cBinom (i + 1)| * sMax ^ (i + 1) := by
    rw [← tsum_cBinom_tail6 sMax (by unfold sMax; norm_num) hs1]
    exact tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (pow_nonneg (by unfold sMax; norm_num) _)
  have ht2_nn : 0 ≤ (Real.sqrt (1 - sMax))⁻¹ - ∑ i ∈ Finset.range 6, |dBinom i| * sMax ^ i := by
    rw [← tsum_dBinom_tail6 sMax (by unfold sMax; norm_num) hs1]
    exact tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (pow_nonneg (by unfold sMax; norm_num) _)
  have ht1_le : 1 - Real.sqrt (1 - sMax) - ∑ i ∈ Finset.range 6, |cBinom (i + 1)| * sMax ^ (i + 1) ≤
      9 / 50000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    unfold sMax at hsqrt_1ms ⊢
    norm_num at hsqrt_1ms ⊢
    linarith
  have ht2_le : (Real.sqrt (1 - sMax))⁻¹ - ∑ i ∈ Finset.range 6, |dBinom i| * sMax ^ i ≤
      67 / 5000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, dBinom_eq_two_mul_cBinom]
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    unfold sMax at hinv_1ms ⊢
    norm_num at hinv_1ms ⊢
    linarith
  have hE_bound :
      Real.sqrt (normSq4 (XVec j)) * Real.sqrt (normSq4 (PMat.mulVec (wVec k))) *
        (1 - Real.sqrt (1 - sMax) - ∑ i ∈ Finset.range 6, |cBinom (i + 1)| * sMax ^ (i + 1)) +
      Real.sqrt (normSq4 (XVec j)) * (sMax / 4) *
        ((Real.sqrt (1 - sMax))⁻¹ - ∑ i ∈ Finset.range 6, |dBinom i| * sMax ^ i) ≤
      85 / 100000000 := by
    have h1 : Real.sqrt (normSq4 (XVec j)) * Real.sqrt (normSq4 (PMat.mulVec (wVec k))) *
        (1 - Real.sqrt (1 - sMax) - ∑ i ∈ Finset.range 6, |cBinom (i + 1)| * sMax ^ (i + 1)) ≤
        1 * 1 * (9 / 50000000) := by
      gcongr
    have hsMax_nn : 0 ≤ sMax / 4 := by unfold sMax; norm_num
    have h2 : Real.sqrt (normSq4 (XVec j)) * (sMax / 4) *
        ((Real.sqrt (1 - sMax))⁻¹ - ∑ i ∈ Finset.range 6, |dBinom i| * sMax ^ i) ≤
        1 * (sMax / 4) * (67 / 5000000) := by
      gcongr
    have hnum : 1 * 1 * (9 / 50000000 : ℝ) + 1 * (sMax / 4) * (67 / 5000000) ≤ 85 / 100000000 := by
      unfold sMax; norm_num
    linarith only [h1, h2, hnum]
  have hupper : Real.sqrt 2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i) ≤
      baseVal k j + (U_NUM k j : ℝ) / 100000000 + 85 / 100000000 := by
    have h1 := (abs_le.mp htail1).2
    have h2 := (abs_le.mp htail2).2
    have htrunc := trunc6_le_U b hdiam hs0_le k j
    linarith only [hpolar, htrunc_eq, h1, h2, hE_bound, htrunc]
  have hsq2_lo : (35355339 / 25000000 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hneg : baseVal k j + (U_NUM k j : ℝ) / 100000000 + 85 / 100000000 ≤ 0 := by
    fin_cases k <;> fin_cases j <;> (simp [baseVal, U_NUM]; norm_num)
  have hC_le : FourAnchorsCert.C3641 k j ≤
      -(35355339 / 25000000 : ℝ) * (baseVal k j + (U_NUM k j : ℝ) / 100000000 + 85 / 100000000) := by
    fin_cases k <;> fin_cases j <;>
      (simp [FourAnchorsCert.C3641, FourAnchorsCert.C3641Z, baseVal, U_NUM]; norm_num)
  have hstep1 : -(35355339 / 25000000 : ℝ) * (baseVal k j + (U_NUM k j : ℝ) / 100000000 + 85 / 100000000) ≤
      -Real.sqrt 2 * (baseVal k j + (U_NUM k j : ℝ) / 100000000 + 85 / 100000000) := by
    nlinarith only [hsq2_lo, hneg]
  have hstep2 : -Real.sqrt 2 * (baseVal k j + (U_NUM k j : ℝ) / 100000000 + 85 / 100000000) ≤
      -Real.sqrt 2 * (Real.sqrt 2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i)) := by
    nlinarith only [hsq2_pos, hupper]
  have hsq2_mul : -Real.sqrt 2 * (Real.sqrt 2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i)) =
      -2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc -Real.sqrt 2 * (Real.sqrt 2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i))
        = -(Real.sqrt 2 * Real.sqrt 2) * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i) := by ring
      _ = -2 * dot4 (XVec j) (∑ i : Fin 4, wVec k i • BCol b i) := by rw [h2]
  linarith only [hC_le, hstep1, hstep2, hsq2_mul]

/-! ==========================================================================
    PART 5: Permutation Equivariance & End-to-End Four-Anchors Theorem (`S ≥ 3641/10000`)
    ========================================================================== -/

lemma deficitSum4_comp_perm (b : Fin 4 → Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    deficitSum4 (b ∘ π) = deficitSum4 b := by
  have htwice : ∀ a : Fin 4 → Fin 4 → ℝ, 2 * deficitSum4 a = ∑ i : Fin 4, ∑ j : Fin 4, ΔMat a i j := by
    intro a
    unfold deficitSum4
    simp only [Fin.sum_univ_four, ΔMat, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    have hc10 := distSq4_comm (a 1) (a 0)
    have hc20 := distSq4_comm (a 2) (a 0)
    have hc30 := distSq4_comm (a 3) (a 0)
    have hc21 := distSq4_comm (a 2) (a 1)
    have hc31 := distSq4_comm (a 3) (a 1)
    have hc32 := distSq4_comm (a 3) (a 2)
    linarith
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4, ΔMat (b ∘ π) i j = ∑ i : Fin 4, ∑ j : Fin 4, ΔMat b i j := by
    calc ∑ i : Fin 4, ∑ j : Fin 4, ΔMat (b ∘ π) i j
        = ∑ i : Fin 4, ∑ j : Fin 4, ΔMat b (π i) (π j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [ΔMat, Function.comp_apply]
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ΔMat b (π i) j :=
          Finset.sum_congr rfl fun i _ => Equiv.sum_comp π (fun j => ΔMat b (π i) j)
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ΔMat b i j :=
          Equiv.sum_comp π (fun i => ∑ j : Fin 4, ΔMat b i j)
  linarith [htwice (b ∘ π), htwice b, hsum]

lemma BCol_comp_perm (b : Fin 4 → Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) (i r : Fin 4) :
    BCol (b ∘ π) i r = BCol b (π i) (π r) := by
  have hP_perm : ∀ u v : Fin 4, PMat (π u) (π v) = PMat u v := by
    intro u v; simp [PMat]
  have hΔ_perm : ∀ u v : Fin 4, ΔMat (b ∘ π) u v = ΔMat b (π u) (π v) := by
    intro u v; simp [ΔMat]
  have hM_perm : ∀ u v : Fin 4, MMat (b ∘ π) u v = MMat b (π u) (π v) := by
    intro u v
    simp only [MMat, Matrix.mul_apply]
    calc ∑ k : Fin 4, (∑ l : Fin 4, PMat u l * ΔMat (b ∘ π) l k) * PMat k v
        = ∑ k : Fin 4, (∑ l : Fin 4, PMat (π u) (π l) * ΔMat b (π l) (π k)) * PMat (π k) (π v) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hP_perm k v]; congr 1
          refine Finset.sum_congr rfl fun l _ => by rw [hP_perm u l, hΔ_perm l k]
      _ = ∑ k : Fin 4, (∑ l : Fin 4, PMat (π u) l * ΔMat b l (π k)) * PMat (π k) (π v) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; exact Equiv.sum_comp π (fun l => PMat (π u) l * ΔMat b l (π k))
      _ = ∑ k : Fin 4, (∑ l : Fin 4, PMat (π u) l * ΔMat b l k) * PMat k (π v) :=
          Equiv.sum_comp π (fun k => (∑ l : Fin 4, PMat (π u) l * ΔMat b l k) * PMat k (π v))
  have hMpow : ∀ (m : ℕ) (u v : Fin 4), (MMat (b ∘ π) ^ m) u v = (MMat b ^ m) (π u) (π v) := by
    intro m
    induction m with
    | zero => intro u v; simp [Matrix.one_apply]
    | succ n ih =>
      intro u v
      rw [pow_succ, pow_succ]
      simp only [Matrix.mul_apply]
      calc ∑ k : Fin 4, (MMat (b ∘ π) ^ n) u k * MMat (b ∘ π) k v
          = ∑ k : Fin 4, (MMat b ^ n) (π u) (π k) * MMat b (π k) (π v) :=
            Finset.sum_congr rfl fun k _ => by rw [ih u k, hM_perm k v]
        _ = ∑ k : Fin 4, (MMat b ^ n) (π u) k * MMat b k (π v) :=
            Equiv.sum_comp π (fun k => (MMat b ^ n) (π u) k * MMat b k (π v))
  have hA_perm : ∀ u v : Fin 4, AMat (b ∘ π) u v = AMat b (π u) (π v) := by
    intro u v; simp only [AMat, hMpow]
  have hAinv_perm : ∀ u v : Fin 4, AinvMat (b ∘ π) u v = AinvMat b (π u) (π v) := by
    intro u v; simp only [AinvMat, hMpow]
  have hv_perm : ∀ u : Fin 4, vVec (b ∘ π) u = vVec b (π u) := by
    intro u
    simp only [vVec, Matrix.mulVec, dotProduct, eVec]
    calc ∑ k : Fin 4, PMat u k * ∑ l : Fin 4, ΔMat (b ∘ π) k l * (1 / 4)
        = ∑ k : Fin 4, PMat (π u) (π k) * ∑ l : Fin 4, ΔMat b (π k) (π l) * (1 / 4) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hP_perm u k]; congr 1
          exact Finset.sum_congr rfl fun l _ => by rw [hΔ_perm k l]
      _ = ∑ k : Fin 4, PMat (π u) (π k) * ∑ l : Fin 4, ΔMat b (π k) l * (1 / 4) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; exact Equiv.sum_comp π (fun l => ΔMat b (π k) l * (1 / 4))
      _ = ∑ k : Fin 4, PMat (π u) k * ∑ l : Fin 4, ΔMat b k l * (1 / 4) :=
          Equiv.sum_comp π (fun k => PMat (π u) k * ∑ l : Fin 4, ΔMat b k l * (1 / 4))
  have hP_single : ∀ (u k : Fin 4), ∑ l : Fin 4, PMat k l * (Pi.single u (1 : ℝ) : Fin 4 → ℝ) l = PMat k u := by
    intro u k
    rw [Finset.sum_eq_single u]
    · simp
    · intro l _ hlu; simp [Pi.single_eq_of_ne hlu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  unfold BCol
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine congrArg ((1 / Real.sqrt 2) * ·) (congrArg₂ (· + ·) ?_ ?_)
  · simp_rw [hP_single]
    calc ∑ k : Fin 4, AMat (b ∘ π) r k * PMat k i
        = ∑ k : Fin 4, AMat b (π r) (π k) * PMat (π k) (π i) :=
          Finset.sum_congr rfl fun k _ => by rw [hA_perm r k, hP_perm k i]
      _ = ∑ k : Fin 4, AMat b (π r) k * PMat k (π i) :=
          Equiv.sum_comp π (fun k => AMat b (π r) k * PMat k (π i))
  · calc ∑ k : Fin 4, AinvMat (b ∘ π) r k * vVec (b ∘ π) k
        = ∑ k : Fin 4, AinvMat b (π r) (π k) * vVec b (π k) :=
          Finset.sum_congr rfl fun k _ => by rw [hAinv_perm r k, hv_perm k]
      _ = ∑ k : Fin 4, AinvMat b (π r) k * vVec b k :=
          Equiv.sum_comp π (fun k => AinvMat b (π r) k * vVec b k)

/-- `HasBorsuk5Cover` pulls back along any map preserving `distSq4`. -/
lemma hasBorsuk5Cover_of_distSq4_preserving (K : Set (Fin 4 → ℝ)) (f : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hf : ∀ p q, distSq4 (f p) (f q) = distSq4 p q)
    (hcov : HasBorsuk5Cover (f '' K)) :
    HasBorsuk5Cover K := by
  rcases hcov with ⟨D, parts, hD, hcover, hdiam⟩
  refine ⟨D, fun i => f ⁻¹' parts i ∩ K, hD, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := hcover (f p) ⟨p, hp, rfl⟩
    exact ⟨i, hi, hp⟩
  · intro i p hp q hq
    rw [← hf p q]
    exact hdiam i (f p) hp.1 (f q) hq.1

/-- **100% UNCONDITIONAL, END-TO-END FOUR-ANCHORS THEOREM (`S ≥ 3641 / 10000`):**
Every set `K ⊆ ℝ⁴` of squared diameter `≤ 1` admitting 4 anchors `a₀, a₁, a₂, a₃ ∈ ℝ⁴`
at squared distance `≤ 1` from every point of `K` and from each other, lying on a sphere
`∂B(c, √S)` with `c ∈ conv{a₀, a₁, a₂, a₃}` and `S ≥ 3641 / 10000`, admits a 5-piece
Borsuk cover of diameter strictly less than `1`! -/
theorem borsuk4_four_anchors_3641
    (K : Set (Fin 4 → ℝ))
    (hK_diam : ∀ p ∈ K, ∀ q ∈ K, distSq4 p q ≤ 1)
    (a : Fin 4 → Fin 4 → ℝ)
    (ha_K : ∀ p ∈ K, ∀ i : Fin 4, distSq4 p (a i) ≤ 1)
    (ha_diam : ∀ i j : Fin 4, distSq4 (a i) (a j) ≤ 1)
    (c : Fin 4 → ℝ) (S : ℝ) (α : Fin 4 → ℝ)
    (hα : ∀ i : Fin 4, 0 ≤ α i)
    (hsum : α 0 + α 1 + α 2 + α 3 = 1)
    (hzero : ∀ j : Fin 4,
      α 0 * (a 0 j - c j) + α 1 * (a 1 j - c j) +
      α 2 * (a 2 j - c j) + α 3 * (a 3 j - c j) = 0)
    (hnorm : ∀ i : Fin 4, distSq4 (a i) c = S)
    (hS : 3641 / 10000 ≤ S) :
    HasBorsuk5Cover K := by
  let b : Fin 4 → Fin 4 → ℝ := fun i => a i - c
  have hb_norm : ∀ i : Fin 4, normSq4 (b i) = S := fun i => by
    rw [normSq4_sub]; exact hnorm i
  have hb_diam : ∀ i j : Fin 4, distSq4 (b i) (b j) ≤ 1 := fun i j => by
    rw [distSq4_sub_sub]; exact ha_diam i j
  have hb_zero : ∀ j : Fin 4, α 0 * b 0 j + α 1 * b 1 j + α 2 * b 2 j + α 3 * b 3 j = 0 := hzero
  have hS36 : 36 / 100 ≤ S := by linarith
  obtain ⟨hd_nn, hs0_bound⟩ :=
    four_anchors_deficit_bounds_of_S_ge b α S hα hsum hb_zero hb_norm hb_diam hS36
  have hs0_le : deficitSum4 b ≤ sMax := by
    unfold sMax
    have hd_le : 3 / 8 - S ≤ 109 / 10000 := by linarith
    have hden_pos : 0 < 1 - 8 * (3 / 8 - S) := by linarith
    have hfrac : 16 * (3 / 8 - S) / (1 - 8 * (3 / 8 - S)) ≤ 218 / 1141 := by
      rw [div_le_iff₀ hden_pos]; linarith
    exact le_trans hs0_bound hfrac
  have hs0_lt : deficitSum4 b < 1 := lt_of_le_of_lt hs0_le (by unfold sMax; norm_num)
  obtain ⟨Φ, hΦ_dist, hΦ_norm, hΦ_b⟩ :=
    exists_polar_frame b α S hsum hb_zero hb_norm hb_diam hs0_lt
  let K₁ : Set (Fin 4 → ℝ) := (fun p => p - c) '' K
  let K₂ : Set (Fin 4 → ℝ) := Φ '' K₁
  have hK₂_diam : ∀ p ∈ K₂, ∀ q ∈ K₂, distSq4 p q ≤ 1 := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [hΦ_dist, distSq4_sub_sub]
    exact hK_diam p hp q hq
  have hK₂_anc : ∀ p ∈ K₂, ∀ i : Fin 4, distSq4 p (iso4 (BCol b i) 0) ≤ 1 := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ i
    rw [← hΦ_b i, hΦ_dist, distSq4_sub_sub]
    exact ha_K p hp i
  have hK₂_norm : ∀ p ∈ K₂, normSq4 p ≤ 1 - S := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hΦ_norm]
    have hid : α 0 * distSq4 (p - c) (b 0) + α 1 * distSq4 (p - c) (b 1) +
        α 2 * distSq4 (p - c) (b 2) + α 3 * distSq4 (p - c) (b 3) =
        normSq4 (p - c) + S := by
      have hexp : ∀ i : Fin 4, distSq4 (p - c) (b i) =
          normSq4 (p - c) + S - 2 * dot4 (p - c) (b i) := by
        intro i
        have h1 : distSq4 (p - c) (b i) = normSq4 (p - c) + normSq4 (b i) - 2 * dot4 (p - c) (b i) := by
          unfold distSq4 normSq4 dot4; ring
        rw [h1, hb_norm i]
      rw [hexp 0, hexp 1, hexp 2, hexp 3]
      have hdot0 : α 0 * dot4 (p - c) (b 0) + α 1 * dot4 (p - c) (b 1) +
          α 2 * dot4 (p - c) (b 2) + α 3 * dot4 (p - c) (b 3) = 0 := by
        unfold dot4
        linear_combination (p - c) 0 * hb_zero 0 + (p - c) 1 * hb_zero 1 +
          (p - c) 2 * hb_zero 2 + (p - c) 3 * hb_zero 3
      linear_combination (normSq4 (p - c) + S) * hsum - 2 * hdot0
    have hle : α 0 * distSq4 (p - c) (b 0) + α 1 * distSq4 (p - c) (b 1) +
        α 2 * distSq4 (p - c) (b 2) + α 3 * distSq4 (p - c) (b 3) ≤ 1 := by
      have h0 : α 0 * distSq4 (p - c) (b 0) ≤ α 0 * 1 :=
        mul_le_mul_of_nonneg_left (by rw [distSq4_sub_sub]; exact ha_K p hp 0) (hα 0)
      have h1 : α 1 * distSq4 (p - c) (b 1) ≤ α 1 * 1 :=
        mul_le_mul_of_nonneg_left (by rw [distSq4_sub_sub]; exact ha_K p hp 1) (hα 1)
      have h2 : α 2 * distSq4 (p - c) (b 2) ≤ α 2 * 1 :=
        mul_le_mul_of_nonneg_left (by rw [distSq4_sub_sub]; exact ha_K p hp 2) (hα 2)
      have h3 : α 3 * distSq4 (p - c) (b 3) ≤ α 3 * 1 :=
        mul_le_mul_of_nonneg_left (by rw [distSq4_sub_sub]; exact ha_K p hp 3) (hα 3)
      linarith
    linarith
  let flipT : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p => ![p 0, p 1, p 2, -p 3]
  have hflip_dist : ∀ p q, distSq4 (flipT p) (flipT q) = distSq4 p q := by
    intro p q; unfold distSq4 flipT; simp; ring
  have hflip_norm : ∀ p, normSq4 (flipT p) = normSq4 p := by
    intro p; unfold normSq4 dot4 flipT; simp
  have hflip_anc : ∀ i : Fin 4, flipT (iso4 (BCol b i) 0) = iso4 (BCol b i) 0 := by
    intro i; ext t; fin_cases t <;> simp [flipT, iso4]
  have hfinish : ∀ K₃ : Set (Fin 4 → ℝ),
      (∀ p ∈ K₃, normSq4 p ≤ 1 - S) →
      (∀ p ∈ K₃, ∀ i : Fin 4, distSq4 p (iso4 (BCol b i) 0) ≤ 1) →
      (∀ p ∈ K₃, (-1 / 2 : ℝ) ≤ p 3 ∧ p 3 ≤ 1) →
      HasBorsuk5Cover K₃ := by
    intro K₃ hK₃_norm hK₃_anc hK₃_t
    refine FourAnchorsCert.hasBorsuk5Cover_of_S_ge_3641 K₃ ?_ ?_
    · intro p hp π h1 h2 h3
      have hq_le : quadQ (gapOfPerm p π) ≤ 6359 / 10000 := by
        have hq_eq : quadQ (gapOfPerm p π) = normSq4 p := by
          unfold quadQ
          have hsum_perm : horiz4 p (π 0) + horiz4 p (π 1) + horiz4 p (π 2) + horiz4 p (π 3) = 0 := by
            have := Equiv.sum_comp π (horiz4 p)
            simp only [Fin.sum_univ_four] at this
            linarith [horiz4_sum_zero p]
          have hgp : gapToHoriz (gapOfPerm p π) = horiz4 p ∘ π := by
            unfold gapOfPerm
            exact gapToHoriz_of_sorted (horiz4 p ∘ π) hsum_perm (p 3)
          change normSq4 (iso4 (gapToHoriz (gapOfPerm p π)) (gapOfPerm p π 3)) = normSq4 p
          rw [hgp, normSq4_iso4 _ _ hsum_perm, normSq4_eq_horiz4 p]
          have hnorm_perm : normSq4 (horiz4 p ∘ π) = normSq4 (horiz4 p) := by
            have := Equiv.sum_comp π (fun i => horiz4 p i * horiz4 p i)
            simpa [normSq4, dot4, Fin.sum_univ_four] using this
          simp [gapOfPerm, hnorm_perm]
        linarith [hK₃_norm p hp]
      have hz0 : 0 ≤ gapOfPerm p π 0 := by simp [gapOfPerm]; linarith
      have hz1 : 0 ≤ gapOfPerm p π 1 := by simp [gapOfPerm]; linarith
      have hz2 : 0 ≤ gapOfPerm p π 2 := by simp [gapOfPerm]; linarith
      have hqe := quadQ_expand (gapOfPerm p π)
      have hz0_le : gapOfPerm p π 0 ≤ 1 := by nlinarith [sq_nonneg (gapOfPerm p π 3)]
      have hz1_le : gapOfPerm p π 1 ≤ 1 := by nlinarith [sq_nonneg (gapOfPerm p π 3)]
      have hz2_le : gapOfPerm p π 2 ≤ 1 := by nlinarith [sq_nonneg (gapOfPerm p π 3)]
      exact ⟨hz0_le, hz1_le, hz2_le, (hK₃_t p hp).1, (hK₃_t p hp).2⟩
    · intro p hp π h1 h2 h3 k
      have hsum_perm : horiz4 p (π 0) + horiz4 p (π 1) + horiz4 p (π 2) + horiz4 p (π 3) = 0 := by
        have := Equiv.sum_comp π (horiz4 p)
        simp only [Fin.sum_univ_four] at this
        linarith [horiz4_sum_zero p]
      have hq_eq : quadQ (gapOfPerm p π) = normSq4 p := by
        unfold quadQ
        have hgp : gapToHoriz (gapOfPerm p π) = horiz4 p ∘ π :=
          gapToHoriz_of_sorted (horiz4 p ∘ π) hsum_perm (p 3)
        change normSq4 (iso4 (gapToHoriz (gapOfPerm p π)) (gapOfPerm p π 3)) = normSq4 p
        rw [hgp, normSq4_iso4 _ _ hsum_perm, normSq4_eq_horiz4 p]
        have hnorm_perm : normSq4 (horiz4 p ∘ π) = normSq4 (horiz4 p) := by
          have := Equiv.sum_comp π (fun i => horiz4 p i * horiz4 p i)
          simpa [normSq4, dot4, Fin.sum_univ_four] using this
        simp [gapOfPerm, hnorm_perm]
      have havg_dist : ∑ i : Fin 4, wVec k i * distSq4 p (iso4 (BCol b (π i)) 0) ≤ 1 := by
        have hle : ∑ i : Fin 4, wVec k i * distSq4 p (iso4 (BCol b (π i)) 0) ≤
            ∑ i : Fin 4, wVec k i * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hK₃_anc p hp (π i)) (wVec_nonneg k i)
        have hsum1 : ∑ i : Fin 4, wVec k i * 1 = 1 := by
          simpa [Fin.sum_univ_four] using wVec_sum_one k
        linarith
      have hexp_dist : ∀ i : Fin 4,
          distSq4 p (iso4 (BCol b (π i)) 0) =
            normSq4 p + S - 2 * dot4 (horiz4 p ∘ π) (BCol (b ∘ π) i) := by
        intro i
        rw [distSq4_eq_horiz4, horiz4_iso4 _ 0 (BCol_sum_zero b hb_diam hs0_lt (π i))]
        simp only [iso4, sub_zero]
        rw [normSq4_eq_horiz4 p]
        have hBn : normSq4 (BCol b (π i)) = S := by
          have h := dot4_BCol_eq b α S hsum hb_zero hb_norm hb_diam hs0_lt (π i) (π i)
          unfold normSq4 at h ⊢
          rw [h, ← hb_norm (π i)]; rfl
        have hd_exp : distSq4 (horiz4 p) (BCol b (π i)) =
            normSq4 (horiz4 p) + normSq4 (BCol b (π i)) - 2 * dot4 (horiz4 p) (BCol b (π i)) := by
          unfold distSq4 normSq4 dot4; ring
        have hdot_perm : dot4 (horiz4 p) (BCol b (π i)) = dot4 (horiz4 p ∘ π) (BCol (b ∘ π) i) := by
          have h := Equiv.sum_comp π (fun r => horiz4 p r * BCol b (π i) r)
          have hB : ∀ r : Fin 4, BCol (b ∘ π) i r = BCol b (π i) (π r) := BCol_comp_perm b π i
          unfold dot4
          simp only [Fin.sum_univ_four] at h
          simp only [Function.comp_apply, hB]
          linarith
        rw [hd_exp, hBn, hdot_perm]; ring
      have hcontact_raw :
          normSq4 p - 2 * dot4 (horiz4 p ∘ π) (∑ i : Fin 4, wVec k i • BCol (b ∘ π) i) ≤ 1 - S := by
        have hsum_w : ∑ i : Fin 4, wVec k i = 1 := by simpa [Fin.sum_univ_four] using wVec_sum_one k
        have hdot_sum : dot4 (horiz4 p ∘ π) (∑ i : Fin 4, wVec k i • BCol (b ∘ π) i) =
            ∑ i : Fin 4, wVec k i * dot4 (horiz4 p ∘ π) (BCol (b ∘ π) i) := by
          unfold dot4
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
        simp_rw [hexp_dist] at havg_dist
        have hrew : ∑ i : Fin 4, wVec k i * (normSq4 p + S - 2 * dot4 (horiz4 p ∘ π) (BCol (b ∘ π) i)) =
            (∑ i : Fin 4, wVec k i) * (normSq4 p + S) -
            2 * ∑ i : Fin 4, wVec k i * dot4 (horiz4 p ∘ π) (BCol (b ∘ π) i) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew, hsum_w, one_mul, ← hdot_sum] at havg_dist
        linarith
      have hcomb := horiz_eq_gap_comb (horiz4 p ∘ π) hsum_perm
      have hbπ_diam : ∀ i j : Fin 4, distSq4 ((b ∘ π) i) ((b ∘ π) j) ≤ 1 :=
        fun i j => hb_diam (π i) (π j)
      have hbπ_s0 : deficitSum4 (b ∘ π) ≤ sMax := by rw [deficitSum4_comp_perm]; exact hs0_le
      have hC0 := C3641_le_neg_two_dot4 (b ∘ π) hbπ_diam hbπ_s0 k 0
      have hC1 := C3641_le_neg_two_dot4 (b ∘ π) hbπ_diam hbπ_s0 k 1
      have hC2 := C3641_le_neg_two_dot4 (b ∘ π) hbπ_diam hbπ_s0 k 2
      have hz0 : 0 ≤ gapOfPerm p π 0 := by simp [gapOfPerm]; linarith
      have hz1 : 0 ≤ gapOfPerm p π 1 := by simp [gapOfPerm]; linarith
      have hz2 : 0 ≤ gapOfPerm p π 2 := by simp [gapOfPerm]; linarith
      set Bw := ∑ i : Fin 4, wVec k i • BCol (b ∘ π) i
      have hdot_expand : -2 * dot4 (horiz4 p ∘ π) Bw =
          (-2 * dot4 (XVec 0) Bw) * gapOfPerm p π 0 +
          (-2 * dot4 (XVec 1) Bw) * gapOfPerm p π 1 +
          (-2 * dot4 (XVec 2) Bw) * gapOfPerm p π 2 := by
        conv_lhs => rw [hcomb]
        unfold dot4 gapOfPerm
        simp
        ring
      have hm0 : FourAnchorsCert.C3641 k 0 * gapOfPerm p π 0 ≤ (-2 * dot4 (XVec 0) Bw) * gapOfPerm p π 0 :=
        mul_le_mul_of_nonneg_right hC0 hz0
      have hm1 : FourAnchorsCert.C3641 k 1 * gapOfPerm p π 1 ≤ (-2 * dot4 (XVec 1) Bw) * gapOfPerm p π 1 :=
        mul_le_mul_of_nonneg_right hC1 hz1
      have hm2 : FourAnchorsCert.C3641 k 2 * gapOfPerm p π 2 ≤ (-2 * dot4 (XVec 2) Bw) * gapOfPerm p π 2 :=
        mul_le_mul_of_nonneg_right hC2 hz2
      rw [hq_eq]
      linarith
  have hK₂_t_abs : ∀ p ∈ K₂, -1 ≤ p 3 ∧ p 3 ≤ 1 := by
    intro p hp
    have hsq : (p 3) ^ 2 ≤ 1 := by
      have hn := hK₂_norm p hp
      rw [normSq4_eq_horiz4 p] at hn
      linarith [normSq4_nonneg (horiz4 p)]
    constructor <;> nlinarith
  have hcov₂ : HasBorsuk5Cover K₂ := by
    by_cases hlow : ∀ p ∈ K₂, (-1 / 2 : ℝ) ≤ p 3
    · exact hfinish K₂ hK₂_norm hK₂_anc (fun p hp => ⟨hlow p hp, (hK₂_t_abs p hp).2⟩)
    · push_neg at hlow
      obtain ⟨p₀, hp₀, hp₀_lt⟩ := hlow
      refine hasBorsuk5Cover_of_distSq4_preserving K₂ flipT hflip_dist ?_
      refine hfinish (flipT '' K₂) ?_ ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩; rw [hflip_norm]; exact hK₂_norm p hp
      · rintro _ ⟨p, hp, rfl⟩ i; rw [← hflip_anc i, hflip_dist]; exact hK₂_anc p hp i
      · rintro _ ⟨p, hp, rfl⟩
        have hdiff : (p 3 - p₀ 3) ^ 2 ≤ 1 := by
          have hd := hK₂_diam p hp p₀ hp₀
          rw [distSq4_eq_horiz4] at hd
          linarith [distSq4_nonneg (horiz4 p) (horiz4 p₀)]
        have hp3_le : p 3 ≤ p₀ 3 + 1 := by nlinarith
        have hflip3 : flipT p 3 = -p 3 := by simp [flipT]
        rw [hflip3]
        exact ⟨by linarith, by linarith [(hK₂_t_abs p hp).1]⟩
  have hcov₁ : HasBorsuk5Cover K₁ :=
    hasBorsuk5Cover_of_distSq4_preserving K₁ Φ hΦ_dist hcov₂
  exact hasBorsuk5Cover_of_distSq4_preserving K (fun p => p - c) (fun p q => distSq4_sub_sub p q c) hcov₁

end -- noncomputable section
end Borsuk4D.PolarFrame
