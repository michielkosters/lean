module

public import Mathlib

/-!
# Effective Base-$b$ Digital Complexity, Block-Repetition Obstruction, and Mahler–Ridout Bounds

Assuming `Alpoge.EffectiveRidout.Statement` (`Deicyde/alpoge-dec14`,
`Arithmetic/project-03/src/Statements/EffectiveRidout.lean`), we establish:

1. **Part 1 — Unconditional Elementary Liouville Lower Bound + Coprime-Reduction Lemma**
   (`liouville_lower_bound`, `effective_ridout_noncoprime_or_small`):
   - For every `f : Polynomial ℤ` of degree `d ≥ 2` irreducible over `ℚ` and every real root `α`
     of `f`, there is an explicit `liouvilleConst f > 0` (depending only on `f`) such that for all
     `x : ℤ` and `y : ℕ` with `0 < y`,
     $$\frac{c_L(f)}{y^d} \le \left|\alpha - \frac{x}{y}\right|.$$
   - For any `x : ℤ` (`x ≠ 0`), `y : ℕ` (`0 < y`), finite set of primes `S`, and `t : ℕ`,
     reducing `g = gcd(|x|, y)`, `x' = x / g`, `y' = y / g` either puts `log y'` above the
     Ridout threshold (giving the `S`-adic Ridout bound on `x', y'`) or bounds `y' < ridoutY0 f S t`
     (giving `liouvilleConst f / (ridoutY0 f S t) ^ d < |α - x / y|`).

2. **Part 2 — Effective Mahler–Ridout for Rational Powers (`effective_mahler_ridout`)**:
   For coprime `p > q ≥ 1`, `t : ℕ`, and any algebraic irrational `α` as above, there is an
   explicit `mahlerRidoutBound f p q t : ℕ` such that for all `n ≥ mahlerRidoutBound f p q t`
   and all `m : ℤ`,
   $$p^{-n / (t + 1)} < \left|\alpha \left(\frac{p}{q}\right)^n - m\right|.$$

3. **Part 3 — Effective Base-$b$ Block-Repetition (Stammering) Obstruction
   (`effective_block_repetition_obstruction`)**:
   Making Adamczewski–Bugeaud–Luca (2004) effective: if `α` has a base-`b` expansion (`b ≥ 2`)
   `IsBaseBExpansion b α a`, then there is an explicit `K₀ = blockRepetitionCutoff f b t : ℕ`
   (depending only on `f, b, t`) such that for all `k ≥ K₀`, `p ≥ 1`, `m ≥ 1` where a block of
   length `p` starting at position `k` repeats `m` consecutive times,
   $$m \cdot p < \left(2 + \frac{1}{t + 1}\right) p + \frac{1}{t + 1} k.$$

4. **Part 4 — Effective Constant-Digit Run Bound (`effective_constant_digit_run_bound`)**:
   Including `(b - 1).primeFactors` in `S`, there is an explicit
   `K₁ = constantDigitRunCutoff f b t : ℕ` (depending only on `f, b, t`) such that every run of
   `L` identical digits starting at position `k ≥ K₁` satisfies
   $$L < \frac{1}{t + 1} k + 3.$$
-/

@[expose] public section

/-! ## Verbatim `EffectiveRidout` Definitions & Statement (`Deicyde/alpoge-dec14`) -/

namespace Alpoge

namespace EffectiveRidout

noncomputable section

namespace Arithmetic.Roth

open MvPolynomial

def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

end Arithmetic.Roth

end

noncomputable section

namespace Arithmetic.Roth

open MvPolynomial

def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def RidoutWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

end Arithmetic.Roth

end

namespace Arithmetic.Roth

def ridoutExplicit (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

def ridoutWith_explicit : Prop := RidoutWith ridoutExplicit

end Arithmetic.Roth

def Statement : Prop :=
  Arithmetic.Roth.ridoutWith_explicit

end EffectiveRidout

end Alpoge

noncomputable section

namespace TensorConsequences.EffectiveDigitalComplexity

open Polynomial
open Alpoge.EffectiveRidout
open Alpoge.EffectiveRidout.Arithmetic.Roth

/-! ## Part 1: Unconditional Liouville Bound & Coprime-Reduction Lemma -/

lemma coefficientNorm_nonneg (f : Polynomial ℤ) : 0 ≤ coefficientNorm f := by
  unfold coefficientNorm
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma one_le_coefficientNorm {f : Polynomial ℤ} (hf : f ≠ 0) : 1 ≤ coefficientNorm f := by
  unfold coefficientNorm
  have hlc : f.natDegree ∈ f.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have h1 : (1 : ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
    have hne : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    have hnat : (1 : ℤ) ≤ |f.coeff f.natDegree| := Int.one_le_abs hne
    exact_mod_cast hnat
  exact h1.trans (Finset.single_le_sum (fun i _ => abs_nonneg (f.coeff i : ℝ)) hlc)

/-- Cauchy root bound: any real root `α` of a nonzero integer polynomial `f` satisfies
`|α| ≤ 1 + coefficientNorm f`. -/
lemma abs_root_le_one_add_coefficientNorm {f : Polynomial ℤ} (hf : f ≠ 0) {α : ℝ}
    (hα : aeval α f = 0) : |α| ≤ 1 + coefficientNorm f := by
  by_cases hα1 : |α| ≤ 1
  · linarith [coefficientNorm_nonneg f]
  have hα_gt : 1 < |α| := lt_of_not_ge hα1
  have hα_pos : 0 < |α| := by linarith
  set d := f.natDegree
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hconst : f.coeff 0 ≠ 0 := by
      rw [← hd_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hf
    have heval : aeval α f = (f.coeff 0 : ℝ) := by
      dsimp [d] at hd_eq
      rw [Polynomial.aeval_eq_sum_range, hd_eq]
      simp
    rw [heval] at hα
    exact hconst (Int.cast_eq_zero.mp hα)
  have hsum : aeval α f = (f.coeff d : ℝ) * α ^ d +
      ∑ i ∈ Finset.range d, (f.coeff i : ℝ) * α ^ i := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
    simp only [zsmul_eq_mul]
    ring
  rw [hα] at hsum
  have heq : -(f.coeff d : ℝ) * α ^ d = ∑ i ∈ Finset.range d, (f.coeff i : ℝ) * α ^ i := by
    linarith
  have hbound : |(f.coeff d : ℝ)| * |α| ^ d ≤
      ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
    calc |(f.coeff d : ℝ)| * |α| ^ d
        = |-(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_neg, abs_pow]
      _ = |∑ i ∈ Finset.range d, (f.coeff i : ℝ) * α ^ i| := by rw [heq]
      _ ≤ ∑ i ∈ Finset.range d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          have hid : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          gcongr
          exact hα_gt.le
  rw [← Finset.sum_mul] at hbound
  have hlc : (1 : ℝ) ≤ |(f.coeff d : ℝ)| := by
    have hne : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    exact_mod_cast Int.one_le_abs hne
  have hpow_pos : 0 < |α| ^ (d - 1) := pow_pos hα_pos _
  have hmul : |α| * |α| ^ (d - 1) ≤ (∑ i ∈ Finset.range d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| * |α| ^ (d - 1) = |α| ^ (1 + (d - 1)) := by rw [pow_add, pow_one]
      _ = |α| ^ d := by rw [Nat.add_sub_of_le hd_pos]
      _ ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left (pow_nonneg hα_pos.le _) hlc
      _ ≤ (∑ i ∈ Finset.range d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := hbound
  have hle_sum : |α| ≤ ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| := le_of_mul_le_mul_right hmul hpow_pos
  have hsum_le_norm : ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)| ≤ coefficientNorm f := by
    unfold coefficientNorm
    calc ∑ i ∈ Finset.range d, |(f.coeff i : ℝ)|
        ≤ ∑ i ∈ f.support ∪ Finset.range d, |(f.coeff i : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ i ∈ f.support, |(f.coeff i : ℝ)| :=
          (Finset.sum_subset Finset.subset_union_left
            (fun i _ hnot => by simp [Polynomial.notMem_support_iff.mp hnot])).symm
  linarith

private lemma abs_pow_sub_pow_le {t α M : ℝ} (hM : 0 ≤ M) (ht : |t| ≤ M) (hα : |α| ≤ M) (i : ℕ) :
    |t ^ i - α ^ i| ≤ (i : ℝ) * M ^ (i - 1) * |t - α| := by
  cases i with
  | zero => simp
  | succ k =>
    have hgeom : t ^ (k + 1) - α ^ (k + 1) =
        (t - α) * ∑ j ∈ Finset.range (k + 1), t ^ j * α ^ (k - j) := by
      have h := geom_sum₂_mul t α (k + 1)
      simp only [Nat.add_sub_cancel] at h
      rw [mul_comm] at h
      exact h.symm
    rw [hgeom, abs_mul, mul_comm |t - α|]
    gcongr
    calc |∑ j ∈ Finset.range (k + 1), t ^ j * α ^ (k - j)|
        ≤ ∑ j ∈ Finset.range (k + 1), |t ^ j * α ^ (k - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), M ^ k := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [abs_mul, abs_pow, abs_pow]
          calc |t| ^ j * |α| ^ (k - j)
              ≤ M ^ j * M ^ (k - j) := by gcongr
            _ = M ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
      _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp

/-- Explicit Lipschitz constant for `f` on `[-(2 + coefficientNorm f), 2 + coefficientNorm f]`,
bounded below by `1`. -/
def liouvilleLipschitz (f : Polynomial ℤ) : ℝ :=
  max (∑ i ∈ Finset.range (f.natDegree + 1),
    ((f.coeff i).natAbs : ℝ) * (i : ℝ) * (2 + coefficientNorm f) ^ (i - 1)) 1

/-- Explicit positive Liouville constant `c_L(f) > 0` depending only on `f`. -/
def liouvilleConst (f : Polynomial ℤ) : ℝ :=
  1 / liouvilleLipschitz f

lemma one_le_liouvilleLipschitz (f : Polynomial ℤ) : 1 ≤ liouvilleLipschitz f :=
  le_max_right _ _

lemma liouvilleLipschitz_pos (f : Polynomial ℤ) : 0 < liouvilleLipschitz f := by
  linarith [one_le_liouvilleLipschitz f]

lemma liouvilleConst_pos (f : Polynomial ℤ) : 0 < liouvilleConst f :=
  one_div_pos.mpr (liouvilleLipschitz_pos f)

lemma liouvilleConst_le_one (f : Polynomial ℤ) : liouvilleConst f ≤ 1 := by
  unfold liouvilleConst
  exact div_le_one_of_le₀ (one_le_liouvilleLipschitz f) (liouvilleLipschitz_pos f).le

private lemma abs_aeval_le_liouvilleLipschitz {f : Polynomial ℤ} (hf : f ≠ 0) {α t : ℝ}
    (hα : aeval α f = 0) (ht : |t - α| ≤ 1) :
    |aeval t f| ≤ liouvilleLipschitz f * |t - α| := by
  have hαM1 : |α| ≤ 1 + coefficientNorm f := abs_root_le_one_add_coefficientNorm hf hα
  have hαM : |α| ≤ 2 + coefficientNorm f := by linarith
  have htM : |t| ≤ 2 + coefficientNorm f := by
    have := abs_add_le (t - α) α
    have heq : t - α + α = t := by ring
    rw [heq] at this
    linarith
  have hM : 0 ≤ 2 + coefficientNorm f := by linarith [coefficientNorm_nonneg f]
  have hsub : aeval t f = aeval t f - aeval α f := by rw [hα, sub_zero]
  rw [hsub, Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  simp only [zsmul_eq_mul]
  calc |∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i : ℝ) * t ^ i - (f.coeff i : ℝ) * α ^ i)|
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ) * (t ^ i - α ^ i)| := by
        calc _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1),
              |(f.coeff i : ℝ) * t ^ i - (f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by apply Finset.sum_congr rfl; intro i _; ring_nf
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1),
          ((f.coeff i).natAbs : ℝ) * ((i : ℝ) * (2 + coefficientNorm f) ^ (i - 1) * |t - α|) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        gcongr
        exact abs_pow_sub_pow_le hM htM hαM i
    _ = (∑ i ∈ Finset.range (f.natDegree + 1),
          ((f.coeff i).natAbs : ℝ) * (i : ℝ) * (2 + coefficientNorm f) ^ (i - 1)) * |t - α| := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _; ring
    _ ≤ liouvilleLipschitz f * |t - α| := by
        gcongr
        exact le_max_left _ _

private lemma aeval_rat_ne_zero_of_irreducible {f : Polynomial ℤ} (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ))) (q : ℚ) :
    aeval q f ≠ 0 := by
  intro hq
  have hroot : Polynomial.IsRoot (f.map (Int.castRingHom ℚ)) q := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hq
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hf_irr.isUnit_or_isUnit hg with hu | hu
  · have hdeg : (Polynomial.X - Polynomial.C q).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  · have hg_deg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hfQ_deg : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)) f
    have hX_ne : (Polynomial.X - Polynomial.C q : Polynomial ℚ) ≠ 0 := Polynomial.X_sub_C_ne_zero q
    have hg_ne : g ≠ 0 := hu.ne_zero
    have hmul_deg : (f.map (Int.castRingHom ℚ)).natDegree =
        (Polynomial.X - Polynomial.C q).natDegree + g.natDegree := by
      rw [hg, Polynomial.natDegree_mul hX_ne hg_ne]
    rw [hfQ_deg, Polynomial.natDegree_X_sub_C, hg_deg] at hmul_deg
    omega

/-- **Unconditional Elementary Liouville Lower Bound**:
For any `f : Polynomial ℤ` of degree `≥ 2` irreducible over `ℚ` and any real root `α` of `f`,
for all `x : ℤ` and `y : ℕ` with `0 < y`,
`liouvilleConst f / (y : ℝ) ^ f.natDegree ≤ |α - (x : ℝ) / y|`. -/
theorem liouville_lower_bound
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : aeval α f = 0)
    (x : ℤ) (y : ℕ) (hy : 0 < y) :
    liouvilleConst f / (y : ℝ) ^ f.natDegree ≤ |α - (x : ℝ) / y| := by
  have hf_ne : f ≠ 0 := by
    intro h0
    simp [h0] at hf_deg
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hypow_pos : (0 : ℝ) < (y : ℝ) ^ f.natDegree := pow_pos hy_pos _
  by_cases hclose : |α - (x : ℝ) / y| ≤ 1
  · have hlip : |aeval ((x : ℝ) / y) f| ≤ liouvilleLipschitz f * |α - (x : ℝ) / y| := by
      have h := abs_aeval_le_liouvilleLipschitz hf_ne hα (by rw [abs_sub_comm]; exact hclose)
      rwa [abs_sub_comm] at h
    have hq_ne : aeval ((x : ℚ) / y) f ≠ 0 := aeval_rat_ne_zero_of_irreducible hf_deg hf_irr _
    have hyq_ne : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
    let H : ℤ := ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * x ^ i * (y : ℤ) ^ (f.natDegree - i)
    have hH_eq : (y : ℚ) ^ f.natDegree * aeval ((x : ℚ) / y) f = (H : ℚ) := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      push_cast [H]
      apply Finset.sum_congr rfl
      intro i hi
      have hid : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [zsmul_eq_mul, div_pow]
      have hsplit : (y : ℚ) ^ f.natDegree = (y : ℚ) ^ i * (y : ℚ) ^ (f.natDegree - i) := by
        rw [← pow_add, Nat.add_sub_of_le hid]
      rw [hsplit]
      have hyi : (y : ℚ) ^ i ≠ 0 := pow_ne_zero i hyq_ne
      field_simp [hyi]
    have hH_ne : H ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, mul_eq_zero] at hH_eq
      rcases hH_eq with hpow | hval
      · exact (pow_ne_zero _ hyq_ne) hpow
      · exact hq_ne hval
    have hH_abs : (1 : ℝ) ≤ |(H : ℝ)| := by exact_mod_cast Int.one_le_abs hH_ne
    have haeval_cast : (aeval ((x : ℚ) / y) f : ℝ) = aeval ((x : ℝ) / y) f := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
      simp only [zsmul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_natCast]
    have hH_real : (y : ℝ) ^ f.natDegree * |aeval ((x : ℝ) / y) f| = |(H : ℝ)| := by
      have hcast : (y : ℝ) ^ f.natDegree * aeval ((x : ℝ) / y) f = (H : ℝ) := by
        rw [← haeval_cast]
        exact_mod_cast hH_eq
      rw [← abs_of_pos hypow_pos, ← abs_mul, hcast]
    have hlow : 1 / (y : ℝ) ^ f.natDegree ≤ |aeval ((x : ℝ) / y) f| := by
      rw [div_le_iff₀ hypow_pos, mul_comm, hH_real]
      exact hH_abs
    have hcomb : 1 / (y : ℝ) ^ f.natDegree ≤ liouvilleLipschitz f * |α - (x : ℝ) / y| :=
      hlow.trans hlip
    rw [liouvilleConst, div_div, div_le_iff₀ (mul_pos (liouvilleLipschitz_pos f) hypow_pos)]
    calc 1 ≤ liouvilleLipschitz f * |α - (x : ℝ) / y| * (y : ℝ) ^ f.natDegree := by
          rwa [div_le_iff₀ hypow_pos] at hcomb
      _ = |α - (x : ℝ) / y| * (liouvilleLipschitz f * (y : ℝ) ^ f.natDegree) := by ring
  · have hgt : 1 < |α - (x : ℝ) / y| := lt_of_not_ge hclose
    have hy1 : (1 : ℝ) ≤ (y : ℝ) ^ f.natDegree := by
      have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      exact one_le_pow₀ hy_ge1
    have hle1 : liouvilleConst f / (y : ℝ) ^ f.natDegree ≤ 1 := by
      rw [div_le_one hypow_pos]
      exact (liouvilleConst_le_one f).trans hy1
    exact hle1.trans hgt.le

/-- Any real root `α` of `f` satisfies `liouvilleConst f ≤ |α|`. -/
lemma liouvilleConst_le_abs_root
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : aeval α f = 0) :
    liouvilleConst f ≤ |α| := by
  have h := liouville_lower_bound f hf_deg hf_irr α hα 0 1 Nat.one_pos
  simpa using h

/-- Explicit Ridout logarithmic threshold `C_Ridout * (1 + log ‖f‖ + logSum S)`. -/
def ridoutLogThreshold (f : Polynomial ℤ) (S : Finset ℕ) (t : ℕ) : ℝ :=
  (ridoutExplicit f.natDegree t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S)

/-- Explicit denominator cutoff `Y₀ = exp(ridoutLogThreshold f S t)`. -/
def ridoutY0 (f : Polynomial ℤ) (S : Finset ℕ) (t : ℕ) : ℝ :=
  Real.exp (ridoutLogThreshold f S t)

lemma ridoutY0_pos (f : Polynomial ℤ) (S : Finset ℕ) (t : ℕ) : 0 < ridoutY0 f S t :=
  Real.exp_pos _

lemma one_le_ridoutY0 {f : Polynomial ℤ} (hf : f ≠ 0) {S : Finset ℕ}
    (hS : ∀ l ∈ S, l.Prime) (t : ℕ) : 1 ≤ ridoutY0 f S t := by
  unfold ridoutY0 ridoutLogThreshold
  rw [Real.one_le_exp_iff]
  apply mul_nonneg (Nat.cast_nonneg _)
  have hnorm : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg (one_le_coefficientNorm hf)
  have hS_nonneg : 0 ≤ logSum S := by
    unfold logSum
    apply Finset.sum_nonneg
    intro l hl
    have hl2 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (hS l hl).one_lt.le
    exact Real.log_nonneg hl2
  linarith

/-- **Part 1 Coprime-Reduction Lemma**:
Given ANY `x : ℤ` (`x ≠ 0`), `y : ℕ` (`0 < y`), finite prime set `S`, and `t : ℕ`, let
`g = Nat.gcd x.natAbs y`, `x' = x / g`, `y' = y / g`.
Either `log y' ≥ ridoutLogThreshold f S t` (so `EffectiveRidout` applies directly to `x', y'`)
or `y' < ridoutY0 f S t` (so `liouville_lower_bound` yields `liouvilleConst f / (ridoutY0 f S t) ^ d < |α - x / y|`). -/
theorem effective_ridout_noncoprime_or_small
    (hR : Alpoge.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : aeval α f = 0)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (t : ℕ)
    (x : ℤ) (hx : x ≠ 0) (y : ℕ) (hy : 0 < y) :
    let g : ℕ := Nat.gcd x.natAbs y
    let x' : ℤ := x / (g : ℤ)
    let y' : ℕ := y / g
    (ridoutLogThreshold f S t ≤ Real.log (y' : ℝ) ∧
      (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) <
        |α - (x : ℝ) / (y : ℝ)| *
          ∏ l ∈ S, ((padicNorm l (x' : ℚ) * padicNorm l (y' : ℚ) : ℚ) : ℝ)) ∨
    ((y' : ℝ) < ridoutY0 f S t ∧
      liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree < |α - (x : ℝ) / (y : ℝ)|) := by
  intro g x' y'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hy
  have hgx : g ∣ x.natAbs := Nat.gcd_dvd_left _ _
  have hgy : g ∣ y := Nat.gcd_dvd_right _ _
  have hgxZ : (g : ℤ) ∣ x := Int.natCast_dvd.mpr hgx
  have hgyZ : (g : ℤ) ∣ (y : ℤ) := Int.natCast_dvd.mpr hgy
  have hgZ_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hx'_ne : x' ≠ 0 := by
    intro h0
    have hmul : (g : ℤ) * x' = x := Int.mul_ediv_cancel' hgxZ
    rw [h0, mul_zero] at hmul
    exact hx hmul.symm
  have hy'_pos : 0 < y' := Nat.div_pos (Nat.le_of_dvd hy hgy) hg_pos
  have hy'_posR : (0 : ℝ) < (y' : ℝ) := by exact_mod_cast hy'_pos
  have hdiv_eq : (x' : ℝ) / (y' : ℝ) = (x : ℝ) / (y : ℝ) := by
    have h1 : ((g : ℤ) : ℝ) * (x' : ℝ) = (x : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' hgxZ
    have h2 : (g : ℝ) * (y' : ℝ) = (y : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hgy
    have hgR_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hy'R_ne : (y' : ℝ) ≠ 0 := hy'_posR.ne'
    rw [← h1, ← h2]
    push_cast
    field_simp [hgR_ne, hy'R_ne]
  by_cases hlog : ridoutLogThreshold f S t ≤ Real.log (y' : ℝ)
  · left
    refine ⟨hlog, ?_⟩
    have hcop_nat : Nat.Coprime x'.natAbs y' := by
      have hx'abs : x'.natAbs = x.natAbs / g := by
        have hmul : g * x'.natAbs = x.natAbs := by
          have : (g : ℤ) * x' = x := Int.mul_ediv_cancel' hgxZ
          have h := congrArg Int.natAbs this
          simpa [Int.natAbs_mul] using h
        exact Nat.eq_div_of_mul_eq_right hg_pos.ne' hmul
      rw [hx'abs]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop : IsCoprime x' (y' : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
    have hbound := hR f.natDegree t hf_deg f rfl hf_irr α hα S hS x' (y' : ℤ) hx'_ne
      (by exact_mod_cast hy'_pos) hcop hlog
    simpa [hdiv_eq] using hbound
  · right
    have hlog_lt : Real.log (y' : ℝ) < ridoutLogThreshold f S t := lt_of_not_ge hlog
    have hy'_lt_Y0 : (y' : ℝ) < ridoutY0 f S t := by
      unfold ridoutY0
      rw [← Real.exp_log hy'_posR]
      exact Real.exp_lt_exp.mpr hlog_lt
    refine ⟨hy'_lt_Y0, ?_⟩
    have hliou := liouville_lower_bound f hf_deg hf_irr α hα x' y' hy'_pos
    rw [hdiv_eq] at hliou
    have hd_pos : 0 < f.natDegree := by omega
    have hpow_lt : (y' : ℝ) ^ f.natDegree < (ridoutY0 f S t) ^ f.natDegree :=
      pow_lt_pow_left₀ hy'_lt_Y0 hy'_posR.le hd_pos.ne'
    have hc_pos : 0 < liouvilleConst f := liouvilleConst_pos f
    have hdiv_lt : liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree <
        liouvilleConst f / (y' : ℝ) ^ f.natDegree :=
      div_lt_div_of_pos_left hc_pos (pow_pos hy'_posR _) hpow_lt
    exact hdiv_lt.trans_le hliou

/-! ## Smooth / Coprime Prime-Factor Decomposition Helpers for `padicNorm` -/

/-- The `S`-smooth part of `n : ℕ`: `∏ l ∈ n.primeFactors ∩ S, l ^ n.factorization l`. -/
def smoothPart (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ l ∈ n.primeFactors ∩ S, l ^ n.factorization l

/-- The `S`-coprime part of `n : ℕ`: `∏ l ∈ n.primeFactors \ S, l ^ n.factorization l`. -/
def coprimePart (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ l ∈ n.primeFactors \ S, l ^ n.factorization l

lemma smoothPart_pos (S : Finset ℕ) (n : ℕ) : 0 < smoothPart S n := by
  unfold smoothPart
  apply Finset.prod_pos
  intro l hl
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hl).1
  exact pow_pos hp.pos _

lemma coprimePart_pos (S : Finset ℕ) (n : ℕ) : 0 < coprimePart S n := by
  unfold coprimePart
  apply Finset.prod_pos
  intro l hl
  have hp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hl).1
  exact pow_pos hp.pos _

lemma smoothPart_mul_coprimePart (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    smoothPart S n * coprimePart S n = n := by
  unfold smoothPart coprimePart
  rw [Finset.prod_inter_mul_prod_sdiff]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma coprimePart_dvd (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : coprimePart S n ∣ n :=
  ⟨smoothPart S n, by rw [mul_comm, smoothPart_mul_coprimePart S hn]⟩

private lemma prime_dvd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at hdvd
    rcases hp.dvd_mul.mp hdvd with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hid⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have ht_nn : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht_le : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hga_nn : 0 ≤ g a := ha_nn.trans ha_le
    exact mul_le_mul ha_le ht_le ht_nn hga_nn

lemma prime_dvd_coprimePart_not_mem {S : Finset ℕ} {n l : ℕ} (hl : l.Prime)
    (hdvd : l ∣ coprimePart S n) : l ∉ S := by
  intro hlS
  unfold coprimePart at hdvd
  obtain ⟨q, hq_mem, hq_dvd⟩ := prime_dvd_finset_prod _ _ hl hdvd
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq_mem).1
  have hql : l ∣ q := hl.dvd_of_dvd_pow hq_dvd
  have heq : l = q := (Nat.prime_dvd_prime_iff_eq hl hq_prime).mp hql
  rw [heq] at hlS
  exact (Finset.mem_sdiff.mp hq_mem).2 hlS

lemma padicNorm_natCast_eq_inv_smoothPart {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime)
    {n : ℕ} (hn : 0 < n) :
    ∏ l ∈ S, ((padicNorm l (n : ℚ) : ℚ) : ℝ) = (smoothPart S n : ℝ)⁻¹ := by
  have hterm : ∀ l ∈ S, ((padicNorm l (n : ℚ) : ℚ) : ℝ) =
      (l : ℝ) ^ (-(n.factorization l : ℤ)) := by
    intro l hl
    have hl_prime : l.Prime := hS l hl
    have : Fact l.Prime := ⟨hl_prime⟩
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [padicNorm.eq_zpow_of_ne_zero hnQ]
    have hval : padicValRat l (n : ℚ) = (n.factorization l : ℤ) := by
      have : (n : ℚ) = ((n : ℤ) : ℚ) := by norm_cast
      rw [this, padicValRat.of_int, padicValInt.of_nat, Nat.factorization_def n hl_prime]
    rw [hval]
    push_cast
    rfl
  rw [Finset.prod_congr rfl hterm]
  have hsplit : ∏ l ∈ S, (l : ℝ) ^ (-(n.factorization l : ℤ)) =
      ∏ l ∈ n.primeFactors ∩ S, (l : ℝ) ^ (-(n.factorization l : ℤ)) := by
    rw [Finset.inter_comm]
    refine (Finset.prod_subset Finset.inter_subset_left ?_).symm
    intro l hl hnot
    have hfac : n.factorization l = 0 := by
      by_contra hne
      have hdvd : l ∣ n := (Nat.Prime.dvd_iff_one_le_factorization (hS l hl) hn.ne').mpr
        (Nat.pos_of_ne_zero hne)
      exact hnot (Finset.mem_inter.mpr ⟨hl, Nat.mem_primeFactors.mpr ⟨hS l hl, hdvd, hn.ne'⟩⟩)
    simp [hfac]
  rw [hsplit]
  unfold smoothPart
  push_cast
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro l _
  rw [zpow_neg, zpow_natCast]

lemma smoothPart_eq_self_of_subset {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0)
    (hsub : n.primeFactors ⊆ S) : smoothPart S n = n := by
  unfold smoothPart
  rw [Finset.inter_eq_left.mpr hsub]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma prod_padicNorm_int_le_one {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) (z : ℤ) :
    ∏ l ∈ S, ((padicNorm l (z : ℚ) : ℚ) : ℝ) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have : Fact a.Prime := ⟨ha⟩
    have h1 : ((padicNorm a (z : ℚ) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int z
    have h2 : ∏ l ∈ s, ((padicNorm l (z : ℚ) : ℚ) : ℝ) ≤ 1 :=
      ih (fun l hl => hS l (Finset.mem_insert_of_mem hl))
    have h2nn : 0 ≤ ∏ l ∈ s, ((padicNorm l (z : ℚ) : ℚ) : ℝ) :=
      Finset.prod_nonneg fun l _ => by exact_mod_cast padicNorm.nonneg _
    calc ((padicNorm a (z : ℚ) : ℚ) : ℝ) * ∏ l ∈ s, ((padicNorm l (z : ℚ) : ℚ) : ℝ)
        ≤ 1 * ∏ l ∈ s, ((padicNorm l (z : ℚ) : ℚ) : ℝ) := mul_le_mul_of_nonneg_right h1 h2nn
      _ = ∏ l ∈ s, ((padicNorm l (z : ℚ) : ℚ) : ℝ) := one_mul _
      _ ≤ 1 := h2

/-! ## Part 2: Effective Mahler–Ridout for Rational Powers -/

/-- Explicit threshold `N₀` for the Effective Mahler–Ridout theorem. -/
def mahlerRidoutBound (f : Polynomial ℤ) (p q t : ℕ) : ℕ :=
  let S := p.primeFactors ∪ q.primeFactors
  let C := liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree
  (t + 1) * (Nat.ceil (1 / C) + 1)

/-- **Effective Mahler–Ridout Theorem**:
Assuming `Alpoge.EffectiveRidout.Statement`, for any irreducible `f : Polynomial ℤ` of degree
`d ≥ 2`, real root `α`, `t : ℕ`, and coprime `p > q ≥ 1`, for all `n ≥ mahlerRidoutBound f p q t`
and all `m : ℤ`,
`(p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1)) < |α * ((p : ℝ) / q) ^ n - m|`. -/
theorem effective_mahler_ridout
    (hR : Alpoge.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : aeval α f = 0)
    (t : ℕ) (p q : ℕ) (hq : 1 ≤ q) (hpq : q < p) (hcop : Nat.Coprime p q) :
    ∀ n : ℕ, mahlerRidoutBound f p q t ≤ n → ∀ m : ℤ,
      (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1)) < |α * ((p : ℝ) / (q : ℝ)) ^ n - (m : ℝ)| := by
  have hf_ne : f ≠ 0 := by intro h0; simp [h0] at hf_deg
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hq_le_p : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpq.le
  have hpq_ge1 : (1 : ℝ) ≤ (p : ℝ) / (q : ℝ) := (one_le_div hq_pos).mpr hq_le_p
  set S : Finset ℕ := p.primeFactors ∪ q.primeFactors
  have hS : ∀ l ∈ S, l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with hp | hq_mem
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hq_mem
  set C : ℝ := liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree
  have hC_pos : 0 < C :=
    div_pos (liouvilleConst_pos f) (pow_pos (ridoutY0_pos f S t) _)
  have hC_le_cL : C ≤ liouvilleConst f := by
    apply div_le_self (liouvilleConst_pos f).le
    exact one_le_pow₀ (one_le_ridoutY0 hf_ne hS t)
  intro n hn m
  have hn_bound : (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1)) < C := by
    set k : ℕ := Nat.ceil (1 / C) + 1
    have hkn : (t + 1) * k ≤ n := hn
    have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hk_le_div : (k : ℝ) ≤ (n : ℝ) / ((t : ℝ) + 1) := by
      rw [le_div_iff₀ ht1_pos]
      exact_mod_cast (by simpa [mul_comm] using hkn : k * (t + 1) ≤ n)
    have hexp_le : -(n : ℝ) / ((t : ℝ) + 1) ≤ -(k : ℝ) := by
      have : -(n : ℝ) / ((t : ℝ) + 1) = -((n : ℝ) / ((t : ℝ) + 1)) := by ring
      linarith
    have hp_rpow_le : (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1)) ≤ (p : ℝ) ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 hexp_le
    have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2_le_p : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := by
      gcongr
      exact_mod_cast hp2
    have h1C_lt : 1 / C < (k : ℝ) := by
      have hceil : 1 / C ≤ (Nat.ceil (1 / C) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (1 / C) : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      linarith
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos _
    have hinv_lt : ((p : ℝ) ^ k)⁻¹ < C := by
      have h1 : 1 / C < (p : ℝ) ^ k := h1C_lt.trans (hk_lt_pow.trans_le h2_le_p)
      rw [div_lt_iff₀ hC_pos] at h1
      rw [inv_lt_iff_one_lt_mul₀ hpk_pos]
      linarith
    calc (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1))
        ≤ (p : ℝ) ^ (-(k : ℝ)) := hp_rpow_le
      _ = ((p : ℝ) ^ k)⁻¹ := by rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast]
      _ < C := hinv_lt
  by_cases hm0 : m = 0
  · subst hm0
    have hpow_ge1 : (1 : ℝ) ≤ ((p : ℝ) / (q : ℝ)) ^ n := one_le_pow₀ hpq_ge1
    have hcL_le : liouvilleConst f ≤ |α| := liouvilleConst_le_abs_root f hf_deg hf_irr α hα
    calc (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1))
        < C := hn_bound
      _ ≤ liouvilleConst f := hC_le_cL
      _ ≤ |α| := hcL_le
      _ ≤ |α| * ((p : ℝ) / (q : ℝ)) ^ n := le_mul_of_one_le_right (abs_nonneg _) hpow_ge1
      _ = |α * ((p : ℝ) / (q : ℝ)) ^ n - ((0 : ℤ) : ℝ)| := by
          simp [abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hp_pos.le hq_pos.le) _)]
  · set x : ℤ := m * (q : ℤ) ^ n
    set y : ℕ := p ^ n
    have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hx_ne : x ≠ 0 := mul_ne_zero hm0 (pow_ne_zero n hq_ne)
    have hy_pos : 0 < y := pow_pos (by omega) n
    have hrel : |α * ((p : ℝ) / (q : ℝ)) ^ n - (m : ℝ)| =
        ((p : ℝ) / (q : ℝ)) ^ n * |α - (x : ℝ) / (y : ℝ)| := by
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hq_neR : (q : ℝ) ≠ 0 := hq_pos.ne'
      have hmul : α * ((p : ℝ) / (q : ℝ)) ^ n - (m : ℝ) =
          ((p : ℝ) / (q : ℝ)) ^ n * (α - (x : ℝ) / (y : ℝ)) := by
        push_cast [x, y]
        rw [div_pow]
        field_simp [hp_ne, hq_neR]
      rw [hmul, abs_mul, abs_of_nonneg (pow_nonneg (div_nonneg hp_pos.le hq_pos.le) _)]
    have hdich := effective_ridout_noncoprime_or_small hR f hf_deg hf_irr α hα S hS t x hx_ne y hy_pos
    rcases hdich with ⟨_, hrid⟩ | ⟨_, hsmall⟩
    · set g : ℕ := Nat.gcd x.natAbs y
      set x' : ℤ := x / (g : ℤ)
      set y' : ℕ := y / g
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hy_pos
      have hgy : g ∣ y := Nat.gcd_dvd_right _ _
      have hy'_pos : 0 < y' := Nat.div_pos (Nat.le_of_dvd hy_pos hgy) hg_pos
      have hy'_dvd : y' ∣ p ^ n := Nat.div_dvd_of_dvd hgy
      have hy'_le : (y' : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast Nat.le_of_dvd hy_pos hy'_dvd
      have hy'_pf : y'.primeFactors ⊆ S := by
        intro l hl
        have hl_pf : l ∈ (p ^ n).primeFactors :=
          Nat.primeFactors_mono hy'_dvd hy_pos.ne' hl
        have hl_p : l ∈ p.primeFactors := by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp at hl_pf
          · rwa [Nat.primeFactors_pow p hn0] at hl_pf
        exact Finset.mem_union_left _ hl_p
      have hpadic_y' : ∏ l ∈ S, ((padicNorm l (y' : ℚ) : ℚ) : ℝ) = (y' : ℝ)⁻¹ := by
        rw [padicNorm_natCast_eq_inv_smoothPart hS hy'_pos,
          smoothPart_eq_self_of_subset hy'_pos.ne' hy'_pf]
      have hcop_gq : Nat.Coprime g (q ^ n) :=
        (hcop.pow n n).coprime_dvd_left hgy
      have hgx : (g : ℤ) ∣ m * (q : ℤ) ^ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hgm : (g : ℤ) ∣ m :=
        (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_gq)).dvd_of_dvd_mul_right hgx
      have hx'_eq : x' = (m / (g : ℤ)) * (q : ℤ) ^ n := by
        have hgZ_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        apply mul_left_cancel₀ hgZ_ne
        calc (g : ℤ) * x' = x := Int.mul_ediv_cancel' hgx
          _ = ((g : ℤ) * (m / (g : ℤ))) * (q : ℤ) ^ n := by rw [Int.mul_ediv_cancel' hgm]
          _ = (g : ℤ) * ((m / (g : ℤ)) * (q : ℤ) ^ n) := by ring
      have hpadic_x'_prod : ∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ) ≤
          ((q : ℝ) ^ n)⁻¹ := by
        have hfac : ∀ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ) ≤
            ((padicNorm l ((q ^ n : ℕ) : ℚ) : ℚ) : ℝ) := by
          intro l hl
          have : Fact l.Prime := ⟨hS l hl⟩
          have hcast : (x' : ℚ) = ((m / (g : ℤ) : ℤ) : ℚ) * ((q ^ n : ℕ) : ℚ) := by
            rw [hx'_eq]
            push_cast
            rfl
          rw [hcast, padicNorm.mul]
          push_cast
          simp only [← Nat.cast_pow]
          have hle1 : ((padicNorm l ((m / (g : ℤ) : ℤ) : ℚ) : ℚ) : ℝ) ≤ 1 := by
            exact_mod_cast padicNorm.of_int (m / (g : ℤ))
          have hnn : (0 : ℝ) ≤ ((padicNorm l ((q ^ n : ℕ) : ℚ) : ℚ) : ℝ) := by
            exact_mod_cast padicNorm.nonneg _
          calc ((padicNorm l ((m / (g : ℤ) : ℤ) : ℚ) : ℚ) : ℝ) *
                ((padicNorm l ((q ^ n : ℕ) : ℚ) : ℚ) : ℝ)
              ≤ 1 * ((padicNorm l ((q ^ n : ℕ) : ℚ) : ℚ) : ℝ) :=
                mul_le_mul_of_nonneg_right hle1 hnn
            _ = ((padicNorm l ((q ^ n : ℕ) : ℚ) : ℚ) : ℝ) := one_mul _
        calc ∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ)
            ≤ ∏ l ∈ S, ((padicNorm l ((q ^ n : ℕ) : ℚ) : ℚ) : ℝ) :=
              finset_prod_le_prod_nonneg S _ _
                (fun l _ => by exact_mod_cast padicNorm.nonneg _) hfac
          _ = (smoothPart S (q ^ n) : ℝ)⁻¹ :=
              padicNorm_natCast_eq_inv_smoothPart hS (pow_pos (by omega) n)
          _ = ((q ^ n : ℕ) : ℝ)⁻¹ := by
              have hq_pf : (q ^ n).primeFactors ⊆ S := by
                intro l hl
                rcases eq_or_ne n 0 with rfl | hn0
                · simp at hl
                · rw [Nat.primeFactors_pow q hn0] at hl
                  exact Finset.mem_union_right _ hl
              rw [smoothPart_eq_self_of_subset (pow_ne_zero n (by omega : q ≠ 0)) hq_pf]
          _ = ((q : ℝ) ^ n)⁻¹ := by push_cast; rfl
      have hprod_split : ∏ l ∈ S, ((padicNorm l (x' : ℚ) * padicNorm l (y' : ℚ) : ℚ) : ℝ) =
          (∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ)) *
            (∏ l ∈ S, ((padicNorm l (y' : ℚ) : ℚ) : ℝ)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro l _
        push_cast
        rfl
      have hy'_posR : (0 : ℝ) < (y' : ℝ) := by exact_mod_cast hy'_pos
      have hrid' : (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) <
          |α - (x : ℝ) / (y : ℝ)| * (((q : ℝ) ^ n)⁻¹ * (y' : ℝ)⁻¹) := by
        refine hrid.trans_le ?_
        rw [hprod_split, hpadic_y']
        gcongr
      have hstep : (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) <
          |α - (x : ℝ) / (y : ℝ)| * ((q : ℝ) ^ n)⁻¹ := by
        have hmul := mul_lt_mul_of_pos_right hrid' hy'_posR
        have hleft : (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ) =
            (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) := by
          calc (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ)
              = (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (y' : ℝ) ^ ((-2 - (1 / ((t : ℝ) + 1))) + 1) := by
                rw [← Real.rpow_add hy'_posR]
            _ = (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) := by ring_nf
        have hright : |α - (x : ℝ) / (y : ℝ)| * (((q : ℝ) ^ n)⁻¹ * (y' : ℝ)⁻¹) * (y' : ℝ) =
            |α - (x : ℝ) / (y : ℝ)| * ((q : ℝ) ^ n)⁻¹ := by
          field_simp [hy'_posR.ne']
        rwa [hleft, hright] at hmul
      have hstep2 : (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) * (p : ℝ) ^ n <
          |α * ((p : ℝ) / (q : ℝ)) ^ n - (m : ℝ)| := by
        have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos _
        have hmul := mul_lt_mul_of_pos_right hstep hpn_pos
        rw [hrel]
        have heq : |α - (x : ℝ) / (y : ℝ)| * ((q : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n =
            ((p : ℝ) / (q : ℝ)) ^ n * |α - (x : ℝ) / (y : ℝ)| := by
          rw [div_pow]
          ring
        rwa [heq] at hmul
      have hleft_ge : (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1)) ≤
          (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) * (p : ℝ) ^ n := by
        have hexp_neg : -1 - 1 / ((t : ℝ) + 1) ≤ 0 := by
          have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
          linarith
        have hy'_rpow : ((p : ℝ) ^ n) ^ (-1 - (1 / ((t : ℝ) + 1))) ≤
            (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) :=
          Real.rpow_le_rpow_of_nonpos hy'_posR hy'_le hexp_neg
        have hsimp : ((p : ℝ) ^ n) ^ (-1 - (1 / ((t : ℝ) + 1))) * (p : ℝ) ^ n =
            (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1)) := by
          rw [← Real.rpow_natCast (p : ℝ) n, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
          congr 1
          ring
        calc (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1))
            = ((p : ℝ) ^ n) ^ (-1 - (1 / ((t : ℝ) + 1))) * (p : ℝ) ^ n := hsimp.symm
          _ ≤ (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) * (p : ℝ) ^ n := by gcongr
      exact hleft_ge.trans_lt hstep2
    · have hpow_ge1 : (1 : ℝ) ≤ ((p : ℝ) / (q : ℝ)) ^ n := one_le_pow₀ hpq_ge1
      calc (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1))
          < C := hn_bound
        _ < |α - (x : ℝ) / (y : ℝ)| := hsmall
        _ ≤ ((p : ℝ) / (q : ℝ)) ^ n * |α - (x : ℝ) / (y : ℝ)| :=
            le_mul_of_one_le_left (abs_nonneg _) hpow_ge1
        _ = |α * ((p : ℝ) / (q : ℝ)) ^ n - (m : ℝ)| := hrel.symm

/-! ## Part 3: Effective Base-$b$ Block-Repetition (Stammering) Obstruction -/

/-- `IsBaseBExpansion b α a` means `a : ℕ → ℕ` are base-`b` digits (`a j < b`) with
`α = ⌊α⌋ + ∑' j : ℕ, (a j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))` (0-indexed: `a j` is the
`(j + 1)`-th fractional digit). -/
def IsBaseBExpansion (b : ℕ) (α : ℝ) (a : ℕ → ℕ) : Prop :=
  (∀ j, a j < b) ∧ α = (⌊α⌋ : ℝ) + ∑' j : ℕ, (a j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))

private lemma baseB_series_summable {b : ℕ} (hb : 2 ≤ b) {c : ℕ → ℕ} (hc : ∀ j, c j < b) :
    Summable fun j : ℕ => (c j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_nonneg : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbR
  have hgeom : Summable fun j : ℕ => ((b : ℝ)⁻¹) ^ j :=
    summable_geometric_of_lt_one hinv_nonneg hinv_lt
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hgeom
  · positivity
  · have hcj : (c j : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hc j).le
    have hpow : (b : ℝ) ^ (-(j + 1 : ℤ)) = (b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j := by
      have : -(j + 1 : ℤ) = -1 + -(j : ℤ) := by ring
      rw [this, zpow_add₀ (by positivity : (b : ℝ) ≠ 0), zpow_neg_one, zpow_neg, zpow_natCast,
        ← inv_pow]
    rw [hpow]
    calc (c j : ℝ) * ((b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j)
        ≤ (b : ℝ) * ((b : ℝ)⁻¹ * ((b : ℝ)⁻¹) ^ j) := by gcongr
      _ = ((b : ℝ)⁻¹) ^ j := by
          have hb0 : (b : ℝ) ≠ 0 := by positivity
          field_simp [hb0]

private lemma baseB_geom_tail_sum {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    ∑' n : ℕ, ((b : ℝ) - 1) * (b : ℝ) ^ (-(N + n + 1 : ℤ)) = (b : ℝ) ^ (-(N : ℤ)) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hinv_nonneg : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbR
  have hfactor : ∀ n : ℕ, ((b : ℝ) - 1) * (b : ℝ) ^ (-(N + n + 1 : ℤ)) =
      (((b : ℝ) - 1) * (b : ℝ) ^ (-(N + 1 : ℤ))) * ((b : ℝ)⁻¹) ^ n := by
    intro n
    have hexp : -(N + n + 1 : ℤ) = -(N + 1 : ℤ) + -(n : ℤ) := by ring
    rw [hexp, zpow_add₀ hb0, zpow_neg (b : ℝ) n, zpow_natCast, inv_pow]
    ring
  simp_rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one hinv_nonneg hinv_lt]
  have h1 : 1 - (b : ℝ)⁻¹ = ((b : ℝ) - 1) * (b : ℝ)⁻¹ := by field_simp [hb0]
  have hbsub0 : (b : ℝ) - 1 ≠ 0 := by linarith
  have hexpN : -(N + 1 : ℤ) = -(N : ℤ) + -1 := by ring
  rw [h1, hexpN, zpow_add₀ hb0, zpow_neg_one]
  field_simp [hb0, hbsub0]

/-- Rational approximation from a base-`b` block repetition of length `p ≥ 1` repeating `m ≥ 1`
times starting at position `k`:
with `y = b ^ k * (b ^ p - 1)`, there exists `x : ℤ` such that
`|α - (x : ℝ) / (y : ℝ)| ≤ (b : ℝ) ^ (-(k + m * p : ℤ))`. -/
lemma baseB_block_repetition_approx
    {b : ℕ} (hb : 2 ≤ b) {α : ℝ} {a : ℕ → ℕ} (ha : IsBaseBExpansion b α a)
    {k p m : ℕ} (hp : 1 ≤ p) (_hm : 1 ≤ m)
    (hrep : ∀ r < m, ∀ i < p, a (k + r * p + i) = a (k + i)) :
    ∃ x : ℤ,
      |α - (x : ℝ) / ((b ^ k * (b ^ p - 1) : ℕ) : ℝ)| ≤ (b : ℝ) ^ (-(k + m * p : ℤ)) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hbp_ge2 : 2 ≤ b ^ p := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp
  have hbp_pos : 0 < b ^ p - 1 := by omega
  let u : ℕ := ∑ j ∈ Finset.range k, a j * b ^ (k - 1 - j)
  let v : ℕ := ∑ i ∈ Finset.range p, a (k + i) * b ^ (p - 1 - i)
  let y : ℕ := b ^ k * (b ^ p - 1)
  let x : ℤ := ⌊α⌋ * (y : ℤ) + (u : ℤ) * ((b ^ p - 1 : ℕ) : ℤ) + (v : ℤ)
  refine ⟨x, ?_⟩
  let a' : ℕ → ℕ := fun j => if j < k then a j else a (k + (j - k) % p)
  have ha' : ∀ j, a' j < b := by
    intro j
    dsimp [a']
    split_ifs
    · exact ha.1 j
    · exact ha.1 _
  have hsum_a : Summable fun j : ℕ => (a j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) :=
    baseB_series_summable hb ha.1
  have hsum_a' : Summable fun j : ℕ => (a' j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) :=
    baseB_series_summable hb ha'
  have hu_eq : (u : ℝ) / (b : ℝ) ^ k =
      ∑ j ∈ Finset.range k, (a j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
    dsimp [u]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hsplit : (b : ℝ) ^ k = (b : ℝ) ^ (k - 1 - j) * (b : ℝ) ^ (j + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
    field_simp [hb0]
  have hv_eq : (v : ℝ) / (b : ℝ) ^ p =
      ∑ i ∈ Finset.range p, (a (k + i) : ℝ) * (b : ℝ) ^ (-(i + 1 : ℤ)) := by
    dsimp [v]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hip : i < p := Finset.mem_range.mp hi
    have hsplit : (b : ℝ) ^ p = (b : ℝ) ^ (p - 1 - i) * (b : ℝ) ^ (i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
    field_simp [hb0]
  let T : ℝ := ∑' n : ℕ, (a' (k + n) : ℝ) * (b : ℝ) ^ (-(n + 1 : ℤ))
  have hsum_T : Summable fun n : ℕ => (a' (k + n) : ℝ) * (b : ℝ) ^ (-(n + 1 : ℤ)) :=
    baseB_series_summable hb (fun n => ha' (k + n))
  have hT_split : T = (v : ℝ) / (b : ℝ) ^ p + (b : ℝ) ^ (-(p : ℤ)) * T := by
    have h := (hsum_T.sum_add_tsum_nat_add p).symm
    have hpref : ∑ i ∈ Finset.range p, (a' (k + i) : ℝ) * (b : ℝ) ^ (-(i + 1 : ℤ)) =
        (v : ℝ) / (b : ℝ) ^ p := by
      rw [hv_eq]
      apply Finset.sum_congr rfl
      intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      have ha'eq : a' (k + i) = a (k + i) := by
        dsimp [a']
        have hnot : ¬ k + i < k := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hip]
      rw [ha'eq]
    have htail : ∑' n : ℕ, (a' (k + (n + p)) : ℝ) * (b : ℝ) ^ (-((n + p : ℕ) + 1 : ℤ)) =
        (b : ℝ) ^ (-(p : ℤ)) * T := by
      have hterm : ∀ n : ℕ, (a' (k + (n + p)) : ℝ) * (b : ℝ) ^ (-((n + p : ℕ) + 1 : ℤ)) =
          (b : ℝ) ^ (-(p : ℤ)) * ((a' (k + n) : ℝ) * (b : ℝ) ^ (-(n + 1 : ℤ))) := by
        intro n
        have ha'per : a' (k + (n + p)) = a' (k + n) := by
          dsimp [a']
          have h1 : ¬ k + (n + p) < k := by omega
          have h2 : ¬ k + n < k := by omega
          simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left, Nat.add_mod_right]
        have hexp : -((n + p : ℕ) + 1 : ℤ) = -(p : ℤ) + -(n + 1 : ℤ) := by push_cast; ring
        rw [ha'per, hexp, zpow_add₀ hb0]
        ring
      simp_rw [hterm, tsum_mul_left]
      rfl
    change T = (∑ i ∈ Finset.range p, (a' (k + i) : ℝ) * (b : ℝ) ^ (-(i + 1 : ℤ))) +
      ∑' n : ℕ, (a' (k + (n + p)) : ℝ) * (b : ℝ) ^ (-((n + p : ℕ) + 1 : ℤ)) at h
    rw [hpref, htail] at h
    exact h
  have hT_eq : T = (v : ℝ) / ((b : ℝ) ^ p - 1) := by
    have hbp_ne : (b : ℝ) ^ p ≠ 0 := pow_ne_zero p hb0
    have hbp1_ne : (b : ℝ) ^ p - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (b : ℝ) ^ p := by exact_mod_cast hbp_ge2
      linarith
    have hmul := congrArg (fun z => (b : ℝ) ^ p * z) hT_split
    have hbp_zpow : (b : ℝ) ^ p * (b : ℝ) ^ (-(p : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ hbp_ne]
    have hlin : (b : ℝ) ^ p * T = (v : ℝ) + T := by
      calc (b : ℝ) ^ p * T
          = (b : ℝ) ^ p * ((v : ℝ) / (b : ℝ) ^ p + (b : ℝ) ^ (-(p : ℤ)) * T) := hmul
        _ = (b : ℝ) ^ p * ((v : ℝ) / (b : ℝ) ^ p) +
              ((b : ℝ) ^ p * (b : ℝ) ^ (-(p : ℤ))) * T := by ring
        _ = (v : ℝ) + T := by rw [mul_div_cancel₀ _ hbp_ne, hbp_zpow, one_mul]
    have hfac : T * ((b : ℝ) ^ p - 1) = (v : ℝ) := by linarith
    exact eq_div_of_mul_eq hbp1_ne hfac
  have hxy_eq : (x : ℝ) / (y : ℝ) =
      (⌊α⌋ : ℝ) + ∑' j : ℕ, (a' j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
    have hy_split : (y : ℝ) = (b : ℝ) ^ k * ((b : ℝ) ^ p - 1) := by
      dsimp [y]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ b ^ p), Nat.cast_pow, Nat.cast_one]
    have hbk_ne : (b : ℝ) ^ k ≠ 0 := pow_ne_zero k hb0
    have hbp1_ne : (b : ℝ) ^ p - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (b : ℝ) ^ p := by exact_mod_cast hbp_ge2
      linarith
    have hy_ne : (y : ℝ) ≠ 0 := by rw [hy_split]; exact mul_ne_zero hbk_ne hbp1_ne
    have hrat_eq : (x : ℝ) / (y : ℝ) =
        (⌊α⌋ : ℝ) + (u : ℝ) / (b : ℝ) ^ k + (v : ℝ) / ((b : ℝ) ^ k * ((b : ℝ) ^ p - 1)) := by
      dsimp [x]
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ b ^ p), Nat.cast_pow, Nat.cast_one, ← hy_split]
      rw [hy_split] at *
      field_simp [hbk_ne, hbp1_ne]
    have htsum_split : ∑' j : ℕ, (a' j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) =
        (u : ℝ) / (b : ℝ) ^ k + (v : ℝ) / ((b : ℝ) ^ k * ((b : ℝ) ^ p - 1)) := by
      rw [← hsum_a'.sum_add_tsum_nat_add k]
      have hpref : ∑ j ∈ Finset.range k, (a' j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) =
          (u : ℝ) / (b : ℝ) ^ k := by
        rw [hu_eq]
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        simp [a', hjk]
      have htail : ∑' n : ℕ, (a' (k + n) : ℝ) * (b : ℝ) ^ (-((k + n : ℕ) + 1 : ℤ)) =
          (v : ℝ) / ((b : ℝ) ^ k * ((b : ℝ) ^ p - 1)) := by
        have hterm : ∀ n : ℕ, (a' (k + n) : ℝ) * (b : ℝ) ^ (-((k + n : ℕ) + 1 : ℤ)) =
            ((b : ℝ) ^ k)⁻¹ * ((a' (k + n) : ℝ) * (b : ℝ) ^ (-(n + 1 : ℤ))) := by
          intro n
          have hexp : -((k + n : ℕ) + 1 : ℤ) = -(k : ℤ) + -(n + 1 : ℤ) := by push_cast; ring
          rw [hexp, zpow_add₀ hb0, zpow_neg, zpow_natCast]
          ring
        simp_rw [hterm, tsum_mul_left]
        change ((b : ℝ) ^ k)⁻¹ * T = (v : ℝ) / ((b : ℝ) ^ k * ((b : ℝ) ^ p - 1))
        rw [hT_eq]
        field_simp [hbk_ne, hbp1_ne]
      simp_rw [Nat.add_comm _ k]
      rw [hpref, htail]
    rw [hrat_eq, htsum_split]
    ring
  have hagree : ∀ j < k + m * p, a' j = a j := by
    intro j hj
    dsimp [a']
    split_ifs with hjk
    · rfl
    · have hge : k ≤ j := Nat.le_of_not_lt hjk
      have hsub_lt : j - k < m * p := by omega
      let r := (j - k) / p
      let i := (j - k) % p
      have hr_lt : r < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hi_lt : i < p := Nat.mod_lt _ hp
      have hdecomp : j = k + r * p + i := by
        have hdiv : r * p + i = j - k := by
          rw [mul_comm]
          exact Nat.div_add_mod (j - k) p
        omega
      calc a (k + (j - k) % p) = a (k + i) := rfl
        _ = a (k + r * p + i) := (hrep r hr_lt i hi_lt).symm
        _ = a j := by rw [← hdecomp]
  have hdiff_eq : α - (x : ℝ) / (y : ℝ) =
      ∑' n : ℕ, ((a (k + m * p + n) : ℝ) - (a' (k + m * p + n) : ℝ)) *
        (b : ℝ) ^ (-(k + m * p + n + 1 : ℤ)) := by
    rw [ha.2, hxy_eq]
    have hsub1 : ((⌊α⌋ : ℝ) + ∑' j : ℕ, (a j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) -
        ((⌊α⌋ : ℝ) + ∑' j : ℕ, (a' j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) =
        (∑' j : ℕ, (a j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) -
          (∑' j : ℕ, (a' j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ))) := by ring
    rw [hsub1, ← hsum_a.sum_add_tsum_nat_add (k + m * p),
      ← hsum_a'.sum_add_tsum_nat_add (k + m * p)]
    have hpref_eq : ∑ j ∈ Finset.range (k + m * p), (a j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) =
        ∑ j ∈ Finset.range (k + m * p), (a' j : ℝ) * (b : ℝ) ^ (-(j + 1 : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hagree j (Finset.mem_range.mp hj)]
    rw [hpref_eq]
    have hcancel : ∀ A B C : ℝ, (A + B) - (A + C) = B - C := fun A B C => by ring
    rw [hcancel]
    have hsum_tail_a : Summable fun n : ℕ =>
        (a (k + m * p + n) : ℝ) * (b : ℝ) ^ (-((k + m * p + n : ℕ) + 1 : ℤ)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff (k + m * p)).mpr hsum_a
    have hsum_tail_a' : Summable fun n : ℕ =>
        (a' (k + m * p + n) : ℝ) * (b : ℝ) ^ (-((k + m * p + n : ℕ) + 1 : ℤ)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff (k + m * p)).mpr hsum_a'
    have hcomm_a : (∑' n : ℕ, (a (n + (k + m * p)) : ℝ) *
        (b : ℝ) ^ (-((n + (k + m * p) : ℕ) + 1 : ℤ))) =
        ∑' n : ℕ, (a (k + m * p + n) : ℝ) * (b : ℝ) ^ (-((k + m * p + n : ℕ) + 1 : ℤ)) := by
      apply tsum_congr; intro n; simp [Nat.add_comm]
    have hcomm_a' : (∑' n : ℕ, (a' (n + (k + m * p)) : ℝ) *
        (b : ℝ) ^ (-((n + (k + m * p) : ℕ) + 1 : ℤ))) =
        ∑' n : ℕ, (a' (k + m * p + n) : ℝ) * (b : ℝ) ^ (-((k + m * p + n : ℕ) + 1 : ℤ)) := by
      apply tsum_congr; intro n; simp [Nat.add_comm]
    rw [hcomm_a, hcomm_a', ← hsum_tail_a.tsum_sub hsum_tail_a']
    apply tsum_congr
    intro n
    have hexp : (-((k + m * p + n : ℕ) + 1 : ℤ)) = -(k + m * p + n + 1 : ℤ) := by push_cast; ring
    rw [hexp]
    ring
  rw [hdiff_eq]
  have hsum_abs_bound : Summable fun n : ℕ => ((b : ℝ) - 1) * (b : ℝ) ^ (-(k + m * p + n + 1 : ℤ)) := by
    have hterm : ∀ n : ℕ, ((b : ℝ) - 1) * (b : ℝ) ^ (-(k + m * p + n + 1 : ℤ)) =
        (((b : ℝ) - 1) * (b : ℝ) ^ (-(k + m * p + 1 : ℤ))) * ((b : ℝ)⁻¹) ^ n := by
      intro n
      have hexp : -(k + m * p + n + 1 : ℤ) = -(k + m * p + 1 : ℤ) + -(n : ℤ) := by ring
      rw [hexp, zpow_add₀ hb0, zpow_neg (b : ℝ) n, zpow_natCast, inv_pow]
      ring
    simp_rw [hterm]
    exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)).mul_left _
  have hsum_diff : Summable fun n : ℕ =>
      ((a (k + m * p + n) : ℝ) - (a' (k + m * p + n) : ℝ)) *
        (b : ℝ) ^ (-(k + m * p + n + 1 : ℤ)) := by
    refine Summable.of_norm_bounded hsum_abs_bound fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zpow_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ)) _)]
    have hdiff_le : |(a (k + m * p + n) : ℝ) - (a' (k + m * p + n) : ℝ)| ≤ (b : ℝ) - 1 := by
      have h1 : (a (k + m * p + n) : ℝ) ≤ (b : ℝ) - 1 := by
        have hlt : (a (k + m * p + n) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast ha.1 _
        linarith
      have h2 : (a' (k + m * p + n) : ℝ) ≤ (b : ℝ) - 1 := by
        have hlt : (a' (k + m * p + n) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast ha' _
        linarith
      have h1_nn : 0 ≤ (a (k + m * p + n) : ℝ) := Nat.cast_nonneg _
      have h2_nn : 0 ≤ (a' (k + m * p + n) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    gcongr
  calc |∑' n : ℕ, ((a (k + m * p + n) : ℝ) - (a' (k + m * p + n) : ℝ)) *
        (b : ℝ) ^ (-(k + m * p + n + 1 : ℤ))|
      ≤ ∑' n : ℕ, |((a (k + m * p + n) : ℝ) - (a' (k + m * p + n) : ℝ)) *
          (b : ℝ) ^ (-(k + m * p + n + 1 : ℤ))| :=
        by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff.norm
    _ ≤ ∑' n : ℕ, ((b : ℝ) - 1) * (b : ℝ) ^ (-(k + m * p + n + 1 : ℤ)) := by
        apply hsum_diff.abs.tsum_le_tsum _ hsum_abs_bound
        intro n
        rw [abs_mul, abs_of_nonneg (zpow_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ)) _)]
        have h1 : (a (k + m * p + n) : ℝ) ≤ (b : ℝ) - 1 := by
          have hlt : (a (k + m * p + n) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast ha.1 _
          linarith
        have h2 : (a' (k + m * p + n) : ℝ) ≤ (b : ℝ) - 1 := by
          have hlt : (a' (k + m * p + n) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast ha' _
          linarith
        have h1_nn : 0 ≤ (a (k + m * p + n) : ℝ) := Nat.cast_nonneg _
        have h2_nn : 0 ≤ (a' (k + m * p + n) : ℝ) := Nat.cast_nonneg _
        have hdiff_le : |(a (k + m * p + n) : ℝ) - (a' (k + m * p + n) : ℝ)| ≤ (b : ℝ) - 1 := by
          rw [abs_le]; constructor <;> linarith
        gcongr
    _ = (b : ℝ) ^ (-(k + m * p : ℤ)) := baseB_geom_tail_sum hb (k + m * p)

/-- Explicit cutoff `K₀` for the effective base-`b` block-repetition obstruction,
depending ONLY on `f, b, t`. -/
def blockRepetitionCutoff (f : Polynomial ℤ) (b t : ℕ) : ℕ :=
  let S := b.primeFactors
  let C := liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree
  Nat.ceil (1 / C) + 1

private lemma baseB_inv_pow_lt_of_cutoff {b : ℕ} (hb : 2 ≤ b) {C : ℝ} (hC : 0 < C)
    {N : ℕ} (hN : Nat.ceil (1 / C) + 1 ≤ N) :
    (b : ℝ) ^ (-(N : ℤ)) < C := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have h2_le_b : (2 : ℝ) ^ N ≤ (b : ℝ) ^ N := by
    gcongr
    exact_mod_cast hb
  have hN_lt_pow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have h1C_lt : 1 / C < (N : ℝ) := by
    have h1 : 1 / C ≤ (Nat.ceil (1 / C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / C) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h1C_lt_pow : 1 / C < (b : ℝ) ^ N := h1C_lt.trans (hN_lt_pow.trans_le h2_le_b)
  have hbN_pos : (0 : ℝ) < (b : ℝ) ^ N := pow_pos hb_pos _
  rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_lt_iff₀ hbN_pos]
  rw [div_lt_iff₀ hC] at h1C_lt_pow
  linarith

/-- **Effective Base-$b$ Block-Repetition (Stammering) Obstruction**:
Making Adamczewski–Bugeaud–Luca (2004) effective: for any `b ≥ 2`, `t : ℕ`, irreducible
`f : Polynomial ℤ` of degree `≥ 2`, and real root `α` with base-`b` expansion `a`, any block
of length `p ≥ 1` starting at position `k ≥ blockRepetitionCutoff f b t` that repeats `m ≥ 1`
consecutive times satisfies
`((m * p : ℕ) : ℝ) < (2 + 1 / ((t : ℝ) + 1)) * p + (1 / ((t : ℝ) + 1)) * k`. -/
theorem effective_block_repetition_obstruction
    (hR : Alpoge.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : aeval α f = 0)
    (b : ℕ) (hb : 2 ≤ b) (a : ℕ → ℕ) (ha : IsBaseBExpansion b α a)
    (t : ℕ) :
    ∀ k : ℕ, blockRepetitionCutoff f b t ≤ k →
      ∀ p m : ℕ, 1 ≤ p → 1 ≤ m →
        (∀ r < m, ∀ i < p, a (k + r * p + i) = a (k + i)) →
        ((m * p : ℕ) : ℝ) < (2 + 1 / ((t : ℝ) + 1)) * (p : ℝ) + (1 / ((t : ℝ) + 1)) * (k : ℝ) := by
  have hf_ne : f ≠ 0 := by intro h0; simp [h0] at hf_deg
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  set S : Finset ℕ := b.primeFactors
  have hS : ∀ l ∈ S, l.Prime := fun l hl => Nat.prime_of_mem_primeFactors hl
  set C : ℝ := liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree
  have hC_pos : 0 < C := div_pos (liouvilleConst_pos f) (pow_pos (ridoutY0_pos f S t) _)
  have hC_le_cL : C ≤ liouvilleConst f := by
    apply div_le_self (liouvilleConst_pos f).le
    exact one_le_pow₀ (one_le_ridoutY0 hf_ne hS t)
  intro k hk p m hp hm hrep
  have hkmp : blockRepetitionCutoff f b t ≤ k + m * p := hk.trans (Nat.le_add_right k _)
  have hsmall_b : (b : ℝ) ^ (-(k + m * p : ℤ)) < C :=
    baseB_inv_pow_lt_of_cutoff hb hC_pos hkmp
  obtain ⟨x, happrox⟩ := baseB_block_repetition_approx hb ha hp hm hrep
  set y : ℕ := b ^ k * (b ^ p - 1)
  have hbp_ge2 : 2 ≤ b ^ p := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ p := Nat.pow_le_pow_right (by omega) hp
  have hy_pos : 0 < y := Nat.mul_pos (pow_pos (by omega) k) (by omega)
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, Int.cast_zero, zero_div, sub_zero] at happrox
    have hcL_le : liouvilleConst f ≤ |α| := liouvilleConst_le_abs_root f hf_deg hf_irr α hα
    linarith [hsmall_b, hC_le_cL, hcL_le, happrox]
  have hdich := effective_ridout_noncoprime_or_small hR f hf_deg hf_irr α hα S hS t x hx_ne y hy_pos
  rcases hdich with ⟨_, hrid⟩ | ⟨_, hsmall⟩
  · set g : ℕ := Nat.gcd x.natAbs y
    set x' : ℤ := x / (g : ℤ)
    set y' : ℕ := y / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hy_pos
    have hgy : g ∣ y := Nat.gcd_dvd_right _ _
    have hy'_pos : 0 < y' := Nat.div_pos (Nat.le_of_dvd hy_pos hgy) hg_pos
    have hy'_posR : (0 : ℝ) < (y' : ℝ) := by exact_mod_cast hy'_pos
    have hy'_dvd : y' ∣ y := Nat.div_dvd_of_dvd hgy
    have hy'_lt_bkp : (y' : ℝ) < (b : ℝ) ^ (k + p) := by
      have hy_lt : y < b ^ (k + p) := by
        dsimp [y]
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (pow_pos (by omega) p) Nat.one_pos)
          (pow_pos (by omega) k)
      have hy'_le : y' ≤ y := Nat.le_of_dvd hy_pos hy'_dvd
      exact_mod_cast hy'_le.trans_lt hy_lt
    have hcop_y'_b : Nat.Coprime (coprimePart S y') (b ^ k) := by
      apply Nat.Coprime.pow_right k
      refine Nat.coprime_of_dvd ?_
      intro q hq_prime hq_dvd1 hq_dvd2
      have hq_mem : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd2, (by omega : b ≠ 0)⟩
      exact prime_dvd_coprimePart_not_mem hq_prime hq_dvd1 hq_mem
    have hcopPart_dvd_bp1 : coprimePart S y' ∣ b ^ p - 1 := by
      have hdvd_y : coprimePart S y' ∣ b ^ k * (b ^ p - 1) :=
        (coprimePart_dvd S hy'_pos.ne').trans hy'_dvd
      exact hcop_y'_b.dvd_of_dvd_mul_left hdvd_y
    have hcopPart_lt_bp : (coprimePart S y' : ℝ) < (b : ℝ) ^ p := by
      have hle : coprimePart S y' ≤ b ^ p - 1 := Nat.le_of_dvd (by omega) hcopPart_dvd_bp1
      have hlt : b ^ p - 1 < b ^ p := Nat.sub_lt (pow_pos (by omega) p) Nat.one_pos
      exact_mod_cast hle.trans_lt hlt
    have hprod_split : ∏ l ∈ S, ((padicNorm l (x' : ℚ) * padicNorm l (y' : ℚ) : ℚ) : ℝ) =
        (∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ)) *
          (∏ l ∈ S, ((padicNorm l (y' : ℚ) : ℚ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro l _
      push_cast
      rfl
    have hpadic_x' : ∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ) ≤ 1 :=
      prod_padicNorm_int_le_one hS x'
    have hpadic_y' : ∏ l ∈ S, ((padicNorm l (y' : ℚ) : ℚ) : ℝ) =
        (coprimePart S y' : ℝ) / (y' : ℝ) := by
      rw [padicNorm_natCast_eq_inv_smoothPart hS hy'_pos]
      have hmul : (smoothPart S y' : ℝ) * (coprimePart S y' : ℝ) = (y' : ℝ) := by
        exact_mod_cast smoothPart_mul_coprimePart S hy'_pos.ne'
      have hs_ne : (smoothPart S y' : ℝ) ≠ 0 := by
        exact_mod_cast (smoothPart_pos S y').ne'
      have hcop_ne : (coprimePart S y' : ℝ) ≠ 0 := by
        exact_mod_cast (coprimePart_pos S y').ne'
      rw [← hmul]
      field_simp [hs_ne, hcop_ne]
    have hrid1 : (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) <
        |α - (x : ℝ) / (y : ℝ)| * ((coprimePart S y' : ℝ) / (y' : ℝ)) := by
      refine hrid.trans_le ?_
      rw [hprod_split, hpadic_y']
      have hnonneg : 0 ≤ (coprimePart S y' : ℝ) / (y' : ℝ) := by positivity
      calc |α - (x : ℝ) / (y : ℝ)| *
            ((∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ)) * ((coprimePart S y' : ℝ) / (y' : ℝ)))
          ≤ |α - (x : ℝ) / (y : ℝ)| * (1 * ((coprimePart S y' : ℝ) / (y' : ℝ))) := by gcongr
        _ = |α - (x : ℝ) / (y : ℝ)| * ((coprimePart S y' : ℝ) / (y' : ℝ)) := by rw [one_mul]
    have hrid2 : (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) * (coprimePart S y' : ℝ)⁻¹ <
        |α - (x : ℝ) / (y : ℝ)| := by
      have hcop_pos : (0 : ℝ) < (coprimePart S y' : ℝ) := by exact_mod_cast coprimePart_pos S y'
      have hmul := mul_lt_mul_of_pos_right hrid1 (div_pos hy'_posR hcop_pos)
      have hleft : (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * ((y' : ℝ) / (coprimePart S y' : ℝ)) =
          (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) * (coprimePart S y' : ℝ)⁻¹ := by
        have hy1 : (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ) =
            (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) := by
          calc (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ)
              = (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (y' : ℝ) ^ ((-2 - (1 / ((t : ℝ) + 1))) + 1) := by
                rw [← Real.rpow_add hy'_posR]
            _ = (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) := by ring_nf
        calc (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * ((y' : ℝ) / (coprimePart S y' : ℝ))
            = ((y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ)) * (coprimePart S y' : ℝ)⁻¹ := by
              ring
          _ = (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) * (coprimePart S y' : ℝ)⁻¹ := by rw [hy1]
      have hright : |α - (x : ℝ) / (y : ℝ)| * ((coprimePart S y' : ℝ) / (y' : ℝ)) *
          ((y' : ℝ) / (coprimePart S y' : ℝ)) = |α - (x : ℝ) / (y : ℝ)| := by
        field_simp [hy'_posR.ne', hcop_pos.ne']
      rwa [hleft, hright] at hmul
    have hcop_pos : (0 : ℝ) < (coprimePart S y' : ℝ) := by exact_mod_cast coprimePart_pos S y'
    have hlow_rpow : ((b : ℝ) ^ (k + p)) ^ (-1 - (1 / ((t : ℝ) + 1))) * ((b : ℝ) ^ p)⁻¹ <
        (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) * (coprimePart S y' : ℝ)⁻¹ := by
      have hexp_neg : -1 - 1 / ((t : ℝ) + 1) ≤ 0 := by
        have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
        linarith
      have h1 : ((b : ℝ) ^ (k + p)) ^ (-1 - (1 / ((t : ℝ) + 1))) ≤
          (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) :=
        Real.rpow_le_rpow_of_nonpos hy'_posR hy'_lt_bkp.le hexp_neg
      have h2 : ((b : ℝ) ^ p)⁻¹ < (coprimePart S y' : ℝ)⁻¹ :=
        (inv_lt_inv₀ (pow_pos hb_pos p) hcop_pos).mpr hcopPart_lt_bp
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2
        (inv_nonneg.mpr (pow_nonneg hb_pos.le p)) (Real.rpow_pos_of_pos hy'_posR _)
    have hpow_cmp : (b : ℝ) ^ (-(((k + p : ℕ) : ℝ) * (1 + 1 / ((t : ℝ) + 1)) + (p : ℝ))) <
        (b : ℝ) ^ (-(k + m * p : ℤ)) := by
      have hleft_eq : ((b : ℝ) ^ (k + p)) ^ (-1 - (1 / ((t : ℝ) + 1))) * ((b : ℝ) ^ p)⁻¹ =
          (b : ℝ) ^ (-(((k + p : ℕ) : ℝ) * (1 + 1 / ((t : ℝ) + 1)) + (p : ℝ))) := by
        rw [← Real.rpow_natCast (b : ℝ) (k + p), ← Real.rpow_mul hb_pos.le,
          ← Real.rpow_natCast (b : ℝ) p, ← Real.rpow_neg (by positivity),
          ← Real.rpow_add hb_pos]
        congr 1
        ring
      rw [← hleft_eq]
      exact hlow_rpow.trans (hrid2.trans_le happrox)
    rw [← Real.rpow_intCast (b : ℝ) (-(k + m * p : ℤ))] at hpow_cmp
    have hexp_lt := (Real.rpow_lt_rpow_left_iff hbR).mp hpow_cmp
    have hexp_cast : ((-(k + m * p : ℤ) : ℤ) : ℝ) = -((k : ℝ) + ((m * p : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hexp_cast] at hexp_lt
    push_cast at hexp_lt
    rw [← Nat.cast_mul] at hexp_lt
    linarith
  · exfalso
    exact absurd (hsmall.trans_le happrox) (not_lt.mpr hsmall_b.le)

/-! ## Part 4: Effective Constant-Digit Run Bound -/

/-- Explicit cutoff `K₁` for the effective base-`b` constant-digit run bound,
depending ONLY on `f, b, t`. -/
def constantDigitRunCutoff (f : Polynomial ℤ) (b t : ℕ) : ℕ :=
  let S := b.primeFactors ∪ (b - 1).primeFactors
  let C := liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree
  Nat.ceil (1 / C) + 1

/-- **Effective Constant-Digit Run Bound**:
Including `(b - 1).primeFactors` in `S`, any run of `L` identical digits `a (k + i) = c`
(`∀ i < L`) starting at position `k ≥ constantDigitRunCutoff f b t` satisfies
`(L : ℝ) < (1 / ((t : ℝ) + 1)) * k + 3`. -/
theorem effective_constant_digit_run_bound
    (hR : Alpoge.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : aeval α f = 0)
    (b : ℕ) (hb : 2 ≤ b) (a : ℕ → ℕ) (ha : IsBaseBExpansion b α a)
    (t : ℕ) :
    ∀ k L c : ℕ, constantDigitRunCutoff f b t ≤ k →
      (∀ i < L, a (k + i) = c) →
      (L : ℝ) < (1 / ((t : ℝ) + 1)) * (k : ℝ) + 3 := by
  have hf_ne : f ≠ 0 := by intro h0; simp [h0] at hf_deg
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  set S : Finset ℕ := b.primeFactors ∪ (b - 1).primeFactors
  have hS : ∀ l ∈ S, l.Prime := by
    intro l hl
    rcases Finset.mem_union.mp hl with hb_mem | hb1_mem
    · exact Nat.prime_of_mem_primeFactors hb_mem
    · exact Nat.prime_of_mem_primeFactors hb1_mem
  set C : ℝ := liouvilleConst f / (ridoutY0 f S t) ^ f.natDegree
  have hC_pos : 0 < C := div_pos (liouvilleConst_pos f) (pow_pos (ridoutY0_pos f S t) _)
  have hC_le_cL : C ≤ liouvilleConst f := by
    apply div_le_self (liouvilleConst_pos f).le
    exact one_le_pow₀ (one_le_ridoutY0 hf_ne hS t)
  intro k L c hk hrun
  by_cases hL0 : L = 0
  · subst hL0
    have hnonneg : 0 ≤ (1 / ((t : ℝ) + 1)) * (k : ℝ) := by positivity
    linarith
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero hL0
  have hrep : ∀ r < L, ∀ i < 1, a (k + r * 1 + i) = a (k + i) := by
    intro r hr i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    have h0 := hrun 0 hL_pos
    simp only [add_zero] at h0
    simp only [mul_one, add_zero, hrun r hr, h0]
  have hkL : constantDigitRunCutoff f b t ≤ k + L * 1 := hk.trans (Nat.le_add_right k _)
  have hsmall_b : (b : ℝ) ^ (-(k + L * 1 : ℤ)) < C :=
    baseB_inv_pow_lt_of_cutoff hb hC_pos hkL
  obtain ⟨x, happrox⟩ := baseB_block_repetition_approx hb ha le_rfl hL_pos hrep
  set y : ℕ := b ^ k * (b ^ 1 - 1)
  have hy_eq : y = b ^ k * (b - 1) := by simp [y]
  have hy_pos : 0 < y := by
    rw [hy_eq]
    exact Nat.mul_pos (pow_pos (by omega) k) (by omega)
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, Int.cast_zero, zero_div, sub_zero] at happrox
    simp only [Nat.cast_one, mul_one] at happrox
    simp only [mul_one] at hsmall_b
    have hcL_le : liouvilleConst f ≤ |α| := liouvilleConst_le_abs_root f hf_deg hf_irr α hα
    linarith [hsmall_b, hC_le_cL, hcL_le, happrox]
  have hdich := effective_ridout_noncoprime_or_small hR f hf_deg hf_irr α hα S hS t x hx_ne y hy_pos
  rcases hdich with ⟨_, hrid⟩ | ⟨_, hsmall⟩
  · set g : ℕ := Nat.gcd x.natAbs y
    set x' : ℤ := x / (g : ℤ)
    set y' : ℕ := y / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hy_pos
    have hgy : g ∣ y := Nat.gcd_dvd_right _ _
    have hy'_pos : 0 < y' := Nat.div_pos (Nat.le_of_dvd hy_pos hgy) hg_pos
    have hy'_posR : (0 : ℝ) < (y' : ℝ) := by exact_mod_cast hy'_pos
    have hy'_dvd : y' ∣ y := Nat.div_dvd_of_dvd hgy
    have hy'_pf : y'.primeFactors ⊆ S := by
      have hy_pf : y.primeFactors ⊆ S := by
        rw [hy_eq]
        intro l hl
        have hl_mul := Nat.primeFactors_mul (pow_ne_zero k (by omega : b ≠ 0))
          (by omega : b - 1 ≠ 0)
        rw [hl_mul] at hl
        rcases Finset.mem_union.mp hl with hbk | hb1
        · rcases eq_or_ne k 0 with rfl | hk0
          · simp at hbk
          · rw [Nat.primeFactors_pow b hk0] at hbk
            exact Finset.mem_union_left _ hbk
        · exact Finset.mem_union_right _ hb1
      exact (Nat.primeFactors_mono hy'_dvd hy_pos.ne').trans hy_pf
    have hpadic_y' : ∏ l ∈ S, ((padicNorm l (y' : ℚ) : ℚ) : ℝ) = (y' : ℝ)⁻¹ := by
      rw [padicNorm_natCast_eq_inv_smoothPart hS hy'_pos,
        smoothPart_eq_self_of_subset hy'_pos.ne' hy'_pf]
    have hprod_split : ∏ l ∈ S, ((padicNorm l (x' : ℚ) * padicNorm l (y' : ℚ) : ℚ) : ℝ) =
        (∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ)) *
          (∏ l ∈ S, ((padicNorm l (y' : ℚ) : ℚ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro l _
      push_cast
      rfl
    have hpadic_x' : ∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ) ≤ 1 :=
      prod_padicNorm_int_le_one hS x'
    have hrid1 : (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) <
        |α - (x : ℝ) / (y : ℝ)| * (y' : ℝ)⁻¹ := by
      refine hrid.trans_le ?_
      rw [hprod_split, hpadic_y']
      have hnonneg : 0 ≤ (y' : ℝ)⁻¹ := by positivity
      calc |α - (x : ℝ) / (y : ℝ)| *
            ((∏ l ∈ S, ((padicNorm l (x' : ℚ) : ℚ) : ℝ)) * (y' : ℝ)⁻¹)
          ≤ |α - (x : ℝ) / (y : ℝ)| * (1 * (y' : ℝ)⁻¹) := by gcongr
        _ = |α - (x : ℝ) / (y : ℝ)| * (y' : ℝ)⁻¹ := by rw [one_mul]
    have hrid2 : (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) < |α - (x : ℝ) / (y : ℝ)| := by
      have hmul := mul_lt_mul_of_pos_right hrid1 hy'_posR
      have hleft : (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ) =
          (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) := by
        calc (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ)
            = (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) * (y' : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (y' : ℝ) ^ ((-2 - (1 / ((t : ℝ) + 1))) + 1) := by
              rw [← Real.rpow_add hy'_posR]
          _ = (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) := by ring_nf
      have hright : |α - (x : ℝ) / (y : ℝ)| * (y' : ℝ)⁻¹ * (y' : ℝ) =
          |α - (x : ℝ) / (y : ℝ)| := by
        field_simp [hy'_posR.ne']
      rwa [hleft, hright] at hmul
    have hy'_lt_bk1 : (y' : ℝ) < (b : ℝ) ^ (k + 1) := by
      have hy_lt : y < b ^ (k + 1) := by
        rw [hy_eq, pow_succ]
        exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega : 0 < b) Nat.one_pos)
          (pow_pos (by omega) k)
      have hy'_le : y' ≤ y := Nat.le_of_dvd hy_pos hy'_dvd
      exact_mod_cast hy'_le.trans_lt hy_lt
    have hexp_neg : -1 - 1 / ((t : ℝ) + 1) < 0 := by
      have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
      linarith
    have hlow_rpow : ((b : ℝ) ^ (k + 1)) ^ (-1 - (1 / ((t : ℝ) + 1))) <
        (y' : ℝ) ^ (-1 - (1 / ((t : ℝ) + 1))) :=
      Real.rpow_lt_rpow_of_neg hy'_posR hy'_lt_bk1 hexp_neg
    have hpow_cmp : (b : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (1 + 1 / ((t : ℝ) + 1)))) <
        (b : ℝ) ^ (-(k + L * 1 : ℤ)) := by
      have hleft_eq : ((b : ℝ) ^ (k + 1)) ^ (-1 - (1 / ((t : ℝ) + 1))) =
          (b : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * (1 + 1 / ((t : ℝ) + 1)))) := by
        rw [← Real.rpow_natCast (b : ℝ) (k + 1), ← Real.rpow_mul hb_pos.le]
        congr 1
        ring
      rw [← hleft_eq]
      exact hlow_rpow.trans (hrid2.trans_le happrox)
    rw [← Real.rpow_intCast (b : ℝ) (-(k + L * 1 : ℤ))] at hpow_cmp
    have hexp_lt := (Real.rpow_lt_rpow_left_iff hbR).mp hpow_cmp
    have hexp_cast : ((-(k + L * 1 : ℤ) : ℤ) : ℝ) = -((k : ℝ) + (L : ℝ)) := by
      push_cast
      ring
    rw [hexp_cast] at hexp_lt
    have heps_le : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (t : ℝ) + 1)]
      linarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
    push_cast at hexp_lt
    linarith
  · exfalso
    exact absurd (hsmall.trans_le happrox) (not_lt.mpr hsmall_b.le)

end TensorConsequences.EffectiveDigitalComplexity
