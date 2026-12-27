import StableTheta.LatticeDefs
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Shifted n-Dimensional Gaussian Poisson Summation and Theta Identities

This file proves:
- `theta_shifted_poisson`: shifted `n`-dimensional Gaussian Poisson summation formula
- `theta_shifted_le_theta` and `theta_shifted_lt_theta`: shifting decreases the theta sum
  (strictly when `u ∉ B ℤⁿ`)
- `theta_poisson`: unimodular lattice theta functional equation
  `theta B t = t ^ (-(n : ℝ) / 2) * theta (dualBasis B) (1 / t)`
- `M2_poisson`: second-moment functional equation obtained by differentiating `theta_poisson`
- `M2_ge_pi_mul_Lsq`: elementary lower bound `π t L² (Θ_B(t) - 1) ≤ M₂(B, t)`.
-/

open scoped BigOperators Matrix Real Topology ENNReal
open MeasureTheory Set

namespace StableTheta

/-! ### Coercivity and summability of lattice Gaussians -/

/-- Elementary coercivity of an invertible matrix: `c * sqNorm x ≤ sqNorm (B *ᵥ x)`. -/
lemma exists_sqNorm_le_mul_sqNorm_mulVec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, c * sqNorm x ≤ sqNorm (B.mulVec x) := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  let C : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun x => ?_⟩
  rw [inv_mul_le_iff₀ hC_pos]
  have hx : x = B⁻¹.mulVec (B.mulVec x) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
  have hcoord : ∀ i : Fin n, (x i) ^ 2 ≤ (∑ j : Fin n, (B⁻¹ i j) ^ 2) * sqNorm (B.mulVec x) := by
    intro i
    have hxi : x i = ∑ j : Fin n, B⁻¹ i j * (B.mulVec x) j := by
      conv_lhs => rw [hx]
      simp [Matrix.mulVec, dotProduct]
    rw [hxi, sqNorm_eq_sum_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B⁻¹ i j) (fun j => (B.mulVec x) j)
  have hsum : sqNorm x ≤ (∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2) * sqNorm (B.mulVec x) := by
    rw [sqNorm_eq_sum_sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hcoord i
  have hnn : 0 ≤ sqNorm (B.mulVec x) := sqNorm_nonneg _
  dsimp only [C]
  nlinarith

/-- Elementary parallelogram bound: `sqNorm a ≤ 2 * sqNorm (a + b) + 2 * sqNorm b`. -/
private lemma sqNorm_le_two_mul_add_two_mul {n : ℕ} (a b : Fin n → ℝ) :
    sqNorm a ≤ 2 * sqNorm (a + b) + 2 * sqNorm b := by
  have h1 : 0 ≤ sqNorm (a + (2 : ℝ) • b) := sqNorm_nonneg _
  have h2 : sqNorm (a + (2 : ℝ) • b) = sqNorm a + 4 * dot a b + 4 * sqNorm b := by
    simp only [sqNorm, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm b a]
    ring
  have h3 : sqNorm (a + b) = sqNorm a + 2 * dot a b + sqNorm b := sqNorm_add a b
  linarith

/-- Summability of `exp(-a * sqNorm z)` over `z : Fin n → ℤ` for any `a > 0`. -/
lemma summable_exp_neg_mul_sqNorm_int {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Fin n → ℤ => Real.exp (-a * sqNorm (fun i => (z i : ℝ)))) := by
  have h1d : Summable (fun k : ℤ => ‖Real.exp (-a * (k : ℝ) ^ 2)‖) := by
    have ht : 0 < a / Real.pi := div_pos ha Real.pi_pos
    have hs := (summable_exp_neg_pi_mul_sq ht).norm
    refine hs.congr fun k => ?_
    congr 2
    field_simp [Real.pi_ne_zero]
  have hprod := summable_pi_prod_of_summable_norm h1d n
  refine hprod.congr fun z => ?_
  rw [sqNorm_eq_sum_sq, Finset.mul_sum, Real.exp_sum]

/-- Summability of the shifted lattice Gaussian series for any invertible `B`, shift `u`, and `t > 0`. -/
lemma summable_exp_shifted {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (u : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun z : Fin n → ℤ =>
      Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)) + u))) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sqNorm_le_mul_sqNorm_mulVec hB
  have hdom : Summable (fun z : Fin n → ℤ =>
      Real.exp (Real.pi * t * sqNorm u) *
        Real.exp (-(Real.pi * t * c / 2) * sqNorm (fun i => (z i : ℝ)))) :=
    (summable_exp_neg_mul_sqNorm_int (by positivity : 0 < Real.pi * t * c / 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun z => ?_) hdom
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := sqNorm_le_two_mul_add_two_mul (B.mulVec (fun i => (z i : ℝ))) u
  have h2 := hc (fun i => (z i : ℝ))
  have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  nlinarith

lemma summable_exp_theta {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun z : Fin n → ℤ =>
      Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))))) := by
  simpa using summable_exp_shifted hB 0 ht

/-- Summability of the second moment series `M2 B t`. -/
lemma summable_M2 {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun z : Fin n → ℤ =>
      (Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))) *
        Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))))) := by
  have hdom : Summable (fun z : Fin n → ℤ =>
      2 * Real.exp (-Real.pi * (t / 2) * sqNorm (B.mulVec (fun i => (z i : ℝ))))) :=
    (summable_exp_theta hB (half_pos ht)).mul_left 2
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) hdom
  · exact mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sqNorm_nonneg _))
      (Real.exp_nonneg _)
  · set r := Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))
    have hr : 0 ≤ r := mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sqNorm_nonneg _)
    have hexp : r / 2 ≤ Real.exp (r / 2) := by linarith [Real.add_one_le_exp (r / 2)]
    have hkey : r * Real.exp (-r) ≤ 2 * Real.exp (-(r / 2)) := by
      have h1 : Real.exp (-(r / 2)) = Real.exp (r / 2) * Real.exp (-r) := by
        rw [← Real.exp_add]; ring_nf
      rw [h1]
      nlinarith [Real.exp_pos (-r)]
    have hr1 : -Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))) = -r := by
      simp only [r]; ring
    have hr2 : -Real.pi * (t / 2) * sqNorm (B.mulVec (fun i => (z i : ℝ))) = -(r / 2) := by
      simp only [r]; ring
    rw [hr1, hr2]
    exact hkey

/-! ### Shifted Gaussian integral and Fourier transform -/

/-- 1D Gaussian Fourier integral:
`∫ y : ℝ, exp(-π t y² - 2π i ξ y) = t^(-1/2) * exp(-(π / t) ξ²)`. -/
private lemma integral_cexp_neg_pi_mul_sq_sub_two_pi_I {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    ∫ y : ℝ, Complex.exp ((-(Real.pi * t : ℂ)) * (y : ℂ) ^ 2 +
        (-(2 * Real.pi * Complex.I * (ξ : ℂ))) * (y : ℂ)) =
      ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-(Real.pi / t) * ξ ^ 2 : ℝ) : ℂ)) := by
  have hre : (0 : ℝ) < (t : ℂ).re := by simpa using ht
  have hf := congr_fun (fourier_gaussian_pi hre) ξ
  rw [Real.fourier_real_eq_integral_exp_smul] at hf
  have hint : (∫ y : ℝ, Complex.exp ((-(Real.pi * t : ℂ)) * (y : ℂ) ^ 2 +
      (-(2 * Real.pi * Complex.I * (ξ : ℂ))) * (y : ℂ))) =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * y * ξ) * Complex.I) •
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (y : ℂ) ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hint, hf]
  congr 1
  · rw [one_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_inv, ← Real.rpow_neg ht.le]
  · congr 1
    push_cast
    ring

/-- `n`-dimensional Gaussian Fourier integral:
`∫ y : Fin n → ℝ, exp(-π t ‖y‖² - 2π i ⟨ξ, y⟩) = t^(-n/2) * exp(-(π/t) ‖ξ‖²)`. -/
private lemma integral_cexp_gaussian_pi {n : ℕ} {t : ℝ} (ht : 0 < t) (ξ : Fin n → ℝ) :
    (∫ y : Fin n → ℝ,
      Complex.exp (((-Real.pi * t * sqNorm y : ℝ) : ℂ) +
        (-(2 * Real.pi * Complex.I * (dot ξ y : ℂ))))) =
      ((t ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (((-(Real.pi / t) * sqNorm ξ : ℝ) : ℂ)) := by
  have hfactor : ∀ y : Fin n → ℝ,
      Complex.exp (((-Real.pi * t * sqNorm y : ℝ) : ℂ) +
        (-(2 * Real.pi * Complex.I * (dot ξ y : ℂ)))) =
      ∏ i : Fin n, Complex.exp ((-(Real.pi * t : ℂ)) * (y i : ℂ) ^ 2 +
        (-(2 * Real.pi * Complex.I * (ξ i : ℂ))) * (y i : ℂ)) := by
    intro y
    rw [← Complex.exp_sum]
    congr 1
    simp only [sqNorm_eq_sum_sq, dot, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hfactor]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun i (y : ℝ) => Complex.exp ((-(Real.pi * t : ℂ)) * (y : ℂ) ^ 2 +
      (-(2 * Real.pi * Complex.I * (ξ i : ℂ))) * (y : ℂ)))]
  simp_rw [integral_cexp_neg_pi_mul_sq_sub_two_pi_I ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum]
  congr 1
  · rw [← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  · congr 1
    rw [sqNorm_eq_sum_sq, Finset.mul_sum, Complex.ofReal_sum]

/-- Linear + translation change of variables for continuous `g : (Fin n → ℝ) → ℂ`. -/
private lemma integral_comp_mulVec_add {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (u : Fin n → ℝ) {g : (Fin n → ℝ) → ℂ} (hg : Continuous g) :
    (∫ x : Fin n → ℝ, g (B.mulVec x + u)) = (|B.det|⁻¹ : ℝ) • ∫ y : Fin n → ℝ, g y := by
  have hdet_eq : LinearMap.det B.mulVecLin = B.det := by
    change LinearMap.det (Matrix.toLin' B) = B.det
    exact LinearMap.det_toLin' B
  have hdet_lin : LinearMap.det B.mulVecLin ≠ 0 := by
    rwa [hdet_eq]
  have hmeas : Measurable (B.mulVecLin : (Fin n → ℝ) → (Fin n → ℝ)) :=
    B.mulVecLin.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map B.mulVecLin (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal |B.det⁻¹| • (volume : Measure (Fin n → ℝ)) := by
    have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℝ)) hdet_lin
    rwa [hdet_eq] at h1
  have hg_cont : Continuous (fun y : Fin n → ℝ => g (y + u)) :=
    hg.comp (continuous_id.add continuous_const)
  have h1 : (∫ x : Fin n → ℝ, g (B.mulVec x + u)) =
      ∫ y : Fin n → ℝ, g (y + u) ∂(Measure.map B.mulVecLin volume) :=
    (MeasureTheory.integral_map hmeas.aemeasurable hg_cont.aestronglyMeasurable).symm
  rw [h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    MeasureTheory.integral_add_right_eq_self]

/-- Fourier transform of the shifted lattice Gaussian `x ↦ exp(-π t ‖Bx + u‖²)`. -/
private lemma integral_shifted_gaussian_fourier {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) (u : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (w : Fin n → ℤ) :
    (∫ x : Fin n → ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * (dot (fun i => (w i : ℝ)) x : ℂ))) *
        Complex.exp (((-Real.pi * t * sqNorm (B.mulVec x + u) : ℝ) : ℂ))) =
      (((|B.det| * t ^ ((n : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
        Complex.exp (((-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ))) : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          (dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u : ℂ)) := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  let ξ : Fin n → ℝ := (dualBasis B).mulVec (fun i => (w i : ℝ))
  have hdot : ∀ x : Fin n → ℝ, dot (fun i => (w i : ℝ)) x = dot ξ (B.mulVec x + u) - dot ξ u := by
    intro x
    have h1 : dot ξ (B.mulVec x) = dot (fun i => (w i : ℝ)) x := by
      rw [dot_comm, dot_mulVec_dualBasis_eq hB, dot_comm]
    rw [dot_add_right, h1, add_sub_cancel_right]
  have hrewrite : ∀ x : Fin n → ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * (dot (fun i => (w i : ℝ)) x : ℂ))) *
        Complex.exp (((-Real.pi * t * sqNorm (B.mulVec x + u) : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (dot ξ u : ℂ)) *
        Complex.exp (((-Real.pi * t * sqNorm (B.mulVec x + u) : ℝ) : ℂ) +
          (-(2 * Real.pi * Complex.I * (dot ξ (B.mulVec x + u) : ℂ)))) := by
    intro x
    rw [hdot x, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hrewrite, MeasureTheory.integral_const_mul]
  let g : (Fin n → ℝ) → ℂ := fun y =>
    Complex.exp (((-Real.pi * t * sqNorm y : ℝ) : ℂ) +
      (-(2 * Real.pi * Complex.I * (dot ξ y : ℂ))))
  have hg_cont : Continuous g := by
    dsimp only [g]
    have hsq : Continuous (fun y : Fin n → ℝ => sqNorm y) := by
      simp_rw [sqNorm_eq_sum_sq]; fun_prop
    have hdt : Continuous (fun y : Fin n → ℝ => dot ξ y) := by
      simp_rw [dot]; fun_prop
    fun_prop
  have hchg := integral_comp_mulVec_add hB u hg_cont
  change Complex.exp (2 * Real.pi * Complex.I * (dot ξ u : ℂ)) *
    (∫ x : Fin n → ℝ, g (B.mulVec x + u)) = _
  rw [hchg, integral_cexp_gaussian_pi ht ξ, Complex.real_smul]
  have hrpow : t ^ (-(n : ℝ) / 2) = (t ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg ht.le, neg_div]
  rw [hrpow, mul_inv]
  push_cast
  dsimp only [ξ]
  ring

/-! ### Shifted n-dimensional Gaussian Poisson summation via `UnitAddTorus` -/

/-- Continuity of `sqNorm` on `Fin n → ℝ`. -/
private lemma continuous_sqNorm {n : ℕ} : Continuous (sqNorm (n := n)) := by
  have h : (sqNorm (n := n)) = fun x => ∑ i : Fin n, (x i) ^ 2 := funext sqNorm_eq_sum_sq
  rw [h]
  fun_prop

/-- Continuity of `B.mulVec` on `Fin n → ℝ`. -/
private lemma continuous_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ => B.mulVec x) :=
  B.mulVecLin.continuous_of_finiteDimensional

/-- Value of `mFourier (-w)` at the image of `x : Fin n → ℝ` in `UnitAddTorus (Fin n)`. -/
private lemma mFourier_neg_coe_eq_cexp {n : ℕ} (w : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier (-w) (fun i => (x i : UnitAddCircle)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (dot (fun i => (w i : ℝ)) x : ℂ))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [dot, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- Shifted `n`-dimensional Gaussian Poisson summation formula. -/
theorem theta_shifted_poisson {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (u : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    (∑' z : Fin n → ℤ, Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)) + u))) =
      (|B.det| * t ^ ((n : ℝ) / 2))⁻¹ *
        ∑' w : Fin n → ℤ,
          Real.exp (-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ)))) *
            Real.cos (2 * Real.pi * dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_sqNorm_le_mul_sqNorm_mulVec hB
  let f : (Fin n → ℝ) → ℂ := fun x =>
    Complex.exp (((-Real.pi * t * sqNorm (B.mulVec x + u) : ℝ) : ℂ))
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun x : Fin n → ℝ => sqNorm (B.mulVec x + u)) :=
      continuous_sqNorm.comp ((continuous_mulVec B).add continuous_const)
    fun_prop
  have hf_norm : ∀ x, ‖f x‖ = Real.exp (-Real.pi * t * sqNorm (B.mulVec x + u)) := by
    intro x
    simp [f, Complex.norm_exp]
  -- Uniform summable bound on any compact set K ⊂ ℝⁿ.
  have hbound_compact : ∀ K : Set (Fin n → ℝ), IsCompact K →
      ∃ M : ℝ, ∀ x ∈ K, ∀ z : Fin n → ℤ,
        ‖f (x + fun i => (z i : ℝ))‖ ≤
          Real.exp (Real.pi * t * M) *
            Real.exp (-(Real.pi * t * c / 2) * sqNorm (fun i => (z i : ℝ))) := by
    intro K hK
    have hcont : Continuous (fun x : Fin n → ℝ => sqNorm (B.mulVec x + u)) :=
      continuous_sqNorm.comp ((continuous_mulVec B).add continuous_const)
    obtain ⟨M, hM⟩ := (hK.image hcont).isBounded.subset_closedBall 0
    refine ⟨|M|, fun x hx z => ?_⟩
    have hMx : sqNorm (B.mulVec x + u) ≤ |M| := by
      have hmem : sqNorm (B.mulVec x + u) ∈ Metric.closedBall 0 M := hM ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sqNorm_nonneg _)] at hmem
      exact hmem.trans (le_abs_self M)
    rw [hf_norm, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hadd : B.mulVec (x + fun i => (z i : ℝ)) + u =
        B.mulVec (fun i => (z i : ℝ)) + (B.mulVec x + u) := by
      rw [Matrix.mulVec_add]; abel
    rw [hadd]
    have h1 := sqNorm_le_two_mul_add_two_mul (B.mulVec (fun i => (z i : ℝ))) (B.mulVec x + u)
    have h2 := hc (fun i => (z i : ℝ))
    have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
    nlinarith
  -- Periodized function Ffun on ℝⁿ.
  let Ffun : (Fin n → ℝ) → ℂ := fun x => ∑' z : Fin n → ℤ, f (x + fun i => (z i : ℝ))
  have hFfun_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let K : Set (Fin n → ℝ) := Metric.closedBall x₀ 1
    have hK : IsCompact K := isCompact_closedBall x₀ 1
    obtain ⟨M, hM⟩ := hbound_compact K hK
    have hdom : Summable (fun z : Fin n → ℤ =>
        Real.exp (Real.pi * t * M) *
          Real.exp (-(Real.pi * t * c / 2) * sqNorm (fun i => (z i : ℝ)))) :=
      (summable_exp_neg_mul_sqNorm_int (by positivity : 0 < Real.pi * t * c / 2)).mul_left _
    have hcont_on : ContinuousOn Ffun K := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_tsum
        (fun z => hf_cont.comp (continuous_subtype_val.add continuous_const))
        hdom (fun z x => hM x.1 x.2 z)
    exact hcont_on.continuousAt (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  -- Periodicity of Ffun under ℤⁿ.
  have hFfun_per : ∀ (x : Fin n → ℝ) (k : Fin n → ℤ),
      Ffun (x + fun i => (k i : ℝ)) = Ffun x := by
    intro x k
    dsimp only [Ffun]
    rw [← (Equiv.addRight k).tsum_eq (fun z : Fin n → ℤ => f (x + fun i => (z i : ℝ)))]
    refine tsum_congr fun z => ?_
    congr 1; funext i
    simp [add_assoc, add_comm]
  -- Quotient map q : (Fin n → ℝ) → UnitAddTorus (Fin n).
  let q : (Fin n → ℝ) → UnitAddTorus (Fin n) := fun x i => (x i : UnitAddCircle)
  have hq_cont : Continuous q :=
    continuous_pi fun i => (continuous_quotient_mk').comp (continuous_apply i)
  have hq_open : IsOpenMap q := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxU, rfl⟩
    rw [isOpen_pi_iff] at hU
    obtain ⟨I, u, hu_open, hsub⟩ := hU x hxU
    have hV_open : IsOpen (Set.pi (I : Set (Fin n)) (fun i => ((↑) : ℝ → UnitAddCircle) '' u i)) :=
      isOpen_set_pi I.finite_toSet fun i hi => QuotientAddGroup.isOpenMap_coe _ (hu_open i hi).1
    have hV_mem : q x ∈ Set.pi (I : Set (Fin n)) (fun i => ((↑) : ℝ → UnitAddCircle) '' u i) :=
      fun i hi => ⟨x i, (hu_open i hi).2, rfl⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hV_mem) ?_
    rintro z hz
    have hpick : ∀ i : Fin n, ∃ r : ℝ, (r : UnitAddCircle) = z i ∧ (i ∈ I → r ∈ u i) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨r, hr, hrz⟩ := hz i hi
        exact ⟨r, hrz, fun _ => hr⟩
      · exact ⟨(AddCircle.equivIoc (1 : ℝ) 0 (z i)).1,
          (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply (z i), fun h => (hi h).elim⟩
    choose r hr_eq hr_mem using hpick
    exact ⟨r, hsub (fun i hi => hr_mem i hi), funext hr_eq⟩
  have hq_surj : Function.Surjective q := fun y =>
    ⟨fun i => (AddCircle.equivIoc (1 : ℝ) 0 (y i)).1,
      funext fun i => (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply (y i)⟩
  have hq_quot : Topology.IsQuotientMap q := hq_open.isQuotientMap hq_cont hq_surj
  -- Descend Ffun to UnitAddTorus (Fin n).
  let Fval : UnitAddTorus (Fin n) → ℂ := fun y =>
    Ffun (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (y i)).1)
  have hFq : ∀ x : Fin n → ℝ, Fval (q x) = Ffun x := by
    intro x
    have hdiff : ∀ i : Fin n, ∃ k : ℤ, (AddCircle.equivIoc (1 : ℝ) 0 (x i : UnitAddCircle)).1 = x i + k := by
      intro i
      have hrel : (((AddCircle.equivIoc (1 : ℝ) 0 (x i : UnitAddCircle)).1 : ℝ) : UnitAddCircle) =
          (x i : UnitAddCircle) :=
        (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply (x i : UnitAddCircle)
      rw [QuotientAddGroup.eq] at hrel
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hrel
      refine ⟨-k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      push_cast
      linarith
    choose k hk using hdiff
    dsimp only [Fval, q]
    have heq : (fun i => (AddCircle.equivIoc (1 : ℝ) 0 (x i : UnitAddCircle)).1) =
        x + fun i => (k i : ℝ) := by
      funext i; exact hk i
    rw [heq, hFfun_per]
  have hF_cont : Continuous Fval := by
    rw [hq_quot.continuous_iff]
    exact hFfun_cont.congr (fun x => (hFq x).symm)
  let F : C(UnitAddTorus (Fin n), ℂ) := ⟨Fval, hF_cont⟩
  -- Compute the Fourier coefficients of F.
  have hcoeff : ∀ w : Fin n → ℤ,
      UnitAddTorus.mFourierCoeff F w =
        (((|B.det| * t ^ ((n : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
          Complex.exp (((-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ))) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I *
            (dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u : ℂ)) := by
    intro w
    rw [UnitAddTorus.mFourierCoeff_eq_integral F w 0]
    simp only [Pi.zero_apply, zero_add, smul_eq_mul]
    let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1}
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have hS_sub : S ⊆ Set.univ.pi (fun _ : Fin n => Icc (0 : ℝ) 1) :=
      fun x hx i _ => Ioc_subset_Icc_self (hx i)
    have hIcc_comp : IsCompact (Set.univ.pi (fun _ : Fin n => Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨M, hM⟩ := hbound_compact _ hIcc_comp
    have hdom : Summable (fun z : Fin n → ℤ =>
        Real.exp (Real.pi * t * M) *
          Real.exp (-(Real.pi * t * c / 2) * sqNorm (fun i => (z i : ℝ)))) :=
      (summable_exp_neg_mul_sqNorm_int (by positivity : 0 < Real.pi * t * c / 2)).mul_left _
    have hvolS : (volume : Measure (Fin n → ℝ)) S = 1 := by
      have h1 : S = Set.univ.pi (fun _ : Fin n => Ioc (0 : ℝ) 1) := by ext x; simp [S]
      rw [h1]
      change Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) (Set.univ.pi fun _ => Ioc (0 : ℝ) 1) = 1
      rw [Measure.pi_pi]
      simp [Real.volume_Ioc]
    -- Rewrite F (q x) = ∑' z, f (x + z) and pull mFourier (-w) inside.
    let e_w : (Fin n → ℝ) → ℂ := fun x =>
      Complex.exp (-(2 * Real.pi * Complex.I * (dot (fun i => (w i : ℝ)) x : ℂ)))
    have hew_norm : ∀ x, ‖e_w x‖ = 1 := by
      intro x
      dsimp only [e_w]
      have : -(2 * Real.pi * Complex.I * (dot (fun i => (w i : ℝ)) x : ℂ)) =
          ((-(2 * Real.pi * dot (fun i => (w i : ℝ)) x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hew_per : ∀ (x : Fin n → ℝ) (z : Fin n → ℤ), e_w (x + fun i => (z i : ℝ)) = e_w x := by
      intro x z
      dsimp only [e_w]
      rw [dot_add_right]
      have hint : dot (fun i => (w i : ℝ)) (fun i => (z i : ℝ)) =
          ((∑ i : Fin n, w i * z i : ℤ) : ℝ) := by
        simp [dot]
      rw [hint]
      have hsplit : -(2 * Real.pi * Complex.I * ((dot (fun i => (w i : ℝ)) x +
          ((∑ i : Fin n, w i * z i : ℤ) : ℝ) : ℝ) : ℂ)) =
          -(2 * Real.pi * Complex.I * (dot (fun i => (w i : ℝ)) x : ℂ)) +
          ((-(∑ i : Fin n, w i * z i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hstep1 : (∫ x in S, UnitAddTorus.mFourier (-w) (fun i => (x i : UnitAddCircle)) *
        F (fun i => (x i : UnitAddCircle))) =
        ∫ x in S, ∑' z : Fin n → ℤ, e_w x * f (x + fun i => (z i : ℝ)) := by
      refine MeasureTheory.setIntegral_congr_fun hS_meas fun x _ => ?_
      rw [mFourier_neg_coe_eq_cexp]
      change e_w x * Fval (q x) = _
      rw [hFq x]
      exact tsum_mul_left.symm
    rw [hstep1]
    -- Swap integral over S and tsum over z.
    have hlint_bound : ∀ z : Fin n → ℤ,
        ∫⁻ x in S, ‖e_w x * f (x + fun i => (z i : ℝ))‖ₑ ≤
          ENNReal.ofReal (Real.exp (Real.pi * t * M) *
            Real.exp (-(Real.pi * t * c / 2) * sqNorm (fun i => (z i : ℝ)))) := by
      intro z
      calc
        ∫⁻ x in S, ‖e_w x * f (x + fun i => (z i : ℝ))‖ₑ
            ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.exp (Real.pi * t * M) *
                Real.exp (-(Real.pi * t * c / 2) * sqNorm (fun i => (z i : ℝ)))) := by
              refine setLIntegral_mono' hS_meas fun x hx => ?_
              rw [← ofReal_norm, norm_mul, hew_norm, one_mul]
              exact ENNReal.ofReal_le_ofReal (hM x (hS_sub hx) z)
        _ = ENNReal.ofReal (Real.exp (Real.pi * t * M) *
              Real.exp (-(Real.pi * t * c / 2) * sqNorm (fun i => (z i : ℝ)))) := by
              rw [setLIntegral_const, hvolS, mul_one]
    have hlint_lt_top : (∑' z : Fin n → ℤ,
        ∫⁻ x in S, ‖e_w x * f (x + fun i => (z i : ℝ))‖ₑ) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hlint_bound) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hdom]
      exact ENNReal.ofReal_lt_top
    have hmeas_term : ∀ z : Fin n → ℤ,
        AEStronglyMeasurable (fun x : Fin n → ℝ => e_w x * f (x + fun i => (z i : ℝ)))
          (volume.restrict S) := by
      intro z
      have h1 : Continuous e_w := by
        dsimp only [e_w]
        have hdt : Continuous (fun x : Fin n → ℝ => dot (fun i => (w i : ℝ)) x) := by
          simp_rw [dot]; fun_prop
        fun_prop
      exact (h1.mul (hf_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    rw [MeasureTheory.integral_tsum hmeas_term hlint_lt_top]
    -- Translate each cube S + z to T z := {y | ∀ i, y i ∈ Ioc (z i) (z i + 1)}.
    let T : (Fin n → ℤ) → Set (Fin n → ℝ) :=
      fun z => {y : Fin n → ℝ | ∀ i, y i ∈ Ioc (z i : ℝ) ((z i : ℝ) + 1)}
    have hT_meas : ∀ z, MeasurableSet (T z) :=
      fun z => MeasurableSet.univ_pi' fun i => measurableSet_Ioc
    have hT_disj : Pairwise (Function.onFun Disjoint T) := by
      intro z₁ z₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      apply hne
      funext i
      have h1 := hy₁ i
      have h2 := hy₂ i
      have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := lt_of_lt_of_le h1.1 h2.2
      have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := lt_of_lt_of_le h2.1 h1.2
      have hi1 : z₁ i < z₂ i + 1 := by exact_mod_cast hlt1
      have hi2 : z₂ i < z₁ i + 1 := by exact_mod_cast hlt2
      omega
    have hT_union : (⋃ z : Fin n → ℤ, T z) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨fun i => Int.ceil (y i) - 1, fun i => ?_⟩
      simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact ⟨by linarith [Int.ceil_lt_add_one (y i)], Int.le_ceil (y i)⟩
    have hshift_int : ∀ z : Fin n → ℤ,
        (∫ x in S, e_w x * f (x + fun i => (z i : ℝ))) =
          ∫ y in T z, e_w y * f y := by
      intro z
      have h1 : ∀ x : Fin n → ℝ, e_w x * f (x + fun i => (z i : ℝ)) =
          e_w (x + fun i => (z i : ℝ)) * f (x + fun i => (z i : ℝ)) := by
        intro x; rw [hew_per]
      simp_rw [h1]
      have hpre : (fun x : Fin n → ℝ => x + fun i => (z i : ℝ)) ⁻¹' T z = S := by
        ext x
        simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq, Pi.add_apply, Set.mem_Ioc]
        constructor <;> intro hx i <;> constructor <;> linarith [(hx i).1, (hx i).2]
      calc
        (∫ x in S, e_w (x + fun i => (z i : ℝ)) * f (x + fun i => (z i : ℝ)))
            = ∫ x, S.indicator (fun x => e_w (x + fun i => (z i : ℝ)) * f (x + fun i => (z i : ℝ))) x :=
              (MeasureTheory.integral_indicator hS_meas).symm
        _ = ∫ x, (T z).indicator (fun y => e_w y * f y) (x + fun i => (z i : ℝ)) := by
              congr 1; ext x
              by_cases hx : x ∈ S
              · have hmem : x + (fun i => (z i : ℝ)) ∈ T z := by
                  rw [← hpre] at hx; exact hx
                simp [Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
              · have hmem : x + (fun i => (z i : ℝ)) ∉ T z := by
                  rw [← hpre] at hx; exact hx
                simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hmem]
        _ = ∫ y, (T z).indicator (fun y => e_w y * f y) y :=
              MeasureTheory.integral_add_right_eq_self
                (fun y => (T z).indicator (fun y => e_w y * f y) y) (fun i => (z i : ℝ))
        _ = ∫ y in T z, e_w y * f y :=
              MeasureTheory.integral_indicator (hT_meas z)
    simp_rw [hshift_int]
    -- Show e_w * f is integrable on ℝⁿ using the same cube decomposition.
    have hint_ef : Integrable (fun y : Fin n → ℝ => e_w y * f y) volume := by
      refine ⟨?_, ?_⟩
      · have h1 : Continuous e_w := by
          dsimp only [e_w]
          have hdt : Continuous (fun x : Fin n → ℝ => dot (fun i => (w i : ℝ)) x) := by
            simp_rw [dot]; fun_prop
          fun_prop
        exact (h1.mul hf_cont).aestronglyMeasurable
      · rw [HasFiniteIntegral, ← setLIntegral_univ, ← hT_union,
          MeasureTheory.lintegral_iUnion hT_meas hT_disj]
        refine lt_of_le_of_lt (tsum_le_tsum fun z => ?_)
          (lt_top_iff_ne_top.mpr hlint_lt_top)
        have hpre : (fun x : Fin n → ℝ => x + fun i => (z i : ℝ)) ⁻¹' T z = S := by
          ext x
          simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq, Pi.add_apply, Set.mem_Ioc]
          constructor <;> intro hx i <;> constructor <;> linarith [(hx i).1, (hx i).2]
        have htr : ∫⁻ y in T z, ‖e_w y * f y‖ₑ =
            ∫⁻ x in S, ‖e_w x * f (x + fun i => (z i : ℝ))‖ₑ := by
          have hmp : MeasurePreserving (fun x : Fin n → ℝ => x + fun i => (z i : ℝ)) volume volume :=
            MeasureTheory.measurePreserving_add_right volume (fun i => (z i : ℝ))
          have hmeas_g : Measurable (fun y : Fin n → ℝ => ‖e_w y * f y‖ₑ) := by
            have h1 : Continuous e_w := by
              dsimp only [e_w]
              have hdt : Continuous (fun x : Fin n → ℝ => dot (fun i => (w i : ℝ)) x) := by
                simp_rw [dot]; fun_prop
              fun_prop
            exact (h1.mul hf_cont).eNorm.measurable
          calc
            ∫⁻ y in T z, ‖e_w y * f y‖ₑ
                = ∫⁻ y in T z, ‖e_w y * f y‖ₑ ∂(Measure.map (fun x : Fin n → ℝ => x + fun i => (z i : ℝ)) volume) := by
                  rw [hmp.map_eq]
            _ = ∫⁻ x in (fun x : Fin n → ℝ => x + fun i => (z i : ℝ)) ⁻¹' T z,
                  ‖e_w (x + fun i => (z i : ℝ)) * f (x + fun i => (z i : ℝ))‖ₑ :=
                  MeasureTheory.setLIntegral_map (hT_meas z) hmeas_g hmp.measurable
            _ = ∫⁻ x in S, ‖e_w x * f (x + fun i => (z i : ℝ))‖ₑ := by
                  rw [hpre]
                  refine setLIntegral_congr_fun hS_meas fun x _ => ?_
                  rw [hew_per]
        exact le_of_eq htr
    rw [← MeasureTheory.integral_iUnion hT_meas hT_disj hint_ef.integrableOn, hT_union,
      Measure.restrict_univ]
    exact integral_shifted_gaussian_fourier hB u ht w
  -- Summability of the Fourier coefficients of F.
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff F) := by
    have hdom_dual : Summable (fun w : Fin n → ℤ =>
        (|B.det| * t ^ ((n : ℝ) / 2))⁻¹ *
          Real.exp (-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ))))) := by
      have h1 := summable_exp_theta (dualBasis_det_ne_zero hB) (one_div_pos.mpr ht)
      refine (h1.mul_left ((|B.det| * t ^ ((n : ℝ) / 2))⁻¹)).congr fun w => ?_
      congr 2
      ring
    refine Summable.of_norm_bounded hdom_dual fun w => ?_
    rw [hcoeff w, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hphase : ‖Complex.exp (2 * Real.pi * Complex.I *
        (dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I *
          (dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u : ℂ) =
          ((2 * Real.pi * dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hphase, mul_one]
  -- Evaluate the multivariate Fourier series of F at 0 : UnitAddTorus (Fin n)!
  have hsum0 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff 0
  have hF0 : F 0 = ∑' z : Fin n → ℤ,
      ((Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)) + u)) : ℝ) : ℂ) := by
    have hq0 : q 0 = 0 := by funext i; simp [q]
    change Fval 0 = _
    rw [← hq0, hFq 0]
    dsimp only [Ffun, f]
    refine tsum_congr fun z => ?_
    simp [Complex.ofReal_exp]
  have hmF0 : ∀ w : Fin n → ℤ, UnitAddTorus.mFourier w 0 = 1 := by
    intro w
    simp [UnitAddTorus.mFourier]
  have htsum_C : (∑' z : Fin n → ℤ,
      ((Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)) + u)) : ℝ) : ℂ)) =
      ∑' w : Fin n → ℤ, UnitAddTorus.mFourierCoeff F w := by
    rw [← hF0, ← hsum0.tsum_eq]
    refine tsum_congr fun w => ?_
    rw [hmF0, smul_eq_mul, mul_one]
  -- Take real parts of both sides!
  have hre := congrArg Complex.re htsum_C
  rw [Complex.re_tsum (by
    have hs := summable_exp_shifted hB u ht
    exact (Complex.ofRealCLM.hasSum hs.hasSum).summable),
    Complex.re_tsum hsum_coeff] at hre
  simp_rw [Complex.ofReal_re] at hre
  rw [hre]
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [hcoeff w]
  have hphase : Complex.exp (2 * Real.pi * Complex.I *
      (dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u : ℂ)) =
      Complex.exp (((2 * Real.pi * dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u : ℝ) : ℂ) *
        Complex.I) := by congr 1; push_cast; ring
  rw [hphase, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
    mul_assoc]

/-! ### Corollaries of shifted Poisson summation -/

/-- Shifting a lattice never increases its theta function. -/
theorem theta_shifted_le_theta {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (u : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    (∑' z : Fin n → ℤ, Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)) + u))) ≤
      theta B t := by
  have h1 := theta_shifted_poisson hB u ht
  have h0 := theta_shifted_poisson hB 0 ht
  simp only [add_zero, dot_zero_right, mul_zero, Real.cos_zero, mul_one] at h0
  rw [h1, theta, h0]
  have hfac : 0 ≤ (|B.det| * t ^ ((n : ℝ) / 2))⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hfac
  have hs0 : Summable (fun w : Fin n → ℤ =>
      Real.exp (-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ))))) := by
    have hs := summable_exp_theta (dualBasis_det_ne_zero hB) (one_div_pos.mpr ht)
    refine hs.congr fun w => ?_
    congr 1; ring
  have hsu : Summable (fun w : Fin n → ℤ =>
      Real.exp (-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ)))) *
        Real.cos (2 * Real.pi * dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u)) := by
    refine Summable.of_norm_bounded hs0 fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  refine hsu.tsum_le_tsum (fun w => ?_) hs0
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)

/-- Shifting a lattice by a vector outside the lattice strictly decreases its theta function. -/
theorem theta_shifted_lt_theta {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {u : Fin n → ℝ} (hu : ∀ z : Fin n → ℤ, u ≠ B.mulVec (fun i => (z i : ℝ)))
    {t : ℝ} (ht : 0 < t) :
    (∑' z : Fin n → ℤ, Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)) + u))) <
      theta B t := by
  have h1 := theta_shifted_poisson hB u ht
  have h0 := theta_shifted_poisson hB 0 ht
  simp only [add_zero, dot_zero_right, mul_zero, Real.cos_zero, mul_one] at h0
  rw [h1, theta, h0]
  have hfac : 0 < (|B.det| * t ^ ((n : ℝ) / 2))⁻¹ :=
    inv_pos.mpr (mul_pos (abs_pos.mpr hB) (Real.rpow_pos_of_pos ht _))
  refine mul_lt_mul_of_pos_left ?_ hfac
  have hs0 : Summable (fun w : Fin n → ℤ =>
      Real.exp (-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ))))) := by
    have hs := summable_exp_theta (dualBasis_det_ne_zero hB) (one_div_pos.mpr ht)
    refine hs.congr fun w => ?_
    congr 1; ring
  have hsu : Summable (fun w : Fin n → ℤ =>
      Real.exp (-(Real.pi / t) * sqNorm ((dualBasis B).mulVec (fun i => (w i : ℝ)))) *
        Real.cos (2 * Real.pi * dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) u)) := by
    refine Summable.of_norm_bounded hs0 fun w => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  -- Since u ∉ B ℤⁿ, some coordinate of B⁻¹ u is not an integer.
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hnonint : ∃ j : Fin n, ∀ k : ℤ, (B⁻¹.mulVec u) j ≠ (k : ℝ) := by
    by_contra hall
    push Not at hall
    choose z hz using hall
    apply hu z
    calc
      u = (B * B⁻¹).mulVec u := by rw [Matrix.mul_nonsing_inv B hunit, Matrix.one_mulVec]
      _ = B.mulVec (B⁻¹.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = B.mulVec (fun i => (z i : ℝ)) := by congr 1; funext i; exact hz i
  obtain ⟨j, hj⟩ := hnonint
  let w₀ : Fin n → ℤ := Pi.single j 1
  have hdot_w0 : dot ((dualBasis B).mulVec (fun i => (w₀ i : ℝ))) u = (B⁻¹.mulVec u) j := by
    rw [dot_mulVec_eq_dot_vecMul, dualBasis, Matrix.transpose_transpose]
    simp [dot, w₀, Pi.single_apply]
  have hcos_lt : Real.cos (2 * Real.pi * dot ((dualBasis B).mulVec (fun i => (w₀ i : ℝ))) u) < 1 := by
    rw [hdot_w0]
    refine lt_of_le_of_ne (Real.cos_le_one _) fun hEq => ?_
    rw [Real.cos_eq_one_iff] at hEq
    obtain ⟨k, hk⟩ := hEq
    have : (B⁻¹.mulVec u) j = (k : ℝ) := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      exact mul_left_cancel₀ hpi (by linarith)
    exact hj k this
  refine hsu.tsum_lt_tsum (i := w₀) (fun w => ?_) ?_ hs0
  · exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)
  · exact mul_lt_of_lt_one_right (Real.exp_pos _) hcos_lt

/-- Functional equation (Poisson summation) for the unimodular lattice theta function. -/
theorem theta_poisson {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : |B.det| = 1)
    {t : ℝ} (ht : 0 < t) :
    theta B t = t ^ (-(n : ℝ) / 2) * theta (dualBasis B) (1 / t) := by
  have hBne : B.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hB; exact zero_ne_one hB
  have h0 := theta_shifted_poisson hBne 0 ht
  simp only [add_zero, dot_zero_right, mul_zero, Real.cos_zero, mul_one, hB, one_mul] at h0
  rw [theta, h0, ← Real.rpow_neg ht.le, ← neg_div]
  refine congrArg (t ^ (-(n : ℝ) / 2) * ·) ?_
  unfold theta
  refine tsum_congr fun w => ?_
  congr 1; ring

/-! ### Differentiation of `theta` and the second-moment functional equation -/

/-- Derivative of `theta B` at any `t > 0` is `-M2 B t / t`. -/
theorem hasDerivAt_theta {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (theta B) (-(M2 B t / t)) t := by
  let S : Set ℝ := Set.Ioi (t / 2)
  have hS_open : IsOpen S := isOpen_Ioi
  have hS_pre : IsPreconnected S := isPreconnected_Ioi
  have ht_mem : t ∈ S := by simp [S, half_lt_self ht]
  let g : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
    Real.exp (-Real.pi * s * sqNorm (B.mulVec (fun i => (z i : ℝ))))
  let g' : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
    (-Real.pi * sqNorm (B.mulVec (fun i => (z i : ℝ)))) *
      Real.exp (-Real.pi * s * sqNorm (B.mulVec (fun i => (z i : ℝ))))
  let u : (Fin n → ℤ) → ℝ := fun z =>
    (4 / t) * Real.exp (-Real.pi * (t / 4) * sqNorm (B.mulVec (fun i => (z i : ℝ))))
  have hu : Summable u :=
    (summable_exp_theta hB (by positivity : 0 < t / 4)).mul_left (4 / t)
  have hg : ∀ z s, s ∈ S → HasDerivAt (g z) (g' z s) s := by
    intro z s _
    have hlin : HasDerivAt (fun s => -Real.pi * s * sqNorm (B.mulVec (fun i => (z i : ℝ))))
        (-Real.pi * sqNorm (B.mulVec (fun i => (z i : ℝ)))) s := by
      have h1 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (h1.const_mul (-Real.pi)).mul_const (sqNorm (B.mulVec (fun i => (z i : ℝ))))
    simpa [g, g', mul_comm] using hlin.exp
  have hg' : ∀ z s, s ∈ S → ‖g' z s‖ ≤ u z := by
    intro z s hs
    have hs_gt : t / 2 < s := hs
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_nonneg (sqNorm_nonneg _), abs_of_pos (Real.exp_pos _)]
    set q := Real.pi * sqNorm (B.mulVec (fun i => (z i : ℝ)))
    have hq : 0 ≤ q := mul_nonneg Real.pi_pos.le (sqNorm_nonneg _)
    have hexp1 : Real.exp (-Real.pi * s * sqNorm (B.mulVec (fun i => (z i : ℝ)))) ≤
        Real.exp (-q * (t / 2)) := by
      apply Real.exp_le_exp.mpr
      have : -Real.pi * s * sqNorm (B.mulVec (fun i => (z i : ℝ))) = -q * s := by
        simp only [q]; ring
      rw [this]
      nlinarith
    have hexp2 : q * (t / 4) ≤ Real.exp (q * (t / 4)) := by
      linarith [Real.add_one_le_exp (q * (t / 4))]
    have hsplit : Real.exp (-q * (t / 4)) = Real.exp (q * (t / 4)) * Real.exp (-q * (t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrhs : -Real.pi * (t / 4) * sqNorm (B.mulVec (fun i => (z i : ℝ))) = -q * (t / 4) := by
      simp only [q]; ring
    rw [hrhs, hsplit]
    have hstep : q * Real.exp (-q * (t / 2)) ≤ (4 / t) * (Real.exp (q * (t / 4)) * Real.exp (-q * (t / 2))) := by
      have h1 : q ≤ (4 / t) * Real.exp (q * (t / 4)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left hexp1 hq).trans hstep
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu hS_open hS_pre hg hg' ht_mem
    (summable_exp_theta hB ht) ht_mem
  have hval : (∑' z : Fin n → ℤ, g' z t) = -(M2 B t / t) := by
    unfold M2
    rw [← tsum_div_const, ← tsum_neg]
    refine tsum_congr fun z => ?_
    dsimp only [g']
    have ht_ne : t ≠ 0 := ne_of_gt ht
    field_simp [ht_ne]
  rw [hval] at hderiv
  exact hderiv

/-- Second-moment functional equation obtained by differentiating `theta_poisson`. -/
theorem M2_poisson {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : |B.det| = 1)
    {t : ℝ} (ht : 0 < t) :
    M2 B t + t ^ (-(n : ℝ) / 2) * M2 (dualBasis B) (1 / t) = ((n : ℝ) / 2) * theta B t := by
  have hBne : B.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hB; exact zero_ne_one hB
  have hBdual : (dualBasis B).det ≠ 0 := dualBasis_det_ne_zero hBne
  have ht_ne : t ≠ 0 := ne_of_gt ht
  -- Derivative of LHS: theta B at t.
  have hdL : HasDerivAt (theta B) (-(M2 B t / t)) t := hasDerivAt_theta hBne ht
  -- Derivative of RHS: s ↦ s ^ (-n/2) * theta (dualBasis B) (1 / s) at t.
  have hd_pow : HasDerivAt (fun s : ℝ => s ^ (-(n : ℝ) / 2))
      ((-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht_ne)
  have hd_inv : HasDerivAt (fun s : ℝ => 1 / s) (-(1 / t ^ 2)) t := by
    simpa [one_div] using hasDerivAt_inv ht_ne
  have hd_th : HasDerivAt (fun s : ℝ => theta (dualBasis B) (1 / s))
      (-(M2 (dualBasis B) (1 / t) / (1 / t)) * (-(1 / t ^ 2))) t :=
    (hasDerivAt_theta hBdual (one_div_pos.mpr ht)).comp t hd_inv
  have hdR_fn : HasDerivAt (fun s : ℝ => s ^ (-(n : ℝ) / 2) * theta (dualBasis B) (1 / s))
      (((-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2 - 1)) * theta (dualBasis B) (1 / t) +
        t ^ (-(n : ℝ) / 2) * (-(M2 (dualBasis B) (1 / t) / (1 / t)) * (-(1 / t ^ 2)))) t :=
    hd_pow.mul hd_th
  -- LHS and RHS agree on the open neighborhood Ioi 0 of t.
  have heq : (fun s : ℝ => s ^ (-(n : ℝ) / 2) * theta (dualBasis B) (1 / s)) =ᶠ[𝓝 t] theta B := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (theta_poisson hB hs).symm
  have hdR : HasDerivAt (theta B)
      (((-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2 - 1)) * theta (dualBasis B) (1 / t) +
        t ^ (-(n : ℝ) / 2) * (-(M2 (dualBasis B) (1 / t) / (1 / t)) * (-(1 / t ^ 2)))) t :=
    hdR_fn.congr_of_eventuallyEq heq.symm
  have huniq : -(M2 B t / t) =
      ((-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2 - 1)) * theta (dualBasis B) (1 / t) +
        t ^ (-(n : ℝ) / 2) * (-(M2 (dualBasis B) (1 / t) / (1 / t)) * (-(1 / t ^ 2))) :=
    hdL.unique hdR
  have hpow_sub : t ^ (-(n : ℝ) / 2 - 1) = t ^ (-(n : ℝ) / 2) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  rw [hpow_sub] at huniq
  have hpoiss : t ^ (-(n : ℝ) / 2) * theta (dualBasis B) (1 / t) = theta B t :=
    (theta_poisson hB ht).symm
  have hmul := congrArg (fun x => -t * x) huniq
  have hsimpL : -t * -(M2 B t / t) = M2 B t := by field_simp [ht_ne]
  have hsimpR : -t * (((-(n : ℝ) / 2) * (t ^ (-(n : ℝ) / 2) / t)) * theta (dualBasis B) (1 / t) +
      t ^ (-(n : ℝ) / 2) * (-(M2 (dualBasis B) (1 / t) / (1 / t)) * (-(1 / t ^ 2)))) =
      ((n : ℝ) / 2) * (t ^ (-(n : ℝ) / 2) * theta (dualBasis B) (1 / t)) -
        t ^ (-(n : ℝ) / 2) * M2 (dualBasis B) (1 / t) := by
    field_simp [ht_ne]
    ring
  rw [hsimpL, hsimpR, hpoiss] at hmul
  linarith

/-! ### Elementary lower bound on `M2` from shortest-vector length -/

/-- If every nonzero lattice vector has squared norm at least `L²`, then
`π t L² (Θ_B(t) - 1) ≤ M₂(B, t)`. -/
theorem M2_ge_pi_mul_Lsq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {t L : ℝ} (ht : 0 < t)
    (hL : ∀ z : Fin n → ℤ, z ≠ 0 → L ^ 2 ≤ sqNorm (B.mulVec (fun i => (z i : ℝ)))) :
    Real.pi * t * L ^ 2 * (theta B t - 1) ≤ M2 B t := by
  have hs_th := summable_exp_theta hB ht
  have hs_M2 := summable_M2 hB ht
  have hth_split : theta B t - 1 =
      ∑' z : Fin n → ℤ, if z = 0 then (0 : ℝ) else
        Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))) := by
    have h0 := hs_th.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)
    have hterm0 : Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ)))) = 1 := by
      have hz0 : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
      rw [hz0, Matrix.mulVec_zero, sqNorm, dot_zero_left, mul_zero, Real.exp_zero]
    rw [theta, h0, hterm0]
    ring
  have hM2_split : M2 B t =
      ∑' z : Fin n → ℤ, if z = 0 then (0 : ℝ) else
        (Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))) *
          Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))) := by
    unfold M2
    refine tsum_congr fun z => ?_
    split_ifs with hz
    · subst hz
      have hz0 : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
      rw [hz0, Matrix.mulVec_zero, sqNorm, dot_zero_left, mul_zero, zero_mul]
    · rfl
  rw [hth_split, hM2_split, ← tsum_mul_left]
  have hs_lhs : Summable (fun z : Fin n → ℤ =>
      Real.pi * t * L ^ 2 *
        if z = 0 then (0 : ℝ) else
          Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))))) := by
    refine (hs_th.mul_left (Real.pi * t * L ^ 2)).of_nonneg_of_le (fun z => ?_) (fun z => ?_)
    · split_ifs
      · simp
      · exact mul_nonneg (by positivity) (Real.exp_nonneg _)
    · split_ifs
      · rw [mul_zero]; exact mul_nonneg (by positivity) (Real.exp_nonneg _)
      · exact le_rfl
  have hs_rhs : Summable (fun z : Fin n → ℤ =>
      if z = 0 then (0 : ℝ) else
        (Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))) *
          Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))))) := by
    refine hs_M2.congr fun z => ?_
    split_ifs with hz
    · subst hz
      have hz0 : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
      rw [hz0, Matrix.mulVec_zero, sqNorm, dot_zero_left, mul_zero, zero_mul]
    · rfl
  refine hs_lhs.tsum_le_tsum (fun z => ?_) hs_rhs
  split_ifs with hz
  · simp
  · have hpt : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht.le
    have h1 : Real.pi * t * L ^ 2 ≤ Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))) :=
      mul_le_mul_of_nonneg_left (hL z hz) hpt
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)

end StableTheta
