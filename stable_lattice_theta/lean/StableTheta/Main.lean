import StableTheta.LatticeDefs
import StableTheta.Poisson
import StableTheta.Variational
import StableTheta.ElementaryProof
import StableTheta.Barrier32
import StableTheta.CylindricalCert

/-!
# End-to-End Formalization of the Exact Regev–Stephens-Davidowitz Stable-Lattice Theta Conjecture

This module wires together all six verified components (`LatticeDefs`, `Poisson`,
`Variational`, `ElementaryProof`, `Barrier32`, `CylindricalCert`) to establish the
unconditional top-level theorems:

1. **Theorem A (`stable_theta_le_all_t`)**: For all dimensions `1 ≤ n ≤ 7`, every
   stable lattice `B`, and every `t > 0`,
   `theta B t ≤ thetaZn n t ∧ (theta B t = thetaZn n t ↔ IsOrthEquiv B 1)`.
2. **Cylindrical `(2, 1)` Fourier–Poisson Identity (`cylindrical_poisson_21`)**:
   Exact Poisson summation identity for all 6 `(2, 1)` Laguerre basis polynomials
   obtained by differentiating `theta_shifted_poisson` along the 2-parameter
   anisotropic scaling family `A(α, β) * B`.
3. **Theorem B (`stable_theta_le_t1_le_24`)**: For all dimensions `1 ≤ n ≤ 24` and
   every stable lattice `B`,
   `theta B 1 ≤ thetaZn n 1 ∧ (theta B 1 = thetaZn n 1 ↔ IsOrthEquiv B 1)`.
4. **Theorem C (`universal_dual_shortest_vector_of_strictlyStable_max`)**:
   For ANY dimension `n ≥ 2`, `t > 0`, and strictly stable local maximizer `B₀`,
   every nonzero dual lattice vector has squared length at least
   `π t / (√((n - 1)/n) + √((n + 2)/(2n)))²`.
5. **Re-export of Theorem D (`Barrier32.extremal_32_strict_local_max_hessian`)**.
-/

open scoped BigOperators Matrix Real Topology
open Set

namespace StableTheta

/-! ### Section 1: Common Helpers (Duality, Polynomial-Weighted Summability, Theta Lower Bounds) -/

/-- Orthogonal-unimodular equivalence to `1` is invariant under passing to the dual basis. -/
lemma isOrthEquiv_dualBasis_one_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    IsOrthEquiv (dualBasis B) 1 ↔ IsOrthEquiv B 1 := by
  have hfwd : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.det ≠ 0 →
      IsOrthEquiv M 1 → IsOrthEquiv (dualBasis M) 1 := by
    intro M hM ⟨Q, U, hQ, hU, hEq⟩
    obtain ⟨V, hUV, hVU, hV⟩ := int_unit_exists_inv hU
    refine ⟨Q, Vᵀ, hQ, by rwa [Matrix.det_transpose], ?_⟩
    have hMV : Mᵀ * (Q * Vᵀ.map (Int.cast : ℤ → ℝ)) = 1 := by
      have hmap : (U * V).map (Int.cast : ℤ → ℝ) =
          U.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) := by
        ext i j; simp [Matrix.mul_apply]
      have hUV_R : U.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) = 1 := by
        rw [← hmap, hUV]; ext i j; simp [Matrix.one_apply]
      have hUV_R_T : (U.map (Int.cast : ℤ → ℝ))ᵀ * Vᵀ.map (Int.cast : ℤ → ℝ) = 1 := by
        have hVt : Vᵀ.map (Int.cast : ℤ → ℝ) = (V.map (Int.cast : ℤ → ℝ))ᵀ := by
          ext i j; simp
        rw [hVt, ← Matrix.transpose_mul]
        have hVU_R : V.map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) = 1 := by
          have hm : (V * U).map (Int.cast : ℤ → ℝ) =
              V.map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) := by
            ext i j; simp [Matrix.mul_apply]
          rw [← hm, hVU]; ext i j; simp [Matrix.one_apply]
        rw [hVU_R, Matrix.transpose_one]
      rw [hEq, Matrix.mul_one, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, hUV_R_T]
    have hunit : IsUnit Mᵀ.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM
    calc
      dualBasis M = ((Mᵀ)⁻¹ * Mᵀ) * dualBasis M := by
        rw [Matrix.nonsing_inv_mul Mᵀ hunit, Matrix.one_mul]
      _ = (Mᵀ)⁻¹ * (Mᵀ * dualBasis M) := Matrix.mul_assoc _ _ _
      _ = (Mᵀ)⁻¹ := by rw [transpose_mul_dualBasis hM, Matrix.mul_one]
      _ = (Mᵀ)⁻¹ * (Mᵀ * (Q * Vᵀ.map (Int.cast : ℤ → ℝ))) := by rw [hMV, Matrix.mul_one]
      _ = ((Mᵀ)⁻¹ * Mᵀ) * (Q * Vᵀ.map (Int.cast : ℤ → ℝ)) := (Matrix.mul_assoc _ _ _).symm
      _ = Q * 1 * Vᵀ.map (Int.cast : ℤ → ℝ) := by
        rw [Matrix.nonsing_inv_mul Mᵀ hunit, Matrix.one_mul, Matrix.mul_one]
  exact ⟨fun h => by
    have h1 := hfwd (dualBasis_det_ne_zero hB) h
    rwa [dualBasis_dualBasis hB] at h1, hfwd hB⟩

/-- Dual basis of the identity matrix is the identity matrix. -/
lemma dualBasis_one (n : ℕ) :
    dualBasis (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := transpose_mul_dualBasis (B := (1 : Matrix (Fin n) (Fin n) ℝ)) (by rw [Matrix.det_one]; exact one_ne_zero)
  rwa [Matrix.transpose_one, Matrix.one_mul] at h

/-- Functional equation for the cubic lattice theta function `thetaZn`. -/
lemma thetaZn_poisson (n : ℕ) {t : ℝ} (ht : 0 < t) :
    thetaZn n t = t ^ (-(n : ℝ) / 2) * thetaZn n (1 / t) := by
  rw [← theta_one_eq_thetaZn ht, ← theta_one_eq_thetaZn (one_div_pos.mpr ht)]
  have hp := theta_poisson (B := (1 : Matrix (Fin n) (Fin n) ℝ)) (by rw [Matrix.det_one, abs_one]) ht
  rwa [dualBasis_one n] at hp

/-- If `B₀` maximizes `theta · t` over stable lattices, then `dualBasis B₀` maximizes
`theta · (1 / t)` over stable lattices. -/
lemma dualBasis_max_of_max {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStable n B₀)
    {t : ℝ} (ht : 0 < t)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t) :
    ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B →
      theta B (1 / t) ≤ theta (dualBasis B₀) (1 / t) := by
  intro B hB
  have h1 := hmax (dualBasis B) (isStable_dualBasis hB)
  rw [theta_poisson (isStable_dualBasis hB).1 ht, dualBasis_dualBasis hB.det_ne_zero,
    theta_poisson hB₀.1 ht] at h1
  exact le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos ht _)

/-- Elementary bound: for any `k : ℕ`, `a > 0`, `r ≥ 0`,
`r ^ k * exp (-a * r) ≤ (k! / (a / 2) ^ k) * exp (-(a / 2) * r)`. -/
lemma pow_mul_exp_neg_le (k : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r ^ k * Real.exp (-a * r) ≤
      ((Nat.factorial k : ℝ) / (a / 2) ^ k) * Real.exp (-(a / 2) * r) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hterm : ((a / 2) * r) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((a / 2) * r) :=
    Real.pow_div_factorial_le_exp ((a / 2) * r) (mul_nonneg ha2.le hr) k
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hrk : r ^ k ≤ ((Nat.factorial k : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * r) := by
    rw [mul_pow, div_le_iff₀ hfact_pos] at hterm
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha2 k)]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hrk (Real.exp_nonneg (-a * r))
  have hexp : Real.exp ((a / 2) * r) * Real.exp (-a * r) = Real.exp (-(a / 2) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_assoc, hexp] at hmul
  exact hmul

/-- Polynomial-weighted lattice Gaussian series are summable for any `k : ℕ`, invertible `B`, `t > 0`. -/
lemma summable_sqNorm_pow_mul_exp {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Summable (fun z : Fin n → ℤ =>
      sqNorm (B.mulVec (fun i => (z i : ℝ))) ^ k *
        Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))))) := by
  let C : ℝ := (Nat.factorial k : ℝ) / (Real.pi * t / 2) ^ k
  have hdom : Summable (fun z : Fin n → ℤ =>
      C * Real.exp (-Real.pi * (t / 2) * sqNorm (B.mulVec (fun i => (z i : ℝ))))) :=
    (summable_exp_theta hB (half_pos ht)).mul_left C
  refine Summable.of_nonneg_of_le
    (fun z => mul_nonneg (pow_nonneg (sqNorm_nonneg _) k) (Real.exp_nonneg _))
    (fun z => ?_) hdom
  have h1 := pow_mul_exp_neg_le k (mul_pos Real.pi_pos ht)
    (sqNorm_nonneg (B.mulVec (fun i => (z i : ℝ))))
  have heq1 : -Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ))) =
      -(Real.pi * t) * sqNorm (B.mulVec (fun i => (z i : ℝ))) := by ring
  have heq2 : -Real.pi * (t / 2) * sqNorm (B.mulVec (fun i => (z i : ℝ))) =
      -(Real.pi * t / 2) * sqNorm (B.mulVec (fun i => (z i : ℝ))) := by ring
  rw [heq1, heq2]
  exact h1

/-- Cauchy–Schwarz for a unit vector `e`: `(dot v e)^2 ≤ sqNorm v`. -/
lemma dot_sq_le_sqNorm {n : ℕ} {e : Fin n → ℝ} (he : sqNorm e = 1) (v : Fin n → ℝ) :
    (dot v e) ^ 2 ≤ sqNorm v := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v e
  have he' : ∑ i : Fin n, e i ^ 2 = 1 := by rwa [← sqNorm_eq_sum_sq]
  rw [dot, sqNorm_eq_sum_sq]
  simpa only [he', mul_one] using h1

/-- Summability of any product `(dot v e)^(2a) * (sqNorm v - (dot v e)^2)^b * exp(-π t sqNorm v)`. -/
lemma summable_cylindrical_monomial {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {e : Fin n → ℝ} (he : sqNorm e = 1) {t : ℝ} (ht : 0 < t) (a b : ℕ) :
    Summable (fun z : Fin n → ℤ =>
      let v := B.mulVec (fun i => (z i : ℝ))
      (dot v e) ^ (2 * a) * (sqNorm v - (dot v e) ^ 2) ^ b *
        Real.exp (-Real.pi * t * sqNorm v)) := by
  refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_)
    (summable_sqNorm_pow_mul_exp hB ht (a + b))
  · set v := B.mulVec (fun i => (z i : ℝ))
    have h1 : 0 ≤ (dot v e) ^ (2 * a) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) a
    have h2 : 0 ≤ (sqNorm v - (dot v e) ^ 2) ^ b := pow_nonneg (sub_nonneg.mpr (dot_sq_le_sqNorm he v)) b
    exact mul_nonneg (mul_nonneg h1 h2) (Real.exp_nonneg _)
  · set v := B.mulVec (fun i => (z i : ℝ))
    have h1 : (dot v e) ^ (2 * a) ≤ sqNorm v ^ a := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (dot_sq_le_sqNorm he v) a
    have h2 : (sqNorm v - (dot v e) ^ 2) ^ b ≤ sqNorm v ^ b :=
      pow_le_pow_left₀ (sub_nonneg.mpr (dot_sq_le_sqNorm he v)) (by linarith [sq_nonneg (dot v e)]) b
    have hprod : (dot v e) ^ (2 * a) * (sqNorm v - (dot v e) ^ 2) ^ b ≤ sqNorm v ^ (a + b) := by
      rw [pow_add]
      exact mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr (dot_sq_le_sqNorm he v)) b)
        (pow_nonneg (sqNorm_nonneg v) a)
    exact mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)

/-- Lower bound `1 + 2 * exp (-π t) ≤ ∑' k : ℤ, exp (-π t k^2)`. -/
lemma theta1D_ge_one_add_two_exp {t : ℝ} (ht : 0 < t) :
    1 + 2 * Real.exp (-Real.pi * t) ≤ ∑' k : ℤ, Real.exp (-Real.pi * t * (k : ℝ) ^ 2) := by
  have hs := summable_exp_neg_pi_mul_sq ht
  have hle := hs.sum_le_tsum ({0, 1, -1} : Finset ℤ) (fun _ _ => Real.exp_nonneg _)
  have hfin : ∑ k ∈ ({0, 1, -1} : Finset ℤ), Real.exp (-Real.pi * t * (k : ℝ) ^ 2) =
      1 + 2 * Real.exp (-Real.pi * t) := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  linarith

/-- Lower bound `(1 + 2 * exp (-π t)) ^ n ≤ thetaZn n t`. -/
lemma thetaZn_ge_one_add_two_exp_pow (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 + 2 * Real.exp (-Real.pi * t)) ^ n ≤ thetaZn n t :=
  pow_le_pow_left₀ (by positivity) (theta1D_ge_one_add_two_exp ht) n

/-- Lower bound `(theta0Q : ℝ) ^ n ≤ thetaZn n 1`. -/
lemma thetaZn_one_ge_theta0Q_pow (n : ℕ) :
    (CylindricalCert.theta0Q : ℝ) ^ n ≤ thetaZn n 1 := by
  have hs := summable_exp_neg_pi_mul_sq zero_lt_one
  have hle := hs.sum_le_tsum ({0, 1, -1, 2, -2} : Finset ℤ) (fun _ _ => Real.exp_nonneg _)
  have hfin : ∑ k ∈ ({0, 1, -1, 2, -2} : Finset ℤ), Real.exp (-Real.pi * 1 * (k : ℝ) ^ 2) =
      1 + 2 * Real.exp (-Real.pi) + 2 * Real.exp (-4 * Real.pi) := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Int.reduceNeg, Int.reduceEq, or_self,
      not_false_eq_true, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
    have h1 : -Real.pi * 1 * (1 : ℝ) ^ 2 = -Real.pi := by ring
    have h2 : -Real.pi * 1 * (-1 : ℝ) ^ 2 = -Real.pi := by ring
    have h3 : -Real.pi * 1 * (2 : ℝ) ^ 2 = -4 * Real.pi := by ring
    have h4 : -Real.pi * 1 * (-2 : ℝ) ^ 2 = -4 * Real.pi := by ring
    rw [h1, h2, h3, h4]
    simp; ring
  have h1d : (CylindricalCert.theta0Q : ℝ) ≤ ∑' k : ℤ, Real.exp (-Real.pi * 1 * (k : ℝ) ^ 2) :=
    le_trans (le_of_lt CylindricalCert.theta3_gt_theta0) (by linarith)
  have hq_nn : (0 : ℝ) ≤ (CylindricalCert.theta0Q : ℝ) := by norm_num [CylindricalCert.theta0Q]
  exact pow_le_pow_left₀ hq_nn h1d n

/-! ### Section 2: Wiring `Variational` into `ElementaryProof.M2_lower_of_critical_hessian` -/

/-- At any strictly stable maximizer `B₀` (`n ≥ 2`, `t > 0`) with shortest vector `z₀ ≠ 0`
of length `L > 0`, `theta B₀ t - 1 > 2 exp(-π t L²)` and the Cauchy–Schwarz lower bound
on `M2 B₀ t` holds. -/
lemma M2_cs_lower_of_strictlyStable_max {n : ℕ} (hn : 2 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t L : ℝ} (ht : 0 < t) (hL_pos : 0 < L)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t)
    {z₀ : Fin n → ℤ} (hz₀_ne : z₀ ≠ 0)
    (hz₀_len : sqNorm (B₀.mulVec (fun i => (z₀ i : ℝ))) = L ^ 2) :
    2 * Real.exp (-Real.pi * t * L ^ 2) < theta B₀ t - 1 ∧
    ((n : ℝ) - 1) * (Real.pi * t * L ^ 2) ^ 2 *
      (2 * Real.exp (-Real.pi * t * L ^ 2) +
        (2 * Real.exp (-Real.pi * t * L ^ 2)) ^ 2 /
          ((theta B₀ t - 1) - 2 * Real.exp (-Real.pi * t * L ^ 2))) ≤ M2 B₀ t := by
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  let v₀ : Fin n → ℝ := B₀.mulVec (fun i => (z₀ i : ℝ))
  let e : Fin n → ℝ := L⁻¹ • v₀
  have he : sqNorm e = 1 := by
    simp only [e, sqNorm, dot_smul_left, dot_smul_right]
    change L⁻¹ * (L⁻¹ * sqNorm v₀) = 1
    rw [hz₀_len]; field_simp [ne_of_gt hL_pos]
  have hneg_ne : z₀ ≠ -z₀ := by
    intro h
    apply hz₀_ne
    funext i
    have hi := congr_fun h i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢
    omega
  have hneg0 : -z₀ ≠ 0 := neg_ne_zero.mpr hz₀_ne
  -- Index set of remaining nonzero lattice vectors: z ∉ {0, z₀, -z₀}.
  let S3 : Finset (Fin n → ℤ) := {0, z₀, -z₀}
  have hS3_sum : ∀ f : (Fin n → ℤ) → ℝ,
      ∑ z ∈ S3, f z = f 0 + f z₀ + f (-z₀) := by
    intro f
    simp only [S3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, hz₀_ne.symm, hneg0.symm, hneg_ne, or_self, not_false_eq_true]
    ring
  let ι := {z : Fin n → ℤ // z ∉ S3}
  let p : ι → ℝ := fun z =>
    Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z.1 i : ℝ))))
  let u : ι → ℝ := fun z =>
    let v := B₀.mulVec (fun i => (z.1 i : ℝ))
    Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
      (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))
  -- Helper: split a summable function on `Fin n → ℤ` into `S3` and `ι`.
  have hsplit : ∀ f : (Fin n → ℤ) → ℝ, Summable f →
      Summable (fun z : ι => f z.1) ∧
      (∑' z : Fin n → ℤ, f z) = f 0 + f z₀ + f (-z₀) + ∑' z : ι, f z.1 := by
    intro f hf
    have hsub : Summable (fun z : ι => f z.1) := hf.subtype _
    have h1 := hf.sum_add_tsum_compl (s := S3)
    rw [hS3_sum f] at h1
    exact ⟨hsub, h1.symm⟩
  -- Values at 0, z₀, -z₀.
  have hv0 : B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by
    have : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
    rw [this, Matrix.mulVec_zero]
  have hv_neg : B₀.mulVec (fun i => ((-z₀) i : ℝ)) = -v₀ := by
    have : (fun i : Fin n => ((-z₀) i : ℝ)) = -(fun i : Fin n => (z₀ i : ℝ)) := by ext i; simp
    rw [this, Matrix.mulVec_neg]
  have hdot_v0 : dot v₀ e = L := by
    simp only [e, dot_smul_right]
    change L⁻¹ * sqNorm v₀ = L
    rw [hz₀_len]; field_simp [ne_of_gt hL_pos]
  have hdot_neg : dot (-v₀) e = -L := by rw [dot_neg_left, hdot_v0]
  -- 1. Weight sum: ∑' i : ι, p i = (theta B₀ t - 1) - 2 exp(-π t L²).
  obtain ⟨hp_sum, hp_split⟩ := hsplit _ (summable_exp_theta hB₀ne ht)
  have hp_tot : ∑' z : ι, p z = (theta B₀ t - 1) - 2 * Real.exp (-Real.pi * t * L ^ 2) := by
    change ∑' z : ι, Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z.1 i : ℝ)))) = _
    have h0 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ)))) = 1 := by
      rw [hv0, sqNorm, dot_zero_left, mul_zero, Real.exp_zero]
    have h1 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z₀ i : ℝ)))) =
        Real.exp (-Real.pi * t * L ^ 2) := by rw [hz₀_len]
    have h2 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => ((-z₀) i : ℝ)))) =
        Real.exp (-Real.pi * t * L ^ 2) := by rw [hv_neg, sqNorm_neg, hz₀_len]
    change theta B₀ t = _ at hp_split
    rw [h0, h1, h2] at hp_split
    linarith
  -- Show 2 * exp(-π t L²) < theta B₀ t - 1 using z = 2 • z₀ ∈ ι.
  have hS_gt : 2 * Real.exp (-Real.pi * t * L ^ 2) < theta B₀ t - 1 := by
    let z2 : Fin n → ℤ := (2 : ℤ) • z₀
    have hz2_mem : z2 ∉ S3 := by
      simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; apply hz₀_ne; funext i
        have hi := congr_fun h i; simp only [z2, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; omega
      · intro h; apply hz₀_ne; funext i
        have hi := congr_fun h i; simp only [z2, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; omega
      · intro h; apply hz₀_ne; funext i
        have hi := congr_fun h i; simp only [z2, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega
    have hpos_term : 0 < p ⟨z2, hz2_mem⟩ := Real.exp_pos _
    have hsum_pos : 0 < ∑' z : ι, p z :=
      lt_of_lt_of_le hpos_term (hp_sum.le_tsum ⟨z2, hz2_mem⟩ fun _ _ => Real.exp_nonneg _)
    linarith
  refine ⟨hS_gt, ?_⟩
  -- 2. First moment (eutaxy): summability and split.
  have hpu_all_sum : Summable (fun z : Fin n → ℤ =>
      let v := B₀.mulVec (fun i => (z i : ℝ))
      Real.exp (-Real.pi * t * sqNorm v) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)))) := by
    have h1 := (summable_cylindrical_monomial hB₀ne he ht 1 0).mul_left
      (Real.pi * t * (((n : ℝ) - 1) / (n : ℝ)))
    have h2 := (summable_cylindrical_monomial hB₀ne he ht 0 1).mul_left (Real.pi * t * (1 / (n : ℝ)))
    refine (h1.sub h2).congr fun z => ?_
    simp only [mul_one, pow_zero, pow_one, one_mul, mul_zero]; ring
  obtain ⟨hpu_sum, hpu_split⟩ := hsplit _ hpu_all_sum
  have hcrit : 2 * Real.exp (-Real.pi * t * L ^ 2) *
      (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) + ∑' z : ι, p z * u z = 0 := by
    have heut := eutaxy_of_strictlyStable_max (by omega) hB₀ ht hmax he
    have htot0 : (∑' z : Fin n → ℤ,
        let v := B₀.mulVec (fun i => (z i : ℝ))
        Real.exp (-Real.pi * t * sqNorm v) *
          (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
            (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)))) = 0 := by
      have hrew : ∀ z : Fin n → ℤ,
          let v := B₀.mulVec (fun i => (z i : ℝ))
          Real.exp (-Real.pi * t * sqNorm v) *
            (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
              (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) =
          (Real.pi * t) * (((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
            (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)) *
            Real.exp (-Real.pi * t * sqNorm v)) := fun z => by ring
      simp_rw [hrew, tsum_mul_left, heut, mul_zero]
    rw [htot0] at hpu_split
    have ht0 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ)))) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) -
            (dot (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) e) ^ 2))) = 0 := by
      rw [hv0, sqNorm, dot_zero_left, dot_zero_left]; simp
    have ht1 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z₀ i : ℝ)))) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => (z₀ i : ℝ))) e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => (z₀ i : ℝ))) -
            (dot (B₀.mulVec (fun i => (z₀ i : ℝ))) e) ^ 2))) =
        Real.exp (-Real.pi * t * L ^ 2) * (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) := by
      change Real.exp (-Real.pi * t * sqNorm v₀) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v₀ e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm v₀ - (dot v₀ e) ^ 2))) = _
      rw [hz₀_len, hdot_v0]; ring
    have ht2 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => ((-z₀) i : ℝ)))) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => ((-z₀) i : ℝ))) e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => ((-z₀) i : ℝ))) -
            (dot (B₀.mulVec (fun i => ((-z₀) i : ℝ))) e) ^ 2))) =
        Real.exp (-Real.pi * t * L ^ 2) * (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) := by
      rw [hv_neg, sqNorm_neg, hz₀_len, hdot_neg]; ring
    rw [ht0, ht1, ht2] at hpu_split
    linarith
  -- 3. Second moment (directional Hessian): summability and split.
  have hpu2_all_sum : Summable (fun z : Fin n → ℤ =>
      let v := B₀.mulVec (fun i => (z i : ℝ))
      Real.exp (-Real.pi * t * sqNorm v) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2) := by
    have h1 := (summable_cylindrical_monomial hB₀ne he ht 2 0).mul_left
      ((Real.pi * t) ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2)
    have h2 := (summable_cylindrical_monomial hB₀ne he ht 1 1).mul_left
      (2 * (Real.pi * t) ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) * (1 / (n : ℝ)))
    have h3 := (summable_cylindrical_monomial hB₀ne he ht 0 2).mul_left
      ((Real.pi * t) ^ 2 * (1 / (n : ℝ)) ^ 2)
    refine ((h1.sub h2).add h3).congr fun z => ?_
    simp only [pow_zero, pow_one, mul_one, one_mul, mul_zero]; ring
  obtain ⟨hpu2_sum, hpu2_split⟩ := hsplit _ hpu2_all_sum
  have hhess : 2 * Real.exp (-Real.pi * t * L ^ 2) *
      (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) ^ 2 +
      ∑' z : ι, p z * u z ^ 2 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 * M2 B₀ t := by
    have hax := axis_hessian_le_zero_of_strictlyStable_max (by omega) hB₀ ht hmax he
    have htot_eq : (∑' z : Fin n → ℤ,
        let v := B₀.mulVec (fun i => (z i : ℝ))
        Real.exp (-Real.pi * t * sqNorm v) *
          (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
            (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2) =
        ∑' z : Fin n → ℤ,
        let v := B₀.mulVec (fun i => (z i : ℝ))
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2 *
          Real.exp (-Real.pi * t * sqNorm v) := tsum_congr fun z => by ring
    have ht0 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ)))) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) -
            (dot (B₀.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) e) ^ 2))) ^ 2 = 0 := by
      rw [hv0, sqNorm, dot_zero_left, dot_zero_left]; simp
    have ht1 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z₀ i : ℝ)))) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => (z₀ i : ℝ))) e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => (z₀ i : ℝ))) -
            (dot (B₀.mulVec (fun i => (z₀ i : ℝ))) e) ^ 2))) ^ 2 =
        Real.exp (-Real.pi * t * L ^ 2) * (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) ^ 2 := by
      change Real.exp (-Real.pi * t * sqNorm v₀) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v₀ e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm v₀ - (dot v₀ e) ^ 2))) ^ 2 = _
      rw [hz₀_len, hdot_v0]; ring
    have ht2 : Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => ((-z₀) i : ℝ)))) *
        (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => ((-z₀) i : ℝ))) e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => ((-z₀) i : ℝ))) -
            (dot (B₀.mulVec (fun i => ((-z₀) i : ℝ))) e) ^ 2))) ^ 2 =
        Real.exp (-Real.pi * t * L ^ 2) * (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) ^ 2 := by
      rw [hv_neg, sqNorm_neg, hz₀_len, hdot_neg]; ring
    rw [ht0, ht1, ht2] at hpu2_split
    linarith
  exact ElementaryProof.M2_lower_of_critical_hessian n hn t L (theta B₀ t - 1) (M2 B₀ t)
    hS_gt p u (fun _ => Real.exp_nonneg _) hp_sum hpu_sum hpu2_sum hp_tot hcrit hhess

/-! ### Section 3: Theorem A (`stable_theta_le_all_t`) for `1 ≤ n ≤ 7`, all `t > 0` -/

/-- No strictly stable global maximizer exists in dimensions `2 ≤ m ≤ 7` for any `t ≥ 1`. -/
lemma no_strictlyStable_max_le_7 {m : ℕ} (hm2 : 2 ≤ m) (hm7 : m ≤ 7) {t : ℝ} (ht : 1 ≤ t) :
    ¬ ∃ B₀ : Matrix (Fin m) (Fin m) ℝ,
        IsStrictlyStable m B₀ ∧
        (∀ B : Matrix (Fin m) (Fin m) ℝ, IsStable m B → theta B t ≤ theta B₀ t) ∧
        thetaZn m t ≤ theta B₀ t := by
  rintro ⟨B₀, hB₀, hmax, hge⟩
  have ht_pos : 0 < t := by linarith
  have ht_le : t ≤ ((m : ℝ) + 2) / (2 * Real.pi) :=
    ersd_t_le_of_strictlyStable_max hm2 hB₀ ht_pos hmax
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  by_cases hm4 : m ≤ 4
  · have hm4r : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    have hlt : ((m : ℝ) + 2) / (2 * Real.pi) < 1 := by
      rw [div_lt_one (by positivity : 0 < 2 * Real.pi)]; linarith
    linarith
  -- Now m ∈ {5, 6, 7}. Extract primal and dual shortest vectors!
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  have hB₀d : IsStrictlyStable m (dualBasis B₀) := isStrictlyStable_dualBasis hB₀
  have hB₀dne : (dualBasis B₀).det ≠ 0 := hB₀d.isStable.det_ne_zero
  obtain ⟨z₀, L, hz₀_ne, hL_pos, hL_eq, hL_min⟩ :=
    exists_shortest_vector_length (by omega) hB₀ne
  obtain ⟨w₀, L_star, hw₀_ne, hLs_pos, hLs_eq, hLs_min⟩ :=
    exists_shortest_vector_length (by omega) hB₀dne
  have hL_ge : 1 ≤ L := by
    have h1 : 1 ≤ L ^ 2 := by rw [← hL_eq]; exact sqNorm_ge_one_of_isStable hB₀.isStable hz₀_ne
    nlinarith
  have hLs_ge : 1 ≤ L_star := by
    have h1 : 1 ≤ L_star ^ 2 := by rw [← hLs_eq]; exact sqNorm_ge_one_of_isStable hB₀d.isStable hw₀_ne
    nlinarith
  have hL_le : L ^ 2 ≤ ((m : ℝ) + 2) / (2 * Real.pi * t) :=
    ersd_Lsq_le_of_strictlyStable_max hm2 hB₀ ht_pos hmax hL_min
  obtain ⟨hS, hM2_cs⟩ :=
    M2_cs_lower_of_strictlyStable_max hm2 hB₀ ht_pos hL_pos hmax hz₀_ne hL_eq
  have hM2_triv : Real.pi * t * L ^ 2 * (theta B₀ t - 1) ≤ M2 B₀ t :=
    M2_ge_pi_mul_Lsq hB₀ne ht_pos hL_min
  have hM2_pois : M2 B₀ t + t ^ (-(m : ℝ) / 2) * M2 (dualBasis B₀) (1 / t) =
      ((m : ℝ) / 2) * (1 + (theta B₀ t - 1)) := by
    simpa [add_sub_cancel] using M2_poisson hB₀.1 ht_pos
  have hth_dual : theta (dualBasis B₀) (1 / t) = t ^ ((m : ℝ) / 2) * (1 + (theta B₀ t - 1)) := by
    have hp := theta_poisson hB₀.1 ht_pos
    have hmul : t ^ ((m : ℝ) / 2) * t ^ (-(m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht_pos, show (m : ℝ) / 2 + -(m : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc
      theta (dualBasis B₀) (1 / t)
          = (t ^ ((m : ℝ) / 2) * t ^ (-(m : ℝ) / 2)) * theta (dualBasis B₀) (1 / t) := by
            rw [hmul, one_mul]
      _ = t ^ ((m : ℝ) / 2) * theta B₀ t := by rw [mul_assoc, ← hp]
      _ = t ^ ((m : ℝ) / 2) * (1 + (theta B₀ t - 1)) := by ring
  have hM2_star_triv :
      (Real.pi * L_star ^ 2 / t) * (t ^ ((m : ℝ) / 2) * (1 + (theta B₀ t - 1)) - 1) ≤
        M2 (dualBasis B₀) (1 / t) := by
    have h1 := M2_ge_pi_mul_Lsq hB₀dne (one_div_pos.mpr ht_pos) hLs_min
    rw [hth_dual] at h1
    convert h1 using 2; ring
  have hm_cases : m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · exact ElementaryProof.contradiction_n5 t L L_star (theta B₀ t - 1) (M2 B₀ t)
      (M2 (dualBasis B₀) (1 / t)) ht (by norm_num at ht_le ⊢; exact ht_le) hL_ge
      (by norm_num at hL_le ⊢; exact hL_le)
      hLs_ge hS (by norm_num at hM2_cs ⊢; exact hM2_cs)
      hM2_triv (by norm_num at hM2_pois ⊢; exact hM2_pois)
      (by norm_num at hM2_star_triv ⊢; exact hM2_star_triv)
  · exact ElementaryProof.contradiction_n6 t L L_star (theta B₀ t - 1) (M2 B₀ t)
      (M2 (dualBasis B₀) (1 / t)) ht (by norm_num at ht_le ⊢; exact ht_le) hL_ge
      (by norm_num at hL_le ⊢; exact hL_le)
      hLs_ge hS (by norm_num at hM2_cs ⊢; exact hM2_cs)
      hM2_triv (by norm_num at hM2_pois ⊢; exact hM2_pois)
      (by norm_num at hM2_star_triv ⊢; exact hM2_star_triv)
  · have hS_lb : (1 + 2 * Real.exp (-Real.pi * t)) ^ 7 ≤ 1 + (theta B₀ t - 1) := by
      linarith [thetaZn_ge_one_add_two_exp_pow 7 ht_pos]
    have hmax_dual := dualBasis_max_of_max hB₀.isStable ht_pos hmax
    obtain ⟨hS_star_raw, hM2_star_cs_raw⟩ :=
      M2_cs_lower_of_strictlyStable_max (by omega) hB₀d (one_div_pos.mpr ht_pos) hLs_pos
        hmax_dual hw₀_ne hLs_eq
    rw [hth_dual] at hS_star_raw hM2_star_cs_raw
    have he1 : -Real.pi * L_star ^ 2 / t = -Real.pi * (1 / t) * L_star ^ 2 := by ring
    have he2 : Real.pi * L_star ^ 2 / t = Real.pi * (1 / t) * L_star ^ 2 := by ring
    have hS_star : 2 * Real.exp (-Real.pi * L_star ^ 2 / t) <
        t ^ ((7 : ℝ) / 2) * (1 + (theta B₀ t - 1)) - 1 := by
      rw [he1]; exact hS_star_raw
    have hM2_star_cs : 6 * (Real.pi * L_star ^ 2 / t) ^ 2 *
        (2 * Real.exp (-Real.pi * L_star ^ 2 / t) +
          (2 * Real.exp (-Real.pi * L_star ^ 2 / t)) ^ 2 /
            ((t ^ ((7 : ℝ) / 2) * (1 + (theta B₀ t - 1)) - 1) -
              2 * Real.exp (-Real.pi * L_star ^ 2 / t))) ≤ M2 (dualBasis B₀) (1 / t) := by
      rw [he1, he2]
      norm_num at hM2_star_cs_raw ⊢
      exact hM2_star_cs_raw
    exact ElementaryProof.contradiction_n7 t L L_star (theta B₀ t - 1) (M2 B₀ t)
      (M2 (dualBasis B₀) (1 / t)) ht (by norm_num at ht_le ⊢; exact ht_le) hL_ge
      (by norm_num at hL_le ⊢; exact hL_le)
      hLs_ge hS hS_star hS_lb (by norm_num at hM2_cs ⊢; exact hM2_cs)
      hM2_triv (by norm_num at hM2_pois ⊢; exact hM2_pois)
      (by norm_num at hM2_star_triv ⊢; exact hM2_star_triv) hM2_star_cs

/-- **End-to-End Theorem A (`stable_theta_le_all_t`)**:
For every dimension `1 ≤ n ≤ 7`, every stable lattice `B`, and every `t > 0`,
`theta B t ≤ thetaZn n t`, with equality if and only if `B` is orthogonal-unimodular
equivalent to `ℤⁿ`. -/
theorem stable_theta_le_all_t {n : ℕ} (_hn1 : 1 ≤ n) (hn7 : n ≤ 7)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsStable n B) {t : ℝ} (ht : 0 < t) :
    theta B t ≤ thetaZn n t ∧ (theta B t = thetaZn n t ↔ IsOrthEquiv B 1) := by
  by_cases ht1 : 1 ≤ t
  · exact stable_theta_of_no_strictlyStable_max n ht
      (fun m hm2 hmn => no_strictlyStable_max_le_7 hm2 (le_trans hmn hn7) ht1) B hB
  · push Not at ht1
    have hinv_ge : 1 ≤ 1 / t := (one_le_div ht).mpr ht1.le
    have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht
    have hdual := stable_theta_of_no_strictlyStable_max n hinv_pos
      (fun m hm2 hmn => no_strictlyStable_max_le_7 hm2 (le_trans hmn hn7) hinv_ge)
      (dualBasis B) (isStable_dualBasis hB)
    have hpow_pos : 0 < t ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos ht _
    rw [theta_poisson hB.1 ht, thetaZn_poisson n ht]
    refine ⟨mul_le_mul_of_nonneg_left hdual.1 hpow_pos.le, ?_⟩
    rw [mul_right_inj' (ne_of_gt hpow_pos), hdual.2, isOrthEquiv_dualBasis_one_iff hB.det_ne_zero]

/-! ### Section 4: 6-Term `(2, 1)` Cylindrical Fourier–Poisson Identity -/

/-- Two-parameter anisotropic scaling matrix along a unit vector `e`:
acts as `√α` on `ℝ e` and `√β` on `e^⊥`. -/
noncomputable def anisoMat {n : ℕ} (e : Fin n → ℝ) (α β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt β • (1 : Matrix (Fin n) (Fin n) ℝ) +
    (Real.sqrt α - Real.sqrt β) • Matrix.of (fun i j => e i * e j)

lemma anisoMat_transpose {n : ℕ} (e : Fin n → ℝ) (α β : ℝ) :
    (anisoMat e α β)ᵀ = anisoMat e α β := by
  ext i j
  simp [anisoMat, Matrix.one_apply, eq_comm, mul_comm]

lemma anisoMat_mulVec {n : ℕ} (e : Fin n → ℝ) (α β : ℝ) (v : Fin n → ℝ) :
    (anisoMat e α β).mulVec v =
      Real.sqrt β • v + ((Real.sqrt α - Real.sqrt β) * dot v e) • e := by
  funext i
  simp only [anisoMat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have houter : (Matrix.of (fun r j => e r * e j)).mulVec v i = e i * dot v e := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [houter]; ring

lemma sqNorm_anisoMat_mulVec {n : ℕ} {e : Fin n → ℝ} (he : sqNorm e = 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (v : Fin n → ℝ) :
    sqNorm ((anisoMat e α β).mulVec v) =
      α * (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2) := by
  rw [anisoMat_mulVec, sqNorm_add]
  have h1 : sqNorm (Real.sqrt β • v) = β * sqNorm v := by
    simp only [sqNorm, dot_smul_left, dot_smul_right]
    rw [← mul_assoc, Real.mul_self_sqrt hβ.le]
  have h2 : sqNorm (((Real.sqrt α - Real.sqrt β) * dot v e) • e) =
      ((Real.sqrt α - Real.sqrt β) * dot v e) ^ 2 := by
    simp only [sqNorm, dot_smul_left, dot_smul_right, show dot e e = 1 from he]; ring
  have h3 : dot (Real.sqrt β • v) (((Real.sqrt α - Real.sqrt β) * dot v e) • e) =
      Real.sqrt β * ((Real.sqrt α - Real.sqrt β) * dot v e) * dot v e := by
    simp only [dot_smul_left, dot_smul_right]; ring
  rw [h1, h2, h3]
  have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  nlinarith

lemma anisoMat_mul_inv {n : ℕ} {e : Fin n → ℝ} (he : sqNorm e = 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    anisoMat e α β * anisoMat e α⁻¹ β⁻¹ = 1 := by
  ext i j
  have hcol : (anisoMat e α β * anisoMat e α⁻¹ β⁻¹).mulVec (Pi.single j 1) i =
      (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (Pi.single j 1) i := by
    rw [← Matrix.mulVec_mulVec, anisoMat_mulVec, anisoMat_mulVec]
    set v : Fin n → ℝ := Pi.single j 1
    have hdot : dot (Real.sqrt β⁻¹ • v + ((Real.sqrt α⁻¹ - Real.sqrt β⁻¹) * dot v e) • e) e =
        Real.sqrt α⁻¹ * dot v e := by
      rw [dot_add_left, dot_smul_left, dot_smul_left, show dot e e = 1 from he]; ring
    rw [hdot, Matrix.one_mulVec]
    have hβ1 : Real.sqrt β * Real.sqrt β⁻¹ = 1 := by
      rw [← Real.sqrt_mul hβ.le, mul_inv_cancel₀ (ne_of_gt hβ), Real.sqrt_one]
    have hα1 : Real.sqrt α * Real.sqrt α⁻¹ = 1 := by
      rw [← Real.sqrt_mul hα.le, mul_inv_cancel₀ (ne_of_gt hα), Real.sqrt_one]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : Real.sqrt β * (Real.sqrt β⁻¹ * v i + (Real.sqrt α⁻¹ - Real.sqrt β⁻¹) * dot v e * e i) +
        (Real.sqrt α - Real.sqrt β) * (Real.sqrt α⁻¹ * dot v e) * e i =
        (Real.sqrt β * Real.sqrt β⁻¹) * v i +
        (Real.sqrt α * Real.sqrt α⁻¹ - Real.sqrt β * Real.sqrt β⁻¹) * dot v e * e i := by ring
    rw [hrew, hα1, hβ1]; ring
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol

lemma anisoMat_det {n : ℕ} (hn : 1 ≤ n) {e : Fin n → ℝ} (he : sqNorm e = 1)
    {α β : ℝ} (_hα : 0 < α) (hβ : 0 < β) :
    (anisoMat e α β).det = α ^ ((1 : ℝ) / 2) * β ^ (((n : ℝ) - 1) / 2) := by
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨Q, hQ_orth, hQ_e⟩ := exists_orth_mulVec_eq_smul_single i₀ e
  rw [he, Real.sqrt_one, one_smul] at hQ_e
  have hQ_conj : Q * anisoMat e α β * Qᵀ =
      Matrix.diagonal fun k => if k = i₀ then Real.sqrt α else Real.sqrt β := by
    have houter : Q * Matrix.of (fun i j => e i * e j) * Qᵀ =
        Matrix.of fun i j => (Q.mulVec e i) * (Q.mulVec e j) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [anisoMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, orth_mul_transpose hQ_orth, houter, hQ_e]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · subst hi; subst hj; simp
    · subst hi; simp [Ne.symm hj]
    · subst hj; simp [hi]
    · simp only [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, mul_zero, add_zero]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij]
  have hdet_conj : (Q * anisoMat e α β * Qᵀ).det = (anisoMat e α β).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm Q.det, mul_assoc, ← sq,
      orth_det_sq hQ_orth, mul_one]
  rw [← hdet_conj, hQ_conj, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  have hrest : (∏ x ∈ Finset.univ.erase i₀, if x = i₀ then Real.sqrt α else Real.sqrt β) =
      Real.sqrt β ^ (n - 1) := by
    have hcongr : ∀ x ∈ Finset.univ.erase i₀,
        (if x = i₀ then Real.sqrt α else Real.sqrt β) = Real.sqrt β := fun x hx => by
      simp [(Finset.mem_erase.mp hx).1]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [hrest, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (β ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hβ.le, Nat.cast_sub hn]
  congr 1; ring_nf

lemma dualBasis_anisoMat_mul {n : ℕ} (hn : 1 ≤ n) {e : Fin n → ℝ} (he : sqNorm e = 1)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    dualBasis (anisoMat e α β * B) = anisoMat e α⁻¹ β⁻¹ * dualBasis B := by
  have hAB_det : (anisoMat e α β * B).det ≠ 0 := by
    rw [Matrix.det_mul, anisoMat_det hn he hα hβ]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hα _))
      (ne_of_gt (Real.rpow_pos_of_pos hβ _))) hB
  have hunit : IsUnit (anisoMat e α β * B)ᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hAB_det
  have hprod : (anisoMat e α β * B)ᵀ * (anisoMat e α⁻¹ β⁻¹ * dualBasis B) = 1 := by
    rw [Matrix.transpose_mul, anisoMat_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (anisoMat e α β), anisoMat_mul_inv he hα hβ, Matrix.one_mul,
      transpose_mul_dualBasis hB]
  calc
    dualBasis (anisoMat e α β * B)
        = ((anisoMat e α β * B)ᵀ⁻¹ * (anisoMat e α β * B)ᵀ) * dualBasis (anisoMat e α β * B) := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    _ = (anisoMat e α β * B)ᵀ⁻¹ := by
          rw [Matrix.mul_assoc, transpose_mul_dualBasis hAB_det, Matrix.mul_one]
    _ = (anisoMat e α β * B)ᵀ⁻¹ * ((anisoMat e α β * B)ᵀ * (anisoMat e α⁻¹ β⁻¹ * dualBasis B)) := by
          rw [hprod, Matrix.mul_one]
    _ = anisoMat e α⁻¹ β⁻¹ * dualBasis B := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

/-- 2-parameter anisotropic Gaussian Poisson summation identity for unimodular `B` and unit `e`. -/
lemma anisotropic_poisson {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : |B.det| = 1)
    {e : Fin n → ℝ} (he : sqNorm e = 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∑' z : Fin n → ℤ,
      let v := B.mulVec (fun i => (z i : ℝ))
      Real.exp (-Real.pi * (α * (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
    α ^ (-(1 : ℝ) / 2) * β ^ (-((n : ℝ) - 1) / 2) *
      ∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        Real.exp (-Real.pi * (α⁻¹ * (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) := by
  have hBne : B.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hB; exact zero_ne_one hB
  have hAB_det : |(anisoMat e α β * B).det| = α ^ ((1 : ℝ) / 2) * β ^ (((n : ℝ) - 1) / 2) := by
    rw [Matrix.det_mul, abs_mul, hB, mul_one, anisoMat_det hn he hα hβ,
      abs_of_pos (mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hβ _))]
  have hAB_ne : (anisoMat e α β * B).det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hAB_det
    exact ne_of_gt (mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hβ _)) hAB_det.symm
  have hp := theta_shifted_poisson hAB_ne 0 zero_lt_one
  simp only [add_zero, dot_zero_right, mul_zero, Real.cos_zero, mul_one, Real.one_rpow,
    div_one] at hp
  rw [hAB_det, dualBasis_anisoMat_mul hn he hBne hα hβ] at hp
  have hinv : (α ^ ((1 : ℝ) / 2) * β ^ (((n : ℝ) - 1) / 2))⁻¹ =
      α ^ (-(1 : ℝ) / 2) * β ^ (-((n : ℝ) - 1) / 2) := by
    rw [mul_inv, ← Real.rpow_neg hα.le, ← Real.rpow_neg hβ.le, neg_div, neg_div]
  rw [hinv] at hp
  have hL : (∑' z : Fin n → ℤ,
      Real.exp (-Real.pi * sqNorm ((anisoMat e α β * B).mulVec (fun i => (z i : ℝ))))) =
      ∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        Real.exp (-Real.pi * (α * (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) := by
    refine tsum_congr fun z => ?_
    rw [← Matrix.mulVec_mulVec, sqNorm_anisoMat_mulVec he hα hβ]
  have hR : (∑' w : Fin n → ℤ,
      Real.exp (-Real.pi * sqNorm ((anisoMat e α⁻¹ β⁻¹ * dualBasis B).mulVec (fun i => (w i : ℝ))))) =
      ∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        Real.exp (-Real.pi * (α⁻¹ * (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) := by
    refine tsum_congr fun w => ?_
    rw [← Matrix.mulVec_mulVec, sqNorm_anisoMat_mulVec he (inv_pos.mpr hα) (inv_pos.mpr hβ)]
  rw [hL, hR] at hp
  exact hp

/-- Reusable 1-variable differentiation of `x ↦ ∑' z, P z * exp(-π (x * s z + c * r z))` at `x = 1`,
where `|P z| ≤ C * (sqNorm v)^k` and `s z + r z = sqNorm v`, `s z ≥ 0, r z ≥ 0`. -/
private lemma hasDerivAt_tsum_aniso_direct {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {e : Fin n → ℝ} (he : sqNorm e = 1) {c : ℝ} (hc : 0 < c)
    (P : (Fin n → ℤ) → ℝ) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ z, |P z| ≤ C * sqNorm (B.mulVec (fun i => (z i : ℝ))) ^ k) :
    HasDerivAt
      (fun x : ℝ => ∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        P z * Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))))
      (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        P z * (-Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))))
      1 := by
  let S : Set ℝ := Set.Ioo (1 / 2 : ℝ) 2
  have hS_open : IsOpen S := isOpen_Ioo
  have hS_pre : IsPreconnected S := isPreconnected_Ioo
  have h1_mem : (1 : ℝ) ∈ S := by simp [S]; norm_num
  obtain ⟨t0, ht0_pos, ht0_half, ht0_c⟩ : ∃ t0 : ℝ, 0 < t0 ∧ t0 ≤ 1 / 2 ∧ t0 ≤ c :=
    ⟨min (1 / 2) c, lt_min (by norm_num) hc, min_le_left _ _, min_le_right _ _⟩
  let g : (Fin n → ℤ) → ℝ → ℝ := fun z x =>
    let v := B.mulVec (fun i => (z i : ℝ))
    P z * Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2)))
  let g' : (Fin n → ℤ) → ℝ → ℝ := fun z x =>
    let v := B.mulVec (fun i => (z i : ℝ))
    P z * (-Real.pi * (dot v e) ^ 2) *
      Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2)))
  let u : (Fin n → ℤ) → ℝ := fun z =>
    (C * Real.pi) * (sqNorm (B.mulVec (fun i => (z i : ℝ))) ^ (k + 1) *
      Real.exp (-Real.pi * t0 * sqNorm (B.mulVec (fun i => (z i : ℝ)))))
  have hu : Summable u := (summable_sqNorm_pow_mul_exp hB ht0_pos (k + 1)).mul_left (C * Real.pi)
  have hsum1 : Summable (fun z : Fin n → ℤ => g z 1) := by
    refine Summable.of_norm_bounded ((summable_sqNorm_pow_mul_exp hB ht0_pos k).mul_left C) fun z => ?_
    dsimp only [g]
    set v := B.mulVec (fun i => (z i : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hge : t0 * sqNorm v ≤ 1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2) := by
      have h1 : t0 ≤ 1 := ht0_half.trans (by norm_num)
      nlinarith [sq_nonneg (dot v e), sub_nonneg.mpr (dot_sq_le_sqNorm he v)]
    have hexp : Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))) ≤
        Real.exp (-Real.pi * t0 * sqNorm v) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc |P z| * Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2)))
        ≤ (C * sqNorm v ^ k) * Real.exp (-Real.pi * t0 * sqNorm v) :=
          mul_le_mul (hP z) hexp (Real.exp_nonneg _) (mul_nonneg hC (pow_nonneg (sqNorm_nonneg v) k))
      _ = C * (sqNorm v ^ k * Real.exp (-Real.pi * t0 * sqNorm v)) := by ring
  have hg : ∀ z x, x ∈ S → HasDerivAt (g z) (g' z x) x := by
    intro z x _
    dsimp only [g, g']
    set v := B.mulVec (fun i => (z i : ℝ))
    have h1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
    have hlin : HasDerivAt (fun x : ℝ => -Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2)))
        (-Real.pi * (dot v e) ^ 2) x := by
      have h2 := ((h1.mul_const ((dot v e) ^ 2)).add_const (c * (sqNorm v - (dot v e) ^ 2))).const_mul (-Real.pi)
      rwa [one_mul] at h2
    have hexp := hlin.exp.const_mul (P z)
    have hval : P z * (Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))) *
        (-Real.pi * (dot v e) ^ 2)) =
        P z * (-Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))) := by ring
    rwa [hval] at hexp
  have hg' : ∀ z x, x ∈ S → ‖g' z x‖ ≤ u z := by
    intro z x hx
    dsimp only [g', u]
    set v := B.mulVec (fun i => (z i : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_nonneg (sq_nonneg (dot v e)), abs_of_pos (Real.exp_pos _)]
    have hge : t0 * sqNorm v ≤ x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2) := by
      have h1 : t0 ≤ x := ht0_half.trans hx.1.le
      nlinarith [sq_nonneg (dot v e), sub_nonneg.mpr (dot_sq_le_sqNorm he v)]
    have hexp : Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))) ≤
        Real.exp (-Real.pi * t0 * sqNorm v) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hstep : |P z| * (Real.pi * (dot v e) ^ 2) ≤ (C * Real.pi) * sqNorm v ^ (k + 1) := by
      have hds := dot_sq_le_sqNorm he v
      calc |P z| * (Real.pi * (dot v e) ^ 2)
          ≤ (C * sqNorm v ^ k) * (Real.pi * sqNorm v) :=
            mul_le_mul (hP z) (mul_le_mul_of_nonneg_left hds Real.pi_pos.le)
              (mul_nonneg Real.pi_pos.le (sq_nonneg (dot v e)))
              (mul_nonneg hC (pow_nonneg (sqNorm_nonneg v) k))
        _ = (C * Real.pi) * sqNorm v ^ (k + 1) := by rw [pow_succ]; ring
    calc |P z| * (Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2)))
        ≤ ((C * Real.pi) * sqNorm v ^ (k + 1)) * Real.exp (-Real.pi * t0 * sqNorm v) :=
          mul_le_mul hstep hexp (Real.exp_nonneg _)
            (mul_nonneg (mul_nonneg hC Real.pi_pos.le) (pow_nonneg (sqNorm_nonneg v) (k + 1)))
      _ = (C * Real.pi) * (sqNorm v ^ (k + 1) * Real.exp (-Real.pi * t0 * sqNorm v)) := by ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu hS_open hS_pre hg hg' h1_mem hsum1 h1_mem
  exact hd

/-- Reusable 1-variable differentiation of `x ↦ ∑' w, P w * exp(-π (x⁻¹ * s w + c * r w))` at `x = 1`. -/
private lemma hasDerivAt_tsum_aniso_inv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {e : Fin n → ℝ} (he : sqNorm e = 1) {c : ℝ} (hc : 0 < c)
    (P : (Fin n → ℤ) → ℝ) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ w, |P w| ≤ C * sqNorm (B.mulVec (fun i => (w i : ℝ))) ^ k) :
    HasDerivAt
      (fun x : ℝ => ∑' w : Fin n → ℤ,
        let v := B.mulVec (fun i => (w i : ℝ))
        P w * Real.exp (-Real.pi * (x⁻¹ * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))))
      (∑' w : Fin n → ℤ,
        let v := B.mulVec (fun i => (w i : ℝ))
        P w * (Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))))
      1 := by
  have hd := hasDerivAt_tsum_aniso_direct hB he hc P k C hC hP
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  have hd1 : HasDerivAt
      (fun x : ℝ => ∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        P z * Real.exp (-Real.pi * (x * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))))
      (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        P z * (-Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))))
      (1 : ℝ)⁻¹ := by simpa using hd
  have hcomp := hd1.comp (1 : ℝ) hinv
  have hval : (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        P z * (-Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2)))) * (-1) =
      ∑' w : Fin n → ℤ,
        let v := B.mulVec (fun i => (w i : ℝ))
        P w * (Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + c * (sqNorm v - (dot v e) ^ 2))) := by
    rw [← tsum_mul_right]; refine tsum_congr fun w => by ring
  simpa only [Function.comp_def, hval] using hcomp

/-- Same for differentiating with respect to the transverse coefficient `β` at `β = 1` (direct). -/
private lemma hasDerivAt_tsum_transverse_direct {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    {e : Fin n → ℝ} (he : sqNorm e = 1)
    (P : (Fin n → ℤ) → ℝ) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ z, |P z| ≤ C * (1 + sqNorm (B.mulVec (fun i => (z i : ℝ))) ^ k)) :
    HasDerivAt
      (fun β : ℝ => ∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        P z * Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))))
      (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        P z * (-Real.pi * (sqNorm v - (dot v e) ^ 2)) *
          Real.exp (-Real.pi * sqNorm v))
      1 := by
  let S : Set ℝ := Set.Ioo (1 / 2 : ℝ) 2
  have hS_open : IsOpen S := isOpen_Ioo
  have hS_pre : IsPreconnected S := isPreconnected_Ioo
  have h1_mem : (1 : ℝ) ∈ S := by simp [S]; norm_num
  let g : (Fin n → ℤ) → ℝ → ℝ := fun z β =>
    let v := B.mulVec (fun i => (z i : ℝ))
    P z * Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
  let g' : (Fin n → ℤ) → ℝ → ℝ := fun z β =>
    let v := B.mulVec (fun i => (z i : ℝ))
    P z * (-Real.pi * (sqNorm v - (dot v e) ^ 2)) *
      Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
  let u : (Fin n → ℤ) → ℝ := fun z =>
    let v := B.mulVec (fun i => (z i : ℝ))
    (C * Real.pi) * (sqNorm v ^ 1 * Real.exp (-Real.pi * (1 / 2) * sqNorm v) +
      sqNorm v ^ (k + 1) * Real.exp (-Real.pi * (1 / 2) * sqNorm v))
  have hu : Summable u :=
    ((summable_sqNorm_pow_mul_exp hB (by norm_num : (0 : ℝ) < 1 / 2) 1).add
      (summable_sqNorm_pow_mul_exp hB (by norm_num : (0 : ℝ) < 1 / 2) (k + 1))).mul_left (C * Real.pi)
  have hsum1 : Summable (fun z : Fin n → ℤ => g z 1) := by
    have hdom := ((summable_exp_theta hB zero_lt_one).add (summable_sqNorm_pow_mul_exp hB zero_lt_one k)).mul_left C
    refine Summable.of_norm_bounded hdom fun z => ?_
    dsimp only [g]
    set v := B.mulVec (fun i => (z i : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsq : (dot v e) ^ 2 + 1 * (sqNorm v - (dot v e) ^ 2) = sqNorm v := by ring
    rw [hsq]
    have h1 := mul_le_mul_of_nonneg_right (hP z) (Real.exp_nonneg (-Real.pi * 1 * sqNorm v))
    rw [mul_one] at h1
    linarith [show C * (Real.exp (-Real.pi * 1 * sqNorm v) + sqNorm v ^ k * Real.exp (-Real.pi * 1 * sqNorm v)) =
      C * (1 + sqNorm v ^ k) * Real.exp (-Real.pi * sqNorm v) by rw [mul_one]; ring]
  have hg : ∀ z β, β ∈ S → HasDerivAt (g z) (g' z β) β := by
    intro z β _
    dsimp only [g, g']
    set v := B.mulVec (fun i => (z i : ℝ))
    have h1 : HasDerivAt (fun β : ℝ => β) 1 β := hasDerivAt_id β
    have hlin : HasDerivAt
        (fun β : ℝ => -Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
        (-Real.pi * (sqNorm v - (dot v e) ^ 2)) β := by
      have h2 := ((h1.mul_const (sqNorm v - (dot v e) ^ 2)).const_add ((dot v e) ^ 2)).const_mul (-Real.pi)
      rwa [one_mul] at h2
    have hexp := hlin.exp.const_mul (P z)
    have hval : P z * (Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) *
        (-Real.pi * (sqNorm v - (dot v e) ^ 2))) =
        P z * (-Real.pi * (sqNorm v - (dot v e) ^ 2)) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) := by ring
    rwa [hval] at hexp
  have hg' : ∀ z β, β ∈ S → ‖g' z β‖ ≤ u z := by
    intro z β hβ
    dsimp only [g', u]
    set v := B.mulVec (fun i => (z i : ℝ))
    have hrho_nn : 0 ≤ sqNorm v - (dot v e) ^ 2 := sub_nonneg.mpr (dot_sq_le_sqNorm he v)
    have hrho_le : sqNorm v - (dot v e) ^ 2 ≤ sqNorm v := by linarith [sq_nonneg (dot v e)]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_nonneg hrho_nn, abs_of_pos (Real.exp_pos _)]
    have hge : (1 / 2 : ℝ) * sqNorm v ≤ (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2) := by
      nlinarith [sq_nonneg (dot v e), hβ.1]
    have hexp : Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) ≤
        Real.exp (-Real.pi * (1 / 2) * sqNorm v) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hstep : |P z| * (Real.pi * (sqNorm v - (dot v e) ^ 2)) ≤
        (C * Real.pi) * (sqNorm v + sqNorm v ^ (k + 1)) := by
      calc |P z| * (Real.pi * (sqNorm v - (dot v e) ^ 2))
          ≤ (C * (1 + sqNorm v ^ k)) * (Real.pi * sqNorm v) :=
            mul_le_mul (hP z) (mul_le_mul_of_nonneg_left hrho_le Real.pi_pos.le)
              (mul_nonneg Real.pi_pos.le hrho_nn)
              (mul_nonneg hC (add_nonneg zero_le_one (pow_nonneg (sqNorm_nonneg v) k)))
        _ = (C * Real.pi) * (sqNorm v + sqNorm v ^ (k + 1)) := by rw [pow_succ]; ring
    calc |P z| * (Real.pi * (sqNorm v - (dot v e) ^ 2)) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
        ≤ ((C * Real.pi) * (sqNorm v + sqNorm v ^ (k + 1))) *
            Real.exp (-Real.pi * (1 / 2) * sqNorm v) :=
          mul_le_mul hstep hexp (Real.exp_nonneg _)
            (mul_nonneg (mul_nonneg hC Real.pi_pos.le)
              (add_nonneg (sqNorm_nonneg v) (pow_nonneg (sqNorm_nonneg v) (k + 1))))
      _ = (C * Real.pi) * (sqNorm v ^ 1 * Real.exp (-Real.pi * (1 / 2) * sqNorm v) +
            sqNorm v ^ (k + 1) * Real.exp (-Real.pi * (1 / 2) * sqNorm v)) := by ring
  have hd := hasDerivAt_tsum_of_isPreconnected hu hS_open hS_pre hg hg' h1_mem hsum1 h1_mem
  have hval : (∑' z : Fin n → ℤ, g' z 1) = ∑' z : Fin n → ℤ,
      let v := B.mulVec (fun i => (z i : ℝ))
      P z * (-Real.pi * (sqNorm v - (dot v e) ^ 2)) * Real.exp (-Real.pi * sqNorm v) := by
    refine tsum_congr fun z => ?_
    dsimp only [g']
    rw [one_mul, add_sub_cancel]
  rw [hval] at hd
  exact hd

/-- Axial Laguerre Poisson identity for all `a : Fin 3` and any `β > 0`. -/
lemma axial_laguerre_poisson {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : |B.det| = 1)
    {e : Fin n → ℝ} (he : sqNorm e = 1) {β : ℝ} (hβ : 0 < β) (a : Fin 3) :
    (∑' z : Fin n → ℤ,
      let v := B.mulVec (fun i => (z i : ℝ))
      CylindricalCert.lagZ a ((dot v e) ^ 2) *
        Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
    (-1 : ℝ) ^ a.val * β ^ (-((n : ℝ) - 1) / 2) *
      ∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ a ((dot u e) ^ 2) *
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) := by
  have hBne : B.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hB; exact zero_ne_one hB
  have hBdne : (dualBasis B).det ≠ 0 := dualBasis_det_ne_zero hBne
  -- Define F(α) and G(α) agreeing on (0, ∞).
  let F : ℝ → ℝ := fun α => ∑' z : Fin n → ℤ,
    let v := B.mulVec (fun i => (z i : ℝ))
    Real.exp (-Real.pi * (α * (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
  let H : ℝ → ℝ := fun α => ∑' w : Fin n → ℤ,
    let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
    Real.exp (-Real.pi * (α⁻¹ * (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))
  let cβ : ℝ := β ^ (-((n : ℝ) - 1) / 2)
  have hFG : ∀ α : ℝ, 0 < α → F α = cβ * (α ^ (-(1 : ℝ) / 2) * H α) := by
    intro α hα
    have hp := anisotropic_poisson hn hB he hα hβ
    dsimp only [F, H, cβ]; linarith
  -- Order 0 at α = 1:
  have h0 : F 1 = cβ * H 1 := by
    have := hFG 1 zero_lt_one; simpa using this
  -- Match on a ∈ {0, 1, 2}.
  fin_cases a
  · -- a = 0: lagZ 0 s = 1
    simpa [CylindricalCert.lagZ, F, H, cβ] using h0
  · -- a = 1: differentiate F(α) = cβ * α^(-1/2) * H(α) once at α = 1!
    have hdF : HasDerivAt F
        (∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          (-Real.pi * (dot v e) ^ 2) *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) 1 := by
      have h1 := hasDerivAt_tsum_aniso_direct hBne he hβ (fun _ => 1) 0 1 zero_le_one
        (fun _ => by simp)
      simpa [F] using h1
    have hdH : HasDerivAt H
        (∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) 1 := by
      have h1 := hasDerivAt_tsum_aniso_inv hBdne he (inv_pos.mpr hβ) (fun _ => 1) 0 1 zero_le_one
        (fun _ => by simp)
      simpa [H] using h1
    have hdPow : HasDerivAt (fun α : ℝ => α ^ (-(1 : ℝ) / 2)) (-(1 : ℝ) / 2) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -(1 : ℝ) / 2) (Or.inl one_ne_zero)
    have hdR : HasDerivAt (fun α : ℝ => cβ * (α ^ (-(1 : ℝ) / 2) * H α))
        (cβ * ((-(1 : ℝ) / 2) * H 1 + 1 * ∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))))) 1 := by
      have hmul := (hdPow.mul hdH).const_mul cβ
      simpa using hmul
    have hev : (fun α => cβ * (α ^ (-(1 : ℝ) / 2) * H α)) =ᶠ[𝓝 1] F := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with α hα using (hFG α hα).symm
    have h1 : (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        (-Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
        cβ * ((-(1 : ℝ) / 2) * H 1 + ∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) := by
      have hu := hdF.unique (hdR.congr_of_eventuallyEq hev.symm)
      simpa using hu
    -- Combine F(1) + 4 * F'(1) = -cβ * (H(1) - 4 * H'(1))!
    have ht0 := min (1 : ℝ) β
    have ht0_pos : 0 < min (1 : ℝ) β := lt_min zero_lt_one hβ
    have hsF0 : Summable (fun z : Fin n → ℤ =>
        let v := B.mulVec (fun i => (z i : ℝ))
        Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun z => ?_)
        (summable_exp_theta hBne ht0_pos)
      set v := B.mulVec (fun i => (z i : ℝ))
      apply Real.exp_le_exp.mpr
      have : min 1 β * sqNorm v ≤ (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2) := by
        nlinarith [min_le_left (1 : ℝ) β, min_le_right (1 : ℝ) β,
          sq_nonneg (dot v e), sub_nonneg.mpr (dot_sq_le_sqNorm he v)]
      nlinarith [Real.pi_pos]
    have hsF1 : Summable (fun z : Fin n → ℤ =>
        let v := B.mulVec (fun i => (z i : ℝ))
        (-Real.pi * (dot v e) ^ 2) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) := by
      refine Summable.of_norm_bounded ((summable_sqNorm_pow_mul_exp hBne ht0_pos 1).mul_left Real.pi) fun z => ?_
      set v := B.mulVec (fun i => (z i : ℝ))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), pow_one]
      have hexp : Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) ≤
          Real.exp (-Real.pi * min 1 β * sqNorm v) := by
        apply Real.exp_le_exp.mpr
        have : min 1 β * sqNorm v ≤ (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2) := by
          nlinarith [min_le_left (1 : ℝ) β, min_le_right (1 : ℝ) β,
            sq_nonneg (dot v e), sub_nonneg.mpr (dot_sq_le_sqNorm he v)]
        nlinarith [Real.pi_pos]
      have hds := dot_sq_le_sqNorm he v
      calc Real.pi * (dot v e) ^ 2 * Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
          ≤ Real.pi * sqNorm v * Real.exp (-Real.pi * min 1 β * sqNorm v) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hds Real.pi_pos.le) hexp (Real.exp_nonneg _)
              (mul_nonneg Real.pi_pos.le (sqNorm_nonneg v))
        _ = Real.pi * (sqNorm v * Real.exp (-Real.pi * min 1 β * sqNorm v)) := by ring
    have ht1_pos : 0 < min (1 : ℝ) β⁻¹ := lt_min zero_lt_one (inv_pos.mpr hβ)
    have hsH0 : Summable (fun w : Fin n → ℤ =>
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun w => ?_)
        (summable_exp_theta hBdne ht1_pos)
      set u := (dualBasis B).mulVec (fun i => (w i : ℝ))
      apply Real.exp_le_exp.mpr
      have : min 1 β⁻¹ * sqNorm u ≤ (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2) := by
        nlinarith [min_le_left (1 : ℝ) β⁻¹, min_le_right (1 : ℝ) β⁻¹,
          sq_nonneg (dot u e), sub_nonneg.mpr (dot_sq_le_sqNorm he u)]
      nlinarith [Real.pi_pos]
    have hsH1 : Summable (fun w : Fin n → ℤ =>
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        (Real.pi * (dot u e) ^ 2) *
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) := by
      refine Summable.of_norm_bounded ((summable_sqNorm_pow_mul_exp hBdne ht1_pos 1).mul_left Real.pi) fun w => ?_
      set u := (dualBasis B).mulVec (fun i => (w i : ℝ))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), pow_one]
      have hexp : Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) ≤
          Real.exp (-Real.pi * min 1 β⁻¹ * sqNorm u) := by
        apply Real.exp_le_exp.mpr
        have : min 1 β⁻¹ * sqNorm u ≤ (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2) := by
          nlinarith [min_le_left (1 : ℝ) β⁻¹, min_le_right (1 : ℝ) β⁻¹,
            sq_nonneg (dot u e), sub_nonneg.mpr (dot_sq_le_sqNorm he u)]
        nlinarith [Real.pi_pos]
      have hds := dot_sq_le_sqNorm he u
      calc Real.pi * (dot u e) ^ 2 * Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))
          ≤ Real.pi * sqNorm u * Real.exp (-Real.pi * min 1 β⁻¹ * sqNorm u) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hds Real.pi_pos.le) hexp (Real.exp_nonneg _)
              (mul_nonneg Real.pi_pos.le (sqNorm_nonneg u))
        _ = Real.pi * (sqNorm u * Real.exp (-Real.pi * min 1 β⁻¹ * sqNorm u)) := by ring
    have hLHS : (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.lagZ ⟨1, by omega⟩ ((dot v e) ^ 2) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
        F 1 + 4 * ∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          (-Real.pi * (dot v e) ^ 2) *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) := by
      have hrew : ∀ z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          CylindricalCert.lagZ ⟨1, by omega⟩ ((dot v e) ^ 2) *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) =
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) +
            4 * ((-Real.pi * (dot v e) ^ 2) *
              Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) := by
        intro z; simp [CylindricalCert.lagZ]; ring
      simp_rw [hrew, hsF0.tsum_add (hsF1.mul_left 4), tsum_mul_left]
      simp [F]
    have hRHS : (∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ ⟨1, by omega⟩ ((dot u e) ^ 2) *
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) =
        H 1 - 4 * ∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) := by
      have hrew : ∀ w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          CylindricalCert.lagZ ⟨1, by omega⟩ ((dot u e) ^ 2) *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) =
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) -
            4 * ((Real.pi * (dot u e) ^ 2) *
              Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) := by
        intro w; simp [CylindricalCert.lagZ]; ring
      simp_rw [hrew, hsH0.tsum_sub (hsH1.mul_left 4), tsum_mul_left]
      simp [H]
    change (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.lagZ ⟨1, by omega⟩ ((dot v e) ^ 2) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
      (-1 : ℝ) ^ 1 * cβ * (∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ ⟨1, by omega⟩ ((dot u e) ^ 2) *
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))))
    rw [hLHS, hRHS, h0, h1]
    ring
  · -- a = 2: differentiate F(α) = cβ * α^(-1/2) * H(α) twice at α = 1!
    -- First compute F'(α) = cβ * ((-1/2) α^(-3/2) H(α) + α^(-5/2) H₁(α)) for ALL α > 0!
    let F1 : ℝ → ℝ := fun α => ∑' z : Fin n → ℤ,
      let v := B.mulVec (fun i => (z i : ℝ))
      (-Real.pi * (dot v e) ^ 2) *
        Real.exp (-Real.pi * (α * (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
    let H1 : ℝ → ℝ := fun α => ∑' w : Fin n → ℤ,
      let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
      (Real.pi * (dot u e) ^ 2) *
        Real.exp (-Real.pi * (α⁻¹ * (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))
    -- Prove F1(α) = cβ * (-(1/2) * α^(-3/2) * H(α) + α^(-5/2) * H1(α)) for all α ∈ (1/2, 2).
    have hF1_eq : ∀ α : ℝ, 1 / 2 < α → α < 2 →
        F1 α = cβ * (-(1 / 2 : ℝ) * α ^ (-(3 : ℝ) / 2) * H α + α ^ (-(5 : ℝ) / 2) * H1 α) := by
      intro α hα1 hα2
      have hα : 0 < α := by linarith
      -- Rescale α * x at x = 1 using our helper lemmas!
      have hdF_α : HasDerivAt (fun x : ℝ => F (α * x)) (α * F1 α) 1 := by
        -- Apply hasDerivAt_tsum_aniso_direct to anisoMat e α 1 * B? Even simpler: substitute B' = anisoMat e α 1 * B!
        have hB'ne : (anisoMat e α 1 * B).det ≠ 0 := by
          rw [Matrix.det_mul, anisoMat_det hn he hα zero_lt_one]
          exact mul_ne_zero (mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hα _)) (by norm_num)) hBne
        have hd := hasDerivAt_tsum_aniso_direct hB'ne he hβ (fun _ => 1) 0 1 zero_le_one (fun _ => by simp)
        have hfn_eq : (fun x : ℝ => ∑' z : Fin n → ℤ,
            let v := (anisoMat e α 1 * B).mulVec (fun i => (z i : ℝ))
            (1 : ℝ) * Real.exp (-Real.pi * (x * (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
            fun x => F (α * x) := by
          ext x; refine tsum_congr fun z => ?_
          rw [one_mul, ← Matrix.mulVec_mulVec]
          set v := B.mulVec (fun i => (z i : ℝ))
          have hdot : dot ((anisoMat e α 1).mulVec v) e = Real.sqrt α * dot v e := by
            rw [anisoMat_mulVec, dot_add_left, dot_smul_left, dot_smul_left, show dot e e = 1 from he]
            ring
          have hsq := sqNorm_anisoMat_mulVec he hα zero_lt_one v
          rw [hsq, hdot, mul_pow, Real.sq_sqrt hα.le]; congr 1; ring
        have hval_eq : (∑' z : Fin n → ℤ,
            let v := (anisoMat e α 1 * B).mulVec (fun i => (z i : ℝ))
            (1 : ℝ) * (-Real.pi * (dot v e) ^ 2) *
              Real.exp (-Real.pi * (1 * (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) = α * F1 α := by
          dsimp only [F1]; rw [← tsum_mul_left]; refine tsum_congr fun z => ?_
          rw [← Matrix.mulVec_mulVec]
          set v := B.mulVec (fun i => (z i : ℝ))
          have hdot : dot ((anisoMat e α 1).mulVec v) e = Real.sqrt α * dot v e := by
            rw [anisoMat_mulVec, dot_add_left, dot_smul_left, dot_smul_left, show dot e e = 1 from he]
            ring
          have hsq := sqNorm_anisoMat_mulVec he hα zero_lt_one v
          rw [hsq, hdot, mul_pow, Real.sq_sqrt hα.le]; ring_nf
        rwa [hfn_eq, hval_eq] at hd
      have hdH_α : HasDerivAt (fun x : ℝ => H (α * x)) (α⁻¹ * H1 α) 1 := by
        have hBd'ne : (anisoMat e α⁻¹ 1 * dualBasis B).det ≠ 0 := by
          rw [Matrix.det_mul, anisoMat_det hn he (inv_pos.mpr hα) zero_lt_one]
          exact mul_ne_zero (mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos (inv_pos.mpr hα) _)) (by norm_num)) hBdne
        have hd := hasDerivAt_tsum_aniso_inv hBd'ne he (inv_pos.mpr hβ) (fun _ => 1) 0 1 zero_le_one (fun _ => by simp)
        have hfn_eq : (fun x : ℝ => ∑' w : Fin n → ℤ,
            let u := (anisoMat e α⁻¹ 1 * dualBasis B).mulVec (fun i => (w i : ℝ))
            (1 : ℝ) * Real.exp (-Real.pi * (x⁻¹ * (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) =
            fun x => H (α * x) := by
          ext x; refine tsum_congr fun w => ?_
          rw [one_mul, ← Matrix.mulVec_mulVec]
          set u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          have hdot : dot ((anisoMat e α⁻¹ 1).mulVec u) e = Real.sqrt α⁻¹ * dot u e := by
            rw [anisoMat_mulVec, dot_add_left, dot_smul_left, dot_smul_left, show dot e e = 1 from he]
            ring
          have hsq := sqNorm_anisoMat_mulVec he (inv_pos.mpr hα) zero_lt_one u
          rw [hsq, hdot, mul_pow, Real.sq_sqrt (inv_pos.mpr hα).le, mul_inv]; congr 1; ring
        have hval_eq : (∑' w : Fin n → ℤ,
            let u := (anisoMat e α⁻¹ 1 * dualBasis B).mulVec (fun i => (w i : ℝ))
            (1 : ℝ) * (Real.pi * (dot u e) ^ 2) *
              Real.exp (-Real.pi * (1 * (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) = α⁻¹ * H1 α := by
          dsimp only [H1]; rw [← tsum_mul_left]; refine tsum_congr fun w => ?_
          rw [← Matrix.mulVec_mulVec]
          set u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          have hdot : dot ((anisoMat e α⁻¹ 1).mulVec u) e = Real.sqrt α⁻¹ * dot u e := by
            rw [anisoMat_mulVec, dot_add_left, dot_smul_left, dot_smul_left, show dot e e = 1 from he]
            ring
          have hsq := sqNorm_anisoMat_mulVec he (inv_pos.mpr hα) zero_lt_one u
          rw [hsq, hdot, mul_pow, Real.sq_sqrt (inv_pos.mpr hα).le]; ring_nf
        rwa [hfn_eq, hval_eq] at hd
      have hdPow : HasDerivAt (fun x : ℝ => (α * x) ^ (-(1 : ℝ) / 2))
          ((-(1 : ℝ) / 2) * α ^ (-(1 : ℝ) / 2)) 1 := by
        have h1 : HasDerivAt (fun x : ℝ => α * x) α 1 := by simpa using (hasDerivAt_id (1 : ℝ)).const_mul α
        have h2 := (Real.hasDerivAt_rpow_const (x := α * 1) (p := -(1 : ℝ) / 2)
          (Or.inl (by simpa using ne_of_gt hα))).comp 1 h1
        have h3 : α ^ (-(1 : ℝ) / 2 - 1) * α = α ^ (-(1 : ℝ) / 2) := by
          rw [Real.rpow_sub hα, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt hα)]
        simpa [Function.comp_def, mul_assoc, h3] using h2
      have hdR := (hdPow.mul hdH_α).const_mul cβ
      have hev : (fun x : ℝ => F (α * x)) =ᶠ[𝓝 1] (fun x : ℝ => cβ * ((α * x) ^ (-(1 : ℝ) / 2) * H (α * x))) := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx using hFG (α * x) (mul_pos hα hx)
      have hu := hdF_α.unique (hdR.congr_of_eventuallyEq hev)
      simp only [mul_one] at hu
      have hα_ne : α ≠ 0 := ne_of_gt hα
      have h32 : α ^ (-(3 : ℝ) / 2) = α ^ (-(1 : ℝ) / 2) * α⁻¹ := by
        rw [← Real.rpow_neg_one α, ← Real.rpow_add hα]; congr 1; ring
      have h52 : α ^ (-(5 : ℝ) / 2) = α ^ (-(1 : ℝ) / 2) * α⁻¹ * α⁻¹ := by
        rw [← Real.rpow_neg_one α, ← Real.rpow_add hα, ← Real.rpow_add hα]; congr 1; ring
      rw [h32, h52]
      have hmul := congrArg (α⁻¹ * ·) hu
      field_simp [hα_ne] at hmul ⊢
      linarith
    -- Now differentiate F1(α) = cβ * (-(1/2) α^(-3/2) H(α) + α^(-5/2) H1(α)) at α = 1!
    have hdF1 : HasDerivAt F1
        (∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          (Real.pi * (dot v e) ^ 2) ^ 2 *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) 1 := by
      have h1 := hasDerivAt_tsum_aniso_direct hBne he hβ
        (fun z => -Real.pi * (dot (B.mulVec (fun i => (z i : ℝ))) e) ^ 2) 1 Real.pi Real.pi_pos.le
        (fun z => by
          rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg _), pow_one]
          exact mul_le_mul_of_nonneg_left (dot_sq_le_sqNorm he _) Real.pi_pos.le)
      convert h1 using 1
      refine tsum_congr fun z => by dsimp only; rw [one_mul]; ring
    have hdH : HasDerivAt H (H1 1) 1 := by
      have h1 := hasDerivAt_tsum_aniso_inv hBdne he (inv_pos.mpr hβ) (fun _ => 1) 0 1 zero_le_one
        (fun _ => by simp)
      simpa [H, H1] using h1
    have hdH1 : HasDerivAt H1
        (∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) ^ 2 *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) 1 := by
      have h1 := hasDerivAt_tsum_aniso_inv hBdne he (inv_pos.mpr hβ)
        (fun w => Real.pi * (dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) e) ^ 2) 1 Real.pi
        Real.pi_pos.le (fun w => by
          rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg _), pow_one]
          exact mul_le_mul_of_nonneg_left (dot_sq_le_sqNorm he _) Real.pi_pos.le)
      convert h1 using 1
      refine tsum_congr fun w => by dsimp only; rw [one_mul]; ring
    have hdP32 : HasDerivAt (fun α : ℝ => α ^ (-(3 : ℝ) / 2)) (-(3 : ℝ) / 2) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -(3 : ℝ) / 2) (Or.inl one_ne_zero)
    have hdP52 : HasDerivAt (fun α : ℝ => α ^ (-(5 : ℝ) / 2)) (-(5 : ℝ) / 2) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -(5 : ℝ) / 2) (Or.inl one_ne_zero)
    have hdR1 := (((hdP32.const_mul (-(1 / 2 : ℝ))).mul hdH).add (hdP52.mul hdH1)).const_mul cβ
    have hev1 : F1 =ᶠ[𝓝 1] (fun α : ℝ => cβ * (-(1 / 2 : ℝ) * α ^ (-(3 : ℝ) / 2) * H α + α ^ (-(5 : ℝ) / 2) * H1 α)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with α hα using hF1_eq α hα.1 hα.2
    have h2 := hdF1.unique (hdR1.congr_of_eventuallyEq hev1)
    simp only [Real.one_rpow, one_mul, mul_one] at h2
    have h1 : F1 1 = cβ * (-(1 / 2 : ℝ) * H 1 + H1 1) := by
      simpa using hF1_eq 1 (by norm_num) (by norm_num)
    -- Combine F(1) + 8 * F1(1) + (16/3) * F1'(1) = cβ * (H(1) - 8 * H1(1) + (16/3) * H1'(1))!
    have ht0_pos : 0 < min (1 : ℝ) β := lt_min zero_lt_one hβ
    have ht1_pos : 0 < min (1 : ℝ) β⁻¹ := lt_min zero_lt_one (inv_pos.mpr hβ)
    have hsF : ∀ k : ℕ, Summable (fun z : Fin n → ℤ =>
        let v := B.mulVec (fun i => (z i : ℝ))
        (Real.pi * (dot v e) ^ 2) ^ k *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) := by
      intro k
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_)
        ((summable_sqNorm_pow_mul_exp hBne ht0_pos k).mul_left (Real.pi ^ k))
      set v := B.mulVec (fun i => (z i : ℝ))
      have hexp : Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) ≤
          Real.exp (-Real.pi * min 1 β * sqNorm v) := by
        apply Real.exp_le_exp.mpr
        have : min 1 β * sqNorm v ≤ (dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2) := by
          nlinarith [min_le_left (1 : ℝ) β, min_le_right (1 : ℝ) β,
            sq_nonneg (dot v e), sub_nonneg.mpr (dot_sq_le_sqNorm he v)]
        nlinarith [Real.pi_pos]
      have hp : (Real.pi * (dot v e) ^ 2) ^ k ≤ Real.pi ^ k * sqNorm v ^ k := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg _) (dot_sq_le_sqNorm he v) k) (by positivity)
      calc (Real.pi * (dot v e) ^ 2) ^ k *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
          ≤ (Real.pi ^ k * sqNorm v ^ k) * Real.exp (-Real.pi * min 1 β * sqNorm v) :=
            mul_le_mul hp hexp (Real.exp_nonneg _)
              (mul_nonneg (pow_nonneg Real.pi_pos.le k) (pow_nonneg (sqNorm_nonneg v) k))
        _ = Real.pi ^ k * (sqNorm v ^ k * Real.exp (-Real.pi * min 1 β * sqNorm v)) := by ring
    have hsH : ∀ k : ℕ, Summable (fun w : Fin n → ℤ =>
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        (Real.pi * (dot u e) ^ 2) ^ k *
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) := by
      intro k
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun w => ?_)
        ((summable_sqNorm_pow_mul_exp hBdne ht1_pos k).mul_left (Real.pi ^ k))
      set u := (dualBasis B).mulVec (fun i => (w i : ℝ))
      have hexp : Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) ≤
          Real.exp (-Real.pi * min 1 β⁻¹ * sqNorm u) := by
        apply Real.exp_le_exp.mpr
        have : min 1 β⁻¹ * sqNorm u ≤ (dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2) := by
          nlinarith [min_le_left (1 : ℝ) β⁻¹, min_le_right (1 : ℝ) β⁻¹,
            sq_nonneg (dot u e), sub_nonneg.mpr (dot_sq_le_sqNorm he u)]
        nlinarith [Real.pi_pos]
      have hp : (Real.pi * (dot u e) ^ 2) ^ k ≤ Real.pi ^ k * sqNorm u ^ k := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg _) (dot_sq_le_sqNorm he u) k) (by positivity)
      calc (Real.pi * (dot u e) ^ 2) ^ k *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))
          ≤ (Real.pi ^ k * sqNorm u ^ k) * Real.exp (-Real.pi * min 1 β⁻¹ * sqNorm u) :=
            mul_le_mul hp hexp (Real.exp_nonneg _)
              (mul_nonneg (pow_nonneg Real.pi_pos.le k) (pow_nonneg (sqNorm_nonneg u) k))
        _ = Real.pi ^ k * (sqNorm u ^ k * Real.exp (-Real.pi * min 1 β⁻¹ * sqNorm u)) := by ring
    have hLHS : (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.lagZ ⟨2, by omega⟩ ((dot v e) ^ 2) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
        F 1 + 8 * F1 1 + (16 / 3 : ℝ) * ∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          (Real.pi * (dot v e) ^ 2) ^ 2 *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) := by
      have hrew : ∀ z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          CylindricalCert.lagZ ⟨2, by omega⟩ ((dot v e) ^ 2) *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) =
          ((Real.pi * (dot v e) ^ 2) ^ 0 *
              Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) -
            8 * ((Real.pi * (dot v e) ^ 2) ^ 1 *
              Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))))) +
          (16 / 3 : ℝ) * ((Real.pi * (dot v e) ^ 2) ^ 2 *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) := by
        intro z; simp [CylindricalCert.lagZ]; ring
      simp_rw [hrew, ((hsF 0).sub ((hsF 1).mul_left 8)).tsum_add ((hsF 2).mul_left (16 / 3)),
        (hsF 0).tsum_sub ((hsF 1).mul_left 8), tsum_mul_left]
      have hF1_eq' : F1 1 = -(∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          (Real.pi * (dot v e) ^ 2) ^ 1 *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) := by
        dsimp only [F1]; rw [← tsum_neg]; refine tsum_congr fun z => by rw [one_mul]; ring
      have hF0_eq' : F 1 = ∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          (Real.pi * (dot v e) ^ 2) ^ 0 *
            Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2))) := by
        dsimp only [F]; refine tsum_congr fun z => by simp
      rw [hF0_eq', hF1_eq']; ring
    have hRHS : (∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ ⟨2, by omega⟩ ((dot u e) ^ 2) *
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) =
        H 1 - 8 * H1 1 + (16 / 3 : ℝ) * ∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) ^ 2 *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) := by
      have hrew : ∀ w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          CylindricalCert.lagZ ⟨2, by omega⟩ ((dot u e) ^ 2) *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) =
          ((Real.pi * (dot u e) ^ 2) ^ 0 *
              Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) -
            8 * ((Real.pi * (dot u e) ^ 2) ^ 1 *
              Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))))) +
          (16 / 3 : ℝ) * ((Real.pi * (dot u e) ^ 2) ^ 2 *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2)))) := by
        intro w; simp [CylindricalCert.lagZ]; ring
      simp_rw [hrew, ((hsH 0).sub ((hsH 1).mul_left 8)).tsum_add ((hsH 2).mul_left (16 / 3)),
        (hsH 0).tsum_sub ((hsH 1).mul_left 8), tsum_mul_left]
      have hH0_eq' : H 1 = ∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) ^ 0 *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) := by
        dsimp only [H]; refine tsum_congr fun w => by simp
      have hH1_eq' : H1 1 = ∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          (Real.pi * (dot u e) ^ 2) ^ 1 *
            Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))) := by
        dsimp only [H1]; refine tsum_congr fun w => by simp
      rw [hH0_eq', hH1_eq']
    change (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.lagZ ⟨2, by omega⟩ ((dot v e) ^ 2) *
          Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))) =
      (-1 : ℝ) ^ 2 * cβ * (∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ ⟨2, by omega⟩ ((dot u e) ^ 2) *
          Real.exp (-Real.pi * ((dot u e) ^ 2 + β⁻¹ * (sqNorm u - (dot u e) ^ 2))))
    rw [hLHS, hRHS, h0, h1, h2]
    ring

/-- Polynomial growth bound for `lagZ a ((dot v e)^2)`. -/
private lemma abs_lagZ_le {n : ℕ} {e : Fin n → ℝ} (he : sqNorm e = 1) (a : Fin 3) (v : Fin n → ℝ) :
    |CylindricalCert.lagZ a ((dot v e) ^ 2)| ≤ 100 * (1 + sqNorm v ^ 2) := by
  have hds := dot_sq_le_sqNorm he v
  have hsq_nn := sqNorm_nonneg v
  have hpi_hi : Real.pi < 4 := lt_trans Real.pi_lt_d4 (by norm_num)
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  fin_cases a
  · simp only [CylindricalCert.lagZ, abs_one]; nlinarith
  · simp only [CylindricalCert.lagZ]
    have h1 : |1 - 4 * Real.pi * (dot v e) ^ 2| ≤ 1 + 4 * Real.pi * (dot v e) ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (dot v e)], by nlinarith [sq_nonneg (dot v e)]⟩
    have h2 : sqNorm v ≤ 1 + sqNorm v ^ 2 := by nlinarith [sq_nonneg (sqNorm v - 1)]
    nlinarith [sq_nonneg (dot v e)]
  · simp only [CylindricalCert.lagZ]
    have h1 : |1 - 8 * Real.pi * (dot v e) ^ 2 + (16 / 3 : ℝ) * Real.pi ^ 2 * ((dot v e) ^ 2) ^ 2| ≤
        1 + 8 * Real.pi * (dot v e) ^ 2 + (16 / 3 : ℝ) * Real.pi ^ 2 * ((dot v e) ^ 2) ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (dot v e), sq_nonneg ((dot v e) ^ 2)],
                  by nlinarith [sq_nonneg (dot v e), sq_nonneg ((dot v e) ^ 2)]⟩
    have hds2 : ((dot v e) ^ 2) ^ 2 ≤ sqNorm v ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hds 2
    have h2 : sqNorm v ≤ 1 + sqNorm v ^ 2 := by nlinarith [sq_nonneg (sqNorm v - 1)]
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
    have ht1 : 8 * Real.pi * (dot v e) ^ 2 ≤ 32 * (1 + sqNorm v ^ 2) := by nlinarith
    have ht2 : (16 / 3 : ℝ) * Real.pi ^ 2 * ((dot v e) ^ 2) ^ 2 ≤ 86 * sqNorm v ^ 2 := by
      have : (16 / 3 : ℝ) * Real.pi ^ 2 ≤ 86 := by nlinarith
      nlinarith [sq_nonneg (dot v e)]
    nlinarith [sq_nonneg (sqNorm v)]

/-- **6-Term `(2, 1)` Cylindrical Fourier–Poisson Identity (`cylindrical_poisson_21`)**:
For any `n ≥ 2`, unimodular `B`, unit vector `e`, and any `a : Fin 3`, `b : Fin 2`,
the exact `(2, 1)` Laguerre basis function is a Fourier eigenfunction with eigenvalue
`basisSign a b = (-1)^(a + b)`. -/
theorem cylindrical_poisson_21 {n : ℕ} (hn : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : |B.det| = 1)
    {e : Fin n → ℝ} (he : sqNorm e = 1) (a : Fin 3) (b : Fin 2) :
    (∑' z : Fin n → ℤ,
      let v := B.mulVec (fun i => (z i : ℝ))
      CylindricalCert.basisPoly n a b ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
        Real.exp (-Real.pi * sqNorm v)) =
    CylindricalCert.basisSign a b *
      ∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.basisPoly n a b ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) *
          Real.exp (-Real.pi * sqNorm u) := by
  have hBne : B.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hB; exact zero_ne_one hB
  have hBdne : (dualBasis B).det ≠ 0 := dualBasis_det_ne_zero hBne
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let F : ℝ → ℝ := fun β => ∑' z : Fin n → ℤ,
    let v := B.mulVec (fun i => (z i : ℝ))
    CylindricalCert.lagZ a ((dot v e) ^ 2) *
      Real.exp (-Real.pi * ((dot v e) ^ 2 + β * (sqNorm v - (dot v e) ^ 2)))
  let H : ℝ → ℝ := fun β => ∑' w : Fin n → ℤ,
    let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
    CylindricalCert.lagZ a ((dot u e) ^ 2) *
      Real.exp (-Real.pi * ((dot u e) ^ 2 + β * (sqNorm u - (dot u e) ^ 2)))
  have hFG : ∀ β : ℝ, 0 < β → F β = (-1 : ℝ) ^ a.val * (β ^ (-((n : ℝ) - 1) / 2) * H β⁻¹) := by
    intro β hβ
    have hp := axial_laguerre_poisson (by omega) hB he hβ a
    dsimp only [F, H]; linarith
  have h0 : F 1 = (-1 : ℝ) ^ a.val * H 1 := by
    have := hFG 1 zero_lt_one; simpa using this
  fin_cases b
  · -- b = 0: lagRho n 0 t = 1
    have hLHS : F 1 = ∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.basisPoly n a ⟨0, by omega⟩ ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
          Real.exp (-Real.pi * sqNorm v) := by
      dsimp only [F]; refine tsum_congr fun z => ?_
      simp only [CylindricalCert.basisPoly, CylindricalCert.lagRho, mul_one, one_mul,
        add_sub_cancel]
    have hRHS : H 1 = ∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.basisPoly n a ⟨0, by omega⟩ ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) *
          Real.exp (-Real.pi * sqNorm u) := by
      dsimp only [H]; refine tsum_congr fun w => ?_
      simp only [CylindricalCert.basisPoly, CylindricalCert.lagRho, mul_one, one_mul,
        add_sub_cancel]
    change _ = CylindricalCert.basisSign a ⟨0, by omega⟩ * _
    simp only [CylindricalCert.basisSign, add_zero]
    rw [← hLHS, ← hRHS, h0]
  · -- b = 1: differentiate F(β) = (-1)^a * β^(-(n-1)/2) * H(β⁻¹) at β = 1!
    have hdF : HasDerivAt F
        (∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          CylindricalCert.lagZ a ((dot v e) ^ 2) * (-Real.pi * (sqNorm v - (dot v e) ^ 2)) *
            Real.exp (-Real.pi * sqNorm v)) 1 :=
      hasDerivAt_tsum_transverse_direct hBne he
        (fun z => CylindricalCert.lagZ a ((dot (B.mulVec (fun i => (z i : ℝ))) e) ^ 2))
        2 100 (by norm_num) (fun z => abs_lagZ_le he a _)
    have hdH_direct : HasDerivAt H
        (∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          CylindricalCert.lagZ a ((dot u e) ^ 2) * (-Real.pi * (sqNorm u - (dot u e) ^ 2)) *
            Real.exp (-Real.pi * sqNorm u)) 1 :=
      hasDerivAt_tsum_transverse_direct hBdne he
        (fun w => CylindricalCert.lagZ a ((dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) e) ^ 2))
        2 100 (by norm_num) (fun w => abs_lagZ_le he a _)
    have hdH_inv : HasDerivAt (fun β : ℝ => H β⁻¹)
        (-(∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          CylindricalCert.lagZ a ((dot u e) ^ 2) * (-Real.pi * (sqNorm u - (dot u e) ^ 2)) *
            Real.exp (-Real.pi * sqNorm u))) 1 := by
      have hinv : HasDerivAt (fun β : ℝ => β⁻¹) (-1) 1 := by
        simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
      have hdH1 : HasDerivAt H
          (∑' w : Fin n → ℤ,
            let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
            CylindricalCert.lagZ a ((dot u e) ^ 2) * (-Real.pi * (sqNorm u - (dot u e) ^ 2)) *
              Real.exp (-Real.pi * sqNorm u)) (1 : ℝ)⁻¹ := by simpa using hdH_direct
      have hc := hdH1.comp (1 : ℝ) hinv
      simpa [Function.comp_def] using hc
    have hdPow : HasDerivAt (fun β : ℝ => β ^ (-((n : ℝ) - 1) / 2)) (-((n : ℝ) - 1) / 2) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -((n : ℝ) - 1) / 2)
        (Or.inl one_ne_zero)
    have hdR := (hdPow.mul hdH_inv).const_mul ((-1 : ℝ) ^ a.val)
    have hev : F =ᶠ[𝓝 1] (fun β : ℝ => (-1 : ℝ) ^ a.val * (β ^ (-((n : ℝ) - 1) / 2) * H β⁻¹)) := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with β hβ using hFG β hβ
    have h1 := hdF.unique (hdR.congr_of_eventuallyEq hev)
    simp only [Real.one_rpow, inv_one, one_mul] at h1
    -- Summability of the two pieces on primal and dual sides:
    have hsF0 : Summable (fun z : Fin n → ℤ =>
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.lagZ a ((dot v e) ^ 2) * Real.exp (-Real.pi * sqNorm v)) := by
      have hdom := ((summable_exp_theta hBne zero_lt_one).add
        (summable_sqNorm_pow_mul_exp hBne zero_lt_one 2)).mul_left 100
      refine Summable.of_norm_bounded hdom fun z => ?_
      set v := B.mulVec (fun i => (z i : ℝ))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_right (abs_lagZ_le he a v) (Real.exp_nonneg (-Real.pi * sqNorm v))
      have heq : 100 * (Real.exp (-Real.pi * 1 * sqNorm v) + sqNorm v ^ 2 * Real.exp (-Real.pi * 1 * sqNorm v)) =
          100 * (1 + sqNorm v ^ 2) * Real.exp (-Real.pi * sqNorm v) := by rw [mul_one]; ring
      linarith
    have hsF1 : Summable (fun z : Fin n → ℤ =>
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.lagZ a ((dot v e) ^ 2) * (-Real.pi * (sqNorm v - (dot v e) ^ 2)) *
          Real.exp (-Real.pi * sqNorm v)) := by
      have hdom := ((summable_sqNorm_pow_mul_exp hBne zero_lt_one 1).add
        (summable_sqNorm_pow_mul_exp hBne zero_lt_one 3)).mul_left (100 * Real.pi)
      refine Summable.of_norm_bounded hdom fun z => ?_
      set v := B.mulVec (fun i => (z i : ℝ))
      have hrho_nn : 0 ≤ sqNorm v - (dot v e) ^ 2 := sub_nonneg.mpr (dot_sq_le_sqNorm he v)
      have hrho_le : sqNorm v - (dot v e) ^ 2 ≤ sqNorm v := by linarith [sq_nonneg (dot v e)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg hrho_nn, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul (abs_lagZ_le he a v) (mul_le_mul_of_nonneg_left hrho_le Real.pi_pos.le)
        (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-Real.pi * sqNorm v))
      have heq : 100 * Real.pi * (sqNorm v ^ 1 * Real.exp (-Real.pi * 1 * sqNorm v) +
          sqNorm v ^ 3 * Real.exp (-Real.pi * 1 * sqNorm v)) =
          100 * (1 + sqNorm v ^ 2) * (Real.pi * sqNorm v) * Real.exp (-Real.pi * sqNorm v) := by
        rw [mul_one]; ring
      linarith
    have hsH0 : Summable (fun w : Fin n → ℤ =>
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ a ((dot u e) ^ 2) * Real.exp (-Real.pi * sqNorm u)) := by
      have hdom := ((summable_exp_theta hBdne zero_lt_one).add
        (summable_sqNorm_pow_mul_exp hBdne zero_lt_one 2)).mul_left 100
      refine Summable.of_norm_bounded hdom fun w => ?_
      set u := (dualBasis B).mulVec (fun i => (w i : ℝ))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul_of_nonneg_right (abs_lagZ_le he a u) (Real.exp_nonneg (-Real.pi * sqNorm u))
      have heq : 100 * (Real.exp (-Real.pi * 1 * sqNorm u) + sqNorm u ^ 2 * Real.exp (-Real.pi * 1 * sqNorm u)) =
          100 * (1 + sqNorm u ^ 2) * Real.exp (-Real.pi * sqNorm u) := by rw [mul_one]; ring
      linarith
    have hsH1 : Summable (fun w : Fin n → ℤ =>
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ a ((dot u e) ^ 2) * (-Real.pi * (sqNorm u - (dot u e) ^ 2)) *
          Real.exp (-Real.pi * sqNorm u)) := by
      have hdom := ((summable_sqNorm_pow_mul_exp hBdne zero_lt_one 1).add
        (summable_sqNorm_pow_mul_exp hBdne zero_lt_one 3)).mul_left (100 * Real.pi)
      refine Summable.of_norm_bounded hdom fun w => ?_
      set u := (dualBasis B).mulVec (fun i => (w i : ℝ))
      have hrho_nn : 0 ≤ sqNorm u - (dot u e) ^ 2 := sub_nonneg.mpr (dot_sq_le_sqNorm he u)
      have hrho_le : sqNorm u - (dot u e) ^ 2 ≤ sqNorm u := by linarith [sq_nonneg (dot u e)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg hrho_nn, abs_of_pos (Real.exp_pos _)]
      have h1 := mul_le_mul (abs_lagZ_le he a u) (mul_le_mul_of_nonneg_left hrho_le Real.pi_pos.le)
        (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-Real.pi * sqNorm u))
      have heq : 100 * Real.pi * (sqNorm u ^ 1 * Real.exp (-Real.pi * 1 * sqNorm u) +
          sqNorm u ^ 3 * Real.exp (-Real.pi * 1 * sqNorm u)) =
          100 * (1 + sqNorm u ^ 2) * (Real.pi * sqNorm u) * Real.exp (-Real.pi * sqNorm u) := by
        rw [mul_one]; ring
      linarith
    have hF1_rew : F 1 = ∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.lagZ a ((dot v e) ^ 2) * Real.exp (-Real.pi * sqNorm v) := by
      dsimp only [F]; refine tsum_congr fun z => by simp only [one_mul, add_sub_cancel]
    have hH1_rew : H 1 = ∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.lagZ a ((dot u e) ^ 2) * Real.exp (-Real.pi * sqNorm u) := by
      dsimp only [H]; refine tsum_congr fun w => by simp only [one_mul, add_sub_cancel]
    have hLHS : (∑' z : Fin n → ℤ,
        let v := B.mulVec (fun i => (z i : ℝ))
        CylindricalCert.basisPoly n a ⟨1, by omega⟩ ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
          Real.exp (-Real.pi * sqNorm v)) =
        F 1 + (4 / ((n : ℝ) - 1)) * ∑' z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          CylindricalCert.lagZ a ((dot v e) ^ 2) * (-Real.pi * (sqNorm v - (dot v e) ^ 2)) *
            Real.exp (-Real.pi * sqNorm v) := by
      have hrew : ∀ z : Fin n → ℤ,
          let v := B.mulVec (fun i => (z i : ℝ))
          CylindricalCert.basisPoly n a ⟨1, by omega⟩ ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
            Real.exp (-Real.pi * sqNorm v) =
          CylindricalCert.lagZ a ((dot v e) ^ 2) * Real.exp (-Real.pi * sqNorm v) +
          (4 / ((n : ℝ) - 1)) * (CylindricalCert.lagZ a ((dot v e) ^ 2) *
            (-Real.pi * (sqNorm v - (dot v e) ^ 2)) * Real.exp (-Real.pi * sqNorm v)) := by
        intro z; simp only [CylindricalCert.basisPoly, CylindricalCert.lagRho]; ring
      simp_rw [hrew, hsF0.tsum_add (hsF1.mul_left _), tsum_mul_left, hF1_rew]
    have hRHS : (∑' w : Fin n → ℤ,
        let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
        CylindricalCert.basisPoly n a ⟨1, by omega⟩ ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) *
          Real.exp (-Real.pi * sqNorm u)) =
        H 1 + (4 / ((n : ℝ) - 1)) * ∑' w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          CylindricalCert.lagZ a ((dot u e) ^ 2) * (-Real.pi * (sqNorm u - (dot u e) ^ 2)) *
            Real.exp (-Real.pi * sqNorm u) := by
      have hrew : ∀ w : Fin n → ℤ,
          let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
          CylindricalCert.basisPoly n a ⟨1, by omega⟩ ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) *
            Real.exp (-Real.pi * sqNorm u) =
          CylindricalCert.lagZ a ((dot u e) ^ 2) * Real.exp (-Real.pi * sqNorm u) +
          (4 / ((n : ℝ) - 1)) * (CylindricalCert.lagZ a ((dot u e) ^ 2) *
            (-Real.pi * (sqNorm u - (dot u e) ^ 2)) * Real.exp (-Real.pi * sqNorm u)) := by
        intro w; simp only [CylindricalCert.basisPoly, CylindricalCert.lagRho]; ring
      simp_rw [hrew, hsH0.tsum_add (hsH1.mul_left _), tsum_mul_left, hH1_rew]
    change _ = CylindricalCert.basisSign a ⟨1, by omega⟩ * _
    set S_dual := ∑' w : Fin n → ℤ,
      let u := (dualBasis B).mulVec (fun i => (w i : ℝ))
      CylindricalCert.lagZ a ((dot u e) ^ 2) * (-Real.pi * (sqNorm u - (dot u e) ^ 2)) *
        Real.exp (-Real.pi * sqNorm u)
    rw [hLHS, hRHS, h0, h1]
    simp only [CylindricalCert.basisSign, pow_add, pow_one]
    field_simp [hnm1]
    ring

/-- **1-Line Dual Quantization**: for any lattice vector `v = B z₀` of length `L > 0`
with unit direction `e = L⁻¹ • v`, every dual lattice vector `u = B⁻¹ᵀ w` has
`⟨u, e⟩² = m² / L²` for `m = Int.natAbs (∑ i, z₀ i * w i)`. -/
lemma dual_quantization {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (z₀ : Fin n → ℤ) {L : ℝ} (_hL : 0 < L) (w : Fin n → ℤ) :
    let e := L⁻¹ • B.mulVec (fun i => (z₀ i : ℝ))
    (dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) e) ^ 2 =
      ((Int.natAbs (∑ i : Fin n, z₀ i * w i) : ℕ) : ℝ) ^ 2 / L ^ 2 := by
  intro e
  have hdot : dot ((dualBasis B).mulVec (fun i => (w i : ℝ))) e =
      ((∑ i : Fin n, z₀ i * w i : ℤ) : ℝ) / L := by
    simp only [e, dot_smul_right]
    rw [dot_comm, dot_mulVec_dualBasis_eq hB, div_eq_inv_mul]
    congr 1
    simp [dot]
  rw [hdot, div_pow]
  congr 1
  have habs : (((Int.natAbs (∑ i : Fin n, z₀ i * w i) : ℕ) : ℝ)) ^ 2 =
      ((∑ i : Fin n, z₀ i * w i : ℤ) : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  rw [habs]

/-! ### Section 5: Theorem B (`stable_theta_le_t1_le_24`) for `1 ≤ n ≤ 24`, `t = 1` -/

/-- No strictly stable global maximizer exists in dimensions `8 ≤ m ≤ 24` at `t = 1`. -/
lemma no_strictlyStable_max_8_to_24 {m : ℕ} (hm8 : 8 ≤ m) (hm24 : m ≤ 24) :
    ¬ ∃ B₀ : Matrix (Fin m) (Fin m) ℝ,
        IsStrictlyStable m B₀ ∧
        (∀ B : Matrix (Fin m) (Fin m) ℝ, IsStable m B → theta B 1 ≤ theta B₀ 1) ∧
        thetaZn m 1 ≤ theta B₀ 1 := by
  rintro ⟨B_raw, hB_raw, hmax_raw, hge_raw⟩
  -- WLOG L_primal ≤ L_dual (otherwise swap B_raw ↔ dualBasis B_raw)!
  have hB_raw_ne : B_raw.det ≠ 0 := hB_raw.isStable.det_ne_zero
  have hB_rawd : IsStrictlyStable m (dualBasis B_raw) := isStrictlyStable_dualBasis hB_raw
  obtain ⟨z_p, L_p, hz_p_ne, hLp_pos, hLp_eq, hLp_min⟩ :=
    exists_shortest_vector_length (by omega) hB_raw_ne
  obtain ⟨z_d, L_d, hz_d_ne, hLd_pos, hLd_eq, hLd_min⟩ :=
    exists_shortest_vector_length (by omega) hB_rawd.isStable.det_ne_zero
  have hth_swap : theta (dualBasis B_raw) 1 = theta B_raw 1 := by
    have hp := theta_poisson hB_raw.1 zero_lt_one
    simpa using hp.symm
  have hmax_dual : ∀ B : Matrix (Fin m) (Fin m) ℝ, IsStable m B →
      theta B 1 ≤ theta (dualBasis B_raw) 1 := by
    rw [hth_swap]; exact hmax_raw
  have hge_dual : thetaZn m 1 ≤ theta (dualBasis B_raw) 1 := by
    rw [hth_swap]; exact hge_raw
  -- Package WLOG lattice B₀ with primal shortest vector (z₀, L) and dual shortest vector ≥ L.
  have hWLOG : ∃ (B₀ : Matrix (Fin m) (Fin m) ℝ) (z₀ : Fin m → ℤ) (L : ℝ),
      IsStrictlyStable m B₀ ∧
      (∀ B : Matrix (Fin m) (Fin m) ℝ, IsStable m B → theta B 1 ≤ theta B₀ 1) ∧
      thetaZn m 1 ≤ theta B₀ 1 ∧
      z₀ ≠ 0 ∧ 1 ≤ L ∧
      sqNorm (B₀.mulVec (fun i => (z₀ i : ℝ))) = L ^ 2 ∧
      (∀ z : Fin m → ℤ, z ≠ 0 → L ^ 2 ≤ sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) ∧
      (∀ w : Fin m → ℤ, w ≠ 0 → L ^ 2 ≤ sqNorm ((dualBasis B₀).mulVec (fun i => (w i : ℝ)))) := by
    by_cases hle : L_p ≤ L_d
    · have hLp1 : 1 ≤ L_p := by
        have h1 : 1 ≤ L_p ^ 2 := by rw [← hLp_eq]; exact sqNorm_ge_one_of_isStable hB_raw.isStable hz_p_ne
        nlinarith
      refine ⟨B_raw, z_p, L_p, hB_raw, hmax_raw, hge_raw, hz_p_ne, hLp1, hLp_eq, hLp_min, fun w hw => ?_⟩
      exact le_trans (pow_le_pow_left₀ hLp_pos.le hle 2) (hLd_min w hw)
    · push Not at hle
      have hLd1 : 1 ≤ L_d := by
        have h1 : 1 ≤ L_d ^ 2 := by rw [← hLd_eq]; exact sqNorm_ge_one_of_isStable hB_rawd.isStable hz_d_ne
        nlinarith
      refine ⟨dualBasis B_raw, z_d, L_d, hB_rawd, hmax_dual, hge_dual, hz_d_ne, hLd1, hLd_eq, hLd_min,
        fun w hw => ?_⟩
      rw [dualBasis_dualBasis hB_raw_ne]
      exact le_trans (pow_le_pow_left₀ hLd_pos.le hle.le 2) (hLp_min w hw)
  obtain ⟨B₀, z₀, L, hB₀, hmax, hge, hz₀_ne, hL1, hL_eq, hL_min, hLd_min⟩ := hWLOG
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  have hB₀dne : (dualBasis B₀).det ≠ 0 := dualBasis_det_ne_zero hB₀ne
  have hL_pos : 0 < L := by linarith
  have hΘ_lb : (CylindricalCert.theta0Q : ℝ) ^ m ≤ theta B₀ 1 :=
    le_trans (thetaZn_one_ge_theta0Q_pow m) hge
  -- Split into L ≤ L_end m (cylindrical certificates) vs L > L_end m (Elementary Lemma 1)!
  by_cases hLend : L ≤ (CylindricalCert.L_end m).toReal
  · -- Case 1: L ≤ L_end m — apply CylindricalCert.no_interior_global_max_8_to_24!
    let v₀ : Fin m → ℝ := B₀.mulVec (fun i => (z₀ i : ℝ))
    let e : Fin m → ℝ := L⁻¹ • v₀
    have he : sqNorm e = 1 := by
      simp only [e, sqNorm, dot_smul_left, dot_smul_right]
      change L⁻¹ * (L⁻¹ * sqNorm v₀) = 1
      rw [hL_eq]; field_simp [ne_of_gt hL_pos]
    let P_basis_sum : Fin 3 → Fin 2 → ℝ := fun a b =>
      ∑' z : Fin m → ℤ, if z = 0 then 0 else
        let v := B₀.mulVec (fun i => (z i : ℝ))
        CylindricalCert.basisPoly m a b ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
          Real.exp (-Real.pi * sqNorm v)
    let Phat_basis_sum : Fin 3 → Fin 2 → ℝ := fun a b =>
      ∑' w : Fin m → ℤ, if w = 0 then 0 else
        let u := (dualBasis B₀).mulVec (fun i => (w i : ℝ))
        CylindricalCert.basisPoly m a b ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) *
          Real.exp (-Real.pi * sqNorm u)
    let KH_sum : ℝ := ∑' z : Fin m → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      CylindricalCert.KH m ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
        Real.exp (-Real.pi * sqNorm v)
    let KE_sum : ℝ := ∑' z : Fin m → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      CylindricalCert.KE m ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
        Real.exp (-Real.pi * sqNorm v)
    -- Summability of basisPoly terms for both B₀ and dualBasis B₀:
    have hsum_basis : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.det ≠ 0 → ∀ (a : Fin 3) (b : Fin 2),
        Summable (fun z : Fin m → ℤ =>
          let v := M.mulVec (fun i => (z i : ℝ))
          CylindricalCert.basisPoly m a b ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
            Real.exp (-Real.pi * sqNorm v)) := by
      intro M hM a b
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
        linarith
      have hdom := ((summable_exp_theta hM zero_lt_one).add
        (summable_sqNorm_pow_mul_exp hM zero_lt_one 3)).mul_left
        (200 * (1 + 4 * Real.pi / ((m : ℝ) - 1)))
      refine Summable.of_norm_bounded hdom fun z => ?_
      set v := M.mulVec (fun i => (z i : ℝ))
      have hrho_nn : 0 ≤ sqNorm v - (dot v e) ^ 2 := sub_nonneg.mpr (dot_sq_le_sqNorm he v)
      have hrho_le : sqNorm v - (dot v e) ^ 2 ≤ sqNorm v := by linarith [sq_nonneg (dot v e)]
      have hlagZ := abs_lagZ_le he a v
      have hlagRho : |CylindricalCert.lagRho m b (sqNorm v - (dot v e) ^ 2)| ≤
          (1 + 4 * Real.pi / ((m : ℝ) - 1)) * (1 + sqNorm v) := by
        fin_cases b
        · simp only [CylindricalCert.lagRho, abs_one]
          nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hm1.le, sqNorm_nonneg v]
        · simp only [CylindricalCert.lagRho]
          have h1 : |1 - 4 * Real.pi / ((m : ℝ) - 1) * (sqNorm v - (dot v e) ^ 2)| ≤
              1 + 4 * Real.pi / ((m : ℝ) - 1) * (sqNorm v - (dot v e) ^ 2) :=
            abs_le.mpr ⟨by nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hm1.le, hrho_nn],
                        by nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hm1.le, hrho_nn]⟩
          have h2 : 4 * Real.pi / ((m : ℝ) - 1) * (sqNorm v - (dot v e) ^ 2) ≤
              4 * Real.pi / ((m : ℝ) - 1) * sqNorm v :=
            mul_le_mul_of_nonneg_left hrho_le (by positivity)
          nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) hm1.le, sqNorm_nonneg v]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        CylindricalCert.basisPoly, abs_mul]
      have hpoly : (1 + sqNorm v ^ 2) * (1 + sqNorm v) ≤ 2 * (1 + sqNorm v ^ 3) := by
        nlinarith [sq_nonneg (sqNorm v - 1), sqNorm_nonneg v]
      have hprod : |CylindricalCert.lagZ a ((dot v e) ^ 2)| *
          |CylindricalCert.lagRho m b (sqNorm v - (dot v e) ^ 2)| ≤
          200 * (1 + 4 * Real.pi / ((m : ℝ) - 1)) * (1 + sqNorm v ^ 3) := by
        have h1 := mul_le_mul hlagZ hlagRho (abs_nonneg _) (by positivity)
        have hc : 0 ≤ 1 + 4 * Real.pi / ((m : ℝ) - 1) := by positivity
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-Real.pi * sqNorm v))
      convert hmul using 1
      ring_nf
    -- Helper: basisPoly at (0, 0) is 1.
    have hbasis0 : ∀ (a : Fin 3) (b : Fin 2), CylindricalCert.basisPoly m a b 0 0 = 1 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [CylindricalCert.basisPoly, CylindricalCert.lagZ, CylindricalCert.lagRho]
    -- 1. hPoisson: 1 + P_basis_sum a b = basisSign a b * (1 + Phat_basis_sum a b).
    have hPoisson : ∀ a : Fin 3, ∀ b : Fin 2,
        1 + P_basis_sum a b = CylindricalCert.basisSign a b * (1 + Phat_basis_sum a b) := by
      intro a b
      have hp := cylindrical_poisson_21 (by omega) hB₀.1 he a b
      have hsP := (hsum_basis hB₀ne a b).tsum_eq_add_tsum_ite (0 : Fin m → ℤ)
      have hsD := (hsum_basis hB₀dne a b).tsum_eq_add_tsum_ite (0 : Fin m → ℤ)
      have hz0P : CylindricalCert.basisPoly m a b ((dot (B₀.mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ))) e) ^ 2)
          (sqNorm (B₀.mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ))) -
            (dot (B₀.mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ))) e) ^ 2) *
          Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ)))) = 1 := by
        have h0 : (fun i : Fin m => ((0 : Fin m → ℤ) i : ℝ)) = 0 := by ext i; simp
        rw [h0, Matrix.mulVec_zero, dot_zero_left, sqNorm, dot_zero_left]; simp [hbasis0]
      have hz0D : CylindricalCert.basisPoly m a b ((dot ((dualBasis B₀).mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ))) e) ^ 2)
          (sqNorm ((dualBasis B₀).mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ))) -
            (dot ((dualBasis B₀).mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ))) e) ^ 2) *
          Real.exp (-Real.pi * sqNorm ((dualBasis B₀).mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ)))) = 1 := by
        have h0 : (fun i : Fin m => ((0 : Fin m → ℤ) i : ℝ)) = 0 := by ext i; simp
        rw [h0, Matrix.mulVec_zero, dot_zero_left, sqNorm, dot_zero_left]; simp [hbasis0]
      rw [hz0P] at hsP
      rw [hz0D] at hsD
      rw [← hsP, ← hsD]; exact hp
    -- 2. hKE: KE_sum = 0.
    have hKE : KE_sum = 0 := by
      have heut := eutaxy_of_strictlyStable_max (by omega) hB₀ zero_lt_one hmax he
      dsimp only [KE_sum, CylindricalCert.KE]
      convert heut using 2
      ext z; ring_nf
    -- 3. hKH: KH_sum ≤ 0.
    have hsum_KE : Summable (fun z : Fin m → ℤ =>
        let v := B₀.mulVec (fun i => (z i : ℝ))
        CylindricalCert.KE m ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
          Real.exp (-Real.pi * sqNorm v)) := by
      have h1 := (summable_cylindrical_monomial hB₀ne he zero_lt_one 1 0).mul_left (((m : ℝ) - 1) / (m : ℝ))
      have h2 := (summable_cylindrical_monomial hB₀ne he zero_lt_one 0 1).mul_left (1 / (m : ℝ))
      refine (h1.sub h2).congr fun z => ?_
      simp only [CylindricalCert.KE, pow_zero, pow_one, mul_one, one_mul, mul_zero]; ring_nf
    have hsum_ax : Summable (fun z : Fin m → ℤ =>
        let v := B₀.mulVec (fun i => (z i : ℝ))
        (Real.pi * ((((m : ℝ) - 1) / (m : ℝ)) * (dot v e) ^ 2 -
          (1 / (m : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2 *
          Real.exp (-Real.pi * sqNorm v)) := by
      have h1 := (summable_cylindrical_monomial hB₀ne he zero_lt_one 2 0).mul_left
        (Real.pi ^ 2 * (((m : ℝ) - 1) / (m : ℝ)) ^ 2)
      have h2 := (summable_cylindrical_monomial hB₀ne he zero_lt_one 1 1).mul_left
        (2 * Real.pi ^ 2 * (((m : ℝ) - 1) / (m : ℝ)) * (1 / (m : ℝ)))
      have h3 := (summable_cylindrical_monomial hB₀ne he zero_lt_one 0 2).mul_left
        (Real.pi ^ 2 * (1 / (m : ℝ)) ^ 2)
      refine ((h1.sub h2).add h3).congr fun z => ?_
      simp only [pow_zero, pow_one, mul_one, one_mul, mul_zero]; ring_nf
    have hsum_KH : Summable (fun z : Fin m → ℤ =>
        let v := B₀.mulVec (fun i => (z i : ℝ))
        CylindricalCert.KH m ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
          Real.exp (-Real.pi * sqNorm v)) := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hM2s : Summable (fun z : Fin m → ℤ =>
          let v := B₀.mulVec (fun i => (z i : ℝ))
          (Real.pi * sqNorm v) * Real.exp (-Real.pi * sqNorm v)) := by
        simpa [mul_one] using summable_M2 hB₀ne zero_lt_one
      have hcomb := ((hsum_ax.sub (hM2s.mul_left (((m : ℝ) - 1) / (m : ℝ) ^ 2))).sub
        (hsum_KE.mul_left (Real.pi * (((m : ℝ) - 2) / (m : ℝ))))).mul_left 4
      refine hcomb.congr fun z => ?_
      simp only [CylindricalCert.KH, CylindricalCert.KE]
      field_simp [hm_ne]; ring
    have hKH : KH_sum ≤ 0 := by
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hax := axis_hessian_le_zero_of_strictlyStable_max (by omega) hB₀ zero_lt_one hmax he
      have hM2s : Summable (fun z : Fin m → ℤ =>
          let v := B₀.mulVec (fun i => (z i : ℝ))
          (Real.pi * sqNorm v) * Real.exp (-Real.pi * sqNorm v)) := by
        simpa [mul_one] using summable_M2 hB₀ne zero_lt_one
      have hrew : ∀ z : Fin m → ℤ,
          let v := B₀.mulVec (fun i => (z i : ℝ))
          CylindricalCert.KH m ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
            Real.exp (-Real.pi * sqNorm v) =
          4 * (((Real.pi * ((((m : ℝ) - 1) / (m : ℝ)) * (dot v e) ^ 2 -
              (1 / (m : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2 *
              Real.exp (-Real.pi * sqNorm v) -
            (((m : ℝ) - 1) / (m : ℝ) ^ 2) * ((Real.pi * sqNorm v) * Real.exp (-Real.pi * sqNorm v))) -
            (Real.pi * (((m : ℝ) - 2) / (m : ℝ))) *
              (CylindricalCert.KE m ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
                Real.exp (-Real.pi * sqNorm v))) := by
        intro z; simp only [CylindricalCert.KH, CylindricalCert.KE]; field_simp [hm_ne]; ring
      dsimp only [KH_sum]
      simp_rw [hrew, tsum_mul_left,
        (hsum_ax.sub (hM2s.mul_left _)).tsum_sub (hsum_KE.mul_left _),
        hsum_ax.tsum_sub (hM2s.mul_left _), tsum_mul_left]
      have hM2_eq : (∑' z : Fin m → ℤ,
          (Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) *
            Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) = M2 B₀ 1 := by
        unfold M2; refine tsum_congr fun z => by ring_nf
      have hax' : (∑' z : Fin m → ℤ,
          (Real.pi * ((((m : ℝ) - 1) / (m : ℝ)) * (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2 -
            (1 / (m : ℝ)) * (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) -
              (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2))) ^ 2 *
            Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) ≤
          ((m : ℝ) - 1) / (m : ℝ) ^ 2 * M2 B₀ 1 := by
        convert hax using 2; ext z; ring_nf
      rw [hM2_eq]
      change 4 * ((_ - _) - _ * KE_sum) ≤ 0
      rw [hKE, mul_zero, sub_zero]
      linarith
    -- 4. hPrimal and hDual from checkCert21_sound_all!
    have hPrimal : ∀ c : CylindricalCert.Cert21, c.n = m → CylindricalCert.checkCert21 c = true →
        c.La.toReal ≤ L → L ≤ c.Lb.toReal →
        2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) ≤
          KH_sum + c.mu.toReal * KE_sum +
            (∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal * P_basis_sum a b) -
            c.gamma.toReal * (theta B₀ 1 - 1) := by
      intro c hcn hchk hLa hLb
      have hsound := CylindricalCert.checkCert21_sound_all c hchk
      have hQp_nn := hsound.2.2.2.2.2.1
      -- Define f(z) = if z = 0 then 0 else c.Qp (s v) (r v) * exp(-π * sqNorm v).
      let f : (Fin m → ℤ) → ℝ := fun z => if z = 0 then 0 else
        let v := B₀.mulVec (fun i => (z i : ℝ))
        c.Qp ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) * Real.exp (-Real.pi * sqNorm v)
      have hf_nn : ∀ z : Fin m → ℤ, 0 ≤ f z := by
        intro z
        dsimp only [f]
        split_ifs with hz
        · exact le_rfl
        · set v := B₀.mulVec (fun i => (z i : ℝ))
          have hsq_ge : c.La.toReal ^ 2 ≤ sqNorm v :=
            le_trans (pow_le_pow_left₀ (by linarith [hsound.2.1]) hLa 2) (hL_min z hz)
          have hrho_ge : max 0 (c.La.toReal ^ 2 - (dot v e) ^ 2) ≤ sqNorm v - (dot v e) ^ 2 :=
            max_le (sub_nonneg.mpr (dot_sq_le_sqNorm he v)) (by linarith)
          exact mul_nonneg (hQp_nn ((dot v e) ^ 2) (sq_nonneg _) _ hrho_ge) (Real.exp_nonneg _)
      -- Show f is summable and compute ∑' z, f z.
      have hsum_th0 : Summable (fun z : Fin m → ℤ =>
          if z = 0 then (0 : ℝ) else Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
        have h1 : Summable (fun z : Fin m → ℤ => Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
          simpa [mul_one] using summable_exp_theta hB₀ne zero_lt_one
        exact h1.of_nonneg_of_le (fun z => by split_ifs <;> positivity)
          (fun z => by split_ifs; exact Real.exp_nonneg _; exact le_rfl)
      have hsum_P0 : ∀ (a : Fin 3) (b : Fin 2), Summable (fun z : Fin m → ℤ =>
          if z = 0 then (0 : ℝ) else
            let v := B₀.mulVec (fun i => (z i : ℝ))
            CylindricalCert.basisPoly m a b ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
              Real.exp (-Real.pi * sqNorm v)) := by
        intro a b
        have h1 := hsum_basis hB₀ne a b
        refine Summable.of_norm_bounded h1.norm fun z => ?_
        split_ifs
        · simp only [norm_zero, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
        · exact le_rfl
      have hsum_Psum : Summable (fun z : Fin m → ℤ =>
          ∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal *
            (if z = 0 then (0 : ℝ) else
              let v := B₀.mulVec (fun i => (z i : ℝ))
              CylindricalCert.basisPoly m a b ((dot v e) ^ 2) (sqNorm v - (dot v e) ^ 2) *
                Real.exp (-Real.pi * sqNorm v))) :=
        summable_sum fun a _ => summable_sum fun b _ => (hsum_P0 a b).mul_left _
      have hf_eq : ∀ z : Fin m → ℤ, f z =
          (CylindricalCert.KH m ((dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)
              (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2) *
            Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) +
          c.mu.toReal * (CylindricalCert.KE m ((dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)
              (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2) *
            Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) +
          ∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal *
            (if z = 0 then (0 : ℝ) else
              CylindricalCert.basisPoly m a b ((dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)
                (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2) *
              Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))))) -
          c.gamma.toReal * (if z = 0 then (0 : ℝ) else
            Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
        intro z
        dsimp only [f]
        split_ifs with hz
        · subst hz
          have h0 : (fun i : Fin m => ((0 : Fin m → ℤ) i : ℝ)) = 0 := by ext i; simp
          rw [h0, Matrix.mulVec_zero, dot_zero_left, sqNorm, dot_zero_left]
          simp [CylindricalCert.KH, CylindricalCert.KE]
        · simp only [CylindricalCert.Cert21.Qp, CylindricalCert.Cert21.P, hcn, sub_mul, add_mul,
            Finset.sum_mul, mul_assoc]
      have hf_sum : Summable f :=
        (((hsum_KH.add (hsum_KE.mul_left _)).add hsum_Psum).sub (hsum_th0.mul_left _)).congr
          fun z => (hf_eq z).symm
      have htsum_f : ∑' z : Fin m → ℤ, f z =
          KH_sum + c.mu.toReal * KE_sum +
            (∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal * P_basis_sum a b) -
            c.gamma.toReal * (theta B₀ 1 - 1) := by
        simp_rw [hf_eq]
        rw [((hsum_KH.add (hsum_KE.mul_left _)).add hsum_Psum).tsum_sub (hsum_th0.mul_left _),
          (hsum_KH.add (hsum_KE.mul_left _)).tsum_add hsum_Psum,
          hsum_KH.tsum_add (hsum_KE.mul_left _), tsum_mul_left, tsum_mul_left]
        have hP_tsum : (∑' z : Fin m → ℤ, ∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal *
            (if z = 0 then (0 : ℝ) else
              CylindricalCert.basisPoly m a b ((dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)
                (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2) *
              Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))))) =
            ∑ a : Fin 3, ∑ b : Fin 2, (c.coeff a b).toReal * P_basis_sum a b := by
          rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => (hsum_P0 a b).mul_left _]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Summable.tsum_finsetSum fun b _ => (hsum_P0 a b).mul_left _]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [tsum_mul_left]
        have hth_sub : (∑' z : Fin m → ℤ,
            if z = 0 then (0 : ℝ) else Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) =
            theta B₀ 1 - 1 := by
          have hs1 : Summable (fun z : Fin m → ℤ =>
              Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
            simpa [mul_one] using summable_exp_theta hB₀ne zero_lt_one
          have h0 := hs1.tsum_eq_add_tsum_ite (0 : Fin m → ℤ)
          have ht0 : Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => ((0 : Fin m → ℤ) i : ℝ)))) = 1 := by
            have : (fun i : Fin m => ((0 : Fin m → ℤ) i : ℝ)) = 0 := by ext i; simp
            rw [this, Matrix.mulVec_zero, sqNorm, dot_zero_left, mul_zero, Real.exp_zero]
          have hth_eq : theta B₀ 1 = ∑' z : Fin m → ℤ,
              Real.exp (-Real.pi * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) := by
            unfold theta; refine tsum_congr fun z => by ring_nf
          linarith
        rw [hP_tsum, hth_sub]
      rw [← htsum_f]
      -- Bound ∑' z, f z from below by the pair {z₀, -z₀}!
      have hneg_ne : z₀ ≠ -z₀ := by
        intro h; apply hz₀_ne; funext i
        have hi := congr_fun h i; simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; omega
      have hneg0 : -z₀ ≠ 0 := neg_ne_zero.mpr hz₀_ne
      have hle := hf_sum.sum_le_tsum ({z₀, -z₀} : Finset (Fin m → ℤ)) (fun z _ => hf_nn z)
      rw [Finset.sum_pair hneg_ne] at hle
      have hdot_v0 : dot v₀ e = L := by
        simp only [e, dot_smul_right]; change L⁻¹ * sqNorm v₀ = L; rw [hL_eq]; field_simp [ne_of_gt hL_pos]
      have hfz0 : f z₀ = c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) := by
        simp only [f, hz₀_ne, ↓reduceIte]
        change c.Qp ((dot v₀ e) ^ 2) (sqNorm v₀ - (dot v₀ e) ^ 2) * Real.exp (-Real.pi * sqNorm v₀) = _
        rw [hdot_v0, hL_eq, sub_self]
      have hfneg : f (-z₀) = c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) := by
        simp only [f, hneg0, ↓reduceIte]
        have hv_neg : B₀.mulVec (fun i => ((-z₀) i : ℝ)) = -v₀ := by
          have : (fun i : Fin m => ((-z₀) i : ℝ)) = -(fun i : Fin m => (z₀ i : ℝ)) := by ext i; simp
          rw [this, Matrix.mulVec_neg]
        rw [hv_neg, dot_neg_left, sqNorm_neg, neg_sq, hdot_v0, hL_eq, sub_self]
      linarith
    have hDual : ∀ c : CylindricalCert.Cert21, c.n = m → CylindricalCert.checkCert21 c = true →
        c.La.toReal ≤ L → L ≤ c.Lb.toReal →
        0 ≤ -(∑ a : Fin 3, ∑ b : Fin 2,
            CylindricalCert.basisSign a b * (c.coeff a b).toReal * Phat_basis_sum a b) := by
      intro c hcn hchk hLa hLb
      have hsound := CylindricalCert.checkCert21_sound_all c hchk
      have hQd_nn := hsound.2.2.2.2.2.2.1 L hLa hLb
      let g : (Fin m → ℤ) → ℝ := fun w => if w = 0 then 0 else
        let u := (dualBasis B₀).mulVec (fun i => (w i : ℝ))
        c.Qd ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) * Real.exp (-Real.pi * sqNorm u)
      have hg_nn : ∀ w : Fin m → ℤ, 0 ≤ g w := by
        intro w
        dsimp only [g]
        split_ifs with hw
        · exact le_rfl
        · set u := (dualBasis B₀).mulVec (fun i => (w i : ℝ))
          have hquant := dual_quantization hB₀ne z₀ hL_pos w
          set k : ℕ := Int.natAbs (∑ i : Fin m, z₀ i * w i)
          have hdot_eq : (dot u e) ^ 2 = (k : ℝ) ^ 2 / L ^ 2 := hquant
          have hrho_ge : max 0 (L ^ 2 - (k : ℝ) ^ 2 / L ^ 2) ≤ sqNorm u - (k : ℝ) ^ 2 / L ^ 2 :=
            max_le (by rw [← hdot_eq]; exact sub_nonneg.mpr (dot_sq_le_sqNorm he u))
              (by linarith [hLd_min w hw])
          rw [hdot_eq]
          exact mul_nonneg (hQd_nn k _ hrho_ge) (Real.exp_nonneg _)
      have hsum_D0 : ∀ (a : Fin 3) (b : Fin 2), Summable (fun w : Fin m → ℤ =>
          if w = 0 then (0 : ℝ) else
            let u := (dualBasis B₀).mulVec (fun i => (w i : ℝ))
            CylindricalCert.basisPoly m a b ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) *
              Real.exp (-Real.pi * sqNorm u)) := by
        intro a b
        have h1 := hsum_basis hB₀dne a b
        refine Summable.of_norm_bounded h1.norm fun w => ?_
        split_ifs
        · simp only [norm_zero, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
        · exact le_rfl
      have hg_eq : ∀ w : Fin m → ℤ, g w =
          -(∑ a : Fin 3, ∑ b : Fin 2,
            (CylindricalCert.basisSign a b * (c.coeff a b).toReal) *
              (if w = 0 then (0 : ℝ) else
                let u := (dualBasis B₀).mulVec (fun i => (w i : ℝ))
                CylindricalCert.basisPoly m a b ((dot u e) ^ 2) (sqNorm u - (dot u e) ^ 2) *
                  Real.exp (-Real.pi * sqNorm u))) := by
        intro w
        dsimp only [g]
        split_ifs with hw
        · simp
        · simp only [CylindricalCert.Cert21.Qd, CylindricalCert.Cert21.Phat, hcn, neg_mul]
          congr 1
          simp_rw [Finset.sum_mul, mul_assoc]
      have htsum_g : ∑' w : Fin m → ℤ, g w =
          -(∑ a : Fin 3, ∑ b : Fin 2,
            CylindricalCert.basisSign a b * (c.coeff a b).toReal * Phat_basis_sum a b) := by
        simp_rw [hg_eq, tsum_neg]
        congr 1
        rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => (hsum_D0 a b).mul_left _]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Summable.tsum_finsetSum fun b _ => (hsum_D0 a b).mul_left _]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [tsum_mul_left]
      rw [← htsum_g]
      exact tsum_nonneg hg_nn
    exact CylindricalCert.no_interior_global_max_8_to_24 hm8 hm24 hL1 hLend
      hPoisson hKH hKE hΘ_lb hPrimal hDual
  · -- Case 2: L > L_end m — Elementary Lemma 1 immediately gives theta B₀ 1 < theta0Q ^ m!
    push Not at hLend
    have hL1_lt := CylindricalCert.L_end_gt_L1 hm8 hm24
    have hLend_pos : 0 < (CylindricalCert.L_end m).toReal := by
      interval_cases m <;> norm_num [CylindricalCert.L_end, CylindricalCert.QPair.toReal]
    have hL2_gt : (m : ℝ) / (4 * Real.pi) * (1 + 1 / ((CylindricalCert.theta0Q : ℝ) ^ m - 1)) < L ^ 2 :=
      lt_trans hL1_lt (pow_lt_pow_left₀ hLend (le_of_lt (by linarith)) two_ne_zero)
    have hM2_pois : M2 B₀ 1 + M2 (dualBasis B₀) 1 = (m : ℝ) / 2 * theta B₀ 1 := by
      simpa using M2_poisson hB₀.1 zero_lt_one
    have hM2_p : Real.pi * L ^ 2 * (theta B₀ 1 - 1) ≤ M2 B₀ 1 := by
      simpa [mul_one] using M2_ge_pi_mul_Lsq hB₀ne zero_lt_one hL_min
    have hth_d : theta (dualBasis B₀) 1 = theta B₀ 1 := by
      have hp := theta_poisson hB₀.1 zero_lt_one; simpa using hp.symm
    have hM2_d : Real.pi * L ^ 2 * (theta B₀ 1 - 1) ≤ M2 (dualBasis B₀) 1 := by
      rw [← hth_d]
      simpa [mul_one] using M2_ge_pi_mul_Lsq hB₀dne zero_lt_one hLd_min
    have hlt := CylindricalCert.theta_lt_thetaZn_of_L_gt_L1 (by omega)
      (by norm_num [CylindricalCert.theta0Q] : (1 : ℝ) < (CylindricalCert.theta0Q : ℝ))
      hM2_pois hM2_p hM2_d hL2_gt
    linarith

/-- **End-to-End Theorem B (`stable_theta_le_t1_le_24`)**:
For every dimension `1 ≤ n ≤ 24` and every stable lattice `B`,
`theta B 1 ≤ thetaZn n 1`, with equality if and only if `B` is orthogonal-unimodular
equivalent to `ℤⁿ`. -/
theorem stable_theta_le_t1_le_24 {n : ℕ} (_hn1 : 1 ≤ n) (hn24 : n ≤ 24)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsStable n B) :
    theta B 1 ≤ thetaZn n 1 ∧ (theta B 1 = thetaZn n 1 ↔ IsOrthEquiv B 1) := by
  refine stable_theta_of_no_strictlyStable_max n zero_lt_one (fun m hm2 hmn => ?_) B hB
  by_cases hm7 : m ≤ 7
  · exact no_strictlyStable_max_le_7 hm2 hm7 le_rfl
  · exact no_strictlyStable_max_8_to_24 (by omega) (le_trans hmn hn24)

/-! ### Section 6: Theorem C (`universal_dual_shortest_vector_of_strictlyStable_max`) & Theorem D -/

/-- **End-to-End Theorem C (`universal_dual_shortest_vector_of_strictlyStable_max`)**:
For ANY dimension `n ≥ 2`, ANY `t > 0`, and ANY strictly stable maximizer `B₀` of `theta · t`,
every nonzero dual lattice vector `w₀` with squared length `lambda1_star²` satisfies
`lambda1_star² ≥ π t / (√((n - 1)/n) + √((n + 2)/(2n)))²` (hence `> (π / 3) t > 1.047 t`). -/
theorem universal_dual_shortest_vector_of_strictlyStable_max
    {n : ℕ} (hn : 2 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t lambda1_star : ℝ} (ht : 0 < t) (hlam : 0 < lambda1_star)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t)
    (hdual_vec : ∃ w₀ : Fin n → ℤ, w₀ ≠ 0 ∧
      sqNorm ((dualBasis B₀).mulVec (fun i => (w₀ i : ℝ))) = lambda1_star ^ 2) :
    Real.pi * t /
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 ≤
      lambda1_star ^ 2 := by
  obtain ⟨w₀, hw₀_ne, hw₀_len⟩ := hdual_vec
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  let u₀ : Fin n → ℝ := (dualBasis B₀).mulVec (fun i => (w₀ i : ℝ))
  let e : Fin n → ℝ := lambda1_star⁻¹ • u₀
  have he : sqNorm e = 1 := by
    simp only [e, sqNorm, dot_smul_left, dot_smul_right]
    change lambda1_star⁻¹ * (lambda1_star⁻¹ * sqNorm u₀) = 1
    rw [hw₀_len]; field_simp [ne_of_gt hlam]
  let p : (Fin n → ℤ) → ℝ := fun z =>
    Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))
  let W : (Fin n → ℤ) → ℝ := fun z =>
    Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))
  let Z : (Fin n → ℤ) → ℝ := fun z =>
    Real.sqrt (Real.pi * t) * dot (B₀.mulVec (fun i => (z i : ℝ))) e
  have hZ2_eq : ∀ z : Fin n → ℤ,
      Z z ^ 2 = Real.pi * t * (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2 := by
    intro z; dsimp only [Z]; rw [mul_pow, Real.sq_sqrt (mul_pos Real.pi_pos ht).le]
  have hW2 : Summable (fun z => p z * W z ^ 2) := by
    refine ((summable_sqNorm_pow_mul_exp hB₀ne ht 2).mul_left ((Real.pi * t) ^ 2)).congr fun z => ?_
    dsimp only [p, W]; ring
  have hZ2 : Summable (fun z => p z * Z z ^ 2) := by
    refine ((summable_cylindrical_monomial hB₀ne he ht 1 0).mul_left (Real.pi * t)).congr fun z => ?_
    rw [hZ2_eq]; dsimp only [p]; simp only [mul_one, pow_zero]; ring
  have hZ4 : Summable (fun z => p z * Z z ^ 4) := by
    refine ((summable_cylindrical_monomial hB₀ne he ht 2 0).mul_left ((Real.pi * t) ^ 2)).congr fun z => ?_
    have h4 : Z z ^ 4 = (Z z ^ 2) ^ 2 := by ring
    rw [h4, hZ2_eq]; dsimp only [p]; simp only [pow_zero, mul_one]; ring
  have hVar : Summable (fun z => p z * (Z z ^ 2 - W z / (n : ℝ)) ^ 2) := by
    have h1 := (summable_cylindrical_monomial hB₀ne he ht 2 0).mul_left
      ((Real.pi * t) ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) ^ 2)
    have h2 := (summable_cylindrical_monomial hB₀ne he ht 1 1).mul_left
      (2 * (Real.pi * t) ^ 2 * (((n : ℝ) - 1) / (n : ℝ)) * (1 / (n : ℝ)))
    have h3 := (summable_cylindrical_monomial hB₀ne he ht 0 2).mul_left
      ((Real.pi * t) ^ 2 * (1 / (n : ℝ)) ^ 2)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    refine ((h1.sub h2).add h3).congr fun z => ?_
    rw [hZ2_eq]; dsimp only [p, W]; simp only [pow_zero, pow_one, mul_one, one_mul, mul_zero]
    field_simp [hn_ne]; ring
  have h_quant : ∀ z : Fin n → ℤ, Z z ^ 2 = 0 ∨ Real.pi * t / lambda1_star ^ 2 ≤ Z z ^ 2 := by
    intro z
    have hdot : dot (B₀.mulVec (fun i => (z i : ℝ))) e =
        ((∑ i : Fin n, z i * w₀ i : ℤ) : ℝ) / lambda1_star := by
      simp only [e, u₀, dot_smul_right, dot_mulVec_dualBasis_eq hB₀ne, div_eq_inv_mul]
      congr 1; simp [dot]
    rw [hZ2_eq, hdot, div_pow]
    set k : ℤ := ∑ i : Fin n, z i * w₀ i
    by_cases hk : k = 0
    · left; simp [hk]
    · right
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk, sq_abs k]
        exact_mod_cast this
      have hpos : 0 ≤ Real.pi * t / lambda1_star ^ 2 := by positivity
      calc Real.pi * t / lambda1_star ^ 2
          = (Real.pi * t / lambda1_star ^ 2) * 1 := (mul_one _).symm
        _ ≤ (Real.pi * t / lambda1_star ^ 2) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hk1 hpos
        _ = Real.pi * t * ((k : ℝ) ^ 2 / lambda1_star ^ 2) := by ring
  have h_pos : 0 < ∑' z : Fin n → ℤ, p z * Z z ^ 2 := by
    have hex : ∃ i₀ : Fin n, w₀ i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw₀_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let z₁ : Fin n → ℤ := Pi.single i₀ 1
    have hdot1 : dot (B₀.mulVec (fun i => (z₁ i : ℝ))) e = (w₀ i₀ : ℝ) / lambda1_star := by
      simp only [e, u₀, dot_smul_right, dot_mulVec_dualBasis_eq hB₀ne, div_eq_inv_mul]
      congr 1
      simp [dot, z₁, Pi.single_apply]
    have hZ1_pos : 0 < Z z₁ ^ 2 := by
      rw [hZ2_eq, hdot1, div_pow]
      have hw_ne : (w₀ i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
      exact mul_pos (mul_pos Real.pi_pos ht) (div_pos (sq_pos_of_ne_zero hw_ne) (sq_pos_of_pos hlam))
    have hterm_pos : 0 < p z₁ * Z z₁ ^ 2 := mul_pos (Real.exp_pos _) hZ1_pos
    exact lt_of_lt_of_le hterm_pos (hZ2.le_tsum z₁ fun z _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  have h_eutaxy : ∑' z : Fin n → ℤ, p z * Z z ^ 2 = (1 / (n : ℝ)) * ∑' z : Fin n → ℤ, p z * W z := by
    have heut := eutaxy_of_strictlyStable_max (by omega) hB₀ ht hmax he
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hW1 : Summable (fun z => p z * W z) := by
      refine (summable_M2 hB₀ne ht).congr fun z => by dsimp only [p, W]; ring
    have hdiff : ∑' z : Fin n → ℤ, (p z * Z z ^ 2 - (1 / (n : ℝ)) * (p z * W z)) = 0 := by
      have hrew : ∀ z : Fin n → ℤ, p z * Z z ^ 2 - (1 / (n : ℝ)) * (p z * W z) =
          (Real.pi * t) * ((((n : ℝ) - 1) / (n : ℝ) * (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2 -
            (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) -
              (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)) *
            Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
        intro z; rw [hZ2_eq]; dsimp only [p, W]; field_simp [hn_ne]; ring
      simp_rw [hrew, tsum_mul_left, heut, mul_zero]
    rw [hZ2.tsum_sub (hW1.mul_left _), tsum_mul_left] at hdiff
    linarith
  have h_lap : ∑' z : Fin n → ℤ, p z * W z ^ 2 ≤ ((n : ℝ) + 2) / 2 * ∑' z : Fin n → ℤ, p z * W z := by
    obtain ⟨_, hlap⟩ := laplacian_le_zero_of_strictlyStable_max hn hB₀ ht hmax
    have hW1 : Summable (fun z => p z * W z) := by
      refine (summable_M2 hB₀ne ht).congr fun z => by dsimp only [p, W]; ring
    have hrew : ∀ z : Fin n → ℤ,
        (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) *
          (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - ((n : ℝ) + 2) / 2) *
          Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) =
        p z * W z ^ 2 - (((n : ℝ) + 2) / 2) * (p z * W z) := by
      intro z; dsimp only [p, W]; ring
    simp_rw [hrew] at hlap
    rw [hW2.tsum_sub (hW1.mul_left _), tsum_mul_left] at hlap
    linarith
  have h_var : ∑' z : Fin n → ℤ, p z * (Z z ^ 2 - W z / (n : ℝ)) ^ 2 ≤
      ((n : ℝ) - 1) / (n : ℝ) * ∑' z : Fin n → ℤ, p z * Z z ^ 2 := by
    have hax := axis_hessian_le_zero_of_strictlyStable_max (by omega) hB₀ ht hmax he
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hLHS : ∑' z : Fin n → ℤ, p z * (Z z ^ 2 - W z / (n : ℝ)) ^ 2 =
        ∑' z : Fin n → ℤ,
          let v := B₀.mulVec (fun i => (z i : ℝ))
          (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
            (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2 *
            Real.exp (-Real.pi * t * sqNorm v) := by
      refine tsum_congr fun z => ?_
      rw [hZ2_eq]; dsimp only [p, W]; field_simp [hn_ne]; ring
    have hM2_eq : M2 B₀ t = ∑' z : Fin n → ℤ, p z * W z := by
      unfold M2; refine tsum_congr fun z => by dsimp only [p, W]; ring
    rw [hLHS, h_eutaxy, ← hM2_eq]
    have hfac : ((n : ℝ) - 1) / (n : ℝ) * (1 / (n : ℝ) * M2 B₀ t) =
        ((n : ℝ) - 1) / (n : ℝ) ^ 2 * M2 B₀ t := by field_simp [hn_ne]
    linarith
  exact (Barrier32.universal_dual_packing_bound n hn t lambda1_star ht hlam p W Z
    (fun _ => Real.exp_nonneg _) hW2 hZ2 hZ4 hVar h_quant h_pos h_eutaxy h_lap h_var).2

/-- Re-export of the 32-dimensional extremal even unimodular theta series strict local
maximum Hessian theorem (`Barrier32.extremal_32_strict_local_max_hessian`). -/
theorem extremal_32_strict_local_max_hessian :
    (2 / 34 : ℝ) * ∑' m : ℕ, (2 * Real.pi * (m : ℝ)) ^ 2 * (Barrier32.theta32Coeff m : ℝ) *
      Real.exp (-2 * Real.pi * (m : ℝ)) <
    ∑' m : ℕ, (2 * Real.pi * (m : ℝ)) * (Barrier32.theta32Coeff m : ℝ) *
      Real.exp (-2 * Real.pi * (m : ℝ)) :=
  Barrier32.extremal_32_strict_local_max_hessian

end StableTheta
