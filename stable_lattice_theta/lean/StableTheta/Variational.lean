import StableTheta.Poisson
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Variational Framework for Stable Lattices and Theta Functions

This file formalizes:
1. Shortest vector existence (`exists_shortest_vector`)
2. Compactness of the moduli space of stable lattices and existence of a global maximizer
   (`exists_global_maximizer_theta`)
3. Boundary splitting for non-strictly-stable lattices and its equality characterization
   (`theta_le_mul_of_not_strictlyStable`)
4. Openness of strict stability along continuous 1-parameter `SL_n(ℝ)` curves via Cauchy-Binet
   (`strictlyStable_open_curves`)
5. First- and second-derivative variational tests at a strictly stable local maximizer:
   - Isotropic Laplacian bound (`laplacian_le_zero_of_strictlyStable_max`) and ERSD bounds
   - Axisymmetric curve `axisCurve`, exact eutaxy (`eutaxy_of_strictlyStable_max`), and
     directional Hessian bound (`axis_hessian_le_zero_of_strictlyStable_max`)
6. Master induction theorem (`stable_theta_of_no_strictlyStable_max`).
-/

open scoped BigOperators Matrix Real Topology ENNReal
open MeasureTheory Set

namespace StableTheta

/-! ### Orthogonal and unimodular equivalence, and basic `subDetSq` properties -/

/-- Two `n × n` real matrices are orthogonal-unimodular equivalent (`O(n) × GL_n(ℤ)`)
if `B₁ = Q * B₂ * U` for an orthogonal `Q` and unimodular integer matrix `U`. -/
def IsOrthEquiv {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℤ),
    Qᵀ * Q = 1 ∧ IsUnit U.det ∧ B₁ = Q * B₂ * U.map (Int.cast : ℤ → ℝ)

lemma isOrthEquiv_refl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : IsOrthEquiv B B :=
  ⟨1, 1, by simp, by simp, by simp⟩

lemma orth_det_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    Q.det ^ 2 = 1 := by
  have h : (Qᵀ * Q).det = 1 := by rw [hQ, Matrix.det_one]
  rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at h

lemma orth_abs_det {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    |Q.det| = 1 := by
  have h := orth_det_sq hQ
  rw [← sq_abs] at h
  nlinarith [abs_nonneg Q.det]

lemma orth_mul_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    Q * Qᵀ = 1 := by
  have hQne : Q.det ≠ 0 := by
    intro h0; have := orth_det_sq hQ; rw [h0, zero_pow two_ne_zero] at this; exact zero_ne_one this
  have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQne
  have hinv : Qᵀ = Q⁻¹ := by
    calc
      Qᵀ = Qᵀ * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hunit, Matrix.mul_one]
      _ = (Qᵀ * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = Q⁻¹ := by rw [hQ, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv Q hunit]

lemma orth_sqNorm_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (x : Fin n → ℝ) :
    sqNorm (Q.mulVec x) = sqNorm x := by
  rw [sqNorm, dot_mulVec_eq_dot_vecMul, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rfl

lemma orth_dot_mulVec {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (x y : Fin n → ℝ) :
    dot (Q.mulVec x) (Q.mulVec y) = dot x y := by
  rw [dot_mulVec_eq_dot_vecMul, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

lemma int_unit_det_abs {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    |(U.map (Int.cast : ℤ → ℝ)).det| = 1 := by
  have hcast : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  rw [hcast]
  rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]

lemma int_unit_exists_inv {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    ∃ V : Matrix (Fin n) (Fin n) ℤ, U * V = 1 ∧ V * U = 1 ∧ IsUnit V.det := by
  refine ⟨U⁻¹, Matrix.mul_nonsing_inv U hU, Matrix.nonsing_inv_mul U hU, ?_⟩
  have h : U.det * U⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv U hU, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨U.det, by rw [mul_comm]; exact h⟩

lemma isOrthEquiv_symm {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrthEquiv B₁ B₂) : IsOrthEquiv B₂ B₁ := by
  obtain ⟨Q, U, hQ, hU, hEq⟩ := h
  obtain ⟨V, hUV, hVU, hV⟩ := int_unit_exists_inv hU
  refine ⟨Qᵀ, V, by rw [Matrix.transpose_transpose, orth_mul_transpose hQ], hV, ?_⟩
  have hUV_R : U.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) = 1 := by
    have hmul : U.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) =
        (U * V).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul, hUV]
    ext i j; simp [Matrix.one_apply]
  rw [hEq, Matrix.mul_assoc, Matrix.mul_assoc, hUV_R, Matrix.mul_one, ← Matrix.mul_assoc, hQ,
    Matrix.one_mul]

lemma isOrthEquiv_trans {n : ℕ} {B₁ B₂ B₃ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsOrthEquiv B₁ B₂) (h₂ : IsOrthEquiv B₂ B₃) : IsOrthEquiv B₁ B₃ := by
  obtain ⟨Q₁, U₁, hQ₁, hU₁, hEq₁⟩ := h₁
  obtain ⟨Q₂, U₂, hQ₂, hU₂, hEq₂⟩ := h₂
  refine ⟨Q₁ * Q₂, U₂ * U₁, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ, hQ₁, Matrix.one_mul, hQ₂]
  · rw [Matrix.det_mul]; exact hU₂.mul hU₁
  · have hmul : (U₂ * U₁).map (Int.cast : ℤ → ℝ) =
        U₂.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hEq₁, hEq₂, hmul]
    simp only [Matrix.mul_assoc]

lemma subDetSq_orth_mul {n k : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (M : Matrix (Fin n) (Fin k) ℤ) :
    subDetSq (Q * B) M = subDetSq B M := by
  unfold subDetSq
  have h : (Q * B * M.map (Int.cast : ℤ → ℝ))ᵀ * (Q * B * M.map (Int.cast : ℤ → ℝ)) =
      (B * M.map (Int.cast : ℤ → ℝ))ᵀ * (B * M.map (Int.cast : ℤ → ℝ)) := by
    rw [Matrix.mul_assoc Q, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ,
      hQ, Matrix.one_mul]
  rw [h]

lemma subDetSq_mul_int {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℤ) (M : Matrix (Fin n) (Fin k) ℤ) :
    subDetSq (B * U.map (Int.cast : ℤ → ℝ)) M = subDetSq B (U * M) := by
  unfold subDetSq
  have h : U.map (Int.cast : ℤ → ℝ) * M.map (Int.cast : ℤ → ℝ) = (U * M).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [Matrix.mul_assoc, h]

lemma isStable_of_isOrthEquiv {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrthEquiv B₁ B₂) (h₂ : IsStable n B₂) : IsStable n B₁ := by
  obtain ⟨Q, U, hQ, hU, hEq⟩ := h
  subst hEq
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, orth_abs_det hQ,
      h₂.1, int_unit_det_abs hU, one_mul, one_mul]
  · intro k hk1 hkn M hM
    rw [Matrix.mul_assoc, subDetSq_orth_mul hQ, subDetSq_mul_int] at hM ⊢
    exact h₂.2 k hk1 hkn (U * M) hM

lemma isStrictlyStable_of_isOrthEquiv {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrthEquiv B₁ B₂) (h₂ : IsStrictlyStable n B₂) : IsStrictlyStable n B₁ := by
  obtain ⟨Q, U, hQ, hU, hEq⟩ := h
  subst hEq
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, orth_abs_det hQ,
      h₂.1, int_unit_det_abs hU, one_mul, one_mul]
  · intro k hk1 hkn M hM
    rw [Matrix.mul_assoc, subDetSq_orth_mul hQ, subDetSq_mul_int] at hM ⊢
    exact h₂.2 k hk1 hkn (U * M) hM

lemma theta_orth_mul {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) (t : ℝ) :
    theta (Q * B) t = theta B t := by
  unfold theta
  refine tsum_congr fun z => ?_
  rw [← Matrix.mulVec_mulVec, orth_sqNorm_mulVec hQ]

lemma theta_mul_int {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : IsUnit U.det) (t : ℝ) :
    theta (B * U.map (Int.cast : ℤ → ℝ)) t = theta B t := by
  obtain ⟨V, hUV, hVU, _⟩ := int_unit_exists_inv hU
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := U.mulVec
      invFun := V.mulVec
      left_inv := fun z => by rw [Matrix.mulVec_mulVec, hVU, Matrix.one_mulVec]
      right_inv := fun z => by rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec] }
  unfold theta
  rw [← e.tsum_eq (fun z : Fin n → ℤ =>
    Real.exp (-Real.pi * t * sqNorm (B.mulVec (fun i => (z i : ℝ)))))]
  refine tsum_congr fun z => ?_
  have hcast : (fun i => ((U.mulVec z) i : ℝ)) =
      (U.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (z i : ℝ)) := by
    funext i; simp [Matrix.mulVec, dotProduct]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hcast, Matrix.mulVec_mulVec]

lemma theta_of_isOrthEquiv {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : IsOrthEquiv B₁ B₂) (t : ℝ) :
    theta B₁ t = theta B₂ t := by
  obtain ⟨Q, U, hQ, hU, hEq⟩ := h
  rw [hEq, Matrix.mul_assoc, theta_orth_mul hQ, theta_mul_int B₂ hU]

/-- `subDetSq B M ≥ 0` always, and `subDetSq B M ≠ 0 ↔ Function.Injective (B * M_ℝ).mulVec`. -/
lemma gram_det_pos_of_injective {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : Function.Injective A.mulVec) :
    0 < (Aᵀ * A).det := by
  have hpd : (Aᵀ * A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
    · have hAx : A.mulVec x ≠ 0 := by
        intro h0
        apply hx
        exact hA (by rw [h0, Matrix.mulVec_zero])
      have hdot : dotProduct (star x) ((Aᵀ * A).mulVec x) = sqNorm (A.mulVec x) := by
        simp only [star_trivial]
        change dot x ((Aᵀ * A).mulVec x) = sqNorm (A.mulVec x)
        rw [← Matrix.mulVec_mulVec, ← dot_mulVec_eq_dot_vecMul]
        rfl
      rw [hdot]
      exact sqNorm_pos_of_ne_zero hAx
  exact hpd.det_pos

lemma gram_det_eq_zero_of_not_injective {n k : ℕ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : ¬ Function.Injective A.mulVec) :
    (Aᵀ * A).det = 0 := by
  have hne : ∃ v : Fin k → ℝ, v ≠ 0 ∧ A.mulVec v = 0 := by
    by_contra hall
    push Not at hall
    apply hA
    intro x y hxy
    have hsub : A.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    by_contra hne_xy
    exact hall (x - y) (sub_ne_zero.mpr hne_xy) hsub
  obtain ⟨v, hv_ne, hv0⟩ := hne
  by_contra hdet
  have hunit : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.mpr hdet
  have hv_zero : v = 0 := by
    calc
      v = ((Aᵀ * A)⁻¹ * (Aᵀ * A)).mulVec v := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (Aᵀ * A)⁻¹.mulVec (Aᵀ.mulVec (A.mulVec v)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact hv_ne hv_zero

lemma subDetSq_nonneg {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin k) ℤ) :
    0 ≤ subDetSq B M := by
  unfold subDetSq
  by_cases h : Function.Injective (B * M.map (Int.cast : ℤ → ℝ)).mulVec
  · exact le_of_lt (gram_det_pos_of_injective h)
  · rw [gram_det_eq_zero_of_not_injective h]

lemma subDetSq_ne_zero_iff_injective {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0)
    (M : Matrix (Fin n) (Fin k) ℤ) :
    subDetSq B M ≠ 0 ↔ Function.Injective (M.map (Int.cast : ℤ → ℝ)).mulVec := by
  have hB_inj : Function.Injective B.mulVec := by
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    intro x y hxy
    calc
      x = (B⁻¹ * B).mulVec x := by rw [Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
      _ = B⁻¹.mulVec (B.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = B⁻¹.mulVec (B.mulVec y) := by rw [hxy]
      _ = (B⁻¹ * B).mulVec y := Matrix.mulVec_mulVec _ _ _
      _ = y := by rw [Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
  have hcomp : Function.Injective (B * M.map (Int.cast : ℤ → ℝ)).mulVec ↔
      Function.Injective (M.map (Int.cast : ℤ → ℝ)).mulVec := by
    have hfun : (B * M.map (Int.cast : ℤ → ℝ)).mulVec =
        B.mulVec ∘ (M.map (Int.cast : ℤ → ℝ)).mulVec := by
      funext x; exact (Matrix.mulVec_mulVec x B _).symm
    rw [hfun]
    exact ⟨Function.Injective.of_comp, fun hM => hB_inj.comp hM⟩
  unfold subDetSq
  constructor
  · intro hne
    rw [← hcomp]
    by_contra hni
    exact hne (gram_det_eq_zero_of_not_injective hni)
  · intro hinj
    exact ne_of_gt (gram_det_pos_of_injective (hcomp.mpr hinj))

lemma isStable_one (n : ℕ) : IsStable n (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨by simp, fun k _ _ M hM => ?_⟩
  have hnn : 0 ≤ subDetSq (1 : Matrix (Fin n) (Fin n) ℝ) M := subDetSq_nonneg 1 M
  have hpos : 0 < subDetSq (1 : Matrix (Fin n) (Fin n) ℝ) M := lt_of_le_of_ne hnn (Ne.symm hM)
  have hcast : subDetSq (1 : Matrix (Fin n) (Fin n) ℝ) M = ((Mᵀ * M).det : ℝ) := by
    unfold subDetSq
    rw [Matrix.one_mul]
    have hmap : (Mᵀ * M).map (Int.cast : ℤ → ℝ) =
        (M.map (Int.cast : ℤ → ℝ))ᵀ * M.map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← hmap]
    exact (RingHom.map_det (Int.castRingHom ℝ) (Mᵀ * M)).symm
  rw [hcast] at hpos ⊢
  have hint_pos : (0 : ℤ) < (Mᵀ * M).det := by exact_mod_cast hpos
  have hint_ge : (1 : ℤ) ≤ (Mᵀ * M).det := by omega
  exact_mod_cast hint_ge

/-! ### Section 1: Shortest Vector Existence -/

/-- Every invertible `n × n` real matrix (`1 ≤ n`) admits a nonzero integer vector `z₀`
minimizing `sqNorm (B *ᵥ z)`. -/
theorem exists_shortest_vector {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) :
    ∃ z₀ : Fin n → ℤ, z₀ ≠ 0 ∧
      ∀ z : Fin n → ℤ, z ≠ 0 →
        sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) ≤ sqNorm (B.mulVec (fun i => (z i : ℝ))) := by
  let e₀ : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, hn⟩
    simp [e₀] at this
  let R : ℝ := sqNorm (B.mulVec (fun i => (e₀ i : ℝ)))
  obtain ⟨c, hc_pos, hc⟩ := exists_sqNorm_le_mul_sqNorm_mulVec hB
  let N : ℤ := ⌈Real.sqrt (R / c)⌉ + 1
  have hN_ge : 1 ≤ N := by
    have : (0 : ℤ) ≤ ⌈Real.sqrt (R / c)⌉ := Int.ceil_nonneg (Real.sqrt_nonneg _)
    omega
  let box : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.Icc (-N) N).filter (· ≠ 0)
  have he₀_mem : e₀ ∈ box := by
    simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, he₀_ne⟩
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp only [e₀, Pi.single_eq_same]; omega
    · simp only [e₀, Pi.single_eq_of_ne hi]; omega
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    Finset.exists_min_image box (fun z => sqNorm (B.mulVec (fun i => (z i : ℝ)))) ⟨e₀, he₀_mem⟩
  have hz₀_ne : z₀ ≠ 0 := (Finset.mem_filter.mp hz₀_mem).2
  refine ⟨z₀, hz₀_ne, fun z hz => ?_⟩
  by_cases hle : sqNorm (B.mulVec (fun i => (z i : ℝ))) ≤ R
  · have hz_mem : z ∈ box := by
      simp only [box, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, hz⟩
      have hsq_z : sqNorm (fun j => (z j : ℝ)) ≤ R / c := by
        rw [le_div_iff₀ hc_pos, mul_comm]
        exact (hc _).trans hle
      have hcoord_sq : ((z i : ℝ)) ^ 2 ≤ R / c := by
        have := Finset.single_le_sum (f := fun j : Fin n => ((z j : ℝ)) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← sqNorm_eq_sum_sq] at this
        exact this.trans hsq_z
      have habs : |(z i : ℝ)| ≤ Real.sqrt (R / c) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hcoord_sq
      have hceil : |(z i : ℝ)| ≤ (⌈Real.sqrt (R / c)⌉ : ℝ) := habs.trans (Int.le_ceil _)
      have hint_abs : |z i| ≤ ⌈Real.sqrt (R / c)⌉ := by exact_mod_cast hceil
      have hbounds := abs_le.mp hint_abs
      omega
    exact hz₀_min z hz_mem
  · push Not at hle
    exact (hz₀_min e₀ he₀_mem).trans (le_of_lt hle)

/-- Corollary packaging the shortest vector length `L = √(sqNorm (B *ᵥ z₀))`. -/
lemma exists_shortest_vector_length {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.det ≠ 0) :
    ∃ (z₀ : Fin n → ℤ) (L : ℝ), z₀ ≠ 0 ∧ 0 < L ∧
      sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) = L ^ 2 ∧
      ∀ z : Fin n → ℤ, z ≠ 0 → L ^ 2 ≤ sqNorm (B.mulVec (fun i => (z i : ℝ))) := by
  obtain ⟨z₀, hz₀_ne, hz₀_min⟩ := exists_shortest_vector hn hB
  let L : ℝ := Real.sqrt (sqNorm (B.mulVec (fun i => (z₀ i : ℝ))))
  have hBz₀_ne : B.mulVec (fun i => (z₀ i : ℝ)) ≠ 0 := by
    intro h0
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    have h1 : (fun i => (z₀ i : ℝ)) = 0 := by
      calc
        (fun i => (z₀ i : ℝ)) = (B⁻¹ * B).mulVec (fun i => (z₀ i : ℝ)) := by
          rw [Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    exact hz₀_ne (funext fun i => Int.cast_eq_zero.mp (congr_fun h1 i))
  have hpos : 0 < sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) := sqNorm_pos_of_ne_zero hBz₀_ne
  refine ⟨z₀, L, hz₀_ne, Real.sqrt_pos.mpr hpos, (Real.sq_sqrt hpos.le).symm, fun z hz => ?_⟩
  rw [Real.sq_sqrt hpos.le]
  exact hz₀_min z hz

/-! ### Householder reflections -/

/-- Householder reflection matrix `I - 2 (u ⊗ u) / ‖u‖²` for `u ≠ 0` (and `I` if `u = 0`). -/
noncomputable def householder {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if sqNorm u = 0 then 1
  else 1 - (2 / sqNorm u) • Matrix.of (fun i j => u i * u j)

lemma householder_transpose {n : ℕ} (u : Fin n → ℝ) :
    (householder u)ᵀ = householder u := by
  unfold householder
  split_ifs
  · exact Matrix.transpose_one
  · ext i j; simp [Matrix.one_apply, eq_comm, mul_comm]

lemma householder_mulVec {n : ℕ} {u : Fin n → ℝ} (hu : u ≠ 0) (x : Fin n → ℝ) :
    (householder u).mulVec x = x - (2 * dot u x / sqNorm u) • u := by
  have hsq : sqNorm u ≠ 0 := mt (sqNorm_eq_zero_iff u).mp hu
  funext i
  simp only [householder, hsq, ↓reduceIte, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hmv : (Matrix.of (fun a b => u a * u b)).mulVec x i = u i * dot u x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hmv]
  ring

lemma householder_transpose_mul_self {n : ℕ} (u : Fin n → ℝ) :
    (householder u)ᵀ * householder u = 1 := by
  rw [householder_transpose]
  by_cases hu : u = 0
  · subst hu; simp [householder, sqNorm, dot]
  · have hsq : sqNorm u ≠ 0 := mt (sqNorm_eq_zero_iff u).mp hu
    ext i j
    have hcol : (householder u * householder u).mulVec (Pi.single j 1) i =
        (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (Pi.single j 1) i := by
      rw [← Matrix.mulVec_mulVec, householder_mulVec hu, householder_mulVec hu]
      have hdot : dot u (Pi.single j (1 : ℝ) - (2 * dot u (Pi.single j 1) / sqNorm u) • u) =
          -dot u (Pi.single j 1) := by
        rw [dot_sub_right, dot_smul_right]
        change dot u (Pi.single j 1) - 2 * dot u (Pi.single j 1) / sqNorm u * sqNorm u = _
        field_simp [hsq]
        ring
      rw [hdot, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol

/-- For any `v : Fin n → ℝ` and index `i₀`, there exists an orthogonal matrix `Q` mapping `v`
to `‖v‖ • e_{i₀}`. -/
lemma exists_orth_mulVec_eq_smul_single {n : ℕ} (i₀ : Fin n) (v : Fin n → ℝ) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Qᵀ * Q = 1 ∧ Q.mulVec v = Real.sqrt (sqNorm v) • Pi.single i₀ (1 : ℝ) := by
  let r : ℝ := Real.sqrt (sqNorm v)
  let w : Fin n → ℝ := r • Pi.single i₀ (1 : ℝ)
  have hw_sq : sqNorm w = sqNorm v := by
    simp only [w, sqNorm, dot_smul_left, dot_smul_right]
    have h1 : dot (Pi.single i₀ (1 : ℝ)) (Pi.single i₀ (1 : ℝ)) = 1 := by
      simp [dot, Pi.single_apply]
    rw [h1, mul_one, ← sq, Real.sq_sqrt (sqNorm_nonneg v)]
    rfl
  by_cases hvw : v = w
  · exact ⟨1, by simp, by rw [Matrix.one_mulVec, hvw, hw_sq]⟩
  · let u : Fin n → ℝ := v - w
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hvw
    have hu_sq : sqNorm u = 2 * dot u v := by
      have h1 : sqNorm u = sqNorm v - 2 * dot v w + sqNorm w := by
        have := sqNorm_add v (-w)
        simp only [sub_eq_add_neg, u, dot_comm v (-w), dot_neg_left, sqNorm_neg] at this ⊢
        rw [dot_comm w v] at this
        linarith
      have h2 : dot u v = sqNorm v - dot w v := by
        simp only [u, sub_eq_add_neg, dot_add_left, dot_neg_left, sqNorm]
      rw [hw_sq] at h1
      rw [dot_comm w v] at h2
      linarith
    refine ⟨householder u, householder_transpose_mul_self u, ?_⟩
    rw [householder_mulVec hu_ne]
    have hsq_ne : sqNorm u ≠ 0 := mt (sqNorm_eq_zero_iff u).mp hu_ne
    have hcoeff : 2 * dot u v / sqNorm u = 1 := by
      rw [← hu_sq, div_self hsq_ne]
    rw [hcoeff, one_smul]
    dsimp only [u, w, r]
    abel

/-! ### Minkowski's convex body theorem for a lattice `B ℤⁿ` -/

/-- Minkowski bound on the shortest nonzero vector of `B ℤⁿ`:
for `1 ≤ n` and `B.det ≠ 0`, there exists `z ≠ 0` with `sqNorm (B *ᵥ z) ≤ 4 * n * |B.det|^(2/n)`. -/
theorem exists_ne_zero_sqNorm_le_minkowski {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧
      sqNorm (B.mulVec (fun i => (z i : ℝ))) ≤ 4 * (n : ℝ) * |B.det| ^ ((2 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hB
  let R : ℝ := 2 * |B.det| ^ ((1 : ℝ) / (n : ℝ))
  have hR_pos : 0 < R := by positivity
  -- Apply Minkowski to the lattice `L = ℤⁿ ⊂ ℝⁿ` and the preimage of `[-R, R]ⁿ` under `B`!
  let L : AddSubgroup (Fin n → ℝ) :=
    { carrier := Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ))
      add_mem' := by
        rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
        exact ⟨z₁ + z₂, by funext i; simp⟩
      zero_mem' := ⟨0, by funext i; simp⟩
      neg_mem' := by
        rintro _ ⟨z, rfl⟩
        exact ⟨-z, by funext i; simp⟩ }
  have hL_count : Countable ↥L := by
    let f : (Fin n → ℤ) → ↥L := fun z => ⟨fun i => (z i : ℝ), ⟨z, rfl⟩⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, z, rfl⟩; exact ⟨z, rfl⟩
    exact hf_surj.countable
  -- Fundamental domain `F = [0, 1)ⁿ` for `L` in `Fin n → ℝ`.
  let F : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1)
  have hF_fund : MeasureTheory.IsAddFundamentalDomain L F volume := by
    refine
      { nullMeasurableSet := (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
        ae_covers := Filter.Eventually.of_forall fun x => ?_
        aedisjoint := ?_ }
    · refine ⟨⟨fun i => ((-⌊x i⌋ : ℤ) : ℝ), ⟨fun i => -⌊x i⌋, rfl⟩⟩, ?_⟩
      intro i _
      change ((-⌊x i⌋ : ℤ) : ℝ) + x i ∈ Set.Ico (0 : ℝ) 1
      simp only [Int.cast_neg, Set.mem_Ico]
      exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩
    · intro g₁ g₂ hne
      apply Disjoint.aedisjoint
      rw [Set.disjoint_left]
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
      apply hne
      apply Subtype.ext
      funext i
      rcases g₁.2 with ⟨z₁, hz₁⟩
      rcases g₂.2 with ⟨z₂, hz₂⟩
      have h1 := hy₁ i (Set.mem_univ i)
      have h2 := hy₂ i (Set.mem_univ i)
      have hxi : (g₁ : Fin n → ℝ) i + y₁ i = (g₂ : Fin n → ℝ) i + y₂ i := by
        exact congr_fun hEq.symm i
      have hz1i : (g₁ : Fin n → ℝ) i = (z₁ i : ℝ) := (congr_fun hz₁ i).symm
      have hz2i : (g₂ : Fin n → ℝ) i = (z₂ i : ℝ) := (congr_fun hz₂ i).symm
      rw [hz1i, hz2i] at hxi ⊢
      have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := by linarith [h1.1, h2.2]
      have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := by linarith [h2.1, h1.2]
      have hi1 : z₁ i < z₂ i + 1 := by exact_mod_cast hlt1
      have hi2 : z₂ i < z₁ i + 1 := by exact_mod_cast hlt2
      have : z₁ i = z₂ i := by omega
      exact_mod_cast this
  -- Convex symmetric body `s = B⁻¹ ([-R, R]ⁿ)`.
  let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (-R) R)
  let s : Set (Fin n → ℝ) := B.mulVecLin ⁻¹' box
  have hs_symm : ∀ x ∈ s, -x ∈ s := by
    intro x hx i _
    have hxi := hx i (Set.mem_univ i)
    have hneg : B.mulVecLin (-x) i = -(B.mulVecLin x i) := by
      rw [map_neg]; rfl
    rw [hneg]
    simp only [Set.mem_Icc] at hxi ⊢
    exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  have hs_conv : Convex ℝ s := by
    have hbox_conv : Convex ℝ box := convex_pi fun _ _ => convex_Icc (-R) R
    exact hbox_conv.linear_preimage B.mulVecLin
  -- Compute volumes of `F` and `s`.
  have hvolF : (volume : Measure (Fin n → ℝ)) F = 1 := by
    change Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) F = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Ico]
  have hvolBox : (volume : Measure (Fin n → ℝ)) box = ENNReal.ofReal ((2 * R) ^ n) := by
    change Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) box = _
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]
  have hvolS : (volume : Measure (Fin n → ℝ)) s = ENNReal.ofReal (4 ^ n) := by
    have hdet_eq : LinearMap.det B.mulVecLin = B.det := by
      change LinearMap.det (Matrix.toLin' B) = B.det
      exact LinearMap.det_toLin' B
    have hdet_lin : LinearMap.det B.mulVecLin ≠ 0 := by rwa [hdet_eq]
    have hmap : Measure.map B.mulVecLin (volume : Measure (Fin n → ℝ)) =
        ENNReal.ofReal |B.det⁻¹| • (volume : Measure (Fin n → ℝ)) := by
      have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℝ)) hdet_lin
      rwa [hdet_eq] at h1
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hmeasB : Measurable (B.mulVecLin : (Fin n → ℝ) → (Fin n → ℝ)) :=
      B.mulVecLin.continuous_of_finiteDimensional.measurable
    have h1 : (volume : Measure (Fin n → ℝ)) s =
        Measure.map B.mulVecLin (volume : Measure (Fin n → ℝ)) box :=
      (Measure.map_apply hmeasB hbox_meas).symm
    rw [h1, hmap, smul_apply, smul_eq_mul, hvolBox, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [abs_inv]
    have hpow : (2 * R) ^ n = 4 ^ n * |B.det| := by
      dsimp only [R]
      rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      rw [one_div_mul_cancel hn_ne, Real.rpow_one]
    rw [hpow, ← mul_assoc, mul_comm |B.det|⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hdet_pos),
      mul_one]
  have hlt : (volume : Measure (Fin n → ℝ)) F * 2 ^ Module.finrank ℝ (Fin n → ℝ) <
      (volume : Measure (Fin n → ℝ)) s := by
    rw [hvolF, one_mul, Module.finrank_pi, Fintype.card_fin, hvolS]
    have h2 : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 4 ^ n) |>.mpr
    exact pow_lt_pow_left₀ (by norm_num : (2 : ℝ) < 4) (by norm_num) (by omega)
  obtain ⟨⟨x, hxL⟩, hx_ne, hx_mem⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hF_fund hs_symm hs_conv hlt
  obtain ⟨z, hz_eq⟩ := hxL
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hx_ne
    apply Subtype.ext
    change x = 0
    rw [← hz_eq, h0]
    funext i; simp
  refine ⟨z, hz_ne, ?_⟩
  rw [sqNorm_eq_sum_sq]
  have hcoord : ∀ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2 ≤ R ^ 2 := by
    intro i
    have hi : B.mulVecLin x i ∈ Set.Icc (-R) R := hx_mem i (Set.mem_univ i)
    rw [← hz_eq] at hi
    have habs : |B.mulVec (fun j => (z j : ℝ)) i| ≤ R := abs_le.mpr hi
    have hsq : |B.mulVec (fun j => (z j : ℝ)) i| ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs] using hsq
  calc
    ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2
        ≤ ∑ _i : Fin n, R ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = (n : ℝ) * R ^ 2 := by simp
    _ = 4 * (n : ℝ) * |B.det| ^ ((2 : ℝ) / (n : ℝ)) := by
        dsimp only [R]
        rw [mul_pow, ← Real.rpow_natCast (|B.det| ^ ((1 : ℝ) / (n : ℝ))),
          ← Real.rpow_mul hdet_pos.le]
        have h1 : (1 : ℝ) / (n : ℝ) * (2 : ℕ) = (2 : ℝ) / (n : ℝ) := by push_cast; ring
        rw [h1]
        ring

/-! ### Section 2: Reduction, Compactness, and Existence of a Global Maximizer -/

/-- A primitive integer vector `z₀ : Fin (m + 1) → ℤ` extends to a unimodular integer matrix
`U ∈ GL_{m+1}(ℤ)` whose 0-th column is `z₀`. -/
lemma exists_unimodular_first_col {m : ℕ} {z₀ : Fin (m + 1) → ℤ} (hz₀ : z₀ ≠ 0)
    (hprim : ∀ d : ℤ, (∀ i, d ∣ z₀ i) → IsUnit d) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsUnit U.det ∧ ∀ i, U i 0 = z₀ i := by
  -- The ideal generated by the coordinates of z₀ is ⊤, so ∃ w, ∑ i, w i * z₀ i = 1.
  let I : Ideal ℤ := Ideal.span (Set.range z₀)
  have hI_top : I = ⊤ := by
    let g : ℤ := Submodule.IsPrincipal.generator I
    have hg_span : I = Ideal.span ({g} : Set ℤ) :=
      (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hg_dvd : ∀ i, g ∣ z₀ i := by
      intro i
      have hmem : z₀ i ∈ Ideal.span ({g} : Set ℤ) := by
        rw [← hg_span]
        exact Ideal.subset_span ⟨i, rfl⟩
      exact Ideal.mem_span_singleton.mp hmem
    have hg_unit : IsUnit g := hprim g hg_dvd
    rw [hg_span, Ideal.span_singleton_eq_top]
    exact hg_unit
  have h1_mem : (1 : ℤ) ∈ Ideal.span (Set.range z₀) := by
    rw [show Ideal.span (Set.range z₀) = I from rfl, hI_top]; trivial
  obtain ⟨w, hw⟩ : ∃ w : Fin (m + 1) → ℤ, ∑ i : Fin (m + 1), w i * z₀ i = 1 := by
    rw [Ideal.mem_span_range_iff_exists_fun] at h1_mem
    obtain ⟨w, hw⟩ := h1_mem
    exact ⟨w, by simpa [smul_eq_mul] using hw⟩
  -- Define f : ℤ^(m+1) → ℤ by f v = ∑ i, w i * v i, with f z₀ = 1.
  let f : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun v => ∑ i : Fin (m + 1), w i * v i
      map_add' := fun u v => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; ring }
  have hfz₀ : f z₀ = 1 := hw
  let K : Submodule ℤ (Fin (m + 1) → ℤ) := LinearMap.ker f
  obtain ⟨r, bK⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (m + 1))) K
  let toFun : (ℤ × (Fin r → ℤ)) →ₗ[ℤ] (Fin (m + 1) → ℤ) :=
    { toFun := fun p => p.1 • z₀ + ∑ j : Fin r, p.2 j • (bK j : Fin (m + 1) → ℤ)
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply, smul_add] }
  let invFun : (Fin (m + 1) → ℤ) → (ℤ × (Fin r → ℤ)) := fun v =>
    (f v, bK.repr ⟨v - f v • z₀, by
      change f (v - f v • z₀) = 0
      rw [map_sub, map_smul, hfz₀, smul_eq_mul, mul_one, sub_self]⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    intro p
    have hfp : f (toFun p) = p.1 := by
      simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, map_sum, hfz₀,
        smul_eq_mul, mul_one]
      have hK0 : ∀ j : Fin r, f (bK j : Fin (m + 1) → ℤ) = 0 := fun j => (bK j).2
      simp [hK0]
    have hsub : (⟨toFun p - f (toFun p) • z₀, by
        change f (toFun p - f (toFun p) • z₀) = 0
        rw [map_sub, map_smul, hfz₀, smul_eq_mul, mul_one, sub_self]⟩ : K) =
        ∑ j : Fin r, p.2 j • bK j := by
      apply Subtype.ext
      change toFun p - f (toFun p) • z₀ = ((∑ j : Fin r, p.2 j • bK j : K) : Fin (m + 1) → ℤ)
      rw [hfp]
      simp [toFun]
    ext
    · exact hfp
    · change bK.repr ⟨toFun p - f (toFun p) • z₀, _⟩ _ = p.2 _
      rw [hsub, map_sum]
      simp [Finsupp.single_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro v
    let wK : K := ⟨v - f v • z₀, by
      change f (v - f v • z₀) = 0
      rw [map_sub, map_smul, hfz₀, smul_eq_mul, mul_one, sub_self]⟩
    have h1 : (∑ j : Fin r, (bK.repr wK j) • (bK j : Fin (m + 1) → ℤ)) = (wK : Fin (m + 1) → ℤ) := by
      have := congrArg Subtype.val (bK.sum_repr wK)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
    change f v • z₀ + ∑ j : Fin r, (bK.repr wK j) • (bK j : Fin (m + 1) → ℤ) = v
    rw [h1]
    simp [wK]
  let eLin : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (m + 1) → ℤ) :=
    LinearEquiv.ofLinearMap toFun
      { toFun := invFun
        map_add' := fun x y => by
          apply hleft.injective
          rw [hright, map_add, hright, hright]
        map_smul' := fun c x => by
          apply hleft.injective
          rw [hright, map_smul, RingHom.id_apply, hright] }
      (LinearMap.ext fun x => hright x)
      (LinearMap.ext fun p => hleft p)
  have hr : r = m := by
    have hfr := eLin.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at hfr
    omega
  subst r
  -- Build U with column 0 = z₀ and column j.succ = bK j.
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => Fin.cases (z₀ i) (fun k => (bK k : Fin (m + 1) → ℤ) i) j
  let eCons : (Fin (m + 1) → ℤ) ≃ₗ[ℤ] (ℤ × (Fin m → ℤ)) :=
    { toFun := fun v => (v 0, fun j => v j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by funext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun p => by ext <;> simp }
  let eTotal : (Fin (m + 1) → ℤ) ≃ₗ[ℤ] (Fin (m + 1) → ℤ) := eCons.trans eLin
  have hU_mulVec : ∀ v, U.mulVec v = eTotal v := by
    intro v
    funext i
    have h1 : eTotal v i = (toFun (eCons v)) i := rfl
    rw [h1]
    simp only [U, eCons, toFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (z₀ i)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => eTotal.symm (Pi.single j 1) i
  have hUV : U * V = 1 := by
    ext i j
    have hcol : (U * V).mulVec (Pi.single j 1) i =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).mulVec (Pi.single j 1) i := by
      rw [← Matrix.mulVec_mulVec, show V.mulVec (Pi.single j 1) = eTotal.symm (Pi.single j 1) by
        funext a; simp [V, Matrix.mulVec, dotProduct, Pi.single_apply],
        hU_mulVec, eTotal.apply_symm_apply, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
  have hdet_mul : U.det * V.det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  exact ⟨U, isUnit_iff_exists_inv.mpr ⟨V.det, hdet_mul⟩, fun i => by simp [U]⟩

/-- Block upper-triangular Gram determinant identity:
for `B_blk = [r, aᵀ; 0, B']` and `M_blk = [1, 0; 0, M']`, `subDetSq B_blk M_blk = r² * subDetSq B' M'`. -/
private lemma subDetSq_block_upper {m k : ℕ} (r : ℝ) (hr : r ≠ 0) (a : Fin m → ℝ)
    (B' : Matrix (Fin m) (Fin m) ℝ) (M' : Matrix (Fin m) (Fin k) ℤ) :
    let B_blk : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases r a j) (fun i' => Fin.cases 0 (fun j' => B' i' j') j) i
    let M_blk : Matrix (Fin (m + 1)) (Fin (k + 1)) ℤ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M' i' j') j) i
    subDetSq B_blk M_blk = r ^ 2 * subDetSq B' M' := by
  intro B_blk M_blk
  let e_m : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x => by cases x with | inl a => fin_cases a; simp | inr b => simp
      right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
  let e_k : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x => by cases x with | inl a => fin_cases a; simp | inr b => simp
      right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
  have he_m_inl : e_m (Sum.inl 0) = 0 := rfl
  have he_m_inr : ∀ i : Fin m, e_m (Sum.inr i) = i.succ := fun _ => rfl
  have he_k_inl : e_k (Sum.inl 0) = 0 := rfl
  have he_k_inr : ∀ j : Fin k, e_k (Sum.inr j) = j.succ := fun _ => rfl
  let X : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ := B_blk * M_blk.map (Int.cast : ℤ → ℝ)
  let Y : Matrix (Fin m) (Fin k) ℝ := B' * M'.map (Int.cast : ℤ → ℝ)
  let v : Fin k → ℝ := fun j => ∑ l : Fin m, a l * (M' l j : ℝ)
  have hX_sub : X.submatrix e_m e_k =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => r) (Matrix.of fun (_ : Fin 1) j => v j)
        0 Y := by
    ext i j
    cases i with
    | inl i0 =>
      fin_cases i0
      cases j with
      | inl j0 =>
        fin_cases j0
        simp [X, B_blk, M_blk, he_m_inl, he_k_inl, Matrix.mul_apply, Fin.sum_univ_succ]
      | inr j' =>
        simp [X, B_blk, M_blk, v, he_m_inl, he_k_inr, Matrix.mul_apply, Fin.sum_univ_succ]
    | inr i' =>
      cases j with
      | inl j0 =>
        fin_cases j0
        simp [X, B_blk, M_blk, he_m_inr, he_k_inl, Matrix.mul_apply, Fin.sum_univ_succ]
      | inr j' =>
        simp [X, Y, B_blk, M_blk, he_m_inr, he_k_inr, Matrix.mul_apply, Fin.sum_univ_succ]
  -- Factor X.submatrix e_m e_k = D * E where D = diag(r, Y) and E = [1, r⁻¹ vᵀ; 0, 1].
  let D : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin k) ℝ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => r) 0 0 Y
  let E : Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun (_ : Fin 1) j => r⁻¹ * v j) 0 1
  have hDE : D * E = X.submatrix e_m e_k := by
    rw [hX_sub]
    simp only [D, E, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    congr 1
    ext i j
    fin_cases i
    simp [Matrix.mul_apply, mul_inv_cancel_left₀ hr]
  have hE_det : E.det = 1 := by
    simp [E, Matrix.det_fromBlocks_zero₂₁]
  have hGram_sub : (Xᵀ * X).submatrix e_k e_k = (X.submatrix e_m e_k)ᵀ * (X.submatrix e_m e_k) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact (e_m.sum_comp (fun l => X l (e_k i) * X l (e_k j))).symm
  unfold subDetSq
  change (Xᵀ * X).det = r ^ 2 * (Yᵀ * Y).det
  rw [← Matrix.det_submatrix_equiv_self e_k (Xᵀ * X), hGram_sub, ← hDE,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one]
  have hDtD : Dᵀ * D = Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => r ^ 2) 0 0 (Yᵀ * Y) := by
    simp only [D, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, sq]
  rw [hDtD, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]
  simp

/-- HKZ-style bounded-basis reduction: for any `n ≥ 1`, `c > 0`, `D > 0`, there is a uniform
bound `R > 0` such that every invertible `B : Matrix (Fin n) (Fin n) ℝ` with `|B.det| ≤ D` and
every full-rank sublattice covolume squared `≥ c` is `GL_n(ℤ)`-equivalent to a matrix whose columns
all have squared norm `≤ R`. -/
lemma exists_reduced_basis_of_lower_bound :
    ∀ (n : ℕ), 1 ≤ n → ∀ (c D : ℝ), 0 < c → 0 < D →
      ∃ R : ℝ, 0 < R ∧
        ∀ B : Matrix (Fin n) (Fin n) ℝ,
          B.det ≠ 0 → |B.det| ≤ D →
          (∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ (M : Matrix (Fin n) (Fin k) ℤ),
            subDetSq B M ≠ 0 → c ≤ subDetSq B M) →
          ∃ U : Matrix (Fin n) (Fin n) ℤ,
            IsUnit U.det ∧ ∀ j : Fin n, sqNorm ((B * U.map (Int.cast : ℤ → ℝ))ᵀ j) ≤ R := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ c D hc hD
    rcases m with _ | m'
    · -- Base case n = 1
      refine ⟨D ^ 2, sq_pos_of_pos hD, fun B _ hBdet _ => ⟨1, by simp, fun j => ?_⟩⟩
      fin_cases j
      have hdet : |B 0 0| ≤ D := by simpa [Matrix.det_fin_one] using hBdet
      have hcol : sqNorm ((B * (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ))ᵀ 0) =
          (B 0 0) ^ 2 := by
        simp [sqNorm_eq_sum_sq]
      change sqNorm ((B * (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ))ᵀ 0) ≤ D ^ 2
      rw [hcol, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdet 2
    · -- Inductive step: n = m' + 2, subproblem dimension is m' + 1 ≥ 1
      let M_bound : ℝ := 4 * ((m' + 2 : ℕ) : ℝ) * D ^ ((2 : ℝ) / ((m' + 2 : ℕ) : ℝ))
      have hM_pos : 0 < M_bound := by
        dsimp only [M_bound]
        have hn_pos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
        exact mul_pos (mul_pos (by norm_num) hn_pos) (Real.rpow_pos_of_pos hD _)
      let c' : ℝ := c / M_bound
      let D' : ℝ := D / Real.sqrt c
      have hc' : 0 < c' := div_pos hc hM_pos
      have hD' : 0 < D' := div_pos hD (Real.sqrt_pos.mpr hc)
      obtain ⟨R', hR'_pos, hIH⟩ := ih (by omega) c' D' hc' hD'
      let R : ℝ := max M_bound (M_bound / 4 + R')
      have hR_pos : 0 < R := lt_of_lt_of_le hM_pos (le_max_left _ _)
      refine ⟨R, hR_pos, fun B hBne hBdet hBsub => ?_⟩
      -- 1. Shortest vector z₀ of B, with c ≤ ‖B z₀‖² ≤ M_bound, and z₀ primitive.
      obtain ⟨z₀, hz₀_ne, hz₀_min⟩ := exists_shortest_vector (by omega : 1 ≤ m' + 2) hBne
      obtain ⟨zM, hzM_ne, hzM_le⟩ := exists_ne_zero_sqNorm_le_minkowski (by omega : 1 ≤ m' + 2) hBne
      have hr_sq_le : sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) ≤ M_bound := by
        have h1 : sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) ≤
            4 * ((m' + 2 : ℕ) : ℝ) * |B.det| ^ ((2 : ℝ) / ((m' + 2 : ℕ) : ℝ)) :=
          (hz₀_min zM hzM_ne).trans hzM_le
        have h2 : |B.det| ^ ((2 : ℝ) / ((m' + 2 : ℕ) : ℝ)) ≤
            D ^ ((2 : ℝ) / ((m' + 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (abs_nonneg _) hBdet (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hr_sq_ge : c ≤ sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) := by
        let M1 : Matrix (Fin (m' + 2)) (Fin 1) ℤ := Matrix.of fun i _ => z₀ i
        have hM1 : subDetSq B M1 = sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) := by
          unfold subDetSq
          rw [Matrix.det_fin_one]
          simp [M1, sqNorm, dot, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
        have hBz₀_ne : B.mulVec (fun i => (z₀ i : ℝ)) ≠ 0 := by
          intro h0
          have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
          have h1 : (fun i => (z₀ i : ℝ)) = 0 := by
            calc
              (fun i => (z₀ i : ℝ)) = (B⁻¹ * B).mulVec (fun i => (z₀ i : ℝ)) := by
                rw [Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
              _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
          exact hz₀_ne (funext fun i => Int.cast_eq_zero.mp (congr_fun h1 i))
        rw [← hM1]
        exact hBsub 1 le_rfl (by omega) M1 (by rw [hM1]; exact ne_of_gt (sqNorm_pos_of_ne_zero hBz₀_ne))
      have hz₀_prim : ∀ d : ℤ, (∀ i, d ∣ z₀ i) → IsUnit d := by
        intro d hd
        choose w hw using hd
        have hw_ne : w ≠ 0 := by
          intro h0; apply hz₀_ne; funext i; rw [hw i, h0]; simp
        have hscale : B.mulVec (fun i => (z₀ i : ℝ)) =
            (d : ℝ) • B.mulVec (fun i => (w i : ℝ)) := by
          have : (fun i => (z₀ i : ℝ)) = (d : ℝ) • (fun i => (w i : ℝ)) := by
            funext i; simp [hw i]
          rw [this, Matrix.mulVec_smul]
        have hsq_eq : sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) =
            (d : ℝ) ^ 2 * sqNorm (B.mulVec (fun i => (w i : ℝ))) := by
          rw [hscale, sqNorm, dot_smul_left, dot_smul_right]
          change (d : ℝ) * ((d : ℝ) * sqNorm (B.mulVec (fun i => (w i : ℝ)))) = _
          ring
        have hmin_w := hz₀_min w hw_ne
        have hd_sq_le : (d : ℝ) ^ 2 ≤ 1 := by
          nlinarith [hr_sq_ge, hc, hsq_eq, hmin_w]
        have hd_int : d ^ 2 ≤ 1 := by exact_mod_cast hd_sq_le
        have hd_ne0 : d ≠ 0 := by
          intro h0; apply hz₀_ne; funext i; simp [hw i, h0]
        have hd_le1 : d ≤ 1 := by nlinarith
        have hd_ge1 : -1 ≤ d := by nlinarith
        have : d = 1 ∨ d = -1 := by omega
        rcases this with rfl | rfl <;> simp
      -- 2. Extend z₀ to U₁ ∈ GL_n(ℤ), rotate B * U₁ via Householder Q so column 0 is r • e₀.
      obtain ⟨U₁, hU₁_unit, hU₁_col0⟩ := exists_unimodular_first_col hz₀_ne hz₀_prim
      let r : ℝ := Real.sqrt (sqNorm (B.mulVec (fun i => (z₀ i : ℝ))))
      have hr_sq : r ^ 2 = sqNorm (B.mulVec (fun i => (z₀ i : ℝ))) :=
        Real.sq_sqrt (sqNorm_nonneg _)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_lt_of_le hc hr_sq_ge)
      have hr_ge : Real.sqrt c ≤ r := Real.sqrt_le_sqrt hr_sq_ge
      obtain ⟨Q, hQ_orth, hQ_v⟩ := exists_orth_mulVec_eq_smul_single (0 : Fin (m' + 2))
        (B.mulVec (fun i => (z₀ i : ℝ)))
      let B₁ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ := Q * B * U₁.map (Int.cast : ℤ → ℝ)
      have hB₁_col0 : ∀ i : Fin (m' + 2), B₁ i 0 = if i = 0 then r else 0 := by
        intro i
        have h1 : B₁ i 0 = (Q.mulVec (B.mulVec (fun j => (z₀ j : ℝ)))) i := by
          simp only [B₁, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct,
            Matrix.map_apply, hU₁_col0]
        rw [h1, hQ_v]
        by_cases hi : i = 0
        · subst hi; simp [r]
        · simp [hi]
      let a : Fin (m' + 1) → ℝ := fun j => B₁ 0 j.succ
      let B' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ := Matrix.of fun i j => B₁ i.succ j.succ
      have hB₁_eq_blk : B₁ = Matrix.of fun i j =>
          Fin.cases (Fin.cases r a j) (fun i' => Fin.cases 0 (fun j' => B' i' j') j) i := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simpa using hB₁_col0 0
          · rfl
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simpa using hB₁_col0 i'.succ
          · rfl
      -- 3. Relate det B₁ = r * det B' via block determinant.
      let e_m : Fin 1 ⊕ Fin (m' + 1) ≃ Fin (m' + 2) :=
        { toFun := Sum.elim (fun _ => 0) Fin.succ
          invFun := Fin.cases (Sum.inl 0) Sum.inr
          left_inv := fun x => by cases x with | inl a => fin_cases a; simp | inr b => simp
          right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }
      have he_m_inl : e_m (Sum.inl 0) = 0 := rfl
      have he_m_inr : ∀ i : Fin (m' + 1), e_m (Sum.inr i) = i.succ := fun _ => rfl
      have hB₁_det : B₁.det = r * B'.det := by
        have hsub : B₁.submatrix e_m e_m =
            Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => r)
              (Matrix.of fun (_ : Fin 1) j => a j) 0 B' := by
          ext i j
          cases i with
          | inl i0 =>
            fin_cases i0
            cases j with
            | inl j0 => fin_cases j0; simp [he_m_inl, hB₁_col0]
            | inr j' => simp [he_m_inl, he_m_inr, a]
          | inr i' =>
            cases j with
            | inl j0 => fin_cases j0; simp [he_m_inr, he_m_inl, hB₁_col0]
            | inr j' => simp [he_m_inr, B']
        rw [← Matrix.det_submatrix_equiv_self e_m B₁, hsub, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_fin_one]
        simp
      have hB₁_abs_det : |B₁.det| = |B.det| := by
        simp only [B₁, Matrix.det_mul, abs_mul, orth_abs_det hQ_orth,
          int_unit_det_abs hU₁_unit, one_mul, mul_one]
      have hB'_ne : B'.det ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hB₁_det
        have : |B.det| = 0 := by rw [← hB₁_abs_det, hB₁_det, abs_zero]
        exact hBne (abs_eq_zero.mp this)
      have hB'_det : |B'.det| ≤ D' := by
        have h1 : r * |B'.det| = |B.det| := by
          rw [← hB₁_abs_det, hB₁_det, abs_mul, abs_of_pos hr_pos]
        dsimp only [D']
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hc)]
        have h2 : Real.sqrt c * |B'.det| ≤ r * |B'.det| :=
          mul_le_mul_of_nonneg_right hr_ge (abs_nonneg _)
        linarith
      have hB'_sub : ∀ (k : ℕ), 1 ≤ k → k ≤ m' + 1 → ∀ (M' : Matrix (Fin (m' + 1)) (Fin k) ℤ),
          subDetSq B' M' ≠ 0 → c' ≤ subDetSq B' M' := by
        intro k hk1 hkm M' hM'
        let M_blk : Matrix (Fin (m' + 2)) (Fin (k + 1)) ℤ :=
          Matrix.of fun i j =>
            Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M' i' j') j) i
        have hsub_eq : subDetSq B₁ M_blk = r ^ 2 * subDetSq B' M' := by
          rw [hB₁_eq_blk]
          exact subDetSq_block_upper r (ne_of_gt hr_pos) a B' M'
        have hsub_B : subDetSq B₁ M_blk = subDetSq B (U₁ * M_blk) := by
          dsimp only [B₁]
          rw [Matrix.mul_assoc, subDetSq_orth_mul hQ_orth, subDetSq_mul_int]
        have hne_blk : subDetSq B (U₁ * M_blk) ≠ 0 := by
          rw [← hsub_B, hsub_eq]
          exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hr_pos)) hM'
        have hge_c : c ≤ r ^ 2 * subDetSq B' M' := by
          rw [← hsub_eq, hsub_B]
          exact hBsub (k + 1) (by omega) (by omega) (U₁ * M_blk) hne_blk
        have hnn_M' : 0 ≤ subDetSq B' M' := subDetSq_nonneg B' M'
        dsimp only [c']
        rw [div_le_iff₀ hM_pos]
        have h1 : r ^ 2 * subDetSq B' M' ≤ M_bound * subDetSq B' M' := by
          rw [hr_sq]
          exact mul_le_mul_of_nonneg_right hr_sq_le hnn_M'
        linarith
      -- 4. Apply induction hypothesis to B' to obtain U' ∈ GL_{m'+1}(ℤ).
      obtain ⟨U', hU'_unit, hU'_cols⟩ := hIH B' hB'_ne hB'_det hB'_sub
      let U_ext : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℤ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
      have hU_ext_unit : IsUnit U_ext.det := by
        have hsub : U_ext.submatrix e_m e_m = Matrix.fromBlocks 1 0 0 U' := by
          ext i j
          cases i with
          | inl i0 =>
            fin_cases i0
            cases j with
            | inl j0 => fin_cases j0; simp [U_ext, he_m_inl]
            | inr j' => simp [U_ext, he_m_inl, he_m_inr]
          | inr i' =>
            cases j with
            | inl j0 => fin_cases j0; simp [U_ext, he_m_inr, he_m_inl]
            | inr j' => simp [U_ext, he_m_inr]
        rw [← Matrix.det_submatrix_equiv_self e_m U_ext, hsub, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, one_mul]
        exact hU'_unit
      -- 5. Size-reduce the top row of B₂ := B₁ * U_ext_ℝ.
      let B₂ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ := B₁ * U_ext.map (Int.cast : ℤ → ℝ)
      let q : Fin (m' + 1) → ℤ := fun j => round (B₂ 0 j.succ / r)
      let U₂ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℤ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun j' => -q j') j)
            (fun i' => Fin.cases 0 (fun j' => if i' = j' then 1 else 0) j) i
      have hU₂_unit : IsUnit U₂.det := by
        have hsub : U₂.submatrix e_m e_m =
            Matrix.fromBlocks 1 (Matrix.of fun (_ : Fin 1) j => -q j) 0 1 := by
          ext i j
          cases i with
          | inl i0 =>
            fin_cases i0
            cases j with
            | inl j0 => fin_cases j0; simp [U₂, he_m_inl]
            | inr j' => simp [U₂, he_m_inl, he_m_inr]
          | inr i' =>
            cases j with
            | inl j0 => fin_cases j0; simp [U₂, he_m_inr, he_m_inl]
            | inr j' => simp [U₂, he_m_inr, Matrix.one_apply]
        rw [← Matrix.det_submatrix_equiv_self e_m U₂, hsub, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, Matrix.det_one, mul_one]
        exact isUnit_one
      -- Combine U = U₁ * U_ext * U₂.
      let U : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℤ := U₁ * U_ext * U₂
      have hU_unit : IsUnit U.det := by
        simp only [U, Matrix.det_mul]
        exact (hU₁_unit.mul hU_ext_unit).mul hU₂_unit
      refine ⟨U, hU_unit, fun j => ?_⟩
      -- Column j of B * U_ℝ has the same sqNorm as column j of Q * B * U_ℝ = B₂ * U₂_ℝ.
      have hcol_orth : sqNorm ((B * U.map (Int.cast : ℤ → ℝ))ᵀ j) =
          sqNorm ((B₂ * U₂.map (Int.cast : ℤ → ℝ))ᵀ j) := by
        have hmap_U : U.map (Int.cast : ℤ → ℝ) =
            U₁.map (Int.cast : ℤ → ℝ) * U_ext.map (Int.cast : ℤ → ℝ) * U₂.map (Int.cast : ℤ → ℝ) := by
          ext a b; simp [U, Matrix.mul_apply, Finset.sum_mul]
        have hprod : Q * (B * U.map (Int.cast : ℤ → ℝ)) = B₂ * U₂.map (Int.cast : ℤ → ℝ) := by
          rw [hmap_U]
          simp only [B₂, B₁, Matrix.mul_assoc]
        have hcol_vec : (B₂ * U₂.map (Int.cast : ℤ → ℝ))ᵀ j =
            Q.mulVec ((B * U.map (Int.cast : ℤ → ℝ))ᵀ j) := by
          funext i
          rw [← hprod]
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hcol_vec, orth_sqNorm_mulVec hQ_orth]
      rw [hcol_orth]
      -- Compute entries of B₂ and B₂ * U₂_ℝ explicitly.
      have hB₂_col0 : ∀ i : Fin (m' + 2), B₂ i 0 = if i = 0 then r else 0 := by
        intro i
        simp only [B₂, Matrix.mul_apply, Matrix.map_apply, U_ext, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Int.cast_one, Int.cast_zero,
          mul_one, mul_zero, Finset.sum_const_zero, add_zero]
        exact hB₁_col0 i
      have hB₂_tail : ∀ i j : Fin (m' + 1),
          B₂ i.succ j.succ = (B' * U'.map (Int.cast : ℤ → ℝ)) i j := by
        intro i j
        simp only [B₂, B', Matrix.mul_apply, Matrix.map_apply, U_ext, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Int.cast_zero, mul_zero, zero_add]
      refine Fin.cases ?_ (fun j' => ?_) j
      · -- Column 0: sqNorm = r² ≤ M_bound ≤ R
        have hcol0 : ∀ i : Fin (m' + 2), (B₂ * U₂.map (Int.cast : ℤ → ℝ)) i 0 = if i = 0 then r else 0 := by
          intro i
          simp only [Matrix.mul_apply, Matrix.map_apply, U₂, Matrix.of_apply, Fin.sum_univ_succ,
            Fin.cases_zero, Fin.cases_succ, Int.cast_one, Int.cast_zero, mul_one, mul_zero,
            Finset.sum_const_zero, add_zero]
          exact hB₂_col0 i
        rw [sqNorm_eq_sum_sq, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, hcol0, ↓reduceIte, Fin.succ_ne_zero, zero_pow two_ne_zero,
          Finset.sum_const_zero, add_zero, hr_sq]
        exact hr_sq_le.trans (le_max_left _ _)
      · -- Column j'.succ: entry 0 has |·| ≤ r/2, tail is column j' of B' * U'_ℝ
        have hent0 : (B₂ * U₂.map (Int.cast : ℤ → ℝ)) 0 j'.succ = B₂ 0 j'.succ - r * (q j' : ℝ) := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [Matrix.map_apply, U₂, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            Int.cast_neg, hB₂_col0 0, ↓reduceIte]
          rw [Finset.sum_eq_single j']
          · simp; ring
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hent_succ : ∀ i' : Fin (m' + 1),
            (B₂ * U₂.map (Int.cast : ℤ → ℝ)) i'.succ j'.succ =
              (B' * U'.map (Int.cast : ℤ → ℝ)) i' j' := by
          intro i'
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [Matrix.map_apply, U₂, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
            hB₂_col0 i'.succ, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add]
          rw [Finset.sum_eq_single j']
          · simp [hB₂_tail]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have htop_sq : ((B₂ * U₂.map (Int.cast : ℤ → ℝ)) 0 j'.succ) ^ 2 ≤ M_bound / 4 := by
          rw [hent0]
          have hround : |B₂ 0 j'.succ / r - (q j' : ℝ)| ≤ 1 / 2 := abs_sub_round (B₂ 0 j'.succ / r)
          have hmul : |B₂ 0 j'.succ - r * (q j' : ℝ)| ≤ r / 2 := by
            have h1 : B₂ 0 j'.succ - r * (q j' : ℝ) = r * (B₂ 0 j'.succ / r - (q j' : ℝ)) := by
              field_simp [ne_of_gt hr_pos]
            rw [h1, abs_mul, abs_of_pos hr_pos]
            nlinarith
          have hsq : (B₂ 0 j'.succ - r * (q j' : ℝ)) ^ 2 ≤ (r / 2) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hmul 2
          have hrb : (r / 2) ^ 2 ≤ M_bound / 4 := by
            rw [div_pow, hr_sq]
            norm_num
            linarith
          exact hsq.trans hrb
        rw [sqNorm_eq_sum_sq, Fin.sum_univ_succ]
        simp only [Matrix.transpose_apply, hent_succ]
        have htail : (∑ i' : Fin (m' + 1), ((B' * U'.map (Int.cast : ℤ → ℝ)) i' j') ^ 2) ≤ R' := by
          have := hU'_cols j'
          simpa only [sqNorm_eq_sum_sq, Matrix.transpose_apply] using this
        have hsum_le : ((B₂ * U₂.map (Int.cast : ℤ → ℝ)) 0 j'.succ) ^ 2 +
            ∑ i' : Fin (m' + 1), ((B' * U'.map (Int.cast : ℤ → ℝ)) i' j') ^ 2 ≤ M_bound / 4 + R' :=
          add_le_add htop_sq htail
        exact hsum_le.trans (le_max_right _ _)

/-- The set of stable `n × n` matrices is closed in `Matrix (Fin n) (Fin n) ℝ`. -/
lemma isClosed_isStable (n : ℕ) : IsClosed {B : Matrix (Fin n) (Fin n) ℝ | IsStable n B} := by
  have hchar : {B : Matrix (Fin n) (Fin n) ℝ | IsStable n B} =
      {B | |B.det| = 1} ∩
        ⋂ (k : ℕ) (_ : 1 ≤ k) (_ : k < n) (M : Matrix (Fin n) (Fin k) ℤ)
          (_ : Function.Injective (M.map (Int.cast : ℤ → ℝ)).mulVec),
          {B | 1 ≤ subDetSq B M} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, IsStable]
    constructor
    · rintro ⟨hdet, hsub⟩
      have hBne : B.det ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet; exact zero_ne_one hdet
      refine ⟨hdet, fun k hk1 hkn M hMinj => ?_⟩
      exact hsub k hk1 hkn M ((subDetSq_ne_zero_iff_injective hBne M).mpr hMinj)
    · rintro ⟨hdet, hsub⟩
      have hBne : B.det ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet; exact zero_ne_one hdet
      refine ⟨hdet, fun k hk1 hkn M hMne => ?_⟩
      exact hsub k hk1 hkn M ((subDetSq_ne_zero_iff_injective hBne M).mp hMne)
  rw [hchar]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_eq (continuous_abs.comp continuous_id.matrix_det) continuous_const
  · refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun M => isClosed_iInter fun _ => ?_
    have hcont : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ => subDetSq B M) := by
      unfold subDetSq
      have h1 : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ =>
          B * M.map (Int.cast : ℤ → ℝ)) := continuous_id.matrix_mul continuous_const
      exact (h1.matrix_transpose.matrix_mul h1).matrix_det
    exact isClosed_le continuous_const hcont

/-- Uniform coercivity on any compact set `K` of unimodular matrices. -/
lemma exists_uniform_coercivity_on_compact {n : ℕ} {K : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hK : IsCompact K) (hK_det : ∀ B ∈ K, |B.det| = 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ B ∈ K, ∀ x : Fin n → ℝ, c₀ * sqNorm x ≤ sqNorm (B.mulVec x) := by
  have hcont_inv : ContinuousOn (fun B : Matrix (Fin n) (Fin n) ℝ =>
      1 + ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2) K := by
    have hcont_adj : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ =>
        1 + ∑ i : Fin n, ∑ j : Fin n, (B.adjugate i j) ^ 2) := by
      have hadj : Continuous (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
        continuous_pi fun i => continuous_pi fun j => by
          simp only [Matrix.adjugate_apply, Matrix.det_apply]
          fun_prop
      fun_prop
    refine hcont_adj.continuousOn.congr fun B hB => ?_
    have hdet1 : |B.det| = 1 := hK_det B hB
    have hdet_sq : (B.det⁻¹) ^ 2 = 1 := by
      rw [inv_pow, ← sq_abs, hdet1, one_pow, inv_one]
    have hinv_eq : ∀ i j, (B⁻¹ i j) ^ 2 = (B.adjugate i j) ^ 2 := by
      intro i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_pow,
        hdet_sq, one_mul]
    simp_rw [hinv_eq]
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont_inv).isBounded.subset_closedBall 0
  let C : ℝ := |M| + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun B hB x => ?_⟩
  have hBne : B.det ≠ 0 := by
    intro h0; have := hK_det B hB; rw [h0, abs_zero] at this; exact zero_ne_one this
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
  have hCB : 1 + ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2 ≤ C := by
    have hmem : (1 + ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2) ∈ Metric.closedBall 0 M :=
      hM ⟨B, hB, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hnn : 0 ≤ 1 + ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2 := by
      have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (B⁻¹ i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [abs_of_nonneg hnn] at hmem
    dsimp only [C]
    linarith [le_abs_self M]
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
  nlinarith

/-- Continuity of `B ↦ theta B t` on any compact set of unimodular matrices. -/
lemma continuousOn_theta_of_compact {n : ℕ} {K : Set (Matrix (Fin n) (Fin n) ℝ)}
    (hK : IsCompact K) (hK_det : ∀ B ∈ K, |B.det| = 1) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun B : Matrix (Fin n) (Fin n) ℝ => theta B t) K := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_uniform_coercivity_on_compact hK hK_det
  rw [continuousOn_iff_continuous_domRestrict]
  have hdom : Summable (fun z : Fin n → ℤ =>
      Real.exp (-(Real.pi * t * c₀) * sqNorm (fun i => (z i : ℝ)))) :=
    summable_exp_neg_mul_sqNorm_int (by positivity)
  refine continuous_tsum (fun z => ?_) hdom (fun z ⟨B, hB⟩ => ?_)
  · have hmv : Continuous (fun B : K => B.1.mulVec (fun i => (z i : ℝ))) :=
      continuous_pi fun i => by
        simp only [Matrix.mulVec, dotProduct]
        have h_entry : ∀ j : Fin n, Continuous (fun B : K => B.1 i j) := fun j =>
          (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
        refine Finset.induction_on (Finset.univ : Finset (Fin n))
          (by simpa using (continuous_const : Continuous fun _ : K => (0 : ℝ)))
          (fun a s ha ih => ?_)
        simp_rw [Finset.sum_insert ha]
        exact ((h_entry a).mul continuous_const).add ih
    have hsq : Continuous (fun B : K => sqNorm (B.1.mulVec (fun i => (z i : ℝ)))) := by
      simp_rw [sqNorm_eq_sum_sq]; fun_prop
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := hc₀ B hB (fun i => (z i : ℝ))
    have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
    nlinarith

/-- Existence of a global maximizer of `theta · t` over all stable `n`-dimensional lattices
(`1 ≤ n`, `t > 0`). -/
theorem exists_global_maximizer_theta {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∃ B₀ : Matrix (Fin n) (Fin n) ℝ,
      IsStable n B₀ ∧ ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t := by
  obtain ⟨R₀, _, hred⟩ := exists_reduced_basis_of_lower_bound n hn 1 1 zero_lt_one zero_lt_one
  let R : ℝ := max R₀ 1
  let K : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {B | IsStable n B ∧ ∀ j : Fin n, sqNorm (Bᵀ j) ≤ R}
  have h1_mem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ K := by
    refine ⟨isStable_one n, fun j => ?_⟩
    have hsq : sqNorm ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ j) = 1 := by
      simp [sqNorm_eq_sum_sq, Matrix.one_apply]
    rw [hsq]
    exact le_max_right _ _
  have hK_closed : IsClosed K := by
    have hK_eq : K = {B | IsStable n B} ∩ {B | ∀ j : Fin n, sqNorm (Bᵀ j) ≤ R} := rfl
    rw [hK_eq]
    refine (isClosed_isStable n).inter ?_
    have : {B : Matrix (Fin n) (Fin n) ℝ | ∀ j : Fin n, sqNorm (Bᵀ j) ≤ R} =
        ⋂ j : Fin n, {B | sqNorm (Bᵀ j) ≤ R} := by ext B; simp
    rw [this]
    refine isClosed_iInter fun j => isClosed_le ?_ continuous_const
    have hcont : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ => sqNorm (Bᵀ j)) := by
      simp_rw [sqNorm_eq_sum_sq, Matrix.transpose_apply]; fun_prop
    exact hcont
  have hK_compact : IsCompact K := by
    let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
      Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-Real.sqrt R) (Real.sqrt R)
    have hbox_comp : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox_comp.of_isClosed_subset hK_closed fun B hB i _ j _ => ?_
    have hsq : (B i j) ^ 2 ≤ R := by
      have hle := Finset.single_le_sum (f := fun a : Fin n => (B a j) ^ 2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ i)
      have hcol := hB.2 j
      rw [sqNorm_eq_sum_sq] at hcol
      exact hle.trans (by simpa [Matrix.transpose_apply] using hcol)
    have habs : |B i j| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact abs_le.mp habs
  have hcont : ContinuousOn (fun B : Matrix (Fin n) (Fin n) ℝ => theta B t) K :=
    continuousOn_theta_of_compact hK_compact (fun B hB => hB.1.1) ht
  obtain ⟨B₀, hB₀_mem, hB₀_max⟩ := hK_compact.exists_isMaxOn ⟨1, h1_mem⟩ hcont
  refine ⟨B₀, hB₀_mem.1, fun B hB => ?_⟩
  have hBsub_all : ∀ (k : ℕ), 1 ≤ k → k ≤ n → ∀ (M : Matrix (Fin n) (Fin k) ℤ),
      subDetSq B M ≠ 0 → 1 ≤ subDetSq B M := by
    intro k hk1 hkn M hM
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact hB.2 k hk1 hlt M hM
    · -- k = n: subDetSq B M = (B.det * M.det)^2 = M.det^2 ≥ 1
      have hsq : subDetSq B M = (B.det * (M.det : ℝ)) ^ 2 := by
        unfold subDetSq
        have hmap : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
          (RingHom.map_det (Int.castRingHom ℝ) M).symm
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, hmap, sq]
      rw [hsq, mul_pow, ← sq_abs B.det, hB.1, one_pow, one_mul] at hM ⊢
      have hM_ne : M.det ≠ 0 := by
        intro h0; apply hM; simp [h0]
      have : (1 : ℤ) ≤ M.det ^ 2 := by nlinarith [Int.one_le_abs hM_ne, sq_abs M.det]
      exact_mod_cast this
  obtain ⟨U, hU_unit, hU_cols⟩ := hred B hB.det_ne_zero (le_of_eq hB.1) hBsub_all
  let B' : Matrix (Fin n) (Fin n) ℝ := B * U.map (Int.cast : ℤ → ℝ)
  have hB'_equiv : IsOrthEquiv B' B := ⟨1, U, by simp, hU_unit, by simp [B']⟩
  have hB'_mem : B' ∈ K :=
    ⟨isStable_of_isOrthEquiv hB'_equiv hB, fun j => (hU_cols j).trans (le_max_left _ _)⟩
  have hth_eq : theta B' t = theta B t := theta_of_isOrthEquiv hB'_equiv t
  rw [← hth_eq]
  exact hB₀_max hB'_mem

/-! ### Section 3: Boundary Split and Equality Characterization -/

/-- Canonical equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n` for `k ≤ n`. -/
def finSplitEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

/-- Block diagonal matrix in `Matrix (Fin n) (Fin n) ℝ` formed from `B₁` (`k × k`) and
`B₂` (`(n - k) × (n - k)`). -/
def blockDiag {n k : ℕ} (hk : k ≤ n) (B₁ : Matrix (Fin k) (Fin k) ℝ)
    (B₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.fromBlocks B₁ 0 0 B₂).submatrix (finSplitEquiv hk).symm (finSplitEquiv hk).symm

lemma isOrthEquiv_blockDiag_one {n k : ℕ} (hk : k ≤ n)
    {B₁ : Matrix (Fin k) (Fin k) ℝ} {B₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ}
    (h₁ : IsOrthEquiv B₁ 1) (h₂ : IsOrthEquiv B₂ 1) :
    IsOrthEquiv (blockDiag hk B₁ B₂) 1 := by
  obtain ⟨Q₁, U₁, hQ₁, hU₁, hEq₁⟩ := h₁
  obtain ⟨Q₂, U₂, hQ₂, hU₂, hEq₂⟩ := h₂
  let e := finSplitEquiv hk
  let Q : Matrix (Fin n) (Fin n) ℝ := (Matrix.fromBlocks Q₁ 0 0 Q₂).submatrix e.symm e.symm
  let U : Matrix (Fin n) (Fin n) ℤ := (Matrix.fromBlocks U₁ 0 0 U₂).submatrix e.symm e.symm
  have hsub_mul : ∀ (X Y : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ),
      X.submatrix e.symm e.symm * Y.submatrix e.symm e.symm = (X * Y).submatrix e.symm e.symm := by
    intro X Y
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun x => X (e.symm i) x * Y x (e.symm j))
  refine ⟨Q, U, ?_, ?_, ?_⟩
  · have hQt : Qᵀ = (Matrix.fromBlocks Q₁ᵀ 0 0 Q₂ᵀ).submatrix e.symm e.symm := by
      ext i j
      simp only [Q, Matrix.transpose_apply, Matrix.submatrix_apply]
      rcases e.symm i with a | a <;> rcases e.symm j with b | b <;> simp
    rw [hQt]
    dsimp only [Q]
    rw [hsub_mul, Matrix.fromBlocks_multiply]
    simp only [hQ₁, hQ₂, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rcases hi : e.symm i with a | a <;> rcases hj : e.symm j with b | b <;>
      simp [Matrix.one_apply]
    · have hiff : a = b ↔ i = j := ⟨fun h => e.symm.injective (by rw [hi, hj, h]),
        fun h => by subst h; rw [hi] at hj; exact Sum.inl.inj hj⟩
      simp [hiff]
    · intro h; subst h; rw [hi] at hj; exact Sum.inl_ne_inr hj
    · intro h; subst h; rw [hi] at hj; exact Sum.inr_ne_inl hj
    · have hiff : a = b ↔ i = j := ⟨fun h => e.symm.injective (by rw [hi, hj, h]),
        fun h => by subst h; rw [hi] at hj; exact Sum.inr.inj hj⟩
      simp [hiff]
  · rw [Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fromBlocks_zero₂₁]
    exact hU₁.mul hU₂
  · rw [Matrix.mul_one]
    have hU_map : U.map (Int.cast : ℤ → ℝ) =
        (Matrix.fromBlocks (U₁.map (Int.cast : ℤ → ℝ)) 0 0 (U₂.map (Int.cast : ℤ → ℝ))).submatrix
          e.symm e.symm := by
      ext i j
      simp only [U, Matrix.map_apply, Matrix.submatrix_apply]
      rcases e.symm i with a | a <;> rcases e.symm j with b | b <;> simp
    rw [hU_map]
    dsimp only [Q]
    rw [hsub_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h1 : Q₁ * U₁.map (Int.cast : ℤ → ℝ) = B₁ := by simpa [Matrix.mul_one] using hEq₁.symm
    have h2 : Q₂ * U₂.map (Int.cast : ℤ → ℝ) = B₂ := by simpa [Matrix.mul_one] using hEq₂.symm
    rw [h1, h2]
    rfl

/-- Orthogonal block-upper-triangularization: for any `k ≤ n` and `A : Matrix (Fin n) (Fin n) ℝ`,
there exists an orthogonal matrix `Q` (`Qᵀ * Q = 1`) such that `(Q * A)` vanishes in the
lower-left `(n - k) × k` block (indexed by `finSplitEquiv hk`). -/
lemma exists_orth_block_upper :
    ∀ (k n : ℕ) (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ),
      ∃ Q : Matrix (Fin n) (Fin n) ℝ,
        Qᵀ * Q = 1 ∧
        ∀ (i : Fin (n - k)) (j : Fin k),
          (Q * A) (finSplitEquiv hk (Sum.inr i)) (finSplitEquiv hk (Sum.inl j)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro n _ A
    exact ⟨1, by simp, fun _ j => j.elim0⟩
  | succ k ih =>
    intro n hk A
    cases n with
    | zero => omega
    | succ m =>
      -- Step 1: Householder reflection sending column 0 of A to a multiple of e₀.
      obtain ⟨Q₁, hQ₁_orth, hQ₁_v⟩ := exists_orth_mulVec_eq_smul_single (0 : Fin (m + 1)) (Aᵀ 0)
      let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Q₁ * A
      have hA₁_col0 : ∀ i : Fin m, A₁ i.succ 0 = 0 := by
        intro i
        have h1 : A₁ i.succ 0 = (Q₁.mulVec (Aᵀ 0)) i.succ := by
          simp [A₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [h1, hQ₁_v]
        simp
      -- Step 2: Apply IH to the lower-right m × m submatrix A'.
      let A' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => A₁ i.succ j.succ
      obtain ⟨Q', hQ'_orth, hQ'_zero⟩ := ih m (by omega) A'
      let Q₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun i j =>
          Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Q' i' j') j) i
      have hQ₂_orth : Q₂ᵀ * Q₂ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Q₂]
        · simp [Q₂, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
        · simp [Q₂]
        · have h := congr_fun (congr_fun hQ'_orth i') j'
          simpa [Q₂, Matrix.mul_apply, Matrix.one_apply] using h
      refine ⟨Q₂ * Q₁, ?_, ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂ᵀ, hQ₂_orth,
          Matrix.one_mul, hQ₁_orth]
      · intro i j
        let i' : Fin (m - k) := i.cast (Nat.succ_sub_succ_eq_sub m k)
        have hsplit_inr : finSplitEquiv hk (Sum.inr i) =
            (finSplitEquiv (by omega : k ≤ m) (Sum.inr i')).succ := by
          apply Fin.ext
          simp only [finSplitEquiv, i', Equiv.trans_apply, finSumFinEquiv_apply_right,
            finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
          omega
        rw [Matrix.mul_assoc, hsplit_inr]
        change (Q₂ * A₁) (finSplitEquiv (by omega : k ≤ m) (Sum.inr i')).succ
            (finSplitEquiv hk (Sum.inl j)) = 0
        refine Fin.cases ?_ (fun j' => ?_) j
        · -- j = 0: column 0 of A₁ is zero below row 0, and Q₂ preserves that.
          have h0 : finSplitEquiv hk (Sum.inl (0 : Fin (k + 1))) = 0 := by
            apply Fin.ext; simp [finSplitEquiv]
          rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
          simp [Q₂, hA₁_col0]
        · -- j = j'.succ: reduces to (Q' * A') at (inr i', inl j').
          have hsucc : finSplitEquiv hk (Sum.inl j'.succ) =
              (finSplitEquiv (by omega : k ≤ m) (Sum.inl j')).succ := by
            apply Fin.ext
            simp [finSplitEquiv]
          rw [hsucc, Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [Q₂, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
          have hq := hQ'_zero i' j'
          simpa [A', Matrix.mul_apply] using hq

/-- Helper: for any `ℤ`-linear map `f : ℤⁿ → ℤᵐ`, `ker f` has a free `ℤ`-basis `bK` of rank `r`
that extends via a `ℤ`-matrix `P` of `t = n - r ≤ m` columns to a unimodular matrix in `GL_n(ℤ)`,
and whose real column matrix is injective. -/
private lemma exists_ker_basis_with_complement {n m : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ)) :
    ∃ (r t : ℕ) (hrt : r + t = n)
      (bK : Module.Basis (Fin r) ℤ (LinearMap.ker f))
      (P : Matrix (Fin n) (Fin t) ℤ),
      t ≤ m ∧
      Function.Injective ((Matrix.of fun i j => (bK j : Fin n → ℤ) i).map (Int.cast : ℤ → ℝ)).mulVec ∧
      IsUnit ((Matrix.of fun i (idx : Fin r ⊕ Fin t) =>
        Sum.elim (fun a => (bK a : Fin n → ℤ) i) (fun b => P i b) idx).submatrix id
          ((finSumFinEquiv.trans (finCongr hrt)).symm)).det := by
  let K : Submodule ℤ (Fin n → ℤ) := LinearMap.ker f
  let R : Submodule ℤ (Fin m → ℤ) := LinearMap.range f
  obtain ⟨r, bK⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) K
  obtain ⟨t, bR⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m)) R
  have ht_le : t ≤ m := by
    have h1 : Module.finrank ℤ R ≤ Module.finrank ℤ (Fin m → ℤ) := Submodule.finrank_le R
    rw [Module.finrank_eq_card_basis bR, Module.finrank_pi] at h1
    simpa using h1
  have hp_ex : ∀ j : Fin t, ∃ v : Fin n → ℤ, f v = (bR j : Fin m → ℤ) := fun j => (bR j).2
  let p : Fin t → (Fin n → ℤ) := fun j => Classical.choose (hp_ex j)
  have hp_spec : ∀ j : Fin t, f (p j) = (bR j : Fin m → ℤ) := fun j => Classical.choose_spec (hp_ex j)
  let h : R →ₗ[ℤ] (Fin n → ℤ) := bR.constr ℤ p
  have hfh : ∀ y : R, f (h y) = (y : Fin m → ℤ) := by
    intro y
    have hcomp : f.comp h = R.subtype := by apply bR.ext; intro j; simp [h, hp_spec j]
    exact LinearMap.congr_fun hcomp y
  let toFun : (Fin r ⊕ Fin t → ℤ) →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun v =>
        (∑ i : Fin r, v (Sum.inl i) • (bK i : Fin n → ℤ)) +
        (∑ j : Fin t, v (Sum.inr j) • p j)
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply, smul_add] }
  let invFun : (Fin n → ℤ) → (Fin r ⊕ Fin t → ℤ) := fun x =>
    let y : R := ⟨f x, x, rfl⟩
    let w : K := ⟨x - h y, by change f (x - h y) = 0; rw [map_sub, hfh y]; exact sub_self _⟩
    Sum.elim (bK.repr w) (bR.repr y)
  have hleft : Function.LeftInverse invFun toFun := by
    intro v
    have hfy : f (toFun v) = ∑ j : Fin t, v (Sum.inr j) • (bR j : Fin m → ℤ) := by
      simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul]
      have hK0 : ∀ i : Fin r, f (bK i : Fin n → ℤ) = 0 := fun i => (bK i).2
      simp [hK0, hp_spec]
    have hy_eq : (⟨f (toFun v), toFun v, rfl⟩ : R) = ∑ j : Fin t, v (Sum.inr j) • bR j := by
      apply Subtype.ext; simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hfy
    have hhy : h ⟨f (toFun v), toFun v, rfl⟩ = ∑ j : Fin t, v (Sum.inr j) • p j := by
      rw [hy_eq, map_sum]; simp [h, map_smul]
    have hw_eq : (⟨toFun v - h ⟨f (toFun v), toFun v, rfl⟩,
        by change f _ = 0; rw [map_sub, hfh]; exact sub_self _⟩ : K) =
        ∑ i : Fin r, v (Sum.inl i) • bK i := by
      apply Subtype.ext
      change toFun v - h ⟨f (toFun v), toFun v, rfl⟩ =
        ((∑ i : Fin r, v (Sum.inl i) • bK i : K) : Fin n → ℤ)
      rw [hhy]; simp [toFun]
    funext idx
    cases idx with
    | inl i =>
      change bK.repr ⟨toFun v - h ⟨f (toFun v), toFun v, rfl⟩, _⟩ i = v (Sum.inl i)
      rw [hw_eq, map_sum]; simp [Finsupp.single_apply]
    | inr j =>
      change bR.repr ⟨f (toFun v), toFun v, rfl⟩ j = v (Sum.inr j)
      rw [hy_eq, map_sum]; simp [Finsupp.single_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro x
    let y : R := ⟨f x, x, rfl⟩
    let w : K := ⟨x - h y, by change f (x - h y) = 0; rw [map_sub, hfh y]; exact sub_self _⟩
    have h1 : (∑ i : Fin r, (bK.repr w i) • (bK i : Fin n → ℤ)) = (w : Fin n → ℤ) := by
      have := congrArg Subtype.val (bK.sum_repr w)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
    have h2 : (∑ j : Fin t, (bR.repr y j) • p j) = h y := by
      have := congrArg h (bR.sum_repr y)
      simpa only [map_sum, map_smul, h, Module.Basis.constr_basis] using this
    change (∑ i : Fin r, (bK.repr w i) • (bK i : Fin n → ℤ)) +
      (∑ j : Fin t, (bR.repr y j) • p j) = x
    rw [h1, h2]; simp [w]
  let eLin : (Fin r ⊕ Fin t → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    LinearEquiv.ofLinearMap toFun
      { toFun := invFun
        map_add' := fun x y => by apply hleft.injective; rw [hright, map_add, hright, hright]
        map_smul' := fun c x => by
          apply hleft.injective; rw [hright, map_smul, RingHom.id_apply, hright] }
      (LinearMap.ext fun x => hright x) (LinearMap.ext fun v => hleft v)
  have hrt : r + t = n := by
    have hfr := eLin.finrank_eq; simp [Fintype.card_sum] at hfr; exact hfr
  let P : Matrix (Fin n) (Fin t) ℤ := Matrix.of fun i j => p j i
  let U_blk : Matrix (Fin n) (Fin r ⊕ Fin t) ℤ :=
    Matrix.of fun i idx => Sum.elim (fun a => (bK a : Fin n → ℤ) i) (fun b => P i b) idx
  let eIdx : Fin r ⊕ Fin t ≃ Fin n := finSumFinEquiv.trans (finCongr hrt)
  let U_sq : Matrix (Fin n) (Fin n) ℤ := U_blk.submatrix id eIdx.symm
  have hU_unit : IsUnit U_sq.det := by
    let ePerm : (Fin n → ℤ) ≃ₗ[ℤ] (Fin r ⊕ Fin t → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ eIdx
    let eTotal : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := ePerm.trans eLin
    have hEq : ∀ v, U_sq.mulVec v = eTotal v := by
      intro v; funext i
      have h1 : eTotal v i = (U_blk.mulVec (ePerm v)) i := by
        change ((∑ a : Fin r, v (eIdx (Sum.inl a)) • (bK a : Fin n → ℤ)) +
          ∑ b : Fin t, v (eIdx (Sum.inr b)) • p b) i =
          ∑ idx : Fin r ⊕ Fin t, U_blk i idx * v (eIdx idx)
        rw [Fintype.sum_sum_type]
        simp only [U_blk, P, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [h1]
      simp only [U_sq, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, ePerm,
        LinearEquiv.funCongrLeft_apply]
      rw [← eIdx.sum_comp (fun x => U_blk i (eIdx.symm x) * v x)]
      simp
    let V_sq : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => eTotal.symm (Pi.single j 1) i
    have hUV : U_sq * V_sq = 1 := by
      ext i j
      have hcol : (U_sq * V_sq).mulVec (Pi.single j 1) i =
          (1 : Matrix (Fin n) (Fin n) ℤ).mulVec (Pi.single j 1) i := by
        rw [← Matrix.mulVec_mulVec, show V_sq.mulVec (Pi.single j 1) = eTotal.symm (Pi.single j 1) by
          funext a; simp [V_sq, Matrix.mulVec, dotProduct, Pi.single_apply],
          hEq, eTotal.apply_symm_apply, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
    have hdet_mul : U_sq.det * V_sq.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨V_sq.det, hdet_mul⟩
  have hK_inj : Function.Injective ((Matrix.of fun i j => (bK j : Fin n → ℤ) i).map (Int.cast : ℤ → ℝ)).mulVec := by
    have hU_det_ne : (U_sq.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      intro h0; have := int_unit_det_abs hU_unit; rw [h0, abs_zero] at this; exact zero_ne_one this
    intro x y hxy
    have hsub : ((Matrix.of fun i j => (bK j : Fin n → ℤ) i).map (Int.cast : ℤ → ℝ)).mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    let w : Fin n → ℝ := fun idx => Sum.elim (x - y) (0 : Fin t → ℝ) (eIdx.symm idx)
    have hUw : (U_sq.map (Int.cast : ℤ → ℝ)).mulVec w = 0 := by
      funext i
      simp only [U_sq, U_blk, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
        Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
      rw [← eIdx.sum_comp (fun a => ((Sum.elim (fun c => (bK c : Fin n → ℤ) i) (fun b => P i b)
        (eIdx.symm a) : ℤ) : ℝ) * w a)]
      simp only [Equiv.symm_apply_apply, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      exact congr_fun hsub i
    have hw0 : w = 0 := by
      have hunit := isUnit_iff_ne_zero.mpr hU_det_ne
      calc
        w = ((U_sq.map (Int.cast : ℤ → ℝ))⁻¹ * U_sq.map (Int.cast : ℤ → ℝ)).mulVec w := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hUw, Matrix.mulVec_zero]
    funext i
    have hi := congr_fun hw0 (eIdx (Sum.inl i))
    simp only [w, Equiv.symm_apply_apply, Sum.elim_inl, Pi.sub_apply, Pi.zero_apply] at hi
    linarith
  exact ⟨r, t, hrt, bK, P, ht_le, hK_inj, hU_unit⟩

/-- PID saturation & unimodular completion: if `IsStable n B` and `M : Matrix (Fin n) (Fin k) ℤ`
(`1 ≤ k < n`) satisfies `subDetSq B M = 1`, then there exists `U ∈ GL_n(ℤ)` whose first `k`
columns (indexed via `finSplitEquiv`) form a matrix `S` with `subDetSq B S = 1`. -/
lemma exists_unimodular_of_subDetSq_eq_one {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsStable n B)
    (M : Matrix (Fin n) (Fin k) ℤ) (hM1 : subDetSq B M = 1) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,
      IsUnit U.det ∧
      subDetSq B (Matrix.of fun i (j : Fin k) => U i (finSplitEquiv (le_of_lt hkn) (Sum.inl j))) = 1 := by
  have hBne : B.det ≠ 0 := hB.det_ne_zero
  have hMinj : Function.Injective (M.map (Int.cast : ℤ → ℝ)).mulVec :=
    (subDetSq_ne_zero_iff_injective hBne M).mp (by rw [hM1]; exact one_ne_zero)
  -- Step 1: Apply helper to Mᵀ : ℤⁿ → ℤᵏ to get N (basis bK of ker Mᵀ) with r ≥ n - k and N_ℝ injective.
  obtain ⟨r, u, hru, bK, _, hu_le, hN_inj, _⟩ := exists_ker_basis_with_complement Mᵀ.mulVecLin
  let N : Matrix (Fin n) (Fin r) ℤ := Matrix.of fun i j => (bK j : Fin n → ℤ) i
  -- Step 2: Apply helper to Nᵀ : ℤⁿ → ℤʳ to get S_mat (basis bS of ker Nᵀ) and unimodular U!
  obtain ⟨s, t, hst, bS, P, _, hS_inj, hU_unit⟩ := exists_ker_basis_with_complement Nᵀ.mulVecLin
  let S_mat : Matrix (Fin n) (Fin s) ℤ := Matrix.of fun i j => (bS j : Fin n → ℤ) i
  -- Step 3: Every column of M lies in ker Nᵀ, so M = S_mat * A and k ≤ s.
  have hM_col_in_S : ∀ j : Fin k, (fun i => M i j) ∈ LinearMap.ker Nᵀ.mulVecLin := by
    intro j
    change Nᵀ.mulVec (fun i => M i j) = 0
    funext l
    have hl : (Mᵀ.mulVec (bK l : Fin n → ℤ)) j = 0 := congr_fun (bK l).2 j
    simpa [N, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hl
  let A : Matrix (Fin s) (Fin k) ℤ :=
    Matrix.of fun i j => bS.repr ⟨fun a => M a j, hM_col_in_S j⟩ i
  have hM_eq_SA : M = S_mat * A := by
    ext i j
    have h1 := congr_fun (congrArg Subtype.val (bS.sum_repr ⟨fun a => M a j, hM_col_in_S j⟩)) i
    dsimp only at h1
    change M i j = ∑ l : Fin s, (bS l : Fin n → ℤ) i * (bS.repr ⟨fun a => M a j, hM_col_in_S j⟩ l)
    rw [← h1]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hk_le_s : k ≤ s := by
    have hA_inj : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec := by
      intro x y hxy
      apply hMinj
      have hmap : M.map (Int.cast : ℤ → ℝ) =
          S_mat.map (Int.cast : ℤ → ℝ) * A.map (Int.cast : ℤ → ℝ) := by
        rw [hM_eq_SA]; ext a b; simp [Matrix.mul_apply]
      rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (A.map (Int.cast : ℤ → ℝ)).mulVecLin) hA_inj
    simpa using hle
  -- Step 4: N_ℝᵀ * S_mat_ℝ = 0 and both injective ⇒ s + r ≤ n ⇒ s ≤ k.
  have hs_le_k : s ≤ k := by
    have hNS : (N.map (Int.cast : ℤ → ℝ))ᵀ * S_mat.map (Int.cast : ℤ → ℝ) = 0 := by
      ext i j
      have h0 : (Nᵀ.mulVec (bS j : Fin n → ℤ)) i = 0 := congr_fun (bS j).2 i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, S_mat, Matrix.of_apply,
        Matrix.zero_apply]
      have : (∑ l : Fin n, N l i * (bS j : Fin n → ℤ) l) = 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h0
      exact_mod_cast this
    let comb : (Fin s ⊕ Fin r → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun v =>
          (S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i)) +
          (N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j))
        map_add' := fun a b => by
          change (S_mat.map (Int.cast : ℤ → ℝ)).mulVec ((fun i => a (Sum.inl i)) + (fun i => b (Sum.inl i))) +
            (N.map (Int.cast : ℤ → ℝ)).mulVec ((fun j => a (Sum.inr j)) + (fun j => b (Sum.inr j))) = _
          rw [Matrix.mulVec_add, Matrix.mulVec_add]; abel
        map_smul' := fun c a => by
          change (S_mat.map (Int.cast : ℤ → ℝ)).mulVec (c • fun i => a (Sum.inl i)) +
            (N.map (Int.cast : ℤ → ℝ)).mulVec (c • fun j => a (Sum.inr j)) = _
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, RingHom.id_apply, smul_add] }
    have hcomb_inj : Function.Injective comb := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv0 : (S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i)) +
          (N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j)) = 0 := hv
      have hdot0 : dot ((N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j)))
          ((S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i))) = 0 := by
        rw [dot_mulVec_eq_dot_vecMul, Matrix.mulVec_mulVec, hNS, Matrix.zero_mulVec, dot_zero_right]
      have hsq : sqNorm ((S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i))) +
          sqNorm ((N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j))) = 0 := by
        have h1 := sqNorm_add ((S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i)))
          ((N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j)))
        rw [hv0, show sqNorm (0 : Fin n → ℝ) = 0 by simp [sqNorm, dot], dot_comm, hdot0] at h1
        linarith
      have hS0 : (S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i)) = 0 :=
        (sqNorm_eq_zero_iff _).mp (by linarith [sqNorm_nonneg ((S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i))), sqNorm_nonneg ((N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j)))])
      have hN0 : (N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j)) = 0 :=
        (sqNorm_eq_zero_iff _).mp (by linarith [sqNorm_nonneg ((S_mat.map (Int.cast : ℤ → ℝ)).mulVec (fun i => v (Sum.inl i))), sqNorm_nonneg ((N.map (Int.cast : ℤ → ℝ)).mulVec (fun j => v (Sum.inr j)))])
      have h1 : (fun i => v (Sum.inl i)) = 0 := hS_inj (by rw [hS0, Matrix.mulVec_zero])
      have h2 : (fun j => v (Sum.inr j)) = 0 := hN_inj (by rw [hN0, Matrix.mulVec_zero])
      funext idx
      cases idx with
      | inl i => exact congr_fun h1 i
      | inr j => exact congr_fun h2 j
    have hle := LinearMap.finrank_le_finrank_of_injective hcomb_inj
    simp [Fintype.card_sum] at hle
    omega
  have hs_eq : s = k := le_antisymm hs_le_k hk_le_s
  subst s
  have ht_eq : t = n - k := by omega
  subst t
  -- Step 5: subDetSq B S_mat = 1 and U has first k columns S_mat.
  have hS_sub : subDetSq B S_mat = 1 := by
    have hBM : subDetSq B M = subDetSq B S_mat * (A.det : ℝ) ^ 2 := by
      unfold subDetSq
      have hmap : M.map (Int.cast : ℤ → ℝ) =
          S_mat.map (Int.cast : ℤ → ℝ) * A.map (Int.cast : ℤ → ℝ) := by
        rw [hM_eq_SA]; ext i j; simp [Matrix.mul_apply]
      have hAdet : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
        (RingHom.map_det (Int.castRingHom ℝ) A).symm
      rw [hmap, ← Matrix.mul_assoc B, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (B * S_mat.map (Int.cast : ℤ → ℝ))ᵀ,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hAdet]
      ring
    rw [hM1] at hBM
    have hS_ne : subDetSq B S_mat ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hBM; exact one_ne_zero hBM
    have hS_ge : 1 ≤ subDetSq B S_mat := hB.2 k hk1 hkn S_mat hS_ne
    have hA_ne : A.det ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero, zero_pow two_ne_zero, mul_zero] at hBM; exact one_ne_zero hBM
    have hA_ge : (1 : ℝ) ≤ (A.det : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ A.det ^ 2 := by nlinarith [Int.one_le_abs hA_ne, sq_abs A.det]
      exact_mod_cast this
    nlinarith
  let U : Matrix (Fin n) (Fin n) ℤ :=
    (Matrix.of fun i (idx : Fin k ⊕ Fin (n - k)) =>
      Sum.elim (fun a => (bS a : Fin n → ℤ) i) (fun b => P i b) idx).submatrix id
        ((finSplitEquiv (le_of_lt hkn)).symm)
  refine ⟨U, hU_unit, ?_⟩
  have hU_first : (Matrix.of fun i (j : Fin k) => U i (finSplitEquiv (le_of_lt hkn) (Sum.inl j))) = S_mat := by
    ext i j; simp [U, S_mat]
  rw [hU_first]
  exact hS_sub

/-- Helper: splitting the theta sum of a block-upper-triangular matrix `[B₁, C; 0, B₂]`. -/
private lemma theta_block_upper_split {n k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin n)
    {B_up : Matrix (Fin n) (Fin n) ℝ} (hBup_ne : B_up.det ≠ 0)
    (B₁ : Matrix (Fin k) (Fin k) ℝ) (hB₁_ne : B₁.det ≠ 0)
    (C : Matrix (Fin k) (Fin m) ℝ)
    (B₂ : Matrix (Fin m) (Fin m) ℝ)
    (hB₁_eq : ∀ i j, B₁ i j = B_up (e (Sum.inl i)) (e (Sum.inl j)))
    (hC_eq : ∀ i j, C i j = B_up (e (Sum.inl i)) (e (Sum.inr j)))
    (hB₂_eq : ∀ i j, B₂ i j = B_up (e (Sum.inr i)) (e (Sum.inr j)))
    (hzero : ∀ i j, B_up (e (Sum.inr i)) (e (Sum.inl j)) = 0)
    {t : ℝ} (ht : 0 < t) :
    theta B_up t = ∑' z₂ : Fin m → ℤ,
      Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) *
        ∑' z₁ : Fin k → ℤ,
          Real.exp (-Real.pi * t *
            sqNorm (B₁.mulVec (fun i => (z₁ i : ℝ)) + C.mulVec (fun i => (z₂ i : ℝ)))) := by
  let eZ : (Fin m → ℤ) × (Fin k → ℤ) ≃ (Fin n → ℤ) :=
    { toFun := fun p i => Sum.elim p.2 p.1 (e.symm i)
      invFun := fun z => (fun b => z (e (Sum.inr b)), fun a => z (e (Sum.inl a)))
      left_inv := fun p => by ext <;> simp
      right_inv := fun z => by
        funext i
        dsimp only
        rcases hi : e.symm i with a | b
        · rw [Sum.elim_inl]; exact congrArg z (by rw [← hi, Equiv.apply_symm_apply])
        · rw [Sum.elim_inr]; exact congrArg z (by rw [← hi, Equiv.apply_symm_apply]) }
  have hsq_split : ∀ p : (Fin m → ℤ) × (Fin k → ℤ),
      sqNorm (B_up.mulVec (fun i => (eZ p i : ℝ))) =
        sqNorm (B₁.mulVec (fun a => (p.2 a : ℝ)) + C.mulVec (fun b => (p.1 b : ℝ))) +
        sqNorm (B₂.mulVec (fun b => (p.1 b : ℝ))) := by
    intro p
    rw [sqNorm_eq_sum_sq, ← e.sum_comp (fun x => (B_up.mulVec (fun i => (eZ p i : ℝ)) x) ^ 2),
      Fintype.sum_sum_type, sqNorm_eq_sum_sq, sqNorm_eq_sum_sq]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      rw [← e.sum_comp (fun x => B_up (e (Sum.inl a)) x * (eZ p x : ℝ)), Fintype.sum_sum_type]
      simp [eZ, hB₁_eq, hC_eq]
    · refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      rw [← e.sum_comp (fun x => B_up (e (Sum.inr b)) x * (eZ p x : ℝ)), Fintype.sum_sum_type]
      simp [eZ, hB₂_eq, hzero]
  let g : (Fin m → ℤ) → (Fin k → ℤ) → ℝ := fun z₂ z₁ =>
    Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun b => (z₂ b : ℝ)))) *
    Real.exp (-Real.pi * t *
      sqNorm (B₁.mulVec (fun a => (z₁ a : ℝ)) + C.mulVec (fun b => (z₂ b : ℝ))))
  have hterm_eq : ∀ p : (Fin m → ℤ) × (Fin k → ℤ),
      Real.exp (-Real.pi * t * sqNorm (B_up.mulVec (fun i => (eZ p i : ℝ)))) = g p.1 p.2 := by
    intro p
    dsimp only [g]
    rw [hsq_split p, ← Real.exp_add]
    congr 1; ring
  have hsum_swap : Summable (fun p : (Fin m → ℤ) × (Fin k → ℤ) => g p.1 p.2) :=
    (eZ.summable_iff.mpr (summable_exp_theta hBup_ne ht)).congr hterm_eq
  unfold theta
  rw [← eZ.tsum_eq (fun z : Fin n → ℤ =>
    Real.exp (-Real.pi * t * sqNorm (B_up.mulVec (fun i => (z i : ℝ)))))]
  rw [tsum_congr hterm_eq]
  have hprod : (∑' p : (Fin m → ℤ) × (Fin k → ℤ), g p.1 p.2) =
      ∑' z₂ : Fin m → ℤ, ∑' z₁ : Fin k → ℤ, g z₂ z₁ :=
    hsum_swap.tsum_prod' fun z₂ : Fin m → ℤ =>
      (summable_exp_shifted hB₁_ne (C.mulVec (fun b => (z₂ b : ℝ))) ht).mul_left
        (Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun b => (z₂ b : ℝ)))))
  rw [hprod]
  refine tsum_congr fun z₂ => ?_
  dsimp only [g]
  exact tsum_mul_left

/-- Boundary split theorem & equality characterization:
If `IsStable n B` and `¬ IsStrictlyStable n B` (with `2 ≤ n`), then there exist `1 ≤ k < n` and
stable matrices `B₁` (size `k`) and `B₂` (size `n - k`) such that:
1. For every `t > 0`, `theta B t ≤ theta B₁ t * theta B₂ t`.
2. If equality `theta B t = theta B₁ t * theta B₂ t` holds for some `t > 0`, then
   `IsOrthEquiv B (blockDiag (le_of_lt hkn) B₁ B₂)`. -/
theorem theta_le_mul_of_not_strictlyStable {n : ℕ} (hn : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsStable n B) (hnot : ¬ IsStrictlyStable n B) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
      (B₁ : Matrix (Fin k) (Fin k) ℝ) (B₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ),
      IsStable k B₁ ∧ IsStable (n - k) B₂ ∧
      (∀ t : ℝ, 0 < t → theta B t ≤ theta B₁ t * theta B₂ t) ∧
      (∀ t : ℝ, 0 < t → theta B t = theta B₁ t * theta B₂ t →
        IsOrthEquiv B (blockDiag (le_of_lt hkn) B₁ B₂)) := by
  -- 1. Extract a tight proper sublattice M with subDetSq B M = 1.
  have htight : ∃ (k : ℕ), 1 ≤ k ∧ k < n ∧ ∃ (M : Matrix (Fin n) (Fin k) ℤ), subDetSq B M = 1 := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨hB.1, fun k hk1 hkn M hM => ?_⟩
    have hge : 1 ≤ subDetSq B M := hB.2 k hk1 hkn M hM
    exact lt_of_le_of_ne hge (Ne.symm (hall k hk1 hkn M))
  obtain ⟨k, hk1, hkn, M, hM1⟩ := htight
  -- 2. Extend the saturation of M to U ∈ GL_n(ℤ), then block-upper-triangularize via Q ∈ O(n).
  obtain ⟨U, hU_unit, hU_sub1⟩ := exists_unimodular_of_subDetSq_eq_one hk1 hkn hB M hM1
  obtain ⟨Q, hQ_orth, hQ_zero⟩ :=
    exists_orth_block_upper k n (le_of_lt hkn) (B * U.map (Int.cast : ℤ → ℝ))
  let e := finSplitEquiv (le_of_lt hkn)
  let B_up : Matrix (Fin n) (Fin n) ℝ := Q * (B * U.map (Int.cast : ℤ → ℝ))
  have hBup_equiv : IsOrthEquiv B_up B := ⟨Q, U, hQ_orth, hU_unit, by simp [B_up, Matrix.mul_assoc]⟩
  have hBup_stable : IsStable n B_up := isStable_of_isOrthEquiv hBup_equiv hB
  let B₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => B_up (e (Sum.inl i)) (e (Sum.inl j))
  let C : Matrix (Fin k) (Fin (n - k)) ℝ := Matrix.of fun i j => B_up (e (Sum.inl i)) (e (Sum.inr j))
  let B₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
    Matrix.of fun i j => B_up (e (Sum.inr i)) (e (Sum.inr j))
  have hBup_sub : B_up.submatrix e e = Matrix.fromBlocks B₁ C 0 B₂ := by
    ext idx1 idx2
    cases idx1 with
    | inl i =>
      cases idx2 with
      | inl j => rfl
      | inr j => rfl
    | inr i =>
      cases idx2 with
      | inl j => simpa [B_up, e] using hQ_zero i j
      | inr j => rfl
  -- 3. Verify |B₁.det| = 1 and |B₂.det| = 1.
  have hB₁_det_sq : B₁.det ^ 2 = 1 := by
    let E₁ : Matrix (Fin n) (Fin k) ℤ := Matrix.of fun i j => if i = e (Sum.inl j) then 1 else 0
    have hU_E₁ : U * E₁ = Matrix.of fun i (j : Fin k) => U i (e (Sum.inl j)) := by
      ext i j
      simp only [Matrix.mul_apply, E₁, Matrix.of_apply]
      rw [Finset.sum_eq_single (e (Sum.inl j))]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsub1 : subDetSq B_up E₁ = 1 := by
      dsimp only [B_up]
      rw [subDetSq_orth_mul hQ_orth, subDetSq_mul_int, hU_E₁]
      exact hU_sub1
    have hBup_E₁ : B_up * E₁.map (Int.cast : ℤ → ℝ) =
        (Matrix.of fun (idx : Fin k ⊕ Fin (n - k)) (j : Fin k) =>
          Sum.elim (fun i => B₁ i j) (fun _ => (0 : ℝ)) idx).submatrix e.symm id := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, E₁, Matrix.of_apply, Matrix.submatrix_apply,
        id_eq]
      rw [Finset.sum_eq_single (e (Sum.inl j))]
      · simp only [↓reduceIte, Int.cast_one, mul_one]
        rcases hi : e.symm i with a | a
        · have hi' : i = e (Sum.inl a) := by rw [← hi, Equiv.apply_symm_apply]
          rw [hi']; rfl
        · have hi' : i = e (Sum.inr a) := by rw [← hi, Equiv.apply_symm_apply]
          rw [hi']; simpa [B_up, e] using hQ_zero a j
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hGram1 : (B_up * E₁.map (Int.cast : ℤ → ℝ))ᵀ * (B_up * E₁.map (Int.cast : ℤ → ℝ)) = B₁ᵀ * B₁ := by
      ext a b
      rw [hBup_E₁]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.of_apply]
      rw [← e.sum_comp (fun x =>
        Sum.elim (fun i => B₁ i a) (fun _ => (0 : ℝ)) (e.symm x) *
        Sum.elim (fun i => B₁ i b) (fun _ => (0 : ℝ)) (e.symm x))]
      simp [Fintype.sum_sum_type]
    have : subDetSq B_up E₁ = B₁.det ^ 2 := by
      unfold subDetSq
      rw [hGram1, Matrix.det_mul, Matrix.det_transpose, sq]
    linarith
  have hB₁_abs_det : |B₁.det| = 1 := by
    rw [← sq_abs] at hB₁_det_sq; nlinarith [abs_nonneg B₁.det]
  have hB₁_ne : B₁.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hB₁_abs_det; exact zero_ne_one hB₁_abs_det
  have hBup_det : B_up.det = B₁.det * B₂.det := by
    rw [← Matrix.det_submatrix_equiv_self e B_up, hBup_sub, Matrix.det_fromBlocks_zero₂₁]
  have hB₂_abs_det : |B₂.det| = 1 := by
    have h1 : |B₁.det| * |B₂.det| = 1 := by
      rw [← abs_mul, ← hBup_det, hBup_stable.1]
    rw [hB₁_abs_det, one_mul] at h1
    exact h1
  have hB₂_ne : B₂.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hB₂_abs_det; exact zero_ne_one hB₂_abs_det
  -- 4. Verify IsStable k B₁ and IsStable (n - k) B₂.
  have hB₁_stable : IsStable k B₁ := by
    refine ⟨hB₁_abs_det, fun j hj1 hjk M₁ hM₁ => ?_⟩
    let M_lift : Matrix (Fin n) (Fin j) ℤ :=
      (Matrix.of fun (idx : Fin k ⊕ Fin (n - k)) (l : Fin j) =>
        Sum.elim (fun a => M₁ a l) (fun _ => 0) idx).submatrix e.symm id
    have hsub_eq : subDetSq B_up M_lift = subDetSq B₁ M₁ := by
      unfold subDetSq
      have hGram : (B_up * M_lift.map (Int.cast : ℤ → ℝ))ᵀ * (B_up * M_lift.map (Int.cast : ℤ → ℝ)) =
          (B₁ * M₁.map (Int.cast : ℤ → ℝ))ᵀ * (B₁ * M₁.map (Int.cast : ℤ → ℝ)) := by
        have hBM : (B_up * M_lift.map (Int.cast : ℤ → ℝ)).submatrix e id =
            Matrix.of fun (idx : Fin k ⊕ Fin (n - k)) (l : Fin j) =>
              Sum.elim (fun a => (B₁ * M₁.map (Int.cast : ℤ → ℝ)) a l) (fun _ => 0) idx := by
          ext idx l
          simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.map_apply, M_lift,
            Matrix.of_apply]
          rw [← e.sum_comp (fun x =>
            B_up (e idx) x * ((Sum.elim (fun a => M₁ a l) (fun _ => (0 : ℤ)) (e.symm x) : ℤ) : ℝ))]
          simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          cases idx with
          | inl a => simp [B₁, Matrix.mul_apply]
          | inr a =>
            have hz : ∀ b : Fin k, B_up (e (Sum.inr a)) (e (Sum.inl b)) = 0 := fun b =>
              by simpa [B_up, e] using hQ_zero a b
            simp [hz]
        ext a b
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp only [Matrix.transpose_apply]
        rw [← e.sum_comp (fun x =>
          (B_up * M_lift.map (Int.cast : ℤ → ℝ)) x a * (B_up * M_lift.map (Int.cast : ℤ → ℝ)) x b)]
        have h1 : ∀ idx, (B_up * M_lift.map (Int.cast : ℤ → ℝ)) (e idx) a =
            ((B_up * M_lift.map (Int.cast : ℤ → ℝ)).submatrix e id) idx a := fun _ => rfl
        have h2 : ∀ idx, (B_up * M_lift.map (Int.cast : ℤ → ℝ)) (e idx) b =
            ((B_up * M_lift.map (Int.cast : ℤ → ℝ)).submatrix e id) idx b := fun _ => rfl
        simp only [h1, h2, hBM, Matrix.of_apply]
        simp [Fintype.sum_sum_type]
      rw [hGram]
    rw [← hsub_eq] at hM₁ ⊢
    exact hBup_stable.2 j hj1 (by omega) M_lift hM₁
  have hB₂_stable : IsStable (n - k) B₂ := by
    refine ⟨hB₂_abs_det, fun j hj1 hjnk M₂ hM₂ => ?_⟩
    let e_kj : Fin k ⊕ Fin j ≃ Fin (k + j) := finSumFinEquiv
    let M_lift : Matrix (Fin n) (Fin (k + j)) ℤ :=
      (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) 0 0 M₂).submatrix e.symm e_kj.symm
    have hsub_eq : subDetSq B_up M_lift = subDetSq B₂ M₂ := by
      let X : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin j) ℝ :=
        (B_up * M_lift.map (Int.cast : ℤ → ℝ)).submatrix e e_kj
      let Y : Matrix (Fin (n - k)) (Fin j) ℝ := B₂ * M₂.map (Int.cast : ℤ → ℝ)
      let W : Matrix (Fin k) (Fin j) ℝ := C * M₂.map (Int.cast : ℤ → ℝ)
      have hX_eq : X = Matrix.fromBlocks B₁ W 0 Y := by
        ext idx1 idx2
        simp only [X, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, M_lift]
        rw [← e.sum_comp (fun x => B_up (e idx1) x *
          ((Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) 0 0 M₂ (e.symm x)
            (e_kj.symm (e_kj idx2)) : ℤ) : ℝ))]
        simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
        cases idx1 with
        | inl a =>
          cases idx2 with
          | inl b =>
            simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
              Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
            rw [Finset.sum_eq_single b]
            · simp [B₁]
            · intro c _ hc; simp [Matrix.one_apply, hc]
            · intro h; exact (h (Finset.mem_univ _)).elim
          | inr b =>
            simp [W, C, Matrix.mul_apply]
        | inr a =>
          have hz : ∀ c : Fin k, B_up (e (Sum.inr a)) (e (Sum.inl c)) = 0 := fun c =>
            by simpa [B_up, e] using hQ_zero a c
          cases idx2 with
          | inl b => simp [hz]
          | inr b => simp [hz, Y, B₂, Matrix.mul_apply]
      -- Factor X = fromBlocks B₁ 0 0 Y * fromBlocks 1 (B₁⁻¹ * W) 0 1!
      let D : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin j) ℝ := Matrix.fromBlocks B₁ 0 0 Y
      let E : Matrix (Fin k ⊕ Fin j) (Fin k ⊕ Fin j) ℝ :=
        Matrix.fromBlocks 1 (B₁⁻¹ * W) 0 1
      have hDE : D * E = X := by
        rw [hX_eq]
        have hunit : IsUnit B₁.det := isUnit_iff_ne_zero.mpr hB₁_ne
        simp only [D, E, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
          Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B₁ hunit,
          Matrix.one_mul]
      have hE_det : E.det = 1 := by simp [E]
      have hGram_sub : ((B_up * M_lift.map (Int.cast : ℤ → ℝ))ᵀ *
          (B_up * M_lift.map (Int.cast : ℤ → ℝ))).submatrix e_kj e_kj = Xᵀ * X := by
        ext a b
        simp only [X, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact (e.sum_comp (fun x =>
          (B_up * M_lift.map (Int.cast : ℤ → ℝ)) x (e_kj a) *
          (B_up * M_lift.map (Int.cast : ℤ → ℝ)) x (e_kj b))).symm
      unfold subDetSq
      rw [← Matrix.det_submatrix_equiv_self e_kj, hGram_sub, ← hDE, Matrix.transpose_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, hE_det, one_mul, mul_one]
      have hDtD : Dᵀ * D = Matrix.fromBlocks (B₁ᵀ * B₁) 0 0 (Yᵀ * Y) := by
        simp [D, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      rw [hDtD, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul, Matrix.det_transpose, ← sq,
        hB₁_det_sq, one_mul]
    rw [← hsub_eq] at hM₂ ⊢
    exact hBup_stable.2 (k + j) (by omega) (by omega) M_lift hM₂
  -- 5. Compute theta B t = theta B_up t via shifted Poisson inequality and equality case!
  have hsplit_theta : ∀ t : ℝ, 0 < t →
      theta B t = ∑' z₂ : Fin (n - k) → ℤ,
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) *
          ∑' z₁ : Fin k → ℤ,
            Real.exp (-Real.pi * t *
              sqNorm (B₁.mulVec (fun i => (z₁ i : ℝ)) + C.mulVec (fun i => (z₂ i : ℝ)))) := by
    intro t ht
    rw [← theta_of_isOrthEquiv hBup_equiv t]
    exact theta_block_upper_split e hBup_stable.det_ne_zero B₁ hB₁_ne C B₂
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i j => by simpa [B_up, e] using hQ_zero i j) ht
  refine ⟨k, hk1, hkn, B₁, B₂, hB₁_stable, hB₂_stable, ?_, ?_⟩
  · -- Inequality: theta B t ≤ theta B₁ t * theta B₂ t
    intro t ht
    rw [hsplit_theta t ht]
    have hs2 : Summable (fun z₂ : Fin (n - k) → ℤ =>
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) * theta B₁ t) :=
      (summable_exp_theta hB₂_ne ht).mul_right (theta B₁ t)
    have hle_term : ∀ z₂ : Fin (n - k) → ℤ,
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) *
          (∑' z₁ : Fin k → ℤ,
            Real.exp (-Real.pi * t *
              sqNorm (B₁.mulVec (fun i => (z₁ i : ℝ)) + C.mulVec (fun i => (z₂ i : ℝ))))) ≤
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) * theta B₁ t :=
      fun z₂ => mul_le_mul_of_nonneg_left
        (theta_shifted_le_theta hB₁_ne (C.mulVec (fun i => (z₂ i : ℝ))) ht) (Real.exp_nonneg _)
    have hs1 : Summable (fun z₂ : Fin (n - k) → ℤ =>
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) *
          ∑' z₁ : Fin k → ℤ,
            Real.exp (-Real.pi * t *
              sqNorm (B₁.mulVec (fun i => (z₁ i : ℝ)) + C.mulVec (fun i => (z₂ i : ℝ))))) :=
      Summable.of_nonneg_of_le (fun z₂ => mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _))
        hle_term hs2
    calc
      _ ≤ ∑' z₂ : Fin (n - k) → ℤ,
            Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) * theta B₁ t :=
          hs1.tsum_le_tsum hle_term hs2
      _ = theta B₂ t * theta B₁ t := tsum_mul_right
      _ = theta B₁ t * theta B₂ t := mul_comm _ _
  · -- Equality characterization: theta B t = theta B₁ t * theta B₂ t → IsOrthEquiv B (blockDiag B₁ B₂)
    intro t ht hEq
    rw [hsplit_theta t ht] at hEq
    have hs2 : Summable (fun z₂ : Fin (n - k) → ℤ =>
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) * theta B₁ t) :=
      (summable_exp_theta hB₂_ne ht).mul_right (theta B₁ t)
    have hle_term : ∀ z₂ : Fin (n - k) → ℤ,
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) *
          (∑' z₁ : Fin k → ℤ,
            Real.exp (-Real.pi * t *
              sqNorm (B₁.mulVec (fun i => (z₁ i : ℝ)) + C.mulVec (fun i => (z₂ i : ℝ))))) ≤
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) * theta B₁ t :=
      fun z₂ => mul_le_mul_of_nonneg_left
        (theta_shifted_le_theta hB₁_ne (C.mulVec (fun i => (z₂ i : ℝ))) ht) (Real.exp_nonneg _)
    have hs1 : Summable (fun z₂ : Fin (n - k) → ℤ =>
        Real.exp (-Real.pi * t * sqNorm (B₂.mulVec (fun i => (z₂ i : ℝ)))) *
          ∑' z₁ : Fin k → ℤ,
            Real.exp (-Real.pi * t *
              sqNorm (B₁.mulVec (fun i => (z₁ i : ℝ)) + C.mulVec (fun i => (z₂ i : ℝ))))) :=
      Summable.of_nonneg_of_le (fun z₂ => mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _))
        hle_term hs2
    -- Every coset shift C *ᵥ z₂ must lie in B₁ ℤᵏ, otherwise strict inequality!
    have hshift_in_lat : ∀ j : Fin (n - k), ∃ a : Fin k → ℤ,
        C.mulVec (fun i => ((Pi.single j (1 : ℤ) : Fin (n - k) → ℤ) i : ℝ)) =
          B₁.mulVec (fun i => (a i : ℝ)) := by
      intro j
      by_contra hnot_in
      push Not at hnot_in
      have hlt_j :
          Real.exp (-Real.pi * t *
              sqNorm (B₂.mulVec (fun i => ((Pi.single j (1 : ℤ) : Fin (n - k) → ℤ) i : ℝ)))) *
            (∑' z₁ : Fin k → ℤ,
              Real.exp (-Real.pi * t *
                sqNorm (B₁.mulVec (fun i => (z₁ i : ℝ)) +
                  C.mulVec (fun i => ((Pi.single j (1 : ℤ) : Fin (n - k) → ℤ) i : ℝ))))) <
          Real.exp (-Real.pi * t *
              sqNorm (B₂.mulVec (fun i => ((Pi.single j (1 : ℤ) : Fin (n - k) → ℤ) i : ℝ)))) *
            theta B₁ t :=
        mul_lt_mul_of_pos_left (theta_shifted_lt_theta hB₁_ne hnot_in ht) (Real.exp_pos _)
      have hlt_sum := hs1.tsum_lt_tsum hle_term hlt_j hs2
      rw [tsum_mul_right] at hlt_sum
      change _ < theta B₂ t * theta B₁ t at hlt_sum
      linarith
    choose a ha using hshift_in_lat
    let A : Matrix (Fin k) (Fin (n - k)) ℤ := Matrix.of fun i j => a j i
    have hC_eq : C = B₁ * A.map (Int.cast : ℤ → ℝ) := by
      ext i j
      have hcol := congr_fun (ha j) i
      have h1 : C.mulVec (fun l => ((Pi.single j (1 : ℤ) : Fin (n - k) → ℤ) l : ℝ)) i = C i j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1] at hcol
      simpa [A, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol
    -- Right-multiply B_up by unimodular V = [1, -A; 0, 1] to kill C!
    let V : Matrix (Fin n) (Fin n) ℤ :=
      (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) (-A) 0 1).submatrix e.symm e.symm
    have hV_unit : IsUnit V.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, Matrix.det_one, mul_one]
      exact isUnit_one
    have hBup_V : B_up * V.map (Int.cast : ℤ → ℝ) = blockDiag (le_of_lt hkn) B₁ B₂ := by
      have hsub_mul : ∀ (X Y : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℝ),
          X.submatrix e.symm e.symm * Y.submatrix e.symm e.symm = (X * Y).submatrix e.symm e.symm := by
        intro X Y; ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact e.symm.sum_comp (fun x => X (e.symm i) x * Y x (e.symm j))
      have hBup_eq : B_up = (Matrix.fromBlocks B₁ C 0 B₂).submatrix e.symm e.symm := by
        rw [← hBup_sub]; ext i j; simp
      have hV_map : V.map (Int.cast : ℤ → ℝ) =
          (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) (-A.map (Int.cast : ℤ → ℝ)) 0 1).submatrix
            e.symm e.symm := by
        ext i j
        simp only [V, Matrix.map_apply, Matrix.submatrix_apply]
        rcases e.symm i with x | x <;> rcases e.symm j with y | y <;> simp [Matrix.one_apply]
      rw [hBup_eq, hV_map, hsub_mul, Matrix.fromBlocks_multiply, hC_eq]
      simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_zero, Matrix.zero_mul,
        neg_add_cancel, neg_zero, add_zero, zero_add]
      rfl
    have hEquiv_blk : IsOrthEquiv (blockDiag (le_of_lt hkn) B₁ B₂) B_up :=
      ⟨1, V, by simp, hV_unit, by rw [Matrix.one_mul, hBup_V]⟩
    exact isOrthEquiv_symm (isOrthEquiv_trans hEquiv_blk hBup_equiv)

/-! ### Section 4: Cauchy-Binet and Openness of Strict Stability Along 1D `SL_n(ℝ)` Curves -/

/-- Strictly increasing `k`-tuples in `Fin n`, indexing `k × k` minors. -/
abbrev StrictIdx (k n : ℕ) := {I : Fin k → Fin n // StrictMono I}

/-- Bijection between injective maps `Fin k → Fin n` and `StrictIdx k n × Perm (Fin k)`. -/
private noncomputable def injEquivStrictProdPerm (k n : ℕ) :
    {f : Fin k → Fin n // Function.Injective f} ≃ StrictIdx k n × Equiv.Perm (Fin k) where
  toFun f :=
    let s : Finset (Fin n) := Finset.univ.image f.1
    have hcard : s.card = k := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    let eEmb : Fin k ↪o Fin n := s.orderEmbOfFin hcard
    have hmem : ∀ i : Fin k, f.1 i ∈ Set.range eEmb := by
      intro i
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem f.1 (Finset.mem_univ i)
    let τ_fun : Fin k → Fin k := fun i => Classical.choose (hmem i)
    have hτ_spec : ∀ i : Fin k, eEmb (τ_fun i) = f.1 i := fun i => Classical.choose_spec (hmem i)
    have hτ_inj : Function.Injective τ_fun := by
      intro a b hab
      exact f.2 (by rw [← hτ_spec a, ← hτ_spec b, hab])
    (⟨eEmb, eEmb.strictMono⟩, Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj))
  invFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    have hcard : (Finset.univ.image f.1).card = k := by
      rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    have hmem : f.1 i ∈ Set.range ((Finset.univ.image f.1).orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem f.1 (Finset.mem_univ i)
    exact Classical.choose_spec (Set.mem_range.mp hmem)
  right_inv p := by
    rcases p with ⟨⟨I, hI⟩, τ⟩
    have hrange : Finset.univ.image (I ∘ τ) = Finset.univ.image I := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
    have hcard : (Finset.univ.image (I ∘ τ)).card = k := by
      rw [Finset.card_image_of_injective _ (hI.injective.comp τ.injective), Finset.card_fin]
    have hI_eq : ⇑((Finset.univ.image (I ∘ τ)).orderEmbOfFin hcard) = I := by
      have hr : Set.range ((Finset.univ.image (I ∘ τ)).orderEmbOfFin hcard) =
          Set.range (OrderEmbedding.ofStrictMono I hI) := by
        rw [Finset.range_orderEmbOfFin, hrange]
        ext x; simp
      exact congrArg DFunLike.coe (OrderEmbedding.eq_of_range_eq hr)
    refine Prod.ext (Subtype.ext (funext fun i => congr_fun hI_eq i)) (Equiv.ext fun i => ?_)
    apply hI.injective
    have hmem : (I ∘ τ) i ∈ Set.range ((Finset.univ.image (I ∘ τ)).orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem (I ∘ τ) (Finset.mem_univ i)
    have hspec := Classical.choose_spec (Set.mem_range.mp hmem)
    change I (Classical.choose (Set.mem_range.mp hmem)) = I (τ i)
    rw [← congr_fun hI_eq (Classical.choose (Set.mem_range.mp hmem))]
    exact hspec

/-- Cauchy-Binet formula for `(A * B).det` over any commutative ring `R`. -/
lemma det_mul_eq_sum_submatrix {R : Type*} [CommRing R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det = ∑ I : StrictIdx k n, (A.submatrix id I.1).det * (B.submatrix I.1 id).det := by
  -- Step 1: Expand (A * B).det as ∑ f : Fin k → Fin n, (A.submatrix id f).det * ∏ i, B (f i) i.
  have h1 : (A * B).det =
      ∑ f : Fin k → Fin n, (A.submatrix id f).det * ∏ i : Fin k, B (f i) i := by
    rw [Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (A * B) (σ i) i =
          ∑ f : Fin k → Fin n, ∏ i : Fin k, (A (σ i) (f i) * B (f i) i) := by
      intro σ
      simp only [Matrix.mul_apply]
      exact Fintype.prod_sum fun i j => A (σ i) j * B j i
    simp_rw [hprod, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib, smul_mul_assoc]
  rw [h1]
  -- Step 2: Drop non-injective f (since A.submatrix id f has two equal columns ⇒ det = 0).
  have h2 : (∑ f : Fin k → Fin n, (A.submatrix id f).det * ∏ i : Fin k, B (f i) i) =
      ∑ f : {f : Fin k → Fin n // Function.Injective f},
        (A.submatrix id f.1).det * ∏ i : Fin k, B (f.1 i) i := by
    let F : (Fin k → Fin n) → R := fun f => (A.submatrix id f).det * ∏ i : Fin k, B (f i) i
    change ∑ f : Fin k → Fin n, F f = ∑ f : {f : Fin k → Fin n // Function.Injective f}, F f.1
    symm
    rw [← Finset.sum_subtype (Finset.univ.filter (fun f : Fin k → Fin n => Function.Injective f))
      (fun x => by simp) F]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hdup : ∃ a b : Fin k, a ≠ b ∧ f a = f b := by
      by_contra hall
      push Not at hall
      exact hf fun a b hab => by_contra fun hne => hall a b hne hab
    obtain ⟨a, b, hab, hfab⟩ := hdup
    have hdet0 : (A.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hab fun i => by simp [hfab]
    simp [F, hdet0]
  rw [h2]
  -- Step 3: Reindex by injEquivStrictProdPerm k n : {f // Injective f} ≃ StrictIdx k n × Perm (Fin k).
  rw [← (injEquivStrictProdPerm k n).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Matrix.det_apply (B.submatrix I.1 id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsub_perm : (A.submatrix id (I.1 ∘ τ)).det =
      Equiv.Perm.sign τ • (A.submatrix id I.1).det := by
    have hcomp : A.submatrix id (I.1 ∘ τ) = (A.submatrix id I.1).submatrix id τ := by
      ext i j; rfl
    rw [hcomp, Matrix.det_permute', Units.smul_def, zsmul_eq_mul]
  change (A.submatrix id (I.1 ∘ τ)).det * ∏ i : Fin k, B (I.1 (τ i)) i =
    (A.submatrix id I.1).det * (Equiv.Perm.sign τ • ∏ i : Fin k, (B.submatrix I.1 id) (τ i) i)
  rw [hsub_perm, smul_mul_assoc, mul_smul_comm]
  rfl

/-- The `k`-th compound matrix `C_k(B)` of `k × k` minors of `B`. -/
def compound (k : ℕ) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (StrictIdx k n) (StrictIdx k n) ℝ :=
  Matrix.of fun I J => (B.submatrix I.1 J.1).det

lemma compound_mul (k : ℕ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    compound k (A * B) = compound k A * compound k B := by
  ext I J
  simp only [compound, Matrix.of_apply, Matrix.mul_apply]
  have hsub : (A * B).submatrix I.1 J.1 = A.submatrix I.1 id * B.submatrix id J.1 := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, det_mul_eq_sum_submatrix]
  rfl

lemma compound_one (k n : ℕ) :
    compound k (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext I J
  simp only [compound, Matrix.of_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix I.1 I.1 = 1 := by
      ext i j; simp [Matrix.one_apply, I.2.injective.eq_iff]
    rw [h1, Matrix.det_one, if_pos rfl]
  · rw [if_neg hIJ]
    -- Since I ≠ J and both are strictly increasing with same domain Fin k, some I i ∉ range J.
    have hex : ∃ i : Fin k, ∀ j : Fin k, I.1 i ≠ J.1 j := by
      by_contra hall
      push Not at hall
      have hrange : Set.range I.1 ⊆ Set.range J.1 := by
        rintro _ ⟨i, rfl⟩; obtain ⟨j, hj⟩ := hall i; exact ⟨j, hj.symm⟩
      have hcard_eq : (Finset.univ.image I.1).card = (Finset.univ.image J.1).card := by
        rw [Finset.card_image_of_injective _ I.2.injective,
          Finset.card_image_of_injective _ J.2.injective]
      have hsub_fin : Finset.univ.image I.1 ⊆ Finset.univ.image J.1 := by
        intro x hx
        have hx' : x ∈ Set.range I.1 := by simpa using hx
        have hy' : x ∈ Set.range J.1 := hrange hx'
        simpa using hy'
      have hfin_eq : Finset.univ.image I.1 = Finset.univ.image J.1 :=
        Finset.eq_of_subset_of_card_le hsub_fin (le_of_eq hcard_eq.symm)
      have hset_eq : Set.range (OrderEmbedding.ofStrictMono I.1 I.2) =
          Set.range (OrderEmbedding.ofStrictMono J.1 J.2) := by
        ext x; simpa using Finset.ext_iff.mp hfin_eq x
      have hEq : I = J := Subtype.ext (congrArg DFunLike.coe
        (OrderEmbedding.eq_of_range_eq hset_eq))
      exact hIJ hEq
    obtain ⟨i, hi⟩ := hex
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hi j]

lemma subDetSq_eq_sum_sq_compound {n k : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin k) ℤ) :
    subDetSq B M =
      ∑ I : StrictIdx k n,
        ((compound k B).mulVec (fun J : StrictIdx k n => ((M.submatrix J.1 id).det : ℝ)) I) ^ 2 := by
  unfold subDetSq
  rw [det_mul_eq_sum_submatrix]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hL : ((B * M.map (Int.cast : ℤ → ℝ))ᵀ.submatrix id I.1).det =
      ((B * M.map (Int.cast : ℤ → ℝ)).submatrix I.1 id).det := by
    rw [← Matrix.det_transpose]
    congr 1
  rw [hL, ← sq]
  congr 1
  have hsub : (B * M.map (Int.cast : ℤ → ℝ)).submatrix I.1 id =
      B.submatrix I.1 id * M.map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, det_mul_eq_sum_submatrix]
  simp only [Matrix.mulVec, dotProduct, compound, Matrix.of_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  have hmap : (M.map (Int.cast : ℤ → ℝ)).submatrix J.1 id =
      (M.submatrix J.1 id).map (Int.cast : ℤ → ℝ) := by ext i j; rfl
  rw [hmap]
  exact (RingHom.map_det (Int.castRingHom ℝ) (M.submatrix J.1 id)).symm

/-- Coercivity of any invertible matrix on any finite index type `α`. -/
private lemma exists_coercivity_fintype {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Matrix α α ℝ} (hQP : Q * P = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : α → ℝ, c * (∑ i : α, (x i) ^ 2) ≤ ∑ i : α, (P.mulVec x i) ^ 2 := by
  let C : ℝ := 1 + ∑ i : α, ∑ j : α, (Q i j) ^ 2
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ i : α, ∑ j : α, (Q i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun x => ?_⟩
  rw [inv_mul_le_iff₀ hC_pos]
  have hx : x = Q.mulVec (P.mulVec x) := by
    rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
  have hcoord : ∀ i : α, (x i) ^ 2 ≤ (∑ j : α, (Q i j) ^ 2) * (∑ j : α, (P.mulVec x j) ^ 2) := by
    intro i
    have hxi : x i = ∑ j : α, Q i j * P.mulVec x j := by
      conv_lhs => rw [hx]
      rfl
    rw [hxi]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Q i j) (fun j => P.mulVec x j)
  have hsum : (∑ i : α, (x i) ^ 2) ≤
      (∑ i : α, ∑ j : α, (Q i j) ^ 2) * (∑ j : α, (P.mulVec x j) ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hcoord i
  have hnn : 0 ≤ ∑ j : α, (P.mulVec x j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp only [C]
  nlinarith

/-- Uniform gap for a strictly stable lattice: `∃ δ > 1` such that every proper full-rank
sublattice of `B₀` has `subDetSq B₀ M ≥ δ`. -/
theorem exists_strictlyStable_gap {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : IsStrictlyStable n B₀) :
    ∃ δ : ℝ, 1 < δ ∧
      ∀ (k : ℕ), 1 ≤ k → k < n → ∀ (M : Matrix (Fin n) (Fin k) ℤ),
        subDetSq B₀ M ≠ 0 → δ ≤ subDetSq B₀ M := by
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  have hunit : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hB₀ne
  -- First, for each fixed k with 1 ≤ k < n, prove there exists δ_k > 1.
  have hgap_k : ∀ k : ℕ, 1 ≤ k → k < n →
      ∃ δ : ℝ, 1 < δ ∧ ∀ (M : Matrix (Fin n) (Fin k) ℤ), subDetSq B₀ M ≠ 0 → δ ≤ subDetSq B₀ M := by
    intro k hk1 hkn
    have hinv : compound k B₀⁻¹ * compound k B₀ = 1 := by
      rw [← compound_mul, Matrix.nonsing_inv_mul B₀ hunit, compound_one]
    obtain ⟨c, hc_pos, hc⟩ := exists_coercivity_fintype hinv
    let N : ℤ := ⌈Real.sqrt (2 / c)⌉ + 1
    let box : Finset (StrictIdx k n → ℤ) :=
      Fintype.piFinset fun _ : StrictIdx k n => Finset.Icc (-N) N
    let vals : Finset ℝ :=
      (box.image (fun v => ∑ I : StrictIdx k n,
        ((compound k B₀).mulVec (fun J => (v J : ℝ)) I) ^ 2)).filter (fun x => 1 < x)
    let S : Finset ℝ := insert 2 vals
    have hS_ne : S.Nonempty := ⟨2, Finset.mem_insert_self _ _⟩
    let δ : ℝ := S.min' hS_ne
    have hδ_gt : 1 < δ := by
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_vals
      · norm_num
      · exact (Finset.mem_filter.mp hx_vals).2
    refine ⟨δ, hδ_gt, fun M hM => ?_⟩
    by_cases hle2 : subDetSq B₀ M ≤ 2
    · let v : StrictIdx k n → ℤ := fun J => (M.submatrix J.1 id).det
      have hv_eq : subDetSq B₀ M =
          ∑ I : StrictIdx k n, ((compound k B₀).mulVec (fun J => (v J : ℝ)) I) ^ 2 :=
        subDetSq_eq_sum_sq_compound B₀ M
      have hv_mem : v ∈ box := by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
        intro J
        have hsq_sum : ∑ J' : StrictIdx k n, ((v J' : ℝ)) ^ 2 ≤ 2 / c := by
          rw [le_div_iff₀ hc_pos, mul_comm]
          exact (hc _).trans (by rw [← hv_eq]; exact hle2)
        have hcoord : ((v J : ℝ)) ^ 2 ≤ 2 / c :=
          (Finset.single_le_sum (f := fun J' : StrictIdx k n => ((v J' : ℝ)) ^ 2)
            (fun J' _ => sq_nonneg _) (Finset.mem_univ J)).trans hsq_sum
        have habs : |(v J : ℝ)| ≤ Real.sqrt (2 / c) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcoord
        have hint : |v J| ≤ ⌈Real.sqrt (2 / c)⌉ := by
          exact_mod_cast (habs.trans (Int.le_ceil _))
        have hb := abs_le.mp hint
        omega
      have hgt1 : 1 < subDetSq B₀ M := hB₀.2 k hk1 hkn M hM
      have hmem_S : subDetSq B₀ M ∈ S := by
        refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, hgt1⟩)
        exact Finset.mem_image.mpr ⟨v, hv_mem, hv_eq.symm⟩
      exact Finset.min'_le S _ hmem_S
    · push Not at hle2
      exact (Finset.min'_le S 2 (Finset.mem_insert_self _ _)).trans (le_of_lt hle2)
  -- Take the minimum of δ_k over all k ∈ Finset.Ico 1 n (and 2).
  let ks : Finset ℕ := Finset.Ico 1 n
  have hchoose : ∀ k : ℕ, ∃ δ : ℝ, 1 < δ ∧
      (1 ≤ k → k < n → ∀ (M : Matrix (Fin n) (Fin k) ℤ), subDetSq B₀ M ≠ 0 → δ ≤ subDetSq B₀ M) := by
    intro k
    by_cases hk : 1 ≤ k ∧ k < n
    · obtain ⟨δ, hδ, hM⟩ := hgap_k k hk.1 hk.2
      exact ⟨δ, hδ, fun _ _ => hM⟩
    · exact ⟨2, by norm_num, fun h1 h2 => (hk ⟨h1, h2⟩).elim⟩
  choose δk hδk_gt hδk_le using hchoose
  let S_all : Finset ℝ := insert 2 (ks.image δk)
  have hS_ne : S_all.Nonempty := ⟨2, Finset.mem_insert_self _ _⟩
  refine ⟨S_all.min' hS_ne, ?_, fun k hk1 hkn M hM => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · norm_num
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact hδk_gt k
  · have hmem : δk k ∈ S_all :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem δk (Finset.mem_Ico.mpr ⟨hk1, hkn⟩))
    exact (Finset.min'_le S_all _ hmem).trans (hδk_le k hk1 hkn M hM)

/-- Perturbation lower bound: if `∑ i, ∑ j, ((P - 1) i j)² ≤ η²` (`0 ≤ η`), then
`(1 - 2 * η) * ∑ i, (x i)² ≤ ∑ i, (P *ᵥ x i)²`. -/
private lemma mulVec_sq_ge_of_near_one {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hP : ∑ i : α, ∑ j : α, ((P - 1) i j) ^ 2 ≤ η ^ 2) (x : α → ℝ) :
    (1 - 2 * η) * (∑ i : α, (x i) ^ 2) ≤ ∑ i : α, (P.mulVec x i) ^ 2 := by
  let E : Matrix α α ℝ := P - 1
  have hPx : ∀ i : α, P.mulVec x i = x i + E.mulVec x i := by
    intro i
    have h1 : P = 1 + E := by simp [E]
    conv_lhs => rw [h1, Matrix.add_mulVec, Matrix.one_mulVec]
    rfl
  have hEx_sq : (∑ i : α, (E.mulVec x i) ^ 2) ≤ η ^ 2 * (∑ i : α, (x i) ^ 2) := by
    have hcoord : ∀ i : α, (E.mulVec x i) ^ 2 ≤ (∑ j : α, (E i j) ^ 2) * (∑ j : α, (x j) ^ 2) := by
      intro i
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => E i j) x
    calc
      ∑ i : α, (E.mulVec x i) ^ 2
          ≤ ∑ i : α, (∑ j : α, (E i j) ^ 2) * (∑ j : α, (x j) ^ 2) :=
            Finset.sum_le_sum fun i _ => hcoord i
      _ = (∑ i : α, ∑ j : α, (E i j) ^ 2) * (∑ j : α, (x j) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ η ^ 2 * (∑ j : α, (x j) ^ 2) :=
            mul_le_mul_of_nonneg_right hP (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcs : (∑ i : α, x i * E.mulVec x i) ^ 2 ≤
      (∑ i : α, (x i) ^ 2) * (∑ i : α, (E.mulVec x i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (E.mulVec x)
  have hdot_le : |∑ i : α, x i * E.mulVec x i| ≤ η * (∑ i : α, (x i) ^ 2) := by
    have hnn : 0 ≤ ∑ i : α, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (∑ i : α, x i * E.mulVec x i) ^ 2 ≤ (η * (∑ i : α, (x i) ^ 2)) ^ 2 := by
      calc
        (∑ i : α, x i * E.mulVec x i) ^ 2
            ≤ (∑ i : α, (x i) ^ 2) * (η ^ 2 * (∑ i : α, (x i) ^ 2)) :=
              hcs.trans (mul_le_mul_of_nonneg_left hEx_sq hnn)
        _ = (η * (∑ i : α, (x i) ^ 2)) ^ 2 := by ring
    rw [← sq_abs] at hsq
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (mul_nonneg hη hnn)] at h1
  have hexpand : ∑ i : α, (P.mulVec x i) ^ 2 =
      (∑ i : α, (x i) ^ 2) + 2 * (∑ i : α, x i * E.mulVec x i) + ∑ i : α, (E.mulVec x i) ^ 2 := by
    simp_rw [hPx, add_sq, Finset.sum_add_distrib]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexpand]
  have hneg := (abs_le.mp hdot_le).1
  have hEx_nn : 0 ≤ ∑ i : α, (E.mulVec x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private lemma continuous_sum_fintype {α β : Type*} [TopologicalSpace α] [Fintype β] [DecidableEq β]
    {f : β → α → ℝ} (hf : ∀ b, Continuous (f b)) :
    Continuous (fun a => ∑ b : β, f b a) := by
  refine Finset.induction_on (Finset.univ : Finset β)
    (by simpa using (continuous_const : Continuous fun _ : α => (0 : ℝ)))
    (fun b s hb ih => ?_)
  simp_rw [Finset.sum_insert hb]
  exact (hf b).add ih

/-- Openness of `IsStrictlyStable` along any continuous 1-parameter `SL_n(ℝ)` curve
`A : ℝ → Matrix (Fin n) (Fin n) ℝ` with `A 0 = 1` and `∀ s, (A s).det = 1`. -/
theorem strictlyStable_open_curves {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hB₀ : IsStrictlyStable n B₀)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA_cont : Continuous A)
    (hA0 : A 0 = 1) (hAdet : ∀ s : ℝ, (A s).det = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε → IsStrictlyStable n (A s * B₀) := by
  obtain ⟨δ, hδ_gt, hδ_le⟩ := exists_strictlyStable_gap hB₀
  let η : ℝ := (δ - 1) / (4 * δ)
  have hη_pos : 0 < η := by
    dsimp only [η]; exact div_pos (by linarith) (by linarith)
  -- For each k < n, s ↦ ∑ I, ∑ J, ((compound k (A s) - 1) I J)² is continuous and 0 at s = 0.
  have hcont_k : ∀ k : ℕ, Continuous (fun s : ℝ =>
      ∑ I : StrictIdx k n, ∑ J : StrictIdx k n, ((compound k (A s) - 1) I J) ^ 2) := by
    intro k
    have hcomp_cont : Continuous (fun s : ℝ => compound k (A s)) :=
      continuous_pi fun I => continuous_pi fun J => by
        simp only [compound, Matrix.of_apply, Matrix.det_apply]
        have h_entry : ∀ i j, Continuous (fun s : ℝ => A s (I.1 i) (J.1 j)) := fun i j =>
          (continuous_apply (J.1 j)).comp ((continuous_apply (I.1 i)).comp hA_cont)
        fun_prop
    have hent : ∀ I J : StrictIdx k n,
        Continuous (fun s : ℝ => ((compound k (A s) - 1) I J) ^ 2) := fun I J => by
      have h1 : Continuous (fun s : ℝ => compound k (A s) I J - (1 : Matrix (StrictIdx k n) (StrictIdx k n) ℝ) I J) :=
        ((continuous_apply J).comp ((continuous_apply I).comp hcomp_cont)).sub continuous_const
      exact h1.pow 2
    exact continuous_sum_fintype fun I => continuous_sum_fintype fun J => hent I J
  have heps_k : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, |s| < ε →
      ∑ I : StrictIdx k n, ∑ J : StrictIdx k n, ((compound k (A s) - 1) I J) ^ 2 ≤ η ^ 2 := by
    intro k
    have h0 : (∑ I : StrictIdx k n, ∑ J : StrictIdx k n, ((compound k (A 0) - 1) I J) ^ 2) = 0 := by
      rw [hA0, compound_one, sub_self]
      simp
    have hlim : Filter.Tendsto (fun s : ℝ =>
        ∑ I : StrictIdx k n, ∑ J : StrictIdx k n, ((compound k (A s) - 1) I J) ^ 2)
        (𝓝 0) (𝓝 0) := by
      have hc : Filter.Tendsto (fun s : ℝ =>
          ∑ I : StrictIdx k n, ∑ J : StrictIdx k n, ((compound k (A s) - 1) I J) ^ 2)
          (𝓝 0) (𝓝 (∑ I : StrictIdx k n, ∑ J : StrictIdx k n, ((compound k (A 0) - 1) I J) ^ 2)) :=
        (hcont_k k).continuousAt
      rwa [h0] at hc
    rw [Metric.tendsto_nhds_nhds] at hlim
    obtain ⟨ε, hε_pos, hε⟩ := hlim (η ^ 2) (sq_pos_of_pos hη_pos)
    refine ⟨ε, hε_pos, fun s hs => ?_⟩
    have hdist := hε (by simpa [Real.dist_eq] using hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hdist
    exact le_of_lt hdist
  choose εk hεk_pos hεk using heps_k
  let S_eps : Finset ℝ := insert 1 ((Finset.Ico 1 n).image εk)
  have hS_ne : S_eps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let ε : ℝ := S_eps.min' hS_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact zero_lt_one
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact hεk_pos k
  refine ⟨ε, hε_pos, fun s hs => ?_⟩
  refine ⟨by rw [Matrix.det_mul, abs_mul, hAdet s, abs_one, one_mul, hB₀.1], fun k hk1 hkn M hM => ?_⟩
  have hs_k : |s| < εk k :=
    lt_of_lt_of_le hs (Finset.min'_le S_eps _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem εk (Finset.mem_Ico.mpr ⟨hk1, hkn⟩))))
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  have hAsB₀ne : (A s * B₀).det ≠ 0 := by rw [Matrix.det_mul, hAdet s, one_mul]; exact hB₀ne
  have hM_B₀ : subDetSq B₀ M ≠ 0 := by
    rw [subDetSq_ne_zero_iff_injective hB₀ne]
    exact (subDetSq_ne_zero_iff_injective hAsB₀ne M).mp hM
  have hge_δ : δ ≤ subDetSq B₀ M := hδ_le k hk1 hkn M hM_B₀
  -- Relate subDetSq (A s * B₀) M to subDetSq B₀ M via compound k (A s).
  let v : StrictIdx k n → ℝ := fun J => ((M.submatrix J.1 id).det : ℝ)
  let x : StrictIdx k n → ℝ := (compound k B₀).mulVec v
  have hsub_As : subDetSq (A s * B₀) M = ∑ I : StrictIdx k n, ((compound k (A s)).mulVec x I) ^ 2 := by
    rw [subDetSq_eq_sum_sq_compound, compound_mul]
    simp only [x, Matrix.mulVec_mulVec]
    rfl
  have hsub_B₀ : subDetSq B₀ M = ∑ I : StrictIdx k n, (x I) ^ 2 := subDetSq_eq_sum_sq_compound B₀ M
  have hpert := mulVec_sq_ge_of_near_one hη_pos.le (hεk k s hs_k) x
  rw [← hsub_As, ← hsub_B₀] at hpert
  have h1m : 1 - 2 * η = (δ + 1) / (2 * δ) := by
    dsimp only [η]; field_simp [show (δ : ℝ) ≠ 0 by linarith]; ring
  rw [h1m] at hpert
  have hpos_fac : 0 < (δ + 1) / (2 * δ) := div_pos (by linarith) (by linarith)
  have h1 : (δ + 1) / (2 * δ) * δ = (δ + 1) / 2 := by
    field_simp [show (δ : ℝ) ≠ 0 by linarith]
  have h2 : (δ + 1) / 2 ≤ subDetSq (A s * B₀) M := by
    calc
      (δ + 1) / 2 = (δ + 1) / (2 * δ) * δ := h1.symm
      _ ≤ (δ + 1) / (2 * δ) * subDetSq B₀ M := mul_le_mul_of_nonneg_left hge_δ hpos_fac.le
      _ ≤ subDetSq (A s * B₀) M := hpert
  linarith

/-! ### Section 5: First- and Second-Derivative Variational Tests -/

/-- 1D calculus lemma: at a local maximum `0` of a twice-differentiable function `F`,
`F'(0) = 0` and `F''(0) ≤ 0`. -/
private lemma localMax_deriv_zero_and_second_deriv_nonpos
    {F F' : ℝ → ℝ} {F'' δ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ s : ℝ, |s| < δ → F s ≤ F 0)
    (hF' : ∀ s : ℝ, |s| < δ → HasDerivAt F (F' s) s)
    (hF'' : HasDerivAt F' F'' 0) :
    F' 0 = 0 ∧ F'' ≤ 0 := by
  have hloc : IsLocalMax F 0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    exact hmax s (by simpa [Real.dist_eq] using hs)
  have h0 : F' 0 = 0 := hloc.hasDerivAt_eq_zero (hF' 0 (by simpa using hδ))
  refine ⟨h0, ?_⟩
  by_contra hpos
  push Not at hpos
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hF'')
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < slope F' 0 s :=
    hslope.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη_pos, hη⟩ := hev
  let a : ℝ := min (δ / 2) (η / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ) (half_pos hη_pos)
  have ha_lt_δ : a < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ha_lt_η : a < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hcont : ContinuousOn F (Set.Icc 0 a) := fun x hx =>
    (hF' x (by rw [abs_of_nonneg hx.1]; exact lt_of_le_of_lt hx.2 ha_lt_δ)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo 0 a, HasDerivAt F (F' x) x := fun x hx =>
    hF' x (by rw [abs_of_pos hx.1]; exact lt_trans hx.2 ha_lt_δ)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' ha_pos hcont hdiff
  have hc_pos : 0 < F' c := by
    have h1 : 0 < slope F' 0 c := hη (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      exact lt_trans hc_mem.2 ha_lt_η) (ne_of_gt hc_mem.1)
    rw [slope_def_field, h0, sub_zero, sub_zero, div_pos_iff_of_pos_right hc_mem.1] at h1
    exact h1
  have hFa_gt : F 0 < F a := by
    have h1 : 0 < (F a - F 0) / (a - 0) := by rwa [← hc_eq]
    rw [sub_zero, div_pos_iff_of_pos_right ha_pos] at h1
    linarith
  have hFa_le : F a ≤ F 0 := hmax a (by rw [abs_of_pos ha_pos]; exact ha_lt_δ)
  linarith

/-- Elementary decay bounds `r * exp(-a * r) ≤ (2/a) * exp(-(a/2) * r)` and
`r^2 * exp(-a * r) ≤ (16/a^2) * exp(-(a/2) * r)` for `r ≥ 0, a > 0`. -/
private lemma mul_exp_le_exp_half {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    r * Real.exp (-a * r) ≤ (2 / a) * Real.exp (-(a / 2) * r) := by
  have h1 : (a / 2) * r ≤ Real.exp ((a / 2) * r) := by
    linarith [Real.add_one_le_exp ((a / 2) * r)]
  have h2 : Real.exp (-(a / 2) * r) = Real.exp ((a / 2) * r) * Real.exp (-a * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have h3 : r ≤ (2 / a) * Real.exp ((a / 2) * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)

private lemma sq_mul_exp_le_exp_half {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    r ^ 2 * Real.exp (-a * r) ≤ (16 / a ^ 2) * Real.exp (-(a / 2) * r) := by
  have h1 : (a / 4) * r ≤ Real.exp ((a / 4) * r) := by
    linarith [Real.add_one_le_exp ((a / 4) * r)]
  have hsq : ((a / 4) * r) ^ 2 ≤ Real.exp ((a / 2) * r) := by
    have hnn : 0 ≤ (a / 4) * r := by positivity
    calc
      ((a / 4) * r) ^ 2 ≤ (Real.exp ((a / 4) * r)) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = Real.exp ((a / 2) * r) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(a / 2) * r) = Real.exp ((a / 2) * r) * Real.exp (-a * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have h3 : r ^ 2 ≤ (16 / a ^ 2) * Real.exp ((a / 2) * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
    have : (a / 4) ^ 2 * r ^ 2 ≤ Real.exp ((a / 2) * r) := by rwa [← mul_pow]
    linarith
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)

/-- General term-by-term first and second derivative test for a smooth 1-parameter family
of quadratic forms `q z s` with `q z 0 = sqNorm (B₀ *ᵥ z)`. -/
private lemma theta_curve_deriv_tests {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.det ≠ 0)
    {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (q q' q'' : (Fin n → ℤ) → ℝ → ℝ)
    (hq0 : ∀ z, q z 0 = sqNorm (B₀.mulVec (fun i => (z i : ℝ))))
    (hq' : ∀ z s, |s| < δ → HasDerivAt (q z) (q' z s) s)
    (hq'' : ∀ z s, |s| < δ → HasDerivAt (q' z) (q'' z s) s)
    (hcoerc : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z s, |s| < δ → c₀ * sqNorm (fun i => (z i : ℝ)) ≤ q z s)
    (hb1 : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z s, |s| < δ → |q' z s| ≤ C₁ * sqNorm (fun i => (z i : ℝ)))
    (hb2 : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ z s, |s| < δ → |q'' z s| ≤ C₂ * sqNorm (fun i => (z i : ℝ)))
    (hmax : ∀ s : ℝ, |s| < δ →
      (∑' z : Fin n → ℤ, Real.exp (-Real.pi * t * q z s)) ≤ theta B₀ t) :
    Summable (fun z : Fin n → ℤ =>
      q' z 0 * Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) ∧
    Summable (fun z : Fin n → ℤ =>
      ((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) ∧
    (∑' z : Fin n → ℤ,
      q' z 0 * Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) = 0 ∧
    (∑' z : Fin n → ℤ,
      ((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) ≤ 0 := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hcoerc
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := hb1
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := hb2
  let S : Set ℝ := Set.Ioo (-δ) δ
  have hS_open : IsOpen S := isOpen_Ioo
  have hS_pre : IsPreconnected S := isPreconnected_Ioo
  have h0_mem : (0 : ℝ) ∈ S := ⟨by linarith, hδ⟩
  have hmem_abs : ∀ {s : ℝ}, s ∈ S → |s| < δ := fun hs => abs_lt.mpr hs
  let f : (Fin n → ℤ) → ℝ → ℝ := fun z s => Real.exp (-Real.pi * t * q z s)
  let f' : (Fin n → ℤ) → ℝ → ℝ := fun z s => (-Real.pi * t * q' z s) * Real.exp (-Real.pi * t * q z s)
  let f'' : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
    ((Real.pi * t * q' z s) ^ 2 - Real.pi * t * q'' z s) * Real.exp (-Real.pi * t * q z s)
  have hf_deriv : ∀ z s, s ∈ S → HasDerivAt (f z) (f' z s) s := by
    intro z s hs
    have h1 : HasDerivAt (fun x => -Real.pi * t * q z x) (-Real.pi * t * q' z s) s :=
      (hq' z s (hmem_abs hs)).const_mul (-Real.pi * t)
    simpa [f, f', mul_comm] using h1.exp
  have hf'_deriv : ∀ z s, s ∈ S → HasDerivAt (f' z) (f'' z s) s := by
    intro z s hs
    have h1 : HasDerivAt (fun x => -Real.pi * t * q' z x) (-Real.pi * t * q'' z s) s :=
      (hq'' z s (hmem_abs hs)).const_mul (-Real.pi * t)
    have h2 : HasDerivAt (f z) (f' z s) s := hf_deriv z s hs
    have hmul := h1.mul h2
    convert hmul using 1
    dsimp only [f, f', f'']
    ring
  -- Summable dominating bounds u₁, u₂ on S.
  let a : ℝ := Real.pi * t * c₀
  have ha_pos : 0 < a := by positivity
  let u₁ : (Fin n → ℤ) → ℝ := fun z =>
    (Real.pi * t * C₁ * (2 / a)) * Real.exp (-(a / 2) * sqNorm (fun i => (z i : ℝ)))
  let u₂ : (Fin n → ℤ) → ℝ := fun z =>
    ((Real.pi * t * C₁) ^ 2 * (16 / a ^ 2) + Real.pi * t * C₂ * (2 / a)) *
      Real.exp (-(a / 2) * sqNorm (fun i => (z i : ℝ)))
  have hu₁ : Summable u₁ :=
    (summable_exp_neg_mul_sqNorm_int (half_pos ha_pos)).mul_left _
  have hu₂ : Summable u₂ :=
    (summable_exp_neg_mul_sqNorm_int (half_pos ha_pos)).mul_left _
  have hexp_le : ∀ z s, s ∈ S →
      Real.exp (-Real.pi * t * q z s) ≤ Real.exp (-a * sqNorm (fun i => (z i : ℝ))) := by
    intro z s hs
    apply Real.exp_le_exp.mpr
    have h1 := hc₀ z s (hmem_abs hs)
    have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
    dsimp only [a]
    nlinarith
  have hbound₁ : ∀ z s, s ∈ S → ‖f' z s‖ ≤ u₁ z := by
    intro z s hs
    dsimp only [f', u₁]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    have hq1 := hC₁ z s (hmem_abs hs)
    have hex := hexp_le z s hs
    have hdec := mul_exp_le_exp_half (sqNorm_nonneg (fun i => (z i : ℝ))) ha_pos
    have hpt : 0 ≤ Real.pi * t := by positivity
    calc
      Real.pi * t * |q' z s| * Real.exp (-Real.pi * t * q z s)
          ≤ Real.pi * t * (C₁ * sqNorm (fun i => (z i : ℝ))) *
              Real.exp (-a * sqNorm (fun i => (z i : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq1 hpt) hex (Real.exp_nonneg _)
              (mul_nonneg hpt (mul_nonneg hC₁_nn (sqNorm_nonneg _)))
      _ = Real.pi * t * C₁ * (sqNorm (fun i => (z i : ℝ)) *
              Real.exp (-a * sqNorm (fun i => (z i : ℝ)))) := by ring
      _ ≤ Real.pi * t * C₁ * ((2 / a) * Real.exp (-(a / 2) * sqNorm (fun i => (z i : ℝ)))) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = _ := by ring
  have hbound₂ : ∀ z s, s ∈ S → ‖f'' z s‖ ≤ u₂ z := by
    intro z s hs
    dsimp only [f'', u₂]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htri : |(Real.pi * t * q' z s) ^ 2 - Real.pi * t * q'' z s| ≤
        (Real.pi * t * C₁) ^ 2 * (sqNorm (fun i => (z i : ℝ))) ^ 2 +
        Real.pi * t * C₂ * sqNorm (fun i => (z i : ℝ)) := by
      have h1 : |(Real.pi * t * q' z s) ^ 2 - Real.pi * t * q'' z s| ≤
          |(Real.pi * t * q' z s) ^ 2| + |Real.pi * t * q'' z s| := abs_sub _ _
      have h2 : |(Real.pi * t * q' z s) ^ 2| ≤ (Real.pi * t * C₁) ^ 2 * (sqNorm (fun i => (z i : ℝ))) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (q' z s)]
        have hq1 := hC₁ z s (hmem_abs hs)
        have hsq : |q' z s| ^ 2 ≤ (C₁ * sqNorm (fun i => (z i : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hq1 2
        calc
          (Real.pi * t) ^ 2 * |q' z s| ^ 2 ≤ (Real.pi * t) ^ 2 * (C₁ * sqNorm (fun i => (z i : ℝ))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = (Real.pi * t * C₁) ^ 2 * (sqNorm (fun i => (z i : ℝ))) ^ 2 := by ring
      have h3 : |Real.pi * t * q'' z s| ≤ Real.pi * t * C₂ * sqNorm (fun i => (z i : ℝ)) := by
        rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos ht)]
        have hq2 := hC₂ z s (hmem_abs hs)
        calc
          Real.pi * t * |q'' z s| ≤ Real.pi * t * (C₂ * sqNorm (fun i => (z i : ℝ))) :=
            mul_le_mul_of_nonneg_left hq2 (by positivity)
          _ = Real.pi * t * C₂ * sqNorm (fun i => (z i : ℝ)) := by ring
      linarith
    have hex := hexp_le z s hs
    have hdec1 := mul_exp_le_exp_half (sqNorm_nonneg (fun i => (z i : ℝ))) ha_pos
    have hdec2 := sq_mul_exp_le_exp_half (sqNorm_nonneg (fun i => (z i : ℝ))) ha_pos
    calc
      |(Real.pi * t * q' z s) ^ 2 - Real.pi * t * q'' z s| * Real.exp (-Real.pi * t * q z s)
          ≤ ((Real.pi * t * C₁) ^ 2 * (sqNorm (fun i => (z i : ℝ))) ^ 2 +
              Real.pi * t * C₂ * sqNorm (fun i => (z i : ℝ))) *
              Real.exp (-a * sqNorm (fun i => (z i : ℝ))) :=
            mul_le_mul htri hex (Real.exp_nonneg _)
              (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
                (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) hC₂_nn) (sqNorm_nonneg _)))
      _ = (Real.pi * t * C₁) ^ 2 * ((sqNorm (fun i => (z i : ℝ))) ^ 2 *
              Real.exp (-a * sqNorm (fun i => (z i : ℝ)))) +
          Real.pi * t * C₂ * (sqNorm (fun i => (z i : ℝ)) *
              Real.exp (-a * sqNorm (fun i => (z i : ℝ)))) := by ring
      _ ≤ (Real.pi * t * C₁) ^ 2 * ((16 / a ^ 2) * Real.exp (-(a / 2) * sqNorm (fun i => (z i : ℝ)))) +
          Real.pi * t * C₂ * ((2 / a) * Real.exp (-(a / 2) * sqNorm (fun i => (z i : ℝ)))) :=
            add_le_add (mul_le_mul_of_nonneg_left hdec2 (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hdec1 (by positivity))
      _ = _ := by ring
  have hsum_f0 : Summable (fun z => f z 0) := by
    refine (summable_exp_theta hB₀ ht).congr fun z => ?_
    simp [f, hq0 z]
  have hsum_f'0 : Summable (fun z => f' z 0) :=
    Summable.of_norm_bounded hu₁ fun z => hbound₁ z 0 h0_mem
  have hsum_f''0 : Summable (fun z => f'' z 0) :=
    Summable.of_norm_bounded hu₂ fun z => hbound₂ z 0 h0_mem
  -- Differentiate F and F' term by term on S!
  have hF_deriv : ∀ s : ℝ, |s| < δ →
      HasDerivAt (fun x => ∑' z : Fin n → ℤ, f z x) (∑' z : Fin n → ℤ, f' z s) s := by
    intro s hs
    exact hasDerivAt_tsum_of_isPreconnected hu₁ hS_open hS_pre hf_deriv hbound₁ h0_mem hsum_f0
      (abs_lt.mp hs)
  have hF'_deriv :
      HasDerivAt (fun x => ∑' z : Fin n → ℤ, f' z x) (∑' z : Fin n → ℤ, f'' z 0) 0 :=
    hasDerivAt_tsum_of_isPreconnected hu₂ hS_open hS_pre hf'_deriv hbound₂ h0_mem hsum_f'0 h0_mem
  have hF0_eq : (∑' z : Fin n → ℤ, f z 0) = theta B₀ t := by
    unfold theta; refine tsum_congr fun z => ?_; simp [f, hq0 z]
  have htest := localMax_deriv_zero_and_second_deriv_nonpos hδ
    (fun s hs => by rw [hF0_eq]; exact hmax s hs) hF_deriv hF'_deriv
  -- Extract the exact summability and sign statements!
  have hsum_q' : Summable (fun z : Fin n → ℤ =>
      q' z 0 * Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
    have hpt_ne : -Real.pi * t ≠ 0 := by
      have : 0 < Real.pi * t := mul_pos Real.pi_pos ht; linarith
    refine (hsum_f'0.mul_left ((-Real.pi * t)⁻¹)).congr fun z => ?_
    dsimp only [f']
    rw [hq0 z]
    field_simp [hpt_ne]
  have hsum_q'' : Summable (fun z : Fin n → ℤ =>
      ((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
    refine hsum_f''0.congr fun z => ?_
    simp [f'', hq0 z]
  have hfirst_zero : (∑' z : Fin n → ℤ,
      q' z 0 * Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) = 0 := by
    have h1 : (∑' z : Fin n → ℤ, f' z 0) =
        (-Real.pi * t) * ∑' z : Fin n → ℤ,
          q' z 0 * Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun z => ?_
      simp only [f', hq0 z, mul_assoc]
    rw [h1] at htest
    have hpt_ne : -Real.pi * t ≠ 0 := by
      have : 0 < Real.pi * t := mul_pos Real.pi_pos ht; linarith
    exact (mul_eq_zero.mp htest.1).resolve_left hpt_ne
  have hsecond_le : (∑' z : Fin n → ℤ,
      ((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) ≤ 0 := by
    have h1 : (∑' z : Fin n → ℤ, f'' z 0) =
        ∑' z : Fin n → ℤ, ((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
          Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) := by
      refine tsum_congr fun z => ?_; simp [f'', hq0 z]
    rw [← h1]
    exact htest.2
  exact ⟨hsum_q', hsum_q'', hfirst_zero, hsecond_le⟩

/-! #### Curve 1: Isotropic Laplacian via `diagCurve` and `shearCurve` -/

/-- Diagonal `SL_n(ℝ)` curve `D_{ij}(s)` scaling coordinate `i` by `e^s` and `j` by `e^{-s}`. -/
noncomputable def diagCurve {n : ℕ} (i j : Fin n) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k => if k = i then Real.exp s else if k = j then Real.exp (-s) else 1

/-- Shear `SL_n(ℝ)` curve `S_{ij}(s) = I + s E_{ij}` for `i ≠ j`. -/
def shearCurve {n : ℕ} (i j : Fin n) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + s • Matrix.of (fun a b => if a = i ∧ b = j then (1 : ℝ) else 0)

private lemma diagCurve_det {n : ℕ} {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    (diagCurve i j s).det = 1 := by
  unfold diagCurve
  rw [Matrix.det_diagonal]
  have h1 : (∏ k : Fin n, if k = i then Real.exp s else if k = j then Real.exp (-s) else 1) =
      Real.exp s * Real.exp (-s) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp [hij.symm]
    · intro k hk hkj
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [hki, hkj]
    · intro hj
      exfalso; apply hj; exact Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma shearCurve_det {n : ℕ} {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    (shearCurve i j s).det = 1 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun k _ => ?_
    simp only [shearCurve, Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hne : ¬ (k = i ∧ k = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
    simp [hne]
  · intro σ _ hσ
    have hex : ∃ k : Fin n, k ≠ j ∧ σ k ≠ k := by
      by_contra hall
      push Not at hall
      apply hσ
      apply Equiv.ext
      intro k
      by_cases hkj : k = j
      · subst k
        by_contra hne
        have h1 := hall (σ j) hne
        exact hne (σ.injective h1)
      · exact hall k hkj
    obtain ⟨k, hkj, hσk⟩ := hex
    have hzero : shearCurve i j s (σ k) k = 0 := by
      simp [shearCurve, hσk, hkj]
    have hprod0 : ∏ a : Fin n, shearCurve i j s (σ a) a = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hzero
    simp [hprod0]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Isotropic Laplacian inequality at a strictly stable local maximizer `B₀` (`2 ≤ n`, `t > 0`):
`∑_z (π t ‖B₀ z‖²) (π t ‖B₀ z‖² - (n + 2) / 2) exp(-π t ‖B₀ z‖²) ≤ 0`. -/
theorem laplacian_le_zero_of_strictlyStable_max {n : ℕ} (hn : 2 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t : ℝ} (ht : 0 < t)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t) :
    Summable (fun z : Fin n → ℤ =>
      (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) *
        (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - ((n : ℝ) + 2) / 2) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) ∧
    (∑' z : Fin n → ℤ,
      (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) *
        (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - ((n : ℝ) + 2) / 2) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) ≤ 0 := by
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  obtain ⟨cB, hcB_pos, hcB⟩ := exists_sqNorm_le_mul_sqNorm_mulVec hB₀ne
  -- Upper bound on sqNorm (B₀ *ᵥ x) ≤ CB * sqNorm x.
  let CB : ℝ := ∑ i : Fin n, ∑ j : Fin n, (B₀ i j) ^ 2
  have hCB_nn : 0 ≤ CB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_upper : ∀ x : Fin n → ℝ, sqNorm (B₀.mulVec x) ≤ CB * sqNorm x := by
    intro x
    rw [sqNorm_eq_sum_sq, sqNorm_eq_sum_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B₀ i j) x
  -- 1. Diagonal curve D_{ij} test for every i ≠ j.
  have hdiag : ∀ i j : Fin n, i ≠ j →
      Summable (fun z : Fin n → ℤ =>
        let v := B₀.mulVec (fun l => (z l : ℝ))
        ((Real.pi * t) ^ 2 * (v i ^ 2 - v j ^ 2) ^ 2 - Real.pi * t * (v i ^ 2 + v j ^ 2)) *
          Real.exp (-Real.pi * t * sqNorm v)) ∧
      (∑' z : Fin n → ℤ,
        let v := B₀.mulVec (fun l => (z l : ℝ))
        ((Real.pi * t) ^ 2 * (v i ^ 2 - v j ^ 2) ^ 2 - Real.pi * t * (v i ^ 2 + v j ^ 2)) *
          Real.exp (-Real.pi * t * sqNorm v)) ≤ 0 := by
    intro i j hij
    have hcont : Continuous (diagCurve i j) :=
      continuous_pi fun a => continuous_pi fun b => by
        simp only [diagCurve, Matrix.diagonal_apply]
        split_ifs <;> fun_prop
    have h0 : diagCurve i j 0 = 1 := by
      ext a b; simp [diagCurve, Matrix.diagonal_apply, Matrix.one_apply]
    obtain ⟨ε, hε_pos, hε⟩ := strictlyStable_open_curves hB₀ hcont h0 (diagCurve_det hij)
    let δ : ℝ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε_pos zero_lt_one
    let q : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
      let v := B₀.mulVec (fun l => (z l : ℝ))
      sqNorm v + (Real.exp (2 * s) - 1) * v i ^ 2 + (Real.exp (-2 * s) - 1) * v j ^ 2
    let q' : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
      let v := B₀.mulVec (fun l => (z l : ℝ))
      2 * Real.exp (2 * s) * v i ^ 2 - 2 * Real.exp (-2 * s) * v j ^ 2
    let q'' : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
      let v := B₀.mulVec (fun l => (z l : ℝ))
      4 * Real.exp (2 * s) * v i ^ 2 + 4 * Real.exp (-2 * s) * v j ^ 2
    have hq_eq : ∀ z s, q z s = sqNorm ((diagCurve i j s * B₀).mulVec (fun l => (z l : ℝ))) := by
      intro z s
      rw [← Matrix.mulVec_mulVec]
      set v := B₀.mulVec (fun l => (z l : ℝ))
      have hcoord : ∀ k : Fin n, ((diagCurve i j s).mulVec v k) ^ 2 =
          v k ^ 2 + (if k = i then (Real.exp (2 * s) - 1) * v i ^ 2 else 0) +
            (if k = j then (Real.exp (-2 * s) - 1) * v j ^ 2 else 0) := by
        intro k
        simp only [diagCurve, Matrix.mulVec_diagonal]
        by_cases hki : k = i
        · subst hki; simp [hij, mul_pow, ← Real.exp_nat_mul]; ring
        · by_cases hkj : k = j
          · subst hkj; simp [hij.symm, mul_pow, ← Real.exp_nat_mul]; ring
          · simp [hki, hkj]
      conv_rhs => rw [sqNorm_eq_sum_sq]
      simp_rw [hcoord]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← sqNorm_eq_sum_sq]
    have htest := theta_curve_deriv_tests hB₀ne ht hδ_pos q q' q''
      (fun z => by dsimp only [q]; simp)
      (fun z s _ => by
        have hd1 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 : ℝ)).exp
        have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (-2 * Real.exp (-2 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
        have htot := ((hasDerivAt_const s (sqNorm (B₀.mulVec (fun l => (z l : ℝ))))).add
          ((hd1.sub_const 1).mul_const ((B₀.mulVec (fun l => (z l : ℝ)) i) ^ 2))).add
          ((hd2.sub_const 1).mul_const ((B₀.mulVec (fun l => (z l : ℝ)) j) ^ 2))
        convert htot using 1
        dsimp only [q']; ring)
      (fun z s _ => by
        have hd1 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 : ℝ)).exp
        have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (-2 * Real.exp (-2 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
        have htot := ((hd1.const_mul 2).mul_const ((B₀.mulVec (fun l => (z l : ℝ)) i) ^ 2)).sub
          ((hd2.const_mul 2).mul_const ((B₀.mulVec (fun l => (z l : ℝ)) j) ^ 2))
        convert htot using 1
        dsimp only [q'']; ring)
      ⟨Real.exp (-2) * cB, by positivity, fun z s hs => by
        have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
        have hsb := abs_le.mp hs1
        rw [hq_eq z s, ← Matrix.mulVec_mulVec]
        set v := B₀.mulVec (fun l => (z l : ℝ))
        have hlb : Real.exp (-2) * sqNorm v ≤ sqNorm ((diagCurve i j s).mulVec v) := by
          rw [sqNorm_eq_sum_sq, sqNorm_eq_sum_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [diagCurve, Matrix.mulVec_diagonal]
          split_ifs
          · rw [mul_pow, ← Real.exp_nat_mul]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by push_cast; linarith)) (sq_nonneg _)
          · rw [mul_pow, ← Real.exp_nat_mul]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by push_cast; linarith)) (sq_nonneg _)
          · rw [one_mul]
            have h1 : Real.exp (-2) ≤ 1 := by
              rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
            exact mul_le_of_le_one_left (sq_nonneg _) h1
        have hc := hcB (fun l => (z l : ℝ))
        calc
          Real.exp (-2) * cB * sqNorm (fun l => (z l : ℝ))
              = Real.exp (-2) * (cB * sqNorm (fun l => (z l : ℝ))) := by ring
          _ ≤ Real.exp (-2) * sqNorm v := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)
          _ ≤ sqNorm ((diagCurve i j s).mulVec v) := hlb⟩
      ⟨4 * Real.exp 2 * CB, by positivity, fun z s hs => by
        have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
        have hsb := abs_le.mp hs1
        dsimp only [q']
        set v := B₀.mulVec (fun l => (z l : ℝ))
        have hvi : v i ^ 2 ≤ sqNorm v := by
          rw [sqNorm_eq_sum_sq]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ i)
        have hvj : v j ^ 2 ≤ sqNorm v := by
          rw [sqNorm_eq_sum_sq]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
        have he1 : Real.exp (2 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-2 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        have h1 : |2 * Real.exp (2 * s) * v i ^ 2 - 2 * Real.exp (-2 * s) * v j ^ 2| ≤
            2 * Real.exp (2 * s) * v i ^ 2 + 2 * Real.exp (-2 * s) * v j ^ 2 := by
          calc
            _ ≤ |2 * Real.exp (2 * s) * v i ^ 2| + |2 * Real.exp (-2 * s) * v j ^ 2| := abs_sub _ _
            _ = 2 * Real.exp (2 * s) * v i ^ 2 + 2 * Real.exp (-2 * s) * v j ^ 2 := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have h2 : 2 * Real.exp (2 * s) * v i ^ 2 + 2 * Real.exp (-2 * s) * v j ^ 2 ≤
            4 * Real.exp 2 * sqNorm v := by
          have ha := mul_le_mul he1 hvi (sq_nonneg _) (Real.exp_nonneg _)
          have hb := mul_le_mul he2 hvj (sq_nonneg _) (Real.exp_nonneg _)
          linarith
        exact (h1.trans h2).trans (by
          have := hB_upper (fun l => (z l : ℝ))
          nlinarith [Real.exp_pos 2])⟩
      ⟨8 * Real.exp 2 * CB, by positivity, fun z s hs => by
        have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
        have hsb := abs_le.mp hs1
        dsimp only [q'']
        set v := B₀.mulVec (fun l => (z l : ℝ))
        have hvi : v i ^ 2 ≤ sqNorm v := by
          rw [sqNorm_eq_sum_sq]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ i)
        have hvj : v j ^ 2 ≤ sqNorm v := by
          rw [sqNorm_eq_sum_sq]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
        have he1 : Real.exp (2 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-2 * s) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
        rw [abs_of_nonneg (by positivity)]
        have ha := mul_le_mul he1 hvi (sq_nonneg _) (Real.exp_nonneg _)
        have hb := mul_le_mul he2 hvj (sq_nonneg _) (Real.exp_nonneg _)
        have hu := hB_upper (fun l => (z l : ℝ))
        nlinarith [Real.exp_pos 2]⟩
      (fun s hs => by
        have hst := hε s (lt_of_lt_of_le hs (min_le_left _ _))
        have hle := hmax (diagCurve i j s * B₀) hst.isStable
        conv at hle => lhs; unfold theta
        simpa only [hq_eq] using hle)
    have hfactor : ∀ z : Fin n → ℤ,
        let v := B₀.mulVec (fun l => (z l : ℝ))
        ((Real.pi * t) ^ 2 * (v i ^ 2 - v j ^ 2) ^ 2 - Real.pi * t * (v i ^ 2 + v j ^ 2)) *
          Real.exp (-Real.pi * t * sqNorm v) =
        (1 / 4) * (((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
          Real.exp (-Real.pi * t * sqNorm v)) := by
      intro z; simp only [q', q'', mul_zero, Real.exp_zero, mul_one]; ring
    refine ⟨(htest.2.1.mul_left (1 / 4)).congr fun z => (hfactor z).symm, ?_⟩
    simp_rw [hfactor, tsum_mul_left]
    linarith [htest.2.2.2]
  -- 2. Shear curve S_{ij} test for every i ≠ j.
  have hshear : ∀ i j : Fin n, i ≠ j →
      Summable (fun z : Fin n → ℤ =>
        let v := B₀.mulVec (fun l => (z l : ℝ))
        (2 * (Real.pi * t) ^ 2 * v i ^ 2 * v j ^ 2 - Real.pi * t * v j ^ 2) *
          Real.exp (-Real.pi * t * sqNorm v)) ∧
      (∑' z : Fin n → ℤ,
        let v := B₀.mulVec (fun l => (z l : ℝ))
        (2 * (Real.pi * t) ^ 2 * v i ^ 2 * v j ^ 2 - Real.pi * t * v j ^ 2) *
          Real.exp (-Real.pi * t * sqNorm v)) ≤ 0 := by
    intro i j hij
    have hcont : Continuous (shearCurve i j) :=
      continuous_pi fun a => continuous_pi fun b => by
        simp only [shearCurve, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        fun_prop
    have h0 : shearCurve i j 0 = 1 := by simp [shearCurve]
    obtain ⟨ε, hε_pos, hε⟩ := strictlyStable_open_curves hB₀ hcont h0 (shearCurve_det hij)
    let δ : ℝ := min ε (1 / 2)
    have hδ_pos : 0 < δ := lt_min hε_pos (by norm_num)
    let q : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
      let v := B₀.mulVec (fun l => (z l : ℝ))
      sqNorm v + 2 * s * v i * v j + s ^ 2 * v j ^ 2
    let q' : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
      let v := B₀.mulVec (fun l => (z l : ℝ))
      2 * v i * v j + 2 * s * v j ^ 2
    let q'' : (Fin n → ℤ) → ℝ → ℝ := fun z _ =>
      let v := B₀.mulVec (fun l => (z l : ℝ))
      2 * v j ^ 2
    have hq_eq : ∀ z s, q z s = sqNorm ((shearCurve i j s * B₀).mulVec (fun l => (z l : ℝ))) := by
      intro z s
      rw [← Matrix.mulVec_mulVec]
      set v := B₀.mulVec (fun l => (z l : ℝ))
      have hmv : ∀ k : Fin n, (shearCurve i j s).mulVec v k =
          v k + if k = i then s * v j else 0 := by
        intro k
        unfold shearCurve
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.of_apply]
        congr 1
        by_cases hki : k = i
        · subst hki
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp [hki]
      conv_rhs => rw [sqNorm_eq_sum_sq]
      have hcoord : ∀ k : Fin n, ((shearCurve i j s).mulVec v k) ^ 2 =
          v k ^ 2 + if k = i then 2 * s * v i * v j + s ^ 2 * v j ^ 2 else 0 := by
        intro k
        rw [hmv k]
        by_cases hki : k = i
        · subst hki; simp; ring
        · simp [hki]
      simp_rw [hcoord]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← sqNorm_eq_sum_sq]
      dsimp only [q]; ring
    have htest := theta_curve_deriv_tests hB₀ne ht hδ_pos q q' q''
      (fun z => by dsimp only [q]; simp)
      (fun z s _ => by
        have h1 : HasDerivAt (fun x : ℝ => 2 * x * B₀.mulVec (fun l => (z l : ℝ)) i *
            B₀.mulVec (fun l => (z l : ℝ)) j)
            (2 * B₀.mulVec (fun l => (z l : ℝ)) i * B₀.mulVec (fun l => (z l : ℝ)) j) s := by
          simpa using (((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const _).mul_const _
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 * (B₀.mulVec (fun l => (z l : ℝ)) j) ^ 2)
            (2 * s * (B₀.mulVec (fun l => (z l : ℝ)) j) ^ 2) s := by
          simpa using ((hasDerivAt_pow 2 s).mul_const _)
        have htot := ((hasDerivAt_const s (sqNorm (B₀.mulVec (fun l => (z l : ℝ))))).add h1).add h2
        convert htot using 1
        dsimp only [q']; ring)
      (fun z s _ => by
        have h2 : HasDerivAt (fun x : ℝ => 2 * x * (B₀.mulVec (fun l => (z l : ℝ)) j) ^ 2)
            (2 * (B₀.mulVec (fun l => (z l : ℝ)) j) ^ 2) s := by
          simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const _
        have htot := (hasDerivAt_const s (2 * B₀.mulVec (fun l => (z l : ℝ)) i *
          B₀.mulVec (fun l => (z l : ℝ)) j)).add h2
        convert htot using 1
        dsimp only [q'']; ring)
      ⟨(1 / 2) * cB, by positivity, fun z s hs => by
        have hs1 : |s| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
        dsimp only [q]
        set v := B₀.mulVec (fun l => (z l : ℝ))
        have hvi_vj : v i ^ 2 + v j ^ 2 ≤ sqNorm v := by
          rw [sqNorm_eq_sum_sq]
          have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin n => v l ^ 2)
            hsub (fun l _ _ => sq_nonneg (v l))
          rwa [Finset.sum_pair hij] at hsum
        have habs : |2 * s * v i * v j| ≤ (1 / 2) * (v i ^ 2 + v j ^ 2) := by
          have h1 : |2 * s * v i * v j| = |s| * (2 * |v i| * |v j|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
          have h2 : 2 * |v i| * |v j| ≤ v i ^ 2 + v j ^ 2 := by
            nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
          rw [h1]
          exact (mul_le_mul_of_nonneg_right hs1 (by positivity)).trans
            (mul_le_mul_of_nonneg_left h2 (by norm_num))
        have hneg := (abs_le.mp habs).1
        have hlb : (1 / 2) * sqNorm v ≤ sqNorm v + 2 * s * v i * v j + s ^ 2 * v j ^ 2 := by
          nlinarith [sq_nonneg (s * v j)]
        have hc := hcB (fun l => (z l : ℝ))
        nlinarith⟩
      ⟨2 * CB, by positivity, fun z s hs => by
        have hs1 : |s| ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
        dsimp only [q']
        set v := B₀.mulVec (fun l => (z l : ℝ))
        have hvi_vj : v i ^ 2 + v j ^ 2 ≤ sqNorm v := by
          rw [sqNorm_eq_sum_sq]
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin n => v l ^ 2)
            (Finset.subset_univ ({i, j} : Finset (Fin n))) (fun l _ _ => sq_nonneg (v l))
          rwa [Finset.sum_pair hij] at hsum
        have h1 : |2 * v i * v j + 2 * s * v j ^ 2| ≤ |2 * v i * v j| + |2 * s * v j ^ 2| :=
          abs_add_le _ _
        have h2 : |2 * v i * v j| ≤ v i ^ 2 + v j ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
        have h3 : |2 * s * v j ^ 2| ≤ v j ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg (v j))]
          nlinarith [sq_nonneg (v j)]
        have hu := hB_upper (fun l => (z l : ℝ))
        nlinarith [sq_nonneg (v i), sq_nonneg (v j)]⟩
      ⟨2 * CB, by positivity, fun z _ _ => by
        dsimp only [q'']
        set v := B₀.mulVec (fun l => (z l : ℝ))
        rw [abs_of_nonneg (by positivity)]
        have hvj : v j ^ 2 ≤ sqNorm v := by
          rw [sqNorm_eq_sum_sq]; exact Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
        have hu := hB_upper (fun l => (z l : ℝ))
        linarith⟩
      (fun s hs => by
        have hst := hε s (lt_of_lt_of_le hs (min_le_left _ _))
        have hle := hmax (shearCurve i j s * B₀) hst.isStable
        conv at hle => lhs; unfold theta
        simpa only [hq_eq] using hle)
    have hfactor : ∀ z : Fin n → ℤ,
        let v := B₀.mulVec (fun l => (z l : ℝ))
        (2 * (Real.pi * t) ^ 2 * v i ^ 2 * v j ^ 2 - Real.pi * t * v j ^ 2) *
          Real.exp (-Real.pi * t * sqNorm v) =
        (1 / 2) * (((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
          Real.exp (-Real.pi * t * sqNorm v)) := by
      intro z; simp only [q', q'']; ring
    refine ⟨(htest.2.1.mul_left (1 / 2)).congr fun z => (hfactor z).symm, ?_⟩
    simp_rw [hfactor, tsum_mul_left]
    linarith [htest.2.2.2]
  -- 3. Sum D_{ij} + n * S_{ij} over all ordered pairs i ≠ j!
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let term : (Fin n × Fin n) → (Fin n → ℤ) → ℝ := fun p z =>
    let v := B₀.mulVec (fun l => (z l : ℝ))
    (((Real.pi * t) ^ 2 * (v p.1 ^ 2 - v p.2 ^ 2) ^ 2 - Real.pi * t * (v p.1 ^ 2 + v p.2 ^ 2)) +
      (n : ℝ) * (2 * (Real.pi * t) ^ 2 * v p.1 ^ 2 * v p.2 ^ 2 - Real.pi * t * v p.2 ^ 2)) *
      Real.exp (-Real.pi * t * sqNorm v)
  have hterm_sum : ∀ p ∈ pairs, Summable (term p) ∧ (∑' z : Fin n → ℤ, term p z) ≤ 0 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨hd_s, hd_le⟩ := hdiag p.1 p.2 hne
    obtain ⟨hs_s, hs_le⟩ := hshear p.1 p.2 hne
    have heq : ∀ z, term p z =
        (((Real.pi * t) ^ 2 * (B₀.mulVec (fun l => (z l : ℝ)) p.1 ^ 2 - B₀.mulVec (fun l => (z l : ℝ)) p.2 ^ 2) ^ 2 -
          Real.pi * t * (B₀.mulVec (fun l => (z l : ℝ)) p.1 ^ 2 + B₀.mulVec (fun l => (z l : ℝ)) p.2 ^ 2)) *
          Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun l => (z l : ℝ))))) +
        (n : ℝ) * ((2 * (Real.pi * t) ^ 2 * B₀.mulVec (fun l => (z l : ℝ)) p.1 ^ 2 * B₀.mulVec (fun l => (z l : ℝ)) p.2 ^ 2 -
          Real.pi * t * B₀.mulVec (fun l => (z l : ℝ)) p.2 ^ 2) *
          Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun l => (z l : ℝ))))) := fun z => by
      dsimp only [term]; ring
    refine ⟨(hd_s.add (hs_s.mul_left (n : ℝ))).congr fun z => (heq z).symm, ?_⟩
    simp_rw [heq]
    rw [hd_s.tsum_add (hs_s.mul_left (n : ℝ)), tsum_mul_left]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  -- Pure algebraic identity for any vector v : Fin n → ℝ.
  have halg : ∀ v : Fin n → ℝ,
      (∑ p ∈ pairs,
        (((Real.pi * t) ^ 2 * (v p.1 ^ 2 - v p.2 ^ 2) ^ 2 - Real.pi * t * (v p.1 ^ 2 + v p.2 ^ 2)) +
          (n : ℝ) * (2 * (Real.pi * t) ^ 2 * v p.1 ^ 2 * v p.2 ^ 2 - Real.pi * t * v p.2 ^ 2))) =
      2 * ((n : ℝ) - 1) * ((Real.pi * t * sqNorm v) * (Real.pi * t * sqNorm v - ((n : ℝ) + 2) / 2)) := by
    intro v
    have hsplit : ∀ f : Fin n → Fin n → ℝ,
        (∑ p ∈ pairs, f p.1 p.2) = (∑ i : Fin n, ∑ j : Fin n, f i j) - ∑ i : Fin n, f i i := by
      intro f
      have hpart : (∑ p : Fin n × Fin n, f p.1 p.2) =
          (∑ p ∈ pairs, f p.1 p.2) + ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p.1 p.2 := by
        rw [← Finset.sum_union]
        · congr 1; ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
            pairs, true_and, true_iff]; exact ne_or_eq p.1 p.2
        · rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1 h2
      have hdiag_sum : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2), f p.1 p.2) =
          ∑ i : Fin n, f i i := by
        refine Finset.sum_nbij (fun p => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro p₁ hp₁ p₂ hp₂ h12
          have e1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
          have e2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h12 (by rw [← e1, ← e2]; exact h12)
        · intro i _
          exact ⟨(i, i), by simp, rfl⟩
        · intro p hp
          have e : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          rw [e]
      rw [Fintype.sum_prod_type] at hpart
      linarith
    rw [hsplit (fun a b =>
      ((Real.pi * t) ^ 2 * (v a ^ 2 - v b ^ 2) ^ 2 - Real.pi * t * (v a ^ 2 + v b ^ 2)) +
      (n : ℝ) * (2 * (Real.pi * t) ^ 2 * v a ^ 2 * v b ^ 2 - Real.pi * t * v b ^ 2))]
    have hdiag0 : (∑ i : Fin n,
        (((Real.pi * t) ^ 2 * (v i ^ 2 - v i ^ 2) ^ 2 - Real.pi * t * (v i ^ 2 + v i ^ 2)) +
          (n : ℝ) * (2 * (Real.pi * t) ^ 2 * v i ^ 2 * v i ^ 2 - Real.pi * t * v i ^ 2))) =
        2 * (n : ℝ) * (Real.pi * t) ^ 2 * (∑ i : Fin n, v i ^ 4) -
        ((n : ℝ) + 2) * Real.pi * t * sqNorm v := by
      have h1 : ∀ i : Fin n,
          (((Real.pi * t) ^ 2 * (v i ^ 2 - v i ^ 2) ^ 2 - Real.pi * t * (v i ^ 2 + v i ^ 2)) +
            (n : ℝ) * (2 * (Real.pi * t) ^ 2 * v i ^ 2 * v i ^ 2 - Real.pi * t * v i ^ 2)) =
          2 * (n : ℝ) * (Real.pi * t) ^ 2 * v i ^ 4 - ((n : ℝ) + 2) * Real.pi * t * v i ^ 2 := by
        intro i; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sqNorm_eq_sum_sq]
    have hfull : (∑ i : Fin n, ∑ j : Fin n,
        (((Real.pi * t) ^ 2 * (v i ^ 2 - v j ^ 2) ^ 2 - Real.pi * t * (v i ^ 2 + v j ^ 2)) +
          (n : ℝ) * (2 * (Real.pi * t) ^ 2 * v i ^ 2 * v j ^ 2 - Real.pi * t * v j ^ 2))) =
        2 * (n : ℝ) * (Real.pi * t) ^ 2 * (∑ i : Fin n, v i ^ 4) +
        2 * ((n : ℝ) - 1) * (Real.pi * t) ^ 2 * (sqNorm v) ^ 2 -
        (n : ℝ) * ((n : ℝ) + 2) * Real.pi * t * sqNorm v := by
      have h1 : ∀ i j : Fin n,
          (((Real.pi * t) ^ 2 * (v i ^ 2 - v j ^ 2) ^ 2 - Real.pi * t * (v i ^ 2 + v j ^ 2)) +
            (n : ℝ) * (2 * (Real.pi * t) ^ 2 * v i ^ 2 * v j ^ 2 - Real.pi * t * v j ^ 2)) =
          (Real.pi * t) ^ 2 * (v i ^ 4 + v j ^ 4) +
          2 * ((n : ℝ) - 1) * (Real.pi * t) ^ 2 * (v i ^ 2 * v j ^ 2) -
          Real.pi * t * v i ^ 2 - ((n : ℝ) + 1) * Real.pi * t * v j ^ 2 := by
        intro i j; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum4 : (∑ i : Fin n, ∑ j : Fin n, (v i ^ 4 + v j ^ 4)) =
          2 * (n : ℝ) * ∑ i : Fin n, v i ^ 4 := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hsum2 : (∑ x : Fin n, (n : ℝ) * v x ^ 2) = (n : ℝ) * sqNorm v := by
        rw [← Finset.mul_sum, ← sqNorm_eq_sum_sq]
      rw [hsum4, hsum2, ← sqNorm_eq_sum_sq, ← Finset.sum_mul, ← sqNorm_eq_sum_sq]
      ring
    rw [hfull, hdiag0]
    ring
  have hsum_all : Summable (fun z : Fin n → ℤ => ∑ p ∈ pairs, term p z) :=
    summable_sum fun p hp => (hterm_sum p hp).1
  have htsum_le : (∑' z : Fin n → ℤ, ∑ p ∈ pairs, term p z) ≤ 0 := by
    rw [Summable.tsum_finsetSum (f := term) fun p hp => (hterm_sum p hp).1]
    exact Finset.sum_nonpos fun p hp => (hterm_sum p hp).2
  have hpos_fac : 0 < 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hrew : ∀ z : Fin n → ℤ,
      (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) *
        (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - ((n : ℝ) + 2) / 2) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) =
      (2 * ((n : ℝ) - 1))⁻¹ * (∑ p ∈ pairs, term p z) := by
    intro z
    dsimp only [term]
    rw [← Finset.sum_mul, halg (B₀.mulVec (fun i => (z i : ℝ)))]
    field_simp [hn1_ne]
  refine ⟨(hsum_all.mul_left (2 * ((n : ℝ) - 1))⁻¹).congr fun z => (hrew z).symm, ?_⟩
  simp_rw [hrew, tsum_mul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos_fac.le) htsum_le

/-- ERSD shortest-vector upper bound at a strictly stable maximizer:
`L² ≤ (n + 2) / (2 π t)`. -/
theorem ersd_Lsq_le_of_strictlyStable_max {n : ℕ} (hn : 2 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t L : ℝ} (ht : 0 < t)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t)
    (hL : ∀ z : Fin n → ℤ, z ≠ 0 → L ^ 2 ≤ sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) :
    L ^ 2 ≤ ((n : ℝ) + 2) / (2 * Real.pi * t) := by
  obtain ⟨hsum, hle⟩ := laplacian_le_zero_of_strictlyStable_max hn hB₀ ht hmax
  by_contra hgt
  push Not at hgt
  have hpi_t : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have hL_gt : ((n : ℝ) + 2) / 2 < Real.pi * t * L ^ 2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * t)] at hgt
    linarith
  let e₀ : Fin n → ℤ := Pi.single ⟨0, by omega⟩ 1
  have he₀_ne : e₀ ≠ 0 := fun h => by have := congr_fun h ⟨0, by omega⟩; simp [e₀] at this
  have hterm_nn : ∀ z : Fin n → ℤ, 0 ≤
      (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) *
        (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - ((n : ℝ) + 2) / 2) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      have hz0 : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
      rw [hz0, Matrix.mulVec_zero, sqNorm, dot_zero_left]; simp
    · have h1 : L ^ 2 ≤ sqNorm (B₀.mulVec (fun i => (z i : ℝ))) := hL z hz
      have h2 : ((n : ℝ) + 2) / 2 < Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hpi_t.le]
      exact mul_nonneg (mul_nonneg (mul_nonneg hpi_t.le (sqNorm_nonneg _)) (by linarith)) (Real.exp_nonneg _)
  have he₀_pos : 0 <
      (Real.pi * t * sqNorm (B₀.mulVec (fun i => (e₀ i : ℝ)))) *
        (Real.pi * t * sqNorm (B₀.mulVec (fun i => (e₀ i : ℝ))) - ((n : ℝ) + 2) / 2) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (e₀ i : ℝ)))) := by
    have h1 : L ^ 2 ≤ sqNorm (B₀.mulVec (fun i => (e₀ i : ℝ))) := hL e₀ he₀_ne
    have h2 : ((n : ℝ) + 2) / 2 < Real.pi * t * sqNorm (B₀.mulVec (fun i => (e₀ i : ℝ))) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hpi_t.le]
    have h3 : 0 < Real.pi * t * sqNorm (B₀.mulVec (fun i => (e₀ i : ℝ))) := by
      have : (0 : ℝ) < ((n : ℝ) + 2) / 2 := by positivity
      linarith
    exact mul_pos (mul_pos h3 (by linarith)) (Real.exp_pos _)
  have htsum_pos : 0 < ∑' z : Fin n → ℤ,
      (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) *
        (Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - ((n : ℝ) + 2) / 2) *
        Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) :=
    lt_of_lt_of_le he₀_pos (hsum.le_tsum e₀ fun z _ => hterm_nn z)
  linarith

/-- ERSD temperature upper bound at a strictly stable maximizer: `t ≤ (n + 2) / (2 π)`. -/
theorem ersd_t_le_of_strictlyStable_max {n : ℕ} (hn : 2 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t : ℝ} (ht : 0 < t)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t) :
    t ≤ ((n : ℝ) + 2) / (2 * Real.pi) := by
  have h1 := ersd_Lsq_le_of_strictlyStable_max hn hB₀ ht hmax (L := 1)
    (fun z hz => by simpa using sqNorm_ge_one_of_isStable hB₀.isStable hz)
  rw [one_pow, le_div_iff₀ (by positivity : 0 < 2 * Real.pi * t)] at h1
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
  linarith

/-! #### Curve 2: Axisymmetric Shortest-Vector Curve, Exact Eutaxy, and Directional Hessian -/

/-- Explicit 1-parameter `SL_n(ℝ)` axisymmetric scaling curve along a unit vector `e`:
acts as `exp(((n - 1) / n) * s)` on `ℝ e` and `exp(-(1 / n) * s)` on `e^⊥`. -/
noncomputable def axisCurve {n : ℕ} (e : Fin n → ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Real.exp (-s / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
    (Real.exp (((n : ℝ) - 1) / (n : ℝ) * s) - Real.exp (-s / (n : ℝ))) •
      Matrix.of (fun i j => e i * e j)

lemma axisCurve_zero {n : ℕ} (e : Fin n → ℝ) : axisCurve e 0 = 1 := by
  simp [axisCurve]

lemma axisCurve_continuous {n : ℕ} (e : Fin n → ℝ) : Continuous (axisCurve e) :=
  continuous_pi fun i => continuous_pi fun j => by
    simp only [axisCurve, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    fun_prop

lemma axisCurve_det {n : ℕ} (hn : 1 ≤ n) {e : Fin n → ℝ} (he : sqNorm e = 1) (s : ℝ) :
    (axisCurve e s).det = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨Q, hQ_orth, hQ_e⟩ := exists_orth_mulVec_eq_smul_single i₀ e
  rw [he, Real.sqrt_one, one_smul] at hQ_e
  have hQ_conj : Q * axisCurve e s * Qᵀ =
      Matrix.diagonal fun k =>
        if k = i₀ then Real.exp (((n : ℝ) - 1) / (n : ℝ) * s) else Real.exp (-s / (n : ℝ)) := by
    have houter : Q * Matrix.of (fun i j => e i * e j) * Qᵀ =
        Matrix.of fun i j => (Q.mulVec e i) * (Q.mulVec e j) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp only [axisCurve, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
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
  have hdet_conj : (Q * axisCurve e s * Qᵀ).det = (axisCurve e s).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm Q.det, mul_assoc, ← sq,
      orth_det_sq hQ_orth, mul_one]
  rw [← hdet_conj, hQ_conj, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), if_pos rfl]
  have hrest : (∏ x ∈ Finset.univ.erase i₀,
      if x = i₀ then Real.exp (((n : ℝ) - 1) / (n : ℝ) * s) else Real.exp (-s / (n : ℝ))) =
      Real.exp (-s / (n : ℝ)) ^ (n - 1) := by
    have hcongr : ∀ x ∈ Finset.univ.erase i₀,
        (if x = i₀ then Real.exp (((n : ℝ) - 1) / (n : ℝ) * s) else Real.exp (-s / (n : ℝ))) =
        Real.exp (-s / (n : ℝ)) := fun x hx => by
      have hne : x ≠ i₀ := (Finset.mem_erase.mp hx).1
      simp [hne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  rw [hrest, ← Real.exp_nat_mul, ← Real.exp_add]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn
  rw [hcast]
  have hzero : ((n : ℝ) - 1) / (n : ℝ) * s + ((n : ℝ) - 1) * (-s / (n : ℝ)) = 0 := by
    field_simp [hn_ne]; ring
  rw [hzero, Real.exp_zero]

lemma sqNorm_axisCurve_mulVec {n : ℕ} {e : Fin n → ℝ} (he : sqNorm e = 1) (s : ℝ)
    (v : Fin n → ℝ) :
    sqNorm ((axisCurve e s).mulVec v) =
      Real.exp (2 * (((n : ℝ) - 1) / (n : ℝ)) * s) * (dot v e) ^ 2 +
      Real.exp (-2 / (n : ℝ) * s) * (sqNorm v - (dot v e) ^ 2) := by
  set a : ℝ := dot v e
  set c₁ : ℝ := Real.exp (((n : ℝ) - 1) / (n : ℝ) * s)
  set c₂ : ℝ := Real.exp (-s / (n : ℝ))
  have hmv : (axisCurve e s).mulVec v = c₂ • v + ((c₁ - c₂) * a) • e := by
    funext i
    simp only [axisCurve, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have houter : (Matrix.of (fun r j => e r * e j)).mulVec v i = e i * a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, a, dot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [houter]; ring
  rw [hmv, sqNorm_add]
  have h1 : sqNorm (c₂ • v) = c₂ ^ 2 * sqNorm v := by
    simp only [sqNorm, dot_smul_left, dot_smul_right]; ring
  have h2 : sqNorm (((c₁ - c₂) * a) • e) = ((c₁ - c₂) * a) ^ 2 := by
    simp only [sqNorm, dot_smul_left, dot_smul_right, show dot e e = 1 from he]; ring
  have h3 : dot (c₂ • v) (((c₁ - c₂) * a) • e) = c₂ * ((c₁ - c₂) * a) * a := by
    simp only [dot_smul_left, dot_smul_right, a]; ring
  rw [h1, h2, h3]
  have hc1_sq : c₁ ^ 2 = Real.exp (2 * (((n : ℝ) - 1) / (n : ℝ)) * s) := by
    dsimp only [c₁]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hc2_sq : c₂ ^ 2 = Real.exp (-2 / (n : ℝ) * s) := by
    dsimp only [c₂]; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← hc1_sq, ← hc2_sq]
  ring

/-- Exact eutaxy and directional Hessian bound along any unit direction `e` at a strictly stable
local maximizer `B₀` (`1 ≤ n`, `t > 0`). -/
private lemma axis_variational_of_strictlyStable_max {n : ℕ} (hn : 1 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t : ℝ} (ht : 0 < t)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t)
    {e : Fin n → ℝ} (he : sqNorm e = 1) :
    (∑' z : Fin n → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      (((n : ℝ) - 1) / (n : ℝ) * (dot v e) ^ 2 - (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)) *
        Real.exp (-Real.pi * t * sqNorm v)) = 0 ∧
    (∑' z : Fin n → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
        (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2 *
        Real.exp (-Real.pi * t * sqNorm v)) ≤
      (((n : ℝ) - 1) / (n : ℝ) ^ 2) * M2 B₀ t := by
  have hB₀ne : B₀.det ≠ 0 := hB₀.isStable.det_ne_zero
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  obtain ⟨cB, hcB_pos, hcB⟩ := exists_sqNorm_le_mul_sqNorm_mulVec hB₀ne
  let CB : ℝ := ∑ i : Fin n, ∑ j : Fin n, (B₀ i j) ^ 2
  have hCB_nn : 0 ≤ CB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_upper : ∀ x : Fin n → ℝ, sqNorm (B₀.mulVec x) ≤ CB * sqNorm x := by
    intro x
    rw [sqNorm_eq_sum_sq, sqNorm_eq_sum_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B₀ i j) x
  obtain ⟨ε, hε_pos, hε⟩ :=
    strictlyStable_open_curves hB₀ (axisCurve_continuous e) (axisCurve_zero e) (axisCurve_det hn he)
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε_pos zero_lt_one
  let α : ℝ := 2 * (((n : ℝ) - 1) / (n : ℝ))
  let β : ℝ := -2 / (n : ℝ)
  let q : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
    let v := B₀.mulVec (fun i => (z i : ℝ))
    Real.exp (α * s) * (dot v e) ^ 2 + Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2)
  let q' : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
    let v := B₀.mulVec (fun i => (z i : ℝ))
    α * Real.exp (α * s) * (dot v e) ^ 2 + β * Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2)
  let q'' : (Fin n → ℤ) → ℝ → ℝ := fun z s =>
    let v := B₀.mulVec (fun i => (z i : ℝ))
    α ^ 2 * Real.exp (α * s) * (dot v e) ^ 2 + β ^ 2 * Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2)
  have hq_eq : ∀ z s, q z s = sqNorm ((axisCurve e s * B₀).mulVec (fun i => (z i : ℝ))) := by
    intro z s
    rw [← Matrix.mulVec_mulVec, sqNorm_axisCurve_mulVec he s]
  have hcs_e : ∀ v : Fin n → ℝ, (dot v e) ^ 2 ≤ sqNorm v := by
    intro v
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v e
    have he' : ∑ i : Fin n, e i ^ 2 = 1 := by rwa [← sqNorm_eq_sum_sq]
    rw [dot, sqNorm_eq_sum_sq]
    simpa only [he', mul_one] using h1
  have hα_bd : |α| ≤ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnn : 0 ≤ α := by dsimp only [α]; exact mul_nonneg (by norm_num) (div_nonneg (by linarith) hn_pos.le)
    rw [abs_of_nonneg hnn]
    dsimp only [α]
    rw [mul_div_assoc', div_le_iff₀ hn_pos]; linarith
  have hβ_bd : |β| ≤ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [β]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hn_pos,
      div_le_iff₀ hn_pos]
    linarith
  have htest := theta_curve_deriv_tests hB₀ne ht hδ_pos q q' q''
    (fun z => by dsimp only [q]; simp)
    (fun z s _ => by
      dsimp only [q, q']
      have hd1 : HasDerivAt (fun x : ℝ => Real.exp (α * x)) (α * Real.exp (α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp (β * x)) (β * Real.exp (β * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul β).exp
      exact (hd1.mul_const _).add (hd2.mul_const _))
    (fun z s _ => by
      have hd1 : HasDerivAt (fun x : ℝ => Real.exp (α * x)) (α * Real.exp (α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
      have hd2 : HasDerivAt (fun x : ℝ => Real.exp (β * x)) (β * Real.exp (β * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul β).exp
      have htot := ((hd1.const_mul α).mul_const ((dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)).add
        ((hd2.const_mul β).mul_const
          (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) - (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2))
      convert htot using 1
      dsimp only [q'']; ring)
    ⟨Real.exp (-2) * cB, by positivity, fun z s hs => by
      have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
      have hαs : -2 ≤ α * s := by
        have h1 : |α * s| ≤ 2 := by rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg s]
        exact (abs_le.mp h1).1
      have hβs : -2 ≤ β * s := by
        have h1 : |β * s| ≤ 2 := by rw [abs_mul]; nlinarith [abs_nonneg β, abs_nonneg s]
        exact (abs_le.mp h1).1
      dsimp only [q]
      set v := B₀.mulVec (fun i => (z i : ℝ))
      have hrho_nn : 0 ≤ sqNorm v - (dot v e) ^ 2 := sub_nonneg.mpr (hcs_e v)
      have he1 : Real.exp (-2) ≤ Real.exp (α * s) := Real.exp_le_exp.mpr hαs
      have he2 : Real.exp (-2) ≤ Real.exp (β * s) := Real.exp_le_exp.mpr hβs
      have hlb : Real.exp (-2) * sqNorm v ≤
          Real.exp (α * s) * (dot v e) ^ 2 + Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2) := by
        have ha := mul_le_mul_of_nonneg_right he1 (sq_nonneg (dot v e))
        have hb := mul_le_mul_of_nonneg_right he2 hrho_nn
        linarith
      have hc := hcB (fun i => (z i : ℝ))
      calc
        Real.exp (-2) * cB * sqNorm (fun i => (z i : ℝ))
            = Real.exp (-2) * (cB * sqNorm (fun i => (z i : ℝ))) := by ring
        _ ≤ Real.exp (-2) * sqNorm v := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)
        _ ≤ _ := hlb⟩
    ⟨2 * Real.exp 2 * CB, by positivity, fun z s hs => by
      have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
      have hαs : α * s ≤ 2 := (abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg s])).2
      have hβs : β * s ≤ 2 := (abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg β, abs_nonneg s])).2
      dsimp only [q']
      set v := B₀.mulVec (fun i => (z i : ℝ))
      have hrho_nn : 0 ≤ sqNorm v - (dot v e) ^ 2 := sub_nonneg.mpr (hcs_e v)
      have h1 : |α * Real.exp (α * s) * (dot v e) ^ 2 + β * Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2)| ≤
          |α| * Real.exp (α * s) * (dot v e) ^ 2 + |β| * Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2) := by
        calc
          _ ≤ |α * Real.exp (α * s) * (dot v e) ^ 2| + |β * Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2)| :=
            abs_add_le _ _
          _ = _ := by
            simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg (dot v e)),
              abs_of_nonneg hrho_nn]
      have ha : |α| * Real.exp (α * s) ≤ 2 * Real.exp 2 :=
        mul_le_mul hα_bd (Real.exp_le_exp.mpr hαs) (Real.exp_nonneg _) (by norm_num)
      have hb : |β| * Real.exp (β * s) ≤ 2 * Real.exp 2 :=
        mul_le_mul hβ_bd (Real.exp_le_exp.mpr hβs) (Real.exp_nonneg _) (by norm_num)
      have h2 : |α| * Real.exp (α * s) * (dot v e) ^ 2 + |β| * Real.exp (β * s) * (sqNorm v - (dot v e) ^ 2) ≤
          2 * Real.exp 2 * sqNorm v := by
        have h2a := mul_le_mul_of_nonneg_right ha (sq_nonneg (dot v e))
        have h2b := mul_le_mul_of_nonneg_right hb hrho_nn
        linarith
      have hu := hB_upper (fun i => (z i : ℝ))
      nlinarith [Real.exp_pos 2]⟩
    ⟨4 * Real.exp 2 * CB, by positivity, fun z s hs => by
      have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
      have hαs : α * s ≤ 2 := (abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg s])).2
      have hβs : β * s ≤ 2 := (abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg β, abs_nonneg s])).2
      dsimp only [q'']
      set v := B₀.mulVec (fun i => (z i : ℝ))
      have hrho_nn : 0 ≤ sqNorm v - (dot v e) ^ 2 := sub_nonneg.mpr (hcs_e v)
      rw [abs_of_nonneg (by positivity)]
      have hα2 : α ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg α]
      have hβ2 : β ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
      have ha : α ^ 2 * Real.exp (α * s) ≤ 4 * Real.exp 2 :=
        mul_le_mul hα2 (Real.exp_le_exp.mpr hαs) (Real.exp_nonneg _) (by norm_num)
      have hb : β ^ 2 * Real.exp (β * s) ≤ 4 * Real.exp 2 :=
        mul_le_mul hβ2 (Real.exp_le_exp.mpr hβs) (Real.exp_nonneg _) (by norm_num)
      have h2a := mul_le_mul_of_nonneg_right ha (sq_nonneg (dot v e))
      have h2b := mul_le_mul_of_nonneg_right hb hrho_nn
      have hu := hB_upper (fun i => (z i : ℝ))
      nlinarith [Real.exp_pos 2]⟩
    (fun s hs => by
      have hst := hε s (lt_of_lt_of_le hs (min_le_left _ _))
      have hle := hmax (axisCurve e s * B₀) hst.isStable
      conv at hle => lhs; unfold theta
      simpa only [hq_eq] using hle)
  -- Part 1: Exact eutaxy (first derivative = 0, divided by 2).
  have hq'0 : ∀ z : Fin n → ℤ, q' z 0 =
      2 * ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2 -
        (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) -
          (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)) := by
    intro z
    simp only [q', α, β, mul_zero, Real.exp_zero, mul_one]
    ring
  have heut : (∑' z : Fin n → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      (((n : ℝ) - 1) / (n : ℝ) * (dot v e) ^ 2 - (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)) *
        Real.exp (-Real.pi * t * sqNorm v)) = 0 := by
    have h1 := htest.2.2.1
    have hrew : ∀ z : Fin n → ℤ,
        q' z 0 * Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ)))) =
        2 * (((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) -
            (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2)) *
          Real.exp (-Real.pi * t * sqNorm (B₀.mulVec (fun i => (z i : ℝ))))) := by
      intro z; rw [hq'0 z]; ring
    simp_rw [hrew] at h1
    rw [tsum_mul_left] at h1
    linarith
  refine ⟨heut, ?_⟩
  -- Part 2: Directional Hessian bound (second derivative ≤ 0, simplified using eutaxy!).
  have hq''0 : ∀ z : Fin n → ℤ, q'' z 0 =
      4 * ((((n : ℝ) - 1) / (n : ℝ) ^ 2) * sqNorm (B₀.mulVec (fun i => (z i : ℝ))) +
        (((n : ℝ) - 2) / (n : ℝ)) *
          ((((n : ℝ) - 1) / (n : ℝ)) * (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2 -
            (1 / (n : ℝ)) * (sqNorm (B₀.mulVec (fun i => (z i : ℝ))) -
              (dot (B₀.mulVec (fun i => (z i : ℝ))) e) ^ 2))) := by
    intro z
    simp only [q'', α, β, mul_zero, Real.exp_zero, mul_one]
    field_simp [hn_ne]
    ring
  have hsec_decomp : ∀ z : Fin n → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
        (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2 *
        Real.exp (-Real.pi * t * sqNorm v) =
      (1 / 4) * (((Real.pi * t * q' z 0) ^ 2 - Real.pi * t * q'' z 0) *
        Real.exp (-Real.pi * t * sqNorm v)) +
      (((n : ℝ) - 1) / (n : ℝ) ^ 2) *
        ((Real.pi * t * sqNorm v) * Real.exp (-Real.pi * t * sqNorm v)) +
      (Real.pi * t * (((n : ℝ) - 2) / (n : ℝ))) *
        (((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
          (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)) *
          Real.exp (-Real.pi * t * sqNorm v)) := by
    intro z
    rw [hq'0 z, hq''0 z]
    ring
  have hsum_eut : Summable (fun z : Fin n → ℤ =>
      let v := B₀.mulVec (fun i => (z i : ℝ))
      ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 - (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)) *
        Real.exp (-Real.pi * t * sqNorm v)) := by
    refine (htest.1.mul_left (1 / 2)).congr fun z => ?_
    rw [hq'0 z]; ring
  have hs1 := htest.2.1.mul_left (1 / 4)
  have hs2 := (summable_M2 hB₀ne ht).mul_left (((n : ℝ) - 1) / (n : ℝ) ^ 2)
  have hs3 := hsum_eut.mul_left (Real.pi * t * (((n : ℝ) - 2) / (n : ℝ)))
  simp_rw [hsec_decomp]
  rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    heut, mul_zero, add_zero]
  change (1 / 4) * (∑' z, _) + (((n : ℝ) - 1) / (n : ℝ) ^ 2) * M2 B₀ t ≤
    (((n : ℝ) - 1) / (n : ℝ) ^ 2) * M2 B₀ t
  linarith [htest.2.2.2]

/-- Exact eutaxy at a strictly stable maximizer `B₀` along any unit vector `e`. -/
theorem eutaxy_of_strictlyStable_max {n : ℕ} (hn : 1 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t : ℝ} (ht : 0 < t)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t)
    {e : Fin n → ℝ} (he : sqNorm e = 1) :
    (∑' z : Fin n → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      (((n : ℝ) - 1) / (n : ℝ) * (dot v e) ^ 2 - (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2)) *
        Real.exp (-Real.pi * t * sqNorm v)) = 0 :=
  (axis_variational_of_strictlyStable_max hn hB₀ ht hmax he).1

/-- Exact directional Hessian bound at a strictly stable maximizer `B₀` along any unit vector `e`. -/
theorem axis_hessian_le_zero_of_strictlyStable_max {n : ℕ} (hn : 1 ≤ n)
    {B₀ : Matrix (Fin n) (Fin n) ℝ} (hB₀ : IsStrictlyStable n B₀)
    {t : ℝ} (ht : 0 < t)
    (hmax : ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B → theta B t ≤ theta B₀ t)
    {e : Fin n → ℝ} (he : sqNorm e = 1) :
    (∑' z : Fin n → ℤ,
      let v := B₀.mulVec (fun i => (z i : ℝ))
      (Real.pi * t * ((((n : ℝ) - 1) / (n : ℝ)) * (dot v e) ^ 2 -
        (1 / (n : ℝ)) * (sqNorm v - (dot v e) ^ 2))) ^ 2 *
        Real.exp (-Real.pi * t * sqNorm v)) ≤
      (((n : ℝ) - 1) / (n : ℝ) ^ 2) * M2 B₀ t :=
  (axis_variational_of_strictlyStable_max hn hB₀ ht hmax he).2

/-! ### Section 6: Master Induction Theorem -/

lemma thetaZn_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < thetaZn n t := by
  unfold thetaZn
  apply pow_pos
  have hs := summable_exp_neg_pi_mul_sq ht
  have h0 : 0 < Real.exp (-Real.pi * t * ((0 : ℤ) : ℝ) ^ 2) := Real.exp_pos _
  exact lt_of_lt_of_le h0 (hs.le_tsum 0 fun k _ => Real.exp_nonneg _)

/-- Master induction theorem: if for every dimension `2 ≤ m ≤ n` there is NO strictly stable
global maximizer `B₀` of `theta · t` (with `thetaZn m t ≤ theta B₀ t`), then every stable
`n`-dimensional lattice satisfies `theta B t ≤ thetaZn n t`, with equality if and only if
`IsOrthEquiv B 1`. -/
theorem stable_theta_of_no_strictlyStable_max :
    ∀ (n : ℕ) {t : ℝ}, 0 < t →
      (∀ (m : ℕ), 2 ≤ m → m ≤ n →
        ¬ ∃ B₀ : Matrix (Fin m) (Fin m) ℝ,
            IsStrictlyStable m B₀ ∧
            (∀ B : Matrix (Fin m) (Fin m) ℝ, IsStable m B → theta B t ≤ theta B₀ t) ∧
            thetaZn m t ≤ theta B₀ t) →
      ∀ B : Matrix (Fin n) (Fin n) ℝ, IsStable n B →
        theta B t ≤ thetaZn n t ∧ (theta B t = thetaZn n t ↔ IsOrthEquiv B 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht hno B hB
    rcases n with _ | _ | m
    · -- n = 0
      have hEq1 : B = 1 := Subsingleton.elim B 1
      subst hEq1
      refine ⟨le_of_eq (theta_one_eq_thetaZn ht), ⟨fun _ => isOrthEquiv_refl 1, fun _ => theta_one_eq_thetaZn ht⟩⟩
    · -- n = 1
      have hdet : |B 0 0| = 1 := by simpa [Matrix.det_fin_one] using hB.1
      have hOrth : IsOrthEquiv B 1 := by
        refine ⟨B, 1, ?_, by simp, by simp⟩
        ext i j; fin_cases i; fin_cases j
        have hsq : B 0 0 ^ 2 = 1 := by rw [← sq_abs, hdet, one_pow]
        simpa [Matrix.mul_apply, sq] using hsq
      have hth : theta B t = thetaZn 1 t := by
        rw [theta_of_isOrthEquiv hOrth t, theta_one_eq_thetaZn ht]
      exact ⟨le_of_eq hth, ⟨fun _ => hOrth, fun _ => hth⟩⟩
    · -- n = m + 2 ≥ 2
      have hle_all : ∀ B' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, IsStable (m + 2) B' →
          theta B' t ≤ thetaZn (m + 2) t := by
        obtain ⟨B₀, hB₀_st, hB₀_max⟩ := exists_global_maximizer_theta (n := m + 2) (by omega) ht
        have hB₀_ge : thetaZn (m + 2) t ≤ theta B₀ t := by
          rw [← theta_one_eq_thetaZn ht]
          exact hB₀_max 1 (isStable_one (m + 2))
        have hB₀_not_strict : ¬ IsStrictlyStable (m + 2) B₀ := fun hstr =>
          hno (m + 2) (by omega) le_rfl ⟨B₀, hstr, hB₀_max, hB₀_ge⟩
        obtain ⟨k, hk1, hkn, B₁, B₂, hB₁_st, hB₂_st, hsplit_le, _⟩ :=
          theta_le_mul_of_not_strictlyStable (by omega) hB₀_st hB₀_not_strict
        have hIH₁ := (ih k hkn ht (fun d hd1 hd2 => hno d hd1 (by omega)) B₁ hB₁_st).1
        have hIH₂ := (ih (m + 2 - k) (by omega) ht (fun d hd1 hd2 => hno d hd1 (by omega)) B₂ hB₂_st).1
        have hprod_eq : thetaZn k t * thetaZn (m + 2 - k) t = thetaZn (m + 2) t := by
          unfold thetaZn
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkn)]
        have hB₀_le : theta B₀ t ≤ thetaZn (m + 2) t := by
          calc
            theta B₀ t ≤ theta B₁ t * theta B₂ t := hsplit_le t ht
            _ ≤ thetaZn k t * thetaZn (m + 2 - k) t :=
              mul_le_mul hIH₁ hIH₂ (tsum_nonneg fun _ => Real.exp_nonneg _) (thetaZn_pos k ht).le
            _ = thetaZn (m + 2) t := hprod_eq
        exact fun B' hB' => (hB₀_max B' hB').trans hB₀_le
      refine ⟨hle_all B hB, ⟨fun hEq => ?_, fun hOrth => by rw [theta_of_isOrthEquiv hOrth t, theta_one_eq_thetaZn ht]⟩⟩
      -- Equality case: B itself is a global maximizer, hence NOT strictly stable!
      have hB_max : ∀ B' : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, IsStable (m + 2) B' → theta B' t ≤ theta B t :=
        fun B' hB' => by rw [hEq]; exact hle_all B' hB'
      have hB_not_strict : ¬ IsStrictlyStable (m + 2) B := fun hstr =>
        hno (m + 2) (by omega) le_rfl ⟨B, hstr, hB_max, le_of_eq hEq.symm⟩
      obtain ⟨k, hk1, hkn, B₁, B₂, hB₁_st, hB₂_st, hsplit_le, hsplit_eq⟩ :=
        theta_le_mul_of_not_strictlyStable (by omega) hB hB_not_strict
      have hIH₁ := ih k hkn ht (fun d hd1 hd2 => hno d hd1 (by omega)) B₁ hB₁_st
      have hIH₂ := ih (m + 2 - k) (by omega) ht (fun d hd1 hd2 => hno d hd1 (by omega)) B₂ hB₂_st
      have hprod_eq : thetaZn k t * thetaZn (m + 2 - k) t = thetaZn (m + 2) t := by
        unfold thetaZn
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkn)]
      have hle1 : theta B₁ t ≤ thetaZn k t := hIH₁.1
      have hle2 : theta B₂ t ≤ thetaZn (m + 2 - k) t := hIH₂.1
      have hB₁_nn : 0 ≤ theta B₁ t := tsum_nonneg fun _ => Real.exp_nonneg _
      have hB₂_nn : 0 ≤ theta B₂ t := tsum_nonneg fun _ => Real.exp_nonneg _
      have hB_le_prod : theta B t ≤ theta B₁ t * theta B₂ t := hsplit_le t ht
      have hprod_le : theta B₁ t * theta B₂ t ≤ thetaZn k t * thetaZn (m + 2 - k) t :=
        mul_le_mul hle1 hle2 hB₂_nn (thetaZn_pos k ht).le
      have hEq_split : theta B t = theta B₁ t * theta B₂ t := by linarith
      have hEq_prod : theta B₁ t * theta B₂ t = thetaZn k t * thetaZn (m + 2 - k) t := by linarith
      have hEq₁ : theta B₁ t = thetaZn k t := by
        by_contra hne
        have hlt : theta B₁ t < thetaZn k t := lt_of_le_of_ne hle1 hne
        have hpos2 : 0 < thetaZn (m + 2 - k) t := thetaZn_pos (m + 2 - k) ht
        have h1 : theta B₁ t * theta B₂ t ≤ theta B₁ t * thetaZn (m + 2 - k) t :=
          mul_le_mul_of_nonneg_left hle2 hB₁_nn
        have h2 : theta B₁ t * thetaZn (m + 2 - k) t < thetaZn k t * thetaZn (m + 2 - k) t :=
          mul_lt_mul_of_pos_right hlt hpos2
        linarith
      have hEq₂ : theta B₂ t = thetaZn (m + 2 - k) t := by
        rw [hEq₁] at hEq_prod
        exact mul_left_cancel₀ (ne_of_gt (thetaZn_pos k ht)) hEq_prod
      have hOrth_blk : IsOrthEquiv B (blockDiag (le_of_lt hkn) B₁ B₂) := hsplit_eq t ht hEq_split
      have hOrth₁ : IsOrthEquiv B₁ 1 := hIH₁.2.mp hEq₁
      have hOrth₂ : IsOrthEquiv B₂ 1 := hIH₂.2.mp hEq₂
      exact isOrthEquiv_trans hOrth_blk (isOrthEquiv_blockDiag_one (le_of_lt hkn) hOrth₁ hOrth₂)

end StableTheta
