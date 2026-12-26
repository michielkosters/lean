module

public import BanaszczykTransference.RigidityAndExtremals
public import BanaszczykTransference.SecondConeAnd4D

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### 1. Canonical 4D Extremal Bases (`A3PlusZBasis`, `K23Basis`) and Pairwise Non-Similarity -/

/-- Explicit basis matrix for `A_3 ⊕ (2/√3) ℤ`, whose Gram matrix is
`diag(G_{A_3}, 4/3)` with `det(G) = 16/3`, `μ² = 4/3`, and `λ₁^*² = 3/4`. -/
noncomputable def A3PlusZBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, 1, 0;
     1,  0, -1, 0;
     0,  1, 0, 0;
     0,  0, 0, 2 / Real.sqrt 3]

/-- Explicit lower-triangular basis matrix realizing the unit-weighted `K_{2,3}` lattice,
whose Gram matrix is `!![3, -1, -1, -1; -1, 2, 0, 0; -1, 0, 2, 0; -1, 0, 0, 2]`
with `det(G) = 12`, `μ² = 3/2`, and `λ₁^*² = 2/3`. -/
noncomputable def K23Basis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.sqrt 6 / 2, 0, 0, 0;
     -Real.sqrt 2 / 2, Real.sqrt 2, 0, 0;
     -Real.sqrt 2 / 2, 0, Real.sqrt 2, 0;
     -Real.sqrt 2 / 2, 0, 0, Real.sqrt 2]

lemma gram_A3PlusZBasis :
    gram A3PlusZBasis =
      !![2, -1,  0, 0;
        -1,  2, -1, 0;
         0, -1,  2, 0;
         0,  0,  0, 4 / 3] := by
  have h3sq : 2 / Real.sqrt 3 * (2 / Real.sqrt 3) = 4 / 3 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [gram, A3PlusZBasis, Matrix.mul_apply, Fin.sum_univ_four, h3sq] <;>
    norm_num

lemma det_A3PlusZBasis_sq : A3PlusZBasis.det ^ 2 = 16 / 3 := by
  have hdetG : (gram A3PlusZBasis).det = A3PlusZBasis.det ^ 2 := by
    rw [gram, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdetG, gram_A3PlusZBasis]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove]
  norm_num

lemma isUnit_det_A3PlusZBasis : IsUnit A3PlusZBasis.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  have h := det_A3PlusZBasis_sq
  rw [h0] at h
  norm_num at h

lemma inv_gram_A3PlusZBasis :
    (gram A3PlusZBasis)⁻¹ =
      ((1 : ℝ) / 4) • !![3, 2, 1, 0; 2, 4, 2, 0; 1, 2, 3, 0; 0, 0, 0, 3] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [gram_A3PlusZBasis]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma superbaseVec_A3PlusZBasis_eq :
    superbaseVec A3PlusZBasis =
      ![![(-1 : ℝ), 0, -1, -(2 / Real.sqrt 3)],
        ![(1 : ℝ), 1, 0, 0],
        ![(-1 : ℝ), 0, 1, 0],
        ![(1 : ℝ), -1, 0, 0],
        ![(0 : ℝ), 0, 0, 2 / Real.sqrt 3]] := by
  funext i r
  refine Fin.cases ?_ (fun j => ?_) i
  · fin_cases r <;> simp [superbaseVec, Fin.sum_univ_four, basisVec, A3PlusZBasis]
  · rw [superbaseVec_succ]
    fin_cases j <;> fin_cases r <;> simp [basisVec, A3PlusZBasis]

/-- Obtuse superbase of `A3PlusZBasis` realizing `C_4 + e` (`0-1-2-3-0` of weight `1`
and pendant `0-4` of weight `4/3`). -/
noncomputable def A3PlusZSuperbase : ObtuseSuperbase A3PlusZBasis where
  v := superbaseVec A3PlusZBasis
  basis_eq := superbaseVec_succ A3PlusZBasis
  sum_zero := sum_superbaseVec A3PlusZBasis
  obtuse i j hij := by
    rw [superbaseVec_A3PlusZBasis_eq]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (norm_num [dot, Fin.sum_univ_four]; done)
      | (simp [dot, Fin.sum_univ_four]; positivity)

private lemma A3PlusZSuperbase_conorm (i j : Fin 5) (hij : i ≠ j) :
    A3PlusZSuperbase.conorm i j =
      if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 4 / 3
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
              (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3)
      then 1 else 0 := by
  have h3sq : 2 / Real.sqrt 3 * (2 / Real.sqrt 3) = 4 / 3 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold ObtuseSuperbase.conorm A3PlusZSuperbase
  dsimp only
  rw [superbaseVec_A3PlusZBasis_eq]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (norm_num [dot, Fin.sum_univ_four]; done)
    | (simp [dot, Fin.sum_univ_four, h3sq])

/-- Exactness of the 4D bound at `A_3 ⊕ (2/√3) ℤ`:
`μ² = 4/3`, `λ₁^*² = 3/4`, and `μ² λ₁^*² = 1`. -/
theorem A3PlusZ_extremal :
    IsUnit A3PlusZBasis.det ∧
    coveringRadiusSq A3PlusZBasis = 4 / 3 ∧
    lambda1Sq (dualBasis A3PlusZBasis) = 3 / 4 ∧
    coveringRadiusSq A3PlusZBasis * lambda1Sq (dualBasis A3PlusZBasis) = 1 := by
  have hDet : IsUnit A3PlusZBasis.det := isUnit_det_A3PlusZBasis
  have htot : A3PlusZSuperbase.totalConorm = 16 / 3 := by
    unfold ObtuseSuperbase.totalConorm
    have hUP5 : upperPairs 5 =
        {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
      decide
    rw [hUP5]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and]
    rw [A3PlusZSuperbase_conorm 0 1 (by decide), A3PlusZSuperbase_conorm 0 2 (by decide),
      A3PlusZSuperbase_conorm 0 3 (by decide), A3PlusZSuperbase_conorm 0 4 (by decide),
      A3PlusZSuperbase_conorm 1 2 (by decide), A3PlusZSuperbase_conorm 1 3 (by decide),
      A3PlusZSuperbase_conorm 1 4 (by decide), A3PlusZSuperbase_conorm 2 3 (by decide),
      A3PlusZSuperbase_conorm 2 4 (by decide), A3PlusZSuperbase_conorm 3 4 (by decide)]
    norm_num
  have hbip : ∃ c : Fin 5 → Bool,
      ∀ i j : Fin 5, 0 < A3PlusZSuperbase.conorm i j → c i ≠ c j := by
    refine ⟨![true, false, true, false, false], fun i j hpos => ?_⟩
    have hij : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (A3PlusZSuperbase.v i)]
    rw [A3PlusZSuperbase_conorm i j hij] at hpos
    fin_cases i <;> fin_cases j <;> simp at hpos ⊢
  have hCov : coveringRadiusSq A3PlusZBasis = 4 / 3 := by
    have h := (A3PlusZSuperbase.coveringRadiusSq_eq_iff_bipartite hDet).mpr hbip
    rw [htot] at h; linarith
  have hLam : lambda1Sq (dualBasis A3PlusZBasis) = 3 / 4 := by
    apply le_antisymm
    · have h := A3PlusZSuperbase.dualLambda1Sq_le_div_totalConorm (by omega) hDet
      rw [htot] at h; linarith
    · rw [le_lambda1Sq_iff (by omega)]
      intro z hz
      unfold latticePoint
      rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hDet, inv_gram_A3PlusZBasis]
      have hexp : dot (intCastVec z)
          ((((1 : ℝ) / 4) • !![3, 2, 1, 0; 2, 4, 2, 0; 1, 2, 3, 0; 0, 0, 0, 3]).mulVec
            (intCastVec z)) =
          (((z 0 + 2 * z 1 + z 2) ^ 2 + 2 * (z 0) ^ 2 + 2 * (z 2) ^ 2 + 3 * (z 3) ^ 2 : ℤ) : ℝ) /
            4 := by
        simp only [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        push_cast; ring
      rw [hexp]
      have hint : (3 : ℤ) ≤
          (z 0 + 2 * z 1 + z 2) ^ 2 + 2 * (z 0) ^ 2 + 2 * (z 2) ^ 2 + 3 * (z 3) ^ 2 := by
        by_cases h3 : z 3 ≠ 0
        · nlinarith [sq_pos_of_ne_zero h3, sq_nonneg (z 0 + 2 * z 1 + z 2),
            sq_nonneg (z 0), sq_nonneg (z 2)]
        · push Not at h3
          by_cases h0 : z 0 ≠ 0
          · by_cases h2 : z 2 ≠ 0
            · nlinarith [sq_pos_of_ne_zero h0, sq_pos_of_ne_zero h2,
                sq_nonneg (z 0 + 2 * z 1 + z 2)]
            · push Not at h2
              by_cases h01 : (z 0) ^ 2 = 1
              · have hne : z 0 + 2 * z 1 + z 2 ≠ 0 := by
                  have : z 0 = 1 ∨ z 0 = -1 := by
                    by_contra h
                    have : z 0 ≤ -2 ∨ 2 ≤ z 0 := by omega
                    rcases this with h' | h' <;> nlinarith
                  omega
                nlinarith [sq_pos_of_ne_zero hne]
              · have h0ge4 : (4 : ℤ) ≤ (z 0) ^ 2 := by
                  have : z 0 ≤ -2 ∨ 2 ≤ z 0 := by
                    by_contra h
                    have : z 0 = -1 ∨ z 0 = 0 ∨ z 0 = 1 := by omega
                    rcases this with h' | h' | h' <;> simp [h'] at h0 h01
                  rcases this with h' | h' <;> nlinarith
                nlinarith [sq_nonneg (z 0 + 2 * z 1 + z 2)]
          · push Not at h0
            by_cases h2 : z 2 ≠ 0
            · by_cases h21 : (z 2) ^ 2 = 1
              · have hne : z 0 + 2 * z 1 + z 2 ≠ 0 := by
                  have : z 2 = 1 ∨ z 2 = -1 := by
                    by_contra h
                    have : z 2 ≤ -2 ∨ 2 ≤ z 2 := by omega
                    rcases this with h' | h' <;> nlinarith
                  omega
                nlinarith [sq_pos_of_ne_zero hne]
              · have h2ge4 : (4 : ℤ) ≤ (z 2) ^ 2 := by
                  have : z 2 ≤ -2 ∨ 2 ≤ z 2 := by
                    by_contra h
                    have : z 2 = -1 ∨ z 2 = 0 ∨ z 2 = 1 := by omega
                    rcases this with h' | h' | h' <;> simp [h'] at h2 h21
                  rcases this with h' | h' <;> nlinarith
                nlinarith [sq_nonneg (z 0 + 2 * z 1 + z 2)]
            · push Not at h2
              have h1 : z 1 ≠ 0 := by
                intro h1; apply hz; funext i; fin_cases i <;> assumption
              rw [h0, h2, h3]
              nlinarith [sq_pos_of_ne_zero h1]
      have hR : (3 : ℝ) ≤
          (((z 0 + 2 * z 1 + z 2) ^ 2 + 2 * (z 0) ^ 2 + 2 * (z 2) ^ 2 + 3 * (z 3) ^ 2 : ℤ) : ℝ) :=
        by exact_mod_cast hint
      linarith
  exact ⟨hDet, hCov, hLam, by rw [hCov, hLam]; norm_num⟩

lemma gram_K23Basis :
    gram K23Basis =
      !![3, -1, -1, -1;
        -1,  2,  0,  0;
        -1,  0,  2,  0;
        -1,  0,  0,  2] := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [gram, K23Basis, Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith [h2, h6]

lemma det_K23Basis_sq : K23Basis.det ^ 2 = 12 := by
  have hdetG : (gram K23Basis).det = K23Basis.det ^ 2 := by
    rw [gram, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdetG, gram_K23Basis]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove]
  norm_num

lemma isUnit_det_K23Basis : IsUnit K23Basis.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  have h := det_K23Basis_sq
  rw [h0] at h
  norm_num at h

lemma inv_gram_K23Basis :
    (gram K23Basis)⁻¹ =
      ((1 : ℝ) / 6) • !![4, 2, 2, 2; 2, 4, 1, 1; 2, 1, 4, 1; 2, 1, 1, 4] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [gram_K23Basis]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma superbaseVec_K23Basis_eq :
    superbaseVec K23Basis =
      ![![-(Real.sqrt 6 / 2), -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)],
        ![Real.sqrt 6 / 2, -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)],
        ![0, Real.sqrt 2, 0, 0],
        ![0, 0, Real.sqrt 2, 0],
        ![0, 0, 0, Real.sqrt 2]] := by
  funext i r
  refine Fin.cases ?_ (fun j => ?_) i
  · fin_cases r <;> first
      | (simp [superbaseVec, Fin.sum_univ_four, basisVec, K23Basis]; done)
      | (simp [superbaseVec, Fin.sum_univ_four, basisVec, K23Basis]; ring)
  · rw [superbaseVec_succ]
    fin_cases j <;> fin_cases r <;> first
      | (simp [basisVec, K23Basis]; done)
      | (simp [basisVec, K23Basis]; ring)

/-- Obtuse superbase of `K23Basis` realizing unit-weighted `K_{2,3}` (parts `{0, 1}` and `{2, 3, 4}`). -/
noncomputable def K23Superbase : ObtuseSuperbase K23Basis where
  v := superbaseVec K23Basis
  basis_eq := superbaseVec_succ K23Basis
  sum_zero := sum_superbaseVec K23Basis
  obtuse i j hij := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [superbaseVec_K23Basis_eq]
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (simp [dot, Fin.sum_univ_four]; done)
      | (simp [dot, Fin.sum_univ_four]; nlinarith [h2, h6, Real.sqrt_nonneg 2])

private lemma K23Superbase_conorm (i j : Fin 5) (hij : i ≠ j) :
    K23Superbase.conorm i j =
      if ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3 ∨ j = 4)) ∨
         ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3 ∨ i = 4))
      then 1 else 0 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold ObtuseSuperbase.conorm K23Superbase
  dsimp only
  rw [superbaseVec_K23Basis_eq]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp [dot, Fin.sum_univ_four]; done)
    | (simp [dot, Fin.sum_univ_four]; nlinarith [h2, h6])

/-- Exactness of the 4D bound at unit-weighted `K_{2,3}`:
`μ² = 3/2`, `λ₁^*² = 2/3`, and `μ² λ₁^*² = 1`. -/
theorem K23_extremal :
    IsUnit K23Basis.det ∧
    coveringRadiusSq K23Basis = 3 / 2 ∧
    lambda1Sq (dualBasis K23Basis) = 2 / 3 ∧
    coveringRadiusSq K23Basis * lambda1Sq (dualBasis K23Basis) = 1 := by
  have hDet : IsUnit K23Basis.det := isUnit_det_K23Basis
  have htot : K23Superbase.totalConorm = 6 := by
    unfold ObtuseSuperbase.totalConorm
    have hUP5 : upperPairs 5 =
        {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
      decide
    rw [hUP5]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and]
    rw [K23Superbase_conorm 0 1 (by decide), K23Superbase_conorm 0 2 (by decide),
      K23Superbase_conorm 0 3 (by decide), K23Superbase_conorm 0 4 (by decide),
      K23Superbase_conorm 1 2 (by decide), K23Superbase_conorm 1 3 (by decide),
      K23Superbase_conorm 1 4 (by decide), K23Superbase_conorm 2 3 (by decide),
      K23Superbase_conorm 2 4 (by decide), K23Superbase_conorm 3 4 (by decide)]
    norm_num
  have hbip : ∃ c : Fin 5 → Bool,
      ∀ i j : Fin 5, 0 < K23Superbase.conorm i j → c i ≠ c j := by
    refine ⟨![true, true, false, false, false], fun i j hpos => ?_⟩
    have hij : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (K23Superbase.v i)]
    rw [K23Superbase_conorm i j hij] at hpos
    fin_cases i <;> fin_cases j <;> simp at hpos ⊢
  have hCov : coveringRadiusSq K23Basis = 3 / 2 := by
    have h := (K23Superbase.coveringRadiusSq_eq_iff_bipartite hDet).mpr hbip
    rw [htot] at h; linarith
  have hLam : lambda1Sq (dualBasis K23Basis) = 2 / 3 := by
    apply le_antisymm
    · have h := K23Superbase.dualLambda1Sq_le_div_totalConorm (by omega) hDet
      rw [htot] at h; linarith
    · rw [le_lambda1Sq_iff (by omega)]
      intro z hz
      unfold latticePoint
      rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hDet, inv_gram_K23Basis]
      have hexp : dot (intCastVec z)
          ((((1 : ℝ) / 6) • !![4, 2, 2, 2; 2, 4, 1, 1; 2, 1, 4, 1; 2, 1, 1, 4]).mulVec
            (intCastVec z)) =
          (((2 * z 0 + z 1 + z 2 + z 3) ^ 2 +
            3 * (z 1) ^ 2 + 3 * (z 2) ^ 2 + 3 * (z 3) ^ 2 : ℤ) : ℝ) / 6 := by
        simp only [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        push_cast; ring
      rw [hexp]
      have hint : (4 : ℤ) ≤
          (2 * z 0 + z 1 + z 2 + z 3) ^ 2 + 3 * (z 1) ^ 2 + 3 * (z 2) ^ 2 + 3 * (z 3) ^ 2 := by
        let q : ℤ := (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2
        have hqnn : 0 ≤ q := by dsimp [q]; positivity
        by_cases hq2 : 2 ≤ q
        · dsimp [q] at hq2
          nlinarith [sq_nonneg (2 * z 0 + z 1 + z 2 + z 3)]
        · by_cases hq1 : q = 1
          · have hodd : ¬ (2 ∣ (2 * z 0 + z 1 + z 2 + z 3)) := by
              have hmod : (z 1 + z 2 + z 3) ^ 2 - q = 2 * (z 1 * z 2 + z 1 * z 3 + z 2 * z 3) := by
                dsimp [q]; ring
              intro ⟨k, hk⟩
              have hev : 2 ∣ (z 1 + z 2 + z 3) := ⟨k - z 0, by omega⟩
              rcases hev with ⟨m, hm⟩
              have hsq : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
              rw [hm, hsq, hq1] at hmod
              omega
            have hne : 2 * z 0 + z 1 + z 2 + z 3 ≠ 0 := fun h0 => hodd ⟨0, by omega⟩
            dsimp [q] at hq1
            nlinarith [sq_pos_of_ne_zero hne]
          · have hq0 : q = 0 := by omega
            have h1 : z 1 = 0 := by dsimp [q] at hq0; nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
            have h2 : z 2 = 0 := by dsimp [q] at hq0; nlinarith [sq_nonneg (z 1), sq_nonneg (z 3)]
            have h3 : z 3 = 0 := by dsimp [q] at hq0; nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
            have h0 : z 0 ≠ 0 := by
              intro h0; apply hz; funext i; fin_cases i <;> assumption
            rw [h1, h2, h3]
            nlinarith [sq_pos_of_ne_zero h0]
      have hR : (4 : ℝ) ≤
          (((2 * z 0 + z 1 + z 2 + z 3) ^ 2 +
            3 * (z 1) ^ 2 + 3 * (z 2) ^ 2 + 3 * (z 3) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hint
      linarith
  exact ⟨hDet, hCov, hLam, by rw [hCov, hLam]; norm_num⟩

/-- Scale- and basis-invariant 4D Hermite–dual invariant `(λ₁(Λ^*)²)⁴ (det B)²`. -/
noncomputable def simInv4 (B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (lambda1Sq (dualBasis B)) ^ 4 * (B.det) ^ 2

lemma Similar.simInv4_eq {B₁ B₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (h : Similar B₁ B₂) (hB₁ : IsUnit B₁.det) :
    simInv4 B₂ = simInv4 B₁ := by
  rcases h with ⟨c, Q, U, hc, hQ, hU, rfl⟩
  have hdual := dualBasis_of_similar hc hQ hU hB₁ rfl
  have hUinvT : IsUnit (U⁻¹ᵀ).det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    exact hU.ringInverse
  have hlam := lambda1Sq_of_similar (inv_pos.mpr hc) hQ hUinvT hdual
  have hQdet : Q.det ^ 2 = 1 := by
    have h1 := congr_arg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
    exact h1
  have hUdet : (U.map (Int.cast : ℤ → ℝ)).det ^ 2 = 1 := by
    have hcast : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det U).symm
    rw [hcast]
    rcases Int.isUnit_iff.mp hU with h1 | h1 <;> rw [h1] <;> norm_num
  have hBdet : (c • (Q * B₁ * U.map (Int.cast : ℤ → ℝ))).det ^ 2 = c ^ 8 * B₁.det ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul]
    calc (c ^ 4 * (Q.det * B₁.det * (U.map (Int.cast : ℤ → ℝ)).det)) ^ 2
        = c ^ 8 * Q.det ^ 2 * (U.map (Int.cast : ℤ → ℝ)).det ^ 2 * B₁.det ^ 2 := by ring
      _ = c ^ 8 * B₁.det ^ 2 := by rw [hQdet, hUdet]; ring
  unfold simInv4
  rw [hlam, hBdet]
  have hcne : c ≠ 0 := ne_of_gt hc
  field_simp [hcne]

private lemma det_D4Basis_sq : D4Basis.det ^ 2 = 4 := by
  unfold D4Basis
  rw [Matrix.det_transpose]
  have hdet : M4inv.det = 2 := by
    unfold M4inv
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.succAbove]
    norm_num
  rw [hdet]; norm_num

/-- All four canonical 4D extremal lattices (`ℤ⁴`, `A_3 ⊕ (2/√3)ℤ`, `K_{2,3}`, `D_4`) are
pairwise non-similar, separated by `simInv4` taking values `1 < 27/16 < 64/27 < 4`. -/
theorem extremals_4D_pairwise_not_similar :
    ¬ Similar (1 : Matrix (Fin 4) (Fin 4) ℝ) A3PlusZBasis ∧
    ¬ Similar (1 : Matrix (Fin 4) (Fin 4) ℝ) K23Basis ∧
    ¬ Similar (1 : Matrix (Fin 4) (Fin 4) ℝ) D4Basis ∧
    ¬ Similar A3PlusZBasis K23Basis ∧
    ¬ Similar A3PlusZBasis D4Basis ∧
    ¬ Similar K23Basis D4Basis := by
  have h1 : IsUnit (1 : Matrix (Fin 4) (Fin 4) ℝ).det := by simp
  have hI1 : simInv4 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    unfold simInv4
    have hdual : dualBasis (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by unfold dualBasis; simp
    rw [hdual, lambda1Sq_one (by omega), Matrix.det_one]
    norm_num
  have hIA : simInv4 A3PlusZBasis = 27 / 16 := by
    unfold simInv4
    rw [A3PlusZ_extremal.2.2.1, det_A3PlusZBasis_sq]
    norm_num
  have hIK : simInv4 K23Basis = 64 / 27 := by
    unfold simInv4
    rw [K23_extremal.2.2.1, det_K23Basis_sq]
    norm_num
  have hID : simInv4 D4Basis = 4 := by
    unfold simInv4
    rw [D4_extremal.2.2.1, det_D4Basis_sq]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := h.simInv4_eq h1; linarith
  · intro h; have := h.simInv4_eq h1; linarith
  · intro h; have := h.simInv4_eq h1; linarith
  · intro h; have := h.simInv4_eq isUnit_det_A3PlusZBasis; linarith
  · intro h; have := h.simInv4_eq isUnit_det_A3PlusZBasis; linarith
  · intro h; have := h.simInv4_eq isUnit_det_K23Basis; linarith

/-! ### 2. Part A: Half-Page `V(D_4)` Extremal Dichotomy (`DnCone_4D_extremal_dichotomy`) -/

private lemma eq_of_symm_quad_eq {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) (hC : Cᵀ = C) (h : ∀ x : Fin n → ℝ, dot x (A.mulVec x) = dot x (C.mulVec x)) :
    A = C := by
  have hsingle : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      dot (Pi.single i (1 : ℝ)) (M.mulVec (Pi.single j 1)) = M i j := by
    intro M i j
    simp [dot, Matrix.mulVec, dotProduct, Pi.single_apply]
  ext i j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  simp only [Matrix.mulVec_add, dot_add_left, dot_add_right, hsingle] at h1 h2 h3
  have hAij : A j i = A i j := by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply] using this
  have hCij : C j i = C i j := by
    have := congr_fun (congr_fun hC i) j
    simpa [Matrix.transpose_apply] using this
  linarith

/-- If `B` has quadratic form `∑_{0 ≤ i < j ≤ 4} w i j (Z_i - Z_j)²` with `w ≥ 0`,
then `superbaseVec B` is an `ObtuseSuperbase B`. -/
private lemma obtuseSuperbase_of_quad_4D {B : Matrix (Fin 4) (Fin 4) ℝ}
    (w : Fin 5 → Fin 5 → ℝ)
    (hnn : ∀ i j : Fin 5, i < j → 0 ≤ w i j)
    (hquad : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 5,
          w p.1 p.2 * (Fin.cons (α := fun _ => ℝ) 0 x p.1 - Fin.cons (α := fun _ => ℝ) 0 x p.2) ^ 2) :
    Nonempty (ObtuseSuperbase B) := by
  let c : Fin 5 → Fin 5 → ℝ := fun i j =>
    (-dot (superbaseVec B i) (superbaseVec B j)) - w i j
  have hUP5 : upperPairs 5 =
      {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
    decide
  have hzero : ∀ x : Fin 4 → ℝ,
      c 0 1 * (x 0) ^ 2 + c 0 2 * (x 1) ^ 2 + c 0 3 * (x 2) ^ 2 + c 0 4 * (x 3) ^ 2 +
      c 1 2 * (x 0 - x 1) ^ 2 + c 1 3 * (x 0 - x 2) ^ 2 + c 1 4 * (x 0 - x 3) ^ 2 +
      c 2 3 * (x 1 - x 2) ^ 2 + c 2 4 * (x 1 - x 3) ^ 2 + c 3 4 * (x 2 - x 3) ^ 2 = 0 := by
    intro x
    have h1 := sqNorm_mulVec_eq_sum_upperPairs_superbase B x
    have h2 := hquad x
    rw [hUP5] at h1 h2
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and]
      at h1 h2
    have hc0 : Fin.cons (α := fun _ => ℝ) 0 x 0 = 0 := rfl
    have hc1 : Fin.cons (α := fun _ => ℝ) 0 x 1 = x 0 := rfl
    have hc2 : Fin.cons (α := fun _ => ℝ) 0 x 2 = x 1 := rfl
    have hc3 : Fin.cons (α := fun _ => ℝ) 0 x 3 = x 2 := rfl
    have hc4 : Fin.cons (α := fun _ => ℝ) 0 x 4 = x 3 := rfl
    rw [hc0, hc1, hc2, hc3, hc4] at h1 h2
    simp only [zero_sub, neg_sq] at h1 h2
    dsimp only [c]
    linarith
  have he0 := hzero ![1, 0, 0, 0]
  have he1 := hzero ![0, 1, 0, 0]
  have he2 := hzero ![0, 0, 1, 0]
  have he3 := hzero ![0, 0, 0, 1]
  have he01 := hzero ![1, 1, 0, 0]
  have he02 := hzero ![1, 0, 1, 0]
  have he03 := hzero ![1, 0, 0, 1]
  have he12 := hzero ![0, 1, 1, 0]
  have he13 := hzero ![0, 1, 0, 1]
  have he23 := hzero ![0, 0, 1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at he0 he1 he2 he3 he01 he02 he03 he12 he13 he23
  have hc12 : c 1 2 = 0 := by linarith
  have hc13 : c 1 3 = 0 := by linarith
  have hc14 : c 1 4 = 0 := by linarith
  have hc23 : c 2 3 = 0 := by linarith
  have hc24 : c 2 4 = 0 := by linarith
  have hc34 : c 3 4 = 0 := by linarith
  have hc01 : c 0 1 = 0 := by linarith
  have hc02 : c 0 2 = 0 := by linarith
  have hc03 : c 0 3 = 0 := by linarith
  have hc04 : c 0 4 = 0 := by linarith
  refine ⟨⟨superbaseVec B, superbaseVec_succ B, sum_superbaseVec B, fun i j hij => ?_⟩⟩
  have hlt_le : ∀ a b : Fin 5, a < b → dot (superbaseVec B a) (superbaseVec B b) ≤ 0 := by
    intro a b hab
    have hc_eq : c a b = 0 := by
      fin_cases a <;> fin_cases b
      all_goals first
        | (exfalso; revert hab; decide)
        | exact hc01 | exact hc02 | exact hc03 | exact hc04
        | exact hc12 | exact hc13 | exact hc14 | exact hc23 | exact hc24 | exact hc34
    have hnnab : 0 ≤ w a b := hnn a b hab
    dsimp only [c] at hc_eq
    linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_le i j hlt
  · rw [dot_comm]; exact hlt_le j i hgt

/-- Reusable unimodular transition: if `M(ℤ⁴) = D₄^*` and `L(D₄^*) = ℤ⁴` with inverse `Linv`,
then there exists `U ∈ GL₄(ℤ)` such that `M * U_ℝ = Linv`. -/
private lemma exists_unimodular_of_DnDual_iso
    {M L Linv : Matrix (Fin 4) (Fin 4) ℝ}
    (hMem : ∀ z : Fin 4 → ℤ, IsInDnDual (M.mulVec (intCastVec z)))
    (hSurj : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M.mulVec (intCastVec z) = w)
    (hLLinv : L * Linv = 1)
    (hL_int : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∀ i : Fin 4, ∃ k : ℤ, L.mulVec w i = (k : ℝ))
    (hLinv_mem : ∀ z : Fin 4 → ℤ, IsInDnDual (Linv.mulVec (intCastVec z))) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det ∧ M * U.map (Int.cast : ℤ → ℝ) = Linv := by
  have hUcol : ∀ j : Fin 4, ∃ z : Fin 4 → ℤ,
      M.mulVec (intCastVec z) = Linv.mulVec (intCastVec (Pi.single j 1)) :=
    fun j => hSurj _ (hLinv_mem (Pi.single j 1))
  let U : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => Classical.choose (hUcol j) i
  have hMU : M * U.map (Int.cast : ℤ → ℝ) = Linv := by
    ext i j
    have hspec := congr_fun (Classical.choose_spec (hUcol j)) i
    have h1 : (M * U.map (Int.cast : ℤ → ℝ)) i j =
        M.mulVec (intCastVec (Classical.choose (hUcol j))) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, intCastVec, U]
    have h2 : Linv.mulVec (intCastVec (Pi.single j 1)) i = Linv i j := by
      simp [Matrix.mulVec, dotProduct, intCastVec, Pi.single_apply]
    rw [h1, hspec, h2]
  have hVcol : ∀ j i : Fin 4, ∃ k : ℤ,
      L.mulVec (M.mulVec (intCastVec (Pi.single j 1))) i = (k : ℝ) :=
    fun j i => hL_int _ (hMem (Pi.single j 1)) i
  let V : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => Classical.choose (hVcol j i)
  have hVeq : V.map (Int.cast : ℤ → ℝ) = L * M := by
    ext i j
    have hspec := Classical.choose_spec (hVcol j i)
    have h1 : (L * M) i j = L.mulVec (M.mulVec (intCastVec (Pi.single j 1))) i := by
      rw [Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, intCastVec, Pi.single_apply]
    simp only [Matrix.map_apply, V, Matrix.of_apply]
    rw [h1]
    exact hspec.symm
  have hVU_cast : (V * U).map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin 4) (Fin 4) ℤ).map Int.cast := by
    rw [map_intCast_mul, hVeq, Matrix.mul_assoc, hMU, hLLinv, map_intCast_one]
  have hVU : V * U = 1 := by
    ext i j
    exact Int.cast_injective (congr_fun (congr_fun hVU_cast i) j)
  have hUdet : IsUnit U.det := by
    have hdet : V.det * U.det = 1 := by
      have := congr_arg Matrix.det hVU
      simpa [Matrix.det_mul, Matrix.det_one] using this
    exact isUnit_iff_exists_inv.mpr ⟨V.det, by rw [mul_comm]; exact hdet⟩
  exact ⟨U, hUdet, hMU⟩

/-- Lemma 1 (Disjoint double-edge `⟹ Similar B D4Basis`):
In a 4D `V(D_4)` extremal lattice (`λ₁^*² = 4/S`), if two disjoint pairs `{i, j}` and `{k, l}`
covering `Fin 4` each have both `pPlus > 0` and `pMinus > 0`, then `Similar B D4Basis`. -/
private lemma DnCone_4D_similar_D4_of_disjoint_double_edge
    {B M : Matrix (Fin 4) (Fin 4) ℝ} {pPlus pMinus : Fin 4 → Fin 4 → ℝ}
    (hB : IsUnit B.det) (hM : IsUnit M.det)
    (hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j)
    (hMem : ∀ z : Fin 4 → ℤ, IsInDnDual (M.mulVec (intCastVec z)))
    (hSurj : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M.mulVec (intCastVec z) = w)
    (hQuad : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2))
    (hSpos : 0 < ∑ p ∈ upperPairs 4, (pPlus p.1 p.2 + pMinus p.1 p.2))
    (hlam : lambda1Sq (dualBasis B) =
      4 / (∑ p ∈ upperPairs 4, (pPlus p.1 p.2 + pMinus p.1 p.2)))
    {i j k l : Fin 4} (hij : i < j) (hkl : k < l)
    (hdisj : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l)
    (hpi : 0 < pPlus i j) (hmi : 0 < pMinus i j)
    (hpk : 0 < pPlus k l) (hmk : 0 < pMinus k l) :
    Similar B D4Basis := by
  let S : ℝ := ∑ p ∈ upperPairs 4, (pPlus p.1 p.2 + pMinus p.1 p.2)
  let e : Fin 4 → (Fin 4 → ℝ) := fun r => Pi.single r 1
  let H : Matrix (Fin 4) (Fin 4) ℝ :=
    ∑ p ∈ upperPairs 4,
      (pPlus p.1 p.2 • Matrix.vecMulVec (e p.1 + e p.2) (e p.1 + e p.2) +
       pMinus p.1 p.2 • Matrix.vecMulVec (e p.1 - e p.2) (e p.1 - e p.2))
  have hH_symm : Hᵀ = H := by
    ext r s
    simp only [H, Matrix.transpose_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hdot_vMv : ∀ (v y : Fin 4 → ℝ),
      dot y ((Matrix.vecMulVec v v).mulVec y) = (dot v y) ^ 2 := by
    intro v y
    unfold dot Matrix.mulVec dotProduct Matrix.vecMulVec
    simp only [Matrix.of_apply, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hH_quad : ∀ y : Fin 4 → ℝ,
      dot y (H.mulVec y) =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (y p.1 + y p.2) ^ 2 + pMinus p.1 p.2 * (y p.1 - y p.2) ^ 2) := by
    intro y
    have hmv : H.mulVec y =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 • ((Matrix.vecMulVec (e p.1 + e p.2) (e p.1 + e p.2)).mulVec y) +
           pMinus p.1 p.2 • ((Matrix.vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)).mulVec y)) := by
      funext r
      simp only [H, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_apply, Pi.add_apply,
        Pi.smul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun s _ => by ring
    rw [hmv, dot_sum_right]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dot_add_right, dot_smul_right, dot_smul_right, hdot_vMv, hdot_vMv]
    have hde : ∀ r : Fin 4, dot (e r) y = y r := fun r => by
      simp [dot, e, Pi.single_apply]
    rw [dot_add_left, dot_sub_left, hde, hde]
  have hgram_eq : gram B = Mᵀ * H * M := by
    refine eq_of_symm_quad_eq (by simp [gram, Matrix.transpose_mul])
      (by simp [Matrix.transpose_mul, Matrix.mul_assoc, hH_symm]) fun x => ?_
    rw [← sqNorm_mulVec_eq_dot_gram, hQuad x, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      dot_mulVec, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, hH_quad (M.mulVec x)]
  -- Set `A := B * M⁻¹`, so `Aᵀ * A = H` and `IsUnit H.det`
  let A : Matrix (Fin 4) (Fin 4) ℝ := B * M⁻¹
  have hA : IsUnit A.det := by
    dsimp [A]; rw [Matrix.det_mul]; exact hB.mul (isUnit_det_inv hM)
  have hAtA : Aᵀ * A = H := by
    calc Aᵀ * A = (M⁻¹)ᵀ * (gram B) * M⁻¹ := by
          simp [A, gram, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (M⁻¹)ᵀ * (Mᵀ * H * M) * M⁻¹ := by rw [hgram_eq]
      _ = ((M * M⁻¹)ᵀ) * H * (M * M⁻¹) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = H := by rw [Matrix.mul_nonsing_inv M hM, Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one]
  have hH_det : IsUnit H.det := by
    rw [← hAtA, Matrix.det_mul, Matrix.det_transpose]; exact hA.mul hA
  have hGinv_eq : (gram B)⁻¹ = M⁻¹ * H⁻¹ * (Mᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc gram B * (M⁻¹ * H⁻¹ * (Mᵀ)⁻¹)
        = (Mᵀ * H * M) * (M⁻¹ * H⁻¹ * (Mᵀ)⁻¹) := by rw [hgram_eq]
      _ = Mᵀ * H * (M * M⁻¹) * H⁻¹ * (Mᵀ)⁻¹ := by simp [Matrix.mul_assoc]
      _ = Mᵀ * (H * H⁻¹) * (Mᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Mᵀ * (Mᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv H hH_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv Mᵀ (isUnit_det_transpose hM)
  -- Every ray `e_a ± e_b` (`a < b`) satisfies `4 / S ≤ dot (e_a ± e_b) (H⁻¹ (e_a ± e_b))`
  have hray_ge : ∀ (a b : Fin 4), a ≠ b →
      4 / S ≤ dot (e a + e b) (H⁻¹.mulVec (e a + e b)) ∧
      4 / S ≤ dot (e a - e b) (H⁻¹.mulVec (e a - e b)) := by
    intro a b hab
    have hint : ∀ (r : Fin 4),
        (∃ m : ℤ, (m : ℝ) = M a r + M b r) ∧ (∃ m : ℤ, (m : ℝ) = M a r - M b r) := by
      intro r
      have hcol := hMem (Pi.single r 1)
      have hval : ∀ s : Fin 4, M.mulVec (intCastVec (Pi.single r 1)) s = M s r := fun s => by
        simp [Matrix.mulVec, dotProduct, intCastVec, Pi.single_apply]
      rcases hcol with hInt | hHalf
      · obtain ⟨ma, hma⟩ := hInt a; obtain ⟨mb, hmb⟩ := hInt b
        rw [hval a] at hma; rw [hval b] at hmb
        exact ⟨⟨ma + mb, by rw [hma, hmb]; push_cast; ring⟩,
               ⟨ma - mb, by rw [hma, hmb]; push_cast; ring⟩⟩
      · obtain ⟨ma, hma⟩ := hHalf a; obtain ⟨mb, hmb⟩ := hHalf b
        rw [hval a] at hma; rw [hval b] at hmb
        exact ⟨⟨ma + mb + 1, by rw [hma, hmb]; push_cast; ring⟩,
               ⟨ma - mb, by rw [hma, hmb]; push_cast; ring⟩⟩
    let zp : Fin 4 → ℤ := fun r => Classical.choose (hint r).1
    let zm : Fin 4 → ℤ := fun r => Classical.choose (hint r).2
    have hzp_eq : intCastVec zp = Mᵀ.mulVec (e a + e b) := by
      funext r
      have hspec := Classical.choose_spec (hint r).1
      simp only [intCastVec, zp, hspec, Matrix.mulVec, dotProduct, e, Pi.add_apply,
        Pi.single_apply, Matrix.transpose_apply]
      have hsum : ∀ u : Fin 4,
          ∑ x : Fin 4, M x r * ((if x = a then (1 : ℝ) else 0) + (if x = b then 1 else 0)) =
          M a r + M b r := fun _ => by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single a (fun x _ hxa => by simp [hxa]) (by simp),
          Finset.sum_eq_single b (fun x _ hxb => by simp [hxb]) (by simp)]
        simp
      exact (hsum r).symm
    have hzm_eq : intCastVec zm = Mᵀ.mulVec (e a - e b) := by
      funext r
      have hspec := Classical.choose_spec (hint r).2
      simp only [intCastVec, zm, hspec, Matrix.mulVec, dotProduct, e, Pi.sub_apply,
        Pi.single_apply, Matrix.transpose_apply]
      have hsum :
          ∑ x : Fin 4, M x r * ((if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0)) =
          M a r - M b r := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single a (fun x _ hxa => by simp [hxa]) (by simp),
          Finset.sum_eq_single b (fun x _ hxb => by simp [hxb]) (by simp)]
        simp
      exact hsum.symm
    have hzp_ne : zp ≠ 0 := by
      intro h0
      have h1 := hzp_eq
      rw [h0, intCastVec_zero] at h1
      have h2 := mulVec_injective_of_isUnit_det (isUnit_det_transpose hM)
        (h1.symm.trans (Matrix.mulVec_zero Mᵀ).symm)
      have := congr_fun h2 a
      simp [e, hab] at this
    have hzm_ne : zm ≠ 0 := by
      intro h0
      have h1 := hzm_eq
      rw [h0, intCastVec_zero] at h1
      have h2 := mulVec_injective_of_isUnit_det (isUnit_det_transpose hM)
        (h1.symm.trans (Matrix.mulVec_zero Mᵀ).symm)
      have := congr_fun h2 a
      simp [e, hab] at this
    have hquad_pull : ∀ (v : Fin 4 → ℝ),
        dot (Mᵀ.mulVec v) ((gram B)⁻¹.mulVec (Mᵀ.mulVec v)) = dot v (H⁻¹.mulVec v) := by
      intro v
      calc dot (Mᵀ.mulVec v) ((gram B)⁻¹.mulVec (Mᵀ.mulVec v))
          = dot (Mᵀ.mulVec v) ((M⁻¹ * H⁻¹ * (Mᵀ)⁻¹ * Mᵀ).mulVec v) := by
              rw [hGinv_eq, Matrix.mulVec_mulVec]
        _ = dot (Mᵀ.mulVec v) ((M⁻¹ * H⁻¹).mulVec v) := by
              rw [Matrix.mul_assoc (M⁻¹ * H⁻¹),
                Matrix.nonsing_inv_mul Mᵀ (isUnit_det_transpose hM), Matrix.mul_one]
        _ = dot v ((M * (M⁻¹ * H⁻¹)).mulVec v) := by
              rw [dot_comm, dot_mulVec, Matrix.transpose_transpose, Matrix.mulVec_mulVec, dot_comm]
        _ = dot v (H⁻¹.mulVec v) := by
              rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.one_mul]
    have hlp := lambda1Sq_le (dualBasis B) hzp_ne
    have hlm := lambda1Sq_le (dualBasis B) hzm_ne
    unfold latticePoint at hlp hlm
    rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hB, hzp_eq, hquad_pull, hlam] at hlp
    rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hB, hzm_eq, hquad_pull, hlam] at hlm
    exact ⟨hlp, hlm⟩
  -- Trace identity: `∑_{p} (pPlus * r_+(p) + pMinus * r_-(p)) = 4`
  have htr_id : ∑ p ∈ upperPairs 4,
      (pPlus p.1 p.2 * dot (e p.1 + e p.2) (H⁻¹.mulVec (e p.1 + e p.2)) +
       pMinus p.1 p.2 * dot (e p.1 - e p.2) (H⁻¹.mulVec (e p.1 - e p.2))) = 4 := by
    have h4 : (4 : ℝ) = Matrix.trace (H⁻¹ * H) := by
      rw [Matrix.nonsing_inv_mul H hH_det]; simp [Matrix.trace]
    rw [h4]
    dsimp only [H]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_mul_vecMulVec, trace_mul_vecMulVec]
  -- Every active ray attains exact equality `dot (e_a ± e_b) (H⁻¹ (e_a ± e_b)) = 4 / S`
  have hdiff0 : ∑ p ∈ upperPairs 4,
      (pPlus p.1 p.2 * (dot (e p.1 + e p.2) (H⁻¹.mulVec (e p.1 + e p.2)) - 4 / S) +
       pMinus p.1 p.2 * (dot (e p.1 - e p.2) (H⁻¹.mulVec (e p.1 - e p.2)) - 4 / S)) = 0 := by
    have hsplit : ∑ p ∈ upperPairs 4,
        (pPlus p.1 p.2 * (dot (e p.1 + e p.2) (H⁻¹.mulVec (e p.1 + e p.2)) - 4 / S) +
         pMinus p.1 p.2 * (dot (e p.1 - e p.2) (H⁻¹.mulVec (e p.1 - e p.2)) - 4 / S)) =
        (∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * dot (e p.1 + e p.2) (H⁻¹.mulVec (e p.1 + e p.2)) +
           pMinus p.1 p.2 * dot (e p.1 - e p.2) (H⁻¹.mulVec (e p.1 - e p.2)))) -
        S * (4 / S) := by
      dsimp only [S]
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hsplit, htr_id]
    have hSne : S ≠ 0 := ne_of_gt hSpos
    field_simp [hSne]; ring
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun p hp => by
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
    have hge := hray_ge p.1 p.2 hne
    exact add_nonneg (mul_nonneg (hnn p.1 p.2).1 (sub_nonneg.mpr hge.1))
      (mul_nonneg (hnn p.1 p.2).2 (sub_nonneg.mpr hge.2))).mp hdiff0
  have hpair_eq : ∀ {a b : Fin 4}, a < b → 0 < pPlus a b → 0 < pMinus a b →
      H⁻¹ a a + H⁻¹ b b = 4 / S := by
    intro a b hab hp hm
    have hz := hterm_zero (a, b) (mem_upperPairs.mpr hab)
    have hge := hray_ge a b (ne_of_lt hab)
    have ht1 : 0 ≤ pPlus a b * (dot (e a + e b) (H⁻¹.mulVec (e a + e b)) - 4 / S) :=
      mul_nonneg (le_of_lt hp) (sub_nonneg.mpr hge.1)
    have ht2 : 0 ≤ pMinus a b * (dot (e a - e b) (H⁻¹.mulVec (e a - e b)) - 4 / S) :=
      mul_nonneg (le_of_lt hm) (sub_nonneg.mpr hge.2)
    have hz1 : pPlus a b * (dot (e a + e b) (H⁻¹.mulVec (e a + e b)) - 4 / S) = 0 := by linarith
    have hz2 : pMinus a b * (dot (e a - e b) (H⁻¹.mulVec (e a - e b)) - 4 / S) = 0 := by linarith
    have heq1 : dot (e a + e b) (H⁻¹.mulVec (e a + e b)) = 4 / S := by
      rcases mul_eq_zero.mp hz1 with h0 | h0 <;> linarith
    have heq2 : dot (e a - e b) (H⁻¹.mulVec (e a - e b)) = 4 / S := by
      rcases mul_eq_zero.mp hz2 with h0 | h0 <;> linarith
    have hsingle : ∀ r s : Fin 4, dot (e r) (H⁻¹.mulVec (e s)) = H⁻¹ r s := fun r s => by
      simp [dot, e, Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dot_add_left, dot_add_right,
      dot_sub_left, dot_sub_right, hsingle] at heq1 heq2
    linarith
  have htr_Hinv : Matrix.trace H⁻¹ = 8 / S := by
    have hij_eq := hpair_eq hij hpi hmi
    have hkl_eq := hpair_eq hkl hpk hmk
    have hperm : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp
      · simp [ne_of_lt hkl]
      · simp [hdisj.2.2.1, hdisj.2.2.2]
      · simp [ne_of_lt hij, hdisj.1, hdisj.2.1]
    have hsum : Matrix.trace H⁻¹ = H⁻¹ i i + H⁻¹ j j + H⁻¹ k k + H⁻¹ l l := by
      unfold Matrix.trace Matrix.diag
      rw [← hperm, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [ne_of_lt hkl]
      · simp [hdisj.2.2.1, hdisj.2.2.2]
      · simp [ne_of_lt hij, hdisj.1, hdisj.2.1]
    rw [hsum, show H⁻¹ i i + H⁻¹ j j + H⁻¹ k k + H⁻¹ l l =
        (H⁻¹ i i + H⁻¹ j j) + (H⁻¹ k k + H⁻¹ l l) by ring, hij_eq, hkl_eq]
    ring
  have htr_H : Matrix.trace H = 2 * S := by
    dsimp only [H, S]
    rw [Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have htr_p : Matrix.trace (Matrix.vecMulVec (e p.1 + e p.2) (e p.1 + e p.2)) = 2 := by
      unfold Matrix.trace Matrix.diag Matrix.vecMulVec
      simp only [Matrix.of_apply, Pi.add_apply, e, Pi.single_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase p.1).erase p.2,
          ((if x = p.1 then (1 : ℝ) else 0) + (if x = p.2 then 1 else 0)) *
          ((if x = p.1 then 1 else 0) + (if x = p.2 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx2 := (Finset.mem_erase.mp hx).1
          have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx1, hx2]
      rw [hrest]; simp [hne, hne.symm]; norm_num
    have htr_m : Matrix.trace (Matrix.vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)) = 2 := by
      unfold Matrix.trace Matrix.diag Matrix.vecMulVec
      simp only [Matrix.of_apply, Pi.sub_apply, e, Pi.single_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase p.1).erase p.2,
          ((if x = p.1 then (1 : ℝ) else 0) - (if x = p.2 then 1 else 0)) *
          ((if x = p.1 then 1 else 0) - (if x = p.2 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx2 := (Finset.mem_erase.mp hx).1
          have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx1, hx2]
      rw [hrest]; simp [hne, hne.symm]; norm_num
    rw [htr_p, htr_m]; ring
  -- Frobenius completion of the square: `Y = A - (S/2) • (Aᵀ)⁻¹` has `tr(Yᵀ Y) = 0`, so `H = (S/2) • 1`!
  let c : ℝ := S / 2
  let Y : Matrix (Fin 4) (Fin 4) ℝ := A - c • (Aᵀ)⁻¹
  have hHinv_A : H⁻¹ = A⁻¹ * (Aᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← hAtA, Matrix.mul_assoc, ← Matrix.mul_assoc A A⁻¹, Matrix.mul_nonsing_inv A hA,
      Matrix.one_mul, Matrix.mul_nonsing_inv Aᵀ (isUnit_det_transpose hA)]
  have hYtY : Yᵀ * Y = H - (2 * c) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + (c ^ 2) • H⁻¹ := by
    have hAinv_T : ((Aᵀ)⁻¹)ᵀ = A⁻¹ := by
      rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    dsimp only [Y]
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hAinv_T, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq, hAtA, Matrix.mul_nonsing_inv Aᵀ (isUnit_det_transpose hA),
      Matrix.nonsing_inv_mul A hA, ← hHinv_A]
    ext r s; simp [two_mul]; ring
  have htr_YtY : Matrix.trace (Yᵀ * Y) = 0 := by
    rw [hYtY, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr_H, htr_Hinv]
    have htr1 : Matrix.trace (1 : Matrix (Fin 4) (Fin 4) ℝ) = 4 := by simp [Matrix.trace]
    rw [htr1]
    dsimp only [c]
    field_simp [ne_of_gt hSpos]; ring
  have hY0 : Y = 0 := by
    have hsum : Matrix.trace (Yᵀ * Y) = ∑ r : Fin 4, ∑ s : Fin 4, (Y s r) ^ 2 := by
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Matrix.mul_apply, sq]
    rw [hsum] at htr_YtY
    have hrows := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun s _ => sq_nonneg (Y s r)).mp htr_YtY
    ext s r
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ => sq_nonneg (Y s' r)).mp
      (hrows r (Finset.mem_univ r)) s (Finset.mem_univ s)
    exact sq_eq_zero_iff.mp hcol
  have hH_scalar : H = c • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    have hAeq : A = c • (Aᵀ)⁻¹ := sub_eq_zero.mp hY0
    calc H = Aᵀ * A := hAtA.symm
      _ = Aᵀ * (c • (Aᵀ)⁻¹) := by conv_lhs => rhs; rw [hAeq]
      _ = c • (Aᵀ * (Aᵀ)⁻¹) := Matrix.mul_smul _ _ _
      _ = c • 1 := by rw [Matrix.mul_nonsing_inv Aᵀ (isUnit_det_transpose hA)]
  -- Convert `gram B = (S/2) • (Mᵀ * M)` to `Similar D4Basis B` via `M4` and `Q2`!
  have hM4inv_int : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∀ r : Fin 4, ∃ m : ℤ, M4inv.mulVec w r = (m : ℝ) := by
    intro w hw r
    obtain ⟨z, hz⟩ := exists_int_M4_mulVec_of_DnDual hw
    refine ⟨z r, ?_⟩
    have h1 : M4inv.mulVec w = intCastVec z := by
      rw [← hz, Matrix.mulVec_mulVec, M4inv_mul_M4, Matrix.one_mulVec]
    rw [h1]; rfl
  obtain ⟨U1, hU1, hMU1⟩ := exists_unimodular_of_DnDual_iso hMem hSurj M4inv_mul_M4
    hM4inv_int M4_mulVec_mem_DnDual
  -- `M * U1_ℝ = M4`, so `M = M4 * (U1⁻¹)_ℝ`
  let W : Matrix (Fin 4) (Fin 4) ℤ := U1⁻¹
  have hW : IsUnit W.det := by dsimp [W]; rw [Matrix.det_nonsing_inv]; exact hU1.ringInverse
  have hMW : M = M4 * W.map (Int.cast : ℤ → ℝ) := by
    have hcast : U1.map (Int.cast : ℤ → ℝ) * W.map (Int.cast : ℤ → ℝ) = 1 := by
      rw [← map_intCast_mul, Matrix.mul_nonsing_inv U1 hU1, map_intCast_one]
    calc M = M * (U1.map (Int.cast : ℤ → ℝ) * W.map (Int.cast : ℤ → ℝ)) := by rw [hcast, Matrix.mul_one]
      _ = M4 * W.map (Int.cast : ℤ → ℝ) := by rw [← Matrix.mul_assoc, hMU1]
  -- Explicit unimodular `U0` satisfying `M4ᵀ * M4 = (1/2) • (U0ᵀ * gram D4Basis * U0)`!
  let U0 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![-1, 1, 0, 0;
        1, 0, 0, -1;
        0, 0, 1, 0;
        0, -1, 0, 0]
  have hU0 : IsUnit U0.det := by
    have hdet : U0.det = 1 := by decide
    rw [hdet]; exact isUnit_one
  have hM4_gram : M4ᵀ * M4 =
      ((1 : ℝ) / 2) • ((U0.map (Int.cast : ℤ → ℝ))ᵀ * gram D4Basis * U0.map (Int.cast : ℤ → ℝ)) := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [M4, D4Basis, M4inv, gram, U0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hsim : Similar D4Basis B := by
    rw [similar_iff_gram D4_extremal.1 hB]
    refine ⟨Real.sqrt (S / 4), U0 * W, Real.sqrt_pos.mpr (by linarith),
      by rw [Matrix.det_mul]; exact hU0.mul hW, ?_⟩
    rw [Real.sq_sqrt (by linarith), hgram_eq, hH_scalar, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hMW, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M4ᵀ M4,
      hM4_gram, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_intCast_mul,
      Matrix.transpose_mul]
    have hc4 : c * (1 / 2) = S / 4 := by dsimp [c]; ring
    rw [hc4]
    simp only [Matrix.mul_assoc]
  exact hsim.symm

/-- Explicit map `L1 : D₄^* → ℤ⁴` sending the 6 star rays `y_0 ± y_j` (`j = 1, 2, 3`) to `K_{2,3}`. -/
private def L1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 0, 0;
     1, 1, 0, 0;
     1, 0, 1, 0;
     1, 0, 0, 1]

private noncomputable def L1inv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 0, 0;
    -1 / 2, 1, 0, 0;
    -1 / 2, 0, 1, 0;
    -1 / 2, 0, 0, 1]

private lemma L1_mul_L1inv : L1 * L1inv = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [L1, L1inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Lemma 2a: If only the 6 star rays `{0, 1}, {0, 2}, {0, 3}` are active, then `IsVoronoiFirstKind B`. -/
private lemma DnCone_4D_voronoiFirstKind_of_star
    {B M : Matrix (Fin 4) (Fin 4) ℝ} {pPlus pMinus : Fin 4 → Fin 4 → ℝ}
    (hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j)
    (hMem : ∀ z : Fin 4 → ℤ, IsInDnDual (M.mulVec (intCastVec z)))
    (hSurj : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M.mulVec (intCastVec z) = w)
    (hQuad : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2))
    (h12 : pPlus 1 2 = 0 ∧ pMinus 1 2 = 0)
    (h13 : pPlus 1 3 = 0 ∧ pMinus 1 3 = 0)
    (h23 : pPlus 2 3 = 0 ∧ pMinus 2 3 = 0) :
    IsVoronoiFirstKind B := by
  have hL1_int : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∀ i : Fin 4, ∃ k : ℤ, L1.mulVec w i = (k : ℝ) := by
    intro w hw i
    rcases hw with hInt | hHalf
    · let k : Fin 4 → ℤ := fun r => Classical.choose (hInt r)
      have hk : ∀ r, w r = (k r : ℝ) := fun r => Classical.choose_spec (hInt r)
      fin_cases i
      · refine ⟨2 * k 0, ?_⟩; simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
      · refine ⟨k 0 + k 1, ?_⟩; simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
      · refine ⟨k 0 + k 2, ?_⟩; simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
      · refine ⟨k 0 + k 3, ?_⟩; simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
    · let k : Fin 4 → ℤ := fun r => Classical.choose (hHalf r)
      have hk : ∀ r, w r = (k r : ℝ) + 1 / 2 := fun r => Classical.choose_spec (hHalf r)
      fin_cases i
      · refine ⟨2 * k 0 + 1, ?_⟩
        simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
      · refine ⟨k 0 + k 1 + 1, ?_⟩
        simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
      · refine ⟨k 0 + k 2 + 1, ?_⟩
        simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
      · refine ⟨k 0 + k 3 + 1, ?_⟩
        simp [L1, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
  have hL1inv_mem : ∀ z : Fin 4 → ℤ, IsInDnDual (L1inv.mulVec (intCastVec z)) := by
    intro z
    rcases Int.even_or_odd (z 0) with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; intro i; fin_cases i
      · refine ⟨q, ?_⟩; simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 1 - q, ?_⟩; simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 2 - q, ?_⟩; simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 3 - q, ?_⟩; simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
    · right; intro i; fin_cases i
      · refine ⟨q, ?_⟩; simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 1 - q - 1, ?_⟩
        simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 2 - q - 1, ?_⟩
        simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 3 - q - 1, ?_⟩
        simp [L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
  obtain ⟨U, hU, hMU⟩ := exists_unimodular_of_DnDual_iso hMem hSurj L1_mul_L1inv hL1_int hL1inv_mem
  refine ⟨U, hU, ?_⟩
  let w : Fin 5 → Fin 5 → ℝ :=
    !![0, 0, pPlus 0 1, pPlus 0 2, pPlus 0 3;
       0, 0, pMinus 0 1, pMinus 0 2, pMinus 0 3;
       0, 0, 0, 0, 0;
       0, 0, 0, 0, 0;
       0, 0, 0, 0, 0]
  refine obtuseSuperbase_of_quad_4D w ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; revert hij; decide)
      | (simp [w, (hnn 0 1).1, (hnn 0 1).2, (hnn 0 2).1, (hnn 0 2).2, (hnn 0 3).1, (hnn 0 3).2])
  · intro x
    have h1 : (B * U.map (Int.cast : ℤ → ℝ)).mulVec x = B.mulVec ((U.map (Int.cast : ℤ → ℝ)).mulVec x) := by
      rw [Matrix.mulVec_mulVec]
    rw [h1, hQuad]
    have hMvec : M.mulVec ((U.map (Int.cast : ℤ → ℝ)).mulVec x) = L1inv.mulVec x := by
      rw [Matrix.mulVec_mulVec, hMU]
    rw [hMvec]
    have hUP4 : upperPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hUP5 : upperPairs 5 =
        {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
      decide
    rw [hUP4, hUP5]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and,
      h12.1, h12.2, h13.1, h13.2, h23.1, h23.2, zero_mul, add_zero]
    have hc0 : Fin.cons (α := fun _ => ℝ) 0 x 0 = 0 := rfl
    have hc1 : Fin.cons (α := fun _ => ℝ) 0 x 1 = x 0 := rfl
    have hc2 : Fin.cons (α := fun _ => ℝ) 0 x 2 = x 1 := rfl
    have hc3 : Fin.cons (α := fun _ => ℝ) 0 x 3 = x 2 := rfl
    have hc4 : Fin.cons (α := fun _ => ℝ) 0 x 4 = x 3 := rfl
    rw [hc0, hc1, hc2, hc3, hc4]
    simp [w, L1inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- Explicit map `L2 : D₄^* → ℤ⁴` sending the 6 cross rays
`{y_0 ± y_2, y_0 ± y_3, y_1 + y_2, y_1 + y_3}` to `K_{2,3}`. -/
private def L2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1,  0, 1, 0;
     -1,  0, 0, 1;
     -2,  0, 0, 0;
     -1, -1, 0, 0]

private noncomputable def L2inv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1 / 2,  0;
     0, 0,  1 / 2, -1;
     1, 0, -1 / 2,  0;
     0, 1, -1 / 2,  0]

private lemma L2_mul_L2inv : L2 * L2inv = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [L2, L2inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Lemma 2b: If only `{y_0 ± y_2, y_0 ± y_3, y_1 + y_2, y_1 + y_3}` are active,
then `IsVoronoiFirstKind B`. -/
private lemma DnCone_4D_voronoiFirstKind_of_cross
    {B M : Matrix (Fin 4) (Fin 4) ℝ} {pPlus pMinus : Fin 4 → Fin 4 → ℝ}
    (hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j)
    (hMem : ∀ z : Fin 4 → ℤ, IsInDnDual (M.mulVec (intCastVec z)))
    (hSurj : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M.mulVec (intCastVec z) = w)
    (hQuad : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2))
    (h01 : pPlus 0 1 = 0 ∧ pMinus 0 1 = 0)
    (h23 : pPlus 2 3 = 0 ∧ pMinus 2 3 = 0)
    (h12m : pMinus 1 2 = 0) (h13m : pMinus 1 3 = 0) :
    IsVoronoiFirstKind B := by
  have hL2_int : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∀ i : Fin 4, ∃ k : ℤ, L2.mulVec w i = (k : ℝ) := by
    intro w hw i
    rcases hw with hInt | hHalf
    · let k : Fin 4 → ℤ := fun r => Classical.choose (hInt r)
      have hk : ∀ r, w r = (k r : ℝ) := fun r => Classical.choose_spec (hInt r)
      fin_cases i
      · refine ⟨-k 0 + k 2, ?_⟩; simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
      · refine ⟨-k 0 + k 3, ?_⟩; simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
      · refine ⟨-2 * k 0, ?_⟩; simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
      · refine ⟨-k 0 - k 1, ?_⟩; simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
    · let k : Fin 4 → ℤ := fun r => Classical.choose (hHalf r)
      have hk : ∀ r, w r = (k r : ℝ) + 1 / 2 := fun r => Classical.choose_spec (hHalf r)
      fin_cases i
      · refine ⟨-k 0 + k 2, ?_⟩
        simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
      · refine ⟨-k 0 + k 3, ?_⟩
        simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
      · refine ⟨-2 * k 0 - 1, ?_⟩
        simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
      · refine ⟨-k 0 - k 1 - 1, ?_⟩
        simp [L2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; ring
  have hL2inv_mem : ∀ z : Fin 4 → ℤ, IsInDnDual (L2inv.mulVec (intCastVec z)) := by
    intro z
    rcases Int.even_or_odd (z 2) with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; intro i; fin_cases i
      · refine ⟨-q, ?_⟩; simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨q - z 3, ?_⟩; simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 0 - q, ?_⟩; simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 1 - q, ?_⟩; simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
    · right; intro i; fin_cases i
      · refine ⟨-q - 1, ?_⟩
        simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨q - z 3, ?_⟩
        simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 0 - q - 1, ?_⟩
        simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
      · refine ⟨z 1 - q - 1, ?_⟩
        simp [L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec, hq]; ring
  obtain ⟨U, hU, hMU⟩ := exists_unimodular_of_DnDual_iso hMem hSurj L2_mul_L2inv hL2_int hL2inv_mem
  refine ⟨U, hU, ?_⟩
  let w : Fin 5 → Fin 5 → ℝ :=
    !![0, pMinus 0 2, pMinus 0 3, 0,          0;
       0, 0,          0,          pPlus 0 2,  pPlus 1 2;
       0, 0,          0,          pPlus 0 3,  pPlus 1 3;
       0, 0,          0,          0,          0;
       0, 0,          0,          0,          0]
  refine obtuseSuperbase_of_quad_4D w ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; revert hij; decide)
      | (simp [w, (hnn 0 2).1, (hnn 0 2).2, (hnn 0 3).1, (hnn 0 3).2, (hnn 1 2).1, (hnn 1 3).1])
  · intro x
    have h1 : (B * U.map (Int.cast : ℤ → ℝ)).mulVec x = B.mulVec ((U.map (Int.cast : ℤ → ℝ)).mulVec x) := by
      rw [Matrix.mulVec_mulVec]
    rw [h1, hQuad]
    have hMvec : M.mulVec ((U.map (Int.cast : ℤ → ℝ)).mulVec x) = L2inv.mulVec x := by
      rw [Matrix.mulVec_mulVec, hMU]
    rw [hMvec]
    have hUP4 : upperPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    have hUP5 : upperPairs 5 =
        {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
      decide
    rw [hUP4, hUP5]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and,
      h01.1, h01.2, h23.1, h23.2, h12m, h13m, zero_mul, add_zero, zero_add]
    have hc0 : Fin.cons (α := fun _ => ℝ) 0 x 0 = 0 := rfl
    have hc1 : Fin.cons (α := fun _ => ℝ) 0 x 1 = x 0 := rfl
    have hc2 : Fin.cons (α := fun _ => ℝ) 0 x 2 = x 1 := rfl
    have hc3 : Fin.cons (α := fun _ => ℝ) 0 x 3 = x 2 := rfl
    have hc4 : Fin.cons (α := fun _ => ℝ) 0 x 4 = x 3 := rfl
    rw [hc0, hc1, hc2, hc3, hc4]
    simp [w, L2inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring

/-- Hadamard involution `H4` on `D₄^*` mapping the 6 plus rays `{y_i + y_j}` to the 6 star rays
`{y'_0 ± y'_j}`. -/
private noncomputable def H4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 : ℝ) / 2) •
    !![1,  1,  1,  1;
       1,  1, -1, -1;
       1, -1,  1, -1;
       1, -1, -1,  1]

private lemma H4_mul_H4 : H4 * H4 = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [H4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma H4_preserves_DnDual (w : Fin 4 → ℝ) (hw : IsInDnDual w) :
    IsInDnDual (H4.mulVec w) := by
  rcases hw with hInt | hHalf
  · let k : Fin 4 → ℤ := fun r => Classical.choose (hInt r)
    have hk : ∀ r, w r = (k r : ℝ) := fun r => Classical.choose_spec (hInt r)
    rcases Int.even_or_odd (k 0 + k 1 + k 2 + k 3) with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; intro i
      have hR : (k 0 : ℝ) + k 1 + k 2 + k 3 = q + q := by exact_mod_cast hq
      fin_cases i
      · refine ⟨q, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 2 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 2, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
    · right; intro i
      have hR : (k 0 : ℝ) + k 1 + k 2 + k 3 = 2 * q + 1 := by exact_mod_cast hq
      fin_cases i
      · refine ⟨q, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 2 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 2, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
  · let k : Fin 4 → ℤ := fun r => Classical.choose (hHalf r)
    have hk : ∀ r, w r = (k r : ℝ) + 1 / 2 := fun r => Classical.choose_spec (hHalf r)
    rcases Int.even_or_odd (k 0 + k 1 + k 2 + k 3) with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; intro i
      have hR : (k 0 : ℝ) + k 1 + k 2 + k 3 = q + q := by exact_mod_cast hq
      fin_cases i
      · refine ⟨q + 1, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 2 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 2, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
    · right; intro i
      have hR : (k 0 : ℝ) + k 1 + k 2 + k 3 = 2 * q + 1 := by exact_mod_cast hq
      fin_cases i
      · refine ⟨q + 1, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 2 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 3, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith
      · refine ⟨q - k 1 - k 2, ?_⟩
        simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]; linarith

/-- Sign-flipping coordinates of `M` preserves `D₄^*` and swaps `pPlus / pMinus` on opposite-sign pairs. -/
private lemma DnCone_signFlip
    {B M : Matrix (Fin 4) (Fin 4) ℝ} {pPlus pMinus : Fin 4 → Fin 4 → ℝ}
    (hM : IsUnit M.det)
    (hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j)
    (hMem : ∀ z : Fin 4 → ℤ, IsInDnDual (M.mulVec (intCastVec z)))
    (hSurj : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M.mulVec (intCastVec z) = w)
    (hQuad : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2))
    (σ : Fin 4 → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    let M' := Matrix.diagonal σ * M
    let pP' := fun i j => if σ i * σ j = 1 then pPlus i j else pMinus i j
    let pM' := fun i j => if σ i * σ j = 1 then pMinus i j else pPlus i j
    IsUnit M'.det ∧
    (∀ i j, 0 ≤ pP' i j ∧ 0 ≤ pM' i j) ∧
    (∀ z : Fin 4 → ℤ, IsInDnDual (M'.mulVec (intCastVec z))) ∧
    (∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M'.mulVec (intCastVec z) = w) ∧
    (∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pP' p.1 p.2 * (M'.mulVec x p.1 + M'.mulVec x p.2) ^ 2 +
           pM' p.1 p.2 * (M'.mulVec x p.1 - M'.mulVec x p.2) ^ 2)) ∧
    (∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2) =
      ∑ p ∈ upperPairs 4, (pPlus p.1 p.2 + pMinus p.1 p.2)) := by
  have hσ_sq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  have hD_inv : Matrix.diagonal σ * Matrix.diagonal σ = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hσ_sq]
    · simp [h]
  have hD_det : IsUnit (Matrix.diagonal σ).det := by
    have h1 := congr_arg Matrix.det hD_inv
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.mpr ⟨(Matrix.diagonal σ).det, h1⟩
  have hD_dual : ∀ w : Fin 4 → ℝ, IsInDnDual w → IsInDnDual ((Matrix.diagonal σ).mulVec w) := by
    intro w hw
    rcases hw with hInt | hHalf
    · left; intro i
      obtain ⟨m, hm⟩ := hInt i
      simp only [Matrix.mulVec_diagonal]
      rcases hσ i with h | h
      · exact ⟨m, by rw [h, one_mul, hm]⟩
      · exact ⟨-m, by rw [h, hm]; push_cast; ring⟩
    · right; intro i
      obtain ⟨m, hm⟩ := hHalf i
      simp only [Matrix.mulVec_diagonal]
      rcases hσ i with h | h
      · exact ⟨m, by rw [h, one_mul, hm]⟩
      · exact ⟨-m - 1, by rw [h, hm]; push_cast; ring⟩
  refine ⟨by rw [Matrix.det_mul]; exact hD_det.mul hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only; split_ifs <;> first | exact ⟨(hnn i j).1, (hnn i j).2⟩ | exact ⟨(hnn i j).2, (hnn i j).1⟩
  · intro z
    rw [← Matrix.mulVec_mulVec]
    exact hD_dual _ (hMem z)
  · intro w hw
    obtain ⟨z, hz⟩ := hSurj _ (hD_dual w hw)
    refine ⟨z, ?_⟩
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_mulVec, hD_inv, Matrix.one_mulVec]
  · intro x
    rw [hQuad x]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmv : ∀ r : Fin 4, (Matrix.diagonal σ * M).mulVec x r = σ r * M.mulVec x r := fun r => by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    dsimp only
    rw [hmv p.1, hmv p.2]
    rcases hσ p.1 with h1 | h1 <;> rcases hσ p.2 with h2 | h2 <;>
      simp only [h1, h2] <;> norm_num <;> ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only; split_ifs <;> ring

/-- Permuting coordinates of `M` by `π : Equiv.Perm (Fin 4)` preserves `D₄^*` and permutes weights. -/
private lemma DnCone_perm
    {B M : Matrix (Fin 4) (Fin 4) ℝ} {pPlus pMinus : Fin 4 → Fin 4 → ℝ}
    (hM : IsUnit M.det)
    (hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j)
    (hMem : ∀ z : Fin 4 → ℤ, IsInDnDual (M.mulVec (intCastVec z)))
    (hSurj : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M.mulVec (intCastVec z) = w)
    (hQuad : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2))
    (π : Equiv.Perm (Fin 4)) :
    let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if j = π i then 1 else 0
    let M' := P * M
    let pP' : Fin 4 → Fin 4 → ℝ := fun i j =>
      if π i < π j then pPlus (π i) (π j) else pPlus (π j) (π i)
    let pM' : Fin 4 → Fin 4 → ℝ := fun i j =>
      if π i < π j then pMinus (π i) (π j) else pMinus (π j) (π i)
    IsUnit M'.det ∧
    (∀ i j, 0 ≤ pP' i j ∧ 0 ≤ pM' i j) ∧
    (∀ z : Fin 4 → ℤ, IsInDnDual (M'.mulVec (intCastVec z))) ∧
    (∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M'.mulVec (intCastVec z) = w) ∧
    (∀ x : Fin 4 → ℝ, M'.mulVec x = fun i => M.mulVec x (π i)) ∧
    (∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pP' p.1 p.2 * (M'.mulVec x p.1 + M'.mulVec x p.2) ^ 2 +
           pM' p.1 p.2 * (M'.mulVec x p.1 - M'.mulVec x p.2) ^ 2)) ∧
    (∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2) =
      ∑ p ∈ upperPairs 4, (pPlus p.1 p.2 + pMinus p.1 p.2)) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if j = π i then 1 else 0
  let Pinv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if j = π.symm i then 1 else 0
  have hPmv : ∀ v : Fin 4 → ℝ, P.mulVec v = fun i => v (π i) := by
    intro v; funext i
    simp [P, Matrix.mulVec, dotProduct]
  have hPinv_mv : ∀ v : Fin 4 → ℝ, Pinv.mulVec v = fun i => v (π.symm i) := by
    intro v; funext i
    simp [Pinv, Matrix.mulVec, dotProduct]
  have hPPinv : P * Pinv = 1 := by
    ext i j
    simp only [P, Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π i)]
    · simp [Equiv.symm_apply_apply, eq_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPdet : IsUnit P.det := by
    have h1 := congr_arg Matrix.det hPPinv
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.mpr ⟨Pinv.det, h1⟩
  have hM'mv : ∀ x : Fin 4 → ℝ, (P * M).mulVec x = fun i => M.mulVec x (π i) := fun x => by
    rw [← Matrix.mulVec_mulVec, hPmv]
  -- Bijection on `upperPairs 4` induced by `π`
  let φ : Fin 4 × Fin 4 → Fin 4 × Fin 4 :=
    fun p => if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1)
  have hφ_mem : ∀ p ∈ upperPairs 4, φ p ∈ upperPairs 4 := by
    intro p hp
    have hne : π p.1 ≠ π p.2 := fun h => ne_of_lt (mem_upperPairs.mp hp) (π.injective h)
    rw [mem_upperPairs]
    dsimp only [φ]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [h]
    · simp [not_lt.mpr (le_of_lt h), h]
  have hφ_inj : ∀ p₁ ∈ upperPairs 4, ∀ p₂ ∈ upperPairs 4, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := mem_upperPairs.mp hp₁
    have h2 := mem_upperPairs.mp hp₂
    dsimp only [φ] at heq
    split_ifs at heq with c1 c2 c2
    · exact Prod.ext (π.injective (congr_arg Prod.fst heq)) (π.injective (congr_arg Prod.snd heq))
    · have ha : p₁.1 = p₂.2 := π.injective (congr_arg Prod.fst heq)
      have hb : p₁.2 = p₂.1 := π.injective (congr_arg Prod.snd heq)
      exact absurd (lt_trans h1 (hb ▸ h2)) (by rw [ha]; exact lt_irrefl _)
    · have ha : p₁.2 = p₂.1 := π.injective (congr_arg Prod.fst heq)
      have hb : p₁.1 = p₂.2 := π.injective (congr_arg Prod.snd heq)
      exact absurd (lt_trans h2 (hb ▸ h1)) (by rw [ha]; exact lt_irrefl _)
    · exact Prod.ext (π.injective (congr_arg Prod.snd heq)) (π.injective (congr_arg Prod.fst heq))
  have hφ_surj : ∀ q ∈ upperPairs 4, ∃ p ∈ upperPairs 4, φ p = q := by
    intro q hq
    have hlt := mem_upperPairs.mp hq
    have hne : π.symm q.1 ≠ π.symm q.2 := fun h => ne_of_lt hlt (π.symm.injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨(π.symm q.1, π.symm q.2), mem_upperPairs.mpr h, ?_⟩
      simp [φ, hlt]
    · refine ⟨(π.symm q.2, π.symm q.1), mem_upperPairs.mpr h, ?_⟩
      simp [φ, not_lt.mpr (le_of_lt hlt)]
  refine ⟨by rw [Matrix.det_mul]; exact hPdet.mul hM, ?_, ?_, ?_, hM'mv, ?_, ?_⟩
  · intro i j; dsimp only; split_ifs <;> exact hnn _ _
  · intro z
    rw [hM'mv]
    rcases hMem z with hInt | hHalf
    · left; intro i; exact hInt (π i)
    · right; intro i; exact hHalf (π i)
  · intro w hw
    have hw' : IsInDnDual (fun i => w (π.symm i)) := by
      rcases hw with hInt | hHalf
      · left; intro i; exact hInt (π.symm i)
      · right; intro i; exact hHalf (π.symm i)
    obtain ⟨z, hz⟩ := hSurj _ hw'
    refine ⟨z, ?_⟩
    rw [hM'mv, hz]; funext i; simp
  · intro x
    rw [hQuad x]
    symm
    refine Finset.sum_bij (fun p _ => φ p) hφ_mem hφ_inj
      (fun q hq => by obtain ⟨p, hp, hpeq⟩ := hφ_surj q hq; exact ⟨p, hp, hpeq⟩) fun p _ => ?_
    dsimp only [φ]
    rw [hM'mv x]
    split_ifs <;> ring
  · refine Finset.sum_bij (fun p _ => φ p) hφ_mem hφ_inj
      (fun q hq => by obtain ⟨p, hp, hpeq⟩ := hφ_surj q hq; exact ⟨p, hp, hpeq⟩) fun p _ => ?_
    dsimp only [φ]
    split_ifs <;> rfl

/-- Helper for `|Su| = 2`: testing the four `D₄^*` points `0, e_0, (1/2,1/2,1/2,1/2), (1/2,1/2,1/2,-1/2)`
at `u = (1/2, 1/2, 0, 0)` forces `pP 0 1 = pM 0 1 = pP 2 3 = pM 2 3`. -/
private lemma DnCone_four_test_points {pP pM : Fin 4 → Fin 4 → ℝ}
    (hdeep : ∀ w : Fin 4 → ℝ, IsInDnDual w →
      (∑ p ∈ upperPairs 4, (pP p.1 p.2 + pM p.1 p.2)) / 4 ≤
        ∑ p ∈ upperPairs 4,
          (pP p.1 p.2 * (((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.1 - w p.1) +
                         ((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.2 - w p.2)) ^ 2 +
           pM p.1 p.2 * (((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.1 - w p.1) -
                         ((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.2 - w p.2)) ^ 2)) :
    pP 0 1 = pM 0 1 ∧ pM 0 1 = pP 2 3 ∧ pP 2 3 = pM 2 3 := by
  have hUP4 : upperPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hW1 := hdeep ![0, 0, 0, 0] (Or.inl fun i => ⟨0, by fin_cases i <;> simp⟩)
  have hW2 := hdeep ![1, 0, 0, 0] (Or.inl fun i => by fin_cases i <;> [exact ⟨1, by simp⟩;
    exact ⟨0, by simp⟩; exact ⟨0, by simp⟩; exact ⟨0, by simp⟩])
  have hW3 := hdeep ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
    (Or.inr fun i => ⟨0, by fin_cases i <;> norm_num⟩)
  have hW4 := hdeep ![1 / 2, 1 / 2, 1 / 2, -(1 / 2)]
    (Or.inr fun i => by fin_cases i <;> [exact ⟨0, by norm_num⟩; exact ⟨0, by norm_num⟩;
      exact ⟨0, by norm_num⟩; exact ⟨-1, by norm_num⟩])
  rw [hUP4] at hW1 hW2 hW3 hW4
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hW1 hW2 hW3 hW4
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Opaque-parameter dichotomy for the `|Su| = 2` branch (`u = (1/2, 1/2, 0, 0)`):
avoids unfolding the coordinate permutation `π` during `simp`/`linarith`. -/
private lemma DnCone_4D_dichotomy_of_two_halves
    {B M' : Matrix (Fin 4) (Fin 4) ℝ} {pP' pM' : Fin 4 → Fin 4 → ℝ}
    (hB : IsUnit B.det) (hM' : IsUnit M'.det)
    (hnn' : ∀ i j, 0 ≤ pP' i j ∧ 0 ≤ pM' i j)
    (hMem' : ∀ z : Fin 4 → ℤ, IsInDnDual (M'.mulVec (intCastVec z)))
    (hSurj' : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M'.mulVec (intCastVec z) = w)
    (hQuad' : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pP' p.1 p.2 * (M'.mulVec x p.1 + M'.mulVec x p.2) ^ 2 +
           pM' p.1 p.2 * (M'.mulVec x p.1 - M'.mulVec x p.2) ^ 2))
    (hS'pos : 0 < ∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2))
    (hlam' : lambda1Sq (dualBasis B) =
      4 / (∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2)))
    (hdeep' : ∀ w' : Fin 4 → ℝ, IsInDnDual w' →
      (∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2)) / 4 ≤
        ∑ p ∈ upperPairs 4,
          (pP' p.1 p.2 * (((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.1 - w' p.1) +
                          ((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.2 - w' p.2)) ^ 2 +
           pM' p.1 p.2 * (((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.1 - w' p.1) -
                          ((![1 / 2, 1 / 2, 0, 0] : Fin 4 → ℝ) p.2 - w' p.2)) ^ 2)) :
    Similar B D4Basis ∨ IsVoronoiFirstKind B := by
  have h4eq : pP' 0 1 = pM' 0 1 ∧ pM' 0 1 = pP' 2 3 ∧ pP' 2 3 = pM' 2 3 :=
    DnCone_four_test_points hdeep'
  by_cases hD01 : 0 < pP' 0 1
  · left
    exact DnCone_4D_similar_D4_of_disjoint_double_edge hB hM' hnn' hMem' hSurj' hQuad'
      hS'pos hlam' (by decide : (0 : Fin 4) < 1) (by decide : (2 : Fin 4) < 3)
      ⟨by decide, by decide, by decide, by decide⟩
      hD01 (by linarith) (by linarith) (by linarith)
  · by_cases hD02 : (0 < pP' 0 2 ∧ 0 < pM' 0 2) ∧ (0 < pP' 1 3 ∧ 0 < pM' 1 3)
    · left
      exact DnCone_4D_similar_D4_of_disjoint_double_edge hB hM' hnn' hMem' hSurj' hQuad'
        hS'pos hlam' (by decide : (0 : Fin 4) < 2) (by decide : (1 : Fin 4) < 3)
        ⟨by decide, by decide, by decide, by decide⟩
        hD02.1.1 hD02.1.2 hD02.2.1 hD02.2.2
    · by_cases hD03 : (0 < pP' 0 3 ∧ 0 < pM' 0 3) ∧ (0 < pP' 1 2 ∧ 0 < pM' 1 2)
      · left
        exact DnCone_4D_similar_D4_of_disjoint_double_edge hB hM' hnn' hMem' hSurj' hQuad'
          hS'pos hlam' (by decide : (0 : Fin 4) < 3) (by decide : (1 : Fin 4) < 2)
          ⟨by decide, by decide, by decide, by decide⟩
          hD03.1.1 hD03.1.2 hD03.2.1 hD03.2.2
      · right
        have h01z : pP' 0 1 = 0 ∧ pM' 0 1 = 0 :=
          ⟨le_antisymm (not_lt.mp hD01) (hnn' 0 1).1, by linarith [(hnn' 0 1).1]⟩
        have h23z : pP' 2 3 = 0 ∧ pM' 2 3 = 0 := ⟨by linarith, by linarith⟩
        have hreduce : ∀ {M2 : Matrix (Fin 4) (Fin 4) ℝ} {qP qM : Fin 4 → Fin 4 → ℝ},
            IsUnit M2.det →
            (∀ i j, 0 ≤ qP i j ∧ 0 ≤ qM i j) →
            (∀ z : Fin 4 → ℤ, IsInDnDual (M2.mulVec (intCastVec z))) →
            (∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M2.mulVec (intCastVec z) = w) →
            (∀ x : Fin 4 → ℝ,
              sqNorm (B.mulVec x) =
                ∑ p ∈ upperPairs 4,
                  (qP p.1 p.2 * (M2.mulVec x p.1 + M2.mulVec x p.2) ^ 2 +
                   qM p.1 p.2 * (M2.mulVec x p.1 - M2.mulVec x p.2) ^ 2)) →
            (qP 0 1 = 0 ∧ qM 0 1 = 0) → (qP 2 3 = 0 ∧ qM 2 3 = 0) →
            ¬ (0 < qP 1 2 ∧ 0 < qM 1 2) → ¬ (0 < qP 1 3 ∧ 0 < qM 1 3) →
            IsVoronoiFirstKind B := by
          intro M2 qP qM hM2 hnn2 hMem2 hSurj2 hQuad2 h01_2 h23_2 h12nd h13nd
          let τ : Fin 4 → ℝ := ![1, 1, if 0 < qM 1 2 then -1 else 1, if 0 < qM 1 3 then -1 else 1]
          have hτ : ∀ i, τ i = 1 ∨ τ i = -1 := fun i => by
            fin_cases i
            · simp [τ]
            · simp [τ]
            · dsimp [τ]; split_ifs <;> simp
            · dsimp [τ]; split_ifs <;> simp
          have hfl := DnCone_signFlip hM2 hnn2 hMem2 hSurj2 hQuad2 τ hτ
          refine DnCone_4D_voronoiFirstKind_of_cross hfl.2.1 hfl.2.2.1 hfl.2.2.2.1
            hfl.2.2.2.2.1 ?_ ?_ ?_ ?_
          · simp [τ, h01_2.1, h01_2.2]
          · simp [τ, h23_2.1, h23_2.2]
          · by_cases h12m : 0 < qM 1 2
            · have h12p : qP 1 2 = 0 :=
                le_antisymm (not_lt.mp fun hp => h12nd ⟨hp, h12m⟩) (hnn2 1 2).1
              have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
              simp [τ, h12m, h12p, hne1]
            · have h12m0 : qM 1 2 = 0 := le_antisymm (not_lt.mp h12m) (hnn2 1 2).2
              simp [τ, h12m0]
          · by_cases h13m : 0 < qM 1 3
            · have h13p : qP 1 3 = 0 :=
                le_antisymm (not_lt.mp fun hp => h13nd ⟨hp, h13m⟩) (hnn2 1 3).1
              have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
              simp [τ, h13m, h13p, hne1]
            · have h13m0 : qM 1 3 = 0 := le_antisymm (not_lt.mp h13m) (hnn2 1 3).2
              simp [τ, h13m0]
        have hcover : (¬ (0 < pP' 1 2 ∧ 0 < pM' 1 2) ∧ ¬ (0 < pP' 1 3 ∧ 0 < pM' 1 3)) ∨
            (¬ (0 < pP' 0 2 ∧ 0 < pM' 0 2) ∧ ¬ (0 < pP' 0 3 ∧ 0 < pM' 0 3)) ∨
            (¬ (0 < pP' 0 3 ∧ 0 < pM' 0 3) ∧ ¬ (0 < pP' 1 3 ∧ 0 < pM' 1 3)) ∨
            (¬ (0 < pP' 0 2 ∧ 0 < pM' 0 2) ∧ ¬ (0 < pP' 1 2 ∧ 0 < pM' 1 2)) := by
          tauto
        rcases hcover with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hreduce hM' hnn' hMem' hSurj' hQuad' h01z h23z ha hb
        · let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![1, 0, 2, 3] (by decide)
          have hr := DnCone_perm hM' hnn' hMem' hSurj' hQuad' ρ
          exact hreduce hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1
            (by simp [ρ, h01z.1, h01z.2]) (by simp [ρ, h23z.1, h23z.2])
            (by simpa [ρ] using ha) (by simpa [ρ] using hb)
        · let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 3, 0, 1] (by decide)
          have hr := DnCone_perm hM' hnn' hMem' hSurj' hQuad' ρ
          exact hreduce hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1
            (by simp [ρ, h23z.1, h23z.2]) (by simp [ρ, h01z.1, h01z.2])
            (by simpa [ρ] using ha) (by simpa [ρ] using hb)
        · let ρ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![3, 2, 0, 1] (by decide)
          have hr := DnCone_perm hM' hnn' hMem' hSurj' hQuad' ρ
          exact hreduce hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1
            (by simp [ρ, h23z.1, h23z.2]) (by simp [ρ, h01z.1, h01z.2])
            (by simpa [ρ] using ha) (by simpa [ρ] using hb)

/-- **Part A (`V(D_4)` Extremal Dichotomy Theorem):**
Every invertible 4D lattice in the `D_4` Voronoi cone attaining exact Banaszczyk equality
`μ(Λ)² λ₁(Λ^*)² = 1` is either similar to `D_4` or lies in Voronoi's first kind `V(A_4)`. -/
theorem DnCone_4D_extremal_dichotomy {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : IsUnit B.det) (hD : IsInDnCone B)
    (heq : coveringRadiusSq B * lambda1Sq (dualBasis B) = 1) :
    Similar B D4Basis ∨ IsVoronoiFirstKind B := by
  rcases hD with ⟨M0, pPlus0, pMinus0, hM0, hnn0, hMem0, hSurj0, hQuad0⟩
  let S0 : ℝ := ∑ p ∈ upperPairs 4, (pPlus0 p.1 p.2 + pMinus0 p.1 p.2)
  have hcov0 := DnCone_coveringRadiusSq_le hB hnn0 hSurj0 hQuad0
  obtain ⟨hS0pos, hlam0⟩ := DnCone_dualLambda1Sq_le (by omega) hB hM0 hnn0 hMem0 hQuad0
  have hlamPos : 0 < lambda1Sq (dualBasis B) := lambda1Sq_pos (by omega) (isUnit_det_dualBasis hB)
  have hcov_eq0 : coveringRadiusSq B = S0 / 4 := by
    by_contra hne
    have hlt : coveringRadiusSq B < S0 / 4 := lt_of_le_of_ne hcov0 hne
    have h1 : coveringRadiusSq B * lambda1Sq (dualBasis B) < (S0 / 4) * lambda1Sq (dualBasis B) :=
      mul_lt_mul_of_pos_right hlt hlamPos
    have h2 : (S0 / 4) * lambda1Sq (dualBasis B) ≤ (S0 / 4) * (4 / S0) :=
      mul_le_mul_of_nonneg_left hlam0 (by positivity)
    have hS0ne : S0 ≠ 0 := ne_of_gt hS0pos
    have h3 : (S0 / 4) * (4 / S0) = 1 := by field_simp [hS0ne]
    linarith
  have hlam_eq0 : lambda1Sq (dualBasis B) = 4 / S0 := by
    have h1 : (S0 / 4) * lambda1Sq (dualBasis B) = 1 := by rw [← hcov_eq0]; exact heq
    have hS0ne : S0 ≠ 0 := ne_of_gt hS0pos
    field_simp [hS0ne] at h1 ⊢
    nlinarith
  -- Step 1: Pick a deep hole `t0`, reduce `y = M0 (B⁻¹ t0)` to `u ∈ [0, 1/2]^4`, and absorb sign flips!
  obtain ⟨t0, ht0⟩ := exists_deep_hole hB
  let x0 : Fin 4 → ℝ := B⁻¹.mulVec t0
  have hBx0 : B.mulVec x0 = t0 := by
    dsimp [x0]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  let y0 : Fin 4 → ℝ := M0.mulVec x0
  let k0 : Fin 4 → ℤ := fun i => ⌊y0 i + 1 / 2⌋
  let e0 : Fin 4 → ℝ := fun i => y0 i - (k0 i : ℝ)
  let σ : Fin 4 → ℝ := fun i => if 0 ≤ e0 i then 1 else -1
  let u : Fin 4 → ℝ := fun i => |e0 i|
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 / 2 := by
    intro i
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    have hlo : (k0 i : ℝ) ≤ y0 i + 1 / 2 := Int.floor_le (y0 i + 1 / 2)
    have hhi : y0 i + 1 / 2 < (k0 i : ℝ) + 1 := Int.lt_floor_add_one (y0 i + 1 / 2)
    dsimp [e0]; constructor <;> linarith
  have hσ_vals : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by dsimp [σ]; split_ifs <;> simp
  have hflip := DnCone_signFlip hM0 hnn0 hMem0 hSurj0 hQuad0 σ hσ_vals
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal σ * M0
  let pPlus : Fin 4 → Fin 4 → ℝ := fun i j => if σ i * σ j = 1 then pPlus0 i j else pMinus0 i j
  let pMinus : Fin 4 → Fin 4 → ℝ := fun i j => if σ i * σ j = 1 then pMinus0 i j else pPlus0 i j
  have hM : IsUnit M.det := hflip.1
  have hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j := hflip.2.1
  have hMem : ∀ z : Fin 4 → ℤ, IsInDnDual (M.mulVec (intCastVec z)) := hflip.2.2.1
  have hSurj : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M.mulVec (intCastVec z) = w :=
    hflip.2.2.2.1
  have hQuad : ∀ x : Fin 4 → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2) := hflip.2.2.2.2.1
  let S : ℝ := ∑ p ∈ upperPairs 4, (pPlus p.1 p.2 + pMinus p.1 p.2)
  have hS_eq : S = S0 := hflip.2.2.2.2.2
  have hSpos : 0 < S := hS_eq ▸ hS0pos
  have hlam : lambda1Sq (dualBasis B) = 4 / S := hS_eq ▸ hlam_eq0
  -- Deep-hole lower bound directly in `u`-coordinates: every `w ∈ D₄^*` has energy `≥ S / 4`!
  have hdeep : ∀ w : Fin 4 → ℝ, IsInDnDual w →
      S / 4 ≤ ∑ p ∈ upperPairs 4,
        (pPlus p.1 p.2 * ((u p.1 - w p.1) + (u p.2 - w p.2)) ^ 2 +
         pMinus p.1 p.2 * ((u p.1 - w p.1) - (u p.2 - w p.2)) ^ 2) := by
    intro w hw
    let k1 : Fin 4 → ℤ := fun i => if 0 ≤ e0 i then k0 i else -k0 i
    have hw_shift : IsInDnDual (fun i => (k1 i : ℝ) + w i) := by
      rcases hw with hInt | hHalf
      · left; intro i; obtain ⟨m, hm⟩ := hInt i
        exact ⟨k1 i + m, by dsimp only; rw [hm]; push_cast; ring⟩
      · right; intro i; obtain ⟨m, hm⟩ := hHalf i
        exact ⟨k1 i + m, by dsimp only; rw [hm]; push_cast; ring⟩
    obtain ⟨z, hz⟩ := hSurj _ hw_shift
    have hdist : S / 4 ≤ sqNorm (t0 - latticePoint B z) := by
      rw [hS_eq, ← hcov_eq0, ← ht0]
      exact distSqToLattice_le B t0 z
    have hdiff : t0 - latticePoint B z = B.mulVec (x0 - intCastVec z) := by
      rw [← hBx0, latticePoint, Matrix.mulVec_sub]
    rw [hdiff, hQuad] at hdist
    have hMsub : ∀ r : Fin 4, M.mulVec (x0 - intCastVec z) r = u r - w r := by
      intro r
      rw [Matrix.mulVec_sub, Pi.sub_apply, hz]
      have hMx0 : M.mulVec x0 r = σ r * y0 r := by
        dsimp [M, y0]; rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      rw [hMx0]
      dsimp [σ, k1, u, e0]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · push Not at h
        rw [abs_of_neg h]; push_cast; ring
    simpa [hMsub] using hdist
  -- Branch I (`∀ p ∈ upperPairs 4, pMinus p.1 p.2 = 0`) vs Branch II (`∃ p, 0 < pMinus p.1 p.2`)
  by_cases hBranchI : ∀ p ∈ upperPairs 4, pMinus p.1 p.2 = 0
  · -- **Branch I:** Apply Hadamard involution `H4` (`M1 = H4 * M`), sending all 6 plus rays to star rays!
    right
    let M1 : Matrix (Fin 4) (Fin 4) ℝ := H4 * M
    have hMem1 : ∀ z : Fin 4 → ℤ, IsInDnDual (M1.mulVec (intCastVec z)) := fun z => by
      dsimp [M1]; rw [← Matrix.mulVec_mulVec]; exact H4_preserves_DnDual _ (hMem z)
    have hSurj1 : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M1.mulVec (intCastVec z) = w := by
      intro w hw
      obtain ⟨z, hz⟩ := hSurj _ (H4_preserves_DnDual w hw)
      refine ⟨z, ?_⟩
      dsimp [M1]; rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_mulVec, H4_mul_H4, Matrix.one_mulVec]
    let qPlus : Fin 4 → Fin 4 → ℝ :=
      !![0, pPlus 0 1, pPlus 0 2, pPlus 0 3;
         0, 0,         0,         0;
         0, 0,         0,         0;
         0, 0,         0,         0]
    let qMinus : Fin 4 → Fin 4 → ℝ :=
      !![0, pPlus 2 3, pPlus 1 3, pPlus 1 2;
         0, 0,         0,         0;
         0, 0,         0,         0;
         0, 0,         0,         0]
    refine DnCone_4D_voronoiFirstKind_of_star (M := M1) (pPlus := qPlus) (pMinus := qMinus)
      ?_ hMem1 hSurj1 ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [qPlus, qMinus, (hnn 0 1).1, (hnn 0 2).1, (hnn 0 3).1,
          (hnn 1 2).1, (hnn 1 3).1, (hnn 2 3).1]
    · intro x
      rw [hQuad x]
      have hH4y : M.mulVec x = H4.mulVec (M1.mulVec x) := by
        dsimp [M1]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, H4_mul_H4, Matrix.one_mul]
      have hUP4 : upperPairs 4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hUP4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and]
      rw [hBranchI (0, 1) (by decide), hBranchI (0, 2) (by decide), hBranchI (0, 3) (by decide),
        hBranchI (1, 2) (by decide), hBranchI (1, 3) (by decide), hBranchI (2, 3) (by decide)]
      simp only [qPlus, qMinus, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
      have hy0 : M.mulVec x 0 = (M1.mulVec x 0 + M1.mulVec x 1 + M1.mulVec x 2 + M1.mulVec x 3) / 2 := by
        rw [hH4y]; simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have hy1 : M.mulVec x 1 = (M1.mulVec x 0 + M1.mulVec x 1 - M1.mulVec x 2 - M1.mulVec x 3) / 2 := by
        rw [hH4y]; simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have hy2 : M.mulVec x 2 = (M1.mulVec x 0 - M1.mulVec x 1 + M1.mulVec x 2 - M1.mulVec x 3) / 2 := by
        rw [hH4y]; simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have hy3 : M.mulVec x 3 = (M1.mulVec x 0 - M1.mulVec x 1 - M1.mulVec x 2 + M1.mulVec x 3) / 2 := by
        rw [hH4y]; simp [H4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      rw [hy0, hy1, hy2, hy3]
      ring
  · -- **Branch II (`∃ p ∈ upperPairs 4, 0 < pMinus p.1 p.2`):**
    push Not at hBranchI
    obtain ⟨p0, hp0mem, hp0ne⟩ := hBranchI
    have hp0pos : 0 < pMinus p0.1 p0.2 := lt_of_le_of_ne (hnn p0.1 p0.2).2 (Ne.symm hp0ne)
    -- Step II.1: Equality in two-coset variance identity forces `Δ = 0` on active minus rays
    -- and `Δ i = Δ j` on active plus rays!
    have hC0_mem : ∀ s : Fin 4 → Bool, IsInDnDual (dnCoset0 s) := fun s => by
      left; intro i; unfold dnCoset0; cases s i
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hC1_mem : ∀ s : Fin 4 → Bool, IsInDnDual (dnCoset1 s) := fun s => by
      right; intro i; unfold dnCoset1; cases s i
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    have hA_nn : ∀ s, 0 ≤ boolProdWt (dnParamA u) s :=
      boolProdWt_nonneg (dnParamA_mem_Icc hu)
    have hB_nn : ∀ s, 0 ≤ boolProdWt (dnParamB u) s :=
      boolProdWt_nonneg (dnParamB_mem_Icc hu)
    have havg_ge : S / 4 ≤
        (1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
          (∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) + (u p.2 - dnCoset0 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) - (u p.2 - dnCoset0 s p.2)) ^ 2)) +
        (1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
          (∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) + (u p.2 - dnCoset1 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) - (u p.2 - dnCoset1 s p.2)) ^ 2)) := by
      have h0 : S / 4 ≤ ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
          (∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) + (u p.2 - dnCoset0 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) - (u p.2 - dnCoset0 s p.2)) ^ 2)) := by
        calc S / 4 = (∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s) * (S / 4) := by
              rw [sum_boolProdWt, one_mul]
          _ = ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s * (S / 4) := by rw [Finset.sum_mul]
          _ ≤ _ := Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (hdeep _ (hC0_mem s)) (hA_nn s)
      have h1 : S / 4 ≤ ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
          (∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) + (u p.2 - dnCoset1 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) - (u p.2 - dnCoset1 s p.2)) ^ 2)) := by
        calc S / 4 = (∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s) * (S / 4) := by
              rw [sum_boolProdWt, one_mul]
          _ = ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s * (S / 4) := by rw [Finset.sum_mul]
          _ ≤ _ := Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (hdeep _ (hC1_mem s)) (hB_nn s)
      linarith
    have havg_eq :
        (1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
          (∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) + (u p.2 - dnCoset0 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) - (u p.2 - dnCoset0 s p.2)) ^ 2)) +
        (1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
          (∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) + (u p.2 - dnCoset1 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) - (u p.2 - dnCoset1 s p.2)) ^ 2)) =
        S / 4 - (1 / 4) * ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (dnDelta u p.1 - dnDelta u p.2) ^ 2 +
           pMinus p.1 p.2 * (dnDelta u p.1 + dnDelta u p.2) ^ 2) := by
      have hswap0 :
          ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
            (∑ p ∈ upperPairs 4,
              (pPlus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) + (u p.2 - dnCoset0 s p.2)) ^ 2 +
               pMinus p.1 p.2 * ((u p.1 - dnCoset0 s p.1) - (u p.2 - dnCoset0 s p.2)) ^ 2)) =
          ∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
                ((u p.1 - dnCoset0 s p.1) + (u p.2 - dnCoset0 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
                ((u p.1 - dnCoset0 s p.1) - (u p.2 - dnCoset0 s p.2)) ^ 2) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun s _ => by ring
      have hswap1 :
          ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
            (∑ p ∈ upperPairs 4,
              (pPlus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) + (u p.2 - dnCoset1 s p.2)) ^ 2 +
               pMinus p.1 p.2 * ((u p.1 - dnCoset1 s p.1) - (u p.2 - dnCoset1 s p.2)) ^ 2)) =
          ∑ p ∈ upperPairs 4,
            (pPlus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
                ((u p.1 - dnCoset1 s p.1) + (u p.2 - dnCoset1 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
                ((u p.1 - dnCoset1 s p.1) - (u p.2 - dnCoset1 s p.2)) ^ 2) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun s _ => by ring
      rw [hswap0, hswap1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hcomb : ∀ p ∈ upperPairs 4,
          (1 : ℝ) / 2 * (pPlus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
                ((u p.1 - dnCoset0 s p.1) + (u p.2 - dnCoset0 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
                ((u p.1 - dnCoset0 s p.1) - (u p.2 - dnCoset0 s p.2)) ^ 2) +
          (1 : ℝ) / 2 * (pPlus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
                ((u p.1 - dnCoset1 s p.1) + (u p.2 - dnCoset1 s p.2)) ^ 2 +
             pMinus p.1 p.2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
                ((u p.1 - dnCoset1 s p.1) - (u p.2 - dnCoset1 s p.2)) ^ 2) =
          (pPlus p.1 p.2 + pMinus p.1 p.2) / 4 -
          (1 / 4) * (pPlus p.1 p.2 * (dnDelta u p.1 - dnDelta u p.2) ^ 2 +
                     pMinus p.1 p.2 * (dnDelta u p.1 + dnDelta u p.2) ^ 2) := by
        intro p hp
        have hv := twoCoset_variance_identity u (ne_of_lt (mem_upperPairs.mp hp))
        have h1 := hv.1; have h2 := hv.2
        calc _ = pPlus p.1 p.2 * ((1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
                  ((u p.1 - dnCoset0 s p.1) + (u p.2 - dnCoset0 s p.2)) ^ 2 +
                (1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
                  ((u p.1 - dnCoset1 s p.1) + (u p.2 - dnCoset1 s p.2)) ^ 2) +
              pMinus p.1 p.2 * ((1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamA u) s *
                  ((u p.1 - dnCoset0 s p.1) - (u p.2 - dnCoset0 s p.2)) ^ 2 +
                (1 : ℝ) / 2 * ∑ s : Fin 4 → Bool, boolProdWt (dnParamB u) s *
                  ((u p.1 - dnCoset1 s p.1) - (u p.2 - dnCoset1 s p.2)) ^ 2) := by ring
          _ = pPlus p.1 p.2 * (1 / 4 - (1 / 4) * (dnDelta u p.1 - dnDelta u p.2) ^ 2) +
              pMinus p.1 p.2 * (1 / 4 - (1 / 4) * (dnDelta u p.1 + dnDelta u p.2) ^ 2) := by
                rw [h1, h2]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hcomb, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have hvar_sum0 : ∑ p ∈ upperPairs 4,
        (pPlus p.1 p.2 * (dnDelta u p.1 - dnDelta u p.2) ^ 2 +
         pMinus p.1 p.2 * (dnDelta u p.1 + dnDelta u p.2) ^ 2) = 0 := by
      have hnn_sum : 0 ≤ ∑ p ∈ upperPairs 4,
          (pPlus p.1 p.2 * (dnDelta u p.1 - dnDelta u p.2) ^ 2 +
           pMinus p.1 p.2 * (dnDelta u p.1 + dnDelta u p.2) ^ 2) :=
        Finset.sum_nonneg fun p _ => add_nonneg (mul_nonneg (hnn p.1 p.2).1 (sq_nonneg _))
          (mul_nonneg (hnn p.1 p.2).2 (sq_nonneg _))
      linarith
    have hvar_term0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      add_nonneg (mul_nonneg (hnn p.1 p.2).1 (sq_nonneg _))
        (mul_nonneg (hnn p.1 p.2).2 (sq_nonneg _))).mp hvar_sum0
    have hΔ_nn : ∀ i : Fin 4, 0 ≤ dnDelta u i := fun i => by
      unfold dnDelta; exact le_min (by linarith [(hu i).1]) (by linarith [(hu i).2])
    have hΔ_plus : ∀ p ∈ upperPairs 4, 0 < pPlus p.1 p.2 → dnDelta u p.1 = dnDelta u p.2 := by
      intro p hp hpos
      have hz := hvar_term0 p hp
      have h1 : pPlus p.1 p.2 * (dnDelta u p.1 - dnDelta u p.2) ^ 2 = 0 := by
        nlinarith [mul_nonneg (hnn p.1 p.2).2 (sq_nonneg (dnDelta u p.1 + dnDelta u p.2)),
          mul_nonneg (hnn p.1 p.2).1 (sq_nonneg (dnDelta u p.1 - dnDelta u p.2))]
      rcases mul_eq_zero.mp h1 with h0 | hsq
      · linarith
      · linarith [sq_eq_zero_iff.mp hsq]
    have hΔ_minus : ∀ p ∈ upperPairs 4, 0 < pMinus p.1 p.2 →
        dnDelta u p.1 = 0 ∧ dnDelta u p.2 = 0 := by
      intro p hp hpos
      have hz := hvar_term0 p hp
      have h2 : pMinus p.1 p.2 * (dnDelta u p.1 + dnDelta u p.2) ^ 2 = 0 := by
        nlinarith [mul_nonneg (hnn p.1 p.2).1 (sq_nonneg (dnDelta u p.1 - dnDelta u p.2)),
          mul_nonneg (hnn p.1 p.2).2 (sq_nonneg (dnDelta u p.1 + dnDelta u p.2))]
      rcases mul_eq_zero.mp h2 with h0 | hsq
      · linarith
      · have hadd : dnDelta u p.1 + dnDelta u p.2 = 0 := sq_eq_zero_iff.mp hsq
        exact ⟨by linarith [hΔ_nn p.1, hΔ_nn p.2], by linarith [hΔ_nn p.1, hΔ_nn p.2]⟩
    -- Step II.2: Positive definiteness (`IsUnit B.det`) forces `∀ i, dnDelta u i = 0`,
    -- hence `∀ i, u i = 0 ∨ u i = 1/2`!
    have hΔ_all0 : ∀ i : Fin 4, dnDelta u i = 0 := by
      have hp0_zero := hΔ_minus p0 hp0mem hp0pos
      have hp0_ne : p0.1 ≠ p0.2 := ne_of_lt (mem_upperPairs.mp hp0mem)
      by_contra hnot
      push Not at hnot
      obtain ⟨a, ha⟩ := hnot
      by_cases htwo : ∃ b : Fin 4, b ≠ a ∧ dnDelta u b ≠ 0
      · obtain ⟨b, hba, hb⟩ := htwo
        -- Non-zero Δ set is `{a, b}`, zero Δ set is `{p0.1, p0.2}`; test `v = e_a - e_b`!
        let v : Fin 4 → ℝ := Pi.single a 1 - Pi.single b 1
        let x : Fin 4 → ℝ := M⁻¹.mulVec v
        have hMx : M.mulVec x = v := by
          dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
        have hv_ne : v ≠ 0 := by
          intro h0; have := congr_fun h0 a; simp [v, hba.symm] at this
        have hx_ne : x ≠ 0 := fun h0 => hv_ne (by rw [← hMx, h0, Matrix.mulVec_zero])
        have hBx0' : sqNorm (B.mulVec x) = 0 := by
          rw [hQuad x, hMx]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
          by_cases h1 : (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)
          · have hpm0 : pMinus p.1 p.2 = 0 := by
              rcases eq_or_lt_of_le (hnn p.1 p.2).2 with h0 | hpos
              · exact h0.symm
              · have := hΔ_minus p hp hpos
                rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact absurd this.1 ha | exact absurd this.2 ha
            rw [hpm0, zero_mul, add_zero]
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [v, hba, hba.symm]
          · by_cases h2 : (p.1 = a ∨ p.1 = b) ∨ (p.2 = a ∨ p.2 = b)
            · -- One endpoint in `{a, b}` (Δ ≠ 0), other outside `{a, b}` (hence in `{p0.1, p0.2}`, Δ = 0)!
              have hother0 : ∀ r : Fin 4, r ≠ a → r ≠ b → dnDelta u r = 0 := by
                intro r hra hrb
                have ha_ne1 : a ≠ p0.1 := fun h => ha (h ▸ hp0_zero.1)
                have ha_ne2 : a ≠ p0.2 := fun h => ha (h ▸ hp0_zero.2)
                have hb_ne1 : b ≠ p0.1 := fun h => hb (h ▸ hp0_zero.1)
                have hb_ne2 : b ≠ p0.2 := fun h => hb (h ▸ hp0_zero.2)
                have hfour : ({a, b, p0.1, p0.2} : Finset (Fin 4)) = Finset.univ := by
                  apply Finset.eq_univ_of_card
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp
                  · simp [hp0_ne]
                  · simp [hb_ne1, hb_ne2]
                  · simp [hba.symm, ha_ne1, ha_ne2]
                have hr : r ∈ ({a, b, p0.1, p0.2} : Finset (Fin 4)) := hfour ▸ Finset.mem_univ r
                simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl | rfl | rfl
                · exact absurd rfl hra
                · exact absurd rfl hrb
                · exact hp0_zero.1
                · exact hp0_zero.2
              have hΔ_ne : dnDelta u p.1 ≠ dnDelta u p.2 := by
                rcases h2 with (rfl | rfl) | (rfl | rfl)
                · have hp2b : p.2 ≠ b := fun h => h1 (Or.inl ⟨rfl, h⟩)
                  rw [hother0 p.2 hne.symm hp2b]; exact ha
                · have hp2a : p.2 ≠ a := fun h => h1 (Or.inr ⟨rfl, h⟩)
                  rw [hother0 p.2 hp2a hne.symm]; exact hb
                · have hp1b : p.1 ≠ b := fun h => h1 (Or.inr ⟨h, rfl⟩)
                  rw [hother0 p.1 hne hp1b]; exact ha.symm
                · have hp1a : p.1 ≠ a := fun h => h1 (Or.inl ⟨h, rfl⟩)
                  rw [hother0 p.1 hp1a hne]; exact hb.symm
              have hpp0 : pPlus p.1 p.2 = 0 := by
                rcases eq_or_lt_of_le (hnn p.1 p.2).1 with h0 | hpos
                · exact h0.symm
                · exact absurd (hΔ_plus p hp hpos) hΔ_ne
              have hpm0 : pMinus p.1 p.2 = 0 := by
                rcases eq_or_lt_of_le (hnn p.1 p.2).2 with h0 | hpos
                · exact h0.symm
                · have hzm := hΔ_minus p hp hpos
                  exact absurd (hzm.1.trans hzm.2.symm) hΔ_ne
              rw [hpp0, hpm0]; ring
            · push Not at h2
              have hv1 : v p.1 = 0 := by simp [v, h2.1.1, h2.1.2]
              have hv2 : v p.2 = 0 := by simp [v, h2.2.1, h2.2.2]
              rw [hv1, hv2]; ring
        have hBx0'' : B.mulVec x = 0 := (sqNorm_eq_zero_iff _).mp hBx0'
        exact hx_ne (mulVec_injective_of_isUnit_det hB (hBx0''.trans (Matrix.mulVec_zero B).symm))
      · push Not at htwo
        -- Unique `a` with `Δ a ≠ 0`; test `v = e_a`!
        let v : Fin 4 → ℝ := Pi.single a 1
        let x : Fin 4 → ℝ := M⁻¹.mulVec v
        have hMx : M.mulVec x = v := by
          dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
        have hv_ne : v ≠ 0 := by intro h0; have := congr_fun h0 a; simp [v] at this
        have hx_ne : x ≠ 0 := fun h0 => hv_ne (by rw [← hMx, h0, Matrix.mulVec_zero])
        have hBx0' : sqNorm (B.mulVec x) = 0 := by
          rw [hQuad x, hMx]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
          by_cases h1 : p.1 = a ∨ p.2 = a
          · have hΔ_ne : dnDelta u p.1 ≠ dnDelta u p.2 := by
              rcases h1 with rfl | rfl
              · rw [htwo p.2 hne.symm]; exact ha
              · rw [htwo p.1 hne]; exact ha.symm
            have hpp0 : pPlus p.1 p.2 = 0 := by
              rcases eq_or_lt_of_le (hnn p.1 p.2).1 with h0 | hpos
              · exact h0.symm
              · exact absurd (hΔ_plus p hp hpos) hΔ_ne
            have hpm0 : pMinus p.1 p.2 = 0 := by
              rcases eq_or_lt_of_le (hnn p.1 p.2).2 with h0 | hpos
              · exact h0.symm
              · have hzm := hΔ_minus p hp hpos
                exact absurd (hzm.1.trans hzm.2.symm) hΔ_ne
            rw [hpp0, hpm0]; ring
          · push Not at h1
            have hv1 : v p.1 = 0 := by simp [v, h1.1]
            have hv2 : v p.2 = 0 := by simp [v, h1.2]
            rw [hv1, hv2]; ring
        have hBx0'' : B.mulVec x = 0 := (sqNorm_eq_zero_iff _).mp hBx0'
        exact hx_ne (mulVec_injective_of_isUnit_det hB (hBx0''.trans (Matrix.mulVec_zero B).symm))
    have hu_bin : ∀ i : Fin 4, u i = 0 ∨ u i = 1 / 2 := by
      intro i
      have h0 := hΔ_all0 i
      unfold dnDelta at h0
      rcases min_cases (2 * u i) (1 - 2 * u i) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; linarith
      · right; linarith
    -- Step II.3: Classify by `|Su| = |{ i : u i = 1/2 }| ∈ {0, 1, 2, 3, 4}`!
    let Su : Finset (Fin 4) := Finset.univ.filter (fun i => u i = 1 / 2)
    have hSu_le : Su.card ≤ 4 := Finset.card_le_univ Su
    have hSu_ne0 : Su.card ≠ 0 := by
      intro h0
      have hall0 : ∀ i : Fin 4, u i = 0 := fun i => by
        have hi : i ∉ Su := by rw [Finset.card_eq_zero.mp h0]; simp
        simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hu_bin i with h | h
        · exact h
        · exact absurd h hi
      have hd := hdeep u (Or.inl fun i => ⟨0, by simp [hall0 i]⟩)
      simp only [sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero] at hd
      linarith
    have hSu_ne4 : Su.card ≠ 4 := by
      intro h4
      have hallH : ∀ i : Fin 4, u i = 1 / 2 := fun i => by
        have hSu_univ : Su = Finset.univ := Finset.eq_univ_of_card Su (by simpa using h4)
        have hi : i ∈ Su := by rw [hSu_univ]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      have hd := hdeep u (Or.inr fun i => ⟨0, by simp [hallH i]⟩)
      simp only [sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, Finset.sum_const_zero] at hd
      linarith
    -- Helper for `|Su| = 1` or `|Su| = 3`: unique minority coordinate `k` forces star support `⟹ V(A_4)`!
    have hstar_of_single : ∀ (k : Fin 4) (w : Fin 4 → ℝ), IsInDnDual w →
        (u k - w k) ^ 2 = 1 / 4 → (∀ i : Fin 4, i ≠ k → u i - w i = 0) →
        IsVoronoiFirstKind B := by
      intro k w hw hwk hwother
      have hd := hdeep w hw
      have hterm : ∀ p ∈ upperPairs 4,
          pPlus p.1 p.2 * ((u p.1 - w p.1) + (u p.2 - w p.2)) ^ 2 +
          pMinus p.1 p.2 * ((u p.1 - w p.1) - (u p.2 - w p.2)) ^ 2 =
          if p.1 = k ∨ p.2 = k then (pPlus p.1 p.2 + pMinus p.1 p.2) / 4 else 0 := by
        intro p hp
        have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
        by_cases h1 : p.1 = k
        · have h2 : p.2 ≠ k := fun h => hne (h1.trans h.symm)
          simp only [h1, true_or, ↓reduceIte, hwother p.2 h2, add_zero, sub_zero, hwk]; ring
        · by_cases h2 : p.2 = k
          · simp only [h2, or_true, ↓reduceIte, hwother p.1 h1, zero_add, zero_sub, neg_sq, hwk]; ring
          · simp only [h1, h2, or_self, ↓reduceIte, hwother p.1 h1, hwother p.2 h2]; ring
      rw [Finset.sum_congr rfl hterm] at hd
      have hdiff_zero : ∑ p ∈ upperPairs 4,
          (if p.1 = k ∨ p.2 = k then 0 else (pPlus p.1 p.2 + pMinus p.1 p.2) / 4) = 0 := by
        have hadd : (∑ p ∈ upperPairs 4,
            (if p.1 = k ∨ p.2 = k then (pPlus p.1 p.2 + pMinus p.1 p.2) / 4 else 0)) +
            (∑ p ∈ upperPairs 4,
            (if p.1 = k ∨ p.2 = k then 0 else (pPlus p.1 p.2 + pMinus p.1 p.2) / 4)) = S / 4 := by
          rw [← Finset.sum_add_distrib]
          dsimp only [S]; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
        have hnn_rem : 0 ≤ ∑ p ∈ upperPairs 4,
            (if p.1 = k ∨ p.2 = k then 0 else (pPlus p.1 p.2 + pMinus p.1 p.2) / 4) :=
          Finset.sum_nonneg fun p _ => by
            split_ifs
            · exact le_refl 0
            · linarith [(hnn p.1 p.2).1, (hnn p.1 p.2).2]
        linarith
      have hall_rem0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => by
        split_ifs
        · exact le_refl 0
        · linarith [(hnn p.1 p.2).1, (hnn p.1 p.2).2]).mp hdiff_zero
      have havoid0 : ∀ i j : Fin 4, i ≠ j → i ≠ k → j ≠ k →
          (if i < j then pPlus i j else pPlus j i) = 0 ∧
          (if i < j then pMinus i j else pMinus j i) = 0 := by
        intro i j hij hik hjk
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hz := hall_rem0 (i, j) (mem_upperPairs.mpr hlt)
          simp only [hik, hjk, or_self, ↓reduceIte] at hz
          simp only [hlt, ↓reduceIte]
          exact ⟨by linarith [(hnn i j).1, (hnn i j).2], by linarith [(hnn i j).1, (hnn i j).2]⟩
        · have hz := hall_rem0 (j, i) (mem_upperPairs.mpr hgt)
          simp only [hjk, hik, or_self, ↓reduceIte] at hz
          simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte]
          exact ⟨by linarith [(hnn j i).1, (hnn j i).2], by linarith [(hnn j i).1, (hnn j i).2]⟩
      let π : Equiv.Perm (Fin 4) := Equiv.swap 0 k
      have hp := DnCone_perm hM hnn hMem hSurj hQuad π
      have hne_k : ∀ r : Fin 4, r ≠ 0 → π r ≠ k := fun r hr h =>
        hr (π.injective (h.trans (Equiv.swap_apply_left 0 k).symm))
      exact DnCone_4D_voronoiFirstKind_of_star hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2.1
        (havoid0 (π 1) (π 2) (fun h => by have := π.injective h; simp at this)
          (hne_k 1 (by decide)) (hne_k 2 (by decide)))
        (havoid0 (π 1) (π 3) (fun h => by have := π.injective h; simp at this)
          (hne_k 1 (by decide)) (hne_k 3 (by decide)))
        (havoid0 (π 2) (π 3) (fun h => by have := π.injective h; simp at this)
          (hne_k 2 (by decide)) (hne_k 3 (by decide)))
    -- Split `Su.card ∈ {1, 2, 3}`!
    have hSu123 : Su.card = 1 ∨ Su.card = 3 ∨ Su.card = 2 := by omega
    rcases hSu123 with h1 | h3 | h2
    · -- `|Su| = 1`: test `w = 0`
      right
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      have huk : u k = 1 / 2 := by
        have hkm : k ∈ Su := by rw [hk]; exact Finset.mem_singleton_self k
        exact (Finset.mem_filter.mp hkm).2
      have huo : ∀ i : Fin 4, i ≠ k → u i = 0 := fun i hik => by
        have hi : i ∉ Su := by rw [hk]; simp [hik]
        simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hu_bin i with h | h
        · exact h
        · exact absurd h hi
      exact hstar_of_single k 0 (Or.inl fun _ => ⟨0, by simp⟩)
        (by simp [huk]; norm_num) (fun i hi => by simp [huo i hi])
    · -- `|Su| = 3`: test `w = fun _ => 1 / 2`
      right
      have hSuc : Suᶜ.card = 1 := by
        have := Finset.card_compl_add_card Su
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hSuc
      have huk : u k = 0 := by
        have hkm : k ∉ Su := Finset.mem_compl.mp (hk ▸ Finset.mem_singleton_self k)
        simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hkm
        rcases hu_bin k with h | h
        · exact h
        · exact absurd h hkm
      have huo : ∀ i : Fin 4, i ≠ k → u i = 1 / 2 := fun i hik => by
        have hi : i ∉ Suᶜ := by rw [hk]; simp [hik]
        rw [Finset.mem_compl, not_not] at hi
        exact (Finset.mem_filter.mp hi).2
      exact hstar_of_single k (fun _ => 1 / 2) (Or.inr fun _ => ⟨0, by norm_num⟩)
        (by rw [huk]; norm_num) (fun i hi => by rw [huo i hi]; ring)
    · -- `|Su| = 2`: permute so `u = ![1/2, 1/2, 0, 0]`!
      obtain ⟨a0, a1, ha01, hSueq⟩ := Finset.card_eq_two.mp h2
      have hSuc2 : Suᶜ.card = 2 := by
        have := Finset.card_compl_add_card Su
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨b2, b3, hb23, hSuceq⟩ := Finset.card_eq_two.mp hSuc2
      have hne_ab : ∀ x ∈ ({a0, a1} : Finset (Fin 4)), ∀ y ∈ ({b2, b3} : Finset (Fin 4)), x ≠ y := by
        intro x hx y hy hxy
        exact (Finset.mem_compl.mp (hSuceq ▸ hy)) (hxy ▸ hSueq ▸ hx)
      let f : Fin 4 → Fin 4 := ![a0, a1, b2, b3]
      have hf_inj : Function.Injective f := by
        intro r s hrs
        have h02 := hne_ab a0 (by simp) b2 (by simp)
        have h03 := hne_ab a0 (by simp) b3 (by simp)
        have h12 := hne_ab a1 (by simp) b2 (by simp)
        have h13 := hne_ab a1 (by simp) b3 (by simp)
        fin_cases r <;> fin_cases s <;> simp [f] at hrs ⊢
        all_goals first
          | exact absurd hrs ha01 | exact absurd hrs.symm ha01
          | exact absurd hrs hb23 | exact absurd hrs.symm hb23
          | exact absurd hrs h02 | exact absurd hrs.symm h02
          | exact absurd hrs h03 | exact absurd hrs.symm h03
          | exact absurd hrs h12 | exact absurd hrs.symm h12
          | exact absurd hrs h13 | exact absurd hrs.symm h13
      let π : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hP := DnCone_perm hM hnn hMem hSurj hQuad π
      let M' := (Matrix.of fun i j => if j = π i then (1 : ℝ) else 0) * M
      let pP' : Fin 4 → Fin 4 → ℝ := fun i j =>
        if π i < π j then pPlus (π i) (π j) else pPlus (π j) (π i)
      let pM' : Fin 4 → Fin 4 → ℝ := fun i j =>
        if π i < π j then pMinus (π i) (π j) else pMinus (π j) (π i)
      have hM' : IsUnit M'.det := hP.1
      have hnn' : ∀ i j, 0 ≤ pP' i j ∧ 0 ≤ pM' i j := hP.2.1
      have hMem' : ∀ z : Fin 4 → ℤ, IsInDnDual (M'.mulVec (intCastVec z)) := hP.2.2.1
      have hSurj' : ∀ w : Fin 4 → ℝ, IsInDnDual w → ∃ z : Fin 4 → ℤ, M'.mulVec (intCastVec z) = w :=
        hP.2.2.2.1
      have hQuad' : ∀ x : Fin 4 → ℝ,
          sqNorm (B.mulVec x) =
            ∑ p ∈ upperPairs 4,
              (pP' p.1 p.2 * (M'.mulVec x p.1 + M'.mulVec x p.2) ^ 2 +
               pM' p.1 p.2 * (M'.mulVec x p.1 - M'.mulVec x p.2) ^ 2) := hP.2.2.2.2.2.1
      have hS' : ∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2) = S := hP.2.2.2.2.2.2
      have hS'pos : 0 < ∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2) := hS'.symm ▸ hSpos
      have hlam' : lambda1Sq (dualBasis B) =
          4 / (∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2)) := hS'.symm ▸ hlam
      have hu_b2 : u b2 = 0 := by
        have hm : b2 ∉ Su := Finset.mem_compl.mp (hSuceq ▸ Finset.mem_insert_self _ _)
        simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hu_bin b2 with h | h
        · exact h
        · exact absurd h hm
      have hu_b3 : u b3 = 0 := by
        have hm : b3 ∉ Su :=
          Finset.mem_compl.mp (hSuceq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hu_bin b3 with h | h
        · exact h
        · exact absurd h hm
      let u' : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
      have hu'_eq : ∀ i : Fin 4, u (π i) = u' i := by
        have hu_a0 : u a0 = 1 / 2 := by
          have hm : a0 ∈ Su := by rw [hSueq]; exact Finset.mem_insert_self _ _
          exact (Finset.mem_filter.mp hm).2
        have hu_a1 : u a1 = 1 / 2 := by
          have hm : a1 ∈ Su := by rw [hSueq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.mem_filter.mp hm).2
        intro i
        fin_cases i <;> simp [π, f, u', hu_a0, hu_a1, hu_b2, hu_b3]
      have hdeep' : ∀ w' : Fin 4 → ℝ, IsInDnDual w' →
          (∑ p ∈ upperPairs 4, (pP' p.1 p.2 + pM' p.1 p.2)) / 4 ≤
            ∑ p ∈ upperPairs 4,
              (pP' p.1 p.2 * ((u' p.1 - w' p.1) + (u' p.2 - w' p.2)) ^ 2 +
               pM' p.1 p.2 * ((u' p.1 - w' p.1) - (u' p.2 - w' p.2)) ^ 2) := by
        intro w' hw'
        rw [hS']
        let w : Fin 4 → ℝ := fun i => w' (π.symm i)
        have hw : IsInDnDual w := by
          rcases hw' with hInt | hHalf
          · left; intro i; exact hInt (π.symm i)
          · right; intro i; exact hHalf (π.symm i)
        have hd := hdeep w hw
        have hrew : ∑ p ∈ upperPairs 4,
            (pP' p.1 p.2 * ((u' p.1 - w' p.1) + (u' p.2 - w' p.2)) ^ 2 +
             pM' p.1 p.2 * ((u' p.1 - w' p.1) - (u' p.2 - w' p.2)) ^ 2) =
            ∑ p ∈ upperPairs 4,
              (pPlus p.1 p.2 * ((u p.1 - w p.1) + (u p.2 - w p.2)) ^ 2 +
               pMinus p.1 p.2 * ((u p.1 - w p.1) - (u p.2 - w p.2)) ^ 2) := by
          let φ : Fin 4 × Fin 4 → Fin 4 × Fin 4 :=
            fun p => if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1)
          refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
          · intro p hp
            have hne : π p.1 ≠ π p.2 := fun h => ne_of_lt (mem_upperPairs.mp hp) (π.injective h)
            rw [mem_upperPairs]; dsimp only [φ]
            rcases lt_or_gt_of_ne hne with h | h <;> simp [h, not_lt.mpr (le_of_lt h)]
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := mem_upperPairs.mp hp₁; have h2 := mem_upperPairs.mp hp₂
            dsimp only [φ] at heq
            split_ifs at heq with c1 c2 c2
            · exact Prod.ext (π.injective (congr_arg Prod.fst heq)) (π.injective (congr_arg Prod.snd heq))
            · have ha : p₁.1 = p₂.2 := π.injective (congr_arg Prod.fst heq)
              have hb : p₁.2 = p₂.1 := π.injective (congr_arg Prod.snd heq)
              exact absurd (lt_trans h1 (hb ▸ h2)) (by rw [ha]; exact lt_irrefl _)
            · have ha : p₁.2 = p₂.1 := π.injective (congr_arg Prod.fst heq)
              have hb : p₁.1 = p₂.2 := π.injective (congr_arg Prod.snd heq)
              exact absurd (lt_trans h2 (hb ▸ h1)) (by rw [ha]; exact lt_irrefl _)
            · exact Prod.ext (π.injective (congr_arg Prod.snd heq)) (π.injective (congr_arg Prod.fst heq))
          · intro q hq
            have hlt := mem_upperPairs.mp hq
            have hne : π.symm q.1 ≠ π.symm q.2 := fun h => ne_of_lt hlt (π.symm.injective h)
            rcases lt_or_gt_of_ne hne with h | h
            · exact ⟨(π.symm q.1, π.symm q.2), mem_upperPairs.mpr h, by simp [φ, hlt]⟩
            · exact ⟨(π.symm q.2, π.symm q.1), mem_upperPairs.mpr h,
                by simp [φ, not_lt.mpr (le_of_lt hlt)]⟩
          · intro p _
            dsimp only [φ, pP', pM', w]
            rw [← hu'_eq p.1, ← hu'_eq p.2]
            split_ifs
            · simp only [Equiv.symm_apply_apply]
            · simp only [Equiv.symm_apply_apply]; ring
        linarith
      exact DnCone_4D_dichotomy_of_two_halves hB hM' hnn' hMem' hSurj' hQuad' hS'pos hlam' hdeep'

/-! ### 3. Part B: `V(A_4)` Rigidity Theorem (`voronoiFirstKind_4D_rigidity`) -/

/-- Case 1 (`K_{1,4}`): star superbase centered at `0` `⟹ Similar B 1`. -/
private lemma rigidity_4D_star {B1 : Matrix (Fin 4) (Fin 4) ℝ} (hB1 : IsUnit B1.det)
    (Sp : ObtuseSuperbase B1)
    (heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = 1)
    (h0off : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → Sp.conorm i j = 0) :
    Similar B1 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have heq1' : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = (4 : ℝ) / 4 := by norm_num; exact heq1
  obtain ⟨_, hequi⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB1).mp heq1'
  let p1 : ℝ := Sp.conorm 0 1
  let p2 : ℝ := Sp.conorm 0 2
  let p3 : ℝ := Sp.conorm 0 3
  let p4 : ℝ := Sp.conorm 0 4
  have hG : gram B1 = !![p1, 0, 0, 0; 0, p2, 0, 0; 0, 0, p3, 0; 0, 0, 0, p4] := by
    ext r s
    rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
    by_cases hrs : r = s
    · subst hrs
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm r.succ]
      fin_cases r
      · change ∑ j ∈ Finset.univ.erase (1 : Fin 5), Sp.conorm 1 j = p1
        have her : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
        rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 1 0,
          h0off 1 2 (by decide) (by decide) (by decide),
          h0off 1 3 (by decide) (by decide) (by decide),
          h0off 1 4 (by decide) (by decide) (by decide)]
        simp [p1]
      · change ∑ j ∈ Finset.univ.erase (2 : Fin 5), Sp.conorm 2 j = p2
        have her : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
        rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 2 0,
          h0off 2 1 (by decide) (by decide) (by decide),
          h0off 2 3 (by decide) (by decide) (by decide),
          h0off 2 4 (by decide) (by decide) (by decide)]
        simp [p2]
      · change ∑ j ∈ Finset.univ.erase (3 : Fin 5), Sp.conorm 3 j = p3
        have her : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
        rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 3 0,
          h0off 3 1 (by decide) (by decide) (by decide),
          h0off 3 2 (by decide) (by decide) (by decide),
          h0off 3 4 (by decide) (by decide) (by decide)]
        simp [p3]
      · change ∑ j ∈ Finset.univ.erase (4 : Fin 5), Sp.conorm 4 j = p4
        have her : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
        rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 4 0,
          h0off 4 1 (by decide) (by decide) (by decide),
          h0off 4 2 (by decide) (by decide) (by decide),
          h0off 4 3 (by decide) (by decide) (by decide)]
        simp [p4]
    · have hdot : dot (Sp.v r.succ) (Sp.v s.succ) = -Sp.conorm r.succ s.succ := by
        simp [ObtuseSuperbase.conorm]
      rw [hdot, h0off r.succ s.succ (Fin.succ_ne_zero r) (Fin.succ_ne_zero s)
        (fun h => hrs (Fin.succ_injective _ h))]
      fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | simp
  have hpos : ∀ k : Fin 4, 0 < Sp.conorm 0 k.succ := by
    intro k
    have hcut := Sp.cut_conorm_pos hB1 {k.succ} (by simp) (by fin_cases k <;> decide)
    rw [Finset.sum_singleton] at hcut
    have hcomp : ({k.succ} : Finset (Fin 5))ᶜ = Finset.univ.erase k.succ := by
      ext x; simp
    rw [hcomp] at hcut
    have h0mem : (0 : Fin 5) ∈ Finset.univ.erase k.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero k).symm, Finset.mem_univ 0⟩
    rw [← Finset.add_sum_erase _ _ h0mem] at hcut
    have hrest0 : ∑ j ∈ (Finset.univ.erase k.succ).erase 0, Sp.conorm k.succ j = 0 :=
      Finset.sum_eq_zero fun j hj =>
        h0off k.succ j (Fin.succ_ne_zero k) (Finset.ne_of_mem_erase hj)
          (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj).2).symm
    rw [hrest0, add_zero, Sp.conorm_symm] at hcut
    exact hcut
  have hp1 : 0 < p1 := hpos 0
  have hp2 : 0 < p2 := hpos 1
  have hp3 : 0 < p3 := hpos 2
  have hp4 : 0 < p4 := hpos 3
  have hGinv : (gram B1)⁻¹ = !![p1⁻¹, 0, 0, 0; 0, p2⁻¹, 0, 0; 0, 0, p3⁻¹, 0; 0, 0, 0, p4⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, ne_of_gt hp1, ne_of_gt hp2,
        ne_of_gt hp3, ne_of_gt hp4]
  have heff1 : effRes B1 0 1 = p1⁻¹ := by
    rw [effRes_eq_dot_invGram hB1, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff2 : effRes B1 0 2 = p2⁻¹ := by
    rw [effRes_eq_dot_invGram hB1, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff3 : effRes B1 0 3 = p3⁻¹ := by
    rw [effRes_eq_dot_invGram hB1, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff4 : effRes B1 0 4 = p4⁻¹ := by
    rw [effRes_eq_dot_invGram hB1, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have hp12 : p1 = p2 := inv_injective (by linarith [(hequi 0 1 hp1).2, (hequi 0 2 hp2).2])
  have hp13 : p1 = p3 := inv_injective (by linarith [(hequi 0 1 hp1).2, (hequi 0 3 hp3).2])
  have hp14 : p1 = p4 := inv_injective (by linarith [(hequi 0 1 hp1).2, (hequi 0 4 hp4).2])
  have hsim_id : Similar (1 : Matrix (Fin 4) (Fin 4) ℝ) B1 := by
    rw [similar_iff_gram (by simp) hB1]
    refine ⟨Real.sqrt p1, 1, Real.sqrt_pos.mpr hp1, by simp, ?_⟩
    rw [map_intCast_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hG,
      ← hp12, ← hp13, ← hp14, Real.sq_sqrt (le_of_lt hp1)]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [gram]
  exact hsim_id.symm

/-- Case 2a-i (`S_{2,3}`): edges `(0,2), (1,2), (0,3), (0,4)` `⟹ Similar B 1`. -/
private lemma rigidity_4D_S23 {B2 : Matrix (Fin 4) (Fin 4) ℝ} (hB2 : IsUnit B2.det)
    (Sp : ObtuseSuperbase B2)
    (heq2 : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = 1)
    (h01 : Sp.conorm 0 1 = 0) (h23 : Sp.conorm 2 3 = 0)
    (h24 : Sp.conorm 2 4 = 0) (h34 : Sp.conorm 3 4 = 0)
    (h13 : Sp.conorm 1 3 = 0) (h14 : Sp.conorm 1 4 = 0)
    (ha2 : 0 < Sp.conorm 0 2) (hb2 : 0 < Sp.conorm 1 2)
    (ha3 : 0 < Sp.conorm 0 3) (ha4 : 0 < Sp.conorm 0 4) :
    Similar B2 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have heq2' : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = (4 : ℝ) / 4 := by norm_num; exact heq2
  obtain ⟨_, hequi⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB2).mp heq2'
  let a2 : ℝ := Sp.conorm 0 2
  let b2 : ℝ := Sp.conorm 1 2
  let a3 : ℝ := Sp.conorm 0 3
  let a4 : ℝ := Sp.conorm 0 4
  have hG : gram B2 = !![b2, -b2, 0, 0; -b2, a2 + b2, 0, 0; 0, 0, a3, 0; 0, 0, 0, a4] := by
    ext r s
    rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
    fin_cases r <;> fin_cases s
    · change dot (Sp.v 1) (Sp.v 1) = b2
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 1]
      have her : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 1 0, h01, h13, h14]
      simp [b2]
    · change dot (Sp.v 1) (Sp.v 2) = -b2; simp [ObtuseSuperbase.conorm, b2]
    · change dot (Sp.v 1) (Sp.v 3) = 0; rw [show dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 by simp [ObtuseSuperbase.conorm], h13, neg_zero]
    · change dot (Sp.v 1) (Sp.v 4) = 0; rw [show dot (Sp.v 1) (Sp.v 4) = -Sp.conorm 1 4 by simp [ObtuseSuperbase.conorm], h14, neg_zero]
    · change dot (Sp.v 2) (Sp.v 1) = -b2; rw [dot_comm]; simp [ObtuseSuperbase.conorm, b2]
    · change dot (Sp.v 2) (Sp.v 2) = a2 + b2
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 2]
      have her : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 2 0,
        Sp.conorm_symm 2 1, h23, h24]
      simp [a2, b2]
    · change dot (Sp.v 2) (Sp.v 3) = 0; rw [show dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 by simp [ObtuseSuperbase.conorm], h23, neg_zero]
    · change dot (Sp.v 2) (Sp.v 4) = 0; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 3) (Sp.v 1) = 0; rw [dot_comm]; rw [show dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 by simp [ObtuseSuperbase.conorm], h13, neg_zero]
    · change dot (Sp.v 3) (Sp.v 2) = 0; rw [dot_comm]; rw [show dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 by simp [ObtuseSuperbase.conorm], h23, neg_zero]
    · change dot (Sp.v 3) (Sp.v 3) = a3
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 3]
      have her : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 3 0,
        Sp.conorm_symm 3 1, h13, Sp.conorm_symm 3 2, h23, h34]
      simp [a3]
    · change dot (Sp.v 3) (Sp.v 4) = 0; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 1) = 0; rw [dot_comm]; rw [show dot (Sp.v 1) (Sp.v 4) = -Sp.conorm 1 4 by simp [ObtuseSuperbase.conorm], h14, neg_zero]
    · change dot (Sp.v 4) (Sp.v 2) = 0; rw [dot_comm]; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 4) (Sp.v 3) = 0; rw [dot_comm]; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 4) = a4
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 4]
      have her : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 4 0,
        Sp.conorm_symm 4 1, h14, Sp.conorm_symm 4 2, h24, Sp.conorm_symm 4 3, h34]
      simp [a4]
  have hGinv : (gram B2)⁻¹ =
      !![a2⁻¹ + b2⁻¹, a2⁻¹, 0, 0;
         a2⁻¹,        a2⁻¹, 0, 0;
         0,           0,    a3⁻¹, 0;
         0,           0,    0,    a4⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    have ha2ne : a2 ≠ 0 := ne_of_gt ha2
    have hb2ne : b2 ≠ 0 := ne_of_gt hb2
    have ha3ne : a3 ≠ 0 := ne_of_gt ha3
    have ha4ne : a4 ≠ 0 := ne_of_gt ha4
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | done | (field_simp [ha2ne, hb2ne, ha3ne, ha4ne]; done) | (field_simp [ha2ne, hb2ne, ha3ne, ha4ne]; ring)
  have heff02 : effRes B2 0 2 = a2⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff12 : effRes B2 1 2 = b2⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff03 : effRes B2 0 3 = a3⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff04 : effRes B2 0 4 = a4⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have h1 : a2 = b2 := inv_injective (by linarith [(hequi 0 2 ha2).2, (hequi 1 2 hb2).2])
  have h2 : a2 = a3 := inv_injective (by linarith [(hequi 0 2 ha2).2, (hequi 0 3 ha3).2])
  have h3 : a2 = a4 := inv_injective (by linarith [(hequi 0 2 ha2).2, (hequi 0 4 ha4).2])
  let U : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, -1, 0, 0;
       0,  1, 0, 0;
       0,  0, 1, 0;
       0,  0, 0, 1]
  have hU : IsUnit U.det := by
    have : U.det = 1 := by decide
    rw [this]; exact isUnit_one
  have hsim : Similar (1 : Matrix (Fin 4) (Fin 4) ℝ) B2 := by
    rw [similar_iff_gram (by simp) hB2]
    refine ⟨Real.sqrt a2, U, Real.sqrt_pos.mpr ha2, hU, ?_⟩
    rw [hG, ← h1, ← h2, ← h3, Real.sq_sqrt (le_of_lt ha2)]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [gram, U, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  exact hsim.symm

/-- Case 2a-ii (`P_5`): edges `(0,2), (1,2), (0,3), (1,4)` `⟹ Similar B 1`. -/
private lemma rigidity_4D_P5 {B2 : Matrix (Fin 4) (Fin 4) ℝ} (hB2 : IsUnit B2.det)
    (Sp : ObtuseSuperbase B2)
    (heq2 : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = 1)
    (h01 : Sp.conorm 0 1 = 0) (h23 : Sp.conorm 2 3 = 0)
    (h24 : Sp.conorm 2 4 = 0) (h34 : Sp.conorm 3 4 = 0)
    (h13 : Sp.conorm 1 3 = 0) (h04 : Sp.conorm 0 4 = 0)
    (ha2 : 0 < Sp.conorm 0 2) (hb2 : 0 < Sp.conorm 1 2)
    (ha3 : 0 < Sp.conorm 0 3) (hb4 : 0 < Sp.conorm 1 4) :
    Similar B2 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have heq2' : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = (4 : ℝ) / 4 := by norm_num; exact heq2
  obtain ⟨_, hequi⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB2).mp heq2'
  let a2 : ℝ := Sp.conorm 0 2
  let b2 : ℝ := Sp.conorm 1 2
  let a3 : ℝ := Sp.conorm 0 3
  let b4 : ℝ := Sp.conorm 1 4
  have hG : gram B2 =
      !![b2 + b4, -b2,     0,  -b4;
         -b2,     a2 + b2, 0,   0;
         0,       0,       a3,  0;
         -b4,     0,       0,   b4] := by
    ext r s
    rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
    fin_cases r <;> fin_cases s
    · change dot (Sp.v 1) (Sp.v 1) = b2 + b4
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 1]
      have her : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 1 0, h01, h13]
      simp [b2, b4]
    · change dot (Sp.v 1) (Sp.v 2) = -b2; simp [ObtuseSuperbase.conorm, b2]
    · change dot (Sp.v 1) (Sp.v 3) = 0; rw [show dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 by simp [ObtuseSuperbase.conorm], h13, neg_zero]
    · change dot (Sp.v 1) (Sp.v 4) = -b4; simp [ObtuseSuperbase.conorm, b4]
    · change dot (Sp.v 2) (Sp.v 1) = -b2; rw [dot_comm]; simp [ObtuseSuperbase.conorm, b2]
    · change dot (Sp.v 2) (Sp.v 2) = a2 + b2
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 2]
      have her : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 2 0,
        Sp.conorm_symm 2 1, h23, h24]
      simp [a2, b2]
    · change dot (Sp.v 2) (Sp.v 3) = 0; rw [show dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 by simp [ObtuseSuperbase.conorm], h23, neg_zero]
    · change dot (Sp.v 2) (Sp.v 4) = 0; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 3) (Sp.v 1) = 0; rw [dot_comm]; rw [show dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 by simp [ObtuseSuperbase.conorm], h13, neg_zero]
    · change dot (Sp.v 3) (Sp.v 2) = 0; rw [dot_comm]; rw [show dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 by simp [ObtuseSuperbase.conorm], h23, neg_zero]
    · change dot (Sp.v 3) (Sp.v 3) = a3
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 3]
      have her : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 3 0,
        Sp.conorm_symm 3 1, h13, Sp.conorm_symm 3 2, h23, h34]
      simp [a3]
    · change dot (Sp.v 3) (Sp.v 4) = 0; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 1) = -b4; rw [dot_comm]; simp [ObtuseSuperbase.conorm, b4]
    · change dot (Sp.v 4) (Sp.v 2) = 0; rw [dot_comm]; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 4) (Sp.v 3) = 0; rw [dot_comm]; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 4) = b4
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 4]
      have her : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 4 0, h04,
        Sp.conorm_symm 4 1, Sp.conorm_symm 4 2, h24, Sp.conorm_symm 4 3, h34]
      simp [b4]
  have hGinv : (gram B2)⁻¹ =
      !![a2⁻¹ + b2⁻¹, a2⁻¹, 0,    a2⁻¹ + b2⁻¹;
         a2⁻¹,        a2⁻¹, 0,    a2⁻¹;
         0,           0,    a3⁻¹, 0;
         a2⁻¹ + b2⁻¹, a2⁻¹, 0,    a2⁻¹ + b2⁻¹ + b4⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    have ha2ne : a2 ≠ 0 := ne_of_gt ha2
    have hb2ne : b2 ≠ 0 := ne_of_gt hb2
    have ha3ne : a3 ≠ 0 := ne_of_gt ha3
    have hb4ne : b4 ≠ 0 := ne_of_gt hb4
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | done | (field_simp [ha2ne, hb2ne, ha3ne, hb4ne]; done) | (field_simp [ha2ne, hb2ne, ha3ne, hb4ne]; ring)
  have heff02 : effRes B2 0 2 = a2⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff12 : effRes B2 1 2 = b2⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff03 : effRes B2 0 3 = a3⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff14 : effRes B2 1 4 = b4⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]; ring
  have h1 : a2 = b2 := inv_injective (by linarith [(hequi 0 2 ha2).2, (hequi 1 2 hb2).2])
  have h2 : a2 = a3 := inv_injective (by linarith [(hequi 0 2 ha2).2, (hequi 0 3 ha3).2])
  have h3 : a2 = b4 := inv_injective (by linarith [(hequi 0 2 ha2).2, (hequi 1 4 hb4).2])
  let U : Matrix (Fin 4) (Fin 4) ℤ :=
    !![ 1, -1, 0, 0;
        0,  1, 0, 0;
        0,  0, 1, 0;
       -1,  0, 0, 1]
  have hU : IsUnit U.det := by
    have : U.det = 1 := by decide
    rw [this]; exact isUnit_one
  have hsim : Similar (1 : Matrix (Fin 4) (Fin 4) ℝ) B2 := by
    rw [similar_iff_gram (by simp) hB2]
    refine ⟨Real.sqrt a2, U, Real.sqrt_pos.mpr ha2, hU, ?_⟩
    rw [hG, ← h1, ← h2, ← h3, Real.sq_sqrt (le_of_lt ha2)]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [gram, U, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  exact hsim.symm

/-- Case 2b (`C_4 + e`): 4-cycle `0-1-2-3-0` plus pendant `0-4` `⟹ Similar B A3PlusZBasis`. -/
private lemma rigidity_4D_C4_pendant {B3 : Matrix (Fin 4) (Fin 4) ℝ} (hB3 : IsUnit B3.det)
    (Sp : ObtuseSuperbase B3)
    (heq3 : coveringRadiusSq B3 * lambda1Sq (dualBasis B3) = 1)
    (h02 : Sp.conorm 0 2 = 0) (h13 : Sp.conorm 1 3 = 0)
    (h14 : Sp.conorm 1 4 = 0) (h24 : Sp.conorm 2 4 = 0) (h34 : Sp.conorm 3 4 = 0)
    (ha : 0 < Sp.conorm 0 1) (hb : 0 < Sp.conorm 1 2)
    (hc' : 0 < Sp.conorm 2 3) (hd : 0 < Sp.conorm 3 0) (he : 0 < Sp.conorm 0 4) :
    Similar B3 A3PlusZBasis := by
  have heq3' : coveringRadiusSq B3 * lambda1Sq (dualBasis B3) = (4 : ℝ) / 4 := by norm_num; exact heq3
  obtain ⟨_, hequi⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB3).mp heq3'
  let a : ℝ := Sp.conorm 0 1
  let b : ℝ := Sp.conorm 1 2
  let c' : ℝ := Sp.conorm 2 3
  let d : ℝ := Sp.conorm 3 0
  let e : ℝ := Sp.conorm 0 4
  have hG : gram B3 =
      !![a + b, -b,     0,      0;
         -b,    b + c', -c',    0;
         0,     -c',    c' + d, 0;
         0,     0,      0,      e] := by
    ext r s
    rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
    fin_cases r <;> fin_cases s
    · change dot (Sp.v 1) (Sp.v 1) = a + b
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 1]
      have her : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 1 0, h13, h14]
      simp [a, b]
    · change dot (Sp.v 1) (Sp.v 2) = -b; simp [ObtuseSuperbase.conorm, b]
    · change dot (Sp.v 1) (Sp.v 3) = 0; rw [show dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 by simp [ObtuseSuperbase.conorm], h13, neg_zero]
    · change dot (Sp.v 1) (Sp.v 4) = 0; rw [show dot (Sp.v 1) (Sp.v 4) = -Sp.conorm 1 4 by simp [ObtuseSuperbase.conorm], h14, neg_zero]
    · change dot (Sp.v 2) (Sp.v 1) = -b; rw [dot_comm]; simp [ObtuseSuperbase.conorm, b]
    · change dot (Sp.v 2) (Sp.v 2) = b + c'
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 2]
      have her : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 2 0, h02,
        Sp.conorm_symm 2 1, h24]
      simp [b, c']
    · change dot (Sp.v 2) (Sp.v 3) = -c'; simp [ObtuseSuperbase.conorm, c']
    · change dot (Sp.v 2) (Sp.v 4) = 0; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 3) (Sp.v 1) = 0; rw [dot_comm]; rw [show dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 by simp [ObtuseSuperbase.conorm], h13, neg_zero]
    · change dot (Sp.v 3) (Sp.v 2) = -c'; rw [dot_comm]; simp [ObtuseSuperbase.conorm, c']
    · change dot (Sp.v 3) (Sp.v 3) = c' + d
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 3]
      have her : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 3 1, h13,
        Sp.conorm_symm 3 2, h34]
      simp [c', d]; ring
    · change dot (Sp.v 3) (Sp.v 4) = 0; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 1) = 0; rw [dot_comm]; rw [show dot (Sp.v 1) (Sp.v 4) = -Sp.conorm 1 4 by simp [ObtuseSuperbase.conorm], h14, neg_zero]
    · change dot (Sp.v 4) (Sp.v 2) = 0; rw [dot_comm]; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 4) (Sp.v 3) = 0; rw [dot_comm]; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 4) = e
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 4]
      have her : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 4 0,
        Sp.conorm_symm 4 1, h14, Sp.conorm_symm 4 2, h24, Sp.conorm_symm 4 3, h34]
      simp [e]
  let r1 : ℝ := a⁻¹
  let r2 : ℝ := b⁻¹
  let r3 : ℝ := c'⁻¹
  let r4 : ℝ := d⁻¹
  let R : ℝ := r1 + r2 + r3 + r4
  have hr1 : 0 < r1 := inv_pos.mpr ha
  have hr2 : 0 < r2 := inv_pos.mpr hb
  have hr3 : 0 < r3 := inv_pos.mpr hc'
  have hr4 : 0 < r4 := inv_pos.mpr hd
  have hR : 0 < R := by dsimp [R]; linarith
  have hGinv : (gram B3)⁻¹ =
      !![r1 * (r2 + r3 + r4) / R,       r1 * (r3 + r4) / R,        r1 * r4 / R,                0;
         r1 * (r3 + r4) / R,            (r1 + r2) * (r3 + r4) / R, (r1 + r2) * r4 / R,         0;
         r1 * r4 / R,                   (r1 + r2) * r4 / R,        (r1 + r2 + r3) * r4 / R,    0;
         0,                             0,                         0,                          e⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have hc'' : 0 < c' := hc'
    have hd' : 0 < d := hd
    have he' : 0 < e := he
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, r1, r2, r3, r4, R] <;>
      first | done | (field_simp; done) | (field_simp; ring)
  have heff1 : effRes B3 0 1 = r1 * (R - r1) / R := by
    rw [effRes_eq_dot_invGram hB3, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]; ring
  have heff2 : effRes B3 1 2 = r2 * (R - r2) / R := by
    rw [effRes_eq_dot_invGram hB3, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]; ring
  have heff3 : effRes B3 2 3 = r3 * (R - r3) / R := by
    rw [effRes_eq_dot_invGram hB3, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]; ring
  have heff4 : effRes B3 3 0 = r4 * (R - r4) / R := by
    rw [effRes_eq_dot_invGram hB3, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]
  have heff5 : effRes B3 0 4 = e⁻¹ := by
    rw [effRes_eq_dot_invGram hB3, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have h12 : r1 * (R - r1) = r2 * (R - r2) := by
    have h := (hequi 0 1 ha).2.trans (hequi 1 2 hb).2.symm
    rw [heff1, heff2] at h; exact (div_left_inj₀ (ne_of_gt hR)).mp h
  have h23 : r2 * (R - r2) = r3 * (R - r3) := by
    have h := (hequi 1 2 hb).2.trans (hequi 2 3 hc').2.symm
    rw [heff2, heff3] at h; exact (div_left_inj₀ (ne_of_gt hR)).mp h
  have h34 : r3 * (R - r3) = r4 * (R - r4) := by
    have h := (hequi 2 3 hc').2.trans (hequi 3 0 hd).2.symm
    rw [heff3, heff4] at h; exact (div_left_inj₀ (ne_of_gt hR)).mp h
  have hr12 : r1 = r2 := by
    have hfac : (r1 - r2) * (r3 + r4) = 0 := by
      have hid : (r1 - r2) * (r3 + r4) = r1 * (R - r1) - r2 * (R - r2) := by dsimp [R]; ring
      rw [hid, h12, sub_self]
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  have hr23 : r2 = r3 := by
    have hfac : (r2 - r3) * (r1 + r4) = 0 := by
      have hid : (r2 - r3) * (r1 + r4) = r2 * (R - r2) - r3 * (R - r3) := by dsimp [R]; ring
      rw [hid, h23, sub_self]
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  have hr34 : r3 = r4 := by
    have hfac : (r3 - r4) * (r1 + r2) = 0 := by
      have hid : (r3 - r4) * (r1 + r2) = r3 * (R - r3) - r4 * (R - r4) := by dsimp [R]; ring
      rw [hid, h34, sub_self]
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  have hab : a = b := inv_injective hr12
  have hbc : b = c' := inv_injective hr23
  have hcd : c' = d := inv_injective hr34
  have hae : e = (4 / 3) * a := by
    have h := (hequi 0 1 ha).2.trans (hequi 0 4 he).2.symm
    rw [heff1, heff5] at h
    have hR4 : R = 4 * r1 := by dsimp [R]; linarith
    rw [hR4] at h
    have h34r : r1 * (4 * r1 - r1) / (4 * r1) = (3 / 4) * r1 := by
      field_simp [ne_of_gt hr1]; ring
    rw [h34r] at h
    have hinv : e⁻¹ = (3 / 4) * a⁻¹ := h.symm
    have he_ne : e ≠ 0 := ne_of_gt he
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp [he_ne, ha_ne] at hinv
    linarith
  have hsim : Similar A3PlusZBasis B3 := by
    rw [similar_iff_gram isUnit_det_A3PlusZBasis hB3]
    refine ⟨Real.sqrt a, 1, Real.sqrt_pos.mpr ha, by simp, ?_⟩
    rw [map_intCast_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hG,
      gram_A3PlusZBasis, ← hcd, ← hbc, ← hab, hae, Real.sq_sqrt (le_of_lt ha)]
    ext r s
    fin_cases r <;> fin_cases s <;> simp <;> ring
  exact hsim.symm

/-- Explicit Schur-complement inverse verification for the `K_{2,3}` reduced Laplacian with
opaque positive weights `a2, b2, a3, b3, a4, b4`. -/
private lemma K23_schur_inv (a2 b2 a3 b3 a4 b4 : ℝ)
    (ha2 : 0 < a2) (hb2 : 0 < b2) (ha3 : 0 < a3) (hb3 : 0 < b3) (ha4 : 0 < a4) (hb4 : 0 < b4) :
    let s2 := a2 + b2; let s3 := a3 + b3; let s4 := a4 + b4
    let α2 := b2 / s2; let α3 := b3 / s3; let α4 := b4 / s4
    let C := a2 * b2 / s2 + a3 * b3 / s3 + a4 * b4 / s4
    !![b2 + b3 + b4, -b2, -b3, -b4;
       -b2,          s2,   0,   0;
       -b3,           0,  s3,   0;
       -b4,           0,   0,  s4] *
    !![1 / C,  α2 / C,                α3 / C,                α4 / C;
       α2 / C, 1 / s2 + α2 ^ 2 / C,   α2 * α3 / C,           α2 * α4 / C;
       α3 / C, α3 * α2 / C,           1 / s3 + α3 ^ 2 / C,   α3 * α4 / C;
       α4 / C, α4 * α2 / C,           α4 * α3 / C,           1 / s4 + α4 ^ 2 / C] = 1 := by
  intro s2 s3 s4 α2 α3 α4 C
  have hs2 : s2 ≠ 0 := by dsimp [s2]; linarith
  have hs3 : s3 ≠ 0 := by dsimp [s3]; linarith
  have hs4 : s4 ≠ 0 := by dsimp [s4]; linarith
  have hCpos : 0 < C := by
    have t2 : 0 < a2 * b2 / s2 := by dsimp [s2]; positivity
    have t3 : 0 < a3 * b3 / s3 := by dsimp [s3]; positivity
    have t4 : 0 < a4 * b4 / s4 := by dsimp [s4]; positivity
    dsimp [C]; linarith
  have hC : C ≠ 0 := ne_of_gt hCpos
  have hschur : b2 + b3 + b4 - (b2 * α2 + b3 * α3 + b4 * α4) = C := by
    dsimp [C, α2, α3, α4, s2, s3, s4]
    have h2 : a2 + b2 ≠ 0 := by linarith
    have h3 : a3 + b3 ≠ 0 := by linarith
    have h4 : a4 + b4 ≠ 0 := by linarith
    field_simp [h2, h3, h4]; ring
  have hsα2 : s2 * α2 = b2 := by dsimp [α2]; field_simp [hs2]
  have hsα3 : s3 * α3 = b3 := by dsimp [α3]; field_simp [hs3]
  have hsα4 : s4 * α4 = b4 := by dsimp [α4]; field_simp [hs4]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  · have h1 : (b2 + b3 + b4) * C⁻¹ + -(b2 * (α2 / C)) + -(b3 * (α3 / C)) + -(b4 * (α4 / C)) =
        (b2 + b3 + b4 - (b2 * α2 + b3 * α3 + b4 * α4)) / C := by ring
    rw [h1, hschur, div_self hC]
  · have h1 : (b2 + b3 + b4) * (α2 / C) + -(b2 * (s2⁻¹ + α2 ^ 2 / C)) +
        -(b3 * (α3 * α2 / C)) + -(b4 * (α4 * α2 / C)) =
        (b2 + b3 + b4 - (b2 * α2 + b3 * α3 + b4 * α4)) * (α2 / C) - b2 / s2 := by ring
    rw [h1, hschur]; dsimp [α2]; field_simp [hC, hs2]; ring
  · have h1 : (b2 + b3 + b4) * (α3 / C) + -(b2 * (α2 * α3 / C)) +
        -(b3 * (s3⁻¹ + α3 ^ 2 / C)) + -(b4 * (α4 * α3 / C)) =
        (b2 + b3 + b4 - (b2 * α2 + b3 * α3 + b4 * α4)) * (α3 / C) - b3 / s3 := by ring
    rw [h1, hschur]; dsimp [α3]; field_simp [hC, hs3]; ring
  · have h1 : (b2 + b3 + b4) * (α4 / C) + -(b2 * (α2 * α4 / C)) +
        -(b3 * (α3 * α4 / C)) + -(b4 * (s4⁻¹ + α4 ^ 2 / C)) =
        (b2 + b3 + b4 - (b2 * α2 + b3 * α3 + b4 * α4)) * (α4 / C) - b4 / s4 := by ring
    rw [h1, hschur]; dsimp [α4]; field_simp [hC, hs4]; ring
  · field_simp [hC]; nlinarith [hsα2]
  · field_simp [hC, hs2]; nlinarith [hsα2]
  · field_simp [hC]; nlinarith [hsα2]
  · field_simp [hC]; nlinarith [hsα2]
  · field_simp [hC]; nlinarith [hsα3]
  · field_simp [hC]; nlinarith [hsα3]
  · field_simp [hC, hs3]; nlinarith [hsα3]
  · field_simp [hC]; nlinarith [hsα3]
  · field_simp [hC]; nlinarith [hsα4]
  · field_simp [hC]; nlinarith [hsα4]
  · field_simp [hC]; nlinarith [hsα4]
  · field_simp [hC, hs4]; nlinarith [hsα4]

/-- Case 2c (`K_{2,3}`): all 6 bipartite edges active `⟹ Similar B K23Basis`. -/
private lemma rigidity_4D_K23 {B2 : Matrix (Fin 4) (Fin 4) ℝ} (hB2 : IsUnit B2.det)
    (Sp : ObtuseSuperbase B2)
    (heq2 : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = 1)
    (h01 : Sp.conorm 0 1 = 0) (h23 : Sp.conorm 2 3 = 0)
    (h24 : Sp.conorm 2 4 = 0) (h34 : Sp.conorm 3 4 = 0)
    (ha2 : 0 < Sp.conorm 0 2) (hb2 : 0 < Sp.conorm 1 2)
    (ha3 : 0 < Sp.conorm 0 3) (hb3 : 0 < Sp.conorm 1 3)
    (ha4 : 0 < Sp.conorm 0 4) (hb4 : 0 < Sp.conorm 1 4) :
    Similar B2 K23Basis := by
  have heq2' : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = (4 : ℝ) / 4 := by norm_num; exact heq2
  obtain ⟨_, hequi⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB2).mp heq2'
  let a2 : ℝ := Sp.conorm 0 2
  let b2 : ℝ := Sp.conorm 1 2
  let a3 : ℝ := Sp.conorm 0 3
  let b3 : ℝ := Sp.conorm 1 3
  let a4 : ℝ := Sp.conorm 0 4
  let b4 : ℝ := Sp.conorm 1 4
  have hG : gram B2 =
      !![b2 + b3 + b4, -b2,     -b3,     -b4;
         -b2,          a2 + b2,  0,       0;
         -b3,          0,       a3 + b3,  0;
         -b4,          0,        0,      a4 + b4] := by
    ext r s
    rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
    fin_cases r <;> fin_cases s
    · change dot (Sp.v 1) (Sp.v 1) = b2 + b3 + b4
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 1]
      have her : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 1 0, h01]
      simp [b2, b3, b4]; ring
    · change dot (Sp.v 1) (Sp.v 2) = -b2; simp [ObtuseSuperbase.conorm, b2]
    · change dot (Sp.v 1) (Sp.v 3) = -b3; simp [ObtuseSuperbase.conorm, b3]
    · change dot (Sp.v 1) (Sp.v 4) = -b4; simp [ObtuseSuperbase.conorm, b4]
    · change dot (Sp.v 2) (Sp.v 1) = -b2; rw [dot_comm]; simp [ObtuseSuperbase.conorm, b2]
    · change dot (Sp.v 2) (Sp.v 2) = a2 + b2
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 2]
      have her : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 2 0,
        Sp.conorm_symm 2 1, h23, h24]
      simp [a2, b2]
    · change dot (Sp.v 2) (Sp.v 3) = 0; rw [show dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 by simp [ObtuseSuperbase.conorm], h23, neg_zero]
    · change dot (Sp.v 2) (Sp.v 4) = 0; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 3) (Sp.v 1) = -b3; rw [dot_comm]; simp [ObtuseSuperbase.conorm, b3]
    · change dot (Sp.v 3) (Sp.v 2) = 0; rw [dot_comm]; rw [show dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 by simp [ObtuseSuperbase.conorm], h23, neg_zero]
    · change dot (Sp.v 3) (Sp.v 3) = a3 + b3
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 3]
      have her : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 3 0,
        Sp.conorm_symm 3 1, Sp.conorm_symm 3 2, h23, h34]
      simp [a3, b3]
    · change dot (Sp.v 3) (Sp.v 4) = 0; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 1) = -b4; rw [dot_comm]; simp [ObtuseSuperbase.conorm, b4]
    · change dot (Sp.v 4) (Sp.v 2) = 0; rw [dot_comm]; rw [show dot (Sp.v 2) (Sp.v 4) = -Sp.conorm 2 4 by simp [ObtuseSuperbase.conorm], h24, neg_zero]
    · change dot (Sp.v 4) (Sp.v 3) = 0; rw [dot_comm]; rw [show dot (Sp.v 3) (Sp.v 4) = -Sp.conorm 3 4 by simp [ObtuseSuperbase.conorm], h34, neg_zero]
    · change dot (Sp.v 4) (Sp.v 4) = a4 + b4
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 4]
      have her : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 4 0,
        Sp.conorm_symm 4 1, Sp.conorm_symm 4 2, h24, Sp.conorm_symm 4 3, h34]
      simp [a4, b4]
  -- Explicit Schur-complement inverse!
  let s2 : ℝ := a2 + b2
  let s3 : ℝ := a3 + b3
  let s4 : ℝ := a4 + b4
  have hs2 : 0 < s2 := by dsimp [s2]; linarith
  have hs3 : 0 < s3 := by dsimp [s3]; linarith
  have hs4 : 0 < s4 := by dsimp [s4]; linarith
  let α2 : ℝ := b2 / s2
  let α3 : ℝ := b3 / s3
  let α4 : ℝ := b4 / s4
  let C : ℝ := a2 * b2 / s2 + a3 * b3 / s3 + a4 * b4 / s4
  have hC : 0 < C := by
    have t2 : 0 < a2 * b2 / s2 := by positivity
    have t3 : 0 < a3 * b3 / s3 := by positivity
    have t4 : 0 < a4 * b4 / s4 := by positivity
    dsimp [C]; linarith
  have hGinv : (gram B2)⁻¹ =
      !![1 / C,  α2 / C,                α3 / C,                α4 / C;
         α2 / C, 1 / s2 + α2 ^ 2 / C,   α2 * α3 / C,           α2 * α4 / C;
         α3 / C, α3 * α2 / C,           1 / s3 + α3 ^ 2 / C,   α3 * α4 / C;
         α4 / C, α4 * α2 / C,           α4 * α3 / C,           1 / s4 + α4 ^ 2 / C] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG]
    exact K23_schur_inv a2 b2 a3 b3 a4 b4 ha2 hb2 ha3 hb3 ha4 hb4
  have hCne : C ≠ 0 := ne_of_gt hC
  have hs2ne : s2 ≠ 0 := ne_of_gt hs2
  have hs3ne : s3 ≠ 0 := ne_of_gt hs3
  have hs4ne : s4 ≠ 0 := ne_of_gt hs4
  have heff02 : effRes B2 0 2 = 1 / s2 + α2 ^ 2 / C := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff12 : effRes B2 1 2 = 1 / s2 + (1 - α2) ^ 2 / C := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
    field_simp [hCne, hs2ne]; ring
  have heff03 : effRes B2 0 3 = 1 / s3 + α3 ^ 2 / C := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff13 : effRes B2 1 3 = 1 / s3 + (1 - α3) ^ 2 / C := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
    field_simp [hCne, hs3ne]; ring
  have heff04 : effRes B2 0 4 = 1 / s4 + α4 ^ 2 / C := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
  have heff14 : effRes B2 1 4 = 1 / s4 + (1 - α4) ^ 2 / C := by
    rw [effRes_eq_dot_invGram hB2, hGinv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_four, redInc, intCastVec, redIncInt]
    field_simp [hCne, hs4ne]; ring
  have hα2 : α2 = 1 / 2 := by
    have h := (hequi 0 2 ha2).2.trans (hequi 1 2 hb2).2.symm
    rw [heff02, heff12] at h
    have hsq : α2 ^ 2 / C = (1 - α2) ^ 2 / C := by linarith
    have hsq' : α2 ^ 2 = (1 - α2) ^ 2 := (div_left_inj₀ hCne).mp hsq
    linarith
  have hα3 : α3 = 1 / 2 := by
    have h := (hequi 0 3 ha3).2.trans (hequi 1 3 hb3).2.symm
    rw [heff03, heff13] at h
    have hsq : α3 ^ 2 / C = (1 - α3) ^ 2 / C := by linarith
    have hsq' : α3 ^ 2 = (1 - α3) ^ 2 := (div_left_inj₀ hCne).mp hsq
    linarith
  have hα4 : α4 = 1 / 2 := by
    have h := (hequi 0 4 ha4).2.trans (hequi 1 4 hb4).2.symm
    rw [heff04, heff14] at h
    have hsq : α4 ^ 2 / C = (1 - α4) ^ 2 / C := by linarith
    have hsq' : α4 ^ 2 = (1 - α4) ^ 2 := (div_left_inj₀ hCne).mp hsq
    linarith
  have hab2 : a2 = b2 := by
    have h : b2 = (1 / 2) * s2 := by
      have := hα2; dsimp [α2] at this; exact (div_eq_iff hs2ne).mp this
    dsimp [s2] at h; linarith
  have hab3 : a3 = b3 := by
    have h : b3 = (1 / 2) * s3 := by
      have := hα3; dsimp [α3] at this; exact (div_eq_iff hs3ne).mp this
    dsimp [s3] at h; linarith
  have hab4 : a4 = b4 := by
    have h : b4 = (1 / 2) * s4 := by
      have := hα4; dsimp [α4] at this; exact (div_eq_iff hs4ne).mp this
    dsimp [s4] at h; linarith
  have ha23 : a2 = a3 := by
    have h := (hequi 0 2 ha2).2.trans (hequi 0 3 ha3).2.symm
    rw [heff02, heff03, hα2, hα3] at h
    have hs : 1 / s2 = 1 / s3 := by linarith
    have hseq : s2 = s3 := by
      have : s2⁻¹ = s3⁻¹ := by simpa [one_div] using hs
      exact inv_injective this
    dsimp [s2, s3] at hseq; linarith
  have ha24 : a2 = a4 := by
    have h := (hequi 0 2 ha2).2.trans (hequi 0 4 ha4).2.symm
    rw [heff02, heff04, hα2, hα4] at h
    have hs : 1 / s2 = 1 / s4 := by linarith
    have hseq : s2 = s4 := by
      have : s2⁻¹ = s4⁻¹ := by simpa [one_div] using hs
      exact inv_injective this
    dsimp [s2, s4] at hseq; linarith
  have hsim : Similar K23Basis B2 := by
    rw [similar_iff_gram isUnit_det_K23Basis hB2]
    refine ⟨Real.sqrt a2, 1, Real.sqrt_pos.mpr ha2, by simp, ?_⟩
    rw [map_intCast_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hG,
      gram_K23Basis, ← hab2, ← hab3, ← hab4, ← ha23, ← ha24, Real.sq_sqrt (le_of_lt ha2)]
    ext r s
    fin_cases r <;> fin_cases s <;> simp <;> ring
  exact hsim.symm

/-- Opaque-parameter Case 2 (`|T| = 2`, `|Tᶜ| = 3`) of `voronoiFirstKind_4D_rigidity`:
avoids unfolding `σ` during degree-sorting and case dispatch. -/
private lemma rigidity_4D_bipartite_2_3 {B1 : Matrix (Fin 4) (Fin 4) ℝ} (hB1 : IsUnit B1.det)
    (Sp1 : ObtuseSuperbase B1)
    (heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = 1)
    (h01_1 : Sp1.conorm 0 1 = 0) (h23_1 : Sp1.conorm 2 3 = 0)
    (h24_1 : Sp1.conorm 2 4 = 0) (h34_1 : Sp1.conorm 3 4 = 0) :
    Similar B1 (1 : Matrix (Fin 4) (Fin 4) ℝ) ∨
    Similar B1 A3PlusZBasis ∨
    Similar B1 K23Basis := by
  let isDeg2 : Fin 5 → Prop := fun k => 0 < Sp1.conorm 0 k ∧ 0 < Sp1.conorm 1 k
  have hdeg_pos : ∀ k : Fin 5, k = 2 ∨ k = 3 ∨ k = 4 →
      0 < Sp1.conorm 0 k ∨ 0 < Sp1.conorm 1 k := by
    intro k hk
    have hcut := Sp1.cut_conorm_pos hB1 {k} (by simp) (by rcases hk with rfl | rfl | rfl <;> decide)
    rcases hk with rfl | rfl | rfl
    · have hc' : ({2} : Finset (Fin 5))ᶜ = {0, 1, 3, 4} := by decide
      rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp1.conorm_symm 2 0,
        Sp1.conorm_symm 2 1, h23_1, h24_1] at hcut
      by_contra h; push Not at h; linarith
    · have hc' : ({3} : Finset (Fin 5))ᶜ = {0, 1, 2, 4} := by decide
      rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp1.conorm_symm 3 0,
        Sp1.conorm_symm 3 1, Sp1.conorm_symm 3 2, h23_1, h34_1] at hcut
      by_contra h; push Not at h; linarith
    · have hc' : ({4} : Finset (Fin 5))ᶜ = {0, 1, 2, 3} := by decide
      rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, Sp1.conorm_symm 4 0,
        Sp1.conorm_symm 4 1, Sp1.conorm_symm 4 2, h24_1, Sp1.conorm_symm 4 3, h34_1] at hcut
      by_contra h; push Not at h; linarith
  have hex_deg2 : isDeg2 2 ∨ isDeg2 3 ∨ isDeg2 4 := by
    by_contra hnot
    push Not at hnot
    let A : Finset (Fin 5) := Finset.univ.filter (fun k => k = 0 ∨ (k ≠ 1 ∧ 0 < Sp1.conorm 0 k))
    have h0A : (0 : Fin 5) ∈ A := by simp [A]
    have h1nA : (1 : Fin 5) ∉ A := by simp [A]
    have hAne : A.Nonempty := ⟨0, h0A⟩
    have hAfull : A ≠ Finset.univ := fun h => h1nA (h ▸ Finset.mem_univ 1)
    have hcut := Sp1.cut_conorm_pos hB1 A hAne hAfull
    have hzero : ∑ i ∈ A, ∑ j ∈ Aᶜ, Sp1.conorm i j = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hiA := (Finset.mem_filter.mp hi).2
      have hjA := Finset.mem_compl.mp hj
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt] at hjA
      rcases hiA with rfl | ⟨hi1, hi0⟩
      · by_cases hj1 : j = 1
        · subst hj1; exact h01_1
        · exact le_antisymm (hjA.2 hj1) (Sp1.conorm_nonneg (Ne.symm hjA.1))
      · have hi234 : i = 2 ∨ i = 3 ∨ i = 4 := by
          have hi0ne : i ≠ 0 := by
            rintro rfl; unfold ObtuseSuperbase.conorm at hi0
            rw [dot_self_eq_sqNorm] at hi0; linarith [sqNorm_nonneg (Sp1.v 0)]
          fin_cases i <;> simp_all
        by_cases hj1 : j = 1
        · subst hj1
          rw [Sp1.conorm_symm]
          rcases hi234 with rfl | rfl | rfl
          · exact le_antisymm (not_lt.mp fun h => hnot.1 ⟨hi0, h⟩) (Sp1.conorm_nonneg (by decide))
          · exact le_antisymm (not_lt.mp fun h => hnot.2.1 ⟨hi0, h⟩) (Sp1.conorm_nonneg (by decide))
          · exact le_antisymm (not_lt.mp fun h => hnot.2.2 ⟨hi0, h⟩) (Sp1.conorm_nonneg (by decide))
        · have hj234 : j = 2 ∨ j = 3 ∨ j = 4 := by
            have hj0 : j ≠ 0 := hjA.1
            fin_cases j <;> simp_all
          have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
          rcases hi234 with rfl | rfl | rfl <;> rcases hj234 with rfl | rfl | rfl
          all_goals first
            | exact absurd rfl hij
            | exact h23_1 | (rw [Sp1.conorm_symm]; exact h23_1)
            | exact h24_1 | (rw [Sp1.conorm_symm]; exact h24_1)
            | exact h34_1 | (rw [Sp1.conorm_symm]; exact h34_1)
    linarith
  have hsorted_finish : ∀ (τ : Equiv.Perm (Fin 5)),
      (Sp1.permute τ).conorm 0 1 = 0 →
      (Sp1.permute τ).conorm 2 3 = 0 →
      (Sp1.permute τ).conorm 2 4 = 0 →
      (Sp1.permute τ).conorm 3 4 = 0 →
      (0 < (Sp1.permute τ).conorm 0 2 ∧ 0 < (Sp1.permute τ).conorm 1 2) →
      (0 < (Sp1.permute τ).conorm 0 3 ∨ 0 < (Sp1.permute τ).conorm 1 3) →
      (0 < (Sp1.permute τ).conorm 0 4 ∨ 0 < (Sp1.permute τ).conorm 1 4) →
      ((0 < (Sp1.permute τ).conorm 0 4 ∧ 0 < (Sp1.permute τ).conorm 1 4) →
        (0 < (Sp1.permute τ).conorm 0 3 ∧ 0 < (Sp1.permute τ).conorm 1 3)) →
      Similar B1 (1 : Matrix (Fin 4) (Fin 4) ℝ) ∨ Similar B1 A3PlusZBasis ∨ Similar B1 K23Basis := by
    intro τ h01t h23t h24t h34t hd2 hd3 hd4 hmono
    let B2 := B1 * (superbasePermMat τ).map (Int.cast : ℤ → ℝ)
    let Sp2 := Sp1.permute τ
    have hsim2 : Similar B1 B2 :=
      ⟨1, 1, superbasePermMat τ, zero_lt_one, by simp, isUnit_det_superbasePermMat τ, by simp [B2]⟩
    have hB2 : IsUnit B2.det := hsim2.isUnit_det hB1
    have heq2 : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = 1 := by
      rw [hsim2.transferenceSq_eq hB1, heq1]
    by_cases h4both : 0 < Sp2.conorm 0 4 ∧ 0 < Sp2.conorm 1 4
    · right; right
      have h3both := hmono h4both
      exact hsim2.trans (rigidity_4D_K23 hB2 Sp2 heq2 h01t h23t h24t h34t
        hd2.1 hd2.2 h3both.1 h3both.2 h4both.1 h4both.2)
    · by_cases h3both : 0 < Sp2.conorm 0 3 ∧ 0 < Sp2.conorm 1 3
      · right; left
        have h4one : (0 < Sp2.conorm 0 4 ∧ Sp2.conorm 1 4 = 0) ∨
            (Sp2.conorm 0 4 = 0 ∧ 0 < Sp2.conorm 1 4) := by
          rcases hd4 with h04 | h14
          · left; exact ⟨h04, le_antisymm (not_lt.mp fun h => h4both ⟨h04, h⟩)
              (Sp2.conorm_nonneg (by decide))⟩
          · right; exact ⟨le_antisymm (not_lt.mp fun h => h4both ⟨h, h14⟩)
              (Sp2.conorm_nonneg (by decide)), h14⟩
        rcases h4one with ⟨h04p, h14z⟩ | ⟨h04z, h14p⟩
        · let ρ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0, 2, 1, 3, 4] (by decide)
          let B3 := B2 * (superbasePermMat ρ).map (Int.cast : ℤ → ℝ)
          have hsim3 : Similar B2 B3 :=
            ⟨1, 1, superbasePermMat ρ, zero_lt_one, by simp, isUnit_det_superbasePermMat ρ, by simp [B3]⟩
          have hB3 : IsUnit B3.det := hsim3.isUnit_det hB2
          have heq3 : coveringRadiusSq B3 * lambda1Sq (dualBasis B3) = 1 := by
            rw [hsim3.transferenceSq_eq hB2, heq2]
          exact (hsim2.trans hsim3).trans (rigidity_4D_C4_pendant hB3 (Sp2.permute ρ) heq3
            h01t h23t h24t h14z h34t hd2.1 (by rw [Sp2.permute_conorm, Sp2.conorm_symm]; exact hd2.2)
            h3both.2 (by rw [Sp2.permute_conorm, Sp2.conorm_symm]; exact h3both.1) h04p)
        · let ρ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![1, 2, 0, 3, 4] (by decide)
          let B3 := B2 * (superbasePermMat ρ).map (Int.cast : ℤ → ℝ)
          have hsim3 : Similar B2 B3 :=
            ⟨1, 1, superbasePermMat ρ, zero_lt_one, by simp, isUnit_det_superbasePermMat ρ, by simp [B3]⟩
          have hB3 : IsUnit B3.det := hsim3.isUnit_det hB2
          have heq3 : coveringRadiusSq B3 * lambda1Sq (dualBasis B3) = 1 := by
            rw [hsim3.transferenceSq_eq hB2, heq2]
          exact (hsim2.trans hsim3).trans (rigidity_4D_C4_pendant hB3 (Sp2.permute ρ) heq3
            (by rw [Sp2.permute_conorm, Sp2.conorm_symm]; exact h01t) h23t h24t h04z h34t
            hd2.2 (by rw [Sp2.permute_conorm, Sp2.conorm_symm]; exact hd2.1)
            h3both.1 (by rw [Sp2.permute_conorm, Sp2.conorm_symm]; exact h3both.2) h14p)
      · left
        have h3one : (0 < Sp2.conorm 0 3 ∧ Sp2.conorm 1 3 = 0) ∨
            (Sp2.conorm 0 3 = 0 ∧ 0 < Sp2.conorm 1 3) := by
          rcases hd3 with h03 | h13
          · left; exact ⟨h03, le_antisymm (not_lt.mp fun h => h3both ⟨h03, h⟩)
              (Sp2.conorm_nonneg (by decide))⟩
          · right; exact ⟨le_antisymm (not_lt.mp fun h => h3both ⟨h, h13⟩)
              (Sp2.conorm_nonneg (by decide)), h13⟩
        have h4one : (0 < Sp2.conorm 0 4 ∧ Sp2.conorm 1 4 = 0) ∨
            (Sp2.conorm 0 4 = 0 ∧ 0 < Sp2.conorm 1 4) := by
          rcases hd4 with h04 | h14
          · left; exact ⟨h04, le_antisymm (not_lt.mp fun h => h4both ⟨h04, h⟩)
              (Sp2.conorm_nonneg (by decide))⟩
          · right; exact ⟨le_antisymm (not_lt.mp fun h => h4both ⟨h, h14⟩)
              (Sp2.conorm_nonneg (by decide)), h14⟩
        rcases h3one with ⟨h03p, h13z⟩ | ⟨h03z, h13p⟩ <;>
        rcases h4one with ⟨h04p, h14z⟩ | ⟨h04z, h14p⟩
        · exact hsim2.trans (rigidity_4D_S23 hB2 Sp2 heq2 h01t h23t h24t h34t h13z h14z
            hd2.1 hd2.2 h03p h04p)
        · exact hsim2.trans (rigidity_4D_P5 hB2 Sp2 heq2 h01t h23t h24t h34t h13z h04z
            hd2.1 hd2.2 h03p h14p)
        · let ρ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![1, 0, 2, 3, 4] (by decide)
          let B3 := B2 * (superbasePermMat ρ).map (Int.cast : ℤ → ℝ)
          have hsim3 : Similar B2 B3 :=
            ⟨1, 1, superbasePermMat ρ, zero_lt_one, by simp, isUnit_det_superbasePermMat ρ, by simp [B3]⟩
          have hB3 : IsUnit B3.det := hsim3.isUnit_det hB2
          have heq3 : coveringRadiusSq B3 * lambda1Sq (dualBasis B3) = 1 := by
            rw [hsim3.transferenceSq_eq hB2, heq2]
          exact (hsim2.trans hsim3).trans (rigidity_4D_P5 hB3 (Sp2.permute ρ) heq3
            (by rw [Sp2.permute_conorm, Sp2.conorm_symm]; exact h01t) h23t h24t h34t h03z h14z
            hd2.2 hd2.1 h13p h04p)
        · let ρ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![1, 0, 2, 3, 4] (by decide)
          let B3 := B2 * (superbasePermMat ρ).map (Int.cast : ℤ → ℝ)
          have hsim3 : Similar B2 B3 :=
            ⟨1, 1, superbasePermMat ρ, zero_lt_one, by simp, isUnit_det_superbasePermMat ρ, by simp [B3]⟩
          have hB3 : IsUnit B3.det := hsim3.isUnit_det hB2
          have heq3 : coveringRadiusSq B3 * lambda1Sq (dualBasis B3) = 1 := by
            rw [hsim3.transferenceSq_eq hB2, heq2]
          exact (hsim2.trans hsim3).trans (rigidity_4D_S23 hB3 (Sp2.permute ρ) heq3
            (by rw [Sp2.permute_conorm, Sp2.conorm_symm]; exact h01t) h23t h24t h34t h03z h04z
            hd2.2 hd2.1 h13p h14p)
  by_cases h2 : isDeg2 2
  · by_cases h3 : isDeg2 3
    · exact hsorted_finish 1 h01_1 h23_1 h24_1 h34_1 h2
        (hdeg_pos 3 (by simp)) (hdeg_pos 4 (by simp)) (fun _ => h3)
    · by_cases h4 : isDeg2 4
      · let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0, 1, 2, 4, 3] (by decide)
        exact hsorted_finish τ h01_1 h24_1 h23_1 (by rw [Sp1.permute_conorm, Sp1.conorm_symm]; exact h34_1)
          h2 (hdeg_pos 4 (by simp)) (hdeg_pos 3 (by simp)) (fun _ => h4)
      · exact hsorted_finish 1 h01_1 h23_1 h24_1 h34_1 h2
          (hdeg_pos 3 (by simp)) (hdeg_pos 4 (by simp)) (fun h => absurd h h4)
  · by_cases h3 : isDeg2 3
    · by_cases h4 : isDeg2 4
      · let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0, 1, 3, 4, 2] (by decide)
        exact hsorted_finish τ h01_1 h34_1 (by rw [Sp1.permute_conorm, Sp1.conorm_symm]; exact h23_1)
          (by rw [Sp1.permute_conorm, Sp1.conorm_symm]; exact h24_1)
          h3 (hdeg_pos 4 (by simp)) (hdeg_pos 2 (by simp)) (fun _ => h4)
      · let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0, 1, 3, 2, 4] (by decide)
        exact hsorted_finish τ h01_1 (by rw [Sp1.permute_conorm, Sp1.conorm_symm]; exact h23_1) h34_1 h24_1
          h3 (hdeg_pos 2 (by simp)) (hdeg_pos 4 (by simp)) (fun h => absurd h h4)
    · have h4 : isDeg2 4 := by rcases hex_deg2 with h | h | h; exact absurd h h2; exact absurd h h3; exact h
      let τ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0, 1, 4, 2, 3] (by decide)
      exact hsorted_finish τ h01_1 (by rw [Sp1.permute_conorm, Sp1.conorm_symm]; exact h24_1)
        (by rw [Sp1.permute_conorm, Sp1.conorm_symm]; exact h34_1) h23_1
        h4 (hdeg_pos 2 (by simp)) (hdeg_pos 3 (by simp)) (fun h => absurd h h3)

/-- **Part B (`V(A_4)` Rigidity Theorem):**
Every invertible 4D lattice of Voronoi's first kind attaining exact Banaszczyk equality
`μ(Λ)² λ₁(Λ^*)² = 1` is similar to `ℤ⁴`, `A_3 ⊕ (2/√3)ℤ`, or `K_{2,3}`. -/
theorem voronoiFirstKind_4D_rigidity {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : IsUnit B.det) (hV : IsVoronoiFirstKind B)
    (heq : coveringRadiusSq B * lambda1Sq (dualBasis B) = 1) :
    Similar B (1 : Matrix (Fin 4) (Fin 4) ℝ) ∨
    Similar B A3PlusZBasis ∨
    Similar B K23Basis := by
  rcases hV with ⟨U, hU, ⟨S⟩⟩
  let B0 : Matrix (Fin 4) (Fin 4) ℝ := B * U.map (Int.cast : ℤ → ℝ)
  have hsim0 : Similar B B0 := ⟨1, 1, U, zero_lt_one, by simp, hU, by simp [B0]⟩
  have hB0 : IsUnit B0.det := hsim0.isUnit_det hB
  have heq0 : coveringRadiusSq B0 * lambda1Sq (dualBasis B0) = 1 := by
    rw [hsim0.transferenceSq_eq hB, heq]
  have heq0' : coveringRadiusSq B0 * lambda1Sq (dualBasis B0) = (4 : ℝ) / 4 := by norm_num; exact heq0
  obtain ⟨⟨c0, hc0⟩, _⟩ := (S.voronoiFirstKind_transference_eq_iff (by omega) hB0).mp heq0'
  -- Normalize 2-coloring so the `true` class `T` has `T.card ≤ 2`!
  let T0 : Finset (Fin 5) := Finset.univ.filter (fun i => c0 i = true)
  let c : Fin 5 → Bool := if T0.card ≤ 2 then c0 else fun i => !(c0 i)
  have hc : ∀ i j : Fin 5, 0 < S.conorm i j → c i ≠ c j := by
    intro i j hpos
    dsimp [c]; split_ifs
    · exact hc0 i j hpos
    · intro h
      have hij : c0 i = c0 j := by cases h1 : c0 i <;> cases h2 : c0 j <;> simp_all
      exact hc0 i j hpos hij
  let T : Finset (Fin 5) := Finset.univ.filter (fun i => c i = true)
  have hT_le2 : T.card ≤ 2 := by
    dsimp [T, c]
    split_ifs with hle
    · exact hle
    · have hcomp : Finset.univ.filter (fun x : Fin 5 => (fun i => !c0 i) x = true) = T0ᶜ := by
        ext i; simp [T0]
      rw [hcomp]
      have := Finset.card_compl_add_card T0
      simp only [Fintype.card_fin] at this
      omega
  have hT_ne0 : T.card ≠ 0 := by
    intro h0
    have hallF : ∀ i : Fin 5, c i = false := fun i => by
      have hi : i ∉ T := by rw [Finset.card_eq_zero.mp h0]; simp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hci : c i
      · rfl
      · exact absurd hci hi
    have hcut := S.cut_conorm_pos hB0 {0} (by simp) (by decide)
    have hzero : ∑ i ∈ ({0} : Finset (Fin 5)), ∑ j ∈ ({0} : Finset (Fin 5))ᶜ, S.conorm i j = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      rcases eq_or_lt_of_le (S.conorm_nonneg hij) with h | hpos
      · exact h.symm
      · exact absurd ((hallF i).trans (hallF j).symm) (hc i j hpos)
    linarith
  have hT12 : T.card = 1 ∨ T.card = 2 := by omega
  rcases hT12 with hT1 | hT2
  · -- **Case 1 (`|T| = 1`, `K_{1,4}`):** permute the unique vertex `u ∈ T` to `0`!
    left
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hT1
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 u
    let B1 := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
    have hsim1 : Similar B0 B1 :=
      ⟨1, 1, superbasePermMat σ, zero_lt_one, by simp, isUnit_det_superbasePermMat σ, by simp [B1]⟩
    have hB1 : IsUnit B1.det := hsim1.isUnit_det hB0
    have heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = 1 := by
      rw [hsim1.transferenceSq_eq hB0, heq0]
    have h0off : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → i ≠ j → (S.permute σ).conorm i j = 0 := by
      intro i j hi hj hij
      have hne_u : ∀ k : Fin 5, k ≠ 0 → σ k ≠ u := fun k hk h =>
        hk (σ.injective (h.trans (Equiv.swap_apply_left 0 u).symm))
      have hcf : ∀ k : Fin 5, k ≠ 0 → c (σ k) = false := fun k hk => by
        have hm : σ k ∉ T := by rw [hu]; simp [hne_u k hk]
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        cases h : c (σ k) <;> simp_all
      rcases eq_or_lt_of_le (S.conorm_nonneg (fun h => hij (σ.injective h))) with h | hpos
      · exact h.symm
      · exact absurd ((hcf i hi).trans (hcf j hj).symm) (hc (σ i) (σ j) hpos)
    exact (hsim0.trans hsim1).trans (rigidity_4D_star hB1 (S.permute σ) heq1 h0off)
  · -- **Case 2 (`|T| = 2`, `|Tᶜ| = 3`):** permute `T` to `{0, 1}` and `Tᶜ` to `{2, 3, 4}`!
    obtain ⟨x0, x1, hx01, hTeq⟩ := Finset.card_eq_two.mp hT2
    have hTc3 : Tᶜ.card = 3 := by
      have := Finset.card_compl_add_card T
      simp only [Fintype.card_fin] at this
      omega
    have hTc_ne : Tᶜ.Nonempty := Finset.card_pos.mp (by omega)
    let y2 : Fin 5 := Tᶜ.min' hTc_ne
    have hy2Tc : y2 ∈ Tᶜ := Finset.min'_mem Tᶜ hTc_ne
    have hTc2_ne : (Tᶜ.erase y2).Nonempty := by
      have : (Tᶜ.erase y2).card = 2 := by rw [Finset.card_erase_of_mem hy2Tc, hTc3]
      exact Finset.card_pos.mp (by omega)
    let y3 : Fin 5 := (Tᶜ.erase y2).min' hTc2_ne
    have hy3e : y3 ∈ Tᶜ.erase y2 := Finset.min'_mem (Tᶜ.erase y2) hTc2_ne
    have hy32 : y3 ≠ y2 := (Finset.mem_erase.mp hy3e).1
    have hy3Tc : y3 ∈ Tᶜ := (Finset.mem_erase.mp hy3e).2
    have hTc1_ne : ((Tᶜ.erase y2).erase y3).Nonempty := by
      have : ((Tᶜ.erase y2).erase y3).card = 1 := by
        rw [Finset.card_erase_of_mem hy3e, Finset.card_erase_of_mem hy2Tc, hTc3]
      exact Finset.card_pos.mp (by omega)
    let y4 : Fin 5 := ((Tᶜ.erase y2).erase y3).min' hTc1_ne
    have hy4e : y4 ∈ (Tᶜ.erase y2).erase y3 := Finset.min'_mem _ hTc1_ne
    have hy43 : y4 ≠ y3 := (Finset.mem_erase.mp hy4e).1
    have hy42 : y4 ≠ y2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy4e).2).1
    have hy4Tc : y4 ∈ Tᶜ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy4e).2).2
    have hne_xy : ∀ a ∈ ({x0, x1} : Finset (Fin 5)), ∀ b ∈ Tᶜ, a ≠ b := fun a ha b hb h =>
      (Finset.mem_compl.mp hb) (h ▸ hTeq ▸ ha)
    let f : Fin 5 → Fin 5 := ![x0, x1, y2, y3, y4]
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h02 := hne_xy x0 (by simp) y2 hy2Tc
      have h03 := hne_xy x0 (by simp) y3 hy3Tc
      have h04 := hne_xy x0 (by simp) y4 hy4Tc
      have h12 := hne_xy x1 (by simp) y2 hy2Tc
      have h13 := hne_xy x1 (by simp) y3 hy3Tc
      have h14 := hne_xy x1 (by simp) y4 hy4Tc
      fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
      all_goals first
        | exact absurd hab hx01 | exact absurd hab.symm hx01
        | exact absurd hab hy32 | exact absurd hab.symm hy32
        | exact absurd hab hy42 | exact absurd hab.symm hy42
        | exact absurd hab hy43 | exact absurd hab.symm hy43
        | exact absurd hab h02 | exact absurd hab.symm h02
        | exact absurd hab h03 | exact absurd hab.symm h03
        | exact absurd hab h04 | exact absurd hab.symm h04
        | exact absurd hab h12 | exact absurd hab.symm h12
        | exact absurd hab h13 | exact absurd hab.symm h13
        | exact absurd hab h14 | exact absurd hab.symm h14
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let B1 := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
    let Sp1 := S.permute σ
    have hsim1 : Similar B0 B1 :=
      ⟨1, 1, superbasePermMat σ, zero_lt_one, by simp, isUnit_det_superbasePermMat σ, by simp [B1]⟩
    have hB1 : IsUnit B1.det := hsim1.isUnit_det hB0
    have heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = 1 := by
      rw [hsim1.transferenceSq_eq hB0, heq0]
    have hsame0 : ∀ i j : Fin 5, i ≠ j → c (σ i) = c (σ j) → Sp1.conorm i j = 0 := by
      intro i j hij hceq
      rcases eq_or_lt_of_le (S.conorm_nonneg (fun h => hij (σ.injective h))) with h | hpos
      · exact h.symm
      · exact absurd hceq (hc (σ i) (σ j) hpos)
    have hcT : ∀ a ∈ ({x0, x1} : Finset (Fin 5)), c a = true := fun a ha => by
      have hm : a ∈ T := by rw [hTeq]; exact ha
      exact (Finset.mem_filter.mp hm).2
    have hcTc : ∀ b ∈ Tᶜ, c b = false := fun b hb => by
      have hm : b ∉ T := Finset.mem_compl.mp hb
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      cases h : c b <;> simp_all
    have hσ_val : ∀ k : Fin 5, σ k = f k := fun k => Equiv.ofBijective_apply f _ k
    have h01_1 : Sp1.conorm 0 1 = 0 := hsame0 0 1 (by decide)
      (by rw [hσ_val 0, hσ_val 1]; exact (hcT x0 (by simp)).trans (hcT x1 (by simp)).symm)
    have h23_1 : Sp1.conorm 2 3 = 0 := hsame0 2 3 (by decide)
      (by rw [hσ_val 2, hσ_val 3]; exact (hcTc y2 hy2Tc).trans (hcTc y3 hy3Tc).symm)
    have h24_1 : Sp1.conorm 2 4 = 0 := hsame0 2 4 (by decide)
      (by rw [hσ_val 2, hσ_val 4]; exact (hcTc y2 hy2Tc).trans (hcTc y4 hy4Tc).symm)
    have h34_1 : Sp1.conorm 3 4 = 0 := hsame0 3 4 (by decide)
      (by rw [hσ_val 3, hσ_val 4]; exact (hcTc y3 hy3Tc).trans (hcTc y4 hy4Tc).symm)
    rcases rigidity_4D_bipartite_2_3 hB1 Sp1 heq1 h01_1 h23_1 h24_1 h34_1 with hZ | hA | hK
    · exact Or.inl ((hsim0.trans hsim1).trans hZ)
    · exact Or.inr (Or.inl ((hsim0.trans hsim1).trans hA))
    · exact Or.inr (Or.inr ((hsim0.trans hsim1).trans hK))

/-! ### 4. Complete 4D Rigidity Theorem (`rigidity_4D`) -/

/-- **Complete 4D Rigidity Theorem:**
A full-rank 4-dimensional lattice `Λ = B ℤ⁴` achieves exact Banaszczyk equality
`μ(Λ)² λ₁(Λ^*)² = 1` (equivalently `μ(Λ) λ₁(Λ^*) = 1`) if and only if `Λ` is similar
to one of the four pairwise non-similar extremal lattices:
- `ℤ⁴` (`1`),
- `A_3 ⊕ (2/√3) ℤ` (`A3PlusZBasis`),
- unit-weighted `K_{2,3}` (`K23Basis`),
- `D_4` (`D4Basis`). -/
theorem rigidity_4D {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) = 1 ↔
      Similar B (1 : Matrix (Fin 4) (Fin 4) ℝ) ∨
      Similar B A3PlusZBasis ∨
      Similar B K23Basis ∨
      Similar B D4Basis := by
  constructor
  · intro heq
    rcases exists_A4_or_D4_cone_4D hB with hV | hD
    · rcases voronoiFirstKind_4D_rigidity hB hV heq with hZ | hA | hK
      · exact Or.inl hZ
      · exact Or.inr (Or.inl hA)
      · exact Or.inr (Or.inr (Or.inl hK))
    · rcases DnCone_4D_extremal_dichotomy hB hD heq with hD4 | hV
      · exact Or.inr (Or.inr (Or.inr hD4))
      · rcases voronoiFirstKind_4D_rigidity hB hV heq with hZ | hA | hK
        · exact Or.inl hZ
        · exact Or.inr (Or.inl hA)
        · exact Or.inr (Or.inr (Or.inl hK))
  · rintro (hZ | hA | hK | hD4)
    · have h1 : IsUnit (1 : Matrix (Fin 4) (Fin 4) ℝ).det := by simp
      rw [hZ.symm.transferenceSq_eq h1]
      have hz := Zn_extremal (n := 4) (by omega)
      norm_num at hz ⊢
      exact hz
    · rw [hA.symm.transferenceSq_eq A3PlusZ_extremal.1]
      exact A3PlusZ_extremal.2.2.2
    · rw [hK.symm.transferenceSq_eq K23_extremal.1]
      exact K23_extremal.2.2.2
    · rw [hD4.symm.transferenceSq_eq D4_extremal.1]
      exact D4_extremal.2.2.2

end BanaszczykTransference
