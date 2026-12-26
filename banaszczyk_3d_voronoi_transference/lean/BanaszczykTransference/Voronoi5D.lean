module

public import BanaszczykTransference.ThirdCone5D

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-!
# Dimension-5 Voronoi Perfect-Form Classification and Universal Sharp Phase Transition

This file formalizes a completely self-contained, elementary proof of the
Korkine–Zolotareff (1877) / Voronoi (1908) perfect-cone classification in dimension 5:
every invertible 5D lattice basis lies in one of the three perfect Voronoi cones
`V(A_5)` (Voronoi's first kind), `V(D_5)`, or `V(A_5^2)`.

Combined with `banaszczyk_5D_of_three_cones` and `exists_lattice_beats_sqrt_n_div_2`
from `ThirdCone5D.lean`, this yields unconditional 5D Banaszczyk transference,
5D ellipsoidal flatness, and the complete all-dimension sharp phase transition
equivalences (`n ≤ 5` vs `n ≥ 6`).
-/

/-! ### Part 1: Canonical 5D Perfect Forms `P_sell` (`A_5`), `P_D5`, and `P_A52` -/

/-- Integer matrix `4 * P_sell` for the Selling-form `A_5` canonical matrix
`P_sell = (I_5 + J_5) / 2`. -/
private def P0Z4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![4, 2, 2, 2, 2;
     2, 4, 2, 2, 2;
     2, 2, 4, 2, 2;
     2, 2, 2, 4, 2;
     2, 2, 2, 2, 4]

/-- Integer basis matrix `B_D5_Z` whose columns generate the `D_5` checkerboard lattice
`{v ∈ ℤ^5 : 2 ∣ ∑ v_i}`. -/
private def B_D5_Z : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,  1,  0,  0,  0;
     1, -1,  1,  0,  0;
     0,  0, -1,  1,  0;
     0,  0,  0, -1,  1;
     0,  0,  0,  0, -1]

/-- Integer matrix `2 * B_D5⁻¹`. -/
private def B_D5_Z2_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,  1,  1,  1,  1;
     1, -1, -1, -1, -1;
     0,  0, -2, -2, -2;
     0,  0,  0, -2, -2;
     0,  0,  0,  0, -2]

/-- Integer matrix `4 * P_D5 = 2 * (B_D5_Zᵀ * B_D5_Z)`. -/
private def P1Z4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![4,  0,  2,  0,  0;
     0,  4, -2,  0,  0;
     2, -2,  4, -2,  0;
     0,  0, -2,  4, -2;
     0,  0,  0, -2,  4]

/-- Integer matrix `3 * B_A52` (`6 × 5`), whose columns are `3` times the 5 minimal vectors of
`A_5^2` corresponding to `-2/3` pairs `(0,1), (0,2), (0,3), (0,4), (1,2)`. -/
private def B_A52_Z3 : Matrix (Fin 6) (Fin 5) ℤ :=
  !![-2, -2, -2, -2,  1;
     -2,  1,  1,  1, -2;
      1, -2,  1,  1, -2;
      1,  1, -2,  1,  1;
      1,  1,  1, -2,  1;
      1,  1,  1,  1,  1]

/-- Integer matrix `2 * M_A52` (`6 × 5`), dual to `B_A52` on `H_0` and generating `2 * A_5^3`. -/
private def M_A52_Z2 : Matrix (Fin 6) (Fin 5) ℤ :=
  !![-1, -1,  0,  0,  1;
     -1,  1,  0,  0, -1;
      1, -1,  0,  0, -1;
      1,  1, -2,  0, -1;
      1,  1,  0, -2, -1;
     -1, -1,  2,  2,  3]

/-- Integer matrix `4 * P_A52`. -/
private def P2Z4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![4,  1,  1,  1,  1;
     1,  4,  1,  1,  1;
     1,  1,  4,  1, -2;
     1,  1,  1,  4, -2;
     1,  1, -2, -2,  4]

/-- Real `D_5` basis matrix `B_D5`. -/
private def B_D5 : Matrix (Fin 5) (Fin 5) ℝ := B_D5_Z.map (Int.cast : ℤ → ℝ)

/-- Real inverse `B_D5⁻¹ = (1/2) • B_D5_Z2_inv`. -/
private noncomputable def B_D5_inv : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • B_D5_Z2_inv.map (Int.cast : ℤ → ℝ)

/-- Dual basis matrix `M_D5 = (B_D5ᵀ)⁻¹ = B_D5_invᵀ` carrying `ℤ^5` bijectively onto `D_5^*`. -/
private noncomputable def M_D5 : Matrix (Fin 5) (Fin 5) ℝ := B_D5_invᵀ

/-- Real `6 × 5` matrix `B_A52 = (1/3) • B_A52_Z3`. -/
private noncomputable def B_A52 : Matrix (Fin 6) (Fin 5) ℝ :=
  (1 / 3 : ℝ) • B_A52_Z3.map (Int.cast : ℤ → ℝ)

/-- Real `6 × 5` dual map `M_A52 = (1/2) • M_A52_Z2` carrying `ℤ^5` bijectively onto `A_5^3`. -/
private noncomputable def M_A52 : Matrix (Fin 6) (Fin 5) ℝ :=
  (1 / 2 : ℝ) • M_A52_Z2.map (Int.cast : ℤ → ℝ)

/-- The three canonical normalized (`min = 1`) 5D perfect forms over `ℝ`:
`k = 0`: `P_sell` (`A_5`), `k = 1`: `P_D5` (`D_5`), `k = 2`: `P_A52` (`A_5^2`). -/
private def P_canonZ4 : Fin 3 → Matrix (Fin 5) (Fin 5) ℤ
  | 0 => P0Z4
  | 1 => P1Z4
  | 2 => P2Z4

private noncomputable def P_canon (k : Fin 3) : Matrix (Fin 5) (Fin 5) ℝ :=
  (1 / 4 : ℝ) • (P_canonZ4 k).map (Int.cast : ℤ → ℝ)

private lemma map_intCast_transpose' {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℤ) :
    Uᵀ.map (Int.cast : ℤ → ℝ) = (U.map (Int.cast : ℤ → ℝ))ᵀ := by
  ext i j; simp

private lemma B_D5_Z2_inv_mul :
    ∀ i j : Fin 5, (B_D5_Z2_inv * B_D5_Z) i j = if i = j then 2 else 0 := by
  decide

private lemma B_D5_mul_Z2_inv :
    ∀ i j : Fin 5, (B_D5_Z * B_D5_Z2_inv) i j = if i = j then 2 else 0 := by
  decide

private lemma B_D5_inv_mul : B_D5_inv * B_D5 = 1 := by
  unfold B_D5_inv B_D5
  rw [Matrix.smul_mul, ← map_intCast_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, B_D5_Z2_inv_mul i j]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h, h]

private lemma B_D5_mul_inv : B_D5 * B_D5_inv = 1 := by
  unfold B_D5_inv B_D5
  rw [Matrix.mul_smul, ← map_intCast_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, B_D5_mul_Z2_inv i j]
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h, h]

private lemma isUnit_det_B_D5 : IsUnit B_D5.det := by
  have hdet : B_D5.det * B_D5_inv.det = 1 := by
    have := congr_arg Matrix.det B_D5_mul_inv
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_exists_inv.mpr ⟨B_D5_inv.det, hdet⟩

private lemma isUnit_det_M_D5 : IsUnit M_D5.det := by
  unfold M_D5
  rw [Matrix.det_transpose]
  have hdet : B_D5_inv.det * B_D5.det = 1 := by
    have := congr_arg Matrix.det B_D5_inv_mul
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_exists_inv.mpr ⟨B_D5.det, hdet⟩

private lemma B_D5_transpose_mul_M_D5 : B_D5ᵀ * M_D5 = 1 := by
  unfold M_D5
  rw [← Matrix.transpose_mul, B_D5_inv_mul, Matrix.transpose_one]

private lemma M_D5_mul_B_D5_transpose : M_D5 * B_D5ᵀ = 1 := by
  unfold M_D5
  rw [← Matrix.transpose_mul, B_D5_mul_inv, Matrix.transpose_one]

private lemma B_A52_Z3_T_mul_M_A52_Z2 :
    ∀ i j : Fin 5, (B_A52_Z3ᵀ * M_A52_Z2) i j = if i = j then 6 else 0 := by
  decide

private lemma B_A52_T_mul_M_A52 : B_A52ᵀ * M_A52 = 1 := by
  unfold B_A52 M_A52
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_intCast_transpose']
  have hmul : (B_A52_Z3ᵀ.map (Int.cast : ℤ → ℝ)) * (M_A52_Z2.map (Int.cast : ℤ → ℝ)) =
      (B_A52_Z3ᵀ * M_A52_Z2).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, B_A52_Z3_T_mul_M_A52_Z2 i j]
  by_cases h : i = j
  · subst h; simp; norm_num
  · simp [Matrix.one_apply_ne h, h]

private lemma M_A52_T_mul_B_A52 : M_A52ᵀ * B_A52 = 1 := by
  have := congr_arg Matrix.transpose B_A52_T_mul_M_A52
  simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using this

private lemma P1_eq_half_gram_B_D5 : P_canon 1 = (1 / 2 : ℝ) • (B_D5ᵀ * B_D5) := by
  have hZ : ∀ i j : Fin 5, P1Z4 i j = 2 * (B_D5_Zᵀ * B_D5_Z) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  unfold P_canon P_canonZ4 B_D5
  rw [← map_intCast_transpose, ← map_intCast_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hZ i j, Int.cast_mul, Int.cast_ofNat]
  ring

private lemma P2_eq_three_quarters_gram_B_A52 : P_canon 2 = (3 / 4 : ℝ) • (B_A52ᵀ * B_A52) := by
  have hZ : ∀ i j : Fin 5, 3 * P2Z4 i j = (B_A52_Z3ᵀ * B_A52_Z3) i j := by decide
  unfold P_canon P_canonZ4 B_A52
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    ← map_intCast_transpose']
  have hmul : (B_A52_Z3ᵀ.map (Int.cast : ℤ → ℝ)) * (B_A52_Z3.map (Int.cast : ℤ → ℝ)) =
      (B_A52_Z3ᵀ * B_A52_Z3).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← hZ i j, Int.cast_mul, Int.cast_ofNat]
  ring

private lemma P_canon_symm (k : Fin 3) : (P_canon k)ᵀ = P_canon k := by
  have hZ : (P_canonZ4 k)ᵀ = P_canonZ4 k := by
    fin_cases k <;> decide
  unfold P_canon
  rw [Matrix.transpose_smul, ← map_intCast_transpose, hZ]

private lemma P0_pos_def (x : Fin 5 → ℝ) :
    (1 / 2 : ℝ) * sqNorm x ≤ dot x ((P_canon 0).mulVec x) := by
  have heq : dot x ((P_canon 0).mulVec x) =
      (1 / 2 : ℝ) * sqNorm x + (1 / 2 : ℝ) * (∑ i : Fin 5, x i) ^ 2 := by
    unfold dot sqNorm P_canon P_canonZ4 P0Z4 Matrix.mulVec dotProduct
    simp only [Fin.sum_univ_five, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, smul_eq_mul, Int.cast_ofNat]
    ring
  rw [heq]
  nlinarith [sq_nonneg (∑ i : Fin 5, x i)]

private lemma exists_P_canon_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : Fin 3) (x : Fin 5 → ℝ),
      c * sqNorm x ≤ dot x ((P_canon k).mulVec x) := by
  obtain ⟨c1, hc1, hlow1⟩ := exists_sqNorm_lower_bound isUnit_det_B_D5
  let M2 : ℝ := ∑ i : Fin 5, ∑ j : Fin 6, (M_A52ᵀ i j) ^ 2 + 1
  have hM2 : 0 < M2 := by
    have hnn : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 6, (M_A52ᵀ i j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  let c : ℝ := min (1 / 2) (min (c1 / 2) ((3 / 4) * M2⁻¹))
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) (lt_min (by linarith) (by positivity))
  refine ⟨c, hc, fun k x => ?_⟩
  match k with
  | 0 =>
    have hc0 : c ≤ 1 / 2 := min_le_left _ _
    have h := P0_pos_def x
    have hsq := sqNorm_nonneg x
    nlinarith
  | 1 =>
    rw [P1_eq_half_gram_B_D5, Matrix.smul_mulVec, dot_smul_right, ← dot_mulVec_mulVec,
      dot_self_eq_sqNorm]
    have hc1' : c ≤ c1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h := hlow1 x
    have hsq := sqNorm_nonneg x
    nlinarith
  | 2 =>
    rw [P2_eq_three_quarters_gram_B_A52, Matrix.smul_mulVec, dot_smul_right,
      ← dot_mulVec_mulVec, dot_self_eq_sqNorm]
    have hx : M_A52ᵀ.mulVec (B_A52.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, M_A52_T_mul_B_A52, Matrix.one_mulVec]
    have hle : sqNorm x ≤ M2 * sqNorm (B_A52.mulVec x) := by
      calc sqNorm x = sqNorm (M_A52ᵀ.mulVec (B_A52.mulVec x)) := by rw [hx]
        _ ≤ (∑ i : Fin 5, ∑ j : Fin 6, (M_A52ᵀ i j) ^ 2) * sqNorm (B_A52.mulVec x) :=
            sqNorm_mulVec_le M_A52ᵀ (B_A52.mulVec x)
        _ ≤ M2 * sqNorm (B_A52.mulVec x) := by
            have hsq := sqNorm_nonneg (B_A52.mulVec x)
            dsimp [M2]; nlinarith
    have hlow2 : M2⁻¹ * sqNorm x ≤ sqNorm (B_A52.mulVec x) := by
      rw [inv_mul_le_iff₀ hM2]; exact hle
    have hc2' : c ≤ (3 / 4) * M2⁻¹ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq := sqNorm_nonneg x
    nlinarith

/-! ### Part 2: Trace Potential and Existence of a Global Minimizer `(k*, U*)` -/

/-- Trace potential `tr(gram (B * U) * P_canon k)` over `k : Fin 3` and `U ∈ GL_5(ℤ)`. -/
private noncomputable def trPot5 (B : Matrix (Fin 5) (Fin 5) ℝ) (k : Fin 3)
    (U : Matrix (Fin 5) (Fin 5) ℤ) : ℝ :=
  Matrix.trace (gram (B * U.map (Int.cast : ℤ → ℝ)) * P_canon k)

private lemma trace_gram_mul_eq_sum_rows {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) :
    Matrix.trace (gram M * P) =
      ∑ r : Fin n, dot (fun i => M r i) (P.mulVec (fun i => M r i)) := by
  unfold Matrix.trace Matrix.diag gram dot Matrix.mulVec dotProduct
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hPji : P j i = P i j := by
    have := congr_arg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hP
    simpa [Matrix.transpose_apply] using this
  rw [hPji]
  ring

private lemma trPot5_right_mul (B : Matrix (Fin 5) (Fin 5) ℝ) (k : Fin 3)
    (U V : Matrix (Fin 5) (Fin 5) ℤ) :
    trPot5 B k (U * Vᵀ) =
      Matrix.trace (gram (B * U.map (Int.cast : ℤ → ℝ)) *
        ((V.map (Int.cast : ℤ → ℝ))ᵀ * P_canon k * V.map (Int.cast : ℤ → ℝ))) := by
  unfold trPot5 gram
  have hmul : B * (U * Vᵀ).map (Int.cast : ℤ → ℝ) =
      (B * U.map (Int.cast : ℤ → ℝ)) * (V.map (Int.cast : ℤ → ℝ))ᵀ := by
    rw [map_intCast_mul, map_intCast_transpose, Matrix.mul_assoc]
  rw [hmul]
  let M : Matrix (Fin 5) (Fin 5) ℝ := B * U.map (Int.cast : ℤ → ℝ)
  let A : Matrix (Fin 5) (Fin 5) ℝ := V.map (Int.cast : ℤ → ℝ)
  change Matrix.trace (((M * Aᵀ)ᵀ * (M * Aᵀ)) * P_canon k) =
    Matrix.trace ((Mᵀ * M) * (Aᵀ * P_canon k * A))
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc Matrix.trace ((A * Mᵀ * (M * Aᵀ)) * P_canon k)
      = Matrix.trace (A * ((Mᵀ * M) * (Aᵀ * P_canon k))) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (((Mᵀ * M) * (Aᵀ * P_canon k)) * A) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Mᵀ * M) * (Aᵀ * P_canon k * A)) := by simp [Matrix.mul_assoc]

/-- For every invertible `B : Matrix (Fin 5) (Fin 5) ℝ`, there exists `(k*, U*)` with
`IsUnit U*.det` minimizing `trPot5 B k U` over all `k : Fin 3` and all `U ∈ GL_5(ℤ)`. -/
private theorem exists_min_trPot5 {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : IsUnit B.det) :
    ∃ (k0 : Fin 3) (U0 : Matrix (Fin 5) (Fin 5) ℤ),
      IsUnit U0.det ∧
      ∀ (k : Fin 3) (U : Matrix (Fin 5) (Fin 5) ℤ), IsUnit U.det →
        trPot5 B k0 U0 ≤ trPot5 B k U := by
  obtain ⟨c, hc, hlow⟩ := exists_P_canon_lower_bound
  let R0 : ℝ := trPot5 B 0 1
  let K : Set (Fin 3 × Matrix (Fin 5) (Fin 5) ℤ) :=
    { p | IsUnit p.2.det ∧ trPot5 B p.1 p.2 ≤ R0 }
  have h1K : ((0 : Fin 3), (1 : Matrix (Fin 5) (Fin 5) ℤ)) ∈ K :=
    ⟨by simp, le_rfl⟩
  let F : Set (Fin 5 → ℤ) := { z : Fin 5 → ℤ | sqNorm (latticePoint B z) ≤ R0 / c }
  have hFfin : F.Finite := by
    have hball := finite_lattice_points_in_ball hB 0 (R0 / c)
    refine hball.subset fun z hz => ?_
    simpa [F, sqNorm_neg] using hz
  have hKsub : K ⊆ Set.univ ×ˢ { U : Matrix (Fin 5) (Fin 5) ℤ | ∀ j : Fin 5, (fun i => U i j) ∈ F } := by
    rintro ⟨k, U⟩ ⟨_, hle⟩
    refine ⟨Set.mem_univ k, fun j => ?_⟩
    show sqNorm (latticePoint B (fun i => U i j)) ≤ R0 / c
    rw [le_div_iff₀ hc]
    let M : Matrix (Fin 5) (Fin 5) ℝ := B * U.map (Int.cast : ℤ → ℝ)
    have hcol : latticePoint B (fun i => U i j) = basisVec M j := by
      funext r
      simp [latticePoint, Matrix.mulVec, dotProduct, intCastVec, basisVec, M, Matrix.mul_apply]
    rw [hcol]
    have htr : c * ∑ r : Fin 5, sqNorm (fun i => M r i) ≤ trPot5 B k U := by
      unfold trPot5
      rw [trace_gram_mul_eq_sum_rows M (P_canon k) (P_canon_symm k), Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => hlow k (fun i => M r i)
    have hswap : ∑ r : Fin 5, sqNorm (fun i => M r i) = ∑ jj : Fin 5, sqNorm (basisVec M jj) := by
      unfold sqNorm basisVec
      exact Finset.sum_comm
    rw [hswap] at htr
    have hsingle : sqNorm (basisVec M j) ≤ ∑ jj : Fin 5, sqNorm (basisVec M jj) :=
      Finset.single_le_sum (fun jj _ => sqNorm_nonneg _) (Finset.mem_univ j)
    have hmul : sqNorm (basisVec M j) * c ≤ c * ∑ jj : Fin 5, sqNorm (basisVec M jj) := by
      nlinarith
    exact le_trans hmul (le_trans htr hle)
  have hcolsFin : ({ U : Matrix (Fin 5) (Fin 5) ℤ | ∀ j : Fin 5, (fun i => U i j) ∈ F }).Finite := by
    have hpi : (Set.pi Set.univ (fun _ : Fin 5 => F)).Finite := Set.Finite.pi fun _ => hFfin
    refine (hpi.image (fun (cols : Fin 5 → Fin 5 → ℤ) => Matrix.of fun i j => cols j i)).subset ?_
    intro U hU
    refine ⟨fun j i => U i j, fun j _ => hU j, ?_⟩
    ext i j; rfl
  have hKfin : K.Finite := (Set.finite_univ.prod hcolsFin).subset hKsub
  let f : Fin 3 × Matrix (Fin 5) (Fin 5) ℤ → ℝ := fun p => trPot5 B p.1 p.2
  have hFne : hKfin.toFinset.Nonempty := ⟨(0, 1), hKfin.mem_toFinset.mpr h1K⟩
  obtain ⟨⟨k0, U0⟩, hp0F, hp0min⟩ := Finset.exists_min_image hKfin.toFinset f hFne
  have hp0K : (k0, U0) ∈ K := hKfin.mem_toFinset.mp hp0F
  refine ⟨k0, U0, hp0K.1, fun k U hU => ?_⟩
  by_cases hle : f (k, U) ≤ R0
  · exact hp0min (k, U) (hKfin.mem_toFinset.mpr ⟨hU, hle⟩)
  · exact le_trans hp0K.2 (le_of_not_ge hle)

/-! ### Part 3: Six Explicit Unimodular Wall-Crossings -/

private def U_sellToD5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 0, -1, -1, -1,  0;
     -1,  0,  0,  0, -1;
     -1,  1,  1,  1,  0;
     -1,  1,  1,  0,  0;
     -1,  1,  0,  0,  0]

private def U_sellToD5_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1,  0, -1,  0,  0;
     -1,  0, -1,  0,  1;
      0,  0,  0,  1, -1;
      0,  0,  1, -1,  0;
      1, -1,  1,  0,  0]

private def U_A52toD5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2,  0,  0,  0, -1;
      1,  0,  0,  0,  1;
      2, -1,  0,  0,  1;
      2,  0,  1,  1,  0;
      1,  0,  1,  0,  0]

private def U_A52toD5_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, -1,  0,  0,  0;
     -1,  0, -1,  0,  0;
      1,  1,  0,  0,  1;
      1,  1,  0,  1, -1;
      1,  2,  0,  0,  0]

private def U_D5_1 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, -1,  0,  0, -1;
      0,  0,  0,  0,  1;
      1,  2,  0,  0,  1;
      1,  1,  0,  1,  0;
      1,  0,  1,  0,  0]

private def U_D5_1_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2, -1, -1,  0,  0;
      1,  0,  1,  0,  0;
      2,  1,  1,  0,  1;
      1,  1,  0,  1,  0;
      0,  1,  0,  0,  0]

private def U_D5_2a : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 0,  0,  0,  1, -1;
      0, -1,  0,  1,  0;
     -1,  1, -1, -1,  1;
      0,  0,  1, -2,  1;
     -1,  0,  0, -2,  1]

private def U_D5_2a_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2, -1, -1, -1,  0;
      1,  0,  1,  1, -1;
      2,  1,  1,  2, -1;
      1,  1,  1,  1, -1;
      0,  1,  1,  1, -1]

private def U_D5_2b : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2,  0, -2,  1,  0;
      1, -1,  2, -1,  0;
      2,  0,  3, -2,  0;
      1,  0,  2, -2,  1;
      0,  0,  1, -2,  1]

private def U_D5_2b_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2,  0, -1, -1,  1;
      1, -1,  1,  1, -1;
      2,  0,  1,  2, -2;
      1,  0,  0,  2, -2;
      0,  0, -1,  2, -1]

private def U_D5_2c : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, -1,  0,  0,  0;
      0,  0,  0, -1,  1;
      1,  0,  0,  1, -1;
      1,  0,  0,  1,  0;
      0,  0,  1, -1,  0]

private def U_D5_2c_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 0,  1,  1,  0,  0;
     -1, -1, -1,  0,  0;
      0, -1, -1,  1,  1;
      0, -1, -1,  1,  0;
      0,  0, -1,  1,  0]

private lemma isUnit_det_of_right_inv {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℤ} (h : U * V = 1) :
    IsUnit U.det := by
  have hdet : U.det * V.det = 1 := by
    have := congr_arg Matrix.det h
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_exists_inv.mpr ⟨V.det, hdet⟩

private lemma isUnit_U_sellToD5 : IsUnit U_sellToD5.det :=
  isUnit_det_of_right_inv (V := U_sellToD5_inv) (by decide)

private lemma isUnit_U_A52toD5 : IsUnit U_A52toD5.det :=
  isUnit_det_of_right_inv (V := U_A52toD5_inv) (by decide)

private lemma isUnit_U_D5_1 : IsUnit U_D5_1.det :=
  isUnit_det_of_right_inv (V := U_D5_1_inv) (by decide)

private lemma isUnit_U_D5_2a : IsUnit U_D5_2a.det :=
  isUnit_det_of_right_inv (V := U_D5_2a_inv) (by decide)

private lemma isUnit_U_D5_2b : IsUnit U_D5_2b.det :=
  isUnit_det_of_right_inv (V := U_D5_2b_inv) (by decide)

private lemma isUnit_U_D5_2c : IsUnit U_D5_2c.det :=
  isUnit_det_of_right_inv (V := U_D5_2c_inv) (by decide)

private def R_sellZ4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 0, -2,  0,  0,  0;
     -2,  0,  0,  0,  0;
      0,  0,  0,  0,  0;
      0,  0,  0,  0,  0;
      0,  0,  0,  0,  0]

private def R_A52Z4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![4,  1,  1,  1,  1;
     1,  0,  1,  1, -1;
     1,  1,  0,  1,  0;
     1,  1,  1,  0,  0;
     1, -1,  0,  0,  0]

private def R_std_1Z8 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 4, -2, -2, -2, -2;
     -2,  0,  0,  0,  0;
     -2,  0,  0,  0,  0;
     -2,  0,  0,  0,  0;
     -2,  0,  0,  0,  0]

private def R_std_2aZ8 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 1, -1, -1, -1,  0;
     -1,  1, -1, -1,  0;
     -1, -1,  1, -1,  0;
     -1, -1, -1,  1,  0;
      0,  0,  0,  0, -1]

private def R_std_2bZ8 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2,  2, -2, -2,  0;
      2,  2, -2, -2,  0;
     -2, -2,  2, -2,  0;
     -2, -2, -2,  2,  0;
      0,  0,  0,  0, -2]

private def R_std_2cZ8 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 2,  2,  2, -2,  0;
      2,  2,  2, -2,  0;
      2,  2,  2, -2,  0;
     -2, -2, -2,  2,  0;
      0,  0,  0,  0, -2]

private lemma wall_sell_to_D5 :
    P_canon 0 + (1 / 4 : ℝ) • R_sellZ4.map (Int.cast : ℤ → ℝ) =
      (U_sellToD5.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * U_sellToD5.map (Int.cast : ℤ → ℝ) := by
  have hZ : P0Z4 + R_sellZ4 = U_sellToD5ᵀ * P1Z4 * U_sellToD5 := by decide
  unfold P_canon P_canonZ4
  rw [← smul_add, Matrix.mul_smul, Matrix.smul_mul, ← map_intCast_transpose,
    ← map_intCast_mul, ← map_intCast_mul]
  have hadd : P0Z4.map (Int.cast : ℤ → ℝ) + R_sellZ4.map (Int.cast : ℤ → ℝ) =
      (P0Z4 + R_sellZ4).map (Int.cast : ℤ → ℝ) := by ext i j; simp
  rw [hadd, hZ]

private lemma wall_A52_to_D5 :
    P_canon 2 + (1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ) =
      (U_A52toD5.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * U_A52toD5.map (Int.cast : ℤ → ℝ) := by
  have hZ : P2Z4 + R_A52Z4 = U_A52toD5ᵀ * P1Z4 * U_A52toD5 := by decide
  unfold P_canon P_canonZ4
  rw [← smul_add, Matrix.mul_smul, Matrix.smul_mul, ← map_intCast_transpose,
    ← map_intCast_mul, ← map_intCast_mul]
  have hadd : P2Z4.map (Int.cast : ℤ → ℝ) + R_A52Z4.map (Int.cast : ℤ → ℝ) =
      (P2Z4 + R_A52Z4).map (Int.cast : ℤ → ℝ) := by ext i j; simp
  rw [hadd, hZ]

private lemma wall_D5_of_Z8 (U : Matrix (Fin 5) (Fin 5) ℤ) (k : Fin 3)
    (RZ8 : Matrix (Fin 5) (Fin 5) ℤ)
    (hZ : ∀ i j : Fin 5, 2 * P1Z4 i j + (B_D5_Zᵀ * RZ8 * B_D5_Z) i j =
      2 * (Uᵀ * P_canonZ4 k * U) i j) :
    P_canon 1 + B_D5ᵀ * ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) * B_D5 =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * P_canon k * U.map (Int.cast : ℤ → ℝ) := by
  unfold P_canon B_D5
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← map_intCast_transpose, ← map_intCast_transpose,
    ← map_intCast_mul, ← map_intCast_mul, ← map_intCast_mul, ← map_intCast_mul]
  ext i j
  have hij : (2 : ℝ) * (P1Z4 i j : ℝ) + ((B_D5_Zᵀ * RZ8 * B_D5_Z) i j : ℝ) =
      (2 : ℝ) * ((Uᵀ * P_canonZ4 k * U) i j : ℝ) := by
    exact_mod_cast hZ i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  change (1 / 4 : ℝ) * (P1Z4 i j : ℝ) + (1 / 8 : ℝ) * ((B_D5_Zᵀ * RZ8 * B_D5_Z) i j : ℝ) =
    (1 / 4 : ℝ) * ((Uᵀ * P_canonZ4 k * U) i j : ℝ)
  linarith

private lemma wall_D5_1 :
    P_canon 1 + B_D5ᵀ * ((1 / 8 : ℝ) • R_std_1Z8.map (Int.cast : ℤ → ℝ)) * B_D5 =
      (U_D5_1.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * U_D5_1.map (Int.cast : ℤ → ℝ) :=
  wall_D5_of_Z8 U_D5_1 1 R_std_1Z8 (by decide)

private lemma wall_D5_2a :
    P_canon 1 + B_D5ᵀ * ((1 / 8 : ℝ) • R_std_2aZ8.map (Int.cast : ℤ → ℝ)) * B_D5 =
      (U_D5_2a.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 2 * U_D5_2a.map (Int.cast : ℤ → ℝ) :=
  wall_D5_of_Z8 U_D5_2a 2 R_std_2aZ8 (by decide)

private lemma wall_D5_2b :
    P_canon 1 + B_D5ᵀ * ((1 / 8 : ℝ) • R_std_2bZ8.map (Int.cast : ℤ → ℝ)) * B_D5 =
      (U_D5_2b.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * U_D5_2b.map (Int.cast : ℤ → ℝ) :=
  wall_D5_of_Z8 U_D5_2b 1 R_std_2bZ8 (by decide)

private lemma wall_D5_2c :
    P_canon 1 + B_D5ᵀ * ((1 / 8 : ℝ) • R_std_2cZ8.map (Int.cast : ℤ → ℝ)) * B_D5 =
      (U_D5_2c.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 0 * U_D5_2c.map (Int.cast : ℤ → ℝ) :=
  wall_D5_of_Z8 U_D5_2c 0 R_std_2cZ8 (by decide)

/-! ### Part 4: Case `k* = 0` (`P_sell` ⇒ `IsVoronoiFirstKind`) -/

private lemma trace_gram_P0_eq_half_sellingPotential (B : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix.trace (gram B * P_canon 0) = (1 / 2 : ℝ) * sellingPotential B := by
  have h1 : Matrix.trace (gram B * P_canon 0) =
      ∑ r : Fin 5, ((1 / 2 : ℝ) * sqNorm (fun i => B r i) +
        (1 / 2 : ℝ) * (∑ i : Fin 5, B r i) ^ 2) := by
    rw [trace_gram_mul_eq_sum_rows B (P_canon 0) (P_canon_symm 0)]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold dot sqNorm P_canon P_canonZ4 P0Z4 Matrix.mulVec dotProduct
    simp only [Fin.sum_univ_five, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, smul_eq_mul, Int.cast_ofNat]
    ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sellingPotential_eq]
  rw [sqNorm_neg]
  have hsum1 : ∑ r : Fin 5, sqNorm (fun i => B r i) = ∑ j : Fin 5, sqNorm (basisVec B j) := by
    unfold sqNorm basisVec
    exact Finset.sum_comm
  have hsum2 : ∑ r : Fin 5, (∑ i : Fin 5, B r i) ^ 2 = sqNorm (∑ j : Fin 5, basisVec B j) := by
    unfold sqNorm basisVec
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.sum_apply]
  rw [hsum1, hsum2]
  ring

private lemma trace_gram_R_sell (B : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix.trace (gram B * ((1 / 4 : ℝ) • R_sellZ4.map (Int.cast : ℤ → ℝ))) =
      -dot (basisVec B 0) (basisVec B 1) := by
  have hsymm : gram B 1 0 = gram B 0 1 := by
    rw [gram_apply, gram_apply, dot_comm]
  rw [← gram_apply]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Fin.sum_univ_five,
    R_sellZ4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
  linarith

private lemma exists_perm6_send_two {a b i j : Fin 6} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 6), σ a = i ∧ σ b = j := by
  let σ1 : Equiv.Perm (Fin 6) := Equiv.swap a i
  let σ2 : Equiv.Perm (Fin 6) := Equiv.swap b (σ1⁻¹ j)
  refine ⟨σ1 * σ2, ?_, ?_⟩
  · have hne : σ1⁻¹ j ≠ a := by
      intro h
      apply hij
      calc i = σ1 a := by simp [σ1]
        _ = σ1 (σ1⁻¹ j) := by rw [← h]
        _ = j := by simp
    simp only [Equiv.Perm.mul_apply, σ2, Equiv.swap_apply_of_ne_of_ne hab hne.symm, σ1,
      Equiv.swap_apply_left]
  · simp [σ2]

private lemma case_k0_voronoiFirstKind {B : Matrix (Fin 5) (Fin 5) ℝ}
    {U0 : Matrix (Fin 5) (Fin 5) ℤ} (hU0 : IsUnit U0.det)
    (hmin : ∀ (k : Fin 3) (U : Matrix (Fin 5) (Fin 5) ℤ), IsUnit U.det →
      trPot5 B 0 U0 ≤ trPot5 B k U) :
    IsVoronoiFirstKind B := by
  let B0 : Matrix (Fin 5) (Fin 5) ℝ := B * U0.map (Int.cast : ℤ → ℝ)
  refine ⟨U0, hU0, ⟨⟨superbaseVec B0, superbaseVec_succ B0, sum_superbaseVec B0, ?_⟩⟩⟩
  intro i j hij
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm6_send_two (a := (1 : Fin 6)) (b := (2 : Fin 6))
    (by decide) hij
  let U1 : Matrix (Fin 5) (Fin 5) ℤ := U0 * superbasePermMat σ
  have hU1 : IsUnit U1.det := by
    dsimp [U1]; rw [Matrix.det_mul]; exact hU0.mul (isUnit_det_superbasePermMat σ)
  let B1 : Matrix (Fin 5) (Fin 5) ℝ := B * U1.map (Int.cast : ℤ → ℝ)
  have hB1 : B1 = B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ) := by
    simp [B1, B0, U1, map_intCast_mul, Matrix.mul_assoc]
  have htr1 : trPot5 B 0 U1 = trPot5 B 0 U0 := by
    unfold trPot5
    change Matrix.trace (gram B1 * P_canon 0) = Matrix.trace (gram B0 * P_canon 0)
    rw [trace_gram_P0_eq_half_sellingPotential, trace_gram_P0_eq_half_sellingPotential,
      hB1, sellingPotential_mul_superbasePermMat]
  have hUtest : IsUnit (U1 * U_sellToD5ᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hU1.mul isUnit_U_sellToD5
  have hle := hmin 1 (U1 * U_sellToD5ᵀ) hUtest
  rw [← htr1, trPot5_right_mul, ← wall_sell_to_D5, Matrix.mul_add, Matrix.trace_add] at hle
  have hle' : 0 ≤ Matrix.trace (gram B1 * ((1 / 4 : ℝ) • R_sellZ4.map (Int.cast : ℤ → ℝ))) := by
    unfold trPot5 at hle
    change Matrix.trace (gram B1 * P_canon 0) ≤
      Matrix.trace (gram B1 * P_canon 0) +
      Matrix.trace (gram B1 * ((1 / 4 : ℝ) • R_sellZ4.map (Int.cast : ℤ → ℝ))) at hle
    linarith
  rw [trace_gram_R_sell] at hle'
  have hb0 : basisVec B1 0 = superbaseVec B0 i := by
    rw [← superbaseVec_succ, hB1, superbaseVec_mul_superbasePermMat]
    exact congr_arg (superbaseVec B0) hσ1
  have hb1 : basisVec B1 1 = superbaseVec B0 j := by
    rw [← superbaseVec_succ, hB1, superbaseVec_mul_superbasePermMat]
    exact congr_arg (superbaseVec B0) hσ2
  rw [hb0, hb1] at hle'
  linarith

/-! ### Part 5: Case `k* = 2` (`P_A52` ⇒ `IsInA52Cone`) -/

/-- `IsInA52Cone` is invariant under unimodular right-multiplication `B ↦ B U`. -/
private lemma IsInA52Cone.of_mul_unimodular {B : Matrix (Fin 5) (Fin 5) ℝ}
    {U : Matrix (Fin 5) (Fin 5) ℤ} (hU : IsUnit U.det)
    (hA : IsInA52Cone (B * U.map (Int.cast : ℤ → ℝ))) :
    IsInA52Cone B := by
  rcases hA with ⟨M, p, hMinj, hH0, hnn, hMem, hSurj, hSurjH0, hQuad⟩
  have hUinv : IsUnit U⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hU.ringInverse
  let M' : Matrix (Fin 6) (Fin 5) ℝ := M * U⁻¹.map (Int.cast : ℤ → ℝ)
  have hUUinv : U.map (Int.cast : ℤ → ℝ) * U⁻¹.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, Matrix.mul_nonsing_inv U hU, map_intCast_one]
  refine ⟨M', p, ?_, ?_, hnn, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp [M'] at hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact mulVec_injective_of_isUnit_det (isUnit_det_map_intCast hUinv) (hMinj hxy)
  · intro x
    dsimp [M']
    rw [← Matrix.mulVec_mulVec]
    exact hH0 _
  · intro z
    have hmul : M'.mulVec (intCastVec z) = M.mulVec (intCastVec (U⁻¹.mulVec z)) := by
      dsimp [M']; rw [← Matrix.mulVec_mulVec, mulVec_intCastVec_map]
    rw [hmul]; exact hMem _
  · intro w hw
    obtain ⟨z, hz⟩ := hSurj w hw
    refine ⟨U.mulVec z, ?_⟩
    dsimp [M']
    rw [← Matrix.mulVec_mulVec, mulVec_intCastVec_map, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec, hz]
  · intro y hy
    obtain ⟨x, hx⟩ := hSurjH0 y hy
    refine ⟨(U.map (Int.cast : ℤ → ℝ)).mulVec x, ?_⟩
    dsimp [M']
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← map_intCast_mul,
      Matrix.nonsing_inv_mul U hU, map_intCast_one, Matrix.mul_one, hx]
  · intro x
    let x' : Fin 5 → ℝ := (U⁻¹.map (Int.cast : ℤ → ℝ)).mulVec x
    have hBx : B.mulVec x = (B * U.map (Int.cast : ℤ → ℝ)).mulVec x' := by
      dsimp [x']
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hUUinv, Matrix.mul_one]
    have hMx : M'.mulVec x = M.mulVec x' := by
      dsimp [M', x']; rw [Matrix.mulVec_mulVec]
    rw [hBx, hMx]
    exact hQuad x'

/-- First and second `-2/3` coordinates for each of the 5 columns of `B_A52`. -/
private def a52Idx1 : Fin 5 → Fin 6
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1

private def a52Idx2 : Fin 5 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 2

private lemma M_A52_col_sum_zero (j : Fin 5) : ∑ r : Fin 6, M_A52 r j = 0 := by
  have hZ : ∑ r : Fin 6, M_A52_Z2 r j = 0 := by fin_cases j <;> decide
  unfold M_A52
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
  have hR : ∑ r : Fin 6, (M_A52_Z2 r j : ℝ) = 0 := by exact_mod_cast hZ
  rw [hR, mul_zero]

private lemma B_A52_col_sum_zero (j : Fin 5) : ∑ r : Fin 6, B_A52 r j = 0 := by
  have hZ : ∑ r : Fin 6, B_A52_Z3 r j = 0 := by fin_cases j <;> decide
  unfold B_A52
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
  have hR : ∑ r : Fin 6, (B_A52_Z3 r j : ℝ) = 0 := by exact_mod_cast hZ
  rw [hR, mul_zero]

private lemma M_A52_mulVec_H0 (x : Fin 5 → ℝ) : IsInH0 (M_A52.mulVec x) := by
  unfold IsInH0 Matrix.mulVec dotProduct
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, M_A52_col_sum_zero j, zero_mul]

private lemma M_A52_mulVec_injective : Function.Injective M_A52.mulVec := by
  intro x y hxy
  have h := congr_arg B_A52ᵀ.mulVec hxy
  simpa [Matrix.mulVec_mulVec, B_A52_T_mul_M_A52] using h

private lemma M_A52_mulVec_A53 (z : Fin 5 → ℤ) : IsInA53 (M_A52.mulVec (intCastVec z)) := by
  refine ⟨M_A52_mulVec_H0 _, ?_⟩
  -- Parity of `(2 * M_A52 * z)_r` is independent of `r : Fin 6`!
  have hpar : ∀ r : Fin 6, (M_A52_Z2.mulVec z r) % 2 = (M_A52_Z2.mulVec z 0) % 2 := by
    intro r
    have hdiff : ∀ j : Fin 5, (M_A52_Z2 r j - M_A52_Z2 0 j) % 2 = 0 := by
      intro j; fin_cases r <;> fin_cases j <;> decide
    have h2 : 2 ∣ (M_A52_Z2.mulVec z r - M_A52_Z2.mulVec z 0) := by
      have hsum : M_A52_Z2.mulVec z r - M_A52_Z2.mulVec z 0 =
          ∑ j : Fin 5, (M_A52_Z2 r j - M_A52_Z2 0 j) * z j := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [hsum]
      refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ (z j)
      exact Int.dvd_of_emod_eq_zero (hdiff j)
    omega
  have hval : ∀ r : Fin 6, M_A52.mulVec (intCastVec z) r = (M_A52_Z2.mulVec z r : ℝ) / 2 := by
    intro r
    unfold M_A52 Matrix.mulVec dotProduct intCastVec
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  rcases Int.emod_two_eq_zero_or_one (M_A52_Z2.mulVec z 0) with h0 | h1
  · left; intro r
    have hr : M_A52_Z2.mulVec z r % 2 = 0 := (hpar r).trans h0
    refine ⟨M_A52_Z2.mulVec z r / 2, ?_⟩
    rw [hval r]
    have heq : (2 : ℤ) * (M_A52_Z2.mulVec z r / 2) = M_A52_Z2.mulVec z r := by omega
    have heqR : (2 : ℝ) * ((M_A52_Z2.mulVec z r / 2 : ℤ) : ℝ) = (M_A52_Z2.mulVec z r : ℝ) := by
      exact_mod_cast heq
    linarith
  · right; intro r
    have hr : M_A52_Z2.mulVec z r % 2 = 1 := (hpar r).trans h1
    refine ⟨(M_A52_Z2.mulVec z r - 1) / 2, ?_⟩
    rw [hval r]
    have heq : (2 : ℤ) * ((M_A52_Z2.mulVec z r - 1) / 2) + 1 = M_A52_Z2.mulVec z r := by omega
    have heqR : (2 : ℝ) * (((M_A52_Z2.mulVec z r - 1) / 2 : ℤ) : ℝ) + 1 = (M_A52_Z2.mulVec z r : ℝ) := by
      exact_mod_cast heq
    linarith

private lemma M_A52_mul_B_A52_T_eq_proj :
    M_A52 * B_A52ᵀ = (1 : Matrix (Fin 6) (Fin 6) ℝ) - (1 / 6 : ℝ) • Matrix.of (fun _ _ => (1 : ℝ)) := by
  have hZ : ∀ i j : Fin 6, (M_A52_Z2 * B_A52_Z3ᵀ) i j = (if i = j then 6 else 0) - 1 := by decide
  unfold M_A52 B_A52
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_intCast_transpose']
  have hmul : (M_A52_Z2.map (Int.cast : ℤ → ℝ)) * (B_A52_Z3ᵀ.map (Int.cast : ℤ → ℝ)) =
      (M_A52_Z2 * B_A52_Z3ᵀ).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
    smul_eq_mul, hZ i j, Int.cast_sub, Int.cast_one]
  by_cases h : i = j
  · subst h; simp; norm_num
  · simp [Matrix.one_apply_ne h, h]; norm_num

private lemma M_A52_mulVec_B_A52_T_of_H0 {y : Fin 6 → ℝ} (hy : IsInH0 y) :
    M_A52.mulVec (B_A52ᵀ.mulVec y) = y := by
  rw [Matrix.mulVec_mulVec, M_A52_mul_B_A52_T_eq_proj]
  funext i
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin 6, (1 : Matrix (Fin 6) (Fin 6) ℝ) i j * y j = y i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∑ j : Fin 6, (1 / 6 : ℝ) * y j = 0 := by
    rw [← Finset.mul_sum]
    unfold IsInH0 at hy
    rw [hy, mul_zero]
  rw [h1, h2, sub_zero]

private lemma M_A52_surj_H0 {y : Fin 6 → ℝ} (hy : IsInH0 y) :
    ∃ x : Fin 5 → ℝ, M_A52.mulVec x = y :=
  ⟨B_A52ᵀ.mulVec y, M_A52_mulVec_B_A52_T_of_H0 hy⟩

private lemma B_A52_T_mulVec_of_H0 {y : Fin 6 → ℝ} (hy : IsInH0 y) (j : Fin 5) :
    B_A52ᵀ.mulVec y j = -(y (a52Idx1 j) + y (a52Idx2 j)) := by
  have hsum : y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = 0 := by
    unfold IsInH0 at hy; rw [Fin.sum_univ_six] at hy; exact hy
  unfold B_A52 Matrix.mulVec dotProduct
  fin_cases j <;> dsimp only <;>
    (simp [Fin.sum_univ_six, B_A52_Z3, a52Idx1, a52Idx2]; linarith)

private lemma M_A52_surj_A53 {w : Fin 6 → ℝ} (hw : IsInA53 w) :
    ∃ z : Fin 5 → ℤ, M_A52.mulVec (intCastVec z) = w := by
  have hint : ∀ j : Fin 5, ∃ m : ℤ, (m : ℝ) = -(w (a52Idx1 j) + w (a52Idx2 j)) := by
    intro j
    rcases hw.2 with hInt | hHalf
    · obtain ⟨a, ha⟩ := hInt (a52Idx1 j)
      obtain ⟨b, hb⟩ := hInt (a52Idx2 j)
      exact ⟨-(a + b), by rw [ha, hb]; push_cast; ring⟩
    · obtain ⟨a, ha⟩ := hHalf (a52Idx1 j)
      obtain ⟨b, hb⟩ := hHalf (a52Idx2 j)
      exact ⟨-(a + b + 1), by rw [ha, hb]; push_cast; ring⟩
  refine ⟨fun j => Classical.choose (hint j), ?_⟩
  have hvec : intCastVec (fun j => Classical.choose (hint j)) = B_A52ᵀ.mulVec w := by
    funext j
    dsimp [intCastVec]
    rw [Classical.choose_spec (hint j), B_A52_T_mulVec_of_H0 hw.1 j]
  rw [hvec, M_A52_mulVec_B_A52_T_of_H0 hw.1]

/-- Permutation matrix `P_σ` on `Fin 6`: `(P_σ)_{r, c} = 1` iff `r = σ c`. -/
private def permMat6 (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r c => if r = σ c then 1 else 0

private lemma permMat6_mul_symm (σ : Equiv.Perm (Fin 6)) :
    permMat6 σ * permMat6 σ⁻¹ = 1 := by
  ext r c
  simp only [Matrix.mul_apply, permMat6, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ⁻¹ r)]
  · by_cases h : r = c
    · subst h; simp
    · simp [Matrix.one_apply_ne h, h]
  · intro k _ hk
    have hne : r ≠ σ k := fun heq => hk (by simp [heq])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permMat6_transpose (σ : Equiv.Perm (Fin 6)) :
    (permMat6 σ)ᵀ = permMat6 σ⁻¹ := by
  ext r c
  simp only [Matrix.transpose_apply, permMat6, Matrix.of_apply]
  by_cases h : c = σ r
  · subst h; simp
  · have h' : r ≠ σ.symm c := fun heq => h (by rw [heq]; simp)
    simp [h, h']

private lemma permMat6_mul_B_A52_proj (σ : Equiv.Perm (Fin 6)) :
    M_A52 * B_A52ᵀ * permMat6 σ * B_A52 = permMat6 σ * B_A52 := by
  rw [M_A52_mul_B_A52_T_eq_proj, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  have hzero : ((1 / 6 : ℝ) • Matrix.of (fun _ _ : Fin 6 => (1 : ℝ))) * permMat6 σ * B_A52 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply,
      smul_eq_mul, mul_one, permMat6]
    have hinner : ∀ k : Fin 6, (∑ l : Fin 6, (1 / 6 : ℝ) * if l = σ k then 1 else 0) = 1 / 6 := by
      intro k
      rw [Finset.sum_eq_single (σ k)]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum, B_A52_col_sum_zero j, mul_zero]
  rw [hzero, sub_zero]

private lemma permMat6_mul_M_A52_proj (σ : Equiv.Perm (Fin 6)) :
    M_A52 * B_A52ᵀ * permMat6 σ * M_A52 = permMat6 σ * M_A52 := by
  rw [M_A52_mul_B_A52_T_eq_proj, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  have hzero : ((1 / 6 : ℝ) • Matrix.of (fun _ _ : Fin 6 => (1 : ℝ))) * permMat6 σ * M_A52 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply,
      smul_eq_mul, mul_one, permMat6]
    have hinner : ∀ k : Fin 6, (∑ l : Fin 6, (1 / 6 : ℝ) * if l = σ k then 1 else 0) = 1 / 6 := by
      intro k
      rw [Finset.sum_eq_single (σ k)]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum, M_A52_col_sum_zero j, mul_zero]
  rw [hzero, sub_zero]

/-- Explicit integer automorphism `U_A52_perm σ ∈ GL_5(ℤ)` preserving `P_A52`,
satisfying `(U_A52_perm σ).map Int.cast = M_A52ᵀ * (permMat6 σ)ᵀ * B_A52`. -/
private def U_A52_perm (σ : Equiv.Perm (Fin 6)) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => -((M_A52_Z2 (σ⁻¹ (a52Idx1 j)) i + M_A52_Z2 (σ⁻¹ (a52Idx2 j)) i) / 2)

private lemma U_A52_perm_cast (σ : Equiv.Perm (Fin 6)) :
    (U_A52_perm σ).map (Int.cast : ℤ → ℝ) = M_A52ᵀ * (permMat6 σ)ᵀ * B_A52 := by
  ext i j
  have heven : 2 ∣ (M_A52_Z2 (σ⁻¹ (a52Idx1 j)) i + M_A52_Z2 (σ⁻¹ (a52Idx2 j)) i) := by
    have hpar : ∀ r s : Fin 6, (M_A52_Z2 r i + M_A52_Z2 s i) % 2 = 0 := by
      intro r s; fin_cases i <;> fin_cases r <;> fin_cases s <;> decide
    exact Int.dvd_of_emod_eq_zero (hpar _ _)
  have hdiv : (((M_A52_Z2 (σ⁻¹ (a52Idx1 j)) i + M_A52_Z2 (σ⁻¹ (a52Idx2 j)) i) / 2 : ℤ) : ℝ) =
      ((M_A52_Z2 (σ⁻¹ (a52Idx1 j)) i : ℝ) + (M_A52_Z2 (σ⁻¹ (a52Idx2 j)) i : ℝ)) / 2 := by
    have h2 := Int.mul_ediv_cancel' heven
    have h2R : (2 : ℝ) * (((M_A52_Z2 (σ⁻¹ (a52Idx1 j)) i + M_A52_Z2 (σ⁻¹ (a52Idx2 j)) i) / 2 : ℤ) : ℝ) =
        (M_A52_Z2 (σ⁻¹ (a52Idx1 j)) i : ℝ) + (M_A52_Z2 (σ⁻¹ (a52Idx2 j)) i : ℝ) := by
      exact_mod_cast h2
    linarith
  have hcol_H0 : IsInH0 (fun k => M_A52 (σ⁻¹ k) i) := by
    unfold IsInH0
    rw [Equiv.sum_comp σ⁻¹ (fun k => M_A52 k i)]
    exact M_A52_col_sum_zero i
  have hrhs : (M_A52ᵀ * (permMat6 σ)ᵀ * B_A52) i j =
      B_A52ᵀ.mulVec (fun k => M_A52 (σ⁻¹ k) i) j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat6, Matrix.of_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single (σ⁻¹ k)]
    · simp; ring
    · intro l _ hl
      have hne : k ≠ σ l := fun h => hl (by simp [h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs, B_A52_T_mulVec_of_H0 hcol_H0 j]
  simp only [Matrix.map_apply, U_A52_perm, Matrix.of_apply, Int.cast_neg, hdiv, M_A52,
    Matrix.smul_apply, smul_eq_mul]
  ring

private lemma isUnit_U_A52_perm (σ : Equiv.Perm (Fin 6)) : IsUnit (U_A52_perm σ).det := by
  have hcast : ((U_A52_perm σ * U_A52_perm σ⁻¹).map (Int.cast : ℤ → ℝ)) = 1 := by
    rw [map_intCast_mul, U_A52_perm_cast, U_A52_perm_cast, permMat6_transpose, permMat6_transpose,
      inv_inv]
    calc M_A52ᵀ * permMat6 σ⁻¹ * B_A52 * (M_A52ᵀ * permMat6 σ * B_A52)
        = M_A52ᵀ * permMat6 σ⁻¹ * ((B_A52 * M_A52ᵀ) * permMat6 σ * B_A52) := by
            simp [Matrix.mul_assoc]
      _ = M_A52ᵀ * permMat6 σ⁻¹ * ((M_A52 * B_A52ᵀ) * permMat6 σ * B_A52) := by
            have hsymm : B_A52 * M_A52ᵀ = M_A52 * B_A52ᵀ := by
              have hT := congr_arg Matrix.transpose M_A52_mul_B_A52_T_eq_proj
              rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hT
              rw [hT, M_A52_mul_B_A52_T_eq_proj]
              ext r s
              simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
                Matrix.of_apply, smul_eq_mul, mul_one]
              by_cases h : r = s
              · subst h; simp
              · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
            rw [hsymm]
      _ = M_A52ᵀ * (permMat6 σ⁻¹ * permMat6 σ) * B_A52 := by
            rw [permMat6_mul_B_A52_proj σ]; simp [Matrix.mul_assoc]
      _ = M_A52ᵀ * B_A52 := by
            have h1 : permMat6 σ⁻¹ * permMat6 σ = 1 := by
              simpa using permMat6_mul_symm σ⁻¹
            rw [h1, Matrix.mul_one]
      _ = 1 := M_A52_T_mul_B_A52
  have hmul : U_A52_perm σ * U_A52_perm σ⁻¹ = 1 := by
    ext i j
    have h := congr_fun (congr_fun hcast i) j
    simp only [Matrix.map_apply] at h
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq] at h ⊢; exact_mod_cast h
    · simp only [Matrix.one_apply_ne hij] at h ⊢; exact_mod_cast h
  exact isUnit_det_of_right_inv hmul

private lemma U_A52_perm_preserves_P2 (σ : Equiv.Perm (Fin 6)) :
    ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ * P_canon 2 * (U_A52_perm σ).map (Int.cast : ℤ → ℝ) =
      P_canon 2 := by
  have hBM : B_A52 * (U_A52_perm σ).map (Int.cast : ℤ → ℝ) = (permMat6 σ)ᵀ * B_A52 := by
    rw [U_A52_perm_cast, permMat6_transpose]
    have hsymm : B_A52 * M_A52ᵀ = M_A52 * B_A52ᵀ := by
      have hT := congr_arg Matrix.transpose M_A52_mul_B_A52_T_eq_proj
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hT
      rw [hT, M_A52_mul_B_A52_T_eq_proj]
      ext r s
      simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply]
      by_cases h : r = s
      · subst h; simp
      · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]
    calc B_A52 * (M_A52ᵀ * permMat6 σ⁻¹ * B_A52)
        = (B_A52 * M_A52ᵀ) * permMat6 σ⁻¹ * B_A52 := by simp [Matrix.mul_assoc]
      _ = (M_A52 * B_A52ᵀ) * permMat6 σ⁻¹ * B_A52 := by rw [hsymm]
      _ = permMat6 σ⁻¹ * B_A52 := permMat6_mul_B_A52_proj σ⁻¹
  rw [P2_eq_three_quarters_gram_B_A52, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ * (B_A52ᵀ * B_A52) *
        (U_A52_perm σ).map (Int.cast : ℤ → ℝ)
      = (B_A52 * (U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
        (B_A52 * (U_A52_perm σ).map (Int.cast : ℤ → ℝ)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((permMat6 σ)ᵀ * B_A52)ᵀ * ((permMat6 σ)ᵀ * B_A52) := by rw [hBM]
    _ = B_A52ᵀ * (permMat6 σ * (permMat6 σ)ᵀ) * B_A52 := by
          simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = B_A52ᵀ * B_A52 := by rw [permMat6_transpose, permMat6_mul_symm, Matrix.mul_one]

/-- The `6 × 6` dual-ray matrix `R_pair i j` on `H_0`. -/
private noncomputable def R_pair (i j : Fin 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r s =>
    if (r = i ∨ r = j) ∧ (s = i ∨ s = j) then (if r = s then 3 / 8 else 1 / 8)
    else if (r = i ∨ r = j) ∨ (s = i ∨ s = j) then -1 / 8
    else (if r = s then -1 / 8 else 1 / 8)

private lemma M_A52_R_A52_M_A52_T_eq_R_pair01 :
    M_A52 * ((1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)) * M_A52ᵀ = R_pair 0 1 := by
  have hZ : M_A52_Z2 * R_A52Z4 * M_A52_Z2ᵀ =
      !![ 6,  2, -2, -2, -2, -2;
          2,  6, -2, -2, -2, -2;
         -2, -2, -2,  2,  2,  2;
         -2, -2,  2, -2,  2,  2;
         -2, -2,  2,  2, -2,  2;
         -2, -2,  2,  2,  2, -2] := by decide
  unfold M_A52
  rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul, ← map_intCast_transpose']
  have hmul : (M_A52_Z2.map (Int.cast : ℤ → ℝ)) * (R_A52Z4.map (Int.cast : ℤ → ℝ)) *
      (M_A52_Z2ᵀ.map (Int.cast : ℤ → ℝ)) = (M_A52_Z2 * R_A52Z4 * M_A52_Z2ᵀ).map (Int.cast : ℤ → ℝ) := by
    ext r s; simp [Matrix.mul_apply, Finset.sum_mul]
  rw [hmul, hZ]
  ext r s
  fin_cases r <;> fin_cases s <;>
    (simp [R_pair]; norm_num)

private lemma permMat6_conj_R_pair01 (σ : Equiv.Perm (Fin 6)) :
    permMat6 σ * R_pair 0 1 * (permMat6 σ)ᵀ = R_pair (σ 0) (σ 1) := by
  ext r s
  simp only [Matrix.mul_apply, permMat6, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm s)]
  · rw [Finset.sum_eq_single (σ.symm r)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one, R_pair, Matrix.of_apply]
      have h0 : σ.symm r = 0 ↔ r = σ 0 := Equiv.symm_apply_eq σ
      have h1 : σ.symm r = 1 ↔ r = σ 1 := Equiv.symm_apply_eq σ
      have h0' : σ.symm s = 0 ↔ s = σ 0 := Equiv.symm_apply_eq σ
      have h1' : σ.symm s = 1 ↔ s = σ 1 := Equiv.symm_apply_eq σ
      have heq : σ.symm r = σ.symm s ↔ r = s := σ.symm.injective.eq_iff
      simp only [h0, h1, h0', h1', heq, one_mul]
    · intro k _ hk
      have hne : r ≠ σ k := fun h => hk (by rw [h]; simp)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    have hne : s ≠ σ l := fun h => hl (by rw [h]; simp)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Closed-form trace pairing on symmetric `6 × 6` matrices with zero row sums:
`tr(Q * R_pair i j) = Q i i + Q j j + Q i j - tr(Q) / 4`. -/
private lemma trace_Q_mul_R_pair {Q : Matrix (Fin 6) (Fin 6) ℝ}
    (hQsymm : Qᵀ = Q) (hQrow : ∀ r : Fin 6, ∑ s : Fin 6, Q r s = 0)
    {i j : Fin 6} (hij : i ≠ j) :
    Matrix.trace (Q * R_pair i j) = Q i i + Q j j + Q i j - Matrix.trace Q / 4 := by
  have hsymm : ∀ r s : Fin 6, Q s r = Q r s := fun r s => by
    have := congr_arg (fun A : Matrix (Fin 6) (Fin 6) ℝ => A r s) hQsymm
    simpa [Matrix.transpose_apply] using this
  have hQcol : ∀ s : Fin 6, ∑ r : Fin 6, Q r s = 0 := fun s => by
    have : ∑ r : Fin 6, Q r s = ∑ r : Fin 6, Q s r :=
      Finset.sum_congr rfl fun r _ => hsymm s r
    rw [this]; exact hQrow s
  -- Add `(1/8) J_6` to `R_pair i j` (which has trace `0` against `Q` since row sums are `0`)
  let Rplus : Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.of fun r s => R_pair i j r s + 1 / 8
  have hJ0 : Matrix.trace (Q * Matrix.of (fun _ _ : Fin 6 => (1 / 8 : ℝ))) = 0 := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul, hQrow r, zero_mul]
  have hshift : Matrix.trace (Q * R_pair i j) = Matrix.trace (Q * Rplus) := by
    have hEq : Rplus = R_pair i j + Matrix.of (fun _ _ : Fin 6 => (1 / 8 : ℝ)) := by
      ext r s; simp [Rplus]
    rw [hEq, Matrix.mul_add, Matrix.trace_add, hJ0, add_zero]
  rw [hshift]
  -- Expand `tr(Q * Rplus)` directly on the partition `{i, j}` vs `({i, j})ᶜ`!
  let S : Finset (Fin 6) := {i, j}
  have hRplus_val : ∀ r s : Fin 6, Rplus r s =
      if r ∈ S ∧ s ∈ S then (if r = s then 1 / 2 else 1 / 4)
      else if r ∉ S ∧ s ∉ S then (if r = s then 0 else 1 / 4)
      else 0 := by
    intro r s
    dsimp [Rplus, R_pair, S]
    by_cases hr : r = i ∨ r = j <;> by_cases hs : s = i ∨ s = j
    · simp only [Finset.mem_insert, Finset.mem_singleton, hr, hs, and_self, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, hr, hs, and_false, or_false,
        ↓reduceIte]
      norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, hr, hs, false_and, or_true,
        not_true_eq_false, and_false, ↓reduceIte]
      norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, hr, hs, and_self, or_self,
        not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  have hsum_compl : ∑ r ∈ Sᶜ, ∑ s ∈ Sᶜ, Q r s = Q i i + Q j j + 2 * Q i j := by
    have h1 : ∀ r : Fin 6, ∑ s ∈ Sᶜ, Q r s = -(Q r i + Q r j) := by
      intro r
      have htot := hQrow r
      rw [← Finset.sum_add_sum_compl S, Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at htot
      linarith
    simp_rw [h1, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have h2 : ∑ r ∈ Sᶜ, Q r i = -(Q i i + Q j i) := by
      have htot := hQcol i
      rw [← Finset.sum_add_sum_compl S, Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at htot
      linarith
    have h3 : ∑ r ∈ Sᶜ, Q r j = -(Q i j + Q j j) := by
      have htot := hQcol j
      rw [← Finset.sum_add_sum_compl S, Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at htot
      linarith
    rw [h2, h3, hsymm i j]
    ring
  have hdiag_compl : ∑ r ∈ Sᶜ, Q r r = Matrix.trace Q - Q i i - Q j j := by
    have htot : Matrix.trace Q = ∑ r : Fin 6, Q r r := rfl
    rw [← Finset.sum_add_sum_compl S, Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at htot
    linarith
  unfold Matrix.trace Matrix.diag
  simp_rw [Matrix.mul_apply, hRplus_val]
  rw [← Finset.sum_add_sum_compl S]
  have hpartS : ∑ r ∈ S, ∑ s : Fin 6, Q r s *
      (if s ∈ S ∧ r ∈ S then if s = r then (1 / 2 : ℝ) else 1 / 4
       else if s ∉ S ∧ r ∉ S then if s = r then 0 else 1 / 4 else 0) =
      (1 / 2) * Q i i + (1 / 2) * Q j j + (1 / 2) * Q i j := by
    rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    have hS1 : ∀ r ∈ S, ∑ s : Fin 6, Q r s *
        (if s ∈ S ∧ r ∈ S then if s = r then (1 / 2 : ℝ) else 1 / 4
         else if s ∉ S ∧ r ∉ S then if s = r then 0 else 1 / 4 else 0) =
        ∑ s ∈ S, Q r s * (if s = r then (1 / 2 : ℝ) else 1 / 4) := by
      intro r hr
      rw [← Finset.sum_add_sum_compl S]
      have h0 : ∑ s ∈ Sᶜ, Q r s *
          (if s ∈ S ∧ r ∈ S then if s = r then (1 / 2 : ℝ) else 1 / 4
           else if s ∉ S ∧ r ∉ S then if s = r then 0 else 1 / 4 else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hs' : s ∉ S := Finset.mem_compl.mp hs
        simp [hr, hs']
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp [hr, hs]
    rw [hS1 i (by simp [S]), hS1 j (by simp [S])]
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton,
      Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    simp only [hij, hij.symm, ↓reduceIte, hsymm i j]
    ring
  have hpartSc : ∑ r ∈ Sᶜ, ∑ s : Fin 6, Q r s *
      (if s ∈ S ∧ r ∈ S then if s = r then (1 / 2 : ℝ) else 1 / 4
       else if s ∉ S ∧ r ∉ S then if s = r then 0 else 1 / 4 else 0) =
      (1 / 4) * (∑ r ∈ Sᶜ, ∑ s ∈ Sᶜ, Q r s - ∑ r ∈ Sᶜ, Q r r) := by
    have hinner : ∀ r ∈ Sᶜ, ∑ s : Fin 6, Q r s *
        (if s ∈ S ∧ r ∈ S then if s = r then (1 / 2 : ℝ) else 1 / 4
         else if s ∉ S ∧ r ∉ S then if s = r then 0 else 1 / 4 else 0) =
        (1 / 4) * (∑ s ∈ Sᶜ, Q r s - Q r r) := by
      intro r hr
      have hr' : r ∉ S := Finset.mem_compl.mp hr
      rw [← Finset.sum_add_sum_compl S]
      have h0 : ∑ s ∈ S, Q r s *
          (if s ∈ S ∧ r ∈ S then if s = r then (1 / 2 : ℝ) else 1 / 4
           else if s ∉ S ∧ r ∉ S then if s = r then 0 else 1 / 4 else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        simp [hr', hs]
      rw [h0, zero_add]
      have hrewrite : ∑ s ∈ Sᶜ, Q r s *
          (if s ∈ S ∧ r ∈ S then if s = r then (1 / 2 : ℝ) else 1 / 4
           else if s ∉ S ∧ r ∉ S then if s = r then 0 else 1 / 4 else 0) =
          ∑ s ∈ Sᶜ, ((1 / 4 : ℝ) * Q r s - if s = r then (1 / 4 : ℝ) * Q r r else 0) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : s ∉ S := Finset.mem_compl.mp hs
        by_cases hsr : s = r
        · subst hsr; simp [hr']
        · simp [hr', hs', hsr]; ring
      rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hdiag : ∑ s ∈ Sᶜ, (if s = r then (1 / 4 : ℝ) * Q r r else 0) = (1 / 4 : ℝ) * Q r r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [hsr]
        · intro h; exact absurd hr h
      rw [hdiag]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hpartS, hpartSc, hsum_compl, hdiag_compl]
  unfold Matrix.trace Matrix.diag
  ring

/-- Universal 5-line algebraic reconstruction on `H_0`: for any symmetric `6 × 6` matrix `Q`
with zero row sums and any `y ∈ H_0`,
`∑_{0 ≤ i < j ≤ 5} (Q i i + Q j j + Q i j - tr(Q)/4) * (y i + y j)² = yᵀ Q y`. -/
private lemma quad_A52_reconstruct {Q : Matrix (Fin 6) (Fin 6) ℝ}
    (hQsymm : Qᵀ = Q) (hQrow : ∀ r : Fin 6, ∑ s : Fin 6, Q r s = 0)
    {y : Fin 6 → ℝ} (hy : IsInH0 y) :
    ∑ q ∈ upperPairs 6, (Q q.1 q.1 + Q q.2 q.2 + Q q.1 q.2 - Matrix.trace Q / 4) *
      (y q.1 + y q.2) ^ 2 = dot y (Q.mulVec y) := by
  have hsymm : ∀ r s : Fin 6, Q s r = Q r s := fun r s => by
    have := congr_arg (fun A : Matrix (Fin 6) (Fin 6) ℝ => A r s) hQsymm
    simpa [Matrix.transpose_apply] using this
  let F : Fin 6 → Fin 6 → ℝ := fun i j =>
    if i = j then 0
    else (Q i i + Q j j + Q i j - Matrix.trace Q / 4) * (y i + y j) ^ 2
  have hup : ∑ q ∈ upperPairs 6, (Q q.1 q.1 + Q q.2 q.2 + Q q.1 q.2 - Matrix.trace Q / 4) *
      (y q.1 + y q.2) ^ 2 = ∑ q ∈ upperPairs 6, F q.1 q.2 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hne : q.1 ≠ q.2 := ne_of_lt (mem_upperPairs.mp hq)
    simp [F, hne]
  have h2 := two_mul_sum_upperPairs F
    (fun i j => by
      by_cases h : i = j
      · subst h; simp [F]
      · have h' : j ≠ i := Ne.symm h
        simp only [F, h, h', ↓reduceIte, hsymm i j]; ring)
    (fun i => by simp [F])
  have hysum : ∑ i : Fin 6, y i = 0 := hy
  -- Evaluate `∑ i, ∑ j, F i j` by removing the `i = j` condition
  have hfull : ∑ i : Fin 6, ∑ j : Fin 6, F i j =
      ∑ i : Fin 6, ∑ j : Fin 6,
        (Q i i + Q j j + Q i j - Matrix.trace Q / 4) * (y i + y j) ^ 2 -
      ∑ i : Fin 6, (3 * Q i i - Matrix.trace Q / 4) * (4 * (y i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (f := fun j => (Q i i + Q j j + Q i j - Matrix.trace Q / 4) * (y i + y j) ^ 2) _ (Finset.mem_univ i)]
    have htail : ∑ j ∈ Finset.univ.erase i, F i j =
        ∑ j ∈ Finset.univ.erase i, (Q i i + Q j j + Q i j - Matrix.trace Q / 4) * (y i + y j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [F, hne]
    rw [htail]
    simp only [F, ↓reduceIte, zero_add]
    ring
  -- Expand the unrestricted double sum over `Fin 6 × Fin 6`!
  have h1 : ∑ i : Fin 6, ∑ j : Fin 6, Q i i * (y i + y j) ^ 2 =
      6 * (∑ i : Fin 6, Q i i * (y i) ^ 2) + Matrix.trace Q * sqNorm y := by
    have hrow : ∀ i : Fin 6, ∑ j : Fin 6, Q i i * (y i + y j) ^ 2 =
        6 * (Q i i * (y i) ^ 2) + Q i i * sqNorm y := by
      intro i
      have hexp : ∀ j : Fin 6, Q i i * (y i + y j) ^ 2 =
          Q i i * (y i) ^ 2 + (2 * Q i i * y i) * y j + Q i i * (y j) ^ 2 := fun j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hysum, mul_zero, add_zero]
      unfold sqNorm; ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have h2sum : ∑ i : Fin 6, ∑ j : Fin 6, Q j j * (y i + y j) ^ 2 =
      6 * (∑ i : Fin 6, Q i i * (y i) ^ 2) + Matrix.trace Q * sqNorm y := by
    rw [Finset.sum_comm]
    have hcomm : ∀ j i : Fin 6, Q j j * (y i + y j) ^ 2 = Q j j * (y j + y i) ^ 2 :=
      fun _ _ => by ring
    simp_rw [hcomm]
    exact h1
  have h3sum : ∑ i : Fin 6, ∑ j : Fin 6, Q i j * (y i + y j) ^ 2 = 2 * dot y (Q.mulVec y) := by
    have hexp : ∀ i j : Fin 6, Q i j * (y i + y j) ^ 2 =
        (y i) ^ 2 * Q i j + (y j) ^ 2 * Q i j + 2 * (y i * (Q i j * y j)) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have ha : ∑ i : Fin 6, ∑ j : Fin 6, (y i) ^ 2 * Q i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum, hQrow i, mul_zero]
    have hb : ∑ i : Fin 6, ∑ j : Fin 6, (y j) ^ 2 * Q i j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum]
      have hcol : ∑ i : Fin 6, Q i j = 0 := by
        have : ∑ i : Fin 6, Q i j = ∑ i : Fin 6, Q j i :=
          Finset.sum_congr rfl fun i _ => hsymm j i
        rw [this]; exact hQrow j
      rw [hcol, mul_zero]
    have hc : ∑ i : Fin 6, ∑ j : Fin 6, 2 * (y i * (Q i j * y j)) = 2 * dot y (Q.mulVec y) := by
      unfold dot Matrix.mulVec dotProduct
      simp_rw [← Finset.mul_sum]
    rw [ha, hb, hc, zero_add, zero_add]
  have h4sum : ∑ i : Fin 6, ∑ j : Fin 6, (Matrix.trace Q / 4) * (y i + y j) ^ 2 =
      3 * Matrix.trace Q * sqNorm y := by
    have hrow : ∀ i : Fin 6, ∑ j : Fin 6, (y i + y j) ^ 2 = 6 * (y i) ^ 2 + sqNorm y := by
      intro i
      have hexp : ∀ j : Fin 6, (y i + y j) ^ 2 = (y i) ^ 2 + (2 * y i) * y j + (y j) ^ 2 :=
        fun _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hysum, mul_zero, add_zero]
      unfold sqNorm; ring
    simp_rw [← Finset.mul_sum, hrow, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold sqNorm; ring
  have htot : ∑ i : Fin 6, ∑ j : Fin 6,
      (Q i i + Q j j + Q i j - Matrix.trace Q / 4) * (y i + y j) ^ 2 =
      12 * (∑ i : Fin 6, Q i i * (y i) ^ 2) + 2 * dot y (Q.mulVec y) - Matrix.trace Q * sqNorm y := by
    have hsplit : ∀ i j : Fin 6,
        (Q i i + Q j j + Q i j - Matrix.trace Q / 4) * (y i + y j) ^ 2 =
        (Q i i * (y i + y j) ^ 2 + Q j j * (y i + y j) ^ 2 + Q i j * (y i + y j) ^ 2) -
        (Matrix.trace Q / 4) * (y i + y j) ^ 2 := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, h2sum, h3sum, h4sum]; ring
  have hdiag : ∑ i : Fin 6, (3 * Q i i - Matrix.trace Q / 4) * (4 * (y i) ^ 2) =
      12 * (∑ i : Fin 6, Q i i * (y i) ^ 2) - Matrix.trace Q * sqNorm y := by
    have hsplit : ∀ i : Fin 6, (3 * Q i i - Matrix.trace Q / 4) * (4 * (y i) ^ 2) =
        12 * (Q i i * (y i) ^ 2) - Matrix.trace Q * (y i) ^ 2 := fun _ => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  rw [hup]
  linarith [h2, hfull, htot, hdiag]

private lemma case_k2_A52Cone {B : Matrix (Fin 5) (Fin 5) ℝ}
    {U0 : Matrix (Fin 5) (Fin 5) ℤ} (hU0 : IsUnit U0.det)
    (hmin : ∀ (k : Fin 3) (U : Matrix (Fin 5) (Fin 5) ℤ), IsUnit U.det →
      trPot5 B 2 U0 ≤ trPot5 B k U) :
    IsInA52Cone B := by
  refine IsInA52Cone.of_mul_unimodular hU0 ?_
  let B0 : Matrix (Fin 5) (Fin 5) ℝ := B * U0.map (Int.cast : ℤ → ℝ)
  let G0 : Matrix (Fin 5) (Fin 5) ℝ := gram B0
  let Q6 : Matrix (Fin 6) (Fin 6) ℝ := B_A52 * G0 * B_A52ᵀ
  have hQsymm : Q6ᵀ = Q6 := by
    dsimp [Q6, G0, gram]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hQrow : ∀ r : Fin 6, ∑ s : Fin 6, Q6 r s = 0 := by
    intro r
    dsimp [Q6]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, B_A52_col_sum_zero j, mul_zero]
  let p : Fin 6 → Fin 6 → ℝ := fun i j =>
    if i < j then Q6 i i + Q6 j j + Q6 i j - Matrix.trace Q6 / 4 else 0
  have hp_nn : ∀ i j : Fin 6, 0 ≤ p i j := by
    intro i j
    dsimp [p]
    split_ifs with hij
    · obtain ⟨σ, hσ0, hσ1⟩ := exists_perm6_send_two (a := (0 : Fin 6)) (b := (1 : Fin 6))
        (by decide) (ne_of_lt hij)
      let V : Matrix (Fin 5) (Fin 5) ℤ := U_A52toD5 * U_A52_perm σ
      have hV : IsUnit V.det := by
        dsimp [V]; rw [Matrix.det_mul]; exact isUnit_U_A52toD5.mul (isUnit_U_A52_perm σ)
      have hUtest : IsUnit (U0 * Vᵀ).det := by
        rw [Matrix.det_mul, Matrix.det_transpose]; exact hU0.mul hV
      have hle := hmin 1 (U0 * Vᵀ) hUtest
      rw [trPot5_right_mul] at hle
      have hconj : (V.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * V.map (Int.cast : ℤ → ℝ) =
          P_canon 2 + ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
            ((1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)) *
            (U_A52_perm σ).map (Int.cast : ℤ → ℝ) := by
        dsimp [V]
        rw [map_intCast_mul, Matrix.transpose_mul]
        calc ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ * (U_A52toD5.map (Int.cast : ℤ → ℝ))ᵀ *
              P_canon 1 * (U_A52toD5.map (Int.cast : ℤ → ℝ) * (U_A52_perm σ).map (Int.cast : ℤ → ℝ))
            = ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
              ((U_A52toD5.map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * U_A52toD5.map (Int.cast : ℤ → ℝ)) *
              (U_A52_perm σ).map (Int.cast : ℤ → ℝ) := by simp [Matrix.mul_assoc]
          _ = ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
              (P_canon 2 + (1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)) *
              (U_A52_perm σ).map (Int.cast : ℤ → ℝ) := by rw [← wall_A52_to_D5]
          _ = ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ * P_canon 2 *
                (U_A52_perm σ).map (Int.cast : ℤ → ℝ) +
              ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
                ((1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)) *
                (U_A52_perm σ).map (Int.cast : ℤ → ℝ) := by
                rw [Matrix.mul_add, Matrix.add_mul]
          _ = P_canon 2 + ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
                ((1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)) *
                (U_A52_perm σ).map (Int.cast : ℤ → ℝ) := by rw [U_A52_perm_preserves_P2 σ]
      rw [hconj, Matrix.mul_add, Matrix.trace_add] at hle
      have htr_nn : 0 ≤ Matrix.trace (G0 * (((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
          ((1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)) *
          (U_A52_perm σ).map (Int.cast : ℤ → ℝ))) := by
        unfold trPot5 at hle
        change Matrix.trace (G0 * P_canon 2) ≤ Matrix.trace (G0 * P_canon 2) + _ at hle
        linarith
      -- Rewrite trace in terms of `Q6 = B_A52 * G0 * B_A52ᵀ` and `R_pair i j`!
      have hMU : M_A52 * ((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ = permMat6 σ * M_A52 := by
        rw [U_A52_perm_cast, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_transpose]
        calc M_A52 * (B_A52ᵀ * (permMat6 σ * M_A52))
            = M_A52 * B_A52ᵀ * permMat6 σ * M_A52 := by simp [Matrix.mul_assoc]
          _ = permMat6 σ * M_A52 := permMat6_mul_M_A52_proj σ
      have hUM : (U_A52_perm σ).map (Int.cast : ℤ → ℝ) * M_A52ᵀ = M_A52ᵀ * (permMat6 σ)ᵀ := by
        have hT := congr_arg Matrix.transpose hMU
        simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using hT
      have htr_eq : Matrix.trace (G0 * (((U_A52_perm σ).map (Int.cast : ℤ → ℝ))ᵀ *
            ((1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)) *
            (U_A52_perm σ).map (Int.cast : ℤ → ℝ))) =
          Matrix.trace (Q6 * R_pair i j) := by
        have hG0 : G0 = M_A52ᵀ * Q6 * M_A52 := by
          dsimp [Q6]
          calc G0 = 1 * G0 * 1 := by simp
            _ = (M_A52ᵀ * B_A52) * G0 * (B_A52ᵀ * M_A52) := by
                  rw [M_A52_T_mul_B_A52, B_A52_T_mul_M_A52]
            _ = M_A52ᵀ * (B_A52 * G0 * B_A52ᵀ) * M_A52 := by simp [Matrix.mul_assoc]
        let R0 : Matrix (Fin 5) (Fin 5) ℝ := (1 / 4 : ℝ) • R_A52Z4.map (Int.cast : ℤ → ℝ)
        let Uσ : Matrix (Fin 5) (Fin 5) ℝ := (U_A52_perm σ).map (Int.cast : ℤ → ℝ)
        calc Matrix.trace (G0 * (Uσᵀ * R0 * Uσ))
            = Matrix.trace ((M_A52ᵀ * Q6 * M_A52) * (Uσᵀ * R0 * Uσ)) := by rw [hG0]
          _ = Matrix.trace (M_A52ᵀ * (Q6 * (M_A52 * Uσᵀ) * R0 * Uσ)) := by simp [Matrix.mul_assoc]
          _ = Matrix.trace ((Q6 * (M_A52 * Uσᵀ) * R0 * Uσ) * M_A52ᵀ) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (Q6 * ((M_A52 * Uσᵀ) * R0 * (Uσ * M_A52ᵀ))) := by simp [Matrix.mul_assoc]
          _ = Matrix.trace (Q6 * ((permMat6 σ * M_A52) * R0 * (M_A52ᵀ * (permMat6 σ)ᵀ))) := by
                rw [hMU, hUM]
          _ = Matrix.trace (Q6 * (permMat6 σ * (M_A52 * R0 * M_A52ᵀ) * (permMat6 σ)ᵀ)) := by
                simp [Matrix.mul_assoc]
          _ = Matrix.trace (Q6 * (permMat6 σ * R_pair 0 1 * (permMat6 σ)ᵀ)) := by
                rw [M_A52_R_A52_M_A52_T_eq_R_pair01]
          _ = Matrix.trace (Q6 * R_pair (σ 0) (σ 1)) := by rw [permMat6_conj_R_pair01]
          _ = Matrix.trace (Q6 * R_pair i j) := by rw [hσ0, hσ1]
      rw [htr_eq, trace_Q_mul_R_pair hQsymm hQrow (ne_of_lt hij)] at htr_nn
      exact htr_nn
    · exact le_rfl
  refine ⟨M_A52, p, M_A52_mulVec_injective, M_A52_mulVec_H0, hp_nn,
    M_A52_mulVec_A53, fun w hw => M_A52_surj_A53 hw, fun y hy => M_A52_surj_H0 hy, fun x => ?_⟩
  have hsum : ∑ q ∈ upperPairs 6, p q.1 q.2 * (M_A52.mulVec x q.1 + M_A52.mulVec x q.2) ^ 2 =
      ∑ q ∈ upperPairs 6, (Q6 q.1 q.1 + Q6 q.2 q.2 + Q6 q.1 q.2 - Matrix.trace Q6 / 4) *
        (M_A52.mulVec x q.1 + M_A52.mulVec x q.2) ^ 2 := by
    refine Finset.sum_congr rfl fun q hq => ?_
    simp [p, mem_upperPairs.mp hq]
  rw [hsum, quad_A52_reconstruct hQsymm hQrow (M_A52_mulVec_H0 x)]
  rw [sqNorm_mulVec_eq_dot_gram]
  change dot x (G0.mulVec x) = dot (M_A52.mulVec x) ((B_A52 * G0 * B_A52ᵀ).mulVec (M_A52.mulVec x))
  calc dot x (G0.mulVec x)
      = dot (B_A52ᵀ.mulVec (M_A52.mulVec x)) (G0.mulVec (B_A52ᵀ.mulVec (M_A52.mulVec x))) := by
          rw [Matrix.mulVec_mulVec, B_A52_T_mul_M_A52, Matrix.one_mulVec]
    _ = dot (M_A52.mulVec x) (B_A52.mulVec (G0.mulVec (B_A52ᵀ.mulVec (M_A52.mulVec x)))) := by
          rw [dot_comm, dot_mulVec, Matrix.transpose_transpose, dot_comm]
    _ = dot (M_A52.mulVec x) ((B_A52 * G0 * B_A52ᵀ).mulVec (M_A52.mulVec x)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ### Part 6: Case `k* = 1` (`P_D5` ⇒ `IsInDnCone`) -/

private lemma M_D5_mulVec_mem_DnDual (z : Fin 5 → ℤ) :
    IsInDnDual (M_D5.mulVec (intCastVec z)) := by
  have hval : ∀ i : Fin 5, M_D5.mulVec (intCastVec z) i =
      (B_D5_Z2_invᵀ.mulVec z i : ℝ) / 2 := by
    intro i
    unfold M_D5 B_D5_inv Matrix.mulVec dotProduct intCastVec
    simp only [Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  have hpar : ∀ i : Fin 5, (B_D5_Z2_invᵀ.mulVec z i) % 2 = (B_D5_Z2_invᵀ.mulVec z 0) % 2 := by
    intro i
    have hdiff : ∀ j : Fin 5, (B_D5_Z2_invᵀ i j - B_D5_Z2_invᵀ 0 j) % 2 = 0 := by
      intro j; fin_cases i <;> fin_cases j <;> decide
    have h2 : 2 ∣ (B_D5_Z2_invᵀ.mulVec z i - B_D5_Z2_invᵀ.mulVec z 0) := by
      have hsum : B_D5_Z2_invᵀ.mulVec z i - B_D5_Z2_invᵀ.mulVec z 0 =
          ∑ j : Fin 5, (B_D5_Z2_invᵀ i j - B_D5_Z2_invᵀ 0 j) * z j := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      rw [hsum]
      refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ (z j)
      exact Int.dvd_of_emod_eq_zero (hdiff j)
    omega
  rcases Int.emod_two_eq_zero_or_one (B_D5_Z2_invᵀ.mulVec z 0) with h0 | h1
  · left; intro i
    have hi : B_D5_Z2_invᵀ.mulVec z i % 2 = 0 := (hpar i).trans h0
    refine ⟨B_D5_Z2_invᵀ.mulVec z i / 2, ?_⟩
    rw [hval i]
    have heq : (2 : ℤ) * (B_D5_Z2_invᵀ.mulVec z i / 2) = B_D5_Z2_invᵀ.mulVec z i := by omega
    have heqR : (2 : ℝ) * ((B_D5_Z2_invᵀ.mulVec z i / 2 : ℤ) : ℝ) = (B_D5_Z2_invᵀ.mulVec z i : ℝ) := by
      exact_mod_cast heq
    linarith
  · right; intro i
    have hi : B_D5_Z2_invᵀ.mulVec z i % 2 = 1 := (hpar i).trans h1
    refine ⟨(B_D5_Z2_invᵀ.mulVec z i - 1) / 2, ?_⟩
    rw [hval i]
    have heq : (2 : ℤ) * ((B_D5_Z2_invᵀ.mulVec z i - 1) / 2) + 1 = B_D5_Z2_invᵀ.mulVec z i := by omega
    have heqR : (2 : ℝ) * (((B_D5_Z2_invᵀ.mulVec z i - 1) / 2 : ℤ) : ℝ) + 1 =
        (B_D5_Z2_invᵀ.mulVec z i : ℝ) := by
      exact_mod_cast heq
    linarith

private lemma M_D5_surj_DnDual {w : Fin 5 → ℝ} (hw : IsInDnDual w) :
    ∃ z : Fin 5 → ℤ, M_D5.mulVec (intCastVec z) = w := by
  have hint : ∀ i : Fin 5, ∃ m : ℤ, (m : ℝ) = B_D5ᵀ.mulVec w i := by
    intro i
    have hrow : ∀ i : Fin 5, B_D5ᵀ.mulVec w i =
        match i with
        | 0 => w 0 + w 1
        | 1 => w 0 - w 1
        | 2 => w 1 - w 2
        | 3 => w 2 - w 3
        | 4 => w 3 - w 4 := by
      intro i'
      fin_cases i' <;> dsimp only <;>
        simp [B_D5, B_D5_Z, Matrix.mulVec, dotProduct, Fin.sum_univ_five, sub_eq_add_neg]
    rw [hrow i]
    rcases hw with hInt | hHalf
    · fin_cases i
      · obtain ⟨a, ha⟩ := hInt 0; obtain ⟨b, hb⟩ := hInt 1; exact ⟨a + b, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hInt 0; obtain ⟨b, hb⟩ := hInt 1; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hInt 1; obtain ⟨b, hb⟩ := hInt 2; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hInt 2; obtain ⟨b, hb⟩ := hInt 3; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hInt 3; obtain ⟨b, hb⟩ := hInt 4; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
    · fin_cases i
      · obtain ⟨a, ha⟩ := hHalf 0; obtain ⟨b, hb⟩ := hHalf 1; exact ⟨a + b + 1, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hHalf 0; obtain ⟨b, hb⟩ := hHalf 1; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hHalf 1; obtain ⟨b, hb⟩ := hHalf 2; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hHalf 2; obtain ⟨b, hb⟩ := hHalf 3; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
      · obtain ⟨a, ha⟩ := hHalf 3; obtain ⟨b, hb⟩ := hHalf 4; exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩
  refine ⟨fun i => Classical.choose (hint i), ?_⟩
  have hvec : intCastVec (fun i => Classical.choose (hint i)) = B_D5ᵀ.mulVec w := by
    funext i; exact Classical.choose_spec (hint i)
  rw [hvec, Matrix.mulVec_mulVec, M_D5_mul_B_D5_transpose, Matrix.one_mulVec]

/-- Sign homomorphism `(Bool, xor) → ({±1}, *)`: `false ↦ 1`, `true ↦ -1`. -/
private def sgnZ (b : Bool) : ℤ := if b then -1 else 1
private def sgnR (b : Bool) : ℝ := if b then -1 else 1

private lemma sgnZ_cast (b : Bool) : (sgnZ b : ℝ) = sgnR b := by
  cases b <;> simp [sgnZ, sgnR]

private lemma sgnR_xor (a b : Bool) : sgnR (xor a b) = sgnR a * sgnR b := by
  cases a <;> cases b <;> norm_num [sgnR]

private lemma sgnR_mul_self (b : Bool) : sgnR b * sgnR b = 1 := by
  cases b <;> norm_num [sgnR]

/-- Signed permutation matrix `Q(τ, ε)` on `Fin 5`: `Q a r = if r = τ a then sgn(ε a) else 0`. -/
private def signedPermZ (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun a r => if r = τ a then sgnZ (ε a) else 0

private def signedPermR (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) : Matrix (Fin 5) (Fin 5) ℝ :=
  (signedPermZ τ ε).map (Int.cast : ℤ → ℝ)

private lemma signedPermR_orth (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) :
    (signedPermR τ ε)ᵀ * signedPermR τ ε = 1 := by
  ext r s
  simp only [Matrix.mul_apply, signedPermR, signedPermZ, Matrix.transpose_apply,
    Matrix.map_apply, Matrix.of_apply, apply_ite, sgnZ_cast, Int.cast_zero]
  rw [Finset.sum_eq_single (τ.symm r)]
  · by_cases h : r = s
    · subst h; simp [sgnR_mul_self]
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  · intro a _ ha
    have hne : r ≠ τ a := fun heq => ha (by rw [heq]; simp)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma signedPermR_mul_transpose (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) :
    signedPermR τ ε * (signedPermR τ ε)ᵀ = 1 :=
  mul_transpose_eq_one_of_transpose_mul (signedPermR_orth τ ε)

/-- Unimodular `D_5`-automorphism `U_B5 τ ε = B_D5⁻¹ * Q(τ, ε) * B_D5 ∈ GL_5(ℤ)`. -/
private def U_B5 (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => ((B_D5_Z2_inv * signedPermZ τ ε * B_D5_Z) i j) / 2

private lemma U_B5_cast (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) :
    (U_B5 τ ε).map (Int.cast : ℤ → ℝ) = B_D5_inv * signedPermR τ ε * B_D5 := by
  have heven : ∀ i j : Fin 5, 2 ∣ (B_D5_Z2_inv * signedPermZ τ ε * B_D5_Z) i j := by
    intro i j
    -- Every column of `B_D5_Z` has even sum; `signedPermZ` preserves parity of sum;
    -- every row of `B_D5_Z2_inv` is constant mod 2!
    have hcol : (∑ r : Fin 5, B_D5_Z r j) % 2 = 0 := by fin_cases j <;> decide
    have hrow : ∀ r : Fin 5, B_D5_Z2_inv i r % 2 = B_D5_Z2_inv i 0 % 2 := by
      intro r; fin_cases i <;> fin_cases r <;> decide
    have h2 : (∑ a : Fin 5, B_D5_Z2_inv i a * (signedPermZ τ ε * B_D5_Z) a j) % 2 = 0 := by
      have h1 : ∀ a : Fin 5, (signedPermZ τ ε * B_D5_Z) a j = sgnZ (ε a) * B_D5_Z (τ a) j := by
        intro a
        simp only [Matrix.mul_apply, signedPermZ, Matrix.of_apply]
        rw [Finset.sum_eq_single (τ a)]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsgn : ∀ b : Bool, (sgnZ b - 1) % 2 = 0 := by intro b; cases b <;> decide
      have hmod : 2 ∣ (∑ a : Fin 5, B_D5_Z2_inv i a * (sgnZ (ε a) * B_D5_Z (τ a) j) -
          B_D5_Z2_inv i 0 * ∑ a : Fin 5, B_D5_Z (τ a) j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun a _ => ?_
        have hdecomp : B_D5_Z2_inv i a * (sgnZ (ε a) * B_D5_Z (τ a) j) -
            B_D5_Z2_inv i 0 * B_D5_Z (τ a) j =
            ((B_D5_Z2_inv i a - B_D5_Z2_inv i 0) * sgnZ (ε a) +
              B_D5_Z2_inv i 0 * (sgnZ (ε a) - 1)) * B_D5_Z (τ a) j := by ring
        rw [hdecomp]
        refine dvd_mul_of_dvd_left (dvd_add ?_ ?_) _
        · exact dvd_mul_of_dvd_left (by have := hrow a; omega) _
        · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (hsgn (ε a))) _
      have hsum_eq : ∑ a : Fin 5, B_D5_Z (τ a) j = ∑ r : Fin 5, B_D5_Z r j :=
        Equiv.sum_comp τ (fun r => B_D5_Z r j)
      simp_rw [h1]
      rw [hsum_eq] at hmod
      have h2col : 2 ∣ B_D5_Z2_inv i 0 * ∑ r : Fin 5, B_D5_Z r j :=
        dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hcol) _
      have htot := dvd_add hmod h2col
      rw [sub_add_cancel] at htot
      exact Int.emod_eq_zero_of_dvd htot
    have hassoc : (B_D5_Z2_inv * signedPermZ τ ε * B_D5_Z) i j =
        ∑ a : Fin 5, B_D5_Z2_inv i a * (signedPermZ τ ε * B_D5_Z) a j := by
      rw [Matrix.mul_assoc]; rfl
    rw [hassoc]
    exact Int.dvd_of_emod_eq_zero h2
  ext i j
  simp only [Matrix.map_apply, U_B5, Matrix.of_apply]
  have h2 := Int.mul_ediv_cancel' (heven i j)
  have h2R : (2 : ℝ) * (((B_D5_Z2_inv * signedPermZ τ ε * B_D5_Z) i j / 2 : ℤ) : ℝ) =
      ((B_D5_Z2_inv * signedPermZ τ ε * B_D5_Z) i j : ℝ) := by exact_mod_cast h2
  have hrhs : (B_D5_inv * signedPermR τ ε * B_D5) i j =
      (1 / 2 : ℝ) * ((B_D5_Z2_inv * signedPermZ τ ε * B_D5_Z) i j : ℝ) := by
    unfold B_D5_inv signedPermR B_D5
    rw [Matrix.smul_mul, Matrix.smul_mul, ← map_intCast_mul, ← map_intCast_mul]
    simp [Matrix.smul_apply, Matrix.map_apply]
  rw [hrhs]; linarith

private lemma isUnit_U_B5 (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) :
    IsUnit (U_B5 τ ε).det := by
  let τ' : Equiv.Perm (Fin 5) := τ⁻¹
  let ε' : Fin 5 → Bool := fun i => ε (τ⁻¹ i)
  have hQT : signedPermR τ' ε' = (signedPermR τ ε)ᵀ := by
    ext r c
    simp only [signedPermR, signedPermZ, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
      τ', ε']
    by_cases h : c = τ.symm r
    · subst h; simp
    · have h' : r ≠ τ c := fun heq => h (by rw [heq]; simp)
      simp [h, h']
  have hcast : ((U_B5 τ ε * U_B5 τ' ε').map (Int.cast : ℤ → ℝ)) = 1 := by
    rw [map_intCast_mul, U_B5_cast, U_B5_cast, hQT]
    calc B_D5_inv * signedPermR τ ε * B_D5 * (B_D5_inv * (signedPermR τ ε)ᵀ * B_D5)
        = B_D5_inv * signedPermR τ ε * (B_D5 * B_D5_inv) * (signedPermR τ ε)ᵀ * B_D5 := by
            simp [Matrix.mul_assoc]
      _ = B_D5_inv * (signedPermR τ ε * (signedPermR τ ε)ᵀ) * B_D5 := by
            rw [B_D5_mul_inv, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [signedPermR_mul_transpose, Matrix.mul_one, B_D5_inv_mul]
  have hmul : U_B5 τ ε * U_B5 τ' ε' = 1 := by
    ext i j
    have h := congr_fun (congr_fun hcast i) j
    simp only [Matrix.map_apply] at h
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq] at h ⊢; exact_mod_cast h
    · simp only [Matrix.one_apply_ne hij] at h ⊢; exact_mod_cast h
  exact isUnit_det_of_right_inv hmul

private lemma U_B5_preserves_P1 (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) :
    ((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * (U_B5 τ ε).map (Int.cast : ℤ → ℝ) =
      P_canon 1 := by
  have hBU : B_D5 * (U_B5 τ ε).map (Int.cast : ℤ → ℝ) = signedPermR τ ε * B_D5 := by
    rw [U_B5_cast]
    calc B_D5 * (B_D5_inv * signedPermR τ ε * B_D5)
        = (B_D5 * B_D5_inv) * signedPermR τ ε * B_D5 := by simp [Matrix.mul_assoc]
      _ = signedPermR τ ε * B_D5 := by rw [B_D5_mul_inv, Matrix.one_mul]
  rw [P1_eq_half_gram_B_D5, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc ((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * (B_D5ᵀ * B_D5) * (U_B5 τ ε).map (Int.cast : ℤ → ℝ)
      = (B_D5 * (U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * (B_D5 * (U_B5 τ ε).map (Int.cast : ℤ → ℝ)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (signedPermR τ ε * B_D5)ᵀ * (signedPermR τ ε * B_D5) := by rw [hBU]
    _ = B_D5ᵀ * ((signedPermR τ ε)ᵀ * signedPermR τ ε) * B_D5 := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = B_D5ᵀ * B_D5 := by rw [signedPermR_orth, Matrix.mul_one]

/-- Trace of `H * (Qᵀ * R * Q)` for a signed permutation `Q = signedPermR τ ε`. -/
private lemma trace_H_mul_conj_signedPerm (H R : Matrix (Fin 5) (Fin 5) ℝ)
    (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool) :
    Matrix.trace (H * ((signedPermR τ ε)ᵀ * R * signedPermR τ ε)) =
      ∑ a : Fin 5, ∑ b : Fin 5, sgnR (ε a) * sgnR (ε b) * H (τ a) (τ b) * R b a := by
  let Q : Matrix (Fin 5) (Fin 5) ℝ := signedPermR τ ε
  have hcyc : Matrix.trace (H * (Qᵀ * R * Q)) = Matrix.trace ((Q * H * Qᵀ) * R) := by
    calc Matrix.trace (H * (Qᵀ * R * Q))
        = Matrix.trace ((H * Qᵀ * R) * Q) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Q * (H * Qᵀ * R)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q * H * Qᵀ) * R) := by simp [Matrix.mul_assoc]
  rw [hcyc]
  have hQHQ : ∀ a b : Fin 5, (Q * H * Qᵀ) a b = sgnR (ε a) * sgnR (ε b) * H (τ a) (τ b) := by
    intro a b
    simp only [Matrix.mul_apply, Q, signedPermR, signedPermZ, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.of_apply, apply_ite, sgnZ_cast, Int.cast_zero]
    rw [Finset.sum_eq_single (τ b)]
    · rw [Finset.sum_eq_single (τ a)]
      · simp; ring
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hQHQ]

/-- Canonical edge-signing patterns on `K_4` (using `false = +1, true = -1`) corresponding to
`R_std_2a`, `R_std_2b`, and `R_std_2c`. -/
private def canonPat4 : Fin 3 → Fin 4 → Fin 4 → Bool
  | 0, a, b => a != b
  | 1, a, b => (a != b) && !((a == 0 && b == 1) || (a == 1 && b == 0))
  | 2, a, b => (a != b) && ((a == 3) || (b == 3))

private lemma canonPat4_symm (c : Fin 3) (x y : Fin 4) :
    canonPat4 c x y = canonPat4 c y x := by
  fin_cases c <;> fin_cases x <;> fin_cases y <;> decide

/-- Every symmetric edge-signing of `K_4` lies in the `B_4`-orbit of `canonPat4 c` for some
`c ∈ {0, 1, 2}` (constructive 8-branch proof, zero search!). -/
private lemma exists_B4_orbit_rep (g : Fin 4 → Fin 4 → Bool) (hg : ∀ a b, g a b = g b a) :
    ∃ (c : Fin 3) (π : Equiv.Perm (Fin 4)) (δ : Fin 4 → Bool),
      ∀ a b : Fin 4, a ≠ b → xor (xor (canonPat4 c (π a) (π b)) (δ a)) (δ b) = g a b := by
  let d : Fin 4 → Bool := ![false, !(g 0 1), !(g 0 2), !(g 0 3)]
  let g1 : Fin 4 → Fin 4 → Bool := fun a b => xor (xor (g a b) (d a)) (d b)
  have hg1_01 : g1 0 1 = true := by dsimp [g1, d]; cases g 0 1 <;> decide
  have hg1_02 : g1 0 2 = true := by dsimp [g1, d]; cases g 0 2 <;> decide
  have hg1_03 : g1 0 3 = true := by dsimp [g1, d]; cases g 0 3 <;> decide
  have hgoal_of : ∀ (c : Fin 3) (π : Equiv.Perm (Fin 4)) (δ : Fin 4 → Bool),
      (∀ a b : Fin 4, a < b → xor (xor (canonPat4 c (π a) (π b)) (δ a)) (δ b) = g a b) →
      ∀ a b : Fin 4, a ≠ b → xor (xor (canonPat4 c (π a) (π b)) (δ a)) (δ b) = g a b := by
    intro c π δ hlt a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt a b h
    · rw [canonPat4_symm, hg a b, ← hlt b a h]
      cases canonPat4 c (π b) (π a) <;> cases δ a <;> cases δ b <;> rfl
  have hfrom_g1 : ∀ (c : Fin 3) (π : Equiv.Perm (Fin 4)) (e : Fin 4 → Bool),
      (∀ a b : Fin 4, a < b → xor (xor (canonPat4 c (π a) (π b)) (e a)) (e b) = g1 a b) →
      ∃ (c' : Fin 3) (π' : Equiv.Perm (Fin 4)) (δ : Fin 4 → Bool),
        ∀ a b : Fin 4, a ≠ b → xor (xor (canonPat4 c' (π' a) (π' b)) (δ a)) (δ b) = g a b := by
    intro c π e h
    refine ⟨c, π, fun a => xor (e a) (d a), hgoal_of c π _ fun a b hab => ?_⟩
    have h1 := h a b hab
    dsimp [g1] at h1
    revert h1
    generalize canonPat4 c (π a) (π b) = x
    generalize e a = ea; generalize e b = eb
    generalize d a = da; generalize d b = db; generalize g a b = gab
    cases x <;> cases ea <;> cases eb <;> cases da <;> cases db <;> cases gab <;> decide
  cases h12 : g1 1 2 <;> cases h13 : g1 1 3 <;> cases h23 : g1 2 3
  · -- (false, false, false): triangle {1,2,3} is all +1 -> c = 2, swap 0 and 3
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![3, 1, 2, 0] (by decide)
    have hπ : ∀ x : Fin 4, π x = ![3, 1, 2, 0] x := fun _ => rfl
    exact hfrom_g1 2 π (fun _ => false) fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; rw [hπ, hπ]; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])
  · -- (false, false, true): (1,2) and (1,3) are +1 -> flip vertex 1, c = 1, π = id
    exact hfrom_g1 1 1 ![false, true, false, false] fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])
  · -- (false, true, false): (1,2) and (2,3) are +1 -> flip vertex 2, c = 1, π = ![0,2,1,3]
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0, 2, 1, 3] (by decide)
    have hπ : ∀ x : Fin 4, π x = ![0, 2, 1, 3] x := fun _ => rfl
    exact hfrom_g1 1 π ![false, false, true, false] fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; rw [hπ, hπ]; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])
  · -- (false, true, true): only (1,2) is +1 -> c = 1, π = ![2,0,1,3]
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 0, 1, 3] (by decide)
    have hπ : ∀ x : Fin 4, π x = ![2, 0, 1, 3] x := fun _ => rfl
    exact hfrom_g1 1 π (fun _ => false) fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; rw [hπ, hπ]; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])
  · -- (true, false, false): (1,3) and (2,3) are +1 -> flip vertex 3, c = 1, π = ![0,2,3,1]
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![0, 2, 3, 1] (by decide)
    have hπ : ∀ x : Fin 4, π x = ![0, 2, 3, 1] x := fun _ => rfl
    exact hfrom_g1 1 π ![false, false, false, true] fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; rw [hπ, hπ]; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])
  · -- (true, false, true): only (1,3) is +1 -> c = 1, π = ![2,0,3,1]
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 0, 3, 1] (by decide)
    have hπ : ∀ x : Fin 4, π x = ![2, 0, 3, 1] x := fun _ => rfl
    exact hfrom_g1 1 π (fun _ => false) fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; rw [hπ, hπ]; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])
  · -- (true, true, false): only (2,3) is +1 -> c = 1, π = ![2,3,0,1]
    let π : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 3, 0, 1] (by decide)
    have hπ : ∀ x : Fin 4, π x = ![2, 3, 0, 1] x := fun _ => rfl
    exact hfrom_g1 1 π (fun _ => false) fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; rw [hπ, hπ]; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])
  · -- (true, true, true): all edges -1 -> c = 0, π = id
    exact hfrom_g1 0 1 (fun _ => false) fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        first | (exfalso; revert hab; decide) |
          (dsimp only; simp [canonPat4, hg1_01, hg1_02, hg1_03, h12, h13, h23])

private lemma exists_perm5_antitone (s : Fin 5 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≤ j → s (σ j) ≤ s (σ i) := by
  let Φ : Equiv.Perm (Fin 5) → ℝ := fun σ => ∑ i : Fin 5, (i.val : ℝ) * s (σ i)
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin 5))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ Φ hne
  refine ⟨σ, fun i j hij => ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hle : Φ σ ≤ Φ (σ * Equiv.swap i j) := hmin _ (Finset.mem_univ _)
    have hdiff : Φ (σ * Equiv.swap i j) - Φ σ =
        ((i.val : ℝ) - (j.val : ℝ)) * (s (σ j) - s (σ i)) := by
      dsimp [Φ]
      rw [← Finset.sum_sub_distrib]
      have hneij : i ≠ j := ne_of_lt hlt
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 5)))]
      · rw [Finset.sum_insert (by simp [hneij]), Finset.sum_singleton]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    have hneg : (i.val : ℝ) - (j.val : ℝ) < 0 := by
      have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hlt
      linarith
    nlinarith

/-- Elementary 5-vertex degree-sequence lemma: any nonnegative `s : Fin 5 → ℝ` satisfying
`s k ≤ ∑ i ≠ k, s i` for all `k` is the row-sum vector of a symmetric nonnegative
zero-diagonal `5 × 5` matrix `c`. -/
private lemma exists_nonneg_symm_rowSum_5 {s : Fin 5 → ℝ}
    (hnn : ∀ i : Fin 5, 0 ≤ s i)
    (htri : ∀ k : Fin 5, s k ≤ ∑ i ∈ Finset.univ.erase k, s i) :
    ∃ c : Fin 5 → Fin 5 → ℝ,
      (∀ i j, 0 ≤ c i j) ∧ (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧
      ∀ i : Fin 5, ∑ j : Fin 5, c i j = s i := by
  obtain ⟨σ, hσ⟩ := exists_perm5_antitone s
  let a : Fin 5 → ℝ := fun i => s (σ i)
  have ha_nn : ∀ i : Fin 5, 0 ≤ a i := fun i => hnn (σ i)
  have ha01 : a 1 ≤ a 0 := hσ 0 1 (by decide)
  have ha12 : a 2 ≤ a 1 := hσ 1 2 (by decide)
  have ha23 : a 3 ≤ a 2 := hσ 2 3 (by decide)
  have ha34 : a 4 ≤ a 3 := hσ 3 4 (by decide)
  have ha0_le : a 0 ≤ a 1 + a 2 + a 3 + a 4 := by
    have h := htri (σ 0)
    have hsum : ∑ i : Fin 5, a i = ∑ i : Fin 5, s i := Equiv.sum_comp σ s
    have hsum1 : ∑ i : Fin 5, s i = s (σ 0) + ∑ i ∈ Finset.univ.erase (σ 0), s i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (σ 0))).symm
    rw [Fin.sum_univ_five] at hsum
    dsimp [a] at hsum ⊢
    linarith
  let E : ℝ := a 1 + a 2 + a 3 + a 4 - a 0
  let c12 : ℝ := min (a 2) (E / 2)
  let E1 : ℝ := E / 2 - c12
  let c34 : ℝ := min (a 4) E1
  let c13 : ℝ := E1 - c34
  let c01 : ℝ := a 1 - c12 - c13
  let c02 : ℝ := a 2 - c12
  let c03 : ℝ := a 3 - c13 - c34
  let c04 : ℝ := a 4 - c34
  have hE_nn : 0 ≤ E := by dsimp [E]; linarith
  have hc12_nn : 0 ≤ c12 := le_min (ha_nn 2) (by linarith)
  have hE1_nn : 0 ≤ E1 := by dsimp [E1, c12]; linarith [min_le_right (a 2) (E / 2)]
  have hc34_nn : 0 ≤ c34 := le_min (ha_nn 4) hE1_nn
  have hc13_nn : 0 ≤ c13 := by dsimp [c13, c34]; linarith [min_le_right (a 4) E1]
  have hc02_nn : 0 ≤ c02 := by dsimp [c02, c12]; linarith [min_le_left (a 2) (E / 2)]
  have hc04_nn : 0 ≤ c04 := by dsimp [c04, c34]; linarith [min_le_left (a 4) E1]
  have hc01_nn : 0 ≤ c01 := by
    dsimp [c01, c13, E1]
    rcases le_or_gt (a 2) (E / 2) with h1 | h1
    · have hc12_eq : c12 = a 2 := min_eq_left h1
      rcases le_or_gt (a 4) (E / 2 - a 2) with h2 | h2
      · have hc34_eq : c34 = a 4 := by dsimp [c34, E1]; rw [hc12_eq]; exact min_eq_left h2
        dsimp [E] at h1 h2 ⊢; linarith
      · have hc34_eq : c34 = E / 2 - a 2 := by
          dsimp [c34, E1]; rw [hc12_eq]; exact min_eq_right (le_of_lt h2)
        linarith
    · have hc12_eq : c12 = E / 2 := min_eq_right (le_of_lt h1)
      have hE1_0 : E1 = 0 := by dsimp [E1]; linarith
      have hc34_0 : c34 = 0 := by dsimp [c34]; rw [hE1_0]; exact min_eq_right (ha_nn 4)
      dsimp [E] at h1 ⊢; linarith
  have hc03_nn : 0 ≤ c03 := by
    dsimp [c03, c13, E1]
    rcases le_or_gt (a 2) (E / 2) with h1 | h1
    · have hc12_eq : c12 = a 2 := min_eq_left h1
      dsimp [E] at h1 ⊢; linarith
    · have hc12_eq : c12 = E / 2 := min_eq_right (le_of_lt h1)
      linarith [ha_nn 3]
  let c' : Matrix (Fin 5) (Fin 5) ℝ :=
    !![  0, c01, c02, c03, c04;
       c01,   0, c12, c13,   0;
       c02, c12,   0,   0,   0;
       c03, c13,   0,   0, c34;
       c04,   0,   0, c34,   0]
  have hc'_nn : ∀ u v : Fin 5, 0 ≤ c' u v := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [c'] <;> assumption
  have hc'_symm : ∀ u v : Fin 5, c' u v = c' v u := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [c']
  have hc'_diag : ∀ u : Fin 5, c' u u = 0 := by
    intro u
    fin_cases u <;> simp [c']
  refine ⟨fun i j => c' (σ.symm i) (σ.symm j),
    fun i j => hc'_nn _ _, fun i j => hc'_symm _ _, fun i => hc'_diag _, ?_⟩
  · intro i
    rw [← Equiv.sum_comp σ (fun j => c' (σ.symm i) (σ.symm j))]
    have hcomp : ∑ j : Fin 5, c' (σ.symm i) (σ.symm (σ j)) = ∑ v : Fin 5, c' (σ.symm i) v :=
      Finset.sum_congr rfl fun j _ => by rw [Equiv.symm_apply_apply]
    rw [hcomp]
    have hrow : ∀ u : Fin 5, ∑ v : Fin 5, c' u v = a u := by
      intro u
      rw [Fin.sum_univ_five]
      fin_cases u <;> simp [c', c01, c02, c03, c04, c13, E1, E] <;> ring
    rw [hrow (σ.symm i)]
    dsimp [a]
    rw [Equiv.apply_symm_apply]

private lemma case_k1_DnCone {B : Matrix (Fin 5) (Fin 5) ℝ}
    {U0 : Matrix (Fin 5) (Fin 5) ℤ} (hU0 : IsUnit U0.det)
    (hmin : ∀ (k : Fin 3) (U : Matrix (Fin 5) (Fin 5) ℤ), IsUnit U.det →
      trPot5 B 1 U0 ≤ trPot5 B k U) :
    IsInDnCone B := by
  refine IsInDnCone.of_mul_unimodular hU0 ?_
  let B0 : Matrix (Fin 5) (Fin 5) ℝ := B * U0.map (Int.cast : ℤ → ℝ)
  let G0 : Matrix (Fin 5) (Fin 5) ℝ := gram B0
  let H : Matrix (Fin 5) (Fin 5) ℝ := B_D5 * G0 * B_D5ᵀ
  have hHsymm : ∀ i j : Fin 5, H j i = H i j := by
    have hT : Hᵀ = H := by
      dsimp [H, G0, gram]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    intro i j
    have := congr_arg (fun A : Matrix (Fin 5) (Fin 5) ℝ => A i j) hT
    simpa [Matrix.transpose_apply] using this
  -- General wall-crossing consequence for any `B_5`-conjugate of the 4 standard `D_5` walls
  have hwall_nonneg : ∀ (U : Matrix (Fin 5) (Fin 5) ℤ) (k : Fin 3) (Rstd : Matrix (Fin 5) (Fin 5) ℝ),
      IsUnit U.det →
      P_canon 1 + B_D5ᵀ * Rstd * B_D5 =
        (U.map (Int.cast : ℤ → ℝ))ᵀ * P_canon k * U.map (Int.cast : ℤ → ℝ) →
      ∀ (τ : Equiv.Perm (Fin 5)) (ε : Fin 5 → Bool),
        0 ≤ ∑ a : Fin 5, ∑ b : Fin 5, sgnR (ε a) * sgnR (ε b) * H (τ a) (τ b) * Rstd b a := by
    intro U k Rstd hU hwall τ ε
    let V : Matrix (Fin 5) (Fin 5) ℤ := U * U_B5 τ ε
    have hV : IsUnit V.det := by
      dsimp [V]; rw [Matrix.det_mul]; exact hU.mul (isUnit_U_B5 τ ε)
    have hUtest : IsUnit (U0 * Vᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact hU0.mul hV
    have hle := hmin k (U0 * Vᵀ) hUtest
    rw [trPot5_right_mul] at hle
    have hBU : B_D5 * (U_B5 τ ε).map (Int.cast : ℤ → ℝ) = signedPermR τ ε * B_D5 := by
      rw [U_B5_cast]
      calc B_D5 * (B_D5_inv * signedPermR τ ε * B_D5)
          = (B_D5 * B_D5_inv) * signedPermR τ ε * B_D5 := by simp [Matrix.mul_assoc]
        _ = signedPermR τ ε * B_D5 := by rw [B_D5_mul_inv, Matrix.one_mul]
    have hUBT : ((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * B_D5ᵀ = B_D5ᵀ * (signedPermR τ ε)ᵀ := by
      have hT := congr_arg Matrix.transpose hBU
      simpa [Matrix.transpose_mul] using hT
    have hconj : (V.map (Int.cast : ℤ → ℝ))ᵀ * P_canon k * V.map (Int.cast : ℤ → ℝ) =
        P_canon 1 + B_D5ᵀ * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε) * B_D5 := by
      dsimp [V]
      rw [map_intCast_mul, Matrix.transpose_mul]
      calc ((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * (U.map (Int.cast : ℤ → ℝ))ᵀ * P_canon k *
            (U.map (Int.cast : ℤ → ℝ) * (U_B5 τ ε).map (Int.cast : ℤ → ℝ))
          = ((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ *
              ((U.map (Int.cast : ℤ → ℝ))ᵀ * P_canon k * U.map (Int.cast : ℤ → ℝ)) *
              (U_B5 τ ε).map (Int.cast : ℤ → ℝ) := by simp [Matrix.mul_assoc]
        _ = ((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * (P_canon 1 + B_D5ᵀ * Rstd * B_D5) *
              (U_B5 τ ε).map (Int.cast : ℤ → ℝ) := by rw [← hwall]
        _ = ((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * P_canon 1 * (U_B5 τ ε).map (Int.cast : ℤ → ℝ) +
            (((U_B5 τ ε).map (Int.cast : ℤ → ℝ))ᵀ * B_D5ᵀ) * Rstd *
              (B_D5 * (U_B5 τ ε).map (Int.cast : ℤ → ℝ)) := by
              rw [Matrix.mul_add, Matrix.add_mul]; simp [Matrix.mul_assoc]
        _ = P_canon 1 + B_D5ᵀ * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε) * B_D5 := by
              rw [U_B5_preserves_P1, hUBT, hBU]; simp [Matrix.mul_assoc]
    rw [hconj, Matrix.mul_add, Matrix.trace_add] at hle
    have htr_nn : 0 ≤ Matrix.trace (G0 * (B_D5ᵀ * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε) * B_D5)) := by
      unfold trPot5 at hle
      change Matrix.trace (G0 * P_canon 1) ≤ Matrix.trace (G0 * P_canon 1) + _ at hle
      linarith
    have htr_H : Matrix.trace (G0 * (B_D5ᵀ * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε) * B_D5)) =
        Matrix.trace (H * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε)) := by
      dsimp [H]
      calc Matrix.trace (G0 * (B_D5ᵀ * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε) * B_D5))
          = Matrix.trace ((G0 * B_D5ᵀ * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε)) * B_D5) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.trace (B_D5 * (G0 * B_D5ᵀ * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((B_D5 * G0 * B_D5ᵀ) * ((signedPermR τ ε)ᵀ * Rstd * signedPermR τ ε)) := by
              simp [Matrix.mul_assoc]
    rw [htr_H, trace_H_mul_conj_signedPerm] at htr_nn
    exact htr_nn
  -- Define diagonal slack `s i := H i i - ∑ j ≠ i, |H i j|`
  let s : Fin 5 → ℝ := fun i => H i i - ∑ j ∈ Finset.univ.erase i, |H i j|
  -- Step 1: Prove `0 ≤ s i` for all `i : Fin 5` from `wall_D5_1`
  have hs_nn : ∀ i : Fin 5, 0 ≤ s i := by
    classical
    intro i
    let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 i
    let ε : Fin 5 → Bool := fun a =>
      if a = 0 then false else decide (H i (τ a) < 0)
    have h1 := hwall_nonneg U_D5_1 1 ((1 / 8 : ℝ) • R_std_1Z8.map (Int.cast : ℤ → ℝ))
      isUnit_U_D5_1 wall_D5_1 τ ε
    have hterm : ∀ b : Fin 5, b ≠ 0 → sgnR (ε b) * H i (τ b) = |H i (τ b)| := by
      intro b hb
      dsimp [ε, sgnR]
      simp only [hb, ↓reduceIte]
      by_cases hlt : H i (τ b) < 0
      · simp only [hlt, decide_true, ↓reduceIte]
        rw [abs_of_neg hlt]; ring
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_nonneg (not_lt.mp hlt)]; ring
    have hexpand : ∑ a : Fin 5, ∑ b : Fin 5,
        sgnR (ε a) * sgnR (ε b) * H (τ a) (τ b) *
          ((1 / 8 : ℝ) • R_std_1Z8.map (Int.cast : ℤ → ℝ)) b a =
        (1 / 2 : ℝ) * (H (τ 0) (τ 0) -
          (sgnR (ε 1) * H (τ 0) (τ 1) + sgnR (ε 2) * H (τ 0) (τ 2) +
           sgnR (ε 3) * H (τ 0) (τ 3) + sgnR (ε 4) * H (τ 0) (τ 4))) := by
      have hε0 : sgnR (ε 0) = 1 := by simp [ε, sgnR]
      simp only [Fin.sum_univ_five, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        R_std_1Z8, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, hε0,
        hHsymm (τ 0) (τ 1), hHsymm (τ 0) (τ 2), hHsymm (τ 0) (τ 3), hHsymm (τ 0) (τ 4)]
      ring
    rw [hexpand] at h1
    have hτ0 : τ 0 = i := by simp [τ]
    rw [hτ0, hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide), hterm 4 (by decide)] at h1
    have hsum_abs : ∑ j ∈ Finset.univ.erase i, |H i j| =
        |H i (τ 1)| + |H i (τ 2)| + |H i (τ 3)| + |H i (τ 4)| := by
      have htot : ∑ a : Fin 5, |H i (τ a)| = ∑ j : Fin 5, |H i j| :=
        Equiv.sum_comp τ (fun j => |H i j|)
      have htot' : ∑ j : Fin 5, |H i j| = |H i i| + ∑ j ∈ Finset.univ.erase i, |H i j| :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [Fin.sum_univ_five, hτ0] at htot
      linarith
    dsimp [s]
    linarith
  -- Step 2: Prove `s k ≤ ∑ i ≠ k, s i` for all `k : Fin 5` from `wall_D5_2a/2b/2c` + `B_4` orbit!
  have hs_tri : ∀ k : Fin 5, s k ≤ ∑ i ∈ Finset.univ.erase k, s i := by
    classical
    intro k
    let τ0 : Equiv.Perm (Fin 5) := Equiv.swap 4 k
    have hτ0_4 : τ0 4 = k := by simp [τ0]
    let g : Fin 4 → Fin 4 → Bool := fun a b =>
      decide (0 ≤ H (τ0 a.castSucc) (τ0 b.castSucc))
    have hg_symm : ∀ a b : Fin 4, g a b = g b a := fun a b => by
      dsimp [g]; rw [hHsymm]
    obtain ⟨c, π, δ, hrep⟩ := exists_B4_orbit_rep g hg_symm
    -- Lift `π⁻¹` to `Fin 5` fixing `4`, so `τ (a.castSucc) = τ0 ((π⁻¹ a).castSucc)` and `τ 4 = k`
    let π5 : Equiv.Perm (Fin 5) :=
      { toFun := fun x => if h : x.val < 4 then (π.symm ⟨x.val, h⟩).castSucc else 4
        invFun := fun x => if h : x.val < 4 then (π ⟨x.val, h⟩).castSucc else 4
        left_inv := fun x => by
          by_cases h : x.val < 4
          · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta]
            ext; simp [Equiv.apply_symm_apply]
          · have hx4 : x = 4 := by ext; omega
            subst hx4; simp
        right_inv := fun x => by
          by_cases h : x.val < 4
          · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta]
            ext; simp [Equiv.symm_apply_apply]
          · have hx4 : x = 4 := by ext; omega
            subst hx4; simp }
    let τ : Equiv.Perm (Fin 5) := τ0 * π5
    let ε : Fin 5 → Bool := fun x => if h : x.val < 4 then δ (π.symm ⟨x.val, h⟩) else false
    -- Choose the wall corresponding to `c ∈ {0, 1, 2}` (`2a`, `2b`, `2c`), normalized by scale factor
    have hcanon_nn : 0 ≤ ∑ a : Fin 4, H (τ a.castSucc) (τ a.castSucc) - H (τ 4) (τ 4) +
        ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a,
          sgnR (ε a.castSucc) * sgnR (ε b.castSucc) * sgnR (canonPat4 c a b) *
            H (τ a.castSucc) (τ b.castSucc) := by
      have hmain : ∀ (U : Matrix (Fin 5) (Fin 5) ℤ) (k' : Fin 3) (RZ8 : Matrix (Fin 5) (Fin 5) ℤ)
          (sc : ℝ), 0 < sc →
          IsUnit U.det →
          P_canon 1 + B_D5ᵀ * ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) * B_D5 =
            (U.map (Int.cast : ℤ → ℝ))ᵀ * P_canon k' * U.map (Int.cast : ℤ → ℝ) →
          (∀ a : Fin 4, ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) a.castSucc a.castSucc = sc) →
          ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) 4 4 = -sc →
          (∀ a : Fin 4, ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) a.castSucc 4 = 0 ∧
            ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) 4 a.castSucc = 0) →
          (∀ a b : Fin 4, a ≠ b →
            ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) b.castSucc a.castSucc =
              sc * sgnR (canonPat4 c a b)) →
          0 ≤ ∑ a : Fin 4, H (τ a.castSucc) (τ a.castSucc) - H (τ 4) (τ 4) +
            ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a,
              sgnR (ε a.castSucc) * sgnR (ε b.castSucc) * sgnR (canonPat4 c a b) *
                H (τ a.castSucc) (τ b.castSucc) := by
        intro U k' RZ8 sc hsc hU hwall hdiag h44 hzero hoff
        have hnn := hwall_nonneg U k' ((1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)) hU hwall τ ε
        set R : Matrix (Fin 5) (Fin 5) ℝ := (1 / 8 : ℝ) • RZ8.map (Int.cast : ℤ → ℝ)
        have h4last : (Fin.last 4 : Fin 5) = 4 := rfl
        have hsplit : ∑ a : Fin 5, ∑ b : Fin 5, sgnR (ε a) * sgnR (ε b) * H (τ a) (τ b) * R b a =
            sc * (∑ a : Fin 4, H (τ a.castSucc) (τ a.castSucc) - H (τ 4) (τ 4) +
              ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a,
                sgnR (ε a.castSucc) * sgnR (ε b.castSucc) * sgnR (canonPat4 c a b) *
                  H (τ a.castSucc) (τ b.castSucc)) := by
          rw [Fin.sum_univ_castSucc, h4last]
          have hlast : ∑ b : Fin 5, sgnR (ε 4) * sgnR (ε b) * H (τ 4) (τ b) * R b 4 =
              -sc * H (τ 4) (τ 4) := by
            rw [Fin.sum_univ_castSucc, h4last]
            have h0 : ∑ b : Fin 4, sgnR (ε 4) * sgnR (ε b.castSucc) *
                H (τ 4) (τ b.castSucc) * R b.castSucc 4 = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              rw [(hzero b).1, mul_zero]
            rw [h0, zero_add, sgnR_mul_self, one_mul, h44]; ring
          have hfirst : ∑ a : Fin 4, ∑ b : Fin 5,
              sgnR (ε a.castSucc) * sgnR (ε b) * H (τ a.castSucc) (τ b) * R b a.castSucc =
              ∑ a : Fin 4, (sc * H (τ a.castSucc) (τ a.castSucc) +
                ∑ b ∈ Finset.univ.erase a,
                  sc * (sgnR (ε a.castSucc) * sgnR (ε b.castSucc) * sgnR (canonPat4 c a b) *
                    H (τ a.castSucc) (τ b.castSucc))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fin.sum_univ_castSucc, h4last]
            have h4 : sgnR (ε a.castSucc) * sgnR (ε 4) * H (τ a.castSucc) (τ 4) *
                R 4 a.castSucc = 0 := by
              rw [(hzero a).2, mul_zero]
            rw [h4, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            congr 1
            · rw [sgnR_mul_self, one_mul, hdiag a]; ring
            · refine Finset.sum_congr rfl fun b hb => ?_
              have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
              rw [hoff a b hba]; ring
          rw [hlast, hfirst, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp_rw [← Finset.mul_sum]
          ring
        rw [hsplit] at hnn
        nlinarith
      fin_cases c
      · exact hmain U_D5_2a 2 R_std_2aZ8 (1 / 8) (by norm_num) isUnit_U_D5_2a wall_D5_2a
          (fun a => by fin_cases a <;> simp [R_std_2aZ8])
          (by simp [R_std_2aZ8])
          (fun a => by fin_cases a <;> simp [R_std_2aZ8])
          (fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd rfl hab | simp [R_std_2aZ8, canonPat4, sgnR])
      · exact hmain U_D5_2b 1 R_std_2bZ8 (1 / 4) (by norm_num) isUnit_U_D5_2b wall_D5_2b
          (fun a => by fin_cases a <;> (simp [R_std_2bZ8]; norm_num))
          (by simp [R_std_2bZ8]; norm_num)
          (fun a => by fin_cases a <;> simp [R_std_2bZ8])
          (fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd rfl hab | (simp [R_std_2bZ8, canonPat4, sgnR]; norm_num))
      · exact hmain U_D5_2c 0 R_std_2cZ8 (1 / 4) (by norm_num) isUnit_U_D5_2c wall_D5_2c
          (fun a => by fin_cases a <;> (simp [R_std_2cZ8]; norm_num))
          (by simp [R_std_2cZ8]; norm_num)
          (fun a => by fin_cases a <;> simp [R_std_2cZ8])
          (fun a b hab => by
            fin_cases a <;> fin_cases b <;>
              first | exact absurd rfl hab | (simp [R_std_2cZ8, canonPat4, sgnR]; norm_num))
    -- Simplify every off-diagonal term to `-|H (τ a) (τ b)|` using `hrep`!
    have hoff_eq : ∀ a : Fin 4, ∀ b ∈ Finset.univ.erase a,
        sgnR (ε a.castSucc) * sgnR (ε b.castSucc) * sgnR (canonPat4 c a b) *
          H (τ a.castSucc) (τ b.castSucc) = -|H (τ a.castSucc) (τ b.castSucc)| := by
      intro a b hb
      have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
      have hτa : τ a.castSucc = τ0 (π.symm a).castSucc := by
        simp [τ, π5, Fin.val_castSucc, a.isLt]
      have hτb : τ b.castSucc = τ0 (π.symm b).castSucc := by
        simp [τ, π5, Fin.val_castSucc, b.isLt]
      have hεa : ε a.castSucc = δ (π.symm a) := by
        simp [ε, Fin.val_castSucc, a.isLt]
      have hεb : ε b.castSucc = δ (π.symm b) := by
        simp [ε, Fin.val_castSucc, b.isLt]
      rw [hτa, hτb, hεa, hεb]
      have hne' : π.symm a ≠ π.symm b := fun h => hab (π.symm.injective h)
      have hbit := hrep (π.symm a) (π.symm b) hne'
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hbit
      have hsgn_eq : sgnR (δ (π.symm a)) * sgnR (δ (π.symm b)) * sgnR (canonPat4 c a b) =
          sgnR (g (π.symm a) (π.symm b)) := by
        rw [← hbit, sgnR_xor, sgnR_xor]; ring
      rw [hsgn_eq]
      dsimp [g, sgnR]
      by_cases hnn' : 0 ≤ H (τ0 (π.symm a).castSucc) (τ0 (π.symm b).castSucc)
      · simp only [hnn', decide_true, ↓reduceIte]
        rw [abs_of_nonneg hnn']; ring
      · simp only [hnn', decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [abs_of_neg (not_le.mp hnn')]; ring
    have hτ4 : τ 4 = k := by
      have : π5 4 = 4 := by simp [π5]
      simp [τ, this, hτ0_4]
    -- Relate the Fin-4 sums over `τ a.castSucc` to `Finset.univ.erase k`!
    have hbij_erase : ∀ f : Fin 5 → ℝ,
        ∑ a : Fin 4, f (τ a.castSucc) = ∑ i ∈ Finset.univ.erase k, f i := by
      intro f
      have htot : ∑ x : Fin 5, f (τ x) = ∑ i : Fin 5, f i := Equiv.sum_comp τ f
      rw [Fin.sum_univ_castSucc, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
      have h4eq : (Fin.last 4 : Fin 5) = 4 := rfl
      rw [h4eq, hτ4] at htot
      linarith
    have hdiag_sum : ∑ a : Fin 4, H (τ a.castSucc) (τ a.castSucc) =
        ∑ i ∈ Finset.univ.erase k, H i i := hbij_erase (fun i => H i i)
    have hoff_sum : ∑ a : Fin 4, ∑ b ∈ Finset.univ.erase a,
        sgnR (ε a.castSucc) * sgnR (ε b.castSucc) * sgnR (canonPat4 c a b) *
          H (τ a.castSucc) (τ b.castSucc) =
        -(∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, |H i j|) := by
      have h1 : ∀ a : Fin 4, ∑ b ∈ Finset.univ.erase a,
          sgnR (ε a.castSucc) * sgnR (ε b.castSucc) * sgnR (canonPat4 c a b) *
            H (τ a.castSucc) (τ b.castSucc) =
          -(∑ b ∈ Finset.univ.erase a, |H (τ a.castSucc) (τ b.castSucc)|) := by
        intro a
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (hoff_eq a)
      simp_rw [h1, Finset.sum_neg_distrib]
      congr 1
      have hinner : ∀ a : Fin 4, ∑ b ∈ Finset.univ.erase a, |H (τ a.castSucc) (τ b.castSucc)| =
          ∑ j ∈ (Finset.univ.erase k).erase (τ a.castSucc), |H (τ a.castSucc) j| := by
        intro a
        have htot := hbij_erase (fun j => |H (τ a.castSucc) j|)
        have hmem : τ a.castSucc ∈ Finset.univ.erase k := by
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rw [← hτ4]
          exact fun heq => Fin.castSucc_ne_last a (τ.injective heq)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ hmem] at htot
        linarith
      simp_rw [hinner]
      exact hbij_erase (fun i => ∑ j ∈ (Finset.univ.erase k).erase i, |H i j|)
    rw [hdiag_sum, hτ4, hoff_sum] at hcanon_nn
    -- Exact cancellation: `∑_{i ≠ k} s i - s k = ∑_{i ≠ k} H i i - H k k - ∑_{i ≠ k} ∑_{j ≠ k, i} |H i j|`!
    have hs_diff : ∑ i ∈ Finset.univ.erase k, s i - s k =
        ∑ i ∈ Finset.univ.erase k, H i i - H k k -
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase k).erase i, |H i j| := by
      dsimp [s]
      rw [Finset.sum_sub_distrib]
      have hsplit : ∀ i ∈ Finset.univ.erase k,
          ∑ j ∈ Finset.univ.erase i, |H i j| =
            |H i k| + ∑ j ∈ (Finset.univ.erase k).erase i, |H i j| := by
        intro i hi
        have hik : k ≠ i := (Finset.mem_erase.mp hi).1.symm
        have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩
        rw [← Finset.add_sum_erase _ _ hkmem]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      have hsymm_k : ∑ i ∈ Finset.univ.erase k, |H i k| = ∑ j ∈ Finset.univ.erase k, |H k j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hHsymm]
      linarith
    linarith
  -- Step 3: Apply the 5-vertex degree-sequence lemma to `s`!
  obtain ⟨c, hc_nn, hc_symm, hc_diag, hc_row⟩ := exists_nonneg_symm_rowSum_5 hs_nn hs_tri
  let d : Fin 5 → Fin 5 → ℝ := fun i j => |H i j| + c i j
  let pPlus : Fin 5 → Fin 5 → ℝ := fun i j => (d i j + H i j) / 2
  let pMinus : Fin 5 → Fin 5 → ℝ := fun i j => (d i j - H i j) / 2
  refine ⟨M_D5, pPlus, pMinus, isUnit_det_M_D5, ?_, M_D5_mulVec_mem_DnDual,
    fun w hw => M_D5_surj_DnDual hw, fun x => ?_⟩
  · intro i j
    dsimp [pPlus, pMinus, d]
    have habs1 : -|H i j| ≤ H i j := neg_abs_le (H i j)
    have habs2 : H i j ≤ |H i j| := le_abs_self (H i j)
    have hcij := hc_nn i j
    constructor <;> linarith
  · let y : Fin 5 → ℝ := M_D5.mulVec x
    have hquad_H : sqNorm (B0.mulVec x) = dot y (H.mulVec y) := by
      rw [sqNorm_mulVec_eq_dot_gram]
      change dot x (G0.mulVec x) = dot (M_D5.mulVec x) ((B_D5 * G0 * B_D5ᵀ).mulVec (M_D5.mulVec x))
      calc dot x (G0.mulVec x)
          = dot (B_D5ᵀ.mulVec (M_D5.mulVec x)) (G0.mulVec (B_D5ᵀ.mulVec (M_D5.mulVec x))) := by
              rw [Matrix.mulVec_mulVec, B_D5_transpose_mul_M_D5, Matrix.one_mulVec]
        _ = dot (M_D5.mulVec x) (B_D5.mulVec (G0.mulVec (B_D5ᵀ.mulVec (M_D5.mulVec x)))) := by
              rw [dot_comm, dot_mulVec, Matrix.transpose_transpose, dot_comm]
        _ = dot (M_D5.mulVec x) ((B_D5 * G0 * B_D5ᵀ).mulVec (M_D5.mulVec x)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hquad_H]
    -- Show `∑_{i < j} (pPlus i j (y_i + y_j)^2 + pMinus i j (y_i - y_j)^2) = yᵀ H y`
    let F : Fin 5 → Fin 5 → ℝ := fun i j =>
      if i = j then 0 else pPlus i j * (y i + y j) ^ 2 + pMinus i j * (y i - y j) ^ 2
    have hup : ∑ p ∈ upperPairs 5,
        (pPlus p.1 p.2 * (y p.1 + y p.2) ^ 2 + pMinus p.1 p.2 * (y p.1 - y p.2) ^ 2) =
        ∑ p ∈ upperPairs 5, F p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      simp [F, hne]
    have hd_symm : ∀ i j : Fin 5, d j i = d i j := fun i j => by
      dsimp [d]; rw [hHsymm, hc_symm j i]
    have h2 := two_mul_sum_upperPairs F
      (fun i j => by
        by_cases h : i = j
        · subst h; simp [F]
        · have h' : j ≠ i := Ne.symm h
          simp only [F, h, h', ↓reduceIte, pPlus, pMinus, hd_symm, hHsymm]; ring)
      (fun i => by simp [F])
    have hterm : ∀ i j : Fin 5, i ≠ j →
        F i j = d i j * (y i) ^ 2 + d i j * (y j) ^ 2 + 2 * (y i * (H i j * y j)) := by
      intro i j hij
      simp only [F, hij, ↓reduceIte, pPlus, pMinus]
      ring
    have hdouble : ∑ i : Fin 5, ∑ j : Fin 5, F i j = 2 * dot y (H.mulVec y) := by
      have hsplit : ∀ i : Fin 5, ∑ j : Fin 5, F i j =
          ∑ j ∈ Finset.univ.erase i, (d i j * (y i) ^ 2 + d i j * (y j) ^ 2 +
            2 * (y i * (H i j * y j))) := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [F, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => hterm i j (Finset.ne_of_mem_erase hj).symm
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hd_row : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i, d i j = H i i := by
        intro i
        dsimp [d]
        rw [Finset.sum_add_distrib]
        have hc_er : ∑ j ∈ Finset.univ.erase i, c i j = s i := by
          have h := hc_row i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hc_diag i, zero_add] at h
          exact h
        rw [hc_er]
        dsimp [s]; ring
      have ha : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, d i j * (y i) ^ 2 =
          ∑ i : Fin 5, H i i * (y i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hd_row i]
      have hb : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, d i j * (y j) ^ 2 =
          ∑ i : Fin 5, H i i * (y i) ^ 2 := by
        have hrew : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i, d i j * (y j) ^ 2 =
            ∑ j : Fin 5, if i = j then 0 else d i j * (y j) ^ 2 := by
          intro i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun j hj => by simp [(Finset.ne_of_mem_erase hj).symm]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        have hrew2 : ∑ i ∈ Finset.univ.erase j, (if i = j then 0 else d i j * (y j) ^ 2) =
            (∑ i ∈ Finset.univ.erase j, d j i) * (y j) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Finset.ne_of_mem_erase hi, hd_symm j i]
        rw [hrew2, hd_row j]
      have hc : ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, 2 * (y i * (H i j * y j)) =
          2 * dot y (H.mulVec y) - 2 * ∑ i : Fin 5, H i i * (y i) ^ 2 := by
        have hrow : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i, 2 * (y i * (H i j * y j)) =
            2 * (y i * ∑ j : Fin 5, H i j * y j) - 2 * (H i i * (y i) ^ 2) := by
          intro i
          rw [← Finset.add_sum_erase (f := fun j => H i j * y j) _ (Finset.mem_univ i)]
          simp_rw [← Finset.mul_sum]; ring
        simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [ha, hb, hc]; ring
    change dot y (H.mulVec y) = ∑ p ∈ upperPairs 5,
      (pPlus p.1 p.2 * (y p.1 + y p.2) ^ 2 + pMinus p.1 p.2 * (y p.1 - y p.2) ^ 2)
    rw [hup]
    linarith

/-! ### Part 7: Unconditional 5D Classification, 5D Banaszczyk & Flatness, and Universal Phase Transition -/

/-- **Korkine–Zolotareff (1877) / Voronoi (1908) 5D Perfect-Cone Classification:**
Every invertible 5D lattice basis `B : Matrix (Fin 5) (Fin 5) ℝ` lies in one of the three
perfect Voronoi cones `V(A_5)` (Voronoi's first kind), `V(D_5)`, or `V(A_5^2)`. -/
theorem exists_five_dim_perfect_cone {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : IsUnit B.det) :
    IsVoronoiFirstKind B ∨ IsInDnCone B ∨ IsInA52Cone B := by
  obtain ⟨k0, U0, hU0, hmin⟩ := exists_min_trPot5 hB
  fin_cases k0
  · exact Or.inl (case_k0_voronoiFirstKind hU0 hmin)
  · exact Or.inr (Or.inl (case_k1_DnCone hU0 hmin))
  · exact Or.inr (Or.inr (case_k2_A52Cone hU0 hmin))

/-- **Unconditional 5D Banaszczyk Transference Theorem:**
For EVERY full-rank 5D lattice `Λ = B ℤ⁵`, `μ(Λ)² λ₁(Λ^*)² ≤ 5 / 4`. -/
theorem banaszczyk_5D {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ 5 / 4 :=
  banaszczyk_5D_of_three_cones hB (exists_five_dim_perfect_cone hB)

/-- **Unconditional 5D Banaszczyk Transference Product Bound:**
For EVERY full-rank 5D lattice `Λ = B ℤ⁵`, `μ(Λ) λ₁(Λ^*) ≤ √5 / 2`. -/
theorem banaszczyk_transferenceProduct_5D {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : IsUnit B.det) :
    transferenceProduct B ≤ Real.sqrt 5 / 2 :=
  banaszczyk_transferenceProduct_5D_of_three_cones hB (exists_five_dim_perfect_cone hB)

/-- **Unconditional 5D Ellipsoidal Flatness Bound (`Flt(B_2^5) ≤ √5`):**
Every `ℤ⁵`-free ellipsoid `A(B_2^5) + c` has lattice width at most `√5`. -/
theorem ellipsoid_flatness_5D {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : IsUnit A.det)
    {c : Fin 5 → ℝ} (hfree : IsIntFreeEllipsoid A c) :
    ellipsoidLatticeWidth A ≤ Real.sqrt 5 :=
  ellipsoid_flatness_5D_of_three_cones hA hfree (exists_five_dim_perfect_cone (isUnit_det_inv hA))

/-- Every invertible 1D lattice trivially admits an obtuse superbase. -/
theorem exists_obtuseSuperbase_1D {B : Matrix (Fin 1) (Fin 1) ℝ} (_hB : IsUnit B.det) :
    IsVoronoiFirstKind B := by
  refine ⟨1, by simp, ⟨⟨superbaseVec (B * (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ)),
    superbaseVec_succ _, sum_superbaseVec _, ?_⟩⟩⟩
  rw [map_intCast_one, Matrix.mul_one]
  have h1 : superbaseVec B 1 = basisVec B 0 := superbaseVec_succ B 0
  intro i j hij
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 0, 1 =>
    rw [superbaseVec_zero, h1, Fin.sum_univ_one, dot_neg_left, dot_self_eq_sqNorm]
    linarith [sqNorm_nonneg (basisVec B 0)]
  | 1, 0 =>
    rw [superbaseVec_zero, h1, Fin.sum_univ_one, dot_neg_right, dot_self_eq_sqNorm]
    linarith [sqNorm_nonneg (basisVec B 0)]
  | 1, 1 => exact absurd rfl hij

/-- **Unconditional 1D Banaszczyk Transference Theorem:**
For every invertible 1D lattice `Λ = B ℤ`, `μ(Λ)² λ₁(Λ^*)² ≤ 1 / 4`. -/
theorem banaszczyk_1D {B : Matrix (Fin 1) (Fin 1) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ (1 : ℝ) / 4 := by
  have h := isVoronoiFirstKind_transference_le (by omega) hB (exists_obtuseSuperbase_1D hB)
  norm_num at h
  exact h

/-- **Unconditional 1D Banaszczyk Transference Product Bound:** `μ(Λ) λ₁(Λ^*) ≤ 1 / 2`. -/
theorem banaszczyk_transferenceProduct_1D {B : Matrix (Fin 1) (Fin 1) ℝ} (hB : IsUnit B.det) :
    transferenceProduct B ≤ Real.sqrt 1 / 2 := by
  simpa using isVoronoiFirstKind_transferenceProduct_le (by omega) hB (exists_obtuseSuperbase_1D hB)

/-- **Unconditional 1D Ellipsoidal Flatness Bound:** every `ℤ`-free 1D ellipsoid has width `≤ 1`. -/
theorem ellipsoid_flatness_1D {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : IsUnit A.det)
    {c : Fin 1 → ℝ} (hfree : IsIntFreeEllipsoid A c) :
    ellipsoidLatticeWidth A ≤ Real.sqrt 1 := by
  have h1 := ellipsoidLatticeWidth_le_two_transference (by omega) hA hfree
  have h2 := banaszczyk_transferenceProduct_1D (isUnit_det_inv hA)
  linarith

/-- **Universal All-Dimension Sharp Banaszczyk Phase Transition (`n ≤ 5` vs `n ≥ 6`):**
For every positive dimension `n ≥ 1`, the sharp transference bound
`μ(Λ) λ₁(Λ^*) ≤ √n / 2` holds for all full-rank `n`-dimensional lattices `Λ`
if and only if `n ≤ 5`. -/
theorem banaszczyk_phase_transition_iff {n : ℕ} (hn : 0 < n) :
    (∀ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B.det →
      transferenceProduct B ≤ Real.sqrt (n : ℝ) / 2) ↔ n ≤ 5 := by
  constructor
  · intro hall
    by_contra hgt
    have hn6 : 6 ≤ n := by omega
    obtain ⟨B, hB, _, hstrict, _, _⟩ := exists_lattice_beats_sqrt_n_div_2 hn6
    have hle := hall B hB
    linarith
  · intro hle B hB
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simpa using banaszczyk_transferenceProduct_1D hB
    · simpa using banaszczyk_transferenceProduct_2D hB
    · simpa using banaszczyk_transferenceProduct_3D hB
    · have h4 := banaszczyk_transferenceProduct_4D hB
      have hsq4 : Real.sqrt (4 : ℝ) / 2 = 1 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      simpa [hsq4] using h4
    · simpa using banaszczyk_transferenceProduct_5D hB

/-- **Universal All-Dimension Sharp Ellipsoidal Flatness Phase Transition (`n ≤ 5` vs `n ≥ 6`):**
For every positive dimension `n ≥ 1`, every `ℤ^n`-free ellipsoid has lattice width at most `√n`
if and only if `n ≤ 5`. -/
theorem ellipsoid_flatness_phase_transition_iff {n : ℕ} (hn : 0 < n) :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ), IsUnit A.det →
      IsIntFreeEllipsoid A c → ellipsoidLatticeWidth A ≤ Real.sqrt (n : ℝ)) ↔ n ≤ 5 := by
  constructor
  · intro hall
    by_contra hgt
    have hn6 : 6 ≤ n := by omega
    obtain ⟨A, c, hA, hfree, hstrict⟩ := exists_ellipsoid_flatness_gt_sqrt_n hn6
    have hle := hall A c hA hfree
    linarith
  · intro hle A c hA hfree
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simpa using ellipsoid_flatness_1D hA hfree
    · simpa using ellipsoid_flatness_2D hA hfree
    · simpa using ellipsoid_flatness_3D hA hfree
    · have h4 := ellipsoid_flatness_4D hA hfree
      have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simpa [hsq4] using h4
    · simpa using ellipsoid_flatness_5D hA hfree

end BanaszczykTransference
