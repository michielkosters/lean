module

public import BanaszczykTransference.FosterTrace

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### 1. Superbase vectors, Selling potential, and superbase permutation matrices -/

/-- Superbase vectors `(v_0, v_1, ..., v_n)` associated to a lattice basis `B`:
`v_0 = -∑_j b_j` and `v_{j+1} = b_j`. -/
def superbaseVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Fin (n + 1) → (Fin n → ℝ) :=
  Fin.cons (-(∑ j : Fin n, basisVec B j)) (basisVec B)

lemma superbaseVec_succ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    superbaseVec B j.succ = basisVec B j :=
  Fin.cons_succ _ _ j

lemma superbaseVec_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    superbaseVec B 0 = -(∑ j : Fin n, basisVec B j) :=
  Fin.cons_zero _ _

lemma sum_superbaseVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin (n + 1), superbaseVec B i = 0 := by
  rw [Fin.sum_univ_succ, superbaseVec_zero]
  simp_rw [superbaseVec_succ]
  abel

/-- Selling potential `Φ(B) = ∑_{i=0}^n ‖v_i‖²`. -/
def sellingPotential {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin (n + 1), sqNorm (superbaseVec B i)

lemma sellingPotential_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    sellingPotential B =
      sqNorm (-(∑ j : Fin n, basisVec B j)) + ∑ j : Fin n, sqNorm (basisVec B j) := by
  unfold sellingPotential
  rw [Fin.sum_univ_succ, superbaseVec_zero]
  simp_rw [superbaseVec_succ]

/-- Unimodular matrix `P_σ ∈ GL_n(ℤ)` inducing a permutation `σ` of the superbase
`(v_0, v_1, ..., v_n) ↦ (v_{σ(0)}, v_{σ(1)}, ..., v_{σ(n)})`. -/
def superbasePermMat {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if σ j.succ = i.succ then 1 else 0) - (if σ j.succ = 0 then 1 else 0)

lemma basisVec_mul_superbasePermMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    basisVec (B * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)) j = superbaseVec B (σ j.succ) := by
  funext r
  simp only [basisVec, Matrix.mul_apply, Matrix.map_apply, superbasePermMat, Matrix.of_apply]
  cases h : σ j.succ using Fin.cases with
  | zero =>
    rw [superbaseVec_zero]
    simp only [(Fin.succ_ne_zero _).symm, ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_one,
      mul_neg, mul_one, Pi.neg_apply, Finset.sum_apply, Finset.sum_neg_distrib]
    rfl
  | succ k =>
    rw [superbaseVec_succ]
    have hk0 : k.succ ≠ 0 := Fin.succ_ne_zero k
    rw [Finset.sum_eq_single k]
    · simp [hk0, basisVec]
    · intro i _ hik
      have hne : k.succ ≠ i.succ := fun heq => hik (Fin.succ_injective _ heq).symm
      simp [hk0, hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk

lemma superbaseVec_mul_superbasePermMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    superbaseVec (B * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)) i = superbaseVec B (σ i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [superbaseVec_zero]
    have hsucc : ∑ j : Fin n, basisVec (B * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)) j =
        ∑ j : Fin n, superbaseVec B (σ j.succ) :=
      Finset.sum_congr rfl fun j _ => basisVec_mul_superbasePermMat B σ j
    rw [hsucc]
    have htot : superbaseVec B (σ 0) + ∑ j : Fin n, superbaseVec B (σ j.succ) = 0 := by
      rw [← Fin.sum_univ_succ (f := fun k => superbaseVec B (σ k)), Equiv.sum_comp σ,
        sum_superbaseVec]
    exact (eq_neg_of_add_eq_zero_left htot).symm
  · rw [superbaseVec_succ]
    exact basisVec_mul_superbasePermMat B σ j

lemma superbasePermMat_mul_symm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    superbasePermMat σ * superbasePermMat σ.symm = 1 := by
  -- Evaluate on `1 : Matrix (Fin n) (Fin n) ℝ` and compare columns!
  have hcast : ((superbasePermMat σ * superbasePermMat σ.symm).map (Int.cast : ℤ → ℝ)) = 1 := by
    rw [map_intCast_mul]
    ext r j
    have h1 := basisVec_mul_superbasePermMat
      ((1 : Matrix (Fin n) (Fin n) ℝ) * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)) σ.symm j
    rw [Matrix.one_mul] at h1
    have h2 : superbaseVec ((1 : Matrix (Fin n) (Fin n) ℝ) * (superbasePermMat σ).map (Int.cast : ℤ → ℝ))
        (σ.symm j.succ) = superbaseVec (1 : Matrix (Fin n) (Fin n) ℝ) j.succ := by
      rw [superbaseVec_mul_superbasePermMat, Equiv.apply_symm_apply]
    rw [Matrix.one_mul] at h2
    have h3 : basisVec ((superbasePermMat σ).map (Int.cast : ℤ → ℝ) *
        (superbasePermMat σ.symm).map (Int.cast : ℤ → ℝ)) j =
        basisVec (1 : Matrix (Fin n) (Fin n) ℝ) j := by
      rw [h1, h2, superbaseVec_succ]
    exact congr_fun h3 r
  ext i j
  have h := congr_fun (congr_fun hcast i) j
  simp only [Matrix.map_apply] at h
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq] at h ⊢
    exact_mod_cast h
  · simp only [Matrix.one_apply_ne hij] at h ⊢
    exact_mod_cast h

lemma isUnit_det_superbasePermMat {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    IsUnit (superbasePermMat σ).det := by
  have hdet : (superbasePermMat σ).det * (superbasePermMat σ.symm).det = 1 := by
    have := congr_arg Matrix.det (superbasePermMat_mul_symm σ)
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_exists_inv.mpr ⟨(superbasePermMat σ.symm).det, hdet⟩

lemma sellingPotential_mul_superbasePermMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    sellingPotential (B * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)) = sellingPotential B := by
  unfold sellingPotential
  simp_rw [superbaseVec_mul_superbasePermMat]
  exact Equiv.sum_comp σ (fun i => sqNorm (superbaseVec B i))

/-! ### 2. Existence of a global Selling-potential minimizer in any dimension -/

/-- For every invertible basis `B : Matrix (Fin n) (Fin n) ℝ`, there exists a unimodular
matrix `U0 ∈ GL_n(ℤ)` minimizing `sellingPotential (B * U)` over all `U ∈ GL_n(ℤ)`. -/
theorem exists_min_sellingPotential {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    ∃ U0 : Matrix (Fin n) (Fin n) ℤ, IsUnit U0.det ∧
      ∀ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det →
        sellingPotential (B * U0.map (Int.cast : ℤ → ℝ)) ≤
          sellingPotential (B * U.map (Int.cast : ℤ → ℝ)) := by
  let R0 : ℝ := sellingPotential B
  let K : Set (Matrix (Fin n) (Fin n) ℤ) :=
    { U : Matrix (Fin n) (Fin n) ℤ | IsUnit U.det ∧
        sellingPotential (B * U.map (Int.cast : ℤ → ℝ)) ≤ R0 }
  have h1K : (1 : Matrix (Fin n) (Fin n) ℤ) ∈ K := by
    refine ⟨by simp, ?_⟩
    rw [map_intCast_one, Matrix.mul_one]
  let F : Set (Fin n → ℤ) := { z : Fin n → ℤ | sqNorm (latticePoint B z) ≤ R0 }
  have hFfin : F.Finite := by
    have hball := finite_lattice_points_in_ball hB 0 R0
    refine hball.subset fun z hz => ?_
    simpa [F, sqNorm_neg] using hz
  -- Embed `K` into `(Fin n → F)` via columns!
  have hKsub : K ⊆ { U : Matrix (Fin n) (Fin n) ℤ | ∀ j : Fin n, (fun i => U i j) ∈ F } := by
    intro U hU j
    show sqNorm (latticePoint B (fun i => U i j)) ≤ R0
    have hcol : latticePoint B (fun i => U i j) =
        basisVec (B * U.map (Int.cast : ℤ → ℝ)) j := by
      funext r
      simp [latticePoint, Matrix.mulVec, dotProduct, intCastVec, basisVec, Matrix.mul_apply]
    rw [hcol, ← superbaseVec_succ]
    have hle : sqNorm (superbaseVec (B * U.map (Int.cast : ℤ → ℝ)) j.succ) ≤
        sellingPotential (B * U.map (Int.cast : ℤ → ℝ)) :=
      Finset.single_le_sum (fun i _ => sqNorm_nonneg _) (Finset.mem_univ j.succ)
    exact le_trans hle hU.2
  have hcolsFin : ({ U : Matrix (Fin n) (Fin n) ℤ | ∀ j : Fin n, (fun i => U i j) ∈ F }).Finite := by
    have hpi : (Set.pi Set.univ (fun _ : Fin n => F)).Finite := Set.Finite.pi fun _ => hFfin
    refine (hpi.image (fun (cols : Fin n → Fin n → ℤ) => Matrix.of fun i j => cols j i)).subset ?_
    intro U hU
    refine ⟨fun j i => U i j, fun j _ => hU j, ?_⟩
    ext i j; rfl
  have hKfin : K.Finite := hcolsFin.subset hKsub
  let f : Matrix (Fin n) (Fin n) ℤ → ℝ := fun U => sellingPotential (B * U.map (Int.cast : ℤ → ℝ))
  have hFne : hKfin.toFinset.Nonempty := ⟨1, hKfin.mem_toFinset.mpr h1K⟩
  obtain ⟨U0, hU0F, hU0min⟩ := Finset.exists_min_image hKfin.toFinset f hFne
  have hU0K : U0 ∈ K := hKfin.mem_toFinset.mp hU0F
  refine ⟨U0, hU0K.1, fun U hU => ?_⟩
  by_cases hle : f U ≤ R0
  · exact hU0min U (hKfin.mem_toFinset.mpr ⟨hU, hle⟩)
  · exact le_trans hU0K.2 (le_of_not_ge hle)

/-! ### 3. Unconditional Selling Reduction in 2D and 3D -/

/-- **2D Selling/Lagrange Reduction:** Every invertible 2D lattice admits an obtuse superbase. -/
theorem exists_obtuseSuperbase_2D {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det) :
    IsVoronoiFirstKind B := by
  obtain ⟨U0, hU0, hmin⟩ := exists_min_sellingPotential hB
  let B0 : Matrix (Fin 2) (Fin 2) ℝ := B * U0.map (Int.cast : ℤ → ℝ)
  refine ⟨U0, hU0, ⟨⟨superbaseVec B0, superbaseVec_succ B0, sum_superbaseVec B0, ?_⟩⟩⟩
  intro i j hij
  by_contra hpos
  push Not at hpos
  -- Pick a permutation `σ` of `Fin 3` with `σ 1 = i` and `σ 2 = j`
  let S1 : Finset (Fin 3) := (Finset.univ.erase i).erase j
  have hS1ne : S1.Nonempty := by
    have hcard : S1.card = 1 := by
      have h1 : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      dsimp [S1]
      rw [Finset.card_erase_of_mem hjmem, h1]
    exact Finset.card_pos.mp (by omega)
  let k : Fin 3 := S1.min' hS1ne
  have hkS1 : k ∈ S1 := Finset.min'_mem S1 hS1ne
  have hk_ne_j : k ≠ j := (Finset.mem_erase.mp hkS1).1
  have hk_ne_i : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkS1).2).1
  let f : Fin 3 → Fin 3 := ![k, i, j]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals first | exact absurd hab hk_ne_i | exact absurd hab hk_ne_j |
      exact absurd hab.symm hk_ne_i | exact absurd hab.symm hk_ne_j |
      exact absurd hab hij | exact absurd hab.symm hij
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ1 : σ (Fin.succ 0) = i := rfl
  have hσ2 : σ (Fin.succ 1) = j := rfl
  let B1 : Matrix (Fin 2) (Fin 2) ℝ := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
  have hpot1 : sellingPotential B1 = sellingPotential B0 :=
    sellingPotential_mul_superbasePermMat B0 σ
  have hdot12 : 0 < dot (basisVec B1 0) (basisVec B1 1) := by
    have h0 : basisVec B1 0 = superbaseVec B0 i := by
      rw [← superbaseVec_succ, superbaseVec_mul_superbasePermMat, hσ1]
    have h1 : basisVec B1 1 = superbaseVec B0 j := by
      rw [← superbaseVec_succ, superbaseVec_mul_superbasePermMat, hσ2]
    rw [h0, h1]
    exact hpos
  -- Flip sign of the second basis vector: `Uflip = !![1, 0; 0, -1]` (det = -1)
  let Uflip : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
  have hUflip : IsUnit Uflip.det := by
    have hdet : Uflip.det = -1 := by decide
    rw [hdet]
    exact isUnit_iff_exists_inv.mpr ⟨-1, by norm_num⟩
  let Unew : Matrix (Fin 2) (Fin 2) ℤ := U0 * superbasePermMat σ * Uflip
  have hUnew : IsUnit Unew.det := by
    dsimp [Unew]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hU0.mul (isUnit_det_superbasePermMat σ)).mul hUflip
  let B2 : Matrix (Fin 2) (Fin 2) ℝ := B * Unew.map (Int.cast : ℤ → ℝ)
  have hB2 : B2 = B1 * Uflip.map (Int.cast : ℤ → ℝ) := by
    simp [B2, B1, B0, Unew, map_intCast_mul, Matrix.mul_assoc]
  have hb0 : basisVec B2 0 = basisVec B1 0 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_two, Uflip]
  have hb1 : basisVec B2 1 = -basisVec B1 1 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_two, Uflip]
  have hdrop : sellingPotential B2 = sellingPotential B1 - 4 * dot (basisVec B1 0) (basisVec B1 1) := by
    rw [sellingPotential_eq, sellingPotential_eq]
    simp only [Fin.sum_univ_two, hb0, hb1]
    have hneg1 : -(basisVec B1 0 + -basisVec B1 1) = basisVec B1 1 - basisVec B1 0 := by abel
    rw [hneg1, sqNorm_sub, sqNorm_neg (basisVec B1 0 + basisVec B1 1), sqNorm_add, sqNorm_neg,
      dot_comm (basisVec B1 1) (basisVec B1 0)]
    ring
  have hle := hmin Unew hUnew
  linarith

/-- **3D Selling Reduction:** Every invertible 3D lattice admits an obtuse superbase. -/
theorem exists_obtuseSuperbase_3D {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit B.det) :
    IsVoronoiFirstKind B := by
  obtain ⟨U0, hU0, hmin⟩ := exists_min_sellingPotential hB
  let B0 : Matrix (Fin 3) (Fin 3) ℝ := B * U0.map (Int.cast : ℤ → ℝ)
  refine ⟨U0, hU0, ⟨⟨superbaseVec B0, superbaseVec_succ B0, sum_superbaseVec B0, ?_⟩⟩⟩
  intro i j hij
  by_contra hpos
  push Not at hpos
  -- Pick the two remaining indices `k, l` in `Fin 4 \ {i, j}`
  let S2 : Finset (Fin 4) := (Finset.univ.erase i).erase j
  have hS2card : S2.card = 2 := by
    have h1 : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    dsimp [S2]
    rw [Finset.card_erase_of_mem hjmem, h1]
  have hS2ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  let k : Fin 4 := S2.min' hS2ne
  have hkS2 : k ∈ S2 := Finset.min'_mem S2 hS2ne
  have hS1ne : (S2.erase k).Nonempty := by
    have hcard : (S2.erase k).card = 1 := by
      rw [Finset.card_erase_of_mem hkS2, hS2card]
    exact Finset.card_pos.mp (by omega)
  let l : Fin 4 := (S2.erase k).min' hS1ne
  have hlS1 : l ∈ S2.erase k := Finset.min'_mem (S2.erase k) hS1ne
  have hlk : l ≠ k := (Finset.mem_erase.mp hlS1).1
  have hlS2 : l ∈ S2 := (Finset.mem_erase.mp hlS1).2
  have hkj : k ≠ j := (Finset.mem_erase.mp hkS2).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hkS2).2).1
  have hlj : l ≠ j := (Finset.mem_erase.mp hlS2).1
  have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hlS2).2).1
  let f : Fin 4 → Fin 4 := ![k, i, j, l]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals first | exact absurd hab hki | exact absurd hab hkj | exact absurd hab hlk.symm |
      exact absurd hab.symm hki | exact absurd hab.symm hkj | exact absurd hab.symm hlk.symm |
      exact absurd hab hij | exact absurd hab.symm hij |
      exact absurd hab hli | exact absurd hab.symm hli |
      exact absurd hab hlj | exact absurd hab.symm hlj
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ1 : σ (Fin.succ 0) = i := rfl
  have hσ2 : σ (Fin.succ 1) = j := rfl
  let B1 : Matrix (Fin 3) (Fin 3) ℝ := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
  have hpot1 : sellingPotential B1 = sellingPotential B0 :=
    sellingPotential_mul_superbasePermMat B0 σ
  have hdot12 : 0 < dot (basisVec B1 0) (basisVec B1 1) := by
    have h0 : basisVec B1 0 = superbaseVec B0 i := by
      rw [← superbaseVec_succ, superbaseVec_mul_superbasePermMat, hσ1]
    have h1 : basisVec B1 1 = superbaseVec B0 j := by
      rw [← superbaseVec_succ, superbaseVec_mul_superbasePermMat, hσ2]
    rw [h0, h1]
    exact hpos
  -- 3D Selling move: `(b_0, b_1, b_2) ↦ (-b_0, b_1, b_2 + b_0)`, `Uflip = !![-1, 0, 1; 0, 1, 0; 0, 0, 1]`
  let Uflip : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 1; 0, 1, 0; 0, 0, 1]
  have hUflip : IsUnit Uflip.det := by
    have hdet : Uflip.det = -1 := by decide
    rw [hdet]
    exact isUnit_iff_exists_inv.mpr ⟨-1, by norm_num⟩
  let Unew : Matrix (Fin 3) (Fin 3) ℤ := U0 * superbasePermMat σ * Uflip
  have hUnew : IsUnit Unew.det := by
    dsimp [Unew]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hU0.mul (isUnit_det_superbasePermMat σ)).mul hUflip
  let B2 : Matrix (Fin 3) (Fin 3) ℝ := B * Unew.map (Int.cast : ℤ → ℝ)
  have hB2 : B2 = B1 * Uflip.map (Int.cast : ℤ → ℝ) := by
    simp [B2, B1, B0, Unew, map_intCast_mul, Matrix.mul_assoc]
  have hb0 : basisVec B2 0 = -basisVec B1 0 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_three, Uflip]
  have hb1 : basisVec B2 1 = basisVec B1 1 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_three, Uflip]
  have hb2 : basisVec B2 2 = basisVec B1 0 + basisVec B1 2 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_three, Uflip]
  have hdrop : sellingPotential B2 = sellingPotential B1 - 2 * dot (basisVec B1 0) (basisVec B1 1) := by
    rw [sellingPotential_eq, sellingPotential_eq]
    simp only [Fin.sum_univ_three, hb0, hb1, hb2]
    have hv0_new : -(-basisVec B1 0 + basisVec B1 1 + (basisVec B1 0 + basisVec B1 2)) =
        -(basisVec B1 1 + basisVec B1 2) := by abel
    rw [hv0_new, sqNorm_neg (basisVec B1 1 + basisVec B1 2),
      sqNorm_neg (basisVec B1 0 + basisVec B1 1 + basisVec B1 2), sqNorm_neg (basisVec B1 0)]
    rw [sqNorm_add (basisVec B1 1) (basisVec B1 2),
      sqNorm_add (basisVec B1 0) (basisVec B1 2),
      sqNorm_add (basisVec B1 0 + basisVec B1 1) (basisVec B1 2),
      sqNorm_add (basisVec B1 0) (basisVec B1 1),
      dot_add_left]
    ring
  have hle := hmin Unew hUnew
  linarith

/-! ### 4. Theorem 4A: Unconditional 2D & 3D Banaszczyk Transference and Ellipsoidal Flatness -/

/-- **Unconditional 2D Banaszczyk Transference Theorem:**
For EVERY full-rank 2D lattice `Λ = B ℤ²`, `μ(Λ)² λ₁(Λ^*)² ≤ 1/2`
(equivalently `μ(Λ) λ₁(Λ^*) ≤ √2 / 2`). -/
theorem banaszczyk_2D {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ (1 : ℝ) / 2 := by
  have h := isVoronoiFirstKind_transference_le (by omega) hB (exists_obtuseSuperbase_2D hB)
  norm_num at h
  exact h

theorem banaszczyk_transferenceProduct_2D {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det) :
    transferenceProduct B ≤ Real.sqrt 2 / 2 := by
  simpa using isVoronoiFirstKind_transferenceProduct_le (by omega) hB (exists_obtuseSuperbase_2D hB)

/-- **Unconditional 2D Ellipsoidal Flatness Bound (`Flt(B_2^2) ≤ √2`):**
Every `ℤ²`-free ellipsoid `A(B_2^2) + c` has lattice width at most `√2`. -/
theorem ellipsoid_flatness_2D {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A.det)
    {c : Fin 2 → ℝ} (hfree : IsIntFreeEllipsoid A c) :
    ellipsoidLatticeWidth A ≤ Real.sqrt 2 := by
  have h1 := ellipsoidLatticeWidth_le_two_transference (by omega) hA hfree
  have h2 := banaszczyk_transferenceProduct_2D (isUnit_det_inv hA)
  linarith

/-- **Unconditional 3D Banaszczyk Transference Theorem (Theorem 4A):**
For EVERY full-rank 3D lattice `Λ = B ℤ³`, `μ(Λ)² λ₁(Λ^*)² ≤ 3/4`
(equivalently `μ(Λ) λ₁(Λ^*) ≤ √3 / 2`). -/
theorem banaszczyk_3D {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ (3 : ℝ) / 4 := by
  have h := isVoronoiFirstKind_transference_le (by omega) hB (exists_obtuseSuperbase_3D hB)
  norm_num at h
  exact h

theorem banaszczyk_transferenceProduct_3D {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit B.det) :
    transferenceProduct B ≤ Real.sqrt 3 / 2 := by
  simpa using isVoronoiFirstKind_transferenceProduct_le (by omega) hB (exists_obtuseSuperbase_3D hB)

/-- **Unconditional 3D Ellipsoidal Flatness Bound (`Flt(B_2^3) ≤ √3`):**
Every `ℤ³`-free ellipsoid `A(B_2^3) + c` has lattice width at most `√3`. -/
theorem ellipsoid_flatness_3D {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det)
    {c : Fin 3 → ℝ} (hfree : IsIntFreeEllipsoid A c) :
    ellipsoidLatticeWidth A ≤ Real.sqrt 3 := by
  have h1 := ellipsoidLatticeWidth_le_two_transference (by omega) hA hfree
  have h2 := banaszczyk_transferenceProduct_3D (isUnit_det_inv hA)
  linarith

end BanaszczykTransference
