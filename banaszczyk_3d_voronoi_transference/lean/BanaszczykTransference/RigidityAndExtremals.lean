module

public import BanaszczykTransference.Selling3D
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### 1. `ℤ^n` extremality (all `n ≥ 1`) and 2D Rigidity -/

/-- Standard star obtuse superbase of `ℤ^n` (`B = 1`, support graph `K_{1, n}` centered at `0`). -/
def ZnSuperbase (n : ℕ) : ObtuseSuperbase (1 : Matrix (Fin n) (Fin n) ℝ) where
  v := Fin.cons (-(∑ j : Fin n, basisVec (1 : Matrix (Fin n) (Fin n) ℝ) j))
    (basisVec (1 : Matrix (Fin n) (Fin n) ℝ))
  basis_eq j := Fin.cons_succ _ _ j
  sum_zero := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    abel
  obtuse i j := by
    have hdot_succ : ∀ a b : Fin n,
        dot (basisVec (1 : Matrix (Fin n) (Fin n) ℝ) a)
            (basisVec (1 : Matrix (Fin n) (Fin n) ℝ) b) = if a = b then 1 else 0 := by
      intro a b
      rw [← gram_apply]
      simp [gram, Matrix.one_apply]
    have hdot_zero : ∀ b : Fin n,
        dot (-(∑ a : Fin n, basisVec (1 : Matrix (Fin n) (Fin n) ℝ) a))
            (basisVec (1 : Matrix (Fin n) (Fin n) ℝ) b) = -1 := by
      intro b
      rw [dot_neg_left, dot_sum_left]
      simp_rw [hdot_succ]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _; simp [hdot_zero]
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dot_comm, hdot_zero]; norm_num
      · intro hij
        have hab : a ≠ b := fun h => hij (congr_arg Fin.succ h)
        simp [hdot_succ, hab]

lemma lambda1Sq_one {n : ℕ} (hn : 0 < n) :
    lambda1Sq (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  let e0 : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have he0 : e0 ≠ 0 := by
    intro h; have := congr_fun h ⟨0, hn⟩; simp [e0] at this
  apply le_antisymm
  · calc lambda1Sq (1 : Matrix (Fin n) (Fin n) ℝ)
        ≤ sqNorm (latticePoint (1 : Matrix (Fin n) (Fin n) ℝ) e0) := lambda1Sq_le _ he0
      _ = 1 := by
          unfold sqNorm latticePoint
          rw [Matrix.one_mulVec]
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp [intCastVec, e0]
          · intro i _ hi; simp [intCastVec, e0, Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ _) h
  · rw [le_lambda1Sq_iff hn]
    intro z hz
    have hex : ∃ i : Fin n, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz (funext h)
    obtain ⟨i, hi⟩ := hex
    have h1 : (1 : ℝ) ≤ (z i : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (z i) ^ 2 := by nlinarith [sq_pos_of_ne_zero hi]
      exact_mod_cast this
    have hle := sq_le_sqNorm (intCastVec z) i
    unfold latticePoint
    rw [Matrix.one_mulVec]
    exact le_trans h1 hle

/-- The integer lattice `ℤ^n` (`B = 1`) achieves exact Banaszczyk equality `μ² λ₁^*² = n / 4`
for every `n ≥ 1` (with `μ(ℤ^n)² = n / 4` and `λ₁(ℤ^n)² = 1`). -/
theorem Zn_extremal {n : ℕ} (hn : 0 < n) :
    coveringRadiusSq (1 : Matrix (Fin n) (Fin n) ℝ) *
      lambda1Sq (dualBasis (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) / 4 := by
  have h1 : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have hdual : dualBasis (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    unfold dualBasis; simp
  let S := ZnSuperbase n
  have hconorm : ∀ i j : Fin (n + 1), i ≠ j →
      S.conorm i j = if i = 0 ∨ j = 0 then 1 else 0 := by
    intro i j
    unfold ObtuseSuperbase.conorm
    have hdot_succ : ∀ a b : Fin n,
        dot (basisVec (1 : Matrix (Fin n) (Fin n) ℝ) a)
            (basisVec (1 : Matrix (Fin n) (Fin n) ℝ) b) = if a = b then 1 else 0 := by
      intro a b; rw [← gram_apply]; simp [gram, Matrix.one_apply]
    have hdot_zero : ∀ b : Fin n,
        dot (-(∑ a : Fin n, basisVec (1 : Matrix (Fin n) (Fin n) ℝ) a))
            (basisVec (1 : Matrix (Fin n) (Fin n) ℝ) b) = -1 := by
      intro b
      rw [dot_neg_left, dot_sum_left]
      simp_rw [hdot_succ]
      rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _; simp [S, ZnSuperbase, hdot_zero]
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        simp only [S, ZnSuperbase, Fin.cons_zero, Fin.cons_succ]
        rw [dot_comm, hdot_zero]; simp
      · intro hij
        have hab : a ≠ b := fun h => hij (congr_arg Fin.succ h)
        simp [S, ZnSuperbase, hdot_succ, hab, Fin.succ_ne_zero]
  have htot : S.totalConorm = (n : ℝ) := by
    have h2 := S.two_mul_totalConorm
    have hsum : ∑ i : Fin (n + 1), sqNorm (S.v i) = 2 * (n : ℝ) := by
      rw [Fin.sum_univ_succ]
      have hv_succ : ∀ j : Fin n, sqNorm (S.v j.succ) = 1 := by
        intro j
        rw [S.basis_eq j, ← dot_self_eq_sqNorm, ← gram_apply]
        simp [gram]
      have hv0 : sqNorm (S.v 0) = (n : ℝ) := by
        rw [S.sqNorm_v_eq_sum_conorm 0]
        have h1' : ∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), S.conorm 0 j =
            ∑ _j ∈ Finset.univ.erase (0 : Fin (n + 1)), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hconorm 0 j (Finset.ne_of_mem_erase hj).symm]
          simp
        rw [h1', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp
      simp_rw [hv_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hv0]; ring
    linarith
  rw [S.voronoiFirstKind_transference_eq_iff hn h1]
  refine ⟨⟨fun i => decide (i = 0), fun i j hpos => ?_⟩, fun i j hpos => ?_⟩
  · have hne : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
    rw [hconorm i j hne] at hpos
    by_cases h0 : i = 0 ∨ j = 0
    · rcases h0 with rfl | rfl
      · simp [hne.symm]
      · simp [hne]
    · simp [h0] at hpos
  · have hne : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
    rw [hconorm i j hne] at hpos
    have h0 : i = 0 ∨ j = 0 := by
      by_contra h; simp [h] at hpos
    have heff : effRes (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
      have h0b : ∀ r : Fin n, effRes (1 : Matrix (Fin n) (Fin n) ℝ) 0 r.succ = 1 := by
        intro r
        rw [effRes_eq_dot_invGram h1]
        have hGinv : (gram (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = 1 :=
          Matrix.inv_eq_right_inv (by simp [gram])
        rw [hGinv, Matrix.one_mulVec, dot_redInc]
        simp [redInc, intCastVec, redIncInt, (Fin.succ_ne_zero r).symm]
      rcases h0 with rfl | rfl
      · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hne.symm
        exact h0b r
      · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hne
        rw [effRes_symm]
        exact h0b r
    rw [heff, hdual, lambda1Sq_one hn, htot]
    have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    exact ⟨rfl, by field_simp [hnne]⟩

/-- Helper: passing an `ObtuseSuperbase B` through a superbase permutation `σ` produces an
`ObtuseSuperbase (B * (superbasePermMat σ)_ℝ)` whose conorms are permuted by `σ`. -/
def ObtuseSuperbase.permute {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (S : ObtuseSuperbase B)
    (σ : Equiv.Perm (Fin (n + 1))) :
    ObtuseSuperbase (B * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)) where
  v i := S.v (σ i)
  basis_eq j := by
    have hv : S.v = superbaseVec B := by
      funext k
      refine Fin.cases ?_ (fun r => ?_) k
      · rw [superbaseVec_zero]
        have hsum := S.sum_zero
        rw [Fin.sum_univ_succ] at hsum
        have hsucc : ∑ r : Fin n, S.v r.succ = ∑ r : Fin n, basisVec B r :=
          Finset.sum_congr rfl fun r _ => S.basis_eq r
        rw [hsucc] at hsum
        exact eq_neg_of_add_eq_zero_left hsum
      · rw [superbaseVec_succ, S.basis_eq r]
    rw [hv, basisVec_mul_superbasePermMat]
  sum_zero := by
    rw [Equiv.sum_comp σ S.v, S.sum_zero]
  obtuse i j hij := S.obtuse (σ i) (σ j) (fun h => hij (σ.injective h))

lemma ObtuseSuperbase.permute_conorm {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (S : ObtuseSuperbase B)
    (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    (S.permute σ).conorm i j = S.conorm (σ i) (σ j) := rfl

/-- **2D Rigidity Theorem:**
A full-rank 2D lattice `Λ = B ℤ²` achieves `μ(Λ)² λ₁(Λ^*)² = 1/2` (i.e. `μ(Λ) λ₁(Λ^*) = √2 / 2`)
if and only if `Λ` is similar to `ℤ²`. -/
theorem rigidity_2D {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) = (1 : ℝ) / 2 ↔
      Similar B (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · intro heq
    obtain ⟨U, hU, ⟨S⟩⟩ := exists_obtuseSuperbase_2D hB
    let B0 : Matrix (Fin 2) (Fin 2) ℝ := B * U.map (Int.cast : ℤ → ℝ)
    have hsim0 : Similar B B0 := ⟨1, 1, U, zero_lt_one, by simp, hU, by simp [B0]⟩
    have hB0 : IsUnit B0.det := hsim0.isUnit_det hB
    have heq0 : coveringRadiusSq B0 * lambda1Sq (dualBasis B0) = (2 : ℝ) / 4 := by
      rw [hsim0.transferenceSq_eq hB, heq]; norm_num
    obtain ⟨⟨c, hc⟩, _⟩ := (S.voronoiFirstKind_transference_eq_iff (by omega) hB0).mp heq0
    -- By pigeonhole on `Fin 3 → Bool`, some pair `a ≠ b` has `c a = c b`, so `S.conorm a b = 0`.
    have hex_zero : ∃ a b : Fin 3, a ≠ b ∧ S.conorm a b = 0 := by
      have hsame : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
        cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> simp
      have hzero_of_eq : ∀ a b : Fin 3, a ≠ b → c a = c b → S.conorm a b = 0 := by
        intro a b hab hcab
        have hnn := S.conorm_nonneg hab
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · exact h0.symm
        · exact absurd hcab (hc a b hpos)
      rcases hsame with h | h | h
      · exact ⟨0, 1, by decide, hzero_of_eq 0 1 (by decide) h⟩
      · exact ⟨0, 2, by decide, hzero_of_eq 0 2 (by decide) h⟩
      · exact ⟨1, 2, by decide, hzero_of_eq 1 2 (by decide) h⟩
    obtain ⟨a, b, hab, hcon0⟩ := hex_zero
    -- Let `u` be the third vertex of `Fin 3 \ {a, b}`, and permute `u ↦ 0, a ↦ 1, b ↦ 2`.
    let S1 : Finset (Fin 3) := (Finset.univ.erase a).erase b
    have hS1ne : S1.Nonempty := by
      have hcard : S1.card = 1 := by
        have h1 : (Finset.univ.erase a : Finset (Fin 3)).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        dsimp [S1]; rw [Finset.card_erase_of_mem hbmem, h1]
      exact Finset.card_pos.mp (by omega)
    let u : Fin 3 := S1.min' hS1ne
    have huS1 : u ∈ S1 := Finset.min'_mem S1 hS1ne
    have hub : u ≠ b := (Finset.mem_erase.mp huS1).1
    have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp huS1).2).1
    let f : Fin 3 → Fin 3 := ![u, a, b]
    have hf_inj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
      all_goals first | exact absurd hxy hua | exact absurd hxy hub | exact absurd hxy hab |
        exact absurd hxy.symm hua | exact absurd hxy.symm hub | exact absurd hxy.symm hab
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let B1 : Matrix (Fin 2) (Fin 2) ℝ := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
    let Sp := S.permute σ
    have hsim1 : Similar B0 B1 :=
      ⟨1, 1, superbasePermMat σ, zero_lt_one, by simp, isUnit_det_superbasePermMat σ, by simp [B1]⟩
    have hB1 : IsUnit B1.det := hsim1.isUnit_det hB0
    have heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = (2 : ℝ) / 4 := by
      rw [hsim1.transferenceSq_eq hB0, heq0]
    obtain ⟨_, hequi1⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB1).mp heq1
    have hp12 : Sp.conorm 1 2 = 0 := hcon0
    -- Diagonal Gram matrix `gram B1 = diag(p01, p02)`
    let p01 : ℝ := Sp.conorm 0 1
    let p02 : ℝ := Sp.conorm 0 2
    have hG1 : gram B1 = !![p01, 0; 0, p02] := by
      ext r s
      rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
      fin_cases r <;> fin_cases s
      · change dot (Sp.v 1) (Sp.v 1) = p01
        rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 1]
        have her : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
        rw [her, Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 1 0]
        simp [p01, hp12]
      · change dot (Sp.v 1) (Sp.v 2) = 0
        have : dot (Sp.v 1) (Sp.v 2) = -Sp.conorm 1 2 := by simp [ObtuseSuperbase.conorm]
        simpa [hp12] using this
      · change dot (Sp.v 2) (Sp.v 1) = 0
        have : dot (Sp.v 2) (Sp.v 1) = -Sp.conorm 1 2 := by
          rw [dot_comm]; simp [ObtuseSuperbase.conorm]
        simpa [hp12] using this
      · change dot (Sp.v 2) (Sp.v 2) = p02
        rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 2]
        have her : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
        rw [her, Finset.sum_insert (by decide), Finset.sum_singleton, Sp.conorm_symm 2 0,
          Sp.conorm_symm 2 1]
        simp [p02, hp12]
    have hp01_pos : 0 < p01 := by
      have hcut := Sp.cut_conorm_pos hB1 {1} (by simp) (by decide)
      have hc : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
      rw [hc, Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton,
        Sp.conorm_symm 1 0] at hcut
      linarith
    have hp02_pos : 0 < p02 := by
      have hcut := Sp.cut_conorm_pos hB1 {2} (by simp) (by decide)
      have hc : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
      rw [hc, Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton,
        Sp.conorm_symm 2 0, Sp.conorm_symm 2 1] at hcut
      linarith
    -- Explicit inverse of diagonal `gram B1` gives `effRes 0 1 = p01⁻¹` and `effRes 0 2 = p02⁻¹`
    have hG1inv : (gram B1)⁻¹ = !![p01⁻¹, 0; 0, p02⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hG1]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ne_of_gt hp01_pos, ne_of_gt hp02_pos]
    have heff01 : effRes B1 0 1 = p01⁻¹ := by
      rw [effRes_eq_dot_invGram hB1, hG1inv]
      simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, redInc, intCastVec, redIncInt]
    have heff02 : effRes B1 0 2 = p02⁻¹ := by
      rw [effRes_eq_dot_invGram hB1, hG1inv]
      simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_two, redInc, intCastVec, redIncInt]
    have heq_p : p01 = p02 := by
      have h1 := (hequi1 0 1 hp01_pos).2
      have h2 := (hequi1 0 2 hp02_pos).2
      have hinv : p01⁻¹ = p02⁻¹ := by linarith
      exact inv_injective hinv
    have hsim_id : Similar (1 : Matrix (Fin 2) (Fin 2) ℝ) B1 := by
      rw [similar_iff_gram (by simp) hB1]
      refine ⟨Real.sqrt p01, 1, Real.sqrt_pos.mpr hp01_pos, by simp, ?_⟩
      rw [map_intCast_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hG1, ← heq_p,
        Real.sq_sqrt (le_of_lt hp01_pos)]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [gram]
    exact (hsim0.trans hsim1).trans hsim_id.symm
  · intro hsim
    have h1 : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by simp
    rw [hsim.symm.transferenceSq_eq h1]
    have hz := Zn_extremal (n := 2) (by omega)
    norm_num at hz ⊢
    exact hz

/-! ### 2. `A_3` (FCC) lattice, 3D Rigidity (Theorem 4B), and Upgrade 3 (Babai vs. Circular-Cut) -/

/-- Explicit integer basis matrix for the 3D face-centered cubic root lattice `A_3 ≅ D_3`,
whose Gram matrix is the `A_3` Cartan matrix `!![2, -1, 0; -1, 2, -1; 0, -1, 2]`. -/
def A3Basis : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 1; 1, 0, -1; 0, 1, 0]

lemma det_A3Basis : A3Basis.det = 2 := by
  unfold A3Basis
  rw [Matrix.det_fin_three]
  norm_num

lemma isUnit_det_A3Basis : IsUnit A3Basis.det := by
  rw [det_A3Basis]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

lemma gram_A3Basis : gram A3Basis = !![2, -1, 0; -1, 2, -1; 0, -1, 2] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [gram, A3Basis, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

lemma superbaseVec_A3Basis_eq :
    superbaseVec A3Basis =
      ![![(-1 : ℝ), 0, -1], ![(1 : ℝ), 1, 0], ![(-1 : ℝ), 0, 1], ![(1 : ℝ), -1, 0]] := by
  funext i r
  refine Fin.cases ?_ (fun j => ?_) i
  · fin_cases r <;> simp [superbaseVec, Fin.sum_univ_three, basisVec, A3Basis]
  · rw [superbaseVec_succ]
    fin_cases j <;> fin_cases r <;> simp [basisVec, A3Basis]

/-- Unit-weighted `C_4` (`0 - 1 - 2 - 3 - 0`) obtuse superbase of `A_3`. -/
def A3Superbase : ObtuseSuperbase A3Basis where
  v := superbaseVec A3Basis
  basis_eq := superbaseVec_succ A3Basis
  sum_zero := sum_superbaseVec A3Basis
  obtuse i j hij := by
    rw [superbaseVec_A3Basis_eq]
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd rfl hij |
      (norm_num [dot, Fin.sum_univ_three])

lemma A3Superbase_conorm (i j : Fin 4) (hij : i ≠ j) :
    A3Superbase.conorm i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
         (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3)
      then 1 else 0 := by
  unfold ObtuseSuperbase.conorm A3Superbase
  dsimp only
  rw [superbaseVec_A3Basis_eq]
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij |
    (norm_num [dot, Fin.sum_univ_three])

lemma A3Superbase_deg (i : Fin 4) :
    ∑ j ∈ Finset.univ.erase i, A3Superbase.conorm i j = 2 := by
  fin_cases i
  · change ∑ j ∈ Finset.univ.erase (0 : Fin 4), A3Superbase.conorm 0 j = 2
    have her : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      A3Superbase_conorm 0 1 (by decide), A3Superbase_conorm 0 2 (by decide),
      A3Superbase_conorm 0 3 (by decide)]
    norm_num
  · change ∑ j ∈ Finset.univ.erase (1 : Fin 4), A3Superbase.conorm 1 j = 2
    have her : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      A3Superbase_conorm 1 0 (by decide), A3Superbase_conorm 1 2 (by decide),
      A3Superbase_conorm 1 3 (by decide)]
    norm_num
  · change ∑ j ∈ Finset.univ.erase (2 : Fin 4), A3Superbase.conorm 2 j = 2
    have her : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      A3Superbase_conorm 2 0 (by decide), A3Superbase_conorm 2 1 (by decide),
      A3Superbase_conorm 2 3 (by decide)]
    norm_num
  · change ∑ j ∈ Finset.univ.erase (3 : Fin 4), A3Superbase.conorm 3 j = 2
    have her : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      A3Superbase_conorm 3 0 (by decide), A3Superbase_conorm 3 1 (by decide),
      A3Superbase_conorm 3 2 (by decide)]
    norm_num

/-- `A_3` achieves exact 3D Banaszczyk equality `μ(A_3)² λ₁(A_3^*)² = 3/4`
(with `μ(A_3)² = 1` and `λ₁(A_3^*)² = 3/4`). -/
theorem A3_extremal :
    coveringRadiusSq A3Basis * lambda1Sq (dualBasis A3Basis) = (3 : ℝ) / 4 := by
  have hreg : A3Superbase.IsUnitRegular 2 := by
    refine ⟨fun i j hij => ?_, fun i => by simpa using A3Superbase_deg i⟩
    rw [A3Superbase_conorm i j hij]; split_ifs <;> simp
  have hbip : ∃ c : Fin 4 → Bool, ∀ i j : Fin 4, 0 < A3Superbase.conorm i j → c i ≠ c j := by
    refine ⟨fun i => decide (i.val % 2 = 0), fun i j hpos => ?_⟩
    have hne : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (A3Superbase.v i)]
    rw [A3Superbase_conorm i j hne] at hpos
    fin_cases i <;> fin_cases j <;> simp at hpos ⊢
  -- Cyclic shift `0 → 1 → 2 → 3 → 0` generates edge transitivity of `C_4`!
  let rot : Equiv.Perm (Fin 4) := Equiv.ofBijective ![1, 2, 3, 0] (by decide)
  have hrot : ∀ i j : Fin 4, A3Superbase.conorm (rot i) (rot j) = A3Superbase.conorm i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      unfold ObtuseSuperbase.conorm
      rw [dot_self_eq_sqNorm, dot_self_eq_sqNorm, A3Superbase.sqNorm_v_eq_sum_conorm,
        A3Superbase.sqNorm_v_eq_sum_conorm, hreg.2, hreg.2]
    · have hne : rot i ≠ rot j := fun h => hij (rot.injective h)
      rw [A3Superbase_conorm _ _ hne, A3Superbase_conorm _ _ hij]
      fin_cases i <;> fin_cases j <;> simp [rot]
  refine A3Superbase.edgeTransitive_regular_bipartite_extremal (by omega) isUnit_det_A3Basis
    (by omega) hreg hbip ?_
  intro a b c e hab hce
  have hab' : A3Superbase.conorm a b = 1 := by
    rcases hreg.1 a b hab.1 with h0 | h1
    · linarith [hab.2]
    · exact h1
  have hce' : A3Superbase.conorm c e = 1 := by
    rcases hreg.1 c e hce.1 with h0 | h1
    · linarith [hce.2]
    · exact h1
  rw [A3Superbase_conorm a b hab.1] at hab'
  rw [A3Superbase_conorm c e hce.1] at hce'
  -- All 4 edges are orbits of `rot^k` (`k = 0, 1, 2, 3`)!
  have hpow : ∀ k : ℕ, ∀ i j : Fin 4,
      A3Superbase.conorm ((rot ^ k) i) ((rot ^ k) j) = A3Superbase.conorm i j := by
    intro k
    induction k with
    | zero => intro i j; simp
    | succ k ih =>
      intro i j
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrot, ih]
  -- Find `k ∈ {0, 1, 2, 3}` mapping `{a, b}` to `{c, e}`
  have hex : ∃ k : Fin 4, ((rot ^ k.val) a = c ∧ (rot ^ k.val) b = e) ∨
      ((rot ^ k.val) a = e ∧ (rot ^ k.val) b = c) := by
    fin_cases a <;> fin_cases b <;> simp at hab' <;>
    fin_cases c <;> fin_cases e <;> simp at hce'
    all_goals first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨rot ^ k.val, hpow k.val, hk⟩

lemma coveringRadiusSq_A3Basis : coveringRadiusSq A3Basis = 1 := by
  have hbip : ∃ c : Fin 4 → Bool, ∀ i j : Fin 4, 0 < A3Superbase.conorm i j → c i ≠ c j := by
    refine ⟨fun i => decide (i.val % 2 = 0), fun i j hpos => ?_⟩
    have hne : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (A3Superbase.v i)]
    rw [A3Superbase_conorm i j hne] at hpos
    fin_cases i <;> fin_cases j <;> simp at hpos ⊢
  have heq := (A3Superbase.coveringRadiusSq_eq_iff_bipartite isUnit_det_A3Basis).mpr hbip
  have htot : A3Superbase.totalConorm = 4 := by
    have h2 := A3Superbase.two_mul_totalConorm
    have hsq : ∀ i : Fin 4, sqNorm (A3Superbase.v i) = 2 := by
      intro i
      rw [A3Superbase.sqNorm_v_eq_sum_conorm i, A3Superbase_deg i]
    simp_rw [hsq] at h2
    norm_num at h2
    linarith
  linarith

private lemma rigidity_3D_path {B2 : Matrix (Fin 3) (Fin 3) ℝ} (hB2 : IsUnit B2.det)
    (Sp2 : ObtuseSuperbase B2)
    (heq2 : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = (3 : ℝ) / 4)
    (h02 : Sp2.conorm 0 2 = 0) (h13 : Sp2.conorm 1 3 = 0) (h30 : Sp2.conorm 3 0 = 0) :
    Similar B2 (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨_, hequi2⟩ := (Sp2.voronoiFirstKind_transference_eq_iff (by omega) hB2).mp heq2
  let a : ℝ := Sp2.conorm 0 1
  let b : ℝ := Sp2.conorm 1 2
  let c' : ℝ := Sp2.conorm 2 3
  have ha_pos : 0 < a := by
    have hcut := Sp2.cut_conorm_pos hB2 {0} (by simp) (by decide)
    have hc' : ({0} : Finset (Fin 4))ᶜ = {1, 2, 3} := by decide
    rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h02, Sp2.conorm_symm 0 3, h30] at hcut
    linarith
  have hc'_pos : 0 < c' := by
    have hcut := Sp2.cut_conorm_pos hB2 {3} (by simp) (by decide)
    have hc' : ({3} : Finset (Fin 4))ᶜ = {0, 1, 2} := by decide
    rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h30, Sp2.conorm_symm 3 1, h13, Sp2.conorm_symm 3 2] at hcut
    linarith
  have hb_pos : 0 < b := by
    have hcut := Sp2.cut_conorm_pos hB2 {0, 1} (by simp) (by decide)
    have hc' : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
    rw [hc', Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      h02, Sp2.conorm_symm 0 3, h30, h13] at hcut
    linarith
  have hG2 : gram B2 = !![a + b, -b, 0; -b, b + c', -c'; 0, -c', c'] := by
    ext r s
    rw [gram_apply, ← Sp2.basis_eq r, ← Sp2.basis_eq s]
    fin_cases r <;> fin_cases s
    · change dot (Sp2.v 1) (Sp2.v 1) = a + b
      rw [dot_self_eq_sqNorm, Sp2.sqNorm_v_eq_sum_conorm 1]
      have her : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, Sp2.conorm_symm 1 0, h13]
      simp [a, b]
    · change dot (Sp2.v 1) (Sp2.v 2) = -b
      have : dot (Sp2.v 1) (Sp2.v 2) = -Sp2.conorm 1 2 := by simp [ObtuseSuperbase.conorm]
      simpa [b] using this
    · change dot (Sp2.v 1) (Sp2.v 3) = 0
      have : dot (Sp2.v 1) (Sp2.v 3) = -Sp2.conorm 1 3 := by simp [ObtuseSuperbase.conorm]
      simpa [h13] using this
    · change dot (Sp2.v 2) (Sp2.v 1) = -b
      have : dot (Sp2.v 2) (Sp2.v 1) = -Sp2.conorm 1 2 := by
        rw [dot_comm]; simp [ObtuseSuperbase.conorm]
      simpa [b] using this
    · change dot (Sp2.v 2) (Sp2.v 2) = b + c'
      rw [dot_self_eq_sqNorm, Sp2.sqNorm_v_eq_sum_conorm 2]
      have her : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, Sp2.conorm_symm 2 0, h02, Sp2.conorm_symm 2 1]
      simp [b, c']
    · change dot (Sp2.v 2) (Sp2.v 3) = -c'
      have : dot (Sp2.v 2) (Sp2.v 3) = -Sp2.conorm 2 3 := by simp [ObtuseSuperbase.conorm]
      simpa [c'] using this
    · change dot (Sp2.v 3) (Sp2.v 1) = 0
      have : dot (Sp2.v 3) (Sp2.v 1) = -Sp2.conorm 1 3 := by
        rw [dot_comm]; simp [ObtuseSuperbase.conorm]
      simpa [h13] using this
    · change dot (Sp2.v 3) (Sp2.v 2) = -c'
      have : dot (Sp2.v 3) (Sp2.v 2) = -Sp2.conorm 2 3 := by
        rw [dot_comm]; simp [ObtuseSuperbase.conorm]
      simpa [c'] using this
    · change dot (Sp2.v 3) (Sp2.v 3) = c'
      rw [dot_self_eq_sqNorm, Sp2.sqNorm_v_eq_sum_conorm 3]
      have her : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, h30, Sp2.conorm_symm 3 1, h13, Sp2.conorm_symm 3 2]
      simp [c']
  have hG2inv : (gram B2)⁻¹ =
      !![a⁻¹, a⁻¹, a⁻¹; a⁻¹, a⁻¹ + b⁻¹, a⁻¹ + b⁻¹; a⁻¹, a⁻¹ + b⁻¹, a⁻¹ + b⁻¹ + c'⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG2]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hc'_pos] <;> ring
  have heff01 : effRes B2 0 1 = a⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hG2inv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt]
  have heff12 : effRes B2 1 2 = b⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hG2inv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt]
  have heff23 : effRes B2 2 3 = c'⁻¹ := by
    rw [effRes_eq_dot_invGram hB2, hG2inv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt]
    ring
  have hab_eq : a = b := inv_injective (by linarith [(hequi2 0 1 ha_pos).2, (hequi2 1 2 hb_pos).2])
  have hac_eq : a = c' := inv_injective (by linarith [(hequi2 0 1 ha_pos).2, (hequi2 2 3 hc'_pos).2])
  let Upath : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; -1, 1, 0; 0, -1, 1]
  have hUpath : IsUnit Upath.det := by
    have : Upath.det = 1 := by decide
    rw [this]; exact isUnit_one
  have hsim_id : Similar (1 : Matrix (Fin 3) (Fin 3) ℝ) B2 := by
    rw [similar_iff_gram (by simp) hB2]
    refine ⟨Real.sqrt a, Upath, Real.sqrt_pos.mpr ha_pos, hUpath, ?_⟩
    rw [hG2, ← hab_eq, ← hac_eq, Real.sq_sqrt (le_of_lt ha_pos)]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [gram, Upath, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  exact hsim_id.symm

private lemma rigidity_3D_cycle4 {B1 : Matrix (Fin 3) (Fin 3) ℝ} (hB1 : IsUnit B1.det)
    (Sp : ObtuseSuperbase B1)
    (heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = (3 : ℝ) / 4)
    (hp02 : Sp.conorm 0 2 = 0) (hp13 : Sp.conorm 1 3 = 0)
    (ha_pos : 0 < Sp.conorm 0 1) (hb_pos : 0 < Sp.conorm 1 2)
    (hc'_pos : 0 < Sp.conorm 2 3) (hd_pos : 0 < Sp.conorm 3 0) :
    Similar B1 A3Basis := by
  let a : ℝ := Sp.conorm 0 1
  let b : ℝ := Sp.conorm 1 2
  let c' : ℝ := Sp.conorm 2 3
  let d : ℝ := Sp.conorm 3 0
  obtain ⟨_, hequi1⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB1).mp heq1
  have hG1 : gram B1 = !![a + b, -b, 0; -b, b + c', -c'; 0, -c', c' + d] := by
    ext r s
    rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
    fin_cases r <;> fin_cases s
    · change dot (Sp.v 1) (Sp.v 1) = a + b
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 1]
      have her : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, Sp.conorm_symm 1 0, hp13]
      simp [a, b]
    · change dot (Sp.v 1) (Sp.v 2) = -b
      have : dot (Sp.v 1) (Sp.v 2) = -Sp.conorm 1 2 := by simp [ObtuseSuperbase.conorm]
      simpa [b] using this
    · change dot (Sp.v 1) (Sp.v 3) = 0
      have : dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 := by simp [ObtuseSuperbase.conorm]
      simpa [hp13] using this
    · change dot (Sp.v 2) (Sp.v 1) = -b
      have : dot (Sp.v 2) (Sp.v 1) = -Sp.conorm 1 2 := by
        rw [dot_comm]; simp [ObtuseSuperbase.conorm]
      simpa [b] using this
    · change dot (Sp.v 2) (Sp.v 2) = b + c'
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 2]
      have her : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, Sp.conorm_symm 2 0, hp02, Sp.conorm_symm 2 1]
      simp [b, c']
    · change dot (Sp.v 2) (Sp.v 3) = -c'
      have : dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 := by simp [ObtuseSuperbase.conorm]
      simpa [c'] using this
    · change dot (Sp.v 3) (Sp.v 1) = 0
      have : dot (Sp.v 3) (Sp.v 1) = -Sp.conorm 1 3 := by
        rw [dot_comm]; simp [ObtuseSuperbase.conorm]
      simpa [hp13] using this
    · change dot (Sp.v 3) (Sp.v 2) = -c'
      have : dot (Sp.v 3) (Sp.v 2) = -Sp.conorm 2 3 := by
        rw [dot_comm]; simp [ObtuseSuperbase.conorm]
      simpa [c'] using this
    · change dot (Sp.v 3) (Sp.v 3) = c' + d
      rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 3]
      have her : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
      rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, Sp.conorm_symm 3 1, hp13, Sp.conorm_symm 3 2]
      simp [c', d]; ring
  let r1 : ℝ := a⁻¹
  let r2 : ℝ := b⁻¹
  let r3 : ℝ := c'⁻¹
  let r4 : ℝ := d⁻¹
  let R : ℝ := r1 + r2 + r3 + r4
  have hr1 : 0 < r1 := inv_pos.mpr ha_pos
  have hr2 : 0 < r2 := inv_pos.mpr hb_pos
  have hr3 : 0 < r3 := inv_pos.mpr hc'_pos
  have hr4 : 0 < r4 := inv_pos.mpr hd_pos
  have hR : 0 < R := by dsimp [R]; linarith
  have ha : 0 < a := ha_pos
  have hb : 0 < b := hb_pos
  have hc' : 0 < c' := hc'_pos
  have hd : 0 < d := hd_pos
  have hG1inv : (gram B1)⁻¹ =
      (R⁻¹) • !![r1 * (r2 + r3 + r4), r1 * (r3 + r4), r1 * r4;
                 r1 * (r3 + r4), (r1 + r2) * (r3 + r4), (r1 + r2) * r4;
                 r1 * r4, (r1 + r2) * r4, (r1 + r2 + r3) * r4] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG1]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, r1, r2, r3, r4, R] <;>
      field_simp <;>
      ring
  have heff1 : effRes B1 0 1 = r1 * (R - r1) / R := by
    rw [effRes_eq_dot_invGram hB1, hG1inv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]; ring
  have heff2 : effRes B1 1 2 = r2 * (R - r2) / R := by
    rw [effRes_eq_dot_invGram hB1, hG1inv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]; ring
  have heff3 : effRes B1 2 3 = r3 * (R - r3) / R := by
    rw [effRes_eq_dot_invGram hB1, hG1inv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]; ring
  have heff4 : effRes B1 3 0 = r4 * (R - r4) / R := by
    rw [effRes_eq_dot_invGram hB1, hG1inv]
    simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt, R]
    field_simp [ne_of_gt hR]
  have h12 : r1 * (R - r1) = r2 * (R - r2) := by
    have h := (hequi1 0 1 ha_pos).2.trans (hequi1 1 2 hb_pos).2.symm
    rw [heff1, heff2] at h
    exact (div_left_inj₀ (ne_of_gt hR)).mp h
  have h23 : r2 * (R - r2) = r3 * (R - r3) := by
    have h := (hequi1 1 2 hb_pos).2.trans (hequi1 2 3 hc'_pos).2.symm
    rw [heff2, heff3] at h
    exact (div_left_inj₀ (ne_of_gt hR)).mp h
  have h34 : r3 * (R - r3) = r4 * (R - r4) := by
    have h := (hequi1 2 3 hc'_pos).2.trans (hequi1 3 0 hd_pos).2.symm
    rw [heff3, heff4] at h
    exact (div_left_inj₀ (ne_of_gt hR)).mp h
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
  have hab_eq : a = b := inv_injective hr12
  have hbc_eq : b = c' := inv_injective hr23
  have hcd_eq : c' = d := inv_injective hr34
  have hsim_A3 : Similar A3Basis B1 := by
    rw [similar_iff_gram isUnit_det_A3Basis hB1]
    refine ⟨Real.sqrt a, 1, Real.sqrt_pos.mpr ha_pos, by rw [Matrix.det_one]; exact isUnit_one, ?_⟩
    rw [map_intCast_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hG1,
      gram_A3Basis, ← hcd_eq, ← hbc_eq, ← hab_eq, Real.sq_sqrt (le_of_lt ha_pos)]
    ext r s
    fin_cases r <;> fin_cases s <;> simp <;> ring
  exact hsim_A3.symm

/-- **3D Rigidity Theorem (Theorem 4B):**
A full-rank 3D lattice `Λ = B ℤ³` achieves `μ(Λ)² λ₁(Λ^*)² = 3/4` (i.e. `μ(Λ) λ₁(Λ^*) = √3 / 2`)
if and only if `Λ` is similar to `ℤ³` or to `A_3` (FCC). -/
theorem rigidity_3D {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) = (3 : ℝ) / 4 ↔
      Similar B (1 : Matrix (Fin 3) (Fin 3) ℝ) ∨ Similar B A3Basis := by
  constructor
  · intro heq
    obtain ⟨U, hU, ⟨S⟩⟩ := exists_obtuseSuperbase_3D hB
    let B0 : Matrix (Fin 3) (Fin 3) ℝ := B * U.map (Int.cast : ℤ → ℝ)
    have hsim0 : Similar B B0 := ⟨1, 1, U, zero_lt_one, by simp, hU, by simp [B0]⟩
    have hB0 : IsUnit B0.det := hsim0.isUnit_det hB
    have heq0 : coveringRadiusSq B0 * lambda1Sq (dualBasis B0) = (3 : ℝ) / 4 := by
      rw [hsim0.transferenceSq_eq hB, heq]
    obtain ⟨⟨c, hc⟩, _⟩ := (S.voronoiFirstKind_transference_eq_iff (by omega) hB0).mp heq0
    -- Partition `Fin 4` by `c`: `T = { i | c i = true }`
    let T : Finset (Fin 4) := Finset.univ.filter (fun i => c i = true)
    have hTcard_le : T.card ≤ 4 := Finset.card_le_univ T
    -- Helper: `T.card ≠ 0` and `T.card ≠ 4` (else `c` is constant, contradicting positive cut!)
    have hTne0 : T.card ≠ 0 := by
      intro h0
      have hallF : ∀ i : Fin 4, c i = false := by
        intro i
        have hi : i ∉ T := by rw [Finset.card_eq_zero.mp h0]; simp
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases hci : c i
        · rfl
        · exact absurd hci hi
      have hcut := S.cut_conorm_pos hB0 {0} (by simp) (by decide)
      have hzero : ∑ i ∈ ({0} : Finset (Fin 4)), ∑ j ∈ ({0} : Finset (Fin 4))ᶜ, S.conorm i j = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
        rcases eq_or_lt_of_le (S.conorm_nonneg hij) with h | hpos
        · exact h.symm
        · exact absurd ((hallF i).trans (hallF j).symm) (hc i j hpos)
      linarith
    have hTne4 : T.card ≠ 4 := by
      intro h4
      have hallT : ∀ i : Fin 4, c i = true := by
        intro i
        have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using h4)
        have hi : i ∈ T := hTuniv ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      have hcut := S.cut_conorm_pos hB0 {0} (by simp) (by decide)
      have hzero : ∑ i ∈ ({0} : Finset (Fin 4)), ∑ j ∈ ({0} : Finset (Fin 4))ᶜ, S.conorm i j = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
        have hij : i ≠ j := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
        rcases eq_or_lt_of_le (S.conorm_nonneg hij) with h | hpos
        · exact h.symm
        · exact absurd ((hallT i).trans (hallT j).symm) (hc i j hpos)
      linarith
    -- Case split: `T.card = 1 ∨ T.card = 3` (star `K_{1,3}`) vs `T.card = 2` (subgraph of `C_4`)
    have hcases : (∃ u : Fin 4, ∀ i j : Fin 4, i ≠ u → j ≠ u → i ≠ j → S.conorm i j = 0) ∨
        (T.card = 2) := by
      by_cases h2 : T.card = 2
      · exact Or.inr h2
      · left
        have h13 : T.card = 1 ∨ T.card = 3 := by omega
        rcases h13 with h1 | h3
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
          refine ⟨u, fun i j hi hj hij => ?_⟩
          have hci : c i = false := by
            have : i ∉ T := by rw [hu]; simp [hi]
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
            cases h : c i <;> simp_all
          have hcj : c j = false := by
            have : j ∉ T := by rw [hu]; simp [hj]
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at this
            cases h : c j <;> simp_all
          rcases eq_or_lt_of_le (S.conorm_nonneg hij) with h0 | hpos
          · exact h0.symm
          · exact absurd (hci.trans hcj.symm) (hc i j hpos)
        · have hTc : Tᶜ.card = 1 := by
            have := Finset.card_compl_add_card T
            simp only [Fintype.card_fin] at this
            omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hTc
          refine ⟨u, fun i j hi hj hij => ?_⟩
          have hci : c i = true := by
            have : i ∉ Tᶜ := by rw [hu]; simp [hi]
            rw [Finset.mem_compl, not_not] at this
            exact (Finset.mem_filter.mp this).2
          have hcj : c j = true := by
            have : j ∉ Tᶜ := by rw [hu]; simp [hj]
            rw [Finset.mem_compl, not_not] at this
            exact (Finset.mem_filter.mp this).2
          rcases eq_or_lt_of_le (S.conorm_nonneg hij) with h0 | hpos
          · exact h0.symm
          · exact absurd (hci.trans hcj.symm) (hc i j hpos)
    rcases hcases with ⟨u, hu_star⟩ | hT2
    · -- **Case 1 (`K_{1, 3}`):** permute `u ↦ 0` via `Equiv.swap 0 u`!
      left
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 u
      let B1 : Matrix (Fin 3) (Fin 3) ℝ := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
      let Sp := S.permute σ
      have hsim1 : Similar B0 B1 :=
        ⟨1, 1, superbasePermMat σ, zero_lt_one, by simp, isUnit_det_superbasePermMat σ, by simp [B1]⟩
      have hB1 : IsUnit B1.det := hsim1.isUnit_det hB0
      have heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = (3 : ℝ) / 4 := by
        rw [hsim1.transferenceSq_eq hB0, heq0]
      obtain ⟨_, hequi1⟩ := (Sp.voronoiFirstKind_transference_eq_iff (by omega) hB1).mp heq1
      have h0off : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → Sp.conorm i j = 0 := by
        intro i j hi hj hij
        refine hu_star (σ i) (σ j) ?_ ?_ (fun h => hij (σ.injective h))
        · intro h; apply hi; exact σ.injective (h.trans (Equiv.swap_apply_left 0 u).symm)
        · intro h; apply hj; exact σ.injective (h.trans (Equiv.swap_apply_left 0 u).symm)
      let p1 : ℝ := Sp.conorm 0 1
      let p2 : ℝ := Sp.conorm 0 2
      let p3 : ℝ := Sp.conorm 0 3
      have hG1 : gram B1 = !![p1, 0, 0; 0, p2, 0; 0, 0, p3] := by
        ext r s
        rw [gram_apply, ← Sp.basis_eq r, ← Sp.basis_eq s]
        fin_cases r <;> fin_cases s
        · change dot (Sp.v 1) (Sp.v 1) = p1
          rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 1]
          have her : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
          rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton, Sp.conorm_symm 1 0,
            h0off 1 2 (by decide) (by decide) (by decide),
            h0off 1 3 (by decide) (by decide) (by decide)]
          simp [p1]
        · change dot (Sp.v 1) (Sp.v 2) = 0
          have : dot (Sp.v 1) (Sp.v 2) = -Sp.conorm 1 2 := by simp [ObtuseSuperbase.conorm]
          simpa [h0off 1 2 (by decide) (by decide) (by decide)] using this
        · change dot (Sp.v 1) (Sp.v 3) = 0
          have : dot (Sp.v 1) (Sp.v 3) = -Sp.conorm 1 3 := by simp [ObtuseSuperbase.conorm]
          simpa [h0off 1 3 (by decide) (by decide) (by decide)] using this
        · change dot (Sp.v 2) (Sp.v 1) = 0
          have : dot (Sp.v 2) (Sp.v 1) = -Sp.conorm 2 1 := by simp [ObtuseSuperbase.conorm]
          simpa [h0off 2 1 (by decide) (by decide) (by decide)] using this
        · change dot (Sp.v 2) (Sp.v 2) = p2
          rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 2]
          have her : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
          rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton, Sp.conorm_symm 2 0,
            h0off 2 1 (by decide) (by decide) (by decide),
            h0off 2 3 (by decide) (by decide) (by decide)]
          simp [p2]
        · change dot (Sp.v 2) (Sp.v 3) = 0
          have : dot (Sp.v 2) (Sp.v 3) = -Sp.conorm 2 3 := by simp [ObtuseSuperbase.conorm]
          simpa [h0off 2 3 (by decide) (by decide) (by decide)] using this
        · change dot (Sp.v 3) (Sp.v 1) = 0
          have : dot (Sp.v 3) (Sp.v 1) = -Sp.conorm 3 1 := by simp [ObtuseSuperbase.conorm]
          simpa [h0off 3 1 (by decide) (by decide) (by decide)] using this
        · change dot (Sp.v 3) (Sp.v 2) = 0
          have : dot (Sp.v 3) (Sp.v 2) = -Sp.conorm 3 2 := by simp [ObtuseSuperbase.conorm]
          simpa [h0off 3 2 (by decide) (by decide) (by decide)] using this
        · change dot (Sp.v 3) (Sp.v 3) = p3
          rw [dot_self_eq_sqNorm, Sp.sqNorm_v_eq_sum_conorm 3]
          have her : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
          rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton, Sp.conorm_symm 3 0,
            h0off 3 1 (by decide) (by decide) (by decide),
            h0off 3 2 (by decide) (by decide) (by decide)]
          simp [p3]
      have hp1_pos : 0 < p1 := by
        have hcut := Sp.cut_conorm_pos hB1 {1} (by simp) (by decide)
        have hc' : ({1} : Finset (Fin 4))ᶜ = {0, 2, 3} := by decide
        rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton, Sp.conorm_symm 1 0,
          h0off 1 2 (by decide) (by decide) (by decide),
          h0off 1 3 (by decide) (by decide) (by decide)] at hcut
        linarith
      have hp2_pos : 0 < p2 := by
        have hcut := Sp.cut_conorm_pos hB1 {2} (by simp) (by decide)
        have hc' : ({2} : Finset (Fin 4))ᶜ = {0, 1, 3} := by decide
        rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton, Sp.conorm_symm 2 0,
          h0off 2 1 (by decide) (by decide) (by decide),
          h0off 2 3 (by decide) (by decide) (by decide)] at hcut
        linarith
      have hp3_pos : 0 < p3 := by
        have hcut := Sp.cut_conorm_pos hB1 {3} (by simp) (by decide)
        have hc' : ({3} : Finset (Fin 4))ᶜ = {0, 1, 2} := by decide
        rw [hc', Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton, Sp.conorm_symm 3 0,
          h0off 3 1 (by decide) (by decide) (by decide),
          h0off 3 2 (by decide) (by decide) (by decide)] at hcut
        linarith
      have hG1inv : (gram B1)⁻¹ = !![p1⁻¹, 0, 0; 0, p2⁻¹, 0; 0, 0, p3⁻¹] := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hG1]
        ext r s
        fin_cases r <;> fin_cases s <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, ne_of_gt hp1_pos, ne_of_gt hp2_pos,
            ne_of_gt hp3_pos]
      have heff1 : effRes B1 0 1 = p1⁻¹ := by
        rw [effRes_eq_dot_invGram hB1, hG1inv]
        simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt]
      have heff2 : effRes B1 0 2 = p2⁻¹ := by
        rw [effRes_eq_dot_invGram hB1, hG1inv]
        simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt]
      have heff3 : effRes B1 0 3 = p3⁻¹ := by
        rw [effRes_eq_dot_invGram hB1, hG1inv]
        simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, redInc, intCastVec, redIncInt]
      have hp12 : p1 = p2 := inv_injective (by linarith [(hequi1 0 1 hp1_pos).2, (hequi1 0 2 hp2_pos).2])
      have hp13 : p1 = p3 := inv_injective (by linarith [(hequi1 0 1 hp1_pos).2, (hequi1 0 3 hp3_pos).2])
      have hsim_id : Similar (1 : Matrix (Fin 3) (Fin 3) ℝ) B1 := by
        rw [similar_iff_gram (by simp) hB1]
        refine ⟨Real.sqrt p1, 1, Real.sqrt_pos.mpr hp1_pos, by simp, ?_⟩
        rw [map_intCast_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hG1,
          ← hp12, ← hp13, Real.sq_sqrt (le_of_lt hp1_pos)]
        ext r s
        fin_cases r <;> fin_cases s <;> simp [gram]
      exact (hsim0.trans hsim1).trans hsim_id.symm
    · -- **Case 2 (`T.card = 2`, subgraph of `C_4`):** permute `T` to `{0, 2}` and `Tᶜ` to `{1, 3}`!
      obtain ⟨x0, x2, hx02, hTeq⟩ := Finset.card_eq_two.mp hT2
      have hTc2 : Tᶜ.card = 2 := by
        have := Finset.card_compl_add_card T
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨y1, y3, hy13, hTceq⟩ := Finset.card_eq_two.mp hTc2
      have hx0y1 : x0 ≠ y1 := fun h => by
        have h1 : x0 ∈ T := hTeq ▸ Finset.mem_insert_self _ _
        have h2 : y1 ∈ Tᶜ := hTceq ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_compl.mp h2) (h ▸ h1)
      have hx0y3 : x0 ≠ y3 := fun h => by
        have h1 : x0 ∈ T := hTeq ▸ Finset.mem_insert_self _ _
        have h2 : y3 ∈ Tᶜ := hTceq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (Finset.mem_compl.mp h2) (h ▸ h1)
      have hx2y1 : x2 ≠ y1 := fun h => by
        have h1 : x2 ∈ T := hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h2 : y1 ∈ Tᶜ := hTceq ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_compl.mp h2) (h ▸ h1)
      have hx2y3 : x2 ≠ y3 := fun h => by
        have h1 : x2 ∈ T := hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h2 : y3 ∈ Tᶜ := hTceq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (Finset.mem_compl.mp h2) (h ▸ h1)
      let f : Fin 4 → Fin 4 := ![x0, y1, x2, y3]
      have hf_inj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        all_goals first | exact absurd hab hx0y1 | exact absurd hab hx02 | exact absurd hab hx0y3 |
          exact absurd hab.symm hx0y1 | exact absurd hab.symm hx02 | exact absurd hab.symm hx0y3 |
          exact absurd hab hx2y1.symm | exact absurd hab.symm hx2y1.symm |
          exact absurd hab hy13 | exact absurd hab.symm hy13 |
          exact absurd hab hx2y3 | exact absurd hab.symm hx2y3
      let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      let B1 : Matrix (Fin 3) (Fin 3) ℝ := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
      let Sp := S.permute σ
      have hsim1 : Similar B0 B1 :=
        ⟨1, 1, superbasePermMat σ, zero_lt_one, by simp, isUnit_det_superbasePermMat σ, by simp [B1]⟩
      have hB1 : IsUnit B1.det := hsim1.isUnit_det hB0
      have heq1 : coveringRadiusSq B1 * lambda1Sq (dualBasis B1) = (3 : ℝ) / 4 := by
        rw [hsim1.transferenceSq_eq hB0, heq0]
      have hp02 : Sp.conorm 0 2 = 0 := by
        have h1m : x0 ∈ T := hTeq ▸ Finset.mem_insert_self _ _
        have h2m : x2 ∈ T := hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h1 : c x0 = true := (Finset.mem_filter.mp h1m).2
        have h2 : c x2 = true := (Finset.mem_filter.mp h2m).2
        rcases eq_or_lt_of_le (S.conorm_nonneg hx02) with h | hpos
        · exact h.symm
        · exact absurd (h1.trans h2.symm) (hc x0 x2 hpos)
      have hp13 : Sp.conorm 1 3 = 0 := by
        have h1 : c y1 = false := by
          have hm : y1 ∉ T := Finset.mem_compl.mp (hTceq ▸ Finset.mem_insert_self _ _)
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases h : c y1 <;> simp_all
        have h2 : c y3 = false := by
          have hm : y3 ∉ T := Finset.mem_compl.mp (hTceq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          cases h : c y3 <;> simp_all
        rcases eq_or_lt_of_le (S.conorm_nonneg hy13) with h | hpos
        · exact h.symm
        · exact absurd (h1.trans h2.symm) (hc y1 y3 hpos)
      -- Check if any of the 4 cycle edges `(0,1), (1,2), (2,3), (3,0)` has conorm `0`!
      let a : ℝ := Sp.conorm 0 1
      let b : ℝ := Sp.conorm 1 2
      let c' : ℝ := Sp.conorm 2 3
      let d : ℝ := Sp.conorm 3 0
      have ha_nn : 0 ≤ a := Sp.conorm_nonneg (by decide)
      have hb_nn : 0 ≤ b := Sp.conorm_nonneg (by decide)
      have hc'_nn : 0 ≤ c' := Sp.conorm_nonneg (by decide)
      have hd_nn : 0 ≤ d := Sp.conorm_nonneg (by decide)
      by_cases hall_pos : 0 < a ∧ 0 < b ∧ 0 < c' ∧ 0 < d
      · -- **Subcase 2b (4-cycle `C_4` with all 4 weights positive):**
        right
        rcases hall_pos with ⟨ha_pos, hb_pos, hc'_pos, hd_pos⟩
        exact (hsim0.trans hsim1).trans
          (rigidity_3D_cycle4 hB1 Sp heq1 hp02 hp13 ha_pos hb_pos hc'_pos hd_pos)
      · -- **Subcase 2a (At least one cycle edge has weight `0` → path `P_4` → `ℤ³`):**
        left
        have hsome0 : a = 0 ∨ b = 0 ∨ c' = 0 ∨ d = 0 := by
          by_contra h
          push Not at h
          exact hall_pos ⟨lt_of_le_of_ne ha_nn (Ne.symm h.1),
            lt_of_le_of_ne hb_nn (Ne.symm h.2.1),
            lt_of_le_of_ne hc'_nn (Ne.symm h.2.2.1),
            lt_of_le_of_ne hd_nn (Ne.symm h.2.2.2)⟩
        let rot1 : Equiv.Perm (Fin 4) :=
          { toFun := fun i => i + 1
            invFun := fun i => i - 1
            left_inv := fun i => by simp
            right_inv := fun i => by simp }
        let rot2 : Equiv.Perm (Fin 4) :=
          { toFun := fun i => i + 2
            invFun := fun i => i - 2
            left_inv := fun i => by simp
            right_inv := fun i => by simp }
        let rot3 : Equiv.Perm (Fin 4) :=
          { toFun := fun i => i + 3
            invFun := fun i => i - 3
            left_inv := fun i => by simp
            right_inv := fun i => by simp }
        have hrot_case : ∀ τ : Equiv.Perm (Fin 4),
            (Sp.permute τ).conorm 0 2 = 0 →
            (Sp.permute τ).conorm 1 3 = 0 →
            (Sp.permute τ).conorm 3 0 = 0 →
            Similar B (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          intro τ h02' h13' h30'
          let B2 := B1 * (superbasePermMat τ).map (Int.cast : ℤ → ℝ)
          have hsim2 : Similar B1 B2 :=
            ⟨1, 1, superbasePermMat τ, zero_lt_one, by simp, isUnit_det_superbasePermMat τ, by simp [B2]⟩
          have hB2 : IsUnit B2.det := hsim2.isUnit_det hB1
          have heq2 : coveringRadiusSq B2 * lambda1Sq (dualBasis B2) = (3 : ℝ) / 4 := by
            rw [hsim2.transferenceSq_eq hB1, heq1]
          exact ((hsim0.trans hsim1).trans hsim2).trans
            (rigidity_3D_path hB2 (Sp.permute τ) heq2 h02' h13' h30')
        rcases hsome0 with ha0 | hb0 | hc0 | hd0
        · exact hrot_case rot1
            (by change Sp.conorm 1 3 = 0; exact hp13)
            (by change Sp.conorm 2 0 = 0; rw [Sp.conorm_symm]; exact hp02)
            (by change Sp.conorm 0 1 = 0; exact ha0)
        · exact hrot_case rot2
            (by change Sp.conorm 2 0 = 0; rw [Sp.conorm_symm]; exact hp02)
            (by change Sp.conorm 3 1 = 0; rw [Sp.conorm_symm]; exact hp13)
            (by change Sp.conorm 1 2 = 0; exact hb0)
        · exact hrot_case rot3
            (by change Sp.conorm 3 1 = 0; rw [Sp.conorm_symm]; exact hp13)
            (by change Sp.conorm 0 2 = 0; exact hp02)
            (by change Sp.conorm 2 3 = 0; exact hc0)
        · exact hrot_case 1 hp02 hp13 hd0
  · rintro (hsimZ | hsimA)
    · have h1 : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by simp
      rw [hsimZ.symm.transferenceSq_eq h1]
      exact Zn_extremal (n := 3) (by omega)
    · rw [hsimA.symm.transferenceSq_eq isUnit_det_A3Basis]
      exact A3_extremal

/-! ### 3. Upgrade 3: Circular-Cut Beats Babai on EVERY Basis of `A_3` -/

/-- Gram–Schmidt orthogonalized basis vectors `(b̃_0, b̃_1, b̃_2)` of a `3 × 3` basis `B`. -/
noncomputable def gsVec3 (B : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → (Fin 3 → ℝ)
  | 0 => basisVec B 0
  | 1 =>
    let b0 := basisVec B 0
    let b1 := basisVec B 1
    b1 - (dot b1 b0 / sqNorm b0) • b0
  | 2 =>
    let b0 := basisVec B 0
    let b1 := basisVec B 1
    let g1 := b1 - (dot b1 b0 / sqNorm b0) • b0
    let b2 := basisVec B 2
    b2 - (dot b2 b0 / sqNorm b0) • b0 - (dot b2 g1 / sqNorm g1) • g1

/-- Babai nearest-plane squared radius guarantee `(1/4) ∑_i ‖b̃_i‖²` for a `3 × 3` basis `B`. -/
noncomputable def babaiRadiusSq3 (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 4) * (sqNorm (gsVec3 B 0) + sqNorm (gsVec3 B 1) + sqNorm (gsVec3 B 2))

/-- **Upgrade 3 (Circular-Cut Strictly Beats Babai on EVERY Basis of `A_3`):**
For EVERY unimodular basis `B = A3Basis * U` (`U ∈ GL_3(ℤ)`) of the 3D FCC lattice `A_3`,
Babai's nearest-plane guarantee satisfies
`babaiRadiusSq3 B ≥ (1 + √2) / 2 > 1 = coveringRadiusSq A3Basis`
(whereas circular-cut rounding achieves `S/4 = 1 = coveringRadiusSq A3Basis`). -/
theorem babai_A3_lower_bound (U : Matrix (Fin 3) (Fin 3) ℤ) (hU : IsUnit U.det) :
    (1 + Real.sqrt 2) / 2 ≤ babaiRadiusSq3 (A3Basis * U.map (Int.cast : ℤ → ℝ)) ∧
      coveringRadiusSq A3Basis < (1 + Real.sqrt 2) / 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := A3Basis * U.map (Int.cast : ℤ → ℝ)
  have hB : IsUnit B.det := by
    rw [Matrix.det_mul]
    exact isUnit_det_A3Basis.mul (isUnit_det_map_intCast hU)
  -- Step 1: `‖b̃_0‖² = ‖B e_0‖² ≥ 2` since every nonzero vector of `A_3` has squared norm `≥ 2`
  have hnorm0_ge2 : (2 : ℝ) ≤ sqNorm (gsVec3 B 0) := by
    let z0 : Fin 3 → ℤ := fun i => U i 0
    have hz0 : z0 ≠ 0 := by
      intro h0
      have hdet0 : U.det = 0 := by
        rw [Matrix.det_fin_three]
        have c0 : U 0 0 = 0 := congr_fun h0 0
        have c1 : U 1 0 = 0 := congr_fun h0 1
        have c2 : U 2 0 = 0 := congr_fun h0 2
        simp [c0, c1, c2]
      rw [hdet0] at hU
      exact not_isUnit_zero hU
    have hb0 : gsVec3 B 0 = latticePoint A3Basis z0 := by
      funext r
      simp [gsVec3, basisVec, B, Matrix.mul_apply, latticePoint, Matrix.mulVec, dotProduct,
        intCastVec, z0]
    rw [hb0, latticePoint, sqNorm_mulVec_eq_dot_gram, gram_A3Basis]
    have hexp : dot (intCastVec z0) ((!![(2 : ℝ), -1, 0; -1, 2, -1; 0, -1, 2]).mulVec (intCastVec z0)) =
        ((z0 0 : ℝ)) ^ 2 + ((z0 0 : ℝ) - (z0 1 : ℝ)) ^ 2 +
        ((z0 1 : ℝ) - (z0 2 : ℝ)) ^ 2 + ((z0 2 : ℝ)) ^ 2 := by
      simp [dot, Matrix.mulVec, dotProduct, Fin.sum_univ_three, intCastVec]
      ring
    rw [hexp]
    have hint : (2 : ℤ) ≤ (z0 0) ^ 2 + (z0 0 - z0 1) ^ 2 + (z0 1 - z0 2) ^ 2 + (z0 2) ^ 2 := by
      have hne : z0 0 ≠ 0 ∨ z0 1 ≠ 0 ∨ z0 2 ≠ 0 := by
        by_contra h; push Not at h
        apply hz0; funext i; fin_cases i <;> tauto
      rcases hne with h0 | h1 | h2
      · by_cases h01 : z0 0 = z0 1
        · by_cases h12 : z0 1 = z0 2
          · have h2' : z0 2 ≠ 0 := by omega
            nlinarith [sq_pos_of_ne_zero h0, sq_pos_of_ne_zero h2']
          · nlinarith [sq_pos_of_ne_zero h0, sq_pos_of_ne_zero (sub_ne_zero.mpr h12)]
        · nlinarith [sq_pos_of_ne_zero h0, sq_pos_of_ne_zero (sub_ne_zero.mpr h01)]
      · by_cases h01 : z0 0 = z0 1
        · have h0' : z0 0 ≠ 0 := by omega
          by_cases h12 : z0 1 = z0 2
          · have h2' : z0 2 ≠ 0 := by omega
            nlinarith [sq_pos_of_ne_zero h0', sq_pos_of_ne_zero h2']
          · nlinarith [sq_pos_of_ne_zero h0', sq_pos_of_ne_zero (sub_ne_zero.mpr h12)]
        · by_cases h12 : z0 1 = z0 2
          · have h2' : z0 2 ≠ 0 := by omega
            nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h01), sq_pos_of_ne_zero h2']
          · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h01), sq_pos_of_ne_zero (sub_ne_zero.mpr h12)]
      · by_cases h12 : z0 1 = z0 2
        · by_cases h01 : z0 0 = z0 1
          · have h0' : z0 0 ≠ 0 := by omega
            nlinarith [sq_pos_of_ne_zero h0', sq_pos_of_ne_zero h2]
          · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h01), sq_pos_of_ne_zero h2]
        · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h12), sq_pos_of_ne_zero h2]
    exact_mod_cast hint
  -- Step 2: Gram–Schmidt determinant identity `‖b̃_0‖² ‖b̃_1‖² ‖b̃_2‖² = (det B)² = 4`
  have hdetB_sq : B.det ^ 2 = 4 := by
    have hUdet : U.det = 1 ∨ U.det = -1 := Int.isUnit_iff.mp hU
    have hUcast : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := by
      simpa using ((Int.castRingHom ℝ).map_det U).symm
    dsimp [B]
    rw [Matrix.det_mul, det_A3Basis, hUcast]
    rcases hUdet with h | h <;> rw [h] <;> norm_num
  have hg0_pos : 0 < sqNorm (gsVec3 B 0) := by linarith
  have hg0_ne : sqNorm (basisVec B 0) ≠ 0 := ne_of_gt hg0_pos
  have hdot01 : dot (gsVec3 B 0) (gsVec3 B 1) = 0 := by
    simp only [gsVec3]
    rw [dot_sub_right, dot_smul_right, dot_self_eq_sqNorm, dot_comm (basisVec B 0)]
    field_simp [hg0_ne]; ring
  have hg1_pos : 0 < sqNorm (gsVec3 B 1) := by
    rw [sqNorm_pos_iff]
    intro h0
    have hlin : B.mulVec ![-(dot (basisVec B 1) (basisVec B 0) / sqNorm (basisVec B 0)), 1, 0] = 0 := by
      have : gsVec3 B 1 =
          B.mulVec ![-(dot (basisVec B 1) (basisVec B 0) / sqNorm (basisVec B 0)), 1, 0] := by
        funext r
        simp [gsVec3, basisVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      rw [← this, h0]
    have hvec0 := mulVec_injective_of_isUnit_det hB (hlin.trans (Matrix.mulVec_zero B).symm)
    have := congr_fun hvec0 1
    simp at this
  have hg1_ne : sqNorm (gsVec3 B 1) ≠ 0 := ne_of_gt hg1_pos
  have hdot02 : dot (gsVec3 B 0) (gsVec3 B 2) = 0 := by
    have h1 : dot (gsVec3 B 0) (gsVec3 B 1) = 0 := hdot01
    simp only [gsVec3] at h1 ⊢
    rw [dot_sub_right, dot_sub_right, dot_smul_right, dot_smul_right, dot_self_eq_sqNorm, h1,
      mul_zero, sub_zero, dot_comm (basisVec B 0)]
    field_simp [hg0_ne]; ring
  have hdot12 : dot (gsVec3 B 1) (gsVec3 B 2) = 0 := by
    have h01 : dot (gsVec3 B 1) (gsVec3 B 0) = 0 := by rw [dot_comm]; exact hdot01
    have hne : sqNorm (basisVec B 1 - (dot (basisVec B 1) (basisVec B 0) / sqNorm (basisVec B 0)) • basisVec B 0) ≠ 0 :=
      hg1_ne
    simp only [gsVec3] at h01 ⊢
    rw [dot_sub_right, dot_sub_right, dot_smul_right, dot_smul_right, dot_self_eq_sqNorm, h01,
      mul_zero, sub_zero, dot_comm _ (basisVec B 2)]
    field_simp [hne]; ring
  -- Write `G_gs = B * R` with unitriangular `R` (`det R = 1`), so `det(G_gs) = det B`
  let μ10 : ℝ := dot (basisVec B 1) (gsVec3 B 0) / sqNorm (gsVec3 B 0)
  let μ20 : ℝ := dot (basisVec B 2) (gsVec3 B 0) / sqNorm (gsVec3 B 0)
  let μ21 : ℝ := dot (basisVec B 2) (gsVec3 B 1) / sqNorm (gsVec3 B 1)
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![1, -μ10, μ21 * μ10 - μ20; 0, 1, -μ21; 0, 0, 1]
  have hRdet : R.det = 1 := by
    dsimp [R]; simp [Matrix.det_fin_three]
  let Bgs : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => gsVec3 B j i
  have hBgs : Bgs = B * R := by
    ext i j
    fin_cases j
    · simp [Bgs, gsVec3, basisVec, R, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Bgs, gsVec3, basisVec, R, Matrix.mul_apply, Fin.sum_univ_three, μ10]
      ring
    · simp [Bgs, gsVec3, basisVec, R, Matrix.mul_apply, Fin.sum_univ_three, μ10, μ20, μ21]
      ring
  have hGgs : gram Bgs =
      !![sqNorm (gsVec3 B 0), 0, 0; 0, sqNorm (gsVec3 B 1), 0; 0, 0, sqNorm (gsVec3 B 2)] := by
    ext r s
    rw [gram_apply]
    have hcol : ∀ j : Fin 3, basisVec Bgs j = gsVec3 B j := fun j => rfl
    rw [hcol r, hcol s]
    fin_cases r <;> fin_cases s
    · exact dot_self_eq_sqNorm _
    · exact hdot01
    · exact hdot02
    · rw [dot_comm]; exact hdot01
    · exact dot_self_eq_sqNorm _
    · exact hdot12
    · rw [dot_comm]; exact hdot02
    · rw [dot_comm]; exact hdot12
    · exact dot_self_eq_sqNorm _
  have hprod : sqNorm (gsVec3 B 0) * sqNorm (gsVec3 B 1) * sqNorm (gsVec3 B 2) = 4 := by
    have hdet_gram : (gram Bgs).det = Bgs.det ^ 2 := by
      rw [gram, Matrix.det_mul, Matrix.det_transpose, sq]
    have hdet_Bgs : Bgs.det = B.det := by
      rw [hBgs, Matrix.det_mul, hRdet, mul_one]
    have hdet_diag : (gram Bgs).det =
        sqNorm (gsVec3 B 0) * sqNorm (gsVec3 B 1) * sqNorm (gsVec3 B 2) := by
      rw [hGgs]; simp [Matrix.det_fin_three]
    rw [hdet_diag, hdet_Bgs, hdetB_sq] at hdet_gram
    exact hdet_gram
  -- Step 3: AM–GM + cubic factorization `(s - √2)(s² + √2 s - 2 √2) ≥ 0` for `s = √‖b̃_0‖² ≥ √2`!
  let s : ℝ := Real.sqrt (sqNorm (gsVec3 B 0))
  have hs_ge : Real.sqrt 2 ≤ s := Real.sqrt_le_sqrt hnorm0_ge2
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hs_ge
  have hs_sq : s ^ 2 = sqNorm (gsVec3 B 0) := Real.sq_sqrt (le_of_lt hg0_pos)
  have h12_prod : sqNorm (gsVec3 B 1) * sqNorm (gsVec3 B 2) = 4 / s ^ 2 := by
    rw [hs_sq]
    exact eq_div_of_mul_eq (ne_of_gt hg0_pos) (by linarith)
  have hamgm : 4 / s ≤ sqNorm (gsVec3 B 1) + sqNorm (gsVec3 B 2) := by
    have hnn2 : 0 ≤ sqNorm (gsVec3 B 2) := sqNorm_nonneg _
    have hsq : (sqNorm (gsVec3 B 1) + sqNorm (gsVec3 B 2)) ^ 2 ≥
        4 * (sqNorm (gsVec3 B 1) * sqNorm (gsVec3 B 2)) := by
      nlinarith [sq_nonneg (sqNorm (gsVec3 B 1) - sqNorm (gsVec3 B 2))]
    rw [h12_prod] at hsq
    have h4 : (4 / s) ^ 2 ≤ (sqNorm (gsVec3 B 1) + sqNorm (gsVec3 B 2)) ^ 2 := by
      have : (4 / s) ^ 2 = 4 * (4 / s ^ 2) := by ring
      linarith
    have hsum_nn : 0 ≤ sqNorm (gsVec3 B 1) + sqNorm (gsVec3 B 2) := by linarith
    have h4s_nn : 0 ≤ 4 / s := by positivity
    nlinarith
  have hcubic : 2 + 2 * Real.sqrt 2 ≤ s ^ 2 + 4 / s := by
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hfac1 : 0 ≤ s - Real.sqrt 2 := sub_nonneg.mpr hs_ge
    have hfac2 : 0 ≤ s ^ 2 + Real.sqrt 2 * s - 2 * Real.sqrt 2 := by
      have hs2_ge2 : 2 ≤ s ^ 2 := by rw [hs_sq]; exact hnorm0_ge2
      have hss2 : 2 ≤ Real.sqrt 2 * s := by
        have h := mul_le_mul_of_nonneg_left hs_ge (Real.sqrt_nonneg 2)
        nlinarith [hsqrt2_sq]
      linarith
    have hid : s * (s ^ 2 + 4 / s - (2 + 2 * Real.sqrt 2)) =
        (s - Real.sqrt 2) * (s ^ 2 + Real.sqrt 2 * s - 2 * Real.sqrt 2) := by
      field_simp [ne_of_gt hs_pos]
      nlinarith [hsqrt2_sq]
    have hprod_nn : 0 ≤ s * (s ^ 2 + 4 / s - (2 + 2 * Real.sqrt 2)) := by
      rw [hid]; exact mul_nonneg hfac1 hfac2
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold babaiRadiusSq3
    linarith
  · rw [coveringRadiusSq_A3Basis]
    have h1lt : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

/-! ### 4. Spectral Gram-Matrix & Weighted-Graph Lattice Realization -/

/-- Every real symmetric positive-definite `n × n` matrix `G` is the Gram matrix `Bᵀ B`
of an invertible basis `B : Matrix (Fin n) (Fin n) ℝ` (its symmetric square root). -/
theorem exists_basis_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B.det ∧ gram B = G := by
  have hH : G.IsHermitian := hG.1
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))
  let B : Matrix (Fin n) (Fin n) ℝ := U * D * Uᵀ
  have hUU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hDsq : D * D = Matrix.diagonal hH.eigenvalues := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (le_of_lt (hG.eigenvalues_pos i))
  have hspec : G = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
  have hBT : Bᵀ = B := by
    dsimp [B, D]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hgram : gram B = G := by
    unfold gram
    rw [hBT]
    calc B * B = U * D * (Uᵀ * U) * D * Uᵀ := by simp [B, Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = G := by rw [hDsq, ← hspec]
  have hdet_pos : 0 < B.det := by
    have hUdet : U.det * U.det = 1 := by
      have := congr_arg Matrix.det hUU
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
    dsimp [B]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm, hUdet, one_mul]
    dsimp [D]
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hG.eigenvalues_pos i)
  exact ⟨B, isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos), hgram⟩

/-- Reduced graph Laplacian matrix `L_red(w) = ∑_{i < j} w_{ij} b_{ij} b_{ij}ᵀ` for symmetric
edge weights `w` on `Fin (n + 1)`. -/
def reducedLaplacian {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ p ∈ upperPairs (n + 1), w p.1 p.2 • Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)

lemma dot_mulVec_reducedLaplacian {n : ℕ} (w : Fin (n + 1) → Fin (n + 1) → ℝ) (x : Fin n → ℝ) :
    dot x ((reducedLaplacian w).mulVec x) =
      ∑ p ∈ upperPairs (n + 1),
        w p.1 p.2 * (Fin.cons (α := fun _ => ℝ) 0 x p.2 - Fin.cons (α := fun _ => ℝ) 0 x p.1) ^ 2 := by
  unfold reducedLaplacian
  have hmv : (∑ p ∈ upperPairs (n + 1),
        w p.1 p.2 • Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)).mulVec x =
      ∑ p ∈ upperPairs (n + 1),
        w p.1 p.2 • ((Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)).mulVec x) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hmv, dot_sum_right]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dot_smul_right]
  have hrank1 : dot x ((Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)).mulVec x) =
      (dot (redInc p.1 p.2) x) ^ 2 := by
    unfold dot Matrix.mulVec dotProduct Matrix.vecMulVec
    simp only [Matrix.of_apply, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrank1, dot_redInc]

/-- **Weighted-Graph Lattice Realization Theorem:**
Every connected nonnegatively weighted graph `(Fin (n + 1), w)` is realized by an invertible
basis `B : Matrix (Fin n) (Fin n) ℝ` and an obtuse superbase `S : ObtuseSuperbase B` whose
conorms satisfy `S.conorm i j = w i j` for all `i ≠ j` and `gram B = reducedLaplacian w`. -/
theorem exists_obtuseSuperbase_of_weightedGraph {n : ℕ}
    (w : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsymm : ∀ i j : Fin (n + 1), w i j = w j i)
    (hnn : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ w i j)
    (hconn : ∀ i : Fin (n + 1), Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < w a b) 0 i) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (S : ObtuseSuperbase B),
      IsUnit B.det ∧ gram B = reducedLaplacian w ∧
      ∀ i j : Fin (n + 1), i ≠ j → S.conorm i j = w i j := by
  let G := reducedLaplacian w
  have hGH : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext r s
    simp only [G, reducedLaplacian, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hGpd : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hGH, fun x hx => ?_⟩
    have hdot_eq : star x ⬝ᵥ G.mulVec x = dot x (G.mulVec x) := by
      simp [dot, dotProduct]
    rw [hdot_eq, dot_mulVec_reducedLaplacian]
    have hsum_nn : 0 ≤ ∑ p ∈ upperPairs (n + 1),
        w p.1 p.2 * (Fin.cons (α := fun _ => ℝ) 0 x p.2 - Fin.cons (α := fun _ => ℝ) 0 x p.1) ^ 2 :=
      Finset.sum_nonneg fun p hp =>
        mul_nonneg (hnn p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp))) (sq_nonneg _)
    refine lt_of_le_of_ne hsum_nn (Ne.symm fun hzero => hx ?_)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun p hp =>
      mul_nonneg (hnn p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp))) (sq_nonneg _)).mp hzero
    have hstep : ∀ a b : Fin (n + 1), a ≠ b → 0 < w a b →
        Fin.cons (α := fun _ => ℝ) 0 x a = Fin.cons (α := fun _ => ℝ) 0 x b := by
      intro a b hab hpos
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hz := hterm0 (a, b) (mem_upperPairs.mpr hlt)
        rcases mul_eq_zero.mp hz with hw0 | hsq0
        · linarith
        · linarith [sq_eq_zero_iff.mp hsq0]
      · have hz := hterm0 (b, a) (mem_upperPairs.mpr hgt)
        have hpos' : 0 < w b a := by rwa [hsymm] at hpos
        rcases mul_eq_zero.mp hz with hw0 | hsq0
        · linarith
        · linarith [sq_eq_zero_iff.mp hsq0]
    have hall0 : ∀ i : Fin (n + 1), Fin.cons (α := fun _ => ℝ) 0 x i = 0 := by
      intro i
      induction hconn i with
      | refl => simp
      | tail _ hbc ih => rw [← hstep _ _ hbc.1 hbc.2, ih]
    funext r
    simpa using hall0 r.succ
  obtain ⟨B, hB, hgramB⟩ := exists_basis_of_posDef hGpd
  -- Compute exact entries of `G = reducedLaplacian w`
  have hG_off : ∀ r s : Fin n, r ≠ s → G r s = -w r.succ s.succ := by
    intro r s hrs
    simp only [G, reducedLaplacian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    let p0 : Fin (n + 1) × Fin (n + 1) :=
      if r.succ < s.succ then (r.succ, s.succ) else (s.succ, r.succ)
    have hne : r.succ ≠ s.succ := fun h => hrs (Fin.succ_injective _ h)
    have hp0_mem : p0 ∈ upperPairs (n + 1) := by
      rw [mem_upperPairs]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [p0, hlt]
      · simp [p0, not_lt.mpr (le_of_lt hgt), hgt]
    rw [Finset.sum_eq_single p0]
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [p0, hlt, redInc, intCastVec, redIncInt, hne, hne.symm]
      · simp [p0, not_lt.mpr (le_of_lt hgt), redInc, intCastVec, redIncInt, hne, hne.symm, hsymm]
    · rintro ⟨a, b⟩ hp hne_p0
      have hlt : a < b := mem_upperPairs.mp hp
      have hprod : redInc a b r * redInc a b s = 0 := by
        by_cases hr : a = r.succ ∨ b = r.succ
        · by_cases hs : a = s.succ ∨ b = s.succ
          · exfalso
            rcases hr with rfl | rfl <;> rcases hs with h | h
            · exact hne h
            · rw [h] at hlt; apply hne_p0; ext <;> simp [p0, hlt, h]
            · rw [h] at hlt; apply hne_p0; ext <;> simp [p0, not_lt.mpr (le_of_lt hlt), h]
            · exact hne h
          · push Not at hs
            have h0 : redInc a b s = 0 := by simp [redInc, intCastVec, redIncInt, hs.1, hs.2]
            rw [h0, mul_zero]
        · push Not at hr
          have h0 : redInc a b r = 0 := by simp [redInc, intCastVec, redIncInt, hr.1, hr.2]
          rw [h0, zero_mul]
      rw [hprod, mul_zero]
    · intro hnot; exact absurd hp0_mem hnot
  have hG_diag : ∀ r : Fin n, G r r = ∑ k ∈ Finset.univ.erase r.succ, w r.succ k := by
    intro r
    simp only [G, reducedLaplacian, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
    have hterm : ∀ p ∈ upperPairs (n + 1),
        w p.1 p.2 * (redInc p.1 p.2 r * redInc p.1 p.2 r) =
        if p.1 = r.succ ∨ p.2 = r.succ then w p.1 p.2 else 0 := by
      intro p hp
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      by_cases h1 : p.1 = r.succ
      · have h2 : p.2 ≠ r.succ := fun h => hne (h1.trans h.symm)
        simp [redInc, intCastVec, redIncInt, h1, h2]
      · by_cases h2 : p.2 = r.succ
        · simp [redInc, intCastVec, redIncInt, h1, h2]
        · simp [redInc, intCastVec, redIncInt, h1, h2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => if r.succ < j then (r.succ, j) else (j, r.succ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : j ≠ r.succ := Finset.ne_of_mem_erase hj
      simp only [Finset.mem_filter, mem_upperPairs]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_lt.mpr (le_of_lt hlt), hlt]
      · simp [hgt]
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ ≠ r.succ := Finset.ne_of_mem_erase hj₁
      have h2 : j₂ ≠ r.succ := Finset.ne_of_mem_erase hj₂
      split_ifs at heq with c1 c2 c2
      · exact congr_arg Prod.snd heq
      · exact absurd (congr_arg Prod.fst heq).symm h2
      · exact absurd (congr_arg Prod.fst heq) h1
      · exact congr_arg Prod.fst heq
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, mem_upperPairs] at hp
      rcases hp with ⟨hlt, h1 | h2⟩
      · subst h1
        exact ⟨b, Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, Finset.mem_univ _⟩, by simp [hlt]⟩
      · subst h2
        exact ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩,
          by simp [not_lt.mpr (le_of_lt hlt)]⟩
    · intro j _
      split_ifs
      · rfl
      · exact hsymm r.succ j
  have hdot_all : ∀ i j : Fin (n + 1), i ≠ j →
      dot (superbaseVec B i) (superbaseVec B j) = -w i j := by
    have hdot_succ_zero : ∀ r : Fin n, dot (superbaseVec B 0) (superbaseVec B r.succ) = -w 0 r.succ := by
      intro r
      rw [superbaseVec_zero, superbaseVec_succ, dot_neg_left, dot_sum_left]
      have hsum : ∑ s : Fin n, dot (basisVec B s) (basisVec B r) = w 0 r.succ := by
        simp_rw [← gram_apply, hgramB]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hG_diag r]
        have hoff : ∑ s ∈ Finset.univ.erase r, G s r =
            -(∑ s ∈ Finset.univ.erase r, w r.succ s.succ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [hG_off s r (Finset.ne_of_mem_erase hs), hsymm s.succ r.succ]
        rw [hoff]
        have hsplit : ∑ k ∈ Finset.univ.erase r.succ, w r.succ k =
            w r.succ 0 + ∑ s ∈ Finset.univ.erase r, w r.succ s.succ := by
          have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase r.succ :=
            Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero r).symm, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase _ _ h0mem]
          congr 1
          refine Finset.sum_bij (fun k _ => k.pred (by
            have h1 := Finset.ne_of_mem_erase ‹_›; exact h1)) ?_ ?_ ?_ ?_
          · intro k hk
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            have hkr : k ≠ r.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            refine Finset.mem_erase.mpr ⟨fun h => hkr ?_, Finset.mem_univ _⟩
            calc k = (k.pred hk0).succ := (Fin.succ_pred k hk0).symm
              _ = r.succ := by rw [h]
          · intro k₁ hk₁ k₂ hk₂ h
            have h1 : k₁ ≠ 0 := (Finset.mem_erase.mp hk₁).1
            have h2 : k₂ ≠ 0 := (Finset.mem_erase.mp hk₂).1
            calc k₁ = (k₁.pred h1).succ := (Fin.succ_pred k₁ h1).symm
              _ = (k₂.pred h2).succ := by rw [h]
              _ = k₂ := Fin.succ_pred k₂ h2
          · intro s hs
            refine ⟨s.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero s,
              Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hs) (Fin.succ_injective _ h),
                Finset.mem_univ _⟩⟩, Fin.pred_succ s⟩
          · intro k hk
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            rw [Fin.succ_pred k hk0]
        rw [hsplit, hsymm r.succ 0]
        ring
      rw [hsum]
    intro i j
    refine Fin.cases ?_ (fun r => ?_) i
    · refine Fin.cases ?_ (fun s => ?_) j
      · intro h; exact absurd rfl h
      · intro _; exact hdot_succ_zero s
    · refine Fin.cases ?_ (fun s => ?_) j
      · intro _; rw [dot_comm, hdot_succ_zero r, hsymm]
      · intro hij
        have hrs : r ≠ s := fun h => hij (congr_arg Fin.succ h)
        rw [superbaseVec_succ, superbaseVec_succ, ← gram_apply, hgramB, hG_off r s hrs]
  let S : ObtuseSuperbase B :=
    { v := superbaseVec B
      basis_eq := superbaseVec_succ B
      sum_zero := sum_superbaseVec B
      obtuse := fun i j hij => by rw [hdot_all i j hij]; linarith [hnn i j hij] }
  refine ⟨B, S, hB, hgramB, fun i j hij => ?_⟩
  unfold ObtuseSuperbase.conorm
  change -dot (superbaseVec B i) (superbaseVec B j) = w i j
  rw [hdot_all i j hij, neg_neg]

/-! ### 5. Upgrade 2: Higher-Dimensional Extremals, `K_{a,b}`, `Θ(1,3,3)`, and `E_6` Separation -/

/-- **Upgrade 2A (Infinite Family of Even Cycles `C_{2k}`, `n = 2k - 1`, all `k ≥ 2`):**
For every `k ≥ 2`, there exists a full-rank `(2k - 1)`-dimensional lattice `Λ` whose
obtuse-superbase support graph is the unit-weighted even cycle `C_{2k}`, achieving exact
Banaszczyk equality `μ(Λ)² λ₁(Λ^*)² = (2k - 1) / 4`. -/
theorem evenCycle_extremal {k : ℕ} (hk : 2 ≤ k) :
    ∃ (B : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) ℝ) (S : ObtuseSuperbase B),
      IsUnit B.det ∧
      S.IsUnitRegular 2 ∧
      coveringRadiusSq B * lambda1Sq (dualBasis B) = ((2 * k - 1 : ℕ) : ℝ) / 4 := by
  have hm : 2 * k - 1 + 1 = 2 * k := by omega
  let m : ℕ := 2 * k - 1
  have hm_pos : 0 < m := by dsimp [m]; omega
  -- Define `C_{2k}` adjacency on `Fin (m + 1)` using `Fin (m + 1)` modular `+ 1`!
  let w : Fin (m + 1) → Fin (m + 1) → ℝ :=
    fun i j => if j = i + 1 ∨ i = j + 1 then 1 else 0
  have h1val : ((1 : Fin (m + 1)).val) = 1 := by
    have hlt : 1 < m + 1 := by dsimp [m]; omega
    exact Nat.mod_eq_of_lt hlt
  have hne1 : ∀ i : Fin (m + 1), i + 1 ≠ i := by
    intro i h
    have hv := congr_arg Fin.val h
    simp only [Fin.val_add, h1val] at hv
    have hm2 : 2 ≤ m + 1 := by dsimp [m]; omega
    by_cases hlt : i.val + 1 < m + 1
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : i.val + 1 = m + 1 := by omega
      rw [heq, Nat.mod_self] at hv; omega
  have hne2 : ∀ i : Fin (m + 1), i + 1 ≠ i - 1 := by
    intro i h
    have h2 : (1 : Fin (m + 1)) + 1 = 0 := by
      have hsub : (i + 1) - (i - 1) = 0 := by rw [h, sub_self]
      have hid : (i + 1) - (i - 1) = (1 : Fin (m + 1)) + 1 := by abel
      exact hid.symm.trans hsub
    have hv := congr_arg Fin.val h2
    simp only [Fin.val_add, h1val, Fin.val_zero] at hv
    have hgt : 2 < m + 1 := by dsimp [m]; omega
    rw [Nat.mod_eq_of_lt hgt] at hv
    omega
  have hsymm : ∀ i j : Fin (m + 1), w i j = w j i := by
    intro i j; unfold w; simp only [or_comm]
  have hnn : ∀ i j : Fin (m + 1), i ≠ j → 0 ≤ w i j := by
    intro i j _; unfold w; split_ifs <;> norm_num
  have hconn : ∀ i : Fin (m + 1), Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < w a b) 0 i := by
    have hrec : ∀ t : ℕ, ∀ (ht : t < m + 1),
        Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < w a b) 0 ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ t ih =>
        intro ht
        have ht' : t < m + 1 := by omega
        refine Relation.ReflTransGen.tail (ih ht') ?_
        have hstep : (⟨t + 1, ht⟩ : Fin (m + 1)) = (⟨t, ht'⟩ : Fin (m + 1)) + 1 := by
          ext; simp only [Fin.val_add, h1val]; exact (Nat.mod_eq_of_lt ht).symm
        refine ⟨by rw [hstep]; exact (hne1 _).symm, ?_⟩
        unfold w; rw [hstep, ite_eq_left (Or.inl rfl)]; norm_num
    intro i
    exact hrec i.val i.isLt
  obtain ⟨B, S, hB, _, hcon⟩ := exists_obtuseSuperbase_of_weightedGraph w hsymm hnn hconn
  have hreg : S.IsUnitRegular 2 := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [hcon i j hij]; unfold w; split_ifs <;> simp
    · have h1 : ∑ j ∈ Finset.univ.erase i, S.conorm i j =
          ∑ j ∈ Finset.univ.erase i, w i j :=
        Finset.sum_congr rfl fun j hj => hcon i j (Finset.ne_of_mem_erase hj).symm
      rw [h1]
      have hpair : ∑ j ∈ Finset.univ.erase i, w i j =
          ∑ j ∈ ({i + 1, i - 1} : Finset (Fin (m + 1))), w i j := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          rcases hj with rfl | rfl
          · exact hne1 i
          · intro h; exact hne1 (i - 1) (by rw [sub_add_cancel]; exact h.symm)
        · intro j _ hjnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
          have h1' : j ≠ i + 1 := hjnot.1
          have h2' : i ≠ j + 1 := fun h => hjnot.2 (by rw [h]; abel)
          simp [w, h1', h2']
      rw [hpair, Finset.sum_insert (by simp [hne2 i]), Finset.sum_singleton]
      have hw1 : w i (i + 1) = 1 := by simp [w]
      have hw2 : w i (i - 1) = 1 := by
        have hsub : i = (i - 1) + 1 := by abel
        unfold w
        rw [ite_eq_left (Or.inr hsub)]
      rw [hw1, hw2]; norm_num
  have hbip : ∃ c : Fin (m + 1) → Bool, ∀ i j : Fin (m + 1), 0 < S.conorm i j → c i ≠ c j := by
    refine ⟨fun i => decide (i.val % 2 = 0), fun i j hpos => ?_⟩
    have hij : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
    rw [hcon i j hij] at hpos
    have hadj : j = i + 1 ∨ i = j + 1 := by
      unfold w at hpos; by_contra h; simp [h] at hpos
    have hpar : ∀ a : Fin (m + 1), (a + 1).val % 2 ≠ a.val % 2 := by
      intro a
      simp only [Fin.val_add, h1val]
      by_cases hlast : a.val + 1 < m + 1
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have heq : a.val + 1 = m + 1 := by omega
        rw [heq, Nat.mod_self]
        have heven : (m + 1) % 2 = 0 := by omega
        omega
    rcases hadj with rfl | rfl
    · intro hb
      have hiff : (i.val % 2 = 0) ↔ ((i + 1).val % 2 = 0) := by
        simpa using congr_arg (fun b => b = true) hb
      have hp := hpar i
      omega
    · intro hb
      have hiff : ((j + 1).val % 2 = 0) ↔ (j.val % 2 = 0) := by
        simpa using congr_arg (fun b => b = true) hb
      have hp := hpar j
      omega
  -- Cyclic shift `σ_t(x) = x + t` acts transitively on all `2k` edges!
  have hext : coveringRadiusSq B * lambda1Sq (dualBasis B) = (m : ℝ) / 4 := by
    refine S.edgeTransitive_regular_bipartite_extremal hm_pos hB (by omega) hreg hbip ?_
    intro a b c e hab hce
    have hab' : b = a + 1 ∨ a = b + 1 := by
      have h := hab.2; rw [hcon a b hab.1] at h
      unfold w at h; by_contra hn; simp [hn] at h
    have hce' : e = c + 1 ∨ c = e + 1 := by
      have h := hce.2; rw [hcon c e hce.1] at h
      unfold w at h; by_contra hn; simp [hn] at h
    have hshift : ∀ t : Fin (m + 1),
        ∃ σ : Equiv.Perm (Fin (m + 1)),
          (∀ x, σ x = x + t) ∧ (∀ i j, S.conorm (σ i) (σ j) = S.conorm i j) := by
      intro t
      let σ : Equiv.Perm (Fin (m + 1)) :=
        { toFun := fun x => x + t, invFun := fun x => x - t,
          left_inv := fun x => add_sub_cancel_right x t,
          right_inv := fun x => sub_add_cancel x t }
      refine ⟨σ, fun _ => rfl, fun i j => ?_⟩
      by_cases hij : i = j
      · subst hij
        unfold ObtuseSuperbase.conorm
        rw [dot_self_eq_sqNorm, dot_self_eq_sqNorm, S.sqNorm_v_eq_sum_conorm,
          S.sqNorm_v_eq_sum_conorm, hreg.2, hreg.2]
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        rw [hcon _ _ hne, hcon _ _ hij]
        unfold w
        have heq1 : (σ j = σ i + 1) ↔ (j = i + 1) := by
          dsimp [σ]; constructor <;> intro h
          · calc j = (j + t) - t := by abel
              _ = (i + t + 1) - t := by rw [h]
              _ = i + 1 := by abel
          · rw [h]; abel
        have heq2 : (σ i = σ j + 1) ↔ (i = j + 1) := by
          dsimp [σ]; constructor <;> intro h
          · calc i = (i + t) - t := by abel
              _ = (j + t + 1) - t := by rw [h]
              _ = j + 1 := by abel
          · rw [h]; abel
        simp [heq1, heq2]
    rcases hab' with rfl | rfl <;> rcases hce' with rfl | rfl
    · obtain ⟨σ, hσ, hσc⟩ := hshift (c - a)
      exact ⟨σ, hσc, Or.inl ⟨by rw [hσ]; abel, by rw [hσ]; abel⟩⟩
    · obtain ⟨σ, hσ, hσc⟩ := hshift (e - a)
      exact ⟨σ, hσc, Or.inr ⟨by rw [hσ]; abel, by rw [hσ]; abel⟩⟩
    · obtain ⟨σ, hσ, hσc⟩ := hshift (c - b)
      exact ⟨σ, hσc, Or.inr ⟨by rw [hσ]; abel, by rw [hσ]; abel⟩⟩
    · obtain ⟨σ, hσ, hσc⟩ := hshift (e - b)
      exact ⟨σ, hσc, Or.inl ⟨by rw [hσ]; abel, by rw [hσ]; abel⟩⟩
  exact ⟨B, S, hB, hreg, hext⟩

/-- **Upgrade 2B (Infinite Family of Hypercubes `Q_d`, `n = 2^d - 1`, all `d ≥ 1`):**
For every `d ≥ 1`, there exists a full-rank `(2^d - 1)`-dimensional lattice `Λ` whose
obtuse-superbase support graph is the `d`-dimensional hypercube `Q_d`, achieving exact
Banaszczyk equality `μ(Λ)² λ₁(Λ^*)² = (2^d - 1) / 4`. -/
theorem hypercube_extremal {d : ℕ} (hd : 1 ≤ d) :
    ∃ (B : Matrix (Fin (2 ^ d - 1)) (Fin (2 ^ d - 1)) ℝ) (S : ObtuseSuperbase B),
      IsUnit B.det ∧
      S.IsUnitRegular d ∧
      coveringRadiusSq B * lambda1Sq (dualBasis B) = ((2 ^ d - 1 : ℕ) : ℝ) / 4 := by
  let m : ℕ := 2 ^ d - 1
  have hm1 : m + 1 = 2 ^ d := by
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    dsimp [m]; omega
  have hm_pos : 0 < m := by
    have h2 : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    dsimp [m]; omega
  -- Work on binary vectors `Fin d → Bool` via an equivalence `e : Fin (m + 1) ≃ (Fin d → Bool)`!
  have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (Fin d → Bool) := by
    simp [hm1]
  let e : Fin (m + 1) ≃ (Fin d → Bool) := Fintype.equivOfCardEq hcard
  -- Shift so `e 0 = fun _ => false` (even cleaner: we don't even need `e 0 = 0`, any vertex works!)
  let adjB : (Fin d → Bool) → (Fin d → Bool) → Prop :=
    fun x y => ∃ r : Fin d, y = Function.update x r (!x r)
  have hadjB_symm : ∀ x y : Fin d → Bool, adjB x y ↔ adjB y x := by
    have himp : ∀ x y : Fin d → Bool, adjB x y → adjB y x := by
      rintro x y ⟨r, rfl⟩
      refine ⟨r, ?_⟩
      funext k
      by_cases h : k = r
      · subst h; simp
      · simp [Function.update_of_ne h]
    exact fun x y => ⟨himp x y, himp y x⟩
  have hadjB_irrefl : ∀ x : Fin d → Bool, ¬ adjB x x := by
    rintro x ⟨r, hr⟩
    have h := congr_fun hr r
    simp at h
  classical
  let w : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => if adjB (e i) (e j) then 1 else 0
  have hsymm : ∀ i j : Fin (m + 1), w i j = w j i := by
    intro i j; unfold w; simp [hadjB_symm]
  have hnn : ∀ i j : Fin (m + 1), i ≠ j → 0 ≤ w i j := by
    intro i j _; unfold w; split_ifs <;> norm_num
  -- Connectedness: flip differing coordinates one by one!
  have hconn : ∀ i : Fin (m + 1), Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < w a b) 0 i := by
    have hreach : ∀ k : ℕ, ∀ x y : Fin d → Bool,
        (Finset.univ.filter (fun r : Fin d => x r ≠ y r)).card = k →
        Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < w a b) (e.symm x) (e.symm y) := by
      intro k
      induction k with
      | zero =>
        intro x y h0
        have hxy : x = y := by
          funext r
          by_contra hne
          have hmem : r ∈ Finset.univ.filter (fun r : Fin d => x r ≠ y r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty r hmem
        subst hxy
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro x y hcard'
        have hne : (Finset.univ.filter (fun r : Fin d => x r ≠ y r)).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨r0, hr0⟩ := hne
        have hr0_ne : x r0 ≠ y r0 := (Finset.mem_filter.mp hr0).2
        let x' : Fin d → Bool := Function.update x r0 (!x r0)
        have hstep : (e.symm x) ≠ (e.symm x') ∧ 0 < w (e.symm x) (e.symm x') := by
          refine ⟨fun h => hadjB_irrefl x ⟨r0, e.symm.injective h⟩, ?_⟩
          unfold w; simp only [Equiv.apply_symm_apply]
          have hadj : adjB x x' := ⟨r0, rfl⟩
          simp [hadj]
        have hdiff : Finset.univ.filter (fun r : Fin d => x' r ≠ y r) =
            (Finset.univ.filter (fun r : Fin d => x r ≠ y r)).erase r0 := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, x']
          by_cases hr : r = r0
          · subst hr
            simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false, not_not]
            cases hx : x r <;> cases hy : y r <;> simp [hx, hy] at hr0_ne ⊢
          · simp [hr]
        have hcard'' : (Finset.univ.filter (fun r : Fin d => x' r ≠ y r)).card = k := by
          rw [hdiff, Finset.card_erase_of_mem hr0, hcard']; omega
        exact Relation.ReflTransGen.head hstep (ih x' y hcard'')
    intro i
    simpa using hreach (Finset.univ.filter (fun r : Fin d => (e 0) r ≠ (e i) r)).card (e 0) (e i) rfl
  obtain ⟨B, S, hB, _, hcon⟩ := exists_obtuseSuperbase_of_weightedGraph w hsymm hnn hconn
  have hreg : S.IsUnitRegular d := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [hcon i j hij]; unfold w; split_ifs <;> simp
    · have h1 : ∑ j ∈ Finset.univ.erase i, S.conorm i j = ∑ j ∈ Finset.univ.erase i, w i j :=
        Finset.sum_congr rfl fun j hj => hcon i j (Finset.ne_of_mem_erase hj).symm
      rw [h1]
      have hnb : ∑ j ∈ Finset.univ.erase i, w i j =
          ∑ _r : Fin d, (1 : ℝ) := by
        let fnb : Fin d → Fin (m + 1) := fun r => e.symm (Function.update (e i) r (!(e i r)))
        have hfnb_inj : Function.Injective fnb := by
          intro r₁ r₂ heq
          have hupd := e.symm.injective heq
          by_contra hne
          have h := congr_fun hupd r₁
          simp [Function.update_of_ne hne] at h
        have hfnb_mem : ∀ r : Fin d, fnb r ∈ Finset.univ.erase i := by
          intro r
          refine Finset.mem_erase.mpr ⟨fun h => hadjB_irrefl (e i) ⟨r, ?_⟩, Finset.mem_univ _⟩
          have := congr_arg e h
          simpa [fnb] using this.symm
        have hfilt : ∑ j ∈ Finset.univ.erase i, w i j =
            ∑ j ∈ Finset.univ.image fnb, w i j := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro j hj
            rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
            exact hfnb_mem r
          · intro j _ hjnot
            unfold w
            have hnot : ¬ adjB (e i) (e j) := by
              rintro ⟨r, hr⟩
              apply hjnot
              exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by
                dsimp [fnb]; rw [← hr, Equiv.symm_apply_apply]⟩
            simp [hnot]
        rw [hfilt, Finset.sum_image (fun r₁ _ r₂ _ h => hfnb_inj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold w; simp only [fnb, Equiv.apply_symm_apply]
        have hadj : adjB (e i) (Function.update (e i) r (!(e i r))) := ⟨r, rfl⟩
        simp [hadj]
      rw [hnb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  -- Bipartition by parity of `true`-coordinates!
  have hbip : ∃ c : Fin (m + 1) → Bool, ∀ i j : Fin (m + 1), 0 < S.conorm i j → c i ≠ c j := by
    let par : (Fin d → Bool) → Bool := fun x =>
      decide ((Finset.univ.filter (fun r : Fin d => x r = true)).card % 2 = 0)
    refine ⟨fun i => par (e i), fun i j hpos => ?_⟩
    have hij : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
    rw [hcon i j hij] at hpos
    have hadj : adjB (e i) (e j) := by
      unfold w at hpos; by_contra h; simp [h] at hpos
    rcases hadj with ⟨r0, hr0⟩
    dsimp only
    rw [hr0]
    cases hval : e i r0
    · -- Flipping `false` to `true` inserts `r0` into the `true`-set (card increases by 1)
      have hset : Finset.univ.filter (fun r : Fin d => Function.update (e i) r0 (!(e i r0)) r = true) =
          insert r0 (Finset.univ.filter (fun r : Fin d => e i r = true)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h : r = r0
        · subst h; simp [hval]
        · simp [h]
      have hnot : r0 ∉ Finset.univ.filter (fun r : Fin d => e i r = true) := by simp [hval]
      have hcard' : (Finset.univ.filter (fun r : Fin d => Function.update (e i) r0 (!(e i r0)) r = true)).card =
          (Finset.univ.filter (fun r : Fin d => e i r = true)).card + 1 := by
        rw [hset, Finset.card_insert_of_notMem hnot]
      intro hb
      have hiff := eq_iff_iff.mp (congr_arg (fun b => b = true) hb)
      dsimp only [par] at hiff
      rw [hval] at hcard'
      rw [hcard'] at hiff
      simp only [decide_eq_true_eq] at hiff
      omega
    · -- Flipping `true` to `false` erases `r0` from the `true`-set (card decreases by 1)
      have hset : Finset.univ.filter (fun r : Fin d => Function.update (e i) r0 (!(e i r0)) r = true) =
          (Finset.univ.filter (fun r : Fin d => e i r = true)).erase r0 := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases h : r = r0
        · subst h; simp [hval]
        · simp [h]
      have hmem : r0 ∈ Finset.univ.filter (fun r : Fin d => e i r = true) := by simp [hval]
      have hcard' : (Finset.univ.filter (fun r : Fin d => Function.update (e i) r0 (!(e i r0)) r = true)).card + 1 =
          (Finset.univ.filter (fun r : Fin d => e i r = true)).card := by
        rw [hset, Finset.card_erase_add_one hmem]
      intro hb
      have hiff := eq_iff_iff.mp (congr_arg (fun b => b = true) hb)
      dsimp only [par] at hiff
      rw [hval] at hcard'
      rw [← hcard'] at hiff
      simp only [decide_eq_true_eq] at hiff
      omega
  -- Edge-transitivity of `Q_d`: coordinate permutation + bitwise XOR!
  have hext : coveringRadiusSq B * lambda1Sq (dualBasis B) = (m : ℝ) / 4 := by
    refine S.edgeTransitive_regular_bipartite_extremal hm_pos hB (by omega) hreg hbip ?_
    intro a b c f hab hcf
    have hab' : adjB (e a) (e b) := by
      have h := hab.2; rw [hcon a b hab.1] at h; unfold w at h; by_contra hn; simp [hn] at h
    have hcf' : adjB (e c) (e f) := by
      have h := hcf.2; rw [hcon c f hcf.1] at h; unfold w at h; by_contra hn; simp [hn] at h
    rcases hab' with ⟨r1, hr1⟩
    rcases hcf' with ⟨r2, hr2⟩
    let τ : Equiv.Perm (Fin d) := Equiv.swap r1 r2
    let mask : Fin d → Bool := fun k => xor (e a (τ k)) (e c k)
    let actB : (Fin d → Bool) → (Fin d → Bool) := fun x k => xor (x (τ k)) (mask k)
    let invB : (Fin d → Bool) → (Fin d → Bool) := fun y k => xor (y (τ k)) (mask (τ k))
    have hact_left : ∀ x, invB (actB x) = x := by
      intro x; funext k
      simp only [invB, actB, τ, Equiv.swap_apply_self]
      cases x k <;> cases mask (Equiv.swap r1 r2 k) <;> rfl
    have hact_right : ∀ y, actB (invB y) = y := by
      intro y; funext k
      simp only [invB, actB, τ, Equiv.swap_apply_self]
      cases y k <;> cases mask k <;> rfl
    let σB : Equiv.Perm (Fin d → Bool) := ⟨actB, invB, hact_left, hact_right⟩
    let σ : Equiv.Perm (Fin (m + 1)) := e.trans (σB.trans e.symm)
    have hσ_adj : ∀ x y : Fin d → Bool, adjB (σB x) (σB y) ↔ adjB x y := by
      have himp : ∀ (μ : Fin d → Bool) (x y : Fin d → Bool),
          adjB x y → adjB (fun k => xor (x (τ k)) (μ k)) (fun k => xor (y (τ k)) (μ k)) := by
        rintro μ x y ⟨r, rfl⟩
        refine ⟨τ r, ?_⟩
        funext k
        by_cases hk : k = τ r
        · subst hk
          simp only [Function.update_self, τ, Equiv.swap_apply_self]
          cases x r <;> cases μ (Equiv.swap r1 r2 r) <;> rfl
        · have hne : τ k ≠ r := fun h => hk (by rw [← h]; simp [τ])
          simp [Function.update_of_ne hk, Function.update_of_ne hne]
      intro x y
      refine ⟨fun h => ?_, himp mask x y⟩
      have h' := himp (fun k => mask (τ k)) (σB x) (σB y) h
      have hx : (fun k => xor ((σB x) (τ k)) (mask (τ k))) = x := hact_left x
      have hy : (fun k => xor ((σB y) (τ k)) (mask (τ k))) = y := hact_left y
      rwa [hx, hy] at h'
    refine ⟨σ, fun i j => ?_, Or.inl ⟨?_, ?_⟩⟩
    · by_cases hij : i = j
      · subst hij
        unfold ObtuseSuperbase.conorm
        rw [dot_self_eq_sqNorm, dot_self_eq_sqNorm, S.sqNorm_v_eq_sum_conorm,
          S.sqNorm_v_eq_sum_conorm, hreg.2, hreg.2]
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        rw [hcon _ _ hne, hcon _ _ hij]
        unfold w
        have he1 : e (σ i) = σB (e i) := by simp [σ]
        have he2 : e (σ j) = σB (e j) := by simp [σ]
        simp only [he1, he2, hσ_adj]
    · apply e.injective
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, σB, Equiv.coe_fn_mk, actB, mask]
      funext k
      cases e a (τ k) <;> cases e c k <;> rfl
    · apply e.injective
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, σB, Equiv.coe_fn_mk, actB, mask]
      rw [hr1, hr2]
      funext k
      by_cases hk : k = r2
      · rw [hk]
        have hτ : τ r2 = r1 := Equiv.swap_apply_right r1 r2
        rw [hτ, Function.update_self, Function.update_self]
        cases e a r1 <;> cases e c r2 <;> rfl
      · have hτne : τ k ≠ r1 := fun h => hk (by
          have h' := congr_arg τ h
          simpa [τ] using h')
        rw [Function.update_of_ne hτne, Function.update_of_ne hk]
        cases e a (τ k) <;> cases e c k <;> rfl
  exact ⟨B, S, hB, hreg, hext⟩

private lemma completeBipartite_int_ineq {a b n : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hn1 : n + 1 = a + b)
    (hcond : a = 1 ∨ b = 1 ∨ (a ≤ b + 1 ∧ b ≤ a + 1))
    (z : Fin (n + 1) → ℤ) (hz_ne : z ≠ 0) (hz_tot : ∑ i : Fin (n + 1), z i = 0) :
    let L : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => i.val < a)
    let R : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => a ≤ i.val)
    (n : ℤ) ≤ (a : ℤ) * (∑ i ∈ L, (z i) ^ 2) + (b : ℤ) * (∑ j ∈ R, (z j) ^ 2) -
      |∑ i ∈ L, z i| ^ 2 := by
  intro L R
  have hLcard : L.card = a := by
    let emb : Fin a ↪ Fin (n + 1) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congr_arg (Fin.val : Fin (n + 1) → ℕ) h)⟩
    have hbij : L = (Finset.univ : Finset (Fin a)).map emb := by
      ext x; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hx; exact ⟨⟨x.val, hx⟩, by ext; rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hRcard : R.card = b := by
    have hdisj : Disjoint L R := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : L ∪ R = Finset.univ := by
      ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.val a
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hLcard] at htot
    omega
  let P : ℤ := ∑ i ∈ L, (z i) ^ 2
  let Q : ℤ := ∑ j ∈ R, (z j) ^ 2
  let Aint : ℤ := ∑ i ∈ L, z i
  let m : ℤ := |Aint|
  change (n : ℤ) ≤ (a : ℤ) * P + (b : ℤ) * Q - m ^ 2
  have hRsum_int : ∑ j ∈ R, z j = -Aint := by
    have hdisj : Disjoint L R := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : L ∪ R = Finset.univ := by
      ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.val a
    have h := Finset.sum_union hdisj (f := z)
    rw [hunion, hz_tot] at h
    linarith
  have hP_ge_m : m ≤ P := by
    have h1 : |∑ i ∈ L, z i| ≤ ∑ i ∈ L, |z i| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ L, |z i| ≤ ∑ i ∈ L, (z i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      nlinarith [abs_nonneg (z i)]
    dsimp [m, Aint, P]; linarith
  have hQ_ge_m : m ≤ Q := by
    have h1 : |∑ j ∈ R, z j| ≤ ∑ j ∈ R, |z j| := Finset.abs_sum_le_sum_abs _ _
    rw [hRsum_int, abs_neg] at h1
    have h2 : ∑ j ∈ R, |z j| ≤ ∑ j ∈ R, (z j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      nlinarith [abs_nonneg (z j)]
    dsimp [m, Aint, Q]; linarith
  have haP_cs : m ^ 2 ≤ (a : ℤ) * P := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℤ)) z
    simp only [one_mul, one_pow, Finset.sum_const, hLcard, nsmul_eq_mul, mul_one] at hcs
    dsimp [m, Aint, P]; rw [sq_abs]; exact hcs
  have hbQ_cs : m ^ 2 ≤ (b : ℤ) * Q := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℤ)) z
    simp only [one_mul, one_pow, Finset.sum_const, hRcard, nsmul_eq_mul, mul_one,
      hRsum_int, neg_sq] at hcs
    dsimp [m, Aint, Q]; rw [sq_abs]; exact hcs
  have hn_int : (n : ℤ) = (a : ℤ) + (b : ℤ) - 1 := by omega
  have hm_nn : 0 ≤ m := abs_nonneg Aint
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hcond with ha1 | hb1 | ⟨hab1, hba1⟩
  · have hQpos : 1 ≤ Q := by
      by_contra hQ0
      have hQz : Q = 0 := by omega
      have hR0 : ∀ j ∈ R, z j = 0 := fun j hj => by
        have hle := Finset.single_le_sum (f := fun k => (z k) ^ 2) (fun _ _ => sq_nonneg _) hj
        have hsq0 : (z j) ^ 2 = 0 := by dsimp [Q] at hQz; nlinarith [sq_nonneg (z j)]
        exact sq_eq_zero_iff.mp hsq0
      have hA0 : Aint = 0 := by
        have : ∑ j ∈ R, z j = 0 := Finset.sum_eq_zero hR0
        linarith
      have hLsing : L = {0} := by
        ext k; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk; ext; simp only [Fin.val_zero]; omega
        · rintro rfl; simp only [Fin.val_zero]; omega
      have hAeq : Aint = z 0 := by dsimp [Aint]; rw [hLsing, Finset.sum_singleton]
      have hL0 : ∀ i ∈ L, z i = 0 := fun i hi => by
        rw [hLsing, Finset.mem_singleton] at hi
        rw [hi, ← hAeq]; exact hA0
      apply hz_ne; funext i
      by_cases hi : i.val < a
      · exact hL0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · exact hR0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hi⟩)
    have ha1z : (a : ℤ) = 1 := by exact_mod_cast ha1
    nlinarith
  · have hPpos : 1 ≤ P := by
      by_contra hP0
      have hPz : P = 0 := by omega
      have hL0 : ∀ i ∈ L, z i = 0 := fun i hi => by
        have hle := Finset.single_le_sum (f := fun k => (z k) ^ 2) (fun _ _ => sq_nonneg _) hi
        have hsq0 : (z i) ^ 2 = 0 := by dsimp [P] at hPz; nlinarith [sq_nonneg (z i)]
        exact sq_eq_zero_iff.mp hsq0
      have hA0 : Aint = 0 := Finset.sum_eq_zero hL0
      let r0 : Fin (n + 1) := ⟨a, by omega⟩
      have hRsing : R = {r0} := by
        ext k; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk; have hklt := k.isLt; ext; dsimp [r0]; omega
        · rintro rfl; dsimp [r0]; omega
      have hReq : ∑ k ∈ R, z k = z r0 := by rw [hRsing, Finset.sum_singleton]
      have hR0 : ∀ j ∈ R, z j = 0 := fun j hj => by
        rw [hRsing, Finset.mem_singleton] at hj
        rw [hj, ← hReq, hRsum_int, hA0, neg_zero]
      apply hz_ne; funext i
      by_cases hi : i.val < a
      · exact hL0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · exact hR0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hi⟩)
    have hb1z : (b : ℤ) = 1 := by exact_mod_cast hb1
    nlinarith
  · have hab1z : (a : ℤ) ≤ (b : ℤ) + 1 := by exact_mod_cast hab1
    have hba1z : (b : ℤ) ≤ (a : ℤ) + 1 := by exact_mod_cast hba1
    by_cases hm0 : m = 0
    · have hA0 : Aint = 0 := abs_eq_zero.mp hm0
      have hPQ2 : 2 ≤ P ∨ 2 ≤ Q := by
        have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
          by_contra h; push Not at h; exact hz_ne (funext h)
        obtain ⟨i0, hi0⟩ := hex
        by_cases hiL : i0.val < a
        · left
          have hi0L : i0 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiL⟩
          have hPpos : 0 < P := by
            have := Finset.single_le_sum (f := fun i => (z i) ^ 2) (fun _ _ => sq_nonneg _) hi0L
            nlinarith [sq_pos_of_ne_zero hi0]
          have hPeven : 2 ∣ P := by
            have hsub : ∑ i ∈ L, ((z i) ^ 2 - z i) = P := by
              rw [Finset.sum_sub_distrib]; dsimp [P, Aint] at hA0 ⊢; linarith
            rw [← hsub]
            refine Finset.dvd_sum fun i _ => even_iff_two_dvd.mp ?_
            rcases Int.even_or_odd (z i) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
            · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
          rcases hPeven with ⟨k, hk⟩; omega
        · right
          have hiR : a ≤ i0.val := Nat.le_of_not_lt hiL
          have hi0R : i0 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR⟩
          have hQpos : 0 < Q := by
            have := Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun _ _ => sq_nonneg _) hi0R
            nlinarith [sq_pos_of_ne_zero hi0]
          have hQeven : 2 ∣ Q := by
            have hsub : ∑ j ∈ R, ((z j) ^ 2 - z j) = Q := by
              rw [Finset.sum_sub_distrib]; dsimp [Q] at hRsum_int ⊢; linarith
            rw [← hsub]
            refine Finset.dvd_sum fun j _ => even_iff_two_dvd.mp ?_
            rcases Int.even_or_odd (z j) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
            · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
          rcases hQeven with ⟨k, hk⟩; omega
      rw [hm0]; rcases hPQ2 with hP2 | hQ2 <;> nlinarith
    · by_cases hm1 : m = 1
      · rw [hm1] at hP_ge_m hQ_ge_m ⊢; nlinarith
      · have hm2 : 2 ≤ m := by omega
        have hQ2 : 2 ≤ Q := le_trans hm2 hQ_ge_m
        have hb2Q : 2 * (b : ℤ) ≤ (b : ℤ) * Q := by nlinarith
        nlinarith

/-- **Upgrade 2C (Complete Classification of `K_{a, b}` Extremality, all `a, b ≥ 1`):**
For all `a, b ≥ 1` (`n = a + b - 1`), the unit-weighted complete bipartite graph lattice
`Λ(K_{a, b})` has an obtuse superbase with support graph `K_{a, b}`, and achieves exact
Banaszczyk equality `μ(Λ)² λ₁(Λ^*)² = n / 4` **if and only if** `a = 1 ∨ b = 1 ∨ |a - b| ≤ 1`
(i.e., either a star tree `ℤ^n` with `min(a, b) = 1`, or balanced with `a ≤ b + 1 ∧ b ≤ a + 1`). -/
theorem completeBipartite_extremal_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ (B : Matrix (Fin (a + b - 1)) (Fin (a + b - 1)) ℝ) (S : ObtuseSuperbase B),
      IsUnit B.det ∧
      (∀ i j : Fin (a + b - 1 + 1), i ≠ j →
        S.conorm i j = if (i.val < a ∧ a ≤ j.val) ∨ (j.val < a ∧ a ≤ i.val) then 1 else 0) ∧
      (coveringRadiusSq B * lambda1Sq (dualBasis B) = ((a + b - 1 : ℕ) : ℝ) / 4 ↔
        a = 1 ∨ b = 1 ∨ (a ≤ b + 1 ∧ b ≤ a + 1)) := by
  let n : ℕ := a + b - 1
  have hn1 : n + 1 = a + b := by dsimp [n]; omega
  have hn_pos : 0 < n := by dsimp [n]; omega
  let w : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun i j => if (i.val < a ∧ a ≤ j.val) ∨ (j.val < a ∧ a ≤ i.val) then 1 else 0
  have hsymm : ∀ i j : Fin (n + 1), w i j = w j i := by
    intro i j; unfold w; by_cases h1 : i.val < a ∧ a ≤ j.val <;>
      by_cases h2 : j.val < a ∧ a ≤ i.val <;> simp [h1, h2]
  have hnn : ∀ i j : Fin (n + 1), i ≠ j → 0 ≤ w i j := by
    intro i j _; unfold w; split_ifs <;> norm_num
  have ha0 : 0 < a := by omega
  have hconn : ∀ i : Fin (n + 1), Relation.ReflTransGen (fun u v => u ≠ v ∧ 0 < w u v) 0 i := by
    let r0 : Fin (n + 1) := ⟨a, by omega⟩
    have h0r : (0 : Fin (n + 1)) ≠ r0 ∧ 0 < w 0 r0 := by
      refine ⟨fun h => by have := congr_arg Fin.val h; dsimp [r0] at this; omega, ?_⟩
      unfold w; dsimp [r0]; simp [ha0]
    intro i
    by_cases hi : i.val < a
    · by_cases hi0 : i = 0
      · subst hi0; exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single h0r) ?_
        refine ⟨fun h => by have := congr_arg Fin.val h; dsimp [r0] at this; omega, ?_⟩
        unfold w; dsimp [r0]; simp [hi]
    · refine Relation.ReflTransGen.single ?_
      refine ⟨fun h => by have := congr_arg Fin.val h; simp at this; omega, ?_⟩
      unfold w; simp [ha0, Nat.le_of_not_lt hi]
  obtain ⟨B, S, hB, _, hcon⟩ := exists_obtuseSuperbase_of_weightedGraph w hsymm hnn hconn
  refine ⟨B, S, hB, hcon, ?_⟩
  -- Left and right vertex sets `L = { i | i < a }`, `R = { j | a ≤ j }`
  let L : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => i.val < a)
  let R : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => a ≤ i.val)
  have hLcard : L.card = a := by
    have hbij : L.card = (Finset.univ : Finset (Fin a)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro k _
        exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, by ext; rfl⟩
    simpa using hbij
  have hRcard : R.card = b := by
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : L ∪ R = Finset.univ := by
      ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.val a
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hLcard] at htot
    omega
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  -- Exact closed-form formula for `‖B^* v‖²` for EVERY `v : Fin n → ℤ`:
  -- `‖B^* v‖² = (1/b) ∑_{i ∈ L} z_i² + (1/a) ∑_{j ∈ R} z_j² - (∑_{i ∈ L} z_i)² / (a b)`!
  have hdual_formula : ∀ v : Fin n → ℤ,
      let z : Fin (n + 1) → ℤ := Fin.cons (-(∑ j : Fin n, v j)) v
      sqNorm (latticePoint (dualBasis B) v) =
        ((∑ i ∈ L, ((z i : ℝ)) ^ 2) / (b : ℝ) +
         (∑ j ∈ R, ((z j : ℝ)) ^ 2) / (a : ℝ) -
         (∑ i ∈ L, (z i : ℝ)) ^ 2 / ((a : ℝ) * (b : ℝ))) := by
    intro v z
    let Asum : ℝ := ∑ i ∈ L, (z i : ℝ)
    have hz_tot : ∑ i : Fin (n + 1), (z i : ℝ) = 0 := by
      rw [Fin.sum_univ_succ]; simp [z]
    have hRsum : ∑ j ∈ R, (z j : ℝ) = -Asum := by
      have hdisj : Disjoint L R := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hunion : L ∪ R = Finset.univ := by
        ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge i.val a
      have h := Finset.sum_union hdisj (f := fun i => (z i : ℝ))
      rw [hunion, hz_tot] at h
      linarith
    -- Explicit Poisson potential `y`: `y i = z_i / b` for `i ∈ L`, `y j = (z_j + Asum / b) / a` for `j ∈ R`!
    let y : Fin (n + 1) → ℝ :=
      fun i => if i.val < a then (z i : ℝ) / (b : ℝ) else ((z i : ℝ) + Asum / (b : ℝ)) / (a : ℝ)
    have hyL_sum : ∑ i ∈ L, y i = Asum / (b : ℝ) := by
      have h1 : ∑ i ∈ L, y i = ∑ i ∈ L, (z i : ℝ) / (b : ℝ) :=
        Finset.sum_congr rfl fun i hi => by simp [y, (Finset.mem_filter.mp hi).2]
      rw [h1, ← Finset.sum_div]
    have hyR_sum : ∑ j ∈ R, y j = 0 := by
      have h1 : ∑ j ∈ R, y j = ∑ j ∈ R, ((z j : ℝ) + Asum / (b : ℝ)) / (a : ℝ) :=
        Finset.sum_congr rfl fun j hj => by
          have hnot : ¬ j.val < a := not_lt.mpr (Finset.mem_filter.mp hj).2
          simp [y, hnot]
      rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hRsum, Finset.sum_const, hRcard,
        nsmul_eq_mul]
      field_simp [ne_of_gt haR, ne_of_gt hbR]
      ring
    -- Verify `D_S(φ, y) = ∑_i φ_i z_i` for ALL `φ : Fin (n + 1) → ℝ`!
    have hdir_y : ∀ φ : Fin (n + 1) → ℝ, S.dirichlet φ y = ∑ i : Fin (n + 1), φ i * (z i : ℝ) := by
      intro φ
      -- Expand `D_S(φ, y) = ∑_{i ∈ L} ∑_{j ∈ R} (φ i - φ j)(y i - y j)`!
      have h2 := two_mul_sum_upperPairs
        (fun i j => if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j))
        (fun i j => by
          by_cases h : i = j
          · subst h; simp
          · simp only [h, Ne.symm h, ↓reduceIte, S.conorm_symm]; ring)
        (fun i => by simp)
      have hl : S.dirichlet φ y = ∑ p ∈ upperPairs (n + 1),
          if p.1 = p.2 then (0 : ℝ) else S.conorm p.1 p.2 * (φ p.1 - φ p.2) * (y p.1 - y p.2) := by
        unfold ObtuseSuperbase.dirichlet
        refine Finset.sum_congr rfl fun p hp => by simp [ne_of_lt (mem_upperPairs.mp hp)]
      have hfull : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) =
          2 * ∑ i ∈ L, ∑ j ∈ R, (φ i - φ j) * (y i - y j) := by
        have hdisj : Disjoint L R := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
        have hunion : L ∪ R = Finset.univ := by
          ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact lt_or_ge i.val a
        rw [← hunion, Finset.sum_union hdisj]
        have hLpart : ∑ i ∈ L, ∑ j ∈ L ∪ R,
            (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) =
            ∑ i ∈ L, ∑ j ∈ R, (φ i - φ j) * (y i - y j) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_union hdisj]
          have hLL : ∑ j ∈ L, (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            by_cases hij : i = j
            · simp [hij]
            · have hiL := (Finset.mem_filter.mp hi).2
              have hjL := (Finset.mem_filter.mp hj).2
              rw [hcon i j hij]; unfold w
              have hnot : ¬ ((i.val < a ∧ a ≤ j.val) ∨ (j.val < a ∧ a ≤ i.val)) := by omega
              simp [hij, hnot]
          have hLR : ∑ j ∈ R, (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) =
              ∑ j ∈ R, (φ i - φ j) * (y i - y j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hiL := (Finset.mem_filter.mp hi).2
            have hjR := (Finset.mem_filter.mp hj).2
            have hij : i ≠ j := fun h => by subst h; omega
            rw [hcon i j hij]; unfold w
            simp [hij, hiL, hjR]
          rw [hLL, zero_add, hLR]
        have hRpart : ∑ i ∈ R, ∑ j ∈ L ∪ R,
            (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) =
            ∑ i ∈ L, ∑ j ∈ R, (φ i - φ j) * (y i - y j) := by
          have h1 : ∑ i ∈ R, ∑ j ∈ L ∪ R,
              (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) =
              ∑ i ∈ R, ∑ j ∈ L, (φ j - φ i) * (y j - y i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_union hdisj]
            have hRR : ∑ j ∈ R, (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              by_cases hij : i = j
              · simp [hij]
              · have hiR := (Finset.mem_filter.mp hi).2
                have hjR := (Finset.mem_filter.mp hj).2
                rw [hcon i j hij]; unfold w
                have hnot : ¬ ((i.val < a ∧ a ≤ j.val) ∨ (j.val < a ∧ a ≤ i.val)) := by omega
                simp [hij, hnot]
            have hRL : ∑ j ∈ L, (if i = j then (0 : ℝ) else S.conorm i j * (φ i - φ j) * (y i - y j)) =
                ∑ j ∈ L, (φ j - φ i) * (y j - y i) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hiR := (Finset.mem_filter.mp hi).2
              have hjL := (Finset.mem_filter.mp hj).2
              have hij : i ≠ j := fun h => by subst h; omega
              rw [hcon i j hij]; unfold w
              simp only [hij, hiR, hjL, and_true, or_true, ↓reduceIte, one_mul]; ring
            rw [hRR, add_zero, hRL]
          rw [h1, Finset.sum_comm]
        rw [hLpart, hRpart]; ring
      have hdir_bip : S.dirichlet φ y = ∑ i ∈ L, ∑ j ∈ R, (φ i - φ j) * (y i - y j) := by linarith
      rw [hdir_bip]
      have hexp : ∑ i ∈ L, ∑ j ∈ R, (φ i - φ j) * (y i - y j) =
          (∑ i ∈ L, φ i * ((b : ℝ) * y i - ∑ j ∈ R, y j)) +
          (∑ j ∈ R, φ j * ((a : ℝ) * y j - ∑ i ∈ L, y i)) := by
        have hterm : ∀ i j, (φ i - φ j) * (y i - y j) =
            (φ i * y i - φ i * y j) + (φ j * y j - φ j * y i) := fun i j => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∑ i ∈ L, ∑ _j ∈ R, φ i * y i = ∑ i ∈ L, φ i * ((b : ℝ) * y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, hRcard, nsmul_eq_mul]; ring
        have h2' : ∑ i ∈ L, ∑ j ∈ R, φ i * y j = ∑ i ∈ L, φ i * ∑ j ∈ R, y j :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        have h3 : ∑ _i ∈ L, ∑ j ∈ R, φ j * y j = ∑ j ∈ R, φ j * ((a : ℝ) * y j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_const, hLcard, nsmul_eq_mul]; ring
        have h4 : ∑ i ∈ L, ∑ j ∈ R, φ j * y i = ∑ j ∈ R, φ j * ∑ i ∈ L, y i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [h1, h2', h3, h4]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hexp, hyR_sum, hyL_sum]
      have hLval : ∑ i ∈ L, φ i * ((b : ℝ) * y i - 0) = ∑ i ∈ L, φ i * (z i : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiL := (Finset.mem_filter.mp hi).2
        simp only [y, hiL, ↓reduceIte, sub_zero]
        field_simp [ne_of_gt hbR]
      have hRval : ∑ j ∈ R, φ j * ((a : ℝ) * y j - Asum / (b : ℝ)) = ∑ j ∈ R, φ j * (z j : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnot : ¬ j.val < a := not_lt.mpr (Finset.mem_filter.mp hj).2
        simp only [y, hnot, ↓reduceIte]
        field_simp [ne_of_gt haR, ne_of_gt hbR]
        ring
      have hdisj : Disjoint L R := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hunion : L ∪ R = Finset.univ := by
        ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge i.val a
      rw [hLval, hRval, ← Finset.sum_union hdisj, hunion]
    -- Compare `y` with the canonical Poisson potential `x = Fin.cons 0 (G⁻¹ v)`!
    let x : Fin (n + 1) → ℝ := Fin.cons 0 ((gram B)⁻¹.mulVec (intCastVec v))
    have hxy : S.dirichlet x y = S.dirichlet x x := by
      rw [hdir_y x, ← S.dirichlet_poisson hB v x]
    have hyx : S.dirichlet x y = S.dirichlet y y := by
      rw [S.dirichlet_comm, S.dirichlet_poisson hB v y, ← hdir_y y]
    have hxx : S.dirichlet x x = sqNorm (latticePoint (dualBasis B) v) :=
      S.dirichlet_poisson_self hB v
    have hyy : S.dirichlet y y =
        ((∑ i ∈ L, ((z i : ℝ)) ^ 2) / (b : ℝ) +
         (∑ j ∈ R, ((z j : ℝ)) ^ 2) / (a : ℝ) -
         (∑ i ∈ L, (z i : ℝ)) ^ 2 / ((a : ℝ) * (b : ℝ))) := by
      rw [hdir_y y]
      have hdisj : Disjoint L R := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
      have hunion : L ∪ R = Finset.univ := by
        ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge i.val a
      rw [← hunion, Finset.sum_union hdisj]
      have hLy : ∑ i ∈ L, y i * (z i : ℝ) = (∑ i ∈ L, ((z i : ℝ)) ^ 2) / (b : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [y, (Finset.mem_filter.mp hi).2, ↓reduceIte]; ring
      have hRy : ∑ j ∈ R, y j * (z j : ℝ) =
          (∑ j ∈ R, ((z j : ℝ)) ^ 2) / (a : ℝ) - Asum ^ 2 / ((a : ℝ) * (b : ℝ)) := by
        have h1 : ∑ j ∈ R, y j * (z j : ℝ) =
            (∑ j ∈ R, ((z j : ℝ)) ^ 2) / (a : ℝ) +
            (Asum / ((a : ℝ) * (b : ℝ))) * (∑ j ∈ R, (z j : ℝ)) := by
          rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hnot : ¬ j.val < a := not_lt.mpr (Finset.mem_filter.mp hj).2
          simp only [y, hnot, ↓reduceIte]
          field_simp [ne_of_gt haR, ne_of_gt hbR]
        rw [h1, hRsum]; ring
      rw [hLy, hRy]; dsimp [Asum]; ring
    linarith
  -- Compute `S.totalConorm = a * b` and bipartition of `K_{a, b}`
  have htot : S.totalConorm = (a : ℝ) * (b : ℝ) := by
    have h2 := S.two_mul_totalConorm
    have hdisj : Disjoint L R := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : L ∪ R = Finset.univ := by
      ext i; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.val a
    have hsum : ∑ i : Fin (n + 1), sqNorm (S.v i) = 2 * ((a : ℝ) * (b : ℝ)) := by
      rw [← hunion, Finset.sum_union hdisj]
      have hLsq : ∀ i ∈ L, sqNorm (S.v i) = (b : ℝ) := by
        intro i hi
        have hiL := (Finset.mem_filter.mp hi).2
        rw [S.sqNorm_v_eq_sum_conorm i]
        have h1 : ∑ j ∈ Finset.univ.erase i, S.conorm i j = ∑ _j ∈ R, (1 : ℝ) := by
          have hsub : R ⊆ Finset.univ.erase i := fun j hj =>
            Finset.mem_erase.mpr ⟨fun h => by subst h; have := (Finset.mem_filter.mp hj).2; omega,
              Finset.mem_univ _⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hjR := (Finset.mem_filter.mp hj).2
            rw [hcon i j (fun h => by subst h; omega)]; simp [w, hiL, hjR]
          · intro j hj hjR
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            have hlt : j.val < a := by
              by_contra hge; exact hjR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
            rw [hcon i j hij]; unfold w
            have hnot : ¬ ((i.val < a ∧ a ≤ j.val) ∨ (j.val < a ∧ a ≤ i.val)) := by omega
            simp [hnot]
        rw [h1, Finset.sum_const, hRcard, nsmul_eq_mul, mul_one]
      have hRsq : ∀ j ∈ R, sqNorm (S.v j) = (a : ℝ) := by
        intro j hj
        have hjR := (Finset.mem_filter.mp hj).2
        rw [S.sqNorm_v_eq_sum_conorm j]
        have h1 : ∑ i ∈ Finset.univ.erase j, S.conorm j i = ∑ _i ∈ L, (1 : ℝ) := by
          have hsub : L ⊆ Finset.univ.erase j := fun i hi =>
            Finset.mem_erase.mpr ⟨fun h => by subst h; have := (Finset.mem_filter.mp hi).2; omega,
              Finset.mem_univ _⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hiL := (Finset.mem_filter.mp hi).2
            rw [hcon j i (fun h => by subst h; omega)]; simp [w, hiL, hjR]
          · intro i hi hiL
            have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
            have hge : a ≤ i.val := by
              by_contra hlt; exact hiL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)
            rw [hcon j i hji]; unfold w
            have hnot : ¬ ((j.val < a ∧ a ≤ i.val) ∨ (i.val < a ∧ a ≤ j.val)) := by omega
            simp [hnot]
        rw [h1, Finset.sum_const, hLcard, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hLsq, Finset.sum_congr rfl hRsq, Finset.sum_const, Finset.sum_const,
        hLcard, hRcard, nsmul_eq_mul, nsmul_eq_mul]
      ring
    linarith
  have hbip : ∃ c : Fin (n + 1) → Bool, ∀ i j : Fin (n + 1), 0 < S.conorm i j → c i ≠ c j := by
    refine ⟨fun i => decide (i.val < a), fun i j hpos => ?_⟩
    have hij : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
    rw [hcon i j hij] at hpos
    have hadj : (i.val < a ∧ a ≤ j.val) ∨ (j.val < a ∧ a ≤ i.val) := by
      unfold w at hpos; by_contra h; simp [h] at hpos
    intro hb
    have hiff := congr_arg (fun x => x = true) hb
    simp only [decide_eq_true_eq] at hiff
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hiff.mp h1; omega
    · have := hiff.mpr h1; omega
  -- Now prove the `↔` characterization!
  rw [S.voronoiFirstKind_transference_eq_iff hn_pos hB]
  constructor
  · rintro ⟨_, hequi⟩
    -- Take any edge `(0, a)` (`0 ∈ L`, `a ∈ R`): `lambda1Sq (dualBasis B) = n / (a * b)`!
    let l0 : Fin (n + 1) := 0
    let r0 : Fin (n + 1) := ⟨a, by omega⟩
    have h0r_pos : 0 < S.conorm l0 r0 := by
      rw [hcon l0 r0 (fun h => by have := congr_arg Fin.val h; dsimp [l0, r0] at this; omega)]
      simp [w, l0, r0, ha0]
    have hlam_eq : lambda1Sq (dualBasis B) = (n : ℝ) / ((a : ℝ) * (b : ℝ)) := by
      have ⟨h1, h2⟩ := hequi l0 r0 h0r_pos
      rw [htot] at h2; linarith
    by_contra hnot
    push Not at hnot
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    have hbal : b + 2 ≤ a ∨ a + 2 ≤ b := by
      by_contra h; push Not at h
      have h1 : a ≤ b + 1 := by omega
      have h2 : b ≤ a + 1 := by omega
      have h3 := hnot.2.2 h1
      omega
    rcases hbal with hab2 | hba2
    · -- `b + 2 ≤ a` and `2 ≤ b`: two distinct right vertices `a, a + 1 ∈ R` have `R_eff = 2 / a < n / (a * b)`!
      let r1 : Fin (n + 1) := ⟨a + 1, by omega⟩
      have hr01 : r0 ≠ r1 := fun h => by have := congr_arg Fin.val h; dsimp [r0, r1] at this; omega
      have hle : lambda1Sq (dualBasis B) ≤ sqNorm (latticePoint (dualBasis B) (redIncInt r0 r1)) :=
        lambda1Sq_le (dualBasis B) (redIncInt_ne_zero hr01)
      have hval : sqNorm (latticePoint (dualBasis B) (redIncInt r0 r1)) = (2 : ℝ) / (a : ℝ) := by
        rw [hdual_formula (redIncInt r0 r1)]
        have hz_eq : ∀ i : Fin (n + 1),
            Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, redIncInt r0 r1 j)) (redIncInt r0 r1) i =
              (if i = r1 then 1 else 0) - (if i = r0 then 1 else 0) := by
          intro i
          have hr0ne0 : r0 ≠ 0 := fun h => by have := congr_arg Fin.val h; dsimp [r0] at this; omega
          have hr1ne0 : r1 ≠ 0 := fun h => by have := congr_arg Fin.val h; dsimp [r1] at this; omega
          obtain ⟨j0, hj0⟩ := Fin.exists_succ_eq.mpr hr0ne0
          obtain ⟨j1, hj1⟩ := Fin.exists_succ_eq.mpr hr1ne0
          have hsum : ∑ j : Fin n, redIncInt r0 r1 j = 0 := by
            unfold redIncInt
            rw [Finset.sum_sub_distrib]
            have h1 : ∑ j : Fin n, (if r1 = j.succ then (1 : ℤ) else 0) = 1 := by
              rw [← hj1, Finset.sum_eq_single j1]
              · simp
              · intro j _ hne
                exact ite_eq_right (fun h => hne (Fin.succ_injective _ h).symm)
              · intro h; exact absurd (Finset.mem_univ _) h
            have h2 : ∑ j : Fin n, (if r0 = j.succ then (1 : ℤ) else 0) = 1 := by
              rw [← hj0, Finset.sum_eq_single j0]
              · simp
              · intro j _ hne
                exact ite_eq_right (fun h => hne (Fin.succ_injective _ h).symm)
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, h2, sub_self]
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [hsum, hr0ne0.symm, hr1ne0.symm]
          · simp [redIncInt, eq_comm]
        have hLsum : ∑ i ∈ L, ((Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, redIncInt r0 r1 j))
            (redIncInt r0 r1) i : ℤ) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [hz_eq]
          have hiL := (Finset.mem_filter.mp hi).2
          have hne0 : i ≠ r0 := fun h => by subst h; dsimp [r0] at hiL; omega
          have hne1 : i ≠ r1 := fun h => by subst h; dsimp [r1] at hiL; omega
          simp [hne0, hne1]
        have hLsq : ∑ i ∈ L, ((Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, redIncInt r0 r1 j))
            (redIncInt r0 r1) i : ℤ) : ℝ) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [hz_eq]
          have hiL := (Finset.mem_filter.mp hi).2
          have hne0 : i ≠ r0 := fun h => by subst h; dsimp [r0] at hiL; omega
          have hne1 : i ≠ r1 := fun h => by subst h; dsimp [r1] at hiL; omega
          simp [hne0, hne1]
        have hRsq : ∑ j ∈ R, ((Fin.cons (α := fun _ => ℤ) (-(∑ k : Fin n, redIncInt r0 r1 k))
            (redIncInt r0 r1) j : ℤ) : ℝ) ^ 2 = 2 := by
          simp_rw [hz_eq]
          have hr0R : r0 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [r0]; omega⟩
          have hr1R : r1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [r1]; omega⟩
          have hsub : ({r0, r1} : Finset (Fin (n + 1))) ⊆ R := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by simp [hr01]), Finset.sum_singleton]
            simp [hr01, hr01.symm]; norm_num
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [hj.1, hj.2]
        rw [hLsum, hLsq, hRsq]; ring
      rw [hlam_eq, hval] at hle
      have hlt : (2 : ℝ) / (a : ℝ) < (n : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        rw [div_lt_div_iff₀ haR (mul_pos haR hbR)]
        have hn_cast : (n : ℝ) = (a : ℝ) + (b : ℝ) - 1 := by
          have h' : (n : ℝ) + 1 = (a : ℝ) + (b : ℝ) := by exact_mod_cast hn1
          linarith
        have hgt : (b : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hab2
        nlinarith
      linarith
    · -- `a + 2 ≤ b` and `2 ≤ a`: two distinct left vertices `0, 1 ∈ L` have `R_eff = 2 / b < n / (a * b)`!
      let l1 : Fin (n + 1) := ⟨1, by omega⟩
      have hl01 : l0 ≠ l1 := fun h => by have := congr_arg Fin.val h; dsimp [l0, l1] at this; omega
      have hle : lambda1Sq (dualBasis B) ≤ sqNorm (latticePoint (dualBasis B) (redIncInt l0 l1)) :=
        lambda1Sq_le (dualBasis B) (redIncInt_ne_zero hl01)
      have hval : sqNorm (latticePoint (dualBasis B) (redIncInt l0 l1)) = (2 : ℝ) / (b : ℝ) := by
        rw [hdual_formula (redIncInt l0 l1)]
        have hz_eq : ∀ i : Fin (n + 1),
            Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, redIncInt l0 l1 j)) (redIncInt l0 l1) i =
              (if i = l1 then 1 else 0) - (if i = l0 then 1 else 0) := by
          intro i
          let z0 : Fin n := ⟨0, hn_pos⟩
          have hl1_eq : l1 = z0.succ := by ext; rfl
          have hsum : ∑ j : Fin n, redIncInt l0 l1 j = 1 := by
            unfold redIncInt
            rw [hl1_eq]
            rw [Finset.sum_eq_single z0]
            · simp [l0, (Fin.succ_ne_zero z0).symm]
            · intro j _ hj0
              have h1 : z0.succ ≠ j.succ := fun h => hj0 (Fin.succ_injective _ h).symm
              simp [l0, h1, (Fin.succ_ne_zero j).symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [hsum, l0, hl01]
          · simp [redIncInt, l0, (Fin.succ_ne_zero j).symm, eq_comm]
        have hLsum : ∑ i ∈ L, ((Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, redIncInt l0 l1 j))
            (redIncInt l0 l1) i : ℤ) : ℝ) = 0 := by
          simp_rw [hz_eq, Int.cast_sub]
          rw [Finset.sum_sub_distrib]
          have h1 : ∑ i ∈ L, ((if i = l1 then (1 : ℤ) else 0 : ℤ) : ℝ) = 1 := by
            rw [Finset.sum_eq_single l1]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [l1]; omega⟩) h
          have h2 : ∑ i ∈ L, ((if i = l0 then (1 : ℤ) else 0 : ℤ) : ℝ) = 1 := by
            rw [Finset.sum_eq_single l0]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [l0]; omega⟩) h
          rw [h1, h2, sub_self]
        have hLsq : ∑ i ∈ L, ((Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, redIncInt l0 l1 j))
            (redIncInt l0 l1) i : ℤ) : ℝ) ^ 2 = 2 := by
          simp_rw [hz_eq]
          have hl0L : l0 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [l0]; omega⟩
          have hl1L : l1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [l1]; omega⟩
          have hsub : ({l0, l1} : Finset (Fin (n + 1))) ⊆ L := by
            intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_insert (by simp [hl01]), Finset.sum_singleton]
            simp [hl01, hl01.symm]; norm_num
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [hi.1, hi.2]
        have hRsq : ∑ j ∈ R, ((Fin.cons (α := fun _ => ℤ) (-(∑ k : Fin n, redIncInt l0 l1 k))
            (redIncInt l0 l1) j : ℤ) : ℝ) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [hz_eq]
          have hjR := (Finset.mem_filter.mp hj).2
          have hne0 : j ≠ l0 := fun h => by subst h; dsimp [l0] at hjR; omega
          have hne1 : j ≠ l1 := fun h => by subst h; dsimp [l1] at hjR; omega
          simp [hne0, hne1]
        rw [hLsum, hLsq, hRsq]; ring
      rw [hlam_eq, hval] at hle
      have hlt : (2 : ℝ) / (b : ℝ) < (n : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        rw [div_lt_div_iff₀ hbR (mul_pos haR hbR)]
        have hn_cast : (n : ℝ) = (a : ℝ) + (b : ℝ) - 1 := by
          have h' : (n : ℝ) + 1 = (a : ℝ) + (b : ℝ) := by exact_mod_cast hn1
          linarith
        have hgt : (a : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast hba2
        nlinarith
      linarith
  · -- Sufficiency: `a = 1 ∨ b = 1 ∨ (a ≤ b + 1 ∧ b ≤ a + 1)` implies `λ₁(Λ^*)² = n / (a * b)`!
    intro hcond
    have hlam_ge : (n : ℝ) / ((a : ℝ) * (b : ℝ)) ≤ lambda1Sq (dualBasis B) := by
      rw [le_lambda1Sq_iff hn_pos]
      intro v hv
      rw [hdual_formula v]
      let z : Fin (n + 1) → ℤ := Fin.cons (-(∑ j : Fin n, v j)) v
      have hz_ne : z ≠ 0 := by
        intro h0; apply hv; funext j; have := congr_fun h0 j.succ; simpa [z] using this
      have hz_tot : ∑ i : Fin (n + 1), z i = 0 := by rw [Fin.sum_univ_succ]; simp [z]
      let P : ℤ := ∑ i ∈ L, (z i) ^ 2
      let Q : ℤ := ∑ j ∈ R, (z j) ^ 2
      let Aint : ℤ := ∑ i ∈ L, z i
      let m : ℤ := |Aint|
      have hPR_eq : (∑ i ∈ L, ((z i : ℝ)) ^ 2) / (b : ℝ) +
          (∑ j ∈ R, ((z j : ℝ)) ^ 2) / (a : ℝ) -
          (∑ i ∈ L, (z i : ℝ)) ^ 2 / ((a : ℝ) * (b : ℝ)) =
          (((a : ℤ) * P + (b : ℤ) * Q - m ^ 2 : ℤ) : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        have hP : (P : ℝ) = ∑ i ∈ L, ((z i : ℝ)) ^ 2 := by push_cast [P]; rfl
        have hQ : (Q : ℝ) = ∑ j ∈ R, ((z j : ℝ)) ^ 2 := by push_cast [Q]; rfl
        have hm2 : (m ^ 2 : ℤ) = Aint ^ 2 := sq_abs Aint
        have hA : (Aint : ℝ) = ∑ i ∈ L, (z i : ℝ) := by push_cast [Aint]; rfl
        push_cast [hm2]
        rw [hP, hQ, hA]
        field_simp [ne_of_gt haR, ne_of_gt hbR]
      rw [hPR_eq]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (mul_pos haR hbR))
      have hint : (n : ℤ) ≤ (a : ℤ) * P + (b : ℤ) * Q - m ^ 2 :=
        completeBipartite_int_ineq ha hb hn1 hcond z hz_ne hz_tot
      exact_mod_cast hint
    have hlam_eq : lambda1Sq (dualBasis B) = (n : ℝ) / S.totalConorm := by
      apply le_antisymm (S.dualLambda1Sq_le_div_totalConorm hn_pos hB)
      rwa [htot]
    exact ⟨hbip, (S.dualLambda1Sq_eq_iff_equiResistant hn_pos hB).mp hlam_eq⟩

/-- **Upgrade 2D (`K_{2, 4}` Necessity Counterexample):**
The unit-weighted `K_{2, 4}` lattice (`n = 5`) is bipartite and equi-resistant (`R_eff = 5/8`
on every edge), yet fails Banaszczyk equality (`λ₁(Λ^*)² = 1/2 < 5/8`, so `μ² λ₁^*² < 5/4`).
This proves that equi-resistance alone is strictly weaker than Theorem 2B's shortest-vector
condition. -/
theorem K24_equiresistant_but_not_extremal :
    ∃ (B : Matrix (Fin 5) (Fin 5) ℝ) (S : ObtuseSuperbase B),
      IsUnit B.det ∧
      (∃ c : Fin 6 → Bool, ∀ i j : Fin 6, 0 < S.conorm i j → c i ≠ c j) ∧
      (∀ i j : Fin 6, 0 < S.conorm i j → effRes B i j = 5 / 8) ∧
      lambda1Sq (dualBasis B) < 5 / 8 ∧
      coveringRadiusSq B * lambda1Sq (dualBasis B) < (5 : ℝ) / 4 := by
  obtain ⟨B, S, hB, hcon, hiff⟩ := completeBipartite_extremal_iff (a := 2) (b := 4) (by omega) (by omega)
  have hnot_ext : coveringRadiusSq B * lambda1Sq (dualBasis B) ≠ (5 : ℝ) / 4 := by
    intro heq
    have h := hiff.mp heq
    omega
  have hle := S.voronoiFirstKind_transference_le (by omega) hB
  have hlt : coveringRadiusSq B * lambda1Sq (dualBasis B) < (5 : ℝ) / 4 :=
    lt_of_le_of_ne hle hnot_ext
  have hbip : ∃ c : Fin 6 → Bool, ∀ i j : Fin 6, 0 < S.conorm i j → c i ≠ c j := by
    refine ⟨fun i => decide (i.val < 2), fun i j hpos => ?_⟩
    have hij : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
    rw [hcon i j hij] at hpos
    fin_cases i <;> fin_cases j <;> simp at hpos ⊢
  have hdeg_K24 : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, S.conorm i j =
      if i.val < 2 then 4 else 2 := by
    intro i
    have h1 : ∑ j ∈ Finset.univ.erase i, S.conorm i j =
        ∑ j ∈ Finset.univ.erase i,
          if (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j hj => hcon i j (Finset.ne_of_mem_erase hj).symm
    rw [h1]
    have her : ∀ f : Fin 6 → ℝ, ∑ j ∈ Finset.univ.erase i, f j = (∑ j : Fin 6, f j) - f i :=
      fun f => by rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; ring
    rw [her]
    fin_cases i <;> (simp only [Fin.sum_univ_six]; norm_num)
  have htot : S.totalConorm = 8 := by
    have h2 := S.two_mul_totalConorm
    have hdeg : ∀ i : Fin 6, sqNorm (S.v i) = if i.val < 2 then 4 else 2 := fun i => by
      rw [S.sqNorm_v_eq_sum_conorm i, hdeg_K24 i]
    simp_rw [hdeg] at h2
    rw [Fin.sum_univ_six] at h2
    norm_num at h2
    linarith
  -- All 8 edges of `K_{2, 4}` have the same `R_eff` by symmetry (permute `{0,1}` and `{2,3,4,5}`),
  -- so Foster–Trace `8 * R_eff = 5` forces `R_eff = 5 / 8` on EVERY edge!
  have hequi : ∀ i j : Fin 6, 0 < S.conorm i j → effRes B i j = 5 / 8 := by
    have hswapL : ∀ i j : Fin 6, S.conorm (Equiv.swap (0 : Fin 6) 1 i) (Equiv.swap 0 1 j) = S.conorm i j := by
      have hsideL : ∀ x : Fin 6, ((Equiv.swap (0 : Fin 6) 1 x).val < 2) ↔ (x.val < 2) := by
        intro x; fin_cases x <;> decide
      have hsideR : ∀ x : Fin 6, (2 ≤ (Equiv.swap (0 : Fin 6) 1 x).val) ↔ (2 ≤ x.val) := by
        intro x; have := hsideL x; omega
      intro i j
      by_cases hij : i = j
      · subst hij
        unfold ObtuseSuperbase.conorm
        rw [dot_self_eq_sqNorm, dot_self_eq_sqNorm, S.sqNorm_v_eq_sum_conorm,
          S.sqNorm_v_eq_sum_conorm, hdeg_K24, hdeg_K24]
        simp only [hsideL]
      · have hne : Equiv.swap (0 : Fin 6) 1 i ≠ Equiv.swap 0 1 j := fun h => hij ((Equiv.swap 0 1).injective h)
        rw [hcon _ _ hne, hcon _ _ hij]
        simp only [hsideL, hsideR]
    have hswapR : ∀ r : Fin 6, 2 ≤ r.val →
        ∀ i j : Fin 6, S.conorm (Equiv.swap (2 : Fin 6) r i) (Equiv.swap 2 r j) = S.conorm i j := by
      intro r hr
      have hsideL : ∀ x : Fin 6, ((Equiv.swap (2 : Fin 6) r x).val < 2) ↔ (x.val < 2) := by
        intro x
        by_cases hx2 : x = 2
        · subst hx2; rw [Equiv.swap_apply_left]; simp; omega
        · by_cases hxr : x = r
          · subst hxr; rw [Equiv.swap_apply_right]; simp; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx2 hxr]
      have hsideR : ∀ x : Fin 6, (2 ≤ (Equiv.swap (2 : Fin 6) r x).val) ↔ (2 ≤ x.val) := by
        intro x; have := hsideL x; omega
      intro i j
      by_cases hij : i = j
      · subst hij
        unfold ObtuseSuperbase.conorm
        rw [dot_self_eq_sqNorm, dot_self_eq_sqNorm, S.sqNorm_v_eq_sum_conorm,
          S.sqNorm_v_eq_sum_conorm, hdeg_K24, hdeg_K24]
        simp only [hsideL]
      · have hne : Equiv.swap (2 : Fin 6) r i ≠ Equiv.swap 2 r j := fun h => hij ((Equiv.swap 2 r).injective h)
        rw [hcon _ _ hne, hcon _ _ hij]
        simp only [hsideL, hsideR]
    have hall_eq : ∀ i j : Fin 6, 0 < S.conorm i j → effRes B i j = effRes B 0 2 := by
      have hLR : ∀ (l r : Fin 6), l.val < 2 → 2 ≤ r.val → effRes B l r = effRes B 0 2 := by
        intro l r hl hr
        have h1 : effRes B l r = effRes B l 2 := by
          have := S.effRes_of_automorphism hB (Equiv.swap 2 r) (hswapR r hr) l 2
          have hlfix : Equiv.swap (2 : Fin 6) r l = l :=
            Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega) (fun h => by subst h; omega)
          rw [hlfix, Equiv.swap_apply_left] at this
          exact this
        rw [h1]
        have hl01 : l = 0 ∨ l = 1 := by
          have : l.val = 0 ∨ l.val = 1 := by omega
          rcases this with h | h <;> [left; right] <;> exact Fin.ext h
        rcases hl01 with rfl | rfl
        · rfl
        · have := S.effRes_of_automorphism hB (Equiv.swap 0 1) hswapL 0 2
          have h2fix : Equiv.swap (0 : Fin 6) 1 2 = 2 := by decide
          rw [h2fix, Equiv.swap_apply_left] at this
          exact this
      intro i j hpos
      have hij : i ≠ j := by
        rintro rfl; unfold ObtuseSuperbase.conorm at hpos
        rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
      rw [hcon i j hij] at hpos
      have hadj : (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) := by
        by_contra h; rw [ite_eq_right h] at hpos; linarith
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hLR i j h1 h2
      · rw [effRes_symm]; exact hLR j i h1 h2
    have hf := S.foster_trace_identity hB
    have hconst : ∑ p ∈ upperPairs 6, S.conorm p.1 p.2 * effRes B p.1 p.2 =
        S.totalConorm * effRes B 0 2 := by
      unfold ObtuseSuperbase.totalConorm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      have hnn := S.conorm_nonneg hne
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0]; simp
      · rw [hall_eq p.1 p.2 hpos]
    rw [hconst, htot] at hf
    intro i j hpos
    rw [hall_eq i j hpos]
    have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
    linarith
  have hcov : coveringRadiusSq B = 2 := by
    have h := (S.coveringRadiusSq_eq_iff_bipartite hB).mpr hbip
    rw [htot] at h; linarith
  have hlam_lt : lambda1Sq (dualBasis B) < 5 / 8 := by rw [hcov] at hlt; linarith
  exact ⟨B, S, hB, hbip, hequi, hlam_lt, hlt⟩

private def theta133G3 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![8, 0, -3, 0, -3;
     0, 6, -3, 0, 0;
     -3, -3, 6, 0, 0;
     0, 0, 0, 6, -3;
     -3, 0, 0, -3, 6]

private def theta133Mint : Matrix (Fin 5) (Fin 5) ℤ :=
  !![9, 3, 6, 3, 6;
     3, 9, 6, 1, 2;
     6, 6, 12, 2, 4;
     3, 1, 2, 9, 6;
     6, 2, 4, 6, 12]

private lemma theta133_mul_check : theta133G3 * theta133Mint = (36 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
  decide

private lemma theta133_quad_id (v : Fin 5 → ℤ) :
    v ⬝ᵥ theta133Mint.mulVec v =
      (3 * v 0 + (v 1 + 2 * v 2) + (v 3 + 2 * v 4)) ^ 2 +
      2 * (v 1 + 2 * v 2) ^ 2 + 2 * (v 3 + 2 * v 4) ^ 2 +
      6 * (v 1) ^ 2 + 6 * (v 3) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_five, theta133Mint,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

private lemma theta133_quad_ge (v : Fin 5 → ℤ) (hv : v ≠ 0) :
    (9 : ℤ) ≤
      (3 * v 0 + (v 1 + 2 * v 2) + (v 3 + 2 * v 4)) ^ 2 +
      2 * (v 1 + 2 * v 2) ^ 2 + 2 * (v 3 + 2 * v 4) ^ 2 +
      6 * (v 1) ^ 2 + 6 * (v 3) ^ 2 := by
  let u : ℤ := v 1 + 2 * v 2
  let t : ℤ := v 3 + 2 * v 4
  change (9 : ℤ) ≤ (3 * v 0 + u + t) ^ 2 + 2 * u ^ 2 + 2 * t ^ 2 + 6 * (v 1) ^ 2 + 6 * (v 3) ^ 2
  have hsq : ∀ x : ℤ, 0 ≤ x ^ 2 := sq_nonneg
  by_cases hv1 : v 1 ≠ 0
  · by_cases hv3 : v 3 ≠ 0
    · nlinarith [sq_pos_of_ne_zero hv1, sq_pos_of_ne_zero hv3, hsq (3 * v 0 + u + t), hsq u, hsq t]
    · push Not at hv3
      by_cases hu0 : u = 0
      · have hge2 : (4 : ℤ) ≤ (v 1) ^ 2 := by
          have : v 1 ≤ -2 ∨ 2 ≤ v 1 := by omega
          rcases this with h | h <;> nlinarith
        nlinarith [hsq (3 * v 0 + u + t), hsq u, hsq t, hsq (v 3)]
      · by_cases ht0 : t = 0
        · by_cases hu1 : u ^ 2 = 1
          · have hne : 3 * v 0 + u + t ≠ 0 := by
              have : u = 1 ∨ u = -1 := by
                by_contra h
                have : u ≤ -2 ∨ 2 ≤ u := by omega
                rcases this with h' | h' <;> nlinarith
              omega
            nlinarith [sq_pos_of_ne_zero hne, sq_pos_of_ne_zero hv1, hsq t, hsq (v 3)]
          · have hu4 : (4 : ℤ) ≤ u ^ 2 := by
              have : u ≤ -2 ∨ 2 ≤ u := by
                by_contra h
                have : u = -1 ∨ u = 0 ∨ u = 1 := by omega
                rcases this with h' | h' | h' <;> simp [h'] at hu0 hu1
              rcases this with h | h <;> nlinarith
            nlinarith [sq_pos_of_ne_zero hv1, hsq (3 * v 0 + u + t), hsq t, hsq (v 3)]
        · nlinarith [sq_pos_of_ne_zero hv1, sq_pos_of_ne_zero hu0, sq_pos_of_ne_zero ht0,
            hsq (3 * v 0 + u + t), hsq (v 3)]
  · push Not at hv1
    by_cases hv3 : v 3 ≠ 0
    · by_cases ht0 : t = 0
      · have hge2 : (4 : ℤ) ≤ (v 3) ^ 2 := by
          have : v 3 ≤ -2 ∨ 2 ≤ v 3 := by omega
          rcases this with h | h <;> nlinarith
        nlinarith [hsq (3 * v 0 + u + t), hsq u, hsq t, hsq (v 1)]
      · by_cases hu0 : u = 0
        · by_cases ht1 : t ^ 2 = 1
          · have hne : 3 * v 0 + u + t ≠ 0 := by
              have : t = 1 ∨ t = -1 := by
                by_contra h
                have : t ≤ -2 ∨ 2 ≤ t := by omega
                rcases this with h' | h' <;> nlinarith
              omega
            nlinarith [sq_pos_of_ne_zero hne, sq_pos_of_ne_zero hv3, hsq u, hsq (v 1)]
          · have ht4 : (4 : ℤ) ≤ t ^ 2 := by
              have : t ≤ -2 ∨ 2 ≤ t := by
                by_contra h
                have : t = -1 ∨ t = 0 ∨ t = 1 := by omega
                rcases this with h' | h' | h' <;> simp [h'] at ht0 ht1
              rcases this with h | h <;> nlinarith
            nlinarith [sq_pos_of_ne_zero hv3, hsq (3 * v 0 + u + t), hsq u, hsq (v 1)]
        · nlinarith [sq_pos_of_ne_zero hv3, sq_pos_of_ne_zero hu0, sq_pos_of_ne_zero ht0,
            hsq (3 * v 0 + u + t), hsq (v 1)]
    · push Not at hv3
      by_cases hv2 : v 2 ≠ 0
      · by_cases hv4 : v 4 ≠ 0
        · have hu4 : (4 : ℤ) ≤ u ^ 2 := by
            have : u = 2 * v 2 := by dsimp [u]; omega
            rw [this]; nlinarith [sq_pos_of_ne_zero hv2]
          have ht4 : (4 : ℤ) ≤ t ^ 2 := by
            have : t = 2 * v 4 := by dsimp [t]; omega
            rw [this]; nlinarith [sq_pos_of_ne_zero hv4]
          nlinarith [hsq (3 * v 0 + u + t), hsq (v 1), hsq (v 3)]
        · push Not at hv4
          have ht0 : t = 0 := by dsimp [t]; omega
          by_cases hv2_1 : (v 2) ^ 2 = 1
          · have hu4 : u ^ 2 = 4 := by
              have : u = 2 * v 2 := by dsimp [u]; omega
              rw [this]; nlinarith
            have hne : 3 * v 0 + u + t ≠ 0 := by
              have : v 2 = 1 ∨ v 2 = -1 := by
                by_contra h
                have : v 2 ≤ -2 ∨ 2 ≤ v 2 := by omega
                rcases this with h' | h' <;> nlinarith
              dsimp [u, t]; omega
            nlinarith [sq_pos_of_ne_zero hne, hsq (v 1), hsq (v 3)]
          · have hu16 : (16 : ℤ) ≤ u ^ 2 := by
              have : v 2 ≤ -2 ∨ 2 ≤ v 2 := by
                by_contra h
                have : v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 := by omega
                rcases this with h' | h' | h' <;> simp [h'] at hv2 hv2_1
              have : u = 2 * v 2 := by dsimp [u]; omega
              rcases ‹v 2 ≤ -2 ∨ 2 ≤ v 2› with h | h <;> nlinarith
            nlinarith [hsq (3 * v 0 + u + t), hsq t, hsq (v 1), hsq (v 3)]
      · push Not at hv2
        have hu0 : u = 0 := by dsimp [u]; omega
        by_cases hv4 : v 4 ≠ 0
        · by_cases hv4_1 : (v 4) ^ 2 = 1
          · have ht4 : t ^ 2 = 4 := by
              have : t = 2 * v 4 := by dsimp [t]; omega
              rw [this]; nlinarith
            have hne : 3 * v 0 + u + t ≠ 0 := by
              have : v 4 = 1 ∨ v 4 = -1 := by
                by_contra h
                have : v 4 ≤ -2 ∨ 2 ≤ v 4 := by omega
                rcases this with h' | h' <;> nlinarith
              dsimp [u, t]; omega
            nlinarith [sq_pos_of_ne_zero hne, hsq (v 1), hsq (v 3)]
          · have ht16 : (16 : ℤ) ≤ t ^ 2 := by
              have : v 4 ≤ -2 ∨ 2 ≤ v 4 := by
                by_contra h
                have : v 4 = -1 ∨ v 4 = 0 ∨ v 4 = 1 := by omega
                rcases this with h' | h' | h' <;> simp [h'] at hv4 hv4_1
              have : t = 2 * v 4 := by dsimp [t]; omega
              rcases ‹v 4 ≤ -2 ∨ 2 ≤ v 4› with h | h <;> nlinarith
            nlinarith [hsq (3 * v 0 + u + t), hsq u, hsq (v 1), hsq (v 3)]
        · push Not at hv4
          have ht0 : t = 0 := by dsimp [t]; omega
          have hv0 : v 0 ≠ 0 := by
            intro h0; apply hv; funext i; fin_cases i <;> assumption
          rw [hu0, ht0]; nlinarith [sq_pos_of_ne_zero hv0, hsq (v 1), hsq (v 3)]

/-- **Upgrade 2E (`Θ(1, 3, 3)` Non-Regular, Non-Uniformly-Weighted 2-Connected 5D Extremal):**
There exists a 5D full-rank lattice `Λ` whose obtuse superbase realizes the non-regular,
non-uniformly-weighted 2-connected graph `Θ(1, 3, 3)` (edge `{0, 1}` of weight `2/3`, two
length-3 paths `0-2-3-1` and `0-4-5-1` of weight `1`, total conorm `S = 20/3`), achieving
exact Banaszczyk equality `μ(Λ)² λ₁(Λ^*)² = 5/4` (with `μ² = 5/3`, `λ₁^*² = 3/4`). -/
theorem theta133_extremal :
    ∃ (B : Matrix (Fin 5) (Fin 5) ℝ) (S : ObtuseSuperbase B),
      IsUnit B.det ∧
      S.conorm 0 1 = 2 / 3 ∧
      S.conorm 0 2 = 1 ∧
      S.totalConorm = 20 / 3 ∧
      coveringRadiusSq B * lambda1Sq (dualBasis B) = (5 : ℝ) / 4 := by
  let w : Fin 6 → Fin 6 → ℝ := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 / 3
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
            (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
            (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3) ∨
            (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
            (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨
            (i = 5 ∧ j = 1) ∨ (i = 1 ∧ j = 5) then 1 else 0
  have hsymm : ∀ i j : Fin 6, w i j = w j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [w]
  have hnn : ∀ i j : Fin 6, i ≠ j → 0 ≤ w i j := by
    intro i j _; fin_cases i <;> fin_cases j <;> norm_num [w]
  have hconn : ∀ i : Fin 6, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < w a b) 0 i := by
    have h01 : (0 : Fin 6) ≠ 1 ∧ 0 < w 0 1 := ⟨by decide, by norm_num [w]⟩
    have h02 : (0 : Fin 6) ≠ 2 ∧ 0 < w 0 2 := ⟨by decide, by norm_num [w]⟩
    have h23 : (2 : Fin 6) ≠ 3 ∧ 0 < w 2 3 := ⟨by decide, by norm_num [w]⟩
    have h04 : (0 : Fin 6) ≠ 4 ∧ 0 < w 0 4 := ⟨by decide, by norm_num [w]⟩
    have h45 : (4 : Fin 6) ≠ 5 ∧ 0 < w 4 5 := ⟨by decide, by norm_num [w]⟩
    intro i; fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h02
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single h02) h23
    · exact Relation.ReflTransGen.single h04
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single h04) h45
  obtain ⟨B, S, hB, _, hcon⟩ := exists_obtuseSuperbase_of_weightedGraph w hsymm hnn hconn
  have hcon01 : S.conorm 0 1 = 2 / 3 := by rw [hcon 0 1 (by decide)]; norm_num [w]
  have hcon02 : S.conorm 0 2 = 1 := by rw [hcon 0 2 (by decide)]; norm_num [w]
  have hdeg_theta : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, w i j =
      if i = 0 ∨ i = 1 then 8 / 3 else 2 := by
    intro i
    have her : ∑ j ∈ Finset.univ.erase i, w i j = (∑ j : Fin 6, w i j) - w i i := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; ring
    rw [her]
    fin_cases i <;> (simp only [Fin.sum_univ_six, w]; norm_num)
  have hG : gram B = ((1 : ℝ) / 3) • theta133G3.map (Int.cast : ℤ → ℝ) := by
    ext r s
    rw [gram_apply, ← S.basis_eq r, ← S.basis_eq s]
    by_cases hrs : r = s
    · subst hrs
      rw [dot_self_eq_sqNorm, S.sqNorm_v_eq_sum_conorm r.succ]
      have h1 : ∑ j ∈ Finset.univ.erase r.succ, S.conorm r.succ j =
          ∑ j ∈ Finset.univ.erase r.succ, w r.succ j :=
        Finset.sum_congr rfl fun j hj => hcon r.succ j (Finset.ne_of_mem_erase hj).symm
      rw [h1, hdeg_theta r.succ]
      fin_cases r <;> norm_num [theta133G3]
    · have h1 : dot (S.v r.succ) (S.v s.succ) = -S.conorm r.succ s.succ := by
        simp [ObtuseSuperbase.conorm]
      rw [h1, hcon r.succ s.succ (fun h => hrs (Fin.succ_injective _ h))]
      fin_cases r <;> fin_cases s <;>
        first | exact absurd rfl hrs | norm_num [w, theta133G3]
  have hGinv : (gram B)⁻¹ = ((1 : ℝ) / 12) • theta133Mint.map (Int.cast : ℤ → ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmap : theta133G3.map (Int.cast : ℤ → ℝ) * theta133Mint.map (Int.cast : ℤ → ℝ) =
        (36 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
      ext r s
      have h := congr_fun (congr_fun theta133_mul_check r) s
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
      simp only [Matrix.map_apply]
      have hcast : ((∑ x : Fin 5, theta133G3 r x * theta133Mint x s : ℤ) : ℝ) =
          ((36 * (if r = s then (1 : ℤ) else 0) : ℤ) : ℝ) := by exact_mod_cast h
      simpa using hcast
    rw [hmap, smul_smul]; norm_num
  have hlam_ge : (3 : ℝ) / 4 ≤ lambda1Sq (dualBasis B) := by
    rw [le_lambda1Sq_iff (by omega)]
    intro v hv
    unfold latticePoint
    rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hB, hGinv, Matrix.smul_mulVec, dot_smul_right,
      mulVec_intCastVec_map]
    have hdot_int : dot (intCastVec v) (intCastVec (theta133Mint.mulVec v)) =
        ((v ⬝ᵥ theta133Mint.mulVec v : ℤ) : ℝ) := by
      unfold dot intCastVec dotProduct; push_cast; rfl
    rw [hdot_int, theta133_quad_id v]
    have hintR : (9 : ℝ) ≤
        (((3 * v 0 + (v 1 + 2 * v 2) + (v 3 + 2 * v 4)) ^ 2 +
          2 * (v 1 + 2 * v 2) ^ 2 + 2 * (v 3 + 2 * v 4) ^ 2 +
          6 * (v 1) ^ 2 + 6 * (v 3) ^ 2 : ℤ) : ℝ) := by exact_mod_cast theta133_quad_ge v hv
    linarith
  have htot : S.totalConorm = 20 / 3 := by
    have h2 := S.two_mul_totalConorm
    have hsq : ∀ i : Fin 6, sqNorm (S.v i) = if i = 0 ∨ i = 1 then 8 / 3 else 2 := fun i => by
      rw [S.sqNorm_v_eq_sum_conorm i]
      have h1 : ∑ j ∈ Finset.univ.erase i, S.conorm i j = ∑ j ∈ Finset.univ.erase i, w i j :=
        Finset.sum_congr rfl fun j hj => hcon i j (Finset.ne_of_mem_erase hj).symm
      rw [h1, hdeg_theta i]
    simp_rw [hsq] at h2
    rw [Fin.sum_univ_six] at h2
    norm_num at h2
    linarith
  have hbip : ∃ c : Fin 6 → Bool, ∀ i j : Fin 6, 0 < S.conorm i j → c i ≠ c j := by
    refine ⟨![true, false, false, true, false, true], fun i j hpos => ?_⟩
    have hij : i ≠ j := by
      rintro rfl; unfold ObtuseSuperbase.conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos; linarith [sqNorm_nonneg (S.v i)]
    rw [hcon i j hij] at hpos
    fin_cases i <;> fin_cases j <;> simp [w] at hpos ⊢
  have hcov : coveringRadiusSq B = 5 / 3 := by
    have h := (S.coveringRadiusSq_eq_iff_bipartite hB).mpr hbip
    rw [htot] at h; linarith
  have hlam : lambda1Sq (dualBasis B) = 3 / 4 := by
    apply le_antisymm
    · have h := S.dualLambda1Sq_le_div_totalConorm (by omega) hB
      rw [htot] at h; linarith
    · exact hlam_ge
  refine ⟨B, S, hB, hcon01, hcon02, htot, ?_⟩
  rw [hcov, hlam]; norm_num

private def E6Gint : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, 0, 0, 0, 0;
     -1, 2, -1, 0, 0, 0;
     0, -1, 2, -1, 0, -1;
     0, 0, -1, 2, -1, 0;
     0, 0, 0, -1, 2, 0;
     0, 0, -1, 0, 0, 2]

private def E6Mint : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 5, 6, 4, 2, 3;
     5, 10, 12, 8, 4, 6;
     6, 12, 18, 12, 6, 9;
     4, 8, 12, 10, 5, 6;
     2, 4, 6, 5, 4, 3;
     3, 6, 9, 6, 3, 6]

private lemma E6_mul_check : E6Gint * E6Mint = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  decide

private lemma E6_posDef : (E6Gint.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hGH : (E6Gint.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hsym : E6Gintᵀ = E6Gint := by decide
    ext r s
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    have h := congr_fun (congr_fun hsym r) s
    exact_mod_cast h
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hGH, fun x hx => ?_⟩
  have hexp : star x ⬝ᵥ (E6Gint.map (Int.cast : ℤ → ℝ)).mulVec x =
      2 * (x 0 - x 1 / 2) ^ 2 + (3 / 2) * (x 1 - 2 * x 2 / 3) ^ 2 +
      2 * (x 4 - x 3 / 2) ^ 2 + (3 / 2) * (x 3 - 2 * x 2 / 3) ^ 2 +
      2 * (x 5 - x 2 / 2) ^ 2 + (1 / 6) * (x 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_six, Matrix.map_apply, E6Gint,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val]
    push_cast; ring
  rw [hexp]
  have hnn : 0 ≤ 2 * (x 0 - x 1 / 2) ^ 2 + (3 / 2) * (x 1 - 2 * x 2 / 3) ^ 2 +
      2 * (x 4 - x 3 / 2) ^ 2 + (3 / 2) * (x 3 - 2 * x 2 / 3) ^ 2 +
      2 * (x 5 - x 2 / 2) ^ 2 + (1 / 6) * (x 2) ^ 2 := by positivity
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 => hx ?_)
  have hx2 : x 2 = 0 := by
    nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - 2 * x 2 / 3),
      sq_nonneg (x 4 - x 3 / 2), sq_nonneg (x 3 - 2 * x 2 / 3), sq_nonneg (x 5 - x 2 / 2)]
  have hx1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 4 - x 3 / 2),
      sq_nonneg (x 3 - 2 * x 2 / 3), sq_nonneg (x 5 - x 2 / 2)]
  have hx3 : x 3 = 0 := by
    nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 4 - x 3 / 2),
      sq_nonneg (x 5 - x 2 / 2)]
  have hx0 : x 0 = 0 := by
    nlinarith [sq_nonneg (x 4 - x 3 / 2), sq_nonneg (x 5 - x 2 / 2)]
  have hx4 : x 4 = 0 := by
    nlinarith [sq_nonneg (x 5 - x 2 / 2)]
  have hx5 : x 5 = 0 := by nlinarith
  funext i; fin_cases i <;> assumption

private lemma E6_quad_id (w : Fin 6 → ℤ) :
    2 * (w ⬝ᵥ E6Mint.mulVec w) =
      (2 * w 0 + 4 * w 1 + 6 * w 2 + 4 * w 3 + 2 * w 4 + 3 * w 5) ^ 2 +
      4 * ((w 0) ^ 2 + w 0 * w 1 + (w 1) ^ 2) +
      4 * ((w 3) ^ 2 + w 3 * w 4 + (w 4) ^ 2) +
      3 * (w 5) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, E6Mint,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

private lemma E6_quad_ge (w : Fin 6 → ℤ) (hw : w ≠ 0) :
    (8 : ℤ) ≤
      (2 * w 0 + 4 * w 1 + 6 * w 2 + 4 * w 3 + 2 * w 4 + 3 * w 5) ^ 2 +
      4 * ((w 0) ^ 2 + w 0 * w 1 + (w 1) ^ 2) +
      4 * ((w 3) ^ 2 + w 3 * w 4 + (w 4) ^ 2) +
      3 * (w 5) ^ 2 := by
  let Sval : ℤ := 2 * w 0 + 4 * w 1 + 6 * w 2 + 4 * w 3 + 2 * w 4 + 3 * w 5
  let Aval : ℤ := (w 0) ^ 2 + w 0 * w 1 + (w 1) ^ 2
  let Bval : ℤ := (w 3) ^ 2 + w 3 * w 4 + (w 4) ^ 2
  change (8 : ℤ) ≤ Sval ^ 2 + 4 * Aval + 4 * Bval + 3 * (w 5) ^ 2
  have hAnn : 0 ≤ Aval := by dsimp [Aval]; nlinarith [sq_nonneg (2 * w 0 + w 1), sq_nonneg (w 1)]
  have hBnn : 0 ≤ Bval := by dsimp [Bval]; nlinarith [sq_nonneg (2 * w 3 + w 4), sq_nonneg (w 4)]
  have hA0 : Aval = 0 → w 0 = 0 ∧ w 1 = 0 := by
    intro h; dsimp [Aval] at h
    have h1 : (2 * w 0 + w 1) ^ 2 + 3 * (w 1) ^ 2 = 0 := by linarith
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (2 * w 0 + w 1)]
    have hw0 : w 0 = 0 := by nlinarith
    exact ⟨hw0, hw1⟩
  have hB0 : Bval = 0 → w 3 = 0 ∧ w 4 = 0 := by
    intro h; dsimp [Bval] at h
    have h1 : (2 * w 3 + w 4) ^ 2 + 3 * (w 4) ^ 2 = 0 := by linarith
    have hw4 : w 4 = 0 := by nlinarith [sq_nonneg (2 * w 3 + w 4)]
    have hw3 : w 3 = 0 := by nlinarith
    exact ⟨hw3, hw4⟩
  by_cases hw5 : w 5 ≠ 0
  · by_cases hw5_1 : (w 5) ^ 2 = 1
    · by_cases hAB : Aval = 0 ∧ Bval = 0
      · obtain ⟨hw0, hw1⟩ := hA0 hAB.1
        obtain ⟨hw3, hw4⟩ := hB0 hAB.2
        have hS3 : Sval = 3 * (2 * w 2 + w 5) := by dsimp [Sval]; omega
        have hne : 2 * w 2 + w 5 ≠ 0 := by
          have : w 5 = 1 ∨ w 5 = -1 := by
            by_contra h
            have : w 5 ≤ -2 ∨ 2 ≤ w 5 := by omega
            rcases this with h' | h' <;> nlinarith
          omega
        have hS9 : (9 : ℤ) ≤ Sval ^ 2 := by rw [hS3]; nlinarith [sq_pos_of_ne_zero hne]
        nlinarith
      · have hSodd : Sval ≠ 0 := by
          have : w 5 = 1 ∨ w 5 = -1 := by
            by_contra h
            have : w 5 ≤ -2 ∨ 2 ≤ w 5 := by omega
            rcases this with h' | h' <;> nlinarith
          dsimp [Sval]; omega
        have hAB1 : 1 ≤ Aval + Bval := by omega
        nlinarith [sq_pos_of_ne_zero hSodd]
    · have hw5_4 : (4 : ℤ) ≤ (w 5) ^ 2 := by
        have : w 5 ≤ -2 ∨ 2 ≤ w 5 := by
          by_contra h
          have : w 5 = -1 ∨ w 5 = 0 ∨ w 5 = 1 := by omega
          rcases this with h' | h' | h' <;> simp [h'] at hw5 hw5_1
        rcases this with h | h <;> nlinarith
      nlinarith [sq_nonneg Sval]
  · push Not at hw5
    have hSeven : ∃ k : ℤ, Sval = 2 * k :=
      ⟨w 0 + 2 * w 1 + 3 * w 2 + 2 * w 3 + w 4, by dsimp [Sval]; omega⟩
    by_cases hAB2 : 2 ≤ Aval + Bval
    · nlinarith [sq_nonneg Sval]
    · by_cases hA1 : Aval = 1
      · have hBzero : Bval = 0 := by omega
        obtain ⟨hw3, hw4⟩ := hB0 hBzero
        have hSne : Sval ≠ 0 := by
          intro hS0
          have hdiv3 : 3 ∣ (w 0 + 2 * w 1) := ⟨-w 2, by dsimp [Sval] at hS0; omega⟩
          rcases hdiv3 with ⟨q, hq⟩
          have hmod : (w 0 + 2 * w 1) ^ 2 = Aval + 3 * (w 1 * (w 0 + w 1)) := by dsimp [Aval]; ring
          rw [hq, hA1] at hmod
          have hmod3 : 3 * (3 * q ^ 2 - w 1 * (w 0 + w 1)) = 1 := by linarith
          omega
        rcases hSeven with ⟨k, hk⟩
        have hk0 : k ≠ 0 := by omega
        have hS4 : (4 : ℤ) ≤ Sval ^ 2 := by rw [hk]; nlinarith [sq_pos_of_ne_zero hk0]
        nlinarith
      · by_cases hB1 : Bval = 1
        · have hAzero : Aval = 0 := by omega
          obtain ⟨hw0, hw1⟩ := hA0 hAzero
          have hSne : Sval ≠ 0 := by
            intro hS0
            have hdiv3 : 3 ∣ (2 * w 3 + w 4) := ⟨-w 2, by dsimp [Sval] at hS0; omega⟩
            rcases hdiv3 with ⟨q, hq⟩
            have hmod : (2 * w 3 + w 4) ^ 2 = Bval + 3 * (w 3 * (w 3 + w 4)) := by dsimp [Bval]; ring
            rw [hq, hB1] at hmod
            have hmod3 : 3 * (3 * q ^ 2 - w 3 * (w 3 + w 4)) = 1 := by linarith
            omega
          rcases hSeven with ⟨k, hk⟩
          have hk0 : k ≠ 0 := by omega
          have hS4 : (4 : ℤ) ≤ Sval ^ 2 := by rw [hk]; nlinarith [sq_pos_of_ne_zero hk0]
          nlinarith
        · have hAzero : Aval = 0 := by omega
          have hBzero : Bval = 0 := by omega
          obtain ⟨hw0, hw1⟩ := hA0 hAzero
          obtain ⟨hw3, hw4⟩ := hB0 hBzero
          have hw2 : w 2 ≠ 0 := by
            intro h2; apply hw; funext i; fin_cases i <;> assumption
          have hS6 : Sval = 6 * w 2 := by dsimp [Sval]; omega
          rw [hS6]; nlinarith [sq_pos_of_ne_zero hw2]

/-- **Upgrade 2F (`E_6` 6D Separation — Voronoi's First Kind Hypothesis is Necessary by `n = 6`):**
There exists a 6-dimensional full-rank lattice `E_6` (whose Gram matrix is the `E_6` Cartan
matrix) satisfying `μ(E_6)² ≥ 4/3` and `λ₁(E_6^*)² ≥ 4/3`, hence
`μ(E_6)² λ₁(E_6^*)² ≥ 16/9 > 3/2 = 6/4` (and `μ(E_6) λ₁(E_6^*) ≥ 4/3 > √6 / 2`).
In particular, `E_6` is NOT of Voronoi's first kind! -/
theorem E6_beats_sqrt_n_div_2 :
    ∃ B : Matrix (Fin 6) (Fin 6) ℝ,
      IsUnit B.det ∧
      (4 : ℝ) / 3 ≤ coveringRadiusSq B ∧
      (4 : ℝ) / 3 ≤ lambda1Sq (dualBasis B) ∧
      (6 : ℝ) / 4 < coveringRadiusSq B * lambda1Sq (dualBasis B) ∧
      ¬ IsVoronoiFirstKind B := by
  obtain ⟨B, hB, hgramB⟩ := exists_basis_of_posDef E6_posDef
  have hGinv : (gram B)⁻¹ = ((1 : ℝ) / 3) • E6Mint.map (Int.cast : ℤ → ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hgramB, Matrix.mul_smul]
    have hmap : E6Gint.map (Int.cast : ℤ → ℝ) * E6Mint.map (Int.cast : ℤ → ℝ) =
        (3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      ext r s
      have h := congr_fun (congr_fun E6_mul_check r) s
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
      simp only [Matrix.map_apply]
      have hcast : ((∑ x : Fin 6, E6Gint r x * E6Mint x s : ℤ) : ℝ) =
          ((3 * (if r = s then (1 : ℤ) else 0) : ℤ) : ℝ) := by exact_mod_cast h
      simpa using hcast
    rw [hmap, smul_smul]; norm_num
  have hquad_ge : ∀ w : Fin 6 → ℤ, w ≠ 0 →
      (4 : ℝ) / 3 ≤ dot (intCastVec w) ((gram B)⁻¹.mulVec (intCastVec w)) := by
    intro w hw
    rw [hGinv, Matrix.smul_mulVec, dot_smul_right, mulVec_intCastVec_map]
    have hdot_int : dot (intCastVec w) (intCastVec (E6Mint.mulVec w)) =
        ((w ⬝ᵥ E6Mint.mulVec w : ℤ) : ℝ) := by
      unfold dot intCastVec dotProduct; push_cast; rfl
    rw [hdot_int]
    have h2 : (8 : ℤ) ≤ 2 * (w ⬝ᵥ E6Mint.mulVec w) := by
      rw [E6_quad_id w]; exact E6_quad_ge w hw
    have h2R : (8 : ℝ) ≤ 2 * ((w ⬝ᵥ E6Mint.mulVec w : ℤ) : ℝ) := by exact_mod_cast h2
    linarith
  have hlam : (4 : ℝ) / 3 ≤ lambda1Sq (dualBasis B) := by
    rw [le_lambda1Sq_iff (by omega)]
    intro w hw
    unfold latticePoint
    rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hB]
    exact hquad_ge w hw
  let e0 : Fin 6 → ℝ := Pi.single 0 1
  let t : Fin 6 → ℝ := B.mulVec ((gram B)⁻¹.mulVec e0)
  have hcov : (4 : ℝ) / 3 ≤ coveringRadiusSq B := by
    have hdist : (4 : ℝ) / 3 ≤ distSqToLattice B t := by
      rw [le_distSqToLattice_iff]
      intro z
      let w : Fin 6 → ℤ := Pi.single 0 1 - E6Gint.mulVec z
      have hw_ne : w ≠ 0 := by
        intro h0
        have hcomb : w 0 - w 1 + w 3 - w 4 = 1 - 3 * (z 0 - z 1 + z 3 - z 4) := by
          simp only [w, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six, E6Gint,
            Pi.single_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
          norm_num; ring
        have hzero : w 0 - w 1 + w 3 - w 4 = 0 := by
          have c0 : w 0 = 0 := congr_fun h0 0
          have c1 : w 1 = 0 := congr_fun h0 1
          have c3 : w 3 = 0 := congr_fun h0 3
          have c4 : w 4 = 0 := congr_fun h0 4
          omega
        omega
      have hdiff : t - latticePoint B z = B.mulVec ((gram B)⁻¹.mulVec (intCastVec w)) := by
        have hGz : (gram B).mulVec (intCastVec z) = intCastVec (E6Gint.mulVec z) := by
          rw [hgramB, mulVec_intCastVec_map]
        have hvec : (gram B)⁻¹.mulVec e0 - intCastVec z = (gram B)⁻¹.mulVec (intCastVec w) := by
          have hw_cast : intCastVec w = e0 - (gram B).mulVec (intCastVec z) := by
            rw [hGz]; funext i
            simp only [w, e0, intCastVec, Pi.sub_apply, Int.cast_sub]
            by_cases hi : i = 0 <;> simp [hi]
          rw [hw_cast, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul (gram B) (isUnit_det_gram hB), Matrix.one_mulVec]
        dsimp [t, latticePoint]
        rw [← Matrix.mulVec_sub, hvec]
      rw [hdiff, sqNorm_mulVec_eq_dot_gram, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv (gram B) (isUnit_det_gram hB), Matrix.one_mulVec, dot_comm]
      exact hquad_ge w hw_ne
    exact le_trans hdist (distSqToLattice_le_coveringRadiusSq hB t)
  have hprod : (6 : ℝ) / 4 < coveringRadiusSq B * lambda1Sq (dualBasis B) := by nlinarith
  have hnotV : ¬ IsVoronoiFirstKind B := fun hV => by
    have hle := isVoronoiFirstKind_transference_le (by omega) hB hV
    linarith
  exact ⟨B, hB, hcov, hlam, hprod, hnotV⟩

end BanaszczykTransference
