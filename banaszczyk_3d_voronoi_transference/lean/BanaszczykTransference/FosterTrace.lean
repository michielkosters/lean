module

public import BanaszczykTransference.CircularCut
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### 1. Reduced incidence vectors and reduced graph Laplacian -/

/-- Reduced integer edge incidence vector `b_{ij} ∈ ℤ^n` for `i, j ∈ Fin (n + 1)`:
`b_{0, r+1} = e_r`, `b_{s+1, r+1} = e_r - e_s`. -/
def redIncInt {n : ℕ} (i j : Fin (n + 1)) : Fin n → ℤ :=
  fun r => (if j = r.succ then 1 else 0) - (if i = r.succ then 1 else 0)

/-- Real-valued reduced incidence vector `b_{ij} ∈ ℝ^n`. -/
def redInc {n : ℕ} (i j : Fin (n + 1)) : Fin n → ℝ :=
  intCastVec (redIncInt i j)

lemma redIncInt_symm {n : ℕ} (i j : Fin (n + 1)) : redIncInt j i = -redIncInt i j := by
  funext r
  simp [redIncInt]

lemma redInc_symm {n : ℕ} (i j : Fin (n + 1)) : redInc j i = -redInc i j := by
  rw [redInc, redIncInt_symm, intCastVec_neg, redInc]

lemma redIncInt_ne_zero {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) : redIncInt i j ≠ 0 := by
  revert hij
  refine Fin.cases ?_ (fun r => ?_) j
  · refine Fin.cases (fun h0 => absurd rfl h0) (fun s _ h => ?_) i
    have := congr_fun h s
    simp [redIncInt, (Fin.succ_ne_zero s).symm] at this
  · intro hij h
    have := congr_fun h r
    have hir : i ≠ r.succ := hij
    simp [redIncInt, hir] at this

lemma dot_redInc {n : ℕ} (i j : Fin (n + 1)) (x : Fin n → ℝ) :
    dot (redInc i j) x =
      Fin.cons (α := fun _ => ℝ) 0 x j - Fin.cons (α := fun _ => ℝ) 0 x i := by
  unfold dot redInc intCastVec redIncInt
  have h1 : ∀ k : Fin (n + 1),
      ∑ r : Fin n, (if k = r.succ then (1 : ℝ) else 0) * x r =
        Fin.cons (α := fun _ => ℝ) 0 x k := by
    intro k
    refine Fin.cases ?_ (fun s => ?_) k
    · simp only [Fin.cons_zero]
      exact Finset.sum_eq_zero fun r _ => by simp [(Fin.succ_ne_zero r).symm]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro r _ hrs
        have hne : s.succ ≠ r.succ := fun h => hrs (Fin.succ_injective _ h).symm
        simp [hne]
      · intro hs; exact absurd (Finset.mem_univ s) hs
  have hsplit : ∑ r : Fin n, (((if j = r.succ then (1 : ℤ) else 0) -
        (if i = r.succ then (1 : ℤ) else 0) : ℤ) : ℝ) * x r =
      (∑ r : Fin n, (if j = r.succ then (1 : ℝ) else 0) * x r) -
      (∑ r : Fin n, (if i = r.succ then (1 : ℝ) else 0) * x r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hsplit, h1 j, h1 i]

/-- Dual lattice vector `u_{ij} = B^* b_{ij} ∈ Λ^*` associated to pair `(i, j)`. -/
noncomputable def dualEdgeVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin (n + 1)) : Fin n → ℝ :=
  latticePoint (dualBasis B) (redIncInt i j)

/-- Effective resistance `R_eff(i, j) = ‖u_{ij}‖² = b_{ij}ᵀ G⁻¹ b_{ij}`. -/
noncomputable def effRes {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  sqNorm (dualEdgeVec B i j)

lemma effRes_symm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin (n + 1)) :
    effRes B i j = effRes B j i := by
  unfold effRes dualEdgeVec
  rw [redIncInt_symm, latticePoint_neg, sqNorm_neg]

lemma effRes_eq_dot_invGram {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (i j : Fin (n + 1)) :
    effRes B i j = dot (redInc i j) ((gram B)⁻¹.mulVec (redInc i j)) := by
  unfold effRes dualEdgeVec latticePoint redInc
  rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hB]

lemma trace_mul_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Matrix.trace (M * Matrix.vecMulVec u v) = dot v (M.mulVec u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dot, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma effRes_eq_trace {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    (i j : Fin (n + 1)) :
    effRes B i j = Matrix.trace ((gram B)⁻¹ * Matrix.vecMulVec (redInc i j) (redInc i j)) := by
  rw [effRes_eq_dot_invGram hB, trace_mul_vecMulVec]

/-! ### 2. Reduced Laplacian identity, Foster–Trace Identity, and Theorems 2 & 3 -/

namespace ObtuseSuperbase

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (S : ObtuseSuperbase B)

/-- Reduced graph Laplacian identity:
`G = Bᵀ B = ∑_{i < j} p_{ij} (b_{ij} b_{ij}ᵀ)`. -/
theorem gram_eq_sum_conorm_vecMulVec :
    gram B = ∑ p ∈ upperPairs (n + 1),
      S.conorm p.1 p.2 • Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2) := by
  ext r s
  rw [gram_apply, ← S.basis_eq r, ← S.basis_eq s, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [dot_self_eq_sqNorm, S.sqNorm_v_eq_sum_conorm r.succ]
    -- Each `(redInc i j r)^2` is `1` iff `r.succ = i` or `r.succ = j`, else `0`.
    have hterm : ∀ p ∈ upperPairs (n + 1),
        S.conorm p.1 p.2 * (redInc p.1 p.2 r * redInc p.1 p.2 r) =
        if p.1 = r.succ ∨ p.2 = r.succ then S.conorm p.1 p.2 else 0 := by
      intro p hp
      have hlt : p.1 < p.2 := mem_upperPairs.mp hp
      have hne : p.1 ≠ p.2 := ne_of_lt hlt
      by_cases h1 : p.1 = r.succ
      · have h2 : p.2 ≠ r.succ := fun h => hne (h1.trans h.symm)
        simp [redInc, intCastVec, redIncInt, h1, h2]
      · by_cases h2 : p.2 = r.succ
        · simp [redInc, intCastVec, redIncInt, h1, h2]
        · simp [redInc, intCastVec, redIncInt, h1, h2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun j hj => if r.succ < j then (r.succ, j) else (j, r.succ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : j ≠ r.succ := Finset.ne_of_mem_erase hj
      simp only [Finset.mem_filter, mem_upperPairs]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hnot : ¬ (r.succ < j) := not_lt.mpr (le_of_lt hlt)
        simp [hnot, hlt]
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
        refine ⟨b, Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, Finset.mem_univ _⟩, ?_⟩
        simp [hlt]
      · subst h2
        refine ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩, ?_⟩
        have hnot : ¬ (r.succ < a) := not_lt.mpr (le_of_lt hlt)
        simp [hnot]
    · intro j hj
      split_ifs with hlt
      · rfl
      · exact S.conorm_symm r.succ j
  · -- Off-diagonal `r ≠ s`: only the unique ordered pair `{r.succ, s.succ}` contributes `-conorm`
    have hdot : dot (S.v r.succ) (S.v s.succ) = -S.conorm r.succ s.succ := by
      simp [conorm]
    rw [hdot]
    let p0 : Fin (n + 1) × Fin (n + 1) :=
      if r.succ < s.succ then (r.succ, s.succ) else (s.succ, r.succ)
    have hp0_mem : p0 ∈ upperPairs (n + 1) := by
      rw [mem_upperPairs]
      have hne : r.succ ≠ s.succ := fun h => hrs (Fin.succ_injective _ h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [p0, hlt]
      · have hnot : ¬ (r.succ < s.succ) := not_lt.mpr (le_of_lt hgt)
        simp [p0, hnot, hgt]
    rw [Finset.sum_eq_single p0]
    · have hne : r.succ ≠ s.succ := fun h => hrs (Fin.succ_injective _ h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [p0, hlt, redInc, intCastVec, redIncInt, hne, hne.symm]
      · have hnot : ¬ (r.succ < s.succ) := not_lt.mpr (le_of_lt hgt)
        simp [p0, hnot, redInc, intCastVec, redIncInt, hne, hne.symm, S.conorm_symm]
    · rintro ⟨a, b⟩ hp hne_p0
      have hlt : a < b := mem_upperPairs.mp hp
      have hprod : redInc a b r * redInc a b s = 0 := by
        by_cases hr : a = r.succ ∨ b = r.succ
        · by_cases hs : a = s.succ ∨ b = s.succ
          · exfalso
            have hne_rs : r.succ ≠ s.succ := fun h => hrs (Fin.succ_injective _ h)
            rcases hr with rfl | rfl <;> rcases hs with h | h
            · exact hne_rs h
            · rw [h] at hlt
              apply hne_p0
              ext <;> simp [p0, hlt, h]
            · rw [h] at hlt
              have hnot : ¬ (r.succ < s.succ) := not_lt.mpr (le_of_lt hlt)
              apply hne_p0
              ext <;> simp [p0, hnot, h]
            · exact hne_rs h
          · push Not at hs
            have h0 : redInc a b s = 0 := by
              simp [redInc, intCastVec, redIncInt, hs.1, hs.2]
            rw [h0, mul_zero]
        · push Not at hr
          have h0 : redInc a b r = 0 := by
            simp [redInc, intCastVec, redIncInt, hr.1, hr.2]
          rw [h0, zero_mul]
      rw [hprod, mul_zero]
    · intro hnot; exact absurd hp0_mem hnot

/-- **Foster–Trace Identity:**
For every full-rank obtuse superbase `S`, `∑_{i < j} p_{ij} R_eff(i, j) = n`. -/
theorem foster_trace_identity (hB : IsUnit B.det) :
    ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * effRes B p.1 p.2 = (n : ℝ) := by
  have hG : IsUnit (gram B).det := isUnit_det_gram hB
  symm
  calc (n : ℝ)
      = Matrix.trace ((gram B)⁻¹ * gram B) := by
          rw [Matrix.nonsing_inv_mul (gram B) hG]
          simp [Matrix.trace]
    _ = Matrix.trace ((gram B)⁻¹ * ∑ p ∈ upperPairs (n + 1),
          S.conorm p.1 p.2 • Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)) := by
          congr 2
          exact S.gram_eq_sum_conorm_vecMulVec
    _ = ∑ p ∈ upperPairs (n + 1),
          Matrix.trace ((gram B)⁻¹ *
            (S.conorm p.1 p.2 • Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2))) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * effRes B p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← effRes_eq_trace hB]

/-- **Theorem 2A (Foster–Trace Dual-Norm Bound):**
For every `n ≥ 1` and every full-rank obtuse superbase `S`,
`λ₁(Λ^*)² ≤ n / S(Λ)`. -/
theorem dualLambda1Sq_le_div_totalConorm (hn : 0 < n) (hB : IsUnit B.det) :
    lambda1Sq (dualBasis B) ≤ (n : ℝ) / S.totalConorm := by
  have hSpos : 0 < S.totalConorm := S.totalConorm_pos hn hB
  rw [le_div_iff₀ hSpos]
  calc lambda1Sq (dualBasis B) * S.totalConorm
      = ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * lambda1Sq (dualBasis B) := by
          unfold totalConorm
          rw [mul_comm, Finset.sum_mul]
    _ ≤ ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * effRes B p.1 p.2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
          have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg hne
          have hle : lambda1Sq (dualBasis B) ≤ effRes B p.1 p.2 :=
            lambda1Sq_le (dualBasis B) (redIncInt_ne_zero hne)
          exact mul_le_mul_of_nonneg_left hle hnn
    _ = (n : ℝ) := S.foster_trace_identity hB

/-- **Theorem 2B (Equi-Resistance Equality Characterization):**
`λ₁(Λ^*)² = n / S(Λ)` if and only if every positive-conorm edge has
`R_eff(i, j) = λ₁(Λ^*)² = n / S(Λ)`. -/
theorem dualLambda1Sq_eq_iff_equiResistant (hn : 0 < n) (hB : IsUnit B.det) :
    lambda1Sq (dualBasis B) = (n : ℝ) / S.totalConorm ↔
      ∀ i j : Fin (n + 1), 0 < S.conorm i j →
        effRes B i j = lambda1Sq (dualBasis B) ∧ effRes B i j = (n : ℝ) / S.totalConorm := by
  have hSpos : 0 < S.totalConorm := S.totalConorm_pos hn hB
  constructor
  · intro heq i j hpos
    have hne : i ≠ j := by
      rintro rfl
      unfold conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos
      linarith [sqNorm_nonneg (S.v i)]
    have hdiff_zero : ∑ p ∈ upperPairs (n + 1),
        S.conorm p.1 p.2 * (effRes B p.1 p.2 - lambda1Sq (dualBasis B)) = 0 := by
      have h1 : ∑ p ∈ upperPairs (n + 1),
          S.conorm p.1 p.2 * (effRes B p.1 p.2 - lambda1Sq (dualBasis B)) =
          (∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * effRes B p.1 p.2) -
          S.totalConorm * lambda1Sq (dualBasis B) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      rw [h1, S.foster_trace_identity hB, heq]
      field_simp [ne_of_gt hSpos]
      ring
    have hterm_nn : ∀ p ∈ upperPairs (n + 1),
        0 ≤ S.conorm p.1 p.2 * (effRes B p.1 p.2 - lambda1Sq (dualBasis B)) := by
      intro p hp
      have hpne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      exact mul_nonneg (S.conorm_nonneg hpne)
        (sub_nonneg.mpr (lambda1Sq_le (dualBasis B) (redIncInt_ne_zero hpne)))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero
    have hpair : ∀ a b : Fin (n + 1), a < b → 0 < S.conorm a b →
        effRes B a b = lambda1Sq (dualBasis B) := by
      intro a b hab hpos'
      have hz := hterm_zero (a, b) (mem_upperPairs.mpr hab)
      rcases mul_eq_zero.mp hz with hc0 | hd0
      · linarith
      · linarith
    have heff : effRes B i j = lambda1Sq (dualBasis B) := by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hpair i j hij hpos
      · rw [effRes_symm]
        exact hpair j i hji (by rwa [S.conorm_symm])
    exact ⟨heff, heff.trans heq⟩
  · intro hall
    apply le_antisymm (S.dualLambda1Sq_le_div_totalConorm hn hB)
    have hne_edge : ∃ p ∈ upperPairs (n + 1), 0 < S.conorm p.1 p.2 := by
      by_contra hnot
      push Not at hnot
      have h0 : S.totalConorm = 0 :=
        Finset.sum_eq_zero fun p hp =>
          le_antisymm (hnot p hp) (S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp)))
      linarith
    obtain ⟨p, _, hp⟩ := hne_edge
    have ⟨h1, h2⟩ := hall p.1 p.2 hp
    linarith

/-- **Theorem 3A (Banaszczyk Transference for Voronoi's First Kind, All `n ≥ 1`):**
For every full-rank obtuse superbase `S` in dimension `n ≥ 1`,
`μ(Λ)² λ₁(Λ^*)² ≤ n / 4` (hence `μ(Λ) λ₁(Λ^*) ≤ √n / 2`). -/
theorem voronoiFirstKind_transference_le (S : ObtuseSuperbase B) (hn : 0 < n) (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ (n : ℝ) / 4 := by
  have hSpos : 0 < S.totalConorm := S.totalConorm_pos hn hB
  have hcov := S.coveringRadiusSq_le_totalConorm_div_four hB
  have hlam := S.dualLambda1Sq_le_div_totalConorm hn hB
  have hlamNN : 0 ≤ lambda1Sq (dualBasis B) := lambda1Sq_nonneg hn (dualBasis B)
  calc coveringRadiusSq B * lambda1Sq (dualBasis B)
      ≤ (S.totalConorm / 4) * ((n : ℝ) / S.totalConorm) :=
        mul_le_mul hcov hlam hlamNN (by positivity)
    _ = (n : ℝ) / 4 := by field_simp [ne_of_gt hSpos]

/-- **Theorem 3B (Exact Equality Characterization for Voronoi's First Kind):**
`μ(Λ)² λ₁(Λ^*)² = n / 4` if and only if `H(Λ)` is bipartite AND every positive-conorm edge
has `R_eff(i, j) = λ₁(Λ^*)² = n / S(Λ)`. -/
theorem voronoiFirstKind_transference_eq_iff (hn : 0 < n) (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) = (n : ℝ) / 4 ↔
      (∃ c : Fin (n + 1) → Bool, ∀ i j : Fin (n + 1), 0 < S.conorm i j → c i ≠ c j) ∧
      (∀ i j : Fin (n + 1), 0 < S.conorm i j →
        effRes B i j = lambda1Sq (dualBasis B) ∧ effRes B i j = (n : ℝ) / S.totalConorm) := by
  have hSpos : 0 < S.totalConorm := S.totalConorm_pos hn hB
  have hcov := S.coveringRadiusSq_le_totalConorm_div_four hB
  have hlam := S.dualLambda1Sq_le_div_totalConorm hn hB
  have hBdual : IsUnit (dualBasis B).det := isUnit_det_dualBasis hB
  have hlamPos : 0 < lambda1Sq (dualBasis B) := lambda1Sq_pos hn hBdual
  have hcovNN : 0 ≤ coveringRadiusSq B := coveringRadiusSq_nonneg hB
  rw [← S.coveringRadiusSq_eq_iff_bipartite hB, ← S.dualLambda1Sq_eq_iff_equiResistant hn hB]
  constructor
  · intro heq
    have hprod : (S.totalConorm / 4) * ((n : ℝ) / S.totalConorm) = (n : ℝ) / 4 := by
      field_simp [ne_of_gt hSpos]
    constructor
    · by_contra hne
      have hlt : coveringRadiusSq B < S.totalConorm / 4 := lt_of_le_of_ne hcov hne
      have h1 : coveringRadiusSq B * lambda1Sq (dualBasis B) <
          (S.totalConorm / 4) * lambda1Sq (dualBasis B) :=
        mul_lt_mul_of_pos_right hlt hlamPos
      have h2 : (S.totalConorm / 4) * lambda1Sq (dualBasis B) ≤
          (S.totalConorm / 4) * ((n : ℝ) / S.totalConorm) :=
        mul_le_mul_of_nonneg_left hlam (by positivity)
      linarith
    · by_contra hne
      have hlt : lambda1Sq (dualBasis B) < (n : ℝ) / S.totalConorm := lt_of_le_of_ne hlam hne
      have h1 : coveringRadiusSq B * lambda1Sq (dualBasis B) ≤
          (S.totalConorm / 4) * lambda1Sq (dualBasis B) :=
        mul_le_mul_of_nonneg_right hcov (le_of_lt hlamPos)
      have h2 : (S.totalConorm / 4) * lambda1Sq (dualBasis B) <
          (S.totalConorm / 4) * ((n : ℝ) / S.totalConorm) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    field_simp [ne_of_gt hSpos]

end ObtuseSuperbase

/-- Basis-independent statement of Theorem 3A for any lattice of Voronoi's first kind. -/
theorem isVoronoiFirstKind_transference_le {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) (hV : IsVoronoiFirstKind B) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ (n : ℝ) / 4 := by
  rcases hV with ⟨U, hU, ⟨S⟩⟩
  have hsim : Similar B (B * U.map (Int.cast : ℤ → ℝ)) :=
    ⟨1, 1, U, zero_lt_one, by simp, hU, by simp⟩
  have hBU : IsUnit (B * U.map (Int.cast : ℤ → ℝ)).det := hsim.isUnit_det hB
  rw [← hsim.transferenceSq_eq hB]
  exact S.voronoiFirstKind_transference_le hn hBU

theorem isVoronoiFirstKind_transferenceProduct_le {n : ℕ} (hn : 0 < n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) (hV : IsVoronoiFirstKind B) :
    transferenceProduct B ≤ Real.sqrt (n : ℝ) / 2 := by
  unfold transferenceProduct
  have h := isVoronoiFirstKind_transference_le hn hB hV
  have h2 : Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_le_sqrt h

/-! ### 3. Dirichlet energy, automorphism invariance of `effRes`, and Upgrade 1 (Regular Graphs) -/

namespace ObtuseSuperbase

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (S : ObtuseSuperbase B)

/-- Dirichlet bilinear form `D_S(u, v) = ∑_{i < j} p_{ij} (u_i - u_j)(v_i - v_j)` on `Fin (n + 1)`. -/
def dirichlet (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * (u p.1 - u p.2) * (v p.1 - v p.2)

lemma dirichlet_comm (u v : Fin (n + 1) → ℝ) : S.dirichlet u v = S.dirichlet v u := by
  unfold dirichlet
  refine Finset.sum_congr rfl fun p _ => by ring

lemma dirichlet_self_nonneg (u : Fin (n + 1) → ℝ) : 0 ≤ S.dirichlet u u := by
  unfold dirichlet
  refine Finset.sum_nonneg fun p hp => ?_
  have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
  have hsq : (u p.1 - u p.2) * (u p.1 - u p.2) = (u p.1 - u p.2) ^ 2 := by ring
  rw [mul_assoc, hsq]
  exact mul_nonneg hnn (sq_nonneg _)

/-- Cauchy–Schwarz inequality for the Dirichlet form `D_S`. -/
lemma dirichlet_sq_le (u v : Fin (n + 1) → ℝ) :
    (S.dirichlet u v) ^ 2 ≤ S.dirichlet u u * S.dirichlet v v := by
  let f : Fin (n + 1) × Fin (n + 1) → ℝ :=
    fun p => Real.sqrt (max 0 (S.conorm p.1 p.2)) * (u p.1 - u p.2)
  let g : Fin (n + 1) × Fin (n + 1) → ℝ :=
    fun p => Real.sqrt (max 0 (S.conorm p.1 p.2)) * (v p.1 - v p.2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (upperPairs (n + 1)) f g
  have hfg : ∑ p ∈ upperPairs (n + 1), f p * g p = S.dirichlet u v := by
    unfold dirichlet
    refine Finset.sum_congr rfl fun p hp => ?_
    have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
    have hmax : max 0 (S.conorm p.1 p.2) = S.conorm p.1 p.2 := max_eq_right hnn
    dsimp [f, g]
    rw [hmax]
    have hsq := Real.mul_self_sqrt hnn
    calc Real.sqrt (S.conorm p.1 p.2) * (u p.1 - u p.2) *
            (Real.sqrt (S.conorm p.1 p.2) * (v p.1 - v p.2))
        = (Real.sqrt (S.conorm p.1 p.2) * Real.sqrt (S.conorm p.1 p.2)) *
            (u p.1 - u p.2) * (v p.1 - v p.2) := by ring
      _ = S.conorm p.1 p.2 * (u p.1 - u p.2) * (v p.1 - v p.2) := by rw [hsq]
  have hf2 : ∑ p ∈ upperPairs (n + 1), (f p) ^ 2 = S.dirichlet u u := by
    unfold dirichlet
    refine Finset.sum_congr rfl fun p hp => ?_
    have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
    have hmax : max 0 (S.conorm p.1 p.2) = S.conorm p.1 p.2 := max_eq_right hnn
    dsimp [f]
    rw [hmax, mul_pow, Real.sq_sqrt hnn]
    ring
  have hg2 : ∑ p ∈ upperPairs (n + 1), (g p) ^ 2 = S.dirichlet v v := by
    unfold dirichlet
    refine Finset.sum_congr rfl fun p hp => ?_
    have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
    have hmax : max 0 (S.conorm p.1 p.2) = S.conorm p.1 p.2 := max_eq_right hnn
    dsimp [g]
    rw [hmax, mul_pow, Real.sq_sqrt hnn]
    ring
  rw [hfg, hf2, hg2] at hcs
  exact hcs

/-- The Dirichlet form of `Fin.cons 0 x` and `Fin.cons 0 y` equals `xᵀ G y`. -/
lemma dirichlet_cons_zero (x y : Fin n → ℝ) :
    S.dirichlet (Fin.cons 0 x) (Fin.cons 0 y) = dot x ((gram B).mulVec y) := by
  rw [S.gram_eq_sum_conorm_vecMulVec]
  unfold dirichlet
  have hmv : (∑ p ∈ upperPairs (n + 1),
        S.conorm p.1 p.2 • Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)).mulVec y =
      ∑ p ∈ upperPairs (n + 1),
        S.conorm p.1 p.2 • ((Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)).mulVec y) := by
    funext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hmv, dot_sum_right]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dot_smul_right]
  have hrank1 : dot x ((Matrix.vecMulVec (redInc p.1 p.2) (redInc p.1 p.2)).mulVec y) =
      dot (redInc p.1 p.2) x * dot (redInc p.1 p.2) y := by
    unfold dot Matrix.mulVec dotProduct Matrix.vecMulVec
    simp only [Matrix.of_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrank1, dot_redInc, dot_redInc]
  ring

/-- Shifting either argument of `dirichlet` by a constant leaves it unchanged. -/
lemma dirichlet_shift_left (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    S.dirichlet (fun i => u i - c) v = S.dirichlet u v := by
  unfold dirichlet
  refine Finset.sum_congr rfl fun p _ => by ring

/-- **Laplacian Poisson Equation:** For any dual integer vector `w : Fin n → ℤ`, let
`z : Fin (n + 1) → ℤ := Fin.cons (-∑ j, w j) w` (zero-sum) and
`x : Fin (n + 1) → ℝ := Fin.cons 0 ((gram B)⁻¹ *ᵥ intCastVec w)`.
Then for EVERY potential `φ : Fin (n + 1) → ℝ`,
`D_S(φ, x) = ∑ i, φ i * z i`, and `D_S(x, x) = ‖B^* w‖²`. -/
lemma dirichlet_poisson (hB : IsUnit B.det) (w : Fin n → ℤ) (φ : Fin (n + 1) → ℝ) :
    S.dirichlet φ (Fin.cons (α := fun _ => ℝ) 0 ((gram B)⁻¹.mulVec (intCastVec w))) =
      ∑ i : Fin (n + 1),
        φ i * ((Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, w j)) w i : ℤ) : ℝ) := by
  have hG : IsUnit (gram B).det := isUnit_det_gram hB
  let ψ : Fin n → ℝ := fun j => φ j.succ - φ 0
  have hφ : (fun i : Fin (n + 1) => φ i - φ 0) = Fin.cons (α := fun _ => ℝ) 0 ψ := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp [ψ]
  rw [← S.dirichlet_shift_left (φ 0), hφ, S.dirichlet_cons_zero,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (gram B) hG, Matrix.one_mulVec]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, dot, intCastVec, ψ, Int.cast_neg, Int.cast_sum]
  have h1 : ∑ j : Fin n, (φ j.succ - φ 0) * (w j : ℝ) =
      (∑ j : Fin n, φ j.succ * (w j : ℝ)) - φ 0 * ∑ j : Fin n, (w j : ℝ) := by
    have hsub : ∀ j : Fin n, (φ j.succ - φ 0) * (w j : ℝ) =
        φ j.succ * (w j : ℝ) - φ 0 * (w j : ℝ) := fun j => sub_mul _ _ _
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1]
  ring

/-- `D_S(x, x) = ‖B^* w‖²` for the Poisson potential `x = Fin.cons 0 (G⁻¹ w)`. -/
lemma dirichlet_poisson_self (hB : IsUnit B.det) (w : Fin n → ℤ) :
    S.dirichlet (Fin.cons (α := fun _ => ℝ) 0 ((gram B)⁻¹.mulVec (intCastVec w)))
      (Fin.cons (α := fun _ => ℝ) 0 ((gram B)⁻¹.mulVec (intCastVec w))) =
      sqNorm (latticePoint (dualBasis B) w) := by
  rw [S.dirichlet_poisson hB w, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
  unfold latticePoint
  rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hB, dot_comm]
  rfl

/-- Automorphism invariance of effective resistance: any permutation `σ` of `Fin (n + 1)`
preserving all conorms preserves all effective resistances `R_eff(σ a, σ b) = R_eff(a, b)`. -/
theorem effRes_of_automorphism (hB : IsUnit B.det) (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : ∀ i j : Fin (n + 1), S.conorm (σ i) (σ j) = S.conorm i j)
    (a b : Fin (n + 1)) :
    effRes B (σ a) (σ b) = effRes B a b := by
  have hdir_perm : ∀ u v : Fin (n + 1) → ℝ, S.dirichlet (u ∘ σ) (v ∘ σ) = S.dirichlet u v := by
    intro u v
    have h2l := two_mul_sum_upperPairs
      (fun i j => if i = j then (0 : ℝ) else S.conorm i j * (u (σ i) - u (σ j)) * (v (σ i) - v (σ j)))
      (fun i j => by
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := Ne.symm h
          simp only [h, h', ↓reduceIte, S.conorm_symm]; ring)
      (fun i => by simp)
    have h2r := two_mul_sum_upperPairs
      (fun i j => if i = j then (0 : ℝ) else S.conorm i j * (u i - u j) * (v i - v j))
      (fun i j => by
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := Ne.symm h
          simp only [h, h', ↓reduceIte, S.conorm_symm]; ring)
      (fun i => by simp)
    have hl : S.dirichlet (u ∘ σ) (v ∘ σ) = ∑ p ∈ upperPairs (n + 1),
        if p.1 = p.2 then (0 : ℝ) else S.conorm p.1 p.2 * (u (σ p.1) - u (σ p.2)) * (v (σ p.1) - v (σ p.2)) := by
      unfold dirichlet
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      simp [hne]
    have hr : S.dirichlet u v = ∑ p ∈ upperPairs (n + 1),
        if p.1 = p.2 then (0 : ℝ) else S.conorm p.1 p.2 * (u p.1 - u p.2) * (v p.1 - v p.2) := by
      unfold dirichlet
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      simp [hne]
    have hfull : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i = j then (0 : ℝ) else S.conorm i j * (u (σ i) - u (σ j)) * (v (σ i) - v (σ j))) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i = j then (0 : ℝ) else S.conorm i j * (u i - u j) * (v i - v j)) := by
      conv_rhs => rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp
      · have hne : σ i ≠ σ j := fun h' => h (σ.injective h')
        simp [h, hne, hσ i j]
    linarith
  -- Let `x` be the Poisson potential for `redIncInt a b` and `y` for `redIncInt (σ a) (σ b)`.
  let x : Fin (n + 1) → ℝ := Fin.cons 0 ((gram B)⁻¹.mulVec (redInc a b))
  let y : Fin (n + 1) → ℝ := Fin.cons 0 ((gram B)⁻¹.mulVec (redInc (σ a) (σ b)))
  have hcons_redInc : ∀ p q : Fin (n + 1), ∀ φ : Fin (n + 1) → ℝ,
      S.dirichlet φ (Fin.cons 0 ((gram B)⁻¹.mulVec (redInc p q))) = φ q - φ p := by
    intro p q φ
    rw [redInc, S.dirichlet_poisson hB (redIncInt p q) φ]
    have hz : ∀ k : Fin (n + 1),
        Fin.cons (α := fun _ => ℤ) (-(∑ j : Fin n, redIncInt p q j)) (redIncInt p q) k =
          (if k = q then 1 else 0) - (if k = p then 1 else 0) := by
      intro k
      have hsum : ∑ j : Fin n, redIncInt p q j =
          (if q = 0 then 0 else 1) - (if p = 0 then 0 else 1) := by
        unfold redIncInt
        rw [Finset.sum_sub_distrib]
        have h1 : ∀ u : Fin (n + 1),
            ∑ j : Fin n, (if u = j.succ then (1 : ℤ) else 0) = if u = 0 then 0 else 1 := by
          intro u
          refine Fin.cases ?_ (fun r => ?_) u
          · exact Finset.sum_eq_zero fun j _ => by simp [(Fin.succ_ne_zero j).symm]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro j _ hjr
              have : r.succ ≠ j.succ := fun h => hjr (Fin.succ_injective _ h).symm
              simp [this]
            · intro hr; exact absurd (Finset.mem_univ r) hr
        rw [h1 q, h1 p]
      refine Fin.cases ?_ (fun r => ?_) k
      · simp only [Fin.cons_zero, hsum]
        by_cases hq : q = 0 <;> by_cases hp : p = 0 <;>
          simp [hq, hp, Ne.symm]
      · simp only [Fin.cons_succ, redIncInt]
        have h1 : (q = r.succ) ↔ (r.succ = q) := eq_comm
        have h2 : (p = r.succ) ↔ (r.succ = p) := eq_comm
        simp [h1, h2]
    simp_rw [hz]
    have hsplit : ∑ i : Fin (n + 1),
        φ i * ((((if i = q then (1 : ℤ) else 0) - (if i = p then (1 : ℤ) else 0) : ℤ) : ℝ)) =
        (∑ i : Fin (n + 1), φ i * (if i = q then (1 : ℝ) else 0)) -
        (∑ i : Fin (n + 1), φ i * (if i = p then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    have hq : ∑ i : Fin (n + 1), φ i * (if i = q then (1 : ℝ) else 0) = φ q := by
      rw [Finset.sum_eq_single q]
      · simp
      · intro i _ hiq; simp [hiq]
      · intro h; exact absurd (Finset.mem_univ q) h
    have hp : ∑ i : Fin (n + 1), φ i * (if i = p then (1 : ℝ) else 0) = φ p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ hip; simp [hip]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hq, hp]
  -- Now compare `D_S(y, y)` and `D_S(x, x)` using `D_S(y ∘ σ, x)`!
  have hyy : S.dirichlet y y = effRes B (σ a) (σ b) :=
    S.dirichlet_poisson_self hB (redIncInt (σ a) (σ b))
  have hxx : S.dirichlet x x = effRes B a b :=
    S.dirichlet_poisson_self hB (redIncInt a b)
  have hxy : S.dirichlet (y ∘ σ) x = S.dirichlet y y := by
    rw [hcons_redInc a b (y ∘ σ), Function.comp_apply, Function.comp_apply,
      ← hcons_redInc (σ a) (σ b) y]
  have hyx : S.dirichlet (y ∘ σ) x = S.dirichlet x x := by
    have h1 : S.dirichlet (y ∘ σ) x = S.dirichlet y (x ∘ σ.symm) := by
      have := hdir_perm y (x ∘ σ.symm)
      have hcomp : (x ∘ σ.symm) ∘ σ = x := by
        funext k; simp
      rw [hcomp] at this
      exact this
    rw [h1, S.dirichlet_comm, hcons_redInc (σ a) (σ b) (x ∘ σ.symm)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact (hcons_redInc a b x).symm
  linarith

/-- Predicate: `S` is a unit-weighted `d`-regular obtuse superbase (`p_{ij} ∈ {0, 1}`, every
vertex has degree `d`, expressed as `∑_{j ≠ i} p_{ij} = d`). -/
def IsUnitRegular (d : ℕ) : Prop :=
  (∀ i j : Fin (n + 1), i ≠ j → S.conorm i j = 0 ∨ S.conorm i j = 1) ∧
  (∀ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, S.conorm i j = (d : ℝ))

lemma degree_of_isUnitRegular {d : ℕ} (hreg : S.IsUnitRegular d) (i : Fin (n + 1)) :
    letI := Classical.propDecidable
    (Finset.univ.filter (fun j => S.supportGraph.Adj i j)).card = d := by
  classical
  have hsum : ((Finset.univ.filter (fun j => S.supportGraph.Adj i j)).card : ℝ) = (d : ℝ) := by
    rw [← hreg.2 i]
    have h1 : ∑ j ∈ Finset.univ.erase i, S.conorm i j =
        ∑ j ∈ Finset.univ.erase i, if S.supportGraph.Adj i j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rcases hreg.1 i j hne with h0 | h1
      · have hnot : ¬ S.supportGraph.Adj i j := by simp [supportGraph, h0]
        simp [h0, hnot]
      · have hadj : S.supportGraph.Adj i j := ⟨hne, by linarith⟩
        simp [h1, hadj]
    rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.univ.erase i).filter (fun j => S.supportGraph.Adj i j) =
        Finset.univ.filter (fun j => S.supportGraph.Adj i j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1.symm, h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hsum

lemma totalConorm_of_isUnitRegular {d : ℕ} (hreg : S.IsUnitRegular d) :
    S.totalConorm = ((n : ℝ) + 1) * (d : ℝ) / 2 := by
  have h2 := S.two_mul_totalConorm
  have hdeg : ∀ i : Fin (n + 1), sqNorm (S.v i) = (d : ℝ) := by
    intro i
    rw [S.sqNorm_v_eq_sum_conorm i, hreg.2 i]
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

/-- **Upgrade 1 (Pure-Algebra Cauchy–Schwarz Non-Edge Dual-Norm Lower Bound):**
For every connected unit-weighted `d`-regular obtuse superbase (`n ≥ 1`, `d ≥ 1`),
every nonzero dual integer vector `w : Fin n → ℤ` that is NOT `± redIncInt a b` for an edge
`a ~ b` of `H(Λ)` satisfies `‖B^* w‖² ≥ 2 / d > n / S(Λ)`. -/
theorem regular_nonedge_dual_norm_ge (hB : IsUnit B.det)
    {d : ℕ} (hd : 0 < d) (hreg : S.IsUnitRegular d)
    (w : Fin n → ℤ) (hw : w ≠ 0)
    (hnonedge : ∀ a b : Fin (n + 1), S.supportGraph.Adj a b → w ≠ redIncInt a b) :
    (2 : ℝ) / (d : ℝ) ≤ sqNorm (latticePoint (dualBasis B) w) := by
  classical
  let z : Fin (n + 1) → ℤ := Fin.cons (-(∑ j : Fin n, w j)) w
  let x : Fin (n + 1) → ℝ := Fin.cons 0 ((gram B)⁻¹.mulVec (intCastVec w))
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hxx : S.dirichlet x x = sqNorm (latticePoint (dualBasis B) w) :=
    S.dirichlet_poisson_self hB w
  have hz_sum : ∑ i : Fin (n + 1), z i = 0 := by
    rw [Fin.sum_univ_succ]
    simp [z]
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hw
    funext j
    have := congr_fun h0 j.succ
    simpa [z] using this
  have hsum_sq_pos : 0 < ∑ i : Fin (n + 1), (z i) ^ 2 := by
    have hnn : ∀ i : Fin (n + 1), 0 ≤ (z i) ^ 2 := fun i => sq_nonneg _
    have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz_ne (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hpos0 : 0 < (z i0) ^ 2 := sq_pos_of_ne_zero hi0
    have hle : (z i0) ^ 2 ≤ ∑ i : Fin (n + 1), (z i) ^ 2 :=
      Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0)
    omega
  -- Parity: `∑ z_i^2` is even because `∑ z_i = 0`
  have hsum_sq_even : 2 ∣ ∑ i : Fin (n + 1), (z i) ^ 2 := by
    have hsub : ∑ i : Fin (n + 1), ((z i) ^ 2 - z i) = ∑ i : Fin (n + 1), (z i) ^ 2 := by
      rw [Finset.sum_sub_distrib, hz_sum, sub_zero]
    rw [← hsub]
    refine Finset.dvd_sum fun i _ => ?_
    have hev : Even ((z i) ^ 2 - z i) := by
      rcases Int.even_or_odd (z i) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨2 * k ^ 2 - k, ?_⟩; rw [hk]; ring
      · refine ⟨2 * k ^ 2 + k, ?_⟩; rw [hk]; ring
    exact even_iff_two_dvd.mp hev
  by_cases hge4 : 4 ≤ ∑ i : Fin (n + 1), (z i) ^ 2
  · -- Case 1: `∑ z_i^2 ≥ 4`, direct Cauchy–Schwarz `(∑ z_i^2)² ≤ D(z,z) D(x,x) ≤ 2 d (∑ z_i^2) ‖u‖²`
    let zR : Fin (n + 1) → ℝ := fun i => (z i : ℝ)
    have hzx : S.dirichlet zR x = ∑ i : Fin (n + 1), (zR i) ^ 2 := by
      rw [S.dirichlet_poisson hB w zR]
      refine Finset.sum_congr rfl fun i _ => by dsimp [zR, z]; ring
    have hzz : S.dirichlet zR zR ≤ 2 * (d : ℝ) * ∑ i : Fin (n + 1), (zR i) ^ 2 := by
      have h1 : S.dirichlet zR zR ≤
          ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * (2 * ((zR p.1) ^ 2 + (zR p.2) ^ 2)) := by
        unfold dirichlet
        refine Finset.sum_le_sum fun p hp => ?_
        have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
        have hineq : (zR p.1 - zR p.2) ^ 2 ≤ 2 * ((zR p.1) ^ 2 + (zR p.2) ^ 2) := by
          nlinarith [sq_nonneg (zR p.1 + zR p.2)]
        have heq : S.conorm p.1 p.2 * (zR p.1 - zR p.2) * (zR p.1 - zR p.2) =
            S.conorm p.1 p.2 * (zR p.1 - zR p.2) ^ 2 := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hineq hnn
      have h2 : ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * (2 * ((zR p.1) ^ 2 + (zR p.2) ^ 2)) =
          2 * (d : ℝ) * ∑ i : Fin (n + 1), (zR i) ^ 2 := by
        let f : Fin (n + 1) → Fin (n + 1) → ℝ :=
          fun i j => if i = j then 0 else S.conorm i j * ((zR i) ^ 2 + (zR j) ^ 2)
        have hfup : ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * (2 * ((zR p.1) ^ 2 + (zR p.2) ^ 2)) =
            2 * ∑ p ∈ upperPairs (n + 1), f p.1 p.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
          simp only [f, hne, ↓reduceIte]; ring
        rw [hfup, two_mul_sum_upperPairs f
          (fun i j => by
            by_cases h : i = j
            · subst h; simp [f]
            · have h' : j ≠ i := Ne.symm h
              simp only [f, h, h', ↓reduceIte, S.conorm_symm]; ring)
          (fun i => by simp [f])]
        have hdeg : ∀ i : Fin (n + 1),
            ∑ j : Fin (n + 1), (if i = j then (0 : ℝ) else S.conorm i j) = (d : ℝ) := by
          intro i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          have her : ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else S.conorm i j) =
              ∑ j ∈ Finset.univ.erase i, S.conorm i j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [(Finset.ne_of_mem_erase hj).symm]
          rw [her, hreg.2 i]
        have hsplit : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j =
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (if i = j then (0 : ℝ) else S.conorm i j) * (zR i) ^ 2) +
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (if i = j then (0 : ℝ) else S.conorm i j) * (zR j) ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i = j <;> simp [f, h, mul_add]
        rw [hsplit]
        have hpart1 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (if i = j then (0 : ℝ) else S.conorm i j) * (zR i) ^ 2 =
            (d : ℝ) * ∑ i : Fin (n + 1), (zR i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, hdeg i]
        have hpart2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (if i = j then (0 : ℝ) else S.conorm i j) * (zR j) ^ 2 =
            (d : ℝ) * ∑ j : Fin (n + 1), (zR j) ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          have hsym : ∑ i : Fin (n + 1), (if i = j then (0 : ℝ) else S.conorm i j) =
              ∑ i : Fin (n + 1), (if j = i then (0 : ℝ) else S.conorm j i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h, S.conorm_symm]
          rw [hsym, hdeg j]
        rw [hpart1, hpart2]; ring
      linarith
    have hcs := S.dirichlet_sq_le zR x
    rw [hzx, hxx] at hcs
    have hsumR_ge4 : (4 : ℝ) ≤ ∑ i : Fin (n + 1), (zR i) ^ 2 := by
      have : (4 : ℤ) ≤ ∑ i : Fin (n + 1), (z i) ^ 2 := hge4
      dsimp only [zR]
      exact_mod_cast this
    have hsumR_pos : 0 < ∑ i : Fin (n + 1), (zR i) ^ 2 := by linarith
    have hprod : (∑ i : Fin (n + 1), (zR i) ^ 2) ^ 2 ≤
        (2 * (d : ℝ) * ∑ i : Fin (n + 1), (zR i) ^ 2) * sqNorm (latticePoint (dualBasis B) w) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hzz (sqNorm_nonneg _))
    rw [div_le_iff₀ hdpos]
    nlinarith
  · -- Case 2: `∑ z_i^2 = 2`, so `z = e_b - e_a` for a non-edge `{a, b}`; disjoint stars give `2/d`!
    have hsum2 : ∑ i : Fin (n + 1), (z i) ^ 2 = 2 := by
      rcases hsum_sq_even with ⟨k, hk⟩
      omega
    have hz_vals : ∀ i : Fin (n + 1), z i = -1 ∨ z i = 0 ∨ z i = 1 := by
      intro i
      by_contra h
      have hge4' : (4 : ℤ) ≤ (z i) ^ 2 := by
        have hcases : z i ≤ -2 ∨ 2 ≤ z i := by omega
        rcases hcases with hle | hge <;> nlinarith
      have hle : (z i) ^ 2 ≤ ∑ k : Fin (n + 1), (z k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      omega
    have hex_pos : ∃ b : Fin (n + 1), z b = 1 := by
      by_contra h
      push Not at h
      have hle0 : ∀ i : Fin (n + 1), z i ≤ 0 := by
        intro i
        rcases hz_vals i with h1 | h1 | h1
        · omega
        · omega
        · exact absurd h1 (h i)
      have h0 : ∀ i : Fin (n + 1), z i = 0 := by
        intro i
        by_contra hne0
        have hlt : z i < 0 := lt_of_le_of_ne (hle0 i) hne0
        have hsum_neg : ∑ k : Fin (n + 1), z k < 0 := by
          have := Finset.sum_lt_sum (s := Finset.univ) (f := z) (g := fun _ => (0 : ℤ))
            (fun k _ => hle0 k) ⟨i, Finset.mem_univ i, hlt⟩
          simpa using this
        omega
      exact hz_ne (funext h0)
    obtain ⟨b, hb⟩ := hex_pos
    have hex_neg : ∃ a : Fin (n + 1), z a = -1 := by
      by_contra h
      push Not at h
      have hge0 : ∀ i : Fin (n + 1), 0 ≤ z i := by
        intro i
        rcases hz_vals i with h1 | h1 | h1
        · exact absurd h1 (h i)
        · omega
        · omega
      have hsum_pos : 0 < ∑ k : Fin (n + 1), z k := by
        have := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ => (0 : ℤ)) (g := z)
          (fun k _ => hge0 k) ⟨b, Finset.mem_univ b, by omega⟩
        simpa using this
      omega
    obtain ⟨a, ha⟩ := hex_neg
    have hab : a ≠ b := by intro h; subst h; omega
    have hother : ∀ k : Fin (n + 1), k ≠ a → k ≠ b → z k = 0 := by
      intro k hka hkb
      have hsum3 : (z a) ^ 2 + (z b) ^ 2 + (z k) ^ 2 ≤ ∑ i : Fin (n + 1), (z i) ^ 2 := by
        let T : Finset (Fin (n + 1)) := {a, b, k}
        have hT : ∑ i ∈ T, (z i) ^ 2 ≤ ∑ i : Fin (n + 1), (z i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
        have hTval : ∑ i ∈ T, (z i) ^ 2 = (z a) ^ 2 + (z b) ^ 2 + (z k) ^ 2 := by
          dsimp [T]
          rw [Finset.sum_insert (by simp [hab, hka.symm]),
            Finset.sum_insert (by simp [hkb.symm]), Finset.sum_singleton]
          ring
        linarith
      rw [ha, hb, hsum2] at hsum3
      nlinarith
    have hw_eq : w = redIncInt a b := by
      funext r
      have hzr : z r.succ = w r := rfl
      rw [← hzr]
      unfold redIncInt
      by_cases hrb : b = r.succ
      · have hra : a ≠ r.succ := fun h => hab (h.trans hrb.symm)
        simp only [hrb, hra, ↓reduceIte]
        rw [← hrb, hb]
        norm_num
      · by_cases hra : a = r.succ
        · simp only [hrb, hra, ↓reduceIte]
          rw [← hra, ha]
          norm_num
        · have h0 := hother r.succ (Ne.symm hra) (Ne.symm hrb)
          simp [hrb, hra, h0]
    have hnot_adj : ¬ S.supportGraph.Adj a b := fun hadj => hnonedge a b hadj hw_eq
    have hdeg_card : ∀ u : Fin (n + 1),
        (Finset.univ.filter (fun v => S.supportGraph.Adj u v)).card = d := fun u => by
      simpa using S.degree_of_isUnitRegular hreg u
    -- Disjoint stars around `a` and `b`!
    have hstar_lb : ∀ u : Fin (n + 1), |z u| = 1 →
        (1 : ℝ) / (d : ℝ) ≤
          ∑ v ∈ Finset.univ.filter (fun v => S.supportGraph.Adj u v), (x u - x v) ^ 2 := by
      intro u hu
      let eu : Fin (n + 1) → ℝ := Pi.single u (1 : ℝ)
      have hdir_single : S.dirichlet eu x = (z u : ℝ) := by
        rw [S.dirichlet_poisson hB w eu]
        rw [Finset.sum_eq_single u]
        · simp [eu, z]
        · intro i _ hiu; simp [eu, Pi.single_eq_of_ne hiu]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hdir_star : S.dirichlet eu x =
          ∑ v ∈ Finset.univ.filter (fun v => S.supportGraph.Adj u v), (x u - x v) := by
        have h2 := two_mul_sum_upperPairs
          (fun i j => if i = j then (0 : ℝ) else S.conorm i j * (eu i - eu j) * (x i - x j))
          (fun i j => by
            by_cases h : i = j
            · subst h; simp
            · have h' : j ≠ i := Ne.symm h
              simp only [h, h', ↓reduceIte, S.conorm_symm]; ring)
          (fun i => by simp)
        have hup : S.dirichlet eu x =
            ∑ p ∈ upperPairs (n + 1),
              if p.1 = p.2 then (0 : ℝ) else
                S.conorm p.1 p.2 * (eu p.1 - eu p.2) * (x p.1 - x p.2) := by
          unfold dirichlet
          refine Finset.sum_congr rfl fun p hp => ?_
          simp [ne_of_lt (mem_upperPairs.mp hp)]
        have hfull : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
            (if i = j then (0 : ℝ) else S.conorm i j * (eu i - eu j) * (x i - x j)) =
            2 * ∑ v ∈ Finset.univ.filter (fun v => S.supportGraph.Adj u v), (x u - x v) := by
          have hsplit : ∀ i j : Fin (n + 1),
              (if i = j then (0 : ℝ) else S.conorm i j * (eu i - eu j) * (x i - x j)) =
              (if i = j then (0 : ℝ) else S.conorm i j * eu i * (x i - x j)) +
              (if i = j then (0 : ℝ) else S.conorm i j * eu j * (x j - x i)) := by
            intro i j; by_cases h : i = j <;> simp [h]; ring
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hA : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (if i = j then (0 : ℝ) else S.conorm i j * eu i * (x i - x j)) =
              ∑ v ∈ Finset.univ.filter (fun v => S.supportGraph.Adj u v), (x u - x v) := by
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases huv : u = v
              · subst huv; simp [supportGraph]
              · rcases hreg.1 u v huv with h0 | h1
                · have hnot : ¬ S.supportGraph.Adj u v := by simp [supportGraph, h0]
                  simp [eu, huv, h0, hnot]
                · have hadj : S.supportGraph.Adj u v := ⟨huv, by linarith⟩
                  simp [eu, huv, h1, hadj]
            · intro i _ hiu
              exact Finset.sum_eq_zero fun j _ => by
                by_cases h : i = j <;> simp [eu, h, Pi.single_eq_of_ne hiu]
            · intro h; exact absurd (Finset.mem_univ u) h
          have hB' : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
              (if i = j then (0 : ℝ) else S.conorm i j * eu j * (x j - x i)) =
              ∑ v ∈ Finset.univ.filter (fun v => S.supportGraph.Adj u v), (x u - x v) := by
            rw [Finset.sum_comm, Finset.sum_eq_single u]
            · rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hvu : v = u
              · subst hvu; simp [supportGraph]
              · have huv : u ≠ v := Ne.symm hvu
                rcases hreg.1 u v huv with h0 | h1
                · have hnot : ¬ S.supportGraph.Adj u v := by simp [supportGraph, h0]
                  simp [eu, hvu, S.conorm_symm v u, h0, hnot]
                · have hadj : S.supportGraph.Adj u v := ⟨huv, by linarith⟩
                  simp [eu, hvu, S.conorm_symm v u, h1, hadj]
            · intro j _ hju
              exact Finset.sum_eq_zero fun i _ => by
                by_cases h : i = j <;> simp [eu, h, Pi.single_eq_of_ne hju]
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [hA, hB']; ring
        linarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ.filter (fun v => S.supportGraph.Adj u v))
        (fun _ => (1 : ℝ)) (fun v => x u - x v)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hdeg_card u] at hcs
      rw [← hdir_star, hdir_single] at hcs
      have hzu2 : ((z u : ℝ)) ^ 2 = 1 := by
        have : (z u) ^ 2 = 1 := by
          rw [← sq_abs, hu]; norm_num
        exact_mod_cast this
      rw [hzu2] at hcs
      rw [div_le_iff₀ hdpos]
      linarith
    have ha_star := hstar_lb a (by rw [ha]; norm_num)
    have hb_star := hstar_lb b (by rw [hb]; norm_num)
    -- Map star edges into two disjoint subsets of `upperPairs (n + 1)`
    let Ea : Finset (Fin (n + 1) × Fin (n + 1)) :=
      (Finset.univ.filter (fun v => S.supportGraph.Adj a v)).image
        (fun v => if a < v then (a, v) else (v, a))
    let Eb : Finset (Fin (n + 1) × Fin (n + 1)) :=
      (Finset.univ.filter (fun v => S.supportGraph.Adj b v)).image
        (fun v => if b < v then (b, v) else (v, b))
    have hEa_sub : Ea ⊆ upperPairs (n + 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      have hadj : S.supportGraph.Adj a v := (Finset.mem_filter.mp hv).2
      rw [mem_upperPairs]
      rcases lt_or_gt_of_ne hadj.1 with hlt | hgt
      · simp [hlt]
      · simp [not_lt.mpr (le_of_lt hgt), hgt]
    have hEb_sub : Eb ⊆ upperPairs (n + 1) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      have hadj : S.supportGraph.Adj b v := (Finset.mem_filter.mp hv).2
      rw [mem_upperPairs]
      rcases lt_or_gt_of_ne hadj.1 with hlt | hgt
      · simp [hlt]
      · simp [not_lt.mpr (le_of_lt hgt), hgt]
    have hdisj : Disjoint Ea Eb := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      rcases Finset.mem_image.mp hpa with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hpb with ⟨u, hu, heq⟩
      have hav : S.supportGraph.Adj a v := (Finset.mem_filter.mp hv).2
      have hbu : S.supportGraph.Adj b u := (Finset.mem_filter.mp hu).2
      split_ifs at heq with c1 c2 c2
      · exact hab (congr_arg Prod.fst heq).symm
      · have hvb : v = b := (congr_arg Prod.fst heq).symm
        exact hnot_adj (hvb ▸ hav)
      · have hvb : v = b := (congr_arg Prod.snd heq).symm
        exact hnot_adj (hvb ▸ hav)
      · exact hab (congr_arg Prod.snd heq).symm
    have hsum_star : ∀ (u : Fin (n + 1)) (Eu : Finset (Fin (n + 1) × Fin (n + 1))),
        Eu = (Finset.univ.filter (fun v => S.supportGraph.Adj u v)).image
          (fun v => if u < v then (u, v) else (v, u)) →
        ∑ p ∈ Eu, S.conorm p.1 p.2 * (x p.1 - x p.2) * (x p.1 - x p.2) =
          ∑ v ∈ Finset.univ.filter (fun v => S.supportGraph.Adj u v), (x u - x v) ^ 2 := by
      intro u Eu hEu
      rw [hEu, Finset.sum_image]
      · refine Finset.sum_congr rfl fun v hv => ?_
        have huv : S.supportGraph.Adj u v := (Finset.mem_filter.mp hv).2
        have hc1 : S.conorm u v = 1 := by
          rcases hreg.1 u v huv.1 with h0 | h1
          · linarith [huv.2]
          · exact h1
        split_ifs
        · rw [hc1]; ring
        · rw [S.conorm_symm v u, hc1]; ring
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 : u ≠ v₁ := (Finset.mem_filter.mp hv₁).2.1
        have h2 : u ≠ v₂ := (Finset.mem_filter.mp hv₂).2.1
        dsimp only at heq
        split_ifs at heq with c1 c2 c2
        · exact congr_arg Prod.snd heq
        · exact absurd (congr_arg Prod.fst heq) h2
        · exact absurd (congr_arg Prod.fst heq).symm h1
        · exact congr_arg Prod.fst heq
    have hle_dir : ∑ p ∈ Ea ∪ Eb, S.conorm p.1 p.2 * (x p.1 - x p.2) * (x p.1 - x p.2) ≤
        S.dirichlet x x := by
      unfold dirichlet
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hEa_sub hEb_sub) ?_
      intro p hp _
      have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
      have hsq : S.conorm p.1 p.2 * (x p.1 - x p.2) * (x p.1 - x p.2) =
          S.conorm p.1 p.2 * (x p.1 - x p.2) ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg hnn (sq_nonneg _)
    rw [Finset.sum_union hdisj, hsum_star a Ea rfl, hsum_star b Eb rfl, hxx] at hle_dir
    have h2d : (2 : ℝ) / (d : ℝ) = 1 / (d : ℝ) + 1 / (d : ℝ) := by ring
    linarith

/-- For every unit-weighted `d`-regular obtuse superbase (`n ≥ 1`, `d ≥ 1`), the shortest
nonzero dual vector is always an edge vector `u_{ab}` (`a ~ b`), so
`λ₁(Λ^*)² = min_{e ∈ E(H)} R_eff(e)`. -/
theorem regular_dualLambda1Sq_attained_on_edge (hn : 0 < n) (hB : IsUnit B.det)
    {d : ℕ} (hd : 0 < d) (hreg : S.IsUnitRegular d) :
    ∃ a b : Fin (n + 1), S.supportGraph.Adj a b ∧ effRes B a b = lambda1Sq (dualBasis B) := by
  have hBdual : IsUnit (dualBasis B).det := isUnit_det_dualBasis hB
  obtain ⟨w, hw, hwEq⟩ := exists_shortest_nonzero hn hBdual
  by_contra hnot
  push Not at hnot
  have hnonedge : ∀ a b : Fin (n + 1), S.supportGraph.Adj a b → w ≠ redIncInt a b := by
    intro a b hadj hweq
    apply hnot a b hadj
    unfold effRes dualEdgeVec
    rw [← hweq, hwEq]
  have hge := S.regular_nonedge_dual_norm_ge hB hd hreg w hw hnonedge
  have hle := S.dualLambda1Sq_le_div_totalConorm hn hB
  rw [S.totalConorm_of_isUnitRegular hreg] at hle
  rw [hwEq] at hge
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hstrict : (n : ℝ) / (((n : ℝ) + 1) * (d : ℝ) / 2) < 2 / (d : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hdpos]
    nlinarith
  linarith

/-- **Upgrade 1 Main Theorem (Regular Bipartite Equi-Resistant Extremality):**
Every unit-weighted `d`-regular (`d ≥ 1`), bipartite, equi-resistant obtuse superbase
(including ALL edge-transitive regular bipartite graphs) achieves exact Banaszczyk equality:
`μ(Λ)² λ₁(Λ^*)² = n / 4` (i.e. `μ(Λ) λ₁(Λ^*) = √n / 2`). -/
theorem regular_bipartite_equiresistant_extremal (hn : 0 < n) (hB : IsUnit B.det)
    {d : ℕ} (hd : 0 < d) (hreg : S.IsUnitRegular d)
    (hbip : ∃ c : Fin (n + 1) → Bool, ∀ i j : Fin (n + 1), 0 < S.conorm i j → c i ≠ c j)
    (hequi : ∀ a b c e : Fin (n + 1),
      S.supportGraph.Adj a b → S.supportGraph.Adj c e → effRes B a b = effRes B c e) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) = (n : ℝ) / 4 := by
  obtain ⟨a0, b0, h0adj, h0eq⟩ := S.regular_dualLambda1Sq_attained_on_edge hn hB hd hreg
  have hSpos : 0 < S.totalConorm := S.totalConorm_pos hn hB
  -- Since all edge resistances are equal to `λ₁(Λ^*)²`, Foster–Trace gives `λ₁(Λ^*)² = n / S`!
  have hlam : lambda1Sq (dualBasis B) = (n : ℝ) / S.totalConorm := by
    have hf := S.foster_trace_identity hB
    have hconst : ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * effRes B p.1 p.2 =
        S.totalConorm * lambda1Sq (dualBasis B) := by
      unfold totalConorm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      rcases hreg.1 p.1 p.2 hne with h0 | h1
      · simp [h0]
      · have hadj : S.supportGraph.Adj p.1 p.2 := ⟨hne, by linarith⟩
        rw [hequi p.1 p.2 a0 b0 hadj h0adj, h0eq]
    rw [hconst] at hf
    exact eq_div_of_mul_eq (ne_of_gt hSpos) (by linarith)
  rw [S.voronoiFirstKind_transference_eq_iff hn hB]
  refine ⟨hbip, fun i j hpos => ?_⟩
  have hne : i ≠ j := by
    rintro rfl
    unfold conorm at hpos
    rw [dot_self_eq_sqNorm] at hpos
    linarith [sqNorm_nonneg (S.v i)]
  have hadj : S.supportGraph.Adj i j := ⟨hne, hpos⟩
  have heq : effRes B i j = lambda1Sq (dualBasis B) := (hequi i j a0 b0 hadj h0adj).trans h0eq
  exact ⟨heq, heq.trans hlam⟩

/-- Corollary for edge-transitive unit-weighted `d`-regular bipartite graphs:
if `Aut(H)` acts transitively on edges, then `μ(Λ)² λ₁(Λ^*)² = n / 4`. -/
theorem edgeTransitive_regular_bipartite_extremal (hn : 0 < n) (hB : IsUnit B.det)
    {d : ℕ} (hd : 0 < d) (hreg : S.IsUnitRegular d)
    (hbip : ∃ c : Fin (n + 1) → Bool, ∀ i j : Fin (n + 1), 0 < S.conorm i j → c i ≠ c j)
    (htrans : ∀ a b c e : Fin (n + 1),
      S.supportGraph.Adj a b → S.supportGraph.Adj c e →
        ∃ σ : Equiv.Perm (Fin (n + 1)),
          (∀ i j, S.conorm (σ i) (σ j) = S.conorm i j) ∧
          ((σ a = c ∧ σ b = e) ∨ (σ a = e ∧ σ b = c))) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) = (n : ℝ) / 4 := by
  refine S.regular_bipartite_equiresistant_extremal hn hB hd hreg hbip ?_
  intro a b c e hab hce
  obtain ⟨σ, hσ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := htrans a b c e hab hce
  · exact (S.effRes_of_automorphism hB σ hσ a b).symm
  · rw [effRes_symm B (σ b) (σ a)]
    exact (S.effRes_of_automorphism hB σ hσ a b).symm

end ObtuseSuperbase

end BanaszczykTransference
