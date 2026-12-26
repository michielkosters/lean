module

public import BanaszczykTransference.Selling3D

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### 1. General Rank-1 Foster–Trace Theorem -/

/-- General rank-1 Foster–Trace identity: if `Bᵀ B = ∑ r, w_r (b_r b_rᵀ)` with `B` invertible,
then `∑ r, w_r ‖B^* b_r‖² = n`. -/
theorem rankOne_trace_identity {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    {ι : Type*} [Fintype ι] (b : ι → (Fin n → ℤ)) (w : ι → ℝ)
    (hgram : gram B = ∑ r : ι, w r • Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ))) :
    ∑ r : ι, w r * sqNorm (latticePoint (dualBasis B) (b r)) = (n : ℝ) := by
  have hG : IsUnit (gram B).det := isUnit_det_gram hB
  symm
  calc (n : ℝ)
      = Matrix.trace ((gram B)⁻¹ * gram B) := by
          rw [Matrix.nonsing_inv_mul (gram B) hG]
          simp [Matrix.trace]
    _ = Matrix.trace ((gram B)⁻¹ * ∑ r : ι,
          w r • Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ))) := by
          congr 2
    _ = ∑ r : ι, Matrix.trace ((gram B)⁻¹ *
          (w r • Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ)))) := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
    _ = ∑ r : ι, w r * sqNorm (latticePoint (dualBasis B) (b r)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_vecMulVec]
          congr 1
          unfold latticePoint intCastVec
          rw [sqNorm_mulVec_eq_dot_gram, gram_dualBasis hB]

/-- **General Rank-1 Foster–Trace Theorem:**
If `G = Bᵀ B = ∑_r w_r (b_r b_rᵀ)` with nonzero integer ray vectors `b_r ∈ ℤ^n \ {0}` and
nonnegative weights `w_r ≥ 0`, then `S = ∑_r w_r > 0` and `λ₁(Λ^*)² ≤ n / S`. -/
theorem rankOne_dualLambda1Sq_le {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) {ι : Type*} [Fintype ι]
    (b : ι → (Fin n → ℤ)) (hb : ∀ r, b r ≠ 0)
    (w : ι → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hgram : gram B = ∑ r : ι, w r • Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ))) :
    0 < (∑ r : ι, w r) ∧ lambda1Sq (dualBasis B) ≤ (n : ℝ) / (∑ r : ι, w r) := by
  have htr : ∑ r : ι, w r * sqNorm (latticePoint (dualBasis B) (b r)) = (n : ℝ) :=
    rankOne_trace_identity hB b w hgram
  have hSnn : 0 ≤ ∑ r : ι, w r := Finset.sum_nonneg fun r _ => hw r
  have hSpos : 0 < ∑ r : ι, w r := by
    refine lt_of_le_of_ne hSnn (Ne.symm ?_)
    intro h0
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hw r)).mp h0
    have htr0 : ∑ r : ι, w r * sqNorm (latticePoint (dualBasis B) (b r)) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hall0 r hr, zero_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith
  refine ⟨hSpos, ?_⟩
  rw [le_div_iff₀ hSpos]
  calc lambda1Sq (dualBasis B) * ∑ r : ι, w r
      = ∑ r : ι, w r * lambda1Sq (dualBasis B) := by
          rw [mul_comm, Finset.sum_mul]
    _ ≤ ∑ r : ι, w r * sqNorm (latticePoint (dualBasis B) (b r)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          exact mul_le_mul_of_nonneg_left (lambda1Sq_le (dualBasis B) (hb r)) (hw r)
    _ = (n : ℝ) := htr

/-! ### 2. All-Dimension `V(D_n)` Cone and Two-Coset Randomized Rounding -/

/-- Membership in the dual checkerboard lattice `D_n^* = ℤ^n ∪ (ℤ + 1/2)^n`. -/
def IsInDnDual {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∀ i, ∃ k : ℤ, w i = (k : ℝ)) ∨ (∀ i, ∃ k : ℤ, w i = (k : ℝ) + 1 / 2)

/-- Membership in the `D_n` Voronoi cone `V(D_n)` (up to `GL_n(ℤ)`): there exist an invertible
linear map `M` with `M(ℤ^n) = D_n^*` and nonnegative weights `pPlus, pMinus` such that
`‖B x‖² = ∑_{i < j} (pPlus i j (y_i + y_j)² + pMinus i j (y_i - y_j)²)` for `y = M x`. -/
def IsInDnCone {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (M : Matrix (Fin n) (Fin n) ℝ) (pPlus pMinus : Fin n → Fin n → ℝ),
    IsUnit M.det ∧
    (∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j) ∧
    (∀ z : Fin n → ℤ, IsInDnDual (M.mulVec (intCastVec z))) ∧
    (∀ w : Fin n → ℝ, IsInDnDual w → ∃ z : Fin n → ℤ, M.mulVec (intCastVec z) = w) ∧
    ∀ x : Fin n → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs n,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2)

/-- `IsInDnCone` is invariant under unimodular right-multiplication `B ↦ B U`. -/
lemma IsInDnCone.of_mul_unimodular {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (hD : IsInDnCone (B * U.map (Int.cast : ℤ → ℝ))) :
    IsInDnCone B := by
  rcases hD with ⟨M, pPlus, pMinus, hM, hnn, hMem, hSurj, hQuad⟩
  have hUinv : IsUnit U⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hU.ringInverse
  let M' : Matrix (Fin n) (Fin n) ℝ := M * U⁻¹.map (Int.cast : ℤ → ℝ)
  have hUUinv : U.map (Int.cast : ℤ → ℝ) * U⁻¹.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, Matrix.mul_nonsing_inv U hU, map_intCast_one]
  refine ⟨M', pPlus, pMinus, ?_, hnn, ?_, ?_, ?_⟩
  · dsimp [M']
    rw [Matrix.det_mul]
    exact hM.mul (isUnit_det_map_intCast hUinv)
  · intro z
    have hmul : M'.mulVec (intCastVec z) = M.mulVec (intCastVec (U⁻¹.mulVec z)) := by
      dsimp [M']
      rw [← Matrix.mulVec_mulVec, mulVec_intCastVec_map]
    rw [hmul]
    exact hMem (U⁻¹.mulVec z)
  · intro w hw
    obtain ⟨z, hz⟩ := hSurj w hw
    refine ⟨U.mulVec z, ?_⟩
    dsimp [M']
    rw [← Matrix.mulVec_mulVec, mulVec_intCastVec_map, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec, hz]
  · intro x
    let x' : Fin n → ℝ := (U⁻¹.map (Int.cast : ℤ → ℝ)).mulVec x
    have hBx : B.mulVec x = (B * U.map (Int.cast : ℤ → ℝ)).mulVec x' := by
      dsimp [x']
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hUUinv, Matrix.mul_one]
    have hMx : M'.mulVec x = M.mulVec x' := by
      dsimp [M', x']
      rw [Matrix.mulVec_mulVec]
    rw [hBx, hMx]
    exact hQuad x'

/-- Product-Bernoulli weight on `Fin n → Bool`. -/
def boolProdWt {n : ℕ} (p : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if s i then p i else 1 - p i

lemma boolProdWt_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (s : Fin n → Bool) : 0 ≤ boolProdWt p s := by
  unfold boolProdWt
  refine Finset.prod_nonneg fun i _ => ?_
  cases hs : s i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hp i).2]
  · simp only [↓reduceIte]; exact (hp i).1

lemma sum_boolProdWt {n : ℕ} (p : Fin n → ℝ) :
    ∑ s : Fin n → Bool, boolProdWt p s = 1 := by
  unfold boolProdWt
  have h := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b then p i else 1 - p i)).symm
  rw [h]
  refine Finset.prod_eq_one fun i _ => ?_
  simp

lemma sum_boolProdWt_mul_single {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (g : Bool → ℝ) :
    ∑ s : Fin n → Bool, boolProdWt p s * g (s i) =
      p i * g true + (1 - p i) * g false := by
  let F : Fin n → Bool → ℝ :=
    fun k b => (if b then p k else 1 - p k) * (if k = i then g b else 1)
  have hterm : ∀ s : Fin n → Bool, boolProdWt p s * g (s i) = ∏ k : Fin n, F k (s k) := by
    intro s
    unfold boolProdWt
    dsimp [F]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  rw [(Fintype.prod_sum F).symm, Finset.prod_eq_single i]
  · simp [F]
  · intro k _ hki
    simp [F, hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma sum_boolProdWt_mul_pair {n : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (g1 g2 : Bool → ℝ) :
    ∑ s : Fin n → Bool, boolProdWt p s * (g1 (s i) * g2 (s j)) =
      (p i * g1 true + (1 - p i) * g1 false) * (p j * g2 true + (1 - p j) * g2 false) := by
  let F : Fin n → Bool → ℝ :=
    fun k b =>
      (if b then p k else 1 - p k) *
      (if k = i then g1 b else if k = j then g2 b else 1)
  have hterm : ∀ s : Fin n → Bool,
      boolProdWt p s * (g1 (s i) * g2 (s j)) = ∏ k : Fin n, F k (s k) := by
    intro s
    unfold boolProdWt
    dsimp [F]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp [hij.symm]
    · intro k hk hkj
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [hki, hkj]
    · intro hj
      exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj
  simp_rw [hterm]
  rw [(Fintype.prod_sum F).symm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi_val : ∑ b : Bool, F i b = p i * g1 true + (1 - p i) * g1 false := by
    simp [F]
  rw [hi_val]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp [F, hij.symm]
  · intro k hk hkj
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp [F, hki, hkj]
  · intro hj
    exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj

/-- Bernoulli parameter `a_i = max(0, 2 u_i - 1/2)` for coset `ℤ^n`. -/
noncomputable def dnParamA {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  max 0 (2 * u i - 1 / 2)

/-- Bernoulli parameter `b_i = min(1, 2 u_i + 1/2)` for coset `(ℤ + 1/2)^n`. -/
noncomputable def dnParamB {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  min 1 (2 * u i + 1 / 2)

/-- Tent function `Δ_i = min(2 u_i, 1 - 2 u_i)`. -/
def dnDelta {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  min (2 * u i) (1 - 2 * u i)

/-- Rounding point in coset `ℤ^n` for bitstring `s : Fin n → Bool`. -/
def dnCoset0 {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then 1 else 0

/-- Rounding point in coset `(ℤ + 1/2)^n` for bitstring `s : Fin n → Bool`. -/
noncomputable def dnCoset1 {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then 1 / 2 else -(1 / 2)

lemma dnParamA_mem_Icc {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 / 2) (i : Fin n) :
    0 ≤ dnParamA u i ∧ dnParamA u i ≤ 1 := by
  have ⟨h0, h1⟩ := hu i
  unfold dnParamA
  refine ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩

lemma dnParamB_mem_Icc {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 / 2) (i : Fin n) :
    0 ≤ dnParamB u i ∧ dnParamB u i ≤ 1 := by
  have ⟨h0, h1⟩ := hu i
  unfold dnParamB
  refine ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩

private lemma dn_single_moments (x : ℝ) :
    let a := max 0 (2 * x - 1 / 2)
    let b := min 1 (2 * x + 1 / 2)
    let d := min (2 * x) (1 - 2 * x)
    (a * (x - 1) + (1 - a) * x = d / 2) ∧
    (b * (x - 1 / 2) + (1 - b) * (x + 1 / 2) = -d / 2) ∧
    ((1 : ℝ) / 2 * (a * (x - 1) ^ 2 + (1 - a) * x ^ 2) +
     (1 : ℝ) / 2 * (b * (x - 1 / 2) ^ 2 + (1 - b) * (x + 1 / 2) ^ 2) =
      1 / 8 - d ^ 2 / 4) := by
  dsimp only
  by_cases hx : x ≤ 1 / 4
  · have ha : max 0 (2 * x - 1 / 2) = 0 := max_eq_left (by linarith)
    have hb : min 1 (2 * x + 1 / 2) = 2 * x + 1 / 2 := min_eq_right (by linarith)
    have hd : min (2 * x) (1 - 2 * x) = 2 * x := min_eq_left (by linarith)
    rw [ha, hb, hd]
    refine ⟨by ring, by ring, by ring⟩
  · have ha : max 0 (2 * x - 1 / 2) = 2 * x - 1 / 2 := max_eq_right (by linarith)
    have hb : min 1 (2 * x + 1 / 2) = 1 := min_eq_left (by linarith)
    have hd : min (2 * x) (1 - 2 * x) = 1 - 2 * x := min_eq_right (by linarith)
    rw [ha, hb, hd]
    refine ⟨by ring, by ring, by ring⟩

/-- **Two-Coset Variance Identity:**
For every `u ∈ [0, 1/2]^n` and distinct indices `i ≠ j`, the two-coset randomized rounding
in `D_n^* = ℤ^n ∪ (ℤ + 1/2)^n` satisfies exact variance identities:
- `E[((u_i - W_i) + (u_j - W_j))²] = 1/4 - (1/4)(Δ_i - Δ_j)² ≤ 1/4`,
- `E[((u_i - W_i) - (u_j - W_j))²] = 1/4 - (1/4)(Δ_i + Δ_j)² ≤ 1/4`. -/
theorem twoCoset_variance_identity {n : ℕ} (u : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    ((1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
        ((u i - dnCoset0 s i) + (u j - dnCoset0 s j)) ^ 2 +
     (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
        ((u i - dnCoset1 s i) + (u j - dnCoset1 s j)) ^ 2 =
      1 / 4 - (1 / 4) * (dnDelta u i - dnDelta u j) ^ 2) ∧
    ((1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
        ((u i - dnCoset0 s i) - (u j - dnCoset0 s j)) ^ 2 +
     (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
        ((u i - dnCoset1 s i) - (u j - dnCoset1 s j)) ^ 2 =
      1 / 4 - (1 / 4) * (dnDelta u i + dnDelta u j) ^ 2) := by
  have hmi := dn_single_moments (u i)
  have hmj := dn_single_moments (u j)
  let f0 : Fin n → Bool → ℝ := fun k b => u k - if b then 1 else 0
  let f1 : Fin n → Bool → ℝ := fun k b => u k - if b then 1 / 2 else -(1 / 2)
  have hsq_expand : ∀ (p : Fin n → ℝ) (f : Fin n → Bool → ℝ) (sgn : ℝ),
      ∑ s : Fin n → Bool, boolProdWt p s * (f i (s i) + sgn * f j (s j)) ^ 2 =
        (p i * (f i true) ^ 2 + (1 - p i) * (f i false) ^ 2) +
        sgn ^ 2 * (p j * (f j true) ^ 2 + (1 - p j) * (f j false) ^ 2) +
        2 * sgn * ((p i * f i true + (1 - p i) * f i false) *
                   (p j * f j true + (1 - p j) * f j false)) := by
    intro p f sgn
    have hsplit : ∀ s : Fin n → Bool,
        boolProdWt p s * (f i (s i) + sgn * f j (s j)) ^ 2 =
          boolProdWt p s * (f i (s i)) ^ 2 +
          sgn ^ 2 * (boolProdWt p s * (f j (s j)) ^ 2) +
          2 * sgn * (boolProdWt p s * (f i (s i) * f j (s j))) := fun s => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_boolProdWt_mul_single p i (fun b => (f i b) ^ 2),
      sum_boolProdWt_mul_single p j (fun b => (f j b) ^ 2),
      sum_boolProdWt_mul_pair p hij (f i) (f j)]
  have h0_plus := hsq_expand (dnParamA u) f0 1
  have h1_plus := hsq_expand (dnParamB u) f1 1
  have h0_minus := hsq_expand (dnParamA u) f0 (-1)
  have h1_minus := hsq_expand (dnParamB u) f1 (-1)
  have hconv0p : (∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
      ((u i - dnCoset0 s i) + (u j - dnCoset0 s j)) ^ 2) =
      ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * (f0 i (s i) + 1 * f0 j (s j)) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => by simp [f0, dnCoset0]
  have hconv1p : (∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
      ((u i - dnCoset1 s i) + (u j - dnCoset1 s j)) ^ 2) =
      ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * (f1 i (s i) + 1 * f1 j (s j)) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => by simp [f1, dnCoset1]
  have hconv0m : (∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
      ((u i - dnCoset0 s i) - (u j - dnCoset0 s j)) ^ 2) =
      ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * (f0 i (s i) + (-1) * f0 j (s j)) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => by simp [f0, dnCoset0, sub_eq_add_neg]
  have hconv1m : (∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
      ((u i - dnCoset1 s i) - (u j - dnCoset1 s j)) ^ 2) =
      ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * (f1 i (s i) + (-1) * f1 j (s j)) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ => by simp [f1, dnCoset1, sub_eq_add_neg]
  simp only [f0, f1, ↓reduceIte, Bool.false_eq_true, sub_zero, sub_neg_eq_add] at h0_plus h1_plus h0_minus h1_minus
  unfold dnParamA dnParamB dnDelta at *
  constructor
  · rw [hconv0p, hconv1p, h0_plus, h1_plus]
    have hmi1 := hmi.1; have hmi2 := hmi.2.1; have hmi3 := hmi.2.2
    have hmj1 := hmj.1; have hmj2 := hmj.2.1; have hmj3 := hmj.2.2
    rw [hmi1, hmj1, hmi2, hmj2]
    linarith
  · rw [hconv0m, hconv1m, h0_minus, h1_minus]
    have hmi1 := hmi.1; have hmi2 := hmi.2.1; have hmi3 := hmi.2.2
    have hmj1 := hmj.1; have hmj2 := hmj.2.1; have hmj3 := hmj.2.2
    rw [hmi1, hmj1, hmi2, hmj2]
    linarith

/-- Covering radius bound in the `D_n` cone: `μ(Λ)² ≤ S / 4` where `S = ∑_{i < j} (pPlus + pMinus)`. -/
theorem DnCone_coveringRadiusSq_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    {M : Matrix (Fin n) (Fin n) ℝ} {pPlus pMinus : Fin n → Fin n → ℝ}
    (hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j)
    (hSurj : ∀ w : Fin n → ℝ, IsInDnDual w → ∃ z : Fin n → ℤ, M.mulVec (intCastVec z) = w)
    (hQuad : ∀ x : Fin n → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs n,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2)) :
    coveringRadiusSq B ≤
      (∑ p ∈ upperPairs n, (pPlus p.1 p.2 + pMinus p.1 p.2)) / 4 := by
  rw [coveringRadiusSq_le_iff hB]
  intro t
  let x : Fin n → ℝ := B⁻¹.mulVec t
  have hBx : B.mulVec x = t := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  let y : Fin n → ℝ := M.mulVec x
  let k : Fin n → ℤ := fun i => ⌊y i + 1 / 2⌋
  let e : Fin n → ℝ := fun i => y i - (k i : ℝ)
  let σ : Fin n → ℝ := fun i => if 0 ≤ e i then 1 else -1
  let u : Fin n → ℝ := fun i => |e i|
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 / 2 := by
    intro i
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    have hlo : (k i : ℝ) ≤ y i + 1 / 2 := Int.floor_le (y i + 1 / 2)
    have hhi : y i + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one (y i + 1 / 2)
    dsimp [e]
    constructor <;> linarith
  have he_eq : ∀ i, e i = σ i * u i := by
    intro i
    dsimp [σ, u]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h
      rw [abs_of_neg h]; ring
  have hσ_sq : ∀ i, σ i * σ i = 1 := by
    intro i; dsimp [σ]; split_ifs <;> norm_num
  have hW_mem : ∀ W' : Fin n → ℝ, IsInDnDual W' →
      IsInDnDual (fun i => (k i : ℝ) + σ i * W' i) := by
    intro W' hW'
    rcases hW' with hInt | hHalf
    · left
      intro i
      obtain ⟨m, hm⟩ := hInt i
      dsimp [σ]
      split_ifs
      · refine ⟨k i + m, ?_⟩; rw [hm]; push_cast; ring
      · refine ⟨k i - m, ?_⟩; rw [hm]; push_cast; ring
    · right
      intro i
      obtain ⟨m, hm⟩ := hHalf i
      dsimp [σ]
      split_ifs
      · refine ⟨k i + m, ?_⟩; rw [hm]; push_cast; ring
      · refine ⟨k i - m - 1, ?_⟩; rw [hm]; push_cast; ring
  have hC0_mem : ∀ s : Fin n → Bool, IsInDnDual (dnCoset0 s) := by
    intro s; left; intro i; unfold dnCoset0
    cases s i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have hC1_mem : ∀ s : Fin n → Bool, IsInDnDual (dnCoset1 s) := by
    intro s; right; intro i; unfold dnCoset1
    cases s i
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  -- Pick integer preimages `z0 s, z1 s` for both cosets via `Classical.choose`
  let z0 : (Fin n → Bool) → (Fin n → ℤ) :=
    fun s => Classical.choose (hSurj _ (hW_mem _ (hC0_mem s)))
  have hz0 : ∀ s, M.mulVec (intCastVec (z0 s)) = fun i => (k i : ℝ) + σ i * dnCoset0 s i :=
    fun s => Classical.choose_spec (hSurj _ (hW_mem _ (hC0_mem s)))
  let z1 : (Fin n → Bool) → (Fin n → ℤ) :=
    fun s => Classical.choose (hSurj _ (hW_mem _ (hC1_mem s)))
  have hz1 : ∀ s, M.mulVec (intCastVec (z1 s)) = fun i => (k i : ℝ) + σ i * dnCoset1 s i :=
    fun s => Classical.choose_spec (hSurj _ (hW_mem _ (hC1_mem s)))
  -- Express `sqNorm (t - latticePoint B z)` using `hQuad`
  have hsq_form : ∀ (W' : Fin n → ℝ) (z : Fin n → ℤ),
      M.mulVec (intCastVec z) = (fun i => (k i : ℝ) + σ i * W' i) →
      sqNorm (t - latticePoint B z) =
        ∑ p ∈ upperPairs n,
          (pPlus p.1 p.2 * ((u p.1 - W' p.1) + (σ p.1 * σ p.2) * (u p.2 - W' p.2)) ^ 2 +
           pMinus p.1 p.2 * ((u p.1 - W' p.1) - (σ p.1 * σ p.2) * (u p.2 - W' p.2)) ^ 2) := by
    intro W' z hz
    have hdiff : t - latticePoint B z = B.mulVec (x - intCastVec z) := by
      rw [← hBx, latticePoint, Matrix.mulVec_sub]
    rw [hdiff, hQuad]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hMsub : ∀ r : Fin n, M.mulVec (x - intCastVec z) r = σ r * (u r - W' r) := by
      intro r
      rw [Matrix.mulVec_sub, Pi.sub_apply, hz]
      show y r - ((k r : ℝ) + σ r * W' r) = σ r * (u r - W' r)
      have h1 : y r - (k r : ℝ) = e r := rfl
      rw [← sub_sub, h1, he_eq r]
      ring
    rw [hMsub p.1, hMsub p.2]
    have hsq1 : (σ p.1 * (u p.1 - W' p.1) + σ p.2 * (u p.2 - W' p.2)) ^ 2 =
        ((u p.1 - W' p.1) + (σ p.1 * σ p.2) * (u p.2 - W' p.2)) ^ 2 := by
      have hfac : σ p.1 * (u p.1 - W' p.1) + σ p.2 * (u p.2 - W' p.2) =
          σ p.1 * ((u p.1 - W' p.1) + (σ p.1 * σ p.2) * (u p.2 - W' p.2)) := by
        calc σ p.1 * (u p.1 - W' p.1) + σ p.2 * (u p.2 - W' p.2)
            = σ p.1 * (u p.1 - W' p.1) + (σ p.1 * σ p.1) * σ p.2 * (u p.2 - W' p.2) := by
                rw [hσ_sq p.1, one_mul]
          _ = σ p.1 * ((u p.1 - W' p.1) + (σ p.1 * σ p.2) * (u p.2 - W' p.2)) := by ring
      rw [hfac, mul_pow]
      have hsqσ : (σ p.1) ^ 2 = 1 := by rw [sq, hσ_sq p.1]
      rw [hsqσ, one_mul]
    have hsq2 : (σ p.1 * (u p.1 - W' p.1) - σ p.2 * (u p.2 - W' p.2)) ^ 2 =
        ((u p.1 - W' p.1) - (σ p.1 * σ p.2) * (u p.2 - W' p.2)) ^ 2 := by
      have hfac : σ p.1 * (u p.1 - W' p.1) - σ p.2 * (u p.2 - W' p.2) =
          σ p.1 * ((u p.1 - W' p.1) - (σ p.1 * σ p.2) * (u p.2 - W' p.2)) := by
        calc σ p.1 * (u p.1 - W' p.1) - σ p.2 * (u p.2 - W' p.2)
            = σ p.1 * (u p.1 - W' p.1) - (σ p.1 * σ p.1) * σ p.2 * (u p.2 - W' p.2) := by
                rw [hσ_sq p.1, one_mul]
          _ = σ p.1 * ((u p.1 - W' p.1) - (σ p.1 * σ p.2) * (u p.2 - W' p.2)) := by ring
      rw [hfac, mul_pow]
      have hsqσ : (σ p.1) ^ 2 = 1 := by rw [sq, hσ_sq p.1]
      rw [hsqσ, one_mul]
    rw [hsq1, hsq2]
  -- Pairwise average bound `≤ 1/4` regardless of `σ p.1 * σ p.2 ∈ {1, -1}`
  have hpair_le : ∀ (i j : Fin n), i ≠ j → ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      (1 : ℝ) / 2 * ∑ b : Fin n → Bool, boolProdWt (dnParamA u) b *
          ((u i - dnCoset0 b i) + s * (u j - dnCoset0 b j)) ^ 2 +
      (1 : ℝ) / 2 * ∑ b : Fin n → Bool, boolProdWt (dnParamB u) b *
          ((u i - dnCoset1 b i) + s * (u j - dnCoset1 b j)) ^ 2 ≤ 1 / 4 := by
    intro i j hij s hs
    have hvar := twoCoset_variance_identity u hij
    rcases hs with rfl | rfl
    · simp only [one_mul]
      rw [hvar.1]
      nlinarith [sq_nonneg (dnDelta u i - dnDelta u j)]
    · have hsub0 : ∀ b : Fin n → Bool,
          (u i - dnCoset0 b i) + -1 * (u j - dnCoset0 b j) =
          (u i - dnCoset0 b i) - (u j - dnCoset0 b j) := fun _ => by ring
      have hsub1 : ∀ b : Fin n → Bool,
          (u i - dnCoset1 b i) + -1 * (u j - dnCoset1 b j) =
          (u i - dnCoset1 b i) - (u j - dnCoset1 b j) := fun _ => by ring
      simp_rw [hsub0, hsub1]
      rw [hvar.2]
      nlinarith [sq_nonneg (dnDelta u i + dnDelta u j)]
  -- Convex combination lower bound by `distSqToLattice B t`
  have hA_nn : ∀ s, 0 ≤ boolProdWt (dnParamA u) s :=
    boolProdWt_nonneg (dnParamA_mem_Icc hu)
  have hB_nn : ∀ s, 0 ≤ boolProdWt (dnParamB u) s :=
    boolProdWt_nonneg (dnParamB_mem_Icc hu)
  have hlow : distSqToLattice B t ≤
      (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * sqNorm (t - latticePoint B (z0 s)) +
      (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * sqNorm (t - latticePoint B (z1 s)) := by
    have h0 : distSqToLattice B t ≤
        ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * sqNorm (t - latticePoint B (z0 s)) := by
      calc distSqToLattice B t
          = (∑ s : Fin n → Bool, boolProdWt (dnParamA u) s) * distSqToLattice B t := by
              rw [sum_boolProdWt, one_mul]
        _ = ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * distSqToLattice B t := by
              rw [Finset.sum_mul]
        _ ≤ ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * sqNorm (t - latticePoint B (z0 s)) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (distSqToLattice_le B t (z0 s)) (hA_nn s)
    have h1 : distSqToLattice B t ≤
        ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * sqNorm (t - latticePoint B (z1 s)) := by
      calc distSqToLattice B t
          = (∑ s : Fin n → Bool, boolProdWt (dnParamB u) s) * distSqToLattice B t := by
              rw [sum_boolProdWt, one_mul]
        _ = ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * distSqToLattice B t := by
              rw [Finset.sum_mul]
        _ ≤ ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * sqNorm (t - latticePoint B (z1 s)) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (distSqToLattice_le B t (z1 s)) (hB_nn s)
    linarith
  -- Swap sums and apply `hpair_le` on every pair `p ∈ upperPairs n`
  have hswap :
      (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * sqNorm (t - latticePoint B (z0 s)) +
      (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * sqNorm (t - latticePoint B (z1 s)) =
      ∑ p ∈ upperPairs n,
        (pPlus p.1 p.2 *
          ((1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
              ((u p.1 - dnCoset0 s p.1) + (σ p.1 * σ p.2) * (u p.2 - dnCoset0 s p.2)) ^ 2 +
           (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
              ((u p.1 - dnCoset1 s p.1) + (σ p.1 * σ p.2) * (u p.2 - dnCoset1 s p.2)) ^ 2) +
         pMinus p.1 p.2 *
          ((1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
              ((u p.1 - dnCoset0 s p.1) + (-(σ p.1 * σ p.2)) * (u p.2 - dnCoset0 s p.2)) ^ 2 +
           (1 : ℝ) / 2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
              ((u p.1 - dnCoset1 s p.1) + (-(σ p.1 * σ p.2)) * (u p.2 - dnCoset1 s p.2)) ^ 2)) := by
    have h0 : ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s * sqNorm (t - latticePoint B (z0 s)) =
        ∑ p ∈ upperPairs n,
          (pPlus p.1 p.2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
              ((u p.1 - dnCoset0 s p.1) + (σ p.1 * σ p.2) * (u p.2 - dnCoset0 s p.2)) ^ 2 +
           pMinus p.1 p.2 * ∑ s : Fin n → Bool, boolProdWt (dnParamA u) s *
              ((u p.1 - dnCoset0 s p.1) + (-(σ p.1 * σ p.2)) * (u p.2 - dnCoset0 s p.2)) ^ 2) := by
      simp_rw [hsq_form _ _ (hz0 _), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    have h1 : ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s * sqNorm (t - latticePoint B (z1 s)) =
        ∑ p ∈ upperPairs n,
          (pPlus p.1 p.2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
              ((u p.1 - dnCoset1 s p.1) + (σ p.1 * σ p.2) * (u p.2 - dnCoset1 s p.2)) ^ 2 +
           pMinus p.1 p.2 * ∑ s : Fin n → Bool, boolProdWt (dnParamB u) s *
              ((u p.1 - dnCoset1 s p.1) + (-(σ p.1 * σ p.2)) * (u p.2 - dnCoset1 s p.2)) ^ 2) := by
      simp_rw [hsq_form _ _ (hz1 _), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    rw [h0, h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  calc distSqToLattice B t
      ≤ _ := hlow
    _ = _ := hswap
    _ ≤ ∑ p ∈ upperPairs n, (pPlus p.1 p.2 * (1 / 4) + pMinus p.1 p.2 * (1 / 4)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
          have hσprod : σ p.1 * σ p.2 = 1 ∨ σ p.1 * σ p.2 = -1 := by
            dsimp [σ]; split_ifs <;> norm_num
          have hσneg : -(σ p.1 * σ p.2) = 1 ∨ -(σ p.1 * σ p.2) = -1 := by
            rcases hσprod with h | h <;> simp [h]
          have h1 := hpair_le p.1 p.2 hne (σ p.1 * σ p.2) hσprod
          have h2 := hpair_le p.1 p.2 hne (-(σ p.1 * σ p.2)) hσneg
          exact add_le_add
            (mul_le_mul_of_nonneg_left h1 (hnn p.1 p.2).1)
            (mul_le_mul_of_nonneg_left h2 (hnn p.1 p.2).2)
    _ = (∑ p ∈ upperPairs n, (pPlus p.1 p.2 + pMinus p.1 p.2)) / 4 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ => by ring

/-- Symmetric matrices with equal quadratic forms are equal. -/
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

/-- Dual shortest-vector bound in the `D_n` cone via `rankOne_dualLambda1Sq_le`. -/
theorem DnCone_dualLambda1Sq_le {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) {M : Matrix (Fin n) (Fin n) ℝ} {pPlus pMinus : Fin n → Fin n → ℝ}
    (hM : IsUnit M.det)
    (hnn : ∀ i j, 0 ≤ pPlus i j ∧ 0 ≤ pMinus i j)
    (hMem : ∀ z : Fin n → ℤ, IsInDnDual (M.mulVec (intCastVec z)))
    (hQuad : ∀ x : Fin n → ℝ,
      sqNorm (B.mulVec x) =
        ∑ p ∈ upperPairs n,
          (pPlus p.1 p.2 * (M.mulVec x p.1 + M.mulVec x p.2) ^ 2 +
           pMinus p.1 p.2 * (M.mulVec x p.1 - M.mulVec x p.2) ^ 2)) :
    0 < (∑ p ∈ upperPairs n, (pPlus p.1 p.2 + pMinus p.1 p.2)) ∧
      lambda1Sq (dualBasis B) ≤
        (n : ℝ) / (∑ p ∈ upperPairs n, (pPlus p.1 p.2 + pMinus p.1 p.2)) := by
  -- Every entry `M i k ± M j k` is an integer because column `k` of `M` lies in `D_n^*`
  have hint : ∀ (i j k : Fin n),
      (∃ m : ℤ, (m : ℝ) = M i k + M j k) ∧ (∃ m : ℤ, (m : ℝ) = M i k - M j k) := by
    intro i j k
    have hcol := hMem (Pi.single k 1)
    have hval : ∀ r : Fin n, M.mulVec (intCastVec (Pi.single k 1)) r = M r k := by
      intro r
      simp [Matrix.mulVec, dotProduct, intCastVec, Pi.single_apply]
    rcases hcol with hInt | hHalf
    · obtain ⟨mi, hmi⟩ := hInt i
      obtain ⟨mj, hmj⟩ := hInt j
      rw [hval i] at hmi; rw [hval j] at hmj
      exact ⟨⟨mi + mj, by rw [hmi, hmj]; push_cast; ring⟩,
             ⟨mi - mj, by rw [hmi, hmj]; push_cast; ring⟩⟩
    · obtain ⟨mi, hmi⟩ := hHalf i
      obtain ⟨mj, hmj⟩ := hHalf j
      rw [hval i] at hmi; rw [hval j] at hmj
      exact ⟨⟨mi + mj + 1, by rw [hmi, hmj]; push_cast; ring⟩,
             ⟨mi - mj, by rw [hmi, hmj]; push_cast; ring⟩⟩
  let bPlus : Fin n → Fin n → (Fin n → ℤ) := fun i j k => Classical.choose (hint i j k).1
  let bMinus : Fin n → Fin n → (Fin n → ℤ) := fun i j k => Classical.choose (hint i j k).2
  have hbPlus_eq : ∀ i j k, (bPlus i j k : ℝ) = M i k + M j k :=
    fun i j k => Classical.choose_spec (hint i j k).1
  have hbMinus_eq : ∀ i j k, (bMinus i j k : ℝ) = M i k - M j k :=
    fun i j k => Classical.choose_spec (hint i j k).2
  have hdotPlus : ∀ i j x, dot (intCastVec (bPlus i j)) x = M.mulVec x i + M.mulVec x j := by
    intro i j x
    unfold dot intCastVec Matrix.mulVec dotProduct
    simp_rw [hbPlus_eq, add_mul, Finset.sum_add_distrib]
  have hdotMinus : ∀ i j x, dot (intCastVec (bMinus i j)) x = M.mulVec x i - M.mulVec x j := by
    intro i j x
    unfold dot intCastVec Matrix.mulVec dotProduct
    simp_rw [hbMinus_eq, sub_mul, Finset.sum_sub_distrib]
  have hbPlus_ne : ∀ {i j : Fin n}, i ≠ j → bPlus i j ≠ 0 := by
    intro i j hij h0
    let x : Fin n → ℝ := M⁻¹.mulVec (Pi.single i 1)
    have hMx : M.mulVec x = Pi.single i 1 := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
    have h1 := hdotPlus i j x
    rw [h0, intCastVec_zero, dot_zero_left, hMx] at h1
    simp [hij.symm] at h1
  have hbMinus_ne : ∀ {i j : Fin n}, i ≠ j → bMinus i j ≠ 0 := by
    intro i j hij h0
    let x : Fin n → ℝ := M⁻¹.mulVec (Pi.single i 1)
    have hMx : M.mulVec x = Pi.single i 1 := by
      dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
    have h1 := hdotMinus i j x
    rw [h0, intCastVec_zero, dot_zero_left, hMx] at h1
    simp [hij.symm] at h1
  -- Index rays by `Bool × { p // p ∈ upperPairs n }`
  let ι := Bool × { p : Fin n × Fin n // p ∈ upperPairs n }
  let b : ι → (Fin n → ℤ) := fun r =>
    if r.1 then bMinus r.2.1.1 r.2.1.2 else bPlus r.2.1.1 r.2.1.2
  let w : ι → ℝ := fun r =>
    if r.1 then pMinus r.2.1.1 r.2.1.2 else pPlus r.2.1.1 r.2.1.2
  have hb_ne : ∀ r : ι, b r ≠ 0 := by
    rintro ⟨c, ⟨p, hp⟩⟩
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
    cases c
    · exact hbPlus_ne hne
    · exact hbMinus_ne hne
  have hw_nn : ∀ r : ι, 0 ≤ w r := by
    rintro ⟨c, ⟨p, _⟩⟩
    cases c
    · exact (hnn p.1 p.2).1
    · exact (hnn p.1 p.2).2
  have hsum_w : ∑ r : ι, w r = ∑ p ∈ upperPairs n, (pPlus p.1 p.2 + pMinus p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w, ↓reduceIte, Bool.false_eq_true]
    rw [← Finset.sum_add_distrib, Finset.sum_coe_sort (upperPairs n)
      (fun p => pMinus p.1 p.2 + pPlus p.1 p.2)]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hgram : gram B =
      ∑ r : ι, w r • Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ)) := by
    refine eq_of_symm_quad_eq ?_ ?_ ?_
    · simp [gram, Matrix.transpose_mul]
    · ext r s
      simp [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        mul_comm]
    · intro x
      rw [← sqNorm_mulVec_eq_dot_gram, hQuad x]
      have hvecMulVec_quad : ∀ (v : Fin n → ℝ),
          dot x ((Matrix.vecMulVec v v).mulVec x) = (dot v x) ^ 2 := by
        intro v
        unfold dot Matrix.mulVec dotProduct Matrix.vecMulVec
        simp only [Matrix.of_apply, sq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hrhs : dot x ((∑ r : ι,
            w r • Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ))).mulVec x) =
          ∑ r : ι, w r * (dot (intCastVec (b r)) x) ^ 2 := by
        have hmul_sum : (∑ r : ι,
            w r • Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ))).mulVec x =
            ∑ r : ι, w r • ((Matrix.vecMulVec (fun i => (b r i : ℝ)) (fun i => (b r i : ℝ))).mulVec x) := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.sum_apply, Pi.smul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hmul_sum, dot_sum_right]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [dot_smul_right, hvecMulVec_quad]
        rfl
      rw [hrhs, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, w, b, ↓reduceIte, Bool.false_eq_true]
      rw [← Finset.sum_add_distrib, Finset.sum_coe_sort (upperPairs n)
        (fun p =>
          pMinus p.1 p.2 * (dot (intCastVec (bMinus p.1 p.2)) x) ^ 2 +
          pPlus p.1 p.2 * (dot (intCastVec (bPlus p.1 p.2)) x) ^ 2)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hdotPlus, hdotMinus]
      ring
  have hres := rankOne_dualLambda1Sq_le hn hB b hb_ne w hw_nn hgram
  rw [hsum_w] at hres
  exact hres

/-- **All-Dimension `V(D_n)` Transference Theorem:**
For every `n ≥ 1` and every invertible lattice basis `B ∈ V(D_n)`,
`μ(Λ)² λ₁(Λ^*)² ≤ n / 4`. -/
theorem DnCone_transference_le {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) (hD : IsInDnCone B) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ (n : ℝ) / 4 := by
  rcases hD with ⟨M, pPlus, pMinus, hM, hnn, hMem, hSurj, hQuad⟩
  have hcov := DnCone_coveringRadiusSq_le hB hnn hSurj hQuad
  obtain ⟨hSpos, hlam⟩ := DnCone_dualLambda1Sq_le hn hB hM hnn hMem hQuad
  have hlamNN : 0 ≤ lambda1Sq (dualBasis B) := lambda1Sq_nonneg hn (dualBasis B)
  let S : ℝ := ∑ p ∈ upperPairs n, (pPlus p.1 p.2 + pMinus p.1 p.2)
  have hSpos' : 0 < S := hSpos
  calc coveringRadiusSq B * lambda1Sq (dualBasis B)
      ≤ (S / 4) * ((n : ℝ) / S) := mul_le_mul hcov hlam hlamNN (by positivity)
    _ = (n : ℝ) / 4 := by field_simp [ne_of_gt hSpos']

/-- **All-Dimension `V(D_n)` Transference Product Bound:**
For every `n ≥ 1` and every invertible lattice basis `B ∈ V(D_n)`,
`μ(Λ) λ₁(Λ^*) ≤ √n / 2`. -/
theorem DnCone_transferenceProduct_le {n : ℕ} (hn : 0 < n) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) (hD : IsInDnCone B) :
    transferenceProduct B ≤ Real.sqrt (n : ℝ) / 2 := by
  unfold transferenceProduct
  have h := DnCone_transference_le hn hB hD
  have h2 : Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  exact Real.sqrt_le_sqrt h

/-! ### 3. Elementary 4D Selling-Potential Proof of `S⁴_{>0} = GL₄(ℤ) · (V(A₄) ∪ V(D₄))` -/

/-- Explicit isomorphism `M4 : ℤ⁴ → D₄^*` witnessing the `D₄` cone in 4D. -/
noncomputable def M4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0,  1/2, -1/2, -1/2;
      0,  1/2, -1/2,  1/2;
      0,  1/2,  1/2, -1/2;
      1, -1/2,  1/2, -1/2 ]

/-- Explicit inverse `M4⁻¹` of `M4` (an integer matrix with determinant `2`). -/
def M4inv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 0, 1, 0, 1;
      0, 1, 1, 0;
     -1, 0, 1, 0;
     -1, 1, 0, 0 ]

lemma M4_mul_M4inv : M4 * M4inv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M4, M4inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma M4inv_mul_M4 : M4inv * M4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M4, M4inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

lemma isUnit_det_M4 : IsUnit M4.det := by
  have h : M4.det * M4inv.det = 1 := by
    have := congr_arg Matrix.det M4_mul_M4inv
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_exists_inv.mpr ⟨M4inv.det, h⟩

lemma isUnit_det_M4inv : IsUnit M4inv.det := by
  have h : M4inv.det * M4.det = 1 := by
    have := congr_arg Matrix.det M4inv_mul_M4
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_exists_inv.mpr ⟨M4.det, h⟩

lemma M4_mulVec_mem_DnDual (z : Fin 4 → ℤ) :
    IsInDnDual (M4.mulVec (intCastVec z)) := by
  have hcoord :
      M4.mulVec (intCastVec z) 0 = ((z 1 - z 2 - z 3 : ℤ) : ℝ) / 2 ∧
      M4.mulVec (intCastVec z) 1 = ((z 1 - z 2 + z 3 : ℤ) : ℝ) / 2 ∧
      M4.mulVec (intCastVec z) 2 = ((z 1 + z 2 - z 3 : ℤ) : ℝ) / 2 ∧
      M4.mulVec (intCastVec z) 3 = (z 0 : ℝ) + ((-z 1 + z 2 - z 3 : ℤ) : ℝ) / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp [M4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, intCastVec]
        ring
  rcases Int.even_or_odd (z 1 - z 2 - z 3) with ⟨q, hq⟩ | ⟨q, hq⟩
  · left
    intro i
    fin_cases i
    · refine ⟨q, ?_⟩
      change M4.mulVec (intCastVec z) 0 = _
      rw [hcoord.1, hq]; push_cast; ring
    · refine ⟨q + z 3, ?_⟩
      change M4.mulVec (intCastVec z) 1 = _
      have h1 : z 1 - z 2 + z 3 = 2 * (q + z 3) := by omega
      rw [hcoord.2.1, h1]; push_cast; ring
    · refine ⟨q + z 2, ?_⟩
      change M4.mulVec (intCastVec z) 2 = _
      have h2 : z 1 + z 2 - z 3 = 2 * (q + z 2) := by omega
      rw [hcoord.2.2.1, h2]; push_cast; ring
    · refine ⟨z 0 - q - z 3, ?_⟩
      change M4.mulVec (intCastVec z) 3 = _
      have h3 : -z 1 + z 2 - z 3 = 2 * (-q - z 3) := by omega
      rw [hcoord.2.2.2, h3]; push_cast; ring
  · right
    intro i
    fin_cases i
    · refine ⟨q, ?_⟩
      change M4.mulVec (intCastVec z) 0 = _
      rw [hcoord.1, hq]; push_cast; ring
    · refine ⟨q + z 3, ?_⟩
      change M4.mulVec (intCastVec z) 1 = _
      have h1 : z 1 - z 2 + z 3 = 2 * (q + z 3) + 1 := by omega
      rw [hcoord.2.1, h1]; push_cast; ring
    · refine ⟨q + z 2, ?_⟩
      change M4.mulVec (intCastVec z) 2 = _
      have h2 : z 1 + z 2 - z 3 = 2 * (q + z 2) + 1 := by omega
      rw [hcoord.2.2.1, h2]; push_cast; ring
    · refine ⟨z 0 - q - z 3 - 1, ?_⟩
      change M4.mulVec (intCastVec z) 3 = _
      have h3 : -z 1 + z 2 - z 3 = 2 * (-q - z 3 - 1) + 1 := by omega
      rw [hcoord.2.2.2, h3]; push_cast; ring

lemma exists_int_M4_mulVec_of_DnDual {w : Fin 4 → ℝ} (hw : IsInDnDual w) :
    ∃ z : Fin 4 → ℤ, M4.mulVec (intCastVec z) = w := by
  have hinv_eq : ∀ z : Fin 4 → ℤ, intCastVec z = M4inv.mulVec w → M4.mulVec (intCastVec z) = w := by
    intro z hz
    rw [hz, Matrix.mulVec_mulVec, M4_mul_M4inv, Matrix.one_mulVec]
  rcases hw with hInt | hHalf
  · let k : Fin 4 → ℤ := fun i => Classical.choose (hInt i)
    have hk : ∀ i, w i = (k i : ℝ) := fun i => Classical.choose_spec (hInt i)
    let z : Fin 4 → ℤ := ![k 1 + k 3, k 1 + k 2, k 2 - k 0, k 1 - k 0]
    refine ⟨z, hinv_eq z ?_⟩
    funext i
    fin_cases i <;>
      simp [z, intCastVec, M4inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk] <;> ring
  · let k : Fin 4 → ℤ := fun i => Classical.choose (hHalf i)
    have hk : ∀ i, w i = (k i : ℝ) + 1 / 2 := fun i => Classical.choose_spec (hHalf i)
    let z : Fin 4 → ℤ := ![k 1 + k 3 + 1, k 1 + k 2 + 1, k 2 - k 0, k 1 - k 0]
    refine ⟨z, hinv_eq z ?_⟩
    funext i
    fin_cases i <;>
      · simp [z, intCastVec, M4inv, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hk]
        ring

/-- Superbase quadratic form expansion (valid for ANY basis `B`, without obtuseness!):
`‖B x‖² = ∑_{0 ≤ i < j ≤ n} (-⟨v_i, v_j⟩) (X_i - X_j)²` where `X = (0, x_0, ..., x_{n-1})`. -/
lemma sqNorm_mulVec_eq_sum_upperPairs_superbase {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    sqNorm (B.mulVec x) =
      ∑ p ∈ upperPairs (n + 1),
        (-dot (superbaseVec B p.1) (superbaseVec B p.2)) *
          (Fin.cons (α := fun _ => ℝ) 0 x p.1 - Fin.cons (α := fun _ => ℝ) 0 x p.2) ^ 2 := by
  let X : Fin (n + 1) → ℝ := Fin.cons 0 x
  let q : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => -dot (superbaseVec B i) (superbaseVec B j)
  have hq_symm : ∀ i j, q i j = q j i := fun i j => by simp [q, dot_comm]
  have hsq_v : ∀ i : Fin (n + 1),
      sqNorm (superbaseVec B i) = ∑ j ∈ Finset.univ.erase i, q i j := by
    intro i
    have h0 : dot (superbaseVec B i) (∑ j : Fin (n + 1), superbaseVec B j) = 0 := by
      rw [sum_superbaseVec B, dot_zero_right]
    rw [dot_sum_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), dot_self_eq_sqNorm] at h0
    simp only [q, Finset.sum_neg_distrib]
    linarith
  have hBx : B.mulVec x = ∑ i : Fin (n + 1), X i • superbaseVec B i := by
    rw [Fin.sum_univ_succ]
    simp only [X, Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add, superbaseVec_succ]
    funext r
    simp [Matrix.mulVec, dotProduct, basisVec, Finset.sum_apply, mul_comm]
  have hLHS : sqNorm (B.mulVec x) =
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i ^ 2 - X i * X j) := by
    rw [hBx, ← dot_self_eq_sqNorm, dot_sum_left]
    simp_rw [dot_sum_right, dot_smul_left, dot_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dot_self_eq_sqNorm, hsq_v i,
      ← mul_assoc, ← sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [q]
    ring
  let f : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => if i = j then 0 else q i j * (X i - X j) ^ 2
  have h2RHS : 2 * ∑ p ∈ upperPairs (n + 1), q p.1 p.2 * (X p.1 - X p.2) ^ 2 =
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i - X j) ^ 2 := by
    have h1 : ∑ p ∈ upperPairs (n + 1), q p.1 p.2 * (X p.1 - X p.2) ^ 2 =
        ∑ p ∈ upperPairs (n + 1), f p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp [f, ne_of_lt (mem_upperPairs.mp hp)]
    rw [h1, two_mul_sum_upperPairs f
      (fun i j => by
        by_cases h : i = j
        · subst h; simp [f]
        · simp only [f, h, Ne.symm h, ↓reduceIte]
          rw [hq_symm i j]; ring)
      (fun i => by simp [f])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [f, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.ne_of_mem_erase hj).symm]
  have hsymm_split :
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i - X j) ^ 2 =
        2 * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i ^ 2 - X i * X j) := by
    have hswap :
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X j ^ 2 - X i * X j) =
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i ^ 2 - X i * X j) := by
      have hrewrite : ∀ (g : Fin (n + 1) → Fin (n + 1) → ℝ),
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, g i j =
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i = j then 0 else g i j := by
        intro g
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [(Finset.ne_of_mem_erase hj).symm]
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j
      · subst h; simp
      · simp only [h, Ne.symm h, ↓reduceIte]
        rw [hq_symm i j]; ring
    calc ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i - X j) ^ 2
        = ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
            (q i j * (X i ^ 2 - X i * X j) + q i j * (X j ^ 2 - X i * X j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i ^ 2 - X i * X j)) +
          (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X j ^ 2 - X i * X j)) := by
            simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, q i j * (X i ^ 2 - X i * X j) := by
            rw [hswap]; ring
  linarith

/-- For any global Selling-potential minimizer in 4D, every pair of adjacent conorms satisfies
`p_{ij} + p_{im} ≥ 0` (proved by the single unimodular 4D Selling flip
`(v_1, v_0, v_2, v_3, v_4) ↦ (-v_1, v_0, v_2 + v_1, v_3 + v_1, v_4)`). -/
lemma sellingMin_4D_pair_sum_nonneg {B : Matrix (Fin 4) (Fin 4) ℝ}
    {U0 : Matrix (Fin 4) (Fin 4) ℤ} (hU0 : IsUnit U0.det)
    (hmin : ∀ U : Matrix (Fin 4) (Fin 4) ℤ, IsUnit U.det →
      sellingPotential (B * U0.map (Int.cast : ℤ → ℝ)) ≤
        sellingPotential (B * U.map (Int.cast : ℤ → ℝ)))
    {i j m : Fin 5} (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    0 ≤ (-dot (superbaseVec (B * U0.map (Int.cast : ℤ → ℝ)) i)
              (superbaseVec (B * U0.map (Int.cast : ℤ → ℝ)) j)) +
        (-dot (superbaseVec (B * U0.map (Int.cast : ℤ → ℝ)) i)
              (superbaseVec (B * U0.map (Int.cast : ℤ → ℝ)) m)) := by
  let B0 : Matrix (Fin 4) (Fin 4) ℝ := B * U0.map (Int.cast : ℤ → ℝ)
  -- Pick the two remaining indices `a, b ∈ Fin 5 \ {i, j, m}`
  let S2 : Finset (Fin 5) := ((Finset.univ.erase i).erase j).erase m
  have hS2card : S2.card = 2 := by
    have h1 : (Finset.univ.erase i : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 : ((Finset.univ.erase i).erase j : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_erase_of_mem hjmem, h1]
    have hmmem : m ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩⟩
    dsimp [S2]
    rw [Finset.card_erase_of_mem hmmem, h2]
  have hS2ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  let a : Fin 5 := S2.min' hS2ne
  have haS2 : a ∈ S2 := Finset.min'_mem S2 hS2ne
  have hS1ne : (S2.erase a).Nonempty := by
    have hcard : (S2.erase a).card = 1 := by rw [Finset.card_erase_of_mem haS2, hS2card]
    exact Finset.card_pos.mp (by omega)
  let b : Fin 5 := (S2.erase a).min' hS1ne
  have hbS1 : b ∈ S2.erase a := Finset.min'_mem (S2.erase a) hS1ne
  have hba : b ≠ a := (Finset.mem_erase.mp hbS1).1
  have hbS2 : b ∈ S2 := (Finset.mem_erase.mp hbS1).2
  have ham : a ≠ m := (Finset.mem_erase.mp haS2).1
  have haj : a ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp haS2).2).1
  have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp haS2).2).2).1
  have hbm : b ≠ m := (Finset.mem_erase.mp hbS2).1
  have hbj : b ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hbS2).2).1
  have hbi : b ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hbS2).2).2).1
  let f : Fin 5 → Fin 5 := ![j, i, a, b, m]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
    all_goals first
      | exact absurd hxy hij | exact absurd hxy.symm hij
      | exact absurd hxy him | exact absurd hxy.symm him
      | exact absurd hxy hjm | exact absurd hxy.symm hjm
      | exact absurd hxy hai | exact absurd hxy.symm hai
      | exact absurd hxy haj | exact absurd hxy.symm haj
      | exact absurd hxy ham | exact absurd hxy.symm ham
      | exact absurd hxy hbi | exact absurd hxy.symm hbi
      | exact absurd hxy hbj | exact absurd hxy.symm hbj
      | exact absurd hxy hbm | exact absurd hxy.symm hbm
      | exact absurd hxy hba | exact absurd hxy.symm hba
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let B1 : Matrix (Fin 4) (Fin 4) ℝ := B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ)
  have hpot1 : sellingPotential B1 = sellingPotential B0 :=
    sellingPotential_mul_superbasePermMat B0 σ
  have hv0 : superbaseVec B1 0 = superbaseVec B0 j := by
    rw [superbaseVec_mul_superbasePermMat]; rfl
  have hv1 : basisVec B1 0 = superbaseVec B0 i := by
    rw [← superbaseVec_succ, superbaseVec_mul_superbasePermMat]; rfl
  have hv4 : basisVec B1 3 = superbaseVec B0 m := by
    rw [← superbaseVec_succ, superbaseVec_mul_superbasePermMat]; rfl
  -- 4D Selling flip: `(b_0, b_1, b_2, b_3) ↦ (-b_0, b_1 + b_0, b_2 + b_0, b_3)`
  let Uflip : Matrix (Fin 4) (Fin 4) ℤ :=
    !![-1, 1, 1, 0;
        0, 1, 0, 0;
        0, 0, 1, 0;
        0, 0, 0, 1]
  have hUflip : IsUnit Uflip.det := by
    have hdet : Uflip.det = -1 := by decide
    rw [hdet]
    exact isUnit_iff_exists_inv.mpr ⟨-1, by norm_num⟩
  let Unew : Matrix (Fin 4) (Fin 4) ℤ := U0 * superbasePermMat σ * Uflip
  have hUnew : IsUnit Unew.det := by
    dsimp [Unew]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hU0.mul (isUnit_det_superbasePermMat σ)).mul hUflip
  let B2 : Matrix (Fin 4) (Fin 4) ℝ := B * Unew.map (Int.cast : ℤ → ℝ)
  have hB2 : B2 = B1 * Uflip.map (Int.cast : ℤ → ℝ) := by
    simp [B2, B1, B0, Unew, map_intCast_mul, Matrix.mul_assoc]
  have hb0 : basisVec B2 0 = -basisVec B1 0 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_four, Uflip]
  have hb1 : basisVec B2 1 = basisVec B1 0 + basisVec B1 1 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_four, Uflip]
  have hb2 : basisVec B2 2 = basisVec B1 0 + basisVec B1 2 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_four, Uflip]
  have hb3 : basisVec B2 3 = basisVec B1 3 := by
    rw [hB2]; funext r
    simp [basisVec, Matrix.mul_apply, Fin.sum_univ_four, Uflip]
  have hdiff : sellingPotential B2 - sellingPotential B1 =
      2 * (-dot (basisVec B1 0) (superbaseVec B1 0) - dot (basisVec B1 0) (basisVec B1 3)) := by
    rw [sellingPotential_eq, sellingPotential_eq]
    simp only [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
    have hv0_same : -(-basisVec B1 0 + (basisVec B1 0 + basisVec B1 1) +
        (basisVec B1 0 + basisVec B1 2) + basisVec B1 3) =
        -(basisVec B1 0 + basisVec B1 1 + basisVec B1 2 + basisVec B1 3) := by abel
    rw [hv0_same, sqNorm_neg (basisVec B1 0),
      sqNorm_add (basisVec B1 0) (basisVec B1 1),
      sqNorm_add (basisVec B1 0) (basisVec B1 2)]
    have hsum0 : superbaseVec B1 0 = -(basisVec B1 0 + basisVec B1 1 + basisVec B1 2 + basisVec B1 3) := by
      rw [superbaseVec_zero]; simp [Fin.sum_univ_four]
    rw [hsum0, dot_neg_right, dot_add_right, dot_add_right, dot_add_right, dot_self_eq_sqNorm]
    ring
  have hle : sellingPotential B1 ≤ sellingPotential B2 := by
    rw [hpot1]
    exact hmin Unew hUnew
  rw [hv0, hv1, hv4] at hdiff
  linarith

/-- **4D Voronoi Cone Classification (`S⁴_{>0} = GL₄(ℤ) · (V(A₄) ∪ V(D₄))`):**
Every invertible 4D lattice basis belongs either to Voronoi's first kind `V(A₄)`
or to the `D₄` Voronoi cone `V(D₄)`. -/
theorem exists_A4_or_D4_cone_4D {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : IsUnit B.det) :
    IsVoronoiFirstKind B ∨ IsInDnCone B := by
  obtain ⟨U0, hU0, hmin⟩ := exists_min_sellingPotential hB
  let B0 : Matrix (Fin 4) (Fin 4) ℝ := B * U0.map (Int.cast : ℤ → ℝ)
  let p : Fin 5 → Fin 5 → ℝ := fun i j => -dot (superbaseVec B0 i) (superbaseVec B0 j)
  have hp_symm : ∀ i j, p i j = p j i := fun i j => by simp [p, dot_comm]
  by_cases hall : ∀ i j : Fin 5, i ≠ j → 0 ≤ p i j
  · left
    refine ⟨U0, hU0, ⟨⟨superbaseVec B0, superbaseVec_succ B0, sum_superbaseVec B0, ?_⟩⟩⟩
    intro i j hij
    have hnn := hall i j hij
    dsimp [p] at hnn
    linarith
  · right
    push Not at hall
    -- Pick global minimum pair `(a1, a3)` over `upperPairs 5`
    have hUPne : (upperPairs 5).Nonempty := ⟨(0, 1), mem_upperPairs.mpr (by decide)⟩
    obtain ⟨pairMin, hpairMinMem, hpairMinLe⟩ :=
      Finset.exists_min_image (upperPairs 5) (fun pr => p pr.1 pr.2) hUPne
    let a1 : Fin 5 := pairMin.1
    let a3 : Fin 5 := pairMin.2
    have ha13_ne : a1 ≠ a3 := ne_of_lt (mem_upperPairs.mp hpairMinMem)
    have hmin_all : ∀ i j : Fin 5, i ≠ j → p a1 a3 ≤ p i j := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hpairMinLe (i, j) (mem_upperPairs.mpr hlt)
      · rw [hp_symm i j]
        exact hpairMinLe (j, i) (mem_upperPairs.mpr hgt)
    have hpa13_neg : p a1 a3 < 0 := by
      obtain ⟨i0, j0, hij0, hlt0⟩ := hall
      exact lt_of_le_of_lt (hmin_all i0 j0 hij0) hlt0
    -- Extract the 3 remaining vertices `r, s, t` of `Fin 5 \ {a1, a3}`
    let S3 : Finset (Fin 5) := (Finset.univ.erase a1).erase a3
    have hS3card : S3.card = 3 := by
      have h1 : (Finset.univ.erase a1 : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a1), Finset.card_univ, Fintype.card_fin]
      have hmem3 : a3 ∈ Finset.univ.erase a1 := Finset.mem_erase.mpr ⟨ha13_ne.symm, Finset.mem_univ a3⟩
      dsimp [S3]
      rw [Finset.card_erase_of_mem hmem3, h1]
    have hS3ne : S3.Nonempty := Finset.card_pos.mp (by omega)
    let r : Fin 5 := S3.min' hS3ne
    have hrS3 : r ∈ S3 := Finset.min'_mem S3 hS3ne
    have hS2card : (S3.erase r).card = 2 := by rw [Finset.card_erase_of_mem hrS3, hS3card]
    have hS2ne : (S3.erase r).Nonempty := Finset.card_pos.mp (by omega)
    let s : Fin 5 := (S3.erase r).min' hS2ne
    have hsS2 : s ∈ S3.erase r := Finset.min'_mem (S3.erase r) hS2ne
    have hS1ne : ((S3.erase r).erase s).Nonempty := by
      have hcard : ((S3.erase r).erase s).card = 1 := by
        rw [Finset.card_erase_of_mem hsS2, hS2card]
      exact Finset.card_pos.mp (by omega)
    let t : Fin 5 := ((S3.erase r).erase s).min' hS1ne
    have htS1 : t ∈ (S3.erase r).erase s := Finset.min'_mem ((S3.erase r).erase s) hS1ne
    have hts : t ≠ s := (Finset.mem_erase.mp htS1).1
    have htS2 : t ∈ S3.erase r := (Finset.mem_erase.mp htS1).2
    have htr : t ≠ r := (Finset.mem_erase.mp htS2).1
    have htS3 : t ∈ S3 := (Finset.mem_erase.mp htS2).2
    have hsr : s ≠ r := (Finset.mem_erase.mp hsS2).1
    have hsS3 : s ∈ S3 := (Finset.mem_erase.mp hsS2).2
    -- Order `(a0, a2, a4)` among `{r, s, t}` so `p a0 a2` is minimal among the 3 pairs
    let triple : Fin 5 × Fin 5 × Fin 5 :=
      if p r s ≤ p r t ∧ p r s ≤ p s t then (r, s, t)
      else if p r t ≤ p s t then (r, t, s)
      else (s, t, r)
    let a0 : Fin 5 := triple.1
    let a2 : Fin 5 := triple.2.1
    let a4 : Fin 5 := triple.2.2
    have h02_le : p a0 a2 ≤ p a0 a4 ∧ p a0 a2 ≤ p a2 a4 := by
      dsimp [a0, a2, a4, triple]
      split_ifs with h1 h2
      · exact h1
      · refine ⟨?_, by rw [hp_symm t s]; exact h2⟩
        rcases not_and_or.mp h1 with h | h <;> linarith
      · have h2' : p s t < p r t := lt_of_not_ge h2
        have h1' : p r t < p r s ∨ p s t < p r s := by
          rcases not_and_or.mp h1 with h | h <;> [left; right] <;> exact lt_of_not_ge h
        refine ⟨?_, ?_⟩
        · rw [hp_symm s r]; rcases h1' with h | h <;> linarith
        · rw [hp_symm t r]; linarith
    have ha0S3 : a0 ∈ S3 := by
      dsimp [a0, triple]; split_ifs <;> assumption
    have ha2S3 : a2 ∈ S3 := by
      dsimp [a2, triple]; split_ifs <;> assumption
    have ha4S3 : a4 ∈ S3 := by
      dsimp [a4, triple]; split_ifs <;> assumption
    have ha02_ne : a0 ≠ a2 := by
      dsimp [a0, a2, triple]; split_ifs
      · exact hsr.symm
      · exact htr.symm
      · exact hts.symm
    have ha04_ne : a0 ≠ a4 := by
      dsimp [a0, a4, triple]; split_ifs
      · exact htr.symm
      · exact hsr.symm
      · exact hsr
    have ha24_ne : a2 ≠ a4 := by
      dsimp [a2, a4, triple]; split_ifs
      · exact hts.symm
      · exact hts
      · exact htr
    have hmem_ne : ∀ x ∈ S3, x ≠ a1 ∧ x ≠ a3 := fun x hx =>
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
    have ha0_13 := hmem_ne a0 ha0S3
    have ha2_13 := hmem_ne a2 ha2S3
    have ha4_13 := hmem_ne a4 ha4S3
    -- Permute the superbase via `σ = ![a0, a1, a2, a3, a4]`
    let f : Fin 5 → Fin 5 := ![a0, a1, a2, a3, a4]
    have hf_inj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
      all_goals first
        | exact absurd hxy ha13_ne | exact absurd hxy.symm ha13_ne
        | exact absurd hxy ha02_ne | exact absurd hxy.symm ha02_ne
        | exact absurd hxy ha04_ne | exact absurd hxy.symm ha04_ne
        | exact absurd hxy ha24_ne | exact absurd hxy.symm ha24_ne
        | exact absurd hxy ha0_13.1 | exact absurd hxy.symm ha0_13.1
        | exact absurd hxy ha0_13.2 | exact absurd hxy.symm ha0_13.2
        | exact absurd hxy ha2_13.1 | exact absurd hxy.symm ha2_13.1
        | exact absurd hxy ha2_13.2 | exact absurd hxy.symm ha2_13.2
        | exact absurd hxy ha4_13.1 | exact absurd hxy.symm ha4_13.1
        | exact absurd hxy ha4_13.2 | exact absurd hxy.symm ha4_13.2
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let U : Matrix (Fin 4) (Fin 4) ℤ := U0 * superbasePermMat σ
    have hU : IsUnit U.det := by
      dsimp [U]; rw [Matrix.det_mul]; exact hU0.mul (isUnit_det_superbasePermMat σ)
    -- Sufficient to show `B1 = B * U.map Int.cast` is in `IsInDnCone`
    refine IsInDnCone.of_mul_unimodular hU ?_
    let B1 : Matrix (Fin 4) (Fin 4) ℝ := B * U.map (Int.cast : ℤ → ℝ)
    have hB1_eq : B1 = B0 * (superbasePermMat σ).map (Int.cast : ℤ → ℝ) := by
      simp [B1, B0, U, map_intCast_mul, Matrix.mul_assoc]
    let q : Fin 5 → Fin 5 → ℝ := fun i j => -dot (superbaseVec B1 i) (superbaseVec B1 j)
    have hq_eq : ∀ i j, q i j = p (σ i) (σ j) := by
      intro i j
      dsimp [q, p]
      rw [hB1_eq, superbaseVec_mul_superbasePermMat, superbaseVec_mul_superbasePermMat]
    have hq_pair : ∀ i j m : Fin 5, i ≠ j → i ≠ m → j ≠ m → 0 ≤ q i j + q i m := by
      intro i j m hij him hjm
      rw [hq_eq, hq_eq]
      exact sellingMin_4D_pair_sum_nonneg hU0 hmin
        (fun h => hij (σ.injective h))
        (fun h => him (σ.injective h))
        (fun h => hjm (σ.injective h))
    have hq13_neg : q 1 3 < 0 := by rw [hq_eq]; exact hpa13_neg
    have hq13_le_02 : q 1 3 ≤ q 0 2 := by rw [hq_eq, hq_eq]; exact hmin_all a0 a2 ha02_ne
    have hq02_le_04 : q 0 2 ≤ q 0 4 := by rw [hq_eq, hq_eq]; exact h02_le.1
    have hq02_le_24 : q 0 2 ≤ q 2 4 := by rw [hq_eq, hq_eq]; exact h02_le.2
    have hq_symm : ∀ i j, q i j = q j i := fun i j => by simp [q, dot_comm]
    -- Define `c2, c1, w02, w04, w24`
    let c2 : ℝ := -q 1 3
    let c1 : ℝ := max 0 (-q 0 2)
    let w02 : ℝ := (2 * c1 + c2) / 3
    let w04 : ℝ := (c2 - c1) / 3
    let w24 : ℝ := (c2 - c1) / 3
    have hc2_pos : 0 < c2 := by dsimp [c2]; linarith
    have hc1_nn : 0 ≤ c1 := le_max_left _ _
    have hc1_le_c2 : c1 ≤ c2 := max_le (le_of_lt hc2_pos) (by dsimp [c2]; linarith)
    have hq02_ge : -c1 ≤ q 0 2 := by
      have : -q 0 2 ≤ c1 := le_max_right _ _
      linarith
    have hq04_nn : 0 ≤ q 0 4 := by
      have h := hq_pair 0 2 4 (by decide) (by decide) (by decide)
      linarith
    have hq24_nn : 0 ≤ q 2 4 := by
      have h := hq_pair 2 0 4 (by decide) (by decide) (by decide)
      rw [hq_symm 2 0] at h
      linarith
    have hq01_ge : c2 ≤ q 0 1 := by
      have h := hq_pair 1 3 0 (by decide) (by decide) (by decide)
      rw [hq_symm 1 0] at h
      dsimp [c2]; linarith
    have hq12_ge : c2 ≤ q 1 2 := by
      have h := hq_pair 1 3 2 (by decide) (by decide) (by decide)
      dsimp [c2]; linarith
    have hq14_ge : c2 ≤ q 1 4 := by
      have h := hq_pair 1 3 4 (by decide) (by decide) (by decide)
      dsimp [c2]; linarith
    have hq03_ge : c2 ≤ q 0 3 := by
      have h := hq_pair 3 1 0 (by decide) (by decide) (by decide)
      rw [hq_symm 3 1, hq_symm 3 0] at h
      dsimp [c2]; linarith
    have hq23_ge : c2 ≤ q 2 3 := by
      have h := hq_pair 3 1 2 (by decide) (by decide) (by decide)
      rw [hq_symm 3 1, hq_symm 3 2] at h
      dsimp [c2]; linarith
    have hq34_ge : c2 ≤ q 3 4 := by
      have h := hq_pair 3 1 4 (by decide) (by decide) (by decide)
      rw [hq_symm 3 1] at h
      dsimp [c2]; linarith
    -- Explicit weights on the 12 `D₄` rays `y_i ± y_j` (`0 ≤ i < j ≤ 3`)
    let pPlus : Fin 4 → Fin 4 → ℝ :=
      !![0, q 2 3 - w02 - w24, q 2 4 + w24, q 1 4 - w24 - w04;
         0, 0,                 q 0 2 + w02, q 0 1 - w02 - w04;
         0, 0,                 0,           w04;
         0, 0,                 0,           0]
    let pMinus : Fin 4 → Fin 4 → ℝ :=
      !![0, q 0 4 + w04, q 0 3 - w02 - w04, w02;
         0, 0,           q 3 4 - w24 - w04, w24;
         0, 0,           0,                 q 1 2 - w02 - w24;
         0, 0,           0,                 0]
    refine ⟨M4, pPlus, pMinus, isUnit_det_M4, ?_, M4_mulVec_mem_DnDual,
      fun w hw => exists_int_M4_mulVec_of_DnDual hw, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [pPlus, pMinus, w02, w04, w24] <;>
        constructor <;> linarith
    · intro x
      have hy0 : M4.mulVec x 0 = (x 1 - x 2 - x 3) / 2 := by
        simp [M4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have hy1 : M4.mulVec x 1 = (x 1 - x 2 + x 3) / 2 := by
        simp [M4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have hy2 : M4.mulVec x 2 = (x 1 + x 2 - x 3) / 2 := by
        simp [M4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      have hy3 : M4.mulVec x 3 = x 0 + (-x 1 + x 2 - x 3) / 2 := by
        simp [M4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      rw [sqNorm_mulVec_eq_sum_upperPairs_superbase B1 x]
      have hUP5 : upperPairs 5 =
          {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
        decide
      have hUP4 : upperPairs 4 =
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by
        decide
      rw [hUP5, hUP4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_self, or_self, not_false_eq_true, and_false, false_and]
      change q 0 1 * (0 - x 0) ^ 2 + (q 0 2 * (0 - x 1) ^ 2 + (q 0 3 * (0 - x 2) ^ 2 +
        (q 0 4 * (0 - x 3) ^ 2 + (q 1 2 * (x 0 - x 1) ^ 2 + (q 1 3 * (x 0 - x 2) ^ 2 +
        (q 1 4 * (x 0 - x 3) ^ 2 + (q 2 3 * (x 1 - x 2) ^ 2 + (q 2 4 * (x 1 - x 3) ^ 2 +
         q 3 4 * (x 2 - x 3) ^ 2)))))))) = _
      rw [hy0, hy1, hy2, hy3]
      simp only [pPlus, pMinus, w02, w04, w24, c2, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      ring

/-! ### 4. Unconditional 4D Banaszczyk Transference, Ellipsoidal Flatness, and `D₄` Extremality -/

/-- **Unconditional 4D Banaszczyk Transference Theorem:**
For EVERY full-rank 4D lattice `Λ = B ℤ⁴`, `μ(Λ)² λ₁(Λ^*)² ≤ 1`. -/
theorem banaszczyk_4D {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : IsUnit B.det) :
    coveringRadiusSq B * lambda1Sq (dualBasis B) ≤ 1 := by
  rcases exists_A4_or_D4_cone_4D hB with hV | hD
  · have h := isVoronoiFirstKind_transference_le (by omega) hB hV
    norm_num at h
    exact h
  · have h := DnCone_transference_le (by omega) hB hD
    norm_num at h
    exact h

/-- **Unconditional 4D Banaszczyk Transference Product Bound:**
For EVERY full-rank 4D lattice `Λ = B ℤ⁴`, `μ(Λ) λ₁(Λ^*) ≤ 1`. -/
theorem banaszczyk_transferenceProduct_4D {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : IsUnit B.det) :
    transferenceProduct B ≤ 1 := by
  unfold transferenceProduct
  have h := banaszczyk_4D hB
  calc Real.sqrt (coveringRadiusSq B * lambda1Sq (dualBasis B))
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
    _ = 1 := Real.sqrt_one

/-- **Unconditional 4D Ellipsoidal Flatness Bound (`Flt(B_2^4) ≤ 2`):**
Every `ℤ⁴`-free ellipsoid `A(B_2^4) + c` has lattice width at most `2`. -/
theorem ellipsoid_flatness_4D {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsUnit A.det)
    {c : Fin 4 → ℝ} (hfree : IsIntFreeEllipsoid A c) :
    ellipsoidLatticeWidth A ≤ 2 := by
  have h1 := ellipsoidLatticeWidth_le_two_transference (by omega) hA hfree
  have h2 := banaszczyk_transferenceProduct_4D (isUnit_det_inv hA)
  linarith

/-- Explicit basis matrix for the `D₄` checkerboard lattice `{ x ∈ ℤ⁴ : 2 ∣ ∑ x_i }`,
chosen as `M4invᵀ` so that `dualBasis D4Basis = M4` generates `D₄^*`. -/
def D4Basis : Matrix (Fin 4) (Fin 4) ℝ :=
  M4invᵀ

lemma dualBasis_D4Basis : dualBasis D4Basis = M4 := by
  unfold dualBasis D4Basis
  rw [Matrix.transpose_transpose]
  exact Matrix.inv_eq_right_inv M4inv_mul_M4

/-- **Exactness of the 4D Bound at `D₄`:**
The `D₄` lattice attains `μ(D₄)² = 1`, `λ₁(D₄^*)² = 1`, and `μ(D₄)² λ₁(D₄^*)² = 1`. -/
theorem D4_extremal :
    IsUnit D4Basis.det ∧
    coveringRadiusSq D4Basis = 1 ∧
    lambda1Sq (dualBasis D4Basis) = 1 ∧
    coveringRadiusSq D4Basis * lambda1Sq (dualBasis D4Basis) = 1 := by
  have hDet : IsUnit D4Basis.det := isUnit_det_transpose isUnit_det_M4inv
  have hLam : lambda1Sq (dualBasis D4Basis) = 1 := by
    apply le_antisymm
    · let z0 : Fin 4 → ℤ := ![1, 0, 0, 0]
      have hz0 : z0 ≠ 0 := by
        intro h; have := congr_fun h 0; simp [z0] at this
      calc lambda1Sq (dualBasis D4Basis)
          ≤ sqNorm (latticePoint (dualBasis D4Basis) z0) := lambda1Sq_le _ hz0
        _ = 1 := by
            rw [dualBasis_D4Basis]
            simp [latticePoint, sqNorm, M4, z0, intCastVec, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four]
    · rw [le_lambda1Sq_iff (by omega)]
      intro z hz
      rw [dualBasis_D4Basis]
      let u : Fin 4 → ℝ := M4.mulVec (intCastVec z)
      have hu_ne : u ≠ 0 := by
        intro h0
        apply hz
        exact intCastVec_injective ((mulVec_injective_of_isUnit_det isUnit_det_M4)
          (by rw [intCastVec_zero, Matrix.mulVec_zero]; exact h0))
      change 1 ≤ sqNorm u
      rcases M4_mulVec_mem_DnDual z with hInt | hHalf
      · have hex : ∃ i : Fin 4, u i ≠ 0 := by
          by_contra h
          push Not at h
          exact hu_ne (funext h)
        obtain ⟨i, hi⟩ := hex
        obtain ⟨k, hk⟩ := hInt i
        have hku : u i = (k : ℝ) := hk
        have hk_ne : k ≠ 0 := fun h0 => hi (by rw [hku, h0]; norm_num)
        have hk_sq : (1 : ℝ) ≤ (u i) ^ 2 := by
          rw [hku]
          have h1 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_pos_of_ne_zero hk_ne]
          exact_mod_cast h1
        exact le_trans hk_sq (sq_le_sqNorm u i)
      · unfold sqNorm
        have hcoord : ∀ i : Fin 4, (1 : ℝ) / 4 ≤ (u i) ^ 2 := by
          intro i
          obtain ⟨k, hk⟩ := hHalf i
          have hku : u i = (k : ℝ) + 1 / 2 := hk
          rw [hku]
          have h2k : (1 : ℤ) ≤ (2 * k + 1) ^ 2 := by
            have hne : 2 * k + 1 ≠ 0 := by omega
            nlinarith [sq_pos_of_ne_zero hne]
          have h2kR : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by exact_mod_cast h2k
          nlinarith
        calc (1 : ℝ) = ∑ _i : Fin 4, ((1 : ℝ) / 4) := by norm_num
          _ ≤ ∑ i : Fin 4, (u i) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
  have hCov : coveringRadiusSq D4Basis = 1 := by
    apply le_antisymm
    · have h4 := banaszczyk_4D hDet
      rw [hLam, mul_one] at h4
      exact h4
    · let t : Fin 4 → ℝ := ![1, 0, 0, 0]
      have hdist : 1 ≤ distSqToLattice D4Basis t := by
        rw [le_distSqToLattice_iff]
        intro z
        let v : Fin 4 → ℤ :=
          ![1 + z 2 + z 3, -(z 0 + z 1 + z 3), -(z 1 + z 2), -z 0]
        have hv_eq : t - latticePoint D4Basis z = intCastVec v := by
          funext i
          (fin_cases i <;>
            simp [t, v, intCastVec, latticePoint, D4Basis, M4inv, Matrix.mulVec, dotProduct,
              Fin.sum_univ_four])
          ring
        have hv_ne : v ≠ 0 := by
          intro h0
          have c0 : v 0 = 0 := congr_fun h0 0
          have c1 : v 1 = 0 := congr_fun h0 1
          have c2 : v 2 = 0 := congr_fun h0 2
          have c3 : v 3 = 0 := congr_fun h0 3
          simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2 c3
          omega
        have hex : ∃ i : Fin 4, v i ≠ 0 := by
          by_contra h
          push Not at h
          exact hv_ne (funext h)
        obtain ⟨i, hi⟩ := hex
        rw [hv_eq]
        have hsq : (1 : ℝ) ≤ (intCastVec v i) ^ 2 := by
          dsimp [intCastVec]
          have h1 : (1 : ℤ) ≤ (v i) ^ 2 := by nlinarith [sq_pos_of_ne_zero hi]
          exact_mod_cast h1
        exact le_trans hsq (sq_le_sqNorm (intCastVec v) i)
      exact le_trans hdist (distSqToLattice_le_coveringRadiusSq hDet t)
  exact ⟨hDet, hCov, hLam, by rw [hCov, hLam, mul_one]⟩

end BanaszczykTransference
