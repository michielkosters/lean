module

public import TensorRSProximity.ForneyGMD

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open Finset

namespace TensorRSProximity

section MultiDimDefs

/-- Parameters `(D, k)` for a single univariate Reed–Solomon factor with `1 ≤ k ≤ D.card`. -/
structure RSParam (F : Type*) where
  D : Finset F
  k : ℕ
  hk_pos : 1 ≤ k
  hk_le : k ≤ D.card

/-- Block length `|D|` of a univariate Reed–Solomon factor. -/
def RSParam.blockLen {F : Type*} (p : RSParam F) : ℕ := p.D.card

/-- Minimum distance `|D| - k + 1` of a univariate Reed–Solomon factor. -/
def RSParam.minDist {F : Type*} (p : RSParam F) : ℕ := p.D.card - p.k + 1

lemma RSParam.minDist_pos {F : Type*} (p : RSParam F) : 1 ≤ p.minDist := by
  unfold RSParam.minDist; omega

lemma RSParam.minDist_le_blockLen {F : Type*} (p : RSParam F) : p.minDist ≤ p.blockLen := by
  unfold RSParam.minDist RSParam.blockLen
  have := p.hk_pos
  have := p.hk_le
  omega

lemma RSParam.blockLen_pos {F : Type*} (p : RSParam F) : 1 ≤ p.blockLen :=
  le_trans p.minDist_pos p.minDist_le_blockLen

/-- An `(m + 1)`-fold chain of Reed–Solomon factor parameters `RS[D₀, k₀] ⊗ ⋯ ⊗ RS[D_m, k_m]`. -/
inductive RSChain (F : Type*) : ℕ → Type _
  | single : RSParam F → RSChain F 0
  | cons {m : ℕ} : RSParam F → RSChain F m → RSChain F (m + 1)

/-- Coordinate index type of an `(m + 1)`-fold RS tensor code. -/
def RSChain.Idx {F : Type*} : {m : ℕ} → RSChain F m → Type _
  | _, .single p => p.D
  | _, .cons p rest => p.D × rest.Idx

instance RSChain.instFintypeIdx {F : Type*} : {m : ℕ} → (c : RSChain F m) → Fintype c.Idx
  | _, .single p => inferInstanceAs (Fintype p.D)
  | _, .cons p rest =>
      letI := RSChain.instFintypeIdx rest
      inferInstanceAs (Fintype (p.D × rest.Idx))

/-- The `(m + 1)`-fold Reed–Solomon tensor code `RS[D₀, k₀] ⊗ ⋯ ⊗ RS[D_m, k_m]`. -/
noncomputable def RSChain.code {F : Type*} [Field F] :
    {m : ℕ} → (c : RSChain F m) → Submodule F (c.Idx → F)
  | _, .single p => rsCode p.D p.k
  | _, .cons p rest => tensorCode (rsCode p.D p.k) rest.code

/-- Total block length `N = ∏_r |D_r|` of an `(m + 1)`-fold RS tensor code. -/
def RSChain.totalLen {F : Type*} : {m : ℕ} → RSChain F m → ℕ
  | _, .single p => p.blockLen
  | _, .cons p rest => p.blockLen * rest.totalLen

/-- Total minimum distance `Δ = ∏_r d_r` of an `(m + 1)`-fold RS tensor code. -/
def RSChain.totalDist {F : Type*} : {m : ℕ} → RSChain F m → ℕ
  | _, .single p => p.minDist
  | _, .cons p rest => p.minDist * rest.totalDist

/-- Minimum distance `d₀` of the outermost factor. -/
def RSChain.headDist {F : Type*} : {m : ℕ} → RSChain F m → ℕ
  | _, .single p => p.minDist
  | _, .cons p _ => p.minDist

/-- Maximum minimum distance `max_r d_r` across all factors. -/
def RSChain.maxDist {F : Type*} : {m : ℕ} → RSChain F m → ℕ
  | _, .single p => p.minDist
  | _, .cons p rest => max p.minDist rest.maxDist

lemma RSChain.totalDist_pos {F : Type*} : {m : ℕ} → (c : RSChain F m) → 1 ≤ c.totalDist
  | _, .single p => p.minDist_pos
  | _, .cons p rest => Nat.mul_pos p.minDist_pos (RSChain.totalDist_pos rest)

lemma RSChain.totalDist_le_totalLen {F : Type*} :
    {m : ℕ} → (c : RSChain F m) → c.totalDist ≤ c.totalLen
  | _, .single p => p.minDist_le_blockLen
  | _, .cons p rest => Nat.mul_le_mul p.minDist_le_blockLen (RSChain.totalDist_le_totalLen rest)

lemma RSChain.totalLen_pos {F : Type*} {m : ℕ} (c : RSChain F m) : 1 ≤ c.totalLen :=
  le_trans c.totalDist_pos c.totalDist_le_totalLen

lemma RSChain.card_idx {F : Type*} :
    {m : ℕ} → (c : RSChain F m) → Fintype.card c.Idx = c.totalLen
  | _, .single p => Fintype.card_coe p.D
  | _, .cons p rest => by
      change Fintype.card (p.D × rest.Idx) = p.blockLen * rest.totalLen
      rw [Fintype.card_prod, Fintype.card_coe, RSChain.card_idx rest]
      rfl

/-- Minimum distance of an `(m + 1)`-fold RS tensor code is at least `c.totalDist = ∏ d_r`. -/
lemma RSChain.minDist {F : Type*} [Field F] :
    {m : ℕ} → (c : RSChain F m) → MinDistGe c.code c.totalDist
  | _, .single p => rsCode_minDist p.D p.hk_pos p.hk_le
  | _, .cons p rest =>
      tensorCode_minDist (rsCode_minDist p.D p.hk_pos p.hk_le) (RSChain.minDist rest)

/-- Every `(m + 1)`-fold RS tensor code contains a rank-one codeword of exact minimum weight
`c.totalDist = ∏ d_r`. -/
lemma RSChain.exists_minWeight {F : Type*} [Field F] :
    {m : ℕ} → (c : RSChain F m) → ∃ w ∈ c.code, hammingNorm w = c.totalDist
  | _, .single p => rsCode_exists_minWeight p.D p.hk_pos p.hk_le
  | _, .cons p rest => by
      rcases rsCode_exists_minWeight p.D p.hk_pos p.hk_le with ⟨w₁, hw₁, hwt₁⟩
      rcases RSChain.exists_minWeight rest with ⟨w₂, hw₂, hwt₂⟩
      refine ⟨rankOneWord w₁ w₂, rankOneWord_mem_tensorCode hw₁ hw₂, ?_⟩
      change hammingNorm (rankOneWord w₁ w₂) = p.minDist * rest.totalDist
      rw [hammingNorm_rankOneWord, hwt₁, hwt₂]
      rfl

/-- Exact recursive Forney–GMD threshold at full unique-decoding radius `⌊(Δ - 1) / 2⌋`. -/
def RSChain.threshold {F : Type*} : {m : ℕ} → RSChain F m → ℕ
  | _, .single p => p.blockLen
  | _, .cons p rest =>
      forneyGMDThreshold p.blockLen rest.totalDist
        ((p.minDist * rest.totalDist - 1) / 2) rest.threshold

/-- Exact recursive Forney–GMD threshold at an arbitrary unique-decoding radius `e`
(`2 * e < c.totalDist`). -/
def RSChain.thresholdAt {F : Type*} : {m : ℕ} → RSChain F m → ℕ → ℕ
  | _, .single p, _ => p.blockLen
  | _, .cons p rest, e => forneyGMDThreshold p.blockLen rest.totalDist e rest.threshold

lemma RSChain.thresholdAt_le_threshold {F : Type*} {m : ℕ} (c : RSChain F m) {e : ℕ}
    (he : 2 * e < c.totalDist) :
    c.thresholdAt e ≤ c.threshold := by
  cases c with
  | single p => exact le_rfl
  | cons p rest =>
    dsimp only [RSChain.thresholdAt, RSChain.threshold, forneyGMDThreshold]
    have he_le : e ≤ (p.minDist * rest.totalDist - 1) / 2 := by
      change 2 * e < p.minDist * rest.totalDist at he
      omega
    gcongr

lemma RSChain.e_add_one_le_thresholdAt {F : Type*} {m : ℕ} (c : RSChain F m) {e : ℕ}
    (he : 2 * e < c.totalDist) :
    e + 1 ≤ c.thresholdAt e := by
  cases c with
  | single p =>
    dsimp only [RSChain.thresholdAt, RSParam.blockLen]
    change 2 * e < p.D.card - p.k + 1 at he
    have := p.hk_pos
    have := p.hk_le
    omega
  | cons p rest =>
    exact e_add_one_le_forneyGMDThreshold p.blockLen rest.totalDist e rest.threshold

lemma RSChain.half_dist_le_threshold {F : Type*} {m : ℕ} (c : RSChain F m) :
    (c.totalDist - 1) / 2 ≤ c.threshold := by
  have he : 2 * ((c.totalDist - 1) / 2) < c.totalDist := by
    have := c.totalDist_pos; omega
  have h1 := c.e_add_one_le_thresholdAt he
  have h2 := c.thresholdAt_le_threshold he
  omega

/-- Exact non-exponential closed-form upper bound for `RSChain.threshold` (any ordering):
for an `(m + 1)`-fold RS tensor code `c`,
`c.threshold ≤ (m + 1) * c.totalLen * (c.totalDist / c.headDist)`.
Notice `c.totalDist / c.headDist = ∏_{r ≥ 1} d_r`, with ZERO `2^m` or `d^m` exponential blowup! -/
theorem RSChain.threshold_le_closedForm {F : Type*} :
    {m : ℕ} → (c : RSChain F m) →
      c.threshold ≤ (m + 1) * c.totalLen * (c.totalDist / c.headDist)
  | 0, .single p => by
      have hd_pos : 0 < p.minDist := p.minDist_pos
      simp [RSChain.threshold, RSChain.totalLen, RSChain.totalDist, RSChain.headDist,
        Nat.div_self hd_pos]
  | m + 1, .cons p rest => by
      have ih := RSChain.threshold_le_closedForm rest
      have hdiv_eq : (RSChain.cons p rest).totalDist / (RSChain.cons p rest).headDist = rest.totalDist := by
        simp only [RSChain.totalDist, RSChain.headDist]
        exact Nat.mul_div_cancel_left rest.totalDist p.minDist_pos
      rw [hdiv_eq]
      have hrest_le : rest.threshold ≤ (m + 1) * rest.totalLen * rest.totalDist := by
        have hdiv_le : rest.totalDist / rest.headDist ≤ rest.totalDist := Nat.div_le_self _ _
        exact le_trans ih (Nat.mul_le_mul_left _ hdiv_le)
      have hhalf_le : (rest.totalDist - 1) / 2 ≤ rest.threshold := rest.half_dist_le_threshold
      have hthr : (RSChain.cons p rest).threshold =
          p.blockLen * rest.threshold +
            ((rest.totalDist - 1) / 2 + 1) * max p.blockLen ((p.minDist * rest.totalDist - 1) / 2 + 1) := by
        simp [RSChain.threshold, forneyGMDThreshold_of_le hhalf_le]
      rw [hthr]
      have hterm1 : p.blockLen * rest.threshold ≤ (m + 1) * (p.blockLen * rest.totalLen) * rest.totalDist := by
        calc p.blockLen * rest.threshold
            ≤ p.blockLen * ((m + 1) * rest.totalLen * rest.totalDist) := Nat.mul_le_mul_left _ hrest_le
          _ = (m + 1) * (p.blockLen * rest.totalLen) * rest.totalDist := by ring
      have hceil_le : (rest.totalDist - 1) / 2 + 1 ≤ rest.totalDist := by
        have := rest.totalDist_pos; omega
      have hmax_le : max p.blockLen ((p.minDist * rest.totalDist - 1) / 2 + 1) ≤
          p.blockLen * rest.totalLen := by
        refine max_le ?_ ?_
        · exact Nat.le_mul_of_pos_right p.blockLen rest.totalLen_pos
        · have hdist_le : p.minDist * rest.totalDist ≤ p.blockLen * rest.totalLen :=
            Nat.mul_le_mul p.minDist_le_blockLen rest.totalDist_le_totalLen
          have hpos : 1 ≤ p.minDist * rest.totalDist := Nat.mul_pos p.minDist_pos rest.totalDist_pos
          omega
      have hterm2 :
          ((rest.totalDist - 1) / 2 + 1) * max p.blockLen ((p.minDist * rest.totalDist - 1) / 2 + 1) ≤
          (p.blockLen * rest.totalLen) * rest.totalDist := by
        calc _ ≤ rest.totalDist * (p.blockLen * rest.totalLen) := Nat.mul_le_mul hceil_le hmax_le
          _ = (p.blockLen * rest.totalLen) * rest.totalDist := mul_comm _ _
      change p.blockLen * rest.threshold +
          ((rest.totalDist - 1) / 2 + 1) * max p.blockLen ((p.minDist * rest.totalDist - 1) / 2 + 1) ≤
        (m + 1 + 1) * (p.blockLen * rest.totalLen) * rest.totalDist
      have hadd : (m + 1) * (p.blockLen * rest.totalLen) * rest.totalDist +
          (p.blockLen * rest.totalLen) * rest.totalDist =
          (m + 1 + 1) * (p.blockLen * rest.totalLen) * rest.totalDist := by ring
      linarith

/-- Closed-form bound with `max 1 (c.totalDist / c.maxDist)` when the outermost factor achieves
the maximum distance `c.headDist = c.maxDist` (e.g., factors ordered with largest distance outermost). -/
theorem RSChain.threshold_le_closedForm_maxDist {F : Type*} {m : ℕ} (c : RSChain F m)
    (hord : c.headDist = c.maxDist) :
    c.threshold ≤ (m + 1) * c.totalLen * max 1 (c.totalDist / c.maxDist) := by
  have h1 := c.threshold_le_closedForm
  rw [hord] at h1
  exact le_trans h1 (Nat.mul_le_mul_left _ (le_max_right 1 _))

end MultiDimDefs

section MultiDimTheorems

variable {F : Type*} [Field F] [Fintype F]

/-- **Theorem C(2) ($m$-Fold RS Tensor Codes — Degree-`ℓ` Parameterized Curves):**
For ANY `(m + 1)`-fold Reed–Solomon tensor code `c.code` and ANY unique-decoding radius
`2 * e < c.totalDist` and curve degree `ℓ : ℕ`, correlated agreement holds with exact
recursive threshold `ℓ * c.thresholdAt e` (and closed-form threshold
`ℓ * (m + 1) * c.totalLen * (c.totalDist / c.headDist)`). -/
theorem multiDimTensorRS_curveCA :
    {m : ℕ} → (c : RSChain F m) → ∀ {e ℓ : ℕ},
      2 * e < c.totalDist →
      HasCurveCA c.code ℓ e (ℓ * c.thresholdAt e)
  | 0, .single p, _, _, he => rsCode_hasCurveCA p.D p.hk_pos p.hk_le he
  | _ + 1, .cons p rest, e, ℓ, he => by
      have hrest_e : 2 * ((rest.totalDist - 1) / 2) < rest.totalDist := by
        have := rest.totalDist_pos; omega
      have hrest_ca := multiDimTensorRS_curveCA rest (ℓ := ℓ) hrest_e
      have hrest_mono : HasCurveCA rest.code ℓ ((rest.totalDist - 1) / 2) (ℓ * rest.threshold) :=
        hasCurveCA_mono (Nat.mul_le_mul_left ℓ (rest.thresholdAt_le_threshold hrest_e)) hrest_ca
      exact tensorRS_forneyGMD_curveCA p.D p.hk_pos p.hk_le rest.code rest.totalDist_pos
        rest.minDist he hrest_mono

/-- **Theorem B ($m$-Fold RS Tensor Codes — Affine Lines):**
For ANY `(m + 1)`-fold Reed–Solomon tensor code `c.code` and ANY unique-decoding radius
`2 * e < c.totalDist`, line correlated agreement holds with exact threshold `c.thresholdAt e`. -/
theorem multiDimTensorRS_lineCA {m : ℕ} (c : RSChain F m) {e : ℕ}
    (he : 2 * e < c.totalDist) :
    HasLineCA c.code e (c.thresholdAt e) := by
  rw [hasLineCA_iff_hasCurveCA_one]
  simpa using multiDimTensorRS_curveCA c (ℓ := 1) he

/-- **Theorem B (Closed-Form Bound):**
`HasLineCA c.code e ((m + 1) * c.totalLen * (c.totalDist / c.headDist))`. -/
theorem multiDimTensorRS_lineCA_closedForm {m : ℕ} (c : RSChain F m) {e : ℕ}
    (he : 2 * e < c.totalDist) :
    HasLineCA c.code e ((m + 1) * c.totalLen * (c.totalDist / c.headDist)) :=
  hasLineCA_mono (le_trans (c.thresholdAt_le_threshold he) c.threshold_le_closedForm)
    (multiDimTensorRS_lineCA c he)

/-- **Theorem C(1) ($m$-Fold RS Tensor Codes — Arbitrary `s`-Dimensional Affine Subspaces):**
For ANY `(m + 1)`-fold Reed–Solomon tensor code `c.code`, ANY unique-decoding radius
`2 * e < c.totalDist`, and ANY dimension `s ≥ 1`, affine-subspace correlated agreement holds
with the **`s`-independent** threshold `c.thresholdAt e * q^(s - 1)`. -/
theorem multiDimTensorRS_affineCA {m : ℕ} (c : RSChain F m) {e s : ℕ}
    (he : 2 * e < c.totalDist) (hs : 1 ≤ s) :
    HasAffineCA c.code s e (c.thresholdAt e) :=
  hasAffineCA_of_hasLineCA c.minDist he
    (le_trans (Nat.le_succ e) (c.e_add_one_le_thresholdAt he))
    (multiDimTensorRS_lineCA c he) s hs

/-- **Theorem C(3) ($m$-Fold RS Tensor Codes — Diamond–Posen Logarithmic-Randomness Tensor Batching):**
For ANY `(m + 1)`-fold Reed–Solomon tensor code `c.code`, ANY unique-decoding radius
`2 * e < c.totalDist`, and ANY `ℓ ≥ 1`, Diamond–Posen `ℓ`-variable multilinear batching
(`2^ℓ` words using only `ℓ` random field elements!) achieves correlated agreement with
threshold `ℓ * c.thresholdAt e * q^(ℓ - 1)`. -/
theorem multiDimTensorRS_tensorBatchCA {m : ℕ} (c : RSChain F m) {e ℓ : ℕ}
    (he : 2 * e < c.totalDist) (hℓ : 1 ≤ ℓ) :
    HasTensorBatchCA c.code ℓ e (c.thresholdAt e) :=
  hasTensorBatchCA_of_hasLineCA c.minDist he
    (Or.inr (c.e_add_one_le_thresholdAt he))
    (multiDimTensorRS_lineCA c he) ℓ hℓ

end MultiDimTheorems

end TensorRSProximity
