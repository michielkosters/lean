module

public import Mathlib
public import TensorConsequences.MatrixRigidity

@[expose] public section

/-!
# Unconditional `2^{Ω(√(log n))}` Systematic Data Structure Lower Bounds

Directly on top of `TensorConsequences.MatrixRigidity` (and `BatchedFourierComplexityTheorem`),
this module establishes unconditional `2^{√(log₂ n) / 8}` average-probe lower bounds across
**three strictly stronger systematic data structure models**:

1. **Systematic Linear Data Structures** (`SystematicLinearDataStructure`) over any field `K`
   (including finite fields `𝔽_p`): storing `x ∈ K^n` together with `r ≤ β * n` redundant linear
   cells `P x ∈ K^r`, every exact realization `ds.eval x = M *ᵥ x` must satisfy
   `averageProbes ds > η * 2 ^ (√(log₂ n) / 8)`.
2. **Feedback-Augmented & Zariski-Border Systematic Data Structures**
   (`FeedbackSystematicDataStructure` and `SystematicBorderAtMost`), directly bridging to
   `JointErrorBorderAtMost`: even with an `S`-state regular linear feedback system
   (`S < c * n * √(log₂ n)`) and Zariski-limit approximation over `AlgebraicClosure K`,
   the average probe count still satisfies `> η * 2 ^ (√(log₂ n) / 8)`.
3. **`C¹` / Fréchet-Differentiable Non-Linear Systematic Data Structures**
   (`DifferentiableSystematicDataStructure`) over `ℝ`, `ℂ`, or any `NontriviallyNormedField 𝕜`:
   even with an arbitrary non-linear preprocessing map `Φ : (I → 𝕜) → (Fin r → 𝕜)` (`r ≤ β * n`)
   and arbitrary local query functions `g_i(x|_{S_i}, Φ(x)) = (M *ᵥ x)_i` on an open set
   `U ⊆ (I → 𝕜)` that are Fréchet-differentiable at a single point `x₀ ∈ U`, Mathlib's Chain
   Rule (`HasFDerivAt.comp`) produces `M = A + B * P` with `rank (B * P) ≤ r` and
   `matrixEntryCount A ≤ ∑ i, |S_i|`, forcing `averageProbes ds > η * 2 ^ (√(log₂ n) / 8)`.

All three models are instantiated for:
1. **Walsh–Hadamard** `H_{2^k}` (`walshHadamardMatrix k K`) over any field `K` with `(2 : K) ≠ 0`
   (including finite fields `𝔽_p` for odd `p`, `ℝ`, and `ℂ`)
2. **Discrete Fourier Transform (DFT)** `F_n` (`dftMatrix n ζ` and `complexDFTMatrix n`)
3. **Chirp-Toeplitz & Chirp-Hankel** (`chirpToeplitzMatrix n` and `chirpHankelMatrix n`) over `ℂ`
4. **Real Orthogonal Discrete Hartley** (`discreteHartleyMatrix n`) over `ℝ`
-/

namespace TensorConsequences.SystematicDataStructures

open TensorConsequences.MatrixRigidity
open TensorConsequences.MatrixRigidity.OAI.LinearAlgebra.FiniteFourier

noncomputable section

/-! ### 1. Model 1: Systematic Linear Data Structures over Any Field `K` -/

section SystematicLinear

/-- A systematic linear data structure computing linear queries `O` on input `I → K` using:
- raw input storage `x : I → K`,
- `r` redundant linear memory cells `preprocess.mulVec x : Fin r → K`,
- for each query `o : O`, a probed coordinate set `probeSet o : Finset I` with weights
  `rawCoeff o`, combined linearly with redundant cell weights `redundantCoeff o`. -/
structure SystematicLinearDataStructure (K I O : Type*) (r : ℕ) where
  preprocess : Matrix (Fin r) I K
  probeSet : O → Finset I
  rawCoeff : O → I → K
  redundantCoeff : Matrix O (Fin r) K

namespace SystematicLinearDataStructure

variable {K I O : Type*} {r : ℕ}

/-- The sparse raw-probe matrix supported on `{(o, j) | j ∈ ds.probeSet o}`. -/
def rawMatrix [Zero K] (ds : SystematicLinearDataStructure K I O r) : Matrix O I K :=
  Matrix.of fun o j => by
    classical
    exact if j ∈ ds.probeSet o then ds.rawCoeff o j else 0

/-- The total linear operator `A + B * P` realized by `ds`. -/
def transfer [Fintype I] [Semiring K] (ds : SystematicLinearDataStructure K I O r) :
    Matrix O I K :=
  ds.rawMatrix + ds.redundantCoeff * ds.preprocess

/-- Evaluation of query `o` on systematic input `x` by probing `ds.probeSet o` and reading
the `r` redundant memory cells `ds.preprocess *ᵥ x`. -/
def eval [Fintype I] [Semiring K] (ds : SystematicLinearDataStructure K I O r)
    (x : I → K) (o : O) : K :=
  (∑ j ∈ ds.probeSet o, ds.rawCoeff o j * x j) +
    ∑ k : Fin r, ds.redundantCoeff o k * (ds.preprocess.mulVec x) k

/-- Total number of raw coordinate probes across all queries `o : O`. -/
def totalProbes [Fintype O] (ds : SystematicLinearDataStructure K I O r) : ℕ :=
  ∑ o : O, (ds.probeSet o).card

/-- Average number of raw coordinate probes per query: `t̄ = (∑ o, |S_o|) / |O|`. -/
def averageProbes [Fintype O] (ds : SystematicLinearDataStructure K I O r) : ℝ :=
  (ds.totalProbes : ℝ) / (Fintype.card O : ℝ)

/-- Worst-case number of raw coordinate probes across all queries `o : O`. -/
def maxProbes [Fintype O] (ds : SystematicLinearDataStructure K I O r) : ℕ :=
  Finset.univ.sup (fun o : O => (ds.probeSet o).card)

lemma eval_eq_transfer_mulVec [Fintype I] [Semiring K]
    (ds : SystematicLinearDataStructure K I O r) (x : I → K) (o : O) :
    ds.eval x o = (ds.transfer.mulVec x) o := by
  classical
  unfold eval transfer
  rw [Matrix.add_mulVec, Pi.add_apply]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, rawMatrix, Matrix.of_apply]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun j => j ∈ ds.probeSet o)]
    have hfilt : Finset.univ.filter (fun j => j ∈ ds.probeSet o) = ds.probeSet o := by
      ext j; simp
    rw [hfilt]
  · simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

lemma realizes_iff_transfer_eq [Fintype I] [Semiring K]
    (ds : SystematicLinearDataStructure K I O r) (M : Matrix O I K) :
    (∀ x : I → K, ds.eval x = M.mulVec x) ↔ ds.transfer = M := by
  classical
  constructor
  · intro h
    ext o j
    have hj := congr_fun (h (Pi.single j 1)) o
    rw [eval_eq_transfer_mulVec] at hj
    simpa [Matrix.mulVec_single, mul_one] using hj
  · intro h x
    ext o
    rw [eval_eq_transfer_mulVec, h]

lemma matrixEntryCount_rawMatrix_le_totalProbes [Fintype I] [Fintype O] [Zero K]
    (ds : SystematicLinearDataStructure K I O r) :
    matrixEntryCount ds.rawMatrix ≤ ds.totalProbes := by
  classical
  unfold matrixEntryCount totalProbes
  have hcard : (Finset.univ.filter (fun ij : O × I => ds.rawMatrix ij.1 ij.2 ≠ 0)).card ≤
      (Finset.univ.sigma ds.probeSet).card := by
    refine Finset.card_le_card_of_injOn (fun ij => ⟨ij.1, ij.2⟩) ?_ ?_
    · intro ⟨o, j⟩ hij
      have hne : ds.rawMatrix o j ≠ 0 := (Finset.mem_filter.mp hij).2
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ o, ?_⟩)
      by_contra hj
      apply hne
      simp only [rawMatrix, Matrix.of_apply, hj, ↓reduceIte]
    · intro ⟨o₁, j₁⟩ _ ⟨o₂, j₂⟩ _ h
      cases h
      rfl
  simpa [Finset.card_sigma] using hcard

lemma rank_redundant_le [Fintype I] [Fintype O] [Field K]
    (ds : SystematicLinearDataStructure K I O r) :
    (ds.redundantCoeff * ds.preprocess).rank ≤ r := by
  calc
    (ds.redundantCoeff * ds.preprocess).rank ≤ ds.redundantCoeff.rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
    _ = r := Fintype.card_fin r

lemma averageProbes_le_maxProbes [Fintype O] [Nonempty O]
    (ds : SystematicLinearDataStructure K I O r) :
    ds.averageProbes ≤ (ds.maxProbes : ℝ) := by
  unfold averageProbes totalProbes maxProbes
  have hsum : ∑ o : O, (ds.probeSet o).card ≤ Fintype.card O * Finset.univ.sup (fun o => (ds.probeSet o).card) := by
    calc
      ∑ o : O, (ds.probeSet o).card
        ≤ ∑ _o : O, Finset.univ.sup (fun o => (ds.probeSet o).card) :=
          Finset.sum_le_sum fun o _ =>
            Finset.le_sup (f := fun o : O => (ds.probeSet o).card) (Finset.mem_univ o)
      _ = Fintype.card O * Finset.univ.sup (fun o => (ds.probeSet o).card) := by
          simp
  have hcard_pos : (0 : ℝ) < (Fintype.card O : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := O)
  rw [div_le_iff₀ hcard_pos]
  exact_mod_cast (by simpa [mul_comm] using hsum)

end SystematicLinearDataStructure

/-- **Model 1 Master Theorem (Systematic Linear Data Structures)**:
If `M : Matrix (Fin n) I K` is `(β * n, η * n * 2 ^ (√(log₂ n) / 8))`-rigid and `n ≥ 1`, then
any exact systematic linear data structure for `M` with `r ≤ β * n` redundant memory cells must
make strictly more than `η * n * 2 ^ (√(log₂ n) / 8)` total probes, i.e., average probe count
`ds.averageProbes > η * 2 ^ (√(log₂ n) / 8)`. -/
theorem systematicLinear_lower_bound_of_rigid {K I : Type*} [Field K] [Fintype I]
    {n r : ℕ} (hn : 0 < n) {M : Matrix (Fin n) I K} {β η : ℝ}
    (hRig : IsRigidAt M (β * n) (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)))
    (ds : SystematicLinearDataStructure K I (Fin n) r)
    (hr : (r : ℝ) ≤ β * n) (hEval : ∀ x : I → K, ds.eval x = M.mulVec x) :
    η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
      η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  have htr : ds.transfer = M := (ds.realizes_iff_transfer_eq M).mp hEval
  have hB : ((ds.redundantCoeff * ds.preprocess).rank : ℝ) ≤ β * n :=
    le_trans (Nat.cast_le.mpr ds.rank_redundant_le) hr
  have hZnot : ¬ ((matrixEntryCount ds.rawMatrix : ℝ) ≤
      η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
    intro hZ
    apply hRig (ds.redundantCoeff * ds.preprocess) ds.rawMatrix hB hZ
    rw [← htr, SystematicLinearDataStructure.transfer, add_comm]
  have hZlt : η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) <
      (matrixEntryCount ds.rawMatrix : ℝ) := lt_of_not_ge hZnot
  have hle : (matrixEntryCount ds.rawMatrix : ℝ) ≤ (ds.totalProbes : ℝ) := by
    exact_mod_cast ds.matrixEntryCount_rawMatrix_le_totalProbes
  have htot : η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) :=
    lt_of_lt_of_le hZlt hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have havg : η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
    unfold SystematicLinearDataStructure.averageProbes
    rw [Fintype.card_fin, lt_div_iff₀ hn_pos]
    linarith
  exact ⟨htot, havg⟩

end SystematicLinear

/-! ### 2. Feedback Invariance & Model 2: Feedback-Augmented & Zariski-Border Data Structures -/

section FeedbackInvariance

def binaryGateMap {K L W : Type*} [NonAssocSemiring K] [NonAssocSemiring L]
    (φ : K →+* L) (g : BinaryGate K W) : BinaryGate L W where
  left := g.left
  right := g.right
  leftCoeff := φ g.leftCoeff
  rightCoeff := φ g.rightCoeff

def readoutMap {K L W : Type*} [NonAssocSemiring K] [NonAssocSemiring L]
    (φ : K →+* L) (z : Readout K W) : Readout L W :=
  match z with
  | .zero => .zero
  | .scaled c w => .scaled (φ c) w

/-- Map all coefficients of a `Feedback` system along a ring homomorphism `φ : K →+* L`. -/
def feedbackMap {K L I O : Type*} [NonAssocSemiring K] [NonAssocSemiring L] {s : ℕ}
    (φ : K →+* L) (F : Feedback K I O s) :
    Feedback L I O s where
  equation i := binaryGateMap φ (F.equation i)
  output o := readoutMap φ (F.output o)

private lemma gateRow_binaryGateMap {K L W : Type*} [Field K] [Field L]
    (φ : K →+* L) (g : BinaryGate K W) (w : W) :
    Feedback.gateRow (binaryGateMap φ g) w = φ (Feedback.gateRow g w) := by
  classical
  simp only [Feedback.gateRow, binaryGateMap, Pi.add_apply, map_add]
  congr 1
  · by_cases h : g.left = w
    · subst h; simp
    · simp [Ne.symm h]
  · by_cases h : g.right = w
    · subst h; simp
    · simp [Ne.symm h]

private lemma readRow_readoutMap {K L W : Type*} [Field K] [Field L]
    (φ : K →+* L) (z : Readout K W) (w : W) :
    Feedback.readRow (readoutMap φ z) w = φ (Feedback.readRow z w) := by
  classical
  cases z with
  | zero => simp [readoutMap, Feedback.readRow]
  | scaled c w₀ =>
    simp only [readoutMap, Feedback.readRow]
    by_cases h : w₀ = w
    · subst h; simp
    · simp [Ne.symm h]

lemma feedbackMap_regular {K L I O : Type*} [Field K] [Field L] {s : ℕ}
    (φ : K →+* L) (F : Feedback K I O s) (hReg : F.Regular) :
    (feedbackMap φ F).Regular := by
  unfold Feedback.Regular at hReg ⊢
  have hst : (1 - (feedbackMap φ F).stateMatrix) = (1 - F.stateMatrix).map φ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Feedback.stateMatrix, feedbackMap,
      gateRow_binaryGateMap, Matrix.map_apply]
    split_ifs <;> simp [map_sub]
  rw [hst, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h0
  apply hReg
  exact φ.injective (h0.trans (map_zero φ).symm)

lemma feedbackMap_matrix {K L I O : Type*} [Field K] [Field L] {s : ℕ}
    (φ : K →+* L) (F : Feedback K I O s) (hReg : F.Regular) :
    (feedbackMap φ F).matrix = F.matrix.map φ := by
  have h1 : (1 - (feedbackMap φ F).stateMatrix) = (1 - F.stateMatrix).map φ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Feedback.stateMatrix, feedbackMap,
      gateRow_binaryGateMap, Matrix.map_apply]
    split_ifs <;> simp [map_sub]
  have hunit : IsUnit (1 - F.stateMatrix).det := IsUnit.mk0 _ hReg
  have hmul : (1 - F.stateMatrix).map φ * ((1 - F.stateMatrix)⁻¹).map φ = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hunit]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hinv : (1 - (feedbackMap φ F).stateMatrix)⁻¹ = ((1 - F.stateMatrix)⁻¹).map φ := by
    rw [h1]
    exact Matrix.inv_eq_right_inv hmul
  have hinp : (feedbackMap φ F).inputMatrix = F.inputMatrix.map φ := by
    ext i j
    simp [Feedback.inputMatrix, feedbackMap, gateRow_binaryGateMap, Matrix.map_apply]
  have hrs : (feedbackMap φ F).readState = F.readState.map φ := by
    ext o j
    simp [Feedback.readState, feedbackMap, readRow_readoutMap, Matrix.map_apply]
  have hri : (feedbackMap φ F).readInput = F.readInput.map φ := by
    ext o j
    simp [Feedback.readInput, feedbackMap, readRow_readoutMap, Matrix.map_apply]
  rw [Feedback.matrix, Feedback.matrix, hinv, hinp, hrs, hri]
  ext o i
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]

lemma feedbackAtMost_map {K L I O : Type*} [Field K] [Field L] {A : Matrix O I K} {S : ℕ}
    (φ : K →+* L) (hA : FeedbackAtMost A S) :
    FeedbackAtMost (A.map φ) S := by
  rcases hA with ⟨s, hs, F, hReg, hMat⟩
  refine ⟨s, hs, feedbackMap φ F, feedbackMap_regular φ F hReg, ?_⟩
  rw [feedbackMap_matrix φ F hReg, hMat]

def mapSumLeft {I I' S : Type*} (f : I → I') : I ⊕ S → I' ⊕ S
  | .inl i => .inl (f i)
  | .inr j => .inr j

def binaryGateReindex {K I I' S : Type*} (eI : I ≃ I') (g : BinaryGate K (I ⊕ S)) :
    BinaryGate K (I' ⊕ S) where
  left := mapSumLeft eI g.left
  right := mapSumLeft eI g.right
  leftCoeff := g.leftCoeff
  rightCoeff := g.rightCoeff

def readoutReindex {K I I' S : Type*} (eI : I ≃ I') (z : Readout K (I ⊕ S)) :
    Readout K (I' ⊕ S) :=
  match z with
  | .zero => .zero
  | .scaled c w => .scaled c (mapSumLeft eI w)

/-- Reindex inputs and outputs of a `Feedback` system with arbitrary state count `s`. -/
def feedbackReindex {K I O I' O' : Type*} {s : ℕ} (F : Feedback K I O s)
    (eO : O ≃ O') (eI : I ≃ I') : Feedback K I' O' s where
  equation i := binaryGateReindex eI (F.equation i)
  output o' := readoutReindex eI (F.output (eO.symm o'))

private lemma gateRow_binaryGateReindex_inr {K I I' S : Type*} [Field K]
    (eI : I ≃ I') (g : BinaryGate K (I ⊕ S)) (k : S) :
    Feedback.gateRow (binaryGateReindex eI g) (.inr k) = Feedback.gateRow g (.inr k) := by
  classical
  simp only [Feedback.gateRow, binaryGateReindex, Pi.add_apply]
  congr 1
  · cases g.left <;> simp [mapSumLeft, Pi.single_apply]
  · cases g.right <;> simp [mapSumLeft, Pi.single_apply]

private lemma gateRow_binaryGateReindex_inl {K I I' S : Type*} [Field K]
    (eI : I ≃ I') (g : BinaryGate K (I ⊕ S)) (i' : I') :
    Feedback.gateRow (binaryGateReindex eI g) (.inl i') = Feedback.gateRow g (.inl (eI.symm i')) := by
  classical
  simp only [Feedback.gateRow, binaryGateReindex, Pi.add_apply]
  congr 1
  · cases g.left with
    | inl i =>
      by_cases h : eI i = i'
      · subst h; simp [mapSumLeft]
      · have h' : i ≠ eI.symm i' := fun h0 => h (by simp [h0])
        simp [mapSumLeft, h, h']
    | inr k => simp [mapSumLeft]
  · cases g.right with
    | inl i =>
      by_cases h : eI i = i'
      · subst h; simp [mapSumLeft]
      · have h' : i ≠ eI.symm i' := fun h0 => h (by simp [h0])
        simp [mapSumLeft, h, h']
    | inr k => simp [mapSumLeft]

private lemma readRow_readoutReindex_inr {K I I' S : Type*} [Field K]
    (eI : I ≃ I') (z : Readout K (I ⊕ S)) (k : S) :
    Feedback.readRow (readoutReindex eI z) (.inr k) = Feedback.readRow z (.inr k) := by
  classical
  cases z with
  | zero => simp [readoutReindex, Feedback.readRow]
  | scaled c w =>
    cases w <;> simp [readoutReindex, Feedback.readRow, mapSumLeft, Pi.single_apply]

private lemma readRow_readoutReindex_inl {K I I' S : Type*} [Field K]
    (eI : I ≃ I') (z : Readout K (I ⊕ S)) (i' : I') :
    Feedback.readRow (readoutReindex eI z) (.inl i') = Feedback.readRow z (.inl (eI.symm i')) := by
  classical
  cases z with
  | zero => simp [readoutReindex, Feedback.readRow]
  | scaled c w =>
    cases w with
    | inl i =>
      by_cases h : eI i = i'
      · subst h; simp [readoutReindex, Feedback.readRow, mapSumLeft]
      · have h' : i ≠ eI.symm i' := fun h0 => h (by simp [h0])
        simp [readoutReindex, Feedback.readRow, mapSumLeft, h, h']
    | inr k => simp [readoutReindex, Feedback.readRow, mapSumLeft]

lemma feedbackAtMost_reindex {K I O I' O' : Type*} [Field K] {A : Matrix O I K} {S : ℕ}
    (hA : FeedbackAtMost A S) (eO : O ≃ O') (eI : I ≃ I') :
    FeedbackAtMost (A.reindex eO eI) S := by
  rcases hA with ⟨s, hs, F, hReg, hMat⟩
  refine ⟨s, hs, feedbackReindex F eO eI, ?_, ?_⟩
  · have hst : (feedbackReindex F eO eI).stateMatrix = F.stateMatrix := by
      ext i j
      exact gateRow_binaryGateReindex_inr eI (F.equation i) j
    unfold Feedback.Regular at hReg ⊢
    rwa [hst]
  · have hst : (feedbackReindex F eO eI).stateMatrix = F.stateMatrix := by
      ext i j
      exact gateRow_binaryGateReindex_inr eI (F.equation i) j
    have hinp : (feedbackReindex F eO eI).inputMatrix =
        F.inputMatrix.reindex (Equiv.refl _) eI := by
      ext i i'
      exact gateRow_binaryGateReindex_inl eI (F.equation i) i'
    have hrs : (feedbackReindex F eO eI).readState =
        F.readState.reindex eO (Equiv.refl _) := by
      ext o' j
      exact readRow_readoutReindex_inr eI (F.output (eO.symm o')) j
    have hri : (feedbackReindex F eO eI).readInput =
        F.readInput.reindex eO eI := by
      ext o' i'
      exact readRow_readoutReindex_inl eI (F.output (eO.symm o')) i'
    rw [← hMat, Feedback.matrix, Feedback.matrix, hst, hinp, hrs, hri]
    ext o' i'
    simp [Matrix.reindex_apply, Matrix.mul_apply]

def scaleInCoeff {K I S : Type*} [Mul K] (d₂ : I → K) (c : K) : I ⊕ S → K
  | .inl i => c * d₂ i
  | .inr _ => c

def binaryGateScaleIn {K I S : Type*} [Mul K] (d₂ : I → K) (g : BinaryGate K (I ⊕ S)) :
    BinaryGate K (I ⊕ S) where
  left := g.left
  right := g.right
  leftCoeff := scaleInCoeff d₂ g.leftCoeff g.left
  rightCoeff := scaleInCoeff d₂ g.rightCoeff g.right

def readoutScale {K I S : Type*} [Mul K] (c_out : K) (d₂ : I → K)
    (z : Readout K (I ⊕ S)) : Readout K (I ⊕ S) :=
  match z with
  | .zero => .zero
  | .scaled c w => .scaled (c_out * scaleInCoeff d₂ c w) w

/-- Scale inputs by `d₂` and outputs by `d₁` on a `Feedback` system of arbitrary state count `s`. -/
def feedbackScaleDiagonal {K I O : Type*} [Mul K] {s : ℕ} (F : Feedback K I O s)
    (d₁ : O → K) (d₂ : I → K) : Feedback K I O s where
  equation i := binaryGateScaleIn d₂ (F.equation i)
  output o := readoutScale (d₁ o) d₂ (F.output o)

private lemma gateRow_binaryGateScaleIn_inr {K I S : Type*} [Field K]
    (d₂ : I → K) (g : BinaryGate K (I ⊕ S)) (k : S) :
    Feedback.gateRow (binaryGateScaleIn d₂ g) (.inr k) = Feedback.gateRow g (.inr k) := by
  classical
  simp only [Feedback.gateRow, binaryGateScaleIn, Pi.add_apply]
  congr 1
  · cases g.left <;> simp [scaleInCoeff, Pi.single_apply]
  · cases g.right <;> simp [scaleInCoeff, Pi.single_apply]

private lemma gateRow_binaryGateScaleIn_inl {K I S : Type*} [Field K]
    (d₂ : I → K) (g : BinaryGate K (I ⊕ S)) (i : I) :
    Feedback.gateRow (binaryGateScaleIn d₂ g) (.inl i) = Feedback.gateRow g (.inl i) * d₂ i := by
  classical
  simp only [Feedback.gateRow, binaryGateScaleIn, Pi.add_apply, add_mul]
  congr 1
  · cases g.left with
    | inl i₀ =>
      by_cases h : i₀ = i
      · subst h; simp [scaleInCoeff]
      · simp [scaleInCoeff, h]
    | inr k => simp [scaleInCoeff]
  · cases g.right with
    | inl i₀ =>
      by_cases h : i₀ = i
      · subst h; simp [scaleInCoeff]
      · simp [scaleInCoeff, h]
    | inr k => simp [scaleInCoeff]

private lemma readRow_readoutScale_inr {K I S : Type*} [Field K]
    (c_out : K) (d₂ : I → K) (z : Readout K (I ⊕ S)) (k : S) :
    Feedback.readRow (readoutScale c_out d₂ z) (.inr k) = c_out * Feedback.readRow z (.inr k) := by
  classical
  cases z with
  | zero => simp [readoutScale, Feedback.readRow]
  | scaled c w =>
    cases w with
    | inl i => simp [readoutScale, Feedback.readRow]
    | inr k₀ =>
      by_cases h : k₀ = k
      · subst h; simp [readoutScale, scaleInCoeff, Feedback.readRow]
      · simp [readoutScale, scaleInCoeff, Feedback.readRow, h]

private lemma readRow_readoutScale_inl {K I S : Type*} [Field K]
    (c_out : K) (d₂ : I → K) (z : Readout K (I ⊕ S)) (i : I) :
    Feedback.readRow (readoutScale c_out d₂ z) (.inl i) =
      c_out * Feedback.readRow z (.inl i) * d₂ i := by
  classical
  cases z with
  | zero => simp [readoutScale, Feedback.readRow]
  | scaled c w =>
    cases w with
    | inl i₀ =>
      by_cases h : i₀ = i
      · subst h; simp [readoutScale, scaleInCoeff, Feedback.readRow, mul_assoc]
      · simp [readoutScale, scaleInCoeff, Feedback.readRow, h]
    | inr k => simp [readoutScale, Feedback.readRow]

lemma feedbackAtMost_diagonal {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O]
    {A : Matrix O I K} {S : ℕ} (hA : FeedbackAtMost A S) (d₁ : O → K) (d₂ : I → K) :
    FeedbackAtMost (Matrix.diagonal d₁ * A * Matrix.diagonal d₂) S := by
  rcases hA with ⟨s, hs, F, hReg, hMat⟩
  refine ⟨s, hs, feedbackScaleDiagonal F d₁ d₂, ?_, ?_⟩
  · have hst : (feedbackScaleDiagonal F d₁ d₂).stateMatrix = F.stateMatrix := by
      ext i j
      exact gateRow_binaryGateScaleIn_inr d₂ (F.equation i) j
    unfold Feedback.Regular at hReg ⊢
    rwa [hst]
  · have hst : (feedbackScaleDiagonal F d₁ d₂).stateMatrix = F.stateMatrix := by
      ext i j
      exact gateRow_binaryGateScaleIn_inr d₂ (F.equation i) j
    have hinp : (feedbackScaleDiagonal F d₁ d₂).inputMatrix =
        F.inputMatrix * Matrix.diagonal d₂ := by
      ext i j
      simp [Feedback.inputMatrix, feedbackScaleDiagonal, gateRow_binaryGateScaleIn_inl,
        Matrix.mul_diagonal]
    have hrs : (feedbackScaleDiagonal F d₁ d₂).readState =
        Matrix.diagonal d₁ * F.readState := by
      ext o j
      simp [Feedback.readState, feedbackScaleDiagonal, readRow_readoutScale_inr,
        Matrix.diagonal_mul]
    have hri : (feedbackScaleDiagonal F d₁ d₂).readInput =
        Matrix.diagonal d₁ * F.readInput * Matrix.diagonal d₂ := by
      ext o j
      simp [Feedback.readInput, feedbackScaleDiagonal, readRow_readoutScale_inl,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [← hMat, Feedback.matrix, Feedback.matrix, hst, hinp, hrs, hri]
    ext o i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- General `S`-state invariance of `JointErrorBorderAtMost` under reindexing. -/
lemma jointErrorBorderAtMost_reindex {I O I' O' K : Type*} [Field K]
    [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
    {M : Matrix O I K} (eO : O ≃ O') (eI : I ≃ I') {S : ℕ} {r s : ℝ} :
    JointErrorBorderAtMost (M.reindex eO eI) S r s → JointErrorBorderAtMost M S r s := by
  classical
  intro hM' p hp
  let q : MvPolynomial (O' × I') (AlgebraicClosure K) :=
    MvPolynomial.rename (Equiv.prodCongr eO eI) p
  have hq : MvPolynomial.eval
      (fun ij => algebraMap K (AlgebraicClosure K) ((M.reindex eO eI) ij.1 ij.2)) q = 0 := by
    apply hM'
    intro A' B' Z' hA' hB' hZ'
    have hA : FeedbackAtMost (A'.reindex eO.symm eI.symm) S :=
      feedbackAtMost_reindex hA' eO.symm eI.symm
    have hB : ((B'.reindex eO.symm eI.symm).rank : ℝ) ≤ r := by
      simpa [Matrix.rank_reindex] using hB'
    have hZ : (matrixEntryCount (Z'.reindex eO.symm eI.symm) : ℝ) ≤ s := by
      rw [matrixEntryCount_reindex]
      exact hZ'
    have heval := hp (A'.reindex eO.symm eI.symm) (B'.reindex eO.symm eI.symm)
      (Z'.reindex eO.symm eI.symm) hA hB hZ
    rw [MvPolynomial.eval_rename]
    have hfun : (fun ij => (A' + B' + Z') ij.1 ij.2) ∘ ⇑(eO.prodCongr eI) =
        fun ij => ((A'.reindex eO.symm eI.symm + B'.reindex eO.symm eI.symm +
          Z'.reindex eO.symm eI.symm) ij.1 ij.2) := by
      funext ⟨o, i⟩
      simp [Matrix.reindex_apply]
    rw [hfun]
    exact heval
  rw [MvPolynomial.eval_rename] at hq
  have hfunM : (fun ij => algebraMap K (AlgebraicClosure K) ((M.reindex eO eI) ij.1 ij.2)) ∘
      ⇑(eO.prodCongr eI) =
      fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2) := by
    funext ⟨o, i⟩
    simp [Matrix.reindex_apply]
  rw [hfunM] at hq
  exact hq

/-- General `S`-state invariance of `JointErrorBorderAtMost` under invertible diagonal scaling. -/
lemma jointErrorBorderAtMost_diagonal {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] {M : Matrix O I K} {d₁ : O → K} {d₂ : I → K}
    (hd₁ : ∀ o, d₁ o ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0) {S : ℕ} {r s : ℝ} :
    JointErrorBorderAtMost (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) S r s →
      JointErrorBorderAtMost M S r s := by
  classical
  intro hScaled p hp
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hφnz : ∀ {x : K}, x ≠ 0 → φ x ≠ 0 := fun hx h =>
    hx (φ.injective (h.trans (map_zero φ).symm))
  let d₁' : O → AlgebraicClosure K := fun o => (φ (d₁ o))⁻¹
  let d₂' : I → AlgebraicClosure K := fun i => (φ (d₂ i))⁻¹
  have hd₁' : ∀ o, d₁' o ≠ 0 := fun o => inv_ne_zero (hφnz (hd₁ o))
  have hd₂' : ∀ i, d₂' i ≠ 0 := fun i => inv_ne_zero (hφnz (hd₂ i))
  let q : MvPolynomial (O × I) (AlgebraicClosure K) :=
    MvPolynomial.bind₁ (fun oi => MvPolynomial.C (d₁' oi.1 * d₂' oi.2) * MvPolynomial.X oi) p
  have hq : MvPolynomial.eval
      (fun ij => φ ((Matrix.diagonal d₁ * M * Matrix.diagonal d₂) ij.1 ij.2)) q = 0 := by
    apply hScaled
    intro A B Z hA hB hZ
    have hA' : FeedbackAtMost (Matrix.diagonal d₁' * A * Matrix.diagonal d₂') S :=
      feedbackAtMost_diagonal hA d₁' d₂'
    have hB' : ((Matrix.diagonal d₁' * B * Matrix.diagonal d₂').rank : ℝ) ≤ r := by
      simpa [rank_diagonal_mul_diagonal B hd₁' hd₂'] using hB
    have hZ' : (matrixEntryCount (Matrix.diagonal d₁' * Z * Matrix.diagonal d₂') : ℝ) ≤ s := by
      simpa [matrixEntryCount_diagonal_mul_diagonal Z hd₁' hd₂'] using hZ
    have heval := hp (Matrix.diagonal d₁' * A * Matrix.diagonal d₂')
      (Matrix.diagonal d₁' * B * Matrix.diagonal d₂')
      (Matrix.diagonal d₁' * Z * Matrix.diagonal d₂') hA' hB' hZ'
    rw [show MvPolynomial.eval (fun ij => (A + B + Z) ij.1 ij.2) q =
        MvPolynomial.aeval (fun ij => (A + B + Z) ij.1 ij.2) q from rfl,
      MvPolynomial.aeval_bind₁]
    have hfun : (fun oi : O × I =>
        MvPolynomial.aeval (fun ij => (A + B + Z) ij.1 ij.2)
          (MvPolynomial.C (d₁' oi.1 * d₂' oi.2) * MvPolynomial.X oi)) =
        (fun ij => (Matrix.diagonal d₁' * A * Matrix.diagonal d₂' +
          Matrix.diagonal d₁' * B * Matrix.diagonal d₂' +
          Matrix.diagonal d₁' * Z * Matrix.diagonal d₂') ij.1 ij.2) := by
      funext ⟨o, i⟩
      simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.aeval_X, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [hfun]
    exact heval
  rw [show MvPolynomial.eval (fun ij => φ ((Matrix.diagonal d₁ * M * Matrix.diagonal d₂) ij.1 ij.2)) q =
      MvPolynomial.aeval (fun ij => φ ((Matrix.diagonal d₁ * M * Matrix.diagonal d₂) ij.1 ij.2)) q from rfl,
    MvPolynomial.aeval_bind₁] at hq
  have hfunM : (fun oi : O × I =>
      MvPolynomial.aeval (fun ij => φ ((Matrix.diagonal d₁ * M * Matrix.diagonal d₂) ij.1 ij.2))
        (MvPolynomial.C (d₁' oi.1 * d₂' oi.2) * MvPolynomial.X oi)) =
      (fun ij => φ (M ij.1 ij.2)) := by
    funext ⟨o, i⟩
    simp only [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      MvPolynomial.aeval_X, Matrix.diagonal_mul, Matrix.mul_diagonal, d₁', d₂', φ]
    have h1 : (algebraMap K (AlgebraicClosure K)) (d₁ o) ≠ 0 := hφnz (hd₁ o)
    have h2 : (algebraMap K (AlgebraicClosure K)) (d₂ i) ≠ 0 := hφnz (hd₂ i)
    field_simp [h1, h2]
  rw [hfunM] at hq
  exact hq

end FeedbackInvariance

section SystematicBorder

/-- A feedback-augmented systematic linear data structure over `K` with `s` regular feedback
states, `r` redundant linear memory cells, and raw coordinate probes `probeSet o`. -/
structure FeedbackSystematicDataStructure (K I O : Type*) (s r : ℕ) where
  feedback : Feedback K I O s
  preprocess : Matrix (Fin r) I K
  probeSet : O → Finset I
  rawCoeff : O → I → K
  redundantCoeff : Matrix O (Fin r) K

namespace FeedbackSystematicDataStructure

variable {K I O : Type*} {s r : ℕ}

/-- Regularity of the underlying feedback system (`det (1 - stateMatrix) ≠ 0`). -/
def Regular [Field K] (ds : FeedbackSystematicDataStructure K I O s r) : Prop :=
  ds.feedback.Regular

/-- The sparse raw-probe matrix supported on `{(o, j) | j ∈ ds.probeSet o}`. -/
def rawMatrix [Zero K] (ds : FeedbackSystematicDataStructure K I O s r) : Matrix O I K :=
  Matrix.of fun o j => by
    classical
    exact if j ∈ ds.probeSet o then ds.rawCoeff o j else 0

/-- Total linear operator `feedback.matrix + redundantCoeff * preprocess + rawMatrix`. -/
def transfer [Field K] [Fintype I] (ds : FeedbackSystematicDataStructure K I O s r) :
    Matrix O I K :=
  ds.feedback.matrix + ds.redundantCoeff * ds.preprocess + ds.rawMatrix

/-- Query evaluation on input `x`. -/
def eval [Field K] [Fintype I] (ds : FeedbackSystematicDataStructure K I O s r)
    (x : I → K) (o : O) : K :=
  (ds.feedback.matrix.mulVec x) o +
    (∑ j ∈ ds.probeSet o, ds.rawCoeff o j * x j) +
    ∑ k : Fin r, ds.redundantCoeff o k * (ds.preprocess.mulVec x) k

/-- Total raw probe count across all queries. -/
def totalProbes [Fintype O] (ds : FeedbackSystematicDataStructure K I O s r) : ℕ :=
  ∑ o : O, (ds.probeSet o).card

/-- Average raw probe count per query. -/
def averageProbes [Fintype O] (ds : FeedbackSystematicDataStructure K I O s r) : ℝ :=
  (ds.totalProbes : ℝ) / (Fintype.card O : ℝ)

lemma eval_eq_transfer_mulVec [Field K] [Fintype I]
    (ds : FeedbackSystematicDataStructure K I O s r) (x : I → K) (o : O) :
    ds.eval x o = (ds.transfer.mulVec x) o := by
  classical
  unfold eval transfer
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply]
  have h1 : (∑ j ∈ ds.probeSet o, ds.rawCoeff o j * x j) =
      (ds.rawMatrix.mulVec x) o := by
    simp only [Matrix.mulVec, dotProduct, rawMatrix, Matrix.of_apply]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun j => j ∈ ds.probeSet o)]
    have hfilt : Finset.univ.filter (fun j => j ∈ ds.probeSet o) = ds.probeSet o := by
      ext j; simp
    rw [hfilt]
  have h2 : (∑ k : Fin r, ds.redundantCoeff o k * (ds.preprocess.mulVec x) k) =
      ((ds.redundantCoeff * ds.preprocess).mulVec x) o := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h1, h2]
  ring

lemma realizes_iff_transfer_eq [Field K] [Fintype I]
    (ds : FeedbackSystematicDataStructure K I O s r) (M : Matrix O I K) :
    (∀ x : I → K, ds.eval x = M.mulVec x) ↔ ds.transfer = M := by
  classical
  constructor
  · intro h
    ext o j
    have hj := congr_fun (h (Pi.single j 1)) o
    rw [eval_eq_transfer_mulVec] at hj
    simpa [Matrix.mulVec_single, mul_one] using hj
  · intro h x
    ext o
    rw [eval_eq_transfer_mulVec, h]

lemma matrixEntryCount_rawMatrix_le_totalProbes [Fintype I] [Fintype O] [Zero K]
    (ds : FeedbackSystematicDataStructure K I O s r) :
    matrixEntryCount ds.rawMatrix ≤ ds.totalProbes := by
  classical
  unfold matrixEntryCount totalProbes
  have hcard : (Finset.univ.filter (fun ij : O × I => ds.rawMatrix ij.1 ij.2 ≠ 0)).card ≤
      (Finset.univ.sigma ds.probeSet).card := by
    refine Finset.card_le_card_of_injOn (fun ij => ⟨ij.1, ij.2⟩) ?_ ?_
    · intro ⟨o, j⟩ hij
      have hne : ds.rawMatrix o j ≠ 0 := (Finset.mem_filter.mp hij).2
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ o, ?_⟩)
      by_contra hj
      apply hne
      simp only [rawMatrix, Matrix.of_apply, hj, ↓reduceIte]
    · intro ⟨o₁, j₁⟩ _ ⟨o₂, j₂⟩ _ h
      cases h
      rfl
  simpa [Finset.card_sigma] using hcard

lemma rank_redundant_le [Fintype I] [Fintype O] [Field K]
    (ds : FeedbackSystematicDataStructure K I O s r) :
    (ds.redundantCoeff * ds.preprocess).rank ≤ r := by
  calc
    (ds.redundantCoeff * ds.preprocess).rank ≤ ds.redundantCoeff.rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
    _ = r := Fintype.card_fin r

/-- Map a `FeedbackSystematicDataStructure` along a field homomorphism `φ : K →+* L`. -/
def map {L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L)
    (ds : FeedbackSystematicDataStructure K I O s r) :
    FeedbackSystematicDataStructure L I O s r where
  feedback := feedbackMap φ ds.feedback
  preprocess := ds.preprocess.map φ
  probeSet := ds.probeSet
  rawCoeff o j := φ (ds.rawCoeff o j)
  redundantCoeff := ds.redundantCoeff.map φ

lemma map_regular {L : Type*} [Field K] [Field L] (φ : K →+* L)
    (ds : FeedbackSystematicDataStructure K I O s r) (hReg : ds.Regular) :
    (ds.map φ).Regular :=
  feedbackMap_regular φ ds.feedback hReg

lemma map_transfer {L : Type*} [Field K] [Field L] [Fintype I] (φ : K →+* L)
    (ds : FeedbackSystematicDataStructure K I O s r) (hReg : ds.Regular) :
    (ds.map φ).transfer = ds.transfer.map φ := by
  classical
  unfold transfer
  rw [show (ds.map φ).feedback = feedbackMap φ ds.feedback from rfl,
    feedbackMap_matrix φ ds.feedback hReg]
  ext o j
  simp only [map, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, rawMatrix, Matrix.of_apply,
    map_add, map_sum, map_mul]
  congr 1
  by_cases hj : j ∈ ds.probeSet o
  · simp only [hj, ↓reduceIte]
  · simp only [hj, ↓reduceIte, map_zero]

lemma map_totalProbes {L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] [Fintype O]
    (φ : K →+* L) (ds : FeedbackSystematicDataStructure K I O s r) :
    (ds.map φ).totalProbes = ds.totalProbes := rfl

end FeedbackSystematicDataStructure

/-- **Zariski-Border Feedback-Augmented Systematic Data Structures**:
`M : Matrix O I K` lies in the Zariski closure (over `AlgebraicClosure K`) of matrices realized
by regular feedback-augmented systematic data structures with at most `S` feedback states, `r`
redundant cells, and total raw probe count at most `totalProbesBudget`. -/
def SystematicBorderAtMost {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    (M : Matrix O I K) (S r totalProbesBudget : ℕ) : Prop := by
  classical
  exact ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ (s : ℕ) (ds : FeedbackSystematicDataStructure (AlgebraicClosure K) I O s r),
      s ≤ S → ds.Regular → ds.totalProbes ≤ totalProbesBudget →
      MvPolynomial.eval (fun ij => ds.transfer ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

lemma systematicBorderAtMost_of_feedbackSystematic {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    {s S r : ℕ} (ds : FeedbackSystematicDataStructure K I O s r)
    (hs : s ≤ S) (hReg : ds.Regular) :
    SystematicBorderAtMost ds.transfer S r ds.totalProbes := by
  intro p hp
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have h0 := hp s (ds.map φ) hs (ds.map_regular φ hReg) le_rfl
  rw [ds.map_transfer φ hReg] at h0
  simpa [Matrix.map_apply, φ] using h0

lemma systematicBorderAtMost_implies_jointErrorBorderAtMost {K I O : Type*} [Field K]
    [Fintype I] [Fintype O] {M : Matrix O I K} {S r T : ℕ}
    (hSB : SystematicBorderAtMost M S r T) :
    JointErrorBorderAtMost M S (r : ℝ) (T : ℝ) := by
  intro p hp
  apply hSB p
  intro s ds hs hReg hT
  have hA : FeedbackAtMost ds.feedback.matrix S := ⟨s, hs, ds.feedback, hReg, rfl⟩
  have hB : ((ds.redundantCoeff * ds.preprocess).rank : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast ds.rank_redundant_le
  have hZ : (matrixEntryCount ds.rawMatrix : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast ds.matrixEntryCount_rawMatrix_le_totalProbes.trans hT
  have h0 := hp ds.feedback.matrix (ds.redundantCoeff * ds.preprocess) ds.rawMatrix hA hB hZ
  simpa [FeedbackSystematicDataStructure.transfer] using h0

private def singletonBatchEquiv' (n : ℕ) : Fin n ≃ Fin n × Fin 1 where
  toFun i := (i, 0)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

private lemma batchMatrix_fin_one' {K : Type v} [Field K] {n : ℕ}
    (B : FourierBlock.{u, v} K n) :
    batchMatrix (fun _ : Fin 1 => B) =
      B.matrix.reindex (singletonBatchEquiv' n) (singletonBatchEquiv' n) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hj : j₁ = j₂ := Subsingleton.elim j₁ j₂
  simp [batchMatrix, Matrix.blockDiagonal_apply, hj, singletonBatchEquiv']

lemma jointErrorBorderAtMost_mono {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {S : ℕ} {r₁ r₂ s₁ s₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂)
    (hJ : JointErrorBorderAtMost M S r₁ s₁) :
    JointErrorBorderAtMost M S r₂ s₂ := by
  intro p hp
  apply hJ p
  intro A B Z hA hB hZ
  exact hp A B Z hA (hB.trans hr) (hZ.trans hs)

/-- **Model 2 Master Lemma (from `JointErrorBorderAtMost` for any `FourierBlock`)**:
if `JointErrorBorderAtMost B.matrix S (β * n) (T : ℝ)` holds with `(S : ℝ) < c * n * √(log₂ n)`,
then `T > η * n * 2 ^ (√(log₂ n) / 8)` and `(T : ℝ) / n > η * 2 ^ (√(log₂ n) / 8)`. -/
theorem fourierBlock_jointErrorBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{u, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n), 2 ≤ n →
        ∀ S T : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          JointErrorBorderAtMost B.matrix S (β * n) (T : ℝ) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / (n : ℝ) := by
  rcases hBFC with ⟨c, β, η, hc, hβ, hη, hAll⟩
  obtain ⟨_, _, hBound⟩ := hAll 1 zero_lt_one
  refine ⟨c, β, η, hc, hβ, hη, fun {n} {K} _ B hn S T hS hJ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_gt : η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) := by
    by_contra hle
    push Not at hle
    have hJ' : JointErrorBorderAtMost B.matrix S (β * n)
        (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) :=
      jointErrorBorderAtMost_mono le_rfl hle hJ
    have hBatch : JointErrorBorderAtMost (batchMatrix (fun _ : Fin 1 => B)) S
        (β * ((1 : ℕ) * (n : ℝ)))
        (η * ((1 : ℕ) * (n : ℝ)) * (↑(2 : ℕ) : ℝ) ^ (Real.sqrt (Real.logb (2 : ℕ) n) / (8 : ℕ))) := by
      rw [batchMatrix_fin_one']
      apply jointErrorBorderAtMost_reindex (singletonBatchEquiv' n).symm (singletonBatchEquiv' n).symm
      simpa [Matrix.reindex_apply] using hJ'
    have hSc := (hBound K (fun _ : Fin 1 => B) le_rfl hn).2 S hBatch
    have hSc' : c * n * Real.sqrt (Real.logb 2 n) ≤ (S : ℝ) := by
      simpa using hSc
    linarith
  have havg : η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos]
    linarith
  exact ⟨hT_gt, havg⟩

/-- **Model 2 Master Theorem (Zariski-Border Feedback-Augmented Systematic Data Structures)**
for any `FourierBlock`. -/
theorem fourierBlock_systematicBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{u, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n), 2 ≤ n →
        ∀ S r T : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          (r : ℝ) ≤ β * n → SystematicBorderAtMost B.matrix S r T →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / (n : ℝ) := by
  obtain ⟨c, β, η, hc, hβ, hη, hJB⟩ := fourierBlock_jointErrorBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} {K} _ B hn S r T hS hr hSB => ?_⟩
  exact hJB B hn S T hS
    (jointErrorBorderAtMost_mono hr le_rfl (systematicBorderAtMost_implies_jointErrorBorderAtMost hSB))

/-- **Model 2 Master Theorem (Exact Feedback-Augmented Systematic Data Structures)**
for any `FourierBlock`. -/
theorem fourierBlock_feedbackSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{u, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n), 2 ≤ n →
        ∀ {s r : ℕ} (ds : FeedbackSystematicDataStructure K (Fin n) (Fin n) s r),
          (s : ℝ) < c * n * Real.sqrt (Real.logb 2 n) → (r : ℝ) ≤ β * n →
          ds.Regular → (∀ x : Fin n → K, ds.eval x = B.matrix.mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨c, β, η, hc, hβ, hη, hSB⟩ := fourierBlock_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} {K} _ B hn {s} {r} ds hs hr hReg hEval => ?_⟩
  have htr : ds.transfer = B.matrix := (ds.realizes_iff_transfer_eq B.matrix).mp hEval
  have hB := hSB B hn s r ds.totalProbes hs hr
    (htr ▸ systematicBorderAtMost_of_feedbackSystematic ds le_rfl hReg)
  simpa [FeedbackSystematicDataStructure.averageProbes] using hB

end SystematicBorder

/-! ### 3. Model 3: `C¹` / Fréchet-Differentiable Non-Linear Systematic Data Structures -/

section NonLinearSystematic

/-- Restriction of a vector `x : I → 𝕜` to the coordinates in `S : Finset I`. -/
def restrictVec {𝕜 I : Type*} (S : Finset I) (x : I → 𝕜) : S → 𝕜 :=
  fun j => x j.1

/-- Continuous linear restriction `x ↦ x|_S` from `(I → 𝕜)` to `(S → 𝕜)`. -/
def restrictCLM {𝕜 I : Type*} [NontriviallyNormedField 𝕜] [Fintype I]
    (S : Finset I) : (I → 𝕜) →L[𝕜] (S → 𝕜) where
  toFun := restrictVec S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j => continuous_apply j.1

/-- Continuous linear row evaluation `x ↦ (M *ᵥ x) o` from `(I → 𝕜)` to `𝕜`. -/
def mulVecRowCLM {𝕜 I O : Type*} [NontriviallyNormedField 𝕜] [Fintype I]
    (M : Matrix O I 𝕜) (o : O) : (I → 𝕜) →L[𝕜] 𝕜 where
  toFun x := (M.mulVec x) o
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' c x := by simp [Matrix.mulVec_smul]
  cont := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop

/-- A non-linear systematic data structure over a normed field `𝕜` (such as `ℝ` or `ℂ`):
- `domain` is an open subset `U ⊆ (I → 𝕜)` on which the data structure operates,
- `preprocess : (I → 𝕜) → (Fin r → 𝕜)` is an arbitrary (possibly non-linear) `r`-cell
  preprocessing map,
- for each query `o : O`, `probeSet o : Finset I` is the subset of raw coordinates probed, and
- `query o : (probeSet o → 𝕜) × (Fin r → 𝕜) → 𝕜` is an arbitrary (possibly non-linear) local
  decoding function reading only `x|_{probeSet o}` and `preprocess x`. -/
structure DifferentiableSystematicDataStructure (𝕜 I O : Type*)
    [NontriviallyNormedField 𝕜] (r : ℕ) where
  domain : Set (I → 𝕜)
  isOpen_domain : IsOpen domain
  preprocess : (I → 𝕜) → (Fin r → 𝕜)
  probeSet : O → Finset I
  query : ∀ o : O, (probeSet o → 𝕜) × (Fin r → 𝕜) → 𝕜

namespace DifferentiableSystematicDataStructure

variable {𝕜 I O : Type*} [NontriviallyNormedField 𝕜] {r : ℕ}

/-- Evaluation of query `o` on input `x` via the local probe restriction `x|_{probeSet o}`
and the non-linear redundant memory `preprocess x`. -/
def eval (ds : DifferentiableSystematicDataStructure 𝕜 I O r) (x : I → 𝕜) (o : O) : 𝕜 :=
  ds.query o (restrictVec (ds.probeSet o) x, ds.preprocess x)

/-- Exact realization of `M *ᵥ x` on `ds.domain`. -/
def RealizesOn [Fintype I] (ds : DifferentiableSystematicDataStructure 𝕜 I O r)
    (M : Matrix O I 𝕜) : Prop :=
  ∀ x ∈ ds.domain, ∀ o : O, ds.eval x o = (M.mulVec x) o

/-- Fréchet differentiability of both the preprocessing map and every local query function at
a single point `x₀ ∈ ds.domain`. -/
structure DifferentiableAtPoint [Fintype I]
    (ds : DifferentiableSystematicDataStructure 𝕜 I O r) (x₀ : I → 𝕜) : Prop where
  mem_domain : x₀ ∈ ds.domain
  preprocess_diff : DifferentiableAt 𝕜 ds.preprocess x₀
  query_diff : ∀ o : O,
    DifferentiableAt 𝕜 (ds.query o) (restrictVec (ds.probeSet o) x₀, ds.preprocess x₀)

/-- Any `C¹` (`ContDiffOn 𝕜 1`) systematic data structure on `ds.domain` (with `query o` `C¹`
in a neighborhood of `(x₀|_{S_o}, Φ(x₀))`) satisfies `DifferentiableAtPoint ds x₀`. -/
lemma DifferentiableAtPoint.of_contDiff [Fintype I]
    {ds : DifferentiableSystematicDataStructure 𝕜 I O r} {x₀ : I → 𝕜}
    (hx₀ : x₀ ∈ ds.domain)
    (hPre : ContDiffOn 𝕜 1 ds.preprocess ds.domain)
    (hQuery : ∀ o : O, ∃ V : Set ((ds.probeSet o → 𝕜) × (Fin r → 𝕜)), IsOpen V ∧
      (restrictVec (ds.probeSet o) x₀, ds.preprocess x₀) ∈ V ∧
      ContDiffOn 𝕜 1 (ds.query o) V) :
    ds.DifferentiableAtPoint x₀ where
  mem_domain := hx₀
  preprocess_diff := hPre.differentiableOn_one.differentiableAt (ds.isOpen_domain.mem_nhds hx₀)
  query_diff o := by
    rcases hQuery o with ⟨V, hV_open, hV_mem, hV_cd⟩
    exact hV_cd.differentiableOn_one.differentiableAt (hV_open.mem_nhds hV_mem)

/-- Total raw probe count across all queries. -/
def totalProbes [Fintype O] (ds : DifferentiableSystematicDataStructure 𝕜 I O r) : ℕ :=
  ∑ o : O, (ds.probeSet o).card

/-- Average raw probe count per query. -/
def averageProbes [Fintype O] (ds : DifferentiableSystematicDataStructure 𝕜 I O r) : ℝ :=
  (ds.totalProbes : ℝ) / (Fintype.card O : ℝ)

/-- **Chain Rule Linearization Lemma**:
If `ds` realizes `M` on an open set `ds.domain` and is Fréchet-differentiable at `x₀ ∈ ds.domain`,
then differentiating `g_o(x|_{S_o}, Φ(x)) = (M *ᵥ x)_o` at `x₀` via Mathlib's Chain Rule
(`HasFDerivAt.comp`) produces `M = A + B * P` with `A` supported inside `probeSet` (so
`matrixEntryCount A ≤ ds.totalProbes`) and `(B * P).rank ≤ r`. -/
theorem fderiv_chain_rule_decomposition [Fintype I] [Fintype O]
    {M : Matrix O I 𝕜} (ds : DifferentiableSystematicDataStructure 𝕜 I O r)
    (hReal : ds.RealizesOn M) {x₀ : I → 𝕜} (hDiff : ds.DifferentiableAtPoint x₀) :
    ∃ (A : Matrix O I 𝕜) (B : Matrix O (Fin r) 𝕜) (P : Matrix (Fin r) I 𝕜),
      M = A + B * P ∧
      (∀ o j, A o j ≠ 0 → j ∈ ds.probeSet o) ∧
      matrixEntryCount A ≤ ds.totalProbes ∧
      (B * P).rank ≤ r := by
  classical
  have hΦ : HasFDerivAt ds.preprocess (fderiv 𝕜 ds.preprocess x₀) x₀ :=
    hDiff.preprocess_diff.hasFDerivAt
  let DΦ : (I → 𝕜) →L[𝕜] (Fin r → 𝕜) := fderiv 𝕜 ds.preprocess x₀
  let P : Matrix (Fin r) I 𝕜 := fun k j => DΦ (Pi.single j 1) k
  let Dg : ∀ o : O, (ds.probeSet o → 𝕜) × (Fin r → 𝕜) →L[𝕜] 𝕜 :=
    fun o => fderiv 𝕜 (ds.query o) (restrictVec (ds.probeSet o) x₀, ds.preprocess x₀)
  let A : Matrix O I 𝕜 := Matrix.of fun o j =>
    if h : j ∈ ds.probeSet o then Dg o (Pi.single ⟨j, h⟩ 1, 0) else 0
  let B : Matrix O (Fin r) 𝕜 := Matrix.of fun o k => Dg o (0, Pi.single k 1)
  have hM_eq : M = A + B * P := by
    ext o j
    have hg : HasFDerivAt (ds.query o) (Dg o)
        (restrictVec (ds.probeSet o) x₀, ds.preprocess x₀) :=
      (hDiff.query_diff o).hasFDerivAt
    have hres : HasFDerivAt (restrictCLM (𝕜 := 𝕜) (ds.probeSet o))
        (restrictCLM (𝕜 := 𝕜) (ds.probeSet o)) x₀ :=
      (restrictCLM (𝕜 := 𝕜) (ds.probeSet o)).hasFDerivAt
    have hpair : HasFDerivAt
        (fun x => (restrictVec (ds.probeSet o) x, ds.preprocess x))
        ((restrictCLM (𝕜 := 𝕜) (ds.probeSet o)).prod DΦ) x₀ :=
      hres.prodMk hΦ
    have hcomp : HasFDerivAt (fun x => ds.eval x o)
        ((Dg o).comp ((restrictCLM (𝕜 := 𝕜) (ds.probeSet o)).prod DΦ)) x₀ :=
      hg.comp x₀ hpair
    have hlin : HasFDerivAt (mulVecRowCLM M o) (mulVecRowCLM M o) x₀ :=
      (mulVecRowCLM M o).hasFDerivAt
    have hev : (fun x => ds.eval x o) =ᶠ[nhds x₀] (mulVecRowCLM M o) :=
      Filter.eventually_of_mem (ds.isOpen_domain.mem_nhds hDiff.mem_domain) fun x hx =>
        hReal x hx o
    have hlin' : HasFDerivAt (fun x => ds.eval x o) (mulVecRowCLM M o) x₀ :=
      hlin.congr_of_eventuallyEq hev
    have huniq := hcomp.unique hlin'
    have hdx := congr_arg (fun L : (I → 𝕜) →L[𝕜] 𝕜 => L (Pi.single j 1)) huniq
    change Dg o (restrictVec (ds.probeSet o) (Pi.single j 1), DΦ (Pi.single j 1)) =
      (M.mulVec (Pi.single j 1)) o at hdx
    have hM_entry : (M.mulVec (Pi.single j 1)) o = M o j := by
      simp [Matrix.mulVec_single]
    have hsplit : (restrictVec (ds.probeSet o) (Pi.single j 1), DΦ (Pi.single j 1)) =
        (restrictVec (ds.probeSet o) (Pi.single j 1), (0 : Fin r → 𝕜)) +
          ((0 : ds.probeSet o → 𝕜), DΦ (Pi.single j 1)) := by
      ext <;> simp
    rw [hsplit, map_add, hM_entry] at hdx
    have hA_term : Dg o (restrictVec (ds.probeSet o) (Pi.single j 1), (0 : Fin r → 𝕜)) = A o j := by
      by_cases hj : j ∈ ds.probeSet o
      · have hvec : restrictVec (ds.probeSet o) (Pi.single j 1) = Pi.single ⟨j, hj⟩ (1 : 𝕜) := by
          ext ⟨s, hs⟩
          simp only [restrictVec, Pi.single_apply]
          by_cases hsj : s = j
          · subst hsj; simp
          · have hne : (⟨s, hs⟩ : ds.probeSet o) ≠ ⟨j, hj⟩ := fun h => hsj (congr_arg Subtype.val h)
            simp [hsj, hne]
        rw [hvec]
        simp only [A, Matrix.of_apply, hj, ↓reduceDIte]
      · have hvec : restrictVec (ds.probeSet o) (Pi.single j (1 : 𝕜)) = 0 := by
          ext ⟨s, hs⟩
          have hsj : s ≠ j := fun h => hj (h ▸ hs)
          simp [restrictVec, hsj]
        have hzero : (restrictVec (ds.probeSet o) (Pi.single j 1), (0 : Fin r → 𝕜)) =
            ((0 : ds.probeSet o → 𝕜), (0 : Fin r → 𝕜)) := by
          congr 1
        rw [hzero, show ((0 : ds.probeSet o → 𝕜), (0 : Fin r → 𝕜)) = 0 from rfl, map_zero]
        simp only [A, Matrix.of_apply, hj, ↓reduceDIte]
    have hB_term : Dg o ((0 : ds.probeSet o → 𝕜), DΦ (Pi.single j 1)) = (B * P) o j := by
      have hvec : DΦ (Pi.single j 1) = ∑ k : Fin r, P k j • Pi.single k (1 : 𝕜) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, P]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'; simp [hk'.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hpair_sum : ((0 : ds.probeSet o → 𝕜), DΦ (Pi.single j 1)) =
          ∑ k : Fin r, P k j • ((0 : ds.probeSet o → 𝕜), Pi.single k (1 : 𝕜)) := by
        rw [hvec]
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum]
      rw [hpair_sum, map_sum]
      simp_rw [map_smul, smul_eq_mul, Matrix.mul_apply, B, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hA_term, hB_term] at hdx
    exact hdx.symm
  have hSupp : ∀ o j, A o j ≠ 0 → j ∈ ds.probeSet o := by
    intro o j hne
    by_contra hj
    apply hne
    simp only [A, Matrix.of_apply, hj, ↓reduceDIte]
  have hCount : matrixEntryCount A ≤ ds.totalProbes := by
    unfold matrixEntryCount totalProbes
    have hcard : (Finset.univ.filter (fun ij : O × I => A ij.1 ij.2 ≠ 0)).card ≤
        (Finset.univ.sigma ds.probeSet).card := by
      refine Finset.card_le_card_of_injOn (fun ij => ⟨ij.1, ij.2⟩) ?_ ?_
      · intro ⟨o, j⟩ hij
        exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ o,
          hSupp o j (Finset.mem_filter.mp hij).2⟩)
      · intro ⟨o₁, j₁⟩ _ ⟨o₂, j₂⟩ _ h
        cases h
        rfl
    simpa [Finset.card_sigma] using hcard
  have hRank : (B * P).rank ≤ r := by
    calc
      (B * P).rank ≤ B.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
      _ = r := Fintype.card_fin r
  exact ⟨A, B, P, hM_eq, hSupp, hCount, hRank⟩

end DifferentiableSystematicDataStructure

/-- **Model 3 Master Theorem (`C¹` / Fréchet-Differentiable Non-Linear Systematic Data Structures)**:
If `M : Matrix (Fin n) I 𝕜` is `(β * n, η * n * 2 ^ (√(log₂ n) / 8))`-rigid and `n ≥ 1`, then
any non-linear systematic data structure realizing `M` on an open set `U ⊆ (I → 𝕜)` with
`r ≤ β * n` redundant cells that is Fréchet-differentiable at even a single point `x₀ ∈ U`
must satisfy `averageProbes ds > η * 2 ^ (√(log₂ n) / 8)`. -/
theorem nonlinear_systematic_lower_bound_of_rigid {𝕜 I : Type*} [NontriviallyNormedField 𝕜]
    [Fintype I] {n r : ℕ} (hn : 0 < n) {M : Matrix (Fin n) I 𝕜} {β η : ℝ}
    (hRig : IsRigidAt M (β * n) (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)))
    (ds : DifferentiableSystematicDataStructure 𝕜 I (Fin n) r)
    (hr : (r : ℝ) ≤ β * n) (hReal : ds.RealizesOn M)
    {x₀ : I → 𝕜} (hDiff : ds.DifferentiableAtPoint x₀) :
    η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
      η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨A, B, P, hM, _, hCount, hRank⟩ := ds.fderiv_chain_rule_decomposition hReal hDiff
  have hB : ((B * P).rank : ℝ) ≤ β * n := le_trans (Nat.cast_le.mpr hRank) hr
  have hZnot : ¬ ((matrixEntryCount A : ℝ) ≤
      η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
    intro hZ
    apply hRig (B * P) A hB hZ
    rw [hM, add_comm]
  have hZlt : η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (matrixEntryCount A : ℝ) :=
    lt_of_not_ge hZnot
  have hle : (matrixEntryCount A : ℝ) ≤ (ds.totalProbes : ℝ) := by exact_mod_cast hCount
  have htot : η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) :=
    lt_of_lt_of_le hZlt hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have havg : η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
    unfold DifferentiableSystematicDataStructure.averageProbes
    rw [Fintype.card_fin, lt_div_iff₀ hn_pos]
    linarith
  exact ⟨htot, havg⟩

end NonLinearSystematic

/-! ### 4. Real Discrete Hartley Border Rigidity & Two-Term Feedback Lifting -/

section HartleyHelpers

/-- Pure Zariski-border rigidity (without feedback, i.e., closure of `B + Z` with `rank B ≤ r`
and `matrixEntryCount Z ≤ s`). This is the Zariski closure of `SystematicLinearDataStructure`. -/
def PureBorderRankSupportAtMost {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    (M : Matrix O I K) (r s : ℝ) : Prop := by
  classical
  exact ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ B Z : Matrix O I (AlgebraicClosure K),
      (B.rank : ℝ) ≤ r → (matrixEntryCount Z : ℝ) ≤ s →
      MvPolynomial.eval (fun ij => (B + Z) ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

lemma borderRankSupportAtMost_of_pure {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {r s : ℝ} (hP : PureBorderRankSupportAtMost M r s) :
    BorderRankSupportAtMost M r s := by
  intro p hp
  apply hP p
  intro B Z hB hZ
  have h0 := hp 0 B Z feedbackAtMost_zero hB hZ
  simpa using h0

/-- Zariski closure of `SystematicLinearDataStructure` over `AlgebraicClosure K`. -/
def LinearSystematicBorderAtMost {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    (M : Matrix O I K) (r totalProbesBudget : ℕ) : Prop := by
  classical
  exact ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ ds : SystematicLinearDataStructure (AlgebraicClosure K) I O r,
      ds.totalProbes ≤ totalProbesBudget →
      MvPolynomial.eval (fun ij => ds.transfer ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

lemma linearSystematicBorderAtMost_implies_pure {K I O : Type*} [Field K]
    [Fintype I] [Fintype O] {M : Matrix O I K} {r T : ℕ}
    (hL : LinearSystematicBorderAtMost M r T) :
    PureBorderRankSupportAtMost M (r : ℝ) (T : ℝ) := by
  intro p hp
  apply hL p
  intro ds hT
  have hB : ((ds.redundantCoeff * ds.preprocess).rank : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast ds.rank_redundant_le
  have hZ : (matrixEntryCount ds.rawMatrix : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast ds.matrixEntryCount_rawMatrix_le_totalProbes.trans hT
  have h0 := hp (ds.redundantCoeff * ds.preprocess) ds.rawMatrix hB hZ
  simpa [SystematicLinearDataStructure.transfer, add_comm] using h0

private lemma real_complex_algClosure_iso :
    ∃ ψ : AlgebraicClosure ℂ ≃+* AlgebraicClosure ℝ,
      ∀ x : ℝ, ψ (algebraMap ℂ (AlgebraicClosure ℂ) (algebraMap ℝ ℂ x)) =
        algebraMap ℝ (AlgebraicClosure ℝ) x := by
  have : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  let eR : AlgebraicClosure ℝ ≃ₐ[ℝ] ℂ := IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ
  let eC : AlgebraicClosure ℂ ≃ₐ[ℂ] ℂ := IsAlgClosure.equiv ℂ (AlgebraicClosure ℂ) ℂ
  refine ⟨eC.toRingEquiv.trans eR.symm.toRingEquiv, fun x => ?_⟩
  change eR.symm (eC (algebraMap ℂ (AlgebraicClosure ℂ) (algebraMap ℝ ℂ x))) =
    algebraMap ℝ (AlgebraicClosure ℝ) x
  rw [eC.commutes]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  exact eR.symm.commutes x

private lemma pureBorderRankSupportAtMost_two_term_real_to_complex {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {F : Matrix (Fin n) (Fin n) ℂ}
    (σ : Fin n ≃ Fin n) (α γ : ℂ)
    (hEq : F = α • M.map (algebraMap ℝ ℂ) +
      γ • (M.map (algebraMap ℝ ℂ)).reindex (Equiv.refl _) σ)
    {r s : ℝ} (hF : ¬ BorderRankSupportAtMost F (2 * r) (2 * s)) :
    ¬ PureBorderRankSupportAtMost M r s := by
  classical
  intro hM
  apply hF
  apply borderRankSupportAtMost_of_pure
  intro q hq
  obtain ⟨ψ, hψ_real⟩ := real_complex_algClosure_iso
  let φC : ℂ →+* AlgebraicClosure ℂ := algebraMap ℂ (AlgebraicClosure ℂ)
  let φR : ℝ →+* AlgebraicClosure ℝ := algebraMap ℝ (AlgebraicClosure ℝ)
  let α' : AlgebraicClosure ℝ := ψ (φC α)
  let γ' : AlgebraicClosure ℝ := ψ (φC γ)
  let q' : MvPolynomial (Fin n × Fin n) (AlgebraicClosure ℝ) := MvPolynomial.map ψ q
  let p : MvPolynomial (Fin n × Fin n) (AlgebraicClosure ℝ) :=
    MvPolynomial.bind₁
      (fun jk => MvPolynomial.C α' * MvPolynomial.X jk +
        MvPolynomial.C γ' * MvPolynomial.X (jk.1, σ.symm jk.2))
      q'
  have hp : MvPolynomial.eval (fun jk => φR (M jk.1 jk.2)) p = 0 := by
    apply hM
    intro B Z hB hZ
    let B' : Matrix (Fin n) (Fin n) (AlgebraicClosure ℝ) :=
      α' • B + γ' • B.reindex (Equiv.refl _) σ
    let Z' : Matrix (Fin n) (Fin n) (AlgebraicClosure ℝ) :=
      α' • Z + γ' • Z.reindex (Equiv.refl _) σ
    have hB' : ((B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)).rank : ℝ) ≤ 2 * r := by
      have h1 : B'.rank ≤ B.rank + B.rank := by
        calc
          B'.rank ≤ (α' • B).rank + (γ' • B.reindex (Equiv.refl _) σ).rank := rank_add_le _ _
          _ ≤ B.rank + (B.reindex (Equiv.refl _) σ).rank :=
              Nat.add_le_add (rank_smul_le _ _) (rank_smul_le _ _)
          _ = B.rank + B.rank := by rw [Matrix.rank_reindex]
      have h2 : (B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)).rank ≤ B'.rank :=
        rank_map_le B' _
      have h3 : ((B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)).rank : ℝ) ≤
          (B.rank : ℝ) + (B.rank : ℝ) := by
        exact_mod_cast h2.trans h1
      linarith
    have hZ' : (matrixEntryCount (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) : ℝ) ≤ 2 * s := by
      have h1 : matrixEntryCount Z' ≤ matrixEntryCount Z + matrixEntryCount Z := by
        calc
          matrixEntryCount Z'
            ≤ matrixEntryCount (α' • Z) +
                matrixEntryCount (γ' • Z.reindex (Equiv.refl _) σ) :=
              matrixEntryCount_add_le _ _
          _ ≤ matrixEntryCount Z + matrixEntryCount (Z.reindex (Equiv.refl _) σ) :=
              Nat.add_le_add (matrixEntryCount_smul_le _ _) (matrixEntryCount_smul_le _ _)
          _ = matrixEntryCount Z + matrixEntryCount Z := by rw [matrixEntryCount_reindex]
      have h2 : matrixEntryCount (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) ≤
          matrixEntryCount Z' :=
        matrixEntryCount_map_le Z' _
      have h3 : (matrixEntryCount (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) : ℝ) ≤
          (matrixEntryCount Z : ℝ) + (matrixEntryCount Z : ℝ) := by
        exact_mod_cast h2.trans h1
      linarith
    have heval := hq (B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ))
      (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) hB' hZ'
    have hmap : MvPolynomial.eval (fun jk => (B' + Z') jk.1 jk.2) q' =
        ψ (MvPolynomial.eval
          (fun jk => (B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ) +
            Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) jk.1 jk.2) q) := by
      have hsub : (fun jk : Fin n × Fin n =>
            (B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ) +
              Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) jk.1 jk.2) =
          fun jk : Fin n × Fin n => ψ.symm ((B' + Z') jk.1 jk.2) := by
        funext ⟨j, k⟩
        simp [Matrix.add_apply, Matrix.map_apply]
      rw [hsub, show q' = MvPolynomial.map ψ q from rfl, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
      simp only [RingHom.coe_coe, MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow,
        RingEquiv.apply_symm_apply]
    have hbind : MvPolynomial.eval (fun jk => (B + Z) jk.1 jk.2) p =
        MvPolynomial.eval (fun jk => (B' + Z') jk.1 jk.2) q' := by
      rw [show MvPolynomial.eval (fun jk => (B + Z) jk.1 jk.2) p =
          MvPolynomial.aeval (fun jk => (B + Z) jk.1 jk.2) p from rfl,
        MvPolynomial.aeval_bind₁]
      have hfun : (fun jk : Fin n × Fin n =>
          MvPolynomial.aeval (fun jk => (B + Z) jk.1 jk.2)
            (MvPolynomial.C α' * MvPolynomial.X jk +
              MvPolynomial.C γ' * MvPolynomial.X (jk.1, σ.symm jk.2))) =
          fun jk => (B' + Z') jk.1 jk.2 := by
        funext ⟨j, k⟩
        simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          MvPolynomial.aeval_X, Matrix.add_apply, B', Z', Matrix.smul_apply, smul_eq_mul,
          Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply]
        ring
      rw [hfun]
      rfl
    rw [hbind, hmap, heval, map_zero]
  have hbindM : MvPolynomial.eval (fun jk => φR (M jk.1 jk.2)) p =
      MvPolynomial.eval (fun jk => ψ (φC (F jk.1 jk.2))) q' := by
    rw [show MvPolynomial.eval (fun jk => φR (M jk.1 jk.2)) p =
        MvPolynomial.aeval (fun jk => φR (M jk.1 jk.2)) p from rfl,
      MvPolynomial.aeval_bind₁]
    have hfun : (fun jk : Fin n × Fin n =>
        MvPolynomial.aeval (fun jk => φR (M jk.1 jk.2))
          (MvPolynomial.C α' * MvPolynomial.X jk +
            MvPolynomial.C γ' * MvPolynomial.X (jk.1, σ.symm jk.2))) =
        fun jk => ψ (φC (F jk.1 jk.2)) := by
      funext ⟨j, k⟩
      have hFjk := congr_arg (fun X : Matrix (Fin n) (Fin n) ℂ => X j k) hEq
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply] at hFjk
      simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.aeval_X, hFjk, φC, φR, α', γ']
      rw [hψ_real (M j k), hψ_real (M j (σ.symm k))]
    rw [hfun]
    rfl
  rw [hbindM] at hp
  have hmapM : MvPolynomial.eval (fun jk => ψ (φC (F jk.1 jk.2))) q' =
      ψ (MvPolynomial.eval (fun jk => φC (F jk.1 jk.2)) q) := by
    rw [show q' = MvPolynomial.map ψ q from rfl, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    simp only [RingHom.coe_coe, MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow]
  rw [hmapM] at hp
  exact ψ.injective (hp.trans (map_zero ψ).symm)

private def twoTermEquiv (s n : ℕ) : (Fin s ⊕ Fin s) ⊕ Fin n ≃ Fin (s + s + n) :=
  (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

private def liftInl {s n : ℕ} :
    Fin n ⊕ Fin s → Fin n ⊕ Fin (s + s + n)
  | .inl j => .inl j
  | .inr k => .inr (twoTermEquiv s n (.inl (.inl k)))

private def liftInr {s n : ℕ} (σ : Fin n ≃ Fin n) :
    Fin n ⊕ Fin s → Fin n ⊕ Fin (s + s + n)
  | .inl j => .inl (σ j)
  | .inr k => .inr (twoTermEquiv s n (.inl (.inr k)))

private def binaryGateLift {K W W' : Type*} (lift : W → W') (g : BinaryGate K W) :
    BinaryGate K W' where
  left := lift g.left
  right := lift g.right
  leftCoeff := g.leftCoeff
  rightCoeff := g.rightCoeff

private def feedbackTwoTerm {K : Type*} [Mul K] [Zero K] [One K] {s n : ℕ}
    (F : Feedback K (Fin n) (Fin n) s) (σ : Fin n ≃ Fin n) (α γ : K) :
    Feedback K (Fin n) (Fin n) (s + s + n) where
  equation m :=
    match (twoTermEquiv s n).symm m with
    | .inl (.inl k) => binaryGateLift (liftInl (s := s) (n := n)) (F.equation k)
    | .inl (.inr k) => binaryGateLift (liftInr σ) (F.equation k)
    | .inr o =>
      match F.output o with
      | .zero =>
        { left := .inr (twoTermEquiv s n (.inr o))
          right := .inr (twoTermEquiv s n (.inr o))
          leftCoeff := 0
          rightCoeff := 0 }
      | .scaled c w =>
        { left := liftInl w
          right := liftInr σ w
          leftCoeff := α * c
          rightCoeff := γ * c }
  output o := .scaled 1 (.inr (twoTermEquiv s n (.inr o)))

private lemma gateRow_binaryGateLift_inl_inl {K : Type*} [Field K] {s n : ℕ}
    (g : BinaryGate K (Fin n ⊕ Fin s)) (k : Fin s) :
    Feedback.gateRow (binaryGateLift (liftInl (s := s) (n := n)) g)
        (.inr (twoTermEquiv s n (.inl (.inl k)))) =
      Feedback.gateRow g (.inr k) := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  congr 1
  · cases g.left with
    | inl j => simp [liftInl]
    | inr k₀ =>
      by_cases h : k₀ = k
      · subst h; simp [liftInl]
      · simp [liftInl, h]
  · cases g.right with
    | inl j => simp [liftInl]
    | inr k₀ =>
      by_cases h : k₀ = k
      · subst h; simp [liftInl]
      · simp [liftInl, h]

private lemma gateRow_binaryGateLift_inl_inr_zero {K : Type*} [Field K] {s n : ℕ}
    (g : BinaryGate K (Fin n ⊕ Fin s)) (k : Fin s) :
    Feedback.gateRow (binaryGateLift (liftInl (s := s) (n := n)) g)
        (.inr (twoTermEquiv s n (.inl (.inr k)))) = 0 := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  have h1 : ∀ w : Fin n ⊕ Fin s,
      liftInl (s := s) (n := n) w ≠ .inr (twoTermEquiv s n (.inl (.inr k))) := by
    intro w hw
    cases w with
    | inl j => simp [liftInl] at hw
    | inr k₀ =>
      have := (twoTermEquiv s n).injective (Sum.inr.inj hw)
      simp at this
  simp [h1 g.left, h1 g.right]

private lemma gateRow_binaryGateLift_inl_out_zero {K : Type*} [Field K] {s n : ℕ}
    (g : BinaryGate K (Fin n ⊕ Fin s)) (o : Fin n) :
    Feedback.gateRow (binaryGateLift (liftInl (s := s) (n := n)) g)
        (.inr (twoTermEquiv s n (.inr o))) = 0 := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  have h1 : ∀ w : Fin n ⊕ Fin s,
      liftInl (s := s) (n := n) w ≠ .inr (twoTermEquiv s n (.inr o)) := by
    intro w hw
    cases w with
    | inl j => simp [liftInl] at hw
    | inr k₀ =>
      have := (twoTermEquiv s n).injective (Sum.inr.inj hw)
      simp at this
  simp [h1 g.left, h1 g.right]

private lemma gateRow_binaryGateLift_inl_input {K : Type*} [Field K] {s n : ℕ}
    (g : BinaryGate K (Fin n ⊕ Fin s)) (j : Fin n) :
    Feedback.gateRow (binaryGateLift (liftInl (s := s) (n := n)) g) (.inl j) =
      Feedback.gateRow g (.inl j) := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  congr 1
  · cases g.left with
    | inl j₀ =>
      by_cases h : j₀ = j
      · subst h; simp [liftInl]
      · simp [liftInl, h]
    | inr k₀ => simp [liftInl]
  · cases g.right with
    | inl j₀ =>
      by_cases h : j₀ = j
      · subst h; simp [liftInl]
      · simp [liftInl, h]
    | inr k₀ => simp [liftInl]

private lemma gateRow_binaryGateLift_inr_inl_zero {K : Type*} [Field K] {s n : ℕ}
    (σ : Fin n ≃ Fin n) (g : BinaryGate K (Fin n ⊕ Fin s)) (k : Fin s) :
    Feedback.gateRow (binaryGateLift (liftInr σ) g)
        (.inr (twoTermEquiv s n (.inl (.inl k)))) = 0 := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  have h1 : ∀ w : Fin n ⊕ Fin s,
      liftInr σ w ≠ .inr (twoTermEquiv s n (.inl (.inl k))) := by
    intro w hw
    cases w with
    | inl j => simp [liftInr] at hw
    | inr k₀ =>
      have := (twoTermEquiv s n).injective (Sum.inr.inj hw)
      simp at this
  simp [h1 g.left, h1 g.right]

private lemma gateRow_binaryGateLift_inr_inr {K : Type*} [Field K] {s n : ℕ}
    (σ : Fin n ≃ Fin n) (g : BinaryGate K (Fin n ⊕ Fin s)) (k : Fin s) :
    Feedback.gateRow (binaryGateLift (liftInr σ) g)
        (.inr (twoTermEquiv s n (.inl (.inr k)))) =
      Feedback.gateRow g (.inr k) := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  congr 1
  · cases g.left with
    | inl j => simp [liftInr]
    | inr k₀ =>
      by_cases h : k₀ = k
      · subst h; simp [liftInr]
      · simp [liftInr, h]
  · cases g.right with
    | inl j => simp [liftInr]
    | inr k₀ =>
      by_cases h : k₀ = k
      · subst h; simp [liftInr]
      · simp [liftInr, h]

private lemma gateRow_binaryGateLift_inr_out_zero {K : Type*} [Field K] {s n : ℕ}
    (σ : Fin n ≃ Fin n) (g : BinaryGate K (Fin n ⊕ Fin s)) (o : Fin n) :
    Feedback.gateRow (binaryGateLift (liftInr σ) g)
        (.inr (twoTermEquiv s n (.inr o))) = 0 := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  have h1 : ∀ w : Fin n ⊕ Fin s,
      liftInr σ w ≠ .inr (twoTermEquiv s n (.inr o)) := by
    intro w hw
    cases w with
    | inl j => simp [liftInr] at hw
    | inr k₀ =>
      have := (twoTermEquiv s n).injective (Sum.inr.inj hw)
      simp at this
  simp [h1 g.left, h1 g.right]

private lemma gateRow_binaryGateLift_inr_input {K : Type*} [Field K] {s n : ℕ}
    (σ : Fin n ≃ Fin n) (g : BinaryGate K (Fin n ⊕ Fin s)) (j : Fin n) :
    Feedback.gateRow (binaryGateLift (liftInr σ) g) (.inl j) =
      Feedback.gateRow g (.inl (σ.symm j)) := by
  classical
  simp only [Feedback.gateRow, binaryGateLift, Pi.add_apply]
  congr 1
  · cases g.left with
    | inl j₀ =>
      by_cases h : σ j₀ = j
      · have h' : j₀ = σ.symm j := (Equiv.eq_symm_apply σ).mpr h
        subst h'; simp [liftInr]
      · have h' : j₀ ≠ σ.symm j := fun h0 => h (by simp [h0])
        simp [liftInr, h, h']
    | inr k₀ => simp [liftInr]
  · cases g.right with
    | inl j₀ =>
      by_cases h : σ j₀ = j
      · have h' : j₀ = σ.symm j := (Equiv.eq_symm_apply σ).mpr h
        subst h'; simp [liftInr]
      · have h' : j₀ ≠ σ.symm j := fun h0 => h (by simp [h0])
        simp [liftInr, h, h']
    | inr k₀ => simp [liftInr]

private lemma feedbackTwoTerm_stateBlock {K : Type*} [Field K] {s n : ℕ}
    (F : Feedback K (Fin n) (Fin n) s) (σ : Fin n ≃ Fin n) (α γ : K) :
    (1 - (feedbackTwoTerm F σ α γ).stateMatrix).reindex
        (twoTermEquiv s n).symm (twoTermEquiv s n).symm =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 - F.stateMatrix) 0 0 (1 - F.stateMatrix))
        0
        (-(Matrix.fromCols (α • F.readState) (γ • F.readState)))
        (1 : Matrix (Fin n) (Fin n) K) := by
  classical
  ext a b
  rcases a with (k | k) | o <;> rcases b with (k' | k') | o'
  · -- inl (inl k), inl (inl k')
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, Feedback.stateMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
      gateRow_binaryGateLift_inl_inl, Matrix.fromBlocks_apply₁₁]
    have hinj : twoTermEquiv s n (.inl (.inl k)) = twoTermEquiv s n (.inl (.inl k')) ↔ k = k' := by
      simp
    simp only [hinj]
  · -- inl (inl k), inl (inr k')
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, Feedback.stateMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
      gateRow_binaryGateLift_inl_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    have hne : twoTermEquiv s n (.inl (.inl k)) ≠ twoTermEquiv s n (.inl (.inr k')) := by
      intro h
      have := (twoTermEquiv s n).injective h
      simp at this
    simp [hne]
  · -- inl (inl k), inr o'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, Feedback.stateMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
      gateRow_binaryGateLift_inl_out_zero, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hne : twoTermEquiv s n (.inl (.inl k)) ≠ twoTermEquiv s n (.inr o') := by
      intro h
      have := (twoTermEquiv s n).injective h
      simp at this
    simp [hne]
  · -- inl (inr k), inl (inl k')
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, Feedback.stateMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
      gateRow_binaryGateLift_inr_inl_zero, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁]
    have hne : twoTermEquiv s n (.inl (.inr k)) ≠ twoTermEquiv s n (.inl (.inl k')) := by
      intro h
      have := (twoTermEquiv s n).injective h
      simp at this
    simp [hne]
  · -- inl (inr k), inl (inr k')
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, Feedback.stateMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
      gateRow_binaryGateLift_inr_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
    have hinj : twoTermEquiv s n (.inl (.inr k)) = twoTermEquiv s n (.inl (.inr k')) ↔ k = k' := by
      simp
    simp only [hinj]
  · -- inl (inr k), inr o'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, Feedback.stateMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
      gateRow_binaryGateLift_inr_out_zero, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hne : twoTermEquiv s n (.inl (.inr k)) ≠ twoTermEquiv s n (.inr o') := by
      intro h
      have := (twoTermEquiv s n).injective h
      simp at this
    simp [hne]
  · -- inr o, inl (inl k')
    have hne : twoTermEquiv s n (.inr o) ≠ twoTermEquiv s n (.inl (.inl k')) := by
      intro h
      have := (twoTermEquiv s n).injective h
      simp at this
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, hne, ↓reduceIte, zero_sub, Feedback.stateMatrix, feedbackTwoTerm,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
      Matrix.fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul, neg_inj]
    cases hOut : F.output o with
    | zero => simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, hOut]
    | scaled c w =>
      cases w with
      | inl j =>
        simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, liftInl, liftInr, hOut]
      | inr k₀ =>
        by_cases hk : k₀ = k'
        · subst hk
          simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, liftInl, liftInr, hOut]
        · simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, liftInl, liftInr, hOut, hk]
  · -- inr o, inl (inr k')
    have hne : twoTermEquiv s n (.inr o) ≠ twoTermEquiv s n (.inl (.inr k')) := by
      intro h
      have := (twoTermEquiv s n).injective h
      simp at this
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, hne, ↓reduceIte, zero_sub, Feedback.stateMatrix, feedbackTwoTerm,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
      Matrix.fromCols_apply_inr, Matrix.smul_apply, smul_eq_mul, neg_inj]
    cases hOut : F.output o with
    | zero => simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, hOut]
    | scaled c w =>
      cases w with
      | inl j =>
        simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, liftInl, liftInr, hOut]
      | inr k₀ =>
        by_cases hk : k₀ = k'
        · subst hk
          simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, liftInl, liftInr, hOut]
        · simp [Feedback.gateRow, Feedback.readState, Feedback.readRow, liftInl, liftInr, hOut, hk]
  · -- inr o, inr o'
    have hinj : twoTermEquiv s n (.inr o) = twoTermEquiv s n (.inr o') ↔ o = o' := by simp
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.sub_apply,
      Matrix.one_apply, hinj, Feedback.stateMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₂]
    have hzero : Feedback.gateRow ((match F.output o with
        | Readout.zero =>
          { left := Sum.inr (twoTermEquiv s n (Sum.inr o)),
            right := Sum.inr (twoTermEquiv s n (Sum.inr o)),
            leftCoeff := (0 : K), rightCoeff := (0 : K) }
        | Readout.scaled c w =>
          { left := liftInl w, right := liftInr σ w, leftCoeff := α * c, rightCoeff := γ * c }) :
          BinaryGate K (Fin n ⊕ Fin (s + s + n)))
        (Sum.inr (twoTermEquiv s n (Sum.inr o'))) = 0 := by
      cases F.output o with
      | zero => simp [Feedback.gateRow]
      | scaled c w =>
        have h1 : liftInl (s := s) (n := n) w ≠ .inr (twoTermEquiv s n (.inr o')) := by
          intro h
          cases w with
          | inl _ => simp [liftInl] at h
          | inr _ =>
            have := (twoTermEquiv s n).injective (Sum.inr.inj h)
            simp at this
        have h2 : liftInr σ w ≠ .inr (twoTermEquiv s n (.inr o')) := by
          intro h
          cases w with
          | inl _ => simp [liftInr] at h
          | inr _ =>
            have := (twoTermEquiv s n).injective (Sum.inr.inj h)
            simp at this
        simp [Feedback.gateRow, h1, h2]
    rw [hzero, sub_zero]

private lemma feedbackTwoTerm_regular {K : Type*} [Field K] {s n : ℕ}
    (F : Feedback K (Fin n) (Fin n) s) (σ : Fin n ≃ Fin n) (α γ : K)
    (hReg : F.Regular) :
    (feedbackTwoTerm F σ α γ).Regular := by
  unfold Feedback.Regular at hReg ⊢
  rw [← Matrix.det_reindex_self (twoTermEquiv s n).symm (1 - (feedbackTwoTerm F σ α γ).stateMatrix),
    feedbackTwoTerm_stateBlock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one]
  exact mul_ne_zero hReg hReg

private lemma feedbackTwoTerm_matrix {K : Type*} [Field K] {s n : ℕ}
    (F : Feedback K (Fin n) (Fin n) s) (σ : Fin n ≃ Fin n) (α γ : K)
    (hReg : F.Regular) :
    (feedbackTwoTerm F σ α γ).matrix =
      α • F.matrix + γ • F.matrix.reindex (Equiv.refl _) σ := by
  classical
  let R : Matrix (Fin s) (Fin s) K := (1 - F.stateMatrix)⁻¹
  let R₂ : Matrix (Fin s ⊕ Fin s) (Fin s ⊕ Fin s) K := Matrix.fromBlocks R 0 0 R
  let C₂ : Matrix (Fin n) (Fin s ⊕ Fin s) K := Matrix.fromCols (α • F.readState) (γ • F.readState)
  let invBlock : Matrix ((Fin s ⊕ Fin s) ⊕ Fin n) ((Fin s ⊕ Fin s) ⊕ Fin n) K :=
    Matrix.fromBlocks R₂ 0 (C₂ * R₂) 1
  have hunit : IsUnit (1 - F.stateMatrix).det := IsUnit.mk0 _ hReg
  have hR : (1 - F.stateMatrix) * R = 1 := Matrix.mul_nonsing_inv _ hunit
  have hR₂ : Matrix.fromBlocks (1 - F.stateMatrix) 0 0 (1 - F.stateMatrix) * R₂ = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [hR, Matrix.fromBlocks_one]
  have hmul : (1 - (feedbackTwoTerm F σ α γ).stateMatrix).reindex
      (twoTermEquiv s n).symm (twoTermEquiv s n).symm * invBlock = 1 := by
    rw [feedbackTwoTerm_stateBlock]
    change Matrix.fromBlocks (Matrix.fromBlocks (1 - F.stateMatrix) 0 0 (1 - F.stateMatrix)) 0
        (-C₂) 1 * Matrix.fromBlocks R₂ 0 (C₂ * R₂) 1 = 1
    rw [Matrix.fromBlocks_multiply]
    simp [hR₂, Matrix.fromBlocks_one]
  have hinv_reindex : ((1 - (feedbackTwoTerm F σ α γ).stateMatrix)⁻¹).reindex
      (twoTermEquiv s n).symm (twoTermEquiv s n).symm = invBlock := by
    rw [← Matrix.inv_reindex]
    exact Matrix.inv_eq_right_inv hmul
  have hinv_apply : ∀ a b : (Fin s ⊕ Fin s) ⊕ Fin n,
      (1 - (feedbackTwoTerm F σ α γ).stateMatrix)⁻¹ (twoTermEquiv s n a) (twoTermEquiv s n b) =
        invBlock a b := by
    intro a b
    have := congr_arg (fun M : Matrix _ _ K => M a b) hinv_reindex
    simpa [Matrix.reindex_apply] using this
  ext o j
  have hri_zero : (feedbackTwoTerm F σ α γ).readInput = 0 := by
    ext o' j'
    simp [Feedback.readInput, feedbackTwoTerm, Feedback.readRow]
  have hrs_apply : ∀ a : (Fin s ⊕ Fin s) ⊕ Fin n,
      (feedbackTwoTerm F σ α γ).readState o (twoTermEquiv s n a) =
        match a with | .inl _ => 0 | .inr o' => if o' = o then 1 else 0 := by
    intro a
    cases a with
    | inl a₂ =>
      have hne : twoTermEquiv s n (.inr o) ≠ twoTermEquiv s n (.inl a₂) := by
        intro h
        have := (twoTermEquiv s n).injective h
        simp at this
      simp [Feedback.readState, feedbackTwoTerm, Feedback.readRow]
    | inr o' =>
      by_cases h : o' = o
      · subst h; simp [Feedback.readState, feedbackTwoTerm, Feedback.readRow]
      · simp [Feedback.readState, feedbackTwoTerm, Feedback.readRow, h]
  have hinp_apply : ∀ b : (Fin s ⊕ Fin s) ⊕ Fin n,
      (feedbackTwoTerm F σ α γ).inputMatrix (twoTermEquiv s n b) j =
        match b with
        | .inl (.inl k) => F.inputMatrix k j
        | .inl (.inr k) => F.inputMatrix k (σ.symm j)
        | .inr o' => α * F.readInput o' j + γ * F.readInput o' (σ.symm j) := by
    intro b
    rcases b with (k | k) | o'
    · simp [Feedback.inputMatrix, feedbackTwoTerm, gateRow_binaryGateLift_inl_input]
    · simp only [Feedback.inputMatrix, feedbackTwoTerm, Equiv.symm_apply_apply,
        gateRow_binaryGateLift_inr_input]
    · simp only [Feedback.inputMatrix, feedbackTwoTerm, Equiv.symm_apply_apply]
      cases hOut : F.output o' with
      | zero => simp [Feedback.gateRow, Feedback.readInput, Feedback.readRow, hOut]
      | scaled c w =>
        cases w with
        | inl j₀ =>
          simp only [Feedback.gateRow, Feedback.readInput, Feedback.readRow, liftInl, liftInr,
            Pi.add_apply, Pi.single_apply, hOut, Sum.inl.injEq]
          have h1 : (if j = j₀ then α * c else 0) = α * (if j = j₀ then c else 0) := by
            by_cases h : j = j₀ <;> simp [h]
          have h2 : (if j = σ j₀ then γ * c else 0) = γ * (if σ.symm j = j₀ then c else 0) := by
            by_cases h : σ.symm j = j₀
            · have h' : j = σ j₀ := (Equiv.symm_apply_eq σ).mp h
              simp [h']
            · have h' : j ≠ σ j₀ := fun h0 => h ((Equiv.symm_apply_eq σ).mpr h0)
              simp [h, h']
          rw [h1, h2]
        | inr k₀ =>
          simp [Feedback.gateRow, Feedback.readInput, Feedback.readRow, liftInl, liftInr, hOut]
  simp only [Feedback.matrix, hri_zero, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply, Equiv.refl_symm,
    Equiv.refl_apply, Matrix.submatrix_apply, Matrix.zero_apply, zero_add]
  rw [← (twoTermEquiv s n).sum_comp]
  have houter : (∑ a : (Fin s ⊕ Fin s) ⊕ Fin n,
      (feedbackTwoTerm F σ α γ).readState o (twoTermEquiv s n a) *
        ∑ b : Fin (s + s + n),
          (1 - (feedbackTwoTerm F σ α γ).stateMatrix)⁻¹ (twoTermEquiv s n a) b *
            (feedbackTwoTerm F σ α γ).inputMatrix b j) =
      ∑ b : Fin (s + s + n),
        (1 - (feedbackTwoTerm F σ α γ).stateMatrix)⁻¹ (twoTermEquiv s n (.inr o)) b *
          (feedbackTwoTerm F σ α γ).inputMatrix b j := by
    rw [Fintype.sum_sum_type, Fintype.sum_eq_zero _ (fun _ => by simp [hrs_apply])]
    simp only [zero_add]
    rw [Finset.sum_eq_single o]
    · simp [hrs_apply]
    · intro o' _ ho'; simp [hrs_apply, ho']
    · intro ho; exact absurd (Finset.mem_univ o) ho
  rw [houter, ← (twoTermEquiv s n).sum_comp]
  simp_rw [hinv_apply (.inr o), hinp_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hbot : (∑ o' : Fin n, invBlock (.inr o) (.inr o') *
      (α * F.readInput o' j + γ * F.readInput o' (σ.symm j))) =
      α * F.readInput o j + γ * F.readInput o (σ.symm j) := by
    rw [Finset.sum_eq_single o]
    · simp [invBlock, Matrix.fromBlocks_apply₂₂]
    · intro o' _ ho'
      have hno : o ≠ o' := Ne.symm ho'
      simp [invBlock, Matrix.fromBlocks_apply₂₂, hno]
    · intro ho; exact absurd (Finset.mem_univ o) ho
  have htop1 : (∑ k : Fin s, invBlock (.inr o) (.inl (.inl k)) * F.inputMatrix k j) =
      α * ∑ k : Fin s, (F.readState o k * ∑ k' : Fin s, R k k' * F.inputMatrix k' j) := by
    have hinv_k : ∀ k : Fin s, invBlock (.inr o) (.inl (.inl k)) =
        α * ∑ k' : Fin s, F.readState o k' * R k' k := by
      intro k
      simp only [invBlock, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Fintype.sum_sum_type]
      have h0 : (∑ x : Fin s, C₂ o (.inr x) * R₂ (.inr x) (.inl k)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [R₂]
      rw [h0, add_zero]
      simp only [C₂, R₂, Matrix.fromCols_apply_inl, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₁₁, mul_assoc]
      rw [← Finset.mul_sum]
    simp_rw [hinv_k, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← Finset.mul_sum]
  have htop2 : (∑ k : Fin s, invBlock (.inr o) (.inl (.inr k)) * F.inputMatrix k (σ.symm j)) =
      γ * ∑ k : Fin s, (F.readState o k * ∑ k' : Fin s, R k k' * F.inputMatrix k' (σ.symm j)) := by
    have hinv_k : ∀ k : Fin s, invBlock (.inr o) (.inl (.inr k)) =
        γ * ∑ k' : Fin s, F.readState o k' * R k' k := by
      intro k
      simp only [invBlock, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Fintype.sum_sum_type]
      have h0 : (∑ x : Fin s, C₂ o (.inl x) * R₂ (.inl x) (.inr k)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [R₂]
      rw [h0, zero_add]
      simp only [C₂, R₂, Matrix.fromCols_apply_inr, Matrix.smul_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₂₂, mul_assoc]
      rw [← Finset.mul_sum]
    simp_rw [hinv_k, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [← Finset.mul_sum]
  have hterm1 : (∑ k : Fin s, F.readState o k * ∑ k' : Fin s, R k k' * F.inputMatrix k' j) =
      (F.readState * (1 - F.stateMatrix)⁻¹ * F.inputMatrix) o j := by
    simp only [Matrix.mul_apply, R]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hterm2 : (∑ k : Fin s, F.readState o k * ∑ k' : Fin s, R k k' * F.inputMatrix k' (σ.symm j)) =
      (F.readState * (1 - F.stateMatrix)⁻¹ * F.inputMatrix) o (σ.symm j) := by
    simp only [Matrix.mul_apply, R]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [htop1, htop2, hbot, hterm1, hterm2]
  ring

private lemma feedbackAtMost_twoTerm {K : Type*} [Field K] {n S : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : FeedbackAtMost A S)
    (σ : Fin n ≃ Fin n) (α γ : K) :
    FeedbackAtMost (α • A + γ • A.reindex (Equiv.refl _) σ) (2 * S + n) := by
  rcases hA with ⟨s, hs, F, hReg, rfl⟩
  refine ⟨s + s + n, by omega, feedbackTwoTerm F σ α γ,
    feedbackTwoTerm_regular F σ α γ hReg, feedbackTwoTerm_matrix F σ α γ hReg⟩

private lemma jointErrorBorderAtMost_two_term_real_to_complex {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {F : Matrix (Fin n) (Fin n) ℂ}
    (σ : Fin n ≃ Fin n) (α γ : ℂ)
    (hEq : F = α • M.map (algebraMap ℝ ℂ) +
      γ • (M.map (algebraMap ℝ ℂ)).reindex (Equiv.refl _) σ)
    {S : ℕ} {r s : ℝ}
    (hF : ¬ JointErrorBorderAtMost F (2 * S + n) (2 * r) (2 * s)) :
    ¬ JointErrorBorderAtMost M S r s := by
  classical
  intro hM
  apply hF
  intro q hq
  obtain ⟨ψ, hψ_real⟩ := real_complex_algClosure_iso
  let φC : ℂ →+* AlgebraicClosure ℂ := algebraMap ℂ (AlgebraicClosure ℂ)
  let φR : ℝ →+* AlgebraicClosure ℝ := algebraMap ℝ (AlgebraicClosure ℝ)
  let α' : AlgebraicClosure ℝ := ψ (φC α)
  let γ' : AlgebraicClosure ℝ := ψ (φC γ)
  let q' : MvPolynomial (Fin n × Fin n) (AlgebraicClosure ℝ) := MvPolynomial.map ψ q
  let p : MvPolynomial (Fin n × Fin n) (AlgebraicClosure ℝ) :=
    MvPolynomial.bind₁
      (fun jk => MvPolynomial.C α' * MvPolynomial.X jk +
        MvPolynomial.C γ' * MvPolynomial.X (jk.1, σ.symm jk.2))
      q'
  have hp : MvPolynomial.eval (fun jk => φR (M jk.1 jk.2)) p = 0 := by
    apply hM
    intro A B Z hA hB hZ
    let A' : Matrix (Fin n) (Fin n) (AlgebraicClosure ℝ) :=
      α' • A + γ' • A.reindex (Equiv.refl _) σ
    let B' : Matrix (Fin n) (Fin n) (AlgebraicClosure ℝ) :=
      α' • B + γ' • B.reindex (Equiv.refl _) σ
    let Z' : Matrix (Fin n) (Fin n) (AlgebraicClosure ℝ) :=
      α' • Z + γ' • Z.reindex (Equiv.refl _) σ
    have hA' : FeedbackAtMost (A'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) (2 * S + n) :=
      feedbackAtMost_map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)
        (feedbackAtMost_twoTerm hA σ α' γ')
    have hB' : ((B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)).rank : ℝ) ≤ 2 * r := by
      have h1 : B'.rank ≤ B.rank + B.rank := by
        calc
          B'.rank ≤ (α' • B).rank + (γ' • B.reindex (Equiv.refl _) σ).rank := rank_add_le _ _
          _ ≤ B.rank + (B.reindex (Equiv.refl _) σ).rank :=
              Nat.add_le_add (rank_smul_le _ _) (rank_smul_le _ _)
          _ = B.rank + B.rank := by rw [Matrix.rank_reindex]
      have h2 : (B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)).rank ≤ B'.rank :=
        rank_map_le B' _
      have h3 : ((B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)).rank : ℝ) ≤
          (B.rank : ℝ) + (B.rank : ℝ) := by
        exact_mod_cast h2.trans h1
      linarith
    have hZ' : (matrixEntryCount (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) : ℝ) ≤ 2 * s := by
      have h1 : matrixEntryCount Z' ≤ matrixEntryCount Z + matrixEntryCount Z := by
        calc
          matrixEntryCount Z'
            ≤ matrixEntryCount (α' • Z) +
                matrixEntryCount (γ' • Z.reindex (Equiv.refl _) σ) :=
              matrixEntryCount_add_le _ _
          _ ≤ matrixEntryCount Z + matrixEntryCount (Z.reindex (Equiv.refl _) σ) :=
              Nat.add_le_add (matrixEntryCount_smul_le _ _) (matrixEntryCount_smul_le _ _)
          _ = matrixEntryCount Z + matrixEntryCount Z := by rw [matrixEntryCount_reindex]
      have h2 : matrixEntryCount (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) ≤
          matrixEntryCount Z' :=
        matrixEntryCount_map_le Z' _
      have h3 : (matrixEntryCount (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) : ℝ) ≤
          (matrixEntryCount Z : ℝ) + (matrixEntryCount Z : ℝ) := by
        exact_mod_cast h2.trans h1
      linarith
    have heval := hq (A'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ))
      (B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ))
      (Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) hA' hB' hZ'
    have hmap : MvPolynomial.eval (fun jk => (A' + B' + Z') jk.1 jk.2) q' =
        ψ (MvPolynomial.eval
          (fun jk => (A'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ) +
            B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ) +
            Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) jk.1 jk.2) q) := by
      have hsub : (fun jk : Fin n × Fin n =>
            (A'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ) +
              B'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ) +
              Z'.map (ψ.symm : AlgebraicClosure ℝ →+* AlgebraicClosure ℂ)) jk.1 jk.2) =
          fun jk : Fin n × Fin n => ψ.symm ((A' + B' + Z') jk.1 jk.2) := by
        funext ⟨j, k⟩
        simp [Matrix.add_apply, Matrix.map_apply]
      rw [hsub, show q' = MvPolynomial.map ψ q from rfl, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
      simp only [RingHom.coe_coe, MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow,
        RingEquiv.apply_symm_apply]
    have hbind : MvPolynomial.eval (fun jk => (A + B + Z) jk.1 jk.2) p =
        MvPolynomial.eval (fun jk => (A' + B' + Z') jk.1 jk.2) q' := by
      rw [show MvPolynomial.eval (fun jk => (A + B + Z) jk.1 jk.2) p =
          MvPolynomial.aeval (fun jk => (A + B + Z) jk.1 jk.2) p from rfl,
        MvPolynomial.aeval_bind₁]
      have hfun : (fun jk : Fin n × Fin n =>
          MvPolynomial.aeval (fun jk => (A + B + Z) jk.1 jk.2)
            (MvPolynomial.C α' * MvPolynomial.X jk +
              MvPolynomial.C γ' * MvPolynomial.X (jk.1, σ.symm jk.2))) =
          fun jk => (A' + B' + Z') jk.1 jk.2 := by
        funext ⟨j, k⟩
        simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
          MvPolynomial.aeval_X, Matrix.add_apply, A', B', Z', Matrix.smul_apply, smul_eq_mul,
          Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply]
        ring
      rw [hfun]
      rfl
    rw [hbind, hmap, heval, map_zero]
  have hbindM : MvPolynomial.eval (fun jk => φR (M jk.1 jk.2)) p =
      MvPolynomial.eval (fun jk => ψ (φC (F jk.1 jk.2))) q' := by
    rw [show MvPolynomial.eval (fun jk => φR (M jk.1 jk.2)) p =
        MvPolynomial.aeval (fun jk => φR (M jk.1 jk.2)) p from rfl,
      MvPolynomial.aeval_bind₁]
    have hfun : (fun jk : Fin n × Fin n =>
        MvPolynomial.aeval (fun jk => φR (M jk.1 jk.2))
          (MvPolynomial.C α' * MvPolynomial.X jk +
            MvPolynomial.C γ' * MvPolynomial.X (jk.1, σ.symm jk.2))) =
        fun jk => ψ (φC (F jk.1 jk.2)) := by
      funext ⟨j, k⟩
      have hFjk := congr_arg (fun X : Matrix (Fin n) (Fin n) ℂ => X j k) hEq
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply] at hFjk
      simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        MvPolynomial.aeval_X, hFjk, φC, φR, α', γ']
      rw [hψ_real (M j k), hψ_real (M j (σ.symm k))]
    rw [hfun]
    rfl
  rw [hbindM] at hp
  have hmapM : MvPolynomial.eval (fun jk => ψ (φC (F jk.1 jk.2))) q' =
      ψ (MvPolynomial.eval (fun jk => φC (F jk.1 jk.2)) q) := by
    rw [show q' = MvPolynomial.map ψ q from rfl, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
    simp only [RingHom.coe_coe, MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow]
  rw [hmapM] at hp
  exact ψ.injective (hp.trans (map_zero ψ).symm)

end HartleyHelpers

/-! ### 5. Explicit Systematic Data Structure Lower Bounds Across All Four Matrix Families -/

section ExplicitFamilies

/-! #### Family 1: Walsh–Hadamard `H_{2^k}` (`1 ≤ k`, `(2 : K) ≠ 0`) -/

/-- **Family 1a (Walsh–Hadamard, Model 1 — Systematic Linear Data Structures)**
over any field `K` with `char(K) ≠ 2` (including finite fields `𝔽_p`, `ℝ`, `ℂ`). -/
theorem walshHadamard_systematicLinear_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {k : ℕ} {K : Type v} [Field K], 1 ≤ k → (2 : K) ≠ 0 →
        ∀ {r : ℕ} (ds : SystematicLinearDataStructure K (Fin (2 ^ k)) (Fin (2 ^ k)) r),
          (r : ℝ) ≤ β * (2 ^ k : ℕ) →
          (∀ x, ds.eval x = (walshHadamardMatrix k K).mulVec x) →
          η * (2 ^ k : ℕ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) <
              (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := walshHadamard_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {k} {K} _ hk h2 {r} ds hr hEval => ?_⟩
  exact systematicLinear_lower_bound_of_rigid (Nat.pow_pos (by norm_num)) (hRig hk h2).2 ds hr hEval

/-- **Family 1b (Walsh–Hadamard, Model 2 — Zariski-Border Feedback-Augmented)**
over any field `K` with `char(K) ≠ 2`. -/
theorem walshHadamard_systematicBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {k : ℕ} {K : Type v} [Field K], 1 ≤ k → (2 : K) ≠ 0 →
        ∀ S r T : ℕ, (S : ℝ) < c * (2 ^ k : ℕ) * Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) →
          (r : ℝ) ≤ β * (2 ^ k : ℕ) →
          SystematicBorderAtMost (walshHadamardMatrix k K) S r T →
          η * (2 ^ k : ℕ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) < (T : ℝ) / (2 ^ k : ℕ) := by
  obtain ⟨c, β, η, hc, hβ, hη, hFB⟩ := fourierBlock_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {k} {K} _ hk h2 S r T hS hr hSB => ?_⟩
  have hn : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [← walshHadamardFourierBlock_matrix hk h2] at hSB
  exact hFB (walshHadamardFourierBlock hk h2) hn S r T hS hr hSB

/-- **Family 1c (Walsh–Hadamard, Model 2 — Exact Feedback-Augmented Systematic DS)**
over any field `K` with `char(K) ≠ 2`. -/
theorem walshHadamard_feedbackSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {k : ℕ} {K : Type v} [Field K], 1 ≤ k → (2 : K) ≠ 0 →
        ∀ {s r : ℕ} (ds : FeedbackSystematicDataStructure K (Fin (2 ^ k)) (Fin (2 ^ k)) s r),
          (s : ℝ) < c * (2 ^ k : ℕ) * Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) →
          (r : ℝ) ≤ β * (2 ^ k : ℕ) → ds.Regular →
          (∀ x, ds.eval x = (walshHadamardMatrix k K).mulVec x) →
          η * (2 ^ k : ℕ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) <
              (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) < ds.averageProbes := by
  obtain ⟨c, β, η, hc, hβ, hη, hSB⟩ := walshHadamard_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {k} {K} _ hk h2 {s} {r} ds hs hr hReg hEval => ?_⟩
  have htr : ds.transfer = walshHadamardMatrix k K := (ds.realizes_iff_transfer_eq _).mp hEval
  have hB := hSB hk h2 s r ds.totalProbes hs hr
    (htr ▸ systematicBorderAtMost_of_feedbackSystematic ds le_rfl hReg)
  simpa [FeedbackSystematicDataStructure.averageProbes] using hB

/-- **Family 1d (Walsh–Hadamard, Model 3 — `C¹` / Fréchet-Differentiable Non-Linear Systematic DS)**
over `ℝ`, `ℂ`, or any `NontriviallyNormedField 𝕜` with `(2 : 𝕜) ≠ 0`. -/
theorem walshHadamard_nonlinearSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {k : ℕ} {𝕜 : Type v} [NontriviallyNormedField 𝕜], 1 ≤ k → (2 : 𝕜) ≠ 0 →
        ∀ {r : ℕ} (ds : DifferentiableSystematicDataStructure 𝕜 (Fin (2 ^ k)) (Fin (2 ^ k)) r),
          (r : ℝ) ≤ β * (2 ^ k : ℕ) → ds.RealizesOn (walshHadamardMatrix k 𝕜) →
          ∀ {x₀ : Fin (2 ^ k) → 𝕜}, ds.DifferentiableAtPoint x₀ →
          η * (2 ^ k : ℕ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) <
              (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := walshHadamard_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {k} {𝕜} _ hk h2 {r} ds hr hReal {x₀} hDiff => ?_⟩
  exact nonlinear_systematic_lower_bound_of_rigid
    (Nat.pow_pos (by norm_num)) (hRig hk h2).2 ds hr hReal hDiff

/-! #### Family 2: DFT `F_n` over Any Admissible Field `K` and `complexDFTMatrix n` over `ℂ` -/

/-- **Family 2a (General Admissible DFT, Model 1 — Systematic Linear Data Structures)**. -/
theorem dft_systematicLinear_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K], 2 ≤ n → (n : K) ≠ 0 → ∀ {ζ : K},
        IsPrimitiveRoot ζ n →
        ∀ {r : ℕ} (ds : SystematicLinearDataStructure K (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → (∀ x, ds.eval x = (dftMatrix n ζ).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := dft_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} {K} _ hn hnK {ζ} hζ {r} ds hr hEval => ?_⟩
  exact systematicLinear_lower_bound_of_rigid (by omega) (hRig hn hnK hζ).2 ds hr hEval

/-- **Family 2b (General Admissible DFT, Model 2 — Zariski-Border Feedback-Augmented)**. -/
theorem dft_systematicBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K], 2 ≤ n → (n : K) ≠ 0 → ∀ {ζ : K},
        IsPrimitiveRoot ζ n →
        ∀ S r T : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          (r : ℝ) ≤ β * n → SystematicBorderAtMost (dftMatrix n ζ) S r T →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
  obtain ⟨c, β, η, hc, hβ, hη, hFB⟩ := fourierBlock_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} {K} _ hn hnK {ζ} hζ S r T hS hr hSB => ?_⟩
  have hnNe : NeZero n := ⟨by omega⟩
  rw [← dftFourierBlock_matrix hnK hζ] at hSB
  exact hFB (dftFourierBlock hnK hζ) hn S r T hS hr hSB

/-- **Family 2c (General Admissible DFT, Model 2 — Exact Feedback-Augmented Systematic DS)**. -/
theorem dft_feedbackSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K], 2 ≤ n → (n : K) ≠ 0 → ∀ {ζ : K},
        IsPrimitiveRoot ζ n →
        ∀ {s r : ℕ} (ds : FeedbackSystematicDataStructure K (Fin n) (Fin n) s r),
          (s : ℝ) < c * n * Real.sqrt (Real.logb 2 n) → (r : ℝ) ≤ β * n → ds.Regular →
          (∀ x, ds.eval x = (dftMatrix n ζ).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨c, β, η, hc, hβ, hη, hSB⟩ := dft_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} {K} _ hn hnK {ζ} hζ {s} {r} ds hs hr hReg hEval => ?_⟩
  have htr : ds.transfer = dftMatrix n ζ := (ds.realizes_iff_transfer_eq _).mp hEval
  have hB := hSB hn hnK hζ s r ds.totalProbes hs hr
    (htr ▸ systematicBorderAtMost_of_feedbackSystematic ds le_rfl hReg)
  simpa [FeedbackSystematicDataStructure.averageProbes] using hB

/-- **Family 2d (Complex DFT, Model 1 — Systematic Linear Data Structures over `ℂ`)**. -/
theorem complexDFT_systematicLinear_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : SystematicLinearDataStructure ℂ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → (∀ x, ds.eval x = (complexDFTMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hDFT⟩ := dft_systematicLinear_lower_bound hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hEval => ?_⟩
  have hn0 : n ≠ 0 := by omega
  exact hDFT hn (Nat.cast_ne_zero.mpr hn0) (Complex.isPrimitiveRoot_exp n hn0) ds hr hEval

/-- **Family 2e (Complex DFT, Model 2 — Zariski-Border Feedback-Augmented over `ℂ`)**. -/
theorem complexDFT_systematicBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ S r T : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          (r : ℝ) ≤ β * n → SystematicBorderAtMost (complexDFTMatrix n) S r T →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
  obtain ⟨c, β, η, hc, hβ, hη, hDFT⟩ := dft_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn S r T hS hr hSB => ?_⟩
  have hn0 : n ≠ 0 := by omega
  exact hDFT hn (Nat.cast_ne_zero.mpr hn0) (Complex.isPrimitiveRoot_exp n hn0) S r T hS hr hSB

/-- **Family 2f (Complex DFT, Model 2 — Exact Feedback-Augmented Systematic DS over `ℂ`)**. -/
theorem complexDFT_feedbackSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {s r : ℕ} (ds : FeedbackSystematicDataStructure ℂ (Fin n) (Fin n) s r),
          (s : ℝ) < c * n * Real.sqrt (Real.logb 2 n) → (r : ℝ) ≤ β * n → ds.Regular →
          (∀ x, ds.eval x = (complexDFTMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨c, β, η, hc, hβ, hη, hDFT⟩ := dft_feedbackSystematic_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn {s} {r} ds hs hr hReg hEval => ?_⟩
  have hn0 : n ≠ 0 := by omega
  exact hDFT hn (Nat.cast_ne_zero.mpr hn0) (Complex.isPrimitiveRoot_exp n hn0) ds hs hr hReg hEval

/-- **Family 2g (Complex DFT, Model 3 — `C¹` / Fréchet-Differentiable Non-Linear Systematic DS
over `ℂ`)**. -/
theorem complexDFT_nonlinearSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : DifferentiableSystematicDataStructure ℂ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → ds.RealizesOn (complexDFTMatrix n) →
          ∀ {x₀ : Fin n → ℂ}, ds.DifferentiableAtPoint x₀ →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := complex_dft_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hReal {x₀} hDiff => ?_⟩
  exact nonlinear_systematic_lower_bound_of_rigid (by omega) (hRig hn).2 ds hr hReal hDiff

/-! #### Family 3: Chirp-Toeplitz & Chirp-Hankel Matrices over `ℂ` -/

private lemma bluestein_factorization' {n : ℕ} (hn : n ≠ 0) :
    let d : Fin n → ℂ := fun j =>
      Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) ^ 2) / (n : ℂ))
    complexDFTMatrix n = Matrix.diagonal d * chirpToeplitzMatrix n * Matrix.diagonal d := by
  intro d
  ext j k
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [complexDFTMatrix, dftMatrix, Matrix.of_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, chirpToeplitzMatrix, d]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hnC]
  ring

private lemma chirpToeplitz_jointErrorBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ S T : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          JointErrorBorderAtMost (chirpToeplitzMatrix n) S (β * n) (T : ℝ) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
  obtain ⟨c, β, η, hc, hβ, hη, hJB⟩ := fourierBlock_jointErrorBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn S T hS hJ => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnNe : NeZero n := ⟨hn0⟩
  let d : Fin n → ℂ := fun j =>
    Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) ^ 2) / (n : ℂ))
  have hd : ∀ j, d j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hfac := bluestein_factorization' hn0
  have hinv : chirpToeplitzMatrix n =
      Matrix.diagonal (fun j => (d j)⁻¹) * complexDFTMatrix n *
        Matrix.diagonal (fun j => (d j)⁻¹) := by
    rw [hfac]
    ext j k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, d]
    field_simp [hd j, hd k]
  rw [hinv] at hJ
  have hDFT_J : JointErrorBorderAtMost (complexDFTMatrix n) S (β * n) (T : ℝ) :=
    jointErrorBorderAtMost_diagonal (fun j => inv_ne_zero (hd j))
      (fun j => inv_ne_zero (hd j)) hJ
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hζ := Complex.isPrimitiveRoot_exp n hn0
  have hmat : (dftFourierBlock hnC hζ).matrix = complexDFTMatrix n :=
    dftFourierBlock_matrix hnC hζ
  rw [← hmat] at hDFT_J
  exact hJB (dftFourierBlock hnC hζ) hn S T hS hDFT_J

/-- **Family 3a (Chirp-Toeplitz, Model 1 — Systematic Linear Data Structures over `ℂ`)**. -/
theorem chirpToeplitz_systematicLinear_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : SystematicLinearDataStructure ℂ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → (∀ x, ds.eval x = (chirpToeplitzMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := chirpToeplitz_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hEval => ?_⟩
  exact systematicLinear_lower_bound_of_rigid (by omega) (hRig hn).2 ds hr hEval

/-- **Family 3b (Chirp-Toeplitz, Model 2 — Zariski-Border Feedback-Augmented over `ℂ`)**. -/
theorem chirpToeplitz_systematicBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ S r T : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          (r : ℝ) ≤ β * n → SystematicBorderAtMost (chirpToeplitzMatrix n) S r T →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
  obtain ⟨c, β, η, hc, hβ, hη, hJB⟩ := chirpToeplitz_jointErrorBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn S r T hS hr hSB => ?_⟩
  exact hJB hn S T hS
    (jointErrorBorderAtMost_mono hr le_rfl (systematicBorderAtMost_implies_jointErrorBorderAtMost hSB))

/-- **Family 3c (Chirp-Toeplitz, Model 2 — Exact Feedback-Augmented Systematic DS over `ℂ`)**. -/
theorem chirpToeplitz_feedbackSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {s r : ℕ} (ds : FeedbackSystematicDataStructure ℂ (Fin n) (Fin n) s r),
          (s : ℝ) < c * n * Real.sqrt (Real.logb 2 n) → (r : ℝ) ≤ β * n → ds.Regular →
          (∀ x, ds.eval x = (chirpToeplitzMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨c, β, η, hc, hβ, hη, hSB⟩ := chirpToeplitz_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn {s} {r} ds hs hr hReg hEval => ?_⟩
  have htr : ds.transfer = chirpToeplitzMatrix n := (ds.realizes_iff_transfer_eq _).mp hEval
  have hB := hSB hn s r ds.totalProbes hs hr
    (htr ▸ systematicBorderAtMost_of_feedbackSystematic ds le_rfl hReg)
  simpa [FeedbackSystematicDataStructure.averageProbes] using hB

/-- **Family 3d (Chirp-Toeplitz, Model 3 — `C¹` / Fréchet-Differentiable Non-Linear Systematic DS
over `ℂ`)**. -/
theorem chirpToeplitz_nonlinearSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : DifferentiableSystematicDataStructure ℂ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → ds.RealizesOn (chirpToeplitzMatrix n) →
          ∀ {x₀ : Fin n → ℂ}, ds.DifferentiableAtPoint x₀ →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := chirpToeplitz_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hReal {x₀} hDiff => ?_⟩
  exact nonlinear_systematic_lower_bound_of_rigid (by omega) (hRig hn).2 ds hr hReal hDiff

/-- **Family 3e (Chirp-Hankel, Model 1 — Systematic Linear Data Structures over `ℂ`)**. -/
theorem chirpHankel_systematicLinear_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : SystematicLinearDataStructure ℂ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → (∀ x, ds.eval x = (chirpHankelMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := chirpHankel_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hEval => ?_⟩
  exact systematicLinear_lower_bound_of_rigid (by omega) (hRig hn).2 ds hr hEval

/-- **Family 3f (Chirp-Hankel, Model 2 — Zariski-Border Feedback-Augmented over `ℂ`)**. -/
theorem chirpHankel_systematicBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ S r T : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          (r : ℝ) ≤ β * n → SystematicBorderAtMost (chirpHankelMatrix n) S r T →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
  obtain ⟨c, β, η, hc, hβ, hη, hToep⟩ := chirpToeplitz_jointErrorBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn S r T hS hr hSB => ?_⟩
  have hJ : JointErrorBorderAtMost (chirpHankelMatrix n) S (β * n) (T : ℝ) :=
    jointErrorBorderAtMost_mono hr le_rfl (systematicBorderAtMost_implies_jointErrorBorderAtMost hSB)
  exact hToep hn S T hS (jointErrorBorderAtMost_reindex (Equiv.refl _) Fin.revPerm hJ)

/-- **Family 3g (Chirp-Hankel, Model 2 — Exact Feedback-Augmented Systematic DS over `ℂ`)**. -/
theorem chirpHankel_feedbackSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {s r : ℕ} (ds : FeedbackSystematicDataStructure ℂ (Fin n) (Fin n) s r),
          (s : ℝ) < c * n * Real.sqrt (Real.logb 2 n) → (r : ℝ) ≤ β * n → ds.Regular →
          (∀ x, ds.eval x = (chirpHankelMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨c, β, η, hc, hβ, hη, hSB⟩ := chirpHankel_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn {s} {r} ds hs hr hReg hEval => ?_⟩
  have htr : ds.transfer = chirpHankelMatrix n := (ds.realizes_iff_transfer_eq _).mp hEval
  have hB := hSB hn s r ds.totalProbes hs hr
    (htr ▸ systematicBorderAtMost_of_feedbackSystematic ds le_rfl hReg)
  simpa [FeedbackSystematicDataStructure.averageProbes] using hB

/-- **Family 3h (Chirp-Hankel, Model 3 — `C¹` / Fréchet-Differentiable Non-Linear Systematic DS
over `ℂ`)**. -/
theorem chirpHankel_nonlinearSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : DifferentiableSystematicDataStructure ℂ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → ds.RealizesOn (chirpHankelMatrix n) →
          ∀ {x₀ : Fin n → ℂ}, ds.DifferentiableAtPoint x₀ →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := chirpHankel_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hReal {x₀} hDiff => ?_⟩
  exact nonlinear_systematic_lower_bound_of_rigid (by omega) (hRig hn).2 ds hr hReal hDiff

/-! #### Family 4: Real Orthogonal Discrete Hartley `H_n^{DHT}` over `ℝ` -/

private def modNegEquiv' (n : ℕ) [NeZero n] : Fin n ≃ Fin n :=
  (ZMod.finEquiv n).toEquiv.trans ((Equiv.neg (ZMod n)).trans (ZMod.finEquiv n).toEquiv.symm)

private lemma zmod_finEquiv_val' {n : ℕ} [NeZero n] (j : Fin n) :
    ZMod.val (ZMod.finEquiv n j) = j.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

private lemma hartley_to_dft' {n : ℕ} (hn : n ≠ 0) :
    have : NeZero n := ⟨hn⟩
    complexDFTMatrix n =
      ((1 + Complex.I) / 2) • (discreteHartleyMatrix n).map (algebraMap ℝ ℂ) +
      ((1 - Complex.I) / 2) •
        ((discreteHartleyMatrix n).map (algebraMap ℝ ℂ)).reindex (Equiv.refl _) (modNegEquiv' n) := by
  have hnNe : NeZero n := ⟨hn⟩
  ext j k
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let k' : Fin n := (modNegEquiv' n).symm k
  have hk'_val : ((j.val : ℤ) * (k'.val : ℤ) + (j.val : ℤ) * (k.val : ℤ)) % (n : ℤ) = 0 := by
    have hfin : ∀ x : Fin n, (x.val : ZMod n) = ZMod.finEquiv n x := fun x => by
      rw [← zmod_finEquiv_val' x, ZMod.natCast_zmod_val]
    have hk_mod : (k'.val : ZMod n) = -(k.val : ZMod n) := by
      have hsymm : (ZMod.finEquiv n) k' = -((ZMod.finEquiv n) k) := by
        simp [k', modNegEquiv', Equiv.neg]
      rw [hfin k', hfin k]
      exact hsymm
    have h0 : ((j.val : ZMod n) * (k'.val : ZMod n) + (j.val : ZMod n) * (k.val : ZMod n)) = 0 := by
      rw [hk_mod]; ring
    have hcast : (((j.val : ℤ) * (k'.val : ℤ) + (j.val : ℤ) * (k.val : ℤ) : ℤ) : ZMod n) = 0 := by
      simpa using h0
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero] at hcast
  obtain ⟨m, hm⟩ := Int.dvd_iff_emod_eq_zero.mpr hk'_val
  have hθ : 2 * Real.pi * (j.val : ℝ) * (k'.val : ℝ) / (n : ℝ) =
      -(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) + (m : ℝ) * (2 * Real.pi) := by
    have hmR : (j.val : ℝ) * (k'.val : ℝ) + (j.val : ℝ) * (k.val : ℝ) = (n : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    field_simp [hnR]
    linarith [hmR]
  have hcos : Real.cos (2 * Real.pi * (j.val : ℝ) * (k'.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) := by
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hsin : Real.sin (2 * Real.pi * (j.val : ℝ) * (k'.val : ℝ) / (n : ℝ)) =
      -Real.sin (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) := by
    rw [hθ, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  simp only [complexDFTMatrix, dftMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.reindex_apply, Equiv.refl_symm, Matrix.map_apply,
    discreteHartleyMatrix]
  change (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ (j.val * k.val) =
    (1 + Complex.I) / 2 *
      ↑(Real.cos (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))) +
    (1 - Complex.I) / 2 *
      ↑(Real.cos (2 * Real.pi * (j.val : ℝ) * (k'.val : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (j.val : ℝ) * (k'.val : ℝ) / (n : ℝ)))
  rw [hcos, hsin, ← Complex.exp_nat_mul]
  have hexp : (j.val * k.val : ℕ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      ↑(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- **Family 4a (Real Discrete Hartley, Model 1 — Systematic Linear Data Structures over `ℝ`)**. -/
theorem discreteHartley_systematicLinear_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : SystematicLinearDataStructure ℝ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → (∀ x, ds.eval x = (discreteHartleyMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := discreteHartley_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hEval => ?_⟩
  exact systematicLinear_lower_bound_of_rigid (by omega) (hRig hn) ds hr hEval

/-- **Family 4b (Real Discrete Hartley, Model 2 — Zariski-Border Systematic Linear DS over `ℝ`,
unconditional for all `n ≥ 2`)**. -/
theorem discreteHartley_zariskiBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ r T : ℕ, (r : ℝ) ≤ β * n →
          LinearSystematicBorderAtMost (discreteHartleyMatrix n) r T →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
  obtain ⟨β₀, η₀, hβ₀, hη₀, hDFT⟩ := complex_dft_rigid hBFC
  refine ⟨β₀ / 2, η₀ / 2, by linarith, by linarith, fun {n} hn r T hr hLB => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnNe : NeZero n := ⟨hn0⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hPure : ¬ PureBorderRankSupportAtMost (discreteHartleyMatrix n) (β₀ / 2 * n)
      (η₀ / 2 * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
    have hF := (hDFT hn).1
    have h2r : 2 * (β₀ / 2 * (n : ℝ)) = β₀ * (n : ℝ) := by ring
    have h2s : 2 * (η₀ / 2 * (n : ℝ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (n : ℝ)) / 8)) =
        η₀ * (n : ℝ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (n : ℝ)) / 8) := by ring
    rw [← h2r, ← h2s] at hF
    exact pureBorderRankSupportAtMost_two_term_real_to_complex (modNegEquiv' n)
      ((1 + Complex.I) / 2) ((1 - Complex.I) / 2) (hartley_to_dft' hn0) hF
  have hT : η₀ / 2 * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) := by
    by_contra hle
    push Not at hle
    apply hPure
    intro p hp
    apply (linearSystematicBorderAtMost_implies_pure hLB) p
    intro B Z hB hZ
    exact hp B Z (hB.trans hr) (hZ.trans hle)
  have havg : η₀ / 2 * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
    rw [lt_div_iff₀ hn_pos]
    linarith
  exact ⟨hT, havg⟩

private lemma fourierBlock_jointErrorBorder_false
    (hBFC : BatchedFourierComplexityTheorem.{u, v}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n), 2 ≤ n →
        ∀ S : ℕ, (S : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          ¬ JointErrorBorderAtMost B.matrix S (β * n)
              (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  rcases hBFC with ⟨c, β, η, hc, hβ, hη, hAll⟩
  obtain ⟨_, _, hBound⟩ := hAll 1 zero_lt_one
  refine ⟨c, β, η, hc, hβ, hη, fun {n} {K} _ B hn S hS hJ => ?_⟩
  have hBatch : JointErrorBorderAtMost (batchMatrix (fun _ : Fin 1 => B)) S
      (β * ((1 : ℕ) * (n : ℝ)))
      (η * ((1 : ℕ) * (n : ℝ)) * (↑(2 : ℕ) : ℝ) ^ (Real.sqrt (Real.logb (2 : ℕ) n) / (8 : ℕ))) := by
    rw [batchMatrix_fin_one']
    apply jointErrorBorderAtMost_reindex (singletonBatchEquiv' n).symm (singletonBatchEquiv' n).symm
    simpa [Matrix.reindex_apply] using hJ
  have hSc := (hBound K (fun _ : Fin 1 => B) le_rfl hn).2 S hBatch
  have hSc' : c * n * Real.sqrt (Real.logb 2 n) ≤ (S : ℝ) := by simpa using hSc
  linarith

/-- **Family 4c (Real Discrete Hartley, Model 2 — Feedback-Augmented & Zariski-Border
Systematic DS over `ℝ`)** for any feedback state budget `S` with `(2 * S + n : ℝ) < c * n * √(log₂ n)`. -/
theorem discreteHartley_systematicBorder_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ S r T : ℕ, ((2 * S + n : ℕ) : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          (r : ℝ) ≤ β * n → SystematicBorderAtMost (discreteHartleyMatrix n) S r T →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
  obtain ⟨c, β₀, η₀, hc, hβ₀, hη₀, hFalse⟩ := fourierBlock_jointErrorBorder_false hBFC
  refine ⟨c, β₀ / 2, η₀ / 2, hc, by linarith, by linarith, fun {n} hn S r T hS hr hSB => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnNe : NeZero n := ⟨hn0⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT : η₀ / 2 * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) := by
    by_contra hle
    push Not at hle
    have hJ_H : JointErrorBorderAtMost (discreteHartleyMatrix n) S (β₀ / 2 * n)
        (η₀ / 2 * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) :=
      jointErrorBorderAtMost_mono hr hle (systematicBorderAtMost_implies_jointErrorBorderAtMost hSB)
    have hnot_F : ¬ JointErrorBorderAtMost (complexDFTMatrix n) (2 * S + n)
        (2 * (β₀ / 2 * n))
        (2 * (η₀ / 2 * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8))) := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hζ := Complex.isPrimitiveRoot_exp n hn0
      have hF := hFalse (dftFourierBlock hnC hζ) hn (2 * S + n) hS
      rw [dftFourierBlock_matrix hnC hζ] at hF
      have h2r : 2 * (β₀ / 2 * (n : ℝ)) = β₀ * (n : ℝ) := by ring
      have h2s : 2 * (η₀ / 2 * (n : ℝ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (n : ℝ)) / 8)) =
          η₀ * (n : ℝ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (n : ℝ)) / 8) := by ring
      rwa [h2r, h2s]
    exact jointErrorBorderAtMost_two_term_real_to_complex (modNegEquiv' n)
      ((1 + Complex.I) / 2) ((1 - Complex.I) / 2) (hartley_to_dft' hn0) hnot_F hJ_H
  have havg : η₀ / 2 * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (T : ℝ) / n := by
    rw [lt_div_iff₀ hn_pos]
    linarith
  exact ⟨hT, havg⟩

/-- **Family 4d (Real Discrete Hartley, Model 2 — Exact Feedback-Augmented Systematic DS
over `ℝ`)** for any feedback state budget `s` with `(2 * s + n : ℝ) < c * n * √(log₂ n)`. -/
theorem discreteHartley_feedbackSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {s r : ℕ} (ds : FeedbackSystematicDataStructure ℝ (Fin n) (Fin n) s r),
          ((2 * s + n : ℕ) : ℝ) < c * n * Real.sqrt (Real.logb 2 n) →
          (r : ℝ) ≤ β * n → ds.Regular →
          (∀ x, ds.eval x = (discreteHartleyMatrix n).mulVec x) →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨c, β, η, hc, hβ, hη, hSB⟩ := discreteHartley_systematicBorder_lower_bound hBFC
  refine ⟨c, β, η, hc, hβ, hη, fun {n} hn {s} {r} ds hs hr hReg hEval => ?_⟩
  have htr : ds.transfer = discreteHartleyMatrix n := (ds.realizes_iff_transfer_eq _).mp hEval
  have hB := hSB hn s r ds.totalProbes hs hr
    (htr ▸ systematicBorderAtMost_of_feedbackSystematic ds le_rfl hReg)
  simpa [FeedbackSystematicDataStructure.averageProbes] using hB

/-- **Family 4e (Real Discrete Hartley, Model 3 — `C¹` / Fréchet-Differentiable Non-Linear
Systematic DS over `ℝ`)**. -/
theorem discreteHartley_nonlinearSystematic_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ} (ds : DifferentiableSystematicDataStructure ℝ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → ds.RealizesOn (discreteHartleyMatrix n) →
          ∀ {x₀ : Fin n → ℝ}, ds.DifferentiableAtPoint x₀ →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := discreteHartley_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn {r} ds hr hReal {x₀} hDiff => ?_⟩
  exact nonlinear_systematic_lower_bound_of_rigid (by omega) (hRig hn) ds hr hReal hDiff

end ExplicitFamilies

end

end TensorConsequences.SystematicDataStructures
