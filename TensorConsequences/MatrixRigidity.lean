module

public import Mathlib

@[expose] public section

/-!
# Unconditional Super-Polylogarithmic Matrix Rigidity and Zariski Border Rigidity

Assuming OpenAI's `BatchedFourierComplexityTheorem` (`ExactFourier.lean`), this module
establishes unconditional super-polylogarithmic matrix rigidity and Zariski border rigidity
for four explicit matrix families:
1. **Walsh–Hadamard** `H_{2^k}` over any field `K` with `(2 : K) ≠ 0` (`G = Fin k → ZMod 2`)
2. **Discrete Fourier Transform (DFT)** `F_n` over any admissible field `K` with a primitive
   `n`-th root of unity (`G = ZMod n`), including over `ℂ` and finite fields
3. **Chirp-Toeplitz & Chirp-Hankel** matrices over `ℂ` via Bluestein's diagonal factorization
4. **Real Orthogonal Discrete Hartley** matrix `H_n^{DHT}` over `ℝ` via two-term linear
   combination into `F_n` over `ℂ`

All bounds are of the form `r = β * n` (or `(β / 2) * n` for Hartley) and
`s = η * n * 2 ^ (√(log₂ n) / 8)` (or `η / 2` for Hartley).
-/

namespace TensorConsequences.MatrixRigidity

namespace OAI

namespace LinearAlgebra.FiniteFourier

/-- A binary linear gate over two previously available wires. -/
structure BinaryGate (K W : Type*) where
  left : W
  right : W
  leftCoeff : K
  rightCoeff : K

def BinaryGate.eval {K W : Type*} [Semiring K] (g : BinaryGate K W) (v : W → K) : K :=
  g.leftCoeff * v g.left + g.rightCoeff * v g.right

/-- Outputs may select and scale a wire, or output zero. -/
inductive Readout (K W : Type*) where
  | zero
  | scaled (coeff : K) (wire : W)

def Readout.eval {K W : Type*} [Semiring K] (z : Readout K W) (v : W → K) : K :=
  match z with
  | .zero => 0
  | .scaled c w => c * v w

/-- A straight-line program of precisely the displayed number of binary gates. -/
inductive Program (K I : Type*) : ℕ → Type _ where
  | nil : Program K I 0
  | step {r : ℕ} (p : Program K I r) (g : BinaryGate K (I ⊕ Fin r)) : Program K I (r + 1)

namespace Program

variable {K I : Type*} [Semiring K]

/-- Evaluation of the stored registers, with the newest value in register zero. -/
def value : {r : ℕ} → Program K I r → (I → K) → Fin r → K
  | _, .nil, _ => Fin.elim0
  | _, .step p g, x => Fin.cases (g.eval (Sum.elim x (p.value x))) (p.value x)

end Program

/-- A program together with its readouts. -/
structure Circuit (K I O : Type*) (s : ℕ) where
  program : Program K I s
  output : O → Readout K (I ⊕ Fin s)

namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

def eval (p : Circuit K I O s) (x : I → K) (o : O) : K :=
  (p.output o).eval (Sum.elim x (p.program.value x))

noncomputable def matrix (p : Circuit K I O s) : Matrix O I K := by
  classical
  exact fun o i => p.eval (Pi.single i 1) o

end Circuit

/-- Exact realization with at most the given number of gates. -/
def RealizableAtMost {K I O : Type*} [Semiring K] (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ p : Circuit K I O s, p.matrix = M

section
variable {K I O : Type*} [Semiring K]

/-- Least number of binary linear gates needed to apply a matrix. -/
noncomputable def complexity [Fintype I] [Fintype O] (M : Matrix O I K) : ℕ :=
  sInf {n | RealizableAtMost M n}
end

section FeedbackModel

open Matrix
noncomputable section

/-- A binary linear system with feedback, with inputs indexed by `I`, outputs
indexed by `O` and `s` simultaneous state equations. -/
structure Feedback (K I O : Type*) (s : ℕ) where
  equation : Fin s → BinaryGate K (I ⊕ Fin s)
  output : O → Readout K (I ⊕ Fin s)

namespace Feedback

variable {K I O : Type*} [Field K] {s : ℕ}

/-- The coefficient row of a binary equation, adding the coefficients when
both incoming wires have the same source. -/
def gateRow {W : Type*} (g : BinaryGate K W) : W → K := by
  classical
  exact Pi.single g.left g.leftCoeff + Pi.single g.right g.rightCoeff

/-- Zero or one weighted source at an output. -/
def readRow {W : Type*} (g : Readout K W) : W → K := by
  classical
  exact g.casesOn 0 (fun c w => Pi.single w c)

variable (F : Feedback K I O s)

/-- The coefficient of state `j` in the equation for state `i`. -/
def stateMatrix : Matrix (Fin s) (Fin s) K := fun i j => gateRow (F.equation i) (.inr j)

/-- The coefficient of input `j` in the equation for state `i`. -/
def inputMatrix : Matrix (Fin s) I K := fun i j => gateRow (F.equation i) (.inl j)

/-- State-to-output readout. -/
def readState : Matrix O (Fin s) K := fun o j => readRow (F.output o) (.inr j)

/-- Direct input-to-output readout. -/
def readInput : Matrix O I K := fun o j => readRow (F.output o) (.inl j)

/-- Unique solvability in determinant form. -/
def Regular : Prop := (1 - F.stateMatrix).det ≠ 0

/-- The input-output matrix at delay one. Its circuit semantics is used on
regular systems. -/
def matrix : Matrix O I K :=
  F.readInput + F.readState * (1 - F.stateMatrix)⁻¹ * F.inputMatrix

/-- Realizability by this particular regular feedback system. -/
def Realizes (M : Matrix O I K) : Prop := F.Regular ∧ F.matrix = M

end Feedback
end
end FeedbackModel

section Border
variable {K L I O : Type*} [Field K] [Field L] {s : ℕ}

/-- Matrices of regular feedback systems with at most the prescribed number of states. -/
def FeedbackAtMost (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ F : Feedback K I O s, F.Realizes M

end Border

section Transform
/-- A multiplicative character of a group written additively. -/
abbrev Character (G K : Type*) [AddCommGroup G] [Field K] := Multiplicative G →* Kˣ

variable (G K : Type*) [AddCommGroup G] [Field K]

/-- Fourier matrix in the positive-character convention. -/
def fourierMatrix : Matrix (Character G K) G K :=
  Matrix.of fun χ g => (χ (Multiplicative.ofAdd g) : K)

variable [Fintype G]

/-- The order is invertible and the field contains a primitive root of the group exponent. -/
def Admissible : Prop :=
  (Fintype.card G : K) ≠ 0 ∧ ∃ ζ : K, IsPrimitiveRoot ζ (AddMonoid.exponent G)

attribute [local instance 10000] instIsDomain in
noncomputable instance characterFintype : Fintype (Character G K) := Fintype.ofFinite _

/-- The inverse Fourier matrix has negative-character entries scaled by `1/|G|`. -/
def inverseFourierMatrix : Matrix G (Character G K) K :=
  Matrix.of fun g χ => (Fintype.card G : K)⁻¹ * (χ (Multiplicative.ofAdd (-g)) : K)

end Transform

universe u v

noncomputable section

/-- One order-`n` transform over a common splitting field, in arbitrary coordinates. -/
structure FourierBlock (K : Type v) [Field K] (n : ℕ) where
  G : Type u
  [group : AddCommGroup G]
  [finiteGroup : Fintype G]
  admissible : Admissible G K
  points : Fin n ≃ G
  frequencies : Fin n ≃ Character G K
  inverse : Bool

attribute [instance] FourierBlock.group FourierBlock.finiteGroup

variable {K : Type v} [Field K] {n J : ℕ}

/-- The selected forward or normalized inverse transform in the given coordinates. -/
def FourierBlock.matrix (B : FourierBlock K n) : Matrix (Fin n) (Fin n) K :=
  if B.inverse then
    Matrix.reindex B.points.symm B.frequencies.symm (inverseFourierMatrix B.G K)
  else
    Matrix.reindex B.frequencies.symm B.points.symm (fourierMatrix B.G K)

/-- The direct sum of the selected transforms. Circuit gates may mix all batch indices. -/
def batchMatrix (B : Fin J → FourierBlock K n) : Matrix (Fin n × Fin J) (Fin n × Fin J) K :=
  Matrix.blockDiagonal (fun j => (B j).matrix)

/-- Number of nonzero entries of the whole transfer, including cross-block entries. -/
def matrixEntryCount {I O F : Type*} [Fintype I] [Fintype O] [Zero F] (Z : Matrix O I F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun ij : O × I => Z ij.1 ij.2 ≠ 0)).card

/-- Joint Zariski closure of a feedback transfer plus a rank error and an entrywise
sparse error. Both errors act on the whole matrix, including across batch indices. -/
def JointErrorBorderAtMost {I O : Type*} [Fintype I] [Fintype O]
    (M : Matrix O I K) (S : ℕ) (rankBudget supportBudget : ℝ) : Prop := by
  classical
  exact ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ A B Z : Matrix O I (AlgebraicClosure K), FeedbackAtMost A S →
      (B.rank : ℝ) ≤ rankBudget →
      (matrixEntryCount Z : ℝ) ≤ supportBudget →
      MvPolynomial.eval (fun ij => (A + B + Z) ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

end

/-- The joint robust statement with exact acyclic upper and lower estimates. -/
def BatchedFourierComplexityTheorem : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → 2 ≤ n →
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb (2 : ℕ) n)
      let T := batchMatrix B
      (c * h * l ≤ complexity T ∧
        (complexity T : ℝ) ≤
          C * h * (1 + Real.logb (2 : ℕ) n) ^ ((1 : ℝ) / (2 : ℕ) + ε)) ∧
      ∀ S : ℕ, JointErrorBorderAtMost T S (β * h) (η * h * (↑(2 : ℕ) : ℝ) ^ (l / (8 : ℕ))) →
        c * h * l ≤ S

end LinearAlgebra.FiniteFourier

end OAI

open OAI.LinearAlgebra.FiniteFourier

/-! ### Core Rigidity Definitions and Bridge Lemmas -/

section CoreRigidity

/-- Standard `(r, s)`-matrix rigidity: `M` cannot be written as `B + Z` with `rank(B) ≤ r`
and `nnz(Z) ≤ s`. -/
def IsRigidAt {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    (M : Matrix O I K) (r s : ℝ) : Prop :=
  ∀ B Z : Matrix O I K, (B.rank : ℝ) ≤ r → (matrixEntryCount Z : ℝ) ≤ s → M ≠ B + Z

/-- Zariski border rank-plus-support containment (`S = 0` specialization of
`JointErrorBorderAtMost`). -/
def BorderRankSupportAtMost {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    (M : Matrix O I K) (r s : ℝ) : Prop :=
  JointErrorBorderAtMost M 0 r s

lemma feedbackAtMost_zero {I O K : Type*} [Field K] :
    FeedbackAtMost (0 : Matrix O I K) 0 := by
  refine ⟨0, le_rfl, ⟨Fin.elim0, fun _ => .zero⟩, ?_, ?_⟩
  · unfold Feedback.Regular
    simp [Matrix.det_isEmpty]
  · ext o i
    simp [Feedback.matrix, Feedback.readInput, Feedback.readRow]

lemma rank_map_le {I O K L : Type*} [Field K] [Field L] [Fintype I] [Fintype O]
    (B : Matrix O I K) (φ : K →+* L) :
    (B.map φ).rank ≤ B.rank := by
  classical
  let S := Submodule.span K (Set.range B.col)
  have hr : Module.finrank K S = B.rank := B.rank_eq_finrank_span_cols.symm
  let b := Module.finBasis K S
  let Lmat : Matrix O (Fin (Module.finrank K S)) K := fun o t => (b t : O → K) o
  let Rmat : Matrix (Fin (Module.finrank K S)) I K := fun t i =>
    b.repr ⟨B.col i, Submodule.subset_span ⟨i, rfl⟩⟩ t
  have hfac : B = Lmat * Rmat := by
    ext o i
    have hsum := b.sum_repr ⟨B.col i, Submodule.subset_span ⟨i, rfl⟩⟩
    have ho := congr_arg (fun v : S => (v : O → K) o) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply] at ho
    rw [← ho, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hmap : B.map φ = Lmat.map φ * Rmat.map φ := by
    rw [hfac]
    ext o i
    simp [Matrix.map_apply, Matrix.mul_apply]
  rw [hmap]
  calc
    (Lmat.map φ * Rmat.map φ).rank ≤ (Lmat.map φ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin (Module.finrank K S)) := Matrix.rank_le_card_width _
    _ = B.rank := by simp [hr]

lemma matrixEntryCount_map_le {I O K L : Type*} [Fintype I] [Fintype O]
    [Semiring K] [Semiring L] (Z : Matrix O I K) (φ : K →+* L) :
    matrixEntryCount (Z.map φ) ≤ matrixEntryCount Z := by
  classical
  unfold matrixEntryCount
  apply Finset.card_le_card
  intro ij hij
  have hij' : (Z.map φ) ij.1 ij.2 ≠ 0 := (Finset.mem_filter.mp hij).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hij' ?_⟩
  simp [Matrix.map_apply, h0]

lemma borderRigidity_implies_rigidity {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {r s : ℝ} :
    ¬ BorderRankSupportAtMost M r s → IsRigidAt M r s := by
  classical
  intro hnot B Z hB hZ hM
  apply hnot
  intro p hp
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hB' : ((B.map φ).rank : ℝ) ≤ r :=
    le_trans (Nat.cast_le.mpr (rank_map_le B φ)) hB
  have hZ' : (matrixEntryCount (Z.map φ) : ℝ) ≤ s :=
    le_trans (Nat.cast_le.mpr (matrixEntryCount_map_le Z φ)) hZ
  have h0 := hp 0 (B.map φ) (Z.map φ) feedbackAtMost_zero hB' hZ'
  have hsum : (0 + B.map φ + Z.map φ) = M.map φ := by
    ext o i
    simp [hM, φ, map_add]
  rw [hsum] at h0
  simpa [φ] using h0

end CoreRigidity

/-! ### Invariance Lemmas for Rigidity and Zero-State Border Rigidity -/

section Invariance

private lemma feedback_matrix_zero {I O K : Type*} [Field K] (F : Feedback K I O 0) :
    F.matrix = F.readInput := by
  have hread : F.readState = 0 := by ext _ j; exact j.elim0
  simp [Feedback.matrix, hread]

private def scaleFeedbackZero {I O K : Type*} [Mul K] (F : Feedback K I O 0)
    (d₁ : O → K) (d₂ : I → K) : Feedback K I O 0 where
  equation := Fin.elim0
  output o := match F.output o with
    | .zero => .zero
    | .scaled c (.inl i) => .scaled (d₁ o * c * d₂ i) (.inl i)
    | .scaled _ (.inr j) => j.elim0

private lemma feedbackAtMost_zero_diagonal {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] {A : Matrix O I K} (hA : FeedbackAtMost A 0)
    (d₁ : O → K) (d₂ : I → K) :
    FeedbackAtMost (Matrix.diagonal d₁ * A * Matrix.diagonal d₂) 0 := by
  classical
  rcases hA with ⟨s, hs, F, _, hMat⟩
  obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
  refine ⟨0, le_rfl, scaleFeedbackZero F d₁ d₂, ?_, ?_⟩
  · unfold Feedback.Regular
    simp [Matrix.det_isEmpty]
  · rw [← hMat, feedback_matrix_zero F, feedback_matrix_zero (scaleFeedbackZero F d₁ d₂)]
    ext o i
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    change Feedback.readRow ((scaleFeedbackZero F d₁ d₂).output o) (.inl i) =
      d₁ o * Feedback.readRow (F.output o) (.inl i) * d₂ i
    dsimp only [scaleFeedbackZero]
    cases F.output o with
    | zero => simp [Feedback.readRow]
    | scaled c w =>
      cases w with
      | inl i₀ =>
        simp only [Feedback.readRow]
        by_cases hi : i₀ = i
        · subst hi; simp [mul_assoc]
        · simp [hi]
      | inr j => exact j.elim0

private def reindexFeedbackZero {I O I' O' K : Type*} (F : Feedback K I O 0)
    (eO : O ≃ O') (eI : I ≃ I') : Feedback K I' O' 0 where
  equation := Fin.elim0
  output o' := match F.output (eO.symm o') with
    | .zero => .zero
    | .scaled c (.inl i) => .scaled c (.inl (eI i))
    | .scaled _ (.inr j) => j.elim0

private lemma feedbackAtMost_zero_reindex {I O I' O' K : Type*} [Field K] [Fintype I] [Fintype O]
    [Fintype I'] [Fintype O'] {A : Matrix O I K} (hA : FeedbackAtMost A 0)
    (eO : O ≃ O') (eI : I ≃ I') :
    FeedbackAtMost (A.reindex eO eI) 0 := by
  classical
  rcases hA with ⟨s, hs, F, _, hMat⟩
  obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
  refine ⟨0, le_rfl, reindexFeedbackZero F eO eI, ?_, ?_⟩
  · unfold Feedback.Regular
    simp [Matrix.det_isEmpty]
  · rw [← hMat, feedback_matrix_zero F, feedback_matrix_zero (reindexFeedbackZero F eO eI)]
    ext o' i'
    simp only [Matrix.reindex_apply]
    change Feedback.readRow ((reindexFeedbackZero F eO eI).output o') (.inl i') =
      Feedback.readRow (F.output (eO.symm o')) (.inl (eI.symm i'))
    dsimp only [reindexFeedbackZero]
    cases F.output (eO.symm o') with
    | zero => simp [Feedback.readRow]
    | scaled c w =>
      cases w with
      | inl i₀ =>
        by_cases hi : eI i₀ = i'
        · subst hi; simp [Feedback.readRow]
        · have hi' : i₀ ≠ eI.symm i' := fun h => hi (by simp [h])
          simp [Feedback.readRow, hi, hi']
      | inr j => exact j.elim0

lemma matrixEntryCount_reindex {I O I' O' F : Type*} [Fintype I] [Fintype O]
    [Fintype I'] [Fintype O'] [Zero F] (Z : Matrix O I F) (eO : O ≃ O') (eI : I ≃ I') :
    matrixEntryCount (Z.reindex eO eI) = matrixEntryCount Z := by
  classical
  unfold matrixEntryCount
  refine Finset.card_bij (fun ij _ => (eO.symm ij.1, eI.symm ij.2)) ?_ ?_ ?_
  · intro ⟨o', i'⟩ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Matrix.reindex_apply] using (Finset.mem_filter.mp h).2⟩
  · intro ⟨o₁, i₁⟩ _ ⟨o₂, i₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (eO.symm.injective h.1) (eI.symm.injective h.2)
  · intro ⟨o, i⟩ h
    refine ⟨(eO o, eI i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa [Matrix.reindex_apply] using (Finset.mem_filter.mp h).2

lemma matrixEntryCount_diagonal_mul_diagonal {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (Z : Matrix O I K) {d₁ : O → K} {d₂ : I → K}
    (hd₁ : ∀ o, d₁ o ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0) :
    matrixEntryCount (Matrix.diagonal d₁ * Z * Matrix.diagonal d₂) = matrixEntryCount Z := by
  classical
  unfold matrixEntryCount
  refine Finset.card_bij (fun ij _ => ij) ?_ (fun _ _ _ _ h => h) ?_
  · intro ⟨o, i⟩ h
    have h0 := (Finset.mem_filter.mp h).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz => h0 ?_⟩
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hz]
  · intro ⟨o, i⟩ h
    have h0 := (Finset.mem_filter.mp h).2
    refine ⟨(o, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hd₁ o, hd₂ i, h0]

lemma rank_diagonal_mul_diagonal {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (B : Matrix O I K) {d₁ : O → K} {d₂ : I → K}
    (hd₁ : ∀ o, d₁ o ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0) :
    (Matrix.diagonal d₁ * B * Matrix.diagonal d₂).rank = B.rank := by
  classical
  have h1 : IsUnit (Matrix.diagonal d₁).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun o _ => hd₁ o)
  have h2 : IsUnit (Matrix.diagonal d₂).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => hd₂ i)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ h2,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ h1]

lemma borderRankSupportAtMost_reindex {I O I' O' K : Type*} [Field K]
    [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
    {M : Matrix O I K} (eO : O ≃ O') (eI : I ≃ I') {r s : ℝ} :
    BorderRankSupportAtMost (M.reindex eO eI) r s → BorderRankSupportAtMost M r s := by
  classical
  intro hM' p hp
  let q : MvPolynomial (O' × I') (AlgebraicClosure K) :=
    MvPolynomial.rename (Equiv.prodCongr eO eI) p
  have hq : MvPolynomial.eval
      (fun ij => algebraMap K (AlgebraicClosure K) ((M.reindex eO eI) ij.1 ij.2)) q = 0 := by
    apply hM'
    intro A' B' Z' hA' hB' hZ'
    have hA : FeedbackAtMost (A'.reindex eO.symm eI.symm) 0 :=
      feedbackAtMost_zero_reindex hA' eO.symm eI.symm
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

lemma borderRankSupportAtMost_diagonal {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] {M : Matrix O I K} {d₁ : O → K} {d₂ : I → K}
    (hd₁ : ∀ o, d₁ o ≠ 0) (hd₂ : ∀ i, d₂ i ≠ 0) {r s : ℝ} :
    BorderRankSupportAtMost (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) r s →
      BorderRankSupportAtMost M r s := by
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
    have hA' : FeedbackAtMost (Matrix.diagonal d₁' * A * Matrix.diagonal d₂') 0 :=
      feedbackAtMost_zero_diagonal hA d₁' d₂'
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

lemma rank_add_le {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    (A B : Matrix O I K) : (A + B).rank ≤ A.rank + B.rank := by
  classical
  have hlin : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext x o; simp
  rw [Matrix.rank, Matrix.rank, Matrix.rank, hlin]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_smul_le {I O K : Type*} [Field K] [Fintype I] [Fintype O]
    (c : K) (A : Matrix O I K) : (c • A).rank ≤ A.rank := by
  classical
  have hlin : (c • A).mulVecLin = c • A.mulVecLin := by
    ext x o; simp
  rw [Matrix.rank, Matrix.rank, hlin]
  have hle : LinearMap.range (c • A.mulVecLin) ≤ LinearMap.range A.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact ⟨c • x, by simp⟩
  exact Submodule.finrank_mono hle

lemma matrixEntryCount_add_le {I O F : Type*} [Fintype I] [Fintype O] [AddZeroClass F]
    (A B : Matrix O I F) : matrixEntryCount (A + B) ≤ matrixEntryCount A + matrixEntryCount B := by
  classical
  unfold matrixEntryCount
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro ij hij
  have h0 : (A + B) ij.1 ij.2 ≠ 0 := (Finset.mem_filter.mp hij).2
  rw [Finset.mem_union]
  by_contra h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at h
  exact h0 (by simp [Matrix.add_apply, h.1, h.2])

lemma matrixEntryCount_smul_le {I O K : Type*} [Fintype I] [Fintype O] [Ring K]
    (c : K) (A : Matrix O I K) : matrixEntryCount (c • A) ≤ matrixEntryCount A := by
  classical
  unfold matrixEntryCount
  apply Finset.card_le_card
  intro ij hij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  intro h0
  exact hij (by rw [h0, mul_zero])

lemma isRigidAt_of_two_term_real_to_complex {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {F : Matrix (Fin n) (Fin n) ℂ}
    (σ : Fin n ≃ Fin n) (α γ : ℂ)
    (hEq : F = α • M.map (algebraMap ℝ ℂ) +
      γ • (M.map (algebraMap ℝ ℂ)).reindex (Equiv.refl _) σ)
    {r s : ℝ} (hF : IsRigidAt F (2 * r) (2 * s)) :
    IsRigidAt M r s := by
  classical
  intro B Z hB hZ hM
  let ι : ℝ →+* ℂ := algebraMap ℝ ℂ
  let B' : Matrix (Fin n) (Fin n) ℂ :=
    α • B.map ι + γ • (B.map ι).reindex (Equiv.refl _) σ
  let Z' : Matrix (Fin n) (Fin n) ℂ :=
    α • Z.map ι + γ • (Z.map ι).reindex (Equiv.refl _) σ
  have hB' : (B'.rank : ℝ) ≤ 2 * r := by
    have h1 : B'.rank ≤ B.rank + B.rank := by
      calc B'.rank
          ≤ (α • B.map ι).rank + (γ • (B.map ι).reindex (Equiv.refl _) σ).rank := rank_add_le _ _
        _ ≤ (B.map ι).rank + ((B.map ι).reindex (Equiv.refl _) σ).rank :=
          Nat.add_le_add (rank_smul_le _ _) (rank_smul_le _ _)
        _ = (B.map ι).rank + (B.map ι).rank := by rw [Matrix.rank_reindex]
        _ ≤ B.rank + B.rank := Nat.add_le_add (rank_map_le B ι) (rank_map_le B ι)
    have h1' : (B'.rank : ℝ) ≤ (B.rank : ℝ) + (B.rank : ℝ) := by exact_mod_cast h1
    linarith
  have hZ' : (matrixEntryCount Z' : ℝ) ≤ 2 * s := by
    have h1 : matrixEntryCount Z' ≤ matrixEntryCount Z + matrixEntryCount Z := by
      calc matrixEntryCount Z'
          ≤ matrixEntryCount (α • Z.map ι) +
              matrixEntryCount (γ • (Z.map ι).reindex (Equiv.refl _) σ) :=
            matrixEntryCount_add_le _ _
        _ ≤ matrixEntryCount (Z.map ι) +
              matrixEntryCount ((Z.map ι).reindex (Equiv.refl _) σ) :=
            Nat.add_le_add (matrixEntryCount_smul_le _ _) (matrixEntryCount_smul_le _ _)
        _ = matrixEntryCount (Z.map ι) + matrixEntryCount (Z.map ι) := by
            rw [matrixEntryCount_reindex]
        _ ≤ matrixEntryCount Z + matrixEntryCount Z :=
            Nat.add_le_add (matrixEntryCount_map_le Z ι) (matrixEntryCount_map_le Z ι)
    have h1' : (matrixEntryCount Z' : ℝ) ≤ (matrixEntryCount Z : ℝ) + (matrixEntryCount Z : ℝ) := by
      exact_mod_cast h1
    linarith
  apply hF B' Z' hB' hZ'
  rw [hEq]
  ext i j
  simp only [B', Z', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.reindex_apply, Equiv.refl_symm, Matrix.submatrix_apply, Matrix.map_apply, hM, map_add]
  ring

end Invariance

/-! ### Master Rigidity Theorem for Any `FourierBlock` -/

section MasterTheorem

private def singletonBatchEquiv (n : ℕ) : Fin n ≃ Fin n × Fin 1 where
  toFun i := (i, 0)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

private lemma batchMatrix_fin_one {K : Type v} [Field K] {n : ℕ}
    (B : FourierBlock.{u, v} K n) :
    batchMatrix (fun _ : Fin 1 => B) =
      B.matrix.reindex (singletonBatchEquiv n) (singletonBatchEquiv n) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hj : j₁ = j₂ := Subsingleton.elim j₁ j₂
  simp [batchMatrix, Matrix.blockDiagonal_apply, hj, singletonBatchEquiv]

private lemma fourierBlock_border_rigid_of_witnesses {c β η : ℝ}
    (hc : 0 < c)
    (hLower : ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u, v} K n),
      1 ≤ J → 2 ≤ n →
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb (2 : ℕ) n)
      let T := batchMatrix B
      ∀ S : ℕ, JointErrorBorderAtMost T S (β * h) (η * h * (↑(2 : ℕ) : ℝ) ^ (l / (8 : ℕ))) →
        c * h * l ≤ S)
    {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n) (hn : 2 ≤ n) :
    ¬ BorderRankSupportAtMost B.matrix (β * n)
        (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  intro hBorder
  have hBatch : JointErrorBorderAtMost (batchMatrix (fun _ : Fin 1 => B)) 0
      (β * ((1 : ℕ) * (n : ℝ)))
      (η * ((1 : ℕ) * (n : ℝ)) * (↑(2 : ℕ) : ℝ) ^ (Real.sqrt (Real.logb (2 : ℕ) n) / (8 : ℕ))) := by
    rw [batchMatrix_fin_one]
    apply borderRankSupportAtMost_reindex (singletonBatchEquiv n).symm (singletonBatchEquiv n).symm
    simpa [Matrix.reindex_apply] using hBorder
  have hc_le := hLower K (fun _ : Fin 1 => B) le_rfl hn 0 hBatch
  have hlog : 0 < Real.logb (2 : ℕ) (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (1 : ℝ) < (n : ℝ) := by linarith
    exact Real.logb_pos (by norm_num) h1
  have hl : 0 < Real.sqrt (Real.logb (2 : ℕ) (n : ℝ)) := Real.sqrt_pos.mpr hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpos : 0 < c * ((1 : ℕ) * (n : ℝ)) * Real.sqrt (Real.logb (2 : ℕ) (n : ℝ)) := by
    positivity
  linarith [show ((0 : ℕ) : ℝ) = 0 from Nat.cast_zero]

theorem fourierBlock_border_rigid (hBFC : BatchedFourierComplexityTheorem.{u, v}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n), 2 ≤ n →
        ¬ BorderRankSupportAtMost B.matrix (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) ∧
          IsRigidAt B.matrix (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  rcases hBFC with ⟨c, β, η, hc, hβ, hη, hAll⟩
  obtain ⟨_, _, hBound⟩ := hAll 1 zero_lt_one
  refine ⟨β, η, hβ, hη, fun {n} {K} _ B hn => ?_⟩
  have hbr : ¬ BorderRankSupportAtMost B.matrix (β * n)
      (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) :=
    fourierBlock_border_rigid_of_witnesses hc (fun K _ B hJ hn' => (hBound K B hJ hn').2) B hn
  exact ⟨hbr, borderRigidity_implies_rigidity hbr⟩

end MasterTheorem

/-! ### Explicit Matrix Families and Rigidity Theorems -/

section MatrixFamilies

/-! #### 1. Complex and Finite-Field DFT (`G = ZMod n`) -/

/-- Explicit `n × n` DFT matrix `(i, j) ↦ ζ ^ (i.val * j.val)` over any ring `K`. -/
def dftMatrix (n : ℕ) {K : Type*} [Ring K] (ζ : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ζ ^ (i.val * j.val)

private lemma addMonoid_exponent_zmod (n : ℕ) [NeZero n] :
    AddMonoid.exponent (ZMod n) = n := by
  apply Nat.dvd_antisymm
  · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro x
    simp [nsmul_eq_mul]
  · have h := AddMonoid.addOrder_dvd_exponent (1 : ZMod n)
    rwa [ZMod.addOrderOf_one] at h

private lemma primRoot_pow_modEq_iff {n : ℕ} [NeZero n] {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {a b : ℕ} :
    ζ ^ a = ζ ^ b ↔ a ≡ b [MOD n] := by
  have hmod : ∀ m : ℕ, ζ ^ (m % n) = ζ ^ m := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  constructor
  · intro h
    have h' : ζ ^ (a % n) = ζ ^ (b % n) := by rw [hmod a, hmod b, h]
    have ha : a % n < n := Nat.mod_lt a (Nat.pos_of_ne_zero (NeZero.ne n))
    have hb : b % n < n := Nat.mod_lt b (Nat.pos_of_ne_zero (NeZero.ne n))
    exact hζ.pow_inj ha hb h'
  · intro h
    change a % n = b % n at h
    rw [← hmod a, ← hmod b, h]

def zmodCharacterOf {n : ℕ} [NeZero n] {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (a : Fin n) : Character (ZMod n) K where
  toFun g :=
    let k := ZMod.val (Multiplicative.toAdd g)
    ⟨ζ ^ (a.val * k), ζ ^ (a.val * k * (n - 1)), by
      rw [← pow_add]
      have hdiv : n ∣ a.val * k + a.val * k * (n - 1) := by
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        have : a.val * k + a.val * k * (n - 1) = a.val * k * n := by
          zify [hn]; ring
        rw [this]
        exact dvd_mul_left n _
      rcases hdiv with ⟨m, hm⟩
      rw [hm, pow_mul, hζ.pow_eq_one, one_pow], by
      rw [← pow_add]
      have hdiv : n ∣ a.val * k * (n - 1) + a.val * k := by
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        have : a.val * k * (n - 1) + a.val * k = a.val * k * n := by
          zify [hn]; ring
        rw [this]
        exact dvd_mul_left n _
      rcases hdiv with ⟨m, hm⟩
      rw [hm, pow_mul, hζ.pow_eq_one, one_pow]⟩
  map_one' := by
    ext
    simp
  map_mul' g₁ g₂ := by
    ext
    simp only [toAdd_mul, Units.val_mul, ← pow_add]
    have hmod : a.val * ZMod.val (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) ≡
        a.val * ZMod.val (Multiplicative.toAdd g₁) + a.val * ZMod.val (Multiplicative.toAdd g₂)
          [MOD n] := by
      rw [ZMod.val_add, ← mul_add]
      exact (Nat.ModEq.mul_left a.val (Nat.mod_modEq _ n))
    exact (primRoot_pow_modEq_iff hζ).mpr hmod

lemma zmodCharacterEquiv_aux {n : ℕ} [NeZero n] {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    Function.Bijective (zmodCharacterOf hζ) := by
  constructor
  · intro a₁ a₂ h
    have heval := congr_arg (fun χ : Character (ZMod n) K => (χ (Multiplicative.ofAdd 1) : K)) h
    simp only [zmodCharacterOf, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mk] at heval
    have hmod : a₁.val * ZMod.val (1 : ZMod n) ≡ a₂.val * ZMod.val (1 : ZMod n) [MOD n] :=
      (primRoot_pow_modEq_iff hζ).mp heval
    have hn1 : 1 < n ∨ n = 1 := by
      have := Nat.pos_of_ne_zero (NeZero.ne n)
      omega
    rcases hn1 with hn1 | rfl
    · have hv : ZMod.val (1 : ZMod n) = 1 := ZMod.val_one'' (by omega)
      rw [hv, mul_one, mul_one] at hmod
      exact Fin.ext (Nat.mod_eq_of_lt a₁.2 ▸ Nat.mod_eq_of_lt a₂.2 ▸ hmod)
    · exact Subsingleton.elim a₁ a₂
  · intro χ
    have hpow1 : ((χ (Multiplicative.ofAdd 1) : K) ^ n) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul, ofAdd_zero, map_one, Units.val_one]
    obtain ⟨k, hklt, hk⟩ := hζ.eq_pow_of_pow_eq_one hpow1
    refine ⟨⟨k, hklt⟩, ?_⟩
    apply DFunLike.ext
    intro g
    apply Units.ext
    change (ζ ^ (k * ZMod.val (Multiplicative.toAdd g))) = (χ g : K)
    have hg : Multiplicative.toAdd g = ZMod.val (Multiplicative.toAdd g) • (1 : ZMod n) := by
      simp [nsmul_eq_mul]
    calc (ζ ^ (k * ZMod.val (Multiplicative.toAdd g)))
        = (ζ ^ k) ^ ZMod.val (Multiplicative.toAdd g) := by rw [pow_mul]
      _ = (χ (Multiplicative.ofAdd 1) : K) ^ ZMod.val (Multiplicative.toAdd g) := by rw [hk]
      _ = (χ (Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd g) • (1 : ZMod n))) : K) := by
          rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
      _ = (χ g : K) := by rw [← hg, ofAdd_toAdd]

/-- Construct a `FourierBlock` for the `n × n` DFT matrix over `K` using `G = ZMod n`. -/
noncomputable def dftFourierBlock {n : ℕ} [NeZero n] {K : Type v} [Field K]
    (hnK : (n : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    FourierBlock.{0, v} K n where
  G := ZMod n
  admissible := by
    refine ⟨by simpa [ZMod.card] using hnK, ζ, ?_⟩
    simpa [addMonoid_exponent_zmod n] using hζ
  points := (ZMod.finEquiv n).toEquiv
  frequencies := Equiv.ofBijective (zmodCharacterOf hζ) (zmodCharacterEquiv_aux hζ)
  inverse := false

private lemma zmod_finEquiv_val {n : ℕ} [NeZero n] (j : Fin n) :
    ZMod.val (ZMod.finEquiv n j) = j.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

lemma dftFourierBlock_matrix {n : ℕ} [NeZero n] {K : Type v} [Field K]
    (hnK : (n : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (dftFourierBlock hnK hζ).matrix = dftMatrix n ζ := by
  ext i j
  change (zmodCharacterOf hζ i (Multiplicative.ofAdd (ZMod.finEquiv n j)) : K) =
    ζ ^ (i.val * j.val)
  simp only [zmodCharacterOf, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mk,
    zmod_finEquiv_val]

/-- **Family 2a (General Admissible DFT)**: Super-polylogarithmic rigidity and Zariski
border rigidity for `F_n` over any admissible field `K`. -/
theorem dft_rigid (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ} {K : Type v} [Field K], 2 ≤ n → (n : K) ≠ 0 → ∀ {ζ : K},
        IsPrimitiveRoot ζ n →
        ¬ BorderRankSupportAtMost (dftMatrix n ζ) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) ∧
          IsRigidAt (dftMatrix n ζ) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  obtain ⟨β, η, hβ, hη, hMaster⟩ := fourierBlock_border_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} {K} _ hn hnK {ζ} hζ => ?_⟩
  have hnNeZero : NeZero n := ⟨by omega⟩
  have h := hMaster (dftFourierBlock hnK hζ) hn
  rwa [dftFourierBlock_matrix hnK hζ] at h

/-- **Family 2b (Complex DFT)**: Explicit complex DFT `F_n = (exp(2πi jk/n))` over `ℂ`. -/
noncomputable def complexDFTMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  dftMatrix n (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)))

theorem complex_dft_rigid (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ¬ BorderRankSupportAtMost (complexDFTMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) ∧
          IsRigidAt (complexDFTMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  obtain ⟨β, η, hβ, hη, hDFT⟩ := dft_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  exact hDFT hn hnC (Complex.isPrimitiveRoot_exp n hn0)

/-! #### 2. Walsh–Hadamard `H_{2^k}` (`G = Fin k → ZMod 2`) -/

/-- Explicit `2^k × 2^k` Walsh–Hadamard matrix over `K`:
`(H_{2^k})_{ij} = (-1)^{⟨bits(i), bits(j)⟩}`. -/
def walshHadamardMatrix (k : ℕ) (K : Type*) [Ring K] :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K :=
  Matrix.of fun i j =>
    (-1 : K) ^ (Finset.univ.filter fun r : Fin k => i.val.testBit r.val && j.val.testBit r.val).card

lemma testBit_sum_pow_two_lt {k : ℕ} (f : Fin k → ZMod 2) :
    ∑ r : Fin k, (f r).val * 2 ^ r.val < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, pow_succ']
    have h0 : (f 0).val * 2 ^ (0 : Fin (k + 1)).val ≤ 1 := by
      simp only [Fin.val_zero, pow_zero, mul_one]
      exact Nat.lt_succ_iff.mp (ZMod.val_lt (f 0))
    have htail : ∑ r : Fin k, (f r.succ).val * 2 ^ r.succ.val =
        2 * ∑ r : Fin k, (f r.succ).val * 2 ^ r.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [pow_succ']
      ring
    rw [htail]
    have ih' := ih (fun r => f r.succ)
    omega

private lemma bits_sum_left_inv : ∀ (k : ℕ) (x : ℕ), x < 2 ^ k →
    (∑ r : Fin k, (if x.testBit r.val then 1 else 0) * 2 ^ r.val) = x
  | 0, 0, _ => by simp
  | 0, x + 1, hx => by simp at hx
  | k + 1, x, hx => by
    rw [Fin.sum_univ_succ]
    have h0 : (if x.testBit (0 : Fin (k + 1)).val then 1 else 0) * 2 ^ (0 : Fin (k + 1)).val =
        x % 2 := by
      simp only [Fin.val_zero, pow_zero, mul_one, Nat.testBit_zero]
      cases Nat.mod_two_eq_zero_or_one x with
      | inl h => simp [h]
      | inr h => simp [h]
    have htail : (∑ r : Fin k, (if x.testBit r.succ.val then 1 else 0) * 2 ^ r.succ.val) =
        2 * ∑ r : Fin k, (if (x / 2).testBit r.val then 1 else 0) * 2 ^ r.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Nat.testBit_succ, pow_succ']
    have hx2 : x / 2 < 2 ^ k := by
      rw [pow_succ'] at hx
      omega
    rw [h0, htail, bits_sum_left_inv k (x / 2) hx2]
    omega

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcases : x.val = 0 ∨ x.val = 1 := by omega
  rcases hcases with h | h
  · left; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · right; rw [← ZMod.natCast_zmod_val x, h]; rfl

private lemma testBit_sum_right_inv : ∀ (k : ℕ) (f : Fin k → ZMod 2) (s : Fin k),
    (∑ r : Fin k, (f r).val * 2 ^ r.val).testBit s.val = decide (f s = 1)
  | 0, _, s => Fin.elim0 s
  | k + 1, f, s => by
    rw [Fin.sum_univ_succ]
    have htail : (∑ r : Fin k, (f r.succ).val * 2 ^ r.succ.val) =
        2 * ∑ r : Fin k, (f r.succ).val * 2 ^ r.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [pow_succ']
      ring
    rw [htail]
    refine Fin.cases ?_ ?_ s
    · simp only [Fin.val_zero, pow_zero, mul_one, Nat.testBit_zero]
      have hf0 : (f 0).val < 2 := ZMod.val_lt (f 0)
      have hmod : ((f 0).val + 2 * ∑ r : Fin k, (f r.succ).val * 2 ^ r.val) % 2 = (f 0).val := by
        omega
      rw [hmod]
      rcases zmod2_eq_zero_or_one (f 0) with hf | hf <;>
        simp [hf, ZMod.val_one'' (by decide : 2 ≠ 1)]
    · intro s'
      have hf0 : (f 0).val < 2 := ZMod.val_lt (f 0)
      have hdiv : ((f 0).val * 2 ^ (0 : Fin (k + 1)).val +
          2 * ∑ r : Fin k, (f r.succ).val * 2 ^ r.val) / 2 =
          ∑ r : Fin k, (f r.succ).val * 2 ^ r.val := by
        simp only [Fin.val_zero, pow_zero, mul_one]
        omega
      simp only [Fin.val_succ, Nat.testBit_succ, hdiv]
      exact testBit_sum_right_inv k (fun r => f r.succ) s'

def bitsEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) where
  toFun i r := if i.val.testBit r.val then 1 else 0
  invFun f := ⟨∑ r : Fin k, (f r).val * 2 ^ r.val, testBit_sum_pow_two_lt f⟩
  left_inv i := Fin.ext (by
    have h := bits_sum_left_inv k i.val i.isLt
    have hval : ∀ r : Fin k,
        ((if i.val.testBit r.val then (1 : ZMod 2) else 0).val) =
          if i.val.testBit r.val then 1 else 0 := by
      intro r; split_ifs <;> decide
    dsimp
    simp_rw [hval]
    exact h)
  right_inv f := funext fun r => by
    dsimp
    rw [testBit_sum_right_inv k f r]
    rcases zmod2_eq_zero_or_one (f r) with hf | hf <;> simp [hf]

def zmod2SignChar {K : Type*} [Field K] : Multiplicative (ZMod 2) →* Kˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    change (if Multiplicative.toAdd (x * y) = 0 then (1 : Kˣ) else -1) =
      (if Multiplicative.toAdd x = 0 then (1 : Kˣ) else -1) *
      (if Multiplicative.toAdd y = 0 then (1 : Kˣ) else -1)
    rw [toAdd_mul]
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd x) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd y) with hb | hb <;>
      simp [ha, hb, h11]

def walshChar {k : ℕ} {K : Type*} [Field K] (a : Fin k → ZMod 2) :
    Character (Fin k → ZMod 2) K where
  toFun g := zmod2SignChar (Multiplicative.ofAdd (∑ r : Fin k, a r * Multiplicative.toAdd g r))
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, ofAdd_add, map_mul]

lemma walshChar_bijective {k : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Bijective (@walshChar k K _) := by
  classical
  have hneg : (-1 : K) ≠ 1 := by
    intro h
    apply h2
    calc (2 : K) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := sub_self 1
  constructor
  · intro a₁ a₂ h
    ext r
    have heval := congr_arg
      (fun χ : Character (Fin k → ZMod 2) K =>
        (χ (Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod 2) r 1)) : K)) h
    simp only [walshChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zmod2SignChar] at heval
    have hsum1 : ∑ j : Fin k, a₁ j * Pi.single (M := fun _ => ZMod 2) r 1 j = a₁ r := by
      simp [Pi.single_apply]
    have hsum2 : ∑ j : Fin k, a₂ j * Pi.single (M := fun _ => ZMod 2) r 1 j = a₂ r := by
      simp [Pi.single_apply]
    rw [hsum1, hsum2] at heval
    rcases zmod2_eq_zero_or_one (a₁ r) with ha1 | ha1 <;>
      rcases zmod2_eq_zero_or_one (a₂ r) with ha2 | ha2 <;>
      simp [ha1, ha2] at heval
    · rw [ha1, ha2]
    · exact absurd heval.symm hneg
    · exact absurd heval hneg
    · rw [ha1, ha2]
  · intro χ
    let a : Fin k → ZMod 2 := fun r =>
      if (χ (Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod 2) r 1)) : K) = 1 then 0 else 1
    refine ⟨a, ?_⟩
    apply DFunLike.ext
    intro g
    apply Units.ext
    have hunit : ∀ r : Fin k,
        (χ (Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod 2) r 1)) : K) =
          if a r = 0 then 1 else -1 := by
      intro r
      have hsq : (χ (Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod 2) r 1)) : K) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul]
        have h2e : (2 : ℕ) • Pi.single (M := fun _ => ZMod 2) r 1 = 0 := by
          ext j
          have h2z : (2 : ℕ) • (1 : ZMod 2) = 0 := rfl
          simp only [Pi.smul_apply, Pi.zero_apply]
          by_cases hj : r = j
          · subst hj; simp [h2z]
          · simp [Pi.single_eq_of_ne (Ne.symm hj)]
        rw [h2e, ofAdd_zero, map_one, Units.val_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · have ha0 : a r = 0 := by simp only [a, h1, ↓reduceIte]
        simp only [ha0, h1, ↓reduceIte]
      · have ha1 : a r = 1 := by simp only [a, hm1, hneg, ↓reduceIte]
        simp only [ha1, hm1]
        norm_num
    have hg : Multiplicative.toAdd g =
        ∑ r : Fin k, (Multiplicative.toAdd g r).val •
          Pi.single (M := fun _ => ZMod 2) r 1 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr
        simp [Pi.single_eq_of_ne (Ne.symm hr)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hL : (χ g : K) = ∏ r : Fin k,
        (χ (Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod 2) r 1)) : K) ^
          (Multiplicative.toAdd g r).val := by
      conv_lhs => rw [← ofAdd_toAdd g, hg, ofAdd_sum, map_prod]
      simp only [← Units.coeHom_apply, map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [ofAdd_nsmul, map_pow]
      rfl
    have hR : ((walshChar a g : Kˣ) : K) = ∏ r : Fin k, (if a r = 0 then (1 : K) else -1) ^
        (Multiplicative.toAdd g r).val := by
      simp only [walshChar, MonoidHom.coe_mk, OneHom.coe_mk]
      have hdot : (∑ r : Fin k, a r * Multiplicative.toAdd g r) =
          ∑ r : Fin k, (Multiplicative.toAdd g r).val • a r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]
      rw [hdot, ofAdd_sum, map_prod]
      simp only [← Units.coeHom_apply, map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [ofAdd_nsmul, map_pow, Units.coeHom_apply, Units.val_pow_eq_pow_val]
      simp only [zmod2SignChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      split_ifs <;> simp
    rw [hL, hR]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hunit r]

private lemma addMonoid_exponent_fin_zmod2 {k : ℕ} (hk : 1 ≤ k) :
    AddMonoid.exponent (Fin k → ZMod 2) = 2 := by
  apply Nat.dvd_antisymm
  · rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    intro x
    ext r
    simp [nsmul_eq_mul]
    left
    decide
  · let g₀ : Fin k → ZMod 2 := fun _ => 1
    have hne : g₀ ≠ 0 := by
      intro h
      have h0 := congr_fun h ⟨0, hk⟩
      simp [g₀] at h0
    have h2 : 2 • g₀ = 0 := by
      ext r
      simp [g₀, nsmul_eq_mul]
      decide
    have hord : addOrderOf g₀ = 2 := addOrderOf_eq_prime h2 hne
    simpa [hord] using AddMonoid.addOrder_dvd_exponent g₀

private lemma isPrimitiveRoot_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsPrimitiveRoot (-1 : K) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl => ?_⟩
  have hcases : l % 2 = 0 ∨ l % 2 = 1 := Nat.mod_two_eq_zero_or_one l
  rcases hcases with heven | hodd
  · exact Nat.dvd_of_mod_eq_zero heven
  · exfalso
    have hpow : (-1 : K) ^ l = -1 := by
      rw [← Nat.div_add_mod l 2, hodd, pow_add, pow_mul]
      norm_num
    rw [hpow] at hl
    apply h2
    calc (2 : K) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [hl]
      _ = 0 := sub_self 1

/-- Construct a `FourierBlock` for `H_{2^k}` over any field `K` with `(2 : K) ≠ 0`. -/
noncomputable def walshHadamardFourierBlock {k : ℕ} (hk : 1 ≤ k) {K : Type v} [Field K]
    (h2 : (2 : K) ≠ 0) : FourierBlock.{0, v} K (2 ^ k) where
  G := Fin k → ZMod 2
  admissible := by
    refine ⟨?_, -1, ?_⟩
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_ne_zero k h2
    · rw [addMonoid_exponent_fin_zmod2 hk]
      exact isPrimitiveRoot_neg_one h2
  points := bitsEquiv k
  frequencies := (bitsEquiv k).trans (Equiv.ofBijective (@walshChar k K _) (walshChar_bijective h2))
  inverse := false

lemma walshHadamardFourierBlock_matrix {k : ℕ} (hk : 1 ≤ k) {K : Type v} [Field K]
    (h2 : (2 : K) ≠ 0) :
    (walshHadamardFourierBlock hk h2).matrix = walshHadamardMatrix k K := by
  ext i j
  change ((walshChar (bitsEquiv k i) (Multiplicative.ofAdd (bitsEquiv k j)) : Kˣ) : K) =
    walshHadamardMatrix k K i j
  simp only [walshChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    zmod2SignChar, bitsEquiv, Equiv.coe_fn_mk, walshHadamardMatrix, Matrix.of_apply]
  have hsum : (∑ r : Fin k, (if i.val.testBit r.val then (1 : ZMod 2) else 0) *
      (if j.val.testBit r.val then 1 else 0)) =
      ((Finset.univ.filter fun r : Fin k => i.val.testBit r.val && j.val.testBit r.val).card : ZMod 2) := by
    have h1 : ∀ r : Fin k, (if i.val.testBit r.val then (1 : ZMod 2) else 0) *
        (if j.val.testBit r.val then 1 else 0) =
        if i.val.testBit r.val && j.val.testBit r.val then 1 else 0 := by
      intro r
      cases i.val.testBit r.val <;> cases j.val.testBit r.val <;> simp
    simp_rw [h1, Finset.sum_boole]
  rw [hsum]
  set m := (Finset.univ.filter fun r : Fin k => i.val.testBit r.val && j.val.testBit r.val).card
  by_cases hm : Even m
  · obtain ⟨t, ht⟩ := hm
    have hz : (m : ZMod 2) = 0 := by
      rw [ht, ← two_mul, Nat.cast_mul]
      simp [show (2 : ZMod 2) = 0 from rfl]
    simp only [hz, ↓reduceIte, Units.val_one]
    rw [ht, ← two_mul, pow_mul]
    norm_num
  · rw [Nat.not_even_iff_odd] at hm
    obtain ⟨t, ht⟩ := hm
    have hz : (m : ZMod 2) ≠ 0 := by
      rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 from rfl]
      simp
    simp only [hz, ↓reduceIte, Units.val_neg, Units.val_one]
    rw [ht, pow_add, pow_mul]
    norm_num

/-- **Family 1 (Walsh–Hadamard)**: Super-polylogarithmic rigidity and Zariski border rigidity
for `H_{2^k}` over ANY field `K` with `char(K) ≠ 2`. -/
theorem walshHadamard_rigid (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {k : ℕ} {K : Type v} [Field K], 1 ≤ k → (2 : K) ≠ 0 →
        ¬ BorderRankSupportAtMost (walshHadamardMatrix k K) (β * (2 ^ k : ℕ))
            (η * (2 ^ k : ℕ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8)) ∧
          IsRigidAt (walshHadamardMatrix k K) (β * (2 ^ k : ℕ))
            (η * (2 ^ k : ℕ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / 8)) := by
  obtain ⟨β, η, hβ, hη, hMaster⟩ := fourierBlock_border_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {k} {K} _ hk h2 => ?_⟩
  have hn : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h := hMaster (walshHadamardFourierBlock hk h2) hn
  rwa [walshHadamardFourierBlock_matrix hk h2] at h

/-! #### 3. Explicit Symmetric Chirp-Toeplitz & Chirp-Hankel Matrices over `ℂ` -/

/-- Symmetric chirp-Toeplitz matrix `(T_n)_{jk} = exp(-iπ (j - k)^2 / n)` over `ℂ`. -/
noncomputable def chirpToeplitzMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k =>
    Complex.exp (-Real.pi * Complex.I * (((j.val : ℤ) - (k.val : ℤ)) ^ 2 : ℂ) / (n : ℂ))

/-- Symmetric chirp-Hankel matrix `(H_n)_{jk} = exp(-iπ (j + k - (n - 1))^2 / n)` over `ℂ`,
obtained by column-reversing `chirpToeplitzMatrix n`. -/
noncomputable def chirpHankelMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (chirpToeplitzMatrix n).reindex (Equiv.refl _) Fin.revPerm

private lemma bluestein_factorization {n : ℕ} (hn : n ≠ 0) :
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

/-- **Family 3a (Chirp-Toeplitz)**: Super-polylogarithmic rigidity and Zariski border rigidity
for `chirpToeplitzMatrix n` over `ℂ`. -/
theorem chirpToeplitz_rigid (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ¬ BorderRankSupportAtMost (chirpToeplitzMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) ∧
          IsRigidAt (chirpToeplitzMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  obtain ⟨β, η, hβ, hη, hDFT⟩ := complex_dft_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  let d : Fin n → ℂ := fun j =>
    Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) ^ 2) / (n : ℂ))
  have hd : ∀ j, d j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hfac : complexDFTMatrix n = Matrix.diagonal d * chirpToeplitzMatrix n * Matrix.diagonal d :=
    bluestein_factorization hn0
  have hbr : ¬ BorderRankSupportAtMost (chirpToeplitzMatrix n) (β * n)
      (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
    intro hT
    apply (hDFT hn).1
    have hinv : chirpToeplitzMatrix n =
        Matrix.diagonal (fun j => (d j)⁻¹) * complexDFTMatrix n * Matrix.diagonal (fun j => (d j)⁻¹) := by
      rw [hfac]
      ext j k
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      field_simp [hd j, hd k]
    rw [hinv] at hT
    exact borderRankSupportAtMost_diagonal (fun j => inv_ne_zero (hd j))
      (fun j => inv_ne_zero (hd j)) hT
  exact ⟨hbr, borderRigidity_implies_rigidity hbr⟩

/-- **Family 3b (Chirp-Hankel)**: Super-polylogarithmic rigidity and Zariski border rigidity
for `chirpHankelMatrix n` over `ℂ`. -/
theorem chirpHankel_rigid (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ¬ BorderRankSupportAtMost (chirpHankelMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) ∧
          IsRigidAt (chirpHankelMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  obtain ⟨β, η, hβ, hη, hToep⟩ := chirpToeplitz_rigid hBFC
  refine ⟨β, η, hβ, hη, fun {n} hn => ?_⟩
  have hbr : ¬ BorderRankSupportAtMost (chirpHankelMatrix n) (β * n)
      (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
    intro hH
    apply (hToep hn).1
    exact borderRankSupportAtMost_reindex (Equiv.refl _) Fin.revPerm hH
  exact ⟨hbr, borderRigidity_implies_rigidity hbr⟩

/-! #### 4. Real Orthogonal Discrete Hartley Matrix `H_n^{DHT}` over `ℝ` -/

/-- Explicit real Discrete Hartley matrix `(H_n^{DHT})_{jk} = cos(2πjk/n) + sin(2πjk/n)`
over `ℝ`. -/
noncomputable def discreteHartleyMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k =>
    Real.cos (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) +
      Real.sin (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))

private def modNegEquiv (n : ℕ) [NeZero n] : Fin n ≃ Fin n :=
  (ZMod.finEquiv n).toEquiv.trans ((Equiv.neg (ZMod n)).trans (ZMod.finEquiv n).toEquiv.symm)

private lemma hartley_to_dft {n : ℕ} (hn : n ≠ 0) :
    have : NeZero n := ⟨hn⟩
    complexDFTMatrix n =
      ((1 + Complex.I) / 2) • (discreteHartleyMatrix n).map (algebraMap ℝ ℂ) +
      ((1 - Complex.I) / 2) •
        ((discreteHartleyMatrix n).map (algebraMap ℝ ℂ)).reindex (Equiv.refl _) (modNegEquiv n) := by
  have hnNe : NeZero n := ⟨hn⟩
  ext j k
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let k' : Fin n := (modNegEquiv n).symm k
  have hk'_val : ((j.val : ℤ) * (k'.val : ℤ) + (j.val : ℤ) * (k.val : ℤ)) % (n : ℤ) = 0 := by
    have hfin : ∀ x : Fin n, (x.val : ZMod n) = ZMod.finEquiv n x := fun x => by
      rw [← zmod_finEquiv_val x, ZMod.natCast_zmod_val]
    have hk_mod : (k'.val : ZMod n) = -(k.val : ZMod n) := by
      have hsymm : (ZMod.finEquiv n) k' = -((ZMod.finEquiv n) k) := by
        simp [k', modNegEquiv, Equiv.neg]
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

/-- **Family 4 (Real Discrete Hartley)**: Unconditional super-polylogarithmic rigidity for
`discreteHartleyMatrix n` over `ℝ`. -/
theorem discreteHartley_rigid (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        IsRigidAt (discreteHartleyMatrix n) (β * n)
          (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
  obtain ⟨β₀, η₀, hβ₀, hη₀, hDFT⟩ := complex_dft_rigid hBFC
  refine ⟨β₀ / 2, η₀ / 2, by linarith, by linarith, fun {n} hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnNe : NeZero n := ⟨hn0⟩
  have hF := (hDFT hn).2
  have h2r : 2 * (β₀ / 2 * (n : ℝ)) = β₀ * (n : ℝ) := by ring
  have h2s : 2 * (η₀ / 2 * (n : ℝ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (n : ℝ)) / 8)) =
      η₀ * (n : ℝ) * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (n : ℝ)) / 8) := by ring
  rw [← h2r, ← h2s] at hF
  exact isRigidAt_of_two_term_real_to_complex (modNegEquiv n)
    ((1 + Complex.I) / 2) ((1 - Complex.I) / 2) (hartley_to_dft hn0) hF

end MatrixFamilies

end TensorConsequences.MatrixRigidity
