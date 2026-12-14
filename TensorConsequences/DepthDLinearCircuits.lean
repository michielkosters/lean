module

public import Mathlib
public import TensorConsequences.MatrixRigidity

@[expose] public section

/-!
# Valiant's 1977 Constant-Depth Linear Circuit Lower Bounds

Directly on top of `TensorConsequences.MatrixRigidity`, this module formalizes:
1. **General Acyclic Depth-`d` Linear Circuits** (`LayeredLinearCircuit K I O d`), modeling
   arbitrary unbounded-fan-in depth-`≤ d` linear DAGs with skip edges between all layers
   `0 ≤ a < b ≤ d` and total wire count `E = wireCount`.
2. **Valiant's Degree-Cut Decomposition Lemma** (`valiant_degree_cut`): for any depth-`d`
   linear circuit (`d ≥ 1`) with `E` wires and any degree threshold `Δ ≥ 1`,
   `C.transfer = B + Z` with `Δ * B.rank ≤ 2 * E` and `matrixEntryCount Z ≤ E * Δ ^ (d - 1)`.
3. **General Constant-Depth Lower Bounds** (`depth_d_linear_circuit_lower_bound` and
   Zariski border version `depth_d_border_lower_bound`):
   for every `d ≥ 2`, rigidity `(β * n, η * n * 2^(l/8))` forces
   `E ≥ c_d * n * 2^(√(log₂ n) / (8 * d))`.
4. **Explicit Lower Bounds (and Zariski Border Lower Bounds)** for:
   - Walsh–Hadamard `H_{2^k}` over any field `K` with `(2 : K) ≠ 0`
   - DFT `F_n` over any admissible field `K` and `complexDFTMatrix n` over `ℂ`
   - Chirp-Toeplitz and Chirp-Hankel matrices over `ℂ`
   - Real Orthogonal Discrete Hartley `discreteHartleyMatrix n` over `ℝ`
-/

namespace TensorConsequences.DepthDLinearCircuits

open TensorConsequences.MatrixRigidity
open TensorConsequences.MatrixRigidity.OAI.LinearAlgebra.FiniteFourier

noncomputable section

/-! ### 1. General Acyclic Depth-`d` Linear Circuit Model -/

/-- A general acyclic depth-`d` linear DAG over `K` with inputs `I`, outputs `O`, and `d - 1`
internal layers (`Fin (d - 1)`). Edges are permitted from any earlier layer to any later layer
(including direct `I → O` skip wires and arbitrary internal skip wires). -/
structure LayeredLinearCircuit (K I O : Type*) (d : ℕ) where
  internal : Fin (d - 1) → ℕ
  inToOut : Matrix O I K
  inToHidden : ∀ l : Fin (d - 1), Matrix (Fin (internal l)) I K
  hiddenToHidden : ∀ a b : Fin (d - 1), a < b → Matrix (Fin (internal b)) (Fin (internal a)) K
  hiddenToOut : ∀ a : Fin (d - 1), Matrix O (Fin (internal a)) K

namespace LayeredLinearCircuit

section Eval

variable {K I O : Type*}

/-- Transfer matrix from inputs `I` to internal layer `l`, computed recursively along layers. -/
def evalInternal [Semiring K] {d : ℕ} (C : LayeredLinearCircuit K I O d)
    (l : Fin (d - 1)) : Matrix (Fin (C.internal l)) I K :=
  C.inToHidden l +
    ∑ a : Fin (d - 1), if h : a < l then C.hiddenToHidden a l h * C.evalInternal a else 0
termination_by l.val
decreasing_by exact h

lemma evalInternal_eq [Semiring K] {d : ℕ} (C : LayeredLinearCircuit K I O d)
    (l : Fin (d - 1)) :
    C.evalInternal l = C.inToHidden l +
      ∑ a : Fin (d - 1), if h : a < l then C.hiddenToHidden a l h * C.evalInternal a else 0 := by
  rw [evalInternal]

/-- Total input-to-output transfer matrix `O × I` realized by `C`. -/
def transfer [Semiring K] {d : ℕ} (C : LayeredLinearCircuit K I O d) : Matrix O I K :=
  C.inToOut + ∑ a : Fin (d - 1), C.hiddenToOut a * C.evalInternal a

/-- Transfer matrix from internal layer `a` to outputs `O`, computed by backward recursion. -/
def outTransfer [Semiring K] {d : ℕ} (C : LayeredLinearCircuit K I O d)
    (a : Fin (d - 1)) : Matrix O (Fin (C.internal a)) K :=
  C.hiddenToOut a +
    ∑ b : Fin (d - 1), if h : a < b then C.outTransfer b * C.hiddenToHidden a b h else 0
termination_by (d - 1) - a.val
decreasing_by omega

lemma outTransfer_eq [Semiring K] {d : ℕ} (C : LayeredLinearCircuit K I O d)
    (a : Fin (d - 1)) :
    C.outTransfer a = C.hiddenToOut a +
      ∑ b : Fin (d - 1), if h : a < b then C.outTransfer b * C.hiddenToHidden a b h else 0 := by
  rw [outTransfer]

/-- Total number of nonzero wires in the circuit across all pairs of layers. -/
def wireCount [Fintype I] [Fintype O] [Zero K] {d : ℕ}
    (C : LayeredLinearCircuit K I O d) : ℕ :=
  matrixEntryCount C.inToOut +
  (∑ l : Fin (d - 1), matrixEntryCount (C.inToHidden l)) +
  (∑ a : Fin (d - 1), ∑ b : Fin (d - 1),
    if h : a < b then matrixEntryCount (C.hiddenToHidden a b h) else 0) +
  (∑ a : Fin (d - 1), matrixEntryCount (C.hiddenToOut a))

/-- In-degree of an internal vertex `v = ⟨l, i⟩`. -/
def inDeg [Fintype I] [Zero K] {d : ℕ} (C : LayeredLinearCircuit K I O d)
    (v : Σ l : Fin (d - 1), Fin (C.internal l)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : I => C.inToHidden v.1 v.2 i ≠ 0)).card +
    (∑ a : Fin (d - 1), if h : a < v.1 then
      (Finset.univ.filter (fun u : Fin (C.internal a) =>
        C.hiddenToHidden a v.1 h v.2 u ≠ 0)).card
    else 0)

/-- Out-degree of an internal vertex `u = ⟨a, i⟩`. -/
def outDeg [Fintype O] [Zero K] {d : ℕ} (C : LayeredLinearCircuit K I O d)
    (u : Σ l : Fin (d - 1), Fin (C.internal l)) : ℕ := by
  classical
  exact (∑ b : Fin (d - 1), if h : u.1 < b then
      (Finset.univ.filter (fun v : Fin (C.internal b) =>
        C.hiddenToHidden u.1 b h v u.2 ≠ 0)).card
    else 0) +
    (Finset.univ.filter (fun o : O => C.hiddenToOut u.1 o u.2 ≠ 0)).card

/-- Map all edge weights of `C` through a ring homomorphism `φ : K →+* L`. -/
@[reducible]
def map {L : Type*} [NonAssocSemiring K] [NonAssocSemiring L] (φ : K →+* L) {d : ℕ}
    (C : LayeredLinearCircuit K I O d) : LayeredLinearCircuit L I O d where
  internal := C.internal
  inToOut := C.inToOut.map φ
  inToHidden l := (C.inToHidden l).map φ
  hiddenToHidden a b h := (C.hiddenToHidden a b h).map φ
  hiddenToOut a := (C.hiddenToOut a).map φ

lemma wireCount_map_le {L : Type*} [Fintype I] [Fintype O] [Semiring K] [Semiring L]
    {d : ℕ} (C : LayeredLinearCircuit K I O d) (φ : K →+* L) :
    (C.map φ).wireCount ≤ C.wireCount := by
  unfold wireCount map
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact matrixEntryCount_map_le C.inToOut φ
  · exact Finset.sum_le_sum fun l _ => matrixEntryCount_map_le (C.inToHidden l) φ
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with h
    · exact matrixEntryCount_map_le (C.hiddenToHidden a b h) φ
    · exact le_rfl
  · exact Finset.sum_le_sum fun a _ => matrixEntryCount_map_le (C.hiddenToOut a) φ

lemma evalInternal_map {L : Type*} [Semiring K] [Semiring L] {d : ℕ}
    (C : LayeredLinearCircuit K I O d) (φ : K →+* L) (l : Fin (d - 1)) :
    (C.map φ).evalInternal l = (C.evalInternal l).map φ := by
  induction hk : l.val using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    ext v i
    rw [evalInternal_eq, evalInternal_eq]
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · have ha' : a.val < k := hk ▸ ha
      simp only [Matrix.mul_apply, map_sum, map_mul, ih a.val ha' a rfl, Matrix.map_apply]
    · simp

lemma transfer_map {L : Type*} [Semiring K] [Semiring L] {d : ℕ}
    (C : LayeredLinearCircuit K I O d) (φ : K →+* L) :
    (C.map φ).transfer = C.transfer.map φ := by
  ext o i
  unfold transfer
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, map_sum, map_mul, evalInternal_map]
  rfl

end Eval

/-! ### 2. Double-Counting and Sparsity Bounds -/

section DegreeAndSparsity

private lemma matrixEntryCount_eq_sum_rows {R C F : Type*} [Fintype R] [Fintype C] [Zero F]
    (M : Matrix R C F) :
    by
      classical
      exact matrixEntryCount M =
        ∑ r : R, (Finset.univ.filter (fun c : C => M r c ≠ 0)).card := by
  classical
  unfold matrixEntryCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.card_filter]

private lemma matrixEntryCount_eq_sum_cols {R C F : Type*} [Fintype R] [Fintype C] [Zero F]
    (M : Matrix R C F) :
    by
      classical
      exact matrixEntryCount M =
        ∑ c : C, (Finset.univ.filter (fun r : R => M r c ≠ 0)).card := by
  classical
  unfold matrixEntryCount
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.card_filter]

lemma sum_inDeg_le_wireCount {K I O : Type*} [Fintype I] [Fintype O] [Zero K] {d : ℕ}
    (C : LayeredLinearCircuit K I O d) :
    (∑ v : Σ l : Fin (d - 1), Fin (C.internal l), C.inDeg v) ≤ C.wireCount := by
  classical
  unfold inDeg wireCount
  rw [Finset.sum_add_distrib, Fintype.sum_sigma, Fintype.sum_sigma]
  have h1 : (∑ l : Fin (d - 1), ∑ v : Fin (C.internal l),
      (Finset.univ.filter (fun i : I => C.inToHidden l v i ≠ 0)).card) =
      ∑ l : Fin (d - 1), matrixEntryCount (C.inToHidden l) :=
    Finset.sum_congr rfl fun l _ => (matrixEntryCount_eq_sum_rows (C.inToHidden l)).symm
  have h2 : (∑ b : Fin (d - 1), ∑ v : Fin (C.internal b), ∑ a : Fin (d - 1),
      if h : a < b then
        (Finset.univ.filter (fun u : Fin (C.internal a) =>
          C.hiddenToHidden a b h v u ≠ 0)).card
      else 0) =
      ∑ a : Fin (d - 1), ∑ b : Fin (d - 1),
        if h : a < b then matrixEntryCount (C.hiddenToHidden a b h) else 0 := by
    calc
      (∑ b : Fin (d - 1), ∑ v : Fin (C.internal b), ∑ a : Fin (d - 1),
          if h : a < b then
            (Finset.univ.filter (fun u : Fin (C.internal a) =>
              C.hiddenToHidden a b h v u ≠ 0)).card
          else 0)
        = ∑ b : Fin (d - 1), ∑ a : Fin (d - 1), ∑ v : Fin (C.internal b),
            if h : a < b then
              (Finset.univ.filter (fun u : Fin (C.internal a) =>
                C.hiddenToHidden a b h v u ≠ 0)).card
            else 0 := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ b : Fin (d - 1), ∑ a : Fin (d - 1),
            if h : a < b then matrixEntryCount (C.hiddenToHidden a b h) else 0 := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            split_ifs with h
            · simpa using (matrixEntryCount_eq_sum_rows (C.hiddenToHidden a b h)).symm
            · simp
      _ = ∑ a : Fin (d - 1), ∑ b : Fin (d - 1),
            if h : a < b then matrixEntryCount (C.hiddenToHidden a b h) else 0 :=
            Finset.sum_comm
  rw [h1, h2]
  omega

lemma sum_outDeg_le_wireCount {K I O : Type*} [Fintype I] [Fintype O] [Zero K] {d : ℕ}
    (C : LayeredLinearCircuit K I O d) :
    (∑ u : Σ l : Fin (d - 1), Fin (C.internal l), C.outDeg u) ≤ C.wireCount := by
  classical
  unfold outDeg wireCount
  rw [Finset.sum_add_distrib, Fintype.sum_sigma, Fintype.sum_sigma]
  have h1 : (∑ a : Fin (d - 1), ∑ u : Fin (C.internal a), ∑ b : Fin (d - 1),
      if h : a < b then
        (Finset.univ.filter (fun v : Fin (C.internal b) =>
          C.hiddenToHidden a b h v u ≠ 0)).card
      else 0) =
      ∑ a : Fin (d - 1), ∑ b : Fin (d - 1),
        if h : a < b then matrixEntryCount (C.hiddenToHidden a b h) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · simpa using (matrixEntryCount_eq_sum_cols (C.hiddenToHidden a b h)).symm
    · simp
  have h2 : (∑ a : Fin (d - 1), ∑ u : Fin (C.internal a),
      (Finset.univ.filter (fun o : O => C.hiddenToOut a o u ≠ 0)).card) =
      ∑ a : Fin (d - 1), matrixEntryCount (C.hiddenToOut a) :=
    Finset.sum_congr rfl fun a _ => (matrixEntryCount_eq_sum_cols (C.hiddenToOut a)).symm
  rw [h1, h2]
  omega

lemma heavy_vertices_card_bound {K I O : Type*} [Fintype I] [Fintype O] [Zero K] {d : ℕ}
    (C : LayeredLinearCircuit K I O d) (Δ : ℕ) :
    let S : Finset (Σ l : Fin (d - 1), Fin (C.internal l)) :=
      Finset.univ.filter (fun u => Δ ≤ C.inDeg u + C.outDeg u)
    Δ * S.card ≤ 2 * C.wireCount := by
  classical
  intro S
  calc
    Δ * S.card = ∑ _u ∈ S, Δ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ S, (C.inDeg u + C.outDeg u) :=
        Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u : Σ l : Fin (d - 1), Fin (C.internal l), (C.inDeg u + C.outDeg u) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = (∑ u, C.inDeg u) + (∑ u, C.outDeg u) := Finset.sum_add_distrib
    _ ≤ C.wireCount + C.wireCount :=
        Nat.add_le_add (sum_inDeg_le_wireCount C) (sum_outDeg_le_wireCount C)
    _ = 2 * C.wireCount := by ring

private lemma entryCount_sum_mul_le {R C_idx K : Type*}
    [Fintype R] [Fintype C_idx] [Semiring K]
    {α : Type*} [Fintype α] {M_idx : α → Type*} [∀ t, Fintype (M_idx t)]
    (A : ∀ t : α, Matrix R (M_idx t) K) (B : ∀ t : α, Matrix (M_idx t) C_idx K)
    (D : ℕ) (hDeg : ∀ t : α, ∀ u : M_idx t,
      by classical exact (Finset.univ.filter (fun r : R => A t r u ≠ 0)).card ≤ D) :
    matrixEntryCount (∑ t : α, A t * B t) ≤ D * ∑ t : α, matrixEntryCount (B t) := by
  classical
  let nz := Finset.univ.filter (fun p : Σ t : α, M_idx t × C_idx => B p.1 p.2.1 p.2.2 ≠ 0)
  let fan : (Σ t : α, M_idx t × C_idx) → Finset (R × C_idx) := fun p =>
    (Finset.univ.filter (fun r : R => A p.1 r p.2.1 ≠ 0)).image (fun r => (r, p.2.2))
  have hsub : Finset.univ.filter (fun rc : R × C_idx => (∑ t : α, A t * B t) rc.1 rc.2 ≠ 0) ⊆
      nz.biUnion fan := by
    intro ⟨r, c⟩ hrc
    have hne : (∑ t : α, A t * B t) r c ≠ 0 := (Finset.mem_filter.mp hrc).2
    rw [Matrix.sum_apply] at hne
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Matrix.mul_apply] at ht
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have hA : A t r u ≠ 0 := left_ne_zero_of_mul hu
    have hB : B t u c ≠ 0 := right_ne_zero_of_mul hu
    refine Finset.mem_biUnion.mpr ⟨⟨t, (u, c)⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
    · exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩, rfl⟩
  have hcard_nz : nz.card = ∑ t : α, matrixEntryCount (B t) := by
    rw [Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold matrixEntryCount
    rw [Finset.card_filter, Fintype.sum_prod_type]
  calc
    matrixEntryCount (∑ t : α, A t * B t)
      ≤ (nz.biUnion fan).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ nz, (fan p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ nz, D := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc
          (fan p).card ≤ (Finset.univ.filter (fun r : R => A p.1 r p.2.1 ≠ 0)).card :=
              Finset.card_image_le
          _ ≤ D := by simpa using hDeg p.1 p.2.1
    _ = nz.card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ = D * ∑ t : α, matrixEntryCount (B t) := by rw [hcard_nz, mul_comm]

lemma transfer_entryCount_le_of_outDeg_le {K I O : Type*} [Semiring K]
    [Fintype I] [Fintype O] {d : ℕ} (C : LayeredLinearCircuit K I O d) (D : ℕ)
    (hOut : ∀ u : Σ l : Fin (d - 1), Fin (C.internal l), C.outDeg u ≤ D) :
    matrixEntryCount C.transfer ≤ C.wireCount * (D + 1) ^ (d - 1) := by
  classical
  let sEval : ℕ → ℕ := fun k =>
    ∑ a : Fin (d - 1), if a.val < k then matrixEntryCount (C.evalInternal a) else 0
  let eIn : ℕ → ℕ := fun k =>
    ∑ a : Fin (d - 1), if a.val < k then matrixEntryCount (C.inToHidden a) else 0
  have hEvalLayer : ∀ l : Fin (d - 1),
      matrixEntryCount (C.evalInternal l) ≤
        matrixEntryCount (C.inToHidden l) + D * sEval l.val := by
    intro l
    rw [C.evalInternal_eq]
    refine (matrixEntryCount_add_le _ _).trans (Nat.add_le_add_left ?_ _)
    let nz := Finset.univ.filter
      (fun q : Σ a : {a : Fin (d - 1) // a < l}, Fin (C.internal a.1) × I =>
        C.evalInternal q.1.1 q.2.1 q.2.2 ≠ 0)
    let fan : (Σ a : {a : Fin (d - 1) // a < l}, Fin (C.internal a.1) × I) →
        Finset (Fin (C.internal l) × I) := fun q =>
      (Finset.univ.filter (fun v : Fin (C.internal l) =>
        C.hiddenToHidden q.1.1 l q.1.2 v q.2.1 ≠ 0)).image (fun v => (v, q.2.2))
    have hsub : Finset.univ.filter (fun vi : Fin (C.internal l) × I =>
        (∑ a : Fin (d - 1),
          if h : a < l then C.hiddenToHidden a l h * C.evalInternal a else 0) vi.1 vi.2 ≠ 0) ⊆
        nz.biUnion fan := by
      intro ⟨v, i⟩ hvi
      have hne := (Finset.mem_filter.mp hvi).2
      rw [Matrix.sum_apply] at hne
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      by_cases hal : a < l
      · simp only [hal, ↓reduceDIte, Matrix.mul_apply] at ha
        obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        refine Finset.mem_biUnion.mpr ⟨⟨⟨a, hal⟩, (u, i)⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hu⟩
        · exact Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hu⟩, rfl⟩
      · simp [hal] at ha
    have hcard_nz : nz.card = sEval l.val := by
      rw [Finset.card_filter, Fintype.sum_sigma]
      have hsub_eq : (∑ a : {a : Fin (d - 1) // a < l},
          ∑ ui : Fin (C.internal a.1) × I,
            if C.evalInternal a.1 ui.1 ui.2 ≠ 0 then 1 else 0) =
          ∑ a : {a : Fin (d - 1) // a < l}, matrixEntryCount (C.evalInternal a.1) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold matrixEntryCount
        rw [Finset.card_filter]
      rw [hsub_eq]
      dsimp only [sEval]
      rw [← Finset.sum_filter (p := fun a : Fin (d - 1) => a.val < l.val)]
      refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    calc
      matrixEntryCount (∑ a : Fin (d - 1),
          if h : a < l then C.hiddenToHidden a l h * C.evalInternal a else 0)
        ≤ (nz.biUnion fan).card := Finset.card_le_card hsub
      _ ≤ ∑ q ∈ nz, (fan q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ nz, D := by
          refine Finset.sum_le_sum fun q _ => ?_
          refine (Finset.card_image_le).trans ?_
          have h1 : (Finset.univ.filter (fun v : Fin (C.internal l) =>
              C.hiddenToHidden q.1.1 l q.1.2 v q.2.1 ≠ 0)).card ≤
              C.outDeg ⟨q.1.1, q.2.1⟩ := by
            unfold outDeg
            refine le_trans ?_ (Nat.le_add_right _ _)
            have hmem : l ∈ (Finset.univ : Finset (Fin (d - 1))) := Finset.mem_univ l
            have hle := Finset.single_le_sum
              (f := fun b : Fin (d - 1) => if h : q.1.1 < b then
                (Finset.univ.filter (fun v : Fin (C.internal b) =>
                  C.hiddenToHidden q.1.1 b h v q.2.1 ≠ 0)).card else 0)
              (fun _ _ => Nat.zero_le _) hmem
            simpa [q.1.2] using hle
          exact h1.trans (hOut ⟨q.1.1, q.2.1⟩)
      _ = nz.card * D := by rw [Finset.sum_const, smul_eq_mul]
      _ = D * sEval l.val := by rw [hcard_nz, mul_comm]
  have hsplit_sum : ∀ (f : Fin (d - 1) → ℕ) (k : ℕ) (hk : k + 1 < d - 1),
      (∑ a : Fin (d - 1), if a.val < k + 2 then f a else 0) =
        (∑ a : Fin (d - 1), if a.val < k + 1 then f a else 0) + f ⟨k + 1, hk⟩ := by
    intro f k hk
    let lk : Fin (d - 1) := ⟨k + 1, hk⟩
    have hsingle : f lk = ∑ a : Fin (d - 1), if a = lk then f a else 0 := by
      simp [Finset.sum_ite_eq']
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = lk
    · subst ha; simp [lk]
    · have hane : a.val ≠ k + 1 := fun h => ha (Fin.ext h)
      have hiff : a.val < k + 2 ↔ a.val < k + 1 := by omega
      simp [ha, hiff]
  have hSeval_step : ∀ k : ℕ, sEval (k + 1) ≤ (D + 1) ^ k * eIn (k + 1) := by
    intro k
    induction k with
    | zero =>
      have hs0 : sEval 0 = 0 := by simp [sEval]
      by_cases hk : 0 < d - 1
      · let l₀ : Fin (d - 1) := ⟨0, hk⟩
        have hs1 : sEval 1 = matrixEntryCount (C.evalInternal l₀) := by
          dsimp only [sEval]
          rw [Finset.sum_eq_single l₀]
          · simp [l₀]
          · intro a _ ha
            have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
            simp [show ¬ a.val < 1 by omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        have he1 : eIn 1 = matrixEntryCount (C.inToHidden l₀) := by
          dsimp only [eIn]
          rw [Finset.sum_eq_single l₀]
          · simp [l₀]
          · intro a _ ha
            have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
            simp [show ¬ a.val < 1 by omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h0 := hEvalLayer l₀
        simp only [l₀, hs0, mul_zero, add_zero] at h0
        simpa [hs1, he1, pow_zero] using h0
      · have hs1 : sEval 1 = 0 := by
          dsimp only [sEval]
          refine Finset.sum_eq_zero fun a _ => ?_
          exfalso; exact hk (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
        simp [hs1]
    | succ k ih =>
      by_cases hk : k + 1 < d - 1
      · let lk : Fin (d - 1) := ⟨k + 1, hk⟩
        have hs_split : sEval (k + 2) = sEval (k + 1) + matrixEntryCount (C.evalInternal lk) :=
          hsplit_sum (fun a => matrixEntryCount (C.evalInternal a)) k hk
        have he_split : eIn (k + 2) = eIn (k + 1) + matrixEntryCount (C.inToHidden lk) :=
          hsplit_sum (fun a => matrixEntryCount (C.inToHidden a)) k hk
        have hstep := hEvalLayer lk
        change matrixEntryCount (C.evalInternal lk) ≤
          matrixEntryCount (C.inToHidden lk) + D * sEval (k + 1) at hstep
        have hpow : 1 ≤ (D + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos D)
        calc
          sEval (k + 2)
            ≤ sEval (k + 1) + (matrixEntryCount (C.inToHidden lk) + D * sEval (k + 1)) := by
              rw [hs_split]; exact Nat.add_le_add_left hstep _
          _ = (D + 1) * sEval (k + 1) + matrixEntryCount (C.inToHidden lk) := by ring
          _ ≤ (D + 1) * ((D + 1) ^ k * eIn (k + 1)) +
              (D + 1) ^ (k + 1) * matrixEntryCount (C.inToHidden lk) := by
              refine Nat.add_le_add (Nat.mul_le_mul_left _ ih) ?_
              exact Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hpow)
          _ = (D + 1) ^ (k + 1) * eIn (k + 2) := by
              rw [he_split, pow_succ']; ring
      · have hs_eq : sEval (k + 2) = sEval (k + 1) := by
          dsimp only [sEval]
          refine Finset.sum_congr rfl fun a _ => ?_
          have halt : a.val < k + 1 := by omega
          have halt2 : a.val < k + 2 := by omega
          simp [halt, halt2]
        have he_eq : eIn (k + 2) = eIn (k + 1) := by
          dsimp only [eIn]
          refine Finset.sum_congr rfl fun a _ => ?_
          have halt : a.val < k + 1 := by omega
          have halt2 : a.val < k + 2 := by omega
          simp [halt, halt2]
        rw [hs_eq, he_eq, pow_succ']
        calc
          sEval (k + 1) ≤ (D + 1) ^ k * eIn (k + 1) := ih
          _ ≤ (D + 1) ^ k * (D + 1) * eIn (k + 1) := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))
          _ = (D + 1) * (D + 1) ^ k * eIn (k + 1) := by rw [mul_comm ((D + 1) ^ k) (D + 1)]
  by_cases hd : d ≤ 1
  · have hzero : d - 1 = 0 := by omega
    have htr : C.transfer = C.inToOut := by
      unfold transfer
      have hempty : (Finset.univ : Finset (Fin (d - 1))) = ∅ := by
        ext a; exfalso; have := a.isLt; omega
      simp [hempty]
    rw [htr, hzero, pow_zero, mul_one]
    unfold wireCount
    omega
  · have hd2 : 2 ≤ d := by omega
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    have hOutSum : matrixEntryCount (∑ a : Fin (d - 1), C.hiddenToOut a * C.evalInternal a) ≤
        D * sEval (d - 1) := by
      have h1 := entryCount_sum_mul_le C.hiddenToOut C.evalInternal D
        (fun a (u : Fin (C.internal a)) => by
          have hle : (Finset.univ.filter (fun o : O => C.hiddenToOut a o u ≠ 0)).card ≤
              C.outDeg ⟨a, u⟩ := by
            unfold outDeg; exact Nat.le_add_left _ _
          exact hle.trans (hOut ⟨a, u⟩))
      refine h1.trans (Nat.mul_le_mul_left D ?_)
      dsimp only [sEval]
      refine Finset.sum_le_sum fun a _ => ?_
      simp [a.isLt]
    have hs_full : sEval (d - 1) ≤ (D + 1) ^ (d - 2) * eIn (d - 1) := by
      simpa [← hd1] using hSeval_step (d - 2)
    have hpow1 : 1 ≤ (D + 1) ^ (d - 1) := Nat.one_le_pow _ _ (Nat.succ_pos D)
    have heIn_le : matrixEntryCount C.inToOut + eIn (d - 1) ≤ C.wireCount := by
      unfold wireCount
      have he : eIn (d - 1) = ∑ l : Fin (d - 1), matrixEntryCount (C.inToHidden l) := by
        dsimp only [eIn]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.isLt]
      rw [he]
      omega
    calc
      matrixEntryCount C.transfer
        ≤ matrixEntryCount C.inToOut +
            matrixEntryCount (∑ a : Fin (d - 1), C.hiddenToOut a * C.evalInternal a) := by
            unfold transfer; exact matrixEntryCount_add_le _ _
      _ ≤ matrixEntryCount C.inToOut + D * sEval (d - 1) :=
            Nat.add_le_add_left hOutSum _
      _ ≤ (D + 1) ^ (d - 1) * matrixEntryCount C.inToOut +
            (D + 1) * ((D + 1) ^ (d - 2) * eIn (d - 1)) := by
            refine Nat.add_le_add
              (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hpow1)) ?_
            exact Nat.mul_le_mul (Nat.le_succ D) hs_full
      _ = (D + 1) ^ (d - 1) * (matrixEntryCount C.inToOut + eIn (d - 1)) := by
            rw [← mul_assoc, ← pow_succ' (D + 1) (d - 2), ← hd1]; ring
      _ ≤ (D + 1) ^ (d - 1) * C.wireCount := Nat.mul_le_mul_left _ heIn_le
      _ = C.wireCount * (D + 1) ^ (d - 1) := mul_comm _ _

end DegreeAndSparsity

/-! ### 3. Valiant's Degree-Cut Decomposition Lemma (`valiant_degree_cut`) -/

section DegreeCut

/-- Subcircuit obtained by deleting all internal vertices in `S`. -/
@[reducible]
def restrictAvoid {K I O : Type*} [Zero K] {d : ℕ}
    (C : LayeredLinearCircuit K I O d)
    (S : Finset (Σ l : Fin (d - 1), Fin (C.internal l))) :
    LayeredLinearCircuit K I O d where
  internal := C.internal
  inToOut := C.inToOut
  inToHidden l := Matrix.of fun v i =>
    if (⟨l, v⟩ : Σ l : Fin (d - 1), Fin (C.internal l)) ∈ S then 0 else C.inToHidden l v i
  hiddenToHidden a b h := Matrix.of fun v u =>
    if (⟨b, v⟩ : Σ l : Fin (d - 1), Fin (C.internal l)) ∈ S ∨
        (⟨a, u⟩ : Σ l : Fin (d - 1), Fin (C.internal l)) ∈ S then 0
    else C.hiddenToHidden a b h v u
  hiddenToOut a := Matrix.of fun o u =>
    if (⟨a, u⟩ : Σ l : Fin (d - 1), Fin (C.internal l)) ∈ S then 0 else C.hiddenToOut a o u

private lemma evalInternal_restrictAvoid_mem {K I O : Type*} [Semiring K] {d : ℕ}
    (C : LayeredLinearCircuit K I O d)
    (S : Finset (Σ l : Fin (d - 1), Fin (C.internal l)))
    (l : Fin (d - 1)) (v : Fin (C.internal l)) (hv : (⟨l, v⟩ : Σ l, Fin (C.internal l)) ∈ S)
    (i : I) :
    (C.restrictAvoid S).evalInternal l v i = 0 := by
  rw [evalInternal_eq]
  simp only [restrictAvoid, Matrix.add_apply, Matrix.of_apply, hv, ↓reduceIte, zero_add,
    Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  split_ifs with ha
  · simp [Matrix.mul_apply, hv]
  · simp

private lemma entryCount_mono {R C_idx K : Type*} [Fintype R] [Fintype C_idx] [Zero K]
    (M N : Matrix R C_idx K) (h : ∀ r c, N r c ≠ 0 → M r c ≠ 0) :
    matrixEntryCount N ≤ matrixEntryCount M := by
  classical
  unfold matrixEntryCount
  exact Finset.card_le_card fun rc hrc =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h rc.1 rc.2 (Finset.mem_filter.mp hrc).2⟩

private lemma restrictAvoid_wireCount_le {K I O : Type*} [Fintype I] [Fintype O] [Zero K]
    {d : ℕ} (C : LayeredLinearCircuit K I O d)
    (S : Finset (Σ l : Fin (d - 1), Fin (C.internal l))) :
    (C.restrictAvoid S).wireCount ≤ C.wireCount := by
  classical
  unfold wireCount
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_) ?_
  · refine Finset.sum_le_sum fun l _ => entryCount_mono _ _ fun v i hv => ?_
    simp only [Matrix.of_apply] at hv
    split_ifs at hv <;> simp_all
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with hab
    · refine entryCount_mono _ _ fun v u hv => ?_
      simp only [Matrix.of_apply] at hv
      split_ifs at hv <;> simp_all
    · exact le_rfl
  · refine Finset.sum_le_sum fun a _ => entryCount_mono _ _ fun o u ho => ?_
    simp only [Matrix.of_apply] at ho
    split_ifs at ho <;> simp_all

private lemma restrictAvoid_outDeg_lt {K I O : Type*} [Fintype I] [Fintype O] [Zero K]
    {d : ℕ} (C : LayeredLinearCircuit K I O d) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (u : Σ l : Fin (d - 1), Fin (C.internal l)) :
    let S := Finset.univ.filter (fun w => Δ ≤ C.inDeg w + C.outDeg w)
    (C.restrictAvoid S).outDeg u < Δ := by
  classical
  intro S
  by_cases hu : u ∈ S
  · have hz : (C.restrictAvoid S).outDeg u = 0 := by
      unfold outDeg restrictAvoid
      have h1 : (∑ b : Fin (d - 1), if h : u.1 < b then
          (Finset.univ.filter (fun v : Fin (C.internal b) =>
            (Matrix.of fun v u' =>
              if (⟨b, v⟩ : Σ l, Fin (C.internal l)) ∈ S ∨
                  (⟨u.1, u'⟩ : Σ l, Fin (C.internal l)) ∈ S then (0 : K)
              else C.hiddenToHidden u.1 b h v u') v u.2 ≠ 0)).card else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        split_ifs with h
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro v _; simp [hu]
        · rfl
      have h2 : (Finset.univ.filter (fun o : O =>
          (Matrix.of fun o u' =>
            if (⟨u.1, u'⟩ : Σ l, Fin (C.internal l)) ∈ S then (0 : K)
            else C.hiddenToOut u.1 o u') o u.2 ≠ 0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro o _; simp [hu]
      rw [h1, h2]
    omega
  · have hlt : C.inDeg u + C.outDeg u < Δ := by
      by_contra hge
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
    have hle : (C.restrictAvoid S).outDeg u ≤ C.outDeg u := by
      unfold outDeg
      refine Nat.add_le_add (Finset.sum_le_sum fun b _ => ?_) ?_
      · split_ifs with h
        · refine Finset.card_le_card fun v hv => ?_
          have hv' := (Finset.mem_filter.mp hv).2
          simp only [restrictAvoid, Matrix.of_apply] at hv'
          split_ifs at hv' <;> simp_all [Finset.mem_filter]
        · exact le_rfl
      · refine Finset.card_le_card fun o ho => ?_
        have ho' := (Finset.mem_filter.mp ho).2
        simp only [restrictAvoid, Matrix.of_apply] at ho'
        split_ifs at ho' <;> simp_all [Finset.mem_filter]
    omega

/-- **Valiant's Degree-Cut Decomposition Lemma**:
For any depth-`d` linear circuit `C` (`d ≥ 1`) with `E = C.wireCount` and threshold `Δ ≥ 1`,
`C.transfer = B + Z` where `Δ * B.rank ≤ 2 * E` and `matrixEntryCount Z ≤ E * Δ ^ (d - 1)`. -/
theorem valiant_degree_cut {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    {d : ℕ} (C : LayeredLinearCircuit K I O d) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ B Z : Matrix O I K,
      C.transfer = B + Z ∧
      Δ * B.rank ≤ 2 * C.wireCount ∧
      matrixEntryCount Z ≤ C.wireCount * Δ ^ (d - 1) := by
  classical
  let S : Finset (Σ l : Fin (d - 1), Fin (C.internal l)) :=
    Finset.univ.filter (fun u => Δ ≤ C.inDeg u + C.outDeg u)
  let Z : Matrix O I K := (C.restrictAvoid S).transfer
  let B : Matrix O I K := C.transfer - Z
  refine ⟨B, Z, (sub_add_cancel C.transfer Z).symm, ?_, ?_⟩
  · -- Rank bound via factoring `B = M_out * M_in` through `S`
    let E_pre : ∀ l : Fin (d - 1), Matrix (Fin (C.internal l)) I K := fun l =>
      C.inToHidden l + ∑ a : Fin (d - 1), if h : a < l then
        C.hiddenToHidden a l h * (C.restrictAvoid S).evalInternal a else 0
    let Δ_E : ∀ l : Fin (d - 1), Matrix (Fin (C.internal l)) I K := fun l =>
      C.evalInternal l - (C.restrictAvoid S).evalInternal l
    let P_S : ∀ l : Fin (d - 1), Matrix (Fin (C.internal l)) (Fin (C.internal l)) K :=
      fun l => Matrix.diagonal (fun v => if (⟨l, v⟩ : Σ l, Fin (C.internal l)) ∈ S then 1 else 0)
    have hE0_pre : ∀ l : Fin (d - 1), ∀ v i,
        (C.restrictAvoid S).evalInternal l v i =
          if (⟨l, v⟩ : Σ l, Fin (C.internal l)) ∈ S then 0 else E_pre l v i := by
      intro l v i
      rw [(C.restrictAvoid S).evalInternal_eq]
      by_cases hv : (⟨l, v⟩ : Σ l, Fin (C.internal l)) ∈ S
      · simp only [hv, ↓reduceIte, Matrix.add_apply, restrictAvoid, Matrix.of_apply, zero_add,
          Matrix.sum_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with ha
        · simp [Matrix.mul_apply, hv]
        · simp
      · simp only [hv, ↓reduceIte, E_pre, Matrix.add_apply, Matrix.sum_apply, restrictAvoid,
          Matrix.of_apply]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with hal
        · simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : (⟨a, u⟩ : Σ l, Fin (C.internal l)) ∈ S
          · have h0 : (C.restrictAvoid S).evalInternal a u i = 0 :=
              evalInternal_restrictAvoid_mem C S a u hu i
            simp [hv, hu, h0]
          · simp [hv, hu]
        · rfl
    have hΔ_rec : ∀ l : Fin (d - 1),
        Δ_E l = P_S l * E_pre l +
          ∑ a : Fin (d - 1), if h : a < l then C.hiddenToHidden a l h * Δ_E a else 0 := by
      intro l
      ext v i
      simp only [Δ_E, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, P_S,
        Matrix.diagonal_mul]
      rw [C.evalInternal_eq, hE0_pre l v i]
      simp only [Matrix.add_apply, Matrix.sum_apply, E_pre]
      by_cases hv : (⟨l, v⟩ : Σ l, Fin (C.internal l)) ∈ S
      · simp only [hv, ↓reduceIte, one_mul, sub_zero]
        have hdiff : (∑ a : Fin (d - 1), (if h : a < l then
              C.hiddenToHidden a l h * C.evalInternal a else 0) v i) =
            (∑ a : Fin (d - 1), (if h : a < l then
              C.hiddenToHidden a l h * (C.restrictAvoid S).evalInternal a else 0) v i) +
            (∑ a : Fin (d - 1), (if h : a < l then
              C.hiddenToHidden a l h *
                (C.evalInternal a - (C.restrictAvoid S).evalInternal a) else 0) v i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with hal
          · simp only [Matrix.mul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
            ring
          · simp
        rw [hdiff]
        ring
      · simp only [hv, ↓reduceIte, zero_mul, zero_add]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with hal
        · simp only [Matrix.mul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
        · simp
    have hB_sum : B = ∑ b : Fin (d - 1), C.hiddenToOut b * Δ_E b := by
      ext o i
      simp only [B, Z, transfer, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Δ_E]
      have hio : (C.restrictAvoid S).inToOut = C.inToOut := rfl
      rw [hio, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Matrix.mul_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : (⟨a, u⟩ : Σ l, Fin (C.internal l)) ∈ S
      · have h0 : (C.restrictAvoid S).evalInternal a u i = 0 :=
          evalInternal_restrictAvoid_mem C S a u hu i
        simp [restrictAvoid, hu, h0]
      · simp [restrictAvoid, hu, mul_sub]
    have hswap : (∑ b : Fin (d - 1), C.hiddenToOut b * Δ_E b) =
        ∑ c : Fin (d - 1), C.outTransfer c * (P_S c * E_pre c) := by
      have hL : (∑ b : Fin (d - 1), C.outTransfer b * Δ_E b) =
          (∑ b : Fin (d - 1), C.hiddenToOut b * Δ_E b) +
          (∑ b : Fin (d - 1), ∑ c : Fin (d - 1),
            if h : b < c then C.outTransfer c * C.hiddenToHidden b c h * Δ_E b else 0) := by
        calc
          (∑ b : Fin (d - 1), C.outTransfer b * Δ_E b)
            = ∑ b : Fin (d - 1), (C.hiddenToOut b +
                ∑ c : Fin (d - 1), if h : b < c then
                  C.outTransfer c * C.hiddenToHidden b c h else 0) * Δ_E b := by
                refine Finset.sum_congr rfl fun b _ => by rw [C.outTransfer_eq]
          _ = (∑ b : Fin (d - 1), C.hiddenToOut b * Δ_E b) +
              (∑ b : Fin (d - 1), ∑ c : Fin (d - 1),
                if h : b < c then C.outTransfer c * C.hiddenToHidden b c h * Δ_E b else 0) := by
                simp_rw [Matrix.add_mul, Finset.sum_add_distrib]
                congr 1
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Matrix.sum_mul]
                refine Finset.sum_congr rfl fun c _ => ?_
                by_cases h : b < c <;> simp [h]
      have hR : (∑ c : Fin (d - 1), C.outTransfer c * Δ_E c) =
          (∑ c : Fin (d - 1), C.outTransfer c * (P_S c * E_pre c)) +
          (∑ c : Fin (d - 1), ∑ b : Fin (d - 1),
            if h : b < c then C.outTransfer c * (C.hiddenToHidden b c h * Δ_E b) else 0) := by
        calc
          (∑ c : Fin (d - 1), C.outTransfer c * Δ_E c)
            = ∑ c : Fin (d - 1), C.outTransfer c * (P_S c * E_pre c +
                ∑ b : Fin (d - 1), if h : b < c then
                  C.hiddenToHidden b c h * Δ_E b else 0) := by
                refine Finset.sum_congr rfl fun c _ => by rw [hΔ_rec]
          _ = (∑ c : Fin (d - 1), C.outTransfer c * (P_S c * E_pre c)) +
              (∑ c : Fin (d - 1), ∑ b : Fin (d - 1),
                if h : b < c then C.outTransfer c * (C.hiddenToHidden b c h * Δ_E b) else 0) := by
                simp_rw [Matrix.mul_add, Finset.sum_add_distrib]
                congr 1
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Matrix.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                by_cases h : b < c <;> simp [h]
      have hdouble : (∑ b : Fin (d - 1), ∑ c : Fin (d - 1),
            if h : b < c then C.outTransfer c * C.hiddenToHidden b c h * Δ_E b else 0) =
          (∑ c : Fin (d - 1), ∑ b : Fin (d - 1),
            if h : b < c then C.outTransfer c * (C.hiddenToHidden b c h * Δ_E b) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · rw [Matrix.mul_assoc]
        · rfl
      have heq := hL.symm.trans hR
      rw [hdouble] at heq
      exact add_right_cancel heq
    let SType := { x : Σ l : Fin (d - 1), Fin (C.internal l) // x ∈ S }
    let M_out : Matrix O SType K := fun o s => C.outTransfer s.1.1 o s.1.2
    let M_in : Matrix SType I K := fun s i => E_pre s.1.1 s.1.2 i
    have hfac : B = M_out * M_in := by
      rw [hB_sum, hswap]
      ext o i
      simp only [Matrix.sum_apply, Matrix.mul_apply]
      have hP : ∀ c : Fin (d - 1), ∀ v : Fin (C.internal c),
          (∑ j : Fin (C.internal c), P_S c v j * E_pre c j i) =
            (if (⟨c, v⟩ : Σ l, Fin (C.internal l)) ∈ S then (1 : K) else 0) * E_pre c v i := by
        intro c v
        dsimp only [P_S]
        rw [← Matrix.mul_apply, Matrix.diagonal_mul]
      have h1 : (∑ c : Fin (d - 1), ∑ v : Fin (C.internal c),
          C.outTransfer c o v * ∑ j : Fin (C.internal c), P_S c v j * E_pre c j i) =
          ∑ x : Σ l : Fin (d - 1), Fin (C.internal l),
            if x ∈ S then C.outTransfer x.1 o x.2 * E_pre x.1 x.2 i else 0 := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hP c v]
        split_ifs <;> simp
      rw [h1, ← Finset.sum_filter (p := fun x => x ∈ S)]
      symm
      refine Finset.sum_bij (fun s _ => s.1) ?_ ?_ ?_ ?_
      · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
      · intro s₁ _ s₂ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hrank : B.rank ≤ S.card := by
      rw [hfac]
      calc
        (M_out * M_in).rank ≤ M_out.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card SType := Matrix.rank_le_card_width _
        _ = S.card := Fintype.card_coe S
    exact (Nat.mul_le_mul_left Δ hrank).trans (heavy_vertices_card_bound C Δ)
  · -- Sparsity bound via `transfer_entryCount_le_of_outDeg_le` with `D = Δ - 1`
    have hOut : ∀ u : Σ l : Fin (d - 1), Fin (C.internal l),
        (C.restrictAvoid S).outDeg u ≤ Δ - 1 := fun u =>
      Nat.le_sub_one_of_lt (restrictAvoid_outDeg_lt C hΔ u)
    have hZ := transfer_entryCount_le_of_outDeg_le (C.restrictAvoid S) (Δ - 1) hOut
    have hD : Δ - 1 + 1 = Δ := Nat.sub_add_cancel hΔ
    rw [hD] at hZ
    exact hZ.trans (Nat.mul_le_mul_right _ (restrictAvoid_wireCount_le C S))

end DegreeCut

end LayeredLinearCircuit

/-! ### 4. Constant-Depth Wire Lower Bounds from Rigidity and Border Rigidity -/

section LowerBounds

/-- Explicit constant `c_d > 0` appearing in Valiant's constant-depth lower bound. -/
def depthDConstant (β η : ℝ) (d : ℕ) : ℝ :=
  min (min 1 (η / (2 : ℝ) ^ (d - 1))) (η * (β / 4) ^ (d - 1))

lemma depthDConstant_pos {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (d : ℕ) :
    0 < depthDConstant β η d := by
  unfold depthDConstant
  positivity

private lemma depth_d_algebraic_step {β η n l : ℝ} {d E : ℕ}
    (hβ : 0 < β) (hη : 0 < η) (hn : 0 < n) (hl : 0 ≤ l) (hd : 1 ≤ d)
    (hSparse : η * n * (2 : ℝ) ^ (l / 8) <
      (E : ℝ) * ((Nat.floor (2 * (E : ℝ) / (β * n)) + 1 : ℕ) : ℝ) ^ (d - 1)) :
    depthDConstant β η d * n * (2 : ℝ) ^ (l / (8 * (d : ℝ))) ≤ (E : ℝ) := by
  set c := depthDConstant β η d
  have hc_pos : 0 < c := depthDConstant_pos hβ hη d
  have hc_le1 : c ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le2 : c ≤ η / (2 : ℝ) ^ (d - 1) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_le3 : c ≤ η * (β / 4) ^ (d - 1) := min_le_right _ _
  have hc_pow : c ^ d ≤ η * (β / 4) ^ (d - 1) :=
    (pow_le_of_le_one hc_pos.le hc_le1 (by omega)).trans hc_le3
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hexp_le : l / (8 * (d : ℝ)) ≤ l / 8 := by
    refine div_le_div_of_nonneg_left hl (by positivity) ?_
    nlinarith
  have h2_le : (2 : ℝ) ^ (l / (8 * (d : ℝ))) ≤ (2 : ℝ) ^ (l / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  set Δ : ℕ := Nat.floor (2 * (E : ℝ) / (β * n)) + 1
  by_cases hsmall : (E : ℝ) ≤ (β / 2) * n
  · have hdiv_le : 2 * (E : ℝ) / (β * n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hfloor_le : (Nat.floor (2 * (E : ℝ) / (β * n)) : ℝ) ≤ 1 := by
      calc
        (Nat.floor (2 * (E : ℝ) / (β * n)) : ℝ) ≤ 2 * (E : ℝ) / (β * n) :=
          Nat.floor_le (by positivity)
        _ ≤ 1 := hdiv_le
    have hΔ_le2 : (Δ : ℝ) ≤ 2 := by
      dsimp only [Δ]
      push_cast
      linarith
    have hΔ_pow : (Δ : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) hΔ_le2 _
    have hE_ge : η * n * (2 : ℝ) ^ (l / 8) < (E : ℝ) * (2 : ℝ) ^ (d - 1) := by
      refine lt_of_lt_of_le hSparse ?_
      exact mul_le_mul_of_nonneg_left hΔ_pow (Nat.cast_nonneg E)
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := by positivity
    have hE_gt : (η / (2 : ℝ) ^ (d - 1)) * n * (2 : ℝ) ^ (l / 8) < (E : ℝ) := by
      have heq : (η / (2 : ℝ) ^ (d - 1)) * n * (2 : ℝ) ^ (l / 8) =
          (η * n * (2 : ℝ) ^ (l / 8)) / (2 : ℝ) ^ (d - 1) := by ring
      rw [heq, div_lt_iff₀ h2pow_pos]
      exact hE_ge
    calc
      c * n * (2 : ℝ) ^ (l / (8 * (d : ℝ)))
        ≤ (η / (2 : ℝ) ^ (d - 1)) * n * (2 : ℝ) ^ (l / 8) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hc_le2 hn.le) h2_le (by positivity)
            (by positivity)
      _ ≤ (E : ℝ) := hE_gt.le
  · push Not at hsmall
    have hdiv_gt : 1 < 2 * (E : ℝ) / (β * n) := by
      rw [one_lt_div (by positivity)]
      linarith
    have hΔ_le : (Δ : ℝ) ≤ 4 * (E : ℝ) / (β * n) := by
      dsimp only [Δ]
      push_cast
      have hfl : (Nat.floor (2 * (E : ℝ) / (β * n)) : ℝ) ≤ 2 * (E : ℝ) / (β * n) :=
        Nat.floor_le (by positivity)
      have h4 : 2 * (E : ℝ) / (β * n) + 1 ≤ 4 * (E : ℝ) / (β * n) := by
        have : 2 * (E : ℝ) / (β * n) + 1 < 2 * (2 * (E : ℝ) / (β * n)) := by linarith
        linarith [show 2 * (2 * (E : ℝ) / (β * n)) = 4 * (E : ℝ) / (β * n) by ring]
      linarith
    have hΔ_pow : (Δ : ℝ) ^ (d - 1) ≤ (4 * (E : ℝ) / (β * n)) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) hΔ_le _
    have hEd : η * (β / 4) ^ (d - 1) * n ^ d * (2 : ℝ) ^ (l / 8) < (E : ℝ) ^ d := by
      have h1 : η * n * (2 : ℝ) ^ (l / 8) < (E : ℝ) * (4 * (E : ℝ) / (β * n)) ^ (d - 1) := by
        refine lt_of_lt_of_le hSparse ?_
        exact mul_le_mul_of_nonneg_left hΔ_pow (Nat.cast_nonneg E)
      have hβ4 : (0 : ℝ) < (β / 4) ^ (d - 1) := by positivity
      have hnd : (0 : ℝ) < n ^ (d - 1) := by positivity
      have hrhs : (E : ℝ) * (4 * (E : ℝ) / (β * n)) ^ (d - 1) =
          (E : ℝ) ^ d / ((β / 4) ^ (d - 1) * n ^ (d - 1)) := by
        have hβ_ne : (β : ℝ) ≠ 0 := hβ.ne'
        have hn_ne : (n : ℝ) ≠ 0 := hn.ne'
        have hEd_eq : (E : ℝ) * (E : ℝ) ^ (d - 1) = (E : ℝ) ^ d := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
        rw [div_pow, mul_pow, div_pow]
        field_simp [hβ_ne, hn_ne]
        rw [← hEd_eq]
        ring
      rw [hrhs, lt_div_iff₀ (mul_pos hβ4 hnd)] at h1
      have hnd1 : n * n ^ (d - 1) = n ^ d := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
      calc
        η * (β / 4) ^ (d - 1) * n ^ d * (2 : ℝ) ^ (l / 8)
          = η * (β / 4) ^ (d - 1) * (n * n ^ (d - 1)) * (2 : ℝ) ^ (l / 8) := by rw [hnd1]
        _ = η * n * (2 : ℝ) ^ (l / 8) * ((β / 4) ^ (d - 1) * n ^ (d - 1)) := by ring
        _ < (E : ℝ) ^ d := h1
    have hpow_lhs : (c * n * (2 : ℝ) ^ (l / (8 * (d : ℝ)))) ^ d =
        c ^ d * n ^ d * (2 : ℝ) ^ (l / 8) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (l / (8 * (d : ℝ)))) d,
        ← Real.rpow_mul (by norm_num)]
      have hexp : l / (8 * (d : ℝ)) * (d : ℝ) = l / 8 := by
        field_simp [hd_pos.ne']
      rw [hexp]
    have hlt_pow : (c * n * (2 : ℝ) ^ (l / (8 * (d : ℝ)))) ^ d < (E : ℝ) ^ d := by
      rw [hpow_lhs]
      refine lt_of_le_of_lt ?_ hEd
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_pow (by positivity)) (by positivity)
    exact (lt_of_pow_lt_pow_left₀ d (Nat.cast_nonneg E) hlt_pow).le

/-- **General Constant-Depth Linear Circuit Lower Bound** from matrix rigidity. -/
theorem depth_d_linear_circuit_lower_bound {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {β η n : ℝ} (hβ : 0 < β) (hη : 0 < η) (hn : 0 < n)
    (hRig : IsRigidAt M (β * n) (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)))
    {d : ℕ} (hd : 1 ≤ d) (C : LayeredLinearCircuit K I O d) (hC : C.transfer = M) :
    depthDConstant β η d * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤
      (C.wireCount : ℝ) := by
  let Δ : ℕ := Nat.floor (2 * (C.wireCount : ℝ) / (β * n)) + 1
  have hΔ : 1 ≤ Δ := Nat.le_add_left 1 _
  obtain ⟨B, Z, hBZ, hrank, hsparse⟩ := C.valiant_degree_cut hΔ
  rw [hC] at hBZ
  have hB : (B.rank : ℝ) ≤ β * n := by
    have hlt : 2 * (C.wireCount : ℝ) / (β * n) < (Δ : ℝ) := by
      dsimp only [Δ]
      push_cast
      exact Nat.lt_floor_add_one _
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    have hrankR : (Δ : ℝ) * (B.rank : ℝ) ≤ 2 * (C.wireCount : ℝ) := by exact_mod_cast hrank
    have hmul : 2 * (C.wireCount : ℝ) < (Δ : ℝ) * (β * n) := (div_lt_iff₀ (by positivity)).mp hlt
    exact le_of_mul_le_mul_left (hrankR.trans hmul.le) hΔ_pos
  have hZnot : ¬ ((matrixEntryCount Z : ℝ) ≤
      η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) := by
    intro hZ
    exact hRig B Z hB hZ hBZ
  have hZlt : η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (matrixEntryCount Z : ℝ) :=
    lt_of_not_ge hZnot
  have hsparseR : (matrixEntryCount Z : ℝ) ≤ (C.wireCount : ℝ) * (Δ : ℝ) ^ (d - 1) := by
    exact_mod_cast hsparse
  exact depth_d_algebraic_step hβ hη hn (Real.sqrt_nonneg _) hd (lt_of_lt_of_le hZlt hsparseR)

/-- **Zariski Border Closure of Depth-`d` Linear Circuits** with at most `E` wires
(over `AlgebraicClosure K`, without bounding internal layer sizes). -/
def DepthDBorderAtMost {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    (M : Matrix O I K) (d E : ℕ) : Prop := by
  classical
  exact ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ C : LayeredLinearCircuit (AlgebraicClosure K) I O d,
      C.wireCount ≤ E →
      MvPolynomial.eval (fun ij => C.transfer ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

lemma depthDBorderAtMost_of_circuit {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    {d : ℕ} (C : LayeredLinearCircuit K I O d) :
    DepthDBorderAtMost C.transfer d C.wireCount := by
  intro p hp
  let φ : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hle : (C.map φ).wireCount ≤ C.wireCount := LayeredLinearCircuit.wireCount_map_le C φ
  have htr : (C.map φ).transfer = C.transfer.map φ := LayeredLinearCircuit.transfer_map C φ
  have h0 := hp (C.map φ) hle
  simpa [htr, Matrix.map_apply, φ] using h0

/-- **General Zariski Border Depth-`d` Linear Circuit Lower Bound**. -/
theorem depth_d_border_lower_bound {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {β η n : ℝ} (hβ : 0 < β) (hη : 0 < η) (hn : 0 < n)
    (hBorder : ¬ BorderRankSupportAtMost M (β * n)
      (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)))
    {d : ℕ} (hd : 1 ≤ d) {E : ℕ} (hDB : DepthDBorderAtMost M d E) :
    depthDConstant β η d * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤
      (E : ℝ) := by
  let Δ : ℕ := Nat.floor (2 * (E : ℝ) / (β * n)) + 1
  have hΔ : 1 ≤ Δ := Nat.le_add_left 1 _
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hSparse : η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) <
      (E : ℝ) * (Δ : ℝ) ^ (d - 1) := by
    by_contra hle
    push Not at hle
    apply hBorder
    intro p hp
    apply hDB p
    intro C hCE
    obtain ⟨B, Z, hBZ, hrank, hsparse⟩ := C.valiant_degree_cut hΔ
    have hlt : 2 * (E : ℝ) / (β * n) < (Δ : ℝ) := by
      dsimp only [Δ]
      push_cast
      exact Nat.lt_floor_add_one _
    have hCE_R : (C.wireCount : ℝ) ≤ (E : ℝ) := by exact_mod_cast hCE
    have hrankR : (Δ : ℝ) * (B.rank : ℝ) ≤ 2 * (C.wireCount : ℝ) := by exact_mod_cast hrank
    have hmul : 2 * (E : ℝ) < (Δ : ℝ) * (β * n) := (div_lt_iff₀ (by positivity)).mp hlt
    have hB : (B.rank : ℝ) ≤ β * n := by
      have h1 : (Δ : ℝ) * (B.rank : ℝ) ≤ (Δ : ℝ) * (β * n) :=
        hrankR.trans (by linarith)
      exact le_of_mul_le_mul_left h1 hΔ_pos
    have hZ : (matrixEntryCount Z : ℝ) ≤
        η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) := by
      have hsparseR : (matrixEntryCount Z : ℝ) ≤ (C.wireCount : ℝ) * (Δ : ℝ) ^ (d - 1) := by
        exact_mod_cast hsparse
      calc
        (matrixEntryCount Z : ℝ)
          ≤ (C.wireCount : ℝ) * (Δ : ℝ) ^ (d - 1) := hsparseR
        _ ≤ (E : ℝ) * (Δ : ℝ) ^ (d - 1) :=
            mul_le_mul_of_nonneg_right hCE_R (by positivity)
        _ ≤ η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) := hle
    have hev := hp 0 B Z feedbackAtMost_zero hB hZ
    simpa [hBZ] using hev
  exact depth_d_algebraic_step hβ hη hn (Real.sqrt_nonneg _) hd hSparse

end LowerBounds

/-! ### 5. Explicit Constant-Depth Lower Bounds for All Four Matrix Families -/

section Applications

/-- **Master Theorem for Any `FourierBlock`** (Zariski border depth-`d` lower bound). -/
theorem fourierBlock_depth_d_border_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{u, v})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n), 2 ≤ n →
        ∀ E : ℕ, DepthDBorderAtMost B.matrix d E →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (E : ℝ) := by
  obtain ⟨β, η, hβ, hη, hMaster⟩ := fourierBlock_border_rigid hBFC
  refine ⟨depthDConstant β η d, depthDConstant_pos hβ hη d, fun {n} {K} _ B hn E hDB => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact depth_d_border_lower_bound hβ hη hn_pos (hMaster B hn).1 (by omega) hDB

/-- **Master Theorem for Any `FourierBlock`** (exact depth-`d` linear circuit lower bound). -/
theorem fourierBlock_depth_d_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{u, v})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} {K : Type v} [Field K] (B : FourierBlock.{u, v} K n), 2 ≤ n →
        ∀ C : LayeredLinearCircuit K (Fin n) (Fin n) d, C.transfer = B.matrix →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (C.wireCount : ℝ) := by
  obtain ⟨c, hc, hBorder⟩ := fourierBlock_depth_d_border_lower_bound hBFC hd
  refine ⟨c, hc, fun {n} {K} _ B hn C hC => ?_⟩
  exact hBorder B hn C.wireCount (hC ▸ depthDBorderAtMost_of_circuit C)

/-- **Family 1a (Walsh–Hadamard, Zariski Border)**: Constant-depth Zariski border lower bound
for `H_{2^k}` over any field `K` with `char(K) ≠ 2`. -/
theorem walshHadamard_depth_d_border_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ} {K : Type v} [Field K], 1 ≤ k → (2 : K) ≠ 0 →
        ∀ E : ℕ, DepthDBorderAtMost (walshHadamardMatrix k K) d E →
          c * (2 ^ k : ℕ) *
            (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / (8 * (d : ℝ))) ≤ (E : ℝ) := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := walshHadamard_rigid hBFC
  refine ⟨depthDConstant β η d, depthDConstant_pos hβ hη d, fun {k} {K} _ hk h2 E hDB => ?_⟩
  have hn_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_pos (by norm_num : 0 < 2) : 0 < 2 ^ k)
  exact depth_d_border_lower_bound hβ hη hn_pos (hRig hk h2).1 (by omega) hDB

/-- **Family 1b (Walsh–Hadamard)**: Constant-depth linear circuit lower bound for `H_{2^k}`
over any field `K` with `char(K) ≠ 2`. -/
theorem walshHadamard_depth_d_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ} {K : Type v} [Field K], 1 ≤ k → (2 : K) ≠ 0 →
        ∀ C : LayeredLinearCircuit K (Fin (2 ^ k)) (Fin (2 ^ k)) d,
          C.transfer = walshHadamardMatrix k K →
          c * (2 ^ k : ℕ) *
            (2 : ℝ) ^ (Real.sqrt (Real.logb 2 (2 ^ k : ℕ)) / (8 * (d : ℝ))) ≤
              (C.wireCount : ℝ) := by
  obtain ⟨c, hc, hBorder⟩ := walshHadamard_depth_d_border_lower_bound hBFC hd
  refine ⟨c, hc, fun {k} {K} _ hk h2 C hC => ?_⟩
  exact hBorder hk h2 C.wireCount (hC ▸ depthDBorderAtMost_of_circuit C)

/-- **Family 2a (General Admissible DFT, Zariski Border)**: Constant-depth Zariski border
lower bound for `F_n` over any admissible field `K`. -/
theorem dft_depth_d_border_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} {K : Type v} [Field K], 2 ≤ n → (n : K) ≠ 0 → ∀ {ζ : K},
        IsPrimitiveRoot ζ n →
        ∀ E : ℕ, DepthDBorderAtMost (dftMatrix n ζ) d E →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (E : ℝ) := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := dft_rigid hBFC
  refine ⟨depthDConstant β η d, depthDConstant_pos hβ hη d,
    fun {n} {K} _ hn hnK {ζ} hζ E hDB => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact depth_d_border_lower_bound hβ hη hn_pos (hRig hn hnK hζ).1 (by omega) hDB

/-- **Family 2b (General Admissible DFT)**: Constant-depth linear circuit lower bound for
`F_n` over any admissible field `K`. -/
theorem dft_depth_d_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, v})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} {K : Type v} [Field K], 2 ≤ n → (n : K) ≠ 0 → ∀ {ζ : K},
        IsPrimitiveRoot ζ n →
        ∀ C : LayeredLinearCircuit K (Fin n) (Fin n) d, C.transfer = dftMatrix n ζ →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (C.wireCount : ℝ) := by
  obtain ⟨c, hc, hBorder⟩ := dft_depth_d_border_lower_bound hBFC hd
  refine ⟨c, hc, fun {n} {K} _ hn hnK {ζ} hζ C hC => ?_⟩
  exact hBorder hn hnK hζ C.wireCount (hC ▸ depthDBorderAtMost_of_circuit C)

/-- **Family 2c (Complex DFT, Zariski Border)**: Constant-depth Zariski border lower bound
for `complexDFTMatrix n` over `ℂ`. -/
theorem complex_dft_depth_d_border_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ E : ℕ, DepthDBorderAtMost (complexDFTMatrix n) d E →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (E : ℝ) := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := complex_dft_rigid hBFC
  refine ⟨depthDConstant β η d, depthDConstant_pos hβ hη d, fun {n} hn E hDB => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact depth_d_border_lower_bound hβ hη hn_pos (hRig hn).1 (by omega) hDB

/-- **Family 2d (Complex DFT)**: Constant-depth linear circuit lower bound for
`complexDFTMatrix n` over `ℂ`. -/
theorem complex_dft_depth_d_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ C : LayeredLinearCircuit ℂ (Fin n) (Fin n) d, C.transfer = complexDFTMatrix n →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (C.wireCount : ℝ) := by
  obtain ⟨c, hc, hBorder⟩ := complex_dft_depth_d_border_lower_bound hBFC hd
  refine ⟨c, hc, fun {n} hn C hC => ?_⟩
  exact hBorder hn C.wireCount (hC ▸ depthDBorderAtMost_of_circuit C)

/-- **Family 3a (Chirp-Toeplitz, Zariski Border)**: Constant-depth Zariski border lower bound
for `chirpToeplitzMatrix n` over `ℂ`. -/
theorem chirpToeplitz_depth_d_border_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ E : ℕ, DepthDBorderAtMost (chirpToeplitzMatrix n) d E →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (E : ℝ) := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := chirpToeplitz_rigid hBFC
  refine ⟨depthDConstant β η d, depthDConstant_pos hβ hη d, fun {n} hn E hDB => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact depth_d_border_lower_bound hβ hη hn_pos (hRig hn).1 (by omega) hDB

/-- **Family 3b (Chirp-Toeplitz)**: Constant-depth linear circuit lower bound for
`chirpToeplitzMatrix n` over `ℂ`. -/
theorem chirpToeplitz_depth_d_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ C : LayeredLinearCircuit ℂ (Fin n) (Fin n) d, C.transfer = chirpToeplitzMatrix n →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (C.wireCount : ℝ) := by
  obtain ⟨c, hc, hBorder⟩ := chirpToeplitz_depth_d_border_lower_bound hBFC hd
  refine ⟨c, hc, fun {n} hn C hC => ?_⟩
  exact hBorder hn C.wireCount (hC ▸ depthDBorderAtMost_of_circuit C)

/-- **Family 3c (Chirp-Hankel, Zariski Border)**: Constant-depth Zariski border lower bound
for `chirpHankelMatrix n` over `ℂ`. -/
theorem chirpHankel_depth_d_border_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ E : ℕ, DepthDBorderAtMost (chirpHankelMatrix n) d E →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (E : ℝ) := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := chirpHankel_rigid hBFC
  refine ⟨depthDConstant β η d, depthDConstant_pos hβ hη d, fun {n} hn E hDB => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact depth_d_border_lower_bound hβ hη hn_pos (hRig hn).1 (by omega) hDB

/-- **Family 3d (Chirp-Hankel)**: Constant-depth linear circuit lower bound for
`chirpHankelMatrix n` over `ℂ`. -/
theorem chirpHankel_depth_d_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ C : LayeredLinearCircuit ℂ (Fin n) (Fin n) d, C.transfer = chirpHankelMatrix n →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (C.wireCount : ℝ) := by
  obtain ⟨c, hc, hBorder⟩ := chirpHankel_depth_d_border_lower_bound hBFC hd
  refine ⟨c, hc, fun {n} hn C hC => ?_⟩
  exact hBorder hn C.wireCount (hC ▸ depthDBorderAtMost_of_circuit C)

/-- **Family 4 (Real Discrete Hartley)**: Constant-depth linear circuit lower bound for
`discreteHartleyMatrix n` over `ℝ`. -/
theorem discreteHartley_depth_d_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0})
    {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ C : LayeredLinearCircuit ℝ (Fin n) (Fin n) d, C.transfer = discreteHartleyMatrix n →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (C.wireCount : ℝ) := by
  obtain ⟨β, η, hβ, hη, hRig⟩ := discreteHartley_rigid hBFC
  refine ⟨depthDConstant β η d, depthDConstant_pos hβ hη d, fun {n} hn C hC => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact depth_d_linear_circuit_lower_bound hβ hη hn_pos (hRig hn) (by omega) C hC

end Applications

end

end TensorConsequences.DepthDLinearCircuits
