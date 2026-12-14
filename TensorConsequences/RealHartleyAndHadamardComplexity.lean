module

public import Mathlib
public import TensorConsequences.MatrixRigidity

@[expose] public section

/-!
# Exact $n(\log n)^{1/2 + o(1)}$ Purely Real Complexity of the Discrete Hartley Transform and Exact $N(\log N)^{1/2 + o(1)}$ Complexity of the Walsh–Hadamard Transform

Directly on top of `TensorConsequences.MatrixRigidity` (`OAI.LinearAlgebra.FiniteFourier`),
this module establishes:

1. **Explicit Real-Complex Binary Linear Circuit Compilers**
   - `complexCircuit_of_realCircuit` (generalizing via `circuitMap` to any ring homomorphism
     `φ : K →+* L`): lifts any purely real circuit `Circuit ℝ I O s` computing `M` to a complex
     circuit `Circuit ℂ I O s` of the **exact same size `s`** computing `M.map Complex.ofRealHom`.
   - `realCircuit_of_complexCircuit` (and `realCircuit_of_complexCircuit_general`): compiles any
     complex circuit `Circuit ℂ I O s` computing `M` into a **purely real** circuit
     `Circuit ℝ I (O ⊕ O) s'` computing `(Re(M x), Im(M x))` with `s' ≤ 6 * s + 2 * |O|`
     (maintaining two real wires `(re, im)` per complex wire using `6` real `BinaryGate`s per
     complex `BinaryGate`, plus at most `2` real gates per output readout from an internal wire).

2. **Exact $n(\log n)^{1/2 + o(1)}$ Purely Real Complexity of the Discrete Hartley Transform**
   - `batched_dht_real_upper_bound` and `dht_real_upper_bound`: assuming
     `BatchedFourierComplexityTheorem` over `ℂ`, `discreteHartleyMatrix n` (and its `J`-batched
     version) has purely real binary linear circuit complexity
     `≤ C_ε * J * n * (1 + Real.logb 2 n) ^ (1 / 2 + ε)` (breaking Bracewell's $O(n \log n)$
     FHT barrier over `ℝ`, with no complex roots of unity).
   - `batched_dht_real_lower_bound` and `dht_real_lower_bound`: via the exact complex-from-Hartley
     identity
     `(complexDFTMatrix n) = ((1 + I)/2) • DHT_n + ((1 - I)/2) • (DHT_n)_{-j, k}`,
     any purely real circuit for `J`-batched `DHT_n` lifts to `ℂ` and computes `J`-batched
     `DFT_n` with `J * n` additional complex gates, yielding both the additive lower bound
     `c * J * n * √(log₂ n) ≤ complexity + J * n` and the universal multiplicative lower bound
     `c' * J * n * √(log₂ n) ≤ complexity` for all `J ≥ 1`, `n ≥ 2`.

3. **Exact $N(\log N)^{1/2 + o(1)}$ Complexity of the Walsh–Hadamard Transform Over Every Field of Characteristic $\ne 2$**
   - `batched_walshHadamard_upper_bound`, `walshHadamard_upper_bound`,
     `batched_walshHadamard_lower_bound`, `walshHadamard_lower_bound`,
     `walshHadamard_exact_rat`, and `walshHadamard_exact_real`:
     instantiating `BatchedFourierComplexityTheorem` on `G = Fin k → ZMod 2` (`N = 2^k`) via
     `walshHadamardFourierBlock` gives exact `O_ε(J * 2^k * (1 + k)^(1/2 + ε))` upper bounds
     and `Ω(J * 2^k * √k)` lower bounds over every field `K` with `(2 : K) ≠ 0`, in particular
     `ℚ` and `ℝ`.
-/

namespace TensorConsequences.RealHartleyAndHadamardComplexity

open Matrix
open TensorConsequences.MatrixRigidity
open TensorConsequences.MatrixRigidity.OAI.LinearAlgebra.FiniteFourier

noncomputable section

/-! ### Part 1: General Circuit Infrastructure & Real-Complex Compilers -/

section CircuitInfrastructure

/-- Map the wires of a `BinaryGate` by `f`. -/
def gateMapW {K W W' : Type*} (f : W → W') (g : BinaryGate K W) : BinaryGate K W' where
  left := f g.left
  right := f g.right
  leftCoeff := g.leftCoeff
  rightCoeff := g.rightCoeff

@[simp]
lemma eval_gateMapW {K W W' : Type*} [Semiring K] (f : W → W')
    (g : BinaryGate K W) (v : W' → K) :
    (gateMapW f g).eval v = g.eval (v ∘ f) := rfl

/-- Map the wires of a `Readout` by `f`. -/
def readoutMapW {K W W' : Type*} (f : W → W') (z : Readout K W) : Readout K W' :=
  match z with
  | .zero => .zero
  | .scaled c w => .scaled c (f w)

@[simp]
lemma eval_readoutMapW {K W W' : Type*} [Semiring K] (f : W → W')
    (z : Readout K W) (v : W' → K) :
    (readoutMapW f z).eval v = z.eval (v ∘ f) := by
  cases z <;> rfl

/-- Map the scalar field of a `BinaryGate` along a ring homomorphism `φ`. -/
def gateMap {K L W : Type*} [Semiring K] [Semiring L] (φ : K →+* L)
    (g : BinaryGate K W) : BinaryGate L W where
  left := g.left
  right := g.right
  leftCoeff := φ g.leftCoeff
  rightCoeff := φ g.rightCoeff

/-- Map the scalar field of a `Readout` along a ring homomorphism `φ`. -/
def readoutMap {K L W : Type*} [Semiring K] [Semiring L] (φ : K →+* L)
    (z : Readout K W) : Readout L W :=
  match z with
  | .zero => .zero
  | .scaled c w => .scaled (φ c) w

/-- Map the scalar field of a `Program` along a ring homomorphism `φ`. -/
def programMap {K L I : Type*} [Semiring K] [Semiring L] (φ : K →+* L) :
    {r : ℕ} → Program K I r → Program L I r
  | _, .nil => .nil
  | _, .step p g => .step (programMap φ p) (gateMap φ g)

/-- Map the scalar field of a `Circuit` along a ring homomorphism `φ`, preserving gate count `s`. -/
def circuitMap {K L I O : Type*} [Semiring K] [Semiring L] {s : ℕ} (φ : K →+* L)
    (c : Circuit K I O s) : Circuit L I O s where
  program := programMap φ c.program
  output o := readoutMap φ (c.output o)

lemma programValue_map {K L I : Type*} [Semiring K] [Semiring L] (φ : K →+* L) :
    {r : ℕ} → (p : Program K I r) → (x : I → K) → (k : Fin r) →
      (programMap φ p).value (φ ∘ x) k = φ (p.value x k)
  | _, .nil, _, k => Fin.elim0 k
  | _, .step p g, x, k => by
    refine Fin.cases ?_ ?_ k
    · change (gateMap φ g).eval (Sum.elim (φ ∘ x) ((programMap φ p).value (φ ∘ x))) =
        φ (g.eval (Sum.elim x (p.value x)))
      have hsum : Sum.elim (φ ∘ x) ((programMap φ p).value (φ ∘ x)) =
          φ ∘ Sum.elim x (p.value x) := by
        ext w
        cases w with
        | inl i => rfl
        | inr j => exact programValue_map φ p x j
      simp only [BinaryGate.eval, gateMap, hsum, Function.comp_apply, map_add, map_mul]
    · intro j
      exact programValue_map φ p x j

lemma circuitEval_map {K L I O : Type*} [Semiring K] [Semiring L] {s : ℕ}
    (φ : K →+* L) (c : Circuit K I O s) (x : I → K) (o : O) :
    (circuitMap φ c).eval (φ ∘ x) o = φ (c.eval x o) := by
  change (readoutMap φ (c.output o)).eval
      (Sum.elim (φ ∘ x) ((programMap φ c.program).value (φ ∘ x))) =
    φ ((c.output o).eval (Sum.elim x (c.program.value x)))
  have hsum : Sum.elim (φ ∘ x) ((programMap φ c.program).value (φ ∘ x)) =
      φ ∘ Sum.elim x (c.program.value x) := by
    ext w
    cases w with
    | inl i => rfl
    | inr j => exact programValue_map φ c.program x j
  cases h : c.output o with
  | zero => simp [readoutMap, Readout.eval]
  | scaled a w => simp [readoutMap, Readout.eval, hsum, map_mul]

lemma circuitMatrix_map {K L I O : Type*} [Semiring K] [Semiring L] {s : ℕ}
    (φ : K →+* L) (c : Circuit K I O s) :
    (circuitMap φ c).matrix = c.matrix.map φ := by
  classical
  ext o i
  simp only [Circuit.matrix, Matrix.map_apply]
  have hsingle : (Pi.single i (1 : L) : I → L) = φ ∘ (Pi.single i (1 : K) : I → K) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  rw [hsingle, circuitEval_map]

lemma realizableAtMost_map {K L I O : Type*} [Semiring K] [Semiring L]
    {M : Matrix O I K} {S : ℕ} (φ : K →+* L) (hM : RealizableAtMost M S) :
    RealizableAtMost (M.map φ) S := by
  rcases hM with ⟨s, hs, c, rfl⟩
  exact ⟨s, hs, circuitMap φ c, circuitMatrix_map φ c⟩

lemma complexity_map_le {K L I O : Type*} [Semiring K] [Semiring L]
    [Fintype I] [Fintype O] (φ : K →+* L) (M : Matrix O I K)
    (hEx : ∃ S, RealizableAtMost M S) :
    complexity (M.map φ) ≤ complexity M := by
  apply Nat.sInf_le
  exact realizableAtMost_map φ (Nat.sInf_mem (show {n | RealizableAtMost M n}.Nonempty from hEx))

/-- **Real-to-Complex Circuit Lifting**: any purely real `Circuit ℝ I O s` lifts via
`Complex.ofRealHom` to a complex `Circuit ℂ I O s` of the **exact same size `s`**. -/
def complexCircuit_of_realCircuit {I O : Type*} {s : ℕ} (c : Circuit ℝ I O s) :
    Circuit ℂ I O s :=
  circuitMap Complex.ofRealHom c

@[simp]
lemma complexCircuit_of_realCircuit_matrix {I O : Type*} {s : ℕ} (c : Circuit ℝ I O s) :
    (complexCircuit_of_realCircuit c).matrix = c.matrix.map Complex.ofRealHom :=
  circuitMatrix_map Complex.ofRealHom c

lemma complexCircuit_of_realCircuit_eval {I O : Type*} {s : ℕ} (c : Circuit ℝ I O s)
    (x : I → ℝ) (o : O) :
    (complexCircuit_of_realCircuit c).eval (fun i => (x i : ℂ)) o = (c.eval x o : ℂ) :=
  circuitEval_map Complex.ofRealHom c x o

/-! #### Reindexing Circuits -/

/-- Transform input wires of a `Program` along an arbitrary map `f : I → I'`. -/
def programMapI {K I I' : Type*} (f : I → I') : {r : ℕ} → Program K I r → Program K I' r
  | _, .nil => .nil
  | _, .step p g => .step (programMapI f p) (gateMapW (Sum.map f id) g)

lemma programValue_mapI {K I I' : Type*} [Semiring K] (f : I → I') :
    {r : ℕ} → (p : Program K I r) → (x' : I' → K) → (k : Fin r) →
      (programMapI f p).value x' k = p.value (x' ∘ f) k
  | _, .nil, _, k => Fin.elim0 k
  | _, .step p g, x', k => by
    refine Fin.cases ?_ ?_ k
    · change (gateMapW (Sum.map f id) g).eval (Sum.elim x' ((programMapI f p).value x')) =
        g.eval (Sum.elim (x' ∘ f) (p.value (x' ∘ f)))
      rw [eval_gateMapW]
      congr 1
      ext w
      cases w with
      | inl i => rfl
      | inr j => exact programValue_mapI f p x' j
    · intro j
      exact programValue_mapI f p x' j

/-- Reindex inputs and outputs of a `Circuit`, preserving gate count `s`. -/
def circuitReindex {K I I' O O' : Type*} {s : ℕ} (eO : O ≃ O') (eI : I ≃ I')
    (c : Circuit K I O s) : Circuit K I' O' s where
  program := programMapI eI c.program
  output o' := readoutMapW (Sum.map eI id) (c.output (eO.symm o'))

lemma circuitEval_reindex {K I I' O O' : Type*} [Semiring K] {s : ℕ}
    (eO : O ≃ O') (eI : I ≃ I') (c : Circuit K I O s) (x' : I' → K) (o' : O') :
    (circuitReindex eO eI c).eval x' o' = c.eval (x' ∘ eI) (eO.symm o') := by
  change (readoutMapW (Sum.map eI id) (c.output (eO.symm o'))).eval
      (Sum.elim x' ((programMapI eI c.program).value x')) =
    (c.output (eO.symm o')).eval (Sum.elim (x' ∘ eI) (c.program.value (x' ∘ eI)))
  rw [eval_readoutMapW]
  congr 1
  ext w
  cases w with
  | inl i => rfl
  | inr j => exact programValue_mapI eI c.program x' j

lemma circuitMatrix_reindex {K I I' O O' : Type*} [Semiring K] {s : ℕ}
    (eO : O ≃ O') (eI : I ≃ I') (c : Circuit K I O s) :
    (circuitReindex eO eI c).matrix = c.matrix.reindex eO eI := by
  classical
  ext o' i'
  simp only [Circuit.matrix, Matrix.reindex_apply, Matrix.submatrix_apply, circuitEval_reindex]
  congr 1
  ext i
  by_cases hi : eI i = i'
  · subst hi; simp
  · have hi' : i ≠ eI.symm i' := fun h => hi (by simp [h])
    simp [Function.comp_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi']

lemma realizableAtMost_reindex {K I I' O O' : Type*} [Semiring K]
    {M : Matrix O I K} (eO : O ≃ O') (eI : I ≃ I') {S : ℕ}
    (hM : RealizableAtMost M S) :
    RealizableAtMost (M.reindex eO eI) S := by
  rcases hM with ⟨s, hs, c, rfl⟩
  exact ⟨s, hs, circuitReindex eO eI c, circuitMatrix_reindex eO eI c⟩

lemma complexity_reindex {K I I' O O' : Type*} [Semiring K]
    [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
    (M : Matrix O I K) (eO : O ≃ O') (eI : I ≃ I') :
    complexity (M.reindex eO eI) = complexity M := by
  unfold complexity
  refine congrArg sInf (Set.ext fun n => ⟨fun h => ?_, realizableAtMost_reindex eO eI⟩)
  have h' := realizableAtMost_reindex eO.symm eI.symm h
  simpa [Matrix.reindex_apply] using h'

/-! #### Linearity of Circuit Evaluation & Circuit Composition -/

lemma programValue_add {K I : Type*} [Semiring K] :
    {r : ℕ} → (p : Program K I r) → (x y : I → K) → (k : Fin r) →
      p.value (x + y) k = p.value x k + p.value y k
  | _, .nil, _, _, k => Fin.elim0 k
  | _, .step p g, x, y, k => by
    refine Fin.cases ?_ ?_ k
    · change g.eval (Sum.elim (x + y) (p.value (x + y))) =
        g.eval (Sum.elim x (p.value x)) + g.eval (Sum.elim y (p.value y))
      have hsum : Sum.elim (x + y) (p.value (x + y)) =
          Sum.elim x (p.value x) + Sum.elim y (p.value y) := by
        ext w
        cases w with
        | inl i => rfl
        | inr j => exact programValue_add p x y j
      simp only [BinaryGate.eval, hsum, Pi.add_apply, mul_add]
      abel
    · intro j
      exact programValue_add p x y j

lemma programValue_mul_right {K I : Type*} [Semiring K] :
    {r : ℕ} → (p : Program K I r) → (x : I → K) → (a : K) → (k : Fin r) →
      p.value (fun i => x i * a) k = p.value x k * a
  | _, .nil, _, _, k => Fin.elim0 k
  | _, .step p g, x, a, k => by
    refine Fin.cases ?_ ?_ k
    · change g.eval (Sum.elim (fun i => x i * a) (p.value (fun i => x i * a))) =
        g.eval (Sum.elim x (p.value x)) * a
      have hsum : Sum.elim (fun i => x i * a) (p.value (fun i => x i * a)) =
          fun w => Sum.elim x (p.value x) w * a := by
        ext w
        cases w with
        | inl i => rfl
        | inr j => exact programValue_mul_right p x a j
      simp only [BinaryGate.eval, hsum, add_mul, mul_assoc]
    · intro j
      exact programValue_mul_right p x a j

lemma circuitEval_add {K I O : Type*} [Semiring K] {s : ℕ}
    (c : Circuit K I O s) (x y : I → K) (o : O) :
    c.eval (x + y) o = c.eval x o + c.eval y o := by
  change (c.output o).eval (Sum.elim (x + y) (c.program.value (x + y))) =
    (c.output o).eval (Sum.elim x (c.program.value x)) +
      (c.output o).eval (Sum.elim y (c.program.value y))
  have hsum : Sum.elim (x + y) (c.program.value (x + y)) =
      Sum.elim x (c.program.value x) + Sum.elim y (c.program.value y) := by
    ext w
    cases w with
    | inl i => rfl
    | inr j => exact programValue_add c.program x y j
  cases h : c.output o with
  | zero => simp [Readout.eval]
  | scaled a w => simp [Readout.eval, hsum, mul_add]

lemma circuitEval_mul_right {K I O : Type*} [Semiring K] {s : ℕ}
    (c : Circuit K I O s) (x : I → K) (a : K) (o : O) :
    c.eval (fun i => x i * a) o = c.eval x o * a := by
  change (c.output o).eval (Sum.elim (fun i => x i * a) (c.program.value (fun i => x i * a))) =
    (c.output o).eval (Sum.elim x (c.program.value x)) * a
  have hsum : Sum.elim (fun i => x i * a) (c.program.value (fun i => x i * a)) =
      fun w => Sum.elim x (c.program.value x) w * a := by
    ext w
    cases w with
    | inl i => rfl
    | inr j => exact programValue_mul_right c.program x a j
  cases h : c.output o with
  | zero => simp [Readout.eval]
  | scaled b w => simp [Readout.eval, hsum, mul_assoc]

lemma circuitEval_zero {K I O : Type*} [Semiring K] {s : ℕ}
    (c : Circuit K I O s) (o : O) :
    c.eval 0 o = 0 := by
  have h := circuitEval_mul_right c 0 0 o
  simp only [mul_zero] at h
  exact h

lemma circuitEval_sum {K I O α : Type*} [Semiring K] {s : ℕ}
    (c : Circuit K I O s) (S : Finset α) (f : α → I → K) (o : O) :
    c.eval (∑ t ∈ S, f t) o = ∑ t ∈ S, c.eval (f t) o := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using circuitEval_zero c o
  | insert t S ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht, circuitEval_add, ih]

lemma circuitMatrix_apply_ite {K I O : Type*} [Semiring K] {s : ℕ}
    (c : Circuit K I O s) (o : O) (i : I) [DecidableEq I] :
    c.matrix o i = c.eval (fun j => if j = i then 1 else 0) o := by
  classical
  unfold Circuit.matrix
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma circuitEval_eq_mulVec {K I O : Type*} [Semiring K] [Fintype I] {s : ℕ}
    (c : Circuit K I O s) (x : I → K) :
    c.eval x = c.matrix *ᵥ x := by
  classical
  ext o
  have hx : x = ∑ i : I, fun j => (Pi.single (M := fun _ => K) i (1 : K) j) * x i := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [circuitEval_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [circuitEval_mul_right]
  rfl

lemma circuitMatrix_eq_iff {K I O : Type*} [Semiring K] [Fintype I] {s : ℕ}
    (c : Circuit K I O s) (M : Matrix O I K) :
    c.matrix = M ↔ ∀ x : I → K, c.eval x = M *ᵥ x := by
  classical
  constructor
  · intro h x
    rw [← h]
    exact circuitEval_eq_mulVec c x
  · intro h
    ext o i
    have hi := congr_fun (h (Pi.single i 1)) o
    simpa [Circuit.matrix] using hi

/-- Build a `Program` of `r` input-only gates. -/
def programOfInputGates {K W : Type*} :
    {r : ℕ} → (Fin r → BinaryGate K W) → Program K W r
  | 0, _ => .nil
  | _ + 1, g => .step (programOfInputGates (fun k => g k.succ)) (gateMapW Sum.inl (g 0))

lemma programValue_ofInputGates {K W : Type*} [Semiring K] :
    {r : ℕ} → (g : Fin r → BinaryGate K W) → (x : W → K) → (k : Fin r) →
      (programOfInputGates g).value x k = (g k).eval x
  | 0, _, _, k => Fin.elim0 k
  | _ + 1, g, x, k => by
    refine Fin.cases ?_ ?_ k
    · change (gateMapW Sum.inl (g 0)).eval (Sum.elim x ((programOfInputGates fun k => g k.succ).value x)) =
        (g 0).eval x
      rw [eval_gateMapW]
      rfl
    · intro j
      simp only [programOfInputGates, Program.value, Fin.cases_succ]
      exact programValue_ofInputGates (fun t => g t.succ) x j

/-- Helper for `programComp`: translate one input/wire term. -/
def compTerm {K I W : Type*} [Semiring K] {s₁ : ℕ}
    (out₁ : W → Readout K (I ⊕ Fin s₁)) (w₀ : I ⊕ Fin s₁) (r : ℕ) :
    W ⊕ Fin r → K → (I ⊕ Fin (s₁ + r)) × K
  | .inr j, c => (.inr ⟨j.val, by omega⟩, c)
  | .inl u, c =>
    let lift₁ : I ⊕ Fin s₁ → I ⊕ Fin (s₁ + r) :=
      Sum.elim Sum.inl (fun k => .inr ⟨r + k.val, by omega⟩)
    match out₁ u with
    | .zero => (lift₁ w₀, 0)
    | .scaled a src => (lift₁ src, c * a)

/-- Helper for `programComp`: translate a gate over `W ⊕ Fin r` to a gate over `I ⊕ Fin (s₁ + r)`. -/
def compGate {K I W : Type*} [Semiring K] {s₁ : ℕ}
    (out₁ : W → Readout K (I ⊕ Fin s₁)) (w₀ : I ⊕ Fin s₁) (r : ℕ)
    (g : BinaryGate K (W ⊕ Fin r)) : BinaryGate K (I ⊕ Fin (s₁ + r)) :=
  let l := compTerm out₁ w₀ r g.left g.leftCoeff
  let r' := compTerm out₁ w₀ r g.right g.rightCoeff
  ⟨l.1, r'.1, l.2, r'.2⟩

/-- Sequential composition of a `Program K W r` on top of a `Program K I s₁` whose readouts are
`out₁`. -/
def programComp {K I W : Type*} [Semiring K] {s₁ : ℕ}
    (p₁ : Program K I s₁) (out₁ : W → Readout K (I ⊕ Fin s₁)) (w₀ : I ⊕ Fin s₁) :
    {r : ℕ} → Program K W r → Program K I (s₁ + r)
  | 0, .nil => p₁
  | r' + 1, .step p₂ g => .step (programComp p₁ out₁ w₀ p₂) (compGate out₁ w₀ r' g)

lemma programValue_comp {K I W : Type*} [Semiring K] {s₁ : ℕ}
    (p₁ : Program K I s₁) (out₁ : W → Readout K (I ⊕ Fin s₁)) (w₀ : I ⊕ Fin s₁)
    (x : I → K) :
    {r : ℕ} → (p₂ : Program K W r) →
      (∀ k : Fin s₁,
        (programComp p₁ out₁ w₀ p₂).value x ⟨r + k.val, by omega⟩ = p₁.value x k) ∧
      (∀ j : Fin r,
        (programComp p₁ out₁ w₀ p₂).value x ⟨j.val, by omega⟩ =
          p₂.value (fun u => (out₁ u).eval (Sum.elim x (p₁.value x))) j)
  | 0, .nil => by
    constructor
    · intro k
      have hk : (⟨0 + k.val, by omega⟩ : Fin (s₁ + 0)) = k := Fin.ext (Nat.zero_add k.val)
      rw [hk]
      rfl
    · intro j
      exact Fin.elim0 j
  | r' + 1, .step p₂' g => by
    have ih := programValue_comp p₁ out₁ w₀ x p₂'
    let v' := (programComp p₁ out₁ w₀ p₂').value x
    let y : W → K := fun u => (out₁ u).eval (Sum.elim x (p₁.value x))
    have hgate : (compGate out₁ w₀ r' g).eval (Sum.elim x v') =
        g.eval (Sum.elim y (p₂'.value y)) := by
      have hterm : ∀ (w : W ⊕ Fin r') (c : K),
          (compTerm out₁ w₀ r' w c).2 * Sum.elim x v' (compTerm out₁ w₀ r' w c).1 =
            c * Sum.elim y (p₂'.value y) w := by
        intro w c
        cases w with
        | inr j =>
          simp only [compTerm, Sum.elim_inr]
          exact congrArg (c * ·) (ih.2 j)
        | inl u =>
          simp only [compTerm, Sum.elim_inl]
          cases hu : out₁ u with
          | zero => simp [y, hu, Readout.eval]
          | scaled a src =>
            simp only [y, hu, Readout.eval, mul_assoc]
            congr 2
            cases src with
            | inl i => rfl
            | inr k =>
              simp only [Sum.elim_inr]
              exact ih.1 k
      simp only [BinaryGate.eval, compGate]
      exact congrArg₂ (· + ·) (hterm g.left g.leftCoeff) (hterm g.right g.rightCoeff)
    constructor
    · intro k
      have hk : (⟨(r' + 1) + k.val, by show (r' + 1) + k.val < s₁ + (r' + 1); omega⟩ :
          Fin (s₁ + (r' + 1))) =
          Fin.succ ⟨r' + k.val, by show r' + k.val < s₁ + r'; omega⟩ := by
        ext; dsimp; omega
      rw [hk]
      exact ih.1 k
    · intro j
      refine Fin.cases ?_ ?_ j
      · have hj : (⟨(0 : Fin (r' + 1)).val, by omega⟩ : Fin (s₁ + (r' + 1))) = 0 := rfl
        rw [hj]
        exact hgate
      · intro j₀
        have hj : (⟨j₀.succ.val, by show j₀.succ.val < s₁ + (r' + 1); omega⟩ :
            Fin (s₁ + (r' + 1))) =
            Fin.succ ⟨j₀.val, by show j₀.val < s₁ + r'; omega⟩ := rfl
        rw [hj]
        exact ih.2 j₀

/-- Translate a `Readout` from `W ⊕ Fin s₂` to `I ⊕ Fin (s₁ + s₂)`. -/
def compReadout {K I W : Type*} [Semiring K] {s₁ : ℕ}
    (out₁ : W → Readout K (I ⊕ Fin s₁)) (s₂ : ℕ) (z : Readout K (W ⊕ Fin s₂)) :
    Readout K (I ⊕ Fin (s₁ + s₂)) :=
  match z with
  | .zero => .zero
  | .scaled c (.inr j) => .scaled c (.inr ⟨j.val, by omega⟩)
  | .scaled c (.inl u) =>
    match out₁ u with
    | .zero => .zero
    | .scaled a (.inl i) => .scaled (c * a) (.inl i)
    | .scaled a (.inr k) => .scaled (c * a) (.inr ⟨s₂ + k.val, by omega⟩)

/-- Sequential composition `c₂ ∘ c₁` of two circuits in `s₁ + s₂` gates. -/
def circuitComp {K I W O : Type*} [Semiring K] {s₁ s₂ : ℕ}
    (c₂ : Circuit K W O s₂) (c₁ : Circuit K I W s₁) (w₀ : I ⊕ Fin s₁) :
    Circuit K I O (s₁ + s₂) where
  program := programComp c₁.program c₁.output w₀ c₂.program
  output o := compReadout c₁.output s₂ (c₂.output o)

lemma circuitEval_comp {K I W O : Type*} [Semiring K] {s₁ s₂ : ℕ}
    (c₂ : Circuit K W O s₂) (c₁ : Circuit K I W s₁) (w₀ : I ⊕ Fin s₁)
    (x : I → K) (o : O) :
    (circuitComp c₂ c₁ w₀).eval x o = c₂.eval (c₁.eval x) o := by
  have hcomp := programValue_comp c₁.program c₁.output w₀ x c₂.program
  change (compReadout c₁.output s₂ (c₂.output o)).eval
      (Sum.elim x ((programComp c₁.program c₁.output w₀ c₂.program).value x)) =
    (c₂.output o).eval (Sum.elim (c₁.eval x) (c₂.program.value (c₁.eval x)))
  cases hz : c₂.output o with
  | zero => simp [compReadout, Readout.eval]
  | scaled c w =>
    cases w with
    | inr j =>
      simp only [compReadout, Readout.eval, Sum.elim_inr]
      congr 1
      exact hcomp.2 j
    | inl u =>
      simp only [compReadout, Readout.eval, Sum.elim_inl]
      change (match c₁.output u with
        | .zero => Readout.zero
        | .scaled a (.inl i) => Readout.scaled (c * a) (Sum.inl i)
        | .scaled a (.inr k) =>
          Readout.scaled (c * a) (Sum.inr (Fin.mk (s₂ + k.val) (by omega)))).eval
          (Sum.elim x ((programComp c₁.program c₁.output w₀ c₂.program).value x)) =
        c * c₁.eval x u
      cases hu : c₁.output u with
      | zero => simp [Circuit.eval, hu, Readout.eval]
      | scaled a src =>
        cases src with
        | inl i => simp [Circuit.eval, hu, Readout.eval, mul_assoc]
        | inr k =>
          simp only [Readout.eval, Sum.elim_inr, Circuit.eval, hu, mul_assoc]
          congr 2
          exact hcomp.1 k

lemma realizableAtMost_mul {K I W O : Type*} [Semiring K] [Fintype I] [Fintype W]
    {M₁ : Matrix W I K} {M₂ : Matrix O W K} {S₁ S₂ : ℕ}
    (h₁ : RealizableAtMost M₁ S₁) (h₂ : RealizableAtMost M₂ S₂) :
    RealizableAtMost (M₂ * M₁) (S₁ + S₂) := by
  rcases h₁ with ⟨s₁, hs₁, c₁, rfl⟩
  rcases h₂ with ⟨s₂, hs₂, c₂, rfl⟩
  by_cases hne : Nonempty (I ⊕ Fin s₁)
  · obtain ⟨w₀⟩ := hne
    refine ⟨s₁ + s₂, Nat.add_le_add hs₁ hs₂, circuitComp c₂ c₁ w₀, ?_⟩
    rw [circuitMatrix_eq_iff]
    intro x
    ext o
    rw [circuitEval_comp, circuitEval_eq_mulVec c₂, circuitEval_eq_mulVec c₁, Matrix.mulVec_mulVec]
  · rw [not_nonempty_iff] at hne
    have : IsEmpty I := ⟨fun i => hne.elim (.inl i)⟩
    refine ⟨0, Nat.zero_le _, ⟨.nil, fun _ => .zero⟩, ?_⟩
    ext o i
    exact IsEmpty.elim this i

/-! #### Universal Realizability (`RealizableAtMost M (complexity M)`) -/

private def partialRowProg {K : Type*} [Semiring K] {n : ℕ} (hn : 0 < n)
    (f : Fin n → K) : (m : ℕ) → Program K (Fin n) m
  | 0 => .nil
  | 1 => .step .nil ⟨.inl ⟨0, hn⟩, .inl ⟨0, hn⟩, f ⟨0, hn⟩, 0⟩
  | m + 2 =>
    let g : BinaryGate K (Fin n ⊕ Fin (m + 1)) :=
      if h : m + 1 < n then
        ⟨.inr 0, .inl ⟨m + 1, h⟩, 1, f ⟨m + 1, h⟩⟩
      else
        ⟨.inr 0, .inr 0, 1, 0⟩
    .step (partialRowProg hn f (m + 1)) g

private lemma value_partialRowProg_zero {K : Type*} [Semiring K] {n : ℕ} (hn : 0 < n)
    (f : Fin n → K) :
    ∀ (m : ℕ) (_hm : m + 1 ≤ n) (x : Fin n → K),
      (partialRowProg hn f (m + 1)).value x 0 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ m), f j * x j
  | 0, _hm, x => by
    simp only [partialRowProg, Program.value, Fin.cases_zero, BinaryGate.eval,
      Sum.elim_inl]
    have hset : Finset.univ.filter (fun j : Fin n => j.val ≤ 0) = {⟨0, hn⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hset, Finset.sum_singleton]
    simp
  | m + 1, hm, x => by
    have ih := value_partialRowProg_zero hn f m (by omega) x
    have hlt : m + 1 < n := by omega
    simp only [partialRowProg, Program.value, Fin.cases_zero, hlt, ↓reduceDIte,
      BinaryGate.eval, Sum.elim_inr, Sum.elim_inl, one_mul, ih]
    have hset : Finset.univ.filter (fun j : Fin n => j.val ≤ m + 1) =
        insert ⟨m + 1, hlt⟩ (Finset.univ.filter (fun j : Fin n => j.val ≤ m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hmem : (⟨m + 1, hlt⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val ≤ m) := by
      simp
    rw [hset, Finset.sum_insert hmem, add_comm]

private def rowCircuit {K : Type*} [Semiring K] (n : ℕ) (f : Fin n → K) :
    Circuit K (Fin n) Unit n :=
  match n with
  | 0 => ⟨.nil, fun _ => .zero⟩
  | n' + 1 => ⟨partialRowProg (Nat.succ_pos n') f (n' + 1), fun _ => .scaled 1 (.inr 0)⟩

private lemma rowCircuit_eval {K : Type*} [Semiring K] (n : ℕ) (f : Fin n → K)
    (x : Fin n → K) :
    (rowCircuit n f).eval x () = ∑ j : Fin n, f j * x j := by
  cases n with
  | zero => simp [rowCircuit, Circuit.eval, Readout.eval]
  | succ n' =>
    have hn : 0 < n' + 1 := Nat.succ_pos n'
    simp only [rowCircuit, Circuit.eval, Readout.eval, Sum.elim_inr, one_mul]
    rw [value_partialRowProg_zero hn f n' le_rfl x]
    have hset : Finset.univ.filter (fun j : Fin (n' + 1) => j.val ≤ n') = Finset.univ := by
      ext j
      simp [Nat.lt_succ_iff.mp j.isLt]
    rw [hset]

private lemma exists_circuit_fin {K : Type*} [Semiring K] (m n : ℕ) (M : Matrix (Fin m) (Fin n) K) :
    ∃ s, ∃ c : Circuit K (Fin n) (Fin m) s, c.matrix = M := by
  induction m with
  | zero =>
    refine ⟨0, ⟨.nil, Fin.elim0⟩, ?_⟩
    ext o
    exact Fin.elim0 o
  | succ m' ih =>
    by_cases hn : 0 < n
    · obtain ⟨s, c, hc⟩ := ih (fun i j => M i.succ j)
      let rC := rowCircuit n (fun j => M 0 j)
      let cId : Circuit K (Fin n) (Fin n ⊕ Fin m') s :=
        ⟨c.program, Sum.elim (fun i => Readout.scaled 1 (.inl i)) (fun i => c.output i)⟩
      let cTop : Circuit K (Fin n ⊕ Fin m') (Fin (m' + 1)) n :=
        { program := programMapI Sum.inl rC.program
          output := Fin.cases (readoutMapW (Sum.map Sum.inl id) (rC.output ()))
            (fun i => Readout.scaled 1 (.inl (.inr i))) }
      refine ⟨s + n, circuitComp cTop cId (.inl ⟨0, hn⟩), ?_⟩
      rw [circuitMatrix_eq_iff]
      intro x
      ext o
      rw [circuitEval_comp]
      have hcId_inl : ∀ i : Fin n, cId.eval x (.inl i) = x i := fun i => by
        simp [cId, Circuit.eval, Readout.eval]
      have hcId_inr : ∀ i : Fin m', cId.eval x (.inr i) = c.eval x i := fun i => by
        simp [cId, Circuit.eval]
      refine Fin.cases ?_ ?_ o
      · change (readoutMapW (Sum.map Sum.inl id) (rC.output ())).eval
            (Sum.elim (cId.eval x) ((programMapI Sum.inl rC.program).value (cId.eval x))) =
          (M *ᵥ x) 0
        rw [eval_readoutMapW]
        have hsum : Sum.elim (cId.eval x) ((programMapI Sum.inl rC.program).value (cId.eval x)) ∘
            Sum.map Sum.inl id = Sum.elim x (rC.program.value x) := by
          ext w
          cases w with
          | inl i => exact hcId_inl i
          | inr j =>
            simp only [Function.comp_apply, Sum.map_inr, id_eq, Sum.elim_inr]
            rw [programValue_mapI]
            congr 1
            ext i
            exact hcId_inl i
        rw [hsum]
        change rC.eval x () = (M *ᵥ x) 0
        rw [rowCircuit_eval]
        rfl
      · intro i
        change (Readout.scaled 1 (Sum.inl (Sum.inr i))).eval _ = (M *ᵥ x) i.succ
        simp only [Readout.eval, Sum.elim_inl, one_mul, hcId_inr]
        rw [circuitEval_eq_mulVec c, hc]
        rfl
    · have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨0, ⟨.nil, fun _ => .zero⟩, ?_⟩
      ext o i
      exact Fin.elim0 i

lemma exists_circuit_of_matrix {K I O : Type*} [Semiring K] [Fintype I] [Fintype O]
    (M : Matrix O I K) :
    ∃ s, ∃ c : Circuit K I O s, c.matrix = M := by
  let eI := Fintype.equivFin I
  let eO := Fintype.equivFin O
  obtain ⟨s, c, hc⟩ := exists_circuit_fin (Fintype.card O) (Fintype.card I)
    (M.reindex eO eI)
  refine ⟨s, circuitReindex eO.symm eI.symm c, ?_⟩
  rw [circuitMatrix_reindex, hc]
  ext o i
  simp [Matrix.reindex_apply]

lemma exists_realizable_of_matrix {K I O : Type*} [Semiring K] [Fintype I] [Fintype O]
    (M : Matrix O I K) :
    ∃ S, RealizableAtMost M S := by
  obtain ⟨s, c, hc⟩ := exists_circuit_of_matrix M
  exact ⟨s, s, le_rfl, c, hc⟩

lemma realizable_complexity {K I O : Type*} [Semiring K] [Fintype I] [Fintype O]
    (M : Matrix O I K) :
    RealizableAtMost M (complexity M) :=
  Nat.sInf_mem (show {n | RealizableAtMost M n}.Nonempty from exists_realizable_of_matrix M)

lemma complexity_le_of_realizable {K I O : Type*} [Semiring K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {S : ℕ} (h : RealizableAtMost M S) :
    complexity M ≤ S :=
  Nat.sInf_le h

lemma complexity_mul_le {K I W O : Type*} [Semiring K] [Fintype I] [Fintype W] [Fintype O]
    (M₂ : Matrix O W K) (M₁ : Matrix W I K) :
    complexity (M₂ * M₁) ≤ complexity M₁ + complexity M₂ :=
  complexity_le_of_realizable
    (realizableAtMost_mul (realizable_complexity M₁) (realizable_complexity M₂))

/-! #### Explicit Complex-to-Real Binary Linear Circuit Compiler (`realCircuit_of_complexCircuit`) -/

def reWire {I : Type*} {r : ℕ} (off : ℕ) : I ⊕ Fin r → I ⊕ Fin (6 * r + off)
  | .inl i => .inl i
  | .inr k => .inr ⟨6 * k.val + 3 + off, by omega⟩

def imWire {I : Type*} {r : ℕ} (off : ℕ) : I ⊕ Fin r → I ⊕ Fin (6 * r + off)
  | .inl i => .inl i
  | .inr k => .inr ⟨6 * k.val + off, by omega⟩

def imScale {I : Type*} {r : ℕ} : I ⊕ Fin r → ℝ → ℝ
  | .inl _ => fun _ => 0
  | .inr _ => id

/-- Compile a complex `Program ℂ I r` into a purely real `Program ℝ I (6 * r)` maintaining
two real wires `(re, im)` for each complex register (`6` real `BinaryGate`s per complex gate). -/
def realProgram_of_complexProgram {I : Type*} :
    {r : ℕ} → Program ℂ I r → Program ℝ I (6 * r)
  | 0, .nil => .nil
  | r + 1, .step p g =>
    let p0 := realProgram_of_complexProgram p
    let a := g.leftCoeff.re
    let b := g.leftCoeff.im
    let c := g.rightCoeff.re
    let d := g.rightCoeff.im
    let g1 : BinaryGate ℝ (I ⊕ Fin (6 * r)) :=
      ⟨reWire 0 g.left, imWire 0 g.left, a, imScale g.left (-b)⟩
    let g2 : BinaryGate ℝ (I ⊕ Fin (6 * r + 1)) :=
      ⟨reWire 1 g.right, imWire 1 g.right, c, imScale g.right (-d)⟩
    let g3 : BinaryGate ℝ (I ⊕ Fin (6 * r + 2)) :=
      ⟨.inr ⟨1, by omega⟩, .inr ⟨0, by omega⟩, 1, 1⟩
    let g4 : BinaryGate ℝ (I ⊕ Fin (6 * r + 3)) :=
      ⟨reWire 3 g.left, imWire 3 g.left, b, imScale g.left a⟩
    let g5 : BinaryGate ℝ (I ⊕ Fin (6 * r + 4)) :=
      ⟨reWire 4 g.right, imWire 4 g.right, d, imScale g.right c⟩
    let g6 : BinaryGate ℝ (I ⊕ Fin (6 * r + 5)) :=
      ⟨.inr ⟨1, by omega⟩, .inr ⟨0, by omega⟩, 1, 1⟩
    (((((p0.step g1).step g2).step g3).step g4).step g5).step g6

private lemma realProgram_eval_pair {I : Type*} {r : ℕ} (x : I → ℝ)
    (v0 : Fin (6 * r) → ℝ) (vc : Fin r → ℂ)
    (hvc : ∀ k : Fin r,
      v0 ⟨6 * k.val + 3, by omega⟩ = (vc k).re ∧ v0 ⟨6 * k.val, by omega⟩ = (vc k).im)
    (off : ℕ) (voff : Fin (6 * r + off) → ℝ)
    (hoff : ∀ t : Fin (6 * r), voff ⟨t.val + off, by omega⟩ = v0 t)
    (w : I ⊕ Fin r) (α β : ℝ) :
    α * Sum.elim x voff (reWire off w) + imScale w β * Sum.elim x voff (imWire off w) =
      α * (Sum.elim (fun i => (x i : ℂ)) vc w).re +
        β * (Sum.elim (fun i => (x i : ℂ)) vc w).im := by
  cases w with
  | inl i =>
    simp [reWire, imWire, imScale]
  | inr k =>
    simp only [reWire, imWire, imScale, id_eq, Sum.elim_inr]
    have h1 := hoff ⟨6 * k.val + 3, by omega⟩
    have h2 := hoff ⟨6 * k.val, by omega⟩
    have hk := hvc k
    have idx1 : (⟨6 * k.val + 3 + off, by omega⟩ : Fin (6 * r + off)) =
        ⟨(⟨6 * k.val + 3, by omega⟩ : Fin (6 * r)).val + off, by omega⟩ := rfl
    have idx2 : (⟨6 * k.val + off, by omega⟩ : Fin (6 * r + off)) =
        ⟨(⟨6 * k.val, by omega⟩ : Fin (6 * r)).val + off, by omega⟩ := rfl
    rw [idx1, h1, hk.1, idx2, h2, hk.2]

lemma realProgram_of_complexProgram_value {I : Type*} :
    {r : ℕ} → (p : Program ℂ I r) → (x : I → ℝ) → (k : Fin r) →
      (realProgram_of_complexProgram p).value x ⟨6 * k.val + 3, by omega⟩ =
        (p.value (fun i => (x i : ℂ)) k).re ∧
      (realProgram_of_complexProgram p).value x ⟨6 * k.val, by omega⟩ =
        (p.value (fun i => (x i : ℂ)) k).im
  | 0, .nil, _, k => Fin.elim0 k
  | r + 1, .step p g, x, k => by
    have ih := realProgram_of_complexProgram_value p x
    let p0 := realProgram_of_complexProgram p
    let a := g.leftCoeff.re
    let b := g.leftCoeff.im
    let c := g.rightCoeff.re
    let d := g.rightCoeff.im
    let g1 : BinaryGate ℝ (I ⊕ Fin (6 * r)) :=
      ⟨reWire 0 g.left, imWire 0 g.left, a, imScale g.left (-b)⟩
    let g2 : BinaryGate ℝ (I ⊕ Fin (6 * r + 1)) :=
      ⟨reWire 1 g.right, imWire 1 g.right, c, imScale g.right (-d)⟩
    let g3 : BinaryGate ℝ (I ⊕ Fin (6 * r + 2)) :=
      ⟨.inr ⟨1, by omega⟩, .inr ⟨0, by omega⟩, 1, 1⟩
    let g4 : BinaryGate ℝ (I ⊕ Fin (6 * r + 3)) :=
      ⟨reWire 3 g.left, imWire 3 g.left, b, imScale g.left a⟩
    let g5 : BinaryGate ℝ (I ⊕ Fin (6 * r + 4)) :=
      ⟨reWire 4 g.right, imWire 4 g.right, d, imScale g.right c⟩
    let g6 : BinaryGate ℝ (I ⊕ Fin (6 * r + 5)) :=
      ⟨.inr ⟨1, by omega⟩, .inr ⟨0, by omega⟩, 1, 1⟩
    let p1 := p0.step g1
    let p2 := p1.step g2
    let p3 := p2.step g3
    let p4 := p3.step g4
    let p5 := p4.step g5
    let p6 := p5.step g6
    let v0 := p0.value x
    let v1 := p1.value x
    let v2 := p2.value x
    let v3 := p3.value x
    let v4 := p4.value x
    let v5 := p5.value x
    let v6 := p6.value x
    have hv1_shift : ∀ t : Fin (6 * r), v1 ⟨t.val + 1, by omega⟩ = v0 t := fun t => by
      change Fin.cases (g1.eval (Sum.elim x v0)) v0 ⟨t.val + 1, by omega⟩ = v0 t
      rfl
    have hv2_shift : ∀ t : Fin (6 * r), v2 ⟨t.val + 2, by omega⟩ = v0 t := fun t => by
      change Fin.cases (g2.eval (Sum.elim x v1)) v1 ⟨t.val + 2, by omega⟩ = v0 t
      exact hv1_shift t
    have hv3_shift : ∀ t : Fin (6 * r), v3 ⟨t.val + 3, by omega⟩ = v0 t := fun t => by
      change Fin.cases (g3.eval (Sum.elim x v2)) v2 ⟨t.val + 3, by omega⟩ = v0 t
      exact hv2_shift t
    have hv4_shift : ∀ t : Fin (6 * r), v4 ⟨t.val + 4, by omega⟩ = v0 t := fun t => by
      change Fin.cases (g4.eval (Sum.elim x v3)) v3 ⟨t.val + 4, by omega⟩ = v0 t
      exact hv3_shift t
    have hv5_shift : ∀ t : Fin (6 * r), v5 ⟨t.val + 5, by omega⟩ = v0 t := fun t => by
      change Fin.cases (g5.eval (Sum.elim x v4)) v4 ⟨t.val + 5, by omega⟩ = v0 t
      exact hv4_shift t
    have hv6_shift : ∀ t : Fin (6 * r), v6 ⟨t.val + 6, by omega⟩ = v0 t := fun t => by
      change Fin.cases (g6.eval (Sum.elim x v5)) v5 ⟨t.val + 6, by omega⟩ = v0 t
      exact hv5_shift t
    let vc := p.value (fun i => (x i : ℂ))
    have hg1 : v1 0 = a * (Sum.elim (fun i => (x i : ℂ)) vc g.left).re +
        (-b) * (Sum.elim (fun i => (x i : ℂ)) vc g.left).im := by
      change g1.eval (Sum.elim x v0) = _
      exact realProgram_eval_pair x v0 vc ih 0 v0 (fun t => rfl) g.left a (-b)
    have hg2 : v2 0 = c * (Sum.elim (fun i => (x i : ℂ)) vc g.right).re +
        (-d) * (Sum.elim (fun i => (x i : ℂ)) vc g.right).im := by
      change g2.eval (Sum.elim x v1) = _
      exact realProgram_eval_pair x v0 vc ih 1 v1 hv1_shift g.right c (-d)
    have hg3 : v3 0 = (g.eval (Sum.elim (fun i => (x i : ℂ)) vc)).re := by
      change g3.eval (Sum.elim x v2) = _
      have hv2_1 : v2 ⟨1, by omega⟩ = v1 0 := rfl
      have hv2_0 : v2 ⟨0, by omega⟩ = v2 0 := rfl
      simp only [g3, BinaryGate.eval, Sum.elim_inr, one_mul, hv2_1, hv2_0, hg1, hg2]
      simp only [a, b, c, d, Complex.add_re, Complex.mul_re]
      ring
    have hg4 : v4 0 = b * (Sum.elim (fun i => (x i : ℂ)) vc g.left).re +
        a * (Sum.elim (fun i => (x i : ℂ)) vc g.left).im := by
      change g4.eval (Sum.elim x v3) = _
      exact realProgram_eval_pair x v0 vc ih 3 v3 hv3_shift g.left b a
    have hg5 : v5 0 = d * (Sum.elim (fun i => (x i : ℂ)) vc g.right).re +
        c * (Sum.elim (fun i => (x i : ℂ)) vc g.right).im := by
      change g5.eval (Sum.elim x v4) = _
      exact realProgram_eval_pair x v0 vc ih 4 v4 hv4_shift g.right d c
    have hg6 : v6 0 = (g.eval (Sum.elim (fun i => (x i : ℂ)) vc)).im := by
      change g6.eval (Sum.elim x v5) = _
      have hv5_1 : v5 ⟨1, by omega⟩ = v4 0 := rfl
      have hv5_0 : v5 ⟨0, by omega⟩ = v5 0 := rfl
      simp only [g6, BinaryGate.eval, Sum.elim_inr, one_mul, hv5_1, hv5_0, hg4, hg5]
      simp only [a, b, c, d, Complex.add_im, Complex.mul_im]
      ring
    have hv6_3 : v6 ⟨3, by omega⟩ = v3 0 := rfl
    have hv6_0 : v6 ⟨0, by omega⟩ = v6 0 := rfl
    refine Fin.cases ?_ ?_ k
    · constructor
      · change v6 ⟨3, by omega⟩ = (g.eval (Sum.elim (fun i => (x i : ℂ)) vc)).re
        rw [hv6_3]
        exact hg3
      · change v6 ⟨0, by omega⟩ = (g.eval (Sum.elim (fun i => (x i : ℂ)) vc)).im
        rw [hv6_0]
        exact hg6
    · intro k₀
      have hre : (⟨6 * k₀.succ.val + 3, by omega⟩ : Fin (6 * (r + 1))) =
          ⟨(⟨6 * k₀.val + 3, by omega⟩ : Fin (6 * r)).val + 6, by omega⟩ := by
        ext; dsimp; omega
      have him : (⟨6 * k₀.succ.val, by omega⟩ : Fin (6 * (r + 1))) =
          ⟨(⟨6 * k₀.val, by omega⟩ : Fin (6 * r)).val + 6, by omega⟩ := by
        ext; dsimp; omega
      change v6 ⟨6 * k₀.succ.val + 3, by omega⟩ = (p.value (fun i => (x i : ℂ)) k₀).re ∧
        v6 ⟨6 * k₀.succ.val, by omega⟩ = (p.value (fun i => (x i : ℂ)) k₀).im
      rw [hre, him, hv6_shift, hv6_shift]
      exact ih k₀

/-- **Complex-to-Real Binary Linear Circuit Compiler (General Type Version)**:
Given any complex `Circuit ℂ I O s` (`[Fintype O]`), construct a purely real
`Circuit ℝ I (O ⊕ O) s'` computing `(Re (c.matrix x), Im (c.matrix x))` with
`s' ≤ 6 * s + 2 * Fintype.card O` (`6` real gates per complex internal gate, plus at most `2`
real gates per output readout from an internal wire). -/
theorem realCircuit_of_complexCircuit_general {I O : Type*} [Fintype O] {s : ℕ}
    (c : Circuit ℂ I O s) :
    ∃ s' ≤ 6 * s + 2 * Fintype.card O, ∃ c' : Circuit ℝ I (O ⊕ O) s',
      (∀ x : I → ℝ,
        (∀ o : O, c'.eval x (.inl o) = (c.eval (fun i => (x i : ℂ)) o).re) ∧
        (∀ o : O, c'.eval x (.inr o) = (c.eval (fun i => (x i : ℂ)) o).im)) ∧
      c'.matrix = Sum.elim (c.matrix.map Complex.re) (c.matrix.map Complex.im) := by
  classical
  by_cases hne : Nonempty (I ⊕ Fin s)
  · obtain ⟨w₀⟩ := hne
    let m := Fintype.card O
    let eO := Fintype.equivFin O
    let c₁ : Circuit ℝ I (I ⊕ Fin s ⊕ Fin s) (6 * s) :=
      { program := realProgram_of_complexProgram c.program
        output := Sum.elim (fun i => .scaled 1 (.inl i))
          (Sum.elim (fun k => .scaled 1 (.inr ⟨6 * k.val + 3, by omega⟩))
            (fun k => .scaled 1 (.inr ⟨6 * k.val, by omega⟩))) }
    let w₀' : I ⊕ Fin s ⊕ Fin s := match w₀ with
      | .inl i => .inl i
      | .inr k => .inr (.inl k)
    let gates₂ : Fin (2 * m) → BinaryGate ℝ (I ⊕ Fin s ⊕ Fin s) := fun t =>
      let o : Fin m := ⟨t.val / 2, by omega⟩
      match c.output (eO.symm o) with
      | .zero => ⟨w₀', w₀', 0, 0⟩
      | .scaled z (.inl i) =>
        if t.val % 2 = 0 then ⟨Sum.inl i, Sum.inl i, z.im, 0⟩
        else ⟨Sum.inl i, Sum.inl i, z.re, 0⟩
      | .scaled z (.inr k) =>
        if t.val % 2 = 0 then ⟨.inr (.inl k), .inr (.inr k), z.im, z.re⟩
        else ⟨.inr (.inl k), .inr (.inr k), z.re, -z.im⟩
    let c₂ : Circuit ℝ (I ⊕ Fin s ⊕ Fin s) (O ⊕ O) (2 * m) :=
      { program := programOfInputGates gates₂
        output := Sum.elim
          (fun o => .scaled 1 (.inr ⟨2 * (eO o).val + 1, by omega⟩))
          (fun o => .scaled 1 (.inr ⟨2 * (eO o).val, by omega⟩)) }
    let w₁ : I ⊕ Fin (6 * s) := match w₀ with
      | .inl i => .inl i
      | .inr k => .inr ⟨6 * k.val, by omega⟩
    let c' := circuitComp c₂ c₁ w₁
    have heval : ∀ x : I → ℝ,
        (∀ o : O, c'.eval x (.inl o) = (c.eval (fun i => (x i : ℂ)) o).re) ∧
        (∀ o : O, c'.eval x (.inr o) = (c.eval (fun i => (x i : ℂ)) o).im) := by
      intro x
      have hc₁_inl : ∀ i : I, c₁.eval x (.inl i) = x i := fun i => by
        simp [c₁, Circuit.eval, Readout.eval]
      have hc₁_re : ∀ k : Fin s,
          c₁.eval x (.inr (.inl k)) = (c.program.value (fun i => (x i : ℂ)) k).re := fun k => by
        simp only [c₁, Circuit.eval, Sum.elim_inr, Sum.elim_inl, Readout.eval, one_mul]
        exact (realProgram_of_complexProgram_value c.program x k).1
      have hc₁_im : ∀ k : Fin s,
          c₁.eval x (.inr (.inr k)) = (c.program.value (fun i => (x i : ℂ)) k).im := fun k => by
        simp only [c₁, Circuit.eval, Sum.elim_inr, Readout.eval, one_mul]
        exact (realProgram_of_complexProgram_value c.program x k).2
      constructor
      · intro o
        rw [circuitEval_comp]
        change (Readout.scaled (1 : ℝ) (.inr ⟨2 * (eO o).val + 1, by omega⟩)).eval
            (Sum.elim (c₁.eval x) ((programOfInputGates gates₂).value (c₁.eval x))) =
          (c.eval (fun i => (x i : ℂ)) o).re
        simp only [Readout.eval, Sum.elim_inr, one_mul, programValue_ofInputGates]
        have hdiv : (2 * (eO o).val + 1) / 2 = (eO o).val := by omega
        have hmod : (2 * (eO o).val + 1) % 2 ≠ 0 := by omega
        have ho_idx : (⟨(2 * (eO o).val + 1) / 2, by omega⟩ : Fin m) = eO o := Fin.ext hdiv
        dsimp only [gates₂]
        rw [ho_idx, Equiv.symm_apply_apply]
        cases hco : c.output o with
        | zero => simp [Circuit.eval, hco, Readout.eval, BinaryGate.eval]
        | scaled z w =>
          cases w with
          | inl i =>
            dsimp only
            simp only [hmod, ↓reduceIte, BinaryGate.eval]
            rw [hc₁_inl i]
            simp [Circuit.eval, hco, Readout.eval, Complex.mul_re]
          | inr k =>
            dsimp only
            simp only [hmod, ↓reduceIte, BinaryGate.eval]
            rw [hc₁_re k, hc₁_im k]
            simp only [Circuit.eval, hco, Readout.eval, Sum.elim_inr, Complex.mul_re]
            ring
      · intro o
        rw [circuitEval_comp]
        change (Readout.scaled (1 : ℝ) (.inr ⟨2 * (eO o).val, by omega⟩)).eval
            (Sum.elim (c₁.eval x) ((programOfInputGates gates₂).value (c₁.eval x))) =
          (c.eval (fun i => (x i : ℂ)) o).im
        simp only [Readout.eval, Sum.elim_inr, one_mul, programValue_ofInputGates]
        have hdiv : (2 * (eO o).val) / 2 = (eO o).val := by omega
        have hmod : (2 * (eO o).val) % 2 = 0 := by omega
        have ho_idx : (⟨(2 * (eO o).val) / 2, by omega⟩ : Fin m) = eO o := Fin.ext hdiv
        dsimp only [gates₂]
        rw [ho_idx, Equiv.symm_apply_apply]
        cases hco : c.output o with
        | zero => simp [Circuit.eval, hco, Readout.eval, BinaryGate.eval]
        | scaled z w =>
          cases w with
          | inl i =>
            dsimp only
            simp only [hmod, ↓reduceIte, BinaryGate.eval]
            rw [hc₁_inl i]
            simp [Circuit.eval, hco, Readout.eval, Complex.mul_im]
          | inr k =>
            dsimp only
            simp only [hmod, ↓reduceIte, BinaryGate.eval]
            rw [hc₁_re k, hc₁_im k]
            simp only [Circuit.eval, hco, Readout.eval, Sum.elim_inr, Complex.mul_im]
            ring
    refine ⟨6 * s + 2 * m, le_rfl, c', heval, ?_⟩
    ext o' i
    have hsingle : (fun j : I => ((Pi.single (M := fun _ => ℝ) i (1 : ℝ) j : ℝ) : ℂ)) =
        Pi.single i (1 : ℂ) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    cases o' with
    | inl o =>
      change c'.eval (Pi.single i 1) (.inl o) = (c.matrix o i).re
      rw [(heval (Pi.single i 1)).1 o, hsingle]
      rfl
    | inr o =>
      change c'.eval (Pi.single i 1) (.inr o) = (c.matrix o i).im
      rw [(heval (Pi.single i 1)).2 o, hsingle]
      rfl
  · rw [not_nonempty_iff] at hne
    have : IsEmpty I := ⟨fun i => hne.elim (.inl i)⟩
    have hs0 : s = 0 := by
      by_contra hs
      exact hne.elim (.inr ⟨0, Nat.pos_of_ne_zero hs⟩)
    subst hs0
    refine ⟨0, Nat.zero_le _, ⟨.nil, fun _ => .zero⟩, ?_, ?_⟩
    · intro x
      have hout : ∀ o : O, c.output o = .zero := fun o => by
        cases hco : c.output o with
        | zero => rfl
        | scaled _ w => exact hne.elim w
      constructor <;> intro o <;> simp [Circuit.eval, Readout.eval, hout o]
    · ext o i
      exact IsEmpty.elim this i

/-- **Complex-to-Real Binary Linear Circuit Compiler (`Fin n → Fin m`)**:
Given any complex `Circuit ℂ (Fin n) (Fin m) s`, construct a purely real
`Circuit ℝ (Fin n) (Fin m ⊕ Fin m) s'` computing `(Re (c.matrix x), Im (c.matrix x))`
with `s' ≤ 6 * s + 2 * m`. -/
theorem realCircuit_of_complexCircuit {n m s : ℕ} (c : Circuit ℂ (Fin n) (Fin m) s) :
    ∃ s' ≤ 6 * s + 2 * m, ∃ c' : Circuit ℝ (Fin n) (Fin m ⊕ Fin m) s',
      (∀ x : Fin n → ℝ,
        (∀ o : Fin m, c'.eval x (.inl o) = (c.eval (fun i => (x i : ℂ)) o).re) ∧
        (∀ o : Fin m, c'.eval x (.inr o) = (c.eval (fun i => (x i : ℂ)) o).im)) ∧
      c'.matrix = Sum.elim (c.matrix.map Complex.re) (c.matrix.map Complex.im) := by
  simpa using realCircuit_of_complexCircuit_general c

end CircuitInfrastructure

/-! ### Part 2: Exact $n(\log n)^{1/2 + o(1)}$ Purely Real Complexity of the Discrete Hartley Transform -/

section DiscreteHartleyComplexity

/-- `J`-batched block-diagonal copy of an `n × n` matrix `M`. -/
def batchedMatrix {n J : ℕ} {K : Type*} [Zero K] (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n × Fin J) (Fin n × Fin J) K :=
  Matrix.blockDiagonal (fun _ : Fin J => M)

private def singletonBatchEquiv (n : ℕ) : Fin n ≃ Fin n × Fin 1 where
  toFun i := (i, 0)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

private lemma batchedMatrix_fin_one {n : ℕ} {K : Type*} [Zero K] (M : Matrix (Fin n) (Fin n) K) :
    batchedMatrix (J := 1) M = M.reindex (singletonBatchEquiv n) (singletonBatchEquiv n) := by
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  have hb : b₁ = b₂ := Subsingleton.elim b₁ b₂
  simp [batchedMatrix, Matrix.blockDiagonal_apply, hb, singletonBatchEquiv]

private lemma complexity_batched_one {n : ℕ} {K : Type*} [Semiring K]
    (M : Matrix (Fin n) (Fin n) K) :
    complexity (batchedMatrix (J := 1) M) = complexity M := by
  rw [batchedMatrix_fin_one M, complexity_reindex]

private def modNegEquiv (n : ℕ) [NeZero n] : Fin n ≃ Fin n :=
  (ZMod.finEquiv n).toEquiv.trans ((Equiv.neg (ZMod n)).trans (ZMod.finEquiv n).toEquiv.symm)

private lemma zmod_finEquiv_val {n : ℕ} [NeZero n] (j : Fin n) :
    ZMod.val (ZMod.finEquiv n j) = j.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

private lemma complexDFT_eq_re_im_hartley (n : ℕ) :
    (complexDFTMatrix n).map Complex.re + (complexDFTMatrix n).map Complex.im =
      discreteHartleyMatrix n := by
  ext j k
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 j
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [Matrix.add_apply, Matrix.map_apply, complexDFTMatrix, dftMatrix, Matrix.of_apply,
    discreteHartleyMatrix, ← Complex.exp_nat_mul]
  have hexp : (j.val * k.val : ℕ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      ↑(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma batched_complexDFT_eq_re_im_hartley (n J : ℕ) :
    (batchedMatrix (J := J) (complexDFTMatrix n)).map Complex.re +
      (batchedMatrix (J := J) (complexDFTMatrix n)).map Complex.im =
        batchedMatrix (J := J) (discreteHartleyMatrix n) := by
  ext ⟨j₁, b₁⟩ ⟨j₂, b₂⟩
  by_cases hb : b₁ = b₂
  · subst hb
    have h := congr_fun (congr_fun (complexDFT_eq_re_im_hartley n) j₁) j₂
    simpa [batchedMatrix, Matrix.blockDiagonal_apply] using h
  · simp [batchedMatrix, Matrix.blockDiagonal_apply, hb]

private lemma realizableAtMost_add_of_sum_elim {I O : Type*} [Fintype I] [Fintype O]
    {A B : Matrix O I ℝ} {S : ℕ} (h : RealizableAtMost (Sum.elim A B) S) :
    RealizableAtMost (A + B) (S + Fintype.card O) := by
  rcases h with ⟨s, hs, c, hc⟩
  by_cases hneI : Nonempty (I ⊕ Fin s)
  · obtain ⟨w₀⟩ := hneI
    let m := Fintype.card O
    let eO := Fintype.equivFin O
    let gates : Fin m → BinaryGate ℝ (O ⊕ O) := fun k =>
      ⟨.inl (eO.symm k), .inr (eO.symm k), 1, 1⟩
    let cSum : Circuit ℝ (O ⊕ O) O m :=
      { program := programOfInputGates gates
        output o := .scaled 1 (.inr (eO o)) }
    refine ⟨s + m, Nat.add_le_add hs le_rfl, circuitComp cSum c w₀, ?_⟩
    rw [circuitMatrix_eq_iff]
    intro x
    ext o
    rw [circuitEval_comp]
    have hsum : cSum.eval (c.eval x) o = c.eval x (.inl o) + c.eval x (.inr o) := by
      simp [cSum, gates, Circuit.eval, Readout.eval, programValue_ofInputGates, BinaryGate.eval]
    rw [hsum, circuitEval_eq_mulVec c, hc]
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change A o i * x i + B o i * x i = (A o i + B o i) * x i
    ring
  · rw [not_nonempty_iff] at hneI
    have : IsEmpty I := ⟨fun i => hneI.elim (.inl i)⟩
    refine ⟨0, Nat.zero_le _, ⟨.nil, fun _ => .zero⟩, ?_⟩
    ext o i
    exact IsEmpty.elim this i

private lemma dftFourierBlock_batchMatrix {n J : ℕ} (hn : n ≠ 0) :
    have : NeZero n := ⟨hn⟩
    let hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    batchMatrix (fun _ : Fin J => dftFourierBlock hnC (Complex.isPrimitiveRoot_exp n hn)) =
      batchedMatrix (J := J) (complexDFTMatrix n) := by
  have : NeZero n := ⟨hn⟩
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  by_cases hb : b₁ = b₂
  · subst hb
    simp [batchMatrix, batchedMatrix, Matrix.blockDiagonal_apply, dftFourierBlock_matrix,
      complexDFTMatrix]
  · simp [batchMatrix, batchedMatrix, Matrix.blockDiagonal_apply, hb]

/-- **Batched Purely Real Upper Bound for the Discrete Hartley Transform**:
assuming `BatchedFourierComplexityTheorem` over `ℂ`, `J`-batched `discreteHartleyMatrix n`
has purely real binary linear circuit complexity
`≤ C_ε * J * n * (1 + Real.logb 2 n) ^ (1 / 2 + ε)` (breaking Bracewell's `O(n log n)` FHT
barrier over `ℝ`, with no complex roots of unity). -/
theorem batched_dht_real_upper_bound (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
      ∀ {J n : ℕ}, 1 ≤ J → 2 ≤ n →
        (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) ≤
          C * (J * (n : ℝ)) * (1 + Real.logb 2 n) ^ ((1 : ℝ) / 2 + ε) := by
  rcases hBFC with ⟨_, _, _, _, _, _, hEps⟩
  intro ε hε
  obtain ⟨C, hC, hBound⟩ := hEps ε hε
  refine ⟨6 * C + 3, by linarith, fun {J n} hJ hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnNe : NeZero n := ⟨hn0⟩
  let hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let B : Fin J → FourierBlock.{0, 0} ℂ n :=
    fun _ => dftFourierBlock hnC (Complex.isPrimitiveRoot_exp n hn0)
  have hDFT := (hBound ℂ B hJ hn).1.2
  rw [dftFourierBlock_batchMatrix hn0] at hDFT
  let S := complexity (batchedMatrix (J := J) (complexDFTMatrix n))
  have hRealDFT : RealizableAtMost (batchedMatrix (J := J) (complexDFTMatrix n)) S :=
    realizable_complexity _
  rcases hRealDFT with ⟨s, hs, c, hc⟩
  obtain ⟨s', hs', c', _, hc'⟩ := realCircuit_of_complexCircuit_general c
  rw [hc] at hc'
  have hSum : RealizableAtMost
      ((batchedMatrix (J := J) (complexDFTMatrix n)).map Complex.re +
        (batchedMatrix (J := J) (complexDFTMatrix n)).map Complex.im)
      (s' + Fintype.card (Fin n × Fin J)) :=
    realizableAtMost_add_of_sum_elim ⟨s', le_rfl, c', hc'⟩
  rw [batched_complexDFT_eq_re_im_hartley n J] at hSum
  have hCompLe : complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) ≤
      6 * S + 3 * (n * J) := by
    refine (complexity_le_of_realizable hSum).trans ?_
    have hcard : Fintype.card (Fin n × Fin J) = n * J := by simp
    omega
  have hCompReal : (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) ≤
      6 * (S : ℝ) + 3 * ((J : ℝ) * (n : ℝ)) := by
    have hcast : (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) ≤
        ((6 * S + 3 * (n * J) : ℕ) : ℝ) := by exact_mod_cast hCompLe
    push_cast at hcast
    linarith [hcast]
  have hlog_pos : 0 < Real.logb (2 : ℕ) (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.logb_pos (by norm_num) (by linarith)
  have hpow_ge_one : 1 ≤ (1 + Real.logb (2 : ℕ) (n : ℝ)) ^ ((1 : ℝ) / 2 + ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hJn_nn : 0 ≤ (J : ℝ) * (n : ℝ) := by positivity
  have hJn_le : (J : ℝ) * (n : ℝ) ≤
      (J : ℝ) * (n : ℝ) * (1 + Real.logb (2 : ℕ) (n : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
    simpa using mul_le_mul_of_nonneg_left hpow_ge_one hJn_nn
  have hDFT' : (S : ℝ) ≤
      C * ((J : ℝ) * (n : ℝ)) * (1 + Real.logb (2 : ℕ) (n : ℝ)) ^ ((1 : ℝ) / (2 : ℕ) + ε) :=
    hDFT
  calc (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ)
      ≤ 6 * (S : ℝ) + 3 * ((J : ℝ) * (n : ℝ)) := hCompReal
    _ ≤ 6 * (C * ((J : ℝ) * (n : ℝ)) *
          (1 + Real.logb (2 : ℕ) (n : ℝ)) ^ ((1 : ℝ) / 2 + ε)) +
        3 * ((J : ℝ) * (n : ℝ) * (1 + Real.logb (2 : ℕ) (n : ℝ)) ^ ((1 : ℝ) / 2 + ε)) := by
          have hS' : (S : ℝ) ≤ C * ((J : ℝ) * (n : ℝ)) *
              (1 + Real.logb (2 : ℕ) (n : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
            simpa using hDFT'
          linarith
    _ = (6 * C + 3) * ((J : ℝ) * (n : ℝ)) *
          (1 + Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
          norm_num; ring

/-- **Single-Transform Purely Real Upper Bound for `discreteHartleyMatrix n`**:
`complexity (discreteHartleyMatrix n) ≤ C_ε * n * (1 + Real.logb 2 n) ^ (1 / 2 + ε)`. -/
theorem dht_real_upper_bound (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
      ∀ {n : ℕ}, 2 ≤ n →
        (complexity (discreteHartleyMatrix n) : ℝ) ≤
          C * (n : ℝ) * (1 + Real.logb 2 n) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC, hBatched⟩ := batched_dht_real_upper_bound hBFC ε hε
  refine ⟨C, hC, fun {n} hn => ?_⟩
  have h := hBatched (J := 1) (n := n) le_rfl hn
  rw [complexity_batched_one] at h
  simpa using h

/-! #### Exact Complex-from-Hartley Identity & Purely Real Lower Bounds -/

private lemma hartley_to_complexDFT {n : ℕ} (hn : n ≠ 0) :
    have : NeZero n := ⟨hn⟩
    complexDFTMatrix n =
      ((1 + Complex.I) / 2) • (discreteHartleyMatrix n).map Complex.ofRealHom +
      ((1 - Complex.I) / 2) •
        ((discreteHartleyMatrix n).map Complex.ofRealHom).reindex (modNegEquiv n) (Equiv.refl _) := by
  have hnNe : NeZero n := ⟨hn⟩
  ext j k
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let j' : Fin n := (modNegEquiv n).symm j
  have hj'_val : ((j'.val : ℤ) * (k.val : ℤ) + (j.val : ℤ) * (k.val : ℤ)) % (n : ℤ) = 0 := by
    have hfin : ∀ x : Fin n, (x.val : ZMod n) = ZMod.finEquiv n x := fun x => by
      rw [← zmod_finEquiv_val x, ZMod.natCast_zmod_val]
    have hj_mod : (j'.val : ZMod n) = -(j.val : ZMod n) := by
      have hsymm : (ZMod.finEquiv n) j' = -((ZMod.finEquiv n) j) := by
        simp [j', modNegEquiv, Equiv.neg]
      rw [hfin j', hfin j]
      exact hsymm
    have h0 : ((j'.val : ZMod n) * (k.val : ZMod n) + (j.val : ZMod n) * (k.val : ZMod n)) = 0 := by
      rw [hj_mod]; ring
    have hcast : (((j'.val : ℤ) * (k.val : ℤ) + (j.val : ℤ) * (k.val : ℤ) : ℤ) : ZMod n) = 0 := by
      simpa using h0
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero] at hcast
  obtain ⟨m, hm⟩ := Int.dvd_iff_emod_eq_zero.mpr hj'_val
  have hθ : 2 * Real.pi * (j'.val : ℝ) * (k.val : ℝ) / (n : ℝ) =
      -(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) + (m : ℝ) * (2 * Real.pi) := by
    have hmR : (j'.val : ℝ) * (k.val : ℝ) + (j.val : ℝ) * (k.val : ℝ) = (n : ℝ) * (m : ℝ) := by
      exact_mod_cast hm
    field_simp [hnR]
    linarith [hmR]
  have hcos : Real.cos (2 * Real.pi * (j'.val : ℝ) * (k.val : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) := by
    rw [hθ, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hsin : Real.sin (2 * Real.pi * (j'.val : ℝ) * (k.val : ℝ) / (n : ℝ)) =
      -Real.sin (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) := by
    rw [hθ, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  simp only [complexDFTMatrix, dftMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.reindex_apply, Equiv.refl_symm, Matrix.map_apply,
    discreteHartleyMatrix, Complex.ofRealHom_eq_coe]
  change (Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))) ^ (j.val * k.val) =
    (1 + Complex.I) / 2 *
      ↑(Real.cos (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ))) +
    (1 - Complex.I) / 2 *
      ↑(Real.cos (2 * Real.pi * (j'.val : ℝ) * (k.val : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (j'.val : ℝ) * (k.val : ℝ) / (n : ℝ)))
  rw [hcos, hsin, ← Complex.exp_nat_mul]
  have hexp : (j.val * k.val : ℕ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      ↑(2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (n : ℝ)) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma batched_hartley_to_complexDFT {n J : ℕ} (hn : n ≠ 0) :
    have : NeZero n := ⟨hn⟩
    batchedMatrix (J := J) (complexDFTMatrix n) =
      ((1 + Complex.I) / 2) • (batchedMatrix (J := J) (discreteHartleyMatrix n)).map Complex.ofRealHom +
      ((1 - Complex.I) / 2) •
        ((batchedMatrix (J := J) (discreteHartleyMatrix n)).map Complex.ofRealHom).reindex
          (Equiv.prodCongr (modNegEquiv n) (Equiv.refl (Fin J))) (Equiv.refl _) := by
  have hnNe : NeZero n := ⟨hn⟩
  ext ⟨j₁, b₁⟩ ⟨j₂, b₂⟩
  by_cases hb : b₁ = b₂
  · subst hb
    have h := congr_fun (congr_fun (hartley_to_complexDFT hn) j₁) j₂
    simpa [batchedMatrix, Matrix.blockDiagonal_apply] using h
  · simp [batchedMatrix, Matrix.blockDiagonal_apply, hb]

private lemma complexity_batched_dft_le_hartley {n J : ℕ} (hn : n ≠ 0) (hJ : 1 ≤ J) :
    complexity (batchedMatrix (J := J) (complexDFTMatrix n)) ≤
      complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) + J * n := by
  have hnNe : NeZero n := ⟨hn⟩
  have hReal : RealizableAtMost (batchedMatrix (J := J) (discreteHartleyMatrix n))
      (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n))) :=
    realizable_complexity _
  rcases hReal with ⟨s, hs, c, hc⟩
  let cℂ := complexCircuit_of_realCircuit c
  have hne : Nonempty ((Fin n × Fin J) ⊕ Fin s) :=
    ⟨.inl (⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, hJ⟩)⟩
  obtain ⟨w₀⟩ := hne
  let e := Fintype.equivFin (Fin n × Fin J)
  let gates : Fin (J * n) → BinaryGate ℂ (Fin n × Fin J) := fun t =>
    let o := e.symm ⟨t.val, by simpa [mul_comm] using t.isLt⟩
    ⟨o, ((modNegEquiv n).symm o.1, o.2), (1 + Complex.I) / 2, (1 - Complex.I) / 2⟩
  let cPost : Circuit ℂ (Fin n × Fin J) (Fin n × Fin J) (J * n) :=
    { program := programOfInputGates gates
      output o := .scaled 1 (.inr ⟨(e o).val, by simpa [mul_comm] using (e o).isLt⟩) }
  refine complexity_le_of_realizable ⟨s + J * n, Nat.add_le_add hs le_rfl, circuitComp cPost cℂ w₀, ?_⟩
  rw [circuitMatrix_eq_iff]
  intro z
  ext ⟨j, b⟩
  rw [circuitEval_comp]
  have hcPost : cPost.eval (cℂ.eval z) (j, b) =
      ((1 + Complex.I) / 2) * cℂ.eval z (j, b) +
        ((1 - Complex.I) / 2) * cℂ.eval z ((modNegEquiv n).symm j, b) := by
    simp only [cPost, Circuit.eval, Readout.eval, Sum.elim_inr, one_mul, programValue_ofInputGates]
    dsimp only [gates]
    have hfin : (⟨(e (j, b)).val, (e (j, b)).isLt⟩ : Fin (Fintype.card (Fin n × Fin J))) = e (j, b) :=
      Fin.ext rfl
    rw [hfin, Equiv.symm_apply_apply]
    rfl
  rw [hcPost, circuitEval_eq_mulVec cℂ, complexCircuit_of_realCircuit_matrix, hc]
  rw [batched_hartley_to_complexDFT hn]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
    Equiv.refl_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, Matrix.submatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  ring

private lemma batched_dht_ge_batch {J n : ℕ} (hn : 2 ≤ n) :
    J ≤ complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) := by
  classical
  rcases realizable_complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) with
    ⟨s, hs, c, hc⟩
  refine le_trans ?_ hs
  have hwire : ∀ b : Fin J, ∃ w : Fin s, ∃ a : ℝ,
      c.output (⟨0, by omega⟩, b) = .scaled a (.inr w) ∧ a ≠ 0 := by
    intro b
    have h00 : c.matrix (⟨0, by omega⟩, b) (⟨0, by omega⟩, b) = 1 := by
      rw [hc]
      simp [batchedMatrix, Matrix.blockDiagonal_apply, discreteHartleyMatrix]
    have h01 : c.matrix (⟨0, by omega⟩, b) (⟨1, by omega⟩, b) = 1 := by
      rw [hc]
      simp [batchedMatrix, Matrix.blockDiagonal_apply, discreteHartleyMatrix]
    cases hco : c.output (⟨0, by omega⟩, b) with
    | zero =>
      exfalso
      have : c.matrix (⟨0, by omega⟩, b) (⟨0, by omega⟩, b) = 0 := by
        simp [Circuit.matrix, Circuit.eval, hco, Readout.eval]
      linarith
    | scaled a w =>
      cases w with
      | inl i =>
        exfalso
        by_cases hi : i = (⟨0, by omega⟩, b)
        · subst hi
          have : c.matrix (⟨0, by omega⟩, b) (⟨1, by omega⟩, b) = 0 := by
            rw [circuitMatrix_apply_ite]
            simp [Circuit.eval, hco, Readout.eval]
          linarith
        · have : c.matrix (⟨0, by omega⟩, b) (⟨0, by omega⟩, b) = 0 := by
            rw [circuitMatrix_apply_ite]
            simp [Circuit.eval, hco, Readout.eval, hi]
          linarith
      | inr w =>
        refine ⟨w, a, rfl, ?_⟩
        intro ha0
        subst ha0
        have : c.matrix (⟨0, by omega⟩, b) (⟨0, by omega⟩, b) = 0 := by
          simp [Circuit.matrix, Circuit.eval, hco, Readout.eval]
        linarith
  choose wire coeff hwire_eq hcoeff_ne using hwire
  have hinj : Function.Injective wire := by
    intro b₁ b₂ hweq
    by_contra hbne
    have h1 : c.matrix (⟨0, by omega⟩, b₁) (⟨0, by omega⟩, b₁) = 1 := by
      rw [hc]
      simp [batchedMatrix, Matrix.blockDiagonal_apply, discreteHartleyMatrix]
    have h2 : c.matrix (⟨0, by omega⟩, b₂) (⟨0, by omega⟩, b₁) = 0 := by
      rw [hc]
      simp [batchedMatrix, Matrix.blockDiagonal_apply, Ne.symm hbne]
    rw [circuitMatrix_apply_ite] at h1 h2
    have hval1 : coeff b₁ *
        c.program.value (fun j => if j = (⟨0, by omega⟩, b₁) then 1 else 0) (wire b₁) = 1 := by
      simpa [Circuit.eval, hwire_eq b₁, Readout.eval] using h1
    have hval2 : coeff b₂ *
        c.program.value (fun j => if j = (⟨0, by omega⟩, b₁) then 1 else 0) (wire b₂) = 0 := by
      simpa [Circuit.eval, hwire_eq b₂, Readout.eval] using h2
    rw [← hweq] at hval2
    rcases mul_eq_zero.mp hval2 with hc2 | hv0
    · exact hcoeff_ne b₂ hc2
    · rw [hv0, mul_zero] at hval1
      norm_num at hval1
  simpa using Fintype.card_le_of_injective wire hinj

/-- **Additive Purely Real Lower Bound for Batched DHT**:
`c * J * n * √(log₂ n) ≤ complexity (batchedMatrix (discreteHartleyMatrix n)) + J * n`. -/
theorem batched_dht_real_lower_bound_additive (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c > (0 : ℝ), ∀ {J n : ℕ}, 1 ≤ J → 2 ≤ n →
      c * (J * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤
        (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) + J * (n : ℝ) := by
  rcases hBFC with ⟨c, _, _, hc, _, _, hEps⟩
  obtain ⟨_, _, hBound⟩ := hEps 1 zero_lt_one
  refine ⟨c, hc, fun {J n} hJ hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hnNe : NeZero n := ⟨hn0⟩
  let hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let B : Fin J → FourierBlock.{0, 0} ℂ n :=
    fun _ => dftFourierBlock hnC (Complex.isPrimitiveRoot_exp n hn0)
  have hDFT := (hBound ℂ B hJ hn).1.1
  rw [dftFourierBlock_batchMatrix hn0] at hDFT
  have hle : (complexity (batchedMatrix (J := J) (complexDFTMatrix n)) : ℝ) ≤
      (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) + (J : ℝ) * (n : ℝ) := by
    have h := complexity_batched_dft_le_hartley hn0 hJ
    have hcast : (complexity (batchedMatrix (J := J) (complexDFTMatrix n)) : ℝ) ≤
        ((complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) + J * n : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast
    exact hcast
  exact le_trans hDFT hle

/-- **Universal Multiplicative Purely Real Lower Bound for Batched DHT**:
`c' * J * n * √(log₂ n) ≤ complexity (batchedMatrix (discreteHartleyMatrix n))` for **all**
`J ≥ 1` and `n ≥ 2`. -/
theorem batched_dht_real_lower_bound (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c > (0 : ℝ), ∀ {J n : ℕ}, 1 ≤ J → 2 ≤ n →
      c * (J * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤
        (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) := by
  obtain ⟨c₀, hc₀, hAdd⟩ := batched_dht_real_lower_bound_additive hBFC
  let k₀ : ℕ := Nat.ceil ((2 / c₀) ^ 2) + 1
  let n₀ : ℕ := 2 ^ k₀
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
  let c' : ℝ := min (c₀ / 2) (1 / ((n₀ : ℝ) * Real.sqrt (k₀ : ℝ)))
  have hc'_pos : 0 < c' := lt_min (by positivity) (by positivity)
  refine ⟨c', hc'_pos, fun {J n} hJ hn => ?_⟩
  by_cases hbig : n₀ ≤ n
  · have hlog : (2 / c₀) ^ 2 ≤ Real.logb 2 (n : ℝ) := by
      have hk0 : (2 / c₀) ^ 2 ≤ (k₀ : ℝ) := by
        have hceil := Nat.le_ceil ((2 / c₀) ^ 2)
        have : (Nat.ceil ((2 / c₀) ^ 2) : ℝ) ≤ (k₀ : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((2 / c₀) ^ 2) ≤ k₀)
        linarith
      have hpow : (2 : ℝ) ^ k₀ ≤ (n : ℝ) := by exact_mod_cast hbig
      have hlog_pow : Real.logb 2 ((2 : ℝ) ^ k₀) = (k₀ : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      have hmono : Real.logb 2 ((2 : ℝ) ^ k₀) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
      linarith
    have hsqrt : 2 / c₀ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
      have h1 : 0 ≤ 2 / c₀ := by positivity
      calc 2 / c₀ = Real.sqrt ((2 / c₀) ^ 2) := (Real.sqrt_sq h1).symm
        _ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt hlog
    have hJn_le : (J : ℝ) * (n : ℝ) ≤
        (c₀ / 2) * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) := by
      have h1 : 1 ≤ (c₀ / 2) * Real.sqrt (Real.logb 2 (n : ℝ)) := by
        calc 1 = (c₀ / 2) * (2 / c₀) := by field_simp [hc₀.ne']
          _ ≤ (c₀ / 2) * Real.sqrt (Real.logb 2 (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
      have hJn_nn : 0 ≤ (J : ℝ) * (n : ℝ) := by positivity
      calc (J : ℝ) * (n : ℝ)
          = ((J : ℝ) * (n : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((J : ℝ) * (n : ℝ)) * ((c₀ / 2) * Real.sqrt (Real.logb 2 (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hJn_nn
        _ = (c₀ / 2) * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) := by ring
    have hAdd' := hAdd hJ hn
    have hhalf : (c₀ / 2) * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) ≤
        (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) := by
      linarith
    have hc'le : c' ≤ c₀ / 2 := min_le_left _ _
    have hnn : 0 ≤ ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) := by positivity
    calc c' * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))
        = c' * (((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))) := by ring
      _ ≤ (c₀ / 2) * (((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hc'le hnn
      _ = (c₀ / 2) * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) := by ring
      _ ≤ (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) := hhalf
  · have hlt : n < n₀ := by omega
    have hn_le : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hlt.le
    have hlog_le : Real.logb 2 (n : ℝ) ≤ (k₀ : ℝ) := by
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast hlt.le
      have hlog_pow : Real.logb 2 ((2 : ℝ) ^ k₀) = (k₀ : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← hlog_pow]
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < n)) hpow
    have hsqrt_le : Real.sqrt (Real.logb 2 (n : ℝ)) ≤ Real.sqrt (k₀ : ℝ) :=
      Real.sqrt_le_sqrt hlog_le
    have hc'le : c' ≤ 1 / ((n₀ : ℝ) * Real.sqrt (k₀ : ℝ)) := min_le_right _ _
    have hJ_le : (J : ℝ) ≤ (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) := by
      exact_mod_cast batched_dht_ge_batch (J := J) hn
    have hsqrt_k_pos : 0 < Real.sqrt (k₀ : ℝ) := Real.sqrt_pos.mpr hk₀_pos
    have hnn1 : 0 ≤ ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ)) := by positivity
    calc c' * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))
        = c' * (((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))) := by ring
      _ ≤ (1 / ((n₀ : ℝ) * Real.sqrt (k₀ : ℝ))) *
            (((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hc'le hnn1
      _ = ((J : ℝ) / ((n₀ : ℝ) * Real.sqrt (k₀ : ℝ))) *
            ((n : ℝ) * Real.sqrt (Real.logb 2 (n : ℝ))) := by ring
      _ ≤ ((J : ℝ) / ((n₀ : ℝ) * Real.sqrt (k₀ : ℝ))) *
            ((n₀ : ℝ) * Real.sqrt (k₀ : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hn_le hsqrt_le (Real.sqrt_nonneg _) hn₀_pos.le
      _ = (J : ℝ) := by field_simp [hn₀_pos.ne', hsqrt_k_pos.ne']
      _ ≤ (complexity (batchedMatrix (J := J) (discreteHartleyMatrix n)) : ℝ) := hJ_le

/-- **Single-Transform Purely Real Lower Bound for `discreteHartleyMatrix n`**:
`c * n * √(log₂ n) ≤ complexity (discreteHartleyMatrix n)` for all `n ≥ 2`. -/
theorem dht_real_lower_bound (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      c * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤ (complexity (discreteHartleyMatrix n) : ℝ) := by
  obtain ⟨c, hc, hBatched⟩ := batched_dht_real_lower_bound hBFC
  refine ⟨c, hc, fun {n} hn => ?_⟩
  have h := hBatched (J := 1) (n := n) le_rfl hn
  rw [complexity_batched_one] at h
  simpa using h

end DiscreteHartleyComplexity

/-! ### Part 3: Exact $N(\log N)^{1/2 + o(1)}$ Complexity of the Walsh–Hadamard Transform -/

section WalshHadamardComplexity

private lemma walshHadamardFourierBlock_batchMatrix {k J : ℕ} (hk : 1 ≤ k) {K : Type v} [Field K]
    (h2 : (2 : K) ≠ 0) :
    batchMatrix (fun _ : Fin J => walshHadamardFourierBlock hk h2) =
      batchedMatrix (J := J) (walshHadamardMatrix k K) := by
  ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
  by_cases hb : b₁ = b₂
  · subst hb
    simp [batchMatrix, batchedMatrix, Matrix.blockDiagonal_apply, walshHadamardFourierBlock_matrix]
  · simp [batchMatrix, batchedMatrix, Matrix.blockDiagonal_apply, hb]

private lemma logb_two_pow (k : ℕ) :
    Real.logb (2 : ℕ) ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **Batched Lower Bound for Walsh–Hadamard Over Any Field of Characteristic `≠ 2`**:
`c * J * 2^k * √k ≤ complexity (batchedMatrix (walshHadamardMatrix k K))`. -/
theorem batched_walshHadamard_lower_bound (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ c > (0 : ℝ), ∀ {J k : ℕ} (K : Type v) [Field K], 1 ≤ J → 1 ≤ k → (2 : K) ≠ 0 →
      c * (J * (2 ^ k : ℕ)) * Real.sqrt (k : ℝ) ≤
        (complexity (batchedMatrix (J := J) (walshHadamardMatrix k K)) : ℝ) := by
  rcases hBFC with ⟨c, _, _, hc, _, _, hEps⟩
  obtain ⟨_, _, hBound⟩ := hEps 1 zero_lt_one
  refine ⟨c, hc, fun {J k} K _ hJ hk h2 => ?_⟩
  have hn : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  let B : Fin J → FourierBlock.{0, v} K (2 ^ k) :=
    fun _ => walshHadamardFourierBlock hk h2
  have hWH := (hBound K B hJ hn).1.1
  rw [walshHadamardFourierBlock_batchMatrix hk h2, logb_two_pow] at hWH
  exact hWH

/-- **Batched Upper Bound for Walsh–Hadamard Over Any Field of Characteristic `≠ 2`**
(breaking the textbook `N log₂ N` FWHT barrier over `ℚ`, `ℝ`, etc.):
`complexity (batchedMatrix (walshHadamardMatrix k K)) ≤ C_ε * J * 2^k * (1 + k)^(1/2 + ε)`. -/
theorem batched_walshHadamard_upper_bound (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
      ∀ {J k : ℕ} (K : Type v) [Field K], 1 ≤ J → 1 ≤ k → (2 : K) ≠ 0 →
        (complexity (batchedMatrix (J := J) (walshHadamardMatrix k K)) : ℝ) ≤
          C * (J * (2 ^ k : ℕ)) * (1 + (k : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
  rcases hBFC with ⟨_, _, _, _, _, _, hEps⟩
  intro ε hε
  obtain ⟨C, hC, hBound⟩ := hEps ε hε
  refine ⟨C, hC, fun {J k} K _ hJ hk h2 => ?_⟩
  have hn : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  let B : Fin J → FourierBlock.{0, v} K (2 ^ k) :=
    fun _ => walshHadamardFourierBlock hk h2
  have hWH := (hBound K B hJ hn).1.2
  rw [walshHadamardFourierBlock_batchMatrix hk h2, logb_two_pow] at hWH
  simpa using hWH

/-- **Single-Transform Lower Bound for Walsh–Hadamard Over Any Field of Characteristic `≠ 2`**. -/
theorem walshHadamard_lower_bound (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∃ c > (0 : ℝ), ∀ {k : ℕ} (K : Type v) [Field K], 1 ≤ k → (2 : K) ≠ 0 →
      c * (2 ^ k : ℕ) * Real.sqrt (k : ℝ) ≤
        (complexity (walshHadamardMatrix k K) : ℝ) := by
  obtain ⟨c, hc, hBatched⟩ := batched_walshHadamard_lower_bound hBFC
  refine ⟨c, hc, fun {k} K _ hk h2 => ?_⟩
  have h := hBatched (J := 1) (k := k) K le_rfl hk h2
  rw [complexity_batched_one] at h
  simpa using h

/-- **Single-Transform Upper Bound for Walsh–Hadamard Over Any Field of Characteristic `≠ 2`**. -/
theorem walshHadamard_upper_bound (hBFC : BatchedFourierComplexityTheorem.{0, v}) :
    ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
      ∀ {k : ℕ} (K : Type v) [Field K], 1 ≤ k → (2 : K) ≠ 0 →
        (complexity (walshHadamardMatrix k K) : ℝ) ≤
          C * (2 ^ k : ℕ) * (1 + (k : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC, hBatched⟩ := batched_walshHadamard_upper_bound hBFC ε hε
  refine ⟨C, hC, fun {k} K _ hk h2 => ?_⟩
  have h := hBatched (J := 1) (k := k) K le_rfl hk h2
  rw [complexity_batched_one] at h
  simpa using h

/-- **Exact `N(log N)^{1/2 + o(1)}` Complexity of the Walsh–Hadamard Transform Over `ℚ`**:
both batched and single-transform upper and lower bounds hold with purely rational arithmetic. -/
theorem walshHadamard_exact_rat (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    (∃ c > (0 : ℝ), ∀ {J k : ℕ}, 1 ≤ J → 1 ≤ k →
      c * (J * (2 ^ k : ℕ)) * Real.sqrt (k : ℝ) ≤
        (complexity (batchedMatrix (J := J) (walshHadamardMatrix k ℚ)) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ {J k : ℕ}, 1 ≤ J → 1 ≤ k →
      (complexity (batchedMatrix (J := J) (walshHadamardMatrix k ℚ)) : ℝ) ≤
        C * (J * (2 ^ k : ℕ)) * (1 + (k : ℝ)) ^ ((1 : ℝ) / 2 + ε)) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hL⟩ := batched_walshHadamard_lower_bound hBFC
    exact ⟨c, hc, fun hJ hk => hL ℚ hJ hk h2⟩
  · intro ε hε
    obtain ⟨C, hC, hU⟩ := batched_walshHadamard_upper_bound hBFC ε hε
    exact ⟨C, hC, fun hJ hk => hU ℚ hJ hk h2⟩

/-- **Exact `N(log N)^{1/2 + o(1)}` Complexity of the Walsh–Hadamard Transform Over `ℝ`**:
both batched and single-transform upper and lower bounds hold with purely real arithmetic. -/
theorem walshHadamard_exact_real (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    (∃ c > (0 : ℝ), ∀ {J k : ℕ}, 1 ≤ J → 1 ≤ k →
      c * (J * (2 ^ k : ℕ)) * Real.sqrt (k : ℝ) ≤
        (complexity (batchedMatrix (J := J) (walshHadamardMatrix k ℝ)) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ {J k : ℕ}, 1 ≤ J → 1 ≤ k →
      (complexity (batchedMatrix (J := J) (walshHadamardMatrix k ℝ)) : ℝ) ≤
        C * (J * (2 ^ k : ℕ)) * (1 + (k : ℝ)) ^ ((1 : ℝ) / 2 + ε)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hL⟩ := batched_walshHadamard_lower_bound hBFC
    exact ⟨c, hc, fun hJ hk => hL ℝ hJ hk h2⟩
  · intro ε hε
    obtain ⟨C, hC, hU⟩ := batched_walshHadamard_upper_bound hBFC ε hε
    exact ⟨C, hC, fun hJ hk => hU ℝ hJ hk h2⟩

end WalshHadamardComplexity

end

end TensorConsequences.RealHartleyAndHadamardComplexity
