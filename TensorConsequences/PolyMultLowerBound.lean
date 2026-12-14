module

public import Mathlib
public import TensorConsequences.MatrixRigidity

@[expose] public section

/-!
# $\Omega(J n \sqrt{\log n})$ Lower Bound for Independent Polynomial Products and Cyclic Convolutions

Assuming OpenAI's `BatchedFourierComplexityTheorem` (`TensorConsequences.MatrixRigidity`), this
module formalizes the unconditional $\Omega(J n \sqrt{\log_2 n})$ lower bound for computing
$J \ge 1$ independent degree-$< n$ polynomial products (`batchedPolyMul J n`) and $J \ge 1$
independent length-$n$ cyclic convolutions (`batchedCyclicConv J n`) by bilinear arithmetic circuits
over `ℂ` (including the single-instance case $J = 1$).

## Main Constructions and Results

1. **Linear Circuit Combinators (`OAI.Circuit`)**:
   - `circuit_eval_eq_mulVec`: every `OAI.Circuit` computes `Matrix.mulVec p.matrix x`.
   - `scaleCircuit` / `realizableAtMost_diagonal`: pre- and post-multiplying by diagonals costs `0`
     extra `BinaryGate`s.
   - `reindexCircuit` / `realizableAtMost_reindex`: coordinate permutations cost `0` extra gates.
   - `addOutputsCircuit`: appending `t` `BinaryGate`s computes `t` pairwise linear combinations of
     existing outputs.
2. **Bilinear Arithmetic Circuits (`BilinearCircuit`) & Fixed-Left Specialization**:
   - `BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃` models a bilinear circuit with `s₁` left-linear gates,
     `s₂` right-linear gates, `m` bilinear multiplication gates, and `s₃` output-linear gates
     (`size = s₁ + s₂ + m + s₃`).
   - `BilinearCircuit.specializeLeft`: fixing the left input `a : I₁ → K` turns any
     `BilinearCircuit` of size `s₁ + s₂ + m + s₃` into an `OAI.Circuit K I₂ O (s₂ + s₃)`.
   - `BilinearCircuit.specializeLeft_matrix_factor`: the specialized matrix factors through `Fin m`.
3. **Bluestein's Chirp Reduction**:
   - `bluestein_cyclic_factorization`: for every `n ≥ 1` (both even and odd),
     `complexDFTMatrix n = diag(d) * cyclicConvMatrix n (bluesteinKernel n) * diag(d)`.
   - Specializing `batchedCyclicConv J n` to `bluesteinKernel n` realizes `batchMatrix` of `J` copies
     of `complexDFTMatrix n` in `≤ C.size` `BinaryGate`s.
   - Folding `polyMul n` into `cyclicConv n` via `J * n` additions realizes the same batched DFT
     in `≤ C.size + J * n` `BinaryGate`s, while identity extraction yields `J * n ≤ m ≤ C.size`.
4. **Lower Bounds**:
   - `batched_cyclicConv_lower_bound`, `single_cyclicConv_lower_bound`
   - `batched_polyMul_lower_bound`, `single_polyMul_lower_bound`
-/

namespace TensorConsequences.PolyMultLowerBound

open TensorConsequences.MatrixRigidity
open TensorConsequences.MatrixRigidity.OAI.LinearAlgebra.FiniteFourier

/-! ## 1. Linear Circuit Combinators (`OAI.Circuit`) -/

section LinearCircuitHelpers

section Linearity

variable {K I O : Type*} [CommSemiring K]

private lemma binaryGate_eval_zero {W : Type*} (g : BinaryGate K W) :
    g.eval (0 : W → K) = 0 := by
  simp [BinaryGate.eval]

private lemma binaryGate_eval_add {W : Type*} (g : BinaryGate K W) (u v : W → K) :
    g.eval (u + v) = g.eval u + g.eval v := by
  simp only [BinaryGate.eval, Pi.add_apply]
  ring

private lemma binaryGate_eval_smul {W : Type*} (g : BinaryGate K W) (c : K) (u : W → K) :
    g.eval (c • u) = c * g.eval u := by
  simp only [BinaryGate.eval, Pi.smul_apply, smul_eq_mul]
  ring

private lemma readout_eval_zero {W : Type*} (z : Readout K W) :
    z.eval (0 : W → K) = 0 := by
  cases z <;> simp [Readout.eval]

private lemma readout_eval_add {W : Type*} (z : Readout K W) (u v : W → K) :
    z.eval (u + v) = z.eval u + z.eval v := by
  cases z with
  | zero => simp [Readout.eval]
  | scaled a w => simp [Readout.eval, mul_add]

private lemma readout_eval_smul {W : Type*} (z : Readout K W) (c : K) (u : W → K) :
    z.eval (c • u) = c * z.eval u := by
  cases z with
  | zero => simp [Readout.eval]
  | scaled a w => simp [Readout.eval]; ring

private lemma sum_elim_add {A B : Type*} (a₁ a₂ : A → K) (b₁ b₂ : B → K) :
    Sum.elim (a₁ + a₂) (b₁ + b₂) = Sum.elim a₁ b₁ + Sum.elim a₂ b₂ := by
  ext x; cases x <;> rfl

private lemma sum_elim_smul {A B : Type*} (c : K) (a : A → K) (b : B → K) :
    Sum.elim (c • a) (c • b) = c • Sum.elim a b := by
  ext x; cases x <;> rfl

lemma program_value_zero :
    ∀ {r : ℕ} (p : Program K I r), p.value (0 : I → K) = 0
  | _, .nil => by ext j; exact j.elim0
  | _, .step p g => by
    ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Program.value, program_value_zero p, binaryGate_eval_zero]
    · simp [Program.value, program_value_zero p]

lemma program_value_add :
    ∀ {r : ℕ} (p : Program K I r) (x y : I → K),
      p.value (x + y) = p.value x + p.value y
  | _, .nil, _, _ => by ext j; exact j.elim0
  | _, .step p g, x, y => by
    ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Program.value, program_value_add p x y, sum_elim_add, binaryGate_eval_add]
    · simp [Program.value, program_value_add p x y]

lemma program_value_smul :
    ∀ {r : ℕ} (p : Program K I r) (c : K) (x : I → K),
      p.value (c • x) = c • p.value x
  | _, .nil, _, _ => by ext j; exact j.elim0
  | _, .step p g, c, x => by
    ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Program.value, program_value_smul p c x, sum_elim_smul, binaryGate_eval_smul]
    · simp [Program.value, program_value_smul p c x]

lemma circuit_eval_zero {s : ℕ} (p : Circuit K I O s) (o : O) :
    p.eval 0 o = 0 := by
  simp [Circuit.eval, program_value_zero, readout_eval_zero]

lemma circuit_eval_add {s : ℕ} (p : Circuit K I O s) (x y : I → K) (o : O) :
    p.eval (x + y) o = p.eval x o + p.eval y o := by
  simp [Circuit.eval, program_value_add, sum_elim_add, readout_eval_add]

lemma circuit_eval_smul {s : ℕ} (p : Circuit K I O s) (c : K) (x : I → K) (o : O) :
    p.eval (c • x) o = c * p.eval x o := by
  simp [Circuit.eval, program_value_smul, sum_elim_smul, readout_eval_smul]

/-- Every `OAI.Circuit` evaluates as matrix-vector multiplication by `p.matrix`. -/
lemma circuit_eval_eq_mulVec [Fintype I] {s : ℕ}
    (p : Circuit K I O s) (x : I → K) (o : O) :
    p.eval x o = Matrix.mulVec p.matrix x o := by
  classical
  let L : (I → K) →ₗ[K] (O → K) :=
    { toFun := p.eval
      map_add' := fun u v => funext (circuit_eval_add p u v)
      map_smul' := fun c u => funext (circuit_eval_smul p c u) }
  have hx : x = ∑ i : I, x i • Pi.single (M := fun _ => K) i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hLx : L x o = ∑ i : I, x i * L (Pi.single (M := fun _ => K) i 1) o := by
    conv_lhs => rw [hx, map_sum]
    simp [Finset.sum_apply, smul_eq_mul]
  change L x o = ∑ i : I, p.matrix o i * x i
  rw [hLx]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i * p.eval (Pi.single (M := fun _ => K) i 1) o =
    p.eval (Pi.single (M := fun _ => K) i 1) o * x i
  exact mul_comm _ _

end Linearity

section Transformations

variable {K I O : Type*} [CommSemiring K]

def scaleGate (d₂ : I → K) {r : ℕ} (g : BinaryGate K (I ⊕ Fin r)) :
    BinaryGate K (I ⊕ Fin r) where
  left := g.left
  right := g.right
  leftCoeff := match g.left with | .inl i => g.leftCoeff * d₂ i | .inr _ => g.leftCoeff
  rightCoeff := match g.right with | .inl i => g.rightCoeff * d₂ i | .inr _ => g.rightCoeff

def scaleProgram (d₂ : I → K) : {r : ℕ} → Program K I r → Program K I r
  | _, .nil => .nil
  | _, .step p g => .step (scaleProgram d₂ p) (scaleGate d₂ g)

lemma scaleProgram_value (d₂ : I → K) :
    ∀ {r : ℕ} (p : Program K I r) (x : I → K),
      (scaleProgram d₂ p).value x = p.value (fun i => d₂ i * x i)
  | _, .nil, _ => by ext j; exact j.elim0
  | _, .step p g, x => by
    ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Program.value, scaleProgram, Fin.cases_zero, BinaryGate.eval, scaleGate]
      rw [scaleProgram_value d₂ p x]
      have hL : (match g.left with | .inl i => g.leftCoeff * d₂ i | .inr _ => g.leftCoeff) *
          Sum.elim x (p.value fun i => d₂ i * x i) g.left =
          g.leftCoeff * Sum.elim (fun i => d₂ i * x i) (p.value fun i => d₂ i * x i) g.left := by
        cases g.left <;> simp [mul_assoc]
      have hR : (match g.right with | .inl i => g.rightCoeff * d₂ i | .inr _ => g.rightCoeff) *
          Sum.elim x (p.value fun i => d₂ i * x i) g.right =
          g.rightCoeff * Sum.elim (fun i => d₂ i * x i) (p.value fun i => d₂ i * x i) g.right := by
        cases g.right <;> simp [mul_assoc]
      rw [hL, hR]
    · simp only [Program.value, scaleProgram, Fin.cases_succ]
      exact congr_fun (scaleProgram_value d₂ p x) j'

def scaleReadout (c : K) (d₂ : I → K) {r : ℕ} (z : Readout K (I ⊕ Fin r)) :
    Readout K (I ⊕ Fin r) :=
  match z with
  | .zero => .zero
  | .scaled a (.inl i) => .scaled (c * a * d₂ i) (.inl i)
  | .scaled a (.inr j) => .scaled (c * a) (.inr j)

/-- Pre- and post-multiplying a circuit by diagonal matrices costs zero extra gates. -/
def scaleCircuit {s : ℕ} (p : Circuit K I O s) (d₁ : O → K) (d₂ : I → K) : Circuit K I O s where
  program := scaleProgram d₂ p.program
  output o := scaleReadout (d₁ o) d₂ (p.output o)

lemma scaleCircuit_eval {s : ℕ} (p : Circuit K I O s) (d₁ : O → K) (d₂ : I → K)
    (x : I → K) (o : O) :
    (scaleCircuit p d₁ d₂).eval x o = d₁ o * p.eval (fun i => d₂ i * x i) o := by
  simp only [Circuit.eval, scaleCircuit, scaleProgram_value]
  cases p.output o with
  | zero => simp [scaleReadout, Readout.eval]
  | scaled a w =>
    cases w with
    | inl i => simp [scaleReadout, Readout.eval, mul_assoc]
    | inr j => simp [scaleReadout, Readout.eval, mul_assoc]

lemma realizableAtMost_diagonal [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    {M : Matrix O I K} {S : ℕ} (hM : RealizableAtMost M S) (d₁ : O → K) (d₂ : I → K) :
    RealizableAtMost (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) S := by
  classical
  rcases hM with ⟨s, hs, p, rfl⟩
  refine ⟨s, hs, scaleCircuit p d₁ d₂, ?_⟩
  ext o i
  simp only [Circuit.matrix, scaleCircuit_eval, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [circuit_eval_eq_mulVec, circuit_eval_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

def mapGate {I I' : Type*} {r : ℕ} (eI : I ≃ I') (g : BinaryGate K (I ⊕ Fin r)) :
    BinaryGate K (I' ⊕ Fin r) where
  left := Sum.map eI id g.left
  right := Sum.map eI id g.right
  leftCoeff := g.leftCoeff
  rightCoeff := g.rightCoeff

def mapProgram {I I' : Type*} (eI : I ≃ I') :
    {r : ℕ} → Program K I r → Program K I' r
  | _, .nil => .nil
  | _, .step p g => .step (mapProgram eI p) (mapGate eI g)

lemma mapProgram_value {I I' : Type*} (eI : I ≃ I') :
    ∀ {r : ℕ} (p : Program K I r) (x : I' → K),
      (mapProgram eI p).value x = p.value (x ∘ eI)
  | _, .nil, _ => by ext j; exact j.elim0
  | _, .step p g, x => by
    ext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Program.value, mapProgram, Fin.cases_zero, BinaryGate.eval, mapGate]
      rw [mapProgram_value eI p x]
      have hsum : ∀ w : I ⊕ Fin _,
          Sum.elim x (p.value (x ∘ eI)) (Sum.map eI id w) =
            Sum.elim (x ∘ eI) (p.value (x ∘ eI)) w := by
        intro w; cases w <;> rfl
      rw [hsum g.left, hsum g.right]
    · simp only [Program.value, mapProgram, Fin.cases_succ]
      exact congr_fun (mapProgram_value eI p x) j'

def mapReadout {I I' : Type*} {r : ℕ} (eI : I ≃ I') (z : Readout K (I ⊕ Fin r)) :
    Readout K (I' ⊕ Fin r) :=
  match z with
  | .zero => .zero
  | .scaled c w => .scaled c (Sum.map eI id w)

lemma mapReadout_eval {I I' : Type*} {r : ℕ} (eI : I ≃ I')
    (z : Readout K (I ⊕ Fin r)) (x : I' → K) (v : Fin r → K) :
    (mapReadout eI z).eval (Sum.elim x v) = z.eval (Sum.elim (x ∘ eI) v) := by
  cases z with
  | zero => simp [mapReadout, Readout.eval]
  | scaled c w => cases w <;> simp [mapReadout, Readout.eval]

/-- Reindexing input and output coordinates costs zero extra gates. -/
def reindexCircuit {I' O' : Type*} {s : ℕ} (p : Circuit K I O s) (eO : O ≃ O') (eI : I ≃ I') :
    Circuit K I' O' s where
  program := mapProgram eI p.program
  output o' := mapReadout eI (p.output (eO.symm o'))

lemma realizableAtMost_reindex {I' O' : Type*}
    {M : Matrix O I K} {S : ℕ} (hM : RealizableAtMost M S) (eO : O ≃ O') (eI : I ≃ I') :
    RealizableAtMost (M.reindex eO eI) S := by
  classical
  rcases hM with ⟨s, hs, p, rfl⟩
  refine ⟨s, hs, reindexCircuit p eO eI, ?_⟩
  ext o' i'
  simp only [Circuit.matrix, Circuit.eval, reindexCircuit, mapProgram_value, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [mapReadout_eval]
  have hsingle : (Pi.single (M := fun _ => K) i' 1 ∘ eI) =
      Pi.single (M := fun _ => K) (eI.symm i') 1 := by
    ext i
    by_cases hi : i = eI.symm i'
    · subst hi; simp
    · have hi' : eI i ≠ i' := fun h => hi (by simp [← h])
      simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi']
  rw [hsingle]

end Transformations

section AddOutputs

variable {K I O : Type*} [CommSemiring K]

def shiftReadout {s : ℕ} (t : ℕ) (z : Readout K (I ⊕ Fin s)) :
    Readout K (I ⊕ Fin (s + t)) :=
  match z with
  | .zero => .zero
  | .scaled c (.inl i) => .scaled c (.inl i)
  | .scaled c (.inr j) => .scaled c (.inr ⟨t + j.val, by omega⟩)

def readoutToArm {W : Type*} (w₀ : W) (z : Readout K W) : K × W :=
  match z with
  | .zero => (0, w₀)
  | .scaled c w => (c, w)

lemma readoutToArm_eval {W : Type*} (w₀ : W) (z : Readout K W) (v : W → K) :
    (readoutToArm w₀ z).1 * v (readoutToArm w₀ z).2 = z.eval v := by
  cases z <;> simp [readoutToArm, Readout.eval]

def addOutputsProgAux {s t : ℕ} (p : Circuit K I O s) (i₀ : I)
    (c₁ c₂ : Fin t → K) (f₁ f₂ : Fin t → O) :
    ∀ k : ℕ, k ≤ t → Program K I (s + k)
  | 0, _ => p.program
  | k + 1, hk =>
    let prev := addOutputsProgAux p i₀ c₁ c₂ f₁ f₂ k (by omega)
    let kf : Fin t := ⟨k, hk⟩
    let a₁ := readoutToArm (.inl i₀) (shiftReadout k (p.output (f₁ kf)))
    let a₂ := readoutToArm (.inl i₀) (shiftReadout k (p.output (f₂ kf)))
    Program.step prev
      { left := a₁.2
        right := a₂.2
        leftCoeff := c₁ kf * a₁.1
        rightCoeff := c₂ kf * a₂.1 }

lemma addOutputsProgAux_old {s t : ℕ} (p : Circuit K I O s) (i₀ : I)
    (c₁ c₂ : Fin t → K) (f₁ f₂ : Fin t → O) :
    ∀ (k : ℕ) (hk : k ≤ t) (x : I → K) (j : Fin s),
      (addOutputsProgAux p i₀ c₁ c₂ f₁ f₂ k hk).value x ⟨k + j.val, by omega⟩ =
        p.program.value x j
  | 0, _, _, j => by
    have h0 : (⟨0 + j.val, by omega⟩ : Fin (s + 0)) = j := Fin.ext (by simp)
    rw [h0]
    rfl
  | k + 1, hk, x, j => by
    have hsucc : (⟨k + 1 + j.val, by omega⟩ : Fin (s + (k + 1))) =
        (⟨k + j.val, by omega⟩ : Fin (s + k)).succ := Fin.ext (by simp; omega)
    rw [hsucc]
    simpa [addOutputsProgAux, Program.value] using
      addOutputsProgAux_old p i₀ c₁ c₂ f₁ f₂ k (by omega) x j

lemma shiftReadout_eval_addOutputs {s t : ℕ} (p : Circuit K I O s) (i₀ : I)
    (c₁ c₂ : Fin t → K) (f₁ f₂ : Fin t → O) (k : ℕ) (hk : k ≤ t) (x : I → K) (o : O) :
    (shiftReadout k (p.output o)).eval
        (Sum.elim x ((addOutputsProgAux p i₀ c₁ c₂ f₁ f₂ k hk).value x)) =
      p.eval x o := by
  simp only [Circuit.eval]
  cases p.output o with
  | zero => simp [shiftReadout, Readout.eval]
  | scaled c w =>
    cases w with
    | inl i => simp [shiftReadout, Readout.eval]
    | inr j =>
      simp only [shiftReadout, Readout.eval, Sum.elim_inr]
      rw [addOutputsProgAux_old]

lemma addOutputsProgAux_new {s t : ℕ} (p : Circuit K I O s) (i₀ : I)
    (c₁ c₂ : Fin t → K) (f₁ f₂ : Fin t → O) :
    ∀ (m : ℕ) (hm : m ≤ t) (x : I → K) (k : Fin t) (hkm : k.val < m),
      (addOutputsProgAux p i₀ c₁ c₂ f₁ f₂ m hm).value x ⟨m - 1 - k.val, by omega⟩ =
        c₁ k * p.eval x (f₁ k) + c₂ k * p.eval x (f₂ k)
  | 0, _, _, _, hkm => by omega
  | m + 1, hm, x, k, hkm => by
    by_cases hkm_eq : k.val = m
    · have hkfin : (⟨m, hm⟩ : Fin t) = k := Fin.ext hkm_eq.symm
      have h0 : (⟨m + 1 - 1 - k.val, by omega⟩ : Fin (s + (m + 1))) = 0 :=
        Fin.ext (by simp; omega)
      rw [h0]
      simp only [addOutputsProgAux, Program.value, Fin.cases_zero, BinaryGate.eval]
      have hL := readoutToArm_eval (.inl i₀) (shiftReadout m (p.output (f₁ ⟨m, hm⟩)))
        (Sum.elim x ((addOutputsProgAux p i₀ c₁ c₂ f₁ f₂ m (by omega)).value x))
      have hR := readoutToArm_eval (.inl i₀) (shiftReadout m (p.output (f₂ ⟨m, hm⟩)))
        (Sum.elim x ((addOutputsProgAux p i₀ c₁ c₂ f₁ f₂ m (by omega)).value x))
      rw [shiftReadout_eval_addOutputs] at hL hR
      rw [mul_assoc, hL, mul_assoc, hR, hkfin]
    · have hkm' : k.val < m := by omega
      have hsucc : (⟨m + 1 - 1 - k.val, by omega⟩ : Fin (s + (m + 1))) =
          (⟨m - 1 - k.val, by omega⟩ : Fin (s + m)).succ := Fin.ext (by simp; omega)
      rw [hsucc]
      simpa [addOutputsProgAux, Program.value] using
        addOutputsProgAux_new p i₀ c₁ c₂ f₁ f₂ m (by omega) x k hkm'

/-- Append `t` `BinaryGate`s to `p` to compute `t` pairwise linear combinations of outputs of `p`. -/
def addOutputsCircuit {s : ℕ} (p : Circuit K I O s) (i₀ : I) (t : ℕ)
    (c₁ c₂ : Fin t → K) (f₁ f₂ : Fin t → O) : Circuit K I (Fin t) (s + t) where
  program := addOutputsProgAux p i₀ c₁ c₂ f₁ f₂ t le_rfl
  output k := .scaled 1 (.inr ⟨t - 1 - k.val, by omega⟩)

lemma addOutputsCircuit_eval {s : ℕ} (p : Circuit K I O s) (i₀ : I) (t : ℕ)
    (c₁ c₂ : Fin t → K) (f₁ f₂ : Fin t → O) (x : I → K) (k : Fin t) :
    (addOutputsCircuit p i₀ t c₁ c₂ f₁ f₂).eval x k =
      c₁ k * p.eval x (f₁ k) + c₂ k * p.eval x (f₂ k) := by
  simp only [addOutputsCircuit, Circuit.eval, Readout.eval, Sum.elim_inr, one_mul]
  exact addOutputsProgAux_new p i₀ c₁ c₂ f₁ f₂ t le_rfl x k k.isLt

end AddOutputs

end LinearCircuitHelpers

/-! ## 2. Bilinear Arithmetic Circuits & Fixed-Left Specialization -/

section BilinearCircuits

/-- A bilinear arithmetic circuit computing a bilinear map `(I₁ → K) → (I₂ → K) → (O → K)`:
- `leftProgram` computes `s₁` linear gates in the left input `x : I₁ → K`;
- `rightProgram` computes `s₂` linear gates in the right input `y : I₂ → K`;
- `m` bilinear multiplication gates compute `(leftReadout k) * (rightReadout k)`;
- `outCircuit` computes `s₃` linear gates combining the `m` products into `O` outputs. -/
structure BilinearCircuit (K I₁ I₂ O : Type*) (s₁ s₂ m s₃ : ℕ) where
  leftProgram : Program K I₁ s₁
  rightProgram : Program K I₂ s₂
  leftReadout : Fin m → Readout K (I₁ ⊕ Fin s₁)
  rightReadout : Fin m → Readout K (I₂ ⊕ Fin s₂)
  outCircuit : Circuit K (Fin m) O s₃

namespace BilinearCircuit

variable {K I₁ I₂ O : Type*}

/-- Total gate count of a `BilinearCircuit`. -/
def size {s₁ s₂ m s₃ : ℕ} (_ : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃) : ℕ :=
  s₁ + s₂ + m + s₃

/-- Evaluation of a bilinear circuit on inputs `(x, y)`. -/
def eval [Semiring K] {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃)
    (x : I₁ → K) (y : I₂ → K) (o : O) : K :=
  let xWires := Sum.elim x (C.leftProgram.value x)
  let yWires := Sum.elim y (C.rightProgram.value y)
  let prods : Fin m → K := fun k => (C.leftReadout k).eval xWires * (C.rightReadout k).eval yWires
  C.outCircuit.eval prods o

/-- `C` computes the bilinear map `B`. -/
def Computes [Semiring K] {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃)
    (B : (I₁ → K) → (I₂ → K) → (O → K)) : Prop :=
  ∀ x y o, C.eval x y o = B x y o

section Specialize

variable [CommSemiring K]

def mulReadout (c : K) {W : Type*} (z : Readout K W) : Readout K W :=
  match z with
  | .zero => .zero
  | .scaled d w => .scaled (c * d) w

lemma mulReadout_eval (c : K) {W : Type*} (z : Readout K W) (v : W → K) :
    (mulReadout c z).eval v = c * z.eval v := by
  cases z <;> simp [mulReadout, Readout.eval, mul_assoc]

/-- Given `a : I₁ → K`, the `OAI.Circuit` computing the `m` product wires as a linear function
of `y : I₂ → K`. -/
def leftProductCircuit {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃)
    (a : I₁ → K) : Circuit K I₂ (Fin m) s₂ where
  program := C.rightProgram
  output k :=
    let ca := (C.leftReadout k).eval (Sum.elim a (C.leftProgram.value a))
    mulReadout ca (C.rightReadout k)

lemma leftProductCircuit_eval {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃)
    (a : I₁ → K) (y : I₂ → K) (k : Fin m) :
    (C.leftProductCircuit a).eval y k =
      (C.leftReadout k).eval (Sum.elim a (C.leftProgram.value a)) *
        (C.rightReadout k).eval (Sum.elim y (C.rightProgram.value y)) := by
  simp [leftProductCircuit, Circuit.eval, mulReadout_eval]

def liftProdReadout {s₂ m : ℕ} (rᵢ : Fin m → Readout K (I₂ ⊕ Fin s₂)) (r : ℕ)
    (z : Readout K (Fin m ⊕ Fin r)) : Readout K (I₂ ⊕ Fin (s₂ + r)) :=
  match z with
  | .zero => .zero
  | .scaled c (.inr u) => .scaled c (.inr ⟨u.val, by omega⟩)
  | .scaled c (.inl k) =>
    match rᵢ k with
    | .zero => .zero
    | .scaled d (.inl i) => .scaled (c * d) (.inl i)
    | .scaled d (.inr v) => .scaled (c * d) (.inr ⟨r + v.val, by omega⟩)

def appendProgram {s₂ m : ℕ} (p₂ : Program K I₂ s₂)
    (rᵢ : Fin m → Readout K (I₂ ⊕ Fin s₂)) (i₀ : I₂) :
    {r : ℕ} → Program K (Fin m) r → Program K I₂ (s₂ + r)
  | _, .nil => p₂
  | r + 1, .step p₃ g =>
    let comb := appendProgram p₂ rᵢ i₀ p₃
    let aL := readoutToArm (.inl i₀) (liftProdReadout rᵢ r (.scaled g.leftCoeff g.left))
    let aR := readoutToArm (.inl i₀) (liftProdReadout rᵢ r (.scaled g.rightCoeff g.right))
    Program.step comb
      { left := aL.2
        right := aR.2
        leftCoeff := aL.1
        rightCoeff := aR.1 }

lemma appendProgram_value_old {s₂ m : ℕ} (p₂ : Program K I₂ s₂)
    (rᵢ : Fin m → Readout K (I₂ ⊕ Fin s₂)) (i₀ : I₂) :
    ∀ {r : ℕ} (p₃ : Program K (Fin m) r) (y : I₂ → K) (v : Fin s₂),
      (appendProgram p₂ rᵢ i₀ p₃).value y ⟨r + v.val, by omega⟩ = p₂.value y v
  | 0, .nil, y, v => by
    have h0 : (⟨0 + v.val, by omega⟩ : Fin (s₂ + 0)) = v := Fin.ext (by simp)
    rw [h0]
    rfl
  | r + 1, .step p₃ g, y, v => by
    have hsucc : (⟨r + 1 + v.val, by omega⟩ : Fin (s₂ + (r + 1))) =
        (⟨r + v.val, by omega⟩ : Fin (s₂ + r)).succ := Fin.ext (by simp; omega)
    rw [hsucc]
    simpa [appendProgram, Program.value] using appendProgram_value_old p₂ rᵢ i₀ p₃ y v

lemma liftProdReadout_eval {s₂ m : ℕ} (p₂ : Program K I₂ s₂)
    (rᵢ : Fin m → Readout K (I₂ ⊕ Fin s₂)) (i₀ : I₂) {r : ℕ} (p₃ : Program K (Fin m) r)
    (y : I₂ → K)
    (hcast : ∀ u : Fin r, (appendProgram p₂ rᵢ i₀ p₃).value y ⟨u.val, by omega⟩ =
      p₃.value (fun k => (rᵢ k).eval (Sum.elim y (p₂.value y))) u)
    (z : Readout K (Fin m ⊕ Fin r)) :
    (liftProdReadout rᵢ r z).eval (Sum.elim y ((appendProgram p₂ rᵢ i₀ p₃).value y)) =
      z.eval (Sum.elim (fun k => (rᵢ k).eval (Sum.elim y (p₂.value y)))
        (p₃.value (fun k => (rᵢ k).eval (Sum.elim y (p₂.value y))))) := by
  cases z with
  | zero => simp [liftProdReadout, Readout.eval]
  | scaled c w =>
    cases w with
    | inr u =>
      simp only [liftProdReadout, Readout.eval, Sum.elim_inr]
      rw [hcast u]
      rfl
    | inl k =>
      dsimp only [liftProdReadout]
      cases hk : rᵢ k with
      | zero => simp [Readout.eval, hk]
      | scaled d w₂ =>
        cases w₂ with
        | inl i => simp [Readout.eval, hk, mul_assoc]
        | inr v =>
          simp only [Readout.eval, Sum.elim_inr, Sum.elim_inl, hk]
          rw [appendProgram_value_old, mul_assoc]

lemma appendProgram_value_new {s₂ m : ℕ} (p₂ : Program K I₂ s₂)
    (rᵢ : Fin m → Readout K (I₂ ⊕ Fin s₂)) (i₀ : I₂) :
    ∀ {r : ℕ} (p₃ : Program K (Fin m) r) (y : I₂ → K) (u : Fin r),
      (appendProgram p₂ rᵢ i₀ p₃).value y ⟨u.val, by omega⟩ =
        p₃.value (fun k => (rᵢ k).eval (Sum.elim y (p₂.value y))) u
  | 0, .nil, _, u => u.elim0
  | r + 1, .step p₃ g, y, u => by
    have ih := appendProgram_value_new p₂ rᵢ i₀ p₃ y
    refine Fin.cases ?_ (fun u' => ?_) u
    · have h0 : (⟨(0 : Fin (r + 1)).val, by omega⟩ : Fin (s₂ + (r + 1))) = 0 :=
        Fin.ext (by simp)
      rw [h0]
      simp only [appendProgram, Program.value, Fin.cases_zero, BinaryGate.eval]
      rw [readoutToArm_eval, readoutToArm_eval,
        liftProdReadout_eval p₂ rᵢ i₀ p₃ y ih (.scaled g.leftCoeff g.left),
        liftProdReadout_eval p₂ rᵢ i₀ p₃ y ih (.scaled g.rightCoeff g.right)]
      simp [Readout.eval]
    · have hsucc : (⟨u'.succ.val, by omega⟩ : Fin (s₂ + (r + 1))) =
          (⟨u'.val, by omega⟩ : Fin (s₂ + r)).succ := Fin.ext (by simp)
      rw [hsucc]
      simpa [appendProgram, Program.value] using ih u'

/-- Fix the left input `a : I₁ → K` of a `BilinearCircuit`, yielding an `OAI.Circuit` of size
`s₂ + s₃ ≤ C.size` computing `y ↦ C.eval a y`. -/
def specializeLeft {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃)
    (a : I₁ → K) (i₀ : I₂) : Circuit K I₂ O (s₂ + s₃) :=
  let rᵢ : Fin m → Readout K (I₂ ⊕ Fin s₂) := (C.leftProductCircuit a).output
  { program := appendProgram C.rightProgram rᵢ i₀ C.outCircuit.program
    output o := liftProdReadout rᵢ s₃ (C.outCircuit.output o) }

lemma specializeLeft_eval {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃)
    (a : I₁ → K) (i₀ : I₂) (y : I₂ → K) (o : O) :
    (C.specializeLeft a i₀).eval y o = C.eval a y o := by
  let rᵢ : Fin m → Readout K (I₂ ⊕ Fin s₂) := (C.leftProductCircuit a).output
  have hcast := appendProgram_value_new C.rightProgram rᵢ i₀ C.outCircuit.program y
  have hlift := liftProdReadout_eval C.rightProgram rᵢ i₀ C.outCircuit.program y hcast
    (C.outCircuit.output o)
  have hr : (fun k => (rᵢ k).eval (Sum.elim y (C.rightProgram.value y))) =
      fun k => (C.leftReadout k).eval (Sum.elim a (C.leftProgram.value a)) *
        (C.rightReadout k).eval (Sum.elim y (C.rightProgram.value y)) := by
    funext k
    exact C.leftProductCircuit_eval a y k
  simpa [specializeLeft, Circuit.eval, eval, rᵢ, hr] using hlift

lemma specializeLeft_realizableAtMost [DecidableEq I₂] {s₁ s₂ m s₃ : ℕ}
    (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃) (a : I₁ → K)
    {B : (I₁ → K) → (I₂ → K) → (O → K)} (hC : C.Computes B) :
    RealizableAtMost (Matrix.of fun o i => B a (Pi.single i 1) o) (s₂ + s₃) := by
  classical
  by_cases hI₂ : Nonempty I₂
  · obtain ⟨i₀⟩ := hI₂
    refine ⟨s₂ + s₃, le_rfl, C.specializeLeft a i₀, ?_⟩
    ext o i
    simp only [Circuit.matrix]
    rw [specializeLeft_eval, hC]
    exact congr_arg (fun v => B a v o) (funext fun j => by
      simp only [Pi.single_apply]
      split_ifs <;> rfl)
  · refine ⟨0, Nat.zero_le _, ⟨.nil, fun _ => .zero⟩, ?_⟩
    ext o i
    exact False.elim (hI₂ ⟨i⟩)

lemma specializeLeft_matrix_factor [Fintype I₂]
    {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit K I₁ I₂ O s₁ s₂ m s₃)
    (a : I₁ → K) (i₀ : I₂) :
    (C.specializeLeft a i₀).matrix = C.outCircuit.matrix * (C.leftProductCircuit a).matrix := by
  classical
  ext o i
  simp only [Circuit.matrix, specializeLeft_eval, eval, Matrix.mul_apply]
  have hr : (fun k => (C.leftReadout k).eval (Sum.elim a (C.leftProgram.value a)) *
      (C.rightReadout k).eval
        (Sum.elim (Pi.single (M := fun _ => K) i 1)
          (C.rightProgram.value (Pi.single (M := fun _ => K) i 1)))) =
      fun k => (C.leftProductCircuit a).eval (Pi.single (M := fun _ => K) i 1) k := by
    funext k
    exact (C.leftProductCircuit_eval a (Pi.single (M := fun _ => K) i 1) k).symm
  rw [hr, circuit_eval_eq_mulVec]
  rfl

end Specialize

end BilinearCircuit

end BilinearCircuits

/-! ## 3. Polynomial Multiplication & Cyclic Convolution -/

section PolyAndConv

variable {K : Type*} [Semiring K]

/-- Degree-`< n` polynomial multiplication: outputs the `2n - 1` coefficients of `P * Q`. -/
def polyMul (n : ℕ) (p q : Fin n → K) (r : Fin (2 * n - 1)) : K :=
  ∑ k : Fin n, ∑ l : Fin n, if k.val + l.val = r.val then p k * q l else 0

/-- Sanity check: `polyMul n p q r` is the `r.val`-th coefficient of the polynomial product. -/
lemma polyMul_eq_polynomial_coeff {n : ℕ} {K : Type*} [CommSemiring K] (p q : Fin n → K)
    (r : Fin (2 * n - 1)) :
    polyMul n p q r =
      ((∑ k : Fin n, Polynomial.C (p k) * Polynomial.X ^ k.val) *
        (∑ l : Fin n, Polynomial.C (q l) * Polynomial.X ^ l.val)).coeff r.val := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  change polyMul n p q r =
    Polynomial.lcoeff K r.val (∑ k : Fin n, ∑ l : Fin n,
      Polynomial.C (p k) * Polynomial.X ^ k.val * (Polynomial.C (q l) * Polynomial.X ^ l.val))
  rw [map_sum]
  simp only [map_sum, Polynomial.lcoeff_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hmul : Polynomial.C (p k) * Polynomial.X ^ k.val * (Polynomial.C (q l) * Polynomial.X ^ l.val) =
      Polynomial.C (p k * q l) * Polynomial.X ^ (k.val + l.val) := by
    rw [map_mul, pow_add]; ring
  rw [hmul, Polynomial.coeff_C_mul_X_pow]
  by_cases h : k.val + l.val = r.val
  · simp [h]
  · simp [h, Ne.symm h]

/-- `J` independent degree-`< n` polynomial products. -/
def batchedPolyMul (J n : ℕ) (p q : Fin J × Fin n → K) (o : Fin J × Fin (2 * n - 1)) : K :=
  polyMul n (fun k => p (o.1, k)) (fun l => q (o.1, l)) o.2

/-- Length-`n` cyclic convolution: `(p ★ q)_r = ∑_{k + l ≡ r (mod n)} p_k q_l`. -/
def cyclicConv (n : ℕ) (p q : Fin n → K) (r : Fin n) : K :=
  ∑ k : Fin n, ∑ l : Fin n, if (k.val + l.val) % n = r.val then p k * q l else 0

/-- `J` independent length-`n` cyclic convolutions. -/
def batchedCyclicConv (J n : ℕ) (p q : Fin J × Fin n → K) (o : Fin J × Fin n) : K :=
  cyclicConv n (fun k => p (o.1, k)) (fun l => q (o.1, l)) o.2

/-- Folding `2n - 1` polynomial product coefficients modulo `n` yields `cyclicConv n`. -/
lemma cyclicConv_eq_polyMul_fold {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → K) (r : Fin n) :
    cyclicConv n p q r =
      polyMul n p q ⟨r.val, by omega⟩ +
        if h : r.val + n < 2 * n - 1 then polyMul n p q ⟨r.val + n, h⟩ else 0 := by
  classical
  simp only [cyclicConv, polyMul]
  by_cases hlt : r.val + n < 2 * n - 1
  · simp only [hlt, ↓reduceDIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hmod : (k.val + l.val) % n = r.val ↔
        k.val + l.val = r.val ∨ k.val + l.val = r.val + n := by
      have hk : k.val < n := k.isLt
      have hl : l.val < n := l.isLt
      have hr : r.val < n := r.isLt
      constructor
      · intro h
        have hdiv := Nat.div_add_mod (k.val + l.val) n
        rw [h] at hdiv
        have hq : (k.val + l.val) / n < 2 := Nat.div_lt_of_lt_mul (by omega)
        interval_cases hq' : (k.val + l.val) / n <;> omega
      · rintro (h | h) <;> rw [h]
        · exact Nat.mod_eq_of_lt hr
        · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt hr
    by_cases h1 : k.val + l.val = r.val
    · have h2 : k.val + l.val ≠ r.val + n := by omega
      have h0 : (k.val + l.val) % n = r.val := hmod.mpr (Or.inl h1)
      have t0 : (if (k.val + l.val) % n = r.val then p k * q l else 0) = p k * q l := by
        simp only [h0, ↓reduceIte]
      have t1 : (if k.val + l.val = r.val then p k * q l else 0) = p k * q l := by
        simp only [h1, ↓reduceIte]
      have t2 : (if k.val + l.val = r.val + n then p k * q l else 0) = 0 := by
        simp only [h2, ↓reduceIte]
      rw [t0, t1, t2, add_zero]
    · by_cases h2 : k.val + l.val = r.val + n
      · have h0 : (k.val + l.val) % n = r.val := hmod.mpr (Or.inr h2)
        have t0 : (if (k.val + l.val) % n = r.val then p k * q l else 0) = p k * q l := by
          simp only [h0, ↓reduceIte]
        have t1 : (if k.val + l.val = r.val then p k * q l else 0) = 0 := by
          simp only [h1, ↓reduceIte]
        have t2 : (if k.val + l.val = r.val + n then p k * q l else 0) = p k * q l := by
          simp only [h2, ↓reduceIte]
        rw [t0, t1, t2, zero_add]
      · have h0 : (k.val + l.val) % n ≠ r.val := fun hm => (hmod.mp hm).elim h1 h2
        have t0 : (if (k.val + l.val) % n = r.val then p k * q l else 0) = 0 := by
          simp only [h0, ↓reduceIte]
        have t1 : (if k.val + l.val = r.val then p k * q l else 0) = 0 := by
          simp only [h1, ↓reduceIte]
        have t2 : (if k.val + l.val = r.val + n then p k * q l else 0) = 0 := by
          simp only [h2, ↓reduceIte]
        rw [t0, t1, t2, add_zero]
  · simp only [hlt, ↓reduceDIte, add_zero]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hk : k.val < n := k.isLt
    have hl : l.val < n := l.isLt
    have hr : r.val < n := r.isLt
    have hmod : (k.val + l.val) % n = r.val ↔ k.val + l.val = r.val := by
      constructor
      · intro h
        have hdiv := Nat.div_add_mod (k.val + l.val) n
        rw [h] at hdiv
        have hq : (k.val + l.val) / n < 2 := Nat.div_lt_of_lt_mul (by omega)
        interval_cases hq' : (k.val + l.val) / n <;> omega
      · intro h; rw [h]; exact Nat.mod_eq_of_lt hr
    by_cases h1 : k.val + l.val = r.val
    · have h0 : (k.val + l.val) % n = r.val := hmod.mpr h1
      simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte]
    · have h0 : (k.val + l.val) % n ≠ r.val := fun hm => h1 (hmod.mp hm)
      simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte]

end PolyAndConv

/-! ## 4. Bluestein's Chirp Reduction to Complex DFT -/

section BluesteinReduction

/-- Unified Bluestein chirp step: `π i / n` for even `n`, `2π i · ((n+1)/2) / n` for odd `n`.
In both parities, `2 * bluesteinStep n ≡ 2π i / n` modulo `2π i ℤ`, and `bluesteinKernel n` is
`n`-periodic. -/
noncomputable def bluesteinStep (n : ℕ) : ℂ :=
  if Even n then Real.pi * Complex.I / (n : ℂ)
  else 2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ)

noncomputable def bluesteinDiag (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (bluesteinStep n * ((j.val : ℂ) ^ 2))

noncomputable def bluesteinKernel (n : ℕ) (r : Fin n) : ℂ :=
  Complex.exp (-bluesteinStep n * ((r.val : ℂ) ^ 2))

/-- The circulant matrix `(C_t)_{j, k} = t_{(j - k) mod n}` representing `v ↦ cyclicConv n t v`. -/
def cyclicConvMatrix (n : ℕ) {K : Type*} [Semiring K] (t : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j k => cyclicConv n t (Pi.single k 1) j

private lemma cyclicConv_single_eq {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Semiring K]
    (t : Fin n → K) (j k : Fin n) :
    cyclicConv n t (Pi.single k 1) j =
      t ⟨(n + j.val - k.val) % n, Nat.mod_lt _ hn⟩ := by
  classical
  simp only [cyclicConv]
  let r₀ : Fin n := ⟨(n + j.val - k.val) % n, Nat.mod_lt _ hn⟩
  have hr₀_mod : (r₀.val + k.val) % n = j.val := by
    have hk : k.val < n := k.isLt
    have hj : j.val < n := j.isLt
    dsimp [r₀]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsub : n + j.val - k.val + k.val = j.val + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [Finset.sum_eq_single r₀]
  · rw [Finset.sum_eq_single k]
    · simp [hr₀_mod]; rfl
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
  · intro r _ hr
    rw [Finset.sum_eq_single k]
    · have hne : (r.val + k.val) % n ≠ j.val := by
        intro hmod
        apply hr
        ext
        have hk : k.val < n := k.isLt
        have hj : j.val < n := j.isLt
        have hrlt : r.val < n := r.isLt
        have hdiv := Nat.div_add_mod (r.val + k.val) n
        rw [hmod] at hdiv
        have hq : (r.val + k.val) / n < 2 := Nat.div_lt_of_lt_mul (by omega)
        dsimp [r₀]
        interval_cases hq' : (r.val + k.val) / n
        · have heq : r.val = j.val - k.val := by omega
          have hsub : n + j.val - k.val = (j.val - k.val) + 1 * n := by omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), heq]
        · have heq : r.val = n + j.val - k.val := by omega
          rw [heq, Nat.mod_eq_of_lt (by omega)]
      simp [hne]
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · intro hkmem; exact absurd (Finset.mem_univ k) hkmem
  · intro hrmem; exact absurd (Finset.mem_univ r₀) hrmem

private lemma exp_add_int_mul_two_pi_I (z : ℂ) (m : ℤ) :
    Complex.exp (z + (m : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma bluestein_cyclic_entry {n : ℕ} (hn : 1 ≤ n) (j k r : Fin n)
    (hmod : (r.val + k.val) % n = j.val) :
    bluesteinDiag n j * bluesteinKernel n r * bluesteinDiag n k = complexDFTMatrix n j k := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj : j.val < n := j.isLt
  have hk : k.val < n := k.isLt
  have hr : r.val < n := r.isLt
  have hcases : r.val + k.val = j.val ∨ r.val + k.val = j.val + n := by
    have hdiv := Nat.div_add_mod (r.val + k.val) n
    rw [hmod] at hdiv
    have hq : (r.val + k.val) / n < 2 := Nat.div_lt_of_lt_mul (by omega)
    interval_cases hq' : (r.val + k.val) / n <;> [left; right] <;> omega
  simp only [bluesteinDiag, bluesteinKernel, complexDFTMatrix, dftMatrix, Matrix.of_apply]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
  have hpow : ((j.val * k.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) =
      2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ) := by
    push_cast; ring
  rw [hpow]
  by_cases heven : Even n
  · obtain ⟨t, ht⟩ := heven
    have hn2t : n = 2 * t := by omega
    have hnC2t : (n : ℂ) = 2 * (t : ℂ) := by exact_mod_cast hn2t
    have heven' : Even n := ⟨t, ht⟩
    simp only [bluesteinStep, heven', ↓reduceIte]
    rcases hcases with hsum | hsum
    · have hsumC : (r.val : ℂ) + (k.val : ℂ) = (j.val : ℂ) := by exact_mod_cast hsum
      have hrC : (r.val : ℂ) = (j.val : ℂ) - (k.val : ℂ) := by linear_combination hsumC
      congr 1
      rw [hrC]
      field_simp [hnC]
      ring
    · have hsumC : (r.val : ℂ) + (k.val : ℂ) = (j.val : ℂ) + (n : ℂ) := by exact_mod_cast hsum
      have hrC : (r.val : ℂ) = (j.val : ℂ) - (k.val : ℂ) + (n : ℂ) := by linear_combination hsumC
      let m : ℤ := -((j.val : ℤ) - (k.val : ℤ)) - (t : ℤ)
      have hexp : Real.pi * Complex.I / (n : ℂ) * (j.val : ℂ) ^ 2 +
          -(Real.pi * Complex.I / (n : ℂ)) * (r.val : ℂ) ^ 2 +
          Real.pi * Complex.I / (n : ℂ) * (k.val : ℂ) ^ 2 =
          2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hrC]
        have hmC : (m : ℂ) = -((j.val : ℂ) - (k.val : ℂ)) - (t : ℂ) := by
          simp [m]
        rw [hmC]
        field_simp [hnC]
        rw [hnC2t]
        ring
      rw [hexp, exp_add_int_mul_two_pi_I]
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    obtain ⟨t, ht⟩ := hodd
    have h2h : 2 * ((n + 1) / 2 : ℕ) = n + 1 := by omega
    have h2hC : (2 : ℂ) * (((n + 1) / 2 : ℕ) : ℂ) = (n : ℂ) + 1 := by exact_mod_cast h2h
    simp only [bluesteinStep, heven, ↓reduceIte]
    rcases hcases with hsum | hsum
    · have hsumC : (r.val : ℂ) + (k.val : ℂ) = (j.val : ℂ) := by exact_mod_cast hsum
      have hrC : (r.val : ℂ) = (j.val : ℂ) - (k.val : ℂ) := by linear_combination hsumC
      let m : ℤ := (j.val : ℤ) * (k.val : ℤ)
      have hexp : 2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (j.val : ℂ) ^ 2 +
          -(2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ)) * (r.val : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (k.val : ℂ) ^ 2 =
          2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hrC]
        have hmC : (m : ℂ) = (j.val : ℂ) * (k.val : ℂ) := by simp [m]
        rw [hmC]
        field_simp [hnC]
        have hstep : (((n + 1) / 2 : ℕ) : ℂ) * ((j.val : ℂ) ^ 2 + -((j.val : ℂ) - (k.val : ℂ)) ^ 2 + (k.val : ℂ) ^ 2) =
            (2 * (((n + 1) / 2 : ℕ) : ℂ)) * ((j.val : ℂ) * (k.val : ℂ)) := by ring
        rw [hstep, h2hC]
        ring
      rw [hexp, exp_add_int_mul_two_pi_I]
    · have hsumC : (r.val : ℂ) + (k.val : ℂ) = (j.val : ℂ) + (n : ℂ) := by exact_mod_cast hsum
      have hrC : (r.val : ℂ) = (j.val : ℂ) - (k.val : ℂ) + (n : ℂ) := by linear_combination hsumC
      let hN : ℕ := (n + 1) / 2
      let m : ℤ := (j.val : ℤ) * (k.val : ℤ) - 2 * (hN : ℤ) * ((j.val : ℤ) - (k.val : ℤ)) -
        (hN : ℤ) * (n : ℤ)
      have hexp : 2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (j.val : ℂ) ^ 2 +
          -(2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ)) * (r.val : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (k.val : ℂ) ^ 2 =
          2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmC : (m : ℂ) = (j.val : ℂ) * (k.val : ℂ) -
            2 * (((n + 1) / 2 : ℕ) : ℂ) * ((j.val : ℂ) - (k.val : ℂ)) -
            (((n + 1) / 2 : ℕ) : ℂ) * (n : ℂ) := by
          simp only [m, hN, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        have hmC' : (m : ℂ) = (j.val : ℂ) * (k.val : ℂ) -
            ((n : ℂ) + 1) * ((j.val : ℂ) - (k.val : ℂ)) -
            (((n + 1) / 2 : ℕ) : ℂ) * (n : ℂ) := by
          rw [hmC, h2hC]
        have hL : 2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (j.val : ℂ) ^ 2 +
            -(2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ)) *
              ((j.val : ℂ) - (k.val : ℂ) + (n : ℂ)) ^ 2 +
            2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (k.val : ℂ) ^ 2 =
            2 * Real.pi * Complex.I * ((n : ℂ) + 1) * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ) -
              2 * Real.pi * Complex.I * ((n : ℂ) + 1) * ((j.val : ℂ) - (k.val : ℂ)) -
              2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) * (n : ℂ) := by
          have hstep : 2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (j.val : ℂ) ^ 2 +
              -(2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ)) *
                ((j.val : ℂ) - (k.val : ℂ) + (n : ℂ)) ^ 2 +
              2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) / (n : ℂ) * (k.val : ℂ) ^ 2 =
              Real.pi * Complex.I / (n : ℂ) *
                  ((2 * (((n + 1) / 2 : ℕ) : ℂ)) * (2 * (j.val : ℂ) * (k.val : ℂ))) -
                2 * Real.pi * Complex.I *
                  ((2 * (((n + 1) / 2 : ℕ) : ℂ)) * ((j.val : ℂ) - (k.val : ℂ))) -
                2 * Real.pi * Complex.I * (((n + 1) / 2 : ℕ) : ℂ) * (n : ℂ) := by
            field_simp [hnC]; ring
          rw [hstep, h2hC]
          field_simp [hnC]
        rw [hrC, hmC', hL]
        field_simp [hnC]
        ring
      rw [hexp, exp_add_int_mul_two_pi_I]

/-- Bluestein's diagonal-circulant factorization of `complexDFTMatrix n` for all `n ≥ 1`. -/
lemma bluestein_cyclic_factorization {n : ℕ} (hn : 1 ≤ n) :
    Matrix.diagonal (bluesteinDiag n) * cyclicConvMatrix n (bluesteinKernel n) *
      Matrix.diagonal (bluesteinDiag n) = complexDFTMatrix n := by
  ext j k
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, cyclicConvMatrix, Matrix.of_apply]
  rw [cyclicConv_single_eq hn]
  apply bluestein_cyclic_entry hn
  have hk : k.val < n := k.isLt
  have hj : j.val < n := j.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsub : n + j.val - k.val + k.val = j.val + n := by omega
  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Complex DFT `FourierBlock` for `n ≥ 1`. -/
noncomputable def complexDFTBlock (n : ℕ) (hn : 1 ≤ n) : FourierBlock.{0, 0} ℂ n :=
  have : NeZero n := ⟨by omega⟩
  dftFourierBlock (Nat.cast_ne_zero.mpr (by omega)) (Complex.isPrimitiveRoot_exp n (by omega))

lemma complexDFTBlock_matrix {n : ℕ} (hn : 1 ≤ n) :
    (complexDFTBlock n hn).matrix = complexDFTMatrix n := by
  have : NeZero n := ⟨by omega⟩
  exact dftFourierBlock_matrix (Nat.cast_ne_zero.mpr (by omega)) (Complex.isPrimitiveRoot_exp n (by omega))

private lemma batchMatrix_complexDFT_eq {J n : ℕ} (hn : 1 ≤ n) :
    batchMatrix (fun _ : Fin J => complexDFTBlock n hn) =
      Matrix.diagonal (fun p : Fin n × Fin J => bluesteinDiag n p.1) *
        (Matrix.reindex (Equiv.prodComm (Fin J) (Fin n)) (Equiv.prodComm (Fin J) (Fin n))
          (Matrix.of fun (o i : Fin J × Fin n) =>
            batchedCyclicConv J n (fun (_, r) => bluesteinKernel n r) (Pi.single i 1) o)) *
        Matrix.diagonal (fun p : Fin n × Fin J => bluesteinDiag n p.1) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [batchMatrix, Matrix.blockDiagonal_apply, complexDFTBlock_matrix,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, Matrix.of_apply, batchedCyclicConv]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    have hsingle : (fun l : Fin n => (Pi.single (j₁, i₂) (1 : ℂ) : Fin J × Fin n → ℂ) (j₁, l)) =
        Pi.single i₂ (1 : ℂ) := by
      ext l
      by_cases hl : l = i₂
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (show (j₁, l) ≠ (j₁, i₂) by simp [hl])]
    rw [hsingle]
    have hfac := congr_fun (congr_fun (bluestein_cyclic_factorization hn) i₁) i₂
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, cyclicConvMatrix] using hfac.symm
  · simp only [hj, ↓reduceIte]
    have hzero : (fun l : Fin n => (Pi.single (j₂, i₂) (1 : ℂ) : Fin J × Fin n → ℂ) (j₁, l)) =
        0 := by
      ext l
      simp [Pi.single_eq_of_ne (show (j₁, l) ≠ (j₂, i₂) by simp [hj])]
    rw [hzero]
    simp [cyclicConv]

/-- Any `BilinearCircuit` computing `batchedCyclicConv J n` specializes to realize the `J`-batched
complex DFT in at most `s₂ + s₃` `OAI.BinaryGate`s. -/
lemma batchedCyclicConv_realizes_batchedDFT {J n s₁ s₂ m s₃ : ℕ} (hn : 1 ≤ n)
    (C : BilinearCircuit ℂ (Fin J × Fin n) (Fin J × Fin n) (Fin J × Fin n) s₁ s₂ m s₃)
    (hC : C.Computes (batchedCyclicConv J n)) :
    RealizableAtMost (batchMatrix (fun _ : Fin J => complexDFTBlock n hn)) (s₂ + s₃) := by
  have hspec := C.specializeLeft_realizableAtMost (fun (_, r) => bluesteinKernel n r) hC
  have hre := realizableAtMost_reindex hspec
    (Equiv.prodComm (Fin J) (Fin n)) (Equiv.prodComm (Fin J) (Fin n))
  have hdiag := realizableAtMost_diagonal hre
    (fun p : Fin n × Fin J => bluesteinDiag n p.1)
    (fun p : Fin n × Fin J => bluesteinDiag n p.1)
  rw [← batchMatrix_complexDFT_eq hn] at hdiag
  exact hdiag

/-- Any `BilinearCircuit` computing `batchedPolyMul J n` specializes + folds to realize the
`J`-batched complex DFT in at most `(s₂ + s₃) + J * n` `OAI.BinaryGate`s. -/
lemma batchedPolyMul_realizes_batchedDFT {J n s₁ s₂ m s₃ : ℕ} (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (C : BilinearCircuit ℂ (Fin J × Fin n) (Fin J × Fin n) (Fin J × Fin (2 * n - 1)) s₁ s₂ m s₃)
    (hC : C.Computes (batchedPolyMul J n)) :
    RealizableAtMost (batchMatrix (fun _ : Fin J => complexDFTBlock n hn)) ((s₂ + s₃) + J * n) := by
  let a : Fin J × Fin n → ℂ := fun (_, r) => bluesteinKernel n r
  let i₀ : Fin J × Fin n := (⟨0, hJ⟩, ⟨0, hn⟩)
  let p := C.specializeLeft a i₀
  let e : Fin (J * n) ≃ Fin J × Fin n := finProdFinEquiv.symm
  let c₁ : Fin (J * n) → ℂ := fun _ => 1
  let c₂ : Fin (J * n) → ℂ := fun t => if (e t).2.val + n < 2 * n - 1 then 1 else 0
  let f₁ : Fin (J * n) → Fin J × Fin (2 * n - 1) := fun t => ((e t).1, ⟨(e t).2.val, by omega⟩)
  let f₂ : Fin (J * n) → Fin J × Fin (2 * n - 1) := fun t =>
    if h : (e t).2.val + n < 2 * n - 1 then ((e t).1, ⟨(e t).2.val + n, h⟩)
    else ((e t).1, ⟨0, by omega⟩)
  let pFold := addOutputsCircuit p i₀ (J * n) c₁ c₂ f₁ f₂
  let pConv : Circuit ℂ (Fin J × Fin n) (Fin J × Fin n) ((s₂ + s₃) + J * n) :=
    reindexCircuit pFold finProdFinEquiv.symm (Equiv.refl _)
  have hpConv : RealizableAtMost
      (Matrix.of fun (o i : Fin J × Fin n) =>
        batchedCyclicConv J n a (Pi.single i 1) o) ((s₂ + s₃) + J * n) := by
    classical
    refine ⟨(s₂ + s₃) + J * n, le_rfl, pConv, ?_⟩
    ext o i
    simp only [pConv, Circuit.matrix, reindexCircuit, Circuit.eval, mapProgram_value,
      Equiv.symm_symm, Matrix.of_apply]
    rw [mapReadout_eval]
    change pFold.eval _ (finProdFinEquiv o) = batchedCyclicConv J n a (Pi.single i 1) o
    rw [addOutputsCircuit_eval]
    simp only [Equiv.coe_refl, Function.comp_id]
    have hpeval : ∀ v o', p.eval v o' = batchedPolyMul J n a v o' := by
      intro v o'; simp only [p]; rw [BilinearCircuit.specializeLeft_eval, hC]
    rw [hpeval, hpeval]
    have he : e (finProdFinEquiv o) = o := finProdFinEquiv.symm_apply_apply o
    dsimp [c₁, c₂, f₁, f₂]
    simp only [he, batchedCyclicConv]
    rw [cyclicConv_eq_polyMul_fold hn]
    by_cases hlt : o.2.val + n < 2 * n - 1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, one_mul, batchedPolyMul, Pi.single_apply]
      congr 1
      · congr 1; ext l; split_ifs <;> rfl
      · congr 1; ext l; split_ifs <;> rfl
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, one_mul, zero_mul, add_zero, batchedPolyMul,
        Pi.single_apply]
      congr 1; ext l; split_ifs <;> rfl
  have hre := realizableAtMost_reindex hpConv
    (Equiv.prodComm (Fin J) (Fin n)) (Equiv.prodComm (Fin J) (Fin n))
  have hdiag := realizableAtMost_diagonal hre
    (fun q : Fin n × Fin J => bluesteinDiag n q.1)
    (fun q : Fin n × Fin J => bluesteinDiag n q.1)
  rw [← batchMatrix_complexDFT_eq hn] at hdiag
  exact hdiag

/-- Trivial rank lower bound: any bilinear circuit for `batchedPolyMul J n` (`1 ≤ n`) has at least
`J * n` multiplication gates (`J * n ≤ m ≤ C.size`). -/
lemma batchedPolyMul_mul_gates_ge {J n s₁ s₂ m s₃ : ℕ} (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (C : BilinearCircuit ℂ (Fin J × Fin n) (Fin J × Fin n) (Fin J × Fin (2 * n - 1)) s₁ s₂ m s₃)
    (hC : C.Computes (batchedPolyMul J n)) :
    J * n ≤ m := by
  classical
  let p₀ : Fin J × Fin n → ℂ := fun (_, k) => if k.val = 0 then 1 else 0
  let i₀ : Fin J × Fin n := (⟨0, hJ⟩, ⟨0, hn⟩)
  let M_prod : Matrix (Fin m) (Fin J × Fin n) ℂ :=
    (C.leftProductCircuit p₀).matrix
  let R_proj : Matrix (Fin J × Fin n) (Fin J × Fin (2 * n - 1)) ℂ :=
    Matrix.of fun (j, r) (j', r') =>
      if j = j' ∧ r.val = r'.val then 1 else 0
  have hid : R_proj * C.outCircuit.matrix * M_prod =
      (1 : Matrix (Fin J × Fin n) (Fin J × Fin n) ℂ) := by
    rw [Matrix.mul_assoc, ← C.specializeLeft_matrix_factor p₀ i₀]
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
    simp only [Matrix.mul_apply, R_proj, Matrix.of_apply]
    have hspec : ∀ x : Fin J × Fin (2 * n - 1),
        (C.specializeLeft p₀ i₀).matrix x (j₂, r₂) =
          batchedPolyMul J n p₀ (Pi.single (j₂, r₂) (1 : ℂ)) x := by
      intro x
      simp only [Circuit.matrix]
      rw [BilinearCircuit.specializeLeft_eval, hC]
      exact congr_arg (fun v => batchedPolyMul J n p₀ v x)
        (funext fun z => by simp only [Pi.single_apply]; split_ifs <;> rfl)
    simp_rw [hspec, batchedPolyMul, polyMul]
    have hsum : (∑ x : Fin J × Fin (2 * n - 1),
        (if j₁ = x.1 ∧ r₁.val = x.2.val then (1 : ℂ) else 0) *
          (∑ k : Fin n, ∑ l : Fin n,
            if k.val + l.val = x.2.val then
              p₀ (x.1, k) * (Pi.single (j₂, r₂) (1 : ℂ) : Fin J × Fin n → ℂ) (x.1, l)
            else 0)) =
        ∑ k : Fin n, ∑ l : Fin n,
          if k.val + l.val = r₁.val then
            p₀ (j₁, k) * (Pi.single (j₂, r₂) (1 : ℂ) : Fin J × Fin n → ℂ) (j₁, l)
          else 0 := by
      let r₁' : Fin (2 * n - 1) := ⟨r₁.val, by omega⟩
      rw [Finset.sum_eq_single (j₁, r₁')]
      · simp [r₁']
      · intro x _ hx
        have hne : ¬ (j₁ = x.1 ∧ r₁.val = x.2.val) := by
          intro ⟨h1, h2⟩
          apply hx
          ext <;> simp [h1, h2, r₁']
        simp [hne]
      · intro hx; exact absurd (Finset.mem_univ (j₁, r₁')) hx
    rw [hsum]
    have h0 : ∑ k : Fin n, ∑ l : Fin n,
        (if k.val + l.val = r₁.val then
          p₀ (j₁, k) * (Pi.single (j₂, r₂) (1 : ℂ) : Fin J × Fin n → ℂ) (j₁, l)
        else 0) =
        (Pi.single (j₂, r₂) (1 : ℂ) : Fin J × Fin n → ℂ) (j₁, r₁) := by
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · rw [Finset.sum_eq_single r₁]
        · simp [p₀]
        · intro l _ hl
          have hne : (⟨0, hn⟩ : Fin n).val + l.val ≠ r₁.val := by
            intro heq; apply hl; exact Fin.ext (by simpa using heq)
          simp only [hne, ↓reduceIte]
        · intro hr; exact absurd (Finset.mem_univ r₁) hr
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [p₀, hk0]
      · intro hk; exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) hk
    rw [h0]
    by_cases h : (j₁, r₁) = (j₂, r₂)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      simp
    · simp [Pi.single_eq_of_ne h, Matrix.one_apply_ne h]
  have hrank : J * n ≤ (M_prod : Matrix (Fin m) (Fin J × Fin n) ℂ).rank := by
    calc J * n = Fintype.card (Fin J × Fin n) := by simp
      _ = (1 : Matrix (Fin J × Fin n) (Fin J × Fin n) ℂ).rank := by simp [Matrix.rank_one]
      _ = (R_proj * C.outCircuit.matrix * M_prod).rank := by rw [hid]
      _ ≤ M_prod.rank := Matrix.rank_mul_le_right _ _
  exact hrank.trans (by simpa using Matrix.rank_le_card_height M_prod)

end BluesteinReduction

/-! ## 5. $\Omega(J n \sqrt{\log n})$ Lower Bounds for Polynomial Products & Cyclic Convolutions -/

section MainTheorems

/-- **Batched Cyclic Convolution Lower Bound**:
Assuming `BatchedFourierComplexityTheorem`, every bilinear circuit computing `J ≥ 1`
independent length-`n` cyclic convolutions (`n ≥ 2`) over `ℂ` has size `Ω(J n √(log₂ n))`. -/
theorem batched_cyclicConv_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {J n : ℕ}, 1 ≤ J → 2 ≤ n →
        ∀ {s₁ s₂ m s₃ : ℕ}
          (C : BilinearCircuit ℂ (Fin J × Fin n) (Fin J × Fin n) (Fin J × Fin n) s₁ s₂ m s₃),
          C.Computes (batchedCyclicConv J n) →
          c * (J : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤ (C.size : ℝ) := by
  rcases hBFC with ⟨c, _, _, hc, _, _, hAll⟩
  obtain ⟨_, _, hBound⟩ := hAll 1 zero_lt_one
  refine ⟨c, hc, fun {J n} hJ hn {s₁ s₂ m s₃} C hC => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hreal : RealizableAtMost (batchMatrix (fun _ : Fin J => complexDFTBlock n hn1)) (s₂ + s₃) :=
    batchedCyclicConv_realizes_batchedDFT hn1 C hC
  have hcomp : complexity (batchMatrix (fun _ : Fin J => complexDFTBlock n hn1)) ≤ s₂ + s₃ :=
    Nat.sInf_le hreal
  have hleSize : s₂ + s₃ ≤ C.size := by simp [BilinearCircuit.size]; omega
  have hBFC_inst := (hBound ℂ (fun _ : Fin J => complexDFTBlock n hn1) hJ hn).1.1
  have hcompR : (complexity (batchMatrix (fun _ : Fin J => complexDFTBlock n hn1)) : ℝ) ≤
      (C.size : ℝ) := by exact_mod_cast hcomp.trans hleSize
  linarith [show c * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb (2 : ℕ) (n : ℝ)) =
    c * (J : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 n) by push_cast; ring]

/-- **Single Cyclic Convolution Lower Bound (`J = 1`)**:
Every bilinear circuit computing a single length-`n` cyclic convolution (`n ≥ 2`) over `ℂ` has
size `Ω(n √(log₂ n))`. -/
theorem single_cyclicConv_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {s₁ s₂ m s₃ : ℕ} (C : BilinearCircuit ℂ (Fin n) (Fin n) (Fin n) s₁ s₂ m s₃),
          C.Computes (cyclicConv n) →
          c * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤ (C.size : ℝ) := by
  obtain ⟨c, hc, hBatch⟩ := batched_cyclicConv_lower_bound hBFC
  refine ⟨c, hc, fun {n} hn {s₁ s₂ m s₃} C hC => ?_⟩
  let e : Fin 1 × Fin n ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  let eOut : Fin n ≃ Fin 1 × Fin n := e.symm
  let C' : BilinearCircuit ℂ (Fin 1 × Fin n) (Fin 1 × Fin n) (Fin 1 × Fin n) s₁ s₂ m s₃ :=
    { leftProgram := mapProgram e.symm C.leftProgram
      rightProgram := mapProgram e.symm C.rightProgram
      leftReadout := fun k => mapReadout e.symm (C.leftReadout k)
      rightReadout := fun k => mapReadout e.symm (C.rightReadout k)
      outCircuit := reindexCircuit C.outCircuit eOut (Equiv.refl _) }
  have hC' : C'.Computes (batchedCyclicConv 1 n) := by
    intro x y o
    have hL : ∀ k, (C'.leftReadout k).eval (Sum.elim x (C'.leftProgram.value x)) =
        (C.leftReadout k).eval (Sum.elim (x ∘ e.symm) (C.leftProgram.value (x ∘ e.symm))) := by
      intro k
      dsimp only [C']
      rw [mapProgram_value, mapReadout_eval]
    have hR : ∀ k, (C'.rightReadout k).eval (Sum.elim y (C'.rightProgram.value y)) =
        (C.rightReadout k).eval (Sum.elim (y ∘ e.symm) (C.rightProgram.value (y ∘ e.symm))) := by
      intro k
      dsimp only [C']
      rw [mapProgram_value, mapReadout_eval]
    have hprods : (fun k => (C'.leftReadout k).eval (Sum.elim x (C'.leftProgram.value x)) *
        (C'.rightReadout k).eval (Sum.elim y (C'.rightProgram.value y))) =
        fun k => (C.leftReadout k).eval (Sum.elim (x ∘ e.symm) (C.leftProgram.value (x ∘ e.symm))) *
          (C.rightReadout k).eval (Sum.elim (y ∘ e.symm) (C.rightProgram.value (y ∘ e.symm))) := by
      funext k; rw [hL k, hR k]
    have ho : C'.outCircuit.eval
        (fun k => (C'.leftReadout k).eval (Sum.elim x (C'.leftProgram.value x)) *
          (C'.rightReadout k).eval (Sum.elim y (C'.rightProgram.value y))) o =
        C.eval (x ∘ e.symm) (y ∘ e.symm) o.2 := by
      rw [hprods]
      dsimp only [C', reindexCircuit, Circuit.eval, BilinearCircuit.eval]
      rw [mapProgram_value, mapReadout_eval]
      have heo : eOut.symm o = o.2 := rfl
      rw [heo]
      rfl
    change C'.outCircuit.eval _ o = batchedCyclicConv 1 n x y o
    rw [ho, hC]
    simp only [batchedCyclicConv, cyclicConv]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hk : (x ∘ e.symm) k = x (o.1, k) := congr_arg x (Prod.ext (Subsingleton.elim _ _) rfl)
    have hl : (y ∘ e.symm) l = y (o.1, l) := congr_arg y (Prod.ext (Subsingleton.elim _ _) rfl)
    rw [hk, hl]
  have hlow := hBatch le_rfl hn C' hC'
  simpa [BilinearCircuit.size] using hlow

/-- **Batched Polynomial Multiplication Lower Bound (additive form)**:
`c * J * n * √(log₂ n) ≤ C.size + J * n`. -/
theorem batched_polyMul_lower_bound_add
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {J n : ℕ}, 1 ≤ J → 2 ≤ n →
        ∀ {s₁ s₂ m s₃ : ℕ}
          (C : BilinearCircuit ℂ (Fin J × Fin n) (Fin J × Fin n) (Fin J × Fin (2 * n - 1))
            s₁ s₂ m s₃),
          C.Computes (batchedPolyMul J n) →
          c * (J : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤
            (C.size : ℝ) + (J : ℝ) * (n : ℝ) := by
  rcases hBFC with ⟨c, _, _, hc, _, _, hAll⟩
  obtain ⟨_, _, hBound⟩ := hAll 1 zero_lt_one
  refine ⟨c, hc, fun {J n} hJ hn {s₁ s₂ m s₃} C hC => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hreal :
      RealizableAtMost (batchMatrix (fun _ : Fin J => complexDFTBlock n hn1))
        ((s₂ + s₃) + J * n) :=
    batchedPolyMul_realizes_batchedDFT hJ hn1 C hC
  have hcomp :
      complexity (batchMatrix (fun _ : Fin J => complexDFTBlock n hn1)) ≤ (s₂ + s₃) + J * n :=
    Nat.sInf_le hreal
  have hleSize : (s₂ + s₃) + J * n ≤ C.size + J * n := by
    simp [BilinearCircuit.size]; omega
  have hBFC_inst := (hBound ℂ (fun _ : Fin J => complexDFTBlock n hn1) hJ hn).1.1
  have hcompR :
      (complexity (batchMatrix (fun _ : Fin J => complexDFTBlock n hn1)) : ℝ) ≤
        (C.size : ℝ) + (J : ℝ) * (n : ℝ) := by
    exact_mod_cast hcomp.trans hleSize
  linarith [show c * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb (2 : ℕ) (n : ℝ)) =
    c * (J : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 n) by push_cast; ring]

/-- **Batched Polynomial Multiplication Lower Bound (pure `Ω(J n √(log₂ n))`)**:
Assuming `BatchedFourierComplexityTheorem`, every bilinear circuit computing `J ≥ 1`
independent degree-`< n` polynomial products (`n ≥ 2`) over `ℂ` has size `Ω(J n √(log₂ n))`. -/
theorem batched_polyMul_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {J n : ℕ}, 1 ≤ J → 2 ≤ n →
        ∀ {s₁ s₂ m s₃ : ℕ}
          (C : BilinearCircuit ℂ (Fin J × Fin n) (Fin J × Fin n) (Fin J × Fin (2 * n - 1))
            s₁ s₂ m s₃),
          C.Computes (batchedPolyMul J n) →
          c * (J : ℝ) * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤ (C.size : ℝ) := by
  obtain ⟨c₀, hc₀, hAdd⟩ := batched_polyMul_lower_bound_add hBFC
  refine ⟨c₀ / 2, by linarith, fun {J n} hJ hn {s₁ s₂ m s₃} C hC => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hadd := hAdd hJ hn C hC
  have hm : J * n ≤ m := batchedPolyMul_mul_gates_ge hJ hn1 C hC
  have hjn : (J : ℝ) * (n : ℝ) ≤ (C.size : ℝ) := by
    have hnat : J * n ≤ C.size := hm.trans (by simp [BilinearCircuit.size]; omega)
    exact_mod_cast hnat
  linarith

/-- **Single Polynomial Multiplication Lower Bound (`J = 1`)**:
Every bilinear circuit computing a single degree-`< n` polynomial product (`n ≥ 2`) over `ℂ` has
size `Ω(n √(log₂ n))`. -/
theorem single_polyMul_lower_bound
    (hBFC : BatchedFourierComplexityTheorem.{0, 0}) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {s₁ s₂ m s₃ : ℕ}
          (C : BilinearCircuit ℂ (Fin n) (Fin n) (Fin (2 * n - 1)) s₁ s₂ m s₃),
          C.Computes (polyMul n) →
          c * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤ (C.size : ℝ) := by
  obtain ⟨c, hc, hBatch⟩ := batched_polyMul_lower_bound hBFC
  refine ⟨c, hc, fun {n} hn {s₁ s₂ m s₃} C hC => ?_⟩
  let e : Fin 1 × Fin n ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  let eOut : Fin (2 * n - 1) ≃ Fin 1 × Fin (2 * n - 1) :=
    (Equiv.uniqueProd (Fin (2 * n - 1)) (Fin 1)).symm
  let C' : BilinearCircuit ℂ (Fin 1 × Fin n) (Fin 1 × Fin n) (Fin 1 × Fin (2 * n - 1))
      s₁ s₂ m s₃ :=
    { leftProgram := mapProgram e.symm C.leftProgram
      rightProgram := mapProgram e.symm C.rightProgram
      leftReadout := fun k => mapReadout e.symm (C.leftReadout k)
      rightReadout := fun k => mapReadout e.symm (C.rightReadout k)
      outCircuit := reindexCircuit C.outCircuit eOut (Equiv.refl _) }
  have hC' : C'.Computes (batchedPolyMul 1 n) := by
    intro x y o
    have hL : ∀ k, (C'.leftReadout k).eval (Sum.elim x (C'.leftProgram.value x)) =
        (C.leftReadout k).eval (Sum.elim (x ∘ e.symm) (C.leftProgram.value (x ∘ e.symm))) := by
      intro k
      dsimp only [C']
      rw [mapProgram_value, mapReadout_eval]
    have hR : ∀ k, (C'.rightReadout k).eval (Sum.elim y (C'.rightProgram.value y)) =
        (C.rightReadout k).eval (Sum.elim (y ∘ e.symm) (C.rightProgram.value (y ∘ e.symm))) := by
      intro k
      dsimp only [C']
      rw [mapProgram_value, mapReadout_eval]
    have hprods : (fun k => (C'.leftReadout k).eval (Sum.elim x (C'.leftProgram.value x)) *
        (C'.rightReadout k).eval (Sum.elim y (C'.rightProgram.value y))) =
        fun k => (C.leftReadout k).eval (Sum.elim (x ∘ e.symm) (C.leftProgram.value (x ∘ e.symm))) *
          (C.rightReadout k).eval (Sum.elim (y ∘ e.symm) (C.rightProgram.value (y ∘ e.symm))) := by
      funext k; rw [hL k, hR k]
    have ho : C'.outCircuit.eval
        (fun k => (C'.leftReadout k).eval (Sum.elim x (C'.leftProgram.value x)) *
          (C'.rightReadout k).eval (Sum.elim y (C'.rightProgram.value y))) o =
        C.eval (x ∘ e.symm) (y ∘ e.symm) o.2 := by
      rw [hprods]
      dsimp only [C', reindexCircuit, Circuit.eval, BilinearCircuit.eval]
      rw [mapProgram_value, mapReadout_eval]
      have heo : eOut.symm o = o.2 := rfl
      rw [heo]
      rfl
    change C'.outCircuit.eval _ o = batchedPolyMul 1 n x y o
    rw [ho, hC]
    simp only [batchedPolyMul, polyMul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hk : (x ∘ e.symm) k = x (o.1, k) := congr_arg x (Prod.ext (Subsingleton.elim _ _) rfl)
    have hl : (y ∘ e.symm) l = y (o.1, l) := congr_arg y (Prod.ext (Subsingleton.elim _ _) rfl)
    rw [hk, hl]
  have hlow := hBatch le_rfl hn C' hC'
  simpa [BilinearCircuit.size] using hlow

end MainTheorems

end TensorConsequences.PolyMultLowerBound
