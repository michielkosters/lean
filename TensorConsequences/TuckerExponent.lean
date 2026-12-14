module

public import Mathlib

@[expose] public section

/-!
# Exact Arithmetic Circuit Exponent for $k$-Mode Tucker Contraction

This file proves that for every field $F$, every tensor order $k \ge 2$, and every
contraction count $1 \le m \le k$, the arithmetic circuit exponent $\tau_k(F)$ of
$k$-mode Tucker multilinear contraction $(T \times_0 M_0 \times_1 \cdots \times_{m-1} M_{m-1})$
equals
$$\tau_k(F) = k + \frac{1}{4(k - 1)},$$
conditional on OpenAI's rectangular matrix multiplication exponent formula
`OAI.RectangularExponentFormula` (`OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`).
In particular, $\tau_2 = 9/4$, $\tau_3 = 25/8$, and $\tau_4 = 49/12$.
-/

namespace TensorConsequences.TuckerExponent

/-! ## Verbatim Interface to `OAI` (`MatrixExponent.lean`) -/

namespace OAI

noncomputable section

open scoped BigOperators
open MvPolynomial

inductive Gate (F Input Register : Type*) where
  | constant : F → Gate F Input Register
  | input : Input → Gate F Input Register
  | add : Register → Register → Gate F Input Register
  | sub : Register → Register → Gate F Input Register
  | mul : Register → Register → Gate F Input Register

namespace Gate

variable {F Input Register : Type*}

def cost : Gate F Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1

end Gate

inductive Program (F Input : Type*) : ℕ → Type _ where
  | nil : Program F Input 0
  | step {r : ℕ} : Program F Input r → Gate F Input (Fin r) → Program F Input (r + 1)

namespace Program

variable {F Input : Type*}

def cost : {r : ℕ} → Program F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .step p g => p.cost + g.cost

end Program

abbrev MatrixInput (a b c : ℕ) := (Fin a × Fin b) ⊕ (Fin b × Fin c)

structure MatrixAlgorithm (F : Type*) (a b c : ℕ) where
  registers : ℕ
  program : Program F (MatrixInput a b c) registers
  output : Fin a → Fin c → Fin registers

namespace MatrixAlgorithm

variable {F : Type*} [Field F] {a b c : ℕ}

def cost (P : MatrixAlgorithm F a b c) : ℕ := P.program.cost

end MatrixAlgorithm

section

variable {F I R : Type*} [CommRing F]

/-- The polynomial produced at one gate from the polynomials in its registers. -/
def gatePolynomial (g : Gate F I R) (v : R → MvPolynomial I F) : MvPolynomial I F :=
  g.casesOn (fun c => C c) (fun i => X i)
    (fun i j => v i + v j) (fun i j => v i - v j) (fun i j => v i * v j)

/-- Formal polynomial in each register of a straight-line program. -/
def registerPolynomial : {r : ℕ} → Program F I r → Fin r → MvPolynomial I F
  | _, .nil => Fin.elim0
  | _, .step p g => Fin.cases (gatePolynomial g (registerPolynomial p)) (registerPolynomial p)

/-- Formal correctness in the paper, including over a finite ground field. -/
def FormalCorrect {a b c : ℕ} (P : MatrixAlgorithm F a b c) : Prop :=
  ∀ i k, registerPolynomial P.program (P.output i k) =
    ∑ j : Fin b, X (Sum.inl (i, j)) * X (Sum.inr (j, k))

end

/-- The integer wire dimension at scale `N` and weight `w`. -/
def wireDimension (N : ℕ) (w : ℝ) : ℕ := ⌈(N : ℝ) ^ w⌉₊

/-- Admissible exponents for the rounded rectangular formats, with positive slack. -/
def FormalAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : MatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      FormalCorrect P ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The arithmetic exponent in base size `N` at three prescribed wire weights. -/
def formalOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | FormalAdmissibleExponent F w12 w23 w31 τ}

/-- Exact statement of `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`. -/
def RectangularExponentFormula : Prop :=
  ∀ (F : Type*) [Field F] (a b c : ℝ),
    formalOmega F a b c =
      let A := max a 0
      let B := max b 0
      let C := max c 0
      let x := max A (max B C)
      let z := min A (min B C)
      let y := A + B + C - x - z
      x + y + (max ((x + y) * z - x * y) 0) ^ 2 / (4 * x * y * z)

end

end OAI

/-! ## Straight-Line Program Combinators -/

noncomputable section

open scoped BigOperators
open OAI MvPolynomial

section ProgramOps

variable {F I₁ I₂ R : Type*}

/-- Relabel or specialize input gates to constants or new inputs. -/
def mapGateInput (φ : I₁ → F ⊕ I₂) : Gate F I₁ R → Gate F I₂ R
  | .constant c => .constant c
  | .input i => match φ i with
    | .inl c => .constant c
    | .inr j => .input j
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b

lemma mapGateInput_cost (φ : I₁ → F ⊕ I₂) (g : Gate F I₁ R) :
    (mapGateInput φ g).cost = g.cost := by
  cases g with
  | constant => rfl
  | input i =>
    cases hφ : φ i with
    | inl c => simp [mapGateInput, hφ, Gate.cost]
    | inr j => simp [mapGateInput, hφ, Gate.cost]
  | add => rfl
  | sub => rfl
  | mul => rfl

/-- Apply `mapGateInput` to every step of a straight-line program. -/
def mapProgramInput (φ : I₁ → F ⊕ I₂) : {r : ℕ} → Program F I₁ r → Program F I₂ r
  | 0, .nil => .nil
  | _ + 1, .step p g => .step (mapProgramInput φ p) (mapGateInput φ g)

lemma mapProgramInput_cost (φ : I₁ → F ⊕ I₂) :
    {r : ℕ} → (p : Program F I₁ r) → (mapProgramInput φ p).cost = p.cost
  | 0, .nil => rfl
  | _ + 1, .step p g => by
    simp only [mapProgramInput, Program.cost, mapProgramInput_cost φ p, mapGateInput_cost]

lemma registerPolynomial_mapProgramInput [CommRing F] (φ : I₁ → F ⊕ I₂) :
    {r : ℕ} → (p : Program F I₁ r) → (idx : Fin r) →
      registerPolynomial (mapProgramInput φ p) idx =
        MvPolynomial.aeval (fun i => Sum.elim C X (φ i)) (registerPolynomial p idx)
  | 0, .nil, idx => Fin.elim0 idx
  | _ + 1, .step p g, idx => by
    refine Fin.cases ?_ ?_ idx
    · simp only [mapProgramInput, registerPolynomial, Fin.cases_zero]
      cases g with
      | constant c => simp [mapGateInput, gatePolynomial]
      | input i => cases hφ : φ i <;> simp [mapGateInput, gatePolynomial, hφ]
      | add a b =>
        simp [mapGateInput, gatePolynomial, registerPolynomial_mapProgramInput φ p]
      | sub a b =>
        simp [mapGateInput, gatePolynomial, registerPolynomial_mapProgramInput φ p]
      | mul a b =>
        simp [mapGateInput, gatePolynomial, registerPolynomial_mapProgramInput φ p]
    · intro j
      simp only [mapProgramInput, registerPolynomial, Fin.cases_succ]
      exact registerPolynomial_mapProgramInput φ p j

end ProgramOps

section AppendProgram

variable {F I I' : Type*}

/-- Embed register `u : Fin r₁` of the base program after `s` appended steps. -/
def embedP (s r₁ : ℕ) (u : Fin r₁) : Fin (r₁ + s) :=
  ⟨s + u.val, by omega⟩

/-- Translate a gate of `q` using a linker `link : I' → I ⊕ Fin r₁` and register map `ref`.
Reading an input linked to a base register emits a zero-cost dummy constant gate and
redirects the register map `appendRef` to the shifted base register. -/
def translateGate [Zero F] {r₁ s : ℕ} (link : I' → I ⊕ Fin r₁) (ref : Fin s → Fin (r₁ + s)) :
    Gate F I' (Fin s) → Gate F I (Fin (r₁ + s))
  | .constant c => .constant c
  | .input i' => match link i' with
    | .inl i => .input i
    | .inr _ => .constant 0
  | .add a b => .add (ref a) (ref b)
  | .sub a b => .sub (ref a) (ref b)
  | .mul a b => .mul (ref a) (ref b)

lemma translateGate_cost [Zero F] {r₁ s : ℕ} (link : I' → I ⊕ Fin r₁)
    (ref : Fin s → Fin (r₁ + s)) (g : Gate F I' (Fin s)) :
    (translateGate link ref g).cost = g.cost := by
  cases g with
  | constant => rfl
  | input i' =>
    cases hlink : link i' with
    | inl i => simp [translateGate, hlink, Gate.cost]
    | inr u => simp [translateGate, hlink, Gate.cost]
  | add => rfl
  | sub => rfl
  | mul => rfl

/-- Map each logical register of `q` to its physical register in `appendProg p link q`. -/
def appendRef (r₁ : ℕ) (link : I' → I ⊕ Fin r₁) :
    {s : ℕ} → Program F I' s → Fin s → Fin (r₁ + s)
  | 0, .nil => Fin.elim0
  | s' + 1, .step q' g =>
    Fin.cases
      (match g with
      | .input i' => match link i' with
        | .inl _ => 0
        | .inr u => embedP (s' + 1) r₁ u
      | _ => 0)
      (fun k => (appendRef r₁ link q' k).succ)

/-- Sequentially compose `q` on top of `p` with zero extra gates. -/
def appendProg [Zero F] {r₁ : ℕ} (p : Program F I r₁) (link : I' → I ⊕ Fin r₁) :
    {s : ℕ} → Program F I' s → Program F I (r₁ + s)
  | 0, .nil => p
  | _ + 1, .step q' g =>
    .step (appendProg p link q') (translateGate link (appendRef r₁ link q') g)

lemma appendProg_cost [Zero F] {r₁ : ℕ} (p : Program F I r₁) (link : I' → I ⊕ Fin r₁) :
    {s : ℕ} → (q : Program F I' s) → (appendProg p link q).cost = p.cost + q.cost
  | 0, .nil => rfl
  | _ + 1, .step q' g => by
    simp only [appendProg, Program.cost, appendProg_cost p link q', translateGate_cost]
    omega

lemma registerPolynomial_appendProg_embedP [CommRing F] {r₁ : ℕ}
    (p : Program F I r₁) (link : I' → I ⊕ Fin r₁) :
    {s : ℕ} → (q : Program F I' s) → (u : Fin r₁) →
      registerPolynomial (appendProg p link q) (embedP s r₁ u) = registerPolynomial p u
  | 0, .nil, u => by
    have h : embedP 0 r₁ u = u := Fin.ext (Nat.zero_add u.val)
    rw [h]
    rfl
  | s' + 1, .step q' g, u => by
    have h : embedP (s' + 1) r₁ u = (embedP s' r₁ u).succ := by
      ext
      simp only [embedP, Fin.val_succ]
      omega
    rw [h]
    simp only [appendProg, registerPolynomial, Fin.cases_succ]
    exact registerPolynomial_appendProg_embedP p link q' u

lemma registerPolynomial_appendProg_appendRef [CommRing F] {r₁ : ℕ}
    (p : Program F I r₁) (link : I' → I ⊕ Fin r₁) :
    {s : ℕ} → (q : Program F I' s) → (idx : Fin s) →
      registerPolynomial (appendProg p link q) (appendRef r₁ link q idx) =
        MvPolynomial.aeval (fun i' => Sum.elim X (registerPolynomial p) (link i'))
          (registerPolynomial q idx)
  | 0, .nil, idx => Fin.elim0 idx
  | s' + 1, .step q' g, idx => by
    refine Fin.cases ?_ ?_ idx
    · unfold appendRef
      simp only [Fin.cases_zero]
      cases g with
      | constant c =>
        simp [appendProg, translateGate, registerPolynomial, gatePolynomial]
      | input i' =>
        cases hlink : link i' with
        | inl i =>
          simp [appendProg, translateGate, registerPolynomial, gatePolynomial, hlink]
        | inr u =>
          have h : embedP (s' + 1) r₁ u = (embedP s' r₁ u).succ := by
            ext
            simp only [embedP, Fin.val_succ]
            omega
          simp only [hlink]
          rw [h]
          simp only [appendProg, registerPolynomial, Fin.cases_succ]
          rw [registerPolynomial_appendProg_embedP p link q' u]
          simp [gatePolynomial, hlink]
      | add a b =>
        simp [appendProg, translateGate, registerPolynomial, gatePolynomial,
          registerPolynomial_appendProg_appendRef p link q']
      | sub a b =>
        simp [appendProg, translateGate, registerPolynomial, gatePolynomial,
          registerPolynomial_appendProg_appendRef p link q']
      | mul a b =>
        simp [appendProg, translateGate, registerPolynomial, gatePolynomial,
          registerPolynomial_appendProg_appendRef p link q']
    · intro k
      unfold appendRef
      simp only [appendProg, registerPolynomial, Fin.cases_succ]
      exact registerPolynomial_appendProg_appendRef p link q' k

end AppendProgram

/-! ## Matrix Multiplication Transpose Symmetry & Dimension Casts -/

/-- Cast the dimensions of a `MatrixAlgorithm` along equalities without changing its cost. -/
def castMatrixAlgorithm {F : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (P : MatrixAlgorithm F a₁ b₁ c₁) : MatrixAlgorithm F a₂ b₂ c₂ := by
  subst ha hb hc
  exact P

lemma castMatrixAlgorithm_correct {F : Type*} [Field F] {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (P : MatrixAlgorithm F a₁ b₁ c₁) (hP : FormalCorrect P) :
    FormalCorrect (castMatrixAlgorithm ha hb hc P) := by
  subst ha hb hc
  exact hP

lemma castMatrixAlgorithm_cost {F : Type*} [Field F] {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (P : MatrixAlgorithm F a₁ b₁ c₁) :
    (castMatrixAlgorithm ha hb hc P).cost = P.cost := by
  subst ha hb hc
  rfl

/-- Transposing a matrix multiplication algorithm swaps its outer dimensions at zero cost. -/
theorem matrixAlgorithm_transpose {F : Type*} [Field F] {a b c : ℕ}
    (P : MatrixAlgorithm F a b c) (hP : FormalCorrect P) :
    ∃ Q : MatrixAlgorithm F c b a, FormalCorrect Q ∧ Q.cost = P.cost := by
  let φ : MatrixInput a b c → F ⊕ MatrixInput c b a
    | .inl (i, j) => .inr (.inr (j, i))
    | .inr (j, k) => .inr (.inl (k, j))
  refine ⟨⟨P.registers, mapProgramInput φ P.program, fun k i => P.output i k⟩, ?_, ?_⟩
  · intro k i
    rw [registerPolynomial_mapProgramInput φ P.program (P.output i k), hP i k, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, φ, Sum.elim_inr]
    exact mul_comm _ _
  · exact mapProgramInput_cost φ P.program

lemma wireDimension_nat (N n : ℕ) : wireDimension N (n : ℝ) = N ^ n := by
  rw [wireDimension, Real.rpow_natCast]
  have h : ((N : ℝ) ^ n) = ((N ^ n : ℕ) : ℝ) := by push_cast; rfl
  rw [h, Nat.ceil_natCast]

lemma formalAdmissibleExponent_swap23 {F : Type*} [Field F] (w12 w23 w31 τ : ℝ) :
    FormalAdmissibleExponent F w12 w23 w31 τ ↔ FormalAdmissibleExponent F w12 w31 w23 τ := by
  constructor <;> intro h ε hε
  · obtain ⟨C, hC, hN⟩ := h ε hε
    refine ⟨C, hC, fun N hN1 => ?_⟩
    obtain ⟨P, hP, hcost⟩ := hN N hN1
    obtain ⟨Q, hQ, hQcost⟩ := matrixAlgorithm_transpose P hP
    refine ⟨Q, hQ, ?_⟩
    rw [hQcost]
    exact hcost
  · obtain ⟨C, hC, hN⟩ := h ε hε
    refine ⟨C, hC, fun N hN1 => ?_⟩
    obtain ⟨P, hP, hcost⟩ := hN N hN1
    obtain ⟨Q, hQ, hQcost⟩ := matrixAlgorithm_transpose P hP
    refine ⟨Q, hQ, ?_⟩
    rw [hQcost]
    exact hcost

/-! ## $k$-Mode Tucker Contraction Model -/

/-- Input wires for $k$-mode Tucker contraction along the first $m$ modes:
a $k$-tensor `T : (Fin k → Fin N) → F` and $m$ square matrices `M : Fin m → Fin N → Fin N → F`. -/
abbrev TuckerInput (k m N : ℕ) := (Fin k → Fin N) ⊕ (Fin m × Fin N × Fin N)

/-- Straight-line arithmetic circuit computing $k$-mode Tucker contraction. -/
structure TuckerAlgorithm (F : Type*) (k m N : ℕ) where
  registers : ℕ
  program : Program F (TuckerInput k m N) registers
  output : (Fin k → Fin N) → Fin registers

namespace TuckerAlgorithm

variable {F : Type*} [Field F] {k m N : ℕ}

/-- Gate cost (additions, subtractions, multiplications) of a Tucker algorithm. -/
def cost (P : TuckerAlgorithm F k m N) : ℕ := P.program.cost

end TuckerAlgorithm

/-- Replace the first `m` coordinates of `α : Fin k → Fin N` with `β : Fin m → Fin N`. -/
def replacePrefix {k m N : ℕ} (α : Fin k → Fin N) (β : Fin m → Fin N) (i : Fin k) : Fin N :=
  if h : i.val < m then β ⟨i.val, h⟩ else α i

/-- Formal correctness of a $k$-mode Tucker contraction algorithm:
computing $(T \times_0 M_0 \times_1 \cdots \times_{m-1} M_{m-1})(\alpha)$ as an exact
polynomial identity in `MvPolynomial (TuckerInput k m N) F`. -/
def TuckerCorrect {F : Type*} [Field F] {k m N : ℕ} (hm : m ≤ k)
    (P : TuckerAlgorithm F k m N) : Prop :=
  ∀ α : Fin k → Fin N,
    registerPolynomial P.program (P.output α) =
      ∑ β : Fin m → Fin N,
        (∏ j : Fin m, X (Sum.inr (j, α (Fin.castLE hm j), β j))) *
          X (Sum.inl (replacePrefix α β))

/-- Admissible exponents for $k$-mode Tucker contraction of the first $m$ modes. -/
def TuckerAdmissibleExponent (F : Type*) [Field F] (k m : ℕ) (τ : ℝ) : Prop :=
  ∃ hm : m ≤ k, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : TuckerAlgorithm F k m N,
      TuckerCorrect hm P ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The exact arithmetic circuit exponent of $k$-mode Tucker contraction. -/
def tuckerExponent (F : Type*) [Field F] (k m : ℕ) : ℝ :=
  sInf {τ : ℝ | TuckerAdmissibleExponent F k m τ}

/-! ## Mode-Unfolding Equivalence -/

/-- Unfold `(Fin k → Fin N)` along mode `p : Fin k` into `Fin N × Fin (N ^ (k - 1))`. -/
def modeEquiv {k N : ℕ} (hk : 1 ≤ k) (p : Fin k) :
    (Fin k → Fin N) ≃ Fin N × Fin (N ^ (k - 1)) :=
  let hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  let e_k : Fin k ≃ Fin ((k - 1) + 1) := finCongr hk1
  let e_fun : (Fin k → Fin N) ≃ (Fin ((k - 1) + 1) → Fin N) :=
    { toFun := fun α i => α (e_k.symm i)
      invFun := fun g j => g (e_k j)
      left_inv := fun α => funext fun j => by simp
      right_inv := fun g => funext fun i => by simp }
  let e_split : (Fin ((k - 1) + 1) → Fin N) ≃ Fin N × (Fin (k - 1) → Fin N) :=
    (Fin.insertNthEquiv (fun _ => Fin N) (e_k p)).symm
  let e_card : (Fin (k - 1) → Fin N) ≃ Fin (N ^ (k - 1)) :=
    Fintype.equivFinOfCardEq (by simp)
  e_fun.trans (e_split.trans (Equiv.prodCongr (Equiv.refl _) e_card))

lemma modeEquiv_fst {k N : ℕ} (hk : 1 ≤ k) (p : Fin k) (α : Fin k → Fin N) :
    (modeEquiv hk p α).1 = α p := by
  dsimp [modeEquiv, Fin.insertNthEquiv]
  simp

lemma modeEquiv_symm_update {k N : ℕ} (hk : 1 ≤ k) (p : Fin k) (α : Fin k → Fin N) (s : Fin N) :
    (modeEquiv hk p).symm (s, (modeEquiv hk p α).2) = Function.update α p s := by
  let hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  let e_k : Fin k ≃ Fin ((k - 1) + 1) := finCongr hk1
  funext j
  dsimp only [modeEquiv, Equiv.trans_apply, Equiv.symm_trans_apply]
  simp only [Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, Fin.insertNthEquiv_apply, Fin.insertNthEquiv_symm_apply]
  by_cases hj : j = p
  · subst hj
    simp [Function.update, Fin.insertNth_apply_same]
  · have hej : e_k j ≠ e_k p := fun h => hj (e_k.injective h)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hej
    change ((e_k p).insertNth s ((e_k p).removeNth (fun idx => α (e_k.symm idx)))) (e_k j) =
      Function.update α p s j
    rw [← hi, Fin.insertNth_apply_succAbove, Fin.removeNth_apply, hi, e_k.symm_apply_apply,
      Function.update_of_ne hj]

lemma modeEquiv_symm_apply_same {k N : ℕ} (hk : 1 ≤ k) (p : Fin k)
    (i : Fin N) (q : Fin (N ^ (k - 1))) :
    (modeEquiv hk p).symm (i, q) p = i := by
  have h := modeEquiv_fst hk p ((modeEquiv hk p).symm (i, q))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

lemma modeEquiv_symm_update_self {k N : ℕ} (hk : 1 ≤ k) (p : Fin k)
    (i s : Fin N) (q : Fin (N ^ (k - 1))) :
    Function.update ((modeEquiv hk p).symm (i, q)) p s = (modeEquiv hk p).symm (s, q) := by
  rw [← modeEquiv_symm_update hk p ((modeEquiv hk p).symm (i, q)) s, Equiv.apply_symm_apply]

/-! ## Upper Bound: Sequential Mode Contraction -/

/-- Partial Tucker contraction polynomial after contracting the first `r` modes (`r ≤ m ≤ k`). -/
def partialTuckerPoly {F : Type*} [CommRing F] (k m N r : ℕ) (hrk : r ≤ k) (hrm : r ≤ m)
    (α : Fin k → Fin N) : MvPolynomial (TuckerInput k m N) F :=
  ∑ β : Fin r → Fin N,
    (∏ j : Fin r, X (Sum.inr (Fin.castLE hrm j, α (Fin.castLE hrk j), β j))) *
      X (Sum.inl (replacePrefix α β))

lemma partialTuckerPoly_zero {F : Type*} [CommRing F] (k m N : ℕ) (h0k : 0 ≤ k) (h0m : 0 ≤ m)
    (α : Fin k → Fin N) :
    (partialTuckerPoly k m N 0 h0k h0m α : MvPolynomial (TuckerInput k m N) F) = X (Sum.inl α) := by
  unfold partialTuckerPoly
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
    one_mul]
  congr 2

lemma replacePrefix_update_snoc {k r N : ℕ} (hrk : r + 1 ≤ k) (α : Fin k → Fin N)
    (β : Fin r → Fin N) (s : Fin N) :
    replacePrefix (Function.update α ⟨r, hrk⟩ s) β = replacePrefix α (Fin.snoc β s) := by
  funext i
  simp only [replacePrefix]
  by_cases hi : i.val < r
  · have hi1 : i.val < r + 1 := by omega
    simp only [hi, hi1, ↓reduceDIte]
    have heq : (⟨i.val, hi1⟩ : Fin (r + 1)) = (⟨i.val, hi⟩ : Fin r).castSucc := Fin.ext rfl
    rw [heq, Fin.snoc_castSucc]
  · by_cases hir : i.val = r
    · have hi1 : i.val < r + 1 := by omega
      have hip : i = ⟨r, hrk⟩ := Fin.ext hir
      simp only [hi, hi1, ↓reduceDIte]
      have hL : Function.update α ⟨r, hrk⟩ s i = s := by rw [hip, Function.update_self]
      have hR : @Fin.snoc r (fun _ => Fin N) β s ⟨i.val, hi1⟩ = s := by
        rw [show (⟨i.val, hi1⟩ : Fin (r + 1)) = Fin.last r from Fin.ext hir, Fin.snoc_last]
      exact hL.trans hR.symm
    · have hi1 : ¬ i.val < r + 1 := by omega
      have hip : i ≠ ⟨r, hrk⟩ := fun h => hir (congrArg Fin.val h)
      simp only [hi, hi1, ↓reduceDIte, Function.update_of_ne hip]

lemma partialTuckerPoly_succ {F : Type*} [CommRing F] (k m N r : ℕ)
    (hrk : r + 1 ≤ k) (hrm : r + 1 ≤ m) (α : Fin k → Fin N) :
    (partialTuckerPoly k m N (r + 1) hrk hrm α : MvPolynomial (TuckerInput k m N) F) =
      ∑ s : Fin N,
        X (Sum.inr (⟨r, hrm⟩, α ⟨r, hrk⟩, s)) *
          partialTuckerPoly k m N r (Nat.le_of_succ_le hrk) (Nat.le_of_succ_le hrm)
            (Function.update α ⟨r, hrk⟩ s) := by
  unfold partialTuckerPoly
  let e : Fin N × (Fin r → Fin N) ≃ (Fin (r + 1) → Fin N) :=
    Fin.snocEquiv (fun _ => Fin N)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [e, Fin.snocEquiv_apply, Fin.prod_univ_castSucc]
  have hprod :
      (∏ j : Fin r,
        (X (Sum.inr (Fin.castLE hrm j.castSucc, α (Fin.castLE hrk j.castSucc),
          @Fin.snoc r (fun _ => Fin N) β s j.castSucc)) : MvPolynomial (TuckerInput k m N) F)) =
        ∏ j : Fin r,
          X (Sum.inr (Fin.castLE (Nat.le_of_succ_le hrm) j,
            Function.update α ⟨r, hrk⟩ s (Fin.castLE (Nat.le_of_succ_le hrk) j), β j)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hjne : Fin.castLE (Nat.le_of_succ_le hrk) j ≠ ⟨r, hrk⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    rw [Fin.snoc_castSucc, Function.update_of_ne hjne]
    rfl
  rw [hprod, Fin.snoc_last, replacePrefix_update_snoc hrk α β s]
  have hlast_m : Fin.castLE hrm (Fin.last r) = ⟨r, hrm⟩ := rfl
  have hlast_k : Fin.castLE hrk (Fin.last r) = ⟨r, hrk⟩ := rfl
  rw [hlast_m, hlast_k]
  ring

/-- Sequentially apply a `MatrixAlgorithm` to contract mode `r` of a partial Tucker state. -/
def stepTucker {F : Type*} [Field F] {k m N : ℕ} (hk : 1 ≤ k) (r : ℕ) (hrk : r < k) (hrm : r < m)
    {regs : ℕ} (p : Program F (TuckerInput k m N) regs) (out : (Fin k → Fin N) → Fin regs)
    (P_MM : MatrixAlgorithm F N N (N ^ (k - 1))) :
    Σ regs' : ℕ, Program F (TuckerInput k m N) regs' × ((Fin k → Fin N) → Fin regs') :=
  let e := modeEquiv (N := N) hk ⟨r, hrk⟩
  let link : MatrixInput N N (N ^ (k - 1)) → TuckerInput k m N ⊕ Fin regs
    | .inl (i, s) => .inl (.inr (⟨r, hrm⟩, i, s))
    | .inr (s, q) => .inr (out (e.symm (s, q)))
  ⟨regs + P_MM.registers, appendProg p link P_MM.program,
    fun α => appendRef regs link P_MM.program (P_MM.output (e α).1 (e α).2)⟩

lemma stepTucker_correct {F : Type*} [Field F] {k m N : ℕ} (hk : 1 ≤ k) (r : ℕ)
    (hrk : r + 1 ≤ k) (hrm : r + 1 ≤ m) {regs : ℕ} (p : Program F (TuckerInput k m N) regs)
    (out : (Fin k → Fin N) → Fin regs)
    (hout : ∀ α, registerPolynomial p (out α) =
      partialTuckerPoly k m N r (Nat.le_of_succ_le hrk) (Nat.le_of_succ_le hrm) α)
    (P_MM : MatrixAlgorithm F N N (N ^ (k - 1))) (hP_MM : FormalCorrect P_MM) :
    let res := stepTucker hk r hrk hrm p out P_MM
    res.2.1.cost = p.cost + P_MM.cost ∧
    ∀ α, registerPolynomial res.2.1 (res.2.2 α) = partialTuckerPoly k m N (r + 1) hrk hrm α := by
  dsimp only [stepTucker]
  refine ⟨appendProg_cost p _ P_MM.program, fun α => ?_⟩
  rw [registerPolynomial_appendProg_appendRef, hP_MM, map_sum, partialTuckerPoly_succ]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr]
  rw [modeEquiv_fst, hout, modeEquiv_symm_update]

/-- Helper program loading input `T` into `n` zero-cost registers in reverse index order. -/
def initBuild {F : Type*} [Zero F] (k m N : ℕ) (e : (Fin k → Fin N) ≃ Fin (N ^ k)) :
    (n : ℕ) → Program F (TuckerInput k m N) n
  | 0 => .nil
  | n + 1 =>
    .step (initBuild k m N e n)
      (if h : N ^ k - 1 - n < N ^ k then .input (.inl (e.symm ⟨N ^ k - 1 - n, h⟩))
       else .constant 0)

lemma initBuild_cost {F : Type*} [Zero F] (k m N : ℕ) (e : (Fin k → Fin N) ≃ Fin (N ^ k)) :
    ∀ n : ℕ, (initBuild (F := F) k m N e n).cost = 0
  | 0 => rfl
  | n + 1 => by
    simp only [initBuild, Program.cost, initBuild_cost k m N e n, zero_add]
    split_ifs <;> rfl

lemma initBuild_poly {F : Type*} [CommRing F] (k m N : ℕ)
    (e : (Fin k → Fin N) ≃ Fin (N ^ k)) :
    ∀ (n : ℕ) (hn : n ≤ N ^ k) (i : Fin n),
      registerPolynomial (F := F) (initBuild k m N e n) i =
        X (Sum.inl (e.symm ⟨N ^ k - n + i.val, by omega⟩))
  | 0, _, i => Fin.elim0 i
  | n + 1, hn, i => by
    refine Fin.cases ?_ ?_ i
    · have hlt : N ^ k - 1 - n < N ^ k := by omega
      simp only [initBuild, registerPolynomial, Fin.cases_zero, hlt, ↓reduceDIte, gatePolynomial,
        Fin.val_zero]
      have hid : N ^ k - 1 - n = N ^ k - (n + 1) + 0 := by omega
      simp_rw [hid]
    · intro j
      simp only [initBuild, registerPolynomial, Fin.cases_succ, Fin.val_succ]
      rw [initBuild_poly k m N e n (Nat.le_of_succ_le hn) j]
      have hid : N ^ k - n + j.val = N ^ k - (n + 1) + (j.val + 1) := by omega
      simp_rw [hid]

/-- Equivalence between `(Fin k → Fin N)` and `Fin (N ^ k)`. -/
def tensorFinEquiv (k N : ℕ) : (Fin k → Fin N) ≃ Fin (N ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Construct a `TuckerAlgorithm` by contracting modes `0, …, r - 1` sequentially. -/
def buildTucker {F : Type*} [Field F] {k m N : ℕ} (hk : 1 ≤ k)
    (P_MM : MatrixAlgorithm F N N (N ^ (k - 1))) :
    (r : ℕ) → r ≤ k → r ≤ m →
      Σ regs : ℕ, Program F (TuckerInput k m N) regs × ((Fin k → Fin N) → Fin regs)
  | 0, _, _ =>
    let e := tensorFinEquiv k N
    ⟨N ^ k, initBuild k m N e (N ^ k), e⟩
  | r + 1, hrk, hrm =>
    let prev := buildTucker hk P_MM r (Nat.le_of_succ_le hrk) (Nat.le_of_succ_le hrm)
    stepTucker hk r hrk hrm prev.2.1 prev.2.2 P_MM

lemma buildTucker_spec {F : Type*} [Field F] {k m N : ℕ} (hk : 1 ≤ k)
    (P_MM : MatrixAlgorithm F N N (N ^ (k - 1))) (hP_MM : FormalCorrect P_MM) :
    ∀ (r : ℕ) (hrk : r ≤ k) (hrm : r ≤ m),
      let res := buildTucker hk P_MM r hrk hrm
      res.2.1.cost = r * P_MM.cost ∧
      ∀ α, registerPolynomial res.2.1 (res.2.2 α) = partialTuckerPoly k m N r hrk hrm α
  | 0, hrk, hrm => by
    dsimp only [buildTucker]
    refine ⟨?_, fun α => ?_⟩
    · rw [initBuild_cost, zero_mul]
    · rw [initBuild_poly _ _ _ _ (N ^ k) (le_refl _)]
      have hidx : (⟨N ^ k - N ^ k + (tensorFinEquiv k N α).val, by omega⟩ : Fin (N ^ k)) =
          tensorFinEquiv k N α := by
        ext
        simp
      rw [hidx, Equiv.symm_apply_apply, partialTuckerPoly_zero]
  | r + 1, hrk, hrm => by
    obtain ⟨hcost_prev, hout_prev⟩ :=
      buildTucker_spec hk P_MM hP_MM r (Nat.le_of_succ_le hrk) (Nat.le_of_succ_le hrm)
    obtain ⟨hcost_step, hout_step⟩ :=
      stepTucker_correct hk r hrk hrm _ _ hout_prev P_MM hP_MM
    refine ⟨?_, hout_step⟩
    change (stepTucker hk r hrk hrm _ _ P_MM).2.1.cost = (r + 1) * P_MM.cost
    rw [hcost_step, hcost_prev]
    ring

/-- Upper bound: admissible matrix multiplication exponents yield admissible Tucker exponents. -/
lemma tuckerAdmissible_of_formalAdmissible {F : Type*} [Field F] {k m : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k) {τ : ℝ}
    (h : FormalAdmissibleExponent F 1 1 ((k : ℝ) - 1) τ) :
    TuckerAdmissibleExponent F k m τ := by
  rw [formalAdmissibleExponent_swap23] at h
  refine ⟨hm, fun ε hε => ?_⟩
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨(m : ℝ) * C, mul_pos (Nat.cast_pos.mpr hm1) hC, fun N hN1 => ?_⟩
  obtain ⟨P, hP, hPcost⟩ := hN N hN1
  have hw1 : wireDimension N (1 : ℝ) = N := by simpa using wireDimension_nat N 1
  have hwk : wireDimension N ((k : ℝ) - 1) = N ^ (k - 1) := by
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    rw [← hksub]
    exact wireDimension_nat N (k - 1)
  let P_MM : MatrixAlgorithm F N N (N ^ (k - 1)) :=
    castMatrixAlgorithm hw1 hw1 hwk P
  have hP_MM : FormalCorrect P_MM := castMatrixAlgorithm_correct hw1 hw1 hwk P hP
  have hP_MM_cost : P_MM.cost = P.cost := castMatrixAlgorithm_cost hw1 hw1 hwk P
  let res := buildTucker (by omega : 1 ≤ k) P_MM m hm (le_refl m)
  obtain ⟨hcost_res, hpoly_res⟩ :=
    buildTucker_spec (by omega : 1 ≤ k) P_MM hP_MM m hm (le_refl m)
  refine ⟨⟨res.1, res.2.1, res.2.2⟩, fun α => ?_, ?_⟩
  · simpa [partialTuckerPoly] using hpoly_res α
  · change (res.2.1.cost : ℝ) ≤ (m : ℝ) * C * (N : ℝ) ^ (τ + ε)
    rw [hcost_res, Nat.cast_mul, hP_MM_cost, mul_assoc]
    exact mul_le_mul_of_nonneg_left hPcost (Nat.cast_nonneg m)

/-! ## Lower Bound: Specializing $M_1 = \dots = M_{m-1} = I_N$ -/

/-- Split `β : Fin m → Fin N` into `(β 0, tail)` when `1 ≤ m`. -/
def splitHeadEquiv {m N : ℕ} (hm1 : 1 ≤ m) :
    Fin N × (Fin (m - 1) → Fin N) ≃ (Fin m → Fin N) where
  toFun p j := if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
  invFun β := (β ⟨0, hm1⟩, fun j' => β ⟨j'.val + 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨s, tail⟩
    ext
    · simp
    · simp
  right_inv β := by
    funext j
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceDIte]
      exact congrArg β (Fin.ext hj.symm)
    · simp only [hj, ↓reduceDIte]
      exact congrArg β (Fin.ext (by dsimp; omega))

lemma replacePrefix_eq_update {k m N : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ k)
    (α : Fin k → Fin N) (s : Fin N) :
    let β : Fin m → Fin N := splitHeadEquiv hm1 (s, fun j' => α ⟨j'.val + 1, by omega⟩)
    replacePrefix α β = Function.update α ⟨0, by omega⟩ s := by
  intro β
  funext i
  simp only [replacePrefix, β, splitHeadEquiv, Equiv.coe_fn_mk]
  by_cases hi0 : i.val = 0
  · have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
    have h0m : 0 < m := hm1
    simp only [h0m, ↓reduceDIte, hi0', Function.update_self]
  · have hi0' : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
    rw [Function.update_of_ne hi0']
    by_cases him : i.val < m
    · simp only [him, ↓reduceDIte, hi0]
      exact congrArg α (Fin.ext (by dsimp; omega))
    · simp only [him, ↓reduceDIte]

/-- Specialize $M_1 = \dots = M_{m-1} = I_N$ in a Tucker algorithm to obtain a
`MatrixAlgorithm F N N (N ^ (k - 1))` with zero extra gates. -/
def specializeTucker {F : Type*} [Field F] {k m N : ℕ} (hk : 2 ≤ k) (_hm1 : 1 ≤ m) (_hm : m ≤ k)
    (P : TuckerAlgorithm F k m N) : MatrixAlgorithm F N N (N ^ (k - 1)) :=
  let e := modeEquiv (N := N) (by omega : 1 ≤ k) ⟨0, by omega⟩
  let φ : TuckerInput k m N → F ⊕ MatrixInput N N (N ^ (k - 1))
    | .inl α => .inr (.inr (e α))
    | .inr (j, row, col) =>
      if j.val = 0 then .inr (.inl (row, col))
      else .inl (if row = col then 1 else 0)
  ⟨P.registers, mapProgramInput φ P.program, fun i q => P.output (e.symm (i, q))⟩

lemma specializeTucker_correct {F : Type*} [Field F] {k m N : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k)
    (P : TuckerAlgorithm F k m N) (hP : TuckerCorrect hm P) :
    FormalCorrect (specializeTucker hk hm1 hm P) ∧
      (specializeTucker hk hm1 hm P).cost = P.cost := by
  let e := modeEquiv (N := N) (by omega : 1 ≤ k) ⟨0, by omega⟩
  let φ : TuckerInput k m N → F ⊕ MatrixInput N N (N ^ (k - 1))
    | .inl α => .inr (.inr (e α))
    | .inr (j, row, col) =>
      if j.val = 0 then .inr (.inl (row, col))
      else .inl (if row = col then 1 else 0)
  refine ⟨fun i q => ?_, mapProgramInput_cost φ P.program⟩
  dsimp only [specializeTucker]
  rw [registerPolynomial_mapProgramInput φ P.program (P.output (e.symm (i, q)))]
  rw [hP (e.symm (i, q)), map_sum]
  let α := e.symm (i, q)
  let tail₀ : Fin (m - 1) → Fin N := fun j' => α ⟨j'.val + 1, by omega⟩
  rw [← Equiv.sum_comp (splitHeadEquiv (N := N) hm1), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hterm : ∀ tail : Fin (m - 1) → Fin N,
      MvPolynomial.aeval (fun x => Sum.elim (C (R := F)) X (φ x))
        (((∏ j : Fin m, X (Sum.inr (j, α (Fin.castLE hm j),
            splitHeadEquiv hm1 (s, tail) j))) *
          X (Sum.inl (replacePrefix α (splitHeadEquiv hm1 (s, tail))))) :
          MvPolynomial (TuckerInput k m N) F) =
        (if tail = tail₀ then X (Sum.inl (i, s)) * X (Sum.inr (s, q)) else 0 :
          MvPolynomial (MatrixInput N N (N ^ (k - 1))) F) := by
    intro tail
    rw [map_mul, map_prod]
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
    let em : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
    rw [← Equiv.prod_comp em, Fin.prod_univ_succ]
    have h0 : em 0 = ⟨0, hm1⟩ := rfl
    have hhead : MvPolynomial.aeval (fun x => Sum.elim (C (R := F)) X (φ x))
        ((X (Sum.inr (em 0, α (Fin.castLE hm (em 0)),
          splitHeadEquiv hm1 (s, tail) (em 0)))) : MvPolynomial (TuckerInput k m N) F) =
        X (Sum.inl (i, s)) := by
      have hα0 : α (Fin.castLE hm (em 0)) = i := by
        change α ⟨0, by omega⟩ = i
        exact modeEquiv_symm_apply_same (by omega : 1 ≤ k) ⟨0, by omega⟩ i q
      have hβ0 : splitHeadEquiv hm1 (s, tail) (em 0) = s := by
        simp [splitHeadEquiv, h0]
      rw [hα0, hβ0]
      simp [φ, h0]
    rw [hhead]
    by_cases htail : tail = tail₀
    · subst htail
      simp only [↓reduceIte]
      have hprod1 : (∏ j' : Fin (m - 1),
          MvPolynomial.aeval (fun x => Sum.elim (C (R := F)) X (φ x))
            ((X (Sum.inr (em j'.succ, α (Fin.castLE hm (em j'.succ)),
              splitHeadEquiv hm1 (s, tail₀) (em j'.succ)))) :
              MvPolynomial (TuckerInput k m N) F)) = 1 := by
        refine Finset.prod_eq_one fun j' _ => ?_
        have hne : (em j'.succ).val ≠ 0 := by simp [em]
        have hβ : splitHeadEquiv hm1 (s, tail₀) (em j'.succ) = α (Fin.castLE hm (em j'.succ)) := by
          simp only [splitHeadEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte, tail₀]
          exact congrArg α (Fin.ext (by simp [em]))
        simp [φ, hne, hβ]
      have hT : MvPolynomial.aeval (fun x => Sum.elim (C (R := F)) X (φ x))
          ((X (Sum.inl (replacePrefix α (splitHeadEquiv hm1 (s, tail₀))))) :
            MvPolynomial (TuckerInput k m N) F) = X (Sum.inr (s, q)) := by
        rw [replacePrefix_eq_update hm1 hm α s]
        have hupd : Function.update α ⟨0, by omega⟩ s = e.symm (s, q) :=
          modeEquiv_symm_update_self (by omega : 1 ≤ k) ⟨0, by omega⟩ i s q
        simp [φ, α, hupd]
      rw [hprod1, mul_one, hT]
    · simp only [htail, ↓reduceIte]
      have hex : ∃ j' : Fin (m - 1), tail j' ≠ tail₀ j' := by
        by_contra h
        push Not at h
        exact htail (funext h)
      obtain ⟨j', hj'⟩ := hex
      have hprod0 : (∏ x : Fin (m - 1),
          MvPolynomial.aeval (fun x => Sum.elim (C (R := F)) X (φ x))
            ((X (Sum.inr (em x.succ, α (Fin.castLE hm (em x.succ)),
              splitHeadEquiv hm1 (s, tail) (em x.succ)))) :
              MvPolynomial (TuckerInput k m N) F)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j') ?_
        have hne : (em j'.succ).val ≠ 0 := by simp [em]
        have hneq : α (Fin.castLE hm (em j'.succ)) ≠ splitHeadEquiv hm1 (s, tail) (em j'.succ) := by
          simp only [splitHeadEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte]
          intro heq
          apply hj'
          have h1 : α (Fin.castLE hm (em j'.succ)) = tail₀ j' := by
            simp only [tail₀]
            exact congrArg α (Fin.ext (by simp [em]))
          have h2 : tail ⟨(em j'.succ).val - 1, by omega⟩ = tail j' :=
            congrArg tail (Fin.ext (by simp [em]))
          exact ((h1.symm.trans heq).trans h2).symm
        simp [φ, hne, hneq]
      rw [hprod0, mul_zero, zero_mul]
  trans ∑ tail : Fin (m - 1) → Fin N,
    (if tail = tail₀ then (X (Sum.inl (i, s)) * X (Sum.inr (s, q)) :
      MvPolynomial (MatrixInput N N (N ^ (k - 1))) F) else 0)
  · refine Finset.sum_congr rfl fun tail _ => hterm tail
  · rw [Finset.sum_ite_eq' Finset.univ tail₀ _]
    simp only [Finset.mem_univ, ↓reduceIte]

/-- Lower bound: admissible Tucker exponents yield admissible matrix multiplication exponents. -/
lemma formalAdmissible_of_tuckerAdmissible {F : Type*} [Field F] {k m : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (_hm : m ≤ k) {τ : ℝ}
    (h : TuckerAdmissibleExponent F k m τ) :
    FormalAdmissibleExponent F 1 1 ((k : ℝ) - 1) τ := by
  rw [formalAdmissibleExponent_swap23]
  obtain ⟨hm', h⟩ := h
  intro ε hε
  obtain ⟨C, hC, hN⟩ := h ε hε
  refine ⟨C, hC, fun N hN1 => ?_⟩
  obtain ⟨P, hP, hPcost⟩ := hN N hN1
  have hsp := specializeTucker_correct hk hm1 hm' P hP
  let Q := specializeTucker hk hm1 hm' P
  have hw1 : wireDimension N (1 : ℝ) = N := by simpa using wireDimension_nat N 1
  have hwk : wireDimension N ((k : ℝ) - 1) = N ^ (k - 1) := by
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    rw [← hksub]
    exact wireDimension_nat N (k - 1)
  refine ⟨castMatrixAlgorithm hw1.symm hw1.symm hwk.symm Q,
    castMatrixAlgorithm_correct hw1.symm hw1.symm hwk.symm Q hsp.1, ?_⟩
  rw [castMatrixAlgorithm_cost hw1.symm hw1.symm hwk.symm Q, hsp.2]
  exact hPcost

/-! ## Exact Tucker Exponent Theorems -/

/-- Equivalence of admissible exponent sets for Tucker contraction and `(1, 1, k - 1)` rectangular
matrix multiplication. -/
theorem tuckerAdmissible_iff {F : Type*} [Field F] {k m : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k) (τ : ℝ) :
    TuckerAdmissibleExponent F k m τ ↔ FormalAdmissibleExponent F 1 1 ((k : ℝ) - 1) τ :=
  ⟨formalAdmissible_of_tuckerAdmissible hk hm1 hm, tuckerAdmissible_of_formalAdmissible hk hm1 hm⟩

/-- Exact identity `tuckerExponent F k m = formalOmega F 1 1 (k - 1)`. -/
theorem tuckerExponent_eq_formalOmega {F : Type*} [Field F] {k m : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k) :
    tuckerExponent F k m = formalOmega F 1 1 ((k : ℝ) - 1) := by
  unfold tuckerExponent formalOmega
  congr 1
  ext τ
  exact tuckerAdmissible_iff hk hm1 hm τ

/-- Upper bound `tuckerExponent F k m ≤ formalOmega F 1 1 (k - 1)`. -/
theorem tuckerExponent_le (F : Type*) [Field F] {k m : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k) :
    tuckerExponent F k m ≤ formalOmega F 1 1 ((k : ℝ) - 1) :=
  le_of_eq (tuckerExponent_eq_formalOmega hk hm1 hm)

/-- Lower bound `formalOmega F 1 1 (k - 1) ≤ tuckerExponent F k m`. -/
theorem le_tuckerExponent (F : Type*) [Field F] {k m : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k) :
    formalOmega F 1 1 ((k : ℝ) - 1) ≤ tuckerExponent F k m :=
  le_of_eq (tuckerExponent_eq_formalOmega hk hm1 hm).symm

universe u

/-- Exact arithmetic circuit exponent for $k$-mode Tucker contraction over any field $F$:
$$\tau_k(F) = k + \frac{1}{4(k - 1)} \qquad \forall k \ge 2,\; 1 \le m \le k.$$ -/
theorem tucker_exponent_eq (h_rect : RectangularExponentFormula.{u})
    (F : Type u) [Field F] {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k) :
    tuckerExponent F k m = (k : ℝ) + 1 / (4 * ((k : ℝ) - 1)) := by
  rw [tuckerExponent_eq_formalOmega hk hm1 hm, h_rect F 1 1 ((k : ℝ) - 1)]
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hA : max (1 : ℝ) 0 = 1 := by norm_num
  have hC : max ((k : ℝ) - 1) 0 = (k : ℝ) - 1 := max_eq_left (by linarith)
  have hx : max (1 : ℝ) (max 1 ((k : ℝ) - 1)) = (k : ℝ) - 1 := by
    rw [max_eq_right hc_ge, max_eq_right hc_ge]
  have hz : min (1 : ℝ) (min 1 ((k : ℝ) - 1)) = 1 := by
    rw [min_eq_left hc_ge, min_self]
  dsimp only
  rw [hA, hC, hx, hz]
  have hy : 1 + 1 + ((k : ℝ) - 1) - ((k : ℝ) - 1) - 1 = 1 := by ring
  rw [hy]
  have hnum : ((k : ℝ) - 1 + 1) * 1 - ((k : ℝ) - 1) * 1 = 1 := by ring
  rw [hnum, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  ring

/-- Concrete Tucker exponent for $k = 2$ (matrix-matrix-matrix multiplication): $\tau_2(F) = 9/4$. -/
theorem tucker_exponent_two (h_rect : RectangularExponentFormula.{u})
    (F : Type u) [Field F] {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 2) :
    tuckerExponent F 2 m = 9 / 4 := by
  rw [tucker_exponent_eq h_rect F (by omega : 2 ≤ 2) hm1 hm]
  norm_num

/-- Concrete Tucker exponent for $k = 3$ (3-mode Tucker contraction): $\tau_3(F) = 25/8$. -/
theorem tucker_exponent_three (h_rect : RectangularExponentFormula.{u})
    (F : Type u) [Field F] {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 3) :
    tuckerExponent F 3 m = 25 / 8 := by
  rw [tucker_exponent_eq h_rect F (by omega : 2 ≤ 3) hm1 hm]
  norm_num

/-- Concrete Tucker exponent for $k = 4$ (4-mode Tucker contraction): $\tau_4(F) = 49/12$. -/
theorem tucker_exponent_four (h_rect : RectangularExponentFormula.{u})
    (F : Type u) [Field F] {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 4) :
    tuckerExponent F 4 m = 49 / 12 := by
  rw [tucker_exponent_eq h_rect F (by omega : 2 ≤ 4) hm1 hm]
  norm_num

end

end TensorConsequences.TuckerExponent
