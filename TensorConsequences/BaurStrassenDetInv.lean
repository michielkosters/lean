module

public import Mathlib
public import TensorConsequences.TuckerExponent

@[expose] public section

/-!
# Exact Complexity Exponents for Determinant, Inversion, and Linear Solving

Over every field `F`, assuming OpenAI's square matrix multiplication exponent
`SquareExponentFormula` ($\omega(F) = 9/4$, `OAI.MatrixExponent.square_exponent`,
which also follows from `OAI.RectangularExponentFormula`), this module proves the exact
two-sided complexity exponents:

$$\omega_{\mathrm{inv}}(F) = \omega_{\mathrm{solve}}(F) = \omega_{\det}(F) = \frac{9}{4}.$$

## Overview of the Proof

1. **Straight-Line Programs with Division (`DivProgram`)**:
   Models arithmetic circuits with `{+, -, *, /}` over `F`, evaluated over the rational
   function field `FractionRing (MvPolynomial Input F)` with an explicit `NoDivZero`
   condition enforcing that every division gate has a nonzero denominator rational function.
   - `InvAlgorithm F n`: computes $X^{-1}$ for a generic $n \times n$ matrix $X$.
   - `SolveAlgorithm F n`: computes $A^{-1} B$ (solving $A X = B$) for generic $n \times n$
     matrices $A, B$.
   - `DetAlgorithm F n`: computes $\det(X)$ for a generic $n \times n$ matrix $X$.
2. **Upper Bounds ($\le \omega(F)$)** (Strassen 1969):
   - Block $2^k \times 2^k$ Schur-complement recursion computing $(A^{-1}, \det(A))$ using
     `OAI.MatrixAlgorithm` for block multiplications, padded to arbitrary $N \times N$ via
     $\mathrm{diag}(A, I_{2^k - N})$ (whose leading principal minors are all nonzero).
   - Gives `omegaInv F ≤ omega F`, `omegaDet F ≤ omega F`, and `omegaSolve F ≤ omega F`.
3. **Baur–Strassen (1983) Reverse-Mode Differentiation**:
   - Compiles any `DivProgram` of cost $S$ and multiplicative/division cost $M$ into a
     `DivProgram` of cost $\le 5 S$ and multiplicative/division cost $\le 3 M$ computing
     all partial derivatives $\partial f / \partial X_i$ simultaneously.
   - Applied to `DetAlgorithm F n`, yields $\partial \det(X) / \partial X_{ij} = \mathrm{adj}(X)_{ji}$
     in every characteristic (including $\mathrm{char}(F) = 2$), giving `InvAlgorithm F n`
     and `omegaInv F ≤ omegaDet F`.
4. **Lower Bounds ($\ge \omega(F)$)** (Strassen 1973 degree-2 division elimination):
   - Embeds $N_0 \times N_0$ matrix multiplication into $3N_0 \times 3N_0$ inversion/solving
     via $C_0 + t_1 E_{01}(A) + t_2 E_{12}(B)$ at a generic invertible point $C_0$ over a
     finite extension $K / F$ avoiding all denominator polynomials.
   - Evaluates the `DivProgram` in the bidegree-$(1, 1)$ truncated algebra `Jet K N₀`,
     eliminating divisions and extracting a rank $\le 3 S$ tensor decomposition of
     $\langle N_0, N_0, N_0 \rangle$ over $K$.
   - Recursive tensor-power matrix multiplication over $K$ and finite-dimensional basis
     descent to $F$ yield `omega F ≤ omegaInv F` and `omega F ≤ omegaSolve F`.
-/

namespace TensorConsequences.BaurStrassenDetInv

open scoped BigOperators Matrix
open MvPolynomial
open TensorConsequences.TuckerExponent

/-! ## 1. Straight-Line Programs with Division (`DivProgram`) -/

section DivProgramDefs

/-- An arithmetic gate with field constants, inputs, and `{+, -, *, /}`. -/
inductive DivGate (F Input Register : Type*) where
  | constant : F → DivGate F Input Register
  | input : Input → DivGate F Input Register
  | add : Register → Register → DivGate F Input Register
  | sub : Register → Register → DivGate F Input Register
  | mul : Register → Register → DivGate F Input Register
  | div : Register → Register → DivGate F Input Register

namespace DivGate

variable {F Input Register : Type*}

/-- Total arithmetic operation cost (`+`, `-`, `*`, `/` each cost 1; constants/inputs cost 0). -/
def cost : DivGate F Input Register → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add _ _ => 1
  | .sub _ _ => 1
  | .mul _ _ => 1
  | .div _ _ => 1

/-- Non-scalar multiplication and division cost (`*`, `/` each cost 1). -/
def mulDivCost : DivGate F Input Register → ℕ
  | .mul _ _ => 1
  | .div _ _ => 1
  | _ => 0

lemma mulDivCost_le_cost (g : DivGate F Input Register) : g.mulDivCost ≤ g.cost := by
  cases g <;> simp [mulDivCost, cost]

/-- Reindex register references inside a gate. -/
def reindex {R S : Type*} (f : R → S) : DivGate F Input R → DivGate F Input S
  | .constant c => .constant c
  | .input i => .input i
  | .add a b => .add (f a) (f b)
  | .sub a b => .sub (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .div a b => .div (f a) (f b)

lemma reindex_cost {R S : Type*} (f : R → S) (g : DivGate F Input R) :
    (g.reindex f).cost = g.cost := by
  cases g <;> rfl

lemma reindex_mulDivCost {R S : Type*} (f : R → S) (g : DivGate F Input R) :
    (g.reindex f).mulDivCost = g.mulDivCost := by
  cases g <;> rfl

end DivGate

/-- A topologically ordered straight-line program with division, indexed by `snoc`
so existing register indices `0 .. r-1` never shift when new gates are appended. -/
inductive DivProgram (F Input : Type*) : ℕ → Type _ where
  | nil : DivProgram F Input 0
  | snoc {r : ℕ} : DivProgram F Input r → DivGate F Input (Fin r) → DivProgram F Input (r + 1)

namespace DivProgram

variable {F Input : Type*}

/-- Total arithmetic gate cost of a `DivProgram`. -/
def cost : {r : ℕ} → DivProgram F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc p g => p.cost + g.cost

/-- Total multiplication and division gate cost of a `DivProgram`. -/
def mulDivCost : {r : ℕ} → DivProgram F Input r → ℕ
  | 0, .nil => 0
  | _ + 1, .snoc p g => p.mulDivCost + g.mulDivCost

lemma mulDivCost_le_cost : {r : ℕ} → (p : DivProgram F Input r) → p.mulDivCost ≤ p.cost
  | 0, .nil => le_rfl
  | _ + 1, .snoc p g => Nat.add_le_add (mulDivCost_le_cost p) g.mulDivCost_le_cost

/-- Predicate asserting that a `DivProgram` contains no division gates. -/
def IsDivFree : {r : ℕ} → DivProgram F Input r → Prop
  | 0, .nil => True
  | _ + 1, .snoc p g => p.IsDivFree ∧ ∀ a b, g ≠ .div a b

/-- Evaluate a single `DivGate` in any field `K`. -/
def evalGate {K : Type*} [Field K] (scalar : F → K) (input : Input → K) {r : ℕ}
    (v : Fin r → K) : DivGate F Input (Fin r) → K
  | .constant c => scalar c
  | .input i => input i
  | .add a b => v a + v b
  | .sub a b => v a - v b
  | .mul a b => v a * v b
  | .div a b => v a / v b

/-- Evaluate all registers of a `DivProgram` in any field `K`. -/
def eval {K : Type*} [Field K] (scalar : F → K) (input : Input → K) :
    {r : ℕ} → DivProgram F Input r → Fin r → K
  | _, .nil => Fin.elim0
  | _, .snoc p g =>
    let v := p.eval scalar input
    Fin.lastCases (evalGate scalar input v g) v

/-- No-division-by-zero invariant for evaluating a `DivProgram` in field `K`. -/
def NoDivZeroOn {K : Type*} [Field K] (scalar : F → K) (input : Input → K) :
    {r : ℕ} → DivProgram F Input r → Prop
  | _, .nil => True
  | _, .snoc p g =>
    p.NoDivZeroOn scalar input ∧
      match g with
      | .div _ b => p.eval scalar input b ≠ 0
      | _ => True

lemma noDivZeroOn_of_isDivFree {K : Type*} [Field K] (scalar : F → K) (input : Input → K) :
    {r : ℕ} → (p : DivProgram F Input r) → p.IsDivFree → p.NoDivZeroOn scalar input
  | 0, .nil, _ => trivial
  | _ + 1, .snoc p g, hpg => by
    simp only [IsDivFree] at hpg
    refine ⟨noDivZeroOn_of_isDivFree scalar input p hpg.1, ?_⟩
    cases g with
    | div a b => exact absurd rfl (hpg.2 a b)
    | constant _ | input _ | add _ _ | sub _ _ | mul _ _ => trivial

/-- Ring evaluation of a `DivProgram` (returning `0` on `.div` gates; agrees with
`eval` and `toOAIProgram` whenever `IsDivFree` holds). -/
def evalRing {A : Type*} [CommRing A] (scalar : F → A) (input : Input → A) :
    {r : ℕ} → DivProgram F Input r → Fin r → A
  | _, .nil => Fin.elim0
  | _, .snoc p g =>
    let v := p.evalRing scalar input
    let val := match g with
      | .constant c => scalar c
      | .input i => input i
      | .add a b => v a + v b
      | .sub a b => v a - v b
      | .mul a b => v a * v b
      | .div _ _ => 0
    Fin.lastCases val v

lemma eval_eq_evalRing {K : Type*} [Field K] (scalar : F → K) (input : Input → K) :
    {r : ℕ} → (p : DivProgram F Input r) → p.IsDivFree →
      p.eval scalar input = p.evalRing scalar input
  | 0, .nil, _ => funext fun u => u.elim0
  | _ + 1, .snoc p g, hpg => by
    have hp : p.IsDivFree := hpg.1
    have hg : ∀ a b, g ≠ .div a b := hpg.2
    have ih := eval_eq_evalRing scalar input p hp
    funext idx
    refine Fin.lastCases ?_ (fun j => ?_) idx
    · simp only [eval, evalRing, Fin.lastCases_last]
      cases g with
      | constant c => rfl
      | input i => rfl
      | add a b => simp [evalGate, ih]
      | sub a b => simp [evalGate, ih]
      | mul a b => simp [evalGate, ih]
      | div a b => exact absurd rfl (hg a b)
    · simp only [eval, evalRing, Fin.lastCases_castSucc]
      exact congrFun ih j

end DivProgram

/-- The generic rational function field over `F` in variables `I`. -/
abbrev RatFunc (F I : Type*) [Field F] := FractionRing (MvPolynomial I F)

section GenericRatFunc

variable {F I : Type*} [Field F]

/-- Constant scalar map into `RatFunc F I`. -/
noncomputable def genericScalar : F →+* RatFunc F I :=
  (algebraMap (MvPolynomial I F) (RatFunc F I)).comp MvPolynomial.C

/-- Indeterminate input map into `RatFunc F I`. -/
noncomputable def genericInput (i : I) : RatFunc F I :=
  algebraMap (MvPolynomial I F) (RatFunc F I) (MvPolynomial.X i)

/-- Generic rational function value of each register in a `DivProgram`. -/
noncomputable def DivProgram.genericVal {r : ℕ} (p : DivProgram F I r) : Fin r → RatFunc F I :=
  p.eval genericScalar genericInput

/-- Generic no-division-by-zero condition in `RatFunc F I`. -/
def DivProgram.NoDivZero {r : ℕ} (p : DivProgram F I r) : Prop :=
  p.NoDivZeroOn genericScalar genericInput

end GenericRatFunc

end DivProgramDefs

/-! ## 2. `DivProgram` Combinators and Conversion to/from `OAI.Program` -/

section DivProgramCombinators

section AppendAndLink

variable {F I I₁ I₂ : Type*}

/-- Append `q` after `p` (sharing input type `I`). -/
def DivProgram.append {r₁ : ℕ} (p : DivProgram F I r₁) :
    {r₂ : ℕ} → DivProgram F I r₂ → DivProgram F I (r₁ + r₂)
  | 0, .nil => p
  | _, .snoc q g => .snoc (p.append q) (g.reindex (Fin.natAdd r₁))

lemma DivProgram.append_cost {r₁ : ℕ} (p : DivProgram F I r₁) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → (p.append q).cost = p.cost + q.cost
  | 0, .nil => rfl
  | _, .snoc q g => by
    simp only [append, cost, append_cost p q, DivGate.reindex_cost]
    omega

lemma DivProgram.append_mulDivCost {r₁ : ℕ} (p : DivProgram F I r₁) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → (p.append q).mulDivCost = p.mulDivCost + q.mulDivCost
  | 0, .nil => rfl
  | _, .snoc q g => by
    simp only [append, mulDivCost, append_mulDivCost p q, DivGate.reindex_mulDivCost]
    omega

lemma DivProgram.append_isDivFree {r₁ : ℕ} (p : DivProgram F I r₁) (hp : p.IsDivFree) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → q.IsDivFree → (p.append q).IsDivFree
  | 0, .nil, _ => hp
  | _, .snoc q g, hqg => by
    simp only [IsDivFree] at hqg ⊢
    refine ⟨append_isDivFree p hp q hqg.1, fun a b => ?_⟩
    cases g with
    | div _ _ => exact absurd rfl (hqg.2 _ _)
    | constant _ | input _ | add _ _ | sub _ _ | mul _ _ => simp [DivGate.reindex]

lemma DivProgram.eval_append_left {K : Type*} [Field K] (s : F → K) (x : I → K)
    {r₁ : ℕ} (p : DivProgram F I r₁) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → (u : Fin r₁) →
      (p.append q).eval s x (Fin.castAdd r₂ u) = p.eval s x u
  | 0, .nil, u => rfl
  | _, .snoc q g, u => by
    simp only [append, eval, ← Fin.castSucc_castAdd, Fin.lastCases_castSucc]
    exact eval_append_left s x p q u

lemma DivProgram.eval_append_right {K : Type*} [Field K] (s : F → K) (x : I → K)
    {r₁ : ℕ} (p : DivProgram F I r₁) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → (u : Fin r₂) →
      (p.append q).eval s x (Fin.natAdd r₁ u) = q.eval s x u
  | 0, .nil, u => Fin.elim0 u
  | _, .snoc q g, u => by
    refine Fin.lastCases ?_ (fun j => ?_) u
    · simp only [append, eval, Fin.natAdd_last, Fin.lastCases_last]
      have hreg : ∀ v : Fin _, (p.append q).eval s x (Fin.natAdd r₁ v) = q.eval s x v :=
        eval_append_right s x p q
      cases g with
      | constant c => simp [evalGate, DivGate.reindex]
      | input i => simp [evalGate, DivGate.reindex]
      | add a b => simp [evalGate, DivGate.reindex, hreg]
      | sub a b => simp [evalGate, DivGate.reindex, hreg]
      | mul a b => simp [evalGate, DivGate.reindex, hreg]
      | div a b => simp [evalGate, DivGate.reindex, hreg]
    · simp only [append, eval, Fin.natAdd_castSucc, Fin.lastCases_castSucc]
      exact eval_append_right s x p q j

lemma DivProgram.noDivZeroOn_append {K : Type*} [Field K] (s : F → K) (x : I → K)
    {r₁ : ℕ} (p : DivProgram F I r₁) (hp : p.NoDivZeroOn s x) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → q.NoDivZeroOn s x →
      (p.append q).NoDivZeroOn s x
  | 0, .nil, _ => hp
  | _, .snoc q g, hqg => by
    simp only [NoDivZeroOn] at hqg ⊢
    refine ⟨noDivZeroOn_append s x p hp q hqg.1, ?_⟩
    cases g with
    | div a b =>
      simp only [DivGate.reindex]
      rw [eval_append_right s x p q b]
      exact hqg.2
    | constant _ | input _ | add _ _ | sub _ _ | mul _ _ =>
      simp [DivGate.reindex]

/-- Translate a gate of `q` using a linker `link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)` and register map `ref`.
Reading an input linked to a base register emits a zero-cost dummy constant gate and
redirects `linkRef` to the base register. -/
def linkGate [Zero F] {r₁ r₂ : ℕ} (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁))
    (ref : Fin r₂ → Fin (r₁ + r₂)) :
    DivGate F I₁ (Fin r₂) → DivGate F I₂ (Fin (r₁ + r₂))
  | .constant c => .constant c
  | .input i => match link i with
    | .inl c => .constant c
    | .inr (.inl j) => .input j
    | .inr (.inr _) => .constant 0
  | .add a b => .add (ref a) (ref b)
  | .sub a b => .sub (ref a) (ref b)
  | .mul a b => .mul (ref a) (ref b)
  | .div a b => .div (ref a) (ref b)

lemma linkGate_cost [Zero F] {r₁ r₂ : ℕ} (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁))
    (ref : Fin r₂ → Fin (r₁ + r₂)) (g : DivGate F I₁ (Fin r₂)) :
    (linkGate link ref g).cost = g.cost := by
  cases g with
  | input i =>
    cases h : link i with
    | inl _ => simp [linkGate, h, DivGate.cost]
    | inr x => cases x <;> simp [linkGate, h, DivGate.cost]
  | constant _ | add _ _ | sub _ _ | mul _ _ | div _ _ => rfl

lemma linkGate_mulDivCost [Zero F] {r₁ r₂ : ℕ} (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁))
    (ref : Fin r₂ → Fin (r₁ + r₂)) (g : DivGate F I₁ (Fin r₂)) :
    (linkGate link ref g).mulDivCost = g.mulDivCost := by
  cases g with
  | input i =>
    cases h : link i with
    | inl _ => simp [linkGate, h, DivGate.mulDivCost]
    | inr x => cases x <;> simp [linkGate, h, DivGate.mulDivCost]
  | constant _ | add _ _ | sub _ _ | mul _ _ | div _ _ => rfl

/-- Register map for `linkProgram`: maps each logical register of `q` to its physical
register in `linkProgram base link q`. -/
def linkRef (r₁ : ℕ) (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → DivProgram F I₁ r₂ → Fin r₂ → Fin (r₁ + r₂)
  | 0, .nil => Fin.elim0
  | s + 1, .snoc q g =>
    Fin.lastCases
      (match g with
      | .input i => match link i with
        | .inr (.inr u) => Fin.castAdd (s + 1) u
        | _ => Fin.last (r₁ + s)
      | _ => Fin.last (r₁ + s))
      (fun j => (linkRef r₁ link q j).castSucc)

/-- Sequentially link `q` onto `base`, wiring `q`'s inputs to constants, outer inputs, or
existing registers of `base` with zero extra gate cost. -/
def linkProgram [Zero F] {r₁ : ℕ} (base : DivProgram F I₂ r₁)
    (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → DivProgram F I₁ r₂ → DivProgram F I₂ (r₁ + r₂)
  | 0, .nil => base
  | _ + 1, .snoc q g =>
    .snoc (linkProgram base link q) (linkGate link (linkRef r₁ link q) g)

lemma linkProgram_cost [Zero F] {r₁ : ℕ} (base : DivProgram F I₂ r₁)
    (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) →
      (linkProgram base link q).cost = base.cost + q.cost
  | 0, .nil => rfl
  | _ + 1, .snoc q g => by
    simp only [linkProgram, DivProgram.cost, linkProgram_cost base link q, linkGate_cost]
    omega

lemma linkProgram_mulDivCost [Zero F] {r₁ : ℕ} (base : DivProgram F I₂ r₁)
    (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) →
      (linkProgram base link q).mulDivCost = base.mulDivCost + q.mulDivCost
  | 0, .nil => rfl
  | _ + 1, .snoc q g => by
    simp only [linkProgram, DivProgram.mulDivCost, linkProgram_mulDivCost base link q,
      linkGate_mulDivCost]
    omega

lemma linkProgram_isDivFree [Zero F] {r₁ : ℕ} (base : DivProgram F I₂ r₁)
    (hb : base.IsDivFree) (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) → q.IsDivFree →
      (linkProgram base link q).IsDivFree
  | 0, .nil, _ => hb
  | _ + 1, .snoc q g, hqg => by
    simp only [DivProgram.IsDivFree] at hqg ⊢
    refine ⟨linkProgram_isDivFree base hb link q hqg.1, fun a b => ?_⟩
    cases g with
    | div _ _ => exact absurd rfl (hqg.2 _ _)
    | constant _ => simp [linkGate]
    | input i =>
      cases h : link i with
      | inl _ => simp [linkGate, h]
      | inr x => cases x <;> simp [linkGate, h]
    | add _ _ | sub _ _ | mul _ _ => simp [linkGate]

/-- Interpret a linker `I₁ → F ⊕ (I₂ ⊕ Fin r₁)` in a field `K`. -/
def evalLink {K : Type*} [Field K] (s : F → K) (x : I₂ → K) {r₁ : ℕ}
    (base : DivProgram F I₂ r₁) (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) (i : I₁) : K :=
  match link i with
  | .inl c => s c
  | .inr (.inl j) => x j
  | .inr (.inr u) => base.eval s x u

lemma eval_linkProgram_castAdd [Zero F] {K : Type*} [Field K] (s : F → K) (x : I₂ → K)
    {r₁ : ℕ} (base : DivProgram F I₂ r₁) (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) → (u : Fin r₁) →
      (linkProgram base link q).eval s x (Fin.castAdd r₂ u) = base.eval s x u
  | 0, .nil, u => rfl
  | _ + 1, .snoc q g, u => by
    simp only [linkProgram, DivProgram.eval, ← Fin.castSucc_castAdd, Fin.lastCases_castSucc]
    exact eval_linkProgram_castAdd s x base link q u

lemma eval_linkProgram_linkRef [Zero F] {K : Type*} [Field K] (s : F → K) (x : I₂ → K)
    {r₁ : ℕ} (base : DivProgram F I₂ r₁) (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) → (idx : Fin r₂) →
      (linkProgram base link q).eval s x (linkRef r₁ link q idx) =
        q.eval s (evalLink s x base link) idx
  | 0, .nil, idx => Fin.elim0 idx
  | m + 1, .snoc q g, idx => by
    refine Fin.lastCases ?_ (fun j => ?_) idx
    · unfold linkRef
      simp only [Fin.lastCases_last]
      cases g with
      | constant c =>
        simp [linkProgram, linkGate, DivProgram.eval, DivProgram.evalGate]
      | input i =>
        cases hlink : link i with
        | inl c =>
          simp [linkProgram, linkGate, hlink, DivProgram.eval, DivProgram.evalGate, evalLink]
        | inr y =>
          cases y with
          | inl j =>
            simp [linkProgram, linkGate, hlink, DivProgram.eval, DivProgram.evalGate, evalLink]
          | inr u =>
            simp only [linkProgram, DivProgram.eval, DivProgram.evalGate, evalLink, hlink,
              Fin.lastCases_last]
            have hcast : Fin.castAdd (m + 1) u = (Fin.castAdd m u).castSucc := Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]
            exact eval_linkProgram_castAdd s x base link q u
      | add a b =>
        simp [linkProgram, linkGate, DivProgram.eval, DivProgram.evalGate,
          eval_linkProgram_linkRef s x base link q]
      | sub a b =>
        simp [linkProgram, linkGate, DivProgram.eval, DivProgram.evalGate,
          eval_linkProgram_linkRef s x base link q]
      | mul a b =>
        simp [linkProgram, linkGate, DivProgram.eval, DivProgram.evalGate,
          eval_linkProgram_linkRef s x base link q]
      | div a b =>
        simp [linkProgram, linkGate, DivProgram.eval, DivProgram.evalGate,
          eval_linkProgram_linkRef s x base link q]
    · unfold linkRef
      simp only [linkProgram, DivProgram.eval, Fin.lastCases_castSucc]
      exact eval_linkProgram_linkRef s x base link q j

lemma noDivZeroOn_linkProgram [Zero F] {K : Type*} [Field K] (s : F → K) (x : I₂ → K)
    {r₁ : ℕ} (base : DivProgram F I₂ r₁) (hb : base.NoDivZeroOn s x)
    (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) →
      q.NoDivZeroOn s (evalLink s x base link) →
      (linkProgram base link q).NoDivZeroOn s x
  | 0, .nil, _ => hb
  | _ + 1, .snoc q g, hqg => by
    simp only [DivProgram.NoDivZeroOn] at hqg ⊢
    refine ⟨noDivZeroOn_linkProgram s x base hb link q hqg.1, ?_⟩
    cases g with
    | div a b =>
      simp only [linkGate]
      rw [eval_linkProgram_linkRef s x base link q b]
      exact hqg.2
    | constant _ => simp [linkGate]
    | input i =>
      cases h : link i with
      | inl _ => simp [linkGate, h]
      | inr y => cases y <;> simp [linkGate, h]
    | add _ _ | sub _ _ | mul _ _ => simp [linkGate]

end AppendAndLink

section OAIProgramConversions

variable {F I : Type*}

/-- Translate an `OAI.Gate` into a `DivGate` with register reindexing `f`. -/
def oaiGateToDiv {R S : Type*} (f : R → S) : OAI.Gate F I R → DivGate F I S
  | .constant c => .constant c
  | .input i => .input i
  | .add a b => .add (f a) (f b)
  | .sub a b => .sub (f a) (f b)
  | .mul a b => .mul (f a) (f b)

lemma oaiGateToDiv_cost {R S : Type*} (f : R → S) (g : OAI.Gate F I R) :
    (oaiGateToDiv f g).cost = g.cost := by
  cases g <;> rfl

/-- Convert an `OAI.Program` (reverse-indexed via `step`) into a division-free
`DivProgram` (forward-indexed via `snoc`), reversing register indices `u ↦ u.rev`. -/
def ofOAIProgram : {r : ℕ} → OAI.Program F I r → DivProgram F I r
  | 0, .nil => .nil
  | _ + 1, .step p g => .snoc (ofOAIProgram p) (oaiGateToDiv Fin.rev g)

lemma ofOAIProgram_cost : {r : ℕ} → (p : OAI.Program F I r) → (ofOAIProgram p).cost = p.cost
  | 0, .nil => rfl
  | _ + 1, .step p g => by
    simp only [ofOAIProgram, DivProgram.cost, OAI.Program.cost, ofOAIProgram_cost p,
      oaiGateToDiv_cost]

lemma ofOAIProgram_isDivFree : {r : ℕ} → (p : OAI.Program F I r) → (ofOAIProgram p).IsDivFree
  | 0, .nil => trivial
  | _ + 1, .step p g => by
    refine ⟨ofOAIProgram_isDivFree p, fun a b => ?_⟩
    cases g <;> simp [oaiGateToDiv]

lemma ofOAIProgram_eval [Field F] {K : Type*} [Field K] (s : F →+* K) (x : I → K) :
    {r : ℕ} → (p : OAI.Program F I r) → (u : Fin r) →
      (ofOAIProgram p).eval s x u.rev = MvPolynomial.eval₂ s x (OAI.registerPolynomial p u)
  | 0, .nil, u => Fin.elim0 u
  | r + 1, .step p g, u => by
    refine Fin.cases ?_ (fun j => ?_) u
    · simp only [Fin.rev_zero, ofOAIProgram, DivProgram.eval, Fin.lastCases_last,
        OAI.registerPolynomial, Fin.cases_zero]
      cases g with
      | constant c => simp [oaiGateToDiv, DivProgram.evalGate, OAI.gatePolynomial]
      | input i => simp [oaiGateToDiv, DivProgram.evalGate, OAI.gatePolynomial]
      | add a b =>
        simp [oaiGateToDiv, DivProgram.evalGate, OAI.gatePolynomial,
          ofOAIProgram_eval s x p a, ofOAIProgram_eval s x p b]
      | sub a b =>
        simp [oaiGateToDiv, DivProgram.evalGate, OAI.gatePolynomial,
          ofOAIProgram_eval s x p a, ofOAIProgram_eval s x p b]
      | mul a b =>
        simp [oaiGateToDiv, DivProgram.evalGate, OAI.gatePolynomial,
          ofOAIProgram_eval s x p a, ofOAIProgram_eval s x p b]
    · simp only [Fin.rev_succ, ofOAIProgram, DivProgram.eval, Fin.lastCases_castSucc,
        OAI.registerPolynomial, Fin.cases_succ]
      exact ofOAIProgram_eval s x p j

/-- Convert a division-free `DivGate` to an `OAI.Gate` with register reindexing `f`. -/
def divGateToOAI {R S : Type*} (f : R → S) :
    (g : DivGate F I R) → (∀ a b, g ≠ .div a b) → OAI.Gate F I S
  | .constant c, _ => .constant c
  | .input i, _ => .input i
  | .add a b, _ => .add (f a) (f b)
  | .sub a b, _ => .sub (f a) (f b)
  | .mul a b, _ => .mul (f a) (f b)
  | .div a b, h => absurd rfl (h a b)

lemma divGateToOAI_cost {R S : Type*} (f : R → S)
    (g : DivGate F I R) (hg : ∀ a b, g ≠ .div a b) :
    (divGateToOAI f g hg).cost = g.cost := by
  cases g with
  | div a b => exact absurd rfl (hg a b)
  | constant _ | input _ | add _ _ | sub _ _ | mul _ _ => rfl

/-- Convert a division-free `DivProgram` into an `OAI.Program`. -/
def toOAIProgram : {r : ℕ} → (p : DivProgram F I r) → p.IsDivFree → OAI.Program F I r
  | 0, .nil, _ => .nil
  | _ + 1, .snoc p g, hpg => .step (toOAIProgram p hpg.1) (divGateToOAI Fin.rev g hpg.2)

lemma toOAIProgram_cost :
    {r : ℕ} → (p : DivProgram F I r) → (hp : p.IsDivFree) →
      (toOAIProgram p hp).cost = p.cost
  | 0, .nil, _ => rfl
  | _ + 1, .snoc p g, hpg => by
    simp only [toOAIProgram, OAI.Program.cost, DivProgram.cost, toOAIProgram_cost p hpg.1,
      divGateToOAI_cost]

lemma toOAIProgram_registerPolynomial [CommRing F] :
    {r : ℕ} → (p : DivProgram F I r) → (hp : p.IsDivFree) → (u : Fin r) →
      OAI.registerPolynomial (toOAIProgram p hp) u.rev =
        p.evalRing MvPolynomial.C MvPolynomial.X u
  | 0, .nil, _, u => Fin.elim0 u
  | r + 1, .snoc p g, hpg, u => by
    have hp : p.IsDivFree := hpg.1
    have hg : ∀ a b, g ≠ .div a b := hpg.2
    refine Fin.lastCases ?_ (fun j => ?_) u
    · simp only [Fin.rev_last, toOAIProgram, OAI.registerPolynomial, Fin.cases_zero,
        DivProgram.evalRing, Fin.lastCases_last]
      cases g with
      | constant c => simp [divGateToOAI, OAI.gatePolynomial]
      | input i => simp [divGateToOAI, OAI.gatePolynomial]
      | add a b =>
        simp [divGateToOAI, OAI.gatePolynomial,
          toOAIProgram_registerPolynomial p hp a, toOAIProgram_registerPolynomial p hp b]
      | sub a b =>
        simp [divGateToOAI, OAI.gatePolynomial,
          toOAIProgram_registerPolynomial p hp a, toOAIProgram_registerPolynomial p hp b]
      | mul a b =>
        simp [divGateToOAI, OAI.gatePolynomial,
          toOAIProgram_registerPolynomial p hp a, toOAIProgram_registerPolynomial p hp b]
      | div a b => exact absurd rfl (hg a b)
    · simp only [Fin.rev_castSucc, toOAIProgram, OAI.registerPolynomial, Fin.cases_succ,
        DivProgram.evalRing, Fin.lastCases_castSucc]
      exact toOAIProgram_registerPolynomial p hp j

end OAIProgramConversions

end DivProgramCombinators

/-! ## 3. Complexity Definitions (`omega`, `omegaInv`, `omegaSolve`, `omegaDet`) -/

section ComplexityDefs

universe u

/-- Input variables for `n × n` matrix inversion and determinant. -/
abbrev SquareMatrixInput (n : ℕ) := Fin n × Fin n

/-- Input variables for `n × n` matrix linear system solving `A * X = B`. -/
abbrev SolveInput (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- Generic `n × n` matrix of indeterminates in `RatFunc F (SquareMatrixInput n)`. -/
noncomputable def genericSquareMatrix (F : Type*) [Field F] (n : ℕ) :
    Matrix (Fin n) (Fin n) (RatFunc F (SquareMatrixInput n)) :=
  Matrix.of fun i j => genericInput (i, j)

/-- Generic `n × n` matrix `A` in `RatFunc F (SolveInput n)`. -/
noncomputable def genericSolveA (F : Type*) [Field F] (n : ℕ) :
    Matrix (Fin n) (Fin n) (RatFunc F (SolveInput n)) :=
  Matrix.of fun i j => genericInput (.inl (i, j))

/-- Generic `n × n` matrix `B` in `RatFunc F (SolveInput n)`. -/
noncomputable def genericSolveB (F : Type*) [Field F] (n : ℕ) :
    Matrix (Fin n) (Fin n) (RatFunc F (SolveInput n)) :=
  Matrix.of fun i j => genericInput (.inr (i, j))

/-- Generic `n × n` matrix of polynomial indeterminates over `F`. -/
noncomputable def polyDetMatrix (F : Type*) [CommRing F] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (SquareMatrixInput n) F) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- Straight-line program with division computing `n × n` matrix inversion. -/
structure InvAlgorithm (F : Type*) (n : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput n) registers
  output : Fin n → Fin n → Fin registers

/-- Gate cost of an `InvAlgorithm`. -/
def InvAlgorithm.cost {F : Type*} {n : ℕ} (P : InvAlgorithm F n) : ℕ := P.program.cost

/-- Generic correctness of `InvAlgorithm`: no division by zero, and `output * X = I`. -/
def InvAlgorithm.FormalCorrect {F : Type*} [Field F] {n : ℕ} (P : InvAlgorithm F n) : Prop :=
  P.program.NoDivZero ∧
    (Matrix.of fun i j => P.program.genericVal (P.output i j)) * genericSquareMatrix F n = 1

/-- Straight-line program with division solving the `n × n` linear system `A * X = B`. -/
structure SolveAlgorithm (F : Type*) (n : ℕ) where
  registers : ℕ
  program : DivProgram F (SolveInput n) registers
  output : Fin n → Fin n → Fin registers

/-- Gate cost of a `SolveAlgorithm`. -/
def SolveAlgorithm.cost {F : Type*} {n : ℕ} (P : SolveAlgorithm F n) : ℕ := P.program.cost

/-- Generic correctness of `SolveAlgorithm`: no division by zero, and `A * output = B`. -/
def SolveAlgorithm.FormalCorrect {F : Type*} [Field F] {n : ℕ} (P : SolveAlgorithm F n) : Prop :=
  P.program.NoDivZero ∧
    genericSolveA F n * (Matrix.of fun i j => P.program.genericVal (P.output i j)) =
      genericSolveB F n

/-- Straight-line program with division computing the `n × n` determinant. -/
structure DetAlgorithm (F : Type*) (n : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput n) registers
  output : Fin registers

/-- Gate cost of a `DetAlgorithm`. -/
def DetAlgorithm.cost {F : Type*} {n : ℕ} (P : DetAlgorithm F n) : ℕ := P.program.cost

/-- Generic correctness of `DetAlgorithm`: no division by zero, and `output = det(X)`. -/
def DetAlgorithm.FormalCorrect {F : Type*} [Field F] {n : ℕ} (P : DetAlgorithm F n) : Prop :=
  P.program.NoDivZero ∧
    P.program.genericVal P.output =
      algebraMap (MvPolynomial (SquareMatrixInput n) F) (RatFunc F (SquareMatrixInput n))
        (polyDetMatrix F n).det

/-- Square matrix multiplication exponent $\omega(F) = \mathrm{formalOmega}\, F\, 1\, 1\, 1$. -/
noncomputable def omega (F : Type*) [Field F] : ℝ :=
  OAI.formalOmega F 1 1 1

/-- Admissible exponent for `InvAlgorithm F N`. -/
def InvAdmissibleExponent (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : InvAlgorithm F N, P.FormalCorrect ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- Asymptotic complexity exponent $\omega_{\mathrm{inv}}(F)$ for matrix inversion. -/
noncomputable def omegaInv (F : Type*) [Field F] : ℝ :=
  sInf {τ : ℝ | InvAdmissibleExponent F τ}

/-- Admissible exponent for `SolveAlgorithm F N`. -/
def SolveAdmissibleExponent (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : SolveAlgorithm F N, P.FormalCorrect ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- Asymptotic complexity exponent $\omega_{\mathrm{solve}}(F)$ for linear system solving. -/
noncomputable def omegaSolve (F : Type*) [Field F] : ℝ :=
  sInf {τ : ℝ | SolveAdmissibleExponent F τ}

/-- Admissible exponent for `DetAlgorithm F N`. -/
def DetAdmissibleExponent (F : Type*) [Field F] (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : DetAlgorithm F N, P.FormalCorrect ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- Asymptotic complexity exponent $\omega_{\det}(F)$ for determinant computation. -/
noncomputable def omegaDet (F : Type*) [Field F] : ℝ :=
  sInf {τ : ℝ | DetAdmissibleExponent F τ}

/-- Exact statement of OpenAI's `MatrixExponent.square_exponent` ($\omega(F) = 9/4$). -/
def SquareExponentFormula : Prop :=
  ∀ (F : Type u) [Field F], omega F = 9 / 4

/-- `OAI.RectangularExponentFormula` implies `SquareExponentFormula`. -/
theorem squareExponent_of_rectangularExponent :
    OAI.RectangularExponentFormula.{u} → SquareExponentFormula.{u} := by
  intro h_rect F _
  unfold omega
  rw [h_rect F 1 1 1]
  norm_num

end ComplexityDefs

/-! ## 4. Naive `O(N^3)` Matrix Multiplication and Unconditional `2 ≤ omega F ≤ 3` -/

section NaiveMatMulAndOmegaBounds

/-- Compute $\sum_{m < j} x_{i,m} y_{m,k}$ in a `DivProgram` starting from an accumulator. -/
private def dotStepDiv {F : Type*} {a : ℕ} (b : ℕ) {c : ℕ} (i : Fin a) (k_out : Fin c) :
    (j : ℕ) → {r : ℕ} → DivProgram F (OAI.MatrixInput a b c) r → Fin r →
      Σ r' : ℕ, DivProgram F (OAI.MatrixInput a b c) r' × Fin r'
  | 0, r, p, acc => ⟨r, p, acc⟩
  | j + 1, r, p, acc =>
    if hj : j < b then
      let p1 := DivProgram.snoc p (.input (.inl (i, ⟨j, hj⟩)))
      let p2 := DivProgram.snoc p1 (.input (.inr (⟨j, hj⟩, k_out)))
      let p3 := DivProgram.snoc p2 (.mul (Fin.last r).castSucc (Fin.last (r + 1)))
      let p4 := DivProgram.snoc p3 (.add acc.castSucc.castSucc.castSucc (Fin.last (r + 2)))
      dotStepDiv b i k_out j p4 (Fin.last (r + 3))
    else
      dotStepDiv b i k_out j p acc

private lemma dotStepDiv_succ_lt {F : Type*} {a : ℕ} (b : ℕ) {c : ℕ}
    (i : Fin a) (k_out : Fin c) (j : ℕ) (hj : j < b) {r : ℕ}
    (p : DivProgram F (OAI.MatrixInput a b c) r) (acc : Fin r) :
    dotStepDiv b i k_out (j + 1) p acc =
      dotStepDiv b i k_out j
        ((((p.snoc (.input (.inl (i, ⟨j, hj⟩)))).snoc (.input (.inr (⟨j, hj⟩, k_out)))).snoc
          (.mul (Fin.last r).castSucc (Fin.last (r + 1)))).snoc
          (.add acc.castSucc.castSucc.castSucc (Fin.last (r + 2))))
        (Fin.last (r + 3)) := by
  simp [dotStepDiv, hj]

private lemma dotStepDiv_succ_ge {F : Type*} {a : ℕ} (b : ℕ) {c : ℕ}
    (i : Fin a) (k_out : Fin c) (j : ℕ) (hj : ¬ j < b) {r : ℕ}
    (p : DivProgram F (OAI.MatrixInput a b c) r) (acc : Fin r) :
    dotStepDiv b i k_out (j + 1) p acc = dotStepDiv b i k_out j p acc := by
  simp [dotStepDiv, hj]

private lemma dotStepDiv_cost_le {F : Type*} {a : ℕ} (b : ℕ) {c : ℕ} (i : Fin a) (k_out : Fin c) :
    (j : ℕ) → {r : ℕ} → (p : DivProgram F (OAI.MatrixInput a b c) r) → (acc : Fin r) →
      (dotStepDiv b i k_out j p acc).2.1.cost ≤ p.cost + 2 * j
  | 0, _, p, _ => by simp [dotStepDiv]
  | j + 1, r, p, acc => by
    by_cases hj : j < b
    · rw [dotStepDiv_succ_lt b i k_out j hj p acc]
      have ih := dotStepDiv_cost_le b i k_out j
        (DivProgram.snoc (DivProgram.snoc (DivProgram.snoc (DivProgram.snoc p
          (.input (.inl (i, ⟨j, hj⟩))))
          (.input (.inr (⟨j, hj⟩, k_out))))
          (.mul (Fin.last r).castSucc (Fin.last (r + 1))))
          (.add acc.castSucc.castSucc.castSucc (Fin.last (r + 2))))
        (Fin.last (r + 3))
      simp only [DivProgram.cost, DivGate.cost] at ih
      omega
    · rw [dotStepDiv_succ_ge b i k_out j hj p acc]
      have ih := dotStepDiv_cost_le b i k_out j p acc
      omega

private lemma dotStepDiv_isDivFree {F : Type*} {a : ℕ} (b : ℕ) {c : ℕ} (i : Fin a) (k_out : Fin c) :
    (j : ℕ) → {r : ℕ} → (p : DivProgram F (OAI.MatrixInput a b c) r) → p.IsDivFree →
      (acc : Fin r) → (dotStepDiv b i k_out j p acc).2.1.IsDivFree
  | 0, _, p, hp, _ => hp
  | j + 1, r, p, hp, acc => by
    by_cases hj : j < b
    · rw [dotStepDiv_succ_lt b i k_out j hj p acc]
      refine dotStepDiv_isDivFree b i k_out j _ ?_ _
      simp only [DivProgram.IsDivFree]
      refine ⟨⟨⟨⟨hp, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro x y h <;> cases h
    · rw [dotStepDiv_succ_ge b i k_out j hj p acc]
      exact dotStepDiv_isDivFree b i k_out j p hp acc

private lemma dotStepDiv_evalRing {F : Type*} [CommRing F] {a : ℕ} (b : ℕ) {c : ℕ}
    (i : Fin a) (k_out : Fin c) :
    (j : ℕ) → {r : ℕ} → (p : DivProgram F (OAI.MatrixInput a b c) r) → (acc : Fin r) →
      (dotStepDiv b i k_out j p acc).2.1.evalRing MvPolynomial.C MvPolynomial.X
          (dotStepDiv b i k_out j p acc).2.2 =
        p.evalRing MvPolynomial.C MvPolynomial.X acc +
          ∑ m : Fin b, if m.val < j then
            MvPolynomial.X (Sum.inl (i, m)) * MvPolynomial.X (Sum.inr (m, k_out)) else 0
  | 0, _, p, acc => by
    simp [dotStepDiv]
  | j + 1, r, p, acc => by
    by_cases hj : j < b
    · rw [dotStepDiv_succ_lt b i k_out j hj p acc]
      set p1 := DivProgram.snoc p (.input (.inl (i, ⟨j, hj⟩)))
      set p2 := DivProgram.snoc p1 (.input (.inr (⟨j, hj⟩, k_out)))
      set p3 := DivProgram.snoc p2 (.mul (Fin.last r).castSucc (Fin.last (r + 1)))
      set p4 := DivProgram.snoc p3 (.add acc.castSucc.castSucc.castSucc (Fin.last (r + 2)))
      have ih := dotStepDiv_evalRing b i k_out j p4 (Fin.last (r + 3))
      have h1 : p1.evalRing MvPolynomial.C MvPolynomial.X (Fin.last r) =
          MvPolynomial.X (.inl (i, ⟨j, hj⟩)) := by
        simp [p1, DivProgram.evalRing]
      have h2a : p2.evalRing MvPolynomial.C MvPolynomial.X (Fin.last r).castSucc =
          MvPolynomial.X (.inl (i, ⟨j, hj⟩)) := by
        simpa [p2, DivProgram.evalRing] using h1
      have h2b : p2.evalRing MvPolynomial.C MvPolynomial.X (Fin.last (r + 1)) =
          MvPolynomial.X (.inr (⟨j, hj⟩, k_out)) := by
        simp [p2, DivProgram.evalRing]
      have h3 : p3.evalRing MvPolynomial.C MvPolynomial.X (Fin.last (r + 2)) =
          MvPolynomial.X (.inl (i, ⟨j, hj⟩)) * MvPolynomial.X (.inr (⟨j, hj⟩, k_out)) := by
        simp [p3, DivProgram.evalRing, h2a, h2b]
      have h3acc : p3.evalRing MvPolynomial.C MvPolynomial.X acc.castSucc.castSucc.castSucc =
          p.evalRing MvPolynomial.C MvPolynomial.X acc := by
        simp [p3, p2, p1, DivProgram.evalRing]
      have h4 : p4.evalRing MvPolynomial.C MvPolynomial.X (Fin.last (r + 3)) =
          p.evalRing MvPolynomial.C MvPolynomial.X acc +
            MvPolynomial.X (.inl (i, ⟨j, hj⟩)) * MvPolynomial.X (.inr (⟨j, hj⟩, k_out)) := by
        simp [p4, DivProgram.evalRing, h3, h3acc]
      rw [ih, h4, add_assoc]
      congr 1
      have hlt : (⟨j, hj⟩ : Fin b).val < j + 1 := Nat.lt_succ_self j
      have hnot : ¬ (⟨j, hj⟩ : Fin b).val < j := Nat.lt_irrefl j
      conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨j, hj⟩ : Fin b))]
      conv_lhs =>
        arg 2
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨j, hj⟩ : Fin b))]
      simp only [hlt, ↓reduceIte, hnot, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m.val ≠ j := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
      have hiff : m.val < j + 1 ↔ m.val < j := by omega
      simp only [hiff]
    · rw [dotStepDiv_succ_ge b i k_out j hj p acc]
      have ih := dotStepDiv_evalRing b i k_out j p acc
      rw [ih]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm : m.val < b := m.isLt
      have hiff : m.val < j + 1 ↔ m.val < j := by omega
      simp only [hiff]

/-- Build a single dot-product `DivProgram` for entry `(i, k_out)` with `0` initial accumulator. -/
private def singleEntryDot {F : Type*} [Zero F] {a : ℕ} (b : ℕ) {c : ℕ}
    (i : Fin a) (k_out : Fin c) :
    Σ r : ℕ, DivProgram F (OAI.MatrixInput a b c) r × Fin r :=
  let p0 : DivProgram F (OAI.MatrixInput a b c) 1 := DivProgram.snoc .nil (.constant 0)
  dotStepDiv b i k_out b p0 0

private lemma singleEntryDot_cost_le {F : Type*} [Zero F] {a : ℕ} (b : ℕ) {c : ℕ}
    (i : Fin a) (k_out : Fin c) :
    (singleEntryDot (F := F) b i k_out).2.1.cost ≤ 2 * b := by
  have h := dotStepDiv_cost_le (F := F) (a := a) b (c := c) i k_out b
    (DivProgram.snoc .nil (.constant (0 : F))) 0
  simpa [singleEntryDot, DivProgram.cost, DivGate.cost] using h

private lemma singleEntryDot_isDivFree {F : Type*} [Zero F] {a : ℕ} (b : ℕ) {c : ℕ}
    (i : Fin a) (k_out : Fin c) :
    (singleEntryDot (F := F) b i k_out).2.1.IsDivFree :=
  dotStepDiv_isDivFree b i k_out b _
    (by simp only [DivProgram.IsDivFree]; exact ⟨trivial, fun _ _ h => by cases h⟩) 0

private lemma singleEntryDot_evalRing {F : Type*} [Field F] {a : ℕ} (b : ℕ) {c : ℕ}
    (i : Fin a) (k_out : Fin c) :
    (singleEntryDot (F := F) b i k_out).2.1.evalRing MvPolynomial.C MvPolynomial.X
        (singleEntryDot (F := F) b i k_out).2.2 =
      ∑ m : Fin b, MvPolynomial.X (Sum.inl (i, m)) * MvPolynomial.X (Sum.inr (m, k_out)) := by
  have h := dotStepDiv_evalRing (F := F) (a := a) b (c := c) i k_out b
    (DivProgram.snoc .nil (.constant (0 : F))) 0
  dsimp only [singleEntryDot]
  rw [h]
  simp [DivProgram.evalRing]
  exact Fin.lastCases_last

/-- Chain `singleEntryDot` over a list of coordinate pairs `(i, k_out)` using `DivProgram.append`. -/
private def appendPairDots {F : Type*} [Zero F] {a : ℕ} (b : ℕ) {c : ℕ} :
    List (Fin a × Fin c) →
      Σ r : ℕ, DivProgram F (OAI.MatrixInput a b c) r × ((Fin a × Fin c) → Fin r)
  | [] =>
    let p0 : DivProgram F (OAI.MatrixInput a b c) 1 := DivProgram.snoc .nil (.constant 0)
    ⟨1, p0, fun _ => 0⟩
  | (i, k_out) :: rest =>
    let tail := appendPairDots b rest
    let ent := singleEntryDot (F := F) b i k_out
    ⟨tail.1 + ent.1, tail.2.1.append ent.2.1, fun x =>
      if x = (i, k_out) then Fin.natAdd tail.1 ent.2.2
      else Fin.castAdd ent.1 (tail.2.2 x)⟩

private lemma appendPairDots_cost_le {F : Type*} [Zero F] {a : ℕ} (b : ℕ) {c : ℕ} :
    (l : List (Fin a × Fin c)) →
      (appendPairDots (F := F) b l).2.1.cost ≤ 2 * b * l.length
  | [] => by simp [appendPairDots, DivProgram.cost, DivGate.cost]
  | (i, k_out) :: rest => by
    have ih := appendPairDots_cost_le (F := F) (a := a) b (c := c) rest
    have he := singleEntryDot_cost_le (F := F) (a := a) b (c := c) i k_out
    simp only [appendPairDots, DivProgram.append_cost, List.length_cons]
    nlinarith

private lemma appendPairDots_isDivFree {F : Type*} [Zero F] {a : ℕ} (b : ℕ) {c : ℕ} :
    (l : List (Fin a × Fin c)) → (appendPairDots (F := F) b l).2.1.IsDivFree
  | [] => by simp only [appendPairDots, DivProgram.IsDivFree]; exact ⟨trivial, fun _ _ h => by cases h⟩
  | (i, k_out) :: rest =>
    DivProgram.append_isDivFree _ (appendPairDots_isDivFree b rest) _
      (singleEntryDot_isDivFree b i k_out)

private lemma evalRing_append_left [CommRing F] {I : Type*} {r₁ : ℕ}
    (p : DivProgram F I r₁) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → (u : Fin r₁) →
      (p.append q).evalRing MvPolynomial.C MvPolynomial.X (Fin.castAdd r₂ u) =
        p.evalRing MvPolynomial.C MvPolynomial.X u
  | 0, .nil, u => rfl
  | _ + 1, .snoc q g, u => by
    simp only [DivProgram.append, DivProgram.evalRing, ← Fin.castSucc_castAdd,
      Fin.lastCases_castSucc]
    exact evalRing_append_left p q u

private lemma evalRing_append_right [CommRing F] {I : Type*} {r₁ : ℕ}
    (p : DivProgram F I r₁) :
    {r₂ : ℕ} → (q : DivProgram F I r₂) → (u : Fin r₂) →
      (p.append q).evalRing MvPolynomial.C MvPolynomial.X (Fin.natAdd r₁ u) =
        q.evalRing MvPolynomial.C MvPolynomial.X u
  | 0, .nil, u => Fin.elim0 u
  | _ + 1, .snoc q g, u => by
    refine Fin.lastCases ?_ (fun j => ?_) u
    · simp only [DivProgram.append, DivProgram.evalRing, Fin.natAdd_last]
      erw [Fin.lastCases_last]
      rw [Fin.lastCases_last]
      have ih := evalRing_append_right p q
      cases g with
      | constant c => rfl
      | input i => rfl
      | add a b => simp [DivGate.reindex, ih]
      | sub a b => simp [DivGate.reindex, ih]
      | mul a b => simp [DivGate.reindex, ih]
      | div a b => rfl
    · simp only [DivProgram.append, DivProgram.evalRing, Fin.natAdd_castSucc,
        Fin.lastCases_castSucc]
      exact evalRing_append_right p q j

private lemma appendPairDots_evalRing {F : Type*} [Field F] {a : ℕ} (b : ℕ) {c : ℕ} :
    (l : List (Fin a × Fin c)) → ∀ x ∈ l,
      (appendPairDots (F := F) b l).2.1.evalRing MvPolynomial.C MvPolynomial.X
          ((appendPairDots (F := F) b l).2.2 x) =
        ∑ m : Fin b, MvPolynomial.X (Sum.inl (x.1, m)) * MvPolynomial.X (Sum.inr (m, x.2))
  | [], _, hx => by cases hx
  | (i, k_out) :: rest, x, hx => by
    simp only [appendPairDots]
    split_ifs with heq
    · subst heq
      rw [evalRing_append_right]
      exact singleEntryDot_evalRing b i k_out
    · have hmem : x ∈ rest := (List.mem_cons.mp hx).resolve_left heq
      rw [evalRing_append_left]
      exact appendPairDots_evalRing b rest x hmem

/-- Standard $O(a b c)$ `OAI.MatrixAlgorithm F a b c`. -/
private noncomputable def naiveMatrixAlgorithm (F : Type*) [Field F] (a b c : ℕ) :
    OAI.MatrixAlgorithm F a b c :=
  let l := (Finset.univ : Finset (Fin a × Fin c)).toList
  let built := appendPairDots (F := F) (a := a) b (c := c) l
  { registers := built.1
    program := toOAIProgram built.2.1 (appendPairDots_isDivFree b l)
    output := fun i k => (built.2.2 (i, k)).rev }

private lemma naiveMatrixAlgorithm_correct (F : Type*) [Field F] (a b c : ℕ) :
    OAI.FormalCorrect (naiveMatrixAlgorithm F a b c) := by
  intro i k
  simp only [naiveMatrixAlgorithm]
  rw [toOAIProgram_registerPolynomial]
  exact appendPairDots_evalRing b _ (i, k) (Finset.mem_toList.mpr (Finset.mem_univ _))

private lemma naiveMatrixAlgorithm_cost_le (F : Type*) [Field F] (a b c : ℕ) :
    (naiveMatrixAlgorithm F a b c).cost ≤ 2 * a * b * c := by
  simp only [naiveMatrixAlgorithm, OAI.MatrixAlgorithm.cost, toOAIProgram_cost]
  have h := appendPairDots_cost_le (F := F) (a := a) b (c := c)
    (Finset.univ : Finset (Fin a × Fin c)).toList
  have hlen : (Finset.univ : Finset (Fin a × Fin c)).toList.length = a * c := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  rw [hlen] at h
  nlinarith

/-- Unconditional admissibility of exponent `3` for square matrix multiplication. -/
theorem formalAdmissibleExponent_three (F : Type*) [Field F] :
    OAI.FormalAdmissibleExponent F 1 1 1 3 := by
  intro ε hε
  refine ⟨2, by norm_num, fun N hN1 => ?_⟩
  have hw1 : OAI.wireDimension N 1 = N := by
    simpa using wireDimension_nat N 1
  refine ⟨castMatrixAlgorithm hw1.symm hw1.symm hw1.symm (naiveMatrixAlgorithm F N N N),
    castMatrixAlgorithm_correct hw1.symm hw1.symm hw1.symm _ (naiveMatrixAlgorithm_correct F N N N),
    ?_⟩
  rw [castMatrixAlgorithm_cost]
  have hcost : ((naiveMatrixAlgorithm F N N N).cost : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by
    have h := naiveMatrixAlgorithm_cost_le F N N N
    have hR : ((naiveMatrixAlgorithm F N N N).cost : ℝ) ≤ ((2 * N * N * N : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at hR
    linarith [show (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) * (N : ℝ) by ring]
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hrpow : (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hNge (by linarith)
  have hrpow3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ (3 : ℕ) := Real.rpow_natCast (N : ℝ) 3
  rw [hrpow3] at hrpow
  linarith [hrpow]

private lemma program_card_deg_ge_two_le_cost {F I : Type*} [Field F] :
    {r : ℕ} → (p : OAI.Program F I r) →
      (Finset.univ.filter fun u : Fin r => 2 ≤ (OAI.registerPolynomial p u).totalDegree).card ≤
        p.cost
  | 0, .nil => by simp [OAI.Program.cost]
  | r + 1, .step p g => by
    have ih := program_card_deg_ge_two_le_cost p
    let S := Finset.univ.filter fun u : Fin (r + 1) =>
      2 ≤ (OAI.registerPolynomial (OAI.Program.step p g) u).totalDegree
    let S0 := Finset.univ.filter fun u : Fin r => 2 ≤ (OAI.registerPolynomial p u).totalDegree
    have hsub : S ⊆ insert (0 : Fin (r + 1)) (S0.map (Fin.succEmb r)) := by
      intro u hu
      revert hu
      refine Fin.cases ?_ (fun j hj => ?_) u
      · intro _; exact Finset.mem_insert_self 0 _
      · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, ?_, rfl⟩)
        dsimp only [S, S0] at hj ⊢
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by simpa [OAI.registerPolynomial] using hj.2⟩
    have hle : S.card ≤ (insert (0 : Fin (r + 1)) (S0.map (Fin.succEmb r))).card :=
      Finset.card_le_card hsub
    cases g with
    | constant c =>
      have h0 : (0 : Fin (r + 1)) ∉ S := by
        dsimp only [S]
        rw [Finset.mem_filter]
        simp [OAI.registerPolynomial, OAI.gatePolynomial]
      have hsub' : S ⊆ S0.map (Fin.succEmb r) := by
        intro u hu
        rcases Finset.mem_insert.mp (hsub hu) with rfl | hmem
        · exact absurd hu h0
        · exact hmem
      calc S.card ≤ (S0.map (Fin.succEmb r)).card := Finset.card_le_card hsub'
        _ = S0.card := Finset.card_map _
        _ ≤ p.cost := ih
        _ = (OAI.Program.step p (.constant c)).cost := by simp [OAI.Program.cost, OAI.Gate.cost]
    | input i =>
      have h0 : (0 : Fin (r + 1)) ∉ S := by
        dsimp only [S]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, OAI.registerPolynomial, Fin.cases_zero,
          OAI.gatePolynomial]
        have hdeg : (MvPolynomial.X i : MvPolynomial I F).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_X]
        omega
      have hsub' : S ⊆ S0.map (Fin.succEmb r) := by
        intro u hu
        rcases Finset.mem_insert.mp (hsub hu) with rfl | hmem
        · exact absurd hu h0
        · exact hmem
      calc S.card ≤ (S0.map (Fin.succEmb r)).card := Finset.card_le_card hsub'
        _ = S0.card := Finset.card_map _
        _ ≤ p.cost := ih
        _ = (OAI.Program.step p (.input i)).cost := by simp [OAI.Program.cost, OAI.Gate.cost]
    | add a b =>
      calc S.card ≤ (insert (0 : Fin (r + 1)) (S0.map (Fin.succEmb r))).card := hle
        _ ≤ (S0.map (Fin.succEmb r)).card + 1 := Finset.card_insert_le _ _
        _ = S0.card + 1 := by rw [Finset.card_map]
        _ ≤ p.cost + 1 := Nat.add_le_add_right ih 1
        _ = (OAI.Program.step p (.add a b)).cost := by simp [OAI.Program.cost, OAI.Gate.cost]
    | sub a b =>
      calc S.card ≤ (insert (0 : Fin (r + 1)) (S0.map (Fin.succEmb r))).card := hle
        _ ≤ (S0.map (Fin.succEmb r)).card + 1 := Finset.card_insert_le _ _
        _ = S0.card + 1 := by rw [Finset.card_map]
        _ ≤ p.cost + 1 := Nat.add_le_add_right ih 1
        _ = (OAI.Program.step p (.sub a b)).cost := by simp [OAI.Program.cost, OAI.Gate.cost]
    | mul a b =>
      calc S.card ≤ (insert (0 : Fin (r + 1)) (S0.map (Fin.succEmb r))).card := hle
        _ ≤ (S0.map (Fin.succEmb r)).card + 1 := Finset.card_insert_le _ _
        _ = S0.card + 1 := by rw [Finset.card_map]
        _ ≤ p.cost + 1 := Nat.add_le_add_right ih 1
        _ = (OAI.Program.step p (.mul a b)).cost := by simp [OAI.Program.cost, OAI.Gate.cost]

lemma matrixAlgorithm_cost_ge_sq {F : Type*} [Field F] {N : ℕ} (hN : 1 ≤ N)
    (P : OAI.MatrixAlgorithm F N N N) (hP : OAI.FormalCorrect P) :
    N ^ 2 ≤ P.cost := by
  let S := Finset.univ.filter fun u : Fin P.registers =>
    2 ≤ (OAI.registerPolynomial P.program u).totalDegree
  have hX (z : OAI.MatrixInput N N N) :
      (MvPolynomial.X z : MvPolynomial (OAI.MatrixInput N N N) F) =
        MvPolynomial.monomial (Finsupp.single z 1) 1 := rfl
  have hcoeff_entry : ∀ i k j : Fin N,
      (MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k)) :
          MvPolynomial (OAI.MatrixInput N N N) F).coeff
          (Finsupp.single (.inl (i, ⟨0, hN⟩)) 1 + Finsupp.single (.inr (⟨0, hN⟩, k)) 1) =
        if j = ⟨0, hN⟩ then (1 : F) else 0 := by
    intro i k j
    rw [hX, hX, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have h0 := Finsupp.ext_iff.mp h1 (.inl (i, j))
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h0
      simp at h0
      exact h2 h0.symm
    · exfalso; subst h2; exact h1 rfl
    · rfl
  have hinj : Function.Injective (fun ik : Fin N × Fin N => P.output ik.1 ik.2) := by
    intro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq
    have hp := congrArg (OAI.registerPolynomial P.program) heq
    rw [hP i₁ k₁, hP i₂ k₂] at hp
    let m : OAI.MatrixInput N N N →₀ ℕ :=
      Finsupp.single (.inl (i₁, ⟨0, hN⟩)) 1 + Finsupp.single (.inr (⟨0, hN⟩, k₁)) 1
    have hcoeff := congrArg (fun p : MvPolynomial (OAI.MatrixInput N N N) F => p.coeff m) hp
    have hlhs : (∑ j : Fin N, MvPolynomial.X (Sum.inl (i₁, j)) *
        MvPolynomial.X (Sum.inr (j, k₁)) : MvPolynomial (OAI.MatrixInput N N N) F).coeff m =
        (1 : F) := by
      rw [MvPolynomial.coeff_sum]
      simp [m, hcoeff_entry i₁ k₁]
    rw [hlhs, MvPolynomial.coeff_sum] at hcoeff
    have hterm : ∃ j : Fin N,
        (MvPolynomial.X (Sum.inl (i₂, j)) * MvPolynomial.X (Sum.inr (j, k₂)) :
            MvPolynomial (OAI.MatrixInput N N N) F).coeff m ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsum0 : (∑ j : Fin N, (MvPolynomial.X (Sum.inl (i₂, j)) *
          MvPolynomial.X (Sum.inr (j, k₂)) :
            MvPolynomial (OAI.MatrixInput N N N) F).coeff m) = 0 :=
        Finset.sum_eq_zero fun j _ => hnone j
      rw [hsum0] at hcoeff
      exact one_ne_zero hcoeff
    obtain ⟨j, hj⟩ := hterm
    rw [hX, hX, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial] at hj
    split_ifs at hj with hm
    · have h1 := Finsupp.ext_iff.mp hm (.inl (i₁, ⟨0, hN⟩))
      have h2 := Finsupp.ext_iff.mp hm (.inr (⟨0, hN⟩, k₁))
      simp only [m, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h1 h2
      simp at h1 h2
      exact Prod.ext h1.1.symm h2.2.symm
    · exact absurd rfl hj
  have hmem : ∀ ik : Fin N × Fin N, P.output ik.1 ik.2 ∈ S := by
    intro ⟨i, k⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hP i k]
    let m' : OAI.MatrixInput N N N →₀ ℕ :=
      Finsupp.single (.inl (i, ⟨0, hN⟩)) 1 + Finsupp.single (.inr (⟨0, hN⟩, k)) 1
    have hc' : (∑ j : Fin N, MvPolynomial.X (Sum.inl (i, j)) *
        MvPolynomial.X (Sum.inr (j, k)) : MvPolynomial (OAI.MatrixInput N N N) F).coeff m' ≠ 0 := by
      rw [MvPolynomial.coeff_sum]
      simp [m', hcoeff_entry i k]
    have hdeg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc')
    have hmdeg : m'.sum (fun _ e => e) = 2 := by
      simp [m', Finsupp.sum_add_index']
    omega
  calc N ^ 2 = (Finset.univ : Finset (Fin N × Fin N)).card := by
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    _ ≤ S.card := Finset.card_le_card_of_injOn (fun ik => P.output ik.1 ik.2)
        (fun ik _ => hmem ik) (fun a _ b _ h => hinj h)
    _ ≤ P.cost := program_card_deg_ge_two_le_cost P.program

/-- Helper: if `N ^ 2 ≤ C * N ^ α` for all `N ≥ 1`, then `2 ≤ α`. -/
lemma two_le_of_sq_le_rpow {C α : ℝ} (hC : 0 < C)
    (h : ∀ N : ℕ, 1 ≤ N → ((N : ℝ) ^ 2) ≤ C * (N : ℝ) ^ α) : 2 ≤ α := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < 2 - α := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ (1 / (2 - α)))
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hcpos : 0 ≤ C ^ (1 / (2 - α)) := Real.rpow_nonneg hC.le _
    linarith
  have hNreal : C ^ (1 / (2 - α)) < (N : ℝ) := hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpow : C < (N : ℝ) ^ (2 - α) := by
    have h1 : (C ^ (1 / (2 - α))) ^ (2 - α) < (N : ℝ) ^ (2 - α) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hNreal hpos
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hpos.ne', Real.rpow_one] at h1
  have hle := h N hN1
  have hsplit : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 - α) * (N : ℝ) ^ α := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hN2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) := by norm_cast
  rw [← hN2, hsplit] at hle
  have halpha_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hle' : (N : ℝ) ^ (2 - α) ≤ C := (mul_le_mul_iff_left₀ halpha_pos).mp hle
  linarith

theorem two_le_of_formalAdmissibleExponent {F : Type*} [Field F] {τ : ℝ}
    (h : OAI.FormalAdmissibleExponent F 1 1 1 τ) : 2 ≤ τ := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (2 - τ) / 2 := by linarith
  obtain ⟨C, hC, hN⟩ := h ((2 - τ) / 2) hε
  have hbound : 2 ≤ τ + (2 - τ) / 2 := by
    refine two_le_of_sq_le_rpow hC fun N hN1 => ?_
    obtain ⟨P, hP, hcost⟩ := hN N hN1
    have hw1 : OAI.wireDimension N 1 = N := by simpa using wireDimension_nat N 1
    let Q := castMatrixAlgorithm hw1 hw1 hw1 P
    have hQ : OAI.FormalCorrect Q := castMatrixAlgorithm_correct hw1 hw1 hw1 P hP
    have hQcost : Q.cost = P.cost := castMatrixAlgorithm_cost hw1 hw1 hw1 P
    have hsq : N ^ 2 ≤ Q.cost := matrixAlgorithm_cost_ge_sq hN1 Q hQ
    have hsqR : (N : ℝ) ^ 2 ≤ (P.cost : ℝ) := by
      rw [← hQcost]
      exact_mod_cast hsq
    exact hsqR.trans hcost
  linarith

/-- Unconditional lower bound `2 ≤ omega F`. -/
theorem two_le_omega (F : Type*) [Field F] : 2 ≤ omega F := by
  apply le_csInf ⟨3, formalAdmissibleExponent_three F⟩
  intro τ hτ
  exact two_le_of_formalAdmissibleExponent hτ

/-- Unconditional upper bound `omega F ≤ 3`. -/
theorem omega_le_three (F : Type*) [Field F] : omega F ≤ 3 :=
  csInf_le ⟨2, fun _ hτ => two_le_of_formalAdmissibleExponent hτ⟩
    (formalAdmissibleExponent_three F)

end NaiveMatMulAndOmegaBounds

/-! ## 5. Strassen (1969) Block Schur-Complement Upper Bounds -/

section StrassenUpperBounds

section BatchGates

variable {F I : Type*}

/-- Append `m` gates to `p`, each referencing only existing registers `Fin r` of `p`. -/
def appendFinGates {r : ℕ} (p : DivProgram F I r) :
    (m : ℕ) → (Fin m → DivGate F I (Fin r)) → DivProgram F I (r + m)
  | 0, _ => p
  | m + 1, mk =>
    .snoc (appendFinGates p m fun j => mk j.castSucc)
      ((mk (Fin.last m)).reindex (Fin.castAdd m))

lemma appendFinGates_cost_eq {r : ℕ} (p : DivProgram F I r) (c : ℕ) :
    (m : ℕ) → (mk : Fin m → DivGate F I (Fin r)) → (∀ k, (mk k).cost = c) →
      (appendFinGates p m mk).cost = p.cost + c * m
  | 0, _, _ => by simp [appendFinGates]
  | m + 1, mk, hmk => by
    have ih := appendFinGates_cost_eq p c m (fun j => mk j.castSucc) (fun j => hmk j.castSucc)
    have hlast : ((mk (Fin.last m)).reindex (Fin.castAdd m)).cost = c := by
      rw [DivGate.reindex_cost]
      exact hmk (Fin.last m)
    simp only [appendFinGates, DivProgram.cost, ih, hlast]
    ring

lemma appendFinGates_eval_left {K : Type*} [Field K] (s : F → K) (x : I → K)
    {r : ℕ} (p : DivProgram F I r) :
    (m : ℕ) → (mk : Fin m → DivGate F I (Fin r)) → (u : Fin r) →
      (appendFinGates p m mk).eval s x (Fin.castAdd m u) = p.eval s x u
  | 0, _, u => rfl
  | m + 1, mk, u => by
    simp only [appendFinGates, DivProgram.eval, ← Fin.castSucc_castAdd, Fin.lastCases_castSucc]
    exact appendFinGates_eval_left s x p m (fun j => mk j.castSucc) u

private lemma evalGate_reindex {K : Type*} [Field K] (s : F → K) (x : I → K)
    {r₁ r₂ : ℕ} (f : Fin r₁ → Fin r₂) (v : Fin r₂ → K) (g : DivGate F I (Fin r₁)) :
    DivProgram.evalGate s x v (g.reindex f) = DivProgram.evalGate s x (v ∘ f) g := by
  cases g <;> rfl

lemma appendFinGates_eval_right {K : Type*} [Field K] (s : F → K) (x : I → K)
    {r : ℕ} (p : DivProgram F I r) :
    (m : ℕ) → (mk : Fin m → DivGate F I (Fin r)) → (k : Fin m) →
      (appendFinGates p m mk).eval s x (Fin.natAdd r k) =
        DivProgram.evalGate s x (p.eval s x) (mk k)
  | 0, _, k => Fin.elim0 k
  | m + 1, mk, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [appendFinGates, DivProgram.eval, Fin.natAdd_last]
      erw [Fin.lastCases_last]
      rw [evalGate_reindex]
      congr 1
      funext u
      exact appendFinGates_eval_left s x p m (fun j => mk j.castSucc) u
    · simp only [appendFinGates, DivProgram.eval, Fin.natAdd_castSucc, Fin.lastCases_castSucc]
      exact appendFinGates_eval_right s x p m (fun j => mk j.castSucc) j

lemma appendFinGates_noDivZeroOn {K : Type*} [Field K] (s : F → K) (x : I → K)
    {r : ℕ} (p : DivProgram F I r) (hp : p.NoDivZeroOn s x) :
    (m : ℕ) → (mk : Fin m → DivGate F I (Fin r)) →
      (∀ k a b, mk k = .div a b → p.eval s x b ≠ 0) →
      (appendFinGates p m mk).NoDivZeroOn s x
  | 0, _, _ => hp
  | m + 1, mk, hdiv => by
    simp only [appendFinGates, DivProgram.NoDivZeroOn]
    refine ⟨appendFinGates_noDivZeroOn s x p hp m (fun j => mk j.castSucc)
      (fun j => hdiv j.castSucc), ?_⟩
    cases hmk : mk (Fin.last m) with
    | constant _ | input _ | add _ _ | sub _ _ | mul _ _ => simp [DivGate.reindex]
    | div a b =>
      simp only [DivGate.reindex]
      rw [appendFinGates_eval_left s x p m (fun j => mk j.castSucc) b]
      exact hdiv (Fin.last m) a b hmk

end BatchGates

section SchurComplementAlgebra

/-- All leading principal minors `1 ≤ m ≤ n` of `M` are nonzero. -/
def LeadingPrincipalMinorsNonzero {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ m : ℕ, (hm : m ≤ n) → (M.submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0

lemma leadingPrincipalMinorsNonzero_det {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} (hM : LeadingPrincipalMinorsNonzero M) :
    M.det ≠ 0 := by
  have h := hM n le_rfl
  simpa [Matrix.submatrix_id_id] using h

private lemma fromBlocks_submatrix_cast {K : Type*} {n m : ℕ}
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) K) :
    let k := 2 ^ n
    let e : Fin k ⊕ Fin k ≃ Fin (2 ^ (n + 1)) :=
      finSumFinEquiv.trans (Fin.castOrderIso (by ring : k + k = 2 ^ (n + 1))).toEquiv
    let B := M.reindex e.symm e.symm
    let M₁₁ := B.toBlocks₁₁
    let M₁₂ := B.toBlocks₁₂
    let M₂₁ := B.toBlocks₂₁
    let M₂₂ := B.toBlocks₂₂
    ∀ (hm : m ≤ k),
      let e' : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
      (Matrix.fromBlocks M₁₁ (M₁₂.submatrix id (Fin.castLE hm))
        (M₂₁.submatrix (Fin.castLE hm) id) (M₂₂.submatrix (Fin.castLE hm) (Fin.castLE hm))).reindex
        e' e' =
      M.submatrix (Fin.castLE (by omega : k + m ≤ 2 ^ (n + 1)))
        (Fin.castLE (by omega : k + m ≤ 2 ^ (n + 1))) := by
  intro k e B M₁₁ M₁₂ M₂₁ M₂₂ hm e'
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  -- Simplify via e' (Fin.castAdd / Fin.natAdd)
  rcases e'.surjective i with ⟨i0, hi0⟩
  rcases e'.surjective j with ⟨j0, hj0⟩
  subst hi0 hj0
  simp only [Equiv.symm_apply_apply]
  cases i0 with
  | inl i1 =>
    cases j0 with
    | inl j1 =>
      dsimp only [M₁₁, B, Matrix.toBlocks₁₁, Matrix.fromBlocks_apply₁₁,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      congr 1
    | inr j2 =>
      dsimp only [M₁₂, B, Matrix.toBlocks₁₂, Matrix.fromBlocks_apply₁₂,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, id_eq]
      congr 1
  | inr i2 =>
    cases j0 with
    | inl j1 =>
      dsimp only [M₂₁, B, Matrix.toBlocks₂₁, Matrix.fromBlocks_apply₂₁,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, id_eq]
      congr 1
    | inr j2 =>
      dsimp only [M₂₂, B, Matrix.toBlocks₂₂, Matrix.fromBlocks_apply₂₂,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      congr 1

lemma leadingPrincipalMinorsNonzero_toBlocks₁₁ {K : Type*} [Field K] {k : ℕ}
    (M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) K)
    (hM : LeadingPrincipalMinorsNonzero M) :
    let n := 2 ^ k
    let e : Fin n ⊕ Fin n ≃ Fin (2 ^ (k + 1)) :=
      finSumFinEquiv.trans (Fin.castOrderIso (by ring : n + n = 2 ^ (k + 1))).toEquiv
    LeadingPrincipalMinorsNonzero (M.reindex e.symm e.symm).toBlocks₁₁ := by
  intro n e m hm
  have hm' : m ≤ 2 ^ (k + 1) := by omega
  have heq : (M.reindex e.symm e.symm).toBlocks₁₁.submatrix (Fin.castLE hm) (Fin.castLE hm) =
      M.submatrix (Fin.castLE hm') (Fin.castLE hm') := by
    ext i j
    dsimp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.reindex_apply,
      Matrix.of_apply, Equiv.symm_symm]
    congr 1
  rw [heq]
  exact hM m hm'

lemma leadingPrincipalMinorsNonzero_schur {K : Type*} [Field K] {k : ℕ}
    (M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) K)
    (hM : LeadingPrincipalMinorsNonzero M) :
    let n := 2 ^ k
    let e : Fin n ⊕ Fin n ≃ Fin (2 ^ (k + 1)) :=
      finSumFinEquiv.trans (Fin.castOrderIso (by ring : n + n = 2 ^ (k + 1))).toEquiv
    let B := M.reindex e.symm e.symm
    let S := B.toBlocks₂₂ - B.toBlocks₂₁ * B.toBlocks₁₁⁻¹ * B.toBlocks₁₂
    LeadingPrincipalMinorsNonzero S ∧
      B.toBlocks₁₁.det * S.det = M.det := by
  intro n e B S
  have h11 : LeadingPrincipalMinorsNonzero B.toBlocks₁₁ :=
    leadingPrincipalMinorsNonzero_toBlocks₁₁ M hM
  have hdet11 : B.toBlocks₁₁.det ≠ 0 := leadingPrincipalMinorsNonzero_det h11
  have hinv11 : B.toBlocks₁₁⁻¹ * B.toBlocks₁₁ = 1 := Matrix.nonsing_inv_mul _ hdet11.isUnit
  have hinv11' : B.toBlocks₁₁ * B.toBlocks₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet11.isUnit
  have hsub : ∀ m : ℕ, (hm : m ≤ n) →
      B.toBlocks₁₁.det * (S.submatrix (Fin.castLE hm) (Fin.castLE hm)).det =
        (M.submatrix (Fin.castLE (by omega : n + m ≤ 2 ^ (k + 1)))
          (Fin.castLE (by omega : n + m ≤ 2 ^ (k + 1)))).det := by
    intro m hm
    let f : Fin m → Fin n := Fin.castLE hm
    let L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) K :=
      Matrix.fromBlocks 1 0 (-(B.toBlocks₂₁.submatrix f id * B.toBlocks₁₁⁻¹)) 1
    let R : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) K :=
      Matrix.fromBlocks B.toBlocks₁₁ (B.toBlocks₁₂.submatrix id f)
        (B.toBlocks₂₁.submatrix f id) (B.toBlocks₂₂.submatrix f f)
    have hLdet : L.det = 1 := by
      simp [L]
    have hLR : L * R = Matrix.fromBlocks B.toBlocks₁₁ (B.toBlocks₁₂.submatrix id f)
        0 (S.submatrix f f) := by
      simp only [L, R, Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · simp
      · ext i j
        have hmul : (-(B.toBlocks₂₁.submatrix f id * B.toBlocks₁₁⁻¹) * B.toBlocks₁₁ +
            B.toBlocks₂₁.submatrix f id) = 0 := by
          rw [Matrix.neg_mul, Matrix.mul_assoc, hinv11, Matrix.mul_one, neg_add_cancel]
        simpa using congrFun (congrFun hmul i) j
      · ext i j
        have hmul : -(B.toBlocks₂₁.submatrix f id * B.toBlocks₁₁⁻¹) * B.toBlocks₁₂.submatrix id f +
            B.toBlocks₂₂.submatrix f f = S.submatrix f f := by
          have hsub_eq : (B.toBlocks₂₁ * B.toBlocks₁₁⁻¹ * B.toBlocks₁₂).submatrix f f =
              (B.toBlocks₂₁.submatrix f id * B.toBlocks₁₁⁻¹) * B.toBlocks₁₂.submatrix id f := by
            ext r c
            simp [Matrix.mul_apply]
          rw [Matrix.neg_mul, ← hsub_eq, add_comm, ← sub_eq_add_neg]
          rfl
        simpa using congrFun (congrFun hmul i) j
    have hRdet : R.det = (M.submatrix (Fin.castLE (by omega : n + m ≤ 2 ^ (k + 1)))
        (Fin.castLE (by omega : n + m ≤ 2 ^ (k + 1)))).det := by
      have hre := fromBlocks_submatrix_cast M hm
      rw [← hre, Matrix.det_reindex_self]
    have hdet := congrArg Matrix.det hLR
    rw [Matrix.det_mul, hLdet, one_mul, hRdet, Matrix.det_fromBlocks_zero₂₁] at hdet
    exact hdet.symm
  refine ⟨fun m hm => ?_, ?_⟩
  · have hm' : B.toBlocks₁₁.det * (S.submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0 := by
      rw [hsub m hm]
      exact hM (n + m) (by omega)
    exact right_ne_zero_of_mul hm'
  · have hn := hsub n le_rfl
    have heqS : S.submatrix (Fin.castLE le_rfl) (Fin.castLE le_rfl) = S := by
      ext i j; rfl
    let enn : Fin (n + n) ≃ Fin (2 ^ (k + 1)) :=
      (Fin.castOrderIso (by ring : n + n = 2 ^ (k + 1))).toEquiv
    have hMn : (M.submatrix (Fin.castLE (by omega : n + n ≤ 2 ^ (k + 1)))
        (Fin.castLE (by omega : n + n ≤ 2 ^ (k + 1)))) = M.reindex enn.symm enn.symm := by
      ext i j; rfl
    rw [heqS, hMn, Matrix.det_reindex_self] at hn
    exact hn

lemma block_inverse_formula {K : Type*} [Field K] {n : ℕ}
    (M₁₁ M₁₂ M₂₁ M₂₂ : Matrix (Fin n) (Fin n) K)
    (h11 : M₁₁.det ≠ 0)
    (hS : (M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂).det ≠ 0) :
    let E := M₁₁⁻¹
    let P := M₂₁ * E
    let Q := E * M₁₂
    let S := M₂₂ - M₂₁ * Q
    let T := S⁻¹
    let U := -(Q * T)
    let V := -(T * P)
    let W := E + Q * (T * P)
    Matrix.fromBlocks W U V T * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = 1 := by
  intro E P Q S T U V W
  have hEM : E * M₁₁ = 1 := Matrix.nonsing_inv_mul _ h11.isUnit
  have hME : M₁₁ * E = 1 := Matrix.mul_nonsing_inv _ h11.isUnit
  have hSeq : S = M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂ := by
    simp [S, Q, E, Matrix.mul_assoc]
  have hS' : S.det ≠ 0 := by rw [hSeq]; exact hS
  have hTS : T * S = 1 := Matrix.nonsing_inv_mul _ hS'.isUnit
  have hST : S * T = 1 := Matrix.mul_nonsing_inv _ hS'.isUnit
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc W * M₁₁ + U * M₂₁
        = (E + Q * (T * P)) * M₁₁ + (-(Q * T)) * M₂₁ := rfl
      _ = E * M₁₁ + Q * (T * (P * M₁₁)) - Q * (T * M₂₁) := by
          simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
      _ = 1 + Q * (T * M₂₁) - Q * (T * M₂₁) := by
          have hPM : P * M₁₁ = M₂₁ := by simp [P, Matrix.mul_assoc, hEM]
          rw [hEM, hPM]
      _ = 1 := add_sub_cancel_right _ _
  · calc W * M₁₂ + U * M₂₂
        = (E + Q * (T * P)) * M₁₂ + (-(Q * T)) * M₂₂ := rfl
      _ = E * M₁₂ + Q * T * (P * M₁₂) - Q * T * M₂₂ := by
          simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
      _ = Q + Q * T * (M₂₁ * Q) - Q * T * M₂₂ := by
          have hPM12 : P * M₁₂ = M₂₁ * Q := by simp [P, Q, Matrix.mul_assoc]
          rw [hPM12]
      _ = Q - Q * (T * (M₂₂ - M₂₁ * Q)) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ = Q - Q * (T * S) := rfl
      _ = 0 := by rw [hTS, Matrix.mul_one, sub_self]
  · calc V * M₁₁ + T * M₂₁
        = (-(T * P)) * M₁₁ + T * M₂₁ := rfl
      _ = -(T * (P * M₁₁)) + T * M₂₁ := by simp [Matrix.mul_assoc]
      _ = -(T * M₂₁) + T * M₂₁ := by
          have hPM : P * M₁₁ = M₂₁ := by simp [P, Matrix.mul_assoc, hEM]
          rw [hPM]
      _ = 0 := neg_add_cancel _
  · calc V * M₁₂ + T * M₂₂
        = (-(T * P)) * M₁₂ + T * M₂₂ := rfl
      _ = T * (M₂₂ - P * M₁₂) := by
          simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
      _ = T * S := by
          have hPM12 : P * M₁₂ = M₂₁ * Q := by simp [P, Q, Matrix.mul_assoc]
          rw [hPM12]
      _ = 1 := hTS

end SchurComplementAlgebra

section StrassenCircuitConstruction

/-- Matrix indices `(i, j) : Fin n × Fin n` as `Fin (n * n)`. -/
private def sqEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) :=
  (finProdFinEquiv).trans (Fin.castOrderIso rfl).toEquiv

/-- Link an `OAI.MatrixAlgorithm F n n n` onto `base`, reading left matrix `A` and right
matrix `B` from `F ⊕ (I ⊕ Fin r)`. -/
private def linkMatMul [Zero F] {I : Type*} {n : ℕ} (MM : OAI.MatrixAlgorithm F n n n)
    {r : ℕ} (base : DivProgram F I r)
    (A B : Fin n → Fin n → F ⊕ (I ⊕ Fin r)) :
    Σ r' : ℕ, DivProgram F I r' × (Fin n → Fin n → Fin r') × (Fin r → Fin r') :=
  let link : OAI.MatrixInput n n n → F ⊕ (I ⊕ Fin r)
    | .inl (i, j) => A i j
    | .inr (j, k) => B j k
  let mm := ofOAIProgram MM.program
  ⟨r + MM.registers,
    linkProgram base link mm,
    fun i k => linkRef r link mm (MM.output i k).rev,
    Fin.castAdd MM.registers⟩

private lemma linkMatMul_cost [Zero F] {I : Type*} {n : ℕ}
    (MM : OAI.MatrixAlgorithm F n n n) {r : ℕ} (base : DivProgram F I r)
    (A B : Fin n → Fin n → F ⊕ (I ⊕ Fin r)) :
    (linkMatMul MM base A B).2.1.cost = base.cost + MM.cost := by
  simp only [linkMatMul, linkProgram_cost, ofOAIProgram_cost, OAI.MatrixAlgorithm.cost]

private lemma linkMatMul_noDivZeroOn [Field F] {K I : Type*} [Field K]
    (s : F →+* K) (x : I → K) {n : ℕ} (MM : OAI.MatrixAlgorithm F n n n)
    {r : ℕ} (base : DivProgram F I r) (hb : base.NoDivZeroOn s x)
    (A B : Fin n → Fin n → F ⊕ (I ⊕ Fin r)) :
    (linkMatMul MM base A B).2.1.NoDivZeroOn s x := by
  dsimp only [linkMatMul]
  refine noDivZeroOn_linkProgram s x base hb _ (ofOAIProgram MM.program) ?_
  exact DivProgram.noDivZeroOn_of_isDivFree _ _ _ (ofOAIProgram_isDivFree MM.program)

private lemma linkMatMul_eval_old [Zero F] {K I : Type*} [Field K] (s : F → K) (x : I → K)
    {n : ℕ} (MM : OAI.MatrixAlgorithm F n n n) {r : ℕ} (base : DivProgram F I r)
    (A B : Fin n → Fin n → F ⊕ (I ⊕ Fin r)) (u : Fin r) :
    (linkMatMul MM base A B).2.1.eval s x ((linkMatMul MM base A B).2.2.2 u) =
      base.eval s x u :=
  eval_linkProgram_castAdd s x base _ (ofOAIProgram MM.program) u

private def evalPort [Field F] {K I : Type*} [Field K] (s : F → K) (x : I → K) {r : ℕ}
    (base : DivProgram F I r) : F ⊕ (I ⊕ Fin r) → K
  | .inl c => s c
  | .inr (.inl i) => x i
  | .inr (.inr u) => base.eval s x u

private lemma linkMatMul_eval_out [Field F] {K I : Type*} [Field K]
    (s : F →+* K) (x : I → K) {n : ℕ} (MM : OAI.MatrixAlgorithm F n n n)
    (hMM : OAI.FormalCorrect MM) {r : ℕ} (base : DivProgram F I r)
    (A B : Fin n → Fin n → F ⊕ (I ⊕ Fin r)) (i k : Fin n) :
    (linkMatMul MM base A B).2.1.eval s x ((linkMatMul MM base A B).2.2.1 i k) =
      ∑ j : Fin n, evalPort s x base (A i j) * evalPort s x base (B j k) := by
  dsimp only [linkMatMul]
  rw [eval_linkProgram_linkRef, ofOAIProgram_eval, hMM i k, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
  have h1 : evalLink s x base (fun x => match x with | .inl (i, j) => A i j | .inr (j, k) => B j k)
      (Sum.inl (i, j) : OAI.MatrixInput n n n) = evalPort s x base (A i j) := by
    simp only [evalLink]
    cases A i j with
    | inl c => rfl
    | inr y => cases y <;> rfl
  have h2 : evalLink s x base (fun x => match x with | .inl (i, j) => A i j | .inr (j, k) => B j k)
      (Sum.inr (j, k) : OAI.MatrixInput n n n) = evalPort s x base (B j k) := by
    simp only [evalLink]
    cases B j k with
    | inl c => rfl
    | inr y => cases y <;> rfl
  exact congrArg₂ (· * ·) h1 h2

/-- Compute `A + B` entrywise for two `n × n` matrices of registers in `base`. -/
private def matAddReg {F I : Type*} {n r : ℕ} (base : DivProgram F I r)
    (A B : Fin n → Fin n → Fin r) :
    Σ r' : ℕ, DivProgram F I r' × (Fin n → Fin n → Fin r') × (Fin r → Fin r') :=
  let e := sqEquiv n
  ⟨r + n * n,
    appendFinGates base (n * n) fun idx =>
      let p := e.symm idx
      .add (A p.1 p.2) (B p.1 p.2),
    fun i j => Fin.natAdd r (e (i, j)),
    Fin.castAdd (n * n)⟩

private lemma matAddReg_cost {F I : Type*} {n r : ℕ} (base : DivProgram F I r)
    (A B : Fin n → Fin n → Fin r) :
    (matAddReg base A B).2.1.cost = base.cost + n * n := by
  simpa [matAddReg] using
    appendFinGates_cost_eq base 1 (n * n) _ fun _ => by simp [DivGate.cost]

private lemma matAddReg_noDivZeroOn {F K I : Type*} [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (hb : base.NoDivZeroOn s x)
    (A B : Fin n → Fin n → Fin r) :
    (matAddReg base A B).2.1.NoDivZeroOn s x :=
  appendFinGates_noDivZeroOn s x base hb (n * n) _ fun k a b h => by cases h

private lemma matAddReg_eval_out {F K I : Type*} [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (A B : Fin n → Fin n → Fin r) (i j : Fin n) :
    (matAddReg base A B).2.1.eval s x ((matAddReg base A B).2.2.1 i j) =
      base.eval s x (A i j) + base.eval s x (B i j) := by
  dsimp only [matAddReg]
  rw [appendFinGates_eval_right]
  simp [DivProgram.evalGate]

private lemma matAddReg_eval_old {F K I : Type*} [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (A B : Fin n → Fin n → Fin r) (u : Fin r) :
    (matAddReg base A B).2.1.eval s x ((matAddReg base A B).2.2.2 u) = base.eval s x u :=
  appendFinGates_eval_left s x base (n * n) _ u

/-- Compute `A_in - B` entrywise where `A_in` comes from inputs `I` and `B` from registers. -/
private def matSubInputReg {F I : Type*} {n r : ℕ} (base : DivProgram F I r)
    (A_in : Fin n → Fin n → I) (B : Fin n → Fin n → Fin r) :
    Σ r' : ℕ, DivProgram F I r' × (Fin n → Fin n → Fin r') × (Fin r → Fin r') :=
  let e := sqEquiv n
  let p1 := appendFinGates base (n * n) fun idx =>
    let p := e.symm idx
    .input (A_in p.1 p.2)
  let p2 := appendFinGates p1 (n * n) fun idx =>
    let p := e.symm idx
    .sub (Fin.natAdd r idx) (Fin.castAdd (n * n) (B p.1 p.2))
  ⟨(r + n * n) + n * n,
    p2,
    fun i j => Fin.natAdd (r + n * n) (e (i, j)),
    fun u => Fin.castAdd (n * n) (Fin.castAdd (n * n) u)⟩

private lemma matSubInputReg_cost {F I : Type*} {n r : ℕ} (base : DivProgram F I r)
    (A_in : Fin n → Fin n → I) (B : Fin n → Fin n → Fin r) :
    (matSubInputReg base A_in B).2.1.cost = base.cost + n * n := by
  dsimp only [matSubInputReg]
  have h1 := appendFinGates_cost_eq base 0 (n * n)
    (fun idx => .input (A_in ((sqEquiv n).symm idx).1 ((sqEquiv n).symm idx).2))
    (fun _ => by simp [DivGate.cost])
  have h2 := appendFinGates_cost_eq
    (appendFinGates base (n * n)
      (fun idx => .input (A_in ((sqEquiv n).symm idx).1 ((sqEquiv n).symm idx).2)))
    1 (n * n)
    (fun idx => .sub (Fin.natAdd r idx)
      (Fin.castAdd (n * n) (B ((sqEquiv n).symm idx).1 ((sqEquiv n).symm idx).2)))
    (fun _ => by simp [DivGate.cost])
  omega

private lemma matSubInputReg_noDivZeroOn {F K I : Type*} [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (hb : base.NoDivZeroOn s x)
    (A_in : Fin n → Fin n → I) (B : Fin n → Fin n → Fin r) :
    (matSubInputReg base A_in B).2.1.NoDivZeroOn s x := by
  dsimp only [matSubInputReg]
  refine appendFinGates_noDivZeroOn s x _ ?_ (n * n) _ (fun k a b h => by cases h)
  exact appendFinGates_noDivZeroOn s x base hb (n * n) _ fun k a b h => by cases h

private lemma matSubInputReg_eval_out {F K I : Type*} [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (A_in : Fin n → Fin n → I)
    (B : Fin n → Fin n → Fin r) (i j : Fin n) :
    (matSubInputReg base A_in B).2.1.eval s x ((matSubInputReg base A_in B).2.2.1 i j) =
      x (A_in i j) - base.eval s x (B i j) := by
  dsimp only [matSubInputReg]
  rw [appendFinGates_eval_right]
  simp only [DivProgram.evalGate, Equiv.symm_apply_apply]
  rw [appendFinGates_eval_right, appendFinGates_eval_left]
  simp [DivProgram.evalGate]

private lemma matSubInputReg_eval_old {F K I : Type*} [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (A_in : Fin n → Fin n → I)
    (B : Fin n → Fin n → Fin r) (u : Fin r) :
    (matSubInputReg base A_in B).2.1.eval s x ((matSubInputReg base A_in B).2.2.2 u) =
      base.eval s x u := by
  dsimp only [matSubInputReg]
  rw [appendFinGates_eval_left, appendFinGates_eval_left]

/-- Compute `-A` entrywise for a matrix of registers `A` in `base`. -/
private def matNegReg {F I : Type*} [Zero F] {n r : ℕ} (base : DivProgram F I r)
    (A : Fin n → Fin n → Fin r) :
    Σ r' : ℕ, DivProgram F I r' × (Fin n → Fin n → Fin r') × (Fin r → Fin r') :=
  let e := sqEquiv n
  let p1 := DivProgram.snoc base (.constant 0)
  let p2 := appendFinGates p1 (n * n) fun idx =>
    let p := e.symm idx
    .sub (Fin.last r) ((A p.1 p.2).castSucc)
  ⟨(r + 1) + n * n,
    p2,
    fun i j => Fin.natAdd (r + 1) (e (i, j)),
    fun u => Fin.castAdd (n * n) u.castSucc⟩

private lemma matNegReg_cost {F I : Type*} [Zero F] {n r : ℕ} (base : DivProgram F I r)
    (A : Fin n → Fin n → Fin r) :
    (matNegReg base A).2.1.cost = base.cost + n * n := by
  dsimp only [matNegReg]
  have h := appendFinGates_cost_eq (DivProgram.snoc base (.constant (0 : F))) 1 (n * n)
    (fun idx => .sub (Fin.last r) (A ((sqEquiv n).symm idx).1 ((sqEquiv n).symm idx).2).castSucc)
    fun _ => by simp [DivGate.cost]
  simp only [DivProgram.cost, DivGate.cost] at h
  omega

private lemma matNegReg_noDivZeroOn {F K I : Type*} [Zero F] [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (hb : base.NoDivZeroOn s x)
    (A : Fin n → Fin n → Fin r) :
    (matNegReg base A).2.1.NoDivZeroOn s x := by
  dsimp only [matNegReg]
  refine appendFinGates_noDivZeroOn s x _ ?_ (n * n) _ (fun k a b h => by cases h)
  exact ⟨hb, trivial⟩

private lemma matNegReg_eval_out {F K I : Type*} [Field F] [Field K] (s : F →+* K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (A : Fin n → Fin n → Fin r) (i j : Fin n) :
    (matNegReg base A).2.1.eval s x ((matNegReg base A).2.2.1 i j) =
      -base.eval s x (A i j) := by
  dsimp only [matNegReg]
  rw [appendFinGates_eval_right]
  simp only [DivProgram.evalGate, Equiv.symm_apply_apply, DivProgram.eval]
  erw [Fin.lastCases_last]
  simp [Fin.lastCases_castSucc]

private lemma matNegReg_eval_old {F K I : Type*} [Zero F] [Field K] (s : F → K) (x : I → K)
    {n r : ℕ} (base : DivProgram F I r) (A : Fin n → Fin n → Fin r) (u : Fin r) :
    (matNegReg base A).2.1.eval s x ((matNegReg base A).2.2.2 u) = base.eval s x u := by
  dsimp only [matNegReg]
  rw [appendFinGates_eval_left]
  simp [DivProgram.eval, Fin.lastCases_castSucc]

/-- Block equivalence `Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))`. -/
private def blockEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (Fin.castOrderIso (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1))).toEquiv

/-- Output bundle of Strassen's `(inv, det)` algorithm at size `2 ^ k`. -/
private structure StrassenInvDetOut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ k)) registers
  invOut : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  detOut : Fin registers

private structure Stage1AOut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers

private structure Stage1BOut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  P : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers

private structure Stage1COut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  P : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  Q : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers

private structure Stage1DOut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  P : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  Q : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  R : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers

private structure Stage1Out (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  P : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  Q : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  S : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers

private def inBlock11 (k : ℕ) (i j : Fin (2 ^ k)) : SquareMatrixInput (2 ^ (k + 1)) :=
  (blockEquiv k (.inl i), blockEquiv k (.inl j))

private def inBlock12 (k : ℕ) (i j : Fin (2 ^ k)) : SquareMatrixInput (2 ^ (k + 1)) :=
  (blockEquiv k (.inl i), blockEquiv k (.inr j))

private def inBlock21 (k : ℕ) (i j : Fin (2 ^ k)) : SquareMatrixInput (2 ^ (k + 1)) :=
  (blockEquiv k (.inr i), blockEquiv k (.inl j))

private def inBlock22 (k : ℕ) (i j : Fin (2 ^ k)) : SquareMatrixInput (2 ^ (k + 1)) :=
  (blockEquiv k (.inr i), blockEquiv k (.inr j))

private noncomputable def strassenStage1A {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k) : Stage1AOut F k :=
  let link1 : SquareMatrixInput (2 ^ k) → F ⊕ (SquareMatrixInput (2 ^ (k + 1)) ⊕ Fin 0) :=
    fun (i, j) => .inr (.inl (inBlock11 k i j))
  { registers := 0 + rec.registers
    program := linkProgram DivProgram.nil link1 rec.program
    E := fun i j => linkRef 0 link1 rec.program (rec.invOut i j)
    det1 := linkRef 0 link1 rec.program rec.detOut }

private noncomputable def strassenStage1B {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (st : Stage1AOut F k) : Stage1BOut F k :=
  let s2 := linkMatMul mm st.program
    (fun i j => .inr (.inl (inBlock21 k i j)))
    (fun i j => .inr (.inr (st.E i j)))
  { registers := s2.1
    program := s2.2.1
    E := fun i j => s2.2.2.2 (st.E i j)
    det1 := s2.2.2.2 st.det1
    P := s2.2.2.1 }

private noncomputable def strassenStage1C {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (st : Stage1BOut F k) : Stage1COut F k :=
  let s3 := linkMatMul mm st.program
    (fun i j => .inr (.inr (st.E i j)))
    (fun i j => .inr (.inl (inBlock12 k i j)))
  { registers := s3.1
    program := s3.2.1
    E := fun i j => s3.2.2.2 (st.E i j)
    det1 := s3.2.2.2 st.det1
    P := fun i j => s3.2.2.2 (st.P i j)
    Q := s3.2.2.1 }

private noncomputable def strassenStage1D {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (st : Stage1COut F k) : Stage1DOut F k :=
  let s4 := linkMatMul mm st.program
    (fun i j => .inr (.inl (inBlock21 k i j)))
    (fun i j => .inr (.inr (st.Q i j)))
  { registers := s4.1
    program := s4.2.1
    E := fun i j => s4.2.2.2 (st.E i j)
    det1 := s4.2.2.2 st.det1
    P := fun i j => s4.2.2.2 (st.P i j)
    Q := fun i j => s4.2.2.2 (st.Q i j)
    R := s4.2.2.1 }

private noncomputable def strassenStage1 {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) :
    Stage1Out F k :=
  let st := strassenStage1D mm (strassenStage1C mm (strassenStage1B mm (strassenStage1A rec)))
  let s5 := matSubInputReg st.program (inBlock22 k) st.R
  { registers := s5.1
    program := s5.2.1
    E := fun i j => s5.2.2.2 (st.E i j)
    det1 := s5.2.2.2 st.det1
    P := fun i j => s5.2.2.2 (st.P i j)
    Q := fun i j => s5.2.2.2 (st.Q i j)
    S := s5.2.2.1 }

private lemma strassenStage1_cost {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) :
    (strassenStage1 rec mm).program.cost =
      rec.program.cost + 3 * mm.cost + 2 ^ k * 2 ^ k := by
  dsimp only [strassenStage1, strassenStage1D, strassenStage1C, strassenStage1B, strassenStage1A]
  rw [matSubInputReg_cost, linkMatMul_cost, linkMatMul_cost, linkMatMul_cost, linkProgram_cost]
  simp only [DivProgram.cost]
  omega

private structure Stage2AOut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  P : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  Q : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  T : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  detS : Fin registers

private structure Stage2BOut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  P : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  Q : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  T : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  detS : Fin registers
  QT : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers

private structure Stage2COut (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  Q : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  T : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  detS : Fin registers
  QT : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  TP : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers

private structure Stage2Out (F : Type*) (k : ℕ) where
  registers : ℕ
  program : DivProgram F (SquareMatrixInput (2 ^ (k + 1))) registers
  E : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  det1 : Fin registers
  T : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  detS : Fin registers
  QT : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  TP : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers
  QTP : Fin (2 ^ k) → Fin (2 ^ k) → Fin registers

private noncomputable def strassenStage2A {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k)
    (st1 : Stage1Out F k) : Stage2AOut F k :=
  let link6 : SquareMatrixInput (2 ^ k) → F ⊕ (SquareMatrixInput (2 ^ (k + 1)) ⊕ Fin st1.registers) :=
    fun (i, j) => .inr (.inr (st1.S i j))
  let sh6 : Fin st1.registers → Fin (st1.registers + rec.registers) := Fin.castAdd rec.registers
  { registers := st1.registers + rec.registers
    program := linkProgram st1.program link6 rec.program
    E := fun i j => sh6 (st1.E i j)
    det1 := sh6 st1.det1
    P := fun i j => sh6 (st1.P i j)
    Q := fun i j => sh6 (st1.Q i j)
    T := fun i j => linkRef st1.registers link6 rec.program (rec.invOut i j)
    detS := linkRef st1.registers link6 rec.program rec.detOut }

private noncomputable def strassenStage2B {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (st : Stage2AOut F k) : Stage2BOut F k :=
  let s7 := linkMatMul mm st.program
    (fun i j => .inr (.inr (st.Q i j)))
    (fun i j => .inr (.inr (st.T i j)))
  { registers := s7.1
    program := s7.2.1
    E := fun i j => s7.2.2.2 (st.E i j)
    det1 := s7.2.2.2 st.det1
    P := fun i j => s7.2.2.2 (st.P i j)
    Q := fun i j => s7.2.2.2 (st.Q i j)
    T := fun i j => s7.2.2.2 (st.T i j)
    detS := s7.2.2.2 st.detS
    QT := s7.2.2.1 }

private noncomputable def strassenStage2C {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (st : Stage2BOut F k) : Stage2COut F k :=
  let s8 := linkMatMul mm st.program
    (fun i j => .inr (.inr (st.T i j)))
    (fun i j => .inr (.inr (st.P i j)))
  { registers := s8.1
    program := s8.2.1
    E := fun i j => s8.2.2.2 (st.E i j)
    det1 := s8.2.2.2 st.det1
    Q := fun i j => s8.2.2.2 (st.Q i j)
    T := fun i j => s8.2.2.2 (st.T i j)
    detS := s8.2.2.2 st.detS
    QT := fun i j => s8.2.2.2 (st.QT i j)
    TP := s8.2.2.1 }

private noncomputable def strassenStage2 {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (st1 : Stage1Out F k) : Stage2Out F k :=
  let st := strassenStage2C mm (strassenStage2B mm (strassenStage2A rec st1))
  let s9 := linkMatMul mm st.program
    (fun i j => .inr (.inr (st.Q i j)))
    (fun i j => .inr (.inr (st.TP i j)))
  { registers := s9.1
    program := s9.2.1
    E := fun i j => s9.2.2.2 (st.E i j)
    det1 := s9.2.2.2 st.det1
    T := fun i j => s9.2.2.2 (st.T i j)
    detS := s9.2.2.2 st.detS
    QT := fun i j => s9.2.2.2 (st.QT i j)
    TP := fun i j => s9.2.2.2 (st.TP i j)
    QTP := s9.2.2.1 }

private lemma strassenStage2_cost {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (st1 : Stage1Out F k) :
    (strassenStage2 rec mm st1).program.cost =
      st1.program.cost + rec.program.cost + 3 * mm.cost := by
  dsimp only [strassenStage2, strassenStage2C, strassenStage2B, strassenStage2A]
  rw [linkMatMul_cost, linkMatMul_cost, linkMatMul_cost, linkProgram_cost]
  omega

private def stage3InvOut (k r : ℕ)
    (W U V T : Fin (2 ^ k) → Fin (2 ^ k) → Fin r)
    (i j : Fin (2 ^ (k + 1))) : Fin (r + 1) :=
  match (blockEquiv k).symm i, (blockEquiv k).symm j with
  | .inl a, .inl b => (W a b).castSucc
  | .inl a, .inr b => (U a b).castSucc
  | .inr a, .inl b => (V a b).castSucc
  | .inr a, .inr b => (T a b).castSucc

private noncomputable def strassenStage3 {F : Type*} [Field F] {k : ℕ}
    (st2 : Stage2Out F k) : StrassenInvDetOut F (k + 1) :=
  let s10a := matAddReg st2.program st2.E st2.QTP
  let s10b := matNegReg s10a.2.1 (fun i j => s10a.2.2.2 (st2.QT i j))
  let s10c := matNegReg s10b.2.1 (fun i j => s10b.2.2.2 (s10a.2.2.2 (st2.TP i j)))
  let p11 := DivProgram.snoc s10c.2.1
    (.mul (s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.2 st2.det1)))
          (s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.2 st2.detS))))
  { registers := s10c.1 + 1
    program := p11
    invOut := stage3InvOut k s10c.1
      (fun i j => s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.1 i j)))
      (fun i j => s10c.2.2.2 (s10b.2.2.1 i j))
      (fun i j => s10c.2.2.1 i j)
      (fun i j => s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.2 (st2.T i j))))
    detOut := Fin.last s10c.1 }

private lemma strassenStage3_cost {F : Type*} [Field F] {k : ℕ}
    (st2 : Stage2Out F k) :
    (strassenStage3 st2).program.cost = st2.program.cost + 3 * (2 ^ k * 2 ^ k) + 1 := by
  dsimp only [strassenStage3]
  simp only [DivProgram.cost, DivGate.cost]
  rw [matNegReg_cost, matNegReg_cost, matAddReg_cost]
  omega

/-- One inductive step of Strassen's (1969) `(inv, det)` construction from size `2 ^ k` to `2 ^ (k + 1)`. -/
private noncomputable def strassenInvDetStep {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) :
    StrassenInvDetOut F (k + 1) :=
  strassenStage3 (strassenStage2 rec mm (strassenStage1 rec mm))

/-- Strassen's (1969) recursive block Schur-complement algorithm computing both `A⁻¹` and
`det(A)` at size `2 ^ k`. -/
private noncomputable def strassenInvDet {F : Type*} [Field F]
    (MM : ∀ k : ℕ, OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) :
    (k : ℕ) → StrassenInvDetOut F k
  | 0 =>
    let p0 : DivProgram F (SquareMatrixInput (2 ^ 0)) 1 := DivProgram.snoc .nil (.input (0, 0))
    let p1 : DivProgram F (SquareMatrixInput (2 ^ 0)) 2 := DivProgram.snoc p0 (.constant 1)
    let p2 : DivProgram F (SquareMatrixInput (2 ^ 0)) 3 := DivProgram.snoc p1 (.div 1 0)
    { registers := 3
      program := p2
      invOut := fun _ _ => 2
      detOut := 0 }
  | k + 1 => strassenInvDetStep (strassenInvDet MM k) (MM k)

private lemma strassenInvDetStep_cost_le {F : Type*} [Field F] {k : ℕ}
    (rec : StrassenInvDetOut F k)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) :
    (strassenInvDetStep rec mm).program.cost ≤
      2 * rec.program.cost + 6 * mm.cost + 5 * 2 ^ (2 * k) := by
  unfold strassenInvDetStep
  rw [strassenStage3_cost, strassenStage2_cost, strassenStage1_cost]
  have hn : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
  have hge : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  omega

private lemma strassenInvDet_cost_le {F : Type*} [Field F]
    (MM : ∀ k : ℕ, OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) :
    (k : ℕ) →
      (strassenInvDet MM k).program.cost ≤
        match k with
        | 0 => 1
        | k' + 1 => 2 * (strassenInvDet MM k').program.cost + 6 * (MM k').cost + 5 * 2 ^ (2 * k')
  | 0 => by simp [strassenInvDet, DivProgram.cost, DivGate.cost]
  | k + 1 => strassenInvDetStep_cost_le (strassenInvDet MM k) (MM k)

private def StrassenInvDetCorrect {F : Type*} [Field F] (K : Type*) [Field K] (k : ℕ)
    (out : StrassenInvDetOut F k) : Prop :=
  ∀ (s : F →+* K) (x : SquareMatrixInput (2 ^ k) → K),
    let M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K := Matrix.of fun i j => x (i, j)
    LeadingPrincipalMinorsNonzero M →
      out.program.NoDivZeroOn s x ∧
      (Matrix.of fun i j => out.program.eval s x (out.invOut i j)) * M = 1 ∧
      out.program.eval s x out.detOut = M.det

private lemma strassenStage1A_spec {F : Type*} [Field F] {k : ℕ}
    {K : Type*} [Field K]
    (rec : StrassenInvDetOut F k) (hrec : StrassenInvDetCorrect K k rec)
    (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    (hM : LeadingPrincipalMinorsNonzero (Matrix.of fun i j => x (i, j))) :
    let st := strassenStage1A rec
    let M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) K := Matrix.of fun i j => x (i, j)
    let B := M.reindex (blockEquiv k).symm (blockEquiv k).symm
    let M₁₁ := B.toBlocks₁₁
    st.program.NoDivZeroOn s x ∧
      (∀ i j, st.program.eval s x (st.E i j) = M₁₁⁻¹ i j) ∧
      st.program.eval s x st.det1 = M₁₁.det := by
  intro st M B M₁₁
  have hM11 : LeadingPrincipalMinorsNonzero M₁₁ := leadingPrincipalMinorsNonzero_toBlocks₁₁ M hM
  have hdet11 : M₁₁.det ≠ 0 := leadingPrincipalMinorsNonzero_det hM11
  dsimp only [st, strassenStage1A]
  set link1 : SquareMatrixInput (2 ^ k) → F ⊕ (SquareMatrixInput (2 ^ (k + 1)) ⊕ Fin 0) :=
    fun (i, j) => .inr (.inl (inBlock11 k i j))
  have hx11 : evalLink s x DivProgram.nil link1 = fun ij => M₁₁ ij.1 ij.2 := by
    ext ⟨i, j⟩
    simp [evalLink, link1, inBlock11, M₁₁, B, M, Matrix.toBlocks₁₁, Matrix.reindex_apply]
  have hrec1 := hrec s (fun ij => M₁₁ ij.1 ij.2) hM11
  have hndz : (linkProgram DivProgram.nil link1 rec.program).NoDivZeroOn s x := by
    refine noDivZeroOn_linkProgram s x DivProgram.nil (by simp [DivProgram.NoDivZeroOn]) link1 rec.program ?_
    rw [hx11]
    exact hrec1.1
  have hE : (Matrix.of fun i j =>
      (linkProgram DivProgram.nil link1 rec.program).eval s x
        (linkRef 0 link1 rec.program (rec.invOut i j))) = M₁₁⁻¹ := by
    have hmul : (Matrix.of fun i j =>
        (linkProgram DivProgram.nil link1 rec.program).eval s x
          (linkRef 0 link1 rec.program (rec.invOut i j))) * M₁₁ = 1 := by
      have h := hrec1.2.1
      have hMeq : (Matrix.of fun i j => M₁₁ (i, j).1 (i, j).2) = M₁₁ := by ext i j; rfl
      have hL : (Matrix.of fun i j =>
          (linkProgram DivProgram.nil link1 rec.program).eval s x
            (linkRef 0 link1 rec.program (rec.invOut i j))) =
          Matrix.of fun i j =>
            rec.program.eval s (fun ij => M₁₁ ij.1 ij.2) (rec.invOut i j) := by
        ext i j
        dsimp only [Matrix.of_apply]
        rw [eval_linkProgram_linkRef, hx11]
      rw [hL, ← hMeq]
      exact h
    calc _ = _ * (M₁₁ * M₁₁⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet11.isUnit, Matrix.mul_one]
      _ = (_ * M₁₁) * M₁₁⁻¹ := by rw [Matrix.mul_assoc]
      _ = M₁₁⁻¹ := by rw [hmul, Matrix.one_mul]
  refine ⟨hndz, fun i j => congrFun (congrFun hE i) j, ?_⟩
  rw [eval_linkProgram_linkRef, hx11]
  exact hrec1.2.2

private lemma strassenStage1B_spec {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm)
    (st : Stage1AOut F k)
    {K : Type*} [Field K] (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    {Emat : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K} {det1val : K}
    (hst_ndz : st.program.NoDivZeroOn s x)
    (hE : ∀ i j, st.program.eval s x (st.E i j) = Emat i j)
    (hdet1 : st.program.eval s x st.det1 = det1val) :
    let st' := strassenStage1B mm st
    let M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) K := Matrix.of fun i j => x (i, j)
    let M₂₁ := (M.reindex (blockEquiv k).symm (blockEquiv k).symm).toBlocks₂₁
    st'.program.NoDivZeroOn s x ∧
      (∀ i j, st'.program.eval s x (st'.E i j) = Emat i j) ∧
      st'.program.eval s x st'.det1 = det1val ∧
      (∀ i j, st'.program.eval s x (st'.P i j) = (M₂₁ * Emat) i j) := by
  intro st' M M₂₁
  dsimp only [st', strassenStage1B]
  refine ⟨linkMatMul_noDivZeroOn s x mm st.program hst_ndz _ _, ?_, ?_, ?_⟩
  · intro i j; rw [linkMatMul_eval_old, hE i j]
  · rw [linkMatMul_eval_old, hdet1]
  · intro i j
    rw [linkMatMul_eval_out s x mm hmm st.program _ _ i j]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [evalPort]
    rw [hE l j]
    rfl

private lemma strassenStage1C_spec {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm)
    (st : Stage1BOut F k)
    {K : Type*} [Field K] (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    {Emat Pmat : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K} {det1val : K}
    (hst_ndz : st.program.NoDivZeroOn s x)
    (hE : ∀ i j, st.program.eval s x (st.E i j) = Emat i j)
    (hdet1 : st.program.eval s x st.det1 = det1val)
    (hP : ∀ i j, st.program.eval s x (st.P i j) = Pmat i j) :
    let st' := strassenStage1C mm st
    let M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) K := Matrix.of fun i j => x (i, j)
    let M₁₂ := (M.reindex (blockEquiv k).symm (blockEquiv k).symm).toBlocks₁₂
    st'.program.NoDivZeroOn s x ∧
      (∀ i j, st'.program.eval s x (st'.E i j) = Emat i j) ∧
      st'.program.eval s x st'.det1 = det1val ∧
      (∀ i j, st'.program.eval s x (st'.P i j) = Pmat i j) ∧
      (∀ i j, st'.program.eval s x (st'.Q i j) = (Emat * M₁₂) i j) := by
  intro st' M M₁₂
  dsimp only [st', strassenStage1C]
  refine ⟨linkMatMul_noDivZeroOn s x mm st.program hst_ndz _ _, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [linkMatMul_eval_old, hE i j]
  · rw [linkMatMul_eval_old, hdet1]
  · intro i j; rw [linkMatMul_eval_old, hP i j]
  · intro i j
    rw [linkMatMul_eval_out s x mm hmm st.program _ _ i j]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [evalPort]
    rw [hE i l]
    rfl

private lemma strassenStage1D_spec {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm)
    (st : Stage1COut F k)
    {K : Type*} [Field K] (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    {Emat Pmat Qmat : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K} {det1val : K}
    (hst_ndz : st.program.NoDivZeroOn s x)
    (hE : ∀ i j, st.program.eval s x (st.E i j) = Emat i j)
    (hdet1 : st.program.eval s x st.det1 = det1val)
    (hP : ∀ i j, st.program.eval s x (st.P i j) = Pmat i j)
    (hQ : ∀ i j, st.program.eval s x (st.Q i j) = Qmat i j) :
    let st' := strassenStage1D mm st
    let M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) K := Matrix.of fun i j => x (i, j)
    let M₂₁ := (M.reindex (blockEquiv k).symm (blockEquiv k).symm).toBlocks₂₁
    st'.program.NoDivZeroOn s x ∧
      (∀ i j, st'.program.eval s x (st'.E i j) = Emat i j) ∧
      st'.program.eval s x st'.det1 = det1val ∧
      (∀ i j, st'.program.eval s x (st'.P i j) = Pmat i j) ∧
      (∀ i j, st'.program.eval s x (st'.Q i j) = Qmat i j) ∧
      (∀ i j, st'.program.eval s x (st'.R i j) = (M₂₁ * Qmat) i j) := by
  intro st' M M₂₁
  dsimp only [st', strassenStage1D]
  refine ⟨linkMatMul_noDivZeroOn s x mm st.program hst_ndz _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [linkMatMul_eval_old, hE i j]
  · rw [linkMatMul_eval_old, hdet1]
  · intro i j; rw [linkMatMul_eval_old, hP i j]
  · intro i j; rw [linkMatMul_eval_old, hQ i j]
  · intro i j
    rw [linkMatMul_eval_out s x mm hmm st.program _ _ i j]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [evalPort]
    rw [hQ l j]
    rfl

private lemma strassenStage1_spec {F : Type*} [Field F] {k : ℕ}
    {K : Type*} [Field K]
    (rec : StrassenInvDetOut F k) (hrec : StrassenInvDetCorrect K k rec)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm)
    (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    (hM : LeadingPrincipalMinorsNonzero (Matrix.of fun i j => x (i, j))) :
    let st1 := strassenStage1 rec mm
    let M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) K := Matrix.of fun i j => x (i, j)
    let B := M.reindex (blockEquiv k).symm (blockEquiv k).symm
    let M₁₁ := B.toBlocks₁₁
    let M₁₂ := B.toBlocks₁₂
    let M₂₁ := B.toBlocks₂₁
    let M₂₂ := B.toBlocks₂₂
    st1.program.NoDivZeroOn s x ∧
      (∀ i j, st1.program.eval s x (st1.E i j) = M₁₁⁻¹ i j) ∧
      st1.program.eval s x st1.det1 = M₁₁.det ∧
      (∀ i j, st1.program.eval s x (st1.P i j) = (M₂₁ * M₁₁⁻¹) i j) ∧
      (∀ i j, st1.program.eval s x (st1.Q i j) = (M₁₁⁻¹ * M₁₂) i j) ∧
      (∀ i j, st1.program.eval s x (st1.S i j) = (M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂) i j) := by
  intro st1 M B M₁₁ M₁₂ M₂₁ M₂₂
  obtain ⟨ha_ndz, ha_E, ha_det1⟩ := strassenStage1A_spec rec hrec s x hM
  obtain ⟨hb_ndz, hb_E, hb_det1, hb_P⟩ :=
    strassenStage1B_spec mm hmm (strassenStage1A rec) s x ha_ndz ha_E ha_det1
  obtain ⟨hc_ndz, hc_E, hc_det1, hc_P, hc_Q⟩ :=
    strassenStage1C_spec mm hmm (strassenStage1B mm (strassenStage1A rec)) s x
      hb_ndz hb_E hb_det1 hb_P
  obtain ⟨hd_ndz, hd_E, hd_det1, hd_P, hd_Q, hd_R⟩ :=
    strassenStage1D_spec mm hmm
      (strassenStage1C mm (strassenStage1B mm (strassenStage1A rec))) s x
      hc_ndz hc_E hc_det1 hc_P hc_Q
  dsimp only [st1, strassenStage1]
  refine ⟨matSubInputReg_noDivZeroOn s x _ hd_ndz _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [matSubInputReg_eval_old, hd_E i j]
  · rw [matSubInputReg_eval_old, hd_det1]
  · intro i j; rw [matSubInputReg_eval_old, hd_P i j]
  · intro i j; rw [matSubInputReg_eval_old, hd_Q i j]
  · intro i j
    rw [matSubInputReg_eval_out, hd_R i j]
    have h22 : x (inBlock22 k i j) = M₂₂ i j := by
      simp [inBlock22, M₂₂, B, M, Matrix.toBlocks₂₂, Matrix.reindex_apply]
    rw [h22, Matrix.mul_assoc]
    rfl

private lemma strassenStage2A_spec {F : Type*} [Field F] {k : ℕ}
    {K : Type*} [Field K]
    (rec : StrassenInvDetOut F k) (hrec : StrassenInvDetCorrect K k rec)
    (st1 : Stage1Out F k)
    (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    {Emat Pmat Qmat Smat : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K} {det1val : K}
    (hst1_ndz : st1.program.NoDivZeroOn s x)
    (hE : ∀ i j, st1.program.eval s x (st1.E i j) = Emat i j)
    (hdet1 : st1.program.eval s x st1.det1 = det1val)
    (hP : ∀ i j, st1.program.eval s x (st1.P i j) = Pmat i j)
    (hQ : ∀ i j, st1.program.eval s x (st1.Q i j) = Qmat i j)
    (hS : ∀ i j, st1.program.eval s x (st1.S i j) = Smat i j)
    (hSlpm : LeadingPrincipalMinorsNonzero Smat) :
    let st := strassenStage2A rec st1
    st.program.NoDivZeroOn s x ∧
      (∀ i j, st.program.eval s x (st.E i j) = Emat i j) ∧
      st.program.eval s x st.det1 = det1val ∧
      (∀ i j, st.program.eval s x (st.P i j) = Pmat i j) ∧
      (∀ i j, st.program.eval s x (st.Q i j) = Qmat i j) ∧
      (∀ i j, st.program.eval s x (st.T i j) = Smat⁻¹ i j) ∧
      st.program.eval s x st.detS = Smat.det := by
  intro st
  have hdetS : Smat.det ≠ 0 := leadingPrincipalMinorsNonzero_det hSlpm
  dsimp only [st, strassenStage2A]
  set link6 : SquareMatrixInput (2 ^ k) → F ⊕ (SquareMatrixInput (2 ^ (k + 1)) ⊕ Fin st1.registers) :=
    fun (i, j) => .inr (.inr (st1.S i j))
  have hx6 : evalLink s x st1.program link6 = fun ij => Smat ij.1 ij.2 := by
    ext ⟨i, j⟩; simp [evalLink, link6, hS i j]
  have hrec6 := hrec s (fun ij => Smat ij.1 ij.2) hSlpm
  have hp6_ndz : (linkProgram st1.program link6 rec.program).NoDivZeroOn s x := by
    refine noDivZeroOn_linkProgram s x st1.program hst1_ndz link6 rec.program ?_
    rw [hx6]; exact hrec6.1
  have hT6 : (Matrix.of fun i j =>
      (linkProgram st1.program link6 rec.program).eval s x
        (linkRef st1.registers link6 rec.program (rec.invOut i j))) = Smat⁻¹ := by
    have hmul : (Matrix.of fun i j =>
        (linkProgram st1.program link6 rec.program).eval s x
          (linkRef st1.registers link6 rec.program (rec.invOut i j))) * Smat = 1 := by
      have h := hrec6.2.1
      have hSeq : (Matrix.of fun i j => Smat (i, j).1 (i, j).2) = Smat := by ext i j; rfl
      have hL : (Matrix.of fun i j =>
          (linkProgram st1.program link6 rec.program).eval s x
            (linkRef st1.registers link6 rec.program (rec.invOut i j))) =
          Matrix.of fun i j =>
            rec.program.eval s (fun ij => Smat ij.1 ij.2) (rec.invOut i j) := by
        ext i j
        dsimp only [Matrix.of_apply]
        rw [eval_linkProgram_linkRef, hx6]
      rw [hL, ← hSeq]
      exact h
    calc _ = _ * (Smat * Smat⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdetS.isUnit, Matrix.mul_one]
      _ = (_ * Smat) * Smat⁻¹ := by rw [Matrix.mul_assoc]
      _ = Smat⁻¹ := by rw [hmul, Matrix.one_mul]
  refine ⟨hp6_ndz, ?_, ?_, ?_, ?_, fun i j => congrFun (congrFun hT6 i) j, ?_⟩
  · intro i j; rw [eval_linkProgram_castAdd, hE i j]
  · rw [eval_linkProgram_castAdd, hdet1]
  · intro i j; rw [eval_linkProgram_castAdd, hP i j]
  · intro i j; rw [eval_linkProgram_castAdd, hQ i j]
  · rw [eval_linkProgram_linkRef, hx6]; exact hrec6.2.2

private lemma strassenStage2B_spec {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm)
    (st : Stage2AOut F k)
    {K : Type*} [Field K] (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    {Emat Pmat Qmat Tmat : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K} {det1val detSval : K}
    (hst_ndz : st.program.NoDivZeroOn s x)
    (hE : ∀ i j, st.program.eval s x (st.E i j) = Emat i j)
    (hdet1 : st.program.eval s x st.det1 = det1val)
    (hP : ∀ i j, st.program.eval s x (st.P i j) = Pmat i j)
    (hQ : ∀ i j, st.program.eval s x (st.Q i j) = Qmat i j)
    (hT : ∀ i j, st.program.eval s x (st.T i j) = Tmat i j)
    (hdetS : st.program.eval s x st.detS = detSval) :
    let st' := strassenStage2B mm st
    st'.program.NoDivZeroOn s x ∧
      (∀ i j, st'.program.eval s x (st'.E i j) = Emat i j) ∧
      st'.program.eval s x st'.det1 = det1val ∧
      (∀ i j, st'.program.eval s x (st'.P i j) = Pmat i j) ∧
      (∀ i j, st'.program.eval s x (st'.Q i j) = Qmat i j) ∧
      (∀ i j, st'.program.eval s x (st'.T i j) = Tmat i j) ∧
      st'.program.eval s x st'.detS = detSval ∧
      (∀ i j, st'.program.eval s x (st'.QT i j) = (Qmat * Tmat) i j) := by
  intro st'
  dsimp only [st', strassenStage2B]
  refine ⟨linkMatMul_noDivZeroOn s x mm st.program hst_ndz _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [linkMatMul_eval_old, hE i j]
  · rw [linkMatMul_eval_old, hdet1]
  · intro i j; rw [linkMatMul_eval_old, hP i j]
  · intro i j; rw [linkMatMul_eval_old, hQ i j]
  · intro i j; rw [linkMatMul_eval_old, hT i j]
  · rw [linkMatMul_eval_old, hdetS]
  · intro i j
    rw [linkMatMul_eval_out s x mm hmm st.program _ _ i j]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [evalPort]; rw [hQ i l, hT l j]

private lemma strassenStage2C_spec {F : Type*} [Field F] {k : ℕ}
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm)
    (st : Stage2BOut F k)
    {K : Type*} [Field K] (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    {Emat Pmat Qmat Tmat QTmat : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K} {det1val detSval : K}
    (hst_ndz : st.program.NoDivZeroOn s x)
    (hE : ∀ i j, st.program.eval s x (st.E i j) = Emat i j)
    (hdet1 : st.program.eval s x st.det1 = det1val)
    (hP : ∀ i j, st.program.eval s x (st.P i j) = Pmat i j)
    (hQ : ∀ i j, st.program.eval s x (st.Q i j) = Qmat i j)
    (hT : ∀ i j, st.program.eval s x (st.T i j) = Tmat i j)
    (hdetS : st.program.eval s x st.detS = detSval)
    (hQT : ∀ i j, st.program.eval s x (st.QT i j) = QTmat i j) :
    let st' := strassenStage2C mm st
    st'.program.NoDivZeroOn s x ∧
      (∀ i j, st'.program.eval s x (st'.E i j) = Emat i j) ∧
      st'.program.eval s x st'.det1 = det1val ∧
      (∀ i j, st'.program.eval s x (st'.Q i j) = Qmat i j) ∧
      (∀ i j, st'.program.eval s x (st'.T i j) = Tmat i j) ∧
      st'.program.eval s x st'.detS = detSval ∧
      (∀ i j, st'.program.eval s x (st'.QT i j) = QTmat i j) ∧
      (∀ i j, st'.program.eval s x (st'.TP i j) = (Tmat * Pmat) i j) := by
  intro st'
  dsimp only [st', strassenStage2C]
  refine ⟨linkMatMul_noDivZeroOn s x mm st.program hst_ndz _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [linkMatMul_eval_old, hE i j]
  · rw [linkMatMul_eval_old, hdet1]
  · intro i j; rw [linkMatMul_eval_old, hQ i j]
  · intro i j; rw [linkMatMul_eval_old, hT i j]
  · rw [linkMatMul_eval_old, hdetS]
  · intro i j; rw [linkMatMul_eval_old, hQT i j]
  · intro i j
    rw [linkMatMul_eval_out s x mm hmm st.program _ _ i j]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [evalPort]; rw [hT i l, hP l j]

private lemma strassenStage2_spec {F : Type*} [Field F] {k : ℕ}
    {K : Type*} [Field K]
    (rec : StrassenInvDetOut F k) (hrec : StrassenInvDetCorrect K k rec)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm)
    (st1 : Stage1Out F k)
    (s : F →+* K) (x : SquareMatrixInput (2 ^ (k + 1)) → K)
    (Emat Pmat Qmat Smat : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K)
    (det1val : K)
    (hst1_ndz : st1.program.NoDivZeroOn s x)
    (hE : ∀ i j, st1.program.eval s x (st1.E i j) = Emat i j)
    (hdet1 : st1.program.eval s x st1.det1 = det1val)
    (hP : ∀ i j, st1.program.eval s x (st1.P i j) = Pmat i j)
    (hQ : ∀ i j, st1.program.eval s x (st1.Q i j) = Qmat i j)
    (hS : ∀ i j, st1.program.eval s x (st1.S i j) = Smat i j)
    (hSlpm : LeadingPrincipalMinorsNonzero Smat) :
    let st2 := strassenStage2 rec mm st1
    let Tmat := Smat⁻¹
    st2.program.NoDivZeroOn s x ∧
      (∀ i j, st2.program.eval s x (st2.E i j) = Emat i j) ∧
      st2.program.eval s x st2.det1 = det1val ∧
      (∀ i j, st2.program.eval s x (st2.T i j) = Tmat i j) ∧
      st2.program.eval s x st2.detS = Smat.det ∧
      (∀ i j, st2.program.eval s x (st2.QT i j) = (Qmat * Tmat) i j) ∧
      (∀ i j, st2.program.eval s x (st2.TP i j) = (Tmat * Pmat) i j) ∧
      (∀ i j, st2.program.eval s x (st2.QTP i j) = (Qmat * (Tmat * Pmat)) i j) := by
  intro st2 Tmat
  obtain ⟨ha_ndz, ha_E, ha_det1, ha_P, ha_Q, ha_T, ha_detS⟩ :=
    strassenStage2A_spec rec hrec st1 s x hst1_ndz hE hdet1 hP hQ hS hSlpm
  obtain ⟨hb_ndz, hb_E, hb_det1, hb_P, hb_Q, hb_T, hb_detS, hb_QT⟩ :=
    strassenStage2B_spec mm hmm (strassenStage2A rec st1) s x
      ha_ndz ha_E ha_det1 ha_P ha_Q ha_T ha_detS
  obtain ⟨hc_ndz, hc_E, hc_det1, hc_Q, hc_T, hc_detS, hc_QT, hc_TP⟩ :=
    strassenStage2C_spec mm hmm (strassenStage2B mm (strassenStage2A rec st1)) s x
      hb_ndz hb_E hb_det1 hb_P hb_Q hb_T hb_detS hb_QT
  dsimp only [st2, strassenStage2]
  refine ⟨linkMatMul_noDivZeroOn s x mm _ hc_ndz _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [linkMatMul_eval_old, hc_E i j]
  · rw [linkMatMul_eval_old, hc_det1]
  · intro i j; rw [linkMatMul_eval_old, hc_T i j]
  · rw [linkMatMul_eval_old, hc_detS]
  · intro i j; rw [linkMatMul_eval_old, hc_QT i j]
  · intro i j; rw [linkMatMul_eval_old, hc_TP i j]
  · intro i j
    rw [linkMatMul_eval_out s x mm hmm _ _ _ i j]
    simp only [Tmat, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [evalPort]; rw [hc_Q i l, hc_TP l j]; simp only [Matrix.mul_apply]

private lemma strassenInvDetStep_correct {F : Type*} [Field F] {k : ℕ}
    {K : Type*} [Field K]
    (rec : StrassenInvDetOut F k) (hrec : StrassenInvDetCorrect K k rec)
    (mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k)) (hmm : OAI.FormalCorrect mm) :
    StrassenInvDetCorrect K (k + 1) (strassenInvDetStep rec mm) := by
  intro s x M hM
  let e := blockEquiv k
  let B := M.reindex e.symm e.symm
  let M₁₁ := B.toBlocks₁₁
  let M₁₂ := B.toBlocks₁₂
  let M₂₁ := B.toBlocks₂₁
  let M₂₂ := B.toBlocks₂₂
  have hM11 : LeadingPrincipalMinorsNonzero M₁₁ := leadingPrincipalMinorsNonzero_toBlocks₁₁ M hM
  have hSchur := leadingPrincipalMinorsNonzero_schur M hM
  have hdet11 : M₁₁.det ≠ 0 := leadingPrincipalMinorsNonzero_det hM11
  have hdetS : (M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂).det ≠ 0 := leadingPrincipalMinorsNonzero_det hSchur.1
  obtain ⟨h1_ndz, h1_E, h1_det1, h1_P, h1_Q, h1_S⟩ := strassenStage1_spec rec hrec mm hmm s x hM
  obtain ⟨h2_ndz, h2_E, h2_det1, h2_T, h2_detS, h2_QT, h2_TP, h2_QTP⟩ :=
    strassenStage2_spec rec hrec mm hmm (strassenStage1 rec mm) s x
      M₁₁⁻¹ (M₂₁ * M₁₁⁻¹) (M₁₁⁻¹ * M₁₂) (M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂) M₁₁.det
      h1_ndz h1_E h1_det1 h1_P h1_Q h1_S hSchur.1
  let st2 := strassenStage2 rec mm (strassenStage1 rec mm)
  change DivProgram.NoDivZeroOn s x (strassenStage3 st2).program ∧
    (Matrix.of fun i j => (strassenStage3 st2).program.eval s x ((strassenStage3 st2).invOut i j)) * M = 1 ∧
    (strassenStage3 st2).program.eval s x (strassenStage3 st2).detOut = M.det
  dsimp only [strassenStage3]
  set s10a := matAddReg st2.program st2.E st2.QTP
  have hs10a_ndz : s10a.2.1.NoDivZeroOn s x := matAddReg_noDivZeroOn s x st2.program h2_ndz _ _
  set s10b := matNegReg s10a.2.1 (fun i j => s10a.2.2.2 (st2.QT i j))
  have hs10b_ndz : s10b.2.1.NoDivZeroOn s x := matNegReg_noDivZeroOn s x s10a.2.1 hs10a_ndz _
  set s10c := matNegReg s10b.2.1 (fun i j => s10b.2.2.2 (s10a.2.2.2 (st2.TP i j)))
  have hs10c_ndz : s10c.2.1.NoDivZeroOn s x := matNegReg_noDivZeroOn s x s10b.2.1 hs10b_ndz _
  set p11 := DivProgram.snoc s10c.2.1
    (.mul (s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.2 st2.det1)))
          (s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.2 st2.detS))))
  refine ⟨⟨hs10c_ndz, trivial⟩, ?_, ?_⟩
  · let Qmat := M₁₁⁻¹ * M₁₂
    let Pmat := M₂₁ * M₁₁⁻¹
    let Tmat := (M₂₂ - M₂₁ * M₁₁⁻¹ * M₁₂)⁻¹
    let Wmat := M₁₁⁻¹ + Qmat * (Tmat * Pmat)
    let Umat := -(Qmat * Tmat)
    let Vmat := -(Tmat * Pmat)
    have hW : ∀ i j, p11.eval s x (s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.1 i j))).castSucc = Wmat i j := by
      intro i j
      simp only [p11, DivProgram.eval, Fin.lastCases_castSucc]
      rw [matNegReg_eval_old, matNegReg_eval_old, matAddReg_eval_out, h2_E, h2_QTP]
      rfl
    have hU : ∀ i j, p11.eval s x (s10c.2.2.2 (s10b.2.2.1 i j)).castSucc = Umat i j := by
      intro i j
      simp only [p11, DivProgram.eval, Fin.lastCases_castSucc]
      rw [matNegReg_eval_old, matNegReg_eval_out, matAddReg_eval_old, h2_QT]
      rfl
    have hV : ∀ i j, p11.eval s x (s10c.2.2.1 i j).castSucc = Vmat i j := by
      intro i j
      simp only [p11, DivProgram.eval, Fin.lastCases_castSucc]
      rw [matNegReg_eval_out, matNegReg_eval_old, matAddReg_eval_old, h2_TP]
      rfl
    have hT : ∀ i j, p11.eval s x (s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.2 (st2.T i j)))).castSucc =
        Tmat i j := by
      intro i j
      simp only [p11, DivProgram.eval, Fin.lastCases_castSucc]
      rw [matNegReg_eval_old, matNegReg_eval_old, matAddReg_eval_old, h2_T]
    have hblock : (Matrix.of fun i j => p11.eval s x
        (stage3InvOut k s10c.1
          (fun i j => s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.1 i j)))
          (fun i j => s10c.2.2.2 (s10b.2.2.1 i j))
          (fun i j => s10c.2.2.1 i j)
          (fun i j => s10c.2.2.2 (s10b.2.2.2 (s10a.2.2.2 (st2.T i j)))) i j)) =
        (Matrix.fromBlocks Wmat Umat Vmat Tmat).reindex e e := by
      ext i j
      simp only [Matrix.of_apply, Matrix.reindex_apply, stage3InvOut]
      cases hi : (blockEquiv k).symm i with
      | inl a => cases hj : (blockEquiv k).symm j with
        | inl b => simpa [e, hi, hj] using hW a b
        | inr b => simpa [e, hi, hj] using hU a b
      | inr a => cases hj : (blockEquiv k).symm j with
        | inl b => simpa [e, hi, hj] using hV a b
        | inr b => simpa [e, hi, hj] using hT a b
    have hMblock : M = (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex e e := by
      ext i j; simp [B, M₁₁, M₁₂, M₂₁, M₂₂, Matrix.fromBlocks_toBlocks]
    have hre_mul : ((Matrix.fromBlocks Wmat Umat Vmat Tmat).reindex e e) *
        ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex e e) =
        ((Matrix.fromBlocks Wmat Umat Vmat Tmat) *
         (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂)).reindex e e := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    have hform := block_inverse_formula M₁₁ M₁₂ M₂₁ M₂₂ hdet11 hdetS
    simp only [Matrix.mul_assoc] at hform
    have hprod1 : ((Matrix.fromBlocks Wmat Umat Vmat Tmat).reindex e e) *
        ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).reindex e e) = 1 := by
      rw [hre_mul]
      dsimp only [Wmat, Umat, Vmat, Tmat, Qmat, Pmat]
      simp only [Matrix.mul_assoc]
      rw [hform]
      ext i j
      simp [Matrix.reindex_apply, Matrix.one_apply]
    rw [hblock, hMblock]
    exact hprod1
  · simp only [p11, DivProgram.eval]
    erw [Fin.lastCases_last]
    simp only [DivProgram.evalGate]
    rw [matNegReg_eval_old, matNegReg_eval_old, matAddReg_eval_old,
        matNegReg_eval_old, matNegReg_eval_old, matAddReg_eval_old,
        h2_det1, h2_detS]
    exact hSchur.2

private lemma strassenInvDet_correct {F : Type*} [Field F]
    (MM : ∀ k : ℕ, OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k))
    (hMM : ∀ k, OAI.FormalCorrect (MM k))
    (K : Type*) [Field K] :
    (k : ℕ) → StrassenInvDetCorrect K k (strassenInvDet MM k)
  | 0 => by
    intro s x M hM
    have h0 : x (0, 0) ≠ 0 := by
      have hdet := leadingPrincipalMinorsNonzero_det hM
      simpa [M, Matrix.det_unique] using hdet
    have hp0 : (DivProgram.snoc .nil (.input (0, 0)) :
        DivProgram F (SquareMatrixInput (2 ^ 0)) 1).eval s x 0 = x (0, 0) := rfl
    have hp1_0 : (DivProgram.snoc (DivProgram.snoc .nil (.input (0, 0))) (.constant 1) :
        DivProgram F (SquareMatrixInput (2 ^ 0)) 2).eval s x 0 = x (0, 0) := by
      change (DivProgram.snoc (DivProgram.snoc .nil (.input (0, 0))) (.constant 1) :
        DivProgram F (SquareMatrixInput (2 ^ 0)) 2).eval s x (Fin.castSucc (0 : Fin 1)) = x (0, 0)
      dsimp only [DivProgram.eval]
      rw [Fin.lastCases_castSucc]
      exact hp0
    have hp1_1 : (DivProgram.snoc (DivProgram.snoc .nil (.input (0, 0))) (.constant 1) :
        DivProgram F (SquareMatrixInput (2 ^ 0)) 2).eval s x 1 = 1 := by
      change (DivProgram.snoc (DivProgram.snoc .nil (.input (0, 0))) (.constant 1) :
        DivProgram F (SquareMatrixInput (2 ^ 0)) 2).eval s x (Fin.last 1) = 1
      dsimp only [DivProgram.eval, DivProgram.evalGate]
      rw [Fin.lastCases_last]
      exact map_one s
    have hp2_0 : (strassenInvDet MM 0).program.eval s x (strassenInvDet MM 0).detOut = x (0, 0) := by
      dsimp only [strassenInvDet]
      change (DivProgram.snoc _ (.div 1 0) :
        DivProgram F (SquareMatrixInput (2 ^ 0)) 3).eval s x (Fin.castSucc (0 : Fin 2)) = x (0, 0)
      dsimp only [DivProgram.eval]
      rw [Fin.lastCases_castSucc]
      exact hp1_0
    have hp2_2 : (strassenInvDet MM 0).program.eval s x ((strassenInvDet MM 0).invOut 0 0) =
        1 / x (0, 0) := by
      dsimp only [strassenInvDet]
      change (DivProgram.snoc _ (.div 1 0) :
        DivProgram F (SquareMatrixInput (2 ^ 0)) 3).eval s x (Fin.last 2) = 1 / x (0, 0)
      dsimp only [DivProgram.eval, DivProgram.evalGate]
      rw [Fin.lastCases_last]
      change ((DivProgram.nil.snoc (DivGate.input (0, 0))).snoc (DivGate.constant 1)).eval s x 1 /
          ((DivProgram.nil.snoc (DivGate.input (0, 0))).snoc (DivGate.constant 1)).eval s x 0 =
        1 / x (0, 0)
      rw [hp1_1, hp1_0]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [strassenInvDet]
      refine ⟨⟨⟨by simp [DivProgram.NoDivZeroOn], trivial⟩, trivial⟩, ?_⟩
      dsimp only
      rw [hp1_0]
      exact h0
    · ext i j
      have hi : i = 0 := Fin.ext (by omega : i.val = (0 : Fin (2 ^ 0)).val)
      have hj : j = 0 := Fin.ext (by omega : j.val = (0 : Fin (2 ^ 0)).val)
      subst hi hj
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin (2 ^ 0))
        (fun b _ hb => absurd (Fin.ext (by omega : b.val = (0 : Fin (2 ^ 0)).val)) hb)
        (fun h => absurd (Finset.mem_univ (0 : Fin (2 ^ 0))) h)]
      rw [hp2_2]
      simp [M, h0]
    · rw [hp2_0]
      simp [M]
  | k + 1 => strassenInvDetStep_correct _ (strassenInvDet_correct MM hMM K k) (MM k) (hMM k)

end StrassenCircuitConstruction

section UpperBoundMain

private lemma pow_two_between : ∀ N : ℕ, 1 ≤ N → ∃ k : ℕ, N ≤ 2 ^ k ∧ 2 ^ k < 2 * N := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN1
    by_cases h1 : N = 1
    · subst h1; exact ⟨0, by norm_num, by norm_num⟩
    · have hN2 : 2 ≤ N := by omega
      let m := (N + 1) / 2
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < N := by omega
      obtain ⟨k, hk1, hk2⟩ := ih m hmlt hm1
      refine ⟨k + 1, ?_, ?_⟩
      · have : N ≤ 2 * m := by omega
        calc N ≤ 2 * m := this
          _ ≤ 2 * 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
      · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have hlt : 2 ^ (k + 1) < 4 * m := by omega
        by_cases heven : N % 2 = 0
        · have hm2 : 2 * m = N := by omega
          omega
        · have hodd : N % 2 = 1 := by omega
          have hm2 : 2 * m = N + 1 := by omega
          have hle2 : 2 ^ (k + 1) ≤ 2 * N + 1 := by omega
          have hev_pow : 2 ^ (k + 1) % 2 = 0 := by
            rw [hpow]; omega
          have hne : 2 ^ (k + 1) ≠ 2 * N := by
            intro heq
            have : 2 ^ k = N := by omega
            have : N % 2 = 0 := by
              rw [← this]
              have hkpos : 1 ≤ k := by
                by_contra hk0
                have hk0' : k = 0 := by omega
                subst hk0'
                omega
              obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
              rw [pow_succ']; omega
            omega
          omega

private lemma genericSquareMatrix_leadingPrincipalMinorsNonzero (F : Type*) [Field F] (N : ℕ) :
    LeadingPrincipalMinorsNonzero (genericSquareMatrix F N) := by
  intro m hm
  have hpoly : ((polyDetMatrix F N).submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0 := by
    intro heq
    let evalId : SquareMatrixInput N → F := fun (i, j) => if i = j then 1 else 0
    have h0 := congrArg (MvPolynomial.eval evalId) heq
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at h0
    have hmat : ((polyDetMatrix F N).submatrix (Fin.castLE hm) (Fin.castLE hm)).map
        (MvPolynomial.eval evalId) = 1 := by
      ext i j
      simp [polyDetMatrix, evalId, Matrix.one_apply, Fin.ext_iff]
    rw [hmat, Matrix.det_one, map_zero] at h0
    exact one_ne_zero h0
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))) :=
    IsFractionRing.injective _ _
  have hmap : (genericSquareMatrix F N).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      ((polyDetMatrix F N).submatrix (Fin.castLE hm) (Fin.castLE hm)).map
        (algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))) := by
    ext i j
    rfl
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro hzero
  exact hpoly (hinj (hzero.trans (map_zero _).symm))

/-- Padding `N × N` generic matrix into `2 ^ k × 2 ^ k` with `I_{2^k - N}`. -/
private noncomputable def padMatrix (F : Type*) [Field F] {N k : ℕ} (_hNk : N ≤ 2 ^ k) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (RatFunc F (SquareMatrixInput N)) :=
  Matrix.of fun i j =>
    if hi : i.val < N then
      if hj : j.val < N then genericInput (⟨i.val, hi⟩, ⟨j.val, hj⟩) else 0
    else if i = j then 1 else 0

private lemma padMatrix_leadingPrincipalMinorsNonzero (F : Type*) [Field F] {N k : ℕ}
    (hNk : N ≤ 2 ^ k) :
    LeadingPrincipalMinorsNonzero (padMatrix F hNk) := by
  intro m hm
  by_cases hmN : m ≤ N
  · have heq : (padMatrix F hNk).submatrix (Fin.castLE hm) (Fin.castLE hm) =
        (genericSquareMatrix F N).submatrix (Fin.castLE hmN) (Fin.castLE hmN) := by
      ext i j
      have hi : i.val < N := lt_of_lt_of_le i.isLt hmN
      have hj : j.val < N := lt_of_lt_of_le j.isLt hmN
      simp only [padMatrix, genericSquareMatrix, Matrix.submatrix_apply, Matrix.of_apply,
        Fin.val_castLE, hi, hj, ↓reduceDIte]
      rfl
    rw [heq]
    exact genericSquareMatrix_leadingPrincipalMinorsNonzero F N m hmN
  · have hNm : N < m := by omega
    let e : Fin N ⊕ Fin (m - N) ≃ Fin m :=
      finSumFinEquiv.trans (Fin.castOrderIso (by omega : N + (m - N) = m)).toEquiv
    have hre : ((padMatrix F hNk).submatrix (Fin.castLE hm) (Fin.castLE hm)).reindex e.symm e.symm =
        Matrix.fromBlocks (genericSquareMatrix F N) 0 0 1 := by
      ext i j
      cases i with
      | inl i1 => cases j with
        | inl j1 =>
          dsimp only [padMatrix, genericSquareMatrix, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
          have hv1 : (Fin.castLE hm (e (.inl i1))).val = i1.val := by
            simp [e, finSumFinEquiv_apply_left]
          have hv2 : (Fin.castLE hm (e (.inl j1))).val = j1.val := by
            simp [e, finSumFinEquiv_apply_left]
          have hi : (Fin.castLE hm (e (.inl i1))).val < N := by rw [hv1]; exact i1.isLt
          have hj : (Fin.castLE hm (e (.inl j1))).val < N := by rw [hv2]; exact j1.isLt
          simp only [Equiv.symm_symm, hi, hj, ↓reduceDIte]
          have hpair : ((⟨(Fin.castLE hm (e (.inl i1))).val, hi⟩ : Fin N),
              (⟨(Fin.castLE hm (e (.inl j1))).val, hj⟩ : Fin N)) = (i1, j1) :=
            Prod.ext (Fin.ext hv1) (Fin.ext hv2)
          rw [hpair]
        | inr j2 =>
          have hj : ¬ (N + j2.val) < N := by omega
          simp [e, padMatrix, i1.isLt, hj, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      | inr i2 => cases j with
        | inl j1 =>
          have hi : ¬ (N + i2.val) < N := by omega
          have hne : Fin.natAdd N i2 ≠ Fin.castAdd (m - N) j1 := by
            intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
          simp [e, padMatrix, hi, hne, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        | inr j2 =>
          have hi : ¬ (N + i2.val) < N := by omega
          simp [e, padMatrix, hi, finSumFinEquiv_apply_right, Fin.ext_iff, Matrix.one_apply]
    have hdet : ((padMatrix F hNk).submatrix (Fin.castLE hm) (Fin.castLE hm)).det =
        (genericSquareMatrix F N).det := by
      rw [← Matrix.det_reindex_self e.symm _, hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        mul_one]
    rw [hdet]
    exact leadingPrincipalMinorsNonzero_det (genericSquareMatrix_leadingPrincipalMinorsNonzero F N)

private def padLink (F : Type*) [Zero F] [One F] (N k : ℕ) :
    SquareMatrixInput (2 ^ k) → F ⊕ (SquareMatrixInput N ⊕ Fin 0) :=
  fun (i, j) =>
    if hi : i.val < N then
      if hj : j.val < N then .inr (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩)) else .inl 0
    else if i = j then .inl 1 else .inl 0

private lemma evalLink_padLink (F : Type*) [Field F] {N k : ℕ} (hNk : N ≤ 2 ^ k) :
    evalLink (genericScalar (F := F) (I := SquareMatrixInput N))
        (genericInput (F := F) (I := SquareMatrixInput N)) DivProgram.nil (padLink F N k) =
      fun ij => padMatrix F hNk ij.1 ij.2 := by
  ext ⟨i, j⟩
  simp only [evalLink, padLink, padMatrix, Matrix.of_apply]
  split_ifs with hi hj heq <;> simp

section RingHomTransfer

lemma divProgram_eval_map {F K L I : Type*} [Field K] [Field L]
    (ψ : K →+* L) (s : F → K) (x : I → K) :
    {r : ℕ} → (p : DivProgram F I r) → p.NoDivZeroOn s x →
      p.NoDivZeroOn (ψ ∘ s) (ψ ∘ x) ∧
      ∀ u : Fin r, p.eval (ψ ∘ s) (ψ ∘ x) u = ψ (p.eval s x u)
  | 0, .nil, _ => ⟨trivial, fun u => u.elim0⟩
  | _ + 1, .snoc p g, hpg => by
    simp only [DivProgram.NoDivZeroOn] at hpg ⊢
    have ih := divProgram_eval_map ψ s x p hpg.1
    refine ⟨⟨ih.1, ?_⟩, fun u => ?_⟩
    · cases g with
      | div a b =>
        dsimp only
        rw [ih.2 b]
        exact map_ne_zero_iff ψ (RingHom.injective ψ) |>.mpr hpg.2
      | constant _ | input _ | add _ _ | sub _ _ | mul _ _ => trivial
    · refine Fin.lastCases ?_ (fun j => ?_) u
      · simp only [DivProgram.eval, Fin.lastCases_last]
        cases g with
        | constant c => rfl
        | input i => rfl
        | add a b => simp [DivProgram.evalGate, ih.2]
        | sub a b => simp [DivProgram.evalGate, ih.2]
        | mul a b => simp [DivProgram.evalGate, ih.2]
        | div a b => simp [DivProgram.evalGate, ih.2]
      · simp only [DivProgram.eval, Fin.lastCases_castSucc]
        exact ih.2 j

/-- Lift an injective variable map `φ : I₁ → I₂` to a field homomorphism
`RatFunc F I₁ →+* RatFunc F I₂`. -/
noncomputable def ratFuncRename {F I₁ I₂ : Type*} [Field F] (φ : I₁ → I₂)
    (hφ : Function.Injective φ) : RatFunc F I₁ →+* RatFunc F I₂ :=
  let g : MvPolynomial I₁ F →+* RatFunc F I₂ :=
    (algebraMap (MvPolynomial I₂ F) (RatFunc F I₂)).comp (MvPolynomial.rename φ).toRingHom
  have hg : ∀ y : nonZeroDivisors (MvPolynomial I₁ F), IsUnit (g y) := by
    intro ⟨y, hy⟩
    have hy0 : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    have hren : MvPolynomial.rename φ y ≠ 0 := by
      intro h0
      exact hy0 ((MvPolynomial.rename_injective φ hφ) (h0.trans (map_zero _).symm))
    have halg : algebraMap (MvPolynomial I₂ F) (RatFunc F I₂) (MvPolynomial.rename φ y) ≠ 0 :=
      fun h0 => hren ((IsFractionRing.injective (MvPolynomial I₂ F) (RatFunc F I₂))
        (h0.trans (map_zero _).symm))
    exact IsUnit.mk0 _ halg
  (IsLocalization.lift hg : RatFunc F I₁ →+* RatFunc F I₂)

lemma ratFuncRename_genericScalar {F I₁ I₂ : Type*} [Field F] (φ : I₁ → I₂)
    (hφ : Function.Injective φ) :
    (ratFuncRename φ hφ).comp (genericScalar (F := F) (I := I₁)) =
      genericScalar (F := F) (I := I₂) := by
  ext c
  simp [ratFuncRename, genericScalar, IsLocalization.lift_eq]

lemma ratFuncRename_genericInput {F I₁ I₂ : Type*} [Field F] (φ : I₁ → I₂)
    (hφ : Function.Injective φ) (i : I₁) :
    ratFuncRename (F := F) φ hφ (genericInput i) = genericInput (φ i) := by
  simp [ratFuncRename, genericInput, IsLocalization.lift_eq]

end RingHomTransfer

section LowerBoundZero

private lemma divProgram_cost_ge_one_of_eval_ne_const_var {F I : Type*} [Field F]
    {r : ℕ} (p : DivProgram F I r) (u : Fin r)
    (hnot_const : ∀ c : F, p.genericVal u ≠ genericScalar c)
    (hnot_var : ∀ i : I, p.genericVal u ≠ genericInput i) :
    1 ≤ p.cost := by
  by_contra h0
  have hcost0 : p.cost = 0 := by omega
  have hall : ∀ {s : ℕ} (q : DivProgram F I s), q.cost = 0 → ∀ v : Fin s,
      (∃ c : F, q.genericVal v = genericScalar c) ∨ (∃ i : I, q.genericVal v = genericInput i) := by
    intro s q
    induction q with
    | nil => intro _ v; exact v.elim0
    | snoc q g ih =>
      intro hqc v
      simp only [DivProgram.cost] at hqc
      have hq0 : q.cost = 0 := by omega
      have hg0 : g.cost = 0 := by omega
      refine Fin.lastCases ?_ (fun j => ?_) v
      · cases g with
        | constant c => left; exact ⟨c, by simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate]⟩
        | input i => right; exact ⟨i, by simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate]⟩
        | add _ _ | sub _ _ | mul _ _ | div _ _ => simp [DivGate.cost] at hg0
      · simpa [DivProgram.genericVal, DivProgram.eval] using ih hq0 j
  rcases hall p hcost0 u with ⟨c, hc⟩ | ⟨i, hi⟩
  · exact hnot_const c hc
  · exact hnot_var i hi

private lemma nonneg_of_one_le_const_rpow {C α : ℝ} (hC : 0 < C)
    (h : ∀ N : ℕ, 2 ≤ N → (1 : ℝ) ≤ C * (N : ℝ) ^ α) : 0 ≤ α := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -α := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (C ^ (1 / (-α))))
  have hN2 : 2 ≤ N := by
    have h2 : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast h2.le
  have hNreal : C ^ (1 / (-α)) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpow : C < (N : ℝ) ^ (-α) := by
    have h1 : (C ^ (1 / (-α))) ^ (-α) < (N : ℝ) ^ (-α) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hNreal hpos
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hpos.ne', Real.rpow_one] at h1
  have hle := h N hN2
  have hsplit : (N : ℝ) ^ (-α) * (N : ℝ) ^ α = 1 := by
    rw [← Real.rpow_add hNpos]
    simp
  have halpha_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hlt1 : C * (N : ℝ) ^ α < 1 := by
    calc C * (N : ℝ) ^ α < (N : ℝ) ^ (-α) * (N : ℝ) ^ α := mul_lt_mul_of_pos_right hpow halpha_pos
      _ = 1 := hsplit
  linarith

private lemma divProgram_cost_zero_polynomial {F I : Type*} [Field F] :
    {r : ℕ} → (p : DivProgram F I r) → p.cost = 0 → ∀ v : Fin r,
      ∃ q : MvPolynomial I F, p.genericVal v = algebraMap (MvPolynomial I F) (RatFunc F I) q ∧
        q.totalDegree ≤ 1
  | 0, .nil, _, v => v.elim0
  | _ + 1, .snoc p g, hpc, v => by
    simp only [DivProgram.cost] at hpc
    have hp0 : p.cost = 0 := by omega
    have hg0 : g.cost = 0 := by omega
    refine Fin.lastCases ?_ (fun j => ?_) v
    · cases g with
      | constant c =>
        refine ⟨MvPolynomial.C c, ?_, by simp⟩
        simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate, genericScalar]
      | input i =>
        refine ⟨MvPolynomial.X i, ?_, ?_⟩
        · simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate, genericInput]
        · rw [MvPolynomial.totalDegree_X]
      | add _ _ | sub _ _ | mul _ _ | div _ _ => simp [DivGate.cost] at hg0
    · simpa [DivProgram.genericVal, DivProgram.eval] using
        divProgram_cost_zero_polynomial p hp0 j

private lemma invAlgorithm_cost_ge_one {F : Type*} [Field F] {N : ℕ} (hN : 1 ≤ N)
    (P : InvAlgorithm F N) (hP : P.FormalCorrect) : 1 ≤ P.cost := by
  by_contra h0
  rw [InvAlgorithm.cost] at h0
  have hcost0 : P.program.cost = 0 := by omega
  have hq : ∀ j : Fin N, ∃ q : MvPolynomial (SquareMatrixInput N) F,
      P.program.genericVal (P.output ⟨0, hN⟩ j) =
        algebraMap (MvPolynomial (SquareMatrixInput N) F) _ q := by
    intro j
    obtain ⟨q, hq, _⟩ := divProgram_cost_zero_polynomial P.program hcost0 (P.output ⟨0, hN⟩ j)
    exact ⟨q, hq⟩
  choose q hq using hq
  have hmul := congrFun (congrFun hP.2 ⟨0, hN⟩) ⟨0, hN⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte] at hmul
  have hpoly : (∑ j : Fin N, q j * MvPolynomial.X (j, ⟨0, hN⟩)) = 1 := by
    apply IsFractionRing.injective (MvPolynomial (SquareMatrixInput N) F)
      (RatFunc F (SquareMatrixInput N))
    rw [map_sum, map_one, ← hmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hq j]
    rfl
  have hev := congrArg (MvPolynomial.eval (fun _ : SquareMatrixInput N => (0 : F))) hpoly
  simp at hev

private lemma solveAlgorithm_cost_ge_one {F : Type*} [Field F] {N : ℕ} (hN : 1 ≤ N)
    (P : SolveAlgorithm F N) (hP : P.FormalCorrect) : 1 ≤ P.cost := by
  by_contra h0
  rw [SolveAlgorithm.cost] at h0
  have hcost0 : P.program.cost = 0 := by omega
  have hq : ∀ j : Fin N, ∃ q : MvPolynomial (SolveInput N) F,
      P.program.genericVal (P.output j ⟨0, hN⟩) =
        algebraMap (MvPolynomial (SolveInput N) F) _ q := by
    intro j
    obtain ⟨q, hq, _⟩ := divProgram_cost_zero_polynomial P.program hcost0 (P.output j ⟨0, hN⟩)
    exact ⟨q, hq⟩
  choose q hq using hq
  have hmul := congrFun (congrFun hP.2 ⟨0, hN⟩) ⟨0, hN⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, genericSolveA, genericSolveB] at hmul
  have hpoly : (∑ j : Fin N, MvPolynomial.X (.inl (⟨0, hN⟩, j)) * q j) =
      MvPolynomial.X (.inr (⟨0, hN⟩, ⟨0, hN⟩)) := by
    apply IsFractionRing.injective (MvPolynomial (SolveInput N) F) (RatFunc F (SolveInput N))
    rw [map_sum]
    convert hmul using 2 with j _
    · rw [map_mul, hq j]; rfl
    · rfl
  let ev : SolveInput N → F
    | .inl _ => 0
    | .inr _ => 1
  have hev := congrArg (MvPolynomial.eval ev) hpoly
  simp [ev, MvPolynomial.eval_X] at hev

private lemma detAlgorithm_cost_ge_one {F : Type*} [Field F] {N : ℕ} (hN : 2 ≤ N)
    (P : DetAlgorithm F N) (hP : P.FormalCorrect) : 1 ≤ P.cost := by
  by_contra h0
  rw [DetAlgorithm.cost] at h0
  have hcost0 : P.program.cost = 0 := by omega
  obtain ⟨q, hq, hdeg⟩ := divProgram_cost_zero_polynomial P.program hcost0 P.output
  have hpoly : q = (polyDetMatrix F N).det := by
    apply IsFractionRing.injective (MvPolynomial (SquareMatrixInput N) F)
      (RatFunc F (SquareMatrixInput N))
    rw [← hq, hP.2]
  let m : SquareMatrixInput N →₀ ℕ := ∑ r : Fin N, Finsupp.single (r, r) 1
  have hcoeff : ((polyDetMatrix F N).det).coeff m = 1 := by
    rw [Matrix.det_apply]
    simp only [polyDetMatrix, Matrix.of_apply, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
    · have hprod : (∏ i : Fin N, MvPolynomial.X (i, i) :
          MvPolynomial (SquareMatrixInput N) F) = MvPolynomial.monomial m 1 := by
        dsimp only [m]
        induction (Finset.univ : Finset (Fin N)) using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
          have hX : (MvPolynomial.X (a, a) : MvPolynomial (SquareMatrixInput N) F) =
              MvPolynomial.monomial (Finsupp.single (a, a) 1) 1 := rfl
          rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [Equiv.Perm.sign_one, one_smul]
      simp only [Equiv.Perm.one_apply, hprod, MvPolynomial.coeff_monomial, ↓reduceIte]
    · intro σ _ hσ
      have hprod : (∏ i : Fin N, MvPolynomial.X (σ i, i) :
          MvPolynomial (SquareMatrixInput N) F) =
          MvPolynomial.monomial (∑ i : Fin N, Finsupp.single (σ i, i) 1) 1 := by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
          have hX : (MvPolynomial.X (σ a, a) : MvPolynomial (SquareMatrixInput N) F) =
              MvPolynomial.monomial (Finsupp.single (σ a, a) 1) 1 := rfl
          rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [MvPolynomial.coeff_smul, hprod, MvPolynomial.coeff_monomial]
      split_ifs with hm
      · exfalso
        apply hσ
        ext r
        have h0 := Finsupp.ext_iff.mp hm (σ r, r)
        have hsum_eq : ∀ s : Finset (Fin N),
            (∑ i ∈ s, Finsupp.single (σ i, i) 1) (σ r, r) = if r ∈ s then 1 else 0 := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
            by_cases har : a = r
            · subst har; simp [ha]
            · have hne : (σ a, a) ≠ (σ r, r) := fun h => har (congrArg Prod.snd h)
              simp [hne, Ne.symm har]
        have hsum_diag : ∀ s : Finset (Fin N),
            (∑ i ∈ s, Finsupp.single (i, i) 1) (σ r, r) =
              if r ∈ s ∧ σ r = r then 1 else 0 := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
            by_cases har : a = r
            · subst har
              simp only [Finset.mem_insert, true_or, true_and, Prod.mk.injEq, and_true, ha,
                false_and, ↓reduceIte, add_zero]
              by_cases hsr : σ a = a
              · simp [hsr]
              · simp [hsr, Ne.symm hsr]
            · have hne : (a, a) ≠ (σ r, r) := fun h => har (congrArg Prod.snd h)
              simp [hne, Ne.symm har]
        have h0' := h0
        rw [hsum_eq] at h0'
        simp only [Finset.mem_univ, ↓reduceIte] at h0'
        have h1 : (∑ i : Fin N, Finsupp.single (i, i) 1) (σ r, r) =
            if r ∈ Finset.univ ∧ σ r = r then 1 else 0 := hsum_diag Finset.univ
        simp only [m] at h0'
        rw [← h0'] at h1
        simp only [Finset.mem_univ, true_and] at h1
        by_cases hrs : σ r = r
        · exact Fin.val_eq_of_eq hrs
        · simp [hrs] at h1
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hne0 : q.coeff m ≠ 0 := by rw [hpoly, hcoeff]; exact one_ne_zero
  have hmdeg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne0)
  have hmsum : m.sum (fun _ e => e) = N := by
    have hdisj : ∀ s : Finset (Fin N),
        (∑ r ∈ s, Finsupp.single (r, r) 1).sum (fun _ e => e) = s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index']
        · simp [ih, Finset.card_insert_of_notMem ha]
          omega
        · simp
        · intro _ _ _; rfl
    simpa [m] using hdisj Finset.univ
  omega

theorem zero_le_of_invAdmissible {F : Type*} [Field F] {τ : ℝ}
    (h : InvAdmissibleExponent F τ) : 0 ≤ τ := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (-τ) / 2 := by linarith
  obtain ⟨C, hC, hN⟩ := h ((-τ) / 2) hε
  have hbound : 0 ≤ τ + (-τ) / 2 := by
    refine nonneg_of_one_le_const_rpow hC fun N hN2 => ?_
    obtain ⟨P, hP, hcost⟩ := hN N (by omega)
    have h1 : (1 : ℝ) ≤ (P.cost : ℝ) := by exact_mod_cast invAlgorithm_cost_ge_one (by omega) P hP
    exact h1.trans hcost
  linarith

theorem zero_le_of_solveAdmissible {F : Type*} [Field F] {τ : ℝ}
    (h : SolveAdmissibleExponent F τ) : 0 ≤ τ := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (-τ) / 2 := by linarith
  obtain ⟨C, hC, hN⟩ := h ((-τ) / 2) hε
  have hbound : 0 ≤ τ + (-τ) / 2 := by
    refine nonneg_of_one_le_const_rpow hC fun N hN2 => ?_
    obtain ⟨P, hP, hcost⟩ := hN N (by omega)
    have h1 : (1 : ℝ) ≤ (P.cost : ℝ) := by exact_mod_cast solveAlgorithm_cost_ge_one (by omega) P hP
    exact h1.trans hcost
  linarith

theorem zero_le_of_detAdmissible {F : Type*} [Field F] {τ : ℝ}
    (h : DetAdmissibleExponent F τ) : 0 ≤ τ := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < (-τ) / 2 := by linarith
  obtain ⟨C, hC, hN⟩ := h ((-τ) / 2) hε
  have hbound : 0 ≤ τ + (-τ) / 2 := by
    refine nonneg_of_one_le_const_rpow hC fun N hN2 => ?_
    obtain ⟨P, hP, hcost⟩ := hN N (by omega)
    have h1 : (1 : ℝ) ≤ (P.cost : ℝ) := by exact_mod_cast detAlgorithm_cost_ge_one hN2 P hP
    exact h1.trans hcost
  linarith

end LowerBoundZero

private lemma sum_eq_sum_castLE {M N : ℕ} {R : Type*} [AddCommMonoid R] (h : N ≤ M)
    (g : Fin M → R) (hg : ∀ l : Fin M, ¬ l.val < N → g l = 0) :
    (∑ l : Fin M, g l) = ∑ l : Fin N, g (Fin.castLE h l) := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE h)) (Finset.subset_univ _)]
  · exact Finset.sum_image (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
  · intro l _ hl
    exact hg l fun hlt => hl (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, rfl⟩)

/-- Shared Strassen (1969) upper bound construction for both `InvAlgorithm` and `DetAlgorithm`. -/
private lemma strassen_inv_det_bound {F : Type*} [Field F] {τ : ℝ}
    (hτ : OAI.FormalAdmissibleExponent F 1 1 1 τ) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N →
      (∃ P : InvAlgorithm F N, P.FormalCorrect ∧ (P.cost : ℝ) ≤ D * (N : ℝ) ^ (τ + ε)) ∧
      (∃ Q : DetAlgorithm F N, Q.FormalCorrect ∧ (Q.cost : ℝ) ≤ D * (N : ℝ) ^ (τ + ε)) := by
  have h2le : 2 ≤ τ := two_le_of_formalAdmissibleExponent hτ
  intro ε hε
  obtain ⟨C, hC, hN⟩ := hτ ε hε
  have hexp : 2 < τ + ε := by linarith
  have hpow2 : (4 : ℝ) < (2 : ℝ) ^ (τ + ε) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
  have hdenom : 0 < (2 : ℝ) ^ (τ + ε) - 2 := by linarith
  let D : ℝ := max 1 ((6 * C + 5) / ((2 : ℝ) ^ (τ + ε) - 2))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := lt_of_lt_of_le one_pos hD1
  have hD_rec : 2 * D + 6 * C + 5 ≤ D * (2 : ℝ) ^ (τ + ε) := by
    have hle : (6 * C + 5) / ((2 : ℝ) ^ (τ + ε) - 2) ≤ D := le_max_right _ _
    have hmul := (div_le_iff₀ hdenom).mp hle
    linarith
  have hMM_ex : ∀ k : ℕ, ∃ mm : OAI.MatrixAlgorithm F (2 ^ k) (2 ^ k) (2 ^ k),
      OAI.FormalCorrect mm ∧ (mm.cost : ℝ) ≤ C * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := by
    intro k
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    obtain ⟨P, hP, hcost⟩ := hN (2 ^ k) hk1
    have hw : OAI.wireDimension (2 ^ k) 1 = 2 ^ k := by simpa using wireDimension_nat (2 ^ k) 1
    refine ⟨castMatrixAlgorithm hw hw hw P, castMatrixAlgorithm_correct hw hw hw P hP, ?_⟩
    rw [castMatrixAlgorithm_cost]
    push_cast at hcost ⊢
    exact hcost
  choose MM hMM_corr hMM_cost using hMM_ex
  have hcost_rec : ∀ k : ℕ, ((strassenInvDet MM k).program.cost : ℝ) ≤
      D * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := by
    intro k
    induction k with
    | zero =>
      have h0 := strassenInvDet_cost_le MM 0
      have h0R : ((strassenInvDet MM 0).program.cost : ℝ) ≤ 1 := by exact_mod_cast h0
      simpa using h0R.trans hD1
    | succ k ih =>
      have hk := strassenInvDet_cost_le MM (k + 1)
      have hkR : ((strassenInvDet MM (k + 1)).program.cost : ℝ) ≤
          2 * ((strassenInvDet MM k).program.cost : ℝ) + 6 * ((MM k).cost : ℝ) +
            5 * ((2 ^ (2 * k) : ℕ) : ℝ) := by
        exact_mod_cast hk
      have h2k_sq : ((2 ^ (2 * k) : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := by
        have hge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by omega)
        have heq : ((2 ^ (2 * k) : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          push_cast
          rw [← pow_mul, mul_comm]
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      have hpow_succ : ((2 ^ (k + 1) : ℕ) : ℝ) ^ (τ + ε) =
          (2 : ℝ) ^ (τ + ε) * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := by
        push_cast
        rw [pow_succ', Real.mul_rpow (by positivity) (by positivity)]
      have h2k_nonneg : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := by positivity
      calc ((strassenInvDet MM (k + 1)).program.cost : ℝ)
          ≤ 2 * (D * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε)) + 6 * (C * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε)) +
              5 * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := by
            have hM := hMM_cost k
            linarith
        _ = (2 * D + 6 * C + 5) * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := by ring
        _ ≤ (D * (2 : ℝ) ^ (τ + ε)) * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) :=
            mul_le_mul_of_nonneg_right hD_rec h2k_nonneg
        _ = D * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (τ + ε) := by
            rw [hpow_succ]; ring
  refine ⟨D * (2 : ℝ) ^ (τ + ε), mul_pos hDpos (by positivity), fun N hN1 => ?_⟩
  obtain ⟨k, hNk, hk2N⟩ := pow_two_between N hN1
  let S := strassenInvDet MM k
  have hS := strassenInvDet_correct MM hMM_corr (RatFunc F (SquareMatrixInput N)) k
  let p := linkProgram DivProgram.nil (padLink F N k) S.program
  have hSpec := hS (genericScalar (F := F) (I := SquareMatrixInput N))
    (fun ij => padMatrix F hNk ij.1 ij.2) (padMatrix_leadingPrincipalMinorsNonzero F hNk)
  have hEval : evalLink (genericScalar (F := F) (I := SquareMatrixInput N))
      (genericInput (F := F) (I := SquareMatrixInput N)) DivProgram.nil (padLink F N k) =
      fun ij => padMatrix F hNk ij.1 ij.2 := evalLink_padLink F hNk
  have hndz : p.NoDivZero :=
    noDivZeroOn_linkProgram genericScalar genericInput DivProgram.nil
      (by simp [DivProgram.NoDivZeroOn]) (padLink F N k)
      S.program (by simpa [hEval] using hSpec.1)
  have hpcost : p.cost = S.program.cost := by
    dsimp only [p]; rw [linkProgram_cost]; simp [DivProgram.cost]
  have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N.le
  have hrpow_le : ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) ≤ (2 * (N : ℝ)) ^ (τ + ε) :=
    Real.rpow_le_rpow (by positivity) h2k_le (by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hrpow_le
  have hcost_bound : (S.program.cost : ℝ) ≤ (D * (2 : ℝ) ^ (τ + ε)) * (N : ℝ) ^ (τ + ε) := by
    calc (S.program.cost : ℝ) ≤ D * ((2 ^ k : ℕ) : ℝ) ^ (τ + ε) := hcost_rec k
      _ ≤ D * ((2 : ℝ) ^ (τ + ε) * (N : ℝ) ^ (τ + ε)) :=
          mul_le_mul_of_nonneg_left hrpow_le hDpos.le
      _ = (D * (2 : ℝ) ^ (τ + ε)) * (N : ℝ) ^ (τ + ε) := by ring
  refine ⟨⟨⟨0 + S.registers, p, fun i j => linkRef 0 (padLink F N k) S.program
        (S.invOut ⟨i.val, lt_of_lt_of_le i.isLt hNk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩)⟩,
      ⟨hndz, ?_⟩, ?_⟩,
    ⟨⟨0 + S.registers, p, linkRef 0 (padLink F N k) S.program S.detOut⟩, ⟨hndz, ?_⟩, ?_⟩⟩
  · ext i j
    have hmul := congrFun (congrFun hSpec.2.1 ⟨i.val, lt_of_lt_of_le i.isLt hNk⟩)
      ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hmul
    have hsum : (∑ l : Fin (2 ^ k),
        S.program.eval genericScalar (fun ij => padMatrix F hNk ij.1 ij.2)
          (S.invOut ⟨i.val, lt_of_lt_of_le i.isLt hNk⟩ l) *
          padMatrix F hNk l ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩) =
        ∑ l : Fin N,
          p.genericVal (linkRef 0 (padLink F N k) S.program
            (S.invOut ⟨i.val, lt_of_lt_of_le i.isLt hNk⟩ ⟨l.val, lt_of_lt_of_le l.isLt hNk⟩)) *
            genericSquareMatrix F N l j := by
      have hzero : ∀ l : Fin (2 ^ k), ¬ l.val < N →
          padMatrix F hNk l ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩ = 0 := by
        intro l hl
        have hne : l ≠ ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩ := by
          intro heq; apply hl; rw [heq]; exact j.isLt
        simp [padMatrix, hl, hne]
      have hsum_cast := sum_eq_sum_castLE hNk
        (fun l => S.program.eval genericScalar (fun ij => padMatrix F hNk ij.1 ij.2)
            (S.invOut ⟨i.val, lt_of_lt_of_le i.isLt hNk⟩ l) *
          padMatrix F hNk l ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩)
        (fun l hl => by rw [hzero l hl, mul_zero])
      rw [hsum_cast]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hp_eq : p.genericVal (linkRef 0 (padLink F N k) S.program
            (S.invOut ⟨i.val, lt_of_lt_of_le i.isLt hNk⟩ ⟨l.val, lt_of_lt_of_le l.isLt hNk⟩)) =
          S.program.eval genericScalar (fun ij => padMatrix F hNk ij.1 ij.2)
            (S.invOut ⟨i.val, lt_of_lt_of_le i.isLt hNk⟩ (Fin.castLE hNk l)) := by
        dsimp only [DivProgram.genericVal, p]
        rw [eval_linkProgram_linkRef, hEval]
        rfl
      have hm_eq : padMatrix F hNk (Fin.castLE hNk l) ⟨j.val, lt_of_lt_of_le j.isLt hNk⟩ =
          genericSquareMatrix F N l j := by
        simp [padMatrix, genericSquareMatrix, l.isLt, j.isLt]
      rw [hp_eq, hm_eq]
    dsimp only
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← hsum, hmul]
    simp [Fin.ext_iff, Matrix.one_apply]
  · rw [InvAlgorithm.cost, hpcost]; exact hcost_bound
  · have hdet_pad : (padMatrix F hNk).det = (genericSquareMatrix F N).det := by
      let e : Fin N ⊕ Fin (2 ^ k - N) ≃ Fin (2 ^ k) :=
        finSumFinEquiv.trans (Fin.castOrderIso (by omega : N + (2 ^ k - N) = 2 ^ k)).toEquiv
      have hre : (padMatrix F hNk).reindex e.symm e.symm =
          Matrix.fromBlocks (genericSquareMatrix F N) 0 0 1 := by
        ext i j
        cases i with
        | inl i1 => cases j with
          | inl j1 =>
            have hv1 : (e (.inl i1)).val = i1.val := by simp [e, finSumFinEquiv_apply_left]
            have hv2 : (e (.inl j1)).val = j1.val := by simp [e, finSumFinEquiv_apply_left]
            have hi : (e (.inl i1)).val < N := by rw [hv1]; exact i1.isLt
            have hj : (e (.inl j1)).val < N := by rw [hv2]; exact j1.isLt
            change padMatrix F hNk (e (.inl i1)) (e (.inl j1)) = genericSquareMatrix F N i1 j1
            dsimp only [padMatrix, genericSquareMatrix, Matrix.of_apply]
            simp only [hi, hj, ↓reduceDIte]
            have hpair : ((⟨(e (.inl i1)).val, hi⟩ : Fin N),
                (⟨(e (.inl j1)).val, hj⟩ : Fin N)) = (i1, j1) :=
              Prod.ext (Fin.ext hv1) (Fin.ext hv2)
            rw [hpair]
          | inr j2 =>
            have hj : ¬ (N + j2.val) < N := by omega
            simp [e, padMatrix, i1.isLt, hj, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        | inr i2 => cases j with
          | inl j1 =>
            have hi : ¬ (N + i2.val) < N := by omega
            have hne_idx : Fin.natAdd N i2 ≠ Fin.castAdd (2 ^ k - N) j1 := by
              intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
            simp [e, padMatrix, hi, hne_idx, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
          | inr j2 =>
            have hi : ¬ (N + i2.val) < N := by omega
            simp [e, padMatrix, hi, finSumFinEquiv_apply_right, Fin.ext_iff, Matrix.one_apply]
      rw [← Matrix.det_reindex_self e.symm _, hre, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        mul_one]
    have hdet_gen : (genericSquareMatrix F N).det =
        algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
          (polyDetMatrix F N).det := by
      have hmap : genericSquareMatrix F N = (polyDetMatrix F N).map
          (algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))) := by
        ext i j; rfl
      rw [hmap, ← RingHom.mapMatrix_apply, RingHom.map_det]
    have hp_eq : p.genericVal (linkRef 0 (padLink F N k) S.program S.detOut) =
        S.program.eval genericScalar (fun ij => padMatrix F hNk ij.1 ij.2) S.detOut := by
      dsimp only [DivProgram.genericVal, p]
      rw [eval_linkProgram_linkRef, hEval]
    have hpad_eta : (Matrix.of fun i j => padMatrix F hNk (i, j).1 (i, j).2) = padMatrix F hNk := by
      ext i j; rfl
    rw [hp_eq, hSpec.2.2, hpad_eta, hdet_pad, hdet_gen]
  · rw [DetAlgorithm.cost, hpcost]; exact hcost_bound

lemma inv_det_admissible_of_formalAdmissible {F : Type*} [Field F] {τ : ℝ}
    (hτ : OAI.FormalAdmissibleExponent F 1 1 1 τ) :
    InvAdmissibleExponent F τ ∧ DetAdmissibleExponent F τ := by
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨D, hD, hN⟩ := strassen_inv_det_bound hτ ε hε
    exact ⟨D, hD, fun N hN1 => (hN N hN1).1⟩
  · obtain ⟨D, hD, hN⟩ := strassen_inv_det_bound hτ ε hε
    exact ⟨D, hD, fun N hN1 => (hN N hN1).2⟩

lemma solveAdmissible_of_inv_and_formalAdmissible {F : Type*} [Field F] {τ : ℝ}
    (hInv : InvAdmissibleExponent F τ)
    (hMat : OAI.FormalAdmissibleExponent F 1 1 1 τ) :
    SolveAdmissibleExponent F τ := by
  intro ε hε
  obtain ⟨C₁, hC₁, hN₁⟩ := hInv ε hε
  obtain ⟨C₂, hC₂, hN₂⟩ := hMat ε hε
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun N hN => ?_⟩
  obtain ⟨Pinv, hPinv, hcost1⟩ := hN₁ N hN
  obtain ⟨Pmat, hPmat, hcost2⟩ := hN₂ N hN
  have hw : OAI.wireDimension N 1 = N := by simpa using wireDimension_nat N 1
  let mm := castMatrixAlgorithm hw hw hw Pmat
  have hmm : OAI.FormalCorrect mm := castMatrixAlgorithm_correct hw hw hw Pmat hPmat
  have hmm_cost : mm.cost = Pmat.cost := castMatrixAlgorithm_cost hw hw hw Pmat
  let linkA : SquareMatrixInput N → F ⊕ (SolveInput N ⊕ Fin 0) :=
    fun (i, j) => .inr (.inl (.inl (i, j)))
  let p1 := linkProgram DivProgram.nil linkA Pinv.program
  let invReg : Fin N → Fin N → Fin (0 + Pinv.registers) :=
    fun i j => linkRef 0 linkA Pinv.program (Pinv.output i j)
  let s2 := linkMatMul mm p1 (fun i j => .inr (.inr (invReg i j)))
    (fun i j => .inr (.inl (.inr (i, j))))
  let ψ := ratFuncRename (F := F) (Sum.inl : SquareMatrixInput N → SolveInput N) Sum.inl_injective
  have hmap := divProgram_eval_map ψ genericScalar genericInput Pinv.program hPinv.1
  have hs_comp : (ψ ∘ (genericScalar (F := F) (I := SquareMatrixInput N))) =
      genericScalar (F := F) (I := SolveInput N) := by
    ext c
    exact DFunLike.congr_fun (ratFuncRename_genericScalar (F := F) Sum.inl Sum.inl_injective) c
  have hx_comp : (ψ ∘ (genericInput (F := F) (I := SquareMatrixInput N))) =
      evalLink genericScalar genericInput DivProgram.nil linkA := by
    ext ⟨i, j⟩
    exact ratFuncRename_genericInput (F := F) Sum.inl Sum.inl_injective (i, j)
  have hx_comp2 : (ψ ∘ (genericInput (F := F) (I := SquareMatrixInput N))) =
      evalLink (ψ ∘ genericScalar) genericInput DivProgram.nil linkA := by
    ext ⟨i, j⟩
    exact ratFuncRename_genericInput (F := F) Sum.inl Sum.inl_injective (i, j)
  have hp1_ndz : p1.NoDivZero := by
    refine noDivZeroOn_linkProgram genericScalar genericInput DivProgram.nil
      (by simp [DivProgram.NoDivZeroOn]) linkA Pinv.program ?_
    rw [← hx_comp, ← hs_comp]
    exact hmap.1
  refine ⟨⟨s2.1, s2.2.1, s2.2.2.1⟩, ⟨linkMatMul_noDivZeroOn _ _ mm p1 hp1_ndz _ _, ?_⟩, ?_⟩
  · have hinv_mul : genericSolveA F N * (Matrix.of fun i j => p1.genericVal (invReg i j)) = 1 := by
      have hinv_map : (Matrix.of fun i j => p1.genericVal (invReg i j)) =
          (Matrix.of fun i j => Pinv.program.genericVal (Pinv.output i j)).map ψ := by
        ext i j
        dsimp only [Matrix.of_apply, Matrix.map_apply, DivProgram.genericVal, p1, invReg]
        rw [eval_linkProgram_linkRef, ← hs_comp, ← hx_comp2]
        exact hmap.2 (Pinv.output i j)
      have hA_map : genericSolveA F N = (genericSquareMatrix F N).map ψ := by
        ext i j
        dsimp only [genericSolveA, genericSquareMatrix, Matrix.map_apply, Matrix.of_apply]
        exact (ratFuncRename_genericInput (F := F) Sum.inl Sum.inl_injective (i, j)).symm
      have hdet_inv : (Matrix.of fun i j => Pinv.program.genericVal (Pinv.output i j)) *
          genericSquareMatrix F N = 1 := hPinv.2
      have hdet_mul : (Matrix.of fun i j => Pinv.program.genericVal (Pinv.output i j)).det *
          (genericSquareMatrix F N).det = 1 := by
        rw [← Matrix.det_mul, hdet_inv, Matrix.det_one]
      have hdet_unit : IsUnit (genericSquareMatrix F N).det :=
        Ne.isUnit (right_ne_zero_of_mul (by rw [hdet_mul]; exact one_ne_zero))
      have hcomm : genericSquareMatrix F N *
          (Matrix.of fun i j => Pinv.program.genericVal (Pinv.output i j)) = 1 := by
        have heq : (Matrix.of fun i j => Pinv.program.genericVal (Pinv.output i j)) =
            (genericSquareMatrix F N)⁻¹ := by
          calc _ = _ * (genericSquareMatrix F N * (genericSquareMatrix F N)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ hdet_unit, Matrix.mul_one]
            _ = (_ * genericSquareMatrix F N) * (genericSquareMatrix F N)⁻¹ := by
                rw [Matrix.mul_assoc]
            _ = (genericSquareMatrix F N)⁻¹ := by rw [hdet_inv, Matrix.one_mul]
        rw [heq, Matrix.mul_nonsing_inv _ hdet_unit]
      rw [hA_map, hinv_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
        ← map_mul, hcomm, map_one]
    have hs2_eq : (Matrix.of fun i j => s2.2.1.genericVal (s2.2.2.1 i j)) =
        (Matrix.of fun i j => p1.genericVal (invReg i j)) * genericSolveB F N := by
      ext i k
      dsimp only [Matrix.of_apply, DivProgram.genericVal, s2]
      rw [linkMatMul_eval_out _ _ mm hmm p1 _ _ i k]
      simp [Matrix.mul_apply, evalPort, genericSolveB]
    rw [hs2_eq, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
  · have hcost_tot : s2.2.1.cost = Pinv.cost + mm.cost := by
      dsimp only [s2, p1]
      rw [linkMatMul_cost, linkProgram_cost]
      simp [InvAlgorithm.cost, DivProgram.cost]
    rw [SolveAlgorithm.cost, hcost_tot, hmm_cost]
    push_cast
    linarith

/-- Upper bound `omegaInv F ≤ omega F` via Strassen's (1969) Schur-complement recursion. -/
theorem omegaInv_le_omega (F : Type*) [Field F] : omegaInv F ≤ omega F := by
  refine le_csInf ⟨3, formalAdmissibleExponent_three F⟩ fun τ hτ => ?_
  exact csInf_le ⟨0, fun _ h => zero_le_of_invAdmissible h⟩
    (inv_det_admissible_of_formalAdmissible hτ).1

/-- Upper bound `omegaDet F ≤ omega F` via Strassen's (1969) Schur-complement recursion. -/
theorem omegaDet_le_omega (F : Type*) [Field F] : omegaDet F ≤ omega F := by
  refine le_csInf ⟨3, formalAdmissibleExponent_three F⟩ fun τ hτ => ?_
  exact csInf_le ⟨0, fun _ h => zero_le_of_detAdmissible h⟩
    (inv_det_admissible_of_formalAdmissible hτ).2

/-- Upper bound `omegaSolve F ≤ omega F` via `A⁻¹ B`. -/
theorem omegaSolve_le_omega (F : Type*) [Field F] : omegaSolve F ≤ omega F := by
  refine le_csInf ⟨3, formalAdmissibleExponent_three F⟩ fun τ hτ => ?_
  exact csInf_le ⟨0, fun _ h => zero_le_of_solveAdmissible h⟩
    (solveAdmissible_of_inv_and_formalAdmissible
      (inv_det_admissible_of_formalAdmissible hτ).1 hτ)

end UpperBoundMain

end StrassenUpperBounds

/-! ## 6. Baur–Strassen (1983) Reverse-Mode Differentiation and `omegaInv F ≤ omegaDet F` -/

section BaurStrassenReverseMode

section FracPDeriv

variable {F I : Type*} [Field F] [DecidableEq I]

omit [DecidableEq I] in
private lemma localization_r_mvpoly {a₁ a₂ : MvPolynomial I F}
    {b₁ b₂ : nonZeroDivisors (MvPolynomial I F)}
    (h : Localization.r (nonZeroDivisors (MvPolynomial I F)) (a₁, b₁) (a₂, b₂)) :
    a₁ * (b₂ : MvPolynomial I F) = a₂ * (b₁ : MvPolynomial I F) := by
  rw [Localization.r_iff_exists] at h
  obtain ⟨c, hc⟩ := h
  have hc0 : (c : MvPolynomial I F) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
  have hc' : (c : MvPolynomial I F) * (a₁ * (b₂ : MvPolynomial I F) - a₂ * (b₁ : MvPolynomial I F)) = 0 := by
    have := congrArg (· - (c : MvPolynomial I F) * ((b₁ : MvPolynomial I F) * a₂)) hc
    simp only [sub_self] at this
    linear_combination this
  rcases mul_eq_zero.mp hc' with hcz | hsub
  · exact absurd hcz hc0
  · exact sub_eq_zero.mp hsub

/-- Partial derivative on `RatFunc F I := FractionRing (MvPolynomial I F)`. -/
noncomputable def fracPDeriv (i : I) (x : RatFunc F I) : RatFunc F I :=
  Localization.liftOn x
    (fun p q => Localization.mk
      (MvPolynomial.pderiv i p * (q : MvPolynomial I F) - p * MvPolynomial.pderiv i (q : MvPolynomial I F))
      (q * q))
    (by
      intro a₁ a₂ b₁ b₂ h
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      have hab := localization_r_mvpoly h
      have hderiv := congrArg (MvPolynomial.pderiv i) hab
      simp only [MvPolynomial.pderiv_mul] at hderiv
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
      have hcancel :
          ((b₂ : MvPolynomial I F) * (b₂ : MvPolynomial I F)) *
            (MvPolynomial.pderiv i a₁ * (b₁ : MvPolynomial I F) - a₁ * MvPolynomial.pderiv i (b₁ : MvPolynomial I F)) -
          ((b₁ : MvPolynomial I F) * (b₁ : MvPolynomial I F)) *
            (MvPolynomial.pderiv i a₂ * (b₂ : MvPolynomial I F) - a₂ * MvPolynomial.pderiv i (b₂ : MvPolynomial I F)) = 0 := by
        linear_combination
          ((b₁ : MvPolynomial I F) * (b₂ : MvPolynomial I F)) * hderiv -
          ((b₂ : MvPolynomial I F) * MvPolynomial.pderiv i (b₁ : MvPolynomial I F) +
            (b₁ : MvPolynomial I F) * MvPolynomial.pderiv i (b₂ : MvPolynomial I F)) * hab
      exact sub_eq_zero.mp hcancel)

omit [DecidableEq I] in
lemma fracPDeriv_mk (i : I) (p : MvPolynomial I F) (q : nonZeroDivisors (MvPolynomial I F)) :
    fracPDeriv i (Localization.mk p q : RatFunc F I) =
      (algebraMap (MvPolynomial I F) (RatFunc F I)
          (MvPolynomial.pderiv i p * (q : MvPolynomial I F) -
            p * MvPolynomial.pderiv i (q : MvPolynomial I F))) /
        ((algebraMap (MvPolynomial I F) (RatFunc F I) (q : MvPolynomial I F)) *
          algebraMap (MvPolynomial I F) (RatFunc F I) (q : MvPolynomial I F)) := by
  dsimp only [fracPDeriv]
  rw [Localization.liftOn_mk, FractionRing.mk_eq_div, Submonoid.coe_mul, map_mul]

omit [DecidableEq I] in
lemma fracPDeriv_algebraMap (i : I) (p : MvPolynomial I F) :
    fracPDeriv i (algebraMap (MvPolynomial I F) (RatFunc F I) p) =
      algebraMap (MvPolynomial I F) (RatFunc F I) (MvPolynomial.pderiv i p) := by
  change fracPDeriv i (Localization.mk p 1 : RatFunc F I) = _
  rw [fracPDeriv_mk]
  simp

omit [DecidableEq I] in
lemma fracPDeriv_genericScalar (i : I) (c : F) :
    fracPDeriv i (genericScalar (I := I) c) = 0 := by
  dsimp only [genericScalar, RingHom.comp_apply]
  rw [fracPDeriv_algebraMap, MvPolynomial.pderiv_C, map_zero]

lemma fracPDeriv_genericInput (i j : I) :
    fracPDeriv i (genericInput (F := F) j) = if i = j then 1 else 0 := by
  dsimp only [genericInput]
  rw [fracPDeriv_algebraMap, MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h, eq_comm]

omit [DecidableEq I] in
lemma fracPDeriv_add (i : I) (x y : RatFunc F I) :
    fracPDeriv i (x + y) = fracPDeriv i x + fracPDeriv i y := by
  refine Localization.induction_on₂ x y fun ⟨a, b⟩ ⟨c, d⟩ => ?_
  change fracPDeriv i (Localization.mk a b + Localization.mk c d : RatFunc F I) =
    fracPDeriv i (Localization.mk a b : RatFunc F I) +
    fracPDeriv i (Localization.mk c d : RatFunc F I)
  rw [Localization.add_mk, fracPDeriv_mk, fracPDeriv_mk, fracPDeriv_mk]
  have hb0 : algebraMap (MvPolynomial I F) (RatFunc F I) (b : MvPolynomial I F) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
      ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have hd0 : algebraMap (MvPolynomial I F) (RatFunc F I) (d : MvPolynomial I F) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp d.2)
      ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, MvPolynomial.pderiv_mul]
  field_simp
  ring

omit [DecidableEq I] in
lemma fracPDeriv_sub (i : I) (x y : RatFunc F I) :
    fracPDeriv i (x - y) = fracPDeriv i x - fracPDeriv i y := by
  refine Localization.induction_on₂ x y fun ⟨a, b⟩ ⟨c, d⟩ => ?_
  have hsub : (Localization.mk a b : RatFunc F I) - Localization.mk c d =
      Localization.mk (a * d - c * b) (b * d) := by
    rw [FractionRing.mk_eq_div, FractionRing.mk_eq_div, FractionRing.mk_eq_div]
    have hb0 : algebraMap (MvPolynomial I F) (RatFunc F I) (b : MvPolynomial I F) ≠ 0 :=
      fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
        ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    have hd0 : algebraMap (MvPolynomial I F) (RatFunc F I) (d : MvPolynomial I F) ≠ 0 :=
      fun h => (mem_nonZeroDivisors_iff_ne_zero.mp d.2)
        ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    simp only [Submonoid.coe_mul, map_sub, map_mul]
    field_simp
  change fracPDeriv i ((Localization.mk a b : RatFunc F I) - Localization.mk c d) =
    fracPDeriv i (Localization.mk a b : RatFunc F I) -
    fracPDeriv i (Localization.mk c d : RatFunc F I)
  rw [hsub, fracPDeriv_mk, fracPDeriv_mk, fracPDeriv_mk]
  have hb0 : algebraMap (MvPolynomial I F) (RatFunc F I) (b : MvPolynomial I F) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
      ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have hd0 : algebraMap (MvPolynomial I F) (RatFunc F I) (d : MvPolynomial I F) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp d.2)
      ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, MvPolynomial.pderiv_mul]
  field_simp
  ring

omit [DecidableEq I] in
lemma fracPDeriv_mul (i : I) (x y : RatFunc F I) :
    fracPDeriv i (x * y) = fracPDeriv i x * y + x * fracPDeriv i y := by
  refine Localization.induction_on₂ x y fun ⟨a, b⟩ ⟨c, d⟩ => ?_
  have hmul : (Localization.mk a b : RatFunc F I) * Localization.mk c d =
      Localization.mk (a * c) (b * d) := by
    rw [FractionRing.mk_eq_div, FractionRing.mk_eq_div, FractionRing.mk_eq_div]
    simp only [Submonoid.coe_mul, map_mul]
    ring
  change fracPDeriv i ((Localization.mk a b : RatFunc F I) * Localization.mk c d) =
    fracPDeriv i (Localization.mk a b : RatFunc F I) * (Localization.mk c d : RatFunc F I) +
    (Localization.mk a b : RatFunc F I) * fracPDeriv i (Localization.mk c d : RatFunc F I)
  rw [hmul, fracPDeriv_mk, fracPDeriv_mk, fracPDeriv_mk,
    FractionRing.mk_eq_div (r := a), FractionRing.mk_eq_div (r := c)]
  have hb0 : algebraMap (MvPolynomial I F) (RatFunc F I) (b : MvPolynomial I F) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
      ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  have hd0 : algebraMap (MvPolynomial I F) (RatFunc F I) (d : MvPolynomial I F) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp d.2)
      ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
  simp only [Submonoid.coe_mul, map_add, map_sub, map_mul, MvPolynomial.pderiv_mul]
  field_simp
  ring

omit [DecidableEq I] in
lemma fracPDeriv_div (i : I) (x y : RatFunc F I) (hy : y ≠ 0) :
    fracPDeriv i (x / y) = (fracPDeriv i x * y - x * fracPDeriv i y) / (y * y) := by
  have hmul : (x / y) * y = x := div_mul_cancel₀ x hy
  have hd := congrArg (fracPDeriv i) hmul
  rw [fracPDeriv_mul] at hd
  have hy2 : y * y ≠ 0 := mul_ne_zero hy hy
  apply eq_div_of_mul_eq hy2
  calc
    fracPDeriv i (x / y) * (y * y) = (fracPDeriv i (x / y) * y) * y := by ring
    _ = (fracPDeriv i x - (x / y) * fracPDeriv i y) * y := by rw [eq_sub_of_add_eq hd]
    _ = fracPDeriv i x * y - ((x / y) * y) * fracPDeriv i y := by ring
    _ = fracPDeriv i x * y - x * fracPDeriv i y := by rw [hmul]

end FracPDeriv

section ReverseModeCircuit

variable {F I : Type*} [Field F] [DecidableEq I]

private def hasInput : {r : ℕ} → DivProgram F I r → I → Prop
  | _, .nil, _ => False
  | _, .snoc p g, i => hasInput p i ∨ g = .input i

private def AtMostOneInput : {r : ℕ} → DivProgram F I r → Prop
  | _, .nil => True
  | _, .snoc p g => AtMostOneInput p ∧ ∀ i, g = .input i → ¬ hasInput p i

structure DedupState (F I : Type*) (r : ℕ) where
  prog : DivProgram F I r
  remap : Fin r → Fin r
  first : I → Option (Fin r)

noncomputable def dedupInputs :
    {r : ℕ} → (p : DivProgram F I r) → DedupState F I r
  | 0, .nil => { prog := .nil, remap := Fin.elim0, first := fun _ => none }
  | _ + 1, .snoc p g =>
    let st := dedupInputs p
    let g' := g.reindex st.remap
    match g' with
    | .input i =>
      match st.first i with
      | some u =>
        { prog := st.prog.snoc (.constant 0)
          remap := Fin.lastCases u.castSucc (fun j => (st.remap j).castSucc)
          first := fun x => (st.first x).map Fin.castSucc }
      | none =>
        { prog := st.prog.snoc (.input i)
          remap := Fin.lastCases (Fin.last _) (fun j => (st.remap j).castSucc)
          first := fun x => if x = i then some (Fin.last _) else (st.first x).map Fin.castSucc }
    | .constant c =>
      { prog := st.prog.snoc (.constant c)
        remap := Fin.lastCases (Fin.last _) (fun j => (st.remap j).castSucc)
        first := fun x => (st.first x).map Fin.castSucc }
    | .add a b =>
      { prog := st.prog.snoc (.add a b)
        remap := Fin.lastCases (Fin.last _) (fun j => (st.remap j).castSucc)
        first := fun x => (st.first x).map Fin.castSucc }
    | .sub a b =>
      { prog := st.prog.snoc (.sub a b)
        remap := Fin.lastCases (Fin.last _) (fun j => (st.remap j).castSucc)
        first := fun x => (st.first x).map Fin.castSucc }
    | .mul a b =>
      { prog := st.prog.snoc (.mul a b)
        remap := Fin.lastCases (Fin.last _) (fun j => (st.remap j).castSucc)
        first := fun x => (st.first x).map Fin.castSucc }
    | .div a b =>
      { prog := st.prog.snoc (.div a b)
        remap := Fin.lastCases (Fin.last _) (fun j => (st.remap j).castSucc)
        first := fun x => (st.first x).map Fin.castSucc }

private lemma dedupInputs_spec :
    {r : ℕ} → (p : DivProgram F I r) →
      let st := dedupInputs p
      st.prog.cost = p.cost ∧
      st.prog.mulDivCost = p.mulDivCost ∧
      AtMostOneInput st.prog ∧
      (∀ i, hasInput st.prog i ↔ ∃ u, st.first i = some u) ∧
      (∀ i u, st.first i = some u → st.prog.genericVal u = genericInput i) ∧
      (p.NoDivZero → st.prog.NoDivZero ∧
        ∀ u : Fin r, st.prog.genericVal (st.remap u) = p.genericVal u)
  | 0, .nil => by
    dsimp only [dedupInputs]
    refine ⟨rfl, rfl, trivial, fun _ => ⟨False.elim, fun ⟨u, _⟩ => u.elim0⟩,
      fun _ u _ => u.elim0, fun _ => ⟨trivial, fun u => u.elim0⟩⟩
  | m + 1, .snoc p g => by
    have ih := dedupInputs_spec p
    dsimp only at ih
    have ih1 := ih.1
    have ih2 := ih.2.1
    have ih3 := ih.2.2.1
    have ih4 := ih.2.2.2.1
    have ih5 := ih.2.2.2.2.1
    have ih6 := ih.2.2.2.2.2
    cases g with
    | input i =>
      simp only [dedupInputs, DivGate.reindex]
      cases hfi : (dedupInputs p).first i with
      | some u =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [DivProgram.cost, DivGate.cost, ih1]
        · simp [DivProgram.mulDivCost, DivGate.mulDivCost, ih2]
        · refine ⟨ih3, fun j hj => by cases hj⟩
        · intro j
          simp only [hasInput, Option.map_eq_some_iff]
          constructor
          · rintro (hj | hbot)
            · obtain ⟨v, hv⟩ := (ih4 j).mp hj
              exact ⟨v.castSucc, v, hv, rfl⟩
            · cases hbot
          · rintro ⟨_, v, hv, rfl⟩
            exact Or.inl ((ih4 j).mpr ⟨v, hv⟩)
        · intro j w hw
          simp only [Option.map_eq_some_iff] at hw
          rcases hw with ⟨v, hv, rfl⟩
          simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
          exact ih5 j v hv
        · intro hndz
          have hih := ih6 hndz.1
          refine ⟨⟨hih.1, trivial⟩, fun idx => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) idx
          · simp only [Fin.lastCases_last, DivProgram.genericVal, DivProgram.eval,
              Fin.lastCases_castSucc, DivProgram.evalGate]
            exact ih5 i u hfi
          · simp only [Fin.lastCases_castSucc, DivProgram.genericVal, DivProgram.eval]
            exact hih.2 j
      | none =>
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [DivProgram.cost, DivGate.cost, ih1]
        · simp [DivProgram.mulDivCost, DivGate.mulDivCost, ih2]
        · refine ⟨ih3, fun j hj => ?_⟩
          have hji : i = j := DivGate.input.inj hj
          subst hji
          intro hhas
          obtain ⟨v, hv⟩ := (ih4 i).mp hhas
          rw [hfi] at hv
          cases hv
        · intro j
          simp only [hasInput]
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, or_true, true_iff]
            exact ⟨Fin.last _, rfl⟩
          · have hneq : (DivGate.input i : DivGate F I (Fin m)) ≠ .input j :=
              fun h => hji (DivGate.input.inj h).symm
            simp only [hji, ↓reduceIte, hneq, or_false, Option.map_eq_some_iff]
            constructor
            · intro hj
              obtain ⟨v, hv⟩ := (ih4 j).mp hj
              exact ⟨v.castSucc, v, hv, rfl⟩
            · rintro ⟨_, v, hv, rfl⟩
              exact (ih4 j).mpr ⟨v, hv⟩
        · intro j w hw
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, Option.some.injEq] at hw
            subst hw
            simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate]
          · simp only [hji, ↓reduceIte, Option.map_eq_some_iff] at hw
            rcases hw with ⟨v, hv, rfl⟩
            simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
            exact ih5 j v hv
        · intro hndz
          have hih := ih6 hndz.1
          refine ⟨⟨hih.1, trivial⟩, fun idx => ?_⟩
          refine Fin.lastCases ?_ (fun j => ?_) idx
          · simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate]
          · simp only [Fin.lastCases_castSucc, DivProgram.genericVal, DivProgram.eval]
            exact hih.2 j
    | constant c =>
      simp only [dedupInputs, DivGate.reindex]
      refine ⟨by simp [DivProgram.cost, DivGate.cost, ih1],
        by simp [DivProgram.mulDivCost, DivGate.mulDivCost, ih2],
        ⟨ih3, fun j hj => by cases hj⟩,
        fun j => by
          simp only [hasInput, Option.map_eq_some_iff]
          constructor
          · rintro (hj | hbot)
            · obtain ⟨v, hv⟩ := (ih4 j).mp hj
              exact ⟨v.castSucc, v, hv, rfl⟩
            · cases hbot
          · rintro ⟨_, v, hv, rfl⟩
            exact Or.inl ((ih4 j).mpr ⟨v, hv⟩),
        fun j w hw => by
          simp only [Option.map_eq_some_iff] at hw
          rcases hw with ⟨v, hv, rfl⟩
          simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
          exact ih5 j v hv,
        fun hndz => by
          have hih := ih6 hndz.1
          refine ⟨⟨hih.1, trivial⟩, fun idx => Fin.lastCases ?_ (fun j => ?_) idx⟩
          · simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate]
          · simp only [Fin.lastCases_castSucc, DivProgram.genericVal, DivProgram.eval]
            exact hih.2 j⟩
    | add a b =>
      simp only [dedupInputs, DivGate.reindex]
      refine ⟨by simp [DivProgram.cost, DivGate.cost, ih1],
        by simp [DivProgram.mulDivCost, DivGate.mulDivCost, ih2],
        ⟨ih3, fun j hj => by cases hj⟩,
        fun j => by
          simp only [hasInput, Option.map_eq_some_iff]
          constructor
          · rintro (hj | hbot)
            · obtain ⟨v, hv⟩ := (ih4 j).mp hj
              exact ⟨v.castSucc, v, hv, rfl⟩
            · cases hbot
          · rintro ⟨_, v, hv, rfl⟩
            exact Or.inl ((ih4 j).mpr ⟨v, hv⟩),
        fun j w hw => by
          simp only [Option.map_eq_some_iff] at hw
          rcases hw with ⟨v, hv, rfl⟩
          simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
          exact ih5 j v hv,
        fun hndz => by
          have hih := ih6 hndz.1
          refine ⟨⟨hih.1, trivial⟩, fun idx => Fin.lastCases ?_ (fun j => ?_) idx⟩
          · simp only [Fin.lastCases_last, DivProgram.genericVal, DivProgram.eval,
              DivProgram.evalGate]
            rw [← DivProgram.genericVal, ← DivProgram.genericVal, hih.2 a, hih.2 b]
          · simp only [Fin.lastCases_castSucc, DivProgram.genericVal, DivProgram.eval]
            exact hih.2 j⟩
    | sub a b =>
      simp only [dedupInputs, DivGate.reindex]
      refine ⟨by simp [DivProgram.cost, DivGate.cost, ih1],
        by simp [DivProgram.mulDivCost, DivGate.mulDivCost, ih2],
        ⟨ih3, fun j hj => by cases hj⟩,
        fun j => by
          simp only [hasInput, Option.map_eq_some_iff]
          constructor
          · rintro (hj | hbot)
            · obtain ⟨v, hv⟩ := (ih4 j).mp hj
              exact ⟨v.castSucc, v, hv, rfl⟩
            · cases hbot
          · rintro ⟨_, v, hv, rfl⟩
            exact Or.inl ((ih4 j).mpr ⟨v, hv⟩),
        fun j w hw => by
          simp only [Option.map_eq_some_iff] at hw
          rcases hw with ⟨v, hv, rfl⟩
          simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
          exact ih5 j v hv,
        fun hndz => by
          have hih := ih6 hndz.1
          refine ⟨⟨hih.1, trivial⟩, fun idx => Fin.lastCases ?_ (fun j => ?_) idx⟩
          · simp only [Fin.lastCases_last, DivProgram.genericVal, DivProgram.eval,
              DivProgram.evalGate]
            rw [← DivProgram.genericVal, ← DivProgram.genericVal, hih.2 a, hih.2 b]
          · simp only [Fin.lastCases_castSucc, DivProgram.genericVal, DivProgram.eval]
            exact hih.2 j⟩
    | mul a b =>
      simp only [dedupInputs, DivGate.reindex]
      refine ⟨by simp [DivProgram.cost, DivGate.cost, ih1],
        by simp [DivProgram.mulDivCost, DivGate.mulDivCost, ih2],
        ⟨ih3, fun j hj => by cases hj⟩,
        fun j => by
          simp only [hasInput, Option.map_eq_some_iff]
          constructor
          · rintro (hj | hbot)
            · obtain ⟨v, hv⟩ := (ih4 j).mp hj
              exact ⟨v.castSucc, v, hv, rfl⟩
            · cases hbot
          · rintro ⟨_, v, hv, rfl⟩
            exact Or.inl ((ih4 j).mpr ⟨v, hv⟩),
        fun j w hw => by
          simp only [Option.map_eq_some_iff] at hw
          rcases hw with ⟨v, hv, rfl⟩
          simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
          exact ih5 j v hv,
        fun hndz => by
          have hih := ih6 hndz.1
          refine ⟨⟨hih.1, trivial⟩, fun idx => Fin.lastCases ?_ (fun j => ?_) idx⟩
          · simp only [Fin.lastCases_last, DivProgram.genericVal, DivProgram.eval,
              DivProgram.evalGate]
            rw [← DivProgram.genericVal, ← DivProgram.genericVal, hih.2 a, hih.2 b]
          · simp only [Fin.lastCases_castSucc, DivProgram.genericVal, DivProgram.eval]
            exact hih.2 j⟩
    | div a b =>
      simp only [dedupInputs, DivGate.reindex]
      refine ⟨by simp [DivProgram.cost, DivGate.cost, ih1],
        by simp [DivProgram.mulDivCost, DivGate.mulDivCost, ih2],
        ⟨ih3, fun j hj => by cases hj⟩,
        fun j => by
          simp only [hasInput, Option.map_eq_some_iff]
          constructor
          · rintro (hj | hbot)
            · obtain ⟨v, hv⟩ := (ih4 j).mp hj
              exact ⟨v.castSucc, v, hv, rfl⟩
            · cases hbot
          · rintro ⟨_, v, hv, rfl⟩
            exact Or.inl ((ih4 j).mpr ⟨v, hv⟩),
        fun j w hw => by
          simp only [Option.map_eq_some_iff] at hw
          rcases hw with ⟨v, hv, rfl⟩
          simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
          exact ih5 j v hv,
        fun hndz => by
          simp only [DivProgram.NoDivZero, DivProgram.NoDivZeroOn] at hndz
          have hih := ih6 hndz.1
          refine ⟨⟨hih.1, ?_⟩, fun idx => Fin.lastCases ?_ (fun j => ?_) idx⟩
          · dsimp only; rw [← DivProgram.genericVal, hih.2 b]; exact hndz.2
          · simp only [Fin.lastCases_last, DivProgram.genericVal, DivProgram.eval,
              DivProgram.evalGate]
            rw [← DivProgram.genericVal, ← DivProgram.genericVal, hih.2 a, hih.2 b]
          · simp only [Fin.lastCases_castSucc, DivProgram.genericVal, DivProgram.eval]
            exact hih.2 j⟩

noncomputable def evalOpt {s : ℕ} (prog : DivProgram F I s) :
    Option (Fin s) → RatFunc F I
  | none => 0
  | some u => prog.genericVal u

def addToOpt {s : ℕ} (prog : DivProgram F I s) (a : Option (Fin s)) (b : Fin s) :
    Σ s' : ℕ, DivProgram F I s' × (Fin s → Fin s') × Option (Fin s') :=
  match a with
  | none => ⟨s, prog, id, some b⟩
  | some u => ⟨s + 1, prog.snoc (.add u b), Fin.castSucc, some (Fin.last s)⟩

omit [DecidableEq I] in
private lemma addToOpt_spec {s : ℕ} (prog : DivProgram F I s) (hp : prog.NoDivZero)
    (a : Option (Fin s)) (b : Fin s) :
    let res := addToOpt prog a b
    res.2.1.NoDivZero ∧
    res.2.1.cost ≤ prog.cost + 1 ∧
    res.2.1.mulDivCost = prog.mulDivCost ∧
    (∀ v : Fin s, res.2.1.genericVal (res.2.2.1 v) = prog.genericVal v) ∧
    evalOpt res.2.1 res.2.2.2 = evalOpt prog a + prog.genericVal b := by
  cases a with
  | none =>
    simp [addToOpt, evalOpt, hp]
  | some u =>
    refine ⟨⟨hp, trivial⟩, by simp [addToOpt, DivProgram.cost, DivGate.cost],
      by simp [addToOpt, DivProgram.mulDivCost, DivGate.mulDivCost], ?_, ?_⟩
    · intro v
      simp [addToOpt, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
    · simp [addToOpt, evalOpt, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
        Fin.lastCases_last]

def subFromOpt {s : ℕ} (prog : DivProgram F I s) (zeroReg : Fin s)
    (a : Option (Fin s)) (b : Fin s) :
    Σ s' : ℕ, DivProgram F I s' × (Fin s → Fin s') × Option (Fin s') :=
  match a with
  | none => ⟨s + 1, prog.snoc (.sub zeroReg b), Fin.castSucc, some (Fin.last s)⟩
  | some u => ⟨s + 1, prog.snoc (.sub u b), Fin.castSucc, some (Fin.last s)⟩

omit [DecidableEq I] in
private lemma subFromOpt_spec {s : ℕ} (prog : DivProgram F I s) (hp : prog.NoDivZero)
    (zeroReg : Fin s) (hz : prog.genericVal zeroReg = 0)
    (a : Option (Fin s)) (b : Fin s) :
    let res := subFromOpt prog zeroReg a b
    res.2.1.NoDivZero ∧
    res.2.1.cost ≤ prog.cost + 1 ∧
    res.2.1.mulDivCost = prog.mulDivCost ∧
    (∀ v : Fin s, res.2.1.genericVal (res.2.2.1 v) = prog.genericVal v) ∧
    evalOpt res.2.1 res.2.2.2 = evalOpt prog a - prog.genericVal b := by
  cases a with
  | none =>
    refine ⟨⟨hp, trivial⟩, by simp [subFromOpt, DivProgram.cost, DivGate.cost],
      by simp [subFromOpt, DivProgram.mulDivCost, DivGate.mulDivCost], ?_, ?_⟩
    · intro v
      simp [subFromOpt, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
    · simp only [subFromOpt, evalOpt, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
        Fin.lastCases_last]
      rw [← DivProgram.genericVal, hz, zero_sub]
  | some u =>
    refine ⟨⟨hp, trivial⟩, by simp [subFromOpt, DivProgram.cost, DivGate.cost],
      by simp [subFromOpt, DivProgram.mulDivCost, DivGate.mulDivCost], ?_, ?_⟩
    · intro v
      simp [subFromOpt, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
    · simp [subFromOpt, evalOpt, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
        Fin.lastCases_last]

/-- State carried during the reverse pass of Baur–Strassen differentiation. -/
structure RevOut (F I : Type*) (s0 : ℕ) where
  registers : ℕ
  program : DivProgram F I registers
  lift : Fin s0 → Fin registers
  grad : I → Option (Fin registers)

noncomputable def revAddStep {m s : ℕ} (prog : DivProgram F I s)
    (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m) :
    Σ s' : ℕ, DivProgram F I s' × (Fin s → Fin s') × (Fin m → Option (Fin s')) :=
  let r1 := addToOpt prog (w' a) wk
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else (w' j).map r1.2.2.1
  let r2 := addToOpt r1.2.1 (w1 b) (r1.2.2.1 wk)
  let w2 : Fin m → Option (Fin r2.1) := fun j =>
    if j = b then r2.2.2.2 else (w1 j).map r2.2.2.1
  ⟨r2.1, r2.2.1, r2.2.2.1 ∘ r1.2.2.1, w2⟩

noncomputable def revSubStep {m s : ℕ} (prog : DivProgram F I s) (zeroReg : Fin s)
    (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m) :
    Σ s' : ℕ, DivProgram F I s' × (Fin s → Fin s') × (Fin m → Option (Fin s')) :=
  let r1 := addToOpt prog (w' a) wk
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else (w' j).map r1.2.2.1
  let r2 := subFromOpt r1.2.1 (r1.2.2.1 zeroReg) (w1 b) (r1.2.2.1 wk)
  let w2 : Fin m → Option (Fin r2.1) := fun j =>
    if j = b then r2.2.2.2 else (w1 j).map r2.2.2.1
  ⟨r2.1, r2.2.1, r2.2.2.1 ∘ r1.2.2.1, w2⟩

noncomputable def revMulStep {m s : ℕ} (prog : DivProgram F I s) (emb' : Fin m → Fin s)
    (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m) :
    Σ s' : ℕ, DivProgram F I s' × (Fin s → Fin s') × (Fin m → Option (Fin s')) :=
  let p1 := prog.snoc (.mul wk (emb' a))
  let sh1 : Fin s → Fin (s + 1) := Fin.castSucc
  let m1 : Fin (s + 1) := Fin.last s
  let p2 := p1.snoc (.mul (sh1 wk) (sh1 (emb' b)))
  let sh2 : Fin (s + 1) → Fin (s + 2) := Fin.castSucc
  let m2 : Fin (s + 2) := Fin.last (s + 1)
  let sh12 : Fin s → Fin (s + 2) := sh2 ∘ sh1
  let r1 := addToOpt p2 ((w' a).map sh12) m2
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else ((w' j).map sh12).map r1.2.2.1
  let r2 := addToOpt r1.2.1 (w1 b) (r1.2.2.1 (sh2 m1))
  let w2 : Fin m → Option (Fin r2.1) := fun j =>
    if j = b then r2.2.2.2 else (w1 j).map r2.2.2.1
  ⟨r2.1, r2.2.1, r2.2.2.1 ∘ r1.2.2.1 ∘ sh12, w2⟩

noncomputable def revDivStep {m s : ℕ} (prog : DivProgram F I s) (zeroReg : Fin s)
    (emb' : Fin m → Fin s) (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m) :
    Σ s' : ℕ, DivProgram F I s' × (Fin s → Fin s') × (Fin m → Option (Fin s')) :=
  let p1 := prog.snoc (.div wk (emb' b))
  let sh1 : Fin s → Fin (s + 1) := Fin.castSucc
  let d1 : Fin (s + 1) := Fin.last s
  let p2 := p1.snoc (.mul d1 (sh1 (emb' a)))
  let sh2 : Fin (s + 1) → Fin (s + 2) := Fin.castSucc
  let m1 : Fin (s + 2) := Fin.last (s + 1)
  let p3 := p2.snoc (.div m1 (sh2 (sh1 (emb' b))))
  let sh3 : Fin (s + 2) → Fin (s + 3) := Fin.castSucc
  let d2 : Fin (s + 3) := Fin.last (s + 2)
  let sh13 : Fin s → Fin (s + 3) := sh3 ∘ sh2 ∘ sh1
  let r1 := addToOpt p3 ((w' a).map sh13) (sh3 (sh2 d1))
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else ((w' j).map sh13).map r1.2.2.1
  let r2 := subFromOpt r1.2.1 (r1.2.2.1 (sh13 zeroReg)) (w1 b) (r1.2.2.1 d2)
  let w2 : Fin m → Option (Fin r2.1) := fun j =>
    if j = b then r2.2.2.2 else (w1 j).map r2.2.2.1
  ⟨r2.1, r2.2.1, r2.2.2.1 ∘ r1.2.2.1 ∘ sh13, w2⟩

/-- Reverse-mode sweep over `q : DivProgram F I k`. -/
noncomputable def baurStrassenRev :
    {k : ℕ} → DivProgram F I k →
      {s : ℕ} → DivProgram F I s → Fin s → (Fin k → Fin s) →
        (Fin k → Option (Fin s)) → (I → Option (Fin s)) → RevOut F I s
  | 0, .nil, s, prog, _, _, _, g =>
    { registers := s
      program := prog
      lift := id
      grad := g }
  | m + 1, .snoc q gate, s, prog, zeroReg, emb, w, g =>
    let emb' : Fin m → Fin s := fun j => emb j.castSucc
    let w' : Fin m → Option (Fin s) := fun j => w j.castSucc
    match w (Fin.last m) with
    | none => baurStrassenRev q prog zeroReg emb' w' g
    | some wk =>
      match gate with
      | .constant _ => baurStrassenRev q prog zeroReg emb' w' g
      | .input i0 => baurStrassenRev q prog zeroReg emb' w' (Function.update g i0 (some wk))
      | .add a b =>
        let st := revAddStep prog w' wk a b
        let rev := baurStrassenRev q st.2.1 (st.2.2.1 zeroReg) (st.2.2.1 ∘ emb') st.2.2.2
          (fun i => (g i).map st.2.2.1)
        { registers := rev.registers, program := rev.program,
          lift := rev.lift ∘ st.2.2.1, grad := rev.grad }
      | .sub a b =>
        let st := revSubStep prog zeroReg w' wk a b
        let rev := baurStrassenRev q st.2.1 (st.2.2.1 zeroReg) (st.2.2.1 ∘ emb') st.2.2.2
          (fun i => (g i).map st.2.2.1)
        { registers := rev.registers, program := rev.program,
          lift := rev.lift ∘ st.2.2.1, grad := rev.grad }
      | .mul a b =>
        let st := revMulStep prog emb' w' wk a b
        let rev := baurStrassenRev q st.2.1 (st.2.2.1 zeroReg) (st.2.2.1 ∘ emb') st.2.2.2
          (fun i => (g i).map st.2.2.1)
        { registers := rev.registers, program := rev.program,
          lift := rev.lift ∘ st.2.2.1, grad := rev.grad }
      | .div a b =>
        let st := revDivStep prog zeroReg emb' w' wk a b
        let rev := baurStrassenRev q st.2.1 (st.2.2.1 zeroReg) (st.2.2.1 ∘ emb') st.2.2.2
          (fun i => (g i).map st.2.2.1)
        { registers := rev.registers, program := rev.program,
          lift := rev.lift ∘ st.2.2.1, grad := rev.grad }

omit [DecidableEq I] in
private lemma evalOpt_map {s s' : ℕ} (prog : DivProgram F I s) (prog' : DivProgram F I s')
    (f : Fin s → Fin s') (hf : ∀ v, prog'.genericVal (f v) = prog.genericVal v)
    (o : Option (Fin s)) :
    evalOpt prog' (o.map f) = evalOpt prog o := by
  cases o with
  | none => rfl
  | some v => exact hf v

omit [DecidableEq I] in
private lemma revAddStep_spec {m s : ℕ} (prog : DivProgram F I s) (hp : prog.NoDivZero)
    (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m) :
    let st := revAddStep prog w' wk a b
    st.2.1.NoDivZero ∧
    st.2.1.cost ≤ prog.cost + 2 ∧
    st.2.1.mulDivCost = prog.mulDivCost ∧
    (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
    (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
      evalOpt prog (w' j) + (if j = a then prog.genericVal wk else 0) +
        if j = b then prog.genericVal wk else 0) := by
  dsimp only [revAddStep]
  set r1 := addToOpt prog (w' a) wk
  have hr1 := addToOpt_spec prog hp (w' a) wk
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else (w' j).map r1.2.2.1
  set r2 := addToOpt r1.2.1 (w1 b) (r1.2.2.1 wk)
  have hr2 := addToOpt_spec r1.2.1 hr1.1 (w1 b) (r1.2.2.1 wk)
  refine ⟨hr2.1, ?_, ?_, fun v => ?_, fun j => ?_⟩
  · exact hr2.2.1.trans (Nat.add_le_add_right hr1.2.1 1)
  · rw [hr2.2.2.1, hr1.2.2.1]
  · rw [Function.comp_apply, hr2.2.2.2.1, hr1.2.2.2.1]
  · have hw1_eval : ∀ k : Fin m, evalOpt r1.2.1 (w1 k) =
        evalOpt prog (w' k) + if k = a then prog.genericVal wk else 0 := fun k => by
      by_cases hka : k = a
      · subst hka; simp only [w1, ↓reduceIte]; exact hr1.2.2.2.2
      · simp only [w1, hka, ↓reduceIte, add_zero]
        exact evalOpt_map prog r1.2.1 r1.2.2.1 hr1.2.2.2.1 (w' k)
    by_cases hjb : j = b
    · subst hjb; simp only [↓reduceIte]; rw [hr2.2.2.2.2, hw1_eval, hr1.2.2.2.1]
    · simp only [hjb, ↓reduceIte, add_zero]
      rw [evalOpt_map r1.2.1 r2.2.1 r2.2.2.1 hr2.2.2.2.1 (w1 j), hw1_eval]

omit [DecidableEq I] in
private lemma revSubStep_spec {m s : ℕ} (prog : DivProgram F I s) (hp : prog.NoDivZero)
    (zeroReg : Fin s) (hz : prog.genericVal zeroReg = 0)
    (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m) :
    let st := revSubStep prog zeroReg w' wk a b
    st.2.1.NoDivZero ∧
    st.2.1.cost ≤ prog.cost + 2 ∧
    st.2.1.mulDivCost = prog.mulDivCost ∧
    (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
    (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
      evalOpt prog (w' j) + (if j = a then prog.genericVal wk else 0) -
        if j = b then prog.genericVal wk else 0) := by
  dsimp only [revSubStep]
  set r1 := addToOpt prog (w' a) wk
  have hr1 := addToOpt_spec prog hp (w' a) wk
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else (w' j).map r1.2.2.1
  set r2 := subFromOpt r1.2.1 (r1.2.2.1 zeroReg) (w1 b) (r1.2.2.1 wk)
  have hr2 := subFromOpt_spec r1.2.1 hr1.1 (r1.2.2.1 zeroReg)
    (by rw [hr1.2.2.2.1, hz]) (w1 b) (r1.2.2.1 wk)
  refine ⟨hr2.1, ?_, ?_, fun v => ?_, fun j => ?_⟩
  · exact hr2.2.1.trans (Nat.add_le_add_right hr1.2.1 1)
  · rw [hr2.2.2.1, hr1.2.2.1]
  · rw [Function.comp_apply, hr2.2.2.2.1, hr1.2.2.2.1]
  · have hw1_eval : ∀ k : Fin m, evalOpt r1.2.1 (w1 k) =
        evalOpt prog (w' k) + if k = a then prog.genericVal wk else 0 := fun k => by
      by_cases hka : k = a
      · subst hka; simp only [w1, ↓reduceIte]; exact hr1.2.2.2.2
      · simp only [w1, hka, ↓reduceIte, add_zero]
        exact evalOpt_map prog r1.2.1 r1.2.2.1 hr1.2.2.2.1 (w' k)
    by_cases hjb : j = b
    · subst hjb; simp only [↓reduceIte]; rw [hr2.2.2.2.2, hw1_eval, hr1.2.2.2.1]
    · simp only [hjb, ↓reduceIte, sub_zero]
      rw [evalOpt_map r1.2.1 r2.2.1 r2.2.2.1 hr2.2.2.2.1 (w1 j), hw1_eval]

omit [DecidableEq I] in
private lemma revMulStep_spec {m s : ℕ} (prog : DivProgram F I s) (hp : prog.NoDivZero)
    (emb' : Fin m → Fin s) (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m) :
    let st := revMulStep prog emb' w' wk a b
    st.2.1.NoDivZero ∧
    st.2.1.cost ≤ prog.cost + 4 ∧
    st.2.1.mulDivCost = prog.mulDivCost + 2 ∧
    (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
    (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
      evalOpt prog (w' j) +
        (if j = a then prog.genericVal wk * prog.genericVal (emb' b) else 0) +
        if j = b then prog.genericVal wk * prog.genericVal (emb' a) else 0) := by
  dsimp only [revMulStep]
  set p1 := prog.snoc (.mul wk (emb' a))
  let sh1 : Fin s → Fin (s + 1) := Fin.castSucc
  let m1 : Fin (s + 1) := Fin.last s
  set p2 := p1.snoc (.mul (sh1 wk) (sh1 (emb' b)))
  let sh2 : Fin (s + 1) → Fin (s + 2) := Fin.castSucc
  let m2 : Fin (s + 2) := Fin.last (s + 1)
  let sh12 : Fin s → Fin (s + 2) := sh2 ∘ sh1
  have hp1_ndz : p1.NoDivZero := ⟨hp, trivial⟩
  have hp2_ndz : p2.NoDivZero := ⟨hp1_ndz, trivial⟩
  have hp2_old : ∀ v : Fin s, p2.genericVal (sh12 v) = prog.genericVal v := fun v => by
    simp [p2, p1, sh12, sh2, sh1, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
  have hm1_val : p2.genericVal (sh2 m1) = prog.genericVal wk * prog.genericVal (emb' a) := by
    simp [p2, p1, sh2, m1, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
      Fin.lastCases_castSucc, Fin.lastCases_last]
  have hm2_val : p2.genericVal m2 = prog.genericVal wk * prog.genericVal (emb' b) := by
    simp [p2, p1, m2, sh1, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
      Fin.lastCases_last, Fin.lastCases_castSucc]
  set r1 := addToOpt p2 ((w' a).map sh12) m2
  have hr1 := addToOpt_spec p2 hp2_ndz ((w' a).map sh12) m2
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else ((w' j).map sh12).map r1.2.2.1
  set r2 := addToOpt r1.2.1 (w1 b) (r1.2.2.1 (sh2 m1))
  have hr2 := addToOpt_spec r1.2.1 hr1.1 (w1 b) (r1.2.2.1 (sh2 m1))
  refine ⟨hr2.1, ?_, ?_, fun v => ?_, fun j => ?_⟩
  · have hpc : p2.cost + 2 = prog.cost + 4 := by
      simp [p2, p1, DivProgram.cost, DivGate.cost]
    calc (addToOpt r1.2.1 (w1 b) (r1.2.2.1 (sh2 m1))).2.1.cost
      _ ≤ r1.2.1.cost + 1 := hr2.2.1
      _ ≤ (p2.cost + 1) + 1 := Nat.add_le_add_right hr1.2.1 1
      _ = prog.cost + 4 := by omega
  · rw [hr2.2.2.1, hr1.2.2.1]
    simp [p2, p1, DivProgram.mulDivCost, DivGate.mulDivCost]
  · rw [Function.comp_apply, Function.comp_apply, hr2.2.2.2.1, hr1.2.2.2.1, hp2_old]
  · have hw1_eval : ∀ k : Fin m, evalOpt r1.2.1 (w1 k) =
        evalOpt prog (w' k) +
          if k = a then prog.genericVal wk * prog.genericVal (emb' b) else 0 := fun k => by
      by_cases hka : k = a
      · subst hka; simp only [w1, ↓reduceIte]
        rw [hr1.2.2.2.2, evalOpt_map prog p2 sh12 hp2_old, hm2_val]
      · simp only [w1, hka, ↓reduceIte, add_zero]
        rw [evalOpt_map p2 r1.2.1 r1.2.2.1 hr1.2.2.2.1, evalOpt_map prog p2 sh12 hp2_old]
    by_cases hjb : j = b
    · subst hjb; simp only [↓reduceIte]
      rw [hr2.2.2.2.2, hw1_eval, hr1.2.2.2.1, hm1_val]
    · simp only [hjb, ↓reduceIte, add_zero]
      rw [evalOpt_map r1.2.1 r2.2.1 r2.2.2.1 hr2.2.2.2.1 (w1 j), hw1_eval]

omit [DecidableEq I] in
private lemma revDivStep_spec {m s : ℕ} (prog : DivProgram F I s) (hp : prog.NoDivZero)
    (zeroReg : Fin s) (hz : prog.genericVal zeroReg = 0)
    (emb' : Fin m → Fin s) (w' : Fin m → Option (Fin s)) (wk : Fin s) (a b : Fin m)
    (hb0 : prog.genericVal (emb' b) ≠ 0) :
    let st := revDivStep prog zeroReg emb' w' wk a b
    st.2.1.NoDivZero ∧
    st.2.1.cost ≤ prog.cost + 5 ∧
    st.2.1.mulDivCost = prog.mulDivCost + 3 ∧
    (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
    (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
      evalOpt prog (w' j) +
        (if j = a then prog.genericVal wk / prog.genericVal (emb' b) else 0) -
        if j = b then
          prog.genericVal wk * prog.genericVal (emb' a) /
            (prog.genericVal (emb' b) * prog.genericVal (emb' b))
        else 0) := by
  dsimp only [revDivStep]
  set p1 := prog.snoc (.div wk (emb' b))
  let sh1 : Fin s → Fin (s + 1) := Fin.castSucc
  let d1 : Fin (s + 1) := Fin.last s
  set p2 := p1.snoc (.mul d1 (sh1 (emb' a)))
  let sh2 : Fin (s + 1) → Fin (s + 2) := Fin.castSucc
  let m1 : Fin (s + 2) := Fin.last (s + 1)
  set p3 := p2.snoc (.div m1 (sh2 (sh1 (emb' b))))
  let sh3 : Fin (s + 2) → Fin (s + 3) := Fin.castSucc
  let d2 : Fin (s + 3) := Fin.last (s + 2)
  let sh13 : Fin s → Fin (s + 3) := sh3 ∘ sh2 ∘ sh1
  have hp1_ndz : p1.NoDivZero := ⟨hp, hb0⟩
  have hp2_ndz : p2.NoDivZero := ⟨hp1_ndz, trivial⟩
  have hp3_ndz : p3.NoDivZero := ⟨hp2_ndz, by
    simpa [p2, p1, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc, sh2, sh1]
      using hb0⟩
  have hp3_old : ∀ v : Fin s, p3.genericVal (sh13 v) = prog.genericVal v := fun v => by
    simp [p3, p2, p1, sh13, sh3, sh2, sh1, DivProgram.genericVal, DivProgram.eval,
      Fin.lastCases_castSucc]
  have hd1_val : p3.genericVal (sh3 (sh2 d1)) = prog.genericVal wk / prog.genericVal (emb' b) := by
    simp [p3, p2, p1, sh3, sh2, d1, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
      Fin.lastCases_castSucc, Fin.lastCases_last]
  have hd2_val : p3.genericVal d2 =
      prog.genericVal wk * prog.genericVal (emb' a) /
        (prog.genericVal (emb' b) * prog.genericVal (emb' b)) := by
    simp only [p3, p2, p1, d2, m1, d1, sh2, sh1, DivProgram.genericVal, DivProgram.eval,
      Fin.lastCases_last, Fin.lastCases_castSucc, DivProgram.evalGate]
    field_simp
  set r1 := addToOpt p3 ((w' a).map sh13) (sh3 (sh2 d1))
  have hr1 := addToOpt_spec p3 hp3_ndz ((w' a).map sh13) (sh3 (sh2 d1))
  let w1 : Fin m → Option (Fin r1.1) := fun j =>
    if j = a then r1.2.2.2 else ((w' j).map sh13).map r1.2.2.1
  set r2 := subFromOpt r1.2.1 (r1.2.2.1 (sh13 zeroReg)) (w1 b) (r1.2.2.1 d2)
  have hr2 := subFromOpt_spec r1.2.1 hr1.1 (r1.2.2.1 (sh13 zeroReg))
    (by rw [hr1.2.2.2.1, hp3_old, hz]) (w1 b) (r1.2.2.1 d2)
  refine ⟨hr2.1, ?_, ?_, fun v => ?_, fun j => ?_⟩
  · have hpc : p3.cost + 2 = prog.cost + 5 := by
      simp [p3, p2, p1, DivProgram.cost, DivGate.cost]
    calc (subFromOpt r1.2.1 (r1.2.2.1 (sh13 zeroReg)) (w1 b) (r1.2.2.1 d2)).2.1.cost
      _ ≤ r1.2.1.cost + 1 := hr2.2.1
      _ ≤ (p3.cost + 1) + 1 := Nat.add_le_add_right hr1.2.1 1
      _ = prog.cost + 5 := by omega
  · rw [hr2.2.2.1, hr1.2.2.1]
    simp [p3, p2, p1, DivProgram.mulDivCost, DivGate.mulDivCost]
  · rw [Function.comp_apply, Function.comp_apply, hr2.2.2.2.1, hr1.2.2.2.1, hp3_old]
  · have hw1_eval : ∀ k : Fin m, evalOpt r1.2.1 (w1 k) =
        evalOpt prog (w' k) +
          if k = a then prog.genericVal wk / prog.genericVal (emb' b) else 0 := fun k => by
      by_cases hka : k = a
      · subst hka; simp only [w1, ↓reduceIte]
        rw [hr1.2.2.2.2, evalOpt_map prog p3 sh13 hp3_old, hd1_val]
      · simp only [w1, hka, ↓reduceIte, add_zero]
        rw [evalOpt_map p3 r1.2.1 r1.2.2.1 hr1.2.2.2.1, evalOpt_map prog p3 sh13 hp3_old]
    by_cases hjb : j = b
    · subst hjb; simp only [↓reduceIte]
      rw [hr2.2.2.2.2, hw1_eval, hr1.2.2.2.1, hd2_val]
    · simp only [hjb, ↓reduceIte, sub_zero]
      rw [evalOpt_map r1.2.1 r2.2.1 r2.2.2.1 hr2.2.2.2.1 (w1 j), hw1_eval]

private lemma baurStrassenRev_spec :
    {k : ℕ} → (q : DivProgram F I k) →
      q.NoDivZero → AtMostOneInput q →
      {s : ℕ} → (prog : DivProgram F I s) → prog.NoDivZero →
      (zeroReg : Fin s) → prog.genericVal zeroReg = 0 →
      (emb : Fin k → Fin s) → (∀ j : Fin k, prog.genericVal (emb j) = q.genericVal j) →
      (w : Fin k → Option (Fin s)) →
      (g : I → Option (Fin s)) → (∀ i, (g i).isSome → ¬ hasInput q i) →
      let out := baurStrassenRev q prog zeroReg emb w g
      out.program.NoDivZero ∧
      out.program.cost ≤ prog.cost + 5 * q.cost ∧
      out.program.mulDivCost ≤ prog.mulDivCost + 3 * q.mulDivCost ∧
      (∀ v : Fin s, out.program.genericVal (out.lift v) = prog.genericVal v) ∧
      ∀ i : I, evalOpt out.program (out.grad i) =
        evalOpt prog (g i) + ∑ j : Fin k, evalOpt prog (w j) * fracPDeriv i (q.genericVal j)
  | 0, .nil, _, _, s, prog, hp, _, _, _, _, _, g, _ => by
    dsimp only [baurStrassenRev]
    refine ⟨hp, ?_, ?_, fun _ => rfl, ?_⟩
    · simp [DivProgram.cost]
    · simp [DivProgram.mulDivCost]
    · intro i; simp [Finset.univ_eq_empty]
  | m + 1, .snoc q gate, hq, huniq, s, prog, hp, zeroReg, hz, emb, hemb, w, g, hg => by
    have hq0 : q.NoDivZero := hq.1
    have huniq0 : AtMostOneInput q := huniq.1
    have hemb' : ∀ j : Fin m, prog.genericVal (emb j.castSucc) = q.genericVal j := fun j => by
      rw [hemb j.castSucc]
      simp [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
    have hsum_split : ∀ (g0 : DivGate F I (Fin m)) (i : I),
        (∑ j : Fin (m + 1), evalOpt prog (w j) * fracPDeriv i ((q.snoc g0).genericVal j)) =
        (∑ j : Fin m, evalOpt prog (w j.castSucc) * fracPDeriv i (q.genericVal j)) +
          evalOpt prog (w (Fin.last m)) * fracPDeriv i ((q.snoc g0).genericVal (Fin.last m)) := by
      intro g0 i
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
    have hg0 : ∀ i, (g i).isSome → ¬ hasInput q i := fun i hi hhas =>
      hg i hi (Or.inl hhas)
    cases hw_last : w (Fin.last m) with
    | none =>
      have hrec : baurStrassenRev (q.snoc gate) prog zeroReg emb w g =
          baurStrassenRev q prog zeroReg (fun j => emb j.castSucc) (fun j => w j.castSucc) g := by
        simp [baurStrassenRev, hw_last]
      have ih := baurStrassenRev_spec q hq0 huniq0 prog hp zeroReg hz
        (fun j => emb j.castSucc) hemb' (fun j => w j.castSucc) g hg0
      rw [hrec]
      refine ⟨ih.1, ?_, ?_, ih.2.2.2.1, fun i => ?_⟩
      · have := ih.2.1; simp only [DivProgram.cost]; omega
      · have := ih.2.2.1; simp only [DivProgram.mulDivCost]; omega
      · rw [ih.2.2.2.2 i, hsum_split gate i, hw_last]
        simp [evalOpt]
    | some wk =>
      cases hgate : gate with
      | constant c =>
        have hrec : baurStrassenRev (q.snoc (.constant c)) prog zeroReg emb w g =
            baurStrassenRev q prog zeroReg (fun j => emb j.castSucc) (fun j => w j.castSucc) g := by
          simp [baurStrassenRev, hw_last]
        have ih := baurStrassenRev_spec q hq0 huniq0 prog hp zeroReg hz
          (fun j => emb j.castSucc) hemb' (fun j => w j.castSucc) g hg0
        rw [hrec]
        refine ⟨ih.1, ?_, ?_, ih.2.2.2.1, fun i => ?_⟩
        · have := ih.2.1; simp only [DivProgram.cost]; omega
        · have := ih.2.2.1; simp only [DivProgram.mulDivCost]; omega
        · rw [ih.2.2.2.2 i, hsum_split (.constant c) i]
          have hd0 : fracPDeriv i ((q.snoc (.constant c)).genericVal (Fin.last m)) = 0 := by
            simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_last,
              DivProgram.evalGate]
            exact fracPDeriv_genericScalar i c
          rw [hd0, mul_zero, add_zero]
      | input i0 =>
        have hrec : baurStrassenRev (q.snoc (.input i0)) prog zeroReg emb w g =
            baurStrassenRev q prog zeroReg (fun j => emb j.castSucc) (fun j => w j.castSucc)
              (Function.update g i0 (some wk)) := by
          simp [baurStrassenRev, hw_last]
        have hg_i0_none : g i0 = none := by
          by_contra hne
          exact hg i0 (Option.isSome_iff_ne_none.mpr hne) (Or.inr (by rw [hgate]))
        have hg' : ∀ i, (Function.update g i0 (some wk) i).isSome → ¬ hasInput q i := by
          intro i hi
          by_cases hii0 : i = i0
          · subst hii0; exact huniq.2 i hgate
          · rw [Function.update_of_ne hii0] at hi; exact hg0 i hi
        have ih := baurStrassenRev_spec q hq0 huniq0 prog hp zeroReg hz
          (fun j => emb j.castSucc) hemb' (fun j => w j.castSucc)
          (Function.update g i0 (some wk)) hg'
        rw [hrec]
        refine ⟨ih.1, ?_, ?_, ih.2.2.2.1, fun i => ?_⟩
        · have := ih.2.1; simp only [DivProgram.cost]; omega
        · have := ih.2.2.1; simp only [DivProgram.mulDivCost]; omega
        · rw [ih.2.2.2.2 i, hsum_split (.input i0) i, hw_last]
          have hd_eq : fracPDeriv i ((q.snoc (.input i0)).genericVal (Fin.last m)) =
              if i = i0 then 1 else 0 := by
            simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_last,
              DivProgram.evalGate]
            exact fracPDeriv_genericInput i i0
          rw [hd_eq]
          by_cases hii0 : i = i0
          · subst hii0
            simp only [Function.update_self, ↓reduceIte, mul_one, evalOpt, hg_i0_none]
            ring
          · simp only [hii0, ↓reduceIte, mul_zero, add_zero, Function.update_of_ne hii0]
      | add a b =>
        set st := revAddStep prog (fun j => w j.castSucc) wk a b
        have hst : st.2.1.NoDivZero ∧ st.2.1.cost ≤ prog.cost + 2 ∧
            st.2.1.mulDivCost = prog.mulDivCost ∧
            (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
            (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
              evalOpt prog (w j.castSucc) + (if j = a then prog.genericVal wk else 0) +
                if j = b then prog.genericVal wk else 0) :=
          revAddStep_spec prog hp (fun j => w j.castSucc) wk a b
        have hemb2 : ∀ j : Fin m, st.2.1.genericVal ((st.2.2.1 ∘ fun j => emb j.castSucc) j) =
            q.genericVal j := fun j => by rw [Function.comp_apply, hst.2.2.2.1, hemb']
        have hg2 : ∀ i, ((g i).map st.2.2.1).isSome → ¬ hasInput q i := fun i hi =>
          hg0 i (by cases hgi : g i <;> simp [hgi] at hi ⊢)
        have ih := baurStrassenRev_spec q hq0 huniq0 st.2.1 hst.1 (st.2.2.1 zeroReg)
          (by rw [hst.2.2.2.1, hz]) (st.2.2.1 ∘ fun j => emb j.castSucc) hemb2 st.2.2.2
          (fun i => (g i).map st.2.2.1) hg2
        have hrec : baurStrassenRev (q.snoc (.add a b)) prog zeroReg emb w g =
            { registers := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).registers
              program := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).program
              lift := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).lift ∘ st.2.2.1
              grad := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).grad } := by
          simp [baurStrassenRev, hw_last, st]
        rw [hrec]
        dsimp only
        refine ⟨ih.1, ?_, ?_, fun v => ?_, fun i => ?_⟩
        · have h1 := ih.2.1; have h2 := hst.2.1
          simp only [DivProgram.cost, DivGate.cost]; omega
        · have h1 := ih.2.2.1; have h2 := hst.2.2.1
          simp only [DivProgram.mulDivCost, DivGate.mulDivCost]; omega
        · rw [Function.comp_apply, ih.2.2.2.1, hst.2.2.2.1]
        · rw [ih.2.2.2.2 i, hsum_split (.add a b) i, hw_last]
          have hg_eq := evalOpt_map prog st.2.1 st.2.2.1 hst.2.2.2.1 (g i)
          have hsum_w2 : (∑ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) * fracPDeriv i (q.genericVal j)) =
              (∑ j : Fin m, evalOpt prog (w j.castSucc) * fracPDeriv i (q.genericVal j)) +
                prog.genericVal wk * (fracPDeriv i (q.genericVal a) + fracPDeriv i (q.genericVal b)) := by
            simp_rw [hst.2.2.2.2, add_mul, Finset.sum_add_distrib]
            have ha_sum : (∑ j : Fin m, (if j = a then prog.genericVal wk else 0) *
                  fracPDeriv i (q.genericVal j)) =
                prog.genericVal wk * fracPDeriv i (q.genericVal a) := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            have hb_sum : (∑ j : Fin m, (if j = b then prog.genericVal wk else 0) *
                  fracPDeriv i (q.genericVal j)) =
                prog.genericVal wk * fracPDeriv i (q.genericVal b) := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            rw [ha_sum, hb_sum]; ring
          have hgate_d : fracPDeriv i ((q.snoc (.add a b)).genericVal (Fin.last m)) =
              fracPDeriv i (q.genericVal a) + fracPDeriv i (q.genericVal b) := by
            simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_last, DivProgram.evalGate]
            exact fracPDeriv_add i (q.genericVal a) (q.genericVal b)
          rw [hg_eq, hsum_w2, hgate_d]
          simp only [evalOpt]
      | sub a b =>
        set st := revSubStep prog zeroReg (fun j => w j.castSucc) wk a b
        have hst : st.2.1.NoDivZero ∧ st.2.1.cost ≤ prog.cost + 2 ∧
            st.2.1.mulDivCost = prog.mulDivCost ∧
            (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
            (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
              evalOpt prog (w j.castSucc) + (if j = a then prog.genericVal wk else 0) -
                if j = b then prog.genericVal wk else 0) :=
          revSubStep_spec prog hp zeroReg hz (fun j => w j.castSucc) wk a b
        have hemb2 : ∀ j : Fin m, st.2.1.genericVal ((st.2.2.1 ∘ fun j => emb j.castSucc) j) =
            q.genericVal j := fun j => by rw [Function.comp_apply, hst.2.2.2.1, hemb']
        have hg2 : ∀ i, ((g i).map st.2.2.1).isSome → ¬ hasInput q i := fun i hi =>
          hg0 i (by cases hgi : g i <;> simp [hgi] at hi ⊢)
        have ih := baurStrassenRev_spec q hq0 huniq0 st.2.1 hst.1 (st.2.2.1 zeroReg)
          (by rw [hst.2.2.2.1, hz]) (st.2.2.1 ∘ fun j => emb j.castSucc) hemb2 st.2.2.2
          (fun i => (g i).map st.2.2.1) hg2
        have hrec : baurStrassenRev (q.snoc (.sub a b)) prog zeroReg emb w g =
            { registers := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).registers
              program := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).program
              lift := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).lift ∘ st.2.2.1
              grad := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).grad } := by
          simp [baurStrassenRev, hw_last, st]
        rw [hrec]
        dsimp only
        refine ⟨ih.1, ?_, ?_, fun v => ?_, fun i => ?_⟩
        · have h1 := ih.2.1; have h2 := hst.2.1
          simp only [DivProgram.cost, DivGate.cost]; omega
        · have h1 := ih.2.2.1; have h2 := hst.2.2.1
          simp only [DivProgram.mulDivCost, DivGate.mulDivCost]; omega
        · rw [Function.comp_apply, ih.2.2.2.1, hst.2.2.2.1]
        · rw [ih.2.2.2.2 i, hsum_split (.sub a b) i, hw_last]
          have hg_eq := evalOpt_map prog st.2.1 st.2.2.1 hst.2.2.2.1 (g i)
          have hsum_w2 : (∑ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) * fracPDeriv i (q.genericVal j)) =
              (∑ j : Fin m, evalOpt prog (w j.castSucc) * fracPDeriv i (q.genericVal j)) +
                prog.genericVal wk * (fracPDeriv i (q.genericVal a) - fracPDeriv i (q.genericVal b)) := by
            simp_rw [hst.2.2.2.2, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have ha_sum : (∑ j : Fin m, (if j = a then prog.genericVal wk else 0) *
                  fracPDeriv i (q.genericVal j)) =
                prog.genericVal wk * fracPDeriv i (q.genericVal a) := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            have hb_sum : (∑ j : Fin m, (if j = b then prog.genericVal wk else 0) *
                  fracPDeriv i (q.genericVal j)) =
                prog.genericVal wk * fracPDeriv i (q.genericVal b) := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            rw [ha_sum, hb_sum]; ring
          have hgate_d : fracPDeriv i ((q.snoc (.sub a b)).genericVal (Fin.last m)) =
              fracPDeriv i (q.genericVal a) - fracPDeriv i (q.genericVal b) := by
            simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_last, DivProgram.evalGate]
            exact fracPDeriv_sub i (q.genericVal a) (q.genericVal b)
          rw [hg_eq, hsum_w2, hgate_d]
          simp only [evalOpt]
      | mul a b =>
        set st := revMulStep prog (fun j => emb j.castSucc) (fun j => w j.castSucc) wk a b
        have hst : st.2.1.NoDivZero ∧ st.2.1.cost ≤ prog.cost + 4 ∧
            st.2.1.mulDivCost = prog.mulDivCost + 2 ∧
            (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
            (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
              evalOpt prog (w j.castSucc) +
                (if j = a then prog.genericVal wk * prog.genericVal (emb b.castSucc) else 0) +
                if j = b then prog.genericVal wk * prog.genericVal (emb a.castSucc) else 0) :=
          revMulStep_spec prog hp (fun j => emb j.castSucc) (fun j => w j.castSucc) wk a b
        have hemb2 : ∀ j : Fin m, st.2.1.genericVal ((st.2.2.1 ∘ fun j => emb j.castSucc) j) =
            q.genericVal j := fun j => by rw [Function.comp_apply, hst.2.2.2.1, hemb']
        have hg2 : ∀ i, ((g i).map st.2.2.1).isSome → ¬ hasInput q i := fun i hi =>
          hg0 i (by cases hgi : g i <;> simp [hgi] at hi ⊢)
        have ih := baurStrassenRev_spec q hq0 huniq0 st.2.1 hst.1 (st.2.2.1 zeroReg)
          (by rw [hst.2.2.2.1, hz]) (st.2.2.1 ∘ fun j => emb j.castSucc) hemb2 st.2.2.2
          (fun i => (g i).map st.2.2.1) hg2
        have hrec : baurStrassenRev (q.snoc (.mul a b)) prog zeroReg emb w g =
            { registers := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).registers
              program := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).program
              lift := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).lift ∘ st.2.2.1
              grad := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).grad } := by
          simp [baurStrassenRev, hw_last, st]
        rw [hrec]
        dsimp only
        refine ⟨ih.1, ?_, ?_, fun v => ?_, fun i => ?_⟩
        · have h1 := ih.2.1; have h2 := hst.2.1
          simp only [DivProgram.cost, DivGate.cost]; omega
        · have h1 := ih.2.2.1; have h2 := hst.2.2.1
          simp only [DivProgram.mulDivCost, DivGate.mulDivCost]; omega
        · rw [Function.comp_apply, ih.2.2.2.1, hst.2.2.2.1]
        · rw [ih.2.2.2.2 i, hsum_split (.mul a b) i, hw_last]
          have hg_eq := evalOpt_map prog st.2.1 st.2.2.1 hst.2.2.2.1 (g i)
          have hsum_w2 : (∑ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) * fracPDeriv i (q.genericVal j)) =
              (∑ j : Fin m, evalOpt prog (w j.castSucc) * fracPDeriv i (q.genericVal j)) +
                prog.genericVal wk * (fracPDeriv i (q.genericVal a) * q.genericVal b +
                  q.genericVal a * fracPDeriv i (q.genericVal b)) := by
            simp_rw [hst.2.2.2.2, add_mul, Finset.sum_add_distrib, hemb' a, hemb' b]
            have ha_sum : (∑ j : Fin m, (if j = a then prog.genericVal wk * q.genericVal b else 0) *
                  fracPDeriv i (q.genericVal j)) =
                prog.genericVal wk * q.genericVal b * fracPDeriv i (q.genericVal a) := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            have hb_sum : (∑ j : Fin m, (if j = b then prog.genericVal wk * q.genericVal a else 0) *
                  fracPDeriv i (q.genericVal j)) =
                prog.genericVal wk * q.genericVal a * fracPDeriv i (q.genericVal b) := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            rw [ha_sum, hb_sum]; ring
          have hgate_d : fracPDeriv i ((q.snoc (.mul a b)).genericVal (Fin.last m)) =
              fracPDeriv i (q.genericVal a) * q.genericVal b +
                q.genericVal a * fracPDeriv i (q.genericVal b) := by
            simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_last, DivProgram.evalGate]
            exact fracPDeriv_mul i (q.genericVal a) (q.genericVal b)
          rw [hg_eq, hsum_w2, hgate_d]
          simp only [evalOpt]
      | div a b =>
        have hqb0 : q.genericVal b ≠ 0 := by
          have := hq.2; subst hgate; exact this
        set st := revDivStep prog zeroReg (fun j => emb j.castSucc) (fun j => w j.castSucc) wk a b
        have hst : st.2.1.NoDivZero ∧ st.2.1.cost ≤ prog.cost + 5 ∧
            st.2.1.mulDivCost = prog.mulDivCost + 3 ∧
            (∀ v : Fin s, st.2.1.genericVal (st.2.2.1 v) = prog.genericVal v) ∧
            (∀ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) =
              evalOpt prog (w j.castSucc) +
                (if j = a then prog.genericVal wk / prog.genericVal (emb b.castSucc) else 0) -
                if j = b then
                  prog.genericVal wk * prog.genericVal (emb a.castSucc) /
                    (prog.genericVal (emb b.castSucc) * prog.genericVal (emb b.castSucc))
                else 0) :=
          revDivStep_spec prog hp zeroReg hz (fun j => emb j.castSucc)
            (fun j => w j.castSucc) wk a b (by rw [hemb' b]; exact hqb0)
        have hemb2 : ∀ j : Fin m, st.2.1.genericVal ((st.2.2.1 ∘ fun j => emb j.castSucc) j) =
            q.genericVal j := fun j => by rw [Function.comp_apply, hst.2.2.2.1, hemb']
        have hg2 : ∀ i, ((g i).map st.2.2.1).isSome → ¬ hasInput q i := fun i hi =>
          hg0 i (by cases hgi : g i <;> simp [hgi] at hi ⊢)
        have ih := baurStrassenRev_spec q hq0 huniq0 st.2.1 hst.1 (st.2.2.1 zeroReg)
          (by rw [hst.2.2.2.1, hz]) (st.2.2.1 ∘ fun j => emb j.castSucc) hemb2 st.2.2.2
          (fun i => (g i).map st.2.2.1) hg2
        have hrec : baurStrassenRev (q.snoc (.div a b)) prog zeroReg emb w g =
            { registers := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).registers
              program := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).program
              lift := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).lift ∘ st.2.2.1
              grad := (baurStrassenRev q st.2.1 (st.2.2.1 zeroReg)
                (st.2.2.1 ∘ fun j => emb j.castSucc) st.2.2.2 fun i => (g i).map st.2.2.1).grad } := by
          simp [baurStrassenRev, hw_last, st]
        rw [hrec]
        dsimp only
        refine ⟨ih.1, ?_, ?_, fun v => ?_, fun i => ?_⟩
        · have h1 := ih.2.1; have h2 := hst.2.1
          simp only [DivProgram.cost, DivGate.cost]; omega
        · have h1 := ih.2.2.1; have h2 := hst.2.2.1
          simp only [DivProgram.mulDivCost, DivGate.mulDivCost]; omega
        · rw [Function.comp_apply, ih.2.2.2.1, hst.2.2.2.1]
        · rw [ih.2.2.2.2 i, hsum_split (.div a b) i, hw_last]
          have hg_eq := evalOpt_map prog st.2.1 st.2.2.1 hst.2.2.2.1 (g i)
          have hsum_w2 : (∑ j : Fin m, evalOpt st.2.1 (st.2.2.2 j) * fracPDeriv i (q.genericVal j)) =
              (∑ j : Fin m, evalOpt prog (w j.castSucc) * fracPDeriv i (q.genericVal j)) +
                prog.genericVal wk * ((fracPDeriv i (q.genericVal a) * q.genericVal b -
                  q.genericVal a * fracPDeriv i (q.genericVal b)) / (q.genericVal b * q.genericVal b)) := by
            simp_rw [hst.2.2.2.2, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              hemb' a, hemb' b]
            have ha_sum : (∑ j : Fin m, (if j = a then prog.genericVal wk / q.genericVal b else 0) *
                  fracPDeriv i (q.genericVal j)) =
                (prog.genericVal wk / q.genericVal b) * fracPDeriv i (q.genericVal a) := by
              rw [Finset.sum_eq_single a]
              · simp
              · intro j _ hj; simp [hj]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            have hb_sum : (∑ j : Fin m, (if j = b then
                    prog.genericVal wk * q.genericVal a / (q.genericVal b * q.genericVal b)
                    else 0) * fracPDeriv i (q.genericVal j)) =
                (prog.genericVal wk * q.genericVal a / (q.genericVal b * q.genericVal b)) *
                  fracPDeriv i (q.genericVal b) := by
              rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [hj]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            rw [ha_sum, hb_sum]
            field_simp; ring
          have hgate_d : fracPDeriv i ((q.snoc (.div a b)).genericVal (Fin.last m)) =
              (fracPDeriv i (q.genericVal a) * q.genericVal b -
                q.genericVal a * fracPDeriv i (q.genericVal b)) /
                (q.genericVal b * q.genericVal b) := by
            simp only [DivProgram.genericVal, DivProgram.eval, Fin.lastCases_last, DivProgram.evalGate]
            exact fracPDeriv_div i (q.genericVal a) (q.genericVal b) hqb0
          rw [hg_eq, hsum_w2, hgate_d]
          simp only [evalOpt]

/-- Output of the full Baur–Strassen (1983) gradient compiler, also retaining the value of
the original output register `valOut`. -/
structure BaurStrassenGradOut (F I : Type*) (r' : ℕ) where
  program : DivProgram F I r'
  valOut : Fin r'
  gradOut : I → Fin r'

/-- Baur–Strassen (1983) reverse-mode differentiation of `p` at output register `u₀`.
Computes BOTH `p.genericVal u₀` and all partial derivatives `∂(p.genericVal u₀)/∂X_i`
in total arithmetic cost `≤ 6 * p.cost` and mul/div cost `≤ 4 * p.mulDivCost`. -/
noncomputable def baurStrassenGrad {r : ℕ} (p : DivProgram F I r) (u₀ : Fin r) :
    Σ r' : ℕ, BaurStrassenGradOut F I r' :=
  let st := dedupInputs p
  let p0 := st.prog.snoc (.constant 0)
  let p1 := p0.snoc (.constant 1)
  let zeroReg : Fin (r + 2) := (Fin.last r).castSucc
  let oneReg : Fin (r + 2) := Fin.last (r + 1)
  let emb : Fin r → Fin (r + 2) := fun j => j.castSucc.castSucc
  let w : Fin r → Option (Fin (r + 2)) := fun j => if j = st.remap u₀ then some oneReg else none
  let out := baurStrassenRev st.prog p1 zeroReg emb w (fun _ => none)
  ⟨out.registers,
    { program := out.program
      valOut := out.lift (emb (st.remap u₀))
      gradOut := fun i => match out.grad i with
        | none => out.lift zeroReg
        | some v => v }⟩

theorem baurStrassenGrad_spec {r : ℕ} (p : DivProgram F I r) (hp : p.NoDivZero) (u₀ : Fin r) :
    let res := baurStrassenGrad p u₀
    res.2.program.NoDivZero ∧
    res.2.program.cost ≤ 6 * p.cost ∧
    res.2.program.mulDivCost ≤ 4 * p.mulDivCost ∧
    res.2.program.genericVal res.2.valOut = p.genericVal u₀ ∧
    ∀ i : I, res.2.program.genericVal (res.2.gradOut i) = fracPDeriv i (p.genericVal u₀) := by
  dsimp only [baurStrassenGrad]
  have hst := dedupInputs_spec p
  set st := dedupInputs p
  have hst_ndz := (hst.2.2.2.2.2 hp).1
  have hst_eval := (hst.2.2.2.2.2 hp).2
  set p0 := st.prog.snoc (.constant (0 : F))
  set p1 := p0.snoc (.constant (1 : F))
  have hp1_ndz : p1.NoDivZero := ⟨⟨hst_ndz, trivial⟩, trivial⟩
  let zeroReg : Fin (r + 2) := (Fin.last r).castSucc
  let oneReg : Fin (r + 2) := Fin.last (r + 1)
  have hzero : p1.genericVal zeroReg = 0 := by
    simp [p1, p0, zeroReg, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
      Fin.lastCases_castSucc, Fin.lastCases_last, genericScalar]
  have hone : p1.genericVal oneReg = 1 := by
    simp [p1, oneReg, DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate,
      Fin.lastCases_last, genericScalar]
  let emb : Fin r → Fin (r + 2) := fun j => j.castSucc.castSucc
  have hemb : ∀ j : Fin r, p1.genericVal (emb j) = st.prog.genericVal j := fun j => by
    simp [p1, p0, emb, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
  let w : Fin r → Option (Fin (r + 2)) := fun j => if j = st.remap u₀ then some oneReg else none
  have hrev := baurStrassenRev_spec st.prog hst_ndz hst.2.2.1 p1 hp1_ndz zeroReg hzero
    emb hemb w (fun _ => none) (fun _ h => by simp at h)
  refine ⟨hrev.1, hrev.2.1.trans ?_, hrev.2.2.1.trans ?_, ?_, fun i => ?_⟩
  · have hc : p1.cost = p.cost := by
      simp [p1, p0, DivProgram.cost, DivGate.cost, hst.1]
    rw [hc, hst.1]
    omega
  · have hc : p1.mulDivCost = p.mulDivCost := by
      simp [p1, p0, DivProgram.mulDivCost, DivGate.mulDivCost, hst.2.1]
    rw [hc, hst.2.1]
    omega
  · rw [hrev.2.2.2.1, hemb, hst_eval u₀]
  · have hi := hrev.2.2.2.2 i
    have hsum : (∑ j : Fin r, evalOpt p1 (w j) * fracPDeriv i (st.prog.genericVal j)) =
        fracPDeriv i (p.genericVal u₀) := by
      rw [Finset.sum_eq_single (st.remap u₀)]
      · simp [w, evalOpt, hone, hst_eval u₀]
      · intro j _ hj; simp [w, hj, evalOpt]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    rw [hsum] at hi
    change _ = evalOpt p1 none + fracPDeriv i (p.genericVal u₀) at hi
    simp only [evalOpt, zero_add] at hi
    cases hg : (baurStrassenRev st.prog p1 zeroReg emb w fun _ => none).grad i with
    | none =>
      have hlz : (baurStrassenRev st.prog p1 zeroReg emb w fun _ => none).program.genericVal
          ((baurStrassenRev st.prog p1 zeroReg emb w fun _ => none).lift zeroReg) = 0 := by
        rw [hrev.2.2.2.1, hzero]
      rw [hg] at hi
      dsimp only [zeroReg, oneReg, emb, w] at hlz hi
      change (0 : RatFunc F I) = fracPDeriv i (p.genericVal u₀) at hi
      rw [hlz, ← hi]
    | some v =>
      rw [hg] at hi
      exact hi

end ReverseModeCircuit

section DetDerivativeAndLowerBound

private lemma pderiv_prod_of_ne {F : Type*} [Field F] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    ∀ s : Finset (Fin n), (∀ r ∈ s, (σ r, r) ≠ (i, j)) →
      MvPolynomial.pderiv (i, j) (∏ r ∈ s, polyDetMatrix F n (σ r) r) = 0 := by
  intro s hs
  induction s using Finset.induction with
  | empty => simp [Derivation.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul]
    have ha_ne : (σ a, a) ≠ (i, j) := hs a (Finset.mem_insert_self a s)
    have hda : MvPolynomial.pderiv (i, j) (polyDetMatrix F n (σ a) a) = 0 := by
      dsimp only [polyDetMatrix, Matrix.of_apply]
      rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne ha_ne]
    have hds : MvPolynomial.pderiv (i, j) (∏ r ∈ s, polyDetMatrix F n (σ r) r) = 0 :=
      ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    rw [hda, hds]
    ring

private lemma polyDetMatrix_pderiv {F : Type*} [Field F] (n : ℕ) (i j : Fin n) :
    MvPolynomial.pderiv (i, j) (polyDetMatrix F n).det =
      (polyDetMatrix F n).adjugate j i := by
  rw [Matrix.det_apply, Matrix.adjugate_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  congr 1
  by_cases hσ : σ j = i
  · have hlhs : MvPolynomial.pderiv (i, j)
        (∏ r : Fin n, polyDetMatrix F n (σ r) r) =
        ∏ r ∈ Finset.univ.erase j, polyDetMatrix F n (σ r) r := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), MvPolynomial.pderiv_mul]
      have hfactor : MvPolynomial.pderiv (i, j) (polyDetMatrix F n (σ j) j) = 1 := by
        simp [polyDetMatrix, MvPolynomial.pderiv_X, hσ]
      have hrest : MvPolynomial.pderiv (i, j)
          (∏ r ∈ Finset.univ.erase j, polyDetMatrix F n (σ r) r) = 0 :=
        pderiv_prod_of_ne σ i j (Finset.univ.erase j) fun r hr hpair =>
          (Finset.mem_erase.mp hr).1 (congrArg Prod.snd hpair)
      rw [hfactor, hrest]
      ring
    have hrhs : (∏ r : Fin n, (polyDetMatrix F n).updateRow i (Pi.single j 1) (σ r) r) =
        ∏ r ∈ Finset.univ.erase j, polyDetMatrix F n (σ r) r := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj : (polyDetMatrix F n).updateRow i (Pi.single j 1) (σ j) j = 1 := by
        simp [hσ]
      rw [hj, one_mul]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hσr : σ r ≠ i := fun h => hrj (σ.injective (h.trans hσ.symm))
      simp [Matrix.updateRow_ne hσr]
    exact hlhs.trans hrhs.symm
  · have hlhs : MvPolynomial.pderiv (i, j) (∏ r : Fin n, polyDetMatrix F n (σ r) r) = 0 :=
      pderiv_prod_of_ne σ i j Finset.univ fun r _ hpair => by
        rcases eq_or_ne r j with rfl | hrj
        · exact hσ (congrArg Prod.fst hpair)
        · exact hrj (congrArg Prod.snd hpair)
    have hrhs : (∏ r : Fin n, (polyDetMatrix F n).updateRow i (Pi.single j 1) (σ r) r) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) ?_
      have hne : σ.symm i ≠ j := fun h => hσ (by simp [← h])
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne]
    exact hlhs.trans hrhs.symm

/-- Number of arithmetic gates (`.add`, `.sub`, `.mul`, `.div`) in a `DivProgram`, tracked as a
finset of register indices. -/
private def arithGateFinset {F I : Type*} :
    {r : ℕ} → DivProgram F I r → Finset (Fin r)
  | 0, .nil => ∅
  | r + 1, .snoc p g =>
    let prev := (arithGateFinset p).map Fin.castSuccEmb
    if g.cost = 1 then insert (Fin.last r) prev else prev

private lemma card_arithGateFinset_eq_cost {F I : Type*} :
    {r : ℕ} → (p : DivProgram F I r) → (arithGateFinset p).card = p.cost
  | 0, .nil => rfl
  | r + 1, .snoc p g => by
    have ih := card_arithGateFinset_eq_cost p
    have hnot : Fin.last r ∉ (arithGateFinset p).map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro u _ hu
      exact absurd (congrArg Fin.val hu) (Fin.val_castSucc u ▸ Nat.ne_of_lt u.isLt)
    simp only [arithGateFinset, DivProgram.cost]
    cases g <;> simp [DivGate.cost, Finset.card_insert_of_notMem hnot, ih]

private lemma not_mem_arithGateFinset_const_or_input {F I : Type*} [Field F] :
    {r : ℕ} → (p : DivProgram F I r) → (u : Fin r) →
      u ∉ arithGateFinset p →
        (∃ c : F, p.genericVal u = genericScalar c) ∨ (∃ a : I, p.genericVal u = genericInput a)
  | 0, .nil, u, _ => Fin.elim0 u
  | _ + 1, .snoc p g, u, hu => by
    revert hu
    refine Fin.lastCases (fun hu' => ?_) (fun j hj => ?_) u
    · cases g with
      | constant c => exact Or.inl ⟨c, by simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate]⟩
      | input a => exact Or.inr ⟨a, by simp [DivProgram.genericVal, DivProgram.eval, DivProgram.evalGate]⟩
      | add _ _ | sub _ _ | mul _ _ | div _ _ =>
        simp [arithGateFinset, DivGate.cost] at hu'
    · have hj_not : j ∉ arithGateFinset p := by
        intro hmem
        apply hj
        simp only [arithGateFinset]
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hmem, rfl⟩)
        · exact Finset.mem_map.mpr ⟨j, hmem, rfl⟩
      rcases not_mem_arithGateFinset_const_or_input p j hj_not with ⟨c, hc⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨c, by simpa [DivProgram.genericVal, DivProgram.eval] using hc⟩
      · exact Or.inr ⟨a, by simpa [DivProgram.genericVal, DivProgram.eval] using ha⟩

private lemma polyDetMatrix_det_ne_zero (F : Type*) [Field F] (N : ℕ) :
    (polyDetMatrix F N).det ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun p : SquareMatrixInput N => (1 : Matrix (Fin N) (Fin N) F) p.1 p.2)) h0
  have hlhs : MvPolynomial.eval (fun p : SquareMatrixInput N => (1 : Matrix (Fin N) (Fin N) F) p.1 p.2)
      (polyDetMatrix F N).det = (1 : Matrix (Fin N) (Fin N) F).det := by
    rw [Matrix.det_apply, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul]
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [polyDetMatrix]
  rw [hlhs, Matrix.det_one, map_zero] at hev
  exact one_ne_zero hev

private noncomputable def detTestMatrix (F : Type*) [Field F] {N : ℕ} (i₁ j₁ : Fin N) :
    Matrix (Fin N) (Fin N) F :=
  Matrix.of fun r c => if r ≠ i₁ ∧ c = Equiv.swap i₁ j₁ r then 1 else 0

private lemma eval_polyDetMatrix_adjugate {F : Type*} [Field F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) F) (j i : Fin N) :
    MvPolynomial.eval (fun p : SquareMatrixInput N => M p.1 p.2)
        ((polyDetMatrix F N).adjugate j i) =
      M.adjugate j i := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.det_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hσ : σ r = i
  · simp only [Matrix.updateRow_self, hσ]
    by_cases hrj : r = j
    · subst hrj; simp
    · simp [Pi.single_eq_of_ne hrj]
  · simp [polyDetMatrix, hσ]

private lemma detTestMatrix_adjugate_self {F : Type*} [Field F] {N : ℕ} (i₁ j₁ : Fin N) :
    (detTestMatrix F i₁ j₁).adjugate j₁ i₁ ≠ 0 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      (∏ r : Fin N, (detTestMatrix F i₁ j₁).updateRow i₁ (Pi.single j₁ 1) (σ r) r) =
        if σ = Equiv.swap i₁ j₁ then 1 else 0 := by
    intro σ
    by_cases hσ : σ = Equiv.swap i₁ j₁
    · subst hσ
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hri : Equiv.swap i₁ j₁ r = i₁
      · have hrj : r = j₁ := by
          have := congrArg (Equiv.swap i₁ j₁) hri
          simpa using this
        subst hrj
        simp
      · simp [detTestMatrix, hri]
    · simp only [hσ, ↓reduceIte]
      have hex : ∃ r : Fin N, σ r ≠ Equiv.swap i₁ j₁ r := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.ext hall)
      obtain ⟨r, hr⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      by_cases hri : σ r = i₁
      · have hrj : r ≠ j₁ := fun h => hr (by subst h; simpa using hri)
        simp [hri, Pi.single_eq_of_ne hrj]
      · have hneq : r ≠ Equiv.swap i₁ j₁ (σ r) := fun h =>
          hr (by have := congrArg (Equiv.swap i₁ j₁) h; simpa using this.symm)
        simp [detTestMatrix, hri, hneq]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (Equiv.swap i₁ j₁)]
  · simp only [↓reduceIte]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i₁ j₁)) with h | h <;>
      simp [h]
  · intro σ _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma detTestMatrix_adjugate_ne {F : Type*} [Field F] {N : ℕ}
    {i₁ j₁ i₂ j₂ : Fin N} (hne : (i₂, j₂) ≠ (i₁, j₁)) :
    (detTestMatrix F i₁ j₁).adjugate j₂ i₂ = 0 := by
  rw [Matrix.adjugate_apply]
  by_cases hi : i₂ = i₁
  · have hj : j₂ ≠ j₁ := fun h => hne (Prod.ext hi h)
    refine Matrix.det_eq_zero_of_column_eq_zero j₁ fun r => ?_
    by_cases hri : r = i₁
    · subst hri; simp [hi, Pi.single_eq_of_ne hj.symm]
    · have hswap : Equiv.swap i₁ j₁ r ≠ j₁ := fun h =>
        hri (by simpa using congrArg (Equiv.swap i₁ j₁) h)
      simp [Matrix.updateRow_ne (hi ▸ hri), detTestMatrix, hri, hswap.symm]
  · refine Matrix.det_eq_zero_of_row_eq_zero i₁ fun c => ?_
    simp [Matrix.updateRow_ne (Ne.symm hi), detTestMatrix]

private lemma singleEntryMatrix_adjugate_eq_zero {F : Type*} [Field F] {N : ℕ}
    (hN : 3 ≤ N) (a b i j : Fin N) :
    (Matrix.of (fun r c : Fin N => if r = a ∧ c = b then (1 : F) else 0)).adjugate j i = 0 := by
  rw [Matrix.adjugate_apply]
  have hcard : (Finset.univ \ ({a, i} : Finset (Fin N))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ ({a, i} : Finset (Fin N)) := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    have hc2 : ({a, i} : Finset (Fin N)).card ≤ 2 :=
      (Finset.card_insert_le a {i}).trans (by simp)
    simp only [Finset.card_fin] at hle
    omega
  obtain ⟨r₀, hr₀⟩ := hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hr₀
  refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun c => ?_
  simp [Matrix.updateRow_ne hr₀.2, hr₀.1]

private lemma zeroMatrix_adjugate_eq_zero {F : Type*} [Field F] {N : ℕ}
    (hN : 2 ≤ N) (i j : Fin N) :
    (0 : Matrix (Fin N) (Fin N) F).adjugate j i = 0 := by
  rw [Matrix.adjugate_apply]
  have hcard : (Finset.univ \ ({i} : Finset (Fin N))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ ({i} : Finset (Fin N)) := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_fin, Finset.card_singleton] at hle
    omega
  obtain ⟨r₀, hr₀⟩ := hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hr₀
  refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun c => ?_
  simp [Matrix.updateRow_ne hr₀]

/-- Baur–Strassen (1983) quadratic lower bound on determinant circuits:
any `DetAlgorithm F N` (`N ≥ 3`) must use at least `N^2 / 6` arithmetic gates. -/
theorem detAlgorithm_cost_ge_sq_div_6 {F : Type*} [Field F] {N : ℕ} (hN : 3 ≤ N)
    (P : DetAlgorithm F N) (hP : P.FormalCorrect) :
    N * N ≤ 6 * P.cost := by
  let res := baurStrassenGrad P.program P.output
  have hspec := baurStrassenGrad_spec P.program hP.1 P.output
  have hgrad_adj : ∀ i j : Fin N,
      res.2.program.genericVal (res.2.gradOut (i, j)) =
        algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
          ((polyDetMatrix F N).adjugate j i) := by
    intro i j
    rw [hspec.2.2.2.2 (i, j), hP.2, fracPDeriv_algebraMap, polyDetMatrix_pderiv]
  have hinj : Function.Injective (fun p : Fin N × Fin N => res.2.gradOut p) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    by_contra hne
    have hval := congrArg res.2.program.genericVal heq
    rw [hgrad_adj i₁ j₁, hgrad_adj i₂ j₂] at hval
    have hpoly : (polyDetMatrix F N).adjugate j₁ i₁ = (polyDetMatrix F N).adjugate j₂ i₂ :=
      IsFractionRing.injective _ _ hval
    have hev := congrArg (MvPolynomial.eval (fun p : SquareMatrixInput N => detTestMatrix F i₁ j₁ p.1 p.2)) hpoly
    rw [eval_polyDetMatrix_adjugate, eval_polyDetMatrix_adjugate,
      detTestMatrix_adjugate_ne (Ne.symm hne)] at hev
    exact detTestMatrix_adjugate_self i₁ j₁ hev
  have hmem : ∀ p : Fin N × Fin N, res.2.gradOut p ∈ arithGateFinset res.2.program := by
    rintro ⟨i, j⟩
    by_contra hnot
    rcases not_mem_arithGateFinset_const_or_input res.2.program (res.2.gradOut (i, j)) hnot with
      ⟨c, hc⟩ | ⟨⟨a, b⟩, ha⟩
    · rw [hgrad_adj i j] at hc
      have hpoly : (polyDetMatrix F N).adjugate j i = MvPolynomial.C c :=
        IsFractionRing.injective _ _ hc
      have hev0 := congrArg (MvPolynomial.eval (fun _ : SquareMatrixInput N => (0 : F))) hpoly
      rw [show (fun _ : SquareMatrixInput N => (0 : F)) =
          (fun p : SquareMatrixInput N => (0 : Matrix (Fin N) (Fin N) F) p.1 p.2) from rfl,
        eval_polyDetMatrix_adjugate, zeroMatrix_adjugate_eq_zero (by omega),
        MvPolynomial.eval_C] at hev0
      have hc0 : c = 0 := hev0.symm
      rw [hc0, map_zero] at hpoly
      have hev1 := congrArg (MvPolynomial.eval (fun p : SquareMatrixInput N => detTestMatrix F i j p.1 p.2)) hpoly
      rw [eval_polyDetMatrix_adjugate, map_zero] at hev1
      exact detTestMatrix_adjugate_self i j hev1
    · rw [hgrad_adj i j] at ha
      have hpoly : (polyDetMatrix F N).adjugate j i = MvPolynomial.X (a, b) :=
        IsFractionRing.injective _ _ ha
      have hev := congrArg (MvPolynomial.eval (fun p : SquareMatrixInput N =>
          if p.1 = a ∧ p.2 = b then (1 : F) else 0)) hpoly
      rw [show (fun p : SquareMatrixInput N => if p.1 = a ∧ p.2 = b then (1 : F) else 0) =
          (fun p : SquareMatrixInput N => (Matrix.of fun r c : Fin N =>
            if r = a ∧ c = b then (1 : F) else 0) p.1 p.2) from rfl,
        eval_polyDetMatrix_adjugate, singleEntryMatrix_adjugate_eq_zero hN a b i j,
        MvPolynomial.eval_X] at hev
      simp only [Matrix.of_apply] at hev
      exact zero_ne_one hev
  have hcard : (Finset.univ : Finset (Fin N × Fin N)).card ≤ (arithGateFinset res.2.program).card :=
    Finset.card_le_card_of_injOn (fun p => res.2.gradOut p)
      (fun p _ => hmem p) (fun p _ q _ h => hinj h)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_arithGateFinset_eq_cost] at hcard
  have hle := hspec.2.1
  change res.2.program.cost ≤ 6 * P.cost at hle
  omega

/-- Every admissible determinant exponent satisfies `2 ≤ τ`. -/
theorem two_le_of_detAdmissible {F : Type*} [Field F] {τ : ℝ}
    (hτ : DetAdmissibleExponent F τ) : 2 ≤ τ := by
  by_contra hlt
  push Not at hlt
  have h0τ : 0 ≤ τ := zero_le_of_detAdmissible hτ
  set δ := (2 - τ) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  obtain ⟨C, hC, hbound⟩ := hτ δ hδ
  have hle : 2 ≤ τ + δ := by
    refine two_le_of_sq_le_rpow (by positivity : 0 < 6 * C + 9) fun N hN1 => ?_
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ + δ) := Real.one_le_rpow hN_ge1 (by linarith)
    by_cases hN3 : 3 ≤ N
    · obtain ⟨P, hP_corr, hP_cost⟩ := hbound N hN1
      have hlb := detAlgorithm_cost_ge_sq_div_6 hN3 P hP_corr
      have hlbR : (N : ℝ) ^ 2 ≤ 6 * (P.cost : ℝ) := by
        exact_mod_cast (by nlinarith : N ^ 2 ≤ 6 * P.cost)
      have hubR : 6 * (P.cost : ℝ) ≤ (6 * C) * (N : ℝ) ^ (τ + δ) := by nlinarith
      have hnonneg : 0 ≤ (9 : ℝ) * (N : ℝ) ^ (τ + δ) := by positivity
      linarith
    · have hN_le2 : N ≤ 2 := by omega
      have hsq_le9 : (N : ℝ) ^ 2 ≤ 9 := by
        have : (N : ℝ) ≤ 2 := by exact_mod_cast hN_le2
        nlinarith
      have hc_nonneg : 0 ≤ (6 * C) * (N : ℝ) ^ (τ + δ) := by positivity
      linarith
  linarith

/-- Lower bound `2 ≤ omegaDet F` from Baur–Strassen (1983). -/
theorem two_le_omegaDet (F : Type*) [Field F] : 2 ≤ omegaDet F := by
  unfold omegaDet
  exact le_csInf ⟨3, (inv_det_admissible_of_formalAdmissible (formalAdmissibleExponent_three F)).2⟩
    fun _ h => two_le_of_detAdmissible h

def appendDivList {F I : Type*} [DecidableEq I] {r : ℕ}
    (p : DivProgram F I r) (denom : Fin r) (num : I → Fin r) :
    List I → Σ r' : ℕ, DivProgram F I r' × (Fin r → Fin r') × (I → Fin r')
  | [] => ⟨r, p, id, num⟩
  | x :: rest =>
    let prev := appendDivList p denom num rest
    let q := prev.2.1.snoc (.div (prev.2.2.1 (num x)) (prev.2.2.1 denom))
    ⟨prev.1 + 1, q, Fin.castSucc ∘ prev.2.2.1,
      fun y => if y = x then Fin.last prev.1 else Fin.castSucc (prev.2.2.2 y)⟩

private lemma appendDivList_spec {F I : Type*} [Field F] [DecidableEq I] {r : ℕ}
    (p : DivProgram F I r) (hp : p.NoDivZero) (denom : Fin r)
    (hd : p.genericVal denom ≠ 0) (num : I → Fin r) :
    (l : List I) →
      let out := appendDivList p denom num l
      out.2.1.NoDivZero ∧
      out.2.1.cost = p.cost + l.length ∧
      (∀ u : Fin r, out.2.1.genericVal (out.2.2.1 u) = p.genericVal u) ∧
      ∀ y ∈ l, out.2.1.genericVal (out.2.2.2 y) = p.genericVal (num y) / p.genericVal denom
  | [] => ⟨hp, rfl, fun _ => rfl, fun _ h => by simp at h⟩
  | x :: rest => by
    have ih := appendDivList_spec p hp denom hd num rest
    set prev := appendDivList p denom num rest
    have hndz : (prev.2.1.snoc (.div (prev.2.2.1 (num x)) (prev.2.2.1 denom))).NoDivZero := by
      refine ⟨ih.1, ?_⟩
      dsimp only [DivProgram.NoDivZeroOn]
      rw [← DivProgram.genericVal, ih.2.2.1 denom]
      exact hd
    refine ⟨hndz, ?_, fun u => ?_, fun y hy => ?_⟩
    · simp only [appendDivList, DivProgram.cost, DivGate.cost, List.length_cons]
      rw [ih.2.1]
      omega
    · simp only [appendDivList, Function.comp_apply, DivProgram.genericVal, DivProgram.eval,
        Fin.lastCases_castSucc]
      exact ih.2.2.1 u
    · dsimp only [appendDivList]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_last,
          DivProgram.evalGate]
        rw [← DivProgram.genericVal, ← DivProgram.genericVal, ih.2.2.1 (num y), ih.2.2.1 denom]
      · simp only [hyx, ↓reduceIte, DivProgram.genericVal, DivProgram.eval, Fin.lastCases_castSucc]
        have hy_rest : y ∈ rest := (List.mem_cons.mp hy).resolve_left hyx
        exact ih.2.2.2 y hy_rest

/-- Construct an `InvAlgorithm F N` from a `DetAlgorithm F N` of cost `≤ 6 * P.cost + N^2`
using Baur–Strassen (1983) differentiation (`adj(X) / det(X)`). -/
noncomputable def invAlgorithm_of_detAlgorithm {F : Type*} [Field F] {N : ℕ}
    (P : DetAlgorithm F N) : InvAlgorithm F N :=
  let res := baurStrassenGrad P.program P.output
  let coords : List (SquareMatrixInput N) :=
    (List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)
  let out := appendDivList res.2.program res.2.valOut
    (fun (i, j) => res.2.gradOut (j, i)) coords
  { registers := out.1
    program := out.2.1
    output := fun i j => out.2.2.2 (i, j) }

theorem invAlgorithm_of_detAlgorithm_spec {F : Type*} [Field F] {N : ℕ}
    (P : DetAlgorithm F N) (hP : P.FormalCorrect) :
    (invAlgorithm_of_detAlgorithm P).FormalCorrect ∧
    (invAlgorithm_of_detAlgorithm P).cost ≤ 6 * P.cost + N * N := by
  dsimp only [invAlgorithm_of_detAlgorithm, InvAlgorithm.FormalCorrect, InvAlgorithm.cost]
  set res := baurStrassenGrad P.program P.output
  have hgrad := baurStrassenGrad_spec P.program hP.1 P.output
  have hval_det : res.2.program.genericVal res.2.valOut =
      algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
        (polyDetMatrix F N).det := by
    rw [hgrad.2.2.2.1, hP.2]
  have hdet_ne : res.2.program.genericVal res.2.valOut ≠ 0 := by
    rw [hval_det]
    intro h0
    exact polyDetMatrix_det_ne_zero F N (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  set coords : List (SquareMatrixInput N) :=
    (List.finRange N).flatMap fun i => (List.finRange N).map fun j => (i, j)
  have hcoords_len : coords.length = N * N := by
    simp [coords, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hcoords_mem : ∀ i j : Fin N, (i, j) ∈ coords := fun i j => by
    simp [coords]
  have hdiv := appendDivList_spec res.2.program hgrad.1 res.2.valOut hdet_ne
    (fun (i, j) => res.2.gradOut (j, i)) coords
  refine ⟨⟨hdiv.1, ?_⟩, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hgrad_adj : ∀ k : Fin N,
        res.2.program.genericVal (res.2.gradOut (k, i)) =
          algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            ((polyDetMatrix F N).adjugate i k) := fun k => by
      rw [hgrad.2.2.2.2 (k, i), hP.2, fracPDeriv_algebraMap, polyDetMatrix_pderiv]
    have hent : ∀ k : Fin N,
        (appendDivList res.2.program res.2.valOut (fun (a, b) => res.2.gradOut (b, a)) coords).2.1.genericVal
          ((appendDivList res.2.program res.2.valOut (fun (a, b) => res.2.gradOut (b, a)) coords).2.2.2 (i, k)) =
          algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            ((polyDetMatrix F N).adjugate i k) /
          algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            (polyDetMatrix F N).det := fun k => by
      rw [hdiv.2.2.2 (i, k) (hcoords_mem i k), hgrad_adj k, hval_det]
    have hadj_mul := congrArg (fun M => M i j) (Matrix.adjugate_mul (polyDetMatrix F N))
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hadj_mul
    have hadj_map := congrArg
      (algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))) hadj_mul
    simp only [map_sum, map_mul] at hadj_map
    have hd_map : ∀ k : Fin N,
        algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
          (polyDetMatrix F N k j) = genericSquareMatrix F N k j := fun _ => rfl
    have hsum_num : (∑ k : Fin N,
          (algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            ((polyDetMatrix F N).adjugate i k) /
          algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            (polyDetMatrix F N).det) * genericSquareMatrix F N k j) =
        (∑ k : Fin N,
          algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            ((polyDetMatrix F N).adjugate i k) *
          algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            (polyDetMatrix F N k j)) /
          algebraMap (MvPolynomial (SquareMatrixInput N) F) (RatFunc F (SquareMatrixInput N))
            (polyDetMatrix F N).det := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, hd_map]
    simp_rw [hent, hsum_num, hadj_map]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [← hval_det]
      exact div_self hdet_ne
    · simp [hij]
  · rw [hdiv.2.1, hcoords_len]
    exact Nat.add_le_add_right hgrad.2.1 (N * N)

/-- Inversion is no harder than determinant: `omegaInv F ≤ omegaDet F` via Baur–Strassen (1983). -/
theorem omegaInv_le_omegaDet (F : Type*) [Field F] : omegaInv F ≤ omegaDet F := by
  refine le_csInf ⟨3, (inv_det_admissible_of_formalAdmissible (formalAdmissibleExponent_three F)).2⟩ ?_
  intro τ hτ
  refine csInf_le ⟨0, fun _ h => zero_le_of_invAdmissible h⟩ ?_
  intro ε hε
  obtain ⟨C, hC, hN⟩ := hτ ε hε
  have h2le : 2 ≤ τ := two_le_of_detAdmissible hτ
  refine ⟨6 * C + 1, by positivity, fun N hN1 => ?_⟩
  obtain ⟨P, hP_corr, hP_cost⟩ := hN N hN1
  have hspec := invAlgorithm_of_detAlgorithm_spec P hP_corr
  refine ⟨invAlgorithm_of_detAlgorithm P, hspec.1, ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_sq : (N : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (τ + ε) := by
    rw [← sq]
    calc ((N : ℝ) ^ 2) = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_two (N : ℝ)).symm
      _ ≤ (N : ℝ) ^ (τ + ε) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hcost_real : ((invAlgorithm_of_detAlgorithm P).cost : ℝ) ≤
      6 * (P.cost : ℝ) + (N : ℝ) * (N : ℝ) := by
    exact_mod_cast hspec.2
  linarith

end DetDerivativeAndLowerBound

end BaurStrassenReverseMode

/-! ## 7. Strassen (1973) Degree-2 Division Elimination and `omega F ≤ omegaInv F, omegaSolve F` -/

section StrassenDivisionElimination

section PolyEvaluationAndGenericPoint

private lemma eval_fin_cons_eq_eval_map_finSuccEquiv {L : Type*} [CommSemiring L]
    {n : ℕ} (P : MvPolynomial (Fin (n + 1)) L) (a : L) (c : Fin n → L) :
    MvPolynomial.eval (Fin.cons a c) P =
      Polynomial.eval a ((MvPolynomial.finSuccEquiv L n P).map (MvPolynomial.eval c)) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, Polynomial.eval_mul, Polynomial.map_mul]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_apply, Fin.cons_zero]
    · simp [MvPolynomial.finSuccEquiv_apply, Fin.cons_succ]

private lemma mvpoly_fin_exists_eval_ne_zero {L : Type*} [Field L] [Infinite L] :
    (n : ℕ) → (P : MvPolynomial (Fin n) L) → P ≠ 0 →
      ∃ c : Fin n → L, MvPolynomial.eval c P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, fun h0 => hP ?_⟩
    have hc := MvPolynomial.eq_C_of_isEmpty P
    rw [hc, MvPolynomial.eval_C] at h0
    rw [hc, h0, map_zero]
  | n + 1, P, hP => by
    classical
    let Q := MvPolynomial.finSuccEquiv L n P
    have hQ : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv L n).injective (h0.trans (map_zero _).symm))
    have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨c, hc⟩ := mvpoly_fin_exists_eval_ne_zero n Q.leadingCoeff hlead
    let q : Polynomial L := Q.map (MvPolynomial.eval c)
    have hq : q ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun r : Polynomial L => r.coeff Q.natDegree) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
      exact hc hcoeff
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hqa : q.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
      exact h0
    refine ⟨Fin.cons a c, ?_⟩
    rw [eval_fin_cons_eq_eval_map_finSuccEquiv]
    exact hqa

private lemma mvpoly_finite_exists_eval_ne_zero {L σ : Type*} [Field L] [Infinite L]
    [Fintype σ] (P : MvPolynomial σ L) (hP : P ≠ 0) :
    ∃ c : σ → L, MvPolynomial.eval c P ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  have hP' : MvPolynomial.rename e P ≠ 0 := by
    intro h0
    exact hP (MvPolynomial.rename_injective e e.injective (h0.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := mvpoly_fin_exists_eval_ne_zero (Fintype.card σ) (MvPolynomial.rename e P) hP'
  refine ⟨c ∘ e, ?_⟩
  rwa [← MvPolynomial.eval_rename]

/-- Any nonzero multivariate polynomial over `F` in finitely many variables has a nonzero point
in some finite-dimensional field extension `K / F` (inside `AlgebraicClosure F`). -/
private lemma exists_finiteExt_point (F : Type u) [Field F] {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ F) (hP : P ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
      (c₀ : σ → K), MvPolynomial.aeval c₀ P ≠ 0 := by
  let L := AlgebraicClosure F
  have hPL : MvPolynomial.map (algebraMap F L) P ≠ 0 := by
    intro h0
    exact hP (MvPolynomial.map_injective (algebraMap F L) (algebraMap F L).injective
      (h0.trans (map_zero _).symm))
  obtain ⟨cL, hcL⟩ := mvpoly_finite_exists_eval_ne_zero (MvPolynomial.map (algebraMap F L) P) hPL
  let K := IntermediateField.adjoin F (Set.range cL)
  have hfin : ∀ x ∈ Set.range cL, IsIntegral F x := fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfd : FiniteDimensional F K := IntermediateField.finiteDimensional_adjoin hfin
  let cK : σ → K := fun s => ⟨cL s, IntermediateField.subset_adjoin F (Set.range cL) ⟨s, rfl⟩⟩
  refine ⟨K, inferInstance, inferInstance, hfd, cK, fun h0 => hcL ?_⟩
  suffices heq : ∀ Q : MvPolynomial σ F,
      MvPolynomial.eval cL (MvPolynomial.map (algebraMap F L) Q) =
        algebraMap K L (MvPolynomial.aeval cK Q) by
    rw [heq P, h0, map_zero]
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply F K L r).symm
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.aeval_X, hp]
    rfl

private noncomputable def divProgramNumDen {F I : Type*} [Field F] :
    {r : ℕ} → (p : DivProgram F I r) → p.NoDivZero →
      (Fin r → MvPolynomial I F) × (Fin r → MvPolynomial I F)
  | 0, .nil, _ => (Fin.elim0, Fin.elim0)
  | _ + 1, .snoc q g, hq =>
    let nd := divProgramNumDen q hq.1
    let n' : MvPolynomial I F := match g with
      | .constant c => MvPolynomial.C c
      | .input i => MvPolynomial.X i
      | .add a b => nd.1 a * nd.2 b + nd.1 b * nd.2 a
      | .sub a b => nd.1 a * nd.2 b - nd.1 b * nd.2 a
      | .mul a b => nd.1 a * nd.1 b
      | .div a b => nd.1 a * nd.2 b
    let d' : MvPolynomial I F := match g with
      | .constant _ => 1
      | .input _ => 1
      | .add a b => nd.2 a * nd.2 b
      | .sub a b => nd.2 a * nd.2 b
      | .mul a b => nd.2 a * nd.2 b
      | .div a b => nd.2 a * nd.1 b
    (Fin.lastCases n' nd.1, Fin.lastCases d' nd.2)

private lemma divProgramNumDen_snoc {F I : Type*} [Field F] {r : ℕ}
    (q : DivProgram F I r) (g : DivGate F I (Fin r)) (hq : (q.snoc g).NoDivZero) :
    divProgramNumDen (q.snoc g) hq =
      let nd := divProgramNumDen q hq.1
      let n' : MvPolynomial I F := match g with
        | .constant c => MvPolynomial.C c
        | .input i => MvPolynomial.X i
        | .add a b => nd.1 a * nd.2 b + nd.1 b * nd.2 a
        | .sub a b => nd.1 a * nd.2 b - nd.1 b * nd.2 a
        | .mul a b => nd.1 a * nd.1 b
        | .div a b => nd.1 a * nd.2 b
      let d' : MvPolynomial I F := match g with
        | .constant _ => 1
        | .input _ => 1
        | .add a b => nd.2 a * nd.2 b
        | .sub a b => nd.2 a * nd.2 b
        | .mul a b => nd.2 a * nd.2 b
        | .div a b => nd.2 a * nd.1 b
      (Fin.lastCases n' nd.1, Fin.lastCases d' nd.2) := rfl

private lemma divProgramNumDen_spec {F I : Type*} [Field F] :
    {r : ℕ} → (p : DivProgram F I r) → (hp : p.NoDivZero) →
      (∀ u : Fin r, (divProgramNumDen p hp).2 u ≠ 0) ∧
      ∀ u : Fin r, p.genericVal u =
        algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen p hp).1 u) /
          algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen p hp).2 u)
  | 0, .nil, _ => ⟨fun u => u.elim0, fun u => u.elim0⟩
  | _ + 1, .snoc q g, hq => by
    have ih := divProgramNumDen_spec q hq.1
    refine ⟨fun u => Fin.lastCases ?_ (fun j => ?_) u,
      fun u => Fin.lastCases ?_ (fun j => ?_) u⟩
    · rw [divProgramNumDen_snoc]
      dsimp only
      rw [Fin.lastCases_last]
      cases g with
      | constant _ | input _ => exact one_ne_zero
      | add a b | sub a b | mul a b =>
        dsimp only
        exact mul_ne_zero (ih.1 a) (ih.1 b)
      | div a b =>
        dsimp only
        have hnb : (divProgramNumDen q hq.1).1 b ≠ 0 := by
          intro h0
          have hval := ih.2 b
          rw [h0, map_zero, zero_div] at hval
          exact hq.2 hval
        exact mul_ne_zero (ih.1 a) hnb
    · rw [divProgramNumDen_snoc]
      dsimp only
      rw [Fin.lastCases_castSucc]
      exact ih.1 j
    · rw [divProgramNumDen_snoc]
      dsimp only [DivProgram.genericVal, DivProgram.eval]
      rw [Fin.lastCases_last, Fin.lastCases_last, Fin.lastCases_last]
      dsimp only [DivProgram.evalGate]
      cases g with
      | constant c =>
        dsimp only
        simp [genericScalar]
      | input i =>
        dsimp only
        simp [genericInput]
      | add a b =>
        dsimp only
        have ha := ih.2 a; have hb := ih.2 b
        have hda : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 a) ≠ 0 :=
          fun h => ih.1 a (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        have hdb : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 b) ≠ 0 :=
          fun h => ih.1 b (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        dsimp only [DivProgram.genericVal] at ha hb
        rw [ha, hb]
        simp only [map_add, map_mul]
        field_simp
      | sub a b =>
        dsimp only
        have ha := ih.2 a; have hb := ih.2 b
        have hda : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 a) ≠ 0 :=
          fun h => ih.1 a (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        have hdb : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 b) ≠ 0 :=
          fun h => ih.1 b (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        dsimp only [DivProgram.genericVal] at ha hb
        rw [ha, hb]
        simp only [map_sub, map_mul]
        field_simp
      | mul a b =>
        dsimp only
        have ha := ih.2 a; have hb := ih.2 b
        have hda : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 a) ≠ 0 :=
          fun h => ih.1 a (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        have hdb : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 b) ≠ 0 :=
          fun h => ih.1 b (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        dsimp only [DivProgram.genericVal] at ha hb
        rw [ha, hb]
        simp only [map_mul]
        field_simp
      | div a b =>
        dsimp only
        have ha := ih.2 a; have hb := ih.2 b
        have hda : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 a) ≠ 0 :=
          fun h => ih.1 a (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        have hdb : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).2 b) ≠ 0 :=
          fun h => ih.1 b (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
        have hqb : q.genericVal b ≠ 0 := hq.2
        have hnb : algebraMap (MvPolynomial I F) (RatFunc F I) ((divProgramNumDen q hq.1).1 b) ≠ 0 := by
          intro h0
          rw [h0, zero_div] at hb
          exact hqb hb
        dsimp only [DivProgram.genericVal] at ha hb
        rw [ha, hb]
        simp only [map_mul]
        field_simp
    · rw [divProgramNumDen_snoc]
      dsimp only [DivProgram.genericVal, DivProgram.eval]
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact ih.2 j

private noncomputable def denProd {F I : Type*} [Field F] {r : ℕ}
    (p : DivProgram F I r) (hp : p.NoDivZero) : MvPolynomial I F :=
  ∏ u : Fin r, (divProgramNumDen p hp).2 u

private lemma denProd_ne_zero {F I : Type*} [Field F] {r : ℕ}
    (p : DivProgram F I r) (hp : p.NoDivZero) : denProd p hp ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun u _ => (divProgramNumDen_spec p hp).1 u

private lemma aeval_den_ne_zero_of_denProd {F I K : Type*} [Field F] [Field K] [Algebra F K]
    {r : ℕ} (p : DivProgram F I r) (hp : p.NoDivZero) (x : I → K)
    (hx : MvPolynomial.aeval x (denProd p hp) ≠ 0) (u : Fin r) :
    MvPolynomial.aeval x ((divProgramNumDen p hp).2 u) ≠ 0 := by
  dsimp only [denProd] at hx
  rw [map_prod] at hx
  exact Finset.prod_ne_zero_iff.mp hx u (Finset.mem_univ u)

end PolyEvaluationAndGenericPoint

section BidegreeJetAlgebra

/-- Bidegree-`(1, 1)` truncated jet algebra `K[t₁, t₂] / (t₁², t₂²)` indexed by
`Fin N₀ × Fin N₀` directions for `t₁` and `t₂`. -/
@[ext]
structure Jet (K : Type*) (N₀ : ℕ) where
  c : K
  a : Fin N₀ × Fin N₀ → K
  b : Fin N₀ × Fin N₀ → K
  q : Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K

namespace Jet

variable {K : Type*} {N₀ : ℕ}

instance [Zero K] : Zero (Jet K N₀) where
  zero := ⟨0, 0, 0, 0⟩

instance [One K] [Zero K] : One (Jet K N₀) where
  one := ⟨1, 0, 0, 0⟩

instance [Add K] : Add (Jet K N₀) where
  add x y := ⟨x.c + y.c, x.a + y.a, x.b + y.b, x.q + y.q⟩

instance [Neg K] : Neg (Jet K N₀) where
  neg x := ⟨-x.c, -x.a, -x.b, -x.q⟩

instance [Sub K] : Sub (Jet K N₀) where
  sub x y := ⟨x.c - y.c, x.a - y.a, x.b - y.b, x.q - y.q⟩

instance [Mul K] [Add K] : Mul (Jet K N₀) where
  mul x y :=
    ⟨x.c * y.c,
     fun p => x.c * y.a p + y.c * x.a p,
     fun p => x.c * y.b p + y.c * x.b p,
     fun p r => x.c * y.q p r + y.c * x.q p r + x.a p * y.b r + y.a p * x.b r⟩

@[simp] lemma zero_c [Zero K] : (0 : Jet K N₀).c = 0 := rfl
@[simp] lemma zero_a [Zero K] : (0 : Jet K N₀).a = 0 := rfl
@[simp] lemma zero_b [Zero K] : (0 : Jet K N₀).b = 0 := rfl
@[simp] lemma zero_q [Zero K] : (0 : Jet K N₀).q = 0 := rfl

@[simp] lemma one_c [One K] [Zero K] : (1 : Jet K N₀).c = 1 := rfl
@[simp] lemma one_a [One K] [Zero K] : (1 : Jet K N₀).a = 0 := rfl
@[simp] lemma one_b [One K] [Zero K] : (1 : Jet K N₀).b = 0 := rfl
@[simp] lemma one_q [One K] [Zero K] : (1 : Jet K N₀).q = 0 := rfl

@[simp] lemma add_c [Add K] (x y : Jet K N₀) : (x + y).c = x.c + y.c := rfl
@[simp] lemma add_a [Add K] (x y : Jet K N₀) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b [Add K] (x y : Jet K N₀) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_q [Add K] (x y : Jet K N₀) : (x + y).q = x.q + y.q := rfl

@[simp] lemma neg_c [Neg K] (x : Jet K N₀) : (-x).c = -x.c := rfl
@[simp] lemma neg_a [Neg K] (x : Jet K N₀) : (-x).a = -x.a := rfl
@[simp] lemma neg_b [Neg K] (x : Jet K N₀) : (-x).b = -x.b := rfl
@[simp] lemma neg_q [Neg K] (x : Jet K N₀) : (-x).q = -x.q := rfl

@[simp] lemma sub_c [Sub K] (x y : Jet K N₀) : (x - y).c = x.c - y.c := rfl
@[simp] lemma sub_a [Sub K] (x y : Jet K N₀) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b [Sub K] (x y : Jet K N₀) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_q [Sub K] (x y : Jet K N₀) : (x - y).q = x.q - y.q := rfl

@[simp] lemma mul_c [Mul K] [Add K] (x y : Jet K N₀) : (x * y).c = x.c * y.c := rfl
@[simp] lemma mul_a [Mul K] [Add K] (x y : Jet K N₀) (p : Fin N₀ × Fin N₀) :
    (x * y).a p = x.c * y.a p + y.c * x.a p := rfl
@[simp] lemma mul_b [Mul K] [Add K] (x y : Jet K N₀) (p : Fin N₀ × Fin N₀) :
    (x * y).b p = x.c * y.b p + y.c * x.b p := rfl
@[simp] lemma mul_q [Mul K] [Add K] (x y : Jet K N₀) (p r : Fin N₀ × Fin N₀) :
    (x * y).q p r = x.c * y.q p r + y.c * x.q p r + x.a p * y.b r + y.a p * x.b r := rfl

instance [CommRing K] : CommRing (Jet K N₀) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

def scalar [Zero K] (c : K) : Jet K N₀ := ⟨c, 0, 0, 0⟩

@[simp] lemma scalar_c [Zero K] (c : K) : (scalar (N₀ := N₀) c).c = c := rfl
@[simp] lemma scalar_a [Zero K] (c : K) : (scalar (N₀ := N₀) c).a = 0 := rfl
@[simp] lemma scalar_b [Zero K] (c : K) : (scalar (N₀ := N₀) c).b = 0 := rfl
@[simp] lemma scalar_q [Zero K] (c : K) : (scalar (N₀ := N₀) c).q = 0 := rfl

@[simp] lemma mul_scalar [CommRing K] (x : Jet K N₀) (s : K) :
    x * scalar (N₀ := N₀) s =
      ⟨x.c * s, fun p => s * x.a p, fun p => s * x.b p, fun p r => s * x.q p r⟩ := by
  ext <;> simp [scalar, mul_comm]

@[simp] lemma scalar_mul [CommRing K] (s : K) (x : Jet K N₀) :
    scalar (N₀ := N₀) s * x =
      ⟨s * x.c, fun p => s * x.a p, fun p => s * x.b p, fun p r => s * x.q p r⟩ := by
  ext <;> simp [scalar]

@[simp] lemma scalar_mul_scalar [CommRing K] (s t : K) :
    scalar (N₀ := N₀) s * scalar (N₀ := N₀) t = scalar (N₀ := N₀) (s * t) := by
  ext <;> simp [scalar]

def scalarHom [CommRing K] : K →+* Jet K N₀ where
  toFun := scalar
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

def cHom [CommRing K] : Jet K N₀ →+* K where
  toFun := Jet.c
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def inv [Field K] (x : Jet K N₀) : Jet K N₀ :=
  ⟨x.c⁻¹,
   fun p => -(x.c⁻¹ * x.c⁻¹) * x.a p,
   fun p => -(x.c⁻¹ * x.c⁻¹) * x.b p,
   fun p r => -(x.c⁻¹ * x.c⁻¹) * x.q p r +
     (2 : K) * (x.c⁻¹ * x.c⁻¹ * x.c⁻¹) * (x.a p * x.b r)⟩

lemma mul_inv_cancel [Field K] (x : Jet K N₀) (hx : x.c ≠ 0) : x * inv x = 1 := by
  ext
  · simp [inv, mul_inv_cancel₀ hx]
  · simp [inv]; field_simp; ring
  · simp [inv]; field_simp; ring
  · simp [inv]; field_simp; ring

lemma eq_inv_of_mul_eq_one [Field K] {x y : Jet K N₀} (hx : x.c ≠ 0) (h : x * y = 1) :
    y = inv x := by
  calc y = 1 * y := (one_mul y).symm
    _ = (x * inv x) * y := by rw [mul_inv_cancel x hx]
    _ = inv x * (x * y) := by ring
    _ = inv x * 1 := by rw [h]
    _ = inv x := mul_one _

@[simp] lemma sum_c [CommRing K] {ι : Type*} (s : Finset ι) (f : ι → Jet K N₀) :
    (∑ j ∈ s, f j).c = ∑ j ∈ s, (f j).c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

@[simp] lemma sum_a [CommRing K] {ι : Type*} (s : Finset ι) (f : ι → Jet K N₀) :
    (∑ j ∈ s, f j).a = ∑ j ∈ s, (f j).a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

@[simp] lemma sum_b [CommRing K] {ι : Type*} (s : Finset ι) (f : ι → Jet K N₀) :
    (∑ j ∈ s, f j).b = ∑ j ∈ s, (f j).b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

@[simp] lemma sum_q [CommRing K] {ι : Type*} (s : Finset ι) (f : ι → Jet K N₀) :
    (∑ j ∈ s, f j).q = ∑ j ∈ s, (f j).q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

lemma inv_mul [Field K] {x y : Jet K N₀} (hx : x.c ≠ 0) (hy : y.c ≠ 0) :
    inv (x * y) = inv x * inv y := by
  symm
  refine eq_inv_of_mul_eq_one (mul_ne_zero hx hy) ?_
  calc (x * y) * (inv x * inv y) = (x * inv x) * (y * inv y) := by ring
    _ = 1 * 1 := by rw [mul_inv_cancel x hx, mul_inv_cancel y hy]
    _ = 1 := one_mul 1

lemma inv_inv [Field K] {x : Jet K N₀} (hx : x.c ≠ 0) :
    inv (inv x) = x := by
  symm
  refine eq_inv_of_mul_eq_one (by simp [inv, hx]) ?_
  rw [mul_comm]
  exact mul_inv_cancel x hx

end Jet

/-- Evaluate a `DivProgram F I r` in `Jet K N₀` using `Jet.inv` for divisions. -/
def evalJet {F I K : Type*} [Field F] [Field K] [Algebra F K] {N₀ : ℕ}
    (xJet : I → Jet K N₀) : {r : ℕ} → DivProgram F I r → Fin r → Jet K N₀
  | _, .nil => Fin.elim0
  | _, .snoc p g =>
    let v := evalJet xJet p
    let val : Jet K N₀ := match g with
      | .constant c => Jet.scalar (algebraMap F K c)
      | .input i => xJet i
      | .add a b => v a + v b
      | .sub a b => v a - v b
      | .mul a b => v a * v b
      | .div a b => v a * Jet.inv (v b)
    Fin.lastCases val v

private lemma evalJet_snoc {F I K : Type*} [Field F] [Field K] [Algebra F K] {N₀ : ℕ}
    (xJet : I → Jet K N₀) {r : ℕ} (q : DivProgram F I r) (g : DivGate F I (Fin r)) :
    evalJet xJet (q.snoc g) =
      let v := evalJet xJet q
      let val : Jet K N₀ := match g with
        | .constant c => Jet.scalar (algebraMap F K c)
        | .input i => xJet i
        | .add a b => v a + v b
        | .sub a b => v a - v b
        | .mul a b => v a * v b
        | .div a b => v a * Jet.inv (v b)
      Fin.lastCases val v := rfl

private lemma evalJet_eq_num_inv_den {F I K : Type*} [Field F] [Field K] [Algebra F K] {N₀ : ℕ}
    (xJet : I → Jet K N₀) :
    {r : ℕ} → (p : DivProgram F I r) → (hp : p.NoDivZero) →
      (∀ u : Fin r, MvPolynomial.aeval (fun i => (xJet i).c) ((divProgramNumDen p hp).2 u) ≠ 0) →
      ∀ u : Fin r,
        evalJet xJet p u =
          MvPolynomial.eval₂ (Jet.scalarHom.comp (algebraMap F K)) xJet ((divProgramNumDen p hp).1 u) *
            Jet.inv (MvPolynomial.eval₂ (Jet.scalarHom.comp (algebraMap F K)) xJet ((divProgramNumDen p hp).2 u))
  | 0, .nil, _, _, u => Fin.elim0 u
  | _ + 1, .snoc q g, hq, hden, u => by
    have hden_q : ∀ j, MvPolynomial.aeval (fun i => (xJet i).c) ((divProgramNumDen q hq.1).2 j) ≠ 0 := by
      intro j
      have hj := hden j.castSucc
      rw [divProgramNumDen_snoc] at hj
      dsimp only at hj
      rwa [Fin.lastCases_castSucc] at hj
    have ih := evalJet_eq_num_inv_den xJet q hq.1 hden_q
    let ev : MvPolynomial I F →+* Jet K N₀ :=
      MvPolynomial.eval₂Hom (Jet.scalarHom.comp (algebraMap F K)) xJet
    have hc_eq : ∀ P : MvPolynomial I F, (ev P).c = MvPolynomial.aeval (fun i => (xJet i).c) P := by
      intro P
      change (Jet.cHom.comp ev) P = MvPolynomial.aeval (fun i => (xJet i).c) P
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev, Jet.cHom]; rfl
      · intro i; simp [ev, Jet.cHom]
    refine Fin.lastCases ?_ (fun j => ?_) u
    · rw [evalJet_snoc, divProgramNumDen_snoc]
      dsimp only
      rw [Fin.lastCases_last, Fin.lastCases_last, Fin.lastCases_last]
      cases g with
      | constant c =>
        dsimp only
        have h1 : (ev (1 : MvPolynomial I F)) = 1 := map_one ev
        have hinv1 : Jet.inv (1 : Jet K N₀) = 1 :=
          (Jet.eq_inv_of_mul_eq_one one_ne_zero (one_mul 1)).symm
        change Jet.scalar (algebraMap F K c) = ev (MvPolynomial.C c) * Jet.inv (ev 1)
        rw [h1, hinv1, mul_one]
        simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        rfl
      | input i =>
        dsimp only
        have h1 : (ev (1 : MvPolynomial I F)) = 1 := map_one ev
        have hinv1 : Jet.inv (1 : Jet K N₀) = 1 :=
          (Jet.eq_inv_of_mul_eq_one one_ne_zero (one_mul 1)).symm
        change xJet i = ev (MvPolynomial.X i) * Jet.inv (ev 1)
        rw [h1, hinv1, mul_one]
        simp [ev]
      | add a b =>
        dsimp only
        have hda : (ev ((divProgramNumDen q hq.1).2 a)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q a
        have hdb : (ev ((divProgramNumDen q hq.1).2 b)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q b
        rw [ih a, ih b]
        change ev ((divProgramNumDen q hq.1).1 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a)) +
            ev ((divProgramNumDen q hq.1).1 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b)) =
          ev ((divProgramNumDen q hq.1).1 a * (divProgramNumDen q hq.1).2 b +
              (divProgramNumDen q hq.1).1 b * (divProgramNumDen q hq.1).2 a) *
            Jet.inv (ev ((divProgramNumDen q hq.1).2 a * (divProgramNumDen q hq.1).2 b))
        simp only [map_add, map_mul, Jet.inv_mul hda hdb]
        have hca := Jet.mul_inv_cancel _ hda
        have hcb := Jet.mul_inv_cancel _ hdb
        calc _ = (ev ((divProgramNumDen q hq.1).1 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a))) *
                (ev ((divProgramNumDen q hq.1).2 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b))) +
              (ev ((divProgramNumDen q hq.1).1 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b))) *
                (ev ((divProgramNumDen q hq.1).2 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a))) := by
              rw [hca, hcb, mul_one, mul_one]
          _ = _ := by ring
      | sub a b =>
        dsimp only
        have hda : (ev ((divProgramNumDen q hq.1).2 a)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q a
        have hdb : (ev ((divProgramNumDen q hq.1).2 b)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q b
        rw [ih a, ih b]
        change ev ((divProgramNumDen q hq.1).1 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a)) -
            ev ((divProgramNumDen q hq.1).1 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b)) =
          ev ((divProgramNumDen q hq.1).1 a * (divProgramNumDen q hq.1).2 b -
              (divProgramNumDen q hq.1).1 b * (divProgramNumDen q hq.1).2 a) *
            Jet.inv (ev ((divProgramNumDen q hq.1).2 a * (divProgramNumDen q hq.1).2 b))
        simp only [map_sub, map_mul, Jet.inv_mul hda hdb]
        have hca := Jet.mul_inv_cancel _ hda
        have hcb := Jet.mul_inv_cancel _ hdb
        calc _ = (ev ((divProgramNumDen q hq.1).1 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a))) *
                (ev ((divProgramNumDen q hq.1).2 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b))) -
              (ev ((divProgramNumDen q hq.1).1 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b))) *
                (ev ((divProgramNumDen q hq.1).2 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a))) := by
              rw [hca, hcb, mul_one, mul_one]
          _ = _ := by ring
      | mul a b =>
        dsimp only
        have hda : (ev ((divProgramNumDen q hq.1).2 a)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q a
        have hdb : (ev ((divProgramNumDen q hq.1).2 b)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q b
        rw [ih a, ih b]
        change (ev ((divProgramNumDen q hq.1).1 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a))) *
            (ev ((divProgramNumDen q hq.1).1 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b))) =
          ev ((divProgramNumDen q hq.1).1 a * (divProgramNumDen q hq.1).1 b) *
            Jet.inv (ev ((divProgramNumDen q hq.1).2 a * (divProgramNumDen q hq.1).2 b))
        simp only [map_mul, Jet.inv_mul hda hdb]
        ring
      | div a b =>
        dsimp only
        have hda : (ev ((divProgramNumDen q hq.1).2 a)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q a
        have hdb : (ev ((divProgramNumDen q hq.1).2 b)).c ≠ 0 := by
          rw [hc_eq]; exact hden_q b
        have hd_last : (ev ((divProgramNumDen q hq.1).2 a * (divProgramNumDen q hq.1).1 b)).c ≠ 0 := by
          rw [hc_eq]
          have hl := hden (Fin.last _)
          rw [divProgramNumDen_snoc] at hl
          dsimp only at hl
          rwa [Fin.lastCases_last] at hl
        have hnb : (ev ((divProgramNumDen q hq.1).1 b)).c ≠ 0 := by
          rw [map_mul, Jet.mul_c] at hd_last
          exact right_ne_zero_of_mul hd_last
        rw [ih a, ih b]
        change (ev ((divProgramNumDen q hq.1).1 a) * Jet.inv (ev ((divProgramNumDen q hq.1).2 a))) *
            Jet.inv (ev ((divProgramNumDen q hq.1).1 b) * Jet.inv (ev ((divProgramNumDen q hq.1).2 b))) =
          ev ((divProgramNumDen q hq.1).1 a * (divProgramNumDen q hq.1).2 b) *
            Jet.inv (ev ((divProgramNumDen q hq.1).2 a * (divProgramNumDen q hq.1).1 b))
        have hinv_db_c : (Jet.inv (ev ((divProgramNumDen q hq.1).2 b))).c ≠ 0 := by
          simp [Jet.inv, hdb]
        simp only [map_mul, Jet.inv_mul hnb hinv_db_c, Jet.inv_inv hdb, Jet.inv_mul hda hnb]
        ring
    · rw [evalJet_snoc, divProgramNumDen_snoc]
      dsimp only
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact ih j

/-- Predicate that a bidegree-`(1,1)` bilinear matrix `M` lies in the `K`-span of the rank-1
outer products from `L`. -/
def InRank1Span {K : Type*} [CommRing K] {N₀ : ℕ}
    (L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K)))
    (M : Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K) : Prop :=
  ∃ w : Fin L.length → K, ∀ p r : Fin N₀ × Fin N₀,
    M p r = ∑ k : Fin L.length, w k * (L[k].1 p * L[k].2 r)

private lemma inRank1Span_congr {K : Type*} [CommRing K] {N₀ : ℕ}
    {L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K))}
    {M₁ M₂ : Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K}
    (hM : InRank1Span L M₁) (heq : ∀ p r, M₁ p r = M₂ p r) :
    InRank1Span L M₂ := by
  obtain ⟨w, hw⟩ := hM
  exact ⟨w, fun p r => (heq p r).symm.trans (hw p r)⟩

private lemma inRank1Span_zero {K : Type*} [CommRing K] {N₀ : ℕ}
    (L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K))) :
    InRank1Span L (0 : Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K) :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

private lemma inRank1Span_weaken {K : Type*} [CommRing K] {N₀ : ℕ}
    {pair : (Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K)}
    {L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K))}
    {M : Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K} (hM : InRank1Span L M) :
    InRank1Span (pair :: L) M := by
  obtain ⟨w, hw⟩ := hM
  let w' : Fin (L.length + 1) → K := Fin.cons 0 w
  refine ⟨fun k => w' (Fin.cast List.length_cons k), fun p r => ?_⟩
  rw [hw p r]
  let f : Fin (L.length + 1) → K := fun k =>
    w' k * ((pair :: L)[k].1 p * (pair :: L)[k].2 r)
  have hcast : (∑ k : Fin (pair :: L).length,
      w' (Fin.cast List.length_cons k) *
        ((pair :: L)[k].1 p * (pair :: L)[k].2 r)) = ∑ k : Fin (L.length + 1), f k := by
    refine Fintype.sum_equiv (Fin.castOrderIso List.length_cons).toEquiv _ f fun k => ?_
    simp [f]
  rw [hcast, Fin.sum_univ_succ]
  simp [f, w']

private lemma inRank1Span_cons_add {K : Type*} [CommRing K] {N₀ : ℕ}
    (u v : Fin N₀ × Fin N₀ → K) (α : K)
    {L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K))}
    {M : Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K} (hM : InRank1Span L M) :
    InRank1Span ((u, v) :: L) (fun p r => M p r + α * (u p * v r)) := by
  obtain ⟨w, hw⟩ := hM
  let w' : Fin (L.length + 1) → K := Fin.cons α w
  refine ⟨fun k => w' (Fin.cast List.length_cons k), fun p r => ?_⟩
  dsimp only
  rw [hw p r]
  let f : Fin (L.length + 1) → K := fun k =>
    w' k * (((u, v) :: L)[k].1 p * ((u, v) :: L)[k].2 r)
  have hcast : (∑ k : Fin ((u, v) :: L).length,
      w' (Fin.cast List.length_cons k) *
        (((u, v) :: L)[k].1 p * ((u, v) :: L)[k].2 r)) = ∑ k : Fin (L.length + 1), f k := by
    refine Fintype.sum_equiv (Fin.castOrderIso List.length_cons).toEquiv _ f fun k => ?_
    simp [f]
  rw [hcast, Fin.sum_univ_succ]
  simp [f, w', add_comm]

private lemma inRank1Span_linear_comb {K : Type*} [CommRing K] {N₀ : ℕ}
    {L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K))}
    {M₁ M₂ : Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K} (α β : K)
    (h₁ : InRank1Span L M₁) (h₂ : InRank1Span L M₂) :
    InRank1Span L (fun p r => α * M₁ p r + β * M₂ p r) := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  refine ⟨fun k => α * w₁ k + β * w₂ k, fun p r => ?_⟩
  dsimp only
  rw [hw₁ p r, hw₂ p r, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma inRank1Span_sum {K : Type*} [CommRing K] {N₀ : ℕ}
    {L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K))}
    {ι : Type*} (s : Finset ι) (c : ι → K)
    (M : ι → Fin N₀ × Fin N₀ → Fin N₀ × Fin N₀ → K)
    (hM : ∀ i ∈ s, InRank1Span L (M i)) :
    InRank1Span L (fun p r => ∑ i ∈ s, c i * M i p r) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine inRank1Span_congr (inRank1Span_zero L) fun p r => by simp
  | insert i s hi ih =>
    have h1 := hM i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hM j (Finset.mem_insert_of_mem hj)
    have hcomb := inRank1Span_linear_comb (c i) 1 h1 h2
    refine inRank1Span_congr hcomb fun p r => ?_
    simp [Finset.sum_insert hi]

private noncomputable def jetRank1List {F I K : Type*} [Field F] [Field K] [Algebra F K]
    {N₀ : ℕ} (xJet : I → Jet K N₀) :
    {r : ℕ} → DivProgram F I r →
      List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K))
  | 0, .nil => []
  | _ + 1, .snoc q g =>
    let L := jetRank1List xJet q
    let v := evalJet xJet q
    match g with
    | .constant _ | .input _ | .add _ _ | .sub _ _ => L
    | .mul a b => ((v a).a, (v b).b) :: ((v b).a, (v a).b) :: L
    | .div a b => ((v b).a, (v b).b) :: ((v a).a, (v b).b) :: ((v b).a, (v a).b) :: L

private lemma jetRank1List_length {F I K : Type*} [Field F] [Field K] [Algebra F K]
    {N₀ : ℕ} (xJet : I → Jet K N₀) :
    {r : ℕ} → (p : DivProgram F I r) → (jetRank1List xJet p).length ≤ 3 * p.cost
  | 0, .nil => by simp [jetRank1List, DivProgram.cost]
  | _ + 1, .snoc q g => by
    have ih := jetRank1List_length xJet q
    cases g <;> simp [jetRank1List, DivProgram.cost, DivGate.cost] <;> omega

private lemma jetRank1List_spec {F I K : Type*} [Field F] [Field K] [Algebra F K]
    {N₀ : ℕ} (xJet : I → Jet K N₀) (hxq : ∀ i : I, (xJet i).q = 0) :
    {r : ℕ} → (p : DivProgram F I r) → ∀ u : Fin r,
      InRank1Span (jetRank1List xJet p) (evalJet xJet p u).q
  | 0, .nil, u => Fin.elim0 u
  | _ + 1, .snoc q g, u => by
    have ih := jetRank1List_spec xJet hxq q
    refine Fin.lastCases ?_ (fun j => ?_) u
    · simp only [evalJet, Fin.lastCases_last]
      cases g with
      | constant c =>
        refine inRank1Span_congr (inRank1Span_zero (jetRank1List xJet q)) fun p r => by
          simp [Jet.scalar]
      | input i =>
        refine inRank1Span_congr (inRank1Span_zero (jetRank1List xJet q)) fun p r => by
          simp [hxq i]
      | add a b =>
        refine inRank1Span_congr (inRank1Span_linear_comb (1 : K) 1 (ih a) (ih b)) fun p r => by
          simp
      | sub a b =>
        refine inRank1Span_congr (inRank1Span_linear_comb (1 : K) (-1) (ih a) (ih b)) fun p r => by
          simp [sub_eq_add_neg]
      | mul a b =>
        have h0 := inRank1Span_linear_comb (evalJet xJet q b).c (evalJet xJet q a).c (ih a) (ih b)
        have h1 := inRank1Span_cons_add (evalJet xJet q b).a (evalJet xJet q a).b 1 h0
        have h2 := inRank1Span_cons_add (evalJet xJet q a).a (evalJet xJet q b).b 1 h1
        refine inRank1Span_congr h2 fun p r => ?_
        simp only [Jet.mul_q]
        ring
      | div a b =>
        let va := evalJet xJet q a
        let vb := evalJet xJet q b
        have h0 := inRank1Span_linear_comb (vb.c⁻¹ : K) (-(va.c * (vb.c⁻¹ * vb.c⁻¹)))
          (ih a) (ih b)
        have h1 := inRank1Span_cons_add vb.a va.b (-(vb.c⁻¹ * vb.c⁻¹)) h0
        have h2 := inRank1Span_cons_add va.a vb.b (-(vb.c⁻¹ * vb.c⁻¹)) h1
        have h3 := inRank1Span_cons_add vb.a vb.b
          (va.c * ((2 : K) * (vb.c⁻¹ * vb.c⁻¹ * vb.c⁻¹))) h2
        refine inRank1Span_congr h3 fun p r => ?_
        simp only [Jet.mul_q, Jet.inv, va, vb]
        ring
    · simp only [evalJet, Fin.lastCases_castSucc]
      have hj := ih j
      cases g with
      | constant _ | input _ | add _ _ | sub _ _ => exact hj
      | mul a b => exact inRank1Span_weaken (inRank1Span_weaken hj)
      | div a b => exact inRank1Span_weaken (inRank1Span_weaken (inRank1Span_weaken hj))

end BidegreeJetAlgebra

section BlockTriangularExtraction

/-- Bilinear rank-`R` tensor decomposition of `N₀ × N₀` square matrix multiplication over `K`. -/
structure BilinearMul (K : Type*) [CommRing K] (N₀ R : ℕ) where
  u : Fin R → Fin N₀ × Fin N₀ → K
  v : Fin R → Fin N₀ × Fin N₀ → K
  w : Fin N₀ × Fin N₀ → Fin R → K
  correct : ∀ i₀ k₀ : Fin N₀, ∀ p r : Fin N₀ × Fin N₀,
    (if p.1 = i₀ ∧ p.2 = r.1 ∧ r.2 = k₀ then (1 : K) else 0) =
      ∑ l : Fin R, w (i₀, k₀) l * (u l p * v l r)

private lemma bilinearMul_eval {K : Type*} [CommRing K] {N₀ R : ℕ} (T : BilinearMul K N₀ R)
    (A B : Matrix (Fin N₀) (Fin N₀) K) (i₀ k₀ : Fin N₀) :
    ∑ l : Fin R, T.w (i₀, k₀) l *
        ((∑ p : Fin N₀ × Fin N₀, T.u l p * A p.1 p.2) *
          (∑ r : Fin N₀ × Fin N₀, T.v l r * B r.1 r.2)) =
      ∑ j : Fin N₀, A i₀ j * B j k₀ := by
  have hlhs : (∑ l : Fin R, T.w (i₀, k₀) l *
        ((∑ p : Fin N₀ × Fin N₀, T.u l p * A p.1 p.2) *
          (∑ r : Fin N₀ × Fin N₀, T.v l r * B r.1 r.2))) =
      ∑ p : Fin N₀ × Fin N₀, ∑ r : Fin N₀ × Fin N₀,
        (∑ l : Fin R, T.w (i₀, k₀) l * (T.u l p * T.v l r)) * (A p.1 p.2 * B r.1 r.2) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hlhs]
  simp_rw [← T.correct i₀ k₀]
  have hsplit : (∑ p : Fin N₀ × Fin N₀, ∑ r : Fin N₀ × Fin N₀,
        (if p.1 = i₀ ∧ p.2 = r.1 ∧ r.2 = k₀ then (1 : K) else 0) * (A p.1 p.2 * B r.1 r.2)) =
      ∑ j : Fin N₀, A i₀ j * B j k₀ := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₀]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k₀]
        · simp
        · intro d _ hd; simp [hd]
        · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
      · intro c _ hcj; simp [Ne.symm hcj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun d _ => ?_
      simp [ha]
    · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
  exact hsplit

private lemma bilinearMul_sq_le_rank {K : Type*} [Field K] {N₀ R : ℕ}
    (T : BilinearMul K N₀ R) : N₀ * N₀ ≤ R := by
  let φ : (Fin R → K) →ₗ[K] (Fin N₀ × Fin N₀ → K) :=
    { toFun := fun y ik => ∑ l : Fin R, T.w ik l * y l
      map_add' := fun y₁ y₂ => by
        ext ik; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext ik; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring }
  have hsurj : Function.Surjective φ := by
    intro A
    refine ⟨fun l => (∑ p : Fin N₀ × Fin N₀, T.u l p * A p) *
        (∑ c : Fin N₀, T.v l (c, c)), ?_⟩
    ext ⟨i₀, k₀⟩
    have h := bilinearMul_eval T (Matrix.of fun r c => A (r, c)) (1 : Matrix (Fin N₀) (Fin N₀) K)
      i₀ k₀
    have hrhs : (∑ j : Fin N₀, A (i₀, j) * (1 : Matrix (Fin N₀) (Fin N₀) K) j k₀) = A (i₀, k₀) := by
      simp [Matrix.one_apply]
    have hB : ∀ l : Fin R,
        (∑ r : Fin N₀ × Fin N₀, T.v l r * (1 : Matrix (Fin N₀) (Fin N₀) K) r.1 r.2) =
          ∑ c : Fin N₀, T.v l (c, c) := fun l => by
      simp [Fintype.sum_prod_type, Matrix.one_apply]
    simp_rw [hB] at h
    simpa [φ, hrhs] using h
  have hrank := LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using hrank

private def block0 {N₀ : ℕ} (i : Fin N₀) : Fin (3 * N₀) := ⟨i.val, by omega⟩
private def block1 {N₀ : ℕ} (i : Fin N₀) : Fin (3 * N₀) := ⟨N₀ + i.val, by omega⟩
private def block2 {N₀ : ℕ} (i : Fin N₀) : Fin (3 * N₀) := ⟨2 * N₀ + i.val, by omega⟩

private def jetE01 (K : Type*) [Zero K] [One K] (N₀ : ℕ) (i j : Fin (3 * N₀))
    (p : Fin N₀ × Fin N₀) : K :=
  if i.val = p.1.val ∧ j.val = N₀ + p.2.val then 1 else 0

private def jetE12 (K : Type*) [Zero K] [One K] (N₀ : ℕ) (i j : Fin (3 * N₀))
    (r : Fin N₀ × Fin N₀) : K :=
  if i.val = N₀ + r.1.val ∧ j.val = 2 * N₀ + r.2.val then 1 else 0

private def jetU (K : Type*) [Zero K] [One K] (N₀ : ℕ) :
    Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
  Matrix.of fun i j => ⟨if i = j then 1 else 0, jetE01 K N₀ i j, jetE12 K N₀ i j, 0⟩

private def jetUinv (K : Type*) [CommRing K] (N₀ : ℕ) :
    Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
  Matrix.of fun i j =>
    ⟨if i = j then 1 else 0, -jetE01 K N₀ i j, -jetE12 K N₀ i j,
      fun p r => if p.2 = r.1 ∧ i.val = p.1.val ∧ j.val = 2 * N₀ + r.2.val then 1 else 0⟩

private lemma jetU_mul_jetUinv (K : Type*) [CommRing K] (N₀ : ℕ) :
    jetU K N₀ * jetUinv K N₀ = 1 := by
  apply Matrix.ext
  intro i k
  apply Jet.ext
  · simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_c, Jet.mul_c,
      Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_zero]
      · simp [hik]
      · intro j _
        by_cases hij : i = j
        · subst hij; simp [hik]
        · simp [hij]
  · ext p
    simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_a, Finset.sum_apply,
      Jet.mul_a, Pi.neg_apply, Matrix.one_apply]
    have hsum1 : (∑ j : Fin (3 * N₀),
          (if i = j then (1 : K) else 0) * (-jetE01 K N₀ j k p)) = -jetE01 K N₀ i k p := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : (∑ j : Fin (3 * N₀),
          (if j = k then (1 : K) else 0) * jetE01 K N₀ i j p) = jetE01 K N₀ i k p := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_add_distrib, hsum1, hsum2, neg_add_cancel]
    by_cases hik : i = k <;> simp [hik]
  · ext r
    simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_b, Finset.sum_apply,
      Jet.mul_b, Pi.neg_apply, Matrix.one_apply]
    have hsum1 : (∑ j : Fin (3 * N₀),
          (if i = j then (1 : K) else 0) * (-jetE12 K N₀ j k r)) = -jetE12 K N₀ i k r := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : (∑ j : Fin (3 * N₀),
          (if j = k then (1 : K) else 0) * jetE12 K N₀ i j r) = jetE12 K N₀ i k r := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_add_distrib, hsum1, hsum2, neg_add_cancel]
    by_cases hik : i = k <;> simp [hik]
  · ext p r
    simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_q, Finset.sum_apply,
      Jet.mul_q, Pi.neg_apply, Pi.zero_apply, Matrix.one_apply, mul_zero, add_zero]
    have h1 : (∑ j : Fin (3 * N₀), (if i = j then (1 : K) else 0) *
          (if p.2 = r.1 ∧ j.val = p.1.val ∧ k.val = 2 * N₀ + r.2.val then (1 : K) else 0)) =
        if p.2 = r.1 ∧ i.val = p.1.val ∧ k.val = 2 * N₀ + r.2.val then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h3 : (∑ j : Fin (3 * N₀), jetE01 K N₀ i j p * (-jetE12 K N₀ j k r)) =
        -(if p.2 = r.1 ∧ i.val = p.1.val ∧ k.val = 2 * N₀ + r.2.val then 1 else 0) := by
      by_cases hcond : p.2 = r.1 ∧ i.val = p.1.val ∧ k.val = 2 * N₀ + r.2.val
      · simp only [hcond]
        rw [Finset.sum_eq_single (block1 p.2)]
        · simp [jetE01, jetE12, block1, hcond.1, hcond.2.1, hcond.2.2]
        · intro j _ hj
          have hjval : j.val ≠ N₀ + p.2.val := fun h => hj (Fin.ext h)
          simp [jetE01, hjval]
        · intro hb; exact absurd (Finset.mem_univ _) hb
      · simp only [hcond, ↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1j : i.val = p.1.val ∧ j.val = N₀ + p.2.val
        · by_cases hp2 : p.2 = r.1 <;> by_cases hk : k.val = 2 * N₀ + r.2.val
          · exact absurd ⟨hp2, h1j.1, hk⟩ hcond
          · simp [jetE01, jetE12, hk]
          · have hjr : j.val ≠ N₀ + r.1.val := by
              intro h
              exact hp2 (Fin.ext (by omega))
            simp [jetE01, jetE12, hjr]
          · simp [jetE01, jetE12, hk]
        · simp [jetE01, h1j]
    have h4 : (∑ j : Fin (3 * N₀), (-jetE01 K N₀ j k p) * jetE12 K N₀ i j r) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1j : j.val = p.1.val ∧ k.val = N₀ + p.2.val
      · have h2j : ¬ (i.val = N₀ + r.1.val ∧ j.val = 2 * N₀ + r.2.val) := by
          intro h2; omega
        simp [jetE12, h2j]
      · simp [jetE01, h1j]
    have hrhs : ((if i = k then (1 : Jet K N₀) else 0).q p r) = 0 := by
      split_ifs <;> rfl
    simp only [Finset.sum_add_distrib]
    rw [h1, h3, h4, hrhs]
    ring

private lemma jetUinv_mul_jetU (K : Type*) [CommRing K] (N₀ : ℕ) :
    jetUinv K N₀ * jetU K N₀ = 1 := by
  apply Matrix.ext
  intro i k
  apply Jet.ext
  · simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_c, Jet.mul_c,
      Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_zero]
      · simp [hik]
      · intro j _
        by_cases hij : i = j
        · subst hij; simp [hik]
        · simp [hij]
  · ext p
    simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_a, Finset.sum_apply,
      Jet.mul_a, Pi.neg_apply, Matrix.one_apply]
    have hsum1 : (∑ j : Fin (3 * N₀),
          (if i = j then (1 : K) else 0) * jetE01 K N₀ j k p) = jetE01 K N₀ i k p := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : (∑ j : Fin (3 * N₀),
          (if j = k then (1 : K) else 0) * (-jetE01 K N₀ i j p)) = -jetE01 K N₀ i k p := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_add_distrib, hsum1, hsum2, add_neg_cancel]
    by_cases hik : i = k <;> simp [hik]
  · ext r
    simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_b, Finset.sum_apply,
      Jet.mul_b, Pi.neg_apply, Matrix.one_apply]
    have hsum1 : (∑ j : Fin (3 * N₀),
          (if i = j then (1 : K) else 0) * jetE12 K N₀ j k r) = jetE12 K N₀ i k r := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : (∑ j : Fin (3 * N₀),
          (if j = k then (1 : K) else 0) * (-jetE12 K N₀ i j r)) = -jetE12 K N₀ i k r := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [Finset.sum_add_distrib, hsum1, hsum2, add_neg_cancel]
    by_cases hik : i = k <;> simp [hik]
  · ext p r
    simp only [Matrix.mul_apply, jetU, jetUinv, Matrix.of_apply, Jet.sum_q, Finset.sum_apply,
      Jet.mul_q, Pi.neg_apply, Pi.zero_apply, Matrix.one_apply, mul_zero, zero_add]
    have h2 : (∑ j : Fin (3 * N₀), (if j = k then (1 : K) else 0) *
          (if p.2 = r.1 ∧ i.val = p.1.val ∧ j.val = 2 * N₀ + r.2.val then (1 : K) else 0)) =
        if p.2 = r.1 ∧ i.val = p.1.val ∧ k.val = 2 * N₀ + r.2.val then 1 else 0 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h3 : (∑ j : Fin (3 * N₀), (-jetE01 K N₀ i j p) * jetE12 K N₀ j k r) =
        -(if p.2 = r.1 ∧ i.val = p.1.val ∧ k.val = 2 * N₀ + r.2.val then 1 else 0) := by
      by_cases hcond : p.2 = r.1 ∧ i.val = p.1.val ∧ k.val = 2 * N₀ + r.2.val
      · simp only [hcond]
        rw [Finset.sum_eq_single (block1 p.2)]
        · simp [jetE01, jetE12, block1, hcond.1, hcond.2.1, hcond.2.2]
        · intro j _ hj
          have hjval : j.val ≠ N₀ + p.2.val := fun h => hj (Fin.ext h)
          simp [jetE01, hjval]
        · intro hb; exact absurd (Finset.mem_univ _) hb
      · simp only [hcond, ↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h1j : i.val = p.1.val ∧ j.val = N₀ + p.2.val
        · by_cases hp2 : p.2 = r.1 <;> by_cases hk : k.val = 2 * N₀ + r.2.val
          · exact absurd ⟨hp2, h1j.1, hk⟩ hcond
          · simp [jetE01, jetE12, hk]
          · have hjr : j.val ≠ N₀ + r.1.val := by
              intro h
              exact hp2 (Fin.ext (by omega))
            simp [jetE01, jetE12, hjr]
          · simp [jetE01, jetE12, hk]
        · simp [jetE01, h1j]
    have h4 : (∑ j : Fin (3 * N₀), jetE01 K N₀ j k p * (-jetE12 K N₀ i j r)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1j : j.val = p.1.val ∧ k.val = N₀ + p.2.val
      · have h2j : ¬ (i.val = N₀ + r.1.val ∧ j.val = 2 * N₀ + r.2.val) := by
          intro h2; omega
        simp [jetE12, h2j]
      · simp [jetE01, h1j]
    have hrhs : ((if i = k then (1 : Jet K N₀) else 0).q p r) = 0 := by
      split_ifs <;> rfl
    simp only [Finset.sum_add_distrib]
    rw [h2, h3, h4, hrhs]
    ring

private lemma jetUinv_b0_b2_q {K : Type*} [CommRing K] {N₀ : ℕ} (i₀ k₀ : Fin N₀)
    (p r : Fin N₀ × Fin N₀) :
    (jetUinv K N₀ (block0 i₀) (block2 k₀)).q p r =
      if p.1 = i₀ ∧ p.2 = r.1 ∧ r.2 = k₀ then (1 : K) else 0 := by
  simp only [jetUinv, Matrix.of_apply, block0, block2]
  by_cases h : p.1 = i₀ ∧ p.2 = r.1 ∧ r.2 = k₀
  · have h' : p.2 = r.1 ∧ i₀.val = p.1.val ∧ 2 * N₀ + k₀.val = 2 * N₀ + r.2.val :=
      ⟨h.2.1, congrArg Fin.val h.1.symm, by rw [h.2.2]⟩
    split_ifs; tauto
  · have h' : ¬ (p.2 = r.1 ∧ i₀.val = p.1.val ∧ 2 * N₀ + k₀.val = 2 * N₀ + r.2.val) := by
      rintro ⟨h1, h2, h3⟩
      exact h ⟨Fin.ext h2.symm, h1, Fin.ext (by omega)⟩
    split_ifs; tauto

private noncomputable def bilinearMul_of_eq_jetUinv {K : Type*} [CommRing K] {N₀ : ℕ}
    (L : List ((Fin N₀ × Fin N₀ → K) × (Fin N₀ × Fin N₀ → K)))
    (Y : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀))
    (hY : Y = jetUinv K N₀)
    (hspan : ∀ i₀ k₀ : Fin N₀, InRank1Span L (Y (block0 i₀) (block2 k₀)).q) :
    BilinearMul K N₀ L.length where
  u k := L[k].1
  v k := L[k].2
  w ik := Classical.choose (hspan ik.1 ik.2)
  correct i₀ k₀ p r := by
    rw [← jetUinv_b0_b2_q (K := K) i₀ k₀ p r, ← hY]
    exact Classical.choose_spec (hspan i₀ k₀) p r

private lemma prod_mul_inv_prod_eq_one {K : Type*} [Field K] {N₀ : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Jet K N₀) (hf : ∀ m ∈ s, (f m).c ≠ 0) :
    (∏ m ∈ s, f m) * (∏ m ∈ s, Jet.inv (f m)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun m hm => Jet.mul_inv_cancel (f m) (hf m hm)

private lemma extract_bilinearMul_of_invAlgorithm (F : Type u) [Field F] (N₀ : ℕ)
    (P : InvAlgorithm F (3 * N₀)) (hP : P.FormalCorrect) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
      (R : ℕ) (_ : BilinearMul K N₀ R), R ≤ 3 * P.cost := by
  let Q := denProd P.program hP.1
  have hQ : Q ≠ 0 := denProd_ne_zero P.program hP.1
  obtain ⟨K, hKf, hKa, hKfd, c₀_vec, hc₀⟩ := exists_finiteExt_point F Q hQ
  have hden_ne : ∀ u : Fin P.registers,
      MvPolynomial.aeval c₀_vec ((divProgramNumDen P.program hP.1).2 u) ≠ 0 :=
    aeval_den_ne_zero_of_denProd P.program hP.1 c₀_vec hc₀
  let C₀ : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) K := Matrix.of fun i j => c₀_vec (i, j)
  let XJet : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    Matrix.of (fun i j => Jet.scalar (C₀ i j)) * jetU K N₀
  let xJet : SquareMatrixInput (3 * N₀) → Jet K N₀ := fun (i, j) => XJet i j
  have hxc : ∀ p : SquareMatrixInput (3 * N₀), (xJet p).c = c₀_vec p := by
    rintro ⟨i, j⟩
    simp only [xJet, XJet, Matrix.mul_apply, Matrix.of_apply, Jet.sum_c, Jet.mul_c,
      Jet.scalar_c, jetU]
    rw [Finset.sum_eq_single j]
    · simp [C₀]
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hxq : ∀ p : SquareMatrixInput (3 * N₀), (xJet p).q = 0 := by
    rintro ⟨i, j⟩
    ext a b
    simp only [xJet, XJet, Matrix.mul_apply, Matrix.of_apply, Jet.sum_q, Finset.sum_apply,
      Jet.mul_q, Jet.scalar_c, Jet.scalar_a, Jet.scalar_b, Jet.scalar_q, jetU, Pi.zero_apply]
    simp
  have hxc_fun : (fun p => (xJet p).c) = c₀_vec := funext hxc
  have hevJet := evalJet_eq_num_inv_den xJet P.program hP.1 (by rw [hxc_fun]; exact hden_ne)
  let ev : MvPolynomial (SquareMatrixInput (3 * N₀)) F →+* Jet K N₀ :=
    MvPolynomial.eval₂Hom (Jet.scalarHom.comp (algebraMap F K)) xJet
  have hev_c : ∀ R : MvPolynomial (SquareMatrixInput (3 * N₀)) F,
      (ev R).c = MvPolynomial.aeval c₀_vec R := fun R => by
    have hcomp : Jet.cHom.comp ev =
        ((MvPolynomial.aeval c₀_vec : MvPolynomial (SquareMatrixInput (3 * N₀)) F →ₐ[F] K) :
          MvPolynomial (SquareMatrixInput (3 * N₀)) F →+* K) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev, Jet.cHom]; rfl
      · intro p; simp [ev, Jet.cHom, hxc p]
    exact congrArg (fun f => f R) hcomp
  let OutJet : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    Matrix.of fun i j => evalJet xJet P.program (P.output i j)
  have hmulJet : OutJet * XJet = 1 := by
    apply Matrix.ext
    intro i k
    have hp_entry := congrArg (fun M => M i k) hP.2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, genericSquareMatrix,
      genericInput] at hp_entry
    let nd := divProgramNumDen P.program hP.1
    have hnd := divProgramNumDen_spec P.program hP.1
    let D : MvPolynomial (SquareMatrixInput (3 * N₀)) F := ∏ m : Fin (3 * N₀), nd.2 (P.output i m)
    have hD_alg : algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
        (RatFunc F (SquareMatrixInput (3 * N₀))) D *
        (∑ j : Fin (3 * N₀), P.program.genericVal (P.output i j) *
          algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
            (RatFunc F (SquareMatrixInput (3 * N₀))) (MvPolynomial.X (j, k))) =
        algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
          (RatFunc F (SquareMatrixInput (3 * N₀))) (if i = k then D else 0) := by
      rw [hp_entry]
      by_cases hik : i = k <;> simp [hik]
    have hpoly_lhs : algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
        (RatFunc F (SquareMatrixInput (3 * N₀)))
        (∑ j : Fin (3 * N₀), nd.1 (P.output i j) *
          (∏ m ∈ Finset.univ.erase j, nd.2 (P.output i m)) * MvPolynomial.X (j, k)) =
        algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
          (RatFunc F (SquareMatrixInput (3 * N₀))) D *
          (∑ j : Fin (3 * N₀), P.program.genericVal (P.output i j) *
            algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
              (RatFunc F (SquareMatrixInput (3 * N₀))) (MvPolynomial.X (j, k))) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjval : P.program.genericVal (P.output i j) =
          algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
            (RatFunc F (SquareMatrixInput (3 * N₀))) (nd.1 (P.output i j)) /
          algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
            (RatFunc F (SquareMatrixInput (3 * N₀))) (nd.2 (P.output i j)) :=
        hnd.2 (P.output i j)
      have hdj_ne : algebraMap (MvPolynomial (SquareMatrixInput (3 * N₀)) F)
          (RatFunc F (SquareMatrixInput (3 * N₀))) (nd.2 (P.output i j)) ≠ 0 :=
        fun h => hnd.1 (P.output i j) (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      have hD_split : D = (∏ m ∈ Finset.univ.erase j, nd.2 (P.output i m)) * nd.2 (P.output i j) :=
        (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)).symm
      rw [hjval, hD_split]
      simp only [map_mul, map_prod]
      field_simp
    have hpoly : (∑ j : Fin (3 * N₀), nd.1 (P.output i j) *
          (∏ m ∈ Finset.univ.erase j, nd.2 (P.output i m)) * MvPolynomial.X (j, k)) =
        if i = k then D else 0 :=
      IsFractionRing.injective _ _ (hpoly_lhs.trans hD_alg)
    have hev_eq := congrArg ev hpoly
    simp only [map_sum, map_mul, map_prod] at hev_eq
    have hev_x : ∀ j : Fin (3 * N₀), ev (MvPolynomial.X (j, k)) = xJet (j, k) := fun j => by
      simp [ev]
    simp_rw [hev_x] at hev_eq
    let invD : Jet K N₀ := ∏ m : Fin (3 * N₀), Jet.inv (ev (nd.2 (P.output i m)))
    have hinvD : ev D * invD = 1 := by
      dsimp only [D, invD]
      rw [map_prod]
      exact prod_mul_inv_prod_eq_one Finset.univ (fun m => ev (nd.2 (P.output i m)))
        fun m _ => by rw [hev_c]; exact hden_ne (P.output i m)
    have hmul_inv := congrArg (· * invD) hev_eq
    have hlhs_simp : (∑ j : Fin (3 * N₀), ev (nd.1 (P.output i j)) *
          (∏ m ∈ Finset.univ.erase j, ev (nd.2 (P.output i m))) * xJet (j, k)) * invD =
        (OutJet * XJet) i k := by
      rw [Finset.sum_mul]
      simp only [Matrix.mul_apply, OutJet, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinv_split : invD =
          Jet.inv (ev (nd.2 (P.output i j))) *
            ∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (P.output i m))) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hprod_erase : (∏ m ∈ Finset.univ.erase j, ev (nd.2 (P.output i m))) *
          (∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (P.output i m)))) = 1 :=
        prod_mul_inv_prod_eq_one (Finset.univ.erase j) (fun m => ev (nd.2 (P.output i m)))
          fun m _ => by rw [hev_c]; exact hden_ne (P.output i m)
      have hout_j : OutJet i j = ev (nd.1 (P.output i j)) * Jet.inv (ev (nd.2 (P.output i j))) := by
        simpa [OutJet, nd, ev] using hevJet (P.output i j)
      change _ = OutJet i j * xJet (j, k)
      rw [hout_j, hinv_split]
      calc (ev (nd.1 (P.output i j)) * (∏ m ∈ Finset.univ.erase j, ev (nd.2 (P.output i m))) * xJet (j, k)) *
            (Jet.inv (ev (nd.2 (P.output i j))) * ∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (P.output i m))))
        _ = (ev (nd.1 (P.output i j)) * Jet.inv (ev (nd.2 (P.output i j))) * xJet (j, k)) *
              ((∏ m ∈ Finset.univ.erase j, ev (nd.2 (P.output i m))) *
                (∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (P.output i m))))) := by ring
        _ = (ev (nd.1 (P.output i j)) * Jet.inv (ev (nd.2 (P.output i j))) * xJet (j, k)) * 1 := by
              rw [hprod_erase]
        _ = _ := mul_one _
    have hrhs_simp : ev (if i = k then D else 0) * invD =
        (1 : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀)) i k := by
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte, hinvD, Matrix.one_apply]
      · simp only [hik, ↓reduceIte, Matrix.one_apply, map_zero, zero_mul]
    exact hlhs_simp.symm.trans (hmul_inv.trans hrhs_simp)
  let Y : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    OutJet * Matrix.of (fun i j => Jet.scalar (C₀ i j))
  have hY : Y = jetUinv K N₀ := by
    calc Y = Y * 1 := (Matrix.mul_one Y).symm
      _ = Y * (jetU K N₀ * jetUinv K N₀) := by rw [jetU_mul_jetUinv]
      _ = (Y * jetU K N₀) * jetUinv K N₀ := (Matrix.mul_assoc Y _ _).symm
      _ = (OutJet * XJet) * jetUinv K N₀ := by
            simp only [Y, XJet, Matrix.mul_assoc]
      _ = 1 * jetUinv K N₀ := by rw [hmulJet]
      _ = jetUinv K N₀ := Matrix.one_mul _
  let L := jetRank1List xJet P.program
  have hspan_out : ∀ i j : Fin (3 * N₀), InRank1Span L (OutJet i j).q := fun i j =>
    jetRank1List_spec xJet hxq P.program (P.output i j)
  have hspan_Y : ∀ i₀ k₀ : Fin N₀, InRank1Span L (Y (block0 i₀) (block2 k₀)).q := by
    intro i₀ k₀
    have hYq : (Y (block0 i₀) (block2 k₀)).q =
        fun p r => ∑ j : Fin (3 * N₀), C₀ j (block2 k₀) * (OutJet (block0 i₀) j).q p r := by
      ext p r
      simp only [Y, Matrix.mul_apply, Matrix.of_apply, Jet.sum_q, Finset.sum_apply, Jet.mul_scalar]
    rw [hYq]
    exact inRank1Span_sum Finset.univ (fun j => C₀ j (block2 k₀))
      (fun j => (OutJet (block0 i₀) j).q) (fun j _ => hspan_out (block0 i₀) j)
  exact ⟨K, hKf, hKa, hKfd, L.length, bilinearMul_of_eq_jetUinv L Y hY hspan_Y,
    jetRank1List_length xJet P.program⟩

private lemma polyDetSolveB_ne_zero (F : Type*) [Field F] (n : ℕ) :
    (Matrix.of fun i j : Fin n =>
      (MvPolynomial.X (.inr (i, j)) : MvPolynomial (SolveInput n) F)).det ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval fun s : SolveInput n => match s with
    | .inl _ => (0 : F)
    | .inr (i, j) => (1 : Matrix (Fin n) (Fin n) F) i j) h0
  have hlhs : MvPolynomial.eval (fun s : SolveInput n => match s with
      | .inl _ => (0 : F)
      | .inr (i, j) => (1 : Matrix (Fin n) (Fin n) F) i j)
      (Matrix.of fun i j : Fin n =>
        (MvPolynomial.X (.inr (i, j)) : MvPolynomial (SolveInput n) F)).det =
      (1 : Matrix (Fin n) (Fin n) F).det := by
    rw [Matrix.det_apply, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul]
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp
  rw [hlhs, Matrix.det_one, map_zero] at hev
  exact one_ne_zero hev

private lemma extract_bilinearMul_of_solveAlgorithm (F : Type u) [Field F] (N₀ : ℕ)
    (S : SolveAlgorithm F (3 * N₀)) (hS : S.FormalCorrect) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
      (R : ℕ) (_ : BilinearMul K N₀ R), R ≤ 3 * S.cost := by
  let polyDetB : MvPolynomial (SolveInput (3 * N₀)) F :=
    (Matrix.of fun i j : Fin (3 * N₀) => MvPolynomial.X (.inr (i, j))).det
  let Q := denProd S.program hS.1 * polyDetB
  have hQ : Q ≠ 0 := mul_ne_zero (denProd_ne_zero S.program hS.1) (polyDetSolveB_ne_zero F (3 * N₀))
  obtain ⟨K, hKf, hKa, hKfd, pt, hpt⟩ := exists_finiteExt_point F Q hQ
  have hpt_den : MvPolynomial.aeval pt (denProd S.program hS.1) ≠ 0 := by
    intro h0; apply hpt; simp [Q, h0]
  have hpt_det : MvPolynomial.aeval pt polyDetB ≠ 0 := by
    intro h0; apply hpt; simp [Q, h0]
  have hden_ne : ∀ u : Fin S.registers,
      MvPolynomial.aeval pt ((divProgramNumDen S.program hS.1).2 u) ≠ 0 :=
    aeval_den_ne_zero_of_denProd S.program hS.1 pt hpt_den
  let C₀ : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) K := Matrix.of fun i j => pt (.inl (i, j))
  let B₀ : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) K := Matrix.of fun i j => pt (.inr (i, j))
  have hB₀_det : B₀.det ≠ 0 := by
    have hdet_eq : MvPolynomial.aeval pt polyDetB = B₀.det := by
      dsimp only [polyDetB]
      rw [Matrix.det_apply, Matrix.det_apply, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, map_zsmul]
      congr 1
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      simp [B₀]
    rwa [← hdet_eq]
  have hB₀_inv : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv B₀ (Ne.isUnit hB₀_det)
  let AJet : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    jetU K N₀ * Matrix.of (fun i j => Jet.scalar (C₀ i j))
  let BJet : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    Matrix.of fun i j => Jet.scalar (B₀ i j)
  let xJet : SolveInput (3 * N₀) → Jet K N₀ := fun s => match s with
    | .inl (i, j) => AJet i j
    | .inr (i, j) => BJet i j
  have hxc : ∀ s : SolveInput (3 * N₀), (xJet s).c = pt s := by
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · simp only [xJet, AJet, Matrix.mul_apply, Matrix.of_apply, Jet.sum_c, Jet.mul_c,
        Jet.scalar_c, jetU]
      rw [Finset.sum_eq_single i]
      · simp [C₀]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [xJet, BJet, B₀]
  have hxq : ∀ s : SolveInput (3 * N₀), (xJet s).q = 0 := by
    rintro (⟨i, j⟩ | ⟨i, j⟩)
    · ext a b
      simp only [xJet, AJet, Matrix.mul_apply, Matrix.of_apply, Jet.sum_q, Finset.sum_apply,
        Jet.mul_q, Jet.scalar_c, Jet.scalar_a, Jet.scalar_b, Jet.scalar_q, jetU, Pi.zero_apply]
      simp
    · ext a b; simp [xJet, BJet]
  have hxc_fun : (fun s => (xJet s).c) = pt := funext hxc
  have hevJet := evalJet_eq_num_inv_den xJet S.program hS.1 (by rw [hxc_fun]; exact hden_ne)
  let ev : MvPolynomial (SolveInput (3 * N₀)) F →+* Jet K N₀ :=
    MvPolynomial.eval₂Hom (Jet.scalarHom.comp (algebraMap F K)) xJet
  have hev_c : ∀ R : MvPolynomial (SolveInput (3 * N₀)) F,
      (ev R).c = MvPolynomial.aeval pt R := fun R => by
    have hcomp : Jet.cHom.comp ev =
        ((MvPolynomial.aeval pt : MvPolynomial (SolveInput (3 * N₀)) F →ₐ[F] K) :
          MvPolynomial (SolveInput (3 * N₀)) F →+* K) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev, Jet.cHom]; rfl
      · intro s; simp [ev, Jet.cHom, hxc s]
    exact congrArg (fun f => f R) hcomp
  let OutJet : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    Matrix.of fun i j => evalJet xJet S.program (S.output i j)
  have hmulJet : AJet * OutJet = BJet := by
    apply Matrix.ext
    intro i k
    have hs_entry := congrArg (fun M => M i k) hS.2
    simp only [Matrix.mul_apply, Matrix.of_apply, genericSolveA, genericSolveB,
      genericInput] at hs_entry
    let nd := divProgramNumDen S.program hS.1
    have hnd := divProgramNumDen_spec S.program hS.1
    let D : MvPolynomial (SolveInput (3 * N₀)) F := ∏ m : Fin (3 * N₀), nd.2 (S.output m k)
    have hD_alg : algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
        (RatFunc F (SolveInput (3 * N₀))) D *
        (∑ j : Fin (3 * N₀),
          algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
            (RatFunc F (SolveInput (3 * N₀))) (MvPolynomial.X (.inl (i, j))) *
            S.program.genericVal (S.output j k)) =
        algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
          (RatFunc F (SolveInput (3 * N₀))) (D * MvPolynomial.X (.inr (i, k))) := by
      rw [hs_entry, map_mul]
    have hpoly_lhs : algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
        (RatFunc F (SolveInput (3 * N₀)))
        (∑ j : Fin (3 * N₀), MvPolynomial.X (.inl (i, j)) *
          (nd.1 (S.output j k) * ∏ m ∈ Finset.univ.erase j, nd.2 (S.output m k))) =
        algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
          (RatFunc F (SolveInput (3 * N₀))) D *
          (∑ j : Fin (3 * N₀),
            algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
              (RatFunc F (SolveInput (3 * N₀))) (MvPolynomial.X (.inl (i, j))) *
              S.program.genericVal (S.output j k)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjval : S.program.genericVal (S.output j k) =
          algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
            (RatFunc F (SolveInput (3 * N₀))) (nd.1 (S.output j k)) /
          algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
            (RatFunc F (SolveInput (3 * N₀))) (nd.2 (S.output j k)) :=
        hnd.2 (S.output j k)
      have hdj_ne : algebraMap (MvPolynomial (SolveInput (3 * N₀)) F)
          (RatFunc F (SolveInput (3 * N₀))) (nd.2 (S.output j k)) ≠ 0 :=
        fun h => hnd.1 (S.output j k) (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      have hD_split : D = (∏ m ∈ Finset.univ.erase j, nd.2 (S.output m k)) * nd.2 (S.output j k) :=
        (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)).symm
      rw [hjval, hD_split]
      simp only [map_mul, map_prod]
      field_simp
    have hpoly : (∑ j : Fin (3 * N₀), MvPolynomial.X (.inl (i, j)) *
          (nd.1 (S.output j k) * ∏ m ∈ Finset.univ.erase j, nd.2 (S.output m k))) =
        D * MvPolynomial.X (.inr (i, k)) :=
      IsFractionRing.injective _ _ (hpoly_lhs.trans hD_alg)
    have hev_eq := congrArg ev hpoly
    simp only [map_sum, map_mul, map_prod] at hev_eq
    have hev_a : ∀ j : Fin (3 * N₀), ev (MvPolynomial.X (.inl (i, j))) = AJet i j := fun j => by
      simp [ev, xJet]
    have hev_b : ev (MvPolynomial.X (.inr (i, k))) = BJet i k := by simp [ev, xJet]
    simp_rw [hev_a, hev_b] at hev_eq
    let invD : Jet K N₀ := ∏ m : Fin (3 * N₀), Jet.inv (ev (nd.2 (S.output m k)))
    have hinvD : ev D * invD = 1 := by
      dsimp only [D, invD]
      rw [map_prod]
      exact prod_mul_inv_prod_eq_one Finset.univ (fun m => ev (nd.2 (S.output m k)))
        fun m _ => by rw [hev_c]; exact hden_ne (S.output m k)
    have hmul_inv := congrArg (· * invD) hev_eq
    have hlhs_simp : (∑ j : Fin (3 * N₀), AJet i j *
          (ev (nd.1 (S.output j k)) * ∏ m ∈ Finset.univ.erase j, ev (nd.2 (S.output m k)))) * invD =
        (AJet * OutJet) i k := by
      rw [Finset.sum_mul]
      simp only [Matrix.mul_apply, OutJet, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hinv_split : invD =
          Jet.inv (ev (nd.2 (S.output j k))) *
            ∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (S.output m k))) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hprod_erase : (∏ m ∈ Finset.univ.erase j, ev (nd.2 (S.output m k))) *
          (∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (S.output m k)))) = 1 :=
        prod_mul_inv_prod_eq_one (Finset.univ.erase j) (fun m => ev (nd.2 (S.output m k)))
          fun m _ => by rw [hev_c]; exact hden_ne (S.output m k)
      have hout_j : OutJet j k = ev (nd.1 (S.output j k)) * Jet.inv (ev (nd.2 (S.output j k))) := by
        simpa [OutJet, nd, ev] using hevJet (S.output j k)
      change _ = AJet i j * OutJet j k
      rw [hout_j, hinv_split]
      calc (AJet i j * (ev (nd.1 (S.output j k)) * ∏ m ∈ Finset.univ.erase j, ev (nd.2 (S.output m k)))) *
            (Jet.inv (ev (nd.2 (S.output j k))) * ∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (S.output m k))))
        _ = (AJet i j * (ev (nd.1 (S.output j k)) * Jet.inv (ev (nd.2 (S.output j k))))) *
              ((∏ m ∈ Finset.univ.erase j, ev (nd.2 (S.output m k))) *
                (∏ m ∈ Finset.univ.erase j, Jet.inv (ev (nd.2 (S.output m k))))) := by ring
        _ = (AJet i j * (ev (nd.1 (S.output j k)) * Jet.inv (ev (nd.2 (S.output j k))))) * 1 := by
              rw [hprod_erase]
        _ = _ := mul_one _
    have hrhs_simp : (ev D * BJet i k) * invD = BJet i k := by
      calc (ev D * BJet i k) * invD = (ev D * invD) * BJet i k := by ring
        _ = 1 * BJet i k := by rw [hinvD]
        _ = BJet i k := one_mul _
    exact hlhs_simp.symm.trans (hmul_inv.trans hrhs_simp)
  let BinvJet : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    Matrix.of fun i j => Jet.scalar (B₀⁻¹ i j)
  have hBmul : BJet * BinvJet = 1 := by
    apply Matrix.ext
    intro i k
    simp only [Matrix.mul_apply, BJet, BinvJet, Matrix.of_apply, Jet.scalar_mul_scalar]
    have hsum : (∑ j : Fin (3 * N₀), Jet.scalar (N₀ := N₀) (B₀ i j * B₀⁻¹ j k)) =
        Jet.scalar (∑ j : Fin (3 * N₀), B₀ i j * B₀⁻¹ j k) :=
      (map_sum (Jet.scalarHom (K := K) (N₀ := N₀))
        (fun j => B₀ i j * B₀⁻¹ j k) Finset.univ).symm
    have hent := congrArg (fun M => M i k) hB₀_inv
    simp only [Matrix.mul_apply, Matrix.one_apply] at hent
    rw [hsum, hent]
    by_cases hik : i = k <;> simp only [hik, ↓reduceIte, Matrix.one_apply] <;> rfl
  let CJet : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) :=
    Matrix.of fun i j => Jet.scalar (C₀ i j)
  let Y : Matrix (Fin (3 * N₀)) (Fin (3 * N₀)) (Jet K N₀) := CJet * OutJet * BinvJet
  have hUY : jetU K N₀ * Y = 1 := by
    calc jetU K N₀ * Y = (jetU K N₀ * CJet) * OutJet * BinvJet := by
          simp only [Y, Matrix.mul_assoc]
      _ = (AJet * OutJet) * BinvJet := by rfl
      _ = BJet * BinvJet := by rw [hmulJet]
      _ = 1 := hBmul
  have hY : Y = jetUinv K N₀ := by
    calc Y = 1 * Y := (Matrix.one_mul Y).symm
      _ = (jetUinv K N₀ * jetU K N₀) * Y := by rw [jetUinv_mul_jetU]
      _ = jetUinv K N₀ * (jetU K N₀ * Y) := Matrix.mul_assoc _ _ _
      _ = jetUinv K N₀ * 1 := by rw [hUY]
      _ = jetUinv K N₀ := Matrix.mul_one _
  let L := jetRank1List xJet S.program
  have hspan_out : ∀ i j : Fin (3 * N₀), InRank1Span L (OutJet i j).q := fun i j =>
    jetRank1List_spec xJet hxq S.program (S.output i j)
  have hspan_Y : ∀ i₀ k₀ : Fin N₀, InRank1Span L (Y (block0 i₀) (block2 k₀)).q := by
    intro i₀ k₀
    have hYq : (Y (block0 i₀) (block2 k₀)).q =
        fun p r => ∑ j₁ : Fin (3 * N₀), C₀ (block0 i₀) j₁ *
          ∑ j₂ : Fin (3 * N₀), B₀⁻¹ j₂ (block2 k₀) * (OutJet j₁ j₂).q p r := by
      ext p r
      simp only [Y, CJet, BinvJet, Matrix.mul_apply, Matrix.of_apply, Jet.sum_q, Finset.sum_apply,
        Jet.mul_scalar, Jet.scalar_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      ring
    rw [hYq]
    refine inRank1Span_sum Finset.univ (fun j₁ => C₀ (block0 i₀) j₁) _ fun j₁ _ => ?_
    exact inRank1Span_sum Finset.univ (fun j₂ => B₀⁻¹ j₂ (block2 k₀)) _ fun j₂ _ =>
      hspan_out j₁ j₂
  exact ⟨K, hKf, hKa, hKfd, L.length, bilinearMul_of_eq_jetUinv L Y hY hspan_Y,
    jetRank1List_length xJet S.program⟩

end BlockTriangularExtraction

section RecursiveTensorPower

section EvalRingHelpers

private lemma evalRing_map {F I A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (s : F → A) (x : I → A) :
    {r : ℕ} → (p : DivProgram F I r) → (u : Fin r) →
      p.evalRing (φ ∘ s) (φ ∘ x) u = φ (p.evalRing s x u)
  | 0, .nil, u => Fin.elim0 u
  | _ + 1, .snoc p g, u => by
    have ih := evalRing_map φ s x p
    refine Fin.lastCases ?_ (fun j => ?_) u
    · simp only [DivProgram.evalRing, Fin.lastCases_last]
      cases g with
      | constant c => rfl
      | input i => rfl
      | add a b => simp [map_add, ih a, ih b]
      | sub a b => simp [map_sub, ih a, ih b]
      | mul a b => simp [map_mul, ih a, ih b]
      | div _ _ => simp
    · simp only [DivProgram.evalRing, Fin.lastCases_castSucc]
      exact ih j

private lemma evalRing_linkProgram_castAdd [Zero F] {I₁ I₂ A : Type*} [CommRing A]
    (s : F → A) (x : I₂ → A) {r₁ : ℕ} (base : DivProgram F I₂ r₁)
    (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) → (u : Fin r₁) →
      (linkProgram base link q).evalRing s x (Fin.castAdd r₂ u) = base.evalRing s x u
  | 0, .nil, _ => rfl
  | _ + 1, .snoc q g, u => by
    simp only [linkProgram, DivProgram.evalRing, ← Fin.castSucc_castAdd, Fin.lastCases_castSucc]
    exact evalRing_linkProgram_castAdd s x base link q u

private def evalLinkRing {F I₁ I₂ A : Type*} (s : F → A) (x : I₂ → A) [CommRing A]
    {r₁ : ℕ} (base : DivProgram F I₂ r₁) (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) (i : I₁) : A :=
  match link i with
  | .inl c => s c
  | .inr (.inl j) => x j
  | .inr (.inr u) => base.evalRing s x u

private lemma evalRing_linkProgram_linkRef [Zero F] {I₁ I₂ A : Type*} [CommRing A]
    (s : F → A) (x : I₂ → A) {r₁ : ℕ} (base : DivProgram F I₂ r₁)
    (link : I₁ → F ⊕ (I₂ ⊕ Fin r₁)) :
    {r₂ : ℕ} → (q : DivProgram F I₁ r₂) → q.IsDivFree → (idx : Fin r₂) →
      (linkProgram base link q).evalRing s x (linkRef r₁ link q idx) =
        q.evalRing s (evalLinkRing s x base link) idx
  | 0, .nil, _, idx => Fin.elim0 idx
  | m + 1, .snoc q g, hqg, idx => by
    have ih := evalRing_linkProgram_linkRef s x base link q hqg.1
    refine Fin.lastCases ?_ (fun j => ?_) idx
    · unfold linkRef
      simp only [Fin.lastCases_last]
      cases g with
      | constant c =>
        simp [linkProgram, linkGate, DivProgram.evalRing]
      | input i =>
        cases hlink : link i with
        | inl c =>
          simp [linkProgram, linkGate, hlink, DivProgram.evalRing, evalLinkRing]
        | inr y =>
          cases y with
          | inl j =>
            simp [linkProgram, linkGate, hlink, DivProgram.evalRing, evalLinkRing]
          | inr u =>
            simp only [linkProgram, DivProgram.evalRing, evalLinkRing, hlink, Fin.lastCases_last]
            have hcast : Fin.castAdd (m + 1) u = (Fin.castAdd m u).castSucc := Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]
            exact evalRing_linkProgram_castAdd s x base link q u
      | add a b =>
        simp [linkProgram, linkGate, DivProgram.evalRing, ih a, ih b]
      | sub a b =>
        simp [linkProgram, linkGate, DivProgram.evalRing, ih a, ih b]
      | mul a b =>
        simp [linkProgram, linkGate, DivProgram.evalRing, ih a, ih b]
      | div a b => exact absurd rfl (hqg.2 a b)
    · unfold linkRef
      simp only [linkProgram, DivProgram.evalRing, Fin.lastCases_castSucc]
      exact ih j

private lemma evalRing_mvpoly_subst {K I A : Type*} [CommRing K] [CommRing A]
    (s : K →+* A) (x : I → A) {r : ℕ} (p : DivProgram K I r) (u : Fin r) :
    p.evalRing s x u = MvPolynomial.eval₂Hom s x (p.evalRing MvPolynomial.C MvPolynomial.X u) := by
  let φ := MvPolynomial.eval₂Hom s x
  have h1 : (φ ∘ MvPolynomial.C) = s := funext fun c => MvPolynomial.eval₂Hom_C s x c
  have h2 : (φ ∘ MvPolynomial.X) = x := funext fun i => MvPolynomial.eval₂Hom_X' s x i
  have hm := evalRing_map φ MvPolynomial.C MvPolynomial.X p u
  rw [h1, h2] at hm
  exact hm

private lemma appendFinGates_isDivFree {F I : Type*} {r : ℕ} (p : DivProgram F I r)
    (hp : p.IsDivFree) :
    (m : ℕ) → (mk : Fin m → DivGate F I (Fin r)) →
      (∀ k a b, mk k ≠ .div a b) → (appendFinGates p m mk).IsDivFree
  | 0, _, _ => hp
  | m + 1, mk, hdiv => by
    simp only [appendFinGates, DivProgram.IsDivFree]
    refine ⟨appendFinGates_isDivFree p hp m (fun j => mk j.castSucc) (fun j => hdiv j.castSucc), ?_⟩
    intro a b h
    cases hmk : mk (Fin.last m) with
    | div x y => exact hdiv (Fin.last m) x y hmk
    | constant _ | input _ | add _ _ | sub _ _ | mul _ _ =>
      rw [hmk] at h
      simp [DivGate.reindex] at h

private lemma evalRing_snoc_reindex {F I A : Type*} [CommRing A] (s : F → A) (x : I → A)
    {r₁ r₂ : ℕ} (p : DivProgram F I r₂) (f : Fin r₁ → Fin r₂) (v : Fin r₁ → A)
    (hf : ∀ u, p.evalRing s x (f u) = v u) (g : DivGate F I (Fin r₁)) :
    (p.snoc (g.reindex f)).evalRing s x (Fin.last r₂) =
      match g with
      | .constant c => s c
      | .input i => x i
      | .add a b => v a + v b
      | .sub a b => v a - v b
      | .mul a b => v a * v b
      | .div _ _ => 0 := by
  simp only [DivProgram.evalRing, Fin.lastCases_last]
  cases g <;> simp [DivGate.reindex, hf]

private lemma appendFinGates_evalRing_left {F I A : Type*} [CommRing A] (s : F → A) (x : I → A)
    {r : ℕ} (p : DivProgram F I r) :
    (m : ℕ) → (mk : Fin m → DivGate F I (Fin r)) → (u : Fin r) →
      (appendFinGates p m mk).evalRing s x (Fin.castAdd m u) = p.evalRing s x u
  | 0, _, _ => rfl
  | m + 1, mk, u => by
    simp only [appendFinGates, DivProgram.evalRing, ← Fin.castSucc_castAdd, Fin.lastCases_castSucc]
    exact appendFinGates_evalRing_left s x p m (fun j => mk j.castSucc) u

private lemma appendFinGates_evalRing_right {F I A : Type*} [CommRing A] (s : F → A) (x : I → A)
    {r : ℕ} (p : DivProgram F I r) :
    (m : ℕ) → (mk : Fin m → DivGate F I (Fin r)) → (k : Fin m) →
      (appendFinGates p m mk).evalRing s x (Fin.natAdd r k) =
        match mk k with
        | .constant c => s c
        | .input i => x i
        | .add a b => p.evalRing s x a + p.evalRing s x b
        | .sub a b => p.evalRing s x a - p.evalRing s x b
        | .mul a b => p.evalRing s x a * p.evalRing s x b
        | .div _ _ => 0
  | 0, _, k => Fin.elim0 k
  | m + 1, mk, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [appendFinGates, Fin.natAdd_last]
      exact evalRing_snoc_reindex s x _ (Fin.castAdd m) (p.evalRing s x)
        (fun u => appendFinGates_evalRing_left s x p m _ u) (mk (Fin.last m))
    · simp only [appendFinGates, DivProgram.evalRing, Fin.natAdd_castSucc, Fin.lastCases_castSucc]
      exact appendFinGates_evalRing_right s x p m (fun j => mk j.castSucc) j

/-- Convert any division-free `DivProgram` computing generic matrix multiplication into
an `OAI.MatrixAlgorithm` with the same cost. -/
def matrixAlgorithmOfDiv {F : Type*} {N r : ℕ}
    (p : DivProgram F (OAI.MatrixInput N N N) r) (hp : p.IsDivFree)
    (out : Fin N → Fin N → Fin r) : OAI.MatrixAlgorithm F N N N where
  registers := r
  program := toOAIProgram p hp
  output i k := (out i k).rev

private lemma matrixAlgorithmOfDiv_cost {F : Type*} [Field F] {N r : ℕ}
    (p : DivProgram F (OAI.MatrixInput N N N) r) (hp : p.IsDivFree)
    (out : Fin N → Fin N → Fin r) :
    (matrixAlgorithmOfDiv p hp out).cost = p.cost :=
  toOAIProgram_cost p hp

private lemma matrixAlgorithmOfDiv_correct {F : Type*} [Field F] {N r : ℕ}
    (p : DivProgram F (OAI.MatrixInput N N N) r) (hp : p.IsDivFree)
    (out : Fin N → Fin N → Fin r)
    (hout : ∀ i k : Fin N, p.evalRing MvPolynomial.C MvPolynomial.X (out i k) =
      ∑ j : Fin N, MvPolynomial.X (.inl (i, j)) * MvPolynomial.X (.inr (j, k))) :
    OAI.FormalCorrect (matrixAlgorithmOfDiv p hp out) := by
  intro i k
  dsimp only [matrixAlgorithmOfDiv]
  rw [toOAIProgram_registerPolynomial p hp (out i k)]
  exact hout i k

end EvalRingHelpers

section DivFreeLinearComboHelpers

private lemma sum_fin_eq_list_map {α : Type*} [AddCommMonoid α] :
    (n : ℕ) → (f : Fin n → α) → ∑ k : Fin n, f k = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    have ih := sum_fin_eq_list_map n (fun j => f j.succ)
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    exact congrArg (f 0 + ·) ih

private def emitInputs {F I : Type*} :
    (m : ℕ) → (Fin m → I) → DivProgram F I m
  | 0, _ => .nil
  | m + 1, f => (emitInputs m (fun j => f j.castSucc)).snoc (.input (f (Fin.last m)))

private lemma emitInputs_cost {F I : Type*} :
    (m : ℕ) → (f : Fin m → I) → (emitInputs (F := F) m f).cost = 0
  | 0, _ => rfl
  | m + 1, f => by simp [emitInputs, DivProgram.cost, DivGate.cost, emitInputs_cost m]

private lemma emitInputs_isDivFree {F I : Type*} :
    (m : ℕ) → (f : Fin m → I) → (emitInputs (F := F) m f).IsDivFree
  | 0, _ => trivial
  | m + 1, f => ⟨emitInputs_isDivFree m _, fun a b h => by cases h⟩

private lemma emitInputs_evalRing {F I A : Type*} [CommRing A] (s : F → A) (x : I → A) :
    (m : ℕ) → (f : Fin m → I) → (k : Fin m) →
      (emitInputs (F := F) m f).evalRing s x k = x (f k)
  | 0, _, k => Fin.elim0 k
  | m + 1, f, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp [emitInputs, DivProgram.evalRing]
    · simp only [emitInputs, DivProgram.evalRing, Fin.lastCases_castSucc]
      exact emitInputs_evalRing s x m (fun j => f j.castSucc) j

private def addScaledTermStep {F I : Type*} {r : ℕ}
    (p : DivProgram F I r) (acc : Fin r) (c : F) (u : Fin r) :
    Σ r' : ℕ, DivProgram F I r' × (Fin r → Fin r') × Fin r' :=
  let p1 := p.snoc (.constant c)
  let p2 := p1.snoc (.mul (Fin.last r) u.castSucc)
  let p3 := p2.snoc (.add acc.castSucc.castSucc (Fin.last (r + 1)))
  ⟨r + 3, p3, Fin.castAdd 3, Fin.last (r + 2)⟩

private lemma addScaledTermStep_reg {F I : Type*} {r : ℕ}
    (p : DivProgram F I r) (acc : Fin r) (c : F) (u : Fin r) :
    (addScaledTermStep p acc c u).1 = r + 3 := rfl

private lemma addScaledTermStep_cost {F I : Type*} {r : ℕ}
    (p : DivProgram F I r) (acc : Fin r) (c : F) (u : Fin r) :
    (addScaledTermStep p acc c u).2.1.cost = p.cost + 2 := by
  simp [addScaledTermStep, DivProgram.cost, DivGate.cost]

private lemma addScaledTermStep_isDivFree {F I : Type*} {r : ℕ}
    (p : DivProgram F I r) (hp : p.IsDivFree) (acc : Fin r) (c : F) (u : Fin r) :
    (addScaledTermStep p acc c u).2.1.IsDivFree := by
  refine ⟨⟨⟨hp, fun _ _ h => by cases h⟩, fun _ _ h => by cases h⟩,
    fun _ _ h => by cases h⟩

private lemma addScaledTermStep_evalRing_old {F I A : Type*} [CommRing A] (s : F → A) (x : I → A)
    {r : ℕ} (p : DivProgram F I r) (acc : Fin r) (c : F) (u v : Fin r) :
    (addScaledTermStep p acc c u).2.1.evalRing s x ((addScaledTermStep p acc c u).2.2.1 v) =
      p.evalRing s x v := by
  have hcast : Fin.castAdd 3 v = v.castSucc.castSucc.castSucc := rfl
  simp only [addScaledTermStep, DivProgram.evalRing]
  rw [hcast, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

private lemma addScaledTermStep_evalRing_acc {F I A : Type*} [CommRing A] (s : F → A) (x : I → A)
    {r : ℕ} (p : DivProgram F I r) (acc : Fin r) (c : F) (u : Fin r) :
    (addScaledTermStep p acc c u).2.1.evalRing s x (addScaledTermStep p acc c u).2.2.2 =
      p.evalRing s x acc + s c * p.evalRing s x u := by
  simp [addScaledTermStep, DivProgram.evalRing]

private def emitLinearCombo {F I : Type*} [Zero F] {r : ℕ} (base : DivProgram F I r) :
    List (F × Fin r) → Σ r' : ℕ, DivProgram F I r' × (Fin r → Fin r') × Fin r'
  | [] => ⟨r + 1, base.snoc (.constant 0), Fin.castSucc, Fin.last r⟩
  | (c, u) :: rest =>
    let prev := emitLinearCombo base rest
    let step := addScaledTermStep prev.2.1 prev.2.2.2 c (prev.2.2.1 u)
    ⟨step.1, step.2.1, step.2.2.1 ∘ prev.2.2.1, step.2.2.2⟩

private lemma emitLinearCombo_reg_le {F I : Type*} [Zero F] {r : ℕ} (base : DivProgram F I r) :
    (terms : List (F × Fin r)) → (emitLinearCombo base terms).1 ≤ r + 1 + 3 * terms.length
  | [] => by simp [emitLinearCombo]
  | (c, u) :: rest => by
    have ih := emitLinearCombo_reg_le base rest
    simp only [emitLinearCombo, addScaledTermStep_reg, List.length_cons]
    omega

private lemma emitLinearCombo_cost_le {F I : Type*} [Zero F] {r : ℕ} (base : DivProgram F I r) :
    (terms : List (F × Fin r)) →
      (emitLinearCombo base terms).2.1.cost ≤ base.cost + 2 * terms.length
  | [] => by simp [emitLinearCombo, DivProgram.cost, DivGate.cost]
  | (c, u) :: rest => by
    have ih := emitLinearCombo_cost_le base rest
    simp only [emitLinearCombo, addScaledTermStep_cost, List.length_cons]
    omega

private lemma emitLinearCombo_isDivFree {F I : Type*} [Zero F] {r : ℕ}
    (base : DivProgram F I r) (hb : base.IsDivFree) :
    (terms : List (F × Fin r)) → (emitLinearCombo base terms).2.1.IsDivFree
  | [] => ⟨hb, fun _ _ h => by cases h⟩
  | (c, u) :: rest =>
    addScaledTermStep_isDivFree _ (emitLinearCombo_isDivFree base hb rest) _ c _

private lemma emitLinearCombo_evalRing_old {F I A : Type*} [Zero F] [CommRing A]
    (s : F → A) (x : I → A) {r : ℕ} (base : DivProgram F I r) :
    (terms : List (F × Fin r)) → (v : Fin r) →
      (emitLinearCombo base terms).2.1.evalRing s x ((emitLinearCombo base terms).2.2.1 v) =
        base.evalRing s x v
  | [], v => by simp [emitLinearCombo, DivProgram.evalRing]
  | (c, u) :: rest, v => by
    simp only [emitLinearCombo, Function.comp_apply]
    rw [addScaledTermStep_evalRing_old, emitLinearCombo_evalRing_old s x base rest v]

private lemma emitLinearCombo_evalRing {F I A : Type*} [CommRing F] [CommRing A]
    (s : F →+* A) (x : I → A) {r : ℕ} (base : DivProgram F I r) :
    (terms : List (F × Fin r)) →
      (emitLinearCombo base terms).2.1.evalRing s x (emitLinearCombo base terms).2.2.2 =
        (terms.map fun (c, u) => s c * base.evalRing s x u).sum
  | [] => by simp [emitLinearCombo, DivProgram.evalRing]
  | (c, u) :: rest => by
    simp only [emitLinearCombo]
    rw [addScaledTermStep_evalRing_acc, emitLinearCombo_evalRing s x base rest,
      emitLinearCombo_evalRing_old s x base rest u]
    simp only [List.map_cons, List.sum_cons]
    ring

private def emitFinCombos {F I : Type*} [Zero F] {r : ℕ} (base : DivProgram F I r) :
    (m : ℕ) → (Fin m → List (F × Fin r)) →
      Σ r' : ℕ, DivProgram F I r' × (Fin r → Fin r') × (Fin m → Fin r')
  | 0, _ => ⟨r, base, id, Fin.elim0⟩
  | m + 1, mk =>
    let prev := emitFinCombos base m (fun j => mk j.castSucc)
    let cur := emitLinearCombo prev.2.1 ((mk (Fin.last m)).map fun (c, u) => (c, prev.2.2.1 u))
    ⟨cur.1, cur.2.1, cur.2.2.1 ∘ prev.2.2.1,
      Fin.lastCases cur.2.2.2 (fun j => cur.2.2.1 (prev.2.2.2 j))⟩

private lemma emitFinCombos_reg_le {F I : Type*} [Zero F] {r : ℕ} (base : DivProgram F I r)
    (L : ℕ) :
    (m : ℕ) → (mk : Fin m → List (F × Fin r)) → (∀ k, (mk k).length ≤ L) →
      (emitFinCombos base m mk).1 ≤ r + m * (1 + 3 * L)
  | 0, _, _ => by simp [emitFinCombos]
  | m + 1, mk, hL => by
    have ih := emitFinCombos_reg_le base L m (fun j => mk j.castSucc) (fun j => hL j.castSucc)
    have hcur := emitLinearCombo_reg_le (emitFinCombos base m (fun j => mk j.castSucc)).2.1
      ((mk (Fin.last m)).map fun p => (p.1, (emitFinCombos base m (fun j => mk j.castSucc)).2.2.1 p.2))
    have hm : (List.map (fun p : F × Fin r =>
        (p.1, (emitFinCombos base m fun j => mk j.castSucc).2.2.1 p.2))
        (mk (Fin.last m))).length ≤ L := by
      simpa only [List.length_map] using hL (Fin.last m)
    dsimp only [emitFinCombos]
    have hmul : (m + 1) * (1 + 3 * L) = m * (1 + 3 * L) + (1 + 3 * L) := by ring
    omega

private lemma emitFinCombos_cost_le {F I : Type*} [Zero F] {r : ℕ} (base : DivProgram F I r)
    (L : ℕ) :
    (m : ℕ) → (mk : Fin m → List (F × Fin r)) → (∀ k, (mk k).length ≤ L) →
      (emitFinCombos base m mk).2.1.cost ≤ base.cost + m * (2 * L)
  | 0, _, _ => by simp [emitFinCombos]
  | m + 1, mk, hL => by
    have ih := emitFinCombos_cost_le base L m (fun j => mk j.castSucc) (fun j => hL j.castSucc)
    have hcur := emitLinearCombo_cost_le (emitFinCombos base m (fun j => mk j.castSucc)).2.1
      ((mk (Fin.last m)).map fun p => (p.1, (emitFinCombos base m (fun j => mk j.castSucc)).2.2.1 p.2))
    have hm : (List.map (fun p : F × Fin r =>
        (p.1, (emitFinCombos base m fun j => mk j.castSucc).2.2.1 p.2))
        (mk (Fin.last m))).length ≤ L := by
      simpa only [List.length_map] using hL (Fin.last m)
    dsimp only [emitFinCombos]
    have hmul : (m + 1) * (2 * L) = m * (2 * L) + 2 * L := by ring
    omega

private lemma emitFinCombos_isDivFree {F I : Type*} [Zero F] {r : ℕ}
    (base : DivProgram F I r) (hb : base.IsDivFree) :
    (m : ℕ) → (mk : Fin m → List (F × Fin r)) → (emitFinCombos base m mk).2.1.IsDivFree
  | 0, _ => hb
  | m + 1, mk =>
    emitLinearCombo_isDivFree _ (emitFinCombos_isDivFree base hb m (fun j => mk j.castSucc)) _

private lemma emitFinCombos_evalRing_old {F I A : Type*} [Zero F] [CommRing A]
    (s : F → A) (x : I → A) {r : ℕ} (base : DivProgram F I r) :
    (m : ℕ) → (mk : Fin m → List (F × Fin r)) → (v : Fin r) →
      (emitFinCombos base m mk).2.1.evalRing s x ((emitFinCombos base m mk).2.2.1 v) =
        base.evalRing s x v
  | 0, _, _ => rfl
  | m + 1, mk, v => by
    simp only [emitFinCombos, Function.comp_apply]
    rw [emitLinearCombo_evalRing_old, emitFinCombos_evalRing_old s x base m]

private lemma emitFinCombos_evalRing {F I A : Type*} [CommRing F] [CommRing A]
    (s : F →+* A) (x : I → A) {r : ℕ} (base : DivProgram F I r) :
    (m : ℕ) → (mk : Fin m → List (F × Fin r)) → (k : Fin m) →
      (emitFinCombos base m mk).2.1.evalRing s x ((emitFinCombos base m mk).2.2.2 k) =
        ((mk k).map fun (c, u) => s c * base.evalRing s x u).sum
  | 0, _, k => Fin.elim0 k
  | m + 1, mk, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · dsimp only [emitFinCombos]
      rw [Fin.lastCases_last, emitLinearCombo_evalRing]
      congr 1
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply]
      rw [emitFinCombos_evalRing_old]
    · dsimp only [emitFinCombos]
      rw [Fin.lastCases_castSucc, emitLinearCombo_evalRing_old]
      exact emitFinCombos_evalRing s x base m (fun j => mk j.castSucc) j

end DivFreeLinearComboHelpers

/-- A division-free `DivProgram` over `K` computing `N × N` matrix multiplication. -/
structure DivMatMul (K : Type*) [CommRing K] (N : ℕ) where
  registers : ℕ
  program : DivProgram K (OAI.MatrixInput N N N) registers
  output : Fin N → Fin N → Fin registers
  divFree : program.IsDivFree
  correct : ∀ i k : Fin N,
    program.evalRing MvPolynomial.C MvPolynomial.X (output i k) =
      ∑ m : Fin N, MvPolynomial.X (.inl (i, m)) * MvPolynomial.X (.inr (m, k))

private def oneByOneDivMatMul (K : Type*) [CommRing K] : DivMatMul K 1 :=
  let p : DivProgram K (OAI.MatrixInput 1 1 1) 3 :=
    ((DivProgram.nil.snoc (.input (.inl (0, 0)))).snoc (.input (.inr (0, 0)))).snoc
      (.mul 0 1)
  { registers := 3
    program := p
    output := fun _ _ => 2
    divFree := by
      simp only [p, DivProgram.IsDivFree]
      exact ⟨⟨⟨trivial, fun _ _ h => by cases h⟩, fun _ _ h => by cases h⟩,
        fun _ _ h => by cases h⟩
    correct := fun i k => by
      fin_cases i; fin_cases k
      rw [Fin.sum_univ_one]
      simp only [p, DivProgram.evalRing]
      rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.lastCases_last,
        show (0 : Fin 2) = Fin.castSucc 0 from rfl,
        show (1 : Fin 2) = Fin.last 1 from rfl,
        Fin.lastCases_castSucc, Fin.lastCases_last,
        show (0 : Fin 1) = Fin.last 0 from rfl, Fin.lastCases_last]
      simp }

private lemma oneByOneDivMatMul_reg (K : Type*) [CommRing K] :
    (oneByOneDivMatMul K).registers = 3 := rfl
private lemma oneByOneDivMatMul_cost (K : Type*) [CommRing K] :
    (oneByOneDivMatMul K).program.cost = 1 := by
  simp [oneByOneDivMatMul, DivProgram.cost, DivGate.cost]

private def castDivMatMul {K : Type*} [CommRing K] {M N : ℕ} (h : M = N) (rec : DivMatMul K M) :
    DivMatMul K N := by
  subst h
  exact rec

private lemma castDivMatMul_reg {K : Type*} [CommRing K] {M N : ℕ} (h : M = N) (rec : DivMatMul K M) :
    (castDivMatMul h rec).registers = rec.registers := by subst h; rfl

private lemma castDivMatMul_cost {K : Type*} [CommRing K] {M N : ℕ} (h : M = N) (rec : DivMatMul K M) :
    (castDivMatMul h rec).program.cost = rec.program.cost := by subst h; rfl

private def linkCopies {K I : Type*} [CommRing K] {M r₀ : ℕ} (rec : DivMatMul K M)
    (base : DivProgram K I r₀) :
    (n : ℕ) → (Fin n → OAI.MatrixInput M M M → Fin r₀) →
      Σ r' : ℕ, DivProgram K I r' × (Fin r₀ → Fin r') × (Fin n → Fin M → Fin M → Fin r')
  | 0, _ => ⟨r₀, base, id, fun l => Fin.elim0 l⟩
  | n + 1, inFun =>
    let prev := linkCopies rec base n (fun j => inFun j.castSucc)
    let linker : OAI.MatrixInput M M M → K ⊕ (I ⊕ Fin prev.1) :=
      fun inp => .inr (.inr (prev.2.2.1 (inFun (Fin.last n) inp)))
    let prog' := linkProgram prev.2.1 linker rec.program
    ⟨prev.1 + rec.registers, prog', Fin.castAdd rec.registers ∘ prev.2.2.1,
      Fin.lastCases
        (fun i k => linkRef prev.1 linker rec.program (rec.output i k))
        (fun j a b => Fin.castAdd rec.registers (prev.2.2.2 j a b))⟩

private lemma linkCopies_reg {K I : Type*} [CommRing K] {M r₀ : ℕ} (rec : DivMatMul K M)
    (base : DivProgram K I r₀) :
    (n : ℕ) → (inFun : Fin n → OAI.MatrixInput M M M → Fin r₀) →
      (linkCopies rec base n inFun).1 = r₀ + n * rec.registers
  | 0, _ => by simp [linkCopies]
  | n + 1, inFun => by
    have ih := linkCopies_reg rec base n (fun j => inFun j.castSucc)
    dsimp only [linkCopies]
    rw [ih]; ring

private lemma linkCopies_cost {K I : Type*} [CommRing K] {M r₀ : ℕ} (rec : DivMatMul K M)
    (base : DivProgram K I r₀) :
    (n : ℕ) → (inFun : Fin n → OAI.MatrixInput M M M → Fin r₀) →
      (linkCopies rec base n inFun).2.1.cost = base.cost + n * rec.program.cost
  | 0, _ => by simp [linkCopies]
  | n + 1, inFun => by
    have ih := linkCopies_cost rec base n (fun j => inFun j.castSucc)
    dsimp only [linkCopies]
    rw [linkProgram_cost, ih]; ring

private lemma linkCopies_isDivFree {K I : Type*} [CommRing K] {M r₀ : ℕ} (rec : DivMatMul K M)
    (base : DivProgram K I r₀) (hb : base.IsDivFree) :
    (n : ℕ) → (inFun : Fin n → OAI.MatrixInput M M M → Fin r₀) →
      (linkCopies rec base n inFun).2.1.IsDivFree
  | 0, _ => hb
  | n + 1, inFun =>
    linkProgram_isDivFree _ (linkCopies_isDivFree rec base hb n (fun j => inFun j.castSucc))
      _ rec.program rec.divFree

private lemma linkCopies_evalRing_old {K I A : Type*} [CommRing K] [CommRing A]
    (s : K → A) (x : I → A) {M r₀ : ℕ} (rec : DivMatMul K M) (base : DivProgram K I r₀) :
    (n : ℕ) → (inFun : Fin n → OAI.MatrixInput M M M → Fin r₀) → (u : Fin r₀) →
      (linkCopies rec base n inFun).2.1.evalRing s x
          ((linkCopies rec base n inFun).2.2.1 u) = base.evalRing s x u
  | 0, _, _ => rfl
  | n + 1, inFun, u => by
    simp only [linkCopies, Function.comp_apply]
    rw [evalRing_linkProgram_castAdd, linkCopies_evalRing_old s x rec base n]

private lemma linkCopies_evalRing {K I : Type*} [Field K] {M r₀ : ℕ} (rec : DivMatMul K M)
    (base : DivProgram K I r₀) :
    (n : ℕ) → (inFun : Fin n → OAI.MatrixInput M M M → Fin r₀) →
      (l : Fin n) → (i k : Fin M) →
      (linkCopies rec base n inFun).2.1.evalRing MvPolynomial.C MvPolynomial.X
          ((linkCopies rec base n inFun).2.2.2 l i k) =
        ∑ m : Fin M,
          base.evalRing MvPolynomial.C MvPolynomial.X (inFun l (.inl (i, m))) *
          base.evalRing MvPolynomial.C MvPolynomial.X (inFun l (.inr (m, k)))
  | 0, _, l, _, _ => Fin.elim0 l
  | n + 1, inFun, l, i, k => by
    refine Fin.lastCases ?_ (fun j => ?_) l
    · dsimp only [linkCopies]
      rw [Fin.lastCases_last, evalRing_linkProgram_linkRef _ _ _ _ _ rec.divFree]
      rw [evalRing_mvpoly_subst (MvPolynomial.C : K →+* MvPolynomial I K), rec.correct i k]
      simp only [map_sum, map_mul, MvPolynomial.eval₂Hom_X', evalLinkRing]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [linkCopies_evalRing_old, linkCopies_evalRing_old]
    · dsimp only [linkCopies]
      rw [Fin.lastCases_castSucc, evalRing_linkProgram_castAdd]
      exact linkCopies_evalRing rec base n (fun j => inFun j.castSucc) j i k

private def tensorStepInIdx (N₀ M : ℕ) :
    Fin (2 * (N₀ * M) * (N₀ * M)) ≃ OAI.MatrixInput (N₀ * M) (N₀ * M) (N₀ * M) :=
  (Fin.castOrderIso (by ring : 2 * (N₀ * M) * (N₀ * M) =
    (N₀ * M) * (N₀ * M) + (N₀ * M) * (N₀ * M))).toEquiv.trans <|
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

private def tensorStepEA (R M : ℕ) : Fin R × Fin M × Fin M ≃ Fin (R * (M * M)) :=
  (Equiv.prodAssoc _ _ _).symm.trans <|
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans
      (Fin.castOrderIso (by ring)).toEquiv

private def tensorStepBaseIn (K : Type*) (N₀ M : ℕ) :
    DivProgram K (OAI.MatrixInput (N₀ * M) (N₀ * M) (N₀ * M)) (2 * (N₀ * M) * (N₀ * M)) :=
  emitInputs (2 * (N₀ * M) * (N₀ * M)) (fun t => tensorStepInIdx N₀ M t)

private def tensorStepMkA {K : Type*} [Field K] {N₀ R : ℕ} (M : ℕ) (T : BilinearMul K N₀ R) :
    Fin (R * (M * M)) → List (K × Fin (2 * (N₀ * M) * (N₀ * M))) := fun k =>
  let p := (tensorStepEA R M).symm k
  (List.finRange (N₀ * N₀)).map fun pIdx =>
    let q := (finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm pIdx
    (T.u p.1 q, (tensorStepInIdx N₀ M).symm
      (.inl (finProdFinEquiv (q.1, p.2.1), finProdFinEquiv (q.2, p.2.2))))

private def tensorStepStageA {K : Type*} [Field K] {N₀ R : ℕ} (M : ℕ) (T : BilinearMul K N₀ R) :=
  emitFinCombos (tensorStepBaseIn K N₀ M) (R * (M * M)) (tensorStepMkA M T)

private def tensorStepMkB {K : Type*} [Field K] {N₀ R : ℕ} (M : ℕ) (T : BilinearMul K N₀ R) :
    Fin (R * (M * M)) → List (K × Fin (tensorStepStageA M T).1) := fun k =>
  let p := (tensorStepEA R M).symm k
  (List.finRange (N₀ * N₀)).map fun rIdx =>
    let r := (finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm rIdx
    (T.v p.1 r, (tensorStepStageA M T).2.2.1 ((tensorStepInIdx N₀ M).symm
      (.inr (finProdFinEquiv (r.1, p.2.1), finProdFinEquiv (r.2, p.2.2)))))

private def tensorStepStageB {K : Type*} [Field K] {N₀ R : ℕ} (M : ℕ) (T : BilinearMul K N₀ R) :=
  emitFinCombos (tensorStepStageA M T).2.1 (R * (M * M)) (tensorStepMkB M T)

private def tensorStepRegA {K : Type*} [Field K] {N₀ R : ℕ} (M : ℕ) (T : BilinearMul K N₀ R)
    (l : Fin R) (i₁ j₁ : Fin M) : Fin (tensorStepStageB M T).1 :=
  (tensorStepStageB M T).2.2.1 ((tensorStepStageA M T).2.2.2 (tensorStepEA R M (l, i₁, j₁)))

private def tensorStepRegB {K : Type*} [Field K] {N₀ R : ℕ} (M : ℕ) (T : BilinearMul K N₀ R)
    (l : Fin R) (i₁ j₁ : Fin M) : Fin (tensorStepStageB M T).1 :=
  (tensorStepStageB M T).2.2.2 (tensorStepEA R M (l, i₁, j₁))

private def tensorStepCopies {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) :=
  linkCopies rec (tensorStepStageB M T).2.1 R fun l inp => match inp with
    | .inl (i₁, j₁) => tensorStepRegA M T l i₁ j₁
    | .inr (i₁, j₁) => tensorStepRegB M T l i₁ j₁

private def tensorStepMkOut {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) :
    Fin ((N₀ * M) * (N₀ * M)) → List (K × Fin (tensorStepCopies T rec).1) := fun idx =>
  let ik := (finProdFinEquiv : Fin (N₀ * M) × Fin (N₀ * M) ≃ _).symm idx
  let iPair := (finProdFinEquiv : Fin N₀ × Fin M ≃ _).symm ik.1
  let kPair := (finProdFinEquiv : Fin N₀ × Fin M ≃ _).symm ik.2
  (List.finRange R).map fun l =>
    (T.w (iPair.1, kPair.1) l, (tensorStepCopies T rec).2.2.2 l iPair.2 kPair.2)

private def tensorStepOut {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) :=
  emitFinCombos (tensorStepCopies T rec).2.1 ((N₀ * M) * (N₀ * M)) (tensorStepMkOut T rec)

private lemma tensorStepRegA_evalRing {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (l : Fin R) (i₁ j₁ : Fin M) :
    (tensorStepStageB M T).2.1.evalRing MvPolynomial.C MvPolynomial.X (tensorStepRegA M T l i₁ j₁) =
      ∑ p : Fin N₀ × Fin N₀, MvPolynomial.C (T.u l p) *
        MvPolynomial.X (.inl (finProdFinEquiv (p.1, i₁), finProdFinEquiv (p.2, j₁))) := by
  dsimp only [tensorStepRegA, tensorStepStageB]
  rw [emitFinCombos_evalRing_old]
  dsimp only [tensorStepStageA]
  rw [emitFinCombos_evalRing (MvPolynomial.C : K →+* MvPolynomial _ K) MvPolynomial.X]
  simp only [tensorStepMkA, Equiv.symm_apply_apply, List.map_map]
  rw [← sum_fin_eq_list_map]
  simp only [Function.comp_apply, tensorStepBaseIn, emitInputs_evalRing, Equiv.apply_symm_apply]
  exact (Fintype.sum_equiv (finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀))
    (fun p => MvPolynomial.C (T.u l p) *
      MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1, i₁), finProdFinEquiv (p.2, j₁))))
    (fun idx => MvPolynomial.C (T.u l ((finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm idx)) *
      MvPolynomial.X (Sum.inl
        (finProdFinEquiv (((finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm idx).1, i₁),
         finProdFinEquiv (((finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm idx).2, j₁))))
    fun p => by simp).symm

private lemma tensorStepRegB_evalRing {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (l : Fin R) (i₁ j₁ : Fin M) :
    (tensorStepStageB M T).2.1.evalRing MvPolynomial.C MvPolynomial.X (tensorStepRegB M T l i₁ j₁) =
      ∑ r : Fin N₀ × Fin N₀, MvPolynomial.C (T.v l r) *
        MvPolynomial.X (.inr (finProdFinEquiv (r.1, i₁), finProdFinEquiv (r.2, j₁))) := by
  dsimp only [tensorStepRegB, tensorStepStageB]
  rw [emitFinCombos_evalRing (MvPolynomial.C : K →+* MvPolynomial _ K) MvPolynomial.X]
  simp only [tensorStepMkB, Equiv.symm_apply_apply, List.map_map]
  rw [← sum_fin_eq_list_map]
  dsimp only [tensorStepStageA]
  simp only [Function.comp_apply, emitFinCombos_evalRing_old, tensorStepBaseIn, emitInputs_evalRing,
    Equiv.apply_symm_apply]
  exact (Fintype.sum_equiv (finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀))
    (fun r => MvPolynomial.C (T.v l r) *
      MvPolynomial.X (Sum.inr (finProdFinEquiv (r.1, i₁), finProdFinEquiv (r.2, j₁))))
    (fun idx => MvPolynomial.C (T.v l ((finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm idx)) *
      MvPolynomial.X (Sum.inr
        (finProdFinEquiv (((finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm idx).1, i₁),
         finProdFinEquiv (((finProdFinEquiv : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀)).symm idx).2, j₁))))
    fun r => by simp).symm

private lemma tensorStepCopies_evalRing {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) (l : Fin R) (i₁ k₁ : Fin M) :
    (tensorStepCopies T rec).2.1.evalRing MvPolynomial.C MvPolynomial.X
        ((tensorStepCopies T rec).2.2.2 l i₁ k₁) =
      ∑ m₁ : Fin M,
        (∑ p : Fin N₀ × Fin N₀, MvPolynomial.C (T.u l p) *
          MvPolynomial.X (.inl (finProdFinEquiv (p.1, i₁), finProdFinEquiv (p.2, m₁)))) *
        (∑ r : Fin N₀ × Fin N₀, MvPolynomial.C (T.v l r) *
          MvPolynomial.X (.inr (finProdFinEquiv (r.1, m₁), finProdFinEquiv (r.2, k₁)))) := by
  dsimp only [tensorStepCopies]
  rw [linkCopies_evalRing]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [tensorStepRegA_evalRing, tensorStepRegB_evalRing]

private lemma tensorStepOut_correct {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) (i k : Fin (N₀ * M)) :
    (tensorStepOut T rec).2.1.evalRing MvPolynomial.C MvPolynomial.X
        ((tensorStepOut T rec).2.2.2 (finProdFinEquiv (i, k))) =
      ∑ m : Fin (N₀ * M), MvPolynomial.X (Sum.inl (i, m)) * MvPolynomial.X (Sum.inr (m, k)) := by
  let e : Fin N₀ × Fin M ≃ Fin (N₀ * M) := finProdFinEquiv
  let eOut : Fin (N₀ * M) × Fin (N₀ * M) ≃ Fin ((N₀ * M) * (N₀ * M)) := finProdFinEquiv
  dsimp only [tensorStepOut]
  rw [emitFinCombos_evalRing (MvPolynomial.C : K →+* MvPolynomial _ K) MvPolynomial.X]
  simp only [tensorStepMkOut, Equiv.symm_apply_apply, List.map_map]
  rw [← sum_fin_eq_list_map]
  have hterm : ∀ l : Fin R,
      MvPolynomial.C (T.w ((e.symm i).1, (e.symm k).1) l) *
        (tensorStepCopies T rec).2.1.evalRing MvPolynomial.C MvPolynomial.X
          ((tensorStepCopies T rec).2.2.2 l (e.symm i).2 (e.symm k).2) =
      MvPolynomial.C (T.w ((e.symm i).1, (e.symm k).1) l) *
        ∑ m₁ : Fin M,
          (∑ p : Fin N₀ × Fin N₀, MvPolynomial.C (T.u l p) *
            MvPolynomial.X (Sum.inl (e (p.1, (e.symm i).2), e (p.2, m₁)))) *
          (∑ r : Fin N₀ × Fin N₀, MvPolynomial.C (T.v l r) *
            MvPolynomial.X (Sum.inr (e (r.1, m₁), e (r.2, (e.symm k).2)))) := fun l => by
    congr 1
    exact tensorStepCopies_evalRing T rec l (e.symm i).2 (e.symm k).2
  change (∑ l : Fin R, MvPolynomial.C (T.w ((e.symm i).1, (e.symm k).1) l) *
      (tensorStepCopies T rec).2.1.evalRing MvPolynomial.C MvPolynomial.X
        ((tensorStepCopies T rec).2.2.2 l (e.symm i).2 (e.symm k).2)) = _
  simp_rw [hterm, Finset.sum_mul, Finset.mul_sum]
  have hswap : (∑ l : Fin R, ∑ m₁ : Fin M, ∑ p : Fin N₀ × Fin N₀, ∑ r : Fin N₀ × Fin N₀,
      MvPolynomial.C (T.w ((e.symm i).1, (e.symm k).1) l) *
        ((MvPolynomial.C (T.u l p) *
            MvPolynomial.X (Sum.inl (e (p.1, (e.symm i).2), e (p.2, m₁)))) *
          (MvPolynomial.C (T.v l r) *
            MvPolynomial.X (Sum.inr (e (r.1, m₁), e (r.2, (e.symm k).2)))))) =
      ∑ m₁ : Fin M, ∑ p : Fin N₀ × Fin N₀, ∑ r : Fin N₀ × Fin N₀,
        MvPolynomial.C (∑ l : Fin R,
          T.w ((e.symm i).1, (e.symm k).1) l * (T.u l p * T.v l r)) *
          (MvPolynomial.X (Sum.inl (e (p.1, (e.symm i).2), e (p.2, m₁))) *
            MvPolynomial.X (Sum.inr (e (r.1, m₁), e (r.2, (e.symm k).2)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul]
    ring
  rw [hswap]
  have hT : ∀ p r : Fin N₀ × Fin N₀,
      (MvPolynomial.C (∑ l : Fin R, T.w ((e.symm i).1, (e.symm k).1) l * (T.u l p * T.v l r)) :
          MvPolynomial (OAI.MatrixInput (N₀ * M) (N₀ * M) (N₀ * M)) K) =
        if p.1 = (e.symm i).1 ∧ p.2 = r.1 ∧ r.2 = (e.symm k).1 then 1 else 0 := fun p r => by
    rw [← T.correct]
    split_ifs <;> simp
  simp_rw [hT, Fintype.sum_prod_type]
  have hcollapse : (∑ m₁ : Fin M, ∑ p1 : Fin N₀, ∑ p2 : Fin N₀, ∑ r1 : Fin N₀, ∑ r2 : Fin N₀,
      (if p1 = (e.symm i).1 ∧ p2 = r1 ∧ r2 = (e.symm k).1 then (1 : MvPolynomial _ K) else 0) *
        (MvPolynomial.X (Sum.inl (e (p1, (e.symm i).2), e (p2, m₁))) *
          MvPolynomial.X (Sum.inr (e (r1, m₁), e (r2, (e.symm k).2))))) =
      ∑ m₁ : Fin M, ∑ m₀ : Fin N₀,
        MvPolynomial.X (Sum.inl (i, e (m₀, m₁))) * MvPolynomial.X (Sum.inr (e (m₀, m₁), k)) := by
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_eq_single (e.symm i).1]
    · refine Finset.sum_congr rfl fun m₀ _ => ?_
      rw [Finset.sum_eq_single m₀]
      · rw [Finset.sum_eq_single (e.symm k).1]
        · simp [e.apply_symm_apply]
        · intro d _ hd; simp [hd]
        · intro hk0; exact absurd (Finset.mem_univ _) hk0
      · intro c _ hcm; simp [Ne.symm hcm]
      · intro hm0; exact absurd (Finset.mem_univ _) hm0
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun d _ => by simp [ha]
    · intro hi0; exact absurd (Finset.mem_univ _) hi0
  rw [hcollapse, Finset.sum_comm]
  rw [← Fintype.sum_prod_type (fun x : Fin N₀ × Fin M =>
    MvPolynomial.X (Sum.inl (i, e x)) * MvPolynomial.X (Sum.inr (e x, k)))]
  exact Fintype.sum_equiv e
    (fun x : Fin N₀ × Fin M => MvPolynomial.X (Sum.inl (i, e x)) * MvPolynomial.X (Sum.inr (e x, k)))
    (fun m : Fin (N₀ * M) => MvPolynomial.X (Sum.inl (i, m)) * MvPolynomial.X (Sum.inr (m, k)))
    fun _ => rfl

private def tensorStepDivMatMul {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) : DivMatMul K (N₀ * M) :=
  { registers := (tensorStepOut T rec).1
    program := (tensorStepOut T rec).2.1
    output := fun i k => (tensorStepOut T rec).2.2.2 (finProdFinEquiv (i, k))
    divFree := emitFinCombos_isDivFree _
      (linkCopies_isDivFree rec (tensorStepStageB M T).2.1
        (emitFinCombos_isDivFree _
          (emitFinCombos_isDivFree _ (emitInputs_isDivFree _ _) _ _) _ _) R _) _ _
    correct := fun i k => tensorStepOut_correct T rec i k }

private lemma tensorStepDivMatMul_reg_le {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) :
    (tensorStepDivMatMul T rec).registers ≤
      R * rec.registers +
        (2 * (N₀ * M) * (N₀ * M) + 2 * (R * (M * M)) * (1 + 3 * (N₀ * N₀)) +
          (N₀ * M) * (N₀ * M) * (1 + 3 * R)) := by
  dsimp only [tensorStepDivMatMul]
  have h1 : (tensorStepStageA M T).1 ≤
      2 * (N₀ * M) * (N₀ * M) + R * (M * M) * (1 + 3 * (N₀ * N₀)) := by
    dsimp only [tensorStepStageA]
    exact emitFinCombos_reg_le (tensorStepBaseIn K N₀ M) (N₀ * N₀) (R * (M * M))
      (tensorStepMkA M T) (fun _ => by simp [tensorStepMkA])
  have h2 : (tensorStepStageB M T).1 ≤
      (tensorStepStageA M T).1 + R * (M * M) * (1 + 3 * (N₀ * N₀)) := by
    dsimp only [tensorStepStageB]
    exact emitFinCombos_reg_le (tensorStepStageA M T).2.1 (N₀ * N₀) (R * (M * M))
      (tensorStepMkB M T) (fun _ => by simp [tensorStepMkB])
  have h3 : (tensorStepCopies T rec).1 = (tensorStepStageB M T).1 + R * rec.registers := by
    dsimp only [tensorStepCopies]
    exact linkCopies_reg rec (tensorStepStageB M T).2.1 R _
  have h4 : (tensorStepOut T rec).1 ≤
      (tensorStepCopies T rec).1 + (N₀ * M) * (N₀ * M) * (1 + 3 * R) := by
    dsimp only [tensorStepOut]
    exact emitFinCombos_reg_le (tensorStepCopies T rec).2.1 R ((N₀ * M) * (N₀ * M))
      (tensorStepMkOut T rec) (fun _ => by simp [tensorStepMkOut])
  have hmul_reg : 2 * (R * (M * M)) * (1 + 3 * (N₀ * N₀)) =
      R * (M * M) * (1 + 3 * (N₀ * N₀)) + R * (M * M) * (1 + 3 * (N₀ * N₀)) := by ring
  omega

private lemma tensorStepDivMatMul_cost_le {K : Type*} [Field K] {N₀ R M : ℕ}
    (T : BilinearMul K N₀ R) (rec : DivMatMul K M) :
    (tensorStepDivMatMul T rec).program.cost ≤
      R * rec.program.cost +
        (2 * (R * (M * M)) * (2 * (N₀ * N₀)) + (N₀ * M) * (N₀ * M) * (2 * R)) := by
  dsimp only [tensorStepDivMatMul]
  have h0 : (tensorStepBaseIn K N₀ M).cost = 0 := emitInputs_cost _ _
  have h1 : (tensorStepStageA M T).2.1.cost ≤
      (tensorStepBaseIn K N₀ M).cost + R * (M * M) * (2 * (N₀ * N₀)) := by
    dsimp only [tensorStepStageA]
    exact emitFinCombos_cost_le (tensorStepBaseIn K N₀ M) (N₀ * N₀) (R * (M * M))
      (tensorStepMkA M T) (fun _ => by simp [tensorStepMkA])
  have h2 : (tensorStepStageB M T).2.1.cost ≤
      (tensorStepStageA M T).2.1.cost + R * (M * M) * (2 * (N₀ * N₀)) := by
    dsimp only [tensorStepStageB]
    exact emitFinCombos_cost_le (tensorStepStageA M T).2.1 (N₀ * N₀) (R * (M * M))
      (tensorStepMkB M T) (fun _ => by simp [tensorStepMkB])
  have h3 : (tensorStepCopies T rec).2.1.cost =
      (tensorStepStageB M T).2.1.cost + R * rec.program.cost := by
    dsimp only [tensorStepCopies]
    exact linkCopies_cost rec (tensorStepStageB M T).2.1 R _
  have h4 : (tensorStepOut T rec).2.1.cost ≤
      (tensorStepCopies T rec).2.1.cost + (N₀ * M) * (N₀ * M) * (2 * R) := by
    dsimp only [tensorStepOut]
    exact emitFinCombos_cost_le (tensorStepCopies T rec).2.1 R ((N₀ * M) * (N₀ * M))
      (tensorStepMkOut T rec) (fun _ => by simp [tensorStepMkOut])
  have hmul_cost : 2 * (R * (M * M)) * (2 * (N₀ * N₀)) =
      R * (M * M) * (2 * (N₀ * N₀)) + R * (M * M) * (2 * (N₀ * N₀)) := by ring
  omega

private def tensorPowDivMatMul {K : Type*} [Field K] {N₀ R : ℕ}
    (T : BilinearMul K N₀ R) : (k : ℕ) → DivMatMul K (N₀ ^ k)
  | 0 => oneByOneDivMatMul K
  | k + 1 => castDivMatMul (by ring : N₀ * N₀ ^ k = N₀ ^ (k + 1))
      (tensorStepDivMatMul T (tensorPowDivMatMul T k))

private lemma tensorPowDivMatMul_bound {K : Type*} [Field K] {N₀ R : ℕ}
    (hN₀ : 1 ≤ N₀) (T : BilinearMul K N₀ R) :
    (k : ℕ) →
      (tensorPowDivMatMul T k).registers ≤ (15 * R * N₀ * N₀ + 3) * (k + 1) * R ^ k ∧
      (tensorPowDivMatMul T k).program.cost ≤ (15 * R * N₀ * N₀ + 3) * (k + 1) * R ^ k
  | 0 => by
    simp only [tensorPowDivMatMul, oneByOneDivMatMul_reg, pow_zero, mul_one]
    exact ⟨Nat.le_add_left 3 _, Nat.le_add_left 1 _⟩
  | k + 1 => by
    have ih := tensorPowDivMatMul_bound hN₀ T k
    have hsqR : N₀ * N₀ ≤ R := bilinearMul_sq_le_rank T
    have hR1 : 1 ≤ R := le_trans (Nat.mul_pos hN₀ hN₀) hsqR
    have hM2 : N₀ ^ k * N₀ ^ k ≤ R ^ k := by
      have h1 : N₀ ^ k * N₀ ^ k = (N₀ * N₀) ^ k := by rw [← mul_pow]
      rw [h1]
      exact Nat.pow_le_pow_left hsqR k
    set C := 15 * R * N₀ * N₀ + 3
    have hstep_reg := tensorStepDivMatMul_reg_le T (tensorPowDivMatMul T k)
    have hstep_cost := tensorStepDivMatMul_cost_le T (tensorPowDivMatMul T k)
    have hpoly_reg : 2 * (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) +
          2 * (R * (N₀ ^ k * N₀ ^ k)) * (1 + 3 * (N₀ * N₀)) +
          (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) * (1 + 3 * R) ≤
        C * R ^ (k + 1) := by
      have ha : 2 * (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) = 2 * (N₀ * N₀) * (N₀ ^ k * N₀ ^ k) := by ring
      have hb : 2 * (R * (N₀ ^ k * N₀ ^ k)) * (1 + 3 * (N₀ * N₀)) ≤
          8 * R * (N₀ * N₀) * (N₀ ^ k * N₀ ^ k) := by
        have h1 : 1 ≤ N₀ * N₀ := Nat.mul_pos hN₀ hN₀
        have h2 : R * (N₀ ^ k * N₀ ^ k) * 1 ≤ R * (N₀ ^ k * N₀ ^ k) * (N₀ * N₀) :=
          Nat.mul_le_mul_left _ h1
        linarith
      have hc : (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) * (1 + 3 * R) ≤
          4 * R * (N₀ * N₀) * (N₀ ^ k * N₀ ^ k) := by
        nlinarith
      have hsum : 2 * (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) +
            2 * (R * (N₀ ^ k * N₀ ^ k)) * (1 + 3 * (N₀ * N₀)) +
            (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) * (1 + 3 * R) ≤
          14 * R * (N₀ * N₀) * R ^ k := by
        have h14 : (2 * (N₀ * N₀) + 8 * R * (N₀ * N₀) + 4 * R * (N₀ * N₀)) * (N₀ ^ k * N₀ ^ k) ≤
            14 * R * (N₀ * N₀) * R ^ k := by
          have hcoef : 2 * (N₀ * N₀) + 8 * R * (N₀ * N₀) + 4 * R * (N₀ * N₀) ≤
              14 * R * (N₀ * N₀) := by nlinarith
          calc (2 * (N₀ * N₀) + 8 * R * (N₀ * N₀) + 4 * R * (N₀ * N₀)) * (N₀ ^ k * N₀ ^ k)
              ≤ (14 * R * (N₀ * N₀)) * (N₀ ^ k * N₀ ^ k) := Nat.mul_le_mul_right _ hcoef
            _ ≤ (14 * R * (N₀ * N₀)) * R ^ k := Nat.mul_le_mul_left _ hM2
        nlinarith
      have hC14 : 14 * (N₀ * N₀) ≤ C := by dsimp only [C]; nlinarith
      calc _ ≤ 14 * R * (N₀ * N₀) * R ^ k := hsum
        _ = (14 * (N₀ * N₀)) * R ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ C * R ^ (k + 1) := Nat.mul_le_mul_right _ hC14
    have hpoly_cost : 2 * (R * (N₀ ^ k * N₀ ^ k)) * (2 * (N₀ * N₀)) +
          (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) * (2 * R) ≤ C * R ^ (k + 1) := by
      have ha : 2 * (R * (N₀ ^ k * N₀ ^ k)) * (2 * (N₀ * N₀)) +
            (N₀ * N₀ ^ k) * (N₀ * N₀ ^ k) * (2 * R) =
          6 * R * (N₀ * N₀) * (N₀ ^ k * N₀ ^ k) := by ring
      have hb : 6 * R * (N₀ * N₀) * (N₀ ^ k * N₀ ^ k) ≤ 6 * R * (N₀ * N₀) * R ^ k :=
        Nat.mul_le_mul_left _ hM2
      have hC6 : 6 * (N₀ * N₀) ≤ C := by dsimp only [C]; nlinarith
      calc _ = 6 * R * (N₀ * N₀) * (N₀ ^ k * N₀ ^ k) := ha
        _ ≤ (6 * (N₀ * N₀)) * R ^ (k + 1) := by rw [pow_succ]; nlinarith
        _ ≤ C * R ^ (k + 1) := Nat.mul_le_mul_right _ hC6
    dsimp only [tensorPowDivMatMul]
    refine ⟨?_, ?_⟩
    · rw [castDivMatMul_reg]
      calc (tensorStepDivMatMul T (tensorPowDivMatMul T k)).registers
          ≤ R * (tensorPowDivMatMul T k).registers + C * R ^ (k + 1) := by omega
        _ ≤ R * (C * (k + 1) * R ^ k) + C * R ^ (k + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left R ih.1) _
        _ = C * (k + 1 + 1) * R ^ (k + 1) := by rw [pow_succ]; ring
    · rw [castDivMatMul_cost]
      calc (tensorStepDivMatMul T (tensorPowDivMatMul T k)).program.cost
          ≤ R * (tensorPowDivMatMul T k).program.cost + C * R ^ (k + 1) := by omega
        _ ≤ R * (C * (k + 1) * R ^ k) + C * R ^ (k + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left R ih.2) _
        _ = C * (k + 1 + 1) * R ^ (k + 1) := by rw [pow_succ]; ring

end RecursiveTensorPower

section FiniteBasisDescentAndLowerBounds

structure DescendState (F I : Type*) (d r : ℕ) where
  regs : ℕ
  prog : DivProgram F I regs
  reg : Fin r → Fin d → Fin regs

private def descendConstStep {F K I : Type*} [Field F] [Field K] [Algebra F K] {d r : ℕ}
    (B : Module.Basis (Fin d) F K) (st : DescendState F I d r) (c : K) :
    DescendState F I d (r + 1) :=
  let prog' := appendFinGates st.prog d fun m => .constant (B.repr c m)
  ⟨st.regs + d, prog',
    Fin.lastCases (fun m => Fin.natAdd st.regs m) (fun j m => Fin.castAdd d (st.reg j m))⟩

private def descendInputStep {F K I : Type*} [Field F] [Field K] [Algebra F K] {d r : ℕ}
    (B : Module.Basis (Fin d) F K) (st : DescendState F I d r) (i : I) :
    DescendState F I d (r + 1) :=
  let p1 := st.prog.snoc (.input i)
  let p2 := appendFinGates p1 d fun m => .constant (B.repr (1 : K) m)
  let p3 := appendFinGates p2 d fun m =>
    .mul (Fin.castAdd d (Fin.last st.regs)) (Fin.natAdd (st.regs + 1) m)
  ⟨st.regs + 1 + d + d, p3,
    Fin.lastCases (fun m => Fin.natAdd (st.regs + 1 + d) m)
      (fun j m => Fin.castAdd d (Fin.castAdd d (Fin.castSucc (st.reg j m))))⟩

private def descendAddStep {F I : Type*} {d r : ℕ}
    (st : DescendState F I d r) (a b : Fin r) : DescendState F I d (r + 1) :=
  let prog' := appendFinGates st.prog d fun m => .add (st.reg a m) (st.reg b m)
  ⟨st.regs + d, prog',
    Fin.lastCases (fun m => Fin.natAdd st.regs m) (fun j m => Fin.castAdd d (st.reg j m))⟩

private def descendSubStep {F I : Type*} {d r : ℕ}
    (st : DescendState F I d r) (a b : Fin r) : DescendState F I d (r + 1) :=
  let prog' := appendFinGates st.prog d fun m => .sub (st.reg a m) (st.reg b m)
  ⟨st.regs + d, prog',
    Fin.lastCases (fun m => Fin.natAdd st.regs m) (fun j m => Fin.castAdd d (st.reg j m))⟩

private noncomputable def descendMulStep {F K I : Type*} [Field F] [Field K] [Algebra F K] {d r : ℕ}
    (B : Module.Basis (Fin d) F K) (st : DescendState F I d r) (a b : Fin r) :
    DescendState F I d (r + 1) :=
  let e : Fin d × Fin d ≃ Fin (d * d) := finProdFinEquiv
  let p1 := appendFinGates st.prog (d * d) fun idx =>
    let (m, n) := e.symm idx
    .mul (st.reg a m) (st.reg b n)
  let combos := emitFinCombos p1 d fun c =>
    (List.finRange (d * d)).map fun idx =>
      let (m, n) := e.symm idx
      (B.repr (B m * B n) c, Fin.natAdd st.regs idx)
  ⟨combos.1, combos.2.1,
    Fin.lastCases combos.2.2.2
      (fun j m => combos.2.2.1 (Fin.castAdd (d * d) (st.reg j m)))⟩

private noncomputable def descendDivProgram {F K I : Type*} [Field F] [Field K] [Algebra F K] {d : ℕ}
    (B : Module.Basis (Fin d) F K) :
    {r : ℕ} → (p : DivProgram K I r) → p.IsDivFree → DescendState F I d r
  | 0, .nil, _ => ⟨0, .nil, Fin.elim0⟩
  | _ + 1, .snoc q g, hqg =>
    let st := descendDivProgram B q hqg.1
    match g with
    | .constant c => descendConstStep B st c
    | .input i => descendInputStep B st i
    | .add a b => descendAddStep st a b
    | .sub a b => descendSubStep st a b
    | .mul a b => descendMulStep B st a b
    | .div a b => absurd rfl (hqg.2 a b)

private lemma descendDivProgram_snoc {F K I : Type*} [Field F] [Field K] [Algebra F K] {d : ℕ}
    (B : Module.Basis (Fin d) F K) {r : ℕ} (q : DivProgram K I r) (g : DivGate K I (Fin r))
    (hqg : (q.snoc g).IsDivFree) :
    descendDivProgram B (q.snoc g) hqg =
      let st := descendDivProgram B q hqg.1
      match g with
      | .constant c => descendConstStep B st c
      | .input i => descendInputStep B st i
      | .add a b => descendAddStep st a b
      | .sub a b => descendSubStep st a b
      | .mul a b => descendMulStep B st a b
      | .div a b => absurd rfl (hqg.2 a b) := rfl

private lemma descendConstStep_spec {F K I : Type*} [Field F] [Field K] [Algebra F K] {d r : ℕ}
    (B : Module.Basis (Fin d) F K) (st : DescendState F I d r) (hst : st.prog.IsDivFree)
    (c : K) :
    (descendConstStep B st c).prog.IsDivFree ∧
    (descendConstStep B st c).prog.cost = st.prog.cost ∧
    (∀ j m, (descendConstStep B st c).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendConstStep B st c).reg j.castSucc m) =
      st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg j m)) ∧
    (∀ m, (descendConstStep B st c).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendConstStep B st c).reg (Fin.last r) m) = MvPolynomial.C (B.repr c m)) := by
  dsimp only [descendConstStep]
  refine ⟨appendFinGates_isDivFree st.prog hst d _ (fun k a b h => by cases h),
    by simpa using appendFinGates_cost_eq st.prog 0 d _ (fun _ => rfl), fun j m => ?_, fun m => ?_⟩
  · rw [Fin.lastCases_castSucc, appendFinGates_evalRing_left]
  · rw [Fin.lastCases_last, appendFinGates_evalRing_right]

private lemma descendInputStep_spec {F K I : Type*} [Field F] [Field K] [Algebra F K] {d r : ℕ}
    (B : Module.Basis (Fin d) F K) (st : DescendState F I d r) (hst : st.prog.IsDivFree)
    (i : I) :
    (descendInputStep B st i).prog.IsDivFree ∧
    (descendInputStep B st i).prog.cost = st.prog.cost + d ∧
    (∀ j m, (descendInputStep B st i).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendInputStep B st i).reg j.castSucc m) =
      st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg j m)) ∧
    (∀ m, (descendInputStep B st i).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendInputStep B st i).reg (Fin.last r) m) =
      MvPolynomial.X i * MvPolynomial.C (B.repr (1 : K) m)) := by
  dsimp only [descendInputStep]
  have hp1 : (st.prog.snoc (.input i)).IsDivFree := ⟨hst, fun _ _ h => by cases h⟩
  have hp2 : (appendFinGates (st.prog.snoc (.input i)) d
      (fun m => DivGate.constant (B.repr (1 : K) m))).IsDivFree :=
    appendFinGates_isDivFree _ hp1 d _ (fun _ _ _ h => by cases h)
  have hp3 : (appendFinGates (appendFinGates (st.prog.snoc (.input i)) d
      (fun m => DivGate.constant (B.repr (1 : K) m))) d
      (fun m => DivGate.mul (Fin.castAdd d (Fin.last st.regs)) (Fin.natAdd (st.regs + 1) m))).IsDivFree :=
    appendFinGates_isDivFree _ hp2 d _ (fun _ _ _ h => by cases h)
  have hcost : (appendFinGates (appendFinGates (st.prog.snoc (.input i)) d
      (fun m => DivGate.constant (B.repr (1 : K) m))) d
      (fun m => DivGate.mul (Fin.castAdd d (Fin.last st.regs)) (Fin.natAdd (st.regs + 1) m))).cost =
      st.prog.cost + d := by
    rw [appendFinGates_cost_eq _ 1 d _ (fun _ => rfl),
      appendFinGates_cost_eq _ 0 d _ (fun _ => rfl)]
    simp [DivProgram.cost, DivGate.cost]
  refine ⟨hp3, hcost, fun j m => ?_, fun m => ?_⟩
  · rw [Fin.lastCases_castSucc, appendFinGates_evalRing_left, appendFinGates_evalRing_left]
    simp [DivProgram.evalRing]
  · rw [Fin.lastCases_last, appendFinGates_evalRing_right]
    dsimp only
    rw [appendFinGates_evalRing_left, appendFinGates_evalRing_right]
    simp [DivProgram.evalRing]

private lemma descendAddStep_spec {F I : Type*} [Field F] {d r : ℕ}
    (st : DescendState F I d r) (hst : st.prog.IsDivFree) (a b : Fin r) :
    (descendAddStep st a b).prog.IsDivFree ∧
    (descendAddStep st a b).prog.cost = st.prog.cost + d ∧
    (∀ j m, (descendAddStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendAddStep st a b).reg j.castSucc m) =
      st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg j m)) ∧
    (∀ m, (descendAddStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendAddStep st a b).reg (Fin.last r) m) =
      st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a m) +
        st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b m)) := by
  dsimp only [descendAddStep]
  refine ⟨appendFinGates_isDivFree st.prog hst d _ (fun _ _ _ h => by cases h),
    by simpa using appendFinGates_cost_eq st.prog 1 d _ (fun _ => rfl), fun j m => ?_, fun m => ?_⟩
  · rw [Fin.lastCases_castSucc, appendFinGates_evalRing_left]
  · rw [Fin.lastCases_last, appendFinGates_evalRing_right]

private lemma descendSubStep_spec {F I : Type*} [Field F] {d r : ℕ}
    (st : DescendState F I d r) (hst : st.prog.IsDivFree) (a b : Fin r) :
    (descendSubStep st a b).prog.IsDivFree ∧
    (descendSubStep st a b).prog.cost = st.prog.cost + d ∧
    (∀ j m, (descendSubStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendSubStep st a b).reg j.castSucc m) =
      st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg j m)) ∧
    (∀ m, (descendSubStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendSubStep st a b).reg (Fin.last r) m) =
      st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a m) -
        st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b m)) := by
  dsimp only [descendSubStep]
  refine ⟨appendFinGates_isDivFree st.prog hst d _ (fun _ _ _ h => by cases h),
    by simpa using appendFinGates_cost_eq st.prog 1 d _ (fun _ => rfl), fun j m => ?_, fun m => ?_⟩
  · rw [Fin.lastCases_castSucc, appendFinGates_evalRing_left]
  · rw [Fin.lastCases_last, appendFinGates_evalRing_right]

private lemma descendMulStep_spec {F K I : Type*} [Field F] [Field K] [Algebra F K] {d r : ℕ}
    (B : Module.Basis (Fin d) F K) (st : DescendState F I d r) (hst : st.prog.IsDivFree)
    (a b : Fin r) :
    (descendMulStep B st a b).prog.IsDivFree ∧
    (descendMulStep B st a b).prog.cost ≤ st.prog.cost + (2 * d * d * d + d * d) ∧
    (∀ j m, (descendMulStep B st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendMulStep B st a b).reg j.castSucc m) =
      st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg j m)) ∧
    (∀ c, (descendMulStep B st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
        ((descendMulStep B st a b).reg (Fin.last r) c) =
      ∑ m : Fin d, ∑ n : Fin d, MvPolynomial.C (B.repr (B m * B n) c) *
        (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a m) *
         st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b n))) := by
  dsimp only [descendMulStep]
  let p1 := appendFinGates st.prog (d * d) fun idx =>
    let (m, n) := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).symm idx
    DivGate.mul (st.reg a m) (st.reg b n)
  let mk : Fin d → List (F × Fin (st.regs + d * d)) := fun c =>
    (List.finRange (d * d)).map fun idx =>
      let (m, n) := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d)).symm idx
      (B.repr (B m * B n) c, Fin.natAdd st.regs idx)
  have hp1 : p1.IsDivFree :=
    appendFinGates_isDivFree st.prog hst (d * d) _ (fun _ _ _ h => by cases h)
  have hcomb_df := emitFinCombos_isDivFree p1 hp1 d mk
  have hc1 : p1.cost = st.prog.cost + 1 * (d * d) :=
    appendFinGates_cost_eq st.prog 1 (d * d) _ (fun _ => rfl)
  have hc2 : (emitFinCombos p1 d mk).2.1.cost ≤ p1.cost + d * (2 * (d * d)) :=
    emitFinCombos_cost_le p1 (d * d) d mk (fun _ => by simp [mk])
  have hcost : (emitFinCombos p1 d mk).2.1.cost ≤ st.prog.cost + (2 * d * d * d + d * d) := by
    have : d * (2 * (d * d)) = 2 * d * d * d := by ring
    omega
  refine ⟨hcomb_df, hcost, fun j m => ?_, fun c => ?_⟩
  · rw [Fin.lastCases_castSucc, emitFinCombos_evalRing_old, appendFinGates_evalRing_left]
  · rw [Fin.lastCases_last, emitFinCombos_evalRing (MvPolynomial.C : F →+* MvPolynomial I F) MvPolynomial.X]
    dsimp only [mk]
    rw [List.map_map, ← sum_fin_eq_list_map]
    simp only [Function.comp_apply, appendFinGates_evalRing_right]
    exact (Fintype.sum_equiv (finProdFinEquiv : Fin d × Fin d ≃ Fin (d * d))
      (fun p => MvPolynomial.C (B.repr (B p.1 * B p.2) c) *
        (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a p.1) *
          st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b p.2)))
      (fun idx => MvPolynomial.C (B.repr (B (finProdFinEquiv.symm idx).1 * B (finProdFinEquiv.symm idx).2) c) *
        (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a (finProdFinEquiv.symm idx).1) *
          st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b (finProdFinEquiv.symm idx).2)))
      fun p => by simp).symm.trans (Fintype.sum_prod_type _)

private lemma descendDivProgram_spec {F K I : Type*} [Field F] [Field K] [Algebra F K] {d : ℕ}
    (B : Module.Basis (Fin d) F K) :
    {r : ℕ} → (p : DivProgram K I r) → (hp : p.IsDivFree) →
      let st := descendDivProgram B p hp
      st.prog.IsDivFree ∧
      st.prog.cost ≤ (2 * d * d * d + d * d + d) * r ∧
      ∀ u : Fin r,
        p.evalRing MvPolynomial.C MvPolynomial.X u =
          ∑ m : Fin d, MvPolynomial.C (B m) *
            MvPolynomial.map (algebraMap F K)
              (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg u m))
  | 0, .nil, _ => ⟨trivial, le_rfl, fun u => Fin.elim0 u⟩
  | r + 1, .snoc q g, hqg => by
    have hmul_step : (2 * d * d * d + d * d + d) * (r + 1) =
        (2 * d * d * d + d * d + d) * r + (2 * d * d * d + d * d + d) := by ring
    have hconst_sum : ∀ c : K, (MvPolynomial.C c : MvPolynomial I K) =
        ∑ m : Fin d, MvPolynomial.C (B m) *
          MvPolynomial.map (algebraMap F K) (MvPolynomial.C (B.repr c m)) := fun c => by
      have hterm : ∀ m : Fin d, (MvPolynomial.C (B m) : MvPolynomial I K) *
            MvPolynomial.map (algebraMap F K) (MvPolynomial.C (B.repr c m)) =
          MvPolynomial.C (B.repr c m • B m) := fun m => by
        rw [MvPolynomial.map_C, ← MvPolynomial.C_mul, Algebra.smul_def, mul_comm]
      simp_rw [hterm, ← map_sum, Module.Basis.sum_repr]
    cases g with
    | constant c =>
      have ih := descendDivProgram_spec B q hqg.1
      let st := descendDivProgram B q hqg.1
      have ih_df : st.prog.IsDivFree := ih.1
      have ih_cost : st.prog.cost ≤ (2 * d * d * d + d * d + d) * r := ih.2.1
      have ih_eval : ∀ u : Fin r, q.evalRing MvPolynomial.C MvPolynomial.X u =
          ∑ m : Fin d, MvPolynomial.C (B m) *
            MvPolynomial.map (algebraMap F K) (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg u m)) :=
        ih.2.2
      have hs := descendConstStep_spec B st ih_df c
      refine ⟨?_, ?_, fun u => Fin.lastCases ?_ (fun j => ?_) u⟩
      · rw [descendDivProgram_snoc]; dsimp only; exact hs.1
      · rw [descendDivProgram_snoc]; dsimp only; change (descendConstStep B st c).prog.cost ≤ _
        rw [hs.2.1]; omega
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_last]
        change _ = ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
          ((descendConstStep B st c).prog.evalRing MvPolynomial.C MvPolynomial.X
            ((descendConstStep B st c).reg (Fin.last r) m))
        simp_rw [hs.2.2.2]
        exact hconst_sum c
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_castSucc]
        change q.evalRing MvPolynomial.C MvPolynomial.X j =
          ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
            ((descendConstStep B st c).prog.evalRing MvPolynomial.C MvPolynomial.X
              ((descendConstStep B st c).reg j.castSucc m))
        simp_rw [hs.2.2.1 j]
        exact ih_eval j
    | input i =>
      have ih := descendDivProgram_spec B q hqg.1
      let st := descendDivProgram B q hqg.1
      have ih_df : st.prog.IsDivFree := ih.1
      have ih_cost : st.prog.cost ≤ (2 * d * d * d + d * d + d) * r := ih.2.1
      have ih_eval : ∀ u : Fin r, q.evalRing MvPolynomial.C MvPolynomial.X u =
          ∑ m : Fin d, MvPolynomial.C (B m) *
            MvPolynomial.map (algebraMap F K) (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg u m)) :=
        ih.2.2
      have hs := descendInputStep_spec B st ih_df i
      refine ⟨?_, ?_, fun u => Fin.lastCases ?_ (fun j => ?_) u⟩
      · rw [descendDivProgram_snoc]; dsimp only; exact hs.1
      · rw [descendDivProgram_snoc]; dsimp only; change (descendInputStep B st i).prog.cost ≤ _
        rw [hs.2.1]; omega
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_last]
        change _ = ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
          ((descendInputStep B st i).prog.evalRing MvPolynomial.C MvPolynomial.X
            ((descendInputStep B st i).reg (Fin.last r) m))
        simp_rw [hs.2.2.2, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
        have hsum1 : (∑ m : Fin d, MvPolynomial.C (B m) *
              (MvPolynomial.X i * MvPolynomial.C (algebraMap F K (B.repr (1 : K) m)))) =
            MvPolynomial.X i * ∑ m : Fin d, MvPolynomial.C (B m) *
              MvPolynomial.map (algebraMap F K) (MvPolynomial.C (B.repr (1 : K) m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by simp only [MvPolynomial.map_C]; ring
        rw [hsum1, ← hconst_sum 1, map_one, mul_one]
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_castSucc]
        change q.evalRing MvPolynomial.C MvPolynomial.X j =
          ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
            ((descendInputStep B st i).prog.evalRing MvPolynomial.C MvPolynomial.X
              ((descendInputStep B st i).reg j.castSucc m))
        simp_rw [hs.2.2.1 j]
        exact ih_eval j
    | add a b =>
      have ih := descendDivProgram_spec B q hqg.1
      let st := descendDivProgram B q hqg.1
      have ih_df : st.prog.IsDivFree := ih.1
      have ih_cost : st.prog.cost ≤ (2 * d * d * d + d * d + d) * r := ih.2.1
      have ih_eval : ∀ u : Fin r, q.evalRing MvPolynomial.C MvPolynomial.X u =
          ∑ m : Fin d, MvPolynomial.C (B m) *
            MvPolynomial.map (algebraMap F K) (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg u m)) :=
        ih.2.2
      have hs := descendAddStep_spec st ih_df a b
      refine ⟨?_, ?_, fun u => Fin.lastCases ?_ (fun j => ?_) u⟩
      · rw [descendDivProgram_snoc]; dsimp only; exact hs.1
      · rw [descendDivProgram_snoc]; dsimp only; change (descendAddStep st a b).prog.cost ≤ _
        rw [hs.2.1]; omega
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_last, ih_eval a, ih_eval b]
        change _ = ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
          ((descendAddStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
            ((descendAddStep st a b).reg (Fin.last r) m))
        simp_rw [hs.2.2.2, map_add, mul_add, Finset.sum_add_distrib]
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_castSucc]
        change q.evalRing MvPolynomial.C MvPolynomial.X j =
          ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
            ((descendAddStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
              ((descendAddStep st a b).reg j.castSucc m))
        simp_rw [hs.2.2.1 j]
        exact ih_eval j
    | sub a b =>
      have ih := descendDivProgram_spec B q hqg.1
      let st := descendDivProgram B q hqg.1
      have ih_df : st.prog.IsDivFree := ih.1
      have ih_cost : st.prog.cost ≤ (2 * d * d * d + d * d + d) * r := ih.2.1
      have ih_eval : ∀ u : Fin r, q.evalRing MvPolynomial.C MvPolynomial.X u =
          ∑ m : Fin d, MvPolynomial.C (B m) *
            MvPolynomial.map (algebraMap F K) (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg u m)) :=
        ih.2.2
      have hs := descendSubStep_spec st ih_df a b
      refine ⟨?_, ?_, fun u => Fin.lastCases ?_ (fun j => ?_) u⟩
      · rw [descendDivProgram_snoc]; dsimp only; exact hs.1
      · rw [descendDivProgram_snoc]; dsimp only; change (descendSubStep st a b).prog.cost ≤ _
        rw [hs.2.1]; omega
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_last, ih_eval a, ih_eval b]
        change _ = ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
          ((descendSubStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
            ((descendSubStep st a b).reg (Fin.last r) m))
        simp_rw [hs.2.2.2, map_sub, mul_sub, Finset.sum_sub_distrib]
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_castSucc]
        change q.evalRing MvPolynomial.C MvPolynomial.X j =
          ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
            ((descendSubStep st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
              ((descendSubStep st a b).reg j.castSucc m))
        simp_rw [hs.2.2.1 j]
        exact ih_eval j
    | mul a b =>
      have ih := descendDivProgram_spec B q hqg.1
      let st := descendDivProgram B q hqg.1
      have ih_df : st.prog.IsDivFree := ih.1
      have ih_cost : st.prog.cost ≤ (2 * d * d * d + d * d + d) * r := ih.2.1
      have ih_eval : ∀ u : Fin r, q.evalRing MvPolynomial.C MvPolynomial.X u =
          ∑ m : Fin d, MvPolynomial.C (B m) *
            MvPolynomial.map (algebraMap F K) (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg u m)) :=
        ih.2.2
      have hs := descendMulStep_spec B st ih_df a b
      refine ⟨?_, ?_, fun u => Fin.lastCases ?_ (fun j => ?_) u⟩
      · rw [descendDivProgram_snoc]; dsimp only; exact hs.1
      · rw [descendDivProgram_snoc]; dsimp only; change (descendMulStep B st a b).prog.cost ≤ _
        have hsc := hs.2.1; omega
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_last, ih_eval a, ih_eval b]
        change _ = ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
          ((descendMulStep B st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
            ((descendMulStep B st a b).reg (Fin.last r) m))
        simp_rw [hs.2.2.2, map_sum, map_mul, MvPolynomial.map_C]
        rw [Finset.sum_mul]
        have hlhs : (∑ m : Fin d,
              (MvPolynomial.C (B m) *
                MvPolynomial.map (algebraMap F K)
                  (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a m))) *
              ∑ n : Fin d, MvPolynomial.C (B n) *
                MvPolynomial.map (algebraMap F K)
                  (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b n))) =
            ∑ m : Fin d, ∑ n : Fin d,
              MvPolynomial.C (B m * B n) *
                (MvPolynomial.map (algebraMap F K)
                    (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a m)) *
                  MvPolynomial.map (algebraMap F K)
                    (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b n))) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [map_mul]
          ring
        have hrhs : (∑ c : Fin d, MvPolynomial.C (B c) *
              ∑ m : Fin d, ∑ n : Fin d,
                MvPolynomial.C ((algebraMap F K) (B.repr (B m * B n) c)) *
                  (MvPolynomial.map (algebraMap F K)
                      (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a m)) *
                    MvPolynomial.map (algebraMap F K)
                      (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b n)))) =
            ∑ m : Fin d, ∑ n : Fin d,
              (∑ c : Fin d, MvPolynomial.C (B c) *
                MvPolynomial.map (algebraMap F K) (MvPolynomial.C (B.repr (B m * B n) c))) *
                (MvPolynomial.map (algebraMap F K)
                    (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg a m)) *
                  MvPolynomial.map (algebraMap F K)
                    (st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg b n))) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [MvPolynomial.map_C]
          ring
        rw [hlhs, hrhs]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [← hconst_sum (B m * B n)]
      · rw [descendDivProgram_snoc]; dsimp only; dsimp only [DivProgram.evalRing]
        rw [Fin.lastCases_castSucc]
        change q.evalRing MvPolynomial.C MvPolynomial.X j =
          ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K)
            ((descendMulStep B st a b).prog.evalRing MvPolynomial.C MvPolynomial.X
              ((descendMulStep B st a b).reg j.castSucc m))
        simp_rw [hs.2.2.1 j]
        exact ih_eval j
    | div a b => exact absurd rfl (hqg.2 a b)

private lemma basis_coeff_extract {F K I : Type*} [Field F] [Field K] [Algebra F K] {d : ℕ}
    (B : Module.Basis (Fin d) F K) (P : MvPolynomial I F) (Q : Fin d → MvPolynomial I F)
    (heq : MvPolynomial.map (algebraMap F K) P =
      ∑ m : Fin d, MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K) (Q m))
    (m₀ : Fin d) :
    Q m₀ = MvPolynomial.C (B.repr 1 m₀) * P := by
  ext α
  have hcoeff := congrArg (fun R : MvPolynomial I K => R.coeff α) heq
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum] at hcoeff
  have hlhs : algebraMap F K (P.coeff α) =
      ∑ m : Fin d, (P.coeff α * B.repr 1 m) • B m := by
    calc algebraMap F K (P.coeff α)
        = P.coeff α • (1 : K) := by rw [Algebra.smul_def, mul_one]
      _ = P.coeff α • ∑ m : Fin d, B.repr 1 m • B m := by rw [B.sum_repr 1]
      _ = ∑ m : Fin d, (P.coeff α * B.repr 1 m) • B m := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [smul_smul]
  have hrhs : (∑ m : Fin d, (MvPolynomial.C (B m) * MvPolynomial.map (algebraMap F K) (Q m)).coeff α) =
      ∑ m : Fin d, (Q m).coeff α • B m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Algebra.smul_def, mul_comm]
  rw [hlhs, hrhs] at hcoeff
  have hrepr := congrArg (fun x : K => B.repr x m₀) hcoeff
  simp [map_sum, map_smul, B.repr_self, Finsupp.single_apply] at hrepr
  rw [MvPolynomial.coeff_C_mul, mul_comm]
  exact hrepr.symm

private lemma descendDivMatMul {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {M : ℕ} (rec : DivMatMul K M) :
    ∃ (P : OAI.MatrixAlgorithm F M M M),
      OAI.FormalCorrect P ∧
      P.cost ≤ (2 * (Module.finrank F K) ^ 3 + (Module.finrank F K) ^ 2 + Module.finrank F K) *
        rec.registers + 2 * M * M := by
  let d := Module.finrank F K
  let B := Module.finBasis F K
  have hd_pos : 0 < d := Module.finrank_pos
  have hex : ∃ m₀ : Fin d, B.repr (1 : K) m₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = ∑ m : Fin d, B.repr (1 : K) m • B m := (B.sum_repr 1).symm
        _ = 0 := Finset.sum_eq_zero fun m _ => by simp [h0 m]
    exact one_ne_zero h1
  obtain ⟨m₀, hm₀⟩ := hex
  let st := descendDivProgram B rec.program rec.divFree
  have hst := descendDivProgram_spec B rec.program rec.divFree
  let eOut : Fin M × Fin M ≃ Fin (M * M) := finProdFinEquiv
  let mkScale : Fin (M * M) → List (F × Fin st.regs) := fun idx =>
    let (i, k) := eOut.symm idx
    [((B.repr (1 : K) m₀)⁻¹, st.reg (rec.output i k) m₀)]
  let scaled := emitFinCombos st.prog (M * M) mkScale
  let P : OAI.MatrixAlgorithm F M M M :=
    matrixAlgorithmOfDiv scaled.2.1 (emitFinCombos_isDivFree st.prog hst.1 _ _)
      fun i k => scaled.2.2.2 (eOut (i, k))
  refine ⟨P, ?_, ?_⟩
  · refine matrixAlgorithmOfDiv_correct scaled.2.1 _ _ fun i k => ?_
    rw [emitFinCombos_evalRing (MvPolynomial.C : F →+* MvPolynomial _ F) MvPolynomial.X]
    simp only [mkScale, Equiv.symm_apply_apply, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hrec_K := rec.correct i k
    let targetP : MvPolynomial (OAI.MatrixInput M M M) F :=
      ∑ m : Fin M, MvPolynomial.X (.inl (i, m)) * MvPolynomial.X (.inr (m, k))
    have hmapP : MvPolynomial.map (algebraMap F K) targetP =
        rec.program.evalRing MvPolynomial.C MvPolynomial.X (rec.output i k) := by
      rw [hrec_K]
      simp [targetP]
    rw [hst.2.2 (rec.output i k)] at hmapP
    have hQ := basis_coeff_extract B targetP
      (fun m => st.prog.evalRing MvPolynomial.C MvPolynomial.X (st.reg (rec.output i k) m))
      hmapP m₀
    rw [hQ, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hm₀, map_one, one_mul]
  · rw [matrixAlgorithmOfDiv_cost]
    have hsc : (emitFinCombos st.prog (M * M) mkScale).2.1.cost ≤ st.prog.cost + M * M * (2 * 1) :=
      emitFinCombos_cost_le st.prog 1 (M * M) mkScale (fun _ => by simp [mkScale])
    have hst_cost : st.prog.cost ≤
        (2 * (Module.finrank F K) ^ 3 + (Module.finrank F K) ^ 2 + Module.finrank F K) *
          rec.registers := by
      calc st.prog.cost
          ≤ (2 * Module.finrank F K * Module.finrank F K * Module.finrank F K +
              Module.finrank F K * Module.finrank F K + Module.finrank F K) * rec.registers :=
            hst.2.1
        _ = (2 * (Module.finrank F K) ^ 3 + (Module.finrank F K) ^ 2 + Module.finrank F K) *
              rec.registers := by ring
    have h2M : M * M * (2 * 1) = 2 * M * M := by ring
    change (emitFinCombos st.prog (M * M) mkScale).2.1.cost ≤ _
    omega

private def padMatMulLink {F : Type*} [Zero F] {M N : ℕ} :
    OAI.MatrixInput M M M → F ⊕ (OAI.MatrixInput N N N ⊕ Fin 0)
  | .inl (i, j) =>
    if hi : i.val < N then
      if hj : j.val < N then .inr (.inl (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩)))
      else .inl 0
    else .inl 0
  | .inr (i, j) =>
    if hi : i.val < N then
      if hj : j.val < N then .inr (.inl (.inr (⟨i.val, hi⟩, ⟨j.val, hj⟩)))
      else .inl 0
    else .inl 0

private lemma formalAlgorithm_restrict_le {F : Type*} [Field F] {M N : ℕ} (hNM : N ≤ M)
    (P : OAI.MatrixAlgorithm F M M M) (hP : OAI.FormalCorrect P) :
    ∃ Q : OAI.MatrixAlgorithm F N N N, OAI.FormalCorrect Q ∧ Q.cost ≤ P.cost := by
  let pDiv := ofOAIProgram P.program
  have hpDiv := ofOAIProgram_isDivFree P.program
  let linked := linkProgram (DivProgram.nil (F := F) (Input := OAI.MatrixInput N N N))
    (padMatMulLink (M := M) (N := N)) pDiv
  have hlinked_df : linked.IsDivFree :=
    linkProgram_isDivFree _ (by trivial : (DivProgram.nil : DivProgram F (OAI.MatrixInput N N N) 0).IsDivFree)
      _ pDiv hpDiv
  refine ⟨matrixAlgorithmOfDiv linked hlinked_df
      (fun i k => linkRef 0 (padMatMulLink (M := M) (N := N)) pDiv
        (P.output (Fin.castLE hNM i) (Fin.castLE hNM k)).rev),
    matrixAlgorithmOfDiv_correct linked hlinked_df _ fun i k => ?_, ?_⟩
  · dsimp only [linked]
    rw [evalRing_linkProgram_linkRef _ _ _ _ _ hpDiv]
    have hpol := evalRing_mvpoly_subst (MvPolynomial.C : F →+* MvPolynomial _ F)
      (evalLinkRing MvPolynomial.C MvPolynomial.X DivProgram.nil (padMatMulLink (M := M) (N := N)))
      pDiv (P.output (Fin.castLE hNM i) (Fin.castLE hNM k)).rev
    rw [hpol]
    have hpDiv_eq : pDiv.evalRing MvPolynomial.C MvPolynomial.X
        (P.output (Fin.castLE hNM i) (Fin.castLE hNM k)).rev =
        OAI.registerPolynomial P.program (P.output (Fin.castLE hNM i) (Fin.castLE hNM k)) := by
      apply IsFractionRing.injective (MvPolynomial (OAI.MatrixInput M M M) F)
        (RatFunc F (OAI.MatrixInput M M M))
      have heval := ofOAIProgram_eval (genericScalar (F := F) (I := OAI.MatrixInput M M M))
        (genericInput (F := F) (I := OAI.MatrixInput M M M))
        P.program (P.output (Fin.castLE hNM i) (Fin.castLE hNM k))
      rw [DivProgram.eval_eq_evalRing _ _ pDiv hpDiv] at heval
      have hmap := evalRing_map
        (algebraMap (MvPolynomial (OAI.MatrixInput M M M) F) (RatFunc F (OAI.MatrixInput M M M)))
        MvPolynomial.C MvPolynomial.X pDiv
        (P.output (Fin.castLE hNM i) (Fin.castLE hNM k)).rev
      have hc : (algebraMap (MvPolynomial (OAI.MatrixInput M M M) F)
            (RatFunc F (OAI.MatrixInput M M M)) ∘ MvPolynomial.C) = genericScalar := rfl
      have hx : (algebraMap (MvPolynomial (OAI.MatrixInput M M M) F)
            (RatFunc F (OAI.MatrixInput M M M)) ∘ MvPolynomial.X) = genericInput := rfl
      rw [hc, hx] at hmap
      rw [← hmap, heval]
      change (MvPolynomial.eval₂Hom genericScalar genericInput) _ =
        (algebraMap (MvPolynomial (OAI.MatrixInput M M M) F) (RatFunc F (OAI.MatrixInput M M M))) _
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c; simp [genericScalar]
      · intro z; simp [genericInput]
    rw [hpDiv_eq, hP (Fin.castLE hNM i) (Fin.castLE hNM k), map_sum]
    have hterm : ∀ m : Fin M,
        (MvPolynomial.eval₂Hom (MvPolynomial.C : F →+* MvPolynomial (OAI.MatrixInput N N N) F)
            (evalLinkRing MvPolynomial.C MvPolynomial.X DivProgram.nil (padMatMulLink (M := M) (N := N))))
          ((MvPolynomial.X (Sum.inl (Fin.castLE hNM i, m)) : MvPolynomial (OAI.MatrixInput M M M) F) *
            (MvPolynomial.X (Sum.inr (m, Fin.castLE hNM k)) : MvPolynomial (OAI.MatrixInput M M M) F)) =
        if hm : m.val < N then
          MvPolynomial.X (Sum.inl (i, ⟨m.val, hm⟩) : OAI.MatrixInput N N N) *
            MvPolynomial.X (Sum.inr (⟨m.val, hm⟩, k) : OAI.MatrixInput N N N)
        else 0 := fun m => by
      rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      dsimp only [evalLinkRing, padMatMulLink]
      simp only [Fin.val_castLE, i.isLt, k.isLt, ↓reduceDIte]
      by_cases hm : m.val < N
      · simp only [hm, ↓reduceDIte]
      · simp only [hm, ↓reduceDIte, map_zero, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun x _ => ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a b _ _ hab; exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin N → ℕ) hab))
    · intro j _; exact ⟨⟨Fin.castLE hNM j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩,
        Finset.mem_univ _, rfl⟩
    · intro x _; rfl
  · rw [matrixAlgorithmOfDiv_cost]
    dsimp only [linked]
    rw [linkProgram_cost, ofOAIProgram_cost]
    simp [DivProgram.cost, OAI.MatrixAlgorithm.cost]

private lemma formalAdmissible_of_bilinearMul {F K : Type u} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] {N₀ R : ℕ} (hN₀ : 2 ≤ N₀) (T : BilinearMul K N₀ R)
    {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 < δ) (hR : (R : ℝ) ≤ (N₀ : ℝ) ^ (τ + 2 * δ)) :
    OAI.FormalAdmissibleExponent F 1 1 1 (τ + 4 * δ) := by
  classical
  intro ε hε
  let d := Module.finrank F K
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 1 < N₀)
  let α : ℝ := (N₀ : ℝ) ^ δ - 1
  have hpow_gt1 : (1 : ℝ) < (N₀ : ℝ) ^ δ := Real.one_lt_rpow hN₀_gt1 hδ
  have hα : 0 < α := sub_pos.mpr hpow_gt1
  let C_poly : ℝ := ((2 * d ^ 3 + d ^ 2 + d : ℕ) : ℝ) * ((15 * R * N₀ * N₀ + 3 : ℕ) : ℝ) + 2
  let C_final : ℝ := C_poly * (1 + 1 / α) * (N₀ : ℝ) ^ (τ + 3 * δ)
  have hC_poly_pos : 0 < C_poly := by positivity
  have hC_final_pos : 0 < C_final := by positivity
  refine ⟨C_final, hC_final_pos, fun N hN1 => ?_⟩
  have hpow_ex : ∃ k : ℕ, N ≤ N₀ ^ k := ⟨N, le_of_lt (Nat.lt_pow_self (by omega : 1 < N₀))⟩
  let k := Nat.find hpow_ex
  have hk_ge : N ≤ N₀ ^ k := Nat.find_spec hpow_ex
  have hk_upper : N₀ ^ k ≤ N₀ * N := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero]
      nlinarith
    · have hlt : N₀ ^ (k - 1) < N := Nat.lt_of_not_le (Nat.find_min hpow_ex (by omega))
      calc N₀ ^ k = N₀ ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hkpos]
        _ = N₀ ^ (k - 1) * N₀ := Nat.pow_succ _ _
        _ = N₀ * N₀ ^ (k - 1) := mul_comm _ _
        _ ≤ N₀ * N := Nat.mul_le_mul_left N₀ hlt.le
  let recK := tensorPowDivMatMul T k
  have hrecK := tensorPowDivMatMul_bound (by omega : 1 ≤ N₀) T k
  obtain ⟨P_M, hP_M_corr, hP_M_cost⟩ := descendDivMatMul (F := F) recK
  obtain ⟨P_N, hP_N_corr, hP_N_cost⟩ := formalAlgorithm_restrict_le hk_ge P_M hP_M_corr
  have hw1 : OAI.wireDimension N 1 = N := by simpa using wireDimension_nat N 1
  refine ⟨castMatrixAlgorithm hw1.symm hw1.symm hw1.symm P_N,
    castMatrixAlgorithm_correct hw1.symm hw1.symm hw1.symm P_N hP_N_corr, ?_⟩
  rw [castMatrixAlgorithm_cost]
  have hsqR : N₀ * N₀ ≤ R := bilinearMul_sq_le_rank T
  have hcost_R : (P_N.cost : ℝ) ≤ C_poly * ((k : ℝ) + 1) * (R : ℝ) ^ k := by
    have h1R : (P_N.cost : ℝ) ≤ ((2 * d ^ 3 + d ^ 2 + d : ℕ) : ℝ) * (recK.registers : ℝ) +
        2 * ((N₀ ^ k * N₀ ^ k : ℕ) : ℝ) := by
      exact_mod_cast (show P_N.cost ≤ (2 * d ^ 3 + d ^ 2 + d) * recK.registers + 2 * (N₀ ^ k * N₀ ^ k) by
        linarith [hP_N_cost, hP_M_cost])
    have h2R : (recK.registers : ℝ) ≤ ((15 * R * N₀ * N₀ + 3 : ℕ) : ℝ) * ((k : ℝ) + 1) * (R : ℝ) ^ k := by
      exact_mod_cast hrecK.1
    have hM2R : ((N₀ ^ k * N₀ ^ k : ℕ) : ℝ) ≤ (R : ℝ) ^ k := by
      have : N₀ ^ k * N₀ ^ k ≤ R ^ k := by rw [← mul_pow]; exact Nat.pow_le_pow_left hsqR k
      exact_mod_cast this
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k by positivity]
    have hRk_nonneg : 0 ≤ (R : ℝ) ^ k := by positivity
    calc (P_N.cost : ℝ) ≤ ((2 * d ^ 3 + d ^ 2 + d : ℕ) : ℝ) *
            (((15 * R * N₀ * N₀ + 3 : ℕ) : ℝ) * ((k : ℝ) + 1) * (R : ℝ) ^ k) + 2 * (R : ℝ) ^ k := by
          have := mul_le_mul_of_nonneg_left h2R (by positivity : 0 ≤ ((2 * d ^ 3 + d ^ 2 + d : ℕ) : ℝ))
          linarith
      _ ≤ ((2 * d ^ 3 + d ^ 2 + d : ℕ) : ℝ) * ((15 * R * N₀ * N₀ + 3 : ℕ) : ℝ) *
            ((k : ℝ) + 1) * (R : ℝ) ^ k + 2 * ((k : ℝ) + 1) * (R : ℝ) ^ k := by
          have : 2 * (R : ℝ) ^ k ≤ 2 * ((k : ℝ) + 1) * (R : ℝ) ^ k := by
            have := mul_le_mul_of_nonneg_right hk1_ge hRk_nonneg
            linarith
          linarith
      _ = C_poly * ((k : ℝ) + 1) * (R : ℝ) ^ k := by dsimp only [C_poly]; ring
  have hk_bern : (k : ℝ) + 1 ≤ (1 + 1 / α) * (N₀ : ℝ) ^ (δ * (k : ℝ)) := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ α) k
    have h1a : 1 + (k : ℝ) * α ≤ (N₀ : ℝ) ^ (δ * (k : ℝ)) := by
      calc 1 + (k : ℝ) * α ≤ (1 + α) ^ k := hbern
        _ = ((N₀ : ℝ) ^ δ) ^ k := by simp [α]
        _ = (N₀ : ℝ) ^ (δ * (k : ℝ)) := by
            rw [← Real.rpow_natCast ((N₀ : ℝ) ^ δ) k, ← Real.rpow_mul hN₀_pos.le]
    have hmul : (k : ℝ) + 1 ≤ (1 + 1 / α) * (1 + (k : ℝ) * α) := by
      have heq : (1 + 1 / α) * (1 + (k : ℝ) * α) = 1 + (k : ℝ) * α + 1 / α + (k : ℝ) := by
        field_simp
        ring
      rw [heq]
      linarith [show (0 : ℝ) ≤ (k : ℝ) * α by positivity, show (0 : ℝ) < 1 / α by positivity]
    exact hmul.trans (mul_le_mul_of_nonneg_left h1a (by positivity))
  have hRk_rpow : (R : ℝ) ^ k ≤ (N₀ : ℝ) ^ ((τ + 2 * δ) * (k : ℝ)) := by
    calc (R : ℝ) ^ k ≤ ((N₀ : ℝ) ^ (τ + 2 * δ)) ^ k := pow_le_pow_left₀ (by positivity) hR k
      _ = (N₀ : ℝ) ^ ((τ + 2 * δ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast ((N₀ : ℝ) ^ (τ + 2 * δ)) k, ← Real.rpow_mul hN₀_pos.le]
  have hprod_rpow : ((k : ℝ) + 1) * (R : ℝ) ^ k ≤
      (1 + 1 / α) * ((N₀ : ℝ) ^ (k : ℝ)) ^ (τ + 3 * δ) := by
    calc ((k : ℝ) + 1) * (R : ℝ) ^ k
        ≤ ((1 + 1 / α) * (N₀ : ℝ) ^ (δ * (k : ℝ))) * (N₀ : ℝ) ^ ((τ + 2 * δ) * (k : ℝ)) :=
          mul_le_mul hk_bern hRk_rpow (by positivity) (by positivity)
      _ = (1 + 1 / α) * ((N₀ : ℝ) ^ (δ * (k : ℝ)) * (N₀ : ℝ) ^ ((τ + 2 * δ) * (k : ℝ))) := by ring
      _ = (1 + 1 / α) * (N₀ : ℝ) ^ ((τ + 3 * δ) * (k : ℝ)) := by
          rw [← Real.rpow_add hN₀_pos]
          congr 2
          ring
      _ = (1 + 1 / α) * ((N₀ : ℝ) ^ (k : ℝ)) ^ (τ + 3 * δ) := by
          rw [← Real.rpow_mul hN₀_pos.le, mul_comm (τ + 3 * δ) (k : ℝ)]
  have hNk_rpow : ((N₀ : ℝ) ^ (k : ℝ)) ^ (τ + 3 * δ) ≤
      (N₀ : ℝ) ^ (τ + 3 * δ) * (N : ℝ) ^ (τ + 4 * δ + ε) := by
    have hNk_le : (N₀ : ℝ) ^ (k : ℝ) ≤ (N₀ : ℝ) * (N : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hk_upper
    have h1 : ((N₀ : ℝ) ^ (k : ℝ)) ^ (τ + 3 * δ) ≤ ((N₀ : ℝ) * (N : ℝ)) ^ (τ + 3 * δ) :=
      Real.rpow_le_rpow (by positivity) hNk_le (by linarith)
    rw [Real.mul_rpow hN₀_pos.le (by positivity)] at h1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h2 : (N : ℝ) ^ (τ + 3 * δ) ≤ (N : ℝ) ^ (τ + 4 * δ + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc (P_N.cost : ℝ) ≤ C_poly * ((k : ℝ) + 1) * (R : ℝ) ^ k := hcost_R
    _ = C_poly * (((k : ℝ) + 1) * (R : ℝ) ^ k) := by ring
    _ ≤ C_poly * ((1 + 1 / α) * ((N₀ : ℝ) ^ (k : ℝ)) ^ (τ + 3 * δ)) :=
        mul_le_mul_of_nonneg_left hprod_rpow hC_poly_pos.le
    _ ≤ C_poly * ((1 + 1 / α) * ((N₀ : ℝ) ^ (τ + 3 * δ) * (N : ℝ) ^ (τ + 4 * δ + ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNk_rpow (by positivity)) hC_poly_pos.le
    _ = C_final * (N : ℝ) ^ (τ + 4 * δ + ε) := by dsimp only [C_final]; ring

private lemma exists_nat_rpow_ge {A δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ A ≤ (N₀ : ℝ) ^ δ := by
  have h1 : 0 ≤ max A 1 := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max A 1) ^ (1 / δ))
  refine ⟨max N₀ 2, le_max_right _ _, ?_⟩
  have hge1 : (max A 1) ^ (1 / δ) < (max N₀ 2 : ℕ) := by
    calc (max A 1) ^ (1 / δ) < (N₀ : ℝ) := hN₀
      _ ≤ ((max N₀ 2 : ℕ) : ℝ) := by exact_mod_cast le_max_left N₀ 2
  have hpow : max A 1 < ((max N₀ 2 : ℕ) : ℝ) ^ δ := by
    have h := Real.rpow_lt_rpow (by positivity) hge1 hδ
    rwa [← Real.rpow_mul h1, one_div_mul_cancel hδ.ne', Real.rpow_one] at h
  exact (le_max_left A 1).trans hpow.le

/-- Lower bound `omega F ≤ omegaInv F` via Strassen (1973) degree-2 division elimination. -/
theorem omega_le_omegaInv (F : Type u) [Field F] : omega F ≤ omegaInv F := by
  refine le_csInf ⟨3, (inv_det_admissible_of_formalAdmissible (formalAdmissibleExponent_three F)).1⟩ ?_
  intro τ hτ
  have hτ0 : 0 ≤ τ := zero_le_of_invAdmissible hτ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hC, hN⟩ := hτ δ hδ
  obtain ⟨N₀, hN₀2, hN₀pow⟩ := exists_nat_rpow_ge (A := (3 * C) * (3 : ℝ) ^ (τ + δ)) hδ
  obtain ⟨P, hP_corr, hP_cost⟩ := hN (3 * N₀) (by omega)
  obtain ⟨K, _, _, _, R, T, hR_le⟩ := extract_bilinearMul_of_invAlgorithm F N₀ P hP_corr
  have hR_bound : (R : ℝ) ≤ (N₀ : ℝ) ^ (τ + 2 * δ) := by
    have h3N : ((3 * N₀ : ℕ) : ℝ) ^ (τ + δ) = (3 : ℝ) ^ (τ + δ) * (N₀ : ℝ) ^ (τ + δ) := by
      push_cast
      exact Real.mul_rpow (by positivity) (by positivity)
    have hR1 : (R : ℝ) ≤ 3 * (P.cost : ℝ) := by exact_mod_cast hR_le
    have hR2 : (R : ℝ) ≤ ((3 * C) * (3 : ℝ) ^ (τ + δ)) * (N₀ : ℝ) ^ (τ + δ) := by
      nlinarith [hP_cost, h3N]
    have hN₀pos : (0 : ℝ) ≤ (N₀ : ℝ) ^ (τ + δ) := by positivity
    calc (R : ℝ) ≤ (N₀ : ℝ) ^ δ * (N₀ : ℝ) ^ (τ + δ) :=
          hR2.trans (mul_le_mul_of_nonneg_right hN₀pow hN₀pos)
      _ = (N₀ : ℝ) ^ (τ + 2 * δ) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N₀) : (0 : ℝ) < N₀)]
          congr 1; ring
  have hadm := formalAdmissible_of_bilinearMul (F := F) hN₀2 T hτ0 hδ hR_bound
  have hle : omega F ≤ τ + 4 * δ :=
    csInf_le ⟨2, fun _ h => two_le_of_formalAdmissibleExponent h⟩ hadm
  have h4δ : 4 * δ = ε := by dsimp only [δ]; ring
  rwa [h4δ] at hle

/-- Lower bound `omega F ≤ omegaSolve F` via Strassen (1973) degree-2 division elimination. -/
theorem omega_le_omegaSolve (F : Type u) [Field F] : omega F ≤ omegaSolve F := by
  have hex3 : SolveAdmissibleExponent F 3 :=
    solveAdmissible_of_inv_and_formalAdmissible
      (inv_det_admissible_of_formalAdmissible (formalAdmissibleExponent_three F)).1
      (formalAdmissibleExponent_three F)
  refine le_csInf ⟨3, hex3⟩ ?_
  intro τ hτ
  have hτ0 : 0 ≤ τ := zero_le_of_solveAdmissible hτ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hC, hN⟩ := hτ δ hδ
  obtain ⟨N₀, hN₀2, hN₀pow⟩ := exists_nat_rpow_ge (A := (3 * C) * (3 : ℝ) ^ (τ + δ)) hδ
  obtain ⟨S, hS_corr, hS_cost⟩ := hN (3 * N₀) (by omega)
  obtain ⟨K, _, _, _, R, T, hR_le⟩ := extract_bilinearMul_of_solveAlgorithm F N₀ S hS_corr
  have hR_bound : (R : ℝ) ≤ (N₀ : ℝ) ^ (τ + 2 * δ) := by
    have h3N : ((3 * N₀ : ℕ) : ℝ) ^ (τ + δ) = (3 : ℝ) ^ (τ + δ) * (N₀ : ℝ) ^ (τ + δ) := by
      push_cast
      exact Real.mul_rpow (by positivity) (by positivity)
    have hR1 : (R : ℝ) ≤ 3 * (S.cost : ℝ) := by exact_mod_cast hR_le
    have hR2 : (R : ℝ) ≤ ((3 * C) * (3 : ℝ) ^ (τ + δ)) * (N₀ : ℝ) ^ (τ + δ) := by
      nlinarith [hS_cost, h3N]
    have hN₀pos : (0 : ℝ) ≤ (N₀ : ℝ) ^ (τ + δ) := by positivity
    calc (R : ℝ) ≤ (N₀ : ℝ) ^ δ * (N₀ : ℝ) ^ (τ + δ) :=
          hR2.trans (mul_le_mul_of_nonneg_right hN₀pow hN₀pos)
      _ = (N₀ : ℝ) ^ (τ + 2 * δ) := by
          rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N₀) : (0 : ℝ) < N₀)]
          congr 1; ring
  have hadm := formalAdmissible_of_bilinearMul (F := F) hN₀2 T hτ0 hδ hR_bound
  have hle : omega F ≤ τ + 4 * δ :=
    csInf_le ⟨2, fun _ h => two_le_of_formalAdmissibleExponent h⟩ hadm
  have h4δ : 4 * δ = ε := by dsimp only [δ]; ring
  rwa [h4δ] at hle

end FiniteBasisDescentAndLowerBounds

end StrassenDivisionElimination

/-! ## 8. Main Exact Complexity Exponent Theorems -/

section MainExactExponentTheorems

/-- Exact unconditional equivalence $\omega_{\mathrm{inv}}(F) = \omega(F)$ over every field `F`. -/
theorem omega_eq_omegaInv (F : Type u) [Field F] : omegaInv F = omega F :=
  le_antisymm (omegaInv_le_omega F) (omega_le_omegaInv F)

/-- Exact unconditional equivalence $\omega_{\mathrm{solve}}(F) = \omega(F)$ over every field `F`. -/
theorem omega_eq_omegaSolve (F : Type u) [Field F] : omegaSolve F = omega F :=
  le_antisymm (omegaSolve_le_omega F) (omega_le_omegaSolve F)

/-- Exact unconditional equivalence $\omega_{\det}(F) = \omega(F)$ over every field `F`. -/
theorem omega_eq_omegaDet (F : Type u) [Field F] : omegaDet F = omega F :=
  le_antisymm (omegaDet_le_omega F)
    ((omega_le_omegaInv F).trans (omegaInv_le_omegaDet F))

/-- Assuming OpenAI's `MatrixExponent.square_exponent`, $\omega_{\mathrm{inv}}(F) = 9/4$
over every field `F`. -/
theorem omega_inv_eq (F : Type u) [Field F] (h_sq : SquareExponentFormula.{u}) :
    omegaInv F = 9 / 4 :=
  (omega_eq_omegaInv F).trans (h_sq F)

/-- Assuming OpenAI's `MatrixExponent.square_exponent`, $\omega_{\mathrm{solve}}(F) = 9/4$
over every field `F`. -/
theorem omega_solve_eq (F : Type u) [Field F] (h_sq : SquareExponentFormula.{u}) :
    omegaSolve F = 9 / 4 :=
  (omega_eq_omegaSolve F).trans (h_sq F)

/-- Assuming OpenAI's `MatrixExponent.square_exponent`, $\omega_{\det}(F) = 9/4$
over every field `F`. -/
theorem omega_det_eq (F : Type u) [Field F] (h_sq : SquareExponentFormula.{u}) :
    omegaDet F = 9 / 4 :=
  (omega_eq_omegaDet F).trans (h_sq F)

/-- Corollary from `OAI.RectangularExponentFormula`: $\omega_{\mathrm{inv}}(F) = 9/4$. -/
theorem omega_inv_eq_of_rectangularExponent (F : Type u) [Field F]
    (h_rect : OAI.RectangularExponentFormula.{u}) : omegaInv F = 9 / 4 :=
  omega_inv_eq F (squareExponent_of_rectangularExponent h_rect)

/-- Corollary from `OAI.RectangularExponentFormula`: $\omega_{\mathrm{solve}}(F) = 9/4$. -/
theorem omega_solve_eq_of_rectangularExponent (F : Type u) [Field F]
    (h_rect : OAI.RectangularExponentFormula.{u}) : omegaSolve F = 9 / 4 :=
  omega_solve_eq F (squareExponent_of_rectangularExponent h_rect)

/-- Corollary from `OAI.RectangularExponentFormula`: $\omega_{\det}(F) = 9 / 4$. -/
theorem omega_det_eq_of_rectangularExponent (F : Type u) [Field F]
    (h_rect : OAI.RectangularExponentFormula.{u}) : omegaDet F = 9 / 4 :=
  omega_det_eq F (squareExponent_of_rectangularExponent h_rect)

end MainExactExponentTheorems

end TensorConsequences.BaurStrassenDetInv

