module

public import Mathlib

@[expose] public section

/-!
# $\Omega(L \sqrt{\log L})$ Multitape Turing Machine Lower Bound for 1-Bit Perfect Square Recognition under Weak ETH

Assuming OpenAI's `MultitapeWeakETH` theorem (`OAI.Computability.MultitapeWeakETH.MainOfWeakETH`,
from `ComparatorChallenges/MultitapeWeakETH.lean`) together with `WeakETH`, this module proves an
unconditional $\Omega(L \sqrt{\log_2 L})$ time lower bound for **every** nondeterministic (and hence
deterministic) multitape Turing machine $M_{\mathrm{SQ}}$ recognizing the 1-bit binary perfect-square
language:
$$L_{\mathrm{SQ}} = \{ \mathrm{bin}(N) : \exists k \in \mathbb{N},\; N = k^2 \}.$$

## Overview of the Reduction and Audited Construction

1. **Verbatim `OAI` Interface (`OAI.Computability.MultitapeWeakETH` etc.)**:
   Reproduces the exact multitape TM model (`TM.Rule`, `Machine`, `initial`, `timely`, `run`,
   `Sound`, `nondetDensity`, `lowProduct`, `threshold`, `LowerBound`, `WeakETH`,
   `MainStatement`, `MainOfWeakETH`).
2. **3-Call Arithmetic Gadget (`square_gadget_iff`, $K = n + 4$)**:
   Given $n$-bit inputs $x, y \in [0, 2^n)$ and nondeterministic guesses $a, b, p \in [0, 2^{2n})$,
   define
   - $N_1 = a \cdot 2^{2K} + 2^{K+1} x + 1$,
   - $N_2 = b \cdot 2^{2K} + 2^{K+1} y + 1$,
   - $N_3 = (a + 2p + b) \cdot 2^{2K} + 2^{K+1} (x + y) + 1$.
   We prove $N_1, N_2, N_3$ are all perfect squares $\iff a = x^2,\; b = y^2,\; p = x y$,
   explicitly refuting the negative root branch $k \equiv -1 \pmod{2^K}$.
3. **Leading-Zero Stripping & Exact-Length Nondeterministic Padding (`exists_pad_factor`)**:
   Since $N_i \ge 1$, the multiplier strips leading zeros and nondeterministically guesses
   $d \in \mathrm{Fin}\, 10$ (target length $L = 10n + d$) and $k_{0,i} \in \{2, 3, 5\}$ to form
   $N'_i = k_{0,i}^2 \cdot 2^{2 m_i} N_i$ of **exact** bit-length $L$, requiring no monotonicity
   assumption on $T_{\mathrm{SQ}}(L)$.
4. **Disjoint Tape Simulation & Global `Sound` Hygiene (`M_mul`)**:
   `M_mul` uses `Fin 3 × M_SQ.Tapes` for the 3 calls, `Choice := Bool × Fin 10 × M_SQ.Choice`,
   and `offset := fun _ => 0`, entering its unique accepting halting state iff all 3 calls to
   $M_{\mathrm{SQ}}$ halt in accepting states.
5. **Main Lower Bounds**:
   - `multitape_nondet_perfectSquare_lower_bound` (general nondeterministic multitape TM)
   - `multitape_det_perfectSquare_lower_bound` (deterministic multitape TM specialization)
-/

namespace TensorConsequences.MultitapePerfectSquareLowerBound

/-! ## 1. Verbatim `OAI` Definitions (`ComparatorChallenges/MultitapeWeakETH.lean`) -/

namespace OAI.DepthThreeLowerBound

universe uS uK uGamma uQ

def runSteps {S : Type uS} (step : S → Option S) (n : ℕ) (c : Option S) : Option S :=
  (fun oc => oc.bind step)^[n] c

inductive HeadMove
  | left
  | stay
  | right

def HeadMove.apply {Γ : Type uGamma} [Inhabited Γ] : HeadMove → Turing.Tape Γ → Turing.Tape Γ
  | .left, t => t.move Turing.Dir.left
  | .stay, t => t
  | .right, t => t.move Turing.Dir.right

structure MultiTapeCfg (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) [Inhabited Γ] where
  q : Q
  tapes : K → Turing.Tape Γ

abbrev MultiTapeCode (K : Type uK) (Γ : Type uGamma) (Q : Type uQ) :=
  Q → (K → Γ) → Option (Q × (K → Γ) × (K → HeadMove))

def multiTapeUpdate {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (c : MultiTapeCfg K Γ Q) (q : Q) (writes : K → Γ) (moves : K → HeadMove) :
    MultiTapeCfg K Γ Q :=
  ⟨q, fun k => (moves k).apply ((c.tapes k).write (writes k))⟩

def multiTapeStep {K : Type uK} {Γ : Type uGamma} {Q : Type uQ} [Inhabited Γ]
    (code : MultiTapeCode K Γ Q) (c : MultiTapeCfg K Γ Q) : Option (MultiTapeCfg K Γ Q) :=
  (code c.q (fun k => (c.tapes k).head)).map fun out =>
    multiTapeUpdate c out.1 out.2.1 out.2.2

structure FiniteMultiTapeMachine where
  K : Type
  [tapeFinite : Fintype K]
  [tapeDecidableEq : DecidableEq K]
  inputTape : K
  Γ : Type
  [alphabetInhabited : Inhabited Γ]
  [alphabetFinite : Fintype Γ]
  Q : Type
  [stateFinite : Fintype Q]
  initialState : Q
  inputSymbol : Bool → Γ
  input_injective : Function.Injective inputSymbol
  input_ne_blank : ∀ b, inputSymbol b ≠ default
  code : MultiTapeCode K Γ Q
  accept : Q → Bool

attribute [instance] FiniteMultiTapeMachine.tapeFinite
  FiniteMultiTapeMachine.tapeDecidableEq FiniteMultiTapeMachine.alphabetInhabited
  FiniteMultiTapeMachine.alphabetFinite FiniteMultiTapeMachine.stateFinite

namespace FiniteMultiTapeMachine

abbrev Cfg (M : FiniteMultiTapeMachine) := MultiTapeCfg M.K M.Γ M.Q

abbrev step (M : FiniteMultiTapeMachine) : M.Cfg → Option M.Cfg :=
  multiTapeStep M.code

def init (M : FiniteMultiTapeMachine) (input : List Bool) : M.Cfg :=
  ⟨M.initialState, fun k =>
    if k = M.inputTape then Turing.Tape.mk₁ (input.map M.inputSymbol)
    else Turing.Tape.mk₁ []⟩

end FiniteMultiTapeMachine

def MultiTapeHaltsIn (M : FiniteMultiTapeMachine) (input : List Bool)
    (output : Bool) (time : ℕ) : Prop :=
  ∃ k ≤ time, ∃ c : M.Cfg,
    runSteps M.step k (some (M.init input)) = some c ∧
    M.step c = none ∧ M.accept c.q = output

end OAI.DepthThreeLowerBound

namespace OAI.Algorithms.SubexponentialSAT.SAT

universe u

abbrev Assignment (V : Type u) := V → Bool

structure Literal (V : Type u) where
  «variable» : V
  positive : Bool
  deriving DecidableEq

abbrev Clause (V : Type u) := Finset (Literal V)
abbrev CNF (V : Type u) := Finset (Clause V)

variable {V : Type u}

def Literal.eval (a : Assignment V) (l : Literal V) : Bool :=
  a l.variable == l.positive

variable [DecidableEq V]

def Clause.eval (a : Assignment V) (C : Clause V) : Bool :=
  decide (∃ l ∈ C, l.eval a = true)

def CNF.eval (a : Assignment V) (F : CNF V) : Bool :=
  decide (∀ C ∈ F, C.eval a = true)

def Satisfiable (F : CNF V) : Prop := ∃ a : Assignment V, F.eval a = true

def WidthAtMost (k : ℕ) (F : CNF V) : Prop := ∀ C ∈ F, C.card ≤ k

end OAI.Algorithms.SubexponentialSAT.SAT

namespace OAI.Algorithms.SubexponentialSAT.Encoding

def encodeNat (n : ℕ) : List Bool := List.replicate n true ++ [false]

def frame (bits : List Bool) : List Bool :=
  bits.foldr (fun b rest => true :: b :: rest) [false]

def encodeList {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def literalCode {n : ℕ} (l : SAT.Literal (Fin n)) : ℕ :=
  2 * l.variable.val + if l.positive then 1 else 0

def clauseNumbers {n : ℕ} (C : SAT.Clause (Fin n)) : List ℕ :=
  (C.image literalCode).sort (· ≤ ·)

def cnfNumbers {n : ℕ} (F : SAT.CNF (Fin n)) : List (List ℕ) :=
  (F.image clauseNumbers).sort (· ≤ ·)

def encodeCNFBody {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeList (encodeList encodeNat) (cnfNumbers F)

def encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool :=
  encodeNat n ++ encodeCNFBody F

end OAI.Algorithms.SubexponentialSAT.Encoding

namespace OAI.Computability

namespace MultitapeWeakETH

open OAI.DepthThreeLowerBound OAI.Algorithms.SubexponentialSAT

def PowerSavingDecision (answer : ∀ v, SAT.CNF (Fin v) → Bool) : Prop :=
  ∃ (η : ℝ) (C d : ℕ) (M : FiniteMultiTapeMachine), 0 < η ∧ η < 1 ∧
    ∀ v (formula : SAT.CNF (Fin v)), SAT.WidthAtMost 3 formula →
      ∃ t : ℕ, MultiTapeHaltsIn M (Encoding.encodeCNF formula) (answer v formula) t ∧
        (t : ℝ) ≤ (2 : ℝ) ^ (C * (v : ℝ) ^ (1 - η)) *
          (1 + v + (Encoding.encodeCNF formula).length : ℕ) ^ d

noncomputable def satAnswer (v : ℕ) (formula : SAT.CNF (Fin v)) : Bool := by
  classical exact decide (SAT.Satisfiable formula)

def WeakETH : Prop := ¬ PowerSavingDecision satAnswer

end MultitapeWeakETH

namespace IntegerMultiplication

/-- Exact n steps of a partial deterministic machine before consulting the next step. -/
inductive Trace {X : Type*} (step : X → Option X) : X → ℕ → X → Prop
  | nil (x) : Trace step x 0 x
  | cons {x y z n} : step x = some y → Trace step y n z → Trace step x (1 + n) z

namespace TM

inductive Move
  | left
  | stay
  | right

namespace Move
def shift : Move → ℤ
  | left => -1
  | stay => 0
  | right => 1
end Move

/-- On a tape seen relative to its head, position i is `pos + i` in absolute coordinates. -/
structure Tape (A : Type*) where
  pos : ℤ
  view : ℤ → A

namespace Tape
variable {A : Type*}

/-- Compute write followed by a move. -/
def apply (op : A × Move) (T : Tape A) : Tape A :=
  ⟨T.pos + op.2.shift,
    fun i => if i + op.2.shift = 0 then op.1 else T.view (i + op.2.shift)⟩

def absolute (T : Tape A) (i : ℤ) : A := T.view (i - T.pos)

def loaded (blank : A) (s : List A) : Tape A :=
  ⟨0, fun i => match i with
    | .ofNat n => s[n]?.getD blank
    | .negSucc _ => blank⟩

end Tape

variable {A Q I : Type}

structure Config (A Q I : Type) where
  pc : Q
  tape : I → Tape A

abbrev Rule (A Q I : Type) := Q → (I → A) → Option (Q × (I → A × Move))

def advance (m : Rule A Q I) (x : Config A Q I) : Option (Config A Q I) :=
  (m x.pc (fun i => (x.tape i).view 0)).map fun (q, o) =>
    ⟨q, fun i => (x.tape i).apply (o i)⟩

/-- Absolute tape contents after writing exactly s and otherwise blank (independent of
current head position). -/
def whole (blank : A) (s : List A) (T : Tape A) : Prop :=
  T.absolute = (Tape.loaded blank s).absolute

end TM

def bitValue (s : List Bool) : ℕ := s.foldl (fun v b => 2 * v + b.toNat) 0

end IntegerMultiplication

namespace NearSquareRoot

open IntegerMultiplication

noncomputable def initialConfig {A Q I : Type} (start : Q) (inp : I) (bit : Bool → A)
    (sep blank : A) (x y : List Bool) : TM.Config A Q I := by
  classical
  exact ⟨start, fun i => TM.Tape.loaded blank
    (if i = inp then x.map bit ++ [sep] ++ y.map bit else [])⟩

noncomputable def logScale (n : ℕ) : ℝ := 1 + Real.log n

end NearSquareRoot

namespace MultitapeWeakETH

open IntegerMultiplication

abbrev Word (n : ℕ) := Fin n → Bool

/-- Words on the physical input and output tapes are most significant bit first. -/
def lowProduct {n : ℕ} (x y : Word n) : Word n := fun index =>
  (bitValue (List.ofFn x) * bitValue (List.ofFn y)).testBit (n - 1 - index.val)

def errors {n : ℕ} (x y : Word n) : ℕ := (Finset.univ.filter (fun i => x i ≠ y i)).card

/-- Input-independent initial contents, control and head positions, with two
prescribed nonoverlapping intervals of input cells. -/
structure InputLayout (A Q I : Type) where
  background : ℕ → TM.Config A Q I
  leftTape : I
  rightTape : I
  leftStart : ℕ → ℤ
  rightStart : ℕ → ℤ
  disjointInputs : ∀ n (i j : Fin n),
    leftTape ≠ rightTape ∨ leftStart n + i.val ≠ rightStart n + j.val

noncomputable def InputLayout.load {A Q I : Type} (layout : InputLayout A Q I)
    (bit : Bool → A) {n : ℕ} (x y : Word n) : TM.Config A Q I := by
  classical
  let base := layout.background n
  exact ⟨base.pc, fun tape => ⟨(base.tape tape).pos, fun offset =>
    let cell := (base.tape tape).pos + offset
    let ix := cell - layout.leftStart n
    let iy := cell - layout.rightStart n
    if hx : tape = layout.leftTape ∧ 0 ≤ ix ∧ ix.toNat < n then bit (x ⟨ix.toNat, hx.2.2⟩)
    else if hy : tape = layout.rightTape ∧ 0 ≤ iy ∧ iy.toNat < n then bit (y ⟨iy.toNat, hy.2.2⟩)
    else (base.tape tape).view offset⟩⟩

/-- Each choice selects a local transition on the symbols under the heads. The
output interval can depend on length, for example the suffix of a full product. -/
structure Machine where
  Alphabet : Type
  State : Type
  Tapes : Type
  Choice : Type
  [alphabetFinite : Finite Alphabet]
  [stateFinite : Finite State]
  [tapesFinite : Finite Tapes]
  [choiceFintype : Fintype Choice]
  [choiceNonempty : Nonempty Choice]
  bit : Bool → Alphabet
  bit_injective : Function.Injective bit
  sep : Alphabet
  blank : Alphabet
  markers : ∀ b, bit b ≠ sep ∧ bit b ≠ blank
  sep_ne_blank : sep ≠ blank
  input : Tapes
  output : Tapes
  offset : ℕ → ℤ
  start : State
  rule : Choice → TM.Rule Alphabet State Tapes
  accepts : State → Bool
  layout : Option (InputLayout Alphabet State Tapes) := none

attribute [instance] Machine.choiceFintype Machine.choiceNonempty

abbrev Config (M : Machine) := TM.Config M.Alphabet M.State M.Tapes

noncomputable def initial (M : Machine) {n : ℕ} (x y : Word n) : Config M :=
  match M.layout with
  | none =>
    NearSquareRoot.initialConfig M.start M.input M.bit M.sep M.blank (List.ofFn x) (List.ofFn y)
  | some layout => layout.load M.bit x y

/-- Execute a prefix of choices. A further transition from an already halted run fails. -/
def run (M : Machine) (coins : ℕ → M.Choice) (init : Config M) : ℕ → Option (Config M)
  | 0 => some init
  | t + 1 => (run M coins init t).bind (TM.advance (M.rule (coins t)))

def writes (M : Machine) {n : ℕ} (cfg : Config M) (out : Word n) : Prop :=
  ∀ i, (cfg.tape M.output).absolute (M.offset n + i.val) = M.bit (out i)

def timely (M : Machine) {n : ℕ} (T : ℕ) (seed : Fin (T + 1) → M.Choice)
    (x y out : Word n) : Prop := ∃ t, ∃ ht : t ≤ T, ∃ cfg,
  run M (fun j => seed ⟨min j T, Nat.lt_succ_of_le (min_le_right ..)⟩) (initial M x y) t =
    some cfg ∧ TM.advance (M.rule (seed ⟨t, Nat.lt_succ_of_le ht⟩)) cfg = none ∧
    M.accepts cfg.pc = true ∧ writes M cfg out

noncomputable def density {n : ℕ} (event : Word n → Word n → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter fun xy : Word n × Word n => event xy.1 xy.2).card : ℝ) /
    Fintype.card (Word n × Word n)

noncomputable def accurateDensity (M : Machine) (n T : ℕ) (seed : Fin (T + 1) → M.Choice) :=
  density fun x y : Word n => ∃ out, timely M T seed x y out ∧
    100 * errors out (lowProduct x y) ≤ n

/-- A distribution on private transition schedules, sampled independently of
the input pair. At each time the selected rule still sees only the local view. -/
structure CoinLaw (M : Machine) (T : ℕ) where
  mass : (Fin (T + 1) → M.Choice) → ℝ
  nonneg : ∀ seed, 0 ≤ mass seed
  total : ∑ seed, mass seed = 1

noncomputable def success (M : Machine) (n T : ℕ) (law : CoinLaw M T) : ℝ :=
  ∑ seed, law.mass seed * accurateDensity M n T seed

def Sound (M : Machine) : Prop := ∀ n T seed (x y out : Word n),
  timely M T seed x y out → out = lowProduct x y

noncomputable def nondetDensity (M : Machine) (n T : ℕ) : ℝ :=
  density fun x y : Word n => ∃ seed out, timely M T seed x y out

noncomputable def threshold (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 100)

noncomputable def scale (n : ℕ) : ℝ := n * Real.sqrt (Real.logb 2 n)

def LowerBound (event : ℕ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T, event n T → c * scale n ≤ T

def MainStatement : Prop := ∀ M : Machine,
  LowerBound (fun n T => ∃ law, threshold n ≤ success M n T law) ∧
  (Sound M → LowerBound (fun n T => threshold n ≤ nondetDensity M n T))

/-- Hypothesis form of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`. -/
abbrev MainOfWeakETH : Prop := WeakETH → MainStatement

end MultitapeWeakETH
end OAI.Computability

/-! ## 2. Binary Representation, 3-Call Square Gadget ($K = n + 4$), and Exact-Length Padding -/

open OAI.Computability.IntegerMultiplication
open OAI.Computability.MultitapeWeakETH

/-- The 1-bit binary language of perfect squares: canonical MSB-first binary strings
(either `[false]` for `0`, or starting with `true` for `N ≥ 1`) whose value is a square. -/
def L_SQ (w : List Bool) : Prop :=
  (w = [false] ∨ w.head? = some true) ∧ IsSquare (bitValue w)

section BitValueLemmas

lemma bitValue_foldl_init (s : List Bool) (v : ℕ) :
    s.foldl (fun acc b => 2 * acc + b.toNat) v = v * 2 ^ s.length + bitValue s := by
  induction s generalizing v with
  | nil => simp [bitValue]
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (2 * v + b.toNat)]
    have hcons : bitValue (b :: bs) = b.toNat * 2 ^ bs.length + bitValue bs := by
      simpa [bitValue] using ih (2 * 0 + b.toNat)
    rw [hcons]
    ring

@[simp]
lemma bitValue_nil : bitValue [] = 0 := rfl

@[simp]
lemma bitValue_cons (b : Bool) (s : List Bool) :
    bitValue (b :: s) = b.toNat * 2 ^ s.length + bitValue s := by
  simpa [bitValue] using bitValue_foldl_init s b.toNat

lemma bitValue_append (s t : List Bool) :
    bitValue (s ++ t) = bitValue s * 2 ^ t.length + bitValue t := by
  simp only [bitValue, List.foldl_append]
  exact bitValue_foldl_init t (bitValue s)

@[simp]
lemma bitValue_replicate_false (k : ℕ) :
    bitValue (List.replicate k false) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

lemma bitValue_lt_two_pow (s : List Bool) :
    bitValue s < 2 ^ s.length := by
  induction s with
  | nil => simp
  | cons b bs ih =>
    rw [bitValue_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma bitValue_pos_of_head_true {s : List Bool} (h : s.head? = some true) :
    2 ^ (s.length - 1) ≤ bitValue s := by
  cases s with
  | nil => simp at h
  | cons b bs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [bitValue_cons]

lemma bitValue_of_word {n : ℕ} (w : Word n) :
    bitValue (List.ofFn w) = ∑ i : Fin n, (w i).toNat * 2 ^ (n - 1 - i.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, bitValue_cons, List.length_ofFn, ih (fun i => w i.succ)]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + 1 - 1 - (i.val + 1) = n - 1 - i.val by omega]

lemma testBit_bitValue_word {n : ℕ} (w : Word n) (i : Fin n) :
    (bitValue (List.ofFn w)).testBit (n - 1 - i.val) = w i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, bitValue_cons, List.length_ofFn]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
      have hlt : bitValue (List.ofFn fun k : Fin n => w k.succ) < 2 ^ n := by
        simpa [List.length_ofFn] using bitValue_lt_two_pow (List.ofFn fun k : Fin n => w k.succ)
      rw [mul_comm _ (2 ^ n), Nat.testBit_two_pow_mul_add _ hlt]
      cases w 0 <;> simp
    · intro j
      simp only [Fin.val_succ, show n + 1 - 1 - (j.val + 1) = n - 1 - j.val by omega]
      have hlt : bitValue (List.ofFn fun k : Fin n => w k.succ) < 2 ^ n := by
        simpa [List.length_ofFn] using bitValue_lt_two_pow (List.ofFn fun k : Fin n => w k.succ)
      have hj : n - 1 - j.val < n := by omega
      rw [mul_comm _ (2 ^ n), Nat.testBit_two_pow_mul_add _ hlt]
      simp only [hj, ↓reduceIte]
      exact ih (fun k => w k.succ) j

lemma word_eq_lowProduct_iff {n : ℕ} (x y out : Word n) (p : ℕ)
    (hp : p = bitValue (List.ofFn x) * bitValue (List.ofFn y))
    (hout : ∀ i : Fin n, out i = p.testBit (n - 1 - i.val)) :
    out = lowProduct x y := by
  ext i
  rw [hout i, hp]
  rfl

lemma bitValue_bin_of_msb {k : ℕ} (s : List Bool) (hs : s.length = k) :
    bitValue s < 2 ^ k := by
  simpa [hs] using bitValue_lt_two_pow s

/-- Canonical MSB-first binary list for a positive natural number `N ≥ 1`. -/
def binPos : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    if n + 1 = 1 then [true]
    else binPos ((n + 1) / 2) ++ [((n + 1) % 2 == 1)]
termination_by n => n
decreasing_by omega

lemma binPos_head_true {n : ℕ} (hn : 1 ≤ n) : (binPos n).head? = some true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      unfold binPos
      split_ifs with h1
      · rfl
      · have hm2 : 1 ≤ (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := by omega
        have hne : binPos ((m + 1) / 2) ≠ [] := by
          intro he
          have := ih ((m + 1) / 2) hlt hm2
          simp [he] at this
        rw [List.head?_append_of_ne_nil _ hne]
        exact ih ((m + 1) / 2) hlt hm2

lemma bitValue_binPos (n : ℕ) : bitValue (binPos n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [binPos]
    | succ m =>
      unfold binPos
      split_ifs with h1
      · simp [h1, bitValue]
      · have hlt : (m + 1) / 2 < m + 1 := by omega
        rw [bitValue_append, ih ((m + 1) / 2) hlt]
        simp only [List.length_singleton, pow_one, bitValue_cons, List.length_nil, pow_zero,
          bitValue_nil, Nat.mul_one, Nat.add_zero]
        have hmod : ((m + 1) % 2 == 1).toNat = (m + 1) % 2 := by
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm0 | hm1
          · simp [hm0]
          · simp [hm1]
        rw [hmod]
        omega

lemma binPos_length_bound {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L) :
    (binPos n).length = L := by
  have hhead := binPos_head_true hn
  have hval := bitValue_binPos n
  have h1 : 2 ^ ((binPos n).length - 1) ≤ n := by
    have := bitValue_pos_of_head_true hhead
    rwa [hval] at this
  have h2 : n < 2 ^ (binPos n).length := by
    have := bitValue_lt_two_pow (binPos n)
    rwa [hval] at this
  have hne : (binPos n).length ≠ 0 := by
    intro h0
    have he : binPos n = [] := List.eq_nil_of_length_eq_zero h0
    simp [he] at hhead
  have hp1 : (binPos n).length - 1 < L := by
    by_contra hge
    push Not at hge
    have : 2 ^ L ≤ 2 ^ ((binPos n).length - 1) := Nat.pow_le_pow_right (by norm_num) hge
    omega
  have hp2 : L - 1 < (binPos n).length := by
    by_contra hge
    push Not at hge
    have : 2 ^ (binPos n).length ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hge
    omega
  omega

lemma stripLeadingZeros_eq_binPos {s : List Bool} (hs : 0 < bitValue s) :
    s.dropWhile (fun b => !b) = binPos (bitValue s) := by
  induction s with
  | nil => simp at hs
  | cons b bs ih =>
    cases b
    · simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte]
      simp only [bitValue_cons, Bool.toNat_false, Nat.zero_mul, Nat.zero_add] at hs ⊢
      exact ih hs
    · simp only [List.dropWhile_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne : ∀ (t : List Bool), (t.head? = some true) →
          t = binPos (bitValue t) := by
        intro t ht
        induction t using List.reverseRecOn with
        | nil => simp at ht
        | append_singleton u c ihu =>
          cases u with
          | nil =>
            simp only [List.nil_append, List.head?_cons, Option.some.injEq] at ht
            subst ht
            simp [bitValue, binPos]
          | cons u0 us =>
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ht
            subst ht
            have hu_head : (true :: us).head? = some true := rfl
            have hu_eq := ihu hu_head
            have hu_pos : 1 ≤ bitValue (true :: us) :=
              le_trans (Nat.one_le_pow _ 2 (by norm_num)) (bitValue_pos_of_head_true hu_head)
            have hval_eq : bitValue ((true :: us) ++ [c]) =
                2 * bitValue (true :: us) + c.toNat := by
              rw [bitValue_append]
              simp only [List.length_singleton, pow_one, bitValue_cons, List.length_nil, pow_zero,
                bitValue_nil, Nat.mul_one, Nat.add_zero]
              ring
            have hmod : bitValue ((true :: us) ++ [c]) % 2 = c.toNat := by
              rw [hval_eq]
              cases c <;> simp
            have hdiv : bitValue ((true :: us) ++ [c]) / 2 = bitValue (true :: us) := by
              rw [hval_eq]
              cases c
              · simp
              · simp; omega
            have hv_ge2 : 2 ≤ bitValue ((true :: us) ++ [c]) := by omega
            have hbin : binPos (bitValue ((true :: us) ++ [c])) =
                binPos (bitValue ((true :: us) ++ [c]) / 2) ++
                  [(bitValue ((true :: us) ++ [c]) % 2 == 1)] := by
              obtain ⟨m, hm⟩ : ∃ m, bitValue ((true :: us) ++ [c]) = m + 1 :=
                ⟨bitValue ((true :: us) ++ [c]) - 1, by omega⟩
              have hm_ne : m + 1 ≠ 1 := by omega
              conv_lhs => rw [hm, binPos]
              simp only [hm_ne, ↓reduceIte]
              rw [← hm]
            rw [hbin, hdiv, hmod, ← hu_eq]
            cases c <;> simp
      exact hne (true :: bs) rfl

lemma isSquare_of_mul_sq {c N : ℕ} (hc : 0 < c) (h : IsSquare (c ^ 2 * N)) : IsSquare N := by
  rcases h with ⟨s, hs⟩
  have hsq : c ^ 2 * N = s * s := hs
  let g := Nat.gcd c s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hc
  let c' := c / g
  let s' := s / g
  have hc' : c = g * c' := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left c s)]
  have hs' : s = g * s' := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right c s)]
  have hcop : Nat.Coprime c' s' := Nat.coprime_div_gcd_div_gcd hg
  have hsq' : g ^ 2 * (c' ^ 2 * N) = g ^ 2 * (s' ^ 2) := by
    calc g ^ 2 * (c' ^ 2 * N) = (g * c') ^ 2 * N := by ring
      _ = c ^ 2 * N := by rw [← hc']
      _ = s * s := hsq
      _ = (g * s') ^ 2 := by rw [← hs']; ring
      _ = g ^ 2 * s' ^ 2 := by ring
  have hcancel : c' ^ 2 * N = s' ^ 2 := Nat.eq_of_mul_eq_mul_left (pow_pos hg 2) hsq'
  have hdvd : c' ^ 2 ∣ s' ^ 2 := ⟨N, hcancel.symm⟩
  have hcop2 : Nat.Coprime (c' ^ 2) (s' ^ 2) := hcop.pow 2 2
  have hc'1 : c' ^ 2 = 1 :=
    Nat.eq_one_of_dvd_one (hcop2 ▸ Nat.dvd_gcd (dvd_refl _) hdvd)
  have hc'_eq1 : c' = 1 := by nlinarith
  rw [hc'_eq1, one_pow, one_mul] at hcancel
  exact ⟨s', by rw [hcancel, sq]⟩

end BitValueLemmas

section GadgetAndPadding

/-- **Unified 3-Call Square Gadget Lemma ($K = n + 4$)** covering $N_1, N_2, N_3$ simultaneously:
for $0 \le u < 2^{n+1}$ and $0 \le A < 2^{2n+2}$,
$A \cdot 2^{2K} + 2^{K+1} u + 1$ is a perfect square iff $A = u^2$.
Explicitly refutes the $k \equiv -1 \pmod{2^K}$ root branch. -/
theorem square_gadget_iff_general {n A u : ℕ}
    (hu : u < 2 ^ (n + 1)) (hA : A < 2 ^ (2 * n + 2)) :
    let K := n + 4
    IsSquare (A * 2 ^ (2 * K) + 2 ^ (K + 1) * u + 1) ↔ A = u ^ 2 := by
  intro K
  constructor
  · rintro ⟨k, hk⟩
    have hN : A * 2 ^ (2 * K) + 2 ^ (K + 1) * u + 1 = k * k := hk
    have hres_lt : 2 ^ (K + 1) * u + 1 < 2 ^ (2 * K) := by
      have h1 : 2 ^ (K + 1) * u < 2 ^ (K + 1) * 2 ^ (n + 1) :=
        Nat.mul_lt_mul_of_pos_left hu (by positivity)
      have h2 : 2 ^ (K + 1) * 2 ^ (n + 1) = 2 ^ (2 * n + 6) := by
        rw [← pow_add]; congr 1; omega
      have h3 : 2 ^ (2 * n + 6) + 1 ≤ 2 ^ (2 * n + 8) := by
        have : 2 ^ (2 * n + 8) = 4 * 2 ^ (2 * n + 6) := by
          rw [show 2 * n + 8 = (2 * n + 6) + 2 by omega, pow_add]; ring
        have hpos : 1 ≤ 2 ^ (2 * n + 6) := Nat.one_le_pow _ 2 (by norm_num)
        omega
      have h4 : 2 ^ (2 * K) = 2 ^ (2 * n + 8) := by congr 1
      omega
    have hk_lt : k < 2 ^ (n + 1) * 2 ^ K := by
      have hN_lt : k * k < (2 ^ (n + 1) * 2 ^ K) ^ 2 := by
        calc k * k = A * 2 ^ (2 * K) + 2 ^ (K + 1) * u + 1 := hN.symm
          _ < A * 2 ^ (2 * K) + 2 ^ (2 * K) := by omega
          _ = (A + 1) * 2 ^ (2 * K) := by ring
          _ ≤ 2 ^ (2 * n + 2) * 2 ^ (2 * K) :=
            Nat.mul_le_mul_right _ (by omega)
          _ = (2 ^ (n + 1) * 2 ^ K) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring,
              show K * 2 = 2 * K by ring]
      by_contra hge
      push Not at hge
      have hge2 : (2 ^ (n + 1) * 2 ^ K) ^ 2 ≤ k * k := by
        rw [sq]
        exact Nat.mul_le_mul hge hge
      omega
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hdvd_prod : 2 ^ (K + 1) ∣ (k - 1) * (k + 1) := by
      have hsub : (k - 1) * (k + 1) = A * 2 ^ (2 * K) + 2 ^ (K + 1) * u := by
        zify [hk_pos]
        linarith [show (k : ℤ) * k = (A : ℤ) * 2 ^ (2 * K) + 2 ^ (K + 1) * u + 1 from by
          exact_mod_cast hN.symm]
      rw [hsub]
      have h2K : K + 1 ≤ 2 * K := by omega
      have hd1 : 2 ^ (K + 1) ∣ A * 2 ^ (2 * K) :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 h2K) A
      exact dvd_add hd1 (dvd_mul_right _ _)
    have hcases : 2 ^ K ∣ k - 1 ∨ 2 ^ K ∣ k + 1 := by
      have htwo_dvd : 2 ∣ (k - 1) * (k + 1) :=
        dvd_trans (Nat.pow_dvd_pow 2 (by omega : 1 ≤ K + 1)) hdvd_prod
      have hk_odd : k % 2 = 1 := by
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp htwo_dvd with h | h <;> omega
      obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have hm_prod : 2 ^ (K - 1) ∣ m * (m + 1) := by
        have hrew : (k - 1) * (k + 1) = 4 * (m * (m + 1)) := by
          rw [hm, show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
          ring
        rw [hrew] at hdvd_prod
        have hK1 : K + 1 = 2 + (K - 1) := by omega
        rw [hK1, pow_add] at hdvd_prod
        exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2 ^ 2)).mp hdvd_prod
      have hKeq : 2 ^ K = 2 * 2 ^ (K - 1) := by
        rw [← pow_succ', show K - 1 + 1 = K by omega]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · left
        have hcop : Nat.Coprime (2 ^ (K - 1)) (m + 1) :=
          Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
        have hdvd_m : 2 ^ (K - 1) ∣ m := hcop.dvd_of_dvd_mul_right hm_prod
        rw [hm, show 2 * m + 1 - 1 = 2 * m by omega, hKeq]
        exact Nat.mul_dvd_mul_left 2 hdvd_m
      · right
        have hcop : Nat.Coprime (2 ^ (K - 1)) m :=
          Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
        have hdvd_m1 : 2 ^ (K - 1) ∣ m + 1 := hcop.dvd_of_dvd_mul_left hm_prod
        rw [hm, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hKeq]
        exact Nat.mul_dvd_mul_left 2 hdvd_m1
    rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
    · -- Positive branch: k = q * 2 ^ K + 1
      have hk_eq : k = 2 ^ K * q + 1 := by omega
      have hq_lt : q < 2 ^ (n + 1) := by
        nlinarith [show 0 < 2 ^ K from by positivity]
      have hres_q : 2 ^ (K + 1) * q < 2 ^ (2 * K) := by
        have h1 : 2 ^ (K + 1) * q < 2 ^ (K + 1) * 2 ^ (n + 1) :=
          Nat.mul_lt_mul_of_pos_left hq_lt (by positivity)
        have h2 : 2 ^ (K + 1) * 2 ^ (n + 1) = 2 ^ (2 * n + 6) := by
          rw [← pow_add]; congr 1; omega
        have h3 : 2 ^ (2 * n + 6) < 2 ^ (2 * n + 8) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h4 : 2 ^ (2 * K) = 2 ^ (2 * n + 8) := by congr 1
        omega
      have hexp : q ^ 2 * 2 ^ (2 * K) + 2 ^ (K + 1) * q = A * 2 ^ (2 * K) + 2 ^ (K + 1) * u := by
        have hkk : k * k = q ^ 2 * 2 ^ (2 * K) + 2 ^ (K + 1) * q + 1 := by
          rw [hk_eq]
          have : (2 ^ K * q + 1) * (2 ^ K * q + 1) =
              q ^ 2 * (2 ^ K) ^ 2 + 2 * 2 ^ K * q + 1 := by ring
          rw [this, ← pow_mul, show K * 2 = 2 * K by ring, ← pow_succ']
        omega
      have hmod1 : (q ^ 2 * 2 ^ (2 * K) + 2 ^ (K + 1) * q) % 2 ^ (2 * K) = 2 ^ (K + 1) * q := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hres_q]
      have hmod2 : (A * 2 ^ (2 * K) + 2 ^ (K + 1) * u) % 2 ^ (2 * K) = 2 ^ (K + 1) * u := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hqu : 2 ^ (K + 1) * q = 2 ^ (K + 1) * u := by
        rw [← hmod1, hexp, hmod2]
      have hq_eq_u : q = u := Nat.eq_of_mul_eq_mul_left (by positivity) hqu
      subst hq_eq_u
      have hpow_pos : 0 < 2 ^ (2 * K) := by positivity
      have hdiv1 : (q ^ 2 * 2 ^ (2 * K) + 2 ^ (K + 1) * q) / 2 ^ (2 * K) = q ^ 2 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hres_q, zero_add]
      have hdiv2 : (A * 2 ^ (2 * K) + 2 ^ (K + 1) * q) / 2 ^ (2 * K) = A := by
        rw [add_comm, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [← hdiv2, ← hexp, hdiv1]
    · -- Negative root branch: k = q * 2 ^ K - 1, explicitly refuted!
      have hk_eq : k + 1 = 2 ^ K * q := hq
      have hq_pos : 1 ≤ q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      have hq_le : q ≤ 2 ^ (n + 1) := by
        nlinarith [show 0 < 2 ^ K from by positivity]
      have hrem_lo : 2 ^ (n + 1) < 2 ^ (K - 1) - q := by
        have hKm1 : 2 ^ (K - 1) = 4 * 2 ^ (n + 1) := by
          rw [show K - 1 = (n + 1) + 2 by omega, pow_add]; ring
        omega
      have hrem_lt : 2 ^ (K + 1) * (2 ^ (K - 1) - q) < 2 ^ (2 * K) := by
        have hKm1_gt : q < 2 ^ (K - 1) := by omega
        have hpos_diff : 2 ^ (K - 1) - q < 2 ^ (K - 1) := by omega
        calc 2 ^ (K + 1) * (2 ^ (K - 1) - q)
            < 2 ^ (K + 1) * 2 ^ (K - 1) := Nat.mul_lt_mul_of_pos_left hpos_diff (by positivity)
          _ = 2 ^ (2 * K) := by rw [← pow_add]; congr 1; omega
      have hexp : (q ^ 2 - 1) * 2 ^ (2 * K) + 2 ^ (K + 1) * (2 ^ (K - 1) - q) =
          A * 2 ^ (2 * K) + 2 ^ (K + 1) * u := by
        have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
        have hKm1_le : q ≤ 2 ^ (K - 1) := by omega
        have hkk : (k : ℤ) * k = (q : ℤ) ^ 2 * 2 ^ (2 * K) - 2 ^ (K + 1) * q + 1 := by
          have hkZ : (k : ℤ) = 2 ^ K * q - 1 := by
            have := congrArg (Nat.cast (R := ℤ)) hk_eq
            push_cast at this
            linarith
          rw [hkZ]
          have h22K : (2 : ℤ) ^ (2 * K) = (2 ^ K) ^ 2 := by
            rw [← pow_mul, show K * 2 = 2 * K by ring]
          have h2K1 : (2 : ℤ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ']
          rw [h22K, h2K1]
          ring
        have hN_Z : (k : ℤ) * k = (A : ℤ) * 2 ^ (2 * K) + 2 ^ (K + 1) * u + 1 := by
          exact_mod_cast hN.symm
        zify [hq2, hKm1_le]
        have h2pow : (2 : ℤ) ^ (K + 1) * 2 ^ (K - 1) = 2 ^ (2 * K) := by
          rw [← pow_add]; congr 1; omega
        linarith
      have hmod1 : ((q ^ 2 - 1) * 2 ^ (2 * K) + 2 ^ (K + 1) * (2 ^ (K - 1) - q)) % 2 ^ (2 * K) =
          2 ^ (K + 1) * (2 ^ (K - 1) - q) := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      have hmod2 : (A * 2 ^ (2 * K) + 2 ^ (K + 1) * u) % 2 ^ (2 * K) = 2 ^ (K + 1) * u := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hcontra : 2 ^ (K + 1) * (2 ^ (K - 1) - q) = 2 ^ (K + 1) * u := by
        rw [← hmod1, hexp, hmod2]
      have heq_rem : 2 ^ (K - 1) - q = u := Nat.eq_of_mul_eq_mul_left (by positivity) hcontra
      omega
  · rintro rfl
    refine ⟨u * 2 ^ K + 1, ?_⟩
    have : (u * 2 ^ K + 1) * (u * 2 ^ K + 1) = u ^ 2 * (2 ^ K) ^ 2 + 2 * 2 ^ K * u + 1 := by ring
    rw [this, ← pow_mul, show K * 2 = 2 * K by ring, ← pow_succ']

/-- **3-Call Square Gadget Theorem**: for $n$-bit inputs $x, y < 2^n$, guesses $a, b, p < 2^{2n}$,
and $K = n + 4$, all three of $N_1, N_2, N_3$ are perfect squares iff $a = x^2$, $b = y^2$, and
$p = x y$. -/
theorem square_gadget_iff {n x y a b p : ℕ}
    (hx : x < 2 ^ n) (hy : y < 2 ^ n) (ha : a < 2 ^ (2 * n)) (hb : b < 2 ^ (2 * n))
    (hp : p < 2 ^ (2 * n)) :
    let K := n + 4
    let N₁ := a * 2 ^ (2 * K) + 2 ^ (K + 1) * x + 1
    let N₂ := b * 2 ^ (2 * K) + 2 ^ (K + 1) * y + 1
    let N₃ := (a + 2 * p + b) * 2 ^ (2 * K) + 2 ^ (K + 1) * (x + y) + 1
    (IsSquare N₁ ∧ IsSquare N₂ ∧ IsSquare N₃) ↔ (a = x ^ 2 ∧ b = y ^ 2 ∧ p = x * y) := by
  intro K N₁ N₂ N₃
  have hx' : x < 2 ^ (n + 1) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hy' : y < 2 ^ (n + 1) := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hxy : x + y < 2 ^ (n + 1) := by rw [pow_succ']; omega
  have ha' : a < 2 ^ (2 * n + 2) := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb' : b < 2 ^ (2 * n + 2) := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsum : a + 2 * p + b < 2 ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = (2 * n) + 2 by omega, pow_add]
    omega
  have hg1 := square_gadget_iff_general hx' ha'
  have hg2 := square_gadget_iff_general hy' hb'
  have hg3 := square_gadget_iff_general hxy hsum
  dsimp only at hg1 hg2 hg3
  rw [hg1, hg2, hg3]
  constructor
  · rintro ⟨rfl, rfl, h3⟩
    refine ⟨rfl, rfl, ?_⟩
    nlinarith
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, rfl, by ring⟩

/-- **Exact-Length Nondeterministic Padding Lemma ($k_0 \in \{2, 3, 5\}$)**:
For any positive $N$ with bit-length $\ell$ ($2^{\ell - 1} \le N < 2^\ell$) and any target length
$L \ge \ell + 5$, there exist $k_0 \in \{2, 3, 5\}$ and $m \in \mathbb{N}$ such that
$k_0^2 \cdot 2^{2m} \cdot N$ has exact bit-length $L$ (i.e., $2^{L - 1} \le k_0^2 \cdot 2^{2m} \cdot N < 2^L$). -/
lemma exists_pad_factor {N ℓ L : ℕ} (hℓ : 1 ≤ ℓ)
    (hlo : 2 ^ (ℓ - 1) ≤ N) (hhi : N < 2 ^ ℓ) (hL : ℓ + 5 ≤ L) :
    ∃ k₀ m : ℕ, (k₀ = 2 ∨ k₀ = 3 ∨ k₀ = 5) ∧
      2 ^ (L - 1) ≤ k₀ ^ 2 * 2 ^ (2 * m) * N ∧ k₀ ^ 2 * 2 ^ (2 * m) * N < 2 ^ L := by
  by_cases heven : (L - ℓ) % 2 = 0
  · refine ⟨2, (L - ℓ - 2) / 2, Or.inl rfl, ?_, ?_⟩
    · have hpow : 2 ^ 2 * 2 ^ (2 * ((L - ℓ - 2) / 2)) = 2 ^ (L - ℓ) := by
        rw [← pow_add]; congr 1; omega
      rw [show (2 : ℕ) ^ 2 * 2 ^ (2 * ((L - ℓ - 2) / 2)) * N = 2 ^ (L - ℓ) * N from by rw [hpow]]
      calc 2 ^ (L - 1) = 2 ^ (L - ℓ) * 2 ^ (ℓ - 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (L - ℓ) * N := Nat.mul_le_mul_left _ hlo
    · have hpow : 2 ^ 2 * 2 ^ (2 * ((L - ℓ - 2) / 2)) = 2 ^ (L - ℓ) := by
        rw [← pow_add]; congr 1; omega
      rw [show (2 : ℕ) ^ 2 * 2 ^ (2 * ((L - ℓ - 2) / 2)) * N = 2 ^ (L - ℓ) * N from by rw [hpow]]
      calc 2 ^ (L - ℓ) * N < 2 ^ (L - ℓ) * 2 ^ ℓ := Nat.mul_lt_mul_of_pos_left hhi (by positivity)
        _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
  · by_cases h9 : 9 * N < 2 ^ (ℓ + 3)
    · refine ⟨3, (L - ℓ - 3) / 2, Or.inr (Or.inl rfl), ?_, ?_⟩
      · have h9lo : 2 ^ (ℓ + 2) ≤ 9 * N := by
          have : 2 ^ (ℓ + 2) = 8 * 2 ^ (ℓ - 1) := by
            rw [show ℓ + 2 = (ℓ - 1) + 3 by omega, pow_add]; ring
          omega
        have hpow : 2 ^ (L - 1) = 2 ^ (2 * ((L - ℓ - 3) / 2)) * 2 ^ (ℓ + 2) := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ (L - 1) = 2 ^ (2 * ((L - ℓ - 3) / 2)) * 2 ^ (ℓ + 2) := hpow
          _ ≤ 2 ^ (2 * ((L - ℓ - 3) / 2)) * (9 * N) := Nat.mul_le_mul_left _ h9lo
          _ = 3 ^ 2 * 2 ^ (2 * ((L - ℓ - 3) / 2)) * N := by ring
      · have hpow : 2 ^ L = 2 ^ (2 * ((L - ℓ - 3) / 2)) * 2 ^ (ℓ + 3) := by
          rw [← pow_add]; congr 1; omega
        calc 3 ^ 2 * 2 ^ (2 * ((L - ℓ - 3) / 2)) * N
            = 2 ^ (2 * ((L - ℓ - 3) / 2)) * (9 * N) := by ring
          _ < 2 ^ (2 * ((L - ℓ - 3) / 2)) * 2 ^ (ℓ + 3) :=
            Nat.mul_lt_mul_of_pos_left h9 (by positivity)
          _ = 2 ^ L := hpow.symm
    · have h25lo : 2 ^ (ℓ + 4) ≤ 25 * N := by
        have h9ge : 2 ^ (ℓ + 3) ≤ 9 * N := by omega
        have h1 : 200 * 2 ^ ℓ = 25 * 2 ^ (ℓ + 3) := by
          rw [pow_add]; ring
        have h2 : 144 * 2 ^ ℓ = 9 * 2 ^ (ℓ + 4) := by
          rw [pow_add]; ring
        nlinarith [show 0 < 2 ^ ℓ from by positivity]
      have h25hi : 25 * N < 2 ^ (ℓ + 5) := by
        have : 2 ^ (ℓ + 5) = 32 * 2 ^ ℓ := by rw [pow_add]; ring
        omega
      refine ⟨5, (L - ℓ - 5) / 2, Or.inr (Or.inr rfl), ?_, ?_⟩
      · have hpow : 2 ^ (L - 1) = 2 ^ (2 * ((L - ℓ - 5) / 2)) * 2 ^ (ℓ + 4) := by
          rw [← pow_add]; congr 1; omega
        calc 2 ^ (L - 1) = 2 ^ (2 * ((L - ℓ - 5) / 2)) * 2 ^ (ℓ + 4) := hpow
          _ ≤ 2 ^ (2 * ((L - ℓ - 5) / 2)) * (25 * N) := Nat.mul_le_mul_left _ h25lo
          _ = 5 ^ 2 * 2 ^ (2 * ((L - ℓ - 5) / 2)) * N := by ring
      · have hpow : 2 ^ L = 2 ^ (2 * ((L - ℓ - 5) / 2)) * 2 ^ (ℓ + 5) := by
          rw [← pow_add]; congr 1; omega
        calc 5 ^ 2 * 2 ^ (2 * ((L - ℓ - 5) / 2)) * N
            = 2 ^ (2 * ((L - ℓ - 5) / 2)) * (25 * N) := by ring
          _ < 2 ^ (2 * ((L - ℓ - 5) / 2)) * 2 ^ (ℓ + 5) :=
            Nat.mul_lt_mul_of_pos_left h25hi (by positivity)
          _ = 2 ^ L := hpow.symm

end GadgetAndPadding

/-! ## 3. Nondeterministic & Deterministic 1-Bit Perfect-Square Recognizer Models -/

section SquareRecognizer

/-- A general nondeterministic multitape Turing machine recognizing a 1-bit binary language.
The input `w : List Bool` is placed on tape `input` at cells `0 .. w.length - 1` (blank elsewhere),
using the exact same `TM` tape/advance semantics as `OAI.Computability.MultitapeWeakETH.Machine`. -/
structure SquareDecider where
  Alphabet : Type
  State : Type
  Tapes : Type
  Choice : Type
  [alphabetFinite : Finite Alphabet]
  [stateFinite : Finite State]
  [tapesFinite : Finite Tapes]
  [choiceFintype : Fintype Choice]
  [choiceNonempty : Nonempty Choice]
  bit : Bool → Alphabet
  bit_injective : Function.Injective bit
  blank : Alphabet
  bit_ne_blank : ∀ b, bit b ≠ blank
  input : Tapes
  start : State
  rule : Choice → TM.Rule Alphabet State Tapes
  accepts : State → Bool

attribute [instance] SquareDecider.alphabetFinite SquareDecider.stateFinite
  SquareDecider.tapesFinite SquareDecider.choiceFintype SquareDecider.choiceNonempty

namespace SquareDecider

noncomputable def initial (M : SquareDecider) (w : List Bool) :
    TM.Config M.Alphabet M.State M.Tapes := by
  classical
  exact ⟨M.start, fun i => TM.Tape.loaded M.blank (if i = M.input then w.map M.bit else [])⟩

def run (M : SquareDecider) (coins : ℕ → M.Choice)
    (init : TM.Config M.Alphabet M.State M.Tapes) :
    ℕ → Option (TM.Config M.Alphabet M.State M.Tapes)
  | 0 => some init
  | t + 1 => (M.run coins init t).bind (TM.advance (M.rule (coins t)))

def AcceptsIn (M : SquareDecider) (T : ℕ) (w : List Bool) : Prop :=
  ∃ (coins : ℕ → M.Choice) (t : ℕ) (cfg : TM.Config M.Alphabet M.State M.Tapes),
    t ≤ T ∧ M.run coins (M.initial w) t = some cfg ∧
    TM.advance (M.rule (coins t)) cfg = none ∧ M.accepts cfg.pc = true

/-- Soundness: `M` never halts in an accepting state on any `w ∉ L_SQ` at any time. -/
def Sound (M : SquareDecider) : Prop :=
  ∀ w : List Bool, (∃ T, M.AcceptsIn T w) → L_SQ w

/-- `M` recognizes `L_SQ` in nondeterministic time `time : ℕ → ℕ` (no monotonicity assumed). -/
def RecognizesIn (M : SquareDecider) (time : ℕ → ℕ) : Prop :=
  M.Sound ∧ ∀ w : List Bool, L_SQ w → M.AcceptsIn (time w.length) w

end SquareDecider

/-- Deterministic multitape Turing machine recognizing `L_SQ` (`Choice := Unit`). -/
structure DetSquareDecider where
  Alphabet : Type
  State : Type
  Tapes : Type
  [alphabetFinite : Finite Alphabet]
  [stateFinite : Finite State]
  [tapesFinite : Finite Tapes]
  bit : Bool → Alphabet
  bit_injective : Function.Injective bit
  blank : Alphabet
  bit_ne_blank : ∀ b, bit b ≠ blank
  input : Tapes
  start : State
  rule : TM.Rule Alphabet State Tapes
  accepts : State → Bool

attribute [instance] DetSquareDecider.alphabetFinite DetSquareDecider.stateFinite
  DetSquareDecider.tapesFinite

namespace DetSquareDecider

def toSquareDecider (M : DetSquareDecider) : SquareDecider where
  Alphabet := M.Alphabet
  State := M.State
  Tapes := M.Tapes
  Choice := Unit
  bit := M.bit
  bit_injective := M.bit_injective
  blank := M.blank
  bit_ne_blank := M.bit_ne_blank
  input := M.input
  start := M.start
  rule := fun _ => M.rule
  accepts := M.accepts

def run (M : DetSquareDecider) (init : TM.Config M.Alphabet M.State M.Tapes) :
    ℕ → Option (TM.Config M.Alphabet M.State M.Tapes)
  | 0 => some init
  | t + 1 => (M.run init t).bind (TM.advance M.rule)

/-- Deterministic recognition of `L_SQ` in time `time : ℕ → ℕ` (halting on all inputs
with `accepts = decide (L_SQ w)`, or more generally sound and accepting `L_SQ` within `time`). -/
def DecidesIn (M : DetSquareDecider) (time : ℕ → ℕ) : Prop :=
  ∀ w : List Bool, ∃ t ≤ time w.length, ∃ cfg,
    M.run (M.toSquareDecider.initial w) t = some cfg ∧
    TM.advance M.rule cfg = none ∧ (M.accepts cfg.pc = true ↔ L_SQ w)

lemma decidesIn_implies_recognizesIn {M : DetSquareDecider} {time : ℕ → ℕ}
    (h : M.DecidesIn time) : M.toSquareDecider.RecognizesIn time := by
  have hrun_eq : ∀ c t, M.toSquareDecider.run (fun _ => ()) c t = M.run c t := by
    intro c t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [SquareDecider.run, DetSquareDecider.run]
      rw [ih]
      rfl
  have hdet_le : ∀ w t₁ t₂ c₁ c₂, t₁ ≤ t₂ →
      M.run (M.toSquareDecider.initial w) t₁ = some c₁ → TM.advance M.rule c₁ = none →
      M.run (M.toSquareDecider.initial w) t₂ = some c₂ → TM.advance M.rule c₂ = none →
      c₁ = c₂ := by
    intro w t₁ t₂ c₁ c₂ hle h1 hs1 h2 hs2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    subst hd
    cases d with
    | zero => simp_all
    | succ d =>
      exfalso
      have hnone : ∀ k, M.run (M.toSquareDecider.initial w) (t₁ + k + 1) = none := by
        intro k
        induction k with
        | zero => simp [DetSquareDecider.run, h1, hs1]
        | succ k ih =>
          rw [show t₁ + (k + 1) + 1 = (t₁ + k + 1) + 1 by omega]
          change (M.run (M.toSquareDecider.initial w) (t₁ + k + 1)).bind (TM.advance M.rule) = none
          rw [ih]
          rfl
      rw [show t₁ + (d + 1) = t₁ + d + 1 by omega, hnone] at h2
      simp at h2
  have hdet_unique : ∀ w t₁ t₂ c₁ c₂,
      M.run (M.toSquareDecider.initial w) t₁ = some c₁ → TM.advance M.rule c₁ = none →
      M.run (M.toSquareDecider.initial w) t₂ = some c₂ → TM.advance M.rule c₂ = none →
      c₁ = c₂ := by
    intro w t₁ t₂ c₁ c₂ h1 hs1 h2 hs2
    rcases le_total t₁ t₂ with hle | hle
    · exact hdet_le w t₁ t₂ c₁ c₂ hle h1 hs1 h2 hs2
    · exact (hdet_le w t₂ t₁ c₂ c₁ hle h2 hs2 h1 hs1).symm
  constructor
  · rintro w ⟨T, coins, t, cfg, _, hrun, hhalt, hacc⟩
    obtain ⟨t₀, _, cfg₀, hrun₀, hhalt₀, hiff⟩ := h w
    have hcoins : coins = fun _ => () := by
      funext j
      exact Subsingleton.elim (α := Unit) (coins j) ()
    rw [hcoins, hrun_eq] at hrun
    have hEq := hdet_unique w t t₀ cfg cfg₀ hrun hhalt hrun₀ hhalt₀
    subst hEq
    exact hiff.mp hacc
  · intro w hw
    obtain ⟨t, ht, cfg, hrun, hhalt, hiff⟩ := h w
    refine ⟨fun _ => (), t, cfg, ht, ?_, hhalt, hiff.mpr hw⟩
    rwa [hrun_eq]

end DetSquareDecider

end SquareRecognizer

/-! ## 4. Tape and Execution Helpers for TM Simulation -/

section TMHelpers

lemma tape_apply_stay_self {A : Type*} (T : TM.Tape A) :
    T.apply (T.view 0, .stay) = T := by
  cases T with
  | mk pos view =>
    simp only [TM.Tape.apply, TM.Move.shift, add_zero]
    congr 1
    funext i
    split_ifs with h
    · subst h; rfl
    · rfl

def TapeAt {A : Type} (blank : A) (s : List A) (pos : ℤ) (T : TM.Tape A) : Prop :=
  T.pos = pos ∧ TM.whole blank s T

lemma tapeAt_loaded {A : Type} (blank : A) (s : List A) :
    TapeAt blank s 0 (TM.Tape.loaded blank s) :=
  ⟨rfl, rfl⟩

lemma tapeAt_absolute_of_lt {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) {k : ℕ} (hk : k < s.length) :
    T.absolute k = s[k] := by
  rw [hT.2]
  simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero, List.getElem?_eq_getElem hk,
    Option.getD_some]

lemma tapeAt_absolute_of_ge {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) {k : ℕ} (hk : s.length ≤ k) :
    T.absolute k = blank := by
  rw [hT.2]
  simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero, List.getElem?_eq_none hk,
    Option.getD_none]

lemma tapeAt_absolute_of_neg {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) {i : ℤ} (hi : i < 0) :
    T.absolute i = blank := by
  rw [hT.2]
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  rfl

lemma tapeAt_view_zero_of_lt {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) (h0 : 0 ≤ pos) (hlt : pos.toNat < s.length) :
    T.view 0 = s[pos.toNat] := by
  have hv : T.view 0 = T.absolute pos := by
    simp only [TM.Tape.absolute]; rw [hT.1, sub_self]
  rw [hv]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, pos = k := ⟨pos.toNat, (Int.toNat_of_nonneg h0).symm⟩
  subst hk
  simpa [Int.toNat_natCast] using tapeAt_absolute_of_lt hT (by simpa using hlt)

lemma tapeAt_view_zero_of_ge {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) (hge : (s.length : ℤ) ≤ pos) :
    T.view 0 = blank := by
  have hv : T.view 0 = T.absolute pos := by
    simp only [TM.Tape.absolute]; rw [hT.1, sub_self]
  rw [hv]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, pos = k := ⟨pos.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [hk]
  exact tapeAt_absolute_of_ge hT (by omega)

lemma tapeAt_view_zero_of_neg {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) (hneg : pos < 0) :
    T.view 0 = blank := by
  have hv : T.view 0 = T.absolute pos := by
    simp only [TM.Tape.absolute]; rw [hT.1, sub_self]
  rw [hv]
  exact tapeAt_absolute_of_neg hT hneg

lemma tape_apply_absolute {A : Type} (T : TM.Tape A) (a : A) (m : TM.Move) (i : ℤ) :
    (T.apply (a, m)).absolute i = if i = T.pos then a else T.absolute i := by
  simp only [TM.Tape.absolute, TM.Tape.apply]
  have h : i - (T.pos + m.shift) + m.shift = i - T.pos := by ring
  split_ifs with h1 h2
  · rfl
  · exfalso; apply h2; linarith
  · exfalso; apply h1; linarith
  · rw [h]

lemma tapeAt_apply_move {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) (m : TM.Move) :
    TapeAt blank s (pos + m.shift) (T.apply (T.view 0, m)) := by
  refine ⟨by simp [TM.Tape.apply, hT.1], ?_⟩
  unfold TM.whole
  funext i
  rw [tape_apply_absolute]
  split_ifs with hi
  · rw [hi, ← hT.2]; simp [TM.Tape.absolute]
  · rw [← hT.2]

lemma tapeAt_apply_append {A : Type} {blank : A} {s : List A} {T : TM.Tape A}
    (hT : TapeAt blank s s.length T) (a : A) :
    TapeAt blank (s ++ [a]) (s.length + 1) (T.apply (a, .right)) := by
  refine ⟨by simp [TM.Tape.apply, TM.Move.shift, hT.1], ?_⟩
  unfold TM.whole
  funext i
  rw [tape_apply_absolute, hT.1, hT.2]
  split_ifs with hi
  · subst hi; simp [TM.Tape.absolute, TM.Tape.loaded]
  · cases i with
    | ofNat k =>
      have hkne : (k : ℤ) ≠ (s.length : ℤ) := hi
      simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero]
      by_cases hk : k < s.length
      · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_append_left hk]
      · have hkne' : k ≠ s.length := by omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    | negSucc k => rfl

lemma tapeAt_apply_set {A : Type} {blank : A} {s : List A} {pos : ℤ} {T : TM.Tape A}
    (hT : TapeAt blank s pos T) (h0 : 0 ≤ pos) (hlt : pos.toNat < s.length)
    (a : A) (m : TM.Move) :
    TapeAt blank (s.set pos.toNat a) (pos + m.shift) (T.apply (a, m)) := by
  refine ⟨by simp [TM.Tape.apply, hT.1], ?_⟩
  unfold TM.whole
  funext i
  rw [tape_apply_absolute, hT.1, hT.2]
  have hpos : (pos.toNat : ℤ) = pos := Int.toNat_of_nonneg h0
  split_ifs with hi
  · have hi' : i = (pos.toNat : ℤ) := hi.trans hpos.symm
    subst hi'
    simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero]
    rw [List.getElem?_eq_getElem (by simp; exact hlt), List.getElem_set_self]
    rfl
  · cases i with
    | ofNat k =>
      have hkne' : (k : ℤ) ≠ pos := hi
      have hkne : k ≠ pos.toNat := by omega
      simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero]
      by_cases hk : k < s.length
      · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simp; exact hk),
          List.getElem_set_ne hkne.symm]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    | negSucc k => rfl

lemma tapeAt_apply_erase_last {A : Type} {blank : A} {s : List A} {a : A} {T : TM.Tape A}
    (hT : TapeAt blank (s ++ [a]) s.length T) :
    TapeAt blank s (s.length - 1 : ℤ) (T.apply (blank, .left)) := by
  refine ⟨by simp [TM.Tape.apply, TM.Move.shift, hT.1]; ring, ?_⟩
  unfold TM.whole
  funext i
  rw [tape_apply_absolute, hT.1, hT.2]
  split_ifs with hi
  · subst hi; simp [TM.Tape.absolute, TM.Tape.loaded]
  · cases i with
    | ofNat k =>
      have hkne' : (k : ℤ) ≠ (s.length : ℤ) := hi
      have hkne : k ≠ s.length := by omega
      simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero]
      by_cases hk : k < s.length
      · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hk,
          List.getElem?_eq_getElem hk]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    | negSucc k => rfl

def tapeMap {A B : Type*} (f : A → B) (T : TM.Tape A) : TM.Tape B :=
  ⟨T.pos, fun i => f (T.view i)⟩

lemma tapeMap_view_zero {A B : Type*} (f : A → B) (T : TM.Tape A) :
    (tapeMap f T).view 0 = f (T.view 0) := rfl

lemma tapeMap_apply {A B : Type*} (f : A → B) (T : TM.Tape A) (a : A) (m : TM.Move) :
    tapeMap f (T.apply (a, m)) = (tapeMap f T).apply (f a, m) := by
  cases T with
  | mk pos view =>
    simp only [tapeMap, TM.Tape.apply]
    congr 1
    funext i
    split_ifs <;> rfl

lemma tapeMap_loaded {A B : Type*} (f : A → B) (blank : A) (s : List A) :
    tapeMap f (TM.Tape.loaded blank s) = TM.Tape.loaded (f blank) (s.map f) := by
  simp only [tapeMap, TM.Tape.loaded]
  congr 1
  funext i
  cases i with
  | ofNat n =>
    simp only [List.getElem?_map]
    cases s[n]? <;> rfl
  | negSucc n => rfl

lemma machine_run_add (M : Machine) (coins : ℕ → M.Choice) (c : Config M) (a b : ℕ) :
    run M coins c (a + b) = (run M coins c a).bind (fun c' => run M (fun k => coins (a + k)) c' b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero]
    cases run M coins c a <;> rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [run, ih]
    cases run M coins c a with
    | none => rfl
    | some c' => simp only [Option.bind_some]

lemma sq_run_add (M : SquareDecider) (coins : ℕ → M.Choice)
    (c : TM.Config M.Alphabet M.State M.Tapes) (a b : ℕ) :
    M.run coins c (a + b) = (M.run coins c a).bind (fun c' => M.run (fun k => coins (a + k)) c' b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero]
    cases M.run coins c a <;> rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [SquareDecider.run, ih]
    cases M.run coins c a with
    | none => rfl
    | some c' => simp only [Option.bind_some]

def xor3 (a b c : Bool) : Bool := xor a (xor b c)

def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma full_adder_nat (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = (xor3 a b c).toNat + 2 * (maj3 a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

end TMHelpers

/-! ## 5. Construction of the Nondeterministic Reduction Multiplier `M_mul` -/

section ReductionMachine

inductive MulAlpha (A_SQ : Type) where
  | bit (b : Bool)
  | sep
  | blank
  | sq (a : A_SQ)
  | mark
  deriving DecidableEq

namespace MulAlpha

def toSum {A_SQ : Type} : MulAlpha A_SQ → Fin 3 ⊕ (Bool ⊕ A_SQ)
  | .sep => Sum.inl 0
  | .blank => Sum.inl 1
  | .mark => Sum.inl 2
  | .bit b => Sum.inr (Sum.inl b)
  | .sq a => Sum.inr (Sum.inr a)

lemma toSum_injective {A_SQ : Type} : Function.Injective (toSum (A_SQ := A_SQ)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [toSum]

instance instFinite {A_SQ : Type} [Finite A_SQ] : Finite (MulAlpha A_SQ) :=
  Finite.of_injective toSum toSum_injective

def decodeSQ (M_SQ : SquareDecider) : MulAlpha M_SQ.Alphabet → M_SQ.Alphabet
  | .sq a => a
  | _ => M_SQ.blank

end MulAlpha

inductive WorkTape where
  | inp
  | out
  | wA
  | wB
  | wP
  | wTarget
  | wScratch
  | wScratch2
  deriving DecidableEq

namespace WorkTape

def toFin : WorkTape → Fin 8
  | .inp => 0
  | .out => 1
  | .wA => 2
  | .wB => 3
  | .wP => 4
  | .wTarget => 5
  | .wScratch => 6
  | .wScratch2 => 7

lemma toFin_injective : Function.Injective toFin := by
  intro x y h
  cases x <;> cases y <;> simp_all [toFin]

instance instFinite : Finite WorkTape := Finite.of_injective toFin toFin_injective

end WorkTape

abbrev MulTapes (T_SQ : Type) : Type := (Fin 3 × T_SQ) ⊕ WorkTape

abbrev MulChoice (C_SQ : Type) : Type := Bool × Fin 10 × C_SQ

inductive PadFactor where
  | f4
  | f9
  | f25
  deriving DecidableEq

namespace PadFactor

def val : PadFactor → ℕ
  | .f4 => 4
  | .f9 => 9
  | .f25 => 25

def toFin : PadFactor → Fin 3
  | .f4 => 0
  | .f9 => 1
  | .f25 => 2

lemma toFin_injective : Function.Injective toFin := by
  intro x y h
  cases x <;> cases y <;> simp_all [toFin]

instance instFinite : Finite PadFactor := Finite.of_injective toFin toFin_injective

end PadFactor

inductive CtrlState where
  | start
  | readX (step : Fin 10)
  | writeD (rem : Fin 10)
  | alignP
  | copyOut
  | rewindAll
  | prepN1_zeros (rem : Fin 7)
  | prepN1_copyA
  | prepN1_gap (rem : Fin 4)
  | prepN1_copyX
  | prepN1_padK
  | prepN1_tail (rem : Fin 5)
  | prepN2_seekY
  | prepN2_zeros (rem : Fin 7)
  | prepN2_copyB
  | prepN2_gap (rem : Fin 4)
  | prepN2_copyY
  | prepN2_padK
  | prepN2_tail (rem : Fin 5)
  | n3_rewind
  | n3_initA0
  | n3_initA1
  | n3_copyA
  | n3_addB (carry : Bool)
  | n3_seek2P
  | n3_add2P (carry : Bool)
  | n3_writeScratchZeros (rem : Fin 7)
  | n3_copySumAB
  | n3_erase2
  | n3_gap (rem : Fin 3)
  | n3_copyX2
  | n3_seekY2
  | n3_addY (carry : Bool)
  | n3_copyXY
  | n3_padK
  | n3_tail (rem : Fin 5)
  | chooseK0 (i : Fin 3)
  | chooseK1 (i : Fin 3) (b0 : Bool)
  | mulCarry (i : Fin 3) (f : PadFactor) (c : Fin 25)
  | stripZeros (i : Fin 3)
  | rewindTarget (i : Fin 3)
  | rewindTarget1 (i : Fin 3)
  | copyToSQ (i : Fin 3)
  | padZeros (i : Fin 3)
  | padZerosOdd (i : Fin 3)
  | padZerosEven (i : Fin 3)
  | cleanupSQ (i : Fin 3)
  | accept
  | reject
  deriving DecidableEq

namespace CtrlState

private def boolFin (b : Bool) : Fin 25 := if b then 1 else 0

private def toCode : CtrlState → Fin 49 × Fin 3 × Fin 3 × Fin 25
  | .start => (0, 0, 0, 0)
  | .readX s => (1, 0, 0, ⟨s.val, by omega⟩)
  | .writeD r => (2, 0, 0, ⟨r.val, by omega⟩)
  | .alignP => (3, 0, 0, 0)
  | .copyOut => (4, 0, 0, 0)
  | .rewindAll => (5, 0, 0, 0)
  | .prepN1_zeros r => (6, 0, 0, ⟨r.val, by omega⟩)
  | .prepN1_copyA => (7, 0, 0, 0)
  | .prepN1_gap r => (8, 0, 0, ⟨r.val, by omega⟩)
  | .prepN1_copyX => (9, 0, 0, 0)
  | .prepN1_padK => (10, 0, 0, 0)
  | .prepN1_tail r => (11, 0, 0, ⟨r.val, by omega⟩)
  | .prepN2_seekY => (12, 0, 0, 0)
  | .prepN2_zeros r => (13, 0, 0, ⟨r.val, by omega⟩)
  | .prepN2_copyB => (14, 0, 0, 0)
  | .prepN2_gap r => (15, 0, 0, ⟨r.val, by omega⟩)
  | .prepN2_copyY => (16, 0, 0, 0)
  | .prepN2_padK => (17, 0, 0, 0)
  | .prepN2_tail r => (18, 0, 0, ⟨r.val, by omega⟩)
  | .n3_rewind => (19, 0, 0, 0)
  | .n3_initA0 => (20, 0, 0, 0)
  | .n3_initA1 => (21, 0, 0, 0)
  | .n3_copyA => (22, 0, 0, 0)
  | .n3_addB c => (23, 0, 0, boolFin c)
  | .n3_seek2P => (24, 0, 0, 0)
  | .n3_add2P c => (25, 0, 0, boolFin c)
  | .n3_writeScratchZeros r => (26, 0, 0, ⟨r.val, by omega⟩)
  | .n3_copySumAB => (27, 0, 0, 0)
  | .n3_erase2 => (28, 0, 0, 0)
  | .n3_gap r => (29, 0, 0, ⟨r.val, by omega⟩)
  | .n3_copyX2 => (30, 0, 0, 0)
  | .n3_seekY2 => (31, 0, 0, 0)
  | .n3_addY c => (32, 0, 0, boolFin c)
  | .n3_copyXY => (33, 0, 0, 0)
  | .n3_padK => (34, 0, 0, 0)
  | .n3_tail r => (35, 0, 0, ⟨r.val, by omega⟩)
  | .chooseK0 i => (36, i, 0, 0)
  | .chooseK1 i b0 => (37, i, 0, boolFin b0)
  | .mulCarry i f c => (38, i, f.toFin, c)
  | .stripZeros i => (39, i, 0, 0)
  | .rewindTarget i => (40, i, 0, 0)
  | .rewindTarget1 i => (41, i, 0, 0)
  | .copyToSQ i => (42, i, 0, 0)
  | .padZeros i => (43, i, 0, 0)
  | .padZerosOdd i => (44, i, 0, 0)
  | .padZerosEven i => (45, i, 0, 0)
  | .cleanupSQ i => (46, i, 0, 0)
  | .accept => (47, 0, 0, 0)
  | .reject => (48, 0, 0, 0)

private lemma toCode_injective : Function.Injective toCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [toCode, boolFin]
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · rename_i b1 b2; cases b1 <;> cases b2 <;> simp_all
  · rename_i b1 b2; cases b1 <;> cases b2 <;> simp_all
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · rename_i b1 b2; cases b1 <;> cases b2 <;> simp_all
  · exact Fin.ext (by omega)
  · rename_i b1 b2; (cases b1; cases b2 <;> simp_all)
  · exact PadFactor.toFin_injective (by simp_all)

instance instFinite : Finite CtrlState := Finite.of_injective toCode toCode_injective

end CtrlState

abbrev MulState (Q_SQ : Type) : Type := (Fin 3 × Q_SQ) ⊕ CtrlState

section RuleHelpers

open scoped Classical

def stayAll {A T : Type} (heads : T → A) : T → A × TM.Move :=
  fun t => (heads t, .stay)

noncomputable def upd1W {T_SQ A_SQ : Type} (w : WorkTape) (v : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    MulTapes T_SQ → MulAlpha A_SQ × TM.Move :=
  Function.update (stayAll heads) (.inr w) v

noncomputable def upd2W {T_SQ A_SQ : Type} (w₁ : WorkTape) (v₁ : MulAlpha A_SQ × TM.Move)
    (w₂ : WorkTape) (v₂ : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    MulTapes T_SQ → MulAlpha A_SQ × TM.Move :=
  Function.update (upd1W w₁ v₁ heads) (.inr w₂) v₂

noncomputable def upd3W {T_SQ A_SQ : Type} (w₁ : WorkTape) (v₁ : MulAlpha A_SQ × TM.Move)
    (w₂ : WorkTape) (v₂ : MulAlpha A_SQ × TM.Move)
    (w₃ : WorkTape) (v₃ : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    MulTapes T_SQ → MulAlpha A_SQ × TM.Move :=
  Function.update (upd2W w₁ v₁ w₂ v₂ heads) (.inr w₃) v₃

noncomputable def upd4W {T_SQ A_SQ : Type} (w₁ : WorkTape) (v₁ : MulAlpha A_SQ × TM.Move)
    (w₂ : WorkTape) (v₂ : MulAlpha A_SQ × TM.Move)
    (w₃ : WorkTape) (v₃ : MulAlpha A_SQ × TM.Move)
    (w₄ : WorkTape) (v₄ : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    MulTapes T_SQ → MulAlpha A_SQ × TM.Move :=
  Function.update (upd3W w₁ v₁ w₂ v₂ w₃ v₃ heads) (.inr w₄) v₄

noncomputable def upd5W {T_SQ A_SQ : Type} (w₁ : WorkTape) (v₁ : MulAlpha A_SQ × TM.Move)
    (w₂ : WorkTape) (v₂ : MulAlpha A_SQ × TM.Move)
    (w₃ : WorkTape) (v₃ : MulAlpha A_SQ × TM.Move)
    (w₄ : WorkTape) (v₄ : MulAlpha A_SQ × TM.Move)
    (w₅ : WorkTape) (v₅ : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    MulTapes T_SQ → MulAlpha A_SQ × TM.Move :=
  Function.update (upd4W w₁ v₁ w₂ v₂ w₃ v₃ w₄ v₄ heads) (.inr w₅) v₅

noncomputable def updSQIn {T_SQ A_SQ : Type} (i : Fin 3) (inpSQ : T_SQ) (v : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    MulTapes T_SQ → MulAlpha A_SQ × TM.Move :=
  Function.update (stayAll heads) (.inl (i, inpSQ)) v

def stepMove {A : Type} (h : A) (m : TM.Move) : A × TM.Move := (h, m)

def writeRight {A : Type} (a : A) : A × TM.Move := (a, .right)

def writeLeft {A : Type} (a : A) : A × TM.Move := (a, .left)

def writeStay {A : Type} (a : A) : A × TM.Move := (a, .stay)

end RuleHelpers

open scoped Classical in
noncomputable def ctrlRule (M_SQ : SquareDecider) (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (heads : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet) :
    Option (MulState M_SQ.State × (MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move)) :=
  let bChoice := choice.1
  let dChoice := choice.2.1
  let hInp := heads (.inr .inp)
  let hA := heads (.inr .wA)
  let hB := heads (.inr .wB)
  let hP := heads (.inr .wP)
  let hT := heads (.inr .wTarget)
  let hS := heads (.inr .wScratch)
  let hS2 := heads (.inr .wScratch2)
  match q with
  | .accept => none
  | .reject => none
  | .start =>
    match hInp with
    | .sep => some (.inr .accept, stayAll heads)
    | .bit _ =>
      some (.inr (.readX 0),
        upd5W .wA (writeRight .mark) .wB (writeRight .mark) .wP (writeRight .mark)
          .wTarget (writeRight .mark) .wScratch2 (writeRight .mark) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .readX step =>
    match step.val with
    | 0 =>
      match hInp with
      | .sep => some (.inr (.writeD dChoice), upd1W .inp (stepMove hInp .right) heads)
      | .bit _ =>
        some (.inr (.readX 1),
          upd2W .wA (writeRight (.bit bChoice)) .wTarget (writeRight .mark) heads)
      | _ => some (.inr .reject, stayAll heads)
    | 1 =>
      some (.inr (.readX 2),
        upd2W .wA (writeRight (.bit bChoice)) .wTarget (writeRight .mark) heads)
    | 2 =>
      some (.inr (.readX 3),
        upd2W .wB (writeRight (.bit bChoice)) .wTarget (writeRight .mark) heads)
    | 3 =>
      some (.inr (.readX 4),
        upd2W .wB (writeRight (.bit bChoice)) .wTarget (writeRight .mark) heads)
    | 4 =>
      some (.inr (.readX 5),
        upd2W .wP (writeRight (.bit bChoice)) .wTarget (writeRight .mark) heads)
    | 5 =>
      some (.inr (.readX 6),
        upd2W .wP (writeRight (.bit bChoice)) .wTarget (writeRight .mark) heads)
    | 6 => some (.inr (.readX 7), upd1W .wTarget (writeRight .mark) heads)
    | 7 => some (.inr (.readX 8), upd1W .wTarget (writeRight .mark) heads)
    | 8 => some (.inr (.readX 9), upd1W .wTarget (writeRight .mark) heads)
    | _ =>
      some (.inr (.readX 0),
        upd2W .wTarget (writeRight .mark) .inp (stepMove hInp .right) heads)
  | .writeD rem =>
    if h0 : rem.val = 0 then
      some (.inr .alignP,
        upd3W .wA (stepMove hA .left) .wB (stepMove hB .left) .wP (stepMove hP .left) heads)
    else
      some (.inr (.writeD ⟨rem.val - 1, by omega⟩),
        upd1W .wTarget (writeRight .mark) heads)
  | .alignP =>
    match hInp with
    | .bit _ =>
      some (.inr .alignP,
        upd2W .inp (stepMove hInp .right) .wP (stepMove hP .left) heads)
    | .blank =>
      some (.inr .copyOut,
        upd2W .inp (stepMove hInp .left) .wP (stepMove hP .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .copyOut =>
    match hP with
    | .bit b =>
      some (.inr .copyOut,
        upd2W .out (writeRight (.bit b)) .wP (stepMove hP .right) heads)
    | .blank =>
      some (.inr .rewindAll,
        upd3W .inp (stepMove hInp .left) .wP (stepMove hP .left)
          .wA (stepMove hA .stay) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .rewindAll =>
    if hInp = .blank ∧ hA = .mark ∧ hB = .mark ∧ hP = .mark then
      some (.inr (.prepN1_zeros 6),
        upd5W .inp (stepMove hInp .right) .wA (stepMove hA .right)
          .wB (stepMove hB .right) .wP (stepMove hP .right)
          .wScratch (writeRight .mark) heads)
    else
      let mInp := if hInp = .blank then TM.Move.stay else TM.Move.left
      let mA := if hA = .mark then TM.Move.stay else TM.Move.left
      let mB := if hB = .mark then TM.Move.stay else TM.Move.left
      let mP := if hP = .mark then TM.Move.stay else TM.Move.left
      some (.inr .rewindAll,
        upd4W .inp (stepMove hInp mInp) .wA (stepMove hA mA)
          .wB (stepMove hB mB) .wP (stepMove hP mP) heads)
  | .prepN1_zeros rem =>
    if h0 : rem.val = 0 then
      some (.inr .prepN1_copyA, stayAll heads)
    else
      some (.inr (.prepN1_zeros ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .prepN1_copyA =>
    match hA with
    | .bit b =>
      some (.inr .prepN1_copyA,
        upd2W .wScratch (writeRight (.bit b)) .wA (stepMove hA .right) heads)
    | .blank => some (.inr (.prepN1_gap 3), stayAll heads)
    | _ => some (.inr .reject, stayAll heads)
  | .prepN1_gap rem =>
    if h0 : rem.val = 0 then
      some (.inr .prepN1_copyX, stayAll heads)
    else
      some (.inr (.prepN1_gap ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .prepN1_copyX =>
    match hInp with
    | .bit b =>
      some (.inr .prepN1_copyX,
        upd2W .wScratch (writeRight (.bit b)) .inp (stepMove hInp .right) heads)
    | .sep => some (.inr .prepN1_padK, upd1W .inp (stepMove hInp .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .prepN1_padK =>
    match hInp with
    | .bit _ =>
      some (.inr .prepN1_padK,
        upd2W .wScratch (writeRight (.bit false)) .inp (stepMove hInp .left) heads)
    | .blank => some (.inr (.prepN1_tail 4), upd1W .inp (stepMove hInp .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .prepN1_tail rem =>
    if h0 : rem.val = 0 then
      some (.inr (.chooseK0 0), upd1W .wScratch (writeRight (.bit true)) heads)
    else
      some (.inr (.prepN1_tail ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .prepN2_seekY =>
    match hInp with
    | .bit _ => some (.inr .prepN2_seekY, upd1W .inp (stepMove hInp .right) heads)
    | .sep =>
      some (.inr (.prepN2_zeros 6), upd1W .inp (stepMove hInp .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .prepN2_zeros rem =>
    if h0 : rem.val = 0 then
      some (.inr .prepN2_copyB, stayAll heads)
    else
      some (.inr (.prepN2_zeros ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .prepN2_copyB =>
    match hB with
    | .bit b =>
      some (.inr .prepN2_copyB,
        upd2W .wScratch (writeRight (.bit b)) .wB (stepMove hB .right) heads)
    | .blank => some (.inr (.prepN2_gap 3), stayAll heads)
    | _ => some (.inr .reject, stayAll heads)
  | .prepN2_gap rem =>
    if h0 : rem.val = 0 then
      some (.inr .prepN2_copyY, stayAll heads)
    else
      some (.inr (.prepN2_gap ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .prepN2_copyY =>
    match hInp with
    | .bit b =>
      some (.inr .prepN2_copyY,
        upd2W .wScratch (writeRight (.bit b)) .inp (stepMove hInp .right) heads)
    | .blank => some (.inr .prepN2_padK, upd1W .inp (stepMove hInp .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .prepN2_padK =>
    match hInp with
    | .bit _ =>
      some (.inr .prepN2_padK,
        upd2W .wScratch (writeRight (.bit false)) .inp (stepMove hInp .left) heads)
    | .sep => some (.inr (.prepN2_tail 4), upd1W .inp (stepMove hInp .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .prepN2_tail rem =>
    if h0 : rem.val = 0 then
      some (.inr (.chooseK0 1), upd1W .wScratch (writeRight (.bit true)) heads)
    else
      some (.inr (.prepN2_tail ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .n3_rewind =>
    if hInp = .blank ∧ hA = .mark ∧ hB = .mark ∧ hP = .mark then
      some (.inr .n3_initA0,
        upd4W .inp (stepMove hInp .right) .wA (stepMove hA .right)
          .wB (stepMove hB .right) .wP (stepMove hP .right) heads)
    else
      let mInp := if hInp = .blank then TM.Move.stay else TM.Move.left
      let mA := if hA = .mark then TM.Move.stay else TM.Move.left
      let mB := if hB = .mark then TM.Move.stay else TM.Move.left
      let mP := if hP = .mark then TM.Move.stay else TM.Move.left
      some (.inr .n3_rewind,
        upd4W .inp (stepMove hInp mInp) .wA (stepMove hA mA)
          .wB (stepMove hB mB) .wP (stepMove hP mP) heads)
  | .n3_initA0 =>
    some (.inr .n3_initA1, upd1W .wScratch2 (writeRight (.bit false)) heads)
  | .n3_initA1 =>
    some (.inr .n3_copyA, upd1W .wScratch2 (writeRight (.bit false)) heads)
  | .n3_copyA =>
    match hA with
    | .bit ba =>
      some (.inr .n3_copyA,
        upd3W .wScratch2 (writeRight (.bit ba)) .wA (stepMove hA .right)
          .wB (stepMove hB .right) heads)
    | .blank =>
      some (.inr (.n3_addB false),
        upd2W .wB (stepMove hB .left) .wScratch2 (stepMove hS2 .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_addB carry =>
    match hB with
    | .bit bb =>
      match hS2 with
      | .bit ba =>
        some (.inr (.n3_addB (maj3 ba bb carry)),
          upd2W .wScratch2 (writeLeft (.bit (xor3 ba bb carry)))
            .wB (stepMove hB .left) heads)
      | _ => some (.inr .reject, stayAll heads)
    | .mark =>
      some (.inr .n3_seek2P, upd1W .wScratch2 (writeStay (.bit carry)) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_seek2P =>
    match hP with
    | .bit _ =>
      some (.inr .n3_seek2P,
        upd2W .wP (stepMove hP .right) .wScratch2 (stepMove hS2 .right) heads)
    | .blank =>
      some (.inr (.n3_add2P false),
        upd2W .wP (stepMove hP .left) .wScratch2 (stepMove hS2 .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_add2P carry =>
    match hP with
    | .bit bp =>
      match hS2 with
      | .bit bs =>
        some (.inr (.n3_add2P (maj3 bs bp carry)),
          upd2W .wScratch2 (writeLeft (.bit (xor3 bs bp carry)))
            .wP (stepMove hP .left) heads)
      | _ => some (.inr .reject, stayAll heads)
    | .mark =>
      some (.inr (.n3_writeScratchZeros 6),
        upd2W .wScratch2 (writeStay (.bit carry)) .wScratch (writeRight .mark) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_writeScratchZeros rem =>
    if h0 : rem.val = 0 then
      some (.inr .n3_copySumAB, stayAll heads)
    else
      some (.inr (.n3_writeScratchZeros ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .n3_copySumAB =>
    match hS2 with
    | .bit b =>
      some (.inr .n3_copySumAB,
        upd2W .wScratch (writeRight (.bit b)) .wScratch2 (stepMove hS2 .right) heads)
    | .blank =>
      some (.inr .n3_erase2, upd1W .wScratch2 (stepMove hS2 .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_erase2 =>
    match hS2 with
    | .bit _ =>
      some (.inr .n3_erase2, upd1W .wScratch2 (writeLeft .blank) heads)
    | .mark =>
      some (.inr (.n3_gap 2), upd1W .wScratch2 (stepMove hS2 .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_gap rem =>
    if h0 : rem.val = 0 then
      some (.inr .n3_copyX2, upd1W .wScratch2 (writeRight (.bit false)) heads)
    else
      some (.inr (.n3_gap ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .n3_copyX2 =>
    match hInp with
    | .bit bx =>
      some (.inr .n3_copyX2,
        upd2W .wScratch2 (writeRight (.bit bx)) .inp (stepMove hInp .right) heads)
    | .sep => some (.inr .n3_seekY2, upd1W .inp (stepMove hInp .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_seekY2 =>
    match hInp with
    | .bit _ => some (.inr .n3_seekY2, upd1W .inp (stepMove hInp .right) heads)
    | .blank =>
      some (.inr (.n3_addY false),
        upd2W .inp (stepMove hInp .left) .wScratch2 (stepMove hS2 .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_addY carry =>
    match hInp with
    | .bit by_ =>
      match hS2 with
      | .bit bx =>
        some (.inr (.n3_addY (maj3 bx by_ carry)),
          upd2W .wScratch2 (writeLeft (.bit (xor3 bx by_ carry)))
            .inp (stepMove hInp .left) heads)
      | _ => some (.inr .reject, stayAll heads)
    | .sep =>
      some (.inr .n3_copyXY,
        upd2W .wScratch2 (writeStay (.bit carry)) .inp (stepMove hInp .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_copyXY =>
    match hS2 with
    | .bit b =>
      some (.inr .n3_copyXY,
        upd2W .wScratch (writeRight (.bit b)) .wScratch2 (stepMove hS2 .right) heads)
    | .blank => some (.inr .n3_padK, stayAll heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_padK =>
    match hInp with
    | .bit _ =>
      some (.inr .n3_padK,
        upd2W .wScratch (writeRight (.bit false)) .inp (stepMove hInp .left) heads)
    | .blank => some (.inr (.n3_tail 4), upd1W .inp (stepMove hInp .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .n3_tail rem =>
    if h0 : rem.val = 0 then
      some (.inr (.chooseK0 2), upd1W .wScratch (writeRight (.bit true)) heads)
    else
      some (.inr (.n3_tail ⟨rem.val - 1, by omega⟩),
        upd1W .wScratch (writeRight (.bit false)) heads)
  | .chooseK0 i =>
    some (.inr (.chooseK1 i bChoice), stayAll heads)
  | .chooseK1 i b0 =>
    let f := if !b0 then PadFactor.f4 else if !bChoice then PadFactor.f9 else PadFactor.f25
    some (.inr (.mulCarry i f 0), upd1W .wScratch (stepMove hS .left) heads)
  | .mulCarry i f c =>
    match hS with
    | .bit b =>
      let v := f.val * b.toNat + c.val
      have hc' : v / 2 < 25 := by
        cases f <;> cases b <;> simp [PadFactor.val, v] <;> omega
      let bitOut := (v % 2 == 1)
      some (.inr (.mulCarry i f ⟨v / 2, hc'⟩),
        upd1W .wScratch (writeLeft (.bit bitOut)) heads)
    | .mark =>
      if c.val = 0 then
        some (.inr (.stripZeros i), upd1W .wScratch (stepMove hS .right) heads)
      else
        some (.inr .reject, stayAll heads)
    | _ => some (.inr .reject, stayAll heads)
  | .stripZeros i =>
    match hS with
    | .bit false =>
      some (.inr (.stripZeros i), upd1W .wScratch (stepMove hS .right) heads)
    | .bit true =>
      some (.inr (.rewindTarget i), upd1W .wTarget (stepMove hT .left) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .rewindTarget i =>
    match hT with
    | .mark =>
      some (.inr (.rewindTarget i), upd1W .wTarget (stepMove hT .left) heads)
    | .blank =>
      some (.inr (.rewindTarget1 i), upd1W .wTarget (stepMove hT .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .rewindTarget1 i =>
    some (.inr (.copyToSQ i), upd1W .wTarget (stepMove hT .right) heads)
  | .copyToSQ i =>
    match hS with
    | .bit b =>
      match hT with
      | .mark =>
        let o1 := upd2W .wScratch (stepMove hS .right) .wTarget (stepMove hT .right) heads
        some (.inr (.copyToSQ i),
          Function.update o1 (.inl (i, M_SQ.input)) (writeRight (.sq (M_SQ.bit b))))
      | _ => some (.inr .reject, stayAll heads)
    | .blank => some (.inr (.padZeros i), stayAll heads)
    | _ => some (.inr .reject, stayAll heads)
  | .padZeros i =>
    match hT with
    | .blank =>
      let o1 := upd1W .wScratch (stepMove hS .left) heads
      some (.inr (.cleanupSQ i),
        Function.update o1 (.inl (i, M_SQ.input))
          (stepMove (heads (.inl (i, M_SQ.input))) .left))
    | .mark =>
      some (.inr (.padZerosOdd i), upd1W .wTarget (stepMove hT .right) heads)
    | _ => some (.inr .reject, stayAll heads)
  | .padZerosOdd i =>
    match hT with
    | .mark =>
      let o1 := upd1W .wTarget (stepMove hT .right) heads
      some (.inr (.padZerosEven i),
        Function.update o1 (.inl (i, M_SQ.input)) (writeRight (.sq (M_SQ.bit false))))
    | _ => some (.inr .reject, stayAll heads)
  | .padZerosEven i =>
    some (.inr (.padZeros i),
      updSQIn i M_SQ.input (writeRight (.sq (M_SQ.bit false))) heads)
  | .cleanupSQ i =>
    let hSQ := heads (.inl (i, M_SQ.input))
    if hSQ = .blank ∧ hS = .mark then
      let o0 := Function.update (stayAll heads) (.inl (i, M_SQ.input)) (stepMove hSQ .right)
      match i.val with
      | 0 =>
        some (.inr .prepN2_seekY,
          Function.update o0 (.inr .wScratch) (stepMove hS .right))
      | 1 =>
        some (.inr .n3_rewind,
          Function.update o0 (.inr .wScratch) (.blank, .stay))
      | _ =>
        some (.inl (0, M_SQ.start),
          Function.update o0 (.inr .wScratch) (.blank, .stay))
    else
      let opS : MulAlpha M_SQ.Alphabet × TM.Move :=
        if hS = .mark then (hS, .stay) else (.blank, .left)
      let mSQ : TM.Move := if hSQ = .blank then .stay else .left
      let o1 := upd1W .wScratch opS heads
      some (.inr (.cleanupSQ i),
        Function.update o1 (.inl (i, M_SQ.input)) (stepMove hSQ mSQ))

noncomputable def mulRule (M_SQ : SquareDecider) (choice : MulChoice M_SQ.Choice) :
    TM.Rule (MulAlpha M_SQ.Alphabet) (MulState M_SQ.State) (MulTapes M_SQ.Tapes)
  | .inr q, heads => ctrlRule M_SQ choice q heads
  | .inl (i, q_sq), heads =>
    let sqHeads : M_SQ.Tapes → M_SQ.Alphabet := fun t => MulAlpha.decodeSQ M_SQ (heads (.inl (i, t)))
    match M_SQ.rule choice.2.2 q_sq sqHeads with
    | some (q_sq', sqOps) =>
      let ops : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move
        | .inl (j, t) =>
          if j = i then (.sq (sqOps t).1, (sqOps t).2)
          else (heads (.inl (j, t)), .stay)
        | .inr w => (heads (.inr w), .stay)
      some (.inl (i, q_sq'), ops)
    | none =>
      if M_SQ.accepts q_sq then
        match i.val with
        | 0 => some (.inl (1, M_SQ.start), stayAll heads)
        | 1 => some (.inl (2, M_SQ.start), stayAll heads)
        | _ => some (.inr .accept, stayAll heads)
      else
        none

@[reducible] noncomputable def M_mul (M_SQ : SquareDecider) : Machine where
  Alphabet := MulAlpha M_SQ.Alphabet
  State := MulState M_SQ.State
  Tapes := MulTapes M_SQ.Tapes
  Choice := MulChoice M_SQ.Choice
  bit := MulAlpha.bit
  bit_injective := by intro x y h; injection h
  sep := MulAlpha.sep
  blank := MulAlpha.blank
  markers := fun b => ⟨by simp, by simp⟩
  sep_ne_blank := by simp
  input := .inr .inp
  output := .inr .out
  offset := fun _ => 0
  start := .inr .start
  rule := mulRule M_SQ
  accepts := fun s => match s with | .inr .accept => true | _ => false
  layout := none

end ReductionMachine

/-! ## 6. Soundness of `M_mul` (`M_mul_sound`) -/

section Soundness

section ListBitHelpers

lemma bitValue_take_succ {s : List Bool} {k : ℕ} (hk : k < s.length) :
    bitValue (s.take (k + 1)) = 2 * bitValue (s.take k) + s[k].toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, bitValue_append]
  simp only [List.length_singleton, pow_one, bitValue_cons, List.length_nil, pow_zero,
    bitValue_nil, Nat.mul_one, Nat.add_zero]
  ring

lemma bitValue_drop_set {s : List Bool} {k : ℕ} (hk : k < s.length) (b : Bool) :
    (s.set k b).drop k = b :: s.drop (k + 1) := by
  have hdrop : (s.set k b).drop k =
      (s.set k b)[k]'(by simp; exact hk) :: (s.set k b).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; exact hk)]
  rw [hdrop, List.getElem_set_self]
  congr 1
  exact List.drop_set_of_lt (Nat.lt_succ_self k)

lemma list_set_take {α : Type*} {s : List α} {k : ℕ} (b : α) :
    (s.set k b).take k = s.take k := by
  induction s generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k => simp [List.set_cons_succ, List.take_succ_cons, ih]

lemma list_map_set {α β : Type*} (f : α → β) (s : List α) (k : ℕ) (a : α) :
    (s.map f).set k (f a) = (s.set k a).map f := by
  induction s generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.map_cons, List.set_cons_succ, ih]

lemma list_drop_length_le {α : Type*} {s : List α} {k : ℕ} (hk : s.length ≤ k) :
    s.drop k = [] := List.drop_eq_nil_of_le hk

lemma list_getElem_congr_val {α : Type*} {s : List α} {i j : ℕ} {hi : i < s.length}
    (h : i = j) {hj : j < s.length} : s[i] = s[j] := by
  subst h; rfl

lemma tapeAt_replicate_append {A : Type} {blank : A} {k : ℕ} {a b : A} {T : TM.Tape A}
    (hT : TapeAt blank (List.replicate k a) k T) :
    TapeAt blank (List.replicate k a ++ [b]) (k + 1) (T.apply (b, .right)) := by
  have hT' : TapeAt blank (List.replicate k a) (List.replicate k a).length T := by
    simpa [List.length_replicate] using hT
  simpa [List.length_replicate] using tapeAt_apply_append hT' b

lemma tapeAt_mark_bits_append {A_SQ : Type} {s : List Bool} {L : ℕ}
    {T : TM.Tape (MulAlpha A_SQ)} (hL : s.length = L)
    (hT : TapeAt .blank (.mark :: s.map .bit) (1 + L) T) (b : Bool) :
    TapeAt .blank (.mark :: (s ++ [b]).map .bit) (1 + (L + 1)) (T.apply (.bit b, .right)) := by
  have hT' : TapeAt .blank (.mark :: s.map .bit)
      (((.mark : MulAlpha A_SQ) :: s.map MulAlpha.bit).length : ℤ) T := by
    simpa [List.length_cons, List.length_map, hL, Nat.cast_add, add_comm] using hT
  have hap := tapeAt_apply_append hT' (.bit b)
  rw [show (MulAlpha.mark :: s.map (MulAlpha.bit (A_SQ := A_SQ))) ++ [MulAlpha.bit b] =
      MulAlpha.mark :: (s ++ [b]).map MulAlpha.bit by simp] at hap
  have hpos : (((MulAlpha.mark : MulAlpha A_SQ) :: s.map MulAlpha.bit).length : ℤ) + 1 =
      1 + ((L + 1 : ℕ) : ℤ) := by
    simp [hL]; omega
  rw [hpos] at hap
  exact hap

lemma tapeAt_map_bit_view {A_SQ : Type} {s : List Bool} {pos : ℤ}
    {T : TM.Tape (MulAlpha A_SQ)}
    (hT : TapeAt (.blank : MulAlpha A_SQ) (.mark :: s.map .bit) pos T) :
    T.view 0 =
      (if pos = 0 then .mark
       else if _ : 1 ≤ pos ∧ pos.toNat - 1 < s.length then .bit s[pos.toNat - 1]
       else .blank) := by
  split_ifs with h0 h1
  · subst h0
    exact tapeAt_view_zero_of_lt hT (le_refl _) (by simp)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, pos = (m + 1 : ℕ) := ⟨pos.toNat - 1, by omega⟩
    subst hm
    have hlt : ((m + 1 : ℕ) : ℤ).toNat <
        ((MulAlpha.mark : MulAlpha A_SQ) :: s.map MulAlpha.bit).length := by
      simp only [Int.toNat_natCast, List.length_cons, List.length_map]; omega
    have hv := tapeAt_view_zero_of_lt hT (by omega) hlt
    rw [hv]
    simp
  · by_cases hneg : pos < 0
    · exact tapeAt_view_zero_of_neg hT hneg
    · have hge : (((MulAlpha.mark : MulAlpha A_SQ) :: s.map MulAlpha.bit).length : ℤ) ≤ pos := by
        simp only [List.length_cons, List.length_map]; omega
      exact tapeAt_view_zero_of_ge hT hge

lemma tapeAt_inp_view {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {pos : ℤ}
    {T : TM.Tape (MulAlpha M_SQ.Alphabet)}
    (hT : TapeAt .blank ((List.ofFn x).map .bit ++ [.sep] ++ (List.ofFn y).map .bit) pos T) :
    T.view 0 =
      (if h1 : 0 ≤ pos ∧ pos.toNat < n then .bit (x ⟨pos.toNat, h1.2⟩)
       else if pos = n then .sep
       else if h2 : (n + 1 : ℤ) ≤ pos ∧ pos.toNat - (n + 1) < n then
         .bit (y ⟨pos.toNat - (n + 1), h2.2⟩)
       else .blank) := by
  have hlen : ((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)) ++
      [MulAlpha.sep] ++ (List.ofFn y).map MulAlpha.bit).length = 2 * n + 1 := by
    simp [List.length_ofFn]; omega
  split_ifs with h1 hsep h2
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, pos = k := ⟨pos.toNat, (Int.toNat_of_nonneg h1.1).symm⟩
    subst hk
    have hlt : (k : ℤ).toNat < ((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)) ++
        [MulAlpha.sep] ++ (List.ofFn y).map MulAlpha.bit).length := by rw [hlen]; simp; omega
    have hv := tapeAt_view_zero_of_lt hT h1.1 hlt
    rw [hv]
    have hidx : k < ((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length := by
      simp [List.length_ofFn]; exact h1.2
    simp only [Int.toNat_natCast, List.append_assoc, List.getElem_append_left hidx,
      List.getElem_map, List.getElem_ofFn]
  · subst hsep
    have hlt : (n : ℤ).toNat < ((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)) ++
        [MulAlpha.sep] ++ (List.ofFn y).map MulAlpha.bit).length := by
      rw [hlen]; simp; omega
    have hv := tapeAt_view_zero_of_lt hT (Int.natCast_nonneg n) hlt
    rw [hv]
    have hge : ((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length ≤ n := by
      simp [List.length_ofFn]
    have hpos : (n : ℤ).toNat = n := Int.toNat_natCast n
    simp only [hpos, List.append_assoc, List.getElem_append_right hge,
      List.length_map, List.length_ofFn, Nat.sub_self]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, pos = (n + 1 + k : ℕ) := by
      refine ⟨pos.toNat - (n + 1), ?_⟩
      push_cast; omega
    subst hk
    have hlt : ((n + 1 + k : ℕ) : ℤ).toNat <
        ((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)) ++
        [MulAlpha.sep] ++ (List.ofFn y).map MulAlpha.bit).length := by
      rw [hlen]; simp; omega
    have hv := tapeAt_view_zero_of_lt hT (by omega) hlt
    rw [hv]
    have hge : ((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length ≤
        n + 1 + k := by
      simp [List.length_ofFn]; omega
    simp only [Int.toNat_natCast, List.append_assoc, List.getElem_append_right hge,
      List.length_map, List.length_ofFn, show n + 1 + k - n = k + 1 by omega]
    have hk1_lt : k + 1 < ([MulAlpha.sep] ++ List.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))
        (List.ofFn y)).length := by
      simp [List.length_ofFn]; omega
    change ([MulAlpha.sep] ++ List.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))
        (List.ofFn y))[k + 1]'hk1_lt =
      MulAlpha.bit (y ⟨(n + 1 + k) - (n + 1), h2.2⟩)
    simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn]
    congr 1; congr 1; apply Fin.ext; dsimp only; omega
  · by_cases hneg : pos < 0
    · exact tapeAt_view_zero_of_neg hT hneg
    · have hge : (((List.ofFn x).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)) ++
          [MulAlpha.sep] ++ (List.ofFn y).map MulAlpha.bit).length : ℤ) ≤ pos := by
        rw [hlen]; omega
      exact tapeAt_view_zero_of_ge hT hge

lemma bitValue_eq_zero_of_all_not {xs : List Bool} (h : xs.all (!·) = true) :
    bitValue xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1, bitValue_cons, Bool.toNat_false, zero_mul, zero_add]
    exact ih h.2

lemma mulCarry_step_inv {C : ℕ} {sOrig sCurr : List Bool} {k c : ℕ}
    (hk : k < sOrig.length) (hlen : sCurr.length = sOrig.length)
    (_hpref : sCurr.take k = sOrig.take k)
    (hinv : C * bitValue sOrig =
      (C * bitValue (sOrig.take (k + 1)) + c) * 2 ^ (sOrig.length - (k + 1)) +
        bitValue (sCurr.drop (k + 1))) :
    let v := C * sOrig[k].toNat + c
    let bitOut := (v % 2 == 1)
    C * bitValue sOrig =
      (C * bitValue (sOrig.take k) + v / 2) * 2 ^ (sOrig.length - k) +
        bitValue ((sCurr.set k bitOut).drop k) := by
  intro v bitOut
  have hk_curr : k < sCurr.length := by omega
  rw [bitValue_drop_set hk_curr, bitValue_cons]
  have hlen_drop : ((sCurr.drop (k + 1))).length = sOrig.length - (k + 1) := by
    simp [List.length_drop, hlen]
  rw [hlen_drop]
  rw [bitValue_take_succ hk] at hinv
  have hmod : bitOut.toNat = v % 2 := by
    rcases Nat.mod_two_eq_zero_or_one v with hm0 | hm1
    · simp [bitOut, hm0]
    · simp [bitOut, hm1]
  have hpow : 2 ^ (sOrig.length - k) = 2 * 2 ^ (sOrig.length - (k + 1)) := by
    rw [← pow_succ', show sOrig.length - (k + 1) + 1 = sOrig.length - k by omega]
  rw [hpow]
  have hv_eq : 2 * (v / 2) + bitOut.toNat = v := by
    rw [hmod]; omega
  calc C * bitValue sOrig
      = (C * (2 * bitValue (sOrig.take k) + sOrig[k].toNat) + c) * 2 ^ (sOrig.length - (k + 1)) +
          bitValue (sCurr.drop (k + 1)) := hinv
    _ = (2 * (C * bitValue (sOrig.take k)) + v) * 2 ^ (sOrig.length - (k + 1)) +
          bitValue (sCurr.drop (k + 1)) := by ring
    _ = (2 * (C * bitValue (sOrig.take k)) + (2 * (v / 2) + bitOut.toNat)) *
          2 ^ (sOrig.length - (k + 1)) + bitValue (sCurr.drop (k + 1)) := by rw [hv_eq]
    _ = (C * bitValue (sOrig.take k) + v / 2) * (2 * 2 ^ (sOrig.length - (k + 1))) +
          (bitOut.toNat * 2 ^ (sOrig.length - (k + 1)) + bitValue (sCurr.drop (k + 1))) := by ring

lemma add_step_inv {x y acc : List Bool} {k : ℕ} (carry : Bool)
    (hlen_y : y.length = x.length) (hlen_acc : acc.length = x.length + 1)
    (hk : k < x.length)
    (_hpref : acc.take (k + 1) = false :: x.take k)
    (hinv : bitValue x + bitValue y =
      (bitValue (x.take (k + 1)) + bitValue (y.take (k + 1)) + carry.toNat) *
        2 ^ (x.length - (k + 1)) + bitValue (acc.drop (k + 2))) :
    bitValue x + bitValue y =
      (bitValue (x.take k) + bitValue (y.take k) + (maj3 x[k] y[k] carry).toNat) *
        2 ^ (x.length - k) +
        bitValue ((acc.set (k + 1) (xor3 x[k] y[k] carry)).drop (k + 1)) := by
  have hk1_acc : k + 1 < acc.length := by omega
  have hk_y : k < y.length := by omega
  rw [bitValue_drop_set hk1_acc, bitValue_cons]
  have hlen_drop : (acc.drop (k + 1 + 1)).length = x.length - (k + 1) := by
    simp [List.length_drop, hlen_acc]
  rw [hlen_drop]
  rw [show k + 1 + 1 = k + 2 by omega] at hlen_drop ⊢
  rw [bitValue_take_succ hk, bitValue_take_succ hk_y] at hinv
  have hpow : 2 ^ (x.length - k) = 2 * 2 ^ (x.length - (k + 1)) := by
    rw [← pow_succ', show x.length - (k + 1) + 1 = x.length - k by omega]
  have hfa := full_adder_nat x[k] y[k] carry
  rw [hpow]
  calc bitValue x + bitValue y
      = (2 * bitValue (x.take k) + x[k].toNat + (2 * bitValue (y.take k) + y[k].toNat) +
          carry.toNat) * 2 ^ (x.length - (k + 1)) + bitValue (acc.drop (k + 2)) := hinv
    _ = (2 * (bitValue (x.take k) + bitValue (y.take k)) +
          (x[k].toNat + y[k].toNat + carry.toNat)) * 2 ^ (x.length - (k + 1)) +
          bitValue (acc.drop (k + 2)) := by ring
    _ = (2 * (bitValue (x.take k) + bitValue (y.take k)) +
          ((xor3 x[k] y[k] carry).toNat + 2 * (maj3 x[k] y[k] carry).toNat)) *
          2 ^ (x.length - (k + 1)) + bitValue (acc.drop (k + 2)) := by rw [hfa]
    _ = (bitValue (x.take k) + bitValue (y.take k) + (maj3 x[k] y[k] carry).toNat) *
          (2 * 2 ^ (x.length - (k + 1))) +
          ((xor3 x[k] y[k] carry).toNat * 2 ^ (x.length - (k + 1)) +
            bitValue (acc.drop (k + 2))) := by ring

end ListBitHelpers

structure GuessData (n : ℕ) where
  aBits : List Bool
  bBits : List Bool
  pBits : List Bool
  d : ℕ
  ha : aBits.length = 2 * n
  hb : bBits.length = 2 * n
  hp : pBits.length = 2 * n
  hd : d < 10

def NVal {n : ℕ} (x y : Word n) (g : GuessData n) : Fin 3 → ℕ
  | 0 => bitValue g.aBits * 2 ^ (2 * (n + 4)) + 2 ^ (n + 5) * bitValue (List.ofFn x) + 1
  | 1 => bitValue g.bBits * 2 ^ (2 * (n + 4)) + 2 ^ (n + 5) * bitValue (List.ofFn y) + 1
  | 2 => (bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits) * 2 ^ (2 * (n + 4)) +
      2 ^ (n + 5) * (bitValue (List.ofFn x) + bitValue (List.ofFn y)) + 1

def bitsN1 {n : ℕ} (x : Word n) (a : List Bool) : List Bool :=
  List.replicate 6 false ++ a ++ [false, false, false] ++ List.ofFn x ++
    List.replicate (n + 4) false ++ [true]

def bitsN2 {n : ℕ} (y : Word n) (b : List Bool) : List Bool :=
  List.replicate 6 false ++ b ++ [false, false, false] ++ List.ofFn y ++
    List.replicate (n + 4) false ++ [true]

def bitsN3 (n : ℕ) (sumAB sumXY : List Bool) : List Bool :=
  List.replicate 6 false ++ sumAB ++ [false, false] ++ sumXY ++
    List.replicate (n + 4) false ++ [true]

lemma bitsN1_val {n : ℕ} (x y : Word n) (g : GuessData n) :
    bitValue (bitsN1 x g.aBits) = NVal x y g 0 ∧ (bitsN1 x g.aBits).length = 4 * n + 14 := by
  have hlen : (bitsN1 x g.aBits).length = 4 * n + 14 := by
    simp [bitsN1, g.ha, List.length_ofFn]; omega
  refine ⟨?_, hlen⟩
  simp only [bitsN1, bitValue_append, bitValue_replicate_false, Nat.zero_mul, Nat.zero_add,
    List.length_cons, List.length_nil, List.length_replicate, List.length_ofFn]
  simp only [bitValue_cons, bitValue_nil, Bool.toNat_false, Bool.toNat_true, List.length_nil,
    pow_zero]
  simp only [NVal]
  have hp1 : 2 ^ (2 * (n + 4)) = 2 ^ (n + 8 + n) := by congr 1; omega
  have hp2 : 2 ^ (n + 5) = 2 ^ (n + 4 + 1) := by congr 1
  rw [hp1, hp2]
  ring

lemma bitsN2_val {n : ℕ} (x y : Word n) (g : GuessData n) :
    bitValue (bitsN2 y g.bBits) = NVal x y g 1 ∧ (bitsN2 y g.bBits).length = 4 * n + 14 := by
  have hlen : (bitsN2 y g.bBits).length = 4 * n + 14 := by
    simp [bitsN2, g.hb, List.length_ofFn]; omega
  refine ⟨?_, hlen⟩
  simp only [bitsN2, bitValue_append, bitValue_replicate_false, Nat.zero_mul, Nat.zero_add,
    List.length_cons, List.length_nil, List.length_replicate, List.length_ofFn]
  simp only [bitValue_cons, bitValue_nil, Bool.toNat_false, Bool.toNat_true, List.length_nil,
    pow_zero]
  simp only [NVal]
  have hp1 : 2 ^ (2 * (n + 4)) = 2 ^ (n + 8 + n) := by congr 1; omega
  have hp2 : 2 ^ (n + 5) = 2 ^ (n + 4 + 1) := by congr 1
  rw [hp1, hp2]
  ring

lemma bitsN3_val {n : ℕ} (x y : Word n) (g : GuessData n) {sumAB sumXY : List Bool}
    (hAB_len : sumAB.length = 2 * n + 2) (hXY_len : sumXY.length = n + 1)
    (hAB_val : bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits)
    (hXY_val : bitValue sumXY = bitValue (List.ofFn x) + bitValue (List.ofFn y)) :
    bitValue (bitsN3 n sumAB sumXY) = NVal x y g 2 ∧ (bitsN3 n sumAB sumXY).length = 4 * n + 16 := by
  have hlen : (bitsN3 n sumAB sumXY).length = 4 * n + 16 := by
    simp [bitsN3, hAB_len, hXY_len]; omega
  refine ⟨?_, hlen⟩
  simp only [bitsN3, bitValue_append, bitValue_replicate_false, Nat.zero_mul, Nat.zero_add,
    List.length_cons, List.length_nil, List.length_replicate, hXY_len]
  simp only [bitValue_cons, bitValue_nil, Bool.toNat_false, Bool.toNat_true, hAB_val, hXY_val,
    List.length_nil, pow_zero]
  simp only [NVal]
  have hp1 : 2 ^ (2 * (n + 4)) = 2 ^ (n + 8 + n) := by congr 1; omega
  have hp2 : 2 ^ (n + 5) = 2 ^ (n + 4 + 1) := by congr 1
  rw [hp1, hp2]
  ring

def inpList (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) : List (MulAlpha M_SQ.Alphabet) :=
  (List.ofFn x).map .bit ++ [.sep] ++ (List.ofFn y).map .bit

def BankBlank (M_SQ : SquareDecider) (bank : M_SQ.Tapes → TM.Tape (MulAlpha M_SQ.Alphabet)) :
    Prop :=
  ∀ t, TapeAt .blank [] 0 (bank t)

def BankReady (M_SQ : SquareDecider) (N_i L : ℕ)
    (bank : M_SQ.Tapes → TM.Tape (MulAlpha M_SQ.Alphabet)) : Prop :=
  ∃ k₀ m : ℕ, 0 < k₀ ∧
    let w := binPos (k₀ ^ 2 * 2 ^ (2 * m) * N_i)
    w.length = L ∧
    ∀ t, tapeMap (MulAlpha.decodeSQ M_SQ) (bank t) = (M_SQ.initial w).tape t

lemma bankReady_eq_sq {M_SQ : SquareDecider} {N_i L : ℕ}
    {bank : M_SQ.Tapes → TM.Tape (MulAlpha M_SQ.Alphabet)}
    (_hN : 1 ≤ N_i) {w : List Bool} (hw_pos : 0 < bitValue w)
    (hk : ∃ k₀ m : ℕ, 0 < k₀ ∧ w.length = L ∧ bitValue w = k₀ ^ 2 * 2 ^ (2 * m) * N_i ∧
      w.head? = some true)
    (hInp : TapeAt .blank (w.map (fun b => MulAlpha.sq (M_SQ.bit b))) 0 (bank M_SQ.input))
    (hOther : ∀ t ≠ M_SQ.input, TapeAt .blank [] 0 (bank t)) :
    BankReady M_SQ N_i L bank := by
  rcases hk with ⟨k₀, m, hk₀, hw_len, hw_val, hw_head⟩
  have hw_eq : w = binPos (k₀ ^ 2 * 2 ^ (2 * m) * N_i) := by
    have := stripLeadingZeros_eq_binPos hw_pos
    rw [hw_val] at this
    cases w with
    | nil => simp at hw_head
    | cons b bs =>
      simp only [List.head?_cons, Option.some.injEq] at hw_head
      subst hw_head
      simpa using this
  refine ⟨k₀, m, hk₀, by rw [← hw_eq]; exact hw_len, fun t => ?_⟩
  rw [← hw_eq]
  have hdec_blank : MulAlpha.decodeSQ M_SQ (.blank : MulAlpha M_SQ.Alphabet) = M_SQ.blank := rfl
  have hdec_bit : ∀ b, MulAlpha.decodeSQ M_SQ (.sq (M_SQ.bit b)) = M_SQ.bit b := fun _ => rfl
  by_cases ht : t = M_SQ.input
  · subst ht
    rw [SquareDecider.initial]
    simp only [↓reduceIte]
    cases hT : bank M_SQ.input with
    | mk pos view =>
      have hpos : pos = 0 := by rw [← hInp.1, hT]
      subst hpos
      have hwhole : TM.whole M_SQ.blank (w.map M_SQ.bit) (tapeMap (MulAlpha.decodeSQ M_SQ) ⟨0, view⟩) := by
        unfold TM.whole
        funext i
        have hi := congrFun hInp.2 i
        rw [hT] at hi
        simp only [TM.Tape.absolute, tapeMap, sub_zero] at hi ⊢
        rw [hi]
        cases i with
        | ofNat k =>
          simp only [TM.Tape.loaded, Int.sub_zero, List.getElem?_map]
          cases w[k]? <;> rfl
        | negSucc k => rfl
      have hview : (tapeMap (MulAlpha.decodeSQ M_SQ) ⟨0, view⟩).view =
          (TM.Tape.loaded M_SQ.blank (w.map M_SQ.bit)).view := by
        funext i
        have := congrFun hwhole i
        simpa [TM.Tape.absolute, tapeMap, TM.Tape.loaded] using this
      exact congrArg (TM.Tape.mk 0) hview
  · rw [SquareDecider.initial]
    simp only [ht, ↓reduceIte]
    have hOt := hOther t ht
    cases hT : bank t with
    | mk pos view =>
      have hpos : pos = 0 := by rw [← hOt.1, hT]
      subst hpos
      have hview : (tapeMap (MulAlpha.decodeSQ M_SQ) ⟨0, view⟩).view =
          (TM.Tape.loaded M_SQ.blank []).view := by
        funext i
        have hi := congrFun hOt.2 i
        rw [hT] at hi
        simp only [TM.Tape.absolute, sub_zero] at hi
        change MulAlpha.decodeSQ M_SQ (view i) = _
        rw [hi]
        cases i with
        | ofNat k => rfl
        | negSucc k => rfl
      exact congrArg (TM.Tape.mk 0) hview

section ValidInvariant

structure PostCore (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (cfg : Config (M_mul M_SQ)) : Prop where
  hn : 1 ≤ n
  inp_whole : TM.whole .blank (inpList M_SQ x y) (cfg.tape (.inr .inp))
  wA_whole : TM.whole .blank (.mark :: g.aBits.map .bit) (cfg.tape (.inr .wA))
  wB_whole : TM.whole .blank (.mark :: g.bBits.map .bit) (cfg.tape (.inr .wB))
  wP_whole : TM.whole .blank (.mark :: g.pBits.map .bit) (cfg.tape (.inr .wP))
  wTarget_whole : TM.whole .blank (List.replicate (1 + 10 * n + g.d) .mark)
    (cfg.tape (.inr .wTarget))

def OutDone (M_SQ : SquareDecider) {n : ℕ} (g : GuessData n)
    (cfg : Config (M_mul M_SQ)) : Prop :=
  TM.whole .blank ((g.pBits.drop n).map .bit) (cfg.tape (.inr .out))

def BanksAllBlank (M_SQ : SquareDecider) (cfg : Config (M_mul M_SQ)) : Prop :=
  ∀ i : Fin 3, BankBlank M_SQ (fun t => cfg.tape (.inl (i, t)))

def BanksAtPad (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (i : Fin 3) (cfg : Config (M_mul M_SQ)) : Prop :=
  (∀ j : Fin 3, j < i →
    BankReady M_SQ (NVal x y g j) (10 * n + g.d) (fun t => cfg.tape (.inl (j, t)))) ∧
  (∀ j : Fin 3, i < j → BankBlank M_SQ (fun t => cfg.tape (.inl (j, t)))) ∧
  (∀ t ≠ M_SQ.input, TapeAt .blank [] 0 (cfg.tape (.inl (i, t))))

def BanksAtN3 (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (cfg : Config (M_mul M_SQ)) : Prop :=
  BanksAtPad M_SQ x y g 2 cfg ∧ TapeAt .blank [] 0 (cfg.tape (.inl (2, M_SQ.input)))

def BanksAtSim (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (i : Fin 3) (q_sq : M_SQ.State) (cfg : Config (M_mul M_SQ)) : Prop :=
  (∀ j : Fin 3, j < i → IsSquare (NVal x y g j)) ∧
  (∀ j : Fin 3, i < j →
    BankReady M_SQ (NVal x y g j) (10 * n + g.d) (fun t => cfg.tape (.inl (j, t)))) ∧
  ∃ w_i : List Bool, (L_SQ w_i → IsSquare (NVal x y g i)) ∧
    ∃ coins_sq t_sq, M_SQ.run coins_sq (M_SQ.initial w_i) t_sq =
      some ⟨q_sq, fun t => tapeMap (MulAlpha.decodeSQ M_SQ) (cfg.tape (.inl (i, t)))⟩

lemma outDone_writes {M_SQ : SquareDecider} {n : ℕ} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} (hout : OutDone M_SQ g cfg) :
    writes (M_mul M_SQ) cfg (fun i : Fin n => (bitValue g.pBits).testBit (n - 1 - i.val)) := by
  intro i
  have hlen : (g.pBits.drop n).length = n := by simp [g.hp]; omega
  have hi_lt : i.val < ((g.pBits.drop n).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length := by
    simp only [List.length_map, hlen, Fin.isLt]
  have habs : (cfg.tape (.inr .out)).absolute i.val =
      ((g.pBits.drop n).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)))[i.val] := by
    rw [hout, TM.Tape.absolute]
    change (TM.Tape.loaded MulAlpha.blank _).view (Int.ofNat i.val - 0) = _
    simp only [TM.Tape.loaded, sub_zero, List.getElem?_eq_getElem hi_lt, Option.getD_some]
  have hbit : (g.pBits.drop n)[i.val]'(by omega) = (bitValue g.pBits).testBit (n - 1 - i.val) := by
    have hidx_lt : n + i.val < g.pBits.length := by rw [g.hp]; omega
    have hdrop_elem : (g.pBits.drop n)[i.val]'(by omega) = g.pBits[n + i.val] := by
      rw [List.getElem_drop]
    have hsplit : g.pBits = g.pBits.take n ++ g.pBits.drop n := (List.take_append_drop n g.pBits).symm
    have hval : bitValue g.pBits = bitValue (g.pBits.take n) * 2 ^ n + bitValue (g.pBits.drop n) := by
      conv_lhs => rw [hsplit, bitValue_append, hlen]
    have hdrop_lt : bitValue (g.pBits.drop n) < 2 ^ n := by
      simpa [hlen] using bitValue_lt_two_pow (g.pBits.drop n)
    have hlow : n - 1 - i.val < n := by omega
    rw [hval, mul_comm _ (2 ^ n), Nat.testBit_two_pow_mul_add _ hdrop_lt]
    simp only [hlow, ↓reduceIte]
    have hword : g.pBits.drop n = List.ofFn (fun j : Fin n => (g.pBits.drop n)[j.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        simp [List.getElem_ofFn]
    conv_rhs => rw [hword]
    exact (testBit_bitValue_word (fun j : Fin n => (g.pBits.drop n)[j.val]'(by omega)) i).symm
  rw [List.getElem_map] at habs
  simpa [M_mul, hbit] using habs

lemma postCore_inp_tapeAt {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} (h : PostCore M_SQ x y g cfg) {pos : ℤ}
    (hpos : (cfg.tape (.inr .inp)).pos = pos) :
    TapeAt .blank (inpList M_SQ x y) pos (cfg.tape (.inr .inp)) :=
  ⟨hpos, h.inp_whole⟩

lemma postCore_wA_tapeAt {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} (h : PostCore M_SQ x y g cfg) {pos : ℤ}
    (hpos : (cfg.tape (.inr .wA)).pos = pos) :
    TapeAt .blank (.mark :: g.aBits.map .bit) pos (cfg.tape (.inr .wA)) :=
  ⟨hpos, h.wA_whole⟩

lemma postCore_wB_tapeAt {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} (h : PostCore M_SQ x y g cfg) {pos : ℤ}
    (hpos : (cfg.tape (.inr .wB)).pos = pos) :
    TapeAt .blank (.mark :: g.bBits.map .bit) pos (cfg.tape (.inr .wB)) :=
  ⟨hpos, h.wB_whole⟩

lemma postCore_wP_tapeAt {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} (h : PostCore M_SQ x y g cfg) {pos : ℤ}
    (hpos : (cfg.tape (.inr .wP)).pos = pos) :
    TapeAt .blank (.mark :: g.pBits.map .bit) pos (cfg.tape (.inr .wP)) :=
  ⟨hpos, h.wP_whole⟩

lemma postCore_wTarget_tapeAt {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} (h : PostCore M_SQ x y g cfg) {pos : ℤ}
    (hpos : (cfg.tape (.inr .wTarget)).pos = pos) :
    TapeAt .blank (List.replicate (1 + 10 * n + g.d) .mark) pos (cfg.tape (.inr .wTarget)) :=
  ⟨hpos, h.wTarget_whole⟩

lemma whole_apply_stepMove {A : Type} {blank : A} {s : List A} {T : TM.Tape A}
    (hw : TM.whole blank s T) (m : TM.Move) :
    TM.whole blank s (T.apply (T.view 0, m)) :=
  (tapeAt_apply_move ⟨rfl, hw⟩ m).2

def PadAux (M_SQ : SquareDecider) (n : ℕ) (i : Fin 3) (cfg : Config (M_mul M_SQ)) : Prop :=
  (cfg.tape (.inr .inp)).pos = (if i = 0 then 0 else if i = 1 then (n : ℤ) - 1 else 0) ∧
  (cfg.tape (.inr .wScratch2)).pos = (if i = 2 then (n + 2 : ℤ) else 1) ∧
  (i ≠ 2 →
    (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
    (cfg.tape (.inr .wB)).pos = (if i = 0 then 1 else 1 + 2 * n) ∧
    (cfg.tape (.inr .wP)).pos = 1 ∧
    TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)))

lemma padAux_step {M_SQ : SquareDecider} {n : ℕ} {i : Fin 3}
    {cfg : Config (M_mul M_SQ)} {ops : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move}
    (h : PadAux M_SQ n i cfg)
    (hI : ops (.inr .inp) = ((cfg.tape (.inr .inp)).view 0, .stay))
    (hS2 : ops (.inr .wScratch2) = ((cfg.tape (.inr .wScratch2)).view 0, .stay))
    (hA : ops (.inr .wA) = ((cfg.tape (.inr .wA)).view 0, .stay))
    (hB : ops (.inr .wB) = ((cfg.tape (.inr .wB)).view 0, .stay))
    (hP : ops (.inr .wP) = ((cfg.tape (.inr .wP)).view 0, .stay)) :
    PadAux M_SQ n i { pc := cfg.pc, tape := fun t => (cfg.tape t).apply (ops t) } := by
  refine ⟨?_, ?_, fun hi2 => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa [hI, tape_apply_stay_self] using h.1
  · simpa [hS2, tape_apply_stay_self] using h.2.1
  · simpa [hA, tape_apply_stay_self] using (h.2.2 hi2).1
  · simpa [hB, tape_apply_stay_self] using (h.2.2 hi2).2.1
  · simpa [hP, tape_apply_stay_self] using (h.2.2 hi2).2.2.1
  · simpa [hS2, tape_apply_stay_self] using (h.2.2 hi2).2.2.2

/-- Invariant predicate on `MulPad` configurations (`chooseK0 .. cleanupSQ`). -/
def MulPadInv (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (q : CtrlState) (cfg : Config (M_mul M_SQ)) : Prop :=
  ∃ (i : Fin 3) (sOrig : List Bool),
    sOrig.length = (if i = 2 then 4 * n + 16 else 4 * n + 14) ∧
    bitValue sOrig = NVal x y g i ∧
    sOrig.take 6 = List.replicate 6 false ∧
    BanksAtPad M_SQ x y g i cfg ∧
    PadAux M_SQ n i cfg ∧
    match q with
    | .chooseK0 j => j = i ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      TapeAt .blank (.mark :: sOrig.map .bit) (1 + sOrig.length) (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [] 0 (cfg.tape (.inl (i, M_SQ.input)))
    | .chooseK1 j _ => j = i ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      TapeAt .blank (.mark :: sOrig.map .bit) (1 + sOrig.length) (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [] 0 (cfg.tape (.inl (i, M_SQ.input)))
    | .mulCarry j f c => j = i ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      TapeAt .blank [] 0 (cfg.tape (.inl (i, M_SQ.input))) ∧
      ∃ (sCurr : List Bool) (k : ℕ),
        k ≤ sOrig.length ∧ sCurr.length = sOrig.length ∧
        sCurr.take k = sOrig.take k ∧
        f.val * bitValue sOrig =
          (f.val * bitValue (sOrig.take k) + c.val) * 2 ^ (sOrig.length - k) +
            bitValue (sCurr.drop k) ∧
        TapeAt .blank (.mark :: sCurr.map .bit) k (cfg.tape (.inr .wScratch))
    | .stripZeros j => j = i ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      TapeAt .blank [] 0 (cfg.tape (.inl (i, M_SQ.input))) ∧
      ∃ (sMul : List Bool) (k₀ m_pos : ℕ),
        0 < k₀ ∧ sMul.length = sOrig.length ∧
        bitValue sMul = k₀ ^ 2 * NVal x y g i ∧
        1 ≤ m_pos ∧ m_pos ≤ 1 + sMul.length ∧
        (sMul.take (m_pos - 1)).all (!·) = true ∧
        TapeAt .blank (.mark :: sMul.map .bit) m_pos (cfg.tape (.inr .wScratch))
    | .rewindTarget j => j = i ∧
      TapeAt .blank [] 0 (cfg.tape (.inl (i, M_SQ.input))) ∧
      ∃ (sMul : List Bool) (k₀ m_pos : ℕ) (t_pos : ℤ),
        0 < k₀ ∧ sMul.length = sOrig.length ∧
        bitValue sMul = k₀ ^ 2 * NVal x y g i ∧
        1 ≤ m_pos ∧ m_pos ≤ sMul.length ∧
        sMul[m_pos - 1]? = some true ∧
        (sMul.take (m_pos - 1)).all (!·) = true ∧
        -1 ≤ t_pos ∧ t_pos ≤ 10 * n + g.d ∧
        (cfg.tape (.inr .wTarget)).pos = t_pos ∧
        TapeAt .blank (.mark :: sMul.map .bit) m_pos (cfg.tape (.inr .wScratch))
    | .rewindTarget1 j => j = i ∧
      TapeAt .blank [] 0 (cfg.tape (.inl (i, M_SQ.input))) ∧
      ∃ (sMul : List Bool) (k₀ m_pos : ℕ),
        0 < k₀ ∧ sMul.length = sOrig.length ∧
        bitValue sMul = k₀ ^ 2 * NVal x y g i ∧
        1 ≤ m_pos ∧ m_pos ≤ sMul.length ∧
        sMul[m_pos - 1]? = some true ∧
        (sMul.take (m_pos - 1)).all (!·) = true ∧
        (cfg.tape (.inr .wTarget)).pos = 0 ∧
        TapeAt .blank (.mark :: sMul.map .bit) m_pos (cfg.tape (.inr .wScratch))
    | .copyToSQ j => j = i ∧
      ∃ (sMul : List Bool) (k₀ m_start idx : ℕ),
        0 < k₀ ∧ sMul.length = sOrig.length ∧
        bitValue sMul = k₀ ^ 2 * NVal x y g i ∧
        1 ≤ m_start ∧ m_start ≤ sMul.length ∧
        sMul[m_start - 1]? = some true ∧
        (sMul.take (m_start - 1)).all (!·) = true ∧
        let wBase := sMul.drop (m_start - 1)
        idx ≤ wBase.length ∧ idx ≤ 10 * n + g.d ∧
        (cfg.tape (.inr .wTarget)).pos = 1 + idx ∧
        TapeAt .blank (.mark :: sMul.map .bit) (m_start + idx) (cfg.tape (.inr .wScratch)) ∧
        TapeAt .blank ((wBase.take idx).map (fun b => MulAlpha.sq (M_SQ.bit b)))
          idx (cfg.tape (.inl (i, M_SQ.input)))
    | .padZeros j => j = i ∧
      ∃ (sMul : List Bool) (k₀ m_start m_pad : ℕ),
        0 < k₀ ∧ sMul.length = sOrig.length ∧
        bitValue sMul = k₀ ^ 2 * NVal x y g i ∧
        1 ≤ m_start ∧ m_start ≤ sMul.length ∧
        sMul[m_start - 1]? = some true ∧
        (sMul.take (m_start - 1)).all (!·) = true ∧
        let wBase := sMul.drop (m_start - 1)
        wBase.length + 2 * m_pad ≤ 10 * n + g.d ∧
        (cfg.tape (.inr .wTarget)).pos = 1 + wBase.length + 2 * m_pad ∧
        TapeAt .blank (.mark :: sMul.map .bit) (1 + sMul.length) (cfg.tape (.inr .wScratch)) ∧
        TapeAt .blank ((wBase ++ List.replicate (2 * m_pad) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b)))
          (wBase.length + 2 * m_pad) (cfg.tape (.inl (i, M_SQ.input)))
    | .padZerosOdd j => j = i ∧
      ∃ (sMul : List Bool) (k₀ m_start m_pad : ℕ),
        0 < k₀ ∧ sMul.length = sOrig.length ∧
        bitValue sMul = k₀ ^ 2 * NVal x y g i ∧
        1 ≤ m_start ∧ m_start ≤ sMul.length ∧
        sMul[m_start - 1]? = some true ∧
        (sMul.take (m_start - 1)).all (!·) = true ∧
        let wBase := sMul.drop (m_start - 1)
        wBase.length + 2 * m_pad + 1 ≤ 10 * n + g.d ∧
        (cfg.tape (.inr .wTarget)).pos = 1 + wBase.length + 2 * m_pad + 1 ∧
        TapeAt .blank (.mark :: sMul.map .bit) (1 + sMul.length) (cfg.tape (.inr .wScratch)) ∧
        TapeAt .blank ((wBase ++ List.replicate (2 * m_pad) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b)))
          (wBase.length + 2 * m_pad) (cfg.tape (.inl (i, M_SQ.input)))
    | .padZerosEven j => j = i ∧
      ∃ (sMul : List Bool) (k₀ m_start m_pad : ℕ),
        0 < k₀ ∧ sMul.length = sOrig.length ∧
        bitValue sMul = k₀ ^ 2 * NVal x y g i ∧
        1 ≤ m_start ∧ m_start ≤ sMul.length ∧
        sMul[m_start - 1]? = some true ∧
        (sMul.take (m_start - 1)).all (!·) = true ∧
        let wBase := sMul.drop (m_start - 1)
        wBase.length + 2 * m_pad + 2 ≤ 10 * n + g.d ∧
        (cfg.tape (.inr .wTarget)).pos = 1 + wBase.length + 2 * m_pad + 2 ∧
        TapeAt .blank (.mark :: sMul.map .bit) (1 + sMul.length) (cfg.tape (.inr .wScratch)) ∧
        TapeAt .blank ((wBase ++ List.replicate (2 * m_pad + 1) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b)))
          (wBase.length + 2 * m_pad + 1) (cfg.tape (.inl (i, M_SQ.input)))
    | .cleanupSQ j => j = i ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ (k₀ m_pad : ℕ) (w : List Bool),
        0 < k₀ ∧ w.length = 10 * n + g.d ∧ w.head? = some true ∧
        bitValue w = k₀ ^ 2 * 2 ^ (2 * m_pad) * NVal x y g i ∧
        (∃ (sTail : List Bool), sTail.length ≤ sOrig.length ∧
          TapeAt .blank (.mark :: sTail.map .bit) sTail.length (cfg.tape (.inr .wScratch))) ∧
        (∃ sqPos : ℤ, -1 ≤ sqPos ∧ sqPos ≤ (w.length : ℤ) - 1 ∧
          TapeAt .blank (w.map (fun b => MulAlpha.sq (M_SQ.bit b)))
            sqPos (cfg.tape (.inl (i, M_SQ.input))))
    | _ => False

def ValidCtrlCfg (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (q : CtrlState) (cfg : Config (M_mul M_SQ)) : Prop :=
  match q with
  | .start =>
    TapeAt .blank (inpList M_SQ x y) 0 (cfg.tape (.inr .inp)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .out)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wA)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wB)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wP)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wTarget)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wScratch2)) ∧
    BanksAllBlank M_SQ cfg
  | .readX step =>
    1 ≤ n ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .out)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
    TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
    BanksAllBlank M_SQ cfg ∧
    ∃ (j : ℕ) (aP bP pP : List Bool),
      j ≤ n ∧ (0 < step.val → j < n) ∧
      TapeAt .blank (inpList M_SQ x y) j (cfg.tape (.inr .inp)) ∧
      aP.length = 2 * j + (if 1 ≤ step.val then 1 else 0) + (if 2 ≤ step.val then 1 else 0) ∧
      bP.length = 2 * j + (if 3 ≤ step.val then 1 else 0) + (if 4 ≤ step.val then 1 else 0) ∧
      pP.length = 2 * j + (if 5 ≤ step.val then 1 else 0) + (if 6 ≤ step.val then 1 else 0) ∧
      TapeAt .blank (.mark :: aP.map .bit) (1 + aP.length) (cfg.tape (.inr .wA)) ∧
      TapeAt .blank (.mark :: bP.map .bit) (1 + bP.length) (cfg.tape (.inr .wB)) ∧
      TapeAt .blank (.mark :: pP.map .bit) (1 + pP.length) (cfg.tape (.inr .wP)) ∧
      TapeAt .blank (List.replicate (1 + 10 * j + step.val) .mark)
        (1 + 10 * j + step.val) (cfg.tape (.inr .wTarget))
  | .writeD rem =>
    1 ≤ n ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .out)) ∧
    TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
    TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
    BanksAllBlank M_SQ cfg ∧
    TapeAt .blank (inpList M_SQ x y) (n + 1) (cfg.tape (.inr .inp)) ∧
    ∃ (aBits bBits pBits : List Bool) (dDone : ℕ),
      aBits.length = 2 * n ∧ bBits.length = 2 * n ∧ pBits.length = 2 * n ∧
      dDone + rem.val < 10 ∧
      TapeAt .blank (.mark :: aBits.map .bit) (1 + 2 * n) (cfg.tape (.inr .wA)) ∧
      TapeAt .blank (.mark :: bBits.map .bit) (1 + 2 * n) (cfg.tape (.inr .wB)) ∧
      TapeAt .blank (.mark :: pBits.map .bit) (1 + 2 * n) (cfg.tape (.inr .wP)) ∧
      TapeAt .blank (List.replicate (1 + 10 * n + dDone) .mark)
        (1 + 10 * n + dDone) (cfg.tape (.inr .wTarget))
  | .alignP =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .out)) ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .wA)).pos = 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 2 * n ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ n,
        (cfg.tape (.inr .inp)).pos = n + 1 + k ∧
        (cfg.tape (.inr .wP)).pos = 2 * n - k
  | .copyOut =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = 2 * n ∧
      (cfg.tape (.inr .wA)).pos = 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 2 * n ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ n,
        (cfg.tape (.inr .wP)).pos = n + 1 + k ∧
        TapeAt .blank (((g.pBits.drop n).take k).map .bit) k (cfg.tape (.inr .out))
  | .rewindAll =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      -1 ≤ (cfg.tape (.inr .inp)).pos ∧ (cfg.tape (.inr .inp)).pos ≤ 2 * n ∧
      0 ≤ (cfg.tape (.inr .wA)).pos ∧ (cfg.tape (.inr .wA)).pos ≤ 2 * n ∧
      0 ≤ (cfg.tape (.inr .wB)).pos ∧ (cfg.tape (.inr .wB)).pos ≤ 2 * n ∧
      0 ≤ (cfg.tape (.inr .wP)).pos ∧ (cfg.tape (.inr .wP)).pos ≤ 2 * n
  | .prepN1_zeros rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wA)).pos = 1 ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 6 ∧
      TapeAt .blank (.mark :: (List.replicate (6 - rem.val) false).map .bit)
        (1 + (6 - rem.val)) (cfg.tape (.inr .wScratch))
  | .prepN1_copyA =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ 2 * n,
        (cfg.tape (.inr .wA)).pos = 1 + k ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ g.aBits.take k).map .bit)
          (1 + 6 + k) (cfg.tape (.inr .wScratch))
  | .prepN1_gap rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 3 ∧
      TapeAt .blank (.mark :: (List.replicate 6 false ++ g.aBits ++
          List.replicate (3 - rem.val) false).map .bit)
        (1 + 6 + 2 * n + (3 - rem.val)) (cfg.tape (.inr .wScratch))
  | .prepN1_copyX =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ n,
        (cfg.tape (.inr .inp)).pos = k ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ g.aBits ++
            [false, false, false] ++ (List.ofFn x).take k).map .bit)
          (1 + 6 + 2 * n + 3 + k) (cfg.tape (.inr .wScratch))
  | .prepN1_padK =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ n,
        (cfg.tape (.inr .inp)).pos = (k : ℤ) - 1 ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ g.aBits ++
            [false, false, false] ++ List.ofFn x ++
            List.replicate (n - k) false).map .bit)
          (1 + 6 + 2 * n + 3 + n + (n - k)) (cfg.tape (.inr .wScratch))
  | .prepN1_tail rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 4 ∧
      TapeAt .blank (.mark :: (List.replicate 6 false ++ g.aBits ++
          [false, false, false] ++ List.ofFn x ++
          List.replicate (n + (4 - rem.val)) false).map .bit)
        (1 + 6 + 2 * n + 3 + n + n + (4 - rem.val)) (cfg.tape (.inr .wScratch))
  | .prepN2_seekY =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch)) ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      0 ≤ (cfg.tape (.inr .inp)).pos ∧ (cfg.tape (.inr .inp)).pos ≤ n
  | .prepN2_zeros rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = n + 1 ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 6 ∧
      TapeAt .blank (.mark :: (List.replicate (6 - rem.val) false).map .bit)
        (1 + (6 - rem.val)) (cfg.tape (.inr .wScratch))
  | .prepN2_copyB =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = n + 1 ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ 2 * n,
        (cfg.tape (.inr .wB)).pos = 1 + k ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ g.bBits.take k).map .bit)
          (1 + 6 + k) (cfg.tape (.inr .wScratch))
  | .prepN2_gap rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = n + 1 ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 + 2 * n ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 3 ∧
      TapeAt .blank (.mark :: (List.replicate 6 false ++ g.bBits ++
          List.replicate (3 - rem.val) false).map .bit)
        (1 + 6 + 2 * n + (3 - rem.val)) (cfg.tape (.inr .wScratch))
  | .prepN2_copyY =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 + 2 * n ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ n,
        (cfg.tape (.inr .inp)).pos = n + 1 + k ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ g.bBits ++
            [false, false, false] ++ (List.ofFn y).take k).map .bit)
          (1 + 6 + 2 * n + 3 + k) (cfg.tape (.inr .wScratch))
  | .prepN2_padK =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 + 2 * n ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ n,
        (cfg.tape (.inr .inp)).pos = n + k ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ g.bBits ++
            [false, false, false] ++ List.ofFn y ++
            List.replicate (n - k) false).map .bit)
          (1 + 6 + 2 * n + 3 + n + (n - k)) (cfg.tape (.inr .wScratch))
  | .prepN2_tail rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = n - 1 ∧
      (cfg.tape (.inr .wA)).pos = 1 + 2 * n ∧
      (cfg.tape (.inr .wB)).pos = 1 + 2 * n ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 4 ∧
      TapeAt .blank (.mark :: (List.replicate 6 false ++ g.bBits ++
          [false, false, false] ++ List.ofFn y ++
          List.replicate (n + (4 - rem.val)) false).map .bit)
        (1 + 6 + 2 * n + 3 + n + n + (4 - rem.val)) (cfg.tape (.inr .wScratch))
  | .n3_rewind =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))) ∧
      BankReady M_SQ (NVal x y g 1) (10 * n + g.d) (fun t => cfg.tape (.inl (1, t))) ∧
      BankBlank M_SQ (fun t => cfg.tape (.inl (2, t))) ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      -1 ≤ (cfg.tape (.inr .inp)).pos ∧ (cfg.tape (.inr .inp)).pos ≤ 2 * n ∧
      0 ≤ (cfg.tape (.inr .wA)).pos ∧ (cfg.tape (.inr .wA)).pos ≤ 1 + 2 * n ∧
      0 ≤ (cfg.tape (.inr .wB)).pos ∧ (cfg.tape (.inr .wB)).pos ≤ 1 + 2 * n ∧
      0 ≤ (cfg.tape (.inr .wP)).pos ∧ (cfg.tape (.inr .wP)).pos ≤ 1 + 2 * n
  | .n3_initA0 =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wA)).pos = 1 ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d
  | .n3_initA1 =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark, .bit false] 2 (cfg.tape (.inr .wScratch2)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wA)).pos = 1 ∧
      (cfg.tape (.inr .wB)).pos = 1 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d
  | .n3_copyA =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ k ≤ 2 * n,
        (cfg.tape (.inr .wA)).pos = 1 + k ∧ (cfg.tape (.inr .wB)).pos = 1 + k ∧
        TapeAt .blank (.mark :: ([false, false] ++ g.aBits.take k).map .bit)
          (1 + 2 + k) (cfg.tape (.inr .wScratch2))
  | .n3_addB carry =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wP)).pos = 1 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ (k : ℕ) (acc : List Bool),
        k ≤ 2 * n ∧ acc.length = 2 * n + 2 ∧
        acc.take (k + 2) = [false, false] ++ g.aBits.take k ∧
        bitValue g.aBits + bitValue g.bBits =
          (bitValue (g.aBits.take k) + bitValue (g.bBits.take k) + carry.toNat) * 2 ^ (2 * n - k) +
            bitValue (acc.drop (k + 2)) ∧
        (cfg.tape (.inr .wB)).pos = k ∧
        TapeAt .blank (.mark :: acc.map .bit) (1 + k + 1) (cfg.tape (.inr .wScratch2))
  | .n3_seek2P =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ (k : ℕ) (sumB : List Bool),
        k ≤ 2 * n ∧ sumB.length = 2 * n + 2 ∧ sumB.head? = some false ∧
        bitValue sumB = bitValue g.aBits + bitValue g.bBits ∧
        (cfg.tape (.inr .wP)).pos = 1 + k ∧
        TapeAt .blank (.mark :: sumB.map .bit) (2 + k) (cfg.tape (.inr .wScratch2))
  | .n3_add2P carry =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ (k : ℕ) (sumB acc : List Bool),
        k ≤ 2 * n ∧ sumB.length = 2 * n + 2 ∧ sumB.head? = some false ∧
        bitValue sumB = bitValue g.aBits + bitValue g.bBits ∧
        acc.length = 2 * n + 2 ∧ acc.take (k + 1) = sumB.take (k + 1) ∧
        bitValue sumB + 2 * bitValue g.pBits =
          (bitValue (sumB.take (k + 1)) + bitValue (g.pBits.take k) + carry.toNat) *
            2 ^ (2 * n + 1 - k) + bitValue (acc.drop (k + 1)) ∧
        (cfg.tape (.inr .wP)).pos = k ∧
        TapeAt .blank (.mark :: acc.map .bit) (1 + k) (cfg.tape (.inr .wScratch2))
  | .n3_writeScratchZeros rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 6 ∧
      TapeAt .blank (.mark :: (List.replicate (6 - rem.val) false).map .bit)
        (1 + (6 - rem.val)) (cfg.tape (.inr .wScratch)) ∧
      ∃ sumAB : List Bool, sumAB.length = 2 * n + 2 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        TapeAt .blank (.mark :: sumAB.map .bit) 1 (cfg.tape (.inr .wScratch2))
  | .n3_copySumAB =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ (sumAB : List Bool) (k : ℕ),
        sumAB.length = 2 * n + 2 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        k ≤ 2 * n + 2 ∧
        TapeAt .blank (.mark :: sumAB.map .bit) (1 + k) (cfg.tape (.inr .wScratch2)) ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB.take k).map .bit)
          (1 + 6 + k) (cfg.tape (.inr .wScratch))
  | .n3_erase2 =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ (sumAB : List Bool) (s2Tail : List Bool),
        sumAB.length = 2 * n + 2 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB).map .bit)
          (1 + 6 + (2 * n + 2)) (cfg.tape (.inr .wScratch)) ∧
        TapeAt .blank (.mark :: s2Tail.map .bit) s2Tail.length (cfg.tape (.inr .wScratch2))
  | .n3_gap rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      rem.val ≤ 2 ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      ∃ sumAB : List Bool, sumAB.length = 2 * n + 2 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB ++
            List.replicate (2 - rem.val) false).map .bit)
          (1 + 6 + (2 * n + 2) + (2 - rem.val)) (cfg.tape (.inr .wScratch))
  | .n3_copyX2 =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ sumAB : List Bool, sumAB.length = 2 * n + 2 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB ++ [false, false]).map .bit)
          (1 + 6 + (2 * n + 2) + 2) (cfg.tape (.inr .wScratch)) ∧
        ∃ k ≤ n,
          (cfg.tape (.inr .inp)).pos = k ∧
          TapeAt .blank (.mark :: (false :: (List.ofFn x).take k).map .bit)
            (1 + 1 + k) (cfg.tape (.inr .wScratch2))
  | .n3_seekY2 =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ sumAB : List Bool, sumAB.length = 2 * n + 2 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB ++ [false, false]).map .bit)
          (1 + 6 + (2 * n + 2) + 2) (cfg.tape (.inr .wScratch)) ∧
        TapeAt .blank (.mark :: (false :: List.ofFn x).map .bit)
          (n + 2) (cfg.tape (.inr .wScratch2)) ∧
        ∃ k ≤ n, (cfg.tape (.inr .inp)).pos = n + 1 + k
  | .n3_addY carry =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      ∃ sumAB : List Bool, sumAB.length = 2 * n + 2 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB ++ [false, false]).map .bit)
          (1 + 6 + (2 * n + 2) + 2) (cfg.tape (.inr .wScratch)) ∧
        ∃ (k : ℕ) (acc : List Bool),
          k ≤ n ∧ acc.length = n + 1 ∧ acc.take (k + 1) = false :: (List.ofFn x).take k ∧
          bitValue (List.ofFn x) + bitValue (List.ofFn y) =
            (bitValue ((List.ofFn x).take k) + bitValue ((List.ofFn y).take k) + carry.toNat) *
              2 ^ (n - k) + bitValue (acc.drop (k + 1)) ∧
          (cfg.tape (.inr .inp)).pos = n + k ∧
          TapeAt .blank (.mark :: acc.map .bit) (1 + k) (cfg.tape (.inr .wScratch2))
  | .n3_copyXY =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      (cfg.tape (.inr .inp)).pos = (n : ℤ) - 1 ∧
      ∃ (sumAB sumXY : List Bool) (k : ℕ),
        sumAB.length = 2 * n + 2 ∧ sumXY.length = n + 1 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        bitValue sumXY = bitValue (List.ofFn x) + bitValue (List.ofFn y) ∧
        k ≤ n + 1 ∧
        TapeAt .blank (.mark :: sumXY.map .bit) (1 + k) (cfg.tape (.inr .wScratch2)) ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB ++ [false, false] ++
            sumXY.take k).map .bit)
          (1 + 6 + (2 * n + 2) + 2 + k) (cfg.tape (.inr .wScratch))
  | .n3_padK =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      (cfg.tape (.inr .wScratch2)).pos = n + 2 ∧
      ∃ (sumAB sumXY : List Bool) (k : ℕ),
        sumAB.length = 2 * n + 2 ∧ sumXY.length = n + 1 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        bitValue sumXY = bitValue (List.ofFn x) + bitValue (List.ofFn y) ∧
        k ≤ n ∧
        (cfg.tape (.inr .inp)).pos = (k : ℤ) - 1 ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB ++ [false, false] ++
            sumXY ++ List.replicate (n - k) false).map .bit)
          (1 + 6 + (2 * n + 2) + 2 + (n + 1) + (n - k)) (cfg.tape (.inr .wScratch))
  | .n3_tail rem =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      BanksAtN3 M_SQ x y g cfg ∧
      (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d ∧
      (cfg.tape (.inr .inp)).pos = 0 ∧ (cfg.tape (.inr .wScratch2)).pos = n + 2 ∧
      rem.val ≤ 4 ∧
      ∃ sumAB sumXY : List Bool,
        sumAB.length = 2 * n + 2 ∧ sumXY.length = n + 1 ∧
        bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits ∧
        bitValue sumXY = bitValue (List.ofFn x) + bitValue (List.ofFn y) ∧
        TapeAt .blank (.mark :: (List.replicate 6 false ++ sumAB ++ [false, false] ++
            sumXY ++ List.replicate (n + (4 - rem.val)) false).map .bit)
          (1 + 6 + (2 * n + 2) + 2 + (n + 1) + n + (4 - rem.val)) (cfg.tape (.inr .wScratch))
  | .chooseK0 _ | .chooseK1 _ _ | .mulCarry _ _ _ | .stripZeros _ | .rewindTarget _
  | .rewindTarget1 _ | .copyToSQ _ | .padZeros _ | .padZerosOdd _ | .padZerosEven _
  | .cleanupSQ _ =>
    ∃ g : GuessData n, PostCore M_SQ x y g cfg ∧ OutDone M_SQ g cfg ∧
      MulPadInv M_SQ x y g q cfg
  | .accept =>
    n = 0 ∨
      ∃ g : GuessData n, OutDone M_SQ g cfg ∧
        IsSquare (NVal x y g 0) ∧ IsSquare (NVal x y g 1) ∧ IsSquare (NVal x y g 2)
  | .reject => True

def ValidCfg (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (cfg : Config (M_mul M_SQ)) : Prop :=
  match cfg.pc with
  | .inr q => ValidCtrlCfg M_SQ x y q cfg
  | .inl (i, q_sq) =>
    ∃ g : GuessData n, 1 ≤ n ∧ OutDone M_SQ g cfg ∧ BanksAtSim M_SQ x y g i q_sq cfg

section PreservationHelpers

open scoped Classical in
@[simp]
lemma stayAll_apply {A T : Type} (heads : T → A) (t : T) :
    stayAll heads t = (heads t, TM.Move.stay) := rfl

open scoped Classical in
lemma upd1W_inr_eq {T_SQ A_SQ : Type} (w : WorkTape) (v : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    upd1W w v heads (.inr w) = v := by simp [upd1W]

open scoped Classical in
lemma upd1W_inr_ne {T_SQ A_SQ : Type} {w w' : WorkTape} (hne : w' ≠ w)
    (v : MulAlpha A_SQ × TM.Move) (heads : MulTapes T_SQ → MulAlpha A_SQ) :
    upd1W w v heads (.inr w') = (heads (.inr w'), .stay) := by
  simp [upd1W, hne]

open scoped Classical in
lemma upd1W_inl {T_SQ A_SQ : Type} (w : WorkTape) (v : MulAlpha A_SQ × TM.Move)
    (heads : MulTapes T_SQ → MulAlpha A_SQ) (p : Fin 3 × T_SQ) :
    upd1W w v heads (.inl p) = (heads (.inl p), .stay) := by
  simp [upd1W]

lemma banksAllBlank_step_work {M_SQ : SquareDecider} {q' : MulState M_SQ.State}
    {cfg : Config (M_mul M_SQ)} (hb : BanksAllBlank M_SQ cfg)
    {ops : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move}
    (hstay : ∀ p, ops (.inl p) = ((cfg.tape (.inl p)).view 0, .stay)) :
    BanksAllBlank M_SQ ⟨q', fun t => (cfg.tape t).apply (ops t)⟩ := by
  intro i t
  simp only [hstay, tape_apply_stay_self]
  exact hb i t

lemma postCore_preserve {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} (hp : PostCore M_SQ x y g cfg) {q' : MulState M_SQ.State}
    {ops : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move}
    (hInp : ∃ m, ops (.inr .inp) = ((cfg.tape (.inr .inp)).view 0, m))
    (hA : ∃ m, ops (.inr .wA) = ((cfg.tape (.inr .wA)).view 0, m))
    (hB : ∃ m, ops (.inr .wB) = ((cfg.tape (.inr .wB)).view 0, m))
    (hP : ∃ m, ops (.inr .wP) = ((cfg.tape (.inr .wP)).view 0, m))
    (hT : ∃ m, ops (.inr .wTarget) = ((cfg.tape (.inr .wTarget)).view 0, m)) :
    PostCore M_SQ x y g ⟨q', fun t => (cfg.tape t).apply (ops t)⟩ := by
  rcases hInp with ⟨mI, hmI⟩
  rcases hA with ⟨mA, hmA⟩
  rcases hB with ⟨mB, hmB⟩
  rcases hP with ⟨mP, hmP⟩
  rcases hT with ⟨mT, hmT⟩
  refine ⟨hp.hn, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hmI]; exact whole_apply_stepMove hp.inp_whole mI
  · dsimp only; rw [hmA]; exact whole_apply_stepMove hp.wA_whole mA
  · dsimp only; rw [hmB]; exact whole_apply_stepMove hp.wB_whole mB
  · dsimp only; rw [hmP]; exact whole_apply_stepMove hp.wP_whole mP
  · dsimp only; rw [hmT]; exact whole_apply_stepMove hp.wTarget_whole mT

lemma validCfg_initial (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) :
    ValidCfg M_SQ x y (initial (M_mul M_SQ) x y) := by
  classical
  change ValidCtrlCfg M_SQ x y .start (initial (M_mul M_SQ) x y)
  simp only [ValidCtrlCfg, initial, M_mul, OAI.Computability.NearSquareRoot.initialConfig]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) (inpList M_SQ x y)
  · have hne : (Sum.inr WorkTape.out : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []
  · have hne : (Sum.inr WorkTape.wA : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []
  · have hne : (Sum.inr WorkTape.wB : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []
  · have hne : (Sum.inr WorkTape.wP : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []
  · have hne : (Sum.inr WorkTape.wTarget : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []
  · have hne : (Sum.inr WorkTape.wScratch : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []
  · have hne : (Sum.inr WorkTape.wScratch2 : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []
  · intro i t
    have hne : (Sum.inl (i, t) : MulTapes M_SQ.Tapes) ≠ Sum.inr WorkTape.inp := by simp
    simp only [hne, ↓reduceIte]
    exact tapeAt_loaded (MulAlpha.blank : MulAlpha M_SQ.Alphabet) []

lemma config_stayAll_eq {M_SQ : SquareDecider} (q' : MulState M_SQ.State) (cfg : Config (M_mul M_SQ)) :
    (⟨q', fun i => (cfg.tape i).apply (stayAll (fun j => (cfg.tape j).view 0) i)⟩ : Config (M_mul M_SQ)) =
      ⟨q', cfg.tape⟩ := by
  congr 1; funext i; exact tape_apply_stay_self (cfg.tape i)

lemma postCore_with_pc {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} {q' : MulState M_SQ.State} (h : PostCore M_SQ x y g cfg) :
    PostCore M_SQ x y g ⟨q', cfg.tape⟩ :=
  ⟨h.hn, h.inp_whole, h.wA_whole, h.wB_whole, h.wP_whole, h.wTarget_whole⟩

lemma outDone_with_pc {M_SQ : SquareDecider} {n : ℕ} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} {q' : MulState M_SQ.State} (h : OutDone M_SQ g cfg) :
    OutDone M_SQ g ⟨q', cfg.tape⟩ := h

lemma banksAllBlank_with_pc {M_SQ : SquareDecider}
    {cfg : Config (M_mul M_SQ)} {q' : MulState M_SQ.State} (h : BanksAllBlank M_SQ cfg) :
    BanksAllBlank M_SQ ⟨q', cfg.tape⟩ := h

lemma tapeAt_mark_bits_append_rfl {A_SQ : Type} {s s' : List Bool} {b : Bool}
    {p₁ p₂ : ℤ} {T : TM.Tape (MulAlpha A_SQ)}
    (hs' : s' = s ++ [b]) (hp1 : p₁ = 1 + (s.length : ℤ))
    (hT : TapeAt .blank (.mark :: s.map .bit) p₁ T)
    (hp2 : 1 + ((s.length + 1 : ℕ) : ℤ) = p₂) :
    TapeAt .blank (.mark :: s'.map .bit) p₂ (T.apply (.bit b, .right)) := by
  subst hs'; subst hp1; subst hp2
  exact tapeAt_mark_bits_append rfl hT b

lemma validCfg_step_init (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (hq : q = .start ∨ (∃ s, q = .readX s) ∨ (∃ r, q = .writeD r))
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inr q)
    (hv : ValidCtrlCfg M_SQ x y q cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hq with rfl | ⟨step, rfl⟩ | ⟨rem, rfl⟩
  · -- .start
    rcases hv with ⟨hInp, hOut, hA, hB, hP, hT, hS, hS2, hBanks⟩
    dsimp only [TM.advance] at hadv
    rw [hpc] at hadv
    dsimp only [mulRule, ctrlRule] at hadv
    by_cases hn0 : n = 0
    · have hview : (cfg.tape (.inr .inp)).view 0 = .sep := by
        rw [tapeAt_inp_view hInp]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      exact Or.inl hn0
    · have hview : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨0, by omega⟩) := by
        rw [tapeAt_inp_view hInp]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      refine ⟨by omega, ?_, ?_, ?_, ?_, 0, [], [], [], ?_⟩
      · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, writeRight] using
          tapeAt_apply_append hS2 .mark
      · apply banksAllBlank_step_work hBanks
        intro p
        simp [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll]
      · refine ⟨Nat.zero_le _, fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hInp
        · simp
        · simp
        · simp
        · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, writeRight] using
            tapeAt_apply_append hA .mark
        · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, writeRight] using
            tapeAt_apply_append hB .mark
        · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, writeRight] using
            tapeAt_apply_append hP .mark
        · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, writeRight] using
            tapeAt_apply_append hT .mark
  · -- .readX step
    rcases hv with ⟨hn, hOut, hS, hS2, hBanks, j, aP, bP, pP, hj, hj_step,
      hInp, haL, hbL, hpL, hA, hB, hP, hT⟩
    dsimp only [TM.advance] at hadv
    rw [hpc] at hadv
    dsimp only [mulRule, ctrlRule] at hadv
    rcases step with ⟨sv, hsv⟩
    dsimp only at hadv
    interval_cases sv
    · -- step = 0
      by_cases hj_lt : j < n
      · have hview : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨j, hj_lt⟩) := by
          rw [tapeAt_inp_view hInp]; split_ifs <;> first | (exfalso; omega) | rfl
        rw [hview] at hadv
        dsimp only [Option.map] at hadv
        injection hadv with hcfg'
        rw [← hcfg']
        refine ⟨hn, ?_, ?_, ?_, ?_, j, aP ++ [choice.1], bP, pP, hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
        · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
        · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
        · apply banksAllBlank_step_work hBanks
          intro p; simp [upd2W, upd1W, stayAll]
        · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hInp
        · simp [haL]
        · simp [hbL]
        · simp [hpL]
        · simpa [upd2W, upd1W, stayAll, writeRight] using
            tapeAt_mark_bits_append_rfl rfl rfl hA (by simp [haL])
        · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB
        · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hP
        · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
          have hlen_eq : 1 + 10 * j + (1 : Fin 10).val = (1 + 10 * j + (⟨0, hsv⟩ : Fin 10).val) + 1 := by
            dsimp only; omega
          rw [hlen_eq, List.replicate_succ']
          simpa [upd2W, upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
      · have hj_eq : j = n := by omega
        subst j
        have hview : (cfg.tape (.inr .inp)).view 0 = .sep := by
          rw [tapeAt_inp_view hInp]; split_ifs <;> first | (exfalso; omega) | rfl
        rw [hview] at hadv
        dsimp only [Option.map] at hadv
        injection hadv with hcfg'
        rw [← hcfg']
        refine ⟨hn, ?_, ?_, ?_, ?_, ?_, aP, bP, pP, 0, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
        · simpa [upd1W, stayAll, tape_apply_stay_self] using hOut
        · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
        · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
        · apply banksAllBlank_step_work hBanks
          intro p; simp [upd1W, stayAll]
        · simpa [upd1W, stayAll, stepMove, TM.Move.shift, hview] using tapeAt_apply_move hInp .right
        · simpa using haL
        · simpa using hbL
        · simpa using hpL
        · simpa [upd1W, stayAll, tape_apply_stay_self, haL] using hA
        · simpa [upd1W, stayAll, tape_apply_stay_self, hbL] using hB
        · simpa [upd1W, stayAll, tape_apply_stay_self, hpL] using hP
        · simpa [upd1W, stayAll, tape_apply_stay_self] using hT
    · -- step = 1
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP ++ [choice.1], bP, pP, hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hInp
      · simp [haL]
      · simp [hbL]
      · simp [hpL]
      · simpa [upd2W, upd1W, stayAll, writeRight] using
          tapeAt_mark_bits_append_rfl rfl rfl hA (by simp [haL])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (2 : Fin 10).val = (1 + 10 * j + (⟨1, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd2W, upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 2
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP, bP ++ [choice.1], pP, hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hInp
      · simp [haL]
      · simp [hbL]
      · simp [hpL]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd2W, upd1W, stayAll, writeRight] using
          tapeAt_mark_bits_append_rfl rfl rfl hB (by simp [hbL])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (3 : Fin 10).val = (1 + 10 * j + (⟨2, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd2W, upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 3
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP, bP ++ [choice.1], pP, hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hInp
      · simp [haL]
      · simp [hbL]
      · simp [hpL]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd2W, upd1W, stayAll, writeRight] using
          tapeAt_mark_bits_append_rfl rfl rfl hB (by simp [hbL])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (4 : Fin 10).val = (1 + 10 * j + (⟨3, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd2W, upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 4
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP, bP, pP ++ [choice.1], hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hInp
      · simp [haL]
      · simp [hbL]
      · simp [hpL]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd2W, upd1W, stayAll, writeRight] using
          tapeAt_mark_bits_append_rfl rfl rfl hP (by simp [hpL])
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (5 : Fin 10).val = (1 + 10 * j + (⟨4, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd2W, upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 5
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP, bP, pP ++ [choice.1], hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hInp
      · simp [haL]
      · simp [hbL]
      · simp [hpL]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd2W, upd1W, stayAll, writeRight] using
          tapeAt_mark_bits_append_rfl rfl rfl hP (by simp [hpL])
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (6 : Fin 10).val = (1 + 10 * j + (⟨5, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd2W, upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 6
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP, bP, pP, hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hInp
      · simpa using haL
      · simpa using hbL
      · simpa using hpL
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (7 : Fin 10).val = (1 + 10 * j + (⟨6, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 7
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP, bP, pP, hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hInp
      · simpa using haL
      · simpa using hbL
      · simpa using hpL
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (8 : Fin 10).val = (1 + 10 * j + (⟨7, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 8
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j, aP, bP, pP, hj, fun _ => hj_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hInp
      · simpa using haL
      · simpa using hbL
      · simpa using hpL
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * j + (9 : Fin 10).val = (1 + 10 * j + (⟨8, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep
    · -- step = 9
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hj_lt := hj_step (by dsimp only; omega)
      refine ⟨hn, ?_, ?_, ?_, ?_, j + 1, aP, bP, pP, hj_lt, fun h => by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, stepMove, TM.Move.shift] using tapeAt_apply_move hInp .right
      · simp [haL]; omega
      · simp [hbL]; omega
      · simp [hpL]; omega
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * (j + 1) + (0 : Fin 10).val =
            (1 + 10 * j + (⟨9, hsv⟩ : Fin 10).val) + 1 := by
          dsimp only; omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd2W, upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, mul_add, add_assoc] using hrep
  · -- .writeD rem
    rcases hv with ⟨hn, hOut, hS, hS2, hBanks, hInp, aBits, bBits, pBits, dDone,
      ha, hb, hp, hd_lt, hA, hB, hP, hT⟩
    dsimp only [TM.advance] at hadv
    rw [hpc] at hadv
    dsimp only [mulRule, ctrlRule] at hadv
    split_ifs at hadv with h0
    · dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      let g : GuessData n := ⟨aBits, bBits, pBits, dDone, ha, hb, hp, by omega⟩
      have hCore : PostCore M_SQ x y g ⟨.inr .alignP, fun i => (cfg.tape i).apply
          (upd3W .wA (stepMove ((cfg.tape (.inr .wA)).view 0) .left)
            .wB (stepMove ((cfg.tape (.inr .wB)).view 0) .left)
            .wP (stepMove ((cfg.tape (.inr .wP)).view 0) .left)
            (fun i => (cfg.tape i).view 0) i)⟩ := by
        refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [upd3W, upd2W, upd1W, tape_apply_stay_self] using hInp.2
        · simpa [upd3W, upd2W, upd1W, stepMove] using (tapeAt_apply_move hA .left).2
        · simpa [upd3W, upd2W, upd1W, stepMove] using (tapeAt_apply_move hB .left).2
        · simpa [upd3W, upd2W, upd1W, stepMove] using (tapeAt_apply_move hP .left).2
        · simpa [upd3W, upd2W, upd1W, tape_apply_stay_self] using hT.2
      refine ⟨g, hCore, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 0, le_of_lt (Nat.zero_lt_of_ne_zero (by omega)), ?_, ?_⟩
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd3W, upd2W, upd1W, stayAll]
      · simpa [upd3W, upd2W, upd1W, tape_apply_stay_self] using hOut
      · simpa [upd3W, upd2W, upd1W, tape_apply_stay_self] using hS
      · simpa [upd3W, upd2W, upd1W, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hA.1]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hB.1]
      · dsimp only; simp [upd3W, upd2W, upd1W, tape_apply_stay_self, hT.1]; ring
      · dsimp only; simp [upd3W, upd2W, upd1W, tape_apply_stay_self, hInp.1]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hP.1]
    · dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      refine ⟨hn, ?_, ?_, ?_, ?_, ?_, aBits, bBits, pBits, dDone + 1, ha, hb, hp,
        by dsimp only; omega, ?_, ?_, ?_, ?_⟩
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hInp
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hA
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hP
      · have hrep := tapeAt_replicate_append (b := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) hT
        have hlen_eq : 1 + 10 * n + (dDone + 1) = 1 + 10 * n + dDone + 1 := by omega
        rw [hlen_eq, List.replicate_succ']
        simpa [upd1W, stayAll, writeRight, Nat.cast_add, Nat.cast_mul, add_assoc] using hrep

lemma validCfg_step_out (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (hq : q = .alignP ∨ q = .copyOut ∨ q = .rewindAll)
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inr q)
    (hv : ValidCtrlCfg M_SQ x y q cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hq with rfl | rfl | rfl
  · -- .alignP
    rcases hv with ⟨g, hCore, hBanks, hOut, hS, hS2, hwA, hwB, hwT, k, hk, hInpP, hwPP⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv
    rw [hpc] at hadv
    dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < n
    · have hview : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k, hk_lt⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hInpP)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · congr 2; ext; push_cast; omega
        · exfalso; apply h2; refine ⟨by omega, ?_⟩
          rw [show (n + 1 + k : ℤ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.left, by simp [upd2W, upd1W, stepMove]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hInpP]; ring
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwPP]; ring
    · have hkeq : k = n := by omega
      subst k
      have hview : (cfg.tape (.inr .inp)).view 0 = .blank := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hInpP)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · exfalso
          have heq : (n + 1 + n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
          have h2' := h2.2
          rw [heq, Int.toNat_natCast] at h2'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 0, Nat.zero_le n, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.left, by simp [upd2W, upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.right, by simp [upd2W, upd1W, stepMove]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hInpP]; ring
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwPP]; omega
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
  · -- .copyOut
    rcases hv with ⟨g, hCore, hBanks, hS, hS2, hInpP, hwA, hwB, hwT, k, hk, hwPP, hOut⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv
    rw [hpc] at hadv
    dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < n
    · have hpk : n + k < g.pBits.length := by rw [g.hp]; omega
      have hview : (cfg.tape (.inr .wP)).view 0 = .bit g.pBits[n + k] := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwPP)]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 2
          rw [show (n + 1 + k : ℤ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          omega
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [g.hp, show (n + 1 + k : ℤ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hInpP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwPP]; ring
      · have hdrop_len : k < (g.pBits.drop n).length := by simp [g.hp]; omega
        have hlen_out : (((g.pBits.drop n).take k).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length = k := by
          simp [List.length_take, g.hp]; omega
        have hOut_len : TapeAt .blank (((g.pBits.drop n).take k).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)))
            (((g.pBits.drop n).take k).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length
            (cfg.tape (.inr .out)) := by
          rwa [hlen_out]
        have hap := tapeAt_apply_append hOut_len (MulAlpha.bit g.pBits[n + k])
        have htake_eq : ((g.pBits.drop n).take (k + 1)).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet)) =
            ((g.pBits.drop n).take k).map MulAlpha.bit ++ [MulAlpha.bit g.pBits[n + k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hdrop_len, Option.toList_some,
            List.map_append, List.map_singleton, List.getElem_drop]
        have hpos_eq : ((((g.pBits.drop n).take k).map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length : ℤ) + 1 =
            ((k + 1 : ℕ) : ℤ) := by
          rw [hlen_out]; push_cast; ring
        rw [← htake_eq, hpos_eq] at hap
        simpa [upd2W, upd1W, writeRight] using hap
    · have hkeq : k = n := by omega
      subst k
      have hview : (cfg.tape (.inr .wP)).view 0 = .blank := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwPP)]
        split_ifs with h0 h1
        · exfalso; omega
        · exfalso
          have h1' := h1.2
          rw [g.hp, show (n + 1 + n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h1'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have houtDone : OutDone M_SQ g cfg := by
        have htake : (g.pBits.drop n).take n = g.pBits.drop n := by
          apply List.take_of_length_le; simp [g.hp]; omega
        simpa [OutDone, htake] using hOut.2
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.left, by simp [upd3W, upd2W, upd1W, stepMove]⟩ ⟨.stay, by simp [upd3W, upd2W, upd1W, stepMove]⟩
          ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩ ⟨.left, by simp [upd3W, upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
      · simpa [OutDone, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using houtDone
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd3W, upd2W, upd1W, stayAll]
      · simpa [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hInpP]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hInpP]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwA]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwA]
      · dsimp only; simp [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwPP]; omega
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwPP]; omega
  · -- .rewindAll
    rcases hv with ⟨g, hCore, hOut, hBanks, hS, hS2, hwT, hIlo, hIhi, hAlo, hAhi, hBlo, hBhi, hPlo, hPhi⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv
    rw [hpc] at hadv
    dsimp only [mulRule, ctrlRule] at hadv
    have hI_blank : (cfg.tape (.inr .inp)).view 0 = .blank ↔ (cfg.tape (.inr .inp)).pos = -1 := by
      rw [tapeAt_inp_view (postCore_inp_tapeAt hCore rfl)]
      split_ifs with h1 hsep h2
      · constructor
        · intro h; cases h
        · intro hm1; omega
      · constructor
        · intro h; cases h
        · intro hm1; omega
      · constructor
        · intro h; cases h
        · intro hm1; omega
      · constructor
        · intro _; omega
        · intro _; rfl
    have hA_mark : (cfg.tape (.inr .wA)).view 0 = .mark ↔ (cfg.tape (.inr .wA)).pos = 0 := by
      rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore rfl)]
      split_ifs with h0 h1
      · simp [h0]
      · constructor
        · intro h; cases h
        · intro h; exfalso; exact h0 h
      · constructor
        · intro h; cases h
        · intro h; exfalso; exact h0 h
    have hB_mark : (cfg.tape (.inr .wB)).view 0 = .mark ↔ (cfg.tape (.inr .wB)).pos = 0 := by
      rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore rfl)]
      split_ifs with h0 h1
      · simp [h0]
      · constructor
        · intro h; cases h
        · intro h; exfalso; exact h0 h
      · constructor
        · intro h; cases h
        · intro h; exfalso; exact h0 h
    have hP_mark : (cfg.tape (.inr .wP)).view 0 = .mark ↔ (cfg.tape (.inr .wP)).pos = 0 := by
      rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore rfl)]
      split_ifs with h0 h1
      · simp [h0]
      · constructor
        · intro h; cases h
        · intro h; exfalso; exact h0 h
      · constructor
        · intro h; cases h
        · intro h; exfalso; exact h0 h
    by_cases hdone : (cfg.tape (.inr .inp)).view 0 = .blank ∧
        (cfg.tape (.inr .wA)).view 0 = .mark ∧
        (cfg.tape (.inr .wB)).view 0 = .mark ∧
        (cfg.tape (.inr .wP)).view 0 = .mark
    · simp only [hdone, ↓reduceIte] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      have hpI := hI_blank.mp hdone.1
      have hpA := hA_mark.mp hdone.2.1
      have hpB := hB_mark.mp hdone.2.2.1
      have hpP := hP_mark.mp hdone.2.2.2
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
      · exact postCore_preserve hCore
          ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hdone.1]⟩
          ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hdone.2.1]⟩
          ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hdone.2.2.1]⟩
          ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hdone.2.2.2]⟩
          ⟨.stay, by simp [upd5W, upd4W, upd3W, upd2W, upd1W]⟩
      · simpa [OutDone, upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks
        intro p; simp [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll]
      · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpI]
      · dsimp only; simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpA]
      · dsimp only; simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpB]
      · dsimp only; simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpP]
      · dsimp only; simp [upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd5W, upd4W, upd3W, upd2W, upd1W, writeRight] using tapeAt_apply_append hS .mark
    · simp only [hdone, ↓reduceIte] at hadv
      dsimp only [Option.map] at hadv
      injection hadv with hcfg'
      rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨(if (cfg.tape (.inr .inp)).view 0 = .blank then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨(if (cfg.tape (.inr .wA)).view 0 = .mark then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨(if (cfg.tape (.inr .wB)).view 0 = .mark then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨(if (cfg.tape (.inr .wP)).view 0 = .mark then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨.stay, by simp [upd4W, upd3W, upd2W, upd1W]⟩
      · simpa [OutDone, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks
        intro p; simp [upd4W, upd3W, upd2W, upd1W, stayAll]
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hIlo
        · have hne : (cfg.tape (.inr .inp)).pos ≠ -1 := hI_blank.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hAlo
        · have hne : (cfg.tape (.inr .wA)).pos ≠ 0 := hA_mark.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hBlo
        · have hne : (cfg.tape (.inr .wB)).pos ≠ 0 := hB_mark.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hPlo
        · have hne : (cfg.tape (.inr .wP)).pos ≠ 0 := hP_mark.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega

lemma tapeAt_mark_bits_append_eq {A_SQ : Type} {s s' : List Bool} {L : ℕ} {b : Bool}
    {T : TM.Tape (MulAlpha A_SQ)} (hL : s.length = L) (hs' : s' = s ++ [b])
    (hT : TapeAt .blank (.mark :: s.map .bit) (1 + L) T) :
    TapeAt .blank (.mark :: s'.map .bit) (1 + (L + 1)) (T.apply (.bit b, .right)) := by
  subst hs'
  exact tapeAt_mark_bits_append hL hT b

lemma banksAtPad_zero_of_allBlank {M_SQ : SquareDecider} {n : ℕ} (x y : Word n) (g : GuessData n)
    {cfg : Config (M_mul M_SQ)} (hb : BanksAllBlank M_SQ cfg) :
    BanksAtPad M_SQ x y g 0 cfg := by
  refine ⟨fun j hj => ?_, fun j _ => hb j, fun t _ => hb 0 t⟩
  exact absurd hj (Fin.not_lt_zero j)

lemma banksAtPad_one_of {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)}
    (h0 : BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))))
    (h1 : BankBlank M_SQ (fun t => cfg.tape (.inl (1, t))))
    (h2 : BankBlank M_SQ (fun t => cfg.tape (.inl (2, t)))) :
    BanksAtPad M_SQ x y g 1 cfg := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun t _ => h1 t⟩
  · fin_cases j
    · exact h0
    · simp at hj
    · simp at hj
  · fin_cases j
    · simp at hj
    · simp at hj
    · exact h2

lemma banksAtPad_two_of {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)}
    (h0 : BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))))
    (h1 : BankReady M_SQ (NVal x y g 1) (10 * n + g.d) (fun t => cfg.tape (.inl (1, t))))
    (h2 : BankBlank M_SQ (fun t => cfg.tape (.inl (2, t)))) :
    BanksAtPad M_SQ x y g 2 cfg := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun t _ => h2 t⟩
  · fin_cases j
    · exact h0
    · exact h1
    · simp at hj
  · fin_cases j
    · simp at hj
    · simp at hj
    · simp at hj

lemma banksAtPad_step_work {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {i : Fin 3} {q' : MulState M_SQ.State} {cfg : Config (M_mul M_SQ)}
    (hb : BanksAtPad M_SQ x y g i cfg)
    {ops : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move}
    (hstay : ∀ p, ops (.inl p) = ((cfg.tape (.inl p)).view 0, .stay)) :
    BanksAtPad M_SQ x y g i ⟨q', fun t => (cfg.tape t).apply (ops t)⟩ := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun t ht => ?_⟩
  · simpa [hstay, tape_apply_stay_self] using hb.1 j hj
  · intro t; simpa [hstay, tape_apply_stay_self] using hb.2.1 j hj t
  · simpa [hstay, tape_apply_stay_self] using hb.2.2 t ht

lemma banksAtPad_with_pc {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {i : Fin 3} {cfg : Config (M_mul M_SQ)} {q' : MulState M_SQ.State}
    (hb : BanksAtPad M_SQ x y g i cfg) :
    BanksAtPad M_SQ x y g i ⟨q', cfg.tape⟩ := hb

lemma banksAtN3_of {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)}
    (h0 : BankReady M_SQ (NVal x y g 0) (10 * n + g.d) (fun t => cfg.tape (.inl (0, t))))
    (h1 : BankReady M_SQ (NVal x y g 1) (10 * n + g.d) (fun t => cfg.tape (.inl (1, t))))
    (h2 : BankBlank M_SQ (fun t => cfg.tape (.inl (2, t)))) :
    BanksAtN3 M_SQ x y g cfg :=
  ⟨banksAtPad_two_of h0 h1 h2, h2 M_SQ.input⟩

lemma banksAtN3_step_work {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {q' : MulState M_SQ.State} {cfg : Config (M_mul M_SQ)}
    (hb : BanksAtN3 M_SQ x y g cfg)
    {ops : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move}
    (hstay : ∀ p, ops (.inl p) = ((cfg.tape (.inl p)).view 0, .stay)) :
    BanksAtN3 M_SQ x y g ⟨q', fun t => (cfg.tape t).apply (ops t)⟩ :=
  ⟨banksAtPad_step_work hb.1 hstay, by simpa [hstay, tape_apply_stay_self] using hb.2⟩

lemma banksAtN3_with_pc {M_SQ : SquareDecider} {n : ℕ} {x y : Word n} {g : GuessData n}
    {cfg : Config (M_mul M_SQ)} {q' : MulState M_SQ.State}
    (hb : BanksAtN3 M_SQ x y g cfg) :
    BanksAtN3 M_SQ x y g ⟨q', cfg.tape⟩ := hb

lemma validCfg_step_prepN1 (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (hq : (∃ r, q = .prepN1_zeros r) ∨ q = .prepN1_copyA ∨ (∃ r, q = .prepN1_gap r) ∨
      q = .prepN1_copyX ∨ q = .prepN1_padK ∨ (∃ r, q = .prepN1_tail r))
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inr q)
    (hv : ValidCtrlCfg M_SQ x y q cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hq with ⟨rem, rfl⟩ | rfl | ⟨rem, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩
  · -- .prepN1_zeros rem
    rcases hv with ⟨g, hCore, hOut, hBanks, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, banksAllBlank_with_pc hBanks,
        hS2, hwI, hwB, hwP, hwT, 0, Nat.zero_le _, by simpa using hwA, ?_⟩
      simpa [h0] using hS
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hs' : List.replicate (6 - (rem.val - 1)) false = List.replicate (6 - rem.val) false ++ [false] := by
          rw [show 6 - (rem.val - 1) = (6 - rem.val) + 1 by omega, List.replicate_succ']
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp only [List.length_replicate]; omega) hS
          (by simp only [List.length_replicate]; omega)
  · -- .prepN1_copyA
    rcases hv with ⟨g, hCore, hOut, hBanks, hS2, hwI, hwB, hwP, hwT, k, hk, hwA, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < 2 * n
    · have hak : k < g.aBits.length := by rw [g.ha]; exact hk_lt
      have hview : (cfg.tape (.inr .wA)).view 0 = .bit g.aBits[k] := by
        rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore hwA)]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 2
          rw [show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [g.ha, show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwA]; ring
      · have hs' : List.replicate 6 false ++ g.aBits.take (k + 1) =
            (List.replicate 6 false ++ g.aBits.take k) ++ [g.aBits[k]] := by
          rw [List.append_assoc, List.take_add_one,
            List.getElem?_eq_getElem hak, Option.toList_some]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.ha]; omega) hS (by simp [g.ha]; omega)
    · have hkeq : k = 2 * n := by omega
      subst k
      have hview : (cfg.tape (.inr .wA)).view 0 = .blank := by
        rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore hwA)]
        split_ifs with h0 h1
        · exfalso; omega
        · exfalso
          have h1' := h1.2
          rw [g.ha, show (1 + (2 * n : ℕ) : ℤ) = ((1 + 2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h1'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      have htake : g.aBits.take (2 * n) = g.aBits := List.take_of_length_le (by rw [g.ha])
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, banksAllBlank_with_pc hBanks,
        hS2, hwI, by simpa using hwA, hwB, hwP, hwT, by decide, ?_⟩
      simpa [htake] using hS
  · -- .prepN1_gap rem
    rcases hv with ⟨g, hCore, hOut, hBanks, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      have h3 : 3 - rem.val = 3 := by omega
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, banksAllBlank_with_pc hBanks,
        hS2, hwA, hwB, hwP, hwT, 0, Nat.zero_le _, hwI, ?_⟩
      have hlist : List.replicate 6 false ++ g.aBits ++ [false, false, false] =
          List.replicate 6 false ++ g.aBits ++ List.replicate (3 - rem.val) false := by
        rw [h3]; rfl
      rw [hlist]
      simpa [h0] using hS
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hs' : List.replicate 6 false ++ g.aBits ++ List.replicate (3 - (rem.val - 1)) false =
            (List.replicate 6 false ++ g.aBits ++ List.replicate (3 - rem.val) false) ++ [false] := by
          have hrep : List.replicate (3 - (rem.val - 1)) false = List.replicate (3 - rem.val) false ++ [false] := by
            rw [show 3 - (rem.val - 1) = (3 - rem.val) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.ha]; omega) hS (by simp [g.ha]; omega)
  · -- .prepN1_copyX
    rcases hv with ⟨g, hCore, hOut, hBanks, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < n
    · have hview : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k, hk_lt⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]
      · have hs' : List.replicate 6 false ++ g.aBits ++ [false, false, false] ++
            (List.ofFn x).take (k + 1) =
            (List.replicate 6 false ++ g.aBits ++ [false, false, false] ++ (List.ofFn x).take k) ++
              [x ⟨k, hk_lt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [List.length_ofFn]; exact hk_lt),
            Option.toList_some, List.getElem_ofFn]
          simp only [List.append_assoc]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.ha, List.length_ofFn]; omega) hS (by simp [g.ha, List.length_ofFn]; omega)
    · have hkeq : k = n := by omega
      subst k
      have hview : (cfg.tape (.inr .inp)).view 0 = .sep := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have htake : (List.ofFn x).take n = List.ofFn x := List.take_of_length_le (by simp [List.length_ofFn])
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, n, le_refl _, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · simpa [upd1W, stayAll, tape_apply_stay_self, htake] using hS
  · -- .prepN1_padK
    rcases hv with ⟨g, hCore, hOut, hBanks, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_pos : 0 < k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hview : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k', by omega⟩) := by
        have hwI' : (cfg.tape (.inr .inp)).pos = (k' : ℤ) := by rw [hwI]; push_cast; ring
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI')]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k', by omega, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd2W, upd1W, stayAll]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · have hs' : List.replicate 6 false ++ g.aBits ++ [false, false, false] ++ List.ofFn x ++
            List.replicate (n - k') false =
            (List.replicate 6 false ++ g.aBits ++ [false, false, false] ++ List.ofFn x ++
              List.replicate (n - (k' + 1)) false) ++ [false] := by
          have hrep : List.replicate (n - k') false = List.replicate (n - (k' + 1)) false ++ [false] := by
            rw [show n - k' = (n - (k' + 1)) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.ha, List.length_ofFn]; omega) hS (by simp [g.ha, List.length_ofFn]; omega)
    · have hk0 : k = 0 := by omega
      subst k
      have hwIm1 : (cfg.tape (.inr .inp)).pos = -1 := by rw [hwI]; simp
      have hview : (cfg.tape (.inr .inp)).view 0 = .blank := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwIm1)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwIm1]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
  · -- .prepN1_tail rem
    rcases hv with ⟨g, hCore, hOut, hBanks, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have hbits := bitsN1_val x y g
      have hs' : bitsN1 x g.aBits = (List.replicate 6 false ++ g.aBits ++ [false, false, false] ++
          List.ofFn x ++ List.replicate (n + (4 - rem.val)) false) ++ [true] := by
        rw [show n + (4 - rem.val) = n + 4 by omega]
        simp [bitsN1, List.append_assoc]
      refine ⟨g, ?_, ?_, 0, bitsN1 x g.aBits, by simpa using hbits.2, hbits.1, ?_, ?_, ?_,
        rfl, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simp [bitsN1, List.append_assoc]
      · exact banksAtPad_zero_of_allBlank x y g
          (banksAllBlank_step_work hBanks (fun p => by simp [upd1W, stayAll]))
      · refine ⟨?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hS2.1]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
        · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.ha, List.length_ofFn, h0]; omega) hS
          (by simp [g.ha, List.length_ofFn, hbits.2]; omega)
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hBanks 0 M_SQ.input
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · apply banksAllBlank_step_work hBanks; intro p; simp [upd1W, stayAll]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hs' : List.replicate 6 false ++ g.aBits ++ [false, false, false] ++ List.ofFn x ++
            List.replicate (n + (4 - (rem.val - 1))) false =
            (List.replicate 6 false ++ g.aBits ++ [false, false, false] ++ List.ofFn x ++
              List.replicate (n + (4 - rem.val)) false) ++ [false] := by
          have hrep : List.replicate (n + (4 - (rem.val - 1))) false =
              List.replicate (n + (4 - rem.val)) false ++ [false] := by
            rw [show n + (4 - (rem.val - 1)) = (n + (4 - rem.val)) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.ha, List.length_ofFn]; omega) hS
          (by simp [g.ha, List.length_ofFn]; omega)

lemma validCfg_step_prepN2 (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (hq : q = .prepN2_seekY ∨ (∃ r, q = .prepN2_zeros r) ∨ q = .prepN2_copyB ∨
      (∃ r, q = .prepN2_gap r) ∨ q = .prepN2_copyY ∨ q = .prepN2_padK ∨
      (∃ r, q = .prepN2_tail r))
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inr q)
    (hv : ValidCtrlCfg M_SQ x y q cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hq with rfl | ⟨rem, rfl⟩ | rfl | ⟨rem, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩
  · -- .prepN2_seekY
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS2, hS, hwA, hwB, hwP, hwT, hIlo, hIhi⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hlt : (cfg.tape (.inr .inp)).pos < n
    · have hview : (cfg.tape (.inr .inp)).view 0 =
          .bit (x ⟨(cfg.tape (.inr .inp)).pos.toNat, by omega⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore rfl)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift]; omega
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift]; omega
    · have heq : (cfg.tape (.inr .inp)).pos = n := by omega
      have hview : (cfg.tape (.inr .inp)).view 0 = .sep := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore heq)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, heq]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
  · -- .prepN2_zeros rem
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, hB0, hB1, hB2,
        hS2, hwI, hwA, hwP, hwT, 0, Nat.zero_le _, by simpa using hwB, ?_⟩
      simpa [h0] using hS
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hs' : List.replicate (6 - (rem.val - 1)) false = List.replicate (6 - rem.val) false ++ [false] := by
          rw [show 6 - (rem.val - 1) = (6 - rem.val) + 1 by omega, List.replicate_succ']
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp only [List.length_replicate]; omega) hS
          (by simp only [List.length_replicate]; omega)
  · -- .prepN2_copyB
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwP, hwT, k, hk, hwB, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < 2 * n
    · have hbk : k < g.bBits.length := by rw [g.hb]; exact hk_lt
      have hview : (cfg.tape (.inr .wB)).view 0 = .bit g.bBits[k] := by
        rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore hwB)]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 2
          rw [show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [g.hb, show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwB]; ring
      · have hs' : List.replicate 6 false ++ g.bBits.take (k + 1) =
            (List.replicate 6 false ++ g.bBits.take k) ++ [g.bBits[k]] := by
          rw [List.append_assoc, List.take_add_one,
            List.getElem?_eq_getElem hbk, Option.toList_some]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.hb]; omega) hS (by simp [g.hb]; omega)
    · have hkeq : k = 2 * n := by omega
      subst k
      have hview : (cfg.tape (.inr .wB)).view 0 = .blank := by
        rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore hwB)]
        split_ifs with h0 h1
        · exfalso; omega
        · exfalso
          have h1' := h1.2
          rw [g.hb, show (1 + (2 * n : ℕ) : ℤ) = ((1 + 2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h1'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      have htake : g.bBits.take (2 * n) = g.bBits := List.take_of_length_le (by rw [g.hb])
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, hB0, hB1, hB2,
        hS2, hwI, hwA, by simpa using hwB, hwP, hwT, by decide, ?_⟩
      simpa [htake] using hS
  · -- .prepN2_gap rem
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      have h3 : 3 - rem.val = 3 := by omega
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, hB0, hB1, hB2,
        hS2, hwA, hwB, hwP, hwT, 0, Nat.zero_le _, by simpa using hwI, ?_⟩
      have hlist : List.replicate 6 false ++ g.bBits ++ [false, false, false] =
          List.replicate 6 false ++ g.bBits ++ List.replicate (3 - rem.val) false := by
        rw [h3]; rfl
      rw [hlist]
      simpa [h0] using hS
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hs' : List.replicate 6 false ++ g.bBits ++ List.replicate (3 - (rem.val - 1)) false =
            (List.replicate 6 false ++ g.bBits ++ List.replicate (3 - rem.val) false) ++ [false] := by
          have hrep : List.replicate (3 - (rem.val - 1)) false = List.replicate (3 - rem.val) false ++ [false] := by
            rw [show 3 - (rem.val - 1) = (3 - rem.val) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.hb]; omega) hS (by simp [g.hb]; omega)
  · -- .prepN2_copyY
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < n
    · have hview : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k, hk_lt⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · congr 1; congr 1; apply Fin.ext; dsimp only
          rw [show (n : ℤ) + 1 + (k : ℕ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
          omega
        · exfalso; apply h2; refine ⟨by omega, ?_⟩
          rw [show (n + 1 + k : ℤ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · have hs' : List.replicate 6 false ++ g.bBits ++ [false, false, false] ++
            (List.ofFn y).take (k + 1) =
            (List.replicate 6 false ++ g.bBits ++ [false, false, false] ++ (List.ofFn y).take k) ++
              [y ⟨k, hk_lt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [List.length_ofFn]; exact hk_lt),
            Option.toList_some, List.getElem_ofFn]
          simp only [List.append_assoc]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.hb, List.length_ofFn]; omega) hS (by simp [g.hb, List.length_ofFn]; omega)
    · have hkeq : k = n := by omega
      subst k
      have hview : (cfg.tape (.inr .inp)).view 0 = .blank := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · exfalso
          have heq : (n + 1 + n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
          have h2' := h2.2
          rw [heq, Int.toNat_natCast] at h2'; omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have htake : (List.ofFn y).take n = List.ofFn y := List.take_of_length_le (by simp [List.length_ofFn])
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, n, le_refl _, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · simpa [upd1W, stayAll, tape_apply_stay_self, htake] using hS
  · -- .prepN2_padK
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_pos : 0 < k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hview : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k', by omega⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · congr 1; congr 1; apply Fin.ext; dsimp only
          rw [show (n : ℤ) + (k' + 1 : ℕ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
          omega
        · exfalso; apply h2; refine ⟨by omega, ?_⟩
          rw [show (n : ℤ) + (k' + 1 : ℕ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k', by omega, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · have hs' : List.replicate 6 false ++ g.bBits ++ [false, false, false] ++ List.ofFn y ++
            List.replicate (n - k') false =
            (List.replicate 6 false ++ g.bBits ++ [false, false, false] ++ List.ofFn y ++
              List.replicate (n - (k' + 1)) false) ++ [false] := by
          have hrep : List.replicate (n - k') false = List.replicate (n - (k' + 1)) false ++ [false] := by
            rw [show n - k' = (n - (k' + 1)) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.hb, List.length_ofFn]; omega) hS (by simp [g.hb, List.length_ofFn]; omega)
    · have hk0 : k = 0 := by omega
      subst k
      have hwIn : (cfg.tape (.inr .inp)).pos = n := by rw [hwI]; simp
      have hview : (cfg.tape (.inr .inp)).view 0 = .sep := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwIn)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd1W, stepMove, hview]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwIn]; ring
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
  · -- .prepN2_tail rem
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have hbits := bitsN2_val x y g
      have hs' : bitsN2 y g.bBits = (List.replicate 6 false ++ g.bBits ++ [false, false, false] ++
          List.ofFn y ++ List.replicate (n + (4 - rem.val)) false) ++ [true] := by
        rw [show n + (4 - rem.val) = n + 4 by omega]
        simp [bitsN2, List.append_assoc]
      refine ⟨g, ?_, ?_, 1, bitsN2 y g.bBits, by simpa using hbits.2, hbits.1, ?_, ?_, ?_,
        rfl, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simp [bitsN2, List.append_assoc]
      · exact banksAtPad_one_of
          (by simpa [upd1W, stayAll, tape_apply_stay_self] using hB0)
          (fun t => by simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t)
          (fun t => by simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t)
      · refine ⟨?_, ?_, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hS2.1]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
        · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.hb, List.length_ofFn, h0]; omega) hS
          (by simp [g.hb, List.length_ofFn, hbits.2]; omega)
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 M_SQ.input
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by dsimp only; omega, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hB0
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB1 t
      · intro t; simpa [upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hs' : List.replicate 6 false ++ g.bBits ++ [false, false, false] ++ List.ofFn y ++
            List.replicate (n + (4 - (rem.val - 1))) false =
            (List.replicate 6 false ++ g.bBits ++ [false, false, false] ++ List.ofFn y ++
              List.replicate (n + (4 - rem.val)) false) ++ [false] := by
          have hrep : List.replicate (n + (4 - (rem.val - 1))) false =
              List.replicate (n + (4 - rem.val)) false ++ [false] := by
            rw [show n + (4 - (rem.val - 1)) = (n + (4 - rem.val)) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.hb, List.length_ofFn]; omega) hS
          (by simp [g.hb, List.length_ofFn]; omega)

lemma validCfg_step_n3_part1 (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (hq : q = .n3_rewind ∨ q = .n3_initA0 ∨ q = .n3_initA1 ∨ q = .n3_copyA ∨
      (∃ c, q = .n3_addB c) ∨ q = .n3_seek2P ∨ (∃ c, q = .n3_add2P c))
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inr q)
    (hv : ValidCtrlCfg M_SQ x y q cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hq with rfl | rfl | rfl | rfl | ⟨carry, rfl⟩ | rfl | ⟨carry, rfl⟩
  · -- .n3_rewind
    rcases hv with ⟨g, hCore, hOut, hB0, hB1, hB2, hS, hS2, hwT,
      hIlo, hIhi, hAlo, hAhi, hBlo, hBhi, hPlo, hPhi⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    have hI_blank : (cfg.tape (.inr .inp)).view 0 = .blank ↔ (cfg.tape (.inr .inp)).pos = -1 := by
      rw [tapeAt_inp_view (postCore_inp_tapeAt hCore rfl)]
      split_ifs with h1 hsep h2
      · exact ⟨(fun h => by cases h), (fun h => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by omega)⟩
      · exact ⟨(fun h => by cases h), (fun h => by omega)⟩
      · exact ⟨(fun _ => by omega), (fun _ => rfl)⟩
    have hA_mark : (cfg.tape (.inr .wA)).view 0 = .mark ↔ (cfg.tape (.inr .wA)).pos = 0 := by
      rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore rfl)]
      split_ifs with h0 h1
      · simp [h0]
      · exact ⟨(fun h => by cases h), (fun h => False.elim (h0 h))⟩
      · exact ⟨(fun h => by cases h), (fun h => False.elim (h0 h))⟩
    have hB_mark : (cfg.tape (.inr .wB)).view 0 = .mark ↔ (cfg.tape (.inr .wB)).pos = 0 := by
      rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore rfl)]
      split_ifs with h0 h1
      · simp [h0]
      · exact ⟨(fun h => by cases h), (fun h => False.elim (h0 h))⟩
      · exact ⟨(fun h => by cases h), (fun h => False.elim (h0 h))⟩
    have hP_mark : (cfg.tape (.inr .wP)).view 0 = .mark ↔ (cfg.tape (.inr .wP)).pos = 0 := by
      rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore rfl)]
      split_ifs with h0 h1
      · simp [h0]
      · exact ⟨(fun h => by cases h), (fun h => False.elim (h0 h))⟩
      · exact ⟨(fun h => by cases h), (fun h => False.elim (h0 h))⟩
    by_cases hdone : (cfg.tape (.inr .inp)).view 0 = .blank ∧
        (cfg.tape (.inr .wA)).view 0 = .mark ∧
        (cfg.tape (.inr .wB)).view 0 = .mark ∧
        (cfg.tape (.inr .wP)).view 0 = .mark
    · simp only [hdone, ↓reduceIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have hpI := hI_blank.mp hdone.1
      have hpA := hA_mark.mp hdone.2.1
      have hpB := hB_mark.mp hdone.2.2.1
      have hpP := hP_mark.mp hdone.2.2.2
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hdone.1]⟩
          ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hdone.2.1]⟩
          ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hdone.2.2.1]⟩
          ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hdone.2.2.2]⟩
          ⟨.stay, by simp [upd4W, upd3W, upd2W, upd1W]⟩
      · simpa [OutDone, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_of
          (by simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hB0)
          (by simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hB1)
          (fun t => by simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hB2 t)
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpI]
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpA]
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpB]
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hpP]
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
    · simp only [hdone, ↓reduceIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨(if (cfg.tape (.inr .inp)).view 0 = .blank then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨(if (cfg.tape (.inr .wA)).view 0 = .mark then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨(if (cfg.tape (.inr .wB)).view 0 = .mark then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨(if (cfg.tape (.inr .wP)).view 0 = .mark then TM.Move.stay else TM.Move.left),
            by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
          ⟨.stay, by simp [upd4W, upd3W, upd2W, upd1W]⟩
      · simpa [OutDone, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hB0
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hB1
      · intro t; simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hB2 t
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hIlo
        · have hne : (cfg.tape (.inr .inp)).pos ≠ -1 := hI_blank.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hAlo
        · have hne : (cfg.tape (.inr .wA)).pos ≠ 0 := hA_mark.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hBlo
        · have hne : (cfg.tape (.inr .wB)).pos ≠ 0 := hB_mark.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs with h <;> simp [TM.Move.shift]
        · exact hPlo
        · have hne : (cfg.tape (.inr .wP)).pos ≠ 0 := hP_mark.not.mp h
          omega
      · dsimp only; simp [upd4W, upd3W, upd2W, upd1W, stepMove, TM.Tape.apply]
        split_ifs <;> simp [TM.Move.shift] <;> omega
  · -- .n3_initA0
    rcases hv with ⟨g, hCore, hOut, hBanks, hS, hS2, hwI, hwA, hwB, hwP, hwT⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
    refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
    · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
    · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
    · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
    · simpa [upd1W, writeRight] using tapeAt_apply_append hS2 (.bit false)
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
  · -- .n3_initA1
    rcases hv with ⟨g, hCore, hOut, hBanks, hS, hS2, hwI, hwA, hwB, hwP, hwT⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
    refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 0, Nat.zero_le _, ?_, ?_, ?_⟩
    · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
    · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
    · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
    · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwB]
    · simpa [upd1W, writeRight] using tapeAt_apply_append hS2 (.bit false)
  · -- .n3_copyA
    rcases hv with ⟨g, hCore, hOut, hBanks, hS, hwI, hwP, hwT, k, hk, hwA, hwB, hS2⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < 2 * n
    · have hak : k < g.aBits.length := by rw [g.ha]; exact hk_lt
      have hview : (cfg.tape (.inr .wA)).view 0 = .bit g.aBits[k] := by
        rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore hwA)]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 2
          rw [show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [g.ha, show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, hk_lt, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
          ⟨.right, by simp [upd3W, upd2W, upd1W, stepMove, hview]⟩
          ⟨.right, by simp [upd3W, upd2W, upd1W, stepMove]⟩
          ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
          ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
      · simpa [OutDone, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd3W, upd2W, upd1W, stayAll])
      · simpa [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwA]; ring
      · dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwB]; ring
      · have hs' : [false, false] ++ g.aBits.take (k + 1) =
            ([false, false] ++ g.aBits.take k) ++ [g.aBits[k]] := by
          rw [List.append_assoc, List.take_add_one, List.getElem?_eq_getElem hak, Option.toList_some]
        simpa [upd3W, upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [g.ha]; omega) hS2 (by simp [g.ha]; omega)
    · have hkeq : k = 2 * n := by omega
      subst k
      have hview : (cfg.tape (.inr .wA)).view 0 = .blank := by
        rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore hwA)]
        split_ifs with h0 h1
        · exfalso; omega
        · exfalso; have h1' := h1.2
          rw [g.ha, show (1 + (2 * n : ℕ) : ℤ) = ((1 + 2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h1'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have htakeA : g.aBits.take (2 * n) = g.aBits := List.take_of_length_le (by rw [g.ha])
      have htakeB : g.bBits.take (2 * n) = g.bBits := List.take_of_length_le (by rw [g.hb])
      have hdrop0 : g.aBits.drop (2 * n) = [] :=
        List.drop_eq_nil_of_le (by rw [g.ha])
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, 2 * n, [false, false] ++ g.aBits,
        le_refl _, by simp [g.ha], ?_, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.left, by simp [upd2W, upd1W, stepMove]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · simp [htakeA]
      · simp [htakeA, htakeB, hdrop0]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwB]
      · have hS2' := tapeAt_apply_move hS2 .left
        have hpos : (1 + 2 + (2 * n : ℕ) : ℤ) + TM.Move.shift TM.Move.left = 1 + ↑(2 * n) + 1 := by
          simp [TM.Move.shift]; ring
        rw [hpos, htakeA] at hS2'
        simpa [upd2W, upd1W, stepMove] using hS2'
  · -- .n3_addB carry
    rcases hv with ⟨g, hCore, hOut, hBanks, hS, hwI, hwP, hwT,
      k, acc, hk, hacc_len, hacc_pref, hinv, hwB, hS2⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_pos : 0 < k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk'_lt : k' < 2 * n := by omega
      have hak : k' < g.aBits.length := by rw [g.ha]; exact hk'_lt
      have hbk : k' < g.bBits.length := by rw [g.hb]; exact hk'_lt
      have hviewB : (cfg.tape (.inr .wB)).view 0 = .bit g.bBits[k'] := by
        rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore hwB)]
        split_ifs with h0 h1
        · exfalso; omega
        · exact congrArg MulAlpha.bit (list_getElem_congr_val (by rw [Int.toNat_natCast]; omega))
        · exfalso; apply h1; exact ⟨by omega, hbk⟩
      have ha_acc : acc[k' + 2]'(by omega) = g.aBits[k'] := by
        have hq := congrArg (fun l : List Bool => l[k' + 2]?) hacc_pref
        have hpref_len : ([false, false] ++ g.aBits.take (k' + 1)).length = k' + 3 := by
          simp [List.length_take, g.ha]; omega
        have hlt : k' + 2 < k' + 1 + 2 := by omega
        rw [List.getElem?_take] at hq
        simp only [hlt, ↓reduceIte] at hq
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by rw [hpref_len]; omega)] at hq
        have hq' := Option.some.inj hq
        simpa [List.getElem_take] using hq'
      have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit g.aBits[k'] := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 1
          have hpos : (1 + ((k' + 1 : ℕ) : ℤ) + 1).toNat - 1 = k' + 2 := by
            rw [show (1 + ((k' + 1 : ℕ) : ℤ) + 1) = ((k' + 3 : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]; omega
          exact (list_getElem_congr_val hpos).trans ha_acc
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [show (1 + ((k' + 1 : ℕ) : ℤ) + 1) = ((k' + 3 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, hacc_len]; omega
      rw [hviewB, hviewS2] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let acc' := acc.set (k' + 2) (xor3 g.aBits[k'] g.bBits[k'] carry)
      have hinv' : bitValue g.aBits + bitValue g.bBits =
          (bitValue (g.aBits.take k') + bitValue (g.bBits.take k') +
            (maj3 g.aBits[k'] g.bBits[k'] carry).toNat) * 2 ^ (2 * n - k') +
            bitValue (acc'.drop (k' + 2)) := by
        have hdrop_len : (acc.drop 1).length = g.aBits.length + 1 := by simp [hacc_len, g.ha]
        have hdrop_pref : (acc.drop 1).take (k' + 1) = false :: g.aBits.take k' := by
          have htake_drop : (acc.drop 1).take (k' + 1) = (acc.take (k' + 2)).drop 1 := by
            rw [List.take_drop, show 1 + (k' + 1) = k' + 2 by omega]
          rw [htake_drop]
          have h23 : acc.take (k' + 2) = (acc.take (k' + 3)).take (k' + 2) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [h23, show acc.take (k' + 3) = [false, false] ++ g.aBits.take (k' + 1) by
            simpa [add_assoc] using hacc_pref]
          simp [List.take_take]
        have hinv_drop : bitValue g.aBits + bitValue g.bBits =
            (bitValue (g.aBits.take (k' + 1)) + bitValue (g.bBits.take (k' + 1)) + carry.toNat) *
              2 ^ (g.aBits.length - (k' + 1)) + bitValue ((acc.drop 1).drop (k' + 2)) := by
          rw [List.drop_drop, g.ha, show 1 + (k' + 2) = k' + 1 + 2 by omega]
          exact hinv
        have hfa := add_step_inv carry (by rw [g.hb, g.ha]) hdrop_len hak hdrop_pref hinv_drop
        have hlen_sub : g.aBits.length - k' = 2 * n - k' := by rw [g.ha]
        rw [hlen_sub] at hfa
        have hdrop_set : bitValue (((acc.drop 1).set (k' + 1) (xor3 g.aBits[k'] g.bBits[k'] carry)).drop (k' + 1)) =
            bitValue (acc'.drop (k' + 2)) := by
          have hk1 : k' + 1 < (acc.drop 1).length := by simp [hacc_len]; omega
          have hk2 : k' + 2 < acc.length := by omega
          rw [bitValue_drop_set hk1, show acc' = acc.set (k' + 2) (xor3 g.aBits[k'] g.bBits[k'] carry) by rfl,
            bitValue_drop_set hk2, List.drop_drop, show 1 + (k' + 1 + 1) = k' + 2 + 1 by omega]
        simpa [hdrop_set] using hfa
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k', acc', by omega, by simp [acc', hacc_len],
        ?_, hinv', ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.left, by simp [upd2W, upd1W, stepMove, hviewB]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwP]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · change (acc.set (k' + 2) _).take (k' + 2) = [false, false] ++ g.aBits.take k'
        rw [list_set_take]
        have h23 : acc.take (k' + 2) = (acc.take (k' + 3)).take (k' + 2) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h23, show acc.take (k' + 3) = [false, false] ++ g.aBits.take (k' + 1) by
          simpa [add_assoc] using hacc_pref]
        simp [List.take_take]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwB]
      · have hset := tapeAt_apply_set hS2 (by omega) (by simp [hacc_len]; omega)
          (.bit (xor3 g.aBits[k'] g.bBits[k'] carry)) .left
        have htoNat : (1 + ((k' + 1 : ℕ) : ℤ) + 1).toNat = k' + 3 := by
          rw [show (1 + ((k' + 1 : ℕ) : ℤ) + 1) = ((k' + 3 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
        have hpos : (1 + ((k' + 1 : ℕ) : ℤ) + 1) + TM.Move.shift TM.Move.left = 1 + ↑k' + 1 := by
          simp [TM.Move.shift]; ring
        have hlist : (.mark :: acc.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).set (k' + 3)
            (.bit (xor3 g.aBits[k'] g.bBits[k'] carry)) =
            .mark :: acc'.map .bit := by
          simp only [acc', List.set_cons_succ, list_map_set]
        rw [htoNat, hpos, hlist] at hset
        simpa [upd2W, upd1W, writeLeft] using hset
    · have hk0 : k = 0 := by omega
      subst k
      have hwB0 : (cfg.tape (.inr .wB)).pos = 0 := by simpa using hwB
      have hview : (cfg.tape (.inr .wB)).view 0 = .mark := by
        rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore hwB0)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let sumB := acc.set 1 carry
      have hsumB_len : sumB.length = 2 * n + 2 := by simp [sumB, hacc_len]
      have hsumB_head : sumB.head? = some false := by
        have ha0 : acc[0]'(by omega) = false := by
          have hq := congrArg (fun l : List Bool => l[0]?) hacc_pref
          have hlt : 0 < 0 + 2 := by decide
          rw [List.getElem?_take] at hq
          simp only [hlt, ↓reduceIte] at hq
          rw [List.getElem?_eq_getElem (by omega)] at hq
          exact Option.some.inj hq
        cases acc with
        | nil => simp at hacc_len
        | cons b bs =>
          simp only [List.getElem_cons_zero] at ha0
          simp [sumB, ha0]
      have hsumB_val : bitValue sumB = bitValue g.aBits + bitValue g.bBits := by
        have ha0 : acc[0]'(by omega) = false := by
          have hq := congrArg (fun l : List Bool => l[0]?) hacc_pref
          have hlt : 0 < 0 + 2 := by decide
          rw [List.getElem?_take] at hq
          simp only [hlt, ↓reduceIte] at hq
          rw [List.getElem?_eq_getElem (by omega)] at hq
          exact Option.some.inj hq
        have hdrop1 : sumB.drop 1 = carry :: acc.drop 2 := by
          have h1 : 1 < acc.length := by omega
          simpa [sumB] using bitValue_drop_set h1 carry
        have hsplit : sumB = [acc[0]'(by omega)] ++ sumB.drop 1 := by
          cases acc with
          | nil => simp at hacc_len
          | cons b bs => simp [sumB]
        rw [hsplit, ha0, hdrop1, bitValue_append, bitValue_cons, bitValue_cons, bitValue_nil]
        simp only [Bool.toNat_false, Nat.add_zero, Nat.zero_mul, Nat.zero_add,
          List.length_drop, hacc_len, show 2 * n + 2 - 2 = 2 * n by omega]
        simpa using hinv.symm
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, 0, sumB, Nat.zero_le _, hsumB_len, hsumB_head, hsumB_val, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
      · have hset := tapeAt_apply_set hS2 (by omega) (by simp [hacc_len]) (.bit carry) .stay
        have htoNat : (1 + (0 : ℕ) + 1 : ℤ).toNat = 2 := by decide
        have hpos : (1 + (0 : ℕ) + 1 : ℤ) + TM.Move.shift TM.Move.stay = 2 + (0 : ℕ) := by
          simp [TM.Move.shift]
        have hlist : (.mark :: acc.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).set 2 (.bit carry) =
            .mark :: sumB.map .bit := by
          simp only [sumB, List.set_cons_succ, list_map_set]
        rw [htoNat, hpos, hlist] at hset
        simpa [upd1W, writeStay] using hset
  · -- .n3_seek2P
    rcases hv with ⟨g, hCore, hOut, hBanks, hS, hwI, hwT, k, sumB, hk, hsum_len, hsum_head, hsum_val, hwP, hS2⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < 2 * n
    · have hpk : k < g.pBits.length := by rw [g.hp]; exact hk_lt
      have hview : (cfg.tape (.inr .wP)).view 0 = .bit g.pBits[k] := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP)]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 2; rw [show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [g.hp, show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, k + 1, sumB, hk_lt, hsum_len, hsum_head, hsum_val, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]; ring
      · have hS2' := tapeAt_apply_move hS2 .right
        have hpos : (2 + (k : ℤ)) + TM.Move.shift TM.Move.right = 2 + ((k + 1 : ℕ) : ℤ) := by
          simp [TM.Move.shift]; ring
        rw [hpos] at hS2'
        simpa [upd2W, upd1W, stepMove, hview] using hS2'
    · have hkeq : k = 2 * n := by omega
      subst k
      have hview : (cfg.tape (.inr .wP)).view 0 = .blank := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP)]
        split_ifs with h0 h1
        · exfalso; omega
        · exfalso; have h1' := h1.2
          rw [g.hp, show (1 + (2 * n : ℕ) : ℤ) = ((1 + 2 * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h1'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have hinv0 : bitValue sumB + 2 * bitValue g.pBits =
          (bitValue (sumB.take (2 * n + 1)) + bitValue (g.pBits.take (2 * n)) + (false : Bool).toNat) *
            2 ^ (2 * n + 1 - 2 * n) + bitValue (sumB.drop (2 * n + 1)) := by
        have hsplit : sumB = sumB.take (2 * n + 1) ++ sumB.drop (2 * n + 1) :=
          (List.take_append_drop _ sumB).symm
        have hdrop_len : (sumB.drop (2 * n + 1)).length = 1 := by simp [hsum_len]
        have htakeP : g.pBits.take (2 * n) = g.pBits := List.take_of_length_le (by rw [g.hp])
        conv_lhs => rw [hsplit, bitValue_append, hdrop_len]
        rw [htakeP, show 2 * n + 1 - 2 * n = 1 by omega]
        simp only [Bool.toNat_false, Nat.add_zero, pow_one]
        ring
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, 2 * n, sumB, sumB, le_refl _, hsum_len, hsum_head, hsum_val,
        hsum_len, rfl, hinv0, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.left, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]
      · have hS2' := tapeAt_apply_move hS2 .left
        have hpos : (2 + (2 * n : ℕ) : ℤ) + TM.Move.shift TM.Move.left = 1 + (2 * n : ℕ) := by
          simp [TM.Move.shift]; ring
        rw [hpos] at hS2'
        simpa [upd2W, upd1W, stepMove, hview] using hS2'
  · -- .n3_add2P carry
    rcases hv with ⟨g, hCore, hOut, hBanks, hS, hwI, hwT,
      k, sumB, acc, hk, hsum_len, hsum_head, hsum_val, hacc_len, hacc_pref, hinv, hwP, hS2⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_pos : 0 < k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk'_lt : k' < 2 * n := by omega
      have hpk : k' < g.pBits.length := by rw [g.hp]; exact hk'_lt
      have hsk : k' + 1 < sumB.length := by omega
      have hviewP : (cfg.tape (.inr .wP)).view 0 = .bit g.pBits[k'] := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP)]
        split_ifs with h0 h1
        · exfalso; omega
        · exact congrArg MulAlpha.bit (list_getElem_congr_val (by rw [Int.toNat_natCast]; omega))
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [g.hp, Int.toNat_natCast]; omega
      have hs_acc : acc[k' + 1]'(by omega) = sumB[k' + 1] := by
        have hq := congrArg (fun l : List Bool => l[k' + 1]?) hacc_pref
        have hlt : k' + 1 < k' + 1 + 1 := by omega
        rw [List.getElem?_take, List.getElem?_take] at hq
        simp only [hlt, ↓reduceIte] at hq
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hsk] at hq
        exact Option.some.inj hq
      have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit sumB[k' + 1] := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 1
          have hpos : (1 + ((k' + 1 : ℕ) : ℤ)).toNat - 1 = k' + 1 := by
            rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]; omega
          exact (list_getElem_congr_val hpos).trans hs_acc
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, hacc_len]; omega
      rw [hviewP, hviewS2] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let acc' := acc.set (k' + 1) (xor3 sumB[k' + 1] g.pBits[k'] carry)
      have hinv' : bitValue sumB + 2 * bitValue g.pBits =
          (bitValue (sumB.take (k' + 1)) + bitValue (g.pBits.take k') +
            (maj3 sumB[k' + 1] g.pBits[k'] carry).toNat) * 2 ^ (2 * n + 1 - k') +
            bitValue (acc'.drop (k' + 1)) := by
        have hk1_acc : k' + 1 < acc.length := by omega
        rw [bitValue_drop_set hk1_acc, bitValue_cons]
        have hlen_drop : (acc.drop (k' + 1 + 1)).length = 2 * n + 1 - (k' + 1) := by
          simp [List.length_drop, hacc_len]
        have hlen_drop2 : (acc.drop (k' + 2)).length = 2 * n + 1 - (k' + 1) := by
          simpa [add_assoc] using hlen_drop
        rw [hlen_drop2]
        rw [show k' + 1 + 1 = k' + 2 by omega] at hinv ⊢
        rw [bitValue_take_succ hsk, bitValue_take_succ hpk] at hinv
        have hpow : 2 ^ (2 * n + 1 - k') = 2 * 2 ^ (2 * n + 1 - (k' + 1)) := by
          rw [← pow_succ', show 2 * n + 1 - (k' + 1) + 1 = 2 * n + 1 - k' by omega]
        have hfa := full_adder_nat sumB[k' + 1] g.pBits[k'] carry
        rw [hpow]
        calc bitValue sumB + 2 * bitValue g.pBits
            = (2 * bitValue (sumB.take (k' + 1)) + sumB[k' + 1].toNat +
                (2 * bitValue (g.pBits.take k') + g.pBits[k'].toNat) + carry.toNat) *
                2 ^ (2 * n + 1 - (k' + 1)) + bitValue (acc.drop (k' + 2)) := hinv
          _ = (2 * (bitValue (sumB.take (k' + 1)) + bitValue (g.pBits.take k')) +
                (sumB[k' + 1].toNat + g.pBits[k'].toNat + carry.toNat)) *
                2 ^ (2 * n + 1 - (k' + 1)) + bitValue (acc.drop (k' + 2)) := by ring
          _ = (2 * (bitValue (sumB.take (k' + 1)) + bitValue (g.pBits.take k')) +
                ((xor3 sumB[k' + 1] g.pBits[k'] carry).toNat +
                  2 * (maj3 sumB[k' + 1] g.pBits[k'] carry).toNat)) *
                2 ^ (2 * n + 1 - (k' + 1)) + bitValue (acc.drop (k' + 2)) := by rw [hfa]
          _ = (bitValue (sumB.take (k' + 1)) + bitValue (g.pBits.take k') +
                (maj3 sumB[k' + 1] g.pBits[k'] carry).toNat) *
                (2 * 2 ^ (2 * n + 1 - (k' + 1))) +
                ((xor3 sumB[k' + 1] g.pBits[k'] carry).toNat *
                  2 ^ (2 * n + 1 - (k' + 1)) + bitValue (acc.drop (k' + 2))) := by ring
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, k', sumB, acc', by omega, hsum_len, hsum_head, hsum_val,
        by simp [acc', hacc_len], ?_, hinv', ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.left, by simp [upd2W, upd1W, stepMove, hviewP]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · change (acc.set (k' + 1) _).take (k' + 1) = sumB.take (k' + 1)
        rw [list_set_take]
        have h12 : acc.take (k' + 1) = (acc.take (k' + 2)).take (k' + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h12, show k' + 2 = k' + 1 + 1 by omega, hacc_pref, List.take_take,
          Nat.min_eq_left (by omega)]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]
      · have hset := tapeAt_apply_set hS2 (by omega) (by simp [hacc_len]; omega)
          (.bit (xor3 sumB[k' + 1] g.pBits[k'] carry)) .left
        have htoNat : (1 + ((k' + 1 : ℕ) : ℤ)).toNat = k' + 2 := by
          rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
        have hpos : (1 + ((k' + 1 : ℕ) : ℤ)) + TM.Move.shift TM.Move.left = 1 + ↑k' := by
          simp [TM.Move.shift]; ring
        have hlist : (.mark :: acc.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).set (k' + 2)
            (.bit (xor3 sumB[k' + 1] g.pBits[k'] carry)) =
            .mark :: acc'.map .bit := by
          simp only [acc', List.set_cons_succ, list_map_set]
        rw [htoNat, hpos, hlist] at hset
        simpa [upd2W, upd1W, writeLeft] using hset
    · have hk0 : k = 0 := by omega
      subst k
      have hwP0 : (cfg.tape (.inr .wP)).pos = 0 := by simpa using hwP
      have hview : (cfg.tape (.inr .wP)).view 0 = .mark := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP0)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let sumAB := acc.set 0 carry
      have hsumAB_len : sumAB.length = 2 * n + 2 := by simp [sumAB, hacc_len]
      have hsumAB_val : bitValue sumAB = bitValue g.aBits + 2 * bitValue g.pBits + bitValue g.bBits := by
        have hsum0 : sumB[0]'(by omega) = false := by
          cases sumB with
          | nil => simp at hsum_len
          | cons b bs => simpa using hsum_head
        have htake1 : sumB.take 1 = [false] := by
          cases sumB with
          | nil => simp at hsum_len
          | cons b bs => simp at hsum0; simp [hsum0]
        rw [htake1] at hinv
        have hset0 : sumAB = carry :: acc.drop 1 := by
          cases acc with
          | nil => simp at hacc_len
          | cons b bs => simp [sumAB]
        rw [hset0, bitValue_cons, List.length_drop, hacc_len]
        simp only [bitValue_cons, bitValue_nil, List.length_nil, pow_zero, Nat.mul_one,
          Bool.toNat_false, Nat.add_zero, List.take_zero, Nat.zero_add, Nat.sub_zero,
          show 2 * n + 2 - 1 = 2 * n + 1 by omega] at hinv ⊢
        omega
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, by decide, ?_, sumAB, hsumAB_len, hsumAB_val, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd2W, upd1W, writeRight] using tapeAt_apply_append hS .mark
      · have hset := tapeAt_apply_set hS2 (by omega) (by simp [hacc_len]) (.bit carry) .stay
        have htoNat : (1 + (0 : ℕ) : ℤ).toNat = 1 := by decide
        have hpos : (1 + (0 : ℕ) : ℤ) + TM.Move.shift TM.Move.stay = 1 := by
          simp [TM.Move.shift]
        have hlist : (.mark :: acc.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).set 1 (.bit carry) =
            .mark :: sumAB.map .bit := by
          simp only [sumAB, List.set_cons_succ, list_map_set]
        rw [htoNat, hpos, hlist] at hset
        simpa [upd2W, upd1W, writeStay] using hset

lemma validCfg_step_n3_part2 (M_SQ : SquareDecider) {n : ℕ} (x y : Word n)
    (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (hq : (∃ r, q = .n3_writeScratchZeros r) ∨ q = .n3_copySumAB ∨ q = .n3_erase2 ∨
      (∃ r, q = .n3_gap r) ∨ q = .n3_copyX2 ∨ q = .n3_seekY2 ∨ (∃ c, q = .n3_addY c) ∨
      q = .n3_copyXY ∨ q = .n3_padK ∨ (∃ r, q = .n3_tail r))
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inr q)
    (hv : ValidCtrlCfg M_SQ x y q cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hq with ⟨rem, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩ | rfl | rfl | ⟨carry, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩
  · -- .n3_writeScratchZeros rem
    rcases hv with ⟨g, hCore, hOut, hBanks, hwI, hwT, hrem, hS, sumAB, hsum_len, hsum_val, hS2⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, banksAtN3_with_pc hBanks,
        hwI, hwT, sumAB, 0, hsum_len, hsum_val, Nat.zero_le _, by simpa using hS2, ?_⟩
      simpa [h0] using hS
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, by omega, ?_, sumAB, hsum_len, hsum_val, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hs' : List.replicate (6 - (rem.val - 1)) false = List.replicate (6 - rem.val) false ++ [false] := by
          rw [show 6 - (rem.val - 1) = (6 - rem.val) + 1 by omega, List.replicate_succ']
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp only [List.length_replicate]; omega) hS
          (by simp only [List.length_replicate]; omega)
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
  · -- .n3_copySumAB
    rcases hv with ⟨g, hCore, hOut, hBanks, hwI, hwT, sumAB, k, hsum_len, hsum_val, hk, hS2, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < 2 * n + 2
    · have hsk : k < sumAB.length := by rw [hsum_len]; exact hk_lt
      have hview : (cfg.tape (.inr .wScratch2)).view 0 = .bit sumAB[k] := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 2; rw [show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [hsum_len, show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, sumAB, k + 1, hsum_len, hsum_val, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hS2' := tapeAt_apply_move hS2 .right
        have hpos : (1 + (k : ℤ)) + TM.Move.shift TM.Move.right = 1 + ((k + 1 : ℕ) : ℤ) := by
          simp [TM.Move.shift]; ring
        rw [hpos] at hS2'
        simpa [upd2W, upd1W, stepMove, hview] using hS2'
      · have hs' : List.replicate 6 false ++ sumAB.take (k + 1) =
            (List.replicate 6 false ++ sumAB.take k) ++ [sumAB[k]] := by
          rw [List.append_assoc, List.take_add_one, List.getElem?_eq_getElem hsk, Option.toList_some]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [hsum_len]; omega) hS (by simp [hsum_len]; omega)
    · have hkeq : k = 2 * n + 2 := by omega
      subst k
      have hview : (cfg.tape (.inr .wScratch2)).view 0 = .blank := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; omega
        · exfalso; have h1' := h1.2
          rw [hsum_len, show (1 + (2 * n + 2 : ℕ) : ℤ) = ((1 + (2 * n + 2) : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast] at h1'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have htake : sumAB.take (2 * n + 2) = sumAB := List.take_of_length_le (by rw [hsum_len])
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, sumAB, sumAB, hsum_len, hsum_val, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self, htake] using hS
      · have hS2' := tapeAt_apply_move hS2 .left
        have hpos : (1 + ((2 * n + 2 : ℕ) : ℤ)) + TM.Move.shift TM.Move.left = sumAB.length := by
          simp [TM.Move.shift, hsum_len]
        rw [hpos] at hS2'
        simpa [upd1W, stepMove, hview] using hS2'
  · -- .n3_erase2
    rcases hv with ⟨g, hCore, hOut, hBanks, hwI, hwT, sumAB, s2Tail, hsum_len, hsum_val, hS, hS2⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    induction s2Tail using List.reverseRecOn with
    | nil =>
      have hview : (cfg.tape (.inr .wScratch2)).view 0 = .mark := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · rfl
        · exfalso; simp at h0
        · exfalso; simp at h0
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, by decide, ?_, sumAB, hsum_len, hsum_val, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hS2' := tapeAt_apply_move hS2 .right
        simpa [upd1W, stepMove, hview, TM.Move.shift] using hS2'
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
    | append_singleton pref b _ =>
      have hview : (cfg.tape (.inr .wScratch2)).view 0 = .bit b := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; simp at h0; omega
        · congr 1
          have hlen_p : (pref ++ [b]).length = pref.length + 1 := by simp
          exact (list_getElem_congr_val (j := pref.length) (by rw [hlen_p]; simp)
            (hj := by rw [hlen_p]; omega)).trans (by simp)
        · exfalso; apply h1; refine ⟨by simp, ?_⟩; simp
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, sumAB, pref, hsum_len, hsum_val, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · have hS2' : TapeAt .blank ((.mark :: pref.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))) ++ [.bit b])
            (.mark :: pref.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length
            (cfg.tape (.inr .wScratch2)) := by
          simpa [List.length_append] using hS2
        have he := tapeAt_apply_erase_last hS2'
        have hpos : ((MulAlpha.mark :: pref.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length : ℤ) - 1 =
            pref.length := by
          simp
        rw [hpos] at he
        simpa [upd1W, writeLeft] using he
  · -- .n3_gap rem
    rcases hv with ⟨g, hCore, hOut, hBanks, hwI, hwT, hrem, hS2, sumAB, hsum_len, hsum_val, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, sumAB, hsum_len, hsum_val, ?_, 0, Nat.zero_le _, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · have hlist : [false, false] = List.replicate (2 - rem.val) false := by
          rw [show 2 - rem.val = 2 by omega]; rfl
        rw [hlist]
        simpa [upd1W, stayAll, tape_apply_stay_self, h0] using hS
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · simpa [upd1W, writeRight] using tapeAt_apply_append hS2 (.bit false)
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, by omega, ?_, sumAB, hsum_len, hsum_val, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · have hs' : List.replicate 6 false ++ sumAB ++ List.replicate (2 - (rem.val - 1)) false =
            (List.replicate 6 false ++ sumAB ++ List.replicate (2 - rem.val) false) ++ [false] := by
          have hrep : List.replicate (2 - (rem.val - 1)) false =
              List.replicate (2 - rem.val) false ++ [false] := by
            rw [show 2 - (rem.val - 1) = (2 - rem.val) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [hsum_len]; omega) hS (by simp [hsum_len]; omega)
  · -- .n3_copyX2
    rcases hv with ⟨g, hCore, hOut, hBanks, hwT, sumAB, hsum_len, hsum_val, hS, k, hk, hwI, hS2⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < n
    · have hview : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k, hk_lt⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, sumAB, hsum_len, hsum_val, ?_, k + 1, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]
      · have hs' : false :: (List.ofFn x).take (k + 1) =
            (false :: (List.ofFn x).take k) ++ [x ⟨k, hk_lt⟩] := by
          rw [List.cons_append, List.take_add_one,
            List.getElem?_eq_getElem (by simp [List.length_ofFn]; exact hk_lt),
            Option.toList_some, List.getElem_ofFn]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [List.length_ofFn]; omega) hS2 (by simp [List.length_ofFn]; omega)
    · have hkeq : k = n := by omega
      subst k
      have hview : (cfg.tape (.inr .inp)).view 0 = .sep := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have htake : (List.ofFn x).take n = List.ofFn x := List.take_of_length_le (by simp [List.length_ofFn])
      refine ⟨g, ?_, ?_, ?_, ?_, sumAB, hsum_len, hsum_val, ?_, ?_, 0, Nat.zero_le _, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd1W, stayAll, tape_apply_stay_self, htake, add_comm] using hS2
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]
  · -- .n3_seekY2
    rcases hv with ⟨g, hCore, hOut, hBanks, hwT, sumAB, hsum_len, hsum_val, hS, hS2, k, hk, hwI⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < n
    · have hview : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k, hk_lt⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · congr 1; congr 1; apply Fin.ext; dsimp only
          rw [show (n : ℤ) + 1 + (k : ℕ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          omega
        · exfalso; apply h2; refine ⟨by omega, ?_⟩
          rw [show (n + 1 + k : ℤ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, sumAB, hsum_len, hsum_val, ?_, ?_, k + 1, hk_lt, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
    · have hkeq : k = n := by omega
      subst k
      have hview : (cfg.tape (.inr .inp)).view 0 = .blank := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · exfalso
          have h2' := h2.2
          rw [show (n + 1 + n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast] at h2'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have htakeX : (List.ofFn x).take n = List.ofFn x := List.take_of_length_le (by simp [List.length_ofFn])
      have htakeY : (List.ofFn y).take n = List.ofFn y := List.take_of_length_le (by simp [List.length_ofFn])
      have hdrop0 : (false :: List.ofFn x).drop (n + 1) = [] :=
        List.drop_eq_nil_of_le (by simp [List.length_ofFn])
      refine ⟨g, ?_, ?_, ?_, ?_, sumAB, hsum_len, hsum_val, ?_,
        n, false :: List.ofFn x, le_refl _, by simp [List.length_ofFn], ?_, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · rw [List.take_of_length_le (by simp [List.length_ofFn]), htakeX]
      · simp [htakeX, htakeY, hdrop0]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · have hS2' := tapeAt_apply_move hS2 .left
        have hpos : (n + 2 : ℤ) + TM.Move.shift TM.Move.left = 1 + (n : ℤ) := by
          simp [TM.Move.shift]; ring
        rw [hpos] at hS2'
        simpa [upd2W, upd1W, stepMove, hview] using hS2'
  · -- .n3_addY carry
    rcases hv with ⟨g, hCore, hOut, hBanks, hwT, sumAB, hsum_len, hsum_val, hS,
      k, acc, hk, hacc_len, hacc_pref, hinv, hwI, hS2⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_pos : 0 < k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk'_lt : k' < n := by omega
      have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k', hk'_lt⟩) := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
        split_ifs with h1 hsep h2
        · exfalso; omega
        · exfalso; omega
        · congr 1; congr 1; apply Fin.ext; dsimp only
          rw [show (n : ℤ) + (k' + 1 : ℕ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          omega
        · exfalso; apply h2; refine ⟨by omega, ?_⟩
          rw [show (n : ℤ) + (k' + 1 : ℕ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          omega
      have hx_acc : acc[k' + 1]'(by omega) = x ⟨k', hk'_lt⟩ := by
        have hq := congrArg (fun l : List Bool => l[k' + 1]?) hacc_pref
        have hpref_len : (false :: (List.ofFn x).take (k' + 1)).length = k' + 2 := by
          simp [List.length_take, List.length_ofFn]; omega
        have hlt : k' + 1 < k' + 1 + 1 := by omega
        rw [List.getElem?_take] at hq
        simp only [hlt, ↓reduceIte] at hq
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by rw [hpref_len]; omega)] at hq
        have hq' := Option.some.inj hq
        simpa [List.getElem_take, List.getElem_ofFn] using hq'
      have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit (x ⟨k', hk'_lt⟩) := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 1
          have hpos : (1 + ((k' + 1 : ℕ) : ℤ)).toNat - 1 = k' + 1 := by
            rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
            omega
          exact (list_getElem_congr_val hpos).trans hx_acc
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, hacc_len]; omega
      rw [hviewI, hviewS2] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let acc' := acc.set (k' + 1) (xor3 (x ⟨k', hk'_lt⟩) (y ⟨k', hk'_lt⟩) carry)
      have hinv' : bitValue (List.ofFn x) + bitValue (List.ofFn y) =
          (bitValue ((List.ofFn x).take k') + bitValue ((List.ofFn y).take k') +
            (maj3 (x ⟨k', hk'_lt⟩) (y ⟨k', hk'_lt⟩) carry).toNat) * 2 ^ (n - k') +
            bitValue (acc'.drop (k' + 1)) := by
        have hfa := add_step_inv carry (x := List.ofFn x) (y := List.ofFn y) (acc := acc)
          (k := k') (by simp [List.length_ofFn]) (by simp [List.length_ofFn, hacc_len])
          (by simp [List.length_ofFn]; exact hk'_lt)
          (by
            have h12 : acc.take (k' + 1) = (acc.take (k' + 2)).take (k' + 1) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [h12, show k' + 2 = k' + 1 + 1 by omega, hacc_pref, List.take_succ_cons,
              List.take_take, Nat.min_eq_left (by omega)])
          (by simpa [List.length_ofFn] using hinv)
        simpa [List.length_ofFn, List.getElem_ofFn] using hfa
      refine ⟨g, ?_, ?_, ?_, ?_, sumAB, hsum_len, hsum_val, ?_,
        k', acc', by omega, by simp [acc', hacc_len], ?_, hinv', ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · change (acc.set (k' + 1) _).take (k' + 1) = false :: (List.ofFn x).take k'
        rw [list_set_take]
        have h12 : acc.take (k' + 1) = (acc.take (k' + 2)).take (k' + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h12, show k' + 2 = k' + 1 + 1 by omega, hacc_pref, List.take_succ_cons,
          List.take_take, Nat.min_eq_left (by omega)]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · have hset := tapeAt_apply_set hS2 (by omega) (by simp [hacc_len]; omega)
          (.bit (xor3 (x ⟨k', hk'_lt⟩) (y ⟨k', hk'_lt⟩) carry)) .left
        have htoNat : (1 + ((k' + 1 : ℕ) : ℤ)).toNat = k' + 2 := by
          rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        have hpos : (1 + ((k' + 1 : ℕ) : ℤ)) + TM.Move.shift TM.Move.left = 1 + ↑k' := by
          simp [TM.Move.shift]; ring
        have hlist : (.mark :: acc.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).set (k' + 2)
            (.bit (xor3 (x ⟨k', hk'_lt⟩) (y ⟨k', hk'_lt⟩) carry)) =
            .mark :: acc'.map .bit := by
          simp only [acc', List.set_cons_succ, list_map_set]
        rw [htoNat, hpos, hlist] at hset
        simpa [upd2W, upd1W, writeLeft] using hset
    · have hk0 : k = 0 := by omega
      subst k
      have hwIn : (cfg.tape (.inr .inp)).pos = n := by simpa using hwI
      have hview : (cfg.tape (.inr .inp)).view 0 = .sep := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwIn)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let sumXY := acc.set 0 carry
      have hsumXY_len : sumXY.length = n + 1 := by simp [sumXY, hacc_len]
      have hsumXY_val : bitValue sumXY = bitValue (List.ofFn x) + bitValue (List.ofFn y) := by
        have hset0 : sumXY = carry :: acc.drop 1 := by
          cases acc with
          | nil => simp at hacc_len
          | cons b bs => simp [sumXY]
        rw [hset0, bitValue_cons, List.length_drop, hacc_len, Nat.add_sub_cancel]
        simpa using hinv.symm
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, sumAB, sumXY, 0, hsum_len, hsumXY_len, hsum_val, hsumXY_val,
        Nat.zero_le _, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwIn]; ring
      · have hset := tapeAt_apply_set hS2 (by omega) (by simp [hacc_len]) (.bit carry) .stay
        have htoNat : (1 + (0 : ℕ) : ℤ).toNat = 1 := by decide
        have hpos : (1 + (0 : ℕ) : ℤ) + TM.Move.shift TM.Move.stay = 1 + (0 : ℕ) := by
          simp [TM.Move.shift]
        have hlist : (.mark :: acc.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).set 1 (.bit carry) =
            .mark :: sumXY.map .bit := by
          simp only [sumXY, List.set_cons_succ, list_map_set]
        rw [htoNat, hpos, hlist] at hset
        simpa [upd2W, upd1W, writeStay] using hset
      · simpa [upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
  · -- .n3_copyXY
    rcases hv with ⟨g, hCore, hOut, hBanks, hwT, hwI, sumAB, sumXY, k,
      hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, hk, hS2, hS⟩
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_lt : k < n + 1
    · have hxk : k < sumXY.length := by rw [hsumXY_len]; exact hk_lt
      have hview : (cfg.tape (.inr .wScratch2)).view 0 = .bit sumXY[k] := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; omega
        · congr 2; rw [show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [hsumXY_len, show (1 + k : ℤ) = ((1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, sumAB, sumXY, k + 1,
        hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, hk_lt, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwI]
      · have hS2' := tapeAt_apply_move hS2 .right
        have hpos : (1 + (k : ℤ)) + TM.Move.shift TM.Move.right = 1 + ((k + 1 : ℕ) : ℤ) := by
          simp [TM.Move.shift]; ring
        rw [hpos] at hS2'
        simpa [upd2W, upd1W, stepMove, hview] using hS2'
      · have hs' : List.replicate 6 false ++ sumAB ++ [false, false] ++ sumXY.take (k + 1) =
            (List.replicate 6 false ++ sumAB ++ [false, false] ++ sumXY.take k) ++ [sumXY[k]] := by
          rw [List.append_assoc, List.take_add_one, List.getElem?_eq_getElem hxk, Option.toList_some]
          simp only [List.append_assoc]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [hsumAB_len, hsumXY_len]; omega) hS (by simp [hsumAB_len, hsumXY_len]; omega)
    · have hkeq : k = n + 1 := by omega
      subst k
      have hview : (cfg.tape (.inr .wScratch2)).view 0 = .blank := by
        rw [tapeAt_map_bit_view hS2]
        split_ifs with h0 h1
        · exfalso; omega
        · exfalso; have h1' := h1.2
          rw [hsumXY_len, show (1 + (n + 1 : ℕ) : ℤ) = ((1 + (n + 1) : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast] at h1'
          omega
        · rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      have htake : sumXY.take (n + 1) = sumXY := List.take_of_length_le (by rw [hsumXY_len])
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, banksAtN3_with_pc hBanks,
        hwT, by rw [hS2.1]; push_cast; ring,
        sumAB, sumXY, n, hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, le_refl _, hwI, ?_⟩
      simpa [htake] using hS
  · -- .n3_padK
    rcases hv with ⟨g, hCore, hOut, hBanks, hwT, hwS2, sumAB, sumXY, k,
      hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, hk, hwI, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_pos : 0 < k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hview : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k', by omega⟩) := by
        have hwI' : (cfg.tape (.inr .inp)).pos = (k' : ℤ) := by rw [hwI]; push_cast; ring
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI')]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, sumAB, sumXY, k',
        hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, by omega, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
          ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
      · simpa [OutDone, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd2W, upd1W, stayAll])
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd2W, upd1W, stayAll, tape_apply_stay_self, hwS2]
      · dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
      · have hs' : List.replicate 6 false ++ sumAB ++ [false, false] ++ sumXY ++
            List.replicate (n - k') false =
            (List.replicate 6 false ++ sumAB ++ [false, false] ++ sumXY ++
              List.replicate (n - (k' + 1)) false) ++ [false] := by
          have hrep : List.replicate (n - k') false = List.replicate (n - (k' + 1)) false ++ [false] := by
            rw [show n - k' = (n - (k' + 1)) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd2W, upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [hsumAB_len, hsumXY_len]; omega) hS (by simp [hsumAB_len, hsumXY_len]; omega)
    · have hk0 : k = 0 := by omega
      subst k
      have hwIm1 : (cfg.tape (.inr .inp)).pos = -1 := by rw [hwI]; simp
      have hview : (cfg.tape (.inr .inp)).view 0 = .blank := by
        rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwIm1)]; split_ifs <;> first | (exfalso; omega) | rfl
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, by decide, sumAB, sumXY,
        hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, ?_⟩
      · exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hview]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwIm1]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwS2]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
  · -- .n3_tail rem
    rcases hv with ⟨g, hCore, hOut, hBanks, hwT, hwI, hwS2, hrem,
      sumAB, sumXY, hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, hS⟩
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases h0 : rem.val = 0
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have hbits := bitsN3_val x y g hsumAB_len hsumXY_len hsumAB_val hsumXY_val
      have hs' : bitsN3 n sumAB sumXY = (List.replicate 6 false ++ sumAB ++ [false, false] ++
          sumXY ++ List.replicate (n + (4 - rem.val)) false) ++ [true] := by
        rw [show n + (4 - rem.val) = n + 4 by omega]
        simp [bitsN3, List.append_assoc]
      refine ⟨g, ?_, ?_, 2, bitsN3 n sumAB sumXY, by simpa using hbits.2, hbits.1, ?_, ?_,
        ?_, rfl, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · simp [bitsN3, List.append_assoc]
      · exact banksAtPad_step_work hBanks.1 (fun p => by simp [upd1W, stayAll])
      · refine ⟨?_, ?_, fun hne => absurd rfl hne⟩
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
        · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwS2]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [hsumAB_len, hsumXY_len, h0]; omega) hS
          (by simp [hsumAB_len, hsumXY_len, hbits.2]; omega)
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hBanks.2
    · simp only [h0, ↓reduceDIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, by omega, sumAB, sumXY,
        hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtN3_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwS2]
      · have hs' : List.replicate 6 false ++ sumAB ++ [false, false] ++ sumXY ++
            List.replicate (n + (4 - (rem.val - 1))) false =
            (List.replicate 6 false ++ sumAB ++ [false, false] ++ sumXY ++
              List.replicate (n + (4 - rem.val)) false) ++ [false] := by
          have hrep : List.replicate (n + (4 - (rem.val - 1))) false =
              List.replicate (n + (4 - rem.val)) false ++ [false] := by
            rw [show n + (4 - (rem.val - 1)) = (n + (4 - rem.val)) + 1 by omega, List.replicate_succ']
          rw [hrep]; simp only [List.append_assoc]
        simpa [upd1W, writeRight] using tapeAt_mark_bits_append_rfl hs'
          (by simp [hsumAB_len, hsumXY_len]; omega) hS
          (by simp [hsumAB_len, hsumXY_len]; omega)

lemma padFactor_is_sq (f : PadFactor) : ∃ k₀, 0 < k₀ ∧ f.val = k₀ ^ 2 := by
  cases f
  · exact ⟨2, by decide, by simp [PadFactor.val]⟩
  · exact ⟨3, by decide, by simp [PadFactor.val]⟩
  · exact ⟨5, by decide, by simp [PadFactor.val]⟩

lemma nVal_pos {n : ℕ} (x y : Word n) (g : GuessData n) (i : Fin 3) : 1 ≤ NVal x y g i := by
  fin_cases i <;> simp [NVal]

lemma sq_run_agree_lt (M : SquareDecider) {c₁ c₂ : ℕ → M.Choice}
    (init : TM.Config M.Alphabet M.State M.Tapes) (t : ℕ)
    (hagree : ∀ k < t, c₁ k = c₂ k) :
    M.run c₁ init t = M.run c₂ init t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [SquareDecider.run]
    rw [ih (fun k hk => hagree k (Nat.lt_succ_of_lt hk)), hagree t (Nat.lt_succ_self t)]

lemma validCfg_step_mulPad (M_SQ : SquareDecider) (_hRec : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (choice : MulChoice M_SQ.Choice) (q : CtrlState)
    (hq : (∃ i, q = .chooseK0 i) ∨ (∃ i b0, q = .chooseK1 i b0) ∨
      (∃ i f c, q = .mulCarry i f c) ∨ (∃ i, q = .stripZeros i) ∨
      (∃ i, q = .rewindTarget i) ∨ (∃ i, q = .rewindTarget1 i) ∨
      (∃ i, q = .copyToSQ i) ∨ (∃ i, q = .padZeros i) ∨
      (∃ i, q = .padZerosOdd i) ∨ (∃ i, q = .padZerosEven i) ∨ (∃ i, q = .cleanupSQ i))
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inr q)
    (hv : ValidCtrlCfg M_SQ x y q cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hq with ⟨j, rfl⟩ | ⟨j, b0, rfl⟩ | ⟨j, f, c, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ |
    ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- .chooseK0 j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, hwT, hS, hSQ⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    dsimp only [Option.map] at hadv; injection hadv with hcfg'
    rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
    exact ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, i, sOrig, hs_len, hs_val, hs_take6,
      banksAtPad_with_pc hBanks, hAux, rfl, hwT, hS, hSQ⟩
  · -- .chooseK1 j b0
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, hwT, hS, hSQ⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
    let f := if !b0 then PadFactor.f4 else if !choice.1 then PadFactor.f9 else PadFactor.f25
    refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_, ?_, sOrig,
      sOrig.length, le_refl _, rfl, rfl, ?_, ?_⟩
    · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
    · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
    · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
    · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
        (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
    · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
    · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
    · simp [List.take_of_length_le, list_drop_length_le]
    · have hS' := tapeAt_apply_move hS .left
      have hpos : (1 + (sOrig.length : ℤ)) + TM.Move.shift TM.Move.left = sOrig.length := by
        simp [TM.Move.shift]
      rw [hpos] at hS'
      simpa [upd1W, stepMove] using hS'
  · -- .mulCarry j f c
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, hwT, hSQ, sCurr, k, hk, hcurr_len, hcurr_pref, hinv, hS⟩
    subst j
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hk_pos : 0 < k
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk'_lt : k' < sOrig.length := by omega
      have hk'_curr : k' < sCurr.length := by omega
      have hsc_eq : sCurr[k'] = sOrig[k'] := by
        have hq := congrArg (fun l : List Bool => l[k']?) hcurr_pref
        have hlt : k' < k' + 1 := by omega
        rw [List.getElem?_take, List.getElem?_take] at hq
        simp only [hlt, ↓reduceIte] at hq
        rw [List.getElem?_eq_getElem hk'_curr, List.getElem?_eq_getElem hk'_lt] at hq
        exact Option.some.inj hq
      have hview : (cfg.tape (.inr .wScratch)).view 0 = .bit sOrig[k'] := by
        rw [tapeAt_map_bit_view hS]
        split_ifs with h0 h1
        · exfalso; omega
        · exact congrArg MulAlpha.bit ((list_getElem_congr_val (by rw [Int.toNat_natCast]; omega)).trans hsc_eq)
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [hcurr_len, Int.toNat_natCast]; omega
      rw [hview] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let v := f.val * sOrig[k'].toNat + c.val
      let bitOut := (v % 2 == 1)
      let sCurr' := sCurr.set k' bitOut
      have hc' : v / 2 < 25 := by
        cases f <;> cases hb : sOrig[k'] <;> simp [PadFactor.val, v, hb] <;> omega
      have hpref' : sCurr.take k' = sOrig.take k' := by
        have h := congrArg (List.take k') hcurr_pref
        simpa [List.take_take, Nat.min_eq_left (Nat.le_succ k')] using h
      have hinv' := mulCarry_step_inv hk'_lt hcurr_len hpref' hinv
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_, ?_,
        sCurr', k', by omega, by simp [sCurr', hcurr_len], ?_, hinv', ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
          (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
      · rw [show sCurr' = sCurr.set k' bitOut by rfl, list_set_take]
        exact hpref'
      · have hset := tapeAt_apply_set hS (by omega) (by simp [hcurr_len]; omega) (.bit bitOut) .left
        have htoNat : ((k' + 1 : ℕ) : ℤ).toNat = k' + 1 := Int.toNat_natCast _
        have hpos : ((k' + 1 : ℕ) : ℤ) + TM.Move.shift TM.Move.left = k' := by
          simp [TM.Move.shift]
        have hlist : (.mark :: sCurr.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).set (k' + 1)
            (.bit bitOut) = .mark :: sCurr'.map .bit := by
          simp only [sCurr', List.set_cons_succ, list_map_set]
        rw [htoNat, hpos, hlist] at hset
        simpa [upd1W, writeLeft] using hset
    · have hk0 : k = 0 := by omega
      subst k
      have hS0 : TapeAt .blank (.mark :: sCurr.map .bit) 0 (cfg.tape (.inr .wScratch)) := hS
      have hview : (cfg.tape (.inr .wScratch)).view 0 = .mark :=
        tapeAt_view_zero_of_lt hS0 (le_refl _) (by simp)
      rw [hview] at hadv
      have hlen_ge6 : 6 ≤ sOrig.length := by split_ifs at hs_len <;> omega
      have hsOrig_lt : f.val * bitValue sOrig < 2 ^ sOrig.length := by
        have hsplit : sOrig = sOrig.take 6 ++ sOrig.drop 6 := (List.take_append_drop 6 sOrig).symm
        have hdrop_lt : bitValue (sOrig.drop 6) < 2 ^ (sOrig.length - 6) := by
          simpa [List.length_drop] using bitValue_lt_two_pow (sOrig.drop 6)
        have hval_lt : bitValue sOrig < 2 ^ (sOrig.length - 6) := by
          conv_lhs => rw [hsplit, hs_take6, bitValue_append, bitValue_replicate_false, zero_mul, zero_add]
          exact hdrop_lt
        have hf_le : f.val ≤ 25 := by cases f <;> simp [PadFactor.val]
        have hpow : 2 ^ sOrig.length = 64 * 2 ^ (sOrig.length - 6) := by
          rw [show 64 = 2 ^ 6 by decide, ← pow_add, show 6 + (sOrig.length - 6) = sOrig.length by omega]
        nlinarith [Nat.one_le_pow (sOrig.length - 6) 2 (by norm_num)]
      have hc0 : c.val = 0 := by
        simp only [List.take_zero, bitValue_nil, Nat.mul_zero, Nat.zero_add, Nat.sub_zero,
          List.drop_zero] at hinv
        by_contra hc_ne
        have hc1 : 1 ≤ c.val := by omega
        have hge : 2 ^ sOrig.length ≤ c.val * 2 ^ sOrig.length + bitValue sCurr := by
          nlinarith [Nat.one_le_pow sOrig.length 2 (by norm_num)]
        omega
      simp only [hc0, ↓reduceIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      obtain ⟨k₀, hk₀, hfk₀⟩ := padFactor_is_sq f
      have hcurr_val : bitValue sCurr = k₀ ^ 2 * NVal x y g i := by
        simp only [List.take_zero, bitValue_nil, Nat.mul_zero, Nat.zero_add, hc0,
          Nat.add_zero, Nat.zero_mul, List.drop_zero, hs_val, hfk₀] at hinv
        exact hinv.symm
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_, ?_,
        sCurr, k₀, 1, hk₀, hcurr_len, hcurr_val, le_refl _, by omega, by simp, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
          (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
      · have hS' := tapeAt_apply_move hS0 .right
        simpa [upd1W, stepMove, hview, TM.Move.shift] using hS'
  · -- .stripZeros j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, hwT, hSQ, sMul, k₀, m_pos, hk₀, hsm_len, hsm_val, hm_lo, hm_hi, hall_false, hS⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    have hm_le : m_pos ≤ sMul.length := by
      by_contra hgt
      have hmeq : m_pos - 1 = sMul.length := by omega
      rw [hmeq, List.take_of_length_le (le_refl _)] at hall_false
      have hzero : bitValue sMul = 0 := bitValue_eq_zero_of_all_not hall_false
      have hN1 := nVal_pos x y g i
      have hk0_sq : 1 ≤ k₀ ^ 2 := Nat.one_le_pow 2 k₀ hk₀
      nlinarith
    have hmk : m_pos - 1 < sMul.length := by omega
    have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .bit sMul[m_pos - 1] := by
      rw [tapeAt_map_bit_view hS]
      split_ifs with h0 h1
      · exfalso; omega
      · exact congrArg MulAlpha.bit (list_getElem_congr_val (by rw [Int.toNat_natCast]))
      · exfalso; apply h1; refine ⟨by omega, ?_⟩
        rw [Int.toNat_natCast]; exact hmk
    rw [hviewS] at hadv
    cases hb : sMul[m_pos - 1]
    · simp only [hb] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      have hall' : (sMul.take m_pos).all (!·) = true := by
        rw [show m_pos = (m_pos - 1) + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem hmk, Option.toList_some, List.all_append]
        simp [hall_false, hb]
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_, ?_,
        sMul, k₀, m_pos + 1, hk₀, hsm_len, hsm_val, by omega, by omega, by simpa using hall', ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
          (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
      · have hS' := tapeAt_apply_move hS .right
        have hpos : (m_pos : ℤ) + TM.Move.shift TM.Move.right = ((m_pos + 1 : ℕ) : ℤ) := by
          simp [TM.Move.shift]
        rw [hpos] at hS'
        simpa [upd1W, stepMove, hviewS, hb] using hS'
    · simp only [hb] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_,
        sMul, k₀, m_pos, 10 * n + g.d, hk₀, hsm_len, hsm_val, hm_lo, hm_le,
        by rw [List.getElem?_eq_getElem hmk, hb], hall_false, by omega, by omega, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.left, by simp [upd1W, stepMove]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
          (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]; ring
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
  · -- .rewindTarget j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, hSQ, sMul, k₀, m_pos, t_pos, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
      ht_lo, ht_hi, hwT, hS⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hneg : t_pos < 0
    · have htm1 : t_pos = -1 := by omega
      have hwTm1 : (cfg.tape (.inr .wTarget)).pos = -1 := by rw [hwT, htm1]
      have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .blank :=
        tapeAt_view_zero_of_neg (postCore_wTarget_tapeAt hCore hwTm1) (by omega)
      rw [hviewT] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_,
        sMul, k₀, m_pos, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.right, by simp [upd1W, stepMove, hviewT]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
          (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwTm1]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
    · have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
        have ht_lt : t_pos.toNat < (List.replicate (1 + 10 * n + g.d) (MulAlpha.mark : MulAlpha M_SQ.Alphabet)).length := by
          simp; omega
        have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega) ht_lt
        simpa [List.getElem_replicate] using hv0
      rw [hviewT] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_,
        sMul, k₀, m_pos, t_pos - 1, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        by omega, by omega, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.left, by simp [upd1W, stepMove, hviewT]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
          (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]; ring
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
  · -- .rewindTarget1 j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, hSQ, sMul, k₀, m_pos, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false, hwT, hS⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
    refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl,
      sMul, k₀, m_pos, 0, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
      Nat.zero_le _, Nat.zero_le _, ?_, ?_, ?_⟩
    · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.right, by simp [upd1W, stepMove]⟩
    · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
    · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
    · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
        (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
    · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]
    · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
    · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
  · -- .copyToSQ j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, sMul, k₀, m_start, idx, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
      hidx_w, hidx_t, hwT, hS, hSQ⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hidx_lt : idx < (sMul.drop (m_start - 1)).length
    · have hsk_lt : m_start - 1 + idx < sMul.length := by
        simp only [List.length_drop] at hidx_lt; omega
      have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .bit sMul[m_start - 1 + idx] := by
        rw [tapeAt_map_bit_view hS]
        split_ifs with h0 h1
        · exfalso; omega
        · exact congrArg MulAlpha.bit (list_getElem_congr_val (by
            rw [show (m_start + idx : ℤ) = ((m_start + idx : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]; omega))
        · exfalso; apply h1; refine ⟨by omega, ?_⟩
          rw [show (m_start + idx : ℤ) = ((m_start + idx : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]; omega
      by_cases ht_lt : idx < 10 * n + g.d
      · have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
          have ht_len : (1 + (idx : ℤ)).toNat <
              (List.replicate (1 + 10 * n + g.d) (MulAlpha.mark : MulAlpha M_SQ.Alphabet)).length := by
            rw [show (1 + (idx : ℤ)) = ((1 + idx : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
            simp; omega
          have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega) ht_len
          simpa [List.getElem_replicate] using hv0
        rw [hviewS, hviewT] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl,
          sMul, k₀, m_start, idx + 1, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
          hidx_lt, ht_lt, ?_, ?_, ?_⟩
        · exact postCore_preserve hCore
            ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.right, by simp [Function.update, upd2W, stepMove, hviewT]⟩
        · simpa [OutDone, Function.update, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
        · refine ⟨fun j' hj' => ?_, fun j' hj' => ?_, fun t ht => ?_⟩
          · have hnej : j' ≠ i := ne_of_lt hj'
            simpa [Function.update, hnej, upd2W, upd1W, stayAll, tape_apply_stay_self] using hBanks.1 j' hj'
          · intro t
            have hnej : j' ≠ i := ne_of_gt hj'
            simpa [Function.update, hnej, upd2W, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.1 j' hj' t
          · simpa [Function.update, ht, upd2W, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.2 t ht
        · exact padAux_step hAux (by simp [Function.update, upd2W, upd1W, stayAll])
            (by simp [Function.update, upd2W, upd1W, stayAll])
            (by simp [Function.update, upd2W, upd1W, stayAll])
            (by simp [Function.update, upd2W, upd1W, stayAll])
            (by simp [Function.update, upd2W, upd1W, stayAll])
        · dsimp only; simp [Function.update, upd2W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]
          ring
        · have hS' := tapeAt_apply_move hS .right
          have hpos : (m_start + (idx : ℤ)) + TM.Move.shift TM.Move.right =
              (m_start : ℤ) + ((idx + 1 : ℕ) : ℤ) := by
            simp [TM.Move.shift]; ring
          rw [hpos] at hS'
          simpa [Function.update, upd2W, upd1W, stepMove, hviewS] using hS'
        · have hSQ_len : (((sMul.drop (m_start - 1)).take idx).map
              (fun b => MulAlpha.sq (M_SQ.bit b))).length = idx := by
            simp [List.length_take]; omega
          have hSQ' : TapeAt .blank
              (((sMul.drop (m_start - 1)).take idx).map (fun b => MulAlpha.sq (M_SQ.bit b)))
              (((sMul.drop (m_start - 1)).take idx).map
                (fun b => MulAlpha.sq (M_SQ.bit b))).length
              (cfg.tape (.inl (i, M_SQ.input))) := by
            rwa [hSQ_len]
          have hap := tapeAt_apply_append hSQ' (.sq (M_SQ.bit sMul[m_start - 1 + idx]))
          have htake : ((sMul.drop (m_start - 1)).take (idx + 1)).map
              (fun b => MulAlpha.sq (M_SQ.bit b)) =
              ((sMul.drop (m_start - 1)).take idx).map (fun b => MulAlpha.sq (M_SQ.bit b)) ++
                [.sq (M_SQ.bit sMul[m_start - 1 + idx])] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt, Option.toList_some,
              List.map_append, List.map_singleton, List.getElem_drop]
          have hpos : ((((sMul.drop (m_start - 1)).take idx).map
              (fun b => MulAlpha.sq (M_SQ.bit b))).length : ℤ) + 1 = ((idx + 1 : ℕ) : ℤ) := by
            rw [hSQ_len]; push_cast; ring
          rw [← htake, hpos] at hap
          simpa [Function.update, upd2W, upd1W, writeRight] using hap
      · have ht_eq : idx = 10 * n + g.d := by omega
        have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .blank := by
          have hwT_ge : (1 + (idx : ℤ)) ≥ (List.replicate (1 + 10 * n + g.d)
              (MulAlpha.mark : MulAlpha M_SQ.Alphabet)).length := by
            simp; omega
          exact tapeAt_view_zero_of_ge (postCore_wTarget_tapeAt hCore hwT) hwT_ge
        rw [hviewS, hviewT] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        simp only [ValidCfg, ValidCtrlCfg]
    · have hidx_eq : idx = (sMul.drop (m_start - 1)).length := by omega
      have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .blank := by
        have hs_ge : (((MulAlpha.mark : MulAlpha M_SQ.Alphabet) :: sMul.map MulAlpha.bit).length : ℤ) ≤
            m_start + idx := by
          simp only [List.length_cons, List.length_map]
          simp only [List.length_drop] at hidx_eq; omega
        exact tapeAt_view_zero_of_ge hS hs_ge
      rw [hviewS] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'
      rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
      have htake : (sMul.drop (m_start - 1)).take idx = sMul.drop (m_start - 1) :=
        List.take_of_length_le (by omega)
      refine ⟨g, postCore_with_pc hCore, outDone_with_pc hOut, i, sOrig, hs_len, hs_val, hs_take6,
        banksAtPad_with_pc hBanks, hAux, rfl, sMul, k₀, m_start, 0,
        hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        by simp only [List.length_drop] at hidx_eq; omega,
        by simpa [hidx_eq] using hwT, ?_, ?_⟩
      · simpa [show m_start + (idx : ℤ) = 1 + (sMul.length : ℤ) by
          simp only [List.length_drop] at hidx_eq; omega] using hS
      · rw [htake, hidx_eq] at hSQ; simpa using hSQ
  · -- .padZeros j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
      hlen_le, hwT, hS, hSQ⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases hfull : (sMul.drop (m_start - 1)).length + 2 * m_pad = 10 * n + g.d
    · have hwT_end : (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d := by
        rw [hwT]; zify at hfull; linarith
      have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .blank :=
        tapeAt_view_zero_of_ge (postCore_wTarget_tapeAt hCore hwT_end) (by simp)
      rw [hviewT] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let w := sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad) false
      have hw_len : w.length = 10 * n + g.d := by
        simp only [w, List.length_append, List.length_replicate]; exact hfull
      have hw_head : w.head? = some true := by
        have hne : sMul.drop (m_start - 1) ≠ [] := by
          intro hem; have : (sMul.drop (m_start - 1)).length = 0 := by simp [hem]
          simp [List.length_drop] at this; omega
        have hdrop_head : (sMul.drop (m_start - 1)).head? = some true := by
          rw [List.head?_drop, hsm_get]
        cases hdrop : sMul.drop (m_start - 1) with
        | nil => exact absurd hdrop hne
        | cons b bs =>
          simp only [hdrop, List.head?_cons, Option.some.injEq] at hdrop_head
          simp [w, hdrop, hdrop_head]
      have hdrop_val : bitValue (sMul.drop (m_start - 1)) = bitValue sMul := by
        have hsplit : sMul = sMul.take (m_start - 1) ++ sMul.drop (m_start - 1) :=
          (List.take_append_drop _ sMul).symm
        have hpref_zero : bitValue (sMul.take (m_start - 1)) = 0 :=
          bitValue_eq_zero_of_all_not hall_false
        conv_rhs => rw [hsplit, bitValue_append, hpref_zero, zero_mul, zero_add]
      have hw_val : bitValue w = k₀ ^ 2 * 2 ^ (2 * m_pad) * NVal x y g i := by
        simp only [w, bitValue_append, List.length_replicate, bitValue_replicate_false, Nat.add_zero,
          hdrop_val, hsm_val]
        ring
      have hS' := tapeAt_apply_move hS .left
      have hposS : (1 + (sMul.length : ℤ)) + TM.Move.shift TM.Move.left = sOrig.length := by
        simp [TM.Move.shift, hsm_len]
      rw [hposS] at hS'
      have hSQ' := tapeAt_apply_move hSQ .left
      have hposSQ : ((sMul.drop (m_start - 1)).length + 2 * m_pad : ℤ) + TM.Move.shift TM.Move.left =
          (w.length : ℤ) - 1 := by
        zify at hfull; simp only [TM.Move.shift, hw_len, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
      rw [hposSQ] at hSQ'
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_,
        k₀, m_pad, w, hk₀, hw_len, hw_head, hw_val, ⟨sMul, by omega, ?_⟩,
        ⟨(w.length : ℤ) - 1, ?_, le_refl _, ?_⟩⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
      · simpa [OutDone, Function.update, upd1W, stayAll, tape_apply_stay_self] using hOut
      · refine ⟨fun j' hj' => ?_, fun j' hj' => ?_, fun t ht => ?_⟩
        · have hnej : j' ≠ i := ne_of_lt hj'
          simpa [Function.update, hnej, upd1W, stayAll, tape_apply_stay_self] using hBanks.1 j' hj'
        · intro t
          have hnej : j' ≠ i := ne_of_gt hj'
          simpa [Function.update, hnej, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.1 j' hj' t
        · simpa [Function.update, ht, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.2 t ht
      · exact padAux_step hAux (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
      · dsimp only; simp [Function.update, upd1W, stayAll, tape_apply_stay_self, hwT_end]
      · simpa [Function.update, upd1W, stepMove, hsm_len] using hS'
      · have hw_ge1 : 1 ≤ w.length := by
          have : 1 ≤ (sMul.drop (m_start - 1)).length := by simp [List.length_drop]; omega
          simp [w]; omega
        omega
      · have hSQ'' : TapeAt .blank (w.map (fun b => MulAlpha.sq (M_SQ.bit b))) ((w.length : ℤ) - 1)
            ((cfg.tape (.inl (i, M_SQ.input))).apply
              ((cfg.tape (.inl (i, M_SQ.input))).view 0, .left)) := hSQ'
        simpa [Function.update, upd1W, stepMove] using hSQ''
    · have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
        have ht_len : (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad).toNat <
            (List.replicate (1 + 10 * n + g.d) (MulAlpha.mark : MulAlpha M_SQ.Alphabet)).length := by
          rw [show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad) =
              ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
          simp; simp only [List.length_drop] at hfull hlen_le ⊢; omega
        have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega) ht_len
        simpa [List.getElem_replicate] using hv0
      rw [hviewT] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl,
        sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        by omega, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.right, by simp [upd1W, stepMove, hviewT]⟩
      · simpa [OutDone, upd1W, stayAll, tape_apply_stay_self] using hOut
      · exact banksAtPad_step_work hBanks (fun p => by simp [upd1W, stayAll])
      · exact padAux_step hAux (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
          (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll]) (by simp [upd1W, stayAll])
      · dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [upd1W, stayAll, tape_apply_stay_self] using hSQ
  · -- .padZerosOdd j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
      hlen_le, hwT, hS, hSQ⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    by_cases ht_lt : (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 < 10 * n + g.d
    · have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
        have ht_len : (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad + 1).toNat <
            (List.replicate (1 + 10 * n + g.d) (MulAlpha.mark : MulAlpha M_SQ.Alphabet)).length := by
          rw [show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad + 1) =
              ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
          simp; simp only [List.length_drop] at ht_lt ⊢; omega
        have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega) ht_len
        simpa [List.getElem_replicate] using hv0
      rw [hviewT] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl,
        sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        by omega, ?_, ?_, ?_⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.right, by simp [Function.update, upd1W, stepMove, hviewT]⟩
      · simpa [OutDone, Function.update, upd1W, stayAll, tape_apply_stay_self] using hOut
      · refine ⟨fun j' hj' => ?_, fun j' hj' => ?_, fun t ht => ?_⟩
        · have hnej : j' ≠ i := ne_of_lt hj'
          simpa [Function.update, hnej, upd1W, stayAll, tape_apply_stay_self] using hBanks.1 j' hj'
        · intro t
          have hnej : j' ≠ i := ne_of_gt hj'
          simpa [Function.update, hnej, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.1 j' hj' t
        · simpa [Function.update, ht, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.2 t ht
      · exact padAux_step hAux (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
      · dsimp only; simp [Function.update, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]; ring
      · simpa [Function.update, upd1W, stayAll, tape_apply_stay_self] using hS
      · have hSQ_len : ((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b))).length =
            (sMul.drop (m_start - 1)).length + 2 * m_pad := by simp
        have hSQ' : TapeAt .blank
            ((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad) false).map
              (fun b => MulAlpha.sq (M_SQ.bit b)))
            ((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad) false).map
              (fun b => MulAlpha.sq (M_SQ.bit b))).length
            (cfg.tape (.inl (i, M_SQ.input))) := by
          rwa [hSQ_len]
        have hap := tapeAt_apply_append hSQ' (.sq (M_SQ.bit false))
        have hrep : (sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad + 1) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b)) =
            (sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad) false).map
              (fun b => MulAlpha.sq (M_SQ.bit b)) ++ [.sq (M_SQ.bit false)] := by
          rw [List.replicate_succ', ← List.append_assoc, List.map_append, List.map_singleton]
        have hpos : (((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b))).length : ℤ) + 1 =
            ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad + 1 := by
          rw [hSQ_len]; push_cast; ring
        rw [← hrep, hpos] at hap
        simpa [Function.update, upd1W, writeRight] using hap
    · have hfull : (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 = 10 * n + g.d := by omega
      have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .blank := by
        have hwT_ge : ((List.replicate (1 + 10 * n + g.d)
            (MulAlpha.mark : MulAlpha M_SQ.Alphabet)).length : ℤ) ≤
            1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad + 1 := by
          simp; simp only [List.length_drop] at hfull ⊢; omega
        exact tapeAt_view_zero_of_ge (postCore_wTarget_tapeAt hCore hwT) hwT_ge
      rw [hviewT] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      simp only [ValidCfg, ValidCtrlCfg]
  · -- .padZerosEven j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
      hlen_le, hwT, hS, hSQ⟩
    subst j
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
    refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl,
      sMul, k₀, m_start, m_pad + 1, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
      by omega, ?_, ?_, ?_⟩
    · exact postCore_preserve hCore
        ⟨.stay, by simp [updSQIn]⟩ ⟨.stay, by simp [updSQIn]⟩
        ⟨.stay, by simp [updSQIn]⟩ ⟨.stay, by simp [updSQIn]⟩ ⟨.stay, by simp [updSQIn]⟩
    · simpa [OutDone, updSQIn, stayAll, tape_apply_stay_self] using hOut
    · refine ⟨fun j' hj' => ?_, fun j' hj' => ?_, fun t ht => ?_⟩
      · have hnej : j' ≠ i := ne_of_lt hj'
        simpa [updSQIn, Function.update, hnej, stayAll, tape_apply_stay_self] using hBanks.1 j' hj'
      · intro t
        have hnej : j' ≠ i := ne_of_gt hj'
        simpa [updSQIn, Function.update, hnej, stayAll, tape_apply_stay_self] using hBanks.2.1 j' hj' t
      · simpa [updSQIn, Function.update, ht, stayAll, tape_apply_stay_self] using hBanks.2.2 t ht
    · exact padAux_step hAux (by simp [updSQIn, stayAll]) (by simp [updSQIn, stayAll])
        (by simp [updSQIn, stayAll]) (by simp [updSQIn, stayAll]) (by simp [updSQIn, stayAll])
    · dsimp only; simp [updSQIn, stayAll, tape_apply_stay_self, hwT]; ring
    · simpa [updSQIn, stayAll, tape_apply_stay_self] using hS
    · have hSQ_len : ((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad + 1) false).map
          (fun b => MulAlpha.sq (M_SQ.bit b))).length =
          (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 := by simp; ring
      have hSQ' : TapeAt .blank
          ((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad + 1) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b)))
          ((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad + 1) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b))).length
          (cfg.tape (.inl (i, M_SQ.input))) := by
        rwa [hSQ_len]
      have hap := tapeAt_apply_append hSQ' (.sq (M_SQ.bit false))
      have hrep : (sMul.drop (m_start - 1) ++ List.replicate (2 * (m_pad + 1)) false).map
          (fun b => MulAlpha.sq (M_SQ.bit b)) =
          (sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad + 1) false).map
            (fun b => MulAlpha.sq (M_SQ.bit b)) ++ [.sq (M_SQ.bit false)] := by
        rw [show 2 * (m_pad + 1) = (2 * m_pad + 1) + 1 by ring, List.replicate_succ',
          ← List.append_assoc, List.map_append, List.map_singleton]
      have hpos : (((sMul.drop (m_start - 1) ++ List.replicate (2 * m_pad + 1) false).map
          (fun b => MulAlpha.sq (M_SQ.bit b))).length : ℤ) + 1 =
          ((sMul.drop (m_start - 1)).length : ℤ) + 2 * (m_pad + 1) := by
        rw [hSQ_len]; push_cast; ring
      rw [← hrep, hpos] at hap
      simpa [updSQIn, writeRight] using hap
  · -- .cleanupSQ j
    rcases hv with ⟨g, hCore, hOut, i, sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
      hji, hwT, k₀, m_pad, w, hk₀, hw_len, hw_head, hw_val, ⟨sTail, hsTail_len, hS⟩,
      ⟨sqPos, hsq_lo, hsq_hi, hSQ⟩⟩
    subst j
    have hn := hCore.hn
    dsimp only [TM.advance] at hadv; rw [hpc] at hadv; dsimp only [mulRule, ctrlRule] at hadv
    have hSQ_blank : (cfg.tape (.inl (i, M_SQ.input))).view 0 = .blank ↔ sqPos = -1 := by
      by_cases hneg : sqPos < 0
      · have hsq_m1 : sqPos = -1 := by omega
        have hv0 := tapeAt_view_zero_of_neg hSQ hneg
        simp [hv0, hsq_m1]
      · have hlt : sqPos.toNat < (w.map (fun b => MulAlpha.sq (M_SQ.bit b))).length := by
          simp; omega
        have hv0 := tapeAt_view_zero_of_lt hSQ (by omega) hlt
        rw [hv0, List.getElem_map]
        constructor
        · intro h; cases h
        · intro hm1; omega
    have hS_mark : (cfg.tape (.inr .wScratch)).view 0 = .mark ↔ sTail = [] := by
      rw [tapeAt_map_bit_view hS]
      split_ifs with h0 h1
      · constructor
        · intro _; cases sTail; rfl; exfalso; simp at h0; omega
        · intro _; rfl
      · constructor
        · intro h; cases h
        · intro h; subst h; simp at h1
      · constructor
        · intro h; cases h
        · intro h; subst h; exfalso; exact h0 rfl
    by_cases hdone : (cfg.tape (.inl (i, M_SQ.input))).view 0 = .blank ∧
        (cfg.tape (.inr .wScratch)).view 0 = .mark
    · simp only [hdone, ↓reduceIte] at hadv
      have hsq_m1 : sqPos = -1 := hSQ_blank.mp hdone.1
      have hsTail_nil : sTail = [] := hS_mark.mp hdone.2
      subst hsTail_nil
      have hw_pos_val : 0 < bitValue w := by
        rw [hw_val]
        have hN1 := nVal_pos x y g i
        positivity
      have hSQ0 : TapeAt .blank (w.map (fun b => MulAlpha.sq (M_SQ.bit b))) 0
          ((cfg.tape (.inl (i, M_SQ.input))).apply
            (stepMove ((cfg.tape (.inl (i, M_SQ.input))).view 0) .right)) := by
        have hmove := tapeAt_apply_move hSQ .right
        have hpos : sqPos + TM.Move.shift TM.Move.right = 0 := by simp [TM.Move.shift, hsq_m1]
        rwa [hpos] at hmove
      have hdone_inp : (cfg.tape (.inl (i, M_SQ.input))).view 0 = .blank := hdone.1
      rw [hdone_inp] at hSQ0
      have mk_hBi : BankReady M_SQ (NVal x y g i) (10 * n + g.d) (fun t =>
          (cfg.tape (.inl (i, t))).apply
            (if t = M_SQ.input then stepMove .blank .right
             else ((cfg.tape (.inl (i, t))).view 0, .stay))) := by
        apply bankReady_eq_sq (nVal_pos x y g i) hw_pos_val ⟨k₀, m_pad, hk₀, hw_len, hw_val, hw_head⟩
        · simpa using hSQ0
        · intro t ht
          simpa [ht, tape_apply_stay_self] using hBanks.2.2 t ht
      fin_cases i
      · -- i = 0
        have hwI := hAux.1
        have hAux0 := hAux.2.2 (by decide)
        dsimp only at hadv hBanks hOut hCore hwT hwI hAux0 hS mk_hBi; dsimp only [Option.map] at hadv
        injection hadv with hcfg'; rw [← hcfg']
        have hBi : BankReady M_SQ (NVal x y g 0) (10 * n + g.d)
            (fun t => ((Function.update (Function.update (stayAll (fun j => (cfg.tape j).view 0))
              (.inl (0, M_SQ.input)) (stepMove .blank .right))
              (.inr .wScratch) (stepMove .mark .right)) (.inl (0, t)) |>
                fun op => (cfg.tape (.inl (0, t))).apply op)) := by
          have hbank_eq : (fun t => ((Function.update (Function.update
              (stayAll (fun j => (cfg.tape j).view 0)) (.inl (0, M_SQ.input)) (stepMove .blank .right))
              (.inr .wScratch) (stepMove .mark .right)) (.inl (0, t)) |>
                fun op => (cfg.tape (.inl (0, t))).apply op)) =
              (fun t => (cfg.tape (.inl (0, t))).apply
                (if t = M_SQ.input then stepMove .blank .right
                 else ((cfg.tape (.inl (0, t))).view 0, .stay))) := by
            funext t
            by_cases ht : t = M_SQ.input
            · subst ht; simp [Function.update]
            · have hne : (Sum.inl (0, t) : MulTapes M_SQ.Tapes) ≠ .inl (0, M_SQ.input) := by
                intro h; cases h; exact ht rfl
              simp [Function.update, hne, ht, stayAll]
          rw [hbank_eq]; exact mk_hBi
        refine ⟨g, ?_, ?_, hBi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact postCore_preserve hCore
            ⟨.stay, by simp [Function.update]⟩ ⟨.stay, by simp [Function.update]⟩
            ⟨.stay, by simp [Function.update]⟩ ⟨.stay, by simp [Function.update]⟩
            ⟨.stay, by simp [Function.update]⟩
        · simpa [OutDone, Function.update, stayAll, tape_apply_stay_self] using hOut
        · intro t
          have hne1 : (Sum.inl (1, t) : MulTapes M_SQ.Tapes) ≠ .inr .wScratch := by simp
          have hne2 : (Sum.inl (1, t) : MulTapes M_SQ.Tapes) ≠ .inl (0, M_SQ.input) := by simp
          simpa [Function.update, hne1, hne2, stayAll, tape_apply_stay_self] using hBanks.2.1 1 (by decide) t
        · intro t
          have hne1 : (Sum.inl (2, t) : MulTapes M_SQ.Tapes) ≠ .inr .wScratch := by simp
          have hne2 : (Sum.inl (2, t) : MulTapes M_SQ.Tapes) ≠ .inl (0, M_SQ.input) := by simp
          simpa [Function.update, hne1, hne2, stayAll, tape_apply_stay_self] using hBanks.2.1 2 (by decide) t
        · simpa [Function.update, stayAll, tape_apply_stay_self] using hAux0.2.2.2
        · have hS' := tapeAt_apply_move hS .right
          simpa [Function.update, stepMove, TM.Move.shift, hdone.2] using hS'
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux0.1]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux0.2.1]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux0.2.2.1]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hwT]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hwI]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hwI]
      · -- i = 1
        have hwI := hAux.1
        have hAux1 := hAux.2.2 (by decide)
        dsimp only at hadv hBanks hOut hCore hwT hwI hAux1 hS mk_hBi; dsimp only [Option.map] at hadv
        injection hadv with hcfg'; rw [← hcfg']
        have hBi : BankReady M_SQ (NVal x y g 1) (10 * n + g.d)
            (fun t => ((Function.update (Function.update (stayAll (fun j => (cfg.tape j).view 0))
              (.inl (1, M_SQ.input)) (stepMove .blank .right))
              (.inr .wScratch) (.blank, .stay)) (.inl (1, t)) |>
                fun op => (cfg.tape (.inl (1, t))).apply op)) := by
          have hbank_eq : (fun t => ((Function.update (Function.update
              (stayAll (fun j => (cfg.tape j).view 0)) (.inl (1, M_SQ.input)) (stepMove .blank .right))
              (.inr .wScratch) (.blank, .stay)) (.inl (1, t)) |>
                fun op => (cfg.tape (.inl (1, t))).apply op)) =
              (fun t => (cfg.tape (.inl (1, t))).apply
                (if t = M_SQ.input then stepMove .blank .right
                 else ((cfg.tape (.inl (1, t))).view 0, .stay))) := by
            funext t
            by_cases ht : t = M_SQ.input
            · subst ht; simp [Function.update]
            · have hne : (Sum.inl (1, t) : MulTapes M_SQ.Tapes) ≠ .inl (1, M_SQ.input) := by
                intro h; cases h; exact ht rfl
              simp [Function.update, hne, ht, stayAll]
          rw [hbank_eq]; exact mk_hBi
        have hS_blank : TapeAt .blank [] 0 ((cfg.tape (.inr .wScratch)).apply (.blank, .stay)) := by
          have _h1 : TapeAt .blank (([] : List (MulAlpha M_SQ.Alphabet)) ++ [.mark]) ([] : List _).length
              (cfg.tape (.inr .wScratch)) := hS
          refine ⟨by simp [TM.Tape.apply, TM.Move.shift, hS.1], ?_⟩
          unfold TM.whole; funext p
          rw [tape_apply_absolute, hS.1, hS.2]
          split_ifs with hp
          · subst hp; rfl
          · cases p with
            | ofNat m =>
              have hm0 : m ≠ 0 := fun hm => hp (by simp [hm])
              simp [TM.Tape.absolute, TM.Tape.loaded, hm0]
            | negSucc m => rfl
        refine ⟨g, ?_, ?_, ?_, hBi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact postCore_preserve hCore
            ⟨.stay, by simp [Function.update]⟩ ⟨.stay, by simp [Function.update]⟩
            ⟨.stay, by simp [Function.update]⟩ ⟨.stay, by simp [Function.update]⟩
            ⟨.stay, by simp [Function.update]⟩
        · simpa [OutDone, Function.update, stayAll, tape_apply_stay_self] using hOut
        · convert hBanks.1 0 (by decide) using 2 with t
          simp [Function.update, stayAll, tape_apply_stay_self]
        · intro t
          simpa [Function.update, stayAll, tape_apply_stay_self] using hBanks.2.1 2 (by decide) t
        · simpa [Function.update] using hS_blank
        · simpa [Function.update, stayAll, tape_apply_stay_self] using hAux1.2.2.2
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hwT]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hwI]; omega
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hwI]; omega
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux1.1]; omega
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux1.1]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux1.2.1]; omega
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux1.2.1]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux1.2.2.1]
        · dsimp only; simp [Function.update, stayAll, tape_apply_stay_self, hAux1.2.2.1]
      · -- i = 2
        dsimp only at hadv hBanks hOut hCore hwT hS mk_hBi; dsimp only [Option.map] at hadv
        injection hadv with hcfg'; rw [← hcfg']
        have hBi : BankReady M_SQ (NVal x y g 2) (10 * n + g.d)
            (fun t => ((Function.update (Function.update (stayAll (fun j => (cfg.tape j).view 0))
              (.inl (2, M_SQ.input)) (stepMove .blank .right))
              (.inr .wScratch) (.blank, .stay)) (.inl (2, t)) |>
                fun op => (cfg.tape (.inl (2, t))).apply op)) := by
          have hbank_eq : (fun t => ((Function.update (Function.update
              (stayAll (fun j => (cfg.tape j).view 0)) (.inl (2, M_SQ.input)) (stepMove .blank .right))
              (.inr .wScratch) (.blank, .stay)) (.inl (2, t)) |>
                fun op => (cfg.tape (.inl (2, t))).apply op)) =
              (fun t => (cfg.tape (.inl (2, t))).apply
                (if t = M_SQ.input then stepMove .blank .right
                 else ((cfg.tape (.inl (2, t))).view 0, .stay))) := by
            funext t
            by_cases ht : t = M_SQ.input
            · subst ht; simp [Function.update]
            · have hne : (Sum.inl (2, t) : MulTapes M_SQ.Tapes) ≠ .inl (2, M_SQ.input) := by
                intro h; cases h; exact ht rfl
              simp [Function.update, hne, ht, stayAll]
          rw [hbank_eq]; exact mk_hBi
        rcases hBanks.1 0 (by decide) with ⟨k0', m0', hk0', _, hmap0⟩
        refine ⟨g, hn, ?_, fun j hj => by omega, fun j hj => ?_,
          binPos (k0' ^ 2 * 2 ^ (2 * m0') * NVal x y g 0), ?_,
          fun _ => Classical.arbitrary M_SQ.Choice, 0, ?_⟩
        · simpa [OutDone, Function.update, stayAll, tape_apply_stay_self] using hOut
        · rcases j with ⟨jv, hjv⟩
          interval_cases jv
          · simp at hj
          · rcases hBanks.1 1 (by decide) with ⟨k1', m1', hk1', hw1', hmap1'⟩
            refine ⟨k1', m1', hk1', hw1', fun t => ?_⟩
            dsimp only; simp [Function.update, stayAll, tape_apply_stay_self]
            exact hmap1' t
          · exact hBi
        · intro hL
          rcases hL with ⟨_, s, hs⟩
          have hsq : IsSquare ((k0' * 2 ^ m0') ^ 2 * NVal x y g 0) :=
            ⟨s, by rw [← hs, bitValue_binPos]; ring⟩
          exact isSquare_of_mul_sq (c := k0' * 2 ^ m0') (by positivity) hsq
        · simp only [SquareDecider.run, SquareDecider.initial]
          exact congrArg (some ∘ TM.Config.mk M_SQ.start) (funext fun t => by
            simpa [SquareDecider.initial, Function.update, stayAll, tape_apply_stay_self] using (hmap0 t).symm)
    · simp only [hdone, ↓reduceIte] at hadv
      dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
      let opS : MulAlpha M_SQ.Alphabet × TM.Move :=
        if (cfg.tape (.inr .wScratch)).view 0 = .mark then
          ((cfg.tape (.inr .wScratch)).view 0, .stay) else (.blank, .left)
      let mSQ : TM.Move :=
        if (cfg.tape (.inl (i, M_SQ.input))).view 0 = .blank then .stay else .left
      have hsTail' : ∃ sTail' : List Bool, sTail'.length ≤ sOrig.length ∧
          TapeAt .blank (.mark :: sTail'.map .bit) sTail'.length (cfg'.tape (.inr .wScratch)) := by
        cases htail_eq : sTail using List.reverseRecOn with
        | nil =>
          have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .mark := hS_mark.mpr htail_eq
          refine ⟨[], by simp, ?_⟩
          rw [← hcfg']
          have heqS : TM.Tape.apply (.mark, .stay) (cfg.tape (.inr .wScratch)) =
              cfg.tape (.inr .wScratch) := by
            rw [← hviewS]; exact tape_apply_stay_self _
          simpa [Function.update, upd1W, hviewS, heqS, htail_eq] using hS
        | append_singleton pref b _ =>
          have hne_nil : sTail ≠ [] := by rw [htail_eq]; simp
          have hviewS : (cfg.tape (.inr .wScratch)).view 0 ≠ .mark := hS_mark.not.mpr hne_nil
          refine ⟨pref, by rw [htail_eq] at hsTail_len; simp at hsTail_len; omega, ?_⟩
          have hS_app : TapeAt .blank ((.mark :: pref.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))) ++ [.bit b])
              (.mark :: pref.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length
              (cfg.tape (.inr .wScratch)) := by
            simpa [htail_eq, List.length_append] using hS
          have he := tapeAt_apply_erase_last hS_app
          have hpos : ((MulAlpha.mark :: pref.map (MulAlpha.bit (A_SQ := M_SQ.Alphabet))).length : ℤ) - 1 =
              pref.length := by simp
          rw [hpos] at he
          rw [← hcfg']
          simpa [Function.update, upd1W, hviewS, writeLeft] using he
      have hSQ' : ∃ sqPos', -1 ≤ sqPos' ∧ sqPos' ≤ (w.length : ℤ) - 1 ∧
          TapeAt .blank (w.map (fun b => MulAlpha.sq (M_SQ.bit b)))
            sqPos' (cfg'.tape (.inl (i, M_SQ.input))) := by
        by_cases hsq_b : (cfg.tape (.inl (i, M_SQ.input))).view 0 = .blank
        · refine ⟨sqPos, hsq_lo, hsq_hi, ?_⟩
          rw [← hcfg']
          have heqSQ : TM.Tape.apply (.blank, .stay) (cfg.tape (.inl (i, M_SQ.input))) =
              cfg.tape (.inl (i, M_SQ.input)) := by
            rw [← hsq_b]; exact tape_apply_stay_self _
          simpa [Function.update, hsq_b, stepMove, heqSQ] using hSQ
        · have hne_m1 : sqPos ≠ -1 := hSQ_blank.not.mp hsq_b
          refine ⟨sqPos - 1, by omega, by omega, ?_⟩
          have hm := tapeAt_apply_move hSQ .left
          have hpos : sqPos + TM.Move.shift TM.Move.left = sqPos - 1 := by
            simp [TM.Move.shift]; ring
          rw [hpos] at hm
          rw [← hcfg']
          simpa [Function.update, hsq_b, stepMove] using hm
      refine ⟨g, ?_, ?_, i, sOrig, hs_len, hs_val, hs_take6, ?_, ?_, rfl, ?_,
        k₀, m_pad, w, hk₀, hw_len, hw_head, hw_val, by simpa [← hcfg'] using hsTail',
        by simpa [← hcfg'] using hSQ'⟩
      · exact postCore_preserve hCore
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩
      · simpa [OutDone, Function.update, upd1W, stayAll, tape_apply_stay_self] using hOut
      · refine ⟨fun j' hj' => ?_, fun j' hj' => ?_, fun t ht => ?_⟩
        · have hnej : j' ≠ i := ne_of_lt hj'
          simpa [Function.update, hnej, upd1W, stayAll, tape_apply_stay_self] using hBanks.1 j' hj'
        · intro t
          have hnej : j' ≠ i := ne_of_gt hj'
          simpa [Function.update, hnej, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.1 j' hj' t
        · simpa [Function.update, ht, upd1W, stayAll, tape_apply_stay_self] using hBanks.2.2 t ht
      · exact padAux_step hAux (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
          (by simp [Function.update, upd1W, stayAll])
      · dsimp only; simp [Function.update, upd1W, stayAll, tape_apply_stay_self, hwT]

lemma validCfg_step_simSQ (M_SQ : SquareDecider) (hRec : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (choice : MulChoice M_SQ.Choice) (i : Fin 3) (q_sq : M_SQ.State)
    {cfg cfg' : Config (M_mul M_SQ)} (hpc : cfg.pc = .inl (i, q_sq))
    (hv : ∃ g : GuessData n, 1 ≤ n ∧ OutDone M_SQ g cfg ∧ BanksAtSim M_SQ x y g i q_sq cfg)
    (hadv : TM.advance (mulRule M_SQ choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  classical
  rcases hv with ⟨g, hn, hOut, hprev, hnext, w_i, hSQ_impl, coins_sq, t_sq, hrun⟩
  dsimp only [TM.advance] at hadv
  rw [hpc] at hadv
  dsimp only [mulRule] at hadv
  set sqHeads : M_SQ.Tapes → M_SQ.Alphabet :=
    fun t => MulAlpha.decodeSQ M_SQ ((cfg.tape (.inl (i, t))).view 0)
  cases hrule : M_SQ.rule choice.2.2 q_sq sqHeads with
  | some p =>
    rcases p with ⟨q_sq', sqOps⟩
    simp only [hrule, Option.map] at hadv
    injection hadv with hcfg'
    rw [← hcfg']
    let coins_sq' := Function.update coins_sq t_sq choice.2.2
    have hrun' : M_SQ.run coins_sq' (M_SQ.initial w_i) (t_sq + 1) =
        some ⟨q_sq', fun t => tapeMap (MulAlpha.decodeSQ M_SQ)
          ((cfg.tape (.inl (i, t))).apply (if i = i then (.sq (sqOps t).1, (sqOps t).2) else
            ((cfg.tape (.inl (i, t))).view 0, .stay)))⟩ := by
      simp only [SquareDecider.run]
      have hpre := sq_run_agree_lt M_SQ (M_SQ.initial w_i) t_sq (c₁ := coins_sq') (c₂ := coins_sq)
        (fun k hk => by simp [coins_sq', ne_of_lt hk])
      rw [hpre, hrun]
      dsimp only [Option.bind, TM.advance, coins_sq']
      rw [Function.update_self]
      simp only [tapeMap_view_zero] at hrule ⊢
      have hsq_eq : (fun t => MulAlpha.decodeSQ M_SQ ((cfg.tape (.inl (i, t))).view 0)) = sqHeads := rfl
      rw [hsq_eq, hrule]
      dsimp only [Option.map]
      congr 1; congr 1; funext t
      rw [tapeMap_apply]
      rfl
    refine ⟨g, hn, by simpa [OutDone, tape_apply_stay_self] using hOut, hprev, fun j hj => ?_,
      w_i, hSQ_impl, coins_sq', t_sq + 1, hrun'⟩
    have hne : j ≠ i := ne_of_gt hj
    simpa [hne, tape_apply_stay_self] using hnext j hj
  | none =>
    simp only [hrule] at hadv
    split_ifs at hadv with hacc
    · have hhalt : TM.advance (M_SQ.rule ((Function.update coins_sq t_sq choice.2.2) t_sq))
          ⟨q_sq, fun t => tapeMap (MulAlpha.decodeSQ M_SQ) (cfg.tape (.inl (i, t)))⟩ = none := by
        simp only [Function.update_self, TM.advance, tapeMap_view_zero]
        exact Option.map_eq_none_iff.mpr hrule
      have hrun_upd : M_SQ.run (Function.update coins_sq t_sq choice.2.2) (M_SQ.initial w_i) t_sq =
          some ⟨q_sq, fun t => tapeMap (MulAlpha.decodeSQ M_SQ) (cfg.tape (.inl (i, t)))⟩ := by
        have hagree := sq_run_agree_lt M_SQ (M_SQ.initial w_i) t_sq
          (c₁ := Function.update coins_sq t_sq choice.2.2) (c₂ := coins_sq)
          (fun k hk => by simp [Function.update, ne_of_lt hk])
        exact hagree.trans hrun
      have hL : L_SQ w_i := hRec w_i ⟨t_sq, Function.update coins_sq t_sq choice.2.2, t_sq,
        ⟨q_sq, fun t => tapeMap (MulAlpha.decodeSQ M_SQ) (cfg.tape (.inl (i, t)))⟩,
        le_refl _, hrun_upd, hhalt, hacc⟩
      have hSQ_i : IsSquare (NVal x y g i) := hSQ_impl hL
      fin_cases i
      · -- i = 0
        dsimp only at hadv; dsimp only [Option.map] at hadv; injection hadv with hcfg'
        rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
        have hB1 : BankReady M_SQ (NVal x y g 1) (10 * n + g.d)
            (fun t => cfg.tape (.inl (1, t))) := hnext 1 (by decide)
        have hB2 : BankReady M_SQ (NVal x y g 2) (10 * n + g.d)
            (fun t => cfg.tape (.inl (2, t))) := hnext 2 (by decide)
        rcases hB1 with ⟨k1, m1, hk1, _, hmap1⟩
        refine ⟨g, hn, outDone_with_pc hOut, fun j hj => ?_, fun j hj => ?_,
          binPos (k1 ^ 2 * 2 ^ (2 * m1) * NVal x y g 1), ?_,
          fun _ => Classical.arbitrary M_SQ.Choice, 0, ?_⟩
        · fin_cases j
          · exact hSQ_i
          · simp at hj
          · simp at hj
        · fin_cases j
          · simp at hj
          · simp at hj
          · exact hB2
        · intro hL1
          rcases hL1 with ⟨_, s, hs⟩
          exact isSquare_of_mul_sq (c := k1 * 2 ^ m1) (by positivity) ⟨s, by rw [← hs, bitValue_binPos]; ring⟩
        · simp only [SquareDecider.run, SquareDecider.initial]
          exact congrArg (some ∘ TM.Config.mk M_SQ.start) (funext fun t => by
            simpa [SquareDecider.initial] using (hmap1 t).symm)
      · -- i = 1
        dsimp only at hadv; dsimp only [Option.map] at hadv; injection hadv with hcfg'
        rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
        have hB2 : BankReady M_SQ (NVal x y g 2) (10 * n + g.d)
            (fun t => cfg.tape (.inl (2, t))) := hnext 2 (by decide)
        rcases hB2 with ⟨k2, m2, hk2, _, hmap2⟩
        refine ⟨g, hn, outDone_with_pc hOut, fun j hj => ?_, fun j hj => ?_,
          binPos (k2 ^ 2 * 2 ^ (2 * m2) * NVal x y g 2), ?_,
          fun _ => Classical.arbitrary M_SQ.Choice, 0, ?_⟩
        · fin_cases j
          · exact hprev 0 (by decide)
          · exact hSQ_i
          · simp at hj
        · fin_cases j <;> simp at hj
        · intro hL2
          rcases hL2 with ⟨_, s, hs⟩
          exact isSquare_of_mul_sq (c := k2 * 2 ^ m2) (by positivity) ⟨s, by rw [← hs, bitValue_binPos]; ring⟩
        · simp only [SquareDecider.run, SquareDecider.initial]
          exact congrArg (some ∘ TM.Config.mk M_SQ.start) (funext fun t => by
            simpa [SquareDecider.initial] using (hmap2 t).symm)
      · -- i = 2
        dsimp only at hadv; dsimp only [Option.map] at hadv; injection hadv with hcfg'
        rw [config_stayAll_eq] at hcfg'; rw [← hcfg']
        exact Or.inr ⟨g, outDone_with_pc hOut, hprev 0 (by decide), hprev 1 (by decide), hSQ_i⟩
    · simp at hadv

lemma validCfg_step (M_SQ : SquareDecider) (hRec : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (choice : MulChoice M_SQ.Choice)
    {cfg cfg' : Config (M_mul M_SQ)}
    (hv : ValidCfg M_SQ x y cfg)
    (hadv : TM.advance ((M_mul M_SQ).rule choice) cfg = some cfg') :
    ValidCfg M_SQ x y cfg' := by
  cases hpc : cfg.pc with
  | inl p =>
    rcases p with ⟨i, q_sq⟩
    have hv' : ∃ g : GuessData n, 1 ≤ n ∧ OutDone M_SQ g cfg ∧ BanksAtSim M_SQ x y g i q_sq cfg := by
      simpa [ValidCfg, hpc] using hv
    exact validCfg_step_simSQ M_SQ hRec x y choice i q_sq hpc hv' hadv
  | inr q =>
    have hv' : ValidCtrlCfg M_SQ x y q cfg := by simpa [ValidCfg, hpc] using hv
    cases q with
    | start => exact validCfg_step_init M_SQ x y choice .start (Or.inl rfl) hpc hv' hadv
    | readX s => exact validCfg_step_init M_SQ x y choice (.readX s) (Or.inr (Or.inl ⟨s, rfl⟩)) hpc hv' hadv
    | writeD r => exact validCfg_step_init M_SQ x y choice (.writeD r) (Or.inr (Or.inr ⟨r, rfl⟩)) hpc hv' hadv
    | alignP => exact validCfg_step_out M_SQ x y choice .alignP (Or.inl rfl) hpc hv' hadv
    | copyOut => exact validCfg_step_out M_SQ x y choice .copyOut (Or.inr (Or.inl rfl)) hpc hv' hadv
    | rewindAll => exact validCfg_step_out M_SQ x y choice .rewindAll (Or.inr (Or.inr rfl)) hpc hv' hadv
    | prepN1_zeros r =>
      exact validCfg_step_prepN1 M_SQ x y choice (.prepN1_zeros r) (Or.inl ⟨r, rfl⟩) hpc hv' hadv
    | prepN1_copyA =>
      exact validCfg_step_prepN1 M_SQ x y choice .prepN1_copyA (Or.inr (Or.inl rfl)) hpc hv' hadv
    | prepN1_gap r =>
      exact validCfg_step_prepN1 M_SQ x y choice (.prepN1_gap r) (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))) hpc hv' hadv
    | prepN1_copyX =>
      exact validCfg_step_prepN1 M_SQ x y choice .prepN1_copyX (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc hv' hadv
    | prepN1_padK =>
      exact validCfg_step_prepN1 M_SQ x y choice .prepN1_padK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc hv' hadv
    | prepN1_tail r =>
      exact validCfg_step_prepN1 M_SQ x y choice (.prepN1_tail r) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))))) hpc hv' hadv
    | prepN2_seekY =>
      exact validCfg_step_prepN2 M_SQ x y choice .prepN2_seekY (Or.inl rfl) hpc hv' hadv
    | prepN2_zeros r =>
      exact validCfg_step_prepN2 M_SQ x y choice (.prepN2_zeros r) (Or.inr (Or.inl ⟨r, rfl⟩)) hpc hv' hadv
    | prepN2_copyB =>
      exact validCfg_step_prepN2 M_SQ x y choice .prepN2_copyB (Or.inr (Or.inr (Or.inl rfl))) hpc hv' hadv
    | prepN2_gap r =>
      exact validCfg_step_prepN2 M_SQ x y choice (.prepN2_gap r) (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))) hpc hv' hadv
    | prepN2_copyY =>
      exact validCfg_step_prepN2 M_SQ x y choice .prepN2_copyY (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc hv' hadv
    | prepN2_padK =>
      exact validCfg_step_prepN2 M_SQ x y choice .prepN2_padK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc hv' hadv
    | prepN2_tail r =>
      exact validCfg_step_prepN2 M_SQ x y choice (.prepN2_tail r) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩)))))) hpc hv' hadv
    | n3_rewind =>
      exact validCfg_step_n3_part1 M_SQ x y choice .n3_rewind (Or.inl rfl) hpc hv' hadv
    | n3_initA0 =>
      exact validCfg_step_n3_part1 M_SQ x y choice .n3_initA0 (Or.inr (Or.inl rfl)) hpc hv' hadv
    | n3_initA1 =>
      exact validCfg_step_n3_part1 M_SQ x y choice .n3_initA1 (Or.inr (Or.inr (Or.inl rfl))) hpc hv' hadv
    | n3_copyA =>
      exact validCfg_step_n3_part1 M_SQ x y choice .n3_copyA (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc hv' hadv
    | n3_addB c =>
      exact validCfg_step_n3_part1 M_SQ x y choice (.n3_addB c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))) hpc hv' hadv
    | n3_seek2P =>
      exact validCfg_step_n3_part1 M_SQ x y choice .n3_seek2P (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc hv' hadv
    | n3_add2P c =>
      exact validCfg_step_n3_part1 M_SQ x y choice (.n3_add2P c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl⟩)))))) hpc hv' hadv
    | n3_writeScratchZeros r =>
      exact validCfg_step_n3_part2 M_SQ x y choice (.n3_writeScratchZeros r) (Or.inl ⟨r, rfl⟩) hpc hv' hadv
    | n3_copySumAB =>
      exact validCfg_step_n3_part2 M_SQ x y choice .n3_copySumAB (Or.inr (Or.inl rfl)) hpc hv' hadv
    | n3_erase2 =>
      exact validCfg_step_n3_part2 M_SQ x y choice .n3_erase2 (Or.inr (Or.inr (Or.inl rfl))) hpc hv' hadv
    | n3_gap r =>
      exact validCfg_step_n3_part2 M_SQ x y choice (.n3_gap r) (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))) hpc hv' hadv
    | n3_copyX2 =>
      exact validCfg_step_n3_part2 M_SQ x y choice .n3_copyX2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc hv' hadv
    | n3_seekY2 =>
      exact validCfg_step_n3_part2 M_SQ x y choice .n3_seekY2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc hv' hadv
    | n3_addY c =>
      exact validCfg_step_n3_part2 M_SQ x y choice (.n3_addY c) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))))) hpc hv' hadv
    | n3_copyXY =>
      exact validCfg_step_n3_part2 M_SQ x y choice .n3_copyXY (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hpc hv' hadv
    | n3_padK =>
      exact validCfg_step_n3_part2 M_SQ x y choice .n3_padK (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) hpc hv' hadv
    | n3_tail r =>
      exact validCfg_step_n3_part2 M_SQ x y choice (.n3_tail r) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))))))))) hpc hv' hadv
    | chooseK0 i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.chooseK0 i) (Or.inl ⟨i, rfl⟩) hpc hv' hadv
    | chooseK1 i b0 =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.chooseK1 i b0) (Or.inr (Or.inl ⟨i, b0, rfl⟩)) hpc hv' hadv
    | mulCarry i f c =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.mulCarry i f c) (Or.inr (Or.inr (Or.inl ⟨i, f, c, rfl⟩))) hpc hv' hadv
    | stripZeros i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.stripZeros i) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))) hpc hv' hadv
    | rewindTarget i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.rewindTarget i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))) hpc hv' hadv
    | rewindTarget1 i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.rewindTarget1 i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))) hpc hv' hadv
    | copyToSQ i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.copyToSQ i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))))) hpc hv' hadv
    | padZeros i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.padZeros i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))) hpc hv' hadv
    | padZerosOdd i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.padZerosOdd i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))))))) hpc hv' hadv
    | padZerosEven i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.padZerosEven i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))))))) hpc hv' hadv
    | cleanupSQ i =>
      exact validCfg_step_mulPad M_SQ hRec x y choice (.cleanupSQ i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))))))))) hpc hv' hadv
    | accept =>
      dsimp only [TM.advance] at hadv
      rw [hpc] at hadv
      simp [M_mul, mulRule, ctrlRule] at hadv
    | reject =>
      dsimp only [TM.advance] at hadv
      rw [hpc] at hadv
      simp [M_mul, mulRule, ctrlRule] at hadv

lemma validCfg_run (M_SQ : SquareDecider) (hRec : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (coins : ℕ → MulChoice M_SQ.Choice) (t : ℕ)
    {cfg : Config (M_mul M_SQ)}
    (hrun : run (M_mul M_SQ) coins (initial (M_mul M_SQ) x y) t = some cfg) :
    ValidCfg M_SQ x y cfg := by
  induction t generalizing cfg with
  | zero =>
    simp only [run, Option.some.injEq] at hrun
    subst hrun
    exact validCfg_initial M_SQ x y
  | succ t ih =>
    simp only [run] at hrun
    cases hprev : run (M_mul M_SQ) coins (initial (M_mul M_SQ) x y) t with
    | none => rw [hprev] at hrun; simp at hrun
    | some cfg_prev =>
      rw [hprev, Option.bind_some] at hrun
      exact validCfg_step M_SQ hRec x y (coins t) (ih hprev) hrun

theorem M_mul_sound (M_SQ : SquareDecider) (hRec : M_SQ.Sound) :
    Sound (M_mul M_SQ) := by
  intro n T seed x y out ⟨t, _, cfg, hrun, _, hacc, hwrites⟩
  have hv := validCfg_run M_SQ hRec x y _ t hrun
  cases hpc : cfg.pc with
  | inl p => simp [M_mul, hpc] at hacc
  | inr q =>
    cases q with
    | accept =>
      have hv' : ValidCtrlCfg M_SQ x y .accept cfg := by simpa [ValidCfg, hpc] using hv
      rcases hv' with rfl | ⟨g, hOut, hsq0, hsq1, hsq2⟩
      · funext i; exact Fin.elim0 i
      · have hx : bitValue (List.ofFn x) < 2 ^ n := by
          simpa [List.length_ofFn] using bitValue_lt_two_pow (List.ofFn x)
        have hy : bitValue (List.ofFn y) < 2 ^ n := by
          simpa [List.length_ofFn] using bitValue_lt_two_pow (List.ofFn y)
        have ha : bitValue g.aBits < 2 ^ (2 * n) := by
          simpa [g.ha] using bitValue_lt_two_pow g.aBits
        have hb : bitValue g.bBits < 2 ^ (2 * n) := by
          simpa [g.hb] using bitValue_lt_two_pow g.bBits
        have hp : bitValue g.pBits < 2 ^ (2 * n) := by
          simpa [g.hp] using bitValue_lt_two_pow g.pBits
        have hgad := (square_gadget_iff hx hy ha hb hp).mp ⟨hsq0, hsq1, hsq2⟩
        have hp_eq := hgad.2.2
        have hw_p := outDone_writes hOut
        exact word_eq_lowProduct_iff x y out (bitValue g.pBits) hp_eq fun i => by
          have hi1 := hwrites i
          rw [hw_p i] at hi1
          exact ((M_mul M_SQ).bit_injective hi1).symm
    | _ => simp [M_mul, hpc] at hacc

end PreservationHelpers

end ValidInvariant

end Soundness

/-! ## 7. Completeness of `M_mul` and `nondetDensity = 1` -/

section Completeness

section CompletenessHelpers

/-- Fixed-width MSB-first binary list of length `len` for `val < 2 ^ len`. -/
def binPad (len val : ℕ) : List Bool :=
  List.ofFn fun j : Fin len => val.testBit (len - 1 - j.val)

lemma binPad_length (len val : ℕ) : (binPad len val).length = len := by
  simp [binPad]

lemma bitValue_binPad {len val : ℕ} (h : val < 2 ^ len) :
    bitValue (binPad len val) = val := by
  induction len generalizing val with
  | zero =>
    simp only [pow_zero] at h
    have hv : val = 0 := by omega
    subst hv
    simp [binPad]
  | succ len ih =>
    have hsplit : binPad (len + 1) val =
        [val.testBit len] ++ binPad len (val % 2 ^ len) := by
      apply List.ext_getElem
      · simp [binPad_length]
      · intro k hk1 hk2
        simp only [binPad, List.singleton_append, List.getElem_ofFn]
        cases k with
        | zero => simp [List.getElem_cons_zero]
        | succ k =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn,
            show len + 1 - 1 - (k + 1) = len - 1 - k by omega]
          have hlt : len - 1 - k < len := by
            simp [binPad_length] at hk2
            omega
          have htb := Nat.testBit_mod_two_pow val len (len - 1 - k)
          simp only [hlt, decide_true, Bool.true_and] at htb
          exact htb.symm
    rw [hsplit, bitValue_append, binPad_length, ih (Nat.mod_lt val (by positivity))]
    simp only [bitValue_cons, bitValue_nil, List.length_nil, pow_zero, Nat.mul_one, Nat.add_zero]
    have htop : (val.testBit len).toNat = val / 2 ^ len := by
      by_cases hlt : val < 2 ^ len
      · rw [Nat.div_eq_of_lt hlt, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      · have hd1 : val / 2 ^ len = 1 := by
          apply Nat.le_antisymm
          · have h2 : val < 2 * 2 ^ len := by simpa [pow_succ'] using h
            exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [mul_comm] using h2))
          · exact Nat.div_pos (by omega) (by positivity)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd1]; rfl
    rw [htop]
    simpa [mul_comm] using Nat.div_add_mod val (2 ^ len)

lemma machine_run_agree (M : Machine) (c₁ c₂ : ℕ → M.Choice) (cfg : Config M) (t : ℕ)
    (hagree : ∀ k < t, c₁ k = c₂ k) :
    run M c₁ cfg t = run M c₂ cfg t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run]
    rw [ih (fun k hk => hagree k (Nat.lt_succ_of_lt hk)), hagree t (Nat.lt_succ_self t)]

lemma machine_run_splice (M : Machine) (c₁ c₂ : ℕ → M.Choice) (cfg cfg₁ cfg₂ : Config M)
    (a b : ℕ) (h1 : run M c₁ cfg a = some cfg₁) (h2 : run M c₂ cfg₁ b = some cfg₂) :
    run M (fun t => if t < a then c₁ t else c₂ (t - a)) cfg (a + b) = some cfg₂ := by
  rw [machine_run_add]
  have ha : run M (fun t => if t < a then c₁ t else c₂ (t - a)) cfg a = some cfg₁ := by
    rw [← h1]
    exact machine_run_agree M _ _ cfg a (fun k hk => by simp [hk])
  rw [ha, Option.bind_some]
  have hb : (fun k => if a + k < a then c₁ (a + k) else c₂ (a + k - a)) = c₂ := by
    funext k
    have hnot : ¬ (a + k < a) := by omega
    simp [hnot]
  rw [hb, h2]

lemma whole_mark_bits_inj {A_SQ : Type} {l₁ l₂ : List Bool}
    {T : TM.Tape (MulAlpha A_SQ)}
    (h₁ : TM.whole .blank (.mark :: l₁.map .bit) T)
    (h₂ : TM.whole .blank (.mark :: l₂.map .bit) T) : l₁ = l₂ := by
  have heq : (TM.Tape.loaded (MulAlpha.blank : MulAlpha A_SQ) (.mark :: l₁.map .bit)).absolute =
      (TM.Tape.loaded .blank (.mark :: l₂.map .bit)).absolute := h₁.symm.trans h₂
  apply List.ext_getElem?
  intro k
  have hk := congrFun heq (Int.ofNat (k + 1))
  simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero, List.getElem?_cons_succ,
    List.getElem?_map] at hk
  cases h1 : l₁[k]? <;> cases h2 : l₂[k]? <;> simp_all

lemma whole_replicate_mark_inj {A_SQ : Type} {m₁ m₂ : ℕ}
    {T : TM.Tape (MulAlpha A_SQ)}
    (h₁ : TM.whole (.blank : MulAlpha A_SQ) (List.replicate m₁ .mark) T)
    (h₂ : TM.whole (.blank : MulAlpha A_SQ) (List.replicate m₂ .mark) T) : m₁ = m₂ := by
  have heq : (TM.Tape.loaded (MulAlpha.blank : MulAlpha A_SQ) (List.replicate m₁ .mark)).absolute =
      (TM.Tape.loaded .blank (List.replicate m₂ .mark)).absolute := h₁.symm.trans h₂
  by_contra hne
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq' | hgt
  · have hk := congrFun heq (Int.ofNat m₁)
    simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero,
      List.getElem?_replicate, hlt, ↓reduceIte, Nat.lt_irrefl, Option.getD_none,
      Option.getD_some] at hk
    exact absurd hk (by simp)
  · exact hne heq'
  · have hk := congrFun heq (Int.ofNat m₂)
    simp only [TM.Tape.absolute, TM.Tape.loaded, sub_zero,
      List.getElem?_replicate, hgt, ↓reduceIte, Nat.lt_irrefl, Option.getD_none,
      Option.getD_some] at hk
    exact absurd hk (by simp)

lemma postCore_unique {M_SQ : SquareDecider} {n : ℕ} {x y : Word n}
    {g₁ g₂ : GuessData n} {cfg : Config (M_mul M_SQ)}
    (h₁ : PostCore M_SQ x y g₁ cfg) (h₂ : PostCore M_SQ x y g₂ cfg) : g₁ = g₂ := by
  have ha := whole_mark_bits_inj h₁.wA_whole h₂.wA_whole
  have hb := whole_mark_bits_inj h₁.wB_whole h₂.wB_whole
  have hp := whole_mark_bits_inj h₁.wP_whole h₂.wP_whole
  have hd_eq := whole_replicate_mark_inj h₁.wTarget_whole h₂.wTarget_whole
  have hd : g₁.d = g₂.d := by omega
  cases g₁; cases g₂; simp only [GuessData.mk.injEq]; exact ⟨ha, hb, hp, hd⟩

end CompletenessHelpers

section StageExecution
open scoped Classical

/-- Helper to advance one step of `run` when `TM.advance` is known. -/
lemma machine_run_step {M : Machine} {coins : ℕ → M.Choice} {cfg cfg' : Config M}
    (hadv : TM.advance (M.rule (coins 0)) cfg = some cfg') :
    run M coins cfg 1 = some cfg' := hadv

lemma machine_run_step_add {M : Machine} {coins : ℕ → M.Choice}
    {cfg cfg₁ cfg₂ : Config M} {t : ℕ}
    (h1 : TM.advance (M.rule (coins 0)) cfg = some cfg₁)
    (h2 : run M (fun k => coins (k + 1)) cfg₁ t = some cfg₂) :
    run M coins cfg (t + 1) = some cfg₂ := by
  rw [show t + 1 = 1 + t by omega, machine_run_add]
  have h1' : run M coins cfg 1 = some cfg₁ := h1
  rw [h1', Option.bind_some]
  simpa [add_comm] using h2

def initRoundChoice (M_SQ : SquareDecider) {n : ℕ} (g : GuessData n) (d : Fin 10)
    (defaultSQ : M_SQ.Choice) (j step : ℕ) : MulChoice M_SQ.Choice :=
  let b : Bool :=
    match step with
    | 0 => g.aBits.getD (2 * j) false
    | 1 => g.aBits.getD (2 * j + 1) false
    | 2 => g.bBits.getD (2 * j) false
    | 3 => g.bBits.getD (2 * j + 1) false
    | 4 => g.pBits.getD (2 * j) false
    | _ => g.pBits.getD (2 * j + 1) false
  (b, d, defaultSQ)

def initCoins (M_SQ : SquareDecider) {n : ℕ} (g : GuessData n) (d : Fin 10)
    (defaultSQ : M_SQ.Choice) (t : ℕ) : MulChoice M_SQ.Choice :=
  if t = 0 then (false, d, defaultSQ)
  else
    let t' := t - 1
    initRoundChoice M_SQ g d defaultSQ (t' / 10) (t' % 10)

lemma readX_round_run (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (d : Fin 10) (defaultSQ : M_SQ.Choice) (j : ℕ) (hj : j < n)
    (cfg : Config (M_mul M_SQ))
    (hpc : cfg.pc = .inr (.readX 0))
    (hOut : TapeAt .blank [] 0 (cfg.tape (.inr .out)))
    (hS : TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)))
    (hS2 : TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)))
    (hBanks : BanksAllBlank M_SQ cfg)
    (hInp : TapeAt .blank (inpList M_SQ x y) j (cfg.tape (.inr .inp)))
    (hA : TapeAt .blank (.mark :: (g.aBits.take (2 * j)).map .bit) (1 + 2 * j) (cfg.tape (.inr .wA)))
    (hB : TapeAt .blank (.mark :: (g.bBits.take (2 * j)).map .bit) (1 + 2 * j) (cfg.tape (.inr .wB)))
    (hP : TapeAt .blank (.mark :: (g.pBits.take (2 * j)).map .bit) (1 + 2 * j) (cfg.tape (.inr .wP)))
    (hT : TapeAt .blank (List.replicate (1 + 10 * j) .mark) (1 + 10 * j) (cfg.tape (.inr .wTarget))) :
    ∃ cfg',
      run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j k) cfg 10 = some cfg' ∧
      cfg'.pc = .inr (.readX 0) ∧
      TapeAt .blank [] 0 (cfg'.tape (.inr .out)) ∧
      TapeAt .blank [] 0 (cfg'.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark] 1 (cfg'.tape (.inr .wScratch2)) ∧
      BanksAllBlank M_SQ cfg' ∧
      TapeAt .blank (inpList M_SQ x y) (j + 1) (cfg'.tape (.inr .inp)) ∧
      TapeAt .blank (.mark :: (g.aBits.take (2 * (j + 1))).map .bit) (1 + 2 * (j + 1)) (cfg'.tape (.inr .wA)) ∧
      TapeAt .blank (.mark :: (g.bBits.take (2 * (j + 1))).map .bit) (1 + 2 * (j + 1)) (cfg'.tape (.inr .wB)) ∧
      TapeAt .blank (.mark :: (g.pBits.take (2 * (j + 1))).map .bit) (1 + 2 * (j + 1)) (cfg'.tape (.inr .wP)) ∧
      TapeAt .blank (List.replicate (1 + 10 * (j + 1)) .mark) (1 + 10 * (j + 1)) (cfg'.tape (.inr .wTarget)) := by
  have ha0 : 2 * j < g.aBits.length := by rw [g.ha]; omega
  have ha1 : 2 * j + 1 < g.aBits.length := by rw [g.ha]; omega
  have hb0 : 2 * j < g.bBits.length := by rw [g.hb]; omega
  have hb1 : 2 * j + 1 < g.bBits.length := by rw [g.hb]; omega
  have hp0 : 2 * j < g.pBits.length := by rw [g.hp]; omega
  have hp1 : 2 * j + 1 < g.pBits.length := by rw [g.hp]; omega
  have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨j, hj⟩) := by
    rw [tapeAt_inp_view hInp]
    have h1 : 0 ≤ (j : ℤ) ∧ (j : ℤ).toNat < n := ⟨Int.natCast_nonneg j, by simpa using hj⟩
    simp only [h1]
    rfl
  have hlenA0 : (g.aBits.take (2 * j)).length = 2 * j := by simp [List.length_take, g.ha]; omega
  have hlenA1 : (g.aBits.take (2 * j + 1)).length = 2 * j + 1 := by simp [List.length_take, g.ha]; omega
  have hlenB0 : (g.bBits.take (2 * j)).length = 2 * j := by simp [List.length_take, g.hb]; omega
  have hlenB1 : (g.bBits.take (2 * j + 1)).length = 2 * j + 1 := by simp [List.length_take, g.hb]; omega
  have hlenP0 : (g.pBits.take (2 * j)).length = 2 * j := by simp [List.length_take, g.hp]; omega
  have hlenP1 : (g.pBits.take (2 * j + 1)).length = 2 * j + 1 := by simp [List.length_take, g.hp]; omega
  have hgetD : ∀ (s : List Bool) (k : ℕ) (hk : k < s.length), s.getD k false = s[k] := by
    intro s k hk; simp [List.getD, List.getElem?_eq_getElem hk]
  -- Step 0 -> 1
  let c1 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 1),
      tape := fun t => (cfg.tape t).apply
        (upd2W .wA (writeRight (.bit g.aBits[2 * j])) .wTarget (writeRight .mark)
          (fun i => (cfg.tape i).view 0) t) }
  have h01 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 0)) cfg = some c1 := by
    dsimp only [TM.advance]; rw [hpc]
    dsimp only [M_mul, mulRule, ctrlRule, initRoundChoice]
    rw [hviewI, hgetD _ _ ha0]
    rfl
  -- Step 1 -> 2
  let c2 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 2),
      tape := fun t => (c1.tape t).apply
        (upd2W .wA (writeRight (.bit g.aBits[2 * j + 1])) .wTarget (writeRight .mark)
          (fun i => (c1.tape i).view 0) t) }
  have h12 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 1)) c1 = some c2 := by
    dsimp only [TM.advance]
    dsimp only [M_mul, mulRule, ctrlRule, initRoundChoice]
    rw [hgetD _ _ ha1]
    rfl
  -- Step 2 -> 3
  let c3 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 3),
      tape := fun t => (c2.tape t).apply
        (upd2W .wB (writeRight (.bit g.bBits[2 * j])) .wTarget (writeRight .mark)
          (fun i => (c2.tape i).view 0) t) }
  have h23 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 2)) c2 = some c3 := by
    dsimp only [TM.advance]
    dsimp only [M_mul, mulRule, ctrlRule, initRoundChoice]
    rw [hgetD _ _ hb0]
    rfl
  -- Step 3 -> 4
  let c4 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 4),
      tape := fun t => (c3.tape t).apply
        (upd2W .wB (writeRight (.bit g.bBits[2 * j + 1])) .wTarget (writeRight .mark)
          (fun i => (c3.tape i).view 0) t) }
  have h34 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 3)) c3 = some c4 := by
    dsimp only [TM.advance]
    dsimp only [M_mul, mulRule, ctrlRule, initRoundChoice]
    rw [hgetD _ _ hb1]
    rfl
  -- Step 4 -> 5
  let c5 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 5),
      tape := fun t => (c4.tape t).apply
        (upd2W .wP (writeRight (.bit g.pBits[2 * j])) .wTarget (writeRight .mark)
          (fun i => (c4.tape i).view 0) t) }
  have h45 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 4)) c4 = some c5 := by
    dsimp only [TM.advance]
    dsimp only [M_mul, mulRule, ctrlRule, initRoundChoice]
    rw [hgetD _ _ hp0]
    rfl
  -- Step 5 -> 6
  let c6 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 6),
      tape := fun t => (c5.tape t).apply
        (upd2W .wP (writeRight (.bit g.pBits[2 * j + 1])) .wTarget (writeRight .mark)
          (fun i => (c5.tape i).view 0) t) }
  have h56 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 5)) c5 = some c6 := by
    dsimp only [TM.advance]
    dsimp only [M_mul, mulRule, ctrlRule, initRoundChoice]
    rw [hgetD _ _ hp1]
    rfl
  -- Step 6 -> 7
  let c7 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 7),
      tape := fun t => (c6.tape t).apply
        (upd1W .wTarget (writeRight .mark) (fun i => (c6.tape i).view 0) t) }
  have h67 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 6)) c6 = some c7 := rfl
  -- Step 7 -> 8
  let c8 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 8),
      tape := fun t => (c7.tape t).apply
        (upd1W .wTarget (writeRight .mark) (fun i => (c7.tape i).view 0) t) }
  have h78 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 7)) c7 = some c8 := rfl
  -- Step 8 -> 9
  let c9 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 9),
      tape := fun t => (c8.tape t).apply
        (upd1W .wTarget (writeRight .mark) (fun i => (c8.tape i).view 0) t) }
  have h89 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 8)) c8 = some c9 := rfl
  -- Step 9 -> 0
  let c10 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 0),
      tape := fun t => (c9.tape t).apply
        (upd2W .wTarget (writeRight .mark) .inp (stepMove ((c9.tape (.inr .inp)).view 0) .right)
          (fun i => (c9.tape i).view 0) t) }
  have h910 : TM.advance ((M_mul M_SQ).rule (initRoundChoice M_SQ g d defaultSQ j 9)) c9 = some c10 := rfl
  refine ⟨c10, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have r9 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 9)) c9 1 = some c10 := h910
    have r8 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 8)) c8 2 = some c10 :=
      machine_run_step_add h89 (by simpa [add_assoc] using r9)
    have r7 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 7)) c7 3 = some c10 :=
      machine_run_step_add h78 (by simpa [add_assoc] using r8)
    have r6 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 6)) c6 4 = some c10 :=
      machine_run_step_add h67 (by simpa [add_assoc] using r7)
    have r5 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 5)) c5 5 = some c10 :=
      machine_run_step_add h56 (by simpa [add_assoc] using r6)
    have r4 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 4)) c4 6 = some c10 :=
      machine_run_step_add h45 (by simpa [add_assoc] using r5)
    have r3 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 3)) c3 7 = some c10 :=
      machine_run_step_add h34 (by simpa [add_assoc] using r4)
    have r2 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 2)) c2 8 = some c10 :=
      machine_run_step_add h23 (by simpa [add_assoc] using r3)
    have r1 : run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j (k + 1)) c1 9 = some c10 :=
      machine_run_step_add h12 (by simpa [add_assoc] using r2)
    exact machine_run_step_add h01 r1
  · simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, stayAll, tape_apply_stay_self] using hOut
  · simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
  · simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
  · intro i t
    simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, stayAll, tape_apply_stay_self] using hBanks i t
  · have hI' := tapeAt_apply_move hInp .right
    have hpos : (j : ℤ) + TM.Move.shift TM.Move.right = ((j + 1 : ℕ) : ℤ) := by
      simp [TM.Move.shift]
    rw [hpos] at hI'
    simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, stayAll, stepMove, tape_apply_stay_self] using hI'
  · have htakeA1 : g.aBits.take (2 * j + 1) = g.aBits.take (2 * j) ++ [g.aBits[2 * j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ha0]; simp
    have hA1 := tapeAt_mark_bits_append hlenA0 hA g.aBits[2 * j]
    have hA1' : TapeAt .blank (.mark :: (g.aBits.take (2 * j + 1)).map .bit)
        (1 + (2 * j + 1)) ((cfg.tape (.inr .wA)).apply (.bit g.aBits[2 * j], .right)) := by
      rw [htakeA1]
      rw [show (1 : ℤ) + (2 * (j : ℤ) + 1) = 1 + ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hA1
    have htakeA2 : g.aBits.take (2 * (j + 1)) = g.aBits.take (2 * j + 1) ++ [g.aBits[2 * j + 1]] := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem ha1]; simp
    have hA2 := tapeAt_mark_bits_append hlenA1 hA1' g.aBits[2 * j + 1]
    have hA2' : TapeAt .blank (.mark :: (g.aBits.take (2 * (j + 1))).map .bit)
        (1 + 2 * (j + 1))
        (((cfg.tape (.inr .wA)).apply (.bit g.aBits[2 * j], .right)).apply
          (.bit g.aBits[2 * j + 1], .right)) := by
      rw [htakeA2]
      rw [show (1 : ℤ) + 2 * ((j : ℤ) + 1) = 1 + ((2 * j + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hA2
    simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, writeRight, stayAll, tape_apply_stay_self] using hA2'
  · have htakeB1 : g.bBits.take (2 * j + 1) = g.bBits.take (2 * j) ++ [g.bBits[2 * j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hb0]; simp
    have hB1 := tapeAt_mark_bits_append hlenB0 hB g.bBits[2 * j]
    have hB1' : TapeAt .blank (.mark :: (g.bBits.take (2 * j + 1)).map .bit)
        (1 + (2 * j + 1)) ((cfg.tape (.inr .wB)).apply (.bit g.bBits[2 * j], .right)) := by
      rw [htakeB1]
      rw [show (1 : ℤ) + (2 * (j : ℤ) + 1) = 1 + ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hB1
    have htakeB2 : g.bBits.take (2 * (j + 1)) = g.bBits.take (2 * j + 1) ++ [g.bBits[2 * j + 1]] := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hb1]; simp
    have hB2 := tapeAt_mark_bits_append hlenB1 hB1' g.bBits[2 * j + 1]
    have hB2' : TapeAt .blank (.mark :: (g.bBits.take (2 * (j + 1))).map .bit)
        (1 + 2 * (j + 1))
        (((cfg.tape (.inr .wB)).apply (.bit g.bBits[2 * j], .right)).apply
          (.bit g.bBits[2 * j + 1], .right)) := by
      rw [htakeB2]
      rw [show (1 : ℤ) + 2 * ((j : ℤ) + 1) = 1 + ((2 * j + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hB2
    simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, writeRight, stayAll, tape_apply_stay_self] using hB2'
  · have htakeP1 : g.pBits.take (2 * j + 1) = g.pBits.take (2 * j) ++ [g.pBits[2 * j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hp0]; simp
    have hP1 := tapeAt_mark_bits_append hlenP0 hP g.pBits[2 * j]
    have hP1' : TapeAt .blank (.mark :: (g.pBits.take (2 * j + 1)).map .bit)
        (1 + (2 * j + 1)) ((cfg.tape (.inr .wP)).apply (.bit g.pBits[2 * j], .right)) := by
      rw [htakeP1]
      rw [show (1 : ℤ) + (2 * (j : ℤ) + 1) = 1 + ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hP1
    have htakeP2 : g.pBits.take (2 * (j + 1)) = g.pBits.take (2 * j + 1) ++ [g.pBits[2 * j + 1]] := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hp1]; simp
    have hP2 := tapeAt_mark_bits_append hlenP1 hP1' g.pBits[2 * j + 1]
    have hP2' : TapeAt .blank (.mark :: (g.pBits.take (2 * (j + 1))).map .bit)
        (1 + 2 * (j + 1))
        (((cfg.tape (.inr .wP)).apply (.bit g.pBits[2 * j], .right)).apply
          (.bit g.pBits[2 * j + 1], .right)) := by
      rw [htakeP2]
      rw [show (1 : ℤ) + 2 * ((j : ℤ) + 1) = 1 + ((2 * j + 1 + 1 : ℕ) : ℤ) by push_cast; ring]
      exact hP2
    simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, writeRight, stayAll, tape_apply_stay_self] using hP2'
  · have hTstep : ∀ {k : ℕ} {T : TM.Tape (MulAlpha M_SQ.Alphabet)},
        TapeAt .blank (List.replicate k .mark) k T →
        TapeAt .blank (List.replicate (k + 1) .mark) (k + 1) (T.apply (.mark, .right)) := by
      intro k T hTk
      rw [List.replicate_succ']
      exact tapeAt_replicate_append hTk
    have hT1 := hTstep hT
    have hT2 := hTstep hT1
    have hT3 := hTstep hT2
    have hT4 := hTstep hT3
    have hT5 := hTstep hT4
    have hT6 := hTstep hT5
    have hT7 := hTstep hT6
    have hT8 := hTstep hT7
    have hT9 := hTstep hT8
    have hT10 := hTstep hT9
    have hT10' : TapeAt .blank (List.replicate (1 + 10 * (j + 1)) .mark) (1 + 10 * (j + 1))
        (((((((((((cfg.tape (.inr .wTarget)).apply (.mark, .right)).apply (.mark, .right)).apply
          (.mark, .right)).apply (.mark, .right)).apply (.mark, .right)).apply (.mark, .right)).apply
          (.mark, .right)).apply (.mark, .right)).apply (.mark, .right)).apply (.mark, .right)) := by
      rw [show 1 + 10 * (j + 1) = (((((((((1 + 10 * j + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega]
      rw [show (1 : ℤ) + 10 * ((j : ℤ) + 1) =
        (((1 + 10 * j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℤ) + 1) by push_cast; ring]
      exact hT10
    simpa [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, upd2W, upd1W, writeRight, stayAll,
      tape_apply_stay_self] using hT10'

lemma stage_init_reaches_alignP (M_SQ : SquareDecider) {n : ℕ} (hn : 1 ≤ n)
    (x y : Word n) (g : GuessData n) (d : Fin 10) (hd : g.d = d.val) (defaultSQ : M_SQ.Choice) :
    ∃ cfg,
      run (M_mul M_SQ) (initCoins M_SQ g d defaultSQ) (initial (M_mul M_SQ) x y)
        (10 * n + d.val + 3) = some cfg ∧
      cfg.pc = .inr .alignP ∧
      PostCore M_SQ x y g cfg ∧
      ValidCtrlCfg M_SQ x y .alignP cfg := by
  have hst := validCfg_initial M_SQ x y
  -- Step 0: .start -> .readX 0
  have hview0 : ((initial (M_mul M_SQ) x y).tape (.inr .inp)).view 0 = .bit (x ⟨0, by omega⟩) := by
    rw [tapeAt_inp_view hst.1]
    have h0 : 0 ≤ (0 : ℤ) ∧ (0 : ℤ).toNat < n := ⟨le_refl _, by rw [Int.toNat_zero]; exact hn⟩
    simp only [h0]
    rfl
  let c0 : Config (M_mul M_SQ) :=
    { pc := .inr (.readX 0),
      tape := fun t => ((initial (M_mul M_SQ) x y).tape t).apply
        (upd5W .wA (writeRight .mark) .wB (writeRight .mark) .wP (writeRight .mark)
          .wTarget (writeRight .mark) .wScratch2 (writeRight .mark)
          (fun i => ((initial (M_mul M_SQ) x y).tape i).view 0) t) }
  have hstep0 : run (M_mul M_SQ) (initCoins M_SQ g d defaultSQ) (initial (M_mul M_SQ) x y) 1 = some c0 := by
    dsimp only [run, Option.bind, TM.advance]
    change Option.map _ (mulRule M_SQ (initCoins M_SQ g d defaultSQ 0) (.inr .start) _) = some c0
    dsimp only [mulRule, ctrlRule]
    rw [hview0]
    rfl
  have hc0_loop : ∀ j ≤ n, ∃ cfg,
      run (M_mul M_SQ) (fun k => initCoins M_SQ g d defaultSQ (k + 1)) c0 (10 * j) = some cfg ∧
      cfg.pc = .inr (.readX 0) ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .out)) ∧
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) ∧
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) ∧
      BanksAllBlank M_SQ cfg ∧
      TapeAt .blank (inpList M_SQ x y) j (cfg.tape (.inr .inp)) ∧
      TapeAt .blank (.mark :: (g.aBits.take (2 * j)).map .bit) (1 + 2 * j) (cfg.tape (.inr .wA)) ∧
      TapeAt .blank (.mark :: (g.bBits.take (2 * j)).map .bit) (1 + 2 * j) (cfg.tape (.inr .wB)) ∧
      TapeAt .blank (.mark :: (g.pBits.take (2 * j)).map .bit) (1 + 2 * j) (cfg.tape (.inr .wP)) ∧
      TapeAt .blank (List.replicate (1 + 10 * j) .mark) (1 + 10 * j) (cfg.tape (.inr .wTarget)) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨c0, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hst.2.1
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hst.2.2.2.2.2.2.1
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, writeRight] using
          tapeAt_apply_append hst.2.2.2.2.2.2.2.1 .mark
      · intro i t
        simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using
          hst.2.2.2.2.2.2.2.2 i t
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hst.1
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, writeRight] using
          tapeAt_apply_append hst.2.2.1 .mark
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, writeRight] using
          tapeAt_apply_append hst.2.2.2.1 .mark
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, writeRight] using
          tapeAt_apply_append hst.2.2.2.2.1 .mark
      · simpa [c0, upd5W, upd4W, upd3W, upd2W, upd1W, writeRight] using
          tapeAt_apply_append hst.2.2.2.2.2.1 .mark
    | succ j ih =>
      rcases ih (by omega) with ⟨cj, hrunj, hpcj, hOutj, hSj, hS2j, hBj, hIj, hAj, hBj', hPj, hTj⟩
      rcases readX_round_run M_SQ x y g d defaultSQ j (by omega) cj hpcj hOutj hSj hS2j hBj hIj hAj hBj' hPj hTj with
        ⟨cj1, hstep10, hp1, hO1, hS1, hS21, hB1, hI1, hA1, hB1', hP1, hT1⟩
      refine ⟨cj1, ?_, hp1, hO1, hS1, hS21, hB1, hI1, hA1, hB1', hP1, hT1⟩
      rw [show 10 * (j + 1) = 10 * j + 10 by omega, machine_run_add, hrunj, Option.bind_some]
      have hagr : run (M_mul M_SQ) (fun k => initCoins M_SQ g d defaultSQ (10 * j + k + 1)) cj 10 =
          run (M_mul M_SQ) (fun k => initRoundChoice M_SQ g d defaultSQ j k) cj 10 := by
        apply machine_run_agree
        intro k hk
        simp only [initCoins, show 10 * j + k + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hk, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      rwa [hagr]
  rcases hc0_loop n (le_refl n) with ⟨cn, hrunn, hpcn, hOutn, hSn, hS2n, hBn, hIn, hAn, hB'n, hPn, hTn⟩
  have hrun_n : run (M_mul M_SQ) (initCoins M_SQ g d defaultSQ) (initial (M_mul M_SQ) x y)
      (1 + 10 * n) = some cn := by
    rw [machine_run_add, hstep0, Option.bind_some]
    simpa [add_comm] using hrunn
  have hview_sep : (cn.tape (.inr .inp)).view 0 = .sep := by
    rw [tapeAt_inp_view hIn]
    split_ifs with h1 hsep h2 <;> first | rfl | (exfalso; omega)
  let cWD : Config (M_mul M_SQ) :=
    { pc := .inr (.writeD d),
      tape := fun t => (cn.tape t).apply
        (upd1W .inp (stepMove ((cn.tape (.inr .inp)).view 0) .right)
          (fun i => (cn.tape i).view 0) t) }
  have hstep_sep : TM.advance ((M_mul M_SQ).rule (initCoins M_SQ g d defaultSQ (1 + 10 * n))) cn =
      some cWD := by
    have hcWD_eq : cWD = (⟨.inr (.writeD d),
        fun t => (cn.tape t).apply
          (upd1W .inp (stepMove .sep .right) (fun i => (cn.tape i).view 0) t)⟩ : Config (M_mul M_SQ)) := by
      dsimp only [cWD]; rw [hview_sep]
    rw [hcWD_eq]
    dsimp only [TM.advance]; rw [hpcn]
    dsimp only [M_mul, mulRule, ctrlRule, initCoins]
    simp only [show 1 + 10 * n ≠ 0 by omega, ↓reduceIte, Fin.val_zero]
    dsimp only [initRoundChoice]
    rw [hview_sep]
    rfl
  have hrun_wd0 : run (M_mul M_SQ) (initCoins M_SQ g d defaultSQ) (initial (M_mul M_SQ) x y)
      (1 + 10 * n + 1) = some cWD := by
    rw [machine_run_add, hrun_n, Option.bind_some]
    exact hstep_sep
  have hAn' : TapeAt .blank (.mark :: g.aBits.map .bit) (1 + 2 * n) (cWD.tape (.inr .wA)) := by
    have ha_take : g.aBits.take (2 * n) = g.aBits := List.take_of_length_le (by rw [g.ha])
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self, ha_take] using hAn
  have hBn' : TapeAt .blank (.mark :: g.bBits.map .bit) (1 + 2 * n) (cWD.tape (.inr .wB)) := by
    have hb_take : g.bBits.take (2 * n) = g.bBits := List.take_of_length_le (by rw [g.hb])
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self, hb_take] using hB'n
  have hPn' : TapeAt .blank (.mark :: g.pBits.map .bit) (1 + 2 * n) (cWD.tape (.inr .wP)) := by
    have hp_take : g.pBits.take (2 * n) = g.pBits := List.take_of_length_le (by rw [g.hp])
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self, hp_take] using hPn
  have hIn' : TapeAt .blank (inpList M_SQ x y) (n + 1) (cWD.tape (.inr .inp)) := by
    have hI' := tapeAt_apply_move hIn .right
    have hpos : (n : ℤ) + TM.Move.shift TM.Move.right = ((n + 1 : ℕ) : ℤ) := by
      simp [TM.Move.shift]
    rw [hpos] at hI'
    simpa [cWD, upd1W, stepMove] using hI'
  have hOut' : TapeAt .blank [] 0 (cWD.tape (.inr .out)) := by
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self] using hOutn
  have hS' : TapeAt .blank [] 0 (cWD.tape (.inr .wScratch)) := by
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self] using hSn
  have hS2' : TapeAt .blank [.mark] 1 (cWD.tape (.inr .wScratch2)) := by
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self] using hS2n
  have hB_wd : BanksAllBlank M_SQ cWD := fun i t => by
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self] using hBn i t
  have hT_wd : TapeAt .blank (List.replicate (1 + 10 * n + 0) .mark) (1 + 10 * n + 0)
      (cWD.tape (.inr .wTarget)) := by
    simpa [cWD, upd1W, stayAll, tape_apply_stay_self] using hTn
  have hwd_loop : ∀ (remVal dDone : ℕ) (hrem : remVal < 10) (hdsum : dDone + remVal = d.val)
      (cfg : Config (M_mul M_SQ)) (coins : ℕ → MulChoice M_SQ.Choice),
      cfg.pc = .inr (.writeD ⟨remVal, hrem⟩) →
      TapeAt .blank [] 0 (cfg.tape (.inr .out)) →
      TapeAt .blank [] 0 (cfg.tape (.inr .wScratch)) →
      TapeAt .blank [.mark] 1 (cfg.tape (.inr .wScratch2)) →
      BanksAllBlank M_SQ cfg →
      TapeAt .blank (inpList M_SQ x y) (n + 1) (cfg.tape (.inr .inp)) →
      TapeAt .blank (.mark :: g.aBits.map .bit) (1 + 2 * n) (cfg.tape (.inr .wA)) →
      TapeAt .blank (.mark :: g.bBits.map .bit) (1 + 2 * n) (cfg.tape (.inr .wB)) →
      TapeAt .blank (.mark :: g.pBits.map .bit) (1 + 2 * n) (cfg.tape (.inr .wP)) →
      TapeAt .blank (List.replicate (1 + 10 * n + dDone) .mark) (1 + 10 * n + dDone)
        (cfg.tape (.inr .wTarget)) →
      ∃ cfg',
        run (M_mul M_SQ) coins cfg (remVal + 1) = some cfg' ∧
        cfg'.pc = .inr .alignP ∧
        PostCore M_SQ x y g cfg' ∧
        ValidCtrlCfg M_SQ x y .alignP cfg' := by
    intro remVal
    induction remVal with
    | zero =>
      intro dDone hrem hdsum cfg coins hpc hO hS hS2 hB hI hA hB' hP hT
      have hdDone_eq : dDone = g.d := by omega
      let cAl : Config (M_mul M_SQ) :=
        { pc := .inr .alignP,
          tape := fun t => (cfg.tape t).apply
            (upd3W .wA (stepMove ((cfg.tape (.inr .wA)).view 0) .left)
              .wB (stepMove ((cfg.tape (.inr .wB)).view 0) .left)
              .wP (stepMove ((cfg.tape (.inr .wP)).view 0) .left)
              (fun i => (cfg.tape i).view 0) t) }
      have hstep_al : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cAl := by
        dsimp only [TM.advance]; rw [hpc]
        dsimp only [M_mul, mulRule, ctrlRule]
        simp only [↓reduceDIte]
        rfl
      have hA_l := tapeAt_apply_move hA .left
      have hB_l := tapeAt_apply_move hB' .left
      have hP_l := tapeAt_apply_move hP .left
      have hpos2n' : (1 + 2 * (n : ℤ)) + TM.Move.shift TM.Move.left = 2 * n := by
        simp [TM.Move.shift]
      rw [hpos2n'] at hA_l hB_l hP_l
      have hCore_al : PostCore M_SQ x y g cAl :=
        { hn := hn,
          inp_whole := by simpa [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hI.2,
          wA_whole := by simpa [cAl, upd3W, upd2W, upd1W, stepMove] using hA_l.2,
          wB_whole := by simpa [cAl, upd3W, upd2W, upd1W, stepMove] using hB_l.2,
          wP_whole := by simpa [cAl, upd3W, upd2W, upd1W, stepMove] using hP_l.2,
          wTarget_whole := by
            simpa [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hdDone_eq] using hT.2 }
      refine ⟨cAl, hstep_al, rfl, hCore_al, g, hCore_al, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        0, le_of_lt hn, ?_, ?_⟩
      · intro i t
        simpa [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hB i t
      · simpa [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hO
      · simpa [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS
      · simpa [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self] using hS2
      · dsimp only; simpa [cAl, upd3W, upd2W, upd1W, stepMove] using hA_l.1
      · dsimp only; simpa [cAl, upd3W, upd2W, upd1W, stepMove] using hB_l.1
      · dsimp only; simp [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hT.1, hdDone_eq]
      · dsimp only; simp [cAl, upd3W, upd2W, upd1W, stayAll, tape_apply_stay_self, hI.1]
      · dsimp only; simp [cAl, upd3W, upd2W, upd1W, stepMove, hP_l.1]
    | succ r ih =>
      intro dDone hrem hdsum cfg coins hpc hO hS hS2 hB hI hA hB' hP hT
      let cNext : Config (M_mul M_SQ) :=
        { pc := .inr (.writeD ⟨r, by omega⟩),
          tape := fun t => (cfg.tape t).apply
            (upd1W .wTarget (writeRight .mark) (fun i => (cfg.tape i).view 0) t) }
      have hstep_next : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cNext := by
        dsimp only [TM.advance]; rw [hpc]
        dsimp only [M_mul, mulRule, ctrlRule]
        simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        rfl
      have hT_next : TapeAt .blank (List.replicate (1 + 10 * n + (dDone + 1)) .mark)
          (1 + 10 * n + (dDone + 1)) (cNext.tape (.inr .wTarget)) := by
        have hTa := tapeAt_replicate_append (k := 1 + 10 * n + dDone)
          (a := (MulAlpha.mark : MulAlpha M_SQ.Alphabet)) (b := MulAlpha.mark) (by simpa using hT)
        have hTa' : TapeAt .blank (List.replicate (1 + 10 * n + (dDone + 1)) .mark)
            (1 + 10 * n + (dDone + 1)) ((cfg.tape (.inr .wTarget)).apply (MulAlpha.mark, .right)) := by
          rw [show 1 + 10 * n + (dDone + 1) = (1 + 10 * n + dDone) + 1 by omega, List.replicate_succ']
          simpa [add_assoc] using hTa
        simpa [cNext, upd1W, writeRight] using hTa'
      have hrec := ih (dDone + 1) (by omega) (by omega) cNext (fun k => coins (k + 1)) rfl
        (by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hO)
        (by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hS)
        (by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hS2)
        (fun i t => by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hB i t)
        (by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hI)
        (by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hA)
        (by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hB')
        (by simpa [cNext, upd1W, stayAll, tape_apply_stay_self] using hP)
        hT_next
      rcases hrec with ⟨cfg', hrun', hpc', hCore', hv'⟩
      exact ⟨cfg', machine_run_step_add hstep_next hrun', hpc', hCore', hv'⟩
  rcases hwd_loop d.val 0 d.isLt (Nat.zero_add _) cWD
      (fun k => initCoins M_SQ g d defaultSQ (k + (1 + 10 * n + 1)))
      rfl hOut' hS' hS2' hB_wd hIn' hAn' hBn' hPn' hT_wd with ⟨cAl, hrun_wd, hpc_al, hCore_al, hv_al⟩
  refine ⟨cAl, ?_, hpc_al, hCore_al, hv_al⟩
  rw [show 10 * n + d.val + 3 = (1 + 10 * n + 1) + (d.val + 1) by omega,
    machine_run_add, hrun_wd0, Option.bind_some]
  simpa [add_comm] using hrun_wd

def outMeasure (M_SQ : SquareDecider) (n : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)) : ℕ :=
  match q with
  | .alignP => 10 * n + 4 + (2 * n + 1 - (cfg.tape (.inr .inp)).pos.toNat)
  | .copyOut => 9 * n + 3 + (2 * n + 1 - (cfg.tape (.inr .wP)).pos.toNat)
  | .rewindAll =>
    ((cfg.tape (.inr .inp)).pos + 1).toNat + (cfg.tape (.inr .wA)).pos.toNat +
      (cfg.tape (.inr .wB)).pos.toNat + (cfg.tape (.inr .wP)).pos.toNat + 1
  | _ => 0

lemma stage_out_reaches_prepN1 (M_SQ : SquareDecider) (hSound : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (g : GuessData n) (coins : ℕ → MulChoice M_SQ.Choice) :
    ∀ (m : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)),
      (q = .alignP ∨ q = .copyOut ∨ q = .rewindAll) →
      cfg.pc = .inr q →
      ValidCtrlCfg M_SQ x y q cfg →
      PostCore M_SQ x y g cfg →
      outMeasure M_SQ n q cfg ≤ m →
      ∃ (t : ℕ) (cfg' : Config (M_mul M_SQ)),
        t ≤ outMeasure M_SQ n q cfg ∧
        run (M_mul M_SQ) coins cfg t = some cfg' ∧
        cfg'.pc = .inr (.prepN1_zeros 6) ∧
        PostCore M_SQ x y g cfg' ∧
        ValidCtrlCfg M_SQ x y (.prepN1_zeros 6) cfg' := by
  intro m
  induction m generalizing coins with
  | zero =>
    intro q cfg hq hpc hv hCore hm
    exfalso
    rcases hq with rfl | rfl | rfl <;> simp [outMeasure] at hm
  | succ m ih =>
    intro q cfg hq hpc hv hCore hm
    have hv_cfg : ValidCfg M_SQ x y cfg := by simpa [ValidCfg, hpc] using hv
    have hstep_all : ∀ q' ops,
        (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) = some (.inr q', ops) →
        ∃ cfg', TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' ∧ cfg'.pc = .inr q' ∧
          ValidCtrlCfg M_SQ x y q' cfg' := by
      intro q' ops hrule
      let cfg' : Config (M_mul M_SQ) := ⟨.inr q', fun t => (cfg.tape t).apply (ops t)⟩
      have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
        dsimp only [TM.advance]
        rw [← show (M_mul M_SQ).rule = mulRule M_SQ from rfl, hrule]
        rfl
      have hv' := validCfg_step M_SQ hSound x y (coins 0) hv_cfg hadv
      exact ⟨cfg', hadv, rfl, by simpa [ValidCfg] using hv'⟩
    rcases hq with rfl | rfl | rfl
    · -- .alignP
      rcases hv with ⟨g', hCore', hBanks, hOut, hS, hS2, hwA, hwB, hwT, k, hk, hwI, hwP⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      have hmeas : outMeasure M_SQ n .alignP cfg = 10 * n + 4 + (n - k) := by
        simp [outMeasure, hwI]; omega
      by_cases hkn : k < n
      · have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k, hkn⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          split_ifs with h1 hsep h2
          · exfalso; omega
          · exfalso; omega
          · exact congrArg MulAlpha.bit (congrArg y (Fin.ext (by dsimp only; omega)))
          · exfalso; apply h2; exact ⟨by omega, by omega⟩
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .alignP, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .alignP _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          have hadv' : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := hadv
          dsimp only [TM.advance] at hadv'; rw [hpc] at hadv'
          dsimp only [M_mul, mulRule, ctrlRule] at hadv'; rw [hviewI] at hadv'
          dsimp only [Option.map] at hadv'; injection hadv' with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.left, by simp [upd2W, upd1W, stepMove]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI_pos : (cfg'.tape (.inr .inp)).pos = n + 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas' : outMeasure M_SQ n .alignP cfg' = 10 * n + 4 + (n - (k + 1)) := by
          simp [outMeasure, hI_pos]; omega
        have hrec := ih (fun t => coins (t + 1)) .alignP cfg' (Or.inl rfl) hpc' hv'
          hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hkn_eq : k = n := by omega
        subst k
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_inp_tapeAt hCore hwI) (by simp [inpList, List.length_ofFn]; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .copyOut, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .copyOut _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.right, by simp [upd2W, upd1W, stepMove]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hP_pos : (cfg'.tape (.inr .wP)).pos = n + 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]; omega
        have hmeas' : outMeasure M_SQ n .copyOut cfg' = 10 * n + 3 := by
          simp [outMeasure, hP_pos]; omega
        have hrec := ih (fun t => coins (t + 1)) .copyOut cfg' (Or.inr (Or.inl rfl)) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .copyOut
      rcases hv with ⟨g', hCore', hBanks, hS, hS2, hwI, hwA, hwB, hwT, k, hk, hwP, hOut⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      have hmeas : outMeasure M_SQ n .copyOut cfg = 9 * n + 3 + (n - k) := by
        simp [outMeasure, hwP]; omega
      by_cases hkn : k < n
      · have hpk : n + k < g.pBits.length := by rw [g.hp]; omega
        have hviewP : (cfg.tape (.inr .wP)).view 0 = .bit g.pBits[n + k] := by
          rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP)]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; refine ⟨by omega, ?_⟩; rw [g.hp]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .copyOut, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewP]; exact ⟨_, rfl⟩
        rcases hstep_all .copyOut _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.right, by simp [upd2W, upd1W, stepMove, hviewP]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hP_pos : (cfg'.tape (.inr .wP)).pos = n + 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]; ring
        have hmeas' : outMeasure M_SQ n .copyOut cfg' = 9 * n + 3 + (n - (k + 1)) := by
          simp [outMeasure, hP_pos]; omega
        have hrec := ih (fun t => coins (t + 1)) .copyOut cfg' (Or.inr (Or.inl rfl)) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hkn_eq : k = n := by omega
        subst k
        have hviewP : (cfg.tape (.inr .wP)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_wP_tapeAt hCore hwP) (by simp [g.hp]; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .rewindAll, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewP]; exact ⟨_, rfl⟩
        rcases hstep_all .rewindAll _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd3W, upd2W, upd1W, stepMove]⟩
            ⟨.stay, by simp [upd3W, upd2W, upd1W, stepMove]⟩ ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
            ⟨.left, by simp [upd3W, upd2W, upd1W, stepMove, hviewP]⟩ ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
        have hpos_rw : (cfg'.tape (.inr .inp)).pos = 2 * n - 1 ∧ (cfg'.tape (.inr .wA)).pos = 2 * n ∧
            (cfg'.tape (.inr .wB)).pos = 2 * n ∧ (cfg'.tape (.inr .wP)).pos = 2 * n := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp [upd3W, upd2W, upd1W, stepMove, stayAll, TM.Tape.apply, TM.Move.shift, hwI, hwA, hwB, hwP] <;>
            omega
        have hmeas' : outMeasure M_SQ n .rewindAll cfg' ≤ 8 * n + 1 := by
          simp [outMeasure, hpos_rw.1, hpos_rw.2.1, hpos_rw.2.2.1, hpos_rw.2.2.2]; omega
        have hrec := ih (fun t => coins (t + 1)) .rewindAll cfg' (Or.inr (Or.inr rfl)) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .rewindAll
      rcases hv with ⟨g', hCore', hOut, hBanks, hS, hS2, hwT, hI_lo, hI_hi, hA_lo, hA_hi,
        hB_lo, hB_hi, hP_lo, hP_hi⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      have hI_iff : (cfg.tape (.inr .inp)).view 0 = .blank ↔ (cfg.tape (.inr .inp)).pos = -1 := by
        constructor
        · intro hv; by_contra hne
          have hlt : (cfg.tape (.inr .inp)).pos.toNat < (inpList M_SQ x y).length := by
            simp [inpList, List.length_ofFn]; omega
          have := tapeAt_view_zero_of_lt (postCore_inp_tapeAt hCore rfl) (by omega) hlt
          rw [hv] at this
          have hmem : (inpList M_SQ x y)[(cfg.tape (.inr .inp)).pos.toNat] = .blank := this.symm
          have hin : MulAlpha.blank ∈ (inpList M_SQ x y : List (MulAlpha M_SQ.Alphabet)) :=
            hmem ▸ List.getElem_mem _
          simp [inpList] at hin
        · intro hpos; exact tapeAt_view_zero_of_neg (postCore_inp_tapeAt hCore rfl) (by omega)
      have hA_iff : (cfg.tape (.inr .wA)).view 0 = .mark ↔ (cfg.tape (.inr .wA)).pos = 0 := by
        rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore rfl)]
        split_ifs with h0 h1 <;> simp [h0]
      have hB_iff : (cfg.tape (.inr .wB)).view 0 = .mark ↔ (cfg.tape (.inr .wB)).pos = 0 := by
        rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore rfl)]
        split_ifs with h0 h1 <;> simp [h0]
      have hP_iff : (cfg.tape (.inr .wP)).view 0 = .mark ↔ (cfg.tape (.inr .wP)).pos = 0 := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore rfl)]
        split_ifs with h0 h1 <;> simp [h0]
      by_cases hhome : (cfg.tape (.inr .inp)).view 0 = .blank ∧
          (cfg.tape (.inr .wA)).view 0 = .mark ∧
          (cfg.tape (.inr .wB)).view 0 = .mark ∧
          (cfg.tape (.inr .wP)).view 0 = .mark
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN1_zeros 6), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [hhome, ↓reduceIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN1_zeros 6) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hhome, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hhome.1]⟩
            ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hhome.2.1]⟩
            ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hhome.2.2.1]⟩
            ⟨.right, by simp [upd5W, upd4W, upd3W, upd2W, upd1W, stepMove, hhome.2.2.2]⟩
            ⟨.stay, by simp [upd5W, upd4W, upd3W, upd2W, upd1W]⟩
        exact ⟨1, cfg', by simp [outMeasure], hadv, hpc', hCore_next, hv'⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .rewindAll, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [hhome, ↓reduceIte]; exact ⟨_, rfl⟩
        rcases hstep_all .rewindAll _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hhome, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore
            ⟨if (cfg.tape (.inr .inp)).view 0 = .blank then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨if (cfg.tape (.inr .wA)).view 0 = .mark then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨if (cfg.tape (.inr .wB)).view 0 = .mark then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨if (cfg.tape (.inr .wP)).view 0 = .mark then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨.stay, by simp [upd4W, upd3W, upd2W, upd1W]⟩
        have hpos' : (cfg'.tape (.inr .inp)).pos + 1 = (cfg.tape (.inr .inp)).pos + 1 +
              (if (cfg.tape (.inr .inp)).pos = -1 then 0 else -1) ∧
            (cfg'.tape (.inr .wA)).pos = (cfg.tape (.inr .wA)).pos +
              (if (cfg.tape (.inr .wA)).pos = 0 then 0 else -1) ∧
            (cfg'.tape (.inr .wB)).pos = (cfg.tape (.inr .wB)).pos +
              (if (cfg.tape (.inr .wB)).pos = 0 then 0 else -1) ∧
            (cfg'.tape (.inr .wP)).pos = (cfg.tape (.inr .wP)).pos +
              (if (cfg.tape (.inr .wP)).pos = 0 then 0 else -1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hhome, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hI_iff]
            by_cases h : (cfg.tape (.inr .inp)).pos = -1 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hA_iff]
            by_cases h : (cfg.tape (.inr .wA)).pos = 0 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hB_iff]
            by_cases h : (cfg.tape (.inr .wB)).pos = 0 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hP_iff]
            by_cases h : (cfg.tape (.inr .wP)).pos = 0 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
        have hnot_all : ¬ ((cfg.tape (.inr .inp)).pos = -1 ∧ (cfg.tape (.inr .wA)).pos = 0 ∧
            (cfg.tape (.inr .wB)).pos = 0 ∧ (cfg.tape (.inr .wP)).pos = 0) := by
          intro h; apply hhome; exact ⟨hI_iff.mpr h.1, hA_iff.mpr h.2.1, hB_iff.mpr h.2.2.1, hP_iff.mpr h.2.2.2⟩
        have hdecI_le : ((cfg'.tape (.inr .inp)).pos + 1).toNat ≤ ((cfg.tape (.inr .inp)).pos + 1).toNat := by
          rw [hpos'.1]; split_ifs <;> omega
        have hdecA_le : (cfg'.tape (.inr .wA)).pos.toNat ≤ (cfg.tape (.inr .wA)).pos.toNat := by
          rw [hpos'.2.1]; split_ifs <;> omega
        have hdecB_le : (cfg'.tape (.inr .wB)).pos.toNat ≤ (cfg.tape (.inr .wB)).pos.toNat := by
          rw [hpos'.2.2.1]; split_ifs <;> omega
        have hdecP_le : (cfg'.tape (.inr .wP)).pos.toNat ≤ (cfg.tape (.inr .wP)).pos.toNat := by
          rw [hpos'.2.2.2]; split_ifs <;> omega
        have hdec_lt : ((cfg'.tape (.inr .inp)).pos + 1).toNat < ((cfg.tape (.inr .inp)).pos + 1).toNat ∨
            (cfg'.tape (.inr .wA)).pos.toNat < (cfg.tape (.inr .wA)).pos.toNat ∨
            (cfg'.tape (.inr .wB)).pos.toNat < (cfg.tape (.inr .wB)).pos.toNat ∨
            (cfg'.tape (.inr .wP)).pos.toNat < (cfg.tape (.inr .wP)).pos.toNat := by
          by_cases hI : (cfg.tape (.inr .inp)).pos = -1
          · by_cases hA : (cfg.tape (.inr .wA)).pos = 0
            · by_cases hB : (cfg.tape (.inr .wB)).pos = 0
              · right; right; right
                have hP : (cfg.tape (.inr .wP)).pos ≠ 0 := fun hP => hnot_all ⟨hI, hA, hB, hP⟩
                rw [hpos'.2.2.2]; simp only [hP, ↓reduceIte]; omega
              · right; right; left; rw [hpos'.2.2.1]; simp only [hB, ↓reduceIte]; omega
            · right; left; rw [hpos'.2.1]; simp only [hA, ↓reduceIte]; omega
          · left; rw [hpos'.1]; simp only [hI, ↓reduceIte]; omega
        have hdec : outMeasure M_SQ n .rewindAll cfg' < outMeasure M_SQ n .rewindAll cfg := by
          simp only [outMeasure]
          rcases hdec_lt with h | h | h | h <;> omega
        have hrec := ih (fun t => coins (t + 1)) .rewindAll cfg' (Or.inr (Or.inr rfl)) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩

def prepN1Measure (M_SQ : SquareDecider) (n : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)) : ℕ :=
  match q with
  | .prepN1_zeros rem => 4 * n + 30 + rem.val
  | .prepN1_copyA => 2 * n + 20 + (2 * n + 1 - (cfg.tape (.inr .wA)).pos.toNat)
  | .prepN1_gap rem => 2 * n + 15 + rem.val
  | .prepN1_copyX => n + 10 + (n - (cfg.tape (.inr .inp)).pos.toNat)
  | .prepN1_padK => 6 + ((cfg.tape (.inr .inp)).pos + 1).toNat
  | .prepN1_tail rem => rem.val + 1
  | _ => 0

lemma stage_prepN1_reaches_chooseK0 (M_SQ : SquareDecider) (hSound : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (g : GuessData n) (coins : ℕ → MulChoice M_SQ.Choice) :
    ∀ (m : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)),
      ((∃ r, q = .prepN1_zeros r) ∨ q = .prepN1_copyA ∨ (∃ r, q = .prepN1_gap r) ∨
        q = .prepN1_copyX ∨ q = .prepN1_padK ∨ (∃ r, q = .prepN1_tail r)) →
      cfg.pc = .inr q →
      ValidCtrlCfg M_SQ x y q cfg →
      PostCore M_SQ x y g cfg →
      prepN1Measure M_SQ n q cfg ≤ m →
      ∃ (t : ℕ) (cfg' : Config (M_mul M_SQ)),
        t ≤ prepN1Measure M_SQ n q cfg ∧
        run (M_mul M_SQ) coins cfg t = some cfg' ∧
        cfg'.pc = .inr (.chooseK0 0) ∧
        PostCore M_SQ x y g cfg' ∧
        ValidCtrlCfg M_SQ x y (.chooseK0 0) cfg' := by
  intro m
  induction m generalizing coins with
  | zero =>
    intro q cfg hq hpc hv hCore hm
    exfalso
    rcases hq with ⟨rem, rfl⟩ | rfl | ⟨rem, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩ <;>
      simp [prepN1Measure] at hm
  | succ m ih =>
    intro q cfg hq hpc hv hCore hm
    have hv_cfg : ValidCfg M_SQ x y cfg := by simpa [ValidCfg, hpc] using hv
    have hstep_all : ∀ q' ops,
        (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) = some (.inr q', ops) →
        ∃ cfg', TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' ∧ cfg'.pc = .inr q' ∧
          ValidCtrlCfg M_SQ x y q' cfg' := by
      intro q' ops hrule
      let cfg' : Config (M_mul M_SQ) := ⟨.inr q', fun t => (cfg.tape t).apply (ops t)⟩
      have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
        dsimp only [TM.advance]
        rw [← show (M_mul M_SQ).rule = mulRule M_SQ from rfl, hrule]
        rfl
      have hv' := validCfg_step M_SQ hSound x y (coins 0) hv_cfg hadv
      exact ⟨cfg', hadv, rfl, by simpa [ValidCfg] using hv'⟩
    rcases hq with ⟨rem, rfl⟩ | rfl | ⟨rem, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩
    · -- .prepN1_zeros rem
      rcases hv with ⟨g', hCore', hOut, hBanks, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN1_copyA, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN1_copyA _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr .prepN1_copyA, tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hA' : (cfg'.tape (.inr .wA)).pos = 1 := by rw [hcfg_eq]; exact hwA
        have hrec := ih (fun t => coins (t + 1)) .prepN1_copyA cfg' (Or.inr (Or.inl rfl)) hpc' hv' hCore_next
          (by simp [prepN1Measure, hA'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure, hA'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN1_zeros ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN1_zeros ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN1_zeros ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inl ⟨⟨rem.val - 1, by omega⟩, rfl⟩) hpc' hv' hCore_next (by simp [prepN1Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .prepN1_copyA
      rcases hv with ⟨g', hCore', hOut, hBanks, hS2, hwI, hwB, hwP, hwT, k, hk, hwA, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hk2n : k < 2 * n
      · have hak : k < g.aBits.length := by rw [g.ha]; exact hk2n
        have hviewA : (cfg.tape (.inr .wA)).view 0 = .bit g.aBits[k] := by
          rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore hwA)]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; refine ⟨by omega, ?_⟩; rw [g.ha]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN1_copyA, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewA]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN1_copyA _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewA] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.right, by simp [upd2W, upd1W, stepMove, hviewA]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hA' : (cfg'.tape (.inr .wA)).pos = 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewA] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwA]; ring
        have hmeas_lt : prepN1Measure M_SQ n .prepN1_copyA cfg' <
            prepN1Measure M_SQ n .prepN1_copyA cfg := by
          simp [prepN1Measure, hwA, hA']; omega
        have hrec := ih (fun t => coins (t + 1)) .prepN1_copyA cfg'
          (Or.inr (Or.inl rfl)) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 2 * n := by omega
        subst k
        have hviewA : (cfg.tape (.inr .wA)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_wA_tapeAt hCore hwA) (by simp [g.ha])
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN1_gap 3), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewA]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN1_gap 3) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr (.prepN1_gap 3), tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewA] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hrec := ih (fun t => coins (t + 1)) (.prepN1_gap 3) cfg'
          (Or.inr (Or.inr (Or.inl ⟨3, rfl⟩))) hpc' hv' hCore_next
          (by simp [prepN1Measure, hwA] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure, hwA] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .prepN1_gap rem
      rcases hv with ⟨g', hCore', hOut, hBanks, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN1_copyX, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN1_copyX _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr .prepN1_copyX, tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hI' : (cfg'.tape (.inr .inp)).pos = 0 := by rw [hcfg_eq]; exact hwI
        have hrec := ih (fun t => coins (t + 1)) .prepN1_copyX cfg'
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc' hv' hCore_next
          (by simp [prepN1Measure, hI'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure, hI'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN1_gap ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN1_gap ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN1_gap ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inr (Or.inl ⟨⟨rem.val - 1, by omega⟩, rfl⟩))) hpc' hv' hCore_next
          (by simp [prepN1Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .prepN1_copyX
      rcases hv with ⟨g', hCore', hOut, hBanks, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hkn : k < n
      · have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k, hkn⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          have h1 : 0 ≤ (k : ℤ) ∧ (k : ℤ).toNat < n := ⟨Int.natCast_nonneg k, by simpa using hkn⟩
          simp only [h1]; rfl
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN1_copyX, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN1_copyX _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = k + 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]
        have hmeas_lt : prepN1Measure M_SQ n .prepN1_copyX cfg' <
            prepN1Measure M_SQ n .prepN1_copyX cfg := by
          simp [prepN1Measure, hwI, hI']; omega
        have hrec := ih (fun t => coins (t + 1)) .prepN1_copyX cfg'
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = n := by omega
        subst k
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .sep := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          split_ifs with h1 hsep h2 <;> first | rfl | (exfalso; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN1_padK, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN1_padK _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = (n : ℤ) - 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hrec := ih (fun t => coins (t + 1)) .prepN1_padK cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc' hv' hCore_next
          (by simp [prepN1Measure, hwI, hI'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure, hwI, hI'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .prepN1_padK
      rcases hv with ⟨g', hCore', hOut, hBanks, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hk0 : 0 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k', by omega⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          have hpos : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by push_cast; ring
          have h1 : 0 ≤ ((k' + 1 : ℕ) : ℤ) - 1 ∧ (((k' + 1 : ℕ) : ℤ) - 1).toNat < n := by
            rw [hpos]; exact ⟨Int.natCast_nonneg k', by simp; omega⟩
          simp only [h1]
          exact congrArg MulAlpha.bit (congrArg x (Fin.ext (by dsimp only; rw [hpos]; omega)))
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN1_padK, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN1_padK _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = (k' : ℤ) - 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : prepN1Measure M_SQ n .prepN1_padK cfg' <
            prepN1Measure M_SQ n .prepN1_padK cfg := by
          simp [prepN1Measure, hwI, hI']
        have hrec := ih (fun t => coins (t + 1)) .prepN1_padK cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 0 := by omega
        subst k
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .blank :=
          tapeAt_view_zero_of_neg (postCore_inp_tapeAt hCore hwI) (by omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN1_tail 4), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN1_tail 4) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN1_tail 4) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨4, rfl⟩))))) hpc' hv' hCore_next
          (by simp [prepN1Measure, hwI] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure, hwI] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .prepN1_tail rem
      rcases hv with ⟨g', hCore', hOut, hBanks, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.chooseK0 0), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.chooseK0 0) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        exact ⟨1, cfg', by simp [prepN1Measure], hadv, hpc', hCore_next, hv'⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN1_tail ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN1_tail ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN1_tail ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨rem.val - 1, by omega⟩, rfl⟩)))))
          hpc' hv' hCore_next (by simp [prepN1Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN1Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩

def prepN2Measure (M_SQ : SquareDecider) (n : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)) : ℕ :=
  match q with
  | .prepN2_seekY => 4 * n + 38 + (n - (cfg.tape (.inr .inp)).pos.toNat)
  | .prepN2_zeros rem => 4 * n + 30 + rem.val
  | .prepN2_copyB => 2 * n + 20 + (2 * n + 1 - (cfg.tape (.inr .wB)).pos.toNat)
  | .prepN2_gap rem => 2 * n + 15 + rem.val
  | .prepN2_copyY => n + 10 + (n - ((cfg.tape (.inr .inp)).pos.toNat - (n + 1)))
  | .prepN2_padK => 6 + ((cfg.tape (.inr .inp)).pos.toNat - n)
  | .prepN2_tail rem => rem.val + 1
  | _ => 0

lemma stage_prepN2_reaches_chooseK0 (M_SQ : SquareDecider) (hSound : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (g : GuessData n) (coins : ℕ → MulChoice M_SQ.Choice) :
    ∀ (m : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)),
      (q = .prepN2_seekY ∨ (∃ r, q = .prepN2_zeros r) ∨ q = .prepN2_copyB ∨
        (∃ r, q = .prepN2_gap r) ∨ q = .prepN2_copyY ∨ q = .prepN2_padK ∨
        (∃ r, q = .prepN2_tail r)) →
      cfg.pc = .inr q →
      ValidCtrlCfg M_SQ x y q cfg →
      PostCore M_SQ x y g cfg →
      prepN2Measure M_SQ n q cfg ≤ m →
      ∃ (t : ℕ) (cfg' : Config (M_mul M_SQ)),
        t ≤ prepN2Measure M_SQ n q cfg ∧
        run (M_mul M_SQ) coins cfg t = some cfg' ∧
        cfg'.pc = .inr (.chooseK0 1) ∧
        PostCore M_SQ x y g cfg' ∧
        ValidCtrlCfg M_SQ x y (.chooseK0 1) cfg' := by
  intro m
  induction m generalizing coins with
  | zero =>
    intro q cfg hq hpc hv hCore hm
    exfalso
    rcases hq with rfl | ⟨rem, rfl⟩ | rfl | ⟨rem, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩ <;>
      simp [prepN2Measure] at hm
  | succ m ih =>
    intro q cfg hq hpc hv hCore hm
    have hv_cfg : ValidCfg M_SQ x y cfg := by simpa [ValidCfg, hpc] using hv
    have hstep_all : ∀ q' ops,
        (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) = some (.inr q', ops) →
        ∃ cfg', TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' ∧ cfg'.pc = .inr q' ∧
          ValidCtrlCfg M_SQ x y q' cfg' := by
      intro q' ops hrule
      let cfg' : Config (M_mul M_SQ) := ⟨.inr q', fun t => (cfg.tape t).apply (ops t)⟩
      have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
        dsimp only [TM.advance]
        rw [← show (M_mul M_SQ).rule = mulRule M_SQ from rfl, hrule]
        rfl
      have hv' := validCfg_step M_SQ hSound x y (coins 0) hv_cfg hadv
      exact ⟨cfg', hadv, rfl, by simpa [ValidCfg] using hv'⟩
    rcases hq with rfl | ⟨rem, rfl⟩ | rfl | ⟨rem, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩
    · -- .prepN2_seekY
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS2, hS, hwA, hwB, hwP, hwT, hwI_lo, hwI_hi⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hlt : (cfg.tape (.inr .inp)).pos < n
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, (cfg.tape (.inr .inp)).pos = k :=
          ⟨(cfg.tape (.inr .inp)).pos.toNat, (Int.toNat_of_nonneg hwI_lo).symm⟩
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k, by omega⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hk)]
          have h1 : 0 ≤ (k : ℤ) ∧ (k : ℤ).toNat < n := ⟨Int.natCast_nonneg k, by simp; omega⟩
          simp only [h1]; rfl
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN2_seekY, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN2_seekY _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = k + 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hk]
        have hmeas_lt : prepN2Measure M_SQ n .prepN2_seekY cfg' <
            prepN2Measure M_SQ n .prepN2_seekY cfg := by
          simp [prepN2Measure, hk, hI']; omega
        have hrec := ih (fun t => coins (t + 1)) .prepN2_seekY cfg' (Or.inl rfl) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hpos_n : (cfg.tape (.inr .inp)).pos = n := by omega
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .sep := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hpos_n)]
          split_ifs with h1 hsep h2 <;> first | rfl | (exfalso; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN2_zeros 6), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN2_zeros 6) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN2_zeros 6) cfg'
          (Or.inr (Or.inl ⟨6, rfl⟩)) hpc' hv' hCore_next
          (by simp [prepN2Measure, hpos_n] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN2Measure, hpos_n] at ht ⊢; omega,
          machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .prepN2_zeros rem
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN2_copyB, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN2_copyB _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr .prepN2_copyB, tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hB' : (cfg'.tape (.inr .wB)).pos = 1 := by rw [hcfg_eq]; exact hwB
        have hrec := ih (fun t => coins (t + 1)) .prepN2_copyB cfg'
          (Or.inr (Or.inr (Or.inl rfl))) hpc' hv' hCore_next
          (by simp [prepN2Measure, hB'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN2Measure, hB'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN2_zeros ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN2_zeros ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN2_zeros ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inl ⟨⟨rem.val - 1, by omega⟩, rfl⟩)) hpc' hv' hCore_next
          (by simp [prepN2Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN2Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .prepN2_copyB
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwP, hwT, k, hk, hwB, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hk2n : k < 2 * n
      · have hbk : k < g.bBits.length := by rw [g.hb]; exact hk2n
        have hviewB : (cfg.tape (.inr .wB)).view 0 = .bit g.bBits[k] := by
          rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore hwB)]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; refine ⟨by omega, ?_⟩; rw [g.hb]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN2_copyB, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewB]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN2_copyB _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewB] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.right, by simp [upd2W, upd1W, stepMove, hviewB]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩
        have hB' : (cfg'.tape (.inr .wB)).pos = 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewB] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwB]; ring
        have hmeas_lt : prepN2Measure M_SQ n .prepN2_copyB cfg' <
            prepN2Measure M_SQ n .prepN2_copyB cfg := by
          simp [prepN2Measure, hwB, hB']; omega
        have hrec := ih (fun t => coins (t + 1)) .prepN2_copyB cfg'
          (Or.inr (Or.inr (Or.inl rfl))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 2 * n := by omega
        subst k
        have hviewB : (cfg.tape (.inr .wB)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_wB_tapeAt hCore hwB) (by simp [g.hb])
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN2_gap 3), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewB]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN2_gap 3) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr (.prepN2_gap 3), tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewB] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hrec := ih (fun t => coins (t + 1)) (.prepN2_gap 3) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨3, rfl⟩)))) hpc' hv' hCore_next
          (by simp [prepN2Measure, hwB] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN2Measure, hwB] at ht ⊢; omega,
          machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .prepN2_gap rem
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN2_copyY, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN2_copyY _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr .prepN2_copyY, tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hI' : (cfg'.tape (.inr .inp)).pos = n + 1 := by rw [hcfg_eq]; exact hwI
        have hrec := ih (fun t => coins (t + 1)) .prepN2_copyY cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc' hv' hCore_next
          (by simp [prepN2Measure, hI'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN2Measure, hI'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN2_gap ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN2_gap ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN2_gap ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rem.val - 1, by omega⟩, rfl⟩)))) hpc' hv' hCore_next
          (by simp [prepN2Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN2Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .prepN2_copyY
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      by_cases hkn : k < n
      · have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k, hkn⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          split_ifs with h1 hsep h2
          · exfalso; omega
          · exfalso; omega
          · congr 1; congr 1; apply Fin.ext; dsimp only
            rw [show (n : ℤ) + 1 + k = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
            omega
          · exfalso; apply h2
            rw [show (n : ℤ) + 1 + k = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
            exact ⟨by omega, by omega⟩
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN2_copyY, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN2_copyY _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = n + 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : prepN2Measure M_SQ n .prepN2_copyY cfg' <
            prepN2Measure M_SQ n .prepN2_copyY cfg := by
          simp only [prepN2Measure, hwI, hI']
          rw [show (n : ℤ) + 1 + (k : ℤ) = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring,
            show (n : ℤ) + 1 + ((k : ℤ) + 1) = ((n + 1 + (k + 1) : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) .prepN2_copyY cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = n := by omega
        subst k
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_inp_tapeAt hCore hwI) (by simp [inpList, List.length_ofFn]; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN2_padK, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN2_padK _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = n + n := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : prepN2Measure M_SQ n .prepN2_padK cfg' <
            prepN2Measure M_SQ n .prepN2_copyY cfg := by
          simp only [prepN2Measure, hwI, hI']
          rw [show (n : ℤ) + 1 + (n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
            show (n : ℤ) + (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) .prepN2_padK cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .prepN2_padK
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS2, hwA, hwB, hwP, hwT, k, hk, hwI, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      by_cases hk0 : 0 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k', by omega⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          split_ifs with h1 hsep h2
          · exfalso; omega
          · exfalso; omega
          · congr 1; congr 1; apply Fin.ext; dsimp only
            rw [show (n : ℤ) + ((k' + 1 : ℕ) : ℤ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]
            omega
          · exfalso; apply h2
            rw [show (n : ℤ) + ((k' + 1 : ℕ) : ℤ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]
            exact ⟨by omega, by omega⟩
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .prepN2_padK, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .prepN2_padK _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = n + k' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : prepN2Measure M_SQ n .prepN2_padK cfg' <
            prepN2Measure M_SQ n .prepN2_padK cfg := by
          simp only [prepN2Measure, hwI, hI']
          rw [show (n : ℤ) + ((k' + 1 : ℕ) : ℤ) = ((n + k' + 1 : ℕ) : ℤ) by push_cast; ring,
            show (n : ℤ) + (k' : ℤ) = ((n + k' : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) .prepN2_padK cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 0 := by omega
        subst k
        have hwIn : (cfg.tape (.inr .inp)).pos = n := by simpa using hwI
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .sep := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwIn)]
          split_ifs with h1 hsep h2 <;> first | rfl | (exfalso; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN2_tail 4), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN2_tail 4) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN2_tail 4) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨4, rfl⟩)))))) hpc' hv' hCore_next
          (by simp only [prepN2Measure, hwIn, Int.toNat_natCast] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp only [prepN2Measure, hwIn, Int.toNat_natCast] at ht ⊢; omega,
          machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .prepN2_tail rem
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS2, hwI, hwA, hwB, hwP, hwT, hrem, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.chooseK0 1), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.chooseK0 1) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        exact ⟨1, cfg', by simp [prepN2Measure], hadv, hpc', hCore_next, hv'⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.prepN2_tail ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.prepN2_tail ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.prepN2_tail ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨rem.val - 1, by omega⟩, rfl⟩))))))
          hpc' hv' hCore_next (by simp [prepN2Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [prepN2Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩

def n3Measure (M_SQ : SquareDecider) (n : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)) : ℕ :=
  match q with
  | .n3_rewind =>
    18 * n + 200 + ((cfg.tape (.inr .inp)).pos + 1).toNat + (cfg.tape (.inr .wA)).pos.toNat +
      (cfg.tape (.inr .wB)).pos.toNat + (cfg.tape (.inr .wP)).pos.toNat + 1
  | .n3_initA0 => 18 * n + 190
  | .n3_initA1 => 18 * n + 180
  | .n3_copyA => 16 * n + 170 + (2 * n + 1 - (cfg.tape (.inr .wA)).pos.toNat)
  | .n3_addB _ => 14 * n + 160 + (cfg.tape (.inr .wB)).pos.toNat
  | .n3_seek2P => 12 * n + 150 + (2 * n + 1 - (cfg.tape (.inr .wP)).pos.toNat)
  | .n3_add2P _ => 10 * n + 140 + (cfg.tape (.inr .wP)).pos.toNat
  | .n3_writeScratchZeros rem => 10 * n + 130 + rem.val
  | .n3_copySumAB => 8 * n + 115 + (2 * n + 3 - (cfg.tape (.inr .wScratch2)).pos.toNat)
  | .n3_erase2 => 6 * n + 100 + (cfg.tape (.inr .wScratch2)).pos.toNat
  | .n3_gap rem => 6 * n + 80 + rem.val
  | .n3_copyX2 => 5 * n + 70 + (n - (cfg.tape (.inr .inp)).pos.toNat)
  | .n3_seekY2 => 4 * n + 60 + (2 * n + 1 - (cfg.tape (.inr .inp)).pos.toNat)
  | .n3_addY _ => 3 * n + 50 + ((cfg.tape (.inr .inp)).pos.toNat - n)
  | .n3_copyXY => 2 * n + 30 + (n + 2 - (cfg.tape (.inr .wScratch2)).pos.toNat)
  | .n3_padK => n + 10 + ((cfg.tape (.inr .inp)).pos + 1).toNat
  | .n3_tail rem => rem.val + 1
  | _ => 0

def IsN3State (q : CtrlState) : Prop :=
  q = .n3_rewind ∨ q = .n3_initA0 ∨ q = .n3_initA1 ∨ q = .n3_copyA ∨
  (∃ c, q = .n3_addB c) ∨ q = .n3_seek2P ∨ (∃ c, q = .n3_add2P c) ∨
  (∃ r, q = .n3_writeScratchZeros r) ∨ q = .n3_copySumAB ∨ q = .n3_erase2 ∨
  (∃ r, q = .n3_gap r) ∨ q = .n3_copyX2 ∨ q = .n3_seekY2 ∨ (∃ c, q = .n3_addY c) ∨
  q = .n3_copyXY ∨ q = .n3_padK ∨ (∃ r, q = .n3_tail r)

lemma stage_n3_reaches_chooseK0 (M_SQ : SquareDecider) (hSound : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (g : GuessData n) (coins : ℕ → MulChoice M_SQ.Choice) :
    ∀ (m : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)),
      IsN3State q →
      cfg.pc = .inr q →
      ValidCtrlCfg M_SQ x y q cfg →
      PostCore M_SQ x y g cfg →
      n3Measure M_SQ n q cfg ≤ m →
      ∃ (t : ℕ) (cfg' : Config (M_mul M_SQ)),
        t ≤ n3Measure M_SQ n q cfg ∧
        run (M_mul M_SQ) coins cfg t = some cfg' ∧
        cfg'.pc = .inr (.chooseK0 2) ∧
        PostCore M_SQ x y g cfg' ∧
        ValidCtrlCfg M_SQ x y (.chooseK0 2) cfg' := by
  intro m
  induction m generalizing coins with
  | zero =>
    intro q cfg hq hpc hv hCore hm
    exfalso
    rcases hq with rfl | rfl | rfl | rfl | ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨rem, rfl⟩ | rfl | rfl |
        ⟨rem, rfl⟩ | rfl | rfl | ⟨c, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩ <;>
      simp [n3Measure] at hm
  | succ m ih =>
    intro q cfg hq hpc hv hCore hm
    have hv_cfg : ValidCfg M_SQ x y cfg := by simpa [ValidCfg, hpc] using hv
    have hstep_all : ∀ q' ops,
        (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) = some (.inr q', ops) →
        ∃ cfg', TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' ∧ cfg'.pc = .inr q' ∧
          ValidCtrlCfg M_SQ x y q' cfg' := by
      intro q' ops hrule
      let cfg' : Config (M_mul M_SQ) := ⟨.inr q', fun t => (cfg.tape t).apply (ops t)⟩
      have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
        dsimp only [TM.advance]
        rw [← show (M_mul M_SQ).rule = mulRule M_SQ from rfl, hrule]
        rfl
      have hv' := validCfg_step M_SQ hSound x y (coins 0) hv_cfg hadv
      exact ⟨cfg', hadv, rfl, by simpa [ValidCfg] using hv'⟩
    rcases hq with rfl | rfl | rfl | rfl | ⟨c, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨rem, rfl⟩ | rfl | rfl |
        ⟨rem, rfl⟩ | rfl | rfl | ⟨c, rfl⟩ | rfl | rfl | ⟨rem, rfl⟩
    · -- .n3_rewind
      rcases hv with ⟨g', hCore', hOut, hB0, hB1, hB2, hS, hS2, hwT, hI_lo, hI_hi, hA_lo, hA_hi,
        hB_lo, hB_hi, hP_lo, hP_hi⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      have hI_iff : (cfg.tape (.inr .inp)).view 0 = .blank ↔ (cfg.tape (.inr .inp)).pos = -1 := by
        constructor
        · intro hv; by_contra hne
          have hlt : (cfg.tape (.inr .inp)).pos.toNat < (inpList M_SQ x y).length := by
            simp [inpList, List.length_ofFn]; omega
          have := tapeAt_view_zero_of_lt (postCore_inp_tapeAt hCore rfl) (by omega) hlt
          rw [hv] at this
          have hmem : (inpList M_SQ x y)[(cfg.tape (.inr .inp)).pos.toNat] = .blank := this.symm
          have hin : MulAlpha.blank ∈ (inpList M_SQ x y : List (MulAlpha M_SQ.Alphabet)) :=
            hmem ▸ List.getElem_mem _
          simp [inpList] at hin
        · intro hpos; exact tapeAt_view_zero_of_neg (postCore_inp_tapeAt hCore rfl) (by omega)
      have hA_iff : (cfg.tape (.inr .wA)).view 0 = .mark ↔ (cfg.tape (.inr .wA)).pos = 0 := by
        rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore rfl)]
        split_ifs with h0 h1 <;> simp [h0]
      have hB_iff : (cfg.tape (.inr .wB)).view 0 = .mark ↔ (cfg.tape (.inr .wB)).pos = 0 := by
        rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore rfl)]
        split_ifs with h0 h1 <;> simp [h0]
      have hP_iff : (cfg.tape (.inr .wP)).view 0 = .mark ↔ (cfg.tape (.inr .wP)).pos = 0 := by
        rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore rfl)]
        split_ifs with h0 h1 <;> simp [h0]
      by_cases hhome : (cfg.tape (.inr .inp)).view 0 = .blank ∧
          (cfg.tape (.inr .wA)).view 0 = .mark ∧
          (cfg.tape (.inr .wB)).view 0 = .mark ∧
          (cfg.tape (.inr .wP)).view 0 = .mark
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_initA0, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [hhome, ↓reduceIte]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_initA0 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hhome, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hhome.1]⟩
            ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hhome.2.1]⟩
            ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hhome.2.2.1]⟩
            ⟨.right, by simp [upd4W, upd3W, upd2W, upd1W, stepMove, hhome.2.2.2]⟩
            ⟨.stay, by simp [upd4W, upd3W, upd2W, upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) .n3_initA0 cfg'
          (Or.inr (Or.inl rfl)) hpc' hv' hCore_next (by simp [n3Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_rewind, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [hhome, ↓reduceIte]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_rewind _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hhome, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore
            ⟨if (cfg.tape (.inr .inp)).view 0 = .blank then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨if (cfg.tape (.inr .wA)).view 0 = .mark then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨if (cfg.tape (.inr .wB)).view 0 = .mark then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨if (cfg.tape (.inr .wP)).view 0 = .mark then .stay else .left, by simp [upd4W, upd3W, upd2W, upd1W, stepMove]⟩
            ⟨.stay, by simp [upd4W, upd3W, upd2W, upd1W]⟩
        have hpos' : (cfg'.tape (.inr .inp)).pos + 1 = (cfg.tape (.inr .inp)).pos + 1 +
              (if (cfg.tape (.inr .inp)).pos = -1 then 0 else -1) ∧
            (cfg'.tape (.inr .wA)).pos = (cfg.tape (.inr .wA)).pos +
              (if (cfg.tape (.inr .wA)).pos = 0 then 0 else -1) ∧
            (cfg'.tape (.inr .wB)).pos = (cfg.tape (.inr .wB)).pos +
              (if (cfg.tape (.inr .wB)).pos = 0 then 0 else -1) ∧
            (cfg'.tape (.inr .wP)).pos = (cfg.tape (.inr .wP)).pos +
              (if (cfg.tape (.inr .wP)).pos = 0 then 0 else -1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hhome, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hI_iff]
            by_cases h : (cfg.tape (.inr .inp)).pos = -1 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hA_iff]
            by_cases h : (cfg.tape (.inr .wA)).pos = 0 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hB_iff]
            by_cases h : (cfg.tape (.inr .wB)).pos = 0 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
          · dsimp only; simp only [upd4W, upd3W, upd2W, upd1W, stepMove, hP_iff]
            by_cases h : (cfg.tape (.inr .wP)).pos = 0 <;>
              simp [h, TM.Tape.apply, TM.Move.shift]
        have hnot_all : ¬ ((cfg.tape (.inr .inp)).pos = -1 ∧ (cfg.tape (.inr .wA)).pos = 0 ∧
            (cfg.tape (.inr .wB)).pos = 0 ∧ (cfg.tape (.inr .wP)).pos = 0) := by
          intro h; apply hhome; exact ⟨hI_iff.mpr h.1, hA_iff.mpr h.2.1, hB_iff.mpr h.2.2.1, hP_iff.mpr h.2.2.2⟩
        have hdecI_le : ((cfg'.tape (.inr .inp)).pos + 1).toNat ≤ ((cfg.tape (.inr .inp)).pos + 1).toNat := by
          rw [hpos'.1]; split_ifs <;> omega
        have hdecA_le : (cfg'.tape (.inr .wA)).pos.toNat ≤ (cfg.tape (.inr .wA)).pos.toNat := by
          rw [hpos'.2.1]; split_ifs <;> omega
        have hdecB_le : (cfg'.tape (.inr .wB)).pos.toNat ≤ (cfg.tape (.inr .wB)).pos.toNat := by
          rw [hpos'.2.2.1]; split_ifs <;> omega
        have hdecP_le : (cfg'.tape (.inr .wP)).pos.toNat ≤ (cfg.tape (.inr .wP)).pos.toNat := by
          rw [hpos'.2.2.2]; split_ifs <;> omega
        have hdec_lt : ((cfg'.tape (.inr .inp)).pos + 1).toNat < ((cfg.tape (.inr .inp)).pos + 1).toNat ∨
            (cfg'.tape (.inr .wA)).pos.toNat < (cfg.tape (.inr .wA)).pos.toNat ∨
            (cfg'.tape (.inr .wB)).pos.toNat < (cfg.tape (.inr .wB)).pos.toNat ∨
            (cfg'.tape (.inr .wP)).pos.toNat < (cfg.tape (.inr .wP)).pos.toNat := by
          by_cases hI : (cfg.tape (.inr .inp)).pos = -1
          · by_cases hA : (cfg.tape (.inr .wA)).pos = 0
            · by_cases hB : (cfg.tape (.inr .wB)).pos = 0
              · right; right; right
                have hP : (cfg.tape (.inr .wP)).pos ≠ 0 := fun hP => hnot_all ⟨hI, hA, hB, hP⟩
                rw [hpos'.2.2.2]; simp only [hP, ↓reduceIte]; omega
              · right; right; left; rw [hpos'.2.2.1]; simp only [hB, ↓reduceIte]; omega
            · right; left; rw [hpos'.2.1]; simp only [hA, ↓reduceIte]; omega
          · left; rw [hpos'.1]; simp only [hI, ↓reduceIte]; omega
        have hdec : n3Measure M_SQ n .n3_rewind cfg' < n3Measure M_SQ n .n3_rewind cfg := by
          simp only [n3Measure]
          rcases hdec_lt with h | h | h | h <;> omega
        have hrec := ih (fun t => coins (t + 1)) .n3_rewind cfg' (Or.inl rfl) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .n3_initA0
      rcases hv with ⟨g', hCore', _⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
          some (.inr .n3_initA1, ops) := by rw [hpc]; exact ⟨_, rfl⟩
      rcases hstep_all .n3_initA1 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
      have hCore_next : PostCore M_SQ x y g cfg' := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      have hrec := ih (fun t => coins (t + 1)) .n3_initA1 cfg'
        (Or.inr (Or.inr (Or.inl rfl))) hpc' hv' hCore_next (by simp [n3Measure] at hm ⊢; omega)
      rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
      exact ⟨t + 1, cfgFin, by simp [n3Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
        hpcFin, hCoreFin, hvFin⟩
    · -- .n3_initA1
      rcases hv with ⟨g', hCore', _, _, _, _, _, hwA, _⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
          some (.inr .n3_copyA, ops) := by rw [hpc]; exact ⟨_, rfl⟩
      rcases hstep_all .n3_copyA _ hrule with ⟨cfg', hadv, hpc', hv'⟩
      have hCore_next : PostCore M_SQ x y g cfg' := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
      have hA' : (cfg'.tape (.inr .wA)).pos = 1 := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwA]
      have hrec := ih (fun t => coins (t + 1)) .n3_copyA cfg'
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc' hv' hCore_next
        (by simp [n3Measure, hA'] at hm ⊢; omega)
      rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
      exact ⟨t + 1, cfgFin, by simp [n3Measure, hA'] at ht ⊢; omega, machine_run_step_add hadv hrun',
        hpcFin, hCoreFin, hvFin⟩
    · -- .n3_copyA
      rcases hv with ⟨g', hCore', hOut, hBanks, hS, hwI, hwP, hwT, k, hk, hwA, hwB, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hk2n : k < 2 * n
      · have hak : k < g.aBits.length := by rw [g.ha]; exact hk2n
        have hviewA : (cfg.tape (.inr .wA)).view 0 = .bit g.aBits[k] := by
          rw [tapeAt_map_bit_view (postCore_wA_tapeAt hCore hwA)]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; refine ⟨by omega, ?_⟩; rw [g.ha]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_copyA, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewA]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_copyA _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewA] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
            ⟨.right, by simp [upd3W, upd2W, upd1W, stepMove, hviewA]⟩
            ⟨.right, by simp [upd3W, upd2W, upd1W, stepMove]⟩
            ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩ ⟨.stay, by simp [upd3W, upd2W, upd1W]⟩
        have hA' : (cfg'.tape (.inr .wA)).pos = 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewA] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd3W, upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwA]; ring
        have hmeas_lt : n3Measure M_SQ n .n3_copyA cfg' < n3Measure M_SQ n .n3_copyA cfg := by
          simp [n3Measure, hwA, hA']; omega
        have hrec := ih (fun t => coins (t + 1)) .n3_copyA cfg'
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 2 * n := by omega
        subst k
        have hviewA : (cfg.tape (.inr .wA)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_wA_tapeAt hCore hwA) (by simp [g.ha])
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_addB false), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewA]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_addB false) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewA] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.left, by simp [upd2W, upd1W, stepMove]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩
        have hB' : (cfg'.tape (.inr .wB)).pos = 2 * n := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewA] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwB]
        have hrec := ih (fun t => coins (t + 1)) (.n3_addB false) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩))))) hpc' hv' hCore_next
          (by simp [n3Measure, hwA, hB'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hwA, hB'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_addB c
      rcases hv with ⟨g', hCore', hOut, hBanks, hS, hwI, hwP, hwT, k, acc, hk, hacc_len,
        hacc_pref, hinv, hwB, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hk0 : 0 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'_lt : k' < 2 * n := by omega
        have hbk : k' < g.bBits.length := by rw [g.hb]; exact hk'_lt
        have ha_acc : acc[k' + 2]'(by omega) = g.aBits[k']'(by rw [g.ha]; exact hk'_lt) := by
          have hq := congrArg (fun l : List Bool => l[k' + 2]?) hacc_pref
          have hpref_len : ([false, false] ++ g.aBits.take (k' + 1)).length = k' + 3 := by
            simp [List.length_take, g.ha]; omega
          have hlt : k' + 2 < k' + 1 + 2 := by omega
          rw [List.getElem?_take] at hq; simp only [hlt, ↓reduceIte] at hq
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [hpref_len]; omega)] at hq
          simpa [List.getElem_take] using Option.some.inj hq
        have hviewB : (cfg.tape (.inr .wB)).view 0 = .bit g.bBits[k'] := by
          rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore hwB)]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by rw [Int.toNat_natCast]; omega))
          · exfalso; apply h1; exact ⟨by omega, hbk⟩
        have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit (g.aBits[k']'(by rw [g.ha]; exact hk'_lt)) := by
          rw [tapeAt_map_bit_view hS2]
          split_ifs with h0 h1
          · exfalso; omega
          · congr 1
            have hpos : (1 + ((k' + 1 : ℕ) : ℤ) + 1).toNat - 1 = k' + 2 := by
              rw [show (1 + ((k' + 1 : ℕ) : ℤ) + 1) = ((k' + 3 : ℕ) : ℤ) by push_cast; ring,
                Int.toNat_natCast]; omega
            exact (list_getElem_congr_val hpos).trans ha_acc
          · exfalso; apply h1; refine ⟨by omega, ?_⟩
            rw [show (1 + ((k' + 1 : ℕ) : ℤ) + 1) = ((k' + 3 : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast, hacc_len]; omega
        let c' := maj3 (g.aBits[k']'(by rw [g.ha]; exact hk'_lt)) g.bBits[k'] c
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_addB c'), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewB, hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_addB c') _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewB, hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.left, by simp [upd2W, upd1W, stepMove, hviewB]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩
        have hB' : (cfg'.tape (.inr .wB)).pos = k' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewB, hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwB]
        have hmeas_lt : n3Measure M_SQ n (.n3_addB c') cfg' < n3Measure M_SQ n (.n3_addB c) cfg := by
          simp [n3Measure, hwB, hB']
        have hrec := ih (fun t => coins (t + 1)) (.n3_addB c') cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', rfl⟩))))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 0 := by omega
        subst k
        have hviewB : (cfg.tape (.inr .wB)).view 0 = .mark := by
          rw [tapeAt_map_bit_view (postCore_wB_tapeAt hCore hwB)]; simp
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_seek2P, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewB]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_seek2P _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewB] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hP' : (cfg'.tape (.inr .wP)).pos = 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewB] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwP]
        have hrec := ih (fun t => coins (t + 1)) .n3_seek2P cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc' hv' hCore_next
          (by simp [n3Measure, hwB, hP'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hwB, hP'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_seek2P
      rcases hv with ⟨g', hCore', hOut, hBanks, hS, hwI, hwT, k, sumB, hk, hsb_len, hsb_head,
        hsb_val, hwP, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hk2n : k < 2 * n
      · have hpk : k < g.pBits.length := by rw [g.hp]; exact hk2n
        have hviewP : (cfg.tape (.inr .wP)).view 0 = .bit g.pBits[k] := by
          rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP)]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; refine ⟨by omega, ?_⟩; rw [g.hp]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_seek2P, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewP]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_seek2P _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.right, by simp [upd2W, upd1W, stepMove, hviewP]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩
        have hP' : (cfg'.tape (.inr .wP)).pos = 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]; ring
        have hmeas_lt : n3Measure M_SQ n .n3_seek2P cfg' < n3Measure M_SQ n .n3_seek2P cfg := by
          simp [n3Measure, hwP, hP']; omega
        have hrec := ih (fun t => coins (t + 1)) .n3_seek2P cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 2 * n := by omega
        subst k
        have hviewP : (cfg.tape (.inr .wP)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_wP_tapeAt hCore hwP) (by simp [g.hp])
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_add2P false), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewP]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_add2P false) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.left, by simp [upd2W, upd1W, stepMove, hviewP]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩
        have hP' : (cfg'.tape (.inr .wP)).pos = 2 * n := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]
        have hrec := ih (fun t => coins (t + 1)) (.n3_add2P false) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩))))))) hpc' hv' hCore_next
          (by simp [n3Measure, hwP, hP'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hwP, hP'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_add2P c
      rcases hv with ⟨g', hCore', hOut, hBanks, hS, hwI, hwT, k, sumB, acc, hk, hsb_len,
        hsb_head, hsb_val, hacc_len, hacc_pref, hinv, hwP, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hk0 : 0 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'_lt : k' < 2 * n := by omega
        have hpk : k' < g.pBits.length := by rw [g.hp]; exact hk'_lt
        have hsb_k : sumB[k' + 1]'(by omega) = acc[k' + 1]'(by omega) := by
          have hq := congrArg (fun l : List Bool => l[k' + 1]?) hacc_pref
          have hlt : k' + 1 < k' + 1 + 1 := by omega
          rw [List.getElem?_take] at hq; simp only [hlt, ↓reduceIte] at hq
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp; omega)] at hq
          simpa [List.getElem_take] using (Option.some.inj hq).symm
        have hviewP : (cfg.tape (.inr .wP)).view 0 = .bit g.pBits[k'] := by
          rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP)]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by rw [Int.toNat_natCast]; omega))
          · exfalso; apply h1; exact ⟨by omega, hpk⟩
        have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit (sumB[k' + 1]'(by omega)) := by
          rw [tapeAt_map_bit_view hS2]
          split_ifs with h0 h1
          · exfalso; omega
          · congr 1
            have hpos : (1 + ((k' + 1 : ℕ) : ℤ)).toNat - 1 = k' + 1 := by
              rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
                Int.toNat_natCast]; omega
            exact (list_getElem_congr_val hpos).trans hsb_k.symm
          · exfalso; apply h1; refine ⟨by omega, ?_⟩
            rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast, hacc_len]; omega
        let c' := maj3 (sumB[k' + 1]'(by omega)) g.pBits[k'] c
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_add2P c'), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewP, hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_add2P c') _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP, hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.left, by simp [upd2W, upd1W, stepMove, hviewP]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩
        have hP' : (cfg'.tape (.inr .wP)).pos = k' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP, hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwP]
        have hmeas_lt : n3Measure M_SQ n (.n3_add2P c') cfg' < n3Measure M_SQ n (.n3_add2P c) cfg := by
          simp [n3Measure, hwP, hP']
        have hrec := ih (fun t => coins (t + 1)) (.n3_add2P c') cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', rfl⟩)))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 0 := by omega
        subst k
        have hviewP : (cfg.tape (.inr .wP)).view 0 = .mark := by
          rw [tapeAt_map_bit_view (postCore_wP_tapeAt hCore hwP)]; simp
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_writeScratchZeros 6), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewP]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_writeScratchZeros 6) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewP] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.n3_writeScratchZeros 6) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨6, rfl⟩))))))))
          hpc' hv' hCore_next (by simp [n3Measure, hwP] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hwP] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_writeScratchZeros rem
      rcases hv with ⟨g', hCore', hOut, hBanks, hwI, hwT, hrem, hS, sumAB, hsum_len, hsum_val, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_copySumAB, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_copySumAB _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr .n3_copySumAB, tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hS2' : (cfg'.tape (.inr .wScratch2)).pos = 1 := by rw [hcfg_eq]; exact hS2.1
        have hrec := ih (fun t => coins (t + 1)) .n3_copySumAB cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
          hpc' hv' hCore_next (by simp [n3Measure, hS2'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hS2'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_writeScratchZeros ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_writeScratchZeros ⟨rem.val - 1, by omega⟩) _ hrule with
          ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.n3_writeScratchZeros ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rem.val - 1, by omega⟩, rfl⟩))))))))
          hpc' hv' hCore_next (by simp [n3Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_copySumAB
      rcases hv with ⟨g', hCore', hOut, hBanks, hwI, hwT, sumAB, k, hsum_len, hsum_val, hk, hS2, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hks : k < 2 * n + 2
      · have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit (sumAB[k]'(by omega)) := by
          rw [tapeAt_map_bit_view hS2]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; refine ⟨by omega, ?_⟩; rw [hsum_len]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_copySumAB, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_copySumAB _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hS2' : (cfg'.tape (.inr .wScratch2)).pos = 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hS2.1]; ring
        have hmeas_lt : n3Measure M_SQ n .n3_copySumAB cfg' < n3Measure M_SQ n .n3_copySumAB cfg := by
          simp [n3Measure, hS2.1, hS2']; omega
        have hrec := ih (fun t => coins (t + 1)) .n3_copySumAB cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 2 * n + 2 := by omega
        subst k
        have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .blank :=
          tapeAt_view_zero_of_ge hS2 (by simp [hsum_len])
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_erase2, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_erase2 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hS2' : (cfg'.tape (.inr .wScratch2)).pos = 2 * n + 2 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hS2.1]
        have hrec := ih (fun t => coins (t + 1)) .n3_erase2 cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
          hpc' hv' hCore_next (by simp [n3Measure, hS2.1, hS2'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hS2.1, hS2'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_erase2
      rcases hv with ⟨g', hCore', hOut, hBanks, hwI, hwT, sumAB, s2Tail, hsum_len, hsum_val, hS, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      cases htail : s2Tail using List.reverseRecOn with
      | nil =>
        have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .mark := by
          rw [tapeAt_map_bit_view hS2]; simp [htail]
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_gap 2), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_gap 2) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.n3_gap 2) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, rfl⟩)))))))))))
          hpc' hv' hCore_next (by simp [n3Measure, hS2.1, htail] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hS2.1, htail] at ht ⊢; omega,
          machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      | append_singleton pref b _ =>
        have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit b := by
          rw [tapeAt_map_bit_view hS2]
          split_ifs with h0 h1
          · exfalso; simp [htail] at h0; omega
          · congr 1; simp [htail]
          · exfalso; apply h1; simp [htail]
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_erase2, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_erase2 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hS2' : (cfg'.tape (.inr .wScratch2)).pos = pref.length := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, writeLeft, TM.Tape.apply, TM.Move.shift, hS2.1, htail]
        have hmeas_lt : n3Measure M_SQ n .n3_erase2 cfg' < n3Measure M_SQ n .n3_erase2 cfg := by
          simp [n3Measure, hS2.1, htail, hS2']
        have hrec := ih (fun t => coins (t + 1)) .n3_erase2 cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .n3_gap rem
      rcases hv with ⟨g', hCore', hOut, hBanks, hwI, hwT, hrem, hS2, sumAB, hsum_len, hsum_val, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_copyX2, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_copyX2 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = 0 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stayAll, tape_apply_stay_self, hwI]
        have hrec := ih (fun t => coins (t + 1)) .n3_copyX2 cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
          hpc' hv' hCore_next (by simp [n3Measure, hI'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hI'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_gap ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_gap ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.n3_gap ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rem.val - 1, by omega⟩, rfl⟩)))))))))))
          hpc' hv' hCore_next (by simp [n3Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_copyX2
      rcases hv with ⟨g', hCore', hOut, hBanks, hwT, sumAB, hsum_len, hsum_val, hS, k, hk, hwI, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hkn : k < n
      · have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k, hkn⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          have h1 : 0 ≤ (k : ℤ) ∧ (k : ℤ).toNat < n := ⟨Int.natCast_nonneg k, by simpa using hkn⟩
          simp only [h1]; rfl
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_copyX2, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_copyX2 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = k + 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]
        have hmeas_lt : n3Measure M_SQ n .n3_copyX2 cfg' < n3Measure M_SQ n .n3_copyX2 cfg := by
          simp [n3Measure, hwI, hI']; omega
        have hrec := ih (fun t => coins (t + 1)) .n3_copyX2 cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = n := by omega
        subst k
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .sep := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          split_ifs with h1 hsep h2 <;> first | rfl | (exfalso; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_seekY2, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_seekY2 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = n + 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]
        have hrec := ih (fun t => coins (t + 1)) .n3_seekY2 cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
          hpc' hv' hCore_next (by simp [n3Measure, hwI, hI'] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hwI, hI'] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_seekY2
      rcases hv with ⟨g', hCore', hOut, hBanks, hwT, sumAB, hsum_len, hsum_val, hS, hS2, k, hk, hwI⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      by_cases hkn : k < n
      · have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k, hkn⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          split_ifs with h1 hsep h2
          · exfalso; omega
          · exfalso; omega
          · congr 1; congr 1; apply Fin.ext; dsimp only
            rw [show (n : ℤ) + 1 + k = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
            omega
          · exfalso; apply h2
            rw [show (n : ℤ) + 1 + k = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
            exact ⟨by omega, by omega⟩
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_seekY2, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_seekY2 _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = n + 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : n3Measure M_SQ n .n3_seekY2 cfg' < n3Measure M_SQ n .n3_seekY2 cfg := by
          simp only [n3Measure, hwI, hI']
          rw [show (n : ℤ) + 1 + k = ((n + 1 + k : ℕ) : ℤ) by push_cast; ring,
            show (n : ℤ) + 1 + ((k : ℤ) + 1) = ((n + 1 + (k + 1) : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) .n3_seekY2 cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = n := by omega
        subst k
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_inp_tapeAt hCore hwI) (by simp [inpList, List.length_ofFn]; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_addY false), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_addY false) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = n + n := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : n3Measure M_SQ n (.n3_addY false) cfg' < n3Measure M_SQ n .n3_seekY2 cfg := by
          simp only [n3Measure, hwI, hI']
          rw [show (n : ℤ) + 1 + n = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
            show (n : ℤ) + n = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) (.n3_addY false) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨false, rfl⟩))))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .n3_addY c
      rcases hv with ⟨g', hCore', hOut, hBanks, hwT, sumAB, hsum_len, hsum_val, hS,
        k, acc, hk, hacc_len, hacc_pref, hinv, hwI, hS2⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      by_cases hk0 : 0 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'_lt : k' < n := by omega
        have hx_acc : acc[k' + 1]'(by omega) = x ⟨k', hk'_lt⟩ := by
          have hq := congrArg (fun l : List Bool => l[k' + 1]?) hacc_pref
          have hlt : k' + 1 < k' + 1 + 1 := by omega
          rw [List.getElem?_take] at hq; simp only [hlt, ↓reduceIte] at hq
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by simp; omega)] at hq
          simpa [List.getElem_take] using Option.some.inj hq
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (y ⟨k', hk'_lt⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          split_ifs with h1 hsep h2
          · exfalso; omega
          · exfalso; omega
          · congr 1; congr 1; apply Fin.ext; dsimp only
            rw [show (n : ℤ) + ((k' + 1 : ℕ) : ℤ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]
            omega
          · exfalso; apply h2
            rw [show (n : ℤ) + ((k' + 1 : ℕ) : ℤ) = ((n + 1 + k' : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]
            exact ⟨by omega, by omega⟩
        have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit (x ⟨k', hk'_lt⟩) := by
          rw [tapeAt_map_bit_view hS2]
          split_ifs with h0 h1
          · exfalso; omega
          · congr 1
            have hpos : (1 + ((k' + 1 : ℕ) : ℤ)).toNat - 1 = k' + 1 := by
              rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
                Int.toNat_natCast]; omega
            exact (list_getElem_congr_val hpos).trans hx_acc
          · exfalso; apply h1; refine ⟨by omega, ?_⟩
            rw [show (1 + ((k' + 1 : ℕ) : ℤ)) = ((k' + 2 : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast, hacc_len]; omega
        let c' := maj3 (x ⟨k', hk'_lt⟩) (y ⟨k', hk'_lt⟩) c
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_addY c'), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI, hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_addY c') _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI, hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = n + k' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI, hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : n3Measure M_SQ n (.n3_addY c') cfg' < n3Measure M_SQ n (.n3_addY c) cfg := by
          simp only [n3Measure, hwI, hI']
          rw [show (n : ℤ) + ((k' + 1 : ℕ) : ℤ) = ((n + k' + 1 : ℕ) : ℤ) by push_cast; ring,
            show (n : ℤ) + (k' : ℤ) = ((n + k' : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) (.n3_addY c') cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', rfl⟩))))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 0 := by omega
        subst k
        have hwIn : (cfg.tape (.inr .inp)).pos = n := by simpa using hwI
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .sep := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwIn)]
          split_ifs with h1 hsep h2 <;> first | rfl | (exfalso; omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_copyXY, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_copyXY _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hS2' : (cfg'.tape (.inr .wScratch2)).pos = 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, writeStay, TM.Tape.apply, TM.Move.shift, hS2.1]
        have hmeas_lt : n3Measure M_SQ n .n3_copyXY cfg' < n3Measure M_SQ n (.n3_addY c) cfg := by
          simp only [n3Measure, hwIn, hS2']
          rw [Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) .n3_copyXY cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .n3_copyXY
      rcases hv with ⟨g', hCore', hOut, hBanks, hwT, hwI, sumAB, sumXY, k, hsumAB_len,
        hsumXY_len, hsumAB_val, hsumXY_val, hk, hS2, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases hkn : k < n + 1
      · have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .bit (sumXY[k]'(by omega)) := by
          rw [tapeAt_map_bit_view hS2]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; refine ⟨by omega, ?_⟩; rw [hsumXY_len]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_copyXY, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_copyXY _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hS2' : (cfg'.tape (.inr .wScratch2)).pos = 1 + (k + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hS2.1]; ring
        have hmeas_lt : n3Measure M_SQ n .n3_copyXY cfg' < n3Measure M_SQ n .n3_copyXY cfg := by
          simp [n3Measure, hS2.1, hS2']; omega
        have hrec := ih (fun t => coins (t + 1)) .n3_copyXY cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = n + 1 := by omega
        subst k
        have hviewS2 : (cfg.tape (.inr .wScratch2)).view 0 = .blank :=
          tapeAt_view_zero_of_ge hS2 (by simp [hsumXY_len])
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_padK, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS2]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_padK _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr .n3_padK, tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS2] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hI' : (cfg'.tape (.inr .inp)).pos = (n : ℤ) - 1 := by rw [hcfg_eq]; exact hwI
        have hmeas_lt : n3Measure M_SQ n .n3_padK cfg' < n3Measure M_SQ n .n3_copyXY cfg := by
          simp [n3Measure, hI', hS2.1]; omega
        have hrec := ih (fun t => coins (t + 1)) .n3_padK cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
    · -- .n3_padK
      rcases hv with ⟨g', hCore', hOut, hBanks, hwT, hwS2, sumAB, sumXY, k, hsumAB_len,
        hsumXY_len, hsumAB_val, hsumXY_val, hk, hwI, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      have hn := hCore.hn
      by_cases hk0 : 0 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .bit (x ⟨k', by omega⟩) := by
          rw [tapeAt_inp_view (postCore_inp_tapeAt hCore hwI)]
          have hpos : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by push_cast; ring
          have h1 : 0 ≤ ((k' + 1 : ℕ) : ℤ) - 1 ∧ (((k' + 1 : ℕ) : ℤ) - 1).toNat < n := by
            rw [hpos]; exact ⟨Int.natCast_nonneg k', by simp; omega⟩
          simp only [h1]
          exact congrArg MulAlpha.bit (congrArg x (Fin.ext (by dsimp only; rw [hpos]; omega)))
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr .n3_padK, ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all .n3_padK _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.left, by simp [upd2W, upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
            ⟨.stay, by simp [upd2W, upd1W]⟩ ⟨.stay, by simp [upd2W, upd1W]⟩
        have hI' : (cfg'.tape (.inr .inp)).pos = (k' : ℤ) - 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd2W, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwI]; ring
        have hmeas_lt : n3Measure M_SQ n .n3_padK cfg' < n3Measure M_SQ n .n3_padK cfg := by
          simp [n3Measure, hwI, hI']
        have hrec := ih (fun t => coins (t + 1)) .n3_padK cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
          hpc' hv' hCore_next (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hpcFin, hCoreFin, hvFin⟩
      · have hk_eq : k = 0 := by omega
        subst k
        have hviewI : (cfg.tape (.inr .inp)).view 0 = .blank :=
          tapeAt_view_zero_of_neg (postCore_inp_tapeAt hCore hwI) (by omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_tail 4), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewI]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_tail 4) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewI] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.right, by simp [upd1W, stepMove, hviewI]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.n3_tail 4) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨4, rfl⟩))))))))))))))))
          hpc' hv' hCore_next (by simp [n3Measure, hwI] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure, hwI] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩
    · -- .n3_tail rem
      rcases hv with ⟨g', hCore', hOut, hBanks, hwT, hwI, hwS2, hrem, sumAB, sumXY,
        hsumAB_len, hsumXY_len, hsumAB_val, hsumXY_val, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'
      by_cases h0 : rem.val = 0
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.chooseK0 2), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.chooseK0 2) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        exact ⟨1, cfg', by simp [n3Measure], hadv, hpc', hCore_next, hv'⟩
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) =
            some (.inr (.n3_tail ⟨rem.val - 1, by omega⟩), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [h0, ↓reduceDIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.n3_tail ⟨rem.val - 1, by omega⟩) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [h0, ↓reduceDIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hrec := ih (fun t => coins (t + 1)) (.n3_tail ⟨rem.val - 1, by omega⟩) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨rem.val - 1, by omega⟩, rfl⟩))))))))))))))))
          hpc' hv' hCore_next (by simp [n3Measure] at hm ⊢; omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hpcFin, hCoreFin, hvFin⟩
        exact ⟨t + 1, cfgFin, by simp [n3Measure] at ht ⊢; omega, machine_run_step_add hadv hrun',
          hpcFin, hCoreFin, hvFin⟩

def choosePadBools (k0 : ℕ) : Bool × Bool :=
  if k0 = 2 then (false, false) else if k0 = 3 then (true, false) else (true, true)

def choosePadFactor (k0 : ℕ) : PadFactor :=
  if k0 = 2 then .f4 else if k0 = 3 then .f9 else .f25

lemma choosePadFactor_val {k0 : ℕ} (hk0 : k0 = 2 ∨ k0 = 3 ∨ k0 = 5) :
    (choosePadFactor k0).val = k0 ^ 2 := by
  rcases hk0 with rfl | rfl | rfl <;> simp [choosePadFactor, PadFactor.val]

lemma stage_chooseK (M_SQ : SquareDecider) (hSound : M_SQ.Sound)
    {n : ℕ} (x y : Word n) (g : GuessData n) (i : Fin 3) (k0 : ℕ)
    (hk0 : k0 = 2 ∨ k0 = 3 ∨ k0 = 5) (d : Fin 10) (defaultSQ : M_SQ.Choice)
    (cfg : Config (M_mul M_SQ))
    (hpc : cfg.pc = .inr (.chooseK0 i))
    (hv : ValidCtrlCfg M_SQ x y (.chooseK0 i) cfg)
    (hCore : PostCore M_SQ x y g cfg) :
    let (b0, b1) := choosePadBools k0
    let coins := fun t => if t = 0 then (b0, d, defaultSQ) else (b1, d, defaultSQ)
    ∃ cfg',
      run (M_mul M_SQ) coins cfg 2 = some cfg' ∧
      cfg'.pc = .inr (.mulCarry i (choosePadFactor k0) 0) ∧
      PostCore M_SQ x y g cfg' ∧
      ValidCtrlCfg M_SQ x y (.mulCarry i (choosePadFactor k0) 0) cfg' := by
  dsimp only
  let b0 := (choosePadBools k0).1
  let b1 := (choosePadBools k0).2
  have hv_cfg : ValidCfg M_SQ x y cfg := by simpa [ValidCfg, hpc] using hv
  let c1 : Config (M_mul M_SQ) := ⟨.inr (.chooseK1 i b0), cfg.tape⟩
  have h01 : TM.advance ((M_mul M_SQ).rule (b0, d, defaultSQ)) cfg = some c1 := by
    dsimp only [TM.advance]; rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]
    exact congrArg some (config_stayAll_eq _ _)
  have hv1 : ValidCtrlCfg M_SQ x y (.chooseK1 i b0) c1 := by
    simpa [ValidCfg] using validCfg_step M_SQ hSound x y (b0, d, defaultSQ) hv_cfg h01
  have hCore1 : PostCore M_SQ x y g c1 := postCore_with_pc hCore
  have hf_eq : (if !b0 then PadFactor.f4 else if !b1 then PadFactor.f9 else PadFactor.f25) =
      choosePadFactor k0 := by
    rcases hk0 with rfl | rfl | rfl <;> rfl
  let ops2 := upd1W .wScratch (stepMove ((c1.tape (.inr .wScratch)).view 0) .left)
    (fun r => (c1.tape r).view 0)
  let c2 : Config (M_mul M_SQ) := ⟨.inr (.mulCarry i (choosePadFactor k0) 0),
    fun r => (c1.tape r).apply (ops2 r)⟩
  have h12 : TM.advance ((M_mul M_SQ).rule (b1, d, defaultSQ)) c1 = some c2 := by
    dsimp only [TM.advance]
    change Option.map _ (mulRule M_SQ (b1, d, defaultSQ) (.inr (.chooseK1 i b0)) _) = some c2
    dsimp only [mulRule, ctrlRule]
    rw [hf_eq]
    rfl
  have hv2 : ValidCtrlCfg M_SQ x y (.mulCarry i (choosePadFactor k0) 0) c2 := by
    have hv1_cfg : ValidCfg M_SQ x y c1 := by simpa [ValidCfg] using hv1
    simpa [ValidCfg] using validCfg_step M_SQ hSound x y (b1, d, defaultSQ) hv1_cfg h12
  have hCore2 : PostCore M_SQ x y g c2 :=
    postCore_preserve hCore1 ⟨.stay, by simp [ops2, upd1W]⟩ ⟨.stay, by simp [ops2, upd1W]⟩
      ⟨.stay, by simp [ops2, upd1W]⟩ ⟨.stay, by simp [ops2, upd1W]⟩ ⟨.stay, by simp [ops2, upd1W]⟩
  refine ⟨c2, ?_, rfl, hCore2, hv2⟩
  rw [show (2 : ℕ) = 1 + 1 by rfl, machine_run_add]
  have hr1 : run (M_mul M_SQ) (fun t => if t = 0 then (b0, d, defaultSQ) else (b1, d, defaultSQ)) cfg 1 = some c1 := by
    simpa [run] using h01
  rw [hr1, Option.bind_some]
  simpa [run] using h12

def mulPadMeasure (M_SQ : SquareDecider) (n L : ℕ) (i : Fin 3) (q : CtrlState)
    (cfg : Config (M_mul M_SQ)) : ℕ :=
  match q with
  | .mulCarry _ _ _ => 12 * n + 5 * L + 60 + (cfg.tape (.inr .wScratch)).pos.toNat
  | .stripZeros _ => 8 * n + 5 * L + 40 + (4 * n + 17 - (cfg.tape (.inr .wScratch)).pos.toNat)
  | .rewindTarget _ => 8 * n + 4 * L + 35 + ((cfg.tape (.inr .wTarget)).pos + 1).toNat
  | .rewindTarget1 _ => 8 * n + 4 * L + 30
  | .copyToSQ _ => 4 * n + 4 * L + 10 + (4 * n + 17 - ((cfg.tape (.inr .wTarget)).pos.toNat - 1))
  | .padZeros _ => 2 * L + 4 + 2 * (1 + L - (cfg.tape (.inr .wTarget)).pos.toNat)
  | .padZerosOdd _ => 2 * L + 4 + 2 * (1 + L - (cfg.tape (.inr .wTarget)).pos.toNat) + 1
  | .padZerosEven _ => 2 * L + 4 + 2 * (1 + L - (cfg.tape (.inr .wTarget)).pos.toNat) + 2
  | .cleanupSQ _ => ((cfg.tape (.inl (i, M_SQ.input))).pos + 1).toNat + (cfg.tape (.inr .wScratch)).pos.toNat + 1
  | _ => 0

def IsMulPadLoopState (i : Fin 3) (q : CtrlState) : Prop :=
  (∃ f c, q = .mulCarry i f c) ∨ q = .stripZeros i ∨ q = .rewindTarget i ∨
  q = .rewindTarget1 i ∨ q = .copyToSQ i ∨ q = .padZeros i ∨ q = .padZerosOdd i ∨
  q = .padZerosEven i ∨ q = .cleanupSQ i

def MulPadExtra (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (i : Fin 3) (k0 : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)) : Prop :=
  match q with
  | .mulCarry _ f _ => f.val = k0 ^ 2
  | .stripZeros _ | .rewindTarget _ | .rewindTarget1 _ | .copyToSQ _
  | .padZeros _ | .padZerosOdd _ | .padZerosEven _ =>
    ∃ sMul_fix : List Bool, bitValue sMul_fix = k0 ^ 2 * NVal x y g i ∧
      TM.whole .blank (.mark :: sMul_fix.map .bit) (cfg.tape (.inr .wScratch))
  | _ => True

def MulPadExit (M_SQ : SquareDecider) {n : ℕ} (x y : Word n) (g : GuessData n)
    (i : Fin 3) (cfg : Config (M_mul M_SQ)) : Prop :=
  if i = 0 then
    cfg.pc = .inr .prepN2_seekY ∧ PostCore M_SQ x y g cfg ∧ ValidCtrlCfg M_SQ x y .prepN2_seekY cfg
  else if i = 1 then
    cfg.pc = .inr .n3_rewind ∧ PostCore M_SQ x y g cfg ∧ ValidCtrlCfg M_SQ x y .n3_rewind cfg
  else
    cfg.pc = .inl (0, M_SQ.start) ∧ OutDone M_SQ g cfg ∧
      ∀ j : Fin 3, BankReady M_SQ (NVal x y g j) (10 * n + g.d) (fun t => cfg.tape (.inl (j, t)))

lemma binPos_mul_two_pow_length {M m : ℕ} (hM : 1 ≤ M) :
    (binPos (M * 2 ^ (2 * m))).length = (binPos M).length + 2 * m := by
  have hw := binPos M ++ List.replicate (2 * m) false
  have hhead : (binPos M ++ List.replicate (2 * m) false).head? = some true := by
    have h1 := binPos_head_true hM
    cases hbp : binPos M with
    | nil => simp [hbp] at h1
    | cons b bs => simp only [hbp, List.head?_cons] at h1 ⊢; exact h1
  have hval : bitValue (binPos M ++ List.replicate (2 * m) false) = M * 2 ^ (2 * m) := by
    simp [bitValue_append, bitValue_replicate_false, bitValue_binPos]
  have hpos : 0 < bitValue (binPos M ++ List.replicate (2 * m) false) := by rw [hval]; positivity
  have hstrip := stripLeadingZeros_eq_binPos hpos
  have hdrop : (binPos M ++ List.replicate (2 * m) false).dropWhile (fun b => !b) =
      binPos M ++ List.replicate (2 * m) false := by
    cases hbp : binPos M ++ List.replicate (2 * m) false with
    | nil => simp [hbp] at hhead
    | cons b bs =>
      simp only [hbp, List.head?_cons, Option.some.injEq] at hhead
      subst hhead; simp
  rw [hdrop, hval] at hstrip
  rw [← hstrip]
  simp

lemma stage_mulPad_loop (M_SQ : SquareDecider) (hSound : M_SQ.Sound)
    {n : ℕ} (hn3 : 3 ≤ n) (x y : Word n) (g : GuessData n) (i : Fin 3)
    (k0 m_target : ℕ) (hk0 : 0 < k0)
    (hm_len : (binPos (k0 ^ 2 * 2 ^ (2 * m_target) * NVal x y g i)).length = 10 * n + g.d)
    (coins : ℕ → MulChoice M_SQ.Choice) :
    ∀ (m : ℕ) (q : CtrlState) (cfg : Config (M_mul M_SQ)),
      IsMulPadLoopState i q →
      cfg.pc = .inr q →
      ValidCtrlCfg M_SQ x y q cfg →
      PostCore M_SQ x y g cfg →
      MulPadExtra M_SQ x y g i k0 q cfg →
      mulPadMeasure M_SQ n (10 * n + g.d) i q cfg ≤ m →
      ∃ (t : ℕ) (cfg' : Config (M_mul M_SQ)),
        t ≤ mulPadMeasure M_SQ n (10 * n + g.d) i q cfg ∧
        run (M_mul M_SQ) coins cfg t = some cfg' ∧
        MulPadExit M_SQ x y g i cfg' := by
  intro m
  induction m generalizing coins with
  | zero =>
    intro q cfg hq hpc hv hCore hex hm
    exfalso
    rcases hq with ⟨f, c, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mulPadMeasure] at hm
  | succ m ih =>
    intro q cfg hq hpc hv hCore hex hm
    have hv_cfg : ValidCfg M_SQ x y cfg := by simpa [ValidCfg, hpc] using hv
    have hstep_all : ∀ q' ops,
        (M_mul M_SQ).rule (coins 0) cfg.pc (fun i => (cfg.tape i).view 0) = some (.inr q', ops) →
        ∃ cfg', TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' ∧ cfg'.pc = .inr q' ∧
          ValidCtrlCfg M_SQ x y q' cfg' := by
      intro q' ops hrule
      let cfg' : Config (M_mul M_SQ) := ⟨.inr q', fun t => (cfg.tape t).apply (ops t)⟩
      have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
        dsimp only [TM.advance]
        rw [← show (M_mul M_SQ).rule = mulRule M_SQ from rfl, hrule]
        rfl
      have hv' := validCfg_step M_SQ hSound x y (coins 0) hv_cfg hadv
      exact ⟨cfg', hadv, rfl, by simpa [ValidCfg] using hv'⟩
    rcases hq with ⟨f, c, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- .mulCarry i f c
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', hwT, hSQ, sCurr, k, hk, hsc_len, hsc_pref, hinv, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      have hf_eq : f.val = k0 ^ 2 := hex
      by_cases hk0' : 0 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .bit (sOrig[k']'(by omega)) := by
          rw [tapeAt_map_bit_view hS]
          split_ifs with h0 h1
          · exfalso; omega
          · have hck : sCurr[k']'(by omega) = sOrig[k']'(by omega) := by
              have hq := congrArg (fun l : List Bool => l[k']?) hsc_pref
              have hlt : k' < k' + 1 := Nat.lt_succ_self k'
              rw [List.getElem?_take] at hq; simp only [hlt, ↓reduceIte] at hq
              rw [List.getElem?_take] at hq; simp only [hlt, ↓reduceIte] at hq
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
              exact Option.some.inj hq
            exact congrArg MulAlpha.bit ((list_getElem_congr_val (by omega)).trans hck)
          · exfalso; apply h1; rw [hsc_len]; omega
        let v := f.val * (sOrig[k']'(by omega)).toNat + c.val
        have hc' : v / 2 < 25 := by
          cases hf : f <;> cases hb : sOrig[k']'(by omega) <;>
            simp [PadFactor.val, v, hf, hb] <;> omega
        let cNext : Fin 25 := ⟨v / 2, hc'⟩
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.mulCarry i f cNext), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS]; exact ⟨_, rfl⟩
        rcases hstep_all (.mulCarry i f cNext) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hS' : (cfg'.tape (.inr .wScratch)).pos = k' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, writeLeft, TM.Tape.apply, TM.Move.shift, hS.1]
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.mulCarry i f cNext) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.mulCarry i f c) cfg := by
          simp [mulPadMeasure, hS.1, hS']
        have hrec := ih (fun t => coins (t + 1)) (.mulCarry i f cNext) cfg'
          (Or.inl ⟨f, cNext, rfl⟩) hpc' hv' hCore_next hf_eq (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
      · have hk_eq : k = 0 := by omega
        subst k
        have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .mark := by
          rw [tapeAt_map_bit_view hS]; simp
        have hs_ge14 : 14 ≤ sOrig.length := by split_ifs at hs_len <;> omega
        have hs_split : sOrig = List.replicate 6 false ++ sOrig.drop 6 := by
          rw [← hs_take6, List.take_append_drop]
        have hs_lt : bitValue sOrig < 2 ^ (sOrig.length - 6) := by
          conv_lhs => rw [hs_split]
          rw [bitValue_append, bitValue_replicate_false, zero_mul, zero_add]
          have hdl : (sOrig.drop 6).length = sOrig.length - 6 := List.length_drop
          simpa [hdl] using bitValue_lt_two_pow (sOrig.drop 6)
        have hf_le : f.val ≤ 25 := by cases f <;> simp [PadFactor.val]
        have hprod_lt : f.val * bitValue sOrig < 2 ^ sOrig.length := by
          have h1 : f.val * bitValue sOrig < 25 * 2 ^ (sOrig.length - 6) := by nlinarith
          have h2 : 25 * 2 ^ (sOrig.length - 6) < 2 ^ 6 * 2 ^ (sOrig.length - 6) :=
            Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          have h3 : 2 ^ 6 * 2 ^ (sOrig.length - 6) = 2 ^ sOrig.length := by
            rw [← pow_add]; congr 1; omega
          omega
        have hc0 : c.val = 0 := by
          simp only [List.take_zero, bitValue_nil, mul_zero, zero_add, Nat.sub_zero,
            List.drop_zero] at hinv
          by_contra hcne
          have h1 : 1 ≤ c.val := by omega
          have h2 : 2 ^ sOrig.length ≤ c.val * 2 ^ sOrig.length + bitValue sCurr :=
            le_trans (Nat.le_mul_of_pos_left _ h1) (Nat.le_add_right _ _)
          omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.stripZeros i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS]; simp only [hc0, ↓reduceIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.stripZeros i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          simp only [hc0, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hval_curr : bitValue sCurr = k0 ^ 2 * NVal x y g i := by
          simp only [List.take_zero, bitValue_nil, mul_zero, zero_add, hc0, Nat.sub_zero,
            List.drop_zero, zero_mul] at hinv
          rw [← hinv, hf_eq, hs_val]
        have hex' : MulPadExtra M_SQ x y g i k0 (.stripZeros i) cfg' := by
          refine ⟨sCurr, hval_curr, ?_⟩
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          simp only [hc0, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          simpa [upd1W, stepMove, hviewS] using (tapeAt_apply_move hS .right).2
        have hS_pos' : (cfg'.tape (.inr .wScratch)).pos = 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          simp only [hc0, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hS.1]
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.stripZeros i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.mulCarry i f c) cfg := by
          simp [mulPadMeasure, hS.1, hS_pos']; omega
        have hrec := ih (fun t => coins (t + 1)) (.stripZeros i) cfg'
          (Or.inr (Or.inl rfl)) hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .stripZeros i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', hwT, hSQ, sMul, k₀, m_pos, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hall_false, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      rcases hex with ⟨sMul_fix, hfix_val, hfix_whole⟩
      have hs_eq : sMul = sMul_fix := whole_mark_bits_inj hS.2 hfix_whole
      have hm_lt : m_pos ≤ sMul.length := by
        by_contra hgt
        have hm_eq : m_pos = 1 + sMul.length := by omega
        rw [hm_eq, show 1 + sMul.length - 1 = sMul.length by omega, List.take_length] at hall_false
        have hz := bitValue_eq_zero_of_all_not hall_false
        have hpos : 0 < bitValue sMul := by rw [hsm_val]; have := nVal_pos x y g i; positivity
        omega
      have hs_le16 : sOrig.length ≤ 4 * n + 16 := by split_ifs at hs_len <;> omega
      cases hb : sMul[m_pos - 1]'(by omega)
      · have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .bit false := by
          rw [tapeAt_map_bit_view hS]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit ((list_getElem_congr_val (by simp [Int.toNat_natCast])).trans hb)
          · exfalso; apply h1; simp [Int.toNat_natCast]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.stripZeros i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS]; exact ⟨_, rfl⟩
        rcases hstep_all (.stripZeros i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
        have hex' : MulPadExtra M_SQ x y g i k0 (.stripZeros i) cfg' := by
          refine ⟨sMul_fix, hfix_val, ?_⟩
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          simpa [upd1W, stepMove, hviewS] using whole_apply_stepMove hfix_whole .right
        have hS_pos' : (cfg'.tape (.inr .wScratch)).pos = m_pos + 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hS.1]
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.stripZeros i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.stripZeros i) cfg := by
          simp [mulPadMeasure, hS.1, hS_pos']; omega
        have hrec := ih (fun t => coins (t + 1)) (.stripZeros i) cfg'
          (Or.inr (Or.inl rfl)) hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
      · have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .bit true := by
          rw [tapeAt_map_bit_view hS]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit ((list_getElem_congr_val (by simp [Int.toNat_natCast])).trans hb)
          · exfalso; apply h1; simp [Int.toNat_natCast]; omega
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.rewindTarget i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS]; exact ⟨_, rfl⟩
        rcases hstep_all (.rewindTarget i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.left, by simp [upd1W, stepMove]⟩
        have hex' : MulPadExtra M_SQ x y g i k0 (.rewindTarget i) cfg' := by
          refine ⟨sMul_fix, hfix_val, ?_⟩
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          simpa [upd1W, stayAll, tape_apply_stay_self] using hfix_whole
        have hwT' : (cfg'.tape (.inr .wTarget)).pos = 10 * n + g.d := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]; ring
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.rewindTarget i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.stripZeros i) cfg := by
          simp [mulPadMeasure, hS.1, hwT']; omega
        have hrec := ih (fun t => coins (t + 1)) (.rewindTarget i) cfg'
          (Or.inr (Or.inr (Or.inl rfl))) hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .rewindTarget i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', hSQ, sMul, k₀, m_pos, t_pos, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        ht_lo, ht_hi, hwT, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      rcases hex with ⟨sMul_fix, hfix_val, hfix_whole⟩
      by_cases ht_neg : t_pos < 0
      · have hpos_m1 : t_pos = -1 := by omega
        have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .blank :=
          tapeAt_view_zero_of_neg (postCore_wTarget_tapeAt hCore hwT) (by omega)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.rewindTarget1 i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewT]; exact ⟨_, rfl⟩
        rcases hstep_all (.rewindTarget1 i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.right, by simp [upd1W, stepMove, hviewT]⟩
        have hex' : MulPadExtra M_SQ x y g i k0 (.rewindTarget1 i) cfg' := by
          refine ⟨sMul_fix, hfix_val, ?_⟩
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          simpa [upd1W, stayAll, tape_apply_stay_self] using hfix_whole
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.rewindTarget1 i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.rewindTarget i) cfg := by
          simp [mulPadMeasure, hwT, hpos_m1]
        have hrec := ih (fun t => coins (t + 1)) (.rewindTarget1 i) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
      · have ht_lt : t_pos.toNat < (List.replicate (1 + 10 * n + g.d) (MulAlpha.mark : MulAlpha M_SQ.Alphabet)).length := by
          simp; omega
        have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
          have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega) ht_lt
          simpa [List.getElem_replicate] using hv0
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.rewindTarget i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewT]; exact ⟨_, rfl⟩
        rcases hstep_all (.rewindTarget i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.left, by simp [upd1W, stepMove, hviewT]⟩
        have hex' : MulPadExtra M_SQ x y g i k0 (.rewindTarget i) cfg' := by
          refine ⟨sMul_fix, hfix_val, ?_⟩
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          simpa [upd1W, stayAll, tape_apply_stay_self] using hfix_whole
        have hwT' : (cfg'.tape (.inr .wTarget)).pos = t_pos - 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]; ring
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.rewindTarget i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.rewindTarget i) cfg := by
          simp [mulPadMeasure, hwT, hwT']; omega
        have hrec := ih (fun t => coins (t + 1)) (.rewindTarget i) cfg'
          (Or.inr (Or.inr (Or.inl rfl))) hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .rewindTarget1 i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', hSQ, sMul, k₀, m_pos, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false, hwT, hS⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      rcases hex with ⟨sMul_fix, hfix_val, hfix_whole⟩
      obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
          some (.inr (.copyToSQ i), ops) := by rw [hpc]; exact ⟨_, rfl⟩
      rcases hstep_all (.copyToSQ i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
      have hCore_next : PostCore M_SQ x y g cfg' := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
          ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.right, by simp [upd1W, stepMove]⟩
      have hex' : MulPadExtra M_SQ x y g i k0 (.copyToSQ i) cfg' := by
        refine ⟨sMul_fix, hfix_val, ?_⟩
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        simpa [upd1W, stayAll, tape_apply_stay_self] using hfix_whole
      have hwT' : (cfg'.tape (.inr .wTarget)).pos = 1 := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]
      have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.copyToSQ i) cfg' <
          mulPadMeasure M_SQ n (10 * n + g.d) i (.rewindTarget1 i) cfg := by
        simp [mulPadMeasure, hwT']; omega
      have hrec := ih (fun t => coins (t + 1)) (.copyToSQ i) cfg'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc' hv' hCore_next hex' (by omega)
      rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
      exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .copyToSQ i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', sMul, k₀, m_start, idx, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        hidx_le, hidx_T, hwT, hS, hSQ⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      rcases hex with ⟨sMul_fix, hfix_val, hfix_whole⟩
      have hs_le16 : sOrig.length ≤ 4 * n + 16 := by split_ifs at hs_len <;> omega
      have hdrop_le : (sMul.drop (m_start - 1)).length ≤ 4 * n + 16 := by
        simp only [List.length_drop]; omega
      by_cases hidx_lt : idx < (sMul.drop (m_start - 1)).length
      · have hms_lt : m_start - 1 + idx < sMul.length := by
          simp only [List.length_drop] at hidx_lt; omega
        have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .bit sMul[m_start - 1 + idx] := by
          rw [tapeAt_map_bit_view hS]
          split_ifs with h0 h1
          · exfalso; omega
          · exact congrArg MulAlpha.bit (list_getElem_congr_val (by omega))
          · exfalso; apply h1; omega
        have hidx_T_lt : 1 + idx < 1 + 10 * n + g.d := by
          have : (sMul.drop (m_start - 1)).length ≤ 10 * n + g.d := by omega
          omega
        have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
          have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega)
            (by simp; omega)
          simpa [List.getElem_replicate] using hv0
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.copyToSQ i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS, hviewT]; exact ⟨_, rfl⟩
        rcases hstep_all (.copyToSQ i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS, hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd2W, upd1W]⟩
            ⟨.right, by simp [Function.update, upd2W, stepMove, hviewT]⟩
        have hex' : MulPadExtra M_SQ x y g i k0 (.copyToSQ i) cfg' := by
          refine ⟨sMul_fix, hfix_val, ?_⟩
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS, hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          simpa [Function.update, upd2W, upd1W, stepMove, hviewS] using whole_apply_stepMove hfix_whole .right
        have hwT' : (cfg'.tape (.inr .wTarget)).pos = 1 + (idx + 1) := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS, hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [Function.update, upd2W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]
          ring
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.copyToSQ i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.copyToSQ i) cfg := by
          simp only [mulPadMeasure, hwT, hwT']
          rw [show (1 + (idx : ℤ)) = ((1 + idx : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) (.copyToSQ i) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
      · have hidx_eq : idx = (sMul.drop (m_start - 1)).length := by omega
        have hviewS : (cfg.tape (.inr .wScratch)).view 0 = .blank := by
          have hs_ge : (((MulAlpha.mark : MulAlpha M_SQ.Alphabet) :: sMul.map MulAlpha.bit).length : ℤ) ≤
              m_start + idx := by
            simp only [List.length_cons, List.length_map]
            simp only [List.length_drop] at hidx_eq; omega
          exact tapeAt_view_zero_of_ge hS hs_ge
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.padZeros i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewS]; exact ⟨_, rfl⟩
        rcases hstep_all (.padZeros i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hcfg_eq : cfg' = { pc := .inr (.padZeros i), tape := cfg.tape } := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewS] at hadv
          dsimp only [Option.map] at hadv; rw [config_stayAll_eq] at hadv; exact (Option.some.inj hadv).symm
        have hCore_next : PostCore M_SQ x y g cfg' := by rw [hcfg_eq]; exact postCore_with_pc hCore
        have hex' : MulPadExtra M_SQ x y g i k0 (.padZeros i) cfg' := by
          refine ⟨sMul_fix, hfix_val, ?_⟩; rw [hcfg_eq]; exact hfix_whole
        have hwT' : (cfg'.tape (.inr .wTarget)).pos = 1 + idx := by rw [hcfg_eq]; exact hwT
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.padZeros i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.copyToSQ i) cfg := by
          simp only [mulPadMeasure, hwT, hwT']
          rw [show (1 + (idx : ℤ)) = ((1 + idx : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) (.padZeros i) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .padZeros i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        hlen_le, hwT, hS, hSQ⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      rcases hex with ⟨sMul_fix, hfix_val, hfix_whole⟩
      have hs_eq : sMul = sMul_fix := whole_mark_bits_inj hS.2 hfix_whole
      have hk_eq : k₀ ^ 2 * NVal x y g i = k0 ^ 2 * NVal x y g i := by
        rw [← hsm_val, hs_eq, hfix_val]
      have hk0_eq : k₀ = k0 := by
        have hk2 : k₀ ^ 2 = k0 ^ 2 := Nat.eq_of_mul_eq_mul_right (nVal_pos x y g i) hk_eq
        rcases lt_trichotomy k₀ k0 with h | rfl | h
        · exact absurd hk2 (ne_of_lt (Nat.pow_lt_pow_left h (by norm_num)))
        · rfl
        · exact absurd hk2.symm (ne_of_lt (Nat.pow_lt_pow_left h (by norm_num)))
      subst k₀
      have hdrop_len_even : (sMul.drop (m_start - 1)).length + 2 * m_target = 10 * n + g.d := by
        have hdrop_val : bitValue (sMul.drop (m_start - 1)) = k0 ^ 2 * NVal x y g i := by
          have hsplit : sMul = sMul.take (m_start - 1) ++ sMul.drop (m_start - 1) :=
            (List.take_append_drop _ sMul).symm
          have hp0 : bitValue (sMul.take (m_start - 1)) = 0 := bitValue_eq_zero_of_all_not hall_false
          have hbv := congrArg bitValue hsplit
          rw [bitValue_append, hp0, zero_mul, zero_add] at hbv
          exact hbv.symm.trans hsm_val
        have hdrop_head : (sMul.drop (m_start - 1)).head? = some true := by
          rw [List.head?_drop, hsm_get]
        have hdrop_pos : 0 < bitValue (sMul.drop (m_start - 1)) := by
          rw [hdrop_val]; have := nVal_pos x y g i; positivity
        have hstrip := stripLeadingZeros_eq_binPos hdrop_pos
        have hdw : (sMul.drop (m_start - 1)).dropWhile (fun b => !b) = sMul.drop (m_start - 1) := by
          cases hdl : sMul.drop (m_start - 1) with
          | nil => simp [hdl] at hdrop_head
          | cons b bs =>
            simp only [hdl, List.head?_cons, Option.some.injEq] at hdrop_head
            subst hdrop_head; simp
        rw [hdw, hdrop_val] at hstrip
        have hposK : 1 ≤ k0 ^ 2 * NVal x y g i :=
          Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos hk₀) (nVal_pos x y g i))
        have hlen_m := binPos_mul_two_pow_length (M := k0 ^ 2 * NVal x y g i) (m := m_target) hposK
        rw [show k0 ^ 2 * NVal x y g i * 2 ^ (2 * m_target) = k0 ^ 2 * 2 ^ (2 * m_target) * NVal x y g i by ring] at hlen_m
        rw [hstrip, ← hm_len, hlen_m]
      by_cases hfull : (sMul.drop (m_start - 1)).length + 2 * m_pad = 10 * n + g.d
      · have hwT_end : (cfg.tape (.inr .wTarget)).pos = 1 + 10 * n + g.d := by
          rw [hwT]; zify at hfull; linarith
        have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .blank :=
          tapeAt_view_zero_of_ge (postCore_wTarget_tapeAt hCore hwT_end) (by simp)
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.cleanupSQ i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewT]; exact ⟨_, rfl⟩
        rcases hstep_all (.cleanupSQ i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [Function.update, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd1W]⟩ ⟨.stay, by simp [Function.update, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd1W]⟩ ⟨.stay, by simp [Function.update, upd1W]⟩
        have hpos_clean : (cfg'.tape (.inl (i, M_SQ.input))).pos = (10 * n + g.d : ℤ) - 1 ∧
            (cfg'.tape (.inr .wScratch)).pos = sOrig.length := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          refine ⟨?_, ?_⟩
          · dsimp only; simp [Function.update, stepMove, TM.Tape.apply, TM.Move.shift, hSQ.1]
            simp only [List.length_drop] at hfull; zify at hfull; linarith
          · dsimp only; simp [Function.update, upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hS.1, hsm_len]
        have hs_le16 : sOrig.length ≤ 4 * n + 16 := by split_ifs at hs_len <;> omega
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.cleanupSQ i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.padZeros i) cfg := by
          simp only [mulPadMeasure, hwT_end, hpos_clean.1, hpos_clean.2]
          omega
        have hrec := ih (fun t => coins (t + 1)) (.cleanupSQ i) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
          hpc' hv' hCore_next trivial (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
      · have hlt_even : (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 < 10 * n + g.d := by omega
        have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
          have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega) (by
            rw [show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad) =
              ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad : ℕ) : ℤ) by push_cast; ring,
              Int.toNat_natCast]
            simp only [List.length_replicate, List.length_drop]
            simp only [List.length_drop] at hlt_even
            omega)
          simpa [List.getElem_replicate] using hv0
        obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.padZerosOdd i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewT]; exact ⟨_, rfl⟩
        rcases hstep_all (.padZerosOdd i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩
            ⟨.stay, by simp [upd1W]⟩ ⟨.stay, by simp [upd1W]⟩ ⟨.right, by simp [upd1W, stepMove, hviewT]⟩
        have hex' : MulPadExtra M_SQ x y g i k0 (.padZerosOdd i) cfg' := by
          refine ⟨sMul_fix, hfix_val, ?_⟩
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          simpa [upd1W, stayAll, tape_apply_stay_self] using hfix_whole
        have hwT' : (cfg'.tape (.inr .wTarget)).pos = 1 + (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          dsimp only; simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.padZerosOdd i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.padZeros i) cfg := by
          simp only [mulPadMeasure, hwT, hwT']
          rw [show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad) =
              ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad : ℕ) : ℤ) by push_cast; ring,
            show (↑(1 + (sMul.drop (m_start - 1)).length + 2 * m_pad) : ℤ) + 1 =
              ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, Int.toNat_natCast]
          omega
        have hrec := ih (fun t => coins (t + 1)) (.padZerosOdd i) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          hpc' hv' hCore_next hex' (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .padZerosOdd i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        hlen_le, hwT, hS, hSQ⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      rcases hex with ⟨sMul_fix, hfix_val, hfix_whole⟩
      have hs_eq : sMul = sMul_fix := whole_mark_bits_inj hS.2 hfix_whole
      have hk_eq : k₀ ^ 2 * NVal x y g i = k0 ^ 2 * NVal x y g i := by rw [← hsm_val, hs_eq, hfix_val]
      have hk0_eq : k₀ = k0 := by
        have hk2 : k₀ ^ 2 = k0 ^ 2 := Nat.eq_of_mul_eq_mul_right (nVal_pos x y g i) hk_eq
        rcases lt_trichotomy k₀ k0 with h | rfl | h
        · exact absurd hk2 (ne_of_lt (Nat.pow_lt_pow_left h (by norm_num)))
        · rfl
        · exact absurd hk2.symm (ne_of_lt (Nat.pow_lt_pow_left h (by norm_num)))
      subst k₀
      have hdrop_len_even : (sMul.drop (m_start - 1)).length + 2 * m_target = 10 * n + g.d := by
        have hdrop_val : bitValue (sMul.drop (m_start - 1)) = k0 ^ 2 * NVal x y g i := by
          have hsplit : sMul = sMul.take (m_start - 1) ++ sMul.drop (m_start - 1) :=
            (List.take_append_drop _ sMul).symm
          have hp0 : bitValue (sMul.take (m_start - 1)) = 0 := bitValue_eq_zero_of_all_not hall_false
          have hbv := congrArg bitValue hsplit
          rw [bitValue_append, hp0, zero_mul, zero_add] at hbv
          exact hbv.symm.trans hsm_val
        have hdrop_head : (sMul.drop (m_start - 1)).head? = some true := by rw [List.head?_drop, hsm_get]
        have hdrop_pos : 0 < bitValue (sMul.drop (m_start - 1)) := by
          rw [hdrop_val]; have := nVal_pos x y g i; positivity
        have hstrip := stripLeadingZeros_eq_binPos hdrop_pos
        have hdw : (sMul.drop (m_start - 1)).dropWhile (fun b => !b) = sMul.drop (m_start - 1) := by
          cases hdl : sMul.drop (m_start - 1) with
          | nil => simp [hdl] at hdrop_head
          | cons b bs =>
            simp only [hdl, List.head?_cons, Option.some.injEq] at hdrop_head
            subst hdrop_head; simp
        rw [hdw, hdrop_val] at hstrip
        have hposK : 1 ≤ k0 ^ 2 * NVal x y g i :=
          Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos hk₀) (nVal_pos x y g i))
        have hlen_m := binPos_mul_two_pow_length (M := k0 ^ 2 * NVal x y g i) (m := m_target) hposK
        rw [show k0 ^ 2 * NVal x y g i * 2 ^ (2 * m_target) = k0 ^ 2 * 2 ^ (2 * m_target) * NVal x y g i by ring] at hlen_m
        rw [hstrip, ← hm_len, hlen_m]
      have ht_lt : (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 < 10 * n + g.d := by omega
      have hviewT : (cfg.tape (.inr .wTarget)).view 0 = .mark := by
        have hv0 := tapeAt_view_zero_of_lt (postCore_wTarget_tapeAt hCore hwT) (by omega) (by
          rw [show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad + 1) =
            ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast]
          simp only [List.length_replicate, List.length_drop]
          simp only [List.length_drop] at ht_lt
          omega)
        simpa [List.getElem_replicate] using hv0
      obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
          some (.inr (.padZerosEven i), ops) := by
        rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; rw [hviewT]; exact ⟨_, rfl⟩
      rcases hstep_all (.padZerosEven i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
      have hCore_next : PostCore M_SQ x y g cfg' := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        exact postCore_preserve hCore ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩ ⟨.stay, by simp [Function.update, upd1W]⟩
          ⟨.stay, by simp [Function.update, upd1W]⟩ ⟨.right, by simp [Function.update, upd1W, stepMove, hviewT]⟩
      have hex' : MulPadExtra M_SQ x y g i k0 (.padZerosEven i) cfg' := by
        refine ⟨sMul_fix, hfix_val, ?_⟩
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        dsimp only
        rw [Function.update_of_ne (by simp), upd1W, Function.update_of_ne (by simp),
          stayAll, tape_apply_stay_self]
        exact hfix_whole
      have hwT' : (cfg'.tape (.inr .wTarget)).pos = 1 + (sMul.drop (m_start - 1)).length + 2 * m_pad + 2 := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv; rw [hviewT] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        dsimp only
        simp [upd1W, stepMove, TM.Tape.apply, TM.Move.shift, hwT]; ring
      have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.padZerosEven i) cfg' <
          mulPadMeasure M_SQ n (10 * n + g.d) i (.padZerosOdd i) cfg := by
        simp only [mulPadMeasure, hwT, hwT']
        rw [show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad + 1) =
            ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad + 1 : ℕ) : ℤ) by push_cast; ring,
          show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * m_pad + 2) =
            ((1 + (sMul.drop (m_start - 1)).length + 2 * m_pad + 2 : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast, Int.toNat_natCast]
        omega
      have hrec := ih (fun t => coins (t + 1)) (.padZerosEven i) cfg'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        hpc' hv' hCore_next hex' (by omega)
      rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
      exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .padZerosEven i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', sMul, k₀, m_start, m_pad, hk₀, hsm_len, hsm_val, hm_lo, hm_le, hsm_get, hall_false,
        hlen_le, hwT, hS, hSQ⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      rcases hex with ⟨sMul_fix, hfix_val, hfix_whole⟩
      obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
          some (.inr (.padZeros i), ops) := by rw [hpc]; exact ⟨_, rfl⟩
      rcases hstep_all (.padZeros i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
      have hCore_next : PostCore M_SQ x y g cfg' := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        exact postCore_preserve hCore ⟨.stay, by simp [updSQIn]⟩ ⟨.stay, by simp [updSQIn]⟩
          ⟨.stay, by simp [updSQIn]⟩ ⟨.stay, by simp [updSQIn]⟩ ⟨.stay, by simp [updSQIn]⟩
      have hex' : MulPadExtra M_SQ x y g i k0 (.padZeros i) cfg' := by
        refine ⟨sMul_fix, hfix_val, ?_⟩
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        simpa [updSQIn, stayAll, tape_apply_stay_self] using hfix_whole
      have hwT' : (cfg'.tape (.inr .wTarget)).pos = 1 + (sMul.drop (m_start - 1)).length + 2 * (m_pad + 1) := by
        dsimp only [TM.advance] at hadv; rw [hpc] at hadv
        dsimp only [M_mul, mulRule, ctrlRule] at hadv
        dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
        dsimp only; simp [updSQIn, stayAll, tape_apply_stay_self, hwT]; ring
      have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.padZeros i) cfg' <
          mulPadMeasure M_SQ n (10 * n + g.d) i (.padZerosEven i) cfg := by
        simp only [mulPadMeasure, hwT, hwT']
        rw [show (1 + ((sMul.drop (m_start - 1)).length : ℤ) + 2 * ((m_pad : ℤ) + 1)) =
            ((1 + (sMul.drop (m_start - 1)).length + 2 * (m_pad + 1) : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast]
        omega
      have hrec := ih (fun t => coins (t + 1)) (.padZeros i) cfg'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        hpc' hv' hCore_next hex' (by omega)
      rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
      exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩
    · -- .cleanupSQ i
      rcases hv with ⟨g', hCore', hOut, i', sOrig, hs_len, hs_val, hs_take6, hBanks, hAux,
        hi', hwT, k₀, m_pad, w, hk₀, hw_len, hw_head, hw_val, ⟨sTail, hsTail_len, hS⟩,
        ⟨sqPos, hsq_lo, hsq_hi, hSQ⟩⟩
      have hgn : g' = g := postCore_unique hCore' hCore
      subst g'; subst i'
      have hSQ_blank : (cfg.tape (.inl (i, M_SQ.input))).view 0 = .blank ↔ sqPos = -1 := by
        constructor
        · intro hv; by_contra hne
          have hlt : sqPos.toNat < (w.map (fun b => MulAlpha.sq (M_SQ.bit b))).length := by
            simp; omega
          have h0 := tapeAt_view_zero_of_lt hSQ (by omega) hlt
          rw [hv] at h0
          have hmem : MulAlpha.blank ∈ w.map (fun b => MulAlpha.sq (M_SQ.bit b)) :=
            h0.symm ▸ List.getElem_mem _
          simp at hmem
        · intro hpos; exact tapeAt_view_zero_of_neg hSQ (by omega)
      have hS_mark : (cfg.tape (.inr .wScratch)).view 0 = .mark ↔ sTail = [] := by
        rw [tapeAt_map_bit_view hS]
        split_ifs with h0 h1
        · constructor <;> intro <;> [exact List.eq_nil_of_length_eq_zero (by omega); rfl]
        · constructor
          · intro h; exact absurd h (by simp)
          · intro h; subst h; simp at h0
        · exfalso; omega
      by_cases hdone : (cfg.tape (.inl (i, M_SQ.input))).view 0 = .blank ∧
          (cfg.tape (.inr .wScratch)).view 0 = .mark
      · have hsq_m1 : sqPos = -1 := hSQ_blank.mp hdone.1
        have hsTail_nil : sTail = [] := hS_mark.mp hdone.2
        subst hsTail_nil
        have hSQ0 : TapeAt .blank (w.map (fun b => MulAlpha.sq (M_SQ.bit b))) 0
            ((cfg.tape (.inl (i, M_SQ.input))).apply (stepMove .blank .right)) := by
          have hm_r := tapeAt_apply_move hSQ .right
          have hpos : sqPos + TM.Move.shift TM.Move.right = 0 := by simp [TM.Move.shift, hsq_m1]
          rwa [hpos, hdone.1] at hm_r
        have hw_pos : 0 < bitValue w := by rw [hw_val]; have := nVal_pos x y g i; positivity
        have hBi_pre : BankReady M_SQ (NVal x y g i) (10 * n + g.d) (fun t =>
            (cfg.tape (.inl (i, t))).apply
              (if t = M_SQ.input then stepMove .blank .right
               else ((cfg.tape (.inl (i, t))).view 0, .stay))) := by
          apply bankReady_eq_sq (nVal_pos x y g i) hw_pos ⟨k₀, m_pad, hk₀, hw_len, hw_val, hw_head⟩
          · simpa using hSQ0
          · intro t ht; simpa [ht, tape_apply_stay_self] using hBanks.2.2 t ht
        rcases i with ⟨iv, hiv⟩
        interval_cases iv
        · let ops := Function.update (Function.update (stayAll fun j => (cfg.tape j).view 0)
            (.inl (0, M_SQ.input)) (stepMove .blank .right)) (.inr .wScratch) (stepMove .mark .right)
          let cfg' : Config (M_mul M_SQ) := ⟨.inr .prepN2_seekY, fun t => (cfg.tape t).apply (ops t)⟩
          have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
            dsimp only [TM.advance]; rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]
            simp only [hdone.1, hdone.2, and_self, ↓reduceIte]; rfl
          have hv' := validCfg_step M_SQ hSound x y (coins 0) hv_cfg hadv
          have hCore_next : PostCore M_SQ x y g cfg' :=
            postCore_preserve hCore ⟨.stay, by simp [ops, Function.update]⟩ ⟨.stay, by simp [ops, Function.update]⟩
              ⟨.stay, by simp [ops, Function.update]⟩ ⟨.stay, by simp [ops, Function.update]⟩
              ⟨.stay, by simp [ops, Function.update]⟩
          refine ⟨1, cfg', by simp [mulPadMeasure], hadv, ?_⟩
          simp only [MulPadExit]
          exact ⟨rfl, hCore_next, by simpa [ValidCfg] using hv'⟩
        · let ops := Function.update (Function.update (stayAll fun j => (cfg.tape j).view 0)
            (.inl (1, M_SQ.input)) (stepMove .blank .right)) (.inr .wScratch) (.blank, .stay)
          let cfg' : Config (M_mul M_SQ) := ⟨.inr .n3_rewind, fun t => (cfg.tape t).apply (ops t)⟩
          have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
            dsimp only [TM.advance]; rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]
            simp only [hdone.1, hdone.2, and_self, ↓reduceIte]; rfl
          have hv' := validCfg_step M_SQ hSound x y (coins 0) hv_cfg hadv
          have hCore_next : PostCore M_SQ x y g cfg' :=
            postCore_preserve hCore ⟨.stay, by simp [ops, Function.update]⟩ ⟨.stay, by simp [ops, Function.update]⟩
              ⟨.stay, by simp [ops, Function.update]⟩ ⟨.stay, by simp [ops, Function.update]⟩
              ⟨.stay, by simp [ops, Function.update]⟩
          refine ⟨1, cfg', by simp [mulPadMeasure], hadv, ?_⟩
          simp only [MulPadExit, show (⟨1, hiv⟩ : Fin 3) ≠ 0 by simp, ↓reduceIte]
          exact ⟨rfl, hCore_next, by simpa [ValidCfg] using hv'⟩
        · let ops := Function.update (Function.update (stayAll fun j => (cfg.tape j).view 0)
            (.inl (2, M_SQ.input)) (stepMove .blank .right)) (.inr .wScratch) (.blank, .stay)
          let cfg' : Config (M_mul M_SQ) := ⟨.inl (0, M_SQ.start), fun t => (cfg.tape t).apply (ops t)⟩
          have hadv : TM.advance ((M_mul M_SQ).rule (coins 0)) cfg = some cfg' := by
            dsimp only [TM.advance]; rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]
            simp only [hdone.1, hdone.2, and_self, ↓reduceIte]; rfl
          have hOut' : OutDone M_SQ g cfg' := by
            simpa [OutDone, cfg', ops, Function.update, stayAll, tape_apply_stay_self] using hOut
          have hB2' : BankReady M_SQ (NVal x y g 2) (10 * n + g.d) (fun t => cfg'.tape (.inl (2, t))) := by
            have hbank_eq : (fun t => cfg'.tape (.inl (2, t))) = (fun t => (cfg.tape (.inl (2, t))).apply
                (if t = M_SQ.input then stepMove .blank .right
                 else ((cfg.tape (.inl (2, t))).view 0, .stay))) := by
              funext t; by_cases ht : t = M_SQ.input
              · subst ht; simp [cfg', ops, Function.update]
              · have hne : (Sum.inl (2, t) : MulTapes M_SQ.Tapes) ≠ .inl (2, M_SQ.input) := by
                  intro h; cases h; exact ht rfl
                simp [cfg', ops, Function.update, hne, ht, stayAll]
            rw [hbank_eq]; exact hBi_pre
          refine ⟨1, cfg', by simp [mulPadMeasure], hadv, ?_⟩
          simp only [MulPadExit, show (⟨2, hiv⟩ : Fin 3) ≠ 0 by simp,
            show (⟨2, hiv⟩ : Fin 3) ≠ 1 by simp, ↓reduceIte]
          refine ⟨rfl, hOut', fun j => ?_⟩
          rcases j with ⟨jv, hjv⟩
          interval_cases jv
          · rcases hBanks.1 0 (by simp [Fin.lt_def]) with ⟨k0', m0', hk0', hw0', hmap0'⟩
            refine ⟨k0', m0', hk0', hw0', fun t => ?_⟩
            simpa [cfg', ops, Function.update, stayAll, tape_apply_stay_self] using hmap0' t
          · rcases hBanks.1 1 (by simp [Fin.lt_def]) with ⟨k1', m1', hk1', hw1', hmap1'⟩
            refine ⟨k1', m1', hk1', hw1', fun t => ?_⟩
            simpa [cfg', ops, Function.update, stayAll, tape_apply_stay_self] using hmap1' t
          · exact hB2'
      · obtain ⟨_, hrule⟩ : ∃ ops, (M_mul M_SQ).rule (coins 0) cfg.pc (fun r => (cfg.tape r).view 0) =
            some (.inr (.cleanupSQ i), ops) := by
          rw [hpc]; dsimp only [M_mul, mulRule, ctrlRule]; simp only [hdone, ↓reduceIte]; exact ⟨_, rfl⟩
        rcases hstep_all (.cleanupSQ i) _ hrule with ⟨cfg', hadv, hpc', hv'⟩
        have hCore_next : PostCore M_SQ x y g cfg' := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hdone, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'; rw [← hcfg']
          exact postCore_preserve hCore ⟨.stay, by simp [Function.update, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd1W]⟩ ⟨.stay, by simp [Function.update, upd1W]⟩
            ⟨.stay, by simp [Function.update, upd1W]⟩ ⟨.stay, by simp [Function.update, upd1W]⟩
        have hpos_dec : ((cfg'.tape (.inl (i, M_SQ.input))).pos + 1).toNat +
              (cfg'.tape (.inr .wScratch)).pos.toNat <
            ((cfg.tape (.inl (i, M_SQ.input))).pos + 1).toNat +
              (cfg.tape (.inr .wScratch)).pos.toNat := by
          dsimp only [TM.advance] at hadv; rw [hpc] at hadv
          dsimp only [M_mul, mulRule, ctrlRule] at hadv; simp only [hdone, ↓reduceIte] at hadv
          dsimp only [Option.map] at hadv; injection hadv with hcfg'
          have hpos_sq : (cfg'.tape (.inl (i, M_SQ.input))).pos =
              if sqPos = -1 then -1 else sqPos - 1 := by
            rw [← hcfg']; dsimp only
            rw [Function.update_self]
            simp only [stepMove, TM.Tape.apply, hSQ_blank]
            split_ifs with hs
            · simp [TM.Move.shift, hSQ.1, hs]
            · simp [TM.Move.shift, hSQ.1]; ring
          have hpos_s : (cfg'.tape (.inr .wScratch)).pos =
              if sTail = [] then 0 else (sTail.length : ℤ) - 1 := by
            rw [← hcfg']; dsimp only
            have hne_ws : (Sum.inr WorkTape.wScratch : MulTapes M_SQ.Tapes) ≠ .inl (i, M_SQ.input) := by simp
            rw [Function.update_of_ne hne_ws, upd1W, Function.update_self]
            simp only [hS_mark]
            split_ifs with hs
            · simp [hs, TM.Tape.apply, TM.Move.shift, hS.1]
            · simp [TM.Tape.apply, TM.Move.shift, hS.1]; ring
          have hnot : ¬ (sqPos = -1 ∧ sTail = []) := by
            intro h; apply hdone; exact ⟨hSQ_blank.mpr h.1, hS_mark.mpr h.2⟩
          rw [hpos_sq, hpos_s, hSQ.1, hS.1]
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hnot
          · have hlen := List.length_pos_of_ne_nil h2
            simp [h1, Int.toNat_natCast]; omega
          · omega
          · omega
        have hmeas_lt : mulPadMeasure M_SQ n (10 * n + g.d) i (.cleanupSQ i) cfg' <
            mulPadMeasure M_SQ n (10 * n + g.d) i (.cleanupSQ i) cfg := by
          simp only [mulPadMeasure]; exact Nat.add_lt_add_right hpos_dec 1
        have hrec := ih (fun t => coins (t + 1)) (.cleanupSQ i) cfg'
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
          hpc' hv' hCore_next trivial (by omega)
        rcases hrec with ⟨t, cfgFin, ht, hrun', hExit⟩
        exact ⟨t + 1, cfgFin, by omega, machine_run_step_add hadv hrun', hExit⟩

lemma simSQ_run_steps (M_SQ : SquareDecider) (i : Fin 3)
    (d : Fin 10) (bChoice : Bool) (sqCoins : ℕ → M_SQ.Choice) :
    ∀ (k : ℕ) (cfg : Config (M_mul M_SQ)) (sqCfg sqCfg' : TM.Config M_SQ.Alphabet M_SQ.State M_SQ.Tapes),
      cfg.pc = .inl (i, sqCfg.pc) →
      (∀ t, tapeMap (MulAlpha.decodeSQ M_SQ) (cfg.tape (.inl (i, t))) = sqCfg.tape t) →
      M_SQ.run sqCoins sqCfg k = some sqCfg' →
      ∃ cfg',
        run (M_mul M_SQ) (fun t => (bChoice, d, sqCoins t)) cfg k = some cfg' ∧
        cfg'.pc = .inl (i, sqCfg'.pc) ∧
        (∀ t, tapeMap (MulAlpha.decodeSQ M_SQ) (cfg'.tape (.inl (i, t))) = sqCfg'.tape t) ∧
        (∀ j ≠ i, ∀ t, cfg'.tape (.inl (j, t)) = cfg.tape (.inl (j, t))) ∧
        (∀ w, cfg'.tape (.inr w) = cfg.tape (.inr w)) := by
  intro k
  induction k generalizing sqCoins with
  | zero =>
    intro cfg sqCfg sqCfg' hpc hmap hrun
    simp only [SquareDecider.run, Option.some.injEq] at hrun
    subst hrun
    exact ⟨cfg, rfl, hpc, hmap, fun _ _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    intro cfg sqCfg sqCfg' hpc hmap hrun
    rw [show k + 1 = 1 + k by omega, sq_run_add] at hrun
    cases hstep : M_SQ.run sqCoins sqCfg 1 with
    | none => rw [hstep] at hrun; simp at hrun
    | some sqCfg₁ =>
      rw [hstep, Option.bind_some] at hrun
      change TM.advance (M_SQ.rule (sqCoins 0)) sqCfg = some sqCfg₁ at hstep
      unfold TM.advance at hstep
      cases hrule : M_SQ.rule (sqCoins 0) sqCfg.pc (fun t => (sqCfg.tape t).view 0) with
      | none => rw [hrule] at hstep; simp at hstep
      | some p =>
        rcases p with ⟨q₁, sqOps⟩
        rw [hrule] at hstep
        simp only [Option.map, Option.some.injEq] at hstep
        have hheads : (fun t => MulAlpha.decodeSQ M_SQ ((cfg.tape (.inl (i, t))).view 0)) =
            (fun t => (sqCfg.tape t).view 0) := by
          funext t; rw [← hmap t]; rfl
        let ops : MulTapes M_SQ.Tapes → MulAlpha M_SQ.Alphabet × TM.Move
          | .inl (j, t) => if j = i then (.sq (sqOps t).1, (sqOps t).2) else ((cfg.tape (.inl (j, t))).view 0, .stay)
          | .inr w => ((cfg.tape (.inr w)).view 0, .stay)
        let cfg₁ : Config (M_mul M_SQ) := ⟨.inl (i, q₁), fun r => (cfg.tape r).apply (ops r)⟩
        have hadv : TM.advance ((M_mul M_SQ).rule (bChoice, d, sqCoins 0)) cfg = some cfg₁ := by
          dsimp only [TM.advance]; rw [hpc]; dsimp only [M_mul, mulRule]
          rw [hheads, hrule]; rfl
        have hpc₁ : cfg₁.pc = .inl (i, sqCfg₁.pc) := by rw [← hstep]
        have hmap₁ : ∀ t, tapeMap (MulAlpha.decodeSQ M_SQ) (cfg₁.tape (.inl (i, t))) = sqCfg₁.tape t := by
          intro t
          rw [← hstep]
          simp only [cfg₁, ops, ↓reduceIte, tapeMap_apply, MulAlpha.decodeSQ]
          congr 1; exact (hmap t) ▸ rfl
        rw [show (fun k => sqCoins (1 + k)) = (fun k => sqCoins (k + 1)) from funext fun _ => by rw [add_comm]] at hrun
        have hrec := ih (fun k => sqCoins (k + 1)) cfg₁ sqCfg₁ sqCfg' hpc₁ hmap₁ hrun
        rcases hrec with ⟨cfg', hrun', hpc', hmap', hother, hwork⟩
        refine ⟨cfg', machine_run_step_add hadv hrun', hpc', hmap', fun j hj t => ?_, fun w => ?_⟩
        · rw [hother j hj t]; simp [cfg₁, ops, hj, tape_apply_stay_self]
        · rw [hwork w]; simp [cfg₁, ops, tape_apply_stay_self]

theorem M_mul_timely_of_recognizesIn (M_SQ : SquareDecider) (time : ℕ → ℕ)
    (hRec : M_SQ.RecognizesIn time)
    {n : ℕ} (hn3 : 3 ≤ n) (d : Fin 10) (x y : Word n) :
    ∃ seed : Fin (3 * time (10 * n + d.val) + 500 * n + 1) → MulChoice M_SQ.Choice,
      timely (M_mul M_SQ) (3 * time (10 * n + d.val) + 500 * n) seed x y (lowProduct x y) := by
  have hn1 : 1 ≤ n := by omega
  let defaultSQ : M_SQ.Choice := Classical.arbitrary M_SQ.Choice
  let xVal := bitValue (List.ofFn x)
  let yVal := bitValue (List.ofFn y)
  have hx : xVal < 2 ^ n := by simpa [xVal, List.length_ofFn] using bitValue_lt_two_pow (List.ofFn x)
  have hy : yVal < 2 ^ n := by simpa [yVal, List.length_ofFn] using bitValue_lt_two_pow (List.ofFn y)
  have ha : xVal ^ 2 < 2 ^ (2 * n) := by
    rw [show 2 * n = n + n by ring, pow_add, sq]; exact Nat.mul_lt_mul'' hx hx
  have hb : yVal ^ 2 < 2 ^ (2 * n) := by
    rw [show 2 * n = n + n by ring, pow_add, sq]; exact Nat.mul_lt_mul'' hy hy
  have hp : xVal * yVal < 2 ^ (2 * n) := by
    rw [show 2 * n = n + n by ring, pow_add]; exact Nat.mul_lt_mul'' hx hy
  let g : GuessData n :=
    { aBits := binPad (2 * n) (xVal ^ 2),
      bBits := binPad (2 * n) (yVal ^ 2),
      pBits := binPad (2 * n) (xVal * yVal),
      d := d.val,
      ha := binPad_length (2 * n) _,
      hb := binPad_length (2 * n) _,
      hp := binPad_length (2 * n) _,
      hd := d.isLt }
  have hga : bitValue g.aBits = xVal ^ 2 := bitValue_binPad ha
  have hgb : bitValue g.bBits = yVal ^ 2 := bitValue_binPad hb
  have hgp : bitValue g.pBits = xVal * yVal := bitValue_binPad hp
  have hgad : IsSquare (NVal x y g 0) ∧ IsSquare (NVal x y g 1) ∧ IsSquare (NVal x y g 2) := by
    have hs := (square_gadget_iff hx hy ha hb hp).mpr ⟨rfl, rfl, rfl⟩
    simpa [NVal, xVal, yVal, hga, hgb, hgp] using hs
  let L := 10 * n + d.val
  have hpad : ∀ i : Fin 3, ∃ k₀ m : ℕ, (k₀ = 2 ∨ k₀ = 3 ∨ k₀ = 5) ∧
      (binPos (k₀ ^ 2 * 2 ^ (2 * m) * NVal x y g i)).length = L := by
    intro i
    have hNi_pos : 1 ≤ NVal x y g i := nVal_pos x y g i
    have hNi_hi : NVal x y g i < 2 ^ (4 * n + 10) := by
      have h2K : 2 * (n + 4) = 2 * n + 8 := by ring
      have hp1 : 2 ^ (n + 5) * (2 * 2 ^ n) ≤ 2 ^ (2 * (n + 4)) := by
        rw [h2K, show 2 * 2 ^ n = 2 ^ (n + 1) by rw [pow_succ'], ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp_pow : 1 ≤ 2 ^ n := Nat.one_le_pow _ 2 (by norm_num)
      have hp_k : 2 ^ (2 * (n + 4)) = 8 * (2 ^ (n + 5) * 2 ^ n) := by
        rw [← pow_add, show 2 * (n + 4) = (n + 5) + n + 3 by omega, pow_add]; ring
      have hpow2 : 1 ≤ 2 ^ (n + 5) * 2 ^ n := Nat.succ_le_of_lt (by positivity)
      fin_cases i
      · simp only [NVal, hga]
        have h1 : xVal ^ 2 + 1 ≤ 2 ^ (2 * n + 2) :=
          lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hmul : 2 ^ (n + 5) * xVal < 2 ^ (n + 5) * 2 ^ n := Nat.mul_lt_mul_of_pos_left hx (by positivity)
        have h2 : 2 ^ (n + 5) * xVal + 1 < 2 ^ (2 * (n + 4)) := by omega
        have : xVal ^ 2 * 2 ^ (2 * (n + 4)) + 2 ^ (n + 5) * xVal + 1 < 2 ^ (2 * n + 2) * 2 ^ (2 * (n + 4)) := by
          nlinarith
        rwa [← pow_add, show 2 * n + 2 + 2 * (n + 4) = 4 * n + 10 by omega] at this
      · simp only [NVal, hgb]
        have h1 : yVal ^ 2 + 1 ≤ 2 ^ (2 * n + 2) :=
          lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hmul : 2 ^ (n + 5) * yVal < 2 ^ (n + 5) * 2 ^ n := Nat.mul_lt_mul_of_pos_left hy (by positivity)
        have h2 : 2 ^ (n + 5) * yVal + 1 < 2 ^ (2 * (n + 4)) := by omega
        have : yVal ^ 2 * 2 ^ (2 * (n + 4)) + 2 ^ (n + 5) * yVal + 1 < 2 ^ (2 * n + 2) * 2 ^ (2 * (n + 4)) := by
          nlinarith
        rwa [← pow_add, show 2 * n + 2 + 2 * (n + 4) = 4 * n + 10 by omega] at this
      · simp only [NVal, hga, hgb, hgp]
        have hsum : xVal ^ 2 + 2 * (xVal * yVal) + yVal ^ 2 + 1 ≤ 2 ^ (2 * n + 2) := by
          rw [show 2 * n + 2 = (2 * n) + 2 by omega, pow_add]; omega
        have hmul : 2 ^ (n + 5) * (xVal + yVal) < 2 * (2 ^ (n + 5) * 2 ^ n) := by
          have : xVal + yVal < 2 * 2 ^ n := by omega
          rw [mul_left_comm]
          exact Nat.mul_lt_mul_of_pos_left this (by positivity)
        have h2 : 2 ^ (n + 5) * (xVal + yVal) + 1 < 2 ^ (2 * (n + 4)) := by omega
        have : (xVal ^ 2 + 2 * (xVal * yVal) + yVal ^ 2) * 2 ^ (2 * (n + 4)) +
            2 ^ (n + 5) * (xVal + yVal) + 1 < 2 ^ (2 * n + 2) * 2 ^ (2 * (n + 4)) := by nlinarith
        rwa [← pow_add, show 2 * n + 2 + 2 * (n + 4) = 4 * n + 10 by omega] at this
    let ℓ := (binPos (NVal x y g i)).length
    have hhead := binPos_head_true hNi_pos
    have hℓ_pos : 1 ≤ ℓ := by
      cases hb : binPos (NVal x y g i) with
      | nil => simp [hb] at hhead
      | cons _ _ => simp [ℓ, hb]
    have hlo : 2 ^ (ℓ - 1) ≤ NVal x y g i := by
      have := bitValue_pos_of_head_true hhead
      rwa [bitValue_binPos] at this
    have hhi : NVal x y g i < 2 ^ ℓ := by
      have := bitValue_lt_two_pow (binPos (NVal x y g i))
      rwa [bitValue_binPos] at this
    have hℓ_le : ℓ ≤ 4 * n + 10 := by
      by_contra hgt
      have : 2 ^ (4 * n + 10) ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hL_ge : ℓ + 5 ≤ L := by omega
    rcases exists_pad_factor hℓ_pos hlo hhi hL_ge with ⟨k₀, m, hk₀, hloL, hhiL⟩
    have hk₀_pos : 0 < k₀ := by rcases hk₀ with rfl | rfl | rfl <;> omega
    exact ⟨k₀, m, hk₀, binPos_length_bound (Nat.succ_le_of_lt (by positivity)) (by omega) hloL hhiL⟩
  obtain ⟨k0_0, m_0, hk0_0, hlen_0⟩ := hpad 0
  obtain ⟨k0_1, m_1, hk0_1, hlen_1⟩ := hpad 1
  obtain ⟨k0_2, m_2, hk0_2, hlen_2⟩ := hpad 2
  have hk0_0_pos : 0 < k0_0 := by rcases hk0_0 with rfl | rfl | rfl <;> omega
  have hk0_1_pos : 0 < k0_1 := by rcases hk0_1 with rfl | rfl | rfl <;> omega
  have hk0_2_pos : 0 < k0_2 := by rcases hk0_2 with rfl | rfl | rfl <;> omega
  -- Stage 1: init -> alignP
  rcases stage_init_reaches_alignP M_SQ hn1 x y g d rfl defaultSQ with
    ⟨cAl, hrun_al, hpc_al, hCore_al, hv_al⟩
  -- Stage 2: alignP -> prepN1_zeros 6
  let arbCoins : ℕ → MulChoice M_SQ.Choice := fun _ => (false, d, defaultSQ)
  rcases stage_out_reaches_prepN1 M_SQ hRec.1 x y g arbCoins (outMeasure M_SQ n .alignP cAl)
      .alignP cAl (Or.inl rfl) hpc_al hv_al hCore_al (le_refl _) with
    ⟨t_out, cPrep1, ht_out, hrun_out, hpc_prep1, hCore_prep1, hv_prep1⟩
  have ht_out_le : t_out ≤ 11 * n + 4 := by
    have hwI_al : n + 1 ≤ (cAl.tape (.inr .inp)).pos := by
      rcases hv_al with ⟨_, _, _, _, _, _, _, _, _, k_al, _, hwI, _⟩
      omega
    have : outMeasure M_SQ n .alignP cAl ≤ 11 * n + 4 := by
      simp [outMeasure]; omega
    omega
  -- Stage 3: prepN1 -> chooseK0 0
  rcases stage_prepN1_reaches_chooseK0 M_SQ hRec.1 x y g arbCoins (prepN1Measure M_SQ n (.prepN1_zeros 6) cPrep1)
      (.prepN1_zeros 6) cPrep1 (Or.inl ⟨6, rfl⟩) hpc_prep1 hv_prep1 hCore_prep1 (le_refl _) with
    ⟨t_p1, cK0_0, ht_p1, hrun_p1, hpc_k0_0, hCore_k0_0, hv_k0_0⟩
  have ht_p1_le : t_p1 ≤ 4 * n + 36 := by
    have : prepN1Measure M_SQ n (.prepN1_zeros 6) cPrep1 ≤ 4 * n + 36 := by
      simp [prepN1Measure]
    omega
  -- Stage 4a: chooseK 0
  rcases stage_chooseK M_SQ hRec.1 x y g 0 k0_0 hk0_0 d defaultSQ cK0_0 hpc_k0_0 hv_k0_0 hCore_k0_0 with
    ⟨cMul0, hrun_ch0, hpc_mul0, hCore_mul0, hv_mul0⟩
  -- Stage 4b: mulPad_loop 0
  rcases stage_mulPad_loop M_SQ hRec.1 hn3 x y g 0 k0_0 m_0 hk0_0_pos (by simpa [g, L] using hlen_0)
      arbCoins (mulPadMeasure M_SQ n (10 * n + g.d) 0 (.mulCarry 0 (choosePadFactor k0_0) 0) cMul0)
      (.mulCarry 0 (choosePadFactor k0_0) 0) cMul0
      (Or.inl ⟨choosePadFactor k0_0, 0, rfl⟩) hpc_mul0 hv_mul0 hCore_mul0
      (choosePadFactor_val hk0_0) (le_refl _) with
    ⟨t_m0, cP2, ht_m0, hrun_m0, hExit0⟩
  have ht_m0_le : t_m0 ≤ 66 * n + 121 := by
    rcases hv_mul0 with ⟨_, _, _, _, sOrig_m0, hs_m0_len, _, _, _, _, _, _, _, _, k_m0, hk_m0, _, _, _, hSm0⟩
    have hm_bound : mulPadMeasure M_SQ n (10 * n + g.d) 0 (.mulCarry 0 (choosePadFactor k0_0) 0) cMul0 ≤
        16 * n + 5 * (10 * n + g.d) + 76 := by
      simp only [mulPadMeasure, hSm0.1]
      have : sOrig_m0.length ≤ 4 * n + 16 := by split_ifs at hs_m0_len <;> omega
      omega
    have : g.d ≤ 9 := by have := g.hd; omega
    omega
  simp only [MulPadExit, ↓reduceIte] at hExit0
  rcases hExit0 with ⟨hpc_p2, hCore_p2, hv_p2⟩
  -- Stage 5: prepN2 -> chooseK0 1
  rcases stage_prepN2_reaches_chooseK0 M_SQ hRec.1 x y g arbCoins (prepN2Measure M_SQ n .prepN2_seekY cP2)
      .prepN2_seekY cP2 (Or.inl rfl) hpc_p2 hv_p2 hCore_p2 (le_refl _) with
    ⟨t_p2, cK0_1, ht_p2, hrun_p2, hpc_k0_1, hCore_k0_1, hv_k0_1⟩
  have ht_p2_le : t_p2 ≤ 5 * n + 38 := by
    have : prepN2Measure M_SQ n .prepN2_seekY cP2 ≤ 5 * n + 38 := by
      simp [prepN2Measure]; omega
    omega
  -- Stage 6a: chooseK 1
  rcases stage_chooseK M_SQ hRec.1 x y g 1 k0_1 hk0_1 d defaultSQ cK0_1 hpc_k0_1 hv_k0_1 hCore_k0_1 with
    ⟨cMul1, hrun_ch1, hpc_mul1, hCore_mul1, hv_mul1⟩
  -- Stage 6b: mulPad_loop 1
  rcases stage_mulPad_loop M_SQ hRec.1 hn3 x y g 1 k0_1 m_1 hk0_1_pos (by simpa [g, L] using hlen_1)
      arbCoins (mulPadMeasure M_SQ n (10 * n + g.d) 1 (.mulCarry 1 (choosePadFactor k0_1) 0) cMul1)
      (.mulCarry 1 (choosePadFactor k0_1) 0) cMul1
      (Or.inl ⟨choosePadFactor k0_1, 0, rfl⟩) hpc_mul1 hv_mul1 hCore_mul1
      (choosePadFactor_val hk0_1) (le_refl _) with
    ⟨t_m1, cN3, ht_m1, hrun_m1, hExit1⟩
  have ht_m1_le : t_m1 ≤ 66 * n + 121 := by
    rcases hv_mul1 with ⟨_, _, _, _, sOrig_m1, hs_m1_len, _, _, _, _, _, _, _, _, k_m1, hk_m1, _, _, _, hSm1⟩
    have hm_bound : mulPadMeasure M_SQ n (10 * n + g.d) 1 (.mulCarry 1 (choosePadFactor k0_1) 0) cMul1 ≤
        16 * n + 5 * (10 * n + g.d) + 76 := by
      simp only [mulPadMeasure, hSm1.1]
      have : sOrig_m1.length ≤ 4 * n + 16 := by split_ifs at hs_m1_len <;> omega
      omega
    have : g.d ≤ 9 := by have := g.hd; omega
    omega
  simp only [MulPadExit, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at hExit1
  rcases hExit1 with ⟨hpc_n3, hCore_n3, hv_n3⟩
  -- Stage 7: n3 -> chooseK0 2
  rcases stage_n3_reaches_chooseK0 M_SQ hRec.1 x y g arbCoins (n3Measure M_SQ n .n3_rewind cN3)
      .n3_rewind cN3 (Or.inl rfl) hpc_n3 hv_n3 hCore_n3 (le_refl _) with
    ⟨t_n3, cK0_2, ht_n3, hrun_n3, hpc_k0_2, hCore_k0_2, hv_k0_2⟩
  have ht_n3_le : t_n3 ≤ 26 * n + 205 := by
    rcases hv_n3 with ⟨_, _, _, _, _, _, _, _, _, _, hI_hi, _, hA_hi, _, hB_hi, _, hP_hi⟩
    have : n3Measure M_SQ n .n3_rewind cN3 ≤ 26 * n + 205 := by
      simp only [n3Measure]; omega
    omega
  -- Stage 8a: chooseK 2
  rcases stage_chooseK M_SQ hRec.1 x y g 2 k0_2 hk0_2 d defaultSQ cK0_2 hpc_k0_2 hv_k0_2 hCore_k0_2 with
    ⟨cMul2, hrun_ch2, hpc_mul2, hCore_mul2, hv_mul2⟩
  -- Stage 8b: mulPad_loop 2
  rcases stage_mulPad_loop M_SQ hRec.1 hn3 x y g 2 k0_2 m_2 hk0_2_pos (by simpa [g, L] using hlen_2)
      arbCoins (mulPadMeasure M_SQ n (10 * n + g.d) 2 (.mulCarry 2 (choosePadFactor k0_2) 0) cMul2)
      (.mulCarry 2 (choosePadFactor k0_2) 0) cMul2
      (Or.inl ⟨choosePadFactor k0_2, 0, rfl⟩) hpc_mul2 hv_mul2 hCore_mul2
      (choosePadFactor_val hk0_2) (le_refl _) with
    ⟨t_m2, cSQ0, ht_m2, hrun_m2, hExit2⟩
  have ht_m2_le : t_m2 ≤ 66 * n + 121 := by
    rcases hv_mul2 with ⟨_, _, _, _, sOrig_m2, hs_m2_len, _, _, _, _, _, _, _, _, k_m2, hk_m2, _, _, _, hSm2⟩
    have hm_bound : mulPadMeasure M_SQ n (10 * n + g.d) 2 (.mulCarry 2 (choosePadFactor k0_2) 0) cMul2 ≤
        16 * n + 5 * (10 * n + g.d) + 76 := by
      simp only [mulPadMeasure, hSm2.1]
      have : sOrig_m2.length ≤ 4 * n + 16 := by split_ifs at hs_m2_len <;> omega
      omega
    have : g.d ≤ 9 := by have := g.hd; omega
    omega
  simp only [MulPadExit, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at hExit2
  rcases hExit2 with ⟨hpc_sq0, hOut_sq0, hBanks_sq0⟩
  -- Stage 9: Simulate M_SQ on banks 0, 1, 2
  have hSQ_accept : ∀ i : Fin 3, IsSquare (NVal x y g i) →
      ∃ (w_i : List Bool) (sqCoins : ℕ → M_SQ.Choice) (t_sq : ℕ) (cfg_sq : TM.Config M_SQ.Alphabet M_SQ.State M_SQ.Tapes),
        w_i.length = L ∧ t_sq ≤ time L ∧
        (∀ t, tapeMap (MulAlpha.decodeSQ M_SQ) (cSQ0.tape (.inl (i, t))) = (M_SQ.initial w_i).tape t) ∧
        M_SQ.run sqCoins (M_SQ.initial w_i) t_sq = some cfg_sq ∧
        TM.advance (M_SQ.rule (sqCoins t_sq)) cfg_sq = none ∧
        M_SQ.accepts cfg_sq.pc = true := by
    intro i hsq_i
    rcases hBanks_sq0 i with ⟨k', m', hk', hlen', hmap'⟩
    let w_i := binPos (k' ^ 2 * 2 ^ (2 * m') * NVal x y g i)
    have hL_i : L_SQ w_i := by
      rcases hsq_i with ⟨s, hs⟩
      have hNi_pos := nVal_pos x y g i
      refine ⟨Or.inr (binPos_head_true (Nat.succ_le_of_lt (by positivity))),
        ⟨k' * 2 ^ m' * s, ?_⟩⟩
      rw [bitValue_binPos, hs]; ring
    have hacc_i := hRec.2 w_i hL_i
    rw [show w_i.length = L from by simpa [w_i, L, g] using hlen'] at hacc_i
    rcases hacc_i with ⟨sqCoins, t_sq, cfg_sq, ht_sq, hrun_sq, hhalt_sq, haccept_sq⟩
    exact ⟨w_i, sqCoins, t_sq, cfg_sq, by simpa [w_i, L, g] using hlen', ht_sq, hmap',
      hrun_sq, hhalt_sq, haccept_sq⟩
  obtain ⟨w0, sqC0, tSQ0, cfgSQ0, _, htSQ0, hmap0, hrunSQ0, hhaltSQ0, haccSQ0⟩ := hSQ_accept 0 hgad.1
  obtain ⟨w1, sqC1, tSQ1, cfgSQ1, _, htSQ1, hmap1, hrunSQ1, hhaltSQ1, haccSQ1⟩ := hSQ_accept 1 hgad.2.1
  obtain ⟨w2, sqC2, tSQ2, cfgSQ2, _, htSQ2, hmap2, hrunSQ2, hhaltSQ2, haccSQ2⟩ := hSQ_accept 2 hgad.2.2
  -- Run SQ bank 0
  rcases simSQ_run_steps M_SQ 0 d false sqC0 tSQ0 cSQ0 (M_SQ.initial w0) cfgSQ0
      hpc_sq0 hmap0 hrunSQ0 with ⟨cSQ0_end, hrun_0, hpc_0_end, hmap_0_end, hoth0, hwrk0⟩
  let cSQ1_init : Config (M_mul M_SQ) := ⟨.inl (1, M_SQ.start), cSQ0_end.tape⟩
  have hstep_01 : TM.advance ((M_mul M_SQ).rule (false, d, sqC0 tSQ0)) cSQ0_end = some cSQ1_init := by
    dsimp only [TM.advance]; rw [hpc_0_end]; dsimp only [M_mul, mulRule]
    have hheads : (fun t => MulAlpha.decodeSQ M_SQ ((cSQ0_end.tape (.inl (0, t))).view 0)) =
        (fun t => (cfgSQ0.tape t).view 0) := by funext t; rw [← hmap_0_end t]; rfl
    have hrule_none : M_SQ.rule (sqC0 tSQ0) cfgSQ0.pc (fun t => (cfgSQ0.tape t).view 0) = none := by
      dsimp only [TM.advance] at hhaltSQ0
      cases hr : M_SQ.rule (sqC0 tSQ0) cfgSQ0.pc (fun t => (cfgSQ0.tape t).view 0) with
      | none => rfl
      | some p => rw [hr] at hhaltSQ0; simp at hhaltSQ0
    rw [hheads, hrule_none, haccSQ0]
    simp only [↓reduceIte]
    exact congrArg some (config_stayAll_eq _ _)
  -- Run SQ bank 1
  have hmap1' : ∀ t, tapeMap (MulAlpha.decodeSQ M_SQ) (cSQ1_init.tape (.inl (1, t))) = (M_SQ.initial w1).tape t := by
    intro t; simp only [cSQ1_init, hoth0 1 (by decide) t]; exact hmap1 t
  rcases simSQ_run_steps M_SQ 1 d false sqC1 tSQ1 cSQ1_init (M_SQ.initial w1) cfgSQ1
      rfl hmap1' hrunSQ1 with ⟨cSQ1_end, hrun_1, hpc_1_end, hmap_1_end, hoth1, hwrk1⟩
  let cSQ2_init : Config (M_mul M_SQ) := ⟨.inl (2, M_SQ.start), cSQ1_end.tape⟩
  have hstep_12 : TM.advance ((M_mul M_SQ).rule (false, d, sqC1 tSQ1)) cSQ1_end = some cSQ2_init := by
    dsimp only [TM.advance]; rw [hpc_1_end]; dsimp only [M_mul, mulRule]
    have hheads : (fun t => MulAlpha.decodeSQ M_SQ ((cSQ1_end.tape (.inl (1, t))).view 0)) =
        (fun t => (cfgSQ1.tape t).view 0) := by funext t; rw [← hmap_1_end t]; rfl
    have hrule_none : M_SQ.rule (sqC1 tSQ1) cfgSQ1.pc (fun t => (cfgSQ1.tape t).view 0) = none := by
      dsimp only [TM.advance] at hhaltSQ1
      cases hr : M_SQ.rule (sqC1 tSQ1) cfgSQ1.pc (fun t => (cfgSQ1.tape t).view 0) with
      | none => rfl
      | some p => rw [hr] at hhaltSQ1; simp at hhaltSQ1
    rw [hheads, hrule_none, haccSQ1]
    simp only [↓reduceIte]
    exact congrArg some (config_stayAll_eq _ _)
  -- Run SQ bank 2
  have hmap2' : ∀ t, tapeMap (MulAlpha.decodeSQ M_SQ) (cSQ2_init.tape (.inl (2, t))) = (M_SQ.initial w2).tape t := by
    intro t
    rw [show cSQ2_init.tape (.inl (2, t)) = cSQ1_end.tape (.inl (2, t)) from rfl, hoth1 2 (by decide) t]
    rw [show cSQ1_init.tape (.inl (2, t)) = cSQ0_end.tape (.inl (2, t)) from rfl, hoth0 2 (by decide) t]
    exact hmap2 t
  rcases simSQ_run_steps M_SQ 2 d false sqC2 tSQ2 cSQ2_init (M_SQ.initial w2) cfgSQ2
      rfl hmap2' hrunSQ2 with ⟨cSQ2_end, hrun_2, hpc_2_end, hmap_2_end, hoth2, hwrk2⟩
  let cAcc : Config (M_mul M_SQ) := ⟨.inr .accept, cSQ2_end.tape⟩
  have hstep_acc : TM.advance ((M_mul M_SQ).rule (false, d, sqC2 tSQ2)) cSQ2_end = some cAcc := by
    dsimp only [TM.advance]; rw [hpc_2_end]; dsimp only [M_mul, mulRule]
    have hheads : (fun t => MulAlpha.decodeSQ M_SQ ((cSQ2_end.tape (.inl (2, t))).view 0)) =
        (fun t => (cfgSQ2.tape t).view 0) := by funext t; rw [← hmap_2_end t]; rfl
    have hrule_none : M_SQ.rule (sqC2 tSQ2) cfgSQ2.pc (fun t => (cfgSQ2.tape t).view 0) = none := by
      dsimp only [TM.advance] at hhaltSQ2
      cases hr : M_SQ.rule (sqC2 tSQ2) cfgSQ2.pc (fun t => (cfgSQ2.tape t).view 0) with
      | none => rfl
      | some p => rw [hr] at hhaltSQ2; simp at hhaltSQ2
    rw [hheads, hrule_none, haccSQ2]
    simp only [↓reduceIte]
    exact congrArg some (config_stayAll_eq _ _)
  -- Splice all stage coin streams into a single global `coinsAll : ℕ → MulChoice M_SQ.Choice`!
  let splice : ∀ {c₁ c₂ : Config (M_mul M_SQ)} {t₁ t₂ : ℕ},
      (∃ stream, run (M_mul M_SQ) stream c₁ t₁ = some c₂) → Prop := fun _ => True
  let stream_pre1 := fun t => if t < (10 * n + d.val + 3) then initCoins M_SQ g d defaultSQ t else arbCoins (t - (10 * n + d.val + 3))
  have hrun_s1 : run (M_mul M_SQ) stream_pre1 (initial (M_mul M_SQ) x y) ((10 * n + d.val + 3) + t_out) = some cPrep1 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_al hrun_out
  let t1 := (10 * n + d.val + 3) + t_out
  have hrun_s2 : run (M_mul M_SQ) (fun t => if t < t1 then stream_pre1 t else arbCoins (t - t1))
      (initial (M_mul M_SQ) x y) (t1 + t_p1) = some cK0_0 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s1 hrun_p1
  let stream_s2 := fun t => if t < t1 then stream_pre1 t else arbCoins (t - t1)
  let t2 := t1 + t_p1
  let cCh0 := fun t => if t = 0 then ((choosePadBools k0_0).1, d, defaultSQ) else ((choosePadBools k0_0).2, d, defaultSQ)
  let stream_s3 := fun t => if t < t2 then stream_s2 t else cCh0 (t - t2)
  have hrun_s3 : run (M_mul M_SQ) stream_s3 (initial (M_mul M_SQ) x y) (t2 + 2) = some cMul0 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s2 hrun_ch0
  let t3 := t2 + 2
  let stream_s4 := fun t => if t < t3 then stream_s3 t else arbCoins (t - t3)
  have hrun_s4 : run (M_mul M_SQ) stream_s4 (initial (M_mul M_SQ) x y) (t3 + t_m0) = some cP2 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s3 hrun_m0
  let t4 := t3 + t_m0
  let stream_s5 := fun t => if t < t4 then stream_s4 t else arbCoins (t - t4)
  have hrun_s5 : run (M_mul M_SQ) stream_s5 (initial (M_mul M_SQ) x y) (t4 + t_p2) = some cK0_1 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s4 hrun_p2
  let t5 := t4 + t_p2
  let cCh1 := fun t => if t = 0 then ((choosePadBools k0_1).1, d, defaultSQ) else ((choosePadBools k0_1).2, d, defaultSQ)
  let stream_s6 := fun t => if t < t5 then stream_s5 t else cCh1 (t - t5)
  have hrun_s6 : run (M_mul M_SQ) stream_s6 (initial (M_mul M_SQ) x y) (t5 + 2) = some cMul1 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s5 hrun_ch1
  let t6 := t5 + 2
  let stream_s7 := fun t => if t < t6 then stream_s6 t else arbCoins (t - t6)
  have hrun_s7 : run (M_mul M_SQ) stream_s7 (initial (M_mul M_SQ) x y) (t6 + t_m1) = some cN3 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s6 hrun_m1
  let t7 := t6 + t_m1
  let stream_s8 := fun t => if t < t7 then stream_s7 t else arbCoins (t - t7)
  have hrun_s8 : run (M_mul M_SQ) stream_s8 (initial (M_mul M_SQ) x y) (t7 + t_n3) = some cK0_2 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s7 hrun_n3
  let t8 := t7 + t_n3
  let cCh2 := fun t => if t = 0 then ((choosePadBools k0_2).1, d, defaultSQ) else ((choosePadBools k0_2).2, d, defaultSQ)
  let stream_s9 := fun t => if t < t8 then stream_s8 t else cCh2 (t - t8)
  have hrun_s9 : run (M_mul M_SQ) stream_s9 (initial (M_mul M_SQ) x y) (t8 + 2) = some cMul2 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s8 hrun_ch2
  let t9 := t8 + 2
  let stream_s10 := fun t => if t < t9 then stream_s9 t else arbCoins (t - t9)
  have hrun_s10 : run (M_mul M_SQ) stream_s10 (initial (M_mul M_SQ) x y) (t9 + t_m2) = some cSQ0 :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s9 hrun_m2
  let t10 := t9 + t_m2
  let stream_s11 := fun t => if t < t10 then stream_s10 t else (false, d, sqC0 (t - t10))
  have hrun_s11 : run (M_mul M_SQ) stream_s11 (initial (M_mul M_SQ) x y) (t10 + tSQ0) = some cSQ0_end :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s10 hrun_0
  let t11 := t10 + tSQ0
  let stream_s12 := fun t => if t < t11 then stream_s11 t else (false, d, sqC0 tSQ0)
  have hrun_s12 : run (M_mul M_SQ) stream_s12 (initial (M_mul M_SQ) x y) (t11 + 1) = some cSQ1_init :=
    machine_run_splice _ _ (fun _ => (false, d, sqC0 tSQ0)) _ _ _ _ _ hrun_s11 (machine_run_step hstep_01)
  let t12 := t11 + 1
  let stream_s13 := fun t => if t < t12 then stream_s12 t else (false, d, sqC1 (t - t12))
  have hrun_s13 : run (M_mul M_SQ) stream_s13 (initial (M_mul M_SQ) x y) (t12 + tSQ1) = some cSQ1_end :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s12 hrun_1
  let t13 := t12 + tSQ1
  let stream_s14 := fun t => if t < t13 then stream_s13 t else (false, d, sqC1 tSQ1)
  have hrun_s14 : run (M_mul M_SQ) stream_s14 (initial (M_mul M_SQ) x y) (t13 + 1) = some cSQ2_init :=
    machine_run_splice _ _ (fun _ => (false, d, sqC1 tSQ1)) _ _ _ _ _ hrun_s13 (machine_run_step hstep_12)
  let t14 := t13 + 1
  let stream_s15 := fun t => if t < t14 then stream_s14 t else (false, d, sqC2 (t - t14))
  have hrun_s15 : run (M_mul M_SQ) stream_s15 (initial (M_mul M_SQ) x y) (t14 + tSQ2) = some cSQ2_end :=
    machine_run_splice _ _ _ _ _ _ _ _ hrun_s14 hrun_2
  let t15 := t14 + tSQ2
  let stream_all := fun t => if t < t15 then stream_s15 t else (false, d, sqC2 tSQ2)
  have hrun_acc : run (M_mul M_SQ) stream_all (initial (M_mul M_SQ) x y) (t15 + 1) = some cAcc :=
    machine_run_splice _ _ (fun _ => (false, d, sqC2 tSQ2)) _ _ _ _ _ hrun_s15 (machine_run_step hstep_acc)
  let tTotal := t15 + 1
  let T := 3 * time L + 500 * n
  have htTotal_le : tTotal ≤ T := by
    have hd_le : d.val ≤ 9 := by omega
    dsimp only [tTotal, t15, t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, T]
    omega
  let seed : Fin (T + 1) → MulChoice M_SQ.Choice := fun j => stream_all j.val
  refine ⟨seed, tTotal, htTotal_le, cAcc, ?_, ?_, rfl, ?_⟩
  · rw [← hrun_acc]
    apply machine_run_agree
    intro k hk
    have hmin : min k (3 * time (10 * n + d.val) + 500 * n) = k := by
      dsimp only [T, L] at htTotal_le
      exact Nat.min_eq_left (by omega)
    dsimp only [seed]
    rw [hmin]
  · simp [TM.advance, M_mul, mulRule, ctrlRule, cAcc]
  · have hOut_acc : OutDone M_SQ g cAcc := by
      simp only [OutDone, cAcc, cSQ2_init, cSQ1_init, hwrk2, hwrk1, hwrk0]
      exact hOut_sq0
    have hwp := outDone_writes hOut_acc
    intro idx
    rw [hwp idx]
    congr 1
    have hprod_eq : bitValue g.pBits = bitValue (List.ofFn x) * bitValue (List.ofFn y) := hgp
    rw [hprod_eq]
    rfl

lemma M_mul_nondetDensity_eq_one (M_SQ : SquareDecider) (time : ℕ → ℕ)
    (hRec : M_SQ.RecognizesIn time) {n : ℕ} (hn3 : 3 ≤ n) (d : Fin 10) :
    nondetDensity (M_mul M_SQ) n (3 * time (10 * n + d.val) + 500 * n) = 1 := by
  unfold nondetDensity density
  have hfilt : ∀ inst : DecidablePred (fun xy : Word n × Word n =>
      ∃ seed out, timely (M_mul M_SQ) (3 * time (10 * n + d.val) + 500 * n) seed xy.1 xy.2 out),
      @Finset.filter (Word n × Word n) _ inst Finset.univ = Finset.univ := by
    intro inst
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨seed, htim⟩ := M_mul_timely_of_recognizesIn M_SQ time hRec hn3 d x y
    exact ⟨seed, lowProduct x y, htim⟩
  dsimp only
  rw [hfilt _, Finset.card_univ]
  have hpos : (Fintype.card (Word n × Word n) : ℝ) ≠ 0 := by positivity
  exact div_self hpos

lemma threshold_le_nondetDensity (M_SQ : SquareDecider) (time : ℕ → ℕ)
    (hRec : M_SQ.RecognizesIn time) {n : ℕ} (hn3 : 3 ≤ n) (d : Fin 10) :
    threshold n ≤ nondetDensity (M_mul M_SQ) n (3 * time (10 * n + d.val) + 500 * n) := by
  rw [M_mul_nondetDensity_eq_one M_SQ time hRec hn3 d]
  unfold threshold
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

end StageExecution

end Completeness

/-! ## 8. Main $\Omega(L \sqrt{\log_2 L})$ Lower Bound Theorems (Nondeterministic & Deterministic) -/

section MainLowerBounds

/-- **Main Multitape Nondeterministic Lower Bound for 1-Bit Perfect Square Recognition**:
Assuming Weak ETH and `MainOfWeakETH`, any nondeterministic multitape Turing machine
`M_SQ : SquareDecider` recognizing `L_SQ = { bin(N) : ∃ k, N = k^2 }` in time `time : ℕ → ℕ`
(without any monotonicity assumption on `time`) satisfies `time L ≥ c * L * √(log₂ L)` for all
sufficiently large `L`. -/
theorem multitape_nondet_perfectSquare_lower_bound
    (h_main : MainOfWeakETH) (h_weak : WeakETH)
    (M_SQ : SquareDecider) (time : ℕ → ℕ)
    (hRec : M_SQ.RecognizesIn time) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (L : ℝ) * Real.sqrt (Real.logb 2 L) ≤ (time L : ℝ) := by
  have hSound_mul : Sound (M_mul M_SQ) := M_mul_sound M_SQ hRec.1
  have hLB : LowerBound (fun n T => threshold n ≤ nondetDensity (M_mul M_SQ) n T) :=
    (h_main h_weak (M_mul M_SQ)).2 hSound_mul
  rcases hLB with ⟨c, hc_pos, n₀, hn₀⟩
  let threshExp := Nat.ceil ((1000 / c) ^ 2) + 1
  let K := max (max n₀ 16) (2 ^ threshExp)
  refine ⟨c / (66 * Real.sqrt 2), by positivity, 10 * K, fun L hL => ?_⟩
  let n := L / 10
  let d : Fin 10 := ⟨L % 10, Nat.mod_lt L (by decide)⟩
  have hL_eq : 10 * n + d.val = L := Nat.div_add_mod L 10
  have hn_ge_K : K ≤ n := by omega
  have hn_ge_n₀ : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge_K
  have hn_ge_16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge_K
  have hn_ge_3 : 3 ≤ n := by omega
  have hn_ge_pow : 2 ^ threshExp ≤ n := le_trans (le_max_right _ _) hn_ge_K
  have hscale_bound := hn₀ n hn_ge_n₀ (3 * time (10 * n + d.val) + 500 * n)
    (threshold_le_nondetDensity M_SQ time hRec hn_ge_3 d)
  rw [hL_eq] at hscale_bound
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge : ((1000 / c) ^ 2 : ℝ) < Real.logb 2 n := by
    have hpow_le : ((2 : ℝ) ^ threshExp) ≤ (n : ℝ) := by exact_mod_cast hn_ge_pow
    have hlog1 : (threshExp : ℝ) ≤ Real.logb 2 n := by
      have hp : Real.logb 2 ((2 : ℝ) ^ threshExp) = threshExp := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← hp]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
    have hceil : (1000 / c) ^ 2 ≤ (Nat.ceil ((1000 / c) ^ 2) : ℝ) := Nat.le_ceil _
    have hte : ((1000 / c) ^ 2 : ℝ) < (threshExp : ℝ) := by
      simp only [threshExp, Nat.cast_add, Nat.cast_one]; linarith
    linarith
  have hsqrt_gt : 1000 / c < Real.sqrt (Real.logb 2 n) := by
    have hsq : Real.sqrt ((1000 / c) ^ 2) = 1000 / c := Real.sqrt_sq (by positivity)
    rw [← hsq]
    exact Real.sqrt_lt_sqrt (by positivity) hlog_ge
  have h500_lt : 500 * (n : ℝ) < (c / 2) * scale n := by
    unfold scale
    have h1 : 1000 < c * Real.sqrt (Real.logb 2 n) := by
      calc (1000 : ℝ) = c * (1000 / c) := by field_simp
        _ < c * Real.sqrt (Real.logb 2 n) := mul_lt_mul_of_pos_left hsqrt_gt hc_pos
    nlinarith
  have htime_n : (c / 6) * scale n ≤ (time L : ℝ) := by
    push_cast at hscale_bound
    linarith
  have hL_le_11n : (L : ℝ) ≤ 11 * n := by
    have hd9 : d.val ≤ 9 := by omega
    have hLn : L ≤ 11 * n := by omega
    exact_mod_cast hLn
  have hL_le_n2 : (L : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hd9 : d.val ≤ 9 := by omega
    have hn11 : 11 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have hLn2 : L ≤ n * n := by omega
    have : (L : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast hLn2
    simpa [sq] using this
  have hlogL_le : Real.logb 2 L ≤ 2 * Real.logb 2 n := by
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have h1 : Real.logb 2 L ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) hL_pos hL_le_n2
    have h2 : Real.logb 2 ((n : ℝ) ^ 2) = 2 * Real.logb 2 n := by
      rw [Real.logb_pow]
      ring
    linarith
  have hlogL_nonneg : 0 ≤ Real.logb 2 L := by
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    exact this
  have hsqrtL_le : Real.sqrt (Real.logb 2 L) ≤ Real.sqrt 2 * Real.sqrt (Real.logb 2 n) := by
    calc Real.sqrt (Real.logb 2 L)
        ≤ Real.sqrt (2 * Real.logb 2 n) := Real.sqrt_le_sqrt hlogL_le
      _ = Real.sqrt 2 * Real.sqrt (Real.logb 2 n) := Real.sqrt_mul (by norm_num) _
  calc (c / (66 * Real.sqrt 2)) * (L : ℝ) * Real.sqrt (Real.logb 2 L)
      ≤ (c / (66 * Real.sqrt 2)) * (11 * n) * (Real.sqrt 2 * Real.sqrt (Real.logb 2 n)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hL_le_11n (by positivity)
        · exact hsqrtL_le
        · exact Real.sqrt_nonneg _
        · positivity
    _ = (c / 6) * scale n := by
        unfold scale
        have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ (time L : ℝ) := htime_n

/-- **Main Multitape Deterministic Lower Bound for 1-Bit Perfect Square Recognition**:
Assuming Weak ETH and `MainOfWeakETH`, any deterministic multitape Turing machine
`M_SQ : DetSquareDecider` deciding `L_SQ` in time `time : ℕ → ℕ`
satisfies `time L ≥ c * L * √(log₂ L)` for all sufficiently large `L`. -/
theorem multitape_det_perfectSquare_lower_bound
    (h_main : MainOfWeakETH) (h_weak : WeakETH)
    (M_SQ : DetSquareDecider) (time : ℕ → ℕ)
    (hDec : M_SQ.DecidesIn time) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (L : ℝ) * Real.sqrt (Real.logb 2 L) ≤ (time L : ℝ) :=
  multitape_nondet_perfectSquare_lower_bound h_main h_weak M_SQ.toSquareDecider time
    (DetSquareDecider.decidesIn_implies_recognizesIn hDec)

end MainLowerBounds

end TensorConsequences.MultitapePerfectSquareLowerBound
