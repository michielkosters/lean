import ComparatorChallenges.MultitapeWeakETH
import TensorConsequences.MultitapePerfectSquareLowerBound

/-!
# Bridge: `ComparatorChallenges.MultitapeWeakETH` → `MultitapePerfectSquareLowerBound`

Verifies inside Lean 4's kernel that the verbatim `OAI.Computability.MultitapeWeakETH.main_of_weakETH`
from `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` implies
`TensorConsequences.MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.MainOfWeakETH`,
and instantiates `multitape_nondet_perfectSquare_lower_bound` and
`multitape_det_perfectSquare_lower_bound`.
-/

namespace Bridge.MultitapeWeakETH

open TensorConsequences

/-! ### Part 1: `WeakETH` Transfer -/

private def ofOAIHeadMove :
    _root_.OAI.DepthThreeLowerBound.HeadMove →
      MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.HeadMove
  | .left => .left
  | .stay => .stay
  | .right => .right

private lemma headMove_of_apply {Γ : Type*} [Inhabited Γ]
    (m : _root_.OAI.DepthThreeLowerBound.HeadMove) (t : Turing.Tape Γ) :
    MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.HeadMove.apply (ofOAIHeadMove m) t =
      _root_.OAI.DepthThreeLowerBound.HeadMove.apply m t := by
  cases m <;> rfl

private def ofOAIMultiTapeCfg {K Γ Q : Type*} [Inhabited Γ]
    (c : _root_.OAI.DepthThreeLowerBound.MultiTapeCfg K Γ Q) :
    MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.MultiTapeCfg K Γ Q :=
  ⟨c.q, c.tapes⟩

private def ofOAIFiniteMultiTapeMachine
    (M : _root_.OAI.DepthThreeLowerBound.FiniteMultiTapeMachine) :
    MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.FiniteMultiTapeMachine where
  K := M.K
  tapeFinite := M.tapeFinite
  tapeDecidableEq := M.tapeDecidableEq
  inputTape := M.inputTape
  Γ := M.Γ
  alphabetInhabited := M.alphabetInhabited
  alphabetFinite := M.alphabetFinite
  Q := M.Q
  stateFinite := M.stateFinite
  initialState := M.initialState
  inputSymbol := M.inputSymbol
  input_injective := M.input_injective
  input_ne_blank := M.input_ne_blank
  code := fun q f => (M.code q f).map fun (q', w, mv) => (q', w, fun k => ofOAIHeadMove (mv k))
  accept := M.accept

private lemma ofOAIFiniteMultiTapeMachine_step
    (M : _root_.OAI.DepthThreeLowerBound.FiniteMultiTapeMachine) (c : M.Cfg) :
    (ofOAIFiniteMultiTapeMachine M).step (ofOAIMultiTapeCfg c) =
      (M.step c).map ofOAIMultiTapeCfg := by
  change MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.multiTapeStep
      (ofOAIFiniteMultiTapeMachine M).code (ofOAIMultiTapeCfg c) =
    (_root_.OAI.DepthThreeLowerBound.multiTapeStep M.code c).map ofOAIMultiTapeCfg
  unfold MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.multiTapeStep
    _root_.OAI.DepthThreeLowerBound.multiTapeStep
  cases h : M.code c.q (fun k => (c.tapes k).head) with
  | none =>
    simp only [ofOAIFiniteMultiTapeMachine, ofOAIMultiTapeCfg]
    rw [h]
    rfl
  | some out =>
    simp only [ofOAIFiniteMultiTapeMachine, ofOAIMultiTapeCfg]
    rw [h]
    simp only [Option.map_some]
    congr 1
    unfold MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.multiTapeUpdate
      _root_.OAI.DepthThreeLowerBound.multiTapeUpdate
    simp only [headMove_of_apply]
    rfl

private lemma ofOAIFiniteMultiTapeMachine_runSteps_none
    (M : _root_.OAI.DepthThreeLowerBound.FiniteMultiTapeMachine) (k : ℕ) :
    MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.runSteps
        (ofOAIFiniteMultiTapeMachine M).step k none =
      (_root_.OAI.DepthThreeLowerBound.runSteps M.step k none).map ofOAIMultiTapeCfg := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.runSteps
        (ofOAIFiniteMultiTapeMachine M).step k none =
      (_root_.OAI.DepthThreeLowerBound.runSteps M.step k none).map ofOAIMultiTapeCfg
    exact ih

private lemma ofOAIFiniteMultiTapeMachine_runSteps
    (M : _root_.OAI.DepthThreeLowerBound.FiniteMultiTapeMachine) (k : ℕ) (c : M.Cfg) :
    MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.runSteps
        (ofOAIFiniteMultiTapeMachine M).step k (some (ofOAIMultiTapeCfg c)) =
      (_root_.OAI.DepthThreeLowerBound.runSteps M.step k (some c)).map ofOAIMultiTapeCfg := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    change MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.runSteps
        (ofOAIFiniteMultiTapeMachine M).step k
        ((ofOAIFiniteMultiTapeMachine M).step (ofOAIMultiTapeCfg c)) =
      (_root_.OAI.DepthThreeLowerBound.runSteps M.step k (M.step c)).map ofOAIMultiTapeCfg
    rw [ofOAIFiniteMultiTapeMachine_step]
    cases hstep : M.step c with
    | none =>
      exact ofOAIFiniteMultiTapeMachine_runSteps_none M k
    | some c' =>
      exact ih c'

private lemma multiTapeHaltsIn_ofOAI
    (M : _root_.OAI.DepthThreeLowerBound.FiniteMultiTapeMachine)
    (input : List Bool) (output : Bool) (time : ℕ) :
    _root_.OAI.DepthThreeLowerBound.MultiTapeHaltsIn M input output time →
      MultitapePerfectSquareLowerBound.OAI.DepthThreeLowerBound.MultiTapeHaltsIn
        (ofOAIFiniteMultiTapeMachine M) input output time := by
  rintro ⟨k, hk, c, hrun, hhalt, hacc⟩
  refine ⟨k, hk, ofOAIMultiTapeCfg c, ?_, ?_, hacc⟩
  · have hstep := ofOAIFiniteMultiTapeMachine_runSteps M k (M.init input)
    rw [hrun] at hstep
    exact hstep
  · have hstep := ofOAIFiniteMultiTapeMachine_step M c
    rw [hhalt] at hstep
    exact hstep

private def toOAILiteral {V : Type*}
    (l : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Literal V) :
    _root_.OAI.Algorithms.SubexponentialSAT.SAT.Literal V :=
  ⟨l.variable, l.positive⟩

private def toOAIClause {V : Type*} [DecidableEq V]
    (C : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Clause V) :
    _root_.OAI.Algorithms.SubexponentialSAT.SAT.Clause V :=
  C.image toOAILiteral

private def toOAICNF {V : Type*} [DecidableEq V]
    (F : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF V) :
    _root_.OAI.Algorithms.SubexponentialSAT.SAT.CNF V :=
  F.image toOAIClause

private lemma toOAIClause_eval {V : Type*} [DecidableEq V]
    (a : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Assignment V)
    (C : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Clause V) :
    _root_.OAI.Algorithms.SubexponentialSAT.SAT.Clause.eval a (toOAIClause C) =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Clause.eval a C := by
  classical
  simp only [_root_.OAI.Algorithms.SubexponentialSAT.SAT.Clause.eval,
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Clause.eval,
    toOAIClause, Finset.mem_image]
  congr 1
  apply propext
  constructor
  · rintro ⟨l', ⟨l, hl, rfl⟩, hl'⟩
    exact ⟨l, hl, hl'⟩
  · rintro ⟨l, hl, hl'⟩
    exact ⟨toOAILiteral l, ⟨l, hl, rfl⟩, hl'⟩

private lemma toOAICNF_eval {V : Type*} [DecidableEq V]
    (a : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Assignment V)
    (F : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF V) :
    _root_.OAI.Algorithms.SubexponentialSAT.SAT.CNF.eval a (toOAICNF F) =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF.eval a F := by
  classical
  simp only [_root_.OAI.Algorithms.SubexponentialSAT.SAT.CNF.eval,
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF.eval,
    toOAICNF, Finset.mem_image]
  congr 1
  apply propext
  constructor
  · intro h C hC
    rw [← toOAIClause_eval a C]
    exact h (toOAIClause C) ⟨C, hC, rfl⟩
  · rintro h C' ⟨C, hC, rfl⟩
    rw [toOAIClause_eval a C]
    exact h C hC

private lemma toOAICNF_satisfiable {V : Type*} [DecidableEq V]
    (F : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF V) :
    _root_.OAI.Algorithms.SubexponentialSAT.SAT.Satisfiable (toOAICNF F) ↔
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Satisfiable F := by
  simp only [_root_.OAI.Algorithms.SubexponentialSAT.SAT.Satisfiable,
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Satisfiable,
    toOAICNF_eval]

private lemma toOAICNF_widthAtMost {V : Type*} [DecidableEq V] (k : ℕ)
    (F : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF V) :
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost k F →
      _root_.OAI.Algorithms.SubexponentialSAT.SAT.WidthAtMost k (toOAICNF F) := by
  intro h C' hC'
  rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
  exact Finset.card_image_le.trans (h C hC)

private lemma clauseNumbers_toOAI {n : ℕ}
    (C : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.Clause (Fin n)) :
    _root_.OAI.Algorithms.SubexponentialSAT.Encoding.clauseNumbers (toOAIClause C) =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.clauseNumbers C := by
  unfold _root_.OAI.Algorithms.SubexponentialSAT.Encoding.clauseNumbers
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.clauseNumbers
    toOAIClause
  congr 1
  ext m
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨l', ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨toOAILiteral l, ⟨l, hl, rfl⟩, rfl⟩

private lemma cnfNumbers_toOAI {n : ℕ}
    (F : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    _root_.OAI.Algorithms.SubexponentialSAT.Encoding.cnfNumbers (toOAICNF F) =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.cnfNumbers F := by
  unfold _root_.OAI.Algorithms.SubexponentialSAT.Encoding.cnfNumbers
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.cnfNumbers
    toOAICNF
  congr 1
  ext l
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨C', ⟨C, hC, rfl⟩, rfl⟩
    exact ⟨C, hC, (clauseNumbers_toOAI C).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨toOAIClause C, ⟨C, hC, rfl⟩, clauseNumbers_toOAI C⟩

private lemma encodeNat_eq (n : ℕ) :
    _root_.OAI.Algorithms.SubexponentialSAT.Encoding.encodeNat n =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.encodeNat n :=
  rfl

private lemma frame_eq (bits : List Bool) :
    _root_.OAI.Algorithms.SubexponentialSAT.Encoding.frame bits =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.frame bits :=
  rfl

private lemma encodeList_eq {α : Type*} (enc₁ enc₂ : α → List Bool)
    (henc : ∀ a, enc₁ a = enc₂ a) (l : List α) :
    _root_.OAI.Algorithms.SubexponentialSAT.Encoding.encodeList enc₁ l =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.encodeList enc₂ l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [_root_.OAI.Algorithms.SubexponentialSAT.Encoding.encodeList,
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.encodeList,
      frame_eq, henc a, ih]

private lemma encodeCNF_toOAI {n : ℕ}
    (F : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin n)) :
    _root_.OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNF (toOAICNF F) =
      MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNF F := by
  unfold _root_.OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNF
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNF
    _root_.OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNFBody
    MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.Encoding.encodeCNFBody
  rw [cnfNumbers_toOAI F, encodeNat_eq]
  congr 1
  exact encodeList_eq _ _ (encodeList_eq _ _ encodeNat_eq) _

private lemma satAnswer_toOAI (v : ℕ)
    (F : MultitapePerfectSquareLowerBound.OAI.Algorithms.SubexponentialSAT.SAT.CNF (Fin v)) :
    _root_.OAI.Computability.MultitapeWeakETH.satAnswer v (toOAICNF F) =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.satAnswer v F := by
  classical
  simp only [_root_.OAI.Computability.MultitapeWeakETH.satAnswer,
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.satAnswer]
  congr 1
  exact propext (toOAICNF_satisfiable F)

private lemma weakETH_toOAI :
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.WeakETH →
      _root_.OAI.Computability.MultitapeWeakETH.WeakETH := by
  intro hTC hOAI
  apply hTC
  rcases hOAI with ⟨η, C, d, M, hη0, hη1, hM⟩
  refine ⟨η, C, d, ofOAIFiniteMultiTapeMachine M, hη0, hη1, fun v formula hwidth => ?_⟩
  obtain ⟨t, hhalt, htime⟩ := hM v (toOAICNF formula) (toOAICNF_widthAtMost 3 formula hwidth)
  rw [encodeCNF_toOAI] at hhalt htime
  rw [satAnswer_toOAI] at hhalt
  exact ⟨t, multiTapeHaltsIn_ofOAI M _ _ t hhalt, htime⟩

/-! ### Part 2: `MainStatement` Transfer -/

private def toOAIMove :
    MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Move →
      _root_.OAI.Computability.IntegerMultiplication.TM.Move
  | .left => .left
  | .stay => .stay
  | .right => .right

private lemma move_shift_toOAI
    (m : MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Move) :
    (toOAIMove m).shift = m.shift := by
  cases m <;> rfl

private def toOAITape {A : Type*}
    (T : MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Tape A) :
    _root_.OAI.Computability.IntegerMultiplication.TM.Tape A :=
  ⟨T.pos, T.view⟩

private lemma tape_apply_toOAI {A : Type*}
    (op : A × MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Move)
    (T : MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Tape A) :
    toOAITape (T.apply op) = (toOAITape T).apply (op.1, toOAIMove op.2) := by
  unfold MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Tape.apply
    _root_.OAI.Computability.IntegerMultiplication.TM.Tape.apply toOAITape
  simp only [move_shift_toOAI]

private def toOAIConfig {A Q I : Type}
    (c : MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Config A Q I) :
    _root_.OAI.Computability.IntegerMultiplication.TM.Config A Q I :=
  ⟨c.pc, fun i => toOAITape (c.tape i)⟩

private def toOAIRule {A Q I : Type}
    (r : MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Rule A Q I) :
    _root_.OAI.Computability.IntegerMultiplication.TM.Rule A Q I :=
  fun q f => (r q f).map fun (q', o) => (q', fun i => ((o i).1, toOAIMove (o i).2))

private lemma advance_toOAI {A Q I : Type}
    (r : MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Rule A Q I)
    (c : MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.Config A Q I) :
    _root_.OAI.Computability.IntegerMultiplication.TM.advance (toOAIRule r) (toOAIConfig c) =
      (MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.advance r c).map
        toOAIConfig := by
  unfold _root_.OAI.Computability.IntegerMultiplication.TM.advance
    MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.advance
    toOAIRule
  cases h : r c.pc (fun i => (c.tape i).view 0) with
  | none =>
    change Option.map _ (Option.map _ (r c.pc (fun i => (c.tape i).view 0))) = _
    rw [h]
    rfl
  | some qo =>
    change Option.map _ (Option.map _ (r c.pc (fun i => (c.tape i).view 0))) = _
    rw [h]
    simp only [Option.map_some, toOAIConfig, tape_apply_toOAI]

private def toOAIInputLayout {A Q I : Type}
    (L : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.InputLayout A Q I) :
    _root_.OAI.Computability.MultitapeWeakETH.InputLayout A Q I where
  background := fun n => toOAIConfig (L.background n)
  leftTape := L.leftTape
  rightTape := L.rightTape
  leftStart := L.leftStart
  rightStart := L.rightStart
  disjointInputs := L.disjointInputs

private lemma inputLayout_load_toOAI {A Q I : Type}
    (L : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.InputLayout A Q I)
    (bit : Bool → A) {n : ℕ}
    (x y : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Word n) :
    (toOAIInputLayout L).load bit x y = toOAIConfig (L.load bit x y) := by
  classical
  rfl

private abbrev toOAIMachine
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine) :
    _root_.OAI.Computability.MultitapeWeakETH.Machine where
  Alphabet := M.Alphabet
  State := M.State
  Tapes := M.Tapes
  Choice := M.Choice
  alphabetFinite := M.alphabetFinite
  stateFinite := M.stateFinite
  tapesFinite := M.tapesFinite
  choiceFintype := M.choiceFintype
  choiceNonempty := M.choiceNonempty
  bit := M.bit
  bit_injective := M.bit_injective
  sep := M.sep
  blank := M.blank
  markers := M.markers
  sep_ne_blank := M.sep_ne_blank
  input := M.input
  output := M.output
  offset := M.offset
  start := M.start
  rule := fun c => toOAIRule (M.rule c)
  accepts := M.accepts
  layout := M.layout.map toOAIInputLayout

private lemma initial_toOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine)
    {n : ℕ} (x y : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Word n) :
    _root_.OAI.Computability.MultitapeWeakETH.initial (toOAIMachine M) x y =
      toOAIConfig (MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.initial M x y) := by
  classical
  unfold _root_.OAI.Computability.MultitapeWeakETH.initial
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.initial
    toOAIMachine
  cases h : M.layout with
  | none => rfl
  | some L =>
    simp only [Option.map_some, inputLayout_load_toOAI]

private lemma run_toOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine)
    (coins : ℕ → M.Choice)
    (c : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Config M) (t : ℕ) :
    _root_.OAI.Computability.MultitapeWeakETH.run (toOAIMachine M) coins (toOAIConfig c) t =
      (MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.run M coins c t).map
        toOAIConfig := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (_root_.OAI.Computability.MultitapeWeakETH.run (toOAIMachine M) coins
        (toOAIConfig c) t).bind
        (_root_.OAI.Computability.IntegerMultiplication.TM.advance
          (toOAIRule (M.rule (coins t)))) =
      ((MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.run M coins c t).bind
        (MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.advance
          (M.rule (coins t)))).map toOAIConfig
    rw [ih]
    cases hrun :
        MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.run M coins c t with
    | none => rfl
    | some cfg =>
      simp only [Option.map_some, Option.bind_some, advance_toOAI]

private lemma timely_toOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine) {n : ℕ}
    (T : ℕ) (seed : Fin (T + 1) → M.Choice)
    (x y out : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Word n) :
    _root_.OAI.Computability.MultitapeWeakETH.timely (toOAIMachine M) T seed x y out ↔
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.timely M T seed x y out := by
  constructor
  · rintro ⟨t, ht, cfg', hrun, hhalt, hacc, hwr⟩
    have hrun' := hrun
    rw [initial_toOAI, run_toOAI] at hrun'
    cases hTC : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.run M
        (fun j => seed ⟨min j T, Nat.lt_succ_of_le (min_le_right ..)⟩)
        (MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.initial M x y) t with
    | none => simp [hTC] at hrun'
    | some cfg =>
      rw [hTC] at hrun'
      simp only [Option.map_some, Option.some.injEq] at hrun'
      subst hrun'
      have hhalt' := hhalt
      change _root_.OAI.Computability.IntegerMultiplication.TM.advance
          (toOAIRule (M.rule (seed ⟨t, Nat.lt_succ_of_le ht⟩))) (toOAIConfig cfg) = none at hhalt'
      rw [advance_toOAI] at hhalt'
      have hhalt'' :
          MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.advance
            (M.rule (seed ⟨t, Nat.lt_succ_of_le ht⟩)) cfg = none := by
        cases h :
            MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.TM.advance
              (M.rule (seed ⟨t, Nat.lt_succ_of_le ht⟩)) cfg with
        | none => rfl
        | some _ => simp [h] at hhalt'
      exact ⟨t, ht, cfg, hTC, hhalt'', hacc, hwr⟩
  · rintro ⟨t, ht, cfg, hrun, hhalt, hacc, hwr⟩
    refine ⟨t, ht, toOAIConfig cfg, ?_, ?_, hacc, hwr⟩
    · change _root_.OAI.Computability.MultitapeWeakETH.run (toOAIMachine M)
          (fun j => seed ⟨min j T, Nat.lt_succ_of_le (min_le_right ..)⟩)
          (_root_.OAI.Computability.MultitapeWeakETH.initial (toOAIMachine M) x y) t =
        some (toOAIConfig cfg)
      rw [initial_toOAI, run_toOAI]
      exact congrArg (Option.map toOAIConfig) hrun
    · change _root_.OAI.Computability.IntegerMultiplication.TM.advance
          (toOAIRule (M.rule (seed ⟨t, Nat.lt_succ_of_le ht⟩))) (toOAIConfig cfg) = none
      rw [advance_toOAI, hhalt]
      rfl

private lemma bitValue_eq (s : List Bool) :
    _root_.OAI.Computability.IntegerMultiplication.bitValue s =
      MultitapePerfectSquareLowerBound.OAI.Computability.IntegerMultiplication.bitValue s :=
  rfl

private lemma lowProduct_eq {n : ℕ}
    (x y : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Word n) :
    _root_.OAI.Computability.MultitapeWeakETH.lowProduct x y =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.lowProduct x y :=
  rfl

private lemma errors_eq {n : ℕ}
    (x y : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Word n) :
    _root_.OAI.Computability.MultitapeWeakETH.errors x y =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.errors x y :=
  rfl

private lemma accurateDensity_toOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine) (n T : ℕ)
    (seed : Fin (T + 1) → M.Choice) :
    _root_.OAI.Computability.MultitapeWeakETH.accurateDensity (toOAIMachine M) n T seed =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.accurateDensity M n T seed := by
  classical
  unfold _root_.OAI.Computability.MultitapeWeakETH.accurateDensity
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.accurateDensity
    _root_.OAI.Computability.MultitapeWeakETH.density
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.density
  congr 1
  congr 1
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun out => and_congr (timely_toOAI M T seed x y out) ?_
  rw [errors_eq, lowProduct_eq]

private def toOAICoinLaw
    {M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine} {T : ℕ}
    (law : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.CoinLaw M T) :
    _root_.OAI.Computability.MultitapeWeakETH.CoinLaw (toOAIMachine M) T where
  mass := law.mass
  nonneg := law.nonneg
  total := law.total

private def ofOAICoinLaw
    {M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine} {T : ℕ}
    (law : _root_.OAI.Computability.MultitapeWeakETH.CoinLaw (toOAIMachine M) T) :
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.CoinLaw M T where
  mass := law.mass
  nonneg := law.nonneg
  total := law.total

private lemma success_toOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine) (n T : ℕ)
    (law : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.CoinLaw M T) :
    _root_.OAI.Computability.MultitapeWeakETH.success (toOAIMachine M) n T (toOAICoinLaw law) =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.success M n T law := by
  unfold _root_.OAI.Computability.MultitapeWeakETH.success
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.success
  refine Finset.sum_congr rfl fun seed _ => ?_
  change law.mass seed *
      _root_.OAI.Computability.MultitapeWeakETH.accurateDensity (toOAIMachine M) n T seed =
    law.mass seed *
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.accurateDensity M n T seed
  rw [accurateDensity_toOAI]

private lemma success_ofOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine) (n T : ℕ)
    (law : _root_.OAI.Computability.MultitapeWeakETH.CoinLaw (toOAIMachine M) T) :
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.success M n T (ofOAICoinLaw law) =
      _root_.OAI.Computability.MultitapeWeakETH.success (toOAIMachine M) n T law :=
  (success_toOAI M n T (ofOAICoinLaw law)).symm

private lemma sound_toOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine) :
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Sound M →
      _root_.OAI.Computability.MultitapeWeakETH.Sound (toOAIMachine M) := by
  intro h n T seed x y out htim
  have htim' : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.timely
      M T seed x y out :=
    (timely_toOAI M T seed x y out).mp htim
  exact h n T seed x y out htim'

private lemma nondetDensity_toOAI
    (M : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.Machine) (n T : ℕ) :
    _root_.OAI.Computability.MultitapeWeakETH.nondetDensity (toOAIMachine M) n T =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.nondetDensity M n T := by
  classical
  unfold _root_.OAI.Computability.MultitapeWeakETH.nondetDensity
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.nondetDensity
    _root_.OAI.Computability.MultitapeWeakETH.density
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.density
  congr 1
  congr 1
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun seed => exists_congr fun out => timely_toOAI M T seed x y out

private lemma threshold_eq (n : ℕ) :
    _root_.OAI.Computability.MultitapeWeakETH.threshold n =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.threshold n :=
  rfl

private lemma scale_eq (n : ℕ) :
    _root_.OAI.Computability.MultitapeWeakETH.scale n =
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.scale n :=
  rfl

private lemma lowerBound_toTC {P Q : ℕ → ℕ → Prop} (hPQ : ∀ n T, Q n T → P n T) :
    _root_.OAI.Computability.MultitapeWeakETH.LowerBound P →
      MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.LowerBound Q := by
  rintro ⟨c, hc, n₀, hn₀⟩
  refine ⟨c, hc, n₀, fun n hn T hT => ?_⟩
  rw [← scale_eq n]
  exact hn₀ n hn T (hPQ n T hT)

/-- Kernel-checked bridge from `ComparatorChallenges.MultitapeWeakETH.main_of_weakETH`
to `TensorConsequences.MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.MainOfWeakETH`. -/
theorem mainOfWeakETH_bridge :
    MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.MainOfWeakETH := by
  intro hWeak M
  have hMain := _root_.OAI.Computability.MultitapeWeakETH.main_of_weakETH
    (weakETH_toOAI hWeak) (toOAIMachine M)
  refine ⟨?_, ?_⟩
  · refine lowerBound_toTC ?_ hMain.1
    rintro n T ⟨law, hlaw⟩
    refine ⟨toOAICoinLaw law, ?_⟩
    rw [threshold_eq, success_toOAI]
    exact hlaw
  · intro hSound
    refine lowerBound_toTC ?_ (hMain.2 (sound_toOAI M hSound))
    intro n T hT
    rw [threshold_eq, nondetDensity_toOAI]
    exact hT

/-! ## Instantiated Headline Theorems -/

theorem verified_multitape_nondet_perfectSquare_lower_bound
    (h_weak : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.WeakETH)
    (M_SQ : MultitapePerfectSquareLowerBound.SquareDecider) (time : ℕ → ℕ)
    (hRec : M_SQ.RecognizesIn time) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (L : ℝ) * Real.sqrt (Real.logb 2 L) ≤ (time L : ℝ) :=
  MultitapePerfectSquareLowerBound.multitape_nondet_perfectSquare_lower_bound
    mainOfWeakETH_bridge h_weak M_SQ time hRec

theorem verified_multitape_det_perfectSquare_lower_bound
    (h_weak : MultitapePerfectSquareLowerBound.OAI.Computability.MultitapeWeakETH.WeakETH)
    (M_SQ : MultitapePerfectSquareLowerBound.DetSquareDecider) (time : ℕ → ℕ)
    (hDec : M_SQ.DecidesIn time) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (L : ℝ) * Real.sqrt (Real.logb 2 L) ≤ (time L : ℝ) :=
  MultitapePerfectSquareLowerBound.multitape_det_perfectSquare_lower_bound
    mainOfWeakETH_bridge h_weak M_SQ time hDec

end Bridge.MultitapeWeakETH
