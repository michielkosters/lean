/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Effective Dynamical Mordell–Lang for Linear Endomorphisms

This module formalizes **Effective Dynamical Mordell–Lang for Linear Endomorphisms** over `ℚ`
assuming the `Alpoge.SkolemProblem` interface (`Deicyde/alpoge-dec14`,
`Arithmetic/project-03/src/Statements/SkolemProblem.lean`):

1. **`Alpoge.SkolemProblem` Interface**:
   Verbatim definitions of `recStep`, `recSeq`, `SkolemBound`, `recSeqList`, `SkolemDecidable`,
   and `SkolemZeroSet`.

2. **Part 1 — Effective Closure of Integer Linear Recurrences (`recSeqList`)**:
   - Companion-matrix identification (`recStep N c s = companionMatrix N c *ᵥ s`) and
     Cayley–Hamilton recurrence extraction (`Matrix.aeval_self_charpoly`) for any linear
     functional `k ↦ ∑ i, v i * (M ^ k *ᵥ x) i` of an integer matrix `M : Matrix (Fin n) (Fin n) ℤ`.
   - Computable (`Primrec`) polynomial-list determinant (`detPolyList` via Laplace expansion)
     matching `M.charpoly`, yielding a computable `matrixLinFuncRecurrence`.
   - Computable (`Primrec`) closure operations on `recSeqList` under constants, scalar multiples,
     negations, sums (`Matrix.fromBlocks`), and Hadamard products (`Matrix.kroneckerMap (· * ·)`).
   - Computable (`Primrec`) denominator-clearing homogenization for rational matrices
     `M : Matrix (Fin n) (Fin n) ℚ`, initial vectors `x : Fin n → ℚ`, and arbitrary
     multivariate polynomial expressions `P : PolyExpr n` (representing arbitrary
     `MvPolynomial (Fin n) ℤ`): producing `(c_P, u0_P) : List ℤ × List ℤ` with
     `∀ k, recSeqList c_P u0_P k = 0 ↔ MvPolynomial.eval (M ^ k *ᵥ x) (P.map (Int.castRingHom ℚ)) = 0`.

3. **Part 2 — Effective Boolean Algebra on Semilinear Sets**:
   - `CanonicalSemilinear` (`B`, `L`, `hL : 0 < L`, `low`, `res`) with `Primcodable` instance.
   - Computable (`Primrec`) conversions `ofRawSemilinear` and `toRawSemilinear` between
     `SkolemZeroSet`'s `(List ℕ × List (ℕ × ℕ))` and `CanonicalSemilinear`.
   - Computable (`Primrec`) Boolean operations `semilinearUnion`, `semilinearInter`,
     `semilinearCompl`, and decision procedures `semilinearNonempty` and `semilinearInfinite`.

4. **Part 3 — Effective Dynamical Mordell–Lang & Computable Decidability**:
   - `ConstructibleFormula n` (`atom`, `neg`, `and`, `or`) with `Primcodable` instance and
     semantics `Eval`.
   - Assuming `Alpoge.SkolemProblem.SkolemZeroSet`:
     - `orbitReturnSet_computable`: computable semilinear orbit return set.
     - `constructibleOrbitReachability_decidable`: `ComputablePred` deciding `∃ k, Eval (M ^ k *ᵥ x) Φ`.
     - `constructibleOrbitInfinitude_decidable`: `ComputablePred` deciding `{k | Eval (M ^ k *ᵥ x) Φ}.Infinite`.
-/

@[expose] public section

namespace TensorConsequences.EffectiveDynamicalMordellLang

/-! ## 1. `Alpoge.SkolemProblem` Interface (Verbatim) -/

namespace Alpoge

namespace SkolemProblem

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.Roth.Subspace

def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidable : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0

def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList p.1 p.2 k = 0 ↔
      k ∈ (Z p).1 ∨ ∃ progression ∈ (Z p).2,
        progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2

end Arithmetic.Roth.Subspace

end SkolemProblem

end Alpoge

open Alpoge.SkolemProblem.Arithmetic.Roth.Subspace
open scoped Matrix

/-! ## 2. Primitive Recursive Toolkit (`ℤ`, `List`, `RatCode`, `PolyExpr`) -/

section PrimrecToolkit

section IntAndListPrimrec

private def natPosPart (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 0

private def natNegPart (n : ℕ) : ℕ :=
  if n % 2 = 0 then 0 else n / 2 + 1

private def natEncodeDiff (p q : ℕ) : ℕ :=
  if q ≤ p then 2 * (p - q) else 2 * (q - p - 1) + 1

private lemma natPosPart_primrec : Primrec natPosPart :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_div.comp .id (Primrec.const 2)) (Primrec.const 0)

private lemma natNegPart_primrec : Primrec natNegPart :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (Primrec.const 2)) (Primrec.const 0))
    (Primrec.const 0) (Primrec.succ.comp (Primrec.nat_div.comp .id (Primrec.const 2)))

private lemma natEncodeDiff_primrec : Primrec₂ natEncodeDiff :=
  Primrec.to₂ <|
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (Primrec.succ.comp <| Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.pred.comp <| Primrec.nat_sub.comp Primrec.snd Primrec.fst))

private lemma ofNat_int_eq (n : ℕ) :
    Denumerable.ofNat ℤ n = (natPosPart n : ℤ) - (natNegPart n : ℤ) := by
  have hof : Denumerable.ofNat ℤ n = Equiv.intEquivNat.symm n := rfl
  rw [hof, Equiv.intEquivNat, Equiv.symm_trans_apply]
  have hdiv2 : n.div2 = n / 2 := Nat.div2_val n
  have hsum : n.bodd.toNat + 2 * n.div2 = n := Nat.bodd_add_div2 n
  have h1 : Equiv.natSumNatEquivNat.symm n =
      if n.bodd then Sum.inr n.div2 else Sum.inl n.div2 := by
    simp only [Equiv.natSumNatEquivNat, Equiv.boolProdNatEquivNat_symm_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.boolProdEquivSum_apply]
  rw [h1]
  cases hb : n.bodd
  · have hmod : n % 2 = 0 := by
      rw [hb] at hsum; simp only [Bool.toNat_false, zero_add] at hsum; omega
    simp only [Bool.false_eq_true, ↓reduceIte, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      natPosPart, natNegPart, hmod, hdiv2]
    change ((n / 2 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) - (0 : ℤ)
    omega
  · have hmod : n % 2 ≠ 0 := by
      rw [hb] at hsum; simp only [Bool.toNat_true] at hsum; omega
    simp only [↓reduceIte, Equiv.intEquivNatSumNat, Equiv.coe_fn_symm_mk,
      natPosPart, natNegPart, hmod, hdiv2]
    change Int.negSucc (n / 2) = (0 : ℤ) - ((n / 2 + 1 : ℕ) : ℤ)
    omega

private lemma encode_int_sub_nat (p q : ℕ) :
    Encodable.encode ((p : ℤ) - (q : ℤ)) = natEncodeDiff p q := by
  have henc : Encodable.encode ((p : ℤ) - (q : ℤ)) = Equiv.intEquivNat ((p : ℤ) - (q : ℤ)) := rfl
  rw [henc, Equiv.intEquivNat, Equiv.trans_apply]
  by_cases h : q ≤ p
  · have hdiff : (p : ℤ) - (q : ℤ) = Int.ofNat (p - q) := by
      rw [Int.ofNat_eq_natCast]; omega
    rw [hdiff]
    simp only [natEncodeDiff, h, ↓reduceIte]
    rfl
  · have hdiff : (p : ℤ) - (q : ℤ) = Int.negSucc (q - p - 1) := by omega
    rw [hdiff]
    simp only [natEncodeDiff, h, ↓reduceIte]
    rfl

private lemma primrec_int_of_diff (f : ℤ → ℤ → ℤ)
    (g₁ g₂ : ℕ × ℕ × ℕ × ℕ → ℕ) (hg₁ : Primrec g₁) (hg₂ : Primrec g₂)
    (hf : ∀ p₁ q₁ p₂ q₂ : ℕ,
      f ((p₁ : ℤ) - (q₁ : ℤ)) ((p₂ : ℤ) - (q₂ : ℤ)) =
        (g₁ (p₁, q₁, p₂, q₂) : ℤ) - (g₂ (p₁, q₁, p₂, q₂) : ℤ)) :
    Primrec₂ f := by
  rw [Primrec₂, Primrec.ofNat_iff, ← Primrec.encode_iff]
  have hunp : Primrec (fun nm : ℕ =>
      (natPosPart (Nat.unpair nm).1, natNegPart (Nat.unpair nm).1,
       natPosPart (Nat.unpair nm).2, natNegPart (Nat.unpair nm).2)) :=
    Primrec.pair (natPosPart_primrec.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.pair (natNegPart_primrec.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.pair (natPosPart_primrec.comp (Primrec.snd.comp Primrec.unpair))
          (natNegPart_primrec.comp (Primrec.snd.comp Primrec.unpair))))
  have hcomp : Primrec (fun nm : ℕ =>
      natEncodeDiff
        (g₁ (natPosPart (Nat.unpair nm).1, natNegPart (Nat.unpair nm).1,
             natPosPart (Nat.unpair nm).2, natNegPart (Nat.unpair nm).2))
        (g₂ (natPosPart (Nat.unpair nm).1, natNegPart (Nat.unpair nm).1,
             natPosPart (Nat.unpair nm).2, natNegPart (Nat.unpair nm).2))) :=
    natEncodeDiff_primrec.comp (hg₁.comp hunp) (hg₂.comp hunp)
  refine hcomp.of_eq fun nm => ?_
  have hof : Denumerable.ofNat (ℤ × ℤ) nm =
      (Denumerable.ofNat ℤ (Nat.unpair nm).1, Denumerable.ofNat ℤ (Nat.unpair nm).2) := by
    simp
  rw [hof, ofNat_int_eq, ofNat_int_eq, hf, encode_int_sub_nat]

lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_int_natCast : Primrec (Int.ofNat) := by
  rw [← Primrec.encode_iff]
  refine (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n => ?_
  have h : Int.ofNat n = (n : ℤ) - ((0 : ℕ) : ℤ) := by
    rw [Int.ofNat_eq_natCast]; omega
  rw [h, encode_int_sub_nat]
  simp [natEncodeDiff]

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  primrec_int_of_diff (· + ·) (fun x => x.1 + x.2.2.1) (fun x => x.2.1 + x.2.2.2)
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    fun p₁ q₁ p₂ q₂ => by push_cast; ring

lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  primrec_int_of_diff (· - ·) (fun x => x.1 + x.2.2.2) (fun x => x.2.1 + x.2.2.1)
    (Primrec.nat_add.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    fun p₁ q₁ p₂ q₂ => by push_cast; ring

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  primrec_int_of_diff (· * ·)
    (fun x => x.1 * x.2.2.1 + x.2.1 * x.2.2.2)
    (fun x => x.1 * x.2.2.2 + x.2.1 * x.2.2.1)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    fun p₁ q₁ p₂ q₂ => by push_cast; ring

lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) :=
  (primrec_int_sub.comp (Primrec.const 0) Primrec.id).of_eq fun z => by
    change (0 : ℤ) - z = -z; ring

lemma primrec_list_sum_int {α : Type} [Primcodable α] {f : α → List ℤ} (hf : Primrec f) :
    Primrec fun a => (f a).sum :=
  (Primrec.list_foldl hf (Primrec.const 0)
    (Primrec.to₂ (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).of_eq
    fun a => by
      dsimp
      rw [← List.sum_eq_foldl]

lemma primrec_list_replicate {α : Type} [Primcodable α] :
    Primrec₂ (@List.replicate α) :=
  (Primrec.nat_iterate Primrec.fst (Primrec.const ([] : List α))
    (Primrec.to₂ (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq
    fun ⟨n, a⟩ => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', List.replicate_succ, ih]

lemma primrec_list_drop {α : Type} [Primcodable α] :
    Primrec₂ (@List.drop α) := by
  have hdrop : ∀ (n : ℕ) (l : List α), (List.tail^[n] l) = l.drop n := by
    intro n l
    induction n generalizing l with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply]
      rw [ih l.tail]
      cases l <;> simp
  exact (Primrec.nat_iterate Primrec.fst Primrec.snd
    (Primrec.to₂ (Primrec.list_tail.comp Primrec.snd))).of_eq fun ⟨n, l⟩ => hdrop n l

lemma primrec_list_take {α : Type} [Primcodable α] :
    Primrec₂ (@List.take α) :=
  (Primrec.list_reverse.comp
    (primrec_list_drop.comp
      (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
      (Primrec.list_reverse.comp Primrec.snd))).of_eq fun ⟨n, l⟩ => by
    dsimp only
    rw [← List.reverse_take]
    simp

lemma primrec_list_eraseIdx {α : Type} [Primcodable α] :
    Primrec₂ (@List.eraseIdx α) :=
  (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp Primrec.fst))
    (Primrec.list_append.comp
      (primrec_list_take.comp Primrec.snd Primrec.fst)
      (primrec_list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst))
    Primrec.fst).of_eq fun ⟨l, n⟩ => by
    by_cases h : n < l.length
    · simp [h, List.eraseIdx_eq_take_drop_succ]
    · simp [h, List.eraseIdx_of_length_le (Nat.le_of_not_gt h)]

end IntAndListPrimrec

section RatCodes

/-- Effective code `(num, denPred)` for a rational number `num / (denPred + 1)`. -/
abbrev RatCode : Type := ℤ × ℕ

/-- Rational value denoted by a `RatCode`. -/
def RatCode.toRat (r : RatCode) : ℚ :=
  (r.1 : ℚ) / ((r.2 + 1 : ℕ) : ℚ)

/-- Canonical `RatCode` for an arbitrary rational number `q : ℚ`. -/
def Rat.toCode (q : ℚ) : RatCode :=
  (q.num, q.den - 1)

@[simp]
lemma RatCode.toRat_toCode (q : ℚ) : (Rat.toCode q).toRat = q := by
  simp only [RatCode.toRat, Rat.toCode]
  have hden : q.den ≠ 0 := q.den_nz
  have h1 : q.den - 1 + 1 = q.den := Nat.sub_add_cancel (Nat.pos_of_ne_zero hden)
  rw [h1]
  exact Rat.num_div_den q

/-- Effective code for an `n × n` rational matrix. -/
abbrev RatMatCode (n : ℕ) : Type := Fin n → Fin n → RatCode

/-- Effective code for a rational `n`-vector. -/
abbrev RatVecCode (n : ℕ) : Type := Fin n → RatCode

/-- Rational matrix denoted by `Mc : RatMatCode n`. -/
def RatMatCode.toMatrix {n : ℕ} (Mc : RatMatCode n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (Mc i j).toRat

/-- Rational vector denoted by `xc : RatVecCode n`. -/
def RatVecCode.toVec {n : ℕ} (xc : RatVecCode n) : Fin n → ℚ :=
  fun i => (xc i).toRat

/-- Canonical `RatMatCode n` for any `M : Matrix (Fin n) (Fin n) ℚ`. -/
def Matrix.toRatMatCode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : RatMatCode n :=
  fun i j => Rat.toCode (M i j)

/-- Canonical `RatVecCode n` for any `x : Fin n → ℚ`. -/
def Vec.toRatVecCode {n : ℕ} (x : Fin n → ℚ) : RatVecCode n :=
  fun i => Rat.toCode (x i)

@[simp]
lemma RatMatCode.toMatrix_toCode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.toRatMatCode M).toMatrix = M := by
  ext i j
  simp [RatMatCode.toMatrix, Matrix.toRatMatCode]

@[simp]
lemma RatVecCode.toVec_toCode {n : ℕ} (x : Fin n → ℚ) :
    (Vec.toRatVecCode x).toVec = x := by
  ext i
  simp [RatVecCode.toVec, Vec.toRatVecCode]

end RatCodes

section PolyExprAST

/-- Explicit AST representing arbitrary multivariate polynomials in `MvPolynomial (Fin n) ℤ`. -/
inductive PolyExpr (n : ℕ) : Type
  | const : ℤ → PolyExpr n
  | var : Fin n → PolyExpr n
  | add : PolyExpr n → PolyExpr n → PolyExpr n
  | neg : PolyExpr n → PolyExpr n
  | mul : PolyExpr n → PolyExpr n → PolyExpr n
  deriving DecidableEq

/-- Degree upper bound for denominator-clearing homogenization. -/
def PolyExpr.deg {n : ℕ} : PolyExpr n → ℕ
  | .const _ => 0
  | .var _ => 1
  | .add p q => max p.deg q.deg
  | .neg p => p.deg
  | .mul p q => p.deg + q.deg

/-- Interpretation of `PolyExpr n` as an element of `MvPolynomial (Fin n) ℤ`. -/
noncomputable def PolyExpr.toMvPoly {n : ℕ} : PolyExpr n → MvPolynomial (Fin n) ℤ
  | .const z => MvPolynomial.C z
  | .var i => MvPolynomial.X i
  | .add p q => p.toMvPoly + q.toMvPoly
  | .neg p => -p.toMvPoly
  | .mul p q => p.toMvPoly * q.toMvPoly

/-- Evaluation of `PolyExpr n` over a commutative ring `R`. -/
def PolyExpr.evalRing {n : ℕ} {R : Type*} [CommRing R] (y : Fin n → R) : PolyExpr n → R
  | .const z => (z : R)
  | .var i => y i
  | .add p q => p.evalRing y + q.evalRing y
  | .neg p => -p.evalRing y
  | .mul p q => p.evalRing y * q.evalRing y

lemma PolyExpr.evalRing_eq_mvPoly {n : ℕ} (y : Fin n → ℚ) (p : PolyExpr n) :
    p.evalRing y = MvPolynomial.eval y (p.toMvPoly.map (Int.castRingHom ℚ)) := by
  induction p with
  | const z => simp [PolyExpr.evalRing, PolyExpr.toMvPoly]
  | var i => simp [PolyExpr.evalRing, PolyExpr.toMvPoly]
  | add p q ihp ihq => simp [PolyExpr.evalRing, PolyExpr.toMvPoly, ihp, ihq]
  | neg p ihp => simp [PolyExpr.evalRing, PolyExpr.toMvPoly, ihp]
  | mul p q ihp ihq => simp [PolyExpr.evalRing, PolyExpr.toMvPoly, ihp, ihq]

theorem PolyExpr.toMvPoly_surjective {n : ℕ} :
    Function.Surjective (PolyExpr.toMvPoly (n := n)) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.const a, rfl⟩
  | add p q hp hq =>
    obtain ⟨ep, rfl⟩ := hp
    obtain ⟨eq, rfl⟩ := hq
    exact ⟨.add ep eq, rfl⟩
  | mul_X p i hp =>
    obtain ⟨ep, rfl⟩ := hp
    exact ⟨.mul ep (.var i), rfl⟩

def intEncodeDirect (z : ℤ) : ℕ :=
  match z with
  | Int.ofNat k => 2 * k
  | Int.negSucc k => 2 * k + 1

def intDecodeDirect (n : ℕ) : ℤ :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

private lemma intEncodeDirect_eq (z : ℤ) : intEncodeDirect z = Encodable.encode z := by
  have henc : Encodable.encode z = Equiv.intEquivNat z := rfl
  rw [henc]
  cases z with
  | ofNat k => rfl
  | negSucc k => rfl

private lemma intDecodeDirect_eq (n : ℕ) : intDecodeDirect n = Denumerable.ofNat ℤ n := by
  rw [ofNat_int_eq]
  dsimp only [intDecodeDirect, natPosPart, natNegPart]
  by_cases h : n % 2 = 0
  · simp [h, Int.ofNat_eq_natCast]
  · simp only [h, ↓reduceIte]
    change Int.negSucc (n / 2) = (0 : ℤ) - ((n / 2 + 1 : ℕ) : ℤ)
    omega

/-- Computable natural-number encoding of `PolyExpr n`. -/
def encodePolyExpr {n : ℕ} : PolyExpr n → ℕ
  | .const z => 5 * intEncodeDirect z
  | .var i => 5 * i.val + 1
  | .add p q => 5 * Nat.pair (encodePolyExpr p) (encodePolyExpr q) + 2
  | .neg p => 5 * encodePolyExpr p + 3
  | .mul p q => 5 * Nat.pair (encodePolyExpr p) (encodePolyExpr q) + 4

/-- Fuel-based computable decoder for `PolyExpr n`. -/
def decodePolyExprFuel (n : ℕ) : ℕ → ℕ → Option (PolyExpr n)
  | 0, _ => none
  | fuel + 1, m =>
    if m % 5 = 0 then some (.const (intDecodeDirect (m / 5)))
    else if m % 5 = 1 then if h : m / 5 < n then some (.var ⟨m / 5, h⟩) else none
    else if m % 5 = 2 then
      let ab := (m / 5).unpair
      match decodePolyExprFuel n fuel ab.1, decodePolyExprFuel n fuel ab.2 with
      | some p, some q => some (.add p q)
      | _, _ => none
    else if m % 5 = 3 then (decodePolyExprFuel n fuel (m / 5)).map .neg
    else
      let ab := (m / 5).unpair
      match decodePolyExprFuel n fuel ab.1, decodePolyExprFuel n fuel ab.2 with
      | some p, some q => some (.mul p q)
      | _, _ => none

/-- Computable decoder for `PolyExpr n`. -/
def decodePolyExpr (n m : ℕ) : Option (PolyExpr n) :=
  decodePolyExprFuel n (m + 1) m

private lemma intDecodeDirect_encodeDirect (z : ℤ) :
    intDecodeDirect (intEncodeDirect z) = z := by
  rw [intDecodeDirect_eq, intEncodeDirect_eq]
  exact Denumerable.ofNat_encode z

private lemma decodePolyExprFuel_mono (n fuel₁ fuel₂ m : ℕ) (hm : m < fuel₁) (hle : fuel₁ ≤ fuel₂) :
    decodePolyExprFuel n fuel₁ m = decodePolyExprFuel n fuel₂ m := by
  induction fuel₁ generalizing fuel₂ m with
  | zero => omega
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      have hle' : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
      dsimp only [decodePolyExprFuel]
      by_cases h0 : m % 5 = 0
      · simp only [h0, ↓reduceIte]
      · by_cases h1 : m % 5 = 1
        · simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte]
        · by_cases h2 : m % 5 = 2
          · have ha : (m / 5).unpair.1 < fuel₁ := by
              have := Nat.unpair_left_le (m / 5); omega
            have hb : (m / 5).unpair.2 < fuel₁ := by
              have := Nat.unpair_right_le (m / 5); omega
            simp only [h0, h1, ↓reduceIte]
            simp only [h2, ↓reduceIte, ih _ _ ha hle', ih _ _ hb hle']
          · by_cases h3 : m % 5 = 3
            · have ha : m / 5 < fuel₁ := by omega
              simp only [h0, h1, h2, ↓reduceIte]
              simp only [h3, ↓reduceIte, ih _ _ ha hle']
            · have ha : (m / 5).unpair.1 < fuel₁ := by
                have := Nat.unpair_left_le (m / 5); omega
              have hb : (m / 5).unpair.2 < fuel₁ := by
                have := Nat.unpair_right_le (m / 5); omega
              simp only [h0, h1, h2, h3, ↓reduceIte, ih _ _ ha hle', ih _ _ hb hle']

private lemma decodePolyExpr_eq_step (n m : ℕ) :
    decodePolyExpr n m =
      if m % 5 = 0 then some (.const (intDecodeDirect (m / 5)))
      else if m % 5 = 1 then if h : m / 5 < n then some (.var ⟨m / 5, h⟩) else none
      else if m % 5 = 2 then
        let ab := (m / 5).unpair
        match decodePolyExpr n ab.1, decodePolyExpr n ab.2 with
        | some p, some q => some (.add p q)
        | _, _ => none
      else if m % 5 = 3 then (decodePolyExpr n (m / 5)).map .neg
      else
        let ab := (m / 5).unpair
        match decodePolyExpr n ab.1, decodePolyExpr n ab.2 with
        | some p, some q => some (.mul p q)
        | _, _ => none := by
  dsimp only [decodePolyExpr]
  rw [decodePolyExprFuel]
  by_cases h0 : m % 5 = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : m % 5 = 1
    · simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte]
    · by_cases h2 : m % 5 = 2
      · have ha : (m / 5).unpair.1 < m := by have := Nat.unpair_left_le (m / 5); omega
        have hb : (m / 5).unpair.2 < m := by have := Nat.unpair_right_le (m / 5); omega
        simp only [h0, h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        rw [decodePolyExprFuel_mono n ((m / 5).unpair.1 + 1) m _ (by omega) (by omega),
            decodePolyExprFuel_mono n ((m / 5).unpair.2 + 1) m _ (by omega) (by omega)]
        rfl
      · by_cases h3 : m % 5 = 3
        · have ha : m / 5 < m := by omega
          simp only [h0, h1, h2, ↓reduceIte]
          simp only [h3, ↓reduceIte]
          rw [decodePolyExprFuel_mono n (m / 5 + 1) m _ (by omega) (by omega)]
        · have ha : (m / 5).unpair.1 < m := by have := Nat.unpair_left_le (m / 5); omega
          have hb : (m / 5).unpair.2 < m := by have := Nat.unpair_right_le (m / 5); omega
          simp only [h0, h1, h2, h3, ↓reduceIte]
          rw [decodePolyExprFuel_mono n ((m / 5).unpair.1 + 1) m _ (by omega) (by omega),
              decodePolyExprFuel_mono n ((m / 5).unpair.2 + 1) m _ (by omega) (by omega)]
          rfl

lemma decodePolyExpr_encode {n : ℕ} (p : PolyExpr n) :
    decodePolyExpr n (encodePolyExpr p) = some p := by
  induction p with
  | const z =>
    rw [encodePolyExpr, decodePolyExpr_eq_step]
    simp [intDecodeDirect_encodeDirect]
  | var i =>
    rw [encodePolyExpr, decodePolyExpr_eq_step]
    have hmod : (5 * i.val + 1) % 5 = 1 := by omega
    have hdiv : (5 * i.val + 1) / 5 = i.val := by omega
    simp [hmod, hdiv, i.isLt]
  | add p q ihp ihq =>
    rw [encodePolyExpr, decodePolyExpr_eq_step]
    have hmod : (5 * Nat.pair (encodePolyExpr p) (encodePolyExpr q) + 2) % 5 = 2 := by omega
    have hdiv : (5 * Nat.pair (encodePolyExpr p) (encodePolyExpr q) + 2) / 5 =
        Nat.pair (encodePolyExpr p) (encodePolyExpr q) := by omega
    simp [hmod, hdiv, ihp, ihq]
  | neg p ihp =>
    rw [encodePolyExpr, decodePolyExpr_eq_step]
    have hmod : (5 * encodePolyExpr p + 3) % 5 = 3 := by omega
    have hdiv : (5 * encodePolyExpr p + 3) / 5 = encodePolyExpr p := by omega
    simp [hmod, hdiv, ihp]
  | mul p q ihp ihq =>
    rw [encodePolyExpr, decodePolyExpr_eq_step]
    have hmod : (5 * Nat.pair (encodePolyExpr p) (encodePolyExpr q) + 4) % 5 = 4 := by omega
    have hdiv : (5 * Nat.pair (encodePolyExpr p) (encodePolyExpr q) + 4) / 5 =
        Nat.pair (encodePolyExpr p) (encodePolyExpr q) := by omega
    simp [hmod, hdiv, ihp, ihq]

lemma encode_decodePolyExpr_eq {n : ℕ} (m : ℕ) :
    ∀ p, decodePolyExpr n m = some p → encodePolyExpr p = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp
    rw [decodePolyExpr_eq_step] at hp
    by_cases h0 : m % 5 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      rw [encodePolyExpr, intEncodeDirect_eq, intDecodeDirect_eq, Denumerable.encode_ofNat]
      omega
    · by_cases h1 : m % 5 = 1
      · simp only [h0, ↓reduceIte] at hp
        simp only [h1, ↓reduceIte] at hp
        split_ifs at hp with hn
        simp only [Option.some.injEq] at hp
        subst hp
        change 5 * (m / 5) + 1 = m
        omega
      · by_cases h2 : m % 5 = 2
        · simp only [h0, h1, ↓reduceIte] at hp
          simp only [h2, ↓reduceIte] at hp
          cases hd1 : decodePolyExpr n (m / 5).unpair.1 with
          | none => simp [hd1] at hp
          | some p₁ =>
            cases hd2 : decodePolyExpr n (m / 5).unpair.2 with
            | none => simp [hd1, hd2] at hp
            | some p₂ =>
              simp only [hd1, hd2] at hp
              injection hp with hp
              subst hp
              have ha : (m / 5).unpair.1 < m := by have := Nat.unpair_left_le (m / 5); omega
              have hb : (m / 5).unpair.2 < m := by have := Nat.unpair_right_le (m / 5); omega
              rw [encodePolyExpr, ih _ ha p₁ hd1, ih _ hb p₂ hd2, Nat.pair_unpair]
              omega
        · by_cases h3 : m % 5 = 3
          · simp only [h0, h1, h2, ↓reduceIte] at hp
            simp only [h3, ↓reduceIte] at hp
            cases hd1 : decodePolyExpr n (m / 5) with
            | none => simp [hd1] at hp
            | some p₁ =>
              simp only [hd1, Option.map_some] at hp
              injection hp with hp
              subst hp
              have ha : m / 5 < m := by omega
              rw [encodePolyExpr, ih _ ha p₁ hd1]
              omega
          · simp only [h0, h1, h2, h3, ↓reduceIte] at hp
            cases hd1 : decodePolyExpr n (m / 5).unpair.1 with
            | none => simp [hd1] at hp
            | some p₁ =>
              cases hd2 : decodePolyExpr n (m / 5).unpair.2 with
              | none => simp [hd1, hd2] at hp
              | some p₂ =>
                simp only [hd1, hd2] at hp
                injection hp with hp
                subst hp
                have ha : (m / 5).unpair.1 < m := by have := Nat.unpair_left_le (m / 5); omega
                have hb : (m / 5).unpair.2 < m := by have := Nat.unpair_right_le (m / 5); omega
                have h4 : m % 5 = 4 := by
                  have hlt := Nat.mod_lt m (by omega : 0 < 5)
                  omega
                rw [encodePolyExpr, ih _ ha p₁ hd1, ih _ hb p₂ hd2, Nat.pair_unpair]
                omega

instance instEncodablePolyExpr {n : ℕ} : Encodable (PolyExpr n) where
  encode := encodePolyExpr
  decode := decodePolyExpr n
  encodek := decodePolyExpr_encode

lemma primrec_encode_decodePolyExpr {n : ℕ} :
    Nat.Primrec (fun m : ℕ => Encodable.encode (decodePolyExpr n m)) := by
  let tag (m : ℕ) : ℕ := if (decodePolyExpr n m).isSome then m + 1 else 0
  have htag_eq : ∀ m, Encodable.encode (decodePolyExpr n m) = tag m := by
    intro m
    cases hd : decodePolyExpr n m with
    | none => simp [tag, hd]
    | some p =>
      have henc : Encodable.encode p = encodePolyExpr p := rfl
      simp [tag, hd, henc, encode_decodePolyExpr_eq m p hd]
  have hstep : Primrec₂ (fun (_ : Unit) (prev : List ℕ) =>
      let m := prev.length
      let q := m / 5
      let r := m % 5
      some <|
        if r = 0 then m + 1
        else if r = 1 then if q < n then m + 1 else 0
        else if r = 2 then
          if prev.getD q.unpair.1 0 ≠ 0 ∧ prev.getD q.unpair.2 0 ≠ 0 then m + 1 else 0
        else if r = 3 then
          if prev.getD q 0 ≠ 0 then m + 1 else 0
        else
          if prev.getD q.unpair.1 0 ≠ 0 ∧ prev.getD q.unpair.2 0 ≠ 0 then m + 1 else 0) := by
    have hm : Primrec (fun p : Unit × List ℕ => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec (fun p : Unit × List ℕ => p.2.length / 5) :=
      Primrec.nat_div.comp hm (Primrec.const 5)
    have hr : Primrec (fun p : Unit × List ℕ => p.2.length % 5) :=
      Primrec.nat_mod.comp hm (Primrec.const 5)
    have h1 : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 5).unpair.1 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq))
    have h2 : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 5).unpair.2 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq))
    have h3 : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 5) (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd hq
    have hboth : PrimrecPred (fun p : Unit × List ℕ =>
        p.2.getD (p.2.length / 5).unpair.1 0 ≠ 0 ∧ p.2.getD (p.2.length / 5).unpair.2 0 ≠ 0) :=
      PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp h1 (Primrec.const 0)))
        (PrimrecPred.not (Primrec.eq.comp h2 (Primrec.const 0)))
    exact Primrec.to₂ <| Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.succ.comp hm)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
          (Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const n)) (Primrec.succ.comp hm) (Primrec.const 0))
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
            (Primrec.ite hboth (Primrec.succ.comp hm) (Primrec.const 0))
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3))
              (Primrec.ite (PrimrecPred.not (Primrec.eq.comp h3 (Primrec.const 0)))
                (Primrec.succ.comp hm) (Primrec.const 0))
              (Primrec.ite hboth (Primrec.succ.comp hm) (Primrec.const 0)))))
  have hprim : Primrec tag := by
    have h2 := Primrec.nat_strong_rec (fun (_ : Unit) m => tag m) hstep fun _ m => by
      simp only [List.length_map, List.length_range]
      have hget : ∀ k, k < m → ((List.range m).map tag).getD k 0 = tag k := by
        intro k hk
        simp [List.getD_eq_getElem?_getD, hk]
      dsimp only [tag]
      rw [decodePolyExpr_eq_step]
      by_cases h0 : m % 5 = 0
      · simp [h0]
      · by_cases h1 : m % 5 = 1
        · simp only [h0, ↓reduceIte]
          by_cases hqn : m / 5 < n <;> simp [h1, hqn]
        · by_cases h2 : m % 5 = 2
          · have ha : (m / 5).unpair.1 < m := by have := Nat.unpair_left_le (m / 5); omega
            have hb : (m / 5).unpair.2 < m := by have := Nat.unpair_right_le (m / 5); omega
            simp only [h0, ↓reduceIte]
            simp only [h1, ↓reduceIte]
            simp only [h2, ↓reduceIte, hget _ ha, hget _ hb, tag]
            cases decodePolyExpr n (m / 5).unpair.1 <;>
              cases decodePolyExpr n (m / 5).unpair.2 <;>
              simp
          · by_cases h3 : m % 5 = 3
            · have ha : m / 5 < m := by omega
              simp only [h0, h1, h2, ↓reduceIte]
              simp only [h3, ↓reduceIte, hget _ ha, tag]
              cases decodePolyExpr n (m / 5) <;> simp
            · have ha : (m / 5).unpair.1 < m := by have := Nat.unpair_left_le (m / 5); omega
              have hb : (m / 5).unpair.2 < m := by have := Nat.unpair_right_le (m / 5); omega
              simp only [h0, h1, h2, h3, ↓reduceIte, hget _ ha, hget _ hb, tag]
              cases decodePolyExpr n (m / 5).unpair.1 <;>
                cases decodePolyExpr n (m / 5).unpair.2 <;>
                simp
    exact h2.comp (Primrec.const ()) Primrec.id
  exact Primrec.nat_iff.1 (hprim.of_eq fun m => (htag_eq m).symm)

instance instPrimcodablePolyExpr {n : ℕ} : Primcodable (PolyExpr n) where
  prim := primrec_encode_decodePolyExpr

def polyChildren {n : ℕ} : PolyExpr n → List (PolyExpr n)
  | .const _ => []
  | .var _ => []
  | .add a b => [a, b]
  | .neg a => [a]
  | .mul a b => [a, b]

lemma polyChildren_primrec {n : ℕ} : Primrec (polyChildren (n := n)) := by
  have hm : Primrec (fun p : PolyExpr n => Encodable.encode p) := Primrec.encode
  have hq : Primrec (fun p : PolyExpr n => Encodable.encode p / 5) :=
    Primrec.nat_div.comp hm (Primrec.const 5)
  have hr : Primrec (fun p : PolyExpr n => Encodable.encode p % 5) :=
    Primrec.nat_mod.comp hm (Primrec.const 5)
  have hd1 : Primrec (fun p : PolyExpr n =>
      (Encodable.decode (α := PolyExpr n) (Encodable.encode p / 5).unpair.1).toList) :=
    Primrec.optionToList.comp (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp hq)))
  have hd2 : Primrec (fun p : PolyExpr n =>
      (Encodable.decode (α := PolyExpr n) (Encodable.encode p / 5).unpair.2).toList) :=
    Primrec.optionToList.comp (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp hq)))
  have hd3 : Primrec (fun p : PolyExpr n =>
      (Encodable.decode (α := PolyExpr n) (Encodable.encode p / 5)).toList) :=
    Primrec.optionToList.comp (Primrec.decode.comp hq)
  have hpair : Primrec (fun p : PolyExpr n =>
      (Encodable.decode (α := PolyExpr n) (Encodable.encode p / 5).unpair.1).toList ++
      (Encodable.decode (α := PolyExpr n) (Encodable.encode p / 5).unpair.2).toList) :=
    Primrec.list_append.comp hd1 hd2
  refine (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) hpair
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) hd3
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) hpair (Primrec.const [])))).of_eq fun p => ?_
  have henc : Encodable.encode p = encodePolyExpr p := rfl
  have hdec : ∀ k, Encodable.decode (α := PolyExpr n) k = decodePolyExpr n k := fun _ => rfl
  simp only [hdec]
  cases p with
  | const z =>
    simp [polyChildren, henc, encodePolyExpr, Nat.mul_mod_right]
  | var i =>
    have hmod : (5 * i.val + 1) % 5 = 1 := by omega
    simp [polyChildren, henc, encodePolyExpr, hmod]
  | add a b =>
    have hmod : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 2) % 5 = 2 := by omega
    have hdiv : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 2) / 5 =
        Nat.pair (encodePolyExpr a) (encodePolyExpr b) := by omega
    simp [polyChildren, henc, encodePolyExpr, hmod, hdiv, decodePolyExpr_encode]
  | neg a =>
    have hmod : (5 * encodePolyExpr a + 3) % 5 = 3 := by omega
    have hdiv : (5 * encodePolyExpr a + 3) / 5 = encodePolyExpr a := by omega
    simp [polyChildren, henc, encodePolyExpr, hmod, hdiv, decodePolyExpr_encode]
  | mul a b =>
    have hmod : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 4) % 5 = 4 := by omega
    have hdiv : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 4) / 5 =
        Nat.pair (encodePolyExpr a) (encodePolyExpr b) := by omega
    simp [polyChildren, henc, encodePolyExpr, hmod, hdiv, decodePolyExpr_encode]

private lemma encodePolyExpr_lt_of_mem_children {n : ℕ} (p : PolyExpr n) :
    ∀ c ∈ polyChildren p, Encodable.encode c < Encodable.encode p := by
  cases p with
  | const _ => simp [polyChildren]
  | var _ => simp [polyChildren]
  | add a b =>
    intro c hc
    have henc_c : Encodable.encode c = encodePolyExpr c := rfl
    have henc_p : Encodable.encode (PolyExpr.add a b) = encodePolyExpr (.add a b) := rfl
    have ha : encodePolyExpr a ≤ Nat.pair (encodePolyExpr a) (encodePolyExpr b) :=
      Nat.left_le_pair _ _
    have hb : encodePolyExpr b ≤ Nat.pair (encodePolyExpr a) (encodePolyExpr b) :=
      Nat.right_le_pair _ _
    rw [henc_c, henc_p, encodePolyExpr]
    simp only [polyChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  | neg a =>
    intro c hc
    have henc_c : Encodable.encode c = encodePolyExpr c := rfl
    have henc_p : Encodable.encode (PolyExpr.neg a) = encodePolyExpr (.neg a) := rfl
    rw [henc_c, henc_p, encodePolyExpr]
    simp only [polyChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; omega
  | mul a b =>
    intro c hc
    have henc_c : Encodable.encode c = encodePolyExpr c := rfl
    have henc_p : Encodable.encode (PolyExpr.mul a b) = encodePolyExpr (.mul a b) := rfl
    have ha : encodePolyExpr a ≤ Nat.pair (encodePolyExpr a) (encodePolyExpr b) :=
      Nat.left_le_pair _ _
    have hb : encodePolyExpr b ≤ Nat.pair (encodePolyExpr a) (encodePolyExpr b) :=
      Nat.right_le_pair _ _
    rw [henc_c, henc_p, encodePolyExpr]
    simp only [polyChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega

lemma primrec_polyExpr_deg {n : ℕ} : Primrec (PolyExpr.deg (n := n)) := by
  let g (p : PolyExpr n) (cs : List ℕ) : Option ℕ :=
    let r := Encodable.encode p % 5
    if r = 0 then some 0
    else if r = 1 then some 1
    else if r = 2 then some (max (cs.getD 0 0) (cs.getD 1 0))
    else if r = 3 then some (cs.getD 0 0)
    else some (cs.getD 0 0 + cs.getD 1 0)
  have hg : Primrec₂ g := by
    have hr : Primrec (fun q : PolyExpr n × List ℕ => Encodable.encode q.1 % 5) :=
      Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 5)
    have hc0 : Primrec (fun q : PolyExpr n × List ℕ => q.2.getD 0 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.const 0)
    have hc1 : Primrec (fun q : PolyExpr n × List ℕ => q.2.getD 1 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.const 1)
    exact (Primrec.to₂ <| Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (Primrec.const 0)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (Primrec.const 1)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (Primrec.nat_max.comp hc0 hc1)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) hc0
              (Primrec.nat_add.comp hc0 hc1))))).of_eq fun p cs => by
      dsimp only [g]
      split_ifs <;> rfl
  refine Primrec.nat_omega_rec' PolyExpr.deg Primrec.encode polyChildren_primrec hg
    encodePolyExpr_lt_of_mem_children fun p => ?_
  have henc : Encodable.encode p = encodePolyExpr p := rfl
  cases p with
  | const z =>
    simp [g, polyChildren, henc, encodePolyExpr, PolyExpr.deg, Nat.mul_mod_right]
  | var i =>
    have hmod : (5 * i.val + 1) % 5 = 1 := by omega
    simp [g, polyChildren, henc, encodePolyExpr, PolyExpr.deg, hmod]
  | add a b =>
    have hmod : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 2) % 5 = 2 := by omega
    simp [g, polyChildren, henc, encodePolyExpr, PolyExpr.deg, hmod]
  | neg a =>
    have hmod : (5 * encodePolyExpr a + 3) % 5 = 3 := by omega
    simp [g, polyChildren, henc, encodePolyExpr, PolyExpr.deg, hmod]
  | mul a b =>
    have hmod : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 4) % 5 = 4 := by omega
    simp [g, polyChildren, henc, encodePolyExpr, PolyExpr.deg, hmod]

end PolyExprAST

end PrimrecToolkit

/-! ## 3. Part 1 — Effective Closure of Integer Linear Recurrences (`recSeqList`) -/

section LinearRecurrences

section RecSeqProperties

lemma recStep_iterate_apply {N : ℕ} (c u0 : Fin N → ℤ) (hN : 0 < N) :
    ∀ (j : ℕ) (hj : j < N) (k : ℕ),
      ((recStep N c)^[k] u0) ⟨j, hj⟩ = recSeq N c u0 (k + j)
  | 0, hj, k => by
    simp [recSeq, hN]
  | j + 1, hj, k => by
    have hj' : j < N := Nat.lt_of_succ_lt hj
    have ih := recStep_iterate_apply c u0 hN j hj' (k + 1)
    rw [Function.iterate_succ_apply'] at ih
    have hstep : recStep N c ((recStep N c)^[k] u0) ⟨j, hj'⟩ =
        ((recStep N c)^[k] u0) ⟨j + 1, hj⟩ := by
      simp [recStep, hj]
    rw [hstep] at ih
    rw [ih]
    congr 1
    omega

lemma recSeq_lt_order {N : ℕ} (c u0 : Fin N → ℤ) {j : ℕ} (hj : j < N) :
    recSeq N c u0 j = u0 ⟨j, hj⟩ := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hj
  have h := recStep_iterate_apply c u0 hN j hj 0
  simpa using h.symm

private def finRevEquiv (N : ℕ) : Fin N ≃ Fin N where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

lemma recSeq_add_order {N : ℕ} (c u0 : Fin N → ℤ) (k : ℕ) (hN : 0 < N) :
    recSeq N c u0 (k + N) = ∑ j : Fin N, c (Fin.rev j) * recSeq N c u0 (k + j.val) := by
  have hN1 : N - 1 < N := Nat.sub_lt hN Nat.zero_lt_one
  have hk : k + N = (k + 1) + (N - 1) := by omega
  rw [hk, ← recStep_iterate_apply c u0 hN (N - 1) hN1 (k + 1)]
  rw [Function.iterate_succ_apply']
  have hnot : ¬ ((N - 1) + 1 < N) := by omega
  simp only [recStep, hnot, ↓reduceDIte]
  rw [← Equiv.sum_comp (finRevEquiv N)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [finRevEquiv, Equiv.coe_fn_mk, Fin.rev_rev]
  congr 1
  exact recStep_iterate_apply c u0 hN j.val j.isLt k

lemma recSeq_eq_of_recurrence {N : ℕ} (c u0 : Fin N → ℤ) (u : ℕ → ℤ)
    (hinit : ∀ j : Fin N, u j.val = u0 j)
    (hrec : ∀ k : ℕ, u (k + N) = ∑ j : Fin N, c (Fin.rev j) * u (k + j.val)) :
    ∀ k : ℕ, recSeq N c u0 k = u k := by
  by_cases hN : 0 < N
  · intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < N
      · rw [recSeq_lt_order c u0 hk, hinit ⟨k, hk⟩]
      · have hkge : N ≤ k := Nat.le_of_not_gt hk
        have hkm : (k - N) + N = k := Nat.sub_add_cancel hkge
        rw [← hkm, recSeq_add_order c u0 (k - N) hN, hrec (k - N)]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        exact ih ((k - N) + j.val) (by omega)
  · have hN0 : N = 0 := by omega
    subst hN0
    intro k
    have h0 := hrec k
    simp only [Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty] at h0
    simp [recSeq, h0]

/-- Companion matrix of a linear recurrence `c : Fin N → ℤ`. -/
def companionMatrix (N : ℕ) (c : Fin N → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  fun j l => if j.val + 1 < N then (if l.val = j.val + 1 then 1 else 0) else c (Fin.rev l)

lemma companionMatrix_mulVec (N : ℕ) (c s : Fin N → ℤ) :
    companionMatrix N c *ᵥ s = recStep N c s := by
  ext j
  simp only [Matrix.mulVec, dotProduct, companionMatrix, recStep]
  by_cases hj : j.val + 1 < N
  · simp only [hj, ↓reduceDIte, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · simp
    · intro l _ hl
      have hne : l.val ≠ j.val + 1 := fun h => hl (Fin.ext h)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceDIte]
    rw [← Equiv.sum_comp (finRevEquiv N)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [finRevEquiv]

lemma recStep_iterate_eq_companion_pow_mulVec (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) :
    (recStep N c)^[k] u0 = (companionMatrix N c ^ k) *ᵥ u0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← companionMatrix_mulVec]
    rw [pow_succ', Matrix.mulVec_mulVec]

lemma recSeq_eq_companion_mulVec {N : ℕ} (c u0 : Fin N → ℤ) (hN : 0 < N) (k : ℕ) :
    recSeq N c u0 k = ((companionMatrix N c ^ k) *ᵥ u0) ⟨0, hN⟩ := by
  simp only [recSeq, hN, ↓reduceDIte, recStep_iterate_eq_companion_pow_mulVec]

end RecSeqProperties

section CayleyHamilton

/-- For any integer matrix `M`, vector `x`, and linear functional `v`, the sequence
`u(k) = ∑ i, v i * (M ^ k *ᵥ x) i` satisfies the recurrence of `M.charpoly`. -/
theorem linearFunc_satisfies_charpoly {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (x v : Fin N → ℤ) :
    let c : Fin N → ℤ := fun i => -(M.charpoly.coeff (N - 1 - i.val))
    let u0 : Fin N → ℤ := fun j => ∑ i : Fin N, v i * (M ^ j.val *ᵥ x) i
    ∀ k : ℕ, recSeq N c u0 k = ∑ i : Fin N, v i * (M ^ k *ᵥ x) i := by
  intro c u0
  refine recSeq_eq_of_recurrence c u0 (fun k => ∑ i : Fin N, v i * (M ^ k *ᵥ x) i)
    (fun j => rfl) (fun k => ?_)
  have hch := Matrix.aeval_self_charpoly M
  have hdeg : M.charpoly.natDegree = N := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hmonic : M.charpoly.coeff N = 1 := by
    have hm := M.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hm
  have haeval : M.charpoly.aeval M =
      M ^ N + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ j.val := by
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hmonic, one_smul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j => M.charpoly.coeff j • M ^ j) N]
  rw [hch] at haeval
  have hmat : M ^ (k + N) + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ (k + j.val) = 0 := by
    have hmul : (M ^ N + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ j.val) * M ^ k = 0 := by
      rw [← haeval, zero_mul]
    rw [add_mul, Finset.sum_mul] at hmul
    rw [add_comm k N, pow_add]
    convert hmul using 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, add_comm k j.val, pow_add]
  have hvec : (M ^ (k + N) + ∑ j : Fin N, M.charpoly.coeff j.val • M ^ (k + j.val)) *ᵥ x = 0 := by
    rw [hmat, Matrix.zero_mulVec]
  rw [Matrix.add_mulVec, Matrix.sum_mulVec] at hvec
  have hdot : (∑ i : Fin N, v i *
      ((M ^ (k + N) *ᵥ x) i + ∑ j : Fin N, ((M.charpoly.coeff j.val • M ^ (k + j.val)) *ᵥ x) i)) = 0 := by
    have := congrArg (dotProduct v) hvec
    simpa only [dotProduct, Pi.add_apply, Finset.sum_apply, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero] using this
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hdot
  have hsum_eq : (∑ i : Fin N, ∑ j : Fin N, v i * ((M.charpoly.coeff j.val • M ^ (k + j.val)) *ᵥ x) i) =
      ∑ j : Fin N, M.charpoly.coeff j.val * (∑ i : Fin N, v i * (M ^ (k + j.val) *ᵥ x) i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum_eq] at hdot
  have htarget : ∑ i : Fin N, v i * (M ^ (k + N) *ᵥ x) i =
      ∑ j : Fin N, (-(M.charpoly.coeff j.val)) * (∑ i : Fin N, v i * (M ^ (k + j.val) *ᵥ x) i) := by
    simp only [neg_mul, Finset.sum_neg_distrib]
    omega
  rw [htarget]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [c]
  have hrev : (Fin.rev j).val = N - (j.val + 1) := Fin.val_rev j
  rw [hrev]
  have hidx : N - 1 - (N - (j.val + 1)) = j.val := by omega
  rw [hidx]

end CayleyHamilton

section PolyListAndCharpoly

/-- Polynomial addition on coefficient lists `a_0 + a_1 X + ...`. -/
def polyAdd (a b : List ℤ) : List ℤ :=
  (List.range (max a.length b.length)).map (fun i => a.getD i 0 + b.getD i 0)

/-- Polynomial scalar multiplication on coefficient lists. -/
def polyScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map (c * ·)

/-- Polynomial multiplication on coefficient lists. -/
def polyMul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun k =>
    ((List.range (k + 1)).map (fun i => a.getD i 0 * b.getD (k - i) 0)).sum

/-- Denotation of a coefficient list as a `Polynomial ℤ`. -/
noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

lemma polyOfList_coeff (l : List ℤ) (k : ℕ) :
    (polyOfList l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [polyOfList]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyOfList]
    | succ k =>
      simp only [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

lemma polyOfList_polyAdd (a b : List ℤ) :
    polyOfList (polyAdd a b) = polyOfList a + polyOfList b := by
  ext k
  rw [polyOfList_coeff, Polynomial.coeff_add, polyOfList_coeff, polyOfList_coeff]
  dsimp only [polyAdd]
  by_cases hk : k < max a.length b.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · have ha : a.length ≤ k := by omega
    have hb : b.length ≤ k := by omega
    have hge : (List.range (max a.length b.length)).length ≤ k := by
      rw [List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using hge),
        List.getElem?_eq_none ha, List.getElem?_eq_none hb]
    simp

lemma polyOfList_polyScale (c : ℤ) (a : List ℤ) :
    polyOfList (polyScale c a) = Polynomial.C c * polyOfList a := by
  induction a with
  | nil => simp [polyScale, polyOfList]
  | cons x xs ih =>
    simp only [polyScale, List.map_cons, polyOfList, map_mul]
    change Polynomial.C c * Polynomial.C x + Polynomial.X * polyOfList (polyScale c xs) =
      Polynomial.C c * (Polynomial.C x + Polynomial.X * polyOfList xs)
    rw [ih]
    ring

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma polyOfList_polyMul (a b : List ℤ) :
    polyOfList (polyMul a b) = polyOfList a * polyOfList b := by
  ext k
  rw [polyOfList_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [polyOfList_coeff]
  dsimp only [polyMul]
  by_cases hk : k < a.length + b.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    simp only [Option.map_some, Option.getD_some]
    rw [list_sum_map_range]
  · have hge : (List.range (a.length + b.length)).length ≤ k := by
      rw [List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [List.length_map, List.length_range] using hge)]
    simp only [Option.getD_none]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hia : i < a.length
    · have hib : b.length ≤ k - i := by omega
      rw [List.getD_eq_getElem?_getD (l := b), List.getElem?_eq_none hib]
      simp
    · rw [List.getD_eq_getElem?_getD (l := a), List.getElem?_eq_none (Nat.le_of_not_gt hia)]
      simp

lemma primrec_polyAdd : Primrec₂ polyAdd := by
  have hlen : Primrec (fun p : List ℤ × List ℤ => List.range (max p.1.length p.2.length)) :=
    Primrec.list_range.comp
      (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  exact Primrec.to₂ <| Primrec.list_map hlen <| Primrec.to₂ <|
    primrec_int_add.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_polyScale : Primrec₂ polyScale :=
  Primrec.to₂ <| Primrec.list_map Primrec.snd <| Primrec.to₂ <|
    primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

lemma primrec_polyMul : Primrec₂ polyMul := by
  have hlen : Primrec (fun p : List ℤ × List ℤ => List.range (p.1.length + p.2.length)) :=
    Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
  have hinner : Primrec₂ (fun (p : List ℤ × List ℤ) (k : ℕ) =>
      ((List.range (k + 1)).map (fun i => p.1.getD i 0 * p.2.getD (k - i) 0)).sum) := by
    refine Primrec.to₂ <| primrec_list_sum_int (α := (List ℤ × List ℤ) × ℕ) <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) <| Primrec.to₂ <|
        primrec_int_mul.comp
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec.to₂ <| Primrec.list_map hlen hinner

/-- Fuel-indexed Laplace expansion determinant on `List (List (List ℤ))`. -/
def detPolyListAux : ℕ → List (List (List ℤ)) → List ℤ
  | 0, _ => [1]
  | _, [] => [1]
  | fuel + 1, row0 :: rest =>
    (List.range row0.length).foldl
      (fun acc j =>
        let sign : ℤ := if j % 2 = 0 then 1 else -1
        let minor := rest.map (fun r => r.eraseIdx j)
        polyAdd acc (polyScale sign (polyMul (row0.getD j []) (detPolyListAux fuel minor))))
      []

/-- Computable Laplace-expansion determinant on `List (List (List ℤ))`. -/
def detPolyList (A : List (List (List ℤ))) : List ℤ :=
  detPolyListAux A.length A

private lemma detPolyListAux_eq_length (fuel : ℕ) (A : List (List (List ℤ)))
    (hfuel : A.length ≤ fuel) :
    detPolyListAux fuel A = detPolyList A := by
  induction fuel generalizing A with
  | zero =>
    have h0 : A = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    subst h0; rfl
  | succ fuel ih =>
    cases A with
    | nil => rfl
    | cons row0 rest =>
      have hrest : rest.length ≤ fuel := by simp at hfuel; omega
      change detPolyListAux (fuel + 1) (row0 :: rest) =
        detPolyListAux (rest.length + 1) (row0 :: rest)
      dsimp only [detPolyListAux]
      congr 1
      ext acc j
      have hmin_len : (rest.map (fun r => r.eraseIdx j)).length = rest.length := List.length_map _
      have h1 := ih (rest.map (fun r => r.eraseIdx j)) (by rw [hmin_len]; exact hrest)
      dsimp only [detPolyList] at h1
      rw [h1, hmin_len]

private lemma detPolyList_nil : detPolyList [] = [1] := rfl

private lemma detPolyList_cons (row0 : List (List ℤ)) (rest : List (List (List ℤ))) :
    detPolyList (row0 :: rest) =
      (List.range row0.length).foldl
        (fun acc j =>
          let sign : ℤ := if j % 2 = 0 then 1 else -1
          let minor := rest.map (fun r => r.eraseIdx j)
          polyAdd acc (polyScale sign (polyMul (row0.getD j []) (detPolyList minor))))
        [] := by
  unfold detPolyList
  simp only [List.length_cons, detPolyListAux]
  congr 1
  funext acc j
  congr 3
  exact detPolyListAux_eq_length rest.length (rest.map (fun r => r.eraseIdx j)) (by simp)

lemma primrec_detPolyList : Primrec detPolyList := by
  let children (A : List (List (List ℤ))) : List (List (List (List ℤ))) :=
    match A with
    | [] => []
    | row0 :: rest => (List.range row0.length).map (fun j => rest.map (fun r => r.eraseIdx j))
  have hchildren : Primrec children := by
    refine (Primrec.list_casesOn Primrec.id (Primrec.const ([] : List (List (List (List ℤ))))) <|
      Primrec.to₂ <|
        Primrec.list_map
          (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.to₂ <|
            Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) <| Primrec.to₂ <|
              primrec_list_eraseIdx.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).of_eq fun A => ?_
    cases A <;> rfl
  let step (A : List (List (List ℤ))) (minors : List (List ℤ)) : Option (List ℤ) :=
    match A with
    | [] => some [1]
    | row0 :: _ =>
      some <| (List.range row0.length).foldl
        (fun acc j =>
          let sign : ℤ := if j % 2 = 0 then 1 else -1
          polyAdd acc (polyScale sign (polyMul (row0.getD j []) (minors.getD j []))))
        []
  have hstep : Primrec₂ step := by
    have hcons : Primrec (fun q : (List (List (List ℤ)) × List (List ℤ)) ×
        (List (List ℤ) × List (List (List ℤ))) =>
        (List.range q.2.1.length).foldl
          (fun acc j =>
            let sign : ℤ := if j % 2 = 0 then 1 else -1
            polyAdd acc (polyScale sign (polyMul (q.2.1.getD j []) (q.1.2.getD j []))))
          []) := by
      have hrange : Primrec (fun q : (List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ))) => List.range q.2.1.length) :=
        Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      have hsign : Primrec (fun p : ((List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ)))) × (List ℤ × ℕ) =>
          if p.2.2 % 2 = 0 then (1 : ℤ) else -1) :=
        Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2))
          (Primrec.const 0)) (Primrec.const (1 : ℤ)) (Primrec.const (-1 : ℤ))
      have hrowj : Primrec (fun p : ((List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ)))) × (List ℤ × ℕ) =>
          p.1.2.1.getD p.2.2 []) :=
        (Primrec.list_getD ([] : List ℤ)).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)
      have hminj : Primrec (fun p : ((List (List (List ℤ)) × List (List ℤ)) ×
          (List (List ℤ) × List (List (List ℤ)))) × (List ℤ × ℕ) =>
          p.1.1.2.getD p.2.2 []) :=
        (Primrec.list_getD ([] : List ℤ)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)
      exact Primrec.list_foldl hrange (Primrec.const ([] : List ℤ)) <| Primrec.to₂ <|
        primrec_polyAdd.comp (Primrec.fst.comp Primrec.snd)
          (primrec_polyScale.comp hsign (primrec_polyMul.comp hrowj hminj))
    show Primrec (fun q : List (List (List ℤ)) × List (List ℤ) => step q.1 q.2)
    refine (Primrec.option_some.comp
      (Primrec.list_casesOn Primrec.fst (Primrec.const ([1] : List ℤ)) (Primrec.to₂ hcons))).of_eq ?_
    rintro ⟨A, minors⟩
    cases A <;> rfl
  refine Primrec.nat_omega_rec' detPolyList Primrec.list_length hchildren hstep ?_ ?_
  · intro A A' hA'
    cases A with
    | nil => simp [children] at hA'
    | cons row0 rest =>
      simp only [children, List.mem_map, List.mem_range] at hA'
      rcases hA' with ⟨j, _, rfl⟩
      simp [List.length_map]
  · intro A
    cases A with
    | nil => simp [step, detPolyList_nil]
    | cons row0 rest =>
      simp only [step, children, List.map_map, Option.some.injEq]
      rw [detPolyList_cons]
      have hcongr : ∀ (l : List ℕ) (acc : List ℤ),
          (∀ j ∈ l, j < row0.length) →
          l.foldl (fun acc j =>
            polyAdd acc (polyScale (if j % 2 = 0 then 1 else -1)
              (polyMul (row0.getD j []) (((List.range row0.length).map
                (detPolyList ∘ fun j => rest.map (fun r => r.eraseIdx j))).getD j [])))) acc =
          l.foldl (fun acc j =>
            polyAdd acc (polyScale (if j % 2 = 0 then 1 else -1)
              (polyMul (row0.getD j []) (detPolyList (rest.map (fun r => r.eraseIdx j)))))) acc := by
        intro l acc hl
        induction l generalizing acc with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.foldl_cons]
          have hx : x < row0.length := hl x (by simp)
          have hget : ((List.range row0.length).map
              (detPolyList ∘ fun j => rest.map (fun r => r.eraseIdx j))).getD x [] =
              detPolyList (rest.map (fun r => r.eraseIdx x)) := by
            simp [List.getD_eq_getElem?_getD, hx]
          rw [hget]
          exact ih _ fun y hy => hl y (by simp [hy])
      exact hcongr (List.range row0.length) [] fun j hj => List.mem_range.mp hj

private lemma eraseIdx_getD {α : Type*} (l : List α) (d : α) (j : Fin (n + 1)) (k : Fin n)
    (hl : l.length = n + 1) :
    (l.eraseIdx j.val).getD k.val d = l.getD (j.succAbove k).val d := by
  have hlen : (l.eraseIdx j.val).length = n := by
    rw [List.length_eraseIdx_of_lt (by omega), hl]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  by_cases h : k.val < j.val
  · have hlt : Fin.castSucc k < j := by simp [Fin.lt_def, h]
    have hsucc : (j.succAbove k).val = k.val := by
      simp [Fin.succAbove, hlt]
    rw [List.getElem_eraseIdx_of_lt (by omega) h]
    congr 1
    exact hsucc.symm
  · have hge : j.val ≤ k.val := Nat.le_of_not_gt h
    have hnot : ¬ (Fin.castSucc k < j) := by simp [Fin.lt_def]; omega
    have hsucc : (j.succAbove k).val = k.val + 1 := by
      simp [Fin.succAbove, hnot]
    rw [List.getElem_eraseIdx_of_ge (by omega) hge]
    congr 1
    exact hsucc.symm

lemma polyOfList_detPolyList :
    ∀ (N : ℕ) (A : List (List (List ℤ))),
      A.length = N → (∀ r ∈ A, r.length = N) →
      polyOfList (detPolyList A) =
        (Matrix.of (fun i j : Fin N => polyOfList ((A.getD i.val []).getD j.val []))).det
  | 0, [], _, _ => by
    rw [detPolyList_nil]
    simp [polyOfList]
  | 0, _ :: _, hlen, _ => by
    simp at hlen
  | N + 1, [], hlen, _ => by
    simp at hlen
  | N + 1, row0 :: rest, hlen, hrows => by
    have hrow0 : row0.length = N + 1 := hrows row0 (by simp)
    have hrest_len : rest.length = N := by simp at hlen; omega
    have hrest_rows : ∀ r ∈ rest, r.length = N + 1 := fun r hr => hrows r (by simp [hr])
    let M : Matrix (Fin (N + 1)) (Fin (N + 1)) (Polynomial ℤ) :=
      Matrix.of fun i j => polyOfList (((row0 :: rest).getD i.val []).getD j.val [])
    change polyOfList (detPolyList (row0 :: rest)) = M.det
    rw [Matrix.det_succ_row_zero M, detPolyList_cons]
    have hfold : ∀ (m : ℕ) (hm : m ≤ N + 1),
        polyOfList ((List.range m).foldl (fun acc j =>
          polyAdd acc (polyScale (if j % 2 = 0 then 1 else -1)
            (polyMul (row0.getD j []) (detPolyList (rest.map (fun r => r.eraseIdx j)))))) []) =
        ∑ j ∈ Finset.range m,
          (if hj : j < N + 1 then
            (-1 : Polynomial ℤ) ^ j * M 0 ⟨j, hj⟩ *
              (M.submatrix Fin.succ (Fin.succAbove ⟨j, hj⟩)).det
          else 0) := by
      intro m hm
      induction m with
      | zero => simp [polyOfList]
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
            polyOfList_polyAdd, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ]
        have hmN : m < N + 1 := hm
        simp only [hmN, ↓reduceDIte]
        congr 1
        rw [polyOfList_polyScale, polyOfList_polyMul]
        have hsign : (Polynomial.C (if m % 2 = 0 then (1 : ℤ) else -1) : Polynomial ℤ) = (-1) ^ m := by
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have h2 : (k + k) % 2 = 0 := by omega
            simp only [h2, ↓reduceIte, map_one]
            rw [← two_mul, pow_mul]
            simp
          · have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
            simp only [h2, ↓reduceIte, map_neg, map_one]
            rw [pow_add, pow_mul]
            simp
        have hM0 : M 0 ⟨m, hmN⟩ = polyOfList (row0.getD m []) := by
          simp [M]
        have hsub : polyOfList (detPolyList (rest.map (fun r => r.eraseIdx m))) =
            (M.submatrix Fin.succ (Fin.succAbove ⟨m, hmN⟩)).det := by
          have hminor_len : (rest.map (fun r => r.eraseIdx m)).length = N := by
            rw [List.length_map, hrest_len]
          have hminor_rows : ∀ r' ∈ rest.map (fun r => r.eraseIdx m), r'.length = N := by
            intro r' hr'
            rw [List.mem_map] at hr'
            rcases hr' with ⟨r, hr, rfl⟩
            rw [List.length_eraseIdx_of_lt (by rw [hrest_rows r hr]; exact hmN), hrest_rows r hr]
            omega
          rw [polyOfList_detPolyList N (rest.map (fun r => r.eraseIdx m)) hminor_len hminor_rows]
          congr 1
          ext i k
          simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.val_succ, M, List.getD_cons_succ]
          have hi : i.val < rest.length := by rw [hrest_len]; exact i.isLt
          rw [List.getD_eq_getElem?_getD (l := rest.map _), List.getElem?_map,
              List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
          rw [List.getD_eq_getElem?_getD (l := rest), List.getElem?_eq_getElem hi, Option.getD_some]
          rw [eraseIdx_getD _ [] ⟨m, hmN⟩ k (hrest_rows _ (List.getElem_mem hi))]
        rw [hsign, hM0, hsub]
        ring
    rw [hrow0, hfold (N + 1) le_rfl, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceDIte]

/-- Characteristic matrix `tI - M` represented as `List (List (List ℤ))`. -/
def charmatrixList (M : List (List ℤ)) : List (List (List ℤ)) :=
  let N := M.length
  (List.range N).map fun i =>
    (List.range N).map fun j =>
      let mij := (M.getD i []).getD j 0
      if i = j then [-mij, 1] else [-mij]

/-- Computable characteristic polynomial of a square matrix `M : List (List ℤ)`. -/
def charpolyList (M : List (List ℤ)) : List ℤ :=
  detPolyList (charmatrixList M)

lemma primrec_charmatrixList : Primrec charmatrixList := by
  have hlen : Primrec (fun M : List (List ℤ) => List.range M.length) :=
    Primrec.list_range.comp Primrec.list_length
  have hrow : Primrec₂ (fun (M : List (List ℤ)) (i : ℕ) =>
      (List.range M.length).map fun j =>
        let mij := (M.getD i []).getD j 0
        if i = j then [-mij, 1] else [-mij]) := by
    have hmij : Primrec (fun p : (List (List ℤ) × ℕ) × ℕ =>
        (p.1.1.getD p.1.2 []).getD p.2 (0 : ℤ)) :=
      (Primrec.list_getD (0 : ℤ)).comp
        ((Primrec.list_getD ([] : List ℤ)).comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd
    have hneg : Primrec (fun p : (List (List ℤ) × ℕ) × ℕ => -((p.1.1.getD p.1.2 []).getD p.2 (0 : ℤ))) :=
      primrec_int_neg.comp hmij
    exact Primrec.to₂ <| Primrec.list_map (hlen.comp Primrec.fst) <| Primrec.to₂ <|
      Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.list_cons.comp hneg (Primrec.const [(1 : ℤ)]))
        (Primrec.list_cons.comp hneg (Primrec.const ([] : List ℤ)))
  exact Primrec.list_map hlen hrow

lemma primrec_charpolyList : Primrec charpolyList :=
  primrec_detPolyList.comp primrec_charmatrixList

lemma polyOfList_charpolyList {N : ℕ} (M : List (List ℤ)) (hM : M.length = N) :
    polyOfList (charpolyList M) =
      (Matrix.of (fun i j : Fin N => (M.getD i.val []).getD j.val 0)).charpoly := by
  dsimp only [charpolyList]
  have hcl_len : (charmatrixList M).length = N := by
    simp [charmatrixList, hM]
  have hcl_rows : ∀ r ∈ charmatrixList M, r.length = N := by
    intro r hr
    simp only [charmatrixList, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, _, rfl⟩
    simp [hM]
  rw [polyOfList_detPolyList N (charmatrixList M) hcl_len hcl_rows]
  refine congrArg Matrix.det ?_
  ext1 i j
  simp only [Matrix.of_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply]
  have hi : i.val < M.length := by rw [hM]; exact i.isLt
  have hj : j.val < M.length := by rw [hM]; exact j.isLt
  dsimp only [charmatrixList]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, polyOfList, map_neg, mul_zero, add_zero, map_one, mul_one]
    ring
  · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hval, hij, ↓reduceIte, polyOfList, map_neg, mul_zero, add_zero]
    ring

end PolyListAndCharpoly

section LinearClosure

/-- Dot product of two integer lists. -/
def dotList (v w : List ℤ) : ℤ :=
  ((List.range (min v.length w.length)).map (fun i => v.getD i 0 * w.getD i 0)).sum

/-- Matrix-vector product on `List (List ℤ)` and `List ℤ`. -/
def matVecMulList (M : List (List ℤ)) (x : List ℤ) : List ℤ :=
  M.map (fun row => dotList row x)

/-- Convert a characteristic polynomial list to recurrence coefficients `c` of length `N`. -/
def charpolyToCoeffs (N : ℕ) (p : List ℤ) : List ℤ :=
  (List.range N).map (fun i => -(p.getD (N - 1 - i) 0))

/-- Computable `(c, u0)` for `k ↦ ∑ i, v i * (M ^ k *ᵥ x) i`. -/
def matrixLinFuncRecurrence (M : List (List ℤ)) (x v : List ℤ) : List ℤ × List ℤ :=
  let N := M.length
  let c := charpolyToCoeffs N (charpolyList M)
  let u0 := (List.range N).map (fun k => dotList v ((matVecMulList M)^[k] x))
  (c, u0)

lemma primrec_dotList : Primrec₂ dotList :=
  Primrec.to₂ <| primrec_list_sum_int <|
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
      (Primrec.to₂ <| primrec_int_mul.comp
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_matVecMulList : Primrec₂ matVecMulList :=
  Primrec.to₂ <| Primrec.list_map Primrec.fst <| Primrec.to₂ <|
    primrec_dotList.comp Primrec.snd (Primrec.snd.comp Primrec.fst)

lemma primrec_charpolyToCoeffs : Primrec₂ charpolyToCoeffs :=
  Primrec.to₂ <| Primrec.list_map (Primrec.list_range.comp Primrec.fst) <| Primrec.to₂ <|
    primrec_int_neg.comp
      ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))

lemma primrec_matrixLinFuncRecurrence :
    Primrec (fun p : List (List ℤ) × List ℤ × List ℤ => matrixLinFuncRecurrence p.1 p.2.1 p.2.2) := by
  have hc : Primrec (fun p : List (List ℤ) × List ℤ × List ℤ =>
      charpolyToCoeffs p.1.length (charpolyList p.1)) :=
    primrec_charpolyToCoeffs.comp (Primrec.list_length.comp Primrec.fst)
      (primrec_charpolyList.comp Primrec.fst)
  have hpow : Primrec₂ (fun (p : List (List ℤ) × List ℤ × List ℤ) (k : ℕ) =>
      (matVecMulList p.1)^[k] p.2.1) :=
    Primrec.to₂ <| Primrec.nat_iterate Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.to₂ <| primrec_matVecMulList.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  have hu0 : Primrec (fun p : List (List ℤ) × List ℤ × List ℤ =>
      (List.range p.1.length).map (fun k => dotList p.2.2 ((matVecMulList p.1)^[k] p.2.1))) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) <|
      Primrec.to₂ <| primrec_dotList.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) hpow
  exact Primrec.pair hc hu0

private lemma dotList_eq_sum {N : ℕ} (v w : List ℤ) (hv : v.length = N) (hw : w.length = N) :
    dotList v w = ∑ i : Fin N, v.getD i.val 0 * w.getD i.val 0 := by
  dsimp only [dotList]
  rw [hv, hw, min_self, list_sum_map_range]
  rw [← Fin.sum_univ_eq_sum_range _ N]

private lemma matVecMulList_length (M : List (List ℤ)) (x : List ℤ) :
    (matVecMulList M x).length = M.length := by
  simp [matVecMulList]

private lemma matVecMulList_eq {N : ℕ} (M : List (List ℤ)) (x : List ℤ)
    (hM : M.length = N) (hrows : ∀ r ∈ M, r.length = N) (hx : x.length = N) :
    ∀ i : Fin N, (matVecMulList M x).getD i.val 0 =
      (Matrix.of (fun a b : Fin N => (M.getD a.val []).getD b.val 0) *ᵥ
        (fun b : Fin N => x.getD b.val 0)) i := by
  intro i
  have hi : i.val < M.length := by rw [hM]; exact i.isLt
  dsimp only [matVecMulList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrow := hrows M[i.val] (List.getElem_mem hi)
  rw [dotList_eq_sum _ _ hrow hx]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem?_getD (l := M), List.getElem?_eq_getElem hi]
  simp

private lemma matVecMulList_iterate_eq {N : ℕ} (M : List (List ℤ)) (x : List ℤ)
    (hM : M.length = N) (hrows : ∀ r ∈ M, r.length = N) (hx : x.length = N) :
    ∀ k : ℕ, ((matVecMulList M)^[k] x).length = N ∧
      ∀ i : Fin N, ((matVecMulList M)^[k] x).getD i.val 0 =
        ((Matrix.of (fun a b : Fin N => (M.getD a.val []).getD b.val 0) ^ k) *ᵥ
          (fun b : Fin N => x.getD b.val 0)) i := by
  intro k
  induction k with
  | zero =>
    refine ⟨hx, fun i => by simp⟩
  | succ k ih =>
    rcases ih with ⟨hlen, hvec⟩
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [matVecMulList_length, hM], fun i => ?_⟩
    rw [matVecMulList_eq M _ hM hrows hlen i]
    have hveceq : (fun b : Fin N => ((matVecMulList M)^[k] x).getD b.val 0) =
        (Matrix.of (fun a b : Fin N => (M.getD a.val []).getD b.val 0) ^ k) *ᵥ
          (fun b : Fin N => x.getD b.val 0) := funext hvec
    rw [hveceq, pow_succ', Matrix.mulVec_mulVec]

private lemma recSeq_congr_len {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (c₁ : Fin N₁ → ℤ) (c₂ : Fin N₂ → ℤ) (u₁ : Fin N₁ → ℤ) (u₂ : Fin N₂ → ℤ)
    (hc : ∀ i : Fin N₁, c₁ i = c₂ (Fin.cast h i))
    (hu : ∀ i : Fin N₁, u₁ i = u₂ (Fin.cast h i)) (k : ℕ) :
    recSeq N₁ c₁ u₁ k = recSeq N₂ c₂ u₂ k := by
  subst h
  congr 1
  · ext i; exact hc i
  · ext i; exact hu i

theorem recSeqList_matrixLinFuncRecurrence {N : ℕ} (M : List (List ℤ)) (x v : List ℤ)
    (hM : M.length = N) (hrows : ∀ r ∈ M, r.length = N) (hx : x.length = N) (hv : v.length = N) :
    let res := matrixLinFuncRecurrence M x v
    let M_mat : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j => (M.getD i.val []).getD j.val 0
    let x_vec : Fin N → ℤ := fun i => x.getD i.val 0
    let v_vec : Fin N → ℤ := fun i => v.getD i.val 0
    ∀ k : ℕ, recSeqList res.1 res.2 k = ∑ i : Fin N, v_vec i * (M_mat ^ k *ᵥ x_vec) i := by
  intro res M_mat x_vec v_vec k
  subst hM
  dsimp only [res, matrixLinFuncRecurrence, recSeqList]
  have hclen : (charpolyToCoeffs M.length (charpolyList M)).length = M.length := by
    simp [charpolyToCoeffs]
  rw [← linearFunc_satisfies_charpoly M_mat x_vec v_vec k]
  refine recSeq_congr_len hclen _ _ _ _ ?_ ?_ k
  · intro i
    have hc_i : (charpolyToCoeffs M.length (charpolyList M)).get i =
        -((charpolyList M).getD (M.length - 1 - i.val) 0) := by
      change (charpolyToCoeffs M.length (charpolyList M))[i.val]'_ = _
      simp [charpolyToCoeffs]
    rw [hc_i, ← polyOfList_coeff, polyOfList_charpolyList M rfl]
    rfl
  · intro j
    have hj : j.val < M.length := by simpa [hclen] using j.isLt
    have hu_j : ((List.range M.length).map (fun m => dotList v ((matVecMulList M)^[m] x))).getD
          j.val 0 =
        dotList v ((matVecMulList M)^[j.val] x) := by
      simp [List.getD_eq_getElem?_getD, hj]
    change ((List.range M.length).map (fun m => dotList v ((matVecMulList M)^[m] x))).getD
          j.val 0 =
        ∑ i : Fin M.length, v_vec i * (M_mat ^ j.val *ᵥ x_vec) i
    rw [hu_j]
    obtain ⟨hlenj, hvecj⟩ := matVecMulList_iterate_eq M x rfl hrows hx j.val
    rw [dotList_eq_sum _ _ hv hlenj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvecj i]

/-- Companion matrix as `List (List ℤ)` for recurrence `c : List ℤ`. -/
def companionMatList (c : List ℤ) : List (List ℤ) :=
  let N := c.length
  (List.range N).map fun j =>
    (List.range N).map fun l =>
      if j + 1 < N then (if l = j + 1 then 1 else 0) else c.getD (N - 1 - l) 0

/-- Padded initial vector of length `N`. -/
def padVecList (N : ℕ) (u0 : List ℤ) : List ℤ :=
  (List.range N).map (fun i => u0.getD i 0)

/-- Standard basis vector `e_i` of length `N`. -/
def eVecList (N i : ℕ) : List ℤ :=
  (List.range N).map (fun j => if j = i then 1 else 0)

/-- Block-diagonal matrix `A ⊕ B` as `List (List ℤ)`. -/
def fromBlocksList (A B : List (List ℤ)) : List (List ℤ) :=
  A.map (fun row => row ++ List.replicate B.length 0) ++
    B.map (fun row => List.replicate A.length 0 ++ row)

/-- Kronecker product matrix `A ⊗ B` as `List (List ℤ)`. -/
def kroneckerList (A B : List (List ℤ)) : List (List ℤ) :=
  A.flatMap fun rowA =>
    B.map fun rowB =>
      rowA.flatMap fun a => rowB.map (fun b => a * b)

/-- Kronecker product vector `x ⊗ y` as `List ℤ`. -/
def vecKroneckerList (x y : List ℤ) : List ℤ :=
  x.flatMap fun a => y.map (fun b => a * b)

lemma primrec_companionMatList : Primrec companionMatList := by
  have hlen : Primrec (fun c : List ℤ => List.range c.length) :=
    Primrec.list_range.comp Primrec.list_length
  have hrow : Primrec₂ (fun (c : List ℤ) (j : ℕ) =>
      (List.range c.length).map fun l =>
        if j + 1 < c.length then (if l = j + 1 then (1 : ℤ) else 0)
        else c.getD (c.length - 1 - l) 0) := by
    have hlt : PrimrecPred (fun p : (List ℤ × ℕ) × ℕ => p.1.2 + 1 < p.1.1.length) :=
      Primrec.nat_lt.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
    have heq : PrimrecPred (fun p : (List ℤ × ℕ) × ℕ => p.2 = p.1.2 + 1) :=
      Primrec.eq.comp Primrec.snd (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
    have hc : Primrec (fun p : (List ℤ × ℕ) × ℕ =>
        p.1.1.getD (p.1.1.length - 1 - p.2) (0 : ℤ)) :=
      (Primrec.list_getD (0 : ℤ)).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp
          (Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const 1))
          Primrec.snd)
    exact Primrec.to₂ <| Primrec.list_map (hlen.comp Primrec.fst) <| Primrec.to₂ <|
      Primrec.ite hlt (Primrec.ite heq (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ))) hc
  exact Primrec.list_map hlen hrow

lemma primrec_padVecList : Primrec₂ padVecList :=
  Primrec.to₂ <| Primrec.list_map (Primrec.list_range.comp Primrec.fst) <| Primrec.to₂ <|
    (Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd

lemma primrec_eVecList : Primrec₂ eVecList :=
  Primrec.to₂ <| Primrec.list_map (Primrec.list_range.comp Primrec.fst) <| Primrec.to₂ <|
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ))

lemma primrec_fromBlocksList : Primrec₂ fromBlocksList := by
  have h1 : Primrec₂ (fun A B : List (List ℤ) =>
      A.map (fun row => row ++ List.replicate B.length 0)) :=
    Primrec.to₂ <| Primrec.list_map Primrec.fst <| Primrec.to₂ <|
      Primrec.list_append.comp Primrec.snd
        (primrec_list_replicate.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const (0 : ℤ)))
  have h2 : Primrec₂ (fun A B : List (List ℤ) =>
      B.map (fun row => List.replicate A.length 0 ++ row)) :=
    Primrec.to₂ <| Primrec.list_map Primrec.snd <| Primrec.to₂ <|
      Primrec.list_append.comp
        (primrec_list_replicate.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.const (0 : ℤ)))
        Primrec.snd
  exact Primrec.list_append.comp₂ h1 h2

lemma primrec_kroneckerList : Primrec₂ kroneckerList :=
  Primrec.to₂ <| Primrec.list_flatMap Primrec.fst <| Primrec.to₂ <|
    Primrec.list_map (Primrec.snd.comp Primrec.fst) <| Primrec.to₂ <|
      Primrec.list_flatMap (Primrec.snd.comp Primrec.fst) <| Primrec.to₂ <|
        Primrec.list_map (Primrec.snd.comp Primrec.fst) <| Primrec.to₂ <|
          primrec_int_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

lemma primrec_vecKroneckerList : Primrec₂ vecKroneckerList :=
  Primrec.to₂ <| Primrec.list_flatMap Primrec.fst <| Primrec.to₂ <|
    Primrec.list_map (Primrec.snd.comp Primrec.fst) <| Primrec.to₂ <|
      primrec_int_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

/-- Constant recurrence `k ↦ z`. -/
def constRecurrence (z : ℤ) : List ℤ × List ℤ :=
  ([1], [z])

/-- Scalar multiple recurrence `k ↦ a * u k`. -/
def scaleRecurrence (a : ℤ) (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (p.1, p.2.map (a * ·))

/-- Negated recurrence `k ↦ -u k`. -/
def negRecurrence (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (p.1, p.2.map (-·))

/-- Sum of two integer linear recurrences via block-diagonal companion matrices. -/
def addRecurrence (p₁ p₂ : List ℤ × List ℤ) : List ℤ × List ℤ :=
  if p₁.1.length = 0 then p₂
  else if p₂.1.length = 0 then p₁
  else
    let A₁ := companionMatList p₁.1
    let A₂ := companionMatList p₂.1
    let x₁ := padVecList p₁.1.length p₁.2
    let x₂ := padVecList p₂.1.length p₂.2
    let e₁ := eVecList p₁.1.length 0
    let e₂ := eVecList p₂.1.length 0
    matrixLinFuncRecurrence (fromBlocksList A₁ A₂) (x₁ ++ x₂) (e₁ ++ e₂)

/-- Hadamard product of two integer linear recurrences via Kronecker product. -/
def hadamardRecurrence (p₁ p₂ : List ℤ × List ℤ) : List ℤ × List ℤ :=
  if p₁.1.length = 0 then ([], [])
  else if p₂.1.length = 0 then ([], [])
  else
    let A₁ := companionMatList p₁.1
    let A₂ := companionMatList p₂.1
    let x₁ := padVecList p₁.1.length p₁.2
    let x₂ := padVecList p₂.1.length p₂.2
    let e₁ := eVecList p₁.1.length 0
    let e₂ := eVecList p₂.1.length 0
    matrixLinFuncRecurrence (kroneckerList A₁ A₂) (vecKroneckerList x₁ x₂) (vecKroneckerList e₁ e₂)

lemma primrec_constRecurrence : Primrec constRecurrence :=
  Primrec.pair (Primrec.const [1]) (Primrec.list_cons.comp Primrec.id (Primrec.const []))

lemma primrec_scaleRecurrence : Primrec₂ scaleRecurrence :=
  Primrec.to₂ <| Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.list_map (Primrec.snd.comp Primrec.snd)
      (Primrec.to₂ <| primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

lemma primrec_negRecurrence : Primrec negRecurrence :=
  Primrec.pair Primrec.fst
    (Primrec.list_map Primrec.snd (Primrec.to₂ <| primrec_int_neg.comp Primrec.snd))

lemma primrec_addRecurrence : Primrec₂ addRecurrence :=
  let h01 : PrimrecPred (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => q.1.1.length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0)
  let h02 : PrimrecPred (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => q.2.1.length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)
  let hA1 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => companionMatList q.1.1) :=
    primrec_companionMatList.comp (Primrec.fst.comp Primrec.fst)
  let hA2 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => companionMatList q.2.1) :=
    primrec_companionMatList.comp (Primrec.fst.comp Primrec.snd)
  let hx1 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      padVecList q.1.1.length q.1.2) :=
    primrec_padVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
  let hx2 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      padVecList q.2.1.length q.2.2) :=
    primrec_padVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  let he1 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      eVecList q.1.1.length 0) :=
    primrec_eVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0)
  let he2 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      eVecList q.2.1.length 0) :=
    primrec_eVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)
  let hrec := primrec_matrixLinFuncRecurrence.comp
    (Primrec.pair (primrec_fromBlocksList.comp hA1 hA2)
      (Primrec.pair (Primrec.list_append.comp hx1 hx2) (Primrec.list_append.comp he1 he2)))
  Primrec.to₂ <| Primrec.ite h01 Primrec.snd (Primrec.ite h02 Primrec.fst hrec)

lemma primrec_hadamardRecurrence : Primrec₂ hadamardRecurrence :=
  let h01 : PrimrecPred (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => q.1.1.length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0)
  let h02 : PrimrecPred (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => q.2.1.length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)
  let hA1 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => companionMatList q.1.1) :=
    primrec_companionMatList.comp (Primrec.fst.comp Primrec.fst)
  let hA2 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) => companionMatList q.2.1) :=
    primrec_companionMatList.comp (Primrec.fst.comp Primrec.snd)
  let hx1 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      padVecList q.1.1.length q.1.2) :=
    primrec_padVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
  let hx2 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      padVecList q.2.1.length q.2.2) :=
    primrec_padVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  let he1 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      eVecList q.1.1.length 0) :=
    primrec_eVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0)
  let he2 : Primrec (fun q : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      eVecList q.2.1.length 0) :=
    primrec_eVecList.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 0)
  let hrec := primrec_matrixLinFuncRecurrence.comp
    (Primrec.pair (primrec_kroneckerList.comp hA1 hA2)
      (Primrec.pair (primrec_vecKroneckerList.comp hx1 hx2) (primrec_vecKroneckerList.comp he1 he2)))
  Primrec.to₂ <| Primrec.ite h01 (Primrec.const ([], [])) (Primrec.ite h02 (Primrec.const ([], [])) hrec)

lemma recSeqList_constRecurrence (z : ℤ) (k : ℕ) :
    recSeqList (constRecurrence z).1 (constRecurrence z).2 k = z := by
  dsimp only [constRecurrence, recSeqList, recSeq]
  simp only [List.length_singleton, Nat.zero_lt_one, ↓reduceDIte]
  have hstep : ∀ s : Fin 1 → ℤ, recStep 1 (fun i => ([1] : List ℤ).get i) s = s := by
    intro s; ext j; fin_cases j; simp [recStep]
  have hit : ∀ m (s : Fin 1 → ℤ), (recStep 1 (fun i => ([1] : List ℤ).get i))^[m] s = s := by
    intro m s; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, hstep]
  rw [hit]
  simp

private lemma recStep_smul (N : ℕ) (c : Fin N → ℤ) (a : ℤ) (s : Fin N → ℤ) :
    recStep N c (a • s) = a • recStep N c s := by
  ext j
  simp only [recStep, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma recSeqList_scaleRecurrence (a : ℤ) (p : List ℤ × List ℤ) (k : ℕ) :
    recSeqList (scaleRecurrence a p).1 (scaleRecurrence a p).2 k = a * recSeqList p.1 p.2 k := by
  dsimp only [scaleRecurrence, recSeqList, recSeq]
  by_cases hN : 0 < p.1.length
  · simp only [hN, ↓reduceDIte]
    have hu : (fun i : Fin p.1.length => (p.2.map (a * ·)).getD i 0) =
        a • (fun i : Fin p.1.length => p.2.getD i 0) := by
      ext i
      by_cases hi : i.val < p.2.length
      · simp [List.getD_eq_getElem?_getD, hi]
      · simp [List.getD_eq_getElem?_getD, hi]
    rw [hu]
    have hit : ∀ m (s : Fin p.1.length → ℤ),
        (recStep p.1.length (fun i => p.1.get i))^[m] (a • s) =
          a • (recStep p.1.length (fun i => p.1.get i))^[m] s := by
      intro m s
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, recStep_smul]
    rw [hit]
    simp
  · simp [hN]

lemma recSeqList_negRecurrence (p : List ℤ × List ℤ) (k : ℕ) :
    recSeqList (negRecurrence p).1 (negRecurrence p).2 k = -recSeqList p.1 p.2 k := by
  have h := recSeqList_scaleRecurrence (-1) p k
  have hmap : p.2.map (-1 * ·) = p.2.map (-·) := by
    congr 1; ext z; ring
  simpa [negRecurrence, scaleRecurrence, hmap] using h

private lemma companionMatList_length (c : List ℤ) : (companionMatList c).length = c.length := by
  simp [companionMatList]

private lemma companionMatList_rows (c : List ℤ) :
    ∀ r ∈ companionMatList c, r.length = c.length := by
  intro r hr
  simp only [companionMatList, List.mem_map, List.mem_range] at hr
  rcases hr with ⟨j, _, rfl⟩
  simp

private lemma companionMatList_eq (c : List ℤ) :
    Matrix.of (fun i j : Fin c.length => ((companionMatList c).getD i.val []).getD j.val 0) =
      companionMatrix c.length (fun i => c.get i) := by
  ext i j
  simp only [Matrix.of_apply, companionMatList, companionMatrix]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_map, List.getElem?_range i.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [List.getElem?_map, List.getElem?_range j.isLt]
  simp only [Option.map_some, Option.getD_some]
  split_ifs with h1 h2
  · rfl
  · rfl
  · have hrev : (Fin.rev j).val = c.length - 1 - j.val := by rw [Fin.val_rev]; omega
    rw [List.getElem?_eq_getElem (by rw [← hrev]; exact (Fin.rev j).isLt)]
    simp [← hrev]

private lemma fromBlocksList_length (A B : List (List ℤ)) :
    (fromBlocksList A B).length = A.length + B.length := by
  simp [fromBlocksList]

private lemma fromBlocksList_rows (A B : List (List ℤ))
    (hA : ∀ r ∈ A, r.length = A.length) (hB : ∀ r ∈ B, r.length = B.length) :
    ∀ r ∈ fromBlocksList A B, r.length = A.length + B.length := by
  intro r hr
  simp only [fromBlocksList, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨ra, hra, rfl⟩ | ⟨rb, hrb, rfl⟩
  · simp [hA ra hra]
  · simp [hB rb hrb]

private lemma length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ a ∈ l, (f a).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx])), Nat.add_comm]

private lemma kroneckerList_length (A B : List (List ℤ)) :
    (kroneckerList A B).length = A.length * B.length := by
  dsimp only [kroneckerList]
  exact length_flatMap_const A _ B.length fun _ _ => List.length_map _

private lemma kroneckerList_rows (A B : List (List ℤ))
    (hA : ∀ r ∈ A, r.length = A.length) (hB : ∀ r ∈ B, r.length = B.length) :
    ∀ r ∈ kroneckerList A B, r.length = A.length * B.length := by
  intro r hr
  simp only [kroneckerList, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨ra, hra, rb, hrb, rfl⟩
  rw [length_flatMap_const ra _ B.length (fun _ _ => by rw [List.length_map, hB rb hrb]), hA ra hra]

private lemma vecKroneckerList_length (x y : List ℤ) :
    (vecKroneckerList x y).length = x.length * y.length := by
  dsimp only [vecKroneckerList]
  exact length_flatMap_const x _ y.length fun _ _ => List.length_map _

private lemma getD_append_finSum {N₁ N₂ : ℕ} (a b : List ℤ) (ha : a.length = N₁)
    (s : Fin N₁ ⊕ Fin N₂) :
    (a ++ b).getD (finSumFinEquiv s).val 0 =
      Sum.elim (fun i : Fin N₁ => a.getD i.val 0) (fun j : Fin N₂ => b.getD j.val 0) s := by
  cases s with
  | inl i =>
    have hi : i.val < a.length := by rw [ha]; exact i.isLt
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.elim_inl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]
  | inr j =>
    have hj : a.length ≤ N₁ + j.val := by rw [ha]; omega
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.elim_inr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj, List.getD_eq_getElem?_getD]
    rw [ha, Nat.add_sub_cancel_left]

private lemma fromBlocksList_getD_eq {N₁ N₂ : ℕ} (A B : List (List ℤ))
    (hA : A.length = N₁) (hB : B.length = N₂)
    (hAr : ∀ r ∈ A, r.length = N₁) (_hBr : ∀ r ∈ B, r.length = N₂)
    (s t : Fin N₁ ⊕ Fin N₂) :
    ((fromBlocksList A B).getD (finSumFinEquiv s).val []).getD (finSumFinEquiv t).val 0 =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin N₁ => (A.getD i.val []).getD j.val 0) 0 0
        (Matrix.of fun i j : Fin N₂ => (B.getD i.val []).getD j.val 0) s t := by
  cases s with
  | inl i =>
    have hi : i.val < (A.map (fun row => row ++ List.replicate B.length 0)).length := by
      rw [List.length_map, hA]; exact i.isLt
    have hrow_pick : (fromBlocksList A B).getD (finSumFinEquiv (m := N₁) (n := N₂) (Sum.inl i)).val [] =
        A[i.val]'(by rw [hA]; exact i.isLt) ++ List.replicate B.length 0 := by
      dsimp only [fromBlocksList]
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi, List.getElem?_map,
          List.getElem?_eq_getElem (l := A) (by rw [hA]; exact i.isLt)]
      rfl
    rw [hrow_pick]
    have hrow_len : A[i.val].length = N₁ := hAr A[i.val] (List.getElem_mem _)
    cases t with
    | inl j =>
      have hj : j.val < A[i.val].length := by rw [hrow_len]; exact j.isLt
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getD_eq_getElem?_getD (l := A),
          List.getElem?_eq_getElem (l := A) (by rw [hA]; exact i.isLt)]
      simp [List.getD_eq_getElem?_getD]
    | inr j =>
      have hj : A[i.val].length ≤ N₁ + j.val := by rw [hrow_len]; omega
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj, hrow_len, Nat.add_sub_cancel_left]
      by_cases hj' : j.val < B.length
      · simp [hj']
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | inr i =>
    have hi : (A.map (fun row => row ++ List.replicate B.length 0)).length ≤ N₁ + i.val := by
      rw [List.length_map, hA]; omega
    have hrow_pick : (fromBlocksList A B).getD (finSumFinEquiv (m := N₁) (n := N₂) (Sum.inr i)).val [] =
        List.replicate A.length 0 ++ B[i.val]'(by rw [hB]; exact i.isLt) := by
      dsimp only [fromBlocksList]
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right hi, List.length_map, hA, Nat.add_sub_cancel_left,
          List.getElem?_map, List.getElem?_eq_getElem (l := B) (by rw [hB]; exact i.isLt)]
      rfl
    rw [hrow_pick]
    cases t with
    | inl j =>
      have hj : j.val < (List.replicate A.length (0 : ℤ)).length := by
        rw [List.length_replicate, hA]; exact j.isLt
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left hj,
          List.getElem?_replicate]
      simp [hA, j.isLt]
    | inr j =>
      have hj : (List.replicate A.length (0 : ℤ)).length ≤ N₁ + j.val := by
        rw [List.length_replicate, hA]; omega
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right hj,
          List.length_replicate, hA, Nat.add_sub_cancel_left,
          List.getD_eq_getElem?_getD (l := B),
          List.getElem?_eq_getElem (l := B) (by rw [hB]; exact i.isLt)]
      simp [List.getD_eq_getElem?_getD]

private lemma fromBlocks_mulVec_elim {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℤ) (B : Matrix n n ℤ) (x : m → ℤ) (y : n → ℤ) :
    Matrix.fromBlocks A 0 0 B *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (B *ᵥ y) := by
  ext (i | j)
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

private lemma fromBlocks_pow_mulVec_elim {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℤ) (B : Matrix n n ℤ) (x : m → ℤ) (y : n → ℤ) (k : ℕ) :
    (Matrix.fromBlocks A 0 0 B ^ k) *ᵥ Sum.elim x y = Sum.elim (A ^ k *ᵥ x) (B ^ k *ᵥ y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, fromBlocks_mulVec_elim, pow_succ', pow_succ',
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma reindex_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (B : Matrix m m ℤ) (k : ℕ) :
    (Matrix.reindex e e B) ^ k = Matrix.reindex e e (B ^ k) := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ', ih, pow_succ']
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp

lemma recSeqList_addRecurrence (p₁ p₂ : List ℤ × List ℤ) (k : ℕ) :
    recSeqList (addRecurrence p₁ p₂).1 (addRecurrence p₁ p₂).2 k =
      recSeqList p₁.1 p₁.2 k + recSeqList p₂.1 p₂.2 k := by
  dsimp only [addRecurrence]
  by_cases h1 : p₁.1.length = 0
  · have hz : recSeqList p₁.1 p₁.2 k = 0 := by simp [recSeqList, recSeq, h1]
    simp [h1, hz]
  · by_cases h2 : p₂.1.length = 0
    · have hz : recSeqList p₂.1 p₂.2 k = 0 := by simp [recSeqList, recSeq, h2]
      simp [h1, h2, hz]
    · simp only [h1, h2, ↓reduceIte]
      have hN₁ : 0 < p₁.1.length := Nat.pos_of_ne_zero h1
      have hN₂ : 0 < p₂.1.length := Nat.pos_of_ne_zero h2
      set A₁ := companionMatList p₁.1
      set A₂ := companionMatList p₂.1
      set x₁ := padVecList p₁.1.length p₁.2
      set x₂ := padVecList p₂.1.length p₂.2
      set e₁ := eVecList p₁.1.length 0
      set e₂ := eVecList p₂.1.length 0
      have hA1_len : A₁.length = p₁.1.length := companionMatList_length _
      have hA2_len : A₂.length = p₂.1.length := companionMatList_length _
      have hA1_rows : ∀ r ∈ A₁, r.length = p₁.1.length := companionMatList_rows _
      have hA2_rows : ∀ r ∈ A₂, r.length = p₂.1.length := companionMatList_rows _
      have hx1_len : x₁.length = p₁.1.length := by simp [x₁, padVecList]
      have hx2_len : x₂.length = p₂.1.length := by simp [x₂, padVecList]
      have he1_len : e₁.length = p₁.1.length := by simp [e₁, eVecList]
      have he2_len : e₂.length = p₂.1.length := by simp [e₂, eVecList]
      have hfb_len : (fromBlocksList A₁ A₂).length = p₁.1.length + p₂.1.length := by
        rw [fromBlocksList_length, hA1_len, hA2_len]
      have hfb_rows : ∀ r ∈ fromBlocksList A₁ A₂, r.length = p₁.1.length + p₂.1.length := by
        have := fromBlocksList_rows A₁ A₂ (by simpa [hA1_len] using hA1_rows)
          (by simpa [hA2_len] using hA2_rows)
        simpa [hA1_len, hA2_len] using this
      have hx_len : (x₁ ++ x₂).length = p₁.1.length + p₂.1.length := by
        rw [List.length_append, hx1_len, hx2_len]
      have he_len : (e₁ ++ e₂).length = p₁.1.length + p₂.1.length := by
        rw [List.length_append, he1_len, he2_len]
      rw [recSeqList_matrixLinFuncRecurrence (fromBlocksList A₁ A₂) (x₁ ++ x₂) (e₁ ++ e₂)
        hfb_len hfb_rows hx_len he_len k]
      rw [← Equiv.sum_comp finSumFinEquiv]
      let B₁ := companionMatrix p₁.1.length (fun i => p₁.1.get i)
      let B₂ := companionMatrix p₂.1.length (fun i => p₂.1.get i)
      let B := Matrix.fromBlocks B₁ 0 0 B₂
      have hM_eq : Matrix.of (fun i j : Fin (p₁.1.length + p₂.1.length) =>
            ((fromBlocksList A₁ A₂).getD i.val []).getD j.val 0) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv B := by
        ext a b
        have ha : finSumFinEquiv (finSumFinEquiv.symm a) = a := finSumFinEquiv.apply_symm_apply a
        have hb : finSumFinEquiv (finSumFinEquiv.symm b) = b := finSumFinEquiv.apply_symm_apply b
        conv_lhs => rw [← ha, ← hb]
        rw [Matrix.of_apply, fromBlocksList_getD_eq A₁ A₂ hA1_len hA2_len hA1_rows hA2_rows]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, B, B₁, B₂]
        congr 1
        · exact companionMatList_eq p₁.1
        · exact companionMatList_eq p₂.1
      have hpow_eq : (Matrix.reindex finSumFinEquiv finSumFinEquiv B) ^ k =
          Matrix.reindex finSumFinEquiv finSumFinEquiv (B ^ k) :=
        reindex_pow finSumFinEquiv B k
      rw [hM_eq, hpow_eq]
      have hmul_reindex : ∀ (s : Fin p₁.1.length ⊕ Fin p₂.1.length),
          (Matrix.reindex finSumFinEquiv finSumFinEquiv (B ^ k) *ᵥ
            (fun i => (x₁ ++ x₂).getD i.val 0)) (finSumFinEquiv s) =
          (B ^ k *ᵥ Sum.elim (fun i => x₁.getD i.val 0) (fun j => x₂.getD j.val 0)) s := by
        intro s
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply]
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [getD_append_finSum x₁ x₂ hx1_len t, Equiv.symm_apply_apply]
      simp_rw [hmul_reindex, getD_append_finSum e₁ e₂ he1_len]
      dsimp only [B]
      simp_rw [fromBlocks_pow_mulVec_elim]
      rw [Fintype.sum_sum_type]
      congr 1
      · have he1_eq : ∀ i : Fin p₁.1.length, e₁.getD i.val 0 = if i = ⟨0, hN₁⟩ then 1 else 0 := by
          intro i
          simp only [e₁, eVecList, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Fin.ext_iff]
        have hx1_eq : (fun i : Fin p₁.1.length => x₁.getD i.val 0) = fun i => p₁.2.getD i.val 0 := by
          ext i; simp [x₁, padVecList, List.getD_eq_getElem?_getD, i.isLt]
        simp only [Sum.elim_inl, he1_eq, hx1_eq, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← recSeq_eq_companion_mulVec _ _ hN₁ k]
        rfl
      · have he2_eq : ∀ i : Fin p₂.1.length, e₂.getD i.val 0 = if i = ⟨0, hN₂⟩ then 1 else 0 := by
          intro i
          simp only [e₂, eVecList, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Fin.ext_iff]
        have hx2_eq : (fun i : Fin p₂.1.length => x₂.getD i.val 0) = fun i => p₂.2.getD i.val 0 := by
          ext i; simp [x₂, padVecList, List.getD_eq_getElem?_getD, i.isLt]
        simp only [Sum.elim_inr, he2_eq, hx2_eq, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← recSeq_eq_companion_mulVec _ _ hN₂ k]
        rfl

private lemma vecKroneckerList_getD {N₁ N₂ : ℕ} (x y : List ℤ) (hx : x.length = N₁) (hy : y.length = N₂)
    (p : Fin N₁ × Fin N₂) :
    (vecKroneckerList x y).getD (finProdFinEquiv p).val 0 = x.getD p.1.val 0 * y.getD p.2.val 0 := by
  have hp : (finProdFinEquiv p).val < (vecKroneckerList x y).length := by
    rw [vecKroneckerList_length, hx, hy]; exact (finProdFinEquiv p).isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  dsimp only [vecKroneckerList]
  have hflat : ∀ (M₁ : ℕ) (a : List ℤ) (ha : a.length = M₁)
      (i : Fin M₁) (j : Fin N₂),
        (a.flatMap (fun u => y.map (u * ·)))[j.val + N₂ * i.val]'(by
          rw [length_flatMap_const a _ N₂ (fun _ _ => by rw [List.length_map, hy]), ha]
          exact (finProdFinEquiv (i, j)).isLt) = a.getD i.val 0 * y.getD j.val 0 := by
    intro M₁ a
    induction a generalizing M₁ with
    | nil => intro ha i j; simp at ha; subst ha; exact absurd i.isLt (by omega)
    | cons u us ih =>
      intro ha i j
      simp only [List.flatMap_cons, List.length_cons] at ha ⊢
      rcases i with ⟨ival, hival⟩
      cases ival with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        rw [List.getElem_append_left (by rw [List.length_map, hy]; exact j.isLt)]
        simp [List.getD_eq_getElem?_getD, show j.val < y.length by rw [hy]; exact j.isLt]
      | succ k =>
        have hlen_u : (y.map (u * ·)).length = N₂ := by rw [List.length_map, hy]
        have hidx : (y.map (u * ·)).length ≤ j.val + N₂ * (k + 1) := by
          rw [hlen_u, Nat.mul_add, Nat.mul_one]; omega
        rw [List.getElem_append_right hidx]
        have hsub : j.val + N₂ * (k + 1) - (y.map (u * ·)).length = j.val + N₂ * k := by
          rw [hlen_u, Nat.mul_add, Nat.mul_one]; omega
        simp_rw [hsub]
        have ihk := ih us.length rfl ⟨k, by omega⟩ j
        simpa [List.getD_eq_getElem?_getD] using ihk
  simpa [finProdFinEquiv] using hflat N₁ x hx p.1 p.2

private lemma kroneckerList_getD_eq {N₁ N₂ : ℕ} (A B : List (List ℤ))
    (hA : A.length = N₁) (hB : B.length = N₂)
    (hAr : ∀ r ∈ A, r.length = N₁) (hBr : ∀ r ∈ B, r.length = N₂)
    (p q : Fin N₁ × Fin N₂) :
    ((kroneckerList A B).getD (finProdFinEquiv p).val []).getD (finProdFinEquiv q).val 0 =
      Matrix.kroneckerMap (· * ·)
        (Matrix.of fun i j : Fin N₁ => (A.getD i.val []).getD j.val 0)
        (Matrix.of fun i j : Fin N₂ => (B.getD i.val []).getD j.val 0) p q := by
  have hp : (finProdFinEquiv p).val < (kroneckerList A B).length := by
    rw [kroneckerList_length, hA, hB]; exact (finProdFinEquiv p).isLt
  have hrow_pick : (kroneckerList A B)[(finProdFinEquiv p).val]'hp =
      ((A.getD p.1.val []).flatMap fun a => (B.getD p.2.val []).map (fun b => a * b)) := by
    dsimp only [kroneckerList]
    have hflat : ∀ (M₁ : ℕ) (L : List (List ℤ)) (hL : L.length = M₁)
        (i : Fin M₁) (j : Fin N₂),
          (L.flatMap fun rA => B.map fun rB => rA.flatMap fun a => rB.map (a * ·))[j.val + N₂ * i.val]'(by
            rw [length_flatMap_const L _ N₂ (fun _ _ => by rw [List.length_map, hB]), hL]
            exact (finProdFinEquiv (i, j)).isLt) =
            (L.getD i.val []).flatMap fun a => (B.getD j.val []).map (a * ·) := by
      intro M₁ L
      induction L generalizing M₁ with
      | nil => intro hL i j; simp at hL; subst hL; exact absurd i.isLt (by omega)
      | cons rA rs ih =>
        intro hL i j
        simp only [List.flatMap_cons, List.length_cons] at hL ⊢
        rcases i with ⟨ival, hival⟩
        cases ival with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          rw [List.getElem_append_left (by rw [List.length_map, hB]; exact j.isLt)]
          simp [List.getD_eq_getElem?_getD, show j.val < B.length by rw [hB]; exact j.isLt]
        | succ k =>
          have hlen_r : (B.map fun rB => rA.flatMap fun a => rB.map (a * ·)).length = N₂ := by
            rw [List.length_map, hB]
          have hidx : (B.map fun rB => rA.flatMap fun a => rB.map (a * ·)).length ≤ j.val + N₂ * (k + 1) := by
            rw [hlen_r, Nat.mul_add, Nat.mul_one]; omega
          rw [List.getElem_append_right hidx]
          have hsub : j.val + N₂ * (k + 1) -
              (B.map fun rB => rA.flatMap fun a => rB.map (a * ·)).length = j.val + N₂ * k := by
            rw [hlen_r, Nat.mul_add, Nat.mul_one]; omega
          simp_rw [hsub]
          have ihk := ih rs.length rfl ⟨k, by omega⟩ j
          simpa [List.getD_eq_getElem?_getD] using ihk
    simpa [finProdFinEquiv] using hflat N₁ A hA p.1 p.2
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hp, Option.getD_some, hrow_pick]
  have hArp : (A.getD p.1.val []).length = N₁ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA]; exact p.1.isLt)]
    exact hAr _ (List.getElem_mem _)
  have hBrp : (B.getD p.2.val []).length = N₂ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hB]; exact p.2.isLt)]
    exact hBr _ (List.getElem_mem _)
  change (vecKroneckerList (A.getD p.1.val []) (B.getD p.2.val [])).getD (finProdFinEquiv q).val 0 = _
  rw [vecKroneckerList_getD _ _ hArp hBrp q]
  simp [Matrix.kroneckerMap_apply]

private lemma kronecker_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℤ) (B : Matrix n n ℤ) (x : m → ℤ) (y : n → ℤ) :
    Matrix.kroneckerMap (· * ·) A B *ᵥ (fun p => x p.1 * y p.2) =
      fun p => (A *ᵥ x) p.1 * (B *ᵥ y) p.2 := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  ring

private lemma kronecker_pow_mulVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℤ) (B : Matrix n n ℤ) (x : m → ℤ) (y : n → ℤ) (k : ℕ) :
    (Matrix.kroneckerMap (· * ·) A B ^ k) *ᵥ (fun p => x p.1 * y p.2) =
      fun p => (A ^ k *ᵥ x) p.1 * (B ^ k *ᵥ y) p.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, kronecker_mulVec, pow_succ', pow_succ',
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma recSeqList_hadamardRecurrence (p₁ p₂ : List ℤ × List ℤ) (k : ℕ) :
    recSeqList (hadamardRecurrence p₁ p₂).1 (hadamardRecurrence p₁ p₂).2 k =
      recSeqList p₁.1 p₁.2 k * recSeqList p₂.1 p₂.2 k := by
  dsimp only [hadamardRecurrence]
  by_cases h1 : p₁.1.length = 0
  · simp [h1, recSeqList, recSeq]
  · by_cases h2 : p₂.1.length = 0
    · simp [h1, h2, recSeqList, recSeq]
    · simp only [h1, h2, ↓reduceIte]
      have hN₁ : 0 < p₁.1.length := Nat.pos_of_ne_zero h1
      have hN₂ : 0 < p₂.1.length := Nat.pos_of_ne_zero h2
      set A₁ := companionMatList p₁.1
      set A₂ := companionMatList p₂.1
      set x₁ := padVecList p₁.1.length p₁.2
      set x₂ := padVecList p₂.1.length p₂.2
      set e₁ := eVecList p₁.1.length 0
      set e₂ := eVecList p₂.1.length 0
      have hA1_len : A₁.length = p₁.1.length := companionMatList_length _
      have hA2_len : A₂.length = p₂.1.length := companionMatList_length _
      have hA1_rows : ∀ r ∈ A₁, r.length = p₁.1.length := companionMatList_rows _
      have hA2_rows : ∀ r ∈ A₂, r.length = p₂.1.length := companionMatList_rows _
      have hx1_len : x₁.length = p₁.1.length := by simp [x₁, padVecList]
      have hx2_len : x₂.length = p₂.1.length := by simp [x₂, padVecList]
      have he1_len : e₁.length = p₁.1.length := by simp [e₁, eVecList]
      have he2_len : e₂.length = p₂.1.length := by simp [e₂, eVecList]
      have hk_len : (kroneckerList A₁ A₂).length = p₁.1.length * p₂.1.length := by
        rw [kroneckerList_length, hA1_len, hA2_len]
      have hk_rows : ∀ r ∈ kroneckerList A₁ A₂, r.length = p₁.1.length * p₂.1.length := by
        have := kroneckerList_rows A₁ A₂ (by simpa [hA1_len] using hA1_rows)
          (by simpa [hA2_len] using hA2_rows)
        simpa [hA1_len, hA2_len] using this
      have hxk_len : (vecKroneckerList x₁ x₂).length = p₁.1.length * p₂.1.length := by
        rw [vecKroneckerList_length, hx1_len, hx2_len]
      have hek_len : (vecKroneckerList e₁ e₂).length = p₁.1.length * p₂.1.length := by
        rw [vecKroneckerList_length, he1_len, he2_len]
      rw [recSeqList_matrixLinFuncRecurrence (kroneckerList A₁ A₂)
        (vecKroneckerList x₁ x₂) (vecKroneckerList e₁ e₂) hk_len hk_rows hxk_len hek_len k]
      rw [← Equiv.sum_comp finProdFinEquiv]
      let B₁ := companionMatrix p₁.1.length (fun i => p₁.1.get i)
      let B₂ := companionMatrix p₂.1.length (fun i => p₂.1.get i)
      let B := Matrix.kroneckerMap (· * ·) B₁ B₂
      have hM_eq : Matrix.of (fun i j : Fin (p₁.1.length * p₂.1.length) =>
            ((kroneckerList A₁ A₂).getD i.val []).getD j.val 0) =
          Matrix.reindex finProdFinEquiv finProdFinEquiv B := by
        ext a b
        have ha : finProdFinEquiv (finProdFinEquiv.symm a) = a := finProdFinEquiv.apply_symm_apply a
        have hb : finProdFinEquiv (finProdFinEquiv.symm b) = b := finProdFinEquiv.apply_symm_apply b
        conv_lhs => rw [← ha, ← hb]
        rw [Matrix.of_apply, kroneckerList_getD_eq A₁ A₂ hA1_len hA2_len hA1_rows hA2_rows]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, B, B₁, B₂]
        congr 2
        · exact companionMatList_eq p₁.1
        · exact companionMatList_eq p₂.1
      have hpow_eq : (Matrix.reindex finProdFinEquiv finProdFinEquiv B) ^ k =
          Matrix.reindex finProdFinEquiv finProdFinEquiv (B ^ k) :=
        reindex_pow finProdFinEquiv B k
      rw [hM_eq, hpow_eq]
      have hmul_reindex : ∀ (s : Fin p₁.1.length × Fin p₂.1.length),
          (Matrix.reindex finProdFinEquiv finProdFinEquiv (B ^ k) *ᵥ
            (fun i => (vecKroneckerList x₁ x₂).getD i.val 0)) (finProdFinEquiv s) =
          (B ^ k *ᵥ (fun t : Fin p₁.1.length × Fin p₂.1.length =>
            x₁.getD t.1.val 0 * x₂.getD t.2.val 0)) s := by
        intro s
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply]
        rw [← Equiv.sum_comp finProdFinEquiv]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [vecKroneckerList_getD x₁ x₂ hx1_len hx2_len t, Equiv.symm_apply_apply]
      simp_rw [hmul_reindex, vecKroneckerList_getD e₁ e₂ he1_len he2_len]
      dsimp only [B]
      rw [@kronecker_pow_mulVec _ _ _ _ _ _ B₁ B₂ (fun i => x₁.getD i.val 0) (fun j => x₂.getD j.val 0) k]
      have he1_eq : ∀ i : Fin p₁.1.length, e₁.getD i.val 0 = if i = ⟨0, hN₁⟩ then 1 else 0 := by
        intro i
        simp only [e₁, eVecList, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range i.isLt, Option.map_some, Option.getD_some, Fin.ext_iff]
      have he2_eq : ∀ j : Fin p₂.1.length, e₂.getD j.val 0 = if j = ⟨0, hN₂⟩ then 1 else 0 := by
        intro j
        simp only [e₂, eVecList, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range j.isLt, Option.map_some, Option.getD_some, Fin.ext_iff]
      have hx1_eq : (fun i : Fin p₁.1.length => x₁.getD i.val 0) = fun i => p₁.2.getD i.val 0 := by
        ext i; simp [x₁, padVecList, List.getD_eq_getElem?_getD, i.isLt]
      have hx2_eq : (fun j : Fin p₂.1.length => x₂.getD j.val 0) = fun j => p₂.2.getD j.val 0 := by
        ext j; simp [x₂, padVecList, List.getD_eq_getElem?_getD, j.isLt]
      simp_rw [he1_eq, he2_eq, hx1_eq, hx2_eq]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← recSeq_eq_companion_mulVec _ _ hN₁ k, ← recSeq_eq_companion_mulVec _ _ hN₂ k]
      rfl

end LinearClosure

section Homogenization

/-- Product of all denominators of entries in `Mc : RatMatCode n` (always `> 0`). -/
def matDenom {n : ℕ} (Mc : RatMatCode n) : ℕ :=
  (List.ofFn fun i : Fin n =>
    (List.ofFn fun j : Fin n => (Mc i j).2 + 1).prod).prod

/-- Product of all denominators of entries in `xc : RatVecCode n` (always `> 0`). -/
def vecDenom {n : ℕ} (xc : RatVecCode n) : ℕ :=
  (List.ofFn fun i : Fin n => (xc i).2 + 1).prod

lemma matDenom_pos {n : ℕ} (Mc : RatMatCode n) : 0 < matDenom Mc := by
  dsimp only [matDenom]
  refine List.prod_pos fun x hx => ?_
  rw [List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  refine List.prod_pos fun y hy => ?_
  rw [List.mem_ofFn] at hy
  rcases hy with ⟨j, rfl⟩
  omega

lemma vecDenom_pos {n : ℕ} (xc : RatVecCode n) : 0 < vecDenom xc := by
  dsimp only [vecDenom]
  refine List.prod_pos fun x hx => ?_
  rw [List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  omega

lemma dvd_matDenom {n : ℕ} (Mc : RatMatCode n) (i j : Fin n) :
    (Mc i j).2 + 1 ∣ matDenom Mc := by
  dsimp only [matDenom]
  refine dvd_trans ?_ (List.dvd_prod (List.mem_ofFn.mpr ⟨i, rfl⟩))
  exact List.dvd_prod (List.mem_ofFn.mpr ⟨j, rfl⟩)

lemma dvd_vecDenom {n : ℕ} (xc : RatVecCode n) (i : Fin n) :
    (xc i).2 + 1 ∣ vecDenom xc := by
  dsimp only [vecDenom]
  exact List.dvd_prod (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Denominator-cleared integer matrix `M_int` as `List (List ℤ)`. -/
def clearMatDenom {n : ℕ} (Mc : RatMatCode n) : List (List ℤ) :=
  let dM := matDenom Mc
  List.ofFn fun i : Fin n =>
    List.ofFn fun j : Fin n =>
      (Mc i j).1 * ((dM / ((Mc i j).2 + 1) : ℕ) : ℤ)

/-- Denominator-cleared integer vector `x_int` as `List ℤ`. -/
def clearVecDenom {n : ℕ} (xc : RatVecCode n) : List ℤ :=
  let dx := vecDenom xc
  List.ofFn fun i : Fin n =>
    (xc i).1 * ((dx / ((xc i).2 + 1) : ℕ) : ℤ)

/-- 1-term recurrence for `(d_x * d_M ^ k) ^ m = d_x ^ m * (d_M ^ m) ^ k`. -/
def scalePowRecurrence (dx dM m : ℕ) : List ℤ × List ℤ :=
  ([(dM ^ m : ℤ)], [(dx ^ m : ℤ)])

lemma recSeqList_scalePowRecurrence (dx dM m k : ℕ) :
    recSeqList (scalePowRecurrence dx dM m).1 (scalePowRecurrence dx dM m).2 k =
      ((dx * dM ^ k : ℕ) ^ m : ℤ) := by
  dsimp only [scalePowRecurrence, recSeqList, recSeq]
  simp only [List.length_singleton, Nat.zero_lt_one, ↓reduceDIte]
  have hit : ∀ (t : ℕ) (s : Fin 1 → ℤ),
      (recStep 1 (fun i => ([(dM ^ m : ℤ)] : List ℤ).get i))^[t] s ⟨0, Nat.zero_lt_one⟩ =
        ((dM ^ m : ℤ) ^ t) * s ⟨0, Nat.zero_lt_one⟩ := by
    intro t s
    induction t generalizing s with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply, ih (recStep 1 _ s)]
      have h0 : recStep 1 (fun i => ([(dM ^ m : ℤ)] : List ℤ).get i) s ⟨0, Nat.zero_lt_one⟩ =
          (dM ^ m : ℤ) * s ⟨0, Nat.zero_lt_one⟩ := by
        simp [recStep]
      rw [h0, pow_succ]
      ring
  rw [hit]
  simp only [List.getD_cons_zero]
  push_cast
  ring

/-- Computable compilation of `(Mc, xc, P)` into `(c_P, u0_P) : List ℤ × List ℤ`. -/
def compilePolyExprHomog {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n) :
    PolyExpr n → List ℤ × List ℤ
  | .const z => constRecurrence z
  | .var i => matrixLinFuncRecurrence (clearMatDenom Mc) (clearVecDenom xc) (eVecList n i.val)
  | .add p q =>
    let d := max p.deg q.deg
    let dx := vecDenom xc
    let dM := matDenom Mc
    addRecurrence
      (hadamardRecurrence (compilePolyExprHomog Mc xc p) (scalePowRecurrence dx dM (d - p.deg)))
      (hadamardRecurrence (compilePolyExprHomog Mc xc q) (scalePowRecurrence dx dM (d - q.deg)))
  | .neg p => negRecurrence (compilePolyExprHomog Mc xc p)
  | .mul p q => hadamardRecurrence (compilePolyExprHomog Mc xc p) (compilePolyExprHomog Mc xc q)

lemma primrec_matDenom {n : ℕ} : Primrec (matDenom (n := n)) := by
  have hrow : ∀ i : Fin n, Primrec (fun Mc : RatMatCode n =>
      (List.ofFn fun j : Fin n => (Mc i j).2 + 1).prod) := by
    intro i
    have hlist : Primrec (fun Mc : RatMatCode n =>
        List.ofFn fun j : Fin n => (Mc i j).2 + 1) :=
      Primrec.list_ofFn (n := n) fun j => Primrec.succ.comp (Primrec.snd.comp
        (Primrec.fin_app.comp (Primrec.fin_app.comp .id (Primrec.const i)) (Primrec.const j)))
    exact (Primrec.list_foldr hlist (Primrec.const 1)
      (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
      fun Mc => by simp [List.prod_eq_foldr]
  have houter : Primrec (fun Mc : RatMatCode n =>
      List.ofFn fun i : Fin n => (List.ofFn fun j : Fin n => (Mc i j).2 + 1).prod) :=
    Primrec.list_ofFn hrow
  exact (Primrec.list_foldr houter (Primrec.const 1)
    (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
    fun Mc => by simp [matDenom, List.prod_eq_foldr]

lemma primrec_vecDenom {n : ℕ} : Primrec (vecDenom (n := n)) := by
  have hlist : Primrec (fun xc : RatVecCode n => List.ofFn fun i : Fin n => (xc i).2 + 1) :=
    Primrec.list_ofFn (n := n) fun i =>
      Primrec.succ.comp (Primrec.snd.comp (Primrec.fin_app.comp .id (Primrec.const i)))
  exact (Primrec.list_foldr hlist (Primrec.const 1)
    (Primrec.to₂ <| Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq
    fun xc => by simp [vecDenom, List.prod_eq_foldr]

lemma primrec_clearMatDenom {n : ℕ} : Primrec (clearMatDenom (n := n)) := by
  have hentry : ∀ i j : Fin n, Primrec (fun Mc : RatMatCode n =>
      (Mc i j).1 * ((matDenom Mc / ((Mc i j).2 + 1) : ℕ) : ℤ)) := fun i j =>
    primrec_int_mul.comp
      (Primrec.fst.comp (Primrec.fin_app.comp (Primrec.fin_app.comp .id (Primrec.const i)) (Primrec.const j)))
      (primrec_int_natCast.comp (Primrec.nat_div.comp primrec_matDenom
        (Primrec.succ.comp (Primrec.snd.comp
          (Primrec.fin_app.comp (Primrec.fin_app.comp .id (Primrec.const i)) (Primrec.const j))))))
  have hrow : ∀ i : Fin n, Primrec (fun Mc : RatMatCode n =>
      List.ofFn fun j : Fin n => (Mc i j).1 * ((matDenom Mc / ((Mc i j).2 + 1) : ℕ) : ℤ)) :=
    fun i => Primrec.list_ofFn (hentry i)
  exact Primrec.list_ofFn hrow

lemma primrec_clearVecDenom {n : ℕ} : Primrec (clearVecDenom (n := n)) := by
  have hentry : ∀ i : Fin n, Primrec (fun xc : RatVecCode n =>
      (xc i).1 * ((vecDenom xc / ((xc i).2 + 1) : ℕ) : ℤ)) := fun i =>
    primrec_int_mul.comp
      (Primrec.fst.comp (Primrec.fin_app.comp .id (Primrec.const i)))
      (primrec_int_natCast.comp (Primrec.nat_div.comp primrec_vecDenom
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fin_app.comp .id (Primrec.const i))))))
  exact Primrec.list_ofFn hentry

lemma primrec_scalePowRecurrence :
    Primrec (fun p : ℕ × ℕ × ℕ => scalePowRecurrence p.1 p.2.1 p.2.2) :=
  Primrec.pair
    (Primrec.list_cons.comp
      (primrec_int_natCast.comp (primrec_nat_pow.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
      (Primrec.const []))
    (Primrec.list_cons.comp
      (primrec_int_natCast.comp (primrec_nat_pow.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
      (Primrec.const []))

/-- Flat homogenization data `(M_int, x_int), (dx, dM)` without `Fin` function arrows. -/
abbrev HomogData : Type := (List (List ℤ) × List ℤ) × (ℕ × ℕ)

/-- Extracts `HomogData` from rational matrix/vector codes. -/
def mkHomogData {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n) : HomogData :=
  ((clearMatDenom Mc, clearVecDenom xc), (vecDenom xc, matDenom Mc))

lemma primrec_mkHomogData {n : ℕ} :
    Primrec (fun p : RatMatCode n × RatVecCode n => mkHomogData p.1 p.2) :=
  Primrec.pair
    (Primrec.pair (primrec_clearMatDenom.comp Primrec.fst) (primrec_clearVecDenom.comp Primrec.snd))
    (Primrec.pair (primrec_vecDenom.comp Primrec.snd) (primrec_matDenom.comp Primrec.fst))

/-- Compilation on flat `HomogData` (identical to `compilePolyExprHomog`). -/
def compilePolyExprHomogOfData (n : ℕ) (hd : HomogData) : PolyExpr n → List ℤ × List ℤ
  | .const z => constRecurrence z
  | .var i => matrixLinFuncRecurrence hd.1.1 hd.1.2 (eVecList n i.val)
  | .add p q =>
    let d := max p.deg q.deg
    addRecurrence
      (hadamardRecurrence (compilePolyExprHomogOfData n hd p) (scalePowRecurrence hd.2.1 hd.2.2 (d - p.deg)))
      (hadamardRecurrence (compilePolyExprHomogOfData n hd q) (scalePowRecurrence hd.2.1 hd.2.2 (d - q.deg)))
  | .neg p => negRecurrence (compilePolyExprHomogOfData n hd p)
  | .mul p q => hadamardRecurrence (compilePolyExprHomogOfData n hd p) (compilePolyExprHomogOfData n hd q)

lemma compilePolyExprHomog_eq_ofData {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n) (P : PolyExpr n) :
    compilePolyExprHomog Mc xc P = compilePolyExprHomogOfData n (mkHomogData Mc xc) P := by
  induction P with
  | const z => rfl
  | var i => rfl
  | add p q ihp ihq => simp [compilePolyExprHomog, compilePolyExprHomogOfData, mkHomogData, ihp, ihq]
  | neg p ihp => simp [compilePolyExprHomog, compilePolyExprHomogOfData, ihp]
  | mul p q ihp ihq => simp [compilePolyExprHomog, compilePolyExprHomogOfData, ihp, ihq]

private lemma primrec_compilePolyExprHomogOfData {n : ℕ} :
    Primrec (fun p : HomogData × PolyExpr n => compilePolyExprHomogOfData n p.1 p.2) := by
  let F (q : HomogData × PolyExpr n) : List ℤ × List ℤ :=
    compilePolyExprHomogOfData n q.1 q.2
  let m (q : HomogData × PolyExpr n) : ℕ := Encodable.encode q.2
  let l (q : HomogData × PolyExpr n) : List (HomogData × PolyExpr n) :=
    (polyChildren q.2).map (fun c => (q.1, c))
  have hm : Primrec m := Primrec.encode.comp Primrec.snd
  have hl : Primrec l :=
    (Primrec.list_map (polyChildren_primrec.comp Primrec.snd)
      (Primrec.to₂ <| Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun _ => rfl
  let g (q : HomogData × PolyExpr n) (cs : List (List ℤ × List ℤ)) :
      Option (List ℤ × List ℤ) :=
    some <|
      let enc := Encodable.encode q.2
      let r := enc % 5
      let k := enc / 5
      if r = 0 then constRecurrence (intDecodeDirect k)
      else if r = 1 then
        matrixLinFuncRecurrence q.1.1.1 q.1.1.2 (eVecList n k)
      else if r = 2 then
        let ch := polyChildren q.2
        let p := ch.getD 0 (.const 0)
        let p' := ch.getD 1 (.const 0)
        let d := max p.deg p'.deg
        addRecurrence
          (hadamardRecurrence (cs.getD 0 ([], [])) (scalePowRecurrence q.1.2.1 q.1.2.2 (d - p.deg)))
          (hadamardRecurrence (cs.getD 1 ([], [])) (scalePowRecurrence q.1.2.1 q.1.2.2 (d - p'.deg)))
      else if r = 3 then
        negRecurrence (cs.getD 0 ([], []))
      else
        hadamardRecurrence (cs.getD 0 ([], [])) (cs.getD 1 ([], []))
  have hg : Primrec₂ g := by
    let α := (HomogData × PolyExpr n) × List (List ℤ × List ℤ)
    have henc : Primrec (fun p : α => Encodable.encode p.1.2) :=
      Primrec.encode.comp (Primrec.snd.comp Primrec.fst)
    have hr : Primrec (fun p : α => Encodable.encode p.1.2 % 5) :=
      Primrec.nat_mod.comp henc (Primrec.const 5)
    have hk : Primrec (fun p : α => Encodable.encode p.1.2 / 5) :=
      Primrec.nat_div.comp henc (Primrec.const 5)
    have hdecInt : Primrec (fun k : ℕ => intDecodeDirect k) :=
      (Primrec.ofNat ℤ).of_eq fun k => (intDecodeDirect_eq k).symm
    have hconst : Primrec (fun p : α =>
        constRecurrence (intDecodeDirect (Encodable.encode p.1.2 / 5))) :=
      (primrec_constRecurrence.comp (hdecInt.comp hk)).of_eq fun _ => rfl
    have hM_arg : Primrec (fun p : α => p.1.1.1.1) :=
      (Primrec.fst : Primrec (fun x : List (List ℤ) × List ℤ => x.1)).comp
        ((Primrec.fst : Primrec (fun x : HomogData => x.1)).comp
          ((Primrec.fst : Primrec (fun x : HomogData × PolyExpr n => x.1)).comp
            (Primrec.fst : Primrec (fun x : α => x.1))))
    have hx_arg : Primrec (fun p : α => p.1.1.1.2) :=
      (Primrec.snd : Primrec (fun x : List (List ℤ) × List ℤ => x.2)).comp
        ((Primrec.fst : Primrec (fun x : HomogData => x.1)).comp
          ((Primrec.fst : Primrec (fun x : HomogData × PolyExpr n => x.1)).comp
            (Primrec.fst : Primrec (fun x : α => x.1))))
    have he_arg : Primrec (fun p : α => eVecList n (Encodable.encode p.1.2 / 5)) :=
      (primrec_eVecList.comp (Primrec.const n) hk).of_eq fun _ => rfl
    have hvar_arg : Primrec (fun p : α =>
        (p.1.1.1.1, p.1.1.1.2, eVecList n (Encodable.encode p.1.2 / 5))) :=
      Primrec.pair hM_arg (Primrec.pair hx_arg he_arg)
    have hvar : Primrec (fun p : α =>
        matrixLinFuncRecurrence p.1.1.1.1 p.1.1.1.2 (eVecList n (Encodable.encode p.1.2 / 5))) :=
      (primrec_matrixLinFuncRecurrence.comp hvar_arg).of_eq fun _ => rfl
    have hch : Primrec (fun p : α => polyChildren p.1.2) :=
      (polyChildren_primrec.comp (Primrec.snd.comp Primrec.fst)).of_eq fun _ => rfl
    have hgetPoly : Primrec (fun q : List (PolyExpr n) × ℕ => q.1.getD q.2 (PolyExpr.const 0)) :=
      Primrec.list_getD (PolyExpr.const (0 : ℤ))
    have hp0 : Primrec (fun p : α => (polyChildren p.1.2).getD 0 (.const 0)) :=
      (hgetPoly.comp (hch.pair (Primrec.const 0))).of_eq fun _ => rfl
    have hp1 : Primrec (fun p : α => (polyChildren p.1.2).getD 1 (.const 0)) :=
      (hgetPoly.comp (hch.pair (Primrec.const 1))).of_eq fun _ => rfl
    have hd0 : Primrec (fun p : α => ((polyChildren p.1.2).getD 0 (.const 0)).deg) :=
      (primrec_polyExpr_deg.comp hp0).of_eq fun _ => rfl
    have hd1 : Primrec (fun p : α => ((polyChildren p.1.2).getD 1 (.const 0)).deg) :=
      (primrec_polyExpr_deg.comp hp1).of_eq fun _ => rfl
    have hd : Primrec (fun p : α => max ((polyChildren p.1.2).getD 0 (.const 0)).deg
        ((polyChildren p.1.2).getD 1 (.const 0)).deg) :=
      (Primrec.nat_max.comp hd0 hd1).of_eq fun _ => rfl
    have hdx : Primrec (fun p : α => p.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hdM : Primrec (fun p : α => p.1.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hgetPair : Primrec (fun q : List (List ℤ × List ℤ) × ℕ => q.1.getD q.2 ([], [])) :=
      Primrec.list_getD (([] : List ℤ), ([] : List ℤ))
    have hcs0 : Primrec (fun p : α => p.2.getD 0 ([], [])) :=
      (hgetPair.comp (Primrec.snd.pair (Primrec.const 0))).of_eq fun _ => rfl
    have hcs1 : Primrec (fun p : α => p.2.getD 1 ([], [])) :=
      (hgetPair.comp (Primrec.snd.pair (Primrec.const 1))).of_eq fun _ => rfl
    have hscale0 : Primrec (fun p : α => scalePowRecurrence p.1.1.2.1 p.1.1.2.2
        (max ((polyChildren p.1.2).getD 0 (.const 0)).deg
             ((polyChildren p.1.2).getD 1 (.const 0)).deg -
          ((polyChildren p.1.2).getD 0 (.const 0)).deg)) :=
      (primrec_scalePowRecurrence.comp (Primrec.pair hdx (Primrec.pair hdM (Primrec.nat_sub.comp hd hd0)))).of_eq
        fun _ => rfl
    have hscale1 : Primrec (fun p : α => scalePowRecurrence p.1.1.2.1 p.1.1.2.2
        (max ((polyChildren p.1.2).getD 0 (.const 0)).deg
             ((polyChildren p.1.2).getD 1 (.const 0)).deg -
          ((polyChildren p.1.2).getD 1 (.const 0)).deg)) :=
      (primrec_scalePowRecurrence.comp (Primrec.pair hdx (Primrec.pair hdM (Primrec.nat_sub.comp hd hd1)))).of_eq
        fun _ => rfl
    have hhad0 : Primrec (fun p : α => hadamardRecurrence (p.2.getD 0 ([], []))
        (scalePowRecurrence p.1.1.2.1 p.1.1.2.2
          (max ((polyChildren p.1.2).getD 0 (.const 0)).deg
               ((polyChildren p.1.2).getD 1 (.const 0)).deg -
            ((polyChildren p.1.2).getD 0 (.const 0)).deg))) :=
      (primrec_hadamardRecurrence.comp hcs0 hscale0).of_eq fun _ => rfl
    have hhad1 : Primrec (fun p : α => hadamardRecurrence (p.2.getD 1 ([], []))
        (scalePowRecurrence p.1.1.2.1 p.1.1.2.2
          (max ((polyChildren p.1.2).getD 0 (.const 0)).deg
               ((polyChildren p.1.2).getD 1 (.const 0)).deg -
            ((polyChildren p.1.2).getD 1 (.const 0)).deg))) :=
      (primrec_hadamardRecurrence.comp hcs1 hscale1).of_eq fun _ => rfl
    have hadd : Primrec (fun p : α =>
        addRecurrence
          (hadamardRecurrence (p.2.getD 0 ([], []))
            (scalePowRecurrence p.1.1.2.1 p.1.1.2.2
              (max ((polyChildren p.1.2).getD 0 (.const 0)).deg
                   ((polyChildren p.1.2).getD 1 (.const 0)).deg -
                ((polyChildren p.1.2).getD 0 (.const 0)).deg)))
          (hadamardRecurrence (p.2.getD 1 ([], []))
            (scalePowRecurrence p.1.1.2.1 p.1.1.2.2
              (max ((polyChildren p.1.2).getD 0 (.const 0)).deg
                   ((polyChildren p.1.2).getD 1 (.const 0)).deg -
                ((polyChildren p.1.2).getD 1 (.const 0)).deg)))) :=
      (primrec_addRecurrence.comp hhad0 hhad1).of_eq fun _ => rfl
    have hneg : Primrec (fun p : α => negRecurrence (p.2.getD 0 ([], []))) :=
      (primrec_negRecurrence.comp hcs0).of_eq fun _ => rfl
    have hmul : Primrec (fun p : α => hadamardRecurrence (p.2.getD 0 ([], [])) (p.2.getD 1 ([], []))) :=
      (primrec_hadamardRecurrence.comp hcs0 hcs1).of_eq fun _ => rfl
    have hbody :=
      Primrec.option_some.comp <|
        Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) hconst
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hvar
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) hadd
              (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) hneg hmul)))
    exact Primrec.to₂ (hbody.of_eq fun _ => rfl)
  refine Primrec.nat_omega_rec' F hm hl hg ?_ ?_
  · intro q q' hq'
    simp only [l, List.mem_map] at hq'
    rcases hq' with ⟨c, hc, rfl⟩
    exact encodePolyExpr_lt_of_mem_children q.2 c hc
  · rintro ⟨hd, p⟩
    dsimp only [F, g, l]
    have henc : Encodable.encode p = encodePolyExpr p := rfl
    cases p with
    | const z =>
      simp [compilePolyExprHomogOfData, henc, encodePolyExpr, intDecodeDirect_encodeDirect]
    | var i =>
      have hmod : (5 * i.val + 1) % 5 = 1 := by omega
      have hdiv : (5 * i.val + 1) / 5 = i.val := by omega
      simp [compilePolyExprHomogOfData, henc, encodePolyExpr, hmod, hdiv]
    | add a b =>
      have hmod : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 2) % 5 = 2 := by omega
      simp [compilePolyExprHomogOfData, polyChildren, henc, encodePolyExpr, hmod]
    | neg a =>
      have hmod : (5 * encodePolyExpr a + 3) % 5 = 3 := by omega
      simp [compilePolyExprHomogOfData, polyChildren, henc, encodePolyExpr, hmod]
    | mul a b =>
      have hmod : (5 * Nat.pair (encodePolyExpr a) (encodePolyExpr b) + 4) % 5 = 4 := by omega
      simp [compilePolyExprHomogOfData, polyChildren, henc, encodePolyExpr, hmod]

lemma primrec_compilePolyExprHomog {n : ℕ} :
    Primrec (fun p : RatMatCode n × RatVecCode n × PolyExpr n =>
      compilePolyExprHomog p.1 p.2.1 p.2.2) :=
  (primrec_compilePolyExprHomogOfData.comp
    (Primrec.pair (primrec_mkHomogData.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd))).of_eq fun p =>
    (compilePolyExprHomog_eq_ofData p.1 p.2.1 p.2.2).symm

private lemma clearMatDenom_rat_eq {n : ℕ} (Mc : RatMatCode n) (i j : Fin n) :
    Mc.toMatrix i j =
      (((Matrix.of (fun a b : Fin n => ((clearMatDenom Mc).getD a.val []).getD b.val 0) i j : ℤ) : ℚ) /
        (matDenom Mc : ℚ)) := by
  have hdvd : (Mc i j).2 + 1 ∣ matDenom Mc := dvd_matDenom Mc i j
  have hdM_ne : (matDenom Mc : ℚ) ≠ 0 := by exact_mod_cast (matDenom_pos Mc).ne'
  have hij_ne : (((Mc i j).2 + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Mc i j).2
  have hget : ((clearMatDenom Mc).getD i.val []).getD j.val 0 =
      (Mc i j).1 * ((matDenom Mc / ((Mc i j).2 + 1) : ℕ) : ℤ) := by
    simp [clearMatDenom, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
  rw [Matrix.of_apply, hget]
  dsimp only [RatMatCode.toMatrix, RatCode.toRat]
  have hdiv : matDenom Mc / ((Mc i j).2 + 1) * ((Mc i j).2 + 1) = matDenom Mc :=
    Nat.div_mul_cancel hdvd
  have hmul : ((matDenom Mc / ((Mc i j).2 + 1) : ℕ) : ℚ) * (((Mc i j).2 + 1 : ℕ) : ℚ) =
      (matDenom Mc : ℚ) := by
    exact_mod_cast hdiv
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [div_eq_div_iff hij_ne hdM_ne, ← hmul]
  ring

private lemma clearVecDenom_rat_eq {n : ℕ} (xc : RatVecCode n) (i : Fin n) :
    xc.toVec i =
      (((fun a : Fin n => (clearVecDenom xc).getD a.val 0) i : ℤ) : ℚ) / (vecDenom xc : ℚ) := by
  have hdvd : (xc i).2 + 1 ∣ vecDenom xc := dvd_vecDenom xc i
  have hdx_ne : (vecDenom xc : ℚ) ≠ 0 := by exact_mod_cast (vecDenom_pos xc).ne'
  have hi_ne : (((xc i).2 + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (xc i).2
  have hget : (clearVecDenom xc).getD i.val 0 =
      (xc i).1 * ((vecDenom xc / ((xc i).2 + 1) : ℕ) : ℤ) := by
    simp [clearVecDenom, List.getD_eq_getElem?_getD, i.isLt]
  dsimp only
  rw [hget]
  dsimp only [RatVecCode.toVec, RatCode.toRat]
  have hdiv : vecDenom xc / ((xc i).2 + 1) * ((xc i).2 + 1) = vecDenom xc :=
    Nat.div_mul_cancel hdvd
  have hmul : ((vecDenom xc / ((xc i).2 + 1) : ℕ) : ℚ) * (((xc i).2 + 1 : ℕ) : ℚ) =
      (vecDenom xc : ℚ) := by
    exact_mod_cast hdiv
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [div_eq_div_iff hi_ne hdx_ne, ← hmul]
  ring

private lemma rat_pow_mulVec_eq {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n) (k : ℕ) :
    let M_int : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun i j => ((clearMatDenom Mc).getD i.val []).getD j.val 0
    let x_int : Fin n → ℤ := fun i => (clearVecDenom xc).getD i.val 0
    ∀ i : Fin n, (Mc.toMatrix ^ k *ᵥ xc.toVec) i =
      (((M_int ^ k *ᵥ x_int) i : ℤ) : ℚ) / ((vecDenom xc * matDenom Mc ^ k : ℕ) : ℚ) := by
  intro M_int x_int
  have hM : Mc.toMatrix = (matDenom Mc : ℚ)⁻¹ • M_int.map (Int.castRingHom ℚ) := by
    ext i j
    rw [clearMatDenom_rat_eq Mc i j, div_eq_inv_mul]
    rfl
  have hx : xc.toVec = (vecDenom xc : ℚ)⁻¹ • (fun i => (x_int i : ℚ)) := by
    ext i
    rw [clearVecDenom_rat_eq xc i, div_eq_inv_mul]
    rfl
  have hpow : Mc.toMatrix ^ k =
      ((matDenom Mc : ℚ)⁻¹ ^ k) • (M_int ^ k).map (Int.castRingHom ℚ) := by
    rw [hM, smul_pow, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  intro i
  rw [hpow, hx, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hcast : ((M_int ^ k).map (Int.castRingHom ℚ) *ᵥ (fun j => (x_int j : ℚ))) i =
      (((M_int ^ k *ᵥ x_int) i : ℤ) : ℚ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  push_cast
  rw [inv_pow]
  ring

private lemma compilePolyExprHomog_eval {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n)
    (P : PolyExpr n) (k : ℕ) :
    let res := compilePolyExprHomog Mc xc P
    ((recSeqList res.1 res.2 k : ℤ) : ℚ) /
        (((vecDenom xc * matDenom Mc ^ k : ℕ) : ℚ) ^ P.deg) =
      P.evalRing (Mc.toMatrix ^ k *ᵥ xc.toVec) := by
  have hz_pos : 0 < vecDenom xc * matDenom Mc ^ k :=
    Nat.mul_pos (vecDenom_pos xc) (pow_pos (matDenom_pos Mc) k)
  have hz_ne : ((vecDenom xc * matDenom Mc ^ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz_pos.ne'
  induction P with
  | const z =>
    simp [compilePolyExprHomog, PolyExpr.deg, PolyExpr.evalRing, recSeqList_constRecurrence]
  | var i =>
    simp only [compilePolyExprHomog, PolyExpr.deg, pow_one, PolyExpr.evalRing]
    have hM_len : (clearMatDenom Mc).length = n := by simp [clearMatDenom]
    have hM_rows : ∀ r ∈ clearMatDenom Mc, r.length = n := by
      intro r hr
      rw [clearMatDenom, List.mem_ofFn] at hr
      rcases hr with ⟨a, rfl⟩
      simp
    have hx_len : (clearVecDenom xc).length = n := by simp [clearVecDenom]
    have he_len : (eVecList n i.val).length = n := by simp [eVecList]
    rw [recSeqList_matrixLinFuncRecurrence (clearMatDenom Mc) (clearVecDenom xc)
      (eVecList n i.val) hM_len hM_rows hx_len he_len k]
    have he_eq : ∀ j : Fin n, (eVecList n i.val).getD j.val 0 = if j = i then 1 else 0 := by
      intro j
      simp [eVecList, List.getD_eq_getElem?_getD, j.isLt, Fin.ext_iff]
    simp only [he_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (rat_pow_mulVec_eq Mc xc k i).symm
  | add p q ihp ihq =>
    dsimp only [compilePolyExprHomog, PolyExpr.deg, PolyExpr.evalRing]
    set z : ℚ := ((vecDenom xc * matDenom Mc ^ k : ℕ) : ℚ)
    have hscale : ∀ m : ℕ,
        ((recSeqList (scalePowRecurrence (vecDenom xc) (matDenom Mc) m).1
          (scalePowRecurrence (vecDenom xc) (matDenom Mc) m).2 k : ℤ) : ℚ) = z ^ m := fun m => by
      rw [recSeqList_scalePowRecurrence]
      dsimp only [z]
      rw [Int.cast_pow, Int.cast_natCast]
    rw [recSeqList_addRecurrence, recSeqList_hadamardRecurrence, recSeqList_hadamardRecurrence]
    simp only [Int.cast_add, Int.cast_mul, hscale]
    rw [← ihp, ← ihq]
    have hdp : p.deg ≤ max p.deg q.deg := le_max_left _ _
    have hdq : q.deg ≤ max p.deg q.deg := le_max_right _ _
    have hzp : z ^ (max p.deg q.deg - p.deg) * z ^ p.deg = z ^ max p.deg q.deg := by
      rw [← pow_add, Nat.sub_add_cancel hdp]
    have hzq : z ^ (max p.deg q.deg - q.deg) * z ^ q.deg = z ^ max p.deg q.deg := by
      rw [← pow_add, Nat.sub_add_cancel hdq]
    rw [add_div]
    conv_lhs =>
      arg 1; rw [← hzp]
    conv_lhs =>
      arg 2; rw [← hzq]
    have h1 : ∀ a b c : ℚ, c ≠ 0 → (a * c) / (c * b) = a / b := fun a b c hc => by
      field_simp [hc]
    congr 1
    · exact h1 _ _ _ (pow_ne_zero _ hz_ne)
    · exact h1 _ _ _ (pow_ne_zero _ hz_ne)
  | neg p ihp =>
    dsimp only [compilePolyExprHomog, PolyExpr.deg, PolyExpr.evalRing]
    rw [recSeqList_negRecurrence]
    simp only [Int.cast_neg, neg_div, ihp]
  | mul p q ihp ihq =>
    dsimp only [compilePolyExprHomog, PolyExpr.deg, PolyExpr.evalRing]
    rw [recSeqList_hadamardRecurrence]
    simp only [Int.cast_mul, pow_add, mul_div_mul_comm, ihp, ihq]

/-- **Part 1 Main Theorem (Code Level)**:
For every `Mc : RatMatCode n`, `xc : RatVecCode n`, and `P : PolyExpr n`, the computable
recurrence `(c_P, u0_P) = compilePolyExprHomog Mc xc P` satisfies:
`recSeqList c_P u0_P k = 0 ↔ MvPolynomial.eval (M ^ k *ᵥ x) (P.toMvPoly.map (Int.castRingHom ℚ)) = 0`. -/
theorem recSeqList_compilePolyExprHomog_eq_zero_iff {n : ℕ} (Mc : RatMatCode n) (xc : RatVecCode n)
    (P : PolyExpr n) (k : ℕ) :
    let res := compilePolyExprHomog Mc xc P
    recSeqList res.1 res.2 k = 0 ↔
      MvPolynomial.eval (Mc.toMatrix ^ k *ᵥ xc.toVec) (P.toMvPoly.map (Int.castRingHom ℚ)) = 0 := by
  rw [← PolyExpr.evalRing_eq_mvPoly, ← compilePolyExprHomog_eval Mc xc P k]
  have hz_pos : 0 < vecDenom xc * matDenom Mc ^ k :=
    Nat.mul_pos (vecDenom_pos xc) (pow_pos (matDenom_pos Mc) k)
  have hpow_ne : (((vecDenom xc * matDenom Mc ^ k : ℕ) : ℚ) ^ P.deg) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast hz_pos.ne')
  rw [div_eq_zero_iff, or_iff_left hpow_ne, Int.cast_eq_zero]

/-- **Part 1 Main Theorem (Arbitrary `Matrix (Fin n) (Fin n) ℚ`, `Fin n → ℚ`, `MvPolynomial (Fin n) ℤ`)**:
Every rational matrix orbit polynomial vanishing condition is realized by a computable
`recSeqList` recurrence `(c_P, u0_P) = compilePolyExprHomog (Matrix.toRatMatCode M) (Vec.toRatVecCode x) ep`. -/
theorem rational_orbit_poly_zero_iff_recSeqList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (x : Fin n → ℚ) (P : MvPolynomial (Fin n) ℤ) :
    ∃ ep : PolyExpr n, ep.toMvPoly = P ∧
      let res := compilePolyExprHomog (Matrix.toRatMatCode M) (Vec.toRatVecCode x) ep
      ∀ k : ℕ, recSeqList res.1 res.2 k = 0 ↔
        MvPolynomial.eval (M ^ k *ᵥ x) (P.map (Int.castRingHom ℚ)) = 0 := by
  obtain ⟨ep, hep⟩ := PolyExpr.toMvPoly_surjective (n := n) P
  refine ⟨ep, hep, fun k => ?_⟩
  have h := recSeqList_compilePolyExprHomog_eq_zero_iff
    (Matrix.toRatMatCode M) (Vec.toRatVecCode x) ep k
  simpa [hep] using h

end Homogenization

end LinearRecurrences

/-! ## 4. Part 2 — Effective Boolean Algebra on Semilinear Sets -/

section SemilinearAlgebra

/-- Canonical semilinear set `S = {k | (k < B ∧ k ∈ low) ∨ (B ≤ k ∧ k % L ∈ res)}` with `0 < L`. -/
structure CanonicalSemilinear where
  B : ℕ
  L : ℕ
  hL : 0 < L
  low : List ℕ
  res : List ℕ

/-- The set of natural numbers represented by a `CanonicalSemilinear`. -/
def CanonicalSemilinear.toSet (S : CanonicalSemilinear) : Set ℕ :=
  {k : ℕ | (k < S.B ∧ k ∈ S.low) ∨ (S.B ≤ k ∧ k % S.L ∈ S.res)}

/-- Decidable membership function `Bool` for a `CanonicalSemilinear`. -/
def CanonicalSemilinear.memBool (S : CanonicalSemilinear) (k : ℕ) : Bool :=
  (decide (k < S.B) && S.low.contains k) || (decide (S.B ≤ k) && S.res.contains (k % S.L))

lemma CanonicalSemilinear.memBool_eq_true (S : CanonicalSemilinear) (k : ℕ) :
    S.memBool k = true ↔ k ∈ S.toSet := by
  simp [CanonicalSemilinear.memBool, CanonicalSemilinear.toSet]

def CanonicalSemilinear.toSubtype (S : CanonicalSemilinear) :
    {p : ℕ × ℕ × List ℕ × List ℕ // 0 < p.2.1} :=
  ⟨(S.B, S.L, S.low, S.res), S.hL⟩

def CanonicalSemilinear.ofSubtype (p : {p : ℕ × ℕ × List ℕ × List ℕ // 0 < p.2.1}) :
    CanonicalSemilinear :=
  ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩

def semilinearEquiv :
    CanonicalSemilinear ≃ {p : ℕ × ℕ × List ℕ × List ℕ // 0 < p.2.1} where
  toFun := CanonicalSemilinear.toSubtype
  invFun := CanonicalSemilinear.ofSubtype
  left_inv S := by cases S; rfl
  right_inv p := by rcases p with ⟨⟨B, L, low, res⟩, hL⟩; rfl

lemma primrecPred_semilinearSubtype :
    PrimrecPred (fun p : ℕ × ℕ × List ℕ × List ℕ => 0 < p.2.1) :=
  Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)

instance instPrimcodableSemilinearSubtype :
    Primcodable {p : ℕ × ℕ × List ℕ × List ℕ // 0 < p.2.1} :=
  Primcodable.subtype primrecPred_semilinearSubtype

instance instPrimcodableCanonicalSemilinear : Primcodable CanonicalSemilinear :=
  Primcodable.ofEquiv {p : ℕ × ℕ × List ℕ × List ℕ // 0 < p.2.1} semilinearEquiv

private lemma primrec_semilinear_B : Primrec CanonicalSemilinear.B :=
  (Primrec.fst.comp
    ((Primrec.subtype_val (hp := primrecPred_semilinearSubtype)).comp
      (Primrec.of_equiv (e := semilinearEquiv)))).of_eq fun _ => rfl

private lemma primrec_semilinear_L : Primrec CanonicalSemilinear.L :=
  (Primrec.fst.comp (Primrec.snd.comp
    ((Primrec.subtype_val (hp := primrecPred_semilinearSubtype)).comp
      (Primrec.of_equiv (e := semilinearEquiv))))).of_eq fun _ => rfl

private lemma primrec_semilinear_low : Primrec CanonicalSemilinear.low :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
    ((Primrec.subtype_val (hp := primrecPred_semilinearSubtype)).comp
      (Primrec.of_equiv (e := semilinearEquiv)))))).of_eq fun _ => rfl

private lemma primrec_semilinear_res : Primrec CanonicalSemilinear.res :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    ((Primrec.subtype_val (hp := primrecPred_semilinearSubtype)).comp
      (Primrec.of_equiv (e := semilinearEquiv)))))).of_eq fun _ => rfl

private lemma primrec_mk_canonicalSemilinear {α : Type} [Primcodable α]
    {fB fL : α → ℕ} {hfL : ∀ a, 0 < fL a} {flow fres : α → List ℕ}
    (hB : Primrec fB) (hL : Primrec fL) (hlow : Primrec flow) (hres : Primrec fres) :
    Primrec (fun a => (⟨fB a, fL a, hfL a, flow a, fres a⟩ : CanonicalSemilinear)) := by
  rw [← Primrec.of_equiv_iff semilinearEquiv]
  exact Primrec.subtype_mk (hp := primrecPred_semilinearSubtype)
    (Primrec.pair hB (Primrec.pair hL (Primrec.pair hlow hres)))

private lemma list_filterMap_ite_eq_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.filterMap (fun x => if p x = true then some x else none) = l.filter p := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases p a <;> simp [ih]

private lemma primrec_list_contains_nat : Primrec₂ (fun (l : List ℕ) (k : ℕ) => l.contains k) :=
  (Primrec.list_any (Primrec.fst : Primrec (fun p : List ℕ × ℕ => p.1))
    (Primrec.to₂ <| Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).of_eq
    fun ⟨l, k⟩ => by
      induction l with
      | nil => rfl
      | cons a as ih =>
        rcases eq_or_ne k a with rfl | hne
        · simp [List.any_cons, ih]
        · simp [List.any_cons, ih, hne, hne.symm]

lemma primrec_semilinear_memBool : Primrec₂ CanonicalSemilinear.memBool := by
  show Primrec (fun p : CanonicalSemilinear × ℕ => CanonicalSemilinear.memBool p.1 p.2)
  have h1 : Primrec (fun p : CanonicalSemilinear × ℕ => decide (p.2 < p.1.B)) :=
    (Primrec.nat_lt.comp Primrec.snd (primrec_semilinear_B.comp Primrec.fst)).decide
  have h2 : Primrec (fun p : CanonicalSemilinear × ℕ => p.1.low.contains p.2) :=
    primrec_list_contains_nat.comp (primrec_semilinear_low.comp Primrec.fst) Primrec.snd
  have h3 : Primrec (fun p : CanonicalSemilinear × ℕ => decide (p.1.B ≤ p.2)) :=
    (Primrec.nat_le.comp (primrec_semilinear_B.comp Primrec.fst) Primrec.snd).decide
  have h4 : Primrec (fun p : CanonicalSemilinear × ℕ => p.1.res.contains (p.2 % p.1.L)) :=
    primrec_list_contains_nat.comp (primrec_semilinear_res.comp Primrec.fst)
      (Primrec.nat_mod.comp Primrec.snd (primrec_semilinear_L.comp Primrec.fst))
  exact Primrec.or.comp (Primrec.and.comp h1 h2) (Primrec.and.comp h3 h4)

/-- Raw membership predicate for `SkolemZeroSet`'s `(List ℕ × List (ℕ × ℕ))`. -/
def rawSemilinearMemBool (fp : List ℕ × List (ℕ × ℕ)) (k : ℕ) : Bool :=
  fp.1.contains k || fp.2.any (fun prog => decide (prog.1 ≤ k ∧ k % prog.2 = prog.1 % prog.2))

lemma rawSemilinearMemBool_eq_true (fp : List ℕ × List (ℕ × ℕ)) (k : ℕ) :
    rawSemilinearMemBool fp k = true ↔
      k ∈ fp.1 ∨ ∃ prog ∈ fp.2, prog.1 ≤ k ∧ k % prog.2 = prog.1 % prog.2 := by
  simp [rawSemilinearMemBool]

def rawThreshold (fp : List ℕ × List (ℕ × ℕ)) : ℕ :=
  max (fp.1.foldl (fun acc x => max acc (x + 1)) 0)
      (fp.2.foldl (fun acc prog => max acc (prog.1 + 1)) 0)

def rawPeriod (P : List (ℕ × ℕ)) : ℕ :=
  P.foldl (fun acc prog => if prog.2 = 0 then acc else acc * prog.2) 1

lemma rawPeriod_pos (P : List (ℕ × ℕ)) : 0 < rawPeriod P := by
  dsimp only [rawPeriod]
  have h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), 0 < acc →
      0 < l.foldl (fun acc prog => if prog.2 = 0 then acc else acc * prog.2) acc := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons p ps ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      refine ih _ ?_
      split_ifs with hp0
      · exact hacc
      · exact Nat.mul_pos hacc (Nat.pos_of_ne_zero hp0)
  exact h P 1 Nat.zero_lt_one

private lemma dvd_rawPeriod_of_mem (P : List (ℕ × ℕ)) :
    ∀ prog ∈ P, 0 < prog.2 → prog.2 ∣ rawPeriod P := by
  have h : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      (∀ prog ∈ l, 0 < prog.2 → prog.2 ∣
        l.foldl (fun acc prog => if prog.2 = 0 then acc else acc * prog.2) acc) ∧
      acc ∣ l.foldl (fun acc prog => if prog.2 = 0 then acc else acc * prog.2) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons]
      have hrec := ih (if p.2 = 0 then acc else acc * p.2)
      refine ⟨?_, ?_⟩
      · intro q hq hq0
        rcases List.mem_cons.mp hq with rfl | hqmem
        · have hpne : q.2 ≠ 0 := hq0.ne'
          refine dvd_trans ?_ hrec.2
          simp [hpne]
        · exact hrec.1 q hqmem hq0
      · refine dvd_trans ?_ hrec.2
        split_ifs
        · exact dvd_rfl
        · exact dvd_mul_right acc p.2
  exact (h P 1).1

private lemma foldl_max_lt_of_mem_nat {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : ℕ), a ≤ l.foldl (fun acc x => max acc (f x + 1)) a ∧
      ∀ x ∈ l, f x < l.foldl (fun acc x => max acc (f x + 1)) a
  | [], a => ⟨le_rfl, fun _ hx => by simp at hx⟩
  | x :: xs, a => by
    simp only [List.foldl_cons]
    have ih := foldl_max_lt_of_mem_nat f xs (max a (f x + 1))
    refine ⟨le_trans (le_max_left _ _) ih.1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hymem
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) ih.1)
    · exact ih.2 y hymem

private lemma mem_lt_rawThreshold (fp : List ℕ × List (ℕ × ℕ)) :
    (∀ x ∈ fp.1, x < rawThreshold fp) ∧ (∀ prog ∈ fp.2, prog.1 < rawThreshold fp) := by
  refine ⟨fun x hx => ?_, fun prog hp => ?_⟩
  · exact lt_of_lt_of_le ((foldl_max_lt_of_mem_nat id fp.1 0).2 x hx) (le_max_left _ _)
  · exact lt_of_lt_of_le ((foldl_max_lt_of_mem_nat Prod.fst fp.2 0).2 prog hp) (le_max_right _ _)

/-- Computable conversion from `SkolemZeroSet`'s `(List ℕ × List (ℕ × ℕ))` to `CanonicalSemilinear`. -/
def ofRawSemilinear (fp : List ℕ × List (ℕ × ℕ)) : CanonicalSemilinear :=
  let B := rawThreshold fp
  let L := rawPeriod fp.2
  let low := (List.range B).filter (rawSemilinearMemBool fp)
  let res := (List.range L).filter fun r =>
    fp.2.any (fun prog => decide (0 < prog.2 ∧ r % prog.2 = prog.1 % prog.2))
  ⟨B, L, rawPeriod_pos fp.2, low, res⟩

/-- Computable conversion from `CanonicalSemilinear` back to `(List ℕ × List (ℕ × ℕ))`. -/
def toRawSemilinear (S : CanonicalSemilinear) : List ℕ × List (ℕ × ℕ) :=
  let F := S.low.filter (fun k => decide (k < S.B))
  let P := (S.res.filter (fun r => decide (r < S.L))).map fun r =>
    (S.B + (r + S.L - S.B % S.L) % S.L, S.L)
  (F, P)

lemma primrec_ofRawSemilinear : Primrec ofRawSemilinear := by
  have hB : Primrec rawThreshold :=
    Primrec.nat_max.comp
      (Primrec.list_foldl Primrec.fst (Primrec.const 0)
        (Primrec.to₂ <| Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.list_foldl Primrec.snd (Primrec.const 0)
        (Primrec.to₂ <| Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  have hL : Primrec (fun fp : List ℕ × List (ℕ × ℕ) => rawPeriod fp.2) :=
    Primrec.list_foldl Primrec.snd (Primrec.const 1) <| Primrec.to₂ <|
      Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))
        (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hmem : Primrec₂ rawSemilinearMemBool := by
    show Primrec (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => rawSemilinearMemBool p.1 p.2)
    have h1 : Primrec (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1.contains p.2) :=
      primrec_list_contains_nat.comp
        (Primrec.fst.comp (Primrec.fst : Primrec (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ => p.1)))
        Primrec.snd
    have h2 : Primrec (fun p : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        p.1.2.any (fun prog => decide (prog.1 ≤ p.2 ∧ p.2 % prog.2 = prog.1 % prog.2))) :=
      Primrec.list_any (Primrec.snd.comp Primrec.fst) <| Primrec.to₂ <|
        PrimrecPred.decide <| PrimrecPred.and
          (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
          (Primrec.eq.comp
            (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
            (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
    exact Primrec.or.comp h1 h2
  have hlow : Primrec (fun fp : List ℕ × List (ℕ × ℕ) =>
      (List.range (rawThreshold fp)).filter (rawSemilinearMemBool fp)) := by
    have hp : PrimrecPred (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        rawSemilinearMemBool q.1 q.2 = true) :=
      Primrec.eq.comp (hmem.comp Primrec.fst Primrec.snd) (Primrec.const true)
    exact (Primrec.listFilterMap (Primrec.list_range.comp hB)
      (Primrec.to₂ <| Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun fp => by
        exact list_filterMap_ite_eq_filter _ _
  have hres : Primrec (fun fp : List ℕ × List (ℕ × ℕ) =>
      (List.range (rawPeriod fp.2)).filter fun r =>
        fp.2.any (fun prog => decide (0 < prog.2 ∧ r % prog.2 = prog.1 % prog.2))) := by
    have hpred : Primrec (fun q : (List ℕ × List (ℕ × ℕ)) × ℕ =>
        q.1.2.any (fun prog => decide (0 < prog.2 ∧ q.2 % prog.2 = prog.1 % prog.2))) :=
      Primrec.list_any (Primrec.snd.comp Primrec.fst) <| Primrec.to₂ <|
        PrimrecPred.decide <| PrimrecPred.and
          (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
          (Primrec.eq.comp
            (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
            (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
    exact (Primrec.listFilterMap (Primrec.list_range.comp hL)
      (Primrec.to₂ <| Primrec.ite (Primrec.eq.comp hpred (Primrec.const true))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun fp => by
        exact list_filterMap_ite_eq_filter _ _
  exact primrec_mk_canonicalSemilinear hB hL hlow hres

lemma primrec_toRawSemilinear : Primrec toRawSemilinear := by
  have hF : Primrec (fun S : CanonicalSemilinear => S.low.filter (fun k => decide (k < S.B))) := by
    have hpred : PrimrecPred (fun q : CanonicalSemilinear × ℕ => q.2 < q.1.B) :=
      Primrec.nat_lt.comp Primrec.snd (primrec_semilinear_B.comp Primrec.fst)
    exact (Primrec.listFilterMap primrec_semilinear_low
      (Primrec.to₂ <| Primrec.ite hpred (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun S => by simpa using list_filterMap_ite_eq_filter S.low (fun k => decide (k < S.B))
  have hresf : Primrec (fun S : CanonicalSemilinear => S.res.filter (fun r => decide (r < S.L))) := by
    have hpred : PrimrecPred (fun q : CanonicalSemilinear × ℕ => q.2 < q.1.L) :=
      Primrec.nat_lt.comp Primrec.snd (primrec_semilinear_L.comp Primrec.fst)
    exact (Primrec.listFilterMap primrec_semilinear_res
      (Primrec.to₂ <| Primrec.ite hpred (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun S => by simpa using list_filterMap_ite_eq_filter S.res (fun r => decide (r < S.L))
  have hP : Primrec (fun S : CanonicalSemilinear =>
      (S.res.filter (fun r => decide (r < S.L))).map fun r =>
        (S.B + (r + S.L - S.B % S.L) % S.L, S.L)) :=
    Primrec.list_map hresf <| Primrec.to₂ <| Primrec.pair
      (Primrec.nat_add.comp (primrec_semilinear_B.comp Primrec.fst)
        (Primrec.nat_mod.comp
          (Primrec.nat_sub.comp
            (Primrec.nat_add.comp Primrec.snd (primrec_semilinear_L.comp Primrec.fst))
            (Primrec.nat_mod.comp (primrec_semilinear_B.comp Primrec.fst) (primrec_semilinear_L.comp Primrec.fst)))
          (primrec_semilinear_L.comp Primrec.fst)))
      (primrec_semilinear_L.comp Primrec.fst)
  exact Primrec.pair hF hP

theorem mem_ofRawSemilinear_iff (fp : List ℕ × List (ℕ × ℕ)) (k : ℕ) :
    k ∈ (ofRawSemilinear fp).toSet ↔
      k ∈ fp.1 ∨ ∃ prog ∈ fp.2, prog.1 ≤ k ∧ k % prog.2 = prog.1 % prog.2 := by
  dsimp only [ofRawSemilinear, CanonicalSemilinear.toSet]
  rw [Set.mem_ofPred_eq]
  obtain ⟨hF_lt, hP_lt⟩ := mem_lt_rawThreshold fp
  by_cases hk : k < rawThreshold fp
  · have hnot : ¬ rawThreshold fp ≤ k := Nat.not_le_of_gt hk
    simp only [hk, hnot, true_and, false_and, or_false, List.mem_filter, List.mem_range,
      rawSemilinearMemBool_eq_true]
  · have hge : rawThreshold fp ≤ k := Nat.le_of_not_gt hk
    simp only [hk, hge, false_and, true_and, false_or]
    constructor
    · intro h
      simp only [List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨_, prog, hprog, hpos, hmod⟩
      refine Or.inr ⟨prog, hprog, (hP_lt prog hprog).le.trans hge, ?_⟩
      have hdvd := dvd_rawPeriod_of_mem fp.2 prog hprog hpos
      rw [← Nat.mod_mod_of_dvd k hdvd, hmod]
    · intro h
      rcases h with hmem | ⟨prog, hprog, hle, hmod⟩
      · exact absurd (hF_lt k hmem) hk
      · have hpos : 0 < prog.2 := by
          by_contra h0
          have hp0 : prog.2 = 0 := by omega
          rw [hp0, Nat.mod_zero, Nat.mod_zero] at hmod
          have hlt := hP_lt prog hprog
          omega
        simp only [List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq]
        refine ⟨Nat.mod_lt k (rawPeriod_pos fp.2), prog, hprog, hpos, ?_⟩
        have hdvd := dvd_rawPeriod_of_mem fp.2 prog hprog hpos
        rw [Nat.mod_mod_of_dvd k hdvd, hmod]

theorem mem_toRawSemilinear_iff (S : CanonicalSemilinear) (k : ℕ) :
    (k ∈ (toRawSemilinear S).1 ∨ ∃ prog ∈ (toRawSemilinear S).2,
        prog.1 ≤ k ∧ k % prog.2 = prog.1 % prog.2) ↔
      k ∈ S.toSet := by
  dsimp only [toRawSemilinear, CanonicalSemilinear.toSet]
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro (⟨hk, hkB⟩ | ⟨prog, ⟨r, ⟨hr, hrL⟩, rfl⟩, hle, hmod⟩)
    · exact Or.inl ⟨hkB, hk⟩
    · refine Or.inr ⟨le_trans (Nat.le_add_right _ _) hle, ?_⟩
      have hBL : S.B % S.L < S.L := Nat.mod_lt S.B S.hL
      have hδ : (S.B + (r + S.L - S.B % S.L) % S.L) % S.L = r := by
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        have hsum : S.B % S.L + (r + S.L - S.B % S.L) = r + S.L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hrL]
      rw [hmod, hδ]
      exact hr
  · rintro (⟨hkB, hk⟩ | ⟨hkB, hmod⟩)
    · exact Or.inl ⟨hk, hkB⟩
    · refine Or.inr ⟨(S.B + (k % S.L + S.L - S.B % S.L) % S.L, S.L),
        ⟨k % S.L, ⟨hmod, Nat.mod_lt k S.hL⟩, rfl⟩, ?_, ?_⟩
      · set δ := (k % S.L + S.L - S.B % S.L) % S.L
        have hδ_lt : δ < S.L := Nat.mod_lt _ S.hL
        have hδ_mod : (S.B + δ) % S.L = k % S.L := by
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
          have hBL : S.B % S.L < S.L := Nat.mod_lt S.B S.hL
          have hsum : S.B % S.L + (k % S.L + S.L - S.B % S.L) = k % S.L + S.L := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt k S.hL)]
        by_contra hlt
        have hkm : k - S.B < δ := by omega
        have hk_eq : k = S.B + (k - S.B) := (Nat.add_sub_cancel' hkB).symm
        have hmod_eq : (k - S.B) % S.L = δ % S.L := by
          have h1 : (S.B + (k - S.B)) % S.L = (S.B + δ) % S.L := by rw [← hk_eq, hδ_mod]
          have h2 : (S.B % S.L + (k - S.B) % S.L) % S.L = (S.B % S.L + δ % S.L) % S.L := by
            simpa [Nat.add_mod] using h1
          have ha : (k - S.B) % S.L = k - S.B := Nat.mod_eq_of_lt (lt_trans hkm hδ_lt)
          have hb : δ % S.L = δ := Nat.mod_eq_of_lt hδ_lt
          rw [ha, hb] at h2
          have hBL : S.B % S.L < S.L := Nat.mod_lt S.B S.hL
          have hsub : ∀ a : ℕ, a < S.L →
              (S.B % S.L + a) % S.L =
                if S.B % S.L + a < S.L then S.B % S.L + a else S.B % S.L + a - S.L := by
            intro a ha
            split_ifs with hltL
            · exact Nat.mod_eq_of_lt hltL
            · have hdecomp : S.B % S.L + a = (S.B % S.L + a - S.L) + 1 * S.L := by omega
              conv_lhs => rw [hdecomp]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub (k - S.B) (lt_trans hkm hδ_lt), hsub δ hδ_lt] at h2
          split_ifs at h2 <;> omega
        rw [Nat.mod_eq_of_lt (lt_trans hkm hδ_lt), Nat.mod_eq_of_lt hδ_lt] at hmod_eq
        omega
      · have hBL : S.B % S.L < S.L := Nat.mod_lt S.B S.hL
        dsimp only
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
        have hsum : S.B % S.L + (k % S.L + S.L - S.B % S.L) = k % S.L + S.L := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_mod]

/-- Computable union of two `CanonicalSemilinear` sets. -/
def semilinearUnion (S₁ S₂ : CanonicalSemilinear) : CanonicalSemilinear :=
  let B := max S₁.B S₂.B
  let L := S₁.L * S₂.L
  let low := (List.range B).filter fun k => S₁.memBool k || S₂.memBool k
  let res := (List.range L).filter fun r =>
    S₁.res.contains (r % S₁.L) || S₂.res.contains (r % S₂.L)
  ⟨B, L, Nat.mul_pos S₁.hL S₂.hL, low, res⟩

/-- Computable intersection of two `CanonicalSemilinear` sets. -/
def semilinearInter (S₁ S₂ : CanonicalSemilinear) : CanonicalSemilinear :=
  let B := max S₁.B S₂.B
  let L := S₁.L * S₂.L
  let low := (List.range B).filter fun k => S₁.memBool k && S₂.memBool k
  let res := (List.range L).filter fun r =>
    S₁.res.contains (r % S₁.L) && S₂.res.contains (r % S₂.L)
  ⟨B, L, Nat.mul_pos S₁.hL S₂.hL, low, res⟩

/-- Computable complement of a `CanonicalSemilinear` set. -/
def semilinearCompl (S : CanonicalSemilinear) : CanonicalSemilinear :=
  ⟨S.B, S.L, S.hL,
    (List.range S.B).filter (fun k => !S.low.contains k),
    (List.range S.L).filter (fun r => !S.res.contains r)⟩

/-- Computable nonemptiness test for a `CanonicalSemilinear` set. -/
def semilinearNonempty (S : CanonicalSemilinear) : Bool :=
  S.low.any (fun k => decide (k < S.B)) || S.res.any (fun r => decide (r < S.L))

/-- Computable infinitude test for a `CanonicalSemilinear` set. -/
def semilinearInfinite (S : CanonicalSemilinear) : Bool :=
  S.res.any (fun r => decide (r < S.L))

lemma primrec_semilinearUnion : Primrec₂ semilinearUnion := by
  show Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear => semilinearUnion p.1 p.2)
  have hB : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear => max p.1.B p.2.B) :=
    Primrec.nat_max.comp (primrec_semilinear_B.comp Primrec.fst) (primrec_semilinear_B.comp Primrec.snd)
  have hL : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear => p.1.L * p.2.L) :=
    Primrec.nat_mul.comp (primrec_semilinear_L.comp Primrec.fst) (primrec_semilinear_L.comp Primrec.snd)
  have hlow : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear =>
      (List.range (max p.1.B p.2.B)).filter fun k => p.1.memBool k || p.2.memBool k) := by
    have hp : PrimrecPred (fun q : (CanonicalSemilinear × CanonicalSemilinear) × ℕ =>
        (q.1.1.memBool q.2 || q.1.2.memBool q.2) = true) :=
      Primrec.eq.comp
        (Primrec.or.comp
          (primrec_semilinear_memBool.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (primrec_semilinear_memBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
        (Primrec.const true)
    exact (Primrec.listFilterMap (Primrec.list_range.comp hB)
      (Primrec.to₂ <| Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun p => list_filterMap_ite_eq_filter _ _
  have hres : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear =>
      (List.range (p.1.L * p.2.L)).filter fun r =>
        p.1.res.contains (r % p.1.L) || p.2.res.contains (r % p.2.L)) := by
    have hp : PrimrecPred (fun q : (CanonicalSemilinear × CanonicalSemilinear) × ℕ =>
        (q.1.1.res.contains (q.2 % q.1.1.L) || q.1.2.res.contains (q.2 % q.1.2.L)) = true) :=
      Primrec.eq.comp
        (Primrec.or.comp
          (primrec_list_contains_nat.comp (primrec_semilinear_res.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_mod.comp Primrec.snd (primrec_semilinear_L.comp (Primrec.fst.comp Primrec.fst))))
          (primrec_list_contains_nat.comp (primrec_semilinear_res.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.nat_mod.comp Primrec.snd (primrec_semilinear_L.comp (Primrec.snd.comp Primrec.fst)))))
        (Primrec.const true)
    exact (Primrec.listFilterMap (Primrec.list_range.comp hL)
      (Primrec.to₂ <| Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun p => list_filterMap_ite_eq_filter _ _
  exact primrec_mk_canonicalSemilinear hB hL hlow hres

lemma primrec_semilinearInter : Primrec₂ semilinearInter := by
  show Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear => semilinearInter p.1 p.2)
  have hB : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear => max p.1.B p.2.B) :=
    Primrec.nat_max.comp (primrec_semilinear_B.comp Primrec.fst) (primrec_semilinear_B.comp Primrec.snd)
  have hL : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear => p.1.L * p.2.L) :=
    Primrec.nat_mul.comp (primrec_semilinear_L.comp Primrec.fst) (primrec_semilinear_L.comp Primrec.snd)
  have hlow : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear =>
      (List.range (max p.1.B p.2.B)).filter fun k => p.1.memBool k && p.2.memBool k) := by
    have hp : PrimrecPred (fun q : (CanonicalSemilinear × CanonicalSemilinear) × ℕ =>
        (q.1.1.memBool q.2 && q.1.2.memBool q.2) = true) :=
      Primrec.eq.comp
        (Primrec.and.comp
          (primrec_semilinear_memBool.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (primrec_semilinear_memBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
        (Primrec.const true)
    exact (Primrec.listFilterMap (Primrec.list_range.comp hB)
      (Primrec.to₂ <| Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun p => list_filterMap_ite_eq_filter _ _
  have hres : Primrec (fun p : CanonicalSemilinear × CanonicalSemilinear =>
      (List.range (p.1.L * p.2.L)).filter fun r =>
        p.1.res.contains (r % p.1.L) && p.2.res.contains (r % p.2.L)) := by
    have hp : PrimrecPred (fun q : (CanonicalSemilinear × CanonicalSemilinear) × ℕ =>
        (q.1.1.res.contains (q.2 % q.1.1.L) && q.1.2.res.contains (q.2 % q.1.2.L)) = true) :=
      Primrec.eq.comp
        (Primrec.and.comp
          (primrec_list_contains_nat.comp (primrec_semilinear_res.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.nat_mod.comp Primrec.snd (primrec_semilinear_L.comp (Primrec.fst.comp Primrec.fst))))
          (primrec_list_contains_nat.comp (primrec_semilinear_res.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.nat_mod.comp Primrec.snd (primrec_semilinear_L.comp (Primrec.snd.comp Primrec.fst)))))
        (Primrec.const true)
    exact (Primrec.listFilterMap (Primrec.list_range.comp hL)
      (Primrec.to₂ <| Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun p => list_filterMap_ite_eq_filter _ _
  exact primrec_mk_canonicalSemilinear hB hL hlow hres

lemma primrec_semilinearCompl : Primrec semilinearCompl := by
  have hlow : Primrec (fun S : CanonicalSemilinear =>
      (List.range S.B).filter (fun k => !S.low.contains k)) := by
    have hp : PrimrecPred (fun q : CanonicalSemilinear × ℕ => (!q.1.low.contains q.2) = true) :=
      Primrec.eq.comp
        (Primrec.not.comp (primrec_list_contains_nat.comp (primrec_semilinear_low.comp Primrec.fst) Primrec.snd))
        (Primrec.const true)
    exact (Primrec.listFilterMap (Primrec.list_range.comp primrec_semilinear_B)
      (Primrec.to₂ <| Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun S => list_filterMap_ite_eq_filter _ _
  have hres : Primrec (fun S : CanonicalSemilinear =>
      (List.range S.L).filter (fun r => !S.res.contains r)) := by
    have hp : PrimrecPred (fun q : CanonicalSemilinear × ℕ => (!q.1.res.contains q.2) = true) :=
      Primrec.eq.comp
        (Primrec.not.comp (primrec_list_contains_nat.comp (primrec_semilinear_res.comp Primrec.fst) Primrec.snd))
        (Primrec.const true)
    exact (Primrec.listFilterMap (Primrec.list_range.comp primrec_semilinear_L)
      (Primrec.to₂ <| Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none))).of_eq
      fun S => list_filterMap_ite_eq_filter _ _
  exact primrec_mk_canonicalSemilinear primrec_semilinear_B primrec_semilinear_L hlow hres

lemma primrec_semilinearNonempty : Primrec semilinearNonempty := by
  have h1 : Primrec (fun S : CanonicalSemilinear => S.low.any (fun k => decide (k < S.B))) :=
    Primrec.list_any primrec_semilinear_low <| Primrec.to₂ <|
      (Primrec.nat_lt.comp Primrec.snd (primrec_semilinear_B.comp Primrec.fst)).decide
  have h2 : Primrec (fun S : CanonicalSemilinear => S.res.any (fun r => decide (r < S.L))) :=
    Primrec.list_any primrec_semilinear_res <| Primrec.to₂ <|
      (Primrec.nat_lt.comp Primrec.snd (primrec_semilinear_L.comp Primrec.fst)).decide
  exact Primrec.or.comp h1 h2

lemma primrec_semilinearInfinite : Primrec semilinearInfinite :=
  Primrec.list_any primrec_semilinear_res <| Primrec.to₂ <|
    (Primrec.nat_lt.comp Primrec.snd (primrec_semilinear_L.comp Primrec.fst)).decide

theorem mem_semilinearUnion_iff (S₁ S₂ : CanonicalSemilinear) (k : ℕ) :
    k ∈ (semilinearUnion S₁ S₂).toSet ↔ k ∈ S₁.toSet ∨ k ∈ S₂.toSet := by
  dsimp only [semilinearUnion, CanonicalSemilinear.toSet]
  rw [Set.mem_ofPred_eq]
  by_cases hk : k < max S₁.B S₂.B
  · have hnot : ¬ max S₁.B S₂.B ≤ k := Nat.not_le_of_gt hk
    simp only [List.mem_filter, List.mem_range, hk, hnot, true_and, false_and, or_false,
      Bool.or_eq_true, CanonicalSemilinear.memBool_eq_true]
    rfl
  · have hge1 : S₁.B ≤ k := le_trans (le_max_left _ _) (Nat.le_of_not_gt hk)
    have hge2 : S₂.B ≤ k := le_trans (le_max_right _ _) (Nat.le_of_not_gt hk)
    have hnot1 : ¬ k < S₁.B := by omega
    have hnot2 : ¬ k < S₂.B := by omega
    have h1 : k % (S₁.L * S₂.L) % S₁.L = k % S₁.L := Nat.mod_mod_of_dvd k (dvd_mul_right _ _)
    have h2 : k % (S₁.L * S₂.L) % S₂.L = k % S₂.L := Nat.mod_mod_of_dvd k (dvd_mul_left _ _)
    simp only [Set.mem_ofPred_eq]
    simp [hk, hnot1, hnot2, hge1, hge2, Nat.mod_lt k (Nat.mul_pos S₁.hL S₂.hL), h1, h2]

theorem mem_semilinearInter_iff (S₁ S₂ : CanonicalSemilinear) (k : ℕ) :
    k ∈ (semilinearInter S₁ S₂).toSet ↔ k ∈ S₁.toSet ∧ k ∈ S₂.toSet := by
  dsimp only [semilinearInter, CanonicalSemilinear.toSet]
  rw [Set.mem_ofPred_eq]
  by_cases hk : k < max S₁.B S₂.B
  · have hnot : ¬ max S₁.B S₂.B ≤ k := Nat.not_le_of_gt hk
    simp only [List.mem_filter, List.mem_range, hk, hnot, true_and, false_and, or_false,
      Bool.and_eq_true, CanonicalSemilinear.memBool_eq_true]
    rfl
  · have hge1 : S₁.B ≤ k := le_trans (le_max_left _ _) (Nat.le_of_not_gt hk)
    have hge2 : S₂.B ≤ k := le_trans (le_max_right _ _) (Nat.le_of_not_gt hk)
    have hnot1 : ¬ k < S₁.B := by omega
    have hnot2 : ¬ k < S₂.B := by omega
    have h1 : k % (S₁.L * S₂.L) % S₁.L = k % S₁.L := Nat.mod_mod_of_dvd k (dvd_mul_right _ _)
    have h2 : k % (S₁.L * S₂.L) % S₂.L = k % S₂.L := Nat.mod_mod_of_dvd k (dvd_mul_left _ _)
    simp only [Set.mem_ofPred_eq]
    simp [hk, hnot1, hnot2, hge1, hge2, Nat.mod_lt k (Nat.mul_pos S₁.hL S₂.hL), h1, h2]

theorem mem_semilinearCompl_iff (S : CanonicalSemilinear) (k : ℕ) :
    k ∈ (semilinearCompl S).toSet ↔ k ∉ S.toSet := by
  dsimp only [semilinearCompl, CanonicalSemilinear.toSet]
  by_cases hk : k < S.B
  · simp [hk]
  · have hge : S.B ≤ k := Nat.le_of_not_gt hk
    simp [hk, hge, Nat.mod_lt k S.hL]

theorem semilinearNonempty_iff (S : CanonicalSemilinear) :
    semilinearNonempty S = true ↔ ∃ k : ℕ, k ∈ S.toSet := by
  simp only [semilinearNonempty, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    CanonicalSemilinear.toSet, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, hk, hkB⟩ | ⟨r, hr, hrL⟩)
    · exact ⟨k, Or.inl ⟨hkB, hk⟩⟩
    · refine ⟨S.B * S.L + r, Or.inr ⟨?_, ?_⟩⟩
      · have h1 : 1 ≤ S.L := S.hL
        nlinarith
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrL]
        exact hr
  · rintro ⟨k, ⟨hkB, hk⟩ | ⟨hkB, hmod⟩⟩
    · exact Or.inl ⟨k, hk, hkB⟩
    · exact Or.inr ⟨k % S.L, hmod, Nat.mod_lt k S.hL⟩

theorem semilinearInfinite_iff (S : CanonicalSemilinear) :
    semilinearInfinite S = true ↔ S.toSet.Infinite := by
  simp only [semilinearInfinite, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr, hrL⟩
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (S.B + m) * S.L + r) ?_ ?_
    · intro m₁ m₂ hm
      have h1 : (S.B + m₁) * S.L + r = (S.B + m₂) * S.L + r := hm
      have hm' : (S.B + m₁) * S.L = (S.B + m₂) * S.L := by omega
      have := Nat.mul_right_cancel S.hL hm'
      omega
    · intro m
      refine Or.inr ⟨?_, ?_⟩
      · have h1 : 1 ≤ S.L := S.hL
        nlinarith
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrL]
        exact hr
  · intro hinf
    by_contra hnone
    push Not at hnone
    have hsub : S.toSet ⊆ Set.Iio S.B := by
      intro k hk
      rcases hk with ⟨hkB, _⟩ | ⟨_, hmod⟩
      · exact hkB
      · have hlt := Nat.mod_lt k S.hL
        have hle := hnone (k % S.L) hmod
        omega
    exact hinf ((Set.finite_Iio S.B).subset hsub)

end SemilinearAlgebra

/-! ## 5. Part 3 — Effective Dynamical Mordell–Lang & Computable Decidability -/

section ConstructibleOrbitDecidability

/-- Arbitrary Boolean combinations of polynomial equations `P(y) = 0` over `ℚ^n`. -/
inductive ConstructibleFormula (n : ℕ) : Type
  | atom : PolyExpr n → ConstructibleFormula n
  | neg : ConstructibleFormula n → ConstructibleFormula n
  | and : ConstructibleFormula n → ConstructibleFormula n → ConstructibleFormula n
  | or : ConstructibleFormula n → ConstructibleFormula n → ConstructibleFormula n
  deriving DecidableEq

/-- Semantics of a `ConstructibleFormula n` at `y : Fin n → ℚ`. -/
def ConstructibleFormula.Eval {n : ℕ} (y : Fin n → ℚ) : ConstructibleFormula n → Prop
  | .atom P => MvPolynomial.eval y (P.toMvPoly.map (Int.castRingHom ℚ)) = 0
  | .neg Φ => ¬ Φ.Eval y
  | .and Φ₁ Φ₂ => Φ₁.Eval y ∧ Φ₂.Eval y
  | .or Φ₁ Φ₂ => Φ₁.Eval y ∨ Φ₂.Eval y

/-- Computable natural-number encoding of `ConstructibleFormula n`. -/
def encodeFormula {n : ℕ} : ConstructibleFormula n → ℕ
  | .atom P => 4 * encodePolyExpr P
  | .neg Φ => 4 * encodeFormula Φ + 1
  | .and Φ₁ Φ₂ => 4 * Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) + 2
  | .or Φ₁ Φ₂ => 4 * Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) + 3

/-- Fuel-based computable decoder for `ConstructibleFormula n`. -/
def decodeFormulaFuel (n : ℕ) : ℕ → ℕ → Option (ConstructibleFormula n)
  | 0, _ => none
  | fuel + 1, m =>
    if m % 4 = 0 then (decodePolyExpr n (m / 4)).map .atom
    else if m % 4 = 1 then (decodeFormulaFuel n fuel (m / 4)).map .neg
    else if m % 4 = 2 then
      let ab := (m / 4).unpair
      match decodeFormulaFuel n fuel ab.1, decodeFormulaFuel n fuel ab.2 with
      | some Φ₁, some Φ₂ => some (.and Φ₁ Φ₂)
      | _, _ => none
    else
      let ab := (m / 4).unpair
      match decodeFormulaFuel n fuel ab.1, decodeFormulaFuel n fuel ab.2 with
      | some Φ₁, some Φ₂ => some (.or Φ₁ Φ₂)
      | _, _ => none

/-- Computable decoder for `ConstructibleFormula n`. -/
def decodeFormula (n m : ℕ) : Option (ConstructibleFormula n) :=
  decodeFormulaFuel n (m + 1) m

private lemma decodeFormulaFuel_mono (n fuel₁ fuel₂ m : ℕ) (hm : m < fuel₁) (hle : fuel₁ ≤ fuel₂) :
    decodeFormulaFuel n fuel₁ m = decodeFormulaFuel n fuel₂ m := by
  induction fuel₁ generalizing fuel₂ m with
  | zero => omega
  | succ fuel₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      have hle' : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
      dsimp only [decodeFormulaFuel]
      by_cases h0 : m % 4 = 0
      · simp only [h0, ↓reduceIte]
      · by_cases h1 : m % 4 = 1
        · have ha : m / 4 < fuel₁ := by omega
          simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte, ih _ _ ha hle']
        · by_cases h2 : m % 4 = 2
          · have ha : (m / 4).unpair.1 < fuel₁ := by have := Nat.unpair_left_le (m / 4); omega
            have hb : (m / 4).unpair.2 < fuel₁ := by have := Nat.unpair_right_le (m / 4); omega
            simp only [h0, h1, ↓reduceIte]
            simp only [h2, ↓reduceIte, ih _ _ ha hle', ih _ _ hb hle']
          · have ha : (m / 4).unpair.1 < fuel₁ := by have := Nat.unpair_left_le (m / 4); omega
            have hb : (m / 4).unpair.2 < fuel₁ := by have := Nat.unpair_right_le (m / 4); omega
            simp only [h0, h1, h2, ↓reduceIte, ih _ _ ha hle', ih _ _ hb hle']

private lemma decodeFormula_eq_step (n m : ℕ) :
    decodeFormula n m =
      if m % 4 = 0 then (decodePolyExpr n (m / 4)).map .atom
      else if m % 4 = 1 then (decodeFormula n (m / 4)).map .neg
      else if m % 4 = 2 then
        let ab := (m / 4).unpair
        match decodeFormula n ab.1, decodeFormula n ab.2 with
        | some Φ₁, some Φ₂ => some (.and Φ₁ Φ₂)
        | _, _ => none
      else
        let ab := (m / 4).unpair
        match decodeFormula n ab.1, decodeFormula n ab.2 with
        | some Φ₁, some Φ₂ => some (.or Φ₁ Φ₂)
        | _, _ => none := by
  dsimp only [decodeFormula]
  rw [decodeFormulaFuel]
  by_cases h0 : m % 4 = 0
  · simp only [h0, ↓reduceIte]
  · by_cases h1 : m % 4 = 1
    · have ha : m / 4 < m := by omega
      simp only [h0, ↓reduceIte]
      simp only [h1, ↓reduceIte]
      rw [decodeFormulaFuel_mono n (m / 4 + 1) m _ (by omega) (by omega)]
    · by_cases h2 : m % 4 = 2
      · have ha : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
        have hb : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
        simp only [h0, h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        rw [decodeFormulaFuel_mono n ((m / 4).unpair.1 + 1) m _ (by omega) (by omega),
            decodeFormulaFuel_mono n ((m / 4).unpair.2 + 1) m _ (by omega) (by omega)]
        rfl
      · have ha : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
        have hb : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
        simp only [h0, h1, h2, ↓reduceIte]
        rw [decodeFormulaFuel_mono n ((m / 4).unpair.1 + 1) m _ (by omega) (by omega),
            decodeFormulaFuel_mono n ((m / 4).unpair.2 + 1) m _ (by omega) (by omega)]
        rfl

lemma decodeFormula_encode {n : ℕ} (Φ : ConstructibleFormula n) :
    decodeFormula n (encodeFormula Φ) = some Φ := by
  induction Φ with
  | atom P =>
    rw [encodeFormula, decodeFormula_eq_step]
    have hmod : (4 * encodePolyExpr P) % 4 = 0 := by omega
    have hdiv : (4 * encodePolyExpr P) / 4 = encodePolyExpr P := by omega
    simp [hmod, hdiv, decodePolyExpr_encode]
  | neg Φ ih =>
    rw [encodeFormula, decodeFormula_eq_step]
    have hmod : (4 * encodeFormula Φ + 1) % 4 = 1 := by omega
    have hdiv : (4 * encodeFormula Φ + 1) / 4 = encodeFormula Φ := by omega
    simp [hmod, hdiv, ih]
  | and Φ₁ Φ₂ ih₁ ih₂ =>
    rw [encodeFormula, decodeFormula_eq_step]
    have hmod : (4 * Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) + 2) % 4 = 2 := by omega
    have hdiv : (4 * Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) + 2) / 4 =
        Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) := by omega
    simp [hmod, hdiv, ih₁, ih₂]
  | or Φ₁ Φ₂ ih₁ ih₂ =>
    rw [encodeFormula, decodeFormula_eq_step]
    have hmod : (4 * Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) + 3) % 4 = 3 := by omega
    have hdiv : (4 * Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) + 3) / 4 =
        Nat.pair (encodeFormula Φ₁) (encodeFormula Φ₂) := by omega
    simp [hmod, hdiv, ih₁, ih₂]

lemma encode_decodeFormula_eq {n : ℕ} (m : ℕ) :
    ∀ Φ, decodeFormula n m = some Φ → encodeFormula Φ = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Φ hΦ
    rw [decodeFormula_eq_step] at hΦ
    by_cases h0 : m % 4 = 0
    · simp only [h0, ↓reduceIte] at hΦ
      cases hp : decodePolyExpr n (m / 4) with
      | none => simp [hp] at hΦ
      | some P =>
        simp only [hp, Option.map_some] at hΦ
        injection hΦ with hΦ
        subst hΦ
        rw [encodeFormula, encode_decodePolyExpr_eq (m / 4) P hp]
        omega
    · by_cases h1 : m % 4 = 1
      · simp only [h0, ↓reduceIte] at hΦ
        simp only [h1, ↓reduceIte] at hΦ
        cases hsub : decodeFormula n (m / 4) with
        | none => simp [hsub] at hΦ
        | some Φ₁ =>
          simp only [hsub, Option.map_some] at hΦ
          injection hΦ with hΦ
          subst hΦ
          rw [encodeFormula, ih _ (by omega) Φ₁ hsub]
          omega
      · by_cases h2 : m % 4 = 2
        · simp only [h0, h1, ↓reduceIte] at hΦ
          simp only [h2, ↓reduceIte] at hΦ
          cases hsub1 : decodeFormula n (m / 4).unpair.1 with
          | none => simp [hsub1] at hΦ
          | some Φ₁ =>
            cases hsub2 : decodeFormula n (m / 4).unpair.2 with
            | none => simp [hsub1, hsub2] at hΦ
            | some Φ₂ =>
              simp only [hsub1, hsub2] at hΦ
              injection hΦ with hΦ
              subst hΦ
              have hlt1 : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
              have hlt2 : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
              rw [encodeFormula, ih _ hlt1 Φ₁ hsub1, ih _ hlt2 Φ₂ hsub2, Nat.pair_unpair]
              omega
        · simp only [h0, h1, h2, ↓reduceIte] at hΦ
          cases hsub1 : decodeFormula n (m / 4).unpair.1 with
          | none => simp [hsub1] at hΦ
          | some Φ₁ =>
            cases hsub2 : decodeFormula n (m / 4).unpair.2 with
            | none => simp [hsub1, hsub2] at hΦ
            | some Φ₂ =>
              simp only [hsub1, hsub2] at hΦ
              injection hΦ with hΦ
              subst hΦ
              have hlt1 : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
              have hlt2 : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
              have h3 : m % 4 = 3 := by
                have hlt := Nat.mod_lt m (by omega : 0 < 4)
                omega
              rw [encodeFormula, ih _ hlt1 Φ₁ hsub1, ih _ hlt2 Φ₂ hsub2, Nat.pair_unpair]
              omega

instance instEncodableFormula {n : ℕ} : Encodable (ConstructibleFormula n) where
  encode := encodeFormula
  decode := decodeFormula n
  encodek := decodeFormula_encode

lemma primrec_encode_decodeFormula {n : ℕ} :
    Nat.Primrec (fun m : ℕ => Encodable.encode (decodeFormula n m)) := by
  let tag (m : ℕ) : ℕ := if (decodeFormula n m).isSome then m + 1 else 0
  have htag_eq : ∀ m, Encodable.encode (decodeFormula n m) = tag m := by
    intro m
    cases hd : decodeFormula n m with
    | none => simp [tag, hd]
    | some Φ =>
      have henc : Encodable.encode Φ = encodeFormula Φ := rfl
      simp [tag, hd, henc, encode_decodeFormula_eq m Φ hd]
  have hstep : Primrec₂ (fun (_ : Unit) (prev : List ℕ) =>
      let m := prev.length
      let q := m / 4
      let r := m % 4
      some <|
        if r = 0 then if (decodePolyExpr n q).isSome then m + 1 else 0
        else if r = 1 then if prev.getD q 0 ≠ 0 then m + 1 else 0
        else if prev.getD q.unpair.1 0 ≠ 0 ∧ prev.getD q.unpair.2 0 ≠ 0 then m + 1 else 0) := by
    have hm : Primrec (fun p : Unit × List ℕ => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec (fun p : Unit × List ℕ => p.2.length / 4) :=
      Primrec.nat_div.comp hm (Primrec.const 4)
    have hr : Primrec (fun p : Unit × List ℕ => p.2.length % 4) :=
      Primrec.nat_mod.comp hm (Primrec.const 4)
    have hpoly : PrimrecPred (fun p : Unit × List ℕ =>
        (Encodable.decode (α := PolyExpr n) (p.2.length / 4)).isSome = true) :=
      Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.decode.comp hq)) (Primrec.const true)
    have h1 : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 4) (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd hq
    have h2a : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 4).unpair.1 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq))
    have h2b : Primrec (fun p : Unit × List ℕ => p.2.getD (p.2.length / 4).unpair.2 (0 : ℕ)) :=
      (Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq))
    have hboth : PrimrecPred (fun p : Unit × List ℕ =>
        p.2.getD (p.2.length / 4).unpair.1 0 ≠ 0 ∧ p.2.getD (p.2.length / 4).unpair.2 0 ≠ 0) :=
      PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp h2a (Primrec.const 0)))
        (PrimrecPred.not (Primrec.eq.comp h2b (Primrec.const 0)))
    exact Primrec.to₂ <| Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
        (Primrec.ite hpoly (Primrec.succ.comp hm) (Primrec.const 0))
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
          (Primrec.ite (PrimrecPred.not (Primrec.eq.comp h1 (Primrec.const 0)))
            (Primrec.succ.comp hm) (Primrec.const 0))
          (Primrec.ite hboth (Primrec.succ.comp hm) (Primrec.const 0)))
  have hprim : Primrec tag := by
    have h2 := Primrec.nat_strong_rec (fun (_ : Unit) m => tag m) hstep fun _ m => by
      simp only [List.length_map, List.length_range]
      have hget : ∀ k, k < m → ((List.range m).map tag).getD k 0 = tag k := by
        intro k hk
        simp [List.getD_eq_getElem?_getD, hk]
      dsimp only [tag]
      rw [decodeFormula_eq_step]
      by_cases h0 : m % 4 = 0
      · simp [h0]
      · by_cases h1 : m % 4 = 1
        · have ha : m / 4 < m := by omega
          simp only [h0, ↓reduceIte]
          simp only [h1, ↓reduceIte, hget _ ha, tag]
          cases decodeFormula n (m / 4) <;> simp
        · by_cases h2 : m % 4 = 2
          · have ha : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
            have hb : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
            simp only [h0, h1, ↓reduceIte]
            simp only [h2, ↓reduceIte, hget _ ha, hget _ hb, tag]
            cases decodeFormula n (m / 4).unpair.1 <;>
              cases decodeFormula n (m / 4).unpair.2 <;>
              simp
          · have ha : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
            have hb : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
            simp only [h0, h1, h2, ↓reduceIte, hget _ ha, hget _ hb, tag]
            cases decodeFormula n (m / 4).unpair.1 <;>
              cases decodeFormula n (m / 4).unpair.2 <;>
              simp
    exact h2.comp (Primrec.const ()) Primrec.id
  exact Primrec.nat_iff.1 (hprim.of_eq fun m => (htag_eq m).symm)

instance instPrimcodableFormula {n : ℕ} : Primcodable (ConstructibleFormula n) where
  prim := primrec_encode_decodeFormula

/-- Given a zero-set solver `Z`, computes the `CanonicalSemilinear` orbit return set for `(Mc, xc, Φ)`. -/
def orbitReturnCanonicalOfZ {n : ℕ} (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ))
    (Mc : RatMatCode n) (xc : RatVecCode n) : ConstructibleFormula n → CanonicalSemilinear
  | .atom P => ofRawSemilinear (Z (compilePolyExprHomog Mc xc P))
  | .neg Φ => semilinearCompl (orbitReturnCanonicalOfZ Z Mc xc Φ)
  | .and Φ₁ Φ₂ =>
    semilinearInter (orbitReturnCanonicalOfZ Z Mc xc Φ₁) (orbitReturnCanonicalOfZ Z Mc xc Φ₂)
  | .or Φ₁ Φ₂ =>
    semilinearUnion (orbitReturnCanonicalOfZ Z Mc xc Φ₁) (orbitReturnCanonicalOfZ Z Mc xc Φ₂)

lemma mem_orbitReturnCanonicalOfZ_iff {n : ℕ}
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ))
    (hZ : ∀ (p : List ℤ × List ℤ) (k : ℕ),
      recSeqList p.1 p.2 k = 0 ↔
        k ∈ (Z p).1 ∨ ∃ prog ∈ (Z p).2, prog.1 ≤ k ∧ k % prog.2 = prog.1 % prog.2)
    (Mc : RatMatCode n) (xc : RatVecCode n) (Φ : ConstructibleFormula n) (k : ℕ) :
    k ∈ (orbitReturnCanonicalOfZ Z Mc xc Φ).toSet ↔
      Φ.Eval (Mc.toMatrix ^ k *ᵥ xc.toVec) := by
  induction Φ with
  | atom P =>
    dsimp only [orbitReturnCanonicalOfZ, ConstructibleFormula.Eval]
    have hP := recSeqList_compilePolyExprHomog_eq_zero_iff Mc xc P k
    dsimp only at hP
    rw [mem_ofRawSemilinear_iff, ← hZ, hP]
  | neg Φ ih =>
    dsimp only [orbitReturnCanonicalOfZ, ConstructibleFormula.Eval]
    rw [mem_semilinearCompl_iff, ih]
  | and Φ₁ Φ₂ ih₁ ih₂ =>
    dsimp only [orbitReturnCanonicalOfZ, ConstructibleFormula.Eval]
    rw [mem_semilinearInter_iff, ih₁, ih₂]
  | or Φ₁ Φ₂ ih₁ ih₂ =>
    dsimp only [orbitReturnCanonicalOfZ, ConstructibleFormula.Eval]
    rw [mem_semilinearUnion_iff, ih₁, ih₂]

private def defaultSL : CanonicalSemilinear := ⟨0, 1, Nat.zero_lt_one, [], []⟩

private def formulaNonAtom (n : ℕ) (prev : List CanonicalSemilinear) : CanonicalSemilinear :=
  let m := prev.length
  let q := m / 4
  let r := m % 4
  if r = 1 then
    if (Encodable.decode (α := ConstructibleFormula n) q).isSome
    then semilinearCompl (prev.getD q defaultSL) else defaultSL
  else if r = 2 then
    if (Encodable.decode (α := ConstructibleFormula n) q.unpair.1).isSome &&
        (Encodable.decode (α := ConstructibleFormula n) q.unpair.2).isSome
    then semilinearInter (prev.getD q.unpair.1 defaultSL) (prev.getD q.unpair.2 defaultSL)
    else defaultSL
  else
    if (Encodable.decode (α := ConstructibleFormula n) q.unpair.1).isSome &&
        (Encodable.decode (α := ConstructibleFormula n) q.unpair.2).isSome
    then semilinearUnion (prev.getD q.unpair.1 defaultSL) (prev.getD q.unpair.2 defaultSL)
    else defaultSL

private lemma primrec_formulaNonAtom (n : ℕ) : Primrec (formulaNonAtom n) := by
  have hq : Primrec (fun l : List CanonicalSemilinear => l.length / 4) :=
    Primrec.nat_div.comp Primrec.list_length (Primrec.const 4)
  have hr : Primrec (fun l : List CanonicalSemilinear => l.length % 4) :=
    Primrec.nat_mod.comp Primrec.list_length (Primrec.const 4)
  have hdecF1 : Primrec (fun l : List CanonicalSemilinear =>
      (Encodable.decode (α := ConstructibleFormula n) (l.length / 4)).isSome) :=
    Primrec.option_isSome.comp (Primrec.decode.comp hq)
  have hdecFa : Primrec (fun l : List CanonicalSemilinear =>
      (Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.1).isSome) :=
    Primrec.option_isSome.comp (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp hq)))
  have hdecFb : Primrec (fun l : List CanonicalSemilinear =>
      (Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.2).isSome) :=
    Primrec.option_isSome.comp (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp hq)))
  have hboth : Primrec (fun l : List CanonicalSemilinear =>
      (Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.1).isSome &&
      (Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.2).isSome) :=
    Primrec.and.comp hdecFa hdecFb
  have h1 : Primrec (fun l : List CanonicalSemilinear => l.getD (l.length / 4) defaultSL) :=
    (Primrec.list_getD defaultSL).comp Primrec.id hq
  have h2a : Primrec (fun l : List CanonicalSemilinear => l.getD (l.length / 4).unpair.1 defaultSL) :=
    (Primrec.list_getD defaultSL).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))
  have h2b : Primrec (fun l : List CanonicalSemilinear => l.getD (l.length / 4).unpair.2 defaultSL) :=
    (Primrec.list_getD defaultSL).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))
  have hneg : Primrec (fun l : List CanonicalSemilinear =>
      if (Encodable.decode (α := ConstructibleFormula n) (l.length / 4)).isSome = true
      then semilinearCompl (l.getD (l.length / 4) defaultSL) else defaultSL) :=
    Primrec.ite (Primrec.eq.comp hdecF1 (Primrec.const true))
      (primrec_semilinearCompl.comp h1) (Primrec.const defaultSL)
  have hand : Primrec (fun l : List CanonicalSemilinear =>
      if ((Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.1).isSome &&
          (Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.2).isSome) = true
      then semilinearInter (l.getD (l.length / 4).unpair.1 defaultSL)
        (l.getD (l.length / 4).unpair.2 defaultSL) else defaultSL) :=
    Primrec.ite (Primrec.eq.comp hboth (Primrec.const true))
      (primrec_semilinearInter.comp h2a h2b) (Primrec.const defaultSL)
  have hor : Primrec (fun l : List CanonicalSemilinear =>
      if ((Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.1).isSome &&
          (Encodable.decode (α := ConstructibleFormula n) (l.length / 4).unpair.2).isSome) = true
      then semilinearUnion (l.getD (l.length / 4).unpair.1 defaultSL)
        (l.getD (l.length / 4).unpair.2 defaultSL) else defaultSL) :=
    Primrec.ite (Primrec.eq.comp hboth (Primrec.const true))
      (primrec_semilinearUnion.comp h2a h2b) (Primrec.const defaultSL)
  exact (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) hneg
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) hand hor)).of_eq fun l => by
    dsimp only [formulaNonAtom]

private def orbitReturnCanonicalOfData {n : ℕ}
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ)) (hd : HomogData) :
    ConstructibleFormula n → CanonicalSemilinear
  | .atom P => ofRawSemilinear (Z (compilePolyExprHomogOfData n hd P))
  | .neg Φ => semilinearCompl (orbitReturnCanonicalOfData Z hd Φ)
  | .and Φ₁ Φ₂ =>
    semilinearInter (orbitReturnCanonicalOfData Z hd Φ₁) (orbitReturnCanonicalOfData Z hd Φ₂)
  | .or Φ₁ Φ₂ =>
    semilinearUnion (orbitReturnCanonicalOfData Z hd Φ₁) (orbitReturnCanonicalOfData Z hd Φ₂)

private lemma orbitReturnCanonicalOfZ_eq_ofData {n : ℕ}
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ))
    (Mc : RatMatCode n) (xc : RatVecCode n) (Φ : ConstructibleFormula n) :
    orbitReturnCanonicalOfZ Z Mc xc Φ =
      orbitReturnCanonicalOfData Z (mkHomogData Mc xc) Φ := by
  induction Φ with
  | atom P =>
    simp [orbitReturnCanonicalOfZ, orbitReturnCanonicalOfData, compilePolyExprHomog_eq_ofData]
  | neg Φ ih => simp [orbitReturnCanonicalOfZ, orbitReturnCanonicalOfData, ih]
  | and Φ₁ Φ₂ ih₁ ih₂ => simp [orbitReturnCanonicalOfZ, orbitReturnCanonicalOfData, ih₁, ih₂]
  | or Φ₁ Φ₂ ih₁ ih₂ => simp [orbitReturnCanonicalOfZ, orbitReturnCanonicalOfData, ih₁, ih₂]

private lemma computable_atomSemilinearOfData {n : ℕ}
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ)) (hZ : Computable Z) :
    Computable (fun q : HomogData × ℕ =>
      match Encodable.decode (α := PolyExpr n) q.2 with
      | none => defaultSL
      | some P => ofRawSemilinear (Z (compilePolyExprHomogOfData n q.1 P))) := by
  have hdec : Computable (fun q : HomogData × ℕ => Encodable.decode (α := PolyExpr n) q.2) :=
    (Primrec.decode.comp (Primrec.snd : Primrec (fun q : HomogData × ℕ => q.2))).to_comp
  have hnone : Computable (fun _ : HomogData × ℕ => defaultSL) := Computable.const defaultSL
  have harg : Computable (fun p : (HomogData × ℕ) × PolyExpr n => (p.1.1, p.2)) :=
    (Computable.fst.comp (Computable.fst : Computable (fun p : (HomogData × ℕ) × PolyExpr n => p.1))).pair
      (Computable.snd : Computable (fun p : (HomogData × ℕ) × PolyExpr n => p.2))
  have hcomp_poly : Computable (fun p : (HomogData × ℕ) × PolyExpr n =>
      compilePolyExprHomogOfData n p.1.1 p.2) :=
    (primrec_compilePolyExprHomogOfData.to_comp.comp harg).of_eq fun _ => rfl
  have hsome : Computable₂ (fun (q : HomogData × ℕ) (P : PolyExpr n) =>
      ofRawSemilinear (Z (compilePolyExprHomogOfData n q.1 P))) :=
    Computable.to₂ <| (primrec_ofRawSemilinear.to_comp.comp (hZ.comp hcomp_poly)).of_eq fun _ => rfl
  exact (Computable.option_casesOn hdec hnone hsome).of_eq fun q => by
    cases Encodable.decode (α := PolyExpr n) q.2 <;> rfl

private lemma computable_orbitReturnCanonicalOfData {n : ℕ}
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ)) (hZ : Computable Z) :
    Computable (fun p : HomogData × ConstructibleFormula n =>
      orbitReturnCanonicalOfData Z p.1 p.2) := by
  let F (hd : HomogData) (m : ℕ) : CanonicalSemilinear :=
    match decodeFormula n m with
    | none => defaultSL
    | some Φ => orbitReturnCanonicalOfData Z hd Φ
  let step (hd : HomogData) (prev : List CanonicalSemilinear) :
      Option CanonicalSemilinear :=
    let m := prev.length
    let q := m / 4
    let r := m % 4
    some <|
      if r = 0 then
        match Encodable.decode (α := PolyExpr n) q with
        | none => defaultSL
        | some P => ofRawSemilinear (Z (compilePolyExprHomogOfData n hd P))
      else formulaNonAtom n prev
  have hstep : Computable₂ step := by
    let β := HomogData × List CanonicalSemilinear
    have hr : Computable (fun p : β => p.2.length % 4) :=
      ((Primrec.nat_mod.comp (Primrec.list_length.comp (Primrec.snd : Primrec (fun p : β => p.2)))
        (Primrec.const 4)).to_comp).of_eq fun _ => rfl
    have hdiv : Computable (fun p : β => p.2.length / 4) :=
      ((Primrec.nat_div.comp (Primrec.list_length.comp (Primrec.snd : Primrec (fun p : β => p.2)))
        (Primrec.const 4)).to_comp).of_eq fun _ => rfl
    have hpair : Computable (fun p : β => (p.1, p.2.length / 4)) :=
      (Computable.fst : Computable (fun p : β => p.1)).pair hdiv
    have hatom : Computable (fun p : β =>
        match Encodable.decode (α := PolyExpr n) (p.2.length / 4) with
        | none => defaultSL
        | some P => ofRawSemilinear (Z (compilePolyExprHomogOfData n p.1 P))) :=
      ((computable_atomSemilinearOfData Z hZ).comp hpair).of_eq fun _ => rfl
    have hnon : Computable (fun p : β => formulaNonAtom n p.2) :=
      ((primrec_formulaNonAtom n).to_comp.comp (Computable.snd : Computable (fun p : β => p.2))).of_eq
        fun _ => rfl
    have hbeq : Computable (fun q : ℕ × ℕ => decide (q.1 = q.2)) :=
      (PrimrecPred.decide (Primrec.eq : PrimrecPred (fun q : ℕ × ℕ => q.1 = q.2))).to_comp
    have hcond : Computable (fun p : β => decide (p.2.length % 4 = 0)) :=
      (hbeq.comp (hr.pair (Computable.const 0))).of_eq fun _ => rfl
    have hstep_uncurried : Computable (fun p : β => step p.1 p.2) :=
      (Computable.option_some.comp <| Computable.cond hcond hatom hnon).of_eq fun p => by
        dsimp only [step]
        by_cases h0 : p.2.length % 4 = 0 <;> simp [h0]
    exact hstep_uncurried.of_eq fun ⟨_, _⟩ => rfl
  have hF : Computable₂ F := by
    refine Computable.nat_strong_rec F hstep fun hd m => ?_
    have hget : ∀ k, k < m → ((List.range m).map (F hd)).getD k defaultSL = F hd k := by
      intro k hk
      simp [List.getD_eq_getElem?_getD, hk]
    dsimp only [F, step, formulaNonAtom]
    simp only [List.length_map, List.length_range]
    rw [decodeFormula_eq_step]
    have hdecF : ∀ k, Encodable.decode (α := ConstructibleFormula n) k = decodeFormula n k := fun _ => rfl
    have hdecP : ∀ k, Encodable.decode (α := PolyExpr n) k = decodePolyExpr n k := fun _ => rfl
    simp only [hdecF, hdecP]
    by_cases h0 : m % 4 = 0
    · simp only [h0, ↓reduceIte]
      cases hdP : decodePolyExpr n (m / 4) <;> simp [orbitReturnCanonicalOfData]
    · by_cases h1 : m % 4 = 1
      · have ha : m / 4 < m := by omega
        simp only [h0, ↓reduceIte]
        simp only [h1, ↓reduceIte, hget _ ha, F]
        cases hdF : decodeFormula n (m / 4) <;> simp [orbitReturnCanonicalOfData]
      · by_cases h2 : m % 4 = 2
        · have ha : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
          have hb : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
          simp only [h0, h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, hget _ ha, hget _ hb, F]
          cases hd1 : decodeFormula n (m / 4).unpair.1 <;>
            cases hd2 : decodeFormula n (m / 4).unpair.2 <;>
            simp [orbitReturnCanonicalOfData]
        · have ha : (m / 4).unpair.1 < m := by have := Nat.unpair_left_le (m / 4); omega
          have hb : (m / 4).unpair.2 < m := by have := Nat.unpair_right_le (m / 4); omega
          simp only [h0, h1, h2, ↓reduceIte, hget _ ha, hget _ hb, F]
          cases hd1 : decodeFormula n (m / 4).unpair.1 <;>
            cases hd2 : decodeFormula n (m / 4).unpair.2 <;>
            simp [orbitReturnCanonicalOfData]
  have hcomp : Computable (fun p : HomogData × ConstructibleFormula n =>
      F p.1 (Encodable.encode p.2)) :=
    (hF.comp Computable.fst ((Primrec.encode.to_comp.comp Computable.snd).of_eq fun _ => rfl)).of_eq
      fun _ => rfl
  refine hcomp.of_eq fun p => ?_
  have hdec : decodeFormula n (Encodable.encode p.2) = some p.2 := decodeFormula_encode p.2
  simp [F, hdec]

lemma computable_orbitReturnCanonicalOfZ {n : ℕ}
    (Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ)) (hZ : Computable Z) :
    Computable (fun p : RatMatCode n × RatVecCode n × ConstructibleFormula n =>
      orbitReturnCanonicalOfZ Z p.1 p.2.1 p.2.2) := by
  have hmap : Computable (fun p : RatMatCode n × RatVecCode n × ConstructibleFormula n =>
      (mkHomogData p.1 p.2.1, p.2.2)) :=
    (primrec_mkHomogData.to_comp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))).pair
      (Computable.snd.comp Computable.snd)
  exact ((computable_orbitReturnCanonicalOfData Z hZ).comp hmap).of_eq fun p =>
    (orbitReturnCanonicalOfZ_eq_ofData Z p.1 p.2.1 p.2.2).symm

/-- **Effective Dynamical Mordell–Lang (Constructible Orbit Return Set)**:
Assuming `Alpoge.SkolemProblem.SkolemZeroSet`, there is a `Computable` function mapping any
`(Mc, xc, Φ)` to a semilinear representation `(F, P) : List ℕ × List (ℕ × ℕ)` matching
`{k : ℕ | Φ.Eval (Mc.toMatrix ^ k *ᵥ xc.toVec)}` exactly. -/
theorem orbitReturnSet_computable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ∃ R : RatMatCode n × RatVecCode n × ConstructibleFormula n → List ℕ × List (ℕ × ℕ),
      Computable R ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (Φ : ConstructibleFormula n) (k : ℕ),
        Φ.Eval (Mc.toMatrix ^ k *ᵥ xc.toVec) ↔
          k ∈ (R (Mc, xc, Φ)).1 ∨ ∃ progression ∈ (R (Mc, xc, Φ)).2,
            progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2 := by
  rcases hSkolem with ⟨Z, hZ_comp, hZ_spec⟩
  let R (p : RatMatCode n × RatVecCode n × ConstructibleFormula n) : List ℕ × List (ℕ × ℕ) :=
    toRawSemilinear (orbitReturnCanonicalOfZ Z p.1 p.2.1 p.2.2)
  refine ⟨R, primrec_toRawSemilinear.to_comp.comp (computable_orbitReturnCanonicalOfZ Z hZ_comp), ?_⟩
  intro Mc xc Φ k
  dsimp only [R]
  rw [mem_toRawSemilinear_iff, mem_orbitReturnCanonicalOfZ_iff Z hZ_spec]

/-- **Constructible-Set Orbit Reachability Decidability**:
Assuming `Alpoge.SkolemProblem.SkolemZeroSet`, the orbit reachability problem
`∃ k : ℕ, Φ.Eval (M ^ k *ᵥ x)` is `ComputablePred`. -/
theorem constructibleOrbitReachability_decidable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × ConstructibleFormula n =>
      ∃ k : ℕ, p.2.2.Eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec) := by
  classical
  rcases hSkolem with ⟨Z, hZ_comp, hZ_spec⟩
  let dec (p : RatMatCode n × RatVecCode n × ConstructibleFormula n) : Bool :=
    semilinearNonempty (orbitReturnCanonicalOfZ Z p.1 p.2.1 p.2.2)
  have hdec : Computable dec :=
    primrec_semilinearNonempty.to_comp.comp (computable_orbitReturnCanonicalOfZ Z hZ_comp)
  refine Computable.computablePred (hdec.of_eq fun p => ?_)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [dec, semilinearNonempty_iff, mem_orbitReturnCanonicalOfZ_iff Z hZ_spec]

/-- **Constructible-Set Orbit Infinitude / Recurrence Decidability**:
Assuming `Alpoge.SkolemProblem.SkolemZeroSet`, the orbit infinitude problem
`{k : ℕ | Φ.Eval (M ^ k *ᵥ x)}.Infinite` is `ComputablePred`. -/
theorem constructibleOrbitInfinitude_decidable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × ConstructibleFormula n =>
      {k : ℕ | p.2.2.Eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec)}.Infinite := by
  classical
  rcases hSkolem with ⟨Z, hZ_comp, hZ_spec⟩
  let dec (p : RatMatCode n × RatVecCode n × ConstructibleFormula n) : Bool :=
    semilinearInfinite (orbitReturnCanonicalOfZ Z p.1 p.2.1 p.2.2)
  have hdec : Computable dec :=
    primrec_semilinearInfinite.to_comp.comp (computable_orbitReturnCanonicalOfZ Z hZ_comp)
  refine Computable.computablePred (hdec.of_eq fun p => ?_)
  have hset : (orbitReturnCanonicalOfZ Z p.1 p.2.1 p.2.2).toSet =
      {k : ℕ | p.2.2.Eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec)} := by
    ext k
    exact mem_orbitReturnCanonicalOfZ_iff Z hZ_spec p.1 p.2.1 p.2.2 k
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [dec, semilinearInfinite_iff, hset]

/-- **Algebraic-Variety Orbit Reachability & Infinitude Corollary**:
For any algebraic subvariety `V(P₁, …, Pₘ) ⊆ ℚ^n` (encoded by `List (PolyExpr n)`),
both reachability and infinitude of `{k : ℕ | ∀ P ∈ Ps, eval (M^k *ᵥ x) P = 0}` are
`ComputablePred` assuming `Alpoge.SkolemProblem.SkolemZeroSet`. -/
def varietyFormula {n : ℕ} : List (PolyExpr n) → ConstructibleFormula n
  | [] => .atom (.const 0)
  | [P] => .atom P
  | P :: Ps => .and (.atom P) (varietyFormula Ps)

lemma varietyFormula_eval_iff {n : ℕ} (y : Fin n → ℚ) (Ps : List (PolyExpr n)) :
    (varietyFormula Ps).Eval y ↔ ∀ P ∈ Ps, MvPolynomial.eval y (P.toMvPoly.map (Int.castRingHom ℚ)) = 0 := by
  induction Ps with
  | nil => simp [varietyFormula, ConstructibleFormula.Eval, PolyExpr.toMvPoly]
  | cons P Ps ih =>
    cases Ps with
    | nil => simp [varietyFormula, ConstructibleFormula.Eval]
    | cons Q Qs =>
      simp only [varietyFormula, ConstructibleFormula.Eval, List.mem_cons, forall_eq_or_imp] at ih ⊢
      exact ⟨fun ⟨hP, hPs⟩ => ⟨hP, ih.mp hPs⟩, fun ⟨hP, hPs⟩ => ⟨hP, ih.mpr hPs⟩⟩

lemma primrec_varietyFormula {n : ℕ} : Primrec (varietyFormula (n := n)) := by
  let step (_ : List (PolyExpr n))
      (p : PolyExpr n × List (PolyExpr n) × ConstructibleFormula n) : ConstructibleFormula n :=
    match p.2.1 with
    | [] => .atom p.1
    | _ :: _ => .and (.atom p.1) p.2.2
  have hstep : Primrec₂ step := by
    show Primrec (fun q : List (PolyExpr n) × (PolyExpr n × List (PolyExpr n) × ConstructibleFormula n) =>
      step q.1 q.2)
    have hatom : Primrec (fun q : List (PolyExpr n) × (PolyExpr n × List (PolyExpr n) × ConstructibleFormula n) =>
        ConstructibleFormula.atom q.2.1) := by
      rw [← Primrec.encode_iff]
      exact (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))).of_eq fun q => rfl
    have hand : Primrec (fun q : (List (PolyExpr n) × (PolyExpr n × List (PolyExpr n) × ConstructibleFormula n)) ×
          (PolyExpr n × List (PolyExpr n)) =>
        ConstructibleFormula.and (ConstructibleFormula.atom q.1.2.1) q.1.2.2.2) := by
      rw [← Primrec.encode_iff]
      refine (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 4)
          (Primrec₂.comp Primrec₂.natPair
            (Primrec.nat_mul.comp (Primrec.const 4)
              (Primrec.encode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
        (Primrec.const 2)).of_eq fun q => ?_
      change 4 * Nat.pair (4 * encodePolyExpr q.1.2.1) (encodeFormula q.1.2.2.2) + 2 =
        encodeFormula (ConstructibleFormula.and (ConstructibleFormula.atom q.1.2.1) q.1.2.2.2)
      rfl
    exact (Primrec.list_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hatom
      (Primrec.to₂ hand)).of_eq fun q => by
        rcases q with ⟨_, a, b, c⟩
        cases b <;> rfl
  exact (Primrec.list_rec Primrec.id (Primrec.const (.atom (.const 0))) hstep).of_eq fun Ps => by
    induction Ps with
    | nil => rfl
    | cons P Ps ih =>
      cases Ps with
      | nil => rfl
      | cons Q Qs =>
        simp only [varietyFormula, id_eq] at ih ⊢
        change step (P :: Q :: Qs) (P, Q :: Qs,
          List.rec (ConstructibleFormula.atom (PolyExpr.const 0))
            (fun b l IH => step (P :: Q :: Qs) (b, l, IH)) (Q :: Qs)) =
          (ConstructibleFormula.atom P).and (varietyFormula (Q :: Qs))
        have ih' : List.rec (ConstructibleFormula.atom (PolyExpr.const 0))
            (fun b l IH => step (P :: Q :: Qs) (b, l, IH)) (Q :: Qs) =
            varietyFormula (Q :: Qs) := by
          clear ih
          induction Qs generalizing Q with
          | nil => rfl
          | cons R Rs ihR =>
            change step (P :: Q :: R :: Rs) (Q, R :: Rs, _) = _
            rw [ihR R]
            rfl
        rw [ih']

/-- **Algebraic-Variety Orbit Reachability Decidability**:
Assuming `Alpoge.SkolemProblem.SkolemZeroSet`, the algebraic-variety orbit reachability problem
`∃ k : ℕ, ∀ P ∈ Ps, eval (M ^ k *ᵥ x) P = 0` is `ComputablePred`. -/
theorem algebraicVarietyOrbitReachability_decidable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × List (PolyExpr n) =>
      ∃ k : ℕ, ∀ P ∈ p.2.2,
        MvPolynomial.eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec) (P.toMvPoly.map (Int.castRingHom ℚ)) = 0 := by
  classical
  have hred := constructibleOrbitReachability_decidable n hSkolem
  have hmap : Computable (fun p : RatMatCode n × RatVecCode n × List (PolyExpr n) =>
      (p.1, p.2.1, varietyFormula p.2.2)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (primrec_varietyFormula.to_comp.comp (Computable.snd.comp Computable.snd)))
  refine Computable.computablePred ((hred.decide.comp hmap).of_eq fun p => ?_)
  simp [varietyFormula_eval_iff]

/-- **Algebraic-Variety Orbit Infinitude Decidability**:
Assuming `Alpoge.SkolemProblem.SkolemZeroSet`, the algebraic-variety orbit infinitude problem
`{k : ℕ | ∀ P ∈ Ps, eval (M ^ k *ᵥ x) P = 0}.Infinite` is `ComputablePred`. -/
theorem algebraicVarietyOrbitInfinitude_decidable (n : ℕ) (hSkolem : SkolemZeroSet) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × List (PolyExpr n) =>
      {k : ℕ | ∀ P ∈ p.2.2,
        MvPolynomial.eval (p.1.toMatrix ^ k *ᵥ p.2.1.toVec)
          (P.toMvPoly.map (Int.castRingHom ℚ)) = 0}.Infinite := by
  classical
  have hred := constructibleOrbitInfinitude_decidable n hSkolem
  have hmap : Computable (fun p : RatMatCode n × RatVecCode n × List (PolyExpr n) =>
      (p.1, p.2.1, varietyFormula p.2.2)) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
      (primrec_varietyFormula.to_comp.comp (Computable.snd.comp Computable.snd)))
  refine Computable.computablePred ((hred.decide.comp hmap).of_eq fun p => ?_)
  simp [varietyFormula_eval_iff]

end ConstructibleOrbitDecidability

end TensorConsequences.EffectiveDynamicalMordellLang
