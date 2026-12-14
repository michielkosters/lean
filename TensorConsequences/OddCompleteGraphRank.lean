module

public import Mathlib

@[expose] public section

/-!
# Exact Asymptotic Rank of Odd Complete Graph Tensors and Balanced 3-Join Graphs

This file proves that for every field `F`, every alphabet size `q ≥ 2`, and every `n ≥ 2`
(in particular for odd `n = 2k + 1` with `k ≥ 1`, closing Zhou's Oct 2026 `1/4` gap for
`n = 2k + 1 ≥ 5`), the asymptotic rank of the `q`-ary complete graph tensor `GT_q(K_n)`
satisfies
`log_q \widetilde{R}_F(GT_q(K_n)) = n^2 / 4`,
and more generally `log_q \widetilde{R}_F(GT_q(G)) = N^2 / 4` for every `N`-vertex graph `G`
containing a spanning complete tripartite subgraph `K_{A,B,C}` with `max(A, B, C) ≤ N / 2`.

The proof combines:
1. A verbatim interface to `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`
   (`openai/math`, `MatrixExponent.lean`), packaged as `RectangularExponentFormula`.
2. An exact algebraic evaluation `rectangular_exponent_balanced_tripartite` showing
   `formalOmega F (A * B) (A * C) (B * C) = (A + B + C)^2 / 4` whenever
   `0 ≤ A, B, C` satisfy `A ≤ B + C`, `B ≤ A + C`, `C ≤ A + B`.
3. An explicit 3-partition tensor restriction from `GraphTensor F q G` (for `G ⊇ K_{A,B,C}`)
   to the rectangular matrix multiplication tensor `⟨q^(A*C), q^(A*B), q^(B*C)⟩` by grouping
   parties by `(P₀, P₁, P₂)` and projecting intra-part edges onto `0`.
4. Combining with `AsymptoticRankSpec` (monotonicity under grouping and restriction, and
   `log_q \widetilde{R}_F(⟨q^a, q^b, q^c⟩) = formalOmega F a b c`) and Zhou's upper bound
   (`arXiv:2610.34273`, Lemma 5.1) to conclude exact equality.
-/

namespace OAI

noncomputable section

open scoped BigOperators

namespace MatrixMultiplication.Arithmetic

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

end MatrixMultiplication.Arithmetic

end

namespace LinearAlgebra.SpectralBooks

open OAI.MatrixMultiplication.Arithmetic MvPolynomial
open scoped BigOperators
noncomputable section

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

end
end LinearAlgebra.SpectralBooks
end OAI

namespace TensorConsequences

noncomputable section

open OAI.LinearAlgebra.SpectralBooks

universe u

/-- Verbatim statement of `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent`
from `openai/math` (`MatrixExponent.lean`). -/
def RectangularExponentFormula : Prop :=
  ∀ (F : Type u) [Field F] (a b c : ℝ),
    formalOmega F a b c =
      let A := max a 0
      let B := max b 0
      let C := max c 0
      let x := max A (max B C)
      let z := min A (min B C)
      let y := A + B + C - x - z
      x + y + (max ((x + y) * z - x * y) 0) ^ 2 / (4 * x * y * z)

section ExponentEvaluation

private def rectFormula (a b c : ℝ) : ℝ :=
  let A := max a 0
  let B := max b 0
  let C := max c 0
  let x := max A (max B C)
  let z := min A (min B C)
  let y := A + B + C - x - z
  x + y + (max ((x + y) * z - x * y) 0) ^ 2 / (4 * x * y * z)

private lemma rectFormula_swap12 (a b c : ℝ) : rectFormula a b c = rectFormula b a c := by
  simp only [rectFormula, max_left_comm, min_left_comm]
  ring_nf

private lemma rectFormula_swap23 (a b c : ℝ) : rectFormula a b c = rectFormula a c b := by
  simp only [rectFormula, max_comm (max b 0) (max c 0), min_comm (max b 0) (max c 0)]
  ring_nf

private lemma rectFormula_swap13 (a b c : ℝ) : rectFormula a b c = rectFormula c b a := by
  rw [rectFormula_swap12, rectFormula_swap23, rectFormula_swap12]

private lemma rectFormula_ordered {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyx : y ≤ x) (hzy : z ≤ y) :
    rectFormula x y z = x + y + (max ((x + y) * z - x * y) 0) ^ 2 / (4 * x * y * z) := by
  have hxz : z ≤ x := hzy.trans hyx
  simp only [rectFormula, max_eq_left hx, max_eq_left hy, max_eq_left hz,
    max_eq_left hzy, max_eq_left hyx, min_eq_right hzy, min_eq_right hxz]
  ring_nf

/-- Exact rectangular matrix multiplication exponent for balanced tripartite parameters
`A, B, C ≥ 0` with `max(A, B, C) ≤ (A + B + C) / 2` (equivalently triangle inequalities
`A ≤ B + C`, `B ≤ A + C`, `C ≤ A + B`). Handles all 6 orderings of `A, B, C`. -/
theorem rectangular_exponent_balanced_tripartite {F : Type u} [Field F]
    (hRect : RectangularExponentFormula.{u}) {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAB : A ≤ B + C) (hBC : B ≤ A + C) (hCA : C ≤ A + B) :
    formalOmega F (A * B) (A * C) (B * C) = (A + B + C) ^ 2 / 4 := by
  rw [hRect F (A * B) (A * C) (B * C)]
  change rectFormula (A * B) (A * C) (B * C) = (A + B + C) ^ 2 / 4
  wlog hBA : B ≤ A generalizing A B C
  · have hAB' : A ≤ B := le_of_not_ge hBA
    have hcalc := this hB hA hC hBC hAB (by linarith) hAB'
    rw [mul_comm B A, rectFormula_swap23] at hcalc
    rw [hcalc]; ring
  wlog hCA' : C ≤ A generalizing A B C
  · have hAC' : A ≤ C := le_of_not_ge hCA'
    have hcalc := this hC hA hB hCA (by linarith) (by linarith) hAC' (hBA.trans hAC')
    rw [mul_comm C A, mul_comm C B, rectFormula_swap13, rectFormula_swap23] at hcalc
    rw [hcalc]; ring
  wlog hCB : C ≤ B generalizing A B C
  · have hBC' : B ≤ C := le_of_not_ge hCB
    have hcalc := this hA hC hB (by linarith) hCA (by linarith) hCA' hBA hBC'
    rw [mul_comm C B, rectFormula_swap12] at hcalc
    rw [hcalc]; ring
  have hx : 0 ≤ A * B := mul_nonneg hA hB
  have hy : 0 ≤ A * C := mul_nonneg hA hC
  have hz : 0 ≤ B * C := mul_nonneg hB hC
  have hyx : A * C ≤ A * B := mul_le_mul_of_nonneg_left hCB hA
  have hzy : B * C ≤ A * C := mul_le_mul_of_nonneg_right hBA hC
  rw [rectFormula_ordered hx hy hz hyx hzy]
  have hdiff : 0 ≤ (A * B + A * C) * (B * C) - A * B * (A * C) := by
    have : (A * B + A * C) * (B * C) - A * B * (A * C) = A * B * C * (B + C - A) := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA hB) hC) (sub_nonneg.mpr hAB)
  rw [max_eq_left hdiff]
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hAeqB : A = B := le_antisymm (by linarith) hBA
    subst hAeqB
    simp
    ring
  · have hB_pos : 0 < B := lt_of_lt_of_le hC_pos hCB
    have hA_pos : 0 < A := lt_of_lt_of_le hB_pos hBA
    have hA0 : A ≠ 0 := hA_pos.ne'
    have hB0 : B ≠ 0 := hB_pos.ne'
    have hC0 : C ≠ 0 := hC_pos.ne'
    field_simp [hA0, hB0, hC0]
    ring

/-- Exact evaluation for odd complete graphs `K_{2k+1}` (`k ≥ 1`), using `(k, k, 1)`. -/
theorem rectangular_exponent_odd_complete {F : Type u} [Field F]
    (hRect : RectangularExponentFormula.{u}) {k : ℕ} (hk : 1 ≤ k) :
    formalOmega F ((k : ℝ) ^ 2) (k : ℝ) (k : ℝ) = (k : ℝ) ^ 2 + (k : ℝ) + 1 / 4 ∧
      formalOmega F ((k : ℝ) ^ 2) (k : ℝ) (k : ℝ) = ((2 * (k : ℝ) + 1) ^ 2) / 4 := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := rectangular_exponent_balanced_tripartite (F := F) hRect
    (A := (k : ℝ)) (B := (k : ℝ)) (C := 1)
    (Nat.cast_nonneg k) (Nat.cast_nonneg k) zero_le_one
    (by linarith) (by linarith) (by linarith)
  have heq : formalOmega F ((k : ℝ) ^ 2) (k : ℝ) (k : ℝ) = ((2 * (k : ℝ) + 1) ^ 2) / 4 := by
    convert h using 1 <;> ring_nf
  exact ⟨by linarith [show ((2 * (k : ℝ) + 1) ^ 2) / 4 = (k : ℝ) ^ 2 + (k : ℝ) + 1 / 4 by ring], heq⟩

end ExponentEvaluation

section Tensors

open Classical

/-- An `m`-party tensor over `F` with local index types `I : Fin m → Type*`. -/
abbrev Tensor (F : Type*) (m : ℕ) (I : Fin m → Type*) := (∀ p : Fin m, I p) → F

/-- `T` restricts to `S` (`T ≥ S`) via linear maps `M p : J p → I p → F` on each party. -/
def RestrictsTo {F : Type*} [CommSemiring F] {m : ℕ}
    {I J : Fin m → Type*} [∀ p, Fintype (I p)]
    (T : Tensor F m I) (S : Tensor F m J) : Prop :=
  ∃ M : ∀ p : Fin m, J p → I p → F,
    ∀ y : ∀ p : Fin m, J p,
      S y = ∑ x : ∀ p : Fin m, I p, T x * ∏ p : Fin m, M p (y p) (x p)

/-- Specialization of `RestrictsTo` along coordinate maps `ι p : J p → I p`. -/
lemma restrictsTo_of_map {F : Type*} [CommSemiring F] {m : ℕ}
    {I J : Fin m → Type*} [∀ p, Fintype (I p)] [∀ p, DecidableEq (I p)]
    {T : Tensor F m I} {S : Tensor F m J} (ι : ∀ p : Fin m, J p → I p)
    (hmap : ∀ y : ∀ p : Fin m, J p, S y = T (fun p ↦ ι p (y p))) :
    RestrictsTo T S := by
  refine ⟨fun p j i ↦ if i = ι p j then 1 else 0, fun y ↦ ?_⟩
  have hprod : ∀ x : ∀ p : Fin m, I p,
      (∏ p : Fin m, (if x p = ι p (y p) then (1 : F) else 0)) =
        if x = (fun p ↦ ι p (y p)) then 1 else 0 := by
    intro x
    by_cases hx : x = fun p ↦ ι p (y p)
    · subst hx
      simp
    · simp only [hx, ↓reduceIte]
      have hne : ∃ p : Fin m, x p ≠ ι p (y p) := by
        by_contra hcon
        push Not at hcon
        exact hx (funext hcon)
      rcases hne with ⟨p₀, hp₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp only [hp₀, ↓reduceIte])
  rw [hmap y]
  simp_rw [hprod]
  simp

/-- Group the `N` parties of `T` into `m` parties via `part : Fin N → Fin m`. -/
def groupTensor {F : Type*} {N m : ℕ} {I : Fin N → Type*}
    (part : Fin N → Fin m) (T : Tensor F N I) :
    Tensor F m (fun j ↦ ∀ v : Fin N, part v = j → I v) :=
  fun y ↦ T (fun v ↦ y (part v) v rfl)

/-- The `q`-ary graph tensor `GT_q(G)` for a simple graph `G` on `Fin N`. -/
def GraphTensor (F : Type*) [Zero F] [One F] {N : ℕ} (q : ℕ)
    (G : SimpleGraph (Fin N)) :
    Tensor F N (fun v ↦ ∀ w : Fin N, G.Adj v w → Fin q) :=
  fun x ↦ if ∀ (u v : Fin N) (h : G.Adj u v), x u v h = x v u h.symm then 1 else 0

/-- Local index types for the 3-party matrix multiplication tensor `⟨a, b, c⟩`. -/
def MatMulIndex (a b c : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => Fin a × Fin b
  | ⟨1, _⟩ => Fin b × Fin c
  | ⟨2, _⟩ => Fin c × Fin a

instance (a b c : ℕ) (p : Fin 3) : Fintype (MatMulIndex a b c p) :=
  match p with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin a × Fin b))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin b × Fin c))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin c × Fin a))

/-- The matrix multiplication tensor `⟨a, b, c⟩` over `F`. -/
def MatMulTensor (F : Type*) [Zero F] [One F] (a b c : ℕ) :
    Tensor F 3 (MatMulIndex a b c) :=
  fun y ↦ if (y 0).2 = (y 1).1 ∧ (y 1).2 = (y 2).1 ∧ (y 2).2 = (y 0).1 then 1 else 0

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨n, hn⟩
  rcases n with _ | _ | _ | _
  · left; rfl
  · right; left; rfl
  · right; right; rfl
  · omega

private lemma apply_eq_of_eq {α : Type*} {p q : Fin 3} (hpq : p = q)
    (f : ∀ r : Fin 3, p = r → α) : f p rfl = f q hpq := by
  subst hpq; rfl

/-- If `G` on `Fin N` admits a 3-partition `part : Fin N → Fin 3` of sizes `A, B, C`
containing all inter-part edges (so `G ⊇ K_{A,B,C}`), then grouping parties by `part`
and projecting intra-part edges onto `0` restricts `GraphTensor F q G` to `⟨q^(AC), q^(AB), q^(BC)⟩`. -/
theorem groupTensor_graphTensor_restrictsTo_matMul
    (F : Type*) [CommSemiring F] {N q A B C : ℕ} (hq : 2 ≤ q)
    (G : SimpleGraph (Fin N)) (part : Fin N → Fin 3)
    (hA : Fintype.card {v : Fin N // part v = 0} = A)
    (hB : Fintype.card {v : Fin N // part v = 1} = B)
    (hC : Fintype.card {v : Fin N // part v = 2} = C)
    (hjoin : ∀ u v : Fin N, part u ≠ part v → G.Adj u v) :
    RestrictsTo (groupTensor part (GraphTensor F q G))
      (MatMulTensor F (q ^ (A * C)) (q ^ (A * B)) (q ^ (B * C))) := by
  let P₀ := {v : Fin N // part v = 0}
  let P₁ := {v : Fin N // part v = 1}
  let P₂ := {v : Fin N // part v = 2}
  let e₀₁ : Fin (q ^ (A * B)) ≃ (P₀ × P₁ → Fin q) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hA, hB])).symm
  let e₁₂ : Fin (q ^ (B * C)) ≃ (P₁ × P₂ → Fin q) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hB, hC])).symm
  let e₂₀ : Fin (q ^ (A * C)) ≃ (P₂ × P₀ → Fin q) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, hC, hA, mul_comm])).symm
  let ι : ∀ p : Fin 3, MatMulIndex (q ^ (A * C)) (q ^ (A * B)) (q ^ (B * C)) p →
      (∀ v : Fin N, part v = p → ∀ w : Fin N, G.Adj v w → Fin q) :=
    fun p y v hpv w _ ↦
      match p, y, hpv with
      | ⟨0, _⟩, y, hpv =>
        if hpw0 : part w = 0 then ⟨0, by omega⟩
        else if hpw1 : part w = 1 then e₀₁ y.2 (⟨v, hpv⟩, ⟨w, hpw1⟩)
        else e₂₀ y.1 (⟨w, by rcases fin3_cases (part w) with h | h | h <;> simp_all⟩, ⟨v, hpv⟩)
      | ⟨1, _⟩, y, hpv =>
        if hpw0 : part w = 0 then e₀₁ y.1 (⟨w, hpw0⟩, ⟨v, hpv⟩)
        else if hpw1 : part w = 1 then ⟨0, by omega⟩
        else e₁₂ y.2 (⟨v, hpv⟩, ⟨w, by rcases fin3_cases (part w) with h | h | h <;> simp_all⟩)
      | ⟨2, _⟩, y, hpv =>
        if hpw0 : part w = 0 then e₂₀ y.2 (⟨v, hpv⟩, ⟨w, hpw0⟩)
        else if hpw1 : part w = 1 then e₁₂ y.1 (⟨w, hpw1⟩, ⟨v, hpv⟩)
        else ⟨0, by omega⟩
  refine restrictsTo_of_map ι fun y ↦ ?_
  simp only [MatMulTensor, groupTensor, GraphTensor]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h01, h12, h20⟩ u v h
    rcases fin3_cases (part u) with hpu | hpu | hpu <;>
      rcases fin3_cases (part v) with hpv | hpv | hpv <;>
      rw [apply_eq_of_eq hpu (fun r hr ↦ ι r (y r) u hr v h),
          apply_eq_of_eq hpv (fun r hr ↦ ι r (y r) v hr u h.symm)] <;>
      simp [ι, hpu, hpv, h01, h12, h20]
  · intro heq
    refine ⟨?_, ?_, ?_⟩
    · apply e₀₁.injective
      funext ⟨u, v⟩
      have hadj : G.Adj u.1 v.1 := hjoin u.1 v.1 (by rw [u.2, v.2]; decide)
      have huv := heq u.1 v.1 hadj
      rw [apply_eq_of_eq u.2 (fun r hr ↦ ι r (y r) u.1 hr v.1 hadj),
          apply_eq_of_eq v.2 (fun r hr ↦ ι r (y r) v.1 hr u.1 hadj.symm)] at huv
      simpa [ι, u.2, v.2] using huv
    · apply e₁₂.injective
      funext ⟨u, v⟩
      have hadj : G.Adj u.1 v.1 := hjoin u.1 v.1 (by rw [u.2, v.2]; decide)
      have huv := heq u.1 v.1 hadj
      rw [apply_eq_of_eq u.2 (fun r hr ↦ ι r (y r) u.1 hr v.1 hadj),
          apply_eq_of_eq v.2 (fun r hr ↦ ι r (y r) v.1 hr u.1 hadj.symm)] at huv
      simpa [ι, u.2, v.2] using huv
    · apply e₂₀.injective
      funext ⟨u, v⟩
      have hadj : G.Adj u.1 v.1 := hjoin u.1 v.1 (by rw [u.2, v.2]; decide)
      have huv := heq u.1 v.1 hadj
      rw [apply_eq_of_eq u.2 (fun r hr ↦ ι r (y r) u.1 hr v.1 hadj),
          apply_eq_of_eq v.2 (fun r hr ↦ ι r (y r) v.1 hr u.1 hadj.symm)] at huv
      simpa [ι, u.2, v.2] using huv

end Tensors

section MainTheorems

open Classical

/-- Specification of base-`q` log asymptotic tensor rank `log_q \widetilde{R}_F`:
monotonicity under tensor restriction and party grouping, and exact identification
of `log_q \widetilde{R}_F(⟨q^a, q^b, q^c⟩)` with `formalOmega F a b c`. -/
structure AsymptoticRankSpec (F : Type u) [Field F] (q : ℕ) where
  logRank : ∀ {m : ℕ} {I : Fin m → Type} [∀ p, Fintype (I p)], Tensor F m I → ℝ
  mono_restrict : ∀ {m : ℕ} {I J : Fin m → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (J p)]
    {T : Tensor F m I} {S : Tensor F m J}, RestrictsTo T S → logRank S ≤ logRank T
  mono_group : ∀ {N m : ℕ} {I : Fin N → Type} [∀ v, Fintype (I v)]
    (part : Fin N → Fin m) (T : Tensor F N I), logRank (groupTensor part T) ≤ logRank T
  matmul_logRank : ∀ a b c : ℕ,
    logRank (MatMulTensor F (q ^ a) (q ^ b) (q ^ c)) = formalOmega F (a : ℝ) (b : ℝ) (c : ℝ)

/-- Lower bound for any `N`-vertex graph `G` containing a spanning balanced `K_{A,B,C}`
(`A + B + C = N` and `max(A, B, C) ≤ N / 2`): `N^2 / 4 ≤ log_q \widetilde{R}_F(GT_q(G))`. -/
theorem balanced_tripartite_asymptotic_rank_lower {F : Type u} [Field F]
    (hRect : RectangularExponentFormula.{u}) {q : ℕ} (hq : 2 ≤ q)
    (spec : AsymptoticRankSpec F q) {N A B C : ℕ} (G : SimpleGraph (Fin N))
    (part : Fin N → Fin 3)
    (hA : Fintype.card {v : Fin N // part v = 0} = A)
    (hB : Fintype.card {v : Fin N // part v = 1} = B)
    (hC : Fintype.card {v : Fin N // part v = 2} = C)
    (hsum : A + B + C = N)
    (hAB : A ≤ B + C) (hBC : B ≤ A + C) (hCA : C ≤ A + B)
    (hjoin : ∀ u v : Fin N, part u ≠ part v → G.Adj u v) :
    (N : ℝ) ^ 2 / 4 ≤ spec.logRank (GraphTensor F q G) := by
  have hres := groupTensor_graphTensor_restrictsTo_matMul F hq G part hA hB hC hjoin
  have hle1 : spec.logRank (MatMulTensor F (q ^ (A * C)) (q ^ (A * B)) (q ^ (B * C))) ≤
      spec.logRank (groupTensor part (GraphTensor F q G)) := spec.mono_restrict hres
  have hle2 : spec.logRank (groupTensor part (GraphTensor F q G)) ≤
      spec.logRank (GraphTensor F q G) := spec.mono_group part (GraphTensor F q G)
  have hω : formalOmega F ((A * C : ℕ) : ℝ) ((A * B : ℕ) : ℝ) ((B * C : ℕ) : ℝ) =
      (N : ℝ) ^ 2 / 4 := by
    have hbal := rectangular_exponent_balanced_tripartite (F := F) hRect
      (A := (A : ℝ)) (B := (B : ℝ)) (C := (C : ℝ))
      (Nat.cast_nonneg A) (Nat.cast_nonneg B) (Nat.cast_nonneg C)
      (by exact_mod_cast hAB) (by exact_mod_cast hBC) (by exact_mod_cast hCA)
    have hcastN : (A : ℝ) + (B : ℝ) + (C : ℝ) = (N : ℝ) := by exact_mod_cast hsum
    rw [hcastN] at hbal
    rw [hRect F, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [hRect F] at hbal
    change rectFormula ((A : ℝ) * C) ((A : ℝ) * B) ((B : ℝ) * C) = (N : ℝ) ^ 2 / 4
    rw [rectFormula_swap12]
    exact hbal
  rw [spec.matmul_logRank, hω] at hle1
  exact hle1.trans hle2

private def balancedPart (A B N : ℕ) (v : Fin N) : Fin 3 :=
  if v.1 < A then 0 else if v.1 < A + B then 1 else 2

private lemma card_balancedPart0 {A B C N : ℕ} (hsum : A + B + C = N) :
    Fintype.card {v : Fin N // balancedPart A B N v = 0} = A := by
  refine (Fintype.card_congr
    (⟨fun v ↦ ⟨v.1.1, ?_⟩, fun i ↦ ⟨⟨i.1, by omega⟩, ?_⟩, ?_, ?_⟩ :
      {v : Fin N // balancedPart A B N v = 0} ≃ Fin A)).trans (Fintype.card_fin A)
  · have hv := v.2
    simp only [balancedPart] at hv
    split_ifs at hv <;> simp_all
  · simp [balancedPart, i.2]
  · intro v; ext; rfl
  · intro i; ext; rfl

private lemma card_balancedPart1 {A B C N : ℕ} (hsum : A + B + C = N) :
    Fintype.card {v : Fin N // balancedPart A B N v = 1} = B := by
  refine (Fintype.card_congr
    (⟨fun v ↦ ⟨v.1.1 - A, ?_⟩, fun i ↦ ⟨⟨A + i.1, by omega⟩, ?_⟩, ?_, ?_⟩ :
      {v : Fin N // balancedPart A B N v = 1} ≃ Fin B)).trans (Fintype.card_fin B)
  · have hv := v.2
    simp only [balancedPart] at hv
    split_ifs at hv with h1 h2
    · simp at hv
    · omega
    · simp at hv
  · simp only [balancedPart]
    have h1 : ¬ (A + i.1 < A) := by omega
    have h2 : A + i.1 < A + B := by omega
    simp [h1, h2]
  · intro v
    have hv := v.2
    simp only [balancedPart] at hv
    split_ifs at hv with h1 h2
    · simp at hv
    · ext; dsimp; omega
    · simp at hv
  · intro i; ext; dsimp; omega

private lemma card_balancedPart2 {A B C N : ℕ} (hsum : A + B + C = N) :
    Fintype.card {v : Fin N // balancedPart A B N v = 2} = C := by
  refine (Fintype.card_congr
    (⟨fun v ↦ ⟨v.1.1 - (A + B), ?_⟩, fun i ↦ ⟨⟨A + B + i.1, by omega⟩, ?_⟩, ?_, ?_⟩ :
      {v : Fin N // balancedPart A B N v = 2} ≃ Fin C)).trans (Fintype.card_fin C)
  · have hv := v.2
    simp only [balancedPart] at hv
    split_ifs at hv with h1 h2
    · simp at hv
    · simp at hv
    · omega
  · simp only [balancedPart]
    have h1 : ¬ (A + B + i.1 < A) := by omega
    have h2 : ¬ (A + B + i.1 < A + B) := by omega
    simp [h1, h2]
  · intro v
    have hv := v.2
    simp only [balancedPart] at hv
    split_ifs at hv with h1 h2
    · simp at hv
    · simp at hv
    · ext; dsimp; omega
  · intro i; ext; dsimp; omega

/-- Lower bound for ALL complete graphs `K_n` (`n ≥ 2`): `n^2 / 4 ≤ log_q \widetilde{R}_F(GT_q(K_n))`. -/
theorem complete_graph_asymptotic_rank_lower {F : Type u} [Field F]
    (hRect : RectangularExponentFormula.{u}) {q : ℕ} (hq : 2 ≤ q)
    (spec : AsymptoticRankSpec F q) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ spec.logRank (GraphTensor F q (⊤ : SimpleGraph (Fin n))) := by
  let A := n / 2
  let B := n / 2
  let C := n % 2
  have hsum : A + B + C = n := by omega
  convert balanced_tripartite_asymptotic_rank_lower hRect hq spec (⊤ : SimpleGraph (Fin n))
    (balancedPart A B n) (card_balancedPart0 hsum) (card_balancedPart1 hsum)
    (card_balancedPart2 hsum) hsum (by omega) (by omega) (by omega) (by
      intro u v huv heq
      subst heq
      exact huv rfl)

/-- Explicit odd complete graph lower bound (`n = 2k + 1`, `k ≥ 1`), closing Zhou's `1/4` gap. -/
theorem odd_complete_graph_asymptotic_rank_lower {F : Type u} [Field F]
    (hRect : RectangularExponentFormula.{u}) {q : ℕ} (hq : 2 ≤ q)
    (spec : AsymptoticRankSpec F q) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 + (k : ℝ) + 1 / 4 ≤
      spec.logRank (GraphTensor F q (⊤ : SimpleGraph (Fin (2 * k + 1)))) := by
  have h := complete_graph_asymptotic_rank_lower hRect hq spec (n := 2 * k + 1) (by omega)
  have heq : (((2 * k + 1 : ℕ) : ℝ) ^ 2) / 4 = (k : ℝ) ^ 2 + (k : ℝ) + 1 / 4 := by
    push_cast
    ring
  linarith

/-- Exact asymptotic rank `N^2 / 4` for balanced 3-join graphs `G ⊇ K_{A,B,C}`, combining
our lower bound with Zhou's upper bound (`arXiv:2610.34273`, Lemma 5.1). -/
theorem balanced_tripartite_asymptotic_rank_eq {F : Type u} [Field F]
    (hRect : RectangularExponentFormula.{u}) {q : ℕ} (hq : 2 ≤ q)
    (spec : AsymptoticRankSpec F q) {N A B C : ℕ} (G : SimpleGraph (Fin N))
    (hZhou : spec.logRank (GraphTensor F q G) ≤ (N : ℝ) ^ 2 / 4)
    (part : Fin N → Fin 3)
    (hA : Fintype.card {v : Fin N // part v = 0} = A)
    (hB : Fintype.card {v : Fin N // part v = 1} = B)
    (hC : Fintype.card {v : Fin N // part v = 2} = C)
    (hsum : A + B + C = N)
    (hAB : A ≤ B + C) (hBC : B ≤ A + C) (hCA : C ≤ A + B)
    (hjoin : ∀ u v : Fin N, part u ≠ part v → G.Adj u v) :
    spec.logRank (GraphTensor F q G) = (N : ℝ) ^ 2 / 4 :=
  le_antisymm hZhou
    (balanced_tripartite_asymptotic_rank_lower hRect hq spec G part hA hB hC hsum hAB hBC hCA hjoin)

/-- Exact asymptotic rank `n^2 / 4` for ALL complete graphs `K_n` (`n ≥ 2`), combining
our lower bound with Zhou's upper bound (`arXiv:2610.34273`, Lemma 5.1). -/
theorem complete_graph_asymptotic_rank_eq {F : Type u} [Field F]
    (hRect : RectangularExponentFormula.{u}) {q : ℕ} (hq : 2 ≤ q)
    (spec : AsymptoticRankSpec F q) {n : ℕ} (hn : 2 ≤ n)
    (hZhou : spec.logRank (GraphTensor F q (⊤ : SimpleGraph (Fin n))) ≤ (n : ℝ) ^ 2 / 4) :
    spec.logRank (GraphTensor F q (⊤ : SimpleGraph (Fin n))) = (n : ℝ) ^ 2 / 4 :=
  le_antisymm hZhou (complete_graph_asymptotic_rank_lower hRect hq spec hn)

end MainTheorems

end

end TensorConsequences
