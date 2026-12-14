module

public import Mathlib

@[expose] public section

/-!
# Determinant Has No Polynomial-Size Arithmetic Formulas (`Det ∉ VF(F)`)

Over every field `F`, assuming the strict inclusion `VF(F) ⊂ VBP(F)` (from OpenAI's
`OAI.Hierarchy.Valiant.strict_inclusions`), the determinant family `detFamily F` does not
belong to `VF(F)`.

The proof establishes Valiant's completeness reduction of `VBP` to `detFamily`:
1. Every algebraic branching program `g` of `m` vertices yields an `m × m` lower
   unitriangular matrix `M` of affine-linear polynomials satisfying `M *ᵥ g.rows.values = Pi.single 0 1`.
2. Since `M.det = 1`, Cramer's rule gives `g.polynomial = (M.updateCol g.sink (Pi.single 0 1)).det`,
   which is the determinant of an `m × m` matrix of affine-linear polynomials.
3. `VF(F)` is closed under polynomial-size affine-linear variable substitutions, so
   `detFamily F ∈ VF F` would imply `VBP F ⊆ VF F`, contradicting `VF F ⊂ VBP F`.
-/

namespace TensorConsequences.DetNotInVF

/-! ## Verbatim Definitions from `OAI` (`ArithmeticHierarchy.lean`) -/

namespace OAI

namespace Computability.VPVNP

def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- A sequence of formal polynomials over `F` whose variable type `σ n` may depend on the index
`n`. -/
abbrev Family (F : Type*) [CommSemiring F] (σ : ℕ → Type) :=
  (n : ℕ) → MvPolynomial (σ n) F

/-- Both the number of variables and the total degree of the indexed polynomials are
polynomially bounded in the family index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

end Computability.VPVNP

namespace MatrixMultiplication.Arithmetic

inductive Expression (F Input : Type*) where
  | constant : F → Expression F Input
  | input : Input → Expression F Input
  | add : Expression F Input → Expression F Input → Expression F Input
  | sub : Expression F Input → Expression F Input → Expression F Input
  | mul : Expression F Input → Expression F Input → Expression F Input

namespace Expression

variable {F Input : Type*}

def cost : Expression F Input → ℕ
  | .constant _ => 0
  | .input _ => 0
  | .add e f => e.cost + f.cost + 1
  | .sub e f => e.cost + f.cost + 1
  | .mul e f => e.cost + f.cost + 1

end Expression
end MatrixMultiplication.Arithmetic

namespace LinearAlgebra.SpectralBooks

open MatrixMultiplication.Arithmetic MvPolynomial
noncomputable section

variable {F I : Type*} [Field F]

def expressionPolynomial : Expression F I → MvPolynomial I F
  | .constant z => C z
  | .input i => X i
  | .add e f => expressionPolynomial e + expressionPolynomial f
  | .sub e f => expressionPolynomial e - expressionPolynomial f
  | .mul e f => expressionPolynomial e * expressionPolynomial f

end
end LinearAlgebra.SpectralBooks

namespace Hierarchy
universe u
open scoped BigOperators
noncomputable section

abbrev Formula (F : Type u) (σ : Type) := MatrixMultiplication.Arithmetic.Expression F σ

/-- The formal polynomial computed by the expression tree. -/
abbrev Formula.polynomial {F : Type*} {σ : Type} [Field F] (f : Formula F σ) : MvPolynomial σ F :=
  LinearAlgebra.SpectralBooks.expressionPolynomial f

/-- The independent scalar coefficients of an affine-linear edge label. -/
structure Affine (F : Type u) (σ : Type) where
  constant : F
  coeff : σ → F

namespace Affine
variable {F : Type*} {σ : Type} [CommSemiring F]

def polynomial [Fintype σ] (l : Affine F σ) : MvPolynomial σ F :=
  MvPolynomial.C l.constant + ∑ i, MvPolynomial.C (l.coeff i) * MvPolynomial.X i

end Affine

/-- A DAG in topological order. A row with no incoming edges has value zero. -/
inductive Rows (F : Type u) (σ : Type) : ℕ → Type u where
  | source : Rows F σ 1
  | snoc {n : ℕ} (prev : Rows F σ n) (edges : List (Fin n × Affine F σ)) : Rows F σ (n + 1)

namespace Rows
variable {F : Type*} {σ : Type}

def edgeCount : {n : ℕ} → Rows F σ n → ℕ
  | _, .source => 0
  | _, .snoc prev edges => prev.edgeCount + edges.length

def values [CommSemiring F] [Fintype σ] : {n : ℕ} → Rows F σ n → Fin n → MvPolynomial σ F
  | _, .source => fun _ => 1
  | _, .snoc prev edges =>
      Fin.lastCases ((edges.map (fun e => prev.values e.1 * e.2.polynomial)).sum) prev.values

end Rows

/-- A finite topologically ordered branching program with a designated sink. -/
structure ABP (F : Type u) (σ : Type) where
  vertices : ℕ
  rows : Rows F σ vertices
  sink : Fin vertices

def ABP.size {F : Type*} {σ : Type} (g : ABP F σ) : ℕ := g.vertices + g.rows.edgeCount

def ABP.polynomial {F : Type*} {σ : Type} [CommSemiring F] [Fintype σ] (g : ABP F σ) : MvPolynomial σ F :=
  g.rows.values g.sink

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- Polynomial-size formulas computing the terms of a polynomial family. -/
def IsVF (p : Computability.VPVNP.Family F σ) : Prop :=
  Computability.VPVNP.PFamily p ∧ ∃ f : ∀ n, Formula F (σ n),
    (∀ n, (f n).polynomial = p n) ∧ Computability.VPVNP.PolynomiallyBounded (fun n => (f n).cost)

/-- Polynomial-size affine branching programs computing the terms of a polynomial family. -/
def IsVBP (p : Computability.VPVNP.Family F σ) : Prop :=
  Computability.VPVNP.PFamily p ∧ ∃ g : ∀ n, ABP F (σ n),
    (∀ n, (g n).polynomial = p n) ∧ Computability.VPVNP.PolynomiallyBounded (fun n => (g n).size)

end
end Hierarchy

namespace Hierarchy

/-- The variable set can change with the family index. The four class predicates
below impose the polynomial bounds on arity, degree and computational size. -/
structure PolynomialFamily (F : Type*) [Field F] where
  varsAt : ℕ → Type
  finiteVariables : ∀ n, Fintype (varsAt n)
  polynomials : Computability.VPVNP.Family F varsAt

attribute [instance] PolynomialFamily.finiteVariables

def VF (F : Type*) [Field F] : Set (PolynomialFamily F) := {p | IsVF p.polynomials}

def VBP (F : Type*) [Field F] : Set (PolynomialFamily F) := {p | IsVBP p.polynomials}

end Hierarchy

end OAI

/-! ## The Determinant Family -/

section DeterminantFamily

open OAI.Computability.VPVNP OAI.Hierarchy

/-- The generic `n × n` matrix of indeterminates `X (i, j)`. -/
noncomputable def detMatrix (F : Type*) [CommSemiring F] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) F) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The determinant polynomial family over `F`. -/
noncomputable def detFamily (F : Type*) [Field F] : PolynomialFamily F where
  varsAt n := Fin n × Fin n
  finiteVariables _ := inferInstance
  polynomials n := Matrix.det (detMatrix F n)

lemma detFamily_pFamily (F : Type*) [Field F] : PFamily (detFamily F).polynomials := by
  refine ⟨?_, ?_⟩
  · refine ⟨1, 2, 0, fun n _ => ?_⟩
    change Fintype.card (Fin n × Fin n) ≤ 1 * n ^ 2
    rw [Fintype.card_prod, Fintype.card_fin, one_mul, sq]
  · refine ⟨1, 1, 0, fun n _ => ?_⟩
    have hdeg : ((detFamily F).polynomials n).totalDegree ≤ n := by
      change (Matrix.det (detMatrix F n)).totalDegree ≤ n
      rw [Matrix.det_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun π _ => ?_
      refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
      refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
      calc
        ∑ i : Fin n, (detMatrix F n (π i) i).totalDegree
            ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => ?_
        _ = n := by simp
      simp only [detMatrix, Matrix.of_apply]
      exact (MvPolynomial.totalDegree_X _).le
    simpa using hdeg

end DeterminantFamily

/-! ## Polynomial Bounds Utilities -/

section PolyBounds

open OAI.Computability.VPVNP

lemma pb_const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

lemma pb_mono {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded f := by
  rcases hg with ⟨A, d, N, hN⟩
  exact ⟨A, d, N, fun n hn => le_trans (h n) (hN n hn)⟩

lemma pb_add {f g : ℕ → ℕ} (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  rcases hf with ⟨A₁, d₁, N₁, h₁⟩
  rcases hg with ⟨A₂, d₂, N₂, h₂⟩
  refine ⟨A₁ + A₂, max d₁ d₂, max (max N₁ N₂) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hN1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hN2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  calc
    f n + g n ≤ A₁ * n ^ d₁ + A₂ * n ^ d₂ := Nat.add_le_add (h₁ n hN1) (h₂ n hN2)
    _ ≤ A₁ * n ^ max d₁ d₂ + A₂ * n ^ max d₁ d₂ :=
      Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right _ _)))
    _ = (A₁ + A₂) * n ^ max d₁ d₂ := by ring

lemma pb_mul {f g : ℕ → ℕ} (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  rcases hf with ⟨A₁, d₁, N₁, h₁⟩
  rcases hg with ⟨A₂, d₂, N₂, h₂⟩
  refine ⟨A₁ * A₂, d₁ + d₂, max N₁ N₂, fun n hn => ?_⟩
  have hN1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hN2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  calc
    f n * g n ≤ (A₁ * n ^ d₁) * (A₂ * n ^ d₂) := Nat.mul_le_mul (h₁ n hN1) (h₂ n hN2)
    _ = (A₁ * A₂) * n ^ (d₁ + d₂) := by ring

lemma pb_comp {f m : ℕ → ℕ} (hf : PolynomiallyBounded f) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => f (m n)) := by
  rcases hf with ⟨A₁, d₁, N₁, h₁⟩
  rcases hm with ⟨A₂, d₂, N₂, h₂⟩
  let B : ℕ := (Finset.range N₁).sup f
  refine ⟨max A₁ B * (A₂ + 1) ^ d₁, max d₂ 1 * d₁, max N₂ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hN2 : N₂ ≤ n := le_trans (le_max_left _ _) hn
  have hm_bound : max (m n) 1 ≤ (A₂ + 1) * n ^ max d₂ 1 := by
    have hmn : m n ≤ A₂ * n ^ max d₂ 1 :=
      le_trans (h₂ n hN2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_left _ _)))
    have h1n : 1 ≤ n ^ max d₂ 1 := Nat.one_le_pow _ _ hn1
    exact max_le (le_trans hmn (by nlinarith)) (le_trans h1n (by nlinarith))
  have hf_bound : f (m n) ≤ max A₁ B * max (m n) 1 ^ d₁ := by
    by_cases hlt : m n < N₁
    · have hB : f (m n) ≤ B := Finset.le_sup (Finset.mem_range.mpr hlt)
      have hpow : 1 ≤ max (m n) 1 ^ d₁ :=
        Nat.one_le_pow _ _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
      calc
        f (m n) ≤ B := hB
        _ ≤ max A₁ B := le_max_right _ _
        _ = max A₁ B * 1 := (Nat.mul_one _).symm
        _ ≤ max A₁ B * max (m n) 1 ^ d₁ := Nat.mul_le_mul_left _ hpow
    · have hge : N₁ ≤ m n := Nat.le_of_not_lt hlt
      calc
        f (m n) ≤ A₁ * m n ^ d₁ := h₁ (m n) hge
        _ ≤ max A₁ B * max (m n) 1 ^ d₁ :=
          Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (le_max_left _ _) _)
  calc
    f (m n) ≤ max A₁ B * max (m n) 1 ^ d₁ := hf_bound
    _ ≤ max A₁ B * ((A₂ + 1) * n ^ max d₂ 1) ^ d₁ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_bound _)
    _ = max A₁ B * (A₂ + 1) ^ d₁ * n ^ (max d₂ 1 * d₁) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]

end PolyBounds

/-! ## Affine Arithmetic & ABP Matrix Representation -/

section ABPToDet

open OAI.Hierarchy

section AffineOps

variable {F : Type*} {σ : Type}

def affineZero [Zero F] : Affine F σ := ⟨0, fun _ => 0⟩

def affineOne [Zero F] [One F] : Affine F σ := ⟨1, fun _ => 0⟩

def affineAdd [Add F] (a b : Affine F σ) : Affine F σ :=
  ⟨a.constant + b.constant, fun x => a.coeff x + b.coeff x⟩

def affineNeg [Neg F] (a : Affine F σ) : Affine F σ :=
  ⟨-a.constant, fun x => -a.coeff x⟩

@[simp]
lemma affineZero_polynomial [CommSemiring F] [Fintype σ] :
    (affineZero : Affine F σ).polynomial = 0 := by
  simp [Affine.polynomial, affineZero]

@[simp]
lemma affineOne_polynomial [CommSemiring F] [Fintype σ] :
    (affineOne : Affine F σ).polynomial = 1 := by
  simp [Affine.polynomial, affineOne]

@[simp]
lemma affineAdd_polynomial [CommSemiring F] [Fintype σ] (a b : Affine F σ) :
    (affineAdd a b).polynomial = a.polynomial + b.polynomial := by
  simp only [Affine.polynomial, affineAdd, map_add, add_mul, Finset.sum_add_distrib]
  ring

@[simp]
lemma affineNeg_polynomial [CommRing F] [Fintype σ] (a : Affine F σ) :
    (affineNeg a).polynomial = -a.polynomial := by
  simp only [Affine.polynomial, affineNeg, map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

end AffineOps

section RowsMatrix

open scoped Matrix

variable {F : Type*} {σ : Type} [Field F] [Fintype σ]

/-- Total affine weight of all edges in `edges` originating at vertex `j`. -/
def edgeWeight {n : ℕ} : List (Fin n × Affine F σ) → Fin n → Affine F σ
  | [], _ => affineZero
  | (u, l) :: rest, j => if u = j then affineAdd l (edgeWeight rest j) else edgeWeight rest j

lemma sum_mul_edgeWeight {n : ℕ} (v : Fin n → MvPolynomial σ F)
    (edges : List (Fin n × Affine F σ)) :
    ∑ j : Fin n, v j * (edgeWeight edges j).polynomial =
      (edges.map (fun e => v e.1 * e.2.polynomial)).sum := by
  induction edges with
  | nil => simp [edgeWeight]
  | cons hd tl ih =>
    rcases hd with ⟨u, l⟩
    simp only [edgeWeight, List.map_cons, List.sum_cons]
    have hsplit : (∑ j : Fin n, v j * (if u = j then l.polynomial + (edgeWeight tl j).polynomial
        else (edgeWeight tl j).polynomial)) =
        (∑ j : Fin n, v j * (edgeWeight tl j).polynomial) + v u * l.polynomial := by
      have hterm : ∀ j : Fin n,
          v j * (if u = j then l.polynomial + (edgeWeight tl j).polynomial
            else (edgeWeight tl j).polynomial) =
          v j * (edgeWeight tl j).polynomial + if j = u then v u * l.polynomial else 0 := by
        intro j
        by_cases hj : u = j
        · subst hj
          simp [mul_add, add_comm]
        · have hj' : j ≠ u := fun h => hj h.symm
          simp [hj, hj']
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc
      ∑ j : Fin n, v j * (if u = j then affineAdd l (edgeWeight tl j) else edgeWeight tl j).polynomial
          = ∑ j : Fin n, v j * (if u = j then l.polynomial + (edgeWeight tl j).polynomial
              else (edgeWeight tl j).polynomial) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
      _ = (∑ j : Fin n, v j * (edgeWeight tl j).polynomial) + v u * l.polynomial := hsplit
      _ = (tl.map (fun e => v e.1 * e.2.polynomial)).sum + v u * l.polynomial := by rw [ih]
      _ = v u * l.polynomial + (tl.map (fun e => v e.1 * e.2.polynomial)).sum := add_comm _ _

/-- The `m × m` lower-unitriangular matrix `1 - A` of affine edge labels for `r : Rows F σ m`. -/
def rowsAffineMatrix : {m : ℕ} → Rows F σ m → Fin m → Fin m → Affine F σ
  | _, .source => fun _ _ => affineOne
  | _, .snoc prev edges =>
      Fin.lastCases
        (Fin.lastCases affineOne (fun j => affineNeg (edgeWeight edges j)))
        (fun i => Fin.lastCases affineZero (fun j => rowsAffineMatrix prev i j))

noncomputable def rowsPolyMatrix {m : ℕ} (r : Rows F σ m) :
    Matrix (Fin m) (Fin m) (MvPolynomial σ F) :=
  Matrix.of fun i j => (rowsAffineMatrix r i j).polynomial

omit [Field F] [Fintype σ] in
lemma rows_pos {m : ℕ} (r : Rows F σ m) : 0 < m := by
  cases r with
  | source => exact Nat.zero_lt_one
  | snoc _ _ => exact Nat.succ_pos _

lemma rowsPolyMatrix_isLowerTriangular {m : ℕ} (r : Rows F σ m) :
    (rowsPolyMatrix r).IsLowerTriangular := by
  induction r with
  | source =>
    intro i j hij
    fin_cases i
    fin_cases j
    exact False.elim (lt_irrefl _ hij)
  | @snoc n prev edges ih =>
    intro i j
    refine Fin.lastCases (fun j hij => ?_) (fun i' j => ?_) i j
    · exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
    · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
      · simp [rowsPolyMatrix, rowsAffineMatrix]
      · simp only [rowsPolyMatrix, Matrix.of_apply, rowsAffineMatrix, Fin.lastCases_castSucc]
        exact ih (Fin.castSucc_lt_castSucc_iff.mp hij')

lemma rowsPolyMatrix_diag {m : ℕ} (r : Rows F σ m) (i : Fin m) :
    rowsPolyMatrix r i i = 1 := by
  induction r with
  | source => simp [rowsPolyMatrix, rowsAffineMatrix]
  | @snoc n prev edges ih =>
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [rowsPolyMatrix, rowsAffineMatrix]
    · simpa [rowsPolyMatrix, rowsAffineMatrix] using ih i'

lemma rowsPolyMatrix_det {m : ℕ} (r : Rows F σ m) :
    (rowsPolyMatrix r).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (rowsPolyMatrix_isLowerTriangular r)]
  exact Finset.prod_eq_one fun i _ => rowsPolyMatrix_diag r i

lemma rowsPolyMatrix_mulVec {m : ℕ} (r : Rows F σ m) :
    rowsPolyMatrix r *ᵥ r.values = Pi.single ⟨0, rows_pos r⟩ 1 := by
  induction r with
  | source =>
    ext i
    fin_cases i
    simp [rowsPolyMatrix, rowsAffineMatrix, Rows.values, Matrix.mulVec, dotProduct]
  | @snoc n prev edges ih =>
    have hnpos : 0 < n := rows_pos prev
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have hne : Fin.last n ≠ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last] at hv
        omega
      rw [Pi.single_eq_of_ne hne]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, rowsPolyMatrix, Matrix.of_apply,
        rowsAffineMatrix, Fin.lastCases_last, Fin.lastCases_castSucc, affineNeg_polynomial,
        affineOne_polynomial, neg_mul, Finset.sum_neg_distrib, one_mul, Rows.values]
      have hsum : ∑ j : Fin n, (edgeWeight edges j).polynomial * prev.values j =
          (edges.map (fun e => prev.values e.1 * e.2.polynomial)).sum := by
        simpa [mul_comm] using sum_mul_edgeWeight prev.values edges
      rw [hsum, neg_add_cancel]
    · have h_lhs : (rowsPolyMatrix (Rows.snoc prev edges) *ᵥ (Rows.snoc prev edges).values)
          i'.castSucc = (rowsPolyMatrix prev *ᵥ prev.values) i' := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, rowsPolyMatrix, Matrix.of_apply,
          rowsAffineMatrix, Fin.lastCases_castSucc, Fin.lastCases_last, affineZero_polynomial,
          zero_mul, add_zero, Rows.values]
      have hcond : (i' = ⟨0, hnpos⟩) ↔ (i'.castSucc = ⟨0, Nat.succ_pos n⟩) := by
        simp [Fin.ext_iff]
      rw [h_lhs, ih, Pi.single_apply, Pi.single_apply]
      simp only [hcond]

/-- Affine matrix obtained by replacing column `g.sink` of `rowsAffineMatrix g.rows` with `e₀`. -/
def abpAffineMatrix (g : ABP F σ) : Fin g.vertices → Fin g.vertices → Affine F σ :=
  fun i j =>
    if j = g.sink then (if i = ⟨0, g.sink.pos⟩ then affineOne else affineZero)
    else rowsAffineMatrix g.rows i j

lemma abp_polynomial_eq_det (g : ABP F σ) :
    g.polynomial = Matrix.det (Matrix.of fun i j => (abpAffineMatrix g i j).polynomial) := by
  have hmat : (Matrix.of fun i j => (abpAffineMatrix g i j).polynomial) =
      (rowsPolyMatrix g.rows).updateCol g.sink (Pi.single ⟨0, rows_pos g.rows⟩ 1) := by
    ext i j
    by_cases hj : j = g.sink
    · subst hj
      simp only [Matrix.of_apply, abpAffineMatrix, ↓reduceIte, Matrix.updateCol_self,
        Pi.single_apply]
      split_ifs <;> simp
    · simp [abpAffineMatrix, rowsPolyMatrix, hj]
  rw [hmat, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, ← rowsPolyMatrix_mulVec g.rows,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, rowsPolyMatrix_det, one_smul, Matrix.one_mulVec]
  rfl

end RowsMatrix

end ABPToDet

/-! ## Formula Substitution and `VF` Closure -/

section FormulaSubst

open OAI.MatrixMultiplication.Arithmetic OAI.LinearAlgebra.SpectralBooks OAI.Hierarchy

/-- Substitute each input variable of a formula by another formula. -/
def substFormula {F : Type*} {τ σ : Type} :
    Formula F τ → (τ → Formula F σ) → Formula F σ
  | .constant z, _ => .constant z
  | .input i, s => s i
  | .add a b, s => .add (substFormula a s) (substFormula b s)
  | .sub a b, s => .sub (substFormula a s) (substFormula b s)
  | .mul a b, s => .mul (substFormula a s) (substFormula b s)

lemma substFormula_polynomial {F : Type*} {τ σ : Type} [Field F]
    (e : Formula F τ) (s : τ → Formula F σ) :
    (substFormula e s).polynomial =
      MvPolynomial.aeval (fun i => (s i).polynomial) e.polynomial := by
  induction e with
  | constant z => simp [substFormula, Formula.polynomial, expressionPolynomial]
  | input i => simp [substFormula, Formula.polynomial, expressionPolynomial]
  | add a b iha ihb =>
    simp [substFormula, Formula.polynomial, expressionPolynomial, iha, ihb]
  | sub a b iha ihb =>
    simp [substFormula, Formula.polynomial, expressionPolynomial, iha, ihb]
  | mul a b iha ihb =>
    simp [substFormula, Formula.polynomial, expressionPolynomial, iha, ihb]

lemma substFormula_cost_le {F : Type*} {τ σ : Type}
    (e : Formula F τ) (s : τ → Formula F σ) (C : ℕ) (hC : ∀ i, (s i).cost ≤ C) :
    (substFormula e s).cost ≤ (e.cost + 1) * C + e.cost := by
  induction e with
  | constant z => simp [substFormula, Expression.cost]
  | input i => simpa [substFormula, Expression.cost] using hC i
  | add a b iha ihb =>
    simp only [substFormula, Expression.cost]
    nlinarith
  | sub a b iha ihb =>
    simp only [substFormula, Expression.cost]
    nlinarith
  | mul a b iha ihb =>
    simp only [substFormula, Expression.cost]
    nlinarith

/-- Formula computing `∑ x ∈ L, C (c x) * X x`. -/
def sumExprList {F : Type*} {σ : Type} [Zero F] (c : σ → F) : List σ → Expression F σ
  | [] => .constant 0
  | x :: xs => .add (.mul (.constant (c x)) (.input x)) (sumExprList c xs)

lemma sumExprList_polynomial {F : Type*} {σ : Type} [Field F] (c : σ → F) (L : List σ) :
    expressionPolynomial (sumExprList c L) =
      (L.map (fun x => MvPolynomial.C (c x) * MvPolynomial.X x)).sum := by
  induction L with
  | nil => simp [sumExprList, expressionPolynomial]
  | cons x xs ih =>
    simp [sumExprList, expressionPolynomial, ih]

lemma sumExprList_cost {F : Type*} {σ : Type} [Zero F] (c : σ → F) (L : List σ) :
    (sumExprList c L).cost = 2 * L.length := by
  induction L with
  | nil => simp [sumExprList, Expression.cost]
  | cons x xs ih =>
    simp only [sumExprList, Expression.cost, List.length_cons, ih]
    omega

/-- Formula computing an affine-linear polynomial `l : Affine F σ`. -/
noncomputable def affineFormula {F : Type*} {σ : Type} [Zero F] [Fintype σ]
    (l : Affine F σ) : Formula F σ :=
  .add (.constant l.constant) (sumExprList l.coeff (Finset.univ : Finset σ).toList)

lemma affineFormula_polynomial {F : Type*} {σ : Type} [Field F] [Fintype σ]
    (l : Affine F σ) :
    (affineFormula l).polynomial = l.polynomial := by
  simp only [affineFormula, Formula.polynomial, expressionPolynomial, sumExprList_polynomial,
    Affine.polynomial, Finset.sum_map_toList]

lemma affineFormula_cost {F : Type*} {σ : Type} [Zero F] [Fintype σ] (l : Affine F σ) :
    (affineFormula l).cost = 2 * Fintype.card σ + 1 := by
  simp only [affineFormula, Expression.cost, sumExprList_cost, Finset.length_toList,
    Finset.card_univ]
  omega

end FormulaSubst

/-! ## Completeness Reduction and Main Theorem -/

section MainTheorem

open OAI.Computability.VPVNP OAI.Hierarchy

/-- If `detFamily F ∈ VF F`, then every family in `VBP F` also lies in `VF F`. -/
theorem vbp_subset_vf_of_det_in_vf (F : Type*) [Field F]
    (hDet : detFamily F ∈ VF F) : VBP F ⊆ VF F := by
  rintro p ⟨hpPF, g, hg_poly, hg_size⟩
  rcases hDet with ⟨_, f, hf_poly, hf_cost⟩
  refine ⟨hpPF, fun n => substFormula (f (g n).vertices)
      (fun q => affineFormula (abpAffineMatrix (g n) q.1 q.2)), ?_, ?_⟩
  · intro n
    rw [substFormula_polynomial, hf_poly (g n).vertices]
    change MvPolynomial.aeval (fun q : Fin (g n).vertices × Fin (g n).vertices =>
        (affineFormula (abpAffineMatrix (g n) q.1 q.2)).polynomial)
      (Matrix.det (detMatrix F (g n).vertices)) = p.polynomials n
    have hmap : ((detMatrix F (g n).vertices).map
        (MvPolynomial.aeval fun q : Fin (g n).vertices × Fin (g n).vertices =>
          (affineFormula (abpAffineMatrix (g n) q.1 q.2)).polynomial)) =
        Matrix.of fun i j => (abpAffineMatrix (g n) i j).polynomial := by
      ext i j
      simp [detMatrix, affineFormula_polynomial]
    rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, AlgHom.coe_toRingHom,
      hmap, ← abp_polynomial_eq_det (g n), hg_poly n]
  · have h_vert : PolynomiallyBounded (fun n => (g n).vertices) :=
      pb_mono (fun n => Nat.le_add_right _ _) hg_size
    have h_fvert : PolynomiallyBounded (fun n => (f (g n).vertices).cost) :=
      pb_comp hf_cost h_vert
    have h_vars : PolynomiallyBounded (fun n => 2 * Fintype.card (p.varsAt n) + 1) :=
      pb_add (pb_mul (pb_const 2) hpPF.1) (pb_const 1)
    have h_bound : PolynomiallyBounded (fun n =>
        ((f (g n).vertices).cost + 1) * (2 * Fintype.card (p.varsAt n) + 1) +
          (f (g n).vertices).cost) :=
      pb_add (pb_mul (pb_add h_fvert (pb_const 1)) h_vars) h_fvert
    refine pb_mono (fun n => ?_) h_bound
    exact substFormula_cost_le _ _ (2 * Fintype.card (p.varsAt n) + 1) fun q => by
      rw [affineFormula_cost]

/-- **Determinant Has No Polynomial-Size Arithmetic Formulas (`Det ∉ VF(F)`)**:
over any field `F`, assuming `VF F ⊂ VBP F`, the determinant family does not lie in `VF F`. -/
theorem det_not_in_VF (F : Type*) [Field F] (hSep : VF F ⊂ VBP F) :
    detFamily F ∉ VF F := by
  intro hDet
  have hSub : VBP F ⊆ VF F := vbp_subset_vf_of_det_in_vf F hDet
  exact hSep.not_subset hSub

end MainTheorem

end TensorConsequences.DetNotInVF
