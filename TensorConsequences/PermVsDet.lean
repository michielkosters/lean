module

public import Mathlib
public import TensorConsequences.DetNotInVF

@[expose] public section

/-!
# Berkowitz's Algorithm and Valiant's Permanent vs. Determinant Conjecture

This file proves two results in algebraic complexity over arbitrary fields using
**Berkowitz's (1984) division-free Toeplitz determinant algorithm**:

1. **`detFamily_in_VP`**: Over every field `F` (including characteristic `2`), the generic
   determinant family lies in `VP` (`OAI.IsVP`), computed by `O(n^4)`-size division-free
   arithmetic circuits (`det_circuit_size_le`).
2. **`permanent_determinantal_complexity_superpolynomial`**: Over every field `F` satisfying
   OpenAI's permanent circuit lower bound (`OAI.PermanentNotInVP F`, from
   `OAI.Computability.VPVNP.corollary12` for `char(F) ≠ 2`, i.e. `(2 : F) ≠ 0`), Valiant's
   Permanent vs. Determinant Conjecture holds: `permanentPolynomial F n` has no polynomially
   bounded determinantal representation `M.det` with affine-linear entries.
-/

namespace TensorConsequences.PermVsDet

open scoped BigOperators Matrix
open TensorConsequences.DetNotInVF
open TensorConsequences.DetNotInVF.OAI.Computability.VPVNP

/-! ## Verbatim `OAI` Circuit, `VP`, and `Permanent` Definitions -/

namespace OAI

open scoped Classical

/-- A table of `s` binary gates computes `p`. Variables and scalars are free, and the
output and later gates may reuse any previously available value. (Verbatim from `VPVNP.lean`.) -/
def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

/-- `VP` consists of polynomial families computed by polynomial-size exact circuits.
(Verbatim from `VPVNP.lean`.) -/
def IsVP {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]
    (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, Computes (s n) (p n)

/-- A binary addition, subtraction, or multiplication gate in an exact arithmetic circuit.
(Verbatim from `Circuits.lean`.) -/
inductive BinOp where
  | add | sub | mul

/-- Interpret a gate's operation on its two ordered inputs in the target ring. -/
def BinOp.apply {A : Type*} [Ring A] : BinOp → A → A → A
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- A reference available after exactly `n` gates have been computed. -/
inductive Ref (R σ : Type*) (n : ℕ) where
  | var : σ → Ref R σ n
  | const : R → Ref R σ n
  | gate : Fin n → Ref R σ n

/-- A topologically ordered list of arithmetic gates. -/
inductive Program (R σ : Type*) : ℕ → Type _ where
  | nil : Program R σ 0
  | snoc {n : ℕ} (prev : Program R σ n) (op : BinOp) (a b : Ref R σ n) : Program R σ (n + 1)

/-- An arithmetic program with one designated output. Its size index counts binary operations. -/
structure Circuit (R σ : Type*) (n : ℕ) where
  program : Program R σ n
  output : Ref R σ n

variable {R σ A : Type*} {n m : ℕ}

/-- Resolve an operand using the supplied interpretation of constants, inputs, and earlier gates. -/
def Ref.read (scalar : R → A) (input : σ → A) (wires : Fin n → A) : Ref R σ n → A
  | .const r => scalar r
  | .var i => input i
  | .gate i => wires i

/-- Evaluate the gates in topological order and return the value at every gate index. -/
def Program.run [Ring A] (scalar : R → A) (input : σ → A) :
    {n : ℕ} → Program R σ n → Fin n → A
  | _, .nil => Fin.elim0
  | _, .snoc p op a b =>
    let wires := p.run scalar input
    Fin.lastCases (op.apply (a.read scalar input wires) (b.read scalar input wires)) wires

/-- Read the designated output after evaluating the circuit. -/
def Circuit.eval [Ring A] (c : Circuit R σ n) (scalar : R → A) (input : σ → A) : A :=
  c.output.read scalar input (c.program.run scalar input)

/-- The formal polynomial computed when each input is its corresponding indeterminate and each
scalar is a constant polynomial. -/
noncomputable def Circuit.polynomial [CommRing R] (c : Circuit R σ n) : MvPolynomial σ R :=
  c.eval MvPolynomial.C MvPolynomial.X

/-- Renumber gate references while preserving scalar and variable inputs. -/
def Ref.reindex (f : Fin n → Fin m) : Ref R σ n → Ref R σ m
  | .var x => .var x
  | .const r => .const r
  | .gate i => .gate (f i)

private lemma Ref.read_reindex (f : Fin n → Fin m) (s : R → A) (x : σ → A)
    (w : Fin m → A) (r : Ref R σ n) :
    (r.reindex f).read s x w = r.read s x (w ∘ f) := by
  cases r <;> rfl

/-- Append the gates of the second program after those of the first program. -/
def Program.append (p : Program R σ n) : {m : ℕ} → Program R σ m → Program R σ (n + m)
  | _, .nil => p
  | _, .snoc q op a b =>
    .snoc (p.append q) op (a.reindex (Fin.natAdd n)) (b.reindex (Fin.natAdd n))

private lemma Program.run_append_left [Ring A] (s : R → A) (x : σ → A)
    (p : Program R σ n) (q : Program R σ m) :
    (p.append q).run s x ∘ Fin.castAdd m = p.run s x := by
  funext i
  induction q with
  | nil => rfl
  | snoc q op a b ih =>
    simp only [Function.comp_apply, Program.append, Program.run, ← Fin.castSucc_castAdd,
      Fin.lastCases_castSucc]
    exact ih

private lemma Program.run_append_right [Ring A] (s : R → A) (x : σ → A)
    (p : Program R σ n) (q : Program R σ m) :
    (p.append q).run s x ∘ Fin.natAdd n = q.run s x := by
  induction q with
  | nil => funext i; exact i.elim0
  | snoc q op a b ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, Program.append, Program.run, Fin.natAdd_last,
        Ref.read_reindex, ih]
      have h1 : Fin.lastCases (op.apply (a.read s x (q.run s x)) (b.read s x (q.run s x)))
          ((p.append q).run s x) (Fin.last (n + _)) =
          op.apply (a.read s x (q.run s x)) (b.read s x (q.run s x)) := Fin.lastCases_last
      have h2 : Fin.lastCases (op.apply (a.read s x (q.run s x)) (b.read s x (q.run s x)))
          (q.run s x) (Fin.last _) =
          op.apply (a.read s x (q.run s x)) (b.read s x (q.run s x)) := Fin.lastCases_last
      exact h1.trans h2.symm
    · simpa only [Function.comp_apply, Program.append, Program.run, Fin.natAdd_castSucc,
        Fin.lastCases_castSucc] using congrFun ih j

/-- Combine the outputs of two circuits using one additional binary gate. -/
def Circuit.combine (op : BinOp) (c : Circuit R σ n) (d : Circuit R σ m) :
    Circuit R σ (n + m + 1) where
  program := .snoc (c.program.append d.program) op
    (c.output.reindex (Fin.castAdd m)) (d.output.reindex (Fin.natAdd n))
  output := .gate (Fin.last (n + m))

lemma Circuit.polynomial_combine [CommRing R] (op : BinOp)
    (c : Circuit R σ n) (d : Circuit R σ m) :
    (c.combine op d).polynomial = op.apply c.polynomial d.polynomial := by
  simp only [Circuit.polynomial, Circuit.eval, Circuit.combine, Program.run, Ref.read_reindex,
    Program.run_append_left, Program.run_append_right]
  simp [Ref.read]

/-- Every multivariate polynomial is the formal output of a finite exact circuit. -/
theorem exists_circuit_polynomial [CommRing R] (p : MvPolynomial σ R) :
    ∃ n, ∃ c : Circuit R σ n, c.polynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, ⟨.nil, .const a⟩, rfl⟩
  | add p q hp hq =>
    obtain ⟨n, c, hc⟩ := hp
    obtain ⟨m, d, hd⟩ := hq
    exact ⟨n + m + 1, c.combine .add d, by rw [Circuit.polynomial_combine, hc, hd]; rfl⟩
  | mul_X p i hp =>
    obtain ⟨n, c, hc⟩ := hp
    exact ⟨n + 0 + 1, c.combine .mul ⟨.nil, .var i⟩,
      by rw [Circuit.polynomial_combine, hc]; rfl⟩

/-- Minimum number of binary arithmetic gates in a circuit computing `p`.
(Verbatim from `CircuitSize.lean`.) -/
noncomputable def circuitSize [CommRing R] (p : MvPolynomial σ R) : ℕ := by
  classical
  exact Nat.find (exists_circuit_polynomial p)

lemma circuitSize_le_iff [CommRing R] {p : MvPolynomial σ R} {n : ℕ} :
    circuitSize p ≤ n ↔ ∃ m ≤ n, ∃ c : Circuit R σ m, c.polynomial = p := by
  classical
  exact Nat.find_le_iff (exists_circuit_polynomial p) n

lemma circuitSize_le_of_circuit [CommRing R] {n : ℕ} (c : Circuit R σ n) :
    circuitSize c.polynomial ≤ n :=
  circuitSize_le_iff.mpr ⟨n, le_rfl, c, rfl⟩

/-- The generic `n × n` permanent polynomial over `F`. -/
noncomputable def permanentPolynomial (F : Type*) [CommSemiring F] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) F :=
  Matrix.permanent (Matrix.of fun i j => MvPolynomial.X (i, j))

/-- OpenAI's superpolynomial circuit lower bound for the permanent (`Separation.corollary12`
specialized to a field `F` of characteristic `≠ 2`). -/
def PermanentNotInVP (F : Type*) [Field F] : Prop :=
  ∀ C : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, n ^ C < circuitSize (permanentPolynomial F n)

/-- Every `Circuit` of size `s` witnesses `Computes s`. -/
lemma computes_of_circuit {F σ : Type*} [Field F] {s : ℕ} (c : Circuit F σ s) :
    Computes s c.polynomial := by
  refine ⟨c.program.run MvPolynomial.C MvPolynomial.X, ?_, ?_⟩
  · have hread : ∀ {k : ℕ} (p : Program F σ k) (r : Ref F σ k),
        (∃ j : σ, MvPolynomial.X j = r.read MvPolynomial.C MvPolynomial.X (p.run MvPolynomial.C MvPolynomial.X)) ∨
        (∃ a : F, MvPolynomial.C a = r.read MvPolynomial.C MvPolynomial.X (p.run MvPolynomial.C MvPolynomial.X)) ∨
        ∃ j : Fin k, j.val < k ∧ p.run MvPolynomial.C MvPolynomial.X j =
          r.read MvPolynomial.C MvPolynomial.X (p.run MvPolynomial.C MvPolynomial.X) := by
      intro k p r
      cases r with
      | var j => exact Or.inl ⟨j, rfl⟩
      | const a => exact Or.inr (Or.inl ⟨a, rfl⟩)
      | gate j => exact Or.inr (Or.inr ⟨j, j.isLt, rfl⟩)
    exact hread c.program c.output
  · intro i
    have hstep : ∀ {k : ℕ} (p : Program F σ k) (i : Fin k),
        ∃ a b,
          ((∃ j : σ, MvPolynomial.X j = a) ∨ (∃ c₀ : F, MvPolynomial.C c₀ = a) ∨
            ∃ j : Fin k, j.val < i.val ∧ p.run MvPolynomial.C MvPolynomial.X j = a) ∧
          ((∃ j : σ, MvPolynomial.X j = b) ∨ (∃ c₀ : F, MvPolynomial.C c₀ = b) ∨
            ∃ j : Fin k, j.val < i.val ∧ p.run MvPolynomial.C MvPolynomial.X j = b) ∧
          (p.run MvPolynomial.C MvPolynomial.X i = a + b ∨
           p.run MvPolynomial.C MvPolynomial.X i = a - b ∨
           p.run MvPolynomial.C MvPolynomial.X i = a * b) := by
      intro k p i
      induction p with
      | nil => exact i.elim0
      | @snoc k' p' op ra rb ih =>
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · let w := p'.run MvPolynomial.C MvPolynomial.X
          refine ⟨ra.read MvPolynomial.C MvPolynomial.X w,
                  rb.read MvPolynomial.C MvPolynomial.X w, ?_, ?_, ?_⟩
          · cases ra with
            | var j => exact Or.inl ⟨j, rfl⟩
            | const a => exact Or.inr (Or.inl ⟨a, rfl⟩)
            | gate j => exact Or.inr (Or.inr ⟨j.castSucc, j.isLt, by simp [Program.run, w, Ref.read]⟩)
          · cases rb with
            | var j => exact Or.inl ⟨j, rfl⟩
            | const a => exact Or.inr (Or.inl ⟨a, rfl⟩)
            | gate j => exact Or.inr (Or.inr ⟨j.castSucc, j.isLt, by simp [Program.run, w, Ref.read]⟩)
          · cases op <;> simp [Program.run, OAI.BinOp.apply, w]
        · obtain ⟨a, b, ha, hb, hop⟩ := ih i'
          have lift : ∀ {x : MvPolynomial σ F},
              ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ c₀ : F, MvPolynomial.C c₀ = x) ∨
                ∃ j : Fin k', j.val < i'.val ∧ p'.run MvPolynomial.C MvPolynomial.X j = x) →
              ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ c₀ : F, MvPolynomial.C c₀ = x) ∨
                ∃ j : Fin (k' + 1), j.val < i'.castSucc.val ∧
                  (Program.snoc p' op ra rb).run MvPolynomial.C MvPolynomial.X j = x) := by
            rintro x (hx | hx | ⟨j, hj, hjx⟩)
            · exact Or.inl hx
            · exact Or.inr (Or.inl hx)
            · exact Or.inr (Or.inr ⟨j.castSucc, hj, by simp [Program.run, hjx]⟩)
          exact ⟨a, b, lift ha, lift hb, by simpa [Program.run] using hop⟩
    exact hstep c.program i

lemma computes_mono {F σ : Type*} [Field F] {s s' : ℕ} {p : MvPolynomial σ F}
    (hss' : s ≤ s') (hp : Computes s p) : Computes s' p := by
  obtain ⟨v, hp_avail, hv⟩ := hp
  let v' : Fin s' → MvPolynomial σ F := fun i =>
    if h : i.val < s then v ⟨i.val, h⟩ else MvPolynomial.C 0 + MvPolynomial.C 0
  have lift : ∀ {k k' : ℕ} (hk : k ≤ s) (hkk' : k ≤ k') {x : MvPolynomial σ F},
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x) →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s', j.val < k' ∧ v' j = x) := by
    rintro k k' hk hkk' x (hx | hx | ⟨j, hj, hjx⟩)
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · have hj' : j.val < s' := lt_of_lt_of_le j.isLt hss'
      exact Or.inr (Or.inr ⟨⟨j.val, hj'⟩, lt_of_lt_of_le hj hkk',
        by simp [v', j.isLt, hjx]⟩)
  refine ⟨v', lift le_rfl hss' hp_avail, fun i => ?_⟩
  by_cases hi : i.val < s
  · obtain ⟨a, b, ha, hb, hop⟩ := hv ⟨i.val, hi⟩
    exact ⟨a, b, lift (le_of_lt hi) le_rfl ha, lift (le_of_lt hi) le_rfl hb,
      by simpa [v', hi] using hop⟩
  · exact ⟨MvPolynomial.C 0, MvPolynomial.C 0,
      Or.inr (Or.inl ⟨0, rfl⟩), Or.inr (Or.inl ⟨0, rfl⟩),
      Or.inl (by simp [v', hi])⟩

end OAI

/-! ## Berkowitz's (1984) Division-Free Toeplitz Algorithm -/

section Berkowitz

variable {R : Type*} [CommRing R]

/-- Bottom-right `m × m` principal submatrix of an `(m + 1) × (m + 1)` matrix. -/
def submatrixTail {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    Matrix (Fin m) (Fin m) R :=
  A.submatrix Fin.succ Fin.succ

/-- Top row (excluding `(0, 0)`) of an `(m + 1) × (m + 1)` matrix. -/
def topRowTail {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin m → R :=
  fun j => A 0 j.succ

/-- Left column (excluding `(0, 0)`) of an `(m + 1) × (m + 1)` matrix. -/
def leftColTail {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin m → R :=
  fun i => A i.succ 0

/-- Coefficient vector of `A.charpoly`: `berkowitzVec A i = A.charpoly.coeff i`. -/
noncomputable def berkowitzVec {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Fin (n + 1) → R :=
  fun i => A.charpoly.coeff i.val

/-- Berkowitz's `(m + 2) × (m + 1)` Toeplitz transition matrix from `submatrixTail A` to `A`. -/
noncomputable def berkowitzToeplitz {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    Matrix (Fin (m + 2)) (Fin (m + 1)) R :=
  Matrix.of fun t s =>
    if t.val = s.val + 1 then 1
    else if t.val = s.val then -A 0 0
    else if t.val < s.val then -(topRowTail A ⬝ᵥ (submatrixTail A ^ (s.val - t.val - 1) *ᵥ leftColTail A))
    else 0

lemma det_eq_sign_berkowitzVec_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.det = (-1 : R) ^ n * berkowitzVec A 0 := by
  have heval : Polynomial.eval 0 A.charpoly = (-1 : R) ^ n * A.det := by
    have hmap : (A.charmatrix.map (Polynomial.evalRingHom 0)) = -A := by
      ext i j
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, Matrix.charmatrix_apply,
        Matrix.diagonal_apply, Matrix.neg_apply]
      split_ifs <;> simp
    have hdet : Polynomial.eval 0 A.charpoly = (A.charmatrix.map (Polynomial.evalRingHom 0)).det := by
      change (Polynomial.evalRingHom 0) A.charmatrix.det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
    rw [hdet, hmap, Matrix.det_neg, Fintype.card_fin]
  have h0 : berkowitzVec A 0 = Polynomial.eval 0 A.charpoly := by
    simp [berkowitzVec, Polynomial.coeff_zero_eq_eval_zero]
  rw [h0, heval, ← mul_assoc, ← mul_pow]
  simp

private lemma det_block_succ {m : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    B.det = B 0 0 * (submatrixTail B).det -
      topRowTail B ⬝ᵥ ((submatrixTail B).adjugate *ᵥ leftColTail B) := by
  cases m with
  | zero =>
    simp [submatrixTail, topRowTail, dotProduct]
  | succ k =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ]
    have h0 : B 0 0 * (B.submatrix Fin.succ Fin.succ).det = B 0 0 * (submatrixTail B).det := rfl
    rw [h0, sub_eq_add_neg]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : (B.submatrix Fin.succ j.succ.succAbove).det =
        ∑ i : Fin (k + 1), (-1 : S) ^ i.val * B i.succ 0 *
          ((submatrixTail B).submatrix i.succAbove j.succAbove).det := by
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.submatrix_apply, Fin.succ_succAbove_zero]
      congr 1
      congr 1
      ext u v
      simp [submatrixTail, Fin.succ_succAbove_succ]
    rw [hcol, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [topRowTail, leftColTail]
    have hsign : -((-1 : S) ^ (j.val + 1) * (-1 : S) ^ i.val) = (-1 : S) ^ (i.val + j.val) := by
      rw [pow_add, pow_add, pow_one]
      ring
    calc
      (-1 : S) ^ (j.val + 1) * B 0 j.succ *
          ((-1 : S) ^ i.val * B i.succ 0 * ((submatrixTail B).submatrix i.succAbove j.succAbove).det)
          = -((-1 : S) ^ (j.val + 1) * (-1 : S) ^ i.val) *
              -(B 0 j.succ * (((submatrixTail B).submatrix i.succAbove j.succAbove).det * B i.succ 0)) := by
            ring
      _ = -(B 0 j.succ *
            ((-1 : S) ^ (i.val + j.val) *
              ((submatrixTail B).submatrix i.succAbove j.succAbove).det * B i.succ 0)) := by
            rw [hsign]
            ring

private lemma charmatrix_natDegree_le {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.charpoly.natDegree ≤ m := by
  nontriviality R
  exact (M.charpoly_natDegree_eq_dim).trans_le (by simp)

private lemma commute_scalar_mul {m : ℕ} (x : Polynomial R) (M : Matrix (Fin m) (Fin m) (Polynomial R)) :
    Matrix.scalar (Fin m) x * M = M * Matrix.scalar (Fin m) x := by
  ext i j
  simp [Matrix.scalar, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

private lemma charmatrix_geom_telescope {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    ∀ r : ℕ, M.charmatrix *
        (∑ k ∈ Finset.range r,
          (Polynomial.X (R := R) ^ (r - 1 - k)) • Polynomial.C.mapMatrix (M ^ k)) =
      (Polynomial.X (R := R) ^ r) • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) -
        Polynomial.C.mapMatrix (M ^ r) := by
  intro r
  set Λ : Matrix (Fin m) (Fin m) (Polynomial R) := Matrix.scalar (Fin m) Polynomial.X
  set ℳ : Matrix (Fin m) (Fin m) (Polynomial R) := Polynomial.C.mapMatrix M
  have hchar : M.charmatrix = Λ - ℳ := rfl
  have hcomm : Λ * ℳ = ℳ * Λ := commute_scalar_mul Polynomial.X ℳ
  have hΛpow : ∀ k : ℕ, (Polynomial.X (R := R) ^ k) • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) = Λ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      apply Matrix.ext
      intro i j
      simp [Λ, Matrix.mul_diagonal]
      ring
  have hℳpow : ∀ k : ℕ, Polynomial.C.mapMatrix (M ^ k) = ℳ ^ k := fun k => by
    rw [map_pow]
  have hsum : ∀ k : ℕ,
      (∑ j ∈ Finset.range k, (Polynomial.X (R := R) ^ (k - 1 - j)) • Polynomial.C.mapMatrix (M ^ j)) =
      ∑ j ∈ Finset.range k, Λ ^ (k - 1 - j) * ℳ ^ j := by
    intro k
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hΛpow, ← hℳpow]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hcomm_pow : ∀ k : ℕ, ℳ * Λ ^ k = Λ ^ k * ℳ := by
    intro k
    induction k with
    | zero => simp
    | succ s ihs => rw [pow_succ', ← mul_assoc, hcomm.symm, mul_assoc, ihs, ← mul_assoc, ← pow_succ']
  rw [hchar, hsum r, hΛpow r, hℳpow r]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ']
    have hterm : ∀ k ∈ Finset.range r, Λ ^ (r + 1 - 1 - (k + 1)) * ℳ ^ (k + 1) =
        (Λ ^ (r - 1 - k) * ℳ ^ k) * ℳ := by
      intro k hk
      have hkr : k < r := Finset.mem_range.mp hk
      have heq : r + 1 - 1 - (k + 1) = r - 1 - k := by omega
      rw [heq, pow_succ, mul_assoc]
    have hr1 : r + 1 - 1 = r := Nat.add_sub_cancel r 1
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Nat.sub_zero, hr1, pow_zero, mul_one]
    have hcomm_sum : (Λ - ℳ) * ((∑ k ∈ Finset.range r, Λ ^ (r - 1 - k) * ℳ ^ k) * ℳ) =
        ((Λ - ℳ) * ∑ k ∈ Finset.range r, Λ ^ (r - 1 - k) * ℳ ^ k) * ℳ := by
      rw [mul_assoc]
    rw [mul_add, hcomm_sum, ih]
    have hΛr : (Λ - ℳ) * Λ ^ r = Λ ^ (r + 1) - ℳ * Λ ^ r := by
      rw [sub_mul, pow_succ']
    rw [hΛr, hcomm_pow r, sub_mul, ← pow_succ (ℳ) r]
    simp only [sub_eq_add_neg]
    abel

/-- Explicit polynomial identity for `adjugate (X • 1 - C M)` over ANY commutative ring `R`. -/
lemma charmatrix_adjugate_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.charmatrix.adjugate =
      ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range r,
        (Polynomial.C (M.charpoly.coeff r) * Polynomial.X ^ (r - 1 - k)) •
          Polynomial.C.mapMatrix (M ^ k) := by
  let Q : Matrix (Fin m) (Fin m) (Polynomial R) :=
    ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range r,
      (Polynomial.C (M.charpoly.coeff r) * Polynomial.X ^ (r - 1 - k)) •
        Polynomial.C.mapMatrix (M ^ k)
  have hmulQ : M.charmatrix * Q = M.charpoly • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) := by
    have h1 : M.charmatrix * Q = ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (M.charpoly.coeff r) •
          (M.charmatrix * ∑ k ∈ Finset.range r,
            (Polynomial.X (R := R) ^ (r - 1 - k)) • Polynomial.C.mapMatrix (M ^ k)) := by
      simp only [Q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul, Matrix.mul_smul]
    rw [h1]
    simp only [charmatrix_geom_telescope, smul_sub, Finset.sum_sub_distrib]
    have hpoly : (∑ r ∈ Finset.range (m + 1),
        Polynomial.C (M.charpoly.coeff r) • ((Polynomial.X (R := R) ^ r) • (1 : Matrix (Fin m) (Fin m) (Polynomial R)))) =
        M.charpoly • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) := by
      have hdeg : M.charpoly.natDegree < m + 1 := Nat.lt_succ_of_le (charmatrix_natDegree_le M)
      conv_rhs => rw [Polynomial.as_sum_range' M.charpoly (m + 1) hdeg]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← smul_assoc, smul_eq_mul, Polynomial.C_mul_X_pow_eq_monomial]
    have hCH : (∑ r ∈ Finset.range (m + 1),
        Polynomial.C (M.charpoly.coeff r) • Polynomial.C.mapMatrix (M ^ r)) = 0 := by
      have hdeg : M.charpoly.natDegree < m + 1 := Nat.lt_succ_of_le (charmatrix_natDegree_le M)
      have hae : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
      have hae_sum : Polynomial.aeval M M.charpoly =
          ∑ r ∈ Finset.range (m + 1), M.charpoly.coeff r • M ^ r := by
        conv_lhs => rw [Polynomial.as_sum_range' M.charpoly (m + 1) hdeg]
        simp [map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
      have hmap0 : Polynomial.C.mapMatrix (∑ r ∈ Finset.range (m + 1), M.charpoly.coeff r • M ^ r) = 0 := by
        rw [← hae_sum, hae]
        simp
      rw [← hmap0]
      ext i j
      simp [Finset.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul]
    rw [hpoly, hCH, sub_zero]
  have hmulAdj : M.charmatrix * M.charmatrix.adjugate =
      M.charpoly • (1 : Matrix (Fin m) (Fin m) (Polynomial R)) := by
    rw [Matrix.mul_adjugate]
    rfl
  have hcancel : M.charpoly • M.charmatrix.adjugate = M.charpoly • Q := by
    calc
      M.charpoly • M.charmatrix.adjugate
          = (M.charmatrix.adjugate * M.charmatrix) * M.charmatrix.adjugate := by
            rw [Matrix.adjugate_mul]
            change _ = (M.charpoly • (1 : Matrix (Fin m) (Fin m) (Polynomial R))) * _
            rw [smul_mul_assoc, one_mul]
      _ = M.charmatrix.adjugate * (M.charmatrix * M.charmatrix.adjugate) := by rw [mul_assoc]
      _ = M.charmatrix.adjugate * (M.charmatrix * Q) := by rw [hmulAdj, hmulQ]
      _ = (M.charmatrix.adjugate * M.charmatrix) * Q := by rw [← mul_assoc]
      _ = M.charpoly • Q := by
            rw [Matrix.adjugate_mul]
            change (M.charpoly • (1 : Matrix (Fin m) (Fin m) (Polynomial R))) * Q = _
            rw [smul_mul_assoc, one_mul]
  have hreg : IsRegular M.charpoly := (Matrix.charpoly_monic M).isRegular
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun X : Matrix (Fin m) (Fin m) (Polynomial R) => X i j) hcancel
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact hreg.left hij

private lemma dotProduct_smul_mapMatrix_mulVec {m : ℕ} (v w : Fin m → R) (c : Polynomial R)
    (N : Matrix (Fin m) (Fin m) R) :
    (fun j => -Polynomial.C (v j)) ⬝ᵥ ((c • Polynomial.C.mapMatrix N) *ᵥ fun i => -Polynomial.C (w i)) =
      c * Polynomial.C (v ⬝ᵥ (N *ᵥ w)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, neg_mul, mul_neg, neg_neg, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma charpoly_succ {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    A.charpoly = (Polynomial.X - Polynomial.C (A 0 0)) * (submatrixTail A).charpoly -
      ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range r,
        Polynomial.C ((submatrixTail A).charpoly.coeff r *
          (topRowTail A ⬝ᵥ (submatrixTail A ^ k *ᵥ leftColTail A))) *
          Polynomial.X ^ (r - 1 - k) := by
  change A.charmatrix.det = _
  rw [det_block_succ A.charmatrix]
  have h00 : A.charmatrix 0 0 = Polynomial.X - Polynomial.C (A 0 0) := by
    simp
  have hsub : submatrixTail A.charmatrix = (submatrixTail A).charmatrix := by
    apply Matrix.ext
    intro i j
    simp only [submatrixTail, Matrix.submatrix_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  have htop : topRowTail A.charmatrix = fun j => -Polynomial.C (topRowTail A j) := by
    ext j
    have hne : (0 : Fin (m + 1)) ≠ j.succ := fun h => Fin.succ_ne_zero j h.symm
    simp [topRowTail, hne]
  have hcol : leftColTail A.charmatrix = fun i => -Polynomial.C (leftColTail A i) := by
    ext i
    simp [leftColTail, Fin.succ_ne_zero]
  rw [h00, hsub, htop, hcol]
  change (Polynomial.X - Polynomial.C (A 0 0)) * (submatrixTail A).charpoly - _ = _
  congr 1
  rw [charmatrix_adjugate_eq (submatrixTail A)]
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul_mapMatrix_mulVec]
  rw [map_mul]
  ring

private lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- **Berkowitz's Exact Coefficient Recurrence**:
`berkowitzVec A = berkowitzToeplitz A *ᵥ berkowitzVec (submatrixTail A)` over ANY commutative ring `R`. -/
theorem berkowitz_recurrence {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    berkowitzVec A = berkowitzToeplitz A *ᵥ berkowitzVec (submatrixTail A) := by
  ext t
  simp only [berkowitzVec, Matrix.mulVec, dotProduct, berkowitzToeplitz, Matrix.of_apply]
  rw [charpoly_succ A]
  set M := submatrixTail A
  have hdeg : M.charpoly.natDegree < m + 1 := Nat.lt_succ_of_le (charmatrix_natDegree_le M)
  have hpoly : M.charpoly = ∑ s : Fin (m + 1), Polynomial.C (M.charpoly.coeff s.val) * Polynomial.X ^ s.val := by
    conv_lhs => rw [Polynomial.as_sum_range' M.charpoly (m + 1) hdeg]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have h1 : ((Polynomial.X - Polynomial.C (A 0 0)) * M.charpoly).coeff t.val =
      ∑ s : Fin (m + 1), M.charpoly.coeff s.val *
        ((if t.val = s.val + 1 then (1 : R) else 0) + (if t.val = s.val then -A 0 0 else 0)) := by
    conv_lhs => rw [hpoly]
    rw [Finset.mul_sum, poly_finset_sum_coeff]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sub_mul, Polynomial.coeff_sub]
    have hX : (Polynomial.X * (Polynomial.C (M.charpoly.coeff s.val) * Polynomial.X ^ s.val)).coeff t.val =
        M.charpoly.coeff s.val * (if t.val = s.val + 1 then (1 : R) else 0) := by
      have hmul : Polynomial.X * (Polynomial.C (M.charpoly.coeff s.val) * Polynomial.X ^ s.val) =
          Polynomial.C (M.charpoly.coeff s.val) * Polynomial.X ^ (s.val + 1) := by ring
      rw [hmul, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp
    have hC : (Polynomial.C (A 0 0) * (Polynomial.C (M.charpoly.coeff s.val) * Polynomial.X ^ s.val)).coeff t.val =
        M.charpoly.coeff s.val * (if t.val = s.val then A 0 0 else 0) := by
      have hmul : Polynomial.C (A 0 0) * (Polynomial.C (M.charpoly.coeff s.val) * Polynomial.X ^ s.val) =
          Polynomial.C (A 0 0 * M.charpoly.coeff s.val) * Polynomial.X ^ s.val := by
        rw [← mul_assoc, ← map_mul]
      rw [hmul, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp [mul_comm]
    rw [hX, hC]
    split_ifs <;> ring
  have h2 : (∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range r,
        Polynomial.C (M.charpoly.coeff r * (topRowTail A ⬝ᵥ (M ^ k *ᵥ leftColTail A))) *
          Polynomial.X ^ (r - 1 - k)).coeff t.val =
      ∑ s : Fin (m + 1), M.charpoly.coeff s.val *
        (if t.val < s.val then (topRowTail A ⬝ᵥ (M ^ (s.val - t.val - 1) *ᵥ leftColTail A)) else 0) := by
    rw [poly_finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [poly_finset_sum_coeff]
    by_cases hts : t.val < s.val
    · have hk_mem : s.val - t.val - 1 ∈ Finset.range s.val := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (s.val - t.val - 1)]
      · have heq : s.val - 1 - (s.val - t.val - 1) = t.val := by omega
        rw [heq, Polynomial.coeff_C_mul_X_pow]
        simp [hts]
      · intro k hk hne
        have hks : k < s.val := Finset.mem_range.mp hk
        have hneq : s.val - 1 - k ≠ t.val := by omega
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [hneq.symm]
      · intro habs; exact False.elim (habs hk_mem)
    · simp only [hts, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hks : k < s.val := Finset.mem_range.mp hk
      have hneq : s.val - 1 - k ≠ t.val := by omega
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [hneq.symm]
  rw [Polynomial.coeff_sub, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1eq : t.val = s.val + 1
  · simp [h1eq]
  · by_cases h2eq : t.val = s.val
    · simp [h2eq, mul_comm]
    · by_cases hlt : t.val < s.val
      · simp only [h1eq, h2eq, hlt, ↓reduceIte, dotProduct, Matrix.mulVec]
        ring
      · simp [h1eq, h2eq, hlt]

end Berkowitz

/-! ## Division-Free `ValidTape` Arithmetic Circuit Builder -/

section TapeBuilder

variable {F σ : Type*} [Field F]

/-- `p` is available given previously computed gate polynomials `L`. -/
def Avail (L : List (MvPolynomial σ F)) (p : MvPolynomial σ F) : Prop :=
  (∃ j : σ, MvPolynomial.X j = p) ∨ (∃ a : F, MvPolynomial.C a = p) ∨ p ∈ L

/-- A reversed straight-line tape: every head element is `+`, `-`, or `*` of two elements
available in its tail. -/
inductive ValidTape : List (MvPolynomial σ F) → Prop
  | nil : ValidTape []
  | cons {g : MvPolynomial σ F} {L : List (MvPolynomial σ F)} :
      ValidTape L →
      (∃ a b, Avail L a ∧ Avail L b ∧ (g = a + b ∨ g = a - b ∨ g = a * b)) →
      ValidTape (g :: L)

private lemma avail_mono {L₁ L₂ : List (MvPolynomial σ F)} (hsub : ∀ x ∈ L₁, x ∈ L₂)
    {p : MvPolynomial σ F} (hp : Avail L₁ p) : Avail L₂ p := by
  rcases hp with hx | hc | hm
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (hsub p hm))

private lemma avail_X (L : List (MvPolynomial σ F)) (j : σ) : Avail L (MvPolynomial.X j) :=
  Or.inl ⟨j, rfl⟩

private lemma avail_C (L : List (MvPolynomial σ F)) (a : F) : Avail L (MvPolynomial.C a) :=
  Or.inr (Or.inl ⟨a, rfl⟩)

private lemma validTape_program {L : List (MvPolynomial σ F)} (hL : ValidTape L) :
    ∃ p : OAI.Program F σ L.length,
      ∀ i : Fin L.length, p.run MvPolynomial.C MvPolynomial.X i = L.reverse[i.val] := by
  induction hL with
  | nil =>
    exact ⟨.nil, fun i => i.elim0⟩
  | @cons g L hL' hstep ih =>
    obtain ⟨p', hp'⟩ := ih
    obtain ⟨a, b, ha, hb, hop⟩ := hstep
    have getRef : ∀ {x : MvPolynomial σ F}, Avail L x →
        ∃ r : OAI.Ref F σ L.length, r.read MvPolynomial.C MvPolynomial.X (p'.run MvPolynomial.C MvPolynomial.X) = x := by
      rintro x (⟨j, rfl⟩ | ⟨c, rfl⟩ | hx)
      · exact ⟨.var j, rfl⟩
      · exact ⟨.const c, rfl⟩
      · have hxrev : x ∈ L.reverse := List.mem_reverse.mpr hx
        obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxrev
        have hk' : k < L.length := by simpa using hk
        exact ⟨.gate ⟨k, hk'⟩, by simpa [OAI.Ref.read, hp' ⟨k, hk'⟩] using hkx⟩
    obtain ⟨ra, hra⟩ := getRef ha
    obtain ⟨rb, hrb⟩ := getRef hb
    rcases hop with rfl | rfl | rfl
    · refine ⟨.snoc p' .add ra rb, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [OAI.Program.run, OAI.BinOp.apply, hra, hrb]
      · have hj : j.val < L.reverse.length := by simp
        simp [OAI.Program.run, hp' j, List.getElem_append_left hj]
    · refine ⟨.snoc p' .sub ra rb, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [OAI.Program.run, OAI.BinOp.apply, hra, hrb]
      · have hj : j.val < L.reverse.length := by simp
        simp [OAI.Program.run, hp' j, List.getElem_append_left hj]
    · refine ⟨.snoc p' .mul ra rb, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [OAI.Program.run, OAI.BinOp.apply, hra, hrb]
      · have hj : j.val < L.reverse.length := by simp
        simp [OAI.Program.run, hp' j, List.getElem_append_left hj]

/-- Compile a `ValidTape L` and an available polynomial `p` into a `Circuit` of size `L.length`. -/
lemma exists_circuit_of_validTape {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    {p : MvPolynomial σ F} (hp : Avail L p) :
    ∃ c : OAI.Circuit F σ L.length, c.polynomial = p := by
  obtain ⟨prog, hprog⟩ := validTape_program hL
  rcases hp with ⟨j, rfl⟩ | ⟨a, rfl⟩ | hp
  · exact ⟨⟨prog, .var j⟩, rfl⟩
  · exact ⟨⟨prog, .const a⟩, rfl⟩
  · have hrev : p ∈ L.reverse := List.mem_reverse.mpr hp
    obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hrev
    have hk' : k < L.length := by simpa using hk
    exact ⟨⟨prog, .gate ⟨k, hk'⟩⟩, by simpa [OAI.Circuit.polynomial, OAI.Circuit.eval, OAI.Ref.read, hprog] using hkp⟩

private lemma tape_binop {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    {a b g : MvPolynomial σ F} (ha : Avail L a) (hb : Avail L b)
    (hg : g = a + b ∨ g = a - b ∨ g = a * b) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧ Avail L' g ∧ L'.length ≤ L.length + 1 :=
  ⟨g :: L, ValidTape.cons hL ⟨a, b, ha, hb, hg⟩, fun _ hx => List.mem_cons_of_mem _ hx,
    Or.inr (Or.inr List.mem_cons_self), le_rfl⟩

private lemma tape_sum_list {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    (xs : List (MvPolynomial σ F)) (hxs : ∀ x ∈ xs, Avail L x) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧ Avail L' xs.sum ∧ L'.length ≤ L.length + xs.length := by
  induction xs generalizing L with
  | nil =>
    exact ⟨L, hL, fun _ hx => hx, by simpa using avail_C L 0, by simp⟩
  | cons x xs ih =>
    have hx : Avail L x := hxs x List.mem_cons_self
    have hxs' : ∀ y ∈ xs, Avail L y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    obtain ⟨L₁, hL₁, hsub₁, hsum₁, hlen₁⟩ := ih hL hxs'
    obtain ⟨L₂, hL₂, hsub₂, hsum₂, hlen₂⟩ :=
      tape_binop hL₁ (avail_mono hsub₁ hx) hsum₁ (Or.inl rfl)
    exact ⟨L₂, hL₂, fun z hz => hsub₂ z (hsub₁ z hz), hsum₂, by simp only [List.length_cons]; omega⟩

private lemma tape_sum_fin {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    {k : ℕ} (f : Fin k → MvPolynomial σ F) (hf : ∀ i, Avail L (f i)) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧ Avail L' (∑ i : Fin k, f i) ∧ L'.length ≤ L.length + k := by
  have hlist : ∀ x ∈ List.ofFn f, Avail L x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hf i
  obtain ⟨L', hL', hsub, hsum, hlen⟩ := tape_sum_list hL (List.ofFn f) hlist
  have hsum_eq : (List.ofFn f).sum = ∑ i : Fin k, f i := by
    simpa using Fin.sum_ofFn f
  rw [hsum_eq] at hsum
  simp only [List.length_ofFn] at hlen
  exact ⟨L', hL', hsub, hsum, hlen⟩

private lemma tape_dotProduct {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    {k : ℕ} (u v : Fin k → MvPolynomial σ F)
    (hu : ∀ i, Avail L (u i)) (hv : ∀ i, Avail L (v i)) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧ Avail L' (u ⬝ᵥ v) ∧ L'.length ≤ L.length + 2 * k := by
  have hprods : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ L₁, ValidTape L₁ ∧ (∀ x ∈ L, x ∈ L₁) ∧
        (∀ i : Fin k, i.val < m → Avail L₁ (u i * v i)) ∧ L₁.length ≤ L.length + m := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨L, hL, fun _ hx => hx, fun i hi => False.elim (Nat.not_lt_zero _ hi), by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨L₁, hL₁, hsub₁, hi₁, hlen₁⟩ := ih (Nat.le_of_succ_le hm)
      let idx : Fin k := ⟨m, hm⟩
      obtain ⟨L₂, hL₂, hsub₂, hprod, hlen₂⟩ :=
        tape_binop hL₁ (avail_mono hsub₁ (hu idx)) (avail_mono hsub₁ (hv idx)) (Or.inr (Or.inr rfl))
      refine ⟨L₂, hL₂, fun x hx => hsub₂ x (hsub₁ x hx), fun i hi => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact avail_mono hsub₂ (hi₁ i hlt)
      · have : i = idx := Fin.ext heq
        subst this
        exact hprod
  obtain ⟨L₁, hL₁, hsub₁, hprod, hlen₁⟩ := hprods k le_rfl
  obtain ⟨L₂, hL₂, hsub₂, hsum, hlen₂⟩ :=
    tape_sum_fin hL₁ (fun i => u i * v i) (fun i => hprod i i.isLt)
  exact ⟨L₂, hL₂, fun x hx => hsub₂ x (hsub₁ x hx), hsum, by omega⟩

private lemma tape_mulVec {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    {r c : ℕ} (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) (v : Fin c → MvPolynomial σ F)
    (hM : ∀ i j, Avail L (M i j)) (hv : ∀ j, Avail L (v j)) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧
      (∀ i, Avail L' ((M *ᵥ v) i)) ∧ L'.length ≤ L.length + 2 * r * c := by
  have hrows : ∀ (m : ℕ) (hm : m ≤ r),
      ∃ L₁, ValidTape L₁ ∧ (∀ x ∈ L, x ∈ L₁) ∧
        (∀ i : Fin r, i.val < m → Avail L₁ ((M *ᵥ v) i)) ∧ L₁.length ≤ L.length + m * (2 * c) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨L, hL, fun _ hx => hx, fun i hi => False.elim (Nat.not_lt_zero _ hi), by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨L₁, hL₁, hsub₁, hi₁, hlen₁⟩ := ih (Nat.le_of_succ_le hm)
      let idx : Fin r := ⟨m, hm⟩
      obtain ⟨L₂, hL₂, hsub₂, hdot, hlen₂⟩ :=
        tape_dotProduct hL₁ (M idx) v (fun j => avail_mono hsub₁ (hM idx j)) (fun j => avail_mono hsub₁ (hv j))
      refine ⟨L₂, hL₂, fun x hx => hsub₂ x (hsub₁ x hx), fun i hi => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact avail_mono hsub₂ (hi₁ i hlt)
        · have : i = idx := Fin.ext heq
          subst this
          exact hdot
      · calc
          L₂.length ≤ L₁.length + 2 * c := hlen₂
          _ ≤ L.length + m * (2 * c) + 2 * c := by omega
          _ = L.length + (m + 1) * (2 * c) := by ring
  obtain ⟨L', hL', hsub, hres, hlen⟩ := hrows r le_rfl
  refine ⟨L', hL', hsub, fun i => hres i i.isLt, ?_⟩
  calc
    L'.length ≤ L.length + r * (2 * c) := hlen
    _ = L.length + 2 * r * c := by ring

private lemma tape_berkowitzStep {m : ℕ} {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial σ F))
    (hA : ∀ i j, Avail L (A i j))
    (hPrev : ∀ s : Fin (m + 1), Avail L (berkowitzVec (submatrixTail A) s)) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧
      (∀ t : Fin (m + 2), Avail L' (berkowitzVec A t)) ∧
      L'.length ≤ L.length + 10 * (m + 1) ^ 3 := by
  let M := submatrixTail A
  let R₀ := topRowTail A
  let C₀ := leftColTail A
  have hM : ∀ i j, Avail L (M i j) := fun i j => hA i.succ j.succ
  have hR₀ : ∀ j, Avail L (R₀ j) := fun j => hA 0 j.succ
  have hC₀ : ∀ i, Avail L (C₀ i) := fun i => hA i.succ 0
  -- Step 1: Compute `M ^ k *ᵥ C₀` for all `k ≤ m`
  have hpows : ∀ k : ℕ, ∃ L₁, ValidTape L₁ ∧ (∀ x ∈ L, x ∈ L₁) ∧
      (∀ d ≤ k, ∀ i : Fin m, Avail L₁ ((M ^ d *ᵥ C₀) i)) ∧ L₁.length ≤ L.length + k * (2 * m * m) := by
    intro k
    induction k with
    | zero =>
      refine ⟨L, hL, fun _ hx => hx, fun d hd i => ?_, by simp⟩
      have hd0 : d = 0 := Nat.le_zero.mp hd
      subst hd0
      simpa using hC₀ i
    | succ k ih =>
      obtain ⟨L₁, hL₁, hsub₁, hd₁, hlen₁⟩ := ih
      obtain ⟨L₂, hL₂, hsub₂, hmv, hlen₂⟩ :=
        tape_mulVec hL₁ M (M ^ k *ᵥ C₀) (fun i j => avail_mono hsub₁ (hM i j)) (hd₁ k le_rfl)
      refine ⟨L₂, hL₂, fun x hx => hsub₂ x (hsub₁ x hx), fun d hd i => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hd) with hlt | heq
        · exact avail_mono hsub₂ (hd₁ d (Nat.lt_succ_iff.mp hlt) i)
        · rw [heq, pow_succ', ← Matrix.mulVec_mulVec]
          exact hmv i
      · calc
          L₂.length ≤ L₁.length + 2 * m * m := hlen₂
          _ ≤ L.length + k * (2 * m * m) + 2 * m * m := by omega
          _ = L.length + (k + 1) * (2 * m * m) := by ring
  obtain ⟨L₁, hL₁, hsub₁, hpows_avail, hlen₁⟩ := hpows m
  -- Step 2: Compute `-(R₀ ⬝ᵥ (M ^ d *ᵥ C₀))` for `d < m` and `-A 0 0`
  obtain ⟨L₂, hL₂, hsub₂, hnegA00, hlen₂⟩ :=
    tape_binop hL₁ (avail_C L₁ 0) (avail_mono hsub₁ (hA 0 0)) (g := -A 0 0)
      (Or.inr (Or.inl (by simp)))
  have hdots : ∀ k ≤ m, ∃ L₃, ValidTape L₃ ∧ (∀ x ∈ L₂, x ∈ L₃) ∧
      (∀ d < k, Avail L₃ (-(R₀ ⬝ᵥ (M ^ d *ᵥ C₀)))) ∧ L₃.length ≤ L₂.length + k * (2 * m + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨L₂, hL₂, fun _ hx => hx, fun d hd => False.elim (Nat.not_lt_zero _ hd), by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨L₃, hL₃, hsub₃, hd₃, hlen₃⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨L₄, hL₄, hsub₄, hdot, hlen₄⟩ :=
        tape_dotProduct hL₃ R₀ (M ^ k *ᵥ C₀)
          (fun j => avail_mono hsub₃ (avail_mono hsub₂ (avail_mono hsub₁ (hR₀ j))))
          (fun i => avail_mono hsub₃ (avail_mono hsub₂ (hpows_avail k (Nat.le_of_succ_le hk) i)))
      obtain ⟨L₅, hL₅, hsub₅, hneg, hlen₅⟩ :=
        tape_binop hL₄ (avail_C L₄ 0) hdot (g := -(R₀ ⬝ᵥ (M ^ k *ᵥ C₀)))
          (Or.inr (Or.inl (by simp)))
      refine ⟨L₅, hL₅, fun x hx => hsub₅ x (hsub₄ x (hsub₃ x hx)), fun d hd => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
        · exact avail_mono hsub₅ (avail_mono hsub₄ (hd₃ d hlt))
        · subst heq
          exact hneg
      · calc
          L₅.length ≤ L₄.length + 1 := hlen₅
          _ ≤ L₃.length + 2 * m + 1 := by omega
          _ ≤ L₂.length + k * (2 * m + 1) + (2 * m + 1) := by omega
          _ = L₂.length + (k + 1) * (2 * m + 1) := by ring
  obtain ⟨L₃, hL₃, hsub₃, hdots_avail, hlen₃⟩ := hdots m le_rfl
  have hsub13 : ∀ x ∈ L, x ∈ L₃ := fun x hx => hsub₃ x (hsub₂ x (hsub₁ x hx))
  have hToep : ∀ t s, Avail L₃ (berkowitzToeplitz A t s) := by
    intro t s
    simp only [berkowitzToeplitz, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · simpa using avail_C L₃ 1
    · exact avail_mono hsub₃ hnegA00
    · have hlt : s.val - t.val - 1 < m := by omega
      exact hdots_avail (s.val - t.val - 1) hlt
    · simpa using avail_C L₃ 0
  -- Step 3: Multiply `berkowitzToeplitz A *ᵥ berkowitzVec M`
  obtain ⟨L₄, hL₄, hsub₄, hvec, hlen₄⟩ :=
    tape_mulVec hL₃ (berkowitzToeplitz A) (berkowitzVec M)
      hToep (fun s => avail_mono hsub13 (hPrev s))
  refine ⟨L₄, hL₄, fun x hx => hsub₄ x (hsub13 x hx), fun t => ?_, ?_⟩
  · rw [berkowitz_recurrence A]
    exact hvec t
  · have hbound :
        m * (2 * m * m) + 1 + m * (2 * m + 1) + 2 * (m + 2) * (m + 1) ≤ 10 * (m + 1) ^ 3 := by
      have hm1 : 2 * m * m ≤ 2 * (m + 1) ^ 2 := by nlinarith
      nlinarith
    omega

private lemma tape_berkowitzVec {n : ℕ} {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ F)) (hA : ∀ i j, Avail L (A i j)) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧
      (∀ t : Fin (n + 1), Avail L' (berkowitzVec A t)) ∧
      L'.length ≤ L.length + 10 * n * (n + 1) ^ 3 := by
  induction n generalizing L with
  | zero =>
    refine ⟨L, hL, fun _ hx => hx, fun t => ?_, by simp⟩
    have ht0 : t = 0 := Fin.eq_zero t
    subst ht0
    have h1 : berkowitzVec A 0 = MvPolynomial.C 1 := by
      simp [berkowitzVec, Matrix.charpoly, Matrix.det_isEmpty]
    rw [h1]
    exact avail_C L 1
  | succ m ih =>
    obtain ⟨L₁, hL₁, hsub₁, hPrev, hlen₁⟩ :=
      ih hL (submatrixTail A) (fun i j => hA i.succ j.succ)
    obtain ⟨L₂, hL₂, hsub₂, hCur, hlen₂⟩ :=
      tape_berkowitzStep hL₁ A (fun i j => avail_mono hsub₁ (hA i j)) hPrev
    refine ⟨L₂, hL₂, fun x hx => hsub₂ x (hsub₁ x hx), hCur, ?_⟩
    have hpow : (m + 1) ^ 3 ≤ (m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    calc
      L₂.length ≤ L₁.length + 10 * (m + 1) ^ 3 := hlen₂
      _ ≤ L.length + 10 * m * (m + 1) ^ 3 + 10 * (m + 1) ^ 3 := by omega
      _ = L.length + 10 * (m + 1) * (m + 1) ^ 3 := by ring
      _ ≤ L.length + 10 * (m + 1) * (m + 2) ^ 3 := by nlinarith

/-- Given any `ValidTape L` making all entries of `A` available, compute `A.det` using at most
`10 * (n + 1) ^ 4 + 1` additional gates. -/
lemma det_circuit_of_avail {n : ℕ} {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial σ F)) (hA : ∀ i j, Avail L (A i j)) :
    ∃ s ≤ L.length + 10 * (n + 1) ^ 4 + 1, ∃ c : OAI.Circuit F σ s, c.polynomial = A.det := by
  obtain ⟨L₁, hL₁, _, hvec, hlen₁⟩ := tape_berkowitzVec hL A hA
  obtain ⟨L₂, hL₂, _, hdet, hlen₂⟩ :=
    tape_binop hL₁ (avail_C L₁ ((-1 : F) ^ n)) (hvec 0) (Or.inr (Or.inr rfl))
  have hdet_eq : MvPolynomial.C ((-1 : F) ^ n) * berkowitzVec A 0 = A.det := by
    rw [det_eq_sign_berkowitzVec_zero A]
    simp [map_pow]
  rw [hdet_eq] at hdet
  obtain ⟨c, hc⟩ := exists_circuit_of_validTape hL₂ hdet
  refine ⟨L₂.length, ?_, c, hc⟩
  have h4 : n * (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by
    calc
      n * (n + 1) ^ 3 ≤ (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_right _ (Nat.le_succ n)
      _ = (n + 1) ^ 4 := by ring
  nlinarith

end TapeBuilder

/-! ## `detFamily ∈ VP` and Superpolynomial Determinantal Complexity -/

section MainTheorems

open OAI

lemma det_circuit_size_le (F : Type*) [Field F] (n : ℕ) :
    circuitSize ((detFamily F).polynomials n) ≤ 10 * (n + 1) ^ 4 + 1 := by
  obtain ⟨s, hs, c, hc⟩ :=
    det_circuit_of_avail (F := F) (σ := Fin n × Fin n) ValidTape.nil (detMatrix F n)
      (fun i j => avail_X [] (i, j))
  have hc' : c.polynomial = (detFamily F).polynomials n := hc
  rw [← hc']
  exact (circuitSize_le_of_circuit c).trans (by simpa using hs)

/-- **`detFamily F ∈ VP` over every field `F`** (including characteristic `2`),
via Berkowitz's `O(n^4)`-size division-free determinant circuit. -/
theorem detFamily_in_VP (F : Type*) [Field F] :
    IsVP (detFamily F).polynomials := by
  refine ⟨detFamily_pFamily F, fun n => 10 * (n + 1) ^ 4 + 1, ?_, fun n => ?_⟩
  · refine ⟨161, 4, 1, fun n hn => ?_⟩
    have hn1 : n + 1 ≤ 2 * n := by omega
    calc
      10 * (n + 1) ^ 4 + 1 ≤ 10 * (2 * n) ^ 4 + n ^ 4 := by
        have hp1 : (n + 1) ^ 4 ≤ (2 * n) ^ 4 := Nat.pow_le_pow_left hn1 4
        have hp2 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
        nlinarith
      _ = 161 * n ^ 4 := by ring
  · obtain ⟨s, hs, c, hc⟩ :=
      det_circuit_of_avail (F := F) (σ := Fin n × Fin n) ValidTape.nil (detMatrix F n)
        (fun i j => avail_X [] (i, j))
    change Computes (10 * (n + 1) ^ 4 + 1) (detMatrix F n).det
    rw [← hc]
    exact computes_mono (by simpa using hs) (computes_of_circuit c)

private lemma linear_poly_decomp {F σ : Type*} [Field F] [Fintype σ]
    (p : MvPolynomial σ F) (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (p.coeff 0) +
      ∑ v : σ, MvPolynomial.C (p.coeff (Finsupp.single v 1)) * MvPolynomial.X v := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [show (MvPolynomial.C (p.coeff 0) +
      ∑ v : σ, MvPolynomial.C (p.coeff (Finsupp.single v 1)) * MvPolynomial.X v).coeff d =
      (MvPolynomial.C (p.coeff 0)).coeff d +
        (∑ v : σ, MvPolynomial.C (p.coeff (Finsupp.single v 1)) * MvPolynomial.X v).coeff d from
    Finsupp.ext_iff.mp (AddMonoidAlgebra.coeff_add _ _) d]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hd0 : d = 0
  · subst hd0
    have hne : ∀ v : σ, (Finsupp.single v 1 : σ →₀ ℕ) ≠ 0 := fun v h => by
      have := congrArg (fun f : σ →₀ ℕ => f v) h
      simp at this
    simp [hne]
  · have hsupp_ne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
    by_cases hsum1 : ∑ i ∈ d.support, d i = 1
    · obtain ⟨v, hv⟩ := hsupp_ne
      have hv_pos : 0 < d v := (Finsupp.mem_support_iff.mp hv).bot_lt
      have hv_le : d v ≤ ∑ i ∈ d.support, d i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
      have hdv1 : d v = 1 := by omega
      have hother : ∀ w : σ, w ≠ v → d w = 0 := by
        intro w hw
        by_contra hdw
        have hw_mem : w ∈ d.support := Finsupp.mem_support_iff.mpr hdw
        have hdw_pos : 1 ≤ d w := Nat.pos_of_ne_zero hdw
        have hsum_ge : d v + d w ≤ ∑ i ∈ d.support, d i :=
          Finset.add_le_sum (fun _ _ => Nat.zero_le _) hv hw_mem hw.symm
        omega
      have hd_eq : d = Finsupp.single v 1 := by
        ext w
        by_cases hw : w = v
        · subst hw; simp [hdv1]
        · simp [hw, hother w hw]
      subst hd_eq
      have hne0 : (0 : σ →₀ ℕ) ≠ Finsupp.single v 1 := fun h => hd0 h.symm
      simp only [hne0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne
        have hneq : (Finsupp.single w 1 : σ →₀ ℕ) ≠ Finsupp.single v 1 := by
          intro h
          have := congrArg (fun f : σ →₀ ℕ => f w) h
          simp [hne.symm] at this
        simp [hneq]
      · intro hv_mem; exact False.elim (hv_mem (Finset.mem_univ v))
    · have hsum_ne0 : ∑ i ∈ d.support, d i ≠ 0 := by
        obtain ⟨v, hv⟩ := hsupp_ne
        have hv_pos : 0 < d v := (Finsupp.mem_support_iff.mp hv).bot_lt
        have hv_le : d v ≤ ∑ i ∈ d.support, d i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
        omega
      have hgt : p.totalDegree < ∑ i ∈ d.support, d i := by omega
      rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt]
      have hne0 : (0 : σ →₀ ℕ) ≠ d := fun h => hd0 h.symm
      have hne_single : ∀ v : σ, (Finsupp.single v 1 : σ →₀ ℕ) ≠ d := by
        intro v h
        have : ∑ i ∈ d.support, d i = 1 := by
          rw [← h]
          simp
        exact hsum1 this
      simp only [hne0, ↓reduceIte, zero_add]
      symm
      exact Finset.sum_eq_zero fun v _ => by simp [hne_single v]

private lemma tape_affine_poly {F σ : Type*} [Field F] [Fintype σ]
    {L : List (MvPolynomial σ F)} (hL : ValidTape L)
    (p : MvPolynomial σ F) (hp : p.totalDegree ≤ 1) :
    ∃ L', ValidTape L' ∧ (∀ x ∈ L, x ∈ L') ∧ Avail L' p ∧ L'.length ≤ L.length + 2 * Fintype.card σ + 1 := by
  let u : σ → MvPolynomial σ F := fun v => MvPolynomial.C (p.coeff (Finsupp.single v 1))
  let x : σ → MvPolynomial σ F := fun v => MvPolynomial.X v
  have hdot : ∃ L₁, ValidTape L₁ ∧ (∀ y ∈ L, y ∈ L₁) ∧
      Avail L₁ (∑ v : σ, u v * x v) ∧ L₁.length ≤ L.length + 2 * Fintype.card σ := by
    let e := Fintype.equivFin σ
    have hsum_eq : (∑ v : σ, u v * x v) = (fun i => u (e.symm i)) ⬝ᵥ (fun i => x (e.symm i)) := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp e.symm]
    obtain ⟨L₁, hL₁, hsub₁, hres, hlen₁⟩ :=
      tape_dotProduct hL (fun i => u (e.symm i)) (fun i => x (e.symm i))
        (fun i => avail_C L _) (fun i => avail_X L _)
    rw [← hsum_eq] at hres
    exact ⟨L₁, hL₁, hsub₁, hres, hlen₁⟩
  obtain ⟨L₁, hL₁, hsub₁, hsum, hlen₁⟩ := hdot
  obtain ⟨L₂, hL₂, hsub₂, hres, hlen₂⟩ :=
    tape_binop hL₁ (avail_C L₁ (p.coeff 0)) hsum (Or.inl rfl)
  rw [← linear_poly_decomp p hp] at hres
  exact ⟨L₂, hL₂, fun y hy => hsub₂ y (hsub₁ y hy), hres, by omega⟩

private lemma tape_affine_matrix {F σ : Type*} [Field F] [Fintype σ] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    ∃ L, ValidTape L ∧ (∀ i j, Avail L (M i j)) ∧
      L.length ≤ m * m * (2 * Fintype.card σ + 1) := by
  have hentries : ∀ (k : ℕ) (hk : k ≤ m * m),
      ∃ L, ValidTape L ∧ (∀ q : Fin (m * m), q.val < k →
          Avail L (M ⟨q.val / m, Nat.div_lt_of_lt_mul q.isLt⟩ ⟨q.val % m, Nat.mod_lt _ (by
            by_contra h0
            have hm0 : m = 0 := by omega
            subst hm0
            exact Nat.not_lt_zero _ q.isLt)⟩)) ∧
        L.length ≤ k * (2 * Fintype.card σ + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], ValidTape.nil, fun q hq => False.elim (Nat.not_lt_zero _ hq), by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨L₁, hL₁, hq₁, hlen₁⟩ := ih (Nat.le_of_succ_le hk)
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      let i : Fin m := ⟨k / m, Nat.div_lt_of_lt_mul hk⟩
      let j : Fin m := ⟨k % m, Nat.mod_lt _ hm_pos⟩
      obtain ⟨L₂, hL₂, hsub₂, hMij, hlen₂⟩ := tape_affine_poly hL₁ (M i j) (hM i j)
      refine ⟨L₂, hL₂, fun q hq => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
        · exact avail_mono hsub₂ (hq₁ q hlt)
        · have hi_eq : (⟨q.val / m, Nat.div_lt_of_lt_mul q.isLt⟩ : Fin m) = i := by
            ext; simp [i, heq]
          have hj_eq : (⟨q.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j := by
            ext; simp [j, heq]
          simpa [hi_eq, hj_eq] using hMij
      · calc
          L₂.length ≤ L₁.length + 2 * Fintype.card σ + 1 := hlen₂
          _ ≤ k * (2 * Fintype.card σ + 1) + (2 * Fintype.card σ + 1) := by omega
          _ = (k + 1) * (2 * Fintype.card σ + 1) := by ring
  obtain ⟨L, hL, hq, hlen⟩ := hentries (m * m) le_rfl
  refine ⟨L, hL, fun i j => ?_, hlen⟩
  have hidx : i.val * m + j.val < m * m := by
    calc
      i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m i.isLt
  have hq' := hq ⟨i.val * m + j.val, hidx⟩ hidx
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hi_eq : (⟨(i.val * m + j.val) / m, Nat.div_lt_of_lt_mul hidx⟩ : Fin m) = i := by
    ext
    simp [Nat.add_div_of_dvd_right (dvd_mul_left m i.val), Nat.div_eq_of_lt j.isLt,
      Nat.mul_div_cancel _ hm_pos]
  have hj_eq : (⟨(i.val * m + j.val) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j :=
    Fin.ext (by change (i.val * m + j.val) % m = j.val; rw [mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
  rw [hi_eq, hj_eq] at hq'
  exact hq'

/-- **Berkowitz Affine Determinant Complexity Bound**:
The determinant of an `m × m` matrix of affine-linear polynomials in `F[σ]` has arithmetic
circuit size at most `m^2 * (2 * |σ| + 1) + 10 * (m + 1)^4 + 1` over EVERY field `F`. -/
theorem det_of_affine_circuitSize_le {F σ : Type*} [Field F] [Fintype σ] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ F))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    circuitSize M.det ≤ m * m * (2 * Fintype.card σ + 1) + 10 * (m + 1) ^ 4 + 1 := by
  obtain ⟨L, hL, hLav, hlen⟩ := tape_affine_matrix M hM
  obtain ⟨s, hs, c, hc⟩ := det_circuit_of_avail hL M hLav
  rw [← hc]
  exact (circuitSize_le_of_circuit c).trans (by omega)

/-- A polynomial family `permanentPolynomial F n` has polynomially bounded determinantal
complexity over `F` if it can be written as `M.det` for an `m(n) × m(n)` matrix `M` of
affine-linear polynomials with `m(n) ≤ C * (n + 1)^d`. -/
def HasPolyDetComplexity (F : Type*) [Field F] : Prop :=
  ∃ (m : ℕ → ℕ), (∃ C d : ℕ, ∀ n, m n ≤ C * (n + 1) ^ d) ∧
    ∀ n, ∃ M : Matrix (Fin (m n)) (Fin (m n)) (MvPolynomial (Fin n × Fin n) F),
      (∀ i j, (M i j).totalDegree ≤ 1) ∧ M.det = permanentPolynomial F n

/-- **Valiant's Permanent vs. Determinant Conjecture over every field `F` of `char(F) ≠ 2`**:
Assuming OpenAI's permanent lower bound (`PermanentNotInVP F`, proved in
`OAI.Computability.VPVNP.corollary12` for every field with `char(F) ≠ 2`), the permanent
cannot be computed by polynomially sized determinants (`¬ HasPolyDetComplexity F`). -/
theorem permanent_determinantal_complexity_superpolynomial (F : Type*) [Field F]
    (hPerm : PermanentNotInVP F) : ¬ HasPolyDetComplexity F := by
  rintro ⟨m, ⟨C₀, d, hm⟩, hdet⟩
  let E : ℕ := 4 * d + 2
  obtain ⟨N₀, hN₀⟩ := hPerm (E + 1)
  let A : ℕ := C₀ * 2 ^ d + 1
  let K : ℕ := A * A * 3 + 10 * (A + 1) ^ 4 + 1
  let n : ℕ := max N₀ (max K 2)
  have hn_N₀ : N₀ ≤ n := le_max_left _ _
  have hn_K : K ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn_2 : 2 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_1 : 1 ≤ n := by omega
  obtain ⟨M, hM_deg, hM_det⟩ := hdet n
  have hcirc : circuitSize (permanentPolynomial F n) ≤
      m n * m n * (2 * (n * n) + 1) + 10 * (m n + 1) ^ 4 + 1 := by
    rw [← hM_det]
    simpa [Fintype.card_prod, Fintype.card_fin] using det_of_affine_circuitSize_le M hM_deg
  have hm_n : m n ≤ A * n ^ d := by
    have hn1 : n + 1 ≤ 2 * n := by omega
    calc
      m n ≤ C₀ * (n + 1) ^ d := hm n
      _ ≤ C₀ * (2 * n) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 d)
      _ = (C₀ * 2 ^ d) * n ^ d := by rw [Nat.mul_pow]; ring
      _ ≤ A * n ^ d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h1n : 1 ≤ n ^ d := Nat.one_le_pow d n hn_1
  have hm_succ : m n + 1 ≤ (A + 1) * n ^ d := by
    calc
      m n + 1 ≤ A * n ^ d + n ^ d := Nat.add_le_add hm_n h1n
      _ = (A + 1) * n ^ d := by ring
  have hterm1 : m n * m n * (2 * (n * n) + 1) ≤ A * A * 3 * n ^ E := by
    have h2n : 2 * (n * n) + 1 ≤ 3 * n ^ 2 := by
      have hn2 : 1 ≤ n * n := Nat.mul_pos hn_1 hn_1
      nlinarith
    have hprod : m n * m n ≤ (A * A) * n ^ (2 * d) := by
      calc
        m n * m n ≤ (A * n ^ d) * (A * n ^ d) := Nat.mul_le_mul hm_n hm_n
        _ = (A * A) * n ^ (2 * d) := by rw [← pow_two, mul_pow, ← Nat.pow_mul]; ring
    calc
      m n * m n * (2 * (n * n) + 1) ≤ ((A * A) * n ^ (2 * d)) * (3 * n ^ 2) :=
        Nat.mul_le_mul hprod h2n
      _ = A * A * 3 * (n ^ (2 * d) * n ^ 2) := by ring
      _ = A * A * 3 * n ^ (2 * d + 2) := by rw [← pow_add]
      _ ≤ A * A * 3 * n ^ E := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn_1 ?_)
        omega
  have hterm2 : 10 * (m n + 1) ^ 4 + 1 ≤ (10 * (A + 1) ^ 4 + 1) * n ^ E := by
    have hp4 : (m n + 1) ^ 4 ≤ (A + 1) ^ 4 * n ^ (4 * d) := by
      calc
        (m n + 1) ^ 4 ≤ ((A + 1) * n ^ d) ^ 4 := Nat.pow_le_pow_left hm_succ 4
        _ = (A + 1) ^ 4 * n ^ (4 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
    have hp4E : n ^ (4 * d) ≤ n ^ E := Nat.pow_le_pow_right hn_1 (by omega)
    have h1E : 1 ≤ n ^ E := Nat.one_le_pow E n hn_1
    calc
      10 * (m n + 1) ^ 4 + 1 ≤ 10 * ((A + 1) ^ 4 * n ^ E) + n ^ E := by
        have : (m n + 1) ^ 4 ≤ (A + 1) ^ 4 * n ^ E := le_trans hp4 (Nat.mul_le_mul_left _ hp4E)
        nlinarith
      _ = (10 * (A + 1) ^ 4 + 1) * n ^ E := by ring
  have hupper : circuitSize (permanentPolynomial F n) ≤ n ^ (E + 1) := by
    have hpow1 : K * n ^ E ≤ n * n ^ E := Nat.mul_le_mul_right _ hn_K
    have hpow2 : n * n ^ E = n ^ (E + 1) := by rw [← pow_succ']
    calc
      circuitSize (permanentPolynomial F n)
          ≤ m n * m n * (2 * (n * n) + 1) + (10 * (m n + 1) ^ 4 + 1) := by omega
      _ ≤ A * A * 3 * n ^ E + (10 * (A + 1) ^ 4 + 1) * n ^ E := Nat.add_le_add hterm1 hterm2
      _ = K * n ^ E := by simp [K]; ring
      _ ≤ n ^ (E + 1) := by rw [← hpow2]; exact hpow1
  have hlower := hN₀ n hn_N₀
  omega

end MainTheorems

end TensorConsequences.PermVsDet
