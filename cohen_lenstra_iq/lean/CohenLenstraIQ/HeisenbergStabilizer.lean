import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The Heisenberg / Hesse-54 Stabilizer of the Full Hesse Pencil

Over any commutative ring `R` equipped with a cube root of unity relation
`hω : ω ^ 2 + ω + 1 = 0`, we construct the explicit `3 × 3` matrices

* `S_mat` (cyclic coordinate shift),
* `T_mat ω` (diagonal phase twist `diag(1, ω, ω²)`),
* `Z_mat ω` (central scalar `diag(ω, ω, ω)`),
* `J_mat` (involution `!![-1, 0, 0; 0, 0, -1; 0, -1, 0]`),

and prove:
1. `ω_cube`: `ω ^ 3 = 1`.
2. `det_S_mat`, `det_T_mat`, `det_Z_mat`, `det_J_mat`: all four lie in `SL₃(R)`,
   and `J_mat_sq : J_mat ^ 2 = 1`.
3. `hessePencil lam v = v₀³ + v₁³ + v₂³ + lam * v₀ * v₁ * v₂` generalizes
   `fermatCubic` (`hessePencil_zero`). `S_mat`, `T_mat ω`, `Z_mat ω` strictly preserve
   `hessePencil lam` for every `lam : R`, and `J_mat` negates it
   (`hessePencil_J_neg`), hence all four stabilize the entire Hesse pencil curve family
   `hessePencil lam v = 0` (`hessePencil_J_zero_iff`, `hessePencil_hesse54_zero_iff`).
4. Exact Heisenberg group presentation (`S_mat_cube`, `T_mat_cube`, `Z_mat_cube`,
   `Z_mat_central`, `heisenberg_commutator : S_mat * T_mat ω = Z_mat ω * (T_mat ω * S_mat)`),
   exact multiplication cocycle / subgroup closure
   (`heisElem_mul : heisElem ω a₁ b₁ c₁ * heisElem ω a₂ b₂ c₂ = heisElem ω (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ - b₁ * a₂)`),
   exhibiting the central extension `1 → μ₃ → H₃ → C₃² → 1`.
5. Over any integral domain `R` with `ω ≠ 1`:
   - `heisenberg_nonabelian : S_mat * T_mat ω ≠ T_mat ω * S_mat`,
   - `heisenberg_center_eq_Z`: `heisElem ω a b c` commutes with both `S_mat` and
     `T_mat ω` iff `a = 0 ∧ b = 0`,
   - `heisElem_injective`, `heisElem_range_ncard`, `card_heisElem_image` (order 27),
   - `hesse_54_injective` (order 54 for `H₃ ⋊ C₂`; note that disjointness of even/odd
     permutation supports does not even require `2 ≠ 0`).
6. `sl3_scalar_center_trivial`, `sl3_center_eq_scalar`, and `sl3_center_trivial_of_no_mu3`:
   any matrix in `M₃(R)` commuting with all elementary transvections is scalar, and when
   `∀ u : R, u ^ 3 = 1 → u = 1`, the center of `SL₃(R)` is trivial.
-/

namespace CohenLenstraIQ.HeisenbergStabilizer

open Matrix

section CommRing

variable {R : Type*} [CommRing R]

/-- From the cyclotomic relation `ω² + ω + 1 = 0`, deduce `ω³ = 1`. -/
theorem ω_cube {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

/-- Cyclic coordinate shift matrix `S ∈ SL₃(R)`. -/
def S_mat : Matrix (Fin 3) (Fin 3) R :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- Diagonal phase matrix `T = diag(1, ω, ω²) ∈ SL₃(R)`. -/
def T_mat (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, ω, 0; 0, 0, ω ^ 2]

/-- Central scalar matrix `Z = diag(ω, ω, ω) ∈ SL₃(R)`. -/
def Z_mat (ω : R) : Matrix (Fin 3) (Fin 3) R :=
  !![ω, 0, 0; 0, ω, 0; 0, 0, ω]

/-- Involution `J ∈ SL₃(R)` extending `H₃` to the order-54 group `H₃ ⋊ C₂`. -/
def J_mat : Matrix (Fin 3) (Fin 3) R :=
  !![-1, 0, 0; 0, 0, -1; 0, -1, 0]

/-- `S_mat` has determinant `1`. -/
theorem det_S_mat : (S_mat : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  rw [S_mat, det_fin_three]
  norm_num

/-- `T_mat ω` has determinant `1`. -/
theorem det_T_mat {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : (T_mat ω).det = 1 := by
  rw [T_mat, det_fin_three]
  simp
  have h3 := ω_cube hω
  linear_combination h3

/-- `Z_mat ω` has determinant `1`. -/
theorem det_Z_mat {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : (Z_mat ω).det = 1 := by
  rw [Z_mat, det_fin_three]
  simp
  have h3 := ω_cube hω
  linear_combination h3

/-- `J_mat` has determinant `1`. -/
theorem det_J_mat : (J_mat : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  rw [J_mat, det_fin_three]
  norm_num

/-- `J_mat` is an involution (`J² = I`). -/
theorem J_mat_sq : (J_mat : Matrix (Fin 3) (Fin 3) R) ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, J_mat, Matrix.mul_apply, Fin.sum_univ_three]

/-- The equianharmonic Fermat ternary cubic `v₀³ + v₁³ + v₂³`. -/
def fermatCubic (v : Fin 3 → R) : R :=
  (v 0) ^ 3 + (v 1) ^ 3 + (v 2) ^ 3

/-- The full Hesse pencil `v₀³ + v₁³ + v₂³ + lam * v₀ * v₁ * v₂`. -/
def hessePencil (lam : R) (v : Fin 3 → R) : R :=
  (v 0) ^ 3 + (v 1) ^ 3 + (v 2) ^ 3 + lam * v 0 * v 1 * v 2

/-- Setting `lam = 0` in `hessePencil` recovers `fermatCubic`. -/
@[simp]
theorem hessePencil_zero (v : Fin 3 → R) : hessePencil 0 v = fermatCubic v := by
  simp [hessePencil, fermatCubic]

/-- `hessePencil lam` is invariant under `S_mat` for every `lam : R`. -/
theorem hessePencil_S_inv (lam : R) (v : Fin 3 → R) :
    hessePencil lam ((S_mat : Matrix (Fin 3) (Fin 3) R).mulVec v) = hessePencil lam v := by
  simp [hessePencil, S_mat, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- `hessePencil lam` is invariant under `T_mat ω` for every `lam : R`. -/
theorem hessePencil_T_inv {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (lam : R) (v : Fin 3 → R) :
    hessePencil lam ((T_mat ω).mulVec v) = hessePencil lam v := by
  have h3 := ω_cube hω
  simp [hessePencil, T_mat, mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination (v 1 ^ 3 + (ω ^ 3 + 1) * v 2 ^ 3 + lam * v 0 * v 1 * v 2) * h3

/-- `hessePencil lam` is invariant under `Z_mat ω` for every `lam : R`. -/
theorem hessePencil_Z_inv {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (lam : R) (v : Fin 3 → R) :
    hessePencil lam ((Z_mat ω).mulVec v) = hessePencil lam v := by
  have h3 := ω_cube hω
  simp [hessePencil, Z_mat, mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination (v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 + lam * v 0 * v 1 * v 2) * h3

/-- `J_mat` negates `hessePencil lam` for every `lam : R`.
(Because `J_mat ∈ SL₃(R)` sends `(v₀, v₁, v₂) ↦ (-v₀, -v₂, -v₁)`, it preserves
the vanishing locus `hessePencil lam v = 0` of every member of the Hesse pencil.) -/
theorem hessePencil_J_neg (lam : R) (v : Fin 3 → R) :
    hessePencil lam ((J_mat : Matrix (Fin 3) (Fin 3) R).mulVec v) = -hessePencil lam v := by
  simp [hessePencil, J_mat, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- `J_mat` preserves the zero locus `hessePencil lam v = 0` for every `lam : R`. -/
theorem hessePencil_J_zero_iff (lam : R) (v : Fin 3 → R) :
    hessePencil lam ((J_mat : Matrix (Fin 3) (Fin 3) R).mulVec v) = 0 ↔ hessePencil lam v = 0 := by
  rw [hessePencil_J_neg, neg_eq_zero]

/-- `fermatCubic` is invariant under `S_mat`. -/
theorem fermatCubic_S_inv (v : Fin 3 → R) :
    fermatCubic ((S_mat : Matrix (Fin 3) (Fin 3) R).mulVec v) = fermatCubic v := by
  simpa using hessePencil_S_inv 0 v

/-- `fermatCubic` is invariant under `T_mat ω`. -/
theorem fermatCubic_T_inv {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (v : Fin 3 → R) :
    fermatCubic ((T_mat ω).mulVec v) = fermatCubic v := by
  simpa using hessePencil_T_inv hω 0 v

/-- `fermatCubic` is invariant under `Z_mat ω`. -/
theorem fermatCubic_Z_inv {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (v : Fin 3 → R) :
    fermatCubic ((Z_mat ω).mulVec v) = fermatCubic v := by
  simpa using hessePencil_Z_inv hω 0 v

/-- `S_mat` has order dividing `3`. -/
theorem S_mat_cube : (S_mat : Matrix (Fin 3) (Fin 3) R) ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, S_mat, Matrix.mul_apply, Fin.sum_univ_three]

/-- `T_mat ω` has order dividing `3`. -/
theorem T_mat_cube {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : (T_mat ω) ^ 3 = 1 := by
  have h3 := ω_cube hω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, T_mat, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination h3
  · linear_combination (ω ^ 3 + 1) * h3

/-- `Z_mat ω` has order dividing `3`. -/
theorem Z_mat_cube {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : (Z_mat ω) ^ 3 = 1 := by
  have h3 := ω_cube hω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Z_mat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    linear_combination h3

/-- `Z_mat ω` lies in the center of `M₃(R)`. -/
theorem Z_mat_central (ω : R) (M : Matrix (Fin 3) (Fin 3) R) :
    Z_mat ω * M = M * Z_mat ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z_mat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- The Heisenberg commutator relation: `S T = Z (T S)`. -/
theorem heisenberg_commutator {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    S_mat * T_mat ω = Z_mat ω * (T_mat ω * S_mat) := by
  have h3 := ω_cube hω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S_mat, T_mat, Z_mat, Matrix.mul_apply, Fin.sum_univ_three]
  · ring
  · linear_combination -h3

/-- Normal-form parametrization of the Heisenberg group of order 27. -/
def heisElem (ω : R) (a b c : Fin 3) : Matrix (Fin 3) (Fin 3) R :=
  (Z_mat ω) ^ c.val * (S_mat : Matrix (Fin 3) (Fin 3) R) ^ a.val * (T_mat ω) ^ b.val

/-- Every element `heisElem ω a b c` has determinant `1`. -/
theorem det_heisElem {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b c : Fin 3) :
    (heisElem ω a b c).det = 1 := by
  simp [heisElem, det_mul, det_pow, det_Z_mat hω, det_S_mat, det_T_mat hω]

/-- Every element `heisElem ω a b c` strictly preserves `hessePencil lam`. -/
theorem hessePencil_heisElem_inv {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (lam : R) (a b c : Fin 3) (v : Fin 3 → R) :
    hessePencil lam ((heisElem ω a b c).mulVec v) = hessePencil lam v := by
  have pow_inv : ∀ (M : Matrix (Fin 3) (Fin 3) R),
      (∀ w, hessePencil lam (M.mulVec w) = hessePencil lam w) →
      ∀ n w, hessePencil lam ((M ^ n).mulVec w) = hessePencil lam w := by
    intro M hM n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih, hM]
  simp only [heisElem, ← Matrix.mulVec_mulVec]
  rw [pow_inv _ (hessePencil_Z_inv hω lam), pow_inv _ (hessePencil_S_inv lam),
    pow_inv _ (hessePencil_T_inv hω lam)]

/-- Every element of the order-54 group `heisElem ω a b c * J_mat ^ d.val` scales
`hessePencil lam` by `(-1)^d` for every `lam : R`. -/
theorem hessePencil_hesse54_scale {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (lam : R) (a b c : Fin 3) (d : Fin 2) (v : Fin 3 → R) :
    hessePencil lam ((heisElem ω a b c * J_mat ^ d.val).mulVec v) =
      (-1) ^ d.val * hessePencil lam v := by
  rw [← Matrix.mulVec_mulVec, hessePencil_heisElem_inv hω]
  fin_cases d
  · simp
  · simp [hessePencil_J_neg]

/-- Every element of the order-54 group preserves the zero locus `hessePencil lam v = 0`
for every `lam : R`. -/
theorem hessePencil_hesse54_zero_iff {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (lam : R) (a b c : Fin 3) (d : Fin 2) (v : Fin 3 → R) :
    hessePencil lam ((heisElem ω a b c * J_mat ^ d.val).mulVec v) = 0 ↔
      hessePencil lam v = 0 := by
  rw [hessePencil_hesse54_scale hω]
  fin_cases d <;> simp

/-- Every element `heisElem ω a b c` preserves `fermatCubic`. -/
theorem fermatCubic_heisElem_inv {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a b c : Fin 3) (v : Fin 3 → R) :
    fermatCubic ((heisElem ω a b c).mulVec v) = fermatCubic v := by
  simpa using hessePencil_heisElem_inv hω 0 a b c v

/-- Every element `heisElem ω a b c * J_mat ^ d.val` lies in `SL₃(R)`. -/
theorem det_hesse54 {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a b c : Fin 3) (d : Fin 2) :
    (heisElem ω a b c * (J_mat : Matrix (Fin 3) (Fin 3) R) ^ d.val).det = 1 := by
  simp [det_mul, det_pow, det_heisElem hω, det_J_mat]

/-- Exact Heisenberg multiplication cocycle (subgroup closure):
`(Z^{c₁} S^{a₁} T^{b₁}) (Z^{c₂} S^{a₂} T^{b₂}) = Z^{c₁ + c₂ - b₁ a₂} S^{a₁ + a₂} T^{b₁ + b₂}`. -/
theorem heisElem_mul {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3) :
    heisElem ω a₁ b₁ c₁ * heisElem ω a₂ b₂ c₂ =
      heisElem ω (a₁ + a₂) (b₁ + b₂) (c₁ + c₂ - b₁ * a₂) := by
  have hz_pow : ∀ m : ℕ, (Z_mat ω) ^ m = (Z_mat ω) ^ (m % 3) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m 3]
    rw [pow_add, pow_mul, Z_mat_cube hω, one_pow, one_mul]
  have hs_pow : ∀ m : ℕ, (S_mat : Matrix (Fin 3) (Fin 3) R) ^ m = S_mat ^ (m % 3) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m 3]
    rw [pow_add, pow_mul, S_mat_cube, one_pow, one_mul]
  have ht_pow : ∀ m : ℕ, (T_mat ω) ^ m = (T_mat ω) ^ (m % 3) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m 3]
    rw [pow_add, pow_mul, T_mat_cube hω, one_pow, one_mul]
  have hcommZ : ∀ (k : ℕ) (M : Matrix (Fin 3) (Fin 3) R),
      M * (Z_mat ω) ^ k = (Z_mat ω) ^ k * M := by
    intro k M
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [pow_succ, ← mul_assoc, ihk, mul_assoc, ← Z_mat_central ω, ← mul_assoc]
  have hTS : T_mat ω * S_mat = (Z_mat ω) ^ 2 * (S_mat * T_mat ω) := by
    have hc := heisenberg_commutator hω
    calc T_mat ω * S_mat
        = (Z_mat ω) ^ 3 * (T_mat ω * S_mat) := by rw [Z_mat_cube hω, one_mul]
      _ = (Z_mat ω) ^ 2 * (Z_mat ω * (T_mat ω * S_mat)) := by
            rw [pow_succ, mul_assoc]
      _ = (Z_mat ω) ^ 2 * (S_mat * T_mat ω) := by rw [← hc]
  have hT_pow_S : ∀ (b : ℕ),
      (T_mat ω) ^ b * (S_mat : Matrix (Fin 3) (Fin 3) R) =
        (Z_mat ω) ^ (2 * b) * (S_mat * (T_mat ω) ^ b) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      calc (T_mat ω) ^ (b + 1) * S_mat
          = (T_mat ω) ^ b * (T_mat ω * S_mat) := by rw [pow_succ, mul_assoc]
        _ = (T_mat ω) ^ b * ((Z_mat ω) ^ 2 * (S_mat * T_mat ω)) := by rw [hTS]
        _ = ((T_mat ω) ^ b * (Z_mat ω) ^ 2) * (S_mat * T_mat ω) := by rw [← mul_assoc]
        _ = ((Z_mat ω) ^ 2 * (T_mat ω) ^ b) * (S_mat * T_mat ω) := by rw [hcommZ 2]
        _ = (Z_mat ω) ^ 2 * (((T_mat ω) ^ b * S_mat) * T_mat ω) := by simp only [mul_assoc]
        _ = (Z_mat ω) ^ 2 * (((Z_mat ω) ^ (2 * b) * (S_mat * (T_mat ω) ^ b)) * T_mat ω) := by
              rw [ih]
        _ = ((Z_mat ω) ^ 2 * (Z_mat ω) ^ (2 * b)) * (S_mat * ((T_mat ω) ^ b * T_mat ω)) := by
              simp only [mul_assoc]
        _ = (Z_mat ω) ^ (2 * (b + 1)) * (S_mat * (T_mat ω) ^ (b + 1)) := by
              rw [← pow_add, ← pow_succ, show 2 + 2 * b = 2 * (b + 1) by omega]
  have hTS_pow : ∀ (b a : ℕ),
      (T_mat ω) ^ b * (S_mat : Matrix (Fin 3) (Fin 3) R) ^ a =
        (Z_mat ω) ^ (2 * b * a) * ((S_mat : Matrix (Fin 3) (Fin 3) R) ^ a * (T_mat ω) ^ b) := by
    intro b a
    induction a with
    | zero => simp
    | succ a ih =>
      calc (T_mat ω) ^ b * S_mat ^ (a + 1)
          = ((T_mat ω) ^ b * S_mat ^ a) * S_mat := by rw [pow_succ, mul_assoc]
        _ = (Z_mat ω) ^ (2 * b * a) * (S_mat ^ a * ((T_mat ω) ^ b * S_mat)) := by
              rw [ih]; simp only [mul_assoc]
        _ = (Z_mat ω) ^ (2 * b * a) * (S_mat ^ a * ((Z_mat ω) ^ (2 * b) * (S_mat * (T_mat ω) ^ b))) := by
              rw [hT_pow_S]
        _ = (Z_mat ω) ^ (2 * b * a) * ((S_mat ^ a * (Z_mat ω) ^ (2 * b)) * (S_mat * (T_mat ω) ^ b)) := by
              simp only [mul_assoc]
        _ = (Z_mat ω) ^ (2 * b * a) * (((Z_mat ω) ^ (2 * b) * S_mat ^ a) * (S_mat * (T_mat ω) ^ b)) := by
              rw [hcommZ (2 * b)]
        _ = ((Z_mat ω) ^ (2 * b * a) * (Z_mat ω) ^ (2 * b)) * ((S_mat ^ a * S_mat) * (T_mat ω) ^ b) := by
              simp only [mul_assoc]
        _ = (Z_mat ω) ^ (2 * b * (a + 1)) * (S_mat ^ (a + 1) * (T_mat ω) ^ b) := by
              rw [← pow_add, ← pow_succ, show 2 * b * a + 2 * b = 2 * b * (a + 1) by ring]
  have hmod_c : (c₁.val + c₂.val + 2 * b₁.val * a₂.val) % 3 = (c₁ + c₂ - b₁ * a₂).val := by
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases b₁ <;> fin_cases a₂ <;> decide
  unfold heisElem
  calc (Z_mat ω) ^ c₁.val * S_mat ^ a₁.val * (T_mat ω) ^ b₁.val *
        ((Z_mat ω) ^ c₂.val * S_mat ^ a₂.val * (T_mat ω) ^ b₂.val)
      = (Z_mat ω) ^ c₁.val * (S_mat ^ a₁.val * ((T_mat ω) ^ b₁.val * (Z_mat ω) ^ c₂.val)) *
          (S_mat ^ a₂.val * (T_mat ω) ^ b₂.val) := by simp only [mul_assoc]
    _ = (Z_mat ω) ^ c₁.val * ((S_mat ^ a₁.val * (Z_mat ω) ^ c₂.val) * (T_mat ω) ^ b₁.val) *
          (S_mat ^ a₂.val * (T_mat ω) ^ b₂.val) := by rw [hcommZ c₂.val ((T_mat ω) ^ b₁.val)]; simp only [mul_assoc]
    _ = (Z_mat ω) ^ c₁.val * (((Z_mat ω) ^ c₂.val * S_mat ^ a₁.val) * (T_mat ω) ^ b₁.val) *
          (S_mat ^ a₂.val * (T_mat ω) ^ b₂.val) := by rw [hcommZ c₂.val (S_mat ^ a₁.val)]
    _ = (Z_mat ω) ^ (c₁.val + c₂.val) * S_mat ^ a₁.val *
          ((T_mat ω) ^ b₁.val * S_mat ^ a₂.val) * (T_mat ω) ^ b₂.val := by
          rw [pow_add]; simp only [mul_assoc]
    _ = (Z_mat ω) ^ (c₁.val + c₂.val) * S_mat ^ a₁.val *
          ((Z_mat ω) ^ (2 * b₁.val * a₂.val) * (S_mat ^ a₂.val * (T_mat ω) ^ b₁.val)) *
          (T_mat ω) ^ b₂.val := by rw [hTS_pow]
    _ = (Z_mat ω) ^ (c₁.val + c₂.val + 2 * b₁.val * a₂.val) *
          S_mat ^ (a₁.val + a₂.val) * (T_mat ω) ^ (b₁.val + b₂.val) := by
          rw [mul_assoc ((Z_mat ω) ^ (c₁.val + c₂.val)) (S_mat ^ a₁.val),
            ← mul_assoc (S_mat ^ a₁.val), hcommZ (2 * b₁.val * a₂.val) (S_mat ^ a₁.val),
            ← mul_assoc ((Z_mat ω) ^ (c₁.val + c₂.val)),
            ← mul_assoc ((Z_mat ω) ^ (c₁.val + c₂.val)), ← pow_add]
          simp only [pow_add, mul_assoc]
    _ = (Z_mat ω) ^ (c₁ + c₂ - b₁ * a₂).val *
          S_mat ^ (a₁ + a₂).val * (T_mat ω) ^ (b₁ + b₂).val := by
          rw [hz_pow (c₁.val + c₂.val + 2 * b₁.val * a₂.val), hmod_c,
            hs_pow (a₁.val + a₂.val), ht_pow (b₁.val + b₂.val)]
          rfl

/-- If `R` contains no nontrivial cube roots of unity (`∀ u : R, u ^ 3 = 1 → u = 1`),
the scalar center of `SL₃(R)` is trivial. -/
theorem sl3_scalar_center_trivial (hmu3 : ∀ u : R, u ^ 3 = 1 → u = 1)
    {u : R} (hdet : (u • (1 : Matrix (Fin 3) (Fin 3) R)).det = 1) :
    u • (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  have hu3 : u ^ 3 = 1 := by
    rw [det_smul, det_one, mul_one, Fintype.card_fin] at hdet
    exact hdet
  rw [hmu3 u hu3, one_smul]

/-- Any matrix `M ∈ M₃(R)` commuting with all elementary transvections
`1 + Matrix.single i j 1` (`i ≠ j`) is a scalar matrix `M 0 0 • 1`. -/
theorem sl3_center_eq_scalar (M : Matrix (Fin 3) (Fin 3) R)
    (hcomm : ∀ i j : Fin 3, i ≠ j →
      M * (1 + Matrix.single i j (1 : R)) = (1 + Matrix.single i j (1 : R)) * M) :
    M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) R) := by
  have hsingle : ∀ i j : Fin 3, i ≠ j →
      M * Matrix.single i j (1 : R) = Matrix.single i j (1 : R) * M := by
    intro i j hij
    have h := hcomm i j hij
    simp only [mul_add, add_mul, mul_one, one_mul] at h
    exact add_left_cancel h
  have hoff : ∀ i j : Fin 3, i ≠ j → M j i = 0 := by
    intro i j hij
    have h := congr_fun (congr_fun (hsingle i j hij) j) j
    simpa [Matrix.mul_apply, Matrix.single_apply, hij] using h
  have hdiag : ∀ i j : Fin 3, i ≠ j → M i i = M j j := by
    intro i j hij
    have h := congr_fun (congr_fun (hsingle i j hij) i) j
    simpa [Matrix.mul_apply, Matrix.single_apply] using h
  have h11 : M 1 1 = M 0 0 := (hdiag 0 1 (by decide)).symm
  have h22 : M 2 2 = M 0 0 := (hdiag 0 2 (by decide)).symm
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [hoff, h11, h22, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

/-- If `R` contains no nontrivial cube roots of unity (`∀ u : R, u ^ 3 = 1 → u = 1`),
any matrix in `SL₃(R)` commuting with all elementary transvections is the identity. -/
theorem sl3_center_trivial_of_no_mu3 (hmu3 : ∀ u : R, u ^ 3 = 1 → u = 1)
    {M : Matrix (Fin 3) (Fin 3) R} (hdet : M.det = 1)
    (hcomm : ∀ i j : Fin 3, i ≠ j →
      M * (1 + Matrix.single i j (1 : R)) = (1 + Matrix.single i j (1 : R)) * M) :
    M = 1 := by
  have hsc : M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) R) := sl3_center_eq_scalar M hcomm
  rw [hsc] at hdet ⊢
  exact sl3_scalar_center_trivial hmu3 hdet

private theorem Z_mat_pow_eq (ω : R) (c : Fin 3) :
    (Z_mat ω) ^ c.val = ω ^ c.val • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Z_mat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem T_mat_pow_eq (ω : R) (b : Fin 3) :
    (T_mat ω) ^ b.val = !![1, 0, 0; 0, ω ^ b.val, 0; 0, 0, (ω ^ 2) ^ b.val] := by
  ext i j
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, T_mat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem heisElem_explicit (ω : R) (a b c : Fin 3) :
    heisElem ω a b c =
      match a with
      | ⟨0, _⟩ => !![ω ^ c.val, 0, 0;
                     0, ω ^ c.val * ω ^ b.val, 0;
                     0, 0, ω ^ c.val * (ω ^ 2) ^ b.val]
      | ⟨1, _⟩ => !![0, ω ^ c.val * ω ^ b.val, 0;
                     0, 0, ω ^ c.val * (ω ^ 2) ^ b.val;
                     ω ^ c.val, 0, 0]
      | ⟨2, _⟩ => !![0, 0, ω ^ c.val * (ω ^ 2) ^ b.val;
                     ω ^ c.val, 0, 0;
                     0, ω ^ c.val * ω ^ b.val, 0] := by
  rw [heisElem, Z_mat_pow_eq, T_mat_pow_eq]
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, S_mat, Matrix.mul_apply, Fin.sum_univ_three]

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A root of `ω² + ω + 1 = 0` in a domain is nonzero. -/
theorem ω_ne_zero {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h
  rw [h] at hω
  norm_num at hω

/-- In a domain, `ω² + ω + 1 = 0` and `ω ≠ 1` imply `ω² ≠ 1`. -/
theorem ω_sq_ne_one {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1) : ω ^ 2 ≠ 1 := by
  intro h
  have hfac : (ω - 1) * (ω + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hω_ne (sub_eq_zero.mp h1)
  · have hneg : ω = -1 := eq_neg_of_add_eq_zero_left h2
    rw [hneg] at hω
    norm_num at hω

/-- Distinct exponents in `Fin 3` yield distinct powers of a primitive cube root of unity. -/
theorem ω_pow_inj {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1)
    {x y : Fin 3} (h : ω ^ x.val = ω ^ y.val) : x = y := by
  have h0 : ω ≠ 0 := ω_ne_zero hω
  have h2 : ω ^ 2 ≠ 1 := ω_sq_ne_one hω hω_ne
  fin_cases x <;> fin_cases y <;> try rfl
  · exact (hω_ne (by simpa using h.symm)).elim
  · exact (h2 (by simpa using h.symm)).elim
  · exact (hω_ne (by simpa using h)).elim
  · simp at h
    have h' : ω * (ω - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h' with hz | ho
    · exact (h0 hz).elim
    · exact (hω_ne (sub_eq_zero.mp ho)).elim
  · exact (h2 (by simpa using h)).elim
  · simp at h
    have h' : ω * (ω - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with hz | ho
    · exact (h0 hz).elim
    · exact (hω_ne (sub_eq_zero.mp ho)).elim

/-- Over an integral domain with primitive cube root `ω`, the map
`(a, b, c) ↦ Z^c S^a T^b` is injective. -/
theorem heisElem_injective {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1) :
    Function.Injective (fun p : Fin 3 × Fin 3 × Fin 3 => heisElem ω p.1 p.2.1 p.2.2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h0 : ω ≠ 0 := ω_ne_zero hω
  have hz : ∀ n : ℕ, ω ^ n ≠ 0 := fun n => pow_ne_zero n h0
  dsimp only at h
  rw [heisElem_explicit, heisElem_explicit] at h
  have h_eq : ∀ {x₁ y₁ x₂ y₂ : Fin 3},
      ω ^ y₁.val = ω ^ y₂.val →
      ω ^ y₁.val * ω ^ x₁.val = ω ^ y₂.val * ω ^ x₂.val →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hy hxy
    have hy' : y₁ = y₂ := ω_pow_inj hω hω_ne hy
    subst hy'
    exact ⟨ω_pow_inj hω hω_ne (mul_left_cancel₀ (hz y₁.val) hxy), rfl⟩
  fin_cases a₁ <;> fin_cases a₂
  · have hc : ω ^ c₁.val = ω ^ c₂.val := by
      simpa using congr_fun (congr_fun h 0) 0
    have hcb : ω ^ c₁.val * ω ^ b₁.val = ω ^ c₂.val * ω ^ b₂.val := by
      simpa using congr_fun (congr_fun h 1) 1
    obtain ⟨hb, hc'⟩ := h_eq hc hcb
    exact Prod.ext rfl (Prod.ext hb hc')
  · exact (hz c₁.val (by simpa using congr_fun (congr_fun h 0) 0)).elim
  · exact (hz c₁.val (by simpa using congr_fun (congr_fun h 0) 0)).elim
  · exact (hz c₁.val (by simpa using congr_fun (congr_fun h 2) 0)).elim
  · have hc : ω ^ c₁.val = ω ^ c₂.val := by
      simpa using congr_fun (congr_fun h 2) 0
    have hcb : ω ^ c₁.val * ω ^ b₁.val = ω ^ c₂.val * ω ^ b₂.val := by
      simpa using congr_fun (congr_fun h 0) 1
    obtain ⟨hb, hc'⟩ := h_eq hc hcb
    exact Prod.ext rfl (Prod.ext hb hc')
  · exact (hz c₁.val (by simpa using congr_fun (congr_fun h 2) 0)).elim
  · exact (hz c₁.val (by simpa using congr_fun (congr_fun h 1) 0)).elim
  · exact (hz c₁.val (by simpa using congr_fun (congr_fun h 1) 0)).elim
  · have hc : ω ^ c₁.val = ω ^ c₂.val := by
      simpa using congr_fun (congr_fun h 1) 0
    have hcb : ω ^ c₁.val * ω ^ b₁.val = ω ^ c₂.val * ω ^ b₂.val := by
      simpa using congr_fun (congr_fun h 2) 1
    obtain ⟨hb, hc'⟩ := h_eq hc hcb
    exact Prod.ext rfl (Prod.ext hb hc')

omit [IsDomain R] in
/-- Over a commutative ring with primitive cube root `ω`, the Heisenberg group is
nonabelian: `S T ≠ T S`. -/
theorem heisenberg_nonabelian {ω : R} (_hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1) :
    S_mat * T_mat ω ≠ T_mat ω * S_mat := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [S_mat, T_mat, Matrix.mul_apply, Fin.sum_univ_three] at h01
  exact hω_ne h01

/-- Convenience tuple-form wrapper around `heisElem_injective` avoiding higher-order
unification. -/
private theorem heisElem_eq_iff {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3}
    (h : heisElem ω a₁ b₁ c₁ = heisElem ω a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hp : (a₁, b₁, c₁) = (a₂, b₂, c₂) :=
    heisElem_injective hω hω_ne (a₁ := (a₁, b₁, c₁)) (a₂ := (a₂, b₂, c₂)) h
  exact ⟨congrArg Prod.fst hp,
    congrArg (fun p => p.2.1) hp,
    congrArg (fun p => p.2.2) hp⟩

/-- Exact center of the Heisenberg group: `heisElem ω a b c` commutes with both
`S_mat` and `T_mat ω` if and only if `a = 0 ∧ b = 0` (i.e. it lies in `⟨Z_mat ω⟩`
of order `3`). -/
theorem heisenberg_center_eq_Z {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1)
    (a b c : Fin 3) :
    (heisElem ω a b c * S_mat = S_mat * heisElem ω a b c ∧
      heisElem ω a b c * T_mat ω = T_mat ω * heisElem ω a b c) ↔
      a = 0 ∧ b = 0 := by
  have hS : (S_mat : Matrix (Fin 3) (Fin 3) R) = heisElem ω 1 0 0 := by
    simp [heisElem]
  have hT : T_mat ω = heisElem ω 0 1 0 := by
    simp [heisElem]
  constructor
  · rintro ⟨hcS, hcT⟩
    rw [hS, heisElem_mul hω, heisElem_mul hω] at hcS
    rw [hT, heisElem_mul hω, heisElem_mul hω] at hcT
    have hcb : c - b = c := by
      simpa using (heisElem_eq_iff hω hω_ne hcS).2.2
    have hca : c = c - a := by
      simpa using (heisElem_eq_iff hω hω_ne hcT).2.2
    clear hcS hcT hS hT
    have hb : b = 0 := by
      revert hcb; fin_cases c <;> fin_cases b <;> decide
    have ha : a = 0 := by
      revert hca; fin_cases c <;> fin_cases a <;> decide
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    constructor
    · rw [hS, heisElem_mul hω, heisElem_mul hω]; simp
    · rw [hT, heisElem_mul hω, heisElem_mul hω]; simp

/-- Over an integral domain with primitive cube root `ω`, the 54 elements
`heisElem ω a b c * J_mat ^ d.val` (`a, b, c : Fin 3`, `d : Fin 2`) are pairwise
distinct. (The disjointness of even and odd permutation supports does not even
require `(2 : R) ≠ 0`, which is kept for compatibility with the stated signature.) -/
theorem hesse_54_injective {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1)
    (_h2 : (2 : R) ≠ 0) :
    Function.Injective (fun p : Fin 3 × Fin 3 × Fin 3 × Fin 2 =>
      heisElem ω p.1 p.2.1 p.2.2.1 * (J_mat : Matrix (Fin 3) (Fin 3) R) ^ p.2.2.2.val) := by
  have h0 : ω ≠ 0 := ω_ne_zero hω
  have hdisj : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3),
      heisElem ω a₁ b₁ c₁ ≠ heisElem ω a₂ b₂ c₂ * (J_mat : Matrix (Fin 3) (Fin 3) R) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ h
    rw [heisElem_explicit, heisElem_explicit] at h
    fin_cases a₁ <;> fin_cases a₂ <;> dsimp only at h
    · have e := congr_fun (congr_fun h 1) 1
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 (by rcases e with hc | hb; exact hc.1; exact hb.1)
    · have e := congr_fun (congr_fun h 0) 0
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 e.1
    · have e := congr_fun (congr_fun h 0) 0
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 e.1
    · have e := congr_fun (congr_fun h 2) 0
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 e.1
    · have e := congr_fun (congr_fun h 0) 1
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 (by rcases e with hc | hb; exact hc.1; exact hb.1)
    · have e := congr_fun (congr_fun h 2) 0
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 e.1
    · have e := congr_fun (congr_fun h 1) 0
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 e.1
    · have e := congr_fun (congr_fun h 1) 0
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 e.1
    · have e := congr_fun (congr_fun h 0) 2
      simp [J_mat, Matrix.mul_apply, Fin.sum_univ_three] at e
      exact h0 (by rcases e with hc | hb; exact hc.1; exact hb.1)
  rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  dsimp only at h
  fin_cases d₁ <;> fin_cases d₂
  · simp only [pow_zero, mul_one] at h
    obtain ⟨rfl, rfl, rfl⟩ := heisElem_eq_iff hω hω_ne h
    rfl
  · exfalso
    simp only [pow_zero, pow_one, mul_one] at h
    exact hdisj a₁ b₁ c₁ a₂ b₂ c₂ h
  · exfalso
    simp only [pow_zero, pow_one, mul_one] at h
    exact hdisj a₂ b₂ c₂ a₁ b₁ c₁ h.symm
  · simp only [pow_one] at h
    have h' : heisElem ω a₁ b₁ c₁ = heisElem ω a₂ b₂ c₂ := by
      calc heisElem ω a₁ b₁ c₁
          = heisElem ω a₁ b₁ c₁ * (J_mat ^ 2) := by rw [J_mat_sq, mul_one]
        _ = (heisElem ω a₁ b₁ c₁ * J_mat) * J_mat := by rw [pow_two, mul_assoc]
        _ = (heisElem ω a₂ b₂ c₂ * J_mat) * J_mat := by rw [h]
        _ = heisElem ω a₂ b₂ c₂ * (J_mat ^ 2) := by rw [pow_two, mul_assoc]
        _ = heisElem ω a₂ b₂ c₂ := by rw [J_mat_sq, mul_one]
    obtain ⟨rfl, rfl, rfl⟩ := heisElem_eq_iff hω hω_ne h'
    rfl

/-- The parameter space `Fin 3 × Fin 3 × Fin 3` has cardinality `27`. -/
theorem card_heisenberg_params : Fintype.card (Fin 3 × Fin 3 × Fin 3) = 27 := by
  decide

/-- The parameter space `Fin 3 × Fin 3 × Fin 3 × Fin 2` has cardinality `54`. -/
theorem card_hesse_54_params : Fintype.card (Fin 3 × Fin 3 × Fin 3 × Fin 2) = 54 := by
  decide

/-- The image of the order-54 stabilizer as a `Finset` has exact cardinality `54`. -/
theorem card_hesse_54_image [DecidableEq R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1) (h2 : (2 : R) ≠ 0) :
    (Finset.univ.image (fun p : Fin 3 × Fin 3 × Fin 3 × Fin 2 =>
      heisElem ω p.1 p.2.1 p.2.2.1 * (J_mat : Matrix (Fin 3) (Fin 3) R) ^ p.2.2.2.val)).card =
      54 := by
  rw [Finset.card_image_of_injective _ (hesse_54_injective hω hω_ne h2),
    Finset.card_univ, card_hesse_54_params]

/-- The image of `heisElem` as a `Finset` has exact cardinality `27`. -/
theorem card_heisElem_image [DecidableEq R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1) :
    (Finset.univ.image (fun p : Fin 3 × Fin 3 × Fin 3 =>
      heisElem ω p.1 p.2.1 p.2.2)).card = 27 := by
  rw [Finset.card_image_of_injective _ (heisElem_injective hω hω_ne),
    Finset.card_univ, card_heisenberg_params]

/-- The range of `heisElem` as a `Set` has exact cardinality `27` (no `DecidableEq` needed). -/
theorem heisElem_range_ncard {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 1) :
    (Set.range (fun p : Fin 3 × Fin 3 × Fin 3 => heisElem ω p.1 p.2.1 p.2.2)).ncard = 27 := by
  classical
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (heisElem_injective hω hω_ne),
    Set.ncard_univ, Nat.card_eq_fintype_card, card_heisenberg_params]

end Domain

end CohenLenstraIQ.HeisenbergStabilizer
