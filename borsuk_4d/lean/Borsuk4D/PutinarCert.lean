import Borsuk4D.LargeRadius

/-!
# General-Purpose Degree-4 Putinar Enclosing-Ball SOS Certificate Checker in `ℝ⁴`

This file provides a reusable, axiom-clean Lean 4 verification engine for 4-variable degree-4
Putinar Sum-of-Squares (SOS) enclosing-ball certificates (`15 × 15` matrix `Q₀` on degree-≤2
monomials `v₂(x)` and `5 × 5` matrices `Qₐ` on degree-≤1 monomials `v₁(x)`), together with a
continuous-box perturbation theorem for certifying entire boxes of contact configurations in
the proof of Borsuk's Conjecture in `ℝ⁴` (`b₄ = 5`).

## Main Definitions and Theorems
1. **Monomial bases:** `v1 : (Fin 4 → ℝ) → Fin 5 → ℝ` and `v2 : (Fin 4 → ℝ) → Fin 15 → ℝ`,
   with `normSqVec_v1` (`‖v1 x‖² = 1 + ‖x‖²`) and `normSqVec_v1_le_v2` (`‖v1 x‖² ≤ ‖v2 x‖²`).
2. **LDLᵀ PSD / SOS checker:** `ldltMatrix`, `quadForm_ldlt`, `quadForm_nonneg_of_ldlt`,
   `quadForm_le_trace_mul_normSqVec`, and `quadForm_le_rowSum_mul_normSqVec`.
3. **Single-point enclosing-ball theorem:** `putinar_ball_cert`, `putinar_ball_cert_of_ldlt`,
   and the instant diameter corollary `diam_lt_one_of_enclosing_ball`.
4. **Continuous-box perturbation theorems:** `putinar_ball_cert_perturbed` (general perturbation
   bound) and `putinar_ball_cert_box` (1-line purely scalar condition `2 * δ * ∑ Cₐ Mₐ ≤ ε`
   certifying an entire continuous box for `‖x‖² ≤ 1`), plus Lipschitz bounds for linear and
   quadratic sphere/ball constraints.
-/

namespace Borsuk4D

/-! ## Section 1: Monomial Bases and Vector Norms -/

/-- Squared Euclidean norm of a vector in `ℝⁿ`. -/
def normSqVec {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

lemma normSqVec_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ normSqVec v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- Degree-≤1 monomial basis in `x : Fin 4 → ℝ`: `[1, x₀, x₁, x₂, x₃]`. -/
def v1 (x : Fin 4 → ℝ) : Fin 5 → ℝ
  | 0 => 1
  | 1 => x 0
  | 2 => x 1
  | 3 => x 2
  | 4 => x 3

/-- Degree-≤2 monomial basis in `x : Fin 4 → ℝ`:
    `[1, x₀, x₁, x₂, x₃, x₀², x₀x₁, x₀x₂, x₀x₃, x₁², x₁x₂, x₁x₃, x₂², x₂x₃, x₃²]`. -/
def v2 (x : Fin 4 → ℝ) : Fin 15 → ℝ
  | 0  => 1
  | 1  => x 0
  | 2  => x 1
  | 3  => x 2
  | 4  => x 3
  | 5  => x 0 ^ 2
  | 6  => x 0 * x 1
  | 7  => x 0 * x 2
  | 8  => x 0 * x 3
  | 9  => x 1 ^ 2
  | 10 => x 1 * x 2
  | 11 => x 1 * x 3
  | 12 => x 2 ^ 2
  | 13 => x 2 * x 3
  | 14 => x 3 ^ 2

/-- `‖v1 x‖² = 1 + ‖x‖²`. -/
lemma normSqVec_v1 (x : Fin 4 → ℝ) : normSqVec (v1 x) = 1 + normSq4 x := by
  unfold normSqVec normSq4 dot4
  rw [Fin.sum_univ_five]
  simp only [v1]
  ring

/-- `‖v1 x‖² ≤ ‖v2 x‖²`. -/
lemma normSqVec_v1_le_v2 (x : Fin 4 → ℝ) : normSqVec (v1 x) ≤ normSqVec (v2 x) := by
  unfold normSqVec
  rw [Fin.sum_univ_five]
  have h15 : ∑ i : Fin 15, (v2 x i) ^ 2 =
      (v2 x 0) ^ 2 + (v2 x 1) ^ 2 + (v2 x 2) ^ 2 + (v2 x 3) ^ 2 + (v2 x 4) ^ 2 +
      ((v2 x 5) ^ 2 + (v2 x 6) ^ 2 + (v2 x 7) ^ 2 + (v2 x 8) ^ 2 + (v2 x 9) ^ 2 +
       (v2 x 10) ^ 2 + (v2 x 11) ^ 2 + (v2 x 12) ^ 2 + (v2 x 13) ^ 2 + (v2 x 14) ^ 2) := by
    simp [Fin.sum_univ_succ, Fin.succ_zero_eq_one, add_assoc]
  rw [h15]
  simp only [v1, v2]
  linarith [sq_nonneg (x 0 ^ 2), sq_nonneg (x 0 * x 1), sq_nonneg (x 0 * x 2),
            sq_nonneg (x 0 * x 3), sq_nonneg (x 1 ^ 2), sq_nonneg (x 1 * x 2),
            sq_nonneg (x 1 * x 3), sq_nonneg (x 2 ^ 2), sq_nonneg (x 2 * x 3),
            sq_nonneg (x 3 ^ 2)]

/-- `1 + ‖x‖² ≤ ‖v2 x‖²`. -/
lemma one_add_normSq4_le_normSqVec_v2 (x : Fin 4 → ℝ) :
    1 + normSq4 x ≤ normSqVec (v2 x) := by
  rw [← normSqVec_v1]
  exact normSqVec_v1_le_v2 x

/-- Stronger quartic lower bound: `1 + ‖x‖² + (1/2) ‖x‖⁴ ≤ ‖v2 x‖²`. -/
lemma normSqVec_v2_ge_half_quartic (x : Fin 4 → ℝ) :
    1 + normSq4 x + (1 / 2 : ℝ) * (normSq4 x) ^ 2 ≤ normSqVec (v2 x) := by
  unfold normSqVec normSq4 dot4
  have h15 : ∑ i : Fin 15, (v2 x i) ^ 2 =
      (v2 x 0) ^ 2 + (v2 x 1) ^ 2 + (v2 x 2) ^ 2 + (v2 x 3) ^ 2 + (v2 x 4) ^ 2 +
      (v2 x 5) ^ 2 + (v2 x 6) ^ 2 + (v2 x 7) ^ 2 + (v2 x 8) ^ 2 + (v2 x 9) ^ 2 +
      (v2 x 10) ^ 2 + (v2 x 11) ^ 2 + (v2 x 12) ^ 2 + (v2 x 13) ^ 2 + (v2 x 14) ^ 2 := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [h15]
  simp only [v2]
  nlinarith [sq_nonneg (x 0 ^ 2), sq_nonneg (x 1 ^ 2), sq_nonneg (x 2 ^ 2), sq_nonneg (x 3 ^ 2)]

/-! ## Section 2: Quadratic Forms and LDLᵀ PSD / SOS Checker -/

/-- Quadratic form `vᵀ Q v = ∑ᵢ ∑ⱼ Qᵢⱼ vᵢ vⱼ`. -/
def quadForm {n : ℕ} (Q : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Q i j * v i * v j

/-- `5 × 5` quadratic form on the degree-≤1 basis `v1`. -/
abbrev quadForm5 (Q : Fin 5 → Fin 5 → ℝ) (v : Fin 5 → ℝ) : ℝ :=
  quadForm Q v

/-- `15 × 15` quadratic form on the degree-≤2 basis `v2`. -/
abbrev quadForm15 (Q : Fin 15 → Fin 15 → ℝ) (v : Fin 15 → ℝ) : ℝ :=
  quadForm Q v

/-- Matrix `L * diag(d) * Lᵀ` with entries `(L D Lᵀ)ᵢⱼ = ∑ₖ dₖ Lᵢₖ Lⱼₖ`. -/
def ldltMatrix {n : ℕ} (L : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n, d k * L i k * L j k

/-- Exact SOS factorization identity:
    `vᵀ (L D Lᵀ) v = ∑ₖ dₖ (∑ᵢ Lᵢₖ vᵢ)²`. -/
lemma quadForm_ldlt {n : ℕ} (L : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (v : Fin n → ℝ) :
    quadForm (ldltMatrix L d) v = ∑ k : Fin n, d k * (∑ i : Fin n, L i k * v i) ^ 2 := by
  unfold quadForm ldltMatrix
  calc
    ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, d k * L i k * L j k) * v i * v j
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, d k * (L i k * v i) * (L j k * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, d k * (L i k * v i) * (L j k * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, d k * (L i k * v i) * (L j k * v j) :=
          Finset.sum_comm
    _ = ∑ k : Fin n, d k * (∑ i : Fin n, L i k * v i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Rational PSD / SOS certificate checker: if `Q = L D Lᵀ` with `d ≥ 0`, then `vᵀ Q v ≥ 0`. -/
lemma quadForm_nonneg_of_ldlt {n : ℕ} (Q L : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (hQ : ∀ i j, Q i j = ldltMatrix L d i j) (hd : ∀ k, 0 ≤ d k) (v : Fin n → ℝ) :
    0 ≤ quadForm Q v := by
  have hEq : quadForm Q v = quadForm (ldltMatrix L d) v := by
    unfold quadForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hQ i j]
  rw [hEq, quadForm_ldlt]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (sq_nonneg _)

/-- Diagonal shift `Q + ε I`. -/
def diagShift {n : ℕ} (Q : Fin n → Fin n → ℝ) (ε : ℝ) (i j : Fin n) : ℝ :=
  Q i j + if i = j then ε else 0

/-- `vᵀ (Q + ε I) v = vᵀ Q v + ε ‖v‖²`. -/
lemma quadForm_diagShift {n : ℕ} (Q : Fin n → Fin n → ℝ) (ε : ℝ) (v : Fin n → ℝ) :
    quadForm (diagShift Q ε) v = quadForm Q v + ε * normSqVec v := by
  unfold quadForm diagShift normSqVec
  have h1 : ∀ i : Fin n,
      ∑ j : Fin n, (Q i j + if i = j then ε else 0) * v i * v j =
      (∑ j : Fin n, Q i j * v i * v j) + ε * (v i) ^ 2 := by
    intro i
    have hsplit : ∀ j : Fin n,
        (Q i j + if i = j then ε else 0) * v i * v j =
        Q i j * v i * v j + if j = i then ε * (v i) ^ 2 else 0 := by
      intro j
      by_cases hij : j = i
      · subst hij; simp; ring
      · have hji : i ≠ j := Ne.symm hij
        simp [hij, hji]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [h1, Finset.sum_add_distrib, Finset.mul_sum]

/-- Strictly positive-definite LDLᵀ lower bound: if `Q = L D Lᵀ + ε I` with `d ≥ 0`,
    then `ε ‖v‖² ≤ vᵀ Q v`. -/
lemma quadForm_ge_eps_normSqVec_of_ldlt {n : ℕ} (Q L : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (ε : ℝ) (hQ : ∀ i j, Q i j = diagShift (ldltMatrix L d) ε i j)
    (hd : ∀ k, 0 ≤ d k) (v : Fin n → ℝ) :
    ε * normSqVec v ≤ quadForm Q v := by
  have hEq : quadForm Q v = quadForm (diagShift (ldltMatrix L d) ε) v := by
    unfold quadForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hQ i j]
  rw [hEq, quadForm_diagShift]
  have h0 : 0 ≤ quadForm (ldltMatrix L d) v :=
    quadForm_nonneg_of_ldlt (ldltMatrix L d) L d (fun _ _ => rfl) hd v
  linarith

/-- Trace upper bound for any PSD matrix `Q = L D Lᵀ` (`d ≥ 0`):
    `vᵀ Q v ≤ (∑ᵢ Qᵢᵢ) ‖v‖²`. -/
lemma quadForm_le_trace_mul_normSqVec {n : ℕ} (Q L : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (hQ : ∀ i j, Q i j = ldltMatrix L d i j) (hd : ∀ k, 0 ≤ d k) (v : Fin n → ℝ) :
    quadForm Q v ≤ (∑ i : Fin n, Q i i) * normSqVec v := by
  have hEq : quadForm Q v = quadForm (ldltMatrix L d) v := by
    unfold quadForm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hQ i j]
  have htr : ∑ i : Fin n, Q i i = ∑ k : Fin n, d k * ∑ i : Fin n, (L i k) ^ 2 := by
    calc
      ∑ i : Fin n, Q i i = ∑ i : Fin n, ∑ k : Fin n, d k * L i k * L i k := by
        refine Finset.sum_congr rfl fun i _ => hQ i i
      _ = ∑ k : Fin n, ∑ i : Fin n, d k * (L i k) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin n, d k * ∑ i : Fin n, (L i k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hEq, quadForm_ldlt, htr, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hcs : (∑ i : Fin n, L i k * v i) ^ 2 ≤ (∑ i : Fin n, (L i k) ^ 2) * normSqVec v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => L i k) v
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs (hd k)

/-- Gershgorin / symmetrized row-sum upper bound for any matrix `Q`:
    if `∀ i, ∑ j, (|Q i j| + |Q j i|) / 2 ≤ M`, then `vᵀ Q v ≤ M ‖v‖²`. -/
lemma quadForm_le_rowSum_mul_normSqVec {n : ℕ} (Q : Fin n → Fin n → ℝ) (M : ℝ)
    (hM : ∀ i : Fin n, ∑ j : Fin n, (|Q i j| + |Q j i|) / 2 ≤ M) (v : Fin n → ℝ) :
    quadForm Q v ≤ M * normSqVec v := by
  unfold quadForm normSqVec
  have h1 : ∑ i : Fin n, ∑ j : Fin n, Q i j * v i * v j ≤
      ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ((v i) ^ 2 + (v j) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hab : Q i j * v i * v j ≤ |Q i j| * |v i| * |v j| := by
      calc
        Q i j * v i * v j ≤ |Q i j * v i * v j| := le_abs_self _
        _ = |Q i j| * |v i| * |v j| := by rw [abs_mul, abs_mul]
    have hamgm : |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
      have hsq : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
      have hi : |v i| ^ 2 = (v i) ^ 2 := sq_abs (v i)
      have hj : |v j| ^ 2 = (v j) ^ 2 := sq_abs (v j)
      nlinarith
    have hmul : |Q i j| * (|v i| * |v j|) ≤ |Q i j| * (((v i) ^ 2 + (v j) ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hamgm (abs_nonneg _)
    linarith
  have h2 : ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ((v i) ^ 2 + (v j) ^ 2) / 2 =
      ∑ i : Fin n, (∑ j : Fin n, (|Q i j| + |Q j i|) / 2) * (v i) ^ 2 := by
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, |Q i j| * ((v i) ^ 2 + (v j) ^ 2) / 2 =
        (∑ i : Fin n, ∑ j : Fin n, |Q i j| / 2 * (v i) ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, |Q i j| / 2 * (v j) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hswap : ∑ i : Fin n, ∑ j : Fin n, |Q i j| / 2 * (v j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, |Q j i| / 2 * (v i) ^ 2 := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i : Fin n, (∑ j : Fin n, (|Q i j| + |Q j i|) / 2) * (v i) ^ 2 ≤
      M * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hM i) (sq_nonneg (v i))
  linarith

/-! ## Section 3: Single-Point Enclosing-Ball Theorem and Diameter Corollary -/

/-- **Single-Point Degree-4 Putinar Enclosing-Ball Certificate:**
    If `R² - ‖x - c‖² = v₂(x)ᵀ Q₀ v₂(x) + ∑ₐ gₐ(x) (v₁(x)ᵀ Qₐ v₁(x))` with `Q₀ ≽ 0` and
    `Qₐ ≽ 0`, then every `x ∈ ℝ⁴` satisfying `∀ a, 0 ≤ gₐ(x)` lies in the closed ball
    `‖x - c‖² ≤ R²`. -/
theorem putinar_ball_cert {m : ℕ} (c : Fin 4 → ℝ) (R2 : ℝ)
    (g : Fin m → (Fin 4 → ℝ) → ℝ)
    (Q0 : Fin 15 → Fin 15 → ℝ) (Qa : Fin m → Fin 5 → Fin 5 → ℝ)
    (hQ0 : ∀ v : Fin 15 → ℝ, 0 ≤ quadForm15 Q0 v)
    (hQa : ∀ (a : Fin m) (v : Fin 5 → ℝ), 0 ≤ quadForm5 (Qa a) v)
    (hid : ∀ x : Fin 4 → ℝ,
      R2 - distSq4 x c =
        quadForm15 Q0 (v2 x) + ∑ a : Fin m, g a x * quadForm5 (Qa a) (v1 x))
    (x : Fin 4 → ℝ) (hg : ∀ a : Fin m, 0 ≤ g a x) :
    distSq4 x c ≤ R2 := by
  have h0 : 0 ≤ quadForm15 Q0 (v2 x) := hQ0 (v2 x)
  have hsum : 0 ≤ ∑ a : Fin m, g a x * quadForm5 (Qa a) (v1 x) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hg a) (hQa a (v1 x))
  linarith [hid x]

/-- Convenience wrapper taking explicit LDLᵀ factorizations for `Q₀` and each `Qₐ`. -/
theorem putinar_ball_cert_of_ldlt {m : ℕ} (c : Fin 4 → ℝ) (R2 : ℝ)
    (g : Fin m → (Fin 4 → ℝ) → ℝ)
    (Q0 L0 : Fin 15 → Fin 15 → ℝ) (d0 : Fin 15 → ℝ)
    (Qa La : Fin m → Fin 5 → Fin 5 → ℝ) (da : Fin m → Fin 5 → ℝ)
    (hQ0 : ∀ i j, Q0 i j = ldltMatrix L0 d0 i j) (hd0 : ∀ k, 0 ≤ d0 k)
    (hQa : ∀ a i j, Qa a i j = ldltMatrix (La a) (da a) i j) (hda : ∀ a k, 0 ≤ da a k)
    (hid : ∀ x : Fin 4 → ℝ,
      R2 - distSq4 x c =
        quadForm15 Q0 (v2 x) + ∑ a : Fin m, g a x * quadForm5 (Qa a) (v1 x))
    (x : Fin 4 → ℝ) (hg : ∀ a : Fin m, 0 ≤ g a x) :
    distSq4 x c ≤ R2 :=
  putinar_ball_cert c R2 g Q0 Qa
    (quadForm_nonneg_of_ldlt Q0 L0 d0 hQ0 hd0)
    (fun a => quadForm_nonneg_of_ldlt (Qa a) (La a) (da a) (hQa a) (hda a))
    hid x hg

/-- Parallelogram bound: `‖x - y‖² ≤ 2 ‖x - c‖² + 2 ‖y - c‖²`. -/
lemma distSq4_le_two_mul_add_two_mul (x y c : Fin 4 → ℝ) :
    distSq4 x y ≤ 2 * distSq4 x c + 2 * distSq4 y c := by
  unfold distSq4
  nlinarith [sq_nonneg (x 0 + y 0 - 2 * c 0), sq_nonneg (x 1 + y 1 - 2 * c 1),
             sq_nonneg (x 2 + y 2 - 2 * c 2), sq_nonneg (x 3 + y 3 - 2 * c 3)]

/-- **Instant Diameter Corollary:**
    If every `x ∈ S` lies in the ball `‖x - c‖² ≤ R²` with `4 R² < 1`, then every pair
    `x, y ∈ S` satisfies `‖x - y‖² ≤ 4 R² < 1`. -/
theorem diam_lt_one_of_enclosing_ball (S : Set (Fin 4 → ℝ)) (c : Fin 4 → ℝ) (R2 : ℝ)
    (hball : ∀ x ∈ S, distSq4 x c ≤ R2) (hR2 : 4 * R2 < 1) :
    ∀ x ∈ S, ∀ y ∈ S, distSq4 x y < 1 := by
  intro x hx y hy
  have h1 : distSq4 x c ≤ R2 := hball x hx
  have h2 : distSq4 y c ≤ R2 := hball y hy
  have h3 : distSq4 x y ≤ 2 * distSq4 x c + 2 * distSq4 y c :=
    distSq4_le_two_mul_add_two_mul x y c
  linarith

/-! ## Section 4: Continuous-Box Perturbation Theorem -/

/-- **General Continuous-Box Perturbation Theorem:**
    Suppose at a base configuration we have the exact Putinar identity with strictly positive-definite
    `Q₀ = Q₀' + ε I₁₅` (`Q₀' ≽ 0`), and at a perturbed configuration with constraints `g'`, the
    perturbation error satisfies
    `∑ₐ (g'ₐ(x) - gₐ(x)) (v₁(x)ᵀ Qₐ v₁(x)) ≤ ε ‖v₂(x)‖²`.
    Then every `x` satisfying `∀ a, 0 ≤ g'ₐ(x)` still lies in the enclosing ball `‖x - c‖² ≤ R²`. -/
theorem putinar_ball_cert_perturbed {m : ℕ} (c : Fin 4 → ℝ) (R2 ε : ℝ)
    (g g' : Fin m → (Fin 4 → ℝ) → ℝ)
    (Q0' : Fin 15 → Fin 15 → ℝ) (Qa : Fin m → Fin 5 → Fin 5 → ℝ)
    (hQ0' : ∀ v : Fin 15 → ℝ, 0 ≤ quadForm15 Q0' v)
    (hQa : ∀ (a : Fin m) (v : Fin 5 → ℝ), 0 ≤ quadForm5 (Qa a) v)
    (hid : ∀ x : Fin 4 → ℝ,
      R2 - distSq4 x c =
        quadForm15 (diagShift Q0' ε) (v2 x) + ∑ a : Fin m, g a x * quadForm5 (Qa a) (v1 x))
    (x : Fin 4 → ℝ)
    (hg' : ∀ a : Fin m, 0 ≤ g' a x)
    (hpert : ∑ a : Fin m, (g' a x - g a x) * quadForm5 (Qa a) (v1 x) ≤ ε * normSqVec (v2 x)) :
    distSq4 x c ≤ R2 := by
  have hbase := hid x
  rw [quadForm15, quadForm_diagShift] at hbase
  have hdiff :
      ∑ a : Fin m, g a x * quadForm5 (Qa a) (v1 x) =
      (∑ a : Fin m, g' a x * quadForm5 (Qa a) (v1 x)) -
      (∑ a : Fin m, (g' a x - g a x) * quadForm5 (Qa a) (v1 x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h0 : 0 ≤ quadForm15 Q0' (v2 x) := hQ0' (v2 x)
  have hsum : 0 ≤ ∑ a : Fin m, g' a x * quadForm5 (Qa a) (v1 x) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hg' a) (hQa a (v1 x))
  linarith

/-- **1-Line Scalar Box-Perturbation Theorem (`‖x‖² ≤ 1`):**
    If each constraint perturbation satisfies `g'ₐ(x) - gₐ(x) ≤ Cₐ δ (1 + ‖x‖)` and each
    multiplier matrix satisfies `v₁(x)ᵀ Qₐ v₁(x) ≤ Mₐ ‖v₁(x)‖²`, then the purely scalar inequality
      `2 * δ * ∑ₐ Cₐ Mₐ ≤ ε`
    certifies `‖x - c‖² ≤ R²` for EVERY `x` with `‖x‖² ≤ 1` and `∀ a, 0 ≤ g'ₐ(x)`! -/
theorem putinar_ball_cert_box {m : ℕ} (c : Fin 4 → ℝ) (R2 ε δ : ℝ)
    (g g' : Fin m → (Fin 4 → ℝ) → ℝ)
    (Q0' : Fin 15 → Fin 15 → ℝ) (Qa : Fin m → Fin 5 → Fin 5 → ℝ)
    (C M : Fin m → ℝ)
    (hQ0' : ∀ v : Fin 15 → ℝ, 0 ≤ quadForm15 Q0' v)
    (hQa : ∀ (a : Fin m) (v : Fin 5 → ℝ), 0 ≤ quadForm5 (Qa a) v)
    (hid : ∀ x : Fin 4 → ℝ,
      R2 - distSq4 x c =
        quadForm15 (diagShift Q0' ε) (v2 x) + ∑ a : Fin m, g a x * quadForm5 (Qa a) (v1 x))
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hC : ∀ a : Fin m, 0 ≤ C a)
    (hM : ∀ (a : Fin m) (v : Fin 5 → ℝ), quadForm5 (Qa a) v ≤ M a * normSqVec v)
    (hscalar : 2 * δ * ∑ a : Fin m, C a * M a ≤ ε)
    (x : Fin 4 → ℝ)
    (hx : normSq4 x ≤ 1)
    (hg' : ∀ a : Fin m, 0 ≤ g' a x)
    (hΔg : ∀ a : Fin m, g' a x - g a x ≤ C a * δ * (1 + Real.sqrt (normSq4 x))) :
    distSq4 x c ≤ R2 := by
  refine putinar_ball_cert_perturbed c R2 ε g g' Q0' Qa hQ0' hQa hid x hg' ?_
  have hsqrt : Real.sqrt (normSq4 x) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have hterm : ∀ a : Fin m,
      (g' a x - g a x) * quadForm5 (Qa a) (v1 x) ≤
        (2 * δ * (C a * M a)) * normSqVec (v1 x) := by
    intro a
    have hQa_nonneg : 0 ≤ quadForm5 (Qa a) (v1 x) := hQa a (v1 x)
    have hΔa : g' a x - g a x ≤ 2 * δ * C a := by
      have h1 : C a * δ * (1 + Real.sqrt (normSq4 x)) ≤ C a * δ * 2 := by
        refine mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hC a) hδ)
      linarith [hΔg a]
    have h2 : (g' a x - g a x) * quadForm5 (Qa a) (v1 x) ≤
        (2 * δ * C a) * quadForm5 (Qa a) (v1 x) :=
      mul_le_mul_of_nonneg_right hΔa hQa_nonneg
    have h3 : (2 * δ * C a) * quadForm5 (Qa a) (v1 x) ≤
        (2 * δ * C a) * (M a * normSqVec (v1 x)) :=
      mul_le_mul_of_nonneg_left (hM a (v1 x)) (by nlinarith [hC a])
    linarith
  have hsum : ∑ a : Fin m, (g' a x - g a x) * quadForm5 (Qa a) (v1 x) ≤
      (2 * δ * ∑ a : Fin m, C a * M a) * normSqVec (v1 x) := by
    calc
      ∑ a : Fin m, (g' a x - g a x) * quadForm5 (Qa a) (v1 x)
          ≤ ∑ a : Fin m, (2 * δ * (C a * M a)) * normSqVec (v1 x) :=
            Finset.sum_le_sum fun a _ => hterm a
      _ = (2 * δ * ∑ a : Fin m, C a * M a) * normSqVec (v1 x) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h12 : normSqVec (v1 x) ≤ normSqVec (v2 x) := normSqVec_v1_le_v2 x
  have hv1 : 0 ≤ normSqVec (v1 x) := normSqVec_nonneg (v1 x)
  calc
    ∑ a : Fin m, (g' a x - g a x) * quadForm5 (Qa a) (v1 x)
        ≤ (2 * δ * ∑ a : Fin m, C a * M a) * normSqVec (v1 x) := hsum
    _ ≤ ε * normSqVec (v1 x) := mul_le_mul_of_nonneg_right hscalar hv1
    _ ≤ ε * normSqVec (v2 x) := mul_le_mul_of_nonneg_left h12 hε

/-! ## Section 5: Perturbation Bounds for Standard Geometric Constraints -/

/-- Cauchy–Schwarz bound for linear constraints:
    `|⟨x, u'⟩ - ⟨x, u⟩| ≤ ‖u' - u‖ · ‖x‖`. -/
lemma abs_dot4_sub_le (x u u' : Fin 4 → ℝ) :
    |dot4 x u' - dot4 x u| ≤ Real.sqrt (normSq4 (u' - u)) * Real.sqrt (normSq4 x) := by
  have hlin : dot4 x u' - dot4 x u = dot4 x (u' - u) := by
    unfold dot4; simp only [Pi.sub_apply]; ring
  rw [hlin, ← Real.sqrt_mul (normSq4_nonneg (u' - u))]
  have hcs : (dot4 x (u' - u)) ^ 2 ≤ normSq4 (u' - u) * normSq4 x := by
    have h := dot4_sq_le x (u' - u)
    linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- Perturbation bound for a unit-ball contact constraint `g(x) = 1 - ‖x - P‖²`:
    `|(1 - ‖x - P'‖²) - (1 - ‖x - P‖²)| ≤ ‖P' - P‖ · (‖P' + P‖ + 2 ‖x‖)`. -/
lemma abs_contact_ball_sub_le (x P P' : Fin 4 → ℝ) :
    |(1 - distSq4 x P') - (1 - distSq4 x P)| ≤
      Real.sqrt (normSq4 (P' - P)) * (Real.sqrt (normSq4 (P' + P)) + 2 * Real.sqrt (normSq4 x)) := by
  have hexp : (1 - distSq4 x P') - (1 - distSq4 x P) =
      2 * dot4 x (P' - P) - dot4 (P' + P) (P' - P) := by
    unfold distSq4 dot4
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hexp]
  have h1 : |2 * dot4 x (P' - P)| ≤ 2 * (Real.sqrt (normSq4 (P' - P)) * Real.sqrt (normSq4 x)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs := abs_dot4_sub_le x 0 (P' - P)
    have hzero : dot4 x (0 : Fin 4 → ℝ) = 0 := by unfold dot4; simp
    have hsub : (P' - P) - (0 : Fin 4 → ℝ) = P' - P := sub_zero _
    rw [hzero, sub_zero, hsub] at hcs
    linarith
  have h2 : |dot4 (P' + P) (P' - P)| ≤
      Real.sqrt (normSq4 (P' - P)) * Real.sqrt (normSq4 (P' + P)) := by
    have hcs := abs_dot4_sub_le (P' + P) 0 (P' - P)
    have hzero : dot4 (P' + P) (0 : Fin 4 → ℝ) = 0 := by unfold dot4; simp
    have hsub : (P' - P) - (0 : Fin 4 → ℝ) = P' - P := sub_zero _
    rw [hzero, sub_zero, hsub] at hcs
    exact hcs
  have htri : |2 * dot4 x (P' - P) - dot4 (P' + P) (P' - P)| ≤
      |2 * dot4 x (P' - P)| + |dot4 (P' + P) (P' - P)| := abs_sub _ _
  linarith

end Borsuk4D
