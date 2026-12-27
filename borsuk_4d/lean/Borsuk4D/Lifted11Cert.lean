import Borsuk4D.PutinarCert

/-!
# `11 × 11` Lifted Direct-Diameter Refutation SDP Certificate Checker in `ℝ⁴`

This file provides a reusable, axiom-clean Lean 4 verification engine for the `11 × 11`
lifted direct-diameter refutation SDP on the lifted basis
`z11 x y = [1, x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃, ‖x‖², ‖y‖²]`, certifying `distSq4 x y ≤ M < 1`
directly (bypassing the Jung-ratio enclosing-ball obstruction) across continuous parameter boxes.

All quadratic form, LDLᵀ PSD, diagonal shift, and Gershgorin / row-sum perturbation primitives
are reused directly from `Borsuk4D.PutinarCert`.

## Main Definitions and Theorems
1. **11D Lifted Basis:** `z11`, `dot11`, `quadForm11`, `normSqVec_z11`, `normSqVec_z11_ge_one`.
2. **RLT & Target Matrices:** `rltMatrix`, `quadForm_rltMatrix`, `targetMatrix11`,
   `quadForm_targetMatrix11`.
3. **Exact Lifted Refutation Identity:** `lifted11_diam_le`, `lifted11_diam_lt_one`, and the
   pure matrix-entry wrapper `lifted11_diam_lt_one_of_matrix`.
4. **Continuous-Box Perturbation Theorems:** `lifted11_diam_le_perturbed`,
   `lifted11_diam_lt_one_perturbed` (symmetrized row-sum bound),
   `lifted11_diam_lt_one_perturbed_l1` (entrywise `ℓ₁` bound), and
   `lifted11_diam_lt_one_perturbed_rowSum` (row-sum bound for symmetric `μ`).
-/

namespace Borsuk4D

/-! ## Section 1: 11D Lifted Basis and Vector Norms -/

/-- Dot product in `ℝ¹¹`. -/
def dot11 (u v : Fin 11 → ℝ) : ℝ :=
  ∑ i : Fin 11, u i * v i

/-- `11 × 11` quadratic form on the lifted basis `z11`. -/
abbrev quadForm11 (Q : Fin 11 → Fin 11 → ℝ) (v : Fin 11 → ℝ) : ℝ :=
  quadForm Q v

/-- 11D lifted basis for pairs `(x, y) ∈ ℝ⁴ × ℝ⁴`:
    `[1, x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃, ‖x‖², ‖y‖²]`. -/
def z11 (x y : Fin 4 → ℝ) : Fin 11 → ℝ
  | 0  => 1
  | 1  => x 0
  | 2  => x 1
  | 3  => x 2
  | 4  => x 3
  | 5  => y 0
  | 6  => y 1
  | 7  => y 2
  | 8  => y 3
  | 9  => normSq4 x
  | 10 => normSq4 y

lemma z11_9_sub_normSq4 (x y : Fin 4 → ℝ) : z11 x y 9 - normSq4 x = 0 := by
  simp [z11]

lemma z11_10_sub_normSq4 (x y : Fin 4 → ℝ) : z11 x y 10 - normSq4 y = 0 := by
  simp [z11]

/-- Exact squared Euclidean norm of `z11 x y`:
    `‖z11 x y‖² = 1 + ‖x‖² + ‖y‖² + (‖x‖²)² + (‖y‖²)²`. -/
lemma normSqVec_z11 (x y : Fin 4 → ℝ) :
    normSqVec (z11 x y) =
      1 + normSq4 x + normSq4 y + (normSq4 x) ^ 2 + (normSq4 y) ^ 2 := by
  unfold normSqVec
  have h11 : ∑ i : Fin 11, (z11 x y i) ^ 2 =
      (z11 x y 0) ^ 2 + (z11 x y 1) ^ 2 + (z11 x y 2) ^ 2 + (z11 x y 3) ^ 2 + (z11 x y 4) ^ 2 +
      (z11 x y 5) ^ 2 + (z11 x y 6) ^ 2 + (z11 x y 7) ^ 2 + (z11 x y 8) ^ 2 +
      (z11 x y 9) ^ 2 + (z11 x y 10) ^ 2 := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [h11]
  simp only [z11, normSq4, dot4]
  ring

/-- Universal lower bound `1 ≤ ‖z11 x y‖²`. -/
lemma normSqVec_z11_ge_one (x y : Fin 4 → ℝ) : 1 ≤ normSqVec (z11 x y) := by
  rw [normSqVec_z11]
  nlinarith [normSq4_nonneg x, normSq4_nonneg y, sq_nonneg (normSq4 x), sq_nonneg (normSq4 y)]

/-! ## Section 2: RLT Matrix and Exact Target Matrix -/

/-- RLT matrix `R = ∑ₐ ∑_b μ_{a,b} (Lₐ ⊗ L_b)` with entries
    `Rᵢⱼ = ∑ₐ ∑_b μ_{a,b} L_{a,i} L_{b,j}`. -/
def rltMatrix {m : ℕ} (L : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (i j : Fin 11) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, μ a b * L a i * L b j

/-- Exact quadratic form evaluation of the RLT matrix:
    `vᵀ (rltMatrix L μ) v = ∑ₐ ∑_b μ_{a,b} (Lₐ · v) (L_b · v)`. -/
lemma quadForm_rltMatrix {m : ℕ} (L : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (v : Fin 11 → ℝ) :
    quadForm (rltMatrix L μ) v =
      ∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) v * dot11 (L b) v := by
  unfold quadForm rltMatrix dot11
  calc
    ∑ i : Fin 11, ∑ j : Fin 11, (∑ a : Fin m, ∑ b : Fin m, μ a b * L a i * L b j) * v i * v j
        = ∑ i : Fin 11, ∑ j : Fin 11, ∑ a : Fin m, ∑ b : Fin m,
            μ a b * (L a i * v i) * (L b j * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ i : Fin 11, ∑ a : Fin m, ∑ j : Fin 11, ∑ b : Fin m,
          μ a b * (L a i * v i) * (L b j * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a : Fin m, ∑ i : Fin 11, ∑ j : Fin 11, ∑ b : Fin m,
          μ a b * (L a i * v i) * (L b j * v j) := Finset.sum_comm
    _ = ∑ a : Fin m, ∑ i : Fin 11, ∑ b : Fin m, ∑ j : Fin 11,
          μ a b * (L a i * v i) * (L b j * v j) := by
          refine Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin 11, ∑ j : Fin 11,
          μ a b * (L a i * v i) * (L b j * v j) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : Fin m, ∑ b : Fin m,
          μ a b * (∑ i : Fin 11, L a i * v i) * (∑ j : Fin 11, L b j * v j) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Symmetry of `rltMatrix L μ` when `μ` is symmetric. -/
lemma rltMatrix_symm {m : ℕ} (L : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (hμ_symm : ∀ a b, μ a b = μ b a) (i j : Fin 11) :
    rltMatrix L μ i j = rltMatrix L μ j i := by
  unfold rltMatrix
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hμ_symm b a]
  ring

/-- Canonical symmetric `11 × 11` matrix representing
    `M - ‖x - y‖² - α_x (s_x - ‖x‖²) - α_y (s_y - ‖y‖²)` on `z11 x y`. -/
noncomputable def targetMatrix11 (M α_x α_y : ℝ) (i j : Fin 11) : ℝ :=
  match i.val, j.val with
  | 0, 0 => M
  | 0, 9 | 9, 0 => -(1 + α_x) / 2
  | 0, 10 | 10, 0 => -(1 + α_y) / 2
  | 1, 1 | 2, 2 | 3, 3 | 4, 4 => α_x
  | 5, 5 | 6, 6 | 7, 7 | 8, 8 => α_y
  | 1, 5 | 5, 1 | 2, 6 | 6, 2 | 3, 7 | 7, 3 | 4, 8 | 8, 4 => 1
  | _, _ => 0

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- Exact evaluation of `targetMatrix11` on `z11 x y`:
    `z11(x, y)ᵀ (targetMatrix11 M α_x α_y) z11(x, y) = M - distSq4 x y`. -/
lemma quadForm_targetMatrix11 (M α_x α_y : ℝ) (x y : Fin 4 → ℝ) :
    quadForm (targetMatrix11 M α_x α_y) (z11 x y) = M - distSq4 x y := by
  unfold quadForm
  rw [sum_fin11]
  have hr0 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 0 j * z11 x y 0 * z11 x y j =
      M - (1 + α_x) / 2 * normSq4 x - (1 + α_y) / 2 * normSq4 y := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr1 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 1 j * z11 x y 1 * z11 x y j =
      α_x * x 0 ^ 2 + x 0 * y 0 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr2 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 2 j * z11 x y 2 * z11 x y j =
      α_x * x 1 ^ 2 + x 1 * y 1 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr3 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 3 j * z11 x y 3 * z11 x y j =
      α_x * x 2 ^ 2 + x 2 * y 2 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr4 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 4 j * z11 x y 4 * z11 x y j =
      α_x * x 3 ^ 2 + x 3 * y 3 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr5 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 5 j * z11 x y 5 * z11 x y j =
      y 0 * x 0 + α_y * y 0 ^ 2 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr6 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 6 j * z11 x y 6 * z11 x y j =
      y 1 * x 1 + α_y * y 1 ^ 2 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr7 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 7 j * z11 x y 7 * z11 x y j =
      y 2 * x 2 + α_y * y 2 ^ 2 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr8 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 8 j * z11 x y 8 * z11 x y j =
      y 3 * x 3 + α_y * y 3 ^ 2 := by
    rw [sum_fin11]; simp [targetMatrix11, z11]; ring
  have hr9 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 9 j * z11 x y 9 * z11 x y j =
      -(1 + α_x) / 2 * normSq4 x := by
    rw [sum_fin11]; simp [targetMatrix11, z11]
  have hr10 : ∑ j : Fin 11, targetMatrix11 M α_x α_y 10 j * z11 x y 10 * z11 x y j =
      -(1 + α_y) / 2 * normSq4 y := by
    rw [sum_fin11]; simp [targetMatrix11, z11]
  rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10]
  unfold distSq4 normSq4 dot4
  ring

/-! ## Section 3: Exact Lifted Refutation Identity -/

/-- **Exact Lifted `11 × 11` Diameter Upper Bound:**
    If `M - ‖x - y‖² = zᵀ Q z + ∑ₐ ∑_b μ_{a,b} (Lₐ · z)(L_b · z) + α_x (s_x - ‖x‖²) + α_y (s_y - ‖y‖²)`
    with `Q = L_Q D_Q L_Qᵀ` (`d_Q ≥ 0`) and `μ ≥ 0`, then every `(x, y)` satisfying
    `∀ a, 0 ≤ Lₐ · z11(x, y)` satisfies `distSq4 x y ≤ M`. -/
theorem lifted11_diam_le {m : ℕ} (M α_x α_y : ℝ)
    (L : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = ldltMatrix L_Q d_Q i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hid : ∀ x y : Fin 4 → ℝ,
      M - distSq4 x y =
        quadForm Q (z11 x y) +
        (∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) (z11 x y) * dot11 (L b) (z11 x y)) +
        α_x * (z11 x y 9 - normSq4 x) +
        α_y * (z11 x y 10 - normSq4 y))
    (x y : Fin 4 → ℝ)
    (hL : ∀ a : Fin m, 0 ≤ dot11 (L a) (z11 x y)) :
    distSq4 x y ≤ M := by
  have hQ_nonneg : 0 ≤ quadForm Q (z11 x y) :=
    quadForm_nonneg_of_ldlt Q L_Q d_Q hQ hd (z11 x y)
  have hRLT_nonneg :
      0 ≤ ∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) (z11 x y) * dot11 (L b) (z11 x y) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hμ a b) (hL a)) (hL b)
  have hbase := hid x y
  rw [z11_9_sub_normSq4, z11_10_sub_normSq4] at hbase
  linarith

/-- **Exact Lifted `11 × 11` Direct-Diameter Refutation (`distSq4 x y < 1`):**
    Under the same hypotheses as `lifted11_diam_le` with `M < 1`, every feasible pair
    `(x, y)` satisfies `distSq4 x y ≤ M < 1`. -/
theorem lifted11_diam_lt_one {m : ℕ} (M α_x α_y : ℝ)
    (hM : M < 1)
    (L : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = ldltMatrix L_Q d_Q i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hid : ∀ x y : Fin 4 → ℝ,
      M - distSq4 x y =
        quadForm Q (z11 x y) +
        (∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) (z11 x y) * dot11 (L b) (z11 x y)) +
        α_x * (z11 x y 9 - normSq4 x) +
        α_y * (z11 x y 10 - normSq4 y))
    (x y : Fin 4 → ℝ)
    (hL : ∀ a : Fin m, 0 ≤ dot11 (L a) (z11 x y)) :
    distSq4 x y < 1 := by
  have hle : distSq4 x y ≤ M :=
    lifted11_diam_le M α_x α_y L μ Q L_Q d_Q hQ hd hμ hid x y hL
  linarith

/-- **Pure Matrix-Entry Lifted `11 × 11` Refutation Theorem:**
    Verifying the `11 × 11` matrix entry identity
    `targetMatrix11 M α_x α_y i j = Q i j + rltMatrix L μ i j`
    for all `i, j : Fin 11` directly certifies `distSq4 x y < 1`. -/
theorem lifted11_diam_lt_one_of_matrix {m : ℕ} (M α_x α_y : ℝ)
    (hM : M < 1)
    (L : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = ldltMatrix L_Q d_Q i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hmat : ∀ i j : Fin 11, targetMatrix11 M α_x α_y i j = Q i j + rltMatrix L μ i j)
    (x y : Fin 4 → ℝ)
    (hL : ∀ a : Fin m, 0 ≤ dot11 (L a) (z11 x y)) :
    distSq4 x y < 1 := by
  refine lifted11_diam_lt_one M α_x α_y hM L μ Q L_Q d_Q hQ hd hμ ?_ x y hL
  intro u v
  rw [z11_9_sub_normSq4, z11_10_sub_normSq4, mul_zero, mul_zero, add_zero, add_zero,
      ← quadForm_targetMatrix11 M α_x α_y u v, ← quadForm_rltMatrix L μ (z11 u v)]
  unfold quadForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hmat i j]
  ring

/-! ## Section 4: Continuous-Box Perturbation Theorems -/

/-- Quadratic form difference identity `vᵀ R v = vᵀ R' v - vᵀ (R' - R) v`. -/
private lemma quadForm_sub_matrix {n : ℕ} (A B : Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    quadForm (fun i j => A i j - B i j) v = quadForm A v - quadForm B v := by
  unfold quadForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **Continuous-Box Perturbation Theorem (Upper Bound `distSq4 x y ≤ M`):**
    If at the base configuration `L` we have `Q = diagShift (ldltMatrix L_Q d_Q) ε` (`d_Q ≥ 0`),
    and perturbing `L → L'` changes the RLT matrix `ΔR = rltMatrix L' μ - rltMatrix L μ` with
    symmetrized row-sum norm `≤ ε`, i.e.
      `∀ i : Fin 11, ∑ j : Fin 11, (|ΔR i j| + |ΔR j i|) / 2 ≤ ε`,
    then the exact same fixed certificate `(L_Q, d_Q, μ, α_x, α_y)` proves `distSq4 x y ≤ M`
    for EVERY `(x, y)` satisfying `∀ a, 0 ≤ dot11 (L' a) (z11 x y)`. -/
theorem lifted11_diam_le_perturbed {m : ℕ} (M α_x α_y ε : ℝ)
    (L L' : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = diagShift (ldltMatrix L_Q d_Q) ε i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hid : ∀ x y : Fin 4 → ℝ,
      M - distSq4 x y =
        quadForm Q (z11 x y) +
        (∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) (z11 x y) * dot11 (L b) (z11 x y)) +
        α_x * (z11 x y 9 - normSq4 x) +
        α_y * (z11 x y 10 - normSq4 y))
    (hΔR : ∀ i : Fin 11,
      ∑ j : Fin 11,
        (|rltMatrix L' μ i j - rltMatrix L μ i j| +
         |rltMatrix L' μ j i - rltMatrix L μ j i|) / 2 ≤ ε)
    (x y : Fin 4 → ℝ)
    (hL' : ∀ a : Fin m, 0 ≤ dot11 (L' a) (z11 x y)) :
    distSq4 x y ≤ M := by
  set z := z11 x y
  have hQ_lb : ε * normSqVec z ≤ quadForm Q z :=
    quadForm_ge_eps_normSqVec_of_ldlt Q L_Q d_Q ε hQ hd z
  have hRLT'_nonneg : 0 ≤ quadForm (rltMatrix L' μ) z := by
    rw [quadForm_rltMatrix]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hμ a b) (hL' a)) (hL' b)
  have hΔR_ub :
      quadForm (fun i j => rltMatrix L' μ i j - rltMatrix L μ i j) z ≤ ε * normSqVec z :=
    quadForm_le_rowSum_mul_normSqVec (fun i j => rltMatrix L' μ i j - rltMatrix L μ i j) ε hΔR z
  have hsub :
      quadForm (fun i j => rltMatrix L' μ i j - rltMatrix L μ i j) z =
        quadForm (rltMatrix L' μ) z - quadForm (rltMatrix L μ) z :=
    quadForm_sub_matrix (rltMatrix L' μ) (rltMatrix L μ) z
  have hbase := hid x y
  rw [z11_9_sub_normSq4, z11_10_sub_normSq4, ← quadForm_rltMatrix L μ (z11 x y)] at hbase
  linarith

/-- **Continuous-Box Perturbation Theorem (`distSq4 x y < 1`):**
    Under the hypotheses of `lifted11_diam_le_perturbed` with `M < 1`, the fixed certificate
    proves `distSq4 x y < 1` for every `(x, y)` feasible for the perturbed constraints `L'`. -/
theorem lifted11_diam_lt_one_perturbed {m : ℕ} (M α_x α_y ε : ℝ)
    (hM : M < 1)
    (L L' : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = diagShift (ldltMatrix L_Q d_Q) ε i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hid : ∀ x y : Fin 4 → ℝ,
      M - distSq4 x y =
        quadForm Q (z11 x y) +
        (∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) (z11 x y) * dot11 (L b) (z11 x y)) +
        α_x * (z11 x y 9 - normSq4 x) +
        α_y * (z11 x y 10 - normSq4 y))
    (hΔR : ∀ i : Fin 11,
      ∑ j : Fin 11,
        (|rltMatrix L' μ i j - rltMatrix L μ i j| +
         |rltMatrix L' μ j i - rltMatrix L μ j i|) / 2 ≤ ε)
    (x y : Fin 4 → ℝ)
    (hL' : ∀ a : Fin m, 0 ≤ dot11 (L' a) (z11 x y)) :
    distSq4 x y < 1 := by
  have hle : distSq4 x y ≤ M :=
    lifted11_diam_le_perturbed M α_x α_y ε L L' μ Q L_Q d_Q hQ hd hμ hid hΔR x y hL'
  linarith

/-- **Continuous-Box Perturbation Theorem (Symmetric Row-Sum Bound):**
    When `μ` is symmetric (`μ a b = μ b a`), `ΔR` is symmetric, so the standard row-sum bound
    `∀ i, ∑ j, |ΔR i j| ≤ ε` directly certifies `distSq4 x y < 1`. -/
theorem lifted11_diam_lt_one_perturbed_rowSum {m : ℕ} (M α_x α_y ε : ℝ)
    (hM : M < 1)
    (L L' : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = diagShift (ldltMatrix L_Q d_Q) ε i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hμ_symm : ∀ a b, μ a b = μ b a)
    (hid : ∀ x y : Fin 4 → ℝ,
      M - distSq4 x y =
        quadForm Q (z11 x y) +
        (∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) (z11 x y) * dot11 (L b) (z11 x y)) +
        α_x * (z11 x y 9 - normSq4 x) +
        α_y * (z11 x y 10 - normSq4 y))
    (hΔR : ∀ i : Fin 11, ∑ j : Fin 11, |rltMatrix L' μ i j - rltMatrix L μ i j| ≤ ε)
    (x y : Fin 4 → ℝ)
    (hL' : ∀ a : Fin m, 0 ≤ dot11 (L' a) (z11 x y)) :
    distSq4 x y < 1 := by
  refine lifted11_diam_lt_one_perturbed M α_x α_y ε hM L L' μ Q L_Q d_Q hQ hd hμ hid ?_ x y hL'
  intro i
  have hEq :
      ∑ j : Fin 11,
        (|rltMatrix L' μ i j - rltMatrix L μ i j| +
         |rltMatrix L' μ j i - rltMatrix L μ j i|) / 2 =
      ∑ j : Fin 11, |rltMatrix L' μ i j - rltMatrix L μ i j| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rltMatrix_symm L' μ hμ_symm j i, rltMatrix_symm L μ hμ_symm j i]
    ring
  rw [hEq]
  exact hΔR i

/-- **Continuous-Box Perturbation Theorem (Entrywise `ℓ₁` Bound):**
    A single scalar entrywise `ℓ₁` bound `∑ i, ∑ j, |ΔR i j| ≤ ε` implies the symmetrized
    row-sum bound for every row `i` and therefore certifies `distSq4 x y < 1` across the box. -/
theorem lifted11_diam_lt_one_perturbed_l1 {m : ℕ} (M α_x α_y ε : ℝ)
    (hM : M < 1)
    (L L' : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = diagShift (ldltMatrix L_Q d_Q) ε i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hid : ∀ x y : Fin 4 → ℝ,
      M - distSq4 x y =
        quadForm Q (z11 x y) +
        (∑ a : Fin m, ∑ b : Fin m, μ a b * dot11 (L a) (z11 x y) * dot11 (L b) (z11 x y)) +
        α_x * (z11 x y 9 - normSq4 x) +
        α_y * (z11 x y 10 - normSq4 y))
    (hΔR : ∑ i : Fin 11, ∑ j : Fin 11, |rltMatrix L' μ i j - rltMatrix L μ i j| ≤ ε)
    (x y : Fin 4 → ℝ)
    (hL' : ∀ a : Fin m, 0 ≤ dot11 (L' a) (z11 x y)) :
    distSq4 x y < 1 := by
  refine lifted11_diam_lt_one_perturbed M α_x α_y ε hM L L' μ Q L_Q d_Q hQ hd hμ hid ?_ x y hL'
  intro i
  have hrow : ∑ j : Fin 11, |rltMatrix L' μ i j - rltMatrix L μ i j| ≤
      ∑ k : Fin 11, ∑ j : Fin 11, |rltMatrix L' μ k j - rltMatrix L μ k j| :=
    Finset.single_le_sum
      (f := fun k : Fin 11 => ∑ j : Fin 11, |rltMatrix L' μ k j - rltMatrix L μ k j|)
      (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hcol : ∑ j : Fin 11, |rltMatrix L' μ j i - rltMatrix L μ j i| ≤
      ∑ k : Fin 11, ∑ j : Fin 11, |rltMatrix L' μ k j - rltMatrix L μ k j| := by
    calc
      ∑ j : Fin 11, |rltMatrix L' μ j i - rltMatrix L μ j i|
          ≤ ∑ j : Fin 11, ∑ k : Fin 11, |rltMatrix L' μ j k - rltMatrix L μ j k| :=
            Finset.sum_le_sum fun j _ =>
              Finset.single_le_sum
                (f := fun k : Fin 11 => |rltMatrix L' μ j k - rltMatrix L μ j k|)
                (fun k _ => abs_nonneg _)
                (Finset.mem_univ i)
      _ = ∑ k : Fin 11, ∑ j : Fin 11, |rltMatrix L' μ k j - rltMatrix L μ k j| := rfl
  have hsplit :
      ∑ j : Fin 11,
        (|rltMatrix L' μ i j - rltMatrix L μ i j| +
         |rltMatrix L' μ j i - rltMatrix L μ j i|) / 2 =
      ((∑ j : Fin 11, |rltMatrix L' μ i j - rltMatrix L μ i j|) +
       (∑ j : Fin 11, |rltMatrix L' μ j i - rltMatrix L μ j i|)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  rw [hsplit]
  linarith

/-- **Pure Matrix-Entry Continuous-Box Perturbation Theorem (`distSq4 x y < 1`):**
    Combines the `11 × 11` base matrix identity `targetMatrix11 M α_x α_y = Q + rltMatrix L μ`
    with the symmetrized row-sum perturbation bound to certify `distSq4 x y < 1` across the box. -/
theorem lifted11_diam_lt_one_of_matrix_perturbed {m : ℕ} (M α_x α_y ε : ℝ)
    (hM : M < 1)
    (L L' : Fin m → Fin 11 → ℝ) (μ : Fin m → Fin m → ℝ)
    (Q L_Q : Fin 11 → Fin 11 → ℝ) (d_Q : Fin 11 → ℝ)
    (hQ : ∀ i j, Q i j = diagShift (ldltMatrix L_Q d_Q) ε i j)
    (hd : ∀ k, 0 ≤ d_Q k)
    (hμ : ∀ a b, 0 ≤ μ a b)
    (hmat : ∀ i j : Fin 11, targetMatrix11 M α_x α_y i j = Q i j + rltMatrix L μ i j)
    (hΔR : ∀ i : Fin 11,
      ∑ j : Fin 11,
        (|rltMatrix L' μ i j - rltMatrix L μ i j| +
         |rltMatrix L' μ j i - rltMatrix L μ j i|) / 2 ≤ ε)
    (x y : Fin 4 → ℝ)
    (hL' : ∀ a : Fin m, 0 ≤ dot11 (L' a) (z11 x y)) :
    distSq4 x y < 1 := by
  refine lifted11_diam_lt_one_perturbed M α_x α_y ε hM L L' μ Q L_Q d_Q hQ hd hμ ?_ hΔR x y hL'
  intro u v
  rw [z11_9_sub_normSq4, z11_10_sub_normSq4, mul_zero, mul_zero, add_zero, add_zero,
      ← quadForm_targetMatrix11 M α_x α_y u v, ← quadForm_rltMatrix L μ (z11 u v)]
  unfold quadForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hmat i j]
  ring

end Borsuk4D
