module

public import BanaszczykTransference.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
set_option autoImplicit false

namespace BanaszczykTransference

open scoped BigOperators Matrix

/-! ### 1. Quadratic norm expansion in an obtuse superbase -/

namespace ObtuseSuperbase

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (S : ObtuseSuperbase B)

/-- Every subset sum of superbase vectors lies in the lattice `Λ = B ℤ^n`. -/
lemma subset_sum_eq_latticePoint (U : Finset (Fin (n + 1))) :
    ∃ z : Fin n → ℤ, ∑ i ∈ U, S.v i = latticePoint B z := by
  let z : Fin n → ℤ := fun j => (if j.succ ∈ U then 1 else 0) - (if (0 : Fin (n + 1)) ∈ U then 1 else 0)
  refine ⟨z, ?_⟩
  rw [latticePoint_eq_sum]
  have hv0 : S.v 0 = -(∑ j : Fin n, basisVec B j) := by
    have hsum := S.sum_zero
    rw [Fin.sum_univ_succ] at hsum
    have hsucc : ∑ j : Fin n, S.v j.succ = ∑ j : Fin n, basisVec B j :=
      Finset.sum_congr rfl fun j _ => S.basis_eq j
    rw [hsucc] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hsplit : ∑ i ∈ U, S.v i =
      (if (0 : Fin (n + 1)) ∈ U then S.v 0 else 0) +
      ∑ j : Fin n, if j.succ ∈ U then basisVec B j else 0 := by
    have h1 : ∑ i ∈ U, S.v i = ∑ i : Fin (n + 1), if i ∈ U then S.v i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [S.basis_eq j]
  rw [hsplit, hv0]
  have hneg : (if (0 : Fin (n + 1)) ∈ U then -(∑ j : Fin n, basisVec B j) else 0) =
      ∑ j : Fin n, -(if (0 : Fin (n + 1)) ∈ U then basisVec B j else 0) := by
    by_cases h0 : (0 : Fin (n + 1)) ∈ U
    · simp [h0]
    · simp [h0]
  rw [hneg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : (0 : Fin (n + 1)) ∈ U <;> by_cases hj : j.succ ∈ U <;>
    simp [z, h0, hj, sub_eq_add_neg, add_comm]

/-- Any integer linear combination `∑ i, m_i v_i` lies in the lattice `Λ = B ℤ^n`. -/
lemma int_sum_eq_latticePoint (m : Fin (n + 1) → ℤ) :
    ∃ z : Fin n → ℤ, ∑ i : Fin (n + 1), (m i : ℝ) • S.v i = latticePoint B z := by
  refine ⟨fun j => m j.succ - m 0, ?_⟩
  rw [latticePoint_eq_sum, Fin.sum_univ_succ]
  have hv0 : S.v 0 = -(∑ j : Fin n, basisVec B j) := by
    have hsum := S.sum_zero
    rw [Fin.sum_univ_succ] at hsum
    have hsucc : ∑ j : Fin n, S.v j.succ = ∑ j : Fin n, basisVec B j :=
      Finset.sum_congr rfl fun j _ => S.basis_eq j
    rw [hsucc] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  rw [hv0, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  have hsucc : ∑ j : Fin n, (m j.succ : ℝ) • S.v j.succ =
      ∑ j : Fin n, (m j.succ : ℝ) • basisVec B j :=
    Finset.sum_congr rfl fun j _ => by rw [S.basis_eq j]
  rw [hsucc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_sub, sub_smul, sub_eq_add_neg, add_comm]

/-- Quadratic norm expansion in an obtuse superbase:
`‖∑_i φ_i v_i‖² = ∑_{i < j} p_{ij} (φ_i - φ_j)²`. -/
theorem sqNorm_sum_smul_v (φ : Fin (n + 1) → ℝ) :
    sqNorm (∑ i : Fin (n + 1), φ i • S.v i) =
      ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * (φ p.1 - φ p.2) ^ 2 := by
  have h1 : sqNorm (∑ i : Fin (n + 1), φ i • S.v i) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (φ i * φ j) * dot (S.v i) (S.v j) := by
    rw [← dot_self_eq_sqNorm, dot_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dot_smul_left, dot_smul_right]
    ring
  have h2 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (φ i * φ j) * dot (S.v i) (S.v j) =
      ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, S.conorm i j * (φ i ^ 2 - φ i * φ j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dot_self_eq_sqNorm,
      S.sqNorm_v_eq_sum_conorm i, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold conorm
    ring
  let g : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun i j => if i = j then 0 else S.conorm i j * (φ i - φ j) ^ 2
  have h3 : 2 * ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), g i j := by
    have hup : ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
        ∑ p ∈ upperPairs (n + 1), g p.1 p.2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
      simp [g, hne]
    rw [hup]
    exact two_mul_sum_upperPairs g
      (fun i j => by
        by_cases h : i = j
        · subst h; simp [g]
        · have h' : j ≠ i := Ne.symm h
          simp only [g, h, h', ↓reduceIte, S.conorm_symm]
          ring)
      (fun i => by simp [g])
  have h4 : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), g i j =
      2 * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, S.conorm i j * (φ i ^ 2 - φ i * φ j) := by
    have hswap : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i = j then (0 : ℝ) else S.conorm i j * (φ i ^ 2 - φ i * φ j)) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (if i = j then (0 : ℝ) else S.conorm i j * (φ j ^ 2 - φ i * φ j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp only [h, h', ↓reduceIte, S.conorm_symm]
        ring
    have hsum_er : ∀ i : Fin (n + 1),
        ∑ j ∈ Finset.univ.erase i, S.conorm i j * (φ i ^ 2 - φ i * φ j) =
        ∑ j : Fin (n + 1), if i = j then 0 else S.conorm i j * (φ i ^ 2 - φ i * φ j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hne]
    simp_rw [hsum_er]
    have h2x : 2 * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i = j then (0 : ℝ) else S.conorm i j * (φ i ^ 2 - φ i * φ j)) =
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i = j then (0 : ℝ) else S.conorm i j * (φ i ^ 2 - φ i * φ j))) +
        (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (if i = j then (0 : ℝ) else S.conorm i j * (φ j ^ 2 - φ i * φ j))) := by
      rw [← hswap]; ring
    rw [h2x, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp [g]
    · simp only [g, h, ↓reduceIte]; ring
  linarith

/-- Any target `t : Fin n → ℝ` translates by a lattice point to `∑ i, φ i • S.v i`
with `φ 0 = 0` and `∀ i, 0 ≤ φ i ∧ φ i < 1`. -/
lemma exists_unit_rep (hB : IsUnit B.det) (t : Fin n → ℝ) :
    ∃ (φ : Fin (n + 1) → ℝ) (z : Fin n → ℤ),
      (∀ i, 0 ≤ φ i ∧ φ i < 1) ∧ t - latticePoint B z = ∑ i : Fin (n + 1), φ i • S.v i := by
  let x : Fin n → ℝ := B⁻¹.mulVec t
  let z : Fin n → ℤ := fun j => ⌊x j⌋
  let φ : Fin (n + 1) → ℝ := Fin.cons 0 (fun j => x j - (z j : ℝ))
  refine ⟨φ, z, fun i => ?_, ?_⟩
  · refine Fin.cases ?_ ?_ i
    · simp [φ]
    · intro j
      simp only [φ, Fin.cons_succ]
      exact ⟨sub_nonneg.mpr (Int.floor_le (x j)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x j))⟩
  · rw [Fin.sum_univ_succ]
    simp only [φ, Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ]
    have hsucc : ∑ j : Fin n, (x j - (z j : ℝ)) • S.v j.succ =
        ∑ j : Fin n, (x j - (z j : ℝ)) • basisVec B j :=
      Finset.sum_congr rfl fun j _ => by rw [S.basis_eq j]
    rw [hsucc]
    have hvec : B.mulVec (x - intCastVec z) = ∑ j : Fin n, (x j - (z j : ℝ)) • basisVec B j := by
      funext i
      simp [Matrix.mulVec, dotProduct, intCastVec, basisVec, Finset.sum_apply, mul_comm]
    rw [← hvec, Matrix.mulVec_sub]
    have hBx : B.mulVec x = t := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
    rw [hBx, latticePoint]

/-! ### 2. Finite circular-cut rounding identity and Theorem 1 -/

/-- The `k`-th circular gap weight associated to a sorted tuple `y : Fin (n + 1) → ℝ`. -/
def circularGap {m : ℕ} (y : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  if h : k.val < m then y ⟨k.val + 1, by omega⟩ - y k else 1 + y 0 - y k

lemma circularGap_nonneg {m : ℕ} {y : Fin (m + 1) → ℝ} (hmono : Monotone y)
    (hy0 : ∀ k, 0 ≤ y k) (hy1 : ∀ k, y k < 1) (k : Fin (m + 1)) :
    0 ≤ circularGap y k := by
  unfold circularGap
  split_ifs with h
  · have hle : k ≤ ⟨k.val + 1, by omega⟩ := by
      change k.val ≤ k.val + 1; omega
    linarith [hmono hle]
  · linarith [hy0 0, hy1 k]

/-- Partial sum of circular gaps over `[a, b)` telescopes to `y b - y a`. -/
lemma sum_circularGap_Ico {m : ℕ} (y : Fin (m + 1) → ℝ) {a b : Fin (m + 1)} (hab : a ≤ b) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k < b), circularGap y k =
      y b - y a := by
  have hrec : ∀ d : ℕ, ∀ (ha : a.val + d ≤ m),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k.val < a.val + d),
        circularGap y k = y ⟨a.val + d, by omega⟩ - y a := by
    intro d
    induction d with
    | zero =>
      intro _
      have hempty : Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k.val < a.val + 0) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        intro h
        exact h
      rw [hempty, Finset.sum_empty]
      have heq : (⟨a.val + 0, by omega⟩ : Fin (m + 1)) = a := by ext; simp
      rw [heq, sub_self]
    | succ d ih =>
      intro ha
      let c : Fin (m + 1) := ⟨a.val + d, by omega⟩
      have hlt : c.val < m := by dsimp [c]; omega
      have hsplit :
          Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k.val < a.val + (d + 1)) =
          insert c (Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k.val < a.val + d)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c]
        constructor
        · intro ⟨h1, h2⟩
          by_cases heq : k.val = a.val + d
          · exact Or.inl heq
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (heq | ⟨h1, h2⟩)
          · exact ⟨by change a.val ≤ k.val; omega, by omega⟩
          · exact ⟨h1, by omega⟩
      have hcnot : c ∉ Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k.val < a.val + d) := by
        simp [c]
      rw [hsplit, Finset.sum_insert hcnot, ih (by omega)]
      unfold circularGap
      rw [dite_eq_left hlt]
      have hc1 : (⟨c.val + 1, by omega⟩ : Fin (m + 1)) = ⟨a.val + (d + 1), by omega⟩ := by
        ext; dsimp [c]; omega
      rw [hc1]
      ring
  have hbd : b.val ≤ m := Nat.lt_succ_iff.mp b.isLt
  have hd : a.val + (b.val - a.val) ≤ m := by
    have : a.val ≤ b.val := hab
    omega
  have h := hrec (b.val - a.val) hd
  have hfilt : Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k < b) =
      Finset.univ.filter (fun k : Fin (m + 1) => a ≤ k ∧ k.val < a.val + (b.val - a.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hab' : a.val ≤ b.val := hab
    constructor <;> intro ⟨h1, h2⟩
    · exact ⟨h1, by have hkb : k.val < b.val := Fin.lt_def.mp h2; omega⟩
    · exact ⟨h1, Fin.lt_def.mpr (by omega)⟩
  have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := by
    ext
    dsimp
    have : a.val ≤ b.val := hab
    omega
  rw [hfilt, h, hb_eq]

/-- Total sum of circular gaps equals `1`. -/
lemma sum_circularGap_eq_one {m : ℕ} (y : Fin (m + 1) → ℝ) :
    ∑ k : Fin (m + 1), circularGap y k = 1 := by
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have herase : Finset.univ.erase last =
      Finset.univ.filter (fun k : Fin (m + 1) => (0 : Fin (m + 1)) ≤ k ∧ k < last) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, Fin.zero_le,
      true_and, Fin.lt_def, last]
    constructor
    · intro hne
      have hk : k.val ≠ m := fun h => hne (Fin.ext h)
      omega
    · intro hlt heq
      have := congr_arg Fin.val heq
      dsimp at this
      omega
  rw [herase, sum_circularGap_Ico y (Fin.zero_le last)]
  unfold circularGap
  have hnot : ¬ (last.val < m) := by dsimp [last]; omega
  rw [dite_eq_right hnot]
  ring

/-- Core 1D circular-cut pairwise identity: for `a < b` in a sorted tuple `y`,
`∑_k gap(k) * ((y_a - 1_{k < a}) - (y_b - 1_{k < b}))² = (y_b - y_a) (1 - (y_b - y_a))`. -/
lemma sum_circularGap_pair_sq {m : ℕ} (y : Fin (m + 1) → ℝ) {a b : Fin (m + 1)} (hab : a < b) :
    ∑ k : Fin (m + 1), circularGap y k *
        ((y a - if k < a then (1 : ℝ) else 0) - (y b - if k < b then (1 : ℝ) else 0)) ^ 2 =
      (y b - y a) * (1 - (y b - y a)) := by
  let A : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => a ≤ k ∧ k < b)
  let d : ℝ := y b - y a
  have hA : ∑ k ∈ A, circularGap y k = d := sum_circularGap_Ico y (le_of_lt hab)
  have hAc : ∑ k ∈ Aᶜ, circularGap y k = 1 - d := by
    have htot := sum_circularGap_eq_one y
    rw [← Finset.sum_add_sum_compl A] at htot
    linarith
  rw [← Finset.sum_add_sum_compl A]
  have h1 : ∑ k ∈ A, circularGap y k *
      ((y a - if k < a then (1 : ℝ) else 0) - (y b - if k < b then (1 : ℝ) else 0)) ^ 2 =
      (∑ k ∈ A, circularGap y k) * (1 - d) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hna : ¬ (k < a) := not_lt.mpr hk.1
    have hkb : k < b := hk.2
    simp only [hna, hkb, ↓reduceIte]
    dsimp [d]
    ring
  have h2 : ∑ k ∈ Aᶜ, circularGap y k *
      ((y a - if k < a then (1 : ℝ) else 0) - (y b - if k < b then (1 : ℝ) else 0)) ^ 2 =
      (∑ k ∈ Aᶜ, circularGap y k) * d ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
      not_le, not_lt] at hk
    rcases hk with hka | hbk
    · have hkb : k < b := lt_trans hka hab
      simp only [hka, hkb, ↓reduceIte]
      dsimp [d]
      ring
    · have hna : ¬ (k < a) := not_lt.mpr (le_trans (le_of_lt hab) hbk)
      have hnb : ¬ (k < b) := not_lt.mpr hbk
      simp only [hna, hnb, ↓reduceIte]
      dsimp [d]
      ring
  rw [h1, h2, hA, hAc]
  ring

/-- The `k`-th circular threshold cut vector for phase vector `φ : Fin (n + 1) → ℝ`. -/
noncomputable def circularCutVec (φ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : Fin n → ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k < (Tuple.sort φ).symm i), S.v i

/-- Exact finite circular-cut rounding identity (Theorem 1 core):
for any `φ : Fin (n + 1) → ℝ`, the `circularGap`-weighted average of `‖t(φ) - v_k‖²`
over the `n + 1` threshold cuts `v_k ∈ Λ` equals `∑_{i < j} p_{ij} |φ_i - φ_j| (1 - |φ_i - φ_j|)`. -/
theorem circularCut_identity (φ : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), circularGap (φ ∘ Tuple.sort φ) k *
        sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) =
      ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) := by
  let σ : Equiv.Perm (Fin (n + 1)) := Tuple.sort φ
  let y : Fin (n + 1) → ℝ := φ ∘ σ
  have hmono : Monotone y := Tuple.monotone_sort φ
  have hdiff : ∀ k : Fin (n + 1),
      (∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k =
        ∑ i : Fin (n + 1), (φ i - if k < σ.symm i then (1 : ℝ) else 0) • S.v i := by
    intro k
    unfold circularCutVec
    have hcut : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => k < σ.symm i), S.v i =
        ∑ i : Fin (n + 1), (if k < σ.symm i then (1 : ℝ) else 0) • S.v i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hcut, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_smul]
  calc ∑ k : Fin (n + 1), circularGap y k *
          sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k)
      = ∑ k : Fin (n + 1), circularGap y k *
          ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 *
            ((φ p.1 - if k < σ.symm p.1 then (1 : ℝ) else 0) -
             (φ p.2 - if k < σ.symm p.2 then (1 : ℝ) else 0)) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hdiff k, S.sqNorm_sum_smul_v]
    _ = ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 *
          ∑ k : Fin (n + 1), circularGap y k *
            ((φ p.1 - if k < σ.symm p.1 then (1 : ℝ) else 0) -
             (φ p.2 - if k < σ.symm p.2 then (1 : ℝ) else 0)) ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [mul_assoc]
        congr 1
        have hne : p.1 ≠ p.2 := ne_of_lt (mem_upperPairs.mp hp)
        let a : Fin (n + 1) := σ.symm p.1
        let b : Fin (n + 1) := σ.symm p.2
        have hab_ne : a ≠ b := fun h => hne (σ.symm.injective h)
        have hya : y a = φ p.1 := by simp [y, a]
        have hyb : y b = φ p.2 := by simp [y, b]
        rcases lt_or_gt_of_ne hab_ne with hab | hba
        · have hle : y a ≤ y b := hmono (le_of_lt hab)
          have habs : |φ p.1 - φ p.2| = y b - y a := by
            rw [← hya, ← hyb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          rw [habs, ← sum_circularGap_pair_sq y hab]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hya, hyb]
        · have hle : y b ≤ y a := hmono (le_of_lt hba)
          have habs : |φ p.1 - φ p.2| = y a - y b := by
            rw [← hya, ← hyb, abs_of_nonneg (sub_nonneg.mpr hle)]
          rw [habs, ← sum_circularGap_pair_sq y hba]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hya, hyb]
          ring

/-- Deterministic circular-cut rounding witness: among the `n + 1` threshold cuts `v_k ∈ Λ`,
at least one satisfies `‖t(φ) - v_k‖² ≤ S(Λ) / 4`. -/
theorem exists_circularCut_le (φ : Fin (n + 1) → ℝ) (hφ : ∀ i, 0 ≤ φ i ∧ φ i < 1) :
    ∃ k : Fin (n + 1),
      sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) ≤ S.totalConorm / 4 := by
  let σ := Tuple.sort φ
  let y := φ ∘ σ
  have hmono : Monotone y := Tuple.monotone_sort φ
  have hy0 : ∀ k, 0 ≤ y k := fun k => (hφ (σ k)).1
  have hy1 : ∀ k, y k < 1 := fun k => (hφ (σ k)).2
  have hgapNN : ∀ k, 0 ≤ circularGap y k := circularGap_nonneg hmono hy0 hy1
  have hgapSum : ∑ k : Fin (n + 1), circularGap y k = 1 := sum_circularGap_eq_one y
  have havg : ∑ k : Fin (n + 1), circularGap y k *
      sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) ≤ S.totalConorm / 4 := by
    rw [S.circularCut_identity φ]
    unfold totalConorm
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
    have hq : |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (|φ p.1 - φ p.2| - 1 / 2)]
    rw [mul_assoc, div_eq_mul_inv]
    calc S.conorm p.1 p.2 * (|φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|))
        ≤ S.conorm p.1 p.2 * (1 / 4) := mul_le_mul_of_nonneg_left hq hnn
      _ = S.conorm p.1 p.2 * (4 : ℝ)⁻¹ := by ring
  by_contra hnot
  push Not at hnot
  have hgt : S.totalConorm / 4 < ∑ k : Fin (n + 1), circularGap y k *
      sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) := by
    have hne_zero : ∃ k : Fin (n + 1), 0 < circularGap y k := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ k : Fin (n + 1), circularGap y k = 0 :=
        Finset.sum_eq_zero fun k _ => le_antisymm (hall0 k) (hgapNN k)
      linarith
    obtain ⟨k0, hk0⟩ := hne_zero
    have hstrict : ∑ k : Fin (n + 1), circularGap y k * (S.totalConorm / 4) <
        ∑ k : Fin (n + 1), circularGap y k *
          sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) := by
      refine Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (le_of_lt (hnot k)) (hgapNN k))
        ⟨k0, Finset.mem_univ k0, mul_lt_mul_of_pos_left (hnot k0) hk0⟩
    rw [← Finset.sum_mul, hgapSum, one_mul] at hstrict
    exact hstrict
  linarith

/-- **Theorem 1A (Circular-Cut Covering Radius Bound):**
For every `n`-dimensional lattice `Λ` with an obtuse superbase `S`, `μ(Λ)² ≤ S(Λ) / 4`. -/
theorem coveringRadiusSq_le_totalConorm_div_four (hB : IsUnit B.det) :
    coveringRadiusSq B ≤ S.totalConorm / 4 := by
  rw [coveringRadiusSq_le_iff hB]
  intro t
  obtain ⟨φ, z, hφ, hrep⟩ := S.exists_unit_rep hB t
  have hper : distSqToLattice B t = distSqToLattice B (∑ i : Fin (n + 1), φ i • S.v i) := by
    rw [← hrep, distSqToLattice_sub_latticePoint]
  rw [hper]
  obtain ⟨k, hk⟩ := S.exists_circularCut_le φ hφ
  obtain ⟨w, hw⟩ := S.subset_sum_eq_latticePoint
    (Finset.univ.filter (fun i : Fin (n + 1) => k < (Tuple.sort φ).symm i))
  calc distSqToLattice B (∑ i : Fin (n + 1), φ i • S.v i)
      ≤ sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - latticePoint B w) :=
        distSqToLattice_le B _ w
    _ = sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) := by
        rw [← hw]; rfl
    _ ≤ S.totalConorm / 4 := hk

/-- **Theorem 1B (Exact Bipartite Characterization of Covering-Radius Equality):**
`μ(Λ)² = S(Λ) / 4` if and only if the support graph `H(Λ)` is bipartite. -/
theorem coveringRadiusSq_eq_iff_bipartite (hB : IsUnit B.det) :
    coveringRadiusSq B = S.totalConorm / 4 ↔
      ∃ c : Fin (n + 1) → Bool, ∀ i j : Fin (n + 1), 0 < S.conorm i j → c i ≠ c j := by
  constructor
  · intro heq
    obtain ⟨t0, ht0⟩ := exists_deep_hole hB
    obtain ⟨φ, z, hφ, hrep⟩ := S.exists_unit_rep hB t0
    have hdist : distSqToLattice B (∑ i : Fin (n + 1), φ i • S.v i) = S.totalConorm / 4 := by
      rw [← hrep, distSqToLattice_sub_latticePoint, ht0, heq]
    let σ := Tuple.sort φ
    let y := φ ∘ σ
    have hgapNN : ∀ k, 0 ≤ circularGap y k :=
      circularGap_nonneg (Tuple.monotone_sort φ) (fun k => (hφ (σ k)).1) (fun k => (hφ (σ k)).2)
    have hgapSum : ∑ k : Fin (n + 1), circularGap y k = 1 := sum_circularGap_eq_one y
    have hlow : S.totalConorm / 4 ≤
        ∑ p ∈ upperPairs (n + 1), S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) := by
      rw [← S.circularCut_identity φ]
      calc S.totalConorm / 4
          = (∑ k : Fin (n + 1), circularGap y k) * (S.totalConorm / 4) := by rw [hgapSum, one_mul]
        _ = ∑ k : Fin (n + 1), circularGap y k * (S.totalConorm / 4) := Finset.sum_mul _ _ _
        _ ≤ ∑ k : Fin (n + 1), circularGap y k *
              sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hgapNN k)
            obtain ⟨w, hw⟩ := S.subset_sum_eq_latticePoint
              (Finset.univ.filter (fun i : Fin (n + 1) => k < σ.symm i))
            rw [← hdist]
            have hle := distSqToLattice_le B (∑ i : Fin (n + 1), φ i • S.v i) w
            simpa [circularCutVec, σ, hw] using hle
    have hterm_le : ∀ p ∈ upperPairs (n + 1),
        S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) ≤ S.conorm p.1 p.2 / 4 := by
      intro p hp
      have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
      have hq : |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (|φ p.1 - φ p.2| - 1 / 2)]
      nlinarith
    have hsum_eq : ∑ p ∈ upperPairs (n + 1),
        (S.conorm p.1 p.2 / 4 - S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      change S.totalConorm / 4 - _ = 0
      have hup : ∑ p ∈ upperPairs (n + 1),
          S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) ≤ S.totalConorm / 4 := by
        unfold totalConorm
        rw [Finset.sum_div]
        exact Finset.sum_le_sum hterm_le
      linarith
    have hterm_zero : ∀ p ∈ upperPairs (n + 1),
        S.conorm p.1 p.2 / 4 - S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p hp => sub_nonneg.mpr (hterm_le p hp)).mp hsum_eq
    refine ⟨fun i => decide (φ i < 1 / 2), fun i j hpos => ?_⟩
    have hne : i ≠ j := by
      rintro rfl
      unfold conorm at hpos
      rw [dot_self_eq_sqNorm] at hpos
      linarith [sqNorm_nonneg (S.v i)]
    have habs_half : |φ i - φ j| = 1 / 2 := by
      have hpair : ∀ a b : Fin (n + 1), a < b → 0 < S.conorm a b → |φ a - φ b| = 1 / 2 := by
        intro a b hab hpos'
        have hz := hterm_zero (a, b) (mem_upperPairs.mpr hab)
        have hfac : S.conorm a b * (|φ a - φ b| - 1 / 2) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hc0 | hsq0
        · linarith
        · linarith [sq_eq_zero_iff.mp hsq0]
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hpair i j hij hpos
      · rw [abs_sub_comm]
        exact hpair j i hji (by rwa [S.conorm_symm])
    have hi0 := (hφ i).1
    have hi1 := (hφ i).2
    have hj0 := (hφ j).1
    have hj1 := (hφ j).2
    intro hbool
    have hiff : φ i < 1 / 2 ↔ φ j < 1 / 2 := by
      simpa using congr_arg (fun b => b = true) hbool
    rcases abs_cases (φ i - φ j) with ⟨hval, _⟩ | ⟨hval, _⟩
    · have : φ i - φ j = 1 / 2 := by linarith
      have hjlt : φ j < 1 / 2 := by linarith
      have hilt : φ i < 1 / 2 := hiff.mpr hjlt
      linarith
    · have : φ j - φ i = 1 / 2 := by linarith
      have hilt : φ i < 1 / 2 := by linarith
      have hjlt : φ j < 1 / 2 := hiff.mp hilt
      linarith
  · rintro ⟨c, hc⟩
    apply le_antisymm (S.coveringRadiusSq_le_totalConorm_div_four hB)
    let φ : Fin (n + 1) → ℝ := fun i => if c i then 1 / 2 else 0
    let t : Fin n → ℝ := ∑ i : Fin (n + 1), φ i • S.v i
    have ht : S.totalConorm / 4 ≤ distSqToLattice B t := by
      rw [le_distSqToLattice_iff]
      intro z
      let m : Fin (n + 1) → ℤ := Fin.cons 0 z
      have htz : t - latticePoint B z = ∑ i : Fin (n + 1), (φ i - (m i : ℝ)) • S.v i := by
        have hlp : latticePoint B z = ∑ i : Fin (n + 1), (m i : ℝ) • S.v i := by
          rw [Fin.sum_univ_succ, latticePoint_eq_sum]
          simp only [m, Fin.cons_zero, Int.cast_zero, zero_smul, zero_add, Fin.cons_succ]
          refine Finset.sum_congr rfl fun j _ => by rw [S.basis_eq j]
        rw [hlp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sub_smul]
      rw [htz, S.sqNorm_sum_smul_v]
      unfold totalConorm
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun p hp => ?_
      have hnn : 0 ≤ S.conorm p.1 p.2 := S.conorm_nonneg (ne_of_lt (mem_upperPairs.mp hp))
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0]; simp
      · have hne_c : c p.1 ≠ c p.2 := hc p.1 p.2 hpos
        let k : ℤ := m p.2 - m p.1
        have hsq : (1 : ℝ) / 4 ≤ ((φ p.1 - (m p.1 : ℝ)) - (φ p.2 - (m p.2 : ℝ))) ^ 2 := by
          have hhalf : ∀ d : ℝ, (d = (k : ℝ) + 1 / 2 ∨ d = (k : ℝ) - 1 / 2) → (1 : ℝ) / 4 ≤ d ^ 2 := by
            intro d hd
            have habs : (1 : ℝ) / 2 ≤ |d| := by
              rcases hd with rfl | rfl
              · rcases le_or_gt k (-1) with hk | hk
                · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
                  rw [abs_of_nonpos (by linarith)]; linarith
                · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hk)
                  rw [abs_of_nonneg (by linarith)]; linarith
              · rcases le_or_gt k 0 with hk | hk
                · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
                  rw [abs_of_nonpos (by linarith)]; linarith
                · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hk)
                  rw [abs_of_nonneg (by linarith)]; linarith
            have h2 := pow_le_pow_left₀ (by norm_num) habs 2
            rw [sq_abs] at h2
            linarith
          refine hhalf _ ?_
          cases h1 : c p.1 <;> cases h2 : c p.2
          · exact absurd (h1.trans h2.symm) hne_c
          · right; simp [φ, h1, h2, k]; ring
          · left; simp [φ, h1, h2, k]; ring
          · exact absurd (h1.trans h2.symm) hne_c
        nlinarith
    exact le_trans ht (distSqToLattice_le_coveringRadiusSq hB t)

end ObtuseSuperbase

/-! ### 3. Upgrade 4: Complete-graph circular energy and Conway–Sloane's `A_n^*` covering radius -/

/-- Sum of `2k - (m - 1)` over `k : Fin m` vanishes. -/
private lemma sum_centered_index (m : ℕ) :
    ∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) = 0 := by
  have h1 : ∑ k : Fin m, (k.val : ℝ) = ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [ih]
      ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Sum of squares of `2k - (m - 1)` over `k : Fin m` equals `m (m² - 1) / 3`. -/
private lemma sum_centered_index_sq (m : ℕ) :
    ∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2 = ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    have hshift : ∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) + 1 - 1)) ^ 2 =
        ∑ k : Fin m, ((2 * (k.val : ℝ) - ((m : ℝ) - 1)) - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hshift]
    have hexp : ∑ k : Fin m, ((2 * (k.val : ℝ) - ((m : ℝ) - 1)) - 1) ^ 2 =
        (∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2) -
        2 * (∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1))) + (m : ℝ) := by
      have hsub : ∀ k : Fin m, ((2 * (k.val : ℝ) - ((m : ℝ) - 1)) - 1) ^ 2 =
          (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2 - 2 * (2 * (k.val : ℝ) - ((m : ℝ) - 1)) + 1 := by
        intro k; ring
      calc ∑ k : Fin m, ((2 * (k.val : ℝ) - ((m : ℝ) - 1)) - 1) ^ 2
          = ∑ k : Fin m, ((2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2 -
              2 * (2 * (k.val : ℝ) - ((m : ℝ) - 1)) + 1) :=
            Finset.sum_congr rfl fun k _ => hsub k
        _ = (∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2) -
            (∑ k : Fin m, 2 * (2 * (k.val : ℝ) - ((m : ℝ) - 1))) + ∑ _k : Fin m, (1 : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2) -
            2 * (∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1))) + (m : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    rw [hexp, ih, sum_centered_index m]
    ring

/-- Sum of pairwise differences `∑_{a < b} (y_b - y_a) = ∑_k (2k - (m - 1)) y_k`. -/
private lemma sum_upperPairs_sub {m : ℕ} (y : Fin m → ℝ) :
    ∑ p ∈ upperPairs m, (y p.2 - y p.1) = ∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) * y k := by
  have hsplit : ∑ p ∈ upperPairs m, (y p.2 - y p.1) =
      (∑ p ∈ upperPairs m, y p.2) - (∑ p ∈ upperPairs m, y p.1) :=
    Finset.sum_sub_distrib _ _
  rw [hsplit]
  have h2 : ∑ p ∈ upperPairs m, y p.2 = ∑ b : Fin m, (b.val : ℝ) * y b := by
    have hcard : ∀ b : Fin m, ((Finset.univ.filter (fun a : Fin m => a < b)).card : ℝ) = (b.val : ℝ) := by
      intro b
      have heq : (Finset.univ.filter (fun a : Fin m => a < b)).card = b.val := by
        have hbi : Finset.univ.filter (fun a : Fin m => a < b) = Finset.Iio b := by
          ext a; simp
        rw [hbi, Fin.card_Iio]
      exact_mod_cast heq
    have hsum : ∑ p ∈ upperPairs m, y p.2 =
        ∑ b : Fin m, ∑ _a ∈ Finset.univ.filter (fun a : Fin m => a < b), y b := by
      unfold upperPairs
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_filter]
    rw [hsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard b]
  have h1 : ∑ p ∈ upperPairs m, y p.1 = ∑ a : Fin m, (((m : ℝ) - 1 - (a.val : ℝ)) * y a) := by
    have hcard : ∀ a : Fin m,
        ((Finset.univ.filter (fun b : Fin m => a < b)).card : ℝ) = (m : ℝ) - 1 - (a.val : ℝ) := by
      intro a
      have hbi : Finset.univ.filter (fun b : Fin m => a < b) = Finset.Ioi a := by
        ext b; simp
      rw [hbi, Fin.card_Ioi]
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)
      have ha2 : a.val ≤ m - 1 := Nat.le_sub_one_of_lt a.isLt
      rw [Nat.cast_sub ha2, Nat.cast_sub hm1, Nat.cast_one]
    have hsum : ∑ p ∈ upperPairs m, y p.1 =
        ∑ a : Fin m, ∑ _b ∈ Finset.univ.filter (fun b : Fin m => a < b), y a := by
      unfold upperPairs
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard a]
  rw [h2, h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Lagrange variance identity: `∑_{a < b} (y_b - y_a)² = m ∑_k y_k² - (∑_k y_k)²`. -/
private lemma sum_upperPairs_sq_sub {m : ℕ} (y : Fin m → ℝ) :
    ∑ p ∈ upperPairs m, (y p.2 - y p.1) ^ 2 =
      (m : ℝ) * (∑ k : Fin m, (y k) ^ 2) - (∑ k : Fin m, y k) ^ 2 := by
  have h2 := two_mul_sum_upperPairs (fun i j => (y j - y i) ^ 2)
    (fun i j => by ring) (fun i => by ring)
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (y j - y i) ^ 2 =
      2 * (m : ℝ) * (∑ k : Fin m, (y k) ^ 2) - 2 * (∑ k : Fin m, y k) ^ 2 := by
    have hterm : ∀ i j : Fin m, (y j - y i) ^ 2 = (y j) ^ 2 + (y i) ^ 2 - 2 * (y i * y j) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- **Complete-Graph Circular Energy Bound (Upgrade 4 core):**
For every `m ≥ 1` and every `φ : Fin m → ℝ`,
`∑_{i < j} |φ_i - φ_j| (1 - |φ_i - φ_j|) ≤ (m² - 1) / 12` (so for `m = n + 1`, `n(n+2)/12`),
with equality at `φ i = i / m`. -/
theorem completeGraph_circular_energy_le {m : ℕ} (hm : 0 < m) (φ : Fin m → ℝ) :
    ∑ p ∈ upperPairs m, |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) ≤
      (((m : ℝ) ^ 2 - 1) / 12) := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort φ
  let y : Fin m → ℝ := φ ∘ σ
  have hmono : Monotone y := Tuple.monotone_sort φ
  have hperm : ∑ p ∈ upperPairs m, |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) =
      ∑ p ∈ upperPairs m, (y p.2 - y p.1) * (1 - (y p.2 - y p.1)) := by
    have h2l := two_mul_sum_upperPairs (fun i j => |φ i - φ j| * (1 - |φ i - φ j|))
      (fun i j => by rw [abs_sub_comm]) (fun i => by simp)
    have h2r := two_mul_sum_upperPairs (fun i j => |y i - y j| * (1 - |y i - y j|))
      (fun i j => by rw [abs_sub_comm]) (fun i => by simp)
    have hfull : ∑ i : Fin m, ∑ j : Fin m, |φ i - φ j| * (1 - |φ i - φ j|) =
        ∑ i : Fin m, ∑ j : Fin m, |y i - y j| * (1 - |y i - y j|) := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp σ]
      rfl
    have heq_abs : ∑ p ∈ upperPairs m, |y p.1 - y p.2| * (1 - |y p.1 - y p.2|) =
        ∑ p ∈ upperPairs m, (y p.2 - y p.1) * (1 - (y p.2 - y p.1)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hle : y p.1 ≤ y p.2 := hmono (le_of_lt (mem_upperPairs.mp hp))
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  rw [hperm]
  have hlin : ∑ p ∈ upperPairs m, (y p.2 - y p.1) * (1 - (y p.2 - y p.1)) =
      (∑ p ∈ upperPairs m, (y p.2 - y p.1)) - (∑ p ∈ upperPairs m, (y p.2 - y p.1) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hlin, sum_upperPairs_sub y, sum_upperPairs_sq_sub y]
  let ybar : ℝ := (∑ k : Fin m, y k) / (m : ℝ)
  let c : Fin m → ℝ := fun k => (2 * (k.val : ℝ) - ((m : ℝ) - 1)) / (2 * (m : ℝ))
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hc_sum : ∑ k : Fin m, c k = 0 := by
    dsimp [c]
    rw [← Finset.sum_div, sum_centered_index m, zero_div]
  have hc_sq : ∑ k : Fin m, (c k) ^ 2 = ((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ)) := by
    have hsq : ∀ k : Fin m, (c k) ^ 2 = (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2 / (4 * (m : ℝ) ^ 2) := by
      intro k; dsimp [c]; ring
    simp_rw [hsq, ← Finset.sum_div, sum_centered_index_sq m]
    field_simp [hmne]
    ring
  have hvar : (m : ℝ) * (∑ k : Fin m, (y k) ^ 2) - (∑ k : Fin m, y k) ^ 2 =
      (m : ℝ) * ∑ k : Fin m, (y k - ybar) ^ 2 := by
    have h1 : ∑ k : Fin m, (y k - ybar) ^ 2 =
        (∑ k : Fin m, (y k) ^ 2) - 2 * ybar * (∑ k : Fin m, y k) + (m : ℝ) * ybar ^ 2 := by
      have hexp : ∀ k : Fin m, (y k - ybar) ^ 2 = (y k) ^ 2 - 2 * ybar * y k + ybar ^ 2 := by
        intro k; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1]
    dsimp [ybar]
    field_simp [hmne]
    ring
  have hlin2 : ∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) * y k =
      2 * (m : ℝ) * ∑ k : Fin m, c k * (y k - ybar) := by
    have hzero : ∑ k : Fin m, c k * ybar = 0 := by
      rw [← Finset.sum_mul, hc_sum, zero_mul]
    have hsub : ∑ k : Fin m, c k * (y k - ybar) = ∑ k : Fin m, c k * y k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [c]
    field_simp [hmne]
  have hcomplete : 2 * (m : ℝ) * (∑ k : Fin m, c k * (y k - ybar)) -
      (m : ℝ) * (∑ k : Fin m, (y k - ybar) ^ 2) =
      (m : ℝ) * (∑ k : Fin m, (c k) ^ 2) -
      (m : ℝ) * (∑ k : Fin m, ((y k - ybar) - c k) ^ 2) := by
    have h1 : ∑ k : Fin m, ((y k - ybar) - c k) ^ 2 =
        (∑ k : Fin m, (y k - ybar) ^ 2) - 2 * (∑ k : Fin m, c k * (y k - ybar)) +
        (∑ k : Fin m, (c k) ^ 2) := by
      have hexp : ∀ k : Fin m, ((y k - ybar) - c k) ^ 2 =
          (y k - ybar) ^ 2 - 2 * (c k * (y k - ybar)) + (c k) ^ 2 := by
        intro k; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1]; ring
  rw [hvar, hlin2, hcomplete, hc_sq]
  have hnn : 0 ≤ (m : ℝ) * ∑ k : Fin m, ((y k - ybar) - c k) ^ 2 :=
    mul_nonneg (le_of_lt hmpos) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hval : (m : ℝ) * (((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ))) = ((m : ℝ) ^ 2 - 1) / 12 := by
    field_simp [hmne]
  linarith

/-- **Conway–Sloane Covering Radius of `A_n^*` (Exact, all `n ≥ 1`):**
For any full-rank lattice `Λ = B ℤ^n` with a uniform complete-graph obtuse superbase
(`p_{ij} = c > 0` for all `i ≠ j` in `Fin (n + 1)`),
`μ(Λ)² = c * n * (n + 2) / 12`.
In particular, for canonical `A_n^*` (`c = 1 / (n + 1)`), `μ(A_n^*)² = n (n + 2) / (12 (n + 1))`. -/
theorem uniformComplete_coveringRadiusSq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B.det) (S : ObtuseSuperbase B) {c : ℝ} (hc : 0 < c)
    (hunif : ∀ i j : Fin (n + 1), i ≠ j → S.conorm i j = c) :
    coveringRadiusSq B = c * ((n : ℝ) * ((n : ℝ) + 2)) / 12 := by
  apply le_antisymm
  · -- Upper bound from circular-cut identity + completeGraph_circular_energy_le
    rw [coveringRadiusSq_le_iff hB]
    intro t
    obtain ⟨φ, z, hφ, hrep⟩ := S.exists_unit_rep hB t
    have hper : distSqToLattice B t = distSqToLattice B (∑ i : Fin (n + 1), φ i • S.v i) := by
      rw [← hrep, distSqToLattice_sub_latticePoint]
    rw [hper]
    let σ := Tuple.sort φ
    let y := φ ∘ σ
    have hgapNN : ∀ k, 0 ≤ ObtuseSuperbase.circularGap y k :=
      ObtuseSuperbase.circularGap_nonneg (Tuple.monotone_sort φ) (fun k => (hφ (σ k)).1)
        (fun k => (hφ (σ k)).2)
    have hgapSum : ∑ k : Fin (n + 1), ObtuseSuperbase.circularGap y k = 1 :=
      ObtuseSuperbase.sum_circularGap_eq_one y
    have havg : ∑ k : Fin (n + 1), ObtuseSuperbase.circularGap y k *
        sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) ≤
        c * ((n : ℝ) * ((n : ℝ) + 2)) / 12 := by
      rw [S.circularCut_identity φ]
      have hfactor : ∑ p ∈ upperPairs (n + 1),
          S.conorm p.1 p.2 * |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) =
          c * ∑ p ∈ upperPairs (n + 1), |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hunif p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp)), mul_assoc]
      rw [hfactor]
      have hbound := completeGraph_circular_energy_le (Nat.succ_pos n) φ
      have hsimp : (((n + 1 : ℕ) : ℝ) ^ 2 - 1) / 12 = ((n : ℝ) * ((n : ℝ) + 2)) / 12 := by
        push_cast; ring
      rw [hsimp] at hbound
      calc c * ∑ p ∈ upperPairs (n + 1), |φ p.1 - φ p.2| * (1 - |φ p.1 - φ p.2|)
          ≤ c * (((n : ℝ) * ((n : ℝ) + 2)) / 12) := mul_le_mul_of_nonneg_left hbound (le_of_lt hc)
        _ = c * ((n : ℝ) * ((n : ℝ) + 2)) / 12 := by ring
    -- Pick a cut achieving at most the average
    by_contra hgt
    push Not at hgt
    have hge_all : ∀ k : Fin (n + 1),
        c * ((n : ℝ) * ((n : ℝ) + 2)) / 12 <
          sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) := by
      intro k
      obtain ⟨w, hw⟩ := S.subset_sum_eq_latticePoint
        (Finset.univ.filter (fun i : Fin (n + 1) => k < σ.symm i))
      have hle := distSqToLattice_le B (∑ i : Fin (n + 1), φ i • S.v i) w
      have hcut : S.circularCutVec φ k = latticePoint B w := hw
      rw [hcut]
      linarith
    have hne_zero : ∃ k : Fin (n + 1), 0 < ObtuseSuperbase.circularGap y k := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ k : Fin (n + 1), ObtuseSuperbase.circularGap y k = 0 :=
        Finset.sum_eq_zero fun k _ => le_antisymm (hall0 k) (hgapNN k)
      linarith
    obtain ⟨k0, hk0⟩ := hne_zero
    have hstrict : c * ((n : ℝ) * ((n : ℝ) + 2)) / 12 <
        ∑ k : Fin (n + 1), ObtuseSuperbase.circularGap y k *
          sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) := by
      have h1 : ∑ k : Fin (n + 1), ObtuseSuperbase.circularGap y k * (c * ((n : ℝ) * ((n : ℝ) + 2)) / 12) <
          ∑ k : Fin (n + 1), ObtuseSuperbase.circularGap y k *
            sqNorm ((∑ i : Fin (n + 1), φ i • S.v i) - S.circularCutVec φ k) :=
        Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (le_of_lt (hge_all k)) (hgapNN k))
          ⟨k0, Finset.mem_univ k0, mul_lt_mul_of_pos_left (hge_all k0) hk0⟩
      rw [← Finset.sum_mul, hgapSum, one_mul] at h1
      exact h1
    linarith
  · -- Lower bound: deep hole `φ_i = i / (n + 1)` via sorted distinct integers
    let m : ℕ := n + 1
    let φ : Fin m → ℝ := fun i => (i.val : ℝ) / (m : ℝ)
    let t : Fin n → ℝ := ∑ i : Fin m, φ i • S.v i
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    have hdist : c * ((n : ℝ) * ((n : ℝ) + 2)) / 12 ≤ distSqToLattice B t := by
      rw [le_distSqToLattice_iff]
      intro z
      let kz : Fin m → ℤ := Fin.cons 0 z
      have htz : t - latticePoint B z = ∑ i : Fin m, (φ i - (kz i : ℝ)) • S.v i := by
        have hlp : latticePoint B z = ∑ i : Fin m, (kz i : ℝ) • S.v i := by
          rw [Fin.sum_univ_succ, latticePoint_eq_sum]
          simp only [kz, Fin.cons_zero, Int.cast_zero, zero_smul, zero_add, Fin.cons_succ]
          refine Finset.sum_congr rfl fun j _ => by rw [S.basis_eq j]
        rw [hlp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [sub_smul]
      rw [htz, S.sqNorm_sum_smul_v]
      -- Scale by `m`: `x_i = i - m * kz_i` are pairwise distinct integers!
      let x : Fin m → ℤ := fun i => (i.val : ℤ) - (m : ℤ) * kz i
      have hx_inj : Function.Injective x := by
        intro i j hij
        have hmod : (i.val : ℤ) % (m : ℤ) = (j.val : ℤ) % (m : ℤ) := by
          have h1 : x i % (m : ℤ) = (i.val : ℤ) % (m : ℤ) := by
            dsimp [x]; rw [Int.sub_mul_emod_self_left]
          have h2 : x j % (m : ℤ) = (j.val : ℤ) % (m : ℤ) := by
            dsimp [x]; rw [Int.sub_mul_emod_self_left]
          rw [← h1, ← h2, hij]
        have hi : (i.val : ℤ) % (m : ℤ) = (i.val : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg i.val) (Int.ofNat_lt.mpr i.isLt)
        have hj : (j.val : ℤ) % (m : ℤ) = (j.val : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (Int.ofNat_lt.mpr j.isLt)
        rw [hi, hj] at hmod
        exact Fin.ext (Int.ofNat.inj hmod)
      let τ : Equiv.Perm (Fin m) := Tuple.sort x
      let a : Fin m → ℤ := x ∘ τ
      have ha_strict : StrictMono a :=
        (Tuple.monotone_sort x).strictMono_of_injective (hx_inj.comp τ.injective)
      have ha_gap : ∀ p q : Fin m, p < q → (q.val : ℤ) - (p.val : ℤ) ≤ a q - a p := by
        intro p q hpq
        have hrec : ∀ d : ℕ, ∀ (hd : p.val + d < m),
            (d : ℤ) ≤ a ⟨p.val + d, hd⟩ - a p := by
          intro d
          induction d with
          | zero =>
            intro hd
            have heq : (⟨p.val + 0, hd⟩ : Fin m) = p := by ext; simp
            rw [heq]; simp
          | succ d ih =>
            intro hd
            have hd' : p.val + d < m := by omega
            have hstep : a ⟨p.val + d, hd'⟩ < a ⟨p.val + (d + 1), hd⟩ :=
              ha_strict (show (⟨p.val + d, hd'⟩ : Fin m) < ⟨p.val + (d + 1), hd⟩ from
                Fin.lt_def.mpr (by dsimp; omega))
            have ih' := ih hd'
            omega
        have hlt : p.val < q.val := hpq
        have hd : p.val + (q.val - p.val) < m := by omega
        have h := hrec (q.val - p.val) hd
        have hqeq : (⟨p.val + (q.val - p.val), hd⟩ : Fin m) = q := by ext; dsimp; omega
        rw [hqeq] at h
        omega
      have hfactor : ∑ p ∈ upperPairs m,
          S.conorm p.1 p.2 * ((φ p.1 - (kz p.1 : ℝ)) - (φ p.2 - (kz p.2 : ℝ))) ^ 2 =
          (c / (m : ℝ) ^ 2) * ∑ p ∈ upperPairs m, ((a p.2 : ℝ) - (a p.1 : ℝ)) ^ 2 := by
        have h1 : ∑ p ∈ upperPairs m,
            S.conorm p.1 p.2 * ((φ p.1 - (kz p.1 : ℝ)) - (φ p.2 - (kz p.2 : ℝ))) ^ 2 =
            (c / (m : ℝ) ^ 2) * ∑ p ∈ upperPairs m, ((x p.2 : ℝ) - (x p.1 : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hunif p.1 p.2 (ne_of_lt (mem_upperPairs.mp hp))]
          have hxm : ∀ i : Fin m, (φ i - (kz i : ℝ)) = (x i : ℝ) / (m : ℝ) := by
            intro i
            dsimp [φ, x]
            push_cast
            field_simp [hmne]
          rw [hxm p.1, hxm p.2]
          field_simp [hmne]
          ring
        rw [h1]
        congr 1
        have h2l := two_mul_sum_upperPairs (fun i j => ((x j : ℝ) - (x i : ℝ)) ^ 2)
          (fun i j => by ring) (fun i => by ring)
        have h2r := two_mul_sum_upperPairs (fun i j => ((a j : ℝ) - (a i : ℝ)) ^ 2)
          (fun i j => by ring) (fun i => by ring)
        have hfull : ∑ i : Fin m, ∑ j : Fin m, ((x j : ℝ) - (x i : ℝ)) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, ((a j : ℝ) - (a i : ℝ)) ^ 2 := by
          rw [← Equiv.sum_comp τ]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Equiv.sum_comp τ]
          rfl
        linarith
      rw [hfactor]
      have hge_sq : ∑ p ∈ upperPairs m, ((p.2.val : ℝ) - (p.1.val : ℝ)) ^ 2 ≤
          ∑ p ∈ upperPairs m, ((a p.2 : ℝ) - (a p.1 : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpq : p.1 < p.2 := mem_upperPairs.mp hp
        have hgap : (p.2.val : ℝ) - (p.1.val : ℝ) ≤ (a p.2 : ℝ) - (a p.1 : ℝ) := by
          exact_mod_cast ha_gap p.1 p.2 hpq
        have hnn : 0 ≤ (p.2.val : ℝ) - (p.1.val : ℝ) := by
          have : p.1.val ≤ p.2.val := le_of_lt hpq
          exact sub_nonneg.mpr (by exact_mod_cast this)
        exact pow_le_pow_left₀ hnn hgap 2
      have hidx_sum : ∑ p ∈ upperPairs m, ((p.2.val : ℝ) - (p.1.val : ℝ)) ^ 2 =
          ((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1)) / 12 := by
        have hsq := sum_upperPairs_sq_sub (fun k : Fin m => (k.val : ℝ))
        have hsq_c := sum_centered_index_sq m
        have hlin_c := sum_centered_index m
        have hsum_k : ∑ k : Fin m, (k.val : ℝ) = ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
          have h0 : 2 * (∑ k : Fin m, (k.val : ℝ)) - (m : ℝ) * ((m : ℝ) - 1) = 0 := by
            have := hlin_c
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul] at this
            exact this
          linarith
        have hsum_k2 : ∑ k : Fin m, (k.val : ℝ) ^ 2 =
            ((m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1)) / 6 := by
          have hexp : ∑ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2 =
              4 * (∑ k : Fin m, (k.val : ℝ) ^ 2) -
              4 * ((m : ℝ) - 1) * (∑ k : Fin m, (k.val : ℝ)) +
              (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
            have h : ∀ k : Fin m, (2 * (k.val : ℝ) - ((m : ℝ) - 1)) ^ 2 =
                4 * (k.val : ℝ) ^ 2 - 4 * ((m : ℝ) - 1) * (k.val : ℝ) + ((m : ℝ) - 1) ^ 2 := by
              intro k; ring
            simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hexp, hsum_k] at hsq_c
          linarith
        rw [hsq, hsum_k, hsum_k2]
        ring
      have hge_val : c * ((n : ℝ) * ((n : ℝ) + 2)) / 12 =
          (c / (m : ℝ) ^ 2) * (((m : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 1)) / 12) := by
        dsimp [m]
        push_cast
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
        ring
      rw [hge_val, ← hidx_sum]
      exact mul_le_mul_of_nonneg_left hge_sq (by positivity)
    exact le_trans hdist (distSqToLattice_le_coveringRadiusSq hB t)

/-- Canonical symmetric basis matrix for the dual root lattice `A_n^*` (`n ≥ 1`),
with Gram matrix `I_n - (1 / (n + 1)) J_n`. -/
noncomputable def AnDualBasis (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - (1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)

lemma isUnit_det_AnDualBasis {n : ℕ} (hn : 0 < n) : IsUnit (AnDualBasis n).det := by
  let α : ℝ := (1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)
  let β : ℝ := (Real.sqrt ((n : ℝ) + 1) - 1) / (n : ℝ)
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) + β
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hspos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := ne_of_gt hspos
  have hmul : AnDualBasis n * C = 1 := by
    ext i j
    simp only [Matrix.mul_apply, AnDualBasis, C, Matrix.of_apply, Matrix.one_apply]
    have hsplit : ∑ k : Fin n, ((if i = k then (1 : ℝ) else 0) - α) * ((if k = j then (1 : ℝ) else 0) + β) =
        (if i = j then (1 : ℝ) else 0) + β - α - (n : ℝ) * (α * β) := by
      have hexp : ∀ k : Fin n,
          ((if i = k then (1 : ℝ) else 0) - α) * ((if k = j then (1 : ℝ) else 0) + β) =
          (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) +
          β * (if i = k then (1 : ℝ) else 0) - α * (if k = j then (1 : ℝ) else 0) - α * β := by
        intro k; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
          if i = j then (1 : ℝ) else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h2 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h3 : ∑ k : Fin n, (if k = j then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1, h2, h3]
      ring
    rw [hsplit]
    have hzero : β - α - (n : ℝ) * (α * β) = 0 := by
      dsimp [α, β]
      field_simp [hnne, hsne]
      ring
    linarith
  have hdet : (AnDualBasis n).det * C.det = 1 := by
    have := congr_arg Matrix.det hmul
    simpa [Matrix.det_mul, Matrix.det_one] using this
  exact isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, zero_mul] at hdet; norm_num at hdet

lemma gram_AnDualBasis {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    gram (AnDualBasis n) i j = (if i = j then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
  let α : ℝ := (1 - 1 / Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hspos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := ne_of_gt hspos
  have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, AnDualBasis, Matrix.of_apply]
  change ∑ k : Fin n, ((if k = i then (1 : ℝ) else 0) - α) * ((if k = j then (1 : ℝ) else 0) - α) = _
  have hexp : ∀ k : Fin n,
      ((if k = i then (1 : ℝ) else 0) - α) * ((if k = j then (1 : ℝ) else 0) - α) =
      (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
      α * (if k = i then (1 : ℝ) else 0) - α * (if k = j then (1 : ℝ) else 0) + α ^ 2 := by
    intro k; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
      if i = j then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2 : ∑ k : Fin n, (if k = i then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h3 : ∑ k : Fin n, (if k = j then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h1, h2, h3]
  have hα : 2 * α - (n : ℝ) * α ^ 2 = 1 / ((n : ℝ) + 1) := by
    dsimp [α]
    have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hnne, hsne, hnp1]
    nlinarith [hsq]
  linarith

/-- Canonical uniform complete-graph obtuse superbase of `A_n^*` (`p_{ij} = 1 / (n + 1)`). -/
noncomputable def AnDualSuperbase {n : ℕ} (hn : 0 < n) : ObtuseSuperbase (AnDualBasis n) where
  v := Fin.cons (-(∑ j : Fin n, basisVec (AnDualBasis n) j)) (basisVec (AnDualBasis n))
  basis_eq j := Fin.cons_succ _ _ j
  sum_zero := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    abel
  obtuse i j := by
    have hdot_succ : ∀ a b : Fin n,
        dot (basisVec (AnDualBasis n) a) (basisVec (AnDualBasis n) b) =
          (if a = b then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
      intro a b
      rw [← gram_apply, gram_AnDualBasis hn a b]
    have hdot_zero : ∀ b : Fin n,
        dot (-(∑ a : Fin n, basisVec (AnDualBasis n) a)) (basisVec (AnDualBasis n) b) =
          -(1 / ((n : ℝ) + 1)) := by
      intro b
      rw [dot_neg_left, dot_sum_left]
      simp_rw [hdot_succ]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin n, (if a = b then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ hab; simp [hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hnp1]
      ring
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ, hdot_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dot_comm, hdot_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hij
        have hab : a ≠ b := fun h => hij (congr_arg Fin.succ h)
        simp only [Fin.cons_succ, hdot_succ, hab, ↓reduceIte, zero_sub]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        linarith

/-- **Conway–Sloane Theorem (`A_n^*` exact covering radius):**
For every `n ≥ 1`, `μ(A_n^*)² = n (n + 2) / (12 (n + 1))`. -/
theorem AnDual_coveringRadiusSq {n : ℕ} (hn : 0 < n) :
    coveringRadiusSq (AnDualBasis n) = ((n : ℝ) * ((n : ℝ) + 2)) / (12 * ((n : ℝ) + 1)) := by
  have hB : IsUnit (AnDualBasis n).det := isUnit_det_AnDualBasis hn
  let S := AnDualSuperbase hn
  have hunif : ∀ i j : Fin (n + 1), i ≠ j → S.conorm i j = 1 / ((n : ℝ) + 1) := by
    intro i j
    unfold ObtuseSuperbase.conorm
    have hdot_succ : ∀ a b : Fin n,
        dot (basisVec (AnDualBasis n) a) (basisVec (AnDualBasis n) b) =
          (if a = b then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1) := by
      intro a b; rw [← gram_apply, gram_AnDualBasis hn a b]
    have hdot_zero : ∀ b : Fin n,
        dot (-(∑ a : Fin n, basisVec (AnDualBasis n) a)) (basisVec (AnDualBasis n) b) =
          -(1 / ((n : ℝ) + 1)) := by
      intro b
      rw [dot_neg_left, dot_sum_left]
      simp_rw [hdot_succ]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin n, (if a = b then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ hab; simp [hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hnp1]
      ring
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _; simp [S, AnDualSuperbase, hdot_zero]
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        simp only [S, AnDualSuperbase, Fin.cons_zero, Fin.cons_succ]
        rw [dot_comm, hdot_zero, neg_neg]
      · intro hij
        have hab : a ≠ b := fun h => hij (congr_arg Fin.succ h)
        simp [S, AnDualSuperbase, hdot_succ, hab]
  rw [uniformComplete_coveringRadiusSq hB S (by positivity) hunif]
  have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hnp1]

end BanaszczykTransference
