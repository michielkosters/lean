module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Int.Interval

@[expose] public section

set_option autoImplicit false

namespace FHEMinimaxFlooding

open scoped BigOperators

/-- Translation of a function `P : α → ℝ` by a shift `e : α`: `(shift P e) x = P (x - e)`. -/
noncomputable def shift {α : Type*} [Sub α] (P : α → ℝ) (e : α) : α → ℝ :=
  fun x => P (x - e)

/-- Hellinger affinity between two functions `P Q : α → ℝ`: `∑' x, √(P x * Q x)`. -/
noncomputable def hellingerAff {α : Type*} (P Q : α → ℝ) : ℝ :=
  ∑' x : α, Real.sqrt (P x * Q x)

/-- Squared Hellinger distance: `H²(P, Q) = 1 - A(P, Q)`. -/
noncomputable def hellingerSq {α : Type*} (P Q : α → ℝ) : ℝ :=
  1 - hellingerAff P Q

/-- The discrete hypercube `[-M, M]^N ⊂ ℤ^N`. -/
def box (M N : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(M : ℤ)) (M : ℤ))

/-- Sign vector `σ ∈ {±1}^N` encoded from `Fin N → Bool`. -/
def signVec {N : ℕ} (σ : Fin N → Bool) : Fin N → ℤ :=
  fun j => if σ j then 1 else -1

/-- Length of the residue class `r mod B` inside `[-M, M]`. -/
def pathLen (M B r : ℕ) : ℕ :=
  (2 * M - r) / B + 1

/-- Maximum path length across residue classes `r mod B` inside `[-M, M]`, equal to `⌈(2M+1)/B⌉`. -/
def maxPathLen (M B : ℕ) : ℕ :=
  (2 * M) / B + 1

/-- Per-residue-class 1D Dirichlet path eigenfunction `V_B(x)` on `[-M, M]`. -/
noncomputable def pathEig1D (M B : ℕ) (x : ℤ) : ℝ :=
  let k : ℕ := (x + M).toNat
  let q : ℕ := k / B
  let r : ℕ := k % B
  Real.sin (Real.pi * ((q : ℝ) + 1) / ((pathLen M B r : ℝ) + 1))

/-- Product eigenfunction `V(x) = ∏ j, V_B(x j)` on `[-M, M]^N`, extended by `0` outside. -/
noncomputable def pathEigND (M B N : ℕ) (x : Fin N → ℤ) : ℝ :=
  if x ∈ box M N then ∏ j : Fin N, pathEig1D M B (x j) else 0

lemma mem_box_iff {M N : ℕ} {x : Fin N → ℤ} :
    x ∈ box M N ↔ ∀ j : Fin N, -(M : ℤ) ≤ x j ∧ x j ≤ (M : ℤ) := by
  simp [box, Fintype.mem_piFinset, Finset.mem_Icc]

lemma pathLen_le_maxPathLen (M B r : ℕ) : pathLen M B r ≤ maxPathLen M B := by
  unfold pathLen maxPathLen
  gcongr
  exact Nat.sub_le (2 * M) r

lemma pathLen_pos (M B r : ℕ) : 0 < pathLen M B r :=
  Nat.succ_pos _

lemma pathEig1D_pos {M B : ℕ} (hB : 1 ≤ B) {x : ℤ} (hx1 : -(M : ℤ) ≤ x) (hx2 : x ≤ (M : ℤ)) :
    0 < pathEig1D M B x := by
  unfold pathEig1D
  set k : ℕ := (x + M).toNat
  set q : ℕ := k / B
  set r : ℕ := k % B
  have hk_le : k ≤ 2 * M := by omega
  have hr_le : r ≤ k := Nat.mod_le k B
  have hqr : q * B + r = k := by
    rw [mul_comm]; exact Nat.div_add_mod k B
  have hq_le : q ≤ (2 * M - r) / B := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hL_ge : q + 1 ≤ pathLen M B r := by
    unfold pathLen; omega
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hden : (0 : ℝ) < (pathLen M B r : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hden]
    have hlt : ((q : ℝ) + 1) < (pathLen M B r : ℝ) + 1 := by exact_mod_cast (by omega : q + 1 < pathLen M B r + 1)
    nlinarith [Real.pi_pos]

lemma pathEig1D_nonneg {M B : ℕ} (hB : 1 ≤ B) {x : ℤ} (hx1 : -(M : ℤ) ≤ x) (hx2 : x ≤ (M : ℤ)) :
    0 ≤ pathEig1D M B x :=
  le_of_lt (pathEig1D_pos hB hx1 hx2)

lemma pathEigND_pos {M B N : ℕ} (hB : 1 ≤ B) {x : Fin N → ℤ} (hx : x ∈ box M N) :
    0 < pathEigND M B N x := by
  simp only [pathEigND, hx, ↓reduceIte]
  rw [mem_box_iff] at hx
  exact Finset.prod_pos fun j _ => pathEig1D_pos hB (hx j).1 (hx j).2

lemma pathEig1D_neighbor_add_eq {M B : ℕ} (hB : 1 ≤ B) {x : ℤ}
    (hx1 : -(M : ℤ) ≤ x) (hx2 : x ≤ (M : ℤ)) :
    (if x + (B : ℤ) ≤ (M : ℤ) then pathEig1D M B (x + (B : ℤ)) else 0) =
      Real.sin (Real.pi * (((x + M).toNat / B : ℕ) + 2 : ℝ) /
        ((pathLen M B ((x + M).toNat % B) : ℝ) + 1)) := by
  set k : ℕ := (x + M).toNat
  set q : ℕ := k / B
  set r : ℕ := k % B
  have hk_eq : (k : ℤ) = x + M := Int.toNat_of_nonneg (by omega)
  have hk_le : k ≤ 2 * M := by omega
  have hqr : q * B + r = k := by
    rw [mul_comm]; exact Nat.div_add_mod k B
  split_ifs with h
  · dsimp only [pathEig1D]
    have hk' : (x + (B : ℤ) + (M : ℤ)).toNat = k + B := by omega
    rw [hk']
    have hq' : (k + B) / B = q + 1 := Nat.add_div_right k (by omega)
    have hr' : (k + B) % B = r := Nat.add_mod_right k B
    rw [hq', hr']
    push_cast
    ring_nf
  · have hq_eq : q = (2 * M - r) / B := by
      have h1 : q ≤ (2 * M - r) / B := by
        rw [Nat.le_div_iff_mul_le (by omega)]; omega
      have h2 : ¬ (q + 1 ≤ (2 * M - r) / B) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        intro hle
        have : (q + 1) * B + r = k + B := by nlinarith
        omega
      omega
    have hnum : ((q : ℝ) + 2) = (pathLen M B r : ℝ) + 1 := by
      unfold pathLen
      rw [← hq_eq]
      push_cast
      ring
    rw [hnum, mul_div_cancel_right₀ _ (by positivity)]
    exact Real.sin_pi.symm

lemma pathEig1D_neighbor_sub_eq {M B : ℕ} (hB : 1 ≤ B) {x : ℤ}
    (hx1 : -(M : ℤ) ≤ x) :
    (if -(M : ℤ) ≤ x - (B : ℤ) then pathEig1D M B (x - (B : ℤ)) else 0) =
      Real.sin (Real.pi * ((x + M).toNat / B : ℕ) /
        ((pathLen M B ((x + M).toNat % B) : ℝ) + 1)) := by
  set k : ℕ := (x + M).toNat
  set q : ℕ := k / B
  set r : ℕ := k % B
  have hk_eq : (k : ℤ) = x + M := Int.toNat_of_nonneg (by omega)
  have hqr : q * B + r = k := by
    rw [mul_comm]; exact Nat.div_add_mod k B
  split_ifs with h
  · dsimp only [pathEig1D]
    have hk_ge : B ≤ k := by omega
    have hk' : (x - (B : ℤ) + (M : ℤ)).toNat = k - B := by omega
    rw [hk']
    have hq_pos : 1 ≤ q := by
      have := Nat.div_le_div_right (c := B) hk_ge
      rw [Nat.div_self (by omega)] at this
      exact this
    have hq' : (k - B) / B = q - 1 := by
      have hsub : k = (k - B) + B := (Nat.sub_add_cancel hk_ge).symm
      have := Nat.add_div_right (k - B) (by omega : 0 < B)
      rw [← hsub] at this
      omega
    have hr' : (k - B) % B = r := by
      have hsub : k = (k - B) + B := (Nat.sub_add_cancel hk_ge).symm
      have := Nat.add_mod_right (k - B) B
      rw [← hsub] at this
      exact this.symm
    rw [hq', hr']
    have hcast : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by
      rw [Nat.cast_sub hq_pos]
      push_cast
      ring
    rw [hcast]
  · have hq0 : q = 0 := by
      apply Nat.div_eq_of_lt
      omega
    rw [hq0]
    simp

/-- Exact 1D path eigenvalue equation on each residue class modulo `B`. -/
theorem pathEig1D_eigen_eq {M B : ℕ} (hB : 1 ≤ B) {x : ℤ}
    (hx1 : -(M : ℤ) ≤ x) (hx2 : x ≤ (M : ℤ)) :
    (if x + (B : ℤ) ≤ (M : ℤ) then pathEig1D M B (x + (B : ℤ)) else 0) +
      (if -(M : ℤ) ≤ x - (B : ℤ) then pathEig1D M B (x - (B : ℤ)) else 0) =
      2 * Real.cos (Real.pi / ((pathLen M B ((x + M).toNat % B) : ℝ) + 1)) *
        pathEig1D M B x := by
  rw [pathEig1D_neighbor_add_eq hB hx1 hx2, pathEig1D_neighbor_sub_eq hB hx1]
  unfold pathEig1D
  set q : ℕ := (x + M).toNat / B
  set L : ℕ := pathLen M B ((x + M).toNat % B)
  set a : ℝ := Real.pi * ((q : ℝ) + 1) / ((L : ℝ) + 1)
  set b : ℝ := Real.pi / ((L : ℝ) + 1)
  have h1 : Real.pi * ((q : ℝ) + 2) / ((L : ℝ) + 1) = a + b := by
    simp only [a, b]; ring
  have h2 : Real.pi * (q : ℝ) / ((L : ℝ) + 1) = a - b := by
    simp only [a, b]; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

/-- Upper bound on the 1D path neighbor sum via the maximal residue-class length `maxPathLen M B`. -/
theorem pathEig1D_eigen_le {M B : ℕ} (hB : 1 ≤ B) {x : ℤ}
    (hx1 : -(M : ℤ) ≤ x) (hx2 : x ≤ (M : ℤ)) :
    (if x + (B : ℤ) ≤ (M : ℤ) then pathEig1D M B (x + (B : ℤ)) else 0) +
      (if -(M : ℤ) ≤ x - (B : ℤ) then pathEig1D M B (x - (B : ℤ)) else 0) ≤
      2 * Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1)) * pathEig1D M B x := by
  rw [pathEig1D_eigen_eq hB hx1 hx2]
  have hV : 0 ≤ pathEig1D M B x := pathEig1D_nonneg hB hx1 hx2
  have hcos : Real.cos (Real.pi / ((pathLen M B ((x + M).toNat % B) : ℝ) + 1)) ≤
      Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1)) := by
    apply Real.strictAntiOn_cos.antitoneOn
    · constructor
      · positivity
      · have h1 : (1 : ℝ) ≤ (maxPathLen M B : ℝ) + 1 := by
          have : 0 < maxPathLen M B := Nat.succ_pos _
          exact_mod_cast (by omega : 1 ≤ maxPathLen M B + 1)
        exact div_le_self Real.pi_pos.le h1
    · constructor
      · positivity
      · have h1 : (1 : ℝ) ≤ (pathLen M B ((x + M).toNat % B) : ℝ) + 1 := by
          have := pathLen_pos M B ((x + M).toNat % B)
          exact_mod_cast (by omega : 1 ≤ pathLen M B ((x + M).toNat % B) + 1)
        exact div_le_self Real.pi_pos.le h1
    · gcongr
      exact_mod_cast pathLen_le_maxPathLen M B ((x + M).toNat % B)
  nlinarith

lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga ih' hfs (le_trans hfa hga)

/-- N-dimensional eigenfunction neighbor sum inequality over all `2^N` signed corners `B • signVec σ`. -/
theorem pathEigND_sum_le {M B N : ℕ} (hB : 1 ≤ B) {x : Fin N → ℤ} (hx : x ∈ box M N) :
    ∑ σ : Fin N → Bool, pathEigND M B N (x + (B : ℤ) • signVec σ) ≤
      (2 * Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))) ^ N * pathEigND M B N x := by
  have hx' := mem_box_iff.mp hx
  let f : Fin N → Bool → ℝ := fun j b =>
    if b then (if x j + (B : ℤ) ≤ (M : ℤ) then pathEig1D M B (x j + (B : ℤ)) else 0)
    else (if -(M : ℤ) ≤ x j - (B : ℤ) then pathEig1D M B (x j - (B : ℤ)) else 0)
  have hterm : ∀ σ : Fin N → Bool,
      pathEigND M B N (x + (B : ℤ) • signVec σ) = ∏ j : Fin N, f j (σ j) := by
    intro σ
    by_cases hmem : x + (B : ℤ) • signVec σ ∈ box M N
    · simp only [pathEigND, hmem, ↓reduceIte]
      rw [mem_box_iff] at hmem
      apply Finset.prod_congr rfl
      intro j _
      have hj := hmem j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, signVec] at hj ⊢
      cases hσ : σ j <;> simp only [f, hσ, ↓reduceIte, Bool.false_eq_true] at hj ⊢
      · have hle : -(M : ℤ) ≤ x j - (B : ℤ) := by linarith [hj.1]
        simp only [hle, ↓reduceIte]
        congr 1; ring
      · have hle : x j + (B : ℤ) ≤ (M : ℤ) := by linarith [hj.2]
        simp only [hle, ↓reduceIte]
        congr 1; ring
    · simp only [pathEigND, hmem, ↓reduceIte]
      rw [mem_box_iff] at hmem
      push Not at hmem
      obtain ⟨j, hj⟩ := hmem
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, signVec] at hj
      cases hσ : σ j <;> simp only [f, hσ, ↓reduceIte, Bool.false_eq_true] at hj ⊢
      · have hnot : ¬ (-(M : ℤ) ≤ x j - (B : ℤ)) := by
          intro hle
          have h2 : x j + (B : ℤ) * (-1) ≤ (M : ℤ) := by linarith [(hx' j).2]
          have h1 : -(M : ℤ) ≤ x j + (B : ℤ) * (-1) := by linarith
          exact (not_le_of_gt (hj h1)) h2
        simp only [hnot, ↓reduceIte]
      · have hnot : ¬ (x j + (B : ℤ) ≤ (M : ℤ)) := by
          intro hle
          have h1 : -(M : ℤ) ≤ x j + (B : ℤ) * 1 := by linarith [(hx' j).1]
          have h2 : x j + (B : ℤ) * 1 ≤ (M : ℤ) := by linarith
          exact (not_le_of_gt (hj h1)) h2
        simp only [hnot, ↓reduceIte]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  simp only [pathEigND, hx, ↓reduceIte]
  have hpow : (2 * Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))) ^ N =
      ∏ _j : Fin N, (2 * Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))) := by
    simp
  rw [hpow, ← Finset.prod_mul_distrib]
  apply prod_le_prod_of_nonneg
  · intro j _
    rw [Fintype.sum_bool]
    dsimp [f]
    apply add_nonneg
    · split_ifs with h
      · exact pathEig1D_nonneg hB (by linarith [(hx' j).1]) h
      · exact le_rfl
    · split_ifs with h
      · exact pathEig1D_nonneg hB h (by linarith [(hx' j).2])
      · exact le_rfl
  · intro j _
    rw [Fintype.sum_bool]
    exact pathEig1D_eigen_le hB (hx' j).1 (hx' j).2

/-- Pointwise weighted AM-GM inequality: `2 √(p q) ≤ (v / u) p + (u / v) q` for `u, v > 0`, `p, q ≥ 0`. -/
lemma two_mul_sqrt_mul_le_weighted_am_gm {p q u v : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 < u) (hv : 0 < v) :
    2 * Real.sqrt (p * q) ≤ (v / u) * p + (u / v) * q := by
  have hsq : 0 ≤ (Real.sqrt ((v / u) * p) - Real.sqrt ((u / v) * q)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt ((v / u) * p) ^ 2 = (v / u) * p :=
    Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt ((u / v) * q) ^ 2 = (u / v) * q :=
    Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt ((v / u) * p) * Real.sqrt ((u / v) * q) = Real.sqrt (p * q) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  nlinarith

/-- **Theorem 1 (Exact N-Dimensional Discrete Minimax Hellinger Impossibility)**:
For any probability distribution `P` supported on `[-M, M]^N` and any step `B ≥ 1`,
the uniform average of squared Hellinger distances over the `2^N` signed corners `B • signVec σ`
is at least `1 - cos(π / (L_max + 1))^N`, where `L_max = (2M) / B + 1 = ⌈(2M + 1) / B⌉`. -/
theorem minimax_hellinger_lower_bound {M B N : ℕ} (hB : 1 ≤ B)
    (P : (Fin N → ℤ) → ℝ)
    (hP_nonneg : ∀ x, 0 ≤ P x)
    (hP_supp : ∀ x, x ∉ box M N → P x = 0)
    (hP_sum : ∑ x ∈ box M N, P x = 1) :
    1 - (Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))) ^ N ≤
      (1 / (2 : ℝ) ^ N) * ∑ σ : Fin N → Bool,
        hellingerSq P (shift P ((B : ℤ) • signVec σ)) := by
  set c : ℝ := Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))
  have haff_sum_le :
      ∑ σ : Fin N → Bool, hellingerAff P (shift P ((B : ℤ) • signVec σ)) ≤
        (2 : ℝ) ^ N * c ^ N := by
    have hstep : ∀ σ : Fin N → Bool,
        2 * hellingerAff P (shift P ((B : ℤ) • signVec σ)) ≤
          ∑ x ∈ box M N, (P x / pathEigND M B N x) *
            (pathEigND M B N (x - (B : ℤ) • signVec σ) +
              pathEigND M B N (x + (B : ℤ) • signVec σ)) := by
      intro σ
      set e : Fin N → ℤ := (B : ℤ) • signVec σ
      have haff_eq : hellingerAff P (shift P e) =
          ∑ x ∈ box M N, Real.sqrt (P x * P (x - e)) := by
        unfold hellingerAff shift
        apply tsum_eq_sum
        intro x hx
        rw [hP_supp x hx, zero_mul, Real.sqrt_zero]
      rw [haff_eq, Finset.mul_sum]
      have hpoint : ∀ x ∈ box M N,
          2 * Real.sqrt (P x * P (x - e)) ≤
            (pathEigND M B N (x - e) / pathEigND M B N x) * P x +
              (if x - e ∈ box M N then
                (pathEigND M B N x / pathEigND M B N (x - e)) * P (x - e) else 0) := by
        intro x hx
        by_cases hxe : x - e ∈ box M N
        · simp only [hxe, ↓reduceIte]
          exact two_mul_sqrt_mul_le_weighted_am_gm (hP_nonneg x) (hP_nonneg (x - e))
            (pathEigND_pos hB hx) (pathEigND_pos hB hxe)
        · simp only [hxe, ↓reduceIte]
          rw [hP_supp (x - e) hxe, mul_zero, Real.sqrt_zero, mul_zero, add_zero]
          simp only [pathEigND, hxe, ↓reduceIte, zero_div, zero_mul, le_refl]
      calc ∑ x ∈ box M N, 2 * Real.sqrt (P x * P (x - e))
          ≤ ∑ x ∈ box M N, ((pathEigND M B N (x - e) / pathEigND M B N x) * P x +
              (if x - e ∈ box M N then
                (pathEigND M B N x / pathEigND M B N (x - e)) * P (x - e) else 0)) :=
            Finset.sum_le_sum hpoint
        _ = (∑ x ∈ box M N, (pathEigND M B N (x - e) / pathEigND M B N x) * P x) +
            (∑ x ∈ box M N, if x - e ∈ box M N then
                (pathEigND M B N x / pathEigND M B N (x - e)) * P (x - e) else 0) :=
            Finset.sum_add_distrib
        _ = (∑ x ∈ box M N, (pathEigND M B N (x - e) / pathEigND M B N x) * P x) +
            (∑ y ∈ box M N, (pathEigND M B N (y + e) / pathEigND M B N y) * P y) := by
            congr 1
            rw [← Finset.sum_filter]
            have hbij : ∑ x ∈ (box M N).filter (fun x => x - e ∈ box M N),
                (pathEigND M B N x / pathEigND M B N (x - e)) * P (x - e) =
                ∑ y ∈ (box M N).filter (fun y => y + e ∈ box M N),
                (pathEigND M B N (y + e) / pathEigND M B N y) * P y := by
              refine Finset.sum_nbij (fun x => x - e) ?_ ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter] at hx ⊢
                exact ⟨hx.2, by simpa using hx.1⟩
              · intro x₁ _ x₂ _ h
                simpa using congrArg (· + e) h
              · intro y hy
                simp only [Finset.mem_coe, Finset.mem_filter] at hy
                exact ⟨y + e, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy.2, by simpa using hy.1⟩),
                  by simp⟩
              · intro x _
                rw [sub_add_cancel]
            rw [hbij, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro y _
            split_ifs with hy
            · rfl
            · simp [pathEigND, hy]
        _ = ∑ x ∈ box M N, (P x / pathEigND M B N x) *
              (pathEigND M B N (x - e) + pathEigND M B N (x + e)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            ring
    have h2 : 2 * ∑ σ : Fin N → Bool, hellingerAff P (shift P ((B : ℤ) • signVec σ)) ≤
        2 * ((2 : ℝ) ^ N * c ^ N) := by
      rw [Finset.mul_sum]
      calc ∑ σ : Fin N → Bool, 2 * hellingerAff P (shift P ((B : ℤ) • signVec σ))
          ≤ ∑ σ : Fin N → Bool, ∑ x ∈ box M N, (P x / pathEigND M B N x) *
              (pathEigND M B N (x - (B : ℤ) • signVec σ) +
                pathEigND M B N (x + (B : ℤ) • signVec σ)) :=
            Finset.sum_le_sum fun σ _ => hstep σ
        _ = ∑ x ∈ box M N, (P x / pathEigND M B N x) *
              ∑ σ : Fin N → Bool,
                (pathEigND M B N (x - (B : ℤ) • signVec σ) +
                  pathEigND M B N (x + (B : ℤ) • signVec σ)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.mul_sum]
        _ = ∑ x ∈ box M N, (P x / pathEigND M B N x) *
              (2 * ∑ σ : Fin N → Bool, pathEigND M B N (x + (B : ℤ) • signVec σ)) := by
            apply Finset.sum_congr rfl
            intro x _
            congr 1
            rw [Finset.sum_add_distrib, two_mul]
            congr 1
            let flip : (Fin N → Bool) ≃ (Fin N → Bool) :=
              { toFun := fun σ j => !(σ j)
                invFun := fun σ j => !(σ j)
                left_inv := fun σ => by funext j; simp
                right_inv := fun σ => by funext j; simp }
            refine Fintype.sum_equiv flip _ _ ?_
            intro σ
            congr 1
            funext j
            simp only [flip, Equiv.coe_fn_mk, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, signVec]
            by_cases h : σ j <;> simp [h, sub_eq_add_neg]
        _ ≤ ∑ x ∈ box M N, (P x / pathEigND M B N x) *
              (2 * ((2 * c) ^ N * pathEigND M B N x)) := by
            apply Finset.sum_le_sum
            intro x hx
            have hcoef : 0 ≤ P x / pathEigND M B N x :=
              div_nonneg (hP_nonneg x) (le_of_lt (pathEigND_pos hB hx))
            gcongr
            exact pathEigND_sum_le hB hx
        _ = 2 * ((2 : ℝ) ^ N * c ^ N) * ∑ x ∈ box M N, P x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            have hV : pathEigND M B N x ≠ 0 := ne_of_gt (pathEigND_pos hB hx)
            rw [mul_pow]
            field_simp [hV]
        _ = 2 * ((2 : ℝ) ^ N * c ^ N) := by rw [hP_sum, mul_one]
    linarith
  have hsq_sum :
      ∑ σ : Fin N → Bool, hellingerSq P (shift P ((B : ℤ) • signVec σ)) =
        (2 : ℝ) ^ N - ∑ σ : Fin N → Bool, hellingerAff P (shift P ((B : ℤ) • signVec σ)) := by
    simp only [hellingerSq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hsq_sum]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h2pos]
  nlinarith

/-- Existential corollary of Theorem 1: there exists a signed corner `B • signVec σ`
whose squared Hellinger distance is at least `1 - cos(π / (L_max + 1))^N`. -/
theorem exists_minimax_hellinger_lower_bound {M B N : ℕ} (hB : 1 ≤ B)
    (P : (Fin N → ℤ) → ℝ)
    (hP_nonneg : ∀ x, 0 ≤ P x)
    (hP_supp : ∀ x, x ∉ box M N → P x = 0)
    (hP_sum : ∑ x ∈ box M N, P x = 1) :
    ∃ σ : Fin N → Bool,
      1 - (Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))) ^ N ≤
        hellingerSq P (shift P ((B : ℤ) • signVec σ)) := by
  have havg := minimax_hellinger_lower_bound hB P hP_nonneg hP_supp hP_sum
  by_contra h
  push Not at h
  have hsum_lt :
      ∑ σ : Fin N → Bool, hellingerSq P (shift P ((B : ℤ) • signVec σ)) <
        ∑ _σ : Fin N → Bool, (1 - (Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))) ^ N) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro σ _
    exact h σ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_lt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h2pos] at havg
  linarith

end FHEMinimaxFlooding
