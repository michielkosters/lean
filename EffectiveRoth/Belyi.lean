module

public import Mathlib

/-!
# Explicit Belyi Polynomial over `ℚ`

Given any integer polynomial `f : Polynomial ℤ` of degree `≥ 2`, we construct an
explicit polynomial `P : Polynomial ℚ` such that:
1. `2 ≤ P.natDegree`,
2. for every complex root `α` of `f`, `aeval α P = 0`,
3. every complex critical value of `P` lies in `{0, 1}`, i.e.
   `∀ z : ℂ, aeval z P.derivative = 0 → aeval z P = 0 ∨ aeval z P = 1`.
-/

@[expose] public section

noncomputable section

namespace EffectiveRoth.Belyi

open Polynomial

private lemma aeval_ratCast (r : ℚ) (P : Polynomial ℚ) :
    aeval (r : ℂ) P = ((P.eval r : ℚ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

lemma coeff_finset_sum_poly {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma sum_modByMonic {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (g : Polynomial ℚ) :
    (∑ i ∈ s, f i) %ₘ g = ∑ i ∈ s, (f i %ₘ g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

private lemma mul_modByMonic_right' {g : Polynomial ℚ} (hg : g.Monic) (P Q : Polynomial ℚ) :
    (P * (Q %ₘ g)) %ₘ g = (P * Q) %ₘ g := by
  have hdiv := Polynomial.modByMonic_add_div Q g
  conv_rhs => rw [← hdiv, mul_add, Polynomial.add_modByMonic]
  have hzero : (P * (g * (Q /ₘ g))) %ₘ g = 0 := by
    rw [Polynomial.modByMonic_eq_zero_iff_dvd hg]
    exact ⟨P * (Q /ₘ g), by ring⟩
  rw [hzero, add_zero]

private lemma C_mul_modByMonic' {g : Polynomial ℚ} (hg : g.Monic) (c : ℚ) (P : Polynomial ℚ) :
    (C c * P) %ₘ g = C c * (P %ₘ g) := by
  have hdiv := Polynomial.modByMonic_add_div P g
  conv_lhs => rw [← hdiv, mul_add, Polynomial.add_modByMonic]
  have hzero : (C c * (g * (P /ₘ g))) %ₘ g = 0 := by
    rw [Polynomial.modByMonic_eq_zero_iff_dvd hg]
    exact ⟨C c * (P /ₘ g), by ring⟩
  rw [hzero, add_zero]
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.modByMonic_eq_self_iff hg]
    have hlt := Polynomial.degree_modByMonic_lt P hg
    calc (C c * (P %ₘ g)).degree = (C c).degree + (P %ₘ g).degree := Polynomial.degree_mul
      _ = (P %ₘ g).degree := by rw [Polynomial.degree_C hc, zero_add]
      _ < g.degree := hlt

private lemma card_image_lt_of_exists_ne {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {f : α → β} (h : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b) :
    (s.image f).card < s.card := by
  obtain ⟨a, ha, b, hb, hab, hfab⟩ := h
  have himg : s.image f = (s.erase b).image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxb : x = b
      · subst hxb
        exact ⟨a, ⟨hab, ha⟩, hfab⟩
      · exact ⟨x, ⟨hxb, hx⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg]
  exact (Finset.card_image_le).trans_lt (Finset.card_erase_lt_of_mem hb)

/-! ## Step 1: Reducing algebraic critical values to `ℚ` via Cayley–Hamilton -/

/-- Monic normalization of the derivative of `P : Polynomial ℚ`. -/
def monicDeriv (P : Polynomial ℚ) : Polynomial ℚ :=
  P.derivative * C (P.derivative.leadingCoeff)⁻¹

lemma derivative_ne_zero_of_one_le_natDegree {P : Polynomial ℚ} (hP : 1 ≤ P.natDegree) :
    P.derivative ≠ 0 := by
  intro h
  have h1 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp h
  omega

lemma monicDeriv_monic {P : Polynomial ℚ} (hP : 1 ≤ P.natDegree) :
    (monicDeriv P).Monic := by
  unfold monicDeriv
  have hd : P.derivative ≠ 0 := derivative_ne_zero_of_one_le_natDegree hP
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hd)

lemma monicDeriv_natDegree {P : Polynomial ℚ} (hP : 1 ≤ P.natDegree) :
    (monicDeriv P).natDegree = P.natDegree - 1 := by
  unfold monicDeriv
  have hd : P.derivative ≠ 0 := derivative_ne_zero_of_one_le_natDegree hP
  have hinv : (P.derivative.leadingCoeff)⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hd)
  rw [Polynomial.natDegree_mul_C hinv, Polynomial.natDegree_derivative]

/-- Multiplication matrix of `P` modulo `g` on the basis `1, X, ..., X^{m-1}`. -/
def mulMatrix (P g : Polynomial ℚ) (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j => ((P * X ^ (j : ℕ)) %ₘ g).coeff i

/-- Reconstruct a polynomial of degree `< m` from its coefficient vector. -/
def vecToPoly {m : ℕ} (v : Fin m → ℚ) : Polynomial ℚ :=
  ∑ i : Fin m, C (v i) * X ^ (i : ℕ)

lemma coeff_vecToPoly {m : ℕ} (v : Fin m → ℚ) (k : ℕ) :
    (vecToPoly v).coeff k = if h : k < m then v ⟨k, h⟩ else 0 := by
  unfold vecToPoly
  rw [coeff_finset_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro b _
    have : k ≠ (b : ℕ) := fun h => hk (h ▸ b.2)
    simp [this]

lemma vecToPoly_modByMonic {P g : Polynomial ℚ} {m : ℕ}
    (hg : g.Monic) (hdeg : g.natDegree = m) :
    vecToPoly (fun i : Fin m => (P %ₘ g).coeff i) = P %ₘ g := by
  ext k
  rw [coeff_vecToPoly]
  split_ifs with hk
  · rfl
  · symm
    by_cases h0 : P %ₘ g = 0
    · simp [h0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hlt := Polynomial.degree_modByMonic_lt P hg
      have hdeg_pos : g.degree = (m : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
      rw [hdeg_pos, Polynomial.degree_eq_natDegree h0] at hlt
      have : (P %ₘ g).natDegree < m := WithBot.coe_lt_coe.mp hlt
      omega

lemma vecToPoly_mulVec {P g : Polynomial ℚ} {m : ℕ}
    (hg : g.Monic) (hdeg : g.natDegree = m) (v : Fin m → ℚ) :
    vecToPoly ((mulMatrix P g m).mulVec v) = (P * vecToPoly v) %ₘ g := by
  rw [← vecToPoly_modByMonic hg hdeg]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, mulMatrix, vecToPoly, Finset.mul_sum]
  rw [sum_modByMonic, coeff_finset_sum_poly]
  apply Finset.sum_congr rfl
  intro j _
  have : P * (C (v j) * X ^ (j : ℕ)) = C (v j) * (P * X ^ (j : ℕ)) := by ring
  rw [this, C_mul_modByMonic' hg, coeff_C_mul, mul_comm]

lemma vecToPoly_pow_mulVec {P g : Polynomial ℚ} {m : ℕ}
    (hg : g.Monic) (hdeg : g.natDegree = m) (hm : 0 < m) (k : ℕ) :
    vecToPoly (((mulMatrix P g m) ^ k).mulVec (Pi.single ⟨0, hm⟩ 1)) = (P ^ k) %ₘ g := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    have h1 : vecToPoly (Pi.single ⟨0, hm⟩ (1 : ℚ)) = 1 := by
      ext j
      rw [coeff_vecToPoly, coeff_one]
      by_cases hj : j = 0
      · subst hj; simp [hm]
      · simp only [hj, ↓reduceIte]
        split_ifs with hlt
        · simp [Fin.ext_iff, hj]
        · rfl
    rw [h1]
    symm
    rw [Polynomial.modByMonic_eq_self_iff hg, Polynomial.degree_one,
      Polynomial.degree_eq_natDegree hg.ne_zero, hdeg]
    exact_mod_cast hm
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, vecToPoly_mulVec hg hdeg, ih,
      mul_modByMonic_right' hg, pow_succ']

lemma vecToPoly_aeval_mulVec {P g : Polynomial ℚ} {m : ℕ}
    (hg : g.Monic) (hdeg : g.natDegree = m) (hm : 0 < m) (q : Polynomial ℚ) :
    vecToPoly ((aeval (mulMatrix P g m) q).mulVec (Pi.single ⟨0, hm⟩ 1)) = (q.comp P) %ₘ g := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.add_comp, Polynomial.add_modByMonic]
    have hadd : ∀ u w : Fin m → ℚ, vecToPoly (u + w) = vecToPoly u + vecToPoly w := by
      intro u w; unfold vecToPoly
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [hadd, ihp, ihq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.monomial_comp]
    have hsmul : ∀ (c : ℚ) (u : Fin m → ℚ), vecToPoly (c • u) = C c * vecToPoly u := by
      intro c u; unfold vecToPoly
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
    have hmul : (a • (1 : Matrix (Fin m) (Fin m) ℚ)) * (mulMatrix P g m) ^ k =
        a • ((mulMatrix P g m) ^ k) := by simp
    rw [hmul, Matrix.smul_mulVec, hsmul, vecToPoly_pow_mulVec hg hdeg hm k,
      ← C_mul_modByMonic' hg]

/-- Characteristic polynomial of multiplication by `P` modulo `monicDeriv P`. -/
def critPoly (P : Polynomial ℚ) : Polynomial ℚ :=
  (mulMatrix P (monicDeriv P) (monicDeriv P).natDegree).charpoly

lemma critPoly_monic (P : Polynomial ℚ) : (critPoly P).Monic :=
  Matrix.charpoly_monic _

lemma critPoly_natDegree {P : Polynomial ℚ} (hP : 1 ≤ P.natDegree) :
    (critPoly P).natDegree = P.natDegree - 1 := by
  unfold critPoly
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, monicDeriv_natDegree hP]

lemma derivative_dvd_critPoly_comp {P : Polynomial ℚ} (hP : 2 ≤ P.natDegree) :
    P.derivative ∣ (critPoly P).comp P := by
  have h1 : 1 ≤ P.natDegree := by omega
  have hg : (monicDeriv P).Monic := monicDeriv_monic h1
  have hm : 0 < (monicDeriv P).natDegree := by
    rw [monicDeriv_natDegree h1]; omega
  have hzero : ((critPoly P).comp P) %ₘ (monicDeriv P) = 0 := by
    rw [← vecToPoly_aeval_mulVec hg rfl hm (critPoly P)]
    unfold critPoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec]
    simp [vecToPoly]
  have hdvd : monicDeriv P ∣ (critPoly P).comp P :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hzero
  have hunit : P.derivative ∣ monicDeriv P := ⟨C (P.derivative.leadingCoeff)⁻¹, rfl⟩
  exact hunit.trans hdvd

/-- Step 1 recursion: given `P` with `1 ≤ deg P`, returns `(T, S)` such that:
    - `1 ≤ T.natDegree`,
    - every complex critical value of `T.comp P` lies in `S`. -/
def step1Aux (P : Polynomial ℚ) : Polynomial ℚ × List ℚ :=
  if _h : 2 ≤ P.natDegree then
    let q := critPoly P
    let (T₁, S₁) := step1Aux q
    (T₁.comp q, T₁.eval 0 :: S₁)
  else
    (X, [])
termination_by P.natDegree
decreasing_by
  have h1 : 1 ≤ P.natDegree := by omega
  rw [critPoly_natDegree h1]
  omega

lemma step1Aux_spec (P : Polynomial ℚ) (hP : 1 ≤ P.natDegree) :
    let (T, S) := step1Aux P
    1 ≤ T.natDegree ∧
    ∀ z : ℂ, aeval z (T.comp P).derivative = 0 → ∃ r ∈ S, aeval z (T.comp P) = (r : ℂ) := by
  unfold step1Aux
  split_ifs with h2
  · have hqdeg : (critPoly P).natDegree = P.natDegree - 1 := critPoly_natDegree hP
    have hq1 : 1 ≤ (critPoly P).natDegree := by omega
    have ih := step1Aux_spec (critPoly P) hq1
    dsimp only at ih ⊢
    rcases ih with ⟨hT1_deg, hT1_crit⟩
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_comp]
      exact Nat.mul_pos hT1_deg hq1
    · intro z hz
      rw [Polynomial.derivative_comp, map_mul, mul_eq_zero] at hz
      rcases hz with hP' | hcomp
      · obtain ⟨k, hk⟩ := derivative_dvd_critPoly_comp h2
        have hqz : aeval (aeval z P) (critPoly P) = 0 := by
          rw [← Polynomial.aeval_comp, hk, map_mul, hP', zero_mul]
        refine ⟨(step1Aux (critPoly P)).1.eval 0, List.mem_cons_self .., ?_⟩
        rw [Polynomial.comp_assoc, Polynomial.aeval_comp, Polynomial.aeval_comp, hqz,
          Rat.cast_zero.symm, aeval_ratCast]
      · rw [Polynomial.aeval_comp] at hcomp
        obtain ⟨r, hr, hval⟩ := hT1_crit (aeval z P) hcomp
        refine ⟨r, List.mem_cons_of_mem _ hr, ?_⟩
        rw [Polynomial.aeval_comp]
        exact hval
  · dsimp only
    refine ⟨by simp, ?_⟩
    intro z hz
    have hdeg1 : P.natDegree = 1 := by omega
    rw [Polynomial.X_comp] at hz
    have hd_ne : P.derivative ≠ 0 := derivative_ne_zero_of_one_le_natDegree hP
    have hd_deg : P.derivative.natDegree = 0 := by
      rw [Polynomial.natDegree_derivative, hdeg1]
    have hconst : P.derivative = C (P.derivative.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hd_deg
    have hc0 : P.derivative.coeff 0 ≠ 0 := by
      intro hc; apply hd_ne; rw [hconst, hc, map_zero]
    rw [hconst, aeval_C] at hz
    exact absurd (Rat.cast_eq_zero.mp hz) hc0
termination_by P.natDegree
decreasing_by
  rw [critPoly_natDegree hP]; omega

/-! ## Step 2: Collapsing finite rational critical values `S` into `{0, 1}` -/

/-- The classical Belyi polynomial `φ_{m,n}(t) = ((m+n)^(m+n) / (m^m n^n)) * t^m * (1 - t)^n`. -/
def belyiPoly (m n : ℕ) : Polynomial ℚ :=
  C (((m + n : ℚ) ^ (m + n)) / ((m : ℚ) ^ m * (n : ℚ) ^ n)) * X ^ m * (1 - X) ^ n

lemma belyiPoly_natDegree {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (belyiPoly m n).natDegree = m + n := by
  unfold belyiPoly
  have hc : (((m + n : ℚ) ^ (m + n)) / ((m : ℚ) ^ m * (n : ℚ) ^ n)) ≠ 0 := by
    positivity
  have h1 : (1 - X : Polynomial ℚ) ≠ 0 := by
    intro h; have := congr_arg (Polynomial.eval 0) h; simp at this
  have h2 : ((1 - X : Polynomial ℚ) ^ n).natDegree = n := by
    rw [Polynomial.natDegree_pow]
    have : (1 - X : Polynomial ℚ).natDegree = 1 := by
      have : (1 - X : Polynomial ℚ) = -(X - C 1) := by simp [sub_eq_add_neg, add_comm]
      rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    simp [this]
  rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero m X_ne_zero))
      (pow_ne_zero n h1),
    Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow, h2]

lemma belyiPoly_eval_zero {m n : ℕ} (hm : 1 ≤ m) : (belyiPoly m n).eval 0 = 0 := by
  unfold belyiPoly
  simp [zero_pow (by omega : m ≠ 0)]

lemma belyiPoly_eval_one {m n : ℕ} (hn : 1 ≤ n) : (belyiPoly m n).eval 1 = 0 := by
  unfold belyiPoly
  simp [zero_pow (by omega : n ≠ 0)]

lemma belyiPoly_eval_crit {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (belyiPoly m n).eval ((m : ℚ) / (m + n : ℚ)) = 1 := by
  unfold belyiPoly
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hmn0 : (m + n : ℚ) ≠ 0 := by positivity
  have hsub : (1 : ℚ) - (m : ℚ) / (m + n : ℚ) = (n : ℚ) / (m + n : ℚ) := by
    field_simp; ring
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, hsub]
  rw [div_pow, div_pow, pow_add]
  field_simp

lemma belyiPoly_crit_values {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (w : ℂ)
    (hw : aeval w (belyiPoly m n).derivative = 0) :
    aeval w (belyiPoly m n) = 0 ∨ aeval w (belyiPoly m n) = 1 := by
  set c : ℚ := ((m + n : ℚ) ^ (m + n)) / ((m : ℚ) ^ m * (n : ℚ) ^ n)
  have hc : c ≠ 0 := by positivity
  have hderiv : (belyiPoly m n).derivative =
      C c * X ^ (m - 1) * (1 - X) ^ (n - 1) * (C (m : ℚ) * (1 - X) - C (n : ℚ) * X) := by
    change (C c * X ^ m * (1 - X) ^ n).derivative = _
    have hm' : (X : Polynomial ℚ) ^ m = X ^ (m - 1) * X := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hn' : (1 - X : Polynomial ℚ) ^ n = (1 - X) ^ (n - 1) * (1 - X) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_pow]
    have hd1x : (1 - X : Polynomial ℚ).derivative = -1 := by simp
    rw [hd1x, hm', hn']
    ring
  rw [hderiv] at hw
  simp only [map_mul, map_pow, map_sub, map_one, aeval_C, aeval_X, mul_eq_zero] at hw
  have hcC : (c : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc
  rcases hw with (((h0 | h1) | h2) | h3)
  · exact absurd h0 hcC
  · left
    have hw0 : w = 0 := eq_zero_of_pow_eq_zero h1
    rw [hw0, ← Rat.cast_zero, aeval_ratCast, belyiPoly_eval_zero hm, Rat.cast_zero]
  · left
    have hw1 : w = 1 := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)).symm
    rw [hw1, ← Rat.cast_one, aeval_ratCast, belyiPoly_eval_one hn, Rat.cast_zero]
  · right
    have hmnC : (m : ℂ) + (n : ℂ) ≠ 0 := by
      have : (0 : ℚ) < (m : ℚ) + (n : ℚ) := by positivity
      exact_mod_cast this.ne'
    have h3' : (m : ℂ) * (1 - w) - (n : ℂ) * w = 0 := by
      simpa using h3
    have hwcrit : w = (((m : ℚ) / (m + n : ℚ) : ℚ) : ℂ) := by
      push_cast
      apply eq_div_of_mul_eq hmnC
      linear_combination -h3'
    rw [hwcrit, aeval_ratCast, belyiPoly_eval_crit hm hn, Rat.cast_one]

/-- Affine linear map `t ↦ (t - a) / (b - a)` sending `a ↦ 0` and `b ↦ 1`. -/
def affineMap (a b : ℚ) : Polynomial ℚ :=
  C (b - a)⁻¹ * (X - C a)

lemma affineMap_natDegree {a b : ℚ} (hab : a ≠ b) : (affineMap a b).natDegree = 1 := by
  unfold affineMap
  have hba : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hab.symm)
  rw [Polynomial.natDegree_C_mul hba, Polynomial.natDegree_X_sub_C]

lemma affineMap_eval {a b x : ℚ} : (affineMap a b).eval x = (x - a) / (b - a) := by
  unfold affineMap
  simp [div_eq_inv_mul]

lemma affineMap_eval_left {a b : ℚ} : (affineMap a b).eval a = 0 := by
  simp [affineMap_eval]

lemma affineMap_eval_right {a b : ℚ} (hab : a ≠ b) : (affineMap a b).eval b = 1 := by
  rw [affineMap_eval, div_self (sub_ne_zero.mpr hab.symm)]

lemma affineMap_derivative_ne_zero {a b : ℚ} (hab : a ≠ b) (w : ℂ) :
    aeval w (affineMap a b).derivative ≠ 0 := by
  unfold affineMap
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, mul_one, aeval_C]
  exact Rat.cast_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hab.symm))

/-- One Belyi collapse step on `(a, b, c)` with `a < c < b`. -/
def collapseStep (a b c : ℚ) : Polynomial ℚ :=
  let ℓ := affineMap a b
  let r := ℓ.eval c
  let m := r.num.toNat
  let n := r.den - m
  (belyiPoly m n).comp ℓ

/-- Extraction of `(a, b, c)` with `a < c < b` from a Nodup list of length `≥ 3`. -/
def pickMinMaxMid (S : List ℚ) : ℚ × ℚ × ℚ :=
  match S with
  | [] => (0, 1, 0)
  | x :: xs =>
    let a := xs.foldl min x
    let b := xs.foldl max x
    let c := (S.find? (fun y => decide (y ≠ a ∧ y ≠ b))).getD x
    (a, b, c)

lemma foldl_min_mem {S : List ℚ} : ∀ (l : List ℚ) (u : ℚ),
    (∀ y ∈ l, y ∈ S) → u ∈ S → l.foldl min u ∈ S := by
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons y ys ih =>
    intro u hl hu
    apply ih (min u y) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rcases min_cases u y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact hu
    · rw [h]; exact hl y (List.mem_cons_self ..)

lemma foldl_max_mem {S : List ℚ} : ∀ (l : List ℚ) (u : ℚ),
    (∀ y ∈ l, y ∈ S) → u ∈ S → l.foldl max u ∈ S := by
  intro l
  induction l with
  | nil => intro u _ hu; exact hu
  | cons y ys ih =>
    intro u hl hu
    apply ih (max u y) (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    rcases max_cases u y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact hu
    · rw [h]; exact hl y (List.mem_cons_self ..)

lemma foldl_min_le : ∀ (l : List ℚ) (u : ℚ),
    (∀ z ∈ l, l.foldl min u ≤ z) ∧ l.foldl min u ≤ u := by
  intro l
  induction l with
  | nil => intro u; exact ⟨fun _ h => by simp at h, le_rfl⟩
  | cons y ys ih =>
    intro u
    obtain ⟨h1, h2⟩ := ih (min u y)
    refine ⟨fun z hz => ?_, h2.trans (min_le_left u y)⟩
    rcases List.mem_cons.mp hz with rfl | hm
    · exact h2.trans (min_le_right u z)
    · exact h1 z hm

lemma foldl_max_ge : ∀ (l : List ℚ) (u : ℚ),
    (∀ z ∈ l, z ≤ l.foldl max u) ∧ u ≤ l.foldl max u := by
  intro l
  induction l with
  | nil => intro u; exact ⟨fun _ h => by simp at h, le_rfl⟩
  | cons y ys ih =>
    intro u
    obtain ⟨h1, h2⟩ := ih (max u y)
    refine ⟨fun z hz => ?_, (le_max_left u y).trans h2⟩
    rcases List.mem_cons.mp hz with rfl | hm
    · exact (le_max_right u z).trans h2
    · exact h1 z hm

lemma pickMinMaxMid_spec {S : List ℚ} (hnd : S.Nodup) (hlen : 3 ≤ S.length) :
    let (a, b, c) := pickMinMaxMid S
    a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < c ∧ c < b := by
  cases S with
  | nil => simp at hlen
  | cons x xs =>
    unfold pickMinMaxMid
    dsimp only
    set a := xs.foldl min x
    set b := xs.foldl max x
    have ha_mem : a ∈ x :: xs :=
      foldl_min_mem xs x (fun _ h => List.mem_cons_of_mem _ h) (List.mem_cons_self ..)
    have hb_mem : b ∈ x :: xs :=
      foldl_max_mem xs x (fun _ h => List.mem_cons_of_mem _ h) (List.mem_cons_self ..)
    have ha_le : ∀ y ∈ x :: xs, a ≤ y := by
      obtain ⟨h1, h2⟩ := foldl_min_le xs x
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact h2
      · exact h1 y hm
    have hb_ge : ∀ y ∈ x :: xs, y ≤ b := by
      obtain ⟨h1, h2⟩ := foldl_max_ge xs x
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact h2
      · exact h1 y hm
    have hex : ∃ y ∈ x :: xs, y ≠ a ∧ y ≠ b := by
      by_contra hall
      push Not at hall
      have hsub : (x :: xs).toFinset ⊆ ({a, b} : Finset ℚ) := by
        intro y hy
        rw [List.mem_toFinset] at hy
        by_cases hya : y = a
        · simp [hya]
        · simp [hall y hy hya]
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at hcard
      have h2 : ({a, b} : Finset ℚ).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨y₀, hy₀_mem, hy₀_a, hy₀_b⟩ := hex
    cases hf : (x :: xs).find? (fun y => decide (y ≠ a ∧ y ≠ b)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf y₀ hy₀_mem
      simp [hy₀_a, hy₀_b] at hnone
    | some c =>
      have hc_mem : c ∈ x :: xs := List.mem_of_find?_eq_some hf
      have hc_p : c ≠ a ∧ c ≠ b := by
        have h := List.find?_some hf
        simpa [decide_eq_true_eq] using h
      simp only [Option.getD_some]
      exact ⟨ha_mem, hb_mem, hc_mem,
        lt_of_le_of_ne (ha_le c hc_mem) hc_p.1.symm,
        lt_of_le_of_ne (hb_ge c hc_mem) hc_p.2⟩

lemma collapseStep_spec {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    let φ := collapseStep a b c
    2 ≤ φ.natDegree ∧
    φ.eval a = 0 ∧
    φ.eval b = 0 ∧
    φ.eval c = 1 ∧
    (∀ w : ℂ, aeval w φ.derivative = 0 → aeval w φ = 0 ∨ aeval w φ = 1) := by
  have hab : a ≠ b := (hac.trans hcb).ne
  set r := (affineMap a b).eval c
  have hr_pos : 0 < r := by
    rw [show r = (affineMap a b).eval c from rfl, affineMap_eval]
    exact div_pos (sub_pos.mpr hac) (sub_pos.mpr (hac.trans hcb))
  have hr_lt_one : r < 1 := by
    rw [show r = (affineMap a b).eval c from rfl, affineMap_eval, div_lt_one (sub_pos.mpr (hac.trans hcb))]
    linarith
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hnum_lt : r.num < (r.den : ℤ) := by
    have := hr_lt_one
    rw [← Rat.num_div_den r, div_lt_one (by positivity)] at this
    exact_mod_cast this
  have hm_pos : 1 ≤ r.num.toNat := by omega
  have hn_pos : 1 ≤ r.den - r.num.toNat := by omega
  have hφ_eq : collapseStep a b c = (belyiPoly r.num.toNat (r.den - r.num.toNat)).comp (affineMap a b) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ_eq, Polynomial.natDegree_comp, belyiPoly_natDegree hm_pos hn_pos, affineMap_natDegree hab]
    omega
  · rw [hφ_eq, Polynomial.eval_comp, affineMap_eval_left, belyiPoly_eval_zero hm_pos]
  · rw [hφ_eq, Polynomial.eval_comp, affineMap_eval_right hab, belyiPoly_eval_one hn_pos]
  · rw [hφ_eq, Polynomial.eval_comp]
    have hle : r.num.toNat ≤ r.den := by omega
    have hden : (r.num.toNat : ℚ) + ((r.den - r.num.toNat : ℕ) : ℚ) = (r.den : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hle
    have hr_eq : r = (r.num.toNat : ℚ) / ((r.num.toNat : ℚ) + ((r.den - r.num.toNat : ℕ) : ℚ)) := by
      rw [hden]
      conv_lhs => rw [← Rat.num_div_den r]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
    have hcrit := belyiPoly_eval_crit hm_pos hn_pos
    rw [← hr_eq] at hcrit
    exact hcrit
  · intro w hw
    rw [hφ_eq, Polynomial.derivative_comp, map_mul, mul_eq_zero] at hw
    rcases hw with hℓ' | hb'
    · exact absurd hℓ' (affineMap_derivative_ne_zero hab w)
    · rw [Polynomial.aeval_comp] at hb'
      rw [hφ_eq, Polynomial.aeval_comp]
      exact belyiPoly_crit_values hm_pos hn_pos _ hb'

lemma collapseStep_card_lt {S : List ℚ} (h3 : 3 ≤ S.dedup.length) :
    let (a, b, c) := pickMinMaxMid S.dedup
    let φ := collapseStep a b c
    (S.dedup.map φ.eval).dedup.length < S.dedup.length := by
  have hnd : S.dedup.Nodup := List.nodup_dedup S
  have hspec := pickMinMaxMid_spec hnd h3
  dsimp only at hspec ⊢
  obtain ⟨ha, hb, hc, hac, hcb⟩ := hspec
  set a := (pickMinMaxMid S.dedup).1
  set b := (pickMinMaxMid S.dedup).2.1
  set c := (pickMinMaxMid S.dedup).2.2
  obtain ⟨_, hφa, hφb, _, _⟩ := collapseStep_spec hac hcb
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _),
    ← List.toFinset_card_of_nodup hnd]
  have hmap : (S.dedup.map (collapseStep a b c).eval).dedup.toFinset =
      S.dedup.toFinset.image (collapseStep a b c).eval := by
    ext x; simp
  rw [hmap]
  exact card_image_lt_of_exists_ne
    ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb, (hac.trans hcb).ne, by rw [hφa, hφb]⟩

/-- Fuel-based Step 2 recursion (instant structural termination). -/
def reduceToZeroOneAux : ℕ → Polynomial ℚ → ℚ → List ℚ → Polynomial ℚ
  | 0, P, r₀, S =>
    match S.dedup.filter (· ≠ r₀) with
    | [] => (X - C r₀).comp P
    | r₁ :: _ => (affineMap r₀ r₁).comp P
  | fuel + 1, P, r₀, S =>
    let Sd := S.dedup
    if 3 ≤ Sd.length then
      let (a, b, c) := pickMinMaxMid Sd
      let φ := collapseStep a b c
      reduceToZeroOneAux fuel (φ.comp P) (φ.eval r₀) (Sd.map φ.eval)
    else
      match Sd.filter (· ≠ r₀) with
      | [] => (X - C r₀).comp P
      | r₁ :: _ => (affineMap r₀ r₁).comp P

def reduceToZeroOne (P : Polynomial ℚ) (r₀ : ℚ) (S : List ℚ) : Polynomial ℚ :=
  reduceToZeroOneAux S.dedup.length P r₀ S

lemma reduceToZeroOne_base_spec (P : Polynomial ℚ) (r₀ : ℚ) (S : List ℚ)
    (hP : 2 ≤ P.natDegree) (hr₀ : r₀ ∈ S) (hsmall : ¬ 3 ≤ S.dedup.length)
    (hcrit : ∀ z : ℂ, aeval z P.derivative = 0 → ∃ r ∈ S, aeval z P = (r : ℂ)) :
    let Q := match S.dedup.filter (· ≠ r₀) with
      | [] => (X - C r₀).comp P
      | r₁ :: _ => (affineMap r₀ r₁).comp P
    2 ≤ Q.natDegree ∧
    (∀ α : ℂ, aeval α P = (r₀ : ℂ) → aeval α Q = 0) ∧
    (∀ z : ℂ, aeval z Q.derivative = 0 → aeval z Q = 0 ∨ aeval z Q = 1) := by
  cases hfilt : S.dedup.filter (· ≠ r₀) with
  | nil =>
    dsimp only
    refine ⟨by rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C]; omega, ?_, ?_⟩
    · intro α hα; rw [Polynomial.aeval_comp, hα]; simp
    · intro z hz
      rw [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, Polynomial.one_comp, mul_one] at hz
      obtain ⟨r, hr, hval⟩ := hcrit z hz
      have hr_eq : r = r₀ := by
        by_contra hne
        have hmem : r ∈ S.dedup.filter (· ≠ r₀) :=
          List.mem_filter.mpr ⟨List.mem_dedup.mpr hr, decide_eq_true hne⟩
        rw [hfilt] at hmem
        simp at hmem
      left
      rw [Polynomial.aeval_comp, hval, hr_eq]; simp
  | cons r₁ rest =>
    dsimp only
    have hr₁_mem : r₁ ∈ S.dedup ∧ r₁ ≠ r₀ := by
      have hmem : r₁ ∈ S.dedup.filter (· ≠ r₀) := hfilt ▸ List.mem_cons_self ..
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hmem
      exact ⟨h1, of_decide_eq_true h2⟩
    have hne : r₀ ≠ r₁ := hr₁_mem.2.symm
    refine ⟨by rw [Polynomial.natDegree_comp, affineMap_natDegree hne]; omega, ?_, ?_⟩
    · intro α hα
      rw [Polynomial.aeval_comp, hα, aeval_ratCast, affineMap_eval_left, Rat.cast_zero]
    · intro z hz
      rw [Polynomial.derivative_comp, map_mul, mul_eq_zero] at hz
      rcases hz with hP' | hℓ'
      · obtain ⟨r, hr, hval⟩ := hcrit z hP'
        have hr_cases : r = r₀ ∨ r = r₁ := by
          by_cases h0 : r = r₀
          · exact Or.inl h0
          · right
            have hmem : r ∈ S.dedup.filter (· ≠ r₀) :=
              List.mem_filter.mpr ⟨List.mem_dedup.mpr hr, decide_eq_true h0⟩
            rw [hfilt] at hmem
            rcases List.mem_cons.mp hmem with rfl | hrest
            · rfl
            · exfalso
              have hnd_f : (r₁ :: rest).Nodup := hfilt ▸ (List.nodup_dedup S).filter _
              have hrr₁ : r ≠ r₁ := by
                intro heq; subst heq
                exact (List.nodup_cons.mp hnd_f).1 hrest
              have hr_mem : r ∈ S.dedup := List.mem_dedup.mpr hr
              have hr₀_mem : r₀ ∈ S.dedup := List.mem_dedup.mpr hr₀
              have hsub : ({r₀, r₁, r} : Finset ℚ) ⊆ S.dedup.toFinset := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rw [List.mem_toFinset]
                rcases hx with rfl | rfl | rfl
                · exact hr₀_mem
                · exact hr₁_mem.1
                · exact hr_mem
              have hcard := Finset.card_le_card hsub
              rw [List.toFinset_card_of_nodup (List.nodup_dedup S)] at hcard
              have h3' : ({r₀, r₁, r} : Finset ℚ).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [hrr₁.symm]
                · simp [hne, Ne.symm h0]
              omega
        rw [Polynomial.aeval_comp, hval, aeval_ratCast]
        rcases hr_cases with rfl | rfl
        · left; rw [affineMap_eval_left, Rat.cast_zero]
        · right; rw [affineMap_eval_right hne, Rat.cast_one]
      · rw [Polynomial.aeval_comp] at hℓ'
        exact absurd hℓ' (affineMap_derivative_ne_zero hne _)

lemma reduceToZeroOneAux_spec : ∀ (fuel : ℕ) (P : Polynomial ℚ) (r₀ : ℚ) (S : List ℚ),
    S.dedup.length ≤ fuel →
    2 ≤ P.natDegree → r₀ ∈ S →
    (∀ z : ℂ, aeval z P.derivative = 0 → ∃ r ∈ S, aeval z P = (r : ℂ)) →
    let Q := reduceToZeroOneAux fuel P r₀ S
    2 ≤ Q.natDegree ∧
    (∀ α : ℂ, aeval α P = (r₀ : ℂ) → aeval α Q = 0) ∧
    (∀ z : ℂ, aeval z Q.derivative = 0 → aeval z Q = 0 ∨ aeval z Q = 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro P r₀ S hfuel hP hr₀ hcrit
    exact reduceToZeroOne_base_spec P r₀ S hP hr₀ (by omega) hcrit
  | succ fuel ih =>
    intro P r₀ S hfuel hP hr₀ hcrit
    unfold reduceToZeroOneAux
    dsimp only
    split_ifs with h3
    · have hnd : S.dedup.Nodup := List.nodup_dedup S
      have hspec := pickMinMaxMid_spec hnd h3
      dsimp only at hspec
      obtain ⟨ha, hb, hc, hac, hcb⟩ := hspec
      set a := (pickMinMaxMid S.dedup).1
      set b := (pickMinMaxMid S.dedup).2.1
      set c := (pickMinMaxMid S.dedup).2.2
      set φ := collapseStep a b c
      obtain ⟨hφ_deg, hφa, _, hφc, hφ_crit_val⟩ := collapseStep_spec hac hcb
      have hφP_deg : 2 ≤ (φ.comp P).natDegree := by
        rw [Polynomial.natDegree_comp]
        nlinarith
      have hφ_crit : ∀ z : ℂ, aeval z (φ.comp P).derivative = 0 →
          ∃ s ∈ S.dedup.map φ.eval, aeval z (φ.comp P) = (s : ℂ) := by
        intro z hz
        rw [Polynomial.derivative_comp, map_mul, mul_eq_zero] at hz
        rcases hz with hP' | hφ'
        · obtain ⟨s, hs, hval⟩ := hcrit z hP'
          refine ⟨φ.eval s, List.mem_map_of_mem (List.mem_dedup.mpr hs), ?_⟩
          rw [Polynomial.aeval_comp, hval, aeval_ratCast]
        · rw [Polynomial.aeval_comp] at hφ'
          have hφ_val := hφ_crit_val (aeval z P) hφ'
          rw [Polynomial.aeval_comp]
          rcases hφ_val with h0 | h1
          · exact ⟨0, hφa ▸ List.mem_map_of_mem ha, by rw [Rat.cast_zero]; exact h0⟩
          · exact ⟨1, hφc ▸ List.mem_map_of_mem hc, by rw [Rat.cast_one]; exact h1⟩
      have hlt : (S.dedup.map φ.eval).dedup.length < S.dedup.length := collapseStep_card_lt h3
      have hih := ih (φ.comp P) (φ.eval r₀) (S.dedup.map φ.eval) (by omega)
        hφP_deg (List.mem_map_of_mem (List.mem_dedup.mpr hr₀)) hφ_crit
      dsimp only at hih ⊢
      refine ⟨hih.1, ?_, hih.2.2⟩
      intro α hα
      apply hih.2.1 α
      rw [Polynomial.aeval_comp, hα, aeval_ratCast]
    · exact reduceToZeroOne_base_spec P r₀ S hP hr₀ h3 hcrit

/-- Full explicit Belyi polynomial over `ℚ` associated to an integer polynomial `f` of degree `≥ 2`. -/
def belyiPolyQ (f : Polynomial ℤ) : Polynomial ℚ :=
  let P₀ := f.map (Int.castRingHom ℚ)
  let (T, S) := step1Aux P₀
  let P₁ := T.comp P₀
  let r₀ := T.eval 0
  reduceToZeroOne P₁ r₀ (r₀ :: S)

theorem belyiPolyQ_spec (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree) :
    let P := belyiPolyQ f
    2 ≤ P.natDegree ∧
    (∀ α : ℂ, aeval α f = 0 → aeval α P = 0) ∧
    (∀ z : ℂ, aeval z P.derivative = 0 → aeval z P = 0 ∨ aeval z P = 1) := by
  unfold belyiPolyQ reduceToZeroOne
  set P₀ := f.map (Int.castRingHom ℚ)
  have hP₀_deg : P₀.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have h1 : 1 ≤ P₀.natDegree := by omega
  have hs1 := step1Aux_spec P₀ h1
  dsimp only at hs1
  set T := (step1Aux P₀).1
  set S := (step1Aux P₀).2
  have hP₁_deg : 2 ≤ (T.comp P₀).natDegree := by
    rw [Polynomial.natDegree_comp]
    nlinarith [hs1.1]
  have hcrit : ∀ z : ℂ, aeval z (T.comp P₀).derivative = 0 →
      ∃ r ∈ T.eval 0 :: S, aeval z (T.comp P₀) = (r : ℂ) := by
    intro z hz
    obtain ⟨r, hr, hval⟩ := hs1.2 z hz
    exact ⟨r, List.mem_cons_of_mem _ hr, hval⟩
  have hs2 := reduceToZeroOneAux_spec (T.eval 0 :: S).dedup.length
    (T.comp P₀) (T.eval 0) (T.eval 0 :: S) le_rfl
    hP₁_deg (List.mem_cons_self ..) hcrit
  dsimp only at hs2 ⊢
  refine ⟨hs2.1, ?_, hs2.2.2⟩
  intro α hα
  apply hs2.2.1 α
  rw [Polynomial.aeval_comp]
  have hP₀α : aeval α P₀ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hring : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [hring]
    simpa [Polynomial.aeval_def] using hα
  rw [hP₀α, ← Rat.cast_zero, aeval_ratCast]

end EffectiveRoth.Belyi
