module

public import Mathlib
public import FormalConjecturesProofs.SchanuelInterface

@[expose] public section

/-!
# Conditional Proofs of Schanuel Transcendence Conjectures

Proves all 13 transcendence conjectures from `FormalConjectures/Wikipedia/Transcendental.lean`
assuming `SchanuelConjecture`.
-/

namespace FormalConjecturesProofs

open IntermediateField

section LinearIndepHelpers

/-- Map a `ℚ`-linearly independent family in `ℝ` to `ℂ`. -/
private theorem linearIndependent_ofReal {ι : Type*} {r : ι → ℝ} (hr : LinearIndependent ℚ r) :
    LinearIndependent ℚ (fun i ↦ (r i : ℂ)) :=
  hr.map' (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
    (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)

/-- A family `Fin.cons (Complex.I * r₀) (fun j ↦ (r j : ℂ))` is `ℚ`-linearly independent
whenever `r₀ ≠ 0` and `r : Fin k → ℝ` is `ℚ`-linearly independent. -/
private theorem linearIndependent_I_mul_cons {k : ℕ} {r₀ : ℝ} (hr₀ : r₀ ≠ 0)
    {r : Fin k → ℝ} (hr : LinearIndependent ℚ r) :
    LinearIndependent ℚ (Fin.cons (Complex.I * (r₀ : ℂ)) (fun j ↦ (r j : ℂ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have him := congrArg Complex.im hc
  have hc0 : c 0 = 0 := by
    have hre_im : Complex.im (c 0 • (Complex.I * (r₀ : ℂ))) = (c 0 : ℝ) * r₀ := by
      simp [Algebra.smul_def]
    have hsum_im : Complex.im (∑ i : Fin k, c i.succ • (r i : ℂ)) = 0 := by
      simp [Algebra.smul_def]
    rw [Complex.add_im, hre_im, hsum_im, add_zero, Complex.zero_im] at him
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hr₀)
  have hreal : ∑ i : Fin k, c i.succ • r i = 0 := by
    apply Complex.ofReal_injective
    have hc' := hc
    simp only [hc0, zero_smul, zero_add] at hc'
    simpa [Algebra.smul_def] using hc'
  have hcsucc := (Fintype.linearIndependent_iff.mp hr) (fun i ↦ c i.succ) hreal
  intro i
  refine Fin.cases hc0 (fun j ↦ hcsucc j) i

/-- A singleton `fun _ : Fin 1 ↦ x` in `ℝ` is `ℚ`-linearly independent if `x ≠ 0`. -/
private theorem linearIndependent_singleton_real {x : ℝ} (hx : x ≠ 0) :
    LinearIndependent ℚ (fun _ : Fin 1 ↦ x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_one] at hc
  have hc' : (c 0 : ℝ) * x = 0 := by simpa [Algebra.smul_def] using hc
  have hc0 : c 0 = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hc').resolve_right hx)
  fin_cases i
  exact hc0

/-- `![a, b]` in `ℝ` is `ℚ`-linearly independent if `a ≠ 0` and `Irrational (b / a)`. -/
private theorem linearIndependent_pair_of_irrational_div {a b : ℝ} (ha : a ≠ 0)
    (hirr : Irrational (b / a)) : LinearIndependent ℚ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hc' : (c 0 : ℝ) * a + (c 1 : ℝ) * b = 0 := by
    simpa [Algebra.smul_def] using hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hirr
    refine ⟨-c 0 / c 1, ?_⟩
    have hc1r : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    push_cast
    field_simp
    linarith [hc']
  have hc0 : c 0 = 0 := by
    simp only [hc1, Rat.cast_zero, zero_mul, add_zero] at hc'
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hc').resolve_right ha)
  intro i
  fin_cases i <;> assumption

/-- Scaling a `ℚ`-linearly independent family in `ℝ` by a nonzero `s : ℝ` preserves
`ℚ`-linear independence. -/
private theorem linearIndependent_mul_const {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : LinearIndependent ℚ f) {s : ℝ} (hs : s ≠ 0) :
    LinearIndependent ℚ (fun i ↦ f i * s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply (Fintype.linearIndependent_iff.mp hf) c
  have hc' : (∑ i, c i • f i) * s = 0 := by
    simpa [Algebra.smul_def, Finset.sum_mul, mul_assoc] using hc
  exact (mul_eq_zero.mp hc').resolve_right hs

/-- If `v : Fin (k + 2) → ℝ` is `ℚ`-algebraically independent, then
`Fin.cons 1 (fun i : Fin (k + 1) ↦ v i.succ)` is `ℚ`-linearly independent. -/
private theorem linearIndependent_cons_one_of_algebraicIndependent {k : ℕ}
    {v : Fin (k + 2) → ℝ} (hv : AlgebraicIndependent ℚ v) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) (fun i : Fin (k + 1) ↦ v i.succ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : MvPolynomial (Fin (k + 2)) ℚ :=
    MvPolynomial.C (c 0) +
      ∑ i : Fin (k + 1), MvPolynomial.monomial (Finsupp.single i.succ 1) (c i.succ)
  have hp0 : p = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hv
    rw [map_zero, map_add, MvPolynomial.aeval_C, map_sum]
    have hsum : (∑ x : Fin (k + 1),
          MvPolynomial.aeval v (MvPolynomial.monomial (Finsupp.single x.succ 1) (c x.succ))) =
        ∑ x : Fin (k + 1), c x.succ • v x.succ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MvPolynomial.aeval_monomial]
      simp [Algebra.smul_def]
    rw [hsum]
    rw [Fin.sum_univ_succ] at hc
    simpa [Algebra.smul_def] using hc
  have h0_ne : ∀ j : Fin (k + 1), (0 : Fin (k + 2) →₀ ℕ) ≠ Finsupp.single j.succ 1 := by
    intro j h
    have := congrArg (fun f : Fin (k + 2) →₀ ℕ ↦ f j.succ) h
    simp at this
  have hc0 : c 0 = 0 := by
    have := congrArg (fun q : MvPolynomial (Fin (k + 2)) ℚ ↦ q.coeff 0) hp0
    simp [p, fun x ↦ (h0_ne x).symm] at this
    exact this
  have hcsucc : ∀ j : Fin (k + 1), c j.succ = 0 := by
    intro j
    have := congrArg (fun q : MvPolynomial (Fin (k + 2)) ℚ ↦ q.coeff (Finsupp.single j.succ 1)) hp0
    simp [p, h0_ne j] at this
    have hsum : (∑ x : Fin (k + 1),
          if Finsupp.single x.succ 1 = Finsupp.single j.succ 1 then c x.succ else 0) =
        c j.succ := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        have hne : Finsupp.single b.succ 1 ≠ Finsupp.single j.succ 1 := by
          intro h
          have := congrArg (fun f : Fin (k + 2) →₀ ℕ ↦ f b.succ) h
          simp [Fin.succ_inj.ne.mpr hb] at this
        simp [hne]
      · simp
    rw [hsum] at this
    exact this
  intro i
  exact Fin.cases hc0 hcsucc i

end LinearIndepHelpers

section AuxiliaryIdentities

private lemma pi_gt_one : (1 : ℝ) < Real.pi := by
  linarith [Real.two_le_pi]

private lemma log_pi_pos : 0 < Real.log Real.pi :=
  Real.log_pos pi_gt_one

private lemma log_pi_ne_zero : Real.log Real.pi ≠ 0 :=
  log_pi_pos.ne'

private lemma exp_I_mul_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm]
  exact Complex.exp_pi_mul_I

private lemma exp_one_coe : Complex.exp (1 : ℂ) = (Real.exp 1 : ℂ) := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp]

private lemma exp_log_of_pos {x : ℝ} (hx : 0 < x) : Complex.exp (Real.log x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log hx]

private lemma exp_mul_log_pi (r : ℝ) :
    Complex.exp ((r * Real.log Real.pi : ℝ) : ℂ) = ((Real.pi ^ r : ℝ) : ℂ) := by
  rw [← Complex.ofReal_exp, Real.rpow_def_of_pos Real.pi_pos r, mul_comm]

end AuxiliaryIdentities

section MainTheorems

/-- `e` and `π` (viewed in `ℂ`) are algebraically independent over `ℚ` under Schanuel. -/
theorem algebraicIndependent_e_pi_complex (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![(Real.exp 1 : ℂ), (Real.pi : ℂ)] := by
  let z : Fin 2 → ℂ := Fin.cons (Complex.I * Real.pi) (fun _ : Fin 1 ↦ (1 : ℂ))
  have hz : LinearIndependent ℚ z :=
    linearIndependent_I_mul_cons Real.pi_ne_zero (linearIndependent_singleton_real one_ne_zero)
  let y : Fin 2 → ℂ := ![(Real.exp 1 : ℂ), (Real.pi : ℂ)]
  apply algebraicIndependent_of_schanuel hS z hz y
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have he : (Real.exp 1 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
  have hpi : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
  rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · fin_cases i
    · exact isAlgebraic_I_mul_of_mem hpi
    · dsimp [z]; simpa using isAlgebraic_ratCast K 1
  · fin_cases i
    · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
      rw [exp_I_mul_pi]
      simpa using isAlgebraic_ratCast K (-1)
    · change IsAlgebraic K (Complex.exp (1 : ℂ))
      rw [exp_one_coe]
      exact isAlgebraic_of_mem he

/-- `e + π` is transcendental over `ℚ`. -/
theorem exp_add_pi_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.exp 1 + Real.pi) := by
  let z : Fin 2 → ℂ := Fin.cons (Complex.I * Real.pi) (fun _ : Fin 1 ↦ (1 : ℂ))
  have hz : LinearIndependent ℚ z :=
    linearIndependent_I_mul_cons Real.pi_ne_zero (linearIndependent_singleton_real one_ne_zero)
  let y : Fin 2 → ℂ := ![(Real.exp 1 : ℂ), ((Real.exp 1 + Real.pi : ℝ) : ℂ)]
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have he : (Real.exp 1 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hsum : ((Real.exp 1 + Real.pi : ℝ) : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    have hpi : (Real.pi : ℂ) ∈ K := by
      have : (Real.pi : ℂ) = ((Real.exp 1 + Real.pi : ℝ) : ℂ) - (Real.exp 1 : ℂ) := by
        push_cast; ring
      rw [this]
      exact K.sub_mem hsum he
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_I_mul_of_mem hpi
      · dsimp [z]; simpa using isAlgebraic_ratCast K 1
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
        rw [exp_I_mul_pi]
        simpa using isAlgebraic_ratCast K (-1)
      · change IsAlgebraic K (Complex.exp (1 : ℂ))
        rw [exp_one_coe]
        exact isAlgebraic_of_mem he
  exact transcendental_of_complex (hy.transcendental 1)

/-- `e * π` is transcendental over `ℚ`. -/
theorem exp_mul_pi_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.exp 1 * Real.pi) := by
  let z : Fin 2 → ℂ := Fin.cons (Complex.I * Real.pi) (fun _ : Fin 1 ↦ (1 : ℂ))
  have hz : LinearIndependent ℚ z :=
    linearIndependent_I_mul_cons Real.pi_ne_zero (linearIndependent_singleton_real one_ne_zero)
  let y : Fin 2 → ℂ := ![(Real.exp 1 : ℂ), ((Real.exp 1 * Real.pi : ℝ) : ℂ)]
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have he : (Real.exp 1 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hmul : ((Real.exp 1 * Real.pi : ℝ) : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    have hpi : (Real.pi : ℂ) ∈ K := by
      have : (Real.pi : ℂ) = ((Real.exp 1 * Real.pi : ℝ) : ℂ) / (Real.exp 1 : ℂ) := by
        rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 1))]
      rw [this]
      exact K.div_mem hmul he
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_I_mul_of_mem hpi
      · dsimp [z]; simpa using isAlgebraic_ratCast K 1
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
        rw [exp_I_mul_pi]
        simpa using isAlgebraic_ratCast K (-1)
      · change IsAlgebraic K (Complex.exp (1 : ℂ))
        rw [exp_one_coe]
        exact isAlgebraic_of_mem he
  exact transcendental_of_complex (hy.transcendental 1)

/-- `exp (π ^ 2)` is transcendental over `ℚ`. -/
theorem exp_pow_pi_sq_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) := by
  let z : Fin 2 → ℂ := Fin.cons (Complex.I * Real.pi) (fun _ : Fin 1 ↦ ((Real.pi ^ 2 : ℝ) : ℂ))
  have hz : LinearIndependent ℚ z :=
    linearIndependent_I_mul_cons Real.pi_ne_zero
      (linearIndependent_singleton_real (pow_ne_zero 2 Real.pi_ne_zero))
  let y : Fin 2 → ℂ := ![(Real.pi : ℂ), (Real.exp (Real.pi ^ 2) : ℂ)]
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have hpi : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hexp : (Real.exp (Real.pi ^ 2) : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_I_mul_of_mem hpi
      · change IsAlgebraic K ((Real.pi ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_pow]
        exact isAlgebraic_of_mem (K.pow_mem hpi 2)
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
        rw [exp_I_mul_pi]
        simpa using isAlgebraic_ratCast K (-1)
      · change IsAlgebraic K (Complex.exp ((Real.pi ^ 2 : ℝ) : ℂ))
        rw [← Complex.ofReal_exp]
        exact isAlgebraic_of_mem hexp
  exact transcendental_of_complex (hy.transcendental 1)

/-- `exp (exp 1)` is transcendental over `ℚ`. -/
theorem exp_exp_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.exp (Real.exp 1)) := by
  have he_irr : Irrational (Real.exp 1) :=
    (transcendental_of_complex ((algebraicIndependent_e_pi_complex hS).transcendental 0)).irrational
  have hzR : LinearIndependent ℚ ![1, Real.exp 1] :=
    linearIndependent_pair_of_irrational_div one_ne_zero (by simpa using he_irr)
  let z : Fin 2 → ℂ := fun i ↦ (![1, Real.exp 1] i : ℂ)
  have hz : LinearIndependent ℚ z := linearIndependent_ofReal hzR
  let y : Fin 2 → ℂ := ![(Real.exp 1 : ℂ), (Real.exp (Real.exp 1) : ℂ)]
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have he : (Real.exp 1 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hee : (Real.exp (Real.exp 1) : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · simpa [z] using isAlgebraic_ratCast K 1
      · simpa [z] using isAlgebraic_of_mem he
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (1 : ℂ))
        rw [exp_one_coe]
        exact isAlgebraic_of_mem he
      · change IsAlgebraic K (Complex.exp (Real.exp 1 : ℂ))
        rw [← Complex.ofReal_exp]
        exact isAlgebraic_of_mem hee
  exact transcendental_of_complex (hy.transcendental 1)

/-- `π` and `log π` (viewed in `ℂ`) are algebraically independent over `ℚ`. -/
private theorem algebraicIndependent_pi_log_pi_complex (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)] := by
  let z : Fin 2 → ℂ := Fin.cons (Complex.I * Real.pi) (fun _ : Fin 1 ↦ (Real.log Real.pi : ℂ))
  have hz : LinearIndependent ℚ z :=
    linearIndependent_I_mul_cons Real.pi_ne_zero (linearIndependent_singleton_real log_pi_ne_zero)
  let y : Fin 2 → ℂ := ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)]
  apply algebraicIndependent_of_schanuel hS z hz y
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have hpi : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
  have hlog : (Real.log Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
  rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · fin_cases i
    · exact isAlgebraic_I_mul_of_mem hpi
    · exact isAlgebraic_of_mem hlog
  · fin_cases i
    · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
      rw [exp_I_mul_pi]
      simpa using isAlgebraic_ratCast K (-1)
    · change IsAlgebraic K (Complex.exp (Real.log Real.pi : ℂ))
      rw [exp_log_of_pos Real.pi_pos]
      exact isAlgebraic_of_mem hpi

/-- `log π` is transcendental over `ℚ`. -/
theorem rlog_pi_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.log Real.pi) :=
  transcendental_of_complex ((algebraicIndependent_pi_log_pi_complex hS).transcendental 1)

/-- `π ^ e` is transcendental over `ℚ`. -/
theorem pi_pow_exp_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.pi ^ (Real.exp 1)) := by
  have hlog_irr : Irrational (Real.log Real.pi) := (rlog_pi_transcendental hS).irrational
  have h3_alg : AlgebraicIndependent ℚ ![(Real.exp 1 : ℂ), (Real.pi : ℂ), (Real.log Real.pi : ℂ)] := by
    let z : Fin 3 → ℂ := Fin.cons (Complex.I * Real.pi) (fun i ↦ (![1, Real.log Real.pi] i : ℂ))
    have hzR : LinearIndependent ℚ ![1, Real.log Real.pi] :=
      linearIndependent_pair_of_irrational_div one_ne_zero (by simpa using hlog_irr)
    have hz : LinearIndependent ℚ z := linearIndependent_I_mul_cons Real.pi_ne_zero hzR
    let y : Fin 3 → ℂ := ![(Real.exp 1 : ℂ), (Real.pi : ℂ), (Real.log Real.pi : ℂ)]
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have he : (Real.exp 1 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hpi : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    have hlog : (Real.log Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨2, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_I_mul_of_mem hpi
      · simpa [z] using isAlgebraic_ratCast K 1
      · exact isAlgebraic_of_mem hlog
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
        rw [exp_I_mul_pi]
        simpa using isAlgebraic_ratCast K (-1)
      · change IsAlgebraic K (Complex.exp (1 : ℂ))
        rw [exp_one_coe]
        exact isAlgebraic_of_mem he
      · change IsAlgebraic K (Complex.exp (Real.log Real.pi : ℂ))
        rw [exp_log_of_pos Real.pi_pos]
        exact isAlgebraic_of_mem hpi
  have h3R : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi, Real.log Real.pi] := by
    apply algebraicIndependent_of_complex
    convert h3_alg using 1
    ext i
    fin_cases i <;> rfl
  have hzR4 : LinearIndependent ℚ ![1, Real.log Real.pi, Real.exp 1 * Real.log Real.pi] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let v : Fin 3 → ℝ := ![Real.exp 1, Real.pi, Real.log Real.pi]
    let p : MvPolynomial (Fin 3) ℚ :=
      MvPolynomial.C (c 0) + MvPolynomial.monomial (Finsupp.single 2 1) (c 1) +
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) (c 2)
    have hp0 : p = 0 := by
      apply algebraicIndependent_iff_injective_aeval.mp h3R
      rw [Fin.sum_univ_three] at hc
      simp only [p, map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_monomial, map_zero,
        Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at hc ⊢
      have hprod : (Finsupp.prod (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1)
          fun x e ↦ v x ^ e) = Real.exp 1 * Real.log Real.pi := by
        rw [Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)]
        simp [v]
      simp only [v] at hprod ⊢
      rw [hprod]
      simpa [mul_assoc] using hc
    have hne02_0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
    have hne0_2 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h; simp at this
    have hne02_2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠ Finsupp.single 2 1 := by
      intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp at this
    have hc0 : c 0 = 0 := by
      have := congrArg (fun q : MvPolynomial (Fin 3) ℚ ↦ q.coeff 0) hp0
      simpa [p, MvPolynomial.coeff_monomial, hne0_2.symm, hne02_0.symm] using this
    have hc1 : c 1 = 0 := by
      have := congrArg (fun q : MvPolynomial (Fin 3) ℚ ↦ q.coeff (Finsupp.single 2 1)) hp0
      simpa [p, MvPolynomial.coeff_monomial, hne0_2, hne02_2] using this
    have hc2 : c 2 = 0 := by
      have := congrArg
        (fun q : MvPolynomial (Fin 3) ℚ ↦ q.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)) hp0
      simpa [p, MvPolynomial.coeff_monomial, hne02_0, hne02_2.symm] using this
    intro i
    fin_cases i <;> assumption
  let z4 : Fin 4 → ℂ :=
    Fin.cons (Complex.I * Real.pi) (fun i ↦ (![1, Real.log Real.pi, Real.exp 1 * Real.log Real.pi] i : ℂ))
  have hz4 : LinearIndependent ℚ z4 := linearIndependent_I_mul_cons Real.pi_ne_zero hzR4
  let y4 : Fin 4 → ℂ :=
    ![(Real.exp 1 : ℂ), (Real.pi : ℂ), (Real.log Real.pi : ℂ), ((Real.pi ^ Real.exp 1 : ℝ) : ℂ)]
  have hy4 : AlgebraicIndependent ℚ y4 := by
    apply algebraicIndependent_of_schanuel hS z4 hz4 y4
    let K := IntermediateField.adjoin ℚ (Set.range y4)
    have he : (Real.exp 1 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y4) ⟨0, rfl⟩
    have hpi : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y4) ⟨1, rfl⟩
    have hlog : (Real.log Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y4) ⟨2, rfl⟩
    have hpow : ((Real.pi ^ Real.exp 1 : ℝ) : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y4) ⟨3, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_I_mul_of_mem hpi
      · simpa [z4] using isAlgebraic_ratCast K 1
      · exact isAlgebraic_of_mem hlog
      · change IsAlgebraic K ((Real.exp 1 * Real.log Real.pi : ℝ) : ℂ)
        rw [Complex.ofReal_mul]
        exact isAlgebraic_of_mem (K.mul_mem he hlog)
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
        rw [exp_I_mul_pi]
        simpa using isAlgebraic_ratCast K (-1)
      · change IsAlgebraic K (Complex.exp (1 : ℂ))
        rw [exp_one_coe]
        exact isAlgebraic_of_mem he
      · change IsAlgebraic K (Complex.exp (Real.log Real.pi : ℂ))
        rw [exp_log_of_pos Real.pi_pos]
        exact isAlgebraic_of_mem hpi
      · change IsAlgebraic K (Complex.exp ((Real.exp 1 * Real.log Real.pi : ℝ) : ℂ))
        rw [exp_mul_log_pi]
        exact isAlgebraic_of_mem hpow
  exact transcendental_of_complex (by simpa [y4] using hy4.transcendental 3)

/-- `π ^ √2` is transcendental over `ℚ`. -/
theorem pi_pow_sqrt_two_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.pi ^ √2) := by
  have hzR : LinearIndependent ℚ ![Real.log Real.pi, √2 * Real.log Real.pi] := by
    refine linearIndependent_pair_of_irrational_div log_pi_ne_zero ?_
    simpa [mul_div_cancel_right₀ _ log_pi_ne_zero] using irrational_sqrt_two
  let z : Fin 3 → ℂ :=
    Fin.cons (Complex.I * Real.pi) (fun i ↦ (![Real.log Real.pi, √2 * Real.log Real.pi] i : ℂ))
  have hz : LinearIndependent ℚ z := linearIndependent_I_mul_cons Real.pi_ne_zero hzR
  let y : Fin 3 → ℂ := ![(Real.pi : ℂ), (Real.log Real.pi : ℂ), ((Real.pi ^ √2 : ℝ) : ℂ)]
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have hpi : (Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hlog : (Real.log Real.pi : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    have hpow : ((Real.pi ^ √2 : ℝ) : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨2, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_I_mul_of_mem hpi
      · exact isAlgebraic_of_mem hlog
      · change IsAlgebraic K ((√2 * Real.log Real.pi : ℝ) : ℂ)
        rw [Complex.ofReal_mul]
        exact isAlgebraic_sqrt_two_mul_of_mem hlog
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
        rw [exp_I_mul_pi]
        simpa using isAlgebraic_ratCast K (-1)
      · change IsAlgebraic K (Complex.exp (Real.log Real.pi : ℂ))
        rw [exp_log_of_pos Real.pi_pos]
        exact isAlgebraic_of_mem hpi
      · change IsAlgebraic K (Complex.exp ((√2 * Real.log Real.pi : ℝ) : ℂ))
        rw [exp_mul_log_pi]
        exact isAlgebraic_of_mem hpow
  exact transcendental_of_complex (by simpa [y] using hy.transcendental 2)

/-- Power tower of `π`: `piTower 0 = π`, `piTower (k + 1) = π ^ (piTower k)`. -/
private noncomputable def piTower : ℕ → ℝ
  | 0 => Real.pi
  | k + 1 => Real.pi ^ piTower k

private noncomputable def piTowerVec (k : ℕ) : Fin (k + 2) → ℝ :=
  Fin.cons (Real.log Real.pi) (fun i : Fin (k + 1) ↦ piTower i)

private theorem algebraicIndependent_piTowerVec (hS : SchanuelConjecture) (k : ℕ) :
    AlgebraicIndependent ℚ (fun i ↦ (piTowerVec k i : ℂ)) := by
  induction k with
  | zero =>
    have hbase := algebraicIndependent_pi_log_pi_complex hS
    have hswap : (fun i : Fin 2 ↦ (piTowerVec 0 i : ℂ)) =
        ![(Real.pi : ℂ), (Real.log Real.pi : ℂ)] ∘ Equiv.swap 0 1 := by
      ext i
      fin_cases i <;> simp [piTowerVec, piTower]
    rw [hswap]
    exact hbase.comp _ (Equiv.injective _)
  | succ k ih =>
    have ihR : AlgebraicIndependent ℚ (piTowerVec k) := algebraicIndependent_of_complex ih
    let s : Fin (k + 2) → ℝ := Fin.cons (1 : ℝ) (fun i : Fin (k + 1) ↦ piTowerVec k i.succ)
    have hs : LinearIndependent ℚ s :=
      linearIndependent_cons_one_of_algebraicIndependent ihR
    let r : Fin (k + 2) → ℝ := fun i ↦ s i * Real.log Real.pi
    have hr : LinearIndependent ℚ r := linearIndependent_mul_const hs log_pi_ne_zero
    let z : Fin (k + 3) → ℂ := Fin.cons (Complex.I * Real.pi) (fun i ↦ (r i : ℂ))
    have hz : LinearIndependent ℚ z := linearIndependent_I_mul_cons Real.pi_ne_zero hr
    let y : Fin (k + 3) → ℂ := fun i ↦ (piTowerVec (k + 1) i : ℂ)
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have hlog : (Real.log Real.pi : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, by simp [y, piTowerVec]⟩
    have htow : ∀ j : Fin (k + 2), (piTower j : ℂ) ∈ K := fun j ↦
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨j.succ, by simp [y, piTowerVec]⟩
    have hpi : (Real.pi : ℂ) ∈ K := by simpa [piTower] using htow 0
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact isAlgebraic_I_mul_of_mem hpi
      · refine Fin.cases ?_ (fun l ↦ ?_) j
        · change IsAlgebraic K ((1 * Real.log Real.pi : ℝ) : ℂ)
          rw [one_mul]
          exact isAlgebraic_of_mem hlog
        · change IsAlgebraic K ((piTower l * Real.log Real.pi : ℝ) : ℂ)
          rw [Complex.ofReal_mul]
          exact isAlgebraic_of_mem (K.mul_mem (htow l.castSucc) hlog)
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · change IsAlgebraic K (Complex.exp (Complex.I * Real.pi))
        rw [exp_I_mul_pi]
        simpa using isAlgebraic_ratCast K (-1)
      · refine Fin.cases ?_ (fun l ↦ ?_) j
        · change IsAlgebraic K (Complex.exp ((1 * Real.log Real.pi : ℝ) : ℂ))
          rw [one_mul, exp_log_of_pos Real.pi_pos]
          exact isAlgebraic_of_mem hpi
        · change IsAlgebraic K (Complex.exp ((piTower l * Real.log Real.pi : ℝ) : ℂ))
          rw [exp_mul_log_pi]
          exact isAlgebraic_of_mem (htow l.succ)

/-- `π ^ π` is transcendental over `ℚ`. -/
theorem pi_pow_pi_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.pi ^ Real.pi) := by
  have h := transcendental_of_complex ((algebraicIndependent_piTowerVec hS 1).transcendental 2)
  have heq : piTowerVec 1 2 = Real.pi ^ Real.pi := rfl
  rwa [heq] at h

/-- `π ^ (π ^ π)` is transcendental over `ℚ`. -/
theorem pi_pow_pi_pow_pi_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.pi ^ (Real.pi ^ Real.pi)) := by
  have h := transcendental_of_complex ((algebraicIndependent_piTowerVec hS 2).transcendental 3)
  have heq : piTowerVec 2 3 = Real.pi ^ (Real.pi ^ Real.pi) := rfl
  rwa [heq] at h

/-- `π ^ (π ^ (π ^ π))` is transcendental over `ℚ`. -/
theorem pi_pow_pi_pow_pi_pow_pi_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.pi ^ (Real.pi ^ (Real.pi ^ Real.pi))) := by
  have h := transcendental_of_complex ((algebraicIndependent_piTowerVec hS 3).transcendental 4)
  have heq : piTowerVec 3 4 = Real.pi ^ (Real.pi ^ (Real.pi ^ Real.pi)) := rfl
  rwa [heq] at h

/-- `π ^ π ^ π ^ π` is not an integer. -/
theorem pi_pow_pi_pow_pi_pow_pi_not_integer (hS : SchanuelConjecture) :
    ¬ ∃ (n : ℤ), Real.pi ^ Real.pi ^ Real.pi ^ Real.pi = n :=
  not_int_of_transcendental (pi_pow_pi_pow_pi_pow_pi_transcendental hS)

/-- `log 2` is transcendental over `ℚ` under Schanuel. -/
private theorem rlog_two_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.log 2) := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hzR : LinearIndependent ℚ (fun _ : Fin 1 ↦ Real.log 2) :=
    linearIndependent_singleton_real hlog2_ne
  let z : Fin 1 → ℂ := fun _ ↦ (Real.log 2 : ℂ)
  have hz : LinearIndependent ℚ z := linearIndependent_ofReal hzR
  let y : Fin 1 → ℂ := z
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have hlog : (Real.log 2 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i; exact isAlgebraic_of_mem hlog
    · fin_cases i
      change IsAlgebraic K (Complex.exp (Real.log 2 : ℂ))
      rw [exp_log_of_pos (by norm_num)]
      simpa using isAlgebraic_ratCast K 2
  exact transcendental_of_complex (hy.transcendental 0)

/-- `log (log 2)` is transcendental over `ℚ`. -/
theorem rlog_rlog_two_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ ((2 : ℝ).log.log) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_tr : Transcendental ℚ (Real.log 2) := rlog_two_transcendental hS
  have hzR : LinearIndependent ℚ ![Real.log 2, (2 : ℝ).log.log] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : (c 0 : ℝ) * Real.log 2 + (c 1 : ℝ) * (2 : ℝ).log.log = 0 := by
      simpa [Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      exfalso
      apply hlog2_tr
      let q : ℚ := -c 0 / c 1
      have hq : (2 : ℝ).log.log = (q : ℝ) * Real.log 2 := by
        have hc1r : (c 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
        push_cast [q]
        field_simp
        linarith [hc']
      have hmul : (q.den : ℝ) * (2 : ℝ).log.log = (q.num : ℝ) * Real.log 2 := by
        rw [hq, ← mul_assoc]
        have hqeq : (q.den : ℝ) * (q : ℝ) = q.num := by
          exact_mod_cast (mul_comm (q.den : ℚ) q ▸ Rat.mul_den_eq_num q)
        rw [hqeq]
      have hexp := congrArg Real.exp hmul
      rw [Real.exp_nat_mul, Real.exp_log hlog2_pos, mul_comm,
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast] at hexp
      have hdnz : q.den ≠ 0 := q.den_nz
      rcases le_or_gt 0 q.num with hnum | hnum
      · lift q.num to ℕ using hnum with k
        refine ⟨Polynomial.X ^ q.den - Polynomial.C ((2 : ℚ) ^ k), ?_, ?_⟩
        · exact (Polynomial.monic_X_pow_sub_C _ hdnz).ne_zero
        · simp [hexp]
      · have hk : 0 ≤ -q.num := by omega
        lift -q.num to ℕ using hk with k hk_eq
        have hnum_eq : q.num = -(k : ℤ) := by omega
        have hexp' : (2 : ℝ) ^ k * (Real.log 2) ^ q.den = 1 := by
          rw [hnum_eq, zpow_neg, zpow_natCast] at hexp
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          calc (2 : ℝ) ^ k * (Real.log 2) ^ q.den
              = (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ := by rw [hexp]
            _ = 1 := mul_inv_cancel₀ h2k
        refine ⟨Polynomial.C ((2 : ℚ) ^ k) * Polynomial.X ^ q.den - 1, ?_, ?_⟩
        · intro h0
          have := congrArg (Polynomial.eval 0) h0
          simp [hdnz] at this
        · simp [hexp']
    have hc0 : c 0 = 0 := by
      simp only [hc1, Rat.cast_zero, zero_mul, add_zero] at hc'
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hc').resolve_right hlog2_pos.ne')
    intro i
    fin_cases i <;> assumption
  let z : Fin 2 → ℂ := fun i ↦ (![Real.log 2, (2 : ℝ).log.log] i : ℂ)
  have hz : LinearIndependent ℚ z := linearIndependent_ofReal hzR
  let y : Fin 2 → ℂ := z
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have hlog : (Real.log 2 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hloglog : ((2 : ℝ).log.log : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_of_mem hlog
      · exact isAlgebraic_of_mem hloglog
    · fin_cases i
      · change IsAlgebraic K (Complex.exp (Real.log 2 : ℂ))
        rw [exp_log_of_pos (by norm_num)]
        simpa using isAlgebraic_ratCast K 2
      · change IsAlgebraic K (Complex.exp ((2 : ℝ).log.log : ℂ))
        rw [exp_log_of_pos hlog2_pos]
        exact isAlgebraic_of_mem hlog
  exact transcendental_of_complex (by simpa [y, z] using hy.transcendental 1)

/-- `sin (exp 1)` is transcendental over `ℚ`. -/
theorem sin_exp_transcendental (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.sin (Real.exp 1)) := by
  let z : Fin 2 → ℂ := Fin.cons (Complex.I * Real.exp 1) (fun _ : Fin 1 ↦ (1 : ℂ))
  have hz : LinearIndependent ℚ z :=
    linearIndependent_I_mul_cons (Real.exp_ne_zero 1) (linearIndependent_singleton_real one_ne_zero)
  let y : Fin 2 → ℂ := ![(Real.exp 1 : ℂ), (Real.sin (Real.exp 1) : ℂ)]
  have hy : AlgebraicIndependent ℚ y := by
    apply algebraicIndependent_of_schanuel hS z hz y
    let K := IntermediateField.adjoin ℚ (Set.range y)
    have he : (Real.exp 1 : ℂ) ∈ K := IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, rfl⟩
    have hsin : (Real.sin (Real.exp 1) : ℂ) ∈ K :=
      IntermediateField.subset_adjoin ℚ (Set.range y) ⟨1, rfl⟩
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · fin_cases i
      · exact isAlgebraic_I_mul_of_mem he
      · simpa [z] using isAlgebraic_ratCast K 1
    · fin_cases i
      · let u : ℂ := Complex.exp (Complex.I * (Real.exp 1 : ℂ))
        let s : ℂ := (Real.sin (Real.exp 1) : ℂ)
        change IsAlgebraic K u
        have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
        have hsin_eq : (2 : ℂ) * Complex.I * s = u - u⁻¹ := by
          have h1 : s = Complex.sin (Real.exp 1 : ℂ) := Complex.ofReal_sin (Real.exp 1)
          have hdef : Complex.sin (Real.exp 1 : ℂ) =
              (Complex.exp (-(Real.exp 1 : ℂ) * Complex.I) -
                Complex.exp ((Real.exp 1 : ℂ) * Complex.I)) * Complex.I / 2 := rfl
          have hexp_inv : Complex.exp (-(Real.exp 1 : ℂ) * Complex.I) = u⁻¹ := by
            rw [← Complex.exp_neg]
            congr 1; ring
          have hexp_pos : Complex.exp ((Real.exp 1 : ℂ) * Complex.I) = u := by
            congr 1; ring
          rw [h1, hdef, hexp_inv, hexp_pos]
          ring_nf
          rw [Complex.I_sq]
          ring
        have hroot : u ^ 4 + (4 * s ^ 2 - 2) * u ^ 2 + 1 = 0 := by
          have hsq : ((2 : ℂ) * Complex.I * s) ^ 2 = (u - u⁻¹) ^ 2 := by rw [hsin_eq]
          have hsq' : -4 * s ^ 2 = u ^ 2 - 2 + (u⁻¹) ^ 2 := by
            calc -4 * s ^ 2 = ((2 : ℂ) * Complex.I * s) ^ 2 := by
                  rw [mul_pow, mul_pow, Complex.I_sq]; ring
              _ = (u - u⁻¹) ^ 2 := hsq
              _ = u ^ 2 - 2 + (u⁻¹) ^ 2 := by
                  ring_nf
                  rw [mul_inv_cancel₀ hu_ne]
                  ring
          calc u ^ 4 + (4 * s ^ 2 - 2) * u ^ 2 + 1
              = u ^ 2 * (u ^ 2 - 2 + (u⁻¹) ^ 2 + 4 * s ^ 2) := by
                  field_simp [hu_ne]; ring
            _ = u ^ 2 * 0 := by rw [← hsq']; ring
            _ = 0 := mul_zero _
        refine ⟨Polynomial.X ^ 4 + Polynomial.C (4 * ⟨s, hsin⟩ ^ 2 - 2 : K) * Polynomial.X ^ 2 + 1,
          ?_, ?_⟩
        · intro h0
          have := congrArg (Polynomial.eval 0) h0
          simp at this
        · have hcoe : algebraMap K ℂ (4 * ⟨s, hsin⟩ ^ 2 - 2 : K) = 4 * s ^ 2 - 2 := by
            simp only [map_sub, map_mul, map_pow, map_ofNat]
            rfl
          simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X,
            Polynomial.aeval_C, hcoe]
          exact hroot
      · change IsAlgebraic K (Complex.exp (1 : ℂ))
        rw [exp_one_coe]
        exact isAlgebraic_of_mem he
  exact transcendental_of_complex (by simpa [y] using hy.transcendental 1)

end MainTheorems

end FormalConjecturesProofs
