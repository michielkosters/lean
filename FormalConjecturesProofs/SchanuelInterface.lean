module

public import Mathlib

@[expose] public section

/-!
# Schanuel's Conjecture Interface and Transcendence Helpers

Defines the verbatim statement of Schanuel's conjecture matching `openai/math`
(`OAI.NumberTheory.Transcendence.schanuel`) and provides reusable transcendence-degree
and algebraic-independence helpers.
-/

namespace FormalConjecturesProofs

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.schanuel` from `openai/math`. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

section BasicHelpers

/-- If a real number is transcendental over `ℚ` when coerced to `ℂ`,
then it is transcendental over `ℚ` as a real number. -/
theorem transcendental_of_complex {x : ℝ} (h : Transcendental ℚ (x : ℂ)) :
    Transcendental ℚ x := by
  intro hx
  exact h (hx.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))

/-- If a tuple of real numbers is algebraically independent over `ℚ` when coerced to `ℂ`,
then it is algebraically independent over `ℚ` as a tuple of real numbers. -/
theorem algebraicIndependent_of_complex {ι : Type*} {y : ι → ℝ}
    (h : AlgebraicIndependent ℚ (fun i ↦ (y i : ℂ))) : AlgebraicIndependent ℚ y :=
  h.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)

/-- A transcendental real number is irrational. -/
theorem irrational_of_transcendental {x : ℝ} (h : Transcendental ℚ x) : Irrational x :=
  h.irrational

/-- A transcendental real number is not an integer. -/
theorem not_int_of_transcendental {x : ℝ} (h : Transcendental ℚ x) : ¬ ∃ (n : ℤ), x = n := by
  rintro ⟨n, rfl⟩
  exact h (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (n : ℚ))

end BasicHelpers

section TrdegHelpers

open IntermediateField

/-- If `K ≤ L` as intermediate fields of `ℂ / ℚ`, then `trdeg ℚ K ≤ trdeg ℚ L`. -/
theorem trdeg_le_of_le {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L) :
    Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L :=
  trdeg_le_of_injective (IntermediateField.inclusion hKL)
    (IntermediateField.inclusion_injective hKL)

/-- If every element of `T : Set ℂ` is algebraic over `K : IntermediateField ℚ ℂ`,
then `trdeg ℚ ((IntermediateField.adjoin K T).restrictScalars ℚ) = trdeg ℚ K`. -/
theorem trdeg_adjoin_eq_of_isAlgebraic (K : IntermediateField ℚ ℂ) (T : Set ℂ)
    (hT : ∀ w ∈ T, IsAlgebraic K w) :
    Algebra.trdeg ℚ ((IntermediateField.adjoin K T).restrictScalars ℚ) = Algebra.trdeg ℚ K := by
  let M : IntermediateField ℚ ℂ := (IntermediateField.adjoin K T).restrictScalars ℚ
  have hKM : K ≤ M := fun x hx ↦
    IntermediateField.algebraMap_mem (IntermediateField.adjoin K T) ⟨x, hx⟩
  let _ : Algebra K M := (IntermediateField.inclusion hKM).toAlgebra
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul ℚ K :=
    (faithfulSMul_iff_algebraMap_injective ℚ K).mpr (algebraMap ℚ K).injective
  have : FaithfulSMul K M :=
    (faithfulSMul_iff_algebraMap_injective K M).mpr (algebraMap K M).injective
  have halg : Algebra.IsAlgebraic K (IntermediateField.adjoin K T) :=
    IntermediateField.isAlgebraic_adjoin fun w hw ↦ (hT w hw).isIntegral
  have halgM : Algebra.IsAlgebraic K M :=
    ⟨fun x ↦ halg.isAlgebraic (⟨x.1, x.2⟩ : IntermediateField.adjoin K T)⟩
  have hsum := trdeg_add_eq ℚ ↥K (A := ↥M)
  rw [trdeg_eq_zero (R := K) (A := M), add_zero] at hsum
  exact hsum.symm

/-- Master Schanuel algebraic-independence engine:
If `z : Fin n → ℂ` is `ℚ`-linearly independent, and `y : Fin n → ℂ` is an `n`-tuple such that
every element of `Set.range z ∪ Set.range (Complex.exp ∘ z)` is algebraic over
`IntermediateField.adjoin ℚ (Set.range y)`, then `y` is algebraically independent over `ℚ`. -/
theorem algebraicIndependent_of_schanuel (hS : SchanuelConjecture) {n : ℕ}
    (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) (y : Fin n → ℂ)
    (halg : ∀ w ∈ Set.range z ∪ Set.range (Complex.exp ∘ z),
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) w) :
    AlgebraicIndependent ℚ y := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range y)
  let T : Set ℂ := Set.range z ∪ Set.range (Complex.exp ∘ z)
  let Kz : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ T
  let M : IntermediateField ℚ ℂ := (IntermediateField.adjoin K T).restrictScalars ℚ
  have hKzM : Kz ≤ M := IntermediateField.adjoin_le_iff.mpr fun _ hw ↦
    IntermediateField.subset_adjoin K T hw
  have hcard : (n : Cardinal) ≤ Algebra.trdeg ℚ K := by
    calc (n : Cardinal) ≤ Algebra.trdeg ℚ Kz := hS n z hz
      _ ≤ Algebra.trdeg ℚ M := trdeg_le_of_le hKzM
      _ = Algebra.trdeg ℚ K := trdeg_adjoin_eq_of_isAlgebraic K T halg
  let y' : Fin n → K := fun i ↦ ⟨y i, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨i, rfl⟩⟩
  let A₀ : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range y')
  have hmap : A₀.map K.val = Algebra.adjoin ℚ (Set.range y) := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext x
    simp [y']
  have halgK : Algebra.IsAlgebraic A₀ K := by
    refine ⟨fun x ↦ ?_⟩
    have hxmem : (x : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range y) := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hxmem
    obtain ⟨r, hr, s, hs, hxeq⟩ := hxmem
    by_cases hs0 : s = 0
    · have hx0 : x = 0 := Subtype.ext (by simp [hxeq, hs0])
      rw [hx0]
      exact isAlgebraic_zero
    · rw [← hmap, Subalgebra.mem_map] at hr hs
      obtain ⟨r', hr', rfl⟩ := hr
      obtain ⟨s', hs', hseq⟩ := hs
      have hs'0 : (⟨s', hs'⟩ : A₀) ≠ 0 := by
        intro h0
        apply hs0
        have := congrArg (fun a : A₀ ↦ (a.1 : ℂ)) h0
        simpa [show (s' : ℂ) = s from hseq] using this
      have hmul : (⟨s', hs'⟩ : A₀) • x = r' := by
        apply Subtype.ext
        change (s' : ℂ) * (x : ℂ) = (r' : ℂ)
        have hs1 : (s' : ℂ) = s := hseq
        have hr1 : (r' : ℂ) = K.val r' := rfl
        rw [hs1, hxeq, mul_div_cancel₀ _ hs0, hr1]
      refine ⟨Polynomial.C ⟨s', hs'⟩ * Polynomial.X - Polynomial.C ⟨r', hr'⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun p : Polynomial A₀ ↦ p.coeff 1) h0
        simp [hs'0] at this
      · simp [Algebra.smul_def] at hmul ⊢
        rw [sub_eq_zero]
        exact hmul
  have htb : IsTranscendenceBasis ℚ y' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y'
      (by simpa using hcard)
  exact htb.1.map' (f := K.val) K.val.injective

/-- Helper: any element `x ∈ K` is algebraic over `K`. -/
theorem isAlgebraic_of_mem {K : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ K) :
    IsAlgebraic K x :=
  isAlgebraic_algebraMap (⟨x, hx⟩ : K)

/-- Helper: any rational number `(q : ℂ)` is algebraic over `K`. -/
theorem isAlgebraic_ratCast (K : IntermediateField ℚ ℂ) (q : ℚ) :
    IsAlgebraic K (q : ℂ) := by
  simpa using isAlgebraic_algebraMap (R := K) (A := ℂ) (q : K)

/-- Helper: if `x ∈ K`, then `Complex.I * x` is algebraic over `K`
(witnessed by `X^2 + x^2 = 0`). -/
theorem isAlgebraic_I_mul_of_mem {K : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ K) :
    IsAlgebraic K (Complex.I * x) := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (⟨x, hx⟩ ^ 2 : K), ?_, ?_⟩
  · exact (Polynomial.monic_X_pow_add_C _ (by norm_num)).ne_zero
  · simp [mul_pow, Complex.I_sq]

/-- Helper: if `x ∈ K`, then `(√2 : ℝ) * x` is algebraic over `K`
(witnessed by `X^2 - 2 * x^2 = 0`). -/
theorem isAlgebraic_sqrt_two_mul_of_mem {K : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ K) :
    IsAlgebraic K ((√2 : ℝ) * x) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * (⟨x, hx⟩ ^ 2 : K)), ?_, ?_⟩
  · exact (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
  · have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp [mul_pow, h2]
    rw [show ((2 : K) : ℂ) = 2 from map_ofNat (algebraMap K ℂ) 2]
    ring

end TrdegHelpers

end FormalConjecturesProofs
