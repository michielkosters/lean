module

public import Mathlib
public import FormalConjecturesProofs.SchanuelInterface

/-!
# Three Exponentials, Strong Five Exponentials, and Joint Independence of `{e, π, log p}`

We derive from OpenAI's `ComplexLogarithms.algebraicIndependent_logarithms`,
`ComplexFourExponentials.four_exponentials_logarithm`, and `Schanuel.lean`
(`FormalConjecturesProofs.SchanuelConjecture`):

1. **Waldschmidt's Three Exponentials Conjecture (`three_exponentials_conjecture`):**
   If `λ₁, λ₂, λ₃ ∈ ℂ` satisfy `exp λᵢ ∈ ℚ̄` and `α, β ∈ ℚ̄` satisfy `λ₁ * λ₂ = α * λ₃ + β`,
   then `λ₁ = 0` or `λ₂ = 0`.
   - Corollaries: transcendence of `α ^ Real.log β` for all positive algebraic `α, β ≠ 1`
     (in particular `2 ^ Real.log 2` and `2 ^ Real.log 3`), and transcendence of `Real.exp (Real.pi ^ 2)`.
2. **Waldschmidt's Strong Five Exponentials Conjecture (`strong_five_exponentials_conjecture`):**
   For `ℚ`-linearly independent `x 0, x 1 ∈ ℂ`, `ℚ`-linearly independent `y 0, y 1 ∈ ℂ`, and
   `γ ∈ ℚ̄ˣ`, at least one of `exp (x 0 * y 0)`, `exp (x 0 * y 1)`, `exp (x 1 * y 0)`,
   `exp (x 1 * y 1)`, `exp (γ * x 0 / x 1)` is transcendental over `ℚ`.
3. **Joint Algebraic Independence of `{e, π, log p₁, ..., log pₖ}`
   (`algebraicIndependent_e_pi_primeLogs`):**
   Under `SchanuelConjecture` and `algebraicIndependent_logarithms`, the numbers
   `e, π, log p₁, ..., log pₖ` are jointly algebraically independent over `ℚ̄`.
-/

@[expose] public noncomputable section

namespace TensorConsequences.FiveExponentials

open FormalConjecturesProofs

/-! ## Verbatim OAI Interfaces -/

namespace OAI

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- Exact statement of `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_logarithm`. -/
def four_exponentials_logarithm : Prop :=
  ∀ (x y : Fin 2 → ℂ),
    LinearIndependent ℚ̄ x → LinearIndependent ℚ̄ y →
    ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄})

/-- Exact statement of `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms`. -/
def algebraicIndependent_logarithms.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
    LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ

end OAI

/-! ## The `ℚ`-Vector Space of Algebraic Logarithms & Three Exponentials Conjecture -/

section ThreeExponentials

local notation "ℚ̄" => algebraicClosure ℚ ℂ

private lemma mem_algClosure_of_isAlgebraic_algClosure {y : ℂ} (hy : IsAlgebraic ℚ̄ y) :
    y ∈ (ℚ̄ : Set ℂ) := by
  let L : IntermediateField ℚ̄ ℂ := IntermediateField.adjoin ℚ̄ {y}
  have hL_alg : Algebra.IsAlgebraic ℚ̄ L :=
    IntermediateField.isAlgebraic_adjoin fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]
      exact hy.isIntegral
  have hQ_alg : Algebra.IsAlgebraic ℚ ℚ̄ :=
    ⟨fun x => (isAlgebraic_algHom_iff (ℚ̄).val Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp x.2)⟩
  have hL_Q : Algebra.IsAlgebraic ℚ L :=
    Algebra.IsAlgebraic.trans (R := ℚ) (S := ℚ̄) (A := L)
  have hy_alg_L : IsAlgebraic ℚ (⟨y, IntermediateField.subset_adjoin ℚ̄ {y} rfl⟩ : L) :=
    hL_Q.isAlgebraic _
  have hy_alg : IsAlgebraic ℚ y := by
    simpa using hy_alg_L.algHom (L.restrictScalars ℚ).val
  exact mem_algebraicClosure_iff.mpr hy_alg

private lemma algLog_smul_rat {q : ℚ} {z : ℂ} (hz : Complex.exp z ∈ ℚ̄) :
    Complex.exp ((q : ℂ) * z) ∈ ℚ̄ := by
  let n : ℕ := q.den
  have hn : 0 < n := q.pos
  let c : ℂ := (Complex.exp z) ^ q.num
  have hc : c ∈ ℚ̄ := zpow_mem hz q.num
  have hpow : (Complex.exp ((q : ℂ) * z)) ^ n = c := by
    rw [← Complex.exp_nat_mul]
    have hmul : ((n : ℕ) : ℂ) * ((q : ℂ) * z) = (q.num : ℂ) * z := by
      have hq : (q.den : ℚ) * q = q.num := by
        rw [← Rat.den_mul_eq_num]
      have hqC : ((n : ℂ) * (q : ℂ)) = (q.num : ℂ) := by
        exact_mod_cast hq
      rw [← mul_assoc, hqC]
    rw [hmul, Complex.exp_int_mul]
  have hy_alg : IsAlgebraic ℚ̄ (Complex.exp ((q : ℂ) * z)) := by
    refine ⟨Polynomial.X ^ n - Polynomial.C (⟨c, hc⟩ : ℚ̄), ?_, ?_⟩
    · exact (Polynomial.monic_X_pow_sub_C _ hn.ne').ne_zero
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change (Complex.exp ((q : ℂ) * z)) ^ n - c = 0
      rw [hpow, sub_self]
  exact mem_algClosure_of_isAlgebraic_algClosure hy_alg

/-- The `ℚ`-submodule `ℒ = {λ ∈ ℂ | exp λ ∈ ℚ̄}` of complex logarithms of algebraic numbers. -/
def algLogSubmodule : Submodule ℚ ℂ where
  carrier := {z : ℂ | Complex.exp z ∈ ℚ̄}
  zero_mem' := by
    change Complex.exp 0 ∈ ℚ̄
    rw [Complex.exp_zero]
    exact ℚ̄.one_mem
  add_mem' {x y} hx hy := by
    change Complex.exp (x + y) ∈ ℚ̄
    rw [Complex.exp_add]
    exact ℚ̄.mul_mem hx hy
  smul_mem' q {z} hz := by
    change Complex.exp (q • z) ∈ ℚ̄
    rw [Algebra.smul_def]
    exact algLog_smul_rat hz

/-- **Waldschmidt's Three Exponentials Conjecture** (from `algebraicIndependent_logarithms`):
If `l₁, l₂, l₃ ∈ ℂ` satisfy `exp lᵢ ∈ ℚ̄` and `α, β ∈ ℚ̄` satisfy `l₁ * l₂ = α * l₃ + β`,
then `l₁ = 0` or `l₂ = 0`. -/
theorem three_exponentials_conjecture
    (h_log : OAI.algebraicIndependent_logarithms.{0})
    {l₁ l₂ l₃ : ℂ} (h1 : Complex.exp l₁ ∈ ℚ̄) (h2 : Complex.exp l₂ ∈ ℚ̄)
    (h3 : Complex.exp l₃ ∈ ℚ̄) {α β : ℂ} (hα : α ∈ ℚ̄) (hβ : β ∈ ℚ̄)
    (heq : l₁ * l₂ = α * l₃ + β) :
    l₁ = 0 ∨ l₂ = 0 := by
  let V : Submodule ℚ ℂ := Submodule.span ℚ ({l₁, l₂, l₃} : Set ℂ)
  have hV_le : V ≤ algLogSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro x (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
  have : FiniteDimensional ℚ V :=
    FiniteDimensional.span_of_finite ℚ (Set.toFinite ({l₁, l₂, l₃} : Set ℂ))
  let r : ℕ := Module.finrank ℚ V
  let B : Module.Basis (Fin r) ℚ V := Module.finBasis ℚ V
  let b : Fin r → ℂ := fun k => (B k : ℂ)
  have hb_exp : ∀ k : Fin r, Complex.exp (b k) ∈ ℚ̄ := fun k => hV_le (B k).2
  have hb_lin : LinearIndependent ℚ b :=
    B.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have halg : AlgebraicIndependent ℚ̄ b := h_log (Fin r) b hb_exp hb_lin
  have h1V : l₁ ∈ V := Submodule.subset_span (by simp)
  have h2V : l₂ ∈ V := Submodule.subset_span (by simp)
  have h3V : l₃ ∈ V := Submodule.subset_span (by simp)
  let q₁ : Fin r → ℚ := fun k => B.repr ⟨l₁, h1V⟩ k
  let q₂ : Fin r → ℚ := fun k => B.repr ⟨l₂, h2V⟩ k
  let q₃ : Fin r → ℚ := fun k => B.repr ⟨l₃, h3V⟩ k
  have hsum_eq : ∀ {v : ℂ} (hv : v ∈ V),
      (∑ k : Fin r, ((B.repr ⟨v, hv⟩ k : ℚ) : ℂ) * b k) = v := by
    intro v hv
    have hrep := B.sum_repr ⟨v, hv⟩
    have hcoe := congrArg V.subtype hrep
    simp only [map_sum, map_smul, Submodule.subtype_apply, Algebra.smul_def] at hcoe
    exact hcoe
  let mkLin : (Fin r → ℚ) → MvPolynomial (Fin r) ℚ̄ := fun q =>
    ∑ k : Fin r, MvPolynomial.C ((q k : ℚ) : ℚ̄) * MvPolynomial.X k
  have haeval_mkLin : ∀ q : Fin r → ℚ,
      MvPolynomial.aeval b (mkLin q) = ∑ k : Fin r, ((q k : ℚ) : ℂ) * b k := by
    intro q
    simp only [mkLin, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_ratCast]
  let L₁ : MvPolynomial (Fin r) ℚ̄ := mkLin q₁
  let L₂ : MvPolynomial (Fin r) ℚ̄ := mkLin q₂
  let L₃ : MvPolynomial (Fin r) ℚ̄ := mkLin q₃
  let α' : ℚ̄ := ⟨α, hα⟩
  let β' : ℚ̄ := ⟨β, hβ⟩
  let P : MvPolynomial (Fin r) ℚ̄ := L₁ * L₂ - (MvPolynomial.C α' * L₃ + MvPolynomial.C β')
  have hP_eval : MvPolynomial.aeval b P = 0 := by
    simp only [P, map_sub, map_mul, map_add, MvPolynomial.aeval_C]
    rw [haeval_mkLin q₁, haeval_mkLin q₂, haeval_mkLin q₃]
    rw [hsum_eq h1V, hsum_eq h2V, hsum_eq h3V]
    change l₁ * l₂ - (α * l₃ + β) = 0
    rw [heq, sub_self]
  have hP0 : P = 0 := (algebraicIndependent_iff_injective_aeval.mp halg) (by simpa using hP_eval)
  have hpoly_eq : L₁ * L₂ = MvPolynomial.C α' * L₃ + MvPolynomial.C β' := sub_eq_zero.mp hP0
  have hhom_lin : ∀ q : Fin r → ℚ, (mkLin q).IsHomogeneous 1 := by
    intro q
    change mkLin q ∈ MvPolynomial.homogeneousSubmodule (Fin r) ℚ̄ 1
    refine Submodule.sum_mem _ fun k _ => ?_
    have hC : (MvPolynomial.C ((q k : ℚ) : ℚ̄) : MvPolynomial (Fin r) ℚ̄).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have hX : (MvPolynomial.X k : MvPolynomial (Fin r) ℚ̄).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ k
    simpa [zero_add] using hC.mul hX
  have hL12_hom : (L₁ * L₂).IsHomogeneous 2 := by
    simpa using (hhom_lin q₁).mul (hhom_lin q₂)
  have hL3_hom : (MvPolynomial.C α' * L₃).IsHomogeneous 1 := by
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C _ α').mul (hhom_lin q₃)
  have hcomp_lhs : MvPolynomial.homogeneousComponent 2 (L₁ * L₂) = L₁ * L₂ :=
    MvPolynomial.homogeneousComponent_eq_self hL12_hom
  have hcomp_rhs :
      MvPolynomial.homogeneousComponent 2 (MvPolynomial.C α' * L₃ + MvPolynomial.C β') = 0 := by
    rw [map_add, MvPolynomial.homogeneousComponent_of_mem hL3_hom,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C _ β')]
    simp
  have hL12_zero : L₁ * L₂ = 0 := by
    rw [← hcomp_lhs, hpoly_eq, hcomp_rhs]
  rcases mul_eq_zero.mp hL12_zero with hL1 | hL2
  · left
    have := congrArg (MvPolynomial.aeval b) hL1
    rw [map_zero, haeval_mkLin q₁, hsum_eq h1V] at this
    exact this
  · right
    have := congrArg (MvPolynomial.aeval b) hL2
    rw [map_zero, haeval_mkLin q₂, hsum_eq h2V] at this
    exact this

/-- **Iconic Corollary 1:** For all positive algebraic real numbers `α, β ≠ 1`,
`α ^ Real.log β` is transcendental over `ℚ`. -/
theorem transcendental_alpha_pow_log_beta
    (h_log : OAI.algebraicIndependent_logarithms.{0})
    {α β : ℝ} (hα_pos : 0 < α) (hα_ne : α ≠ 1) (hβ_pos : 0 < β) (hβ_ne : β ≠ 1)
    (hα_alg : IsAlgebraic ℚ α) (hβ_alg : IsAlgebraic ℚ β) :
    Transcendental ℚ (α ^ Real.log β) := by
  intro halg
  have h_mem : ∀ {x : ℝ}, IsAlgebraic ℚ x → (x : ℂ) ∈ ℚ̄ := fun {x} hx =>
    mem_algebraicClosure_iff.mpr (hx.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
  let l₁ : ℂ := (Real.log α : ℂ)
  let l₂ : ℂ := (Real.log β : ℂ)
  let l₃ : ℂ := l₁ * l₂
  have h1 : Complex.exp l₁ ∈ ℚ̄ := by
    rw [show Complex.exp l₁ = (α : ℂ) by rw [← Complex.ofReal_exp, Real.exp_log hα_pos]]
    exact h_mem hα_alg
  have h2 : Complex.exp l₂ ∈ ℚ̄ := by
    rw [show Complex.exp l₂ = (β : ℂ) by rw [← Complex.ofReal_exp, Real.exp_log hβ_pos]]
    exact h_mem hβ_alg
  have h3 : Complex.exp l₃ ∈ ℚ̄ := by
    have hpow : ((α ^ Real.log β : ℝ) : ℂ) = Complex.exp l₃ := by
      rw [Real.rpow_def_of_pos hα_pos, Complex.ofReal_exp, Complex.ofReal_mul]
    rw [← hpow]
    exact h_mem halg
  have hzero := three_exponentials_conjecture h_log h1 h2 h3 ℚ̄.one_mem ℚ̄.zero_mem
    (by simp [l₃])
  rcases hzero with hlog1 | hlog2
  · have hlogR : Real.log α = 0 := Complex.ofReal_injective (by simpa [l₁] using hlog1)
    rcases Real.log_eq_zero.mp hlogR with h0 | h1' | hm1
    · linarith
    · exact hα_ne h1'
    · linarith
  · have hlogR : Real.log β = 0 := Complex.ofReal_injective (by simpa [l₂] using hlog2)
    rcases Real.log_eq_zero.mp hlogR with h0 | h1' | hm1
    · linarith
    · exact hβ_ne h1'
    · linarith

/-- Concrete corollary: `2 ^ Real.log 2` is transcendental over `ℚ`. -/
theorem transcendental_two_pow_log_two (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    Transcendental ℚ ((2 : ℝ) ^ Real.log 2) :=
  transcendental_alpha_pow_log_beta h_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isAlgebraic_algebraMap (2 : ℚ)) (isAlgebraic_algebraMap (2 : ℚ))

/-- Concrete corollary: `2 ^ Real.log 3` is transcendental over `ℚ`. -/
theorem transcendental_two_pow_log_three (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    Transcendental ℚ ((2 : ℝ) ^ Real.log 3) :=
  transcendental_alpha_pow_log_beta h_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isAlgebraic_algebraMap (2 : ℚ)) (isAlgebraic_algebraMap (3 : ℚ))

/-- **Iconic Corollary 2:** `Real.exp (Real.pi ^ 2)` is transcendental over `ℚ`
(applying `three_exponentials_conjecture` to `l₁ = l₂ = Complex.I * Real.pi`). -/
theorem transcendental_exp_pi_sq_from_three_exp
    (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    Transcendental ℚ (Real.exp (Real.pi ^ 2)) := by
  intro halg
  have hmem : (Real.exp (Real.pi ^ 2) : ℂ) ∈ ℚ̄ :=
    mem_algebraicClosure_iff.mpr (halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
  let l₁ : ℂ := Complex.I * (Real.pi : ℂ)
  have hpiI : Complex.exp l₁ ∈ ℚ̄ := by
    rw [show l₁ = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    exact ℚ̄.neg_mem ℚ̄.one_mem
  have hneg : Complex.exp (-(Real.pi : ℂ) ^ 2) ∈ ℚ̄ := by
    rw [Complex.exp_neg]
    have hcoe : Complex.exp ((Real.pi : ℂ) ^ 2) = (Real.exp (Real.pi ^ 2) : ℂ) := by
      rw [← Complex.ofReal_pow, Complex.ofReal_exp]
    rw [hcoe]
    exact ℚ̄.inv_mem hmem
  have heq : l₁ * l₁ = (1 : ℂ) * (-(Real.pi : ℂ) ^ 2) + 0 := by
    dsimp [l₁]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hzero := three_exponentials_conjecture h_log hpiI hpiI hneg ℚ̄.one_mem ℚ̄.zero_mem heq
  have hIpi0 : Complex.I * (Real.pi : ℂ) = 0 := by rcases hzero with h | h <;> exact h
  rcases mul_eq_zero.mp hIpi0 with hI | hpi
  · exact Complex.I_ne_zero hI
  · simp at hpi

end ThreeExponentials

/-! ## Waldschmidt's Strong Five Exponentials & Four Exponentials Bridge -/

section FiveExponentials

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- **Waldschmidt's Strong Five Exponentials Conjecture** (from `three_exponentials_conjecture`):
For `ℚ`-linearly independent `x 0, x 1 ∈ ℂ`, `ℚ`-linearly independent `y 0, y 1 ∈ ℂ`, and
`γ ∈ ℚ̄ˣ`, at least one of `exp (x 0 * y 0)`, `exp (x 0 * y 1)`, `exp (x 1 * y 0)`,
`exp (x 1 * y 1)`, `exp (γ * x 0 / x 1)` is transcendental over `ℚ`. -/
theorem strong_five_exponentials_conjecture
    (h_log : OAI.algebraicIndependent_logarithms.{0})
    {x y : Fin 2 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {γ : ℂ} (hγ_alg : IsAlgebraic ℚ γ) (hγ_ne : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (x 0 * y 0)) ∨
      Transcendental ℚ (Complex.exp (x 0 * y 1)) ∨
      Transcendental ℚ (Complex.exp (x 1 * y 0)) ∨
      Transcendental ℚ (Complex.exp (x 1 * y 1)) ∨
      Transcendental ℚ (Complex.exp (γ * x 0 / x 1)) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h11, _h12, h21, _h22, h5⟩
  have to_mem : ∀ {z : ℂ}, ¬ Transcendental ℚ z → z ∈ ℚ̄ := fun {z} hz =>
    mem_algebraicClosure_iff.mpr (not_not.mp hz)
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  have hx1 : x 1 ≠ 0 := hx.ne_zero 1
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  have hγ_mem : γ ∈ ℚ̄ := mem_algebraicClosure_iff.mpr hγ_alg
  have heq : (x 1 * y 0) * (γ * x 0 / x 1) = γ * (x 0 * y 0) + 0 := by
    field_simp [hx1]
    ring
  have hzero := three_exponentials_conjecture h_log (to_mem h21) (to_mem h5) (to_mem h11)
    hγ_mem ℚ̄.zero_mem heq
  rcases hzero with hL | hR
  · rcases mul_eq_zero.mp hL with h | h
    · exact hx1 h
    · exact hy0 h
  · rcases div_eq_zero_iff.mp hR with h | h
    · rcases mul_eq_zero.mp h with hγ0 | hx0'
      · exact hγ_ne hγ0
      · exact hx0 hx0'
    · exact hx1 h

/-- **Four Exponentials Conjecture over `ℚ̄`** directly from `OAI.four_exponentials_logarithm`. -/
theorem four_exponentials_over_algClosure
    (h_four : OAI.four_exponentials_logarithm)
    {x y : Fin 2 → ℂ} (hx : LinearIndependent ℚ̄ x) (hy : LinearIndependent ℚ̄ y) :
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) := by
  obtain ⟨i, j, hij⟩ := h_four x y hx hy
  refine ⟨i, j, fun halg => hij (Submodule.subset_span (Set.mem_insert_of_mem 1 ?_))⟩
  rw [Set.mem_ofPred_eq]
  exact mem_algebraicClosure_iff.mpr halg

end FiveExponentials

/-! ## Joint Algebraic Independence of `{e, π, log p₁, ..., log pₖ}` -/

section JointAlgebraicIndependence

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- Unconditional `ℚ`-linear independence of `{log p₁, ..., log pₖ}` for distinct primes,
by unique factorization in `ℕ`. -/
lemma primeLogs_linearIndependent {k : ℕ} (ps : Fin k → Nat.Primes) (hps : Function.Injective ps) :
    LinearIndependent ℚ (fun j : Fin k => Real.log ((ps j).val : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let D : ℕ := ∏ j : Fin k, (c j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let m : Fin k → ℤ := fun j =>
    (c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ)
  have hm_eq : ∀ j : Fin k, (m j : ℚ) = (D : ℚ) * c j := by
    intro j
    have hD_split : D = (c j).den * ∏ i ∈ Finset.univ.erase j, (c i).den := by
      dsimp [D]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => (c i).den) (Finset.mem_univ j)]
    have hden_ne : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).pos.ne'
    calc (m j : ℚ)
        = ((c j).num : ℚ) * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℚ) := by
          simp [m]
      _ = ((c j).den : ℚ) * c j * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℚ) := by
          rw [← Rat.mul_den_eq_num, mul_comm (c j)]
      _ = ((c j).den : ℚ) * (∏ i ∈ Finset.univ.erase j, ((c i).den : ℚ)) * c j := by ring
      _ = (D : ℚ) * c j := by
          rw [hD_split]
          push_cast
          rfl
  let pos : Fin k → ℕ := fun j => if 0 ≤ m j then (m j).toNat else 0
  let neg : Fin k → ℕ := fun j => if m j < 0 then (-m j).toNat else 0
  have hm_split : ∀ j : Fin k, (m j : ℝ) = (pos j : ℝ) - (neg j : ℝ) := by
    intro j
    by_cases h0 : 0 ≤ m j
    · have hnot : ¬ (m j < 0) := not_lt.mpr h0
      simp only [pos, neg, h0, ↓reduceIte, hnot, Nat.cast_zero, sub_zero]
      have hcast : ((m j).toNat : ℝ) = (m j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h0
      linarith
    · have hlt : m j < 0 := lt_of_not_ge h0
      simp only [pos, neg, h0, ↓reduceIte, hlt, Nat.cast_zero, zero_sub]
      have hneg : 0 ≤ -m j := neg_nonneg.mpr hlt.le
      have hcast : ((-m j).toNat : ℝ) = (-m j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hneg
      linarith
  have hsum_m : ∑ j : Fin k, (m j : ℝ) * Real.log ((ps j).val : ℝ) = 0 := by
    have h0 := congrArg (fun x : ℝ => (D : ℝ) * x) hc
    simp only [mul_zero, Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcast : (m j : ℝ) = (D : ℝ) * algebraMap ℚ ℝ (c j) := by
      have h1 := congrArg (algebraMap ℚ ℝ) (hm_eq j)
      simpa using h1
    rw [hcast, Algebra.smul_def, mul_assoc]
  have hsum_eq :
      (∑ j : Fin k, (pos j : ℝ) * Real.log ((ps j).val : ℝ)) =
        ∑ j : Fin k, (neg j : ℝ) * Real.log ((ps j).val : ℝ) := by
    have hsub :
        (∑ j : Fin k, ((pos j : ℝ) - (neg j : ℝ)) * Real.log ((ps j).val : ℝ)) = 0 := by
      simpa [hm_split] using hsum_m
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hsub
    exact hsub
  have hexp_eq : (∏ j : Fin k, ((ps j).val : ℝ) ^ pos j) =
      ∏ j : Fin k, ((ps j).val : ℝ) ^ neg j := by
    calc ∏ j : Fin k, ((ps j).val : ℝ) ^ pos j
        = ∏ j : Fin k, Real.exp ((pos j : ℝ) * Real.log ((ps j).val : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (ps j).2.pos)]
      _ = ∏ j : Fin k, Real.exp ((neg j : ℝ) * Real.log ((ps j).val : ℝ)) := by
          rw [← Real.exp_sum, ← Real.exp_sum, hsum_eq]
      _ = ∏ j : Fin k, ((ps j).val : ℝ) ^ neg j := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr (ps j).2.pos)]
  have hnat_eq : (∏ j : Fin k, (ps j).val ^ pos j) = ∏ j : Fin k, (ps j).val ^ neg j := by
    exact_mod_cast hexp_eq
  have hm_zero : ∀ j : Fin k, m j = 0 := by
    intro j₀
    have hfact := congrArg (fun n : ℕ => n.factorization (ps j₀).val) hnat_eq
    have hne_pos : ∀ j ∈ Finset.univ, (ps j).val ^ pos j ≠ 0 := fun j _ =>
      pow_ne_zero _ (ps j).2.ne_zero
    have hne_neg : ∀ j ∈ Finset.univ, (ps j).val ^ neg j ≠ 0 := fun j _ =>
      pow_ne_zero _ (ps j).2.ne_zero
    rw [Nat.factorization_prod hne_pos, Nat.factorization_prod hne_neg] at hfact
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hfact
    have hsum_single : ∀ f : Fin k → ℕ,
        (∑ x : Fin k, f x * ((ps x).val).factorization (ps j₀).val) = f j₀ := by
      intro f
      rw [Finset.sum_eq_single j₀]
      · rw [(ps j₀).2.factorization, Finsupp.single_eq_same, mul_one]
      · intro x _ hx
        rw [(ps x).2.factorization, Finsupp.single_apply]
        have hne : (ps x).val ≠ (ps j₀).val := fun heq =>
          hx (hps (Subtype.ext heq))
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
    change (∑ x : Fin k, pos x * ((ps x).val).factorization (ps j₀).val) =
      ∑ x : Fin k, neg x * ((ps x).val).factorization (ps j₀).val at hfact
    rw [hsum_single pos, hsum_single neg] at hfact
    by_cases h0 : 0 ≤ m j₀
    · have hnot : ¬ (m j₀ < 0) := not_lt.mpr h0
      have hpos0 : pos j₀ = 0 := by
        simpa [neg, hnot] using hfact
      simp only [pos, h0, ↓reduceIte] at hpos0
      have htoNat : ((m j₀).toNat : ℤ) = 0 := by exact_mod_cast hpos0
      rwa [Int.toNat_of_nonneg h0] at htoNat
    · have hlt : m j₀ < 0 := lt_of_not_ge h0
      have hneg0 : neg j₀ = 0 := by
        simpa [pos, h0] using hfact.symm
      simp only [neg, hlt, ↓reduceIte] at hneg0
      have htoNat : ((-m j₀).toNat : ℤ) = 0 := by exact_mod_cast hneg0
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr hlt.le)] at htoNat
      exact neg_eq_zero.mp htoNat
  intro j
  have hDj : (D : ℚ) * c j = 0 := by
    rw [← hm_eq j, hm_zero j, Int.cast_zero]
  exact (mul_eq_zero.mp hDj).resolve_left hD_ne

/-- `ℚ`-linear independence of `![1, I * π, log p₁, ..., log pₖ]` from
`algebraicIndependent_logarithms` and unique factorization. -/
lemma one_I_pi_primeLogs_linearIndependent
    (h_log : OAI.algebraicIndependent_logarithms.{0})
    {k : ℕ} (ps : Fin k → Nat.Primes) (hps : Function.Injective ps) :
    LinearIndependent ℚ
      (Fin.cons (1 : ℂ) (Fin.cons (Complex.I * (Real.pi : ℂ))
        (fun j : Fin k => (Real.log ((ps j).val : ℝ) : ℂ)))) := by
  have hlog_linR : LinearIndependent ℚ (fun j : Fin k => Real.log ((ps j).val : ℝ)) :=
    primeLogs_linearIndependent ps hps
  have hlog_linC : LinearIndependent ℚ (fun j : Fin k => (Real.log ((ps j).val : ℝ) : ℂ)) :=
    hlog_linR.map' (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
  have hlog_exp : ∀ j : Fin k, Complex.exp (Real.log ((ps j).val : ℝ) : ℂ) ∈ ℚ̄ := by
    intro j
    rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (ps j).2.pos)]
    exact ℚ̄.natCast_mem (ps j).val
  have halg_logs : AlgebraicIndependent ℚ̄ (fun j : Fin k => (Real.log ((ps j).val : ℝ) : ℂ)) :=
    h_log (Fin k) _ hlog_exp hlog_linC
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero] at hc
  simp only [Fin.cons_succ] at hc
  have him := congrArg Complex.im hc
  have hc1 : c 1 = 0 := by
    have hre1 : Complex.im (c 0 • (1 : ℂ)) = 0 := by simp [Algebra.smul_def]
    have him1 : Complex.im (c (Fin.succ 0) • (Complex.I * (Real.pi : ℂ))) = (c 1 : ℝ) * Real.pi := by
      simp [Algebra.smul_def, Fin.succ_zero_eq_one]
    have hsum_im : Complex.im (∑ j : Fin k, c j.succ.succ • (Real.log ((ps j).val : ℝ) : ℂ)) = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Algebra.smul_def, show (algebraMap ℚ ℂ (c j.succ.succ)) = ((c j.succ.succ : ℝ) : ℂ) by simp,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [Complex.add_im, Complex.add_im, hre1, him1, hsum_im, zero_add, add_zero,
      Complex.zero_im] at him
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
  have hc_real : ((c 0 : ℚ) : ℂ) +
      ∑ j : Fin k, ((c j.succ.succ : ℚ) : ℂ) * (Real.log ((ps j).val : ℝ) : ℂ) = 0 := by
    simpa [hc1, Fin.succ_zero_eq_one, Algebra.smul_def] using hc
  let P : MvPolynomial (Fin k) ℚ̄ :=
    MvPolynomial.C ((c 0 : ℚ) : ℚ̄) +
      ∑ j : Fin k, MvPolynomial.C ((c j.succ.succ : ℚ) : ℚ̄) * MvPolynomial.X j
  have haeval : MvPolynomial.aeval (fun j : Fin k => (Real.log ((ps j).val : ℝ) : ℂ)) P = 0 := by
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simpa [IntermediateField.algebraMap_apply] using hc_real
  have hP0 : P = 0 := (algebraicIndependent_iff_injective_aeval.mp halg_logs) (by simpa using haeval)
  have hc0 : c 0 = 0 := by
    have hcoeff0 := congrArg (MvPolynomial.coeffAddMonoidHom (0 : Fin k →₀ ℕ)) hP0
    simp only [P, map_add, map_sum, map_zero, MvPolynomial.coeffAddMonoidHom] at hcoeff0
    change (MvPolynomial.C ((c 0 : ℚ) : ℚ̄)).coeff 0 +
      ∑ j : Fin k, (MvPolynomial.C ((c j.succ.succ : ℚ) : ℚ̄) * MvPolynomial.X j).coeff 0 = 0
        at hcoeff0
    simp only [MvPolynomial.coeff_zero_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X,
      mul_zero, Finset.sum_const_zero, add_zero] at hcoeff0
    exact Rat.cast_eq_zero.mp hcoeff0
  have hcsome : ∀ j : Fin k, c j.succ.succ = 0 := by
    intro j
    have hcoeffj := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single j 1)) hP0
    simp only [P, map_add, map_sum, map_zero, MvPolynomial.coeffAddMonoidHom] at hcoeffj
    change (MvPolynomial.C ((c 0 : ℚ) : ℚ̄)).coeff (Finsupp.single j 1) +
      ∑ x : Fin k, (MvPolynomial.C ((c x.succ.succ : ℚ) : ℚ̄) * MvPolynomial.X x).coeff
        (Finsupp.single j 1) = 0 at hcoeffj
    have hne0 : (Finsupp.single j 1 : Fin k →₀ ℕ) ≠ 0 := by
      intro h
      have := congrArg (fun f : Fin k →₀ ℕ => f j) h
      simp at this
    rw [MvPolynomial.coeff_C_of_ne_zero hne0, zero_add] at hcoeffj
    have hsum_single : (∑ x : Fin k,
        (MvPolynomial.C ((c x.succ.succ : ℚ) : ℚ̄) * MvPolynomial.X x).coeff
          (Finsupp.single j 1)) = ((c j.succ.succ : ℚ) : ℚ̄) := by
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]
      · intro x _ hx
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single x 1 ≠ Finsupp.single j 1 := by
          intro h
          have := congrArg (fun f : Fin k →₀ ℕ => f x) h
          simp [hx] at this
        simp [hne]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum_single] at hcoeffj
    exact Rat.cast_eq_zero.mp hcoeffj
  intro i
  refine Fin.cases hc0 (fun j => ?_) i
  refine Fin.cases hc1 (fun j' => hcsome j') j

/-- The tuple `(e, π, log p₁, ..., log pₖ) : Fin (k + 2) → ℂ` for distinct primes `ps`. -/
def ePiPrimeLogs {k : ℕ} (ps : Fin k → Nat.Primes) : Fin (k + 2) → ℂ :=
  Fin.cons (Real.exp 1 : ℂ)
    (Fin.cons (Real.pi : ℂ) (fun j => (Real.log ((ps j).val : ℝ) : ℂ)))

/-- **Joint Algebraic Independence of `{e, π, log p₁, ..., log pₖ}` over `ℚ̄`:**
Under `SchanuelConjecture` and `algebraicIndependent_logarithms`, for any distinct primes
`p₁, ..., pₖ`, the complex numbers `e, π, log p₁, ..., log pₖ` are jointly algebraically
independent over `ℚ̄`. -/
theorem algebraicIndependent_e_pi_primeLogs
    (hS : SchanuelConjecture) (h_log : OAI.algebraicIndependent_logarithms.{0})
    {k : ℕ} (ps : Fin k → Nat.Primes) (hps : Function.Injective ps) :
    AlgebraicIndependent ℚ̄ (ePiPrimeLogs ps) := by
  let z : Fin (k + 2) → ℂ :=
    Fin.cons (1 : ℂ) (Fin.cons (Complex.I * (Real.pi : ℂ))
      (fun j => (Real.log ((ps j).val : ℝ) : ℂ)))
  have hz : LinearIndependent ℚ z := one_I_pi_primeLogs_linearIndependent h_log ps hps
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range (ePiPrimeLogs ps))
  have hy_mem : ∀ i : Fin (k + 2), ePiPrimeLogs ps i ∈ K := fun i =>
    IntermediateField.subset_adjoin ℚ (Set.range (ePiPrimeLogs ps)) ⟨i, rfl⟩
  have halg : ∀ w ∈ Set.range z ∪ Set.range (Complex.exp ∘ z), IsAlgebraic K w := by
    intro w hw
    rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' => ?_) j) i
      · change IsAlgebraic K (z 0)
        simpa [z] using isAlgebraic_ratCast K 1
      · simpa [z, ePiPrimeLogs] using isAlgebraic_I_mul_of_mem (hy_mem 1)
      · exact isAlgebraic_of_mem (hy_mem j'.succ.succ)
    · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' => ?_) j) i
      · change IsAlgebraic K (Complex.exp (z 0))
        have hexp1 : Complex.exp (z 0) = ePiPrimeLogs ps 0 := by
          simp [z, ePiPrimeLogs, Complex.ofReal_exp]
        rw [hexp1]
        exact isAlgebraic_of_mem (hy_mem 0)
      · change IsAlgebraic K (Complex.exp (z (Fin.succ 0)))
        have hexpIpi : Complex.exp (z (Fin.succ 0)) = (-1 : ℚ) := by
          simp [z, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
        rw [hexpIpi]
        exact FormalConjecturesProofs.isAlgebraic_ratCast K (-1)
      · change IsAlgebraic K (Complex.exp (z j'.succ.succ))
        have hexplog : Complex.exp (z j'.succ.succ) = ((ps j').val : ℚ) := by
          simp only [z, Fin.cons_succ]
          rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (ps j').2.pos)]
          norm_cast
        rw [hexplog]
        exact FormalConjecturesProofs.isAlgebraic_ratCast K ((ps j').val : ℚ)
  have hindep_Q : AlgebraicIndependent ℚ (ePiPrimeLogs ps) :=
    algebraicIndependent_of_schanuel hS z hz (ePiPrimeLogs ps) halg
  exact hindep_Q.algebraicClosure

/-- Concrete corollary: `e` and `π` are algebraically independent over `ℚ̄`. -/
theorem algebraicIndependent_e_pi
    (hS : SchanuelConjecture) (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    AlgebraicIndependent ℚ̄ ![(Real.exp 1 : ℂ), (Real.pi : ℂ)] := by
  have h := algebraicIndependent_e_pi_primeLogs hS h_log Fin.elim0 (fun x => x.elim0)
  have heq : ePiPrimeLogs (Fin.elim0 : Fin 0 → Nat.Primes) = ![(Real.exp 1 : ℂ), (Real.pi : ℂ)] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at h

/-- Concrete corollary: `e, π, log 2, log 3` are jointly algebraically independent over `ℚ̄`. -/
theorem algebraicIndependent_e_pi_log2_log3
    (hS : SchanuelConjecture) (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    AlgebraicIndependent ℚ̄
      ![(Real.exp 1 : ℂ), (Real.pi : ℂ), (Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
  let ps : Fin 2 → Nat.Primes := ![⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩]
  have hps : Function.Injective ps := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b
    all_goals first | rfl | (exfalso; norm_num [ps] at hval)
  have h := algebraicIndependent_e_pi_primeLogs hS h_log ps hps
  have heq : ePiPrimeLogs ps =
      ![(Real.exp 1 : ℂ), (Real.pi : ℂ), (Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
    ext i
    fin_cases i <;> rfl
  rwa [heq] at h

end JointAlgebraicIndependence

end TensorConsequences.FiveExponentials
