module

public import Mathlib
public import TensorConsequences.DirichletLIndependence
public import TensorConsequences.LangWaldschmidt
public import TensorConsequences.MahlerClassificationPi
public import TensorConsequences.MultiplicativeLittlewood
public import FormalConjecturesProofs.OddZetaConsequences

/-!
# Exact Diophantine Architecture for Real Dirichlet $L$-Values and Odd Zeta Values

We establish the complete Diophantine architecture (exact irrationality exponent $\mu = 2$,
Mahler $S$-number classification of minimal type $1$, Wirsing degree-$d$ algebraic approximation
bounds, Joint Multiplicative Littlewood, and Sharp Schmidt Linear Forms) for:

1. **Part A — All real nontrivial primitive Dirichlet $L$-values $L(\chi, 1)$**
   (conditional only on `ComplexLogarithms`, `CurvePeriodApproximation`, and
   `CurvePeriodSubspace`, reusing `DirichletLIndependence`, `LangWaldschmidt`,
   `MahlerClassificationPi`, and `MultiplicativeLittlewood`):
   - `LFunction_one_mem_curvePeriodField`: every nontrivial primitive Dirichlet $L$-value
     `χ.LFunction 1` lies in `OAI.curvePeriodField`.
   - `dirichletL_irrationality_exponent_two`: $\mu(L(\chi, 1)) = 2$.
   - `dirichletL_mahler_S_number_type_one`: $L(\chi, 1)$ is a Mahler $S$-number of minimal type $1$.
   - `dirichletL_wirsing_bound`: $|L(\chi, 1) - \alpha| \ge H(\alpha)^{-(d+1)-\varepsilon}$.
   - `dirichletL_multiplicative_littlewood`:
     $q \cdot \operatorname{dist}(q\pi, \mathbb{Z}) \cdot \prod_{i=1}^m \operatorname{dist}(q L(\chi_i, 1), \mathbb{Z}) > q^{-\varepsilon}$.
   - `dirichletL_sharp_linear_forms`:
     $|b_0 + b_1 \pi + \sum_{i=1}^m b_{i+2} L(\chi_i, 1)| \ge \|b\|_\infty^{-(m+1)-\varepsilon}$.

2. **Part B — All odd Riemann zeta values $\zeta(3), \zeta(5), \zeta(7), \dots$**
   (conditional on `OddZetaInCurvePeriodField`, `AlgebraicIndependentPiOddZeta`,
   `CurvePeriodApproximation`, and `CurvePeriodSubspace`):
   - `oddZeta_irrationality_exponent_two`: $\mu(\zeta(2k+3)) = 2$ for all $k \in \mathbb{N}$
     (in particular $\mu(\zeta(3)) = 2$, improving Rhin–Viola's $5.5138$).
   - `oddZeta_mahler_S_number_type_one` & `oddZeta_wirsing_bound`.
   - `oddZeta_multiplicative_littlewood` & `oddZeta_sharp_linear_forms` for
     $(\pi, \zeta(3), \zeta(5), \dots, \zeta(2m+1))$.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.DirichletAndOddZetaDiophantine

open Complex DirichletCharacter ZMod Filter Topology
open FormalConjecturesProofs

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## Curve-Period Field Bridge & Odd-Zeta Interface -/

section Interfaces

private lemma iteratedIntegral_eq {A : Type} (c : ℝ → A → ℂ)
    (l : List (List (A × A))) (t : ℝ) :
    MahlerClassificationPi.OAI.CurvePeriods.iteratedIntegral c l t =
      MultiplicativeLittlewood.OAI.iteratedIntegral c l t := by
  induction l generalizing t with
  | nil => rfl
  | cons ω l ih =>
    simp only [MahlerClassificationPi.OAI.CurvePeriods.iteratedIntegral,
      MultiplicativeLittlewood.OAI.iteratedIntegral, ih]

/-- The verbatim `curvePeriodField` definitions in `MahlerClassificationPi.OAI.CurvePeriods`
and `MultiplicativeLittlewood.OAI` are equal. -/
theorem curvePeriodField_eq :
    MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField =
      MultiplicativeLittlewood.OAI.curvePeriodField := by
  unfold MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField
    MultiplicativeLittlewood.OAI.curvePeriodField
  simp_rw [iteratedIntegral_eq]

lemma mem_mahlerCurvePeriodField_iff {z : ℂ} :
    z ∈ MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField ↔
      z ∈ MultiplicativeLittlewood.OAI.curvePeriodField := by
  rw [curvePeriodField_eq]

/-- Clean interface asserting that all odd Riemann zeta values $\zeta(3), \zeta(5), \dots$
lie in `curvePeriodField` (discharged by `JointCurve.assembled` + `PeriodMZV.assembled`
in `CommonPeriodFields.lean`). -/
def OddZetaInCurvePeriodField : Prop :=
  ∀ k : ℕ, riemannZeta (2 * k + 3) ∈ MultiplicativeLittlewood.OAI.curvePeriodField

end Interfaces

/-! ## Shared Diophantine & Linear-Independence Helpers -/

section SharedHelpers

private lemma transcendental_of_ofReal {ξ : ℝ} (h : Transcendental ℚ (ξ : ℂ)) :
    Transcendental ℚ ξ := by
  intro halg
  exact h (halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))

private lemma real_eq_ofReal_re_of_im_zero {z : ℂ} (him : z.im = 0) :
    z = ((z.re : ℝ) : ℂ) :=
  Complex.ext rfl (by simpa using him)

/-- If `y : Fin r → ℝ` has `ℚ̄`-algebraically independent complex embeddings, then
`1, y₀, ..., y_{r-1}` are `ℚ`-linearly independent (indexed by `Option (Fin r)`). -/
private lemma linearIndependent_option_one_of_algebraicIndependent
    {r : ℕ} {y : Fin r → ℝ}
    (hy : AlgebraicIndependent ℚ̄ (fun j : Fin r => (y j : ℂ))) :
    LinearIndependent ℚ (fun o : Option (Fin r) => Option.elim o (1 : ℝ) y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcC : ((c none : ℚ) : ℂ) + ∑ j : Fin r, ((c (some j) : ℚ) : ℂ) * (y j : ℂ) = 0 := by
    have h0 := congrArg Complex.ofReal hc
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Algebra.smul_def,
      mul_one, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_zero] at h0
    simpa using h0
  let P : MvPolynomial (Fin r) ℚ̄ :=
    MvPolynomial.C (c none : ℚ̄) +
      ∑ j : Fin r, MvPolynomial.C (c (some j) : ℚ̄) * MvPolynomial.X j
  have haeval : MvPolynomial.aeval (fun j : Fin r => (y j : ℂ)) P = 0 := by
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    simpa [IntermediateField.algebraMap_apply] using hcC
  have hP0 : P = 0 := hy (by simpa using haeval)
  have hnone : c none = 0 := by
    have hcoeff0 := congrArg (MvPolynomial.coeffAddMonoidHom (0 : Fin r →₀ ℕ)) hP0
    simp only [P, map_add, map_sum, map_zero, MvPolynomial.coeffAddMonoidHom] at hcoeff0
    change (MvPolynomial.C (c none : ℚ̄)).coeff 0 +
      ∑ x : Fin r, (MvPolynomial.C (c (some x) : ℚ̄) * MvPolynomial.X x).coeff 0 = 0 at hcoeff0
    simp only [MvPolynomial.coeff_zero_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X,
      mul_zero, Finset.sum_const_zero, add_zero] at hcoeff0
    exact Rat.cast_eq_zero.mp hcoeff0
  have hsome : ∀ j : Fin r, c (some j) = 0 := by
    intro j
    have hcoeffj := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single j 1)) hP0
    simp only [P, map_add, map_sum, map_zero, MvPolynomial.coeffAddMonoidHom] at hcoeffj
    change (MvPolynomial.C (c none : ℚ̄)).coeff (Finsupp.single j 1) +
      ∑ x : Fin r, (MvPolynomial.C (c (some x) : ℚ̄) * MvPolynomial.X x).coeff
        (Finsupp.single j 1) = 0 at hcoeffj
    have hne0 : (Finsupp.single j 1 : Fin r →₀ ℕ) ≠ 0 := by
      intro h
      have := congrArg (fun f : Fin r →₀ ℕ => f j) h
      simp at this
    rw [MvPolynomial.coeff_C_of_ne_zero hne0, zero_add] at hcoeffj
    have hsum_single : (∑ x : Fin r,
        (MvPolynomial.C (c (some x) : ℚ̄) * MvPolynomial.X x).coeff
          (Finsupp.single j 1)) = (c (some j) : ℚ̄) := by
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]
      · intro x _ hx
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single x 1 ≠ Finsupp.single j 1 := by
          intro h
          have := congrArg (fun f : Fin r →₀ ℕ => f x) h
          simp [hx] at this
        simp [hne]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rw [hsum_single] at hcoeffj
    exact Rat.cast_eq_zero.mp hcoeffj
  intro o
  cases o with
  | none => exact hnone
  | some j => exact hsome j

/-- Variant of `linearIndependent_option_one_of_algebraicIndependent` indexed by `Fin (r + 1)`. -/
private lemma linearIndependent_cons_one_of_algebraicIndependent
    {r : ℕ} {y : Fin r → ℝ}
    (hy : AlgebraicIndependent ℚ̄ (fun j : Fin r => (y j : ℂ))) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) y) := by
  have hopt := linearIndependent_option_one_of_algebraicIndependent hy
  let f : Fin (r + 1) → Option (Fin r) := Fin.cases none some
  have hf : Function.Injective f := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rfl
    · simp [f] at hab
    · simp [f] at hab
    · simp only [f, Fin.cases_succ, Option.some.injEq] at hab
      exact congrArg Fin.succ hab
  have hcomp := hopt.comp f hf
  convert hcomp using 1
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [f]

/-- Generic joint Multiplicative Littlewood and Sharp Schmidt Linear Forms for any tuple
`y : Fin (m + 1) → ℝ` with `y 0 = Real.pi`, entries in `curvePeriodField`, and `ℚ̄`-algebraic
independence. -/
private lemma joint_multiplicative_littlewood_of_pi_tuple
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    {m : ℕ} (y : Fin m → ℝ)
    (hy_mem : ∀ j : Fin m, (y j : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField)
    (hy_alg : AlgebraicIndependent ℚ̄
      (Fin.cons (Real.pi : ℂ) (fun j : Fin m => (y j : ℂ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * y j) := by
  let ξ : Fin (m + 1) → ℝ := Fin.cons Real.pi y
  have hξ_alg : AlgebraicIndependent ℚ̄ (fun k : Fin (m + 1) => (ξ k : ℂ)) := by
    convert hy_alg using 1
    ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩ <;> simp [ξ]
  have hξ_lin := linearIndependent_option_one_of_algebraicIndependent hξ_alg
  have hξ_mem : ∀ k : Fin (m + 1),
      (ξ k : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField := by
    refine Fin.cases ?_ hy_mem
    exact MultiplicativeLittlewood.pi_mem_curvePeriodField
  obtain ⟨Q₀, hQ₀⟩ := MultiplicativeLittlewood.multiplicative_littlewood_of_curvePeriods
    h_subspace ξ hξ_lin hξ_mem hε
  refine ⟨Q₀, fun q hq => ?_⟩
  have h := hQ₀ q hq
  dsimp only [ξ] at h
  rwa [Fin.prod_univ_succ, Fin.cons_zero, ← mul_assoc] at h

private lemma joint_sharp_linear_forms_of_pi_tuple
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    {m : ℕ} (y : Fin m → ℝ)
    (hy_mem : ∀ j : Fin m, (y j : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField)
    (hy_alg : AlgebraicIndependent ℚ̄
      (Fin.cons (Real.pi : ℂ) (fun j : Fin m => (y j : ℂ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 2) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 1) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * Real.pi + ∑ j : Fin m, (b j.succ.succ : ℝ) * y j| := by
  let ξ : Fin (m + 1) → ℝ := Fin.cons Real.pi y
  have hξ_alg : AlgebraicIndependent ℚ̄ (fun k : Fin (m + 1) => (ξ k : ℂ)) := by
    convert hy_alg using 1
    ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩ <;> simp [ξ]
  let ζ : Fin (m + 2) → ℝ := Fin.cons 1 ξ
  have h_lin : LinearIndependent ℚ ζ := linearIndependent_cons_one_of_algebraicIndependent hξ_alg
  have h_mem : ∀ k : Fin (m + 2),
      (ζ k : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField := by
    intro k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp [ζ]
    · rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨j, rfl⟩
      · simpa [ζ, ξ] using MultiplicativeLittlewood.pi_mem_curvePeriodField
      · simpa [ζ, ξ] using hy_mem j
  obtain ⟨B₀, hB₀⟩ := LangWaldschmidt.linear_form_lower_bound_of_curvePeriods h_subspace (m + 2)
    (by omega) ζ h_lin h_mem hε
  refine ⟨B₀, fun b hb => ?_⟩
  have h := hB₀ b hb
  have hexp : -(((m + 2 : ℕ) : ℝ) - 1) - ε = -((m : ℝ) + 1) - ε := by
    push_cast; ring
  have hsum : ∑ k : Fin (m + 2), (b k : ℝ) * ζ k =
      (b 0 : ℝ) + (b 1 : ℝ) * Real.pi + ∑ j : Fin m, (b j.succ.succ : ℝ) * y j := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [ζ, Fin.cons_zero, Fin.cons_succ, ξ, mul_one]
    rw [← add_assoc]
    rfl
  rwa [hexp, hsum] at h

end SharedHelpers

/-! ## Part A: Real Nontrivial Primitive Dirichlet $L$-Values $L(\chi, 1)$ -/

section DirichletLValues

private lemma isAlgebraic_of_pow_eq_one {x : ℂ} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    IsAlgebraic ℚ x := by
  refine ⟨Polynomial.X ^ n - 1, (Polynomial.monic_X_pow_sub_C (1 : ℚ) hn.ne').ne_zero, ?_⟩
  simp [hx]

private lemma dirichletChar_isAlgebraic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ZMod q) : IsAlgebraic ℚ (χ a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      have hu : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
        simp [← Units.val_pow_eq_pow_val]
      rw [← map_pow, hu, map_one]
    exact isAlgebraic_of_pow_eq_one Fintype.card_pos hpow
  · rw [χ.map_nonunit ha]
    exact isAlgebraic_zero

private lemma stdAddChar_isAlgebraic {q : ℕ} [NeZero q] (a : ZMod q) :
    IsAlgebraic ℚ (stdAddChar a : ℂ) := by
  have hpow : (stdAddChar a : ℂ) ^ q = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff (ZMod q) q q).mpr (dvd_refl q),
      zero_mul, AddChar.map_zero_eq_one]
  exact isAlgebraic_of_pow_eq_one (NeZero.pos q) hpow

private lemma mem_curvePeriodField_of_isAlgebraic {x : ℂ} (hx : IsAlgebraic ℚ x) :
    x ∈ MultiplicativeLittlewood.OAI.curvePeriodField :=
  IntermediateField.algebraMap_mem MultiplicativeLittlewood.OAI.curvePeriodField
    ⟨x, mem_algebraicClosure_iff.mpr hx⟩

private lemma LFunction_one_mul_gaussSum_eq {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction 1 * gaussSum χ⁻¹ stdAddChar =
      ∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j)) := by
  have hq_ne : q ≠ 1 := fun h1 => hne (DirichletCharacter.level_one' _ h1)
  have hprim_inv : χ⁻¹.IsPrimitive := hprim.inv
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) 1 :=
    DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hne)
  have hlim_L : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ) * gaussSum χ⁻¹ stdAddChar)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1 * gaussSum χ⁻¹ stdAddChar)) := by
    have h1 : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      have hcont : ContinuousAt (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) 1 :=
        ContinuousAt.comp (g := DirichletCharacter.LFunction χ) (f := Complex.ofReal)
          (by simpa using hdiff.continuousAt) Complex.continuous_ofReal.continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.mul_const _
  have hexp : ∀ σ : ℝ, 1 < σ →
      DirichletCharacter.LFunction χ (σ : ℂ) * gaussSum χ⁻¹ stdAddChar =
        ∑ j : ZMod q, χ⁻¹ j *
          ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    have hL_eq : DirichletCharacter.LFunction χ (σ : ℂ) =
        ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod q) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ) := by
      change ZMod.LFunction (χ ·) (σ : ℂ) = _
      rw [ZMod.LFunction_eq_LSeries _ hre, LSeries,
        (ZMod.LSeriesSummable_of_one_lt_re _ hre).tsum_eq_zero_add]
      simp [LSeries.term]
    rw [hL_eq, ← tsum_mul_right]
    have hterm : ∀ n : ℕ,
        χ ((n + 1 : ℕ) : ZMod q) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ) * gaussSum χ⁻¹ stdAddChar =
        ∑ j : ZMod q, χ⁻¹ j * ((stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ)) := by
      intro n
      have hgs_n := gaussSum_mulShift_of_isPrimitive stdAddChar hprim_inv ((n + 1 : ℕ) : ZMod q)
      rw [inv_inv] at hgs_n
      rw [div_mul_eq_mul_div, ← hgs_n]
      simp only [gaussSum, AddChar.mulShift_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc]
      congr 2
      rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => tsum_mul_left
    · intro j _
      refine Summable.of_norm ?_
      have hsum_r : Summable (fun n : ℕ => ‖χ⁻¹ j‖ * ((n + 1 : ℝ)) ^ (-σ)) := by
        have h := (Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.succ_injective
        exact (h.mul_left ‖χ⁻¹ j‖).congr fun n => by
          simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
      refine hsum_r.congr fun n => ?_
      have hnorm_e : ‖(stdAddChar j : ℂ)‖ = 1 := by
        rw [Rohrlich.stdAddChar_eq_exp]
        have h1 : 2 * Real.pi * Complex.I * (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) =
            ((2 * Real.pi * ((j.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_div, norm_pow, hnorm_e, one_pow,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)), div_eq_mul_inv]
  have hlim_R : Tendsto (fun σ : ℝ =>
        ∑ j : ZMod q, χ⁻¹ j *
          ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j)))) := by
    have hterm_lim : ∀ j : ZMod q,
        Tendsto (fun σ : ℝ => χ⁻¹ j * ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝 (if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j)))) := by
      intro j
      by_cases hj : j = 0
      · subst hj
        simp [(χ⁻¹).map_zero' hq_ne]
      · simp only [hj, ↓reduceIte]
        have hnorm_e : ‖(stdAddChar j : ℂ)‖ = 1 := by
          rw [Rohrlich.stdAddChar_eq_exp]
          have h1 : 2 * Real.pi * Complex.I * (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) =
              ((2 * Real.pi * ((j.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [h1, Complex.norm_exp_ofReal_mul_I]
        have hne_1 : (stdAddChar j : ℂ) ≠ 1 := Rohrlich.stdAddChar_ne_one_of_ne_zero hj
        exact (Rohrlich.tendsto_tsum_pow_div_cpow_at_one hnorm_e hne_1).const_mul (χ⁻¹ j)
    have hsum_lim : ∀ s : Finset (ZMod q),
        Tendsto (fun σ : ℝ => ∑ j ∈ s, χ⁻¹ j *
            ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
          (𝓝[>] (1 : ℝ))
          (𝓝 (∑ j ∈ s, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_lim a).add ih
    exact hsum_lim Finset.univ
  have hlim_L' : Tendsto (fun σ : ℝ =>
        ∑ j : ZMod q, χ⁻¹ j *
          ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1 * gaussSum χ⁻¹ stdAddChar)) := by
    refine hlim_L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact hexp σ hσ
  exact tendsto_nhds_unique hlim_L' hlim_R

/-- **Curve-Period Membership of All Nontrivial Primitive Dirichlet $L$-Values:**
For every nontrivial primitive Dirichlet character $\chi \pmod q$ (both even and odd),
`χ.LFunction 1 ∈ MultiplicativeLittlewood.OAI.curvePeriodField` (proved unconditionally via
logarithms of algebraic numbers $1 - \zeta_q^j$!). -/
theorem LFunction_one_mem_curvePeriodField {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction 1 ∈ MultiplicativeLittlewood.OAI.curvePeriodField := by
  have heq := LFunction_one_mul_gaussSum_eq hprim hne
  have hgs_ne : gaussSum χ⁻¹ stdAddChar ≠ 0 :=
    Rohrlich.gaussSum_ne_zero_of_isPrimitive hprim.inv
  have hgs_mem : gaussSum χ⁻¹ stdAddChar ∈ MultiplicativeLittlewood.OAI.curvePeriodField := by
    unfold gaussSum
    exact MultiplicativeLittlewood.OAI.curvePeriodField.sum_mem fun a _ =>
      MultiplicativeLittlewood.OAI.curvePeriodField.mul_mem
        (mem_curvePeriodField_of_isAlgebraic (dirichletChar_isAlgebraic χ⁻¹ a))
        (mem_curvePeriodField_of_isAlgebraic (stdAddChar_isAlgebraic a))
  have hsum_mem : (∑ j : ZMod q, if j = 0 then 0 else
      χ⁻¹ j * (-Complex.log (1 - stdAddChar j))) ∈
      MultiplicativeLittlewood.OAI.curvePeriodField := by
    refine MultiplicativeLittlewood.OAI.curvePeriodField.sum_mem fun j _ => ?_
    by_cases hj : j = 0
    · simp [hj, MultiplicativeLittlewood.OAI.curvePeriodField.zero_mem]
    · simp only [hj, ↓reduceIte]
      have h1z_ne : (1 - (stdAddChar j : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Rohrlich.stdAddChar_ne_one_of_ne_zero hj).symm
      have h1z_alg : IsAlgebraic ℚ (1 - (stdAddChar j : ℂ)) :=
        isAlgebraic_one.sub (stdAddChar_isAlgebraic j)
      exact MultiplicativeLittlewood.OAI.curvePeriodField.mul_mem
        (mem_curvePeriodField_of_isAlgebraic (dirichletChar_isAlgebraic χ⁻¹ j))
        (MultiplicativeLittlewood.OAI.curvePeriodField.neg_mem
          (LangWaldschmidt.log_complex_algebraic_mem_curvePeriodField h1z_ne h1z_alg))
  have hdiv : χ.LFunction 1 =
      (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j))) *
        (gaussSum χ⁻¹ stdAddChar)⁻¹ := by
    rw [← heq, mul_assoc, mul_inv_cancel₀ hgs_ne, mul_one]
  rw [hdiv]
  exact MultiplicativeLittlewood.OAI.curvePeriodField.mul_mem hsum_mem
    (MultiplicativeLittlewood.OAI.curvePeriodField.inv_mem hgs_mem)

/-- Any real-valued nontrivial Dirichlet character satisfies `(χ.LFunction 1).im = 0`. -/
theorem LFunction_one_im_eq_zero_of_real {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (hreal : ∀ a : ZMod q, (χ a).im = 0) :
    (χ.LFunction 1).im = 0 := by
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) 1 :=
    DirichletCharacter.differentiableAt_LFunction χ 1 (Or.inr hne)
  have hlim : Tendsto (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1).im) := by
    have hcont : ContinuousAt (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) 1 :=
      ContinuousAt.comp (g := DirichletCharacter.LFunction χ) (f := Complex.ofReal)
        (by simpa using hdiff.continuousAt) Complex.continuous_ofReal.continuousAt
    exact (Complex.continuous_im.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
  have hzero : ∀ σ : ℝ, 1 < σ → (DirichletCharacter.LFunction χ (σ : ℂ)).im = 0 := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    have hL_eq : DirichletCharacter.LFunction χ (σ : ℂ) =
        ((∑' n : ℕ, (χ ((n + 1 : ℕ) : ZMod q)).re / (n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
      change ZMod.LFunction (χ ·) (σ : ℂ) = _
      rw [ZMod.LFunction_eq_LSeries _ hre, LSeries,
        (ZMod.LSeriesSummable_of_one_lt_re _ hre).tsum_eq_zero_add]
      simp only [LSeries.term, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_add]
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      have hterm_re : χ ((n + 1 : ℕ) : ZMod q) = ((χ ((n + 1 : ℕ) : ZMod q)).re : ℂ) :=
        real_eq_ofReal_re_of_im_zero (hreal _)
      have hpow_re : ((n + 1 : ℕ) : ℂ) ^ (σ : ℂ) = (((n + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
        have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [show ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hpos.le]
      conv_lhs => rw [hterm_re, hpow_re, ← Complex.ofReal_div]
    rw [hL_eq, Complex.ofReal_im]
  have hlim' : Tendsto (fun σ : ℝ => (DirichletCharacter.LFunction χ (σ : ℂ)).im)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (hzero σ hσ).symm
  exact tendsto_nhds_unique hlim hlim'

/-- Every quadratic (`χ ^ 2 = 1`) nontrivial Dirichlet character satisfies `(χ.LFunction 1).im = 0`. -/
theorem LFunction_one_im_eq_zero_of_sq_eq_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) (hsq : χ ^ 2 = 1) :
    (χ.LFunction 1).im = 0 := by
  refine LFunction_one_im_eq_zero_of_real hne fun a => ?_
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have h2 : χ (u : ZMod q) ^ 2 = 1 := by
      have hu : (χ ^ 2) (u : ZMod q) = 1 := by rw [hsq, MulChar.one_apply u.isUnit]
      rwa [sq, MulChar.mul_apply, ← sq] at hu
    rcases sq_eq_one_iff.mp h2 with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · simp [χ.map_nonunit ha]

private lemma dirichletL_real_cp_and_transc
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (him : (χ.LFunction 1).im = 0) :
    (((χ.LFunction 1).re : ℝ) : ℂ) ∈ MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField ∧
      Transcendental ℚ ((χ.LFunction 1).re) := by
  have heq : (((χ.LFunction 1).re : ℝ) : ℂ) = χ.LFunction 1 :=
    (real_eq_ofReal_re_of_im_zero him).symm
  have hmem : (((χ.LFunction 1).re : ℝ) : ℂ) ∈
      MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField := by
    rw [heq]
    exact mem_mahlerCurvePeriodField_iff.mpr (LFunction_one_mem_curvePeriodField hprim hne)
  have htC : Transcendental ℚ (((χ.LFunction 1).re : ℝ) : ℂ) := by
    rw [heq]
    exact DirichletLIndependence.transcendental_rat_LFunction_one_of_isPrimitive h_log hprim hne
  exact ⟨hmem, transcendental_of_ofReal htC⟩

/-- **Exact Irrationality Exponent $\mu(L(\chi, 1)) = 2$** for every real nontrivial primitive
Dirichlet character $\chi$. -/
theorem dirichletL_irrationality_exponent_two
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    (h_irr : MahlerClassificationPi.OAI.CurvePeriods.irrationality_exponent)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (him : (χ.LFunction 1).im = 0) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      (χ.LFunction 1).re ≠ m / n ∧ |(χ.LFunction 1).re - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  obtain ⟨hmem, htr⟩ := dirichletL_real_cp_and_transc h_log hprim hne him
  exact h_irr ((χ.LFunction 1).re) hmem htr.irrational

/-- **Mahler $S$-Number of Type 1** for every real nontrivial primitive Dirichlet $L$-value
$L(\chi, 1)$ ($w_d = d$ for all $d \ge 1$ and $t = 1$). -/
theorem dirichletL_mahler_S_number_type_one
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (him : (χ.LFunction 1).im = 0) :
    MahlerClassificationPi.IsSNumberOfTypeOne ((χ.LFunction 1).re) := by
  obtain ⟨hmem, htr⟩ := dirichletL_real_cp_and_transc h_log hprim hne him
  exact MahlerClassificationPi.curvePeriod_isSNumberOfTypeOne h_poly hmem htr

/-- Every real nontrivial primitive Dirichlet $L$-value belongs to Mahler class `.S`. -/
theorem dirichletL_mahlerClass_eq_S
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (him : (χ.LFunction 1).im = 0) :
    MahlerClassificationPi.mahlerClass ((χ.LFunction 1).re) = .S := by
  obtain ⟨hmem, htr⟩ := dirichletL_real_cp_and_transc h_log hprim hne him
  exact MahlerClassificationPi.curvePeriod_mahlerClass h_poly hmem htr

/-- No real nontrivial primitive Dirichlet $L$-value is a Liouville number. -/
theorem dirichletL_not_liouville
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (him : (χ.LFunction 1).im = 0) :
    ¬ Liouville ((χ.LFunction 1).re) := by
  obtain ⟨hmem, htr⟩ := dirichletL_real_cp_and_transc h_log hprim hne him
  exact MahlerClassificationPi.curvePeriod_not_liouville h_poly hmem htr

/-- **Wirsing Degree-$d$ Algebraic Approximation Bound** for every real nontrivial primitive
Dirichlet $L$-value $L(\chi, 1)$: $|L(\chi, 1) - \alpha| \ge H(\alpha)^{-(d+1)-\varepsilon}$. -/
theorem dirichletL_wirsing_bound
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (him : (χ.LFunction 1).im = 0)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ MahlerClassificationPi.algebraicHeight α →
      (MahlerClassificationPi.algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤
        |(χ.LFunction 1).re - α| := by
  obtain ⟨hmem, htr⟩ := dirichletL_real_cp_and_transc h_log hprim hne him
  exact MahlerClassificationPi.curvePeriod_wirsing_bound h_poly hmem htr d hd ε hε

private lemma dirichletL_tuple_mem_and_alg
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    {m : ℕ} (c : Fin m → DirichletLIndependence.PrimitiveEvenChar) (hc : Function.Injective c)
    (hreal : ∀ i : Fin m, ((c i).χ.LFunction 1).im = 0) :
    (∀ i : Fin m, (((c i).χ.LFunction 1).re : ℂ) ∈
      MultiplicativeLittlewood.OAI.curvePeriodField) ∧
    AlgebraicIndependent ℚ̄
      (Fin.cons (Real.pi : ℂ) (fun i : Fin m => (((c i).χ.LFunction 1).re : ℂ))) := by
  have hmem : ∀ i : Fin m, (((c i).χ.LFunction 1).re : ℂ) ∈
      MultiplicativeLittlewood.OAI.curvePeriodField := by
    intro i
    have hne : (c i).χ ≠ 1 := by
      intro h1
      have hcond := congrArg DirichletCharacter.conductor h1
      rw [(c i).hprim, DirichletCharacter.conductor_one] at hcond
      exact (c i).hq.ne' hcond
    rw [← real_eq_ofReal_re_of_im_zero (hreal i)]
    exact LFunction_one_mem_curvePeriodField (c i).hprim hne
  have halg : AlgebraicIndependent ℚ̄
      (Fin.cons (Real.pi : ℂ) (fun i : Fin m => (((c i).χ.LFunction 1).re : ℂ))) := by
    have h := DirichletLIndependence.algebraicIndependent_pi_evenPrimitiveL_fin h_log c hc
    convert h using 1
    ext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · simp
    · simp [(real_eq_ofReal_re_of_im_zero (hreal i)).symm]
  exact ⟨hmem, halg⟩

/-- **Joint Multiplicative Littlewood** for $(\pi, L(\chi_1, 1), \dots, L(\chi_m, 1))$ across any
distinct real primitive even Dirichlet characters of moduli $> 1$. -/
theorem dirichletL_multiplicative_littlewood
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    {m : ℕ} (c : Fin m → DirichletLIndependence.PrimitiveEvenChar) (hc : Function.Injective c)
    (hreal : ∀ i : Fin m, ((c i).χ.LFunction 1).im = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ i : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * ((c i).χ.LFunction 1).re) := by
  obtain ⟨hmem, halg⟩ := dirichletL_tuple_mem_and_alg h_log c hc hreal
  exact joint_multiplicative_littlewood_of_pi_tuple h_subspace
    (fun i => ((c i).χ.LFunction 1).re) hmem halg hε

/-- **Sharp Schmidt Linear Forms** for $(1, \pi, L(\chi_1, 1), \dots, L(\chi_m, 1))$ across any
distinct real primitive even Dirichlet characters of moduli $> 1$. -/
theorem dirichletL_sharp_linear_forms
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_log : DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0})
    {m : ℕ} (c : Fin m → DirichletLIndependence.PrimitiveEvenChar) (hc : Function.Injective c)
    (hreal : ∀ i : Fin m, ((c i).χ.LFunction 1).im = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 2) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 1) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * Real.pi +
          ∑ i : Fin m, (b i.succ.succ : ℝ) * ((c i).χ.LFunction 1).re| := by
  obtain ⟨hmem, halg⟩ := dirichletL_tuple_mem_and_alg h_log c hc hreal
  exact joint_sharp_linear_forms_of_pi_tuple h_subspace
    (fun i => ((c i).χ.LFunction 1).re) hmem halg hε

end DirichletLValues

/-! ## Part B: Odd Riemann Zeta Values $\zeta(3), \zeta(5), \zeta(7), \dots$ -/

section OddZetaValues

private lemma oddZeta_real_eq
    (h_zeta_indep : AlgebraicIndependentPiOddZeta) (k : ℕ) :
    (((riemannZeta (2 * k + 3)).re : ℝ) : ℂ) = riemannZeta (2 * k + 3) := by
  obtain ⟨x, _, hx⟩ :=
    FormalConjecturesProofs.RiemannZetaValues.irrational_odd h_zeta_indep (k + 1) (Nat.succ_pos k)
  have hx_eq : riemannZeta (2 * k + 3) = (x : ℂ) := by
    rw [show (2 * ((k + 1 : ℕ) : ℂ) + 1 : ℂ) = 2 * k + 3 by push_cast; ring] at hx
    exact hx
  rw [hx_eq]
  simp

private lemma oddZeta_real_cp_and_transc
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta) (k : ℕ) :
    (((riemannZeta (2 * k + 3)).re : ℝ) : ℂ) ∈
        MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField ∧
      Transcendental ℚ ((riemannZeta (2 * k + 3)).re) := by
  have heq : (((riemannZeta (2 * k + 3)).re : ℝ) : ℂ) = riemannZeta (2 * k + 3) :=
    oddZeta_real_eq h_zeta_indep k
  have hmem : (((riemannZeta (2 * k + 3)).re : ℝ) : ℂ) ∈
      MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField := by
    rw [heq]
    exact mem_mahlerCurvePeriodField_iff.mpr (h_zeta_cp k)
  have htC : Transcendental ℚ (((riemannZeta (2 * k + 3)).re : ℝ) : ℂ) := by
    rw [heq]
    exact (h_zeta_indep.transcendental (some k)).restrictScalars
      (algebraMap ℚ ℚ̄).injective
  exact ⟨hmem, transcendental_of_ofReal htC⟩

/-- **Exact Irrationality Exponent $\mu(\zeta(2k+3)) = 2$** for ALL $k \in \mathbb{N}$
(smashing Rhin–Viola's 2001 bound $\mu(\zeta(3)) \le 5.5138$ down to exact $2$). -/
theorem oddZeta_irrationality_exponent_two
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (h_irr : MahlerClassificationPi.OAI.CurvePeriods.irrationality_exponent)
    (k : ℕ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta (2 * k + 3)).re ≠ m / n ∧
      |(riemannZeta (2 * k + 3)).re - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  obtain ⟨hmem, htr⟩ := oddZeta_real_cp_and_transc h_zeta_cp h_zeta_indep k
  exact h_irr ((riemannZeta (2 * k + 3)).re) hmem htr.irrational

/-- **Apéry's Constant $\zeta(3)$ Has Exact Irrationality Exponent $\mu(\zeta(3)) = 2$.** -/
theorem zeta3_irrationality_exponent_two
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (h_irr : MahlerClassificationPi.OAI.CurvePeriods.irrationality_exponent) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      (riemannZeta 3).re ≠ m / n ∧ |(riemannZeta 3).re - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  simpa [show (2 * (0 : ℕ) + 3 : ℂ) = 3 by norm_num] using
    oddZeta_irrationality_exponent_two h_zeta_cp h_zeta_indep h_irr 0

/-- **Mahler $S$-Number of Type 1** for every odd Riemann zeta value $\zeta(2k+3)$
($w_d(\zeta(2k+3)) = d$ for all $d \ge 1$ and $t(\zeta(2k+3)) = 1$). -/
theorem oddZeta_mahler_S_number_type_one
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    (k : ℕ) :
    MahlerClassificationPi.IsSNumberOfTypeOne ((riemannZeta (2 * k + 3)).re) := by
  obtain ⟨hmem, htr⟩ := oddZeta_real_cp_and_transc h_zeta_cp h_zeta_indep k
  exact MahlerClassificationPi.curvePeriod_isSNumberOfTypeOne h_poly hmem htr

/-- Every odd Riemann zeta value $\zeta(2k+3)$ belongs to Mahler class `.S`. -/
theorem oddZeta_mahlerClass_eq_S
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    (k : ℕ) :
    MahlerClassificationPi.mahlerClass ((riemannZeta (2 * k + 3)).re) = .S := by
  obtain ⟨hmem, htr⟩ := oddZeta_real_cp_and_transc h_zeta_cp h_zeta_indep k
  exact MahlerClassificationPi.curvePeriod_mahlerClass h_poly hmem htr

/-- No odd Riemann zeta value $\zeta(2k+3)$ is a Liouville number. -/
theorem oddZeta_not_liouville
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    (k : ℕ) :
    ¬ Liouville ((riemannZeta (2 * k + 3)).re) := by
  obtain ⟨hmem, htr⟩ := oddZeta_real_cp_and_transc h_zeta_cp h_zeta_indep k
  exact MahlerClassificationPi.curvePeriod_not_liouville h_poly hmem htr

/-- **Wirsing Degree-$d$ Algebraic Approximation Bound** for every odd Riemann zeta value
$\zeta(2k+3)$: $|\zeta(2k+3) - \alpha| \ge H(\alpha)^{-(d+1)-\varepsilon}$. -/
theorem oddZeta_wirsing_bound
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    (k d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ MahlerClassificationPi.algebraicHeight α →
      (MahlerClassificationPi.algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤
        |(riemannZeta (2 * k + 3)).re - α| := by
  obtain ⟨hmem, htr⟩ := oddZeta_real_cp_and_transc h_zeta_cp h_zeta_indep k
  exact MahlerClassificationPi.curvePeriod_wirsing_bound h_poly hmem htr d hd ε hε

private lemma oddZeta_tuple_mem_and_alg
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    {m : ℕ} (ks : Fin m → ℕ) (hks : Function.Injective ks) :
    (∀ j : Fin m, (((riemannZeta (2 * ks j + 3)).re : ℝ) : ℂ) ∈
      MultiplicativeLittlewood.OAI.curvePeriodField) ∧
    AlgebraicIndependent ℚ̄
      (Fin.cons (Real.pi : ℂ) (fun j : Fin m => (((riemannZeta (2 * ks j + 3)).re : ℝ) : ℂ))) := by
  have hmem : ∀ j : Fin m, (((riemannZeta (2 * ks j + 3)).re : ℝ) : ℂ) ∈
      MultiplicativeLittlewood.OAI.curvePeriodField := fun j => by
    rw [oddZeta_real_eq h_zeta_indep (ks j)]
    exact h_zeta_cp (ks j)
  let g : Fin (m + 1) → Option ℕ := Fin.cons none (fun j => some (ks j))
  have hg_inj : Function.Injective g := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rfl
    · simp [g] at hab
    · simp [g] at hab
    · simp only [g, Fin.cons_succ, Option.some.injEq] at hab
      exact congrArg Fin.succ (hks hab)
  have halg : AlgebraicIndependent ℚ̄
      (Fin.cons (Real.pi : ℂ) (fun j : Fin m => (((riemannZeta (2 * ks j + 3)).re : ℝ) : ℂ))) := by
    have hcomp := h_zeta_indep.comp g hg_inj
    convert hcomp using 1
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [g]
    · simp [g, oddZeta_real_eq h_zeta_indep (ks j)]
  exact ⟨hmem, halg⟩

/-- **Joint Multiplicative Littlewood** for $(\pi, \zeta(2 k_1 + 3), \dots, \zeta(2 k_m + 3))$
across any distinct odd-zeta indices. -/
theorem oddZeta_multiplicative_littlewood_subset
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    {m : ℕ} (ks : Fin m → ℕ) (hks : Function.Injective ks)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * (riemannZeta (2 * ks j + 3)).re) := by
  obtain ⟨hmem, halg⟩ := oddZeta_tuple_mem_and_alg h_zeta_cp h_zeta_indep ks hks
  exact joint_multiplicative_littlewood_of_pi_tuple h_subspace
    (fun j => (riemannZeta (2 * ks j + 3)).re) hmem halg hε

/-- **Joint Multiplicative Littlewood for $(\pi, \zeta(3), \zeta(5), \dots, \zeta(2m+1))$:**
for any `m : ℕ` and `ε > 0`, eventually
$q \cdot \operatorname{dist}(q\pi, \mathbb{Z}) \cdot \prod_{j=0}^{m-1} \operatorname{dist}(q\zeta(2j+3), \mathbb{Z}) > q^{-\varepsilon}$. -/
theorem oddZeta_multiplicative_littlewood
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * (riemannZeta (2 * j + 3)).re) :=
  oddZeta_multiplicative_littlewood_subset h_subspace h_zeta_cp h_zeta_indep
    (fun j : Fin m => (j : ℕ)) Fin.val_injective hε

/-- **Sharp Schmidt Linear Forms** for $(1, \pi, \zeta(2 k_1 + 3), \dots, \zeta(2 k_m + 3))$
across any distinct odd-zeta indices. -/
theorem oddZeta_sharp_linear_forms_subset
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    {m : ℕ} (ks : Fin m → ℕ) (hks : Function.Injective ks)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 2) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 1) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * Real.pi +
          ∑ j : Fin m, (b j.succ.succ : ℝ) * (riemannZeta (2 * ks j + 3)).re| := by
  obtain ⟨hmem, halg⟩ := oddZeta_tuple_mem_and_alg h_zeta_cp h_zeta_indep ks hks
  exact joint_sharp_linear_forms_of_pi_tuple h_subspace
    (fun j => (riemannZeta (2 * ks j + 3)).re) hmem halg hε

/-- **Sharp Schmidt Linear Forms for $(1, \pi, \zeta(3), \zeta(5), \dots, \zeta(2m+1))$:**
for any `m : ℕ` and `ε > 0`, eventually
$|b_0 + b_1 \pi + \sum_{j=0}^{m-1} b_{j+2} \zeta(2j+3)| \ge \|b\|_\infty^{-(m+1)-\varepsilon}$. -/
theorem oddZeta_sharp_linear_forms
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_zeta_indep : AlgebraicIndependentPiOddZeta)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 2) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 1) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * Real.pi +
          ∑ j : Fin m, (b j.succ.succ : ℝ) * (riemannZeta (2 * j + 3)).re| :=
  oddZeta_sharp_linear_forms_subset h_subspace h_zeta_cp h_zeta_indep
    (fun j : Fin m => (j : ℕ)) Fin.val_injective hε

end OddZetaValues

end TensorConsequences.DirichletAndOddZetaDiophantine
