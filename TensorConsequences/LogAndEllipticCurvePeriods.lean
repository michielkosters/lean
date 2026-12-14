module

public import Mathlib
public import TensorConsequences.MahlerClassificationPi
public import FormalConjecturesProofs.SchanuelInterface

/-!
# Diophantine Classification of Logarithmic, Inverse-Trig, and Elliptic Curve Periods

This module combines OpenAI's `CurvePeriodApproximation.lean` interfaces (reused directly from
`TensorConsequences.MahlerClassificationPi.OAI.CurvePeriods`) with Schanuel's conjecture
(`FormalConjecturesProofs.SchanuelConjecture` at $n = 1$) and explicit denominator-free smooth
affine curve presentations to establish:

1. **Unconditional `curvePeriodField` membership** for $\log r$ ($r > 0$ algebraic), $\arctan a$
   ($a$ algebraic), and $\arcsin b$ ($b \in [-1, 1]$ algebraic).
2. **Transcendence from `SchanuelConjecture` ($n = 1$)** for $\log r$ ($r \neq 1$), $\arctan a$
   ($a \neq 0$), and $\arcsin b$ ($b \neq 0$), yielding exact irrationality exponent $\mu = 2$,
   Mahler $S$-number classification of type $1$ (`mahlerClass = .S`, `mahlerType = 1`,
   `mahlerExpo d = d`, `¬ Liouville`), degree-$d$ Wirsing algebraic approximation bounds, and
   simultaneous approximation bounds — in particular for $\log 2$.
3. **Unconditional explicit denominator-free curve-period membership** of Gauss's lemniscate
   constant $\varpi = 2 \int_0^1 \frac{dx}{\sqrt{1 - x^4}}$ on the smooth affine curve
   $Y^2 + X^4 - 1 = 0$ (1-form $y\,dx - \frac{1}{2} x\,dy$) and of the complete elliptic
   integral of the second kind $E(k) = \int_0^1 \sqrt{\frac{1 - k^2 x^2}{1 - x^2}}\,dx$ for
   algebraic $k \in (0, 1)$ on the smooth affine curve $Y^2 - (1 - X^2)(1 - k^2 X^2) = 0$
   (1-form $(1 - k^2 x^2) A(x) y\,dx + 2(1 - k^2 x^2) B(x)\,dy$ via an explicit polynomial
   Bézout identity $A(X) P(X) + B(X) P'(X) = 1$), together with conditional Diophantine
   consequences whenever these periods are transcendental.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.LogAndEllipticCurvePeriods

open Filter Polynomial MeasureTheory intervalIntegral
open TensorConsequences.MahlerClassificationPi
open TensorConsequences.MahlerClassificationPi.OAI.CurvePeriods
open FormalConjecturesProofs

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## General Curve-Period Diophantine Wrappers -/

section CurvePeriodDiophantine

/-- Any irrational real element of `curvePeriodField` has exact irrationality exponent `2`. -/
theorem curvePeriod_irrationality_exponent (hirr : OAI.CurvePeriods.irrationality_exponent)
    {ξ : ℝ} (hξ : (ξ : ℂ) ∈ curvePeriodField) (ht : Transcendental ℚ ξ) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      ξ ≠ m / n ∧ |ξ - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  hirr ξ hξ ht.irrational

/-- Any transcendental real element of `curvePeriodField` satisfies the sharp simultaneous
approximation bounds of `OAI.CurvePeriods.simultaneous_approximation`. -/
theorem curvePeriod_simultaneous_approximation
    (hsim : OAI.CurvePeriods.simultaneous_approximation)
    {ξ : ℝ} (hξ : (ξ : ℂ) ∈ curvePeriodField) (ht : Transcendental ℚ ξ)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * ξ ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) :=
  hsim ξ hξ ht d hd ε hε

end CurvePeriodDiophantine

/-! ## Algebraic Helpers in `ℂ` and `ℚ̄` -/

section AlgebraicHelpers

private lemma mem_qbar_of_isAlgebraic_real {x : ℝ} (hx : IsAlgebraic ℚ x) :
    (x : ℂ) ∈ (ℚ̄ : Set ℂ) := by
  rw [SetLike.mem_coe, mem_algebraicClosure_iff]
  exact hx.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)

private lemma I_mem_qbar : Complex.I ∈ (ℚ̄ : Set ℂ) := by
  rw [SetLike.mem_coe, mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp [Complex.I_sq]⟩
  intro h
  have h0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
  simp at h0

private lemma isAlgebraic_of_sq_mem_qbar {z : ℂ} (hz : z ^ 2 ∈ (ℚ̄ : Set ℂ)) :
    z ∈ (ℚ̄ : Set ℂ) := by
  rw [SetLike.mem_coe, mem_algebraicClosure_iff] at hz ⊢
  obtain ⟨P, hP0, hPval⟩ := hz
  refine ⟨P.comp (Polynomial.X ^ 2), ?_, ?_⟩
  · intro hcomp
    rw [Polynomial.comp_eq_zero_iff] at hcomp
    rcases hcomp with h | h
    · exact hP0 h
    · have hdeg := congrArg Polynomial.natDegree h.2
      simp at hdeg
  · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X, hPval]

private lemma transcendental_of_algIndep_finOne {y : Fin 1 → ℂ}
    (hy : AlgebraicIndependent ℚ y) : Transcendental ℚ (y 0) := by
  intro halg
  obtain ⟨P, hP0, hPval⟩ := halg
  let e := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
  let Q : MvPolynomial (Fin 1) ℚ := e.symm P
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hP0
    simpa [Q] using congrArg e h0
  have hQval : MvPolynomial.aeval y Q = 0 := by
    have hcomp : (MvPolynomial.aeval y).comp e.symm.toAlgHom = Polynomial.aeval (y 0) := by
      apply Polynomial.algHom_ext
      simp [e, MvPolynomial.uniqueAlgEquiv]
    have := congrArg (fun f : ℚ[X] →ₐ[ℚ] ℂ => f P) hcomp
    simpa [Q, hPval] using this
  exact hQ0 (hy (by simpa using hQval))

end AlgebraicHelpers

/-! ## Exponential Curve-Period Engine (`exp α ∈ ℚ̄ → α ∈ curvePeriodField`) -/

section ExpCurvePeriod

open KaehlerDifferential

private lemma curvePeriodField_mem_of_exp_mem {α : ℂ} (hα : Complex.exp α ∈ (ℚ̄ : Set ℂ)) :
    α ∈ curvePeriodField := by
  let A := Localization.Away (Polynomial.X : Polynomial ℚ̄)
  have hPoly : Algebra.IsStandardSmoothOfRelativeDimension 1 ℚ̄ (Polynomial ℚ̄) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      (MvPolynomial.uniqueAlgEquiv (↥ℚ̄) (Fin 1))
  have hLoc : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial ℚ̄) A :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (Polynomial.X : Polynomial ℚ̄)
  have hA1 : Algebra.IsStandardSmoothOfRelativeDimension 1 ℚ̄ A := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 ℚ̄ (Polynomial ℚ̄) A
    simpa using this
  have hStd : Algebra.IsStandardSmooth ℚ̄ A :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have hSmooth : Algebra.Smooth ℚ̄ A := inferInstance
  have hNontriv : Nontrivial A := by
    have hinj : Function.Injective (algebraMap (Polynomial ℚ̄) A) :=
      IsLocalization.injective A (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
    exact hinj.nontrivial
  have hRank : Module.rankAtStalk (R := A) Ω[A⁄ℚ̄] = 1 := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    have hr : Module.rank A Ω[A⁄ℚ̄] = ((1 : ℕ) : Cardinal) :=
      Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
    rw [← Module.finrank_eq_rank] at hr
    exact_mod_cast hr
  let γ : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * α)
  have hγ_ne : ∀ s : ℝ, γ s ≠ 0 := fun s => Complex.exp_ne_zero _
  have hγ_smooth : ContDiff ℝ 1 γ := by
    have hlin : ContDiff ℝ 1 (fun s : ℝ => (s : ℂ) * α) :=
      (Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const
    exact Complex.contDiff_exp.comp hlin
  let ev : ℝ → Polynomial ℚ̄ →ₐ[ℚ̄] ℂ := fun s => Polynomial.aeval (γ s)
  have hev_unit : ∀ s : ℝ, IsUnit ((ev s).toRingHom Polynomial.X) := fun s =>
    isUnit_iff_ne_zero.mpr (by
      change ev s Polynomial.X ≠ 0
      simpa [ev] using hγ_ne s)
  let c : ℝ → A →ₐ[ℚ̄] ℂ := fun s =>
    { toRingHom := IsLocalization.Away.lift (Polynomial.X : Polynomial ℚ̄) (hev_unit s)
      commutes' := fun q => by
        change IsLocalization.Away.lift (Polynomial.X : Polynomial ℚ̄) (hev_unit s)
          (algebraMap (Polynomial ℚ̄) A (algebraMap (↥ℚ̄) (Polynomial ℚ̄) q)) =
          algebraMap (↥ℚ̄) ℂ q
        rw [IsLocalization.Away.lift_eq]
        exact (ev s).commutes q }
  have hc_eval : ∀ (s : ℝ) (P : Polynomial ℚ̄),
      c s (algebraMap (Polynomial ℚ̄) A P) = Polynomial.aeval (γ s) P := by
    intro s P
    change IsLocalization.Away.lift (Polynomial.X : Polynomial ℚ̄) (hev_unit s)
      (algebraMap (Polynomial ℚ̄) A P) = ev s P
    exact IsLocalization.Away.lift_eq _ _ P
  have hc_rep : ∀ f : A, ∃ (P : Polynomial ℚ̄) (k : ℕ),
      ∀ s : ℝ, c s f = Polynomial.aeval (γ s) P * ((γ s) ^ k)⁻¹ := by
    intro f
    obtain ⟨⟨P, y⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial ℚ̄)) f
    obtain ⟨k, hk⟩ := y.2
    refine ⟨P, k, fun s => ?_⟩
    have hmap := congrArg (c s) hy
    simp only [map_mul] at hmap
    rw [hc_eval s P, ← hk, hc_eval s (Polynomial.X ^ k), map_pow, Polynomial.aeval_X] at hmap
    have hpow_ne : (γ s) ^ k ≠ 0 := pow_ne_zero k (hγ_ne s)
    exact (eq_mul_inv_iff_mul_eq₀ hpow_ne).mpr hmap
  have hc_contDiff : ∀ f : A, ContDiff ℝ 1 (fun s => c s f) := by
    intro f
    obtain ⟨P, k, hf⟩ := hc_rep f
    have heq : (fun s => c s f) = fun s => Polynomial.aeval (γ s) P * ((γ s) ^ k)⁻¹ :=
      funext hf
    rw [heq]
    have hP : ContDiff ℝ 1 (fun s => Polynomial.aeval (γ s) P) := by
      have hpoly : ∀ Q : Polynomial ℚ̄, ContDiff ℝ 1 (fun s => Polynomial.aeval (γ s) Q) := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p q ihp ihq =>
          simp only [map_add]
          exact ihp.add ihq
        | monomial n a =>
          simp only [Polynomial.aeval_monomial]
          exact contDiff_const.mul (hγ_smooth.pow n)
      exact hpoly P
    have hinv : ContDiff ℝ 1 (fun s => ((γ s) ^ k)⁻¹) :=
      (hγ_smooth.pow k).inv (fun s => pow_ne_zero k (hγ_ne s))
    exact hP.mul hinv
  have hmem_qbar : ∀ {z : ℂ}, z ∈ (ℚ̄ : Set ℂ) → ∀ f : A,
      (∀ s : ℝ, γ s = z → c s f ∈ (ℚ̄ : Set ℂ)) := by
    intro z hz f s hzs
    obtain ⟨P, k, hf⟩ := hc_rep f
    rw [hf s, hzs]
    clear hf
    have hP : Polynomial.aeval z P ∈ ℚ̄ := by
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp only [map_add]
        exact ℚ̄.add_mem ihp ihq
      | monomial n a =>
        simp only [Polynomial.aeval_monomial]
        exact ℚ̄.mul_mem a.2 (ℚ̄.pow_mem hz n)
    exact ℚ̄.mul_mem hP (ℚ̄.inv_mem (ℚ̄.pow_mem hz k))
  have h0_mem : ∀ f : A, c 0 f ∈ (ℚ̄ : Set ℂ) :=
    fun f => hmem_qbar ℚ̄.one_mem f 0 (by simp [γ])
  have h1_mem : ∀ f : A, c 1 f ∈ (ℚ̄ : Set ℂ) :=
    fun f => hmem_qbar hα f 1 (by simp [γ])
  let xA : A := algebraMap (Polynomial ℚ̄) A Polynomial.X
  let xInvA : A := IsLocalization.Away.invSelf (Polynomial.X : Polynomial ℚ̄)
  have hxA_val : ∀ s : ℝ, c s xA = γ s := fun s => by
    rw [hc_eval s Polynomial.X, Polynomial.aeval_X]
  have hxInvA_val : ∀ s : ℝ, c s xInvA = (γ s)⁻¹ := fun s => by
    have hmul : xA * xInvA = 1 := IsLocalization.Away.mul_invSelf (Polynomial.X : Polynomial ℚ̄)
    have hcmul := congrArg (c s) hmul
    rw [map_mul, map_one, hxA_val s] at hcmul
    exact eq_inv_of_mul_eq_one_right hcmul
  have hderiv_xA : ∀ s : ℝ, deriv (fun u => c u xA) s = α * γ s := by
    intro s
    have hfn : (fun u => c u xA) = γ := funext hxA_val
    rw [hfn]
    have hd : HasDerivAt (fun u : ℝ => (u : ℂ) * α) α s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const α
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * α))
        (Complex.exp ((s : ℂ) * α) * α) s :=
      (Complex.hasDerivAt_exp ((s : ℂ) * α)).comp s hd
    simpa [γ, mul_comm] using hexp.deriv
  have hint_eq : iteratedIntegral (fun s => c s) [[(xInvA, xA)]] 1 = α := by
    simp only [iteratedIntegral, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, mul_one]
    have hconst : (fun s : ℝ => c s xInvA * deriv (fun u => c u xA) s) = fun _ => α := by
      ext s
      rw [hxInvA_val s, hderiv_xA s]
      field_simp [hγ_ne s]
    rw [hconst, intervalIntegral.integral_const]
    simp
  refine IntermediateField.subset_adjoin ℚ̄ _ ?_
  refine ⟨A, inferInstance, inferInstance, hSmooth, c, hRank,
    fun f => (hc_contDiff f).continuous.continuousOn,
    ⟨1, fun i => if i = 0 then 0 else 1, rfl, rfl, fun i hi => ?_⟩,
    h0_mem, h1_mem, [[(xInvA, xA)]], hint_eq.symm⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  refine ⟨by norm_num, fun f => (hc_contDiff f).contDiffOn⟩

end ExpCurvePeriod

/-! ## Smooth Affine Plane-Curve Helpers (`Smooth ℚ̄ A` and `rankAtStalk Ω[A⁄ℚ̄] = 1`) -/

section SmoothAffineCurveHelpers

open KaehlerDifferential

private lemma smooth_and_rankAtStalk_one_of_quotient
    {K : Type*} [Field K]
    (f c0 c1 c2 : MvPolynomial (Fin 2) K)
    (hbez : c0 * f + c1 * MvPolynomial.pderiv 0 f + c2 * MvPolynomial.pderiv 1 f = 1) :
    let A := MvPolynomial (Fin 2) K ⧸ Ideal.span {f}
    Algebra.Smooth K A ∧ Module.rankAtStalk (R := A) Ω[A⁄K] = 1 := by
  classical
  intro A
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
  let mkA : MvPolynomial (Fin 2) K →ₐ[K] A := Ideal.Quotient.mkₐ K I
  have hmkA_surj : Function.Surjective mkA := Ideal.Quotient.mkₐ_surjective K I
  have haeval_eq : MvPolynomial.aeval (fun i : Fin 2 => mkA (MvPolynomial.X i)) = mkA := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hsurj_val : Function.Surjective
      (MvPolynomial.aeval (fun i : Fin 2 => mkA (MvPolynomial.X i)) :
        MvPolynomial (Fin 2) K →ₐ[K] A) := by
    rw [haeval_eq]
    exact hmkA_surj
  let G : Algebra.Generators K A (Fin 2) :=
    Algebra.Generators.ofSurjective (fun i : Fin 2 => mkA (MvPolynomial.X i)) hsurj_val
  have hker : G.ker = I := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val (R := K) (S := A) G]
    change RingHom.ker
      (MvPolynomial.aeval (fun i : Fin 2 => mkA (MvPolynomial.X i)) :
        MvPolynomial (Fin 2) K →ₐ[K] A) = I
    rw [haeval_eq]
    ext p
    change Ideal.Quotient.mk I p = 0 ↔ p ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  let P : Fin 2 → Algebra.PreSubmersivePresentation K A (Fin 2) Unit := fun k =>
    { toGenerators := G
      relation := fun _ => f
      span_range_relation_eq_ker := by
        rw [hker]
        simp [I]
      map := fun _ => k
      map_inj := fun _ _ _ => rfl }
  have hFinPres : Algebra.FinitePresentation K A :=
    (P 0).finitePresentation_of_isFinite
  let s : Fin 2 → A := fun k => mkA (MvPolynomial.pderiv k f)
  have hP_jac : ∀ k : Fin 2, (P k).jacobian = s k := by
    intro k
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have hdet : (P k).jacobiMatrix.det = MvPolynomial.pderiv k f := by
      rw [Matrix.det_unique]
      exact (P k).jacobiMatrix_apply () ()
    rw [hdet, Algebra.Generators.algebraMap_apply]
    change MvPolynomial.aeval (fun i : Fin 2 => mkA (MvPolynomial.X i)) (MvPolynomial.pderiv k f) = s k
    rw [haeval_eq]
  have hloc_std : ∀ k : Fin 2,
      Algebra.IsStandardSmoothOfRelativeDimension 1 K (Localization.Away (s k)) := by
    intro k
    let Ak := Localization.Away (s k)
    let Qloc : Algebra.PreSubmersivePresentation A Ak Unit Unit :=
      Algebra.PreSubmersivePresentation.localizationAway Ak (s k)
    let Qk : Algebra.PreSubmersivePresentation K Ak (Unit ⊕ Fin 2) (Unit ⊕ Unit) :=
      Qloc.comp (P k)
    have hjac_unit : IsUnit Qk.jacobian := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.PreSubmersivePresentation.localizationAway_jacobian, hP_jac k, Algebra.smul_def]
      have hu : IsUnit (algebraMap A Ak (s k)) :=
        IsLocalization.Away.algebraMap_isUnit (s k)
      exact hu.mul hu
    let Sk : Algebra.SubmersivePresentation K Ak (Unit ⊕ Fin 2) (Unit ⊕ Unit) :=
      ⟨Qk, hjac_unit⟩
    have hdim : Sk.dimension = 1 := by
      change Qk.dimension = 1
      rw [Algebra.PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
      change (Algebra.Presentation.localizationAway Ak (s k)).dimension + (P k).dimension = 1
      rw [Algebra.Presentation.localizationAway_dimension_zero, zero_add]
      change Nat.card (Fin 2) - Nat.card Unit = 1
      simp
    exact Sk.isStandardSmoothOfRelativeDimension hdim
  have hs_span : ∀ p : PrimeSpectrum A, ∃ k : Fin 2, s k ∉ p.asIdeal := by
    intro p
    by_contra hnone
    have h0 : s 0 ∈ p.asIdeal := by
      by_contra h0n; exact hnone ⟨0, h0n⟩
    have h1 : s 1 ∈ p.asIdeal := by
      by_contra h1n; exact hnone ⟨1, h1n⟩
    have hf0 : mkA f = 0 := by
      change Ideal.Quotient.mk I f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have hbezA := congrArg mkA hbez
    simp only [map_add, map_mul, map_one, hf0, mul_zero, zero_add] at hbezA
    have h1_mem : (1 : A) ∈ p.asIdeal := by
      rw [← hbezA]
      exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ h0) (p.asIdeal.mul_mem_left _ h1)
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have hsmoothLocus : Algebra.smoothLocus K A = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := hs_span p
    have hstd_k : Algebra.IsStandardSmooth K (Localization.Away (s k)) :=
      @Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 K _ _ _ _ (hloc_std k)
    have hsm_k : Algebra.Smooth K (Localization.Away (s k)) := inferInstance
    have hsub : ↑(PrimeSpectrum.basicOpen (s k)) ⊆ Algebra.smoothLocus K A :=
      Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hsm_k
    exact hsub hk
  have hformallySmooth : Algebra.FormallySmooth K A :=
    Algebra.smoothLocus_eq_univ_iff.mp hsmoothLocus
  have hSmooth : Algebra.Smooth K A := ⟨hformallySmooth, hFinPres⟩
  refine ⟨hSmooth, ?_⟩
  ext p
  obtain ⟨k, hk⟩ := hs_span p
  let Ak := Localization.Away (s k)
  have hstd_k : Algebra.IsStandardSmoothOfRelativeDimension 1 K Ak := hloc_std k
  have hmem_range : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A Ak)) := by
    rw [PrimeSpectrum.localization_away_comap_range Ak (s k)]
    exact hk
  obtain ⟨q, rfl⟩ := hmem_range
  have hNontriv : Nontrivial Ak :=
    ⟨⟨1, 0, fun h10 => q.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ (by simp [h10]) isUnit_one)⟩⟩
  have hStd_k : Algebra.IsStandardSmooth K Ak :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have hFree_k : Module.Free Ak Ω[Ak⁄K] := inferInstance
  have hRank_k : Module.rank Ak Ω[Ak⁄K] = ((1 : ℕ) : Cardinal) :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential 1
  have hRankAt_q : Module.rankAtStalk (R := Ak) Ω[Ak⁄K] q = 1 := by
    rw [Module.rankAtStalk_eq_finrank_of_free]
    rw [← Module.finrank_eq_rank] at hRank_k
    exact_mod_cast hRank_k
  have hProjA : Module.Projective A Ω[A⁄K] := inferInstance
  have hFinA : Module.Finite A Ω[A⁄K] := inferInstance
  have hIBC : IsBaseChange Ak (KaehlerDifferential.map K K A Ak) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers (s k)) Ak
      (KaehlerDifferential.map K K A Ak)).mp inferInstance
  have hRankAt_p := Module.rankAtStalk_isBaseChange hIBC q
  rw [← hRankAt_p, hRankAt_q]
  rfl

end SmoothAffineCurveHelpers

/-! ## Part 1: `curvePeriodField` Membership for `log r`, `arctan a`, `arcsin b` -/

section Part1Membership

private lemma exp_two_mul_I_mul_arctan (a : ℝ) :
    Complex.exp (2 * Complex.I * (Real.arctan a : ℂ)) =
      (1 + Complex.I * (a : ℂ)) / (1 - Complex.I * (a : ℂ)) := by
  have h1 : (1 - Complex.I * (a : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hsq : Complex.exp (2 * Complex.I * (Real.arctan a : ℂ)) =
      (Complex.exp ((Real.arctan a : ℂ) * Complex.I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  have hpos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hsq_r : (Real.sqrt (1 + a ^ 2)) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt hpos.le
  have hsq_c : ((Real.sqrt (1 + a ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (a : ℂ) ^ 2 := by
    exact_mod_cast hsq_r
  have hne_s : ((Real.sqrt (1 + a ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hnum : (1 : ℂ) + (a : ℂ) ^ 2 = (1 + Complex.I * (a : ℂ)) * (1 - Complex.I * (a : ℂ)) := by
    ring_nf
    simp [Complex.I_sq]
  have hden : ((Real.sqrt (1 + a ^ 2) : ℝ) : ℂ) ^ 2 =
      (1 + Complex.I * (a : ℂ)) * (1 - Complex.I * (a : ℂ)) := by
    rw [hsq_c, hnum]
  have hplus : 1 + Complex.I * (a : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  calc ((↑(1 / Real.sqrt (1 + a ^ 2)) : ℂ) + ↑(a / Real.sqrt (1 + a ^ 2)) * Complex.I) ^ 2
      = ((1 + Complex.I * (a : ℂ)) / (Real.sqrt (1 + a ^ 2) : ℂ)) ^ 2 := by
          push_cast
          ring
    _ = (1 + Complex.I * (a : ℂ)) ^ 2 / (Real.sqrt (1 + a ^ 2) : ℂ) ^ 2 := by
          rw [div_pow]
    _ = (1 + Complex.I * (a : ℂ)) ^ 2 /
          ((1 + Complex.I * (a : ℂ)) * (1 - Complex.I * (a : ℂ))) := by
          rw [hden]
    _ = (1 + Complex.I * (a : ℂ)) / (1 - Complex.I * (a : ℂ)) := by
          field_simp [hplus, h1]

private lemma exp_I_mul_arcsin {b : ℝ} (hb1 : -1 ≤ b) (hb2 : b ≤ 1) :
    Complex.exp (Complex.I * (Real.arcsin b : ℂ)) =
      (Real.sqrt (1 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arcsin, Real.sin_arcsin hb1 hb2]
  ring

/-- For every real `r > 0` algebraic over `ℚ`, `(Real.log r : ℂ) ∈ curvePeriodField`. -/
theorem log_mem_curvePeriodField {r : ℝ} (hr : 0 < r) (halg : IsAlgebraic ℚ r) :
    (Real.log r : ℂ) ∈ curvePeriodField := by
  have hexp : Complex.exp (Real.log r : ℂ) ∈ (ℚ̄ : Set ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
    exact mem_qbar_of_isAlgebraic_real halg
  exact curvePeriodField_mem_of_exp_mem hexp

/-- For every real `a` algebraic over `ℚ`, `(Real.arctan a : ℂ) ∈ curvePeriodField`. -/
theorem arctan_mem_curvePeriodField {a : ℝ} (halg : IsAlgebraic ℚ a) :
    (Real.arctan a : ℂ) ∈ curvePeriodField := by
  have ha_mem : (a : ℂ) ∈ (ℚ̄ : Set ℂ) := mem_qbar_of_isAlgebraic_real halg
  have hqbar : (1 + Complex.I * (a : ℂ)) / (1 - Complex.I * (a : ℂ)) ∈ (ℚ̄ : Set ℂ) :=
    ℚ̄.div_mem (ℚ̄.add_mem ℚ̄.one_mem (ℚ̄.mul_mem I_mem_qbar ha_mem))
      (ℚ̄.sub_mem ℚ̄.one_mem (ℚ̄.mul_mem I_mem_qbar ha_mem))
  have hexp : Complex.exp (2 * Complex.I * (Real.arctan a : ℂ)) ∈ (ℚ̄ : Set ℂ) := by
    rw [exp_two_mul_I_mul_arctan]
    exact hqbar
  have h2I_mul : 2 * Complex.I * (Real.arctan a : ℂ) ∈ curvePeriodField :=
    curvePeriodField_mem_of_exp_mem hexp
  have h2I_mem : (2 * Complex.I : ℂ) ∈ curvePeriodField := by
    have hq : 2 * Complex.I ∈ (ℚ̄ : Set ℂ) :=
      ℚ̄.mul_mem (ℚ̄.natCast_mem 2) I_mem_qbar
    exact IntermediateField.algebraMap_mem curvePeriodField ⟨2 * Complex.I, hq⟩
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have heq : (Real.arctan a : ℂ) = (2 * Complex.I)⁻¹ * (2 * Complex.I * (Real.arctan a : ℂ)) := by
    field_simp [h2I_ne]
  rw [heq]
  exact curvePeriodField.mul_mem (curvePeriodField.inv_mem h2I_mem) h2I_mul

/-- For every real `b ∈ [-1, 1]` algebraic over `ℚ`, `(Real.arcsin b : ℂ) ∈ curvePeriodField`. -/
theorem arcsin_mem_curvePeriodField_of_Icc {b : ℝ} (hb : b ∈ Set.Icc (-1 : ℝ) 1)
    (halg : IsAlgebraic ℚ b) :
    (Real.arcsin b : ℂ) ∈ curvePeriodField := by
  have hb_mem : (b : ℂ) ∈ (ℚ̄ : Set ℂ) := mem_qbar_of_isAlgebraic_real halg
  have hsq : ((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) ^ 2 ∈ (ℚ̄ : Set ℂ) := by
    have hnn : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    have hsr : (Real.sqrt (1 - b ^ 2)) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hnn
    have hcast : ((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) ^ 2 = (1 : ℂ) - (b : ℂ) ^ 2 := by
      exact_mod_cast hsr
    rw [hcast]
    exact ℚ̄.sub_mem ℚ̄.one_mem (ℚ̄.pow_mem hb_mem 2)
  have hexp : Complex.exp (Complex.I * (Real.arcsin b : ℂ)) ∈ (ℚ̄ : Set ℂ) := by
    rw [exp_I_mul_arcsin hb.1 hb.2]
    exact ℚ̄.add_mem (isAlgebraic_of_sq_mem_qbar hsq) (ℚ̄.mul_mem I_mem_qbar hb_mem)
  have hI_mul : Complex.I * (Real.arcsin b : ℂ) ∈ curvePeriodField :=
    curvePeriodField_mem_of_exp_mem hexp
  have hI_mem : Complex.I ∈ curvePeriodField :=
    IntermediateField.algebraMap_mem curvePeriodField ⟨Complex.I, I_mem_qbar⟩
  have heq : (Real.arcsin b : ℂ) = Complex.I⁻¹ * (Complex.I * (Real.arcsin b : ℂ)) := by
    field_simp [Complex.I_ne_zero]
  rw [heq]
  exact curvePeriodField.mul_mem (curvePeriodField.inv_mem hI_mem) hI_mul

/-- For every real `b ∈ (-1, 1)` algebraic over `ℚ`, `(Real.arcsin b : ℂ) ∈ curvePeriodField`. -/
theorem arcsin_mem_curvePeriodField {b : ℝ} (hb : b ∈ Set.Ioo (-1 : ℝ) 1)
    (halg : IsAlgebraic ℚ b) :
    (Real.arcsin b : ℂ) ∈ curvePeriodField :=
  arcsin_mem_curvePeriodField_of_Icc ⟨hb.1.le, hb.2.le⟩ halg

end Part1Membership

/-! ## Part 2: Transcendence from Schanuel ($n = 1$) & Diophantine Classification -/

section Part2SchanuelTranscendence

/-- Under `SchanuelConjecture` (at `n = 1`), `Real.log r` is transcendental over `ℚ` for every
algebraic `r > 0`, `r ≠ 1`. -/
theorem transcendental_log_of_isAlgebraic (hS : SchanuelConjecture)
    {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (halg : IsAlgebraic ℚ r) :
    Transcendental ℚ (Real.log r) := by
  let z : Fin 1 → ℂ := fun _ => (Real.log r : ℂ)
  have hz0 : z 0 ≠ 0 := by
    simp [z, Real.log_ne_zero_of_pos_of_ne_one hr_pos hr_ne]
  have hz : LinearIndependent ℚ z := linearIndependent_unique_iff.mpr hz0
  have hind := algebraicIndependent_of_schanuel hS z hz z (fun w hw => ?_)
  · exact transcendental_of_complex (transcendental_of_algIndep_finOne hind)
  · rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact isAlgebraic_of_mem (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
    · have hexp : (Complex.exp ∘ z) i = (r : ℂ) := by
        simp [z, ← Complex.ofReal_exp, Real.exp_log hr_pos]
      rw [hexp]
      exact (halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)).tower_top _

/-- Under `SchanuelConjecture` (at `n = 1`), `Real.log 2` is transcendental over `ℚ`. -/
theorem transcendental_log_two (hS : SchanuelConjecture) :
    Transcendental ℚ (Real.log 2) :=
  transcendental_log_of_isAlgebraic hS (by norm_num) (by norm_num)
    (by
      rw [← map_ofNat (algebraMap ℚ ℝ) 2]
      exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ))

/-- Under `SchanuelConjecture` (at `n = 1`), `Real.arctan a` is transcendental over `ℚ` for every
algebraic `a ≠ 0`. -/
theorem transcendental_arctan_of_isAlgebraic (hS : SchanuelConjecture)
    {a : ℝ} (ha_ne : a ≠ 0) (halg : IsAlgebraic ℚ a) :
    Transcendental ℚ (Real.arctan a) := by
  let y : Fin 1 → ℂ := fun _ => (Real.arctan a : ℂ)
  let z : Fin 1 → ℂ := fun _ => 2 * Complex.I * (Real.arctan a : ℂ)
  have harctan_ne : Real.arctan a ≠ 0 := by
    intro h0
    apply ha_ne
    have := congrArg Real.tan h0
    simpa [Real.tan_arctan] using this
  have hcast_ne : (Real.arctan a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr harctan_ne
  have hz0 : z 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hcast_ne
  have hz : LinearIndependent ℚ z := linearIndependent_unique_iff.mpr hz0
  have hind := algebraicIndependent_of_schanuel hS z hz y (fun w hw => ?_)
  · exact transcendental_of_complex (transcendental_of_algIndep_finOne hind)
  · rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hy_mem : y i ∈ IntermediateField.adjoin ℚ (Set.range y) :=
        IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
      have hI := isAlgebraic_I_mul_of_mem hy_mem
      have h2 := FormalConjecturesProofs.isAlgebraic_ratCast
        (IntermediateField.adjoin ℚ (Set.range y)) 2
      change IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) (2 * Complex.I * y i)
      rw [mul_assoc]
      exact h2.mul hI
    · have hexp : (Complex.exp ∘ z) i =
          (1 + Complex.I * (a : ℂ)) / (1 - Complex.I * (a : ℂ)) :=
        exp_two_mul_I_mul_arctan a
      rw [hexp]
      have hq : (1 + Complex.I * (a : ℂ)) / (1 - Complex.I * (a : ℂ)) ∈ (ℚ̄ : Set ℂ) :=
        ℚ̄.div_mem
          (ℚ̄.add_mem ℚ̄.one_mem (ℚ̄.mul_mem I_mem_qbar (mem_qbar_of_isAlgebraic_real halg)))
          (ℚ̄.sub_mem ℚ̄.one_mem (ℚ̄.mul_mem I_mem_qbar (mem_qbar_of_isAlgebraic_real halg)))
      rw [SetLike.mem_coe, mem_algebraicClosure_iff] at hq
      exact hq.tower_top _

/-- Under `SchanuelConjecture` (at `n = 1`), `Real.arcsin b` is transcendental over `ℚ` for every
algebraic `b ∈ (-1, 1) \ {0}`. -/
theorem transcendental_arcsin_of_isAlgebraic (hS : SchanuelConjecture)
    {b : ℝ} (hb : b ∈ Set.Ioo (-1 : ℝ) 1) (hb_ne : b ≠ 0) (halg : IsAlgebraic ℚ b) :
    Transcendental ℚ (Real.arcsin b) := by
  let y : Fin 1 → ℂ := fun _ => (Real.arcsin b : ℂ)
  let z : Fin 1 → ℂ := fun _ => Complex.I * (Real.arcsin b : ℂ)
  have harcsin_ne : Real.arcsin b ≠ 0 := by
    intro h0
    apply hb_ne
    have := congrArg Real.sin h0
    rw [Real.sin_arcsin hb.1.le hb.2.le, Real.sin_zero] at this
    exact this
  have hcast_ne : (Real.arcsin b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr harcsin_ne
  have hz0 : z 0 ≠ 0 := mul_ne_zero Complex.I_ne_zero hcast_ne
  have hz : LinearIndependent ℚ z := linearIndependent_unique_iff.mpr hz0
  have hind := algebraicIndependent_of_schanuel hS z hz y (fun w hw => ?_)
  · exact transcendental_of_complex (transcendental_of_algIndep_finOne hind)
  · rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact isAlgebraic_I_mul_of_mem (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
    · have hexp : (Complex.exp ∘ z) i = (Real.sqrt (1 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) :=
        exp_I_mul_arcsin hb.1.le hb.2.le
      rw [hexp]
      have hsq : ((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) ^ 2 ∈ (ℚ̄ : Set ℂ) := by
        have hnn : 0 ≤ 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
        have hsr : (Real.sqrt (1 - b ^ 2)) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hnn
        have hcast : ((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) ^ 2 = (1 : ℂ) - (b : ℂ) ^ 2 := by
          exact_mod_cast hsr
        rw [hcast]
        exact ℚ̄.sub_mem ℚ̄.one_mem (ℚ̄.pow_mem (mem_qbar_of_isAlgebraic_real halg) 2)
      have hq : (Real.sqrt (1 - b ^ 2) : ℂ) + Complex.I * (b : ℂ) ∈ (ℚ̄ : Set ℂ) :=
        ℚ̄.add_mem (isAlgebraic_of_sq_mem_qbar hsq)
          (ℚ̄.mul_mem I_mem_qbar (mem_qbar_of_isAlgebraic_real halg))
      rw [SetLike.mem_coe, mem_algebraicClosure_iff] at hq
      exact hq.tower_top _

end Part2SchanuelTranscendence

/-! ## Part 2B: Exact Irrationality Measure $\mu = 2$, Mahler Type 1, and Wirsing Bounds -/

section Part2Diophantine

private lemma two_isAlgebraic : IsAlgebraic ℚ (2 : ℝ) := by
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (2 : ℚ)

/-- Exact irrationality exponent $\mu(\log r) = 2$ for algebraic $r > 0$, $r \neq 1$,
conditional on `SchanuelConjecture` and `OAI.CurvePeriods.irrationality_exponent`. -/
theorem irrationality_exponent_log_of_isAlgebraic
    (hS : SchanuelConjecture) (hirr : OAI.CurvePeriods.irrationality_exponent)
    {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (halg : IsAlgebraic ℚ r) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      Real.log r ≠ m / n ∧ |Real.log r - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  curvePeriod_irrationality_exponent hirr
    (log_mem_curvePeriodField hr_pos halg)
    (transcendental_log_of_isAlgebraic hS hr_pos hr_ne halg)

/-- **Headline $\log 2$ theorem**: exact irrationality exponent $\mu(\log 2) = 2$. -/
theorem irrationality_exponent_log_two
    (hS : SchanuelConjecture) (hirr : OAI.CurvePeriods.irrationality_exponent) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      Real.log 2 ≠ m / n ∧ |Real.log 2 - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  irrationality_exponent_log_of_isAlgebraic hS hirr (by norm_num) (by norm_num) two_isAlgebraic

/-- Mahler $S$-number classification of type $1$ for $\log r$ ($r > 0$, $r \neq 1$ algebraic). -/
theorem mahler_classification_log_of_isAlgebraic
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation)
    {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (halg : IsAlgebraic ℚ r) :
    mahlerClass (Real.log r) = .S ∧
      mahlerType (Real.log r) = 1 ∧
      mahlerMu (Real.log r) = ⊤ ∧
      (∀ d ≥ 1, mahlerExpo (Real.log r) d = (d : EReal)) ∧
      ¬ Liouville (Real.log r) := by
  have hmem := log_mem_curvePeriodField hr_pos halg
  have htr := transcendental_log_of_isAlgebraic hS hr_pos hr_ne halg
  have hsh := curvePeriod_hasSharpPolyApprox hcp hmem htr
  exact ⟨mahlerClass_eq_S_of_sharpPolyApprox hsh,
    mahlerType_eq_one_of_sharpPolyApprox hsh,
    mahlerMu_eq_top_of_sharpPolyApprox hsh,
    fun _ hd => mahlerExpo_eq_of_sharpPolyApprox hsh hd,
    not_liouville_of_sharpPolyApprox hsh⟩

/-- **Headline $\log 2$ theorem**: $\log 2$ is a Mahler $S$-number of type $1$ with
$w_d(\log 2) = d$ for all $d \ge 1$ and $\neg \mathrm{Liouville}(\log 2)$. -/
theorem mahler_classification_log_two
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation) :
    mahlerClass (Real.log 2) = .S ∧
      mahlerType (Real.log 2) = 1 ∧
      mahlerMu (Real.log 2) = ⊤ ∧
      (∀ d ≥ 1, mahlerExpo (Real.log 2) d = (d : EReal)) ∧
      ¬ Liouville (Real.log 2) :=
  mahler_classification_log_of_isAlgebraic hS hcp (by norm_num) (by norm_num) two_isAlgebraic

/-- Degree-$d$ Wirsing algebraic approximation bound for $\log r$ ($r > 0$, $r \neq 1$ algebraic). -/
theorem wirsing_bound_log_of_isAlgebraic
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation)
    {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (halg : IsAlgebraic ℚ r)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ algebraicHeight α →
      (algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤ |Real.log r - α| :=
  curvePeriod_wirsing_bound hcp
    (log_mem_curvePeriodField hr_pos halg)
    (transcendental_log_of_isAlgebraic hS hr_pos hr_ne halg) d hd ε hε

/-- **Headline $\log 2$ theorem**: Wirsing degree-$d$ algebraic approximation bound for $\log 2$. -/
theorem wirsing_bound_log_two
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ algebraicHeight α →
      (algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤ |Real.log 2 - α| :=
  wirsing_bound_log_of_isAlgebraic hS hcp (by norm_num) (by norm_num) two_isAlgebraic d hd ε hε

/-- Simultaneous approximation bound for powers of $\log r$ ($r > 0$, $r \neq 1$ algebraic). -/
theorem simultaneous_approximation_log_of_isAlgebraic
    (hS : SchanuelConjecture) (hsim : OAI.CurvePeriods.simultaneous_approximation)
    {r : ℝ} (hr_pos : 0 < r) (hr_ne : r ≠ 1) (halg : IsAlgebraic ℚ r)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * Real.log r ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * Real.log r ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) :=
  curvePeriod_simultaneous_approximation hsim
    (log_mem_curvePeriodField hr_pos halg)
    (transcendental_log_of_isAlgebraic hS hr_pos hr_ne halg) d hd ε hε

/-- **Headline $\log 2$ theorem**: simultaneous approximation bound for powers of $\log 2$. -/
theorem simultaneous_approximation_log_two
    (hS : SchanuelConjecture) (hsim : OAI.CurvePeriods.simultaneous_approximation)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤ ‖fun i : Fin d => (q : ℝ) * Real.log 2 ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * Real.log 2 ^ (i.val + 1) - p i‖ ≤ H ^ (-(1 / (d : ℝ)) + ε) :=
  simultaneous_approximation_log_of_isAlgebraic hS hsim (by norm_num) (by norm_num) two_isAlgebraic
    d hd ε hε

/-- Exact irrationality exponent $\mu(\arctan a) = 2$ for algebraic $a \neq 0$. -/
theorem irrationality_exponent_arctan_of_isAlgebraic
    (hS : SchanuelConjecture) (hirr : OAI.CurvePeriods.irrationality_exponent)
    {a : ℝ} (ha_ne : a ≠ 0) (halg : IsAlgebraic ℚ a) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      Real.arctan a ≠ m / n ∧ |Real.arctan a - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  curvePeriod_irrationality_exponent hirr
    (arctan_mem_curvePeriodField halg)
    (transcendental_arctan_of_isAlgebraic hS ha_ne halg)

/-- Mahler $S$-number classification of type $1$ for $\arctan a$ ($a \neq 0$ algebraic). -/
theorem mahler_classification_arctan_of_isAlgebraic
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation)
    {a : ℝ} (ha_ne : a ≠ 0) (halg : IsAlgebraic ℚ a) :
    mahlerClass (Real.arctan a) = .S ∧
      mahlerType (Real.arctan a) = 1 ∧
      mahlerMu (Real.arctan a) = ⊤ ∧
      (∀ d ≥ 1, mahlerExpo (Real.arctan a) d = (d : EReal)) ∧
      ¬ Liouville (Real.arctan a) := by
  have hmem := arctan_mem_curvePeriodField halg
  have htr := transcendental_arctan_of_isAlgebraic hS ha_ne halg
  have hsh := curvePeriod_hasSharpPolyApprox hcp hmem htr
  exact ⟨mahlerClass_eq_S_of_sharpPolyApprox hsh,
    mahlerType_eq_one_of_sharpPolyApprox hsh,
    mahlerMu_eq_top_of_sharpPolyApprox hsh,
    fun _ hd => mahlerExpo_eq_of_sharpPolyApprox hsh hd,
    not_liouville_of_sharpPolyApprox hsh⟩

/-- Degree-$d$ Wirsing algebraic approximation bound for $\arctan a$ ($a \neq 0$ algebraic). -/
theorem wirsing_bound_arctan_of_isAlgebraic
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation)
    {a : ℝ} (ha_ne : a ≠ 0) (halg : IsAlgebraic ℚ a)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ algebraicHeight α →
      (algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤ |Real.arctan a - α| :=
  curvePeriod_wirsing_bound hcp
    (arctan_mem_curvePeriodField halg)
    (transcendental_arctan_of_isAlgebraic hS ha_ne halg) d hd ε hε

/-- Simultaneous approximation bound for powers of $\arctan a$ ($a \neq 0$ algebraic). -/
theorem simultaneous_approximation_arctan_of_isAlgebraic
    (hS : SchanuelConjecture) (hsim : OAI.CurvePeriods.simultaneous_approximation)
    {a : ℝ} (ha_ne : a ≠ 0) (halg : IsAlgebraic ℚ a)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤
          ‖fun i : Fin d => (q : ℝ) * Real.arctan a ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * Real.arctan a ^ (i.val + 1) - p i‖ ≤
          H ^ (-(1 / (d : ℝ)) + ε) :=
  curvePeriod_simultaneous_approximation hsim
    (arctan_mem_curvePeriodField halg)
    (transcendental_arctan_of_isAlgebraic hS ha_ne halg) d hd ε hε

/-- Exact irrationality exponent $\mu(\arcsin b) = 2$ for algebraic $b \in (-1, 1) \setminus \{0\}$. -/
theorem irrationality_exponent_arcsin_of_isAlgebraic
    (hS : SchanuelConjecture) (hirr : OAI.CurvePeriods.irrationality_exponent)
    {b : ℝ} (hb : b ∈ Set.Ioo (-1 : ℝ) 1) (hb_ne : b ≠ 0) (halg : IsAlgebraic ℚ b) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      Real.arcsin b ≠ m / n ∧ |Real.arcsin b - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  curvePeriod_irrationality_exponent hirr
    (arcsin_mem_curvePeriodField hb halg)
    (transcendental_arcsin_of_isAlgebraic hS hb hb_ne halg)

/-- Mahler $S$-number classification of type $1$ for $\arcsin b$
($b \in (-1, 1) \setminus \{0\}$ algebraic). -/
theorem mahler_classification_arcsin_of_isAlgebraic
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation)
    {b : ℝ} (hb : b ∈ Set.Ioo (-1 : ℝ) 1) (hb_ne : b ≠ 0) (halg : IsAlgebraic ℚ b) :
    mahlerClass (Real.arcsin b) = .S ∧
      mahlerType (Real.arcsin b) = 1 ∧
      mahlerMu (Real.arcsin b) = ⊤ ∧
      (∀ d ≥ 1, mahlerExpo (Real.arcsin b) d = (d : EReal)) ∧
      ¬ Liouville (Real.arcsin b) := by
  have hmem := arcsin_mem_curvePeriodField hb halg
  have htr := transcendental_arcsin_of_isAlgebraic hS hb hb_ne halg
  have hsh := curvePeriod_hasSharpPolyApprox hcp hmem htr
  exact ⟨mahlerClass_eq_S_of_sharpPolyApprox hsh,
    mahlerType_eq_one_of_sharpPolyApprox hsh,
    mahlerMu_eq_top_of_sharpPolyApprox hsh,
    fun _ hd => mahlerExpo_eq_of_sharpPolyApprox hsh hd,
    not_liouville_of_sharpPolyApprox hsh⟩

/-- Degree-$d$ Wirsing algebraic approximation bound for $\arcsin b$
($b \in (-1, 1) \setminus \{0\}$ algebraic). -/
theorem wirsing_bound_arcsin_of_isAlgebraic
    (hS : SchanuelConjecture) (hcp : OAI.CurvePeriods.polynomial_approximation)
    {b : ℝ} (hb : b ∈ Set.Ioo (-1 : ℝ) 1) (hb_ne : b ≠ 0) (halg : IsAlgebraic ℚ b)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ algebraicHeight α →
      (algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤ |Real.arcsin b - α| :=
  curvePeriod_wirsing_bound hcp
    (arcsin_mem_curvePeriodField hb halg)
    (transcendental_arcsin_of_isAlgebraic hS hb hb_ne halg) d hd ε hε

/-- Simultaneous approximation bound for powers of $\arcsin b$
($b \in (-1, 1) \setminus \{0\}$ algebraic). -/
theorem simultaneous_approximation_arcsin_of_isAlgebraic
    (hS : SchanuelConjecture) (hsim : OAI.CurvePeriods.simultaneous_approximation)
    {b : ℝ} (hb : b ∈ Set.Ioo (-1 : ℝ) 1) (hb_ne : b ≠ 0) (halg : IsAlgebraic ℚ b)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤
          ‖fun i : Fin d => (q : ℝ) * Real.arcsin b ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * Real.arcsin b ^ (i.val + 1) - p i‖ ≤
          H ^ (-(1 / (d : ℝ)) + ε) :=
  curvePeriod_simultaneous_approximation hsim
    (arcsin_mem_curvePeriodField hb halg)
    (transcendental_arcsin_of_isAlgebraic hS hb hb_ne halg) d hd ε hε

end Part2Diophantine

/-! ## Part 3: Explicit Denominator-Free Curve-Period Membership of $\varpi$ and $E(k)$ -/

section Part3LemniscateAndEllipticE

open KaehlerDifferential

/-- Gauss's lemniscate constant $\varpi = 2 \int_0^1 \frac{dx}{\sqrt{1 - x^4}}$. -/
def lemniscateConstant : ℝ :=
  2 * ∫ x in (0 : ℝ)..1, (Real.sqrt (1 - x ^ 4))⁻¹

/-- Complete elliptic integral of the second kind (quarter-perimeter of an ellipse of
eccentricity $k$): $E(k) = \int_0^1 \sqrt{\frac{1 - k^2 x^2}{1 - x^2}}\,dx$. -/
def completeEllipticE (k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.sqrt ((1 - k ^ 2 * x ^ 2) / (1 - x ^ 2))

private lemma curvePeriod_mem_of_planeCurve
    (f c0 c1 c2 : MvPolynomial (Fin 2) ℚ̄)
    (hbez : c0 * f + c1 * MvPolynomial.pderiv 0 f + c2 * MvPolynomial.pderiv 1 f = 1)
    (x y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hvan : ∀ s : ℝ, MvPolynomial.aeval
      (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) f = 0)
    (hx0 : (x 0 : ℂ) ∈ (ℚ̄ : Set ℂ)) (hy0 : (y 0 : ℂ) ∈ (ℚ̄ : Set ℂ))
    (hx1 : (x 1 : ℂ) ∈ (ℚ̄ : Set ℂ)) (hy1 : (y 1 : ℂ) ∈ (ℚ̄ : Set ℂ))
    (ω : List (MvPolynomial (Fin 2) ℚ̄ × MvPolynomial (Fin 2) ℚ̄))
    (z : ℂ)
    (hz : z = ∫ s in (0 : ℝ)..1,
      (ω.map fun p =>
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) p.1 *
        deriv (fun u => MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (x u : ℂ) else (y u : ℂ)) p.2) s).sum) :
    z ∈ curvePeriodField := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ̄) := Ideal.span {f}
  let A := MvPolynomial (Fin 2) ℚ̄ ⧸ I
  obtain ⟨hSmooth, hRank⟩ := smooth_and_rankAtStalk_one_of_quotient f c0 c1 c2 hbez
  let ev : ℝ → MvPolynomial (Fin 2) ℚ̄ →ₐ[ℚ̄] ℂ := fun s =>
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ))
  have hker_le : ∀ s : ℝ, I ≤ RingHom.ker (ev s).toRingHom := by
    intro s
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact hvan s
  let c : ℝ → A →ₐ[ℚ̄] ℂ := fun s => Ideal.Quotient.liftₐ I (ev s) (hker_le s)
  have hc_mk : ∀ (s : ℝ) (P : MvPolynomial (Fin 2) ℚ̄),
      c s (Ideal.Quotient.mk I P) = ev s P := by
    intro s P
    rfl
  have hx_c : ContDiff ℝ 1 (fun s : ℝ => (x s : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp hx
  have hy_c : ContDiff ℝ 1 (fun s : ℝ => (y s : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp hy
  have hc_contDiff : ∀ g : A, ContDiff ℝ 1 (fun s => c s g) := by
    intro g
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
    have heq : (fun s => c s (Ideal.Quotient.mk I P)) = fun s => ev s P :=
      funext fun s => hc_mk s P
    rw [heq]
    have hpoly : ∀ Q : MvPolynomial (Fin 2) ℚ̄, ContDiff ℝ 1 (fun s => ev s Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a =>
        simp only [ev, MvPolynomial.aeval_C]
        exact contDiff_const
      | add p q hp hq =>
        simp only [map_add]
        exact hp.add hq
      | mul_X p i hp =>
        simp only [map_mul, ev, MvPolynomial.aeval_X]
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]
          exact hp.mul hx_c
        · simp only [hi, ↓reduceIte]
          exact hp.mul hy_c
    exact hpoly P
  have hmem_at : ∀ {s : ℝ}, (x s : ℂ) ∈ (ℚ̄ : Set ℂ) → (y s : ℂ) ∈ (ℚ̄ : Set ℂ) →
      ∀ g : A, c s g ∈ (ℚ̄ : Set ℂ) := by
    intro s hxs hys g
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [hc_mk s P]
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [ev, MvPolynomial.aeval_C]
      exact a.2
    | add p q hp hq =>
      simp only [map_add]
      exact ℚ̄.add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul, ev, MvPolynomial.aeval_X]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact ℚ̄.mul_mem hp hxs
      · simp only [hi, ↓reduceIte]
        exact ℚ̄.mul_mem hp hys
  let ωA : List (A × A) := ω.map fun p => (Ideal.Quotient.mk I p.1, Ideal.Quotient.mk I p.2)
  have hint : iteratedIntegral (fun s => c s) [ωA] 1 = z := by
    have hmap_eq : ∀ s : ℝ,
        (ωA.map fun p => c s p.1 * deriv (fun u => c u p.2) s).sum =
        (ω.map fun p =>
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) p.1 *
          deriv (fun u => MvPolynomial.aeval
            (fun i : Fin 2 => if i = 0 then (x u : ℂ) else (y u : ℂ)) p.2) s).sum := by
      intro s
      simp only [ωA, List.map_map, Function.comp_def, hc_mk]
      rfl
    simp only [iteratedIntegral, mul_one]
    simp_rw [hmap_eq]
    exact hz.symm
  refine IntermediateField.subset_adjoin ℚ̄ _ ?_
  refine ⟨A, inferInstance, inferInstance, hSmooth, c, hRank,
    fun g => (hc_contDiff g).continuous.continuousOn,
    ⟨1, fun i => if i = 0 then 0 else 1, rfl, rfl, fun i hi => ?_⟩,
    hmem_at hx0 hy0, hmem_at hx1 hy1, [ωA], hint.symm⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  subst hi0
  refine ⟨by norm_num, fun g => (hc_contDiff g).contDiffOn⟩

private lemma deriv_ofReal_comp {φ : ℝ → ℝ} {φ' s : ℝ} (h : HasDerivAt φ φ' s) :
    deriv (fun u : ℝ => (φ u : ℂ)) s = (φ' : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h).deriv

private lemma hasDerivAt_sin_pi_div_two_mul (s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin ((Real.pi / 2) * u))
      ((Real.pi / 2) * Real.cos ((Real.pi / 2) * s)) s := by
  have hlin : HasDerivAt (fun u : ℝ => (Real.pi / 2) * u) (Real.pi / 2) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.pi / 2)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin ((Real.pi / 2) * s)).comp s hlin

/-- **Unconditional explicit curve-period membership of Gauss's lemniscate constant $\varpi$**:
realized on the smooth affine curve $Y^2 + X^4 - 1 = 0$ over $\overline{\mathbb{Q}}$ with
the denominator-free algebraic 1-form $y\,dx - \frac{1}{2} x\,dy$. -/
theorem lemniscateConstant_mem_curvePeriodField :
    (lemniscateConstant : ℂ) ∈ curvePeriodField := by
  let X : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.X 1
  let f : MvPolynomial (Fin 2) ℚ̄ := Y ^ 2 + X ^ 4 - 1
  let c0 : MvPolynomial (Fin 2) ℚ̄ := -1
  let c1 : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.C (1 / 4 : ℚ̄) * X
  let c2 : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.C (1 / 2 : ℚ̄) * Y
  have hp0 : MvPolynomial.pderiv 0 f = 4 * X ^ 3 := by
    simp only [f, X, Y, map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    norm_num
  have hp1 : MvPolynomial.pderiv 1 f = 2 * Y := by
    simp only [f, X, Y, map_sub, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    norm_num
  have hbez : c0 * f + c1 * MvPolynomial.pderiv 0 f + c2 * MvPolynomial.pderiv 1 f = 1 := by
    rw [hp0, hp1]
    have h4 : (MvPolynomial.C (1 / 4 : ℚ̄) : MvPolynomial (Fin 2) ℚ̄) * 4 = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ̄ →+* MvPolynomial (Fin 2) ℚ̄) 4, ← map_mul]
      norm_num
    have h2 : (MvPolynomial.C (1 / 2 : ℚ̄) : MvPolynomial (Fin 2) ℚ̄) * 2 = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ̄ →+* MvPolynomial (Fin 2) ℚ̄) 2, ← map_mul]
      norm_num
    dsimp only [c0, c1, c2, f]
    linear_combination (X ^ 4) * h4 + (Y ^ 2) * h2
  let x : ℝ → ℝ := fun s => Real.sin ((Real.pi / 2) * s)
  let y : ℝ → ℝ := fun s =>
    Real.cos ((Real.pi / 2) * s) * Real.sqrt (1 + (Real.sin ((Real.pi / 2) * s)) ^ 2)
  have hlin_cd : ContDiff ℝ 1 (fun s : ℝ => (Real.pi / 2) * s) :=
    contDiff_const.mul contDiff_id
  have hx_cd : ContDiff ℝ 1 x := Real.contDiff_sin.comp hlin_cd
  have hrad_cd : ContDiff ℝ 1 (fun s : ℝ => 1 + (Real.sin ((Real.pi / 2) * s)) ^ 2) :=
    contDiff_const.add ((Real.contDiff_sin.comp hlin_cd).pow 2)
  have hrad_ne : ∀ s : ℝ, 1 + (Real.sin ((Real.pi / 2) * s)) ^ 2 ≠ 0 := fun s => by positivity
  have hy_cd : ContDiff ℝ 1 y :=
    (Real.contDiff_cos.comp hlin_cd).mul (hrad_cd.sqrt hrad_ne)
  have hxy_id : ∀ s : ℝ, y s ^ 2 + x s ^ 4 = 1 := by
    intro s
    have hnn : 0 ≤ 1 + (Real.sin ((Real.pi / 2) * s)) ^ 2 := by positivity
    have hsq : Real.sqrt (1 + (Real.sin ((Real.pi / 2) * s)) ^ 2) ^ 2 =
        1 + (Real.sin ((Real.pi / 2) * s)) ^ 2 := Real.sq_sqrt hnn
    have htrig : (Real.cos ((Real.pi / 2) * s)) ^ 2 =
        1 - (Real.sin ((Real.pi / 2) * s)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * s)]
    dsimp only [x, y]
    rw [mul_pow, hsq, htrig]
    ring
  have hvan : ∀ s : ℝ, MvPolynomial.aeval
      (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) f = 0 := by
    intro s
    simp only [f, X, Y, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
    norm_num
    have hC : ((y s : ℂ) ^ 2 + (x s : ℂ) ^ 4 - 1) = ((y s ^ 2 + x s ^ 4 - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hC, hxy_id s, sub_self, Complex.ofReal_zero]
  let ω : List (MvPolynomial (Fin 2) ℚ̄ × MvPolynomial (Fin 2) ℚ̄) :=
    [(Y, X), (MvPolynomial.C (-1 / 2 : ℚ̄) * X, Y)]
  have hint_half : ((lemniscateConstant / 2 : ℝ) : ℂ) = ∫ s in (0 : ℝ)..1,
      (ω.map fun p =>
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) p.1 *
        deriv (fun u => MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (x u : ℂ) else (y u : ℂ)) p.2) s).sum := by
    have hmap_val : ∀ s : ℝ,
        (ω.map fun p =>
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) p.1 *
          deriv (fun u => MvPolynomial.aeval
            (fun i : Fin 2 => if i = 0 then (x u : ℂ) else (y u : ℂ)) p.2) s).sum =
        ((y s * deriv x s - (1 / 2 : ℝ) * x s * deriv y s : ℝ) : ℂ) := by
      intro s
      have hdx : deriv (fun u : ℝ => (x u : ℂ)) s = ((deriv x s : ℝ) : ℂ) :=
        deriv_ofReal_comp (hx_cd.differentiable (by norm_num) s).hasDerivAt
      have hdy : deriv (fun u : ℝ => (y u : ℂ)) s = ((deriv y s : ℝ) : ℂ) :=
        deriv_ofReal_comp (hy_cd.differentiable (by norm_num) s).hasDerivAt
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ω, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, X, Y, ↓reduceIte, h01]
      have hC : algebraMap (↥ℚ̄) ℂ (-1 / 2 : ℚ̄) = (-1 / 2 : ℂ) := by
        rw [map_div₀, map_neg, map_one, map_ofNat]
      rw [hC, hdx, hdy]
      push_cast
      ring
    simp_rw [hmap_val, intervalIntegral.integral_ofReal]
    congr 1
    have hdiff_id : ∀ s : ℝ, y s * deriv y s = -2 * x s ^ 3 * deriv x s := by
      intro s
      have hdx := (hx_cd.differentiable (by norm_num) s).hasDerivAt
      have hdy := (hy_cd.differentiable (by norm_num) s).hasDerivAt
      have hL : HasDerivAt (fun u => y u ^ 2) (2 * y s * deriv y s) s := by
        convert hdy.pow 2 using 1; ring
      have hR : HasDerivAt (fun u => x u ^ 4) (4 * x s ^ 3 * deriv x s) s := by
        convert hdx.pow 4 using 1
      have hsum : HasDerivAt (fun u => y u ^ 2 + x u ^ 4)
          (2 * y s * deriv y s + 4 * x s ^ 3 * deriv x s) s :=
        hL.add hR
      have hconst : (fun u => y u ^ 2 + x u ^ 4) = fun _ => (1 : ℝ) := funext hxy_id
      have hzero : 2 * y s * deriv y s + 4 * x s ^ 3 * deriv x s = 0 := by
        rw [← hsum.deriv, hconst, deriv_const]
      linarith
    have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        y s * deriv x s - (1 / 2 : ℝ) * x s * deriv y s =
        (Real.sqrt (1 - x s ^ 4))⁻¹ * ((Real.pi / 2) * Real.cos ((Real.pi / 2) * s)) := by
      intro s hs
      have hθ_pos : 0 < (Real.pi / 2) * s := mul_pos (div_pos Real.pi_pos two_pos) hs.1
      have hθ_lt : (Real.pi / 2) * s < Real.pi / 2 := by
        nlinarith [Real.pi_pos, hs.2]
      have hcos_pos : 0 < Real.cos ((Real.pi / 2) * s) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
      have hsqrt_pos : 0 < Real.sqrt (1 + (Real.sin ((Real.pi / 2) * s)) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hy_pos : 0 < y s := mul_pos hcos_pos hsqrt_pos
      have hy_eq : y s = Real.sqrt (1 - x s ^ 4) := by
        have h1x : 1 - x s ^ 4 = y s ^ 2 := by linarith [hxy_id s]
        rw [h1x, Real.sqrt_sq hy_pos.le]
      have hdx_eq : deriv x s = (Real.pi / 2) * Real.cos ((Real.pi / 2) * s) :=
        (hasDerivAt_sin_pi_div_two_mul s).deriv
      have hmul : y s * (y s * deriv x s - (1 / 2 : ℝ) * x s * deriv y s) = deriv x s := by
        calc y s * (y s * deriv x s - (1 / 2 : ℝ) * x s * deriv y s)
            = y s ^ 2 * deriv x s - (1 / 2 : ℝ) * x s * (y s * deriv y s) := by ring
          _ = (1 - x s ^ 4) * deriv x s - (1 / 2 : ℝ) * x s * (-2 * x s ^ 3 * deriv x s) := by
              rw [show y s ^ 2 = 1 - x s ^ 4 by linarith [hxy_id s], hdiff_id s]
          _ = deriv x s := by ring
      rw [← hy_eq]
      exact (eq_inv_mul_iff_mul_eq₀ hy_pos.ne').mpr (by simpa [hdx_eq] using hmul)
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        y s * deriv x s - (1 / 2 : ℝ) * x s * deriv y s =
        (Real.sqrt (1 - x s ^ 4))⁻¹ * ((Real.pi / 2) * Real.cos ((Real.pi / 2) * s)) := by
      have hnull : volume ({1} : Set ℝ) = 0 := measure_singleton 1
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_ne hs_mem
      rw [Set.uIoc_of_le zero_le_one] at hs_mem
      have hs1 : s < 1 := lt_of_le_of_ne hs_mem.2 (by simpa using hs_ne)
      exact hpoint s ⟨hs_mem.1, hs1⟩
    have hcongr := intervalIntegral.integral_congr_ae hae
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := x) (f' := fun s => (Real.pi / 2) * Real.cos ((Real.pi / 2) * s))
      (g := fun u => (Real.sqrt (1 - u ^ 4))⁻¹)
      (a := 0) (b := 1)
      hx_cd.continuous.continuousOn
      (fun s _ => hasDerivAt_sin_pi_div_two_mul s)
      (fun s hs => by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
        have hθ_pos : 0 < (Real.pi / 2) * s := mul_pos (div_pos Real.pi_pos two_pos) hs.1
        have hθ_lt : (Real.pi / 2) * s < Real.pi / 2 := by nlinarith [Real.pi_pos, hs.2]
        have hcos_nn : 0 ≤ Real.cos ((Real.pi / 2) * s) :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).le
        exact mul_nonneg (by positivity) hcos_nn)
    have hx0_val : x 0 = 0 := by simp [x]
    have hx1_val : x 1 = 1 := by simp [x]
    rw [hx0_val, hx1_val] at hsub
    dsimp only [Function.comp_def] at hsub
    have hlem : lemniscateConstant / 2 = ∫ u in (0 : ℝ)..1, (Real.sqrt (1 - u ^ 4))⁻¹ := by
      simp [lemniscateConstant]
    rw [hlem, ← hsub, ← hcongr]
  have hmem_half : ((lemniscateConstant / 2 : ℝ) : ℂ) ∈ curvePeriodField := by
    refine curvePeriod_mem_of_planeCurve f c0 c1 c2 hbez x y hx_cd hy_cd hvan
      (by simp [x])
      (by simp [y])
      (by simp [x])
      (by simp [y])
      ω ((lemniscateConstant / 2 : ℝ) : ℂ) hint_half
  have h2_mem : (2 : ℂ) ∈ curvePeriodField :=
    IntermediateField.algebraMap_mem curvePeriodField ⟨2, ℚ̄.natCast_mem 2⟩
  have heq : (lemniscateConstant : ℂ) = 2 * ((lemniscateConstant / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq]
  exact curvePeriodField.mul_mem h2_mem hmem_half

/-- **Unconditional explicit curve-period membership of the complete elliptic integral of the
second kind $E(k)$** for every algebraic eccentricity $k \in (0, 1)$: realized on the smooth
affine curve $Y^2 - (1 - X^2)(1 - k^2 X^2) = 0$ over $\overline{\mathbb{Q}}$ via an explicit
polynomial Bézout identity $A(X) P(X) + B(X) P'(X) = 1$ and the denominator-free 1-form
$(1 - k^2 x^2) A(x) y\,dx + 2(1 - k^2 x^2) B(x)\,dy$. -/
theorem completeEllipticE_mem_curvePeriodField {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1)
    (halg : IsAlgebraic ℚ k) :
    (completeEllipticE k : ℂ) ∈ curvePeriodField := by
  have hkC_mem : (k : ℂ) ∈ (ℚ̄ : Set ℂ) := mem_qbar_of_isAlgebraic_real halg
  let kC : ℚ̄ := ⟨(k : ℂ), hkC_mem⟩
  have hk_sq_lt : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hk_sub_ne : (1 - k ^ 2 : ℝ) ≠ 0 := by linarith
  have hkC_sub_ne : (1 - kC ^ 2 : ℚ̄) ≠ 0 := by
    intro h0
    apply hk_sub_ne
    have hval := congrArg (fun z : ℚ̄ => (z : ℂ)) h0
    have hcast : ((1 - k ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast at hval ⊢
      exact hval
    exact Complex.ofReal_eq_zero.mp hcast
  let Δ : ℚ̄ := -2 * (1 - kC ^ 2) ^ 2
  have hΔ_ne : Δ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero 2 hkC_sub_ne)
  let X : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.X 1
  let P : MvPolynomial (Fin 2) ℚ̄ := (1 - X ^ 2) * (1 - MvPolynomial.C (kC ^ 2) * X ^ 2)
  let P' : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.pderiv 0 P
  let f : MvPolynomial (Fin 2) ℚ̄ := Y ^ 2 - P
  have hP'_eq : P' = -2 * MvPolynomial.C (1 + kC ^ 2) * X + 4 * MvPolynomial.C (kC ^ 2) * X ^ 3 := by
    simp only [P', P, X, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, Derivation.map_one_eq_zero, Pi.single_apply]
    simp only [map_add, map_pow]
    norm_num
    ring
  have hp0 : MvPolynomial.pderiv 0 f = -P' := by
    have hY0 : MvPolynomial.pderiv 0 Y = 0 := by
      simp [Y, MvPolynomial.pderiv_X]
    simp only [f, P', map_sub, MvPolynomial.pderiv_pow, hY0, mul_zero, zero_sub]
  have hp1 : MvPolynomial.pderiv 1 f = 2 * Y := by
    have hX1 : MvPolynomial.pderiv 1 X = 0 := by
      simp [X, MvPolynomial.pderiv_X]
    have hP1 : MvPolynomial.pderiv 1 P = 0 := by
      simp [P, hX1]
    simp only [f, Y, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, hP1, sub_zero]
    norm_num
  let A₁ : MvPolynomial (Fin 2) ℚ̄ :=
    MvPolynomial.C (4 * kC ^ 2 * (1 + kC ^ 2)) * X ^ 2 - MvPolynomial.C (2 * (1 - kC ^ 2) ^ 2)
  let B₁ : MvPolynomial (Fin 2) ℚ̄ :=
    (MvPolynomial.C (1 + kC ^ 4) - MvPolynomial.C (kC ^ 2 * (1 + kC ^ 2)) * X ^ 2) * X
  have hpoly_id : A₁ * P + B₁ * P' = MvPolynomial.C Δ := by
    rw [hP'_eq]
    dsimp only [A₁, B₁, P, Δ]
    simp only [map_neg, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
    ring
  let A₀ : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.C Δ⁻¹ * A₁
  let B₀ : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.C Δ⁻¹ * B₁
  have hbezP : A₀ * P + B₀ * P' = 1 := by
    have hΔ1 : MvPolynomial.C Δ⁻¹ * MvPolynomial.C Δ = (1 : MvPolynomial (Fin 2) ℚ̄) := by
      rw [← map_mul, inv_mul_cancel₀ hΔ_ne, map_one]
    calc A₀ * P + B₀ * P'
        = MvPolynomial.C Δ⁻¹ * (A₁ * P + B₁ * P') := by ring
      _ = MvPolynomial.C Δ⁻¹ * MvPolynomial.C Δ := by rw [hpoly_id]
      _ = 1 := hΔ1
  let c0 : MvPolynomial (Fin 2) ℚ̄ := -A₀
  let c1 : MvPolynomial (Fin 2) ℚ̄ := -B₀
  let c2 : MvPolynomial (Fin 2) ℚ̄ := MvPolynomial.C (1 / 2 : ℚ̄) * A₀ * Y
  have hbez : c0 * f + c1 * MvPolynomial.pderiv 0 f + c2 * MvPolynomial.pderiv 1 f = 1 := by
    rw [hp0, hp1]
    have h2 : (MvPolynomial.C (1 / 2 : ℚ̄) : MvPolynomial (Fin 2) ℚ̄) * 2 = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ̄ →+* MvPolynomial (Fin 2) ℚ̄) 2, ← map_mul]
      norm_num
    calc c0 * f + c1 * -P' + c2 * (2 * Y)
        = -A₀ * (Y ^ 2 - P) + (-B₀) * (-P') +
            (MvPolynomial.C (1 / 2 : ℚ̄) * 2) * (A₀ * Y ^ 2) := by
          dsimp only [c0, c1, c2, f]; ring
      _ = -A₀ * (Y ^ 2 - P) + (-B₀) * (-P') + 1 * (A₀ * Y ^ 2) := by rw [h2]
      _ = A₀ * P + B₀ * P' := by ring
      _ = 1 := hbezP
  let x : ℝ → ℝ := fun s => Real.sin ((Real.pi / 2) * s)
  let y : ℝ → ℝ := fun s =>
    Real.cos ((Real.pi / 2) * s) * Real.sqrt (1 - k ^ 2 * (Real.sin ((Real.pi / 2) * s)) ^ 2)
  have hlin_cd : ContDiff ℝ 1 (fun s : ℝ => (Real.pi / 2) * s) :=
    contDiff_const.mul contDiff_id
  have hx_cd : ContDiff ℝ 1 x := Real.contDiff_sin.comp hlin_cd
  have hrad_cd : ContDiff ℝ 1 (fun s : ℝ => 1 - k ^ 2 * (Real.sin ((Real.pi / 2) * s)) ^ 2) :=
    contDiff_const.sub (contDiff_const.mul ((Real.contDiff_sin.comp hlin_cd).pow 2))
  have hrad_pos : ∀ s : ℝ, 0 < 1 - k ^ 2 * (Real.sin ((Real.pi / 2) * s)) ^ 2 := by
    intro s
    have hsin2 : (Real.sin ((Real.pi / 2) * s)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    nlinarith [hk_sq_lt, hsin2, hk2]
  have hrad_ne : ∀ s : ℝ, 1 - k ^ 2 * (Real.sin ((Real.pi / 2) * s)) ^ 2 ≠ 0 :=
    fun s => (hrad_pos s).ne'
  have hy_cd : ContDiff ℝ 1 y :=
    (Real.contDiff_cos.comp hlin_cd).mul (hrad_cd.sqrt hrad_ne)
  let dR : ℝ := -2 * (1 - k ^ 2) ^ 2
  have hdR_ne : dR ≠ 0 := by
    dsimp only [dR]
    exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero 2 hk_sub_ne)
  let PR : ℝ → ℝ := fun u => (1 - u ^ 2) * (1 - k ^ 2 * u ^ 2)
  let P'R : ℝ → ℝ := fun u => -2 * (1 + k ^ 2) * u + 4 * k ^ 2 * u ^ 3
  let AR : ℝ → ℝ := fun u => dR⁻¹ * (4 * k ^ 2 * (1 + k ^ 2) * u ^ 2 - 2 * (1 - k ^ 2) ^ 2)
  let BR : ℝ → ℝ := fun u => dR⁻¹ * ((1 + k ^ 4 - k ^ 2 * (1 + k ^ 2) * u ^ 2) * u)
  have hbezR : ∀ u : ℝ, AR u * PR u + BR u * P'R u = 1 := by
    intro u
    dsimp only [AR, BR, PR, P'R]
    have hdiv : dR⁻¹ * dR = 1 := inv_mul_cancel₀ hdR_ne
    have hring : (4 * k ^ 2 * (1 + k ^ 2) * u ^ 2 - 2 * (1 - k ^ 2) ^ 2) *
          ((1 - u ^ 2) * (1 - k ^ 2 * u ^ 2)) +
        ((1 + k ^ 4 - k ^ 2 * (1 + k ^ 2) * u ^ 2) * u) *
          (-2 * (1 + k ^ 2) * u + 4 * k ^ 2 * u ^ 3) = dR := by
      dsimp only [dR]; ring
    calc dR⁻¹ * (4 * k ^ 2 * (1 + k ^ 2) * u ^ 2 - 2 * (1 - k ^ 2) ^ 2) *
          ((1 - u ^ 2) * (1 - k ^ 2 * u ^ 2)) +
        dR⁻¹ * ((1 + k ^ 4 - k ^ 2 * (1 + k ^ 2) * u ^ 2) * u) *
          (-2 * (1 + k ^ 2) * u + 4 * k ^ 2 * u ^ 3)
        = dR⁻¹ * ((4 * k ^ 2 * (1 + k ^ 2) * u ^ 2 - 2 * (1 - k ^ 2) ^ 2) *
            ((1 - u ^ 2) * (1 - k ^ 2 * u ^ 2)) +
          ((1 + k ^ 4 - k ^ 2 * (1 + k ^ 2) * u ^ 2) * u) *
            (-2 * (1 + k ^ 2) * u + 4 * k ^ 2 * u ^ 3)) := by ring
      _ = dR⁻¹ * dR := by rw [hring]
      _ = 1 := hdiv
  have hxy_id : ∀ s : ℝ, y s ^ 2 = PR (x s) := by
    intro s
    have hsq : Real.sqrt (1 - k ^ 2 * (Real.sin ((Real.pi / 2) * s)) ^ 2) ^ 2 =
        1 - k ^ 2 * (Real.sin ((Real.pi / 2) * s)) ^ 2 := Real.sq_sqrt (hrad_pos s).le
    have htrig : (Real.cos ((Real.pi / 2) * s)) ^ 2 =
        1 - (Real.sin ((Real.pi / 2) * s)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * s)]
    dsimp only [x, y, PR]
    rw [mul_pow, hsq, htrig]
  have hvan : ∀ s : ℝ, MvPolynomial.aeval
      (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) f = 0 := by
    intro s
    have hk_coe : (kC : ℂ) = (k : ℂ) := rfl
    simp only [f, P, X, Y, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X]
    norm_num
    change (y s : ℂ) ^ 2 - (1 - (x s : ℂ) ^ 2) * (1 - (kC : ℂ) ^ 2 * (x s : ℂ) ^ 2) = 0
    rw [hk_coe]
    have hC : (y s : ℂ) ^ 2 - (1 - (x s : ℂ) ^ 2) * (1 - (k : ℂ) ^ 2 * (x s : ℂ) ^ 2) =
        ((y s ^ 2 - PR (x s) : ℝ) : ℂ) := by
      dsimp only [PR]; push_cast; ring
    rw [hC, hxy_id s, sub_self, Complex.ofReal_zero]
  let W : MvPolynomial (Fin 2) ℚ̄ := 1 - MvPolynomial.C (kC ^ 2) * X ^ 2
  let ω : List (MvPolynomial (Fin 2) ℚ̄ × MvPolynomial (Fin 2) ℚ̄) :=
    [(W * A₀ * Y, X), (2 * W * B₀, Y)]
  have hint : (completeEllipticE k : ℂ) = ∫ s in (0 : ℝ)..1,
      (ω.map fun p =>
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) p.1 *
        deriv (fun u => MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (x u : ℂ) else (y u : ℂ)) p.2) s).sum := by
    have hmap_val : ∀ s : ℝ,
        (ω.map fun p =>
          MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) p.1 *
          deriv (fun u => MvPolynomial.aeval
            (fun i : Fin 2 => if i = 0 then (x u : ℂ) else (y u : ℂ)) p.2) s).sum =
        (((1 - k ^ 2 * x s ^ 2) *
          (AR (x s) * y s * deriv x s + 2 * BR (x s) * deriv y s) : ℝ) : ℂ) := by
      intro s
      have hdx : deriv (fun u : ℝ => (x u : ℂ)) s = ((deriv x s : ℝ) : ℂ) :=
        deriv_ofReal_comp (hx_cd.differentiable (by norm_num) s).hasDerivAt
      have hdy : deriv (fun u : ℝ => (y u : ℂ)) s = ((deriv y s : ℝ) : ℂ) :=
        deriv_ofReal_comp (hy_cd.differentiable (by norm_num) s).hasDerivAt
      have hk_coe : (kC : ℂ) = (k : ℂ) := rfl
      have hΔ_coe : (Δ : ℂ) = (dR : ℂ) := by
        change ((-2 * (1 - (kC : ℂ) ^ 2) ^ 2 : ℂ)) = (dR : ℂ)
        rw [hk_coe]
        dsimp only [dR]
        push_cast
        ring
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ω, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        map_mul, MvPolynomial.aeval_X, X, Y, ↓reduceIte, h01]
      norm_num
      rw [hdx, hdy]
      have hW_val : MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) W =
          ((1 - k ^ 2 * x s ^ 2 : ℝ) : ℂ) := by
        simp only [W, X, map_sub, map_mul, map_one, map_pow, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, ↓reduceIte]
        change 1 - (kC : ℂ) ^ 2 * (x s : ℂ) ^ 2 = ((1 - k ^ 2 * x s ^ 2 : ℝ) : ℂ)
        rw [hk_coe]
        push_cast; ring
      have hA_val : MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) A₀ =
          ((AR (x s) : ℝ) : ℂ) := by
        simp only [A₀, A₁, X, map_mul, map_sub, map_pow, map_inv₀, map_add, map_ofNat,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, ↓reduceIte]
        change ((Δ : ℂ))⁻¹ *
            ((4 * (kC : ℂ) ^ 2 * (1 + (kC : ℂ) ^ 2)) * (x s : ℂ) ^ 2 -
              2 * (1 - (kC : ℂ) ^ 2) ^ 2) =
          ((AR (x s) : ℝ) : ℂ)
        rw [hΔ_coe, hk_coe]
        dsimp only [AR]
        push_cast; ring
      have hB_val : MvPolynomial.aeval
          (fun i : Fin 2 => if i = 0 then (x s : ℂ) else (y s : ℂ)) B₀ =
          ((BR (x s) : ℝ) : ℂ) := by
        simp only [B₀, B₁, X, map_mul, map_sub, map_pow, map_inv₀, map_add,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, ↓reduceIte]
        change ((Δ : ℂ))⁻¹ *
            (((1 + (kC : ℂ) ^ 4) - (kC : ℂ) ^ 2 * (1 + (kC : ℂ) ^ 2) * (x s : ℂ) ^ 2) *
              (x s : ℂ)) =
          ((BR (x s) : ℝ) : ℂ)
        rw [hΔ_coe, hk_coe]
        dsimp only [BR]
        push_cast; ring
      rw [hW_val, hA_val, hB_val]
      push_cast; ring
    simp_rw [hmap_val, intervalIntegral.integral_ofReal]
    congr 1
    have hP_deriv : ∀ u : ℝ, HasDerivAt PR (P'R u) u := by
      intro u
      have hid := hasDerivAt_id u
      have h1 := (hasDerivAt_const u (1 : ℝ)).sub (hid.pow 2)
      have h2 := (hasDerivAt_const u (1 : ℝ)).sub ((hid.pow 2).const_mul (k ^ 2))
      have hm := h1.mul h2
      refine hm.congr_deriv ?_
      dsimp only [P'R]
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    have hdiff_id : ∀ s : ℝ, 2 * y s * deriv y s = P'R (x s) * deriv x s := by
      intro s
      have hdx := (hx_cd.differentiable (by norm_num) s).hasDerivAt
      have hdy := (hy_cd.differentiable (by norm_num) s).hasDerivAt
      have hL : HasDerivAt (fun u => y u ^ 2) (2 * y s * deriv y s) s := by
        convert hdy.pow 2 using 1; ring
      have hR : HasDerivAt (fun u => PR (x u)) (P'R (x s) * deriv x s) s :=
        (hP_deriv (x s)).comp s hdx
      have heq_fn : (fun u => y u ^ 2) = (fun u => PR (x u)) := funext hxy_id
      rw [← hL.deriv, heq_fn, hR.deriv]
    have hpoint : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (1 - k ^ 2 * x s ^ 2) * (AR (x s) * y s * deriv x s + 2 * BR (x s) * deriv y s) =
        Real.sqrt ((1 - k ^ 2 * x s ^ 2) / (1 - x s ^ 2)) *
          ((Real.pi / 2) * Real.cos ((Real.pi / 2) * s)) := by
      intro s hs
      have hθ_pos : 0 < (Real.pi / 2) * s := mul_pos (div_pos Real.pi_pos two_pos) hs.1
      have hθ_lt : (Real.pi / 2) * s < Real.pi / 2 := by nlinarith [Real.pi_pos, hs.2]
      have hcos_pos : 0 < Real.cos ((Real.pi / 2) * s) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
      have hx2_lt : x s ^ 2 < 1 := by
        dsimp only [x]
        linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * s), sq_pos_of_pos hcos_pos]
      have h1mx2_pos : 0 < 1 - x s ^ 2 := by linarith
      have h1mkx2_pos : 0 < 1 - k ^ 2 * x s ^ 2 := hrad_pos s
      have hy_pos : 0 < y s := mul_pos hcos_pos (Real.sqrt_pos.mpr h1mkx2_pos)
      have hdx_eq : deriv x s = (Real.pi / 2) * Real.cos ((Real.pi / 2) * s) :=
        (hasDerivAt_sin_pi_div_two_mul s).deriv
      have hmul : y s * ((1 - k ^ 2 * x s ^ 2) *
            (AR (x s) * y s * deriv x s + 2 * BR (x s) * deriv y s)) =
          (1 - k ^ 2 * x s ^ 2) * deriv x s := by
        calc y s * ((1 - k ^ 2 * x s ^ 2) *
              (AR (x s) * y s * deriv x s + 2 * BR (x s) * deriv y s))
            = (1 - k ^ 2 * x s ^ 2) *
                (AR (x s) * y s ^ 2 * deriv x s + BR (x s) * (2 * y s * deriv y s)) := by ring
          _ = (1 - k ^ 2 * x s ^ 2) *
                (AR (x s) * PR (x s) * deriv x s + BR (x s) * (P'R (x s) * deriv x s)) := by
              rw [hxy_id s, hdiff_id s]
          _ = (1 - k ^ 2 * x s ^ 2) * ((AR (x s) * PR (x s) + BR (x s) * P'R (x s)) * deriv x s) := by
              ring
          _ = (1 - k ^ 2 * x s ^ 2) * deriv x s := by rw [hbezR (x s), one_mul]
      have hsqrt_div : (1 - k ^ 2 * x s ^ 2) / y s =
          Real.sqrt ((1 - k ^ 2 * x s ^ 2) / (1 - x s ^ 2)) := by
        have hpos_lhs : 0 < (1 - k ^ 2 * x s ^ 2) / y s := div_pos h1mkx2_pos hy_pos
        rw [← Real.sqrt_sq hpos_lhs.le, div_pow, hxy_id s]
        dsimp only [PR]
        congr 1
        field_simp [h1mx2_pos.ne', h1mkx2_pos.ne']
      calc (1 - k ^ 2 * x s ^ 2) * (AR (x s) * y s * deriv x s + 2 * BR (x s) * deriv y s)
          = ((1 - k ^ 2 * x s ^ 2) * deriv x s) / y s :=
              (eq_div_iff hy_pos.ne').mpr (by rw [mul_comm]; exact hmul)
        _ = ((1 - k ^ 2 * x s ^ 2) / y s) * deriv x s := by ring
        _ = Real.sqrt ((1 - k ^ 2 * x s ^ 2) / (1 - x s ^ 2)) *
              ((Real.pi / 2) * Real.cos ((Real.pi / 2) * s)) := by
            rw [hsqrt_div, hdx_eq]
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) 1 →
        (1 - k ^ 2 * x s ^ 2) * (AR (x s) * y s * deriv x s + 2 * BR (x s) * deriv y s) =
        Real.sqrt ((1 - k ^ 2 * x s ^ 2) / (1 - x s ^ 2)) *
          ((Real.pi / 2) * Real.cos ((Real.pi / 2) * s)) := by
      have hnull : volume ({1} : Set ℝ) = 0 := measure_singleton 1
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_ne hs_mem
      rw [Set.uIoc_of_le zero_le_one] at hs_mem
      have hs1 : s < 1 := lt_of_le_of_ne hs_mem.2 (by simpa using hs_ne)
      exact hpoint s ⟨hs_mem.1, hs1⟩
    have hcongr := intervalIntegral.integral_congr_ae hae
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := x) (f' := fun s => (Real.pi / 2) * Real.cos ((Real.pi / 2) * s))
      (g := fun u => Real.sqrt ((1 - k ^ 2 * u ^ 2) / (1 - u ^ 2)))
      (a := 0) (b := 1)
      hx_cd.continuous.continuousOn
      (fun s _ => hasDerivAt_sin_pi_div_two_mul s)
      (fun s hs => by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hs
        have hθ_pos : 0 < (Real.pi / 2) * s := mul_pos (div_pos Real.pi_pos two_pos) hs.1
        have hθ_lt : (Real.pi / 2) * s < Real.pi / 2 := by nlinarith [Real.pi_pos, hs.2]
        have hcos_nn : 0 ≤ Real.cos ((Real.pi / 2) * s) :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).le
        exact mul_nonneg (by positivity) hcos_nn)
    have hx0_val : x 0 = 0 := by simp [x]
    have hx1_val : x 1 = 1 := by simp [x]
    rw [hx0_val, hx1_val] at hsub
    dsimp only [Function.comp_def] at hsub
    change completeEllipticE k = _
    dsimp only [completeEllipticE]
    rw [← hsub, ← hcongr]
  exact curvePeriod_mem_of_planeCurve f c0 c1 c2 hbez x y hx_cd hy_cd hvan
    (by simp [x])
    (by simp [y])
    (by simp [x])
    (by simp [y])
    ω (completeEllipticE k : ℂ) hint

/-- Conditional on transcendence, Gauss's lemniscate constant $\varpi$ has exact irrationality
exponent $\mu(\varpi) = 2$, Mahler $S$-number classification of type $1$ ($w_d(\varpi) = d$,
$\neg \mathrm{Liouville}(\varpi)$), degree-$d$ Wirsing algebraic approximation bounds, and
simultaneous approximation bounds. -/
theorem lemniscateConstant_diophantine_of_transcendental
    (hirr : OAI.CurvePeriods.irrationality_exponent)
    (hcp : OAI.CurvePeriods.polynomial_approximation)
    (hsim : OAI.CurvePeriods.simultaneous_approximation)
    (ht : Transcendental ℚ lemniscateConstant) :
    ((⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      lemniscateConstant ≠ m / n ∧ |lemniscateConstant - m / n| < n ^ (-w)), (w : EReal)) = 2) ∧
    (mahlerClass lemniscateConstant = .S ∧
      mahlerType lemniscateConstant = 1 ∧
      mahlerMu lemniscateConstant = ⊤ ∧
      (∀ d ≥ 1, mahlerExpo lemniscateConstant d = (d : EReal)) ∧
      ¬ Liouville lemniscateConstant) ∧
    (∀ d ≥ 1, ∀ ε > 0, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ algebraicHeight α →
      (algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤ |lemniscateConstant - α|) ∧
    (∀ d ≥ 1, ∀ ε > 0, ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤
          ‖fun i : Fin d => (q : ℝ) * lemniscateConstant ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * lemniscateConstant ^ (i.val + 1) - p i‖ ≤
          H ^ (-(1 / (d : ℝ)) + ε)) := by
  have hmem := lemniscateConstant_mem_curvePeriodField
  have hsh := curvePeriod_hasSharpPolyApprox hcp hmem ht
  refine ⟨curvePeriod_irrationality_exponent hirr hmem ht,
    ⟨mahlerClass_eq_S_of_sharpPolyApprox hsh,
      mahlerType_eq_one_of_sharpPolyApprox hsh,
      mahlerMu_eq_top_of_sharpPolyApprox hsh,
      fun _ hd => mahlerExpo_eq_of_sharpPolyApprox hsh hd,
      not_liouville_of_sharpPolyApprox hsh⟩,
    fun d hd ε hε => curvePeriod_wirsing_bound hcp hmem ht d hd ε hε,
    fun d hd ε hε => curvePeriod_simultaneous_approximation hsim hmem ht d hd ε hε⟩

/-- Conditional on transcendence, for any algebraic eccentricity $k \in (0, 1)$, the complete
elliptic integral $E(k)$ has exact irrationality exponent $\mu(E(k)) = 2$, Mahler $S$-number
classification of type $1$ ($w_d(E(k)) = d$, $\neg \mathrm{Liouville}(E(k))$), degree-$d$
Wirsing algebraic approximation bounds, and simultaneous approximation bounds. -/
theorem completeEllipticE_diophantine_of_transcendental
    (hirr : OAI.CurvePeriods.irrationality_exponent)
    (hcp : OAI.CurvePeriods.polynomial_approximation)
    (hsim : OAI.CurvePeriods.simultaneous_approximation)
    {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (halg : IsAlgebraic ℚ k)
    (ht : Transcendental ℚ (completeEllipticE k)) :
    ((⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      completeEllipticE k ≠ m / n ∧ |completeEllipticE k - m / n| < n ^ (-w)), (w : EReal)) = 2) ∧
    (mahlerClass (completeEllipticE k) = .S ∧
      mahlerType (completeEllipticE k) = 1 ∧
      mahlerMu (completeEllipticE k) = ⊤ ∧
      (∀ d ≥ 1, mahlerExpo (completeEllipticE k) d = (d : EReal)) ∧
      ¬ Liouville (completeEllipticE k)) ∧
    (∀ d ≥ 1, ∀ ε > 0, ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ algebraicHeight α →
      (algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤ |completeEllipticE k - α|) ∧
    (∀ d ≥ 1, ∀ ε > 0, ∀ᶠ H : ℝ in atTop,
      (∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ H → ∀ p : Fin d → ℤ,
        H ^ (-(1 / (d : ℝ)) - ε) ≤
          ‖fun i : Fin d => (q : ℝ) * completeEllipticE k ^ (i.val + 1) - p i‖) ∧
      ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ H ∧
        ‖fun i : Fin d => (q : ℝ) * completeEllipticE k ^ (i.val + 1) - p i‖ ≤
          H ^ (-(1 / (d : ℝ)) + ε)) := by
  have hmem := completeEllipticE_mem_curvePeriodField hk halg
  have hsh := curvePeriod_hasSharpPolyApprox hcp hmem ht
  refine ⟨curvePeriod_irrationality_exponent hirr hmem ht,
    ⟨mahlerClass_eq_S_of_sharpPolyApprox hsh,
      mahlerType_eq_one_of_sharpPolyApprox hsh,
      mahlerMu_eq_top_of_sharpPolyApprox hsh,
      fun _ hd => mahlerExpo_eq_of_sharpPolyApprox hsh hd,
      not_liouville_of_sharpPolyApprox hsh⟩,
    fun d hd ε hε => curvePeriod_wirsing_bound hcp hmem ht d hd ε hε,
    fun d hd ε hε => curvePeriod_simultaneous_approximation hsim hmem ht d hd ε hε⟩

end Part3LemniscateAndEllipticE

end TensorConsequences.LogAndEllipticCurvePeriods
