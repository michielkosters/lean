module

public import FHEMinimaxFlooding.MinimaxLowerBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

set_option autoImplicit false

namespace FHEMinimaxFlooding

open scoped BigOperators
open MeasureTheory Filter

/-! ### Theorem 5a: 3-Line Completing-the-Square Tail-Constrained Minimax Fisher Lower Bound -/

/-- Partition of `∫ x : ℝ, f x` into `(-∞, -M)`, `[-M, M]`, and `(M, ∞)`. -/
lemma integral_split_three {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, f x =
      (∫ x in Set.Iio (-M), f x) + (∫ x in (-M)..M, f x) + (∫ x in Set.Ioi M, f x) := by
  have h1 : IntegrableOn f (Set.Iic (-M)) volume := hf.integrableOn
  have h2 : IntegrableOn f (Set.Ioc (-M) M) volume := hf.integrableOn
  have h3 : IntegrableOn f (Set.Ioi M) volume := hf.integrableOn
  have hu1 : Set.Iic (-M) ∪ Set.Ioc (-M) M = Set.Iic M := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro (h | ⟨_, h⟩) <;> linarith
    · intro h
      rcases le_or_gt x (-M) with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx, h⟩
  have hdisj1 : Disjoint (Set.Iic (-M)) (Set.Ioc (-M) M) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_Iic, Set.mem_Ioc] at hx1 hx2; linarith
  have hu2 : Set.Iic M ∪ Set.Ioi M = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact le_or_gt x M
  have hdisj2 : Disjoint (Set.Iic M) (Set.Ioi M) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2; linarith
  rw [← setIntegral_univ, ← hu2, setIntegral_union hdisj2 measurableSet_Ioi hf.integrableOn h3,
    ← hu1, setIntegral_union hdisj1 measurableSet_Ioc h1 h2,
    integral_Iic_eq_integral_Iio,
    intervalIntegral.integral_of_le (by linarith : -M ≤ M)]

/-- **Theorem 5a (Quantum Finite-Square-Well Tail-Constrained Minimax Fisher Lower Bound)**:
For any `C¹` wave function `ψ : ℝ → ℝ` with `∫ ψ² = 1`, vanishing at `±∞`, and tail mass
`∫_{|x|>M} ψ² ≤ δ`, and any finite-square-well eigenvalue pair `(k, κ)` with `κ = k tan(k M)`
(`0 < k M < π / 2`), completing the square on `(-∞, -M]`, `[-M, M]`, and `[M, ∞)` gives
`4 ∫ (ψ')² ≥ 4 (k² (1 - δ) - κ² δ)`. -/
theorem rcl_fisher_lower_bound {M k κ δ : ℝ}
    (hM : 0 < M) (hk : 0 < k) (hkM : k * M < Real.pi / 2)
    (hκ : κ = k * Real.tan (k * M))
    {ψ ψ' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x)
    (hcont' : Continuous ψ')
    (hL2 : Integrable (fun x => (ψ x) ^ 2) volume)
    (hL2' : Integrable (fun x => (ψ' x) ^ 2) volume)
    (hnorm : ∫ x : ℝ, (ψ x) ^ 2 = 1)
    (htail : (∫ x in Set.Iio (-M), (ψ x) ^ 2) + (∫ x in Set.Ioi M, (ψ x) ^ 2) ≤ δ)
    (hdecay_top : Tendsto (fun x => (ψ x) ^ 2) atTop (nhds 0))
    (hdecay_bot : Tendsto (fun x => (ψ x) ^ 2) atBot (nhds 0)) :
    4 * (k ^ 2 * (1 - δ) - κ ^ 2 * δ) ≤ 4 * ∫ x : ℝ, (ψ' x) ^ 2 := by
  have hcont : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  -- 1. Core interval [-M, M]: complete the square with φ(x) = -k tan(k x)
  have hcore :
      k ^ 2 * (∫ x in (-M)..M, (ψ x) ^ 2) - κ * (ψ M) ^ 2 - κ * (ψ (-M)) ^ 2 ≤
        ∫ x in (-M)..M, (ψ' x) ^ 2 := by
    have hcos_pos : ∀ x ∈ Set.uIcc (-M) M, 0 < Real.cos (k * x) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : -M ≤ M)] at hx
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [hx.1, hx.2]
    have hbdry_deriv : ∀ x ∈ Set.uIcc (-M) M,
        HasDerivAt (fun t => -k * Real.tan (k * t) * (ψ t) ^ 2)
          (-(k ^ 2 * (1 + Real.tan (k * x) ^ 2)) * (ψ x) ^ 2 -
            2 * k * Real.tan (k * x) * ψ x * ψ' x) x := by
      intro x hx
      have htan : HasDerivAt (fun t => Real.tan (k * t))
          (k / Real.cos (k * x) ^ 2) x := by
        have h1 : HasDerivAt (fun t => k * t) k x := by
          simpa using (hasDerivAt_id x).const_mul k
        have h2 : HasDerivAt (fun t => Real.tan (k * t)) (1 / Real.cos (k * x) ^ 2 * k) x :=
          (Real.hasDerivAt_tan (ne_of_gt (hcos_pos x hx))).comp x h1
        have heq : 1 / Real.cos (k * x) ^ 2 * k = k / Real.cos (k * x) ^ 2 := by ring
        rwa [heq] at h2
      have hpsi2 : HasDerivAt (fun t => (ψ t) ^ 2) (2 * ψ x * ψ' x) x := by
        have hm := (hderiv x).mul (hderiv x)
        have hf : (ψ * ψ) = (fun t => (ψ t) ^ 2) := by ext t; simp [sq]
        have hd : ψ' x * ψ x + ψ x * ψ' x = 2 * ψ x * ψ' x := by ring
        rwa [hf, hd] at hm
      have hmul := (htan.const_mul (-k)).mul hpsi2
      convert hmul using 1
      have hsec : 1 / Real.cos (k * x) ^ 2 = 1 + Real.tan (k * x) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        have hc : Real.cos (k * x) ≠ 0 := ne_of_gt (hcos_pos x hx)
        have hsc := Real.sin_sq_add_cos_sq (k * x)
        field_simp [hc]
        linarith
      have hsec' : k / Real.cos (k * x) ^ 2 = k * (1 + Real.tan (k * x) ^ 2) := by
        rw [← hsec]; ring
      rw [hsec']
      ring
    have htan_cont : ContinuousOn (fun x => Real.tan (k * x)) (Set.uIcc (-M) M) := by
      intro x hx
      have h1 : ContinuousAt (fun t => Real.tan (k * t)) x :=
        (Real.continuousAt_tan.mpr (ne_of_gt (hcos_pos x hx))).comp (continuous_const.mul continuous_id).continuousAt
      exact h1.continuousWithinAt
    have hcont_bdry : ContinuousOn
        (fun x => -(k ^ 2 * (1 + Real.tan (k * x) ^ 2)) * (ψ x) ^ 2 -
          2 * k * Real.tan (k * x) * ψ x * ψ' x) (Set.uIcc (-M) M) := by
      apply ContinuousOn.sub
      · exact (continuousOn_const.mul (continuousOn_const.add (htan_cont.pow 2))).neg.mul
          (hcont.continuousOn.pow 2)
      · exact ((continuousOn_const.mul htan_cont).mul hcont.continuousOn).mul hcont'.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hbdry_deriv hcont_bdry.intervalIntegrable
    have htan_neg : Real.tan (k * (-M)) = -Real.tan (k * M) := by
      rw [mul_neg, Real.tan_neg]
    have hftc' : ∫ x in (-M)..M,
        (-(k ^ 2 * (1 + Real.tan (k * x) ^ 2)) * (ψ x) ^ 2 -
          2 * k * Real.tan (k * x) * ψ x * ψ' x) =
        -κ * (ψ M) ^ 2 - κ * (ψ (-M)) ^ 2 := by
      rw [hftc, htan_neg, hκ]
      ring
    have hsq_nn : 0 ≤ ∫ x in (-M)..M, (ψ' x + k * Real.tan (k * x) * ψ x) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
    have hexp : ∀ x, (ψ' x + k * Real.tan (k * x) * ψ x) ^ 2 =
        (ψ' x) ^ 2 - k ^ 2 * (ψ x) ^ 2 -
          (-(k ^ 2 * (1 + Real.tan (k * x) ^ 2)) * (ψ x) ^ 2 -
            2 * k * Real.tan (k * x) * ψ x * ψ' x) := fun x => by ring
    simp_rw [hexp] at hsq_nn
    have hi1 : IntervalIntegrable (fun x => (ψ' x) ^ 2) volume (-M) M :=
      (hcont'.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => k ^ 2 * (ψ x) ^ 2) volume (-M) M :=
      (continuous_const.mul (hcont.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hcont_bdry.intervalIntegrable,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hftc'] at hsq_nn
    linarith
  -- 2. Right tail (M, ∞): complete the square with φ(x) = -κ
  have hright :
      κ * (ψ M) ^ 2 - κ ^ 2 * (∫ x in Set.Ioi M, (ψ x) ^ 2) ≤ ∫ x in Set.Ioi M, (ψ' x) ^ 2 := by
    have hR : ∀ R : ℝ, M ≤ R →
        0 ≤ (∫ x in M..R, (ψ' x) ^ 2) + κ ^ 2 * (∫ x in M..R, (ψ x) ^ 2) +
          κ * (ψ R) ^ 2 - κ * (ψ M) ^ 2 := by
      intro R hMR
      have hsq_nn : 0 ≤ ∫ x in M..R, (ψ' x + κ * ψ x) ^ 2 :=
        intervalIntegral.integral_nonneg hMR fun x _ => sq_nonneg _
      have hcross_deriv : ∀ x ∈ Set.uIcc M R,
          HasDerivAt (fun t => κ * (ψ t) ^ 2) (2 * κ * ψ x * ψ' x) x := by
        intro x _
        convert ((hderiv x).pow 2).const_mul κ using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcross_deriv
        (((continuous_const.mul hcont).mul hcont').intervalIntegrable _ _)
      have hexp : ∀ x, (ψ' x + κ * ψ x) ^ 2 =
          (ψ' x) ^ 2 + κ ^ 2 * (ψ x) ^ 2 + 2 * κ * ψ x * ψ' x := fun x => by ring
      simp_rw [hexp] at hsq_nn
      have hi1 : IntervalIntegrable (fun x => (ψ' x) ^ 2) volume M R :=
        (hcont'.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => κ ^ 2 * (ψ x) ^ 2) volume M R :=
        (continuous_const.mul (hcont.pow 2)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun x => 2 * κ * ψ x * ψ' x) volume M R :=
        (((continuous_const.mul hcont).mul hcont').intervalIntegrable _ _)
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, hftc] at hsq_nn
      linarith
    have ht1 := intervalIntegral_tendsto_integral_Ioi M hL2'.integrableOn tendsto_id
    have ht2 := intervalIntegral_tendsto_integral_Ioi M hL2.integrableOn tendsto_id
    have ht_all : Tendsto (fun R => (∫ x in M..R, (ψ' x) ^ 2) +
        κ ^ 2 * (∫ x in M..R, (ψ x) ^ 2) + κ * (ψ R) ^ 2 - κ * (ψ M) ^ 2) atTop
        (nhds ((∫ x in Set.Ioi M, (ψ' x) ^ 2) +
          κ ^ 2 * (∫ x in Set.Ioi M, (ψ x) ^ 2) + κ * 0 - κ * (ψ M) ^ 2)) :=
      ((ht1.add (ht2.const_mul (κ ^ 2))).add (hdecay_top.const_mul κ)).sub tendsto_const_nhds
    have hlim := ge_of_tendsto ht_all (eventually_atTop.mpr ⟨M, hR⟩)
    linarith
  -- 3. Left tail (-∞, -M): complete the square with φ(x) = κ
  have hleft :
      κ * (ψ (-M)) ^ 2 - κ ^ 2 * (∫ x in Set.Iio (-M), (ψ x) ^ 2) ≤
        ∫ x in Set.Iio (-M), (ψ' x) ^ 2 := by
    have hR : ∀ R : ℝ, R ≤ -M →
        0 ≤ (∫ x in R..(-M), (ψ' x) ^ 2) + κ ^ 2 * (∫ x in R..(-M), (ψ x) ^ 2) +
          κ * (ψ R) ^ 2 - κ * (ψ (-M)) ^ 2 := by
      intro R hRM
      have hsq_nn : 0 ≤ ∫ x in R..(-M), (ψ' x - κ * ψ x) ^ 2 :=
        intervalIntegral.integral_nonneg hRM fun x _ => sq_nonneg _
      have hcross_deriv : ∀ x ∈ Set.uIcc R (-M),
          HasDerivAt (fun t => -κ * (ψ t) ^ 2) (-(2 * κ * ψ x * ψ' x)) x := by
        intro x _
        convert ((hderiv x).pow 2).const_mul (-κ) using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcross_deriv
        ((((continuous_const.mul hcont).mul hcont').neg).intervalIntegrable _ _)
      have hexp : ∀ x, (ψ' x - κ * ψ x) ^ 2 =
          (ψ' x) ^ 2 + κ ^ 2 * (ψ x) ^ 2 + -(2 * κ * ψ x * ψ' x) := fun x => by ring
      simp_rw [hexp] at hsq_nn
      have hi1 : IntervalIntegrable (fun x => (ψ' x) ^ 2) volume R (-M) :=
        (hcont'.pow 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x => κ ^ 2 * (ψ x) ^ 2) volume R (-M) :=
        (continuous_const.mul (hcont.pow 2)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun x => -(2 * κ * ψ x * ψ' x)) volume R (-M) :=
        ((((continuous_const.mul hcont).mul hcont').neg).intervalIntegrable _ _)
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, hftc] at hsq_nn
      linarith
    have ht1 := intervalIntegral_tendsto_integral_Iic (-M) hL2'.integrableOn tendsto_id
    have ht2 := intervalIntegral_tendsto_integral_Iic (-M) hL2.integrableOn tendsto_id
    have hIic_Iio1 : ∫ x in Set.Iic (-M), (ψ' x) ^ 2 = ∫ x in Set.Iio (-M), (ψ' x) ^ 2 :=
      integral_Iic_eq_integral_Iio
    have hIic_Iio2 : ∫ x in Set.Iic (-M), (ψ x) ^ 2 = ∫ x in Set.Iio (-M), (ψ x) ^ 2 :=
      integral_Iic_eq_integral_Iio
    rw [hIic_Iio1] at ht1
    rw [hIic_Iio2] at ht2
    have ht_all : Tendsto (fun R => (∫ x in R..(-M), (ψ' x) ^ 2) +
        κ ^ 2 * (∫ x in R..(-M), (ψ x) ^ 2) + κ * (ψ R) ^ 2 - κ * (ψ (-M)) ^ 2) atBot
        (nhds ((∫ x in Set.Iio (-M), (ψ' x) ^ 2) +
          κ ^ 2 * (∫ x in Set.Iio (-M), (ψ x) ^ 2) + κ * 0 - κ * (ψ (-M)) ^ 2)) :=
      ((ht1.add (ht2.const_mul (κ ^ 2))).add (hdecay_bot.const_mul κ)).sub tendsto_const_nhds
    have hlim := ge_of_tendsto ht_all (eventually_atBot.mpr ⟨-M, hR⟩)
    linarith
  -- 4. Sum all three regions: boundary terms cancel identically!
  have hsplit_psi := integral_split_three hM hL2
  have hsplit_psi' := integral_split_three hM hL2'
  set T : ℝ := (∫ x in Set.Iio (-M), (ψ x) ^ 2) + (∫ x in Set.Ioi M, (ψ x) ^ 2)
  have hcore_mass : ∫ x in (-M)..M, (ψ x) ^ 2 = 1 - T := by linarith
  have hsum_ge : k ^ 2 * (1 - T) - κ ^ 2 * T ≤ ∫ x : ℝ, (ψ' x) ^ 2 := by
    rw [hsplit_psi']
    rw [hcore_mass] at hcore
    dsimp only [T] at hcore ⊢
    linarith [hcore, hright, hleft]
  have hmono : k ^ 2 * (1 - δ) - κ ^ 2 * δ ≤ k ^ 2 * (1 - T) - κ ^ 2 * T := by
    have hnn : 0 ≤ k ^ 2 + κ ^ 2 := by positivity
    nlinarith
  linarith

/-! ### Theorem 5b: Non-Asymptotic Rényi `D_α` Upper Bound for `L`-Log-Lipschitz Distributions -/

/-- Exact second-order Rényi remainder function
`h_α(u) = (e^{α u} - 1 - α(e^u - 1)) / u²` extended continuously by `α(α - 1)/2` at `u = 0`. -/
noncomputable def hAlpha (α u : ℝ) : ℝ :=
  if u = 0 then α * (α - 1) / 2
  else (Real.exp (α * u) - 1 - α * (Real.exp u - 1)) / u ^ 2

/-- **Double-Integral Representation of `h_α`**:
For all `α > 1` and ALL `u : ℝ` (including `u = 0`),
`h_α(u) = α ∫₀¹ s (∫₁^α e^{r s u} dr) ds`. -/
theorem hAlpha_eq_double_integral {α : ℝ} (hα : 1 < α) (u : ℝ) :
    hAlpha α u = α * ∫ s in (0 : ℝ)..1, s * ∫ r in (1 : ℝ)..α, Real.exp (r * s * u) := by
  by_cases hu : u = 0
  · subst hu
    unfold hAlpha
    simp only [↓reduceIte, mul_zero, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    have hlin : ∫ s in (0 : ℝ)..(1 : ℝ), s * (α - 1) = (α - 1) / 2 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t => t ^ 2 / 2 * (α - 1)) (x * (α - 1)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have hm := (hasDerivAt_id x).mul (hasDerivAt_id x)
          have hf : (id * id : ℝ → ℝ) = (fun t : ℝ => t ^ 2) := by ext t; simp [sq]
          have hd : (1 : ℝ) * id x + id x * (1 : ℝ) = 2 * x := by simp; ring
          rw [hf, hd] at hm
          have hdiv := hm.div_const 2
          have h2 : 2 * x / 2 = x := by ring
          rwa [h2] at hdiv
        exact h1.mul_const (α - 1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x : ℝ => x * (α - 1)).intervalIntegrable _ _)]
      ring
    rw [hlin]; ring
  · unfold hAlpha
    simp only [hu, ↓reduceIte]
    have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        s * ∫ r in (1 : ℝ)..α, Real.exp (r * s * u) =
          (Real.exp (α * s * u) - Real.exp (s * u)) / u := by
      intro s hs
      have hsu : s * u ≠ 0 := mul_ne_zero (ne_of_gt hs.1) hu
      have hderiv : ∀ r ∈ Set.uIcc (1 : ℝ) α,
          HasDerivAt (fun t => Real.exp (t * s * u) / (s * u)) (Real.exp (r * s * u)) r := by
        intro r _
        have h1 : HasDerivAt (fun t => t * s * u) (s * u) r := by
          simpa using ((hasDerivAt_id r).mul_const s).mul_const u
        have h2 : HasDerivAt (fun t => Real.exp (t * s * u)) (Real.exp (r * s * u) * (s * u)) r :=
          (Real.hasDerivAt_exp _).comp r h1
        have h3 := h2.div_const (s * u)
        have heq : Real.exp (r * s * u) * (s * u) / (s * u) = Real.exp (r * s * u) :=
          mul_div_cancel_right₀ _ hsu
        rwa [heq] at h3
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (x * s * u)).intervalIntegrable _ _)]
      have hsne : s ≠ 0 := ne_of_gt hs.1
      field_simp [hsne, hu]
    have hcongr : ∫ s in (0 : ℝ)..1, s * ∫ r in (1 : ℝ)..α, Real.exp (r * s * u) =
        ∫ s in (0 : ℝ)..1, (Real.exp (α * s * u) - Real.exp (s * u)) / u := by
      apply intervalIntegral.integral_congr_ae
      have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with s _ hs
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      exact hinner s hs
    rw [hcongr]
    have hαu : α * u ≠ 0 := mul_ne_zero (by linarith) hu
    have hderiv_outer : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => (Real.exp (α * t * u) / (α * u) - Real.exp (t * u) / u) / u)
          ((Real.exp (α * s * u) - Real.exp (s * u)) / u) s := by
      intro s _
      have h1 : HasDerivAt (fun t => Real.exp (α * t * u) / (α * u)) (Real.exp (α * s * u)) s := by
        have ha : HasDerivAt (fun t => α * t * u) (α * u) s := by
          have h := ((hasDerivAt_id s).const_mul α).mul_const u
          have hd : α * 1 * u = α * u := by ring
          rwa [hd] at h
        have h2 : HasDerivAt (fun t => Real.exp (α * t * u)) (Real.exp (α * s * u) * (α * u)) s :=
          (Real.hasDerivAt_exp _).comp s ha
        have h3 := h2.div_const (α * u)
        have heq : Real.exp (α * s * u) * (α * u) / (α * u) = Real.exp (α * s * u) :=
          mul_div_cancel_right₀ _ hαu
        rwa [heq] at h3
      have h2 : HasDerivAt (fun t => Real.exp (t * u) / u) (Real.exp (s * u)) s := by
        have hb : HasDerivAt (fun t => t * u) u s := by
          simpa using (hasDerivAt_id s).mul_const u
        have h2' : HasDerivAt (fun t => Real.exp (t * u)) (Real.exp (s * u) * u) s :=
          (Real.hasDerivAt_exp _).comp s hb
        have h3 := h2'.div_const u
        have heq : Real.exp (s * u) * u / u = Real.exp (s * u) := mul_div_cancel_right₀ _ hu
        rwa [heq] at h3
      exact (h1.sub h2).div_const u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_outer
      ((by fun_prop : Continuous fun x : ℝ => (Real.exp (α * x * u) - Real.exp (x * u)) / u).intervalIntegrable _ _)]
    simp only [mul_one, one_mul, mul_zero, zero_mul, Real.exp_zero]
    field_simp [hu, hαu]
    ring

/-- **Monotonicity of `h_α` on all of `ℝ`**: for `α > 1`, `u ↦ h_α(u)` is monotone non-decreasing. -/
theorem hAlpha_mono {α : ℝ} (hα : 1 < α) : Monotone (hAlpha α) := by
  intro u₁ u₂ hu
  rw [hAlpha_eq_double_integral hα u₁, hAlpha_eq_double_integral hα u₂]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hcont_outer : ∀ u : ℝ, Continuous (fun s : ℝ => s * ∫ r in (1 : ℝ)..α, Real.exp (r * s * u)) := by
    intro u
    by_cases hu0 : u = 0
    · subst hu0
      simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      fun_prop
    · have hfn : (fun s : ℝ => s * ∫ r in (1 : ℝ)..α, Real.exp (r * s * u)) =
          (fun s : ℝ => (Real.exp (α * s * u) - Real.exp (s * u)) / u) := by
        ext s
        by_cases hs0 : s = 0
        · subst hs0; simp
        · have hsu : s * u ≠ 0 := mul_ne_zero hs0 hu0
          have hderiv : ∀ r ∈ Set.uIcc (1 : ℝ) α,
              HasDerivAt (fun t => Real.exp (t * s * u) / (s * u)) (Real.exp (r * s * u)) r := by
            intro r _
            have h1 : HasDerivAt (fun t => t * s * u) (s * u) r := by
              simpa using ((hasDerivAt_id r).mul_const s).mul_const u
            have h2 : HasDerivAt (fun t => Real.exp (t * s * u)) (Real.exp (r * s * u) * (s * u)) r :=
              (Real.hasDerivAt_exp _).comp r h1
            have h3 := h2.div_const (s * u)
            have heq : Real.exp (r * s * u) * (s * u) / (s * u) = Real.exp (r * s * u) :=
              mul_div_cancel_right₀ _ hsu
            rwa [heq] at h3
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous fun x : ℝ => Real.exp (x * s * u)).intervalIntegrable _ _)]
          field_simp [hs0, hu0]
      rw [hfn]
      fun_prop
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((hcont_outer u₁).intervalIntegrable _ _) ((hcont_outer u₂).intervalIntegrable _ _)
  intro s hs
  apply mul_le_mul_of_nonneg_left _ hs.1
  apply intervalIntegral.integral_mono_on hα.le
    ((by fun_prop : Continuous fun r => Real.exp (r * s * u₁)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun r => Real.exp (r * s * u₂)).intervalIntegrable _ _)
  intro r hr
  apply Real.exp_le_exp.mpr
  have hrs : 0 ≤ r * s := mul_nonneg (by linarith [hr.1]) hs.1
  nlinarith

lemma hAlpha_nonneg {α : ℝ} (hα : 1 < α) (u : ℝ) : 0 ≤ hAlpha α u := by
  rw [hAlpha_eq_double_integral hα u]
  apply mul_nonneg (by linarith)
  apply intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  intro s hs
  apply mul_nonneg hs.1
  apply intervalIntegral.integral_nonneg hα.le
  intro r _
  exact (Real.exp_pos _).le

/-- Discrete Rényi divergence of order `α` on `ℤ`:
`D_α(P ‖ Q) = (1 / (α - 1)) log (∑' x, Q x * (P x / Q x)^α)`. -/
noncomputable def renyiDiv (α : ℝ) (P Q : ℤ → ℝ) : ℝ :=
  (1 / (α - 1)) * Real.log (∑' x : ℤ, Q x * (P x / Q x) ^ α)

/-- **Pointwise Rényi Expansion Lemma**:
For `α > 1` and `r > 0`, `r^α = 1 + α(r - 1) + h_α(log r) · (log r)²`. -/
lemma rpow_eq_linear_add_hAlpha {α r : ℝ} (hr : 0 < r) :
    r ^ α = 1 + α * (r - 1) + hAlpha α (Real.log r) * (Real.log r) ^ 2 := by
  set u := Real.log r
  have hexp : Real.exp u = r := Real.exp_log hr
  have hrpow : Real.exp (α * u) = r ^ α := by
    rw [Real.rpow_def_of_pos hr, mul_comm]
  by_cases hu : u = 0
  · have hr1 : r = 1 := by rw [← hexp, hu, Real.exp_zero]
    rw [hr1, hu]; simp
  · unfold hAlpha
    simp only [hu, ↓reduceIte]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu), hrpow, hexp]
    ring

/-- **Theorem 5b-1 (Discrete Moment Bound for `L`-Log-Lipschitz Distributions on `ℤ`)**:
For any positive probability distribution `p : ℤ → ℝ` (`p > 0`, `∑' p = 1`) with uniform
log-ratio bound `∀ x, |log(p(x - e) / p(x))| ≤ L * e`,
`∑' x, p x * (p (x - e) / p x)^α ≤ 1 + h_α(L e) ∑' x, p x * (log(p (x - e) / p x))²`. -/
theorem discrete_renyi_moment_le {α L : ℝ} (hα : 1 < α)
    {p : ℤ → ℝ} (hp_pos : ∀ x : ℤ, 0 < p x) (hp_summ : Summable p) (hp_sum : ∑' x : ℤ, p x = 1)
    {e : ℤ} (hLip : ∀ x : ℤ, |Real.log (p (x - e) / p x)| ≤ L * (e : ℝ)) :
    ∑' x : ℤ, p x * (p (x - e) / p x) ^ α ≤
      1 + hAlpha α (L * (e : ℝ)) * ∑' x : ℤ, p x * (Real.log (p (x - e) / p x)) ^ 2 := by
  have hshift_summ : Summable (fun x : ℤ => p (x - e)) := by
    change Summable (p ∘ (Equiv.subRight e))
    exact (Equiv.subRight e).summable_iff.mpr hp_summ
  have hshift_sum : ∑' x : ℤ, p (x - e) = 1 := by
    change ∑' x : ℤ, p ((Equiv.subRight e) x) = 1
    rw [Equiv.tsum_eq (Equiv.subRight e) p, hp_sum]
  have hlog_summ : Summable (fun x : ℤ => p x * (Real.log (p (x - e) / p x)) ^ 2) := by
    apply Summable.of_nonneg_of_le (fun x => mul_nonneg (hp_pos x).le (sq_nonneg _)) _
      (hp_summ.mul_left ((L * (e : ℝ)) ^ 2))
    intro x
    have hsq : (Real.log (p (x - e) / p x)) ^ 2 ≤ (L * (e : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hLip x) 2
    nlinarith [hp_pos x]
  have hrpow_summ : Summable (fun x : ℤ => p x * (p (x - e) / p x) ^ α) := by
    apply Summable.of_nonneg_of_le
      (fun x => mul_nonneg (hp_pos x).le (Real.rpow_nonneg (div_pos (hp_pos _) (hp_pos _)).le α)) _
      (hp_summ.mul_left (Real.exp (α * (L * (e : ℝ)))))
    intro x
    have hle : (p (x - e) / p x) ^ α ≤ Real.exp (α * (L * (e : ℝ))) := by
      rw [Real.rpow_def_of_pos (div_pos (hp_pos _) (hp_pos _)), mul_comm]
      apply Real.exp_le_exp.mpr
      have hu : Real.log (p (x - e) / p x) ≤ L * (e : ℝ) := (le_abs_self _).trans (hLip x)
      nlinarith
    nlinarith [hp_pos x]
  have hpt : ∀ x : ℤ,
      p x * (p (x - e) / p x) ^ α ≤
        p x + α * (p (x - e) - p x) +
          hAlpha α (L * (e : ℝ)) * (p x * (Real.log (p (x - e) / p x)) ^ 2) := by
    intro x
    have hpos : 0 < p (x - e) / p x := div_pos (hp_pos _) (hp_pos _)
    have hexp := rpow_eq_linear_add_hAlpha (α := α) hpos
    have hmono : hAlpha α (Real.log (p (x - e) / p x)) ≤ hAlpha α (L * (e : ℝ)) :=
      hAlpha_mono hα ((le_abs_self _).trans (hLip x))
    have hpx_ne : p x ≠ 0 := ne_of_gt (hp_pos x)
    have hlin : p x * (1 + α * (p (x - e) / p x - 1)) = p x + α * (p (x - e) - p x) := by
      field_simp [hpx_ne]
    have h1 : p x * (p (x - e) / p x) ^ α =
        p x + α * (p (x - e) - p x) +
          hAlpha α (Real.log (p (x - e) / p x)) * (p x * (Real.log (p (x - e) / p x)) ^ 2) := by
      rw [hexp]; linarith
    have h2 : hAlpha α (Real.log (p (x - e) / p x)) * (p x * (Real.log (p (x - e) / p x)) ^ 2) ≤
        hAlpha α (L * (e : ℝ)) * (p x * (Real.log (p (x - e) / p x)) ^ 2) :=
      mul_le_mul_of_nonneg_right hmono (mul_nonneg (hp_pos x).le (sq_nonneg _))
    linarith
  have hrhs_summ : Summable (fun x : ℤ =>
      p x + α * (p (x - e) - p x) +
        hAlpha α (L * (e : ℝ)) * (p x * (Real.log (p (x - e) / p x)) ^ 2)) :=
    (hp_summ.add ((hshift_summ.sub hp_summ).mul_left α)).add (hlog_summ.mul_left _)
  calc ∑' x : ℤ, p x * (p (x - e) / p x) ^ α
      ≤ ∑' x : ℤ, (p x + α * (p (x - e) - p x) +
          hAlpha α (L * (e : ℝ)) * (p x * (Real.log (p (x - e) / p x)) ^ 2)) :=
        hrpow_summ.tsum_le_tsum hpt hrhs_summ
    _ = (∑' x : ℤ, p x) + α * ((∑' x : ℤ, p (x - e)) - (∑' x : ℤ, p x)) +
          hAlpha α (L * (e : ℝ)) * (∑' x : ℤ, p x * (Real.log (p (x - e) / p x)) ^ 2) := by
        rw [Summable.tsum_add (hp_summ.add ((hshift_summ.sub hp_summ).mul_left α))
            (hlog_summ.mul_left _),
          Summable.tsum_add hp_summ ((hshift_summ.sub hp_summ).mul_left α),
          tsum_mul_left, tsum_mul_left, Summable.tsum_sub hshift_summ hp_summ]
    _ = 1 + hAlpha α (L * (e : ℝ)) * ∑' x : ℤ, p x * (Real.log (p (x - e) / p x)) ^ 2 := by
        rw [hp_sum, hshift_sum]; ring

/-- **Theorem 5b-2 (Exact Non-Asymptotic Discrete Rényi `D_α` Upper Bound)**:
For any `α > 1`, `L > 0`, and positive `L`-log-Lipschitz PMF `p` on `ℤ`,
`D_α(shift p e ‖ p) ≤ (h_α(L e) / (α - 1)) ∑' x, p x * (log(p(x - e) / p(x)))²`. -/
theorem discrete_renyi_le_of_log_lipschitz {α L : ℝ} (hα : 1 < α)
    {p : ℤ → ℝ} (hp_pos : ∀ x : ℤ, 0 < p x) (hp_summ : Summable p) (hp_sum : ∑' x : ℤ, p x = 1)
    {e : ℤ} (hLip : ∀ x : ℤ, |Real.log (p (x - e) / p x)| ≤ L * (e : ℝ)) :
    renyiDiv α (shift p e) p ≤
      (hAlpha α (L * (e : ℝ)) / (α - 1)) *
        ∑' x : ℤ, p x * (Real.log (p (x - e) / p x)) ^ 2 := by
  unfold renyiDiv shift
  have hmom := discrete_renyi_moment_le hα hp_pos hp_summ hp_sum hLip
  have hrpow_summ : Summable (fun x : ℤ => p x * (p (x - e) / p x) ^ α) := by
    apply Summable.of_nonneg_of_le
      (fun x => mul_nonneg (hp_pos x).le (Real.rpow_nonneg (div_pos (hp_pos _) (hp_pos _)).le α)) _
      (hp_summ.mul_left (Real.exp (α * (L * (e : ℝ)))))
    intro x
    have hle : (p (x - e) / p x) ^ α ≤ Real.exp (α * (L * (e : ℝ))) := by
      rw [Real.rpow_def_of_pos (div_pos (hp_pos _) (hp_pos _)), mul_comm]
      apply Real.exp_le_exp.mpr
      have hu : Real.log (p (x - e) / p x) ≤ L * (e : ℝ) := (le_abs_self _).trans (hLip x)
      nlinarith
    nlinarith [hp_pos x]
  have hmom_pos : 0 < ∑' x : ℤ, p x * (p (x - e) / p x) ^ α := by
    have h0 : 0 < p 0 * (p (0 - e) / p 0) ^ α :=
      mul_pos (hp_pos 0) (Real.rpow_pos_of_pos (div_pos (hp_pos _) (hp_pos _)) α)
    exact lt_of_lt_of_le h0
      (hrpow_summ.le_tsum 0 fun x _ => mul_nonneg (hp_pos x).le
        (Real.rpow_nonneg (div_pos (hp_pos _) (hp_pos _)).le α))
  have hlog_le : Real.log (∑' x : ℤ, p x * (p (x - e) / p x) ^ α) ≤
      hAlpha α (L * (e : ℝ)) * ∑' x : ℤ, p x * (Real.log (p (x - e) / p x)) ^ 2 := by
    have h := Real.log_le_sub_one_of_pos hmom_pos
    linarith
  have hα1 : 0 < α - 1 := by linarith
  calc (1 / (α - 1)) * Real.log (∑' x : ℤ, p x * (p (x - e) / p x) ^ α)
      ≤ (1 / (α - 1)) *
          (hAlpha α (L * (e : ℝ)) * ∑' x : ℤ, p x * (Real.log (p (x - e) / p x)) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (hAlpha α (L * (e : ℝ)) / (α - 1)) *
          ∑' x : ℤ, p x * (Real.log (p (x - e) / p x)) ^ 2 := by ring

/-! ### Continuous-Density Bridge with Mandatory `exp(L e)` Density-Ratio Factor -/

/-- Continuous Rényi divergence of order `α` on `ℝ`. -/
noncomputable def contRenyiDiv (α : ℝ) (p q : ℝ → ℝ) : ℝ :=
  (1 / (α - 1)) * Real.log (∫ x : ℝ, q x * (p x / q x) ^ α)

/-- **Theorem 5b-3 (Continuous Log-Ratio-Squared Bridge with Mandatory `exp(L e)` Factor)**:
For any positive `C¹` density `p : ℝ → ℝ` with uniform score bound `|p' x / p x| ≤ L` and `e > 0`,
`∫ p(x) (log(p(x - e) / p(x)))² dx ≤ exp(L e) · e² · ∫ (p'(x))² / p(x) dx`. -/
theorem cont_log_ratio_sq_le_exp_mul_fisher {L e : ℝ} (hL : 0 ≤ L) (he : 0 < e)
    {p p' : ℝ → ℝ}
    (hp_pos : ∀ x : ℝ, 0 < p x)
    (hderiv : ∀ x : ℝ, HasDerivAt p (p' x) x)
    (hcont' : Continuous p')
    (hLip : ∀ x : ℝ, |p' x / p x| ≤ L)
    (hp_int : Integrable p volume)
    (hI_int : Integrable (fun x => (p' x) ^ 2 / p x) volume) :
    ∫ x : ℝ, p x * (Real.log (p (x - e) / p x)) ^ 2 ≤
      Real.exp (L * e) * e ^ 2 * ∫ x : ℝ, (p' x) ^ 2 / p x := by
  have hcont : Continuous p := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hscore_cont : Continuous (fun x => p' x / p x) :=
    hcont'.div hcont (fun x => ne_of_gt (hp_pos x))
  have hlog_deriv : ∀ x : ℝ, HasDerivAt (fun t => Real.log (p t)) (p' x / p x) x :=
    fun x => (hderiv x).log (ne_of_gt (hp_pos x))
  -- Log-ratio density bound: for t ∈ [x - e, x], p(x) ≤ exp(L e) * p(t)
  have hdensity_ratio : ∀ x t : ℝ, x - e ≤ t → t ≤ x → p x ≤ Real.exp (L * e) * p t := by
    intro x t htx1 htx2
    have hftc : Real.log (p x) - Real.log (p t) = ∫ s in t..x, p' s / p s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hlog_deriv s) (hscore_cont.intervalIntegrable _ _)).symm
    have hlog_le : Real.log (p x) - Real.log (p t) ≤ L * e := by
      rw [hftc]
      calc ∫ s in t..x, p' s / p s
          ≤ ∫ _s in t..x, L :=
            intervalIntegral.integral_mono_on htx2 (hscore_cont.intervalIntegrable _ _)
              intervalIntegrable_const (fun s _ => (le_abs_self _).trans (hLip s))
        _ = (x - t) * L := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ e * L := mul_le_mul_of_nonneg_right (by linarith) hL
        _ = L * e := mul_comm _ _
    have hquot : Real.log (p x / p t) ≤ L * e := by
      rw [Real.log_div (ne_of_gt (hp_pos x)) (ne_of_gt (hp_pos t))]; exact hlog_le
    have hexp := (Real.log_le_iff_le_exp (div_pos (hp_pos x) (hp_pos t))).mp hquot
    exact (div_le_iff₀ (hp_pos t)).mp hexp
  -- Pointwise Cauchy-Schwarz on [x - e, x]:
  -- p(x) * (log(p(x-e)/p(x)))^2 ≤ e * exp(L e) * ∫_{s=0}^e (p'(x-s))^2 / p(x-s) ds
  have hpt : ∀ x : ℝ,
      p x * (Real.log (p (x - e) / p x)) ^ 2 ≤
        e * Real.exp (L * e) * ∫ s in (0 : ℝ)..e, (p' (x - s)) ^ 2 / p (x - s) := by
    intro x
    have hftc : Real.log (p (x - e) / p x) = -(∫ t in (x - e)..x, p' t / p t) := by
      rw [Real.log_div (ne_of_gt (hp_pos _)) (ne_of_gt (hp_pos _))]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hlog_deriv t) (hscore_cont.intervalIntegrable (x - e) x)
      linarith
    rw [hftc, neg_sq]
    set g : ℝ → ℝ := fun t => p' t / p t
    set I1 : ℝ := ∫ t in (x - e)..x, g t
    have hint_g : IntervalIntegrable g volume (x - e) x := hscore_cont.intervalIntegrable _ _
    have hint_g2 : IntervalIntegrable (fun t => g t ^ 2) volume (x - e) x :=
      (hscore_cont.pow 2).intervalIntegrable _ _
    -- Interval Cauchy-Schwarz: (∫_{x-e}^x g)^2 ≤ e * ∫_{x-e}^x g^2
    have hcs : I1 ^ 2 ≤ e * ∫ t in (x - e)..x, g t ^ 2 := by
      set c : ℝ := I1 / e
      have hnn : 0 ≤ ∫ t in (x - e)..x, (g t - c) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
      have hexp : ∫ t in (x - e)..x, (g t - c) ^ 2 =
          (∫ t in (x - e)..x, g t ^ 2) - 2 * c * I1 + c ^ 2 * e := by
        have heq : (fun t => (g t - c) ^ 2) = fun t => g t ^ 2 - (2 * c) * g t + c ^ 2 := by
          ext t; ring
        rw [heq, intervalIntegral.integral_add (hint_g2.sub (hint_g.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hint_g2 (hint_g.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        have hlen : x - (x - e) = e := by ring
        rw [hlen]
        ring
      rw [hexp] at hnn
      have hclear : 0 ≤ ((∫ t in (x - e)..x, g t ^ 2) - 2 * c * I1 + c ^ 2 * e) * e :=
        mul_nonneg hnn he.le
      have hid : ((∫ t in (x - e)..x, g t ^ 2) - 2 * c * I1 + c ^ 2 * e) * e =
          e * (∫ t in (x - e)..x, g t ^ 2) - I1 ^ 2 := by
        dsimp only [c]; field_simp [ne_of_gt he]; ring
      linarith
    -- Multiply by p(x) and bound p(x) ≤ exp(L e) * p(t) inside the integral
    have hmul : p x * I1 ^ 2 ≤ e * Real.exp (L * e) * ∫ t in (x - e)..x, (p' t) ^ 2 / p t := by
      calc p x * I1 ^ 2
          ≤ p x * (e * ∫ t in (x - e)..x, g t ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (hp_pos x).le
        _ = e * ∫ t in (x - e)..x, p x * g t ^ 2 := by
            rw [intervalIntegral.integral_const_mul]; ring
        _ ≤ e * ∫ t in (x - e)..x, Real.exp (L * e) * ((p' t) ^ 2 / p t) := by
            apply mul_le_mul_of_nonneg_left _ he.le
            apply intervalIntegral.integral_mono_on (by linarith)
              (hint_g2.const_mul (p x))
              (((hcont'.pow 2).div hcont fun t => ne_of_gt (hp_pos t)).intervalIntegrable _ _ |>.const_mul _)
            intro t ht
            have hrat := hdensity_ratio x t ht.1 ht.2
            have hterm : p t * g t ^ 2 = (p' t) ^ 2 / p t := by
              dsimp only [g]; field_simp [ne_of_gt (hp_pos t)]
            have hle := mul_le_mul_of_nonneg_right hrat (sq_nonneg (g t))
            change p x * g t ^ 2 ≤ Real.exp (L * e) * ((p' t) ^ 2 / p t)
            linarith [show Real.exp (L * e) * p t * g t ^ 2 = Real.exp (L * e) * ((p' t) ^ 2 / p t) by
              rw [mul_assoc, hterm]]
        _ = e * Real.exp (L * e) * ∫ t in (x - e)..x, (p' t) ^ 2 / p t := by
            rw [intervalIntegral.integral_const_mul]; ring
    -- Change variable s = x - t so ∫_{x-e}^x f(t) dt = ∫_0^e f(x - s) ds
    have hchg : ∫ t in (x - e)..x, (p' t) ^ 2 / p t =
        ∫ s in (0 : ℝ)..e, (p' (x - s)) ^ 2 / p (x - s) := by
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun t => (p' t) ^ 2 / p t) (a := (0 : ℝ)) (b := e) x
      simpa using h.symm
    rw [← hchg]
    exact hmul
  -- Integrate hpt over x ∈ ℝ and apply Fubini on ℝ × (0, e]
  set f : ℝ → ℝ := fun t => (p' t) ^ 2 / p t
  have hf_cont : Continuous f := (hcont'.pow 2).div hcont (fun t => ne_of_gt (hp_pos t))
  have hf_nn : ∀ t, 0 ≤ f t := fun t => div_nonneg (sq_nonneg _) (hp_pos t).le
  have hlhs_int : Integrable (fun x => p x * (Real.log (p (x - e) / p x)) ^ 2) volume := by
    have hlog_bound : ∀ x, |Real.log (p (x - e) / p x)| ≤ L * e := by
      intro x
      have h1 := hdensity_ratio x (x - e) le_rfl (by linarith)
      have hftc : Real.log (p x) - Real.log (p (x - e)) = ∫ s in (x - e)..x, p' s / p s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hlog_deriv s) (hscore_cont.intervalIntegrable _ _)).symm
      rw [Real.log_div (ne_of_gt (hp_pos _)) (ne_of_gt (hp_pos _))]
      have habs : |∫ s in (x - e)..x, p' s / p s| ≤ L * e := by
        calc |∫ s in (x - e)..x, p' s / p s|
            ≤ ∫ s in (x - e)..x, |p' s / p s| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ ≤ ∫ _s in (x - e)..x, L :=
              intervalIntegral.integral_mono_on (by linarith)
                (hscore_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
                (fun s _ => hLip s)
          _ = L * e := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← abs_neg, neg_sub, hftc]
      exact habs
    have hcont_lhs : Continuous (fun x => p x * (Real.log (p (x - e) / p x)) ^ 2) :=
      hcont.mul (((hcont.comp (continuous_id.sub continuous_const)).div hcont
        (fun x => ne_of_gt (hp_pos x))).log (fun x => ne_of_gt (div_pos (hp_pos _) (hp_pos _))) |>.pow 2)
    refine Integrable.mono' (hp_int.const_mul ((L * e) ^ 2)) hcont_lhs.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hp_pos x).le (sq_nonneg _))]
    have hsq : (Real.log (p (x - e) / p x)) ^ 2 ≤ (L * e) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hlog_bound x) 2
    nlinarith [hp_pos x]
  -- Fubini on volume.prod (volume.restrict (Set.Ioc 0 e))
  have hprod_int : Integrable (fun q : ℝ × ℝ => f (q.1 - q.2))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) e))) := by
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ => f (q.1 - q.2))
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) e))) :=
      (hf_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    constructor
    · filter_upwards with s
      exact hI_int.comp_sub_right s
    · have hnorm_const : ∀ s : ℝ, ∫ x : ℝ, ‖f (x - s)‖ = ∫ x : ℝ, f x := by
        intro s
        simp_rw [Real.norm_of_nonneg (hf_nn _)]
        exact MeasureTheory.integral_sub_right_eq_self f s
      simp_rw [hnorm_const]
      exact integrableOn_const (by simp [Real.volume_Ioc])
  have hfubini :
      ∫ x : ℝ, (∫ s in (0 : ℝ)..e, f (x - s)) = e * ∫ x : ℝ, f x := by
    have heq1 : ∀ x : ℝ, (∫ s in (0 : ℝ)..e, f (x - s)) =
        ∫ s in Set.Ioc (0 : ℝ) e, f (x - s) := fun x =>
      intervalIntegral.integral_of_le he.le
    simp_rw [heq1]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    have hshift : ∀ s : ℝ, ∫ x : ℝ, f (x - s) = ∫ x : ℝ, f x := fun s =>
      MeasureTheory.integral_sub_right_eq_self f s
    simp_rw [hshift]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ e - 0), smul_eq_mul, sub_zero]
  have hrhs_int : Integrable (fun x : ℝ => e * Real.exp (L * e) * ∫ s in (0 : ℝ)..e, f (x - s)) volume := by
    have h1 : Integrable (fun x : ℝ => ∫ s in Set.Ioc (0 : ℝ) e, f (x - s)) volume :=
      hprod_int.integral_prod_left
    have h2 : Integrable (fun x : ℝ => ∫ s in (0 : ℝ)..e, f (x - s)) volume := by
      have heq1 : (fun x : ℝ => ∫ s in Set.Ioc (0 : ℝ) e, f (x - s)) =
          fun x => ∫ s in (0 : ℝ)..e, f (x - s) := by
        ext x; exact (intervalIntegral.integral_of_le he.le).symm
      rwa [heq1] at h1
    exact h2.const_mul _
  calc ∫ x : ℝ, p x * (Real.log (p (x - e) / p x)) ^ 2
      ≤ ∫ x : ℝ, (e * Real.exp (L * e) * ∫ s in (0 : ℝ)..e, f (x - s)) :=
        integral_mono hlhs_int hrhs_int hpt
    _ = e * Real.exp (L * e) * ∫ x : ℝ, ∫ s in (0 : ℝ)..e, f (x - s) :=
        integral_const_mul _ _
    _ = e * Real.exp (L * e) * (e * ∫ x : ℝ, f x) := by rw [hfubini]
    _ = Real.exp (L * e) * e ^ 2 * ∫ x : ℝ, f x := by ring

/-- **Theorem 5b-4 (Non-Asymptotic Continuous Rényi `D_α` Upper Bound)**:
For any `α > 1`, `L ≥ 0`, `e > 0`, and positive `C¹` `L`-log-Lipschitz probability density `p`,
`D_α(shift p e ‖ p) ≤ (h_α(L e) / (α - 1)) · exp(L e) · e² · I(p)`. -/
theorem cont_renyi_le_of_log_lipschitz {α L e : ℝ} (hα : 1 < α) (hL : 0 ≤ L) (he : 0 < e)
    {p p' : ℝ → ℝ}
    (hp_pos : ∀ x : ℝ, 0 < p x)
    (hderiv : ∀ x : ℝ, HasDerivAt p (p' x) x)
    (hcont' : Continuous p')
    (hLip : ∀ x : ℝ, |p' x / p x| ≤ L)
    (hp_int : Integrable p volume)
    (hp_norm : ∫ x : ℝ, p x = 1)
    (hI_int : Integrable (fun x => (p' x) ^ 2 / p x) volume) :
    contRenyiDiv α (shift p e) p ≤
      (hAlpha α (L * e) / (α - 1)) * Real.exp (L * e) * e ^ 2 *
        ∫ x : ℝ, (p' x) ^ 2 / p x := by
  have hcont : Continuous p := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hscore_cont : Continuous (fun x => p' x / p x) :=
    hcont'.div hcont (fun x => ne_of_gt (hp_pos x))
  have hlog_deriv : ∀ x : ℝ, HasDerivAt (fun t => Real.log (p t)) (p' x / p x) x :=
    fun x => (hderiv x).log (ne_of_gt (hp_pos x))
  have hlog_bound : ∀ x : ℝ, |Real.log (p (x - e) / p x)| ≤ L * e := by
    intro x
    have hftc : Real.log (p x) - Real.log (p (x - e)) = ∫ s in (x - e)..x, p' s / p s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hlog_deriv s) (hscore_cont.intervalIntegrable _ _)).symm
    rw [Real.log_div (ne_of_gt (hp_pos _)) (ne_of_gt (hp_pos _)), ← abs_neg, neg_sub, hftc]
    calc |∫ s in (x - e)..x, p' s / p s|
        ≤ ∫ s in (x - e)..x, |p' s / p s| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _s in (x - e)..x, L :=
          intervalIntegral.integral_mono_on (by linarith)
            (hscore_cont.abs.intervalIntegrable _ _) intervalIntegrable_const
            (fun s _ => hLip s)
      _ = L * e := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hshift_int : Integrable (fun x => p (x - e)) volume := hp_int.comp_sub_right e
  have hshift_norm : ∫ x : ℝ, p (x - e) = 1 := by
    rw [MeasureTheory.integral_sub_right_eq_self p e, hp_norm]
  have hlog_int : Integrable (fun x => p x * (Real.log (p (x - e) / p x)) ^ 2) volume := by
    have hcont_lhs : Continuous (fun x => p x * (Real.log (p (x - e) / p x)) ^ 2) :=
      hcont.mul (((hcont.comp (continuous_id.sub continuous_const)).div hcont
        (fun x => ne_of_gt (hp_pos x))).log (fun x => ne_of_gt (div_pos (hp_pos _) (hp_pos _))) |>.pow 2)
    refine Integrable.mono' (hp_int.const_mul ((L * e) ^ 2)) hcont_lhs.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hp_pos x).le (sq_nonneg _))]
    have hsq : (Real.log (p (x - e) / p x)) ^ 2 ≤ (L * e) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hlog_bound x) 2
    nlinarith [hp_pos x]
  have hrpow_cont : Continuous (fun x => p x * (p (x - e) / p x) ^ α) :=
    hcont.mul (((hcont.comp (continuous_id.sub continuous_const)).div hcont
      (fun x => ne_of_gt (hp_pos x))).rpow_const fun x => Or.inl (ne_of_gt (div_pos (hp_pos _) (hp_pos _))))
  have hrpow_int : Integrable (fun x => p x * (p (x - e) / p x) ^ α) volume := by
    refine Integrable.mono' (hp_int.const_mul (Real.exp (α * (L * e)))) hrpow_cont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hp_pos x).le
      (Real.rpow_nonneg (div_pos (hp_pos _) (hp_pos _)).le α))]
    have hle : (p (x - e) / p x) ^ α ≤ Real.exp (α * (L * e)) := by
      rw [Real.rpow_def_of_pos (div_pos (hp_pos _) (hp_pos _)), mul_comm]
      apply Real.exp_le_exp.mpr
      have hu : Real.log (p (x - e) / p x) ≤ L * e := (le_abs_self _).trans (hlog_bound x)
      nlinarith
    nlinarith [hp_pos x]
  have hpt : ∀ x : ℝ,
      p x * (p (x - e) / p x) ^ α ≤
        p x + α * (p (x - e) - p x) +
          hAlpha α (L * e) * (p x * (Real.log (p (x - e) / p x)) ^ 2) := by
    intro x
    have hpos : 0 < p (x - e) / p x := div_pos (hp_pos _) (hp_pos _)
    have hexp := rpow_eq_linear_add_hAlpha (α := α) hpos
    have hmono : hAlpha α (Real.log (p (x - e) / p x)) ≤ hAlpha α (L * e) :=
      hAlpha_mono hα ((le_abs_self _).trans (hlog_bound x))
    have hpx_ne : p x ≠ 0 := ne_of_gt (hp_pos x)
    have hlin : p x * (1 + α * (p (x - e) / p x - 1)) = p x + α * (p (x - e) - p x) := by
      field_simp [hpx_ne]
    have h1 : p x * (p (x - e) / p x) ^ α =
        p x + α * (p (x - e) - p x) +
          hAlpha α (Real.log (p (x - e) / p x)) * (p x * (Real.log (p (x - e) / p x)) ^ 2) := by
      rw [hexp]; linarith
    have h2 : hAlpha α (Real.log (p (x - e) / p x)) * (p x * (Real.log (p (x - e) / p x)) ^ 2) ≤
        hAlpha α (L * e) * (p x * (Real.log (p (x - e) / p x)) ^ 2) :=
      mul_le_mul_of_nonneg_right hmono (mul_nonneg (hp_pos x).le (sq_nonneg _))
    linarith
  have hrhs_int : Integrable (fun x =>
      p x + α * (p (x - e) - p x) +
        hAlpha α (L * e) * (p x * (Real.log (p (x - e) / p x)) ^ 2)) volume :=
    (hp_int.add ((hshift_int.sub hp_int).const_mul α)).add (hlog_int.const_mul _)
  have hmom : ∫ x : ℝ, p x * (p (x - e) / p x) ^ α ≤
      1 + hAlpha α (L * e) * ∫ x : ℝ, p x * (Real.log (p (x - e) / p x)) ^ 2 := by
    calc ∫ x : ℝ, p x * (p (x - e) / p x) ^ α
        ≤ ∫ x : ℝ, (p x + α * (p (x - e) - p x) +
            hAlpha α (L * e) * (p x * (Real.log (p (x - e) / p x)) ^ 2)) :=
          integral_mono hrpow_int hrhs_int hpt
      _ = (∫ x : ℝ, p x) + α * ((∫ x : ℝ, p (x - e)) - (∫ x : ℝ, p x)) +
            hAlpha α (L * e) * (∫ x : ℝ, p x * (Real.log (p (x - e) / p x)) ^ 2) := by
          have hi2 : Integrable (fun x => α * (p (x - e) - p x)) volume :=
            (hshift_int.sub hp_int).const_mul α
          have hi12 : Integrable (fun x => p x + α * (p (x - e) - p x)) volume :=
            hp_int.add hi2
          have hi3 : Integrable (fun x => hAlpha α (L * e) * (p x * (Real.log (p (x - e) / p x)) ^ 2)) volume :=
            hlog_int.const_mul _
          rw [integral_add hi12 hi3,
            integral_add hp_int hi2,
            integral_const_mul, integral_const_mul, integral_sub hshift_int hp_int]
      _ = 1 + hAlpha α (L * e) * ∫ x : ℝ, p x * (Real.log (p (x - e) / p x)) ^ 2 := by
          rw [hp_norm, hshift_norm]; ring
  have hmom_pos : 0 < ∫ x : ℝ, p x * (p (x - e) / p x) ^ α := by
    have hlow : ∀ x : ℝ, Real.exp (-(α * (L * e))) * p x ≤ p x * (p (x - e) / p x) ^ α := by
      intro x
      have hge : Real.exp (-(α * (L * e))) ≤ (p (x - e) / p x) ^ α := by
        rw [Real.rpow_def_of_pos (div_pos (hp_pos _) (hp_pos _)), mul_comm]
        apply Real.exp_le_exp.mpr
        have hu : -(L * e) ≤ Real.log (p (x - e) / p x) := (abs_le.mp (hlog_bound x)).1
        nlinarith
      nlinarith [hp_pos x]
    have hle := integral_mono (hp_int.const_mul (Real.exp (-(α * (L * e))))) hrpow_int hlow
    rw [integral_const_mul, hp_norm, mul_one] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hbridge := cont_log_ratio_sq_le_exp_mul_fisher hL he hp_pos hderiv hcont' hLip hp_int hI_int
  unfold contRenyiDiv shift
  have hlog_le : Real.log (∫ x : ℝ, p x * (p (x - e) / p x) ^ α) ≤
      hAlpha α (L * e) * (Real.exp (L * e) * e ^ 2 * ∫ x : ℝ, (p' x) ^ 2 / p x) := by
    have h1 := Real.log_le_sub_one_of_pos hmom_pos
    have h2 := mul_le_mul_of_nonneg_left hbridge (hAlpha_nonneg hα (L * e))
    linarith
  have hα1 : 0 < α - 1 := by linarith
  calc (1 / (α - 1)) * Real.log (∫ x : ℝ, p x * (p (x - e) / p x) ^ α)
      ≤ (1 / (α - 1)) *
          (hAlpha α (L * e) * (Real.exp (L * e) * e ^ 2 * ∫ x : ℝ, (p' x) ^ 2 / p x)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (hAlpha α (L * e) / (α - 1)) * Real.exp (L * e) * e ^ 2 *
          ∫ x : ℝ, (p' x) ^ 2 / p x := by ring

/-! ### Theorem 5c: Finite-Sample Discrete Rényi–Hellinger Inequality & Tail-Constrained Lower Bound -/

/-- Helper: Hellinger affinity summand `√(P x * Q x)` is summable whenever `P, Q ≥ 0` are summable. -/
lemma summable_sqrt_mul_of_summable {P Q : ℤ → ℝ}
    (hP_nn : ∀ x, 0 ≤ P x) (hQ_nn : ∀ x, 0 ≤ Q x)
    (hP_summ : Summable P) (hQ_summ : Summable Q) :
    Summable (fun x : ℤ => Real.sqrt (P x * Q x)) := by
  apply Summable.of_nonneg_of_le (fun x => Real.sqrt_nonneg _) _
    ((hP_summ.add hQ_summ).mul_left (1 / 2 : ℝ))
  intro x
  have hsq : 0 ≤ (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt (hP_nn x), Real.sq_sqrt (hQ_nn x), mul_assoc, ← Real.sqrt_mul (hP_nn x)] at hsq
  linarith

/-- **Finite-Sample Rényi–Hellinger Log-Affinity Inequality**:
For EVERY `α > 1` and ANY two PMFs `P, Q : ℤ → ℝ` (`∑' P = 1`, `supp(P) ⊆ supp(Q)`),
the 3-line weighted-AM-GM / Hölder proof with `r = 2α - 1` and `s = (2α - 1)/(2α - 2)` yields
`-2 log A(P, Q) ≤ D_α(P ‖ Q)`. -/
theorem renyiDiv_ge_neg_two_log_affinity {α : ℝ} (hα : 1 < α)
    {P Q : ℤ → ℝ}
    (hP_nn : ∀ x, 0 ≤ P x) (hQ_nn : ∀ x, 0 ≤ Q x)
    (hP_summ : Summable P) (hQ_summ : Summable Q)
    (hP_sum : ∑' x : ℤ, P x = 1)
    (hsupp : ∀ x, Q x = 0 → P x = 0)
    (hR_summ : Summable (fun x : ℤ => Q x * (P x / Q x) ^ α)) :
    -2 * Real.log (hellingerAff P Q) ≤ renyiDiv α P Q := by
  have hA_summ : Summable (fun x : ℤ => Real.sqrt (P x * Q x)) :=
    summable_sqrt_mul_of_summable hP_nn hQ_nn hP_summ hQ_summ
  -- Witness x₀ with P x₀ > 0 and Q x₀ > 0 so both R_α > 0 and A > 0
  have hex : ∃ x₀ : ℤ, 0 < P x₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ x : ℤ, P x = 0 := fun x => le_antisymm (hall x) (hP_nn x)
    have hsum0 : ∑' x : ℤ, P x = 0 := by simp [hzero]
    linarith
  obtain ⟨x₀, hx₀P⟩ := hex
  have hx₀Q : 0 < Q x₀ := lt_of_le_of_ne (hQ_nn x₀) fun h => by
    have := hsupp x₀ h.symm; linarith
  set R : ℝ := ∑' x : ℤ, Q x * (P x / Q x) ^ α
  set A : ℝ := hellingerAff P Q
  have hR_nn : ∀ x : ℤ, 0 ≤ Q x * (P x / Q x) ^ α := fun x =>
    mul_nonneg (hQ_nn x) (Real.rpow_nonneg (div_nonneg (hP_nn x) (hQ_nn x)) α)
  have hR_pos : 0 < R := lt_of_lt_of_le
    (mul_pos hx₀Q (Real.rpow_pos_of_pos (div_pos hx₀P hx₀Q) α))
    (hR_summ.le_tsum x₀ fun x _ => hR_nn x)
  have hA_pos : 0 < A := lt_of_lt_of_le
    (Real.sqrt_pos.mpr (mul_pos hx₀P hx₀Q))
    (hA_summ.le_tsum x₀ fun x _ => Real.sqrt_nonneg _)
  -- Weights w₁ = 1 / (2α - 1), w₂ = (2α - 2) / (2α - 1), w₁ + w₂ = 1
  have h2α1_pos : 0 < 2 * α - 1 := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  set w₁ : ℝ := 1 / (2 * α - 1)
  set w₂ : ℝ := (2 * α - 2) / (2 * α - 1)
  have hw₁_pos : 0 < w₁ := by positivity
  have hw₂_pos : 0 < w₂ := by dsimp only [w₂]; exact div_pos (by linarith) h2α1_pos
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]; field_simp [ne_of_gt h2α1_pos]; ring
  -- Pointwise Hölder identity: P x = (Q x * (P x / Q x)^α)^w₁ * (√(P x * Q x))^w₂
  have hpt_id : ∀ x : ℤ,
      P x = (Q x * (P x / Q x) ^ α) ^ w₁ * (Real.sqrt (P x * Q x)) ^ w₂ := by
    intro x
    by_cases hPx : P x = 0
    · rw [hPx, zero_div, Real.zero_rpow (by linarith : α ≠ 0), mul_zero,
        Real.zero_rpow (ne_of_gt hw₁_pos), zero_mul]
    · have hPx_pos : 0 < P x := lt_of_le_of_ne (hP_nn x) (Ne.symm hPx)
      have hQx_pos : 0 < Q x := lt_of_le_of_ne (hQ_nn x) fun h => hPx (hsupp x h.symm)
      have hterm1 : Q x * (P x / Q x) ^ α = P x ^ α * Q x ^ (1 - α) := by
        rw [Real.div_rpow hPx_pos.le hQx_pos.le,
          Real.rpow_sub hQx_pos, Real.rpow_one, div_eq_mul_inv, div_eq_mul_inv]
        ring
      have hterm2 : Real.sqrt (P x * Q x) = P x ^ (1 / 2 : ℝ) * Q x ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow hPx_pos.le hQx_pos.le]
      rw [hterm1, hterm2,
        Real.mul_rpow (Real.rpow_nonneg hPx_pos.le _) (Real.rpow_nonneg hQx_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hPx_pos.le _) (Real.rpow_nonneg hQx_pos.le _),
        ← Real.rpow_mul hPx_pos.le, ← Real.rpow_mul hQx_pos.le,
        ← Real.rpow_mul hPx_pos.le, ← Real.rpow_mul hQx_pos.le]
      have hrearr :
          P x ^ (α * w₁) * Q x ^ ((1 - α) * w₁) * (P x ^ ((1 / 2 : ℝ) * w₂) * Q x ^ ((1 / 2 : ℝ) * w₂)) =
            (P x ^ (α * w₁) * P x ^ ((1 / 2 : ℝ) * w₂)) *
              (Q x ^ ((1 - α) * w₁) * Q x ^ ((1 / 2 : ℝ) * w₂)) := by ring
      rw [hrearr, ← Real.rpow_add hPx_pos, ← Real.rpow_add hQx_pos]
      have hexpP : α * w₁ + (1 / 2 : ℝ) * w₂ = 1 := by
        dsimp only [w₁, w₂]
        have hne : 2 * α - 1 ≠ 0 := ne_of_gt h2α1_pos
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hne]
        ring
      have hexpQ : (1 - α) * w₁ + (1 / 2 : ℝ) * w₂ = 0 := by
        dsimp only [w₁, w₂]
        have hne : 2 * α - 1 ≠ 0 := ne_of_gt h2α1_pos
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff]
        left; ring
      rw [hexpP, hexpQ, Real.rpow_one, Real.rpow_zero, mul_one]
  -- Weighted AM-GM on normalized terms: P x / (R^w₁ * A^w₂) ≤ w₁ * (termR / R) + w₂ * (termA / A)
  have hden_pos : 0 < R ^ w₁ * A ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hR_pos w₁) (Real.rpow_pos_of_pos hA_pos w₂)
  have hpt_le : ∀ x : ℤ,
      P x / (R ^ w₁ * A ^ w₂) ≤
        w₁ * ((Q x * (P x / Q x) ^ α) / R) + w₂ * (Real.sqrt (P x * Q x) / A) := by
    intro x
    have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
      (div_nonneg (hR_nn x) hR_pos.le) (div_nonneg (Real.sqrt_nonneg (P x * Q x)) hA_pos.le) hw_sum
    have hlhs : ((Q x * (P x / Q x) ^ α) / R) ^ w₁ * (Real.sqrt (P x * Q x) / A) ^ w₂ =
        P x / (R ^ w₁ * A ^ w₂) := by
      rw [Real.div_rpow (hR_nn x) hR_pos.le, Real.div_rpow (Real.sqrt_nonneg _) hA_pos.le,
        div_mul_div_comm, ← hpt_id x]
    rwa [hlhs] at hgm
  have hrhs_summ : Summable (fun x : ℤ =>
      w₁ * ((Q x * (P x / Q x) ^ α) / R) + w₂ * (Real.sqrt (P x * Q x) / A)) :=
    ((hR_summ.div_const R).mul_left w₁).add ((hA_summ.div_const A).mul_left w₂)
  have htsum_le := (hP_summ.div_const (R ^ w₁ * A ^ w₂)).tsum_le_tsum hpt_le hrhs_summ
  rw [tsum_div_const, hP_sum,
    Summable.tsum_add ((hR_summ.div_const R).mul_left w₁) ((hA_summ.div_const A).mul_left w₂),
    tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const] at htsum_le
  have hR_div : (∑' x : ℤ, Q x * (P x / Q x) ^ α) / R = 1 := div_self (ne_of_gt hR_pos)
  have hA_div : (∑' x : ℤ, Real.sqrt (P x * Q x)) / A = 1 := div_self (ne_of_gt hA_pos)
  rw [hR_div, hA_div, mul_one, mul_one, hw_sum] at htsum_le
  have hprod_ge : 1 ≤ R ^ w₁ * A ^ w₂ := (div_le_one hden_pos).mp htsum_le
  have hlog : 0 ≤ Real.log (R ^ w₁ * A ^ w₂) := by
    rw [← Real.log_one]
    exact Real.log_le_log (by norm_num) hprod_ge
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hR_pos w₁))
      (ne_of_gt (Real.rpow_pos_of_pos hA_pos w₂)),
    Real.log_rpow hR_pos, Real.log_rpow hA_pos] at hlog
  -- Multiply by (2α - 1) / (α - 1) > 0
  have hscale : 0 ≤ ((2 * α - 1) / (α - 1)) * (w₁ * Real.log R + w₂ * Real.log A) :=
    mul_nonneg (div_nonneg h2α1_pos.le hα1_pos.le) hlog
  have hident : ((2 * α - 1) / (α - 1)) * (w₁ * Real.log R + w₂ * Real.log A) =
      (1 / (α - 1)) * Real.log R + 2 * Real.log A := by
    dsimp only [w₁, w₂]
    field_simp [ne_of_gt h2α1_pos, ne_of_gt hα1_pos]
  rw [hident] at hscale
  unfold renyiDiv
  change -2 * Real.log A ≤ (1 / (α - 1)) * Real.log R
  linarith

/-- **Finite-Sample Rényi–Hellinger Inequality**:
For EVERY `α > 1` and ANY two PMFs `P, Q : ℤ → ℝ` (`∑' P = 1`, `supp(P) ⊆ supp(Q)`),
`2 H²(P, Q) ≤ D_α(P ‖ Q)`. -/
theorem renyiDiv_ge_two_mul_hellingerSq {α : ℝ} (hα : 1 < α)
    {P Q : ℤ → ℝ}
    (hP_nn : ∀ x, 0 ≤ P x) (hQ_nn : ∀ x, 0 ≤ Q x)
    (hP_summ : Summable P) (hQ_summ : Summable Q)
    (hP_sum : ∑' x : ℤ, P x = 1)
    (hsupp : ∀ x, Q x = 0 → P x = 0)
    (hR_summ : Summable (fun x : ℤ => Q x * (P x / Q x) ^ α)) :
    2 * hellingerSq P Q ≤ renyiDiv α P Q := by
  have hlog := renyiDiv_ge_neg_two_log_affinity hα hP_nn hQ_nn hP_summ hQ_summ hP_sum hsupp hR_summ
  have hA_summ : Summable (fun x : ℤ => Real.sqrt (P x * Q x)) :=
    summable_sqrt_mul_of_summable hP_nn hQ_nn hP_summ hQ_summ
  have hex : ∃ x₀ : ℤ, 0 < P x₀ := by
    by_contra hall; push Not at hall
    have hzero : ∀ x : ℤ, P x = 0 := fun x => le_antisymm (hall x) (hP_nn x)
    have hsum0 : ∑' x : ℤ, P x = 0 := by simp [hzero]
    linarith
  obtain ⟨x₀, hx₀P⟩ := hex
  have hx₀Q : 0 < Q x₀ := lt_of_le_of_ne (hQ_nn x₀) fun h => by
    have := hsupp x₀ h.symm; linarith
  have hA_pos : 0 < hellingerAff P Q := lt_of_lt_of_le
    (Real.sqrt_pos.mpr (mul_pos hx₀P hx₀Q))
    (hA_summ.le_tsum x₀ fun x _ => Real.sqrt_nonneg _)
  have hlog_le := Real.log_le_sub_one_of_pos hA_pos
  unfold hellingerSq
  linarith

/-- **Finite-Sample Tail-Constrained Hellinger Affinity Upper Bound on `ℤ`**:
For ANY PMF `p : ℤ → ℝ` (`∑' p = 1`) whose tail outside `[-M, M]` has total mass `≤ δ`,
combining the 1D Dirichlet path eigenfunction (`pathEig1D_eigen_le` from Theorem A) on `[-M, M]`
with weighted AM-GM on the tail gives
`A(shift p B, p) ≤ cos(π / (L_max(M, B) + 1)) + 2 √δ`. -/
theorem tail_constrained_hellingerAff_le {M B : ℕ} (hB : 1 ≤ B) {δ : ℝ}
    {p : ℤ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_summ : Summable p) (hp_sum : ∑' x : ℤ, p x = 1)
    (htail : 1 - ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), p x ≤ δ) :
    hellingerAff (shift p (B : ℤ)) p ≤
      Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1)) + 2 * Real.sqrt δ := by
  set I_M := Finset.Icc (-(M : ℤ)) (M : ℤ)
  set c : ℝ := Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1))
  have hshift_summ : Summable (fun x : ℤ => p (x - (B : ℤ))) := by
    change Summable (p ∘ (Equiv.subRight (B : ℤ)))
    exact (Equiv.subRight (B : ℤ)).summable_iff.mpr hp_summ
  have hshift_sum : ∑' x : ℤ, p (x - (B : ℤ)) = 1 := by
    change ∑' x : ℤ, p ((Equiv.subRight (B : ℤ)) x) = 1
    rw [Equiv.tsum_eq (Equiv.subRight (B : ℤ)) p, hp_sum]
  have hA_summ : Summable (fun x : ℤ => Real.sqrt (p (x - (B : ℤ)) * p x)) :=
    summable_sqrt_mul_of_summable (fun x => hp_nn _) hp_nn hshift_summ hp_summ
  -- Define core, tail1 (x ∉ I_M), tail2 (x - B ∉ I_M)
  let fCore : ℤ → ℝ := fun x =>
    if x ∈ I_M ∧ x - (B : ℤ) ∈ I_M then Real.sqrt (p (x - (B : ℤ)) * p x) else 0
  let fT1 : ℤ → ℝ := fun x =>
    if x ∉ I_M then Real.sqrt (p (x - (B : ℤ)) * p x) else 0
  let fT2 : ℤ → ℝ := fun x =>
    if x - (B : ℤ) ∉ I_M then Real.sqrt (p (x - (B : ℤ)) * p x) else 0
  have hfCore_summ : Summable fCore :=
    Summable.of_nonneg_of_le (fun x => by dsimp only [fCore]; by_cases h : x ∈ I_M ∧ x - (B : ℤ) ∈ I_M <;> simp [h])
      (fun x => by dsimp only [fCore]; by_cases h : x ∈ I_M ∧ x - (B : ℤ) ∈ I_M <;> simp [h]) hA_summ
  have hfT1_summ : Summable fT1 :=
    Summable.of_nonneg_of_le (fun x => by dsimp only [fT1]; by_cases h : x ∈ I_M <;> simp [h])
      (fun x => by dsimp only [fT1]; by_cases h : x ∈ I_M <;> simp [h]) hA_summ
  have hfT2_summ : Summable fT2 :=
    Summable.of_nonneg_of_le (fun x => by dsimp only [fT2]; by_cases h : x - (B : ℤ) ∈ I_M <;> simp [h])
      (fun x => by dsimp only [fT2]; by_cases h : x - (B : ℤ) ∈ I_M <;> simp [h]) hA_summ
  have hsplit_pt : ∀ x : ℤ,
      Real.sqrt (p (x - (B : ℤ)) * p x) ≤ fCore x + fT1 x + fT2 x := by
    intro x
    dsimp only [fCore, fT1, fT2]
    have hnn := Real.sqrt_nonneg (p (x - (B : ℤ)) * p x)
    by_cases h1 : x ∈ I_M <;> by_cases h2 : x - (B : ℤ) ∈ I_M <;> simp [h1, h2, hnn]
  have hsplit_tsum : hellingerAff (shift p (B : ℤ)) p ≤
      (∑' x : ℤ, fCore x) + (∑' x : ℤ, fT1 x) + (∑' x : ℤ, fT2 x) := by
    unfold hellingerAff shift
    calc ∑' x : ℤ, Real.sqrt (p (x - (B : ℤ)) * p x)
        ≤ ∑' x : ℤ, (fCore x + fT1 x + fT2 x) :=
          hA_summ.tsum_le_tsum hsplit_pt ((hfCore_summ.add hfT1_summ).add hfT2_summ)
      _ = (∑' x : ℤ, fCore x) + (∑' x : ℤ, fT1 x) + (∑' x : ℤ, fT2 x) := by
          rw [Summable.tsum_add (hfCore_summ.add hfT1_summ) hfT2_summ,
            Summable.tsum_add hfCore_summ hfT1_summ]
  -- 1. Core bound via 1D Dirichlet path eigenfunction V_B (Theorem A)
  have hcore_le : ∑' x : ℤ, fCore x ≤ c := by
    have htsum_fin : ∑' x : ℤ, fCore x = ∑ x ∈ I_M, fCore x := by
      apply tsum_eq_sum
      intro x hx
      dsimp only [fCore]
      simp [hx]
    rw [htsum_fin]
    have h2core : 2 * ∑ x ∈ I_M, fCore x ≤ 2 * c * ∑ x ∈ I_M, p x := by
      rw [Finset.mul_sum]
      have hpt : ∀ x ∈ I_M,
          2 * fCore x ≤
            (if -(M : ℤ) ≤ x - (B : ℤ) then
                (pathEig1D M B (x - (B : ℤ)) / pathEig1D M B x) * p x else 0) +
              (if x - (B : ℤ) ∈ I_M then
                (pathEig1D M B x / pathEig1D M B (x - (B : ℤ))) * p (x - (B : ℤ)) else 0) := by
        intro x hx
        have hx' := Finset.mem_Icc.mp hx
        dsimp only [fCore]
        by_cases hxb : x - (B : ℤ) ∈ I_M
        · have hxb' := Finset.mem_Icc.mp hxb
          simp only [hx, hxb, and_self, hxb'.1, ↓reduceIte]
          have hcomm : p (x - (B : ℤ)) * p x = p x * p (x - (B : ℤ)) := mul_comm _ _
          rw [hcomm]
          exact two_mul_sqrt_mul_le_weighted_am_gm (hp_nn x) (hp_nn (x - (B : ℤ)))
            (pathEig1D_pos hB hx'.1 hx'.2) (pathEig1D_pos hB hxb'.1 hxb'.2)
        · simp only [hx, hxb, and_false, ↓reduceIte, mul_zero, add_zero]
          split_ifs with hge
          · exact mul_nonneg (div_nonneg
              (pathEig1D_nonneg hB hge (by omega))
              (pathEig1D_nonneg hB hx'.1 hx'.2)) (hp_nn x)
          · exact le_rfl
      calc ∑ x ∈ I_M, 2 * fCore x
          ≤ ∑ x ∈ I_M,
              ((if -(M : ℤ) ≤ x - (B : ℤ) then
                  (pathEig1D M B (x - (B : ℤ)) / pathEig1D M B x) * p x else 0) +
                (if x - (B : ℤ) ∈ I_M then
                  (pathEig1D M B x / pathEig1D M B (x - (B : ℤ))) * p (x - (B : ℤ)) else 0)) :=
            Finset.sum_le_sum hpt
        _ = (∑ x ∈ I_M, if -(M : ℤ) ≤ x - (B : ℤ) then
                (pathEig1D M B (x - (B : ℤ)) / pathEig1D M B x) * p x else 0) +
              (∑ x ∈ I_M, if x - (B : ℤ) ∈ I_M then
                (pathEig1D M B x / pathEig1D M B (x - (B : ℤ))) * p (x - (B : ℤ)) else 0) :=
            Finset.sum_add_distrib
        _ = (∑ x ∈ I_M, if -(M : ℤ) ≤ x - (B : ℤ) then
                (pathEig1D M B (x - (B : ℤ)) / pathEig1D M B x) * p x else 0) +
              (∑ y ∈ I_M, if y + (B : ℤ) ≤ (M : ℤ) then
                (pathEig1D M B (y + (B : ℤ)) / pathEig1D M B y) * p y else 0) := by
            congr 1
            rw [← Finset.sum_filter]
            have hbij : ∑ x ∈ I_M.filter (fun x => x - (B : ℤ) ∈ I_M),
                (pathEig1D M B x / pathEig1D M B (x - (B : ℤ))) * p (x - (B : ℤ)) =
                ∑ y ∈ I_M.filter (fun y => y + (B : ℤ) ∈ I_M),
                (pathEig1D M B (y + (B : ℤ)) / pathEig1D M B y) * p y := by
              refine Finset.sum_nbij (fun x => x - (B : ℤ)) ?_ ?_ ?_ ?_
              · intro x hx; simp only [Finset.mem_filter] at hx ⊢
                exact ⟨hx.2, by simpa using hx.1⟩
              · intro x₁ _ x₂ _ h; have h' : x₁ - (B : ℤ) = x₂ - (B : ℤ) := h; omega
              · intro y hy; simp only [Finset.mem_coe, Finset.mem_filter] at hy
                exact ⟨y + (B : ℤ), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy.2, by simpa using hy.1⟩),
                  by change y + (B : ℤ) - (B : ℤ) = y; omega⟩
              · intro x _; rw [sub_add_cancel]
            rw [hbij, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro y hy
            have hy' := Finset.mem_Icc.mp hy
            have hiff : y + (B : ℤ) ∈ I_M ↔ y + (B : ℤ) ≤ (M : ℤ) := by
              simp only [I_M, Finset.mem_Icc]; omega
            simp only [hiff]
        _ = ∑ x ∈ I_M, (p x / pathEig1D M B x) *
              ((if x + (B : ℤ) ≤ (M : ℤ) then pathEig1D M B (x + (B : ℤ)) else 0) +
                (if -(M : ℤ) ≤ x - (B : ℤ) then pathEig1D M B (x - (B : ℤ)) else 0)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            split_ifs <;> ring
        _ ≤ ∑ x ∈ I_M, (p x / pathEig1D M B x) * (2 * c * pathEig1D M B x) := by
            apply Finset.sum_le_sum
            intro x hx
            have hx' := Finset.mem_Icc.mp hx
            have hcoef : 0 ≤ p x / pathEig1D M B x :=
              div_nonneg (hp_nn x) (pathEig1D_nonneg hB hx'.1 hx'.2)
            exact mul_le_mul_of_nonneg_left (pathEig1D_eigen_le hB hx'.1 hx'.2) hcoef
        _ = 2 * c * ∑ x ∈ I_M, p x := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            have hx' := Finset.mem_Icc.mp hx
            have hV : pathEig1D M B x ≠ 0 := ne_of_gt (pathEig1D_pos hB hx'.1 hx'.2)
            field_simp [hV]
    have hsum_le_one : ∑ x ∈ I_M, p x ≤ 1 := by
      rw [← hp_sum]
      exact hp_summ.sum_le_tsum I_M fun x _ => hp_nn x
    have hc_nn : 0 ≤ c := by
      dsimp only [c]
      apply Real.cos_nonneg_of_mem_Icc
      have h2 : (2 : ℝ) ≤ (maxPathLen M B : ℝ) + 1 := by
        have : 1 ≤ maxPathLen M B := Nat.succ_pos _
        exact_mod_cast (by omega : 2 ≤ maxPathLen M B + 1)
      constructor
      · have : 0 ≤ Real.pi / ((maxPathLen M B : ℝ) + 1) := by positivity
        linarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
    nlinarith
  -- 2. Tail bounds via weighted AM-GM with t = √T
  set T : ℝ := 1 - ∑ x ∈ I_M, p x
  have hT_eq : ∑' x : ℤ, (if x ∉ I_M then p x else 0) = T := by
    have hp_in_summ : Summable (fun x : ℤ => if x ∈ I_M then p x else 0) :=
      Summable.of_nonneg_of_le (fun x => by by_cases h : x ∈ I_M <;> simp [h, hp_nn x])
        (fun x => by by_cases h : x ∈ I_M <;> simp [h, hp_nn x]) hp_summ
    have hp_out_summ' : Summable (fun x : ℤ => if x ∉ I_M then p x else 0) :=
      Summable.of_nonneg_of_le (fun x => by by_cases h : x ∈ I_M <;> simp [h, hp_nn x])
        (fun x => by by_cases h : x ∈ I_M <;> simp [h, hp_nn x]) hp_summ
    have hadd : (fun x : ℤ => (if x ∈ I_M then p x else 0) + (if x ∉ I_M then p x else 0)) = p := by
      ext x; by_cases hx : x ∈ I_M <;> simp [hx]
    have hsum_add := Summable.tsum_add hp_in_summ hp_out_summ'
    rw [hadd, hp_sum] at hsum_add
    have hfin : ∑' x : ℤ, (if x ∈ I_M then p x else 0) = ∑ x ∈ I_M, p x := by
      rw [tsum_eq_sum (s := I_M) (fun x hx => by simp [hx])]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    rw [hfin] at hsum_add
    dsimp only [T]
    linarith
  have hT_nn : 0 ≤ T := by
    rw [← hT_eq]
    exact tsum_nonneg fun x => by by_cases h : x ∈ I_M <;> simp [h, hp_nn x]
  have hp_out_summ : Summable (fun x : ℤ => if x ∉ I_M then p x else 0) :=
    Summable.of_nonneg_of_le (fun x => by by_cases h : x ∈ I_M <;> simp [h, hp_nn x])
      (fun x => by by_cases h : x ∈ I_M <;> simp [h, hp_nn x]) hp_summ
  have hp_out_shift_summ : Summable (fun x : ℤ => if x - (B : ℤ) ∉ I_M then p (x - (B : ℤ)) else 0) := by
    change Summable ((fun y : ℤ => if y ∉ I_M then p y else 0) ∘ (Equiv.subRight (B : ℤ)))
    exact (Equiv.subRight (B : ℤ)).summable_iff.mpr hp_out_summ
  have hp_out_shift_sum : ∑' x : ℤ, (if x - (B : ℤ) ∉ I_M then p (x - (B : ℤ)) else 0) = T := by
    change ∑' x : ℤ, (fun y : ℤ => if y ∉ I_M then p y else 0) ((Equiv.subRight (B : ℤ)) x) = T
    rw [Equiv.tsum_eq (Equiv.subRight (B : ℤ)) (fun y : ℤ => if y ∉ I_M then p y else 0), hT_eq]
  have hT1_le : ∑' x : ℤ, fT1 x ≤ Real.sqrt T := by
    rcases eq_or_lt_of_le hT_nn with hT0 | hTpos
    · have hzero : ∀ x : ℤ, fT1 x = 0 := by
        intro x
        dsimp only [fT1]
        by_cases hx : x ∈ I_M
        · simp [hx]
        · simp only [hx, not_false_eq_true, ↓reduceIte]
          have hle : p x ≤ T := by
            rw [← hT_eq]
            have h1 := hp_out_summ.le_tsum x (fun y _ => by by_cases h : y ∈ I_M <;> simp [h, hp_nn y])
            simpa [hx] using h1
          have hpx0 : p x = 0 := le_antisymm (by linarith) (hp_nn x)
          rw [hpx0, mul_zero, Real.sqrt_zero]
      simp [hzero, ← hT0]
    · set t : ℝ := Real.sqrt T
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hTpos
      have hpt : ∀ x : ℤ,
          fT1 x ≤ (1 / (2 * t)) * (if x ∉ I_M then p x else 0) + (t / 2) * p (x - (B : ℤ)) := by
        intro x
        dsimp only [fT1]
        by_cases hx : x ∈ I_M
        · simp only [hx, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
          exact mul_nonneg (by positivity) (hp_nn _)
        · simp only [hx, not_false_eq_true, ↓reduceIte]
          have ham := two_mul_sqrt_mul_le_weighted_am_gm (hp_nn x) (hp_nn (x - (B : ℤ))) ht_pos one_pos
          rw [mul_comm (p x) (p (x - (B : ℤ)))] at ham
          have h1 : (1 / t) * p x / 2 = (1 / (2 * t)) * p x := by ring
          have h2 : (t / 1) * p (x - (B : ℤ)) / 2 = (t / 2) * p (x - (B : ℤ)) := by ring
          linarith
      have hrhs_summ : Summable (fun x : ℤ =>
          (1 / (2 * t)) * (if x ∉ I_M then p x else 0) + (t / 2) * p (x - (B : ℤ))) :=
        (hp_out_summ.mul_left _).add (hshift_summ.mul_left _)
      calc ∑' x : ℤ, fT1 x
          ≤ ∑' x : ℤ, ((1 / (2 * t)) * (if x ∉ I_M then p x else 0) + (t / 2) * p (x - (B : ℤ))) :=
            hfT1_summ.tsum_le_tsum hpt hrhs_summ
        _ = (1 / (2 * t)) * T + (t / 2) * 1 := by
            rw [Summable.tsum_add (hp_out_summ.mul_left _) (hshift_summ.mul_left _),
              tsum_mul_left, tsum_mul_left, hT_eq, hshift_sum]
        _ = t := by
            have ht2 : t ^ 2 = T := Real.sq_sqrt hTpos.le
            field_simp [ne_of_gt ht_pos]
            linarith
  have hT2_le : ∑' x : ℤ, fT2 x ≤ Real.sqrt T := by
    rcases eq_or_lt_of_le hT_nn with hT0 | hTpos
    · have hzero : ∀ x : ℤ, fT2 x = 0 := by
        intro x
        dsimp only [fT2]
        by_cases hx : x - (B : ℤ) ∈ I_M
        · simp [hx]
        · simp only [hx, not_false_eq_true, ↓reduceIte]
          have hle : p (x - (B : ℤ)) ≤ T := by
            rw [← hp_out_shift_sum]
            have h1 := hp_out_shift_summ.le_tsum x
              (fun y _ => by by_cases h : y - (B : ℤ) ∈ I_M <;> simp [h, hp_nn _])
            simpa [hx] using h1
          have hpx0 : p (x - (B : ℤ)) = 0 := le_antisymm (by linarith) (hp_nn _)
          rw [hpx0, zero_mul, Real.sqrt_zero]
      simp [hzero, ← hT0]
    · set t : ℝ := Real.sqrt T
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hTpos
      have hpt : ∀ x : ℤ,
          fT2 x ≤ (t / 2) * p x + (1 / (2 * t)) * (if x - (B : ℤ) ∉ I_M then p (x - (B : ℤ)) else 0) := by
        intro x
        dsimp only [fT2]
        by_cases hx : x - (B : ℤ) ∈ I_M
        · simp only [hx, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
          exact mul_nonneg (by positivity) (hp_nn _)
        · simp only [hx, not_false_eq_true, ↓reduceIte]
          have ham := two_mul_sqrt_mul_le_weighted_am_gm (hp_nn (x - (B : ℤ))) (hp_nn x) ht_pos one_pos
          have h1 : (1 / t) * p (x - (B : ℤ)) / 2 = (1 / (2 * t)) * p (x - (B : ℤ)) := by ring
          have h2 : (t / 1) * p x / 2 = (t / 2) * p x := by ring
          linarith
      have hrhs_summ : Summable (fun x : ℤ =>
          (t / 2) * p x + (1 / (2 * t)) * (if x - (B : ℤ) ∉ I_M then p (x - (B : ℤ)) else 0)) :=
        (hp_summ.mul_left _).add (hp_out_shift_summ.mul_left _)
      calc ∑' x : ℤ, fT2 x
          ≤ ∑' x : ℤ, ((t / 2) * p x + (1 / (2 * t)) * (if x - (B : ℤ) ∉ I_M then p (x - (B : ℤ)) else 0)) :=
            hfT2_summ.tsum_le_tsum hpt hrhs_summ
        _ = (t / 2) * 1 + (1 / (2 * t)) * T := by
            rw [Summable.tsum_add (hp_summ.mul_left _) (hp_out_shift_summ.mul_left _),
              tsum_mul_left, tsum_mul_left, hp_sum, hp_out_shift_sum]
        _ = t := by
            have ht2 : t ^ 2 = T := Real.sq_sqrt hTpos.le
            field_simp [ne_of_gt ht_pos]
            linarith
  have hsqrt_mono : Real.sqrt T ≤ Real.sqrt δ := Real.sqrt_le_sqrt htail
  linarith

/-- **Theorem 5c-1 (Exact Finite-Sample Discrete Tail-Constrained Rényi Lower Bound — Linear Form)**:
For EVERY `α > 1`, `M : ℕ`, `B ≥ 1`, and ANY PMF `p : ℤ → ℝ` with tail mass `≤ δ` outside `[-M, M]`
and `supp(shift p B) ⊆ supp(p)`,
`D_α(shift p B ‖ p) ≥ 2 (1 - cos(π / (L_max(M, B) + 1)) - 2 √δ)`. -/
theorem discrete_renyi_tail_lower_bound {α δ : ℝ} (hα : 1 < α)
    {M B : ℕ} (hB : 1 ≤ B) {p : ℤ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_summ : Summable p) (hp_sum : ∑' x : ℤ, p x = 1)
    (hsupp : ∀ x, p x = 0 → p (x - (B : ℤ)) = 0)
    (hR_summ : Summable (fun x : ℤ => p x * (p (x - (B : ℤ)) / p x) ^ α))
    (htail : 1 - ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), p x ≤ δ) :
    2 * (1 - Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1)) - 2 * Real.sqrt δ) ≤
      renyiDiv α (shift p (B : ℤ)) p := by
  have hshift_summ : Summable (shift p (B : ℤ)) := by
    change Summable (p ∘ (Equiv.subRight (B : ℤ)))
    exact (Equiv.subRight (B : ℤ)).summable_iff.mpr hp_summ
  have hshift_sum : ∑' x : ℤ, shift p (B : ℤ) x = 1 := by
    change ∑' x : ℤ, p ((Equiv.subRight (B : ℤ)) x) = 1
    rw [Equiv.tsum_eq (Equiv.subRight (B : ℤ)) p, hp_sum]
  have hren := renyiDiv_ge_two_mul_hellingerSq hα (P := shift p (B : ℤ)) (Q := p)
    (fun x => hp_nn _) hp_nn hshift_summ hp_summ hshift_sum hsupp hR_summ
  have haff := tail_constrained_hellingerAff_le hB hp_nn hp_summ hp_sum htail
  unfold hellingerSq at hren
  linarith

/-- **Theorem 5c-2 (Exact Finite-Sample Discrete Tail-Constrained Rényi Lower Bound — Log Form)**:
Under the same hypotheses,
`D_α(shift p B ‖ p) ≥ -2 log (cos(π / (L_max(M, B) + 1)) + 2 √δ)`. -/
theorem discrete_renyi_tail_log_lower_bound {α δ : ℝ} (hα : 1 < α)
    {M B : ℕ} (hB : 1 ≤ B) {p : ℤ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp_summ : Summable p) (hp_sum : ∑' x : ℤ, p x = 1)
    (hsupp : ∀ x, p x = 0 → p (x - (B : ℤ)) = 0)
    (hR_summ : Summable (fun x : ℤ => p x * (p (x - (B : ℤ)) / p x) ^ α))
    (htail : 1 - ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), p x ≤ δ) :
    -2 * Real.log (Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1)) + 2 * Real.sqrt δ) ≤
      renyiDiv α (shift p (B : ℤ)) p := by
  have hshift_summ : Summable (shift p (B : ℤ)) := by
    change Summable (p ∘ (Equiv.subRight (B : ℤ)))
    exact (Equiv.subRight (B : ℤ)).summable_iff.mpr hp_summ
  have hshift_sum : ∑' x : ℤ, shift p (B : ℤ) x = 1 := by
    change ∑' x : ℤ, p ((Equiv.subRight (B : ℤ)) x) = 1
    rw [Equiv.tsum_eq (Equiv.subRight (B : ℤ)) p, hp_sum]
  have hren := renyiDiv_ge_neg_two_log_affinity hα (P := shift p (B : ℤ)) (Q := p)
    (fun x => hp_nn _) hp_nn hshift_summ hp_summ hshift_sum hsupp hR_summ
  have haff := tail_constrained_hellingerAff_le hB hp_nn hp_summ hp_sum htail
  have hA_summ : Summable (fun x : ℤ => Real.sqrt (shift p (B : ℤ) x * p x)) :=
    summable_sqrt_mul_of_summable (fun x => hp_nn _) hp_nn hshift_summ hp_summ
  have hex : ∃ x₀ : ℤ, 0 < shift p (B : ℤ) x₀ := by
    by_contra hall; push Not at hall
    have hzero : ∀ x : ℤ, shift p (B : ℤ) x = 0 := fun x => le_antisymm (hall x) (hp_nn _)
    have hsum0 : ∑' x : ℤ, shift p (B : ℤ) x = 0 := by simp [hzero]
    linarith
  obtain ⟨x₀, hx₀P⟩ := hex
  have hx₀Q : 0 < p x₀ := lt_of_le_of_ne (hp_nn x₀) fun h => by
    have := hsupp x₀ h.symm; unfold shift at hx₀P; linarith
  have hA_pos : 0 < hellingerAff (shift p (B : ℤ)) p := lt_of_lt_of_le
    (Real.sqrt_pos.mpr (mul_pos hx₀P hx₀Q))
    (hA_summ.le_tsum x₀ fun x _ => Real.sqrt_nonneg _)
  have hlog_mono : Real.log (hellingerAff (shift p (B : ℤ)) p) ≤
      Real.log (Real.cos (Real.pi / ((maxPathLen M B : ℝ) + 1)) + 2 * Real.sqrt δ) :=
    Real.log_le_log hA_pos haff
  linarith

end FHEMinimaxFlooding
