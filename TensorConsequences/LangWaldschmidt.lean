module

public import Mathlib
public import FormalConjecturesProofs.SchanuelInterface
public import TensorConsequences.MultiplicativeLittlewood

/-!
# Full Lang–Waldschmidt Conjecture (1978)

We prove the **Full Lang–Waldschmidt Conjecture (1978)** — the sharp Schmidt-exponent
strengthening of Baker's theorem — by cross-pollinating:
- OpenAI's `CurvePeriodSubspace.integer_subspace` (imported via
  `TensorConsequences.MultiplicativeLittlewood.OAI.integer_subspace`), and
- OpenAI's `Schanuel.lean` (`FormalConjecturesProofs.SchanuelConjecture`).

## Main Results

1. **Curve-period membership for all nonzero algebraic logarithms**:
   - `log_complex_algebraic_mem_curvePeriodField`: for every `α : ℂ` with `α ≠ 0` and
     `IsAlgebraic ℚ α`, `Complex.log α ∈ OAI.curvePeriodField`.
   - `log_real_algebraic_mem_curvePeriodField`: for every `α : ℝ` with `0 < α` and
     `IsAlgebraic ℚ α`, `(Real.log α : ℂ) ∈ OAI.curvePeriodField`.
2. **Core Strong-Induction Subspace-Elimination Theorem**
   (`linear_form_lower_bound_of_curvePeriods`):
   For all `r ≥ 1`, any `ℚ`-linearly independent `ξ : Fin r → ℝ` in `OAI.curvePeriodField`,
   and any `ε > 0`, there exists `B₀ : ℝ` such that for all `b : Fin r → ℤ` with `B₀ ≤ ‖b‖`,
   $$\left|\sum_{j} b_j \xi_j\right| \ge \|b\|_\infty^{-(r - 1) - \varepsilon}.$$
3. **Homogeneous Lang–Waldschmidt Conjecture** (`lang_waldschmidt_homogeneous`):
   For algebraic `α : Fin m → ℝ` (`α j > 0`) with `ℚ`-linearly independent logs,
   $$\left|\sum_{j} b_j \log \alpha_j\right| \ge \|b\|_\infty^{-(m - 1) - \varepsilon}$$
   for all sufficiently large `b : Fin m → ℤ`.
4. **Inhomogeneous + `π` Lang–Waldschmidt Conjecture** (`lang_waldschmidt_inhomogeneous_pi`):
   Under `SchanuelConjecture`, whenever `iπ, log α₁, ..., log αₘ` are `ℚ`-linearly independent,
   `1, π, log α₁, ..., log αₘ` are `ℚ`-linearly independent and
   $$\left|b_0 + b_1 \pi + \sum_{j=1}^m b_{j+1} \log \alpha_j\right| \ge \|b\|_\infty^{-(m + 1) - \varepsilon}$$
   for all sufficiently large `b : Fin (m + 2) → ℤ`.
5. **Optimal Exponential Diophantine Gap** (`lang_waldschmidt_exp_gap`):
   $$\left|\prod_{j=1}^m \alpha_j^{b_j} - 1\right| \ge \|b\|_\infty^{-(m - 1) - \varepsilon}$$
   for all sufficiently large `b : Fin m → ℤ`.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.LangWaldschmidt

open TensorConsequences.MultiplicativeLittlewood
open FormalConjecturesProofs

/-! ## Curve-Period Membership for All Nonzero Algebraic Logarithms -/

section CurvePeriodLogarithms

open KaehlerDifferential Polynomial

local notation "ℚ̄" => algebraicClosure ℚ ℂ

private lemma curvePeriodField_mem_of_exp_mem {α : ℂ} (hα : Complex.exp α ∈ (ℚ̄ : Set ℂ)) :
    α ∈ OAI.curvePeriodField := by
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
  have h0_mem : ∀ f : A, c 0 f ∈ (ℚ̄ : Set ℂ) := fun f =>
    hmem_qbar ℚ̄.one_mem f 0 (by simp [γ])
  have h1_mem : ∀ f : A, c 1 f ∈ (ℚ̄ : Set ℂ) := fun f =>
    hmem_qbar hα f 1 (by simp [γ])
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
  have hint_eq : OAI.iteratedIntegral (fun s => c s) [[(xInvA, xA)]] 1 = α := by
    simp only [OAI.iteratedIntegral, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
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

/-- For every nonzero algebraic `α : ℂ`, `Complex.log α ∈ OAI.curvePeriodField`. -/
theorem log_complex_algebraic_mem_curvePeriodField {α : ℂ}
    (hα_ne : α ≠ 0) (hα_alg : IsAlgebraic ℚ α) :
    Complex.log α ∈ OAI.curvePeriodField := by
  have hexp : Complex.exp (Complex.log α) ∈ (ℚ̄ : Set ℂ) := by
    rw [Complex.exp_log hα_ne, SetLike.mem_coe, mem_algebraicClosure_iff]
    exact hα_alg
  exact curvePeriodField_mem_of_exp_mem hexp

/-- For every positive algebraic `α : ℝ`, `(Real.log α : ℂ) ∈ OAI.curvePeriodField`. -/
theorem log_real_algebraic_mem_curvePeriodField {α : ℝ}
    (hα_pos : 0 < α) (hα_alg : IsAlgebraic ℚ α) :
    (Real.log α : ℂ) ∈ OAI.curvePeriodField := by
  rw [Complex.ofReal_log hα_pos.le]
  exact log_complex_algebraic_mem_curvePeriodField
    (Complex.ofReal_ne_zero.mpr hα_pos.ne')
    (hα_alg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))

end CurvePeriodLogarithms

/-! ## Subspace-Elimination & Strong Induction for Curve-Period Linear Forms -/

section SubspaceElimination

open scoped Classical

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Given a proper positive-dimensional subspace `W ≤ (Fin r → ℚ)` with `k = finrank ℚ W ≥ 1`,
construct a `ℚ`-linearly independent integer basis `v : Fin k → (Fin r → ℤ)`, a nonzero
integer scaling factor `D : ℤ`, and norm comparison constants `C₁, C₂ > 0` such that every
`b : Fin r → ℤ` in `W` lifts to `y : Fin k → ℤ` with `D * b j = ∑ t, y t * v t j`,
`‖y‖ ≤ C₁ * ‖b‖`, and `‖b‖ ≤ C₂ * ‖y‖`. -/
private lemma proper_subspace_integer_factor {r : ℕ} (W : Submodule ℚ (Fin r → ℚ))
    (_hk_pos : 1 ≤ Module.finrank ℚ W) :
    ∃ (v : Fin (Module.finrank ℚ W) → (Fin r → ℤ)) (D : ℤ) (C₁ C₂ : ℝ),
      D ≠ 0 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      LinearIndependent ℚ (fun t j => (v t j : ℚ)) ∧
      ∀ b : Fin r → ℤ, (fun j => (b j : ℚ)) ∈ W →
        ∃ y : Fin (Module.finrank ℚ W) → ℤ,
          (∀ j : Fin r, D * b j = ∑ t, y t * v t j) ∧
          ‖y‖ ≤ C₁ * ‖b‖ ∧ ‖b‖ ≤ C₂ * ‖y‖ := by
  let k := Module.finrank ℚ W
  let bW : Module.Basis (Fin k) ℚ W := Module.finBasis ℚ W
  let u : Fin k → (Fin r → ℚ) := fun t => (bW t).1
  have hu_lin : LinearIndependent ℚ u :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hu_span : ∀ x : Fin r → ℚ, x ∈ W → ∃ c : Fin k → ℚ, x = ∑ t : Fin k, c t • u t := by
    intro x hx
    refine ⟨fun t => bW.repr ⟨x, hx⟩ t, ?_⟩
    have hval := congrArg W.subtype (bW.sum_repr ⟨x, hx⟩)
    rw [map_sum] at hval
    simpa [u, map_smul] using hval.symm
  let M_den : ℕ := ∏ t : Fin k, ∏ j : Fin r, (u t j).den
  have hM_pos : 0 < M_den := Finset.prod_pos fun t _ => Finset.prod_pos fun j _ => (u t j).den_pos
  have hM_ne : (M_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hdvd : ∀ (t : Fin k) (j : Fin r), (u t j).den ∣ M_den := by
    intro t j
    have h1 : (u t j).den ∣ ∏ j' : Fin r, (u t j').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h2 : (∏ j' : Fin r, (u t j').den) ∣ M_den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
    exact dvd_trans h1 h2
  let v : Fin k → (Fin r → ℤ) := fun t j => (u t j).num * ((M_den / (u t j).den : ℕ) : ℤ)
  let vQ : Fin k → (Fin r → ℚ) := fun t j => (v t j : ℚ)
  have hvQ_eq : ∀ t : Fin k, vQ t = (M_den : ℚ) • u t := by
    intro t
    ext j
    simp only [vQ, v, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hmul_den : ((u t j).den : ℚ) * ((M_den / (u t j).den : ℕ) : ℚ) = (M_den : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd t j)
    have hden_ne : ((u t j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u t j).den_pos.ne'
    calc ((u t j).num : ℚ) * ((M_den / (u t j).den : ℕ) : ℚ)
        = ((u t j).num : ℚ) / ((u t j).den : ℚ) *
            (((u t j).den : ℚ) * ((M_den / (u t j).den : ℕ) : ℚ)) := by
          field_simp [hden_ne]
      _ = u t j * (M_den : ℚ) := by rw [Rat.num_div_den, hmul_den]
      _ = (M_den : ℚ) * u t j := mul_comm _ _
  have hv_lin : LinearIndependent ℚ vQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have hsum : (∑ s : Fin k, (c s * (M_den : ℚ)) • u s) = 0 := by
      calc ∑ s : Fin k, (c s * (M_den : ℚ)) • u s
          = ∑ s : Fin k, c s • ((M_den : ℚ) • u s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [mul_smul]
        _ = ∑ s : Fin k, c s • vQ s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [hvQ_eq s]
        _ = 0 := hc
    have h0 := (Fintype.linearIndependent_iff.mp hu_lin) (fun s => c s * (M_den : ℚ)) hsum t
    exact (mul_eq_zero.mp h0).resolve_right hM_ne
  have hv_span : ∀ x : Fin r → ℚ, x ∈ W → ∃ yQ : Fin k → ℚ, ∀ j, x j = ∑ t, yQ t * vQ t j := by
    intro x hx
    obtain ⟨c, hc⟩ := hu_span x hx
    refine ⟨fun t => c t / (M_den : ℚ), fun j => ?_⟩
    have hxj := congrFun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
    rw [hxj]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hvj := congrFun (hvQ_eq t) j
    simp only [Pi.smul_apply, smul_eq_mul] at hvj
    rw [hvj]
    field_simp [hM_ne]
  let colVec : Fin r → (Fin k → ℚ) := fun j t => vQ t j
  have hcol_top : ⊤ ≤ Submodule.span ℚ (Set.range colVec) := by
    rw [top_le_iff]
    by_contra hne
    have hdual_ne : (Submodule.span ℚ (Set.range colVec)).dualAnnihilator ≠ ⊥ := by
      intro hbot
      exact hne ((Submodule.dualAnnihilator_eq_bot_iff
        (W := Submodule.span ℚ (Set.range colVec))).mp hbot)
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
    let c : Fin k → ℚ := fun t => φ (Pi.single t 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      apply LinearMap.ext
      intro y
      have hy : y = ∑ t : Fin k, y t • Pi.single t (1 : ℚ) := by
        ext s
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp [map_sum, map_smul, c, congrFun hc0]
    have hsum0 : (∑ t : Fin k, c t • vQ t) = 0 := by
      ext j
      have hmem : colVec j ∈ Submodule.span ℚ (Set.range colVec) :=
        Submodule.subset_span ⟨j, rfl⟩
      have hφj : φ (colVec j) = 0 := (Submodule.mem_dualAnnihilator φ).mp hφ_mem _ hmem
      have hcol_expand : colVec j = ∑ t : Fin k, vQ t j • Pi.single t (1 : ℚ) := by
        ext s
        simp [colVec, Finset.sum_apply, Pi.single_apply]
      rw [hcol_expand, map_sum] at hφj
      simpa [c, map_smul, smul_eq_mul, mul_comm, Finset.sum_apply] using hφj
    exact hc_ne (funext fun t => (Fintype.linearIndependent_iff.mp hv_lin) c hsum0 t)
  obtain ⟨I, B_span, hB_sub⟩ :
      ∃ (I : Type) (B : Module.Basis I ℚ (Fin k → ℚ)), Set.range B ⊆ Set.range colVec :=
    ⟨_, Module.Basis.ofSpan hcol_top, Module.Basis.ofSpan_subset hcol_top⟩
  have hfin : Finite I := Module.Finite.finite_basis B_span
  have hcard : Nat.card I = k := by
    rw [← Module.finrank_eq_nat_card_basis B_span, Module.finrank_fin_fun]
  let B_fin : Module.Basis (Fin k) ℚ (Fin k → ℚ) :=
    B_span.reindex (Finite.equivFinOfCardEq hcard)
  have hB_mem : ∀ s : Fin k, ∃ j : Fin r, colVec j = B_fin s := by
    intro s
    apply hB_sub
    exact ⟨(Finite.equivFinOfCardEq hcard).symm s, (Module.Basis.reindex_apply _ _ _).symm⟩
  choose col hcol using hB_mem
  let N : Matrix (Fin k) (Fin k) ℤ := fun s t => v t (col s)
  let NQ : Matrix (Fin k) (Fin k) ℚ := N.map (Int.castRingHom ℚ)
  have hNQ_row : LinearIndependent ℚ NQ.row := by
    have hrow_eq : NQ.row = B_fin := by
      ext s t
      simp only [Matrix.row_apply, NQ, N]
      exact congrFun (hcol s) t
    rw [hrow_eq]
    exact B_fin.linearIndependent
  have hNQ_unit : IsUnit NQ := (Matrix.linearIndependent_row_iff_isUnit).mp hNQ_row
  have hNQ_det_ne : NQ.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det NQ).mp hNQ_unit).ne_zero
  let D : ℤ := N.det
  have hD_cast : (D : ℚ) = NQ.det := by
    simpa [D, NQ] using (Int.castRingHom ℚ).map_det N
  have hD_ne : D ≠ 0 := by
    intro h0
    apply hNQ_det_ne
    rw [← hD_cast, h0, Int.cast_zero]
  let C₁ : ℝ := 1 + ∑ t : Fin k, ∑ s : Fin k, |(N.adjugate t s : ℝ)|
  let C₂ : ℝ := 1 + ∑ t : Fin k, ∑ j : Fin r, |(v t j : ℝ)|
  have hC₁_pos : 0 < C₁ := by
    have : 0 ≤ ∑ t : Fin k, ∑ s : Fin k, |(N.adjugate t s : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hC₂_pos : 0 < C₂ := by
    have : 0 ≤ ∑ t : Fin k, ∑ j : Fin r, |(v t j : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨v, D, C₁, C₂, hD_ne, hC₁_pos, hC₂_pos, hv_lin, fun b hbW => ?_⟩
  obtain ⟨yQ, hyQ⟩ := hv_span (fun j => (b j : ℚ)) hbW
  let y : Fin k → ℤ := N.adjugate.mulVec (fun s => b (col s))
  have hy_eq : ∀ t : Fin k, (y t : ℚ) = (D : ℚ) * yQ t := by
    have hmul_b : NQ.mulVec yQ = fun s => (b (col s) : ℚ) := by
      ext s
      simp only [Matrix.mulVec, dotProduct, NQ, N]
      rw [hyQ (col s)]
      refine Finset.sum_congr rfl fun t _ => mul_comm _ _
    have hvec := congrArg (NQ.adjugate.mulVec) hmul_b
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hvec
    intro t
    have ht := congrFun hvec t
    simp only [Pi.smul_apply, smul_eq_mul, ← hD_cast] at ht
    rw [ht]
    have hadj : NQ.adjugate = N.adjugate.map (Int.castRingHom ℚ) := by
      simpa [NQ] using ((Int.castRingHom ℚ).map_adjugate N).symm
    rw [hadj]
    simp [y, Matrix.mulVec, dotProduct]
  have hDb : ∀ j : Fin r, D * b j = ∑ t : Fin k, y t * v t j := by
    intro j
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hyQ j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hy_eq t]
    ring
  have hy_le : ‖y‖ ≤ C₁ * ‖b‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC₁_pos.le (norm_nonneg b))]
    intro t
    rw [Int.norm_eq_abs]
    have hyt : (y t : ℝ) = ∑ s : Fin k, (N.adjugate t s : ℝ) * (b (col s) : ℝ) := by
      simp [y, Matrix.mulVec, dotProduct]
    rw [hyt]
    calc |∑ s : Fin k, (N.adjugate t s : ℝ) * (b (col s) : ℝ)|
        ≤ ∑ s : Fin k, |(N.adjugate t s : ℝ) * (b (col s) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s : Fin k, |(N.adjugate t s : ℝ)| * |(b (col s) : ℝ)| := by
          refine Finset.sum_congr rfl fun s _ => abs_mul _ _
      _ ≤ ∑ s : Fin k, |(N.adjugate t s : ℝ)| * ‖b‖ := by
          gcongr with s _
          simpa [Int.norm_eq_abs] using norm_le_pi_norm b (col s)
      _ = (∑ s : Fin k, |(N.adjugate t s : ℝ)|) * ‖b‖ := by rw [← Finset.sum_mul]
      _ ≤ C₁ * ‖b‖ := by
          gcongr
          have hsingle : (∑ s : Fin k, |(N.adjugate t s : ℝ)|) ≤
              ∑ t' : Fin k, ∑ s : Fin k, |(N.adjugate t' s : ℝ)| :=
            Finset.single_le_sum (f := fun t' : Fin k => ∑ s : Fin k, |(N.adjugate t' s : ℝ)|)
              (fun t' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ t)
          linarith
  have hb_le : ‖b‖ ≤ C₂ * ‖y‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC₂_pos.le (norm_nonneg y))]
    intro j
    rw [Int.norm_eq_abs]
    have hD_ge1 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD_ne
    have hDb_eq : (D : ℝ) * (b j : ℝ) = ∑ t : Fin k, (y t : ℝ) * (v t j : ℝ) := by
      exact_mod_cast hDb j
    calc |(b j : ℝ)|
        ≤ |(D : ℝ)| * |(b j : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hD_ge1
      _ = |(D : ℝ) * (b j : ℝ)| := (abs_mul _ _).symm
      _ = |∑ t : Fin k, (y t : ℝ) * (v t j : ℝ)| := by rw [hDb_eq]
      _ ≤ ∑ t : Fin k, |(y t : ℝ) * (v t j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : Fin k, |(y t : ℝ)| * |(v t j : ℝ)| := by
          refine Finset.sum_congr rfl fun t _ => abs_mul _ _
      _ ≤ ∑ t : Fin k, ‖y‖ * |(v t j : ℝ)| := by
          gcongr with t _
          simpa [Int.norm_eq_abs] using norm_le_pi_norm y t
      _ = (∑ t : Fin k, |(v t j : ℝ)|) * ‖y‖ := by
          rw [← Finset.mul_sum, mul_comm]
      _ ≤ C₂ * ‖y‖ := by
          gcongr
          have hsingle : (∑ t : Fin k, |(v t j : ℝ)|) ≤
              ∑ t : Fin k, ∑ j' : Fin r, |(v t j' : ℝ)| := by
            refine Finset.sum_le_sum fun t _ => ?_
            exact Finset.single_le_sum (f := fun j' : Fin r => |(v t j' : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          linarith
  exact ⟨y, hDb, hy_le, hb_le⟩

/-- The `(r × r)` curve-period matrix used in the inductive step: row `0` holds `ξ`,
and row `i` (`i ≠ 0`) is the `i`-th standard basis vector. -/
private def linearFormMatrix {r : ℕ} (ξ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => if i.val = 0 then (ξ j : ℂ) else if i = j then 1 else 0

private lemma linearFormMatrix_row_linearIndependent {r : ℕ} (hr : 1 ≤ r) (ξ : Fin r → ℝ)
    (hξ0 : ξ ⟨0, hr⟩ ≠ 0) :
    LinearIndependent ℂ (linearFormMatrix ξ).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let z0 : Fin r := ⟨0, hr⟩
  have hc0 : c z0 = 0 := by
    have h0 := congrFun hc z0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.row_apply, linearFormMatrix] at h0
    have hsum : (∑ i : Fin r, c i * (if i.val = 0 then (ξ z0 : ℂ) else if i = z0 then 1 else 0)) =
        c z0 * (ξ z0 : ℂ) := by
      rw [Finset.sum_eq_single z0]
      · simp [z0]
      · intro i _ hi
        have hi0 : i.val ≠ 0 := by
          intro h
          exact hi (Fin.ext h)
        simp [hi0, hi]
      · intro hz
        exact False.elim (hz (Finset.mem_univ z0))
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr hξ0)
  intro i
  by_cases hi : i = z0
  · rw [hi]; exact hc0
  · have hi0 : i.val ≠ 0 := by
      intro h
      exact hi (Fin.ext h)
    have hi_eval := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.row_apply, linearFormMatrix] at hi_eval
    have hsum : (∑ k : Fin r, c k * (if k.val = 0 then (ξ i : ℂ) else if k = i then 1 else 0)) =
        c i := by
      have hsplit : (∑ k : Fin r, c k * (if k.val = 0 then (ξ i : ℂ) else if k = i then 1 else 0)) =
          c z0 * (ξ i : ℂ) +
            ∑ k ∈ Finset.univ.erase z0,
              c k * (if k.val = 0 then (ξ i : ℂ) else if k = i then 1 else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
        simp [z0]
      rw [hsplit, hc0, zero_mul, zero_add, Finset.sum_eq_single i]
      · simp [hi0]
      · intro k hk hki
        have hk0 : k.val ≠ 0 := by
          intro h
          exact (Finset.mem_erase.mp hk).1 (Fin.ext h)
        simp [hk0, hki]
      · intro hi_not
        exact False.elim (hi_not (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
    rw [hsum] at hi_eval
    exact hi_eval

private lemma linearFormMatrix_mem {r : ℕ} (ξ : Fin r → ℝ)
    (hξ_mem : ∀ j, (ξ j : ℂ) ∈ OAI.curvePeriodField) (i j : Fin r) :
    linearFormMatrix ξ i j ∈ OAI.curvePeriodField := by
  simp only [linearFormMatrix]
  split_ifs
  · exact hξ_mem j
  · exact OAI.curvePeriodField.one_mem
  · exact OAI.curvePeriodField.zero_mem

private lemma linearFormMatrix_prod_le {r : ℕ} (hr : 1 ≤ r) (ξ : Fin r → ℝ) (b : Fin r → ℤ) :
    (∏ i : Fin r, ‖(linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) i‖) ≤
      |∑ j : Fin r, (b j : ℝ) * ξ j| * ‖b‖ ^ (r - 1) := by
  let z0 : Fin r := ⟨0, hr⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z0)]
  have hrow0 : ‖(linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) z0‖ =
      |∑ j : Fin r, (b j : ℝ) * ξ j| := by
    have hmul : (linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) z0 =
        ((∑ j : Fin r, (b j : ℝ) * ξ j : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, linearFormMatrix, z0]
      push_cast
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hmul, Complex.norm_real, Real.norm_eq_abs]
  have hrow_other : ∀ i ∈ Finset.univ.erase z0,
      ‖(linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) i‖ ≤ ‖b‖ := by
    intro i hi
    have hi0 : i.val ≠ 0 := by
      intro h
      exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hmul : (linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) i = (b i : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, linearFormMatrix, hi0, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hi_not
        exact False.elim (hi_not (Finset.mem_univ i))
    rw [hmul, Complex.norm_intCast, ← Int.norm_eq_abs]
    exact norm_le_pi_norm b i
  rw [hrow0]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i ∈ Finset.univ.erase z0, ‖(linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) i‖
      ≤ ∏ _i ∈ Finset.univ.erase z0, ‖b‖ := by
        gcongr with i hi
        exact hrow_other i hi
    _ = ‖b‖ ^ (Finset.univ.erase z0).card := Finset.prod_const _
    _ = ‖b‖ ^ (r - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]

/-- **Core Strong-Induction Subspace-Elimination Theorem**:
For all `r ≥ 1`, any `ℚ`-linearly independent `ξ : Fin r → ℝ` whose entries lie in
`OAI.curvePeriodField`, and any `ε > 0`, there exists `B₀ : ℝ` such that for all `b : Fin r → ℤ`
with `B₀ ≤ ‖b‖`,
$$\left|\sum_{j} b_j \xi_j\right| \ge \|b\|_\infty^{-(r - 1) - \varepsilon}.$$ -/
theorem linear_form_lower_bound_of_curvePeriods (h_subspace : OAI.integer_subspace) :
    ∀ (r : ℕ), 1 ≤ r → ∀ (ξ : Fin r → ℝ), LinearIndependent ℚ ξ →
      (∀ j, (ξ j : ℂ) ∈ OAI.curvePeriodField) →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ B₀ : ℝ, ∀ b : Fin r → ℤ, B₀ ≤ ‖b‖ →
          ‖b‖ ^ (-((r : ℝ) - 1) - ε) ≤ |∑ j : Fin r, (b j : ℝ) * ξ j| := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr ξ hξ_lin hξ_mem ε hε
    rcases eq_or_lt_of_le hr with rfl | hr2
    · -- Base case `r = 1`
      have hξ0 : ξ 0 ≠ 0 := hξ_lin.ne_zero 0
      have hξ0_pos : 0 < |ξ 0| := abs_pos.mpr hξ0
      refine ⟨max 1 (|ξ 0|⁻¹), fun b hb => ?_⟩
      have hb1 : 1 ≤ ‖b‖ := le_trans (le_max_left _ _) hb
      have hb_inv : |ξ 0|⁻¹ ≤ ‖b‖ := le_trans (le_max_right _ _) hb
      have hnorm_b : ‖b‖ = |(b 0 : ℝ)| := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
          intro j
          have hj : j = 0 := Subsingleton.elim j 0
          rw [hj, Int.norm_eq_abs]
        · simpa [Int.norm_eq_abs] using norm_le_pi_norm b 0
      have hrpow_le : ‖b‖ ^ (-((1 : ℝ) - 1) - ε) ≤ 1 := by
        have hexp : -((1 : ℝ) - 1) - ε ≤ 0 := by linarith
        exact Real.rpow_le_one_of_one_le_of_nonpos hb1 hexp
      have hprod_ge : 1 ≤ |∑ j : Fin 1, (b j : ℝ) * ξ j| := by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_mul]
        rw [← hnorm_b]
        calc 1 = |ξ 0|⁻¹ * |ξ 0| := (inv_mul_cancel₀ hξ0_pos.ne').symm
          _ ≤ ‖b‖ * |ξ 0| := by gcongr
      simpa using hrpow_le.trans hprod_ge
    · -- Inductive step `2 ≤ r`
      have hξ0 : ξ ⟨0, hr⟩ ≠ 0 := hξ_lin.ne_zero ⟨0, hr⟩
      let B_empty : ∀ p : (∅ : Finset Nat.Primes),
          Matrix (Fin r) (Fin r) (PadicAlgCl p.val.val) :=
        fun p => False.elim (Finset.notMem_empty _ p.2)
      obtain ⟨U, hU_proper, hU_mem⟩ := h_subspace ∅ (Fin r)
        (by simp; omega : 2 ≤ Fintype.card (Fin r)) (linearFormMatrix ξ) B_empty
        (linearFormMatrix_row_linearIndependent hr ξ hξ0)
        (fun p => False.elim (Finset.notMem_empty _ p.2))
        (linearFormMatrix_mem ξ hξ_mem)
        (fun p => False.elim (Finset.notMem_empty _ p.2))
        (ε / 2) (by linarith)
      have hW_bound : ∀ W : Submodule ℚ (Fin r → ℚ), W ≠ ⊤ →
          ∃ B_W : ℝ, ∀ b : Fin r → ℤ, B_W ≤ ‖b‖ → (fun j => (b j : ℚ)) ∈ W →
            ‖b‖ ^ (-((r : ℝ) - 1) - ε) ≤ |∑ j : Fin r, (b j : ℝ) * ξ j| := by
        intro W hW
        let k := Module.finrank ℚ W
        have hk_lt : k < r := by
          simpa [k, Module.finrank_fin_fun] using
            Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW)
        by_cases hk0 : k = 0
        · refine ⟨1, fun b hb hbW => ?_⟩
          have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hk0
          rw [hW_bot, Submodule.mem_bot] at hbW
          have hb_zero : b = 0 := funext fun j => Int.cast_injective (α := ℚ) (congrFun hbW j)
          rw [hb_zero, norm_zero] at hb
          linarith
        · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          obtain ⟨v, D, C₁, C₂, hD_ne, hC₁_pos, hC₂_pos, hv_lin, hv_lift⟩ :=
            proper_subspace_integer_factor W hk_pos
          let μ : Fin k → ℝ := fun t => ∑ j : Fin r, (v t j : ℝ) * ξ j
          have hμ_lin : LinearIndependent ℚ μ := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            have hc_sum : (∑ j : Fin r, (∑ t : Fin k, c t * (v t j : ℚ)) • ξ j) = 0 := by
              have h1 : (∑ t : Fin k, c t • μ t) =
                  ∑ j : Fin r, (∑ t : Fin k, c t * (v t j : ℚ)) • ξ j := by
                simp only [μ, Rat.smul_def, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul,
                  Rat.cast_intCast]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun t _ => ?_
                ring
              rwa [← h1]
            have hj0 : ∀ j : Fin r, ∑ t : Fin k, c t * (v t j : ℚ) = 0 :=
              (Fintype.linearIndependent_iff.mp hξ_lin) _ hc_sum
            have hv_sum0 : (∑ t : Fin k, c t • (fun j => (v t j : ℚ))) = 0 := by
              ext j
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj0 j
            exact (Fintype.linearIndependent_iff.mp hv_lin) c hv_sum0
          have hμ_mem : ∀ t : Fin k, (μ t : ℂ) ∈ OAI.curvePeriodField := by
            intro t
            have hcast : (μ t : ℂ) = ∑ j : Fin r, ((v t j : ℤ) : ℂ) * (ξ j : ℂ) := by
              simp [μ]
            rw [hcast]
            refine OAI.curvePeriodField.sum_mem fun j _ => ?_
            exact OAI.curvePeriodField.mul_mem
              (OAI.curvePeriodField.intCast_mem (v t j)) (hξ_mem j)
          obtain ⟨B_k, hB_k⟩ := ih k hk_lt hk_pos μ hμ_lin hμ_mem (ε := ε / 2) (by linarith)
          let cW : ℝ := (|(D : ℝ)|)⁻¹ * C₁ ^ (-((k : ℝ) - 1) - ε / 2)
          have hD_pos : (0 : ℝ) < |(D : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hD_ne)
          have hcW_pos : 0 < cW := by
            refine mul_pos (inv_pos.mpr hD_pos) ?_
            exact Real.rpow_pos_of_pos hC₁_pos _
          let B_exp : ℝ := (cW⁻¹) ^ (2 / ε)
          refine ⟨max 1 (max (C₂ * B_k) B_exp), fun b hb hbW => ?_⟩
          have hb1 : 1 ≤ ‖b‖ := le_trans (le_max_left _ _) hb
          have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le zero_lt_one hb1
          have hb_Bk : C₂ * B_k ≤ ‖b‖ :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
          have hb_exp : B_exp ≤ ‖b‖ :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
          obtain ⟨y, hDb, hy_le, hb_le⟩ := hv_lift b hbW
          have hy_Bk : B_k ≤ ‖y‖ := by
            have h1 : C₂ * B_k ≤ C₂ * ‖y‖ := hb_Bk.trans hb_le
            exact (mul_le_mul_iff_right₀ hC₂_pos).mp h1
          have hy_pos : 0 < ‖y‖ := by
            have hC₂_nn : 0 ≤ C₂ * ‖y‖ := hb_pos.le.trans hb_le
            by_contra hy0
            push Not at hy0
            have hy_eq0 : ‖y‖ = 0 := le_antisymm hy0 (norm_nonneg y)
            rw [hy_eq0, mul_zero] at hb_le
            linarith
          have hIH := hB_k y hy_Bk
          have hsum_rel : ∑ t : Fin k, (y t : ℝ) * μ t =
              (D : ℝ) * ∑ j : Fin r, (b j : ℝ) * ξ j := by
            calc ∑ t : Fin k, (y t : ℝ) * μ t
                = ∑ t : Fin k, ∑ j : Fin r, ((y t : ℝ) * (v t j : ℝ)) * ξ j := by
                  refine Finset.sum_congr rfl fun t _ => ?_
                  simp only [μ, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ j : Fin r, (∑ t : Fin k, (y t : ℝ) * (v t j : ℝ)) * ξ j := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
              _ = ∑ j : Fin r, ((D : ℝ) * (b j : ℝ)) * ξ j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hDb_j : ∑ t : Fin k, (y t : ℝ) * (v t j : ℝ) = (D : ℝ) * (b j : ℝ) := by
                    exact_mod_cast (hDb j).symm
                  rw [hDb_j]
              _ = (D : ℝ) * ∑ j : Fin r, (b j : ℝ) * ξ j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
          have hexp_neg : -((k : ℝ) - 1) - ε / 2 ≤ 0 := by
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
            linarith
          have hy_rpow : (C₁ * ‖b‖) ^ (-((k : ℝ) - 1) - ε / 2) ≤
              ‖y‖ ^ (-((k : ℝ) - 1) - ε / 2) :=
            Real.rpow_le_rpow_of_nonpos hy_pos hy_le hexp_neg
          have hmul_rpow : (C₁ * ‖b‖) ^ (-((k : ℝ) - 1) - ε / 2) =
              C₁ ^ (-((k : ℝ) - 1) - ε / 2) * ‖b‖ ^ (-((k : ℝ) - 1) - ε / 2) :=
            Real.mul_rpow hC₁_pos.le hb_pos.le
          have hD_form : cW * ‖b‖ ^ (-((k : ℝ) - 1) - ε / 2) ≤
              |∑ j : Fin r, (b j : ℝ) * ξ j| := by
            have h1 : (C₁ * ‖b‖) ^ (-((k : ℝ) - 1) - ε / 2) ≤
                |(D : ℝ)| * |∑ j : Fin r, (b j : ℝ) * ξ j| := by
              calc (C₁ * ‖b‖) ^ (-((k : ℝ) - 1) - ε / 2)
                  ≤ ‖y‖ ^ (-((k : ℝ) - 1) - ε / 2) := hy_rpow
                _ ≤ |∑ t : Fin k, (y t : ℝ) * μ t| := hIH
                _ = |(D : ℝ)| * |∑ j : Fin r, (b j : ℝ) * ξ j| := by
                    rw [hsum_rel, abs_mul]
            rw [hmul_rpow] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hD_pos).le
            rw [← mul_assoc, ← mul_assoc (|(D : ℝ)|⁻¹) (|(D : ℝ)|),
              inv_mul_cancel₀ hD_pos.ne', one_mul] at h2
            simpa [cW, mul_assoc] using h2
          have hkr : -((r : ℝ) - 1) - ε / 2 ≤ -((k : ℝ) - 1) - ε / 2 := by
            have hkr_real : (k : ℝ) ≤ r := by exact_mod_cast hk_lt.le
            linarith
          have hmono_k : ‖b‖ ^ (-((r : ℝ) - 1) - ε / 2) ≤ ‖b‖ ^ (-((k : ℝ) - 1) - ε / 2) :=
            Real.rpow_le_rpow_of_exponent_le hb1 hkr
          have hhalf_ge : 1 ≤ cW * ‖b‖ ^ (ε / 2) := by
            have hcW_inv_pos : 0 < cW⁻¹ := inv_pos.mpr hcW_pos
            have hrpow_half : cW⁻¹ ≤ ‖b‖ ^ (ε / 2) := by
              have hle_pow := Real.rpow_le_rpow (Real.rpow_nonneg hcW_inv_pos.le _) hb_exp
                (by linarith : (0 : ℝ) ≤ ε / 2)
              have hinv_cancel : B_exp ^ (ε / 2) = cW⁻¹ := by
                dsimp [B_exp]
                rw [← Real.rpow_mul hcW_inv_pos.le]
                have hmul1 : 2 / ε * (ε / 2) = 1 := by field_simp [hε.ne']
                rw [hmul1, Real.rpow_one]
              rwa [hinv_cancel] at hle_pow
            calc (1 : ℝ) = cW * cW⁻¹ := (mul_inv_cancel₀ hcW_pos.ne').symm
              _ ≤ cW * ‖b‖ ^ (ε / 2) := by gcongr
          calc ‖b‖ ^ (-((r : ℝ) - 1) - ε)
              ≤ (cW * ‖b‖ ^ (ε / 2)) * ‖b‖ ^ (-((r : ℝ) - 1) - ε) :=
                le_mul_of_one_le_left (Real.rpow_nonneg hb_pos.le _) hhalf_ge
            _ = cW * (‖b‖ ^ (ε / 2) * ‖b‖ ^ (-((r : ℝ) - 1) - ε)) := mul_assoc _ _ _
            _ = cW * ‖b‖ ^ (-((r : ℝ) - 1) - ε / 2) := by
                rw [← Real.rpow_add hb_pos]
                congr 2
                ring
            _ ≤ cW * ‖b‖ ^ (-((k : ℝ) - 1) - ε / 2) := by gcongr
            _ ≤ |∑ j : Fin r, (b j : ℝ) * ξ j| := hD_form
      have hU_bound : ∃ B_U : ℝ, ∀ W ∈ U, ∀ b : Fin r → ℤ, B_U ≤ ‖b‖ →
          (fun j => (b j : ℚ)) ∈ W →
          ‖b‖ ^ (-((r : ℝ) - 1) - ε) ≤ |∑ j : Fin r, (b j : ℝ) * ξ j| := by
        clear hU_mem
        induction U using Finset.induction_on with
        | empty => exact ⟨0, fun _ hW => False.elim (Finset.notMem_empty _ hW)⟩
        | insert W U' _ ihU =>
          have hW_prop : W ≠ ⊤ := hU_proper W (Finset.mem_insert_self W U')
          have hU'_prop : ∀ W' ∈ U', W' ≠ ⊤ :=
            fun W' hW' => hU_proper W' (Finset.mem_insert_of_mem hW')
          obtain ⟨B_W, hBW⟩ := hW_bound W hW_prop
          obtain ⟨B_U', hBU'⟩ := ihU hU'_prop
          refine ⟨max B_W B_U', fun W' hW' b hb hbW' => ?_⟩
          rcases Finset.mem_insert.mp hW' with rfl | hmem
          · exact hBW b (le_trans (le_max_left _ _) hb) hbW'
          · exact hBU' W' hmem b (le_trans (le_max_right _ _) hb) hbW'
      obtain ⟨B_U, hBU⟩ := hU_bound
      refine ⟨max 1 B_U, fun b hb => ?_⟩
      have hb1 : 1 ≤ ‖b‖ := le_trans (le_max_left _ _) hb
      have hbU : B_U ≤ ‖b‖ := le_trans (le_max_right _ _) hb
      have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le zero_lt_one hb1
      have hb_ne : b ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hb1
        linarith
      by_cases hin : ∃ W ∈ U, (fun j => (b j : ℚ)) ∈ W
      · obtain ⟨W, hW_in, hbW⟩ := hin
        exact hBU W hW_in b hbU hbW
      · have hprod_gt : ‖b‖ ^ (-(ε / 2)) <
            ∏ i : Fin r, ‖(linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) i‖ := by
          by_contra hle
          push Not at hle
          have hle' : (∏ i : Fin r, ‖(linearFormMatrix ξ).mulVec (fun j => (b j : ℂ)) i‖) *
              (∏ p : (∅ : Finset Nat.Primes), ∏ i : Fin r,
                ‖(B_empty p).mulVec (fun j => (b j : PadicAlgCl p.val.val)) i‖) ≤
              ‖b‖ ^ (-(ε / 2)) := by
            simpa using hle
          exact hin (hU_mem b hb_ne hle')
        have hlin_gt : ‖b‖ ^ (-(ε / 2)) < |∑ j : Fin r, (b j : ℝ) * ξ j| * ‖b‖ ^ (r - 1) :=
          lt_of_lt_of_le hprod_gt (linearFormMatrix_prod_le hr ξ b)
        have hr1_pos : 0 < ‖b‖ ^ (r - 1) := pow_pos hb_pos _
        have hdiv : ‖b‖ ^ (-(ε / 2)) * (‖b‖ ^ ((r - 1 : ℕ) : ℝ))⁻¹ ≤
            |∑ j : Fin r, (b j : ℝ) * ξ j| := by
          have h1 : ‖b‖ ^ (-(ε / 2)) ≤ |∑ j : Fin r, (b j : ℝ) * ξ j| * ‖b‖ ^ ((r - 1 : ℕ) : ℝ) := by
            simpa [Real.rpow_natCast] using hlin_gt.le
          exact (mul_inv_le_iff₀ (by simpa [Real.rpow_natCast] using hr1_pos)).mpr h1
        have hexp_eq : ‖b‖ ^ (-(ε / 2)) * (‖b‖ ^ ((r - 1 : ℕ) : ℝ))⁻¹ =
            ‖b‖ ^ (-((r : ℝ) - 1) - ε / 2) := by
          rw [← Real.rpow_neg hb_pos.le, ← Real.rpow_add hb_pos]
          congr 1
          have hnat : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub hr, Nat.cast_one]
          rw [hnat]
          ring
        have hmono : ‖b‖ ^ (-((r : ℝ) - 1) - ε) ≤ ‖b‖ ^ (-((r : ℝ) - 1) - ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        rw [hexp_eq] at hdiv
        exact hmono.trans hdiv

end SubspaceElimination

/-! ## Headline Theorems: Full Lang–Waldschmidt Conjecture (1978) -/

section MainTheorems

/-- Helper: If `y : Fin n → ℝ` is algebraically independent over `ℚ`, then `1, y₀, ..., y_{n-1}`
are `ℚ`-linearly independent. -/
private lemma linearIndependent_cons_one_of_algebraicIndependent {n : ℕ} {y : Fin n → ℝ}
    (hy : AlgebraicIndependent ℚ y) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum_real : (c 0 : ℝ) + ∑ j : Fin n, (c j.succ : ℝ) * y j = 0 := by
    have h1 := hc
    rw [Fin.sum_univ_succ] at h1
    simpa [Rat.smul_def, Fin.cons_zero, Fin.cons_succ] using h1
  let P : MvPolynomial (Fin n) ℚ :=
    MvPolynomial.C (c 0) + ∑ j : Fin n, MvPolynomial.C (c j.succ) * MvPolynomial.X j
  have haeval : MvPolynomial.aeval y P = 0 := by
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      eq_ratCast]
    exact hsum_real
  have hP0 : P = 0 := hy (by simpa using haeval)
  have hc0 : c 0 = 0 := by
    have hcoeff0 := congrArg (MvPolynomial.coeffAddMonoidHom (0 : Fin n →₀ ℕ)) hP0
    simp only [P, map_add, map_sum, map_zero, MvPolynomial.coeffAddMonoidHom] at hcoeff0
    change (MvPolynomial.C (c 0)).coeff 0 +
      ∑ x : Fin n, (MvPolynomial.C (c x.succ) * MvPolynomial.X x).coeff 0 = 0 at hcoeff0
    simp only [MvPolynomial.coeff_zero_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_X,
      mul_zero, Finset.sum_const_zero, add_zero] at hcoeff0
    exact hcoeff0
  have hc_succ : ∀ j : Fin n, c j.succ = 0 := by
    intro j
    have hcoeffj := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single j 1)) hP0
    simp only [P, map_add, map_sum, map_zero, MvPolynomial.coeffAddMonoidHom] at hcoeffj
    change (MvPolynomial.C (c 0)).coeff (Finsupp.single j 1) +
      ∑ x : Fin n, (MvPolynomial.C (c x.succ) * MvPolynomial.X x).coeff
        (Finsupp.single j 1) = 0 at hcoeffj
    have hne0 : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ 0 := by
      intro h
      have := congrArg (fun f : Fin n →₀ ℕ => f j) h
      simp at this
    rw [MvPolynomial.coeff_C_of_ne_zero hne0, zero_add] at hcoeffj
    have hsum_single : (∑ x : Fin n,
        (MvPolynomial.C (c x.succ) * MvPolynomial.X x).coeff (Finsupp.single j 1)) =
        c j.succ := by
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]
      · intro x _ hx
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single x 1 ≠ Finsupp.single j 1 := by
          intro h
          have := congrArg (fun f : Fin n →₀ ℕ => f x) h
          simp [hx] at this
        simp [hne]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    rwa [hsum_single] at hcoeffj
  intro k
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · exact hc0
  · exact hc_succ j

/-- **Full Homogeneous Lang–Waldschmidt Conjecture (1978)**:
For any positive algebraic numbers `α : Fin m → ℝ` whose logarithms `Real.log (α j)` are
`ℚ`-linearly independent, and any `ε > 0`, for all sufficiently large `b : Fin m → ℤ`,
$$\left|\sum_{j=0}^{m-1} b_j \log \alpha_j\right| \ge \|b\|_\infty^{-(m - 1) - \varepsilon}.$$ -/
theorem lang_waldschmidt_homogeneous (h_subspace : OAI.integer_subspace)
    {m : ℕ} (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_alg : ∀ j, IsAlgebraic ℚ (α j))
    (h_lin : LinearIndependent ℚ (fun j => Real.log (α j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin m → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) - 1) - ε) ≤ |∑ j : Fin m, (b j : ℝ) * Real.log (α j)| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, fun b hb => ?_⟩
    have hb0 : b = 0 := Subsingleton.elim b 0
    rw [hb0, norm_zero] at hb
    linarith
  · exact linear_form_lower_bound_of_curvePeriods h_subspace m hm
      (fun j => Real.log (α j)) h_lin
      (fun j => log_real_algebraic_mem_curvePeriodField (hα_pos j) (hα_alg j)) hε

/-- **Schanuel Linear-Independence Lift for `(1, π, log α₁, ..., log αₘ)`**:
Under `SchanuelConjecture`, if `iπ, log α₁, ..., log αₘ` are `ℚ`-linearly independent for
positive algebraic `α : Fin m → ℝ`, then `1, π, log α₁, ..., log αₘ` are `ℚ`-linearly
independent. -/
theorem linearIndependent_one_pi_logs_of_schanuel (hS : SchanuelConjecture)
    {m : ℕ} (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_alg : ∀ j, IsAlgebraic ℚ (α j))
    (h_lin : LinearIndependent ℚ (Fin.cons (Complex.I * (Real.pi : ℂ))
      (fun j => (Real.log (α j) : ℂ)))) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) (Fin.cons Real.pi (fun j => Real.log (α j)))) := by
  let z : Fin (m + 1) → ℂ :=
    Fin.cons (Complex.I * (Real.pi : ℂ)) (fun j => (Real.log (α j) : ℂ))
  let y : Fin (m + 1) → ℂ :=
    Fin.cons (Real.pi : ℂ) (fun j => (Real.log (α j) : ℂ))
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range y)
  have halg_K : ∀ w ∈ Set.range z ∪ Set.range (Complex.exp ∘ z), IsAlgebraic K w := by
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have hpi_mem : (Real.pi : ℂ) ∈ K :=
          IntermediateField.subset_adjoin ℚ (Set.range y) ⟨0, by simp [y]⟩
        simpa [z] using isAlgebraic_I_mul_of_mem hpi_mem
      · have hlog_mem : (Real.log (α j) : ℂ) ∈ K :=
          IntermediateField.subset_adjoin ℚ (Set.range y) ⟨j.succ, by simp [y]⟩
        simpa [z] using isAlgebraic_of_mem hlog_mem
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · have hexp_pi : Complex.exp (z 0) = (-1 : ℚ) := by
          simp only [z, Fin.cons_zero, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
          norm_num
        change IsAlgebraic K (Complex.exp (z 0))
        rw [hexp_pi]
        exact FormalConjecturesProofs.isAlgebraic_ratCast K (-1)
      · have hexp_log : Complex.exp (z j.succ) = (α j : ℂ) := by
          simp only [z, Fin.cons_succ, ← Complex.ofReal_exp, Real.exp_log (hα_pos j)]
        change IsAlgebraic K (Complex.exp (z j.succ))
        rw [hexp_log]
        exact (hα_alg j).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ) |>.tower_top K
  have hy_indep : AlgebraicIndependent ℚ y :=
    algebraicIndependent_of_schanuel hS z h_lin y halg_K
  have hy_real : AlgebraicIndependent ℚ (Fin.cons Real.pi (fun j => Real.log (α j))) := by
    refine algebraicIndependent_of_complex ?_
    have hcomp : (fun i : Fin (m + 1) =>
        ((Fin.cons Real.pi (fun j => Real.log (α j)) : Fin (m + 1) → ℝ) i : ℂ)) = y := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [y]
    rwa [hcomp]
  exact linearIndependent_cons_one_of_algebraicIndependent hy_real

/-- **Inhomogeneous + `π` Lang–Waldschmidt Conjecture (1978)**:
Combining `SchanuelConjecture` and `OAI.integer_subspace`: whenever `α : Fin m → ℝ` are positive
algebraic numbers such that `iπ, log α₁, ..., log αₘ` are `ℚ`-linearly independent, for any
`ε > 0` and all sufficiently large `b : Fin (m + 2) → ℤ`,
$$\left|b_0 + b_1 \pi + \sum_{j=0}^{m-1} b_{j+2} \log \alpha_j\right| \ge \|b\|_\infty^{-(m + 1) - \varepsilon}.$$ -/
theorem lang_waldschmidt_inhomogeneous_pi
    (h_subspace : OAI.integer_subspace) (hS : SchanuelConjecture)
    {m : ℕ} (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_alg : ∀ j, IsAlgebraic ℚ (α j))
    (h_lin : LinearIndependent ℚ (Fin.cons (Complex.I * (Real.pi : ℂ))
      (fun j => (Real.log (α j) : ℂ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 2) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 1) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * Real.pi +
          ∑ j : Fin m, (b j.succ.succ : ℝ) * Real.log (α j)| := by
  let ξ : Fin (m + 2) → ℝ := Fin.cons (1 : ℝ) (Fin.cons Real.pi (fun j => Real.log (α j)))
  have hξ_lin : LinearIndependent ℚ ξ :=
    linearIndependent_one_pi_logs_of_schanuel hS α hα_pos hα_alg h_lin
  have hξ_mem : ∀ k : Fin (m + 2), (ξ k : ℂ) ∈ OAI.curvePeriodField := by
    intro k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp [ξ]
    · rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨j, rfl⟩
      · dsimp [ξ]
        exact pi_mem_curvePeriodField
      · simpa [ξ] using log_real_algebraic_mem_curvePeriodField (hα_pos j) (hα_alg j)
  obtain ⟨B₀, hB₀⟩ := linear_form_lower_bound_of_curvePeriods h_subspace (m + 2)
    (by omega) ξ hξ_lin hξ_mem hε
  refine ⟨B₀, fun b hb => ?_⟩
  have h := hB₀ b hb
  have hexp_eq : -(((m + 2 : ℕ) : ℝ) - 1) - ε = -((m : ℝ) + 1) - ε := by
    push_cast
    ring
  have hsum_eq : ∑ k : Fin (m + 2), (b k : ℝ) * ξ k =
      (b 0 : ℝ) + (b 1 : ℝ) * Real.pi +
        ∑ j : Fin m, (b j.succ.succ : ℝ) * Real.log (α j) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [ξ, Fin.cons_zero, Fin.cons_succ, mul_one]
    rw [← add_assoc]
    rfl
  rwa [hexp_eq, hsum_eq] at h

/-- Elementary exponential gap: for all `S : ℝ`, `min (1 / 2) (|S| / 2) ≤ |Real.exp S - 1|`. -/
private lemma min_half_abs_le_abs_exp_sub_one (S : ℝ) :
    min (1 / 2 : ℝ) (|S| / 2) ≤ |Real.exp S - 1| := by
  rcases le_or_gt 0 S with hS0 | hS0
  · have hexp_ge : S + 1 ≤ Real.exp S := Real.add_one_le_exp S
    have habs_eq : |Real.exp S - 1| = Real.exp S - 1 := abs_of_nonneg (by linarith)
    rw [habs_eq, abs_of_nonneg hS0]
    exact (min_le_right _ _).trans (by linarith)
  · have hS_neg : S < 0 := hS0
    have hexp_lt : Real.exp S < 1 := Real.exp_lt_one_iff.mpr hS_neg
    have habs_eq : |Real.exp S - 1| = 1 - Real.exp S := by
      rw [abs_of_neg (sub_neg.mpr hexp_lt), neg_sub]
    rw [habs_eq, abs_of_neg hS_neg]
    rcases le_or_gt (-1) S with hS1 | hS1
    · have hexp_neg : 1 - S ≤ Real.exp (-S) := by linarith [Real.add_one_le_exp (-S)]
      have hpos : 0 < 1 - S := by linarith
      have hexp_le : Real.exp S ≤ (1 - S)⁻¹ := by
        rw [Real.exp_neg] at hexp_neg
        simpa using inv_anti₀ hpos hexp_neg
      have hdiv_ge : (-S) / 2 ≤ (-S) / (1 - S) := by
        refine div_le_div_of_nonneg_left (by linarith) hpos (by linarith)
      have hsub_eq : 1 - (1 - S)⁻¹ = (-S) / (1 - S) := by
        field_simp [hpos.ne']
        ring
      refine (min_le_right _ _).trans ?_
      linarith
    · have hexp_1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_m1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        simpa [one_div] using inv_anti₀ (by norm_num) hexp_1
      have hexp_le : Real.exp S ≤ 1 / 2 :=
        (Real.exp_le_exp.mpr hS1.le).trans hexp_m1
      refine (min_le_left _ _).trans ?_
      linarith

/-- **Optimal Exponential Diophantine Gap (Lang–Waldschmidt)**:
For positive algebraic numbers `α : Fin m → ℝ` whose logarithms `Real.log (α j)` are
`ℚ`-linearly independent, and any `ε > 0`, for all sufficiently large `b : Fin m → ℤ`,
$$\left|\prod_{j=0}^{m-1} \alpha_j^{b_j} - 1\right| \ge \|b\|_\infty^{-(m - 1) - \varepsilon}.$$ -/
theorem lang_waldschmidt_exp_gap (h_subspace : OAI.integer_subspace)
    {m : ℕ} (α : Fin m → ℝ) (hα_pos : ∀ j, 0 < α j) (hα_alg : ∀ j, IsAlgebraic ℚ (α j))
    (h_lin : LinearIndependent ℚ (fun j => Real.log (α j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin m → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) - 1) - ε) ≤ |∏ j : Fin m, (α j) ^ (b j) - 1| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, fun b hb => ?_⟩
    have hb0 : b = 0 := Subsingleton.elim b 0
    rw [hb0, norm_zero] at hb
    linarith
  · obtain ⟨B₁, hB₁⟩ := lang_waldschmidt_homogeneous h_subspace α hα_pos hα_alg h_lin
      (ε := ε / 2) (by linarith)
    let B_pow : ℝ := (2 : ℝ) ^ (2 / ε)
    refine ⟨max B₁ (max 2 B_pow), fun b hb => ?_⟩
    have hbB₁ : B₁ ≤ ‖b‖ := le_trans (le_max_left _ _) hb
    have hb2 : 2 ≤ ‖b‖ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
    have hb_pow : B_pow ≤ ‖b‖ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
    have hb1 : 1 ≤ ‖b‖ := by linarith
    have hb_pos : 0 < ‖b‖ := by linarith
    let S : ℝ := ∑ j : Fin m, (b j : ℝ) * Real.log (α j)
    have hprod_exp : (∏ j : Fin m, (α j) ^ (b j)) = Real.exp S := by
      have hterm : ∀ j : Fin m, (α j) ^ (b j) = Real.exp ((b j : ℝ) * Real.log (α j)) := by
        intro j
        rw [← Real.rpow_intCast (α j) (b j), Real.rpow_def_of_pos (hα_pos j), mul_comm]
      simp_rw [hterm, ← Real.exp_sum]
      rfl
    rw [hprod_exp]
    have hgap := min_half_abs_le_abs_exp_sub_one S
    have hpow_half_ge2 : 2 ≤ ‖b‖ ^ (ε / 2) := by
      have hle := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hb_pow
        (by linarith : (0 : ℝ) ≤ ε / 2)
      have hcancel : B_pow ^ (ε / 2) = 2 := by
        dsimp [B_pow]
        rw [← Real.rpow_mul (by norm_num)]
        have h1 : 2 / ε * (ε / 2) = 1 := by field_simp [hε.ne']
        rw [h1, Real.rpow_one]
      rwa [hcancel] at hle
    have hbranch1 : ‖b‖ ^ (-((m : ℝ) - 1) - ε) ≤ 1 / 2 := by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hmono : ‖b‖ ^ (-((m : ℝ) - 1) - ε) ≤ ‖b‖ ^ (-(ε / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
      have hinv : ‖b‖ ^ (-(ε / 2)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hb_pos.le]
        simpa [one_div] using inv_anti₀ (by norm_num) hpow_half_ge2
      exact hmono.trans hinv
    have hbranch2 : ‖b‖ ^ (-((m : ℝ) - 1) - ε) ≤ |S| / 2 := by
      have hS_lb := hB₁ b hbB₁
      have hdiv2 : (1 / 2 : ℝ) * ‖b‖ ^ (-((m : ℝ) - 1) - ε / 2) ≤ |S| / 2 := by linarith
      have h1_le : 1 ≤ (1 / 2 : ℝ) * ‖b‖ ^ (ε / 2) := by linarith
      calc ‖b‖ ^ (-((m : ℝ) - 1) - ε)
          ≤ ((1 / 2 : ℝ) * ‖b‖ ^ (ε / 2)) * ‖b‖ ^ (-((m : ℝ) - 1) - ε) :=
            le_mul_of_one_le_left (Real.rpow_nonneg hb_pos.le _) h1_le
        _ = (1 / 2 : ℝ) * (‖b‖ ^ (ε / 2) * ‖b‖ ^ (-((m : ℝ) - 1) - ε)) := mul_assoc _ _ _
        _ = (1 / 2 : ℝ) * ‖b‖ ^ (-((m : ℝ) - 1) - ε / 2) := by
            rw [← Real.rpow_add hb_pos]
            congr 2
            ring
        _ ≤ |S| / 2 := hdiv2
    exact (le_min hbranch1 hbranch2).trans hgap

end MainTheorems

end TensorConsequences.LangWaldschmidt
