module

public import Mathlib
public import Rohrlich.OAIInterface
public import Rohrlich.LFunctionNonvanishing

/-!
# Chowla and Gun–Murty–Rath Conjectures for Dirichlet L-Values at `s = 1`

Conditional on `OAI.algebraicIndependent_logarithms` (`ComplexLogarithms.lean`), we prove:

1. **Joint Algebraic Independence (`algebraicIndependent_pi_evenPrimitiveL`):**
   Across all moduli `q > 1` simultaneously, the set
   `{π} ∪ {L(χ, 1) : χ primitive even Dirichlet character mod q, q > 1}`
   is algebraically independent over `ℚ̄`.
2. **Transcendence of `L(χ, 1)` (`transcendental_LFunction_one_of_isPrimitive`):**
   For every nontrivial primitive Dirichlet character `χ` (both even and odd),
   `DirichletCharacter.LFunction χ 1` is transcendental over `ℚ̄` (and hence over `ℚ`).
3. **Chowla's Conjecture (`chowla_linearIndependent_qbar`, `chowla_linearIndependent_rat`):**
   The values `{L(χ, 1)}` across all distinct primitive even Dirichlet characters with `q > 1`
   are `ℚ̄`-linearly independent (and hence `ℚ`-linearly independent).
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.DirichletLIndependence

open Complex DirichletCharacter ZMod Filter Topology

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## Verbatim OAI Interface -/

namespace OAI

/-- Exact statement of `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms`
from `ComparatorChallenges/ComplexLogarithms.lean`. -/
def algebraicIndependent_logarithms.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
    LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ

end OAI

/-! ## Algebraic Preliminaries -/

section AlgebraicPreliminaries

private lemma mem_qbar_of_isAlgebraic_qbar {y : ℂ} (hy : IsAlgebraic ℚ̄ y) :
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

private lemma mem_qbar_of_pow_mem_qbar {x : ℂ} {n : ℕ} (hn : 0 < n) (hpow : x ^ n ∈ ℚ̄) :
    x ∈ ℚ̄ := by
  have halg : IsAlgebraic ℚ̄ x := by
    refine ⟨Polynomial.X ^ n - Polynomial.C (⟨x ^ n, hpow⟩ : ℚ̄), ?_, ?_⟩
    · exact (Polynomial.monic_X_pow_sub_C _ hn.ne').ne_zero
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change x ^ n - x ^ n = 0
      exact sub_self _
  exact mem_qbar_of_isAlgebraic_qbar halg

private lemma I_mem_qbar : Complex.I ∈ ℚ̄ := by
  rw [mem_algebraicClosure_iff]
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun p : Polynomial ℚ => p.coeff 0) h
    simp at h0
  · simp [Complex.I_sq]

private lemma dirichletChar_mem_qbar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (a : ZMod q) : χ a ∈ ℚ̄ := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      have hu : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
        simp [← Units.val_pow_eq_pow_val]
      rw [← map_pow, hu, map_one]
    exact mem_qbar_of_pow_mem_qbar Fintype.card_pos (hpow ▸ ℚ̄.one_mem)
  · rw [χ.map_nonunit ha]
    exact ℚ̄.zero_mem

private lemma stdAddChar_mem_qbar {q : ℕ} [NeZero q] (a : ZMod q) :
    (stdAddChar a : ℂ) ∈ ℚ̄ := by
  have hpow : (stdAddChar a : ℂ) ^ q = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff (ZMod q) q q).mpr (dvd_refl q),
      zero_mul, AddChar.map_zero_eq_one]
  exact mem_qbar_of_pow_mem_qbar (NeZero.pos q) (hpow ▸ ℚ̄.one_mem)

private lemma gaussSum_mem_qbar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    gaussSum χ stdAddChar ∈ ℚ̄ := by
  unfold gaussSum
  exact ℚ̄.sum_mem fun a _ => ℚ̄.mul_mem (dirichletChar_mem_qbar χ a) (stdAddChar_mem_qbar a)

/-- `ℚ̄`-linearly independent `ℚ̄`-linear forms in `ℚ̄`-algebraically independent elements
are `ℚ̄`-algebraically independent. -/
private lemma algebraicIndependent_linear_forms
    {n r : ℕ} {x : Fin n → ℂ} (hx : AlgebraicIndependent ℚ̄ x)
    (A : Fin r → (Fin n → ℚ̄)) (hA : LinearIndependent ℚ̄ A) :
    AlgebraicIndependent ℚ̄ (fun i : Fin r => ∑ j : Fin n, (A i j : ℂ) * x j) := by
  classical
  let W : Submodule ℚ̄ (Fin n → ℚ̄) := Submodule.span ℚ̄ (Set.range A)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let L₀ : W →ₗ[ℚ̄] (Fin r → ℚ̄) :=
    { toFun := fun v i => hA.repr v i
      map_add' := fun u v => by ext i; simp [map_add]
      map_smul' := fun c v => by ext i; simp [_root_.map_smul] }
  let L : (Fin n → ℚ̄) →ₗ[ℚ̄] (Fin r → ℚ̄) := L₀.comp (W.projectionOnto W' hW')
  have hLA : ∀ i : Fin r, L (A i) = Pi.single i 1 := by
    intro i
    have hmem : A i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hproj : W.projectionOnto W' hW' (A i) = ⟨A i, hmem⟩ :=
      W.projectionOnto_apply_left hW' ⟨A i, hmem⟩
    ext i'
    simp only [L, LinearMap.comp_apply, hproj, L₀, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearIndependent.repr_eq_single hA i ⟨A i, hmem⟩ rfl]
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  let b : Fin n → Fin r → ℚ̄ := fun j i' => L (Pi.single j 1) i'
  have hb_eq : ∀ i i' : Fin r, ∑ j : Fin n, A i j * b j i' = if i = i' then 1 else 0 := by
    intro i i'
    have hsumA : ∑ j : Fin n, A i j • (Pi.single j (1 : ℚ̄) : Fin n → ℚ̄) = A i := by
      ext j'
      simp [Pi.single_apply]
    calc ∑ j : Fin n, A i j * b j i'
        = (∑ j : Fin n, A i j • L (Pi.single j 1)) i' := by
            simp [b, Finset.sum_apply, smul_eq_mul]
      _ = L (∑ j : Fin n, A i j • (Pi.single j (1 : ℚ̄) : Fin n → ℚ̄)) i' := by
            rw [map_sum]; simp_rw [_root_.map_smul]
      _ = L (A i) i' := by rw [hsumA]
      _ = if i = i' then 1 else 0 := by rw [hLA i]; simp [Pi.single_apply, eq_comm]
  let f : Fin r → MvPolynomial (Fin n) ℚ̄ :=
    fun i => ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j
  let φ : MvPolynomial (Fin n) ℚ̄ →ₐ[ℚ̄] MvPolynomial (Fin r) ℚ̄ :=
    MvPolynomial.aeval (fun j : Fin n => ∑ i' : Fin r, MvPolynomial.C (b j i') * MvPolynomial.X i')
  have hφf : ∀ i : Fin r, φ (f i) = MvPolynomial.X i := by
    intro i
    calc φ (f i)
        = ∑ j : Fin n, MvPolynomial.C (A i j) *
            ∑ i' : Fin r, MvPolynomial.C (b j i') * MvPolynomial.X i' := by
          simp [f, φ]
      _ = ∑ j : Fin n, ∑ i' : Fin r,
            (MvPolynomial.C (A i j) * MvPolynomial.C (b j i')) * MvPolynomial.X i' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => by ring
      _ = ∑ i' : Fin r, MvPolynomial.C (∑ j : Fin n, A i j * b j i') * MvPolynomial.X i' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ => ?_
          simp_rw [← map_mul, ← Finset.sum_mul, ← map_sum]
      _ = MvPolynomial.X i := by
          simp_rw [hb_eq i]
          simp
  let y : Fin r → ℂ := fun i => ∑ j : Fin n, (A i j : ℂ) * x j
  have hcomp_y : (MvPolynomial.aeval x).comp (MvPolynomial.aeval f) = MvPolynomial.aeval y := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [f, y, IntermediateField.algebraMap_apply]
  have hcomp_id : φ.comp (MvPolynomial.aeval f) = AlgHom.id ℚ̄ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [hφf i]
  rw [algebraicIndependent_iff_injective_aeval]
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have hx0 : MvPolynomial.aeval x (MvPolynomial.aeval f P) = 0 := by
    rw [← AlgHom.comp_apply, hcomp_y]
    exact hP
  have hf0 : MvPolynomial.aeval f P = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp hx).eq_iff.mp (by simpa using hx0)
  have hφ0 := congrArg φ hf0
  rw [← AlgHom.comp_apply, hcomp_id, AlgHom.id_apply, map_zero] at hφ0
  exact hφ0

private lemma transcendental_pi_qbar (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    Transcendental ℚ̄ (Real.pi : ℂ) := by
  let ℓ : Fin 1 → ℂ := ![Complex.I * (Real.pi : ℂ)]
  have hexp : ∀ i : Fin 1, Complex.exp (ℓ i) ∈ ℚ̄ := by
    intro i
    fin_cases i
    have h1 : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    simp [ℓ, h1, ℚ̄.neg_mem ℚ̄.one_mem]
  have hlin : LinearIndependent ℚ ℓ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    fin_cases i
    have h0 : (a 0 : ℂ) * (Complex.I * (Real.pi : ℂ)) = 0 := by
      simpa [ℓ, Algebra.smul_def] using ha
    have ha0 : (a 0 : ℂ) = 0 :=
      (mul_eq_zero.mp h0).resolve_right
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact Rat.cast_eq_zero.mp ha0
  have halg : AlgebraicIndependent ℚ̄ ℓ := h_log (Fin 1) ℓ hexp hlin
  have htr : Transcendental ℚ̄ (Complex.I * (Real.pi : ℂ)) := halg.transcendental 0
  intro hpi
  apply htr
  rw [mul_comm]
  exact hpi.mul (isAlgebraic_algebraMap (⟨Complex.I, I_mem_qbar⟩ : ℚ̄))

end AlgebraicPreliminaries

/-! ## Closed Form for `DirichletCharacter.LFunction χ 1` -/

section LFunctionClosedForm

private lemma LFunction_one_mul_gaussSum {q : ℕ} [NeZero q]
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
      rw [ZMod.LFunction_eq_LSeries _ hre, LSeries]
      rw [(ZMod.LSeriesSummable_of_one_lt_re _ hre).tsum_eq_zero_add]
      simp [LSeries.term]
    rw [hL_eq, ← tsum_mul_right]
    have hterm : ∀ n : ℕ,
        χ ((n + 1 : ℕ) : ZMod q) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ) * gaussSum χ⁻¹ stdAddChar =
        ∑ j : ZMod q, χ⁻¹ j * ((stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ)) := by
      intro n
      have hgs_n := gaussSum_mulShift_of_isPrimitive stdAddChar hprim_inv ((n + 1 : ℕ) : ZMod q)
      have hinv_inv : (χ⁻¹)⁻¹ = χ := inv_inv χ
      rw [hinv_inv] at hgs_n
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

private lemma stdAddChar_norm_one {q : ℕ} [NeZero q] (j : ZMod q) :
    ‖(stdAddChar j : ℂ)‖ = 1 := by
  rw [Rohrlich.stdAddChar_eq_exp]
  have h1 : 2 * Real.pi * Complex.I * (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * ((j.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.norm_exp_ofReal_mul_I]

private lemma stdAddChar_neg_eq_conj {q : ℕ} [NeZero q] (j : ZMod q) :
    (stdAddChar (-j) : ℂ) = starRingEnd ℂ (stdAddChar j : ℂ) := by
  have hnorm : ‖(stdAddChar j : ℂ)‖ = 1 := stdAddChar_norm_one j
  have hnsq : Complex.normSq (stdAddChar j : ℂ) = 1 := by
    rw [← Complex.sq_norm, hnorm, one_pow]
  rw [AddChar.map_neg_eq_inv]
  change (stdAddChar j : ℂ)⁻¹ = starRingEnd ℂ (stdAddChar j : ℂ)
  simp [Complex.inv_def, hnsq]

private lemma log_one_sub_add_conj {q : ℕ} [NeZero q] {j : ZMod q} (hj : j ≠ 0) :
    Complex.log (1 - (stdAddChar j : ℂ)) + Complex.log (1 - (stdAddChar (-j) : ℂ)) =
      (2 * Real.log ‖1 - (stdAddChar j : ℂ)‖ : ℂ) := by
  let z : ℂ := stdAddChar j
  have hnorm : ‖z‖ = 1 := stdAddChar_norm_one j
  have hne : z ≠ 1 := Rohrlich.stdAddChar_ne_one_of_ne_zero hj
  have hre_pos : 0 < (1 - z).re := by
    simp only [sub_re, one_re, sub_pos]
    refine lt_of_le_of_ne ((Complex.re_le_norm z).trans hnorm.le) fun hre1 => hne ?_
    have hnsq : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hnorm, one_pow]
    have him : z.im = 0 := by
      have hsq := Complex.normSq_apply z
      nlinarith
    exact Complex.ext hre1 (by simpa using him)
  have harg_ne : (1 - z).arg ≠ Real.pi := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    linarith
  have hconj : 1 - (stdAddChar (-j) : ℂ) = starRingEnd ℂ (1 - z) := by
    rw [stdAddChar_neg_eq_conj j, map_sub, map_one]
  rw [hconj, Complex.log_conj _ harg_ne]
  have hsum := Complex.add_conj (Complex.log (1 - z))
  change Complex.log (1 - z) + starRingEnd ℂ (Complex.log (1 - z)) =
    ((2 * (Complex.log (1 - z)).re : ℝ) : ℂ) at hsum
  rw [Complex.log_re] at hsum
  simpa [z, Complex.ofReal_mul, Complex.ofReal_ofNat] using hsum

private lemma LFunction_one_mul_gaussSum_even {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (heven : χ.Even) :
    χ.LFunction 1 * gaussSum χ⁻¹ stdAddChar =
      - ∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (Real.log ‖1 - (stdAddChar j : ℂ)‖ : ℂ) := by
  have heq := LFunction_one_mul_gaussSum hprim hne
  have heven_inv : χ⁻¹.Even := by
    change χ⁻¹ (-1) = 1
    rw [MulChar.inv_apply_eq_inv', show χ (-1) = 1 from heven, inv_one]
  have hneg_sum :
      (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j))) =
        ∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar (-j))) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun j => ?_
    simp only [Equiv.neg_apply, neg_eq_zero]
    split_ifs with hj
    · rfl
    · have hj_neg : χ⁻¹ (-j) = χ⁻¹ j := by
        rw [← neg_one_mul, map_mul, show χ⁻¹ (-1) = 1 from heven_inv, one_mul]
      rw [hj_neg, neg_neg]
  have hdouble :
      2 * (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j))) =
        2 * (- ∑ j : ZMod q, if j = 0 then 0 else
          χ⁻¹ j * (Real.log ‖1 - (stdAddChar j : ℂ)‖ : ℂ)) := by
    calc 2 * (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j)))
        = (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j))) +
          (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar (-j)))) := by
            rw [← hneg_sum]; ring
      _ = ∑ j : ZMod q, if j = 0 then 0 else
            χ⁻¹ j * (-(Complex.log (1 - stdAddChar j) + Complex.log (1 - stdAddChar (-j)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
      _ = ∑ j : ZMod q, if j = 0 then 0 else
            χ⁻¹ j * (-(2 * (Real.log ‖1 - (stdAddChar j : ℂ)‖ : ℂ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · rfl
            · rw [log_one_sub_add_conj hj]
      _ = 2 * (- ∑ j : ZMod q, if j = 0 then 0 else
            χ⁻¹ j * (Real.log ‖1 - (stdAddChar j : ℂ)‖ : ℂ)) := by
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
  rw [← heq] at hdouble
  exact (mul_eq_mul_left_iff.mp hdouble).resolve_right two_ne_zero

private lemma LFunction_one_eq_mul_pi_of_odd {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ∃ c : ℚ̄, c ≠ 0 ∧ χ.LFunction 1 = (c : ℂ) * (Real.pi : ℂ) := by
  have hne : χ ≠ 1 := by
    intro h1
    have hneg : χ (-1) = -1 := hodd
    rw [h1, MulChar.one_apply (isUnit_one.neg)] at hneg
    norm_num at hneg
  have hodd_inv : χ⁻¹.Odd := by
    change χ⁻¹ (-1) = -1
    rw [MulChar.inv_apply_eq_inv', show χ (-1) = -1 from hodd]
    norm_num
  have hq_ne : q ≠ 1 := fun h1 => hne (DirichletCharacter.level_one' _ h1)
  have heq := LFunction_one_mul_gaussSum hprim hne
  have hneg_sum :
      (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j))) =
        ∑ j : ZMod q, if j = 0 then 0 else (-χ⁻¹ j) * (-Complex.log (1 - stdAddChar (-j))) := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun j => ?_
    simp only [Equiv.neg_apply, neg_eq_zero]
    split_ifs with hj
    · rfl
    · have hj_neg : χ⁻¹ (-j) = -χ⁻¹ j := by
        rw [← neg_one_mul, map_mul, show χ⁻¹ (-1) = -1 from hodd_inv]; ring
      rw [hj_neg, neg_neg, neg_neg]
  let S : ℂ := ∑ j : ZMod q, χ⁻¹ j * ((1 / 2 : ℂ) - (j.val : ℂ) / (q : ℂ))
  have hpair : 2 * (χ.LFunction 1 * gaussSum χ⁻¹ stdAddChar) =
      2 * Real.pi * Complex.I * S := by
    rw [heq]
    calc 2 * (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j)))
        = (∑ j : ZMod q, if j = 0 then 0 else χ⁻¹ j * (-Complex.log (1 - stdAddChar j))) +
          (∑ j : ZMod q, if j = 0 then 0 else (-χ⁻¹ j) * (-Complex.log (1 - stdAddChar (-j)))) := by
            rw [← hneg_sum]; ring
      _ = ∑ j : ZMod q, if j = 0 then 0 else
            χ⁻¹ j * ((-Complex.log (1 - stdAddChar j)) - (-Complex.log (1 - stdAddChar (-j)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
      _ = ∑ j : ZMod q, if j = 0 then 0 else
            χ⁻¹ j * (2 * Real.pi * Complex.I * ((1 / 2 : ℂ) - (j.val : ℂ) / (q : ℂ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · rfl
            · congr 1
              have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj (by
                rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero])
              have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
              have hθ0 : (0 : ℝ) < (j.val : ℝ) / (q : ℝ) := div_pos (Nat.cast_pos.mpr hj_pos) hq_pos
              have hθ1 : (j.val : ℝ) / (q : ℝ) < 1 := by
                rw [div_lt_one hq_pos]; exact_mod_cast ZMod.val_lt j
              have he1 : (stdAddChar j : ℂ) =
                  Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) :=
                Rohrlich.stdAddChar_eq_exp j
              have he2 : (stdAddChar (-j) : ℂ) =
                  Complex.exp (-(2 * Real.pi * Complex.I * (((j.val : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
                rw [AddChar.map_neg_eq_inv, he1, ← Complex.exp_neg]
              rw [he1, he2, Rohrlich.neg_log_sub_neg_log_exp hθ0 hθ1]
              push_cast; ring
      _ = 2 * Real.pi * Complex.I * S := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · subst hj; rw [(χ⁻¹).map_zero' hq_ne]; ring
            · ring
  have hS_ne : S ≠ 0 := Rohrlich.sum_odd_primitive_char_frac_ne_zero hprim.inv hodd_inv
  have hgs_ne : gaussSum χ⁻¹ stdAddChar ≠ 0 :=
    Rohrlich.gaussSum_ne_zero_of_isPrimitive hprim.inv
  have hS_mem : S ∈ ℚ̄ := by
    refine ℚ̄.sum_mem fun j _ => ℚ̄.mul_mem (dirichletChar_mem_qbar χ⁻¹ j) ?_
    exact ℚ̄.sub_mem (ℚ̄.div_mem ℚ̄.one_mem (ℚ̄.natCast_mem 2))
      (ℚ̄.div_mem (ℚ̄.natCast_mem j.val) (ℚ̄.natCast_mem q))
  have hgs_mem : gaussSum χ⁻¹ stdAddChar ∈ ℚ̄ := gaussSum_mem_qbar χ⁻¹
  let c : ℚ̄ := ⟨Complex.I * S / gaussSum χ⁻¹ stdAddChar,
    ℚ̄.div_mem (ℚ̄.mul_mem I_mem_qbar hS_mem) hgs_mem⟩
  refine ⟨c, ?_, ?_⟩
  · intro hc0
    have hc_val : Complex.I * S / gaussSum χ⁻¹ stdAddChar = 0 := congrArg Subtype.val hc0
    exact (div_ne_zero (mul_ne_zero Complex.I_ne_zero hS_ne) hgs_ne) hc_val
  · have hmul : χ.LFunction 1 * gaussSum χ⁻¹ stdAddChar = Real.pi * Complex.I * S := by
      have h2 : 2 * (χ.LFunction 1 * gaussSum χ⁻¹ stdAddChar) = 2 * (Real.pi * Complex.I * S) := by
        simpa [mul_assoc] using hpair
      exact (mul_eq_mul_left_iff.mp h2).resolve_right two_ne_zero
    have hL_eq : χ.LFunction 1 = Real.pi * Complex.I * S / gaussSum χ⁻¹ stdAddChar :=
      eq_div_of_mul_eq hgs_ne hmul
    rw [hL_eq]
    change (Real.pi : ℂ) * Complex.I * S / gaussSum χ⁻¹ stdAddChar =
      (Complex.I * S / gaussSum χ⁻¹ stdAddChar) * (Real.pi : ℂ)
    ring

end LFunctionClosedForm

/-! ## Galois Action on Cyclotomic Logarithms -/

/-- A primitive even Dirichlet character of modulus `q > 1`. -/
structure PrimitiveEvenChar where
  q : ℕ
  hq : 1 < q
  χ : DirichletCharacter ℂ q
  hprim : χ.IsPrimitive
  heven : χ.Even

instance (c : PrimitiveEvenChar) : NeZero c.q :=
  ⟨(lt_trans zero_lt_one c.hq).ne'⟩

section GaloisAction

variable {k : ℕ} (c : Fin k → PrimitiveEvenChar)

private def commonModulus : ℕ := Finset.univ.lcm (fun i : Fin k => (c i).q)

private lemma commonModulus_pos : 0 < commonModulus c := by
  apply Nat.pos_of_ne_zero
  intro h0
  rw [commonModulus, Finset.lcm_eq_zero_iff] at h0
  obtain ⟨i, _, hi⟩ := h0
  exact (lt_trans zero_lt_one (c i).hq).ne' hi

private lemma dvd_commonModulus (i : Fin k) : (c i).q ∣ commonModulus c :=
  Finset.dvd_lcm (Finset.mem_univ i)

private lemma alpha_exp_mem_qbar {N : ℕ} [NeZero N] (b : ZMod N) (hb : b ≠ 0) :
    Complex.exp (Real.log ‖1 - (stdAddChar b : ℂ)‖ : ℂ) ∈ ℚ̄ := by
  have hnorm_pos : 0 < ‖1 - (stdAddChar b : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Rohrlich.stdAddChar_ne_one_of_ne_zero hb).symm)
  have hpow : (Complex.exp (Real.log ‖1 - (stdAddChar b : ℂ)‖ : ℂ)) ^ 2 =
      (1 - (stdAddChar b : ℂ)) * (1 - (stdAddChar (-b) : ℂ)) := by
    have hconj : 1 - (stdAddChar (-b) : ℂ) = starRingEnd ℂ (1 - (stdAddChar b : ℂ)) := by
      rw [stdAddChar_neg_eq_conj b, map_sub, map_one]
    rw [← Complex.ofReal_exp, Real.exp_log hnorm_pos, ← Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← hconj]
  refine mem_qbar_of_pow_mem_qbar (n := 2) (by norm_num) ?_
  rw [hpow]
  exact ℚ̄.mul_mem (ℚ̄.sub_mem ℚ̄.one_mem (stdAddChar_mem_qbar b))
    (ℚ̄.sub_mem ℚ̄.one_mem (stdAddChar_mem_qbar (-b)))

/-- **Key Galois Lemma:** Any `ℚ`-linear relation among `{log ‖1 - ζ_N^b‖ : b ≠ 0}` is
preserved by the cyclotomic Galois action `b ↦ u * b` for every `u : (ZMod N)ˣ`. -/
private lemma galois_relation_preserved {N : ℕ} [NeZero N] (u : (ZMod N)ˣ)
    (f : {b : ZMod N // b ≠ 0} → ℚ)
    (hf : ∑ b : {b : ZMod N // b ≠ 0}, (f b : ℝ) * Real.log ‖1 - (stdAddChar b.1 : ℂ)‖ = 0) :
    ∑ b : {b : ZMod N // b ≠ 0},
      (f b : ℝ) * Real.log ‖1 - (stdAddChar ((u : ZMod N) * b.1) : ℂ)‖ = 0 := by
  let B := {b : ZMod N // b ≠ 0}
  let D : ℕ := ∏ b : B, (f b).den
  have hD_pos : 0 < D := Finset.prod_pos fun b _ => (f b).den_pos
  have hD_dvd : ∀ b : B, (f b).den ∣ D := fun b => Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
  let m : B → ℤ := fun b => (f b).num * ((D / (f b).den : ℕ) : ℤ)
  have hm_eq : ∀ b : B, (m b : ℝ) = (D : ℝ) * (f b : ℝ) := by
    intro b
    have hden_ne : ((f b).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (f b).den_pos.ne'
    have hmul : ((D / (f b).den : ℕ) : ℝ) * ((f b).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hD_dvd b)
    have hq : ((f b).num : ℝ) / ((f b).den : ℝ) = (f b : ℝ) := by
      exact_mod_cast Rat.num_div_den (f b)
    simp only [m, Int.cast_mul, Int.cast_natCast]
    calc ((f b).num : ℝ) * ((D / (f b).den : ℕ) : ℝ)
        = (((D / (f b).den : ℕ) : ℝ) * ((f b).den : ℝ)) * (((f b).num : ℝ) / ((f b).den : ℝ)) := by
            field_simp [hden_ne]
      _ = (D : ℝ) * (f b : ℝ) := by rw [hmul, hq]
  let r : ZMod N → ℝ := fun b => ‖1 - (stdAddChar b : ℂ)‖ ^ 2
  have hr_pos : ∀ b : ZMod N, b ≠ 0 → 0 < r b := fun b hb =>
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Rohrlich.stdAddChar_ne_one_of_ne_zero hb).symm))
  have hr_log : ∀ b : ZMod N, Real.log (r b) = 2 * Real.log ‖1 - (stdAddChar b : ℂ)‖ := by
    intro b
    simp [r, Real.log_pow]
  have hsum_m : ∑ b : B, (m b : ℝ) * Real.log (r b.1) = 0 := by
    calc ∑ b : B, (m b : ℝ) * Real.log (r b.1)
        = (2 * (D : ℝ)) * ∑ b : B, (f b : ℝ) * Real.log ‖1 - (stdAddChar b.1 : ℂ)‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hm_eq b, hr_log b.1]
          ring
      _ = 0 := by rw [hf, mul_zero]
  have hprod_R : ∏ b : B, (r b.1) ^ (m b) = 1 := by
    calc ∏ b : B, (r b.1) ^ (m b)
        = ∏ b : B, Real.exp ((m b : ℝ) * Real.log (r b.1)) := by
          refine Finset.prod_congr rfl fun b _ => ?_
          rw [← Real.rpow_intCast (r b.1) (m b), Real.rpow_def_of_pos (hr_pos b.1 b.2), mul_comm]
      _ = Real.exp (∑ b : B, (m b : ℝ) * Real.log (r b.1)) := (Real.exp_sum _ _).symm
      _ = 1 := by rw [hsum_m, Real.exp_zero]
  let ζ : ZMod N → ℚ̄ := fun a => Rohrlich.OAI.cisQ ((a.val : ℚ) / (N : ℚ))
  have hζ_val : ∀ a : ZMod N, (ζ a : ℂ) = (stdAddChar a : ℂ) := by
    intro a
    simp only [ζ, Rohrlich.OAI.cisQ, Rohrlich.stdAddChar_eq_exp]
    push_cast; rfl
  let xq : ZMod N → ℚ̄ := fun a => (1 - ζ a) * (1 - ζ (-a))
  have hxq_val : ∀ a : ZMod N, (xq a : ℂ) = (r a : ℂ) := by
    intro a
    have hconj : 1 - (stdAddChar (-a) : ℂ) = starRingEnd ℂ (1 - (stdAddChar a : ℂ)) := by
      rw [stdAddChar_neg_eq_conj a, map_sub, map_one]
    simp only [xq, ℚ̄.coe_mul, ℚ̄.coe_sub, ℚ̄.coe_one, hζ_val, hconj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, r]
  have hprod_qbar : ∏ b : B, (xq b.1) ^ (m b) = 1 := by
    apply Subtype.ext
    change (algebraMap ↥ℚ̄ ℂ) (∏ b : B, (xq b.1) ^ (m b)) = (1 : ℂ)
    rw [map_prod]
    have h1 : ∀ b : B, (algebraMap ↥ℚ̄ ℂ) ((xq b.1) ^ (m b)) = (r b.1 : ℂ) ^ (m b) := by
      intro b
      rw [map_zpow₀]
      change (xq b.1 : ℂ) ^ (m b) = _
      rw [hxq_val b.1]
    simp_rw [h1]
    exact_mod_cast hprod_R
  obtain ⟨g, hg⟩ := Rohrlich.OAI.exists_gal_cisQ u
  have hg_ζ : ∀ a : ZMod N, g (ζ a) = ζ ((u : ZMod N) * a) := by
    intro a
    obtain ⟨_, z, hz_eq, hgz_eq⟩ := hg a.val
    have hcis : ζ a = z := by
      ext
      simpa [ζ, Rohrlich.OAI.cisQ] using hz_eq.symm
    ext
    rw [hcis, hgz_eq]
    have hval : ((u : ZMod N) * (a.val : ZMod N)) = (u : ZMod N) * a := by
      rw [ZMod.natCast_zmod_val]
    rw [hval, hζ_val, Rohrlich.stdAddChar_eq_exp]
    push_cast; rfl
  have hg_xq : ∀ a : ZMod N, g (xq a) = xq ((u : ZMod N) * a) := by
    intro a
    simp only [xq, map_mul, map_sub, map_one, hg_ζ, mul_neg]
  have hprod_gal : ∏ b : B, (xq ((u : ZMod N) * b.1)) ^ (m b) = 1 := by
    have h1 := congrArg g hprod_qbar
    rw [map_one, map_prod] at h1
    simpa [map_zpow₀, hg_xq] using h1
  have hprod_R_gal : ∏ b : B, (r ((u : ZMod N) * b.1)) ^ (m b) = 1 := by
    apply Complex.ofReal_injective
    have h1 := congrArg Subtype.val hprod_gal
    change (algebraMap ↥ℚ̄ ℂ) (∏ b : B, xq ((u : ZMod N) * b.1) ^ m b) = (1 : ℂ) at h1
    rw [map_prod] at h1
    have h2 : ∀ b : B, (algebraMap ↥ℚ̄ ℂ) (xq ((u : ZMod N) * b.1) ^ m b) =
        (r ((u : ZMod N) * b.1) : ℂ) ^ (m b) := by
      intro b
      rw [map_zpow₀]
      change (xq ((u : ZMod N) * b.1) : ℂ) ^ (m b) = _
      rw [hxq_val]
    simp_rw [h2] at h1
    exact_mod_cast h1
  have hu_ne : ∀ b : B, (u : ZMod N) * b.1 ≠ 0 := by
    intro b h0
    apply b.2
    calc b.1 = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * b.1) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hsum_m_gal : ∑ b : B, (m b : ℝ) * Real.log (r ((u : ZMod N) * b.1)) = 0 := by
    have hlog := congrArg Real.log hprod_R_gal
    rw [Real.log_one, Real.log_prod fun b _ => zpow_ne_zero _ (hr_pos _ (hu_ne b)).ne'] at hlog
    rw [Finset.sum_congr rfl fun b _ => Real.log_zpow (r ((u : ZMod N) * b.1)) (m b)] at hlog
    exact hlog
  have hfactor : (2 * (D : ℝ)) *
      ∑ b : B, (f b : ℝ) * Real.log ‖1 - (stdAddChar ((u : ZMod N) * b.1) : ℂ)‖ = 0 := by
    rw [← hsum_m_gal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hm_eq b, hr_log ((u : ZMod N) * b.1)]
    ring
  have h2D_ne : (2 * (D : ℝ)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hfactor).resolve_left h2D_ne

end GaloisAction

/-! ## Eigenvector Independence and Main Theorems -/

section MainTheorems

private lemma changeLevel_eq_imp_eq {N : ℕ} [NeZero N] {c₁ c₂ : PrimitiveEvenChar}
    (h₁ : c₁.q ∣ N) (h₂ : c₂.q ∣ N)
    (heq : DirichletCharacter.changeLevel h₁ c₁.χ = DirichletCharacter.changeLevel h₂ c₂.χ) :
    c₁ = c₂ := by
  have hq : c₁.q = c₂.q := by
    have hcond := congrArg DirichletCharacter.conductor heq
    rw [DirichletCharacter.conductor_changeLevel c₁.χ h₁,
      DirichletCharacter.conductor_changeLevel c₂.χ h₂] at hcond
    rw [← c₁.hprim, ← c₂.hprim]
    exact hcond
  rcases c₁ with ⟨q₁, hq1, χ₁, hp1, he1⟩
  rcases c₂ with ⟨q₂, hq2, χ₂, hp2, he2⟩
  dsimp only at hq
  subst hq
  have hχ : χ₁ = χ₂ := DirichletCharacter.changeLevel_injective h₁ heq
  subst hχ
  rfl

private lemma simultaneous_eigenvectors_linearIndependent
    {G K : Type*} [Field K] {m k : ℕ} (S : G → (Fin m → K) →ₗ[K] (Fin m → K))
    (w : Fin k → (Fin m → K)) (hw : ∀ i, w i ≠ 0)
    (χ : Fin k → G → K) (heig : ∀ g i, S g (w i) = χ i g • w i)
    (hdist : ∀ i₁ i₂, i₁ ≠ i₂ → ∃ g, χ i₁ g ≠ χ i₂ g) :
    LinearIndependent K w := by
  classical
  rw [Fintype.linearIndependent_iff]
  have hind : ∀ (n : ℕ) (a : Fin k → K),
      (Finset.univ.filter fun i => a i ≠ 0).card ≤ n →
      ∑ i : Fin k, a i • w i = 0 → ∀ i, a i = 0 := by
    intro n
    induction n with
    | zero =>
      intro a hcard _ i
      have h0 : (Finset.univ.filter fun i => a i ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      by_contra hi
      have hmem : i ∈ Finset.univ.filter (fun i => a i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [h0] at hmem
      exact Finset.notMem_empty i hmem
    | succ n ih =>
      intro a hcard hsum
      let s := Finset.univ.filter fun i => a i ≠ 0
      by_cases hs : s.card ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
        · intro i
          by_contra hi
          have : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [Finset.card_eq_zero.mp h0] at this
          exact Finset.notMem_empty i this
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
          have hsum_single : ∑ i : Fin k, a i • w i = a i₀ • w i₀ := by
            rw [Finset.sum_eq_single i₀]
            · intro i _ hi
              have hni : i ∉ s := by rw [hi₀]; exact Finset.mem_singleton.not.mpr hi
              have hai : a i = 0 := by
                by_contra h
                exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              rw [hai, zero_smul]
            · intro h; exact (h (Finset.mem_univ i₀)).elim
          rw [hsum_single, smul_eq_zero] at hsum
          have ha0 : a i₀ = 0 := hsum.resolve_right (hw i₀)
          have hi₀_mem : i₀ ∈ s := by rw [hi₀]; exact Finset.mem_singleton_self i₀
          exact absurd ha0 (Finset.mem_filter.mp hi₀_mem).2
      · have hgt : 1 < s.card := Nat.lt_of_not_ge hs
        obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨g, hg⟩ := hdist i₀ i₁ hne
        let a' : Fin k → K := fun i => a i * (χ i g - χ i₁ g)
        have hsum' : ∑ i : Fin k, a' i • w i = 0 := by
          have hS := congrArg (fun v => S g v - χ i₁ g • v) hsum
          simp only [map_sum, _root_.map_smul, heig, map_zero, smul_zero, sub_zero,
            Finset.smul_sum] at hS
          rw [← Finset.sum_sub_distrib] at hS
          rw [← hS]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [a', sub_smul, mul_smul, mul_comm (a i)]
          rw [smul_comm (χ i g) (a i) (w i), smul_comm (χ i₁ g) (a i) (w i)]
        let s' := Finset.univ.filter fun i => a' i ≠ 0
        have hs'_sub : s' ⊆ s.erase i₁ := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have ha_ne : a i ≠ 0 := fun h => hi.2 (by simp [a', h])
          have hne_i1 : i ≠ i₁ := fun h => hi.2 (by simp [a', h])
          exact Finset.mem_erase.mpr ⟨hne_i1, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha_ne⟩⟩
        have hcard' : s'.card ≤ n := by
          have hle : s'.card ≤ (s.erase i₁).card := Finset.card_le_card hs'_sub
          have her : (s.erase i₁).card = s.card - 1 := Finset.card_erase_of_mem hi₁
          have hpos : 0 < s.card := lt_trans zero_lt_one hgt
          change s.card ≤ n + 1 at hcard
          omega
        have ha'0 := ih a' hcard' hsum' i₀
        have hai0 : a i₀ = 0 := (mul_eq_zero.mp ha'0).resolve_right (sub_ne_zero.mpr hg)
        exact absurd hai0 (Finset.mem_filter.mp hi₀).2
  intro a hsum
  refine hind k a ?_ hsum
  calc (Finset.univ.filter fun i : Fin k => a i ≠ 0).card
      ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := Finset.card_fin k

/-- **Finite Joint Algebraic Independence:** For any distinct primitive even Dirichlet characters
`χ₁, ..., χₖ` of moduli `q₁, ..., qₖ > 1`, the numbers `π, L(χ₁, 1), ..., L(χₖ, 1)` are
jointly algebraically independent over `ℚ̄`. -/
theorem algebraicIndependent_pi_evenPrimitiveL_fin
    (h_log : OAI.algebraicIndependent_logarithms.{0})
    {k : ℕ} (c : Fin k → PrimitiveEvenChar) (hc : Function.Injective c) :
    AlgebraicIndependent ℚ̄ (Fin.cons (Real.pi : ℂ) (fun i : Fin k => (c i).χ.LFunction 1)) := by
  classical
  let N : ℕ := commonModulus c
  have hN_pos : 0 < N := commonModulus_pos c
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hq_dvd : ∀ i : Fin k, (c i).q ∣ N := dvd_commonModulus c
  let B := {b : ZMod N // b ≠ 0}
  let α : B → ℝ := fun b => Real.log ‖1 - (stdAddChar b.1 : ℂ)‖
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range α)
  have : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range α)
  let m : ℕ := Module.finrank ℚ V
  let e : Module.Basis (Fin m) ℚ V := Module.finBasis ℚ V
  -- Apply `OAI.algebraicIndependent_logarithms` to `{iπ, e₁, ..., eₘ}`:
  let ℓ : Fin (m + 1) → ℂ :=
    Fin.cons (Complex.I * (Real.pi : ℂ)) (fun t : Fin m => ((e t : ℝ) : ℂ))
  have hℓ_exp : ∀ t : Fin (m + 1), Complex.exp (ℓ t) ∈ ℚ̄ := by
    refine Fin.cases ?_ (fun t => ?_)
    · change Complex.exp (Complex.I * (Real.pi : ℂ)) ∈ ℚ̄
      rw [mul_comm, Complex.exp_pi_mul_I]
      exact ℚ̄.neg_mem ℚ̄.one_mem
    · change Complex.exp ((e t : ℝ) : ℂ) ∈ ℚ̄
      have hmem_log : ((e t : ℝ) : ℂ) ∈ Rohrlich.OAI.logSpace := by
        have hv : (e t : ℝ) ∈ V := (e t).2
        generalize (e t : ℝ) = x at hv ⊢
        induction hv using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨b, rfl⟩ := hy
          exact alpha_exp_mem_qbar b.1 b.2
        | zero =>
          change Complex.exp (0 : ℂ) ∈ ℚ̄
          rw [Complex.exp_zero]
          exact ℚ̄.one_mem
        | add x y _ _ hx hy =>
          rw [Complex.ofReal_add]
          exact Rohrlich.OAI.logSpace.add_mem hx hy
        | smul q x _ hx =>
          rw [Rat.smul_def, Complex.ofReal_mul, Complex.ofReal_ratCast]
          simpa [Algebra.smul_def] using Rohrlich.OAI.logSpace.smul_mem q hx
      exact hmem_log
  have hℓ_lin : LinearIndependent ℚ ℓ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_succ] at ha
    have him := congrArg Complex.im ha
    have ha0 : a 0 = 0 := by
      have hsum_im : Complex.im (∑ t : Fin m, a t.succ • ℓ t.succ) = 0 := by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun t _ => ?_
        simp only [ℓ, Fin.cons_succ, Algebra.smul_def]
        rw [show algebraMap ℚ ℂ (a t.succ) = ((a t.succ : ℝ) : ℂ) by simp,
          ← Complex.ofReal_mul, Complex.ofReal_im]
      have him0 : Complex.im (a 0 • ℓ 0) = (a 0 : ℝ) * Real.pi := by
        simp [ℓ, Algebra.smul_def]
      rw [Complex.add_im, him0, hsum_im, add_zero, Complex.zero_im] at him
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hV0 : ∑ t : Fin m, a t.succ • e t = 0 := by
      apply Subtype.ext
      apply Complex.ofReal_injective
      have ha' : ∑ t : Fin m, ((a t.succ : ℝ) : ℂ) * ((e t : ℝ) : ℂ) = 0 := by
        simpa [ha0, ℓ, Algebra.smul_def] using ha
      simpa [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, Complex.ofReal_sum,
        Complex.ofReal_mul] using ha'
    have hat : ∀ t : Fin m, a t.succ = 0 :=
      (Fintype.linearIndependent_iff.mp e.linearIndependent) _ hV0
    intro t
    exact Fin.cases ha0 hat t
  have halg_ℓ : AlgebraicIndependent ℚ̄ ℓ := h_log (Fin (m + 1)) ℓ hℓ_exp hℓ_lin
  -- Galois operators `T_gal u : V →ₗ[ℚ] V` for `u : (ZMod N)ˣ`:
  let act : (ZMod N)ˣ → B → B := fun u b =>
    ⟨(u : ZMod N) * b.1, fun h0 => b.2 (by
      calc b.1 = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ((u : ZMod N) * b.1) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = 0 := by rw [h0, mul_zero])⟩
  let Φ : (B →₀ ℚ) →ₗ[ℚ] V :=
    Finsupp.linearCombination ℚ (fun b : B => (⟨α b, Submodule.subset_span ⟨b, rfl⟩⟩ : V))
  have hΦ_surj : Function.Surjective Φ := by
    have hrange : ∀ x (hx : x ∈ V), (⟨x, hx⟩ : V) ∈ LinearMap.range Φ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact LinearMap.mem_range.mpr ⟨Finsupp.single b 1, by simp [Φ]⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
      | smul q x _ ihx => exact Submodule.smul_mem _ q ihx
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨x, hx⟩ _
    exact hrange x hx
  let T_gal : (ZMod N)ˣ → V →ₗ[ℚ] V := fun u =>
    let Ψ : (B →₀ ℚ) →ₗ[ℚ] V :=
      Finsupp.linearCombination ℚ
        (fun b : B => (⟨α (act u b), Submodule.subset_span ⟨act u b, rfl⟩⟩ : V))
    have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
      intro f hf
      rw [LinearMap.mem_ker] at hf ⊢
      have hfR : ∑ b : B, (f b : ℝ) * α b = 0 := by
        have hval := congrArg Subtype.val hf
        simpa [Φ, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Submodule.coe_sum,
          Submodule.coe_smul, Rat.smul_def] using hval
      have hgal := galois_relation_preserved u (fun b => f b) hfR
      apply Subtype.ext
      simpa [Ψ, act, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Submodule.coe_sum,
        Submodule.coe_smul, Rat.smul_def] using hgal
    ((LinearMap.ker Φ).liftQ Ψ hker).comp (Φ.quotKerEquivOfSurjective hΦ_surj).symm.toLinearMap
  have hT_gal : ∀ (u : (ZMod N)ˣ) (b : B),
      T_gal u ⟨α b, Submodule.subset_span ⟨b, rfl⟩⟩ =
        ⟨α (act u b), Submodule.subset_span ⟨act u b, rfl⟩⟩ := by
    intro u b
    have h1 : (⟨α b, Submodule.subset_span ⟨b, rfl⟩⟩ : V) = Φ (Finsupp.single b 1) := by
      simp [Φ]
    rw [h1]
    simp only [T_gal, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply,
      Finsupp.linearCombination_single, one_smul]
  -- Induced `ℚ̄`-linear operators `S_u` on `Fin m → ℚ̄`:
  let S_u : (ZMod N)ˣ → (Fin m → ℚ̄) →ₗ[ℚ̄] (Fin m → ℚ̄) := fun u =>
    { toFun := fun v t => ∑ s : Fin m, ((e.repr (T_gal u (e s)) t : ℚ) : ℚ̄) * v s
      map_add' := fun v₁ v₂ => by ext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring }
  have hS_repr : ∀ (u : (ZMod N)ˣ) (v : V) (t : Fin m),
      S_u u (fun s => ((e.repr v s : ℚ) : ℚ̄)) t = ((e.repr (T_gal u v) t : ℚ) : ℚ̄) := by
    intro u v t
    have hv : v = ∑ s : Fin m, e.repr v s • e s := (e.sum_repr v).symm
    have hTv : T_gal u v = ∑ s : Fin m, e.repr v s • T_gal u (e s) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      simp_rw [_root_.map_smul]
    have hrepr : e.repr (T_gal u v) t =
        ∑ s : Fin m, e.repr v s * e.repr (T_gal u (e s)) t := by
      rw [hTv]
      change e.equivFun (∑ s : Fin m, e.repr v s • T_gal u (e s)) t = _
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hrepr]
    simp only [S_u, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_sum, Rat.cast_mul]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  -- Embed each `ZMod (c i).q \ {0}` into `B`:
  let d : Fin k → ℕ := fun i => N / (c i).q
  have hd_mul : ∀ i : Fin k, d i * (c i).q = N := fun i => Nat.div_mul_cancel (hq_dvd i)
  have hd_pos : ∀ i : Fin k, 0 < d i := fun i =>
    Nat.div_pos (Nat.le_of_dvd hN_pos (hq_dvd i)) (NeZero.pos (c i).q)
  let b_of : ∀ (i : Fin k) (j : ZMod (c i).q), j ≠ 0 → B := fun i j hj =>
    ⟨((j.val * d i : ℕ) : ZMod N), by
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj (by
        rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero])
      have hlt : j.val * d i < N := by
        calc j.val * d i < (c i).q * d i := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt j) (hd_pos i)
          _ = N := by rw [mul_comm, hd_mul i]
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
      exact (Nat.mul_pos hj_pos (hd_pos i)).ne' hval⟩
  have hb_std : ∀ (i : Fin k) (j : ZMod (c i).q) (hj : j ≠ 0),
      (stdAddChar (b_of i j hj).1 : ℂ) = (stdAddChar j : ℂ) := by
    intro i j hj
    have hlt : j.val * d i < N := by
      calc j.val * d i < (c i).q * d i := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt j) (hd_pos i)
        _ = N := by rw [mul_comm, hd_mul i]
    have hN_eq : (N : ℝ) = ((c i).q : ℝ) * (d i : ℝ) := by
      exact_mod_cast (mul_comm (d i) (c i).q ▸ hd_mul i).symm
    have hd_ne : (d i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd_pos i).ne'
    have hdiv : ((j.val * d i : ℕ) : ℝ) / (N : ℝ) = (j.val : ℝ) / ((c i).q : ℝ) := by
      rw [Nat.cast_mul, hN_eq, mul_div_mul_right _ _ hd_ne]
    rw [Rohrlich.stdAddChar_eq_exp, Rohrlich.stdAddChar_eq_exp]
    simp only [b_of, ZMod.val_natCast_of_lt hlt, hdiv]
  have huq_mul_ne : ∀ (i : Fin k) (uq : (ZMod (c i).q)ˣ) (j : ZMod (c i).q),
      j ≠ 0 → (uq : ZMod (c i).q) * j ≠ 0 := by
    intro i uq j hj h0
    apply hj
    calc j = ((uq⁻¹ : (ZMod (c i).q)ˣ) : ZMod (c i).q) * ((uq : ZMod (c i).q) * j) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hact_b : ∀ (u : (ZMod N)ˣ) (i : Fin k) (j : ZMod (c i).q) (hj : j ≠ 0),
      let uq : (ZMod (c i).q)ˣ := ZMod.unitsMap (hq_dvd i) u
      act u (b_of i j hj) = b_of i ((uq : ZMod (c i).q) * j) (huq_mul_ne i uq j hj) := by
    intro u i j hj uq
    apply Subtype.ext
    change (u : ZMod N) * ((j.val * d i : ℕ) : ZMod N) =
      ((((((uq : ZMod (c i).q) * j).val * d i : ℕ)) : ZMod N))
    have hmod_q : ((uq : ZMod (c i).q) * j).val ≡ (u : ZMod N).val * j.val [MOD (c i).q] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul,
        ZMod.natCast_zmod_val]
      have huq : ((uq : ZMod (c i).q) : ZMod (c i).q) = ZMod.cast (u : ZMod N) := by
        simp [uq, ZMod.unitsMap_val]
      rw [huq, show ZMod.cast (u : ZMod N) = ZMod.castHom (hq_dvd i) (ZMod (c i).q) (u : ZMod N) from rfl]
      conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod N)]
      rw [map_natCast]
    have hmod_N : ((uq : ZMod (c i).q) * j).val * d i ≡ (u : ZMod N).val * j.val * d i [MOD N] := by
      have h := hmod_q.mul_right' (d i)
      rwa [mul_comm (c i).q (d i), hd_mul i] at h
    have hcast_N : (((((uq : ZMod (c i).q) * j).val * d i : ℕ)) : ZMod N) =
        (((u : ZMod N).val * (j.val * d i) : ℕ) : ZMod N) := by
      rw [← mul_assoc]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_N
    rw [hcast_N]
    conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod N)]
    push_cast
    ring
  -- Define eigenvectors `w : Fin k → (Fin m → ℚ̄)`:
  let χq_val : ∀ (i : Fin k) (j : ZMod (c i).q), ℚ̄ :=
    fun i j => ⟨(c i).χ⁻¹ j, dirichletChar_mem_qbar (c i).χ⁻¹ j⟩
  let w : Fin k → (Fin m → ℚ̄) := fun i t =>
    ∑ j : ZMod (c i).q, if hj : j = 0 then 0 else
      χq_val i j * ((e.repr ⟨α (b_of i j hj), Submodule.subset_span ⟨b_of i j hj, rfl⟩⟩ t : ℚ) : ℚ̄)
  have hw_eval : ∀ i : Fin k,
      ∑ t : Fin m, (w i t : ℂ) * ((e t : ℝ) : ℂ) =
        -(c i).χ.LFunction 1 * gaussSum (c i).χ⁻¹ stdAddChar := by
    intro i
    have hne_i : (c i).χ ≠ 1 := by
      intro h1
      have hcond := congrArg DirichletCharacter.conductor h1
      rw [(c i).hprim, DirichletCharacter.conductor_one] at hcond
      exact (c i).hq.ne' hcond
    have heven_eq := LFunction_one_mul_gaussSum_even (c i).hprim hne_i (c i).heven
    rw [neg_mul, heven_eq, neg_neg]
    calc ∑ t : Fin m, (w i t : ℂ) * ((e t : ℝ) : ℂ)
        = ∑ t : Fin m, ∑ j : ZMod (c i).q,
            (if hj : j = 0 then (0 : ℂ) else (c i).χ⁻¹ j *
              ((e.repr ⟨α (b_of i j hj), Submodule.subset_span ⟨b_of i j hj, rfl⟩⟩ t : ℝ) : ℂ) *
              ((e t : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [w, ℚ̄.coe_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · simp
          · simp only [χq_val, ℚ̄.coe_mul]
            push_cast; ring
      _ = ∑ j : ZMod (c i).q, if hj : j = 0 then (0 : ℂ) else (c i).χ⁻¹ j *
            ∑ t : Fin m, ((e.repr ⟨α (b_of i j hj), Submodule.subset_span ⟨b_of i j hj, rfl⟩⟩ t : ℝ) : ℂ) *
              ((e t : ℝ) : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · simp
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ j : ZMod (c i).q, if j = 0 then (0 : ℂ) else
            (c i).χ⁻¹ j * (Real.log ‖1 - (stdAddChar j : ℂ)‖ : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · rfl
          · congr 1
            have hv := congrArg Subtype.val (e.sum_repr
              ⟨α (b_of i j hj), Submodule.subset_span ⟨b_of i j hj, rfl⟩⟩)
            have hvC := congrArg Complex.ofReal hv
            simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def, Complex.ofReal_sum,
              Complex.ofReal_mul] at hvC
            trans (α (b_of i j hj) : ℂ)
            · exact hvC
            · simp [α, hb_std i j hj]
  have hw_ne : ∀ i : Fin k, w i ≠ 0 := by
    intro i hw0
    have hsum0 : ∑ t : Fin m, (w i t : ℂ) * ((e t : ℝ) : ℂ) = 0 := by simp [hw0]
    rw [hw_eval i] at hsum0
    have hne_i : (c i).χ ≠ 1 := by
      intro h1
      have hcond := congrArg DirichletCharacter.conductor h1
      rw [(c i).hprim, DirichletCharacter.conductor_one] at hcond
      exact (c i).hq.ne' hcond
    have hL_ne := DirichletCharacter.LFunction_apply_one_ne_zero hne_i
    have hgs_ne := Rohrlich.gaussSum_ne_zero_of_isPrimitive (c i).hprim.inv
    exact mul_ne_zero (neg_ne_zero.mpr hL_ne) hgs_ne hsum0
  -- Induced characters mod `N`:
  let χ_tilde : Fin k → (ZMod N)ˣ → ℚ̄ := fun i u =>
    ⟨DirichletCharacter.changeLevel (hq_dvd i) (c i).χ u,
      dirichletChar_mem_qbar _ (u : ZMod N)⟩
  have heig : ∀ (u : (ZMod N)ˣ) (i : Fin k), S_u u (w i) = χ_tilde i u • w i := by
    intro u i
    funext t
    simp only [Pi.smul_apply, smul_eq_mul]
    let uq : (ZMod (c i).q)ˣ := ZMod.unitsMap (hq_dvd i) u
    calc S_u u (w i) t
        = ∑ s : Fin m, ((e.repr (T_gal u (e s)) t : ℚ) : ℚ̄) *
            ∑ j : ZMod (c i).q, if hj : j = 0 then 0 else
              χq_val i j * ((e.repr ⟨α (b_of i j hj), Submodule.subset_span ⟨b_of i j hj, rfl⟩⟩ s : ℚ) : ℚ̄) := rfl
      _ = ∑ j : ZMod (c i).q, if hj : j = 0 then 0 else
            χq_val i j * S_u u (fun s => ((e.repr ⟨α (b_of i j hj),
              Submodule.subset_span ⟨b_of i j hj, rfl⟩⟩ s : ℚ) : ℚ̄)) t := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · simp
          · simp only [S_u, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ j : ZMod (c i).q, if hj : j = 0 then 0 else
            χq_val i j * ((e.repr ⟨α (act u (b_of i j hj)),
              Submodule.subset_span ⟨act u (b_of i j hj), rfl⟩⟩ t : ℚ) : ℚ̄) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · rfl
          · rw [hS_repr, hT_gal]
      _ = ∑ j : ZMod (c i).q, if hj : j = 0 then 0 else
            (χ_tilde i u * χq_val i ((uq : ZMod (c i).q) * j)) *
              ((e.repr ⟨α (b_of i ((uq : ZMod (c i).q) * j) (huq_mul_ne i uq j hj)),
                Submodule.subset_span ⟨b_of i ((uq : ZMod (c i).q) * j)
                  (huq_mul_ne i uq j hj), rfl⟩⟩ t : ℚ) : ℚ̄) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hj
          · rfl
          · have hact := hact_b u i j hj
            simp_rw [hact]
            congr 1
            ext
            simp only [ℚ̄.coe_mul, χ_tilde, χq_val]
            rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
            have hcast : ZMod.cast (u : ZMod N) = (uq : ZMod (c i).q) := by
              simp [uq, ZMod.unitsMap_val]
            rw [hcast]
            have hinv_eq : (c i).χ⁻¹ j =
                (c i).χ (uq : ZMod (c i).q) * (c i).χ⁻¹ ((uq : ZMod (c i).q) * j) := by
              rw [map_mul, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv']
              have hunit : (c i).χ (uq : ZMod (c i).q) ≠ 0 := by
                refine left_ne_zero_of_mul_eq_one (b := (c i).χ (uq⁻¹ : (ZMod (c i).q)ˣ)) ?_
                rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
              field_simp [hunit]
            exact hinv_eq
      _ = χ_tilde i u * w i t := by
          have hbij : ∀ j : ZMod (c i).q,
              (if hj : j = 0 then (0 : ℚ̄) else
                (χ_tilde i u * χq_val i ((uq : ZMod (c i).q) * j)) *
                  ((e.repr ⟨α (b_of i ((uq : ZMod (c i).q) * j) (huq_mul_ne i uq j hj)),
                    Submodule.subset_span ⟨b_of i ((uq : ZMod (c i).q) * j)
                      (huq_mul_ne i uq j hj), rfl⟩⟩ t : ℚ) : ℚ̄)) =
              χ_tilde i u * (if hj' : (uq : ZMod (c i).q) * j = 0 then 0 else
                χq_val i ((uq : ZMod (c i).q) * j) *
                  ((e.repr ⟨α (b_of i ((uq : ZMod (c i).q) * j) hj'),
                    Submodule.subset_span ⟨b_of i ((uq : ZMod (c i).q) * j) hj', rfl⟩⟩ t : ℚ) : ℚ̄)) := by
            intro j
            by_cases hj : j = 0
            · subst hj; simp
            · have hj' : (uq : ZMod (c i).q) * j ≠ 0 := huq_mul_ne i uq j hj
              simp only [hj, hj', ↓reduceDIte]
              ring
          simp_rw [hbij, ← Finset.mul_sum]
          congr 1
          exact Fintype.sum_equiv (MulAction.toPerm uq) _ _ fun j => rfl
  have hw_lin : LinearIndependent ℚ̄ w := by
    refine simultaneous_eigenvectors_linearIndependent S_u w hw_ne χ_tilde heig ?_
    intro i₁ i₂ hne
    by_contra hsame
    push Not at hsame
    have heq_char : DirichletCharacter.changeLevel (hq_dvd i₁) (c i₁).χ =
        DirichletCharacter.changeLevel (hq_dvd i₂) (c i₂).χ := by
      ext a
      exact congrArg Subtype.val (hsame a)
    exact hne (hc (changeLevel_eq_imp_eq (hq_dvd i₁) (hq_dvd i₂) heq_char))
  -- Build the linear matrix `A : Fin (k + 1) → Fin (m + 1) → ℚ̄` expressing `(π, L(χᵢ, 1))` in `ℓ`:
  let γ : Fin k → ℚ̄ := fun i =>
    ⟨-(gaussSum (c i).χ⁻¹ stdAddChar)⁻¹,
      ℚ̄.neg_mem (ℚ̄.inv_mem (gaussSum_mem_qbar (c i).χ⁻¹))⟩
  have hγ_ne : ∀ i : Fin k, γ i ≠ 0 := by
    intro i h0
    have hval := congrArg Subtype.val h0
    change -(gaussSum (c i).χ⁻¹ stdAddChar)⁻¹ = (0 : ℂ) at hval
    rw [neg_eq_zero, inv_eq_zero] at hval
    exact Rohrlich.gaussSum_ne_zero_of_isPrimitive (c i).hprim.inv hval
  let A : Fin (k + 1) → (Fin (m + 1) → ℚ̄) :=
    Fin.cons (Fin.cons ⟨-Complex.I, ℚ̄.neg_mem I_mem_qbar⟩ (fun _ => 0))
      (fun i => Fin.cons 0 (fun t => γ i * w i t))
  have hA_lin : LinearIndependent ℚ̄ A := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha0 : a 0 = 0 := by
      have h0 := congrFun ha 0
      rw [Fin.sum_univ_succ] at h0
      have hrest : ∑ i : Fin k, (a i.succ • A i.succ) 0 = 0 := by
        refine Finset.sum_eq_zero fun i _ => by simp [A]
      rw [Pi.add_apply, Finset.sum_apply, hrest, add_zero] at h0
      simp only [Pi.smul_apply, smul_eq_mul, A, Fin.cons_zero] at h0
      have hI_ne : (⟨-Complex.I, ℚ̄.neg_mem I_mem_qbar⟩ : ℚ̄) ≠ 0 := by
        intro h
        exact Complex.I_ne_zero (neg_eq_zero.mp (congrArg Subtype.val h))
      exact (mul_eq_zero.mp h0).resolve_right hI_ne
    have htail : ∑ i : Fin k, (a i.succ * γ i) • w i = 0 := by
      funext t
      have ht := congrFun ha t.succ
      rw [Fin.sum_univ_succ] at ht
      simp only [ha0, zero_smul, Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, A, Fin.cons_succ] at ht
      simpa [mul_assoc] using ht
    have htail0 := (Fintype.linearIndependent_iff.mp hw_lin) _ htail
    refine Fin.cases ha0 (fun i => ?_)
    exact (mul_eq_zero.mp (htail0 i)).resolve_right (hγ_ne i)
  have halg_forms := algebraicIndependent_linear_forms halg_ℓ A hA_lin
  have hforms_eq : (fun i : Fin (k + 1) => ∑ j : Fin (m + 1), (A i j : ℂ) * ℓ j) =
      Fin.cons (Real.pi : ℂ) (fun i : Fin k => (c i).χ.LFunction 1) := by
    ext i
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Fin.sum_univ_succ]
      simp only [A, ℓ, Fin.cons_zero, Fin.cons_succ]
      have hzero : ∑ x : Fin m, ((0 : ℚ̄) : ℂ) * ((e x : ℝ) : ℂ) = 0 := by simp
      rw [hzero, add_zero]
      change (-Complex.I) * (Complex.I * (Real.pi : ℂ)) = (Real.pi : ℂ)
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    · rw [Fin.sum_univ_succ]
      simp only [A, ℓ, Fin.cons_succ, Fin.cons_zero, ℚ̄.coe_zero, zero_mul, zero_add,
        ℚ̄.coe_mul, γ]
      calc ∑ t : Fin m, -(gaussSum (c i').χ⁻¹ stdAddChar)⁻¹ * (w i' t : ℂ) * ((e t : ℝ) : ℂ)
          = -(gaussSum (c i').χ⁻¹ stdAddChar)⁻¹ * ∑ t : Fin m, (w i' t : ℂ) * ((e t : ℝ) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = -(gaussSum (c i').χ⁻¹ stdAddChar)⁻¹ *
              (-(c i').χ.LFunction 1 * gaussSum (c i').χ⁻¹ stdAddChar) := by
            rw [hw_eval i']
        _ = (c i').χ.LFunction 1 := by
            have hgs_ne := Rohrlich.gaussSum_ne_zero_of_isPrimitive (c i').hprim.inv
            field_simp [hgs_ne]
  rwa [hforms_eq] at halg_forms

/-- **Gun–Murty–Rath / Chowla Algebraic Independence Theorem (All Moduli Simultaneously):**
Assuming `OAI.algebraicIndependent_logarithms`, the set
`{π} ∪ {L(χ, 1) : χ primitive even Dirichlet character, q_χ > 1}`
is jointly algebraically independent over `ℚ̄`. -/
theorem algebraicIndependent_pi_evenPrimitiveL
    (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    AlgebraicIndependent ℚ̄
      (Option.elim · (Real.pi : ℂ) (fun c : PrimitiveEvenChar => c.χ.LFunction 1)) := by
  classical
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  let s : Finset PrimitiveEvenChar :=
    ht.toFinset.preimage some (Option.some_injective _).injOn
  let e : s ≃ Fin s.card := s.equivFin
  let c : Fin s.card → PrimitiveEvenChar := fun i => (e.symm i).1
  have hc : Function.Injective c := Subtype.val_injective.comp e.symm.injective
  have hfin := algebraicIndependent_pi_evenPrimitiveL_fin h_log c hc
  let ι_map : t → Fin (s.card + 1) := fun
    | ⟨none, _⟩ => 0
    | ⟨some ch, hx⟩ => Fin.succ (e ⟨ch, Finset.mem_preimage.mpr (ht.mem_toFinset.mpr hx)⟩)
  have hι_inj : Function.Injective ι_map := by
    rintro ⟨_ | ch₁, hx₁⟩ ⟨_ | ch₂, hx₂⟩ h
    · rfl
    · exact absurd h.symm (Fin.succ_ne_zero _)
    · exact absurd h (Fin.succ_ne_zero _)
    · have hsuc := Fin.succ_inj.mp h
      have heq := congrArg Subtype.val (e.injective hsuc)
      exact Subtype.ext (congrArg some heq)
  have hcomp := hfin.comp ι_map hι_inj
  convert hcomp using 1
  ext ⟨_ | ch, hx⟩
  · rfl
  · dsimp [ι_map]
    simp only [Fin.cons_succ, c]
    exact (congrArg (fun x : s => DirichletCharacter.LFunction x.1.χ 1)
      (e.symm_apply_apply ⟨ch, Finset.mem_preimage.mpr (ht.mem_toFinset.mpr hx)⟩)).symm

/-- **Transcendence of `L(χ, 1)` for Every Nontrivial Primitive Dirichlet Character:**
Assuming `OAI.algebraicIndependent_logarithms`, for every primitive Dirichlet character `χ`
modulo `q` with `χ ≠ 1` (both even and odd), `DirichletCharacter.LFunction χ 1` is
transcendental over `ℚ̄` (and hence over `ℚ`). -/
theorem transcendental_LFunction_one_of_isPrimitive
    (h_log : OAI.algebraicIndependent_logarithms.{0})
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    Transcendental ℚ̄ (χ.LFunction 1) := by
  rcases χ.even_or_odd with heven | hodd
  · have hq : 1 < q := by
      have hq0 : q ≠ 0 := NeZero.ne q
      have hq1 : q ≠ 1 := fun h1 => hne (DirichletCharacter.level_one' χ h1)
      omega
    let ch : PrimitiveEvenChar := ⟨q, hq, χ, hprim, heven⟩
    exact (algebraicIndependent_pi_evenPrimitiveL h_log).transcendental (some ch)
  · obtain ⟨c, hc0, heq⟩ := LFunction_one_eq_mul_pi_of_odd hprim hodd
    have hpi : Transcendental ℚ̄ (Real.pi : ℂ) := transcendental_pi_qbar h_log
    intro halg
    apply hpi
    rw [heq] at halg
    have hpi_eq : (Real.pi : ℂ) = ((c⁻¹ : ℚ̄) : ℂ) * ((c : ℂ) * (Real.pi : ℂ)) := by
      rw [← mul_assoc, ← ℚ̄.coe_mul, inv_mul_cancel₀ hc0, ℚ̄.coe_one, one_mul]
    rw [hpi_eq]
    exact (isAlgebraic_algebraMap (c⁻¹ : ℚ̄)).mul halg

/-- **Transcendence over `ℚ` of `L(χ, 1)` for Every Nontrivial Primitive Character.** -/
theorem transcendental_rat_LFunction_one_of_isPrimitive
    (h_log : OAI.algebraicIndependent_logarithms.{0})
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) :
    Transcendental ℚ (χ.LFunction 1) := by
  intro halg
  exact transcendental_LFunction_one_of_isPrimitive h_log hprim hne
    (halg.extendScalars (FaithfulSMul.algebraMap_injective ℚ ℚ̄))

/-- **Chowla's Conjecture over `ℚ̄`:** The values `{L(χ, 1)}` across all distinct primitive even
Dirichlet characters with `q > 1` are `ℚ̄`-linearly independent. -/
theorem chowla_linearIndependent_qbar
    (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    LinearIndependent ℚ̄ (fun c : PrimitiveEvenChar => c.χ.LFunction 1) :=
  ((algebraicIndependent_pi_evenPrimitiveL h_log).linearIndependent).comp
    some (Option.some_injective _)

/-- **Chowla's Conjecture over `ℚ`:** The values `{L(χ, 1)}` across all distinct primitive even
Dirichlet characters with `q > 1` are `ℚ`-linearly independent. -/
theorem chowla_linearIndependent_rat
    (h_log : OAI.algebraicIndependent_logarithms.{0}) :
    LinearIndependent ℚ (fun c : PrimitiveEvenChar => c.χ.LFunction 1) :=
  (chowla_linearIndependent_qbar h_log).restrict_scalars' ℚ

end MainTheorems

end TensorConsequences.DirichletLIndependence
