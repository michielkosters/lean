import Mathlib.RingTheory.Length
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exact DVR Length and Block-Determinant Theory

This file develops exact length theory for modules over a discrete valuation ring `R`
(in particular `R = (ℤ₂⟦T⟧)_{(2)}` with uniformizer `π = 2`):

1. `length_add_of_shortExact`: Additivity of `Module.length` on short exact sequences.
2. `length_alt_sum_six_term`: Alternating sum identity for `Module.length` on 6-term exact sequences.
3. `length_quotient_span_singleton`: `Module.length R (R ⧸ Ideal.span {r}) = addVal R r`.
4. `length_cokernel_eq_val_det`: Smith normal form determinant-to-length theorem for any
   nonsingular square matrix `A` over a DVR `R`:
   `Module.length R ((ι → R) ⧸ LinearMap.range A.mulVecLin) = addVal R A.det`.
5. `length_ker_mod_span_eq_val_det_add_coker`: Two-term free complex block-determinant theorem
   matching OpenAI's `Generates` specification in `Kato/Cohom.lean`.
-/

namespace IwasawaP2

open Matrix Submodule IsDiscreteValuationRing

section ExactSequences

variable {R : Type*} [CommRing R]

/-- Additivity of `Module.length` on a short exact sequence `0 → A → B → C → 0`. -/
theorem length_add_of_shortExact
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) :
    Module.length R B = Module.length R A + Module.length R C :=
  Module.length_eq_add_of_exact f g hf hg hfg

/-- For any linear map `f : M →ₗ[R] N`, `length M = length (ker f) + length (range f)`. -/
lemma length_eq_length_ker_add_length_range
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) :
    Module.length R M = Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) := by
  refine Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.rangeRestrict f)
    (Submodule.subtype_injective _) (LinearMap.surjective_rangeRestrict f) ?_
  rw [LinearMap.exact_iff]
  ext x
  simp [LinearMap.mem_ker]

/-- Alternating sum of `Module.length` on a 6-term exact sequence
`0 → M₀ → M₁ → M₂ → M₃ → M₄ → M₅ → 0`.
Stated without subtraction so it holds unconditionally in `ℕ∞`. -/
theorem length_alt_sum_six_term
    {M₀ M₁ M₂ M₃ M₄ M₅ : Type*}
    [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
    [Module R M₀] [Module R M₁] [Module R M₂]
    [Module R M₃] [Module R M₄] [Module R M₅]
    (f₀ : M₀ →ₗ[R] M₁) (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃)
    (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
    (hf₀ : Function.Injective f₀)
    (h₀₁ : Function.Exact f₀ f₁)
    (h₁₂ : Function.Exact f₁ f₂)
    (h₂₃ : Function.Exact f₂ f₃)
    (h₃₄ : Function.Exact f₃ f₄)
    (hf₄ : Function.Surjective f₄) :
    Module.length R M₀ + Module.length R M₂ + Module.length R M₄ =
      Module.length R M₁ + Module.length R M₃ + Module.length R M₅ := by
  have h1 : Module.length R M₁ =
      Module.length R M₀ + Module.length R (LinearMap.range f₁) := by
    have hk : LinearMap.ker f₁ = LinearMap.range f₀ := LinearMap.exact_iff.mp h₀₁
    rw [length_eq_length_ker_add_length_range f₁, hk,
      (LinearEquiv.ofInjective f₀ hf₀).length_eq]
  have h2 : Module.length R M₂ =
      Module.length R (LinearMap.range f₁) + Module.length R (LinearMap.range f₂) := by
    have hk : LinearMap.ker f₂ = LinearMap.range f₁ := LinearMap.exact_iff.mp h₁₂
    rw [length_eq_length_ker_add_length_range f₂, hk]
  have h3 : Module.length R M₃ =
      Module.length R (LinearMap.range f₂) + Module.length R (LinearMap.range f₃) := by
    have hk : LinearMap.ker f₃ = LinearMap.range f₂ := LinearMap.exact_iff.mp h₂₃
    rw [length_eq_length_ker_add_length_range f₃, hk]
  have h4 : Module.length R M₄ =
      Module.length R (LinearMap.range f₃) + Module.length R M₅ := by
    have hk : LinearMap.ker f₄ = LinearMap.range f₃ := LinearMap.exact_iff.mp h₃₄
    have hr : LinearMap.range f₄ = ⊤ := LinearMap.range_eq_top.mpr hf₄
    rw [length_eq_length_ker_add_length_range f₄, hk, hr, Module.length_top]
  rw [h1, h2, h3, h4]
  abel

end ExactSequences

section DVRSmithLength

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- A discrete valuation ring has infinite length over itself. -/
lemma length_self_eq_top_of_dvr : Module.length R R = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]
  intro n
  have hle : Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ n) ≤ Module.length R R :=
    Module.length_le_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  rwa [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R n] at hle

/-- Over a DVR `R`, the length of `R ⧸ (r)` equals the additive valuation `addVal R r`. -/
theorem length_quotient_span_singleton (r : R) :
    Module.length R (R ⧸ Ideal.span ({r} : Set R)) = IsDiscreteValuationRing.addVal R r := by
  by_cases hr : r = 0
  · subst hr
    rw [IsDiscreteValuationRing.addVal_zero, Ideal.span_singleton_zero]
    rw [(Submodule.quotEquivOfEqBot ⊥ rfl).length_eq, length_self_eq_top_of_dvr]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
    have hval : IsDiscreteValuationRing.addVal R ((u : R) * ϖ ^ n) = n :=
      IsDiscreteValuationRing.addVal_def' u hϖ n
    rw [hval]
    have hspan : Ideal.span ({(u : R) * ϖ ^ n} : Set R) = IsLocalRing.maximalIdeal R ^ n := by
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, mul_comm,
        Ideal.span_singleton_mul_right_unit u.isUnit]
    rw [hspan, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R n]

/-- Additive valuation of a finite product is the sum of additive valuations. -/
lemma addVal_prod {ι : Type*} (s : Finset ι) (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, IsDiscreteValuationRing.addVal_mul, ih]

omit [IsDiscreteValuationRing R] in
/-- For a nonsingular square matrix `A` over a domain, `A.mulVecLin` is injective. -/
lemma mulVecLin_injective_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι R} (hdet : A.det ≠ 0) :
    Function.Injective A.mulVecLin := by
  intro x y hxy
  have h0 : A *ᵥ (x - y) = 0 := by
    change A *ᵥ x = A *ᵥ y at hxy
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hadj : A.adjugate *ᵥ (A *ᵥ (x - y)) = 0 := by rw [h0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have hxy0 : x - y = 0 := by
    ext i
    have hi : A.det * (x - y) i = 0 := congr_fun hadj i
    exact (mul_eq_zero.mp hi).resolve_left hdet
  exact sub_eq_zero.mp hxy0

/-- Smith normal form / determinant-to-length theorem over a DVR `R`:
For any `ι × ι` matrix `A` over `R` with `A.det ≠ 0`, the length of the cokernel
`(ι → R) ⧸ range (A.mulVecLin)` equals `addVal R A.det`. -/
theorem length_cokernel_eq_val_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (hdet : A.det ≠ 0) :
    Module.length R ((ι → R) ⧸ LinearMap.range A.mulVecLin) =
      IsDiscreteValuationRing.addVal R A.det := by
  let N : Submodule R (ι → R) := LinearMap.range A.mulVecLin
  have hinj : Function.Injective A.mulVecLin := mulVecLin_injective_of_det_ne_zero hdet
  let eN : (ι → R) ≃ₗ[R] N := LinearEquiv.ofInjective A.mulVecLin hinj
  have hrank : Module.finrank R N = Module.finrank R (ι → R) := eN.symm.finrank_eq
  let b : Module.Basis ι R (ι → R) := Pi.basisFun R ι
  let a : ι → R := N.smithNormalFormCoeffs b hrank
  let b' : Module.Basis ι R (ι → R) := N.smithNormalFormTopBasis b hrank
  let ab : Module.Basis ι R N := N.smithNormalFormBotBasis b hrank
  -- Step 1: Length of cokernel equals sum of valuations of Smith coefficients
  have hlen : Module.length R ((ι → R) ⧸ N) =
      IsDiscreteValuationRing.addVal R (∏ i : ι, a i) := by
    rw [(N.quotientEquivPiSpan b hrank).length_eq, Module.length_pi_of_fintype, addVal_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact length_quotient_span_singleton (a i)
  -- Step 2: `A.det` is associated to `∏ i, a i`
  have hassoc : Associated A.det (∏ i : ι, a i) := by
    rw [← LinearMap.det_toLin' A, ← Matrix.det_diagonal, ← LinearMap.det_toLin b']
    let e : (ι → R) ≃ₗ[R] (ι → R) := (b'.equiv ab (Equiv.refl ι)).trans eN.symm
    refine (LinearMap.associated_det_of_eq_comp e _ _ ?_).symm
    simp_rw [← LinearEquiv.coe_toLinearMap, ← LinearMap.comp_apply, ← LinearMap.ext_iff]
    apply b'.ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.trans_apply,
      Module.Basis.equiv_apply, Equiv.refl_apply, Matrix.toLin_apply, Module.Basis.repr_self,
      Finsupp.single_eq_pi_single, Matrix.diagonal_mulVec_single, Pi.single_apply, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, Matrix.toLin'_apply']
    have hmem : A.mulVecLin (eN.symm (ab i)) = (ab i : ι → R) := by
      have h := eN.apply_symm_apply (ab i)
      exact congr_arg Subtype.val h
    rw [hmem]
    exact (N.smithNormalFormBotBasis_def b hrank i).symm
  rw [hlen, (IsDiscreteValuationRing.addVal_eq_iff_associated A.det (∏ i, a i)).mpr hassoc]

/-- The cokernel of a nonsingular square matrix over a DVR has finite length. -/
lemma length_cokernel_ne_top_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (hdet : A.det ≠ 0) :
    Module.length R ((ι → R) ⧸ LinearMap.range A.mulVecLin) ≠ ⊤ := by
  rw [length_cokernel_eq_val_det A hdet, ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
  exact hdet

end DVRSmithLength

section BlockDeterminant

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- General two-term free complex block-determinant theorem over a DVR `R`:
Given `e : I ⊕ K ≃ J`, `A : Matrix K J R`, `X : Matrix J I R`, `T : Matrix J K R`, and `b : R`
with `b ≠ 0`, `A * X = 0`, `(A * T).det ≠ 0`, and
`Associated (((X.fromCols T).submatrix e id).det) (b * (A * T).det)`,
we have:
`length_R (ker(A) ⧸ im(X)) = addVal R b + length_R (coker(A))`. -/
theorem length_ker_mod_range_eq_val_det_add_coker
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : I ⊕ K ≃ J)
    (A : Matrix K J R) (X : Matrix J I R) (T : Matrix J K R) (b : R)
    (hb : b ≠ 0)
    (hAX : A * X = 0)
    (hAT : (A * T).det ≠ 0)
    (hdet : Associated (((X.fromCols T).submatrix e id).det) (b * (A * T).det)) :
    Module.length R
      (LinearMap.ker A.mulVecLin ⧸
        (LinearMap.range X.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype) =
      IsDiscreteValuationRing.addVal R b +
        Module.length R ((K → R) ⧸ LinearMap.range A.mulVecLin) := by
  let M : Matrix J (I ⊕ K) R := X.fromCols T
  let M' : Matrix (I ⊕ K) (I ⊕ K) R := M.submatrix e id
  have hM'det : M'.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hdet
    rw [h0, zero_mul] at hu
    exact mul_ne_zero hb hAT hu.symm
  -- Step 1: Length of `(J → R) ⧸ range M.mulVecLin` equals `addVal b + addVal (A*T).det`
  have hlenM : Module.length R ((J → R) ⧸ LinearMap.range M.mulVecLin) =
      IsDiscreteValuationRing.addVal R b + IsDiscreteValuationRing.addVal R (A * T).det := by
    let eqvJ : (J → R) ≃ₗ[R] (I ⊕ K → R) := LinearEquiv.funCongrLeft R R e
    have hmap : Submodule.map (eqvJ : (J → R) →ₗ[R] (I ⊕ K → R)) (LinearMap.range M.mulVecLin) =
        LinearMap.range M'.mulVecLin := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe, eqvJ,
        LinearEquiv.funCongrLeft_apply]
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨z, ?_⟩
        ext i
        simp [M', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      · rintro ⟨z, rfl⟩
        refine ⟨M *ᵥ z, ⟨z, rfl⟩, ?_⟩
        ext i
        simp [M', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hquot : ((J → R) ⧸ LinearMap.range M.mulVecLin) ≃ₗ[R]
        ((I ⊕ K → R) ⧸ LinearMap.range M'.mulVecLin) :=
      Submodule.Quotient.equiv _ _ eqvJ hmap
    rw [hquot.length_eq, length_cokernel_eq_val_det M' hM'det,
      (IsDiscreteValuationRing.addVal_eq_iff_associated M'.det (b * (A * T).det)).mpr hdet,
      IsDiscreteValuationRing.addVal_mul]
  -- Helper: `range M.mulVecLin = range X.mulVecLin ⊔ range T.mulVecLin`
  have hrangeM : LinearMap.range M.mulVecLin =
      LinearMap.range X.mulVecLin ⊔ LinearMap.range T.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨X *ᵥ (z ∘ Sum.inl), ⟨z ∘ Sum.inl, rfl⟩,
        T *ᵥ (z ∘ Sum.inr), ⟨z ∘ Sum.inr, rfl⟩, ?_⟩
      ext j
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr]
    · rintro ⟨_, ⟨c, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
      refine ⟨Sum.elim c w, ?_⟩
      ext j
      simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr]
  -- Helper: `range (A * T).mulVecLin ≤ range A.mulVecLin`
  have hAT_le_A : LinearMap.range (A * T).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro y ⟨w, rfl⟩
    exact ⟨T *ᵥ w, by simp [Matrix.mulVec_mulVec]⟩
  -- Helper: `range X.mulVecLin ≤ ker A.mulVecLin`
  have hX_le_ker : LinearMap.range X.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro v ⟨c, rfl⟩
    change A *ᵥ (X *ᵥ c) = 0
    rw [Matrix.mulVec_mulVec, hAX, Matrix.zero_mulVec]
  -- Step 2: Short exact sequence
  -- `0 → ker(A) / im(X) → (J → R) / im(M) → im(A) / im(AT) → 0`
  let Q₁ := LinearMap.ker A.mulVecLin ⧸
    (LinearMap.range X.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype
  let Q₂ := (J → R) ⧸ LinearMap.range M.mulVecLin
  let Q₃ := LinearMap.range A.mulVecLin ⧸
    (LinearMap.range (A * T).mulVecLin).comap (LinearMap.range A.mulVecLin).subtype
  -- Map `i : Q₁ →ₗ[R] Q₂` induced by inclusion `ker A ↪ (J → R)`
  have hi_le : (LinearMap.range X.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype ≤
      (LinearMap.range M.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype := by
    intro v hv
    rw [Submodule.mem_comap] at hv ⊢
    rw [hrangeM]
    exact Submodule.mem_sup_left hv
  let iMap : Q₁ →ₗ[R] Q₂ :=
    Submodule.mapQ _ _ (LinearMap.ker A.mulVecLin).subtype hi_le
  -- Map `p : Q₂ →ₗ[R] Q₃` induced by `A.mulVecLin.rangeRestrict : (J → R) →ₗ[R] range A`
  have hp_le : LinearMap.range M.mulVecLin ≤
      ((LinearMap.range (A * T).mulVecLin).comap (LinearMap.range A.mulVecLin).subtype).comap
        A.mulVecLin.rangeRestrict := by
    intro v hv
    rw [hrangeM, Submodule.mem_sup] at hv
    rcases hv with ⟨_, ⟨c, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨w, ?_⟩
    change (A * T) *ᵥ w = A *ᵥ (X *ᵥ c + T *ᵥ w)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAX, Matrix.zero_mulVec, zero_add,
      Matrix.mulVec_mulVec]
  let pMap : Q₂ →ₗ[R] Q₃ :=
    Submodule.mapQ _ _ A.mulVecLin.rangeRestrict hp_le
  -- Injectivity of `iMap`
  have hi_inj : Function.Injective iMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk v = (0 : Q₂) at hq
    rw [Submodule.Quotient.mk_eq_zero, hrangeM, Submodule.mem_sup] at hq
    rcases hq with ⟨_, ⟨c, rfl⟩, _, ⟨w, rfl⟩, hvw⟩
    -- Apply A to `v = X c + T w`: since `v ∈ ker A` and `A X = 0`, we get `(A * T) w = 0`
    have hATw : (A * T) *ᵥ w = 0 := by
      have hAv : A *ᵥ v = 0 := hv
      simp only [Matrix.mulVecLin_apply] at hvw
      rw [← hvw, Matrix.mulVec_add, Matrix.mulVec_mulVec, hAX, Matrix.zero_mulVec, zero_add,
        Matrix.mulVec_mulVec] at hAv
      exact hAv
    have hw : w = 0 := by
      apply mulVecLin_injective_of_det_ne_zero hAT
      simpa using hATw
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨c, ?_⟩
    simpa [hw] using hvw
  -- Surjectivity of `pMap`
  have hp_surj : Function.Surjective pMap := by
    intro q
    obtain ⟨⟨y, ⟨v, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk v, rfl⟩
  -- Exactness of `iMap` and `pMap`
  have hip_exact : Function.Exact iMap pMap := by
    rw [LinearMap.exact_iff]
    ext q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hq
      change Submodule.Quotient.mk (A.mulVecLin.rangeRestrict v) = (0 : Q₃) at hq
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
      obtain ⟨w, hw⟩ := hq
      have hvTw : v - T *ᵥ w ∈ LinearMap.ker A.mulVecLin := by
        change A *ᵥ (v - T *ᵥ w) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        exact sub_eq_zero.mpr (by simpa using hw.symm)
      refine ⟨Submodule.Quotient.mk ⟨v - T *ᵥ w, hvTw⟩, ?_⟩
      change Submodule.Quotient.mk (v - T *ᵥ w) = Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, hrangeM]
      have hsub : (v - T *ᵥ w) - v = -(T *ᵥ w) := by abel
      rw [hsub]
      exact Submodule.neg_mem _ (Submodule.mem_sup_right ⟨w, rfl⟩)
    · rintro ⟨q₁, hq₁⟩
      obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      rw [← hq₁]
      change Submodule.Quotient.mk (A.mulVecLin.rangeRestrict u) = (0 : Q₃)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact ⟨0, by simpa [Matrix.mulVec_zero] using (show A *ᵥ u = 0 from hu).symm⟩
  have hses1 : Module.length R Q₂ = Module.length R Q₁ + Module.length R Q₃ :=
    Module.length_eq_add_of_exact iMap pMap hi_inj hp_surj hip_exact
  -- Step 3: Short exact sequence
  -- `0 → im(A) / im(AT) → (K → R) / im(AT) → (K → R) / im(A) → 0`
  let Q₄ := (K → R) ⧸ LinearMap.range (A * T).mulVecLin
  let Q₅ := (K → R) ⧸ LinearMap.range A.mulVecLin
  let jMap : Q₃ →ₗ[R] Q₄ :=
    Submodule.mapQ _ _ (LinearMap.range A.mulVecLin).subtype (le_refl _)
  let qMap : Q₄ →ₗ[R] Q₅ :=
    Submodule.mapQ _ _ LinearMap.id hAT_le_A
  have hj_inj : Function.Injective jMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk y = (0 : Q₄) at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hq
  have hq_surj : Function.Surjective qMap := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hjq_exact : Function.Exact jMap qMap := by
    rw [LinearMap.exact_iff]
    ext q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hq
      change Submodule.Quotient.mk y = (0 : Q₅) at hq
      rw [Submodule.Quotient.mk_eq_zero] at hq
      exact ⟨Submodule.Quotient.mk ⟨y, hq⟩, rfl⟩
    · rintro ⟨q₃, hq₃⟩
      obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₃
      rw [← hq₃]
      change Submodule.Quotient.mk z = (0 : Q₅)
      rw [Submodule.Quotient.mk_eq_zero]
      exact hz
  have hses2 : Module.length R Q₄ = Module.length R Q₃ + Module.length R Q₅ :=
    Module.length_eq_add_of_exact jMap qMap hj_inj hq_surj hjq_exact
  -- Step 4: Combine and cancel the finite term `addVal R (A * T).det`
  have hlenQ₄ : Module.length R Q₄ = IsDiscreteValuationRing.addVal R (A * T).det :=
    length_cokernel_eq_val_det (A * T) hAT
  have hAT_ne_top : IsDiscreteValuationRing.addVal R (A * T).det ≠ ⊤ := by
    rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact hAT
  have hcomb :
      Module.length R Q₁ + IsDiscreteValuationRing.addVal R (A * T).det =
        (IsDiscreteValuationRing.addVal R b + Module.length R Q₅) +
          IsDiscreteValuationRing.addVal R (A * T).det := by
    calc Module.length R Q₁ + IsDiscreteValuationRing.addVal R (A * T).det
        = Module.length R Q₁ + (Module.length R Q₃ + Module.length R Q₅) := by
            rw [← hlenQ₄, hses2]
      _ = (Module.length R Q₁ + Module.length R Q₃) + Module.length R Q₅ := by
            rw [add_assoc]
      _ = Module.length R Q₂ + Module.length R Q₅ := by
            rw [← hses1]
      _ = (IsDiscreteValuationRing.addVal R b + IsDiscreteValuationRing.addVal R (A * T).det) +
            Module.length R Q₅ := by
            rw [hlenM]
      _ = (IsDiscreteValuationRing.addVal R b + Module.length R Q₅) +
            IsDiscreteValuationRing.addVal R (A * T).det := by
            abel
  exact WithTop.add_right_cancel hAT_ne_top hcomb

/-- Specialized `Fin 2` block-determinant theorem directly matching OpenAI's `Generates`
in `Kato/Cohom.lean`:
`length_R (ker(A) / (R · X₀ + R · X₁)) = addVal R b + length_R (coker(A))`. -/
theorem length_ker_mod_span_eq_val_det_add_coker
    {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (e : Fin 2 ⊕ K ≃ J)
    (A : Matrix K J R) (X : Matrix J (Fin 2) R) (T : Matrix J K R) (b : R)
    (hb : b ≠ 0)
    (hAX : A * X = 0)
    (hAT : (A * T).det ≠ 0)
    (hdet : Associated (((X.fromCols T).submatrix e id).det) (b * (A * T).det)) :
    let X₀ : LinearMap.ker A.mulVecLin :=
      ⟨X.col 0, by
        change A *ᵥ (X.col 0) = 0
        ext k
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using
          congr_fun (congr_fun hAX k) 0⟩
    let X₁ : LinearMap.ker A.mulVecLin :=
      ⟨X.col 1, by
        change A *ᵥ (X.col 1) = 0
        ext k
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using
          congr_fun (congr_fun hAX k) 1⟩
    Module.length R (LinearMap.ker A.mulVecLin ⧸ Submodule.span R ({X₀, X₁} : Set _)) =
      IsDiscreteValuationRing.addVal R b +
        Module.length R ((K → R) ⧸ LinearMap.range A.mulVecLin) := by
  intro X₀ X₁
  have hspan_eq :
      Submodule.span R ({X₀, X₁} : Set (LinearMap.ker A.mulVecLin)) =
        (LinearMap.range X.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype := by
    ext ⟨v, hv⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
      Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b', h⟩
      refine ⟨![a, b'], ?_⟩
      have hval := congr_arg Subtype.val h
      ext j
      simpa [X₀, X₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.col_apply,
        mul_comm] using congr_fun hval j
    · rintro ⟨c, rfl⟩
      refine ⟨c 0, c 1, Subtype.ext ?_⟩
      ext j
      simp [X₀, X₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.col_apply, mul_comm]
  rw [hspan_eq]
  exact length_ker_mod_range_eq_val_det_add_coker e A X T b hb hAX hAT hdet

/-- Under the hypotheses of the block-determinant theorem, `coker(A)` has finite length. -/
lemma length_coker_ne_top_of_block_det
    {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (A : Matrix K J R) (T : Matrix J K R)
    (hAT : (A * T).det ≠ 0) :
    Module.length R ((K → R) ⧸ LinearMap.range A.mulVecLin) ≠ ⊤ := by
  have hAT_le_A : LinearMap.range (A * T).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro y ⟨w, rfl⟩
    exact ⟨T *ᵥ w, by simp [Matrix.mulVec_mulVec]⟩
  let qMap : ((K → R) ⧸ LinearMap.range (A * T).mulVecLin) →ₗ[R]
      ((K → R) ⧸ LinearMap.range A.mulVecLin) :=
    Submodule.mapQ _ _ LinearMap.id hAT_le_A
  have hsurj : Function.Surjective qMap := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  have hle := Module.length_le_of_surjective qMap hsurj
  have hlt : Module.length R ((K → R) ⧸ LinearMap.range (A * T).mulVecLin) < ⊤ :=
    lt_top_iff_ne_top.mpr (length_cokernel_ne_top_of_det_ne_zero (A * T) hAT)
  exact ne_top_of_le_ne_top hlt.ne hle

end BlockDeterminant

end IwasawaP2
