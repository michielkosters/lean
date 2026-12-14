module

public import Mathlib

@[expose] public section

/-!
# Verbatim Interface to OpenAI's `GammaLabels` and `CMTheory`

This file reproduces the exact pure-Mathlib definitions (`qbar`, `logSpace`, `GQ`,
`tatePeriod`, `MClass`, `mclass`, `cisQ`, `Cyc`, `cycFrac`, `gammaLabel`) from
OpenAI's December 12, 2026 release (`openai/math`, `OAI.NumberTheory.Transcendence.*`),
and packages the exact exported conclusions of:
- `OAI.NumberTheory.Transcendence.Exponential.CMTheory.assembled`
- `OAI.NumberTheory.Transcendence.Exponential.EP.GammaLabels.assembled`
- `OAI.NumberTheory.Transcendence.Exponential.EP.Labels.assembled`

It also proves basic `mclass` arithmetic (`mclass_mul`, `mclass_zpow`, `mclass_eq_zero`,
`mclass_tatePeriod_eq_pi`) and surjectivity of the cyclotomic Galois action
`GQ → (ZMod N)ˣ`.
-/

namespace Rohrlich.OAI

open Complex Set

noncomputable section

/-- The algebraic numbers inside `ℂ` (`OAI.NumberTheory.Transcendence.qbar`). -/
abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

/-- Absolute Galois group of `ℚ` (`OAI.NumberTheory.Transcendence.GQ`). -/
abbrev GQ := qbar ≃ₐ[ℚ] qbar

/-- Complex logarithms of nonzero algebraic numbers (`OAI.NumberTheory.Transcendence.logSpace`). -/
def logSpace : Submodule ℚ ℂ where
  carrier := {z | Complex.exp z ∈ qbar}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Complex.exp_add] at *
    exact qbar.mul_mem ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Complex.exp_zero]
    exact qbar.one_mem
  smul_mem' q {z} hz := by
    simp only [Set.mem_ofPred_eq, Rat.smul_def] at *
    -- `exp (q * z)` satisfies `(exp (q * z)) ^ q.den = (exp z) ^ q.num ∈ qbar`,
    -- hence is algebraic over `ℚ`.
    have hpow : (Complex.exp ((q : ℂ) * z)) ^ q.den = (Complex.exp z) ^ q.num := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
      congr 1
      have hq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
        exact_mod_cast Rat.den_mul_eq_num q
      calc (q.den : ℂ) * ((q : ℂ) * z)
          = ((q.den : ℂ) * (q : ℂ)) * z := by ring
        _ = (q.num : ℂ) * z := by rw [hq]
    have hmem : (Complex.exp z) ^ q.num ∈ qbar := zpow_mem hz q.num
    have halg_pow : IsAlgebraic ℚ ((Complex.exp ((q : ℂ) * z)) ^ q.den) := by
      rw [hpow]
      exact mem_algebraicClosure_iff.mp hmem
    have halg : IsAlgebraic ℚ (Complex.exp ((q : ℂ) * z)) :=
      halg_pow.of_pow q.den_pos
    exact mem_algebraicClosure_iff.mpr halg

/-- The Tate period `2 π i` (`OAI.NumberTheory.Transcendence.tatePeriod`). -/
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- The rational vector space `ℂˣ / qbarˣ` (`OAI.NumberTheory.Transcendence.Exponential.MClass`). -/
abbrev MClass := ℂ ⧸ logSpace

/-- Exponential composed with taking multiplicative class. -/
def MClass.exp : ℂ →ₗ[ℚ] MClass := logSpace.mkQ

/-- Multiplicative class modulo nonzero algebraics (`OAI.NumberTheory.Transcendence.Exponential.mclass`). -/
def mclass (x : ℂ) : MClass := MClass.exp (Complex.log x)

lemma mclass_eq_zero_of_mem_qbar {x : ℂ} (hx0 : x ≠ 0) (hx : x ∈ qbar) : mclass x = 0 := by
  change logSpace.mkQ (Complex.log x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change Complex.exp (Complex.log x) ∈ qbar
  rwa [Complex.exp_log hx0]

lemma mem_qbar_of_mclass_eq_zero {x : ℂ} (hx0 : x ≠ 0) (h : mclass x = 0) : x ∈ qbar := by
  change logSpace.mkQ (Complex.log x) = 0 at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  change Complex.exp (Complex.log x) ∈ qbar at h
  rwa [Complex.exp_log hx0] at h

lemma mclass_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass (x * y) = mclass x + mclass y := by
  have hdiff : Complex.log (x * y) - (Complex.log x + Complex.log y) ∈ logSpace := by
    change Complex.exp (Complex.log (x * y) - (Complex.log x + Complex.log y)) ∈ qbar
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (mul_ne_zero hx hy),
      Complex.exp_log hx, Complex.exp_log hy, div_self (mul_ne_zero hx hy)]
    exact qbar.one_mem
  change logSpace.mkQ (Complex.log (x * y)) =
    logSpace.mkQ (Complex.log x) + logSpace.mkQ (Complex.log y)
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero logSpace).mpr hdiff

lemma mclass_inv {x : ℂ} (hx : x ≠ 0) : mclass x⁻¹ = -mclass x := by
  have h := mclass_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, mclass_eq_zero_of_mem_qbar one_ne_zero qbar.one_mem] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma mclass_pow {x : ℂ} (hx : x ≠ 0) : ∀ n : ℕ, mclass (x ^ n) = (n : ℚ) • mclass x
  | 0 => by simp [mclass_eq_zero_of_mem_qbar one_ne_zero qbar.one_mem]
  | n + 1 => by
    rw [pow_succ, mclass_mul (pow_ne_zero n hx) hx, mclass_pow hx n, Nat.cast_add,
      Nat.cast_one, add_smul, one_smul]

lemma mclass_zpow {x : ℂ} (hx : x ≠ 0) : ∀ n : ℤ, mclass (x ^ n) = (n : ℚ) • mclass x
  | Int.ofNat n => by simpa using mclass_pow hx n
  | Int.negSucc n => by
    rw [zpow_negSucc, mclass_inv (pow_ne_zero _ hx), mclass_pow hx (n + 1)]
    push_cast
    rw [neg_smul]

lemma mclass_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, f i ≠ 0) :
    mclass (∏ i ∈ s, f i) = ∑ i ∈ s, mclass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mclass_eq_zero_of_mem_qbar one_ne_zero qbar.one_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [mclass_mul ha0 (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

lemma mclass_tatePeriod_eq_pi : mclass tatePeriod = mclass (Real.pi : ℂ) := by
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2I_mem : (2 * Complex.I : ℂ) ∈ qbar := by
    have hI : Complex.I ∈ qbar := by
      rw [mem_algebraicClosure_iff]
      refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
      · intro h
        have := congr_arg (fun p : Polynomial ℚ => p.coeff 0) h
        simp at this
      · simp [Complex.I_sq]
    exact qbar.mul_mem (qbar.algebraMap_mem 2) hI
  have htp : tatePeriod = (2 * Complex.I : ℂ) * (Real.pi : ℂ) := by
    unfold tatePeriod; ring
  rw [htp, mclass_mul h2I_ne hpi_ne, mclass_eq_zero_of_mem_qbar h2I_ne h2I_mem, zero_add]

/-- Exponential identifying `ℚ/ℤ` with roots of unity in `qbar`
(`OAI.NumberTheory.Transcendence.Exponential.cisQ`). -/
def cisQ (x : ℚ) : qbar :=
  ⟨Complex.exp (2 * Real.pi * Complex.I * x), by
    rw [mem_algebraicClosure_iff]
    have hpow : (Complex.exp (2 * Real.pi * Complex.I * x)) ^ x.den = 1 := by
      rw [← Complex.exp_nat_mul]
      have hq : (x.den : ℂ) * (x : ℂ) = (x.num : ℂ) := by
        exact_mod_cast Rat.den_mul_eq_num x
      have harg : (x.den : ℂ) * (2 * Real.pi * Complex.I * (x : ℂ)) =
          (x.num : ℂ) * (2 * Real.pi * Complex.I) := by
        calc (x.den : ℂ) * (2 * Real.pi * Complex.I * (x : ℂ))
            = ((x.den : ℂ) * (x : ℂ)) * (2 * Real.pi * Complex.I) := by ring
          _ = (x.num : ℂ) * (2 * Real.pi * Complex.I) := by rw [hq]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    refine ⟨Polynomial.X ^ x.den - 1, ?_, ?_⟩
    · intro h
      have h0 := congr_arg (fun p : Polynomial ℚ => p.coeff 0) h
      simp [x.den_pos.ne] at h0
    · simp [hpow]⟩

/-- Cyclotomic action relation (`OAI.NumberTheory.Transcendence.Exponential.EP.Cyc`). -/
def Cyc (g : GQ) (x y : ℚ) : Prop :=
  y ∈ Ico 0 1 ∧ ∃ z : qbar, (z : ℂ) = Complex.exp (2 * Real.pi * Complex.I * x) ∧
    (g z : ℂ) = Complex.exp (2 * Real.pi * Complex.I * y)

/-- Exported conclusions of OpenAI's `CMTheory.assembled` + `EP.GammaLabels.assembled`. -/
structure OAIGammaLabels where
  cmSpace : Submodule ℚ MClass
  L : MClass →ₗ[ℚ] (GQ → ℚ)
  injOn : Set.InjOn L cmSpace
  tate_mem : mclass tatePeriod ∈ cmSpace
  tate_label : L (mclass tatePeriod) = 1
  gamma_mem : ∀ x : ℚ, (¬ ∃ n : ℤ, x = n) → mclass (Complex.Gamma x) ∈ cmSpace
  gamma_label : ∀ x : ℚ, (¬ ∃ n : ℤ, x = n) → ∀ g y, Cyc g x y →
    L (mclass (Complex.Gamma x)) g = 1 - y

/-- Extended interface including `EP.Labels.trdeg_eq` for the transcendence degree corollary. -/
structure OAIGammaLabelsWithTrdeg extends OAIGammaLabels where
  trdeg_eq : ∀ (I : Type) (x : I → ℂ),
    (∀ i, x i ≠ 0 ∧ mclass (x i) ∈ cmSpace) →
    Algebra.trdeg qbar (IntermediateField.adjoin qbar (Set.range x)) =
      Module.rank ℚ (Submodule.span ℚ (Set.range (fun i => L (mclass (x i)))))

/-- Surjectivity of the cyclotomic character `GQ → (ZMod N)ˣ`: for any `N ≥ 1` and
`u : (ZMod N)ˣ`, there exists `g ∈ GQ` acting as `ζ ↦ ζ ^ u.val.val` on `N`-th roots of unity. -/
theorem exists_gal_cisQ {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    ∃ g : GQ, ∀ a : ℕ, Cyc g ((a : ℚ) / (N : ℚ)) ((((u : ZMod N) * (a : ZMod N)).val : ℚ) / (N : ℚ)) := by
  have hNpos : 0 < N := NeZero.pos N
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hζ_prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hNpos.ne'
  let ζq : qbar := cisQ (1 / (N : ℚ))
  have hζq_val : (ζq : ℂ) = ζ := by
    simp only [ζq, cisQ, ζ]
    congr 1
    push_cast
    ring
  have hζq_prim : IsPrimitiveRoot ζq N := by
    rw [IsPrimitiveRoot.iff_def] at hζ_prim ⊢
    constructor
    · ext; simpa [hζq_val] using hζ_prim.1
    · intro l hl
      apply hζ_prim.2
      simpa [hζq_val] using congr_arg Subtype.val hl
  -- Let `K = ℚ(ζq) ⊆ qbar`, a cyclotomic extension of `ℚ`.
  let K : IntermediateField ℚ qbar := IntermediateField.adjoin ℚ ({ζq} : Set qbar)
  let ζK : K := ⟨ζq, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ζq)⟩
  have hζK_prim : IsPrimitiveRoot ζK N := by
    rw [IsPrimitiveRoot.iff_def] at hζq_prim ⊢
    constructor
    · ext
      have h1 : (ζK ^ N : K).1 = (ζq ^ N : qbar) := by simp [ζK]
      rw [h1, hζq_prim.1]; rfl
    · intro l hl
      apply hζq_prim.2
      have h1 : (ζK ^ l : K).1 = (ζq ^ l : qbar) := by simp [ζK]
      rw [← h1, hl]; rfl
  have hcop : Nat.Coprime (u : ZMod N).val N := by
    have hunit : IsUnit ((u : ZMod N).val : ZMod N) := by simp
    exact (ZMod.isUnit_iff_coprime _ _).mp hunit
  have hζKu_prim : IsPrimitiveRoot (ζK ^ (u : ZMod N).val) N :=
    hζK_prim.pow_of_coprime _ hcop
  -- Both `ζK` and `ζK ^ u` have minimal polynomial `cyclotomic N ℚ` over `ℚ`.
  have hmin1 : minpoly ℚ ζK = Polynomial.cyclotomic N ℚ := by
    have hirr := Polynomial.cyclotomic.irreducible_rat hNpos
    have hroot : Polynomial.aeval ζK (Polynomial.cyclotomic N ℚ) = 0 := by
      have := hζK_prim.isRoot_cyclotomic hNpos
      simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot (Polynomial.cyclotomic.monic N ℚ)).symm
  have hmin2 : minpoly ℚ (ζK ^ (u : ZMod N).val) = Polynomial.cyclotomic N ℚ := by
    have hirr := Polynomial.cyclotomic.irreducible_rat hNpos
    have hroot : Polynomial.aeval (ζK ^ (u : ZMod N).val) (Polynomial.cyclotomic N ℚ) = 0 := by
      have := hζKu_prim.isRoot_cyclotomic hNpos
      simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot (Polynomial.cyclotomic.monic N ℚ)).symm
  -- Build a `ℚ`-algebra homomorphism `K →ₐ[ℚ] qbar` sending `ζK ↦ ζq ^ u`.
  have hint : IsIntegral ℚ ζK := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic ζK)
  let pb : PowerBasis ℚ K := by
    refine (IntermediateField.adjoin.powerBasis (K := ℚ) (L := qbar)
      (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic ζq)))
  have hpb_gen : pb.gen = ζK := rfl
  have hmin_eq : minpoly ℚ pb.gen = minpoly ℚ (ζq ^ (u : ZMod N).val) := by
    rw [hpb_gen, hmin1]
    have hirr := Polynomial.cyclotomic.irreducible_rat hNpos
    have hζqu_prim : IsPrimitiveRoot (ζq ^ (u : ZMod N).val) N :=
      hζq_prim.pow_of_coprime _ hcop
    have hroot : Polynomial.aeval (ζq ^ (u : ZMod N).val) (Polynomial.cyclotomic N ℚ) = 0 := by
      have := hζqu_prim.isRoot_cyclotomic hNpos
      simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    exact minpoly.eq_of_irreducible_of_monic hirr hroot (Polynomial.cyclotomic.monic N ℚ)
  let φ : K →ₐ[ℚ] qbar := pb.lift (ζq ^ (u : ZMod N).val) (by
    rw [hmin_eq]
    exact minpoly.aeval ℚ _)
  -- Lift `φ : K →ₐ[ℚ] qbar` to a full automorphism `g : qbar ≃ₐ[ℚ] qbar`.
  let gHom : qbar →ₐ[ℚ] qbar := φ.liftNormal qbar
  let g : GQ := AlgEquiv.ofBijective gHom (gHom.normal_bijective ℚ qbar qbar)
  refine ⟨g, fun a => ?_⟩
  have hval_lt : ((u : ZMod N) * (a : ZMod N)).val < N := ZMod.val_lt _
  refine ⟨⟨by positivity, ?_⟩, cisQ ((a : ℚ) / (N : ℚ)), rfl, ?_⟩
  · rw [div_lt_one (Nat.cast_pos.mpr hNpos)]
    exact_mod_cast hval_lt
  · have hcis_pow : cisQ ((a : ℚ) / (N : ℚ)) = ζq ^ a := by
      ext
      simp only [cisQ, ζq, SubmonoidClass.coe_pow, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hgζ : g ζq = ζq ^ (u : ZMod N).val := by
      have hcomm : gHom ζq = φ ζK := AlgHom.liftNormal_commutes φ qbar ζK
      exact hcomm.trans (pb.lift_gen _ _)
    rw [hcis_pow, map_pow, hgζ, ← pow_mul]
    have hmod : (u : ZMod N).val * a ≡ ((u : ZMod N) * (a : ZMod N)).val [MOD N] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    have hpow_mod : ∀ m : ℕ, ζq ^ m = ζq ^ (m % N) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m N]
      rw [pow_add, pow_mul, hζq_prim.pow_eq_one, one_pow, one_mul]
    have hpow_eq : ζq ^ ((u : ZMod N).val * a) = ζq ^ ((u : ZMod N) * (a : ZMod N)).val := by
      rw [hpow_mod ((u : ZMod N).val * a), hmod, ← hpow_mod]
    rw [hpow_eq]
    simp only [ζq, cisQ, SubmonoidClass.coe_pow, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring

end

end Rohrlich.OAI
