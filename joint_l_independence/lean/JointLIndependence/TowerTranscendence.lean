import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Tower Transcendence

Pure field-theoretic results on algebraic independence and transcendence degree across a tower
of intermediate fields `K₀ ≤ K₁ ≤ L`:

* `algebraicIndependent_sum_of_tower`: if `a : I → L` has values in `K₁` and is algebraically
  independent over `K₀`, and `b : J → L` is algebraically independent over `K₁`, then
  `Sum.elim a b` is algebraically independent over `K₀`.
* `trdeg_adjoin_union_eq_add`: for `a : I → L` with values in `K₁` and `b : J → L`
  algebraically independent over `K₁`,
  `trdeg K₀ (K₀(a ∪ b)) = trdeg K₀ (K₀(a)) + #J`.
* `infinite_trdeg_both_steps`: if `K₁ / K₀` admits an infinite algebraically independent family
  and `L / K₁` admits an infinite algebraically independent family, then both `K₁ / K₀` and
  `L / K₁` have infinite transcendence degree.
-/

set_option autoImplicit false

namespace JointLIndependence.TowerTranscendence

open Cardinal

section Tower

universe u

variable {k : Type*} {L : Type u} [Field k] [Field L] [Algebra k L]
variable {K₀ K₁ : IntermediateField k L}

/-- Given `K₀ ≤ K₁` as intermediate fields of `L / k`, equip `K₁` with the canonical
`K₀`-algebra structure via `IntermediateField.inclusion hK`. -/
@[instance_reducible]
def algebraOfLe (hK : K₀ ≤ K₁) : Algebra K₀ K₁ :=
  (IntermediateField.inclusion hK).toAlgebra

lemma isScalarTower_of_le (hK : K₀ ≤ K₁) :
    letI : Algebra K₀ K₁ := algebraOfLe hK
    IsScalarTower K₀ K₁ L := by
  let _ : Algebra K₀ K₁ := algebraOfLe hK
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- **Tower union of algebraic independence**:
If `K₀ ≤ K₁` inside a field `L`, `a : I → L` has all values in `K₁` and is algebraically
independent over `K₀`, and `b : J → L` is algebraically independent over `K₁`, then
`Sum.elim a b : I ⊕ J → L` is algebraically independent over `K₀`. -/
theorem algebraicIndependent_sum_of_tower (hK : K₀ ≤ K₁)
    {I J : Type*} {a : I → L} {b : J → L}
    (ha_mem : ∀ i, a i ∈ K₁)
    (ha : AlgebraicIndependent K₀ a)
    (hb : AlgebraicIndependent K₁ b) :
    AlgebraicIndependent K₀ (Sum.elim a b) := by
  let _ : Algebra K₀ K₁ := algebraOfLe hK
  have _ : IsScalarTower K₀ K₁ L := isScalarTower_of_le hK
  have ha_range : Set.range a ⊆ Set.range (algebraMap K₁ L) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, ha_mem i⟩, rfl⟩
  have hba : AlgebraicIndependent K₀ (Sum.elim b a) :=
    ha.sumElim_of_tower ha_range hb
  have hcomp : Sum.elim a b = Sum.elim b a ∘ Equiv.sumComm I J := by
    ext x
    cases x <;> rfl
  rw [hcomp]
  exact hba.comp (Equiv.sumComm I J) (Equiv.sumComm I J).injective

/-- Subfield version of `algebraicIndependent_sum_of_tower`. -/
theorem algebraicIndependent_sum_of_tower_subfield
    {L : Type*} [Field L] {K₀ K₁ : Subfield L} (hK : K₀ ≤ K₁)
    {I J : Type*} {a : I → L} {b : J → L}
    (ha_mem : ∀ i, a i ∈ K₁)
    (ha : AlgebraicIndependent K₀ a)
    (hb : AlgebraicIndependent K₁ b) :
    AlgebraicIndependent K₀ (Sum.elim a b) := by
  let _ : Algebra K₀ K₁ := (Subfield.inclusion hK).toAlgebra
  have _ : IsScalarTower K₀ K₁ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have ha_range : Set.range a ⊆ Set.range (algebraMap K₁ L) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, ha_mem i⟩, rfl⟩
  have hba : AlgebraicIndependent K₀ (Sum.elim b a) :=
    ha.sumElim_of_tower ha_range hb
  have hcomp : Sum.elim a b = Sum.elim b a ∘ Equiv.sumComm I J := by
    ext x
    cases x <;> rfl
  rw [hcomp]
  exact hba.comp (Equiv.sumComm I J) (Equiv.sumComm I J).injective

/-- **Scaling by nonzero base-field elements preserves algebraic independence**:
If `x : I → L` is algebraically independent over a field `F` and `u : I → F` satisfies
`u i ≠ 0` for all `i`, then `i ↦ algebraMap F L (u i) * x i` is algebraically independent
over `F`. -/
theorem algebraicIndependent_mul_units
    {F : Type*} {L : Type*} [Field F] [CommRing L] [Algebra F L]
    {I : Type*} {x : I → L} (hx : AlgebraicIndependent F x)
    {u : I → F} (hu : ∀ i, u i ≠ 0) :
    AlgebraicIndependent F (fun i => algebraMap F L (u i) * x i) := by
  let φ : MvPolynomial I F →ₐ[F] MvPolynomial I F :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (u i) * MvPolynomial.X i)
  let ψ : MvPolynomial I F →ₐ[F] MvPolynomial I F :=
    MvPolynomial.aeval (fun i => MvPolynomial.C (u i)⁻¹ * MvPolynomial.X i)
  have hψφ : ψ.comp φ = AlgHom.id F (MvPolynomial I F) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
      mul_inv_cancel₀ (hu i), map_one, one_mul]
  have hφ_inj : Function.Injective φ :=
    Function.LeftInverse.injective (fun p => by
      simpa using AlgHom.congr_fun hψφ p)
  have haeval : MvPolynomial.aeval (fun i => algebraMap F L (u i) * x i) =
      (MvPolynomial.aeval x).comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [φ]
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  rw [haeval]
  exact hx.comp hφ_inj

end Tower

section Trdeg

universe u

variable {k : Type*} {L : Type u} [Field k] [Field L] [Algebra k L]
variable {K₀ K₁ : IntermediateField k L}

/-- Every element of `FractionRing R` is algebraic over an integral domain `R`. -/
lemma isAlgebraic_fractionRing (R : Type u) [CommRing R] [IsDomain R] :
    Algebra.IsAlgebraic R (FractionRing R) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · intro h
    have h0 := congrArg (Polynomial.eval (0 : R)) h
    have h1 := congrArg (Polynomial.eval (1 : R)) h
    simp at h0 h1
    exact hb_ne (by simpa [h0] using h1)
  · have hb' : (algebraMap R (FractionRing R) b) ≠ 0 := by
      simpa using (IsFractionRing.injective R (FractionRing R)).ne hb_ne
    simp [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, mul_div_cancel₀ _ hb']

/-- Helper: an `AlgebraicIndependent F b` family in `L` generates an intermediate field
`IntermediateField.adjoin F (Set.range b)` of transcendence degree `#J` over `F`. -/
theorem trdeg_adjoin_of_algebraicIndependent
    {F : Type u} [Field F] [Algebra F L]
    {J : Type u} {b : J → L} (hb : AlgebraicIndependent F b) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range b)) = #J := by
  rw [← hb.aevalEquivField.trdeg_eq]
  have _ : Algebra.IsAlgebraic (MvPolynomial J F) (FractionRing (MvPolynomial J F)) :=
    isAlgebraic_fractionRing (MvPolynomial J F)
  have hadd := trdeg_add_eq (A := FractionRing (MvPolynomial J F)) F (MvPolynomial J F)
  rw [trdeg_eq_zero (R := MvPolynomial J F) (A := FractionRing (MvPolynomial J F)),
    add_zero] at hadd
  rw [← hadd]
  simp [MvPolynomial.trdeg_of_isDomain]

/-- **Exact additive transcendence degree (general index types)**:
For `K₀ ≤ K₁` inside `L`, any family `a : I → L` with values in `K₁`, and any family
`b : J → L` algebraically independent over `K₁`,
`trdeg K₀ (K₀(a ∪ b)) = trdeg K₀ (K₀(a)) + #J`. -/
theorem trdeg_adjoin_union_eq_add_cardinal (hK : K₀ ≤ K₁)
    {I : Type*} {J : Type u} {a : I → L} {b : J → L}
    (ha_mem : ∀ i, a i ∈ K₁)
    (hb : AlgebraicIndependent K₁ b) :
    Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range a ∪ Set.range b)) =
      Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range a)) + #J := by
  set Fₐ : IntermediateField K₀ L := IntermediateField.adjoin K₀ (Set.range a)
  set Fₐᵦ : IntermediateField K₀ L := IntermediateField.adjoin K₀ (Set.range a ∪ Set.range b)
  have hF_le : Fₐ ≤ Fₐᵦ := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  let _ : Algebra Fₐ Fₐᵦ := (IntermediateField.inclusion hF_le).toAlgebra
  have _ : IsScalarTower K₀ Fₐ Fₐᵦ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hadd : Algebra.trdeg K₀ Fₐ + Algebra.trdeg Fₐ Fₐᵦ = Algebra.trdeg K₀ Fₐᵦ :=
    trdeg_add_eq (A := Fₐᵦ) K₀ Fₐ
  have hFₐ_le_K₁ : Fₐ ≤ IntermediateField.extendScalars hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ha_mem i
  let f : Fₐ →+* K₁ :=
    { toFun := fun x => ⟨x.1, hFₐ_le_K₁ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf_inj : Function.Injective f := fun x y hxy =>
    Subtype.ext (congrArg (fun z : K₁ => (z : L)) hxy)
  let _ : Algebra Fₐ K₁ := f.toAlgebra
  have _ : IsScalarTower Fₐ K₁ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hb_Fₐ : AlgebraicIndependent Fₐ b := hb.restrictScalars hf_inj
  set E : IntermediateField Fₐ L := IntermediateField.adjoin Fₐ (Set.range b)
  have hFₐᵦ_le_E : Fₐᵦ ≤ E.restrictScalars K₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact IntermediateField.algebraMap_mem E ⟨a i, IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩⟩
    · exact IntermediateField.subset_adjoin Fₐ _ ⟨j, rfl⟩
  have hE_le_Fₐᵦ : E ≤ IntermediateField.extendScalars hF_le := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact IntermediateField.subset_adjoin K₀ _ (Set.mem_union_right _ ⟨j, rfl⟩)
  let e : Fₐᵦ ≃ₐ[Fₐ] E :=
    { toFun := fun x => ⟨x.1, hFₐᵦ_le_E x.2⟩
      invFun := fun x => ⟨x.1, hE_le_Fₐᵦ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have htrdeg_step : Algebra.trdeg Fₐ Fₐᵦ = #J := by
    rw [e.trdeg_eq]
    exact trdeg_adjoin_of_algebraicIndependent hb_Fₐ
  rw [← hadd, htrdeg_step]

/-- **Exact additive transcendence degree (finite families)**:
For `a : Fin N → L` with all values in `K₁` and `b : Fin M → L` algebraically independent
over `K₁`,
`trdeg K₀ (K₀(a ∪ b)) = trdeg K₀ (K₀(a)) + M`. -/
theorem trdeg_adjoin_union_eq_add {L : Type} [Field L] [Algebra k L]
    {K₀ K₁ : IntermediateField k L} (hK : K₀ ≤ K₁)
    {N M : ℕ} {a : Fin N → L} {b : Fin M → L}
    (ha_mem : ∀ i, a i ∈ K₁)
    (hb : AlgebraicIndependent K₁ b) :
    Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range a ∪ Set.range b)) =
      Algebra.trdeg K₀ (IntermediateField.adjoin K₀ (Set.range a)) + (M : Cardinal) := by
  simpa using trdeg_adjoin_union_eq_add_cardinal hK ha_mem hb

end Trdeg

section InfiniteTrdeg

universe u

variable {k : Type*} {L : Type u} [Field k] [Field L] [Algebra k L]
variable {K₀ K₁ : IntermediateField k L}

/-- **Infinite transcendence degree at BOTH steps**:
If `K₀ ≤ K₁ ≤ L` admits an infinite `AlgebraicIndependent K₀ a` inside `K₁` AND an infinite
`AlgebraicIndependent K₁ b` in `L`, then BOTH `K₁ / K₀` and `L / K₁` have infinite
transcendence degree (`ℵ₀ ≤ trdeg K₀ K₁` and `ℵ₀ ≤ trdeg K₁ L`). -/
theorem infinite_trdeg_both_steps (hK : K₀ ≤ K₁)
    {I J : Type u} [Infinite I] [Infinite J]
    {a : I → L} {b : J → L}
    (ha_mem : ∀ i, a i ∈ K₁)
    (ha : AlgebraicIndependent K₀ a)
    (hb : AlgebraicIndependent K₁ b) :
    letI : Algebra K₀ K₁ := algebraOfLe hK
    Cardinal.aleph0 ≤ Algebra.trdeg K₀ K₁ ∧ Cardinal.aleph0 ≤ Algebra.trdeg K₁ L := by
  let _ : Algebra K₀ K₁ := algebraOfLe hK
  have _ : IsScalarTower K₀ K₁ L := isScalarTower_of_le hK
  let a' : I → K₁ := fun i => ⟨a i, ha_mem i⟩
  have ha' : AlgebraicIndependent K₀ a' :=
    ha.of_comp (IsScalarTower.toAlgHom K₀ K₁ L)
  have h1 : Cardinal.aleph0 ≤ Algebra.trdeg K₀ K₁ :=
    (Cardinal.aleph0_le_mk I).trans ha'.cardinalMk_le_trdeg
  have h2 : Cardinal.aleph0 ≤ Algebra.trdeg K₁ L :=
    (Cardinal.aleph0_le_mk J).trans hb.cardinalMk_le_trdeg
  exact ⟨h1, h2⟩

end InfiniteTrdeg

end JointLIndependence.TowerTranscendence
