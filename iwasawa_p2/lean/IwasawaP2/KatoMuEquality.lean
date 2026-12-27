import IwasawaP2.DVRBlockLength

/-!
# Exact `v = (2)` Kato Branch Length and 2-adic μ-Invariant Equality

This file formalizes the exact `v = (2)` branch-length and 2-adic `μ`-invariant equality
from Kato's inverse-determinant generation (`System.Branches` / `Determinant` / `Generates`
in `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.{Cohom,Theorem}`):

1. **Real-Place `G_ℝ`-Cohomology Exact Calculation (`real_cohom_length_cancel`)**:
   Over any DVR `R` with uniformizer `2` (in particular `R = (ℤ₂⟦T⟧)_{(2)}`), we model
   `G_ℝ = {±1}` acting on `T₂E ⊗_{ℤ₂} R ≅ R²` in both integral isomorphism classes:
   - Case `Δ > 0` (`twoComponents`): `R(+) ⊕ R(-)`, where
     `H¹(G_ℝ, M) ≃ R/(2)` (length `1`) and `H²(G_ℝ, M) ≃ R/(2)` (length `1`).
   - Case `Δ < 0` (`oneComponent`): `R[G_ℝ]` (free rank 1 over `R[G_ℝ]`), where
     `H¹(G_ℝ, M) = 0` (length `0`) and `H²(G_ℝ, M) = 0` (length `0`).
   In both cases, `Module.length R H¹(G_ℝ, M) = Module.length R H²(G_ℝ, M)` and both are finite.

2. **Interface matching OpenAI's `Cohom.lean` / `Theorem.lean`**:
   - `PlusCycle`: fiber-of-restriction cocycle condition for a differential and archimedean map.
   - `Generates`: two-term free presentation `(J, K, e : Fin 2 ⊕ K ≃ J, A, X, T)` with
     `A * X = 0`, `(A * T).det ≠ 0`, `Associated (((X.fromCols T).submatrix e id).det) (b * (A * T).det)`,
     and quasi-isomorphism identifications with `Z¹_+ / (B¹_+ + R·Z)` and `H²_+(G_S, M)`.
   - `FiberExactSeq`: the 6-term exact sequence of the fiber of archimedean restriction
     `0 → Z¹_+/(B¹_+ + R·Z) → H¹(G_S, M)/(R·[Z]) → H¹(G_ℝ, M) → H²_+(G_S, M) → H²(G_S, M) → H²(G_ℝ, M) → 0`.

3. **Master Theorem (`kato_mu_equality_at_two`) & Corollary (`kato_mu_invariant_eq_at_two`)**:
   Unconditionally proves
   `Module.length R (H¹(G_S, M) / R·[Z]) = addVal R (2 * Z.b) + Module.length R (H²(G_S, M))`
   `= 1 + addVal R Z.b + Module.length R (H²(G_S, M))`.
-/

namespace IwasawaP2

open Matrix Submodule IsDiscreteValuationRing

section RealCohomology

/-- An `R`-module equipped with an `R`-linear involution representing the action of
complex conjugation `c ∈ G_ℝ = {±1}`. -/
structure RealModule (R : Type*) [CommRing R] where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  conj : carrier →ₗ[R] carrier
  conj_conj : ∀ x, conj (conj x) = x

attribute [instance] RealModule.addCommGroup RealModule.module

namespace RealModule

variable {R : Type*} [CommRing R] (M : RealModule R)

/-- The norm operator `N = 1 + c` for `G_ℝ = {1, c}`. -/
def normMap : M.carrier →ₗ[R] M.carrier :=
  LinearMap.id + M.conj

/-- The augmentation/difference operator `D = 1 - c` for `G_ℝ = {1, c}`. -/
def diffMap : M.carrier →ₗ[R] M.carrier :=
  LinearMap.id - M.conj

lemma normMap_apply (x : M.carrier) : M.normMap x = x + M.conj x := rfl

lemma diffMap_apply (x : M.carrier) : M.diffMap x = x - M.conj x := rfl

lemma normMap_comp_diffMap (x : M.carrier) : M.normMap (M.diffMap x) = 0 := by
  simp [normMap_apply, diffMap_apply, map_sub, M.conj_conj]; abel

lemma diffMap_comp_normMap (x : M.carrier) : M.diffMap (M.normMap x) = 0 := by
  simp [normMap_apply, diffMap_apply, map_add, M.conj_conj]

/-- `H¹(G_ℝ, M) = ker(1 + c) / im(1 - c)` via the standard periodic resolution of `C₂`. -/
abbrev H1Real : Type _ :=
  LinearMap.ker M.normMap ⧸
    (LinearMap.range M.diffMap).comap (LinearMap.ker M.normMap).subtype

/-- `H²(G_ℝ, M) = ker(1 - c) / im(1 + c)` via the standard periodic resolution of `C₂`. -/
abbrev H2Real : Type _ :=
  LinearMap.ker M.diffMap ⧸
    (LinearMap.range M.normMap).comap (LinearMap.ker M.diffMap).subtype

end RealModule

/-- The two possible integral `G_ℝ`-module isomorphism classes of `T₂E ≅ ℤ₂²`:
- `twoComponents`: `Δ > 0` (2 real connected components), `T₂E ≅ ℤ₂(+) ⊕ ℤ₂(-)`.
- `oneComponent`: `Δ < 0` (1 real connected component), `T₂E ≅ ℤ₂[G_ℝ]`. -/
inductive RealComponentType where
  | twoComponents
  | oneComponent
  deriving DecidableEq, Repr

/-- The canonical `R[G_ℝ]`-module `T₂E ⊗_{ℤ₂} R` for each real component type. -/
def realTateModule (R : Type*) [CommRing R] : RealComponentType → RealModule R
  | .twoComponents =>
    { carrier := R × R
      conj :=
        { toFun := fun p => (p.1, -p.2)
          map_add' := fun p q => by ext <;> simp [add_comm]
          map_smul' := fun r p => by ext <;> simp }
      conj_conj := fun p => by ext <;> simp }
  | .oneComponent =>
    { carrier := R × R
      conj :=
        { toFun := fun p => (p.2, p.1)
          map_add' := fun p q => by ext <;> simp
          map_smul' := fun r p => by ext <;> simp }
      conj_conj := fun p => by ext <;> simp }

section RealCohomCalc

variable {R : Type*} [CommRing R] [IsDomain R]

/-- In the `Δ > 0` (`twoComponents`) case, `H¹(G_ℝ, M) ≃ₗ[R] R / (2)` whenever `(2 : R) ≠ 0`. -/
noncomputable def H1Real_twoComponents_equiv (h2ne : (2 : R) ≠ 0) :
    (realTateModule R .twoComponents).H1Real ≃ₗ[R] R ⧸ Ideal.span ({(2 : R)} : Set R) := by
  let M := realTateModule R .twoComponents
  -- `ker (1 + c) = {(0, y) | y : R} ≃ₗ[R] R`
  let eKer : LinearMap.ker M.normMap ≃ₗ[R] R :=
    { toFun := fun p => p.1.2
      invFun := fun y => ⟨(0, y), by
        change ((0, y) : R × R) + (0, -y) = 0
        ext <;> simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨x, y⟩, hx⟩ => by
        apply Subtype.ext
        have h1 : x + x = 0 := congr_arg Prod.fst hx
        have h2x : (2 : R) * x = 0 := by rw [two_mul]; exact h1
        have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left h2ne
        apply Prod.ext
        · exact hx0.symm
        · rfl
      right_inv := fun _ => rfl }
  -- Under `eKer`, `im (1 - c)` corresponds to `Ideal.span {2}`
  have hmap : Submodule.map (eKer : LinearMap.ker M.normMap →ₗ[R] R)
      ((LinearMap.range M.diffMap).comap (LinearMap.ker M.normMap).subtype) =
      Ideal.span ({(2 : R)} : Set R) := by
    ext r
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, Ideal.mem_span_singleton, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, ⟨⟨u, v⟩, huv⟩, rfl⟩
      have hv : v - (-v) = y := congr_arg Prod.snd huv
      exact ⟨v, by change y = 2 * v; rw [two_mul]; simpa [sub_neg_eq_add] using hv.symm⟩
    · rintro ⟨v, rfl⟩
      refine ⟨eKer.symm (2 * v), ⟨(0, v), ?_⟩, eKer.apply_symm_apply _⟩
      change ((0, v) : R × R) - (0, -v) = (0, 2 * v)
      ext
      · simp
      · simp [two_mul]
  exact Submodule.Quotient.equiv _ _ eKer hmap

/-- In the `Δ > 0` (`twoComponents`) case, `H²(G_ℝ, M) ≃ₗ[R] R / (2)` whenever `(2 : R) ≠ 0`. -/
noncomputable def H2Real_twoComponents_equiv (h2ne : (2 : R) ≠ 0) :
    (realTateModule R .twoComponents).H2Real ≃ₗ[R] R ⧸ Ideal.span ({(2 : R)} : Set R) := by
  let M := realTateModule R .twoComponents
  -- `ker (1 - c) = {(x, 0) | x : R} ≃ₗ[R] R`
  let eKer : LinearMap.ker M.diffMap ≃ₗ[R] R :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, 0), by
        change ((x, 0) : R × R) - (x, -0) = 0
        ext <;> simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨x, y⟩, hy⟩ => by
        apply Subtype.ext
        have h1 : y - (-y) = 0 := congr_arg Prod.snd hy
        have h2y : (2 : R) * y = 0 := by rw [two_mul]; simpa [sub_neg_eq_add] using h1
        have hy0 : y = 0 := (mul_eq_zero.mp h2y).resolve_left h2ne
        apply Prod.ext
        · rfl
        · exact hy0.symm
      right_inv := fun _ => rfl }
  -- Under `eKer`, `im (1 + c)` corresponds to `Ideal.span {2}`
  have hmap : Submodule.map (eKer : LinearMap.ker M.diffMap →ₗ[R] R)
      ((LinearMap.range M.normMap).comap (LinearMap.ker M.diffMap).subtype) =
      Ideal.span ({(2 : R)} : Set R) := by
    ext r
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range, Ideal.mem_span_singleton, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨⟨⟨x, y⟩, hxy⟩, ⟨⟨u, v⟩, huv⟩, rfl⟩
      have hu : u + u = x := congr_arg Prod.fst huv
      exact ⟨u, by change x = 2 * u; rw [two_mul]; exact hu.symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨eKer.symm (2 * u), ⟨(u, 0), ?_⟩, eKer.apply_symm_apply _⟩
      change ((u, 0) : R × R) + (u, -0) = (2 * u, 0)
      ext
      · simp [two_mul]
      · simp
  exact Submodule.Quotient.equiv _ _ eKer hmap

omit [IsDomain R] in
/-- In the `Δ < 0` (`oneComponent`) case, `H¹(G_ℝ, R[G_ℝ]) = 0`. -/
lemma subsingleton_H1Real_oneComponent :
    Subsingleton (realTateModule R .oneComponent).H1Real := by
  let M := realTateModule R .oneComponent
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨⟨x₁, y₁⟩, h₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨⟨x₂, y₂⟩, h₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hzero : ∀ (p : LinearMap.ker M.normMap),
      (Submodule.Quotient.mk p : M.H1Real) = 0 := by
    rintro ⟨⟨x, y⟩, hxy⟩
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨(x, 0), ?_⟩
    have hsum : x + y = 0 := congr_arg Prod.fst hxy
    have hy : y = -x := eq_neg_of_add_eq_zero_right hsum
    change ((x, 0) : R × R) - (0, x) = (x, y)
    ext
    · simp
    · simp [hy]
  rw [hzero, hzero]

omit [IsDomain R] in
/-- In the `Δ < 0` (`oneComponent`) case, `H²(G_ℝ, R[G_ℝ]) = 0`. -/
lemma subsingleton_H2Real_oneComponent :
    Subsingleton (realTateModule R .oneComponent).H2Real := by
  let M := realTateModule R .oneComponent
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨⟨x₁, y₁⟩, h₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨⟨⟨x₂, y₂⟩, h₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hzero : ∀ (p : LinearMap.ker M.diffMap),
      (Submodule.Quotient.mk p : M.H2Real) = 0 := by
    rintro ⟨⟨x, y⟩, hxy⟩
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨(x, 0), ?_⟩
    have hdiff : x - y = 0 := congr_arg Prod.fst hxy
    have hy : y = x := (sub_eq_zero.mp hdiff).symm
    change ((x, 0) : R × R) + (0, x) = (x, y)
    ext
    · simp
    · simp [hy]
  rw [hzero, hzero]

variable [IsDiscreteValuationRing R]

/-- In the `Δ > 0` case over a DVR `R` with uniformizer `2`, `length_R H¹(G_ℝ, M) = 1`. -/
theorem length_H1Real_twoComponents (h2 : Irreducible (2 : R)) :
    Module.length R (realTateModule R .twoComponents).H1Real = 1 := by
  rw [(H1Real_twoComponents_equiv h2.ne_zero).length_eq,
    length_quotient_span_singleton (2 : R),
    IsDiscreteValuationRing.addVal_uniformizer h2]

/-- In the `Δ > 0` case over a DVR `R` with uniformizer `2`, `length_R H²(G_ℝ, M) = 1`. -/
theorem length_H2Real_twoComponents (h2 : Irreducible (2 : R)) :
    Module.length R (realTateModule R .twoComponents).H2Real = 1 := by
  rw [(H2Real_twoComponents_equiv h2.ne_zero).length_eq,
    length_quotient_span_singleton (2 : R),
    IsDiscreteValuationRing.addVal_uniformizer h2]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- In the `Δ < 0` case, `length_R H¹(G_ℝ, M) = 0`. -/
theorem length_H1Real_oneComponent :
    Module.length R (realTateModule R .oneComponent).H1Real = 0 := by
  have := subsingleton_H1Real_oneComponent (R := R)
  exact Module.length_eq_zero

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- In the `Δ < 0` case, `length_R H²(G_ℝ, M) = 0`. -/
theorem length_H2Real_oneComponent :
    Module.length R (realTateModule R .oneComponent).H2Real = 0 := by
  have := subsingleton_H2Real_oneComponent (R := R)
  exact Module.length_eq_zero

/-- **Exact Real-Place Cohomology Length Cancellation**:
In BOTH integral isomorphism classes (`Δ > 0` and `Δ < 0`),
`length_R H¹(G_ℝ, M) = length_R H²(G_ℝ, M)`. -/
theorem real_cohom_length_cancel (h2 : Irreducible (2 : R)) (tc : RealComponentType) :
    Module.length R (realTateModule R tc).H1Real =
      Module.length R (realTateModule R tc).H2Real := by
  cases tc with
  | twoComponents =>
    rw [length_H1Real_twoComponents h2, length_H2Real_twoComponents h2]
  | oneComponent =>
    rw [length_H1Real_oneComponent, length_H2Real_oneComponent]

/-- `H²(G_ℝ, M)` has finite length in both real component types. -/
lemma length_H2Real_ne_top (h2 : Irreducible (2 : R)) (tc : RealComponentType) :
    Module.length R (realTateModule R tc).H2Real ≠ ⊤ := by
  cases tc with
  | twoComponents =>
    rw [length_H2Real_twoComponents h2]
    exact ENat.natCast_ne_top 1
  | oneComponent =>
    rw [length_H2Real_oneComponent]
    exact ENat.natCast_ne_top 0

end RealCohomCalc

end RealCohomology

section KatoInterface

/-!
### Algebraic Interface Matching OpenAI's `Kato/Cohom.lean` and `Kato/Theorem.lean`

We define `PlusCycle`, `Generates`, and `FiberExactSeq` so that every datum corresponds
directly to OpenAI's `PlusCycle`, `Generates`, `Determinant`, and `System.Branches`.
-/

/-- Abstract fiber-of-restriction cocycle condition (matching `Kato.PlusCycle` in `Cohom.lean`):
a pair `(c_global, c_real)` where `c_global` is a cocycle (`δ_global c_global = 0`) and
its archimedean restriction agrees with `δ_real c_real`. -/
def PlusCycle {R C1 C2 C1R C2R : Type*} [CommRing R]
    [AddCommGroup C1] [AddCommGroup C2] [AddCommGroup C1R] [AddCommGroup C2R]
    [Module R C1] [Module R C2] [Module R C1R] [Module R C2R]
    (δ_global : C1 →ₗ[R] C2) (res : C1 →ₗ[R] C1R) (δ_real : C2R →ₗ[R] C1R)
    (w : C1 × C2R) : Prop :=
  δ_global w.1 = 0 ∧ res w.1 = δ_real w.2

/-- Two-term free complex generation datum over `R` with denominator `b`,
matching OpenAI's `Kato.Generates` in `Cohom.lean` and `System.Branches` in `Theorem.lean`:
- Free presentation `A : R^J → R^K` with `e : Fin 2 ⊕ K ≃ J`;
- Generator columns `X : Matrix J (Fin 2) R` (`X.col 0` = real boundary generator of `B¹_+`,
  `X.col 1` = zeta cocycle `Z`) and generic basis columns `T : Matrix J K R`;
- `A * X = 0`, `(A * T).det ≠ 0`, and
  `Associated (((X.fromCols T).submatrix e id).det) (b * (A * T).det)`;
- Quasi-isomorphism identifications:
  `ker(A) / (R·X₀ + R·X₁) ≃ₗ[R] H1PlusModZ` (modeling `Z¹_+ / (B¹_+ + R·Z)`) and
  `coker(A) ≃ₗ[R] H2Plus` (modeling `H²_+(G_S, M)`). -/
structure Generates (R : Type*) [CommRing R] (b : R)
    (H1PlusModZ H2Plus : Type*)
    [AddCommGroup H1PlusModZ] [AddCommGroup H2Plus]
    [Module R H1PlusModZ] [Module R H2Plus] where
  J : Type*
  K : Type*
  [finJ : Fintype J]
  [finK : Fintype K]
  [decJ : DecidableEq J]
  [decK : DecidableEq K]
  e : Fin 2 ⊕ K ≃ J
  A : Matrix K J R
  X : Matrix J (Fin 2) R
  T : Matrix J K R
  hAX : A * X = 0
  hAT : (A * T).det ≠ 0
  hdet : Associated (((X.fromCols T).submatrix e id).det) (b * (A * T).det)
  kerEquiv :
    (LinearMap.ker A.mulVecLin ⧸
      (LinearMap.range X.mulVecLin).comap (LinearMap.ker A.mulVecLin).subtype) ≃ₗ[R]
      H1PlusModZ
  cokerEquiv :
    ((K → R) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[R] H2Plus

attribute [instance] Generates.finJ Generates.finK Generates.decJ Generates.decK

/-- The 6-term fiber long exact sequence of archimedean restriction
(after quotienting `H¹_+` and `H¹(G_S, M)` by the common submodule `R·[Z]`):
`0 → Z¹_+/(B¹_+ + R·Z) → H¹(G_S, M)/(R·[Z]) → H¹(G_ℝ, M) → H²_+(G_S, M) → H²(G_S, M) → H²(G_ℝ, M) → 0`. -/
structure FiberExactSeq (R : Type*) [CommRing R]
    (H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod : Type*)
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod] where
  f₀ : H1PlusModZ →ₗ[R] H1ModZ
  f₁ : H1ModZ →ₗ[R] H1RealMod
  f₂ : H1RealMod →ₗ[R] H2Plus
  f₃ : H2Plus →ₗ[R] H2
  f₄ : H2 →ₗ[R] H2RealMod
  hf₀ : Function.Injective f₀
  h₀₁ : Function.Exact f₀ f₁
  h₁₂ : Function.Exact f₁ f₂
  h₂₃ : Function.Exact f₂ f₃
  h₃₄ : Function.Exact f₃ f₄
  hf₄ : Function.Surjective f₄

end KatoInterface

section MasterTheorem

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The `μ`-invariant of a module over a DVR `R` (such as `R = (ℤ₂⟦T⟧)_{(2)}`),
defined as its `R`-module length. -/
noncomputable def muInvariant (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length R M

/-- Over a DVR `R` with uniformizer `2`, `v₂(2 * b) = 1 + v₂(b)`. -/
lemma addVal_two_mul_eq_one_add (h2 : Irreducible (2 : R)) (b : R) :
    IsDiscreteValuationRing.addVal R (2 * b) = 1 + IsDiscreteValuationRing.addVal R b := by
  rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_uniformizer h2]

/-- **Master Theorem (`kato_mu_equality_at_two`)**:
Over any DVR `R` with uniformizer `2` (in particular `R = (ℤ₂⟦T⟧)_{(2)}`),
given:
- a nonzero zeta denominator `Zb : R` (`Z.b` in OpenAI's `System`, so the branch determinant
  denominator in `System.Branches` is `2 * Zb`),
- a two-term free complex generation datum `gen : Generates R (2 * Zb) H1PlusModZ H2Plus`,
- a real component type `tc : RealComponentType` identifying `H1RealMod` and `H2RealMod`
  with `H¹(G_ℝ, M)` and `H²(G_ℝ, M)`, and
- the 6-term fiber long exact sequence `seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod`,

we have unconditionally:
`Module.length R (H¹(G_S, M) / R·[Z]) = v₂(2 * Z.b) + Module.length R (H²(G_S, M))`. -/
theorem kato_mu_equality_at_two
    {H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod : Type*}
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod]
    (h2 : Irreducible (2 : R))
    (Zb : R) (hZb : Zb ≠ 0)
    (gen : Generates R (2 * Zb) H1PlusModZ H2Plus)
    (tc : RealComponentType)
    (eH1Real : H1RealMod ≃ₗ[R] (realTateModule R tc).H1Real)
    (eH2Real : H2RealMod ≃ₗ[R] (realTateModule R tc).H2Real)
    (seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod) :
    Module.length R H1ModZ =
      IsDiscreteValuationRing.addVal R (2 * Zb) + Module.length R H2 := by
  -- Step 1: 6-term exact sequence alternating sum
  have halt : Module.length R H1PlusModZ + Module.length R H1RealMod + Module.length R H2 =
      Module.length R H1ModZ + Module.length R H2Plus + Module.length R H2RealMod :=
    length_alt_sum_six_term seq.f₀ seq.f₁ seq.f₂ seq.f₃ seq.f₄
      seq.hf₀ seq.h₀₁ seq.h₁₂ seq.h₂₃ seq.h₃₄ seq.hf₄
  -- Step 2: Exact cancellation of real-place cohomology lengths (`H¹(G_ℝ, M)` and `H²(G_ℝ, M)`)
  have hreal_eq : Module.length R H1RealMod = Module.length R H2RealMod := by
    rw [eH1Real.length_eq, eH2Real.length_eq]
    exact real_cohom_length_cancel h2 tc
  have hreal_ne_top : Module.length R H2RealMod ≠ ⊤ := by
    rw [eH2Real.length_eq]
    exact length_H2Real_ne_top h2 tc
  have hcancel_real : Module.length R H1PlusModZ + Module.length R H2 =
      Module.length R H1ModZ + Module.length R H2Plus := by
    apply WithTop.add_right_cancel hreal_ne_top
    calc (Module.length R H1PlusModZ + Module.length R H2) + Module.length R H2RealMod
        = Module.length R H1PlusModZ + Module.length R H1RealMod + Module.length R H2 := by
            rw [hreal_eq]; abel
      _ = Module.length R H1ModZ + Module.length R H2Plus + Module.length R H2RealMod := halt
  -- Step 3: Block-determinant theorem on the two-term free model `gen`
  have h2Zb : (2 : R) * Zb ≠ 0 := mul_ne_zero h2.ne_zero hZb
  have hblock : Module.length R H1PlusModZ =
      IsDiscreteValuationRing.addVal R (2 * Zb) + Module.length R H2Plus := by
    rw [← gen.kerEquiv.length_eq, ← gen.cokerEquiv.length_eq]
    exact length_ker_mod_range_eq_val_det_add_coker
      gen.e gen.A gen.X gen.T (2 * Zb) h2Zb gen.hAX gen.hAT gen.hdet
  have hH2Plus_ne_top : Module.length R H2Plus ≠ ⊤ := by
    rw [← gen.cokerEquiv.length_eq]
    exact length_coker_ne_top_of_block_det gen.A gen.T gen.hAT
  -- Step 4: Substitute `hblock` and cancel the finite term `length_R H²_+(G_S, M)`
  have hfinal : Module.length R H1ModZ + Module.length R H2Plus =
      (IsDiscreteValuationRing.addVal R (2 * Zb) + Module.length R H2) + Module.length R H2Plus := by
    calc Module.length R H1ModZ + Module.length R H2Plus
        = Module.length R H1PlusModZ + Module.length R H2 := hcancel_real.symm
      _ = (IsDiscreteValuationRing.addVal R (2 * Zb) + Module.length R H2Plus) +
            Module.length R H2 := by rw [hblock]
      _ = (IsDiscreteValuationRing.addVal R (2 * Zb) + Module.length R H2) +
            Module.length R H2Plus := by abel
  exact WithTop.add_right_cancel hH2Plus_ne_top hfinal

/-- **2-adic μ-Invariant Equality Corollary (`kato_mu_invariant_eq_at_two`)**:
Under the hypotheses of `kato_mu_equality_at_two`, the 2-adic `μ`-invariants satisfy:
`μ(H¹(G_S, M) / R·[Z]) = 1 + v₂(Z.b) + μ(H²(G_S, M))`. -/
theorem kato_mu_invariant_eq_at_two
    {H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod : Type*}
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod]
    (h2 : Irreducible (2 : R))
    (Zb : R) (hZb : Zb ≠ 0)
    (gen : Generates R (2 * Zb) H1PlusModZ H2Plus)
    (tc : RealComponentType)
    (eH1Real : H1RealMod ≃ₗ[R] (realTateModule R tc).H1Real)
    (eH2Real : H2RealMod ≃ₗ[R] (realTateModule R tc).H2Real)
    (seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod) :
    muInvariant R H1ModZ =
      1 + IsDiscreteValuationRing.addVal R Zb + muInvariant R H2 := by
  unfold muInvariant
  rw [kato_mu_equality_at_two h2 Zb hZb gen tc eH1Real eH2Real seq,
    addVal_two_mul_eq_one_add h2 Zb]

/-- Unit-denominator specialization: when `Z.b` is a 2-adic unit (`IsUnit Zb`),
`μ(H¹(G_S, M) / R·[Z]) = 1 + μ(H²(G_S, M))`. -/
theorem kato_mu_invariant_eq_one_add_of_isUnit
    {H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod : Type*}
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod]
    (h2 : Irreducible (2 : R))
    (Zb : R) (hu : IsUnit Zb)
    (gen : Generates R (2 * Zb) H1PlusModZ H2Plus)
    (tc : RealComponentType)
    (eH1Real : H1RealMod ≃ₗ[R] (realTateModule R tc).H1Real)
    (eH2Real : H2RealMod ≃ₗ[R] (realTateModule R tc).H2Real)
    (seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod) :
    muInvariant R H1ModZ = 1 + muInvariant R H2 := by
  rw [kato_mu_invariant_eq_at_two h2 Zb hu.ne_zero gen tc eH1Real eH2Real seq,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu, add_zero]

/-- Automatic finiteness of `H²(G_S, M)` at `v = (2)`: under the hypotheses of
`kato_mu_equality_at_two`, `Module.length R H2 ≠ ⊤` follows unconditionally from
the finite length of `H²_+` and `H²(G_ℝ, M)`. -/
theorem kato_H2_length_ne_top
    {H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod : Type*}
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod]
    (h2 : Irreducible (2 : R))
    (Zb : R)
    (gen : Generates R (2 * Zb) H1PlusModZ H2Plus)
    (tc : RealComponentType)
    (eH2Real : H2RealMod ≃ₗ[R] (realTateModule R tc).H2Real)
    (seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod) :
    Module.length R H2 ≠ ⊤ := by
  have hH2Plus_ne_top : Module.length R H2Plus ≠ ⊤ := by
    rw [← gen.cokerEquiv.length_eq]
    exact length_coker_ne_top_of_block_det gen.A gen.T gen.hAT
  have hreal_ne_top : Module.length R H2RealMod ≠ ⊤ := by
    rw [eH2Real.length_eq]
    exact length_H2Real_ne_top h2 tc
  have hlen : Module.length R H2 =
      Module.length R (LinearMap.range seq.f₃) + Module.length R H2RealMod := by
    have hk : LinearMap.ker seq.f₄ = LinearMap.range seq.f₃ := LinearMap.exact_iff.mp seq.h₃₄
    have hr : LinearMap.range seq.f₄ = ⊤ := LinearMap.range_eq_top.mpr seq.hf₄
    rw [length_eq_length_ker_add_length_range seq.f₄, hk, hr, Module.length_top]
  have hrange_le : Module.length R (LinearMap.range seq.f₃) ≤ Module.length R H2Plus :=
    Module.length_le_of_surjective seq.f₃.rangeRestrict (LinearMap.surjective_rangeRestrict seq.f₃)
  have hrange_ne_top : Module.length R (LinearMap.range seq.f₃) ≠ ⊤ :=
    ne_top_of_le_ne_top hH2Plus_ne_top hrange_le
  rw [hlen]
  exact WithTop.add_ne_top.mpr ⟨hrange_ne_top, hreal_ne_top⟩

/-- Automatic finiteness of `H¹(G_S, M) / R·[Z]` at `v = (2)`. -/
theorem kato_H1_length_ne_top
    {H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod : Type*}
    [AddCommGroup H1PlusModZ] [AddCommGroup H1ModZ] [AddCommGroup H1RealMod]
    [AddCommGroup H2Plus] [AddCommGroup H2] [AddCommGroup H2RealMod]
    [Module R H1PlusModZ] [Module R H1ModZ] [Module R H1RealMod]
    [Module R H2Plus] [Module R H2] [Module R H2RealMod]
    (h2 : Irreducible (2 : R))
    (Zb : R) (hZb : Zb ≠ 0)
    (gen : Generates R (2 * Zb) H1PlusModZ H2Plus)
    (tc : RealComponentType)
    (eH1Real : H1RealMod ≃ₗ[R] (realTateModule R tc).H1Real)
    (eH2Real : H2RealMod ≃ₗ[R] (realTateModule R tc).H2Real)
    (seq : FiberExactSeq R H1PlusModZ H1ModZ H1RealMod H2Plus H2 H2RealMod) :
    Module.length R H1ModZ ≠ ⊤ := by
  rw [kato_mu_equality_at_two h2 Zb hZb gen tc eH1Real eH2Real seq]
  have h2Zb : (2 : R) * Zb ≠ 0 := mul_ne_zero h2.ne_zero hZb
  have hval_ne_top : IsDiscreteValuationRing.addVal R (2 * Zb) ≠ ⊤ := by
    rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact h2Zb
  exact WithTop.add_ne_top.mpr ⟨hval_ne_top, kato_H2_length_ne_top h2 Zb gen tc eH2Real seq⟩

end MasterTheorem

end IwasawaP2
