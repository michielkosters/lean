module

public import Mathlib
public import FormalConjecturesProofs.SchanuelInterface
public import FormalConjecturesProofs.OddZetaConsequences

/-!
# Full Erdős–Szemerédi Sum-Product Theorem for Finitely Generated Char-0 Fields & Transcendental Fields

This module extends `Deicyde/alpoge-dec14`'s `ErdosSzemeredi.lean` (`ThreeSets`, `ManyTerms`,
`Statement`) from number fields to **all finitely generated characteristic-zero fields** and
concrete **transcendental fields** arising from `openai/math`'s `SchanuelConjecture` and
`AlgebraicIndependentPiOddZeta`:

1. **Localization-by-Inverses Specialization (`exists_numberField_hom_injOn`):**
   For any characteristic-zero field `K` with a finite `ℚ`-algebraically independent tuple
   `t : Fin r → K` and finite extension degree `[K : ℚ(t)] ≤ d`, and any finite set
   `S : Finset K` of nonzero elements, there exist a number field `F` with `[F : ℚ] ≤ d`,
   a subring `R : Subring K` containing `S`, and a ring homomorphism `φ : R →+* F`
   mapping every element of `S` to a nonzero element of `F` (proven elementarily without
   Hilbert's Irreducibility Theorem).
2. **Finitely Generated Characteristic-Zero Erdős–Szemerédi (`erdosSzemeredi_threeSets_fgCharZero`,
   `erdosSzemeredi_manyTerms_fgCharZero`, `erdosSzemeredi_rationalFunctionField`):**
   Lifts both `ThreeSets` and `ManyTerms` to `K` with the **exact same explicit constants**
   independent of the transcendence degree `r`.
3. **Transcendental Exponential & Odd-Zeta Fields (`erdosSzemeredi_exp_field`,
   `erdosSzemeredi_pi_oddZeta_field`):**
   Assuming `Alpoge.ErdosSzemeredi.Statement` and `SchanuelConjecture` (resp.
   `AlgebraicIndependentPiOddZeta`), both `ThreeSets` and `ManyTerms` hold with `d = 1`
   on `ℚ(e^{β₁}, …, e^{βₘ})` for `ℚ`-linearly independent algebraic `βᵢ` and on
   `ℚ(π, ζ(3), ζ(5), …, ζ(2m+1))`.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.ErdosSzemerediCharZero

/-! ## Verbatim `Deicyde/alpoge-dec14` Interface (`ErdosSzemeredi.lean`) -/

namespace Alpoge

namespace ErdosSzemeredi

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm

abbrev tower := AbcStatement.tower
abbrev ThreeSets := Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets
abbrev ManyTerms := Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

def Statement : Prop :=
  Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets ∧ Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms

end ErdosSzemeredi

end Alpoge

/-! ## Part 1: Localization-by-Inverses Specialization Lemma -/

section Specialization

open scoped IntermediateField

private lemma mvPolynomial_exists_eval_ne_zero :
    ∀ (r : ℕ) (D : MvPolynomial (Fin r) ℚ), D ≠ 0 → ∃ q : Fin r → ℚ, MvPolynomial.eval q D ≠ 0
  | 0, D, hD => by
    refine ⟨Fin.elim0, ?_⟩
    have hcoeff : MvPolynomial.eval (Fin.elim0 : Fin 0 → ℚ) D =
        MvPolynomial.isEmptyRingEquiv ℚ (Fin 0) D := by
      have h1 : (MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℚ) : MvPolynomial (Fin 0) ℚ →ₐ[ℚ] ℚ) =
          (Algebra.ofId ℚ ℚ).comp (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toAlgHom := by
        ext i; exact Fin.elim0 i
      exact congrArg (fun f : MvPolynomial (Fin 0) ℚ →ₐ[ℚ] ℚ => f D) h1
    rw [hcoeff]
    intro h0
    exact hD ((MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)).injective (by simpa using h0))
  | r + 1, D, hD => by
    let e := MvPolynomial.finSuccEquiv ℚ r
    let P : Polynomial (MvPolynomial (Fin r) ℚ) := e D
    have hP : P ≠ 0 := fun h0 => hD (e.injective (by simpa [P] using h0))
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    obtain ⟨q₀, hq₀⟩ := mvPolynomial_exists_eval_ne_zero r P.leadingCoeff hlc
    let p_uni : Polynomial ℚ := P.map (MvPolynomial.eval q₀)
    have hp_uni : p_uni ≠ 0 := by
      intro h0
      apply hq₀
      have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff P.natDegree) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hcoeff
      exact hcoeff
    obtain ⟨a, ha⟩ : ∃ a : ℚ, p_uni.eval a ≠ 0 := by
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset p_uni.roots.toFinset
      refine ⟨a, fun h0 => ha ?_⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_uni]
      exact h0
    refine ⟨Fin.cons a q₀, ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval' q₀ a D]
    exact ha

private lemma mem_algebra_adjoin_eq_aeval {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (t : Fin r → K) {y : K} (hy : y ∈ Algebra.adjoin ℚ (Set.range t)) :
    ∃ p : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t p = y := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨MvPolynomial.X i, by simp⟩
  | algebraMap q =>
    exact ⟨MvPolynomial.C q, by simp⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, map_add _ _ _⟩
  | mul _ _ _ _ hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p * q, map_mul _ _ _⟩

private lemma aeval_mem_algebra_adjoin {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (t : Fin r → K) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t p ∈ Algebra.adjoin ℚ (Set.range t) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using (Algebra.adjoin ℚ (Set.range t)).algebraMap_mem q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma mem_adjoin_eq_aeval_div {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {t : Fin r → K} {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range t)) :
    ∃ num den : MvPolynomial (Fin r) ℚ, den ≠ 0 ∧
      x = MvPolynomial.aeval t num / MvPolynomial.aeval t den := by
  rw [IntermediateField.mem_adjoin_iff_div] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨num, hnum⟩ := mem_algebra_adjoin_eq_aeval t ha
  obtain ⟨den, hden⟩ := mem_algebra_adjoin_eq_aeval t hb
  by_cases hd0 : den = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    have hb0 : b = 0 := by rw [← hden, hd0, map_zero]
    simp [hb0]
  · exact ⟨num, den, hd0, by rw [hnum, hden]⟩

private lemma exists_common_denom_mvPolynomial {K : Type*} [Field K] [CharZero K]
    {r : ℕ} (t : Fin r → K) (ht : AlgebraicIndependent ℚ t)
    (T : Finset (IntermediateField.adjoin ℚ (Set.range t))) :
    ∃ D : MvPolynomial (Fin r) ℚ, D ≠ 0 ∧
      ∀ e ∈ T, ∃ N : MvPolynomial (Fin r) ℚ,
        (e : K) = MvPolynomial.aeval t N / MvPolynomial.aeval t D := by
  classical
  induction T using Finset.induction with
  | empty =>
    exact ⟨1, one_ne_zero, fun e he => absurd he (Finset.notMem_empty e)⟩
  | @insert e T heT ih =>
    obtain ⟨D₁, hD₁, hrep₁⟩ := ih
    obtain ⟨n, d, hd, he⟩ := mem_adjoin_eq_aeval_div e.2
    refine ⟨d * D₁, mul_ne_zero hd hD₁, fun x hx => ?_⟩
    have haeval_inj : Function.Injective (MvPolynomial.aeval t) := ht
    have hdK : MvPolynomial.aeval t d ≠ 0 := by
      intro h0; exact hd (haeval_inj (by simpa using h0))
    have hD₁K : MvPolynomial.aeval t D₁ ≠ 0 := by
      intro h0; exact hD₁ (haeval_inj (by simpa using h0))
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · refine ⟨n * D₁, ?_⟩
      rw [he, map_mul, map_mul, mul_div_mul_right _ _ hD₁K]
    · obtain ⟨N, hN⟩ := hrep₁ x hxT
      refine ⟨N * d, ?_⟩
      rw [hN, map_mul, map_mul, mul_comm (MvPolynomial.aeval t d),
        mul_div_mul_right _ _ hdK]

/-- **Localization-by-Inverses Specialization Lemma:**
For any field `K` of characteristic `0`, any finite `ℚ`-algebraically independent tuple
`t : Fin r → K` with `[K : ℚ(t)] ≤ d`, and any finite set `S : Finset K` of nonzero elements,
there exist a number field `F` with `[F : ℚ] ≤ d`, a subring `R : Subring K` containing `S`,
and a ring homomorphism `φ : R →+* F` sending every element of `S` to a nonzero element of `F`. -/
theorem exists_numberField_hom_injOn {K : Type*} [Field K] [CharZero K] {r d : ℕ}
    (t : Fin r → K) (ht : AlgebraicIndependent ℚ t)
    [FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K]
    (hd : Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K ≤ d)
    (S : Finset K) (hS : ∀ x ∈ S, x ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (R : Subring K) (φ : R →+* F),
      Module.finrank ℚ F ≤ d ∧ (∀ x ∈ S, x ∈ R) ∧
      (∀ x ∈ S, ∀ hx : x ∈ R, φ ⟨x, hx⟩ ≠ 0) := by
  classical
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range t)
  change Module.finrank E K ≤ d at hd
  have : PerfectField E := PerfectField.ofCharZero
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.of_finite E K
  have hsep : Algebra.IsSeparable E K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element E K
  have hα_int : IsIntegral E α := Algebra.IsIntegral.isIntegral α
  let f : Polynomial E := minpoly E α
  have hf_monic : f.Monic := minpoly.monic hα_int
  have hf_deg_pos : 0 < f.natDegree := minpoly.natDegree_pos hα_int
  have hf_deg_le : f.natDegree ≤ d := by
    have h1 : Module.finrank E E⟮α⟯ = f.natDegree := IntermediateField.adjoin.finrank hα_int
    have h2 : Module.finrank E E⟮α⟯ = Module.finrank E K :=
      ((IntermediateField.equivOfEq hα_top).trans IntermediateField.topEquiv).toLinearEquiv.finrank_eq
    omega
  -- Every element of `K` lies in `E⟮α⟯ = ⊤`, hence is `Polynomial.aeval α p` for some `p : E[X]`.
  have hmem_poly : ∀ x : K, ∃ p : Polynomial E, Polynomial.aeval α p = x := by
    intro x
    have hx : x ∈ (Algebra.adjoin E {α} : Subalgebra E K) := by
      have halg_top : Algebra.adjoin E {α} = ⊤ :=
        Algebra.adjoin_eq_top_of_primitive_element hα_int.isAlgebraic hα_top
      rw [halg_top]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx
    exact hx
  choose polyRep hpolyRep using hmem_poly
  let T : Finset E :=
    f.support.image f.coeff ∪
      S.biUnion (fun s => (polyRep s).support.image (polyRep s).coeff) ∪
      S.biUnion (fun s => (polyRep s⁻¹).support.image (polyRep s⁻¹).coeff)
  obtain ⟨D, hD, hrepD⟩ := exists_common_denom_mvPolynomial t ht T
  -- Construct `L := Localization.Away D` and its injective embedding `ι_E : L →+* E`.
  let P := MvPolynomial (Fin r) ℚ
  let L := Localization.Away D
  have hsub_adjoin : Algebra.adjoin ℚ (Set.range t) ≤ E.toSubalgebra :=
    Algebra.adjoin_le fun x hx => IntermediateField.subset_adjoin ℚ (Set.range t) hx
  let ι_P : P →+* E :=
    { toFun := fun p => ⟨MvPolynomial.aeval t p, hsub_adjoin (aeval_mem_algebra_adjoin t p)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  have hι_P_inj : Function.Injective ι_P := by
    intro a b hab
    apply ht
    exact congrArg Subtype.val hab
  have hD_unit : IsUnit (ι_P D) :=
    IsUnit.mk0 _ (fun h0 => hD (hι_P_inj (by simpa using h0)))
  let ι_E : L →+* E := IsLocalization.Away.lift D hD_unit
  have hι_E_inj : Function.Injective ι_E := by
    intro a b hab
    obtain ⟨⟨na, sa⟩, ha⟩ := IsLocalization.surj (Submonoid.powers D) a
    obtain ⟨⟨nb, sb⟩, hb⟩ := IsLocalization.surj (Submonoid.powers D) b
    have hι_eq : ∀ p : P, ι_E (algebraMap P L p) = ι_P p := fun p =>
      IsLocalization.Away.lift_eq D hD_unit p
    have haE : ι_E a * ι_P sa.1 = ι_P na := by
      rw [← hι_eq sa.1, ← map_mul, ha, hι_eq na]
    have hbE : ι_E b * ι_P sb.1 = ι_P nb := by
      rw [← hι_eq sb.1, ← map_mul, hb, hι_eq nb]
    have hmul := congrArg (fun z : E => z * ι_P sa.1 * ι_P sb.1) hab
    rw [haE, mul_assoc, mul_comm (ι_P sa.1) (ι_P sb.1), ← mul_assoc, hbE] at hmul
    rw [← map_mul, ← map_mul] at hmul
    have hPeq : na * sb.1 = nb * sa.1 := hι_P_inj hmul
    have hL : a * algebraMap P L (sa.1 * sb.1) = b * algebraMap P L (sa.1 * sb.1) := by
      calc a * algebraMap P L (sa.1 * sb.1)
          = (a * algebraMap P L sa.1) * algebraMap P L sb.1 := by rw [map_mul, mul_assoc]
        _ = algebraMap P L (na * sb.1) := by rw [ha, map_mul]
        _ = algebraMap P L (nb * sa.1) := by rw [hPeq]
        _ = (b * algebraMap P L sb.1) * algebraMap P L sa.1 := by rw [map_mul, hb]
        _ = b * algebraMap P L (sa.1 * sb.1) := by rw [map_mul]; ring
    have hunit : IsUnit (algebraMap P L (sa.1 * sb.1)) :=
      IsLocalization.map_units L (⟨sa.1 * sb.1, Submonoid.mul_mem _ sa.2 sb.2⟩ : Submonoid.powers D)
    exact hunit.mul_right_cancel hL
  have hT_mem_range : ∀ e ∈ T, e ∈ ι_E.range := by
    intro e he
    obtain ⟨N, hN⟩ := hrepD e he
    refine ⟨IsLocalization.mk' L N ⟨D, Submonoid.mem_powers D⟩, ?_⟩
    apply Subtype.ext
    have hspec : ι_E (IsLocalization.mk' L N ⟨D, Submonoid.mem_powers D⟩) * ι_P D = ι_P N := by
      have h' := congrArg ι_E (IsLocalization.mk'_spec L N ⟨D, Submonoid.mem_powers D⟩)
      rw [map_mul] at h'
      simpa [ι_E, IsLocalization.Away.lift_eq] using h'
    have hDK : (ι_P D : K) ≠ 0 := by
      intro h0
      exact hD (hι_P_inj (Subtype.ext (by simpa using h0)))
    have hspecK := congrArg Subtype.val hspec
    change (ι_E _ : K) * MvPolynomial.aeval t D = MvPolynomial.aeval t N at hspecK
    rw [hN]
    exact eq_div_of_mul_eq hDK hspecK
  -- Lift any polynomial with coefficients in `T` to `Polynomial L`.
  let liftPoly (p : Polynomial E) (hp : ∀ i ∈ p.support, p.coeff i ∈ T) :
      { q : Polynomial L // q.map ι_E = p } := by
    refine ⟨∑ i ∈ p.support.attach,
      Polynomial.C (Classical.choose (hT_mem_range (p.coeff i.1) (hp i.1 i.2))) *
        Polynomial.X ^ i.1, ?_⟩
    rw [Polynomial.map_sum]
    conv_rhs => rw [p.as_sum_support_C_mul_X_pow, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Classical.choose_spec (hT_mem_range (p.coeff i.1) (hp i.1 i.2))]
  -- Lift `f` to a MONIC polynomial `F_L : Polynomial L` of the same degree.
  have hF_supp : ∀ i ∈ f.support.erase f.natDegree, f.coeff i ∈ T := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hi)))
  let F_L : Polynomial L :=
    Polynomial.X ^ f.natDegree +
      ∑ i ∈ (f.support.erase f.natDegree).attach,
        Polynomial.C (Classical.choose (hT_mem_range (f.coeff i.1) (hF_supp i.1 i.2))) *
          Polynomial.X ^ i.1
  have hFL_map : F_L.map ι_E = f := by
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    have hsum : (∑ i ∈ (f.support.erase f.natDegree).attach,
        (Polynomial.C (Classical.choose (hT_mem_range (f.coeff i.1) (hF_supp i.1 i.2))) *
          Polynomial.X ^ i.1).map ι_E) =
        ∑ i ∈ f.support.erase f.natDegree, Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
      conv_rhs => rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Classical.choose_spec (hT_mem_range (f.coeff i.1) (hF_supp i.1 i.2))]
    rw [hsum]
    have hmem_deg : f.natDegree ∈ f.support :=
      Polynomial.mem_support_iff.mpr (by
        rw [← Polynomial.leadingCoeff, hf_monic.leadingCoeff]
        exact one_ne_zero)
    have h1 : Polynomial.X ^ f.natDegree =
        Polynomial.C (f.coeff f.natDegree) * Polynomial.X ^ f.natDegree := by
      rw [hf_monic.coeff_natDegree, map_one, one_mul]
    conv_lhs =>
      rw [h1, Finset.add_sum_erase f.support (fun i => Polynomial.C (f.coeff i) * Polynomial.X ^ i)
        hmem_deg]
    exact f.as_sum_support_C_mul_X_pow.symm
  have hFL_monic : F_L.Monic := by
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe f.natDegree)).mpr fun i _ => ?_
    have hi_supp : i.1 ∈ f.support := Finset.mem_of_mem_erase i.2
    have hi_ne : i.1 ≠ f.natDegree := Finset.ne_of_mem_erase i.2
    have hi_lt : i.1 < f.natDegree :=
      lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ hi_supp) hi_ne
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr hi_lt
  have hFL_deg : F_L.natDegree = f.natDegree := by
    have h := hFL_monic.natDegree_map ι_E
    rw [hFL_map] at h
    exact h.symm
  -- Choose `q : Fin r → ℚ` with `MvPolynomial.eval q D ≠ 0`.
  obtain ⟨q, hq⟩ := mvPolynomial_exists_eval_ne_zero r D hD
  let ev_q : L →+* ℚ := IsLocalization.Away.lift D (IsUnit.mk0 _ hq)
  let f_q : Polynomial ℚ := F_L.map ev_q
  have hfq_monic : f_q.Monic := hFL_monic.map ev_q
  have hfq_deg : f_q.natDegree = f.natDegree := by
    rw [← hFL_deg]
    exact hFL_monic.natDegree_map ev_q
  have hfq_not_unit : ¬ IsUnit f_q := by
    intro hu
    have h0 : f_q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irr, hg_dvd⟩ :=
    WfDvdMonoid.exists_irreducible_factor hfq_not_unit hfq_monic.ne_zero
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let F : Type := AdjoinRoot g
  have hF_fin : FiniteDimensional ℚ F := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have hF_char : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have hF_nf : NumberField F := ⟨⟩
  have hF_rank : Module.finrank ℚ F ≤ d := by
    have hr1 : Module.finrank ℚ F = g.natDegree := by
      rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    have hr2 : g.natDegree ≤ f_q.natDegree :=
      Polynomial.natDegree_le_of_dvd hg_dvd hfq_monic.ne_zero
    omega
  -- Define `Φ_K : L[X] →+* K` and `Φ_F : L[X] →+* F`, and set `R := Φ_K.range`.
  let ι_K : L →+* K := (algebraMap E K).comp ι_E
  let Φ_K : Polynomial L →+* K := Polynomial.eval₂RingHom ι_K α
  let σ : L →+* F := (algebraMap ℚ F).comp ev_q
  let Φ_F : Polynomial L →+* F := Polynomial.eval₂RingHom σ (AdjoinRoot.root g)
  have hker : ∀ p : Polynomial L, Φ_K p = 0 → Φ_F p = 0 := by
    intro p hpK
    have hpE : Polynomial.aeval α (p.map ι_E) = 0 := by
      simpa [Φ_K, ι_K, Polynomial.aeval_def, Polynomial.eval₂_map] using hpK
    have hdvd_E : f ∣ p.map ι_E := minpoly.dvd E α hpE
    have hdiv : p = F_L * (p /ₘ F_L) + p %ₘ F_L := by
      rw [add_comm]
      exact (Polynomial.modByMonic_add_div p F_L).symm
    have hrem_zero : p %ₘ F_L = 0 := by
      by_contra hrem_ne
      have hrem_E_ne : (p %ₘ F_L).map ι_E ≠ 0 := by
        intro h0
        apply hrem_ne
        ext i
        apply hι_E_inj
        have := congrArg (fun r : Polynomial E => r.coeff i) h0
        simpa [Polynomial.coeff_map] using this
      have hdvd_rem : f ∣ (p %ₘ F_L).map ι_E := by
        have hmap := congrArg (Polynomial.map ι_E) hdiv
        rw [Polynomial.map_add, Polynomial.map_mul, hFL_map] at hmap
        rw [hmap] at hdvd_E
        exact (dvd_add_right (dvd_mul_right f _)).mp hdvd_E
      have hdeg_le : f.natDegree ≤ ((p %ₘ F_L).map ι_E).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_rem hrem_E_ne
      have hdeg_lt : (p %ₘ F_L).natDegree < F_L.natDegree :=
        Polynomial.natDegree_modByMonic_lt p hFL_monic (by
          intro h1
          have := congrArg Polynomial.natDegree h1
          rw [hFL_deg, Polynomial.natDegree_one] at this
          omega)
      have hdeg_map : ((p %ₘ F_L).map ι_E).natDegree ≤ (p %ₘ F_L).natDegree :=
        Polynomial.natDegree_map_le
      omega
    have hdvd_L : F_L ∣ p := by
      refine ⟨p /ₘ F_L, ?_⟩
      rw [hrem_zero, add_zero] at hdiv
      exact hdiv
    obtain ⟨q_L, rfl⟩ := hdvd_L
    rw [map_mul]
    have hFL_F : Φ_F F_L = 0 := by
      have h1 : Φ_F F_L = Polynomial.aeval (AdjoinRoot.root g) f_q := by
        dsimp only [Φ_F, σ, f_q, F]
        rw [Polynomial.coe_eval₂RingHom, Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [h1]
      obtain ⟨k, hk⟩ := hg_dvd
      rw [hk, map_mul]
      have halg : algebraMap ℚ (AdjoinRoot g) = AdjoinRoot.of g :=
        RingHom.ext fun q => by rw [eq_ratCast, eq_ratCast]
      have hroot : Polynomial.aeval (AdjoinRoot.root g) g = 0 := by
        rw [Polynomial.aeval_def, halg, AdjoinRoot.eval₂_root]
      change Polynomial.aeval (AdjoinRoot.root g) g * Polynomial.aeval (AdjoinRoot.root g) k = 0
      rw [hroot, zero_mul]
    rw [hFL_F, zero_mul]
  let R : Subring K := Φ_K.range
  have hker_eq : ∀ p₁ p₂ : Polynomial L, Φ_K p₁ = Φ_K p₂ → Φ_F p₁ = Φ_F p₂ := by
    intro p₁ p₂ h
    have h0 : Φ_K (p₁ - p₂) = 0 := by rw [map_sub, h, sub_self]
    have h1 := hker (p₁ - p₂) h0
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  let φ : R →+* F :=
    { toFun := fun r => Φ_F (Classical.choose r.2)
      map_one' := by
        rw [← map_one Φ_F]
        apply hker_eq _ 1
        rw [map_one]
        exact Classical.choose_spec (1 : R).2
      map_mul' := fun a b => by
        rw [← map_mul]
        apply hker_eq _ (Classical.choose a.2 * Classical.choose b.2)
        rw [map_mul, Classical.choose_spec a.2, Classical.choose_spec b.2]
        exact Classical.choose_spec (a * b).2
      map_zero' := by
        rw [← map_zero Φ_F]
        apply hker_eq _ 0
        rw [map_zero]
        exact Classical.choose_spec (0 : R).2
      map_add' := fun a b => by
        rw [← map_add]
        apply hker_eq _ (Classical.choose a.2 + Classical.choose b.2)
        rw [map_add, Classical.choose_spec a.2, Classical.choose_spec b.2]
        exact Classical.choose_spec (a + b).2 }
  have hmem_R_of_poly : ∀ x : K,
      (∀ i ∈ (polyRep x).support, (polyRep x).coeff i ∈ T) → x ∈ R := by
    intro x hxT
    obtain ⟨P_x, hPx⟩ := liftPoly (polyRep x) hxT
    refine ⟨P_x, ?_⟩
    have hval : Φ_K P_x = Polynomial.aeval α (polyRep x) := by
      simp [Φ_K, ι_K, Polynomial.aeval_def, ← hPx, Polynomial.eval₂_map]
    rw [hval, hpolyRep x]
  have hSR : ∀ x ∈ S, x ∈ R := fun x hx =>
    hmem_R_of_poly x fun i hi =>
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hi⟩))
  have hSinvR : ∀ x ∈ S, x⁻¹ ∈ R := fun x hx =>
    hmem_R_of_poly x⁻¹ fun i hi =>
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hi⟩)
  refine ⟨F, inferInstance, hF_nf, R, φ, hF_rank, hSR, fun x hxS hxR => ?_⟩
  have hmul_R : (⟨x, hxR⟩ : R) * ⟨x⁻¹, hSinvR x hxS⟩ = 1 := by
    ext
    exact mul_inv_cancel₀ (hS x hxS)
  intro h0
  have h1 : φ (⟨x, hxR⟩ * ⟨x⁻¹, hSinvR x hxS⟩) = φ 1 := congrArg φ hmul_R
  rw [map_mul, map_one, h0, zero_mul] at h1
  exact zero_ne_one h1

end Specialization

/-! ## Part 2: Full Erdős–Szemerédi for Finitely Generated Char-0 Fields -/

section FinitelyGeneratedCharZero

open Finset Module Alpoge.ErdosSzemeredi
open scoped Pointwise Classical

private def diffSet {K : Type*} [Ring K] (A : Finset K) : Finset K :=
  A.offDiag.image (fun p => p.1 - p.2)

private lemma diffSet_ne_zero {K : Type*} [Ring K] {A : Finset K} {x : K}
    (hx : x ∈ diffSet A) : x ≠ 0 := by
  rw [diffSet, Finset.mem_image] at hx
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
  rw [Finset.mem_offDiag] at hab
  exact sub_ne_zero.mpr hab.2.2

/-- **Full 3-Set Erdős–Szemerédi Theorem for Finitely Generated Char-0 Fields:**
Lifts `Alpoge.ErdosSzemeredi.ThreeSets` to any characteristic-zero field `K` of finite
degree `≤ d` over `ℚ(t₁, …, tᵣ)` (`AlgebraicIndependent ℚ t`), with the **exact same
explicit threshold** `tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)` independent of `r`. -/
theorem erdosSzemeredi_threeSets_fgCharZero
    (hES : ThreeSets)
    {K : Type*} [Field K] [CharZero K] {r d n : ℕ}
    (t : Fin r → K) (ht : AlgebraicIndependent ℚ t)
    [FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K]
    (hd : Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K ≤ d)
    (A B C : Finset K) (N : ℕ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hA0 : (0 : K) ∉ A) (hC0 : (0 : K) ∉ C)
    (hAN : #A ≤ N) (hBN : #B ≤ N) (hCN : #C ≤ N)
    (hN : tower 9 (10 ^ 9 * (n + 1) ^ 2 + d) ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
      (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C) := by
  classical
  let S : Finset K := A ∪ C ∪ B.erase 0 ∪ diffSet A ∪ diffSet B ∪ diffSet C
  have hS : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    simp only [S, Finset.mem_union] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx)
    · exact fun h0 => hA0 (h0 ▸ hx)
    · exact fun h0 => hC0 (h0 ▸ hx)
    · exact (Finset.mem_erase.mp hx).1
    · exact diffSet_ne_zero hx
    · exact diffSet_ne_zero hx
    · exact diffSet_ne_zero hx
  obtain ⟨F, _, _, R, φ, hF_rank, hSR, hφ_nz⟩ :=
    exists_numberField_hom_injOn t ht hd S hS
  let ψ : K → F := fun x => if hx : x ∈ R then φ ⟨x, hx⟩ else 0
  have hAR : ∀ x ∈ A, x ∈ R := fun x hx =>
    hSR x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))))
  have hCR : ∀ x ∈ C, x ∈ R := fun x hx =>
    hSR x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))))
  have hBR : ∀ x ∈ B, x ∈ R := by
    intro x hx
    by_cases hx0 : x = 0
    · simp only [hx0]
      exact R.zero_mem
    · exact hSR x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hx0, hx⟩)))))
  have hψ_add : ∀ {x y : K}, x ∈ R → y ∈ R → ψ (x + y) = ψ x + ψ y := by
    intro x y hx hy
    have hxy : x + y ∈ R := R.add_mem hx hy
    simp only [ψ, hx, hy, hxy, ↓reduceDIte]
    exact map_add φ ⟨x, hx⟩ ⟨y, hy⟩
  have hψ_mul : ∀ {x y : K}, x ∈ R → y ∈ R → ψ (x * y) = ψ x * ψ y := by
    intro x y hx hy
    have hxy : x * y ∈ R := R.mul_mem hx hy
    simp only [ψ, hx, hy, hxy, ↓reduceDIte]
    exact map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
  have hψ_sub : ∀ {x y : K}, x ∈ R → y ∈ R → ψ (x - y) = ψ x - ψ y := by
    intro x y hx hy
    have hxy : x - y ∈ R := R.sub_mem hx hy
    simp only [ψ, hx, hy, hxy, ↓reduceDIte]
    exact map_sub φ ⟨x, hx⟩ ⟨y, hy⟩
  have hinjA : Set.InjOn ψ A := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff : x - y ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩)))
    have hnz : φ ⟨x - y, hSR _ hdiff⟩ ≠ 0 := hφ_nz _ hdiff (hSR _ hdiff)
    apply hnz
    have hsub : φ ⟨x - y, hSR _ hdiff⟩ = ψ (x - y) := by simp [ψ, hSR _ hdiff]
    rw [hsub, hψ_sub (hAR x hx) (hAR y hy), hxy, sub_self]
  have hinjB : Set.InjOn ψ B := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff : x - y ∈ S := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩))
    have hnz : φ ⟨x - y, hSR _ hdiff⟩ ≠ 0 := hφ_nz _ hdiff (hSR _ hdiff)
    apply hnz
    have hsub : φ ⟨x - y, hSR _ hdiff⟩ = ψ (x - y) := by simp [ψ, hSR _ hdiff]
    rw [hsub, hψ_sub (hBR x hx) (hBR y hy), hxy, sub_self]
  have hinjC : Set.InjOn ψ C := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff : x - y ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩)
    have hnz : φ ⟨x - y, hSR _ hdiff⟩ ≠ 0 := hφ_nz _ hdiff (hSR _ hdiff)
    apply hnz
    have hsub : φ ⟨x - y, hSR _ hdiff⟩ = ψ (x - y) := by simp [ψ, hSR _ hdiff]
    rw [hsub, hψ_sub (hCR x hx) (hCR y hy), hxy, sub_self]
  let A_F := A.image ψ
  let B_F := B.image ψ
  let C_F := C.image ψ
  have hcardA : #A_F = #A := Finset.card_image_of_injOn hinjA
  have hcardB : #B_F = #B := Finset.card_image_of_injOn hinjB
  have hcardC : #C_F = #C := Finset.card_image_of_injOn hinjC
  have hAF0 : (0 : F) ∉ A_F := by
    intro h0
    rw [Finset.mem_image] at h0
    obtain ⟨a, ha, ha0⟩ := h0
    have haS : a ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))))
    have hnz := hφ_nz a haS (hAR a ha)
    simp only [ψ, hAR a ha, ↓reduceDIte] at ha0
    exact hnz ha0
  have hCF0 : (0 : F) ∉ C_F := by
    intro h0
    rw [Finset.mem_image] at h0
    obtain ⟨c, hc, hc0⟩ := h0
    have hcS : c ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc))))
    have hnz := hφ_nz c hcS (hCR c hc)
    simp only [ψ, hCR c hc, ↓reduceDIte] at hc0
    exact hnz hc0
  have hsum_le : #(A_F + B_F) ≤ #(A + B) := by
    have hsub : A_F + B_F ⊆ (A + B).image ψ := by
      intro z hz
      rw [Finset.mem_add] at hz
      obtain ⟨fa, hfa, fb, hfb, rfl⟩ := hz
      rw [Finset.mem_image] at hfa hfb
      obtain ⟨a, ha, rfl⟩ := hfa
      obtain ⟨b, hb, rfl⟩ := hfb
      rw [← hψ_add (hAR a ha) (hBR b hb)]
      exact Finset.mem_image_of_mem ψ (Finset.add_mem_add ha hb)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hprod_le : #(A_F * C_F) ≤ #(A * C) := by
    have hsub : A_F * C_F ⊆ (A * C).image ψ := by
      intro z hz
      rw [Finset.mem_mul] at hz
      obtain ⟨fa, hfa, fc, hfc, rfl⟩ := hz
      rw [Finset.mem_image] at hfa hfc
      obtain ⟨a, ha, rfl⟩ := hfa
      obtain ⟨c, hc, rfl⟩ := hfc
      rw [← hψ_mul (hAR a ha) (hCR c hc)]
      exact Finset.mem_image_of_mem ψ (Finset.mul_mem_mul ha hc)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmain := hES d n F hF_rank A_F B_F C_F N (hA.image ψ) (hB.image ψ) (hC.image ψ) hAF0 hCF0
    (hcardA ▸ hAN) (hcardB ▸ hBN) (hcardC ▸ hCN) hN
  rw [hcardA, hcardB, hcardC] at hmain
  rcases hmain with hsum | hprod
  · left
    exact lt_of_lt_of_le hsum (by exact_mod_cast hsum_le)
  · right
    exact lt_of_lt_of_le hprod (by exact_mod_cast hprod_le)

/-- **Full Many-Fold Erdős–Szemerédi Theorem for Finitely Generated Char-0 Fields:**
Lifts `Alpoge.ErdosSzemeredi.ManyTerms` (`h`-fold sums/products) to any characteristic-zero
field `K` of finite degree `≤ d` over `ℚ(t₁, …, tᵣ)` (`AlgebraicIndependent ℚ t`), with the
**exact same explicit constant** `tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)`
independent of `r`. -/
theorem erdosSzemeredi_manyTerms_fgCharZero
    (hES : ManyTerms)
    {K : Type} [Field K] [CharZero K] {h r d n : ℕ} (hh : 2 ≤ h)
    (t : Fin r → K) (ht : AlgebraicIndependent ℚ t)
    [FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K]
    (hd : Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K ≤ d)
    (A : Finset K) (hA : A.Nonempty) :
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
      (tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) : ℝ) *
        max (#(Corollaries.SumProduct.sums h A) : ℝ) (#(Corollaries.SumProduct.prods h A) : ℝ) := by
  classical
  let S : Finset K := A.erase 0 ∪ diffSet A
  have hS : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_erase.mp hx).1
    · exact diffSet_ne_zero hx
  obtain ⟨F, _, _, R, φ, hF_rank, hSR, hφ_nz⟩ :=
    exists_numberField_hom_injOn t ht hd S hS
  let ψ : K → F := fun x => if hx : x ∈ R then φ ⟨x, hx⟩ else 0
  have hAR : ∀ x ∈ A, x ∈ R := by
    intro x hx
    by_cases hx0 : x = 0
    · simp only [hx0]
      exact R.zero_mem
    · exact hSR x (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hx0, hx⟩))
  have hψ_sub : ∀ {x y : K}, x ∈ R → y ∈ R → ψ (x - y) = ψ x - ψ y := by
    intro x y hx hy
    have hxy : x - y ∈ R := R.sub_mem hx hy
    simp only [ψ, hx, hy, hxy, ↓reduceDIte]
    exact map_sub φ ⟨x, hx⟩ ⟨y, hy⟩
  have hψ_sum : ∀ (g : Fin h → K), (∀ i, g i ∈ R) →
      ψ (∑ i, g i) = ∑ i, ψ (g i) := by
    intro g hg
    have hsumR : (∑ i, g i) ∈ R := R.sum_mem fun i _ => hg i
    simp only [ψ, hsumR, ↓reduceDIte]
    trans ∑ i, φ ⟨g i, hg i⟩
    · rw [← map_sum φ]
      congr 1
      ext
      simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [hg i]
  have hψ_prod : ∀ (g : Fin h → K), (∀ i, g i ∈ R) →
      ψ (∏ i, g i) = ∏ i, ψ (g i) := by
    intro g hg
    have hprodR : (∏ i, g i) ∈ R := R.prod_mem fun i _ => hg i
    simp only [ψ, hprodR, ↓reduceDIte]
    trans ∏ i, φ ⟨g i, hg i⟩
    · rw [← map_prod φ]
      congr 1
      ext
      simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [hg i]
  have hinjA : Set.InjOn ψ A := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff : x - y ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩)
    have hnz : φ ⟨x - y, hSR _ hdiff⟩ ≠ 0 := hφ_nz _ hdiff (hSR _ hdiff)
    apply hnz
    have hsub : φ ⟨x - y, hSR _ hdiff⟩ = ψ (x - y) := by simp [ψ, hSR _ hdiff]
    rw [hsub, hψ_sub (hAR x hx) (hAR y hy), hxy, sub_self]
  let A_F := A.image ψ
  have hcardA : #A_F = #A := Finset.card_image_of_injOn hinjA
  have hsums_le : #(Corollaries.SumProduct.sums h A_F) ≤ #(Corollaries.SumProduct.sums h A) := by
    have hsub : Corollaries.SumProduct.sums h A_F ⊆ (Corollaries.SumProduct.sums h A).image ψ := by
      intro z hz
      rw [Corollaries.SumProduct.sums, Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [Fintype.mem_piFinset] at hy
      have hx : ∀ i : Fin h, ∃ x ∈ A, ψ x = y i := fun i => Finset.mem_image.mp (hy i)
      choose g hgA hgy using hx
      have hgy_eq : (∑ i, y i) = ψ (∑ i, g i) := by
        rw [hψ_sum g fun i => hAR (g i) (hgA i)]
        exact Finset.sum_congr rfl fun i _ => (hgy i).symm
      rw [hgy_eq]
      refine Finset.mem_image_of_mem ψ ?_
      rw [Corollaries.SumProduct.sums, Finset.mem_image]
      exact ⟨g, Fintype.mem_piFinset.mpr hgA, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hprods_le : #(Corollaries.SumProduct.prods h A_F) ≤ #(Corollaries.SumProduct.prods h A) := by
    have hsub : Corollaries.SumProduct.prods h A_F ⊆ (Corollaries.SumProduct.prods h A).image ψ := by
      intro z hz
      rw [Corollaries.SumProduct.prods, Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [Fintype.mem_piFinset] at hy
      have hx : ∀ i : Fin h, ∃ x ∈ A, ψ x = y i := fun i => Finset.mem_image.mp (hy i)
      choose g hgA hgy using hx
      have hgy_eq : (∏ i, y i) = ψ (∏ i, g i) := by
        rw [hψ_prod g fun i => hAR (g i) (hgA i)]
        exact Finset.prod_congr rfl fun i _ => (hgy i).symm
      rw [hgy_eq]
      refine Finset.mem_image_of_mem ψ ?_
      rw [Corollaries.SumProduct.prods, Finset.mem_image]
      exact ⟨g, Fintype.mem_piFinset.mpr hgA, rfl⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hmain := hES h d n hh F hF_rank A_F (hA.image ψ)
  rw [hcardA] at hmain
  refine hmain.trans ?_
  gcongr

private lemma adjoin_top_finrank_eq_one {K : Type*} [Field K] [CharZero K]
    {ι : Type*} (t : ι → K) (htop : IntermediateField.adjoin ℚ (Set.range t) = ⊤) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K ≤ 1 := by
  let E := IntermediateField.adjoin ℚ (Set.range t)
  have heq : E = ⊤ := htop
  let e : E ≃ₗ[E] K :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨x, heq ▸ trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin : FiniteDimensional E K := Module.Finite.equiv e
  have hrank : Module.finrank E K = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  exact ⟨hfin, hrank.le⟩

/-- **Erdős–Szemerédi for Rational Function Fields `ℚ(X₁, …, Xᵣ)` (`d = 1`):**
Specializes both `ThreeSets` and `ManyTerms` to `FractionRing (MvPolynomial (Fin r) ℚ)`
with degree bound `d = 1`. -/
theorem erdosSzemeredi_rationalFunctionField (hES : Statement) (r : ℕ) :
    let K := FractionRing (MvPolynomial (Fin r) ℚ)
    (∀ (n : ℕ) (A B C : Finset K) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → tower 9 (10 ^ 9 * (n + 1) ^ 2 + 1) ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)) ∧
    (∀ (h n : ℕ), 2 ≤ h → ∀ (A : Finset K), A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
        (tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℝ) *
          max (#(Corollaries.SumProduct.sums h A) : ℝ)
            (#(Corollaries.SumProduct.prods h A) : ℝ)) := by
  intro K
  let t : Fin r → K := fun i => algebraMap (MvPolynomial (Fin r) ℚ) K (MvPolynomial.X i)
  have ht : AlgebraicIndependent ℚ t := by
    rw [algebraicIndependent_iff_injective_aeval]
    have haeval : (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] K) =
        IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin r) ℚ) K := by
      ext i
      simp [t]
    rw [haeval]
    exact IsFractionRing.injective (MvPolynomial (Fin r) ℚ) K
  have htop : IntermediateField.adjoin ℚ (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨num, den, hden, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r) ℚ) x
    have hmem : ∀ p : MvPolynomial (Fin r) ℚ,
        algebraMap (MvPolynomial (Fin r) ℚ) K p ∈ IntermediateField.adjoin ℚ (Set.range t) := by
      intro p
      have hp : algebraMap (MvPolynomial (Fin r) ℚ) K p = MvPolynomial.aeval t p := by
        have haeval : (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] K) =
            IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin r) ℚ) K := by
          ext i; simp [t]
        exact congrArg (fun f : MvPolynomial (Fin r) ℚ →ₐ[ℚ] K => f p) haeval.symm
      rw [hp]
      have hle : Algebra.adjoin ℚ (Set.range t) ≤
          (IntermediateField.adjoin ℚ (Set.range t)).toSubalgebra :=
        Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin ℚ (Set.range t) hy
      exact hle (aeval_mem_algebra_adjoin t p)
    exact div_mem (hmem num) (hmem den)
  obtain ⟨hfin, hd⟩ := adjoin_top_finrank_eq_one t htop
  refine ⟨fun n A B C N hA hB hC hA0 hC0 hAN hBN hCN hN => ?_,
    fun h n hh A hA =>
      erdosSzemeredi_manyTerms_fgCharZero hES.2 hh t ht hd A hA⟩
  convert erdosSzemeredi_threeSets_fgCharZero hES.1 t ht hd A B C N
    hA hB hC hA0 hC0 hAN hBN hCN hN

end FinitelyGeneratedCharZero

/-! ## Part 3: Cross-Pollination with `openai/math` (`Schanuel` & `HoffmanBasis`) -/

section TranscendentalFields

open Finset Module FormalConjecturesProofs Alpoge.ErdosSzemeredi
open scoped Pointwise Classical

private theorem erdosSzemeredi_of_algebraicIndependent_adjoin
    (hES : Statement) {r : ℕ} (S : Set ℂ) (u : Fin r → ℂ)
    (hS : S = Set.range u) (hu : AlgebraicIndependent ℚ u) :
    let K := IntermediateField.adjoin ℚ S
    (∀ (n : ℕ) (A B C : Finset K) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → tower 9 (10 ^ 9 * (n + 1) ^ 2 + 1) ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)) ∧
    (∀ (h n : ℕ), 2 ≤ h → ∀ (A : Finset K), A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
        (tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℝ) *
          max (#(Corollaries.SumProduct.sums h A) : ℝ)
            (#(Corollaries.SumProduct.prods h A) : ℝ)) := by
  subst hS
  intro K
  let t : Fin r → K := fun i => ⟨u i, IntermediateField.subset_adjoin ℚ (Set.range u) ⟨i, rfl⟩⟩
  have ht : AlgebraicIndependent ℚ t := by
    have hcomp : K.val ∘ t = u := rfl
    rw [← hcomp] at hu
    exact AlgebraicIndependent.of_comp K.val hu
  have htop : IntermediateField.adjoin ℚ (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨num, den, _, hx⟩ := mem_adjoin_eq_aeval_div x.2
    have hval : x = MvPolynomial.aeval t num / MvPolynomial.aeval t den := by
      apply Subtype.ext
      change (x : ℂ) = K.val (MvPolynomial.aeval t num / MvPolynomial.aeval t den)
      rw [map_div₀]
      have hcomp : (K.val.comp (MvPolynomial.aeval t) : MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℂ) =
          MvPolynomial.aeval u := by
        ext i
        simp [t]
      have hnum : K.val (MvPolynomial.aeval t num) = MvPolynomial.aeval u num :=
        congrArg (fun f : MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℂ => f num) hcomp
      have hden : K.val (MvPolynomial.aeval t den) = MvPolynomial.aeval u den :=
        congrArg (fun f : MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℂ => f den) hcomp
      rw [hnum, hden]
      exact hx
    rw [hval]
    have hle : Algebra.adjoin ℚ (Set.range t) ≤
        (IntermediateField.adjoin ℚ (Set.range t)).toSubalgebra :=
      Algebra.adjoin_le fun y hy => IntermediateField.subset_adjoin ℚ (Set.range t) hy
    exact div_mem (hle (aeval_mem_algebra_adjoin t num)) (hle (aeval_mem_algebra_adjoin t den))
  obtain ⟨hfin, hd⟩ := adjoin_top_finrank_eq_one t htop
  refine ⟨fun n A B C N hA hB hC hA0 hC0 hAN hBN hCN hN => ?_,
    fun h n hh A hA =>
      erdosSzemeredi_manyTerms_fgCharZero hES.2 hh t ht hd A hA⟩
  convert erdosSzemeredi_threeSets_fgCharZero hES.1 t ht hd A B C N
    hA hB hC hA0 hC0 hAN hBN hCN hN

/-- **Erdős–Szemerédi on Exponential Fields `ℚ(e^{β₁}, …, e^{βₘ})` (`d = 1`):**
Assuming `Alpoge.ErdosSzemeredi.Statement` and `SchanuelConjecture`, for any `ℚ`-linearly
independent algebraic `β : Fin m → ℂ`, both `ThreeSets` and `ManyTerms` hold with `d = 1`
over `K = IntermediateField.adjoin ℚ (Set.range (Complex.exp ∘ β))`. -/
theorem erdosSzemeredi_exp_field
    (hES : Statement) (hS : SchanuelConjecture)
    {m : ℕ} (β : Fin m → ℂ) (hβ_lin : LinearIndependent ℚ β)
    (hβ_alg : ∀ i, IsAlgebraic ℚ (β i)) :
    let K := IntermediateField.adjoin ℚ (Set.range (Complex.exp ∘ β))
    (∀ (n : ℕ) (A B C : Finset K) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → tower 9 (10 ^ 9 * (n + 1) ^ 2 + 1) ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)) ∧
    (∀ (h n : ℕ), 2 ≤ h → ∀ (A : Finset K), A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
        (tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℝ) *
          max (#(Corollaries.SumProduct.sums h A) : ℝ)
            (#(Corollaries.SumProduct.prods h A) : ℝ)) := by
  have hu : AlgebraicIndependent ℚ (Complex.exp ∘ β) := by
    refine algebraicIndependent_of_schanuel hS β hβ_lin (Complex.exp ∘ β) ?_
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hβ_alg i).tower_top _
    · exact isAlgebraic_of_mem (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  exact erdosSzemeredi_of_algebraicIndependent_adjoin hES _ (Complex.exp ∘ β) rfl hu

/-- **Erdős–Szemerédi on `ℚ(π, ζ(3), ζ(5), …, ζ(2m+1))` (`d = 1`):**
Assuming `Alpoge.ErdosSzemeredi.Statement` and `AlgebraicIndependentPiOddZeta`,
for any `m : ℕ`, both `ThreeSets` and `ManyTerms` hold with `d = 1` over
`K = IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} ∪ Set.range (fun i : Fin m => riemannZeta (2 * (i : ℂ) + 3)))`. -/
theorem erdosSzemeredi_pi_oddZeta_field
    (hES : Statement) (hOAI : AlgebraicIndependentPiOddZeta) (m : ℕ) :
    let K := IntermediateField.adjoin ℚ
      ({(Real.pi : ℂ)} ∪ Set.range (fun i : Fin m => riemannZeta (2 * (i : ℂ) + 3)))
    (∀ (n : ℕ) (A B C : Finset K) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → tower 9 (10 ^ 9 * (n + 1) ^ 2 + 1) ≤ N →
      (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)) ∧
    (∀ (h n : ℕ), 2 ≤ h → ∀ (A : Finset K), A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
        (tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + 1 + 1) : ℝ) *
          max (#(Corollaries.SumProduct.sums h A) : ℝ)
            (#(Corollaries.SumProduct.prods h A) : ℝ)) := by
  let f : Option ℕ → ℂ := fun
    | none => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3)
  have hf : AlgebraicIndependent ℚ f :=
    hOAI.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  let ι : Fin (m + 1) → Option ℕ := Fin.cases none (fun i : Fin m => some (i : ℕ))
  have hι : Function.Injective ι := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
    · intro _; rfl
    · intro h; simp [ι] at h
    · intro h; simp [ι] at h
    · intro h
      simp only [ι, Fin.cases_succ, Option.some.injEq] at h
      exact congrArg Fin.succ (Fin.ext h)
  have hu : AlgebraicIndependent ℚ (f ∘ ι) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : (MvPolynomial.aeval (f ∘ ι) : MvPolynomial (Fin (m + 1)) ℚ →ₐ[ℚ] ℂ) =
        (MvPolynomial.aeval f).comp (MvPolynomial.rename ι) := by
      ext i; simp
    rw [hcomp]
    exact (algebraicIndependent_iff_injective_aeval.mp hf).comp (MvPolynomial.rename_injective ι hι)
  have hrange : ({(Real.pi : ℂ)} ∪ Set.range (fun i : Fin m => riemannZeta (2 * (i : ℂ) + 3))) =
      Set.range (f ∘ ι) := by
    ext z
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, by simp [ι, f]⟩
    · rintro ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · left; rfl
      · right; refine ⟨i, ?_⟩; simp [ι, f]
  exact erdosSzemeredi_of_algebraicIndependent_adjoin hES _ (f ∘ ι) hrange hu

end TranscendentalFields

end TensorConsequences.ErdosSzemerediCharZero
