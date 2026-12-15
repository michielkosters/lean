module

public import Mathlib

/-!
# Uniform Finiteness of Fermat & Hyperelliptic Curves over Infinite-Transcendence-Degree MZV, Prime-Log & Exponential Fields

Conditional on `Alpoge.UniformBombieriLangCount` (from `project-04__UniformBombieriLang.lean`)
and the `openai/math` transcendence conjectures (`AlgebraicIndependentPiOddZeta`,
`AlgebraicIndependentPiPrimeLogs`, `SchanuelConjecture`), we prove:

1. **Unconditional `GeneralType` & `CutOutInWeight` for Fermat Curves (`fermatCurve_generalType`,
   `fermatCurve_cutOutInWeight`):**
   For every `n ≥ 4`, the affine Fermat curve `x^n + y^n = 1` over `ℂ` satisfies both
   `CutOutInWeight n` and the `GeneralType` specialization condition of `UniformBombieriLang.Count`,
   proven elementarily on every `ValuationSubring` using the canonical differential `y^{-(n-1)} dx`.
2. **Unconditional `GeneralType` & `CutOutInWeight` for Hyperelliptic Curves
   (`hyperellipticCurve_generalType`, `hyperellipticCurve_cutOutInWeight`):**
   For every squarefree polynomial `f ∈ ℂ[X]` of degree `≥ 5` (including curves with
   transcendental coefficients such as `y^2 = x^5 + π x + ζ(3)`), the affine hyperelliptic curve
   `y^2 = f(x)` over `ℂ` satisfies `CutOutInWeight f.natDegree` and `GeneralType`, proven
   elementarily on every `ValuationSubring` using `y^{-1} dx`.
3. **Uniform Finiteness over Infinite-Transcendence-Degree Odd-Zeta / MZV Fields
   (`fermat_uniform_bound_oddZeta_field`, `hyperelliptic_uniform_bound_oddZeta_field`):**
   Assuming `Alpoge.UniformBombieriLangCount` and `OAI.AlgebraicIndependentPiOddZeta`, over every
   extension `K` of `ℚ(π, ζ(3), ζ(5), …)` of degree `≤ d`, the `K`-rational points are finite
   and uniformly bounded in number by `ack 23 (σ + 1)`.
4. **Uniform Finiteness over Infinite-Transcendence-Degree Prime-Log Fields
   (`fermat_uniform_bound_primeLog_field`, `hyperelliptic_uniform_bound_primeLog_field`):**
   Same uniform finiteness over every degree-`≤ d` extension of `ℚ(π, log 2, log 3, log 5, …)`
   assuming `Alpoge.UniformBombieriLangCount` and `OAI.AlgebraicIndependentPiPrimeLogs`.
5. **Uniform Finiteness over Exponential Fields `ℚ({e^β : β ∈ B})`
   (`fermat_uniform_bound_exp_field`, `hyperelliptic_uniform_bound_exp_field`):**
   Same uniform finiteness over every degree-`≤ d` extension of `ℚ({e^β : β ∈ B})` (for any
   `ℚ`-linearly independent set `B ⊆ ℂ` of algebraic numbers) assuming
   `Alpoge.UniformBombieriLangCount` and `OAI.SchanuelConjecture`.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.TranscendentalFieldCurves

/-! ## 1. Verbatim `Alpoge.UniformBombieriLang` Interface -/

namespace Alpoge

namespace UniformBombieriLang

namespace DynamicalSetting

open MvPolynomial Filter Topology

section basics

variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop :=
  ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}

def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0

end basics

end DynamicalSetting

namespace BirationalTypes

open MvPolynomial DynamicalSetting

section forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K),
    IsTranscendenceBasis k z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧
      0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)

end forms

end BirationalTypes

namespace UniformBounds.GeneralPosition

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes

section

variable {k : Type} [Field k] {N : ℕ}

def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧
    X = {x | ∀ A ∈ T, eval x A = 0}

def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L)
    (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧
    (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧
    W ≠ ⊥ ∧ GeneralType k W

def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) :=
  {x ∈ X | ∀ i, x i ∈ K}

end

end UniformBounds.GeneralPosition

namespace UniformPoints.PointBounds

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes UniformBounds.GeneralPosition Set

def Uniformly (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ →
    ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ →
    ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X

def Uniform : Prop := Uniformly fun B K X =>
  (∃ e, Dominates e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
    ∀ x ∈ points K X, eval x P = 0

def Lang : Prop := Uniformly fun B K X =>
  ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧
    ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

def Count : Prop := Uniformly fun {k _ N} B K X =>
  (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
    (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (range ξ))) →
  (points K X).encard ≤ B

end UniformPoints.PointBounds

def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧ UniformPoints.PointBounds.Lang ∧
    UniformPoints.PointBounds.Count

end UniformBombieriLang

abbrev UniformBombieriLangCount : Prop :=
  UniformBombieriLang.UniformPoints.PointBounds.Count

end Alpoge

/-! ## 2. Verbatim `openai/math` Transcendence Interfaces -/

namespace OAI

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.schanuel`. -/
def SchanuelConjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`. -/
def AlgebraicIndependentPiOddZeta : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3))

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs`. -/
def AlgebraicIndependentPiPrimeLogs : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Option Nat.Primes =>
    Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))

end OAI

/-! ## 3. Curve Definitions & `CutOutInWeight` -/

section CurveDefinitions

open MvPolynomial Alpoge.UniformBombieriLang.UniformBounds.GeneralPosition

/-- The affine Fermat curve `x^n + y^n = 1` over `ℂ`. -/
def fermatCurve (n : ℕ) : Set (Fin 2 → ℂ) :=
  {p | p 0 ^ n + p 1 ^ n = 1}

/-- The affine hyperelliptic curve `y^2 = f(x)` over `ℂ`. -/
def hyperellipticCurve (f : Polynomial ℂ) : Set (Fin 2 → ℂ) :=
  {p | p 1 ^ 2 = f.eval (p 0)}

/-- The Fermat polynomial `X₀^n + X₁^n - 1` in `ℂ[X₀, X₁]`. -/
private def fermatPoly (n : ℕ) : MvPolynomial (Fin 2) ℂ :=
  X 0 ^ n + X 1 ^ n - 1

/-- The hyperelliptic polynomial `X₁^2 - f(X₀)` in `ℂ[X₀, X₁]`. -/
private def hyperellipticPoly (f : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  X 1 ^ 2 - Polynomial.aeval (X 0) f

private lemma eval_fermatPoly (n : ℕ) (p : Fin 2 → ℂ) :
    eval p (fermatPoly n) = p 0 ^ n + p 1 ^ n - 1 := by
  simp [fermatPoly]

private lemma eval_hyperellipticPoly (f : Polynomial ℂ) (p : Fin 2 → ℂ) :
    eval p (hyperellipticPoly f) = p 1 ^ 2 - f.eval (p 0) := by
  rw [hyperellipticPoly, map_sub, map_pow, eval_X, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  simp

private lemma totalDegree_aeval_X_le (f : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ f.natDegree) →
      (∑ i ∈ s, C (f.coeff i) * (X 0 : MvPolynomial (Fin 2) ℂ) ^ i).totalDegree ≤ f.natDegree := by
    classical
    intro s hs
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine (totalDegree_add _ _).trans (max_le ?_ (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)))
      have hi_le : i ≤ f.natDegree := hs i (Finset.mem_insert_self i s)
      have h1 : (C (f.coeff i) * (X 0 : MvPolynomial (Fin 2) ℂ) ^ i).totalDegree ≤
          (C (f.coeff i)).totalDegree + ((X 0 : MvPolynomial (Fin 2) ℂ) ^ i).totalDegree :=
        totalDegree_mul _ _
      have h2 : (C (f.coeff i) : MvPolynomial (Fin 2) ℂ).totalDegree = 0 := totalDegree_C _
      have h3 : ((X 0 : MvPolynomial (Fin 2) ℂ) ^ i).totalDegree ≤ i :=
        (totalDegree_pow _ _).trans (by simp [totalDegree_X])
      omega
  exact hsum f.support fun i hi => Polynomial.le_natDegree_of_mem_supp i hi

/-- Unconditional `CutOutInWeight` for the affine Fermat curve `x^n + y^n = 1`. -/
theorem fermatCurve_cutOutInWeight {n σ : ℕ} (hn : n ≤ σ) :
    CutOutInWeight σ (fermatCurve n) := by
  refine ⟨{fermatPoly n}, ?_, ?_⟩
  · intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    have h0 : ((X 0 : MvPolynomial (Fin 2) ℂ) ^ n).totalDegree ≤ n :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    have h1 : ((X 1 : MvPolynomial (Fin 2) ℂ) ^ n).totalDegree ≤ n :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    have hadd : ((X 0 : MvPolynomial (Fin 2) ℂ) ^ n + X 1 ^ n).totalDegree ≤ n :=
      (totalDegree_add _ _).trans (max_le h0 h1)
    have hsub : (fermatPoly n).totalDegree ≤
        ((X 0 : MvPolynomial (Fin 2) ℂ) ^ n + X 1 ^ n).totalDegree ⊔
          (1 : MvPolynomial (Fin 2) ℂ).totalDegree :=
      totalDegree_sub _ _
    have hone : (1 : MvPolynomial (Fin 2) ℂ).totalDegree = 0 := totalDegree_one
    omega
  · ext p
    simp only [fermatCurve, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, eval_fermatPoly,
      sub_eq_zero]

/-- Unconditional `CutOutInWeight` for the affine hyperelliptic curve `y^2 = f(x)`. -/
theorem hyperellipticCurve_cutOutInWeight {f : Polynomial ℂ} {σ : ℕ}
    (hf2 : 2 ≤ σ) (hfd : f.natDegree ≤ σ) :
    CutOutInWeight σ (hyperellipticCurve f) := by
  refine ⟨{hyperellipticPoly f}, ?_, ?_⟩
  · intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    have h1 : ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 2).totalDegree ≤ 2 :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    have h2 : (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree :=
      totalDegree_aeval_X_le f
    have hsub : (hyperellipticPoly f).totalDegree ≤
        ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 2).totalDegree ⊔
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree :=
      totalDegree_sub _ _
    omega
  · ext p
    simp only [hyperellipticCurve, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
      eval_hyperellipticPoly, sub_eq_zero]

end CurveDefinitions

/-! ## 4. General Birational Function-Field, Valuation & Derivation Machinery -/

section BirationalHelpers

open Alpoge.UniformBombieriLang.BirationalTypes

private lemma adjoin_pair_fg {L : Type*} [Field L] [Algebra ℂ L] (ξ : Fin 2 → L) :
    (⊤ : IntermediateField ℂ (IntermediateField.adjoin ℂ (Set.range ξ))).FG := by
  classical
  let K := IntermediateField.adjoin ℂ (Set.range ξ)
  let x : Fin 2 → K := fun i => ⟨ξ i, IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩
  refine ⟨Finset.univ.image x, ?_⟩
  rw [eq_top_iff]
  intro z _
  have hzL : (z : L) ∈ IntermediateField.adjoin ℂ (Set.range ξ) := z.2
  let M : IntermediateField ℂ K := IntermediateField.adjoin ℂ (Set.range x)
  have hle : K ≤ M.map K.val := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨w, hwM, hwz⟩ := hle hzL
  have hweq : w = z := Subtype.ext hwz
  rw [← hweq]
  simpa [M, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hwM

private lemma generalType_of_isAlgebraic {K : Type} [Field K] [Algebra ℂ K]
    (hfg : (⊤ : IntermediateField ℂ K).FG) (halg : Algebra.IsAlgebraic ℂ K) :
    GeneralType ℂ K := by
  refine ⟨hfg, 0, Fin.elim0, Fin.elim0, 1, 1, ?_, Subsingleton.elim _ _, one_pos, one_ne_zero,
    ?_, fun i => Fin.elim0 i⟩
  · constructor
    · rw [algebraicIndependent_iff_injective_aeval]
      refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
      let e := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
      have hcomp : (MvPolynomial.aeval (Fin.elim0 : Fin 0 → K) : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] K) =
          (Algebra.ofId ℂ K).comp e.toAlgHom := by
        ext i
        exact Fin.elim0 i
      rw [hcomp, AlgHom.comp_apply] at hp
      have he0 : e p = 0 := (algebraMap ℂ K).injective (by simpa using hp)
      exact e.injective (by simpa using he0)
    · intro s hs _
      ext a
      simp only [Set.mem_range, IsEmpty.exists_iff, false_iff]
      intro ha
      have ha_ind : AlgebraicIndependent ℂ (fun _ : PUnit => a) :=
        hs.comp (fun _ => ⟨a, ha⟩) (fun _ _ _ => rfl)
      have htr : Transcendental ℂ a := ha_ind.transcendental ()
      exact htr (halg.isAlgebraic a)
  · intro O _ _
    refine ⟨1, Fin.elim0, ?_⟩
    simp

private lemma isAlgebraic_of_isIntegral_root {K : Type} [Field K] [Algebra ℂ K]
    {x₀ y₀ : K} (hx_alg : IsAlgebraic ℂ x₀)
    {P : Polynomial K} (hP_monic : P.Monic) (hP_eval : P.eval y₀ = 0)
    (hP_coeffs : ∀ i, P.coeff i ∈ IntermediateField.adjoin ℂ {x₀}) :
    IsAlgebraic ℂ y₀ := by
  let E : IntermediateField ℂ K := IntermediateField.adjoin ℂ {x₀}
  let P_E : Polynomial E :=
    ∑ i ∈ P.support, Polynomial.C ⟨P.coeff i, hP_coeffs i⟩ * Polynomial.X ^ i
  have hP_E_map : P_E.map (algebraMap E K) = P := by
    rw [Polynomial.map_sum]
    conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [IntermediateField.algebraMap_apply]
  have hP_E_ne : P_E ≠ 0 := by
    intro h0
    have hmap0 : P = 0 := by rw [← hP_E_map, h0, Polynomial.map_zero]
    exact hP_monic.ne_zero hmap0
  have hy_E : IsAlgebraic E y₀ := by
    refine ⟨P_E, hP_E_ne, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hP_E_map, hP_eval]
  have halg_E : Algebra.IsAlgebraic ℂ E :=
    IntermediateField.isAlgebraic_adjoin fun z hz => by
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hx_alg.isIntegral
  have : Algebra.IsIntegral ℂ E := Algebra.IsAlgebraic.isIntegral
  exact (isIntegral_trans y₀ hy_E.isIntegral).isAlgebraic

private lemma adjoin_pair_isAlgebraic_over_ℂ {L : Type*} [Field L] [Algebra ℂ L]
    (ξ : Fin 2 → L)
    (hx_alg : IsAlgebraic ℂ (⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩ :
      IntermediateField.adjoin ℂ (Set.range ξ)))
    (hy_alg : IsAlgebraic ℂ (⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩ :
      IntermediateField.adjoin ℂ (Set.range ξ))) :
    Algebra.IsAlgebraic ℂ (IntermediateField.adjoin ℂ (Set.range ξ)) := by
  let K := IntermediateField.adjoin ℂ (Set.range ξ)
  let x₀ : K := ⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
  let y₀ : K := ⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
  have hK_eq : (⊤ : IntermediateField ℂ K) = IntermediateField.adjoin ℂ {x₀, y₀} := by
    symm
    rw [eq_top_iff]
    intro z _
    have hle : K ≤ (IntermediateField.adjoin ℂ ({x₀, y₀} : Set K)).map K.val := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨x₀, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _), rfl⟩
      · exact ⟨y₀, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ rfl), rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle z.2
    exact (Subtype.ext hwz) ▸ hw
  have halg_adjoin : Algebra.IsAlgebraic ℂ (IntermediateField.adjoin ℂ ({x₀, y₀} : Set K)) := by
    refine IntermediateField.isAlgebraic_adjoin ?_
    rintro u (rfl | rfl)
    · exact hx_alg.isIntegral
    · exact hy_alg.isIntegral
  refine ⟨fun z => ?_⟩
  have hz_mem : z ∈ IntermediateField.adjoin ℂ ({x₀, y₀} : Set K) := hK_eq ▸ trivial
  exact (halg_adjoin.isAlgebraic ⟨z, hz_mem⟩).algHom (IntermediateField.adjoin ℂ ({x₀, y₀} : Set K)).val

private lemma adjoin_pair_isAlgebraic_over_fst {L : Type*} [Field L] [Algebra ℂ L]
    (ξ : Fin 2 → L)
    (hy_alg : IsAlgebraic
      (IntermediateField.adjoin ℂ
        {(⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩ :
          IntermediateField.adjoin ℂ (Set.range ξ))})
      (⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩ :
        IntermediateField.adjoin ℂ (Set.range ξ))) :
    let K := IntermediateField.adjoin ℂ (Set.range ξ)
    let x₀ : K := ⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
    Algebra.IsAlgebraic (IntermediateField.adjoin ℂ {x₀}) K := by
  intro K x₀
  let E : IntermediateField ℂ K := IntermediateField.adjoin ℂ {x₀}
  let y₀ : K := ⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
  have hmem_E : ∀ z : K, z ∈ IntermediateField.adjoin E {y₀} := by
    intro z
    have hK_eq : K = (IntermediateField.adjoin ℂ {x₀, y₀} : IntermediateField ℂ K).map K.val := by
      apply le_antisymm
      · refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨x₀, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _), rfl⟩
        · exact ⟨y₀, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ rfl), rfl⟩
      · rintro _ ⟨w, _, rfl⟩
        exact w.2
    have hz_mem : (z : L) ∈ (IntermediateField.adjoin ℂ {x₀, y₀} : IntermediateField ℂ K).map K.val :=
      hK_eq ▸ z.2
    obtain ⟨w, hw, hwz⟩ := hz_mem
    have hweq : w = z := Subtype.ext hwz
    rw [← hweq]
    have hle : IntermediateField.adjoin ℂ ({x₀, y₀} : Set K) ≤
        (IntermediateField.adjoin E {y₀}).restrictScalars ℂ := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro u (rfl | rfl)
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin E {y₀})
          ⟨x₀, IntermediateField.subset_adjoin ℂ _ rfl⟩
      · exact IntermediateField.subset_adjoin E {y₀} rfl
    exact hle hw
  have halg_adjoin : Algebra.IsAlgebraic E (IntermediateField.adjoin E {y₀}) := by
    refine IntermediateField.isAlgebraic_adjoin fun u hu => ?_
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact hy_alg.isIntegral
  refine ⟨fun z => ?_⟩
  exact (halg_adjoin.isAlgebraic ⟨z, hmem_E z⟩).algHom (IntermediateField.adjoin E {y₀}).val

private lemma adjoin_pair_gen_over_fst {L : Type*} [Field L] [Algebra ℂ L]
    (ξ : Fin 2 → L)
    (hy_alg : IsAlgebraic
      (IntermediateField.adjoin ℂ
        {(⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩ :
          IntermediateField.adjoin ℂ (Set.range ξ))})
      (⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩ :
        IntermediateField.adjoin ℂ (Set.range ξ))) :
    let K := IntermediateField.adjoin ℂ (Set.range ξ)
    let x₀ : K := ⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
    let y₀ : K := ⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
    ∀ z : K, ∃ p : Polynomial (IntermediateField.adjoin ℂ {x₀}), Polynomial.aeval y₀ p = z := by
  intro K x₀ y₀ z
  have htop : IntermediateField.adjoin (IntermediateField.adjoin ℂ {x₀}) {y₀} =
      (⊤ : IntermediateField (IntermediateField.adjoin ℂ {x₀}) K) := by
    rw [eq_top_iff]
    intro w _
    have hle : K ≤ ((IntermediateField.adjoin (IntermediateField.adjoin ℂ {x₀})
        ({y₀} : Set K)).restrictScalars ℂ).map K.val := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · refine ⟨x₀, IntermediateField.algebraMap_mem _
          (⟨x₀, IntermediateField.subset_adjoin ℂ {x₀} rfl⟩ : IntermediateField.adjoin ℂ {x₀}), rfl⟩
      · exact ⟨y₀, IntermediateField.subset_adjoin _ {y₀} rfl, rfl⟩
    obtain ⟨u, hu, huw⟩ := hle w.2
    exact (Subtype.ext huw) ▸ hu
  have hadj : Algebra.adjoin (IntermediateField.adjoin ℂ {x₀}) {y₀} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hy_alg htop
  have hz_mem : z ∈ Algebra.adjoin (IntermediateField.adjoin ℂ {x₀}) {y₀} := by
    rw [hadj]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hz_mem
  exact hz_mem

private lemma isTranscendenceBasis_fst {K : Type} [Field K] [Algebra ℂ K] (x₀ : K)
    (hx_tr : Transcendental ℂ x₀)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ {x₀}) K) :
    IsTranscendenceBasis ℂ ![x₀] := by
  constructor
  · rw [algebraicIndependent_iff_injective_aeval]
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    let f : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval (fun _ => Polynomial.X)
    let g : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
      Polynomial.aeval (MvPolynomial.X 0)
    have hgf : g.comp f = AlgHom.id ℂ _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      simp [f, g]
    have hcomp : (Polynomial.aeval x₀).comp f = MvPolynomial.aeval ![x₀] := by
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      simp [f]
    have hfp0 : Polynomial.aeval x₀ (f p) = 0 := by
      rw [← AlgHom.comp_apply, hcomp, hp]
    have hf0 : f p = 0 := by
      by_contra hne
      exact hx_tr ⟨f p, hne, hfp0⟩
    have := congrArg g hf0
    rwa [← AlgHom.comp_apply, hgf, AlgHom.id_apply, map_zero] at this
  · intro s hs hsub
    have hx_mem : x₀ ∈ s := hsub ⟨0, rfl⟩
    apply Set.Subset.antisymm
    · exact hsub
    · intro a ha
      by_contra ha_ne
      have ha_not : a ∉ ({x₀} : Set K) := by simpa using ha_ne
      have hsub_ins : insert a ({x₀} : Set K) ⊆ s := by
        rintro u (rfl | hu)
        · exact ha
        · rw [Set.mem_singleton_iff] at hu
          rwa [hu]
      have hind_ins : AlgebraicIndepOn ℂ id (insert a ({x₀} : Set K)) := hs.mono hsub_ins
      rw [AlgebraicIndepOn.insert_iff ha_not, Set.image_id] at hind_ins
      have htr : Transcendental (IntermediateField.adjoin ℂ ({x₀} : Set K)) a := by
        rw [IntermediateField.transcendental_adjoin_iff]
        exact hind_ins.2
      exact htr (halg.isAlgebraic a)

private lemma exists_derivation_on_adjoin_transcendental {K : Type} [Field K] [Algebra ℂ K]
    (x₀ : K) (hx_tr : Transcendental ℂ x₀) :
    let E := IntermediateField.adjoin ℂ {x₀}
    ∃ D_E : Derivation ℂ E E, D_E ⟨x₀, IntermediateField.subset_adjoin ℂ {x₀} rfl⟩ = 1 := by
  intro E
  let xE : E := ⟨x₀, IntermediateField.subset_adjoin ℂ {x₀} rfl⟩
  have hxE_tr : Transcendental ℂ xE := by
    intro halg
    exact hx_tr (halg.algHom E.val)
  have heval_inj : Function.Injective (Polynomial.aeval xE : Polynomial ℂ →ₐ[ℂ] E) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    by_contra hp0
    exact hxE_tr ⟨p, hp0, hp⟩
  have heval_ne_zero : ∀ q : Polynomial ℂ, q ≠ 0 → Polynomial.aeval xE q ≠ 0 := by
    intro q hq h0
    exact hq (heval_inj (by simpa using h0))
  have hrep : ∀ u : E, ∃ p q : Polynomial ℂ, q ≠ 0 ∧ u = Polynomial.aeval xE p / Polynomial.aeval xE q := by
    intro u
    have hu : (u : K) ∈ IntermediateField.adjoin ℂ {x₀} := u.2
    rw [IntermediateField.mem_adjoin_iff_div] at hu
    obtain ⟨a, ha, b, hb, hab⟩ := hu
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at ha hb
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    by_cases hq0 : q = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      have hb0 : b = 0 := by rw [← hq, hq0, map_zero]
      apply Subtype.ext
      simp [hab, hb0]
    · refine ⟨p, q, hq0, Subtype.ext ?_⟩
      have hcomp : E.val.comp (Polynomial.aeval xE) = Polynomial.aeval x₀ := by
        ext; simp [xE]
      have hpE : E.val (Polynomial.aeval xE p) = a := by
        rw [← AlgHom.comp_apply, hcomp, hp]
      have hqE : E.val (Polynomial.aeval xE q) = b := by
        rw [← AlgHom.comp_apply, hcomp, hq]
      change (u : K) = E.val (Polynomial.aeval xE p) / E.val (Polynomial.aeval xE q)
      rw [hpE, hqE, hab]
  choose num den hden_ne hnum_eq using hrep
  let dQuot : Polynomial ℂ → Polynomial ℂ → E := fun p q =>
    (Polynomial.aeval xE p.derivative * Polynomial.aeval xE q -
      Polynomial.aeval xE p * Polynomial.aeval xE q.derivative) / (Polynomial.aeval xE q) ^ 2
  have hdQuot_eq : ∀ {p₁ q₁ p₂ q₂ : Polynomial ℂ}, q₁ ≠ 0 → q₂ ≠ 0 →
      Polynomial.aeval xE p₁ / Polynomial.aeval xE q₁ =
        Polynomial.aeval xE p₂ / Polynomial.aeval xE q₂ →
      dQuot p₁ q₁ = dQuot p₂ q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have hq₁E : Polynomial.aeval xE q₁ ≠ 0 := heval_ne_zero q₁ hq₁
    have hq₂E : Polynomial.aeval xE q₂ ≠ 0 := heval_ne_zero q₂ hq₂
    have hmulE : Polynomial.aeval xE (p₁ * q₂) = Polynomial.aeval xE (p₂ * q₁) := by
      rw [map_mul, map_mul]
      field_simp [hq₁E, hq₂E] at heq
      linear_combination heq
    have hmul : p₁ * q₂ = p₂ * q₁ := heval_inj hmulE
    have hderiv := congrArg Polynomial.derivative hmul
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hderiv
    have hderivE := congrArg (Polynomial.aeval xE) hderiv
    simp only [map_add, map_mul] at hderivE
    dsimp only [dQuot]
    field_simp [hq₁E, hq₂E]
    have hmulE' : Polynomial.aeval xE p₁ * Polynomial.aeval xE q₂ =
        Polynomial.aeval xE p₂ * Polynomial.aeval xE q₁ := by
      simpa [map_mul] using hmulE
    linear_combination (Polynomial.aeval xE q₁ * Polynomial.aeval xE q₂) * hderivE -
      (Polynomial.aeval xE q₁.derivative * Polynomial.aeval xE q₂ +
        Polynomial.aeval xE q₁ * Polynomial.aeval xE q₂.derivative) * hmulE'
  have hdQuot_add : ∀ {p₁ q₁ p₂ q₂ : Polynomial ℂ}, q₁ ≠ 0 → q₂ ≠ 0 →
      dQuot (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) = dQuot p₁ q₁ + dQuot p₂ q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂
    have hq₁E : Polynomial.aeval xE q₁ ≠ 0 := heval_ne_zero q₁ hq₁
    have hq₂E : Polynomial.aeval xE q₂ ≠ 0 := heval_ne_zero q₂ hq₂
    dsimp only [dQuot]
    simp only [Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hq₁E, hq₂E]
    ring
  have hdQuot_smul : ∀ (c : ℂ) {p q : Polynomial ℂ}, q ≠ 0 →
      dQuot (Polynomial.C c * p) q = c • dQuot p q := by
    intro c p q hq
    have hqE : Polynomial.aeval xE q ≠ 0 := heval_ne_zero q hq
    dsimp only [dQuot]
    simp only [Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C, Algebra.smul_def]
    field_simp [hqE]
  have hdQuot_mul : ∀ {p₁ q₁ p₂ q₂ : Polynomial ℂ}, q₁ ≠ 0 → q₂ ≠ 0 →
      dQuot (p₁ * p₂) (q₁ * q₂) =
        (Polynomial.aeval xE p₁ / Polynomial.aeval xE q₁) * dQuot p₂ q₂ +
          (Polynomial.aeval xE p₂ / Polynomial.aeval xE q₂) * dQuot p₁ q₁ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂
    have hq₁E : Polynomial.aeval xE q₁ ≠ 0 := heval_ne_zero q₁ hq₁
    have hq₂E : Polynomial.aeval xE q₂ ≠ 0 := heval_ne_zero q₂ hq₂
    dsimp only [dQuot]
    simp only [Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hq₁E, hq₂E]
    ring
  let D_fun : E → E := fun u => dQuot (num u) (den u)
  have hD_eval : ∀ {u : E} {p q : Polynomial ℂ}, q ≠ 0 →
      u = Polynomial.aeval xE p / Polynomial.aeval xE q → D_fun u = dQuot p q := by
    intro u p q hq hu
    exact hdQuot_eq (hden_ne u) hq ((hnum_eq u).symm.trans hu)
  let D_lin : E →ₗ[ℂ] E :=
    { toFun := D_fun
      map_add' := fun u v => by
        have hne : den u * den v ≠ 0 := mul_ne_zero (hden_ne u) (hden_ne v)
        have huv : u + v = Polynomial.aeval xE (num u * den v + num v * den u) /
            Polynomial.aeval xE (den u * den v) := by
          have hd1 := heval_ne_zero (den u) (hden_ne u)
          have hd2 := heval_ne_zero (den v) (hden_ne v)
          conv_lhs => rw [hnum_eq u, hnum_eq v]
          simp only [map_add, map_mul]
          field_simp [hd1, hd2]
        rw [hD_eval hne huv, hdQuot_add (hden_ne u) (hden_ne v)]
      map_smul' := fun c u => by
        have hcu : c • u = Polynomial.aeval xE (Polynomial.C c * num u) /
            Polynomial.aeval xE (den u) := by
          conv_lhs => rw [hnum_eq u]
          rw [Algebra.smul_def, map_mul, Polynomial.aeval_C]
          ring
        rw [hD_eval (hden_ne u) hcu, hdQuot_smul c (hden_ne u)]
        rfl }
  refine ⟨Derivation.mk' D_lin fun u v => ?_, ?_⟩
  · have hne : den u * den v ≠ 0 := mul_ne_zero (hden_ne u) (hden_ne v)
    have huv : u * v = Polynomial.aeval xE (num u * num v) /
        Polynomial.aeval xE (den u * den v) := by
      conv_lhs => rw [hnum_eq u, hnum_eq v]
      rw [map_mul, map_mul]
      ring
    change D_fun (u * v) = u • D_fun v + v • D_fun u
    rw [hD_eval hne huv, hdQuot_mul (hden_ne u) (hden_ne v), ← hnum_eq u, ← hnum_eq v]
    simp only [smul_eq_mul, D_fun]
  · have hx1 : xE = Polynomial.aeval xE (Polynomial.X : Polynomial ℂ) /
        Polynomial.aeval xE (1 : Polynomial ℂ) := by simp
    change D_fun xE = 1
    rw [hD_eval one_ne_zero hx1]
    simp [dQuot]

private lemma exists_derivation_extension {K : Type} [Field K] [Algebra ℂ K]
    (x₀ y₀ : K) (hx_tr : Transcendental ℂ x₀)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin ℂ {x₀}) y₀)
    (hK_gen : ∀ z : K, ∃ p : Polynomial (IntermediateField.adjoin ℂ {x₀}), Polynomial.aeval y₀ p = z) :
    ∃ D : Derivation ℂ K K, D x₀ = 1 := by
  let E : IntermediateField ℂ K := IntermediateField.adjoin ℂ {x₀}
  obtain ⟨D_E, hDxE⟩ := exists_derivation_on_adjoin_transcendental x₀ hx_tr
  have hy_int : IsIntegral E y₀ := hy_alg.isIntegral
  let P : Polynomial E := minpoly E y₀
  have hP_irr : Irreducible P := minpoly.irreducible hy_int
  have hP_sep : P.Separable := hP_irr.separable
  have hP'_ne : Polynomial.aeval y₀ P.derivative ≠ 0 :=
    hP_sep.aeval_derivative_ne_zero (minpoly.aeval E y₀)
  let mapDeriv : Polynomial E → K := fun p =>
    ∑ i ∈ p.support, ((D_E (p.coeff i) : E) : K) * y₀ ^ i
  have hmapDeriv_add : ∀ p q : Polynomial E, mapDeriv (p + q) = mapDeriv p + mapDeriv q := by
    intro p q
    dsimp only [mapDeriv]
    have hsub1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hsub2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hsub12 : (p + q).support ⊆ p.support ∪ q.support := Polynomial.support_add
    rw [Finset.sum_subset hsub12 (fun i _ hi => by
      rw [Polynomial.notMem_support_iff.mp hi, map_zero, ZeroMemClass.coe_zero, zero_mul])]
    rw [Finset.sum_subset hsub1 (fun i _ hi => by
      rw [Polynomial.notMem_support_iff.mp hi, map_zero, ZeroMemClass.coe_zero, zero_mul])]
    rw [Finset.sum_subset hsub2 (fun i _ hi => by
      rw [Polynomial.notMem_support_iff.mp hi, map_zero, ZeroMemClass.coe_zero, zero_mul])]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_add, map_add, IntermediateField.coe_add, add_mul]
  have hmapDeriv_smul : ∀ (c : ℂ) (p : Polynomial E),
      mapDeriv (Polynomial.C (algebraMap ℂ E c) * p) = c • mapDeriv p := by
    intro c p
    dsimp only [mapDeriv]
    have hsub : (Polynomial.C (algebraMap ℂ E c) * p).support ⊆ p.support := by
      intro i hi
      rw [Polynomial.mem_support_iff] at hi ⊢
      intro hp0
      apply hi
      rw [Polynomial.coeff_C_mul, hp0, mul_zero]
    rw [Finset.sum_subset hsub (fun i _ hi => by
      rw [Polynomial.notMem_support_iff.mp hi, map_zero, ZeroMemClass.coe_zero, zero_mul])]
    rw [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, ← Algebra.smul_def, D_E.map_smul, IntermediateField.coe_smul,
      Algebra.smul_def, mul_assoc]
  have hmapDeriv_monomial : ∀ (n : ℕ) (a : E),
      mapDeriv (Polynomial.monomial n a) = ((D_E a : E) : K) * y₀ ^ n := by
    intro n a
    dsimp only [mapDeriv]
    by_cases ha : a = 0
    · simp [ha]
    · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]
  have hmapDeriv_mul : ∀ p q : Polynomial E,
      mapDeriv (p * q) = mapDeriv p * Polynomial.aeval y₀ q +
        Polynomial.aeval y₀ p * mapDeriv q := by
    intro p q
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [add_mul, hmapDeriv_add, hp₁, hp₂, hmapDeriv_add, map_add]
      ring
    | monomial n a =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, hmapDeriv_add, hq₁, hq₂, hmapDeriv_add, map_add]
        ring
      | monomial m b =>
        rw [Polynomial.monomial_mul_monomial, hmapDeriv_monomial, hmapDeriv_monomial,
          hmapDeriv_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        have hleib : D_E (a * b) = a * D_E b + b * D_E a := by
          simp [smul_eq_mul]
        have hleibK : ((D_E (a * b) : E) : K) =
            (a : K) * (D_E b : K) + (b : K) * (D_E a : K) := by
          rw [hleib]
          simp [IntermediateField.coe_add, IntermediateField.coe_mul]
        rw [hleibK, pow_add]
        change ((a : K) * (D_E b : K) + (b : K) * (D_E a : K)) * (y₀ ^ n * y₀ ^ m) =
          ((D_E a : K) * y₀ ^ n) * ((b : K) * y₀ ^ m) +
            ((a : K) * y₀ ^ n) * ((D_E b : K) * y₀ ^ m)
        ring
  have hmapDeriv_C : ∀ a : E, mapDeriv (Polynomial.C a) = (D_E a : K) := by
    intro a
    rw [← Polynomial.monomial_zero_left, hmapDeriv_monomial, pow_zero, mul_one]
  let dy : K := - mapDeriv P / Polynomial.aeval y₀ P.derivative
  let D_poly : Polynomial E → K := fun p => mapDeriv p + Polynomial.aeval y₀ p.derivative * dy
  have hD_poly_P : D_poly P = 0 := by
    dsimp only [D_poly, dy]
    field_simp [hP'_ne]
    ring
  have hD_poly_add : ∀ p q : Polynomial E, D_poly (p + q) = D_poly p + D_poly q := by
    intro p q
    dsimp only [D_poly]
    rw [hmapDeriv_add, Polynomial.derivative_add, map_add]
    ring
  have hD_poly_smul : ∀ (c : ℂ) (p : Polynomial E),
      D_poly (Polynomial.C (algebraMap ℂ E c) * p) = c • D_poly p := by
    intro c p
    dsimp only [D_poly]
    rw [hmapDeriv_smul, Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C]
    change c • mapDeriv p + (algebraMap ℂ K c * Polynomial.aeval y₀ p.derivative) * dy =
      c • (mapDeriv p + Polynomial.aeval y₀ p.derivative * dy)
    rw [smul_add, Algebra.smul_def, Algebra.smul_def]
    ring
  have hD_poly_mul : ∀ p q : Polynomial E,
      D_poly (p * q) = D_poly p * Polynomial.aeval y₀ q +
        Polynomial.aeval y₀ p * D_poly q := by
    intro p q
    dsimp only [D_poly]
    rw [hmapDeriv_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul]
    ring
  have hD_poly_eq : ∀ {p q : Polynomial E},
      Polynomial.aeval y₀ p = Polynomial.aeval y₀ q → D_poly p = D_poly q := by
    intro p q hpq
    have hsub0 : Polynomial.aeval y₀ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    obtain ⟨r, hr⟩ := minpoly.dvd E y₀ hsub0
    have hD0 : D_poly (p - q) = 0 := by
      rw [hr, hD_poly_mul]
      change D_poly P * Polynomial.aeval y₀ r + Polynomial.aeval y₀ P * D_poly r = 0
      rw [hD_poly_P, minpoly.aeval]
      simp only [zero_mul, add_zero]
    have hadd : p = (p - q) + q := by ring
    calc D_poly p = D_poly ((p - q) + q) := by rw [← hadd]
      _ = D_poly (p - q) + D_poly q := hD_poly_add _ _
      _ = D_poly q := by rw [hD0, zero_add]
  choose rep hrep using hK_gen
  let D_lin : K →ₗ[ℂ] K :=
    { toFun := fun z => D_poly (rep z)
      map_add' := fun z₁ z₂ => by
        have h12 : Polynomial.aeval y₀ (rep (z₁ + z₂)) = Polynomial.aeval y₀ (rep z₁ + rep z₂) := by
          rw [map_add, hrep z₁, hrep z₂, hrep (z₁ + z₂)]
        change D_poly (rep (z₁ + z₂)) = D_poly (rep z₁) + D_poly (rep z₂)
        rw [hD_poly_eq h12, hD_poly_add]
      map_smul' := fun c z => by
        have hc : Polynomial.aeval y₀ (rep (c • z)) =
            Polynomial.aeval y₀ (Polynomial.C (algebraMap ℂ E c) * rep z) := by
          rw [map_mul, Polynomial.aeval_C, hrep z, hrep (c • z), Algebra.smul_def]
          rfl
        change D_poly (rep (c • z)) = c • D_poly (rep z)
        rw [hD_poly_eq hc, hD_poly_smul] }
  refine ⟨Derivation.mk' D_lin fun z₁ z₂ => ?_, ?_⟩
  · have h12 : Polynomial.aeval y₀ (rep (z₁ * z₂)) = Polynomial.aeval y₀ (rep z₁ * rep z₂) := by
      rw [map_mul, hrep z₁, hrep z₂, hrep (z₁ * z₂)]
    change D_poly (rep (z₁ * z₂)) = z₁ • D_poly (rep z₂) + z₂ • D_poly (rep z₁)
    rw [hD_poly_eq h12, hD_poly_mul, hrep z₁, hrep z₂]
    simp only [smul_eq_mul]
    ring
  · have hxC : Polynomial.aeval y₀ (rep x₀) =
        Polynomial.aeval y₀ (Polynomial.C (⟨x₀, IntermediateField.subset_adjoin ℂ {x₀} rfl⟩ : E)) := by
      rw [hrep x₀, Polynomial.aeval_C]
      rfl
    change D_poly (rep x₀) = 1
    rw [hD_poly_eq hxC]
    simp [D_poly, hmapDeriv_C, hDxE]

private lemma deriv_aeval_polynomial {K : Type} [Field K] [Algebra ℂ K]
    (D : Derivation ℂ K K) {x₀ : K} (hx : D x₀ = 1) (p : Polynomial ℂ) :
    D (Polynomial.aeval x₀ p) = Polynomial.aeval x₀ p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    rw [← Algebra.smul_def, D.map_smul, D.leibniz_pow, hx, smul_eq_mul, mul_one,
      Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma valuation_lt_one_of_inv_notMem {K : Type} [Field K] (O : ValuationSubring K)
    {w : K} (hw : w⁻¹ ∉ O) : O.valuation w < 1 := by
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hw
    rw [h0, inv_zero]
    exact O.zero_mem
  have hinv_gt : 1 < O.valuation w⁻¹ := by
    rwa [← not_le, O.valuation_le_one_iff]
  by_contra hle
  rw [not_lt] at hle
  have h1 : O.valuation w⁻¹ * O.valuation w = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hw_ne, map_one]
  have hgt : 1 < O.valuation w⁻¹ * O.valuation w := by
    calc (1 : O.ValueGroup) = 1 * 1 := (one_mul 1).symm
      _ < O.valuation w⁻¹ * 1 := mul_lt_mul_of_pos_right hinv_gt zero_lt_one
      _ ≤ O.valuation w⁻¹ * O.valuation w :=
          mul_le_mul_of_nonneg_left hle zero_le
  rw [h1] at hgt
  exact lt_irrefl (1 : O.ValueGroup) hgt

private lemma valuation_eq_one_of_add_lt {K : Type} [Field K] (O : ValuationSubring K)
    {a b : K} (ha : O.valuation a = 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) = 1 := by
  apply le_antisymm
  · exact (Valuation.map_add O.valuation a b).trans (max_le ha.le hb.le)
  · by_contra hlt
    rw [not_le] at hlt
    have htri : O.valuation a ≤ max (O.valuation (a + b)) (O.valuation (-b)) := by
      have h := Valuation.map_add O.valuation (a + b) (-b)
      simpa using h
    rw [Valuation.map_neg] at htri
    have hmax : max (O.valuation (a + b)) (O.valuation b) < 1 := max_lt hlt hb
    rw [ha] at htri
    exact absurd (htri.trans_lt hmax) (lt_irrefl (1 : O.ValueGroup))

private lemma mem_of_valuation_le_one_pow {K : Type} [Field K] (O : ValuationSubring K)
    {w : K} {k : ℕ} (hk : 0 < k) (hw : O.valuation (w ^ k) ≤ 1) : w ∈ O := by
  rw [← O.valuation_le_one_iff]
  by_contra hlt
  rw [not_le] at hlt
  have hpow : 1 < O.valuation (w ^ k) := by
    rw [map_pow]
    exact one_lt_pow₀ hlt hk.ne'
  exact absurd (hpow.trans_le hw) (lt_irrefl (1 : O.ValueGroup))

private lemma valuation_algebraMap_eq_one {K : Type} [Field K] [Algebra ℂ K]
    (O : ValuationSubring K) (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ O)
    {c : ℂ} (hc0 : c ≠ 0) : O.valuation (algebraMap ℂ K c) = 1 := by
  apply le_antisymm
  · exact (O.valuation_le_one_iff _).mpr (hc c)
  · by_contra hlt
    rw [not_le] at hlt
    have hinv : O.valuation (algebraMap ℂ K c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc c⁻¹)
    have hmul : O.valuation (algebraMap ℂ K c * algebraMap ℂ K c⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (algebraMap ℂ K c) * O.valuation (algebraMap ℂ K c⁻¹)
          ≤ O.valuation (algebraMap ℂ K c) * 1 :=
            mul_le_mul_of_nonneg_left hinv zero_le
        _ = O.valuation (algebraMap ℂ K c) := mul_one _
        _ < 1 := hlt
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one] at hmul
    exact lt_irrefl (1 : O.ValueGroup) hmul

private lemma valuation_poly_div_pow_eq_one {K : Type} [Field K] [Algebra ℂ K]
    (O : ValuationSubring K) (hc : ∀ c : ℂ, algebraMap ℂ K c ∈ O)
    {x₀ : K} (hx_out : x₀ ∉ O) (p : Polynomial ℂ) (hp : p ≠ 0) :
    O.valuation (Polynomial.aeval x₀ p / x₀ ^ p.natDegree) = 1 := by
  have hxinvO : x₀⁻¹ ∈ O := (O.mem_or_inv_mem x₀).resolve_left hx_out
  have hx_lt : O.valuation x₀⁻¹ < 1 := by
    refine valuation_lt_one_of_inv_notMem O ?_
    rwa [inv_inv]
  have hx_ne : x₀ ≠ 0 := by
    intro h0
    apply hx_out
    rw [h0]
    exact O.zero_mem
  have hdecomp : Polynomial.aeval x₀ p / x₀ ^ p.natDegree =
      algebraMap ℂ K p.leadingCoeff +
        ∑ i ∈ Finset.range p.natDegree,
          algebraMap ℂ K (p.coeff i) * (x₀⁻¹) ^ (p.natDegree - i) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_div,
      add_comm, Finset.sum_div]
    have hlead : p.coeff p.natDegree = p.leadingCoeff := rfl
    rw [hlead, mul_div_cancel_right₀ _ (pow_ne_zero _ hx_ne)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
    have hpow : x₀ ^ p.natDegree = x₀ ^ i * x₀ ^ (p.natDegree - i) := by
      rw [← pow_add, add_comm, Nat.sub_add_cancel hi_lt.le]
    rw [mul_div_assoc, hpow, div_mul_eq_div_div,
      div_self (pow_ne_zero _ hx_ne), one_div, inv_pow]
  rw [hdecomp]
  refine valuation_eq_one_of_add_lt O
    (valuation_algebraMap_eq_one O hc (Polynomial.leadingCoeff_ne_zero.mpr hp)) ?_
  refine Valuation.map_sum_lt' O.valuation zero_lt_one fun i hi => ?_
  have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
  have hci : O.valuation (algebraMap ℂ K (p.coeff i)) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr (hc _)
  have hpow : O.valuation ((x₀⁻¹) ^ (p.natDegree - i)) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hx_lt (Nat.sub_ne_zero_of_lt hi_lt)
  rw [map_mul]
  calc O.valuation (algebraMap ℂ K (p.coeff i)) * O.valuation ((x₀⁻¹) ^ (p.natDegree - i))
      ≤ 1 * O.valuation ((x₀⁻¹) ^ (p.natDegree - i)) :=
        mul_le_mul_of_nonneg_right hci zero_le
    _ = O.valuation ((x₀⁻¹) ^ (p.natDegree - i)) := one_mul _
    _ < 1 := hpow

private lemma regular_one_of_mul_deriv {K : Type} [Field K] [Algebra ℂ K]
    (D₀ : Derivation ℂ K K) (O : ValuationSubring K)
    {g u a : K} (ha : a ∈ O) (hu : u ∈ O) (hga : g = a * D₀ u) :
    ∃ (a' : O) (u' : Fin 1 → O),
      g = (a' : K) * (Matrix.of fun (_ _ : Fin 1) => D₀ (u' 0)).det ^ 1 := by
  refine ⟨⟨a, ha⟩, fun _ => ⟨u, hu⟩, ?_⟩
  simp [hga]

end BirationalHelpers

/-! ## 5. Unconditional `GeneralType` for Fermat Curves (`n ≥ 4`) -/

section FermatGeneralType

open MvPolynomial Alpoge.UniformBombieriLang.BirationalTypes

private lemma fermat_relation_on_adjoin {n : ℕ} {L : Type*} [Field L] [Algebra ℂ L]
    (ξ : Fin 2 → L)
    (hspec : ∀ P : MvPolynomial (Fin 2) ℂ,
      (∀ x ∈ fermatCurve n, eval x P = 0) → aeval ξ P = 0) :
    let K := IntermediateField.adjoin ℂ (Set.range ξ)
    let x₀ : K := ⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
    let y₀ : K := ⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
    x₀ ^ n + y₀ ^ n = 1 := by
  intro K x₀ y₀
  have hP : ∀ x ∈ fermatCurve n, eval x (fermatPoly n) = 0 := by
    intro x hx
    rw [eval_fermatPoly, sub_eq_zero]
    exact hx
  have hξ := hspec (fermatPoly n) hP
  apply Subtype.ext
  change ξ 0 ^ n + ξ 1 ^ n = 1
  rw [← sub_eq_zero]
  simpa [fermatPoly] using hξ

/-- **Unconditional `GeneralType` for Fermat Curves `x^n + y^n = 1` (`n ≥ 4`):**
Every specialization `ξ : Fin 2 → L` satisfying the vanishing ideal of `fermatCurve n` generates
a field `ℂ(ξ₀, ξ₁)` satisfying `BirationalTypes.GeneralType ℂ`. -/
theorem fermatCurve_generalType {n : ℕ} (hn : 4 ≤ n) :
    ∀ (L : Type) [Field L] [Algebra ℂ L] (ξ : Fin 2 → L),
      (∀ P : MvPolynomial (Fin 2) ℂ,
        (∀ x ∈ fermatCurve n, MvPolynomial.eval x P = 0) → MvPolynomial.aeval ξ P = 0) →
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range ξ)) := by
  intro L _ _ ξ hspec
  let K := IntermediateField.adjoin ℂ (Set.range ξ)
  let x₀ : K := ⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
  let y₀ : K := ⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
  have hrel : x₀ ^ n + y₀ ^ n = 1 := fermat_relation_on_adjoin ξ hspec
  have hy_poly : (Polynomial.X ^ n - Polynomial.C (1 - x₀ ^ n)).eval y₀ = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination hrel
  have hy_monic : (Polynomial.X ^ n - Polynomial.C (1 - x₀ ^ n)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have hfg : (⊤ : IntermediateField ℂ K).FG := adjoin_pair_fg ξ
  by_cases hx_alg : IsAlgebraic ℂ x₀
  · apply generalType_of_isAlgebraic hfg
    refine adjoin_pair_isAlgebraic_over_ℂ ξ hx_alg ?_
    refine isAlgebraic_of_isIntegral_root hx_alg hy_monic hy_poly fun i => ?_
    have ha_mem : 1 - x₀ ^ n ∈ IntermediateField.adjoin ℂ {x₀} :=
      sub_mem (one_mem _) (pow_mem (IntermediateField.subset_adjoin ℂ _ rfl) _)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    refine sub_mem ?_ ?_
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact ha_mem
      · exact zero_mem _
  · have hy_alg_E : IsAlgebraic (IntermediateField.adjoin ℂ {x₀}) y₀ := by
      let E := IntermediateField.adjoin ℂ {x₀}
      let xE : E := ⟨x₀, IntermediateField.subset_adjoin ℂ {x₀} rfl⟩
      refine ⟨Polynomial.X ^ n - Polynomial.C (1 - xE ^ n),
        (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero, ?_⟩
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change y₀ ^ n - (1 - x₀ ^ n) = 0
      linear_combination hrel
    have hK_gen := adjoin_pair_gen_over_fst ξ hy_alg_E
    obtain ⟨D₀, hDx₀⟩ := exists_derivation_extension x₀ y₀ hx_alg hy_alg_E hK_gen
    have hx_ne : x₀ ≠ 0 := by
      intro h0
      apply hx_alg
      rw [h0]
      exact isAlgebraic_zero
    have hy_ne : y₀ ≠ 0 := by
      intro h0
      have hx1 : x₀ ^ n = 1 := by rw [h0, zero_pow (by omega), add_zero] at hrel; exact hrel
      apply hx_alg
      refine ⟨Polynomial.X ^ n - 1, (Polynomial.monic_X_pow_sub_C 1 (by omega)).ne_zero, ?_⟩
      simp [hx1]
    have hDy₀ : D₀ y₀ = - (x₀ ^ (n - 1)) / y₀ ^ (n - 1) := by
      have hderiv := congrArg D₀ hrel
      rw [map_add, D₀.leibniz_pow, D₀.leibniz_pow, D₀.map_one_eq_zero, hDx₀] at hderiv
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one] at hderiv
      have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hyn1 : y₀ ^ (n - 1) ≠ 0 := pow_ne_zero _ hy_ne
      have h0 : (n : K) * (x₀ ^ (n - 1) + y₀ ^ (n - 1) * D₀ y₀) = 0 := by
        linear_combination hderiv
      have h1 : x₀ ^ (n - 1) + y₀ ^ (n - 1) * D₀ y₀ = 0 := (mul_eq_zero.mp h0).resolve_left hnK
      field_simp [hyn1]
      linear_combination h1
    have hDy_inv : D₀ y₀⁻¹ = x₀ ^ (n - 1) / y₀ ^ (n + 1) := by
      have hmul : y₀ * y₀⁻¹ = 1 := mul_inv_cancel₀ hy_ne
      have hd := congrArg D₀ hmul
      rw [D₀.leibniz, D₀.map_one_eq_zero, smul_eq_mul, smul_eq_mul, hDy₀] at hd
      have hyn1 : y₀ ^ (n - 1) ≠ 0 := pow_ne_zero _ hy_ne
      have hynp1 : y₀ ^ (n + 1) ≠ 0 := pow_ne_zero _ hy_ne
      field_simp [hy_ne, hyn1, hynp1] at hd ⊢
      have hpow : y₀ ^ (n + 1) = y₀ ^ (n - 1) * y₀ ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      linear_combination hd
    let g : K := (y₀ ^ (n - 1))⁻¹
    have hg_ne : g ≠ 0 := inv_ne_zero (pow_ne_zero _ hy_ne)
    have hTB : IsTranscendenceBasis ℂ ![x₀] :=
      isTranscendenceBasis_fst x₀ hx_alg (adjoin_pair_isAlgebraic_over_fst ξ hy_alg_E)
    have hmat : (Matrix.of fun i j : Fin 1 => (![D₀] i) (![x₀] j)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [hDx₀]
    have hreg : ∀ (O : ValuationSubring K) (m_flg : Bool),
        ∃ (a : O) (u : Fin 1 → O),
          (if m_flg then g else g * x₀) =
            (a : K) * (Matrix.of fun (_ _ : Fin 1) => D₀ (u 0)).det ^ 1 := by
      intro O m_flg
      by_cases hxO : x₀ ∈ O
      · by_cases hyinvO : y₀⁻¹ ∈ O
        · have hgO : g ∈ O := by
            simpa [g, inv_pow] using pow_mem hyinvO (n - 1)
          cases m_flg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine regular_one_of_mul_deriv D₀ O (mul_mem hgO hxO) hxO ?_
            simp [hDx₀]
          · simp only [↓reduceIte]
            refine regular_one_of_mul_deriv D₀ O hgO hxO ?_
            simp [hDx₀]
        · have hyO : y₀ ∈ O := (O.mem_or_inv_mem y₀).resolve_right hyinvO
          have hy_lt : O.valuation y₀ < 1 := valuation_lt_one_of_inv_notMem O hyinvO
          have hxinvO : x₀⁻¹ ∈ O := by
            by_contra hxinv_not
            have hx_lt : O.valuation x₀ < 1 := valuation_lt_one_of_inv_notMem O hxinv_not
            have hxn_lt : O.valuation (x₀ ^ n) < 1 := by
              rw [map_pow]
              exact pow_lt_one₀ zero_le hx_lt (by omega)
            have hyn_lt : O.valuation (y₀ ^ n) < 1 := by
              rw [map_pow]
              exact pow_lt_one₀ zero_le hy_lt (by omega)
            have h1_lt : O.valuation (1 : K) < 1 := by
              rw [← hrel]
              exact (Valuation.map_add O.valuation _ _).trans_lt (max_lt hxn_lt hyn_lt)
            rw [map_one] at h1_lt
            exact lt_irrefl (1 : O.ValueGroup) h1_lt
          have hxn1_ne : x₀ ^ (n - 1) ≠ 0 := pow_ne_zero _ hx_ne
          have hyn1_ne : y₀ ^ (n - 1) ≠ 0 := pow_ne_zero _ hy_ne
          cases m_flg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have haO : -(x₀⁻¹ ^ (n - 2)) ∈ O := neg_mem (pow_mem hxinvO (n - 2))
            refine regular_one_of_mul_deriv D₀ O haO hyO ?_
            rw [hDy₀, inv_pow]
            have hpow : x₀ ^ (n - 1) = x₀ ^ (n - 2) * x₀ := by
              rw [← pow_succ]
              congr 1
              omega
            dsimp only [g]
            field_simp [hx_ne, hxn1_ne, hyn1_ne, pow_ne_zero (n - 2) hx_ne]
            rw [hpow]
            ring
          · simp only [↓reduceIte]
            have haO : -(x₀⁻¹ ^ (n - 1)) ∈ O := neg_mem (pow_mem hxinvO (n - 1))
            refine regular_one_of_mul_deriv D₀ O haO hyO ?_
            rw [hDy₀, inv_pow]
            dsimp only [g]
            field_simp [hxn1_ne, hyn1_ne]
      · have hxinvO : x₀⁻¹ ∈ O := (O.mem_or_inv_mem x₀).resolve_left hxO
        have hyO_not : y₀ ∉ O := by
          intro hyO
          have hxnO : x₀ ^ n ∈ O := by
            have hsub : x₀ ^ n = 1 - y₀ ^ n := by linear_combination hrel
            rw [hsub]
            exact sub_mem (one_mem _) (pow_mem hyO n)
          exact hxO (mem_of_valuation_le_one_pow O (by omega) ((O.valuation_le_one_iff _).mpr hxnO))
        have hyinvO : y₀⁻¹ ∈ O := (O.mem_or_inv_mem y₀).resolve_left hyO_not
        have hyxO : y₀ / x₀ ∈ O := by
          refine mem_of_valuation_le_one_pow O (k := n) (by omega) ?_
          rw [O.valuation_le_one_iff]
          have hpow : (y₀ / x₀) ^ n = (x₀⁻¹) ^ n - 1 := by
            rw [div_pow, inv_pow]
            field_simp [pow_ne_zero n hx_ne]
            linear_combination hrel
          rw [hpow]
          exact sub_mem (pow_mem hxinvO n) (one_mem _)
        have hyn1_ne : y₀ ^ (n - 1) ≠ 0 := pow_ne_zero _ hy_ne
        have hynp1_ne : y₀ ^ (n + 1) ≠ 0 := pow_ne_zero _ hy_ne
        cases m_flg
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have haO : (y₀ / x₀) ^ (n - 2) * (y₀⁻¹) ^ (n - 4) ∈ O :=
            mul_mem (pow_mem hyxO (n - 2)) (pow_mem hyinvO (n - 4))
          refine regular_one_of_mul_deriv D₀ O haO hyinvO ?_
          rw [hDy_inv]
          dsimp only [g]
          rw [div_pow, inv_pow]
          have hpx : x₀ ^ (n - 1) = x₀ ^ (n - 2) * x₀ := by
            rw [← pow_succ]; congr 1; omega
          have hpy : y₀ ^ (n - 4) * y₀ ^ (n + 1) = y₀ ^ (n - 1) * y₀ ^ (n - 2) := by
            rw [← pow_add y₀, ← pow_add y₀]; congr 1; omega
          field_simp [hx_ne, hy_ne, pow_ne_zero (n - 2) hx_ne, pow_ne_zero (n - 4) hy_ne,
            hyn1_ne, hynp1_ne]
          rw [hpx]
          linear_combination x₀ ^ (n - 2) * x₀ * hpy
        · simp only [↓reduceIte]
          have haO : (y₀ / x₀) ^ (n - 1) * (y₀⁻¹) ^ (n - 3) ∈ O :=
            mul_mem (pow_mem hyxO (n - 1)) (pow_mem hyinvO (n - 3))
          refine regular_one_of_mul_deriv D₀ O haO hyinvO ?_
          rw [hDy_inv]
          dsimp only [g]
          rw [div_pow, inv_pow]
          have hpy : y₀ ^ (n - 3) * y₀ ^ (n + 1) = y₀ ^ (n - 1) * y₀ ^ (n - 1) := by
            rw [← pow_add y₀, ← pow_add y₀]; congr 1; omega
          have h1 : y₀ ^ (n - 1) / x₀ ^ (n - 1) * (y₀ ^ (n - 3))⁻¹ * (x₀ ^ (n - 1) / y₀ ^ (n + 1)) =
              y₀ ^ (n - 1) / (y₀ ^ (n - 3) * y₀ ^ (n + 1)) := by
            field_simp [pow_ne_zero (n - 1) hx_ne, pow_ne_zero (n - 3) hy_ne, hynp1_ne]
          rw [h1, hpy, div_mul_eq_div_div, div_self hyn1_ne, one_div]
    refine ⟨hfg, 1, ![x₀], ![D₀], 1, g, hTB, hmat, one_pos, hg_ne, ?_, ?_⟩
    · intro O _ _
      simpa using hreg O true
    · intro i
      fin_cases i
      intro O _ _
      simpa using hreg O false

end FermatGeneralType

/-! ## 6. Unconditional `GeneralType` for Hyperelliptic Curves (`deg f ≥ 5`, squarefree) -/

section HyperellipticGeneralType

open MvPolynomial Alpoge.UniformBombieriLang.BirationalTypes

private lemma hyperelliptic_relation_on_adjoin {f : Polynomial ℂ} {L : Type*} [Field L] [Algebra ℂ L]
    (ξ : Fin 2 → L)
    (hspec : ∀ P : MvPolynomial (Fin 2) ℂ,
      (∀ x ∈ hyperellipticCurve f, eval x P = 0) → aeval ξ P = 0) :
    let K := IntermediateField.adjoin ℂ (Set.range ξ)
    let x₀ : K := ⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
    let y₀ : K := ⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
    y₀ ^ 2 = Polynomial.aeval x₀ f := by
  intro K x₀ y₀
  have hP : ∀ x ∈ hyperellipticCurve f, eval x (hyperellipticPoly f) = 0 := by
    intro x hx
    rw [eval_hyperellipticPoly, sub_eq_zero]
    exact hx
  have hξ := hspec (hyperellipticPoly f) hP
  apply Subtype.ext
  have hξ' : ξ 1 ^ 2 - (aeval ξ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) : L) = 0 := by
    simpa [hyperellipticPoly] using hξ
  have haeval_eq : (aeval ξ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) : L) =
      Polynomial.aeval (ξ 0) f := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum,
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_mul, map_pow]
  have hcomp : K.val.comp (Polynomial.aeval x₀) = Polynomial.aeval (ξ 0) := by
    ext; simp [x₀]
  have hx_eq : K.val (Polynomial.aeval x₀ f) = Polynomial.aeval (ξ 0) f := by
    rw [← AlgHom.comp_apply, hcomp]
  change ξ 1 ^ 2 = K.val (Polynomial.aeval x₀ f)
  rw [hx_eq, ← haeval_eq]
  exact sub_eq_zero.mp hξ'

/-- **Unconditional `GeneralType` for Hyperelliptic Curves `y^2 = f(x)` (`deg f ≥ 5`, squarefree):**
Every specialization `ξ : Fin 2 → L` satisfying the vanishing ideal of `hyperellipticCurve f`
generates a field `ℂ(ξ₀, ξ₁)` satisfying `BirationalTypes.GeneralType ℂ`. -/
theorem hyperellipticCurve_generalType {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree)
    (hf_sq : Squarefree f) :
    ∀ (L : Type) [Field L] [Algebra ℂ L] (ξ : Fin 2 → L),
      (∀ P : MvPolynomial (Fin 2) ℂ,
        (∀ x ∈ hyperellipticCurve f, MvPolynomial.eval x P = 0) → MvPolynomial.aeval ξ P = 0) →
      GeneralType ℂ (IntermediateField.adjoin ℂ (Set.range ξ)) := by
  intro L _ _ ξ hspec
  let K := IntermediateField.adjoin ℂ (Set.range ξ)
  let x₀ : K := ⟨ξ 0, IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩⟩
  let y₀ : K := ⟨ξ 1, IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩⟩
  have hrel : y₀ ^ 2 = Polynomial.aeval x₀ f := hyperelliptic_relation_on_adjoin ξ hspec
  have hfg : (⊤ : IntermediateField ℂ K).FG := adjoin_pair_fg ξ
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf_deg
    omega
  by_cases hx_alg : IsAlgebraic ℂ x₀
  · apply generalType_of_isAlgebraic hfg
    refine adjoin_pair_isAlgebraic_over_ℂ ξ hx_alg ?_
    have hy_poly : (Polynomial.X ^ 2 - Polynomial.C (Polynomial.aeval x₀ f)).eval y₀ = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_eq_zero.mpr hrel
    have hy_monic : (Polynomial.X ^ 2 - Polynomial.C (Polynomial.aeval x₀ f)).Monic :=
      Polynomial.monic_X_pow_sub_C _ (by omega)
    refine isAlgebraic_of_isIntegral_root hx_alg hy_monic hy_poly fun i => ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    have haeval_mem : Polynomial.aeval x₀ f ∈ IntermediateField.adjoin ℂ {x₀} := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      refine sum_mem fun j _ => mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin ℂ {x₀} rfl) _)
      exact IntermediateField.algebraMap_mem _ (f.coeff j)
    refine sub_mem ?_ ?_
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact haeval_mem
      · exact zero_mem _
  · have hy_alg_E : IsAlgebraic (IntermediateField.adjoin ℂ {x₀}) y₀ := by
      let E := IntermediateField.adjoin ℂ {x₀}
      let xE : E := ⟨x₀, IntermediateField.subset_adjoin ℂ {x₀} rfl⟩
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (Polynomial.aeval xE f),
        (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero, ?_⟩
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      have hcomp : E.val.comp (Polynomial.aeval xE) = Polynomial.aeval x₀ := by
        ext; simp [xE]
      have hfx : E.val (Polynomial.aeval xE f) = Polynomial.aeval x₀ f := by
        rw [← AlgHom.comp_apply, hcomp]
      change y₀ ^ 2 - E.val (Polynomial.aeval xE f) = 0
      rw [hfx, hrel, sub_self]
    have hK_gen := adjoin_pair_gen_over_fst ξ hy_alg_E
    obtain ⟨D₀, hDx₀⟩ := exists_derivation_extension x₀ y₀ hx_alg hy_alg_E hK_gen
    have hx_ne : x₀ ≠ 0 := by
      intro h0
      apply hx_alg
      rw [h0]
      exact isAlgebraic_zero
    have hy_ne : y₀ ≠ 0 := by
      intro h0
      have hfx0 : Polynomial.aeval x₀ f = 0 := by rw [← hrel, h0, zero_pow (by omega)]
      exact hx_alg ⟨f, hf_ne, hfx0⟩
    have hDy₀ : D₀ y₀ = Polynomial.aeval x₀ f.derivative / (2 * y₀) := by
      have hderiv := congrArg D₀ hrel
      rw [D₀.leibniz_pow, deriv_aeval_polynomial D₀ hDx₀ f] at hderiv
      have h2y : 2 * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy_ne
      field_simp [h2y]
      linear_combination hderiv
    let g : K := y₀⁻¹
    have hg_ne : g ≠ 0 := inv_ne_zero hy_ne
    have hTB : IsTranscendenceBasis ℂ ![x₀] :=
      isTranscendenceBasis_fst x₀ hx_alg (adjoin_pair_isAlgebraic_over_fst ξ hy_alg_E)
    have hmat : (Matrix.of fun i j : Fin 1 => (![D₀] i) (![x₀] j)) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [hDx₀]
    have hreg : ∀ (O : ValuationSubring K) (m_flg : Bool),
        (∀ c : ℂ, algebraMap ℂ K c ∈ O) →
        ∃ (a : O) (u : Fin 1 → O),
          (if m_flg then g else g * x₀) =
            (a : K) * (Matrix.of fun (_ _ : Fin 1) => D₀ (u 0)).det ^ 1 := by
      intro O m_flg hc
      by_cases hxO : x₀ ∈ O
      · by_cases hyinvO : y₀⁻¹ ∈ O
        · cases m_flg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine regular_one_of_mul_deriv D₀ O (mul_mem hyinvO hxO) hxO ?_
            simp [g, hDx₀]
          · simp only [↓reduceIte]
            refine regular_one_of_mul_deriv D₀ O hyinvO hxO ?_
            simp [g, hDx₀]
        · have hyO : y₀ ∈ O := (O.mem_or_inv_mem y₀).resolve_right hyinvO
          have hy_lt : O.valuation y₀ < 1 := valuation_lt_one_of_inv_notMem O hyinvO
          have hf_sep : f.Separable := PerfectField.separable_iff_squarefree.mpr hf_sq
          obtain ⟨p, q, hpq⟩ := (Polynomial.separable_def' f).mp hf_sep
          have hpq_eval : Polynomial.aeval x₀ p * y₀ ^ 2 +
              Polynomial.aeval x₀ q * Polynomial.aeval x₀ f.derivative = 1 := by
            have h := congrArg (Polynomial.aeval x₀) hpq
            simpa [map_add, map_mul, map_one, hrel] using h
          have hmem_eval : ∀ r : Polynomial ℂ, Polynomial.aeval x₀ r ∈ O := by
            intro r
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
            exact sum_mem fun i _ => mul_mem (hc _) (pow_mem hxO i)
          have hpy2_lt : O.valuation (Polynomial.aeval x₀ p * y₀ ^ 2) < 1 := by
            rw [map_mul, map_pow]
            have hp_le : O.valuation (Polynomial.aeval x₀ p) ≤ 1 :=
              (O.valuation_le_one_iff _).mpr (hmem_eval p)
            have hy2_lt : O.valuation y₀ ^ 2 < 1 := pow_lt_one₀ zero_le hy_lt (by omega)
            calc O.valuation (Polynomial.aeval x₀ p) * O.valuation y₀ ^ 2
                ≤ 1 * O.valuation y₀ ^ 2 := mul_le_mul_of_nonneg_right hp_le zero_le
              _ = O.valuation y₀ ^ 2 := one_mul _
              _ < 1 := hy2_lt
          have hqf'_eq : O.valuation (Polynomial.aeval x₀ q * Polynomial.aeval x₀ f.derivative) = 1 := by
            have h1_lt : O.valuation (Polynomial.aeval x₀ q * Polynomial.aeval x₀ f.derivative +
                Polynomial.aeval x₀ p * y₀ ^ 2) = 1 := by
              rw [add_comm, hpq_eval, map_one]
            by_contra hne
            have hle : O.valuation (Polynomial.aeval x₀ q * Polynomial.aeval x₀ f.derivative) ≤ 1 :=
              (O.valuation_le_one_iff _).mpr (mul_mem (hmem_eval q) (hmem_eval f.derivative))
            have hlt : O.valuation (Polynomial.aeval x₀ q * Polynomial.aeval x₀ f.derivative) < 1 :=
              lt_of_le_of_ne hle hne
            have hsum_lt : O.valuation (Polynomial.aeval x₀ q * Polynomial.aeval x₀ f.derivative +
                Polynomial.aeval x₀ p * y₀ ^ 2) < 1 :=
              (Valuation.map_add O.valuation _ _).trans_lt (max_lt hlt hpy2_lt)
            rw [h1_lt] at hsum_lt
            exact lt_irrefl (1 : O.ValueGroup) hsum_lt
          have hf'invO : (Polynomial.aeval x₀ f.derivative)⁻¹ ∈ O := by
            rw [← O.valuation_le_one_iff, map_inv₀]
            have hq_le : O.valuation (Polynomial.aeval x₀ q) ≤ 1 :=
              (O.valuation_le_one_iff _).mpr (hmem_eval q)
            have hf'_le : O.valuation (Polynomial.aeval x₀ f.derivative) ≤ 1 :=
              (O.valuation_le_one_iff _).mpr (hmem_eval f.derivative)
            have hf'_eq : O.valuation (Polynomial.aeval x₀ f.derivative) = 1 := by
              by_contra hne
              have hf'_lt : O.valuation (Polynomial.aeval x₀ f.derivative) < 1 :=
                lt_of_le_of_ne hf'_le hne
              have hprod_lt : O.valuation (Polynomial.aeval x₀ q * Polynomial.aeval x₀ f.derivative) < 1 := by
                rw [map_mul]
                calc O.valuation (Polynomial.aeval x₀ q) * O.valuation (Polynomial.aeval x₀ f.derivative)
                    ≤ 1 * O.valuation (Polynomial.aeval x₀ f.derivative) :=
                      mul_le_mul_of_nonneg_right hq_le zero_le
                  _ = O.valuation (Polynomial.aeval x₀ f.derivative) := one_mul _
                  _ < 1 := hf'_lt
              rw [hqf'_eq] at hprod_lt
              exact lt_irrefl (1 : O.ValueGroup) hprod_lt
            rw [hf'_eq, inv_one]
          have hf'_ne : Polynomial.aeval x₀ f.derivative ≠ 0 := by
            intro h0
            rw [h0, mul_zero, map_zero] at hqf'_eq
            exact zero_ne_one hqf'_eq
          have h2O : (2 : K) ∈ O := by
            have := hc 2
            rwa [map_ofNat] at this
          cases m_flg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have haO : 2 * x₀ * (Polynomial.aeval x₀ f.derivative)⁻¹ ∈ O :=
              mul_mem (mul_mem h2O hxO) hf'invO
            refine regular_one_of_mul_deriv D₀ O haO hyO ?_
            rw [hDy₀]
            dsimp only [g]
            field_simp [hy_ne, hf'_ne]
          · simp only [↓reduceIte]
            have haO : 2 * (Polynomial.aeval x₀ f.derivative)⁻¹ ∈ O := mul_mem h2O hf'invO
            refine regular_one_of_mul_deriv D₀ O haO hyO ?_
            rw [hDy₀]
            dsimp only [g]
            field_simp [hy_ne, hf'_ne]
      · have hxinvO : x₀⁻¹ ∈ O := (O.mem_or_inv_mem x₀).resolve_left hxO
        have hx_lt : O.valuation x₀⁻¹ < 1 := by
          refine valuation_lt_one_of_inv_notMem O ?_
          rwa [inv_inv]
        let d := f.natDegree
        have hval_fx : O.valuation (y₀ ^ 2 / x₀ ^ d) = 1 := by
          rw [hrel]
          exact valuation_poly_div_pow_eq_one O hc hxO f hf_ne
        by_cases heven : d % 2 = 0
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = 2 * k := ⟨d / 2, by omega⟩
          have hk3 : 3 ≤ k := by omega
          have hyxk_val : O.valuation (y₀ / x₀ ^ k) = 1 := by
            have hsq_val : O.valuation ((y₀ / x₀ ^ k) ^ 2) = 1 := by
              have hpow : (y₀ / x₀ ^ k) ^ 2 = y₀ ^ 2 / x₀ ^ d := by
                rw [div_pow, ← pow_mul, mul_comm k 2, ← hk]
              rw [hpow, hval_fx]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h2 : O.valuation ((y₀ / x₀ ^ k) ^ 2) < 1 := by
                rw [map_pow]
                exact pow_lt_one₀ zero_le hlt (by omega)
              rw [hsq_val] at h2
              exact lt_irrefl (1 : O.ValueGroup) h2
            · have h2 : 1 < O.valuation ((y₀ / x₀ ^ k) ^ 2) := by
                rw [map_pow]
                exact one_lt_pow₀ hgt (by omega)
              rw [hsq_val] at h2
              exact lt_irrefl (1 : O.ValueGroup) h2
          have hxkyO : x₀ ^ k / y₀ ∈ O := by
            rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, hyxk_val, inv_one]
          have hDxinv : D₀ x₀⁻¹ = - (x₀⁻¹) ^ 2 := by
            have hmul : x₀ * x₀⁻¹ = 1 := mul_inv_cancel₀ hx_ne
            have hd := congrArg D₀ hmul
            rw [D₀.leibniz, D₀.map_one_eq_zero, smul_eq_mul, smul_eq_mul, hDx₀, mul_one] at hd
            field_simp [hx_ne] at hd ⊢
            linear_combination hd
          cases m_flg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have haO : -(x₀ ^ k / y₀) * (x₀⁻¹) ^ (k - 3) ∈ O :=
              mul_mem (neg_mem hxkyO) (pow_mem hxinvO (k - 3))
            refine regular_one_of_mul_deriv D₀ O haO hxinvO ?_
            rw [hDxinv]
            dsimp only [g]
            have hpow : x₀ ^ k = x₀ ^ (k - 3) * x₀ ^ 3 := by
              rw [← pow_add]; congr 1; omega
            rw [inv_pow]
            field_simp [hx_ne, hy_ne, pow_ne_zero (k - 3) hx_ne]
            rw [hpow]
            ring
          · simp only [↓reduceIte]
            have haO : -(x₀ ^ k / y₀) * (x₀⁻¹) ^ (k - 2) ∈ O :=
              mul_mem (neg_mem hxkyO) (pow_mem hxinvO (k - 2))
            refine regular_one_of_mul_deriv D₀ O haO hxinvO ?_
            rw [hDxinv]
            dsimp only [g]
            have hpow : x₀ ^ k = x₀ ^ (k - 2) * x₀ ^ 2 := by
              rw [← pow_add]; congr 1; omega
            rw [inv_pow]
            field_simp [hx_ne, hy_ne, pow_ne_zero (k - 2) hx_ne]
            rw [hpow]
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, d = 2 * k + 1 := ⟨d / 2, by omega⟩
          have hk2 : 2 ≤ k := by omega
          have hval_inv_fx : O.valuation (x₀ ^ d / y₀ ^ 2) = 1 := by
            rw [← inv_div, map_inv₀, hval_fx, inv_one]
          have hxky_lt : O.valuation (x₀ ^ k / y₀) < 1 := by
            have hsq : (x₀ ^ k / y₀) ^ 2 = x₀⁻¹ * (x₀ ^ d / y₀ ^ 2) := by
              rw [div_pow, ← pow_mul, mul_comm k 2, hk, pow_add, pow_one]
              field_simp [hx_ne, hy_ne]
            have hsq_lt : O.valuation ((x₀ ^ k / y₀) ^ 2) < 1 := by
              rw [hsq, map_mul, hval_inv_fx, mul_one]
              exact hx_lt
            by_contra hle
            rw [not_lt] at hle
            have h2 : 1 ≤ O.valuation ((x₀ ^ k / y₀) ^ 2) := by
              rw [map_pow]
              exact one_le_pow₀ hle
            exact absurd (hsq_lt.trans_le' h2) (lt_irrefl (1 : O.ValueGroup))
          have hxkyO : x₀ ^ k / y₀ ∈ O := (O.valuation_le_one_iff _).mp hxky_lt.le
          let h : Polynomial ℂ := Polynomial.C (2 * k : ℂ) * f - Polynomial.X * f.derivative
          have hh_coeff : ∀ i : ℕ, h.coeff i = ((2 * k : ℂ) - (i : ℂ)) * f.coeff i := by
            intro i
            simp only [h, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
            cases i with
            | zero => simp
            | succ j =>
              rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
              push_cast
              ring
          have hh_deg : h.natDegree = d := by
            apply le_antisymm
            · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
              rw [hh_coeff i, Polynomial.coeff_eq_zero_of_natDegree_lt hi, mul_zero]
            · refine Polynomial.le_natDegree_of_ne_zero ?_
              rw [hh_coeff d, hk]
              have hlc : f.coeff (2 * k + 1) ≠ 0 := by
                rw [← hk]
                exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
              have hcoef : ((2 * k : ℂ) - ((2 * k + 1 : ℕ) : ℂ)) = -1 := by
                push_cast
                ring
              rw [hcoef, neg_one_mul, neg_ne_zero]
              exact hlc
          have hh_ne : h ≠ 0 := by
            intro h0
            rw [h0, Polynomial.natDegree_zero] at hh_deg
            omega
          have hval_hx : O.valuation (Polynomial.aeval x₀ h / x₀ ^ d) = 1 := by
            rw [← hh_deg]
            exact valuation_poly_div_pow_eq_one O hc hxO h hh_ne
          have hxhO : x₀ ^ d / Polynomial.aeval x₀ h ∈ O := by
            rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, hval_hx, inv_one]
          have hyxO : y₀ ^ 2 / x₀ ^ d ∈ O := (O.valuation_le_one_iff _).mp hval_fx.le
          have hh_eval : Polynomial.aeval x₀ h =
              (2 * k : K) * y₀ ^ 2 - x₀ * Polynomial.aeval x₀ f.derivative := by
            simp only [h, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hrel]
            norm_cast
          have hDxky : D₀ (x₀ ^ k / y₀) =
              x₀ ^ (k - 1) * Polynomial.aeval x₀ h / (2 * y₀ ^ 3) := by
            have hmul : (x₀ ^ k / y₀) * y₀ = x₀ ^ k := div_mul_cancel₀ _ hy_ne
            have hd := congrArg D₀ hmul
            rw [D₀.leibniz, D₀.leibniz_pow, hDx₀] at hd
            simp only [nsmul_eq_mul, mul_one, smul_eq_mul, hDy₀] at hd
            have hpow : x₀ ^ k = x₀ ^ (k - 1) * x₀ := by
              rw [← pow_succ]; congr 1; omega
            have hpow' : x₀ ^ k * Polynomial.aeval x₀ f.derivative =
                x₀ ^ (k - 1) * x₀ * Polynomial.aeval x₀ f.derivative := by
              rw [hpow]
            have h2y3 : 2 * y₀ ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hy_ne)
            field_simp [hy_ne, h2y3] at hd ⊢
            rw [hh_eval]
            linear_combination hd - hpow'
          have h2O : (2 : K) ∈ O := by
            have := hc 2
            rwa [map_ofNat] at this
          have hh_eval_ne : Polynomial.aeval x₀ h ≠ 0 := by
            intro h0
            rw [h0, zero_div, map_zero] at hval_hx
            exact zero_ne_one hval_hx
          cases m_flg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have haO : 2 * (y₀ ^ 2 / x₀ ^ d) * (x₀ ^ d / Polynomial.aeval x₀ h) *
                (x₀⁻¹) ^ (k - 2) ∈ O :=
              mul_mem (mul_mem (mul_mem h2O hyxO) hxhO) (pow_mem hxinvO (k - 2))
            refine regular_one_of_mul_deriv D₀ O haO hxkyO ?_
            rw [hDxky]
            dsimp only [g]
            have hpow2 : x₀ ^ (k - 1) = x₀ ^ (k - 2) * x₀ := by
              rw [← pow_succ]; congr 1; omega
            rw [inv_pow]
            field_simp [hx_ne, hy_ne, hh_eval_ne, pow_ne_zero d hx_ne,
              pow_ne_zero (k - 2) hx_ne]
            rw [hpow2]
            ring
          · simp only [↓reduceIte]
            have haO : 2 * (y₀ ^ 2 / x₀ ^ d) * (x₀ ^ d / Polynomial.aeval x₀ h) *
                (x₀⁻¹) ^ (k - 1) ∈ O :=
              mul_mem (mul_mem (mul_mem h2O hyxO) hxhO) (pow_mem hxinvO (k - 1))
            refine regular_one_of_mul_deriv D₀ O haO hxkyO ?_
            rw [hDxky]
            dsimp only [g]
            rw [inv_pow]
            field_simp [hx_ne, hy_ne, hh_eval_ne, pow_ne_zero d hx_ne,
              pow_ne_zero (k - 1) hx_ne]
    refine ⟨hfg, 1, ![x₀], ![D₀], 1, g, hTB, hmat, one_pos, hg_ne, ?_, ?_⟩
    · intro O _ hc
      simpa using hreg O true hc
    · intro i
      fin_cases i
      intro O _ hc
      simpa using hreg O false hc

end HyperellipticGeneralType

/-! ## 7. Infinite-Transcendence-Degree Bases & Schanuel Independence -/

section TranscendentalBases

/-- The infinite odd-zeta basis `{π, ζ(3), ζ(5), …} ⊆ ℂ`. -/
def oddZetaBasis : Set ℂ :=
  {(Real.pi : ℂ)} ∪ Set.range (fun n : ℕ => riemannZeta (2 * n + 3))

/-- The infinite-transcendence-degree odd-zeta field `ℚ(π, ζ(3), ζ(5), …) ⊆ ℂ`. -/
def oddZetaField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ oddZetaBasis

/-- The infinite prime-log basis `{π, log 2, log 3, log 5, …} ⊆ ℂ`. -/
def primeLogBasis : Set ℂ :=
  {(Real.pi : ℂ)} ∪ Set.range (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ))

/-- The infinite-transcendence-degree prime-log field `ℚ(π, log 2, log 3, log 5, …) ⊆ ℂ`. -/
def primeLogField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ primeLogBasis

/-- The exponential basis `{e^β : β ∈ B} ⊆ ℂ`. -/
def expBasis (B : Set ℂ) : Set ℂ :=
  Complex.exp '' B

/-- The exponential field `ℚ({e^β : β ∈ B}) ⊆ ℂ`. -/
def expField (B : Set ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (expBasis B)

private lemma algebraicIndepOn_range_of_algebraicIndependent {ι : Type*} {f : ι → ℂ}
    (hf : AlgebraicIndependent ℚ f) :
    AlgebraicIndepOn ℚ id (Set.range f) := by
  have heq : Subtype.val ∘ Equiv.ofInjective f hf.injective = f := by
    ext i
    rfl
  exact (algebraicIndependent_equiv' (Equiv.ofInjective f hf.injective) heq).mp hf

theorem algebraicIndepOn_oddZetaBasis (hOAI : OAI.AlgebraicIndependentPiOddZeta) :
    AlgebraicIndepOn ℚ id oddZetaBasis := by
  let f : Option ℕ → ℂ := fun
    | none => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3)
  have hf : AlgebraicIndependent ℚ f :=
    hOAI.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have hrange : Set.range f = oddZetaBasis := by
    ext z
    simp only [Set.mem_range, oddZetaBasis, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => left; rfl
      | some n => right; exact ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some n, rfl⟩
  rw [← hrange]
  exact algebraicIndepOn_range_of_algebraicIndependent hf

theorem algebraicIndepOn_primeLogBasis (hOAI : OAI.AlgebraicIndependentPiPrimeLogs) :
    AlgebraicIndepOn ℚ id primeLogBasis := by
  let f : Option Nat.Primes → ℂ := fun i =>
    Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))
  have hf : AlgebraicIndependent ℚ f :=
    hOAI.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have hrange : Set.range f = primeLogBasis := by
    ext z
    simp only [Set.mem_range, primeLogBasis, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => left; rfl
      | some p => right; exact ⟨p, rfl⟩
    · rintro (rfl | ⟨p, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some p, rfl⟩
  rw [← hrange]
  exact algebraicIndepOn_range_of_algebraicIndependent hf

private lemma trdeg_le_of_le {K L : IntermediateField ℚ ℂ} (hKL : K ≤ L) :
    Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L :=
  trdeg_le_of_injective (IntermediateField.inclusion hKL)
    (IntermediateField.inclusion_injective hKL)

private lemma trdeg_adjoin_eq_of_isAlgebraic (K : IntermediateField ℚ ℂ) (T : Set ℂ)
    (hT : ∀ w ∈ T, IsAlgebraic K w) :
    Algebra.trdeg ℚ ((IntermediateField.adjoin K T).restrictScalars ℚ) = Algebra.trdeg ℚ K := by
  let M : IntermediateField ℚ ℂ := (IntermediateField.adjoin K T).restrictScalars ℚ
  have hKM : K ≤ M := fun x hx =>
    IntermediateField.algebraMap_mem (IntermediateField.adjoin K T) ⟨x, hx⟩
  let _ : Algebra K M := (IntermediateField.inclusion hKM).toAlgebra
  have : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul ℚ K :=
    (faithfulSMul_iff_algebraMap_injective ℚ K).mpr (algebraMap ℚ K).injective
  have : FaithfulSMul K M :=
    (faithfulSMul_iff_algebraMap_injective K M).mpr (algebraMap K M).injective
  have halg : Algebra.IsAlgebraic K (IntermediateField.adjoin K T) :=
    IntermediateField.isAlgebraic_adjoin fun w hw => (hT w hw).isIntegral
  have halgM : Algebra.IsAlgebraic K M :=
    ⟨fun x => halg.isAlgebraic (⟨x.1, x.2⟩ : IntermediateField.adjoin K T)⟩
  have hsum := trdeg_add_eq ℚ ↥K (A := ↥M)
  rw [trdeg_eq_zero (R := K) (A := M), add_zero] at hsum
  exact hsum.symm

private lemma algebraicIndependent_of_schanuel (hS : OAI.SchanuelConjecture) {n : ℕ}
    (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) (y : Fin n → ℂ)
    (halg : ∀ w ∈ Set.range z ∪ Set.range (Complex.exp ∘ z),
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) w) :
    AlgebraicIndependent ℚ y := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range y)
  let T : Set ℂ := Set.range z ∪ Set.range (Complex.exp ∘ z)
  let Kz : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ T
  let M : IntermediateField ℚ ℂ := (IntermediateField.adjoin K T).restrictScalars ℚ
  have hKzM : Kz ≤ M := IntermediateField.adjoin_le_iff.mpr fun _ hw =>
    IntermediateField.subset_adjoin K T hw
  have hcard : (n : Cardinal) ≤ Algebra.trdeg ℚ K := by
    calc (n : Cardinal) ≤ Algebra.trdeg ℚ Kz := hS n z hz
      _ ≤ Algebra.trdeg ℚ M := trdeg_le_of_le hKzM
      _ = Algebra.trdeg ℚ K := trdeg_adjoin_eq_of_isAlgebraic K T halg
  let y' : Fin n → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ (Set.range y) ⟨i, rfl⟩⟩
  let A₀ : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range y')
  have hmap : A₀.map K.val = Algebra.adjoin ℚ (Set.range y) := by
    rw [AlgHom.map_adjoin]
    congr 1
    ext x
    simp [y']
  have halgK : Algebra.IsAlgebraic A₀ K := by
    refine ⟨fun x => ?_⟩
    have hxmem : (x : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range y) := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hxmem
    obtain ⟨r, hr, s, hs, hxeq⟩ := hxmem
    by_cases hs0 : s = 0
    · have hx0 : x = 0 := Subtype.ext (by simp [hxeq, hs0])
      rw [hx0]
      exact isAlgebraic_zero
    · rw [← hmap, Subalgebra.mem_map] at hr hs
      obtain ⟨r', hr', rfl⟩ := hr
      obtain ⟨s', hs', hseq⟩ := hs
      have hs'0 : (⟨s', hs'⟩ : A₀) ≠ 0 := by
        intro h0
        apply hs0
        have := congrArg (fun a : A₀ => (a.1 : ℂ)) h0
        simpa [show (s' : ℂ) = s from hseq] using this
      have hmul : (⟨s', hs'⟩ : A₀) • x = r' := by
        apply Subtype.ext
        change (s' : ℂ) * (x : ℂ) = (r' : ℂ)
        have hs1 : (s' : ℂ) = s := hseq
        have hr1 : (r' : ℂ) = K.val r' := rfl
        rw [hs1, hxeq, mul_div_cancel₀ _ hs0, hr1]
      refine ⟨Polynomial.C ⟨s', hs'⟩ * Polynomial.X - Polynomial.C ⟨r', hr'⟩, ?_, ?_⟩
      · intro h0
        have := congrArg (fun p : Polynomial A₀ => p.coeff 1) h0
        simp [hs'0] at this
      · simp [Algebra.smul_def] at hmul ⊢
        rw [sub_eq_zero]
        exact hmul
  have htb : IsTranscendenceBasis ℚ y' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y'
      (by simpa using hcard)
  exact htb.1.map' (f := K.val) K.val.injective

theorem algebraicIndepOn_expBasis (hS : OAI.SchanuelConjecture)
    {B : Set ℂ} (hB_lin : LinearIndepOn ℚ id B) (hB_alg : ∀ β ∈ B, IsAlgebraic ℚ β) :
    AlgebraicIndepOn ℚ id (expBasis B) := by
  refine algebraicIndependent_of_finite (expBasis B) fun t ht_sub ht_fin => ?_
  let : Fintype t := ht_fin.fintype
  have hβ : ∀ w : t, ∃ β ∈ B, Complex.exp β = w.1 := fun w => ht_sub w.2
  choose β₀ hβ₀_mem hβ₀_exp using hβ
  have hβ₀_inj : Function.Injective β₀ := by
    intro w₁ w₂ h
    apply Subtype.ext
    rw [← hβ₀_exp w₁, ← hβ₀_exp w₂, h]
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  let z : Fin (Fintype.card t) → ℂ := β₀ ∘ e
  have hz_lin : LinearIndependent ℚ z := by
    have hcomp : LinearIndepOn ℚ id B := hB_lin
    have he_inj : Function.Injective (fun i => (⟨z i, hβ₀_mem (e i)⟩ : B)) := by
      intro i j hij
      apply e.injective
      apply hβ₀_inj
      exact congrArg Subtype.val hij
    exact hcomp.comp (fun i => ⟨z i, hβ₀_mem (e i)⟩) he_inj
  have hz_alg : ∀ i, IsAlgebraic ℚ (z i) := fun i => hB_alg (z i) (hβ₀_mem (e i))
  have hy_ind : AlgebraicIndependent ℚ (Complex.exp ∘ z) := by
    refine algebraicIndependent_of_schanuel hS z hz_lin (Complex.exp ∘ z) ?_
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hz_alg i).tower_top _
    · exact isAlgebraic_algebraMap
        (⟨Complex.exp (z i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range (Complex.exp ∘ z)))
  have hcomp_eq : (Subtype.val : t → ℂ) ∘ e = Complex.exp ∘ z := by
    ext i
    exact (hβ₀_exp (e i)).symm
  exact (algebraicIndependent_equiv' e hcomp_eq).mp hy_ind

end TranscendentalBases

/-! ## 8. Headline Uniform Finiteness Theorems -/

section UniformFiniteness

open Alpoge.UniformBombieriLang.UniformBounds.GeneralPosition

private theorem fermat_uniform_bound_of_algIndepOn
    (hUBL : Alpoge.UniformBombieriLangCount)
    {t : Set ℂ} (ht : AlgebraicIndepOn ℚ id t)
    {n d : ℕ} (hn : 4 ≤ n)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) ℂ)
    (hK : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d) :
    let σ := max n d
    (points (K : Set ℂ) (fermatCurve n)).Finite ∧
      (points (K : Set ℂ) (fermatCurve n)).encard ≤ ack 23 (σ + 1) := by
  intro σ
  have h2σ : 2 ≤ σ := by omega
  have hnσ : n ≤ σ := le_max_left n d
  have hdσ : (d : Cardinal) ≤ (σ : Cardinal) := Nat.cast_le.mpr (le_max_right n d)
  have hcount : (points (K : Set ℂ) (fermatCurve n)).encard ≤ ack 23 (σ + 1) :=
    hUBL ℂ σ 2 h2σ t ht K (hK.trans hdσ) (fermatCurve n) (fermatCurve_cutOutInWeight hnσ)
      (fermatCurve_generalType hn)
  have hfin : (points (K : Set ℂ) (fermatCurve n)).Finite := by
    rw [← Set.encard_lt_top_iff]
    exact lt_of_le_of_lt hcount (WithTop.coe_lt_top _)
  exact ⟨hfin, hcount⟩

private theorem hyperelliptic_uniform_bound_of_algIndepOn
    (hUBL : Alpoge.UniformBombieriLangCount)
    {t : Set ℂ} (ht : AlgebraicIndepOn ℚ id t)
    {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree) (hf_sq : Squarefree f)
    {d : ℕ} (K : IntermediateField (IntermediateField.adjoin ℚ t) ℂ)
    (hK : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d) :
    let σ := max f.natDegree d
    (points (K : Set ℂ) (hyperellipticCurve f)).Finite ∧
      (points (K : Set ℂ) (hyperellipticCurve f)).encard ≤ ack 23 (σ + 1) := by
  intro σ
  have h2σ : 2 ≤ σ := by omega
  have hfdσ : f.natDegree ≤ σ := le_max_left f.natDegree d
  have hdσ : (d : Cardinal) ≤ (σ : Cardinal) := Nat.cast_le.mpr (le_max_right f.natDegree d)
  have hcount : (points (K : Set ℂ) (hyperellipticCurve f)).encard ≤ ack 23 (σ + 1) :=
    hUBL ℂ σ 2 h2σ t ht K (hK.trans hdσ) (hyperellipticCurve f)
      (hyperellipticCurve_cutOutInWeight h2σ hfdσ) (hyperellipticCurve_generalType hf_deg hf_sq)
  have hfin : (points (K : Set ℂ) (hyperellipticCurve f)).Finite := by
    rw [← Set.encard_lt_top_iff]
    exact lt_of_le_of_lt hcount (WithTop.coe_lt_top _)
  exact ⟨hfin, hcount⟩

/-- **Uniform Finiteness for Fermat Curves over Infinite-Transcendence-Degree Odd-Zeta Fields:**
Assuming `Alpoge.UniformBombieriLangCount` and `OAI.AlgebraicIndependentPiOddZeta`, for every
degree-`≤ d` extension `K` of `ℚ(π, ζ(3), ζ(5), …)` and every `n ≥ 4`, the `K`-rational points
on `x^n + y^n = 1` are finite and uniformly bounded by `ack 23 (max n d + 1)`. -/
theorem fermat_uniform_bound_oddZeta_field
    (hUBL : Alpoge.UniformBombieriLangCount)
    (hOAI : OAI.AlgebraicIndependentPiOddZeta)
    {n d : ℕ} (hn : 4 ≤ n)
    (K : IntermediateField oddZetaField ℂ)
    (hK : Module.rank oddZetaField K ≤ d) :
    let σ := max n d
    (points (K : Set ℂ) (fermatCurve n)).Finite ∧
      (points (K : Set ℂ) (fermatCurve n)).encard ≤ ack 23 (σ + 1) :=
  fermat_uniform_bound_of_algIndepOn hUBL (algebraicIndepOn_oddZetaBasis hOAI) hn K hK

/-- **Uniform Finiteness for Hyperelliptic Curves over Infinite-Transcendence-Degree Odd-Zeta Fields:**
Assuming `Alpoge.UniformBombieriLangCount` and `OAI.AlgebraicIndependentPiOddZeta`, for every
degree-`≤ d` extension `K` of `ℚ(π, ζ(3), ζ(5), …)` and every squarefree `f ∈ ℂ[X]` of degree `≥ 5`,
the `K`-rational points on `y^2 = f(x)` are finite and uniformly bounded by
`ack 23 (max f.natDegree d + 1)` (independent of the coefficients of `f`). -/
theorem hyperelliptic_uniform_bound_oddZeta_field
    (hUBL : Alpoge.UniformBombieriLangCount)
    (hOAI : OAI.AlgebraicIndependentPiOddZeta)
    {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree) (hf_sq : Squarefree f)
    {d : ℕ} (K : IntermediateField oddZetaField ℂ)
    (hK : Module.rank oddZetaField K ≤ d) :
    let σ := max f.natDegree d
    (points (K : Set ℂ) (hyperellipticCurve f)).Finite ∧
      (points (K : Set ℂ) (hyperellipticCurve f)).encard ≤ ack 23 (σ + 1) :=
  hyperelliptic_uniform_bound_of_algIndepOn hUBL (algebraicIndepOn_oddZetaBasis hOAI)
    hf_deg hf_sq K hK

/-- **Uniform Finiteness for Fermat Curves over Infinite-Transcendence-Degree Prime-Log Fields:**
Assuming `Alpoge.UniformBombieriLangCount` and `OAI.AlgebraicIndependentPiPrimeLogs`, for every
degree-`≤ d` extension `K` of `ℚ(π, log 2, log 3, log 5, …)` and every `n ≥ 4`, the `K`-rational
points on `x^n + y^n = 1` are finite and uniformly bounded by `ack 23 (max n d + 1)`. -/
theorem fermat_uniform_bound_primeLog_field
    (hUBL : Alpoge.UniformBombieriLangCount)
    (hOAI : OAI.AlgebraicIndependentPiPrimeLogs)
    {n d : ℕ} (hn : 4 ≤ n)
    (K : IntermediateField primeLogField ℂ)
    (hK : Module.rank primeLogField K ≤ d) :
    let σ := max n d
    (points (K : Set ℂ) (fermatCurve n)).Finite ∧
      (points (K : Set ℂ) (fermatCurve n)).encard ≤ ack 23 (σ + 1) :=
  fermat_uniform_bound_of_algIndepOn hUBL (algebraicIndepOn_primeLogBasis hOAI) hn K hK

/-- **Uniform Finiteness for Hyperelliptic Curves over Infinite-Transcendence-Degree Prime-Log Fields:**
Assuming `Alpoge.UniformBombieriLangCount` and `OAI.AlgebraicIndependentPiPrimeLogs`, for every
degree-`≤ d` extension `K` of `ℚ(π, log 2, log 3, log 5, …)` and every squarefree `f ∈ ℂ[X]` of
degree `≥ 5`, the `K`-rational points on `y^2 = f(x)` are finite and uniformly bounded by
`ack 23 (max f.natDegree d + 1)`. -/
theorem hyperelliptic_uniform_bound_primeLog_field
    (hUBL : Alpoge.UniformBombieriLangCount)
    (hOAI : OAI.AlgebraicIndependentPiPrimeLogs)
    {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree) (hf_sq : Squarefree f)
    {d : ℕ} (K : IntermediateField primeLogField ℂ)
    (hK : Module.rank primeLogField K ≤ d) :
    let σ := max f.natDegree d
    (points (K : Set ℂ) (hyperellipticCurve f)).Finite ∧
      (points (K : Set ℂ) (hyperellipticCurve f)).encard ≤ ack 23 (σ + 1) :=
  hyperelliptic_uniform_bound_of_algIndepOn hUBL (algebraicIndepOn_primeLogBasis hOAI)
    hf_deg hf_sq K hK

/-- **Uniform Finiteness for Fermat Curves over Exponential Fields `ℚ({e^β : β ∈ B})`:**
Assuming `Alpoge.UniformBombieriLangCount` and `OAI.SchanuelConjecture`, for any `ℚ`-linearly
independent set `B ⊆ ℂ` of algebraic numbers, every degree-`≤ d` extension `K` of `ℚ({e^β : β ∈ B})`,
and every `n ≥ 4`, the `K`-rational points on `x^n + y^n = 1` are finite and uniformly bounded
by `ack 23 (max n d + 1)`. -/
theorem fermat_uniform_bound_exp_field
    (hUBL : Alpoge.UniformBombieriLangCount)
    (hS : OAI.SchanuelConjecture)
    {B : Set ℂ} (hB_lin : LinearIndepOn ℚ id B) (hB_alg : ∀ β ∈ B, IsAlgebraic ℚ β)
    {n d : ℕ} (hn : 4 ≤ n)
    (K : IntermediateField (expField B) ℂ)
    (hK : Module.rank (expField B) K ≤ d) :
    let σ := max n d
    (points (K : Set ℂ) (fermatCurve n)).Finite ∧
      (points (K : Set ℂ) (fermatCurve n)).encard ≤ ack 23 (σ + 1) :=
  fermat_uniform_bound_of_algIndepOn hUBL (algebraicIndepOn_expBasis hS hB_lin hB_alg) hn K hK

/-- **Uniform Finiteness for Hyperelliptic Curves over Exponential Fields `ℚ({e^β : β ∈ B})`:**
Assuming `Alpoge.UniformBombieriLangCount` and `OAI.SchanuelConjecture`, for any `ℚ`-linearly
independent set `B ⊆ ℂ` of algebraic numbers, every degree-`≤ d` extension `K` of `ℚ({e^β : β ∈ B})`,
and every squarefree `f ∈ ℂ[X]` of degree `≥ 5`, the `K`-rational points on `y^2 = f(x)` are
finite and uniformly bounded by `ack 23 (max f.natDegree d + 1)`. -/
theorem hyperelliptic_uniform_bound_exp_field
    (hUBL : Alpoge.UniformBombieriLangCount)
    (hS : OAI.SchanuelConjecture)
    {B : Set ℂ} (hB_lin : LinearIndepOn ℚ id B) (hB_alg : ∀ β ∈ B, IsAlgebraic ℚ β)
    {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree) (hf_sq : Squarefree f)
    {d : ℕ} (K : IntermediateField (expField B) ℂ)
    (hK : Module.rank (expField B) K ≤ d) :
    let σ := max f.natDegree d
    (points (K : Set ℂ) (hyperellipticCurve f)).Finite ∧
      (points (K : Set ℂ) (hyperellipticCurve f)).encard ≤ ack 23 (σ + 1) :=
  hyperelliptic_uniform_bound_of_algIndepOn hUBL (algebraicIndepOn_expBasis hS hB_lin hB_alg)
    hf_deg hf_sq K hK

end UniformFiniteness

end TensorConsequences.TranscendentalFieldCurves
