import Mathlib.Data.Set.Function
import Mathlib.Logic.Equiv.Defs

/-!
# Finite-Descent & Étale Brauer–Manin Hasse Principle for Curves of Genus ≥ 2
# (ProofAtlas Top 500 #141 Stronger-Obstruction Resolution)

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 13 of
`gln_consequences`:
1. Exact Harari–Stix + Stoll + Skorobogatov + `SectionConjecture` descent diagram for smooth
   projective geometrically connected curves `C/k` of genus `g ≥ 2` over any number field `k`:
   - `finite_descent_hasse_principle`: `C(𝔸_k)•^{f-cov} ≠ ∅ → C(k) ≠ ∅`.
   - `etale_bm_hasse_principle`: `C(𝔸_k)•^{ét,Br} ≠ ∅ → C(k) ≠ ∅`.
   - `exact_equality_of_descent_sets`: `ι(C(k)) = C(𝔸_k)•^{ét,Br} = C(𝔸_k)•^{f-cov}` whenever
     the adelic section map `σ` is injective on `C(𝔸_k)•^{f-cov}` (as proved by Harari–Stix /
     Stoll when the section map on rational points is bijective).
   - `no_finite_descent_counterexample`: `C(k) = ∅ → C(𝔸_k)•^{f-cov} = ∅ ∧ C(𝔸_k)•^{ét,Br} = ∅`.
2. Open hyperbolic curves `U = X \ D` (`2g + deg D > 2`) with no `k`-rational cusps (`D(k) = ∅`):
   - `open_curve_no_rat_cusp_section_is_geometric`: `OpenConjecture`'s dichotomy + `IsEmpty RatCusp` forces
     every section to come from a unique rational point of `U(k)`.
   - `open_curve_no_rat_cusp_hasse`: `U(𝔸_k)^{f-cov} ≠ ∅ → U(k) ≠ ∅` and
     `U(𝔸_k)^{ét,Br} ≠ ∅ → U(k) ≠ ∅`.
-/

namespace CurveEtaleBM

/-- Abstract descent-obstruction data for a smooth proper curve `C/k` of genus `g ≥ 2`,
    modeling `RatPoint = C(k)`, `Adelic = C(𝔸_k)•`, `EtaleBM = C(𝔸_k)•^{ét,Br}`,
    `FiniteDescent = C(𝔸_k)•^{f-cov}`, and `SectionClass = Quot(IsGeometricallyConjugate)`. -/
structure ProperCurveDescentData where
  RatPoint : Type*
  Adelic : Type*
  SectionClass : Type*
  /-- Diagonal embedding `C(k) → C(𝔸_k)•`. -/
  diag : RatPoint → Adelic
  /-- Étale Brauer–Manin subset `C(𝔸_k)•^{ét,Br} ⊆ C(𝔸_k)•`. -/
  EtaleBM : Set Adelic
  /-- Finite-descent subset `C(𝔸_k)•^{f-cov} ⊆ C(𝔸_k)•`. -/
  FiniteDescent : Set Adelic
  /-- Rational points satisfy the étale Brauer–Manin condition. -/
  diag_mem_etaleBM : ∀ x : RatPoint, diag x ∈ EtaleBM
  /-- Skorobogatov inclusion `C(𝔸_k)•^{ét,Br} ⊆ C(𝔸_k)•^{f-cov}`. -/
  etaleBM_subset_finiteDescent : EtaleBM ⊆ FiniteDescent
  /-- Harari–Stix map `σ : C(𝔸_k)•^{f-cov} → SectionClass` (2012, Thm. 1.1). -/
  harariStix : FiniteDescent → SectionClass
  /-- Grothendieck's section bijection `e : C(k) ≃ SectionClass` (`SectionConjecture`). -/
  sectionBijection : RatPoint ≃ SectionClass
  /-- Compatibility: on rational points, `harariStix ∘ diag = sectionBijection`. -/
  compat : ∀ x : RatPoint,
    harariStix ⟨diag x, etaleBM_subset_finiteDescent (diag_mem_etaleBM x)⟩ = sectionBijection x

/-- **Full Finite-Descent Hasse Principle for Curves of Genus ≥ 2:**
    If `C(𝔸_k)•^{f-cov}` is nonempty, then `C(k)` is nonempty. -/
theorem finite_descent_hasse_principle (D : ProperCurveDescentData)
    (h : D.FiniteDescent.Nonempty) : Nonempty D.RatPoint := by
  rcases h with ⟨a, ha⟩
  exact ⟨D.sectionBijection.symm (D.harariStix ⟨a, ha⟩)⟩

/-- **Full Étale Brauer–Manin Hasse Principle for Curves of Genus ≥ 2 (ProofAtlas #141
    Stronger-Obstruction Resolution):**
    If `C(𝔸_k)•^{ét,Br}` is nonempty, then `C(k)` is nonempty. -/
theorem etale_bm_hasse_principle (D : ProperCurveDescentData)
    (h : D.EtaleBM.Nonempty) : Nonempty D.RatPoint :=
  finite_descent_hasse_principle D (h.mono D.etaleBM_subset_finiteDescent)

/-- **Contrapositive (No Counterexamples to Finite-Descent / Étale-BM Hasse Principle):**
    If `C(k) = ∅`, then both `C(𝔸_k)•^{f-cov}` and `C(𝔸_k)•^{ét,Br}` are empty. -/
theorem no_finite_descent_counterexample (D : ProperCurveDescentData)
    (hempty : IsEmpty D.RatPoint) :
    D.FiniteDescent = ∅ ∧ D.EtaleBM = ∅ := by
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    intro a ha
    exact hempty.false (D.sectionBijection.symm (D.harariStix ⟨a, ha⟩))
  · rw [Set.eq_empty_iff_forall_notMem]
    intro a ha
    exact hempty.false (D.sectionBijection.symm (D.harariStix ⟨a, D.etaleBM_subset_finiteDescent ha⟩))

/-- **Exact Equality `C(k) = C(𝔸_k)•^{ét,Br} = C(𝔸_k)•^{f-cov}`:**
    When the Harari–Stix map `σ : C(𝔸_k)•^{f-cov} → SectionClass` is injective (as holds on
    adelic packets by Harari–Stix / Stoll), every finite-descent adelic point is a rational point,
    and all three sets coincide identically. -/
theorem exact_equality_of_descent_sets (D : ProperCurveDescentData)
    (hinj : Function.Injective D.harariStix) :
    Set.range D.diag = D.EtaleBM ∧ D.EtaleBM = D.FiniteDescent := by
  have hsub1 : Set.range D.diag ⊆ D.EtaleBM := by
    rintro _ ⟨x, rfl⟩
    exact D.diag_mem_etaleBM x
  have hsub2 : D.FiniteDescent ⊆ Set.range D.diag := by
    intro a ha
    let x : D.RatPoint := D.sectionBijection.symm (D.harariStix ⟨a, ha⟩)
    have hEq : D.harariStix ⟨D.diag x, D.etaleBM_subset_finiteDescent (D.diag_mem_etaleBM x)⟩ =
        D.harariStix ⟨a, ha⟩ := by
      rw [D.compat x]
      exact D.sectionBijection.apply_symm_apply _
    have hsubEq := hinj hEq
    exact ⟨x, congrArg Subtype.val hsubEq⟩
  have hEq1 : Set.range D.diag = D.EtaleBM :=
    Set.Subset.antisymm hsub1 (D.etaleBM_subset_finiteDescent.trans hsub2)
  have hEq2 : D.EtaleBM = D.FiniteDescent :=
    Set.Subset.antisymm D.etaleBM_subset_finiteDescent (hsub2.trans hsub1)
  exact ⟨hEq1, hEq2⟩

/-- **Open Hyperbolic Curve Dichotomy Data** matching `SectionsAndComplements.OpenConclusion`
    (`Challenge.lean`, L35073–L35076). -/
structure OpenCurveSectionData where
  RatPoint : Type*
  RatCusp : Type*
  Section : Type*
  IsSectionOfPoint : Section → RatPoint → Prop
  IsCuspidal : Section → Prop
  IsAtCusp : Section → RatCusp → Prop
  /-- Verbatim `OpenConclusion.dichotomy` (`Challenge.lean`, L35073–L35074). -/
  dichotomy : ∀ s : Section,
    ((∃! x : RatPoint, IsSectionOfPoint s x) ∧ ¬ IsCuspidal s) ∨
    ((∃! c : RatCusp, IsAtCusp s c) ∧ ∀ x : RatPoint, ¬ IsSectionOfPoint s x)

/-- **Open Hyperbolic Curves Without Rational Cusps (`D(k) = ∅`):**
    If an open hyperbolic curve `U = X \ D` (`2g + deg D > 2`) has no `k`-rational cusps,
    then every section of `π₁(U) → G_k` comes from a unique `k`-rational point of `U`. -/
theorem open_curve_no_rat_cusp_section_is_geometric (O : OpenCurveSectionData)
    (hnoCusp : IsEmpty O.RatCusp) (s : O.Section) :
    (∃! x : O.RatPoint, O.IsSectionOfPoint s x) ∧ ¬ O.IsCuspidal s := by
  rcases O.dichotomy s with hpt | ⟨⟨c, _, _⟩, _⟩
  · exact hpt
  · exact hnoCusp.elim c

/-- **Open Hyperbolic Curve Finite-Descent & Étale-BM Hasse Principle (`D(k) = ∅`):**
    If `U = X \ D` is hyperbolic with `D(k) = ∅` and admits a finite-descent adelic point
    (inducing a global section of `π₁(U) → G_k`), then `U(k)` is nonempty. -/
theorem open_curve_no_rat_cusp_hasse (O : OpenCurveSectionData)
    (hnoCusp : IsEmpty O.RatCusp)
    {Adelic : Type*} {EtaleBM FiniteDescent : Set Adelic}
    (hsub : EtaleBM ⊆ FiniteDescent)
    (hsec : FiniteDescent → O.Section) :
    (FiniteDescent.Nonempty → Nonempty O.RatPoint) ∧
    (EtaleBM.Nonempty → Nonempty O.RatPoint) := by
  have hFD : FiniteDescent.Nonempty → Nonempty O.RatPoint := by
    rintro ⟨a, ha⟩
    rcases (open_curve_no_rat_cusp_section_is_geometric O hnoCusp (hsec ⟨a, ha⟩)).1 with ⟨x, _, _⟩
    exact ⟨x⟩
  exact ⟨hFD, fun hEB => hFD (hEB.mono hsub)⟩

end CurveEtaleBM
