import AlpogeStatements.UniformBombieriLang
import ComparatorChallenges.HoffmanBasis
import ComparatorChallenges.ComplexLogarithms
import ComparatorChallenges.Schanuel
import TensorConsequences.TranscendentalFieldCurves

/-!
# Bridge: `AlpogeStatements.UniformBombieriLang` + `ComparatorChallenges.{HoffmanBasis, ComplexLogarithms, Schanuel}` → `TranscendentalFieldCurves`

Verifies inside Lean 4's kernel that the verbatim `UniformBombieriLang.Statement` from
`Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92`, together with
`ComparatorChallenges.HoffmanBasis.algebraicIndependent_pi_oddZeta`,
`ComparatorChallenges.ComplexLogarithms.algebraicIndependent_pi_primeLogs`, and
`ComparatorChallenges.Schanuel.schanuel`, implies the uniform finiteness theorems for
Fermat and hyperelliptic curves over infinite-transcendence-degree odd-zeta, prime-log,
and exponential fields in `TensorConsequences.TranscendentalFieldCurves`.
-/

namespace Bridge.UniformBombieriLang

open TensorConsequences
open TranscendentalFieldCurves.Alpoge.UniformBombieriLang.UniformBounds.GeneralPosition

private lemma generalType_eq (k K : Type) [Field k] [Field K] [Algebra k K] :
    _root_.UniformBombieriLang.BirationalTypes.GeneralType k K ↔
      TranscendentalFieldCurves.Alpoge.UniformBombieriLang.BirationalTypes.GeneralType k K :=
  Iff.rfl

private lemma cutOutInWeight_eq {k : Type} [Field k] {N : ℕ} (δ : ℕ) (X : Set (Fin N → k)) :
    _root_.UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight δ X ↔
      CutOutInWeight δ X :=
  Iff.rfl

private lemma dominates_eq {k : Type} [Field k] {N : ℕ} (δ : ℕ) (X : Set (Fin N → k)) :
    _root_.UniformBombieriLang.UniformBounds.GeneralPosition.Dominates δ X ↔
      Dominates δ X :=
  Iff.rfl

private lemma closed_eq {k : Type} [Field k] {ι : Type} (U Z : Set (ι → k)) :
    _root_.UniformBombieriLang.DynamicalSetting.Closed U Z ↔
      TranscendentalFieldCurves.Alpoge.UniformBombieriLang.DynamicalSetting.Closed U Z :=
  Iff.rfl

private lemma irred_eq {k : Type} [Field k] {ι : Type} (U Z : Set (ι → k)) :
    _root_.UniformBombieriLang.DynamicalSetting.Irred U Z ↔
      TranscendentalFieldCurves.Alpoge.UniformBombieriLang.DynamicalSetting.Irred U Z :=
  Iff.rfl

private lemma points_eq {k : Type} {N : ℕ} (K : Set k) (X : Set (Fin N → k)) :
    _root_.UniformBombieriLang.UniformBounds.GeneralPosition.points K X = points K X :=
  rfl

/-- Kernel-checked bridge from `AlpogeStatements.UniformBombieriLang.Statement` to
`TensorConsequences.TranscendentalFieldCurves.Alpoge.UniformBombieriLangCount`. -/
theorem count_bridge :
    _root_.UniformBombieriLang.Statement →
      TranscendentalFieldCurves.Alpoge.UniformBombieriLangCount := by
  intro h k _ _ _ σ N hNσ t ht K hK X hX hGen
  exact h.2.2 k σ N hNσ t ht K hK X ((cutOutInWeight_eq σ X).mpr hX)
    (fun L _ _ ξ hξ => (generalType_eq k _).mp (hGen L ξ hξ))

/-- Kernel-checked bridge from `AlpogeStatements.UniformBombieriLang.Statement` to
`TensorConsequences.TranscendentalFieldCurves.Alpoge.UniformBombieriLang.Statement`. -/
theorem statement_bridge :
    _root_.UniformBombieriLang.Statement →
      TranscendentalFieldCurves.Alpoge.UniformBombieriLang.Statement := by
  intro h
  refine ⟨?_, ?_, count_bridge h⟩
  · intro k _ _ _ σ N hNσ t ht K hK X hX hDom
    rcases hDom with ⟨e, he⟩
    simpa only [points_eq] using
      h.1 k σ N hNσ t ht K hK X ((cutOutInWeight_eq σ X).mpr hX)
        ⟨e, (dominates_eq e X).mpr he⟩
  · intro k _ _ _ σ N hNσ t ht K hK X hX
    obtain ⟨𝒵, h𝒵_card, h𝒵_sub, h𝒵_prop⟩ :=
      h.2.1 k σ N hNσ t ht K hK X ((cutOutInWeight_eq σ X).mpr hX)
    refine ⟨𝒵, h𝒵_card, by simpa only [points_eq] using h𝒵_sub, fun Z hZ => ?_⟩
    obtain ⟨hIrr, hCut, hNoDom⟩ := h𝒵_prop Z hZ
    exact ⟨(irred_eq X Z).mp hIrr, (cutOutInWeight_eq _ Z).mp hCut,
      fun e he => hNoDom e ((dominates_eq e Z).mpr he)⟩

/-- Kernel-checked bridge from `ComparatorChallenges.HoffmanBasis.algebraicIndependent_pi_oddZeta`
to `TensorConsequences.TranscendentalFieldCurves.OAI.AlgebraicIndependentPiOddZeta`. -/
theorem algebraicIndependentPiOddZeta_bridge :
    TranscendentalFieldCurves.OAI.AlgebraicIndependentPiOddZeta :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

/-- Kernel-checked bridge from `ComparatorChallenges.ComplexLogarithms.algebraicIndependent_pi_primeLogs`
to `TensorConsequences.TranscendentalFieldCurves.OAI.AlgebraicIndependentPiPrimeLogs`. -/
theorem algebraicIndependentPiPrimeLogs_bridge :
    TranscendentalFieldCurves.OAI.AlgebraicIndependentPiPrimeLogs :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs

/-- Kernel-checked bridge from `ComparatorChallenges.Schanuel.schanuel` to
`TensorConsequences.TranscendentalFieldCurves.OAI.SchanuelConjecture`. -/
theorem schanuel_bridge :
    TranscendentalFieldCurves.OAI.SchanuelConjecture :=
  OAI.NumberTheory.Transcendence.schanuel

/-! ## Instantiated Headline Theorems -/

theorem verified_fermat_uniform_bound_oddZeta_field
    (hUBL : _root_.UniformBombieriLang.Statement)
    {n d : ℕ} (hn : 4 ≤ n)
    (K : IntermediateField TranscendentalFieldCurves.oddZetaField ℂ)
    (hK : Module.rank TranscendentalFieldCurves.oddZetaField K ≤ d) :
    let σ := max n d
    (points (K : Set ℂ) (TranscendentalFieldCurves.fermatCurve n)).Finite ∧
      (points (K : Set ℂ) (TranscendentalFieldCurves.fermatCurve n)).encard ≤ ack 23 (σ + 1) :=
  TranscendentalFieldCurves.fermat_uniform_bound_oddZeta_field
    (count_bridge hUBL) algebraicIndependentPiOddZeta_bridge hn K hK

theorem verified_hyperelliptic_uniform_bound_oddZeta_field
    (hUBL : _root_.UniformBombieriLang.Statement)
    {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree) (hf_sq : Squarefree f)
    {d : ℕ} (K : IntermediateField TranscendentalFieldCurves.oddZetaField ℂ)
    (hK : Module.rank TranscendentalFieldCurves.oddZetaField K ≤ d) :
    let σ := max f.natDegree d
    (points (K : Set ℂ) (TranscendentalFieldCurves.hyperellipticCurve f)).Finite ∧
      (points (K : Set ℂ) (TranscendentalFieldCurves.hyperellipticCurve f)).encard ≤
        ack 23 (σ + 1) :=
  TranscendentalFieldCurves.hyperelliptic_uniform_bound_oddZeta_field
    (count_bridge hUBL) algebraicIndependentPiOddZeta_bridge hf_deg hf_sq K hK

theorem verified_fermat_uniform_bound_primeLog_field
    (hUBL : _root_.UniformBombieriLang.Statement)
    {n d : ℕ} (hn : 4 ≤ n)
    (K : IntermediateField TranscendentalFieldCurves.primeLogField ℂ)
    (hK : Module.rank TranscendentalFieldCurves.primeLogField K ≤ d) :
    let σ := max n d
    (points (K : Set ℂ) (TranscendentalFieldCurves.fermatCurve n)).Finite ∧
      (points (K : Set ℂ) (TranscendentalFieldCurves.fermatCurve n)).encard ≤ ack 23 (σ + 1) :=
  TranscendentalFieldCurves.fermat_uniform_bound_primeLog_field
    (count_bridge hUBL) algebraicIndependentPiPrimeLogs_bridge hn K hK

theorem verified_hyperelliptic_uniform_bound_primeLog_field
    (hUBL : _root_.UniformBombieriLang.Statement)
    {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree) (hf_sq : Squarefree f)
    {d : ℕ} (K : IntermediateField TranscendentalFieldCurves.primeLogField ℂ)
    (hK : Module.rank TranscendentalFieldCurves.primeLogField K ≤ d) :
    let σ := max f.natDegree d
    (points (K : Set ℂ) (TranscendentalFieldCurves.hyperellipticCurve f)).Finite ∧
      (points (K : Set ℂ) (TranscendentalFieldCurves.hyperellipticCurve f)).encard ≤
        ack 23 (σ + 1) :=
  TranscendentalFieldCurves.hyperelliptic_uniform_bound_primeLog_field
    (count_bridge hUBL) algebraicIndependentPiPrimeLogs_bridge hf_deg hf_sq K hK

theorem verified_fermat_uniform_bound_exp_field
    (hUBL : _root_.UniformBombieriLang.Statement)
    {B : Set ℂ} (hB_lin : LinearIndepOn ℚ id B) (hB_alg : ∀ β ∈ B, IsAlgebraic ℚ β)
    {n d : ℕ} (hn : 4 ≤ n)
    (K : IntermediateField (TranscendentalFieldCurves.expField B) ℂ)
    (hK : Module.rank (TranscendentalFieldCurves.expField B) K ≤ d) :
    let σ := max n d
    (points (K : Set ℂ) (TranscendentalFieldCurves.fermatCurve n)).Finite ∧
      (points (K : Set ℂ) (TranscendentalFieldCurves.fermatCurve n)).encard ≤ ack 23 (σ + 1) :=
  TranscendentalFieldCurves.fermat_uniform_bound_exp_field
    (count_bridge hUBL) schanuel_bridge hB_lin hB_alg hn K hK

theorem verified_hyperelliptic_uniform_bound_exp_field
    (hUBL : _root_.UniformBombieriLang.Statement)
    {B : Set ℂ} (hB_lin : LinearIndepOn ℚ id B) (hB_alg : ∀ β ∈ B, IsAlgebraic ℚ β)
    {f : Polynomial ℂ} (hf_deg : 5 ≤ f.natDegree) (hf_sq : Squarefree f)
    {d : ℕ} (K : IntermediateField (TranscendentalFieldCurves.expField B) ℂ)
    (hK : Module.rank (TranscendentalFieldCurves.expField B) K ≤ d) :
    let σ := max f.natDegree d
    (points (K : Set ℂ) (TranscendentalFieldCurves.hyperellipticCurve f)).Finite ∧
      (points (K : Set ℂ) (TranscendentalFieldCurves.hyperellipticCurve f)).encard ≤
        ack 23 (σ + 1) :=
  TranscendentalFieldCurves.hyperelliptic_uniform_bound_exp_field
    (count_bridge hUBL) schanuel_bridge hB_lin hB_alg hf_deg hf_sq K hK

end Bridge.UniformBombieriLang
