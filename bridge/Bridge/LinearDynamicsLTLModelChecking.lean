import AlpogeStatements.SkolemProblem
import TensorConsequences.LinearDynamicsLTLModelChecking

/-!
# Bridge: `AlpogeStatements.SkolemProblem` → `LinearDynamicsLTLModelChecking`

Verifies inside Lean 4's kernel that the verbatim `SkolemProblem.Statement` from
`Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92` implies
`TensorConsequences.EffectiveDynamicalMordellLang.Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet`,
and instantiates all headline lasso, LTL, and Büchi ω-regular model-checking decidability
theorems in `TensorConsequences.LinearDynamicsLTLModelChecking`.
-/

namespace Bridge.LinearDynamicsLTLModelChecking

open TensorConsequences
open TensorConsequences.EffectiveDynamicalMordellLang
open TensorConsequences.LinearDynamicsLTLModelChecking

/-- Kernel-checked bridge from `AlpogeStatements.SkolemProblem.Statement` to
`EffectiveDynamicalMordellLang.Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet`. -/
theorem skolemZeroSet_bridge :
    _root_.SkolemProblem.Statement →
      EffectiveDynamicalMordellLang.Alpoge.SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet :=
  fun h => h.2.1

/-! ## Instantiated Headline Theorems -/

theorem verified_orbitTrace_lasso_computable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ∃ compile : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) →
        List (List Bool) × List (List Bool),
      Computable compile ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (ps : List (ConstructibleFormula n)),
        let (u, v) := compile (Mc, xc, ps)
        v ≠ [] ∧ ∀ k : ℕ, lassoWord u v k = orbitTrace Mc.toMatrix xc.toVec ps k :=
  orbitTrace_lasso_computable n (skolemZeroSet_bridge hSkolem)

theorem verified_ltlModelChecking_decidable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × LTLFormula =>
      p.2.2.2.Holds (orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1) 0 :=
  ltlModelChecking_decidable n (skolemZeroSet_bridge hSkolem)

theorem verified_decideLTL_computable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ∃ decideLTL : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × LTLFormula → Bool,
      Computable decideLTL ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (ps : List (ConstructibleFormula n)) (φ : LTLFormula),
        decideLTL (Mc, xc, ps, φ) = true ↔ φ.Holds (orbitTrace Mc.toMatrix xc.toVec ps) 0 :=
  decideLTL_computable n (skolemZeroSet_bridge hSkolem)

theorem verified_buchiModelChecking_decidable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ComputablePred fun p : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × BuchiAutomaton =>
      p.2.2.2.Accepts (orbitTrace p.1.toMatrix p.2.1.toVec p.2.2.1) :=
  buchiModelChecking_decidable n (skolemZeroSet_bridge hSkolem)

theorem verified_decideBuchi_computable
    (hSkolem : _root_.SkolemProblem.Statement) (n : ℕ) :
    ∃ decideBuchi : RatMatCode n × RatVecCode n × List (ConstructibleFormula n) × BuchiAutomaton → Bool,
      Computable decideBuchi ∧
      ∀ (Mc : RatMatCode n) (xc : RatVecCode n) (ps : List (ConstructibleFormula n))
        (A : BuchiAutomaton),
        decideBuchi (Mc, xc, ps, A) = true ↔ A.Accepts (orbitTrace Mc.toMatrix xc.toVec ps) :=
  decideBuchi_computable n (skolemZeroSet_bridge hSkolem)

end Bridge.LinearDynamicsLTLModelChecking
