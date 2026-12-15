import AlpogeStatements.EffectiveRidout
import TensorConsequences.EffectiveDigitalComplexity

/-!
# Bridge: `AlpogeStatements.EffectiveRidout` → `EffectiveDigitalComplexity`

Verifies inside Lean 4's kernel that the verbatim `EffectiveRidout.Statement` from
`Deicyde/alpoge-dec14@e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92` implies
`Alpoge.EffectiveRidout.Statement` in `TensorConsequences.EffectiveDigitalComplexity`,
and instantiates its headline theorems.
-/

namespace Bridge.EffectiveRidout

open TensorConsequences

theorem effectiveRidout_bridge :
    _root_.EffectiveRidout.Statement → Alpoge.EffectiveRidout.Statement := by
  intro h d t hd f hf_deg hf_irr α hα S hS x y hx hy hcop hlog
  exact h d t hd f hf_deg hf_irr α hα S hS x y hx hy hcop hlog

/-! ## Instantiated Headline Theorems -/

theorem verified_effective_ridout_noncoprime_or_small
    (hR : _root_.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (t : ℕ)
    (x : ℤ) (hx : x ≠ 0) (y : ℕ) (hy : 0 < y) :
    let g : ℕ := Nat.gcd x.natAbs y
    let x' : ℤ := x / (g : ℤ)
    let y' : ℕ := y / g
    (EffectiveDigitalComplexity.ridoutLogThreshold f S t ≤ Real.log (y' : ℝ) ∧
      (y' : ℝ) ^ (-2 - (1 / ((t : ℝ) + 1))) <
        |α - (x : ℝ) / (y : ℝ)| *
          ∏ l ∈ S, ((padicNorm l (x' : ℚ) * padicNorm l (y' : ℚ) : ℚ) : ℝ)) ∨
    ((y' : ℝ) < EffectiveDigitalComplexity.ridoutY0 f S t ∧
      EffectiveDigitalComplexity.liouvilleConst f /
        (EffectiveDigitalComplexity.ridoutY0 f S t) ^ f.natDegree <
        |α - (x : ℝ) / (y : ℝ)|) :=
  EffectiveDigitalComplexity.effective_ridout_noncoprime_or_small
    (effectiveRidout_bridge hR) f hf_deg hf_irr α hα S hS t x hx y hy

theorem verified_effective_mahler_ridout
    (hR : _root_.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (t p q : ℕ) (hq : 1 ≤ q) (hpq : q < p) (hcop : Nat.Coprime p q) :
    ∀ n : ℕ, EffectiveDigitalComplexity.mahlerRidoutBound f p q t ≤ n → ∀ m : ℤ,
      (p : ℝ) ^ (-(n : ℝ) / ((t : ℝ) + 1)) < |α * ((p : ℝ) / (q : ℝ)) ^ n - (m : ℝ)| :=
  EffectiveDigitalComplexity.effective_mahler_ridout
    (effectiveRidout_bridge hR) f hf_deg hf_irr α hα t p q hq hpq hcop

theorem verified_effective_block_repetition_obstruction
    (hR : _root_.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (b : ℕ) (hb : 2 ≤ b) (a : ℕ → ℕ)
    (ha : EffectiveDigitalComplexity.IsBaseBExpansion b α a)
    (t : ℕ) :
    ∀ k : ℕ, EffectiveDigitalComplexity.blockRepetitionCutoff f b t ≤ k →
      ∀ p m : ℕ, 1 ≤ p → 1 ≤ m →
        (∀ r < m, ∀ i < p, a (k + r * p + i) = a (k + i)) →
        ((m * p : ℕ) : ℝ) < (2 + 1 / ((t : ℝ) + 1)) * (p : ℝ) + (1 / ((t : ℝ) + 1)) * (k : ℝ) :=
  EffectiveDigitalComplexity.effective_block_repetition_obstruction
    (effectiveRidout_bridge hR) f hf_deg hf_irr α hα b hb a ha t

theorem verified_effective_constant_digit_run_bound
    (hR : _root_.EffectiveRidout.Statement)
    (f : Polynomial ℤ) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (b : ℕ) (hb : 2 ≤ b) (a : ℕ → ℕ)
    (ha : EffectiveDigitalComplexity.IsBaseBExpansion b α a)
    (t : ℕ) :
    ∀ k L c : ℕ, EffectiveDigitalComplexity.constantDigitRunCutoff f b t ≤ k →
      (∀ i < L, a (k + i) = c) →
      (L : ℝ) < (1 / ((t : ℝ) + 1)) * (k : ℝ) + 3 :=
  EffectiveDigitalComplexity.effective_constant_digit_run_bound
    (effectiveRidout_bridge hR) f hf_deg hf_irr α hα b hb a ha t

end Bridge.EffectiveRidout
