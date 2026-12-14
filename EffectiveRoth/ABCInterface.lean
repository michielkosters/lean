module

public import Mathlib

@[expose] public section

/-!
# Interface to OpenAI's Effective `abc` Theorem

This module matches the exact definitions and theorem signature from
`openai/math` (`lean/ComparatorChallenges/EffectiveABC.lean`, Family 383,
December 11–12, 2026) and adds a computable rational version `cutoffQ`
matching `cutoff (δ : ℝ)` for positive rationals `δ : ℚ`.
-/

namespace EffectiveRoth

/-- The product of the distinct prime divisors (verbatim from `OAI.NumberTheory.ABC.radical`). -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Computable rational radical saving parameter `η(δ) = δ / (1 + 2δ)`. -/
def etaQ (δ : ℚ) : ℚ := δ / (1 + 2 * δ)

/-- Computable Witt length parameter for rational `η`. -/
def wittLengthQ (η : ℚ) : ℕ := 2 ^ ⌈(64000 : ℚ) / η⌉₊

/-- Computable digit count parameter for rational `η`. -/
def digitCountQ (η : ℚ) : ℕ := 2 ^ ((wittLengthQ η) ^ 50)

/-- Computable height threshold for rational `η`. -/
def heightThresholdQ (η : ℚ) : ℕ := 2 ^ ((digitCountQ η) ^ 3)

/-- Computable cutoff for rational `δ > 0`, equal to `OAI.NumberTheory.ABC.Effective.cutoff (δ : ℝ)`. -/
def cutoffQ (δ : ℚ) : ℕ := 3 ^ heightThresholdQ (etaQ δ)

namespace OAI

/-- Noncomputable real definitions matching `OAI.NumberTheory.ABC.Effective`. -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈(64000 : ℝ) / η⌉₊
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-- Exact statement of `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`. -/
def ExplicitABCBound : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (a b c : ℕ),
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)

end OAI

lemma etaQ_cast (δ : ℚ) : ((etaQ δ : ℚ) : ℝ) = OAI.eta (δ : ℝ) := by
  simp [etaQ, OAI.eta]

lemma natCeil_ratCast (q : ℚ) : ⌈(q : ℝ)⌉₊ = ⌈q⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil q
  · rw [Nat.ceil_le]
    exact_mod_cast Nat.le_ceil (q : ℝ)

lemma cutoffQ_eq_cutoff (δ : ℚ) : cutoffQ δ = OAI.cutoff (δ : ℝ) := by
  unfold cutoffQ OAI.cutoff heightThresholdQ OAI.heightThreshold
    digitCountQ OAI.digitCount wittLengthQ OAI.wittLength
  congr 4
  rw [← etaQ_cast]
  have hcast : (((64000 : ℚ) / etaQ δ : ℚ) : ℝ) = (64000 : ℝ) / ((etaQ δ : ℚ) : ℝ) := by
    push_cast; rfl
  rw [← hcast, natCeil_ratCast]

lemma radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_le_of_prime_dvd {n m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : radical n ≤ m := by
  have hsub : n.primeFactors ⊆ m.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hm.ne'⟩
  have hdvd1 : radical n ∣ m.primeFactors.prod id :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hdvd2 : m.primeFactors.prod id ∣ m :=
    Nat.prod_primeFactors_dvd m
  exact Nat.le_of_dvd hm (hdvd1.trans hdvd2)

end EffectiveRoth
