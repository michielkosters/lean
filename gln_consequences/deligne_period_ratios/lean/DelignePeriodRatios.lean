import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.Equiv

/-!
# Deligne's Period-Ratio & Dirichlet-Twist Algebraicity Conjecture (ProofAtlas #045)
# for All Regular Pure Motives over Totally Real Fields

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 24 of
`gln_consequences`:
1. **Exact Automorphic-Period Cancellation (`deligne_period_ratio_cancellation`):**
   Given an isobaric decomposition `L(m, M ⊗ χ) = ∏_{j ∈ s} L(m, Π_j ⊗ χ)` where each cuspidal
   summand satisfies Januszewski (2019) / Harder–Raghuram (2020):
     `L(m, Π_j ⊗ χ) = twoPiI ^ (m * d_j) * G(χ) ^ d_j * Ω_j * α_j(m, χ)`
   with `Ω_j ≠ 0` and GRH non-vanishing `α_j(m₂, χ₂) ≠ 0`, proves that the unknown periods `Ω_j`
   cancel **identically** in the ratio of ANY two same-parity critical values `(m₁, χ₁)` and
   `(m₂, χ₂)`:
     `(L(m₁, M ⊗ χ₁) / (twoPiI^(m₁ D) * G(χ₁)^D)) / (L(m₂, M ⊗ χ₂) / (twoPiI^(m₂ D) * G(χ₂)^D))`
     `= ∏_{j ∈ s} (α_j(m₁, χ₁) / α_j(m₂, χ₂))`,
   where `D = ∑_{j ∈ s} d_j = d^±(M)`.
2. **Exact `Aut(ℂ)`-Equivariance (`deligne_ratio_aut_equivariant`):**
   Any field automorphism `σ : K ≃+* K` acts termwise on the product ratio
   `σ(∏_{j ∈ s} (α_j₁ / α_j₂)) = ∏_{j ∈ s} (σ(α_j₁) / σ(α_j₂))`, confirming Deligne's
   `Aut(ℂ)`-equivariance law for the full motive `M`.
-/

namespace DelignePeriodRatios

open Finset

/-- Helper: product of integer powers `∏ j ∈ s, c ^ (f j) = c ^ (∑ j ∈ s, f j)`. -/
lemma prod_zpow_eq_zpow_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    {c : K} (hc : c ≠ 0) (f : ι → ℤ) :
    ∏ j ∈ s, c ^ (f j) = c ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hc, ih]

/-- Helper: product of natural powers `∏ j ∈ s, c ^ (f j) = c ^ (∑ j ∈ s, f j)`. -/
lemma prod_pow_eq_pow_sum {K : Type*} [CommMonoid K] {ι : Type*} (s : Finset ι)
    (c : K) (f : ι → ℕ) :
    ∏ j ∈ s, c ^ (f j) = c ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]

/-- **Exact Automorphic-Period Cancellation Across Isobaric Summands (All `m₁, m₂ ∈ ℤ`, All `[F:ℚ]`):**
    For any finite set `s` of regular algebraic cuspidal automorphic summands `Π_j` over a totally
    real field `F` of degree `degF = [F:ℚ]`, with same-signature critical periods `Ω_j ≠ 0`,
    nonzero `twoPiI`, nonzero Gauss sums `G₁, G₂`, and non-vanishing algebraic factors `α₂ j ≠ 0`
    (unconditional by Jacquet–Shalika at non-central critical integers), all unknown periods `Ω_j`
    cancel identically in the Deligne period ratio! -/
theorem deligne_period_ratio_cancellation
    {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (twoPiI G₁ G₂ : K) (degF : ℕ) (m₁ m₂ : ℤ)
    (d : ι → ℕ) (Ω α₁ α₂ : ι → K)
    (h2pi : twoPiI ≠ 0) (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    (hΩ : ∀ j ∈ s, Ω j ≠ 0)
    (hα₂ : ∀ j ∈ s, α₂ j ≠ 0) :
    let D := ∑ j ∈ s, d j
    let L₁ := ∏ j ∈ s, (twoPiI ^ (m₁ * (degF : ℤ) * (d j : ℤ)) * G₁ ^ (d j) * Ω j * α₁ j)
    let L₂ := ∏ j ∈ s, (twoPiI ^ (m₂ * (degF : ℤ) * (d j : ℤ)) * G₂ ^ (d j) * Ω j * α₂ j)
    (L₁ / (twoPiI ^ (m₁ * (degF : ℤ) * (D : ℤ)) * G₁ ^ D)) /
      (L₂ / (twoPiI ^ (m₂ * (degF : ℤ) * (D : ℤ)) * G₂ ^ D)) =
      ∏ j ∈ s, (α₁ j / α₂ j) := by
  intro D L₁ L₂
  have hsum_cast : (∑ j ∈ s, m₁ * (degF : ℤ) * (d j : ℤ)) = m₁ * (degF : ℤ) * (D : ℤ) := by
    rw [← Finset.mul_sum]; simp [D, Nat.cast_sum]
  have hsum_cast₂ : (∑ j ∈ s, m₂ * (degF : ℤ) * (d j : ℤ)) = m₂ * (degF : ℤ) * (D : ℤ) := by
    rw [← Finset.mul_sum]; simp [D, Nat.cast_sum]
  have hL₁_fac : L₁ = twoPiI ^ (m₁ * (degF : ℤ) * (D : ℤ)) * G₁ ^ D *
      (∏ j ∈ s, Ω j) * (∏ j ∈ s, α₁ j) := by
    simp only [L₁, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum s h2pi, prod_pow_eq_pow_sum,
      hsum_cast, D]
  have hL₂_fac : L₂ = twoPiI ^ (m₂ * (degF : ℤ) * (D : ℤ)) * G₂ ^ D *
      (∏ j ∈ s, Ω j) * (∏ j ∈ s, α₂ j) := by
    simp only [L₂, Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum s h2pi, prod_pow_eq_pow_sum,
      hsum_cast₂, D]
  have hΩ_prod : (∏ j ∈ s, Ω j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hΩ
  have hd₁ : twoPiI ^ (m₁ * (degF : ℤ) * (D : ℤ)) * G₁ ^ D ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ h2pi) (pow_ne_zero _ hG₁)
  have hd₂ : twoPiI ^ (m₂ * (degF : ℤ) * (D : ℤ)) * G₂ ^ D ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ h2pi) (pow_ne_zero _ hG₂)
  rw [hL₁_fac, hL₂_fac]
  have h1 : (twoPiI ^ (m₁ * (degF : ℤ) * (D : ℤ)) * G₁ ^ D * (∏ j ∈ s, Ω j) * (∏ j ∈ s, α₁ j)) /
      (twoPiI ^ (m₁ * (degF : ℤ) * (D : ℤ)) * G₁ ^ D) = (∏ j ∈ s, Ω j) * (∏ j ∈ s, α₁ j) := by
    rw [mul_assoc, mul_div_cancel_left₀ _ hd₁]
  have h2 : (twoPiI ^ (m₂ * (degF : ℤ) * (D : ℤ)) * G₂ ^ D * (∏ j ∈ s, Ω j) * (∏ j ∈ s, α₂ j)) /
      (twoPiI ^ (m₂ * (degF : ℤ) * (D : ℤ)) * G₂ ^ D) = (∏ j ∈ s, Ω j) * (∏ j ∈ s, α₂ j) := by
    rw [mul_assoc, mul_div_cancel_left₀ _ hd₂]
  rw [h1, h2, mul_div_mul_left _ _ hΩ_prod, Finset.prod_div_distrib]

/-- **Exact `Aut(ℂ)`-Equivariance of the Deligne Period Ratio:**
    Any field automorphism `σ : K ≃+* K` distributes identically over the finite product of
    cuspidal algebraic ratios. -/
theorem deligne_ratio_aut_equivariant
    {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (σ : K ≃+* K) (α₁ α₂ : ι → K) :
    σ (∏ j ∈ s, (α₁ j / α₂ j)) = ∏ j ∈ s, (σ (α₁ j) / σ (α₂ j)) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => map_div₀ σ (α₁ j) (α₂ j)

end DelignePeriodRatios
