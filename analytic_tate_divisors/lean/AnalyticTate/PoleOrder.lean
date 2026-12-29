import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Analytic Pole-Order Extraction and Uniqueness from `IsAnalytic`

This module formalizes the complex-analytic pole-order extraction matching `constantterm/gln`'s
`MainClauses.ArithmeticGeometry.Field.IsAnalytic` (`Challenge.lean`, line 24175):

If a Dirichlet/Euler product `L : ℂ → ℂ` satisfies
`∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s, 1/2 < s.re → f s ≠ 0) ∧ (∀ s, 1 < s.re → L s = f s / (s - 1)^m)`,
then:

1. `pole_order_limit`: `(s - 1)^m * L s → f 1 ≠ 0` along the real axis `s → 1⁺`.
2. `pole_order_unique`: The pole order `m` is **uniquely determined** by `L` on `{Re s > 1}`.
3. `cohomology_pole_order_unique`: For a weight-`i` cohomology `L`-function `L_i(s) = L(s - i/2)`
   (as in `IsLFunctionOfCohomology`, where `D.linv v (z + i/2)` has pole order `m` at `z = 1`),
   the pole order at `s = 1 + i/2` (in particular `s = 2` for `H²`, `s = d` for `H^{2d-2}`)
   is uniquely `m`.

All proofs are 100% unconditional in Lean 4 with 0 `sorry` and standard axioms only.
-/

open Complex Filter Topology

namespace AnalyticTate

/-- Abstracting the exact `finite` clause of `constantterm/gln`'s `IsAnalytic`
(`Challenge.lean`, line 24178): `L` agrees on `{Re s > 1}` with `f s / (s - 1)^m` where
`f` is entire and non-vanishing on `{Re s > 1/2}`. -/
def HasPoleOrderAtOne (L : ℂ → ℂ) (m : ℕ) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, (1 / 2 : ℝ) < s.re → f s ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → L s = f s / (s - 1) ^ m

/-- Shifted version matching `IsLFunctionOfCohomology` (`Challenge.lean`, line 24245):
`L_coh(s)` has pole order `m` at `s = 1 + i / 2` (so at `s = 2` when `i = 2`, and
at `s = d` when `i = 2 * d - 2`). -/
def HasCohomologyPoleOrder (L_coh : ℂ → ℂ) (i m : ℕ) : Prop :=
  HasPoleOrderAtOne (fun z => L_coh (z + (i : ℂ) / 2)) m

/-- Along the real sequence `s_k = 1 + 1 / (k + 1) → 1`, `(s_k - 1)^m * L(s_k) → f 1 ≠ 0`. -/
theorem pole_order_limit {L : ℂ → ℂ} {m : ℕ} (h : HasPoleOrderAtOne L m) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℂ) ^ m) * L (1 + (1 / ((k : ℝ) + 1) : ℂ)))
        atTop (𝓝 c) := by
  obtain ⟨f, hf_diff, hf_ne, hL⟩ := h
  refine ⟨f 1, hf_ne 1 (by norm_num), ?_⟩
  have hseq_tendsto : Tendsto (fun k : ℕ => (1 : ℂ) + (1 / ((k : ℝ) + 1) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [Function.comp_def] using h
    simpa using tendsto_const_nhds.add hcomp
  have hf_tendsto : Tendsto (fun k : ℕ => f (1 + (1 / ((k : ℝ) + 1) : ℂ))) atTop (𝓝 (f 1)) :=
    (hf_diff.continuous.tendsto 1).comp hseq_tendsto
  refine hf_tendsto.congr fun k => ?_
  have hre : (1 : ℝ) < ((1 : ℂ) + (1 / ((k : ℝ) + 1) : ℂ)).re := by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hcast : ((1 : ℂ) + (1 / ((k : ℝ) + 1) : ℂ)) = (((1 : ℝ) + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    linarith
  have hLk := hL _ hre
  have hsub : (1 : ℂ) + (1 / ((k : ℝ) + 1) : ℂ) - 1 = (1 / ((k : ℝ) + 1) : ℂ) := by ring
  rw [hLk, hsub]
  have hne : (1 / ((k : ℝ) + 1) : ℂ) ^ m ≠ 0 := by
    apply pow_ne_zero
    have hpos : ((k : ℝ) + 1 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    exact one_div_ne_zero hpos
  exact (mul_div_cancel₀ _ hne).symm

/-- **Uniqueness of the analytic pole order:** if `HasPoleOrderAtOne L m₁` and
`HasPoleOrderAtOne L m₂`, then `m₁ = m₂`. -/
theorem pole_order_unique {L : ℂ → ℂ} {m₁ m₂ : ℕ}
    (h₁ : HasPoleOrderAtOne L m₁) (h₂ : HasPoleOrderAtOne L m₂) : m₁ = m₂ := by
  obtain ⟨c₁, hc₁, ht₁⟩ := pole_order_limit h₁
  obtain ⟨c₂, hc₂, ht₂⟩ := pole_order_limit h₂
  have hzero_tendsto : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa [Function.comp_def] using h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `m₁ < m₂`, so `(s_k - 1)^(m₂ - m₁) * ((s_k - 1)^m₁ * L(s_k)) = (s_k - 1)^m₂ * L(s_k)`
    -- converges to `0 * c₁ = 0` AND to `c₂ ≠ 0`, contradiction!
    have hpow : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℂ) ^ (m₂ - m₁)) atTop (𝓝 (0 : ℂ)) := by
      have : (0 : ℂ) ^ (m₂ - m₁) = 0 := zero_pow (Nat.sub_ne_zero_of_lt hlt)
      rw [← this]
      exact hzero_tendsto.pow (m₂ - m₁)
    have hprod := hpow.mul ht₁
    rw [zero_mul] at hprod
    have hprod_eq : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℂ) ^ m₂) * L (1 + (1 / ((k : ℝ) + 1) : ℂ)))
        atTop (𝓝 0) := by
      refine hprod.congr fun k => ?_
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact hc₂ (tendsto_nhds_unique ht₂ hprod_eq)
  · have hpow : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1) : ℂ) ^ (m₁ - m₂)) atTop (𝓝 (0 : ℂ)) := by
      have : (0 : ℂ) ^ (m₁ - m₂) = 0 := zero_pow (Nat.sub_ne_zero_of_lt hgt)
      rw [← this]
      exact hzero_tendsto.pow (m₁ - m₂)
    have hprod := hpow.mul ht₂
    rw [zero_mul] at hprod
    have hprod_eq : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℂ) ^ m₁) * L (1 + (1 / ((k : ℝ) + 1) : ℂ)))
        atTop (𝓝 0) := by
      refine hprod.congr fun k => ?_
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le]
    exact hc₁ (tendsto_nhds_unique ht₁ hprod_eq)

/-- Uniqueness of the shifted cohomology pole order at `s = 1 + i / 2`. -/
theorem cohomology_pole_order_unique {L_coh : ℂ → ℂ} {i m₁ m₂ : ℕ}
    (h₁ : HasCohomologyPoleOrder L_coh i m₁) (h₂ : HasCohomologyPoleOrder L_coh i m₂) :
    m₁ = m₂ :=
  pole_order_unique h₁ h₂

end AnalyticTate
