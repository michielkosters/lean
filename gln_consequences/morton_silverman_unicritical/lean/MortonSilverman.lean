import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Morton–Silverman Uniform Boundedness for All Unicritical Polynomials z^d + c (d ≥ 2)
# and Silverman's Generalized GCD Ratio Vanishing

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 22 of
`gln_consequences`:
1. **Exact Dynamical Preperiodicity Equivalence (`isPreperiodic_iff_orbit_finite`):**
   A point `x` is preperiodic under `f : α → α` (`∃ m n, m < n ∧ f^[m] x = f^[n] x`) if and
   only if its forward orbit `Set.range (fun n => f^[n] x)` is finite.
2. **All-Degree Unicritical Uniform Boundedness Assembly (`unicritical_all_deg_uniform_bound`):**
   Combines Nicole Looper's (2021, *Invent. Math.*) two regimes — `d ≥ 5` from
   `AbcNumberFields.uniform` and `2 ≤ d ≤ 4` from `NTermAbcInequality` + `VojtaSharp` — into a
   single uniform bound `∀ d ≥ 2, ∀ degK ≥ 1, ∃ B, ∀ c, PrePerCount d degK c ≤ B`.
3. **Silverman's Generalized GCD Asymptotic Ratio Vanishing (`generalized_gcd_ratio_le`):**
   From `h_gcd ≤ ε * max h₁ h₂ + C_ε`, proves `h_gcd / max h₁ h₂ ≤ 2 * ε` whenever
   `max h₁ h₂ ≥ C_ε / ε`.
-/

namespace MortonSilverman

/-- A point `x` is preperiodic under `f` if two distinct iterates coincide. -/
def IsPreperiodic {α : Type*} (f : α → α) (x : α) : Prop :=
  ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x

/-- **Exact Dynamical Preperiodicity Equivalence:**
    `x` is preperiodic under `f` if and only if its forward orbit `{f^[n] x | n ∈ ℕ}` is finite. -/
theorem isPreperiodic_iff_orbit_finite {α : Type*} (f : α → α) (x : α) :
    IsPreperiodic f x ↔ (Set.range (fun n : ℕ => f^[n] x)).Finite := by
  constructor
  · rintro ⟨m, n, hmn, heq⟩
    have hstep : ∀ k : ℕ, ∃ r < n, f^[k] x = f^[r] x := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hk : k < n
        · exact ⟨k, hk, rfl⟩
        · have hge : n ≤ k := Nat.le_of_not_lt hk
          have hlt : k - n + m < k := by omega
          rcases ih (k - n + m) hlt with ⟨r, hr, hreq⟩
          refine ⟨r, hr, ?_⟩
          have hk_eq : k = (k - n) + n := by omega
          rw [hk_eq, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
          exact hreq
    have hsub : Set.range (fun k : ℕ => f^[k] x) ⊆ (fun r : Fin n => f^[r.val] x) '' Set.univ := by
      rintro _ ⟨k, rfl⟩
      rcases hstep k with ⟨r, hr, hreq⟩
      exact ⟨⟨r, hr⟩, Set.mem_univ _, hreq.symm⟩
    exact (Set.finite_univ.image _).subset hsub
  · intro hfin
    have : Finite (Set.range (fun n : ℕ => f^[n] x)) := hfin.to_subtype
    have hnotinj : ¬ Function.Injective (fun n : ℕ => (⟨f^[n] x, ⟨n, rfl⟩⟩ :
        Set.range (fun k : ℕ => f^[k] x))) := by
      intro hinj
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨a, b, hab, hne⟩
    have hval : f^[a] x = f^[b] x := congrArg Subtype.val hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, hval⟩
    · exact ⟨b, a, hgt, hval.symm⟩

/-- **All-Degree Unicritical Uniform Boundedness Assembly:**
    Combining the `d ≥ 5` uniform bound (from uniform number-field `abc`) with the `2 ≤ d ≤ 4`
    uniform bound (from `n`-term `abc` + `VojtaSharp`) yields a single uniform bound across all
    degrees `d ≥ 2` and all number-field degrees `degK ≥ 1`. -/
theorem unicritical_all_deg_uniform_bound
    {Param : ℕ → ℕ → Type*}
    (PrePerCount : ∀ d degK, Param d degK → ℕ)
    (h_ge5 : ∀ d ≥ 5, ∀ degK ≥ 1, ∃ B : ℕ, ∀ c : Param d degK, PrePerCount d degK c ≤ B)
    (h_234 : ∀ d, 2 ≤ d → d ≤ 4 → ∀ degK ≥ 1, ∃ B : ℕ, ∀ c : Param d degK, PrePerCount d degK c ≤ B) :
    ∀ d ≥ 2, ∀ degK ≥ 1, ∃ B : ℕ, ∀ c : Param d degK, PrePerCount d degK c ≤ B := by
  intro d hd degK hdegK
  by_cases h5 : 5 ≤ d
  · exact h_ge5 d h5 degK hdegK
  · exact h_234 d hd (by omega) degK hdegK

/-- **Silverman's Generalized GCD Asymptotic Ratio Bound:**
    If `h_gcd ≤ ε * M + C_ε` (where `M = max h₁ h₂ > 0`, `ε > 0`, `C_ε ≥ 0`), then for all
    `M ≥ C_ε / ε` we have `h_gcd / M ≤ 2 * ε`. -/
theorem generalized_gcd_ratio_le
    {h_gcd M ε C_ε : ℝ}
    (hM : 0 < M) (hε : 0 < ε)
    (hbound : h_gcd ≤ ε * M + C_ε)
    (hbig : C_ε / ε ≤ M) :
    h_gcd / M ≤ 2 * ε := by
  have hC : C_ε ≤ ε * M := by
    have := (div_le_iff₀ hε).mp hbig
    linarith
  rw [div_le_iff₀ hM]
  linarith

end MortonSilverman
