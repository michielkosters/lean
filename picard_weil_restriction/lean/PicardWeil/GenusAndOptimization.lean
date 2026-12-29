module

public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Genus–Conductor Cancellation, Disjoint-Shift Counting, and Subexponential Optimization

This module formalizes:
1. `genus_conductor_cancellation`: exact integer identity for the Weil-restriction curve genus + conductor.
2. `hyperelliptic_ramified_cancellation`: exact integer identity for odd-characteristic ramified `∞`.
3. `bad_shift_count_le`: combinatorial pigeonhole bound for selecting a good shift `c`.
4. `subexp_exponent_bound`: exact subexponential exponent formula and `5/4` factor bound.
-/

@[expose] public section

namespace PicardWeil

/-- Theorem 1: Exact genus + conductor cancellation identity in `ℤ`. -/
theorem genus_conductor_cancellation (d g : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    2 * (d ^ (n - 1) * ((n : ℤ) * (g + d - 1) - d) + 1) - 2 + 2 * d ^ n =
      (n : ℤ) * (2 * g + 2 * d - 2) * d ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- Theorem 2: Exact genus + conductor cancellation for odd-characteristic ramified `∞` (`n ≥ 2`). -/
theorem hyperelliptic_ramified_cancellation (g : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    2 * (1 + (2 : ℤ) ^ (n - 2) * ((n : ℤ) * (2 * g + 1) - 3)) - 2 + 3 * (2 : ℤ) ^ (n - 1) =
      (n : ℤ) * (2 * g + 1) * (2 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m + 2 - 2 = m := by omega
  have h2 : m + 2 - 1 = m + 1 := by omega
  rw [h1, h2, pow_succ]
  ring

/-- Theorem 3: A union of at most `(n / 2) * b ^ 2` sets of size `≤ 1` has size `≤ (n / 2) * b ^ 2`,
so any set `S` of size `> (n / 2) * b ^ 2` contains an element avoiding all of them. -/
theorem bad_shift_count_le {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (bad : ι → Finset α) (S : Finset α) (n b : ℕ)
    (hI : I.card ≤ (n / 2) * b ^ 2)
    (hbad : ∀ i ∈ I, (bad i).card ≤ 1)
    (hS : (n / 2) * b ^ 2 < S.card) :
    (I.biUnion bad).card ≤ (n / 2) * b ^ 2 ∧ ∃ c ∈ S, ∀ i ∈ I, c ∉ bad i := by
  have hunion : (I.biUnion bad).card ≤ (n / 2) * b ^ 2 := by
    calc
      (I.biUnion bad).card ≤ ∑ i ∈ I, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum hbad
      _ = I.card := by simp
      _ ≤ (n / 2) * b ^ 2 := hI
  refine ⟨hunion, ?_⟩
  have hdiff : (S \ I.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : S ⊆ I.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hc
  exact ⟨c, hc.1, fun i hi hmem => hc.2 ⟨i, hi, hmem⟩⟩

/-- Theorem 4a: Exact subexponential exponent identity for `n = θ * √(log q / (2 log d))`. -/
theorem subexp_exponent_eq {d q θ : ℝ} (hd : 2 ≤ d) (hq : 1 < q) (hθ : 0 < θ) :
    let n := θ * Real.sqrt (Real.log q / (2 * Real.log d))
    n * Real.log d + Real.log q / (2 * n) =
      ((θ + θ⁻¹) / 2) * Real.sqrt (2 * Real.log d * Real.log q) := by
  intro n
  have hld : 0 < Real.log d := Real.log_pos (by linarith)
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hsq : Real.sqrt (Real.log q / (2 * Real.log d)) =
      Real.sqrt (2 * Real.log d * Real.log q) / (2 * Real.log d) := by
    have h1 : Real.log q / (2 * Real.log d) =
        (2 * Real.log d * Real.log q) / (2 * Real.log d) ^ 2 := by
      field_simp [hld.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hsq_pos : 0 < Real.sqrt (2 * Real.log d * Real.log q) :=
    Real.sqrt_pos.mpr (by positivity)
  have hn_eq : n = θ * Real.sqrt (2 * Real.log d * Real.log q) / (2 * Real.log d) := by
    dsimp only [n]
    rw [hsq, mul_div_assoc]
  rw [hn_eq]
  have hsq2 : Real.sqrt (2 * Real.log d * Real.log q) ^ 2 = 2 * Real.log d * Real.log q :=
    Real.sq_sqrt (by positivity)
  field_simp [hld.ne', hθ.ne', hsq_pos.ne']
  nlinarith [hsq2]

/-- Theorem 4b: For `1/2 ≤ θ ≤ 1`, `(θ + θ⁻¹) / 2 ≤ 5/4`. -/
theorem subexp_factor_le {θ : ℝ} (hlo : (1 : ℝ) / 2 ≤ θ) (hhi : θ ≤ 1) :
    (θ + θ⁻¹) / 2 ≤ 5 / 4 := by
  have hθ : 0 < θ := by linarith
  have hprod : (2 * θ - 1) * (θ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have : θ + θ⁻¹ = (θ ^ 2 + 1) / θ := by field_simp [hθ.ne']
  rw [this, div_le_iff₀ hθ]
  nlinarith

/-- Combined subexponential exponent upper bound: for `1/2 ≤ θ ≤ 1`,
`n * log d + log q / (2n) ≤ (5/4) * √(2 log d * log q)`. -/
theorem subexp_exponent_bound {d q θ : ℝ} (hd : 2 ≤ d) (hq : 1 < q)
    (hlo : (1 : ℝ) / 2 ≤ θ) (hhi : θ ≤ 1) :
    let n := θ * Real.sqrt (Real.log q / (2 * Real.log d))
    n * Real.log d + Real.log q / (2 * n) ≤
      (5 / 4) * Real.sqrt (2 * Real.log d * Real.log q) := by
  intro n
  have hθ : 0 < θ := by linarith
  have heq := subexp_exponent_eq hd hq hθ
  dsimp only at heq
  dsimp only [n]
  rw [heq]
  exact mul_le_mul_of_nonneg_right (subexp_factor_le hlo hhi) (Real.sqrt_nonneg _)

end PicardWeil
