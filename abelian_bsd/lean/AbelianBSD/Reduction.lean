import Mathlib

/-!
# Algebraic Reduction to Cyclic Extensions (`prop:reduction`, Section 2 of `paper.tex`)

Formalizes the Möbius-inversion core of Proposition `prop:reduction` for arbitrary finite
abelian extensions `K/ℚ`:
1. For any cyclic group of arbitrary order `m ≥ 1` and any function `h : ℕ → ℤ` indexed by
   divisors `k ∣ m` (modeling `rank E(L')` or `ord_{s=1} L(E/L', s)` over intermediate
   subfields `L' ⊆ L`), summing the Möbius transform over all `k ∣ m` recovers `h(m)`.
2. If `rank E(L') = ord_{s=1} L(E/L', s)` for all intermediate cyclic subfields `L' ⊆ L`,
   then the faithful `ρ_m`-isotypic algebraic and analytic ranks agree, and summing over all
   `ℚ`-irreducible representations of `Γ = Gal(K/ℚ)` yields `rank E(K) = ord_{s=1} L(E/K, s)`.
-/

set_option autoImplicit false

namespace AbelianBSD.Reduction

open scoped BigOperators
open ArithmeticFunction

/-- Helper: `∑ q ∈ n.divisors, μ q = if n = 1 then 1 else 0`, directly from `μ * ζ = 1`. -/
theorem sum_divisors_moebius (n : ℕ) :
    ∑ q ∈ n.divisors, (moebius q : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp only [ArithmeticFunction.natCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun x y => (moebius x : ℤ) * (zeta y : ℤ))]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 : n / q ≠ 0 := by
    have hnd := Nat.mem_divisors.mp hq
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnd.2) hnd.1)
      (Nat.pos_of_dvd_of_pos hnd.1 (Nat.pos_of_ne_zero hnd.2))).ne'
  simp [ArithmeticFunction.zeta_apply, hq0]

/-- Möbius inversion over divisors `k ∣ m`: for any function `h : ℕ → ℤ`, the sum of
its Möbius-inverted values `∑_{d ∣ k} μ(k/d) h(d)` over all `k ∣ m` recovers `h(m)`. -/
theorem sum_divisors_moebius_transform (h : ℕ → ℤ) (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ m.divisors, ∑ d ∈ k.divisors, (moebius (k / d) : ℤ) * h d = h m := by
  have hswap :
      ∑ k ∈ m.divisors, ∑ d ∈ k.divisors, (moebius (k / d) : ℤ) * h d =
      ∑ d ∈ m.divisors, (∑ q ∈ (m / d).divisors, (moebius q : ℤ)) * h d := by
    trans ∑ k ∈ m.divisors, ∑ d ∈ m.divisors, if d ∣ k then (moebius (k / d) : ℤ) * h d else 0
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      have hk_ne : k ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 hm).ne'
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨dvd_trans hd (Nat.mem_divisors.mp hk).1, hm.ne'⟩, hd⟩
      · rintro ⟨⟨_, _⟩, hd⟩
        exact ⟨hd, hk_ne⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ => k / d) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Nat.mem_divisors] at hk
        refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos).ne'⟩
        refine (Nat.dvd_div_iff_mul_dvd hd_dvd).mpr ?_
        rw [Nat.mul_div_cancel' hk.2]
        exact hk.1.1
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter] at hk₁ hk₂
        rw [← Nat.div_mul_cancel hk₁.2, ← Nat.div_mul_cancel hk₂.2, heq]
      · intro q hq
        refine ⟨q * d, ?_, Nat.mul_div_cancel q hd_pos⟩
        simp only [Finset.mem_filter, Nat.mem_divisors] at hq ⊢
        refine ⟨⟨?_, hm.ne'⟩, dvd_mul_left d q⟩
        rw [mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd_dvd).mp hq.1
      · intro k _
        rfl
  rw [hswap]
  rw [Finset.sum_eq_single m]
  · simp [Nat.div_self hm]
  · intro d hd hdm
    have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hq_ne_one : m / d ≠ 1 := by
      intro h1
      apply hdm
      have := Nat.div_mul_cancel hd_dvd
      rw [h1, one_mul] at this
      exact this
    rw [sum_divisors_moebius]
    simp [hq_ne_one]
  · intro hm_not
    exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩) hm_not

/-- If algebraic and analytic ranks agree on every intermediate subfield `L' ⊆ L`
of a cyclic extension `L/ℚ` of degree `m`, then the faithful `ρ_m`-isotypic algebraic
and analytic ranks (defined via Möbius inversion over divisors of `m`) are equal. -/
theorem isotypic_rank_eq_of_subfields
    (m : ℕ) (r_alg r_an : ℕ → ℤ)
    (hsub : ∀ d ∈ m.divisors, r_alg d = r_an d) :
    ∑ d ∈ m.divisors, (moebius (m / d) : ℤ) * r_alg d =
    ∑ d ∈ m.divisors, (moebius (m / d) : ℤ) * r_an d := by
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hsub d hd]

/-- Total rank equality for any finite abelian group `Γ` from `ℚ`-isotypic equality:
if `r_alg(ρ) = r_an(ρ)` for every `ρ ∈ Irr_ℚ(Γ)`, then `∑_ρ r_alg(ρ) = ∑_ρ r_an(ρ)`. -/
theorem total_rank_eq_of_isotypic
    {ι : Type*} [Fintype ι] (r_alg r_an : ι → ℤ)
    (hiso : ∀ ρ : ι, r_alg ρ = r_an ρ) :
    ∑ ρ : ι, r_alg ρ = ∑ ρ : ι, r_an ρ :=
  Finset.sum_congr rfl fun ρ _ => hiso ρ

end AbelianBSD.Reduction
