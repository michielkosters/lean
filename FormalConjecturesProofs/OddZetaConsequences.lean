module

public import Mathlib

@[expose] public section

/-!
# Consequences of Algebraic Independence of π and Odd Zeta Values

Proves consequences from `google-deepmind/formal-conjectures`:
- `FormalConjectures/OEIS/114362.lean`: `conjecture1`
- `FormalConjectures/Wikipedia/RiemannZetaValues.lean`:
  `transcendental_three`, `irrational_odd`, `irrational_seven`, `irrational_nine`,
  `irrational_eleven`

assuming `AlgebraicIndependentPiOddZeta`, matching `openai/math`
(`OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`).
-/

namespace FormalConjecturesProofs

open Complex
open scoped Nat

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`
from `openai/math/lean/ComparatorChallenges/HoffmanBasis.lean`. -/
def AlgebraicIndependentPiOddZeta : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option ℕ) => (Real.pi : ℂ)
    | some n => riemannZeta (2 * n + 3))

section ZetaHelpers

/-- For any integer `k > 1`, `riemannZeta (k : ℂ)` is a real number (its imaginary part is 0). -/
private theorem riemannZeta_nat_eq_ofReal {k : ℕ} (hk : 1 < k) :
    riemannZeta (k : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ k : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one hk, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- For any integer `k > 1`, `(riemannZeta (k : ℂ)).im = 0`. -/
private theorem riemannZeta_nat_im_eq_zero {k : ℕ} (hk : 1 < k) :
    (riemannZeta (k : ℂ)).im = 0 := by
  rw [riemannZeta_nat_eq_ofReal hk, Complex.ofReal_im]

/-- For any `k : ℕ`, `riemannZeta (2 * k + 3)` is transcendental over `ℚ`. -/
private theorem transcendental_riemannZeta_odd (hOAI : AlgebraicIndependentPiOddZeta) (k : ℕ) :
    Transcendental ℚ (riemannZeta (2 * k + 3)) := by
  have ht : Transcendental (algebraicClosure ℚ ℂ) (riemannZeta (2 * k + 3)) :=
    hOAI.transcendental (some k)
  exact ht.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

/-- For any `k : ℕ`, `riemannZeta (2 * k + 3)` is a real irrational number. -/
private theorem exists_irrational_riemannZeta_odd (hOAI : AlgebraicIndependentPiOddZeta) (k : ℕ) :
    ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * k + 3) = x := by
  have hk : 1 < 2 * k + 3 := by omega
  have him : (riemannZeta ((2 * k + 3 : ℕ) : ℂ)).im = 0 := riemannZeta_nat_im_eq_zero hk
  have heq : riemannZeta (2 * k + 3) = ((riemannZeta (2 * k + 3)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using him
  refine ⟨(riemannZeta (2 * k + 3)).re, ?_, heq⟩
  have htC : Transcendental ℚ (((riemannZeta (2 * k + 3)).re : ℝ) : ℂ) := by
    simpa [← heq] using transcendental_riemannZeta_odd hOAI k
  have htR : Transcendental ℚ (riemannZeta (2 * k + 3)).re := by
    intro halg
    exact htC (halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
  exact htR.irrational

end ZetaHelpers

namespace OeisA114362

/--
Conjecture: if an integer $n > 1$ is odd, then $\zeta(2n)/\zeta(n)^2$ is irrational.
Cf. W. Kohnen (link) and my conjecture in A348829. - Thomas Ordowski, Jan 05 2022
-/
theorem conjecture1 (hOAI : AlgebraicIndependentPiOddZeta)
    (n : ℕ) (hn_gt_one : 1 < n) (hn_odd : Odd n) :
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re) := by
  obtain ⟨m, hm⟩ := hn_odd
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hn_eq : n = 2 * k + 3 := by omega
  have hn_ne_zero : n ≠ 0 := by omega
  -- Express `ζ(2n)` as `(q : ℚ) * π^(2n)` with `q ≠ 0`
  let q : ℚ := (-1) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n)! : ℚ)
  have hzeta2n : riemannZeta (2 * n : ℂ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * n) := by
    rw [riemannZeta_two_mul_nat hn_ne_zero]
    simp only [q]
    push_cast
    ring
  have hzeta2n_ne : riemannZeta (2 * n : ℂ) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    have : (1 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 < 2 * n)
    simpa using this
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hzeta2n_ne
    rw [hzeta2n, hq0, Rat.cast_zero, zero_mul]
  -- `ζ(n)` is real and nonzero
  have hzetan_ne : riemannZeta (n : ℂ) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt_one
    simpa using this
  have hzetan_im : (riemannZeta (n : ℂ)).im = 0 := riemannZeta_nat_im_eq_zero hn_gt_one
  have hzeta2n_im : (riemannZeta (2 * n : ℂ)).im = 0 := by
    rw [show (2 * n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl]
    exact riemannZeta_nat_im_eq_zero (by omega)
  -- Assume for contradiction that `(ζ(2n) / ζ(n)^2).re = r` for some `r : ℚ`
  rintro ⟨r, hr⟩
  have hdiv_im : (riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).im = 0 := by
    have h1 : ∃ x : ℝ, riemannZeta (2 * n : ℂ) = x :=
      ⟨(riemannZeta (2 * n : ℂ)).re, Complex.ext rfl (by simpa using hzeta2n_im)⟩
    have h2 : ∃ y : ℝ, riemannZeta (n : ℂ) = y :=
      ⟨(riemannZeta (n : ℂ)).re, Complex.ext rfl (by simpa using hzetan_im)⟩
    rcases h1 with ⟨x, hx⟩
    rcases h2 with ⟨y, hy⟩
    rw [hx, hy, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_im]
  have hdiv_eq : riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2 = (r : ℂ) := by
    apply Complex.ext
    · simpa using hr.symm
    · simpa using hdiv_im
  have hrel : (q : ℂ) * (Real.pi : ℂ) ^ (2 * n) -
      (r : ℂ) * (riemannZeta (2 * k + 3)) ^ 2 = 0 := by
    have hmul := congrArg (· * (riemannZeta (n : ℂ)) ^ 2) hdiv_eq
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hzetan_ne)] at hmul
    rw [hzeta2n] at hmul
    have hncast : (n : ℂ) = 2 * (k : ℂ) + 3 := by
      rw [hn_eq]
      push_cast
      ring
    rw [hncast] at hmul
    exact sub_eq_zero.mpr hmul
  -- Restrict `hOAI` to `ℚ` and exhibit a nonzero `MvPolynomial (Option ℕ) ℚ` vanishing on the tuple
  have hAI_Q : AlgebraicIndependent ℚ (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some j => riemannZeta (2 * j + 3)) :=
    hOAI.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  let P : MvPolynomial (Option ℕ) ℚ :=
    MvPolynomial.C q * MvPolynomial.X none ^ (2 * n) -
      MvPolynomial.C r * MvPolynomial.X (some k) ^ 2
  have haeval : MvPolynomial.aeval (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some j => riemannZeta (2 * j + 3)) P = 0 := by
    simp [P, hrel]
  have hP0 : P = 0 := hAI_Q.eq_zero_of_aeval_eq_zero P haeval
  have hcoeff := congrArg
    (fun p : MvPolynomial (Option ℕ) ℚ ↦ p.coeff (Finsupp.single (none : Option ℕ) (2 * n))) hP0
  have hne : Finsupp.single (some k) 2 ≠ Finsupp.single (none : Option ℕ) (2 * n) := by
    intro h
    have := congrArg (fun f : Option ℕ →₀ ℕ ↦ f (none : Option ℕ)) h
    simp at this
    omega
  dsimp only [P] at hcoeff
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow, AddMonoidAlgebra.coeff_zero] at hcoeff
  simp only [↓reduceIte, hne, mul_one, mul_zero, sub_zero] at hcoeff
  exact hq_ne hcoeff

end OeisA114362

namespace RiemannZetaValues

/--
$\zeta(7)$ is irrational.
-/
theorem irrational_seven (hOAI : AlgebraicIndependentPiOddZeta) :
    ∃ x, Irrational x ∧ riemannZeta 7 = x := by
  simpa [show (2 * 2 + 3 : ℂ) = 7 by norm_num] using exists_irrational_riemannZeta_odd hOAI 2

/--
$\zeta(9)$ is irrational.
-/
theorem irrational_nine (hOAI : AlgebraicIndependentPiOddZeta) :
    ∃ x, Irrational x ∧ riemannZeta 9 = x := by
  simpa [show (2 * 3 + 3 : ℂ) = 9 by norm_num] using exists_irrational_riemannZeta_odd hOAI 3

/--
$\zeta(11)$ is irrational.
-/
theorem irrational_eleven (hOAI : AlgebraicIndependentPiOddZeta) :
    ∃ x, Irrational x ∧ riemannZeta 11 = x := by
  simpa [show (2 * 4 + 3 : ℂ) = 11 by norm_num] using exists_irrational_riemannZeta_odd hOAI 4

/--
$\zeta(2n + 1)$ is irrational for any $n\in\mathbb{N}^{+}$.
-/
theorem irrational_odd (hOAI : AlgebraicIndependentPiOddZeta) (n : ℕ) (hn : 0 < n) :
    ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show (2 * ((k + 1 : ℕ) : ℂ) + 1 : ℂ) = 2 * (k : ℂ) + 3 by push_cast; ring]
  exact exists_irrational_riemannZeta_odd hOAI k

/--
Apéry's constant $\zeta(3)$ is transcendental over $\mathbb{Q}$ (cf. `irrational_three` for
Apéry's irrationality theorem [Ap79]).

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Ap%C3%A9ry%27s_constant)
-/
theorem transcendental_three (hOAI : AlgebraicIndependentPiOddZeta) :
    Transcendental ℚ (riemannZeta 3) := by
  simpa using transcendental_riemannZeta_odd hOAI 0

end RiemannZetaValues

end FormalConjecturesProofs
