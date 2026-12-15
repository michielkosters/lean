import ComparatorChallenges.Beal
import TensorConsequences.ReciprocalBealAndQuadratics

/-!
# Layer-2 Bridge: `ComparatorChallenges.Beal` → `TensorConsequences.ReciprocalBealAndQuadratics`

Mechanically verifies inside Lean 4's kernel (`v4.36.0`) that the verbatim
`BealConjecture.beal_conjecture` theorem from
`openai/math@d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/Beal.lean`
implies `TensorConsequences.ReciprocalBealAndQuadratics.OAI.bealConjecture`, and instantiates
all headline theorems of `TensorConsequences.ReciprocalBealAndQuadratics`.
-/

namespace Bridge.Beal

open TensorConsequences.ReciprocalBealAndQuadratics

theorem bealConjecture_bridge :
    TensorConsequences.ReciprocalBealAndQuadratics.OAI.bealConjecture :=
  BealConjecture.beal_conjecture

theorem verified_asymmetric_egyptian_beal
    {a b c x z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : 2 < x) (hz : 2 < z)
    (heq : (a ^ x + b) * c ^ z = a ^ x * b) :
    1 < Finset.gcd {a, b, c} id :=
  asymmetric_egyptian_beal bealConjecture_bridge ha hb hc hx hz heq

theorem verified_reciprocal_beal
    {a b c x y z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : 2 < x) (hy : 2 < y) (hz : 2 < z)
    (heq : (1 : ℚ) / (a ^ x : ℚ) + 1 / (b ^ y : ℚ) = 1 / (c ^ z : ℚ)) :
    1 < Finset.gcd {a, b, c} id :=
  reciprocal_beal bealConjecture_bridge ha hb hc hx hy hz heq

theorem verified_lenstra_inverse_fermat
    {a b c n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 2 < n) :
    (1 : ℚ) / (a ^ n : ℚ) + 1 / (b ^ n : ℚ) ≠ 1 / (c ^ n : ℚ) :=
  lenstra_inverse_fermat bealConjecture_bridge ha hb hc hn

theorem verified_no_square_pow_add_four_pow
    {c w d : ℤ} {r k : ℕ} (hc : c ≠ 0) (hw : w ≠ 0)
    (hcop : IsCoprime c w) (hr : 2 < r) (hk : 2 < k) :
    c ^ (2 * r) + 4 * w ^ k ≠ d ^ 2 ∧ c ^ (2 * r) - 4 * w ^ k ≠ d ^ 2 :=
  no_square_pow_add_four_pow bealConjecture_bridge hc hw hcop hr hk

theorem verified_irreducible_quadratic_pow_coeffs
    {c w : ℤ} {r k : ℕ} (hc : c ≠ 0) (hw : w ≠ 0)
    (hcop : IsCoprime c w) (hr : 2 < r) (hk : 2 < k) :
    Irreducible
        (Polynomial.X ^ 2 + Polynomial.C (c ^ r : ℚ) * Polynomial.X + Polynomial.C (w ^ k : ℚ)) ∧
      Irreducible
        (Polynomial.X ^ 2 + Polynomial.C (c ^ r : ℚ) * Polynomial.X - Polynomial.C (w ^ k : ℚ)) :=
  irreducible_quadratic_pow_coeffs bealConjecture_bridge hc hw hcop hr hk

theorem verified_matrix_two_pow_tr_det_no_rat_eigenvalue
    {M : Matrix (Fin 2) (Fin 2) ℤ} {c w : ℤ} {r k : ℕ}
    (hc : c ≠ 0) (hw : w ≠ 0) (hcop : IsCoprime c w) (hr : 2 < r) (hk : 2 < k)
    (htr : M.trace = c ^ r) (hdet : M.det = w ^ k ∨ M.det = -(w ^ k)) :
    ∀ lam : ℚ, (M.map (Int.castRingHom ℚ)).charpoly.eval lam ≠ 0 :=
  matrix_two_pow_tr_det_no_rat_eigenvalue bealConjecture_bridge hc hw hcop hr hk M htr hdet

theorem verified_elliptic_curve_pow_no_full_two_torsion
    {c w s : ℤ} {r k : ℕ} (hs : s = 1 ∨ s = -1) (hc : c ≠ 0) (hw : w ≠ 0)
    (hcop : IsCoprime c w) (hr : 2 < r) (hk : 2 < k) :
    let W : WeierstrassCurve ℚ :=
      { a₁ := 0, a₂ := c ^ r, a₃ := 0, a₄ := s * w ^ k, a₆ := 0 }
    W.Δ ≠ 0 ∧ ¬ IsSquare W.Δ ∧
      ∀ x : ℚ, x ^ 3 + (c ^ r : ℚ) * x ^ 2 + (s * w ^ k : ℚ) * x = 0 ↔ x = 0 :=
  elliptic_curve_pow_no_full_two_torsion bealConjecture_bridge hs hc hw hcop hr hk

end Bridge.Beal
