module

public import Mathlib

/-!
# Reciprocal Beal Conjecture, Asymmetric Egyptian Fractions, and Coprime Power Quadratics

Assuming OpenAI's `bealConjecture` (`ComparatorChallenges/Beal.lean`, placed in `OAI`), we prove:

1. **Asymmetric Egyptian-Fraction Obstruction & Reciprocal Beal (generalizing Lenstra 1992):**
   - `asymmetric_egyptian_beal`: `(a ^ x + b) * c ^ z = a ^ x * b` with `a, b, c ≠ 0` and
     `x, z > 2` implies `1 < Finset.gcd {a, b, c} id`.
   - `asymmetric_egyptian_beal_rat` and `reciprocal_beal`: rational reciprocal forms
     `1 / a^x + 1 / b = 1 / c^z` and `1 / a^x + 1 / b^y = 1 / c^z` (`x, y, z > 2`).
   - `lenstra_inverse_fermat`: for `n > 2`, there are no positive integer solutions `a, b, c ≠ 0`
     to `1 / a^n + 1 / b^n = 1 / c^n` (obtained by dividing out `g = gcd(a, b, c)`).
   - Sharpness witnesses for `x = 2`, `x = y = z = 2`, and non-coprime triples.

2. **Irreducibility of Coprime Perfect-Power Quadratics, Zero-Exception $Y^2 = X^{2r} \pm 4 Z^k$,
   Matrix Eigenvalues & Elliptic Curve 2-Torsion:**
   - `no_square_pow_add_four_pow`: for coprime nonzero `c, w : ℤ` and `r, k > 2`,
     `c ^ (2 * r) + 4 * w ^ k ≠ d ^ 2` and `c ^ (2 * r) - 4 * w ^ k ≠ d ^ 2`.
   - `irreducible_quadratic_pow_coeffs`: `X^2 + c^r X ± w^k` is irreducible over `ℚ`.
   - `matrix_two_pow_tr_det_no_rat_eigenvalue`: a `2 × 2` integer matrix with trace `c^r` and
     determinant `± w^k` has no rational eigenvalues.
   - `elliptic_curve_pow_no_full_two_torsion`: the elliptic curve `y^2 = x^3 + c^r x^2 ± w^k x`
     has `Δ ≠ 0`, non-square discriminant `¬ IsSquare W.Δ`, and trivial rational 2-torsion.
   - Sharpness witnesses for `r = 2` (`+`) and `k = 2` (`-`).
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.ReciprocalBealAndQuadratics

/-! ## Verbatim Upstream Interface (`ComparatorChallenges/Beal.lean`) -/

namespace OAI

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A ^ x + B ^ y = C ^ z → 1 < Finset.gcd {A, B, C} id

end OAI

/-! ## Shared Helpers -/

section Helpers

private lemma nat_coprime_of_no_prime {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → False) : Nat.Coprime a b := by
  by_contra hnc
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hnc
  exact h p hp (hpd.trans (Nat.gcd_dvd_left a b)) (hpd.trans (Nat.gcd_dvd_right a b))

private lemma finset_gcd_eq_one_of_coprime_two {a b c : ℕ} (h : Nat.Coprime a b) :
    Finset.gcd {a, b, c} id = 1 := by
  have hdvd : Finset.gcd {a, b, c} id ∣ Nat.gcd a b := by
    refine Nat.dvd_gcd ?_ ?_
    · exact Finset.gcd_dvd (by simp)
    · exact Finset.gcd_dvd (by simp)
  rw [h.gcd_eq_one] at hdvd
  exact Nat.eq_one_of_dvd_one hdvd

private lemma exists_eq_pow_left_of_coprime_mul_eq_pow :
    ∀ {n u v z : ℕ}, u ≠ 0 → v ≠ 0 → Nat.Coprime u v → u * v = z ^ n → ∃ a, u = a ^ n := by
  intro n u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v z hu hv huv hmul
    by_cases hn : n = 0
    · subst hn
      rw [pow_zero] at hmul
      exact ⟨1, Nat.eq_one_of_dvd_one ⟨v, hmul.symm⟩⟩
    by_cases hu1 : u = 1
    · subst hu1; exact ⟨1, (one_pow n).symm⟩
    set p := u.minFac
    have hp : p.Prime := Nat.minFac_prime hu1
    have hpu : p ∣ u := Nat.minFac_dvd u
    have hpv : ¬ p ∣ v := fun hdv =>
      hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hpu hdv)
    have hpz : p ∣ z := hp.dvd_of_dvd_pow (hmul ▸ hpu.trans (dvd_mul_right u v))
    obtain ⟨z', rfl⟩ := hpz
    have hpn_dvd_mul : p ^ n ∣ u * v := by
      rw [hmul, mul_pow]
      exact dvd_mul_right _ _
    have hcop_pn_v : Nat.Coprime (p ^ n) v := by
      refine nat_coprime_of_no_prime fun q hq hqp hqv => ?_
      have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
      exact hpv (hqp' ▸ hqv)
    have hpn_dvd_u : p ^ n ∣ u := hcop_pn_v.dvd_of_dvd_mul_right hpn_dvd_mul
    obtain ⟨u', hu'⟩ := hpn_dvd_u
    have hu'_ne : u' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hu'; exact hu hu'
    have hpn_gt : 1 < p ^ n := one_lt_pow₀ hp.one_lt hn
    have hu'_lt : u' < u := by
      rw [hu']
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hu'_ne) hpn_gt
    have huv' : Nat.Coprime u' v := by
      refine nat_coprime_of_no_prime fun q hq hqu' hqv => ?_
      exact hq.not_dvd_one
        (huv.gcd_eq_one ▸ Nat.dvd_gcd (hqu'.trans ⟨p ^ n, by rw [hu', mul_comm]⟩) hqv)
    have hmul' : u' * v = z' ^ n := by
      have hpn_pos : 0 < p ^ n := pow_pos hp.pos n
      apply Nat.mul_left_cancel hpn_pos
      calc
        p ^ n * (u' * v) = (p ^ n * u') * v := by ring
        _ = u * v := by rw [← hu']
        _ = (p * z') ^ n := hmul
        _ = p ^ n * z' ^ n := mul_pow p z' n
    obtain ⟨a', ha'⟩ := ih u' hu'_lt hu'_ne hv huv' hmul'
    exact ⟨p * a', by rw [hu', ha', mul_pow]⟩

private lemma exists_eq_pow_of_coprime_mul_eq_pow {x y z n : ℕ}
    (hcop : Nat.Coprime x y) (hxy : x * y = z ^ n) :
    (∃ a, x = a ^ n) ∧ (∃ b, y = b ^ n) := by
  by_cases hn : n = 0
  · subst hn
    rw [pow_zero] at hxy
    exact ⟨⟨1, Nat.eq_one_of_dvd_one ⟨y, hxy.symm⟩⟩,
      ⟨1, Nat.eq_one_of_dvd_one ⟨x, by rw [mul_comm] at hxy; exact hxy.symm⟩⟩⟩
  by_cases hz : z = 0
  · subst hz
    rw [zero_pow hn] at hxy
    rcases Nat.mul_eq_zero.mp hxy with rfl | rfl
    · rw [Nat.coprime_zero_left] at hcop
      subst hcop
      exact ⟨⟨0, (zero_pow hn).symm⟩, ⟨1, (one_pow n).symm⟩⟩
    · rw [Nat.coprime_zero_right] at hcop
      subst hcop
      exact ⟨⟨1, (one_pow n).symm⟩, ⟨0, (zero_pow hn).symm⟩⟩
  have hxy_ne : x * y ≠ 0 := by rw [hxy]; exact pow_ne_zero n hz
  exact ⟨exists_eq_pow_left_of_coprime_mul_eq_pow (left_ne_zero_of_mul hxy_ne)
      (right_ne_zero_of_mul hxy_ne) hcop hxy,
    exists_eq_pow_left_of_coprime_mul_eq_pow (right_ne_zero_of_mul hxy_ne)
      (left_ne_zero_of_mul hxy_ne) hcop.symm (by rw [mul_comm, hxy])⟩

end Helpers

/-! ## Part 1: Asymmetric Egyptian-Fraction Obstruction & Reciprocal Beal -/

section ReciprocalBeal

/-- **Asymmetric Egyptian-Fraction Obstruction:** assuming Beal's conjecture, any positive
integer solution to `(a ^ x + b) * c ^ z = a ^ x * b` with `x, z > 2` has `gcd(a, b, c) > 1`. -/
theorem asymmetric_egyptian_beal (hBeal : OAI.bealConjecture)
    {a b c x z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : 2 < x) (hz : 2 < z) (h : (a ^ x + b) * c ^ z = a ^ x * b) :
    1 < Finset.gcd {a, b, c} id := by
  by_contra hle
  have hgcd_ne : Finset.gcd {a, b, c} id ≠ 0 := by
    intro h0
    have hd : Finset.gcd {a, b, c} id ∣ a := Finset.gcd_dvd (by simp)
    rw [h0, zero_dvd_iff] at hd
    exact ha hd
  have hgcd1 : Finset.gcd {a, b, c} id = 1 := by omega
  set D := Nat.gcd (a ^ x) (c ^ z)
  have hD_pos : 0 < D := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (pow_ne_zero x ha))
  set A₁ := a ^ x / D
  set C₁ := c ^ z / D
  have hA₁_mul : D * A₁ = a ^ x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hC₁_mul : D * C₁ = c ^ z := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcopAC : Nat.Coprime A₁ C₁ := Nat.coprime_div_gcd_div_gcd hD_pos
  have hA₁_pos : 0 < A₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hA₁_mul; exact pow_ne_zero x ha hA₁_mul.symm
  have hC₁_pos : 0 < C₁ := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hC₁_mul; exact pow_ne_zero z hc hC₁_mul.symm
  have hcopDb : Nat.Coprime D b := by
    refine nat_coprime_of_no_prime fun p hp hpD hpb => ?_
    have hpa : p ∣ a := hp.dvd_of_dvd_pow (hpD.trans (Nat.gcd_dvd_left _ _))
    have hpc : p ∣ c := hp.dvd_of_dvd_pow (hpD.trans (Nat.gcd_dvd_right _ _))
    have hpg : p ∣ Finset.gcd {a, b, c} id := by
      refine Finset.dvd_gcd fun y hy => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    rw [hgcd1] at hpg
    exact hp.not_dvd_one hpg
  have hscaled : D * (D * A₁ * C₁ + b * C₁) = D * (b * A₁) := by
    calc
      D * (D * A₁ * C₁ + b * C₁) = (D * A₁ + b) * (D * C₁) := by ring
      _ = (a ^ x + b) * c ^ z := by rw [hA₁_mul, hC₁_mul]
      _ = a ^ x * b := h
      _ = D * (b * A₁) := by rw [← hA₁_mul]; ring
  have hmul_eq : D * A₁ * C₁ + b * C₁ = b * A₁ := Nat.mul_left_cancel hD_pos hscaled
  have hC₁_lt_A₁ : C₁ < A₁ := by
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    have hpos : 0 < D * A₁ * C₁ := Nat.mul_pos (Nat.mul_pos hD_pos hA₁_pos) hC₁_pos
    have hlt : b * C₁ < b * A₁ := by omega
    exact (Nat.mul_lt_mul_left hb_pos).mp hlt
  have hdiff : D * (A₁ * C₁) = b * (A₁ - C₁) := by
    zify [hC₁_lt_A₁.le] at hmul_eq ⊢
    linarith
  have hdvd_b : A₁ * C₁ ∣ b := by
    have hcop_A : Nat.Coprime A₁ (A₁ - C₁) := by
      refine nat_coprime_of_no_prime fun p hp hpA hpdiff => ?_
      have hpC : p ∣ C₁ := by
        have := Nat.dvd_sub hpA hpdiff
        rwa [Nat.sub_sub_self hC₁_lt_A₁.le] at this
      exact hp.not_dvd_one (hcopAC.gcd_eq_one ▸ Nat.dvd_gcd hpA hpC)
    have hcop_C : Nat.Coprime C₁ (A₁ - C₁) := by
      refine nat_coprime_of_no_prime fun p hp hpC hpdiff => ?_
      have hpA : p ∣ A₁ := by
        have := Nat.dvd_add hpdiff hpC
        rwa [Nat.sub_add_cancel hC₁_lt_A₁.le] at this
      exact hp.not_dvd_one (hcopAC.gcd_eq_one ▸ Nat.dvd_gcd hpA hpC)
    have hmul_dvd : A₁ * C₁ ∣ (A₁ - C₁) * b := ⟨D, by
      calc
        (A₁ - C₁) * b = b * (A₁ - C₁) := mul_comm _ _
        _ = D * (A₁ * C₁) := hdiff.symm
        _ = A₁ * C₁ * D := mul_comm _ _⟩
    exact (hcop_A.mul_left hcop_C).dvd_of_dvd_mul_left hmul_dvd
  obtain ⟨k, hbk⟩ := hdvd_b
  have hk_eq : D = k * (A₁ - C₁) := by
    have hAC_pos : 0 < A₁ * C₁ := Nat.mul_pos hA₁_pos hC₁_pos
    apply Nat.mul_right_cancel hAC_pos
    calc
      D * (A₁ * C₁) = b * (A₁ - C₁) := hdiff
      _ = A₁ * C₁ * k * (A₁ - C₁) := by rw [hbk]
      _ = k * (A₁ - C₁) * (A₁ * C₁) := by ring
  have hk1 : k = 1 := by
    have hkD : k ∣ D := ⟨A₁ - C₁, hk_eq⟩
    have hkb : k ∣ b := ⟨A₁ * C₁, by rw [hbk, mul_comm]⟩
    exact Nat.eq_one_of_dvd_one (hcopDb.gcd_eq_one ▸ Nat.dvd_gcd hkD hkb)
  rw [hk1, one_mul] at hk_eq
  have hsum : D + C₁ = A₁ := by omega
  have hcopDA : Nat.Coprime D A₁ := by
    refine nat_coprime_of_no_prime fun p hp hpD hpA => ?_
    have hpC : p ∣ C₁ := by
      have := Nat.dvd_sub hpA hpD
      rwa [← hsum, Nat.add_sub_cancel_left] at this
    exact hp.not_dvd_one (hcopAC.gcd_eq_one ▸ Nat.dvd_gcd hpA hpC)
  have hcopDC : Nat.Coprime D C₁ := by
    refine nat_coprime_of_no_prime fun p hp hpD hpC => ?_
    have hpA : p ∣ A₁ := hsum ▸ dvd_add hpD hpC
    exact hp.not_dvd_one (hcopAC.gcd_eq_one ▸ Nat.dvd_gcd hpA hpC)
  obtain ⟨⟨u, hu_eq⟩, ⟨v, hv_eq⟩⟩ := exists_eq_pow_of_coprime_mul_eq_pow hcopDA hA₁_mul
  obtain ⟨_, ⟨w, hw_eq⟩⟩ := exists_eq_pow_of_coprime_mul_eq_pow hcopDC hC₁_mul
  have hu_ne : u ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hu_eq
    rw [hu_eq] at hD_pos
    exact lt_irrefl 0 hD_pos
  have hv_ne : v ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hv_eq
    rw [hv_eq] at hA₁_pos
    exact lt_irrefl 0 hA₁_pos
  have hw_ne : w ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega)] at hw_eq
    rw [hw_eq] at hC₁_pos
    exact lt_irrefl 0 hC₁_pos
  have hbeal_eq : u ^ x + w ^ z = v ^ x := by rw [← hu_eq, ← hw_eq, ← hv_eq]; exact hsum
  have hgt := hBeal hu_ne hw_ne hv_ne hx hz hx hbeal_eq
  have hcop_uw : Nat.Coprime u w := by
    refine nat_coprime_of_no_prime fun p hp hpu hpw => ?_
    have hpD : p ∣ D := hu_eq ▸ dvd_pow hpu (by omega)
    have hpC : p ∣ C₁ := hw_eq ▸ dvd_pow hpw (by omega)
    exact hp.not_dvd_one (hcopDC.gcd_eq_one ▸ Nat.dvd_gcd hpD hpC)
  rw [finset_gcd_eq_one_of_coprime_two hcop_uw] at hgt
  exact lt_irrefl 1 hgt

/-- Rational form of `asymmetric_egyptian_beal`. -/
theorem asymmetric_egyptian_beal_rat (hBeal : OAI.bealConjecture)
    {a b c x z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : 2 < x) (hz : 2 < z)
    (h : (1 : ℚ) / (a ^ x : ℚ) + 1 / (b : ℚ) = 1 / (c ^ z : ℚ)) :
    1 < Finset.gcd {a, b, c} id := by
  have haq : (a : ℚ) ^ x ≠ 0 := pow_ne_zero x (Nat.cast_ne_zero.mpr ha)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hcq : (c : ℚ) ^ z ≠ 0 := pow_ne_zero z (Nat.cast_ne_zero.mpr hc)
  have hq : (((a ^ x + b) * c ^ z : ℕ) : ℚ) = ((a ^ x * b : ℕ) : ℚ) := by
    push_cast
    field_simp at h
    linarith
  exact asymmetric_egyptian_beal hBeal ha hb hc hx hz (Nat.cast_injective hq)

/-- **Reciprocal Beal Theorem:** assuming Beal's conjecture, any positive integer solution
to `1 / a^x + 1 / b^y = 1 / c^z` with `x, y, z > 2` satisfies `gcd(a, b, c) > 1`. -/
theorem reciprocal_beal (hBeal : OAI.bealConjecture)
    {a b c x y z : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : 2 < x) (_hy : 2 < y) (hz : 2 < z)
    (h : (1 : ℚ) / (a ^ x : ℚ) + 1 / (b ^ y : ℚ) = 1 / (c ^ z : ℚ)) :
    1 < Finset.gcd {a, b, c} id := by
  have hby : b ^ y ≠ 0 := pow_ne_zero y hb
  have hq : (1 : ℚ) / (a ^ x : ℚ) + 1 / ((b ^ y : ℕ) : ℚ) = 1 / (c ^ z : ℚ) := by
    push_cast; exact h
  have hgt := asymmetric_egyptian_beal_rat hBeal ha hby hc hx hz hq
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
  have hpa : p ∣ a := hpdvd.trans (Finset.gcd_dvd (by simp))
  have hpby : p ∣ b ^ y := hpdvd.trans (Finset.gcd_dvd (by simp))
  have hpc : p ∣ c := hpdvd.trans (Finset.gcd_dvd (by simp))
  have hpb : p ∣ b := hp.dvd_of_dvd_pow hpby
  have hpg : p ∣ Finset.gcd {a, b, c} id := by
    refine Finset.dvd_gcd fun t ht => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => by
    have hd : Finset.gcd {a, b, c} id ∣ a := Finset.gcd_dvd (by simp)
    rw [h0, zero_dvd_iff] at hd; exact ha hd) hpg)

/-- **Lenstra's Inverse Fermat Theorem (1992):** assuming Beal's conjecture, for any `n > 2`,
there are no positive integer solutions to `1 / a^n + 1 / b^n = 1 / c^n`. -/
theorem lenstra_inverse_fermat (hBeal : OAI.bealConjecture)
    {a b c n : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hn : 2 < n) :
    (1 : ℚ) / (a ^ n : ℚ) + 1 / (b ^ n : ℚ) ≠ 1 / (c ^ n : ℚ) := by
  intro heq
  set g := Finset.gcd {a, b, c} id
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 => by
    have hd : g ∣ a := Finset.gcd_dvd (by simp)
    rw [h0, zero_dvd_iff] at hd; exact ha hd
  have hga : g ∣ a := Finset.gcd_dvd (by simp)
  have hgb : g ∣ b := Finset.gcd_dvd (by simp)
  have hgc : g ∣ c := Finset.gcd_dvd (by simp)
  set a' := a / g
  set b' := b / g
  set c' := c / g
  have ha' : a' ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hga) hg_pos).ne'
  have hb' : b' ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hgb) hg_pos).ne'
  have hc' : c' ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hgc) hg_pos).ne'
  have ha_eq : (a : ℚ) = (g : ℚ) * (a' : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' hga).symm
  have hb_eq : (b : ℚ) = (g : ℚ) * (b' : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' hgb).symm
  have hc_eq : (c : ℚ) = (g : ℚ) * (c' : ℚ) := by exact_mod_cast (Nat.mul_div_cancel' hgc).symm
  have hgn_ne : (g : ℚ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hg_pos.ne')
  have heq' : (1 : ℚ) / (a' ^ n : ℚ) + 1 / (b' ^ n : ℚ) = 1 / (c' ^ n : ℚ) := by
    rw [ha_eq, hb_eq, hc_eq] at heq
    have hmul := congrArg (fun t => (g : ℚ) ^ n * t) heq
    rw [mul_add] at hmul
    have s1 : (g : ℚ) ^ n * (1 / ((g : ℚ) * (a' : ℚ)) ^ n) = 1 / (a' : ℚ) ^ n := by
      rw [mul_pow]; field_simp [hgn_ne]
    have s2 : (g : ℚ) ^ n * (1 / ((g : ℚ) * (b' : ℚ)) ^ n) = 1 / (b' : ℚ) ^ n := by
      rw [mul_pow]; field_simp [hgn_ne]
    have s3 : (g : ℚ) ^ n * (1 / ((g : ℚ) * (c' : ℚ)) ^ n) = 1 / (c' : ℚ) ^ n := by
      rw [mul_pow]; field_simp [hgn_ne]
    rwa [s1, s2, s3] at hmul
  have hgt := reciprocal_beal hBeal ha' hb' hc' hn hn hn heq'
  have hgcd'_one : Finset.gcd {a', b', c'} id = 1 := by
    by_contra hne
    have hgt' : 1 < Finset.gcd {a', b', c'} id := by
      have hne0 : Finset.gcd {a', b', c'} id ≠ 0 := fun h0 => by
        have hd : Finset.gcd {a', b', c'} id ∣ a' :=
          Finset.gcd_dvd (Finset.mem_insert_self a' _)
        rw [h0, zero_dvd_iff] at hd; exact ha' hd
      omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgt'.ne'
    have hpa' : p ∣ a' := hpd.trans (Finset.gcd_dvd (Finset.mem_insert_self a' _))
    have hpb' : p ∣ b' :=
      hpd.trans (Finset.gcd_dvd (Finset.mem_insert_of_mem (Finset.mem_insert_self b' _)))
    have hpc' : p ∣ c' := hpd.trans (Finset.gcd_dvd
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c'))))
    have hpg : g * p ∣ g := by
      refine Finset.dvd_gcd fun t ht => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · rw [← Nat.mul_div_cancel' hga]; exact Nat.mul_dvd_mul_left g hpa'
      · rw [← Nat.mul_div_cancel' hgb]; exact Nat.mul_dvd_mul_left g hpb'
      · rw [← Nat.mul_div_cancel' hgc]; exact Nat.mul_dvd_mul_left g hpc'
    have hp1 : p ∣ 1 := by
      obtain ⟨k, hk⟩ := hpg
      exact ⟨k, Nat.mul_left_cancel hg_pos (by linarith)⟩
    exact hp.not_dvd_one hp1
  rw [hgcd'_one] at hgt
  exact lt_irrefl 1 hgt

/-- Sharpness witness for `asymmetric_egyptian_beal_rat` when `x = 2`. -/
theorem asymmetric_egyptian_sharpness :
    (1 : ℚ) / 3 ^ 2 + 1 / 72 = 1 / 2 ^ 3 ∧ Finset.gcd {3, 72, 2} id = 1 := by
  constructor <;> [norm_num; decide]

/-- Sharpness witness for `reciprocal_beal` when `x = y = z = 2`. -/
theorem reciprocal_beal_exponent_two_sharpness :
    (1 : ℚ) / 15 ^ 2 + 1 / 20 ^ 2 = 1 / 12 ^ 2 ∧ Finset.gcd {15, 20, 12} id = 1 := by
  constructor <;> [norm_num; decide]

/-- Sharpness witness for `reciprocal_beal` when the triple is not coprime. -/
theorem reciprocal_beal_noncoprime_sharpness :
    (1 : ℚ) / 2 ^ 4 + 1 / 2 ^ 4 = 1 / 2 ^ 3 ∧ 1 < Finset.gcd {2, 2, 2} id := by
  constructor <;> [norm_num; decide]

end ReciprocalBeal

/-! ## Part 2: Zero-Exception $Y^2 = X^{2r} \pm 4 Z^k$, Irreducible Quadratics,
    Matrix Eigenvalues & Elliptic Curve 2-Torsion -/

section PowerQuadratics

open Polynomial

private lemma sign_cases_beal (hBeal : OAI.bealConjecture)
    {a b c w : ℤ} {r k : ℕ} (hc : c ≠ 0) (hw : w ≠ 0) (hcop : IsCoprime c w)
    (hr : 2 < r) (hk : 2 < k) (hdiff : b - a = c ^ r)
    (hprod : a * b = w ^ k ∨ a * b = -(w ^ k)) : False := by
  have hab_abs : a.natAbs * b.natAbs = w.natAbs ^ k := by
    rw [← Int.natAbs_mul]
    rcases hprod with h | h <;> rw [h]
    · exact Int.natAbs_pow w k
    · rw [Int.natAbs_neg]; exact Int.natAbs_pow w k
  have hcw_nat : Nat.Coprime c.natAbs w.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hcop_ab : Nat.Coprime a.natAbs b.natAbs := by
    refine nat_coprime_of_no_prime fun p hp hpa hpb => ?_
    have hpa_z : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
    have hpb_z : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
    have hpc_z : (p : ℤ) ∣ c ^ r := hdiff ▸ dvd_sub hpb_z hpa_z
    have hpc_n : p ∣ c.natAbs ^ r := by
      rw [← Int.natAbs_pow]
      exact Int.natCast_dvd.mp hpc_z
    have hpc : p ∣ c.natAbs := hp.dvd_of_dvd_pow hpc_n
    have hpw_n : p ∣ w.natAbs ^ k := by
      rw [← hab_abs]
      exact hpa.trans (dvd_mul_right _ _)
    have hpw : p ∣ w.natAbs := hp.dvd_of_dvd_pow hpw_n
    exact hp.not_dvd_one (hcw_nat.gcd_eq_one ▸ Nat.dvd_gcd hpc hpw)
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := exists_eq_pow_of_coprime_mul_eq_pow hcop_ab hab_abs
  set C := c.natAbs
  have ha_ne : a.natAbs ≠ 0 :=
    left_ne_zero_of_mul (by rw [hab_abs]; exact pow_ne_zero k (Int.natAbs_ne_zero.mpr hw))
  have hb_ne : b.natAbs ≠ 0 :=
    right_ne_zero_of_mul (by rw [hab_abs]; exact pow_ne_zero k (Int.natAbs_ne_zero.mpr hw))
  have hA_ne : A ≠ 0 := fun h0 => by subst h0; rw [zero_pow (by omega)] at hA; exact ha_ne hA
  have hB_ne : B ≠ 0 := fun h0 => by subst h0; rw [zero_pow (by omega)] at hB; exact hb_ne hB
  have hC_ne : C ≠ 0 := Int.natAbs_ne_zero.mpr hc
  have hcopAB : Nat.Coprime A B := by
    refine nat_coprime_of_no_prime fun p hp hpA hpB => ?_
    have hpa : p ∣ a.natAbs := hA ▸ dvd_pow hpA (by omega)
    have hpb : p ∣ b.natAbs := hB ▸ dvd_pow hpB (by omega)
    exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  have ha_sign : a = (A ^ k : ℕ) ∨ a = -((A ^ k : ℕ) : ℤ) := by
    rw [← hA]
    rcases Int.natAbs_eq a with h | h <;> [left; right] <;> exact h
  have hb_sign : b = (B ^ k : ℕ) ∨ b = -((B ^ k : ℕ) : ℤ) := by
    rw [← hB]
    rcases Int.natAbs_eq b with h | h <;> [left; right] <;> exact h
  have hcr_sign : c ^ r = (C ^ r : ℕ) ∨ c ^ r = -((C ^ r : ℕ) : ℤ) := by
    have hcr_abs : (c ^ r).natAbs = C ^ r := Int.natAbs_pow c r
    rw [← hcr_abs]
    rcases Int.natAbs_eq (c ^ r) with h | h <;> [left; right] <;> exact h
  have hAk_pos : 0 < A ^ k := Nat.pos_of_ne_zero (pow_ne_zero k hA_ne)
  have hBk_pos : 0 < B ^ k := Nat.pos_of_ne_zero (pow_ne_zero k hB_ne)
  have hCr_pos : 0 < C ^ r := Nat.pos_of_ne_zero (pow_ne_zero r hC_ne)
  have hbeal_cases : A ^ k + B ^ k = C ^ r ∨ A ^ k + C ^ r = B ^ k ∨ B ^ k + C ^ r = A ^ k := by
    rcases ha_sign with ha_s | ha_s <;> rcases hb_sign with hb_s | hb_s <;>
      rcases hcr_sign with hc_s | hc_s <;> rw [ha_s, hb_s, hc_s] at hdiff <;> omega
  rcases hbeal_cases with heq | heq | heq
  · have hgt := hBeal hA_ne hB_ne hC_ne hk hk hr heq
    rw [finset_gcd_eq_one_of_coprime_two hcopAB] at hgt
    exact lt_irrefl 1 hgt
  · have hgt := hBeal hA_ne hC_ne hB_ne hk hr hk heq
    have hgcd1 : Finset.gcd {A, C, B} id = 1 := by
      refine Nat.eq_one_of_dvd_one (hcopAB.gcd_eq_one ▸ Nat.dvd_gcd ?_ ?_)
      · exact Finset.gcd_dvd (by simp)
      · exact Finset.gcd_dvd (by simp)
    rw [hgcd1] at hgt
    exact lt_irrefl 1 hgt
  · have hgt := hBeal hB_ne hC_ne hA_ne hk hr hk heq
    have hgcd1 : Finset.gcd {B, C, A} id = 1 := by
      refine Nat.eq_one_of_dvd_one (hcopAB.symm.gcd_eq_one ▸ Nat.dvd_gcd ?_ ?_)
      · exact Finset.gcd_dvd (by simp)
      · exact Finset.gcd_dvd (by simp)
    rw [hgcd1] at hgt
    exact lt_irrefl 1 hgt

/-- **Zero-Exception Theorem for $Y^2 = X^{2r} \pm 4 Z^k$:** assuming Beal's conjecture,
for coprime nonzero integers `c, w` and `r, k > 2`, neither `c^(2r) + 4 w^k` nor
`c^(2r) - 4 w^k` is a square. -/
theorem no_square_pow_add_four_pow (hBeal : OAI.bealConjecture)
    {c w d : ℤ} (hc : c ≠ 0) (hw : w ≠ 0) (hcop : IsCoprime c w)
    {r k : ℕ} (hr : 2 < r) (hk : 2 < k) :
    c ^ (2 * r) + 4 * w ^ k ≠ d ^ 2 ∧ c ^ (2 * r) - 4 * w ^ k ≠ d ^ 2 := by
  suffices hmain : ∀ s : ℤ, s = 1 ∨ s = -1 → c ^ (2 * r) + s * (4 * w ^ k) ≠ d ^ 2 from
    ⟨fun h => hmain 1 (Or.inl rfl) (by linarith),
      fun h => hmain (-1) (Or.inr rfl) (by linarith)⟩
  intro s hs heq
  have hfact : (d - c ^ r) * (d + c ^ r) = s * (4 * w ^ k) := by
    have hcr2 : (c ^ r) ^ 2 = c ^ (2 * r) := by rw [← pow_mul, mul_comm]
    linarith [show (d - c ^ r) * (d + c ^ r) = d ^ 2 - (c ^ r) ^ 2 by ring]
  have heven_prod : Even ((d - c ^ r) * (d + c ^ r)) := by
    rw [hfact]
    exact ⟨s * (2 * w ^ k), by ring⟩
  have heven_u : Even (d - c ^ r) := by
    rcases Int.even_mul.mp heven_prod with hu | hv
    · exact hu
    · obtain ⟨m, hm⟩ := hv
      exact ⟨m - c ^ r, by linarith⟩
  have heven_v : Even (d + c ^ r) := by
    obtain ⟨m, hm⟩ := heven_u
    exact ⟨m + c ^ r, by linarith⟩
  obtain ⟨a, ha⟩ := heven_u
  obtain ⟨b, hb⟩ := heven_v
  have ha' : d - c ^ r = 2 * a := by linarith
  have hb' : d + c ^ r = 2 * b := by linarith
  have hdiff : b - a = c ^ r := by linarith
  have hprod4 : 4 * (a * b) = s * (4 * w ^ k) := by
    calc
      4 * (a * b) = (2 * a) * (2 * b) := by ring
      _ = (d - c ^ r) * (d + c ^ r) := by rw [← ha', ← hb']
      _ = s * (4 * w ^ k) := hfact
  have hprod : a * b = w ^ k ∨ a * b = -(w ^ k) := by
    rcases hs with rfl | rfl
    · left; linarith
    · right; linarith
  exact sign_cases_beal hBeal hc hw hcop hr hk hdiff hprod

private lemma int_of_rat_sq_eq_int {q : ℚ} {N : ℤ} (h : q ^ 2 = (N : ℚ)) :
    ∃ d : ℤ, q = (d : ℚ) := by
  have hq : (q.num : ℚ) ^ 2 = (N : ℚ) * (q.den : ℚ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hrat := q.num_div_den
    rw [← hrat, div_pow] at h
    field_simp [hden] at h
    linarith
  have hqz : q.num ^ 2 = N * (q.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨N * (q.den : ℤ), by linarith⟩
  have hcop : IsCoprime q.num (q.den : ℤ) := Int.isCoprime_iff_nat_coprime.mpr q.reduced
  have hden1 : q.den = 1 := by
    have h1 : (q.den : ℤ) ∣ 1 := by
      have hcop2 : IsCoprime (q.num ^ 2) (q.den : ℤ) := hcop.pow_left
      exact hcop2.symm.dvd_of_dvd_mul_left (by simpa using hdvd)
    have hden_pos : 0 < q.den := q.pos
    have : (q.den : ℤ) = 1 := Int.eq_one_of_dvd_one (by omega) h1
    exact_mod_cast this
  refine ⟨q.num, ?_⟩
  rw [← q.num_div_den, hden1]
  simp

private lemma quadratic_no_rat_root (hBeal : OAI.bealConjecture)
    {c w s : ℤ} (hs : s = 1 ∨ s = -1) (hc : c ≠ 0) (hw : w ≠ 0)
    (hcop : IsCoprime c w) {r k : ℕ} (hr : 2 < r) (hk : 2 < k) :
    ∀ x : ℚ, x ^ 2 + (c ^ r : ℚ) * x + (s * w ^ k : ℚ) ≠ 0 := by
  intro x hx
  have hsq : (2 * x + (c ^ r : ℚ)) ^ 2 = (((c ^ (2 * r) - 4 * s * w ^ k : ℤ)) : ℚ) := by
    push_cast
    have hcr2 : ((c : ℚ) ^ r) ^ 2 = (c : ℚ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
    linarith
  obtain ⟨d, hd⟩ := int_of_rat_sq_eq_int hsq
  have hd2 : d ^ 2 = c ^ (2 * r) - 4 * s * w ^ k := by
    have : ((d ^ 2 : ℤ) : ℚ) = ((c ^ (2 * r) - 4 * s * w ^ k : ℤ) : ℚ) := by
      push_cast; rw [← hd, hsq]; push_cast; ring
    exact Int.cast_injective this
  have hno := no_square_pow_add_four_pow hBeal hc hw hcop hr hk (d := d)
  rcases hs with rfl | rfl
  · exact hno.2 (by linarith)
  · exact hno.1 (by linarith)

private lemma monic_quadratic_irreducible_of_no_root {b d : ℚ}
    (hno : ∀ x : ℚ, x ^ 2 + b * x + d ≠ 0) :
    Irreducible (X ^ 2 + C b * X + C d) := by
  set P : ℚ[X] := X ^ 2 + C b * X + C d
  have hdeg_lt : (C b * X + C d).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    calc
      (C b * X + C d).natDegree ≤ max (C b * X).natDegree (C d).natDegree := natDegree_add_le _ _
      _ ≤ max ((C b).natDegree + X.natDegree) 0 := by
        refine max_le_max ?_ (by simp)
        exact natDegree_mul_le
      _ ≤ 1 := by simp [natDegree_X, natDegree_C]
      _ < 2 := by decide
  have hP_eq : P = X ^ 2 + (C b * X + C d) := by simp only [P, add_assoc]
  have hdeg : P.natDegree = 2 := by
    rw [hP_eq, natDegree_add_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hmonic : P.Monic := by
    rw [hP_eq]
    refine monic_X_pow_add ?_
    rw [← degree_X_pow (R := ℚ) 2]
    exact degree_lt_degree hdeg_lt
  have hnot_unit : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnot_unit, ?_⟩
  intro A B hAB
  by_contra hneither
  push Not at hneither
  obtain ⟨hnuA, hnuB⟩ := hneither
  have hA0 : A ≠ 0 := fun h0 => by subst h0; simp only [zero_mul] at hAB; exact hmonic.ne_zero hAB
  have hB0 : B ≠ 0 := fun h0 => by subst h0; simp only [mul_zero] at hAB; exact hmonic.ne_zero hAB
  have hdegAB : A.natDegree + B.natDegree = 2 := by
    rw [← natDegree_mul hA0 hB0, ← hAB, hdeg]
  have hA1 : 1 ≤ A.natDegree := by
    by_contra hlt
    have h0 : A.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hnuA hA0
    have hc0 : A.coeff 0 ≠ 0 := fun hc => by rw [hc, map_zero] at hA0; exact hA0 rfl
    exact hnuA (isUnit_C.mpr hc0.isUnit)
  have hB1 : 1 ≤ B.natDegree := by
    by_contra hlt
    have h0 : B.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hnuB hB0
    have hc0 : B.coeff 0 ≠ 0 := fun hc => by rw [hc, map_zero] at hB0; exact hB0 rfl
    exact hnuB (isUnit_C.mpr hc0.isUnit)
  have hA_deg : A.natDegree = 1 := by omega
  obtain ⟨x, hx⟩ := Polynomial.exists_root_of_natDegree_eq_one hA_deg
  have hPx : P.eval x = 0 := by
    rw [hAB, eval_mul, hx, zero_mul]
  have hPx' : x ^ 2 + b * x + d = 0 := by
    simpa [P] using hPx
  exact hno x hPx'

/-- **Irreducibility of Coprime Perfect-Power Quadratics:** assuming Beal's conjecture,
both `X^2 + c^r X + w^k` and `X^2 + c^r X - w^k` are irreducible in `ℚ[X]`. -/
theorem irreducible_quadratic_pow_coeffs (hBeal : OAI.bealConjecture)
    {c w : ℤ} (hc : c ≠ 0) (hw : w ≠ 0) (hcop : IsCoprime c w)
    {r k : ℕ} (hr : 2 < r) (hk : 2 < k) :
    Irreducible (X ^ 2 + C (c ^ r : ℚ) * X + C (w ^ k : ℚ)) ∧
    Irreducible (X ^ 2 + C (c ^ r : ℚ) * X - C (w ^ k : ℚ)) := by
  refine ⟨?_, ?_⟩
  · have hno : ∀ x : ℚ, x ^ 2 + (c ^ r : ℚ) * x + (w ^ k : ℚ) ≠ 0 := fun x hx =>
      quadratic_no_rat_root hBeal (Or.inl rfl) hc hw hcop hr hk x (by simpa using hx)
    exact monic_quadratic_irreducible_of_no_root hno
  · have hno : ∀ x : ℚ, x ^ 2 + (c ^ r : ℚ) * x + (-(w ^ k : ℚ)) ≠ 0 := fun x hx =>
      quadratic_no_rat_root hBeal (Or.inr rfl) hc hw hcop hr hk x (by
        push_cast at hx ⊢; linarith)
    have hsub : X ^ 2 + C (c ^ r : ℚ) * X - C (w ^ k : ℚ) =
        X ^ 2 + C (c ^ r : ℚ) * X + C (-(w ^ k : ℚ)) := by
      rw [sub_eq_add_neg, map_neg]
    rw [hsub]
    exact monic_quadratic_irreducible_of_no_root hno

/-- **Matrix Eigenvalue Obstruction:** assuming Beal's conjecture, a `2 × 2` integer matrix
with trace `c^r` and determinant `± w^k` (`c, w ≠ 0` coprime, `r, k > 2`) has no rational
eigenvalues. -/
theorem matrix_two_pow_tr_det_no_rat_eigenvalue (hBeal : OAI.bealConjecture)
    {c w : ℤ} (hc : c ≠ 0) (hw : w ≠ 0) (hcop : IsCoprime c w)
    {r k : ℕ} (hr : 2 < r) (hk : 2 < k)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (htr : M.trace = c ^ r)
    (hdet : M.det = w ^ k ∨ M.det = -(w ^ k)) :
    ∀ lam : ℚ, (M.map (Int.castRingHom ℚ)).charpoly.eval lam ≠ 0 := by
  intro lam hlam
  set MQ : Matrix (Fin 2) (Fin 2) ℚ := M.map (Int.castRingHom ℚ)
  have hchar : MQ.charpoly = X ^ 2 - C MQ.trace * X + C MQ.det :=
    Matrix.charpoly_fin_two MQ
  have htrQ : MQ.trace = (c ^ r : ℚ) := by
    have : MQ.trace = (Int.castRingHom ℚ) M.trace := by
      simp [MQ, Matrix.trace, Matrix.diag]
    rw [this, htr]
    simp
  have hdetQ : MQ.det = (w ^ k : ℚ) ∨ MQ.det = -(w ^ k : ℚ) := by
    have : MQ.det = (Int.castRingHom ℚ) M.det := (RingHom.map_det (Int.castRingHom ℚ) M).symm
    rw [this]
    rcases hdet with h | h <;> rw [h]
    · left; simp
    · right; simp
  rw [hchar, htrQ] at hlam
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hlam
  rcases hdetQ with hd | hd <;> rw [hd] at hlam
  · exact quadratic_no_rat_root hBeal (Or.inl rfl) hc hw hcop hr hk (-lam) (by
      push_cast at hlam ⊢; linarith)
  · exact quadratic_no_rat_root hBeal (Or.inr rfl) hc hw hcop hr hk (-lam) (by
      push_cast at hlam ⊢; linarith)

/-- **Elliptic Curve Non-Singularity & Trivial 2-Torsion:** assuming Beal's conjecture,
the Weierstrass curve `y^2 = x^3 + c^r x^2 + s w^k x` (`s = ±1`, coprime `c, w ≠ 0`, `r, k > 2`)
has nonzero, non-square discriminant and trivial rational 2-torsion (`x = 0` only). -/
theorem elliptic_curve_pow_no_full_two_torsion (hBeal : OAI.bealConjecture)
    {c w s : ℤ} (hs : s = 1 ∨ s = -1) (hc : c ≠ 0) (hw : w ≠ 0)
    (hcop : IsCoprime c w) {r k : ℕ} (hr : 2 < r) (hk : 2 < k) :
    let W : WeierstrassCurve ℚ :=
      { a₁ := 0, a₂ := c ^ r, a₃ := 0, a₄ := s * w ^ k, a₆ := 0 }
    W.Δ ≠ 0 ∧ ¬ IsSquare W.Δ ∧
      ∀ x : ℚ, x ^ 3 + (c ^ r : ℚ) * x ^ 2 + (s * w ^ k : ℚ) * x = 0 ↔ x = 0 := by
  intro W
  have hΔ : W.Δ = (4 * (w ^ k : ℚ)) ^ 2 * ((c ^ (2 * r) : ℚ) - 4 * (s * w ^ k : ℚ)) := by
    rcases hs with rfl | rfl <;>
    · simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      rw [show (c : ℚ) ^ (2 * r) = ((c : ℚ) ^ r) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
  have hwq_ne : (4 * (w ^ k : ℚ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero k (Int.cast_ne_zero.mpr hw))
  have hno_sq : ∀ q : ℚ, (c ^ (2 * r) : ℚ) - 4 * (s * w ^ k : ℚ) ≠ q ^ 2 := by
    intro q hq
    have hqz : q ^ 2 = ((c ^ (2 * r) - 4 * s * w ^ k : ℤ) : ℚ) := by
      rw [← hq]; push_cast; ring
    obtain ⟨d, hd⟩ := int_of_rat_sq_eq_int hqz
    have hd2 : c ^ (2 * r) - 4 * s * w ^ k = d ^ 2 := by
      have : ((c ^ (2 * r) - 4 * s * w ^ k : ℤ) : ℚ) = ((d ^ 2 : ℤ) : ℚ) := by
        rw [← hqz, hd]; push_cast; ring
      exact Int.cast_injective this
    have hno := no_square_pow_add_four_pow hBeal hc hw hcop hr hk (d := d)
    rcases hs with rfl | rfl
    · exact hno.2 (by linarith)
    · exact hno.1 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    rw [hΔ, mul_eq_zero] at h0
    rcases h0 with h1 | h2
    · exact hwq_ne (sq_eq_zero_iff.mp h1)
    · exact hno_sq 0 (by rw [h2]; ring)
  · rintro ⟨y, hy⟩
    have hy' : W.Δ = y ^ 2 := by rw [hy, sq]
    rw [hΔ] at hy'
    have hq : (c ^ (2 * r) : ℚ) - 4 * (s * w ^ k : ℚ) = (y / (4 * (w ^ k : ℚ))) ^ 2 := by
      field_simp [hwq_ne]
      linarith
    exact hno_sq (y / (4 * (w ^ k : ℚ))) hq
  · intro x
    constructor
    · intro hx
      have hfac : x * (x ^ 2 + (c ^ r : ℚ) * x + (s * w ^ k : ℚ)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | hx2
      · rfl
      · exfalso
        exact quadratic_no_rat_root hBeal hs hc hw hcop hr hk x hx2
    · rintro rfl
      simp

/-- Sharpness witness for `no_square_pow_add_four_pow` (`+` sign) when `r = 2`. -/
theorem square_pow_add_four_pow_sharpness_plus :
    (13 : ℤ) ^ 4 + 4 * 56 ^ 3 = 855 ^ 2 ∧ IsCoprime (13 : ℤ) 56 := by
  constructor
  · norm_num
  · rw [Int.isCoprime_iff_nat_coprime]; decide

/-- Sharpness witness for `no_square_pow_add_four_pow` (`-` sign) when `k = 2`. -/
theorem square_pow_sub_four_pow_sharpness_minus :
    (5 : ℤ) ^ 6 - 4 * 22 ^ 2 = 117 ^ 2 ∧ IsCoprime (5 : ℤ) 22 := by
  constructor
  · norm_num
  · rw [Int.isCoprime_iff_nat_coprime]; decide

end PowerQuadratics

end TensorConsequences.ReciprocalBealAndQuadratics
