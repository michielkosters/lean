module

public import BarretoNaehrigUniqueness.PartI_AllDegrees

@[expose] public section
set_option autoImplicit false

namespace BarretoNaehrigUniqueness

open Polynomial QuadField

/-- Single-layer polynomial extensionality (avoids unfolding `QuadField.ext` inside `match`). -/
private lemma poly_ext {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  ext n; exact h n

/-- Explicit expansion of composing a quadratic polynomial with an affine map `u * X + v`. -/
private lemma quad_comp_aff (a2 a1 a0 u v : ℚ) :
    (C a2 * X ^ 2 + C a1 * X + C a0).comp (C u * X + C v) =
    C (a2 * u ^ 2) * X ^ 2 + C (2 * a2 * u * v + a1 * u) * X + C (a2 * v ^ 2 + a1 * v + a0) := by
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma quad_eq_of_coeffs {a2 a1 a0 b2 b1 b0 : ℚ}
    (h2 : a2 = b2) (h1 : a1 = b1) (h0 : a0 = b0) :
    C a2 * X ^ 2 + C a1 * X + C a0 = C b2 * X ^ 2 + C b1 * X + C b0 := by
  rw [h2, h1, h0]

/-! ### Explicit Canonical Degree-4 Rational Families -/

/-- Canonical trace polynomial for `k ∈ {3, 4, 6}` (`m = 3, 2, 1`) with squarefree `D₀`. -/
noncomputable def tLow (m D₀ : ℕ) : Polynomial ℚ :=
  C ((m * D₀ : ℕ) : ℚ) * X ^ 2 + 1

/-- Canonical prime-field polynomial for `k ∈ {3, 4, 6}` (`m = 3, 2, 1`) with squarefree `D₀`. -/
noncomputable def qLow (m D₀ : ℕ) : Polynomial ℚ :=
  C (1 / 4 : ℚ) *
    ((C ((m * D₀ : ℕ) : ℚ) * X ^ 2 + 1) ^ 2 + C ((m ^ 2 * D₀ : ℕ) : ℚ) * X ^ 2)

/-- Canonical trace polynomial for `k = 12, D₀ = 1`, Branch 1. -/
noncomputable def t12_1a : Polynomial ℚ :=
  C (1 / 6 : ℚ) * (X ^ 2 - 4 * X + 10)

/-- Canonical prime-field polynomial for `k = 12, D₀ = 1`, Branch 1. -/
noncomputable def q12_1a : Polynomial ℚ :=
  C (1 / 72 : ℚ) * (X ^ 4 - 2 * X ^ 3 + 18 * X ^ 2 - 44 * X + 52)

/-- Canonical trace polynomial for `k = 12, D₀ = 1`, Branch 2. -/
noncomputable def t12_1b : Polynomial ℚ :=
  C (1 / 2 : ℚ) * (X ^ 2 + 4 * X + 6)

/-- Canonical prime-field polynomial for `k = 12, D₀ = 1`, Branch 2. -/
noncomputable def q12_1b : Polynomial ℚ :=
  C (1 / 8 : ℚ) * (X ^ 4 + 6 * X ^ 3 + 18 * X ^ 2 + 28 * X + 20)

/-- Canonical trace polynomial for `k = 12, D₀ = 3`, Branch 1. -/
noncomputable def t12_3a : Polynomial ℚ :=
  C (1 / 8 : ℚ) * (X ^ 2 - 4 * X + 12)

/-- Canonical prime-field polynomial for `k = 12, D₀ = 3`, Branch 1. -/
noncomputable def q12_3a : Polynomial ℚ :=
  C (1 / 192 : ℚ) * (X ^ 4 - 4 * X ^ 3 + 32 * X ^ 2 - 80 * X + 112)

/-- Affine equivalence (`Aff₁(ℚ)`) of an `IdealPairingFamily` to a canonical pair `(q₀, t₀)`. -/
def IsAffEquiv {k D : ℕ} (f : IdealPairingFamily k D) (q₀ t₀ : Polynomial ℚ) : Prop :=
  ∃ a b : ℚ, a ≠ 0 ∧
    f.q = q₀.comp (C a * X + C b) ∧
    f.t = t₀.comp (C a * X + C b) ∧
    ∃ c : ℚ, c ≠ 0 ∧ f.r = C c * (q₀ + 1 - t₀).comp (C a * X + C b)

lemma isAffEquiv_of_qt {k D : ℕ} (f : IdealPairingFamily k D) {q₀ t₀ : Polynomial ℚ}
    {a b : ℚ} (ha : a ≠ 0)
    (hq : f.q = q₀.comp (C a * X + C b)) (ht : f.t = t₀.comp (C a * X + C b)) :
    IsAffEquiv f q₀ t₀ := by
  obtain ⟨c, hc, hord⟩ := f.order_eq_C_mul_r
  refine ⟨a, b, ha, hq, ht, c⁻¹, inv_ne_zero hc, ?_⟩
  have h1 : f.r = C c⁻¹ * (f.q + 1 - f.t) := by
    rw [hord, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  rw [h1, hq, ht]
  simp only [add_comp, sub_comp, one_comp]

lemma isAffEquiv_comp_aff {k D : ℕ} {f : IdealPairingFamily k D} {q₀ t₀ q₁ t₁ : Polynomial ℚ}
    (h : IsAffEquiv f q₀ t₀) {u v : ℚ} (hu : u ≠ 0)
    (hq : q₀ = q₁.comp (C u * X + C v)) (ht : t₀ = t₁.comp (C u * X + C v)) :
    IsAffEquiv f q₁ t₁ := by
  obtain ⟨a, b, ha, hfq, hft, _⟩ := h
  apply isAffEquiv_of_qt f (a := u * a) (b := u * b + v) (mul_ne_zero hu ha)
  · rw [hfq, hq, comp_assoc]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul]
    ring
  · rw [hft, ht, comp_assoc]
    congr 1
    simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul]
    ring

/-! ### Step 1: Elimination of Degree 2 -/

/-- No `IdealPairingFamily k D` of degree `r.natDegree = 2` exists. -/
theorem no_degree_two {k D : ℕ} (f : IdealPairingFamily k D) (hdeg : f.r.natDegree = 2) : False := by
  obtain ⟨D₀, m, hsf, hD₀, _, hfac⟩ := exists_squarefree_mul_sq f.hD
  let f₀ := f.ofFactorSq hD₀ hfac
  have : Fact (0 < D₀) := ⟨hD₀⟩
  obtain ⟨M, hM_monic, _, hM_deg, hM_fac⟩ := family_r_splits f₀
  have hM1 : M.natDegree = 1 := by
    have : f₀.r.natDegree = 2 := hdeg
    omega
  set α : QuadField D₀ := - M.coeff 0
  have hM_eq : M = X - C α := by
    apply poly_ext; intro n
    match n with
    | 0 => simp [α]
    | 1 =>
      have hlc : M.coeff 1 = 1 := by rw [← hM1, ← leadingCoeff, hM_monic.leadingCoeff]
      simp [hlc]
    | n + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < n + 2)]
      simp [coeff_X]
  have hM_dvd_cyclo : M ∣ mapRat D₀ ((Polynomial.cyclotomic k ℚ).comp (f₀.t - 1)) := by
    have hdvd_r : M ∣ mapRat D₀ f₀.r := ⟨C (ofRatHom D₀ f₀.r.leadingCoeff) * conjPoly D₀ M, by
      rw [hM_fac]; ring⟩
    exact dvd_trans hdvd_r (mapRat_dvd_mapRat_iff.mpr f₀.hr_dvd_cyclo)
  obtain ⟨Q, hQ⟩ := hM_dvd_cyclo
  have hev := congrArg (eval α) hQ
  rw [hM_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
  have hcomp_map : mapRat D₀ ((Polynomial.cyclotomic k ℚ).comp (f₀.t - 1)) =
      (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp (mapRat D₀ (f₀.t - 1)) :=
    Polynomial.map_comp (ofRatHom D₀) _ _
  rw [hcomp_map, eval_comp] at hev
  exact no_family_with_cyclotomic_root_in_QuadField hsf f₀ _ hev

/-- Every `IdealPairingFamily k D` with `r.natDegree ≤ 4` has `r.natDegree = 4`. -/
theorem natDegree_eq_four_of_le_four {k D : ℕ} (f : IdealPairingFamily k D)
    (hle : f.r.natDegree ≤ 4) : f.r.natDegree = 4 := by
  obtain ⟨m, hm⟩ := f.even_r_natDegree
  have h2 := f.two_le_r_natDegree
  have hcases : f.r.natDegree = 2 ∨ f.r.natDegree = 4 := by omega
  rcases hcases with h2' | h4
  · exact absurd h2' (no_degree_two f)
  · exact h4

/-! ### Step 2: Totient Filter `φ(k) ∈ {2, 4}` -/

/-- All positive integers `k` with `φ(k) ∣ 4` belong to `{1, 2, 3, 4, 5, 6, 8, 10, 12}`. -/
lemma totient_dvd_four_cases {k : ℕ} (hk : 1 ≤ k) (hdvd : Nat.totient k ∣ 4) :
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 := by
  have hk_ne : k ≠ 0 := by omega
  have hle4 : Nat.totient k ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hprime_dvd : ∀ p : ℕ, Nat.Prime p → p ∣ k → p = 2 ∨ p = 3 ∨ p = 5 := by
    intro p hp hpk
    have h1 : p - 1 ∣ Nat.totient k := by
      rw [← Nat.totient_prime hp]
      exact Nat.totient_dvd_of_dvd hpk
    have hpos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
    have hple : p - 1 ≤ 4 := le_trans (Nat.le_of_dvd hpos h1) hle4
    have hp2 := hp.two_le
    have hp5 : p ≤ 5 := by omega
    interval_cases p
    · left; rfl
    · right; left; rfl
    · exact absurd hp (by decide)
    · right; right; rfl
  have hk_dvd_120 : k ∣ 120 := by
    rw [← Nat.factorization_le_iff_dvd hk_ne (by norm_num)]
    intro p
    by_cases hpk : p ∣ k
    · by_cases hp : Nat.Prime p
      · have hpos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
        rcases hprime_dvd p hp hpk with rfl | rfl | rfl
        · have hlt4 : k.factorization 2 < 4 := by
            by_contra hge
            push Not at hge
            have h16 : 16 ∣ k := (Nat.prime_two.pow_dvd_iff_le_factorization hk_ne).mpr hge
            have h8 := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h16)
            have hφ16 : Nat.totient 16 = 8 := by decide
            omega
          have h120_2 : (120 : ℕ).factorization 2 = 3 := by
            have heq : (120 : ℕ) = 2 ^ 3 * 15 := by norm_num
            rw [heq, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
            simp [Nat.Prime.factorization_self Nat.prime_two,
                  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15)]
          omega
        · have hlt2 : k.factorization 3 < 2 := by
            by_contra hge
            push Not at hge
            have h9 : 9 ∣ k := (Nat.prime_three.pow_dvd_iff_le_factorization hk_ne).mpr hge
            have h6 := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h9)
            have hφ9 : Nat.totient 9 = 6 := by decide
            omega
          have h120_3 : (120 : ℕ).factorization 3 = 1 := by
            have heq : (120 : ℕ) = 3 * 40 := by norm_num
            rw [heq, Nat.factorization_mul (by norm_num) (by norm_num)]
            simp [Nat.Prime.factorization_self Nat.prime_three,
                  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 40)]
          omega
        · have hlt2 : k.factorization 5 < 2 := by
            by_contra hge
            push Not at hge
            have h25 : 25 ∣ k :=
              ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hk_ne).mpr hge
            have h20 := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h25)
            have hφ25 : Nat.totient 25 = 20 := by decide
            omega
          have h120_5 : (120 : ℕ).factorization 5 = 1 := by
            have heq : (120 : ℕ) = 5 * 24 := by norm_num
            rw [heq, Nat.factorization_mul (by norm_num) (by norm_num)]
            simp [Nat.Prime.factorization_self (by decide : Nat.Prime 5),
                  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 24)]
          omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpk]
  have hmem : k ∈ Nat.divisors 120 := Nat.mem_divisors.mpr ⟨hk_dvd_120, by norm_num⟩
  have hcheck : ∀ n ∈ Nat.divisors 120, Nat.totient n ∣ 4 →
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by decide
  exact hcheck k hmem hdvd

/-! ### Step 3: Polynomial Composition Congruence & Master Parameterization -/

/-- If `M ∣ A - B`, then `M ∣ P.comp A - P.comp B`. -/
lemma dvd_comp_sub_comp {F : Type*} [CommRing F] {M A B : Polynomial F}
    (h : M ∣ A - B) (P : Polynomial F) : M ∣ P.comp A - P.comp B := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, add_comp]
    have : p.comp A + q.comp A - (p.comp B + q.comp B) =
        (p.comp A - p.comp B) + (q.comp A - q.comp B) := by ring
    rw [this]
    exact dvd_add hp hq
  | monomial n a =>
    rw [monomial_comp, monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_trans h (sub_dvd_pow_sub_pow A B n)) _

/-- Divisibility is preserved under polynomial composition on the right. -/
lemma dvd_comp_of_dvd {F : Type*} [CommRing F] {A B : Polynomial F}
    (h : A ∣ B) (Q : Polynomial F) : A.comp Q ∣ B.comp Q := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U.comp Q, mul_comp _ _ _⟩

/-- Key identity in `QuadField D`: `ofRat (Re (c * m)) - ofRat (Re c) * m = -m.im * (√(-D) * conj c)`. -/
lemma re_mul_sub_re_mul {D : ℕ} (c m : QuadField D) :
    ofRatHom D (c * m).re - ofRatHom D c.re * m =
      - ofRatHom D m.im * (sqrtNeg D * conjEquiv D c) := by
  ext
  · simp; ring
  · simp; ring

/-- Master parameterization lemma for degree-4 families over `QuadField D₀`:
Extracts a monic irreducible quadratic factor `μ ∣ mapRat D₀ Φ_k` with `μ(Y + 1) = Y² - S*Y + P`,
together with `w ∈ (QuadField D₀)ˣ` satisfying `(w² * P).im = 0` and `(w * S).im ≠ 0`,
and recovers `(f.t, f.y, f.q)` explicitly from `(S, P, w)` up to `Aff₁(ℚ)`. -/
theorem degree_four_master_param {k D₀ : ℕ} [Fact (0 < D₀)]
    (hsf : Squarefree D₀) (f : IdealPairingFamily k D₀) (hdeg4 : f.r.natDegree = 4) :
    ∃ (μ : Polynomial (QuadField D₀)) (S P w : QuadField D₀),
      μ.Monic ∧ Irreducible μ ∧ μ.natDegree = 2 ∧
      μ ∣ mapRat D₀ (Polynomial.cyclotomic k ℚ) ∧
      μ.comp (X + 1) = X ^ 2 - C S * X + C P ∧
      w ≠ 0 ∧ (w ^ 2 * P).im = 0 ∧ (w * S).im ≠ 0 ∧
      ∀ (w₀ : QuadField D₀) (γ : ℚ), γ ≠ 0 → w = ofRatHom D₀ γ * w₀ →
        let c₀ : QuadField D₀ :=
          (ofRatHom D₀ (-(w₀ * S).im))⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ w₀)⁻¹
        let M₀ : Polynomial (QuadField D₀) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
        let t₀ : Polynomial ℚ := rePoly D₀ (C c₀ * M₀) + 2
        let y₀ : Polynomial ℚ := imPoly D₀ (C c₀ * M₀)
        let q₀ : Polynomial ℚ := C (1 / 4 : ℚ) * (t₀ ^ 2 + (D₀ : Polynomial ℚ) * y₀ ^ 2)
        IsAffEquiv f q₀ t₀ := by
  obtain ⟨M, hM_monic, hM_irred, hM_deg, hM_fac⟩ := family_r_splits f
  have hM2 : M.natDegree = 2 := by omega
  have ht_le2 : f.t.natDegree ≤ 2 := by
    have := f.two_mul_t_natDegree_le; rw [← f.hrho, hdeg4] at this; omega
  have hy_le2 : f.y.natDegree ≤ 2 := by
    have := f.two_mul_y_natDegree_le; rw [← f.hrho, hdeg4] at this; omega
  set m₁ : QuadField D₀ := M.coeff 1
  set m₀ : QuadField D₀ := M.coeff 0
  have hM_eq : M = X ^ 2 + C m₁ * X + C m₀ := by
    apply poly_ext; intro n
    match n with
    | 0 => simp [m₀]
    | 1 => simp [m₁]
    | 2 =>
      have hlc : M.coeff 2 = 1 := by rw [← hM2, ← leadingCoeff, hM_monic.leadingCoeff]
      simp [hlc]
    | n + 3 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < n + 3)]
      simp [coeff_X_pow]
  have hM_dvd_r : M ∣ mapRat D₀ f.r := ⟨C (ofRatHom D₀ f.r.leadingCoeff) * conjPoly D₀ M, by
    rw [hM_fac]; ring⟩
  have hM_dvd_order : M ∣ (mapRat D₀ (f.t - 2) + C (sqrtNeg D₀) * mapRat D₀ f.y) *
      (mapRat D₀ (f.t - 2) - C (sqrtNeg D₀) * mapRat D₀ f.y) := by
    rw [← family_order_factor f]
    exact dvd_trans hM_dvd_r (mapRat_dvd_mapRat_iff.mpr (dvd_mul_of_dvd_right f.hr_dvd_order _))
  have hs_exists : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
      M ∣ mapRat D₀ (f.t - 2) + C (ofRatHom D₀ s * sqrtNeg D₀) * mapRat D₀ f.y := by
    rcases hM_irred.prime.dvd_or_dvd hM_dvd_order with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨-1, Or.inr rfl, by simpa [sub_eq_add_neg] using h2⟩
  obtain ⟨s, hs, hM_dvd_ty⟩ := hs_exists
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdeg_ty : (mapRat D₀ (f.t - 2) + C (ofRatHom D₀ s * sqrtNeg D₀) * mapRat D₀ f.y).natDegree ≤
      M.natDegree := by
    rw [hM2]
    have h1 : (mapRat D₀ (f.t - 2)).natDegree ≤ 2 := by
      rw [mapRat_natDegree]
      calc (f.t - 2).natDegree
          ≤ max f.t.natDegree (2 : Polynomial ℚ).natDegree := natDegree_sub_le _ _
        _ = f.t.natDegree := by simp
        _ ≤ 2 := ht_le2
    have h2 : (C (ofRatHom D₀ s * sqrtNeg D₀) * mapRat D₀ f.y).natDegree ≤ 2 := by
      calc _ ≤ (C (ofRatHom D₀ s * sqrtNeg D₀)).natDegree + (mapRat D₀ f.y).natDegree :=
              natDegree_mul_le
        _ = 0 + f.y.natDegree := by rw [natDegree_C, mapRat_natDegree]
        _ ≤ 2 := by omega
    exact (natDegree_add_le _ _).trans (max_le h1 h2)
  have hty_eq := eq_C_mul_of_dvd_monic_of_natDegree_le hM_monic hM_dvd_ty hdeg_ty
  set c : QuadField D₀ := ⟨f.t.coeff 2, s * f.y.coeff 2⟩
  have hcoeff2 : (mapRat D₀ (f.t - 2) +
      C (ofRatHom D₀ s * sqrtNeg D₀) * mapRat D₀ f.y).coeff M.natDegree = c := by
    rw [hM2, mapRat_sub, show mapRat D₀ 2 = C (ofRatHom D₀ 2) by
      rw [← mapRat_C, show C (2 : ℚ) = (2 : Polynomial ℚ) from map_ofNat C 2]]
    simp only [coeff_add, coeff_sub, coeff_C_mul, mapRat, coeff_map, coeff_C,
      show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, sub_zero]
    ext
    · simp [c]
    · simp [c]
  rw [hcoeff2] at hty_eq
  have hc_ne : c ≠ 0 := by
    have hmax : max f.t.natDegree f.y.natDegree = 2 := by
      have hq := f.q_natDegree_eq_two_mul_max
      rw [← f.hrho, hdeg4] at hq
      omega
    intro hc0
    have hre0 : f.t.coeff 2 = 0 := congrArg re hc0
    have him0 : s * f.y.coeff 2 = 0 := congrArg im hc0
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hy0 : f.y.coeff 2 = 0 := (mul_eq_zero.mp him0).resolve_left hs_ne
    rcases max_choice f.t.natDegree f.y.natDegree with h | h
    · have ht2 : f.t.natDegree = 2 := by omega
      exact leadingCoeff_ne_zero.mpr f.t_ne_zero (by rw [leadingCoeff, ht2]; exact hre0)
    · have hy2 : f.y.natDegree = 2 := by omega
      exact leadingCoeff_ne_zero.mpr f.y_ne_zero (by rw [leadingCoeff, hy2]; exact hy0)
  -- Express f.t and s * f.y directly as rePoly and imPoly of C c * M
  have hre_ty : f.t - 2 = rePoly D₀ (C c * M) := by
    rw [← hty_eq]
    apply poly_ext; intro i
    simp only [coeff_rePoly, coeff_add, coeff_C_mul, mapRat, coeff_map, add_re,
      ofRatHom_re, mul_re, ofRatHom_im, sqrtNeg_re, sqrtNeg_im]
    ring
  have him_ty : C s * f.y = imPoly D₀ (C c * M) := by
    rw [← hty_eq]
    apply poly_ext; intro i
    simp only [coeff_imPoly, coeff_add, coeff_C_mul, mapRat, coeff_map, add_im,
      ofRatHom_im, mul_im, ofRatHom_re, sqrtNeg_re, sqrtNeg_im]
    ring
  -- Write f.t - 1 modulo M as an explicit linear polynomial L_aff
  set b₁ : ℚ := m₁.im
  set b₀ : ℚ := m₀.im
  set z : QuadField D₀ := sqrtNeg D₀ * conjEquiv D₀ c
  have hz_ne : z ≠ 0 := by
    apply mul_ne_zero (sqrtNeg_ne_zero D₀)
    intro h0
    have := congrArg (conjEquiv D₀) h0
    rw [conjEquiv_conjEquiv, map_zero] at this
    exact hc_ne this
  set L_aff : Polynomial (QuadField D₀) :=
    C (- z * ofRatHom D₀ b₁) * X + C (1 - z * ofRatHom D₀ b₀)
  have ht_mod_M : mapRat D₀ (f.t - 1) - L_aff = C (ofRatHom D₀ c.re) * M := by
    have ht_eq : f.t = C c.re * X ^ 2 + C (c * m₁).re * X + C ((c * m₀).re + 2) := by
      have h1 : f.t = rePoly D₀ (C c * M) + 2 := by linear_combination hre_ty
      have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
      rw [h1, h2C]
      apply poly_ext; intro n
      match n with
      | 0 => simp [hM_eq]
      | 1 => simp [hM_eq]
      | 2 => simp [hM_eq]
      | n + 3 =>
        rw [coeff_add, coeff_rePoly, hM_eq]
        have hlt : (C c * (X ^ 2 + C m₁ * X + C m₀)).natDegree < n + 3 := by
          have : (C c * (X ^ 2 + C m₁ * X + C m₀)).natDegree ≤ 2 := by
            calc _ ≤ (C c).natDegree + (X ^ 2 + C m₁ * X + C m₀).natDegree := natDegree_mul_le
              _ = (X ^ 2 + C m₁ * X + C m₀).natDegree := by simp
              _ = M.natDegree := by rw [← hM_eq]
              _ = 2 := hM2
          omega
        rw [coeff_eq_zero_of_natDegree_lt hlt]
        simp
    rw [ht_eq, hM_eq]
    dsimp only [L_aff]
    simp only [mapRat_sub, mapRat_add, mapRat_mul, mapRat_C, mapRat_X, mapRat_pow, mapRat_one]
    have hm1_id := re_mul_sub_re_mul c m₁
    have hm0_id := re_mul_sub_re_mul c m₀
    have h1 : C (ofRatHom D₀ (c * m₁).re) - C (ofRatHom D₀ c.re) * C m₁ =
        C (- z * ofRatHom D₀ b₁) := by
      rw [← map_mul, ← map_sub, hm1_id]
      congr 1; dsimp [b₁, z]; ring
    have h0 : C (ofRatHom D₀ ((c * m₀).re + 2)) - 1 - C (ofRatHom D₀ c.re) * C m₀ =
        C (1 - z * ofRatHom D₀ b₀) := by
      rw [← map_mul, ← map_one C, ← map_sub, ← map_sub]
      congr 1
      have h2eq : ofRatHom D₀ ((c * m₀).re + 2) - 1 = ofRatHom D₀ (c * m₀).re + 1 := by
        ext; (simp; ring); simp
      rw [h2eq]
      calc ofRatHom D₀ (c * m₀).re + 1 - ofRatHom D₀ c.re * m₀
          = 1 + (ofRatHom D₀ (c * m₀).re - ofRatHom D₀ c.re * m₀) := by ring
        _ = 1 + (- ofRatHom D₀ m₀.im * (sqrtNeg D₀ * conjEquiv D₀ c)) := by rw [hm0_id]
        _ = 1 - z * ofRatHom D₀ b₀ := by dsimp [b₀, z]; ring
    linear_combination X * h1 + h0
  have hM_dvd_cyclo_L : M ∣ (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp L_aff := by
    have hdvd1 : M ∣ (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp (mapRat D₀ (f.t - 1)) := by
      rw [← mapRat_comp]
      exact dvd_trans hM_dvd_r (mapRat_dvd_mapRat_iff.mpr f.hr_dvd_cyclo)
    have hdvd2 : M ∣ (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp (mapRat D₀ (f.t - 1)) -
        (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp L_aff :=
      dvd_comp_sub_comp ⟨C (ofRatHom D₀ c.re), by rw [ht_mod_M, mul_comm]⟩ _
    have hsub : (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp L_aff =
        (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp (mapRat D₀ (f.t - 1)) -
        ((mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp (mapRat D₀ (f.t - 1)) -
          (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp L_aff) := by ring
    rw [hsub]
    exact dvd_sub hdvd1 hdvd2
  -- Prove b₁ ≠ 0 (if b₁ = 0 then L_aff is constant, giving a root of Φ_k in QuadField D₀!)
  have hb₁_ne : b₁ ≠ 0 := by
    intro hb₁0
    have hL_const : L_aff = C (1 - z * ofRatHom D₀ b₀) := by
      dsimp [L_aff]; rw [hb₁0, map_zero, mul_zero, map_zero, zero_mul, zero_add]
    rw [hL_const, comp_C] at hM_dvd_cyclo_L
    have hev0 : (mapRat D₀ (Polynomial.cyclotomic k ℚ)).eval (1 - z * ofRatHom D₀ b₀) = 0 := by
      by_contra hne
      have hC_ne : C ((mapRat D₀ (Polynomial.cyclotomic k ℚ)).eval (1 - z * ofRatHom D₀ b₀)) ≠ 0 :=
        C_ne_zero.mpr hne
      have hle := natDegree_le_of_dvd hM_dvd_cyclo_L hC_ne
      rw [natDegree_C, hM2] at hle
      omega
    exact no_family_with_cyclotomic_root_in_QuadField hsf f _ hev0
  -- Invert L_aff to obtain the monic irreducible quadratic μ ∣ mapRat D₀ Φ_k
  set lam : QuadField D₀ := - z * ofRatHom D₀ b₁
  have hlam_ne : lam ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hz_ne)
      (fun h => hb₁_ne (ofRatHom_injective D₀ (by simpa using h)))
  set L_inv : Polynomial (QuadField D₀) := C lam⁻¹ * (X - C (1 - z * ofRatHom D₀ b₀))
  have hL_comp_inv : L_aff.comp L_inv = X := by
    dsimp [L_aff, L_inv]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam_ne, map_one, one_mul]
    ring
  have hLinv_comp_L : L_inv.comp L_aff = X := by
    dsimp [L_aff, L_inv]
    simp only [mul_comp, sub_comp, C_comp, X_comp]
    have : C lam * X + C (1 - z * ofRatHom D₀ b₀) - C (1 - z * ofRatHom D₀ b₀) = C lam * X := by
      ring
    rw [this, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam_ne, map_one, one_mul]
  set μ : Polynomial (QuadField D₀) := C (lam ^ 2) * M.comp L_inv
  have hμ_dvd_cyclo : μ ∣ mapRat D₀ (Polynomial.cyclotomic k ℚ) := by
    have h1 := dvd_comp_of_dvd hM_dvd_cyclo_L L_inv
    rw [comp_assoc, hL_comp_inv, comp_X] at h1
    exact dvd_trans ⟨C (lam ^ 2)⁻¹, by
      dsimp [μ]; rw [mul_comm (C (lam ^ 2)), mul_assoc, ← map_mul,
        mul_inv_cancel₀ (pow_ne_zero 2 hlam_ne), map_one, mul_one]⟩ h1
  -- Compute μ(X + 1) explicitly!
  set w : QuadField D₀ := (-z)⁻¹
  have hw_ne : w ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hz_ne)
  set S : QuadField D₀ := - (ofRatHom D₀ b₁ * m₁ - ofRatHom D₀ (2 * b₀)) * w⁻¹
  set P : QuadField D₀ := (ofRatHom D₀ (b₀ ^ 2) - ofRatHom D₀ (b₁ * b₀) * m₁ +
      ofRatHom D₀ (b₁ ^ 2) * m₀) * (w ^ 2)⁻¹
  have hμ_shift : μ.comp (X + 1) = X ^ 2 - C S * X + C P := by
    dsimp [μ, L_inv]
    rw [mul_comp, C_comp, comp_assoc, hM_eq]
    have hlin : (C lam⁻¹ * (X - C (1 - z * ofRatHom D₀ b₀))).comp (X + 1) =
        C lam⁻¹ * X + C (lam⁻¹ * (z * ofRatHom D₀ b₀)) := by
      simp only [mul_comp, sub_comp, C_comp, X_comp, one_comp, map_sub, map_one, map_mul]
      ring
    rw [hlin]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
    have hlam_inv_sq : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hlam_ne, one_pow]
    have hlam_w : lam = w⁻¹ * ofRatHom D₀ b₁ := by
      dsimp [lam, w]; rw [inv_inv]
    -- Expand and match coefficients of X², X, 1 directly
    have hX2 : C (lam ^ 2) * C lam⁻¹ ^ 2 = 1 := by
      rw [← map_pow, ← map_mul, hlam_inv_sq, map_one]
    have hX1 : C (lam ^ 2) * (2 * (C lam⁻¹ * C (lam⁻¹ * (z * ofRatHom D₀ b₀))) +
        C m₁ * C lam⁻¹) = - C S := by
      rw [← map_mul, ← map_mul, ← map_ofNat C 2, ← map_mul, ← map_add, ← map_mul, ← map_neg]
      congr 1
      dsimp [S]
      have hz_eq : z = - w⁻¹ := by dsimp [w]; rw [inv_inv, neg_neg]
      have h2eq : (2 : QuadField D₀) = ofRatHom D₀ 2 := by ext <;> simp
      rw [h2eq, map_mul, hz_eq, hlam_w]
      have hne1 : w⁻¹ ≠ 0 := inv_ne_zero hw_ne
      have hne2 : ofRatHom D₀ b₁ ≠ 0 := fun h => hb₁_ne (ofRatHom_injective D₀ (by simpa using h))
      field_simp
      ring
    have hX0 : C (lam ^ 2) * (C (lam⁻¹ * (z * ofRatHom D₀ b₀)) ^ 2 +
        C m₁ * C (lam⁻¹ * (z * ofRatHom D₀ b₀)) + C m₀) = C P := by
      rw [← map_pow, ← map_mul, ← map_add, ← map_add, ← map_mul]
      congr 1
      dsimp [P]
      have hz_eq : z = - w⁻¹ := by dsimp [w]; rw [inv_inv, neg_neg]
      rw [map_pow, map_mul, map_pow, hz_eq, hlam_w]
      have hne1 : w⁻¹ ≠ 0 := inv_ne_zero hw_ne
      have hne2 : ofRatHom D₀ b₁ ≠ 0 := fun h => hb₁_ne (ofRatHom_injective D₀ (by simpa using h))
      field_simp
      ring
    linear_combination X ^ 2 * hX2 + X * hX1 + hX0
  have hX1_deg : (X + 1 : Polynomial (QuadField D₀)).natDegree = 1 := by
    rw [← map_one C, natDegree_X_add_C]
  have hμ_deg : μ.natDegree = 2 := by
    have hdeg_shift : (μ.comp (X + 1)).natDegree = 2 := by
      rw [hμ_shift]; compute_degree!
    rw [natDegree_comp, hX1_deg, mul_one] at hdeg_shift
    exact hdeg_shift
  have hμ_monic : μ.Monic := by
    have hmonic_shift : (μ.comp (X + 1)).Monic := by
      rw [hμ_shift, Monic, leadingCoeff]
      have hdeg2 : (X ^ 2 - C S * X + C P).natDegree = 2 := by compute_degree!
      rw [hdeg2]
      simp [coeff_X_pow]
    have hlc : (μ.comp (X + 1)).leadingCoeff = μ.leadingCoeff := by
      rw [leadingCoeff_comp (by rw [hX1_deg]; omega)]
      have h1 : (X + 1 : Polynomial (QuadField D₀)).leadingCoeff = 1 := by
        rw [← map_one C]; exact (monic_X_add_C (1 : QuadField D₀)).leadingCoeff
      rw [h1, one_pow, mul_one]
    rw [Monic, ← hlc]
    exact hmonic_shift.leadingCoeff
  have hμ_irred : Irreducible μ := by
    have hcomp_irred : Irreducible (M.comp L_inv) := by
      rw [irreducible_iff]
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := natDegree_eq_zero_of_isUnit hu
        have hdeg : (M.comp L_inv).natDegree = 2 := by
          have : (C (lam ^ 2) * M.comp L_inv).natDegree = (M.comp L_inv).natDegree :=
            natDegree_C_mul (pow_ne_zero 2 hlam_ne)
          rw [← this]; exact hμ_deg
        omega
      · intro A B hAB
        have hinv : M = A.comp L_aff * B.comp L_aff := by
          rw [← mul_comp, ← hAB, comp_assoc, hLinv_comp_L, comp_X]
        have hL_deg : L_aff.natDegree = 1 := by
          dsimp [L_aff]
          rw [natDegree_add_eq_left_of_natDegree_lt]
          · exact natDegree_C_mul_X _ hlam_ne
          · rw [natDegree_C, natDegree_C_mul_X _ hlam_ne]; omega
        rcases hM_irred.isUnit_or_isUnit hinv with hA | hB
        · left
          have h0 := natDegree_eq_zero_of_isUnit hA
          rw [natDegree_comp, hL_deg, mul_one] at h0
          have hne : A ≠ 0 := by
            intro h; rw [h, zero_comp] at hA; exact not_isUnit_zero hA
          rw [eq_C_of_natDegree_eq_zero h0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hne; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
        · right
          have h0 := natDegree_eq_zero_of_isUnit hB
          rw [natDegree_comp, hL_deg, mul_one] at h0
          have hne : B ≠ 0 := by
            intro h; rw [h, zero_comp] at hB; exact not_isUnit_zero hB
          rw [eq_C_of_natDegree_eq_zero h0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hne; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    have hU : IsUnit (C (lam ^ 2)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hlam_ne))
    have hassoc : Associated (M.comp L_inv) μ := ⟨hU.unit, mul_comm _ _⟩
    exact hassoc.irreducible hcomp_irred
  -- Check equations (I) and (II)
  have hwS : w * S = - (ofRatHom D₀ b₁ * m₁ - ofRatHom D₀ (2 * b₀)) := by
    dsimp [S]
    rw [mul_comm w, mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]
  have hw2P : w ^ 2 * P = ofRatHom D₀ (b₀ ^ 2) - ofRatHom D₀ (b₁ * b₀) * m₁ +
      ofRatHom D₀ (b₁ ^ 2) * m₀ := by
    dsimp [P]
    rw [mul_comm (w ^ 2), mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hw_ne), mul_one]
  have hI : (w ^ 2 * P).im = 0 := by
    rw [hw2P]
    simp [b₁, b₀, sq]
    ring
  have hII_val : -(w * S).im = b₁ ^ 2 := by
    rw [hwS]
    simp [b₁, b₀]
    ring
  have hII : (w * S).im ≠ 0 := by
    intro h0
    rw [h0, neg_zero] at hII_val
    exact hb₁_ne (sq_eq_zero_iff.mp hII_val.symm)
  -- Express M via M'(U) = U² - (w*S)*U + w²*P at U = b₁*X + b₀
  have hM'_comp : C (ofRatHom D₀ (b₁ ^ 2)) * M =
      (X ^ 2 - C (w * S) * X + C (w ^ 2 * P)).comp (C (ofRatHom D₀ b₁) * X + C (ofRatHom D₀ b₀)) := by
    rw [hM_eq, hwS, hw2P]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp]
    have h2 : ofRatHom D₀ (2 * b₀) = 2 * ofRatHom D₀ b₀ := by
      rw [map_mul, map_ofNat]
    rw [h2]
    simp only [map_pow, map_mul, map_add, map_sub, map_neg, map_ofNat]
    ring
  -- Express c * (b₁²)⁻¹ in terms of w, S
  have hc_formula : c * (ofRatHom D₀ (b₁ ^ 2))⁻¹ =
      (ofRatHom D₀ (-(w * S).im))⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ w)⁻¹ := by
    rw [hII_val, mul_comm c]
    congr 1
    have hcw : conjEquiv D₀ w * (sqrtNeg D₀ * c) = 1 := by
      have hcz : conjEquiv D₀ (-z) = sqrtNeg D₀ * c := by
        ext <;> simp [z]
      rw [← hcz, ← map_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hz_ne), map_one]
    have hne : sqrtNeg D₀ * conjEquiv D₀ w ≠ 0 := by
      apply mul_ne_zero (sqrtNeg_ne_zero D₀)
      intro h0
      have := congrArg (conjEquiv D₀) h0
      rw [conjEquiv_conjEquiv, map_zero] at this
      exact hw_ne this
    apply eq_inv_of_mul_eq_one_right
    calc (sqrtNeg D₀ * conjEquiv D₀ w) * c = conjEquiv D₀ w * (sqrtNeg D₀ * c) := by ring
      _ = 1 := hcw
  -- Now prove the universal scaling/affine equivalence conclusion!
  refine ⟨μ, S, P, w, hμ_monic, hμ_irred, hμ_deg, hμ_dvd_cyclo, hμ_shift,
    hw_ne, hI, hII, ?_⟩
  intro w₀ γ hγ hw_eq
  dsimp only
  set a : ℚ := γ⁻¹ * b₁
  set b : ℚ := γ⁻¹ * b₀
  have ha_ne : a ≠ 0 := mul_ne_zero (inv_ne_zero hγ) hb₁_ne
  set c₀ : QuadField D₀ :=
    (ofRatHom D₀ (-(w₀ * S).im))⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ w₀)⁻¹
  set M₀ : Polynomial (QuadField D₀) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
  set t₀ : Polynomial ℚ := rePoly D₀ (C c₀ * M₀) + 2
  set y₀ : Polynomial ℚ := imPoly D₀ (C c₀ * M₀)
  set q₀ : Polynomial ℚ := C (1 / 4 : ℚ) * (t₀ ^ 2 + (D₀ : Polynomial ℚ) * y₀ ^ 2)
  have hγ_ofRat_ne : ofRatHom D₀ γ ≠ 0 := fun h => hγ (ofRatHom_injective D₀ (by simpa using h))
  have hb₁_ofRat_ne : ofRatHom D₀ (b₁ ^ 2) ≠ 0 :=
    fun h => pow_ne_zero 2 hb₁_ne (ofRatHom_injective D₀ (by simpa using h))
  -- Key scaling identity: C c * M = (C c₀ * M₀).comp (C (ofRatHom D₀ a) * X + C (ofRatHom D₀ b))
  have hmain_comp : C c * M =
      (C c₀ * M₀).comp (C (ofRatHom D₀ a) * X + C (ofRatHom D₀ b)) := by
    have hc_scale : c * (ofRatHom D₀ (b₁ ^ 2))⁻¹ = (ofRatHom D₀ γ ^ 2)⁻¹ * c₀ := by
      have him_scale : -((ofRatHom D₀ γ * w₀ * S).im) = γ * (-(w₀ * S).im) := by
        rw [mul_assoc, mul_im, ofRatHom_re, ofRatHom_im, zero_mul, add_zero]; ring
      rw [hc_formula, hw_eq, him_scale]
      dsimp only [c₀]
      rw [map_mul, mul_inv, map_mul, conjEquiv_ofRat]
      have h1 : (sqrtNeg D₀ * (ofRatHom D₀ γ * conjEquiv D₀ w₀))⁻¹ =
          (ofRatHom D₀ γ)⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ w₀)⁻¹ := by
        rw [mul_left_comm, mul_inv]
      rw [h1, ← inv_pow, sq]
      ring
    have hM_scale : (X ^ 2 - C (w * S) * X + C (w ^ 2 * P)).comp
        (C (ofRatHom D₀ b₁) * X + C (ofRatHom D₀ b₀)) =
        C (ofRatHom D₀ γ ^ 2) * M₀.comp (C (ofRatHom D₀ a) * X + C (ofRatHom D₀ b)) := by
      dsimp [M₀, a, b]
      rw [hw_eq]
      simp only [add_comp, sub_comp, mul_comp, pow_comp, C_comp, X_comp,
        map_mul, map_pow, map_inv₀]
      have hinv : C (ofRatHom D₀ γ) * C (ofRatHom D₀ γ)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hγ_ofRat_ne, map_one]
      have hinv2 : C (ofRatHom D₀ γ) ^ 2 * (C (ofRatHom D₀ γ)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, hinv, one_pow]
      linear_combination
        -(C (ofRatHom D₀ b₁) * X + C (ofRatHom D₀ b₀)) ^ 2 * hinv2 +
        (C (ofRatHom D₀ b₁) * X + C (ofRatHom D₀ b₀)) * C w₀ * C S * C (ofRatHom D₀ γ) * hinv
    calc C c * M
        = C (c * (ofRatHom D₀ (b₁ ^ 2))⁻¹) * (C (ofRatHom D₀ (b₁ ^ 2)) * M) := by
          rw [← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ hb₁_ofRat_ne, mul_one]
      _ = C ((ofRatHom D₀ γ ^ 2)⁻¹ * c₀) *
            (C (ofRatHom D₀ γ ^ 2) * M₀.comp (C (ofRatHom D₀ a) * X + C (ofRatHom D₀ b))) := by
          rw [hc_scale, hM'_comp, hM_scale]
      _ = C ((ofRatHom D₀ γ ^ 2)⁻¹ * ofRatHom D₀ γ ^ 2) *
            (C c₀ * M₀.comp (C (ofRatHom D₀ a) * X + C (ofRatHom D₀ b))) := by
          simp only [map_mul]; ring
      _ = (C c₀ * M₀).comp (C (ofRatHom D₀ a) * X + C (ofRatHom D₀ b)) := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 hγ_ofRat_ne), map_one, one_mul, mul_comp, C_comp]
  -- Extract rePoly and imPoly from hmain_comp
  have hcomp_re_im : ∀ (Q : Polynomial (QuadField D₀)) (L : Polynomial ℚ),
      rePoly D₀ (Q.comp (mapRat D₀ L)) = (rePoly D₀ Q).comp L ∧
      imPoly D₀ (Q.comp (mapRat D₀ L)) = (imPoly D₀ Q).comp L := by
    intro Q L
    have hsplit := eq_mapRat_rePoly_add_imPoly Q
    have hcomp : Q.comp (mapRat D₀ L) =
        mapRat D₀ ((rePoly D₀ Q).comp L) + C (sqrtNeg D₀) * mapRat D₀ ((imPoly D₀ Q).comp L) := by
      conv_lhs => rw [hsplit]
      rw [add_comp, mul_comp, C_comp, ← mapRat_comp, ← mapRat_comp]
    constructor
    · rw [hcomp]; apply poly_ext; intro i; simp [mapRat]
    · rw [hcomp]; apply poly_ext; intro i; simp [mapRat]
  have hL_map : C (ofRatHom D₀ a) * X + C (ofRatHom D₀ b) = mapRat D₀ (C a * X + C b) := by
    simp [mapRat_add, mapRat_mul, mapRat_C, mapRat_X]
  rw [hL_map] at hmain_comp
  have hre_im := hcomp_re_im (C c₀ * M₀) (C a * X + C b)
  have hft : f.t = t₀.comp (C a * X + C b) := by
    have h1 : f.t - 2 = (rePoly D₀ (C c₀ * M₀)).comp (C a * X + C b) := by
      rw [hre_ty, hmain_comp, hre_im.1]
    dsimp [t₀]
    rw [add_comp, ofNat_comp]
    linear_combination h1
  have hfy : C s * f.y = y₀.comp (C a * X + C b) := by
    rw [him_ty, hmain_comp, hre_im.2]
  have hfq : f.q = q₀.comp (C a * X + C b) := by
    have h4 : (4 : Polynomial ℚ) * f.q = (4 : Polynomial ℚ) * q₀.comp (C a * X + C b) := by
      rw [f.hCM, hft]
      have hy2 : f.y ^ 2 = (y₀.comp (C a * X + C b)) ^ 2 := by
        rw [← hfy, mul_pow, ← map_pow, hs_sq, map_one, one_mul]
      rw [hy2]
      dsimp [q₀]
      simp only [mul_comp, add_comp, pow_comp, C_comp, natCast_comp]
      have h4C : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
        rw [← map_ofNat C 4, ← map_mul]; norm_num
      rw [← mul_assoc, h4C, one_mul]
    exact mul_left_cancel₀ (by norm_num : (4 : Polynomial ℚ) ≠ 0) h4
  exact isAffEquiv_of_qt f ha_ne hfq hft

/-! ### Step 4: Totient Extraction from `μ ∣ mapRat D₀ Φ_k` -/

/-- If `μ : Polynomial (QuadField D₀)` is monic irreducible of degree 2 dividing `mapRat D₀ Φ_k`,
then `Nat.totient k ∣ 4`, hence `k ∈ {3, 4, 5, 6, 8, 10, 12}` (since `k = 1, 2` are impossible). -/
lemma degree_four_k_cases {k D₀ : ℕ} [Fact (0 < D₀)]
    (f : IdealPairingFamily k D₀) {μ : Polynomial (QuadField D₀)}
    (hμ_monic : μ.Monic) (hμ_irred : Irreducible μ) (hμ_deg : μ.natDegree = 2)
    (hμ_dvd : μ ∣ mapRat D₀ (Polynomial.cyclotomic k ℚ)) :
    k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 := by
  have hΦ_irred : Irreducible (Polynomial.cyclotomic k ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by have := f.hk; omega)
  have hdvd4 : Nat.totient k ∣ 4 := by
    by_cases hself : μ = conjPoly D₀ μ
    · have hreal : μ = mapRat D₀ (rePoly D₀ μ) := (conjPoly_eq_self_iff μ).mp hself.symm
      have hdvd_rat : rePoly D₀ μ ∣ Polynomial.cyclotomic k ℚ := by
        rw [← mapRat_dvd_mapRat_iff (D := D₀), ← hreal]; exact hμ_dvd
      have hre_deg : (rePoly D₀ μ).natDegree = 2 := by
        have := congrArg natDegree hreal; rw [mapRat_natDegree] at this; omega
      obtain ⟨u, hu⟩ := hdvd_rat
      rcases hΦ_irred.isUnit_or_isUnit hu with h1 | h2
      · have h0 := natDegree_eq_zero_of_isUnit h1; omega
      · have hu0 := natDegree_eq_zero_of_isUnit h2
        have hre_ne : rePoly D₀ μ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hre_deg; omega
        have hdeg := congrArg natDegree hu
        rw [natDegree_mul hre_ne h2.ne_zero, hu0, add_zero, hre_deg,
            Polynomial.natDegree_cyclotomic] at hdeg
        rw [hdeg]; norm_num
    · have hconj_monic : (conjPoly D₀ μ).Monic := conjPoly_monic hμ_monic
      have hconj_irred : Irreducible (conjPoly D₀ μ) := conjPoly_irreducible hμ_irred
      have hconj_dvd : conjPoly D₀ μ ∣ mapRat D₀ (Polynomial.cyclotomic k ℚ) := by
        rw [← conjPoly_mapRat]; exact conjPoly_dvd_conjPoly hμ_dvd
      have hcop : IsCoprime μ (conjPoly D₀ μ) := by
        rw [hμ_irred.coprime_iff_not_dvd]
        intro hdvd
        have hle : (conjPoly D₀ μ).natDegree ≤ μ.natDegree := by rw [conjPoly_natDegree]
        have heq := eq_C_mul_of_dvd_monic_of_natDegree_le hμ_monic hdvd hle
        have hlc : (conjPoly D₀ μ).coeff μ.natDegree = 1 := by
          rw [← conjPoly_natDegree μ, ← leadingCoeff, hconj_monic.leadingCoeff]
        rw [hlc, map_one, one_mul] at heq
        exact hself heq.symm
      have hprod_dvd : μ * conjPoly D₀ μ ∣ mapRat D₀ (Polynomial.cyclotomic k ℚ) :=
        hcop.mul_dvd hμ_dvd hconj_dvd
      set g := rePoly D₀ (μ * conjPoly D₀ μ)
      have hprod_eq : μ * conjPoly D₀ μ = mapRat D₀ g := mul_conjPoly_eq_mapRat μ
      have hg_dvd : g ∣ Polynomial.cyclotomic k ℚ := by
        rw [← mapRat_dvd_mapRat_iff (D := D₀), ← hprod_eq]; exact hprod_dvd
      have hg_deg : g.natDegree = 4 := by
        have := congrArg natDegree hprod_eq
        rw [mapRat_natDegree, natDegree_mul hμ_irred.ne_zero hconj_irred.ne_zero,
            conjPoly_natDegree, hμ_deg] at this
        omega
      obtain ⟨u, hu⟩ := hg_dvd
      rcases hΦ_irred.isUnit_or_isUnit hu with h1 | h2
      · have h0 := natDegree_eq_zero_of_isUnit h1; omega
      · have hu0 := natDegree_eq_zero_of_isUnit h2
        have hg_ne : g ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hg_deg; omega
        have hdeg := congrArg natDegree hu
        rw [natDegree_mul hg_ne h2.ne_zero, hu0, add_zero, hg_deg,
            Polynomial.natDegree_cyclotomic] at hdeg
        rw [hdeg]
  rcases totient_dvd_four_cases f.hk hdvd4 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((theorem_A1 (Or.inl rfl)).false f).elim
  · exact ((theorem_A1 (Or.inr rfl)).false f).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-! ### Step 5: Exhaustive Quadratic-Factor Analysis in `QuadField D₀` -/

/-- No element of `QuadField D` (`D > 0`) has square equal to a prime `p`. -/
lemma quadField_sq_ne_prime {D : ℕ} [hD : Fact (0 < D)] (p : ℕ) (hp : Nat.Prime p)
    (x : QuadField D) : x ^ 2 ≠ ofRatHom D p := by
  intro h
  have hre := congrArg re h
  have him := congrArg im h
  simp [sq] at hre him
  have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr hD.out
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have h2 : x.re * x.im = 0 := by linarith
  rcases mul_eq_zero.mp h2 with hre0 | him0
  · rw [hre0] at hre
    nlinarith [sq_nonneg x.im]
  · rw [him0] at hre
    have hsq : x.re ^ 2 = (p : ℚ) := by linarith
    exact not_sq_of_prime p hp x.re hsq

/-- If `x² = -ofRatHom D₀ p` in `QuadField D₀` with `D₀` squarefree and `p` squarefree (`p > 0`),
then `D₀ = p` and `x = ± sqrtNeg D₀`. -/
lemma quadField_sq_eq_neg_sqfree {D₀ p : ℕ} [hD : Fact (0 < D₀)]
    (hsf₀ : Squarefree D₀) (hsfp : Squarefree p) (hp : 0 < p)
    {x : QuadField D₀} (hx : x ^ 2 = - ofRatHom D₀ p) :
    D₀ = p ∧ (x = sqrtNeg D₀ ∨ x = - sqrtNeg D₀) := by
  have hre := congrArg re hx
  have him := congrArg im hx
  simp [sq] at hre him
  have hDpos : (0 : ℚ) < D₀ := Nat.cast_pos.mpr hD.out
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have h2 : x.re * x.im = 0 := by linarith
  have hre0 : x.re = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · rw [h] at hre; nlinarith [sq_nonneg x.re]
  rw [hre0] at hre
  have hmul : (D₀ : ℚ) * x.im ^ 2 = (p : ℚ) := by linarith
  have hD_eq : D₀ = p := squarefree_eq_of_mul_rat_sq hsf₀ hsfp hD.out hp hmul
  have hD_cast : (D₀ : ℚ) = (p : ℚ) := congrArg Nat.cast hD_eq
  rw [hD_cast] at hmul
  have him2 : x.im ^ 2 = 1 := by nlinarith
  have him_cases : x.im = 1 ∨ x.im = -1 := by
    have : (x.im - 1) * (x.im + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  refine ⟨hD_eq, ?_⟩
  rcases him_cases with h1 | hm1
  · left; ext <;> simp [hre0, h1]
  · right; ext <;> simp [hre0, hm1]

/-- Extract the 4 coefficient equations from a monic quadratic factorization of a monic quartic. -/
lemma quartic_factor_coeffs {F : Type*} [Field F] {p3 p2 p1 p0 : F}
    {μ : Polynomial F} (hμ_monic : μ.Monic) (hμ_deg : μ.natDegree = 2)
    (hdvd : μ ∣ X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0) :
    ∃ (A B E G : F),
      μ = X ^ 2 + C A * X + C B ∧
      A + E = p3 ∧ B + G + A * E = p2 ∧ A * G + B * E = p1 ∧ B * G = p0 := by
  obtain ⟨ν, hν⟩ := hdvd
  set Q : Polynomial F := X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0
  have hQ_deg : Q.natDegree = 4 := by dsimp [Q]; compute_degree!
  have hQ_monic : Q.Monic := by
    rw [Monic, leadingCoeff, hQ_deg]; dsimp [Q]; simp [coeff_X_pow]
  have hν_ne : ν ≠ 0 := by rintro rfl; simp [hQ_monic.ne_zero] at hν
  have hν_deg : ν.natDegree = 2 := by
    have := congrArg natDegree hν
    rw [hQ_deg, natDegree_mul hμ_monic.ne_zero hν_ne, hμ_deg] at this
    omega
  have hν_monic : ν.Monic := by
    have := congrArg leadingCoeff hν
    rw [hQ_monic.leadingCoeff, leadingCoeff_mul, hμ_monic.leadingCoeff, one_mul] at this
    exact this.symm
  set A := μ.coeff 1
  set B := μ.coeff 0
  set E := ν.coeff 1
  set G := ν.coeff 0
  have hμ_eq : μ = X ^ 2 + C A * X + C B := by
    apply poly_ext; intro n
    match n with
    | 0 => simp [B]
    | 1 => simp [A]
    | 2 =>
      have : μ.coeff 2 = 1 := by rw [← hμ_deg, ← leadingCoeff, hμ_monic.leadingCoeff]
      simp [this]
    | n + 3 => rw [coeff_eq_zero_of_natDegree_lt (by omega : μ.natDegree < n + 3)]; simp [coeff_X_pow]
  have hν_eq : ν = X ^ 2 + C E * X + C G := by
    apply poly_ext; intro n
    match n with
    | 0 => simp [G]
    | 1 => simp [E]
    | 2 =>
      have : ν.coeff 2 = 1 := by rw [← hν_deg, ← leadingCoeff, hν_monic.leadingCoeff]
      simp [this]
    | n + 3 => rw [coeff_eq_zero_of_natDegree_lt (by omega : ν.natDegree < n + 3)]; simp [coeff_X_pow]
  have hprod : Q = X ^ 4 + C (A + E) * X ^ 3 + C (B + G + A * E) * X ^ 2 +
      C (A * G + B * E) * X + C (B * G) := by
    rw [hν, hμ_eq, hν_eq]; simp only [map_add, map_mul]; ring
  have hcoeff : ∀ (c3 c2 c1 c0 : F),
      (X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 3 = c3 ∧
      (X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 2 = c2 ∧
      (X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 1 = c1 ∧
      (X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff 0 = c0 := by
    intro c3 c2 c1 c0
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
  have hl := hcoeff p3 p2 p1 p0
  have hr := hcoeff (A + E) (B + G + A * E) (A * G + B * E) (B * G)
  refine ⟨A, B, E, G, hμ_eq, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun p => p.coeff 3) hprod; rw [hl.1, hr.1] at this; exact this.symm
  · have := congrArg (fun p => p.coeff 2) hprod; rw [hl.2.1, hr.2.1] at this; exact this.symm
  · have := congrArg (fun p => p.coeff 1) hprod; rw [hl.2.2.1, hr.2.2.1] at this; exact this.symm
  · have := congrArg (fun p => p.coeff 0) hprod; rw [hl.2.2.2, hr.2.2.2] at this; exact this.symm

/-- `Φ₅` has no monic quadratic factor over `QuadField D₀`. -/
lemma no_quad_factor_cyclo5 {D₀ : ℕ} [Fact (0 < D₀)] {μ : Polynomial (QuadField D₀)}
    (hμ_monic : μ.Monic) (hμ_deg : μ.natDegree = 2)
    (hdvd : μ ∣ mapRat D₀ (Polynomial.cyclotomic 5 ℚ)) : False := by
  rw [cyclotomic_5] at hdvd
  have hform : mapRat D₀ (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) =
      X ^ 4 + C (1 : QuadField D₀) * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 1 := by
    simp [mapRat_add, mapRat_pow, mapRat_X, mapRat_one]
  rw [hform] at hdvd
  obtain ⟨A, B, E, G, _, h3, h2, h1, h0⟩ := quartic_factor_coeffs hμ_monic hμ_deg hdvd
  by_cases hBG : B = G
  · subst hBG
    have hB2 : (B - 1) * (B + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hB2 with hB1 | hBm1
    · have hB : B = 1 := sub_eq_zero.mp hB1
      have hsq5 : (2 * A - 1) ^ 2 = ofRatHom D₀ 5 := by
        have hAE : A * E = -1 := by linear_combination h2 - 2 * hB
        have h5 : (5 : QuadField D₀) = ofRatHom D₀ 5 := by ext <;> simp
        rw [← h5]
        linear_combination 4 * A * h3 - 4 * hAE
      exact quadField_sq_ne_prime 5 (by decide) (2 * A - 1) hsq5
    · have hB : B = -1 := eq_neg_of_add_eq_zero_left hBm1
      have hcontra : (2 : QuadField D₀) = 0 := by
        linear_combination -h1 - h3 + (A + E) * hB
      have := congrArg re hcontra
      have h2re : (2 : QuadField D₀).re = 2 := rfl
      rw [h2re, zero_re] at this
      norm_num at this
  · set s := B + G
    have hpoly : (s - 2) * (s ^ 2 + s - 1) = 0 := by
      have hA : A * (G - B) = 1 - B := by linear_combination h1 - B * h3
      have hE : E * (B - G) = 1 - G := by linear_combination h1 - G * h3
      have hmul : - A * E * (G - B) ^ 2 = (1 - B) * (1 - G) := by
        calc - A * E * (G - B) ^ 2 = (A * (G - B)) * (E * (B - G)) := by ring
          _ = (1 - B) * (1 - G) := by rw [hA, hE]
      have hGB2 : (G - B) ^ 2 = s ^ 2 - 4 := by dsimp [s]; linear_combination -4 * h0
      have hAE : A * E = 1 - s := by dsimp [s]; linear_combination h2
      have hrhs : (1 - B) * (1 - G) = 2 - s := by dsimp [s]; linear_combination h0
      have hmul' : -(1 - s) * (s ^ 2 - 4) = 2 - s := by
        calc -(1 - s) * (s ^ 2 - 4) = - A * E * (G - B) ^ 2 := by rw [← hAE, ← hGB2]; ring
          _ = (1 - B) * (1 - G) := hmul
          _ = 2 - s := hrhs
      linear_combination hmul'
    rcases mul_eq_zero.mp hpoly with hs2 | hquad
    · have hB1 : (B - 1) ^ 2 = 0 := by dsimp [s] at hs2; linear_combination B * hs2 - h0
      have hB : B = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hB1)
      have hG : G = 1 := by dsimp [s] at hs2; linear_combination hs2 - hB
      exact hBG (hB.trans hG.symm)
    · have hsq5 : (2 * s + 1) ^ 2 = ofRatHom D₀ 5 := by
        have h5 : (5 : QuadField D₀) = ofRatHom D₀ 5 := by ext <;> simp
        rw [← h5]; linear_combination 4 * hquad
      exact quadField_sq_ne_prime 5 (by decide) (2 * s + 1) hsq5

/-- `Φ₁₀` has no monic quadratic factor over `QuadField D₀` (reduces to `Φ₅` via `X ↦ -X`). -/
lemma no_quad_factor_cyclo10 {D₀ : ℕ} [Fact (0 < D₀)] {μ : Polynomial (QuadField D₀)}
    (hμ_monic : μ.Monic) (hμ_deg : μ.natDegree = 2)
    (hdvd : μ ∣ mapRat D₀ (Polynomial.cyclotomic 10 ℚ)) : False := by
  have hdvd5 : μ.comp (-X) ∣ mapRat D₀ (Polynomial.cyclotomic 5 ℚ) := by
    have h1 := dvd_comp_of_dvd hdvd (-X)
    have hcomp : (mapRat D₀ (Polynomial.cyclotomic 10 ℚ)).comp (-X) =
        mapRat D₀ (Polynomial.cyclotomic 5 ℚ) := by
      rw [cyclotomic_10, cyclotomic_5]
      simp only [mapRat_add, mapRat_sub, mapRat_pow, mapRat_X, mapRat_one,
        add_comp, sub_comp, pow_comp, X_comp, one_comp]
      ring
    rwa [hcomp] at h1
  have hdeg' : (μ.comp (-X)).natDegree = 2 := by
    rw [natDegree_comp, hμ_deg, natDegree_neg, natDegree_X, mul_one]
  have hmonic' : (μ.comp (-X)).Monic := by
    rw [Monic, leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; omega),
        hμ_monic.leadingCoeff, one_mul, hμ_deg]
    have hlc : (-X : Polynomial (QuadField D₀)).leadingCoeff = -1 := by
      rw [leadingCoeff_neg, leadingCoeff_X]
    rw [hlc]; norm_num
  exact no_quad_factor_cyclo5 hmonic' hdeg' hdvd5

/-- Eliminate `k = 8` for ALL squarefree `D₀ > 0` (forces `√2 ∈ ℚ` in both `D₀ = 1` and `D₀ = 2`). -/
lemma no_case_k8 {D₀ : ℕ} [Fact (0 < D₀)] (hsf : Squarefree D₀)
    {μ : Polynomial (QuadField D₀)} {S P w : QuadField D₀}
    (hμ_monic : μ.Monic) (hμ_deg : μ.natDegree = 2)
    (hμ_dvd : μ ∣ mapRat D₀ (Polynomial.cyclotomic 8 ℚ))
    (hμ_shift : μ.comp (X + 1) = X ^ 2 - C S * X + C P)
    (hw_ne : w ≠ 0) (hI : (w ^ 2 * P).im = 0) : False := by
  rw [cyclotomic_8] at hμ_dvd
  have hform : mapRat D₀ (X ^ 4 + 1) =
      X ^ 4 + C (0 : QuadField D₀) * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 1 := by
    simp [mapRat_add, mapRat_pow, mapRat_X, mapRat_one]
  rw [hform] at hμ_dvd
  obtain ⟨A, B, E, G, hμ_eq, h3, h2, h1, h0⟩ := quartic_factor_coeffs hμ_monic hμ_deg hμ_dvd
  have hE : E = -A := eq_neg_of_add_eq_zero_right h3
  have h3' : A * (G - B) = 0 := by linear_combination h1 - B * h3
  -- Extract P = μ(1) = 1 + A + B
  have hP_eq : P = 1 + A + B := by
    have hev := congrArg (eval 0) hμ_shift
    rw [eval_comp, hμ_eq] at hev
    simp at hev
    linear_combination hev.symm
  rcases mul_eq_zero.mp h3' with hA0 | hGB
  · -- A = 0 ⇒ B + G = 0 and B * G = 1 ⇒ B² = -1 ⇒ D₀ = 1, B = ±√(-1)
    have hBsq : B ^ 2 = - ofRatHom D₀ (1 : ℕ) := by
      rw [hA0, zero_mul, add_zero] at h2
      have h1_cast : ofRatHom D₀ (1 : ℕ) = (1 : QuadField D₀) := by ext <;> simp
      rw [h1_cast]
      linear_combination B * h2 - h0
    obtain ⟨hD1, hB_cases⟩ := quadField_sq_eq_neg_sqfree hsf squarefree_one Nat.one_pos hBsq
    subst hD1
    have hP_val : P = 1 + sqrtNeg 1 ∨ P = 1 - sqrtNeg 1 := by
      rcases hB_cases with rfl | rfl
      · left; rw [hP_eq, hA0, add_zero]
      · right; rw [hP_eq, hA0, add_zero]; ring
    have hv_ne : w.im ≠ 0 := by
      intro hv0
      rcases hP_val with hP1 | hP2
      · rw [hP1] at hI
        simp [sq, hv0] at hI
        exact hw_ne (by ext <;> assumption)
      · rw [hP2] at hI
        simp [sq, hv0] at hI
        exact hw_ne (by ext <;> assumption)
    rcases hP_val with hP1 | hP2
    · rw [hP1] at hI
      simp [sq] at hI
      have hsq2 : ((w.re + w.im) / w.im) ^ 2 = (2 : ℕ) := by
        push_cast; field_simp; linear_combination hI
      exact not_sq_of_prime 2 Nat.prime_two _ hsq2
    · rw [hP2] at hI
      simp [sq] at hI
      have hsq2 : ((w.re - w.im) / w.im) ^ 2 = (2 : ℕ) := by
        push_cast; field_simp; linear_combination -hI
      exact not_sq_of_prime 2 Nat.prime_two _ hsq2
  · -- G = B ⇒ B² = 1 ⇒ B = ±1
    have hG : G = B := sub_eq_zero.mp hGB
    rw [hG] at h0 h2
    have hB2 : (B - 1) * (B + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hB2 with hB1 | hBm1
    · -- B = 1 ⇒ A² = 2, impossible in QuadField D₀
      have hB : B = 1 := sub_eq_zero.mp hB1
      have hAsq : A ^ 2 = ofRatHom D₀ 2 := by
        have h2' : (2 : QuadField D₀) = ofRatHom D₀ 2 := by ext <;> simp
        rw [← h2']
        linear_combination -h2 + A * hE + 2 * hB
      exact quadField_sq_ne_prime 2 Nat.prime_two A hAsq
    · -- B = -1 ⇒ A² = -2 ⇒ D₀ = 2, A = ±√(-2)
      have hB : B = -1 := eq_neg_of_add_eq_zero_left hBm1
      have hAsq : A ^ 2 = - ofRatHom D₀ (2 : ℕ) := by
        have h2' : (2 : QuadField D₀) = ofRatHom D₀ (2 : ℕ) := by ext <;> simp
        rw [← h2']
        linear_combination -h2 + A * hE + 2 * hB
      obtain ⟨hD2, hA_cases⟩ :=
        quadField_sq_eq_neg_sqfree hsf Nat.prime_two.squarefree (by omega) hAsq
      subst hD2
      have hP_val : P = sqrtNeg 2 ∨ P = - sqrtNeg 2 := by
        rcases hA_cases with rfl | rfl
        · left; rw [hP_eq, hB]; ring
        · right; rw [hP_eq, hB]; ring
      have hv_ne : w.im ≠ 0 := by
        intro hv0
        rcases hP_val with hP1 | hP2
        · rw [hP1] at hI; simp [sq, hv0] at hI
          exact hw_ne (by ext <;> assumption)
        · rw [hP2] at hI; simp [sq, hv0] at hI
          exact hw_ne (by ext <;> assumption)
      rcases hP_val with hP1 | hP2
      · rw [hP1] at hI; simp [sq] at hI
        have hsq2 : (w.re / w.im) ^ 2 = (2 : ℕ) := by
          push_cast; field_simp; linear_combination hI
        exact not_sq_of_prime 2 Nat.prime_two _ hsq2
      · rw [hP2] at hI; simp [sq] at hI
        have hsq2 : (w.re / w.im) ^ 2 = (2 : ℕ) := by
          push_cast; field_simp; linear_combination -hI
        exact not_sq_of_prime 2 Nat.prime_two _ hsq2

/-- Helper to evaluate `rePoly D₀ (C c₀ * M₀)` and `imPoly D₀ (C c₀ * M₀)` for a concrete
quadratic `M₀ = X² + C p₁ * X + C p₀`. -/
lemma rePoly_imPoly_quad {D₀ : ℕ} (c₀ p₁ p₀ : QuadField D₀) :
    rePoly D₀ (C c₀ * (X ^ 2 + C p₁ * X + C p₀)) =
      C c₀.re * X ^ 2 + C (c₀ * p₁).re * X + C (c₀ * p₀).re ∧
    imPoly D₀ (C c₀ * (X ^ 2 + C p₁ * X + C p₀)) =
      C c₀.im * X ^ 2 + C (c₀ * p₁).im * X + C (c₀ * p₀).im := by
  have hdeg : (C c₀ * (X ^ 2 + C p₁ * X + C p₀)).natDegree ≤ 2 := by compute_degree!
  constructor
  · apply poly_ext; intro n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp [coeff_X_pow]
    | n + 3 =>
      rw [coeff_rePoly, coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · apply poly_ext; intro n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 => simp [coeff_X_pow]
    | n + 3 =>
      rw [coeff_imPoly, coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

/-- Helper for `k ∈ {3, 4, 6}` (`m = 3, 2, 1`): unique family `qLow m D₀, tLow m D₀` up to `Aff₁(ℚ)`. -/
lemma classify_low_k {k D₀ : ℕ} [Fact (0 < D₀)] (m : ℕ) (hm : 0 < m)
    (f : IdealPairingFamily k D₀)
    {μ : Polynomial (QuadField D₀)} {S P w : QuadField D₀}
    (hμ_monic : μ.Monic) (hμ_deg : μ.natDegree = 2)
    (hμ_dvd : μ ∣ mapRat D₀ (Polynomial.cyclotomic k ℚ))
    (hΦ_eq : (Polynomial.cyclotomic k ℚ).comp (X + 1) = X ^ 2 + C (m : ℚ) * X + C (m : ℚ))
    (hμ_shift : μ.comp (X + 1) = X ^ 2 - C S * X + C P)
    (hI : (w ^ 2 * P).im = 0) (hII : (w * S).im ≠ 0)
    (hparam : ∀ (w₀ : QuadField D₀) (γ : ℚ), γ ≠ 0 → w = ofRatHom D₀ γ * w₀ →
      let c₀ : QuadField D₀ :=
        (ofRatHom D₀ (-(w₀ * S).im))⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ w₀)⁻¹
      let M₀ : Polynomial (QuadField D₀) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
      let t₀ : Polynomial ℚ := rePoly D₀ (C c₀ * M₀) + 2
      let y₀ : Polynomial ℚ := imPoly D₀ (C c₀ * M₀)
      let q₀ : Polynomial ℚ := C (1 / 4 : ℚ) * (t₀ ^ 2 + (D₀ : Polynomial ℚ) * y₀ ^ 2)
      IsAffEquiv f q₀ t₀) :
    IsAffEquiv f (qLow m D₀) (tLow m D₀) := by
  -- Both μ and mapRat D₀ Φ_k are monic of degree 2, so μ = mapRat D₀ Φ_k!
  have hΦ_deg : (Polynomial.cyclotomic k ℚ).natDegree = 2 := by
    have h1 := congrArg natDegree hΦ_eq
    have hX1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by rw [← map_one C, natDegree_X_add_C]
    rw [natDegree_comp, hX1, mul_one] at h1
    have h2 : (X ^ 2 + C (m : ℚ) * X + C (m : ℚ)).natDegree = 2 := by compute_degree!
    omega
  have hΦ_monic : (Polynomial.cyclotomic k ℚ).Monic := Polynomial.cyclotomic.monic k ℚ
  have hμ_eq_Φ : μ = mapRat D₀ (Polynomial.cyclotomic k ℚ) := by
    have hle : (mapRat D₀ (Polynomial.cyclotomic k ℚ)).natDegree ≤ μ.natDegree := by
      rw [mapRat_natDegree, hΦ_deg, hμ_deg]
    have heq := eq_C_mul_of_dvd_monic_of_natDegree_le hμ_monic hμ_dvd hle
    have hlc : (mapRat D₀ (Polynomial.cyclotomic k ℚ)).coeff μ.natDegree = 1 := by
      rw [hμ_deg, ← hΦ_deg, ← mapRat_natDegree (D := D₀), ← leadingCoeff]
      exact (hΦ_monic.map (ofRatHom D₀)).leadingCoeff
    rw [hlc, map_one, one_mul] at heq
    exact heq.symm
  have hshift_eq : X ^ 2 - C S * X + C P =
      X ^ 2 + C (ofRatHom D₀ m) * X + C (ofRatHom D₀ m) := by
    rw [← hμ_shift, hμ_eq_Φ]
    have h1 : (mapRat D₀ (Polynomial.cyclotomic k ℚ)).comp (X + 1) =
        mapRat D₀ ((Polynomial.cyclotomic k ℚ).comp (X + 1)) := by
      rw [mapRat_comp, mapRat_add, mapRat_X, mapRat_one]
    rw [h1, hΦ_eq]
    simp [mapRat_add, mapRat_mul, mapRat_pow, mapRat_X]
  have hS : S = - ofRatHom D₀ m := by
    have := congrArg (fun p => p.coeff 1) hshift_eq
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    norm_num at this
    have hcast : (m : QuadField D₀) = ofRatHom D₀ m := by ext <;> simp
    rw [← hcast]
    linear_combination -this
  have hP : P = ofRatHom D₀ m := by
    have := congrArg (fun p => p.coeff 0) hshift_eq
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    norm_num at this
    exact this
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hD₀_ne : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : 0 < D₀).ne'
  have hw_im_ne : w.im ≠ 0 := by
    intro h0; apply hII; rw [hS]; simp [h0]
  have hw_re0 : w.re = 0 := by
    rw [hP] at hI; simp [sq] at hI
    rcases hI with h | h
    · exact (mul_eq_zero.mp (by linarith : w.re * w.im = 0)).resolve_right hw_im_ne
    · omega
  have hw_scale : w = ofRatHom D₀ w.im * sqrtNeg D₀ := by
    ext <;> simp [hw_re0]
  have haff := hparam (sqrtNeg D₀) w.im hw_im_ne hw_scale
  set c₀ : QuadField D₀ :=
    (ofRatHom D₀ (-(sqrtNeg D₀ * S).im))⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ (sqrtNeg D₀))⁻¹
  set M₀ : Polynomial (QuadField D₀) := X ^ 2 - C (sqrtNeg D₀ * S) * X + C (sqrtNeg D₀ ^ 2 * P)
  have hc₀_val : c₀ = ofRatHom D₀ ((m * D₀ : ℚ)⁻¹) := by
    have h1 : -(sqrtNeg D₀ * S).im = m := by rw [hS]; simp
    have h2 : sqrtNeg D₀ * conjEquiv D₀ (sqrtNeg D₀) = ofRatHom D₀ D₀ := by
      ext <;> simp
    change (ofRatHom D₀ (-(sqrtNeg D₀ * S).im))⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ (sqrtNeg D₀))⁻¹ = _
    rw [h1, h2, ← map_inv₀, ← map_inv₀, ← map_mul]
    congr 1; field_simp
  have hM₀_val : M₀ = X ^ 2 + C (ofRatHom D₀ m * sqrtNeg D₀) * X + C (- ofRatHom D₀ (m * D₀)) := by
    dsimp only [M₀]
    have h1 : -(sqrtNeg D₀ * S) = ofRatHom D₀ m * sqrtNeg D₀ := by rw [hS]; ext <;> simp
    have h2 : sqrtNeg D₀ ^ 2 * P = - ofRatHom D₀ (m * D₀) := by
      rw [hP, sq]; ext; (simp; ring); simp
    rw [h2]
    have : - C (sqrtNeg D₀ * S) = C (- (sqrtNeg D₀ * S)) := (map_neg C _).symm
    linear_combination X * (this.trans (congrArg C h1))
  have hre_im_low : rePoly D₀ (C c₀ * M₀) = C ((m * D₀ : ℚ)⁻¹) * X ^ 2 + C (-1 : ℚ) ∧
      imPoly D₀ (C c₀ * M₀) = C ((D₀ : ℚ)⁻¹) * X := by
    rw [hc₀_val, hM₀_val]
    have hr := rePoly_imPoly_quad (ofRatHom D₀ ((m * D₀ : ℚ)⁻¹))
      (ofRatHom D₀ m * sqrtNeg D₀) (- ofRatHom D₀ (m * D₀))
    rw [hr.1, hr.2]
    constructor
    · have h0 : (ofRatHom D₀ (m * D₀ : ℚ)⁻¹ * -ofRatHom D₀ (m * D₀)).re = -1 := by
        simp; field_simp
      have h1 : (ofRatHom D₀ (m * D₀ : ℚ)⁻¹ * (ofRatHom D₀ m * sqrtNeg D₀)).re = 0 := by simp
      have h2 : (ofRatHom D₀ (m * D₀ : ℚ)⁻¹).re = (m * D₀ : ℚ)⁻¹ := rfl
      rw [h0, h1, h2]; simp
    · have h0 : (ofRatHom D₀ (m * D₀ : ℚ)⁻¹ * -ofRatHom D₀ (m * D₀)).im = 0 := by simp
      have h1 : (ofRatHom D₀ (m * D₀ : ℚ)⁻¹ * (ofRatHom D₀ m * sqrtNeg D₀)).im = (D₀ : ℚ)⁻¹ := by
        simp; field_simp
      have h2 : (ofRatHom D₀ (m * D₀ : ℚ)⁻¹).im = 0 := rfl
      rw [h0, h1, h2]; simp
  have ht₀_eq : rePoly D₀ (C c₀ * M₀) + 2 = C ((m * D₀ : ℚ)⁻¹) * X ^ 2 + 1 := by
    rw [hre_im_low.1]; simp; ring
  have hy₀_eq : imPoly D₀ (C c₀ * M₀) = C ((D₀ : ℚ)⁻¹) * X := hre_im_low.2
  -- Rescale U = (m * D₀) * Z, i.e., Z = (m * D₀)⁻¹ * U
  refine isAffEquiv_comp_aff haff (u := (m * D₀ : ℚ)⁻¹) (v := 0)
    (inv_ne_zero (mul_ne_zero hm_ne hD₀_ne)) ?_ ?_
  · rw [ht₀_eq, hy₀_eq]
    unfold qLow
    simp only [mul_comp, add_comp, pow_comp, C_comp, X_comp, one_comp, map_zero, add_zero]
    congr 1
    have hD' : (D₀ : Polynomial ℚ) = C (D₀ : ℚ) := by simp
    rw [hD']
    have h1 : C ((m * D₀ : ℕ) : ℚ) * (C (m * D₀ : ℚ)⁻¹ * X) ^ 2 = C (m * D₀ : ℚ)⁻¹ * X ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]; congr 2; push_cast; field_simp
    have h2 : C ((m ^ 2 * D₀ : ℕ) : ℚ) * (C (m * D₀ : ℚ)⁻¹ * X) ^ 2 =
        C (D₀ : ℚ) * (C (D₀ : ℚ)⁻¹ * X) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 2; push_cast; field_simp
    rw [h1, h2]
  · rw [ht₀_eq]
    unfold tLow
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, one_comp, map_zero, add_zero]
    have h1 : C ((m * D₀ : ℕ) : ℚ) * (C (m * D₀ : ℚ)⁻¹ * X) ^ 2 = C (m * D₀ : ℚ)⁻¹ * X ^ 2 := by
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]; congr 2; push_cast; field_simp
    rw [h1]

/-- Classification of `k = 12`: `D₀ = 1` gives `q12_1a` or `q12_1b`; `D₀ = 3` gives `q12_3a` or `qBN`. -/
lemma classify_k12 {D₀ : ℕ} [Fact (0 < D₀)] (hsf : Squarefree D₀)
    (f : IdealPairingFamily 12 D₀)
    {μ : Polynomial (QuadField D₀)} {S P w : QuadField D₀}
    (hμ_monic : μ.Monic) (hμ_deg : μ.natDegree = 2)
    (hμ_dvd : μ ∣ mapRat D₀ (Polynomial.cyclotomic 12 ℚ))
    (hμ_shift : μ.comp (X + 1) = X ^ 2 - C S * X + C P)
    (hw_ne : w ≠ 0) (hI : (w ^ 2 * P).im = 0)
    (hparam : ∀ (w₀ : QuadField D₀) (γ : ℚ), γ ≠ 0 → w = ofRatHom D₀ γ * w₀ →
      let c₀ : QuadField D₀ :=
        (ofRatHom D₀ (-(w₀ * S).im))⁻¹ * (sqrtNeg D₀ * conjEquiv D₀ w₀)⁻¹
      let M₀ : Polynomial (QuadField D₀) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
      let t₀ : Polynomial ℚ := rePoly D₀ (C c₀ * M₀) + 2
      let y₀ : Polynomial ℚ := imPoly D₀ (C c₀ * M₀)
      let q₀ : Polynomial ℚ := C (1 / 4 : ℚ) * (t₀ ^ 2 + (D₀ : Polynomial ℚ) * y₀ ^ 2)
      IsAffEquiv f q₀ t₀) :
    (D₀ = 1 ∧ (IsAffEquiv f q12_1a t12_1a ∨ IsAffEquiv f q12_1b t12_1b)) ∨
    (D₀ = 3 ∧ (IsAffEquiv f q12_3a t12_3a ∨ IsAffEquiv f qBN tBN)) := by
  rw [cyclotomic_12] at hμ_dvd
  have hform : mapRat D₀ (X ^ 4 - X ^ 2 + 1) =
      X ^ 4 + C (0 : QuadField D₀) * X ^ 3 + C (-1) * X ^ 2 + C 0 * X + C 1 := by
    simp [mapRat_add, mapRat_sub, mapRat_pow, mapRat_X, mapRat_one]; ring
  rw [hform] at hμ_dvd
  obtain ⟨A, B, E, G, hμ_eq, h3, h2, h1, h0⟩ := quartic_factor_coeffs hμ_monic hμ_deg hμ_dvd
  have hE : E = -A := eq_neg_of_add_eq_zero_right h3
  have h3' : A * (G - B) = 0 := by linear_combination h1 - B * h3
  -- Extract S = -(2 + A) and P = 1 + A + B from μ(X + 1) = (X + 1)² + A(X + 1) + B
  have hshift_AB : X ^ 2 - C S * X + C P = X ^ 2 + C (2 + A) * X + C (1 + A + B) := by
    rw [← hμ_shift, hμ_eq]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_one, map_ofNat]
    ring
  have hS_AB : S = -(2 + A) := by
    have := congrArg (fun p => p.coeff 1) hshift_AB
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    norm_num at this
    linear_combination -this
  have hP_AB : P = 1 + A + B := by
    have := congrArg (fun p => p.coeff 0) hshift_AB
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at this
    norm_num at this
    exact this
  rcases mul_eq_zero.mp h3' with hA0 | hGB
  · -- Case 1: A = 0 ⇒ B + G = -1, BG = 1 ⇒ (2B + 1)² = -3 ⇒ D₀ = 3, B = ⟨-1/2, s'/2⟩
    rw [hA0, zero_mul, add_zero] at h2
    have h2Bsq : (2 * B + 1) ^ 2 = - ofRatHom D₀ (3 : ℕ) := by
      have h3' : (3 : QuadField D₀) = ofRatHom D₀ (3 : ℕ) := by ext <;> simp
      rw [← h3']
      linear_combination 4 * B * h2 - 4 * h0
    obtain ⟨hD3, h2B_cases⟩ :=
      quadField_sq_eq_neg_sqfree hsf Nat.prime_three.squarefree (by omega) h2Bsq
    subst hD3
    right
    refine ⟨rfl, ?_⟩
    have h2re : (2 : QuadField 3).re = 2 := rfl
    have h2im : (2 : QuadField 3).im = 0 := rfl
    have hS_val : S = ⟨-2, 0⟩ := by
      rw [hS_AB, hA0]; ext <;> simp only [add_zero, neg_re, neg_im, h2re, h2im]
      norm_num
    have hP_cases : ∃ s' : ℚ, (s' = 1 ∨ s' = -1) ∧ P = ⟨1 / 2, s' / 2⟩ := by
      rcases h2B_cases with hpos | hneg
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hP_AB, hA0, add_zero]
        have hre := congrArg re hpos; have him := congrArg im hpos
        simp only [add_re, add_im, mul_re, mul_im, h2re, h2im,
          one_re, one_im, sqrtNeg_re, sqrtNeg_im] at hre him
        ext <;> simp only [add_re, add_im, one_re, one_im] <;> linarith
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hP_AB, hA0, add_zero]
        have hre := congrArg re hneg; have him := congrArg im hneg
        simp only [add_re, add_im, mul_re, mul_im, h2re, h2im,
          one_re, one_im, neg_re, neg_im, sqrtNeg_re, sqrtNeg_im] at hre him
        ext <;> simp only [add_re, add_im, one_re, one_im] <;> linarith
    obtain ⟨s', hs', hP_val⟩ := hP_cases
    have hs'_sq : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
    -- Equation (I): (w² * P).im = 0 ⇔ (w.re - s' * w.im) * (s' * w.re + 3 * w.im) = 0
    have hI_fac : (w.re - s' * w.im) * (s' * w.re + 3 * w.im) = 0 := by
      rw [hP_val] at hI
      simp [sq] at hI
      linear_combination 2 * hI - w.re * w.im * hs'_sq
    have hw_im_ne : w.im ≠ 0 := by
      intro hv0
      rw [hv0] at hI_fac
      have hu0 : w.re = 0 := by
        rcases mul_eq_zero.mp hI_fac with h | h
        · linarith
        · rcases mul_eq_zero.mp (by linear_combination h : s' * w.re = 0) with hs0 | hu
          · rcases hs' with rfl | rfl <;> norm_num at hs0
          · exact hu
      exact hw_ne (by ext <;> assumption)
    rcases mul_eq_zero.mp hI_fac with hbrA | hbrB
    · -- Branch 12.3a: w.re = s' * w.im, w₀ = ⟨s', 1⟩
      left
      set w₀ : QuadField 3 := ⟨s', 1⟩
      have hw_scale : w = ofRatHom 3 w.im * w₀ := by
        ext
        · simp [w₀]; linarith
        · simp [w₀]
      have haff := hparam w₀ w.im hw_im_ne hw_scale
      have hre_im := rePoly_imPoly_quad
        ((ofRatHom 3 (-(w₀ * S).im))⁻¹ * (sqrtNeg 3 * conjEquiv 3 w₀)⁻¹)
        (-(w₀ * S)) (w₀ ^ 2 * P)
      -- Compute c₀, -(w₀ * S), w₀² * P explicitly for s' = 1 and s' = -1
      have hcalc :
          let c₀ : QuadField 3 := (ofRatHom 3 (-(w₀ * S).im))⁻¹ * (sqrtNeg 3 * conjEquiv 3 w₀)⁻¹
          let M₀ : Polynomial (QuadField 3) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
          rePoly 3 (C c₀ * M₀) + 2 = t12_3a.comp (C (-s') * X + C 0) ∧
          imPoly 3 (C c₀ * M₀) = (C (1 / 24 : ℚ) * (X ^ 2 + 4 * X - 4)).comp (C (-s') * X + C 0) * C (-s') := by
        rcases hs' with rfl | rfl
        · dsimp only [w₀]
          rw [hS_val, hP_val]
          have hM₀_eq : (X ^ 2 - C ({ re := 1, im := 1 } * { re := -2, im := 0 }) * X +
              C ({ re := 1, im := 1 } ^ 2 * { re := 1 / 2, im := 1 / 2 }) : Polynomial (QuadField 3)) =
              X ^ 2 + C ({ re := 2, im := 2 } : QuadField 3) * X + C ({ re := -4, im := 0 }) := by
            have h1 : -({ re := 1, im := 1 } * { re := -2, im := 0 } : QuadField 3) =
                { re := 2, im := 2 } := by ext <;> simp
            have h2 : ({ re := 1, im := 1 } ^ 2 * { re := 1 / 2, im := 1 / 2 } : QuadField 3) =
                { re := -4, im := 0 } := by ext <;> simp [sq] <;> norm_num
            rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
          have hc₀_eq : ((ofRatHom 3 (-({ re := 1, im := 1 } * { re := -2, im := 0 } : QuadField 3).im))⁻¹ *
              (sqrtNeg 3 * conjEquiv 3 { re := 1, im := 1 })⁻¹ : QuadField 3) = { re := 1 / 8, im := -1 / 24 } := by
            ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
              QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
              QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
              norm_num
          rw [hM₀_eq, hc₀_eq]
          have hr := rePoly_imPoly_quad ({ re := 1 / 8, im := -1 / 24 } : QuadField 3)
            { re := 2, im := 2 } { re := -4, im := 0 }
          rw [hr.1, hr.2]
          constructor
          · have ht_form : t12_3a = C (1 / 8 : ℚ) * X ^ 2 + C (-1 / 2 : ℚ) * X + C (3 / 2 : ℚ) := by
              unfold t12_3a
              have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
              have h12 : (12 : Polynomial ℚ) = C 12 := (map_ofNat C 12).symm
              rw [h4, h12]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
              norm_num; ring
            rw [ht_form, quad_comp_aff]
            have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
            rw [h2C, add_assoc, ← map_add]
            simp only [QuadField.mul_re]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
          · have hy_form : C (1 / 24 : ℚ) * (X ^ 2 + 4 * X - 4) =
                C (1 / 24 : ℚ) * X ^ 2 + C (1 / 6 : ℚ) * X + C (-1 / 6 : ℚ) := by
              have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
              rw [h4]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
              norm_num; ring
            rw [hy_form, quad_comp_aff]
            have hmulC : ∀ (a2 a1 a0 c : ℚ), (C a2 * X ^ 2 + C a1 * X + C a0) * C c =
                C (a2 * c) * X ^ 2 + C (a1 * c) * X + C (a0 * c) := by
              intro a2 a1 a0 c; simp only [map_mul]; ring
            rw [hmulC]
            simp only [QuadField.mul_im]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
        · dsimp only [w₀]
          rw [hS_val, hP_val]
          have hM₀_eq : (X ^ 2 - C ({ re := -1, im := 1 } * { re := -2, im := 0 }) * X +
              C ({ re := -1, im := 1 } ^ 2 * { re := 1 / 2, im := -1 / 2 }) : Polynomial (QuadField 3)) =
              X ^ 2 + C ({ re := -2, im := 2 } : QuadField 3) * X + C ({ re := -4, im := 0 }) := by
            have h1 : -({ re := -1, im := 1 } * { re := -2, im := 0 } : QuadField 3) =
                { re := -2, im := 2 } := by ext <;> simp
            have h2 : ({ re := -1, im := 1 } ^ 2 * { re := 1 / 2, im := -1 / 2 } : QuadField 3) =
                { re := -4, im := 0 } := by ext <;> simp [sq] <;> norm_num
            rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
          have hc₀_eq : ((ofRatHom 3 (-({ re := -1, im := 1 } * { re := -2, im := 0 } : QuadField 3).im))⁻¹ *
              (sqrtNeg 3 * conjEquiv 3 { re := -1, im := 1 })⁻¹ : QuadField 3) = { re := 1 / 8, im := 1 / 24 } := by
            ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
              QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
              QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
              norm_num
          rw [hM₀_eq, hc₀_eq]
          have hr := rePoly_imPoly_quad ({ re := 1 / 8, im := 1 / 24 } : QuadField 3)
            { re := -2, im := 2 } { re := -4, im := 0 }
          rw [hr.1, hr.2]
          constructor
          · have ht_form : t12_3a = C (1 / 8 : ℚ) * X ^ 2 + C (-1 / 2 : ℚ) * X + C (3 / 2 : ℚ) := by
              unfold t12_3a
              have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
              have h12 : (12 : Polynomial ℚ) = C 12 := (map_ofNat C 12).symm
              rw [h4, h12]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
              norm_num; ring
            rw [ht_form, quad_comp_aff]
            have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
            rw [h2C, add_assoc, ← map_add]
            simp only [QuadField.mul_re]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
          · have hy_form : C (1 / 24 : ℚ) * (X ^ 2 + 4 * X - 4) =
                C (1 / 24 : ℚ) * X ^ 2 + C (1 / 6 : ℚ) * X + C (-1 / 6 : ℚ) := by
              have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
              rw [h4]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
              norm_num; ring
            rw [hy_form, quad_comp_aff]
            simp only [neg_neg, map_one, mul_one, QuadField.mul_im]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
      refine isAffEquiv_comp_aff haff (u := -s') (v := 0)
        (by rcases hs' with rfl | rfl <;> norm_num) ?_ hcalc.1
      rw [hcalc.1, hcalc.2]
      have hq_id : C (1 / 4 : ℚ) * (t12_3a ^ 2 + (3 : Polynomial ℚ) *
          (C (1 / 24 : ℚ) * (X ^ 2 + 4 * X - 4)) ^ 2) = q12_3a := by
        unfold t12_3a q12_3a
        have hC1 : C (1 / 4 : ℚ) * C (1 / 8 : ℚ) ^ 2 = 3 * C (1 / 768 : ℚ) := by
          rw [← map_ofNat C 3, ← map_pow, ← map_mul, ← map_mul]; congr 1; norm_num
        have hC2 : C (1 / 4 : ℚ) * (3 : Polynomial ℚ) * C (1 / 24 : ℚ) ^ 2 = C (1 / 768 : ℚ) := by
          rw [← map_ofNat C 3, ← map_pow, ← map_mul, ← map_mul]; congr 1; norm_num
        have hC3 : C (1 / 192 : ℚ) = 4 * C (1 / 768 : ℚ) := by
          rw [← map_ofNat C 4, ← map_mul]; congr 1; norm_num
        linear_combination (X ^ 2 - 4 * X + 12) ^ 2 * hC1 +
          (X ^ 2 + 4 * X - 4) ^ 2 * hC2 -
          (X ^ 4 - 4 * X ^ 3 + 32 * X ^ 2 - 80 * X + 112) * hC3
      rw [← hq_id]
      have hsq : (C (-s')) ^ 2 = (1 : Polynomial ℚ) := by
        rw [← map_pow]; rcases hs' with rfl | rfl <;> norm_num
      rw [mul_pow, hsq, mul_one]
      simp only [mul_comp, add_comp, pow_comp, C_comp, ofNat_comp]
    · -- Branch 12.3b (BARRETO-NAEHRIG!): s' * w.re = -3 * w.im ⇒ w.re = -3 * s' * w.im, w₀ = ⟨-3 * s', 1⟩
      right
      set w₀ : QuadField 3 := ⟨-3 * s', 1⟩
      have hw_scale : w = ofRatHom 3 w.im * w₀ := by
        ext
        · simp [w₀]
          have : w.re = -3 * s' * w.im := by
            linear_combination s' * hbrB - w.re * (hs'_sq)
          linarith
        · simp [w₀]
      have haff := hparam w₀ w.im hw_im_ne hw_scale
      have hcalc :
          let c₀ : QuadField 3 := (ofRatHom 3 (-(w₀ * S).im))⁻¹ * (sqrtNeg 3 * conjEquiv 3 w₀)⁻¹
          let M₀ : Polynomial (QuadField 3) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
          rePoly 3 (C c₀ * M₀) + 2 = tBN.comp (C (s' / 12) * X + C (-1 / 2)) ∧
          imPoly 3 (C c₀ * M₀) = yBN.comp (C (s' / 12) * X + C (-1 / 2)) * C s' := by
        rcases hs' with rfl | rfl
        · dsimp only [w₀]
          rw [hS_val, hP_val]
          have hM₀_eq : (X ^ 2 - C ({ re := -3 * 1, im := 1 } * { re := -2, im := 0 }) * X +
              C ({ re := -3 * 1, im := 1 } ^ 2 * { re := 1 / 2, im := 1 / 2 }) : Polynomial (QuadField 3)) =
              X ^ 2 + C ({ re := -6, im := 2 } : QuadField 3) * X + C ({ re := 12, im := 0 }) := by
            have h1 : -({ re := -3 * 1, im := 1 } * { re := -2, im := 0 } : QuadField 3) =
                { re := -6, im := 2 } := by ext; (simp; norm_num); simp
            have h2 : ({ re := -3 * 1, im := 1 } ^ 2 * { re := 1 / 2, im := 1 / 2 } : QuadField 3) =
                { re := 12, im := 0 } := by ext <;> simp [sq] <;> norm_num
            rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
          have hc₀_eq : ((ofRatHom 3 (-({ re := -3 * 1, im := 1 } * { re := -2, im := 0 } : QuadField 3).im))⁻¹ *
              (sqrtNeg 3 * conjEquiv 3 { re := -3 * 1, im := 1 })⁻¹ : QuadField 3) =
              { re := 1 / 24, im := 1 / 24 } := by
            ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
              QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
              QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
              norm_num
          rw [hM₀_eq, hc₀_eq]
          have hr := rePoly_imPoly_quad ({ re := 1 / 24, im := 1 / 24 } : QuadField 3)
            { re := -6, im := 2 } { re := 12, im := 0 }
          rw [hr.1, hr.2]
          constructor
          · have ht_form : tBN = C (6 : ℚ) * X ^ 2 + C 0 * X + C 1 := by
              unfold tBN; simp [map_ofNat]
            rw [ht_form, quad_comp_aff]
            have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
            rw [h2C, add_assoc, ← map_add]
            simp only [QuadField.mul_re]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
          · have hy_form : yBN = C (6 : ℚ) * X ^ 2 + C 4 * X + C 1 := by
              unfold yBN; simp [map_ofNat]
            rw [hy_form, quad_comp_aff]
            simp only [map_one, mul_one, QuadField.mul_im]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
        · dsimp only [w₀]
          rw [hS_val, hP_val]
          have hM₀_eq : (X ^ 2 - C ({ re := -3 * -1, im := 1 } * { re := -2, im := 0 }) * X +
              C ({ re := -3 * -1, im := 1 } ^ 2 * { re := 1 / 2, im := -1 / 2 }) : Polynomial (QuadField 3)) =
              X ^ 2 + C ({ re := 6, im := 2 } : QuadField 3) * X + C ({ re := 12, im := 0 }) := by
            have h1 : -({ re := -3 * -1, im := 1 } * { re := -2, im := 0 } : QuadField 3) =
                { re := 6, im := 2 } := by ext; (simp; norm_num); simp
            have h2 : ({ re := -3 * -1, im := 1 } ^ 2 * { re := 1 / 2, im := -1 / 2 } : QuadField 3) =
                { re := 12, im := 0 } := by ext <;> simp [sq] <;> norm_num
            rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
          have hc₀_eq : ((ofRatHom 3 (-({ re := -3 * -1, im := 1 } * { re := -2, im := 0 } : QuadField 3).im))⁻¹ *
              (sqrtNeg 3 * conjEquiv 3 { re := -3 * -1, im := 1 })⁻¹ : QuadField 3) =
              { re := 1 / 24, im := -1 / 24 } := by
            ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
              QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
              QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
              norm_num
          rw [hM₀_eq, hc₀_eq]
          have hr := rePoly_imPoly_quad ({ re := 1 / 24, im := -1 / 24 } : QuadField 3)
            { re := 6, im := 2 } { re := 12, im := 0 }
          rw [hr.1, hr.2]
          constructor
          · have ht_form : tBN = C (6 : ℚ) * X ^ 2 + C 0 * X + C 1 := by
              unfold tBN; simp [map_ofNat]
            rw [ht_form, quad_comp_aff]
            have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
            rw [h2C, add_assoc, ← map_add]
            simp only [QuadField.mul_re]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
          · have hy_form : yBN = C (6 : ℚ) * X ^ 2 + C 4 * X + C 1 := by
              unfold yBN; simp [map_ofNat]
            rw [hy_form, quad_comp_aff]
            have hmulC : ∀ (a2 a1 a0 c : ℚ), (C a2 * X ^ 2 + C a1 * X + C a0) * C c =
                C (a2 * c) * X ^ 2 + C (a1 * c) * X + C (a0 * c) := by
              intro a2 a1 a0 c; simp only [map_mul]; ring
            rw [hmulC]
            simp only [QuadField.mul_im]
            exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
      refine isAffEquiv_comp_aff haff (u := s' / 12) (v := -1 / 2)
        (by rcases hs' with rfl | rfl <;> norm_num) ?_ hcalc.1
      rw [hcalc.1, hcalc.2]
      have hq_id : C (1 / 4 : ℚ) * (tBN ^ 2 + (3 : Polynomial ℚ) * yBN ^ 2) = qBN := by
        have hcm : (4 : Polynomial ℚ) * qBN = tBN ^ 2 + (3 : Polynomial ℚ) * yBN ^ 2 := bnFamily.hCM
        have h4C : C (1 / 4 : ℚ) * (4 : Polynomial ℚ) = 1 := by
          rw [← map_ofNat C 4, ← map_mul]; norm_num
        rw [← hcm, ← mul_assoc, h4C, one_mul]
      rw [← hq_id]
      have hsq : (C s') ^ 2 = (1 : Polynomial ℚ) := by
        rw [← map_pow]; rcases hs' with rfl | rfl <;> norm_num
      rw [mul_pow, hsq, mul_one]
      simp only [mul_comp, add_comp, pow_comp, C_comp, ofNat_comp]
  · -- Case 2: G = B ⇒ B² = 1 ⇒ B = ±1
    have hG : G = B := sub_eq_zero.mp hGB
    rw [hG] at h0 h2
    have hB2 : (B - 1) * (B + 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hB2 with hB1 | hBm1
    · -- B = 1 ⇒ A² = 3, impossible in QuadField D₀
      have hB : B = 1 := sub_eq_zero.mp hB1
      have hAsq : A ^ 2 = ofRatHom D₀ 3 := by
        have h3' : (3 : QuadField D₀) = ofRatHom D₀ 3 := by ext <;> simp
        rw [← h3']
        linear_combination -h2 + A * hE + 2 * hB
      exact absurd hAsq (quadField_sq_ne_prime 3 Nat.prime_three A)
    · -- B = -1 ⇒ A² = -1 ⇒ D₀ = 1, A = s' * i
      have hB : B = -1 := eq_neg_of_add_eq_zero_left hBm1
      have hAsq : A ^ 2 = - ofRatHom D₀ (1 : ℕ) := by
        have h1' : (1 : QuadField D₀) = ofRatHom D₀ (1 : ℕ) := by ext <;> simp
        rw [← h1']
        linear_combination -h2 + A * hE + 2 * hB
      obtain ⟨hD1, hA_cases⟩ :=
        quadField_sq_eq_neg_sqfree hsf squarefree_one Nat.one_pos hAsq
      subst hD1
      left
      refine ⟨rfl, ?_⟩
      have hs'_exists : ∃ s' : ℚ, (s' = 1 ∨ s' = -1) ∧ A = ⟨0, s'⟩ := by
        rcases hA_cases with rfl | rfl
        · exact ⟨1, Or.inl rfl, by ext <;> simp⟩
        · exact ⟨-1, Or.inr rfl, by ext <;> simp⟩
      obtain ⟨s', hs', hA_val⟩ := hs'_exists
      have h2re : (2 : QuadField 1).re = 2 := rfl
      have h2im : (2 : QuadField 1).im = 0 := rfl
      have hS_val : S = ⟨-2, -s'⟩ := by
        rw [hS_AB, hA_val]; ext <;> simp only [neg_re, neg_im, add_re, add_im, h2re, h2im] <;> ring
      have hP_val : P = ⟨0, s'⟩ := by rw [hP_AB, hA_val, hB]; ext <;> simp
      have hI_fac : (w.re - s' * w.im) * (w.re + s' * w.im) = 0 := by
        rw [hP_val] at hI
        rcases hs' with rfl | rfl
        · simp [sq] at hI; linear_combination hI
        · simp [sq] at hI; linear_combination -hI
      have hw_im_ne : w.im ≠ 0 := by
        intro hv0
        rw [hv0] at hI_fac
        have hu0 : w.re = 0 := by
          have : w.re ^ 2 = 0 := by linear_combination hI_fac
          exact sq_eq_zero_iff.mp this
        exact hw_ne (by ext <;> assumption)
      rcases mul_eq_zero.mp hI_fac with hbrA | hbrB
      · -- Branch 12.1a: w.re = s' * w.im, w₀ = ⟨s', 1⟩
        left
        set w₀ : QuadField 1 := ⟨s', 1⟩
        have hw_scale : w = ofRatHom 1 w.im * w₀ := by
          ext
          · simp [w₀]; linarith
          · simp [w₀]
        have haff := hparam w₀ w.im hw_im_ne hw_scale
        have hcalc :
            let c₀ : QuadField 1 := (ofRatHom 1 (-(w₀ * S).im))⁻¹ * (sqrtNeg 1 * conjEquiv 1 w₀)⁻¹
            let M₀ : Polynomial (QuadField 1) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
            rePoly 1 (C c₀ * M₀) + 2 = t12_1a.comp (C (-s') * X + C 0) ∧
            imPoly 1 (C c₀ * M₀) = (C (1 / 6 : ℚ) * (X ^ 2 + 2 * X - 2)).comp (C (-s') * X + C 0) * C (-s') := by
          rcases hs' with rfl | rfl
          · dsimp only [w₀]; rw [hS_val, hP_val]
            have hM₀_eq : (X ^ 2 - C ({ re := 1, im := 1 } * { re := -2, im := -1 }) * X +
                C ({ re := 1, im := 1 } ^ 2 * { re := 0, im := 1 }) : Polynomial (QuadField 1)) =
                X ^ 2 + C ({ re := 1, im := 3 } : QuadField 1) * X + C ({ re := -2, im := 0 }) := by
              have h1 : -({ re := 1, im := 1 } * { re := -2, im := -1 } : QuadField 1) =
                  { re := 1, im := 3 } := by ext <;> (simp; norm_num)
              have h2 : ({ re := 1, im := 1 } ^ 2 * { re := 0, im := 1 } : QuadField 1) =
                  { re := -2, im := 0 } := by ext; (simp [sq]; norm_num); simp [sq]
              rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
            have hc₀_eq : ((ofRatHom 1 (-({ re := 1, im := 1 } * { re := -2, im := -1 } : QuadField 1).im))⁻¹ *
                (sqrtNeg 1 * conjEquiv 1 { re := 1, im := 1 })⁻¹ : QuadField 1) =
                { re := 1 / 6, im := -1 / 6 } := by
              ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
                QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
                QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
                norm_num
            rw [hM₀_eq, hc₀_eq]
            have hr := rePoly_imPoly_quad ({ re := 1 / 6, im := -1 / 6 } : QuadField 1)
              { re := 1, im := 3 } { re := -2, im := 0 }
            rw [hr.1, hr.2]
            constructor
            · have ht_form : t12_1a = C (1 / 6 : ℚ) * X ^ 2 + C (-2 / 3 : ℚ) * X + C (5 / 3 : ℚ) := by
                unfold t12_1a
                have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
                have h10 : (10 : Polynomial ℚ) = C 10 := (map_ofNat C 10).symm
                rw [h4, h10]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
                norm_num; ring
              rw [ht_form, quad_comp_aff]
              have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
              rw [h2C, add_assoc, ← map_add]
              simp only [QuadField.mul_re]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
            · have hy_form : C (1 / 6 : ℚ) * (X ^ 2 + 2 * X - 2) =
                  C (1 / 6 : ℚ) * X ^ 2 + C (1 / 3 : ℚ) * X + C (-1 / 3 : ℚ) := by
                have h2 : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
                rw [h2]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
                norm_num; ring
              rw [hy_form, quad_comp_aff]
              have hmulC : ∀ (a2 a1 a0 c : ℚ), (C a2 * X ^ 2 + C a1 * X + C a0) * C c =
                  C (a2 * c) * X ^ 2 + C (a1 * c) * X + C (a0 * c) := by
                intro a2 a1 a0 c; simp only [map_mul]; ring
              rw [hmulC]
              simp only [QuadField.mul_im]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
          · dsimp only [w₀]; rw [hS_val, hP_val]
            have hM₀_eq : (X ^ 2 - C ({ re := -1, im := 1 } * { re := -2, im := -(-1) }) * X +
                C ({ re := -1, im := 1 } ^ 2 * { re := 0, im := -1 }) : Polynomial (QuadField 1)) =
                X ^ 2 + C ({ re := -1, im := 3 } : QuadField 1) * X + C ({ re := -2, im := 0 }) := by
              have h1 : -({ re := -1, im := 1 } * { re := -2, im := -(-1) } : QuadField 1) =
                  { re := -1, im := 3 } := by ext <;> (simp; norm_num)
              have h2 : ({ re := -1, im := 1 } ^ 2 * { re := 0, im := -1 } : QuadField 1) =
                  { re := -2, im := 0 } := by ext; (simp [sq]; norm_num); simp [sq]
              rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
            have hc₀_eq : ((ofRatHom 1 (-({ re := -1, im := 1 } * { re := -2, im := -(-1) } : QuadField 1).im))⁻¹ *
                (sqrtNeg 1 * conjEquiv 1 { re := -1, im := 1 })⁻¹ : QuadField 1) =
                { re := 1 / 6, im := 1 / 6 } := by
              ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
                QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
                QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
                norm_num
            rw [hM₀_eq, hc₀_eq]
            have hr := rePoly_imPoly_quad ({ re := 1 / 6, im := 1 / 6 } : QuadField 1)
              { re := -1, im := 3 } { re := -2, im := 0 }
            rw [hr.1, hr.2]
            constructor
            · have ht_form : t12_1a = C (1 / 6 : ℚ) * X ^ 2 + C (-2 / 3 : ℚ) * X + C (5 / 3 : ℚ) := by
                unfold t12_1a
                have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
                have h10 : (10 : Polynomial ℚ) = C 10 := (map_ofNat C 10).symm
                rw [h4, h10]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
                norm_num; ring
              rw [ht_form, quad_comp_aff]
              have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
              rw [h2C, add_assoc, ← map_add]
              simp only [QuadField.mul_re]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
            · have hy_form : C (1 / 6 : ℚ) * (X ^ 2 + 2 * X - 2) =
                  C (1 / 6 : ℚ) * X ^ 2 + C (1 / 3 : ℚ) * X + C (-1 / 3 : ℚ) := by
                have h2 : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
                rw [h2]; simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
                norm_num; ring
              rw [hy_form, quad_comp_aff]
              simp only [neg_neg, map_one, mul_one, QuadField.mul_im]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
        refine isAffEquiv_comp_aff haff (u := -s') (v := 0)
          (by rcases hs' with rfl | rfl <;> norm_num) ?_ hcalc.1
        rw [hcalc.1, hcalc.2]
        have hq_id : C (1 / 4 : ℚ) * (t12_1a ^ 2 + (1 : Polynomial ℚ) *
            (C (1 / 6 : ℚ) * (X ^ 2 + 2 * X - 2)) ^ 2) = q12_1a := by
          unfold t12_1a q12_1a
          have hC1 : C (1 / 4 : ℚ) * C (1 / 6 : ℚ) ^ 2 = C (1 / 144 : ℚ) := by
            rw [← map_pow, ← map_mul]; congr 1; norm_num
          have hC2 : C (1 / 72 : ℚ) = 2 * C (1 / 144 : ℚ) := by
            rw [← map_ofNat C 2, ← map_mul]; congr 1; norm_num
          linear_combination ((X ^ 2 - 4 * X + 10) ^ 2 + (X ^ 2 + 2 * X - 2) ^ 2) * hC1 -
            (X ^ 4 - 2 * X ^ 3 + 18 * X ^ 2 - 44 * X + 52) * hC2
        rw [← hq_id]
        have hsq : (C (-s')) ^ 2 = (1 : Polynomial ℚ) := by
          rw [← map_pow]; rcases hs' with rfl | rfl <;> norm_num
        rw [mul_pow, hsq, mul_one]
        simp only [Nat.cast_one, one_mul, mul_comp, add_comp, pow_comp, C_comp]
      · -- Branch 12.1b: w.re = -s' * w.im, w₀ = ⟨-s', 1⟩
        right
        set w₀ : QuadField 1 := ⟨-s', 1⟩
        have hw_scale : w = ofRatHom 1 w.im * w₀ := by
          ext
          · simp [w₀]; linarith
          · simp [w₀]
        have haff := hparam w₀ w.im hw_im_ne hw_scale
        have hcalc :
            let c₀ : QuadField 1 := (ofRatHom 1 (-(w₀ * S).im))⁻¹ * (sqrtNeg 1 * conjEquiv 1 w₀)⁻¹
            let M₀ : Polynomial (QuadField 1) := X ^ 2 - C (w₀ * S) * X + C (w₀ ^ 2 * P)
            rePoly 1 (C c₀ * M₀) + 2 = t12_1b.comp (C (-s') * X + C 0) ∧
            imPoly 1 (C c₀ * M₀) = (C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)).comp (C (-s') * X + C 0) * C s' := by
          rcases hs' with rfl | rfl
          · dsimp only [w₀]; rw [hS_val, hP_val]
            have hM₀_eq : (X ^ 2 - C ({ re := -1, im := 1 } * { re := -2, im := -1 }) * X +
                C ({ re := -1, im := 1 } ^ 2 * { re := 0, im := 1 }) : Polynomial (QuadField 1)) =
                X ^ 2 + C ({ re := -3, im := 1 } : QuadField 1) * X + C ({ re := 2, im := 0 }) := by
              have h1 : -({ re := -1, im := 1 } * { re := -2, im := -1 } : QuadField 1) =
                  { re := -3, im := 1 } := by ext <;> (simp; norm_num)
              have h2 : ({ re := -1, im := 1 } ^ 2 * { re := 0, im := 1 } : QuadField 1) =
                  { re := 2, im := 0 } := by ext; (simp [sq]; norm_num); simp [sq]
              rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
            have hc₀_eq : ((ofRatHom 1 (-({ re := -1, im := 1 } * { re := -2, im := -1 } : QuadField 1).im))⁻¹ *
                (sqrtNeg 1 * conjEquiv 1 { re := -1, im := 1 })⁻¹ : QuadField 1) =
                { re := 1 / 2, im := 1 / 2 } := by
              ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
                QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
                QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
                norm_num
            rw [hM₀_eq, hc₀_eq]
            have hr := rePoly_imPoly_quad ({ re := 1 / 2, im := 1 / 2 } : QuadField 1)
              { re := -3, im := 1 } { re := 2, im := 0 }
            rw [hr.1, hr.2]
            constructor
            · have ht_form : t12_1b = C (1 / 2 : ℚ) * X ^ 2 + C 2 * X + C 3 := by
                unfold t12_1b
                have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
                have h6 : (6 : Polynomial ℚ) = C 6 := (map_ofNat C 6).symm
                rw [h4, h6]; simp only [mul_add, ← mul_assoc, ← map_mul]
                norm_num
              rw [ht_form, quad_comp_aff]
              have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
              rw [h2C, add_assoc, ← map_add]
              simp only [QuadField.mul_re]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
            · have hy_form : C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2) =
                  C (1 / 2 : ℚ) * X ^ 2 + C 1 * X + C 1 := by
                have h2 : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
                rw [h2]; simp only [mul_add, ← mul_assoc, ← map_mul]
                norm_num
              rw [hy_form, quad_comp_aff]
              simp only [map_one, mul_one, QuadField.mul_im]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
          · dsimp only [w₀]; rw [hS_val, hP_val]
            have hM₀_eq : (X ^ 2 - C ({ re := -(-1), im := 1 } * { re := -2, im := -(-1) }) * X +
                C ({ re := -(-1), im := 1 } ^ 2 * { re := 0, im := -1 }) : Polynomial (QuadField 1)) =
                X ^ 2 + C ({ re := 3, im := 1 } : QuadField 1) * X + C ({ re := 2, im := 0 }) := by
              have h1 : -({ re := -(-1), im := 1 } * { re := -2, im := -(-1) } : QuadField 1) =
                  { re := 3, im := 1 } := by ext <;> (simp; norm_num)
              have h2 : ({ re := -(-1), im := 1 } ^ 2 * { re := 0, im := -1 } : QuadField 1) =
                  { re := 2, im := 0 } := by ext; (simp [sq]; norm_num); simp [sq]
              rw [h2]; linear_combination X * ((map_neg C _).symm.trans (congrArg C h1))
            have hc₀_eq : ((ofRatHom 1 (-({ re := -(-1), im := 1 } * { re := -2, im := -(-1) } : QuadField 1).im))⁻¹ *
                (sqrtNeg 1 * conjEquiv 1 { re := -(-1), im := 1 })⁻¹ : QuadField 1) =
                { re := 1 / 2, im := -1 / 2 } := by
              ext <;> simp only [Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
                QuadField.mul_re, QuadField.mul_im, QuadField.conjEquiv_apply,
                QuadField.conj_re, QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;>
                norm_num
            rw [hM₀_eq, hc₀_eq]
            have hr := rePoly_imPoly_quad ({ re := 1 / 2, im := -1 / 2 } : QuadField 1)
              { re := 3, im := 1 } { re := 2, im := 0 }
            rw [hr.1, hr.2]
            constructor
            · have ht_form : t12_1b = C (1 / 2 : ℚ) * X ^ 2 + C 2 * X + C 3 := by
                unfold t12_1b
                have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
                have h6 : (6 : Polynomial ℚ) = C 6 := (map_ofNat C 6).symm
                rw [h4, h6]; simp only [mul_add, ← mul_assoc, ← map_mul]
                norm_num
              rw [ht_form, quad_comp_aff]
              have h2C : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
              rw [h2C, add_assoc, ← map_add]
              simp only [QuadField.mul_re]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
            · have hy_form : C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2) =
                  C (1 / 2 : ℚ) * X ^ 2 + C 1 * X + C 1 := by
                have h2 : (2 : Polynomial ℚ) = C 2 := (map_ofNat C 2).symm
                rw [h2]; simp only [mul_add, ← mul_assoc, ← map_mul]
                norm_num
              rw [hy_form, quad_comp_aff]
              have hmulC : ∀ (a2 a1 a0 c : ℚ), (C a2 * X ^ 2 + C a1 * X + C a0) * C c =
                  C (a2 * c) * X ^ 2 + C (a1 * c) * X + C (a0 * c) := by
                intro a2 a1 a0 c; simp only [map_mul]; ring
              rw [hmulC]
              simp only [QuadField.mul_im]
              exact quad_eq_of_coeffs (by norm_num) (by norm_num) (by norm_num)
        refine isAffEquiv_comp_aff haff (u := -s') (v := 0)
          (by rcases hs' with rfl | rfl <;> norm_num) ?_ hcalc.1
        rw [hcalc.1, hcalc.2]
        have hq_id : C (1 / 4 : ℚ) * (t12_1b ^ 2 + (1 : Polynomial ℚ) *
            (C (1 / 2 : ℚ) * (X ^ 2 + 2 * X + 2)) ^ 2) = q12_1b := by
          unfold t12_1b q12_1b
          have hC1 : C (1 / 4 : ℚ) * C (1 / 2 : ℚ) ^ 2 = C (1 / 16 : ℚ) := by
            rw [← map_pow, ← map_mul]; congr 1; norm_num
          have hC2 : C (1 / 8 : ℚ) = 2 * C (1 / 16 : ℚ) := by
            rw [← map_ofNat C 2, ← map_mul]; congr 1; norm_num
          linear_combination ((X ^ 2 + 4 * X + 6) ^ 2 + (X ^ 2 + 2 * X + 2) ^ 2) * hC1 -
            (X ^ 4 + 6 * X ^ 3 + 18 * X ^ 2 + 28 * X + 20) * hC2
        rw [← hq_id]
        have hsq : (C s') ^ 2 = (1 : Polynomial ℚ) := by
          rw [← map_pow]; rcases hs' with rfl | rfl <;> norm_num
        rw [mul_pow, hsq, mul_one]
        simp only [Nat.cast_one, one_mul, mul_comp, add_comp, pow_comp, C_comp]

/-! ### Theorem B1: Complete Rational Classification of `deg r ≤ 4` -/

/-- **Theorem B1 (Complete Rational Classification of Degree ≤ 4 Ideal Families):**
Every `IdealPairingFamily k D` with `f.r.natDegree ≤ 4` has `f.r.natDegree = 4`, and writing
`D = D₀ * m²` with `Squarefree D₀`, falls into one of the exact rational families up to `Aff₁(ℚ)`:
- `k = 3`: `qLow 3 D₀, tLow 3 D₀`
- `k = 4`: `qLow 2 D₀, tLow 2 D₀`
- `k = 6`: `qLow 1 D₀, tLow 1 D₀`
- `k = 12, D₀ = 1`: `q12_1a, t12_1a` or `q12_1b, t12_1b`
- `k = 12, D₀ = 3`: `q12_3a, t12_3a` or `qBN, tBN`. -/
theorem theorem_B1 {k D : ℕ} (f : IdealPairingFamily k D) (hdeg : f.r.natDegree ≤ 4) :
    f.r.natDegree = 4 ∧
    ∃ D₀ m : ℕ, Squarefree D₀ ∧ 0 < D₀ ∧ D = D₀ * m ^ 2 ∧
      ((k = 3 ∧ IsAffEquiv f (qLow 3 D₀) (tLow 3 D₀)) ∨
       (k = 4 ∧ IsAffEquiv f (qLow 2 D₀) (tLow 2 D₀)) ∨
       (k = 6 ∧ IsAffEquiv f (qLow 1 D₀) (tLow 1 D₀)) ∨
       (k = 12 ∧ D₀ = 1 ∧ (IsAffEquiv f q12_1a t12_1a ∨ IsAffEquiv f q12_1b t12_1b)) ∨
       (k = 12 ∧ D₀ = 3 ∧ (IsAffEquiv f q12_3a t12_3a ∨ IsAffEquiv f qBN tBN))) := by
  have hdeg4 : f.r.natDegree = 4 := natDegree_eq_four_of_le_four f hdeg
  obtain ⟨D₀, m, hsf, hD₀, _, hfac⟩ := exists_squarefree_mul_sq f.hD
  refine ⟨hdeg4, D₀, m, hsf, hD₀, hfac, ?_⟩
  let f₀ := f.ofFactorSq hD₀ hfac
  have : Fact (0 < D₀) := ⟨hD₀⟩
  -- Note: f₀ has identical t, r, q to f, so IsAffEquiv f₀ q₀ t₀ ↔ IsAffEquiv f q₀ t₀
  have haff_eq : ∀ q₀ t₀, IsAffEquiv f₀ q₀ t₀ → IsAffEquiv f q₀ t₀ := fun _ _ h => h
  obtain ⟨μ, S, P, w, hμ_monic, hμ_irred, hμ_deg, hμ_dvd, hμ_shift, hw_ne, hI, hII, hparam⟩ :=
    degree_four_master_param hsf f₀ hdeg4
  rcases degree_four_k_cases f₀ hμ_monic hμ_irred hμ_deg hμ_dvd with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, haff_eq _ _ (classify_low_k 3 (by omega) f₀ hμ_monic hμ_deg hμ_dvd ?_ hμ_shift hI hII hparam)⟩
    rw [cyclotomic_3]
    simp only [add_comp, pow_comp, X_comp, one_comp, Nat.cast_ofNat, map_ofNat]; ring
  · right; left
    refine ⟨rfl, haff_eq _ _ (classify_low_k 2 (by omega) f₀ hμ_monic hμ_deg hμ_dvd ?_ hμ_shift hI hII hparam)⟩
    rw [cyclotomic_4]
    simp only [add_comp, pow_comp, X_comp, one_comp, Nat.cast_ofNat, map_ofNat]; ring
  · exact absurd hμ_dvd (no_quad_factor_cyclo5 hμ_monic hμ_deg)
  · right; right; left
    refine ⟨rfl, haff_eq _ _ (classify_low_k 1 (by omega) f₀ hμ_monic hμ_deg hμ_dvd ?_ hμ_shift hI hII hparam)⟩
    rw [cyclotomic_6]
    simp only [add_comp, sub_comp, pow_comp, X_comp, one_comp, Nat.cast_one, map_one]; ring
  · exact absurd hI (no_case_k8 hsf hμ_monic hμ_deg hμ_dvd hμ_shift hw_ne)
  · exact absurd hμ_dvd (no_quad_factor_cyclo10 hμ_monic hμ_deg)
  · rcases classify_k12 hsf f₀ hμ_monic hμ_deg hμ_dvd hμ_shift hw_ne hI hparam with
      ⟨hD1, hbr⟩ | ⟨hD3, hbr⟩
    · right; right; right; left
      exact ⟨rfl, hD1, hbr.imp (haff_eq _ _) (haff_eq _ _)⟩
    · right; right; right; right
      exact ⟨rfl, hD3, hbr.imp (haff_eq _ _) (haff_eq _ _)⟩

/-- Helper: extracting the `X²` coefficient of `(C c₂ * X² + C c₁ * X + C c₀).comp (C a * X + C b)`. -/
private lemma quad_comp_aff_coeff2 (c2 c1 c0 a b : ℚ) :
    ((C c2 * X ^ 2 + C c1 * X + C c0).comp (C a * X + C b)).coeff 2 = c2 * a ^ 2 := by
  rw [quad_comp_aff]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- **Branch Disjointness for `k = 12, D₀ = 1`:**
No ideal pairing-friendly family is simultaneously `Aff₁(ℚ)`-equivalent to both
`(q12_1a, t12_1a)` and `(q12_1b, t12_1b)` (since `(1/2)/(1/6) = 3 ∉ (ℚˣ)²`). -/
theorem branches_k12_D1_disjoint {k D : ℕ} (f : IdealPairingFamily k D) :
    ¬ (IsAffEquiv f q12_1a t12_1a ∧ IsAffEquiv f q12_1b t12_1b) := by
  rintro ⟨⟨a₁, b₁, _, _, ht₁, _⟩, ⟨a₂, b₂, ha₂, _, ht₂, _⟩⟩
  have hta : t12_1a = C (1 / 6 : ℚ) * X ^ 2 + C (-2 / 3 : ℚ) * X + C (5 / 3 : ℚ) := by
    unfold t12_1a
    have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
    have h10 : (10 : Polynomial ℚ) = C 10 := (map_ofNat C 10).symm
    have hneg : C (-2 / 3 : ℚ) = -C (2 / 3 : ℚ) := by
      rw [show (-2 / 3 : ℚ) = -(2 / 3) by norm_num, map_neg]
    rw [h4, h10, hneg]
    simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
    norm_num
    ring
  have htb : t12_1b = C (1 / 2 : ℚ) * X ^ 2 + C 2 * X + C 3 := by
    unfold t12_1b
    have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
    have h6 : (6 : Polynomial ℚ) = C 6 := (map_ofNat C 6).symm
    rw [h4, h6]
    simp only [mul_add, ← mul_assoc, ← map_mul]
    norm_num
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 2) (ht₁.symm.trans ht₂)
  rw [hta, htb, quad_comp_aff_coeff2, quad_comp_aff_coeff2] at hcoeff
  have hsq : (a₁ / a₂) ^ 2 = (3 : ℕ) := by
    push_cast
    rw [div_pow, div_eq_iff (pow_ne_zero 2 ha₂)]
    linarith
  exact not_sq_of_prime 3 Nat.prime_three (a₁ / a₂) hsq

/-- **Branch Disjointness for `k = 12, D₀ = 3`:**
No ideal pairing-friendly family is simultaneously `Aff₁(ℚ)`-equivalent to both
`(q12_3a, t12_3a)` and `(qBN, tBN)` (since `6/(1/8) = 48 = 3 · 4² ∉ (ℚˣ)²`). -/
theorem branches_k12_D3_disjoint {k D : ℕ} (f : IdealPairingFamily k D) :
    ¬ (IsAffEquiv f q12_3a t12_3a ∧ IsAffEquiv f qBN tBN) := by
  rintro ⟨⟨a₁, b₁, _, _, ht₁, _⟩, ⟨a₂, b₂, ha₂, _, ht₂, _⟩⟩
  have hta : t12_3a = C (1 / 8 : ℚ) * X ^ 2 + C (-1 / 2 : ℚ) * X + C (3 / 2 : ℚ) := by
    unfold t12_3a
    have h4 : (4 : Polynomial ℚ) = C 4 := (map_ofNat C 4).symm
    have h12 : (12 : Polynomial ℚ) = C 12 := (map_ofNat C 12).symm
    have hneg : C (-1 / 2 : ℚ) = -C (1 / 2 : ℚ) := by
      rw [show (-1 / 2 : ℚ) = -(1 / 2) by norm_num, map_neg]
    rw [h4, h12, hneg]
    simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
    norm_num
    ring
  have htbn : tBN = C (6 : ℚ) * X ^ 2 + C 0 * X + C 1 := by
    unfold tBN
    simp [map_ofNat]
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 2) (ht₁.symm.trans ht₂)
  rw [hta, htbn, quad_comp_aff_coeff2, quad_comp_aff_coeff2] at hcoeff
  have hsq : (a₁ / (4 * a₂)) ^ 2 = (3 : ℕ) := by
    push_cast
    have h4a₂ : 4 * a₂ ≠ 0 := mul_ne_zero (by norm_num) ha₂
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h4a₂)]
    linarith
  exact not_sq_of_prime 3 Nat.prime_three (a₁ / (4 * a₂)) hsq

/-! ### Step 6: Exact 2-Adic and 3-Adic Local Obstructions -/

/-- Write any `z : ℚ` as `a / b` with coprime integer numerator and positive integer denominator. -/
private lemma rat_coprime_num_den (z : ℚ) :
    ∃ a b : ℤ, b ≠ 0 ∧ z = (a : ℚ) / (b : ℚ) ∧
      (¬ (2 ∣ a ∧ 2 ∣ b)) ∧ (¬ (3 ∣ a ∧ 3 ∣ b)) := by
  refine ⟨z.num, (z.den : ℤ), Nat.cast_ne_zero.mpr z.den_nz, (Rat.num_div_den z).symm, ?_, ?_⟩
  · rintro ⟨h2a, h2b⟩
    have h1 : 2 ∣ z.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h2a
    have h2 : 2 ∣ z.den := by exact_mod_cast h2b
    have hgcd : 2 ∣ Nat.gcd z.num.natAbs z.den := Nat.dvd_gcd h1 h2
    rw [z.reduced] at hgcd
    omega
  · rintro ⟨h3a, h3b⟩
    have h1 : 3 ∣ z.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h3a
    have h2 : 3 ∣ z.den := by exact_mod_cast h3b
    have hgcd : 3 ∣ Nat.gcd z.num.natAbs z.den := Nat.dvd_gcd h1 h2
    rw [z.reduced] at hgcd
    omega

/-- **2-adic obstruction for `qLow m D₀`** (`m ∈ {1, 2, 3}`, `Squarefree D₀`):
`qLow m D₀` NEVER takes an integer value on `ℚ`! -/
theorem qLow_not_int {m D₀ : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3) (hsf : Squarefree D₀)
    (z : ℚ) (n : ℤ) : (qLow m D₀).eval z ≠ (n : ℚ) := by
  intro heq
  obtain ⟨a, b, hb, hz, hcop2, _⟩ := rat_coprime_num_den z
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  unfold qLow at heq
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one] at heq
  rw [hz] at heq
  have hclear : (((m * D₀ : ℕ) : ℚ) * (a : ℚ) ^ 2 + (b : ℚ) ^ 2) ^ 2 +
      ((m ^ 2 * D₀ : ℕ) : ℚ) * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 = 4 * (n : ℚ) * (b : ℚ) ^ 4 := by
    have hb4 : (b : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hb_q
    field_simp at heq
    linear_combination heq
  have hint : ((m : ℤ) * (D₀ : ℤ) * a ^ 2 + b ^ 2) ^ 2 +
      (m : ℤ) ^ 2 * (D₀ : ℤ) * a ^ 2 * b ^ 2 = 4 * n * b ^ 4 := by
    exact_mod_cast hclear
  have hD_mod4 : D₀ % 4 ≠ 0 := by
    intro h0
    have h4 : 2 * 2 ∣ D₀ := ⟨D₀ / 4, by omega⟩
    exact (by decide : ¬ IsUnit (2 : ℕ)) (hsf 2 h4)
  set A : ℤ := a
  set B : ℤ := b
  -- Direct 2-adic valuation contradiction on ((m*D₀*A² + B²)² + m²*D₀*A²*B²) = 4*n*B⁴!
  have hD_cases : D₀ % 4 = 1 ∨ D₀ % 4 = 2 ∨ D₀ % 4 = 3 := by omega
  by_cases hB_odd : B % 2 = 1
  · -- B odd ⇒ RHS ≡ 0 (mod 4), show LHS ≢ 0 (mod 4)
    have hmod4 : (((m : ℤ) * (D₀ : ℤ) * A ^ 2 + B ^ 2) ^ 2 +
        (m : ℤ) ^ 2 * (D₀ : ℤ) * A ^ 2 * B ^ 2) % 4 = 0 := by
      rw [hint, show 4 * n * B ^ 4 = 4 * (n * B ^ 4) by ring, Int.mul_emod_right]
    obtain ⟨kb, hkb⟩ : ∃ kb : ℤ, B = 2 * kb + 1 := ⟨B / 2, by omega⟩
    obtain ⟨kd, hkd⟩ : ∃ kd : ℤ, (D₀ : ℤ) = 4 * kd + (D₀ % 4 : ℕ) := ⟨(D₀ / 4 : ℕ), by omega⟩
    by_cases hA_even : A % 2 = 0
    · obtain ⟨ka, hka⟩ : ∃ ka : ℤ, A = 2 * ka := ⟨A / 2, by omega⟩
      have hexp : ((m : ℤ) * (D₀ : ℤ) * A ^ 2 + B ^ 2) ^ 2 +
          (m : ℤ) ^ 2 * (D₀ : ℤ) * A ^ 2 * B ^ 2 =
          4 * ((m : ℤ) ^ 2 * (D₀ : ℤ) ^ 2 * 4 * ka ^ 4 +
            2 * (m : ℤ) * (D₀ : ℤ) * ka ^ 2 * (2 * kb + 1) ^ 2 +
            (kb ^ 2 + kb) * (4 * kb ^ 2 + 4 * kb + 2) +
            (m : ℤ) ^ 2 * (D₀ : ℤ) * ka ^ 2 * (2 * kb + 1) ^ 2) + 1 := by
        rw [hka, hkb]; ring
      rw [hexp] at hmod4; omega
    · obtain ⟨ka, hka⟩ : ∃ ka : ℤ, A = 2 * ka + 1 := ⟨A / 2, by omega⟩
      have hA2 : ∃ ta : ℤ, A ^ 2 = 4 * ta + 1 := ⟨ka ^ 2 + ka, by rw [hka]; ring⟩
      have hB2 : ∃ tb : ℤ, B ^ 2 = 4 * tb + 1 := ⟨kb ^ 2 + kb, by rw [hkb]; ring⟩
      obtain ⟨ta, hta⟩ := hA2; obtain ⟨tb, htb⟩ := hB2
      have hmod4_gen : ∀ (m' r : ℤ), (m' = 1 ∨ m' = 2 ∨ m' = 3) → (r = 1 ∨ r = 2 ∨ r = 3) →
          ((m' * (4 * kd + r) * (4 * ta + 1) + (4 * tb + 1)) ^ 2 +
            m' ^ 2 * (4 * kd + r) * (4 * ta + 1) * (4 * tb + 1)) % 4 ≠ 0 := by
        intro m' r hm' hr
        have hexp : (m' * (4 * kd + r) * (4 * ta + 1) + (4 * tb + 1)) ^ 2 +
            m' ^ 2 * (4 * kd + r) * (4 * ta + 1) * (4 * tb + 1) =
            ((m' * r + 1) ^ 2 + m' ^ 2 * r) +
            4 * (4 * m' ^ 2 * kd ^ 2 * (4 * ta + 1) ^ 2 +
              2 * m' ^ 2 * kd * r * (4 * ta + 1) ^ 2 +
              m' ^ 2 * r ^ 2 * (4 * ta ^ 2 + 2 * ta) +
              2 * m' * kd * (4 * ta + 1) * (4 * tb + 1) +
              2 * m' * r * (4 * ta * tb + ta + tb) +
              4 * tb ^ 2 + 2 * tb +
              m' ^ 2 * kd * (4 * ta + 1) * (4 * tb + 1) +
              m' ^ 2 * r * (4 * ta * tb + ta + tb)) := by ring
        rw [hexp, Int.add_mul_emod_self_left]
        rcases hm' with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> norm_num
      have hm_int : (m : ℤ) = 1 ∨ (m : ℤ) = 2 ∨ (m : ℤ) = 3 := by
        rcases hm with rfl | rfl | rfl <;> simp
      have hr_int : ((D₀ % 4 : ℕ) : ℤ) = 1 ∨ ((D₀ % 4 : ℕ) : ℤ) = 2 ∨ ((D₀ % 4 : ℕ) : ℤ) = 3 := by
        rcases hD_cases with h | h | h <;> simp [h]
      rw [hta, htb, hkd] at hmod4
      exact hmod4_gen (m : ℤ) ((D₀ % 4 : ℕ) : ℤ) hm_int hr_int hmod4
  · -- B even ⇒ A odd and 64 ∣ 4 * n * B⁴
    obtain ⟨kb, hkb⟩ : ∃ kb : ℤ, B = 2 * kb := ⟨B / 2, by omega⟩
    have hA_odd : A % 2 = 1 := by
      have : ¬ (2 ∣ A) := fun h2A => hcop2 ⟨h2A, ⟨kb, hkb⟩⟩
      omega
    obtain ⟨ka, hka⟩ : ∃ ka : ℤ, A = 2 * ka + 1 := ⟨A / 2, by omega⟩
    have hA2 : ∃ ta : ℤ, A ^ 2 = 8 * ta + 1 := by
      rcases Int.emod_two_eq_zero_or_one ka with h0 | h1
      · obtain ⟨j, rfl⟩ : ∃ j, ka = 2 * j := ⟨ka / 2, by omega⟩
        exact ⟨2 * j ^ 2 + j, by rw [hka]; ring⟩
      · obtain ⟨j, rfl⟩ : ∃ j, ka = 2 * j + 1 := ⟨ka / 2, by omega⟩
        exact ⟨2 * j ^ 2 + 3 * j + 1, by rw [hka]; ring⟩
    obtain ⟨ta, hta⟩ := hA2
    have hmod64 : (((m : ℤ) * (D₀ : ℤ) * A ^ 2 + B ^ 2) ^ 2 +
        (m : ℤ) ^ 2 * (D₀ : ℤ) * A ^ 2 * B ^ 2) % 64 = 0 := by
      rw [hint, hkb, show 4 * n * (2 * kb) ^ 4 = 64 * (n * kb ^ 4) by ring, Int.mul_emod_right]
    obtain ⟨kd, hkd⟩ : ∃ kd : ℤ, (D₀ : ℤ) = 4 * kd + (D₀ % 4 : ℕ) := ⟨(D₀ / 4 : ℕ), by omega⟩
    rcases hm with rfl | rfl | rfl
    · rcases hD_cases with hd | hd | hd
      · -- m = 1, D₀ ≡ 1 mod 4: LHS is odd!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_one] at hmod64
        have hodd : ((1 : ℤ) * (4 * kd + 1) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (1 : ℤ) ^ 2 * (4 * kd + 1) * (8 * ta + 1) * (2 * kb) ^ 2 =
            2 * (8 * kd ^ 2 * (8 * ta + 1) ^ 2 + 4 * kd * (8 * ta + 1) ^ 2 +
              32 * ta ^ 2 + 8 * ta + 8 * kb ^ 4 + 6 * (4 * kd + 1) * (8 * ta + 1) * kb ^ 2) + 1 := by
          ring
        rw [hodd] at hmod64; omega
      · -- m = 1, D₀ ≡ 2 mod 4: LHS ≡ 4 mod 8!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_one, Nat.cast_ofNat] at hmod64
        have h4 : ((1 : ℤ) * (4 * kd + 2) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (1 : ℤ) ^ 2 * (4 * kd + 2) * (8 * ta + 1) * (2 * kb) ^ 2 =
            8 * (2 * kd ^ 2 * (8 * ta + 1) ^ 2 + 2 * kd * (8 * ta + 1) ^ 2 +
              32 * ta ^ 2 + 8 * ta + 2 * kb ^ 4 + 3 * (2 * kd + 1) * (8 * ta + 1) * kb ^ 2) + 4 := by
          ring
        rw [h4] at hmod64; omega
      · -- m = 1, D₀ ≡ 3 mod 4: LHS is odd!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_one, Nat.cast_ofNat] at hmod64
        have hodd : ((1 : ℤ) * (4 * kd + 3) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (1 : ℤ) ^ 2 * (4 * kd + 3) * (8 * ta + 1) * (2 * kb) ^ 2 =
            2 * (8 * kd ^ 2 * (8 * ta + 1) ^ 2 + 12 * kd * (8 * ta + 1) ^ 2 +
              4 * (8 * ta + 1) ^ 2 + 32 * ta ^ 2 + 8 * ta + 8 * kb ^ 4 +
              6 * (4 * kd + 3) * (8 * ta + 1) * kb ^ 2) + 1 := by
          ring
        rw [hodd] at hmod64; omega
    · rcases hD_cases with hd | hd | hd
      · -- m = 2, D₀ ≡ 1 mod 4: LHS ≡ 4 mod 8!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_one, Nat.cast_ofNat] at hmod64
        have h4 : ((2 : ℤ) * (4 * kd + 1) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (2 : ℤ) ^ 2 * (4 * kd + 1) * (8 * ta + 1) * (2 * kb) ^ 2 =
            8 * (8 * kd ^ 2 * (8 * ta + 1) ^ 2 + 4 * kd * (8 * ta + 1) ^ 2 +
              32 * ta ^ 2 + 8 * ta + 2 * kb ^ 4 + 4 * (4 * kd + 1) * (8 * ta + 1) * kb ^ 2) + 4 := by
          ring
        rw [h4] at hmod64; omega
      · -- m = 2, D₀ ≡ 2 mod 4: split on kb even vs odd!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_ofNat] at hmod64
        rcases Int.emod_two_eq_zero_or_one kb with h0 | h1
        · obtain ⟨j, rfl⟩ : ∃ j, kb = 2 * j := ⟨kb / 2, by omega⟩
          have h16 : ((2 : ℤ) * (4 * kd + 2) * (8 * ta + 1) + (2 * (2 * j)) ^ 2) ^ 2 +
              (2 : ℤ) ^ 2 * (4 * kd + 2) * (8 * ta + 1) * (2 * (2 * j)) ^ 2 =
              32 * (2 * kd ^ 2 * (8 * ta + 1) ^ 2 + 2 * kd * (8 * ta + 1) ^ 2 +
                32 * ta ^ 2 + 8 * ta + 8 * j ^ 4 + 8 * (2 * kd + 1) * (8 * ta + 1) * j ^ 2) + 16 := by
            ring
          rw [h16] at hmod64; omega
        · obtain ⟨j, rfl⟩ : ∃ j, kb = 2 * j + 1 := ⟨kb / 2, by omega⟩
          have h32 : ((2 : ℤ) * (4 * kd + 2) * (8 * ta + 1) + (2 * (2 * j + 1)) ^ 2) ^ 2 +
              (2 : ℤ) ^ 2 * (4 * kd + 2) * (8 * ta + 1) * (2 * (2 * j + 1)) ^ 2 =
              64 * ((kd * (8 * ta + 1) + 4 * ta + 2 * j ^ 2 + 2 * j + 1) ^ 2 +
                kd * (8 * ta + 1) * (2 * j + 1) ^ 2 +
                4 * ta * (2 * j + 1) ^ 2 + 2 * (j ^ 2 + j)) + 32 := by
            ring
          rw [h32] at hmod64; omega
      · -- m = 2, D₀ ≡ 3 mod 4: LHS ≡ 4 mod 8!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_ofNat] at hmod64
        have h4 : ((2 : ℤ) * (4 * kd + 3) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (2 : ℤ) ^ 2 * (4 * kd + 3) * (8 * ta + 1) * (2 * kb) ^ 2 =
            8 * (8 * kd ^ 2 * (8 * ta + 1) ^ 2 + 12 * kd * (8 * ta + 1) ^ 2 +
              4 * (8 * ta + 1) ^ 2 + 32 * ta ^ 2 + 8 * ta + 2 * kb ^ 4 +
              4 * (4 * kd + 3) * (8 * ta + 1) * kb ^ 2) + 4 := by
          ring
        rw [h4] at hmod64; omega
    · rcases hD_cases with hd | hd | hd
      · -- m = 3, D₀ ≡ 1 mod 4: LHS is odd!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_one, Nat.cast_ofNat] at hmod64
        have hodd : ((3 : ℤ) * (4 * kd + 1) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (3 : ℤ) ^ 2 * (4 * kd + 1) * (8 * ta + 1) * (2 * kb) ^ 2 =
            2 * (72 * kd ^ 2 * (8 * ta + 1) ^ 2 + 36 * kd * (8 * ta + 1) ^ 2 +
              4 * (8 * ta + 1) ^ 2 + 32 * ta ^ 2 + 8 * ta + 8 * kb ^ 4 +
              30 * (4 * kd + 1) * (8 * ta + 1) * kb ^ 2) + 1 := by
          ring
        rw [hodd] at hmod64; omega
      · -- m = 3, D₀ ≡ 2 mod 4: LHS ≡ 4 mod 8!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_ofNat] at hmod64
        have h4 : ((3 : ℤ) * (4 * kd + 2) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (3 : ℤ) ^ 2 * (4 * kd + 2) * (8 * ta + 1) * (2 * kb) ^ 2 =
            8 * (18 * kd ^ 2 * (8 * ta + 1) ^ 2 + 18 * kd * (8 * ta + 1) ^ 2 +
              4 * (8 * ta + 1) ^ 2 + 32 * ta ^ 2 + 8 * ta + 2 * kb ^ 4 +
              15 * (2 * kd + 1) * (8 * ta + 1) * kb ^ 2) + 4 := by
          ring
        rw [h4] at hmod64; omega
      · -- m = 3, D₀ ≡ 3 mod 4: LHS is odd!
        rw [hd] at hkd; rw [hta, hkb, hkd] at hmod64
        simp only [Nat.cast_ofNat] at hmod64
        have hodd : ((3 : ℤ) * (4 * kd + 3) * (8 * ta + 1) + (2 * kb) ^ 2) ^ 2 +
            (3 : ℤ) ^ 2 * (4 * kd + 3) * (8 * ta + 1) * (2 * kb) ^ 2 =
            2 * (72 * kd ^ 2 * (8 * ta + 1) ^ 2 + 108 * kd * (8 * ta + 1) ^ 2 +
              40 * (8 * ta + 1) ^ 2 + 32 * ta ^ 2 + 8 * ta + 8 * kb ^ 4 +
              30 * (4 * kd + 3) * (8 * ta + 1) * kb ^ 2) + 1 := by
          ring
        rw [hodd] at hmod64; omega

/-- **2-adic obstruction for `q12_1a`:** `q12_1a` NEVER takes an integer value on `ℚ`! -/
theorem q12_1a_not_int (z : ℚ) (n : ℤ) : q12_1a.eval z ≠ (n : ℚ) := by
  intro heq
  obtain ⟨a, b, hb, hz, hcop2, _⟩ := rat_coprime_num_den z
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  unfold q12_1a at heq
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat] at heq
  rw [hz] at heq
  have hclear : (a : ℚ) ^ 4 - 2 * (a : ℚ) ^ 3 * (b : ℚ) + 18 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 -
      44 * (a : ℚ) * (b : ℚ) ^ 3 + 52 * (b : ℚ) ^ 4 = 72 * (n : ℚ) * (b : ℚ) ^ 4 := by
    have hb4 : (b : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hb_q
    field_simp at heq
    linear_combination heq
  have hint : a ^ 4 - 2 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 - 44 * a * b ^ 3 + 52 * b ^ 4 =
      72 * n * b ^ 4 := by exact_mod_cast hclear
  have hmod8 : (a ^ 4 - 2 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 - 44 * a * b ^ 3 + 52 * b ^ 4) % 8 = 0 := by
    rw [hint, show 72 * n * b ^ 4 = 8 * (9 * n * b ^ 4) by ring, Int.mul_emod_right]
  set ar : ℤ := a % 8
  set br : ℤ := b % 8
  have ha_eq : a = 8 * (a / 8) + ar := by omega
  have hb_eq : b = 8 * (b / 8) + br := by omega
  have hred : (ar ^ 4 - 2 * ar ^ 3 * br + 18 * ar ^ 2 * br ^ 2 - 44 * ar * br ^ 3 + 52 * br ^ 4) % 8 = 0 := by
    have hdiff : (a ^ 4 - 2 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 - 44 * a * b ^ 3 + 52 * b ^ 4) -
        (ar ^ 4 - 2 * ar ^ 3 * br + 18 * ar ^ 2 * br ^ 2 - 44 * ar * br ^ 3 + 52 * br ^ 4) =
        8 * ((a / 8) * ((a ^ 3 + a ^ 2 * ar + a * ar ^ 2 + ar ^ 3) -
          2 * (a ^ 2 + a * ar + ar ^ 2) * b + 18 * (a + ar) * b ^ 2 - 44 * b ^ 3) +
          (b / 8) * (-2 * ar ^ 3 + 18 * ar ^ 2 * (b + br) -
            44 * ar * (b ^ 2 + b * br + br ^ 2) +
            52 * (b ^ 3 + b ^ 2 * br + b * br ^ 2 + br ^ 3))) := by
      linear_combination (a ^ 3 + a ^ 2 * ar + a * ar ^ 2 + ar ^ 3) * ha_eq -
        2 * (a ^ 2 + a * ar + ar ^ 2) * b * ha_eq - 2 * ar ^ 3 * hb_eq +
        18 * (a + ar) * b ^ 2 * ha_eq + 18 * ar ^ 2 * (b + br) * hb_eq -
        44 * b ^ 3 * ha_eq - 44 * ar * (b ^ 2 + b * br + br ^ 2) * hb_eq +
        52 * (b ^ 3 + b ^ 2 * br + b * br ^ 2 + br ^ 3) * hb_eq
    omega
  have har0 : 0 ≤ ar := Int.emod_nonneg a (by norm_num)
  have har8 : ar < 8 := Int.emod_lt_of_pos a (by norm_num)
  have hbr0 : 0 ≤ br := Int.emod_nonneg b (by norm_num)
  have hbr8 : br < 8 := Int.emod_lt_of_pos b (by norm_num)
  have hcop_r : ¬ (ar % 2 = 0 ∧ br % 2 = 0) := by
    rintro ⟨h1, h2⟩; apply hcop2; omega
  interval_cases ar <;> interval_cases br <;> omega

/-- **2-adic obstruction for `q12_1b`:** `q12_1b` NEVER takes an integer value on `ℚ`! -/
theorem q12_1b_not_int (z : ℚ) (n : ℤ) : q12_1b.eval z ≠ (n : ℚ) := by
  intro heq
  obtain ⟨a, b, hb, hz, hcop2, _⟩ := rat_coprime_num_den z
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  unfold q12_1b at heq
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_ofNat] at heq
  rw [hz] at heq
  have hclear : (a : ℚ) ^ 4 + 6 * (a : ℚ) ^ 3 * (b : ℚ) + 18 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 +
      28 * (a : ℚ) * (b : ℚ) ^ 3 + 20 * (b : ℚ) ^ 4 = 8 * (n : ℚ) * (b : ℚ) ^ 4 := by
    have hb4 : (b : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hb_q
    field_simp at heq
    linear_combination heq
  have hint : a ^ 4 + 6 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 + 28 * a * b ^ 3 + 20 * b ^ 4 =
      8 * n * b ^ 4 := by exact_mod_cast hclear
  have hmod8 : (a ^ 4 + 6 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 + 28 * a * b ^ 3 + 20 * b ^ 4) % 8 = 0 := by
    rw [hint, show 8 * n * b ^ 4 = 8 * (n * b ^ 4) by ring, Int.mul_emod_right]
  set ar : ℤ := a % 8
  set br : ℤ := b % 8
  have ha_eq : a = 8 * (a / 8) + ar := by omega
  have hb_eq : b = 8 * (b / 8) + br := by omega
  have hred : (ar ^ 4 + 6 * ar ^ 3 * br + 18 * ar ^ 2 * br ^ 2 + 28 * ar * br ^ 3 + 20 * br ^ 4) % 8 = 0 := by
    have hdiff : (a ^ 4 + 6 * a ^ 3 * b + 18 * a ^ 2 * b ^ 2 + 28 * a * b ^ 3 + 20 * b ^ 4) -
        (ar ^ 4 + 6 * ar ^ 3 * br + 18 * ar ^ 2 * br ^ 2 + 28 * ar * br ^ 3 + 20 * br ^ 4) =
        8 * ((a / 8) * ((a ^ 3 + a ^ 2 * ar + a * ar ^ 2 + ar ^ 3) +
          6 * (a ^ 2 + a * ar + ar ^ 2) * b + 18 * (a + ar) * b ^ 2 + 28 * b ^ 3) +
          (b / 8) * (6 * ar ^ 3 + 18 * ar ^ 2 * (b + br) +
            28 * ar * (b ^ 2 + b * br + br ^ 2) +
            20 * (b ^ 3 + b ^ 2 * br + b * br ^ 2 + br ^ 3))) := by
      linear_combination (a ^ 3 + a ^ 2 * ar + a * ar ^ 2 + ar ^ 3) * ha_eq +
        6 * (a ^ 2 + a * ar + ar ^ 2) * b * ha_eq + 6 * ar ^ 3 * hb_eq +
        18 * (a + ar) * b ^ 2 * ha_eq + 18 * ar ^ 2 * (b + br) * hb_eq +
        28 * b ^ 3 * ha_eq + 28 * ar * (b ^ 2 + b * br + br ^ 2) * hb_eq +
        20 * (b ^ 3 + b ^ 2 * br + b * br ^ 2 + br ^ 3) * hb_eq
    omega
  have har0 : 0 ≤ ar := Int.emod_nonneg a (by norm_num)
  have har8 : ar < 8 := Int.emod_lt_of_pos a (by norm_num)
  have hbr0 : 0 ≤ br := Int.emod_nonneg b (by norm_num)
  have hbr8 : br < 8 := Int.emod_lt_of_pos b (by norm_num)
  have hcop_r : ¬ (ar % 2 = 0 ∧ br % 2 = 0) := by
    rintro ⟨h1, h2⟩; apply hcop2; omega
  interval_cases ar <;> interval_cases br <;> omega

/-- **3-adic obstruction for `q12_3a`:** `q12_3a` NEVER takes an integer value on `ℚ`! -/
theorem q12_3a_not_int (z : ℚ) (n : ℤ) : q12_3a.eval z ≠ (n : ℚ) := by
  intro heq
  obtain ⟨a, b, hb, hz, _, hcop3⟩ := rat_coprime_num_den z
  have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  unfold q12_3a at heq
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_ofNat] at heq
  rw [hz] at heq
  have hclear : (a : ℚ) ^ 4 - 4 * (a : ℚ) ^ 3 * (b : ℚ) + 32 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 -
      80 * (a : ℚ) * (b : ℚ) ^ 3 + 112 * (b : ℚ) ^ 4 = 192 * (n : ℚ) * (b : ℚ) ^ 4 := by
    have hb4 : (b : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hb_q
    field_simp at heq
    linear_combination heq
  have hint : a ^ 4 - 4 * a ^ 3 * b + 32 * a ^ 2 * b ^ 2 - 80 * a * b ^ 3 + 112 * b ^ 4 =
      192 * n * b ^ 4 := by exact_mod_cast hclear
  have hmod3 : (a ^ 4 - 4 * a ^ 3 * b + 32 * a ^ 2 * b ^ 2 - 80 * a * b ^ 3 + 112 * b ^ 4) % 3 = 0 := by
    rw [hint, show 192 * n * b ^ 4 = 3 * (64 * n * b ^ 4) by ring, Int.mul_emod_right]
  set ar : ℤ := a % 3
  set br : ℤ := b % 3
  have ha_eq : a = 3 * (a / 3) + ar := by omega
  have hb_eq : b = 3 * (b / 3) + br := by omega
  have hred : (ar ^ 4 - 4 * ar ^ 3 * br + 32 * ar ^ 2 * br ^ 2 - 80 * ar * br ^ 3 + 112 * br ^ 4) % 3 = 0 := by
    have hdiff : (a ^ 4 - 4 * a ^ 3 * b + 32 * a ^ 2 * b ^ 2 - 80 * a * b ^ 3 + 112 * b ^ 4) -
        (ar ^ 4 - 4 * ar ^ 3 * br + 32 * ar ^ 2 * br ^ 2 - 80 * ar * br ^ 3 + 112 * br ^ 4) =
        3 * ((a / 3) * ((a ^ 3 + a ^ 2 * ar + a * ar ^ 2 + ar ^ 3) -
          4 * (a ^ 2 + a * ar + ar ^ 2) * b + 32 * (a + ar) * b ^ 2 - 80 * b ^ 3) +
          (b / 3) * (-4 * ar ^ 3 + 32 * ar ^ 2 * (b + br) -
            80 * ar * (b ^ 2 + b * br + br ^ 2) +
            112 * (b ^ 3 + b ^ 2 * br + b * br ^ 2 + br ^ 3))) := by
      linear_combination (a ^ 3 + a ^ 2 * ar + a * ar ^ 2 + ar ^ 3) * ha_eq -
        4 * (a ^ 2 + a * ar + ar ^ 2) * b * ha_eq - 4 * ar ^ 3 * hb_eq +
        32 * (a + ar) * b ^ 2 * ha_eq + 32 * ar ^ 2 * (b + br) * hb_eq -
        80 * b ^ 3 * ha_eq - 80 * ar * (b ^ 2 + b * br + br ^ 2) * hb_eq +
        112 * (b ^ 3 + b ^ 2 * br + b * br ^ 2 + br ^ 3) * hb_eq
    omega
  have har0 : 0 ≤ ar := Int.emod_nonneg a (by norm_num)
  have har3 : ar < 3 := Int.emod_lt_of_pos a (by norm_num)
  have hbr0 : 0 ≤ br := Int.emod_nonneg b (by norm_num)
  have hbr3 : br < 3 := Int.emod_lt_of_pos b (by norm_num)
  have hcop_r : ¬ (ar = 0 ∧ br = 0) := by
    rintro ⟨h1, h2⟩; apply hcop3; omega
  interval_cases ar <;> interval_cases br <;> omega

/-! ### Theorem B2: Global Uniqueness of Barreto--Naehrig -/

/-- **Theorem B2 (Global Uniqueness of Barreto--Naehrig):**
Every `IdealPairingFamily k D` with `f.r.natDegree ≤ 4` such that `f.q` takes at least one
integer value at a rational point (`∃ x₀ : ℚ, ∃ n : ℤ, f.q.eval x₀ = n`) MUST satisfy:
1. `k = 12`, `∃ m : ℕ, D = 3 * m ^ 2`, and `f.r.natDegree = 4`;
2. There exist `a, b : ℚ` with `a ≠ 0` such that `f.q = qBN.comp (C a * X + C b)`,
   `f.t = tBN.comp (C a * X + C b)`, and `∃ c ≠ 0, f.r = C c * rBN.comp (C a * X + C b)`. -/
theorem theorem_B2 {k D : ℕ} (f : IdealPairingFamily k D) (hdeg : f.r.natDegree ≤ 4)
    (hint : ∃ x₀ : ℚ, ∃ n : ℤ, f.q.eval x₀ = (n : ℚ)) :
    k = 12 ∧ (∃ m : ℕ, D = 3 * m ^ 2) ∧ f.r.natDegree = 4 ∧
    ∃ a b : ℚ, a ≠ 0 ∧
      f.q = qBN.comp (C a * X + C b) ∧
      f.t = tBN.comp (C a * X + C b) ∧
      ∃ c : ℚ, c ≠ 0 ∧ f.r = C c * rBN.comp (C a * X + C b) := by
  obtain ⟨x₀, n, hxn⟩ := hint
  obtain ⟨hdeg4, D₀, m, hsf, _, hfac, hcases⟩ := theorem_B1 f hdeg
  have kill : ∀ {q₀ t₀ : Polynomial ℚ}, IsAffEquiv f q₀ t₀ →
      (∀ z : ℚ, q₀.eval z ≠ (n : ℚ)) → False := by
    intro q₀ t₀ ⟨a, b, _, hfq, _, _⟩ hno
    apply hno (a * x₀ + b)
    have : f.q.eval x₀ = q₀.eval (a * x₀ + b) := by
      rw [hfq, eval_comp]; simp
    rw [← this, hxn]
  rcases hcases with ⟨rfl, haff⟩ | ⟨rfl, haff⟩ | ⟨rfl, haff⟩ | ⟨rfl, rfl, hbr⟩ | ⟨rfl, rfl, hbr⟩
  · exact absurd (qLow_not_int (Or.inr (Or.inr rfl)) hsf) (fun h => kill haff (fun z => h z n))
  · exact absurd (qLow_not_int (Or.inr (Or.inl rfl)) hsf) (fun h => kill haff (fun z => h z n))
  · exact absurd (qLow_not_int (Or.inl rfl) hsf) (fun h => kill haff (fun z => h z n))
  · rcases hbr with h1 | h2
    · exact absurd q12_1a_not_int (fun h => kill h1 (fun z => h z n))
    · exact absurd q12_1b_not_int (fun h => kill h2 (fun z => h z n))
  · rcases hbr with h1 | h2
    · exact absurd q12_3a_not_int (fun h => kill h1 (fun z => h z n))
    · obtain ⟨a, b, ha, hfq, hft, c, hc, hfr⟩ := h2
      have hordBN : qBN + 1 - tBN = rBN := by unfold qBN tBN rBN; ring
      rw [hordBN] at hfr
      exact ⟨rfl, ⟨m, hfac⟩, hdeg4, a, b, ha, hfq, hft, c, hc, hfr⟩

/-! ### Theorem B3: Sharpness of the Integrality Hypothesis -/

/-- Explicit non-BN rational degree-4 witness for `k = 4, D = 3`:
`t = 6X² + 1`, `y = 2X`, `q = 9X⁴ + 6X² + 1/4`, `r = 36X⁴ + 1`. -/
noncomputable def witness_k4_D3_t : Polynomial ℚ := 6 * X ^ 2 + 1
noncomputable def witness_k4_D3_y : Polynomial ℚ := 2 * X
noncomputable def witness_k4_D3_q : Polynomial ℚ := 9 * X ^ 4 + 6 * X ^ 2 + C (1 / 4 : ℚ)
noncomputable def witness_k4_D3_r : Polynomial ℚ := 36 * X ^ 4 + 1

private lemma irreducible_X4_add_36 : Irreducible (X ^ 4 + 36 : Polynomial ℚ) := by
  set P : Polynomial ℚ := X ^ 4 + 36
  have hP_deg : P.natDegree = 4 := by dsimp [P]; compute_degree!
  have hP_monic : P.Monic := by
    rw [Monic, leadingCoeff, hP_deg]; dsimp [P]; simp [coeff_X_pow]
  have hP_pos : ∀ y : ℚ, 0 < P.eval y := by
    intro y; dsimp [P]; simp; nlinarith [sq_nonneg (y ^ 2)]
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  · intro f g hfg
    have hf_ne : f ≠ 0 := by rintro rfl; simp [hP_monic.ne_zero] at hfg
    have hg_ne : g ≠ 0 := by rintro rfl; simp [hP_monic.ne_zero] at hfg
    have hdeg : f.natDegree + g.natDegree = 4 := by
      rw [← natDegree_mul hf_ne hg_ne, ← hfg, hP_deg]
    have no_deg1 : ∀ h : Polynomial ℚ, h ∣ P → h.natDegree ≠ 1 := by
      intro h hdvd h1
      obtain ⟨u, hu⟩ := hdvd
      have hroot : P.eval (-h.coeff 0 / h.coeff 1) = 0 := by
        rw [hu, eval_mul]
        have hlin : h = C (h.coeff 1) * X + C (h.coeff 0) := by
          ext n; match n with
          | 0 => simp
          | 1 => simp
          | n + 2 => rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < n + 2)]; simp
        have hc1 : h.coeff 1 ≠ 0 := by
          rw [← h1]; exact leadingCoeff_ne_zero.mpr (by intro h0; rw [h0] at h1; simp at h1)
        have : h.eval (-h.coeff 0 / h.coeff 1) = 0 := by rw [hlin]; simp; field_simp; ring
        rw [this, zero_mul]
      linarith [hP_pos (-h.coeff 0 / h.coeff 1)]
    by_cases hf0 : f.natDegree = 0
    · left; rw [eq_C_of_natDegree_eq_zero hf0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc; apply hf_ne; rw [eq_C_of_natDegree_eq_zero hf0, hc, map_zero]))
    · by_cases hg0 : g.natDegree = 0
      · right; rw [eq_C_of_natDegree_eq_zero hg0]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hg_ne; rw [eq_C_of_natDegree_eq_zero hg0, hc, map_zero]))
      · exfalso
        have hf1 := no_deg1 f ⟨g, hfg⟩
        have hg1 := no_deg1 g ⟨f, mul_comm f g ▸ hfg⟩
        have hf2 : f.natDegree = 2 := by omega
        set cf := f.leadingCoeff
        have hcf : cf ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
        set f' := C cf⁻¹ * f
        have hf'_monic : f'.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hcf]
        have hf'_deg : f'.natDegree = 2 := by rw [natDegree_C_mul (inv_ne_zero hcf), hf2]
        have hf'_dvd : f' ∣ X ^ 4 + C (0 : ℚ) * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 36 := by
          have hP_eq : P = X ^ 4 + C (0 : ℚ) * X ^ 3 + C 0 * X ^ 2 + C 0 * X + C 36 := by
            dsimp [P]; simp [map_ofNat]
          rw [← hP_eq]
          refine ⟨C cf * g, ?_⟩
          dsimp only [f']
          calc P = f * g := hfg
            _ = C (cf⁻¹ * cf) * (f * g) := by rw [inv_mul_cancel₀ hcf, map_one, one_mul]
            _ = C cf⁻¹ * f * (C cf * g) := by rw [map_mul]; ring
        obtain ⟨a, b, c, d, _, h3, h2, h1, h0⟩ := quartic_factor_coeffs hf'_monic hf'_deg hf'_dvd
        have h3' : a * (d - b) = 0 := by linear_combination h1 - b * h3
        rcases mul_eq_zero.mp h3' with ha0 | hdb
        · have hbd : b + d = 0 := by rw [ha0, zero_mul, add_zero] at h2; exact h2
          have : b ^ 2 + 36 = 0 := by linear_combination b * hbd - h0
          nlinarith [sq_nonneg b]
        · have hd : d = b := sub_eq_zero.mp hdb
          rw [hd] at h0 h2
          have hb2 : (b - 6) * (b + 6) = 0 := by linear_combination h0
          rcases mul_eq_zero.mp hb2 with hb6 | hbm6
          · have hb : b = 6 := sub_eq_zero.mp hb6
            have hsq3 : (a / 2) ^ 2 = (3 : ℕ) := by
              push_cast
              have ha2 : a ^ 2 = 12 := by linear_combination -h2 + a * h3 + 2 * hb
              linarith
            exact not_sq_of_prime 3 Nat.prime_three (a / 2) hsq3
          · have hb : b = -6 := eq_neg_of_add_eq_zero_left hbm6
            have ha2 : a ^ 2 = -12 := by linear_combination -h2 + a * h3 + 2 * hb
            nlinarith [sq_nonneg a]

/-- Explicit `IdealPairingFamily 4 3` of degree 4 proving sharpness of the integrality hypothesis. -/
noncomputable def witnessFamily_k4_D3 : IdealPairingFamily 4 3 where
  t := witness_k4_D3_t
  y := witness_k4_D3_y
  r := witness_k4_D3_r
  q := witness_k4_D3_q
  hk := by omega
  hD := by omega
  hCM := by
    unfold witness_k4_D3_q witness_k4_D3_t witness_k4_D3_y
    have h4C : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    linear_combination h4C
  hr_irred := by
    have hrel : witness_k4_D3_r = C (1 / 36 : ℚ) * (X ^ 4 + 36 : Polynomial ℚ).comp (C 6 * X) := by
      have hmul : (36 : Polynomial ℚ) * witness_k4_D3_r =
          (X ^ 4 + 36 : Polynomial ℚ).comp (C 6 * X) := by
        unfold witness_k4_D3_r
        simp only [add_comp, pow_comp, X_comp, ofNat_comp]
        rw [map_ofNat C 6]; ring
      have h36 : C (1 / 36 : ℚ) * (36 : Polynomial ℚ) = 1 := by
        rw [← map_ofNat C 36, ← map_mul]; norm_num
      calc witness_k4_D3_r = (C (1 / 36 : ℚ) * 36) * witness_k4_D3_r := by rw [h36, one_mul]
        _ = C (1 / 36 : ℚ) * (36 * witness_k4_D3_r) := by ring
        _ = _ := by rw [hmul]
    rw [hrel]
    have hC : IsUnit (C (1 / 36 : ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
    have hcomp_irred : Irreducible ((X ^ 4 + 36 : Polynomial ℚ).comp (C 6 * X)) := by
      rw [irreducible_iff]
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := natDegree_eq_zero_of_isUnit hu
        rw [natDegree_comp, natDegree_C_mul_X _ (by norm_num), mul_one] at h0
        have h4 : (X ^ 4 + 36 : Polynomial ℚ).natDegree = 4 := by compute_degree!
        omega
      · intro f g hfg
        have hinv : (X ^ 4 + 36 : Polynomial ℚ) =
            f.comp (C (1 / 6 : ℚ) * X) * g.comp (C (1 / 6 : ℚ) * X) := by
          rw [← mul_comp, ← hfg, comp_assoc]
          have : (C (6 : ℚ) * X).comp (C (1 / 6 : ℚ) * X) = X := by
            simp [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
          rw [this, comp_X]
        rcases irreducible_X4_add_36.isUnit_or_isUnit hinv with hf | hg
        · left
          have h0 := natDegree_eq_zero_of_isUnit hf
          rw [natDegree_comp, natDegree_C_mul_X _ (by norm_num), mul_one] at h0
          have hne : f ≠ 0 := by intro h; rw [h, zero_comp] at hf; exact not_isUnit_zero hf
          rw [eq_C_of_natDegree_eq_zero h0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hne; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
        · right
          have h0 := natDegree_eq_zero_of_isUnit hg
          rw [natDegree_comp, natDegree_C_mul_X _ (by norm_num), mul_one] at h0
          have hne : g ≠ 0 := by intro h; rw [h, zero_comp] at hg; exact not_isUnit_zero hg
          rw [eq_C_of_natDegree_eq_zero h0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply hne; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]))
    have hassoc : Associated ((X ^ 4 + 36 : Polynomial ℚ).comp (C 6 * X))
        (C (1 / 36 : ℚ) * (X ^ 4 + 36 : Polynomial ℚ).comp (C 6 * X)) := ⟨hC.unit, mul_comm _ _⟩
    exact hassoc.irreducible hcomp_irred
  hr_dvd_order := by
    refine ⟨C (1 / 4 : ℚ), ?_⟩
    unfold witness_k4_D3_q witness_k4_D3_t witness_k4_D3_r
    have h4C : C (1 / 4 : ℚ) * (36 : Polynomial ℚ) = 9 := by
      rw [← map_ofNat C 36, ← map_mul]; norm_num; exact map_ofNat C 9
    linear_combination -X ^ 4 * h4C
  hr_dvd_cyclo := by
    rw [cyclotomic_4]
    refine ⟨1, ?_⟩
    unfold witness_k4_D3_t witness_k4_D3_r
    simp only [add_comp, pow_comp, X_comp, one_comp]; ring
  hrho := by
    have h1 : witness_k4_D3_r.natDegree = 4 := by unfold witness_k4_D3_r; compute_degree!
    have h2 : witness_k4_D3_q.natDegree = 4 := by unfold witness_k4_D3_q; compute_degree!
    omega
  hr_deg_pos := by
    have h1 : witness_k4_D3_r.natDegree = 4 := by unfold witness_k4_D3_r; compute_degree!
    omega
  hq_not_const_sq := by
    intro c g hq
    have h0 : witness_k4_D3_q.eval 0 = c * (g.eval 0) ^ 2 := by rw [hq]; simp
    have h1 : witness_k4_D3_q.eval 1 = c * (g.eval 1) ^ 2 := by rw [hq]; simp
    have hq0 : witness_k4_D3_q.eval 0 = 1 / 4 := by unfold witness_k4_D3_q; simp
    have hq1 : witness_k4_D3_q.eval 1 = 61 / 4 := by unfold witness_k4_D3_q; simp; norm_num
    rw [hq0] at h0; rw [hq1] at h1
    have hg0 : g.eval 0 ≠ 0 := by intro h; rw [h] at h0; norm_num at h0
    have hc : c ≠ 0 := by intro h; rw [h] at h0; norm_num at h0
    have hsq61 : (g.eval 1 / g.eval 0) ^ 2 = (61 : ℕ) := by
      push_cast; rw [div_pow, div_eq_iff (pow_ne_zero 2 hg0)]; nlinarith
    exact not_sq_of_prime 61 (by decide) _ hsq61

/-- **Theorem B3 (Sharpness of Integrality):**
Without the hypothesis `∃ x₀ : ℚ, ∃ n : ℤ, f.q.eval x₀ = n`, non-BN rational degree-4 ideal
pairing-friendly families genuinely exist (for instance, with `k = 4, D = 3`). -/
theorem theorem_B3 :
    ∃ (k D : ℕ) (f : IdealPairingFamily k D),
      k ≠ 12 ∧ f.r.natDegree = 4 ∧ ∀ x₀ : ℚ, ∀ n : ℤ, f.q.eval x₀ ≠ (n : ℚ) := by
  refine ⟨4, 3, witnessFamily_k4_D3, by norm_num, ?_, ?_⟩
  · change witness_k4_D3_r.natDegree = 4
    unfold witness_k4_D3_r; compute_degree!
  · intro x₀ n
    have hq_eq : witnessFamily_k4_D3.q = qLow 2 3 := by
      change witness_k4_D3_q = qLow 2 3
      unfold witness_k4_D3_q qLow
      have h1 : ((2 * 3 : ℕ) : ℚ) = 6 := by norm_num
      have h2 : ((2 ^ 2 * 3 : ℕ) : ℚ) = 12 := by norm_num
      rw [h1, h2]
      have hC1 : C (1 / 4 : ℚ) * C 6 ^ 2 = 9 := by
        rw [← map_pow, ← map_mul]; norm_num; exact map_ofNat C 9
      have hC2 : C (1 / 4 : ℚ) * (2 * C 6 + C 12) = 6 := by
        rw [← map_ofNat C 2, ← map_mul, ← map_add, ← map_mul]; norm_num; exact map_ofNat C 6
      linear_combination -X ^ 4 * hC1 - X ^ 2 * hC2
    rw [hq_eq]
    exact qLow_not_int (Or.inr (Or.inl rfl)) Nat.prime_three.squarefree x₀ n

end BarretoNaehrigUniqueness
