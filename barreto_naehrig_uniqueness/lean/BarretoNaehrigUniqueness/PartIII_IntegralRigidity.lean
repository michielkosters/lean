module

public import BarretoNaehrigUniqueness.PartII_Classification
public import Mathlib.Basic.Complex.Basic

@[expose] public section
set_option autoImplicit false

namespace BarretoNaehrigUniqueness

open Polynomial

/-! ### Theorem C1: Rational Integrality Rigidity of `qBN` -/

/-- **Theorem C1 (Rational Integrality Rigidity of `q_BN`):**
For every rational number `u : ℚ`, `q_BN(u)` is an integer if and only if `u` is an integer! -/
theorem theorem_C1 (u : ℚ) :
    (∃ n : ℤ, qBN.eval u = (n : ℚ)) ↔ (∃ m : ℤ, u = (m : ℚ)) := by
  constructor
  · rintro ⟨n, hn⟩
    set a : ℤ := u.num
    set b : ℕ := u.den
    have hb_pos : 0 < b := u.pos
    have hb_q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hu : (a : ℚ) / (b : ℚ) = u := Rat.num_div_den u
    unfold qBN at hn
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one] at hn
    rw [← hu] at hn
    have hclear : 36 * (a : ℚ) ^ 4 + 36 * (a : ℚ) ^ 3 * (b : ℚ) +
        24 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 6 * (a : ℚ) * (b : ℚ) ^ 3 + (b : ℚ) ^ 4 =
        (n : ℚ) * (b : ℚ) ^ 4 := by
      have hb4 : (b : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hb_q
      field_simp at hn
      linear_combination hn
    have hint : 36 * a ^ 4 + 36 * a ^ 3 * (b : ℤ) + 24 * a ^ 2 * (b : ℤ) ^ 2 +
        6 * a * (b : ℤ) ^ 3 = (n - 1) * (b : ℤ) ^ 4 := by
      have h1 : 36 * a ^ 4 + 36 * a ^ 3 * (b : ℤ) + 24 * a ^ 2 * (b : ℤ) ^ 2 +
          6 * a * (b : ℤ) ^ 3 + (b : ℤ) ^ 4 = n * (b : ℤ) ^ 4 := by exact_mod_cast hclear
      linear_combination h1
    have hb1 : b = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hne
      have hp_not_a : ¬ (p ∣ a.natAbs) := by
        intro hpa
        have h1 : p ∣ 1 := u.reduced ▸ Nat.dvd_gcd hpa hpb
        exact hp.not_dvd_one h1
      -- Since p ∣ b, p divides 36 * a^4, so p ∣ 36, hence p = 2 or p = 3
      have hpb_int : (p : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr hpb
      have hp_dvd_36a4 : (p : ℤ) ∣ 36 * a ^ 4 := by
        obtain ⟨k, hk⟩ := hpb_int
        refine ⟨(n - 1) * (p : ℤ) ^ 3 * k ^ 4 - 36 * a ^ 3 * k - 24 * a ^ 2 * (p : ℤ) * k ^ 2 -
          6 * a * (p : ℤ) ^ 2 * k ^ 3, ?_⟩
        rw [hk] at hint
        linear_combination hint
      have hp_dvd_36a4_nat : p ∣ 36 * a.natAbs ^ 4 := by
        have := Int.natAbs_dvd_natAbs.mpr hp_dvd_36a4
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      have hp_dvd_36 : p ∣ 36 := by
        rcases hp.dvd_mul.mp hp_dvd_36a4_nat with h36 | ha4
        · exact h36
        · exact absurd (hp.dvd_of_dvd_pow ha4) hp_not_a
      have hp_23 : p = 2 ∨ p = 3 := by
        have hle : p ≤ 36 := Nat.le_of_dvd (by omega) hp_dvd_36
        have hp2 := hp.two_le
        interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl |
          (exfalso; revert hp hp_dvd_36; decide)
      rcases hp_23 with rfl | rfl
      · -- p = 2: mod 8 contradiction (v₂(36a⁴) = 2 < 3 ≤ v₂(all other terms))
        obtain ⟨k, hk⟩ := hpb_int
        have h8 : (8 : ℤ) ∣ 36 * a ^ 4 := by
          refine ⟨(n - 1) * 2 * k ^ 4 - 9 * a ^ 3 * k - 12 * a ^ 2 * k ^ 2 - 6 * a * k ^ 3, ?_⟩
          rw [hk] at hint
          linear_combination hint
        have h2a4 : (2 : ℤ) ∣ a ^ 4 := by
          obtain ⟨q, hq⟩ := h8
          have : (2 : ℤ) ∣ 9 * a ^ 4 := ⟨q, by omega⟩
          have : a ^ 4 % 2 = 0 := by omega
          exact Int.dvd_of_emod_eq_zero this
        have h2a : 2 ∣ a.natAbs := Nat.prime_two.dvd_of_dvd_pow (by
          have := Int.natAbs_dvd_natAbs.mpr h2a4
          simpa [Int.natAbs_pow] using this)
        exact hp_not_a h2a
      · -- p = 3: mod 27 contradiction (v₃(36a⁴) = 2 < 3 ≤ v₃(all other terms))
        obtain ⟨k, hk⟩ := hpb_int
        have h27 : (27 : ℤ) ∣ 36 * a ^ 4 := by
          refine ⟨(n - 1) * 3 * k ^ 4 - 4 * a ^ 3 * k - 8 * a ^ 2 * k ^ 2 - 6 * a * k ^ 3, ?_⟩
          rw [hk] at hint
          linear_combination hint
        have h3a4 : (3 : ℤ) ∣ a ^ 4 := by
          obtain ⟨q, hq⟩ := h27
          have : a ^ 4 % 3 = 0 := by omega
          exact Int.dvd_of_emod_eq_zero this
        have h3a : 3 ∣ a.natAbs := Nat.prime_three.dvd_of_dvd_pow (by
          have := Int.natAbs_dvd_natAbs.mpr h3a4
          simpa [Int.natAbs_pow] using this)
        exact hp_not_a h3a
    refine ⟨a, ?_⟩
    rw [← hu, hb1, Nat.cast_one, div_one]
  · rintro ⟨m, rfl⟩
    refine ⟨36 * m ^ 4 + 36 * m ^ 3 + 24 * m ^ 2 + 6 * m + 1, ?_⟩
    unfold qBN
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    push_cast
    ring

/-! ### Theorem C2: Trivial Affine Automorphism Group of `qBN` in Characteristic Zero -/

/-- **Theorem C2 (Trivial Affine Automorphism Group over Any Characteristic-0 Field `K`):**
For any field `K` with `CharZero K` and any `c, d ∈ K`, if `q_BN(c X + d) = q_BN(X)` in `K[X]`,
then `c = 1` and `d = 0`. -/
theorem theorem_C2 {K : Type*} [Field K] [CharZero K] (c d : K)
    (h : qBN.map (algebraMap ℚ K) = (qBN.map (algebraMap ℚ K)).comp (C c * X + C d)) :
    c = 1 ∧ d = 0 := by
  have hmap : qBN.map (algebraMap ℚ K) =
      C (36 : K) * X ^ 4 + C 36 * X ^ 3 + C 24 * X ^ 2 + C 6 * X + C 1 := by
    unfold qBN
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one, map_ofNat, map_one]
  rw [hmap] at h
  have hexp : (C (36 : K) * X ^ 4 + C 36 * X ^ 3 + C 24 * X ^ 2 + C 6 * X + C 1).comp
      (C c * X + C d) =
      C (36 * c ^ 4) * X ^ 4 +
      C (144 * c ^ 3 * d + 36 * c ^ 3) * X ^ 3 +
      C (216 * c ^ 2 * d ^ 2 + 108 * c ^ 2 * d + 24 * c ^ 2) * X ^ 2 +
      C (144 * c * d ^ 3 + 108 * c * d ^ 2 + 48 * c * d + 6 * c) * X +
      C (36 * d ^ 4 + 36 * d ^ 3 + 24 * d ^ 2 + 6 * d + 1) := by
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  rw [hexp] at h
  have hcoeff : ∀ (p4 p3 p2 p1 p0 : K),
      (C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0).coeff 4 = p4 ∧
      (C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0).coeff 3 = p3 ∧
      (C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0).coeff 2 = p2 ∧
      (C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0).coeff 1 = p1 := by
    intro p4 p3 p2 p1 p0
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num
  have hl := hcoeff 36 36 24 6 1
  have hr := hcoeff (36 * c ^ 4) (144 * c ^ 3 * d + 36 * c ^ 3)
    (216 * c ^ 2 * d ^ 2 + 108 * c ^ 2 * d + 24 * c ^ 2)
    (144 * c * d ^ 3 + 108 * c * d ^ 2 + 48 * c * d + 6 * c)
    (36 * d ^ 4 + 36 * d ^ 3 + 24 * d ^ 2 + 6 * d + 1)
  have hc4 : 36 * c ^ 4 = 36 := by
    have := congrArg (fun p => p.coeff 4) h; rw [hl.1, hr.1] at this; exact this.symm
  have hc3 : 144 * c ^ 3 * d + 36 * c ^ 3 = 36 := by
    have := congrArg (fun p => p.coeff 3) h; rw [hl.2.1, hr.2.1] at this; exact this.symm
  have hc2 : 216 * c ^ 2 * d ^ 2 + 108 * c ^ 2 * d + 24 * c ^ 2 = 24 := by
    have := congrArg (fun p => p.coeff 2) h; rw [hl.2.2.1, hr.2.2.1] at this; exact this.symm
  have hc1 : 144 * c * d ^ 3 + 108 * c * d ^ 2 + 48 * c * d + 6 * c = 6 := by
    have := congrArg (fun p => p.coeff 1) h; rw [hl.2.2.2, hr.2.2.2] at this; exact this.symm
  have h36 : (36 : K) ≠ 0 := by norm_num
  have h21 : (21 : K) ≠ 0 := by norm_num
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h3 : (3 : K) ≠ 0 := by norm_num
  have hc4' : c ^ 4 = 1 := by
    have : 36 * (c ^ 4 - 1) = 0 := by linear_combination hc4
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h36)
  have hd_rel : 4 * d + 1 = c := by
    have h1 : 36 * (4 * d + 1 - c) = 0 := by linear_combination c * hc3 - (4 * d + 1) * hc4
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h36)
  have hd_eq : d = (c - 1) / 4 := by
    field_simp; linear_combination hd_rel
  have hc2' : c ^ 2 = 1 := by
    rw [hd_eq] at hc2
    have h1 : 21 * (c ^ 2 - 1) = 0 := by
      linear_combination 2 * hc2 - 27 * hc4'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h21)
  have hc_cases : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hc2'
    rcases mul_eq_zero.mp this with h1 | hm1
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left hm1
  rcases hc_cases with rfl | rfl
  · refine ⟨rfl, ?_⟩
    rw [hd_eq]; norm_num
  · exfalso
    rw [hd_eq] at hc1
    norm_num at hc1

/-- **Theorem C2 over `ℂ`:** The complex affine automorphism group of `q_BN` is trivial. -/
theorem theorem_C2_complex (c d : ℂ)
    (h : qBN.map (algebraMap ℚ ℂ) = (qBN.map (algebraMap ℚ ℂ)).comp (C c * X + C d)) :
    c = 1 ∧ d = 0 :=
  theorem_C2 c d h

/-- **Theorem C2 over `ℚ`:** The rational affine automorphism group of `q_BN` is trivial. -/
theorem theorem_C2_rat (c d : ℚ) (h : qBN = qBN.comp (C c * X + C d)) :
    c = 1 ∧ d = 0 := by
  apply theorem_C2 (K := ℚ) c d
  have hid : algebraMap ℚ ℚ = RingHom.id ℚ := rfl
  rw [hid, Polynomial.map_id]
  exact h

/-! ### Theorem C3: Integral Parameterization Rigidity -/

/-- **Theorem C3 (Integral Parameterization Rigidity):**
Let `f : IdealPairingFamily k D` have `f.r.natDegree ≤ 4`, and suppose `f.q` takes integer
values at `0` and `1` (in particular, this holds if `f.q` is integer-valued on `ℤ`).
Then `k = 12`, `D = 3 * m²` for some `m : ℕ`, `f.r.natDegree = 4`, and there exists a **UNIQUE**
pair `(c, d) : ℤ × ℤ` with `c ≠ 0` such that
`f.q = qBN.comp (C (c : ℚ) * X + C (d : ℚ))`
(and for this unique pair, `f.t = tBN.comp (C (c : ℚ) * X + C (d : ℚ))` and
`∃ λ ≠ 0, f.r = C λ * rBN.comp (C (c : ℚ) * X + C (d : ℚ))`). -/
theorem theorem_C3 {k D : ℕ} (f : IdealPairingFamily k D) (hdeg : f.r.natDegree ≤ 4)
    (h0 : ∃ n₀ : ℤ, f.q.eval 0 = (n₀ : ℚ))
    (h1 : ∃ n₁ : ℤ, f.q.eval 1 = (n₁ : ℚ)) :
    k = 12 ∧ (∃ m : ℕ, D = 3 * m ^ 2) ∧ f.r.natDegree = 4 ∧
    ∃! p : ℤ × ℤ, p.1 ≠ 0 ∧ f.q = qBN.comp (C (p.1 : ℚ) * X + C (p.2 : ℚ)) := by
  obtain ⟨hk12, hD3, hdeg4, a, b, ha, hfq, _, _, _, _⟩ :=
    theorem_B2 f hdeg ⟨0, h0⟩
  -- Evaluate at 0 and 1, then apply Theorem C1 to deduce a, b ∈ ℤ
  have hb_int : ∃ d : ℤ, b = (d : ℚ) := by
    rw [← theorem_C1]
    obtain ⟨n₀, hn₀⟩ := h0
    refine ⟨n₀, ?_⟩
    have : f.q.eval 0 = qBN.eval b := by rw [hfq, eval_comp]; simp
    rw [← this, hn₀]
  have hab_int : ∃ s : ℤ, a + b = (s : ℚ) := by
    rw [← theorem_C1]
    obtain ⟨n₁, hn₁⟩ := h1
    refine ⟨n₁, ?_⟩
    have : f.q.eval 1 = qBN.eval (a + b) := by rw [hfq, eval_comp]; simp
    rw [← this, hn₁]
  obtain ⟨d, hd⟩ := hb_int
  obtain ⟨s, hs⟩ := hab_int
  set c : ℤ := s - d
  have hc_eq : a = (c : ℚ) := by
    dsimp [c]; push_cast; linarith
  have hc_ne : c ≠ 0 := by
    intro h0'; apply ha; rw [hc_eq, h0', Int.cast_zero]
  refine ⟨hk12, hD3, hdeg4, ⟨(c, d), ⟨hc_ne, by rw [hfq, hc_eq, hd]⟩, ?_⟩⟩
  -- Uniqueness from Theorem C2 over ℚ!
  rintro ⟨c', d'⟩ ⟨hc'_ne, hfq'⟩
  have hcomp_eq : qBN.comp (C (c : ℚ) * X + C (d : ℚ)) =
      qBN.comp (C (c' : ℚ) * X + C (d' : ℚ)) := by
    rw [← hc_eq, ← hd, ← hfq, hfq']
  have hc_q : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
  -- Compose on the right with C (c : ℚ)⁻¹ * X + C (-(d : ℚ) / (c : ℚ))
  have hright := congrArg (fun P => P.comp (C (c : ℚ)⁻¹ * X + C (-(d : ℚ) / (c : ℚ)))) hcomp_eq
  simp only [comp_assoc] at hright
  have hlhs : (C (c : ℚ) * X + C (d : ℚ)).comp (C (c : ℚ)⁻¹ * X + C (-(d : ℚ) / (c : ℚ))) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc_q, map_one, one_mul,
        ← map_mul, add_assoc, ← map_add]
    have : (c : ℚ) * (-(d : ℚ) / (c : ℚ)) + (d : ℚ) = 0 := by field_simp; ring
    rw [this, map_zero, add_zero]
  have hrhs : (C (c' : ℚ) * X + C (d' : ℚ)).comp (C (c : ℚ)⁻¹ * X + C (-(d : ℚ) / (c : ℚ))) =
      C ((c' : ℚ) / (c : ℚ)) * X + C ((d' : ℚ) - (c' : ℚ) * (d : ℚ) / (c : ℚ)) := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, add_assoc, ← map_add]
    have h1 : (c' : ℚ) * (c : ℚ)⁻¹ = (c' : ℚ) / (c : ℚ) := by field_simp
    have h2 : (c' : ℚ) * (-(d : ℚ) / (c : ℚ)) + (d' : ℚ) =
        (d' : ℚ) - (c' : ℚ) * (d : ℚ) / (c : ℚ) := by field_simp; ring
    rw [h1, h2]
  rw [hlhs, comp_X, hrhs] at hright
  obtain ⟨hrat_c, hrat_d⟩ := theorem_C2_rat _ _ hright
  have hcc : (c' : ℚ) = (c : ℚ) := by
    rw [div_eq_iff hc_q] at hrat_c; linarith
  have hdd : (d' : ℚ) = (d : ℚ) := by
    rw [hcc] at hrat_d
    have : (c : ℚ) * (d : ℚ) / (c : ℚ) = (d : ℚ) := mul_div_cancel_left₀ _ hc_q
    rw [this] at hrat_d
    linarith
  have hc_eq' : c' = c := Int.cast_injective hcc
  have hd_eq' : d' = d := Int.cast_injective hdd
  ext <;> assumption

/-- Full Theorem C3 under the minimal two-point integrality hypothesis `f.q(0), f.q(1) ∈ ℤ`,
reporting the exact `q`, `t`, and `r` rigidity formulas for the unique `(c, d) : ℤ × ℤ`. -/
theorem theorem_C3_full {k D : ℕ} (f : IdealPairingFamily k D) (hdeg : f.r.natDegree ≤ 4)
    (h0 : ∃ n₀ : ℤ, f.q.eval 0 = (n₀ : ℚ))
    (h1 : ∃ n₁ : ℤ, f.q.eval 1 = (n₁ : ℚ)) :
    k = 12 ∧ (∃ m : ℕ, D = 3 * m ^ 2) ∧ f.r.natDegree = 4 ∧
    ∃! p : ℤ × ℤ, p.1 ≠ 0 ∧
      f.q = qBN.comp (C (p.1 : ℚ) * X + C (p.2 : ℚ)) ∧
      f.t = tBN.comp (C (p.1 : ℚ) * X + C (p.2 : ℚ)) ∧
      ∃ r₀ : ℚ, r₀ ≠ 0 ∧ f.r = C r₀ * rBN.comp (C (p.1 : ℚ) * X + C (p.2 : ℚ)) := by
  obtain ⟨hk12, hD3, hdeg4, p, ⟨hp1, hfq⟩, huniq⟩ := theorem_C3 f hdeg h0 h1
  obtain ⟨_, _, _, a, b, ha, hfq_ab, hft_ab, r₀, hr₀, hfr_ab⟩ :=
    theorem_B2 f hdeg ⟨0, h0⟩
  -- Show (a, b) = (p.1, p.2) using Theorem C2
  have hp1_q : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp1
  have hab_eq : a = (p.1 : ℚ) ∧ b = (p.2 : ℚ) := by
    have hcomp_eq : qBN.comp (C (p.1 : ℚ) * X + C (p.2 : ℚ)) = qBN.comp (C a * X + C b) := by
      rw [← hfq, hfq_ab]
    have hright := congrArg (fun P => P.comp (C (p.1 : ℚ)⁻¹ * X + C (-(p.2 : ℚ) / (p.1 : ℚ)))) hcomp_eq
    simp only [comp_assoc] at hright
    have hlhs : (C (p.1 : ℚ) * X + C (p.2 : ℚ)).comp (C (p.1 : ℚ)⁻¹ * X + C (-(p.2 : ℚ) / (p.1 : ℚ))) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp1_q, map_one, one_mul,
          ← map_mul, add_assoc, ← map_add]
      have : (p.1 : ℚ) * (-(p.2 : ℚ) / (p.1 : ℚ)) + (p.2 : ℚ) = 0 := by field_simp; ring
      rw [this, map_zero, add_zero]
    have hrhs : (C a * X + C b).comp (C (p.1 : ℚ)⁻¹ * X + C (-(p.2 : ℚ) / (p.1 : ℚ))) =
        C (a / (p.1 : ℚ)) * X + C (b - a * (p.2 : ℚ) / (p.1 : ℚ)) := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, add_assoc, ← map_add]
      have h1 : a * (p.1 : ℚ)⁻¹ = a / (p.1 : ℚ) := by field_simp
      have h2 : a * (-(p.2 : ℚ) / (p.1 : ℚ)) + b =
          b - a * (p.2 : ℚ) / (p.1 : ℚ) := by field_simp; ring
      rw [h1, h2]
    rw [hlhs, comp_X, hrhs] at hright
    obtain ⟨hca, hdb⟩ := theorem_C2_rat _ _ hright
    have ha_eq : a = (p.1 : ℚ) := by rw [div_eq_iff hp1_q] at hca; linarith
    have hb_eq : b = (p.2 : ℚ) := by
      rw [ha_eq, mul_div_cancel_left₀ _ hp1_q] at hdb; linarith
    exact ⟨ha_eq, hb_eq⟩
  rw [hab_eq.1, hab_eq.2] at hft_ab hfr_ab
  refine ⟨hk12, hD3, hdeg4, ⟨p, ⟨hp1, hfq, hft_ab, r₀, hr₀, hfr_ab⟩, ?_⟩⟩
  rintro q ⟨hq1, hfq', _, _⟩
  exact huniq q ⟨hq1, hfq'⟩

end BarretoNaehrigUniqueness
