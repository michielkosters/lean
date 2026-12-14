module

public import Mathlib
public import EffectiveRoth.ABCInterface
public import TensorConsequences.NumberFieldFLTAndVojta

/-!
# Effective Szpiro Conjectures over `ℚ` and Vojta–Szpiro over Every Number Field

This module derives effective and conditional Szpiro conjectures natively on Mathlib's
`WeierstrassCurve` (via `WeierstrassCurve.c_relation : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2`):

1. **Effective Semistable Szpiro's Conjecture over `ℚ`** (`effective_semistable_szpiro`,
   `effective_semistable_szpiro_Δ`):
   Assuming `EffectiveRoth.OAI.ExplicitABCBound`, for every integral Weierstrass curve
   `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and semistability `Int.gcd W.c₄ W.Δ = 1`, and
   every `ε > 0`,
   $$\max(|c_4(W)|^3, |c_6(W)|^2, 1728 |\Delta(W)|) \le \mathrm{szpiroConst}(\varepsilon) \cdot \mathrm{rad}(|\Delta(W)|)^{6 + \varepsilon},$$
   with an explicit constant `szpiroConst ε` (and in particular
   `(|W.Δ| : ℝ) ≤ szpiroConst ε * (radical W.Δ.natAbs : ℝ) ^ (6 + ε)`).

2. **Effective Modified & Minimal-Conductor Szpiro over `ℚ`**
   (`effective_modified_szpiro`, `factorization_c₄₆Gcd_le_ten`,
   `effective_minimal_conductor_szpiro`):
   - For ANY integral `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0`, dividing by
     `g = gcd(|c₄|^3, |c₆|^2)` yields the explicit bound with `(g * rad(|Δ|)) ^ (6 + ε)`.
   - When `W` is minimal at all primes `p ≥ 5` (`¬ (p ^ 4 ∣ |c₄| ∧ p ^ 6 ∣ |c₆|)`), we prove
     `v_p(g) ≤ 10` and `v_p(g) ≤ v_p(c₄) + v_p(c₆) + 1`, yielding the exact conductor
     exponent `6 + ε` on the `p ≥ 5` conductor `N_W = minimalConductor W` (times the
     `{2, 3}`-factor `gcdTwoThreePart W`).

3. **Vojta–Szpiro's Conjecture over EVERY Number Field `K`**
   (`number_field_szpiro`, `number_field_szpiro_all`, `number_field_j_invariant_szpiro`):
   Applying `TensorConsequences.NumberFieldFLTAndVojta.number_field_abc` (derived from
   `SharpHigherABC` at `n = 2`) to `(W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ))` bounds both
   `tupleHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)]` and the normalized `j`-invariant
   height `Height.logHeight₁ W.j / [K : ℚ]` linearly in
   `radical ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)]`.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.EffectiveSzpiro

open EffectiveRoth

/-! ## Part 1: Signed-`abc` Helper, Exponent Algebra, and Explicit Constants -/

section SignedABCAndAlgebra

/-- Signed-`abc` inequality for nonzero integers `x + y = z` with `Nat.Coprime x.natAbs y.natAbs`. -/
lemma signed_abc_nat (hABC : OAI.ExplicitABCBound) {δ : ℝ} (hδ : 0 < δ)
    {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxyz : x + y = z) (hcop : Nat.Coprime x.natAbs y.natAbs) :
    (max x.natAbs (max y.natAbs z.natAbs) : ℝ) ≤
      (OAI.cutoff δ : ℝ) * (radical (x.natAbs * y.natAbs * z.natAbs) : ℝ) ^ (1 + δ) := by
  have go : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      max x.natAbs (max y.natAbs z.natAbs) = c →
      a * b * c = x.natAbs * y.natAbs * z.natAbs →
      (max x.natAbs (max y.natAbs z.natAbs) : ℝ) ≤
        (OAI.cutoff δ : ℝ) * (radical (x.natAbs * y.natAbs * z.natAbs) : ℝ) ^ (1 + δ) := by
    intro a b c ha hb habc hcop_ab hmax hmul
    rw [← Nat.cast_max, ← Nat.cast_max, hmax, ← hmul]
    exact hABC δ hδ a b c ha hb habc hcop_ab
  rcases Int.lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rcases Int.lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · exact go x.natAbs y.natAbs z.natAbs (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)
        (by omega) hcop (by omega) (by ring)
    · exact (hy rfl).elim
    · rcases Int.lt_trichotomy z 0 with hz_neg | rfl | hz_pos
      · have hsum : z.natAbs + y.natAbs = x.natAbs := by omega
        have hcop_zy : Nat.Coprime z.natAbs y.natAbs :=
          (Nat.coprime_add_self_right.mp (hsum.symm ▸ hcop.symm)).symm
        exact go z.natAbs y.natAbs x.natAbs (Int.natAbs_pos.mpr hz) (Int.natAbs_pos.mpr hy)
          hsum hcop_zy (by omega) (by ring)
      · exact (hz rfl).elim
      · have hsum : x.natAbs + z.natAbs = y.natAbs := by omega
        have hcop_xz : Nat.Coprime x.natAbs z.natAbs :=
          Nat.coprime_self_add_right.mp (hsum.symm ▸ hcop)
        exact go x.natAbs z.natAbs y.natAbs (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hz)
          hsum hcop_xz (by omega) (by ring)
  · exact (hx rfl).elim
  · rcases Int.lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · rcases Int.lt_trichotomy z 0 with hz_neg | rfl | hz_pos
      · have hsum : x.natAbs + z.natAbs = y.natAbs := by omega
        have hcop_xz : Nat.Coprime x.natAbs z.natAbs :=
          Nat.coprime_self_add_right.mp (hsum.symm ▸ hcop)
        exact go x.natAbs z.natAbs y.natAbs (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hz)
          hsum hcop_xz (by omega) (by ring)
      · exact (hz rfl).elim
      · have hsum : z.natAbs + y.natAbs = x.natAbs := by omega
        have hcop_zy : Nat.Coprime z.natAbs y.natAbs :=
          (Nat.coprime_add_self_right.mp (hsum.symm ▸ hcop.symm)).symm
        exact go z.natAbs y.natAbs x.natAbs (Int.natAbs_pos.mpr hz) (Int.natAbs_pos.mpr hy)
          hsum hcop_zy (by omega) (by ring)
    · exact (hy rfl).elim
    · exact go x.natAbs y.natAbs z.natAbs (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)
        (by omega) hcop (by omega) (by ring)

/-- Exact radical-saving parameter `δ(ε) = ε / (36 + 5ε)` satisfying
`(1 + δ) / (1 - (5/6)(1 + δ)) = 6 + ε` identically for all `ε > 0`. -/
def szpiroDelta (ε : ℝ) : ℝ := ε / (36 + 5 * ε)

lemma szpiroDelta_pos {ε : ℝ} (hε : 0 < ε) : 0 < szpiroDelta ε := by
  unfold szpiroDelta
  positivity

/-- Explicit constant for Effective Modified Szpiro over `ℚ`. -/
def modifiedSzpiroConst (ε : ℝ) : ℝ :=
  (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) * (6 : ℝ) ^ (6 + ε)

/-- Explicit constant for Effective Semistable Szpiro over `ℚ`. -/
def szpiroConst (ε : ℝ) : ℝ :=
  modifiedSzpiroConst ε * (1728 : ℝ) ^ (6 + ε)

/-- Explicit constant for Effective Minimal-Conductor Szpiro over `ℚ`. -/
def szpiroConductorConst (ε : ℝ) : ℝ :=
  (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) * (36 : ℝ) ^ (6 + ε)

lemma one_le_cutoff_real (δ : ℝ) : (1 : ℝ) ≤ (OAI.cutoff δ : ℝ) := by
  have h1 : 1 ≤ OAI.cutoff δ := Nat.one_le_pow _ 3 (by decide)
  exact_mod_cast h1

lemma modifiedSzpiroConst_ge_1728 {ε : ℝ} (hε : 0 < ε) :
    (1728 : ℝ) ≤ modifiedSzpiroConst ε := by
  unfold modifiedSzpiroConst
  have hc : (1 : ℝ) ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) :=
    Real.one_le_rpow (one_le_cutoff_real _) (by linarith)
  have h6 : (46656 : ℝ) ≤ (6 : ℝ) ^ (6 + ε) := by
    calc (46656 : ℝ) = (6 : ℝ) ^ (6 : ℝ) := by norm_num
      _ ≤ (6 : ℝ) ^ (6 + ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  nlinarith

lemma szpiroConductorConst_ge_1728 {ε : ℝ} (hε : 0 < ε) :
    (1728 : ℝ) ≤ szpiroConductorConst ε := by
  unfold szpiroConductorConst
  have hc : (1 : ℝ) ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) :=
    Real.one_le_rpow (one_le_cutoff_real _) (by linarith)
  have h36 : (46656 : ℝ) ≤ (36 : ℝ) ^ (6 + ε) := by
    calc (46656 : ℝ) = (6 : ℝ) ^ (6 : ℝ) := by norm_num
      _ ≤ (36 : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (36 : ℝ) ^ (6 + ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  nlinarith

/-- Core `rpow` rearrangement converting `M / g ≤ C * (6 * M^(5/6) * R)^(1 + δ)` into
`M ≤ C ^ ((36 + 5ε)/6) * g ^ ((36 + 5ε)/6) * (6 * R) ^ (6 + ε)`. -/
private lemma szpiro_rpow_algebra {M g R C ε : ℝ}
    (hM : 0 < M) (hg : 0 < g) (hR : 0 < R) (hC : 0 < C) (hε : 0 < ε)
    (hineq : M / g ≤ C * (6 * M ^ ((5 : ℝ) / 6) * R) ^ (1 + szpiroDelta ε)) :
    M ≤ C ^ ((36 + 5 * ε) / 6) * g ^ ((36 + 5 * ε) / 6) * (6 * R) ^ (6 + ε) := by
  set δ := szpiroDelta ε
  set α : ℝ := 6 / (36 + 5 * ε)
  have hden : 0 < 36 + 5 * ε := by linarith
  have hα : 0 < α := div_pos (by norm_num) hden
  have h1δ : 0 ≤ 1 + δ := by
    have := szpiroDelta_pos hε
    linarith
  have hexp_sum : (5 : ℝ) / 6 * (1 + δ) + α = 1 := by
    simp only [δ, α, szpiroDelta]
    field_simp
    ring
  have hexp_ratio : (1 + δ) * ((36 + 5 * ε) / 6) = 6 + ε := by
    simp only [δ, szpiroDelta]
    field_simp
    ring
  have hinv_α : α * ((36 + 5 * ε) / 6) = 1 := by
    simp only [α]
    field_simp
  have hM_mul : M ≤ g * C * (6 * R) ^ (1 + δ) * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by
    have h1 : M ≤ g * (C * (6 * M ^ ((5 : ℝ) / 6) * R) ^ (1 + δ)) := by
      have h' := (div_le_iff₀ hg).mp hineq
      linarith [mul_comm (C * (6 * M ^ ((5 : ℝ) / 6) * R) ^ (1 + δ)) g]
    have hsplit : (6 * M ^ ((5 : ℝ) / 6) * R) ^ (1 + δ) =
        (6 * R) ^ (1 + δ) * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by
      have hre : 6 * M ^ ((5 : ℝ) / 6) * R = (6 * R) * M ^ ((5 : ℝ) / 6) := by ring
      rw [hre, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le]
    calc M ≤ g * (C * (6 * M ^ ((5 : ℝ) / 6) * R) ^ (1 + δ)) := h1
      _ = g * C * (6 * R) ^ (1 + δ) * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by
        rw [hsplit]; ring
  have hM_split : M = M ^ α * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by
    rw [← Real.rpow_add hM, add_comm, hexp_sum, Real.rpow_one]
  have hMα : M ^ α ≤ g * C * (6 * R) ^ (1 + δ) := by
    have hpos_pow : 0 < M ^ ((5 : ℝ) / 6 * (1 + δ)) := Real.rpow_pos_of_pos hM _
    conv_lhs at hM_mul => rw [hM_split]
    exact le_of_mul_le_mul_right hM_mul hpos_pow
  have hrhs := Real.rpow_le_rpow (by positivity) hMα (show 0 ≤ (36 + 5 * ε) / 6 by positivity)
  rw [← Real.rpow_mul hM.le, hinv_α, Real.rpow_one] at hrhs
  have hrew : (g * C * (6 * R) ^ (1 + δ)) ^ ((36 + 5 * ε) / 6) =
      C ^ ((36 + 5 * ε) / 6) * g ^ ((36 + 5 * ε) / 6) * (6 * R) ^ (6 + ε) := by
    have h6R_nonneg : 0 ≤ (6 * R) ^ (1 + δ) := Real.rpow_nonneg (by positivity) _
    rw [Real.mul_rpow (mul_nonneg hg.le hC.le) h6R_nonneg,
      Real.mul_rpow hg.le hC.le, ← Real.rpow_mul (by positivity), hexp_ratio]
    ring
  exact hrhs.trans_eq hrew

end SignedABCAndAlgebra

/-! ## Part 2: Effective Semistable, Modified, and Minimal-Conductor Szpiro over `ℚ` -/

section IntegerSzpiro

/-- The common factor `g = gcd(|c₄|^3, |c₆|^2)` of an integral Weierstrass curve. -/
def c₄₆Gcd (W : WeierstrassCurve ℤ) : ℕ :=
  Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2)

/-- Minimality at a prime `p`: `¬ (p^4 ∣ c₄ ∧ p^6 ∣ c₆)`. -/
def IsMinimalAt (W : WeierstrassCurve ℤ) (p : ℕ) : Prop :=
  ¬ (p ^ 4 ∣ W.c₄.natAbs ∧ p ^ 6 ∣ W.c₆.natAbs)

/-- The `{2, 3}`-primary part of `c₄₆Gcd W`. -/
def gcdTwoThreePart (W : WeierstrassCurve ℤ) : ℕ :=
  2 ^ ((c₄₆Gcd W).factorization 2) * 3 ^ ((c₄₆Gcd W).factorization 3)

/-- The `p ≥ 5` conductor of an integral Weierstrass curve `W` (squarefree at multiplicative
primes `p ∤ gcd(|c₄|^3, |c₆|^2)` and `p^2` at additive primes `p ∣ gcd(|c₄|^3, |c₆|^2)`). -/
def minimalConductor (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ p ∈ W.Δ.natAbs.primeFactors.filter (5 ≤ ·), if p ∣ c₄₆Gcd W then p ^ 2 else p

lemma minimalConductor_pos (W : WeierstrassCurve ℤ) : 0 < minimalConductor W := by
  unfold minimalConductor
  apply Finset.prod_pos
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs
  · exact pow_pos hp'.pos 2
  · exact hp'.pos

lemma gcdTwoThreePart_pos (W : WeierstrassCurve ℤ) : 0 < gcdTwoThreePart W := by
  unfold gcdTwoThreePart
  positivity

private lemma prime_dvd_1728_dvd_six {p : ℕ} (hp : p.Prime) (h : p ∣ 1728) : p ∣ 6 := by
  have h1728 : 1728 = 2 ^ 6 * 3 ^ 3 := by norm_num
  rw [h1728] at h
  rcases hp.dvd_mul.mp h with h2 | h3
  · have := hp.dvd_of_dvd_pow h2
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    subst this; decide
  · have := hp.dvd_of_dvd_pow h3
    have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
    subst this; decide

private lemma c₄₆Gcd_dvd_1728_mul_Δ (W : WeierstrassCurve ℤ) :
    c₄₆Gcd W ∣ 1728 * W.Δ.natAbs := by
  unfold c₄₆Gcd
  have hc4 : ((Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) : ℕ) : ℤ) ∣ W.c₄ ^ 3 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]
    exact Nat.gcd_dvd_left _ _
  have hc6 : ((Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) : ℕ) : ℤ) ∣ W.c₆ ^ 2 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]
    exact Nat.gcd_dvd_right _ _
  have hΔz : ((Nat.gcd (W.c₄.natAbs ^ 3) (W.c₆.natAbs ^ 2) : ℕ) : ℤ) ∣ 1728 * W.Δ := by
    rw [W.c_relation]
    exact dvd_sub hc4 hc6
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul] at hΔz
  simpa using hΔz

private lemma c₄_natAbs_mul_c₆_natAbs_le_rpow {M c₄ c₆ : ℕ} (hM : 0 < M)
    (h1 : c₄ ^ 3 ≤ M) (h2 : c₆ ^ 2 ≤ M) :
    (c₄ : ℝ) * (c₆ : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 6) := by
  have hc4_r : (c₄ : ℝ) ^ (3 : ℝ) ≤ (M : ℝ) := by
    have : (c₄ : ℝ) ^ 3 ≤ (M : ℝ) := by exact_mod_cast h1
    simpa using this
  have hc6_r : (c₆ : ℝ) ^ (2 : ℝ) ≤ (M : ℝ) := by
    have : (c₆ : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast h2
    simpa using this
  have h4 : (c₄ : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := by
    have := Real.rpow_le_rpow (by positivity) hc4_r (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (Nat.cast_nonneg c₄)] at this
    simpa using this
  have h6 : (c₆ : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
    have := Real.rpow_le_rpow (by positivity) hc6_r (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (Nat.cast_nonneg c₆)] at this
    simpa using this
  calc (c₄ : ℝ) * (c₆ : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
    _ = (M : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add (by exact_mod_cast hM)]
        norm_num

private lemma c₄₆Gcd_pos_of_ne (W : WeierstrassCurve ℤ) (hc4 : W.c₄ ≠ 0) (_hc6 : W.c₆ ≠ 0) :
    0 < c₄₆Gcd W := by
  unfold c₄₆Gcd
  exact Nat.gcd_pos_of_pos_left _ (pow_pos (Int.natAbs_pos.mpr hc4) 3)

private lemma radical_c₄₆_div_bound (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    let g := c₄₆Gcd W
    let M := max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs))
    let x' := W.c₄ ^ 3 / (g : ℤ)
    let y' := -(W.c₆ ^ 2) / (g : ℤ)
    let z' := (1728 * W.Δ) / (g : ℤ)
    (M : ℝ) / (g : ℝ) = (max x'.natAbs (max y'.natAbs z'.natAbs) : ℝ) ∧
    x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x' + y' = z' ∧ Nat.Coprime x'.natAbs y'.natAbs ∧
    x'.natAbs ∣ W.c₄.natAbs ^ 3 ∧ y'.natAbs ∣ W.c₆.natAbs ^ 2 ∧
    z'.natAbs ∣ 1728 * W.Δ.natAbs := by
  intro g M x' y' z'
  have hg_pos : 0 < g := c₄₆Gcd_pos_of_ne W hc4 hc6
  have hg_z : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  have hgx_nat : g ∣ W.c₄.natAbs ^ 3 := Nat.gcd_dvd_left _ _
  have hgy_nat : g ∣ W.c₆.natAbs ^ 2 := Nat.gcd_dvd_right _ _
  have hgz_nat : g ∣ 1728 * W.Δ.natAbs := c₄₆Gcd_dvd_1728_mul_Δ W
  have hgx : (g : ℤ) ∣ W.c₄ ^ 3 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]; exact hgx_nat
  have hgy : (g : ℤ) ∣ -(W.c₆ ^ 2) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_pow]; exact hgy_nat
  have hgz : (g : ℤ) ∣ 1728 * W.Δ := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul]; exact hgz_nat
  have hx_mul : (g : ℤ) * x' = W.c₄ ^ 3 := Int.mul_ediv_cancel' hgx
  have hy_mul : (g : ℤ) * y' = -(W.c₆ ^ 2) := Int.mul_ediv_cancel' hgy
  have hz_mul : (g : ℤ) * z' = 1728 * W.Δ := Int.mul_ediv_cancel' hgz
  have hx'_abs : x'.natAbs = W.c₄.natAbs ^ 3 / g := by
    have h1 : g * x'.natAbs = W.c₄.natAbs ^ 3 := by
      have := congr_arg Int.natAbs hx_mul
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact (Nat.eq_div_of_mul_eq_right hg_pos.ne' h1).symm ▸ rfl
  have hy'_abs : y'.natAbs = W.c₆.natAbs ^ 2 / g := by
    have h1 : g * y'.natAbs = W.c₆.natAbs ^ 2 := by
      have := congr_arg Int.natAbs hy_mul
      simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using this
    exact (Nat.eq_div_of_mul_eq_right hg_pos.ne' h1).symm ▸ rfl
  have hz'_abs : z'.natAbs = 1728 * W.Δ.natAbs / g := by
    have h1 : g * z'.natAbs = 1728 * W.Δ.natAbs := by
      have := congr_arg Int.natAbs hz_mul
      simpa [Int.natAbs_mul] using this
    exact (Nat.eq_div_of_mul_eq_right hg_pos.ne' h1).symm ▸ rfl
  have hx'0 : x' ≠ 0 := fun h => by
    rw [h, mul_zero] at hx_mul
    exact (pow_ne_zero 3 hc4) hx_mul.symm
  have hy'0 : y' ≠ 0 := fun h => by
    rw [h, mul_zero] at hy_mul
    exact (neg_ne_zero.mpr (pow_ne_zero 2 hc6)) hy_mul.symm
  have hz'0 : z' ≠ 0 := fun h => by
    rw [h, mul_zero] at hz_mul
    exact (mul_ne_zero (by norm_num) hΔ) hz_mul.symm
  have hsum : x' + y' = z' := by
    apply mul_left_cancel₀ hg_z
    rw [mul_add, hx_mul, hy_mul, hz_mul, ← sub_eq_add_neg, W.c_relation]
  have hcop : Nat.Coprime x'.natAbs y'.natAbs := by
    rw [hx'_abs, hy'_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hM_eq : M = g * max x'.natAbs (max y'.natAbs z'.natAbs) := by
    have h1 : W.c₄.natAbs ^ 3 = g * x'.natAbs := (Nat.mul_div_cancel' hgx_nat).symm.trans
      (by rw [hx'_abs])
    have h2 : W.c₆.natAbs ^ 2 = g * y'.natAbs := (Nat.mul_div_cancel' hgy_nat).symm.trans
      (by rw [hy'_abs])
    have h3 : 1728 * W.Δ.natAbs = g * z'.natAbs := (Nat.mul_div_cancel' hgz_nat).symm.trans
      (by rw [hz'_abs])
    dsimp only [M]
    rw [h1, h2, h3, ← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left]
  have hM_div : (M : ℝ) / (g : ℝ) = (max x'.natAbs (max y'.natAbs z'.natAbs) : ℝ) := by
    rw [hM_eq, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
    simp only [Nat.cast_max]
  refine ⟨hM_div, hx'0, hy'0, hz'0, hsum, hcop, ?_, ?_, ?_⟩
  · rw [hx'_abs]; exact Nat.div_dvd_of_dvd hgx_nat
  · rw [hy'_abs]; exact Nat.div_dvd_of_dvd hgy_nat
  · rw [hz'_abs]; exact Nat.div_dvd_of_dvd hgz_nat

/-- **Effective Modified Szpiro's Conjecture over `ℚ`** for every integral Weierstrass curve
`W : WeierstrassCurve ℤ` with `W.Δ ≠ 0`:
$$\max(|c_4|^3, |c_6|^2, 1728 |\Delta|) \le \mathrm{modifiedSzpiroConst}(\varepsilon) \cdot (g \cdot \mathrm{rad}(|\Delta|))^{6 + \varepsilon},$$
where `g = gcd(|c₄|^3, |c₆|^2)`. -/
theorem effective_modified_szpiro (hABC : OAI.ExplicitABCBound)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ) ≤
      modifiedSzpiroConst ε * ((c₄₆Gcd W : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) := by
  set g := c₄₆Gcd W
  set M := max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs))
  have hrad_pos : (1 : ℝ) ≤ (radical W.Δ.natAbs : ℝ) := by
    exact_mod_cast radical_pos W.Δ.natAbs
  by_cases hc4 : W.c₄ = 0
  · have hcrel : 1728 * W.Δ = -(W.c₆ ^ 2) := by simpa [hc4] using W.c_relation
    have h6eq : W.c₆.natAbs ^ 2 = 1728 * W.Δ.natAbs := by
      have := congr_arg Int.natAbs hcrel
      simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using this.symm
    have hg_eq : g = 1728 * W.Δ.natAbs := by simp [g, c₄₆Gcd, hc4, h6eq]
    have hM_eq : M = g := by simp [M, hc4, h6eq, hg_eq]
    have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by
      have : 0 < g := by rw [hg_eq]; exact mul_pos (by decide) (Int.natAbs_pos.mpr hΔ)
      exact_mod_cast this
    have hM_le : (M : ℝ) ≤ (g : ℝ) ^ (6 + ε) := by
      rw [hM_eq]
      calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (g : ℝ) ^ (6 + ε) := Real.rpow_le_rpow_of_exponent_le hg_ge1 (by linarith)
    calc (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ)
        = (M : ℝ) := by simp [M, Nat.cast_max]
      _ ≤ (g : ℝ) ^ (6 + ε) := hM_le
      _ ≤ (g : ℝ) ^ (6 + ε) * (radical W.Δ.natAbs : ℝ) ^ (6 + ε) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hrad_pos (by linarith))
      _ = ((g : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ modifiedSzpiroConst ε * ((g : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) := by
          have hc : (1 : ℝ) ≤ modifiedSzpiroConst ε :=
            le_trans (by norm_num) (modifiedSzpiroConst_ge_1728 hε)
          exact le_mul_of_one_le_left (by positivity) hc
  · by_cases hc6 : W.c₆ = 0
    · have hcrel : 1728 * W.Δ = W.c₄ ^ 3 := by simpa [hc6] using W.c_relation
      have h4eq : W.c₄.natAbs ^ 3 = 1728 * W.Δ.natAbs := by
        have := congr_arg Int.natAbs hcrel
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
      have hg_eq : g = 1728 * W.Δ.natAbs := by simp [g, c₄₆Gcd, hc6, h4eq]
      have hM_eq : M = g := by simp [M, hc6, h4eq, hg_eq]
      have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by
        have : 0 < g := by rw [hg_eq]; exact mul_pos (by decide) (Int.natAbs_pos.mpr hΔ)
        exact_mod_cast this
      have hM_le : (M : ℝ) ≤ (g : ℝ) ^ (6 + ε) := by
        rw [hM_eq]
        calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (g : ℝ) ^ (6 + ε) := Real.rpow_le_rpow_of_exponent_le hg_ge1 (by linarith)
      calc (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ)
          = (M : ℝ) := by simp [M, Nat.cast_max]
        _ ≤ (g : ℝ) ^ (6 + ε) := hM_le
        _ ≤ (g : ℝ) ^ (6 + ε) * (radical W.Δ.natAbs : ℝ) ^ (6 + ε) :=
            le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hrad_pos (by linarith))
        _ = ((g : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ modifiedSzpiroConst ε * ((g : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) := by
            have hc : (1 : ℝ) ≤ modifiedSzpiroConst ε :=
              le_trans (by norm_num) (modifiedSzpiroConst_ge_1728 hε)
            exact le_mul_of_one_le_left (by positivity) hc
    · obtain ⟨hM_div, hx'0, hy'0, hz'0, hsum, hcop, hxdvd, hydvd, hzdvd⟩ :=
        radical_c₄₆_div_bound W hΔ hc4 hc6
      set x' := W.c₄ ^ 3 / (g : ℤ)
      set y' := -(W.c₆ ^ 2) / (g : ℤ)
      set z' := (1728 * W.Δ) / (g : ℤ)
      have habc := signed_abc_nat hABC (szpiroDelta_pos hε) hx'0 hy'0 hz'0 hsum hcop
      have hrad_le : radical (x'.natAbs * y'.natAbs * z'.natAbs) ≤
          6 * W.c₄.natAbs * W.c₆.natAbs * radical W.Δ.natAbs := by
        apply radical_le_of_prime_dvd
        · exact mul_pos (mul_pos (mul_pos (by decide) (Int.natAbs_pos.mpr hc4))
            (Int.natAbs_pos.mpr hc6)) (radical_pos W.Δ.natAbs)
        · intro p hp hpdvd
          rcases hp.dvd_mul.mp hpdvd with hxy | hz
          · rcases hp.dvd_mul.mp hxy with hx | hy
            · have hp4 : p ∣ W.c₄.natAbs := hp.dvd_of_dvd_pow (hx.trans hxdvd)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp4 6) _) _
            · have hp6 : p ∣ W.c₆.natAbs := hp.dvd_of_dvd_pow (hy.trans hydvd)
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp6 _) _
          · rcases hp.dvd_mul.mp (hz.trans hzdvd) with h1728 | hΔp
            · have h6 := prime_dvd_1728_dvd_six hp h1728
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h6 _) _) _
            · have hprad : p ∣ radical W.Δ.natAbs :=
                Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hΔp, Int.natAbs_ne_zero.mpr hΔ⟩)
              exact dvd_mul_of_dvd_right hprad _
      have hM_pos_nat : 0 < M := lt_of_lt_of_le (mul_pos (by decide) (Int.natAbs_pos.mpr hΔ))
        ((le_max_right _ _).trans (le_max_right _ _))
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos_nat
      have hg_pos : (0 : ℝ) < g := by exact_mod_cast c₄₆Gcd_pos_of_ne W hc4 hc6
      have h1δ : 0 ≤ 1 + szpiroDelta ε := by have := szpiroDelta_pos hε; linarith
      have hprod_le : (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ) ≤
          6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ) := by
        have h1 : (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ) ≤
            6 * (W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ) * (radical W.Δ.natAbs : ℝ) := by
          exact_mod_cast hrad_le
        have h2 : (W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 6) :=
          c₄_natAbs_mul_c₆_natAbs_le_rpow hM_pos_nat (le_max_left _ _)
            ((le_max_left _ _).trans (le_max_right _ _))
        calc (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ)
            ≤ 6 * ((W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ)) * (radical W.Δ.natAbs : ℝ) := by
                linarith [h1]
          _ ≤ 6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ) := by gcongr
      have hineq : (M : ℝ) / (g : ℝ) ≤
          (OAI.cutoff (szpiroDelta ε) : ℝ) *
            (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε) := by
        rw [hM_div]
        calc (max x'.natAbs (max y'.natAbs z'.natAbs) : ℝ)
            ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) *
                (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ) ^ (1 + szpiroDelta ε) := habc
          _ ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) *
                (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε) := by
              gcongr
      have hc_pos : (0 : ℝ) < OAI.cutoff (szpiroDelta ε) := lt_of_lt_of_le zero_lt_one (one_le_cutoff_real _)
      have hfinal := szpiro_rpow_algebra hM_pos hg_pos (by positivity) hc_pos hε hineq
      have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast c₄₆Gcd_pos_of_ne W hc4 hc6
      have hg_exp : (g : ℝ) ^ ((36 + 5 * ε) / 6) ≤ (g : ℝ) ^ (6 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hg_ge1 (by linarith)
      have hrad_split : (6 * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) =
          (6 : ℝ) ^ (6 + ε) * (radical W.Δ.natAbs : ℝ) ^ (6 + ε) :=
        Real.mul_rpow (by norm_num) (by positivity)
      calc (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ)
          = (M : ℝ) := by simp [M, Nat.cast_max]
        _ ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) *
              (g : ℝ) ^ ((36 + 5 * ε) / 6) * (6 * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) := hfinal
        _ ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) *
              (g : ℝ) ^ (6 + ε) * ((6 : ℝ) ^ (6 + ε) * (radical W.Δ.natAbs : ℝ) ^ (6 + ε)) := by
            rw [hrad_split]; gcongr
        _ = modifiedSzpiroConst ε * ((g : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) := by
            unfold modifiedSzpiroConst
            rw [Real.mul_rpow (by positivity) (by positivity)]
            ring

/-- **Effective Semistable Szpiro's Conjecture over `ℚ`**:
For every integral Weierstrass curve `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` and
`Int.gcd W.c₄ W.Δ = 1` (semistable), and every `ε > 0`,
$$\max(|c_4|^3, |c_6|^2, 1728 |\Delta|) \le \mathrm{szpiroConst}(\varepsilon) \cdot \mathrm{rad}(|\Delta|)^{6 + \varepsilon}.$$ -/
theorem effective_semistable_szpiro (hABC : OAI.ExplicitABCBound)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hsemi : Int.gcd W.c₄ W.Δ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ) ≤
      szpiroConst ε * (radical W.Δ.natAbs : ℝ) ^ (6 + ε) := by
  have hcop : Nat.Coprime W.c₄.natAbs W.Δ.natAbs := hsemi
  have hg_dvd_1728 : c₄₆Gcd W ∣ 1728 := by
    have h1 : Nat.Coprime (c₄₆Gcd W) W.Δ.natAbs :=
      (hcop.pow_left 3).coprime_dvd_left (Nat.gcd_dvd_left _ _)
    exact h1.dvd_of_dvd_mul_right (c₄₆Gcd_dvd_1728_mul_Δ W)
  have hg_le : (c₄₆Gcd W : ℝ) ≤ 1728 := by
    exact_mod_cast Nat.le_of_dvd (by decide) hg_dvd_1728
  have hmod_nonneg : 0 ≤ modifiedSzpiroConst ε :=
    le_trans (by norm_num) (modifiedSzpiroConst_ge_1728 hε)
  have hmod := effective_modified_szpiro hABC W hΔ hε
  calc (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ)
      ≤ modifiedSzpiroConst ε * ((c₄₆Gcd W : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) := hmod
    _ ≤ modifiedSzpiroConst ε * ((1728 : ℝ) * (radical W.Δ.natAbs : ℝ)) ^ (6 + ε) := by
        gcongr
    _ = szpiroConst ε * (radical W.Δ.natAbs : ℝ) ^ (6 + ε) := by
        unfold szpiroConst
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        ring

/-- Direct discriminant bound from Effective Semistable Szpiro over `ℚ`:
`(|W.Δ| : ℝ) ≤ szpiroConst ε * (radical W.Δ.natAbs : ℝ) ^ (6 + ε)`. -/
theorem effective_semistable_szpiro_Δ (hABC : OAI.ExplicitABCBound)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hsemi : Int.gcd W.c₄ W.Δ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (|(W.Δ : ℝ)|) ≤ szpiroConst ε * (radical W.Δ.natAbs : ℝ) ^ (6 + ε) := by
  have h1 : (|(W.Δ : ℝ)|) ≤ (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ) := by
    have hnat : W.Δ.natAbs ≤ max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) :=
      le_trans (Nat.le_mul_of_pos_left _ (by decide)) ((le_max_right _ _).trans (le_max_right _ _))
    have hcast : (|(W.Δ : ℝ)|) = (W.Δ.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hcast]
    exact_mod_cast hnat
  exact h1.trans (effective_semistable_szpiro hABC W hΔ hsemi hε)

/-- At any prime `p` where `W` is minimal (`¬ (p^4 ∣ c₄ ∧ p^6 ∣ c₆)`), `v_p(gcd(|c₄|^3, |c₆|^2)) ≤ 10`. -/
lemma factorization_c₄₆Gcd_le_ten (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    {p : ℕ} (_hp : p.Prime) (hmin : IsMinimalAt W p) :
    (c₄₆Gcd W).factorization p ≤ 10 := by
  by_cases hc4 : W.c₄ = 0
  · have hc6 : W.c₆ ≠ 0 := by
      intro h0
      have := W.c_relation
      simp [hc4, h0] at this
      exact hΔ this
    have hndvd : ¬ p ^ 6 ∣ W.c₆.natAbs := fun h =>
      hmin ⟨by simp [hc4], h⟩
    have hv6 : W.c₆.natAbs.factorization p ≤ 5 := by
      by_contra! hgt
      exact hndvd ((pow_dvd_pow p (by omega : 6 ≤ W.c₆.natAbs.factorization p)).trans
        (Nat.ordProj_dvd W.c₆.natAbs p))
    have hg_eq : c₄₆Gcd W = W.c₆.natAbs ^ 2 := by simp [c₄₆Gcd, hc4]
    rw [hg_eq, Nat.factorization_pow]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    omega
  · by_cases hc6 : W.c₆ = 0
    · have hndvd : ¬ p ^ 4 ∣ W.c₄.natAbs := fun h =>
        hmin ⟨h, by simp [hc6]⟩
      have hv4 : W.c₄.natAbs.factorization p ≤ 3 := by
        by_contra! hgt
        exact hndvd ((pow_dvd_pow p (by omega : 4 ≤ W.c₄.natAbs.factorization p)).trans
          (Nat.ordProj_dvd W.c₄.natAbs p))
      have hg_eq : c₄₆Gcd W = W.c₄.natAbs ^ 3 := by simp [c₄₆Gcd, hc6]
      rw [hg_eq, Nat.factorization_pow]
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      omega
    · have hle4 : (c₄₆Gcd W).factorization p ≤ 3 * W.c₄.natAbs.factorization p := by
        have h := (Nat.factorization_le_iff_dvd (c₄₆Gcd_pos_of_ne W hc4 hc6).ne'
          (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hc4))).mpr (Nat.gcd_dvd_left _ _) p
        simpa [Nat.factorization_pow] using h
      have hle6 : (c₄₆Gcd W).factorization p ≤ 2 * W.c₆.natAbs.factorization p := by
        have h := (Nat.factorization_le_iff_dvd (c₄₆Gcd_pos_of_ne W hc4 hc6).ne'
          (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc6))).mpr (Nat.gcd_dvd_right _ _) p
        simpa [Nat.factorization_pow] using h
      by_cases h4 : p ^ 4 ∣ W.c₄.natAbs
      · have hndvd : ¬ p ^ 6 ∣ W.c₆.natAbs := fun h6 => hmin ⟨h4, h6⟩
        have hv6 : W.c₆.natAbs.factorization p ≤ 5 := by
          by_contra! hgt
          exact hndvd ((pow_dvd_pow p (by omega : 6 ≤ W.c₆.natAbs.factorization p)).trans
            (Nat.ordProj_dvd W.c₆.natAbs p))
        omega
      · have hv4 : W.c₄.natAbs.factorization p ≤ 3 := by
          by_contra! hgt
          exact h4 ((pow_dvd_pow p (by omega : 4 ≤ W.c₄.natAbs.factorization p)).trans
            (Nat.ordProj_dvd W.c₄.natAbs p))
        omega

private lemma finset_prod_dvd_of_nat_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ} {B : ℕ} (hcop : Set.Pairwise ↑s (fun i j => Nat.Coprime (f i) (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ B) : (∏ i ∈ s, f i) ∣ B := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi => hcop (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm
    exact h1.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self _ _))
      (ih (hcop.mono (Finset.subset_insert _ _)) fun i hi => hdvd i (Finset.mem_insert_of_mem hi))

private lemma prod_factorization_dvd_self (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  have h1 : ∏ p ∈ S, p ^ n.factorization p =
      ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ n.primeFactors)]
    have htriv : ∏ p ∈ S.filter (· ∉ n.primeFactors), p ^ n.factorization p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      have h0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [h0, pow_zero]
    rw [htriv, mul_one]
    exact Finset.prod_congr (by ext p; simp) fun _ _ => rfl
  rw [h1]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

private lemma dvd_of_primeFactors_pow {A B : ℕ} (hA : A ≠ 0)
    (h : ∀ p ∈ A.primeFactors, p ^ A.factorization p ∣ B) : A ∣ B := by
  rw [← Nat.prod_factorization_pow_eq_self hA]
  apply finset_prod_dvd_of_nat_coprime
  · intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq |>.pow _ _
  · exact h

/-- **Effective Minimal-Conductor Szpiro over `ℚ`**:
For any integral Weierstrass curve `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0` that is minimal at
all primes `p ≥ 5` (`∀ p, p.Prime → 5 ≤ p → ¬ (p^4 ∣ c₄ ∧ p^6 ∣ c₆)`), and any `ε > 0`,
$$\max(|c_4|^3, |c_6|^2, 1728 |\Delta|) \le \mathrm{szpiroConductorConst}(\varepsilon) \cdot g_{2,3}^{\frac{36 + 5\varepsilon}{6}} \cdot N_W^{6 + \varepsilon},$$
where `g₂₃ = gcdTwoThreePart W` and `N_W = minimalConductor W` has the exact conjectural exponent `6 + ε`. -/
theorem effective_minimal_conductor_szpiro (hABC : OAI.ExplicitABCBound)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ p : ℕ, p.Prime → 5 ≤ p → IsMinimalAt W p)
    {ε : ℝ} (hε : 0 < ε) :
    (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ) ≤
      szpiroConductorConst ε * (gcdTwoThreePart W : ℝ) ^ ((36 + 5 * ε) / 6) *
        (minimalConductor W : ℝ) ^ (6 + ε) := by
  set g := c₄₆Gcd W
  set M := max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs))
  set g23 := gcdTwoThreePart W
  set N := minimalConductor W
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast minimalConductor_pos W
  have hg23_ge1 : (1 : ℝ) ≤ (g23 : ℝ) := by exact_mod_cast gcdTwoThreePart_pos W
  have h5_dvd_Δ : ∀ {p : ℕ}, p.Prime → 5 ≤ p → p ∣ g → p ∣ W.Δ.natAbs := by
    intro p hp hp5 hpg
    rcases hp.dvd_mul.mp (hpg.trans (c₄₆Gcd_dvd_1728_mul_Δ W)) with h1728 | hΔp
    · exfalso
      have h6 := prime_dvd_1728_dvd_six hp h1728
      have hle := Nat.le_of_dvd (by decide) h6
      rcases (by omega : p = 5 ∨ p = 6) with rfl | rfl
      · norm_num at h6
      · exact absurd hp (by decide)
    · exact hΔp
  by_cases hc4_or_c6 : W.c₄ = 0 ∨ W.c₆ = 0
  · have hg_eq_M : M = g := by
      rcases hc4_or_c6 with hc4 | hc6
      · have hcrel : 1728 * W.Δ = -(W.c₆ ^ 2) := by simpa [hc4] using W.c_relation
        have h6eq : W.c₆.natAbs ^ 2 = 1728 * W.Δ.natAbs := by
          have := congr_arg Int.natAbs hcrel
          simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using this.symm
        simp [M, g, c₄₆Gcd, hc4, h6eq]
      · have hcrel : 1728 * W.Δ = W.c₄ ^ 3 := by simpa [hc6] using W.c_relation
        have h4eq : W.c₄.natAbs ^ 3 = 1728 * W.Δ.natAbs := by
          have := congr_arg Int.natAbs hcrel
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this.symm
        simp [M, g, c₄₆Gcd, hc6, h4eq]
    have hg_pos : 0 < g := by
      rw [← hg_eq_M]
      dsimp only [M]
      exact lt_of_lt_of_le (mul_pos (by decide) (Int.natAbs_pos.mpr hΔ))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hg_dvd : g ∣ g23 * N ^ 5 := by
      apply dvd_of_primeFactors_pow hg_pos.ne'
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors hp
      by_cases hp2 : p = 2
      · subst hp2
        dsimp only [g23, gcdTwoThreePart, g]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
      · by_cases hp3 : p = 3
        · subst hp3
          dsimp only [g23, gcdTwoThreePart, g]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
        · have hp5 : 5 ≤ p := by
            have := hp_prime.two_le
            by_contra! hlt
            have hp4 : p = 4 := by omega
            subst hp4
            exact absurd hp_prime (by decide)
          have hten : g.factorization p ≤ 10 := factorization_c₄₆Gcd_le_ten W hΔ hp_prime (hmin p hp_prime hp5)
          have hpΔ : p ∣ W.Δ.natAbs := h5_dvd_Δ hp_prime hp5 hpg
          have hp_mem : p ∈ W.Δ.natAbs.primeFactors.filter (5 ≤ ·) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpΔ, Int.natAbs_ne_zero.mpr hΔ⟩, hp5⟩
          have hp2_N : p ^ 2 ∣ N := by
            have h1 := Finset.dvd_prod_of_mem (fun q => if q ∣ g then q ^ 2 else q) hp_mem
            simpa [N, minimalConductor, hpg] using h1
          have hp10 : p ^ g.factorization p ∣ p ^ 10 := pow_dvd_pow p hten
          have hp10' : p ^ 10 ∣ N ^ 5 := by
            simpa [← pow_mul] using pow_dvd_pow_of_dvd hp2_N 5
          exact dvd_mul_of_dvd_right (hp10.trans hp10') _
    have hM_le : (M : ℝ) ≤ (g23 : ℝ) * (N : ℝ) ^ (5 : ℝ) := by
      rw [hg_eq_M]
      have hnat : g ≤ g23 * N ^ 5 := Nat.le_of_dvd (mul_pos (gcdTwoThreePart_pos W) (pow_pos (minimalConductor_pos W) 5)) hg_dvd
      exact_mod_cast hnat
    have hg23_pow : (g23 : ℝ) ≤ (g23 : ℝ) ^ ((36 + 5 * ε) / 6) := by
      calc (g23 : ℝ) = (g23 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (g23 : ℝ) ^ ((36 + 5 * ε) / 6) := Real.rpow_le_rpow_of_exponent_le hg23_ge1 (by linarith)
    have hN_pow : (N : ℝ) ^ (5 : ℝ) ≤ (N : ℝ) ^ (6 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hc_ge1 : (1 : ℝ) ≤ szpiroConductorConst ε :=
      le_trans (by norm_num) (szpiroConductorConst_ge_1728 hε)
    calc (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ)
        = (M : ℝ) := by simp [M, Nat.cast_max]
      _ ≤ (g23 : ℝ) * (N : ℝ) ^ (5 : ℝ) := hM_le
      _ ≤ 1 * (g23 : ℝ) ^ ((36 + 5 * ε) / 6) * (N : ℝ) ^ (6 + ε) := by
          rw [one_mul]; exact mul_le_mul hg23_pow hN_pow (by positivity) (by positivity)
      _ ≤ szpiroConductorConst ε * (g23 : ℝ) ^ ((36 + 5 * ε) / 6) * (N : ℝ) ^ (6 + ε) := by
          gcongr
  · push Not at hc4_or_c6
    obtain ⟨hc4, hc6⟩ := hc4_or_c6
    obtain ⟨hM_div, hx'0, hy'0, hz'0, hsum, hcop, hxdvd, hydvd, hzdvd⟩ :=
      radical_c₄₆_div_bound W hΔ hc4 hc6
    set x' := W.c₄ ^ 3 / (g : ℤ)
    set y' := -(W.c₆ ^ 2) / (g : ℤ)
    set z' := (1728 * W.Δ) / (g : ℤ)
    have habc := signed_abc_nat hABC (szpiroDelta_pos hε) hx'0 hy'0 hz'0 hsum hcop
    set d4 : ℕ := ∏ p ∈ g.primeFactors, p ^ W.c₄.natAbs.factorization p
    set d6 : ℕ := ∏ p ∈ g.primeFactors, p ^ W.c₆.natAbs.factorization p
    set radAdd : ℕ := ∏ p ∈ g.primeFactors.filter (5 ≤ ·), p
    have hd4_dvd : d4 ∣ W.c₄.natAbs := prod_factorization_dvd_self _ (Int.natAbs_ne_zero.mpr hc4)
    have hd6_dvd : d6 ∣ W.c₆.natAbs := prod_factorization_dvd_self _ (Int.natAbs_ne_zero.mpr hc6)
    have hd4_pos : 0 < d4 := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hd6_pos : 0 < d6 := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hradAdd_pos : 0 < radAdd := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hrad_le : radical (x'.natAbs * y'.natAbs * z'.natAbs) ≤
        6 * (W.c₄.natAbs / d4) * (W.c₆.natAbs / d6) * radical W.Δ.natAbs := by
      apply radical_le_of_prime_dvd
      · exact mul_pos (mul_pos (mul_pos (by decide) (Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hc4) hd4_dvd) hd4_pos))
          (Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hc6) hd6_dvd) hd6_pos)) (radical_pos W.Δ.natAbs)
      · intro p hp hpdvd
        have h6rad : p ∣ g → p ∣ 6 * radical W.Δ.natAbs := by
          intro hpg
          rcases hp.dvd_mul.mp (hpg.trans (c₄₆Gcd_dvd_1728_mul_Δ W)) with h1728 | hΔp
          · exact dvd_mul_of_dvd_left (prime_dvd_1728_dvd_six hp h1728) _
          · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
              (Nat.mem_primeFactors.mpr ⟨hp, hΔp, Int.natAbs_ne_zero.mpr hΔ⟩)) _
        have hp_not_dvd_of : ∀ n : ℕ, n ≠ 0 → p ∉ g.primeFactors →
            ¬ p ∣ ∏ q ∈ g.primeFactors, q ^ n.factorization q := by
          intro n _ hnot
          have hcop_prod : Nat.Coprime p (∏ q ∈ g.primeFactors, q ^ n.factorization q) := by
            apply Nat.Coprime.prod_right
            intro q hq
            have hq' := Nat.prime_of_mem_primeFactors hq
            have hpq : p ≠ q := fun h => hnot (h ▸ hq)
            exact ((Nat.coprime_primes hp hq').mpr hpq).pow_right _
          exact hp.coprime_iff_not_dvd.mp hcop_prod
        rcases hp.dvd_mul.mp hpdvd with hxy | hz
        · rcases hp.dvd_mul.mp hxy with hx | hy
          · by_cases hpg : p ∣ g
            · rcases hp.dvd_mul.mp (h6rad hpg) with h6 | hrad
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h6 _) _) _
              · exact dvd_mul_of_dvd_right hrad _
            · have hpnot : p ∉ g.primeFactors := fun hm => hpg (Nat.dvd_of_mem_primeFactors hm)
              have hnd4 : ¬ p ∣ d4 := hp_not_dvd_of _ (Int.natAbs_ne_zero.mpr hc4) hpnot
              have hp4 : p ∣ W.c₄.natAbs := hp.dvd_of_dvd_pow (hx.trans hxdvd)
              have hp4' : p ∣ W.c₄.natAbs / d4 := by
                have hcop_pd4 : Nat.Coprime p d4 := hp.coprime_iff_not_dvd.mpr hnd4
                rw [← Nat.mul_div_cancel' hd4_dvd] at hp4
                exact hcop_pd4.dvd_of_dvd_mul_left hp4
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp4' 6) _) _
          · by_cases hpg : p ∣ g
            · rcases hp.dvd_mul.mp (h6rad hpg) with h6 | hrad
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h6 _) _) _
              · exact dvd_mul_of_dvd_right hrad _
            · have hpnot : p ∉ g.primeFactors := fun hm => hpg (Nat.dvd_of_mem_primeFactors hm)
              have hnd6 : ¬ p ∣ d6 := hp_not_dvd_of _ (Int.natAbs_ne_zero.mpr hc6) hpnot
              have hp6 : p ∣ W.c₆.natAbs := hp.dvd_of_dvd_pow (hy.trans hydvd)
              have hp6' : p ∣ W.c₆.natAbs / d6 := by
                have hcop_pd6 : Nat.Coprime p d6 := hp.coprime_iff_not_dvd.mpr hnd6
                rw [← Nat.mul_div_cancel' hd6_dvd] at hp6
                exact hcop_pd6.dvd_of_dvd_mul_left hp6
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp6' _) _
        · rcases hp.dvd_mul.mp (hz.trans hzdvd) with h1728 | hΔp
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (prime_dvd_1728_dvd_six hp h1728) _) _) _
          · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
              (Nat.mem_primeFactors.mpr ⟨hp, hΔp, Int.natAbs_ne_zero.mpr hΔ⟩)) _
    have hg_pos_nat : 0 < g := c₄₆Gcd_pos_of_ne W hc4 hc6
    have hg_dvd_decomp : g ∣ g23 * d4 * d6 * radAdd := by
      apply dvd_of_primeFactors_pow hg_pos_nat.ne'
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      by_cases hp2 : p = 2
      · subst hp2
        dsimp only [g23, gcdTwoThreePart, g]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _
      · by_cases hp3 : p = 3
        · subst hp3
          dsimp only [g23, gcdTwoThreePart, g]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _
        · have hp5 : 5 ≤ p := by
            have := hp_prime.two_le
            by_contra! hlt
            have hp4 : p = 4 := by omega
            subst hp4
            exact absurd hp_prime (by decide)
          have hmin_p := hmin p hp_prime hp5
          have hle4 : g.factorization p ≤ 3 * W.c₄.natAbs.factorization p := by
            have h := (Nat.factorization_le_iff_dvd hg_pos_nat.ne'
              (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hc4))).mpr (Nat.gcd_dvd_left _ _) p
            simpa [Nat.factorization_pow] using h
          have hle6 : g.factorization p ≤ 2 * W.c₆.natAbs.factorization p := by
            have h := (Nat.factorization_le_iff_dvd hg_pos_nat.ne'
              (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc6))).mpr (Nat.gcd_dvd_right _ _) p
            simpa [Nat.factorization_pow] using h
          have hv4_or_hv6 : W.c₄.natAbs.factorization p ≤ 3 ∨ W.c₆.natAbs.factorization p ≤ 5 := by
            by_cases h4 : p ^ 4 ∣ W.c₄.natAbs
            · right
              have hnd6 : ¬ p ^ 6 ∣ W.c₆.natAbs := fun h6 => hmin_p ⟨h4, h6⟩
              by_contra! hgt
              exact hnd6 ((pow_dvd_pow p (by omega : 6 ≤ W.c₆.natAbs.factorization p)).trans
                (Nat.ordProj_dvd W.c₆.natAbs p))
            · left
              by_contra! hgt
              exact h4 ((pow_dvd_pow p (by omega : 4 ≤ W.c₄.natAbs.factorization p)).trans
                (Nat.ordProj_dvd W.c₄.natAbs p))
          have hbound : g.factorization p ≤
              W.c₄.natAbs.factorization p + W.c₆.natAbs.factorization p + 1 := by
            rcases hv4_or_hv6 with hv4 | hv6 <;> omega
          have hd4p : p ^ W.c₄.natAbs.factorization p ∣ d4 := Finset.dvd_prod_of_mem _ hp
          have hd6p : p ^ W.c₆.natAbs.factorization p ∣ d6 := Finset.dvd_prod_of_mem _ hp
          have hradp : p ^ 1 ∣ radAdd := by
            simpa using Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hp, hp5⟩)
          have hmul_dvd : p ^ (W.c₄.natAbs.factorization p + W.c₆.natAbs.factorization p + 1) ∣
              d4 * d6 * radAdd := by
            rw [pow_add, pow_add]
            exact mul_dvd_mul (mul_dvd_mul hd4p hd6p) hradp
          rw [mul_assoc g23 d4, mul_assoc g23 (d4 * d6)]
          exact dvd_mul_of_dvd_right ((pow_dvd_pow p hbound).trans hmul_dvd) _
    have hradAdd_mul_Δ_dvd : radAdd * radical W.Δ.natAbs ∣ 6 * N := by
      have hsplit_Δ : radical W.Δ.natAbs =
          (∏ p ∈ W.Δ.natAbs.primeFactors.filter (5 ≤ ·), p) *
            (∏ p ∈ W.Δ.natAbs.primeFactors.filter (fun p => ¬ (5 ≤ p)), p) := by
        unfold radical
        exact (Finset.prod_filter_mul_prod_filter_not W.Δ.natAbs.primeFactors (5 ≤ ·) id).symm
      have hlt5_dvd_6 : (∏ p ∈ W.Δ.natAbs.primeFactors.filter (fun p => ¬ (5 ≤ p)), p) ∣ 6 := by
        apply finset_prod_dvd_of_nat_coprime
        · intro p hp q hq hpq
          exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mpr hpq
        · intro p hp
          have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hnot5 := (Finset.mem_filter.mp hp).2
          have := hp_prime.two_le
          have h23 : p = 2 ∨ p = 3 := by
            by_contra! hne
            have hp4 : p = 4 := by omega
            subst hp4
            exact absurd hp_prime (by decide)
          rcases h23 with rfl | rfl <;> decide
      have hsub_add : g.primeFactors.filter (5 ≤ ·) ⊆
          (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g) := by
        intro p hp
        obtain ⟨hpg_mem, hp5⟩ := Finset.mem_filter.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hpg_mem
        have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors hpg_mem
        have hpΔ : p ∣ W.Δ.natAbs := h5_dvd_Δ hp_prime hp5 hpg
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hpΔ, Int.natAbs_ne_zero.mpr hΔ⟩, hp5⟩, hpg⟩
      have hge5_dvd_N : radAdd * (∏ p ∈ W.Δ.natAbs.primeFactors.filter (5 ≤ ·), p) ∣ N := by
        have h1 : radAdd ∣ ∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p :=
          Finset.prod_dvd_prod_of_subset _ _ id hsub_add
        have h2 : (∏ p ∈ W.Δ.natAbs.primeFactors.filter (5 ≤ ·), p) =
            (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p) *
              (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (fun p => ¬ p ∣ g), p) :=
          (Finset.prod_filter_mul_prod_filter_not _ (· ∣ g) id).symm
        have hN_eq : N =
            (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p ^ 2) *
              (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (fun p => ¬ p ∣ g), p) := by
          dsimp only [N, minimalConductor]
          rw [← Finset.prod_filter_mul_prod_filter_not (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)) (· ∣ g)]
          congr 1
          · apply Finset.prod_congr rfl
            intro p hp
            have hpg : p ∣ c₄₆Gcd W := (Finset.mem_filter.mp hp).2
            simp only [hpg, ↓reduceIte]
          · apply Finset.prod_congr rfl
            intro p hp
            have hpng : ¬ p ∣ c₄₆Gcd W := (Finset.mem_filter.mp hp).2
            simp only [hpng, ↓reduceIte]
        rw [h2, hN_eq]
        have hsq : (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p) *
            (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p) =
            ∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p ^ 2 := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro p _; ring
        calc radAdd * ((∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p) *
              (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (fun p => ¬ p ∣ g), p))
            ∣ (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p) *
              ((∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p) *
                (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (fun p => ¬ p ∣ g), p)) :=
              mul_dvd_mul_right h1 _
          _ = (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (· ∣ g), p ^ 2) *
                (∏ p ∈ (W.Δ.natAbs.primeFactors.filter (5 ≤ ·)).filter (fun p => ¬ p ∣ g), p) := by
              rw [← mul_assoc, hsq]
      rw [hsplit_Δ, ← mul_assoc, mul_comm (radAdd * _)]
      exact mul_dvd_mul hlt5_dvd_6 hge5_dvd_N
    have hM_pos_nat : 0 < M := lt_of_lt_of_le (mul_pos (by decide) (Int.natAbs_pos.mpr hΔ))
      ((le_max_right _ _).trans (le_max_right _ _))
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_pos_nat
    have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg_pos_nat
    have h1δ : 0 ≤ 1 + szpiroDelta ε := by have := szpiroDelta_pos hε; linarith
    have hprod_div_le : (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ) ≤
        6 * ((M : ℝ) ^ ((5 : ℝ) / 6) / ((d4 : ℝ) * (d6 : ℝ))) * (radical W.Δ.natAbs : ℝ) := by
      have h1 : (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ) ≤
          6 * ((W.c₄.natAbs / d4 : ℕ) : ℝ) * ((W.c₆.natAbs / d6 : ℕ) : ℝ) *
            (radical W.Δ.natAbs : ℝ) := by exact_mod_cast hrad_le
      have hdiv4 : ((W.c₄.natAbs / d4 : ℕ) : ℝ) = (W.c₄.natAbs : ℝ) / (d4 : ℝ) := by
        rw [Nat.cast_div hd4_dvd (Nat.cast_ne_zero.mpr hd4_pos.ne')]
      have hdiv6 : ((W.c₆.natAbs / d6 : ℕ) : ℝ) = (W.c₆.natAbs : ℝ) / (d6 : ℝ) := by
        rw [Nat.cast_div hd6_dvd (Nat.cast_ne_zero.mpr hd6_pos.ne')]
      have h2 : (W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 6) :=
        c₄_natAbs_mul_c₆_natAbs_le_rpow hM_pos_nat (le_max_left _ _)
          ((le_max_left _ _).trans (le_max_right _ _))
      have hd46_pos : (0 : ℝ) < (d4 : ℝ) * (d6 : ℝ) := by positivity
      calc (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ)
          ≤ 6 * ((W.c₄.natAbs : ℝ) / (d4 : ℝ)) * ((W.c₆.natAbs : ℝ) / (d6 : ℝ)) *
              (radical W.Δ.natAbs : ℝ) := by rw [← hdiv4, ← hdiv6]; exact h1
        _ = 6 * (((W.c₄.natAbs : ℝ) * (W.c₆.natAbs : ℝ)) / ((d4 : ℝ) * (d6 : ℝ))) *
              (radical W.Δ.natAbs : ℝ) := by ring
        _ ≤ 6 * ((M : ℝ) ^ ((5 : ℝ) / 6) / ((d4 : ℝ) * (d6 : ℝ))) *
              (radical W.Δ.natAbs : ℝ) := by gcongr
    have hd46_ge1 : (1 : ℝ) ≤ (d4 : ℝ) * (d6 : ℝ) := by exact_mod_cast mul_pos hd4_pos hd6_pos
    have hradAdd_ge1 : (1 : ℝ) ≤ (radAdd : ℝ) := by exact_mod_cast hradAdd_pos
    have hg_le_decomp : (g : ℝ) ≤ (g23 : ℝ) * (d4 : ℝ) * (d6 : ℝ) * (radAdd : ℝ) := by
      exact_mod_cast Nat.le_of_dvd
        (mul_pos (mul_pos (mul_pos (gcdTwoThreePart_pos W) hd4_pos) hd6_pos) hradAdd_pos) hg_dvd_decomp
    have hineq : (M : ℝ) / (g23 : ℝ) ≤
        (OAI.cutoff (szpiroDelta ε) : ℝ) *
          (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * ((radAdd : ℝ) * (radical W.Δ.natAbs : ℝ))) ^ (1 + szpiroDelta ε) := by
      have habc1 : (M : ℝ) / (g : ℝ) ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) *
          (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ) / ((d4 : ℝ) * (d6 : ℝ))) ^ (1 + szpiroDelta ε) := by
        rw [hM_div]
        have hre : 6 * ((M : ℝ) ^ ((5 : ℝ) / 6) / ((d4 : ℝ) * (d6 : ℝ))) * (radical W.Δ.natAbs : ℝ) =
            6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ) / ((d4 : ℝ) * (d6 : ℝ)) := by ring
        calc (max x'.natAbs (max y'.natAbs z'.natAbs) : ℝ)
            ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) *
                (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ) ^ (1 + szpiroDelta ε) := habc
          _ ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) *
                (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ) / ((d4 : ℝ) * (d6 : ℝ))) ^ (1 + szpiroDelta ε) := by
              rw [← hre]; gcongr
      rw [Real.div_rpow (by positivity) (by positivity)] at habc1
      have hd46_pow : (d4 : ℝ) * (d6 : ℝ) ≤ ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε) := by
        calc (d4 : ℝ) * (d6 : ℝ) = ((d4 : ℝ) * (d6 : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε) :=
              Real.rpow_le_rpow_of_exponent_le hd46_ge1 (by have := szpiroDelta_pos hε; linarith)
      have hradAdd_pow : (radAdd : ℝ) ≤ (radAdd : ℝ) ^ (1 + szpiroDelta ε) := by
        calc (radAdd : ℝ) = (radAdd : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (radAdd : ℝ) ^ (1 + szpiroDelta ε) :=
              Real.rpow_le_rpow_of_exponent_le hradAdd_ge1 (by have := szpiroDelta_pos hε; linarith)
      have hmul_d46 : (M : ℝ) * ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε) / (g : ℝ) ≤
          (OAI.cutoff (szpiroDelta ε) : ℝ) *
            (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε) := by
        rw [div_le_iff₀ hg_pos] at habc1 ⊢
        calc (M : ℝ) * ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε)
            ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) *
                ((6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε) /
                  ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε)) *
                (g : ℝ) * ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε) := by gcongr
          _ = (OAI.cutoff (szpiroDelta ε) : ℝ) *
                (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε) * (g : ℝ) := by
              have hne : ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε) ≠ 0 := by positivity
              field_simp
      have hdiv_g : (M : ℝ) / ((g23 : ℝ) * (radAdd : ℝ)) ≤
          (M : ℝ) * ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε) / (g : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hg_pos]
        calc (M : ℝ) * (g : ℝ)
            ≤ (M : ℝ) * ((g23 : ℝ) * (d4 : ℝ) * (d6 : ℝ) * (radAdd : ℝ)) := by gcongr
          _ = (M : ℝ) * ((d4 : ℝ) * (d6 : ℝ)) * ((g23 : ℝ) * (radAdd : ℝ)) := by ring
          _ ≤ (M : ℝ) * ((d4 : ℝ) * (d6 : ℝ)) ^ (1 + szpiroDelta ε) * ((g23 : ℝ) * (radAdd : ℝ)) := by
              gcongr
      have hstep : (M : ℝ) / (g23 : ℝ) ≤ (radAdd : ℝ) *
          ((OAI.cutoff (szpiroDelta ε) : ℝ) *
            (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε)) := by
        have h := hdiv_g.trans hmul_d46
        rw [← div_div, div_le_iff₀ (by positivity)] at h
        linarith [h]
      have hsplit2 : (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * ((radAdd : ℝ) * (radical W.Δ.natAbs : ℝ))) ^ (1 + szpiroDelta ε) =
          (radAdd : ℝ) ^ (1 + szpiroDelta ε) *
            (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε) := by
        have hre : 6 * (M : ℝ) ^ ((5 : ℝ) / 6) * ((radAdd : ℝ) * (radical W.Δ.natAbs : ℝ)) =
            (radAdd : ℝ) * (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) := by ring
        rw [hre, Real.mul_rpow (by positivity) (by positivity)]
      rw [hsplit2]
      calc (M : ℝ) / (g23 : ℝ)
          ≤ (radAdd : ℝ) * ((OAI.cutoff (szpiroDelta ε) : ℝ) *
              (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε)) := hstep
        _ ≤ (radAdd : ℝ) ^ (1 + szpiroDelta ε) * ((OAI.cutoff (szpiroDelta ε) : ℝ) *
              (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε)) := by
            gcongr
        _ = (OAI.cutoff (szpiroDelta ε) : ℝ) *
              ((radAdd : ℝ) ^ (1 + szpiroDelta ε) *
                (6 * (M : ℝ) ^ ((5 : ℝ) / 6) * (radical W.Δ.natAbs : ℝ)) ^ (1 + szpiroDelta ε)) := by ring
    have hc_pos : (0 : ℝ) < OAI.cutoff (szpiroDelta ε) := lt_of_lt_of_le zero_lt_one (one_le_cutoff_real _)
    have hg23_pos : (0 : ℝ) < g23 := by exact_mod_cast gcdTwoThreePart_pos W
    have hrad_pos_real : (0 : ℝ) < (radAdd : ℝ) * (radical W.Δ.natAbs : ℝ) := by
      exact_mod_cast mul_pos hradAdd_pos (radical_pos W.Δ.natAbs)
    have hfinal := szpiro_rpow_algebra hM_pos hg23_pos hrad_pos_real hc_pos hε hineq
    have hrad_le_6N : (radAdd : ℝ) * (radical W.Δ.natAbs : ℝ) ≤ 6 * (N : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (mul_pos (by decide) (minimalConductor_pos W)) hradAdd_mul_Δ_dvd
    have h6_le : 6 * ((radAdd : ℝ) * (radical W.Δ.natAbs : ℝ)) ≤ 36 * (N : ℝ) := by linarith
    calc (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ)
        = (M : ℝ) := by simp [M, Nat.cast_max]
      _ ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) *
            (g23 : ℝ) ^ ((36 + 5 * ε) / 6) *
            (6 * ((radAdd : ℝ) * (radical W.Δ.natAbs : ℝ))) ^ (6 + ε) := hfinal
      _ ≤ (OAI.cutoff (szpiroDelta ε) : ℝ) ^ ((36 + 5 * ε) / 6) *
            (g23 : ℝ) ^ ((36 + 5 * ε) / 6) * (36 * (N : ℝ)) ^ (6 + ε) := by
          gcongr
      _ = szpiroConductorConst ε * (g23 : ℝ) ^ ((36 + 5 * ε) / 6) * (N : ℝ) ^ (6 + ε) := by
          unfold szpiroConductorConst
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          ring

end IntegerSzpiro

/-! ## Part 3: Vojta–Szpiro's Conjecture over Every Number Field `K` -/

section NumberFieldSzpiro

open NumberFieldFLTAndVojta NumberField IsDedekindDomain

private lemma logHeight_deg_triple_zero {K : Type} [Field K] [NumberField K]
    (a : Fin 3 → K) (ha0 : a ≠ 0) (hunit : ∀ i : Fin 3, a i = 0 ∨ a i = 1 ∨ a i = -1) :
    Height.logHeight a = 0 := by
  have hsup (v : AbsoluteValue K ℝ) : (⨆ i : Fin 3, v (a i)) = 1 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, a i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact ha0 (funext h)
    have hi₀_one : v (a i₀) = 1 := by
      rcases hunit i₀ with h0 | h1 | hneg1
      · exact (hi₀ h0).elim
      · rw [h1, map_one]
      · rw [hneg1, v.map_neg, map_one]
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      rcases hunit i with h0 | h1 | hneg1
      · rw [h0, map_zero]; exact zero_le_one
      · rw [h1, map_one]
      · rw [hneg1, v.map_neg, map_one]
    · exact hi₀_one ▸ Finite.le_ciSup_of_le i₀ le_rfl
  rw [Height.logHeight_eq_log_mulHeight, Height.mulHeight_eq ha0]
  simp_rw [hsup]
  simp

private lemma radical_nonneg {K : Type} [Field K] [NumberField K] (a : Fin 3 → K) :
    0 ≤ OAI.radical a := by
  unfold OAI.radical
  apply finsum_nonneg
  intro v
  split_ifs
  · exact le_rfl
  · have hnorm : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
    exact div_nonneg (Real.log_nonneg hnorm) (Nat.cast_nonneg _)

/-- **Vojta–Szpiro's Conjecture over EVERY Number Field `K`** (from `SharpHigherABC` at `n = 2`):
For every number field `K` and `ε > 0`, there exists `C : ℝ` such that for every
non-degenerate Weierstrass curve `W : WeierstrassCurve K` with `W.Δ ≠ 0`, `W.c₄ ≠ 0`, `W.c₆ ≠ 0`,
$$\mathrm{tupleHeight}(c_4^3, -c_6^2, -1728\Delta) \le (1 + \varepsilon)\,\mathrm{radical}(c_4^3, -c_6^2, -1728\Delta) + C.$$ -/
theorem number_field_szpiro (h_abc : OAI.SharpHigherABCStatement)
    (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (W : WeierstrassCurve K), W.Δ ≠ 0 → W.c₄ ≠ 0 → W.c₆ ≠ 0 →
      OAI.tupleHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] ≤
        (1 + ε) * OAI.radical ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] + C := by
  obtain ⟨C, hC⟩ := number_field_abc h_abc K hε
  refine ⟨C, fun W hΔ hc4 hc6 => ?_⟩
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  have ha : W.c₄ ^ 3 ≠ 0 := pow_ne_zero 3 hc4
  have hb : -(W.c₆ ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc6)
  have hc : -(1728 * W.Δ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h1728 hΔ)
  have hsum : W.c₄ ^ 3 + -(W.c₆ ^ 2) + -(1728 * W.Δ) = 0 := by
    linear_combination -W.c_relation
  exact hC (W.c₄ ^ 3) (-(W.c₆ ^ 2)) (-(1728 * W.Δ)) ha hb hc hsum

/-- **Unrestricted Number-Field Szpiro** (including `W.c₄ = 0` and `W.c₆ = 0`):
for every number field `K` and `ε > 0`, there exists `C : ℝ` such that for every
`W : WeierstrassCurve K` with `W.Δ ≠ 0`,
$$\mathrm{tupleHeight}(c_4^3, -c_6^2, -1728\Delta) \le (1 + \varepsilon)\,\mathrm{radical}(c_4^3, -c_6^2, -1728\Delta) + C.$$ -/
theorem number_field_szpiro_all (h_abc : OAI.SharpHigherABCStatement)
    (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (W : WeierstrassCurve K), W.Δ ≠ 0 →
      OAI.tupleHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] ≤
        (1 + ε) * OAI.radical ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] + C := by
  obtain ⟨C, hC⟩ := number_field_szpiro h_abc K hε
  refine ⟨max C 0, fun W hΔ => ?_⟩
  have hrad_nonneg : 0 ≤ (1 + ε) * OAI.radical ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] :=
    mul_nonneg (by linarith) (radical_nonneg _)
  by_cases hc4 : W.c₄ = 0
  · have hc6 : W.c₆ ≠ 0 := by
      intro h0
      have hrel := W.c_relation
      rw [hc4, h0] at hrel
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self,
        mul_eq_zero] at hrel
      rcases hrel with h1728 | h0'
      · exact absurd h1728 (by norm_num)
      · exact hΔ h0'
    have h1728Δ : -(1728 * W.Δ) = W.c₆ ^ 2 := by
      have h := W.c_relation
      rw [hc4] at h
      linear_combination -h
    have hsmul : ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] = (W.c₆ ^ 2) • ![0, (-1 : K), 1] := by
      ext i; fin_cases i <;> simp [hc4, h1728Δ]
    have hht : OAI.tupleHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] = 0 := by
      rw [OAI.tupleHeight, hsmul, Height.logHeight_smul_eq_logHeight _ (pow_ne_zero 2 hc6),
        logHeight_deg_triple_zero _ (by intro h; have := congrFun h 2; simp at this)
          (fun i => by fin_cases i <;> simp), zero_div]
    rw [hht]
    linarith [le_max_right C 0]
  · by_cases hc6 : W.c₆ = 0
    · have h1728Δ : -(1728 * W.Δ) = -(W.c₄ ^ 3) := by
        have := W.c_relation; rw [hc6] at this; linear_combination -this
      have hsmul : ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] = (W.c₄ ^ 3) • ![1, (0 : K), -1] := by
        ext i; fin_cases i <;> simp [hc6, h1728Δ]
      have hht : OAI.tupleHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] = 0 := by
        rw [OAI.tupleHeight, hsmul, Height.logHeight_smul_eq_logHeight _ (pow_ne_zero 3 hc4),
          logHeight_deg_triple_zero _ (by intro h; have := congrFun h 0; simp at this)
            (fun i => by fin_cases i <;> simp), zero_div]
      rw [hht]
      linarith [le_max_right C 0]
    · exact (hC W hΔ hc4 hc6).trans (by linarith [le_max_left C 0])

/-- **Vojta–Szpiro $j$-Invariant Height Bound over Every Number Field `K`**:
For every number field `K` and `ε > 0`, there exists `C : ℝ` such that for EVERY elliptic curve
`W : WeierstrassCurve K` (`[W.IsElliptic]`),
$$\frac{h(j(W))}{[K : \mathbb{Q}]} \le (1 + \varepsilon)\,\mathrm{radical}(c_4^3, -c_6^2, -1728\Delta) + C.$$ -/
theorem number_field_j_invariant_szpiro
    (h_abc : OAI.SharpHigherABCStatement)
    (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (W : WeierstrassCurve K) [W.IsElliptic],
      Height.logHeight₁ W.j / Module.finrank ℚ K ≤
        (1 + ε) * OAI.radical ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] + C := by
  obtain ⟨C₀, hC₀⟩ := number_field_szpiro_all h_abc K hε
  refine ⟨C₀ + Height.logHeight₁ (1728 : K) / Module.finrank ℚ K, fun W _ => ?_⟩
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h1728 : (1728 : K) ≠ 0 := by norm_num
  have hj_eq : W.j = (-1728 : K) * (W.c₄ ^ 3 / -(1728 * W.Δ)) := by
    rw [W.j_eq]
    field_simp
  have hj_le : Height.logHeight₁ W.j ≤
      Height.logHeight₁ (1728 : K) + Height.logHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] := by
    rw [hj_eq]
    have hmul := Height.logHeight₁_mul_le (-1728 : K) (W.c₄ ^ 3 / -(1728 * W.Δ))
    rw [Height.logHeight₁_neg, Height.logHeight₁_div_eq_logHeight] at hmul
    have hcomp : ![W.c₄ ^ 3, -(1728 * W.Δ)] =
        ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] ∘ (![0, 2] : Fin 2 → Fin 3) := by
      ext i; fin_cases i <;> rfl
    have hle := Height.logHeight_comp_le (![0, 2] : Fin 2 → Fin 3)
      ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)]
    rw [← hcomp] at hle
    linarith
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hdiv : Height.logHeight₁ W.j / Module.finrank ℚ K ≤
      Height.logHeight₁ (1728 : K) / Module.finrank ℚ K +
        OAI.tupleHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] := by
    rw [OAI.tupleHeight, ← add_div]
    exact div_le_div_of_nonneg_right hj_le hdeg.le
  linarith [hC₀ W hΔ]

end NumberFieldSzpiro

end TensorConsequences.EffectiveSzpiro
