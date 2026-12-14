module

public import Mathlib
public import EffectiveRoth.ABCInterface
public import EffectiveRoth.Belyi
public import EffectiveRoth.RadicalBound
public import EffectiveRoth.Main

/-!
# The Effective Granville–Langevin Conjecture from Effective `abc`

Assuming OpenAI's Effective `abc` bound (`EffectiveRoth.OAI.ExplicitABCBound`), we prove
the **Effective Granville–Langevin Conjecture**:

For every squarefree homogeneous binary form $F(x, y) \in \mathbb{Z}[x, y]$ of degree
$d \ge 3$ — represented via its dehomogenized squarefree integer polynomial
$f \in \mathbb{Z}[X]$ of degree $d$ (or $d - 1$ when $y \mid F(x, y)$, so
$F(x, y) = y \cdot F_1(x, y)$) via
`homogEval d f x y = ∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ i * y ^ (d - i)` —
and every $\varepsilon > 0$, there is an explicit computable constant
`effectiveGLConst f d ε > 0` such that for all coprime $x, y \in \mathbb{Z}$ with
$F(x, y) \neq 0$,
$$\operatorname{rad}(|F(x, y)|) \ge C_{\mathrm{eff}}(F, \varepsilon) \cdot \max(|x|, |y|)^{d - 2 - \varepsilon}.$$

## Proof Overview

1. Given `f : Polynomial ℤ` with `3 ≤ d`, `f.natDegree = d ∨ f.natDegree = d - 1`, and
   `Squarefree (f.map (Int.castRingHom ℚ))`, invoke `EffectiveRoth.Belyi.belyiPolyQ` to
   obtain a rational Belyi polynomial `P` of degree `N ≥ 2` vanishing on all complex roots
   of `f`.
2. Using `EffectiveRoth.RadicalBound.sqfreePartQ`, form `R_Q = sqfreePartQ P` of degree
   `≤ N + 1` with `P * (1 - P) ∣ R_Q ^ N`. Since `f_Q = f.map ℚ` is squarefree over `ℚ`,
   `f_Q ∣ P` and `f_Q ∣ R_Q`, giving `R_Q = f_Q * G_Q` with `G_Q.natDegree ≤ N + 1 - deg f`.
3. Clearing denominators produces integer polynomials `A, B, R₀, G₀, K_Z` with
   `A + B = C₀`, `C₀ ^ 2 * D_K * R₀ ^ N = D_0 ^ N * A * B * K_Z`, and
   `D_G * R₀ = D_0 * f * G₀`.
4. For coprime `x, y : ℤ` with `F(x, y) ≠ 0`, reduce `y < 0` to `y > 0` via negation,
   handle `y = 0` (`max(|x|, |y|) = 1`) and `A_hom = 0` or `B_hom = 0` via a Cauchy root
   bound, and otherwise apply signed max-`abc` to `A_hom + B_hom = C₀ * y^N` together
   with `gcd_homog_pow_dvd_lc_pow`, a homogeneous lower bound on `max(|A_hom|, C₀ y^N)`,
   and an upper bound on `rad(|A_hom * B_hom * C₀ y^N|)` in terms of
   `rad(|F(x, y)|) * max(|x|, |y|)^(N + 2 - d)`.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.EffectiveGranvilleLangevin

open Polynomial EffectiveRoth EffectiveRoth.Belyi EffectiveRoth.RadicalBound

/-! ## Section 1: Homogenized Binary Form Evaluation -/

/-- Homogenized evaluation of a binary form of degree `d` associated with `f : Polynomial ℤ`:
`homogEval d f x y = ∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ i * y ^ (d - i)`. -/
def homogEval (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), f.coeff i * x ^ i * y ^ (d - i)

lemma homogEval_natCast (d : ℕ) (f : Polynomial ℤ) (x : ℤ) (q : ℕ) :
    homogEval d f x (q : ℤ) = homog f d x q := rfl

lemma homogEval_neg (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    homogEval d f (-x) (-y) = (-1) ^ d * homogEval d f x y := by
  unfold homogEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul y, mul_pow, mul_pow]
  have hpow : (-1 : ℤ) ^ i * (-1 : ℤ) ^ (d - i) = (-1 : ℤ) ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hid]
  calc f.coeff i * ((-1 : ℤ) ^ i * x ^ i) * ((-1 : ℤ) ^ (d - i) * y ^ (d - i))
      = ((-1 : ℤ) ^ i * (-1 : ℤ) ^ (d - i)) * (f.coeff i * x ^ i * y ^ (d - i)) := by ring
    _ = (-1 : ℤ) ^ d * (f.coeff i * x ^ i * y ^ (d - i)) := by rw [hpow]

lemma homogEval_natAbs_neg (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    (homogEval d f (-x) (-y)).natAbs = (homogEval d f x y).natAbs := by
  rw [homogEval_neg, Int.natAbs_mul, Int.natAbs_pow]
  simp

lemma homogEval_eq_mul_of_natDegree_lt {d : ℕ} (f : Polynomial ℤ) (hfd : f.natDegree < d)
    (x y : ℤ) :
    homogEval d f x y = y * homogEval (d - 1) f x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  change homogEval (m + 1) f x y = y * homogEval m f x y
  unfold homogEval
  rw [Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt hfd, zero_mul, zero_mul,
    add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : m + 1 - i = (m - i) + 1 := by omega
  rw [hpow, pow_succ]
  ring

/-! ## Section 2: Signed Max-`abc`, Root Bound, and Homogeneous Bounds -/

/-- Signed `abc` inequality bounding `max(|x|, |y|, z) / gcd(|x|, |y|)` for nonzero `x + y = z`. -/
lemma abc_signed_max_bound (hABC : OAI.ExplicitABCBound) {δ : ℝ} (hδ : 0 < δ)
    {x y : ℤ} {z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : 0 < z) (hsum : x + y = (z : ℤ)) :
    ((max x.natAbs (max y.natAbs z) : ℕ) : ℝ) / ((Nat.gcd x.natAbs y.natAbs : ℕ) : ℝ) ≤
      (OAI.cutoff δ : ℝ) * (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + δ) := by
  set g := Nat.gcd x.natAbs y.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hx)
  have hgx : g ∣ x.natAbs := Nat.gcd_dvd_left _ _
  have hgy : g ∣ y.natAbs := Nat.gcd_dvd_right _ _
  have hgz : g ∣ z := by
    have hx' : (g : ℤ) ∣ x := Int.natCast_dvd.mpr hgx
    have hy' : (g : ℤ) ∣ y := Int.natCast_dvd.mpr hgy
    have := dvd_add hx' hy'
    rw [hsum] at this
    exact Int.natCast_dvd_natCast.mp this
  set a := x.natAbs / g
  set b := y.natAbs / g
  set c := z / g
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hgx) hg_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hy) hgy) hg_pos
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hz hgz) hg_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hga : g * a = x.natAbs := Nat.mul_div_cancel' hgx
  have hgb : g * b = y.natAbs := Nat.mul_div_cancel' hgy
  have hgc : g * c = z := Nat.mul_div_cancel' hgz
  have mul_max_nat : ∀ m u v : ℕ, max (m * u) (m * v) = m * max u v := fun m u v => by
    rcases le_total u v with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left m h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left m h)]
  have hmax_eq : max x.natAbs (max y.natAbs z) = g * max a (max b c) := by
    rw [← hga, ← hgb, ← hgc, mul_max_nat, mul_max_nat]
  have hdiv_eq : ((max x.natAbs (max y.natAbs z) : ℕ) : ℝ) / (g : ℝ) =
      ((max a (max b c) : ℕ) : ℝ) := by
    rw [hmax_eq, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
  rw [hdiv_eq]
  have hrad_le : (radical (a * b * c) : ℝ) ≤ (radical (x.natAbs * y.natAbs * z) : ℝ) := by
    refine Nat.cast_le.mpr (radical_le_of_prime_dvd (radical_pos _) ?_)
    intro ℓ hℓ hdvd
    have hmul : a * b * c ∣ x.natAbs * y.natAbs * z :=
      mul_dvd_mul (mul_dvd_mul (Nat.div_dvd_of_dvd hgx) (Nat.div_dvd_of_dvd hgy))
        (Nat.div_dvd_of_dvd hgz)
    have hℓ_xyz : ℓ ∣ x.natAbs * y.natAbs * z :=
      (Nat.dvd_of_mem_primeFactors (by
        rw [Nat.mem_primeFactors]
        exact ⟨hℓ, hdvd, (mul_pos (mul_pos ha_pos hb_pos) hc_pos).ne'⟩)).trans hmul
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr
      ⟨hℓ, hℓ_xyz, (mul_pos (mul_pos (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)) hz).ne'⟩)
  have hmul_c : (OAI.cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) ≤
      (OAI.cutoff δ : ℝ) * (radical (x.natAbs * y.natAbs * z) : ℝ) ^ (1 + δ) := by
    gcongr
  by_cases hx0 : 0 < x
  · by_cases hy0 : 0 < y
    · have habc : a + b = c := by
        have : g * (a + b) = g * c := by
          rw [mul_add, hga, hgb, hgc]
          zify
          rw [abs_of_pos hx0, abs_of_pos hy0, hsum]
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
      have hmax : max a (max b c) = c := by omega
      rw [hmax]
      exact (hABC δ hδ a b c ha_pos hb_pos habc hcop).trans hmul_c
    · have hy_neg : y < 0 := lt_of_le_of_ne (not_lt.mp hy0) hy
      have hbca : b + c = a := by
        have : g * (b + c) = g * a := by
          rw [mul_add, hgb, hgc, hga]
          zify
          rw [abs_of_pos hx0, abs_of_neg hy_neg]
          linarith
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
      have hcop_bc : Nat.Coprime b c := by
        have : Nat.Coprime b (b + c) := hbca ▸ hcop.symm
        simpa [Nat.coprime_self_add_right] using this
      have hmax : max a (max b c) = a := by omega
      rw [hmax]
      have habc := hABC δ hδ b c a hb_pos hc_pos hbca hcop_bc
      have hcomm : b * c * a = a * b * c := by ring
      rw [hcomm] at habc
      exact habc.trans hmul_c
  · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx0) hx
    have hy0 : 0 < y := by linarith
    have hacb : a + c = b := by
      have : g * (a + c) = g * b := by
        rw [mul_add, hga, hgc, hgb]
        zify
        rw [abs_of_neg hx_neg, abs_of_pos hy0]
        linarith
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    have hcop_ac : Nat.Coprime a c := by
      have : Nat.Coprime a (a + c) := hacb ▸ hcop
      simpa [Nat.coprime_self_add_right] using this
    have hmax : max a (max b c) = b := by omega
    rw [hmax]
    have habc := hABC δ hδ a c b ha_pos hc_pos hacb hcop_ac
    have hcomm : a * c * b = a * b * c := by ring
    rw [hcomm] at habc
    exact habc.trans hmul_c

private lemma natAbs_homog_sum_le (f : Polynomial ℤ) (k : ℕ) (p : ℤ) (q : ℕ) :
    (∑ i ∈ Finset.range k, f.coeff i * p ^ i * (q : ℤ) ^ (k - i)).natAbs ≤
      ∑ i ∈ Finset.range k, (f.coeff i).natAbs * p.natAbs ^ i * q ^ (k - i) := by
  have hZ : (|(∑ i ∈ Finset.range k, f.coeff i * p ^ i * (q : ℤ) ^ (k - i))| : ℤ) ≤
      ((∑ i ∈ Finset.range k, (f.coeff i).natAbs * p.natAbs ^ i * q ^ (k - i) : ℕ) : ℤ) := by
    calc |(∑ i ∈ Finset.range k, f.coeff i * p ^ i * (q : ℤ) ^ (k - i))|
        ≤ ∑ i ∈ Finset.range k, |f.coeff i * p ^ i * (q : ℤ) ^ (k - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ((∑ i ∈ Finset.range k, (f.coeff i).natAbs * p.natAbs ^ i * q ^ (k - i) : ℕ) : ℤ) := by
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [abs_mul, abs_mul, abs_pow, abs_pow, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
            Int.abs_eq_natAbs (q : ℤ), Int.natAbs_natCast]
  rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
  exact hZ

/-- If `homog A N p q = 0` for `N = A.natDegree ≥ 1` and coprime `p, q` (`q > 0`),
then `max |p| q` is bounded explicitly in terms of the coefficients of `A`. -/
lemma homog_root_bound (A : Polynomial ℤ) (hA : A ≠ 0) (hN : 1 ≤ A.natDegree)
    (p : ℤ) {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    (hzero : homog A A.natDegree p q = 0) :
    max p.natAbs q ≤
      A.leadingCoeff.natAbs * (1 + ∑ i ∈ Finset.range A.natDegree, (A.coeff i).natAbs) := by
  set N := A.natDegree
  set S := ∑ i ∈ Finset.range N, (A.coeff i).natAbs
  have hsplit : homog A N p q =
      A.leadingCoeff * p ^ N +
      ∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i) := by
    unfold homog
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
    rfl
  rw [hsplit] at hzero
  have hq_dvd_lc : q ∣ A.leadingCoeff.natAbs := by
    have hdvd_sum : (q : ℤ) ∣ ∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i) := by
      apply Finset.dvd_sum
      intro i hi
      have hid : i < N := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self (q : ℤ) (by omega)) _
    have hdvd_lead : (q : ℤ) ∣ A.leadingCoeff * p ^ N := by
      have : A.leadingCoeff * p ^ N =
          -(∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)) := by linarith
      rw [this]
      exact dvd_neg.mpr hdvd_sum
    have hdvd_nat : q ∣ A.leadingCoeff.natAbs * p.natAbs ^ N := by
      rw [← Int.natAbs_pow, ← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hdvd_lead
    exact (hcop.symm.pow_right N).dvd_of_dvd_mul_right hdvd_nat
  have hlc_pos : 0 < A.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA)
  have hq_le_lc : q ≤ A.leadingCoeff.natAbs := Nat.le_of_dvd hlc_pos hq_dvd_lc
  have hp_le : p.natAbs ≤ q * (1 + S) := by
    by_cases hpq : p.natAbs ≤ q
    · exact hpq.trans (Nat.le_mul_of_pos_right q (by omega))
    push Not at hpq
    have hlead_eq : A.leadingCoeff * p ^ N =
        -(∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)) := by linarith
    have hlead_nat : A.leadingCoeff.natAbs * p.natAbs ^ N =
        (∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)).natAbs := by
      have := congr_arg Int.natAbs hlead_eq
      rwa [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at this
    have hsum_le : (∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)).natAbs ≤
        S * (q * p.natAbs ^ (N - 1)) := by
      calc (∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)).natAbs
          ≤ ∑ i ∈ Finset.range N, (A.coeff i).natAbs * p.natAbs ^ i * q ^ (N - i) :=
            natAbs_homog_sum_le A N p q
        _ ≤ ∑ i ∈ Finset.range N, (A.coeff i).natAbs * (q * p.natAbs ^ (N - 1)) := by
            apply Finset.sum_le_sum
            intro i hi
            have hid : i < N := Finset.mem_range.mp hi
            have hpow : q ^ (N - i) = q * q ^ (N - 1 - i) := by
              rw [← pow_succ', show (N - 1 - i) + 1 = N - i by omega]
            rw [mul_assoc, hpow]
            apply Nat.mul_le_mul_left
            calc p.natAbs ^ i * (q * q ^ (N - 1 - i))
                = q * (p.natAbs ^ i * q ^ (N - 1 - i)) := by ring
              _ ≤ q * (p.natAbs ^ i * p.natAbs ^ (N - 1 - i)) := by
                  gcongr
              _ = q * p.natAbs ^ (N - 1) := by
                  rw [← pow_add, show i + (N - 1 - i) = N - 1 by omega]
        _ = S * (q * p.natAbs ^ (N - 1)) := (Finset.sum_mul ..).symm
    have hpow_N : p.natAbs ^ N = p.natAbs * p.natAbs ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    have h1 : p.natAbs * p.natAbs ^ (N - 1) ≤ S * q * p.natAbs ^ (N - 1) := by
      calc p.natAbs * p.natAbs ^ (N - 1)
          = 1 * p.natAbs ^ N := by rw [one_mul, hpow_N]
        _ ≤ A.leadingCoeff.natAbs * p.natAbs ^ N := Nat.mul_le_mul_right _ hlc_pos
        _ ≤ S * (q * p.natAbs ^ (N - 1)) := hlead_nat ▸ hsum_le
        _ = S * q * p.natAbs ^ (N - 1) := by ring
    have hp_pos : 0 < p.natAbs := lt_trans hq hpq
    have hp_pow_pos : 0 < p.natAbs ^ (N - 1) := pow_pos hp_pos _
    have hp_le_Sq : p.natAbs ≤ S * q := Nat.le_of_mul_le_mul_right h1 hp_pow_pos
    calc p.natAbs ≤ q * S := by rw [mul_comm]; exact hp_le_Sq
      _ ≤ q * (1 + S) := Nat.mul_le_mul_left q (by omega)
  have h1 : p.natAbs ≤ A.leadingCoeff.natAbs * (1 + S) :=
    hp_le.trans (Nat.mul_le_mul_right _ hq_le_lc)
  have h2 : q ≤ A.leadingCoeff.natAbs * (1 + S) :=
    hq_le_lc.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact max_le h1 h2

/-- Upper bound `|homog G dG p q| ≤ (∑ |G_i|) * max(|p|, q) ^ dG`. -/
lemma homog_upper_bound (G : Polynomial ℤ) (dG : ℕ) (p : ℤ) (q : ℕ) :
    (homog G dG p q).natAbs ≤
      (∑ i ∈ Finset.range (dG + 1), (G.coeff i).natAbs) * (max p.natAbs q) ^ dG := by
  unfold homog
  set M := max p.natAbs q
  have htri : (∑ i ∈ Finset.range (dG + 1), G.coeff i * p ^ i * (q : ℤ) ^ (dG - i)).natAbs ≤
      ∑ i ∈ Finset.range (dG + 1), (G.coeff i).natAbs * p.natAbs ^ i * q ^ (dG - i) := by
    have hZ : (|(∑ i ∈ Finset.range (dG + 1), G.coeff i * p ^ i * (q : ℤ) ^ (dG - i))| : ℤ) ≤
        ((∑ i ∈ Finset.range (dG + 1),
          (G.coeff i).natAbs * p.natAbs ^ i * q ^ (dG - i) : ℕ) : ℤ) := by
      calc |(∑ i ∈ Finset.range (dG + 1), G.coeff i * p ^ i * (q : ℤ) ^ (dG - i))|
          ≤ ∑ i ∈ Finset.range (dG + 1), |G.coeff i * p ^ i * (q : ℤ) ^ (dG - i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ((∑ i ∈ Finset.range (dG + 1),
              (G.coeff i).natAbs * p.natAbs ^ i * q ^ (dG - i) : ℕ) : ℤ) := by
            push_cast
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_mul, abs_mul, abs_pow, abs_pow, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
              Int.abs_eq_natAbs (q : ℤ), Int.natAbs_natCast]
    rw [← Int.ofNat_le, ← Int.abs_eq_natAbs]
    exact hZ
  calc (∑ i ∈ Finset.range (dG + 1), G.coeff i * p ^ i * (q : ℤ) ^ (dG - i)).natAbs
      ≤ ∑ i ∈ Finset.range (dG + 1), (G.coeff i).natAbs * p.natAbs ^ i * q ^ (dG - i) := htri
    _ ≤ ∑ i ∈ Finset.range (dG + 1), (G.coeff i).natAbs * M ^ dG := by
        apply Finset.sum_le_sum
        intro i hi
        have hid : i ≤ dG := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc]
        apply Nat.mul_le_mul_left
        calc p.natAbs ^ i * q ^ (dG - i)
            ≤ M ^ i * M ^ (dG - i) := by gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
          _ = M ^ dG := by rw [← pow_add, Nat.add_sub_of_le hid]
    _ = (∑ i ∈ Finset.range (dG + 1), (G.coeff i).natAbs) * M ^ dG := (Finset.sum_mul ..).symm

/-- Explicit lower bound `max(|p|, q)^N ≤ K₁ * max(|homog A N p q|, C₀ * q^N)`. -/
lemma homog_lower_bound (A : Polynomial ℤ) (hA : A ≠ 0) (hN : 1 ≤ A.natDegree)
    {C₀ : ℕ} (hC₀ : 0 < C₀) (p : ℤ) (q : ℕ) :
    let N := A.natDegree
    let S_A := ∑ i ∈ Finset.range N, (A.coeff i).natAbs
    let K₁ := max ((2 * S_A + 1) ^ N) 2
    (max p.natAbs q) ^ N ≤ K₁ * max (homog A N p q).natAbs (C₀ * q ^ N) := by
  intro N S_A K₁
  set R₀ := 2 * S_A + 1
  have hR₀_ge1 : 1 ≤ R₀ := by omega
  by_cases hpq : p.natAbs < R₀ * q
  · have hmax_le : max p.natAbs q ≤ R₀ * q :=
      max_le hpq.le (Nat.le_mul_of_pos_left q hR₀_ge1)
    calc (max p.natAbs q) ^ N
        ≤ (R₀ * q) ^ N := Nat.pow_le_pow_left hmax_le N
      _ = R₀ ^ N * q ^ N := by rw [mul_pow]
      _ ≤ R₀ ^ N * (C₀ * q ^ N) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hC₀)
      _ ≤ K₁ * max (homog A N p q).natAbs (C₀ * q ^ N) :=
          Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  · push Not at hpq
    have hq_le_p : q ≤ p.natAbs := (Nat.le_mul_of_pos_left q hR₀_ge1).trans hpq
    have hmax_eq : max p.natAbs q = p.natAbs := max_eq_left hq_le_p
    rw [hmax_eq]
    have hsplit : homog A N p q =
        A.leadingCoeff * p ^ N +
        ∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i) := by
      unfold homog
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      rfl
    have hlead_le : A.leadingCoeff.natAbs * p.natAbs ^ N ≤
        (homog A N p q).natAbs +
        (∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)).natAbs := by
      have hsub : A.leadingCoeff * p ^ N =
          homog A N p q - ∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i) := by
        linarith [hsplit]
      have h1 := Int.natAbs_sub_le (homog A N p q)
        (∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i))
      rw [← hsub, Int.natAbs_mul, Int.natAbs_pow] at h1
      exact h1
    have hsum_le : (∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)).natAbs ≤
        S_A * (q * p.natAbs ^ (N - 1)) := by
      calc (∑ i ∈ Finset.range N, A.coeff i * p ^ i * (q : ℤ) ^ (N - i)).natAbs
          ≤ ∑ i ∈ Finset.range N, (A.coeff i).natAbs * p.natAbs ^ i * q ^ (N - i) :=
            natAbs_homog_sum_le A N p q
        _ ≤ ∑ i ∈ Finset.range N, (A.coeff i).natAbs * (q * p.natAbs ^ (N - 1)) := by
            apply Finset.sum_le_sum
            intro i hi
            have hid : i < N := Finset.mem_range.mp hi
            have hpow : q ^ (N - i) = q * q ^ (N - 1 - i) := by
              rw [← pow_succ', show (N - 1 - i) + 1 = N - i by omega]
            rw [mul_assoc, hpow]
            apply Nat.mul_le_mul_left
            calc p.natAbs ^ i * (q * q ^ (N - 1 - i))
                = q * (p.natAbs ^ i * q ^ (N - 1 - i)) := by ring
              _ ≤ q * (p.natAbs ^ i * p.natAbs ^ (N - 1 - i)) := by gcongr
              _ = q * p.natAbs ^ (N - 1) := by
                  rw [← pow_add, show i + (N - 1 - i) = N - 1 by omega]
        _ = S_A * (q * p.natAbs ^ (N - 1)) := (Finset.sum_mul ..).symm
    have hlc_pos : 0 < A.leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA)
    have hpow_N : p.natAbs ^ N = p.natAbs * p.natAbs ^ (N - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    have h2S_le : 2 * S_A * (q * p.natAbs ^ (N - 1)) ≤
        A.leadingCoeff.natAbs * p.natAbs ^ N := by
      calc 2 * S_A * (q * p.natAbs ^ (N - 1))
          = (2 * S_A * q) * p.natAbs ^ (N - 1) := by ring
        _ ≤ (R₀ * q) * p.natAbs ^ (N - 1) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ p.natAbs * p.natAbs ^ (N - 1) := Nat.mul_le_mul_right _ hpq
        _ = 1 * p.natAbs ^ N := by rw [one_mul, hpow_N]
        _ ≤ A.leadingCoeff.natAbs * p.natAbs ^ N := Nat.mul_le_mul_right _ hlc_pos
    have h2_le : p.natAbs ^ N ≤ 2 * (homog A N p q).natAbs := by
      have hmul2 : 2 * (A.leadingCoeff.natAbs * p.natAbs ^ N) ≤
          2 * (homog A N p q).natAbs + 2 * (S_A * (q * p.natAbs ^ (N - 1))) := by
        have := Nat.mul_le_mul_left 2 (hlead_le.trans (Nat.add_le_add_left hsum_le _))
        linarith
      have hlc_ge1 : p.natAbs ^ N ≤ A.leadingCoeff.natAbs * p.natAbs ^ N :=
        Nat.le_mul_of_pos_left _ hlc_pos
      linarith
    exact h2_le.trans (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))

/-! ## Section 3: Divisibility from Squarefreeness over `ℚ` -/

/-- If `f_Q : Polynomial ℚ` is squarefree and every complex root of `f_Q` is a root of
`R_Q ≠ 0`, then `f_Q ∣ R_Q` in `ℚ[X]`. -/
lemma dvd_of_squarefree_of_root_imp {f_Q R_Q : Polynomial ℚ}
    (hf : Squarefree f_Q) (hR : R_Q ≠ 0)
    (hroots : ∀ α : ℂ, aeval α f_Q = 0 → aeval α R_Q = 0) :
    f_Q ∣ R_Q := by
  set φ := Rat.castHom ℂ
  have hφ : Function.Injective φ := Rat.cast_injective
  set fc := f_Q.map φ
  set rc := R_Q.map φ
  have hf_ne : f_Q ≠ 0 := hf.ne_zero
  have hfc_ne : fc ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hrc_ne : rc ≠ 0 := Polynomial.map_ne_zero hR
  have hsep : f_Q.Separable := PerfectField.separable_iff_squarefree.mpr hf
  have hnodup : fc.roots.Nodup := Polynomial.nodup_roots (hsep.map (f := φ))
  have hroots_le : fc.roots ≤ rc.roots := by
    rw [Multiset.le_iff_count]
    intro α
    by_cases hα : α ∈ fc.roots
    · rw [Multiset.count_eq_one_of_mem hnodup hα]
      have hfα : aeval α f_Q = 0 := by
        rw [← Polynomial.eval_map_algebraMap]
        exact (Polynomial.mem_roots hfc_ne).mp hα
      have hrα : rc.eval α = 0 := by
        have := hroots α hfα
        rwa [← Polynomial.eval_map_algebraMap] at this
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr ((Polynomial.mem_roots hrc_ne).mpr hrα))
    · simp [Multiset.count_eq_zero.mpr hα]
  have hsplit_fc : fc.Splits := IsAlgClosed.splits fc
  have hsplit_rc : rc.Splits := IsAlgClosed.splits rc
  have hfc_prod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    hsplit_fc.natDegree_eq_card_roots.symm
  have hrc_prod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    hsplit_rc.natDegree_eq_card_roots.symm
  have hC_dvd : C fc.leadingCoeff ∣ C rc.leadingCoeff := by
    refine ⟨C (rc.leadingCoeff / fc.leadingCoeff), ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hfc_ne)]
  have hprod_dvd : (fc.roots.map (fun a => X - C a)).prod ∣
      (rc.roots.map (fun a => X - C a)).prod :=
    Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hroots_le)
  have hfc_dvd : fc ∣ rc := by
    rw [← hfc_prod, ← hrc_prod]
    exact mul_dvd_mul hC_dvd hprod_dvd
  rw [← EuclideanDomain.mod_eq_zero]
  apply Polynomial.map_injective φ hφ
  rw [Polynomial.map_zero, Polynomial.map_mod]
  exact EuclideanDomain.mod_eq_zero.mpr hfc_dvd

/-! ## Section 4: Explicit Granville–Langevin Constant and Main Theorems -/

/-- Explicit positive integer denominator `K_eff` for the Effective Granville–Langevin
Conjecture, so `effectiveGLConst f d ε = (effectiveGLDenom f d ε : ℝ)⁻¹`. -/
def effectiveGLDenom (f : Polynomial ℤ) (d : ℕ) (ε : ℝ) : ℕ :=
  let P := belyiPolyQ f
  let N := P.natDegree
  let C₀ := clearDenomNat P
  let A := clearDenomPoly P
  let B := C (C₀ : ℤ) - A
  let R_Q := sqfreePartQ P
  let D_0 := clearDenomNat R_Q
  let Q_poly := P * (1 - P)
  let K_Q := (R_Q ^ N) / Q_poly
  let D_K := clearDenomNat K_Q
  let f_Q := f.map (Int.castRingHom ℚ)
  let G_Q := R_Q / f_Q
  let G₀ := clearDenomPoly G_Q
  let dG := N + 1 - f.natDegree
  let K_G := max (∑ i ∈ Finset.range (dG + 1), (G₀.coeff i).natAbs) 1
  let S_A := ∑ i ∈ Finset.range N, (A.coeff i).natAbs
  let K₁ := max ((2 * S_A + 1) ^ N) 2
  let S_B := ∑ i ∈ Finset.range N, (B.coeff i).natAbs
  let M_root := max (max (A.leadingCoeff.natAbs * (1 + S_A))
    (B.leadingCoeff.natAbs * (1 + S_B))) 1
  let ε' := min ε (1 / 2)
  let δ := ε' / (2 * (N : ℝ))
  let K_abc := K₁ * C₀ * A.leadingCoeff.natAbs ^ N * OAI.cutoff δ
  let K_rad := C₀ * D_K * D_0 * K_G
  max (max (K_abc * K_rad) (M_root ^ d)) 1

/-- Explicit positive constant `C_eff(f, d, ε) = (effectiveGLDenom f d ε)⁻¹ > 0`. -/
def effectiveGLConst (f : Polynomial ℤ) (d : ℕ) (ε : ℝ) : ℝ :=
  (effectiveGLDenom f d ε : ℝ)⁻¹

lemma one_le_effectiveGLDenom (f : Polynomial ℤ) (d : ℕ) (ε : ℝ) :
    1 ≤ effectiveGLDenom f d ε := by
  unfold effectiveGLDenom
  exact le_max_right _ _

lemma effectiveGLConst_pos (f : Polynomial ℤ) (d : ℕ) (ε : ℝ) :
    0 < effectiveGLConst f d ε := by
  unfold effectiveGLConst
  have h1 : (0 : ℝ) < (effectiveGLDenom f d ε : ℝ) := by
    exact_mod_cast (show 0 < effectiveGLDenom f d ε by
      have := one_le_effectiveGLDenom f d ε; omega)
  exact inv_pos.mpr h1

lemma effectiveGLConst_le_one (f : Polynomial ℤ) (d : ℕ) (ε : ℝ) :
    effectiveGLConst f d ε ≤ 1 := by
  unfold effectiveGLConst
  have h1 : (1 : ℝ) ≤ (effectiveGLDenom f d ε : ℝ) := by
    exact_mod_cast one_le_effectiveGLDenom f d ε
  exact inv_le_one_of_one_le₀ h1

private lemma aeval_int_map_rat' (f : Polynomial ℤ) (z : ℂ) :
    aeval z (f.map (Int.castRingHom ℚ)) = aeval z f := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma aeval_real_to_complex' (f : Polynomial ℤ) (x : ℝ) :
    aeval (x : ℂ) f = ((aeval x f : ℝ) : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma gl_radical_bound
    (f A B R₀ K_Z G₀ : Polynomial ℤ)
    (N k d dG C₀ D_K D_0 D_G K_G : ℕ) (p : ℤ) (q : ℕ)
    (hk : f.natDegree = k) (hdeg : k = d ∨ k = d - 1)
    (hC₀ : 0 < C₀) (hD_K : 0 < D_K) (hD_0 : 0 < D_0) (hq : 0 < q)
    (hF_ne : homogEval d f p (q : ℤ) ≠ 0) (hG_ne : homog G₀ dG p q ≠ 0)
    (hhomog_id : ((C₀ ^ 2 * D_K : ℕ) : ℤ) * (homog R₀ (N + 1) p q) ^ N =
      ((D_0 ^ N : ℕ) : ℤ) * homog A N p q * homog B N p q * homog K_Z (N * (N - 1)) p q)
    (hhomog_RG : (D_G : ℤ) * homog R₀ (N + 1) p q =
      (D_0 : ℤ) * homog f k p q * homog G₀ dG p q)
    (hG_bound : (homog G₀ dG p q).natAbs ≤ K_G * (max p.natAbs q) ^ dG)
    (hdG_eq1 : k = d → dG + 1 = N + 2 - d)
    (hdG_eq2 : k = d - 1 → dG = N + 2 - d) :
    radical ((homog A N p q).natAbs * (homog B N p q).natAbs * (C₀ * q ^ N)) ≤
      (C₀ * D_K * D_0 * K_G) * radical (homogEval d f p (q : ℤ)).natAbs *
        (max p.natAbs q) ^ (N + 2 - d) := by
  set M := max p.natAbs q
  set F_val := (homogEval d f p (q : ℤ)).natAbs
  set F_rad := radical F_val
  have hF_val_pos : 0 < F_val := Int.natAbs_pos.mpr hF_ne
  have hF_rad_pos : 0 < F_rad := radical_pos F_val
  have hG_pos : 0 < (homog G₀ dG p q).natAbs := Int.natAbs_pos.mpr hG_ne
  set tail : ℕ := if k = d then q * (homog G₀ dG p q).natAbs else (homog G₀ dG p q).natAbs
  have htail_pos : 0 < tail := by
    by_cases hkd : k = d
    · simp only [tail, hkd, ↓reduceIte]; exact mul_pos hq hG_pos
    · simp only [tail, hkd, ↓reduceIte]; exact hG_pos
  have htail_le : tail ≤ K_G * M ^ (N + 2 - d) := by
    by_cases hkd : k = d
    · simp only [tail, hkd, ↓reduceIte]
      calc q * (homog G₀ dG p q).natAbs
          ≤ M * (K_G * M ^ dG) := Nat.mul_le_mul (le_max_right _ _) hG_bound
        _ = K_G * M ^ (dG + 1) := by rw [pow_succ]; ring
        _ = K_G * M ^ (N + 2 - d) := by rw [hdG_eq1 hkd]
    · simp only [tail, hkd, ↓reduceIte]
      rw [← hdG_eq2 (hdeg.resolve_left hkd)]
      exact hG_bound
  have hrad_tail : radical ((homog A N p q).natAbs * (homog B N p q).natAbs * (C₀ * q ^ N)) ≤
      C₀ * D_K * D_0 * F_rad * tail := by
    have hrhs_pos : 0 < C₀ * D_K * D_0 * F_rad * tail :=
      mul_pos (mul_pos (mul_pos (mul_pos hC₀ hD_K) hD_0) hF_rad_pos) htail_pos
    apply radical_le_of_prime_dvd hrhs_pos
    intro ℓ hℓ hdvd
    have hℓ_F : ℓ ∣ F_val → ℓ ∣ C₀ * D_K * D_0 * F_rad * tail := fun hF =>
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hℓ, hF, hF_val_pos.ne'⟩)) _) _
    have hℓ_tail : ℓ ∣ tail → ℓ ∣ C₀ * D_K * D_0 * F_rad * tail :=
      fun ht => dvd_mul_of_dvd_right ht _
    have hℓ_q : ℓ ∣ q → ℓ ∣ C₀ * D_K * D_0 * F_rad * tail := by
      intro hq_dvd
      by_cases hkd : k = d
      · apply hℓ_tail; simp only [tail, hkd, ↓reduceIte]; exact dvd_mul_of_dvd_left hq_dvd _
      · apply hℓ_F
        have hk_lt : f.natDegree < d := by omega
        have hmul := homogEval_eq_mul_of_natDegree_lt f hk_lt p (q : ℤ)
        have hnat : F_val = q * (homogEval (d - 1) f p (q : ℤ)).natAbs := by
          have h := congr_arg Int.natAbs hmul
          simpa [F_val, Int.natAbs_mul] using h
        rw [hnat]
        exact dvd_mul_of_dvd_left hq_dvd _
    have hℓ_fk : ℓ ∣ (homog f k p q).natAbs → ℓ ∣ C₀ * D_K * D_0 * F_rad * tail := by
      intro hfk
      apply hℓ_F
      by_cases hkd : k = d
      · have hFeq : F_val = (homog f k p q).natAbs := by simp only [F_val, hkd, homogEval_natCast]
        rwa [hFeq]
      · have hk_eq : k = d - 1 := hdeg.resolve_left hkd
        have hk_lt : f.natDegree < d := by omega
        have hmul := homogEval_eq_mul_of_natDegree_lt f hk_lt p (q : ℤ)
        have hnat : F_val = q * (homog f k p q).natAbs := by
          have h := congr_arg Int.natAbs hmul
          simpa [F_val, hk_eq, homogEval_natCast, Int.natAbs_mul] using h
        rw [hnat]
        exact dvd_mul_of_dvd_right hfk _
    have hℓ_G : ℓ ∣ (homog G₀ dG p q).natAbs → ℓ ∣ C₀ * D_K * D_0 * F_rad * tail := by
      intro hG
      apply hℓ_tail
      by_cases hkd : k = d
      · simp only [tail, hkd, ↓reduceIte]; exact dvd_mul_of_dvd_right hG _
      · simp only [tail, hkd, ↓reduceIte]; exact hG
    rw [hℓ.dvd_mul] at hdvd
    rcases hdvd with hxy | hz'
    · have hdiv_lhs : ℓ ∣ (C₀ ^ 2 * D_K) * (homog R₀ (N + 1) p q).natAbs ^ N := by
        have hnat : (C₀ ^ 2 * D_K) * (homog R₀ (N + 1) p q).natAbs ^ N =
            (D_0 ^ N) * ((homog A N p q).natAbs * (homog B N p q).natAbs) *
              (homog K_Z (N * (N - 1)) p q).natAbs := by
          have h := congr_arg Int.natAbs hhomog_id
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
          linarith [show D_0 ^ N * (homog A N p q).natAbs * (homog B N p q).natAbs *
              (homog K_Z (N * (N - 1)) p q).natAbs =
              D_0 ^ N * ((homog A N p q).natAbs * (homog B N p q).natAbs) *
              (homog K_Z (N * (N - 1)) p q).natAbs by ring]
        rw [hnat]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hxy _) _
      rw [hℓ.dvd_mul] at hdiv_lhs
      rcases hdiv_lhs with hCD | hRpow
      · rw [hℓ.dvd_mul] at hCD
        rcases hCD with hC2 | hDK
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (hℓ.dvd_of_dvd_pow hC2) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hDK _) _) _) _
      · have hR_dvd := hℓ.dvd_of_dvd_pow hRpow
        have hnat_RG : D_G * (homog R₀ (N + 1) p q).natAbs =
            D_0 * (homog f k p q).natAbs * (homog G₀ dG p q).natAbs := by
          have h := congr_arg Int.natAbs hhomog_RG
          simpa [Int.natAbs_mul] using h
        have hdiv_RG : ℓ ∣ D_0 * (homog f k p q).natAbs * (homog G₀ dG p q).natAbs := by
          rw [← hnat_RG]; exact dvd_mul_of_dvd_right hR_dvd _
        rw [hℓ.dvd_mul] at hdiv_RG
        rcases hdiv_RG with hDf | hG
        · rw [hℓ.dvd_mul] at hDf
          rcases hDf with hD0 | hfk
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hD0 _) _) _
          · exact hℓ_fk hfk
        · exact hℓ_G hG
    · rw [hℓ.dvd_mul] at hz'
      rcases hz' with hC0 | hqN
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hC0 _) _) _) _
      · exact hℓ_q (hℓ.dvd_of_dvd_pow hqN)
  calc radical ((homog A N p q).natAbs * (homog B N p q).natAbs * (C₀ * q ^ N))
      ≤ C₀ * D_K * D_0 * F_rad * tail := hrad_tail
    _ ≤ C₀ * D_K * D_0 * F_rad * (K_G * M ^ (N + 2 - d)) := Nat.mul_le_mul_left _ htail_le
    _ = (C₀ * D_K * D_0 * K_G) * F_rad * M ^ (N + 2 - d) := by ring

private lemma gl_exponent_finish {M : ℝ} {N d : ℕ} {K_abc K_rad F_rad ε ε' D : ℝ}
    (hM1 : 1 ≤ M) (hdN : d ≤ N + 1) (hN2 : 2 ≤ N)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ ε)
    (hK_abc : 1 ≤ K_abc) (hK_rad : 0 ≤ K_rad) (hF : 0 ≤ F_rad)
    (hKR_D : K_abc * K_rad ≤ D) (hD_pos : 0 < D)
    (hineq : M ^ N ≤ K_abc * (K_rad * F_rad * M ^ (N + 2 - d)) ^ (1 + ε' / (2 * (N : ℝ)))) :
    D⁻¹ * M ^ ((d : ℝ) - 2 - ε) ≤ F_rad := by
  set δ := ε' / (2 * (N : ℝ))
  have hM_pos : 0 < M := by linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hδ_pos : 0 < δ := div_pos hε'_pos (by positivity)
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hK_abc_pow : K_abc ≤ K_abc ^ (1 + δ) := by
    calc K_abc = K_abc ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ K_abc ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hK_abc (by linarith)
  have hM_N_le : M ^ (N : ℝ) ≤ (K_abc * K_rad) ^ (1 + δ) * F_rad ^ (1 + δ) *
      M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) := by
    have hsplit : (K_rad * F_rad * M ^ (N + 2 - d)) ^ (1 + δ) =
        (K_rad * F_rad) ^ (1 + δ) * M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast M (N + 2 - d), ← Real.rpow_mul hM_pos.le]
    rw [Real.rpow_natCast]
    calc M ^ N ≤ K_abc * ((K_rad * F_rad) ^ (1 + δ) *
            M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ))) := hsplit ▸ hineq
      _ ≤ K_abc ^ (1 + δ) * ((K_rad * F_rad) ^ (1 + δ) *
            M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ))) := by gcongr
      _ = (K_abc * (K_rad * F_rad)) ^ (1 + δ) * M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) := by
            rw [← mul_assoc, ← Real.mul_rpow (by linarith) (by positivity)]
      _ = ((K_abc * K_rad) * F_rad) ^ (1 + δ) * M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) := by
            ring_nf
      _ = (K_abc * K_rad) ^ (1 + δ) * F_rad ^ (1 + δ) *
            M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) := by
            rw [Real.mul_rpow (by positivity) hF]
  have hexp_le : (((N + 2 - d : ℕ) : ℝ) + ((d : ℝ) - 2 - ε')) * (1 + δ) ≤ (N : ℝ) := by
    have hcast_sub : ((N + 2 - d : ℕ) : ℝ) = (N : ℝ) + 2 - (d : ℝ) := by
      have hle : d ≤ N + 2 := by omega
      rw [Nat.cast_sub hle]
      push_cast; ring
    have hsum_eq : ((N + 2 - d : ℕ) : ℝ) + ((d : ℝ) - 2 - ε') = (N : ℝ) - ε' := by
      rw [hcast_sub]; ring
    have hsq : 0 ≤ ε' ^ 2 / (2 * (N : ℝ)) := by positivity
    have hid : ((N : ℝ) - ε') * (1 + ε' / (2 * (N : ℝ))) =
        (N : ℝ) - ε' / 2 - ε' ^ 2 / (2 * (N : ℝ)) := by
      field_simp; ring
    rw [hsum_eq]
    change ((N : ℝ) - ε') * (1 + ε' / (2 * (N : ℝ))) ≤ (N : ℝ)
    linarith
  have hM_split : M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) *
      (M ^ ((d : ℝ) - 2 - ε')) ^ (1 + δ) ≤ M ^ (N : ℝ) := by
    rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_add hM_pos, ← add_mul]
    exact Real.rpow_le_rpow_of_exponent_le hM1 hexp_le
  have hM_cancel : (M ^ ((d : ℝ) - 2 - ε')) ^ (1 + δ) ≤ (K_abc * K_rad * F_rad) ^ (1 + δ) := by
    have hcomb := hM_split.trans hM_N_le
    have hrw : (K_abc * K_rad) ^ (1 + δ) * F_rad ^ (1 + δ) *
        M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) =
        M ^ (((N + 2 - d : ℕ) : ℝ) * (1 + δ)) * (K_abc * K_rad * F_rad) ^ (1 + δ) := by
      rw [Real.mul_rpow (by positivity) hF]; ring
    rw [hrw] at hcomb
    exact le_of_mul_le_mul_left hcomb (Real.rpow_pos_of_pos hM_pos _)
  have hM_eps' : M ^ ((d : ℝ) - 2 - ε') ≤ (K_abc * K_rad) * F_rad :=
    (Real.rpow_le_rpow_iff (by positivity) (by positivity) h1δ_pos).mp hM_cancel
  have hM_exp : M ^ ((d : ℝ) - 2 - ε) ≤ M ^ ((d : ℝ) - 2 - ε') :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc D⁻¹ * M ^ ((d : ℝ) - 2 - ε)
      ≤ D⁻¹ * M ^ ((d : ℝ) - 2 - ε') := by gcongr
    _ ≤ D⁻¹ * ((K_abc * K_rad) * F_rad) := by gcongr
    _ ≤ D⁻¹ * (D * F_rad) := by gcongr
    _ = F_rad := by rw [← mul_assoc, inv_mul_cancel₀ hD_pos.ne', one_mul]

/-- **Effective Granville–Langevin Conjecture** (unified form covering both `f.natDegree = d`
and `f.natDegree = d - 1` when `y ∣ F(x, y)`):

Assuming `OAI.ExplicitABCBound`, for every `d ≥ 3`, every `f : Polynomial ℤ` with
`f.natDegree = d ∨ f.natDegree = d - 1` and `Squarefree (f.map (Int.castRingHom ℚ))`,
and every `ε > 0`, all coprime `x, y : ℤ` with `homogEval d f x y ≠ 0` satisfy:
`effectiveGLConst f d ε * (max x.natAbs y.natAbs : ℝ) ^ ((d : ℝ) - 2 - ε) ≤ (radical (homogEval d f x y).natAbs : ℝ)`. -/
theorem effective_granville_langevin_general
    (hABC : OAI.ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d ∨ f.natDegree = d - 1)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ (x y : ℤ), Nat.Coprime x.natAbs y.natAbs → homogEval d f x y ≠ 0 →
      effectiveGLConst f d ε * (max x.natAbs y.natAbs : ℝ) ^ ((d : ℝ) - 2 - ε) ≤
        (radical (homogEval d f x y).natAbs : ℝ) := by
  intro x y hcop hF_ne
  -- Reduce to `0 < q` via negation symmetry; handle `y = 0` (`max = 1`) directly
  have hpos_case : ∀ (p : ℤ) (q : ℕ), 0 < q → Nat.Coprime p.natAbs q →
      homogEval d f p (q : ℤ) ≠ 0 →
      effectiveGLConst f d ε * ((max p.natAbs q : ℕ) : ℝ) ^ ((d : ℝ) - 2 - ε) ≤
        (radical (homogEval d f p (q : ℤ)).natAbs : ℝ) := by
    intro p q hq_pos hcop_pq hF_pq_ne
    set k := f.natDegree
    have hk2 : 2 ≤ k := by omega
    set P := belyiPolyQ f
    set N := P.natDegree
    set C₀ := clearDenomNat P
    set A := clearDenomPoly P
    set B := C (C₀ : ℤ) - A
    set R_Q := sqfreePartQ P
    set R₀ := clearDenomPoly R_Q
    set D_0 := clearDenomNat R_Q
    set Q_poly := P * (1 - P)
    set K_Q := (R_Q ^ N) / Q_poly
    set D_K := clearDenomNat K_Q
    set K_Z := clearDenomPoly K_Q
    set f_Q := f.map (Int.castRingHom ℚ)
    set G_Q := R_Q / f_Q
    set G₀ := clearDenomPoly G_Q
    set D_G := clearDenomNat G_Q
    set dG := N + 1 - k
    set K_G := max (∑ i ∈ Finset.range (dG + 1), (G₀.coeff i).natAbs) 1
    set S_A := ∑ i ∈ Finset.range N, (A.coeff i).natAbs
    set K₁ := max ((2 * S_A + 1) ^ N) 2
    set S_B := ∑ i ∈ Finset.range N, (B.coeff i).natAbs
    set M_root := max (max (A.leadingCoeff.natAbs * (1 + S_A))
      (B.leadingCoeff.natAbs * (1 + S_B))) 1
    set ε' := min ε (1 / 2)
    set δ := ε' / (2 * (N : ℝ))
    set K_abc := K₁ * C₀ * A.leadingCoeff.natAbs ^ N * OAI.cutoff δ
    set K_rad := C₀ * D_K * D_0 * K_G
    set M := max p.natAbs q
    have hM1 : 1 ≤ M := le_trans hq_pos (le_max_right _ _)
    have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    have hexp_pos : 0 < (d : ℝ) - 2 - ε' := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hM_exp_le : (M : ℝ) ^ ((d : ℝ) - 2 - ε) ≤ (M : ℝ) ^ ((d : ℝ) - 2 - ε') :=
      Real.rpow_le_rpow_of_exponent_le hMR1 (by linarith)
    have hF_rad_pos : (1 : ℝ) ≤ (radical (homogEval d f p (q : ℤ)).natAbs : ℝ) := by
      exact_mod_cast radical_pos (homogEval d f p (q : ℤ)).natAbs
    -- Handle small `M ≤ M_root`
    by_cases hM_small : M ≤ M_root
    · have hM_root1 : (1 : ℝ) ≤ (M_root : ℝ) := by
        exact_mod_cast (le_max_right _ _ : 1 ≤ M_root)
      have hM_le_root : (M : ℝ) ^ ((d : ℝ) - 2 - ε') ≤ (M_root : ℝ) ^ (d : ℝ) := by
        calc (M : ℝ) ^ ((d : ℝ) - 2 - ε')
            ≤ (M_root : ℝ) ^ ((d : ℝ) - 2 - ε') :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM_small) hexp_pos.le
          _ ≤ (M_root : ℝ) ^ (d : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM_root1 (by linarith)
      have hroot_le_denom : (M_root : ℝ) ^ (d : ℝ) ≤ (effectiveGLDenom f d ε : ℝ) := by
        rw [Real.rpow_natCast]
        have hnat : M_root ^ d ≤ effectiveGLDenom f d ε :=
          (le_max_right _ _).trans (le_max_left _ _)
        exact_mod_cast hnat
      have hdenom_pos : (0 : ℝ) < (effectiveGLDenom f d ε : ℝ) := by
        exact_mod_cast (show 0 < effectiveGLDenom f d ε by
          have := one_le_effectiveGLDenom f d ε; omega)
      calc effectiveGLConst f d ε * (M : ℝ) ^ ((d : ℝ) - 2 - ε)
          ≤ effectiveGLConst f d ε * (M : ℝ) ^ ((d : ℝ) - 2 - ε') := by
            gcongr; exact (effectiveGLConst_pos f d ε).le
        _ ≤ (effectiveGLDenom f d ε : ℝ)⁻¹ * (effectiveGLDenom f d ε : ℝ) := by
            unfold effectiveGLConst
            gcongr
            exact hM_le_root.trans hroot_le_denom
        _ = 1 := inv_mul_cancel₀ hdenom_pos.ne'
        _ ≤ (radical (homogEval d f p (q : ℤ)).natAbs : ℝ) := hF_rad_pos
    -- Main case: `M_root < M`
    push Not at hM_small
    have hBelyi := belyiPolyQ_spec f hk2
    dsimp only at hBelyi
    obtain ⟨hN2, hP_root, hP_crit⟩ := hBelyi
    change 2 ≤ N at hN2
    have hC₀_pos : 0 < C₀ := clearDenomNat_pos P
    have hD_K_pos : 0 < D_K := clearDenomNat_pos K_Q
    have hD_0_pos : 0 < D_0 := clearDenomNat_pos R_Q
    have hD_G_pos : 0 < D_G := clearDenomNat_pos G_Q
    have hA_deg : A.natDegree = N := clearDenomPoly_natDegree P
    have hA_ne : A ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hA_deg; omega
    have hB_deg : B.natDegree = N := by
      have hC_lt : (C (C₀ : ℤ)).natDegree < (-A).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_neg, hA_deg]; omega
      rw [show B = C (C₀ : ℤ) + (-A) from sub_eq_add_neg _ _,
        Polynomial.natDegree_add_eq_right_of_natDegree_lt hC_lt, Polynomial.natDegree_neg, hA_deg]
    have hB_ne : B ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hB_deg; omega
    have hB_lc : B.leadingCoeff.natAbs = A.leadingCoeff.natAbs := by
      have hC_lt : (C (C₀ : ℤ)).natDegree < (-A).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_neg, hA_deg]; omega
      rw [show B = C (C₀ : ℤ) + (-A) from sub_eq_add_neg _ _,
        Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hC_lt),
        Polynomial.leadingCoeff_neg, Int.natAbs_neg]
    have hSq := sqfreePartQ_spec hN2 hP_crit
    dsimp only at hSq
    obtain ⟨hRQ_deg, hRQ_ne, hRQ_root, hQdvd⟩ := hSq
    change R_Q.natDegree ≤ N + 1 at hRQ_deg
    change R_Q ≠ 0 at hRQ_ne
    change Q_poly ∣ R_Q ^ N at hQdvd
    have hP_ne : P ≠ 0 := by
      intro h
      have hN0 : N = 0 := by simp [N, h]
      omega
    have hfQ_dvd_P : f_Q ∣ P := by
      apply dvd_of_squarefree_of_root_imp hsq hP_ne
      intro α hα
      apply hP_root α
      rwa [← aeval_int_map_rat']
    have hfQ_dvd_RQ : f_Q ∣ R_Q := by
      apply dvd_of_squarefree_of_root_imp hsq hRQ_ne
      intro α hα
      apply hRQ_root α (hP_root α _)
      rwa [← aeval_int_map_rat']
    have hfQ_deg : f_Q.natDegree = k :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
    have hk_le_N : k ≤ N := by
      have := Polynomial.natDegree_le_of_dvd hfQ_dvd_P hP_ne
      omega
    have hd_le_N1 : d ≤ N + 1 := by omega
    have hR₀_deg : R₀.natDegree ≤ N + 1 := by
      rw [clearDenomPoly_natDegree]; exact hRQ_deg
    have hfQ_ne : f_Q ≠ 0 := hsq.ne_zero
    have hGQ_mul : f_Q * G_Q = R_Q :=
      EuclideanDomain.mul_div_cancel' hfQ_ne hfQ_dvd_RQ
    have hGQ_ne : G_Q ≠ 0 := by
      intro h; rw [h, mul_zero] at hGQ_mul; exact hRQ_ne hGQ_mul.symm
    have hG₀_deg : G₀.natDegree ≤ dG := by
      rw [clearDenomPoly_natDegree]
      have hdeg_eq := congr_arg Polynomial.natDegree hGQ_mul
      rw [Polynomial.natDegree_mul hfQ_ne hGQ_ne, hfQ_deg] at hdeg_eq
      omega
    -- Nonvanishing of `x_abc = homog A N p q` and `y_abc = homog B N p q`
    have hAx_ne : homog A N p q ≠ 0 := by
      intro h0
      have hbound := homog_root_bound A hA_ne (by rw [hA_deg]; omega) p hq_pos hcop_pq
        (by rw [hA_deg]; exact h0)
      rw [hA_deg] at hbound
      have hle1 : A.leadingCoeff.natAbs * (1 + S_A) ≤ M_root :=
        (le_max_left _ _).trans (le_max_left _ _)
      exact absurd hM_small (not_lt.mpr (hbound.trans hle1))
    have hBx_ne : homog B N p q ≠ 0 := by
      intro h0
      have hbound := homog_root_bound B hB_ne (by rw [hB_deg]; omega) p hq_pos hcop_pq
        (by rw [hB_deg]; exact h0)
      rw [hB_deg] at hbound
      have hle2 : B.leadingCoeff.natAbs * (1 + S_B) ≤ M_root :=
        (le_max_right _ _).trans (le_max_left _ _)
      exact absurd hM_small (not_lt.mpr (hbound.trans hle2))
    -- Sum identity `x_abc + y_abc = C₀ * q^N`
    set x_abc := homog A N p q
    set y_abc := homog B N p q
    set z_abc := C₀ * q ^ N
    set g := Nat.gcd x_abc.natAbs y_abc.natAbs
    have hz_pos : 0 < z_abc := mul_pos hC₀_pos (pow_pos hq_pos N)
    have hsum : x_abc + y_abc = (z_abc : ℤ) := by
      show homog A N p q + homog B N p q = ((C₀ * q ^ N : ℕ) : ℤ)
      rw [← homog_add, show A + B = C (C₀ : ℤ) by simp [B], homog_C]
      push_cast; rfl
    -- Bound `g ≤ C₀ * A.leadingCoeff.natAbs ^ N`
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hAx_ne)
    have hlc_pos : 0 < A.leadingCoeff.natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
    have hg_le : g ≤ C₀ * A.leadingCoeff.natAbs ^ N := by
      have hgx : g ∣ x_abc.natAbs := Nat.gcd_dvd_left _ _
      have hgy : g ∣ y_abc.natAbs := Nat.gcd_dvd_right _ _
      have hgz : g ∣ C₀ * q ^ N := by
        have := dvd_add (Int.natCast_dvd.mpr hgx) (Int.natCast_dvd.mpr hgy)
        rw [hsum] at this
        exact Int.natCast_dvd_natCast.mp this
      have hg_dvd_mul_gcd : g ∣ C₀ * Nat.gcd g (q ^ N) := by
        rw [← Nat.gcd_mul_left]
        exact Nat.dvd_gcd (dvd_mul_left g C₀) hgz
      have hgcd_dvd : Nat.gcd g (q ^ N) ∣ A.leadingCoeff.natAbs ^ N := by
        have h1 : Nat.gcd g (q ^ N) ∣ Nat.gcd x_abc.natAbs (q ^ N) :=
          Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hgx) (Nat.gcd_dvd_right _ _)
        have h2 := gcd_homog_pow_dvd_lc_pow A hA_ne (by rw [hA_deg]; omega) p hq_pos hcop_pq
        rw [hA_deg] at h2
        exact h1.trans h2
      exact Nat.le_of_dvd (mul_pos hC₀_pos (pow_pos hlc_pos N))
        (hg_dvd_mul_gcd.trans (mul_dvd_mul_left C₀ hgcd_dvd))
    -- Polynomial divisibility identities homogenized at `(p, q)`
    have hQ_deg : Q_poly.natDegree = 2 * N := Q_natDegree hN2
    have hQ_ne : Q_poly ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hQ_deg; omega
    have hKQ_mul : Q_poly * K_Q = R_Q ^ N :=
      EuclideanDomain.mul_div_cancel' hQ_ne hQdvd
    have hKZ_deg : K_Z.natDegree ≤ N * (N - 1) := by
      rw [clearDenomPoly_natDegree]
      have hdeg_eq := congr_arg Polynomial.natDegree hKQ_mul
      have hKQ_ne : K_Q ≠ 0 := by
        intro h; rw [h, mul_zero] at hKQ_mul
        exact pow_ne_zero N hRQ_ne hKQ_mul.symm
      rw [Polynomial.natDegree_mul hQ_ne hKQ_ne, hQ_deg] at hdeg_eq
      have hRpow_le : (R_Q ^ N).natDegree ≤ N * (N + 1) :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left N hRQ_deg)
      have hmul_id : N * (N + 1) = 2 * N + N * (N - 1) := by
        zify [show 1 ≤ N by omega]; ring
      omega
    have hpoly_id : C ((C₀ ^ 2 * D_K : ℕ) : ℤ) * R₀ ^ N =
        C ((D_0 ^ N : ℕ) : ℤ) * (A * B) * K_Z := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      have hA_map : A.map (Int.castRingHom ℚ) = C (C₀ : ℚ) * P := clearDenomPoly_map P
      have hB_map : B.map (Int.castRingHom ℚ) = C (C₀ : ℚ) * (1 - P) := by
        simp [B, hA_map, mul_sub]
      have hR₀_map : R₀.map (Int.castRingHom ℚ) = C (D_0 : ℚ) * R_Q := clearDenomPoly_map R_Q
      have hKZ_map : K_Z.map (Int.castRingHom ℚ) = C (D_K : ℚ) * K_Q := clearDenomPoly_map K_Q
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom,
        hA_map, hB_map, hR₀_map, hKZ_map]
      push_cast
      rw [mul_pow, ← map_pow, ← hKQ_mul]
      simp only [Q_poly, map_mul, map_pow]
      ring
    have hhomog_id : ((C₀ ^ 2 * D_K : ℕ) : ℤ) * (homog R₀ (N + 1) p q) ^ N =
        ((D_0 ^ N : ℕ) : ℤ) * x_abc * y_abc * homog K_Z (N * (N - 1)) p q := by
      have hdeg_Rpow : (R₀ ^ N).natDegree ≤ N * (N + 1) :=
        (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left N hR₀_deg)
      have hdeg_AB : (A * B).natDegree ≤ N + N :=
        (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hA_deg.le hB_deg.le)
      have hdeg_sum : N + N + N * (N - 1) = N * (N + 1) := by
        zify [show 1 ≤ N by omega]; ring
      have hLHS : homog (C ((C₀ ^ 2 * D_K : ℕ) : ℤ) * R₀ ^ N) (N * (N + 1)) p q =
          ((C₀ ^ 2 * D_K : ℕ) : ℤ) * (homog R₀ (N + 1) p q) ^ N := by
        have := homog_mul (C ((C₀ ^ 2 * D_K : ℕ) : ℤ)) (R₀ ^ N)
          (Polynomial.natDegree_C _).le hdeg_Rpow p hq_pos
        rw [zero_add, homog_C, pow_zero, mul_one, homog_pow R₀ hR₀_deg N p hq_pos] at this
        exact this
      have hRHS : homog (C ((D_0 ^ N : ℕ) : ℤ) * (A * B) * K_Z) (N * (N + 1)) p q =
          ((D_0 ^ N : ℕ) : ℤ) * x_abc * y_abc * homog K_Z (N * (N - 1)) p q := by
        have hdeg_CAB : (C ((D_0 ^ N : ℕ) : ℤ) * (A * B)).natDegree ≤ N + N := by
          calc (C ((D_0 ^ N : ℕ) : ℤ) * (A * B)).natDegree
              ≤ (C ((D_0 ^ N : ℕ) : ℤ)).natDegree + (A * B).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + (N + N) := Nat.add_le_add (Polynomial.natDegree_C _).le hdeg_AB
            _ = N + N := zero_add _
        have h1 := homog_mul (C ((D_0 ^ N : ℕ) : ℤ) * (A * B)) K_Z hdeg_CAB hKZ_deg p hq_pos
        have h2 := homog_mul (C ((D_0 ^ N : ℕ) : ℤ)) (A * B)
          (Polynomial.natDegree_C _).le hdeg_AB p hq_pos
        have h3 := homog_mul A B hA_deg.le hB_deg.le p hq_pos
        rw [hdeg_sum] at h1
        rw [zero_add, homog_C, pow_zero, mul_one, h3] at h2
        rw [h1, h2]
        ring
      rw [← hLHS, ← hRHS, hpoly_id]
    -- Factor `R₀` via `f * G₀`
    have hRG_poly : C (D_G : ℤ) * R₀ = C (D_0 : ℤ) * (f * G₀) := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      have hR₀_map : R₀.map (Int.castRingHom ℚ) = C (D_0 : ℚ) * R_Q := clearDenomPoly_map R_Q
      have hG₀_map : G₀.map (Int.castRingHom ℚ) = C (D_G : ℚ) * G_Q := clearDenomPoly_map G_Q
      simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, hR₀_map, hG₀_map]
      push_cast
      rw [← hGQ_mul]
      ring
    have hhomog_RG : (D_G : ℤ) * homog R₀ (N + 1) p q =
        (D_0 : ℤ) * homog f k p q * homog G₀ dG p q := by
      have hkdG : k + dG = N + 1 := by omega
      have hLHS : homog (C (D_G : ℤ) * R₀) (N + 1) p q = (D_G : ℤ) * homog R₀ (N + 1) p q := by
        have := homog_mul (C (D_G : ℤ)) R₀ (Polynomial.natDegree_C _).le hR₀_deg p hq_pos
        rwa [zero_add, homog_C, pow_zero, mul_one] at this
      have hRHS : homog (C (D_0 : ℤ) * (f * G₀)) (N + 1) p q =
          (D_0 : ℤ) * homog f k p q * homog G₀ dG p q := by
        have hdeg_fG : (f * G₀).natDegree ≤ k + dG :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add le_rfl hG₀_deg)
        have h1 := homog_mul (C (D_0 : ℤ)) (f * G₀)
          (Polynomial.natDegree_C _).le (hkdG ▸ hdeg_fG) p hq_pos
        have h2 := homog_mul f G₀ le_rfl hG₀_deg p hq_pos
        rw [zero_add, homog_C, pow_zero, mul_one, ← hkdG] at h1
        change homog (f * G₀) (k + dG) p q = homog f k p q * homog G₀ dG p q at h2
        rw [← hkdG, h1, h2]
        ring
      rw [← hLHS, ← hRHS, hRG_poly]
    -- Nonvanishing of `homog R₀ (N + 1) p q` and `homog G₀ dG p q`
    have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hR₀x_ne : homog R₀ (N + 1) p q ≠ 0 := by
      intro h0
      have hR₀_eval : aeval ((p : ℝ) / (q : ℝ)) R₀ = 0 := by
        have hcast := homog_cast_real R₀ hR₀_deg p hq_pos
        rw [h0, Int.cast_zero] at hcast
        exact (mul_eq_zero.mp hcast.symm).resolve_left (pow_ne_zero _ hqR_pos.ne')
      have hR₀_C : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) R₀ = 0 := by
        rw [aeval_real_to_complex', hR₀_eval, Complex.ofReal_zero]
      have hRQ_eval : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) R_Q = 0 := by
        have h1 : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) (C (D_0 : ℚ) * R_Q) = 0 := by
          rw [← clearDenomPoly_map R_Q, aeval_int_map_rat']
          exact hR₀_C
        rw [map_mul, aeval_C] at h1
        exact (mul_eq_zero.mp h1).resolve_left
          (Rat.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_0_pos.ne'))
      have hQ_eval : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) Q_poly = 0 := by
        have hG := EuclideanDomain.mul_div_cancel'
          (show EuclideanDomain.gcd Q_poly Q_poly.derivative ≠ 0 by
            intro hg0
            have := EuclideanDomain.gcd_dvd_left Q_poly Q_poly.derivative
            rw [hg0, zero_dvd_iff] at this
            exact hQ_ne this)
          (EuclideanDomain.gcd_dvd_left Q_poly Q_poly.derivative)
        have hmul0 : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)
            (EuclideanDomain.gcd Q_poly Q_poly.derivative *
              (Q_poly / EuclideanDomain.gcd Q_poly Q_poly.derivative)) = 0 := by
          rw [map_mul]
          exact mul_eq_zero_of_right _ hRQ_eval
        rwa [hG] at hmul0
      have hAB_eval : aeval ((p : ℝ) / (q : ℝ)) A = 0 ∨ aeval ((p : ℝ) / (q : ℝ)) B = 0 := by
        have hAB_C : aeval (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) (A * B) = 0 := by
          rw [← aeval_int_map_rat', Polynomial.map_mul, clearDenomPoly_map P]
          have hmapB : B.map (Int.castRingHom ℚ) = C (C₀ : ℚ) * (1 - P) := by
            rw [show B = C (C₀ : ℤ) - A from rfl, Polynomial.map_sub, Polynomial.map_C,
              clearDenomPoly_map P]
            simp [C₀, mul_sub]
          rw [hmapB]
          have : C (C₀ : ℚ) * P * (C (C₀ : ℚ) * (1 - P)) = C ((C₀ : ℚ) ^ 2) * Q_poly := by
            simp [Q_poly]; ring
          rw [this, map_mul, hQ_eval, mul_zero]
        rw [map_mul, mul_eq_zero] at hAB_C
        rcases hAB_C with hA0 | hB0
        · left; rw [aeval_real_to_complex'] at hA0; exact Complex.ofReal_eq_zero.mp hA0
        · right; rw [aeval_real_to_complex'] at hB0; exact Complex.ofReal_eq_zero.mp hB0
      rcases hAB_eval with hA0 | hB0
      · apply hAx_ne
        have hcast := homog_cast_real A hA_deg.le p hq_pos
        rw [hA0, mul_zero] at hcast
        exact_mod_cast hcast
      · apply hBx_ne
        have hcast := homog_cast_real B hB_deg.le p hq_pos
        rw [hB0, mul_zero] at hcast
        exact_mod_cast hcast
    have hG₀x_ne : homog G₀ dG p q ≠ 0 := by
      intro h0
      have h1 : (D_G : ℤ) * homog R₀ (N + 1) p q = 0 := by rw [hhomog_RG, h0, mul_zero]
      rcases mul_eq_zero.mp h1 with hDG0 | hR0
      · exact hD_G_pos.ne' (Int.natCast_eq_zero.mp hDG0)
      · exact hR₀x_ne hR0
    -- Radical bound and exponent cancellation via helper lemmas
    set F_val := (homogEval d f p (q : ℤ)).natAbs
    set F_rad := radical F_val
    have hG_bound : (homog G₀ dG p q).natAbs ≤ K_G * M ^ dG :=
      (homog_upper_bound G₀ dG p q).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hrad_bound := gl_radical_bound f A B R₀ K_Z G₀ N k d dG C₀ D_K D_0 D_G K_G p q
      rfl hdeg hC₀_pos hD_K_pos hD_0_pos hq_pos hF_pq_ne hG₀x_ne hhomog_id hhomog_RG
      hG_bound (fun hkd => by omega) (fun hkd1 => by omega)
    have hδ_pos : 0 < δ := div_pos hε'_pos (by exact_mod_cast (show 0 < 2 * N by omega))
    have habc := abc_signed_max_bound hABC hδ_pos hAx_ne hBx_ne hz_pos hsum
    have hlower : (M : ℝ) ^ N ≤
        (K₁ : ℝ) * ((max x_abc.natAbs (max y_abc.natAbs z_abc) : ℕ) : ℝ) := by
      have h1 := homog_lower_bound A hA_ne (by rw [hA_deg]; omega) hC₀_pos p q
      dsimp only at h1
      rw [hA_deg] at h1
      have h2 : max x_abc.natAbs z_abc ≤ max x_abc.natAbs (max y_abc.natAbs z_abc) :=
        max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    have hmax_le : ((max x_abc.natAbs (max y_abc.natAbs z_abc) : ℕ) : ℝ) ≤
        ((C₀ * A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (OAI.cutoff δ : ℝ) *
          (radical (x_abc.natAbs * y_abc.natAbs * z_abc) : ℝ) ^ (1 + δ) := by
      have hg_posR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
      have hgR_le : (g : ℝ) ≤ ((C₀ * A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) := by exact_mod_cast hg_le
      have hdiv := (div_le_iff₀ hg_posR).mp habc
      calc ((max x_abc.natAbs (max y_abc.natAbs z_abc) : ℕ) : ℝ)
          ≤ (OAI.cutoff δ : ℝ) * (radical (x_abc.natAbs * y_abc.natAbs * z_abc) : ℝ) ^ (1 + δ) *
              (g : ℝ) := hdiv
        _ ≤ (OAI.cutoff δ : ℝ) * (radical (x_abc.natAbs * y_abc.natAbs * z_abc) : ℝ) ^ (1 + δ) *
              ((C₀ * A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) := by gcongr
        _ = ((C₀ * A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (OAI.cutoff δ : ℝ) *
              (radical (x_abc.natAbs * y_abc.natAbs * z_abc) : ℝ) ^ (1 + δ) := by ring
    have hineq_R : (M : ℝ) ^ N ≤ (K_abc : ℝ) *
        ((K_rad : ℝ) * (F_rad : ℝ) * (M : ℝ) ^ (N + 2 - d)) ^ (1 + δ) := by
      have h1δ_nonneg : 0 ≤ 1 + δ := by linarith
      have hrad_rpow : (radical (x_abc.natAbs * y_abc.natAbs * z_abc) : ℝ) ^ (1 + δ) ≤
          ((K_rad : ℝ) * (F_rad : ℝ) * (M : ℝ) ^ (N + 2 - d)) ^ (1 + δ) := by
        apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ h1δ_nonneg
        exact_mod_cast hrad_bound
      calc (M : ℝ) ^ N
          ≤ (K₁ : ℝ) * (((C₀ * A.leadingCoeff.natAbs ^ N : ℕ) : ℝ) * (OAI.cutoff δ : ℝ) *
              (radical (x_abc.natAbs * y_abc.natAbs * z_abc) : ℝ) ^ (1 + δ)) :=
            hlower.trans (mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _))
        _ = (K_abc : ℝ) * (radical (x_abc.natAbs * y_abc.natAbs * z_abc) : ℝ) ^ (1 + δ) := by
            simp only [K_abc, Nat.cast_mul, Nat.cast_pow]; ring
        _ ≤ (K_abc : ℝ) * ((K_rad : ℝ) * (F_rad : ℝ) * (M : ℝ) ^ (N + 2 - d)) ^ (1 + δ) := by
            gcongr
    have hK_abc_pos : 0 < K_abc := by
      have hK₁_pos : 0 < K₁ := by omega
      have hcut_pos : 0 < OAI.cutoff δ := Nat.one_le_pow _ 3 (by decide)
      exact mul_pos (mul_pos (mul_pos hK₁_pos hC₀_pos) (pow_pos hlc_pos N)) hcut_pos
    have hKR_le_denom : (K_abc : ℝ) * (K_rad : ℝ) ≤ (effectiveGLDenom f d ε : ℝ) := by
      have hnat : K_abc * K_rad ≤ effectiveGLDenom f d ε :=
        (le_max_left _ _).trans (le_max_left _ _)
      exact_mod_cast hnat
    have hdenom_pos : (0 : ℝ) < (effectiveGLDenom f d ε : ℝ) := by
      exact_mod_cast (show 0 < effectiveGLDenom f d ε by
        have := one_le_effectiveGLDenom f d ε; omega)
    exact gl_exponent_finish hMR1 hd_le_N1 hN2 hε'_pos hε'_le_ε
      (by exact_mod_cast hK_abc_pos) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hKR_le_denom hdenom_pos hineq_R
  -- Case split on `y`: `y = 0`, `0 < y`, `y < 0`
  rcases Int.lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · set p := -x
    set q := (-y).natAbs
    have hq_pos : 0 < q := Int.natAbs_pos.mpr (by omega)
    have hq_eq : (q : ℤ) = -y := Int.natAbs_of_nonneg (by omega)
    have hcop_pq : Nat.Coprime p.natAbs q := by
      simpa [p, q, Int.natAbs_neg] using hcop
    have hF_pq_ne : homogEval d f p (q : ℤ) ≠ 0 := by
      intro h0
      apply hF_ne
      have habs : (homogEval d f (-x) (-y)).natAbs = (homogEval d f x y).natAbs :=
        homogEval_natAbs_neg d f x y
      rw [← hq_eq] at habs
      have h0' : (homogEval d f p (q : ℤ)).natAbs = 0 := by simp [h0]
      exact Int.natAbs_eq_zero.mp (habs.symm.trans h0')
    have hbound := hpos_case p q hq_pos hcop_pq hF_pq_ne
    have hmax_eq : ((max p.natAbs q : ℕ) : ℝ) = ((max x.natAbs y.natAbs : ℕ) : ℝ) := by
      simp [p, q, Int.natAbs_neg]
    have hF_eq : (homogEval d f p (q : ℤ)).natAbs = (homogEval d f x y).natAbs := by
      rw [hq_eq]
      exact homogEval_natAbs_neg d f x y
    rw [hmax_eq, hF_eq] at hbound
    simpa [Nat.cast_max] using hbound
  · have hx1 : x.natAbs = 1 := by simpa [Nat.Coprime] using hcop
    have hrad_ge1 : (1 : ℝ) ≤ (radical (homogEval d f x 0).natAbs : ℝ) := by
      exact_mod_cast radical_pos (homogEval d f x 0).natAbs
    rw [show (0 : ℤ).natAbs = 0 from rfl, hx1]
    norm_num
    exact (effectiveGLConst_le_one f d ε).trans hrad_ge1
  · set q := y.natAbs
    have hq_pos : 0 < q := Int.natAbs_pos.mpr hy_pos.ne'
    have hq_eq : (q : ℤ) = y := Int.natAbs_of_nonneg hy_pos.le
    have hbound := hpos_case x q hq_pos hcop (hq_eq ▸ hF_ne)
    simpa [q, hq_eq] using hbound

/-- **Effective Granville–Langevin Conjecture** for a squarefree homogeneous binary form
of degree `d ≥ 3` (`f.natDegree = d`, `Squarefree (f.map (Int.castRingHom ℚ))`). -/
theorem effective_granville_langevin
    (hABC : OAI.ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ (x y : ℤ), Nat.Coprime x.natAbs y.natAbs → homogEval d f x y ≠ 0 →
      effectiveGLConst f d ε * (max x.natAbs y.natAbs : ℝ) ^ ((d : ℝ) - 2 - ε) ≤
        (radical (homogEval d f x y).natAbs : ℝ) :=
  effective_granville_langevin_general hABC f d hd (Or.inl hdeg) hsq ε hε

/-- **Effective Granville–Langevin Conjecture** (`y * F₁(x, y)` case where `deg f = d - 1`):
for `d ≥ 3`, `f.natDegree = d - 1`, and `Squarefree (f.map (Int.castRingHom ℚ))`,
the degree-`d` squarefree form `y * homogEval (d - 1) f x y` satisfies the exact same
effective lower bound with exponent `d - 2 - ε`. -/
theorem effective_granville_langevin_y_mul
    (hABC : OAI.ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d - 1)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ (x y : ℤ), Nat.Coprime x.natAbs y.natAbs →
      y * homogEval (d - 1) f x y ≠ 0 →
      effectiveGLConst f d ε * (max x.natAbs y.natAbs : ℝ) ^ ((d : ℝ) - 2 - ε) ≤
        (radical (y * homogEval (d - 1) f x y).natAbs : ℝ) := by
  intro x y hcop hne
  have heq : homogEval d f x y = y * homogEval (d - 1) f x y :=
    homogEval_eq_mul_of_natDegree_lt f (by omega) x y
  rw [← heq]
  exact effective_granville_langevin_general hABC f d hd (Or.inr hdeg) hsq ε hε
    x y hcop (heq ▸ hne)

end TensorConsequences.EffectiveGranvilleLangevin

end
