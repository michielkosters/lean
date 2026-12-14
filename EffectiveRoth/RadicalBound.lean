module

public import EffectiveRoth.ABCInterface
public import EffectiveRoth.Belyi

/-!
# Squarefree Radical Degree Bound and Homogenized Evaluation

Given a rational Belyi polynomial `P : Polynomial ℚ` of degree `N ≥ 2` whose complex
critical values lie in `{0, 1}`:
1. We clear denominators to obtain `(A, C₀)` with `A : Polynomial ℤ`, `0 < C₀`,
   `B = C (C₀ : ℤ) - A`, and `A.map ℚ = C (C₀ : ℚ) * P`.
2. We compute the squarefree part `R_Q` of `P * (1 - P)` via
   `EuclideanDomain.gcd (P * (1 - P)) (P * (1 - P)).derivative`.
3. We prove `R_Q.natDegree ≤ N + 1` (the derivative degree identity).
4. We prove `P * (1 - P) ∣ R_Q ^ N` in `ℚ[X]` (since `P` and `1 - P` are coprime,
   every root of `P * (1 - P)` has multiplicity at most `N = P.natDegree`).
-/

@[expose] public section

noncomputable section

namespace EffectiveRoth.RadicalBound

open Polynomial EffectiveRoth.Belyi

/-! ## Clearing denominators of a rational polynomial -/

/-- Least common multiple of denominators of all coefficients of `P : Polynomial ℚ`. -/
def clearDenomNat (P : Polynomial ℚ) : ℕ :=
  (Finset.range (P.natDegree + 1)).lcm (fun i => (P.coeff i).den)

lemma clearDenomNat_pos (P : Polynomial ℚ) : 0 < clearDenomNat P := by
  unfold clearDenomNat
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have hzero := Finset.lcm_eq_zero_iff.mp h0
  obtain ⟨i, _, hi⟩ := hzero
  exact (P.coeff i).pos.ne' hi

lemma den_dvd_clearDenomNat (P : Polynomial ℚ) (i : ℕ) :
    (P.coeff i).den ∣ clearDenomNat P := by
  by_cases hi : i < P.natDegree + 1
  · exact Finset.dvd_lcm (Finset.mem_range.mpr hi)
  · have h0 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    simp

/-- Integer polynomial obtained by multiplying `P : Polynomial ℚ` by `clearDenomNat P`. -/
def clearDenomPoly (P : Polynomial ℚ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    C (((clearDenomNat P : ℚ) * P.coeff i).num) * X ^ i

lemma clearDenom_mul_coeff_eq (P : Polynomial ℚ) (i : ℕ) :
    (((clearDenomNat P : ℚ) * P.coeff i).num : ℚ) = (clearDenomNat P : ℚ) * P.coeff i := by
  obtain ⟨k, hk⟩ := den_dvd_clearDenomNat P i
  set q := P.coeff i
  have hval : (clearDenomNat P : ℚ) * q = (((k : ℤ) * q.num : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [mul_comm (q.den : ℚ) (k : ℚ), mul_assoc, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
  rw [hval, Rat.num_intCast]

lemma clearDenomPoly_map (P : Polynomial ℚ) :
    (clearDenomPoly P).map (Int.castRingHom ℚ) = C (clearDenomNat P : ℚ) * P := by
  unfold clearDenomPoly
  rw [Polynomial.map_sum]
  ext i
  rw [coeff_finset_sum_poly, coeff_C_mul]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Int.coe_castRingHom, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i < P.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp [clearDenom_mul_coeff_eq]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
    · intro j hj
      have hne : i ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [hne]

lemma clearDenomPoly_natDegree (P : Polynomial ℚ) :
    (clearDenomPoly P).natDegree = P.natDegree := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj (clearDenomPoly P), clearDenomPoly_map]
  have hc : (clearDenomNat P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (clearDenomNat_pos P).ne'
  exact Polynomial.natDegree_C_mul hc

/-! ## Homogenization of an integer polynomial -/

/-- Homogenized evaluation `q^d * f(p/q) = ∑_{i=0}^d f_i p^i q^{d-i}` in `ℤ`. -/
def homog (f : Polynomial ℤ) (d : ℕ) (p : ℤ) (q : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), f.coeff i * p ^ i * (q : ℤ) ^ (d - i)

lemma homog_cast_real (f : Polynomial ℤ) {d : ℕ} (hd : f.natDegree ≤ d) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (homog f d p q : ℝ) = (q : ℝ) ^ d * aeval ((p : ℝ) / (q : ℝ)) f := by
  unfold homog
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [zsmul_eq_mul, div_pow]
  have hpow : (q : ℝ) ^ d = (q : ℝ) ^ i * (q : ℝ) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hid]
  rw [hpow]
  field_simp

lemma homog_add (f g : Polynomial ℤ) (d : ℕ) (p : ℤ) (q : ℕ) :
    homog (f + g) d p q = homog f d p q + homog g d p q := by
  unfold homog
  simp only [coeff_add, add_mul, Finset.sum_add_distrib]

lemma homog_C (c : ℤ) (d : ℕ) (p : ℤ) (q : ℕ) :
    homog (C c) d p q = c * (q : ℤ) ^ d := by
  unfold homog
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    rw [Polynomial.coeff_C]
    simp [hi0]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h

lemma homog_mul (f g : Polynomial ℤ) {df dg : ℕ} (hdf : f.natDegree ≤ df) (hdg : g.natDegree ≤ dg)
    (p : ℤ) {q : ℕ} (hq : 0 < q) :
    homog (f * g) (df + dg) p q = homog f df p q * homog g dg p q := by
  have hfg : (f * g).natDegree ≤ df + dg :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdf hdg)
  have hR : ((homog (f * g) (df + dg) p q : ℤ) : ℝ) =
      ((homog f df p q * homog g dg p q : ℤ) : ℝ) := by
    push_cast
    rw [homog_cast_real (f * g) hfg p hq, homog_cast_real f hdf p hq,
      homog_cast_real g hdg p hq, map_mul, pow_add]
    ring
  exact_mod_cast hR

lemma homog_pow (f : Polynomial ℤ) {df : ℕ} (hdf : f.natDegree ≤ df) (k : ℕ)
    (p : ℤ) {q : ℕ} (hq : 0 < q) :
    homog (f ^ k) (k * df) p q = (homog f df p q) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    simpa using homog_C 1 0 p q
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, homog_mul (f ^ k) f
      ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k hdf)) hdf p hq, ih, pow_succ]

lemma homog_ne_zero_of_lt_q (f : Polynomial ℤ) (hf : f ≠ 0) (p : ℤ) {q : ℕ}
    (hcop : Nat.Coprime p.natAbs q) (hq : f.leadingCoeff.natAbs < q) :
    homog f f.natDegree p q ≠ 0 := by
  intro hzero
  set d := f.natDegree
  have hsplit : homog f d p q =
      f.leadingCoeff * p ^ d +
      ∑ i ∈ Finset.range d, f.coeff i * p ^ i * (q : ℤ) ^ (d - i) := by
    unfold homog
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
    rfl
  rw [hsplit] at hzero
  have hdvd_sum : (q : ℤ) ∣ ∑ i ∈ Finset.range d, f.coeff i * p ^ i * (q : ℤ) ^ (d - i) := by
    apply Finset.dvd_sum
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    have hpos : 0 < d - i := by omega
    exact dvd_mul_of_dvd_right (dvd_pow_self (q : ℤ) hpos.ne') _
  have hdvd_lead : (q : ℤ) ∣ f.leadingCoeff * p ^ d := by
    have : f.leadingCoeff * p ^ d =
        -(∑ i ∈ Finset.range d, f.coeff i * p ^ i * (q : ℤ) ^ (d - i)) := by linarith
    rw [this]
    exact dvd_neg.mpr hdvd_sum
  have hdvd_nat : q ∣ f.leadingCoeff.natAbs * p.natAbs ^ d := by
    rw [← Int.natAbs_pow, ← Int.natAbs_mul]
    exact Int.natCast_dvd.mp hdvd_lead
  have hcop_pow : Nat.Coprime q (p.natAbs ^ d) := hcop.symm.pow_right d
  have hq_dvd_lc : q ∣ f.leadingCoeff.natAbs := hcop_pow.dvd_of_dvd_mul_right hdvd_nat
  have hlc_pos : 0 < f.leadingCoeff.natAbs :=
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have hle : q ≤ f.leadingCoeff.natAbs := Nat.le_of_dvd hlc_pos hq_dvd_lc
  omega

/-! ## Derivative root multiplicity in `ℂ[X]` and squarefree radical polynomial -/

lemma rootMultiplicity_derivative_eq_sub_one {p : Polynomial ℂ} (hp : p ≠ 0) (z : ℂ)
    (hm : 1 ≤ p.rootMultiplicity z) :
    p.derivative.rootMultiplicity z = p.rootMultiplicity z - 1 := by
  set m := p.rootMultiplicity z
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p z
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hp hq
  have hqz : q.eval z ≠ 0 := by
    intro h0
    obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd : (X - C z) ^ (m + 1) ∣ p :=
      ⟨q', by rw [hq, hq', pow_succ]; ring⟩
    have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd
    omega
  have hp' : p.derivative =
      (X - C z) ^ (m - 1) * (C (m : ℂ) * q + (X - C z) * q.derivative) := by
    have hm' : (X - C z : Polynomial ℂ) ^ m = (X - C z) ^ (m - 1) * (X - C z) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hd1 : (X - C z : Polynomial ℂ).derivative = 1 := by simp
    rw [hd1, mul_one, hm']
    ring
  set r := C (m : ℂ) * q + (X - C z) * q.derivative
  have hrz : r.eval z ≠ 0 := by
    simp only [r, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hqz
  have hr_ne : r ≠ 0 := by intro h0; rw [h0, eval_zero] at hrz; exact hrz rfl
  have hp'_ne : p.derivative ≠ 0 := by
    rw [hp']
    exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z)) hr_ne
  rw [hp', Polynomial.rootMultiplicity_mul (hp' ▸ hp'_ne),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hrz), add_zero]

/-- Squarefree part of `Q = P * (1 - P)` in `ℚ[X]`. -/
def sqfreePartQ (P : Polynomial ℚ) : Polynomial ℚ :=
  let Q := P * (1 - P)
  Q / EuclideanDomain.gcd Q Q.derivative

lemma one_sub_natDegree {P : Polynomial ℚ} (hP : 1 ≤ P.natDegree) :
    (1 - P).natDegree = P.natDegree := by
  have h1 : (1 : Polynomial ℚ).natDegree < (-P).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_neg]; omega
  rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_neg]

lemma Q_natDegree {P : Polynomial ℚ} (hP : 2 ≤ P.natDegree) :
    (P * (1 - P)).natDegree = 2 * P.natDegree := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hP
  have h1P0 : 1 - P ≠ 0 := by
    intro h
    have := congr_arg Polynomial.natDegree h
    rw [one_sub_natDegree (by omega), Polynomial.natDegree_zero] at this
    omega
  rw [Polynomial.natDegree_mul hP0 h1P0, one_sub_natDegree (by omega)]
  ring

private lemma eval_map_rat_eq_aeval (P : Polynomial ℚ) (z : ℂ) :
    (P.map (Rat.castHom ℂ)).eval z = aeval z P := by
  rw [Polynomial.eval_map, Polynomial.aeval_def]
  rfl

lemma sqfreePartQ_spec {P : Polynomial ℚ} (hP : 2 ≤ P.natDegree)
    (hcrit : ∀ z : ℂ, aeval z P.derivative = 0 → aeval z P = 0 ∨ aeval z P = 1) :
    let R := sqfreePartQ P
    let Q := P * (1 - P)
    R.natDegree ≤ P.natDegree + 1 ∧
    R ≠ 0 ∧
    (∀ α : ℂ, aeval α P = 0 → aeval α R = 0) ∧
    Q ∣ R ^ P.natDegree := by
  set Q := P * (1 - P)
  set G := EuclideanDomain.gcd Q Q.derivative
  set R := Q / G
  have hQdeg : Q.natDegree = 2 * P.natDegree := Q_natDegree hP
  have hQ0 : Q ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hQdeg; omega
  have hGdvdQ : G ∣ Q := EuclideanDomain.gcd_dvd_left Q Q.derivative
  have hGdvdQ' : G ∣ Q.derivative := EuclideanDomain.gcd_dvd_right Q Q.derivative
  have hRG : R * G = Q := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' (fun h => hQ0 (zero_dvd_iff.mp (h ▸ hGdvdQ))) hGdvdQ
  have hR0 : R ≠ 0 := by intro h; rw [h, zero_mul] at hRG; exact hQ0 hRG.symm
  have hG0 : G ≠ 0 := by intro h; rw [h, mul_zero] at hRG; exact hQ0 hRG.symm
  set φ := Rat.castHom ℂ
  have hφ : Function.Injective φ := Rat.cast_injective
  set Pc := P.map φ
  set Qc := Q.map φ
  set Gc := G.map φ
  set Rc := R.map φ
  have hPc0 : Pc ≠ 0 := Polynomial.map_ne_zero (by intro h; simp [h] at hP)
  have hQc0 : Qc ≠ 0 := Polynomial.map_ne_zero hQ0
  have hGc0 : Gc ≠ 0 := Polynomial.map_ne_zero hG0
  have hRc0 : Rc ≠ 0 := Polynomial.map_ne_zero hR0
  have hRcGc : Rc * Gc = Qc := by rw [← Polynomial.map_mul, hRG]
  have hQc_eq : Qc = Pc * (1 - Pc) := by simp [Qc, Q, Pc]
  have hQc_deg : Qc.natDegree = 2 * P.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ, hQdeg]
  have hPc_deg : Pc.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hφ P
  have hRc_deg : Rc.natDegree = R.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hφ R
  have hBez : Gc = (EuclideanDomain.gcdA Q Q.derivative).map φ * Qc +
      (EuclideanDomain.gcdB Q Q.derivative).map φ * Qc.derivative := by
    have hb := EuclideanDomain.gcd_eq_gcd_ab Q Q.derivative
    have := congr_arg (Polynomial.map φ) hb
    simpa [Gc, Qc, Polynomial.derivative_map, mul_comm] using this
  have hmult_Rc : ∀ z : ℂ,
      (Qc.rootMultiplicity z = 0 → Rc.rootMultiplicity z = 0) ∧
      (1 ≤ Qc.rootMultiplicity z → Rc.rootMultiplicity z = 1) := by
    intro z
    have hadd : Qc.rootMultiplicity z = Rc.rootMultiplicity z + Gc.rootMultiplicity z := by
      rw [← hRcGc, Polynomial.rootMultiplicity_mul (mul_ne_zero hRc0 hGc0)]
    constructor
    · intro h0; omega
    · intro hpos
      have hderiv_mult : Qc.derivative.rootMultiplicity z = Qc.rootMultiplicity z - 1 :=
        rootMultiplicity_derivative_eq_sub_one hQc0 z hpos
      have hGc_le : Gc.rootMultiplicity z ≤ Qc.rootMultiplicity z - 1 := by
        rw [← hderiv_mult]
        have hdvd' : Gc ∣ Qc.derivative := by
          obtain ⟨k, hk⟩ := hGdvdQ'
          exact ⟨k.map φ, by
            have := congr_arg (Polynomial.map φ) hk
            simpa [Gc, Qc, Polynomial.derivative_map] using this⟩
        have hQ'0 : Qc.derivative ≠ 0 := by
          intro h0
          have := Polynomial.derivative_eq_zero.mp h0
          omega
        exact Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hQ'0 hdvd' z
      have hGc_ge : Qc.rootMultiplicity z - 1 ≤ Gc.rootMultiplicity z := by
        have hd1 : (X - C z) ^ (Qc.rootMultiplicity z - 1) ∣ Qc :=
          (pow_dvd_pow _ (Nat.sub_le _ _)).trans (Polynomial.pow_rootMultiplicity_dvd Qc z)
        have hd2 : (X - C z) ^ (Qc.rootMultiplicity z - 1) ∣ Qc.derivative := by
          rw [← hderiv_mult]
          exact Polynomial.pow_rootMultiplicity_dvd Qc.derivative z
        have hdG : (X - C z) ^ (Qc.rootMultiplicity z - 1) ∣ Gc := by
          rw [hBez]
          exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
        exact (Polynomial.le_rootMultiplicity_iff hGc0).mpr hdG
      omega
  have hR_deg_le : R.natDegree ≤ P.natDegree + 1 := by
    rw [← hRc_deg]
    have hsplit_Rc : Rc.Splits := IsAlgClosed.splits Rc
    have hsplit_Qc : Qc.Splits := IsAlgClosed.splits Qc
    have hPc'_ne : Pc.derivative ≠ 0 := by
      intro h0
      have := Polynomial.derivative_eq_zero.mp h0
      omega
    have hsplit_Pc' : Pc.derivative.Splits := IsAlgClosed.splits Pc.derivative
    set S := Qc.roots.toFinset
    have hRc_le_S : Rc.natDegree ≤ S.card := by
      rw [hsplit_Rc.natDegree_eq_card_roots]
      have hnodup : Rc.roots.Nodup := by
        rw [Multiset.nodup_iff_count_le_one]
        intro z
        rw [Polynomial.count_roots]
        by_cases h0 : Qc.rootMultiplicity z = 0
        · rw [(hmult_Rc z).1 h0]; omega
        · rw [(hmult_Rc z).2 (by omega)]
      have hsub : Rc.roots.toFinset ⊆ S := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hRc0] at hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQc0, ← hRcGc, Polynomial.IsRoot.def,
          eval_mul, hz, zero_mul]
      calc Rc.roots.card = Rc.roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnodup).symm
        _ ≤ S.card := Finset.card_le_card hsub
    have hsum_Qc : ∑ z ∈ S, Qc.rootMultiplicity z = 2 * P.natDegree := by
      rw [← hQc_deg, hsplit_Qc.natDegree_eq_card_roots]
      have := Multiset.toFinset_sum_count_eq Qc.roots
      simpa [S, Polynomial.count_roots] using this
    have hle_deriv : ∀ z ∈ S, Pc.derivative.rootMultiplicity z ≤ Qc.rootMultiplicity z - 1 := by
      intro z hz
      have hQ0z : Qc.eval z = 0 := (Polynomial.mem_roots hQc0).mp (Multiset.mem_toFinset.mp hz)
      rw [hQc_eq, eval_mul, mul_eq_zero] at hQ0z
      rcases hQ0z with hPz | h1Pz
      · have h1P_ne : (1 - Pc).eval z ≠ 0 := by simp [hPz]
        have hm1 : (1 - Pc).rootMultiplicity z = 0 :=
          Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h h1P_ne)
        have hmQ : Qc.rootMultiplicity z = Pc.rootMultiplicity z := by
          rw [hQc_eq, Polynomial.rootMultiplicity_mul (hQc_eq ▸ hQc0), hm1, add_zero]
        have hmP_pos : 1 ≤ Pc.rootMultiplicity z :=
          Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hPc0).mpr hPz)
        rw [hmQ, rootMultiplicity_derivative_eq_sub_one hPc0 z hmP_pos]
      · have hP_ne : Pc.eval z ≠ 0 := by
          have : Pc.eval z = 1 := (sub_eq_zero.mp (by simpa using h1Pz)).symm
          simp [this]
        have hmP : Pc.rootMultiplicity z = 0 :=
          Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hP_ne)
        have h1P0 : 1 - Pc ≠ 0 := right_ne_zero_of_mul (hQc_eq ▸ hQc0)
        have hmQ : Qc.rootMultiplicity z = (1 - Pc).rootMultiplicity z := by
          rw [hQc_eq, Polynomial.rootMultiplicity_mul (hQc_eq ▸ hQc0), hmP, zero_add]
        have hm1P_pos : 1 ≤ (1 - Pc).rootMultiplicity z :=
          Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos h1P0).mpr h1Pz)
        have hd1P : (1 - Pc).derivative = C (-1 : ℂ) * Pc.derivative := by simp
        rw [hmQ, ← Polynomial.rootMultiplicity_C_mul (show (-1 : ℂ) ≠ 0 by norm_num), ← hd1P,
          rootMultiplicity_derivative_eq_sub_one h1P0 z hm1P_pos]
    have hsub_deriv : Pc.derivative.roots.toFinset ⊆ S := by
      intro z hz
      have h0 : Pc.derivative.eval z = 0 :=
        (Polynomial.mem_roots hPc'_ne).mp (Multiset.mem_toFinset.mp hz)
      have h0' : aeval z P.derivative = 0 := by
        rw [← eval_map_rat_eq_aeval, ← Polynomial.derivative_map]
        exact h0
      have hval := hcrit z h0'
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQc0, hQc_eq, Polynomial.IsRoot.def,
        eval_mul, mul_eq_zero]
      rcases hval with h0v | h1v
      · left; rw [eval_map_rat_eq_aeval]; exact h0v
      · right
        have : Pc.eval z = 1 := by rw [eval_map_rat_eq_aeval]; exact h1v
        simp [this]
    have hsum_deriv : P.natDegree - 1 ≤ ∑ z ∈ S, (Qc.rootMultiplicity z - 1) := by
      have hdeg_d : Pc.derivative.natDegree = P.natDegree - 1 := by
        rw [Polynomial.natDegree_derivative, hPc_deg]
      rw [← hdeg_d, hsplit_Pc'.natDegree_eq_card_roots]
      have hcount := Multiset.toFinset_sum_count_eq Pc.derivative.roots
      rw [← hcount]
      simp only [Polynomial.count_roots]
      calc ∑ z ∈ Pc.derivative.roots.toFinset, Pc.derivative.rootMultiplicity z
          ≤ ∑ z ∈ S, Pc.derivative.rootMultiplicity z := Finset.sum_le_sum_of_subset hsub_deriv
        _ ≤ ∑ z ∈ S, (Qc.rootMultiplicity z - 1) := Finset.sum_le_sum hle_deriv
    have hsum_sub : ∑ z ∈ S, (Qc.rootMultiplicity z - 1) + S.card = 2 * P.natDegree := by
      rw [← hsum_Qc, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      have hpos : 1 ≤ Qc.rootMultiplicity z :=
        Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hQc0).mpr
          ((Polynomial.mem_roots hQc0).mp (Multiset.mem_toFinset.mp hz)))
      omega
    omega
  have hR_root : ∀ α : ℂ, aeval α P = 0 → aeval α R = 0 := by
    intro α hα
    have hQα : Qc.eval α = 0 := by
      rw [hQc_eq, eval_mul, mul_eq_zero]
      left; rw [eval_map_rat_eq_aeval]; exact hα
    have hpos : 1 ≤ Qc.rootMultiplicity α :=
      Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hQc0).mpr hQα)
    have hR1 : Rc.rootMultiplicity α = 1 := (hmult_Rc α).2 hpos
    have hRcα : Rc.eval α = 0 :=
      (Polynomial.rootMultiplicity_pos hRc0).mp (by omega)
    rw [← eval_map_rat_eq_aeval]
    exact hRcα
  have hQdvd : Q ∣ R ^ P.natDegree := by
    have hQc_dvd : Qc ∣ Rc ^ P.natDegree := by
      have hsplit_Qc : Qc.Splits := IsAlgClosed.splits Qc
      have hsplit_Rpow : (Rc ^ P.natDegree).Splits := IsAlgClosed.splits _
      have hQc_prod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        hsplit_Qc.natDegree_eq_card_roots.symm
      have hRpow_prod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        hsplit_Rpow.natDegree_eq_card_roots.symm
      have hroots_le : Qc.roots ≤ (Rc ^ P.natDegree).roots := by
        rw [Multiset.le_iff_count]
        intro z
        rw [Polynomial.roots_pow, Multiset.count_nsmul, Polynomial.count_roots, Polynomial.count_roots]
        by_cases h0 : Qc.rootMultiplicity z = 0
        · omega
        · rw [(hmult_Rc z).2 (by omega), mul_one]
          -- Since `Pc` and `1 - Pc` are coprime, any root `z` of `Qc = Pc * (1 - Pc)` has
          -- multiplicity at most `P.natDegree`!
          have hQz : Qc.eval z = 0 := (Polynomial.rootMultiplicity_pos hQc0).mp (by omega)
          rw [hQc_eq, eval_mul, mul_eq_zero] at hQz
          rcases hQz with hPz | h1Pz
          · have h1P_ne : (1 - Pc).eval z ≠ 0 := by simp [hPz]
            have hm1 : (1 - Pc).rootMultiplicity z = 0 :=
              Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h h1P_ne)
            rw [hQc_eq, Polynomial.rootMultiplicity_mul (hQc_eq ▸ hQc0), hm1, add_zero,
              ← hPc_deg, ← Polynomial.count_roots]
            exact (Multiset.count_le_card z Pc.roots).trans (Polynomial.card_roots' Pc)
          · have hP_ne : Pc.eval z ≠ 0 := by
              have : Pc.eval z = 1 := (sub_eq_zero.mp (by simpa using h1Pz)).symm
              simp [this]
            have hmP : Pc.rootMultiplicity z = 0 :=
              Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h => absurd h hP_ne)
            have h1P_deg : (1 - Pc).natDegree = P.natDegree := by
              have h1 : (1 : Polynomial ℂ).natDegree < (-Pc).natDegree := by
                rw [Polynomial.natDegree_one, Polynomial.natDegree_neg, hPc_deg]; omega
              rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt h1,
                Polynomial.natDegree_neg, hPc_deg]
            rw [hQc_eq, Polynomial.rootMultiplicity_mul (hQc_eq ▸ hQc0), hmP, zero_add,
              ← h1P_deg, ← Polynomial.count_roots]
            exact (Multiset.count_le_card z (1 - Pc).roots).trans (Polynomial.card_roots' (1 - Pc))
      have hprod_dvd : (Qc.roots.map (fun a => X - C a)).prod ∣
          ((Rc ^ P.natDegree).roots.map (fun a => X - C a)).prod :=
        Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hroots_le)
      rw [← hQc_prod, ← hRpow_prod]
      have hC_dvd : C Qc.leadingCoeff ∣ C (Rc ^ P.natDegree).leadingCoeff := by
        refine ⟨C ((Rc ^ P.natDegree).leadingCoeff / Qc.leadingCoeff), ?_⟩
        rw [← map_mul, mul_div_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hQc0)]
      exact mul_dvd_mul hC_dvd hprod_dvd
    rw [← EuclideanDomain.mod_eq_zero]
    apply Polynomial.map_injective φ hφ
    rw [Polynomial.map_zero, Polynomial.map_mod, Polynomial.map_pow]
    exact EuclideanDomain.mod_eq_zero.mpr hQc_dvd
  exact ⟨hR_deg_le, hR0, hR_root, hQdvd⟩

end EffectiveRoth.RadicalBound
