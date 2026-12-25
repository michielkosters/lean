module

public import FHEMinimaxFlooding.MinimaxLowerBound
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false

namespace FHEMinimaxFlooding

open scoped BigOperators

/-- Fundamental angle `θ_M = π / (2(M + 1))` for the discrete raised-cosine distribution on `[-M, M]`. -/
noncomputable def drcTheta (M : ℕ) : ℝ :=
  Real.pi / (2 * ((M : ℝ) + 1))

/-- 1D Discrete Raised-Cosine PMF supported on `[-M, M] ⊂ ℤ`. -/
noncomputable def drcPMF (M : ℕ) (x : ℤ) : ℝ :=
  if -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ) then
    (1 / ((M : ℝ) + 1)) * (Real.cos (Real.pi * (x : ℝ) / (2 * ((M : ℝ) + 1)))) ^ 2
  else 0

/-- Product N-dimensional Discrete Raised-Cosine PMF on `[-M, M]^N ⊂ ℤ^N`. -/
noncomputable def prodDRC (M N : ℕ) (x : Fin N → ℤ) : ℝ :=
  ∏ j : Fin N, drcPMF M (x j)

lemma drcTheta_pos (M : ℕ) : 0 < drcTheta M := by
  unfold drcTheta
  have hpi := Real.pi_pos
  positivity

lemma drcTheta_le_pi_div_two (M : ℕ) : drcTheta M ≤ Real.pi / 2 := by
  unfold drcTheta
  have hden : (2 : ℝ) ≤ 2 * ((M : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden

lemma sin_drcTheta_pos (M : ℕ) : 0 < Real.sin (drcTheta M) := by
  apply Real.sin_pos_of_pos_of_lt_pi (drcTheta_pos M)
  linarith [drcTheta_le_pi_div_two M, Real.pi_pos]

lemma drcPMF_nonneg (M : ℕ) (x : ℤ) : 0 ≤ drcPMF M x := by
  unfold drcPMF
  split_ifs
  · positivity
  · exact le_rfl

lemma drcPMF_supp (M : ℕ) {x : ℤ} (hx : x ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)) :
    drcPMF M x = 0 := by
  rw [Finset.mem_Icc] at hx
  unfold drcPMF
  simp only [hx, ↓reduceIte]

lemma cos_mul_drcTheta_pos {M : ℕ} {x : ℤ} (hx1 : -(M : ℤ) ≤ x) (hx2 : x ≤ (M : ℤ)) :
    0 < Real.cos ((x : ℝ) * drcTheta M) := by
  apply Real.cos_pos_of_mem_Ioo
  unfold drcTheta
  have hden : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  have hx1' : -((M : ℝ)) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx2' : (x : ℝ) ≤ (M : ℝ) := by exact_mod_cast hx2
  constructor
  · rw [← mul_div_assoc, ← neg_div, div_lt_div_iff₀ (by positivity) hden]
    nlinarith [Real.pi_pos]
  · rw [← mul_div_assoc, div_lt_div_iff₀ hden (by positivity)]
    nlinarith [Real.pi_pos]

/-- Telescoping sum over an integer interval `Finset.Icc a b`. -/
lemma sum_Icc_int_telescope {a b : ℤ} (hab : a ≤ b + 1) (f : ℤ → ℝ) :
    ∑ x ∈ Finset.Icc a b, (f (x + 1) - f x) = f (b + 1) - f a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (n : ℤ) - 1 := by omega
  subst hb
  induction n with
  | zero =>
    have hempty : Finset.Icc a (a + (0 : ℕ) - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    simp
  | succ k ih =>
    have hsplit : Finset.Icc a (a + ((k + 1 : ℕ) : ℤ) - 1) =
        insert (a + (k : ℤ)) (Finset.Icc a (a + (k : ℤ) - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hnotmem : a + (k : ℤ) ∉ Finset.Icc a (a + (k : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih (by omega) (by omega)]
    push_cast
    ring_nf

/-- Product-to-sum identity `2 sin(θ) cos(α) = sin(α + θ) - sin(α - θ)`. -/
lemma two_mul_sin_mul_cos (α θ : ℝ) :
    2 * Real.sin θ * Real.cos α = Real.sin (α + θ) - Real.sin (α - θ) := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- Product-to-sum identity `2 cos(a) cos(b) = cos(a - b) + cos(a + b)`. -/
lemma two_mul_cos_mul_cos (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a - b) + Real.cos (a + b) := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- Exact closed form of the shifted cosine sum on `[-M + e, M]`. -/
lemma sum_cos_two_mul_sub_eq {M : ℕ} {e : ℤ} (heM : e ≤ 2 * (M : ℤ)) :
    ∑ x ∈ Finset.Icc (-(M : ℤ) + e) (M : ℤ),
      Real.cos ((2 * (x : ℝ) - (e : ℝ)) * drcTheta M) =
      Real.sin (((e : ℝ) + 1) * drcTheta M) / Real.sin (drcTheta M) := by
  set θ : ℝ := drcTheta M
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (sin_drcTheta_pos M)
  rw [eq_div_iff hsin]
  have hmul :
      (∑ x ∈ Finset.Icc (-(M : ℤ) + e) (M : ℤ), Real.cos ((2 * (x : ℝ) - (e : ℝ)) * θ)) *
        (2 * Real.sin θ) = 2 * Real.sin (((e : ℝ) + 1) * θ) := by
    rw [Finset.sum_mul]
    have hterm : ∀ x : ℤ,
        Real.cos ((2 * (x : ℝ) - (e : ℝ)) * θ) * (2 * Real.sin θ) =
          Real.sin ((2 * ((x + 1 : ℤ) : ℝ) - (e : ℝ) - 1) * θ) -
            Real.sin ((2 * (x : ℝ) - (e : ℝ) - 1) * θ) := by
      intro x
      have h1 : (2 * ((x + 1 : ℤ) : ℝ) - (e : ℝ) - 1) * θ = (2 * (x : ℝ) - (e : ℝ)) * θ + θ := by
        push_cast; ring
      have h2 : (2 * (x : ℝ) - (e : ℝ) - 1) * θ = (2 * (x : ℝ) - (e : ℝ)) * θ - θ := by ring
      rw [h1, h2, mul_comm, two_mul_sin_mul_cos]
    simp_rw [hterm]
    rw [sum_Icc_int_telescope (by omega)
      (fun x : ℤ => Real.sin ((2 * (x : ℝ) - (e : ℝ) - 1) * θ))]
    have hpi_eq : (2 * ((M : ℝ) + 1)) * θ = Real.pi := by
      simp only [θ, drcTheta]
      field_simp
    have hhi : (2 * (((M : ℤ) + 1 : ℤ) : ℝ) - (e : ℝ) - 1) * θ =
        Real.pi - ((e : ℝ) + 1) * θ := by
      push_cast
      linarith [hpi_eq]
    have hlo : (2 * ((-(M : ℤ) + e : ℤ) : ℝ) - (e : ℝ) - 1) * θ =
        -(Real.pi - ((e : ℝ) + 1) * θ) := by
      push_cast
      linarith [hpi_eq]
    rw [hhi, hlo, Real.sin_neg, Real.sin_pi_sub]
    ring
  linarith

/-- Exact normalization of the 1D Discrete Raised-Cosine PMF on `[-M, M]`. -/
theorem drcPMF_sum_eq_one (M : ℕ) :
    ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), drcPMF M x = 1 := by
  have hcos_sum :
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.cos ((2 * (x : ℝ)) * drcTheta M) = 1 := by
    have h := sum_cos_two_mul_sub_eq (M := M) (e := 0) (by omega)
    simp only [add_zero, Int.cast_zero, sub_zero, zero_add, one_mul] at h
    rw [h, div_self (ne_of_gt (sin_drcTheta_pos M))]
  have hsq : ∀ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      drcPMF M x = (1 / (2 * ((M : ℝ) + 1))) * (1 + Real.cos ((2 * (x : ℝ)) * drcTheta M)) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    unfold drcPMF drcTheta
    simp only [hx.1, hx.2, and_self, ↓reduceIte]
    have harg : Real.pi * (x : ℝ) / (2 * ((M : ℝ) + 1)) = (x : ℝ) * (Real.pi / (2 * ((M : ℝ) + 1))) := by
      ring
    rw [harg]
    have h2 : (2 * (x : ℝ)) * (Real.pi / (2 * ((M : ℝ) + 1))) =
        2 * ((x : ℝ) * (Real.pi / (2 * ((M : ℝ) + 1)))) := by ring
    rw [h2, Real.cos_two_mul]
    have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [Finset.sum_congr rfl hsq, ← Finset.mul_sum, Finset.sum_add_distrib, hcos_sum]
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [hcard]
  push_cast
  have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

theorem drcPMF_tsum_eq_one (M : ℕ) : ∑' x : ℤ, drcPMF M x = 1 := by
  rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ)) (M : ℤ)) (fun x hx => drcPMF_supp M hx)]
  exact drcPMF_sum_eq_one M

/-- Exact closed-form Hellinger affinity of the 1D Discrete Raised-Cosine distribution
for any shift `0 ≤ e ≤ 2M`. -/
theorem drc_hellingerAff_eq (M : ℕ) {e : ℤ} (he0 : 0 ≤ e) (heM : e ≤ 2 * (M : ℤ)) :
    hellingerAff (drcPMF M) (shift (drcPMF M) e) =
      (1 / (2 * ((M : ℝ) + 1))) *
        (((2 * (M : ℝ) + 1 - (e : ℝ)) * Real.cos ((e : ℝ) * drcTheta M)) +
          Real.sin (((e : ℝ) + 1) * drcTheta M) / Real.sin (drcTheta M)) := by
  unfold hellingerAff shift
  rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ) + e) (M : ℤ))]
  · have hterm : ∀ x ∈ Finset.Icc (-(M : ℤ) + e) (M : ℤ),
        Real.sqrt (drcPMF M x * drcPMF M (x - e)) =
          (1 / (2 * ((M : ℝ) + 1))) *
            (Real.cos ((e : ℝ) * drcTheta M) + Real.cos ((2 * (x : ℝ) - (e : ℝ)) * drcTheta M)) := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hx1 : -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ) := ⟨by omega, hx.2⟩
      have hx2 : -(M : ℤ) ≤ x - e ∧ x - e ≤ (M : ℤ) := ⟨by omega, by omega⟩
      unfold drcPMF
      simp only [hx1.1, hx1.2, hx2.1, hx2.2, and_self, ↓reduceIte]
      have ha : Real.pi * (x : ℝ) / (2 * ((M : ℝ) + 1)) = (x : ℝ) * drcTheta M := by
        unfold drcTheta; ring
      have hb : Real.pi * ((x - e : ℤ) : ℝ) / (2 * ((M : ℝ) + 1)) = ((x : ℝ) - (e : ℝ)) * drcTheta M := by
        unfold drcTheta; push_cast; ring
      rw [ha, hb]
      have hc1 : 0 ≤ Real.cos ((x : ℝ) * drcTheta M) := le_of_lt (cos_mul_drcTheta_pos hx1.1 hx1.2)
      have hc2 : 0 ≤ Real.cos (((x : ℝ) - (e : ℝ)) * drcTheta M) := by
        have hcast : ((x - e : ℤ) : ℝ) * drcTheta M = ((x : ℝ) - (e : ℝ)) * drcTheta M := by
          push_cast; rfl
        rw [← hcast]
        exact le_of_lt (cos_mul_drcTheta_pos hx2.1 hx2.2)
      have hprod :
          (1 / ((M : ℝ) + 1)) * Real.cos ((x : ℝ) * drcTheta M) ^ 2 *
            ((1 / ((M : ℝ) + 1)) * Real.cos (((x : ℝ) - (e : ℝ)) * drcTheta M) ^ 2) =
          ((1 / ((M : ℝ) + 1)) * Real.cos ((x : ℝ) * drcTheta M) *
            Real.cos (((x : ℝ) - (e : ℝ)) * drcTheta M)) ^ 2 := by ring
      rw [hprod, Real.sqrt_sq (by positivity)]
      have h2 := two_mul_cos_mul_cos ((x : ℝ) * drcTheta M) (((x : ℝ) - (e : ℝ)) * drcTheta M)
      have hsub : (x : ℝ) * drcTheta M - ((x : ℝ) - (e : ℝ)) * drcTheta M = (e : ℝ) * drcTheta M := by ring
      have hadd : (x : ℝ) * drcTheta M + ((x : ℝ) - (e : ℝ)) * drcTheta M =
          (2 * (x : ℝ) - (e : ℝ)) * drcTheta M := by ring
      rw [hsub, hadd] at h2
      rw [← h2]
      have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_cos_two_mul_sub_eq heM]
    congr 1
    simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    congr 2
    have hcard : (((M : ℤ) + 1 - (-(M : ℤ) + e)).toNat : ℤ) = 2 * (M : ℤ) + 1 - e := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have hcardR : ((((M : ℤ) + 1 - (-(M : ℤ) + e)).toNat : ℤ) : ℝ) = ((2 * (M : ℤ) + 1 - e : ℤ) : ℝ) := by
      exact_mod_cast hcard
    push_cast at hcardR
    exact hcardR
  · intro x hx
    rw [Finset.mem_Icc] at hx
    by_cases h1 : -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ)
    · have h2 : ¬ (-(M : ℤ) ≤ x - e ∧ x - e ≤ (M : ℤ)) := by omega
      unfold drcPMF
      simp only [h2, ↓reduceIte, mul_zero, Real.sqrt_zero]
    · unfold drcPMF
      simp only [h1, ↓reduceIte, zero_mul, Real.sqrt_zero]

/-- Exact match with Theorem 1 at shift `e = 1`: `A(DRC_M, shift DRC_M 1) = cos(π / (2(M + 1)))`. -/
theorem drc_hellingerAff_one (M : ℕ) (hM : 1 ≤ M) :
    hellingerAff (drcPMF M) (shift (drcPMF M) 1) = Real.cos (drcTheta M) := by
  rw [drc_hellingerAff_eq M (by omega) (by omega)]
  have hsin : Real.sin (drcTheta M) ≠ 0 := ne_of_gt (sin_drcTheta_pos M)
  have h2 : (((1 : ℤ) : ℝ) + 1) * drcTheta M = 2 * drcTheta M := by norm_num
  rw [h2, Real.sin_two_mul]
  have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
  simp only [Int.cast_one, one_mul]
  field_simp [hsin, hden]
  ring

/-- Dirichlet-kernel sum identity: `sin((e + 1) θ) / sin θ = ∑_{k=0}^e cos((e - 2k) θ)`. -/
theorem dirichlet_kernel_eq (e : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    Real.sin (((e : ℝ) + 1) * θ) / Real.sin θ =
      ∑ k ∈ Finset.range (e + 1), Real.cos (((e : ℝ) - 2 * (k : ℝ)) * θ) := by
  rw [div_eq_iff hsin]
  have h2 :
      (∑ k ∈ Finset.range (e + 1), Real.cos (((e : ℝ) - 2 * (k : ℝ)) * θ)) * (2 * Real.sin θ) =
        2 * Real.sin (((e : ℝ) + 1) * θ) := by
    rw [Finset.sum_mul]
    have hterm : ∀ k : ℕ,
        Real.cos (((e : ℝ) - 2 * (k : ℝ)) * θ) * (2 * Real.sin θ) =
          Real.sin (((e : ℝ) + 1 - 2 * (k : ℝ)) * θ) -
            Real.sin (((e : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) * θ) := by
      intro k
      have h1 : ((e : ℝ) + 1 - 2 * (k : ℝ)) * θ = ((e : ℝ) - 2 * (k : ℝ)) * θ + θ := by ring
      have h2 : ((e : ℝ) + 1 - 2 * ((k + 1 : ℕ) : ℝ)) * θ = ((e : ℝ) - 2 * (k : ℝ)) * θ - θ := by
        push_cast; ring
      rw [h1, h2, mul_comm, two_mul_sin_mul_cos]
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k : ℕ => Real.sin (((e : ℝ) + 1 - 2 * (k : ℝ)) * θ)) (e + 1)]
    have hlast : ((e : ℝ) + 1 - 2 * ((e + 1 : ℕ) : ℝ)) * θ = -(((e : ℝ) + 1) * θ) := by
      push_cast; ring
    rw [hlast, Real.sin_neg]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    ring
  linarith

/-- **Dirichlet-Kernel Monotonicity Lemma**:
For `0 < θ` and `e * θ ≤ π`, `sin((e + 1) θ) / sin θ ≥ (e + 1) cos(e θ)`. -/
theorem dirichlet_kernel_ge_mul_cos (e : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : (e : ℝ) * θ ≤ Real.pi) (hsin : Real.sin θ ≠ 0) :
    ((e : ℝ) + 1) * Real.cos ((e : ℝ) * θ) ≤ Real.sin (((e : ℝ) + 1) * θ) / Real.sin θ := by
  rw [dirichlet_kernel_eq e hsin]
  have hconst : ((e : ℝ) + 1) * Real.cos ((e : ℝ) * θ) =
      ∑ _k ∈ Finset.range (e + 1), Real.cos ((e : ℝ) * θ) := by
    simp [Finset.sum_const]
  rw [hconst]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← Real.cos_abs (((e : ℝ) - 2 * (k : ℝ)) * θ)]
  apply Real.strictAntiOn_cos.antitoneOn
  · constructor
    · exact abs_nonneg _
    · rw [abs_mul, abs_of_pos hθ0]
      have habs : |(e : ℝ) - 2 * (k : ℝ)| ≤ (e : ℝ) := by
        rw [abs_le]
        have hk' : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hk
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        constructor <;> linarith
      exact le_trans (mul_le_mul_of_nonneg_right habs hθ0.le) hθpi
  · exact ⟨mul_nonneg (Nat.cast_nonneg e) hθ0.le, hθpi⟩
  · rw [abs_mul, abs_of_pos hθ0]
    have habs : |(e : ℝ) - 2 * (k : ℝ)| ≤ (e : ℝ) := by
      rw [abs_le]
      have hk' : (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs hθ0.le

/-- Exact cosine lower bound on the DRC Hellinger affinity for all `0 ≤ e ≤ 2M`. -/
theorem drc_hellingerAff_ge_cos (M : ℕ) {e : ℤ} (he0 : 0 ≤ e) (heM : e ≤ 2 * (M : ℤ)) :
    Real.cos ((e : ℝ) * drcTheta M) ≤ hellingerAff (drcPMF M) (shift (drcPMF M) e) := by
  rw [drc_hellingerAff_eq M he0 heM]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he0
  have hθpi : (n : ℝ) * drcTheta M ≤ Real.pi := by
    unfold drcTheta
    have hn : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast heM
    have hden : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [Real.pi_pos]
  have hdir := dirichlet_kernel_ge_mul_cos n (drcTheta_pos M) hθpi (ne_of_gt (sin_drcTheta_pos M))
  simp only [Int.cast_natCast]
  have hden_pos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  calc Real.cos ((n : ℝ) * drcTheta M)
      = (1 / (2 * ((M : ℝ) + 1))) *
          ((2 * (M : ℝ) + 1 - (n : ℝ)) * Real.cos ((n : ℝ) * drcTheta M) +
            ((n : ℝ) + 1) * Real.cos ((n : ℝ) * drcTheta M)) := by
        field_simp [ne_of_gt hden_pos]
        ring
    _ ≤ (1 / (2 * ((M : ℝ) + 1))) *
          ((2 * (M : ℝ) + 1 - (n : ℝ)) * Real.cos ((n : ℝ) * drcTheta M) +
            Real.sin (((n : ℝ) + 1) * drcTheta M) / Real.sin (drcTheta M)) := by
        gcongr

/-- Elementary quadratic upper bound `1 - cos u ≤ u^2 / 2` for all `u : ℝ`. -/
lemma one_sub_cos_le_sq_div_two (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  have h2 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

/-- Symmetry of Hellinger affinity under negating the shift: `A(P, shift P (-e)) = A(P, shift P e)`. -/
lemma hellingerAff_shift_neg {α : Type*} [AddCommGroup α] (P : α → ℝ) (e : α) :
    hellingerAff P (shift P (-e)) = hellingerAff P (shift P e) := by
  unfold hellingerAff shift
  rw [← Equiv.tsum_eq (Equiv.addRight e) (fun y => Real.sqrt (P y * P (y - e)))]
  apply tsum_congr
  intro x
  change Real.sqrt (P x * P (x - -e)) = Real.sqrt (P (x + e) * P (x + e - e))
  rw [sub_neg_eq_add, add_sub_cancel_right, mul_comm]

lemma hellingerSq_shift_neg {α : Type*} [AddCommGroup α] (P : α → ℝ) (e : α) :
    hellingerSq P (shift P (-e)) = hellingerSq P (shift P e) := by
  unfold hellingerSq
  rw [hellingerAff_shift_neg]

lemma hellingerAff_nonneg {α : Type*} (P Q : α → ℝ) : 0 ≤ hellingerAff P Q := by
  unfold hellingerAff
  exact tsum_nonneg fun x => Real.sqrt_nonneg _

lemma hellingerAff_le_one_of_sum_eq_one {α : Type*} {s : Finset α} {P Q : α → ℝ}
    (hP_nonneg : ∀ x, 0 ≤ P x) (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hP_supp : ∀ x, x ∉ s → P x = 0)
    (hP_sum : ∑ x ∈ s, P x = 1) (hQ_sum : ∑ x ∈ s, Q x ≤ 1) :
    hellingerAff P Q ≤ 1 := by
  unfold hellingerAff
  rw [tsum_eq_sum (s := s)]
  · calc ∑ x ∈ s, Real.sqrt (P x * Q x)
        ≤ ∑ x ∈ s, (P x + Q x) / 2 := by
          apply Finset.sum_le_sum
          intro x _
          have hsq : 0 ≤ (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 := sq_nonneg _
          rw [Real.sqrt_mul (hP_nonneg x)]
          have hp := Real.sq_sqrt (hP_nonneg x)
          have hq := Real.sq_sqrt (hQ_nonneg x)
          nlinarith
      _ = (∑ x ∈ s, P x + ∑ x ∈ s, Q x) / 2 := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ (1 + 1) / 2 := by linarith
      _ = 1 := by norm_num
  · intro x hx
    rw [hP_supp x hx, zero_mul, Real.sqrt_zero]

lemma drc_hellingerAff_le_one (M : ℕ) (e : ℤ) :
    hellingerAff (drcPMF M) (shift (drcPMF M) e) ≤ 1 := by
  apply hellingerAff_le_one_of_sum_eq_one (s := Finset.Icc (-(M : ℤ)) (M : ℤ))
    (drcPMF_nonneg M) (fun x => drcPMF_nonneg M (x - e)) (fun x hx => drcPMF_supp M hx)
    (drcPMF_sum_eq_one M)
  have htsum : ∑' x : ℤ, shift (drcPMF M) e x = 1 := by
    change ∑' x : ℤ, drcPMF M ((Equiv.subRight e) x) = 1
    rw [Equiv.tsum_eq (Equiv.subRight e) (drcPMF M)]
    exact drcPMF_tsum_eq_one M
  have hsumm : Summable (shift (drcPMF M) e) := by
    change Summable (drcPMF M ∘ (Equiv.subRight e))
    rw [(Equiv.subRight e).summable_iff]
    exact summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) (M : ℤ))
      (fun x hx => drcPMF_supp M hx)
  calc ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), shift (drcPMF M) e x
      ≤ ∑' x : ℤ, shift (drcPMF M) e x :=
        hsumm.sum_le_tsum _ (fun x _ => drcPMF_nonneg M (x - e))
    _ = 1 := htsum

/-- **Theorem 2 (1D Exact Non-Asymptotic Discrete Raised-Cosine Bound)**:
With ZERO higher-order error term, for ALL `M : ℕ` and ALL `e : ℤ`,
`H²(DRC_M, shift DRC_M e) ≤ π² e² / (8 (M + 1)²)`. -/
theorem drc_hellingerSq_le (M : ℕ) (e : ℤ) :
    hellingerSq (drcPMF M) (shift (drcPMF M) e) ≤
      Real.pi ^ 2 * (e : ℝ) ^ 2 / (8 * ((M : ℝ) + 1) ^ 2) := by
  suffices hnonneg : ∀ d : ℤ, 0 ≤ d →
      hellingerSq (drcPMF M) (shift (drcPMF M) d) ≤
        Real.pi ^ 2 * (d : ℝ) ^ 2 / (8 * ((M : ℝ) + 1) ^ 2) by
    rcases le_total 0 e with he | he
    · exact hnonneg e he
    · rw [← neg_neg e, hellingerSq_shift_neg]
      have h := hnonneg (-e) (neg_nonneg.mpr he)
      simpa using h
  intro d hd0
  by_cases hdM : d ≤ 2 * (M : ℤ)
  · unfold hellingerSq
    have hcos := drc_hellingerAff_ge_cos M hd0 hdM
    have hquad := one_sub_cos_le_sq_div_two ((d : ℝ) * drcTheta M)
    have hrhs : ((d : ℝ) * drcTheta M) ^ 2 / 2 =
        Real.pi ^ 2 * (d : ℝ) ^ 2 / (8 * ((M : ℝ) + 1) ^ 2) := by
      unfold drcTheta
      have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden]
      ring
    linarith
  · have hd_ge : ((M : ℝ) + 1) ≤ (d : ℝ) := by
      have : (M : ℤ) + 1 ≤ d := by omega
      exact_mod_cast this
    have h1 : hellingerSq (drcPMF M) (shift (drcPMF M) d) ≤ 1 := by
      unfold hellingerSq
      linarith [hellingerAff_nonneg (drcPMF M) (shift (drcPMF M) d)]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hden : (0 : ℝ) < 8 * ((M : ℝ) + 1) ^ 2 := by positivity
    have h2 : 1 ≤ Real.pi ^ 2 * (d : ℝ) ^ 2 / (8 * ((M : ℝ) + 1) ^ 2) := by
      rw [le_div_iff₀ hden, one_mul]
      have hsq : ((M : ℝ) + 1) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact le_trans h1 h2

/-- Union-style bound `1 - ∏ a_j ≤ ∑ (1 - a_j)` for `a_j ∈ [0, 1]`. -/
lemma one_sub_prod_le_sum_one_sub {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hj0 : 0 ≤ a j := ha0 j (Finset.mem_insert_self j s)
    have hj1 : a j ≤ 1 := ha1 j (Finset.mem_insert_self j s)
    have hp0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hp1 : ∏ i ∈ s, a i ≤ 1 := by
      calc ∏ i ∈ s, a i ≤ ∏ _i ∈ s, (1 : ℝ) :=
            prod_le_prod_of_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
              (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
        _ = 1 := by simp
    have ih' := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma prodDRC_nonneg (M N : ℕ) (x : Fin N → ℤ) : 0 ≤ prodDRC M N x := by
  unfold prodDRC
  exact Finset.prod_nonneg fun j _ => drcPMF_nonneg M (x j)

lemma prodDRC_supp (M N : ℕ) {x : Fin N → ℤ} (hx : x ∉ box M N) : prodDRC M N x = 0 := by
  rw [mem_box_iff] at hx
  push Not at hx
  obtain ⟨j, hj⟩ := hx
  unfold prodDRC
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply drcPMF_supp M
  rw [Finset.mem_Icc]
  intro h
  exact not_le_of_gt (hj h.1) h.2

lemma sum_piFinset_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (s : ∀ i, Finset (α i)) (f : ∀ i, α i → ℝ) :
    ∑ x ∈ Fintype.piFinset s, ∏ i, f i (x i) = ∏ i, ∑ y ∈ s i, f i y :=
  (Finset.prod_univ_sum (t := s) (f := f)).symm

lemma prodDRC_sum_eq_one (M N : ℕ) : ∑ x ∈ box M N, prodDRC M N x = 1 := by
  unfold box prodDRC
  rw [sum_piFinset_prod]
  simp [drcPMF_sum_eq_one]

/-- Exact factorization of Hellinger affinity for the product Discrete Raised-Cosine PMF. -/
theorem prodDRC_hellingerAff_eq (M N : ℕ) (e : Fin N → ℤ) :
    hellingerAff (prodDRC M N) (shift (prodDRC M N) e) =
      ∏ j : Fin N, hellingerAff (drcPMF M) (shift (drcPMF M) (e j)) := by
  unfold hellingerAff shift prodDRC
  rw [tsum_eq_sum (s := box M N)]
  · have hterm : ∀ x : Fin N → ℤ,
        Real.sqrt ((∏ j : Fin N, drcPMF M (x j)) * (∏ j : Fin N, drcPMF M ((x - e) j))) =
          ∏ j : Fin N, Real.sqrt (drcPMF M (x j) * drcPMF M (x j - e j)) := by
      intro x
      rw [← Finset.prod_mul_distrib]
      have hsq : (∏ j : Fin N, Real.sqrt (drcPMF M (x j) * drcPMF M (x j - e j))) ^ 2 =
          ∏ j : Fin N, (drcPMF M (x j) * drcPMF M ((x - e) j)) := by
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j _
        rw [Real.sq_sqrt (mul_nonneg (drcPMF_nonneg M _) (drcPMF_nonneg M _))]
        rfl
      rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)]
    simp_rw [hterm]
    unfold box
    rw [sum_piFinset_prod (f := fun j y => Real.sqrt (drcPMF M y * drcPMF M (y - e j)))]
    apply Finset.prod_congr rfl
    intro j _
    symm
    apply tsum_eq_sum
    intro y hy
    rw [drcPMF_supp M hy, zero_mul, Real.sqrt_zero]
  · intro x hx
    have h0 : ∏ j : Fin N, drcPMF M (x j) = 0 := prodDRC_supp M N hx
    rw [h0, zero_mul, Real.sqrt_zero]

/-- **Theorem 2 (N-Dimensional Product Discrete Raised-Cosine Bound)**:
For ALL `M, N : ℕ` and ALL `e : Fin N → ℤ`,
`H²(prodDRC M N, shift (prodDRC M N) e) ≤ π² ‖e‖₂² / (8 (M + 1)²)`. -/
theorem prodDRC_hellingerSq_le (M N : ℕ) (e : Fin N → ℤ) :
    hellingerSq (prodDRC M N) (shift (prodDRC M N) e) ≤
      Real.pi ^ 2 * (∑ j : Fin N, (e j : ℝ) ^ 2) / (8 * ((M : ℝ) + 1) ^ 2) := by
  unfold hellingerSq
  rw [prodDRC_hellingerAff_eq]
  calc 1 - ∏ j : Fin N, hellingerAff (drcPMF M) (shift (drcPMF M) (e j))
      ≤ ∑ j : Fin N, (1 - hellingerAff (drcPMF M) (shift (drcPMF M) (e j))) :=
        one_sub_prod_le_sum_one_sub
          (fun j _ => hellingerAff_nonneg _ _)
          (fun j _ => drc_hellingerAff_le_one M (e j))
    _ ≤ ∑ j : Fin N, Real.pi ^ 2 * (e j : ℝ) ^ 2 / (8 * ((M : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun j _ => drc_hellingerSq_le M (e j)
    _ = Real.pi ^ 2 * (∑ j : Fin N, (e j : ℝ) ^ 2) / (8 * ((M : ℝ) + 1) ^ 2) := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Finset.mul_sum]

end FHEMinimaxFlooding

