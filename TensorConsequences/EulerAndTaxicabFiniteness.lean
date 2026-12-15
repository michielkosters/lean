module

public import Mathlib

/-!
# Simultaneous Finiteness & Exponent Bounds for Euler's Four-Term and Taxicab Equations

Assuming `Alpoge.FourTermEquation.OffLines` (`Deicyde/alpoge-dec14`,
`Arithmetic/project-12/src/Statements/FourTermEquation.lean`), we establish:

1. **Part 1 — Kronecker's Theorem, Northcott Height Gap & Uniform Non-Cyclotomic
   Simultaneous Finiteness**:
   - `logHeight_eq_zero_iff_roots_of_unity`: for any number field `F` and nonzero `x : Fin 4 → F`,
     `Height.logHeight x = 0 ↔ ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j)`.
   - `finite_projectivization_logHeight_le`: Northcott finiteness for bounded-height points in
     `Projectivization F (ι → F)`.
   - `exists_pos_height_gap`: for every number field `F`, there exists `δ > 0` such that
     `0 < Height.logHeight x → δ ≤ Height.logHeight x` for all `x : Fin 4 → F`.
   - `rat_logHeight_pos_gap`: over `ℚ`, the exact gap `Real.log 2 ≤ Height.logHeight x`.
   - `fourTerm_nonCyclotomic_simultaneous_finiteness`: for every number field `F` and
     `c : Fin 4 → F` with `∀ i, c i ≠ 0`, there exist `N₀ : ℕ` and `H₀ : ℝ` bounding every
     non-degenerate, non-cyclotomic solution `(x, N)` with `7 ≤ N`, `N ≠ 8`, and the set of
     projective pairs `([x], N) : Projectivization F (Fin 4 → F) × ℕ` is `Set.Finite`.

2. **Part 2 — Totally Real Cyclotomic Exclusion & Euler's Four-Term Equation**:
   - `totallyReal_rootOfUnity_eq_pm_one`: in any totally real number field `F`, every
     `u : F` with `IsOfFinOrder u` satisfies `u = 1 ∨ u = -1`.
   - `exists_two_term_vanishing_of_unit_coeffs`: for any `c : Fin 4 → F` with `c i ∈ {1, -1}`,
     any solution `∑ i, c i * x i ^ N = 0` whose ratios lie in `{0, 1, -1}` has a vanishing
     2-term subsum.
   - `euler_four_term_simultaneous_finiteness_totallyReal` and
     `euler_four_term_asymptotic_nonexistence_totallyReal`: simultaneous finiteness and
     asymptotic non-existence of non-degenerate Euler solutions `x₀^N + x₁^N + x₂^N = x₃^N`
     over every totally real number field `F`.
   - `euler_four_term_no_pos_rat_solutions`: over `ℚ`, with explicit computable
     `N_Euler_Q := 2 * ack 13 30`, no positive rational solutions exist for `N > N_Euler_Q`.

3. **Part 3 — Lander–Parkin–Selfridge `(N, 2, 2)` Taxicab Non-Existence & Power-Sum Injectivity**:
   - `taxicab_simultaneous_finiteness_totallyReal` and
     `taxicab_asymptotic_nonexistence_totallyReal`: simultaneous finiteness and asymptotic
     non-existence of non-degenerate `x₀^N + x₁^N = x₂^N + x₃^N` over every totally real
     number field `F`.
   - `no_nth_power_taxicab_rat`: over `ℚ`, with explicit computable
     `N_tax_Q := 2 * ack 13 30`, for all `N > N_tax_Q` and `x, y, z, w ≥ 0`,
     `x^N + y^N = z^N + w^N → (x = z ∧ y = w) ∨ (x = w ∧ y = z)`.
-/

@[expose] public section

/-! ## Verbatim `Alpoge.FourTermEquation` Interface (`Deicyde/alpoge-dec14`) -/

namespace Alpoge

noncomputable section
namespace FourTermEquation

namespace Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height Module
open IsDedekindDomain

def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

end Arithmetic.LevelSeven.NumberFieldForm

namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

end Arithmetic.PlaneOctic

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines

def Statement : Prop :=
  Bound

end FourTermEquation
end

end Alpoge

namespace TensorConsequences.EulerAndTaxicabFiniteness

/-- Explicit computable exponent cutoff for Euler's four-term equation over `ℚ`. -/
def N_Euler_Q : ℕ := 2 * ack 13 30

/-- Explicit computable exponent cutoff for the `(N, 2, 2)` taxicab equation over `ℚ`. -/
def N_tax_Q : ℕ := 2 * ack 13 30

noncomputable section

open NumberField Height Module IsDedekindDomain
open Alpoge.FourTermEquation
open Alpoge.FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm
open Alpoge.FourTermEquation.Arithmetic.PlaneOctic

/-! ## Part 1: Kronecker's Theorem, Northcott Height Gap & Simultaneous Finiteness -/

private lemma isOfFinOrder_of_logHeight₁_eq_zero {F : Type*} [Field F] [NumberField F]
    {t : F} (ht0 : t ≠ 0) (ht : Height.logHeight₁ t = 0) :
    IsOfFinOrder t := by
  have hfin : {x : F | Height.logHeight₁ x ≤ 0}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le F 0
  have hmem : ∀ k : ℕ, t ^ k ∈ {x : F | Height.logHeight₁ x ≤ 0} := fun k => by
    simp only [Set.mem_ofPred_eq, Height.logHeight₁_pow, ht, mul_zero, le_rfl]
  have hnot_inj : ¬ Function.Injective (fun k : ℕ =>
      (⟨t ^ k, hmem k⟩ : {x : F | Height.logHeight₁ x ≤ 0})) := by
    have : Finite {x : F | Height.logHeight₁ x ≤ 0} := hfin
    exact not_injective_infinite_finite _
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  have hpow_eq : t ^ i = t ^ j := congrArg Subtype.val hij_eq
  rw [isOfFinOrder_iff_pow_eq_one]
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    have heq : t ^ i * t ^ (j - i) = t ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, hpow_eq]
    exact mul_left_cancel₀ (pow_ne_zero i ht0) heq
  · exact (hij_ne rfl).elim
  · refine ⟨i - j, Nat.sub_pos_of_lt hji, ?_⟩
    have heq : t ^ j * t ^ (i - j) = t ^ j * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hji.le, mul_one, hpow_eq]
    exact mul_left_cancel₀ (pow_ne_zero j ht0) heq

private lemma absVal_eq_one_of_isOfFinOrder {F : Type*} [Field F]
    (v : AbsoluteValue F ℝ) {u : F} (hu : IsOfFinOrder u) :
    v u = 1 := by
  obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hpow : (v u) ^ n = 1 := by
    rw [← map_pow, hun, map_one]
  exact pow_eq_one_iff_of_nonneg (v.nonneg u) hn.ne' |>.mp hpow

private lemma logHeight_eq_zero_of_ratios_finOrder {F : Type*} [Field F] [NumberField F]
    {ι : Type*} [Finite ι] {x : ι → F} (hx : x ≠ 0)
    (hord : ∀ i j : ι, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j)) :
    Height.logHeight x = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : ι, x j ≠ 0 := Function.ne_iff.mp hx
  have hy0 : (x j)⁻¹ • x ≠ 0 := by simp [hj, hx]
  rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hj),
    Height.logHeight_eq_log_mulHeight, Height.mulHeight_eq hy0]
  have hsup (v : AbsoluteValue F ℝ) : ⨆ i : ι, v (((x j)⁻¹ • x) i) = 1 := by
    have : Nonempty ι := ⟨j⟩
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
      rcases hord i j hj with hi0 | hfin
      · simp [hi0]
      · exact (absVal_eq_one_of_isOfFinOrder v hfin).le
    · refine Finite.le_ciSup_of_le j ?_
      simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hj]
  have harch : (Multiset.map (fun v : AbsoluteValue F ℝ =>
      ⨆ i : ι, v (((x j)⁻¹ • x) i)) Height.AdmissibleAbsValues.archAbsVal).prod = 1 := by
    refine Multiset.prod_eq_one fun r hr => ?_
    rw [Multiset.mem_map] at hr
    rcases hr with ⟨v, _, rfl⟩
    exact hsup v
  have hnonarch : (∏ᶠ v : Height.AdmissibleAbsValues.nonarchAbsVal,
      ⨆ i : ι, v.val (((x j)⁻¹ • x) i)) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v => hsup v.val
  rw [harch, hnonarch, mul_one, Real.log_one]

/-- **Kronecker's Theorem for 4-Tuples (`logHeight = 0`):**
For any number field `F` and nonzero `x : Fin 4 → F`, `Height.logHeight x = 0` if and only if
every nonzero ratio `x i / x j` has finite multiplicative order (i.e., is a root of unity). -/
theorem logHeight_eq_zero_iff_roots_of_unity {F : Type*} [Field F] [NumberField F]
    {x : Fin 4 → F} (hx : x ≠ 0) :
    Height.logHeight x = 0 ↔
      ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j) := by
  constructor
  · intro h0 i j hj
    by_cases hi : x i = 0
    · exact Or.inl hi
    · right
      have hcomp : ![x i, x j] = x ∘ (![i, j] : Fin 2 → Fin 4) := by
        ext k
        fin_cases k <;> rfl
      have hle : Height.logHeight₁ (x i / x j) ≤ Height.logHeight x := by
        rw [Height.logHeight₁_div_eq_logHeight, hcomp]
        exact Height.logHeight_comp_le ![i, j] x
      have h10 : Height.logHeight₁ (x i / x j) = 0 :=
        le_antisymm (hle.trans h0.le) (Height.zero_le_logHeight₁ _)
      exact isOfFinOrder_of_logHeight₁_eq_zero (div_ne_zero hi hj) h10
  · exact logHeight_eq_zero_of_ratios_finOrder hx

/-- **Northcott Finiteness on Projective Space `Projectivization F (ι → F)`:**
For any number field `F`, finite index type `ι`, and height bound `B : ℝ`, the set of
projective points of logarithmic height at most `B` is finite. -/
theorem finite_projectivization_logHeight_le {F : Type*} [Field F] [NumberField F]
    {ι : Type*} [Finite ι] (B : ℝ) :
    {p : Projectivization F (ι → F) | Projectivization.logHeight p ≤ B}.Finite := by
  classical
  let S : Set F := {a : F | Height.logHeight₁ a ≤ B}
  have hS : S.Finite := NumberField.finite_setOfPred_logHeight₁_le F B
  have : Finite S := hS
  let T : Set (ι → F) := {w : ι → F | ∀ i, w i ∈ S}
  have hT : T.Finite := by
    have : Finite (ι → S) := Pi.finite
    let f : (ι → S) → (ι → F) := fun g i => (g i).1
    refine (Set.finite_range f).subset fun w hw => ?_
    exact ⟨fun i => ⟨w i, hw i⟩, rfl⟩
  let proj : (ι → F) → Option (Projectivization F (ι → F)) :=
    fun w => if hw : w ≠ 0 then some (Projectivization.mk F w hw) else none
  have hImg : (some '' {p : Projectivization F (ι → F) |
      Projectivization.logHeight p ≤ B}).Finite := by
    refine (hT.image proj).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have hv : p.rep ≠ 0 := p.rep_ne_zero
    obtain ⟨k, hk⟩ : ∃ k : ι, p.rep k ≠ 0 := Function.ne_iff.mp hv
    let c : F := (p.rep k)⁻¹
    have hc : c ≠ 0 := inv_ne_zero hk
    let w : ι → F := c • p.rep
    have hw : w ≠ 0 := by simp [w, hc, hv]
    have hwT : w ∈ T := fun i => by
      have hcomp : ![p.rep i, p.rep k] = p.rep ∘ (![i, k] : Fin 2 → ι) := by
        ext m
        fin_cases m <;> rfl
      have hle : Height.logHeight₁ (w i) ≤ Projectivization.logHeight p := by
        calc Height.logHeight₁ (w i)
            = Height.logHeight₁ (p.rep i / p.rep k) := by
              simp [w, c, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
          _ = Height.logHeight ![p.rep i, p.rep k] := Height.logHeight₁_div_eq_logHeight _ _
          _ ≤ Height.logHeight p.rep := by
              rw [hcomp]
              exact Height.logHeight_comp_le ![i, k] p.rep
          _ = Projectivization.logHeight p := by
              rw [← Projectivization.logHeight_mk hv, p.mk_rep]
      exact hle.trans hp
    have hmk : Projectivization.mk F w hw = p := by
      calc Projectivization.mk F w hw
          = Projectivization.mk F p.rep hv := by
            rw [Projectivization.mk_eq_mk_iff']
            exact ⟨Units.mk0 c hc, rfl⟩
        _ = p := p.mk_rep
    refine ⟨w, hwT, ?_⟩
    dsimp only [proj]
    split_ifs
    rw [hmk]
  exact hImg.of_finite_image (Option.some_injective _).injOn

/-- **Northcott Positive Height Gap for Number Fields:**
For every number field `F`, there exists `δ > 0` such that every tuple `x : Fin 4 → F`
with positive logarithmic height satisfies `δ ≤ Height.logHeight x`. -/
theorem exists_pos_height_gap (F : Type*) [Field F] [NumberField F] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 4 → F, 0 < Height.logHeight x → δ ≤ Height.logHeight x := by
  let S : Set (Projectivization F (Fin 4 → F)) :=
    {p | Projectivization.logHeight p ≤ 1} ∩ {p | 0 < Projectivization.logHeight p}
  have hS : S.Finite := (finite_projectivization_logHeight_le 1).inter_of_left _
  let Fset : Finset (Projectivization F (Fin 4 → F)) := hS.toFinset
  by_cases hne : Fset.Nonempty
  · let δ : ℝ := min 1 (Fset.inf' hne Projectivization.logHeight)
    refine ⟨δ, lt_min zero_lt_one ?_, fun x hx => ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro p hp
      exact (hS.mem_toFinset.mp hp).2
    · have hx0 : x ≠ 0 := by
        rintro rfl
        simp at hx
      let p : Projectivization F (Fin 4 → F) := Projectivization.mk F x hx0
      have hp_eq : Projectivization.logHeight p = Height.logHeight x :=
        Projectivization.logHeight_mk hx0
      by_cases h1 : Height.logHeight x ≤ 1
      · have hpF : p ∈ Fset := hS.mem_toFinset.mpr ⟨by simpa [hp_eq] using h1, by simpa [hp_eq] using hx⟩
        exact (min_le_right _ _).trans (hp_eq ▸ Finset.inf'_le Projectivization.logHeight hpF)
      · exact (min_le_left _ _).trans (not_le.mp h1).le
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    by_contra! hlt
    have hpF : Projectivization.mk F x hx0 ∈ Fset :=
      hS.mem_toFinset.mpr ⟨by simpa [Projectivization.logHeight_mk hx0] using hlt.le,
        by simpa [Projectivization.logHeight_mk hx0] using hx⟩
    exact hne ⟨_, hpF⟩

/-- **Exact Height Gap `log 2` over `ℚ`:**
Every tuple `x : Fin 4 → ℚ` with positive logarithmic height satisfies
`Real.log 2 ≤ Height.logHeight x`. -/
theorem rat_logHeight_pos_gap (x : Fin 4 → ℚ) (hx : 0 < Height.logHeight x) :
    Real.log 2 ≤ Height.logHeight x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  let D : ℕ := ∏ i : Fin 4, (x i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (x i).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let z : Fin 4 → ℤ := fun i => (x i).num * ((D / (x i).den : ℕ) : ℤ)
  have hz_cast : (((↑) : ℤ → ℚ) ∘ z) = (D : ℚ) • x := by
    ext i
    have hd_dvd : (x i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
    have hden_ne : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).den_nz
    simp only [Function.comp_apply, z, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
    rw [Nat.cast_div hd_dvd hden_ne, ← mul_div_assoc, mul_comm ((x i).num : ℚ),
      mul_div_assoc, Rat.num_div_den]
  have hz0 : z ≠ 0 := by
    intro h
    apply hx0
    have hcast : (((↑) : ℤ → ℚ) ∘ z) = 0 := by
      ext i
      simp [h]
    rw [hz_cast] at hcast
    exact (smul_eq_zero_iff_right hD_ne).mp hcast
  obtain ⟨y, hy_eq, hy_gcd⟩ := Finset.extract_gcd z (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  let g : ℤ := Finset.univ.gcd z
  have hg_ne : g ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
    exact (Finset.gcd_ne_zero_iff).mpr ⟨i, Finset.mem_univ i, hi⟩
  have hsmul : ((g : ℚ) / (D : ℚ)) • (((↑) : ℤ → ℚ) ∘ y) = x := by
    ext i
    have hzi : (z i : ℚ) = (g : ℚ) * (y i : ℚ) := by
      exact_mod_cast hy_eq i (Finset.mem_univ i)
    have hDx : (D : ℚ) * x i = (z i : ℚ) := by
      simpa [Function.comp_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hz_cast i).symm
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [div_mul_eq_mul_div, ← hzi, ← hDx, mul_div_cancel_left₀ _ hD_ne]
  have hc_ne : (g : ℚ) / (D : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hg_ne) hD_ne
  have hlog_eq : Height.logHeight x = Real.log ↑(⨆ i : Fin 4, |y i|) := by
    rw [← hsmul, Height.logHeight_smul_eq_logHeight _ hc_ne]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hy_gcd
  have hy0 : y ≠ 0 := by
    intro h
    apply hx0
    rw [← hsmul]
    ext i
    simp [h]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy0
  have h1_le : (1 : ℤ) ≤ ⨆ i : Fin 4, |y i| := by
    have hpos : (1 : ℤ) ≤ |y i₀| := Int.one_le_abs hi₀
    exact hpos.trans (Finite.le_ciSup_of_le i₀ le_rfl)
  have h_ne_one : (⨆ i : Fin 4, |y i|) ≠ 1 := by
    intro heq
    rw [hlog_eq, heq, Int.cast_one, Real.log_one] at hx
    exact lt_irrefl 0 hx
  have h2_le : (2 : ℤ) ≤ ⨆ i : Fin 4, |y i| := by omega
  rw [hlog_eq]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h2_le)

/-- The right-hand side of `Alpoge.FourTermEquation.Arithmetic.PlaneOctic.HeightLe 29 N c x`,
which depends only on `F` and `c` (and not on `N` or `x`). -/
def planeOcticRHS (F : Type) [Field F] [NumberField F] (c : Fin 4 → F) : ℝ :=
  Height.logHeight c⁻¹ +
    (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
     ack 13 (finrank ℚ F + 29) * (1 + Real.log |(discr F : ℝ)|))

/-- **Uniform Simultaneous Finiteness for Non-Cyclotomic Four-Term Solutions:**
Assuming `Alpoge.FourTermEquation.Arithmetic.PlaneOctic.OffLines`, for every number field `F`
and every coefficient tuple `c : Fin 4 → F` with `∀ i, c i ≠ 0`, there exist `N₀ : ℕ` and
`H₀ : ℝ` such that every non-degenerate, non-cyclotomic solution `(x, N)` to
`∑ i, c i * x i ^ N = 0` with `7 ≤ N` and `N ≠ 8` satisfies `N ≤ N₀ ∧ Height.logHeight x ≤ H₀`,
and the set of projective pairs `([x], N) : Projectivization F (Fin 4 → F) × ℕ` is finite. -/
theorem fourTerm_nonCyclotomic_simultaneous_finiteness
    (hOff : OffLines) (F : Type) [Field F] [NumberField F]
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    ∃ N₀ : ℕ, ∃ H₀ : ℝ,
      (∀ (N : ℕ) (x : Fin 4 → F), 7 ≤ N → N ≠ 8 →
        ∑ i, c i * x i ^ N = 0 →
        (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) →
        (¬ ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j)) →
        N ≤ N₀ ∧ Height.logHeight x ≤ H₀) ∧
      {p : Projectivization F (Fin 4 → F) × ℕ |
        7 ≤ p.2 ∧ p.2 ≠ 8 ∧
        ∃ (x : Fin 4 → F) (hx : x ≠ 0),
          Projectivization.mk F x hx = p.1 ∧
          ∑ i, c i * x i ^ p.2 = 0 ∧
          (∀ i j, i ≠ j → c i * x i ^ p.2 + c j * x j ^ p.2 ≠ 0) ∧
          (¬ ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j))}.Finite := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_height_gap F
  let B : ℝ := planeOcticRHS F c
  let N₀ : ℕ := Nat.floor (B / δ)
  let H₀ : ℝ := B / 7
  have hbound : ∀ (N : ℕ) (x : Fin 4 → F), 7 ≤ N → N ≠ 8 →
      ∑ i, c i * x i ^ N = 0 →
      (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) →
      (¬ ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j)) →
      N ≤ N₀ ∧ Height.logHeight x ≤ H₀ := by
    intro N x hN7 hN8 hsum hnondeg hnoncyc
    have hx0 : x ≠ 0 := by
      intro h0
      apply hnoncyc
      intro i j hj
      exact (hj (congrFun h0 j)).elim
    have hlog_ne : Height.logHeight x ≠ 0 := by
      intro h0
      exact hnoncyc ((logHeight_eq_zero_iff_roots_of_unity hx0).mp h0)
    have hlog_pos : 0 < Height.logHeight x :=
      lt_of_le_of_ne (Height.logHeight_nonneg x) (Ne.symm hlog_ne)
    have hδ_le : δ ≤ Height.logHeight x := hδ x hlog_pos
    have hHeightLe : (N : ℝ) * Height.logHeight x ≤ B :=
      hOff F N hN7 hN8 c x hc hsum hnondeg
    have hN_le : N ≤ N₀ := by
      have hN_real : (N : ℝ) ≤ B / δ := by
        rw [le_div_iff₀ hδ_pos]
        exact (mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg N)).trans hHeightLe
      exact Nat.le_floor hN_real
    have hH_le : Height.logHeight x ≤ H₀ := by
      have h7 : (7 : ℝ) * Height.logHeight x ≤ B := by
        have h7_le : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN7
        exact (mul_le_mul_of_nonneg_right h7_le hlog_pos.le).trans hHeightLe
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 7)).mpr (by linarith)
    exact ⟨hN_le, hH_le⟩
  refine ⟨N₀, H₀, hbound, ?_⟩
  have hProjFin : {p : Projectivization F (Fin 4 → F) | Projectivization.logHeight p ≤ H₀}.Finite :=
    finite_projectivization_logHeight_le H₀
  have hNatFin : {N : ℕ | N ≤ N₀}.Finite := Set.finite_le_nat N₀
  refine (hProjFin.prod hNatFin).subset ?_
  rintro ⟨p, N⟩ ⟨hN7, hN8, x, hx, rfl, hsum, hnondeg, hnoncyc⟩
  obtain ⟨hN_le, hH_le⟩ := hbound N x hN7 hN8 hsum hnondeg hnoncyc
  refine ⟨?_, hN_le⟩
  simpa [Projectivization.logHeight_mk hx] using hH_le

/-! ## Part 2: Totally Real Cyclotomic Exclusion & Euler's Four-Term Equation -/

/-- **Roots of Unity in Totally Real Number Fields:**
In any totally real number field `F`, every element of finite multiplicative order is `1` or `-1`. -/
theorem totallyReal_rootOfUnity_eq_pm_one {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {u : F} (hu : IsOfFinOrder u) :
    u = 1 ∨ u = -1 := by
  have hnr : 0 < NumberField.InfinitePlace.nrRealPlaces F := by
    rw [← NumberField.IsTotallyReal.finrank]
    exact Module.finrank_pos
  classical
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hnr
  let φ : F →+* ℂ := w.val.embedding
  have hreal : ComplexEmbedding.IsReal φ :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φ
  have him : (φ u).im = 0 := by
    have hstar : star (φ u) = φ u := by
      have := ComplexEmbedding.isReal_iff.mp hreal
      exact RingHom.congr_fun this u
    simpa [Complex.star_def, Complex.conj_eq_iff_im] using hstar
  obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hpow : (φ u).re ^ n = 1 := by
    have hφpow : (φ u) ^ n = 1 := by rw [← map_pow, hun, map_one]
    have hcoe : (φ u) = ((φ u).re : ℂ) := Complex.ext rfl him
    rw [hcoe] at hφpow
    exact_mod_cast hφpow
  have habs : |(φ u).re| = 1 := by
    have habspow : |(φ u).re| ^ n = 1 := by
      rw [← abs_pow, hpow, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn.ne').mp habspow
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
  · left
    apply φ.injective
    exact Complex.ext (by simpa using h1) (by simpa using him)
  · right
    apply φ.injective
    exact Complex.ext (by simpa using hm1) (by simpa using him)

/-- **Uniform 2-Term Vanishing for `{0, 1, -1}`-Solutions in Characteristic Zero:**
Any 4-tuple `t : Fin 4 → F` over a field of characteristic `0` with `t i ∈ {0, 1, -1}` and
`∑ i, t i = 0` must contain two distinct indices `i ≠ j` with `t i + t j = 0`. -/
private lemma exists_pair_add_eq_zero_of_mem_zero_one_neg_one {F : Type*} [Field F] [CharZero F]
    (t : Fin 4 → F) (ht : ∀ i : Fin 4, t i = 0 ∨ t i = 1 ∨ t i = -1)
    (hsum : ∑ i : Fin 4, t i = 0) :
    ∃ i j : Fin 4, i ≠ j ∧ t i + t j = 0 := by
  classical
  by_contra! hno
  have hno_zero : ∀ i j : Fin 4, i ≠ j → t i = 0 → t j ≠ 0 := fun i j hij hi hj =>
    hno i j hij (by rw [hi, hj, add_zero])
  have hno_opp : ∀ i j : Fin 4, i ≠ j → t i = 1 → t j ≠ -1 := fun i j hij hi hj =>
    hno i j hij (by rw [hi, hj, add_neg_cancel])
  by_cases h1 : ∃ i : Fin 4, t i = 1
  · obtain ⟨i₁, hi₁⟩ := h1
    have hno_m1 : ∀ j : Fin 4, t j ≠ -1 := fun j => by
      by_cases hij : i₁ = j
      · subst hij; rw [hi₁]; norm_num
      · exact hno_opp i₁ j hij hi₁
    have h01 : ∀ i : Fin 4, t i = 0 ∨ t i = 1 := fun i =>
      (ht i).elim Or.inl fun h => h.elim Or.inr fun hm => (hno_m1 i hm).elim
    let c : Fin 4 → ℕ := fun i => if t i = 1 then 1 else 0
    have hc_cast : ∀ i : Fin 4, (c i : F) = t i := fun i => by
      rcases h01 i with h | h
      · simp [c, h]
      · simp [c, h]
    have hsum_nat : ∑ i : Fin 4, c i = 0 := by
      rw [← Nat.cast_eq_zero (R := F), Nat.cast_sum]
      simpa [hc_cast] using hsum
    have hc_all0 : ∀ i : Fin 4, c i = 0 := fun i =>
      Finset.sum_eq_zero_iff.mp hsum_nat i (Finset.mem_univ i)
    have hc1 : c i₁ = 1 := by simp [c, hi₁]
    have hc0 : c i₁ = 0 := hc_all0 i₁
    omega
  · push Not at h1
    have h0m1 : ∀ i : Fin 4, t i = 0 ∨ t i = -1 := fun i =>
      (ht i).elim Or.inl fun h => h.elim (fun h1i => (h1 i h1i).elim) Or.inr
    have hm1_ex : ∃ i : Fin 4, t i = -1 := by
      by_contra hno_m1
      push Not at hno_m1
      have ht0 : t 0 = 0 := (h0m1 0).resolve_right (hno_m1 0)
      have ht1 : t 1 = 0 := (h0m1 1).resolve_right (hno_m1 1)
      exact hno_zero 0 1 (by decide) ht0 ht1
    obtain ⟨i₁, hi₁⟩ := hm1_ex
    let c : Fin 4 → ℕ := fun i => if t i = -1 then 1 else 0
    have hc_cast : ∀ i : Fin 4, (c i : F) = -t i := fun i => by
      rcases h0m1 i with h | h
      · simp [c, h]
      · simp [c, h]
    have hsum_nat : ∑ i : Fin 4, c i = 0 := by
      rw [← Nat.cast_eq_zero (R := F), Nat.cast_sum]
      simp [hc_cast, Finset.sum_neg_distrib, hsum]
    have hc_all0 : ∀ i : Fin 4, c i = 0 := fun i =>
      Finset.sum_eq_zero_iff.mp hsum_nat i (Finset.mem_univ i)
    have hc1 : c i₁ = 1 := by simp [c, hi₁]
    have hc0 : c i₁ = 0 := hc_all0 i₁
    omega

/-- **Uniform Cyclotomic Exclusion for `{±1}`-Coefficient Four-Term Equations:**
For any field `F` of characteristic `0`, any `c : Fin 4 → F` with `∀ i, c i = 1 ∨ c i = -1`,
and any nonzero `x : Fin 4 → F` satisfying `∑ i, c i * x i ^ N = 0`, if all ratios
`x i / x j` lie in `{0, 1, -1}`, then there is a vanishing 2-term subsum. -/
theorem exists_two_term_vanishing_of_unit_coeffs {F : Type*} [Field F] [CharZero F]
    (c : Fin 4 → F) (hc : ∀ i, c i = 1 ∨ c i = -1)
    (N : ℕ) (x : Fin 4 → F) (hx : x ≠ 0)
    (hsum : ∑ i, c i * x i ^ N = 0)
    (hrat : ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ x i / x j = 1 ∨ x i / x j = -1) :
    ∃ i j : Fin 4, i ≠ j ∧ c i * x i ^ N + c j * x j ^ N = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, x k ≠ 0 := Function.ne_iff.mp hx
  have hkN : x k ^ N ≠ 0 := pow_ne_zero N hk
  let t : Fin 4 → F := fun i => c i * (x i / x k) ^ N
  have ht_mem : ∀ i : Fin 4, t i = 0 ∨ t i = 1 ∨ t i = -1 := fun i => by
    have hpow : (x i / x k) ^ N = 0 ∨ (x i / x k) ^ N = 1 ∨ (x i / x k) ^ N = -1 := by
      rcases hrat i k hk with hi0 | h1 | hm1
      · by_cases hN0 : N = 0
        · right; left; simp [hN0]
        · left; simp [hi0, zero_pow hN0]
      · right; left; rw [h1, one_pow]
      · rw [hm1]
        rcases Nat.even_or_odd N with hE | hO
        · right; left; exact hE.neg_one_pow
        · right; right; exact hO.neg_one_pow
    rcases hc i with hci | hci <;> rcases hpow with hp | hp | hp <;> simp [t, hci, hp]
  have ht_sum : ∑ i : Fin 4, t i = 0 := by
    have hmul : (∑ i : Fin 4, t i) * x k ^ N = ∑ i : Fin 4, c i * x i ^ N := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [t, div_pow, mul_assoc, div_mul_cancel₀ _ hkN]
    rw [hsum] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hkN
  obtain ⟨i, j, hij, hij_sum⟩ :=
    exists_pair_add_eq_zero_of_mem_zero_one_neg_one t ht_mem ht_sum
  refine ⟨i, j, hij, ?_⟩
  calc c i * x i ^ N + c j * x j ^ N
      = (t i + t j) * x k ^ N := by
        simp only [t, add_mul, div_pow, mul_assoc, div_mul_cancel₀ _ hkN]
    _ = 0 := by rw [hij_sum, zero_mul]

/-- Any non-degenerate `{±1}`-coefficient 4-term solution over a totally real number field
cannot be cyclotomic. -/
private lemma nonDegenerate_unitCoeffs_nonCyclotomic_totallyReal
    {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (c : Fin 4 → F) (hc : ∀ i, c i = 1 ∨ c i = -1)
    {N : ℕ} {x : Fin 4 → F}
    (hsum : ∑ i, c i * x i ^ N = 0)
    (hnondeg : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) :
    ¬ ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ IsOfFinOrder (x i / x j) := by
  intro hcyc
  have hx0 : x ≠ 0 := by
    intro h0
    have hcontra := hnondeg 0 1 (by decide)
    have hx0' : x 0 = 0 := congrFun h0 0
    have hx1' : x 1 = 0 := congrFun h0 1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · -- Wait: if N = 0, x i ^ 0 = 1, so c i * 1 + c j * 1 might be nonzero;
      -- actually if x = 0 and N = 0, ∑ c i = 0, so c has two cancelling entries!
      have hsum0 : ∑ i : Fin 4, c i = 0 := by simpa using hsum
      obtain ⟨i, j, hij, hij0⟩ :=
        exists_pair_add_eq_zero_of_mem_zero_one_neg_one c (fun i => Or.inr (hc i)) hsum0
      exact hnondeg i j hij (by simpa using hij0)
    · exact hcontra (by simp [hx0', hx1', zero_pow hN.ne'])
  have hrat : ∀ i j : Fin 4, x j ≠ 0 → x i = 0 ∨ x i / x j = 1 ∨ x i / x j = -1 := by
    intro i j hj
    rcases hcyc i j hj with hi0 | hfin
    · exact Or.inl hi0
    · exact Or.inr (totallyReal_rootOfUnity_eq_pm_one hfin)
  obtain ⟨i, j, hij, hzero⟩ := exists_two_term_vanishing_of_unit_coeffs c hc N x hx0 hsum hrat
  exact hnondeg i j hij hzero

private def cEuler (F : Type*) [Field F] : Fin 4 → F := ![1, 1, 1, -1]

private lemma cEuler_unit {F : Type*} [Field F] (i : Fin 4) :
    cEuler F i = 1 ∨ cEuler F i = -1 := by
  fin_cases i <;> simp [cEuler]

private lemma cEuler_ne_zero {F : Type*} [Field F] (i : Fin 4) :
    cEuler F i ≠ 0 := by
  rcases cEuler_unit (F := F) i with h | h <;> simp [h]

private lemma euler_sum_iff {F : Type*} [Field F] {N : ℕ} {x : Fin 4 → F} :
    ∑ i, cEuler F i * x i ^ N = 0 ↔ x 0 ^ N + x 1 ^ N + x 2 ^ N = x 3 ^ N := by
  have hc0 : cEuler F 0 = 1 := rfl
  have hc1 : cEuler F 1 = 1 := rfl
  have hc2 : cEuler F 2 = 1 := rfl
  have hc3 : cEuler F 3 = -1 := rfl
  rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3, one_mul, one_mul, one_mul, neg_mul]
  constructor <;> intro h <;> linear_combination h

private lemma euler_nondeg_iff {F : Type*} [Field F] {N : ℕ} {x : Fin 4 → F} :
    (∀ i j, i ≠ j → cEuler F i * x i ^ N + cEuler F j * x j ^ N ≠ 0) ↔
      (x 0 ^ N + x 1 ^ N ≠ 0 ∧ x 0 ^ N + x 2 ^ N ≠ 0 ∧ x 1 ^ N + x 2 ^ N ≠ 0 ∧
       x 0 ^ N ≠ x 3 ^ N ∧ x 1 ^ N ≠ x 3 ^ N ∧ x 2 ^ N ≠ x 3 ^ N) := by
  have hc0 : cEuler F 0 = 1 := rfl
  have hc1 : cEuler F 1 = 1 := rfl
  have hc2 : cEuler F 2 = 1 := rfl
  have hc3 : cEuler F 3 = -1 := rfl
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := h 0 1 (by decide); rwa [hc0, hc1, one_mul, one_mul] at this
    · have := h 0 2 (by decide); rwa [hc0, hc2, one_mul, one_mul] at this
    · have := h 1 2 (by decide); rwa [hc1, hc2, one_mul, one_mul] at this
    · intro heq; apply h 0 3 (by decide); rw [hc0, hc3, heq]; ring
    · intro heq; apply h 1 3 (by decide); rw [hc1, hc3, heq]; ring
    · intro heq; apply h 2 3 (by decide); rw [hc2, hc3, heq]; ring
  · rintro ⟨h01, h02, h12, h03, h13, h23⟩ i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    · exact (hij rfl).elim
    · rw [hc0, hc1, one_mul, one_mul]; exact h01
    · rw [hc0, hc2, one_mul, one_mul]; exact h02
    · rw [hc0, hc3, one_mul, neg_mul]; intro h; exact h03 (by linear_combination h)
    · rw [hc1, hc0, one_mul, one_mul, add_comm]; exact h01
    · exact (hij rfl).elim
    · rw [hc1, hc2, one_mul, one_mul]; exact h12
    · rw [hc1, hc3, one_mul, neg_mul]; intro h; exact h13 (by linear_combination h)
    · rw [hc2, hc0, one_mul, one_mul, add_comm]; exact h02
    · rw [hc2, hc1, one_mul, one_mul, add_comm]; exact h12
    · exact (hij rfl).elim
    · rw [hc2, hc3, one_mul, neg_mul]; intro h; exact h23 (by linear_combination h)
    · rw [hc3, hc0, neg_mul, one_mul]; intro h; exact h03 (by linear_combination h)
    · rw [hc3, hc1, neg_mul, one_mul]; intro h; exact h13 (by linear_combination h)
    · rw [hc3, hc2, neg_mul, one_mul]; intro h; exact h23 (by linear_combination h)
    · exact (hij rfl).elim

/-- **Simultaneous Finiteness for Euler's Four-Term Equation over Totally Real Number Fields:**
Assuming `OffLines`, for every totally real number field `F`, there exist `N₀ : ℕ` and `H₀ : ℝ`
bounding all non-degenerate solutions `(x, N)` to `x₀^N + x₁^N + x₂^N = x₃^N` with `7 ≤ N`,
`N ≠ 8`, and the set of projective pairs `([x], N) : Projectivization F (Fin 4 → F) × ℕ` is
`Set.Finite`. -/
theorem euler_four_term_simultaneous_finiteness_totallyReal
    (hOff : OffLines) (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∃ H₀ : ℝ,
      (∀ (N : ℕ) (x : Fin 4 → F), 7 ≤ N → N ≠ 8 →
        x 0 ^ N + x 1 ^ N + x 2 ^ N = x 3 ^ N →
        x 0 ^ N + x 1 ^ N ≠ 0 → x 0 ^ N + x 2 ^ N ≠ 0 → x 1 ^ N + x 2 ^ N ≠ 0 →
        x 0 ^ N ≠ x 3 ^ N → x 1 ^ N ≠ x 3 ^ N → x 2 ^ N ≠ x 3 ^ N →
        N ≤ N₀ ∧ Height.logHeight x ≤ H₀) ∧
      {p : Projectivization F (Fin 4 → F) × ℕ |
        7 ≤ p.2 ∧ p.2 ≠ 8 ∧
        ∃ (x : Fin 4 → F) (hx : x ≠ 0),
          Projectivization.mk F x hx = p.1 ∧
          x 0 ^ p.2 + x 1 ^ p.2 + x 2 ^ p.2 = x 3 ^ p.2 ∧
          x 0 ^ p.2 + x 1 ^ p.2 ≠ 0 ∧ x 0 ^ p.2 + x 2 ^ p.2 ≠ 0 ∧ x 1 ^ p.2 + x 2 ^ p.2 ≠ 0 ∧
          x 0 ^ p.2 ≠ x 3 ^ p.2 ∧ x 1 ^ p.2 ≠ x 3 ^ p.2 ∧ x 2 ^ p.2 ≠ x 3 ^ p.2}.Finite := by
  obtain ⟨N₀, H₀, hbound, hfin⟩ :=
    fourTerm_nonCyclotomic_simultaneous_finiteness hOff F (cEuler F) cEuler_ne_zero
  refine ⟨N₀, H₀, ?_, ?_⟩
  · intro N x hN7 hN8 hsum h01 h02 h12 h03 h13 h23
    have hsum' : ∑ i, cEuler F i * x i ^ N = 0 := euler_sum_iff.mpr hsum
    have hnondeg' : ∀ i j, i ≠ j → cEuler F i * x i ^ N + cEuler F j * x j ^ N ≠ 0 :=
      euler_nondeg_iff.mpr ⟨h01, h02, h12, h03, h13, h23⟩
    have hnoncyc :=
      nonDegenerate_unitCoeffs_nonCyclotomic_totallyReal (cEuler F) cEuler_unit hsum' hnondeg'
    exact hbound N x hN7 hN8 hsum' hnondeg' hnoncyc
  · refine hfin.subset ?_
    rintro ⟨p, N⟩ ⟨hN7, hN8, x, hx, hmk, hsum, h01, h02, h12, h03, h13, h23⟩
    have hsum' : ∑ i, cEuler F i * x i ^ N = 0 := euler_sum_iff.mpr hsum
    have hnondeg' : ∀ i j, i ≠ j → cEuler F i * x i ^ N + cEuler F j * x j ^ N ≠ 0 :=
      euler_nondeg_iff.mpr ⟨h01, h02, h12, h03, h13, h23⟩
    exact ⟨hN7, hN8, x, hx, hmk, hsum', hnondeg',
      nonDegenerate_unitCoeffs_nonCyclotomic_totallyReal (cEuler F) cEuler_unit hsum' hnondeg'⟩

/-- **Asymptotic Non-Existence for Euler's Four-Term Equation over Totally Real Number Fields:**
Assuming `OffLines`, for every totally real number field `F`, there exists `N₀ : ℕ` such that
for all `N ≥ N₀`, there are no non-degenerate solutions to `x₀^N + x₁^N + x₂^N = x₃^N` in `F`. -/
theorem euler_four_term_asymptotic_nonexistence_totallyReal
    (hOff : OffLines) (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ x : Fin 4 → F,
      x 0 ^ N + x 1 ^ N + x 2 ^ N = x 3 ^ N →
      x 0 ^ N + x 1 ^ N ≠ 0 → x 0 ^ N + x 2 ^ N ≠ 0 → x 1 ^ N + x 2 ^ N ≠ 0 →
      x 0 ^ N ≠ x 3 ^ N → x 1 ^ N ≠ x 3 ^ N → x 2 ^ N ≠ x 3 ^ N → False := by
  obtain ⟨N₁, _, hbound, _⟩ := euler_four_term_simultaneous_finiteness_totallyReal hOff F
  refine ⟨max (N₁ + 1) 9, fun N hN x hsum h01 h02 h12 h03 h13 h23 => ?_⟩
  have hN7 : 7 ≤ N := by omega
  have hN8 : N ≠ 8 := by omega
  have hle := (hbound N x hN7 hN8 hsum h01 h02 h12 h03 h13 h23).1
  omega

private lemma planeOcticRHS_rat_unit_coeffs (c : Fin 4 → ℚ) (hc : ∀ i, c i = 1 ∨ c i = -1) :
    planeOcticRHS ℚ c = (ack 13 30 : ℝ) := by
  have hc0 : c⁻¹ ≠ 0 := by
    intro h
    have h0 : (c 0)⁻¹ = 0 := congrFun h 0
    rcases hc 0 with h1 | h1 <;> norm_num [h1] at h0
  have hc_log : Height.logHeight c⁻¹ = 0 := by
    refine logHeight_eq_zero_of_ratios_finOrder hc0 fun i j _ => ?_
    right
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, zero_lt_two, ?_⟩
    have hci : c⁻¹ i = 1 ∨ c⁻¹ i = -1 := by
      rcases hc i with h | h <;> simp [h]
    have hcj : c⁻¹ j = 1 ∨ c⁻¹ j = -1 := by
      rcases hc j with h | h <;> simp [h]
    rcases hci with h1 | h1 <;> rcases hcj with h2 | h2 <;> norm_num [h1, h2]
  have hcount : (count fun v : HeightOneSpectrum (𝓞 ℚ) => ∃ i, v.valuation ℚ (c i) ≠ 1) = 0 := by
    have hP : (fun v : HeightOneSpectrum (𝓞 ℚ) => ∃ i, v.valuation ℚ (c i) ≠ 1) = fun _ => False := by
      ext v
      simp only [iff_false, not_exists, not_not]
      intro i
      rcases hc i with h | h <;> simp [h]
    rw [hP]
    simp [count]
  have hrank : finrank ℚ ℚ + 29 = 30 := by simp
  have hdiscr : Real.log |(discr ℚ : ℝ)| = 0 := by
    rw [NumberField.discr_rat]
    simp
  simp only [planeOcticRHS, hc_log, hcount, hrank, hdiscr, mul_zero, zero_add, add_zero, mul_one]

private lemma rat_exponent_bound_of_unit_coeffs
    (hOff : OffLines) (c : Fin 4 → ℚ) (hc : ∀ i, c i = 1 ∨ c i = -1)
    {N : ℕ} (hN_gt : 2 * ack 13 30 < N) (x : Fin 4 → ℚ)
    (hsum : ∑ i, c i * x i ^ N = 0)
    (hnondeg : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) : False := by
  have hack_gt : 43 < ack 13 30 := lt_of_eq_of_lt (by norm_num) (add_lt_ack 13 30)
  have hN7 : 7 ≤ N := by omega
  have hN8 : N ≠ 8 := by omega
  have hc0 : ∀ i, c i ≠ 0 := fun i => by rcases hc i with h | h <;> simp [h]
  have hnoncyc :=
    nonDegenerate_unitCoeffs_nonCyclotomic_totallyReal c hc hsum hnondeg
  have hx0 : x ≠ 0 := fun h0 => hnoncyc (fun i j hj => (hj (congrFun h0 j)).elim)
  have hlog_ne : Height.logHeight x ≠ 0 := fun h0 =>
    hnoncyc ((logHeight_eq_zero_iff_roots_of_unity hx0).mp h0)
  have hlog_pos : 0 < Height.logHeight x :=
    lt_of_le_of_ne (Height.logHeight_nonneg x) (Ne.symm hlog_ne)
  have hgap : Real.log 2 ≤ Height.logHeight x := rat_logHeight_pos_gap x hlog_pos
  have hHeightLe : (N : ℝ) * Height.logHeight x ≤ planeOcticRHS ℚ c :=
    hOff ℚ N hN7 hN8 c x hc0 hsum hnondeg
  rw [planeOcticRHS_rat_unit_coeffs c hc] at hHeightLe
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hN_mul : (N : ℝ) * (1 / 2 : ℝ) < (ack 13 30 : ℝ) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc (N : ℝ) * (1 / 2 : ℝ)
        < (N : ℝ) * Real.log 2 := mul_lt_mul_of_pos_left hlog2 hN_pos
      _ ≤ (N : ℝ) * Height.logHeight x := mul_le_mul_of_nonneg_left hgap hN_pos.le
      _ ≤ (ack 13 30 : ℝ) := hHeightLe
  have hN_lt : (N : ℝ) < (2 * ack 13 30 : ℕ) := by
    push_cast
    linarith
  have hN_lt_nat : N < 2 * ack 13 30 := by exact_mod_cast hN_lt
  omega

/-- **Explicit Non-Existence of Positive Rational Euler Solutions (`N > N_Euler_Q`):**
Assuming `OffLines`, for all `N > N_Euler_Q` (`= 2 * ack 13 30`), there are no positive
rational solutions `x₀, x₁, x₂, x₃ > 0` to `x₀^N + x₁^N + x₂^N = x₃^N`. -/
theorem euler_four_term_no_pos_rat_solutions
    (hOff : OffLines) {N : ℕ} (hN : N_Euler_Q < N)
    (x : Fin 4 → ℚ) (hx : ∀ i, 0 < x i) :
    x 0 ^ N + x 1 ^ N + x 2 ^ N ≠ x 3 ^ N := by
  intro hsum
  have hpow_pos : ∀ i : Fin 4, 0 < x i ^ N := fun i => pow_pos (hx i) N
  have h01 : x 0 ^ N + x 1 ^ N ≠ 0 := (add_pos (hpow_pos 0) (hpow_pos 1)).ne'
  have h02 : x 0 ^ N + x 2 ^ N ≠ 0 := (add_pos (hpow_pos 0) (hpow_pos 2)).ne'
  have h12 : x 1 ^ N + x 2 ^ N ≠ 0 := (add_pos (hpow_pos 1) (hpow_pos 2)).ne'
  have h03 : x 0 ^ N ≠ x 3 ^ N := by linarith [hpow_pos 1, hpow_pos 2]
  have h13 : x 1 ^ N ≠ x 3 ^ N := by linarith [hpow_pos 0, hpow_pos 2]
  have h23 : x 2 ^ N ≠ x 3 ^ N := by linarith [hpow_pos 0, hpow_pos 1]
  exact rat_exponent_bound_of_unit_coeffs hOff (cEuler ℚ) cEuler_unit hN x
    (euler_sum_iff.mpr hsum) (euler_nondeg_iff.mpr ⟨h01, h02, h12, h03, h13, h23⟩)

/-! ## Part 3: Lander–Parkin–Selfridge `(N, 2, 2)` Taxicab Non-Existence & Power-Sum Injectivity -/

private def cTaxicab (F : Type*) [Field F] : Fin 4 → F := ![1, 1, -1, -1]

private lemma cTaxicab_unit {F : Type*} [Field F] (i : Fin 4) :
    cTaxicab F i = 1 ∨ cTaxicab F i = -1 := by
  fin_cases i <;> simp [cTaxicab]

private lemma cTaxicab_ne_zero {F : Type*} [Field F] (i : Fin 4) :
    cTaxicab F i ≠ 0 := by
  rcases cTaxicab_unit (F := F) i with h | h <;> simp [h]

private lemma taxicab_sum_iff {F : Type*} [Field F] {N : ℕ} {x : Fin 4 → F} :
    ∑ i, cTaxicab F i * x i ^ N = 0 ↔ x 0 ^ N + x 1 ^ N = x 2 ^ N + x 3 ^ N := by
  have hc0 : cTaxicab F 0 = 1 := rfl
  have hc1 : cTaxicab F 1 = 1 := rfl
  have hc2 : cTaxicab F 2 = -1 := rfl
  have hc3 : cTaxicab F 3 = -1 := rfl
  rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3, one_mul, one_mul, neg_mul, neg_mul]
  constructor <;> intro h <;> linear_combination h

private lemma taxicab_nondeg_iff {F : Type*} [Field F] {N : ℕ} {x : Fin 4 → F}
    (hsum : x 0 ^ N + x 1 ^ N = x 2 ^ N + x 3 ^ N) :
    (∀ i j, i ≠ j → cTaxicab F i * x i ^ N + cTaxicab F j * x j ^ N ≠ 0) ↔
      (x 0 ^ N ≠ x 2 ^ N ∧ x 0 ^ N ≠ x 3 ^ N ∧ x 0 ^ N ≠ -x 1 ^ N) := by
  have hc0 : cTaxicab F 0 = 1 := rfl
  have hc1 : cTaxicab F 1 = 1 := rfl
  have hc2 : cTaxicab F 2 = -1 := rfl
  have hc3 : cTaxicab F 3 = -1 := rfl
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro heq; apply h 0 2 (by decide); rw [hc0, hc2, heq]; ring
    · intro heq; apply h 0 3 (by decide); rw [hc0, hc3, heq]; ring
    · intro heq; apply h 0 1 (by decide); rw [hc0, hc1, heq]; ring
  · rintro ⟨h02, h03, h01⟩ i j hij
    have h13 : x 1 ^ N ≠ x 3 ^ N := fun heq => h02 (by linear_combination hsum - heq)
    have h12 : x 1 ^ N ≠ x 2 ^ N := fun heq => h03 (by linear_combination hsum - heq)
    have h23 : x 2 ^ N ≠ -x 3 ^ N := fun heq => h01 (by linear_combination hsum + heq)
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    · exact (hij rfl).elim
    · rw [hc0, hc1, one_mul, one_mul]; intro h; exact h01 (by linear_combination h)
    · rw [hc0, hc2, one_mul, neg_mul]; intro h; exact h02 (by linear_combination h)
    · rw [hc0, hc3, one_mul, neg_mul]; intro h; exact h03 (by linear_combination h)
    · rw [hc1, hc0, one_mul, one_mul]; intro h; exact h01 (by linear_combination h)
    · exact (hij rfl).elim
    · rw [hc1, hc2, one_mul, neg_mul]; intro h; exact h12 (by linear_combination h)
    · rw [hc1, hc3, one_mul, neg_mul]; intro h; exact h13 (by linear_combination h)
    · rw [hc2, hc0, neg_mul, one_mul]; intro h; exact h02 (by linear_combination h)
    · rw [hc2, hc1, neg_mul, one_mul]; intro h; exact h12 (by linear_combination h)
    · exact (hij rfl).elim
    · rw [hc2, hc3, neg_mul, neg_mul]; intro h; exact h23 (by linear_combination -h)
    · rw [hc3, hc0, neg_mul, one_mul]; intro h; exact h03 (by linear_combination h)
    · rw [hc3, hc1, neg_mul, one_mul]; intro h; exact h13 (by linear_combination h)
    · rw [hc3, hc2, neg_mul, neg_mul]; intro h; exact h23 (by linear_combination -h)
    · exact (hij rfl).elim

/-- **Simultaneous Finiteness for Lander–Parkin–Selfridge `(N, 2, 2)` Taxicab Equations
over Totally Real Number Fields:**
Assuming `OffLines`, for every totally real number field `F`, there exist `N₀ : ℕ` and `H₀ : ℝ`
bounding all non-degenerate solutions `(x, N)` to `x₀^N + x₁^N = x₂^N + x₃^N` with `7 ≤ N`,
`N ≠ 8`, and the set of projective pairs `([x], N) : Projectivization F (Fin 4 → F) × ℕ` is
`Set.Finite`. -/
theorem taxicab_simultaneous_finiteness_totallyReal
    (hOff : OffLines) (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∃ H₀ : ℝ,
      (∀ (N : ℕ) (x : Fin 4 → F), 7 ≤ N → N ≠ 8 →
        x 0 ^ N + x 1 ^ N = x 2 ^ N + x 3 ^ N →
        x 0 ^ N ≠ x 2 ^ N → x 0 ^ N ≠ x 3 ^ N → x 0 ^ N ≠ -x 1 ^ N →
        N ≤ N₀ ∧ Height.logHeight x ≤ H₀) ∧
      {p : Projectivization F (Fin 4 → F) × ℕ |
        7 ≤ p.2 ∧ p.2 ≠ 8 ∧
        ∃ (x : Fin 4 → F) (hx : x ≠ 0),
          Projectivization.mk F x hx = p.1 ∧
          x 0 ^ p.2 + x 1 ^ p.2 = x 2 ^ p.2 + x 3 ^ p.2 ∧
          x 0 ^ p.2 ≠ x 2 ^ p.2 ∧ x 0 ^ p.2 ≠ x 3 ^ p.2 ∧ x 0 ^ p.2 ≠ -x 1 ^ p.2}.Finite := by
  obtain ⟨N₀, H₀, hbound, hfin⟩ :=
    fourTerm_nonCyclotomic_simultaneous_finiteness hOff F (cTaxicab F) cTaxicab_ne_zero
  refine ⟨N₀, H₀, ?_, ?_⟩
  · intro N x hN7 hN8 hsum h02 h03 h01
    have hsum' : ∑ i, cTaxicab F i * x i ^ N = 0 := taxicab_sum_iff.mpr hsum
    have hnondeg' : ∀ i j, i ≠ j → cTaxicab F i * x i ^ N + cTaxicab F j * x j ^ N ≠ 0 :=
      (taxicab_nondeg_iff hsum).mpr ⟨h02, h03, h01⟩
    have hnoncyc :=
      nonDegenerate_unitCoeffs_nonCyclotomic_totallyReal (cTaxicab F) cTaxicab_unit hsum' hnondeg'
    exact hbound N x hN7 hN8 hsum' hnondeg' hnoncyc
  · refine hfin.subset ?_
    rintro ⟨p, N⟩ ⟨hN7, hN8, x, hx, hmk, hsum, h02, h03, h01⟩
    have hsum' : ∑ i, cTaxicab F i * x i ^ N = 0 := taxicab_sum_iff.mpr hsum
    have hnondeg' : ∀ i j, i ≠ j → cTaxicab F i * x i ^ N + cTaxicab F j * x j ^ N ≠ 0 :=
      (taxicab_nondeg_iff hsum).mpr ⟨h02, h03, h01⟩
    exact ⟨hN7, hN8, x, hx, hmk, hsum', hnondeg',
      nonDegenerate_unitCoeffs_nonCyclotomic_totallyReal (cTaxicab F) cTaxicab_unit hsum' hnondeg'⟩

/-- **Asymptotic Non-Existence for `(N, 2, 2)` Taxicab Equations over Totally Real Number Fields:**
Assuming `OffLines`, for every totally real number field `F`, there exists `N₀ : ℕ` such that
for all `N ≥ N₀`, there are no non-degenerate solutions to `x₀^N + x₁^N = x₂^N + x₃^N` in `F`. -/
theorem taxicab_asymptotic_nonexistence_totallyReal
    (hOff : OffLines) (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ x : Fin 4 → F,
      x 0 ^ N + x 1 ^ N = x 2 ^ N + x 3 ^ N →
      x 0 ^ N ≠ x 2 ^ N → x 0 ^ N ≠ x 3 ^ N → x 0 ^ N ≠ -x 1 ^ N → False := by
  obtain ⟨N₁, _, hbound, _⟩ := taxicab_simultaneous_finiteness_totallyReal hOff F
  refine ⟨max (N₁ + 1) 9, fun N hN x hsum h02 h03 h01 => ?_⟩
  have hN7 : 7 ≤ N := by omega
  have hN8 : N ≠ 8 := by omega
  have hle := (hbound N x hN7 hN8 hsum h02 h03 h01).1
  omega

/-- **Injectivity of Non-Negative Rational `N`-th Power Sums (`N > N_tax_Q`):**
Assuming `OffLines`, for every `N > N_tax_Q` (`= 2 * ack 13 30`) and all non-negative
rationals `x, y, z, w ≥ 0`, `x^N + y^N = z^N + w^N` holds only trivially, i.e.,
`(x = z ∧ y = w) ∨ (x = w ∧ y = z)`. -/
theorem no_nth_power_taxicab_rat
    (hOff : OffLines) {N : ℕ} (hN : N_tax_Q < N)
    {x y z w : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hsum : x ^ N + y ^ N = z ^ N + w ^ N) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hN_ne : N ≠ 0 := by
    have hack_gt : 43 < ack 13 30 := lt_of_eq_of_lt (by norm_num) (add_lt_ack 13 30)
    unfold N_tax_Q at hN
    omega
  by_cases h02 : x ^ N = z ^ N
  · left
    have hxz : x = z := (pow_left_inj₀ hx hz hN_ne).mp h02
    have hyw_pow : y ^ N = w ^ N := by linear_combination hsum - h02
    have hyw : y = w := (pow_left_inj₀ hy hw hN_ne).mp hyw_pow
    exact ⟨hxz, hyw⟩
  · by_cases h03 : x ^ N = w ^ N
    · right
      have hxw : x = w := (pow_left_inj₀ hx hw hN_ne).mp h03
      have hyz_pow : y ^ N = z ^ N := by linear_combination hsum - h03
      have hyz : y = z := (pow_left_inj₀ hy hz hN_ne).mp hyz_pow
      exact ⟨hxw, hyz⟩
    · by_cases h01 : x ^ N = -y ^ N
      · left
        have hxN0 : 0 ≤ x ^ N := pow_nonneg hx N
        have hyN0 : 0 ≤ y ^ N := pow_nonneg hy N
        have hzN0 : 0 ≤ z ^ N := pow_nonneg hz N
        have hwN0 : 0 ≤ w ^ N := pow_nonneg hw N
        have hx_pow0 : x ^ N = 0 := by linarith
        have hy_pow0 : y ^ N = 0 := by linarith
        have hz_pow0 : z ^ N = 0 := by linarith
        have hw_pow0 : w ^ N = 0 := by linarith
        have hx0 : x = 0 := (pow_eq_zero_iff hN_ne).mp hx_pow0
        have hy0 : y = 0 := (pow_eq_zero_iff hN_ne).mp hy_pow0
        have hz0 : z = 0 := (pow_eq_zero_iff hN_ne).mp hz_pow0
        have hw0 : w = 0 := (pow_eq_zero_iff hN_ne).mp hw_pow0
        exact ⟨hx0.trans hz0.symm, hy0.trans hw0.symm⟩
      · exfalso
        let v : Fin 4 → ℚ := ![x, y, z, w]
        have hv_sum : v 0 ^ N + v 1 ^ N = v 2 ^ N + v 3 ^ N := hsum
        exact rat_exponent_bound_of_unit_coeffs hOff (cTaxicab ℚ) cTaxicab_unit hN v
          (taxicab_sum_iff.mpr hv_sum) ((taxicab_nondeg_iff hv_sum).mpr ⟨h02, h03, h01⟩)

end

end TensorConsequences.EulerAndTaxicabFiniteness
