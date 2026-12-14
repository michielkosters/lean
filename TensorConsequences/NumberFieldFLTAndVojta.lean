module

public import Mathlib

/-!
# Asymptotic Fermat's Last Theorem and Vojta's Uniform $S$-Unit Height Bounds

This file derives two celebrated number-theory theorems conditionally from OpenAI's
`OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` (`ComparatorChallenges/SharpHigherABC.lean`)
specialized at `n = 2` (where the auxiliary homogeneous polynomial `P` equals `1`, so the
non-vanishing condition `P(a₀, a₁) ≠ 0` is automatic):

1. **Asymptotic Fermat's Last Theorem over Every Number Field `K`**
   (`asymptotic_flt_number_field`):
   For every number field `K`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, there are no
   solutions `x, y, z ∈ Kˣ` to `x ^ n + y ^ n = z ^ n` with `x / z` or `y / z` not a root of
   unity (ruling out all non-trivial solutions, including the 6th-root-of-unity family when
   `ζ₆ ∈ K`).
2. **Vojta's Uniform Bounded-Degree $S$-Unit & Exceptional-Unit Height Bounds**
   (`vojta_uniform_s_unit_bound`, `vojta_uniform_exceptional_unit_bound`):
   For every degree bound `b ≥ 1` and `ε > 0`, there exists `C : ℝ` such that for every number
   field `E` with `[E : ℚ] ≤ b`, every finite set `S` of finite places of `E`, and every
   `S`-unit solution `u + v = 1`,
   $$h(u) \le (1 + \varepsilon)\left(\frac{1}{[E : \mathbb{Q}]} \sum_{w \in S} \log N(w)
     + \mathrm{charge}(\mathbb{Q}, E)\right) + C,$$
   and in particular for every exceptional unit `u ∈ 𝒪_Eˣ` with `1 - u ∈ 𝒪_Eˣ`,
   $$h(u) \le (1 + \varepsilon)\,\mathrm{charge}(\mathbb{Q}, E) + C.$$
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.NumberFieldFLTAndVojta

/-! ## Verbatim OAI Definitions & Statement (`SharpHigherABC.lean`) -/

namespace OAI

open NumberField IsDedekindDomain

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

variable {ι E : Type} [Field E] [NumberField E]

/-- Absolute logarithmic projective height of a tuple. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- The logarithmic radical counts each prime with unequal coordinate orders
once, weighting it by the log norm divided by the absolute degree. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- Field generated over F by the ratios of coordinates. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Exact statement of `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`. -/
def SharpHigherABCStatement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

end OAI

/-! ## Specialization of `sharp_higher_abc` at `n = 2` -/

section Specialization

open OAI

/-- **Uniform Bounded-Degree `abc` Inequality** over `ℚ` (from `sharp_higher_abc` at `n = 2`). -/
theorem uniform_degree_abc (h_abc : SharpHigherABCStatement)
    {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E ≤ b →
      ∀ (a : Fin 3 → E),
        ∑ i, a i = 0 →
        (∀ i, a i ≠ 0) →
        tupleHeight a ≤ (1 + ε) * (radical a + charge ℚ E) + C := by
  obtain ⟨P, _, _, hP2, hC⟩ := h_abc 2 le_rfl ε hε b hb
  have hP : P = 1 := hP2 rfl
  obtain ⟨C₀, hC₀⟩ := hC 1 zero_lt_one
  refine ⟨C₀ * cost 1 ℚ, fun E _ _ hdeg a hsum ha => ?_⟩
  have hP_eval : MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 := by
    rw [hP, map_one]
    exact one_ne_zero
  have hratio : Module.finrank ℚ (ratioField ℚ a) ≤ b :=
    (Submodule.finrank_le (ratioField ℚ a).toSubalgebra.toSubmodule).trans hdeg
  exact hC₀ ℚ E a hsum ha hP_eval hratio

/-- **Number-Field `abc` Inequality** for a fixed number field `K`
(from `sharp_higher_abc` at `n = 2`). -/
theorem number_field_abc (h_abc : SharpHigherABCStatement)
    (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b c : K,
      a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 →
      tupleHeight ![a, b, c] ≤ (1 + ε) * radical ![a, b, c] + C := by
  have hb : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨C₀, hC₀⟩ := uniform_degree_abc h_abc hb hε
  refine ⟨(1 + ε) * charge ℚ K + C₀, fun a b c ha hb0 hc habc => ?_⟩
  have hsum : ∑ i : Fin 3, ![a, b, c] i = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using
      (show a + (b + c) = 0 by rw [← add_assoc]; exact habc)
  have hne : ∀ i : Fin 3, ![a, b, c] i ≠ 0 := fun i => by
    fin_cases i <;> assumption
  have h := hC₀ K le_rfl ![a, b, c] hsum hne
  linarith

end Specialization

/-! ## Height, Valuation, and Radical Helpers -/

section HeightAndRadicalLemmas

open OAI NumberField IsDedekindDomain
open scoped Classical NNReal WithZero

private lemma finrank_pos_real (K : Type) [Field K] [NumberField K] :
    (0 : ℝ) < Module.finrank ℚ K := by
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

private lemma mulHeight_neg_third {K : Type} [Field K] [NumberField K] (a b c : K) :
    Height.mulHeight ![a, b, -c] = Height.mulHeight ![a, b, c] := by
  rcases eq_or_ne ![a, b, c] 0 with h0 | h0
  · have h0' : ![a, b, -c] = 0 := by
      ext i
      have hi := congrFun h0 i
      fin_cases i <;> simp_all
    rw [h0, h0']
  · have h0' : ![a, b, -c] ≠ 0 := by
      intro h
      apply h0
      ext i
      have hi := congrFun h i
      fin_cases i <;> simp_all
    rw [Height.mulHeight_eq h0', Height.mulHeight_eq h0]
    have hsup (v : AbsoluteValue K ℝ) :
        (⨆ i : Fin 3, v (![a, b, -c] i)) = ⨆ i : Fin 3, v (![a, b, c] i) := by
      congr 1
      ext i
      fin_cases i <;> simp
    simp_rw [hsup]

private lemma logHeight_neg_third {K : Type} [Field K] [NumberField K] (a b c : K) :
    Height.logHeight ![a, b, -c] = Height.logHeight ![a, b, c] := by
  simp only [Height.logHeight_eq_log_mulHeight, mulHeight_neg_third]

private lemma tupleHeight_pow_neg {K : Type} [Field K] [NumberField K]
    (x y z : K) (n : ℕ) :
    tupleHeight ![x ^ n, y ^ n, -(z ^ n)] = n * tupleHeight ![x, y, z] := by
  simp only [tupleHeight]
  rw [logHeight_neg_third]
  have hpow : ![x ^ n, y ^ n, z ^ n] = (![x, y, z] : Fin 3 → K) ^ n := by
    ext i
    fin_cases i <;> rfl
  rw [hpow, Height.logHeight_pow, mul_div_assoc]

private lemma logHeight₁_div_le_logHeight_triple {K : Type} [Field K] [NumberField K]
    (x y z : K) :
    Height.logHeight₁ (x / z) ≤ Height.logHeight ![x, y, z] := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have hcomp : ![x, z] = ![x, y, z] ∘ (![0, 2] : Fin 2 → Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hlog : Height.logHeight ![x, z] = Height.logHeight (![x, y, z] ∘ (![0, 2] : Fin 2 → Fin 3)) :=
    congrArg Height.logHeight hcomp
  rw [hlog]
  exact Height.logHeight_comp_le (![0, 2] : Fin 2 → Fin 3) ![x, y, z]

private lemma logHeight₁_div_snd_le_logHeight_triple {K : Type} [Field K] [NumberField K]
    (x y z : K) :
    Height.logHeight₁ (y / z) ≤ Height.logHeight ![x, y, z] := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have hcomp : ![y, z] = ![x, y, z] ∘ (![1, 2] : Fin 2 → Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hlog : Height.logHeight ![y, z] = Height.logHeight (![x, y, z] ∘ (![1, 2] : Fin 2 → Fin 3)) :=
    congrArg Height.logHeight hcomp
  rw [hlog]
  exact Height.logHeight_comp_le (![1, 2] : Fin 2 → Fin 3) ![x, y, z]

private lemma logHeight₁_le_tupleHeight_triple {E : Type} [Field E] [NumberField E]
    (u v : E) :
    Height.logHeight₁ u / Module.finrank ℚ E ≤ tupleHeight ![u, v, -1] := by
  rw [tupleHeight]
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h1 : Height.logHeight ![u, (1 : E)] = Height.logHeight ![u, -1] := by
    have h0 : ![u, (1 : E)] ≠ 0 := by
      intro h
      have := congrFun h 1
      simp at this
    have h0' : ![u, (-1 : E)] ≠ 0 := by
      intro h
      have := congrFun h 1
      simp at this
    simp only [Height.logHeight_eq_log_mulHeight, Height.mulHeight_eq h0, Height.mulHeight_eq h0']
    have hsup (w : AbsoluteValue E ℝ) :
        (⨆ i : Fin 2, w (![u, (1 : E)] i)) = ⨆ i : Fin 2, w (![u, (-1 : E)] i) := by
      congr 1
      ext i
      fin_cases i <;> simp
    simp_rw [hsup]
  rw [h1]
  have hcomp : ![u, (-1 : E)] = ![u, v, -1] ∘ (![0, 2] : Fin 2 → Fin 3) := by
    ext i
    fin_cases i <;> rfl
  have hlog : Height.logHeight ![u, (-1 : E)] = Height.logHeight (![u, v, -1] ∘ (![0, 2] : Fin 2 → Fin 3)) :=
    congrArg Height.logHeight hcomp
  rw [hlog]
  exact Height.logHeight_comp_le (![0, 2] : Fin 2 → Fin 3) ![u, v, -1]

private lemma adicAbv_eq_one_iff_valuation_eq_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    HeightOneSpectrum.adicAbv K v x = 1 ↔ v.valuation K x = 1 := by
  rw [HeightOneSpectrum.adicAbv_def]
  have h := WithZeroMulInt.toNNReal_eq_one_iff (v.valuation K x)
    (HeightOneSpectrum.absNorm_ne_zero v) (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne'
  constructor
  · intro hx
    exact h.mp (NNReal.coe_inj.mp hx)
  · intro hx
    exact congrArg ((↑) : ℝ≥0 → ℝ) (h.mpr hx)

private lemma valuation_eq_iff_adicAbv_eq {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x y : K) :
    v.valuation K x = v.valuation K y ↔
      HeightOneSpectrum.adicAbv K v x = HeightOneSpectrum.adicAbv K v y := by
  rw [HeightOneSpectrum.adicAbv_def, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)
  constructor
  · intro h
    rw [h]
  · intro h
    exact hmono.injective (NNReal.coe_inj.mp h)

private lemma valuation_pow_eq_iff_val {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a b : ℤᵐ⁰} {n : ℕ} (hn : n ≠ 0) :
    a ^ n = b ^ n ↔ a = b := by
  have hmono := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)
  rw [← hmono.injective.eq_iff, ← hmono.injective.eq_iff, map_pow, map_pow]
  exact pow_left_inj₀ zero_le zero_le hn

private lemma radical_pow_neg {K : Type} [Field K] [NumberField K]
    (x y z : K) {n : ℕ} (hn : n ≠ 0) :
    radical ![x ^ n, y ^ n, -(z ^ n)] = radical ![x, y, z] := by
  rw [radical, radical]
  refine finsum_congr fun v => ?_
  have hval_pow : ∀ i : Fin 3,
      v.valuation K (![x ^ n, y ^ n, -(z ^ n)] i) = (v.valuation K (![x, y, z] i)) ^ n := by
    intro i
    fin_cases i <;> simp [Valuation.map_neg]
  have hiff :
      (∀ i j : Fin 3, v.valuation K (![x ^ n, y ^ n, -(z ^ n)] i) =
        v.valuation K (![x ^ n, y ^ n, -(z ^ n)] j)) ↔
      (∀ i j : Fin 3, v.valuation K (![x, y, z] i) = v.valuation K (![x, y, z] j)) := by
    constructor
    · intro h i j
      have hij := h i j
      rw [hval_pow i, hval_pow j] at hij
      exact (valuation_pow_eq_iff_val v hn).mp hij
    · intro h i j
      rw [hval_pow i, hval_pow j, h i j]
  split_ifs
  · rfl
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · rfl

private lemma finite_valuation_ne_one {K : Type} [Field K] [NumberField K]
    {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  have hmul : (fun w : FinitePlace K => w x).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hx
  have hmul' : {v : HeightOneSpectrum (𝓞 K) |
      (FinitePlace.equivHeightOneSpectrum.symm v) x ≠ 1}.Finite := by
    refine (hmul.subset ?_).of_finite_image (FinitePlace.equivHeightOneSpectrum.symm.injective).injOn
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  refine hmul'.subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding, ne_eq, adicAbv_eq_one_iff_valuation_eq_one] at hv ⊢
  exact hv

private lemma radical_support_finite {K : Type} [Field K] [NumberField K] {ι : Type}
    [Finite ι] (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    (fun v : HeightOneSpectrum (𝓞 K) =>
      if ∀ i j, v.valuation K (a i) = v.valuation K (a j)
      then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ K).support.Finite := by
  have hfin : ∀ i : ι, {v : HeightOneSpectrum (𝓞 K) | v.valuation K (a i) ≠ 1}.Finite :=
    fun i => finite_valuation_ne_one (ha i)
  have hU : (⋃ i : ι, {v : HeightOneSpectrum (𝓞 K) | v.valuation K (a i) ≠ 1}).Finite :=
    Set.finite_iUnion hfin
  refine hU.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq, Set.mem_iUnion, Set.mem_ofPred_eq] at hv ⊢
  by_contra hall
  push Not at hall
  apply hv
  have heq : ∀ i j, v.valuation K (a i) = v.valuation K (a j) := fun i j => by
    rw [hall i, hall j]
  split_ifs
  · rfl

private lemma absNorm_le_adicAbv_of_one_lt_valuation {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : 1 < v.valuation K x) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ HeightOneSpectrum.adicAbv K v x := by
  rw [HeightOneSpectrum.adicAbv_def]
  have hx0 : v.valuation K x ≠ 0 := (zero_lt_one.trans hx).ne'
  rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) hx0]
  have h1lt : 1 < WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v) (v.valuation K x) := by
    rw [← (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt,
      map_one] at hx
    exact hx
  rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) hx0] at h1lt
  have hlog : (1 : ℤ) ≤ WithZero.log (v.valuation K x) := by
    have he1 := HeightOneSpectrum.one_lt_absNorm_nnreal v
    by_contra! hlt
    have hle0 : WithZero.log (v.valuation K x) ≤ 0 := by omega
    have hpow : (Ideal.absNorm v.asIdeal : ℝ≥0) ^ WithZero.log (v.valuation K x) ≤ 1 := by
      calc (Ideal.absNorm v.asIdeal : ℝ≥0) ^ WithZero.log (v.valuation K x)
          ≤ (Ideal.absNorm v.asIdeal : ℝ≥0) ^ (0 : ℤ) := zpow_le_zpow_right₀ he1.le hle0
        _ = 1 := zpow_zero _
    exact h1lt.not_ge hpow
  have hle : (Ideal.absNorm v.asIdeal : ℝ≥0) ≤
      (Ideal.absNorm v.asIdeal : ℝ≥0) ^ WithZero.log (v.valuation K x) := by
    conv_lhs => rw [← zpow_one (Ideal.absNorm v.asIdeal : ℝ≥0)]
    exact zpow_le_zpow_right₀ (HeightOneSpectrum.one_lt_absNorm_nnreal v).le hlog
  exact_mod_cast hle

private lemma hasFiniteMulSupport_adicAbv_iSup {K : Type} [Field K] [NumberField K]
    (b : Fin 3 → K) (hk : ∃ k : Fin 3, b k = 1) :
    (fun v : HeightOneSpectrum (𝓞 K) =>
      ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i)).HasFiniteMulSupport := by
  obtain ⟨k, hk1⟩ := hk
  have h_one_le (v : HeightOneSpectrum (𝓞 K)) :
      1 ≤ ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) := by
    calc (1 : ℝ) = HeightOneSpectrum.adicAbv K v (b k) := by rw [hk1, map_one]
      _ ≤ ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) := Finite.le_ciSup_of_le k le_rfl
  have hfin : (⋃ i : {i : Fin 3 // b i ≠ 0},
      {v : HeightOneSpectrum (𝓞 K) | v.valuation K (b i.1) ≠ 1}).Finite :=
    Set.finite_iUnion fun i => finite_valuation_ne_one i.2
  refine hfin.subset fun v hv => ?_
  simp only [Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq] at hv ⊢
  have hgt : 1 < ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) :=
    lt_of_le_of_ne (h_one_le v) (Ne.symm hv)
  obtain ⟨i, hi⟩ := (lt_ciSup_iff (Finite.bddAbove_range _)).mp hgt
  have hbi0 : b i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hi
    linarith
  refine ⟨⟨i, hbi0⟩, ?_⟩
  rw [ne_eq, ← adicAbv_eq_one_iff_valuation_eq_one]
  exact hi.ne'

private lemma finsum_adicAbv_iSup_le_logHeight {K : Type} [Field K] [NumberField K]
    (b : Fin 3 → K) (hk : ∃ k : Fin 3, b k = 1) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      Real.log (⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i))) ≤ Height.logHeight b := by
  obtain ⟨k, hk1⟩ := hk
  have hb0 : b ≠ 0 := by
    intro h
    have := congrFun h k
    rw [hk1] at this
    exact one_ne_zero this
  have h_one_le_fin (v : HeightOneSpectrum (𝓞 K)) :
      1 ≤ ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) := by
    calc (1 : ℝ) = HeightOneSpectrum.adicAbv K v (b k) := by rw [hk1, map_one]
      _ ≤ ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) := Finite.le_ciSup_of_le k le_rfl
  have h_one_le_inf (w : InfinitePlace K) :
      1 ≤ ⨆ i : Fin 3, w (b i) := by
    calc (1 : ℝ) = w (b k) := by rw [hk1, map_one]
      _ ≤ ⨆ i : Fin 3, w (b i) := Finite.le_ciSup_of_le k le_rfl
  have hmul : Height.mulHeight b =
      (∏ w : InfinitePlace K, (⨆ i : Fin 3, w (b i)) ^ w.mult) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) := by
    rw [NumberField.mulHeight_eq hb0]
    congr 1
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v => ?_
    congr 1
    ext i
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  have hfin_supp :
      (fun v : HeightOneSpectrum (𝓞 K) =>
        ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i)).HasFiniteMulSupport :=
    hasFiniteMulSupport_adicAbv_iSup b ⟨k, hk1⟩
  have hpos_inf : 0 < ∏ w : InfinitePlace K, (⨆ i : Fin 3, w (b i)) ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (zero_lt_one.trans_le (h_one_le_inf w)) _
  have h1le_inf : 1 ≤ ∏ w : InfinitePlace K, (⨆ i : Fin 3, w (b i)) ^ w.mult :=
    Finset.prod_induction _ (fun x => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun w _ => one_le_pow₀ (h_one_le_inf w))
  have hfinprod_eq :
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i)) =
        ∏ v ∈ hfin_supp.toFinset, ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) :=
    finprod_eq_prod_of_mulSupport_subset _ hfin_supp.coe_toFinset.ge
  have hpos_fin :
      0 < ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i) := by
    rw [hfinprod_eq]
    exact Finset.prod_pos fun v _ => zero_lt_one.trans_le (h_one_le_fin v)
  have hsum_eq :
      (∑ᶠ v : HeightOneSpectrum (𝓞 K),
        Real.log (⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i))) =
      ∑ v ∈ hfin_supp.toFinset,
        Real.log (⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (b i)) := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    rw [Finset.mem_coe, hfin_supp.mem_toFinset]
    intro heq
    have heq' : (⨆ i : Fin 3, NumberField.HeightOneSpectrum.adicAbv K v (b i)) = 1 := heq
    apply hv
    rw [heq', Real.log_one]
  rw [Height.logHeight_eq_log_mulHeight, hmul,
    Real.log_mul hpos_inf.ne' hpos_fin.ne', hfinprod_eq,
    Real.log_prod (fun v _ => (zero_lt_one.trans_le (h_one_le_fin v)).ne'), hsum_eq]
  linarith [Real.log_nonneg h1le_inf]

private lemma radical_le_three_mul_tupleHeight {K : Type} [Field K] [NumberField K]
    (a : Fin 3 → K) (ha : ∀ i, a i ≠ 0) :
    radical a ≤ 3 * tupleHeight a := by
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real K
  rw [tupleHeight, mul_div_assoc', le_div_iff₀ hdeg]
  let f : HeightOneSpectrum (𝓞 K) → ℝ := fun v =>
    if ∀ i j, v.valuation K (a i) = v.valuation K (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal)
  let g : Fin 3 → HeightOneSpectrum (𝓞 K) → ℝ := fun k v =>
    Real.log (⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (((a k)⁻¹ • a) i))
  have hrad_mul : radical a * Module.finrank ℚ K = ∑ᶠ v, f v := by
    rw [radical, finsum_mul]
    refine finsum_congr fun v => ?_
    dsimp only [f]
    split_ifs <;> simp [hdeg.ne']
  have hf_supp : f.support.Finite := by
    refine (radical_support_finite a ha).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq, f] at hv ⊢
    split_ifs at hv ⊢
    · exact (hv rfl).elim
    · exact div_ne_zero hv hdeg.ne'
  have hg_supp (k : Fin 3) : (g k).support.Finite := by
    have hfin_supp :
        (fun v : HeightOneSpectrum (𝓞 K) =>
          ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (((a k)⁻¹ • a) i)).HasFiniteMulSupport := by
      refine hasFiniteMulSupport_adicAbv_iSup ((a k)⁻¹ • a) ⟨k, ?_⟩
      simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (ha k)]
    refine hfin_supp.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq, g] at hv
    simp only [Function.mem_mulSupport, ne_eq]
    intro heq
    have heq' : (⨆ i : Fin 3, NumberField.HeightOneSpectrum.adicAbv K v (((a k)⁻¹ • a) i)) = 1 :=
      heq
    apply hv
    rw [heq', Real.log_one]
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    hf_supp.toFinset ∪ Finset.univ.biUnion fun k => (hg_supp k).toFinset
  have hpointwise (v : HeightOneSpectrum (𝓞 K)) : f v ≤ ∑ k : Fin 3, g k v := by
    have hg_nonneg (k : Fin 3) : 0 ≤ g k v := by
      apply Real.log_nonneg
      calc (1 : ℝ) = HeightOneSpectrum.adicAbv K v (((a k)⁻¹ • a) k) := by
            simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (ha k)]
        _ ≤ ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (((a k)⁻¹ • a) i) :=
            Finite.le_ciSup_of_le k le_rfl
    dsimp only [f]
    split_ifs with hval
    · exact Finset.sum_nonneg fun k _ => hg_nonneg k
    · obtain ⟨k, _, hk_min⟩ :=
        Finset.exists_min_image Finset.univ (fun i : Fin 3 => v.valuation K (a i))
          Finset.univ_nonempty
      have hi0 : ∃ i₀ : Fin 3, v.valuation K (a k) < v.valuation K (a i₀) := by
        by_contra hle
        push Not at hle
        apply hval
        intro i j
        have hi : v.valuation K (a i) = v.valuation K (a k) :=
          le_antisymm (hle i) (hk_min i (Finset.mem_univ i))
        have hj : v.valuation K (a j) = v.valuation K (a k) :=
          le_antisymm (hle j) (hk_min j (Finset.mem_univ j))
        rw [hi, hj]
      obtain ⟨i₀, hi₀⟩ := hi0
      have h1lt : 1 < v.valuation K (((a k)⁻¹ • a) i₀) := by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
        have hk0 : v.valuation K (a k) ≠ 0 := (v.valuation K).ne_zero_iff.mpr (ha k)
        calc (1 : ℤᵐ⁰) = (v.valuation K (a k))⁻¹ * v.valuation K (a k) := (inv_mul_cancel₀ hk0).symm
          _ < (v.valuation K (a k))⁻¹ * v.valuation K (a i₀) :=
              mul_lt_mul_of_pos_left hi₀ (inv_pos.mpr hk0.bot_lt)
      have habs : (Ideal.absNorm v.asIdeal : ℝ) ≤
          ⨆ i : Fin 3, HeightOneSpectrum.adicAbv K v (((a k)⁻¹ • a) i) :=
        (absNorm_le_adicAbv_of_one_lt_valuation v h1lt).trans
          (Finite.le_ciSup_of_le i₀ le_rfl)
      have hlog_le : Real.log (Ideal.absNorm v.asIdeal) ≤ g k v :=
        Real.log_le_log (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).trans' zero_lt_one)
          habs
      calc Real.log (Ideal.absNorm v.asIdeal)
          ≤ g k v := hlog_le
        _ ≤ ∑ j : Fin 3, g j v :=
            Finset.single_le_sum (fun j _ => hg_nonneg j) (Finset.mem_univ k)
  have hf_sum : ∑ᶠ v, f v = ∑ v ∈ S, f v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    exact Finset.mem_union_left _ (hf_supp.mem_toFinset.mpr hv)
  have hg_sum (k : Fin 3) : ∑ᶠ v, g k v = ∑ v ∈ S, g k v := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, (hg_supp k).mem_toFinset.mpr hv⟩)
  have hg_le_height (k : Fin 3) : ∑ᶠ v, g k v ≤ Height.logHeight a := by
    calc ∑ᶠ v, g k v
        ≤ Height.logHeight ((a k)⁻¹ • a) := by
          refine finsum_adicAbv_iSup_le_logHeight ((a k)⁻¹ • a) ⟨k, ?_⟩
          simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (ha k)]
      _ = Height.logHeight a := Height.logHeight_smul_eq_logHeight a (inv_ne_zero (ha k))
  calc radical a * Module.finrank ℚ K
      = ∑ᶠ v, f v := hrad_mul
    _ = ∑ v ∈ S, f v := hf_sum
    _ ≤ ∑ v ∈ S, ∑ k : Fin 3, g k v := Finset.sum_le_sum fun v _ => hpointwise v
    _ = ∑ k : Fin 3, ∑ v ∈ S, g k v := Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ᶠ v, g k v := Finset.sum_congr rfl fun k _ => (hg_sum k).symm
    _ ≤ ∑ _k : Fin 3, Height.logHeight a := Finset.sum_le_sum fun k _ => hg_le_height k
    _ = 3 * Height.logHeight a := by norm_num

private lemma radical_triple_le_sum_S {E : Type} [Field E] [NumberField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) {u v : E}
    (hS : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → w.valuation E u = 1 ∧ w.valuation E v = 1) :
    radical ![u, v, -1] ≤
      (1 / (Module.finrank ℚ E : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := by
  have hdeg : (0 : ℝ) < Module.finrank ℚ E := finrank_pos_real E
  rw [radical, finsum_eq_sum_of_support_subset _ (s := S) (fun w hw => ?_)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · positivity
    · rw [one_div, inv_mul_eq_div]
  · by_contra hwS
    obtain ⟨hwu, hwv⟩ := hS w hwS
    have hw_neg1 : w.valuation E (-1 : E) = 1 := by simp
    have heq : ∀ i j : Fin 3,
        w.valuation E (![u, v, -1] i) = w.valuation E (![u, v, -1] j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hwu, hwv, hw_neg1]
    simp only [Function.mem_support, ne_eq] at hw
    apply hw
    split_ifs with h
    · rfl
    · exact (h heq).elim

end HeightAndRadicalLemmas

/-! ## Northcott Positive Lower Bound on Non-Roots of Unity -/

section NorthcottLowerBound

open NumberField

private lemma logHeight₁_pos_of_not_rootOfUnity {K : Type} [Field K] [NumberField K]
    {t : K} (ht0 : t ≠ 0) (ht_nru : ∀ m : ℕ, 0 < m → t ^ m ≠ 1) :
    0 < Height.logHeight₁ t := by
  by_contra hle
  have h0 : Height.logHeight₁ t = 0 :=
    le_antisymm (not_lt.mp hle) (Height.zero_le_logHeight₁ t)
  have hfin : {x : K | Height.logHeight₁ x ≤ 0}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le K 0
  have hmem : ∀ k : ℕ, t ^ k ∈ {x : K | Height.logHeight₁ x ≤ 0} := fun k => by
    simp only [Set.mem_ofPred_eq, Height.logHeight₁_pow, h0, mul_zero, le_rfl]
  have hnot_inj : ¬ Function.Injective (fun k : ℕ => (⟨t ^ k, hmem k⟩ :
      {x : K | Height.logHeight₁ x ≤ 0})) := by
    have : Finite {x : K | Height.logHeight₁ x ≤ 0} := hfin
    exact not_injective_infinite_finite _
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  have hpow_eq : t ^ i = t ^ j := congrArg Subtype.val hij_eq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hm : 0 < j - i := Nat.sub_pos_of_lt hij
    have heq : t ^ i * t ^ (j - i) = t ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, hpow_eq]
    exact ht_nru (j - i) hm (mul_left_cancel₀ (pow_ne_zero i ht0) heq)
  · exact hij_ne rfl
  · have hm : 0 < i - j := Nat.sub_pos_of_lt hji
    have heq : t ^ j * t ^ (i - j) = t ^ j * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hji.le, mul_one, hpow_eq]
    exact ht_nru (i - j) hm (mul_left_cancel₀ (pow_ne_zero j ht0) heq)

private lemma exists_pos_le_logHeight₁_of_not_rootOfUnity (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 < c ∧ ∀ t : K, t ≠ 0 → (∀ m : ℕ, 0 < m → t ^ m ≠ 1) → c ≤ Height.logHeight₁ t := by
  let S₀ : Set K := {x : K | Height.logHeight₁ x ≤ 1}
  have hS₀ : S₀.Finite := NumberField.finite_setOfPred_logHeight₁_le K 1
  let S : Set K := S₀ ∩ {x : K | x ≠ 0 ∧ ∀ m : ℕ, 0 < m → x ^ m ≠ 1}
  have hS : S.Finite := hS₀.inter_of_left _
  let F : Finset K := hS.toFinset
  by_cases hne : F.Nonempty
  · let c : ℝ := min 1 (F.inf' hne Height.logHeight₁)
    refine ⟨c, ?_, fun t ht0 ht_nru => ?_⟩
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro x hx
      have hxS : x ∈ S := hS.mem_toFinset.mp hx
      exact logHeight₁_pos_of_not_rootOfUnity hxS.2.1 hxS.2.2
    · by_cases h1 : Height.logHeight₁ t ≤ 1
      · have htF : t ∈ F := hS.mem_toFinset.mpr ⟨h1, ht0, ht_nru⟩
        exact (min_le_right _ _).trans (Finset.inf'_le Height.logHeight₁ htF)
      · exact (min_le_left _ _).trans (not_le.mp h1).le
  · refine ⟨1, zero_lt_one, fun t ht0 ht_nru => ?_⟩
    by_contra! hlt
    have htF : t ∈ F := hS.mem_toFinset.mpr ⟨hlt.le, ht0, ht_nru⟩
    exact hne ⟨t, htF⟩

end NorthcottLowerBound

/-! ## Main Theorems -/

section MainTheorems

open OAI NumberField IsDedekindDomain

/-- **Asymptotic Fermat's Last Theorem over Every Number Field `K`:**
For every number field `K`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`, there are no
solutions `x, y, z ∈ Kˣ` to `x ^ n + y ^ n = z ^ n` with `x / z` or `y / z` not a root of
unity. (In particular, this rules out all solutions except when both `x / z` and `y / z` are
roots of unity, such as the `ζ₆` solutions when `ζ₆ ∈ K` and `n ≡ ±1 (mod 6)`.) -/
theorem asymptotic_flt_number_field (h_abc : SharpHigherABCStatement)
    (K : Type) [Field K] [NumberField K] :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 →
        ((∀ m : ℕ, 0 < m → (x / z) ^ m ≠ 1) ∨ (∀ m : ℕ, 0 < m → (y / z) ^ m ≠ 1)) →
        x ^ n + y ^ n ≠ z ^ n := by
  obtain ⟨C, hC⟩ := number_field_abc h_abc K (ε := (1 : ℝ) / 2) (by norm_num)
  obtain ⟨c_K, hc_pos, hc_bound⟩ := exists_pos_le_logHeight₁_of_not_rootOfUnity K
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := finrank_pos_real K
  let η : ℝ := c_K / Module.finrank ℚ K
  have hη : 0 < η := div_pos hc_pos hdeg
  obtain ⟨M, hM⟩ := exists_nat_gt (max (C / η) 0 + 5)
  refine ⟨max M 1, fun n hn x y z hx hy hz hnru heq => ?_⟩
  have hn1 : n ≠ 0 := by omega
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
  have hyn : y ^ n ≠ 0 := pow_ne_zero n hy
  have hzn : -(z ^ n) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero n hz)
  have hsum : x ^ n + y ^ n + -(z ^ n) = 0 := by rw [heq, add_neg_cancel]
  have habc := hC (x ^ n) (y ^ n) (-(z ^ n)) hxn hyn hzn hsum
  have hrad_eq : radical ![x ^ n, y ^ n, -(z ^ n)] = radical ![x, y, z] :=
    radical_pow_neg x y z hn1
  have hrad_le : radical ![x, y, z] ≤ 3 * tupleHeight ![x, y, z] :=
    radical_le_three_mul_tupleHeight ![x, y, z] fun i => by fin_cases i <;> assumption
  have hht_eq : tupleHeight ![x ^ n, y ^ n, -(z ^ n)] = n * tupleHeight ![x, y, z] :=
    tupleHeight_pow_neg x y z n
  rw [hht_eq, hrad_eq] at habc
  have hht_lower : η ≤ tupleHeight ![x, y, z] := by
    rw [tupleHeight]
    dsimp only [η]
    gcongr
    rcases hnru with hxz | hyz
    · exact (hc_bound (x / z) (div_ne_zero hx hz) hxz).trans
        (logHeight₁_div_le_logHeight_triple x y z)
    · exact (hc_bound (y / z) (div_ne_zero hy hz) hyz).trans
        (logHeight₁_div_snd_le_logHeight_triple x y z)
  have hcomb : ((n : ℝ) - 9 / 2) * tupleHeight ![x, y, z] ≤ C := by
    linarith
  have hM_le_n : (M : ℝ) ≤ n := by exact_mod_cast (le_max_left M 1).trans hn
  have h5_lt : max (C / η) 0 + 5 < n := hM.trans_le hM_le_n
  have hpos_coeff : 0 < (n : ℝ) - 9 / 2 := by linarith [le_max_right (C / η) 0]
  have hC_lt : C < ((n : ℝ) - 9 / 2) * tupleHeight ![x, y, z] := by
    have h1 : C / η < (n : ℝ) - 9 / 2 := by linarith [le_max_left (C / η) 0]
    calc C = (C / η) * η := by field_simp [hη.ne']
      _ < ((n : ℝ) - 9 / 2) * η := mul_lt_mul_of_pos_right h1 hη
      _ ≤ ((n : ℝ) - 9 / 2) * tupleHeight ![x, y, z] :=
          mul_le_mul_of_nonneg_left hht_lower hpos_coeff.le
  linarith

/-- **Vojta's Uniform Bounded-Degree $S$-Unit Height Bound:**
For every degree bound `b ≥ 1` and `ε > 0`, there exists `C : ℝ` such that for every number
field `E` of degree `[E : ℚ] ≤ b`, every finite set `S` of finite places of `E`, and every
`S`-unit solution `u + v = 1`,
$$h(u) \le (1 + \varepsilon)\left(\frac{1}{[E : \mathbb{Q}]} \sum_{w \in S} \log N(w)
  + \mathrm{charge}(\mathbb{Q}, E)\right) + C.$$ -/
theorem vojta_uniform_s_unit_bound (h_abc : SharpHigherABCStatement)
    {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E ≤ b →
      ∀ (S : Finset (HeightOneSpectrum (𝓞 E))) (u v : E),
        u ≠ 0 → v ≠ 0 → u + v = 1 →
        (∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → w.valuation E u = 1 ∧ w.valuation E v = 1) →
        Height.logHeight₁ u / Module.finrank ℚ E ≤
          (1 + ε) * ((1 / (Module.finrank ℚ E : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)
            + charge ℚ E) + C := by
  obtain ⟨C, hC⟩ := uniform_degree_abc h_abc hb hε
  refine ⟨C, fun E _ _ hdeg S u v hu0 hv0 huv hS => ?_⟩
  have hsum : ∑ i : Fin 3, ![u, v, (-1 : E)] i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [huv, add_neg_cancel]
  have hne : ∀ i : Fin 3, ![u, v, (-1 : E)] i ≠ 0 := fun i => by
    fin_cases i
    · exact hu0
    · exact hv0
    · exact neg_ne_zero.mpr one_ne_zero
  have habc := hC E hdeg ![u, v, -1] hsum hne
  have hht := logHeight₁_le_tupleHeight_triple u v
  have hrad := radical_triple_le_sum_S S hS
  have h1e : 0 ≤ 1 + ε := by linarith
  calc Height.logHeight₁ u / Module.finrank ℚ E
      ≤ tupleHeight ![u, v, -1] := hht
    _ ≤ (1 + ε) * (radical ![u, v, -1] + charge ℚ E) + C := habc
    _ ≤ (1 + ε) * ((1 / (Module.finrank ℚ E : ℝ)) *
          ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + charge ℚ E) + C := by
        gcongr

/-- **Vojta's Uniform Bounded-Degree Exceptional-Unit Height Bound:**
For every degree bound `b ≥ 1` and `ε > 0`, there exists `C : ℝ` such that for every number
field `E` of degree `[E : ℚ] ≤ b` and every exceptional unit `u ∈ 𝒪_Eˣ` (`1 - u ∈ 𝒪_Eˣ`),
$$h(u) \le (1 + \varepsilon)\,\mathrm{charge}(\mathbb{Q}, E) + C.$$ -/
theorem vojta_uniform_exceptional_unit_bound (h_abc : SharpHigherABCStatement)
    {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E ≤ b →
      ∀ (u : 𝓞 E), IsUnit u → IsUnit (1 - u) →
        Height.logHeight₁ (u : E) / Module.finrank ℚ E ≤ (1 + ε) * charge ℚ E + C := by
  obtain ⟨C, hC⟩ := vojta_uniform_s_unit_bound h_abc hb hε
  refine ⟨C, fun E _ _ hdeg u hu h1u => ?_⟩
  have hu0 : (u : E) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff).mpr hu.ne_zero
  have hv0 : (1 - (u : E)) ≠ 0 := by
    have h1u' : ((1 - u : 𝓞 E) : E) = 1 - (u : E) := by simp
    rw [← h1u']
    exact (RingOfIntegers.coe_ne_zero_iff).mpr h1u.ne_zero
  have hval_unit : ∀ (x : 𝓞 E), IsUnit x →
      ∀ w : HeightOneSpectrum (𝓞 E), w.valuation E (x : E) = 1 := by
    intro x hx w
    have hx_notmem : x ∉ w.asIdeal := by
      intro hmem
      exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal hmem hx)
    rw [← adicAbv_eq_one_iff_valuation_eq_one, ← FinitePlace.norm_embedding,
      RingOfIntegers.coe_eq_algebraMap, FinitePlace.norm_eq_one_iff_notMem]
    exact hx_notmem
  have hS : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ (∅ : Finset (HeightOneSpectrum (𝓞 E))) →
      w.valuation E (u : E) = 1 ∧ w.valuation E (1 - (u : E)) = 1 := by
    intro w _
    refine ⟨hval_unit u hu w, ?_⟩
    have h1u' : (1 - (u : E)) = ((1 - u : 𝓞 E) : E) := by simp
    rw [h1u']
    exact hval_unit (1 - u) h1u w
  have hbound := hC E hdeg ∅ (u : E) (1 - (u : E)) hu0 hv0 (by ring) hS
  simpa using hbound

end MainTheorems

end TensorConsequences.NumberFieldFLTAndVojta
