module

public import EffectiveRoth.Main

@[expose] public section

/-!
# Executable Effective Roth Bound

This module mirrors every polynomial operation in `effectiveRothBound` using
dense coefficient lists `List ℚ` / `List ℤ` (Horner representation) with **no**
`noncomputable` definitions, compiling directly to native Lean IR / C.

We prove `effectiveRothBoundList_eq`:
  `effectiveRothBoundList f L U ε = effectiveRothBound (toPolyZ f) L U ε`
and export `effective_roth_executable`, whose bound function `effectiveRothBoundList`
is a total executable Lean 4 function (using only standard Lean axioms).
-/

namespace EffectiveRoth.Computable

open Polynomial EffectiveRoth EffectiveRoth.Belyi EffectiveRoth.RadicalBound

/-! ## Dense list polynomials (Horner representation) -/

/-- Interpret a `List ℚ` of coefficients `[c₀, c₁, ...]` as a `Polynomial ℚ`. -/
noncomputable def toPoly : List ℚ → Polynomial ℚ
  | [] => 0
  | c :: cs => C c + X * toPoly cs

/-- Interpret a `List ℤ` of coefficients `[c₀, c₁, ...]` as a `Polynomial ℤ`. -/
noncomputable def toPolyZ : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => C c + X * toPolyZ cs

/-- Convert `List ℤ` to `List ℚ`. -/
def listIntToRat : List ℤ → List ℚ
  | [] => []
  | c :: cs => (c : ℚ) :: listIntToRat cs

lemma toPoly_listIntToRat (f : List ℤ) :
    toPoly (listIntToRat f) = (toPolyZ f).map (Int.castRingHom ℚ) := by
  induction f with
  | nil => simp [listIntToRat, toPoly, toPolyZ]
  | cons c cs ih =>
    simp [listIntToRat, toPoly, toPolyZ, ih]

/-- Remove trailing zeros from a `List ℚ`. -/
def pTrim : List ℚ → List ℚ
  | [] => []
  | c :: cs =>
    match pTrim cs with
    | [] => if c = 0 then [] else [c]
    | t => c :: t

lemma toPoly_pTrim (a : List ℚ) : toPoly (pTrim a) = toPoly a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    unfold pTrim
    cases h : pTrim cs with
    | nil =>
      have h0 : toPoly cs = 0 := by rw [← ih, h]; rfl
      split_ifs with hc
      · simp [toPoly, hc, h0]
      · simp [toPoly, h0]
    | cons d ds =>
      simp only [toPoly]
      rw [← ih, h]
      rfl

lemma pTrim_getLast_ne_zero : ∀ (a : List ℚ) (h : pTrim a ≠ []), (pTrim a).getLast h ≠ 0 := by
  intro a
  induction a with
  | nil => intro h; exact absurd rfl h
  | cons c cs ih =>
    intro h
    have aux : ∀ (t : List ℚ), t = pTrim cs →
        ∀ (ht : (match t with | [] => if c = 0 then [] else [c] | u => c :: u) ≠ []),
          (match t with | [] => if c = 0 then [] else [c] | u => c :: u).getLast ht ≠ 0 := by
      intro t ht_eq ht
      cases t with
      | nil =>
        dsimp only at ht ⊢
        split_ifs at ht ⊢ with hc
        · exact absurd rfl ht
        · simpa using hc
      | cons d ds =>
        dsimp only at ht ⊢
        have hne : pTrim cs ≠ [] := by rw [← ht_eq]; simp
        have hlast : (c :: d :: ds).getLast ht = (d :: ds).getLast (by simp) := rfl
        rw [hlast]
        have := ih hne
        simpa [← ht_eq] using this
    exact aux (pTrim cs) rfl h

lemma coeff_toPoly (a : List ℚ) (k : ℕ) : (toPoly a).coeff k = a.getD k 0 := by
  induction a generalizing k with
  | nil => simp [toPoly]
  | cons c cs ih =>
    cases k with
    | zero => simp [toPoly]
    | succ k => simp [toPoly, ih]

lemma toPoly_eq_zero_iff_pTrim_nil (a : List ℚ) : toPoly a = 0 ↔ pTrim a = [] := by
  constructor
  · intro h0
    by_contra hne
    have hlast := pTrim_getLast_ne_zero a hne
    have hlen : 0 < (pTrim a).length := List.length_pos_iff.mpr hne
    have hcoeff : (toPoly (pTrim a)).coeff ((pTrim a).length - 1) = (pTrim a).getLast hne := by
      rw [coeff_toPoly, List.getD_eq_getElem _ _ (by omega), List.getLast_eq_getElem]
    rw [toPoly_pTrim, h0, Polynomial.coeff_zero] at hcoeff
    exact hlast hcoeff.symm
  · intro hnil
    rw [← toPoly_pTrim, hnil]; rfl

/-- Executable degree (`natDegree`) of a `List ℚ`. -/
def pDeg (a : List ℚ) : ℕ := (pTrim a).length - 1

/-- Executable leading coefficient of a `List ℚ`. -/
def pLead (a : List ℚ) : ℚ := (pTrim a).getLastD 0

private lemma getLastD_eq_getLast' : ∀ {l : List ℚ} (h : l ≠ []), l.getLastD 0 = l.getLast h
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: b :: bs, _ => getLastD_eq_getLast' (l := b :: bs) (by simp)

lemma pDeg_eq_natDegree (a : List ℚ) : pDeg a = (toPoly a).natDegree := by
  unfold pDeg
  by_cases h : pTrim a = []
  · rw [h, (toPoly_eq_zero_iff_pTrim_nil a).mpr h]; simp
  · have hlen : 0 < (pTrim a).length := List.length_pos_iff.mpr h
    symm
    rw [← toPoly_pTrim]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [coeff_toPoly, List.getD_eq_default _ _ (by omega)]
    · rw [coeff_toPoly, List.getD_eq_getElem _ _ (by omega), ← List.getLast_eq_getElem]
      exact pTrim_getLast_ne_zero a h

lemma pLead_eq_leadingCoeff (a : List ℚ) : pLead a = (toPoly a).leadingCoeff := by
  unfold pLead
  by_cases h : pTrim a = []
  · rw [h, (toPoly_eq_zero_iff_pTrim_nil a).mpr h]; simp
  · have hlen : 0 < (pTrim a).length := List.length_pos_iff.mpr h
    rw [Polynomial.leadingCoeff, ← pDeg_eq_natDegree, ← toPoly_pTrim, pDeg, coeff_toPoly,
      List.getD_eq_getElem _ _ (by omega), ← List.getLast_eq_getElem, getLastD_eq_getLast' h]

/-- Executable polynomial addition. -/
def pAdd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | c :: cs, d :: ds => (c + d) :: pAdd cs ds

lemma toPoly_pAdd (a b : List ℚ) : toPoly (pAdd a b) = toPoly a + toPoly b := by
  induction a generalizing b with
  | nil => simp [pAdd, toPoly]
  | cons c cs ih =>
    cases b with
    | nil => simp [pAdd, toPoly]
    | cons d ds =>
      simp only [pAdd, toPoly, ih, map_add]
      ring

/-- Executable scalar multiplication. -/
def pScale (r : ℚ) (a : List ℚ) : List ℚ := a.map (r * ·)

lemma toPoly_pScale (r : ℚ) (a : List ℚ) : toPoly (pScale r a) = C r * toPoly a := by
  induction a with
  | nil => simp [pScale, toPoly]
  | cons c cs ih =>
    simp only [pScale, List.map_cons, toPoly, map_mul] at ih ⊢
    rw [ih]; ring

/-- Executable polynomial subtraction. -/
def pSub (a b : List ℚ) : List ℚ := pAdd a (pScale (-1) b)

lemma toPoly_pSub (a b : List ℚ) : toPoly (pSub a b) = toPoly a - toPoly b := by
  unfold pSub
  rw [toPoly_pAdd, toPoly_pScale]
  simp [sub_eq_add_neg]

/-- Executable polynomial multiplication. -/
def pMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: cs, b => pAdd (pScale c b) (0 :: pMul cs b)

lemma toPoly_pMul (a b : List ℚ) : toPoly (pMul a b) = toPoly a * toPoly b := by
  induction a with
  | nil => simp [pMul, toPoly]
  | cons c cs ih =>
    simp only [pMul, toPoly_pAdd, toPoly_pScale, toPoly, ih, map_zero, zero_add]
    ring

/-- Executable polynomial power. -/
def pPow (a : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | k + 1 => pMul (pPow a k) a

lemma toPoly_pPow (a : List ℚ) (k : ℕ) : toPoly (pPow a k) = (toPoly a) ^ k := by
  induction k with
  | zero => simp [pPow, toPoly]
  | succ k ih => simp [pPow, toPoly_pMul, ih, pow_succ]

/-- Executable polynomial composition `a.comp b`. -/
def pComp : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | c :: cs, b => pAdd [c] (pMul b (pComp cs b))

lemma toPoly_pComp (a b : List ℚ) : toPoly (pComp a b) = (toPoly a).comp (toPoly b) := by
  induction a with
  | nil => simp [pComp, toPoly]
  | cons c cs ih =>
    simp only [pComp, toPoly_pAdd, toPoly_pMul, toPoly, ih, Polynomial.add_comp,
      Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp, mul_zero, add_zero]

/-- Executable polynomial evaluation `a.eval x`. -/
def pEval : List ℚ → ℚ → ℚ
  | [], _ => 0
  | c :: cs, x => c + x * pEval cs x

lemma pEval_eq_eval (a : List ℚ) (x : ℚ) : pEval a x = (toPoly a).eval x := by
  induction a with
  | nil => simp [pEval, toPoly]
  | cons c cs ih => simp [pEval, toPoly, ih]

/-- Executable polynomial derivative. -/
def pDerivAux : ℕ → List ℚ → List ℚ
  | _, [] => []
  | k, c :: cs => ((k : ℚ) * c) :: pDerivAux (k + 1) cs

def pDeriv : List ℚ → List ℚ
  | [] => []
  | _ :: cs => pDerivAux 1 cs

lemma toPoly_pDerivAux (k : ℕ) (a : List ℚ) :
    toPoly (pDerivAux k a) = C (k : ℚ) * toPoly a + X * (toPoly a).derivative := by
  induction a generalizing k with
  | nil => simp [pDerivAux, toPoly]
  | cons c cs ih =>
    simp only [pDerivAux, toPoly, ih (k + 1), Polynomial.derivative_C,
      Polynomial.derivative_mul, Polynomial.derivative_X, zero_add, one_mul, map_mul, Nat.cast_add,
      Nat.cast_one, map_add, map_one]
    ring

lemma toPoly_pDeriv (a : List ℚ) : toPoly (pDeriv a) = (toPoly a).derivative := by
  cases a with
  | nil => simp [pDeriv, toPoly]
  | cons c cs =>
    simp only [pDeriv, toPoly, toPoly_pDerivAux, Nat.cast_one, map_one, one_mul,
      Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_add]

/-- Executable monomial `c * X ^ n`. -/
def pMonomial (n : ℕ) (c : ℚ) : List ℚ := List.replicate n 0 ++ [c]

lemma toPoly_pMonomial (n : ℕ) (c : ℚ) : toPoly (pMonomial n c) = C c * X ^ n := by
  induction n with
  | zero => simp [pMonomial, toPoly]
  | succ n ih =>
    simp only [pMonomial, List.replicate_succ, List.cons_append, toPoly, map_zero, zero_add] at ih ⊢
    rw [ih, pow_succ]
    ring

/-- Executable Euclidean division `(q, r)` of `a` by `b` (fuel = `(pTrim a).length + 1`). -/
def pDivModAux : ℕ → List ℚ → List ℚ → List ℚ × List ℚ
  | 0, a, _ => ([], pTrim a)
  | fuel + 1, a, b =>
    let a' := pTrim a
    let b' := pTrim b
    if b'.isEmpty || a'.length < b'.length then
      ([], a')
    else
      let d := a'.length - b'.length
      let qTerm := pMonomial d (pLead a' / pLead b')
      let rem := pSub a' (pMul qTerm b')
      let (qRest, rFinal) := pDivModAux fuel rem b'
      (pAdd qTerm qRest, rFinal)

def pDivMod (a b : List ℚ) : List ℚ × List ℚ :=
  pDivModAux ((pTrim a).length + 1) a b

def pDiv (a b : List ℚ) : List ℚ := (pDivMod a b).1
def pMod (a b : List ℚ) : List ℚ := (pDivMod a b).2

lemma pDivModAux_spec : ∀ (fuel : ℕ) (a b : List ℚ),
    (pTrim a).length ≤ fuel →
    toPoly b ≠ 0 →
    toPoly a = toPoly b * toPoly (pDivModAux fuel a b).1 + toPoly (pDivModAux fuel a b).2 ∧
    (toPoly (pDivModAux fuel a b).2).degree < (toPoly b).degree := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hfuel hb
    have hnil : pTrim a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ha0 : toPoly a = 0 := (toPoly_eq_zero_iff_pTrim_nil a).mpr hnil
    refine ⟨?_, ?_⟩
    · simp [pDivModAux, hnil, toPoly, ha0]
    · simp only [pDivModAux, hnil, toPoly, Polynomial.degree_zero]
      exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hb)
  | succ fuel ih =>
    intro a b hfuel hb
    unfold pDivModAux
    dsimp only
    have hb_ne : pTrim b ≠ [] := fun h => hb ((toPoly_eq_zero_iff_pTrim_nil b).mpr h)
    have hb_empty : (pTrim b).isEmpty = false := List.isEmpty_eq_false_iff.mpr hb_ne
    simp only [hb_empty, Bool.false_or]
    split_ifs with hlt
    · simp only [decide_eq_true_eq] at hlt
      refine ⟨by simp [toPoly, toPoly_pTrim], ?_⟩
      simp only [toPoly_pTrim]
      by_cases ha0 : pTrim a = []
      · rw [(toPoly_eq_zero_iff_pTrim_nil a).mpr ha0, Polynomial.degree_zero]
        exact bot_lt_iff_ne_bot.mpr (Polynomial.degree_ne_bot.mpr hb)
      · have ha_ne : toPoly a ≠ 0 := fun h => ha0 ((toPoly_eq_zero_iff_pTrim_nil a).mp h)
        rw [Polynomial.degree_eq_natDegree ha_ne, Polynomial.degree_eq_natDegree hb,
          ← pDeg_eq_natDegree, ← pDeg_eq_natDegree]
        unfold pDeg
        have hlen_a : 0 < (pTrim a).length := List.length_pos_iff.mpr ha0
        have hlen_b : 0 < (pTrim b).length := List.length_pos_iff.mpr hb_ne
        exact_mod_cast (show (pTrim a).length - 1 < (pTrim b).length - 1 by omega)
    · simp only [decide_eq_true_eq, not_lt] at hlt
      have hb_pos : 0 < (pTrim b).length := List.length_pos_iff.mpr hb_ne
      have ha_pos : 0 < (pTrim a).length := by omega
      have ha_ne : pTrim a ≠ [] := List.ne_nil_of_length_pos ha_pos
      set d := (pTrim a).length - (pTrim b).length
      set c := pLead (pTrim a) / pLead (pTrim b)
      set qTerm := pMonomial d c
      set rem := pSub (pTrim a) (pMul qTerm (pTrim b))
      have hrem_len : (pTrim rem).length < (pTrim a).length := by
        by_cases hr0 : pTrim rem = []
        · rw [hr0]; simp [ha_pos]
        · have hrem_ne : toPoly rem ≠ 0 := fun h => hr0 ((toPoly_eq_zero_iff_pTrim_nil rem).mp h)
          have hrem_pos : 0 < (pTrim rem).length := List.length_pos_iff.mpr hr0
          have hdeg_lt : (toPoly rem).natDegree < (toPoly a).natDegree := by
            have hrem_eq : toPoly rem = toPoly a - C c * X ^ d * toPoly b := by
              simp [rem, qTerm, toPoly_pSub, toPoly_pMul, toPoly_pMonomial, toPoly_pTrim]
            have hlead_b : (toPoly b).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
            have hdeg_a : (toPoly a).natDegree = (pTrim a).length - 1 := (pDeg_eq_natDegree a).symm
            have hdeg_b : (toPoly b).natDegree = (pTrim b).length - 1 := (pDeg_eq_natDegree b).symm
            have hd_eq : d + (toPoly b).natDegree = (toPoly a).natDegree := by omega
            have hcoeff_zero : ∀ k, (toPoly a).natDegree ≤ k → (toPoly rem).coeff k = 0 := by
              intro k hk
              rw [hrem_eq, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow_mul']
              by_cases hkeq : k = (toPoly a).natDegree
              · subst hkeq
                have hdk : d ≤ (toPoly a).natDegree := by omega
                rw [ite_eq_left_iff.mpr (fun h => absurd hdk h)]
                have hsub_d : (toPoly a).natDegree - d = (toPoly b).natDegree := by omega
                rw [hsub_d, ← Polynomial.leadingCoeff, ← Polynomial.leadingCoeff]
                have hc_eq : c = (toPoly a).leadingCoeff / (toPoly b).leadingCoeff := by
                  simp [c, pLead_eq_leadingCoeff, toPoly_pTrim]
                rw [hc_eq, div_mul_cancel₀ _ hlead_b, sub_self]
              · have hgt : (toPoly a).natDegree < k := lt_of_le_of_ne hk (Ne.symm hkeq)
                have h1 : (toPoly a).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
                rw [h1, zero_sub]
                split_ifs with hdk
                · have h2 : (toPoly b).coeff (k - d) = 0 :=
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                  simp [h2]
                · simp
            have hdeg_pos : 0 < (toPoly a).natDegree := by
              by_contra h0
              have hda0 : (toPoly a).natDegree = 0 := by omega
              have hrem0 : toPoly rem = 0 := by
                ext k; exact hcoeff_zero k (by omega)
              exact hrem_ne hrem0
            have hle : (toPoly rem).natDegree ≤ (toPoly a).natDegree - 1 := by
              rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro k hk
              apply hcoeff_zero
              omega
            omega
          have h1 : pDeg rem < pDeg a := by rw [pDeg_eq_natDegree, pDeg_eq_natDegree]; exact hdeg_lt
          unfold pDeg at h1
          omega
      have hih := ih rem (pTrim b) (by omega) (by rw [toPoly_pTrim]; exact hb)
      obtain ⟨hdiv_ih, hdeg_ih⟩ := hih
      rw [toPoly_pTrim] at hdiv_ih hdeg_ih
      refine ⟨?_, hdeg_ih⟩
      simp only [toPoly_pAdd]
      have hrem_def : toPoly rem = toPoly a - toPoly qTerm * toPoly b := by
        simp [rem, toPoly_pSub, toPoly_pMul, toPoly_pTrim]
      rw [hrem_def] at hdiv_ih
      linear_combination hdiv_ih

lemma toPoly_pDiv_pMod (a b : List ℚ) (hb : toPoly b ≠ 0) :
    toPoly (pDiv a b) = toPoly a / toPoly b ∧ toPoly (pMod a b) = toPoly a % toPoly b := by
  obtain ⟨hdiv, hdeg⟩ := pDivModAux_spec ((pTrim a).length + 1) a b (by omega) hb
  have h1 := EuclideanDomain.div_add_mod (toPoly a) (toPoly b)
  have h2 : toPoly b * (toPoly a / toPoly b - toPoly (pDiv a b)) =
      toPoly (pMod a b) - toPoly a % toPoly b := by
    change toPoly a = toPoly b * toPoly (pDiv a b) + toPoly (pMod a b) at hdiv
    linear_combination h1 + hdiv
  have hq_eq : toPoly a / toPoly b = toPoly (pDiv a b) := by
    by_contra hne
    have hdiff_ne : toPoly a / toPoly b - toPoly (pDiv a b) ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_nonneg : (0 : WithBot ℕ) ≤ (toPoly a / toPoly b - toPoly (pDiv a b)).degree := by
      rw [Polynomial.degree_eq_natDegree hdiff_ne]
      exact WithBot.coe_nonneg.mpr (Nat.zero_le _)
    have hdeg_lhs : (toPoly b).degree ≤ (toPoly b * (toPoly a / toPoly b - toPoly (pDiv a b))).degree := by
      rw [Polynomial.degree_mul]
      exact le_add_of_nonneg_right hdeg_nonneg
    have hdeg_rhs : (toPoly (pMod a b) - toPoly a % toPoly b).degree < (toPoly b).degree := by
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg ?_)
      exact Polynomial.degree_mod_lt (toPoly a) hb
    rw [h2] at hdeg_lhs
    exact not_lt_of_ge hdeg_lhs hdeg_rhs
  refine ⟨hq_eq.symm, ?_⟩
  rw [hq_eq, sub_self, mul_zero] at h2
  exact sub_eq_zero.mp h2.symm

lemma toPoly_pMod_monic (a g : List ℚ) (hg : (toPoly g).Monic) :
    toPoly (pMod a g) = toPoly a %ₘ toPoly g := by
  obtain ⟨hdiv, hdeg⟩ := pDivModAux_spec ((pTrim a).length + 1) a g (by omega) hg.ne_zero
  change toPoly a = toPoly g * toPoly (pDiv a g) + toPoly (pMod a g) at hdiv
  change (toPoly (pMod a g)).degree < (toPoly g).degree at hdeg
  have hdiv' : toPoly (pMod a g) + toPoly g * toPoly (pDiv a g) = toPoly a := by
    rw [add_comm, ← hdiv]
  have huniq := Polynomial.div_modByMonic_unique (toPoly (pDiv a g)) (toPoly (pMod a g)) hg
    ⟨hdiv', hdeg⟩
  exact huniq.2.symm

/-- Executable Euclidean GCD matching `EuclideanDomain.gcd` on `Polynomial ℚ`. -/
def pGcdAux : ℕ → List ℚ → List ℚ → List ℚ
  | 0, _, b => b
  | fuel + 1, a, b =>
    if (pTrim a).isEmpty then b
    else pGcdAux fuel (pMod b a) a

def pGcd (a b : List ℚ) : List ℚ :=
  pGcdAux ((pTrim a).length + 1) a b

lemma pGcdAux_eq : ∀ (fuel : ℕ) (a b : List ℚ),
    (pTrim a).length ≤ fuel →
    toPoly (pGcdAux fuel a b) = EuclideanDomain.gcd (toPoly a) (toPoly b) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hfuel
    have hnil : pTrim a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ha0 : toPoly a = 0 := (toPoly_eq_zero_iff_pTrim_nil a).mpr hnil
    rw [pGcdAux, ha0, EuclideanDomain.gcd_zero_left]
  | succ fuel ih =>
    intro a b hfuel
    unfold pGcdAux
    split_ifs with ha_empty
    · have hnil : pTrim a = [] := List.isEmpty_iff.mp ha_empty
      have ha0 : toPoly a = 0 := (toPoly_eq_zero_iff_pTrim_nil a).mpr hnil
      rw [ha0, EuclideanDomain.gcd_zero_left]
    · have ha_ne_nil : pTrim a ≠ [] := fun h => ha_empty (List.isEmpty_iff.mpr h)
      have ha_ne : toPoly a ≠ 0 := fun h => ha_ne_nil ((toPoly_eq_zero_iff_pTrim_nil a).mp h)
      have hmod := (toPoly_pDiv_pMod b a ha_ne).2
      have hdeg_lt : (toPoly (pMod b a)).degree < (toPoly a).degree := by
        rw [hmod]
        exact Polynomial.degree_mod_lt (toPoly b) ha_ne
      have hlen_lt : (pTrim (pMod b a)).length < (pTrim a).length := by
        by_cases hm0 : pTrim (pMod b a) = []
        · rw [hm0]; exact List.length_pos_iff.mpr ha_ne_nil
        · have hm_ne : toPoly (pMod b a) ≠ 0 := fun h => hm0 ((toPoly_eq_zero_iff_pTrim_nil _).mp h)
          rw [Polynomial.degree_eq_natDegree hm_ne, Polynomial.degree_eq_natDegree ha_ne,
            ← pDeg_eq_natDegree, ← pDeg_eq_natDegree] at hdeg_lt
          have h1 : pDeg (pMod b a) < pDeg a := WithBot.coe_lt_coe.mp hdeg_lt
          unfold pDeg at h1
          have hpa : 0 < (pTrim a).length := List.length_pos_iff.mpr ha_ne_nil
          have hpm : 0 < (pTrim (pMod b a)).length := List.length_pos_iff.mpr hm0
          omega
      rw [ih (pMod b a) a (by omega), hmod, EuclideanDomain.gcd_val (toPoly a) (toPoly b)]

lemma toPoly_pGcd (a b : List ℚ) :
    toPoly (pGcd a b) = EuclideanDomain.gcd (toPoly a) (toPoly b) :=
  pGcdAux_eq ((pTrim a).length + 1) a b (by omega)

/-! ## Executable Determinant and Characteristic Polynomial (Laplace expansion) -/

/-- Executable determinant of an `n × n` matrix of `List ℚ` polynomials via Laplace expansion. -/
def detPoly : ∀ {n : ℕ}, (Fin n → Fin n → List ℚ) → List ℚ
  | 0, _ => [1]
  | n + 1, M =>
    (List.finRange (n + 1)).foldl (fun acc j =>
      let sgn : ℚ := if j.val % 2 = 0 then 1 else -1
      let sub : Fin n → Fin n → List ℚ := fun r c => M r.succ (j.succAbove c)
      pAdd acc (pScale sgn (pMul (M 0 j) (detPoly sub)))) []

private lemma toPoly_foldl_pAdd {ι : Type*} (l : List ι) (f : ι → List ℚ) (init : List ℚ) :
    toPoly (l.foldl (fun acc x => pAdd acc (f x)) init) =
      toPoly init + (l.map (fun x => toPoly (f x))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toPoly_pAdd]
    ring

lemma toPoly_detPoly : ∀ {n : ℕ} (M : Fin n → Fin n → List ℚ),
    toPoly (detPoly M) = Matrix.det (Matrix.of (fun i j => toPoly (M i j))) := by
  intro n
  induction n with
  | zero =>
    intro M
    simp [detPoly, toPoly]
  | succ n ih =>
    intro M
    unfold detPoly
    rw [toPoly_foldl_pAdd, show toPoly [] = 0 from rfl, zero_add]
    rw [Matrix.det_succ_row_zero (Matrix.of (fun i j => toPoly (M i j)))]
    have hsum_fin : ∀ (g : Fin (n + 1) → Polynomial ℚ),
        ((List.finRange (n + 1)).map g).sum = ∑ j : Fin (n + 1), g j := by
      intro g
      rw [Fin.sum_univ_def]
    rw [hsum_fin]
    apply Finset.sum_congr rfl
    intro j _
    simp only [toPoly_pScale, toPoly_pMul, ih, Matrix.of_apply]
    have hsgn : C (if j.val % 2 = 0 then (1 : ℚ) else -1) = (-1 : Polynomial ℚ) ^ (j : ℕ) := by
      rcases Nat.even_or_odd j.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hmod : j.val % 2 = 0 := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hmod h), map_one, hk,
          show k + k = 2 * k by omega, pow_mul]
        norm_num
      · have hmod : j.val % 2 ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hmod), map_neg, map_one, hk, pow_add, pow_mul]
        norm_num
    rw [hsgn, mul_assoc]
    rfl

/-- Executable `critPoly` matching `Belyi.critPoly`. -/
def pMonicDeriv (P : List ℚ) : List ℚ :=
  let d := pDeriv P
  pScale (pLead d)⁻¹ d

lemma toPoly_pMonicDeriv (P : List ℚ) :
    toPoly (pMonicDeriv P) = monicDeriv (toPoly P) := by
  unfold pMonicDeriv monicDeriv
  rw [toPoly_pScale, toPoly_pDeriv, pLead_eq_leadingCoeff, toPoly_pDeriv, mul_comm]

def pCritPoly (P : List ℚ) : List ℚ :=
  let g := pMonicDeriv P
  let m := pDeg g
  let cols : Array (List ℚ) := Array.ofFn (fun j : Fin m => pMod (pMul P (pMonomial j.val 1)) g)
  let M : Fin m → Fin m → ℚ := fun i j => (cols[j.val]!).getD i.val 0
  detPoly (fun i j => if i = j then [-M i j, 1] else [-M i j])

lemma toPoly_pCritPoly {P : List ℚ} (hP : 1 ≤ (toPoly P).natDegree) :
    toPoly (pCritPoly P) = critPoly (toPoly P) := by
  unfold pCritPoly critPoly
  set g := pMonicDeriv P
  have hg_eq : toPoly g = monicDeriv (toPoly P) := toPoly_pMonicDeriv P
  have hg_monic : (toPoly g).Monic := hg_eq ▸ monicDeriv_monic hP
  have hm_eq : pDeg g = (monicDeriv (toPoly P)).natDegree := by
    rw [pDeg_eq_natDegree, hg_eq]
  rw [toPoly_detPoly, Matrix.charpoly]
  have hM_eq : ∀ (i j : Fin (pDeg g)),
      ((Array.ofFn (fun j : Fin (pDeg g) => pMod (pMul P (pMonomial j.val 1)) g))[j.val]!).getD i.val 0 =
        ((toPoly P * X ^ (j : ℕ)) %ₘ monicDeriv (toPoly P)).coeff i.val := by
    intro i j
    have hget : (Array.ofFn (fun j : Fin (pDeg g) => pMod (pMul P (pMonomial j.val 1)) g))[j.val]! =
        pMod (pMul P (pMonomial j.val 1)) g := by
      rw [getElem!_pos _ _ (by simp)]
      simp
    rw [hget, ← coeff_toPoly, toPoly_pMod_monic _ _ hg_monic, toPoly_pMul, toPoly_pMonomial,
      map_one, one_mul, hg_eq]
  let e : Fin (pDeg g) ≃ Fin (monicDeriv (toPoly P)).natDegree := finCongr hm_eq
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  have he_iff : e.symm i = e.symm j ↔ i = j := e.symm.injective.eq_iff
  simp only [he_iff, hM_eq]
  have hval_i : (e.symm i : ℕ) = (i : ℕ) := rfl
  have hval_j : (e.symm j : ℕ) = (j : ℕ) := rfl
  rw [hval_i, hval_j]
  split_ifs with hij
  · simp [toPoly, mulMatrix, sub_eq_add_neg, add_comm]
  · simp [toPoly, mulMatrix]

/-! ## Executable Step 1, Step 2, Radical, and Final Bound -/

def pStep1Aux : ℕ → List ℚ → List ℚ × List ℚ
  | 0, _ => ([0, 1], [])
  | fuel + 1, P =>
    if 2 ≤ pDeg P then
      let q := pCritPoly P
      let (T₁, S₁) := pStep1Aux fuel q
      (pComp T₁ q, pEval T₁ 0 :: S₁)
    else
      ([0, 1], [])

lemma pStep1Aux_eq : ∀ (fuel : ℕ) (P : List ℚ),
    (toPoly P).natDegree ≤ fuel →
    toPoly (pStep1Aux fuel P).1 = (step1Aux (toPoly P)).1 ∧
    (pStep1Aux fuel P).2 = (step1Aux (toPoly P)).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro P hfuel
    have h0 : (toPoly P).natDegree = 0 := by omega
    unfold pStep1Aux step1Aux
    simp [h0, toPoly]
  | succ fuel ih =>
    intro P hfuel
    unfold pStep1Aux
    rw [step1Aux]
    rw [pDeg_eq_natDegree]
    split_ifs with h2
    · have h1 : 1 ≤ (toPoly P).natDegree := by omega
      have hq_eq : toPoly (pCritPoly P) = critPoly (toPoly P) := toPoly_pCritPoly h1
      have hq_deg : (toPoly (pCritPoly P)).natDegree ≤ fuel := by
        rw [hq_eq, critPoly_natDegree h1]; omega
      have hih := ih (pCritPoly P) hq_deg
      rw [hq_eq] at hih
      dsimp only
      refine ⟨?_, ?_⟩
      · rw [toPoly_pComp, hih.1, hq_eq]
      · rw [pEval_eq_eval, hih.1, hih.2]
    · simp [toPoly]

def pBelyiPoly (m n : ℕ) : List ℚ :=
  let c : ℚ := ((m + n : ℚ) ^ (m + n)) / ((m : ℚ) ^ m * (n : ℚ) ^ n)
  pMul (pMul [c] (pPow [0, 1] m)) (pPow [1, -1] n)

lemma toPoly_pBelyiPoly (m n : ℕ) : toPoly (pBelyiPoly m n) = belyiPoly m n := by
  unfold pBelyiPoly belyiPoly
  simp only [toPoly_pMul, toPoly_pPow, toPoly, map_zero, zero_add, mul_zero, add_zero,
    map_one, mul_one, map_neg]
  congr 1
  ring

def pAffineMap (a b : ℚ) : List ℚ := pScale (b - a)⁻¹ [-a, 1]

lemma toPoly_pAffineMap (a b : ℚ) : toPoly (pAffineMap a b) = affineMap a b := by
  unfold pAffineMap affineMap
  simp only [toPoly_pScale, toPoly, map_neg, map_one, mul_zero, add_zero, mul_one]
  ring

def pCollapseStep (a b c : ℚ) : List ℚ :=
  let ℓ := pAffineMap a b
  let r := pEval ℓ c
  let m := r.num.toNat
  let n := r.den - m
  pComp (pBelyiPoly m n) ℓ

lemma toPoly_pCollapseStep (a b c : ℚ) : toPoly (pCollapseStep a b c) = collapseStep a b c := by
  unfold pCollapseStep collapseStep
  rw [toPoly_pComp, toPoly_pBelyiPoly, toPoly_pAffineMap, pEval_eq_eval, toPoly_pAffineMap]

def pReduceToZeroOneAux : ℕ → List ℚ → ℚ → List ℚ → List ℚ
  | 0, P, r₀, S =>
    match S.dedup.filter (· ≠ r₀) with
    | [] => pComp [-r₀, 1] P
    | r₁ :: _ => pComp (pAffineMap r₀ r₁) P
  | fuel + 1, P, r₀, S =>
    let Sd := S.dedup
    if 3 ≤ Sd.length then
      let (a, b, c) := pickMinMaxMid Sd
      let φ := pCollapseStep a b c
      pReduceToZeroOneAux fuel (pComp φ P) (pEval φ r₀) (Sd.map (pEval φ))
    else
      match Sd.filter (· ≠ r₀) with
      | [] => pComp [-r₀, 1] P
      | r₁ :: _ => pComp (pAffineMap r₀ r₁) P

lemma toPoly_pReduceToZeroOneAux : ∀ (fuel : ℕ) (P : List ℚ) (r₀ : ℚ) (S : List ℚ),
    toPoly (pReduceToZeroOneAux fuel P r₀ S) = reduceToZeroOneAux fuel (toPoly P) r₀ S := by
  intro fuel
  induction fuel with
  | zero =>
    intro P r₀ S
    unfold pReduceToZeroOneAux reduceToZeroOneAux
    cases S.dedup.filter (· ≠ r₀) with
    | nil =>
      rw [toPoly_pComp]
      congr 1; simp [toPoly, sub_eq_add_neg, add_comm]
    | cons r₁ _ =>
      rw [toPoly_pComp, toPoly_pAffineMap]
  | succ fuel ih =>
    intro P r₀ S
    unfold pReduceToZeroOneAux reduceToZeroOneAux
    dsimp only
    split_ifs with h3
    · rw [ih, toPoly_pComp, toPoly_pCollapseStep, pEval_eq_eval, toPoly_pCollapseStep]
      congr 1
      apply List.map_congr_left
      intro x _
      rw [pEval_eq_eval, toPoly_pCollapseStep]
    · cases S.dedup.filter (· ≠ r₀) with
      | nil =>
        rw [toPoly_pComp]
        congr 1; simp [toPoly, sub_eq_add_neg, add_comm]
      | cons r₁ _ =>
        rw [toPoly_pComp, toPoly_pAffineMap]

def pBelyiPolyQ (f : List ℤ) : List ℚ :=
  let P₀ := listIntToRat f
  let (T, S) := pStep1Aux (pDeg P₀) P₀
  let P₁ := pComp T P₀
  let r₀ := pEval T 0
  let S' := r₀ :: S
  pTrim (pReduceToZeroOneAux S'.dedup.length P₁ r₀ S')

lemma toPoly_pBelyiPolyQ (f : List ℤ) :
    toPoly (pBelyiPolyQ f) = belyiPolyQ (toPolyZ f) := by
  unfold pBelyiPolyQ belyiPolyQ reduceToZeroOne
  set P₀ := listIntToRat f
  have hP₀ : toPoly P₀ = (toPolyZ f).map (Int.castRingHom ℚ) := toPoly_listIntToRat f
  have hs1 := pStep1Aux_eq (pDeg P₀) P₀ (by rw [pDeg_eq_natDegree])
  dsimp only at hs1 ⊢
  rw [toPoly_pTrim, toPoly_pReduceToZeroOneAux, toPoly_pComp, hs1.1, pEval_eq_eval, hs1.1, hs1.2, hP₀]

/-- Executable `clearDenomNat`, `sqfreePartQ`, `polyLipschitz`, and `effectiveRothBoundList`. -/
def pClearDenomNat (P : List ℚ) : ℕ :=
  (Finset.range (pDeg P + 1)).lcm (fun i => (P.getD i 0).den)

lemma pClearDenomNat_eq (P : List ℚ) : pClearDenomNat P = clearDenomNat (toPoly P) := by
  unfold pClearDenomNat clearDenomNat
  rw [pDeg_eq_natDegree]
  apply Finset.lcm_congr rfl
  intro i _
  rw [coeff_toPoly]

def pSqfreePartQ (P : List ℚ) : List ℚ :=
  let Q := pMul P (pSub [1] P)
  pTrim (pDiv Q (pGcd Q (pDeriv Q)))

lemma toPoly_pSqfreePartQ {P : List ℚ} (hP : 2 ≤ (toPoly P).natDegree) :
    toPoly (pSqfreePartQ P) = sqfreePartQ (toPoly P) := by
  unfold pSqfreePartQ sqfreePartQ
  rw [toPoly_pTrim]
  have hQ : toPoly (pMul P (pSub [1] P)) = toPoly P * (1 - toPoly P) := by
    simp [toPoly_pMul, toPoly_pSub, toPoly]
  have hQdeg : (toPoly P * (1 - toPoly P)).natDegree = 2 * (toPoly P).natDegree := Q_natDegree hP
  have hQ0 : toPoly P * (1 - toPoly P) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hQdeg; omega
  have hG0 : toPoly (pGcd (pMul P (pSub [1] P)) (pDeriv (pMul P (pSub [1] P)))) ≠ 0 := by
    rw [toPoly_pGcd, toPoly_pDeriv, hQ]
    intro h
    have hd := EuclideanDomain.gcd_dvd_left (toPoly P * (1 - toPoly P))
      (toPoly P * (1 - toPoly P)).derivative
    rw [h, zero_dvd_iff] at hd
    exact hQ0 hd
  rw [(toPoly_pDiv_pMod _ _ hG0).1, toPoly_pGcd, toPoly_pDeriv, hQ]

def pPolyLipschitzClear (R_Q : List ℚ) (B : ℚ) : ℚ :=
  let D := pClearDenomNat R_Q
  max (∑ i ∈ Finset.range (pDeg R_Q + 1),
    ((((D : ℚ) * R_Q.getD i 0).num).natAbs : ℚ) * (i : ℚ) * (|B| + 1) ^ (i - 1)) 1

lemma pPolyLipschitzClear_eq (R_Q : List ℚ) (B : ℚ) :
    pPolyLipschitzClear R_Q B = polyLipschitz (clearDenomPoly (toPoly R_Q)) B := by
  unfold pPolyLipschitzClear polyLipschitz
  dsimp only
  rw [clearDenomPoly_natDegree, pDeg_eq_natDegree, pClearDenomNat_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < (toPoly R_Q).natDegree + 1 := Finset.mem_range.mp hi
  have hcoeff : (clearDenomPoly (toPoly R_Q)).coeff i =
      ((clearDenomNat (toPoly R_Q) : ℚ) * (toPoly R_Q).coeff i).num := by
    unfold clearDenomPoly
    rw [coeff_finset_sum_poly]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi') h
  rw [hcoeff, coeff_toPoly]

/-- **Total executable Effective Roth denominator bound** (`List ℤ → ℚ → ℚ → ℚ → ℕ`, no `noncomputable`). -/
def effectiveRothBoundList (f : List ℤ) (L U ε : ℚ) : ℕ :=
  let P := pBelyiPolyQ f
  let N := pDeg P
  let C₀ := pClearDenomNat P
  let A_lc : ℕ := (((C₀ : ℚ) * pLead P).num).natAbs
  let R_Q := pSqfreePartQ P
  let Q_poly := pMul P (pSub [1] P)
  let K_Q := pDiv (pPow R_Q N) Q_poly
  let D_K := pClearDenomNat K_Q
  let B_int := max |L| |U|
  let M₁ := pPolyLipschitzClear R_Q B_int
  let ε' := min ε (2 * (N : ℚ))
  let δ : ℚ := ε' / (2 * (N : ℚ))
  let K_nat : ℕ := ⌈(((A_lc ^ N : ℕ) : ℚ) * (cutoffQ δ : ℚ) *
      ((C₀ : ℚ) * (D_K : ℚ) * M₁) ^ 2)⌉₊
  let k_exp : ℕ := ⌈(2 : ℚ) / ε'⌉₊
  max (max A_lc 1) (K_nat ^ k_exp)

lemma effectiveRothBoundList_pos (f : List ℤ) (L U ε : ℚ) :
    1 ≤ effectiveRothBoundList f L U ε := by
  unfold effectiveRothBoundList
  exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma effectiveRothBoundList_eq (f : List ℤ) (hf : 2 ≤ (toPolyZ f).natDegree) (L U ε : ℚ) :
    effectiveRothBoundList f L U ε = effectiveRothBound (toPolyZ f) L U ε := by
  unfold effectiveRothBoundList effectiveRothBound
  set P := pBelyiPolyQ f
  have hP_eq : toPoly P = belyiPolyQ (toPolyZ f) := toPoly_pBelyiPolyQ f
  have hP_deg : 2 ≤ (toPoly P).natDegree := hP_eq ▸ (belyiPolyQ_spec (toPolyZ f) hf).1
  have hN : pDeg P = (belyiPolyQ (toPolyZ f)).natDegree := by rw [pDeg_eq_natDegree, hP_eq]
  have hC₀ : pClearDenomNat P = clearDenomNat (belyiPolyQ (toPolyZ f)) := by
    rw [pClearDenomNat_eq, hP_eq]
  have hAlc : (((pClearDenomNat P : ℚ) * pLead P).num).natAbs =
      (clearDenomPoly (belyiPolyQ (toPolyZ f))).leadingCoeff.natAbs := by
    rw [pClearDenomNat_eq, pLead_eq_leadingCoeff, hP_eq]
    have hlc_map : ((clearDenomPoly (belyiPolyQ (toPolyZ f))).leadingCoeff : ℚ) =
        (clearDenomNat (belyiPolyQ (toPolyZ f)) : ℚ) * (belyiPolyQ (toPolyZ f)).leadingCoeff := by
      have h1 := congr_arg Polynomial.leadingCoeff (clearDenomPoly_map (belyiPolyQ (toPolyZ f)))
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
      simpa using h1
    rw [← hlc_map, Rat.num_intCast]
  have hRQ : toPoly (pSqfreePartQ P) = sqfreePartQ (belyiPolyQ (toPolyZ f)) := by
    rw [toPoly_pSqfreePartQ hP_deg, hP_eq]
  have hQ : toPoly (pMul P (pSub [1] P)) =
      belyiPolyQ (toPolyZ f) * (1 - belyiPolyQ (toPolyZ f)) := by
    simp [toPoly_pMul, toPoly_pSub, toPoly, hP_eq]
  have hQ0 : toPoly (pMul P (pSub [1] P)) ≠ 0 := by
    rw [hQ]
    have hdeg_P : 2 ≤ (belyiPolyQ (toPolyZ f)).natDegree := hP_eq ▸ hP_deg
    have hd := Q_natDegree hdeg_P
    intro h; rw [h, Polynomial.natDegree_zero] at hd; omega
  have hKQ : toPoly (pDiv (pPow (pSqfreePartQ P) (pDeg P)) (pMul P (pSub [1] P))) =
      sqfreePartQ (belyiPolyQ (toPolyZ f)) ^ (belyiPolyQ (toPolyZ f)).natDegree /
        (belyiPolyQ (toPolyZ f) * (1 - belyiPolyQ (toPolyZ f))) := by
    rw [(toPoly_pDiv_pMod _ _ hQ0).1, toPoly_pPow, hRQ, hN, hQ]
  have hDK : pClearDenomNat (pDiv (pPow (pSqfreePartQ P) (pDeg P)) (pMul P (pSub [1] P))) =
      clearDenomNat (sqfreePartQ (belyiPolyQ (toPolyZ f)) ^
        (belyiPolyQ (toPolyZ f)).natDegree /
        (belyiPolyQ (toPolyZ f) * (1 - belyiPolyQ (toPolyZ f)))) := by
    rw [pClearDenomNat_eq, hKQ]
  have hM₁ : pPolyLipschitzClear (pSqfreePartQ P) (max |L| |U|) =
      polyLipschitz (clearDenomPoly (sqfreePartQ (belyiPolyQ (toPolyZ f)))) (max |L| |U|) := by
    rw [pPolyLipschitzClear_eq, hRQ]
  dsimp only
  rw [hAlc, hDK, hM₁, hN, hC₀]

/-- **Executable Top 500 `#178` — Effective Roth Theorem.**

`effectiveRothBoundList : List ℤ → ℚ → ℚ → ℚ → ℕ` is a total executable Lean 4
algorithm (no `noncomputable`, compiles to native IR) that returns `Q ≥ 1` bounding all
reduced rational approximations `|α - p / q| < q ^ (-2 - ε)`.
-/
theorem effective_roth_executable
    (hABC : OAI.ExplicitABCBound)
    (f : List ℤ) (hf : 2 ≤ (toPolyZ f).natDegree)
    (α : ℝ) (hα_root : aeval α (toPolyZ f) = 0)
    (L U : ℚ) (hL : (L : ℝ) ≤ α) (hU : α ≤ (U : ℝ))
    (ε : ℚ) (hε : 0 < ε) :
    1 ≤ effectiveRothBoundList f L U ε ∧
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(2 : ℝ) - (ε : ℝ)) →
      q ≤ effectiveRothBoundList f L U ε := by
  refine ⟨effectiveRothBoundList_pos f L U ε, ?_⟩
  rw [effectiveRothBoundList_eq f hf L U ε]
  exact effective_roth_theorem hABC (toPolyZ f) hf α hα_root L U hL hU ε hε

end EffectiveRoth.Computable
