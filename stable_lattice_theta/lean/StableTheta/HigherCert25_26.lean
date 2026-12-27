import StableTheta.CylindricalCert

/-!
# Exact Cylindrical `(3, 2)` Certificates for `n = 25, 26`

This module proves that no strictly stable global maximizer exists at `t = 1` for
`n ∈ {25, 26}` via exact rational 1D-verified `(3, 2)` axisymmetric cylindrical
Poisson certificates, using ONLY standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound` — zero `sorry`, zero `admit`, zero `native_decide`).

Contents:
1. **Arbitrary-degree interval polynomial library** (`List Ival` with Horner Taylor shift,
   centered Taylor lower bound `polyCenteredLo`, and ray positivity `polyGeOnRay`).
2. **Exact `(3, 2)` cylindrical basis** (`lagZ3`, `lagRho2`, `basisPoly32`, `basisSign32`),
   `Cert32`, and exact quadratic-in-`t` reduction of `Q_p(s, t)` and `Q_d(s*, t*)`.
3. **Pure-`ℤ` computable verifier** (`checkCert32`) and its **Master Soundness Theorem**
   (`cert32_sound`).
4. **All 37 exact rational certificates** (8 for `n = 25`, 29 for `n = 26`) covering
   `[1, L_end_25_26 n]` with `L_end_25_26 n > L_1(n)`, all kernel-checked via `decide`,
   and the unified theorem `no_interior_global_max_25_to_26`.
-/

namespace StableTheta.HigherCert25_26

open Real StableTheta.CylindricalCert

/-! ## Section 1: Generic `List Ival` Polynomial Arithmetic & Soundness -/

/-- Real polynomial evaluation `∑ k, cs[k] * x^k` via Horner's rule. -/
def polyEvalR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: rest, x => a + x * polyEvalR rest x

/-- Interval enclosure of a real coefficient list. -/
def PolyMem (p : List Ival) (ps : List ℝ) : Prop :=
  List.Forall₂ Ival.mem p ps

def polyAddI : List Ival → List Ival → List Ival
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => a.add b :: polyAddI p q

def polyAddR : List ℝ → List ℝ → List ℝ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddR p q

lemma polyAddI_mem {p q : List Ival} {ps qs : List ℝ}
    (hp : PolyMem p ps) (hq : PolyMem q qs) :
    PolyMem (polyAddI p q) (polyAddR ps qs) := by
  induction hp generalizing q qs with
  | nil => simpa [polyAddI, polyAddR] using hq
  | cons ha hrest ih =>
    cases hq with
    | nil => exact List.Forall₂.cons ha hrest
    | cons hb hqrest =>
      exact List.Forall₂.cons (Ival.add_mem ha hb) (ih hqrest)

lemma polyEvalR_add (ps qs : List ℝ) (x : ℝ) :
    polyEvalR (polyAddR ps qs) x = polyEvalR ps x + polyEvalR qs x := by
  induction ps generalizing qs with
  | nil => simp [polyAddR, polyEvalR]
  | cons a p ih =>
    cases qs with
    | nil => simp [polyAddR, polyEvalR]
    | cons b q =>
      simp only [polyAddR, polyEvalR, ih]
      ring

def polySubI : List Ival → List Ival → List Ival
  | [], q => q.map Ival.neg
  | p, [] => p
  | a :: p, b :: q => a.sub b :: polySubI p q

def polySubR : List ℝ → List ℝ → List ℝ
  | [], q => q.map (- ·)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: polySubR p q

lemma polyNegI_mem {q : List Ival} {qs : List ℝ} (hq : PolyMem q qs) :
    PolyMem (q.map Ival.neg) (qs.map (- ·)) := by
  induction hq with
  | nil => exact List.Forall₂.nil
  | cons hb _ ih => exact List.Forall₂.cons (Ival.neg_mem hb) ih

lemma polyEvalR_neg (qs : List ℝ) (x : ℝ) :
    polyEvalR (qs.map (- ·)) x = -polyEvalR qs x := by
  induction qs with
  | nil => simp [polyEvalR]
  | cons b q ih => simp [polyEvalR, ih]; ring

lemma polySubI_mem {p q : List Ival} {ps qs : List ℝ}
    (hp : PolyMem p ps) (hq : PolyMem q qs) :
    PolyMem (polySubI p q) (polySubR ps qs) := by
  induction hp generalizing q qs with
  | nil => simpa [polySubI, polySubR] using polyNegI_mem hq
  | cons ha hrest ih =>
    cases hq with
    | nil => exact List.Forall₂.cons ha hrest
    | cons hb hqrest =>
      exact List.Forall₂.cons (Ival.sub_mem ha hb) (ih hqrest)

lemma polyEvalR_sub (ps qs : List ℝ) (x : ℝ) :
    polyEvalR (polySubR ps qs) x = polyEvalR ps x - polyEvalR qs x := by
  induction ps generalizing qs with
  | nil => simp [polySubR, polyEvalR, polyEvalR_neg]
  | cons a p ih =>
    cases qs with
    | nil => simp [polySubR, polyEvalR]
    | cons b q =>
      simp only [polySubR, polyEvalR, ih]
      ring

def polyScaleI (c : Ival) (p : List Ival) : List Ival :=
  p.map c.mul

def polyScaleR (c : ℝ) (ps : List ℝ) : List ℝ :=
  ps.map (c * ·)

lemma polyScaleI_mem {c : Ival} {cr : ℝ} {p : List Ival} {ps : List ℝ}
    (hc : c.mem cr) (hp : PolyMem p ps) :
    PolyMem (polyScaleI c p) (polyScaleR cr ps) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons ha _ ih => exact List.Forall₂.cons (Ival.mul_mem hc ha) ih

lemma polyEvalR_scale (c : ℝ) (ps : List ℝ) (x : ℝ) :
    polyEvalR (polyScaleR c ps) x = c * polyEvalR ps x := by
  induction ps with
  | nil => simp [polyScaleR, polyEvalR]
  | cons a p ih =>
    change c * a + x * polyEvalR (polyScaleR c p) x = c * (a + x * polyEvalR p x)
    rw [ih]; ring

def polyMulI : List Ival → List Ival → List Ival
  | [], _ => []
  | a :: rest, q => polyAddI (polyScaleI a q) (Ival.ofInt 0 :: polyMulI rest q)

def polyMulR : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | a :: rest, q => polyAddR (polyScaleR a q) (0 :: polyMulR rest q)

lemma polyMulI_mem {p q : List Ival} {ps qs : List ℝ}
    (hp : PolyMem p ps) (hq : PolyMem q qs) :
    PolyMem (polyMulI p q) (polyMulR ps qs) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons ha _ ih =>
    exact polyAddI_mem (polyScaleI_mem ha hq)
      (List.Forall₂.cons (by simpa using Ival.ofInt_mem 0) ih)

lemma polyEvalR_mul (ps qs : List ℝ) (x : ℝ) :
    polyEvalR (polyMulR ps qs) x = polyEvalR ps x * polyEvalR qs x := by
  induction ps with
  | nil => simp [polyMulR, polyEvalR]
  | cons a p ih =>
    simp only [polyMulR, polyEvalR_add, polyEvalR_scale, polyEvalR, ih]
    ring

/-- Single-pass step for Horner Taylor shift: computes `prev + (m + δ) * q(δ)`.
Using a single recursive reference to `q` avoids exponential blowup in the Lean kernel. -/
def polyShiftStepAuxI (m : Ival) (prev : Ival) : List Ival → List Ival
  | [] => [prev]
  | c :: rest => prev.add (m.mul c) :: polyShiftStepAuxI m c rest

def polyShiftStepAuxR (m : ℝ) (prev : ℝ) : List ℝ → List ℝ
  | [] => [prev]
  | c :: rest => (prev + m * c) :: polyShiftStepAuxR m c rest

lemma polyShiftStepAuxI_mem {m : Ival} {mr : ℝ} {prev : Ival} {prevr : ℝ}
    {q : List Ival} {qs : List ℝ}
    (hm : m.mem mr) (hprev : prev.mem prevr) (hq : PolyMem q qs) :
    PolyMem (polyShiftStepAuxI m prev q) (polyShiftStepAuxR mr prevr qs) := by
  induction hq generalizing prev prevr with
  | nil => exact List.Forall₂.cons hprev .nil
  | cons hc _ ih =>
    exact List.Forall₂.cons (Ival.add_mem hprev (Ival.mul_mem hm hc)) (ih hc)

lemma polyEvalR_shiftStepAux (m prev : ℝ) (qs : List ℝ) (δ : ℝ) :
    polyEvalR (polyShiftStepAuxR m prev qs) δ = prev + (m + δ) * polyEvalR qs δ := by
  induction qs generalizing prev with
  | nil => simp [polyShiftStepAuxR, polyEvalR]
  | cons c rest ih =>
    simp only [polyShiftStepAuxR, polyEvalR, ih]
    ring

/-- Horner Taylor shift: `polyEvalR (polyShiftR m ps) δ = polyEvalR ps (m + δ)`. -/
def polyShiftI (m : Ival) : List Ival → List Ival
  | [] => []
  | a :: rest => polyShiftStepAuxI m a (polyShiftI m rest)

def polyShiftR (m : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: rest => polyShiftStepAuxR m a (polyShiftR m rest)

lemma polyShiftI_mem {m : Ival} {mr : ℝ} {p : List Ival} {ps : List ℝ}
    (hm : m.mem mr) (hp : PolyMem p ps) :
    PolyMem (polyShiftI m p) (polyShiftR mr ps) := by
  induction hp with
  | nil => exact List.Forall₂.nil
  | cons ha _ ih => exact polyShiftStepAuxI_mem hm ha ih

lemma polyEvalR_shift (m : ℝ) (ps : List ℝ) (δ : ℝ) :
    polyEvalR (polyShiftR m ps) δ = polyEvalR ps (m + δ) := by
  induction ps with
  | nil => simp [polyShiftR, polyEvalR]
  | cons a p ih =>
    simp only [polyShiftR, polyEvalR_shiftStepAux, polyEvalR, ih]

@[inline] def scaleNatI (k : ℤ) (a : Ival) : Ival := ⟨k * a.lo, k * a.hi⟩

lemma scaleNatI_mem {k : ℤ} (hk : 0 ≤ k) {a : Ival} {x : ℝ} (ha : a.mem x) :
    (scaleNatI k a).mem ((k : ℝ) * x) := by
  have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp only [Ival.mem, scaleNatI, Int.cast_mul, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 hkr, mul_le_mul_of_nonneg_left ha.2 hkr⟩

@[inline] def mulPosI (a b : Ival) : Ival :=
  ⟨divFloor (a.lo * b.lo) S, divCeil (a.hi * b.hi) S⟩

lemma mulPosI_mem {a b : Ival} {x y : ℝ} (ha : a.mem x) (hb : b.mem y)
    (halo : 0 ≤ a.lo) (hblo : 0 ≤ b.lo) :
    (mulPosI a b).mem (x * y) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have haloR : (0 : ℝ) ≤ (a.lo : ℝ) / (S : ℝ) := div_nonneg_of_int halo
  have hbloR : (0 : ℝ) ≤ (b.lo : ℝ) / (S : ℝ) := div_nonneg_of_int hblo
  have hx0 : 0 ≤ x := le_trans haloR ha.1
  have hy0 : 0 ≤ y := le_trans hbloR hb.1
  have hfl := divFloor_le_div (a.lo * b.lo) S_pos
  have hcl := div_le_divCeil (a.hi * b.hi) S_pos
  simp only [Ival.mem, mulPosI]
  constructor
  · calc ((divFloor (a.lo * b.lo) S : ℤ) : ℝ) / (S : ℝ)
        ≤ (((a.lo * b.lo : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
      _ = ((a.lo : ℝ) / (S : ℝ)) * ((b.lo : ℝ) / (S : ℝ)) := by push_cast; ring
      _ ≤ x * y := mul_le_mul ha.1 hb.1 hbloR hx0
  · calc x * y
        ≤ ((a.hi : ℝ) / (S : ℝ)) * ((b.hi : ℝ) / (S : ℝ)) :=
          mul_le_mul ha.2 hb.2 hy0 (le_trans hx0 ha.2)
      _ = (((a.hi * b.hi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
      _ ≤ ((divCeil (a.hi * b.hi) S : ℤ) : ℝ) / (S : ℝ) := by gcongr

lemma mulPosI_lo_nonneg {a b : Ival} (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) :
    0 ≤ (mulPosI a b).lo :=
  Int.ediv_nonneg (mul_nonneg ha hb) (le_of_lt S_pos)

@[inline] def mulNonnegLI (m a : Ival) : Ival :=
  ⟨if a.lo < 0 then divFloor (m.hi * a.lo) S else divFloor (m.lo * a.lo) S,
   if a.hi < 0 then divCeil (m.lo * a.hi) S else divCeil (m.hi * a.hi) S⟩

lemma mulNonnegLI_mem {m a : Ival} {mr x : ℝ} (hm : m.mem mr) (ha : a.mem x) (hmlo : 0 ≤ m.lo) :
    (mulNonnegLI m a).mem (mr * x) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hmloR : (0 : ℝ) ≤ (m.lo : ℝ) / (S : ℝ) := div_nonneg_of_int hmlo
  have hmr0 : 0 ≤ mr := le_trans hmloR hm.1
  have hmhiR : (0 : ℝ) ≤ (m.hi : ℝ) / (S : ℝ) := le_trans hmr0 hm.2
  simp only [Ival.mem, mulNonnegLI]
  constructor
  · split_ifs with hneg
    · have hfl := divFloor_le_div (m.hi * a.lo) S_pos
      have haloR : (a.lo : ℝ) / (S : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hneg) (le_of_lt hS)
      calc ((divFloor (m.hi * a.lo) S : ℤ) : ℝ) / (S : ℝ)
          ≤ (((m.hi * a.lo : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
        _ = ((m.hi : ℝ) / (S : ℝ)) * ((a.lo : ℝ) / (S : ℝ)) := by push_cast; ring
        _ ≤ mr * ((a.lo : ℝ) / (S : ℝ)) := mul_le_mul_of_nonpos_right hm.2 haloR
        _ ≤ mr * x := mul_le_mul_of_nonneg_left ha.1 hmr0
    · push Not at hneg
      have hfl := divFloor_le_div (m.lo * a.lo) S_pos
      have haloR : (0 : ℝ) ≤ (a.lo : ℝ) / (S : ℝ) := div_nonneg_of_int hneg
      calc ((divFloor (m.lo * a.lo) S : ℤ) : ℝ) / (S : ℝ)
          ≤ (((m.lo * a.lo : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
        _ = ((m.lo : ℝ) / (S : ℝ)) * ((a.lo : ℝ) / (S : ℝ)) := by push_cast; ring
        _ ≤ mr * x := mul_le_mul hm.1 ha.1 haloR hmr0
  · split_ifs with hneg
    · have hcl := div_le_divCeil (m.lo * a.hi) S_pos
      have hahiR : (a.hi : ℝ) / (S : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hneg) (le_of_lt hS)
      calc mr * x
          ≤ mr * ((a.hi : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left ha.2 hmr0
        _ ≤ ((m.lo : ℝ) / (S : ℝ)) * ((a.hi : ℝ) / (S : ℝ)) := mul_le_mul_of_nonpos_right hm.1 hahiR
        _ = (((m.lo * a.hi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (m.lo * a.hi) S : ℤ) : ℝ) / (S : ℝ) := by gcongr
    · push Not at hneg
      have hcl := div_le_divCeil (m.hi * a.hi) S_pos
      have hahiR : (0 : ℝ) ≤ (a.hi : ℝ) / (S : ℝ) := div_nonneg_of_int hneg
      calc mr * x
          ≤ mr * ((a.hi : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left ha.2 hmr0
        _ ≤ ((m.hi : ℝ) / (S : ℝ)) * ((a.hi : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_right hm.2 hahiR
        _ = (((m.hi * a.hi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (m.hi * a.hi) S : ℤ) : ℝ) / (S : ℝ) := by gcongr

/-- Flat binomial Taylor shift for degree ≤ 7 when `0 ≤ m.lo` (avoids call-by-name blowup in the kernel). -/
def polyShiftFastI (m : Ival) : List Ival → List Ival
  | [] => []
  | [c0] => [c0]
  | [c0, c1] => [c0.add (mulNonnegLI m c1), c1]
  | [c0, c1, c2] =>
    let m2 := mulPosI m m
    [ (c0.add (mulNonnegLI m c1)).add (mulNonnegLI m2 c2),
      c1.add (scaleNatI 2 (mulNonnegLI m c2)),
      c2 ]
  | [c0, c1, c2, c3] =>
    let m2 := mulPosI m m
    let m3 := mulPosI m2 m
    [ ((c0.add (mulNonnegLI m c1)).add (mulNonnegLI m2 c2)).add (mulNonnegLI m3 c3),
      (c1.add (scaleNatI 2 (mulNonnegLI m c2))).add (scaleNatI 3 (mulNonnegLI m2 c3)),
      c2.add (scaleNatI 3 (mulNonnegLI m c3)),
      c3 ]
  | [c0, c1, c2, c3, c4] =>
    let m2 := mulPosI m m
    let m3 := mulPosI m2 m
    let m4 := mulPosI m2 m2
    [ (((c0.add (mulNonnegLI m c1)).add (mulNonnegLI m2 c2)).add (mulNonnegLI m3 c3)).add (mulNonnegLI m4 c4),
      ((c1.add (scaleNatI 2 (mulNonnegLI m c2))).add (scaleNatI 3 (mulNonnegLI m2 c3))).add (scaleNatI 4 (mulNonnegLI m3 c4)),
      (c2.add (scaleNatI 3 (mulNonnegLI m c3))).add (scaleNatI 6 (mulNonnegLI m2 c4)),
      c3.add (scaleNatI 4 (mulNonnegLI m c4)),
      c4 ]
  | [c0, c1, c2, c3, c4, c5] =>
    let m2 := mulPosI m m
    let m3 := mulPosI m2 m
    let m4 := mulPosI m2 m2
    let m5 := mulPosI m4 m
    [ ((((c0.add (mulNonnegLI m c1)).add (mulNonnegLI m2 c2)).add (mulNonnegLI m3 c3)).add (mulNonnegLI m4 c4)).add (mulNonnegLI m5 c5),
      (((c1.add (scaleNatI 2 (mulNonnegLI m c2))).add (scaleNatI 3 (mulNonnegLI m2 c3))).add (scaleNatI 4 (mulNonnegLI m3 c4))).add (scaleNatI 5 (mulNonnegLI m4 c5)),
      ((c2.add (scaleNatI 3 (mulNonnegLI m c3))).add (scaleNatI 6 (mulNonnegLI m2 c4))).add (scaleNatI 10 (mulNonnegLI m3 c5)),
      (c3.add (scaleNatI 4 (mulNonnegLI m c4))).add (scaleNatI 10 (mulNonnegLI m2 c5)),
      c4.add (scaleNatI 5 (mulNonnegLI m c5)),
      c5 ]
  | [c0, c1, c2, c3, c4, c5, c6] =>
    let m2 := mulPosI m m
    let m3 := mulPosI m2 m
    let m4 := mulPosI m2 m2
    let m5 := mulPosI m4 m
    let m6 := mulPosI m4 m2
    [ (((((c0.add (mulNonnegLI m c1)).add (mulNonnegLI m2 c2)).add (mulNonnegLI m3 c3)).add (mulNonnegLI m4 c4)).add (mulNonnegLI m5 c5)).add (mulNonnegLI m6 c6),
      ((((c1.add (scaleNatI 2 (mulNonnegLI m c2))).add (scaleNatI 3 (mulNonnegLI m2 c3))).add (scaleNatI 4 (mulNonnegLI m3 c4))).add (scaleNatI 5 (mulNonnegLI m4 c5))).add (scaleNatI 6 (mulNonnegLI m5 c6)),
      (((c2.add (scaleNatI 3 (mulNonnegLI m c3))).add (scaleNatI 6 (mulNonnegLI m2 c4))).add (scaleNatI 10 (mulNonnegLI m3 c5))).add (scaleNatI 15 (mulNonnegLI m4 c6)),
      ((c3.add (scaleNatI 4 (mulNonnegLI m c4))).add (scaleNatI 10 (mulNonnegLI m2 c5))).add (scaleNatI 20 (mulNonnegLI m3 c6)),
      (c4.add (scaleNatI 5 (mulNonnegLI m c5))).add (scaleNatI 15 (mulNonnegLI m2 c6)),
      c5.add (scaleNatI 6 (mulNonnegLI m c6)),
      c6 ]
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
    let m2 := mulPosI m m
    let m3 := mulPosI m2 m
    let m4 := mulPosI m2 m2
    let m5 := mulPosI m4 m
    let m6 := mulPosI m4 m2
    let m7 := mulPosI m6 m
    [ ((((((c0.add (mulNonnegLI m c1)).add (mulNonnegLI m2 c2)).add (mulNonnegLI m3 c3)).add (mulNonnegLI m4 c4)).add (mulNonnegLI m5 c5)).add (mulNonnegLI m6 c6)).add (mulNonnegLI m7 c7),
      (((((c1.add (scaleNatI 2 (mulNonnegLI m c2))).add (scaleNatI 3 (mulNonnegLI m2 c3))).add (scaleNatI 4 (mulNonnegLI m3 c4))).add (scaleNatI 5 (mulNonnegLI m4 c5))).add (scaleNatI 6 (mulNonnegLI m5 c6))).add (scaleNatI 7 (mulNonnegLI m6 c7)),
      ((((c2.add (scaleNatI 3 (mulNonnegLI m c3))).add (scaleNatI 6 (mulNonnegLI m2 c4))).add (scaleNatI 10 (mulNonnegLI m3 c5))).add (scaleNatI 15 (mulNonnegLI m4 c6))).add (scaleNatI 21 (mulNonnegLI m5 c7)),
      (((c3.add (scaleNatI 4 (mulNonnegLI m c4))).add (scaleNatI 10 (mulNonnegLI m2 c5))).add (scaleNatI 20 (mulNonnegLI m3 c6))).add (scaleNatI 35 (mulNonnegLI m4 c7)),
      ((c4.add (scaleNatI 5 (mulNonnegLI m c5))).add (scaleNatI 15 (mulNonnegLI m2 c6))).add (scaleNatI 35 (mulNonnegLI m3 c7)),
      (c5.add (scaleNatI 6 (mulNonnegLI m c6))).add (scaleNatI 21 (mulNonnegLI m2 c7)),
      c6.add (scaleNatI 7 (mulNonnegLI m c7)),
      c7 ]
  | p => polyShiftI m p

def polyShiftFastR (m : ℝ) : List ℝ → List ℝ
  | [] => []
  | [c0] => [c0]
  | [c0, c1] => [c0 + m * c1, c1]
  | [c0, c1, c2] =>
    let m2 := m * m
    [ (c0 + m * c1) + m2 * c2, c1 + 2 * (m * c2), c2 ]
  | [c0, c1, c2, c3] =>
    let m2 := m * m; let m3 := m2 * m
    [ ((c0 + m * c1) + m2 * c2) + m3 * c3,
      (c1 + 2 * (m * c2)) + 3 * (m2 * c3),
      c2 + 3 * (m * c3), c3 ]
  | [c0, c1, c2, c3, c4] =>
    let m2 := m * m; let m3 := m2 * m; let m4 := m2 * m2
    [ (((c0 + m * c1) + m2 * c2) + m3 * c3) + m4 * c4,
      ((c1 + 2 * (m * c2)) + 3 * (m2 * c3)) + 4 * (m3 * c4),
      (c2 + 3 * (m * c3)) + 6 * (m2 * c4),
      c3 + 4 * (m * c4), c4 ]
  | [c0, c1, c2, c3, c4, c5] =>
    let m2 := m * m; let m3 := m2 * m; let m4 := m2 * m2; let m5 := m4 * m
    [ ((((c0 + m * c1) + m2 * c2) + m3 * c3) + m4 * c4) + m5 * c5,
      (((c1 + 2 * (m * c2)) + 3 * (m2 * c3)) + 4 * (m3 * c4)) + 5 * (m4 * c5),
      ((c2 + 3 * (m * c3)) + 6 * (m2 * c4)) + 10 * (m3 * c5),
      (c3 + 4 * (m * c4)) + 10 * (m2 * c5),
      c4 + 5 * (m * c5), c5 ]
  | [c0, c1, c2, c3, c4, c5, c6] =>
    let m2 := m * m; let m3 := m2 * m; let m4 := m2 * m2; let m5 := m4 * m; let m6 := m4 * m2
    [ (((((c0 + m * c1) + m2 * c2) + m3 * c3) + m4 * c4) + m5 * c5) + m6 * c6,
      ((((c1 + 2 * (m * c2)) + 3 * (m2 * c3)) + 4 * (m3 * c4)) + 5 * (m4 * c5)) + 6 * (m5 * c6),
      (((c2 + 3 * (m * c3)) + 6 * (m2 * c4)) + 10 * (m3 * c5)) + 15 * (m4 * c6),
      ((c3 + 4 * (m * c4)) + 10 * (m2 * c5)) + 20 * (m3 * c6),
      (c4 + 5 * (m * c5)) + 15 * (m2 * c6),
      c5 + 6 * (m * c6), c6 ]
  | [c0, c1, c2, c3, c4, c5, c6, c7] =>
    let m2 := m * m; let m3 := m2 * m; let m4 := m2 * m2; let m5 := m4 * m; let m6 := m4 * m2; let m7 := m6 * m
    [ ((((((c0 + m * c1) + m2 * c2) + m3 * c3) + m4 * c4) + m5 * c5) + m6 * c6) + m7 * c7,
      (((((c1 + 2 * (m * c2)) + 3 * (m2 * c3)) + 4 * (m3 * c4)) + 5 * (m4 * c5)) + 6 * (m5 * c6)) + 7 * (m6 * c7),
      ((((c2 + 3 * (m * c3)) + 6 * (m2 * c4)) + 10 * (m3 * c5)) + 15 * (m4 * c6)) + 21 * (m5 * c7),
      (((c3 + 4 * (m * c4)) + 10 * (m2 * c5)) + 20 * (m3 * c6)) + 35 * (m4 * c7),
      ((c4 + 5 * (m * c5)) + 15 * (m2 * c6)) + 35 * (m3 * c7),
      (c5 + 6 * (m * c6)) + 21 * (m2 * c7),
      c6 + 7 * (m * c7), c7 ]
  | p => polyShiftR m p

lemma polyShiftFastI_mem {m : Ival} {mr : ℝ} {p : List Ival} {ps : List ℝ}
    (hm : m.mem mr) (hmlo : 0 ≤ m.lo) (hp : PolyMem p ps) :
    PolyMem (polyShiftFastI m p) (polyShiftFastR mr ps) := by
  have hm2 := mulPosI_mem hm hm hmlo hmlo
  have hm2lo := mulPosI_lo_nonneg hmlo hmlo
  have hm3 := mulPosI_mem hm2 hm hm2lo hmlo
  have hm3lo := mulPosI_lo_nonneg hm2lo hmlo
  have hm4 := mulPosI_mem hm2 hm2 hm2lo hm2lo
  have hm4lo := mulPosI_lo_nonneg hm2lo hm2lo
  have hm5 := mulPosI_mem hm4 hm hm4lo hmlo
  have hm5lo := mulPosI_lo_nonneg hm4lo hmlo
  have hm6 := mulPosI_mem hm4 hm2 hm4lo hm2lo
  have hm6lo := mulPosI_lo_nonneg hm4lo hm2lo
  have hm7 := mulPosI_mem hm6 hm hm6lo hmlo
  have hm7lo := mulPosI_lo_nonneg hm6lo hmlo
  have sc := fun {k : ℤ} (hk : 0 ≤ k) {a : Ival} {x : ℝ} (ha : a.mem x) => scaleNatI_mem hk ha
  have mn := fun {u : Ival} {ur : ℝ} (hu : u.mem ur) (hulo : 0 ≤ u.lo) {a : Ival} {x : ℝ} (ha : a.mem x) =>
    mulNonnegLI_mem hu ha hulo
  cases hp with
  | nil => exact .nil
  | cons h0 hp1 => cases hp1 with
    | nil => exact .cons h0 .nil
    | cons h1 hp2 => cases hp2 with
      | nil => exact .cons (Ival.add_mem h0 (mn hm hmlo h1)) (.cons h1 .nil)
      | cons h2 hp3 => cases hp3 with
        | nil =>
          exact .cons (Ival.add_mem (Ival.add_mem h0 (mn hm hmlo h1)) (mn hm2 hm2lo h2))
            (.cons (Ival.add_mem h1 (by simpa using sc (by decide : (0:ℤ) ≤ 2) (mn hm hmlo h2)))
            (.cons h2 .nil))
        | cons h3 hp4 => cases hp4 with
          | nil =>
            exact .cons (Ival.add_mem (Ival.add_mem (Ival.add_mem h0 (mn hm hmlo h1)) (mn hm2 hm2lo h2)) (mn hm3 hm3lo h3))
              (.cons (Ival.add_mem (Ival.add_mem h1 (by simpa using sc (by decide : (0:ℤ) ≤ 2) (mn hm hmlo h2)))
                (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm2 hm2lo h3)))
              (.cons (Ival.add_mem h2 (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm hmlo h3)))
              (.cons h3 .nil)))
          | cons h4 hp5 => cases hp5 with
            | nil =>
              exact .cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h0 (mn hm hmlo h1)) (mn hm2 hm2lo h2)) (mn hm3 hm3lo h3)) (mn hm4 hm4lo h4))
                (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem h1 (by simpa using sc (by decide : (0:ℤ) ≤ 2) (mn hm hmlo h2)))
                  (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm2 hm2lo h3)))
                  (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm3 hm3lo h4)))
                (.cons (Ival.add_mem (Ival.add_mem h2 (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm hmlo h3)))
                  (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm2 hm2lo h4)))
                (.cons (Ival.add_mem h3 (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm hmlo h4)))
                (.cons h4 .nil))))
            | cons h5 hp6 => cases hp6 with
              | nil =>
                exact .cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h0 (mn hm hmlo h1)) (mn hm2 hm2lo h2)) (mn hm3 hm3lo h3)) (mn hm4 hm4lo h4)) (mn hm5 hm5lo h5))
                  (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h1 (by simpa using sc (by decide : (0:ℤ) ≤ 2) (mn hm hmlo h2)))
                    (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm2 hm2lo h3)))
                    (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm3 hm3lo h4)))
                    (by simpa using sc (by decide : (0:ℤ) ≤ 5) (mn hm4 hm4lo h5)))
                  (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem h2 (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm hmlo h3)))
                    (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm2 hm2lo h4)))
                    (by simpa using sc (by decide : (0:ℤ) ≤ 10) (mn hm3 hm3lo h5)))
                  (.cons (Ival.add_mem (Ival.add_mem h3 (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm hmlo h4)))
                    (by simpa using sc (by decide : (0:ℤ) ≤ 10) (mn hm2 hm2lo h5)))
                  (.cons (Ival.add_mem h4 (by simpa using sc (by decide : (0:ℤ) ≤ 5) (mn hm hmlo h5)))
                  (.cons h5 .nil)))))
              | cons h6 hp7 => cases hp7 with
                | nil =>
                  exact .cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h0 (mn hm hmlo h1)) (mn hm2 hm2lo h2)) (mn hm3 hm3lo h3)) (mn hm4 hm4lo h4)) (mn hm5 hm5lo h5)) (mn hm6 hm6lo h6))
                    (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h1 (by simpa using sc (by decide : (0:ℤ) ≤ 2) (mn hm hmlo h2)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm2 hm2lo h3)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm3 hm3lo h4)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 5) (mn hm4 hm4lo h5)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm5 hm5lo h6)))
                    (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h2 (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm hmlo h3)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm2 hm2lo h4)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 10) (mn hm3 hm3lo h5)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 15) (mn hm4 hm4lo h6)))
                    (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem h3 (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm hmlo h4)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 10) (mn hm2 hm2lo h5)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 20) (mn hm3 hm3lo h6)))
                    (.cons (Ival.add_mem (Ival.add_mem h4 (by simpa using sc (by decide : (0:ℤ) ≤ 5) (mn hm hmlo h5)))
                      (by simpa using sc (by decide : (0:ℤ) ≤ 15) (mn hm2 hm2lo h6)))
                    (.cons (Ival.add_mem h5 (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm hmlo h6)))
                    (.cons h6 .nil))))))
                | cons h7 hp8 => cases hp8 with
                  | nil =>
                    exact .cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h0 (mn hm hmlo h1)) (mn hm2 hm2lo h2)) (mn hm3 hm3lo h3)) (mn hm4 hm4lo h4)) (mn hm5 hm5lo h5)) (mn hm6 hm6lo h6)) (mn hm7 hm7lo h7))
                      (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h1 (by simpa using sc (by decide : (0:ℤ) ≤ 2) (mn hm hmlo h2)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm2 hm2lo h3)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm3 hm3lo h4)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 5) (mn hm4 hm4lo h5)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm5 hm5lo h6)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 7) (mn hm6 hm6lo h7)))
                      (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h2 (by simpa using sc (by decide : (0:ℤ) ≤ 3) (mn hm hmlo h3)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm2 hm2lo h4)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 10) (mn hm3 hm3lo h5)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 15) (mn hm4 hm4lo h6)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 21) (mn hm5 hm5lo h7)))
                      (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem h3 (by simpa using sc (by decide : (0:ℤ) ≤ 4) (mn hm hmlo h4)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 10) (mn hm2 hm2lo h5)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 20) (mn hm3 hm3lo h6)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 35) (mn hm4 hm4lo h7)))
                      (.cons (Ival.add_mem (Ival.add_mem (Ival.add_mem h4 (by simpa using sc (by decide : (0:ℤ) ≤ 5) (mn hm hmlo h5)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 15) (mn hm2 hm2lo h6)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 35) (mn hm3 hm3lo h7)))
                      (.cons (Ival.add_mem (Ival.add_mem h5 (by simpa using sc (by decide : (0:ℤ) ≤ 6) (mn hm hmlo h6)))
                        (by simpa using sc (by decide : (0:ℤ) ≤ 21) (mn hm2 hm2lo h7)))
                      (.cons (Ival.add_mem h6 (by simpa using sc (by decide : (0:ℤ) ≤ 7) (mn hm hmlo h7)))
                      (.cons h7 .nil)))))))
                  | cons h8 hp9 =>
                    exact polyShiftI_mem hm (.cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 (.cons h8 hp9)))))))))

lemma polyEvalR_shiftFast (m : ℝ) (ps : List ℝ) (δ : ℝ) :
    polyEvalR (polyShiftFastR m ps) δ = polyEvalR ps (m + δ) := by
  cases ps with
  | nil => simp [polyShiftFastR, polyEvalR]
  | cons c0 ps => cases ps with
    | nil => simp [polyShiftFastR, polyEvalR]
    | cons c1 ps => cases ps with
      | nil => simp [polyShiftFastR, polyEvalR]; ring
      | cons c2 ps => cases ps with
        | nil => simp [polyShiftFastR, polyEvalR]; ring
        | cons c3 ps => cases ps with
          | nil => simp [polyShiftFastR, polyEvalR]; ring
          | cons c4 ps => cases ps with
            | nil => simp [polyShiftFastR, polyEvalR]; ring
            | cons c5 ps => cases ps with
              | nil => simp [polyShiftFastR, polyEvalR]; ring
              | cons c6 ps => cases ps with
                | nil => simp [polyShiftFastR, polyEvalR]; ring
                | cons c7 ps => cases ps with
                  | nil => simp [polyShiftFastR, polyEvalR]; ring
                  | cons c8 ps =>
                    exact polyEvalR_shift m (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: ps) δ

def polyShiftOptI (m : Ival) (p : List Ival) : List Ival :=
  if 0 ≤ m.lo then polyShiftFastI m p else polyShiftI m p

/-- Sufficient check that `polyEvalR ps x ≥ 0` for all `x ≥ x0`:
all Taylor-shifted coefficients at `x0` have nonnegative lower bound. -/
def polyGeOnRay (p : List Ival) (x0 : Ival) : Bool :=
  (polyShiftOptI x0 p).all (fun c => decide (0 ≤ c.lo))

lemma polyEvalR_nonneg_of_all_lo {b : List Ival} {bs : List ℝ}
    (hb : PolyMem b bs) (hall : b.all (fun c => decide (0 ≤ c.lo)) = true)
    {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ polyEvalR bs δ := by
  induction hb with
  | nil => simp [polyEvalR]
  | @cons c cr rest rrest hc _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hcr : 0 ≤ cr := le_trans (div_nonneg_of_int hall.1) hc.1
    have hrest := ih hall.2
    simp only [polyEvalR]
    nlinarith

lemma polyGeOnRay_sound {p : List Ival} {ps : List ℝ} {x0I : Ival} {x0 : ℝ}
    (hp : PolyMem p ps) (hx0 : x0I.mem x0) (hchk : polyGeOnRay p x0I = true) :
    ∀ x : ℝ, x0 ≤ x → 0 ≤ polyEvalR ps x := by
  intro x hx
  have hδ : 0 ≤ x - x0 := by linarith
  have heq : x = x0 + (x - x0) := by ring
  unfold polyGeOnRay polyShiftOptI at hchk
  split_ifs at hchk with hmlo
  · rw [heq, ← polyEvalR_shiftFast x0 ps (x - x0)]
    exact polyEvalR_nonneg_of_all_lo (polyShiftFastI_mem hx0 hmlo hp) hchk hδ
  · rw [heq, ← polyEvalR_shift x0 ps (x - x0)]
    exact polyEvalR_nonneg_of_all_lo (polyShiftI_mem hx0 hp) hchk hδ

/-- Auxiliary centered Taylor lower bound for degrees `k, k+1, ...`. -/
def polyCenteredLoAux : List Ival → ℤ → Bool → ℤ → ℤ
  | [], _, _, _ => 0
  | c :: rest, h, isOdd, hp =>
    let term :=
      if isOdd then -divCeil (c.absHi * hp) S
      else if c.lo < 0 then divFloor (c.lo * hp) S else 0
    term + polyCenteredLoAux rest h (!isOdd) (divCeil (hp * h) S)

/-- Centered Taylor lower bound of an arbitrary-degree interval polynomial on `[lo / S, hi / S]`. -/
def polyCenteredLo (p : List Ival) (lo hi : ℤ) : ℤ :=
  let m : Ival := ⟨divFloor (lo + hi) 2, divCeil (lo + hi) 2⟩
  let h : ℤ := divCeil (hi - lo) 2
  match polyShiftOptI m p with
  | [] => 0
  | b0 :: rest => b0.lo + polyCenteredLoAux rest h true h

lemma polyCenteredLoAux_le {b : List Ival} {bs : List ℝ} (hb : PolyMem b bs)
    {h : ℤ} {δ : ℝ} (hδ : |δ| ≤ (h : ℝ) / (S : ℝ)) :
    ∀ (k : ℕ) (isOdd : Bool) (hp : ℤ),
      isOdd = decide (k % 2 = 1) →
      |δ ^ k| ≤ (hp : ℝ) / (S : ℝ) →
      ((polyCenteredLoAux b h isOdd hp : ℤ) : ℝ) / (S : ℝ) ≤ δ ^ k * polyEvalR bs δ := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hh_nn : 0 ≤ (h : ℝ) / (S : ℝ) := le_trans (abs_nonneg δ) hδ
  induction hb with
  | nil =>
    intro k isOdd hp _ _
    simp [polyCenteredLoAux, polyEvalR]
  | cons hc hrest ih =>
    rename_i c cr rest rrest
    intro k isOdd hp hk hhp
    have hhp_nn : 0 ≤ (hp : ℝ) / (S : ℝ) := le_trans (abs_nonneg _) hhp
    have hterm : ((if isOdd then -divCeil (c.absHi * hp) S
        else if c.lo < 0 then divFloor (c.lo * hp) S else 0 : ℤ) : ℝ) / (S : ℝ) ≤ cr * δ ^ k := by
      cases isOdd with
      | true =>
        simp only [↓reduceIte, Int.cast_neg, neg_div]
        have hab := Ival.abs_le_absHi hc
        have hcl := div_le_divCeil (c.absHi * hp) S_pos
        have hbd : |cr * δ ^ k| ≤ ((divCeil (c.absHi * hp) S : ℤ) : ℝ) / (S : ℝ) := by
          rw [abs_mul]
          calc |cr| * |δ ^ k|
              ≤ ((c.absHi : ℝ) / (S : ℝ)) * ((hp : ℝ) / (S : ℝ)) :=
                mul_le_mul hab hhp (abs_nonneg _) (le_trans (abs_nonneg _) hab)
            _ = (((c.absHi * hp : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
            _ ≤ ((divCeil (c.absHi * hp) S : ℤ) : ℝ) / (S : ℝ) := by gcongr
        have := (abs_le.mp hbd).1
        linarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heven : Even k := by
          have hk0 : k % 2 = 0 := by
            have : ¬(k % 2 = 1) := by
              intro h1; rw [h1] at hk; simp at hk
            omega
          exact Nat.even_iff.mpr hk0
        have hdk_nn : 0 ≤ δ ^ k := heven.pow_nonneg δ
        have hdk_le : δ ^ k ≤ (hp : ℝ) / (S : ℝ) := by
          rwa [abs_of_nonneg hdk_nn] at hhp
        split_ifs with hneg
        · have hfl := divFloor_le_div (c.lo * hp) S_pos
          have hlo_neg : (c.lo : ℝ) / (S : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hneg) (le_of_lt hS)
          calc ((divFloor (c.lo * hp) S : ℤ) : ℝ) / (S : ℝ)
              ≤ (((c.lo * hp : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
            _ = ((c.lo : ℝ) / (S : ℝ)) * ((hp : ℝ) / (S : ℝ)) := by push_cast; ring
            _ ≤ ((c.lo : ℝ) / (S : ℝ)) * δ ^ k := mul_le_mul_of_nonpos_left hdk_le hlo_neg
            _ ≤ cr * δ ^ k := mul_le_mul_of_nonneg_right hc.1 hdk_nn
        · push Not at hneg
          have hcr_nn : 0 ≤ cr := le_trans (div_nonneg_of_int hneg) hc.1
          simp only [Int.cast_zero, zero_div]
          exact mul_nonneg hcr_nn hdk_nn
    have hnext_odd : (!isOdd) = decide ((k + 1) % 2 = 1) := by
      rw [hk]
      by_cases h1 : k % 2 = 1
      · have h2 : (k + 1) % 2 = 0 := by omega
        simp [h1, h2]
      · have h2 : (k + 1) % 2 = 1 := by omega
        simp [h1, h2]
    have hnext_hp : |δ ^ (k + 1)| ≤ ((divCeil (hp * h) S : ℤ) : ℝ) / (S : ℝ) := by
      have hcl := div_le_divCeil (hp * h) S_pos
      calc |δ ^ (k + 1)| = |δ ^ k| * |δ| := by rw [pow_succ, abs_mul]
        _ ≤ ((hp : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) :=
          mul_le_mul hhp hδ (abs_nonneg δ) hhp_nn
        _ = (((hp * h : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (hp * h) S : ℤ) : ℝ) / (S : ℝ) := by gcongr
    have hrec := ih (k + 1) (!isOdd) (divCeil (hp * h) S) hnext_odd hnext_hp
    have heq : δ ^ k * polyEvalR (cr :: rrest) δ =
        cr * δ ^ k + δ ^ (k + 1) * polyEvalR rrest δ := by
      simp only [polyEvalR, pow_succ]; ring
    rw [heq]
    simp only [polyCenteredLoAux, Int.cast_add, add_div]
    linarith

lemma polyCenteredLo_le {p : List Ival} {ps : List ℝ} (hp : PolyMem p ps)
    {lo hi : ℤ} {x : ℝ} (hx : (lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (hi : ℝ) / (S : ℝ)) :
    ((polyCenteredLo p lo hi : ℤ) : ℝ) / (S : ℝ) ≤ polyEvalR ps x := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  set mr : ℝ := ((lo : ℝ) + (hi : ℝ)) / (2 * (S : ℝ))
  set δ : ℝ := x - mr
  set mI : Ival := ⟨divFloor (lo + hi) 2, divCeil (lo + hi) 2⟩
  have hmI : mI.mem mr := by
    constructor
    · calc ((divFloor (lo + hi) 2 : ℤ) : ℝ) / (S : ℝ)
          ≤ (((lo + hi : ℤ) : ℝ) / (2 : ℤ)) / (S : ℝ) := by
            gcongr; exact divFloor_le_div (lo + hi) (by decide)
        _ = mr := by push_cast; ring
    · calc mr
          = (((lo + hi : ℤ) : ℝ) / (2 : ℤ)) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (lo + hi) 2 : ℤ) : ℝ) / (S : ℝ) := by
            gcongr; exact div_le_divCeil (lo + hi) (by decide)
  set h : ℤ := divCeil (hi - lo) 2
  have hδ : |δ| ≤ (h : ℝ) / (S : ℝ) := by
    have hcl := div_le_divCeil (hi - lo) (by decide : (0 : ℤ) < 2)
    have hhr : ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ)) ≤ (h : ℝ) / (S : ℝ) := by
      calc ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ))
          = (((hi - lo : ℤ) : ℝ) / (2 : ℤ)) / (S : ℝ) := by push_cast; ring
        _ ≤ (h : ℝ) / (S : ℝ) := by gcongr
    rw [abs_le]
    have hlo_eq : (lo : ℝ) / (S : ℝ) = mr - ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ)) := by
      simp only [mr]; ring
    have hhi_eq : (hi : ℝ) / (S : ℝ) = mr + ((hi : ℝ) - (lo : ℝ)) / (2 * (S : ℝ)) := by
      simp only [mr]; ring
    exact ⟨by simp only [δ]; linarith [hx.1], by simp only [δ]; linarith [hx.2]⟩
  have hxmr : x = mr + δ := by simp only [δ]; ring
  simp only [polyCenteredLo, polyShiftOptI]
  split_ifs with hmlo
  · have hshift := polyShiftFastI_mem hmI hmlo hp
    rw [hxmr, ← polyEvalR_shiftFast mr ps δ]
    generalize polyShiftFastI mI p = b at hshift ⊢
    generalize polyShiftFastR mr ps = br at hshift ⊢
    cases hshift with
    | nil => simp [polyEvalR]
    | cons hb0 hrest =>
      have haux := polyCenteredLoAux_le hrest hδ 1 true h rfl (by simpa using hδ)
      simp only [pow_one] at haux
      simp only [polyEvalR, Int.cast_add, add_div]
      linarith [hb0.1]
  · have hshift := polyShiftI_mem hmI hp
    rw [hxmr, ← polyEvalR_shift mr ps δ]
    generalize polyShiftI mI p = b at hshift ⊢
    generalize polyShiftR mr ps = br at hshift ⊢
    cases hshift with
    | nil => simp [polyEvalR]
    | cons hb0 hrest =>
      have haux := polyCenteredLoAux_le hrest hδ 1 true h rfl (by simpa using hδ)
      simp only [pow_one] at haux
      simp only [polyEvalR, Int.cast_add, add_div]
      linarith [hb0.1]

/-- Universal quadratic positivity lemma on `u ≥ u0`:
if `A ≥ 0`, `Q(u0) ≥ 0`, and (`2 A u0 + B ≥ 0` or `4 A C - B^2 ≥ 0`), then `Q(u) ≥ 0`. -/
lemma quad_nonneg_of_ge {A B C u0 u : ℝ} (hu : u0 ≤ u)
    (hA : 0 ≤ A) (hQ0 : 0 ≤ A * u0 ^ 2 + B * u0 + C)
    (hcond : 0 ≤ 2 * A * u0 + B ∨ 0 ≤ 4 * A * C - B ^ 2) :
    0 ≤ A * u ^ 2 + B * u + C := by
  rcases hcond with hsl | hdisc
  · have heq : A * u ^ 2 + B * u + C =
        A * (u - u0) ^ 2 + (2 * A * u0 + B) * (u - u0) + (A * u0 ^ 2 + B * u0 + C) := by ring
    rw [heq]
    nlinarith [sq_nonneg (u - u0)]
  · rcases eq_or_lt_of_le hA with rfl | hApos
    · have hB0 : B = 0 := by nlinarith
      subst hB0
      linarith
    · have h4 : 4 * A * (A * u ^ 2 + B * u + C) =
          (2 * A * u + B) ^ 2 + (4 * A * C - B ^ 2) := by ring
      nlinarith [sq_nonneg (2 * A * u + B)]

/-! ## Section 2: Exact `(3, 2)` Cylindrical Basis, `Cert32`, and Quadratic Reduction -/

/-- Exact normalized axial Laguerre polynomials `L_a^{(-1/2)}(2π s)` for `a ∈ {0, 1, 2, 3}`. -/
noncomputable def lagZ3 : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, s => 1 - 4 * Real.pi * s
  | ⟨2, _⟩, s => 1 - 8 * Real.pi * s + (16 / 3 : ℝ) * Real.pi ^ 2 * s ^ 2
  | ⟨3, _⟩, s => 1 - 12 * Real.pi * s + 16 * Real.pi ^ 2 * s ^ 2 -
      (64 / 15 : ℝ) * Real.pi ^ 3 * s ^ 3

/-- Exact normalized transverse Laguerre polynomials `L_b^{((n-3)/2)}(2π t)` for `b ∈ {0, 1, 2}`. -/
noncomputable def lagRho2 (n : ℕ) : Fin 3 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, t => 1 - 4 * Real.pi / ((n : ℝ) - 1) * t
  | ⟨2, _⟩, t => 1 - 8 * Real.pi / ((n : ℝ) - 1) * t +
      16 * Real.pi ^ 2 / (((n : ℝ) - 1) * ((n : ℝ) + 1)) * t ^ 2

/-- The 12 cylindrical `(3, 2)` basis polynomials `P_{a,b}(s, t)`. -/
noncomputable def basisPoly32 (n : ℕ) (a : Fin 4) (b : Fin 3) (s t : ℝ) : ℝ :=
  lagZ3 a s * lagRho2 n b t

/-- Fourier transform eigenvalue sign `(-1)^{a+b}` of `basisPoly32 n a b * exp(-π(s+t))`. -/
def basisSign32 (a : Fin 4) (b : Fin 3) : ℝ := (-1 : ℝ) ^ (a.val + b.val)

/-- Exact rational `(3, 2)` cylindrical certificate on `L ∈ [La, Lb]`. -/
structure Cert32 where
  n : ℕ
  La : QPair
  Lb : QPair
  mu : QPair
  gamma : QPair
  smaxP : ℤ
  smaxD : ℤ
  k2Split : Bool
  c00 : QPair
  c01 : QPair
  c02 : QPair
  c10 : QPair
  c11 : QPair
  c12 : QPair
  c20 : QPair
  c21 : QPair
  c22 : QPair
  c30 : QPair
  c31 : QPair
  c32 : QPair
  deriving DecidableEq, Repr

/-- Coefficient lookup by `(a, b) : Fin 4 × Fin 3`. -/
def Cert32.coeff (c : Cert32) : Fin 4 → Fin 3 → QPair
  | ⟨0, _⟩, ⟨0, _⟩ => c.c00
  | ⟨0, _⟩, ⟨1, _⟩ => c.c01
  | ⟨0, _⟩, ⟨2, _⟩ => c.c02
  | ⟨1, _⟩, ⟨0, _⟩ => c.c10
  | ⟨1, _⟩, ⟨1, _⟩ => c.c11
  | ⟨1, _⟩, ⟨2, _⟩ => c.c12
  | ⟨2, _⟩, ⟨0, _⟩ => c.c20
  | ⟨2, _⟩, ⟨1, _⟩ => c.c21
  | ⟨2, _⟩, ⟨2, _⟩ => c.c22
  | ⟨3, _⟩, ⟨0, _⟩ => c.c30
  | ⟨3, _⟩, ⟨1, _⟩ => c.c31
  | ⟨3, _⟩, ⟨2, _⟩ => c.c32

/-- Primal auxiliary polynomial `P(s, t) = ∑_{a,b} c_{a,b} L_a(s) M_b(t)`. -/
noncomputable def Cert32.P (c : Cert32) (s t : ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 3, (c.coeff a b).toReal * basisPoly32 c.n a b s t

/-- Dual auxiliary polynomial `P̂(s, t) = ∑_{a,b} (-1)^{a+b} c_{a,b} L_a(s) M_b(t)`. -/
noncomputable def Cert32.Phat (c : Cert32) (s t : ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 3, basisSign32 a b * (c.coeff a b).toReal * basisPoly32 c.n a b s t

/-- Full primal polynomial `Q_p(s, t) = K_H(s, t) + μ K_E(s, t) + P(s, t) - γ`. -/
noncomputable def Cert32.Qp (c : Cert32) (s t : ℝ) : ℝ :=
  KH c.n s t + c.mu.toReal * KE c.n s t + c.P s t - c.gamma.toReal

/-- Full dual polynomial `Q_d(s, t) = -P̂(s, t)`. -/
noncomputable def Cert32.Qd (c : Cert32) (s t : ℝ) : ℝ :=
  -c.Phat s t

-- Explicit real degree-3 coefficient lists for Ap, Bp, Cp, Ad, Bd, Cd
noncomputable def Cert32.ApL (c : Cert32) : List ℝ :=
  let m2 := 16 * Real.pi ^ 2 / (((c.n : ℝ) - 1) * ((c.n : ℝ) + 1))
  [ (c.c02.toReal + c.c12.toReal + c.c22.toReal + c.c32.toReal) * m2 +
      4 * Real.pi ^ 2 / (c.n : ℝ) ^ 2,
    (-4 * c.c12.toReal - 8 * c.c22.toReal - 12 * c.c32.toReal) * Real.pi * m2,
    ((16 / 3 : ℝ) * c.c22.toReal + 16 * c.c32.toReal) * Real.pi ^ 2 * m2,
    (-(64 / 15 : ℝ) * c.c32.toReal) * Real.pi ^ 3 * m2 ]

noncomputable def Cert32.BpL (c : Cert32) : List ℝ :=
  let m1 := -(4 * Real.pi / ((c.n : ℝ) - 1))
  let s0 := c.c01.toReal + 2 * c.c02.toReal
  let s1 := c.c11.toReal + 2 * c.c12.toReal
  let s2 := c.c21.toReal + 2 * c.c22.toReal
  let s3 := c.c31.toReal + 2 * c.c32.toReal
  [ (s0 + s1 + s2 + s3) * m1 - 4 * Real.pi / (c.n : ℝ) ^ 2 - c.mu.toReal / (c.n : ℝ),
    (-4 * s1 - 8 * s2 - 12 * s3) * Real.pi * m1 -
      8 * ((c.n : ℝ) - 1) / (c.n : ℝ) ^ 2 * Real.pi ^ 2,
    ((16 / 3 : ℝ) * s2 + 16 * s3) * Real.pi ^ 2 * m1,
    (-(64 / 15 : ℝ) * s3) * Real.pi ^ 3 * m1 ]

noncomputable def Cert32.CpL (c : Cert32) : List ℝ :=
  let s0 := c.c00.toReal + c.c01.toReal + c.c02.toReal
  let s1 := c.c10.toReal + c.c11.toReal + c.c12.toReal
  let s2 := c.c20.toReal + c.c21.toReal + c.c22.toReal
  let s3 := c.c30.toReal + c.c31.toReal + c.c32.toReal
  [ (s0 + s1 + s2 + s3) - c.gamma.toReal,
    (-4 * s1 - 8 * s2 - 12 * s3) * Real.pi -
      4 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2 * Real.pi +
      c.mu.toReal * (((c.n : ℝ) - 1) / (c.n : ℝ)),
    ((16 / 3 : ℝ) * s2 + 16 * s3) * Real.pi ^ 2 +
      4 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2 * Real.pi ^ 2,
    (-(64 / 15 : ℝ) * s3) * Real.pi ^ 3 ]

noncomputable def Cert32.AdL (c : Cert32) : List ℝ :=
  let m2 := 16 * Real.pi ^ 2 / (((c.n : ℝ) - 1) * ((c.n : ℝ) + 1))
  [ (-c.c02.toReal + c.c12.toReal - c.c22.toReal + c.c32.toReal) * m2,
    (-4 * c.c12.toReal + 8 * c.c22.toReal - 12 * c.c32.toReal) * Real.pi * m2,
    (-(16 / 3 : ℝ) * c.c22.toReal + 16 * c.c32.toReal) * Real.pi ^ 2 * m2,
    (-(64 / 15 : ℝ) * c.c32.toReal) * Real.pi ^ 3 * m2 ]

noncomputable def Cert32.BdL (c : Cert32) : List ℝ :=
  let m1 := -(4 * Real.pi / ((c.n : ℝ) - 1))
  let d0 := c.c01.toReal - 2 * c.c02.toReal
  let d1 := -c.c11.toReal + 2 * c.c12.toReal
  let d2 := c.c21.toReal - 2 * c.c22.toReal
  let d3 := -c.c31.toReal + 2 * c.c32.toReal
  [ (d0 + d1 + d2 + d3) * m1,
    (-4 * d1 - 8 * d2 - 12 * d3) * Real.pi * m1,
    ((16 / 3 : ℝ) * d2 + 16 * d3) * Real.pi ^ 2 * m1,
    (-(64 / 15 : ℝ) * d3) * Real.pi ^ 3 * m1 ]

noncomputable def Cert32.CdL (c : Cert32) : List ℝ :=
  let d0 := -c.c00.toReal + c.c01.toReal - c.c02.toReal
  let d1 := c.c10.toReal - c.c11.toReal + c.c12.toReal
  let d2 := -c.c20.toReal + c.c21.toReal - c.c22.toReal
  let d3 := c.c30.toReal - c.c31.toReal + c.c32.toReal
  [ d0 + d1 + d2 + d3,
    (-4 * d1 - 8 * d2 - 12 * d3) * Real.pi,
    ((16 / 3 : ℝ) * d2 + 16 * d3) * Real.pi ^ 2,
    (-(64 / 15 : ℝ) * d3) * Real.pi ^ 3 ]

lemma Cert32.Qp_eq (c : Cert32) (s t : ℝ) :
    c.Qp s t = polyEvalR c.ApL s * t ^ 2 + polyEvalR c.BpL s * t + polyEvalR c.CpL s := by
  simp only [Cert32.Qp, Cert32.P, Cert32.ApL, Cert32.BpL, Cert32.CpL, polyEvalR,
    KH, KE, Fin.sum_univ_four, Fin.sum_univ_three, Cert32.coeff, basisPoly32, lagZ3, lagRho2]
  ring

lemma Cert32.Qd_eq (c : Cert32) (s t : ℝ) :
    c.Qd s t = polyEvalR c.AdL s * t ^ 2 + polyEvalR c.BdL s * t + polyEvalR c.CdL s := by
  simp only [Cert32.Qd, Cert32.Phat, Cert32.AdL, Cert32.BdL, Cert32.CdL, polyEvalR,
    Fin.sum_univ_four, Fin.sum_univ_three, Cert32.coeff, basisPoly32, basisSign32, lagZ3, lagRho2]
  norm_num; ring

lemma Cert32.P_sub_Phat_zero (c : Cert32) :
    c.P 0 0 - c.Phat 0 0 =
      2 * (c.c01.toReal + c.c10.toReal + c.c12.toReal + c.c21.toReal + c.c30.toReal + c.c32.toReal) := by
  simp only [Cert32.P, Cert32.Phat, Fin.sum_univ_four, Fin.sum_univ_three,
    Cert32.coeff, basisPoly32, basisSign32, lagZ3, lagRho2]
  norm_num; ring

/-! ## Section 3: Interval Coefficient Builder & Pure-`ℤ` Verifier `checkCert32` -/

structure Cert32PolysI where
  Ap : List Ival
  Bp : List Ival
  Cp : List Ival
  Ad : List Ival
  Bd : List Ival
  Cd : List Ival

def cert32PolysI (c : Cert32) : Cert32PolysI :=
  let pi := piIval
  let pi2 := pi.mul pi
  let pi3 := pi2.mul pi
  let mu := Ival.ofQP c.mu
  let gam := Ival.ofQP c.gamma
  let c00 := Ival.ofQP c.c00; let c01 := Ival.ofQP c.c01; let c02 := Ival.ofQP c.c02
  let c10 := Ival.ofQP c.c10; let c11 := Ival.ofQP c.c11; let c12 := Ival.ofQP c.c12
  let c20 := Ival.ofQP c.c20; let c21 := Ival.ofQP c.c21; let c22 := Ival.ofQP c.c22
  let c30 := Ival.ofQP c.c30; let c31 := Ival.ofQP c.c31; let c32 := Ival.ofQP c.c32
  let nI : ℤ := (c.n : ℤ)
  let nm1 : ℤ := nI - 1
  let np1 : ℤ := nI + 1
  let m1 := (Ival.ofRat (-4) nm1).mul pi
  let m2 := (Ival.ofRat 16 (nm1 * np1)).mul pi2
  let i2 := Ival.ofInt 2
  let im4 := Ival.ofInt (-4)
  let im8 := Ival.ofInt (-8)
  let i8 := Ival.ofInt 8
  let im12 := Ival.ofInt (-12)
  let i16 := Ival.ofInt 16
  let r16_3 := Ival.ofRat 16 3
  let rm16_3 := Ival.ofRat (-16) 3
  let rm64_15 := Ival.ofRat (-64) 15
  -- Ap
  let Ap := [
    ((((c02.add c12).add c22).add c32).mul m2).add ((Ival.ofRat 4 (nI * nI)).mul pi2),
    ((((im4.mul c12).add (im8.mul c22)).add (im12.mul c32)).mul pi).mul m2,
    (((r16_3.mul c22).add (i16.mul c32)).mul pi2).mul m2,
    ((rm64_15.mul c32).mul pi3).mul m2
  ]
  -- Bp
  let sb0 := c01.add (i2.mul c02)
  let sb1 := c11.add (i2.mul c12)
  let sb2 := c21.add (i2.mul c22)
  let sb3 := c31.add (i2.mul c32)
  let Bp := [
    (((((sb0.add sb1).add sb2).add sb3).mul m1).sub ((Ival.ofRat 4 (nI * nI)).mul pi)).sub
      (mu.mul (Ival.ofRat 1 nI)),
    (((((im4.mul sb1).add (im8.mul sb2)).add (im12.mul sb3)).mul pi).mul m1).sub
      ((Ival.ofRat (8 * nm1) (nI * nI)).mul pi2),
    (((r16_3.mul sb2).add (i16.mul sb3)).mul pi2).mul m1,
    ((rm64_15.mul sb3).mul pi3).mul m1
  ]
  -- Cp
  let sc0 := (c00.add c01).add c02
  let sc1 := (c10.add c11).add c12
  let sc2 := (c20.add c21).add c22
  let sc3 := (c30.add c31).add c32
  let Cp := [
    (((sc0.add sc1).add sc2).add sc3).sub gam,
    (((((im4.mul sc1).add (im8.mul sc2)).add (im12.mul sc3)).mul pi).sub
      ((Ival.ofRat (4 * nm1 * nm1) (nI * nI)).mul pi)).add (mu.mul (Ival.ofRat nm1 nI)),
    (((r16_3.mul sc2).add (i16.mul sc3)).mul pi2).add
      ((Ival.ofRat (4 * nm1 * nm1) (nI * nI)).mul pi2),
    (rm64_15.mul sc3).mul pi3
  ]
  -- Ad
  let Ad := [
    ((((c02.neg.add c12).sub c22).add c32).mul m2),
    ((((im4.mul c12).add (i8.mul c22)).add (im12.mul c32)).mul pi).mul m2,
    (((rm16_3.mul c22).add (i16.mul c32)).mul pi2).mul m2,
    ((rm64_15.mul c32).mul pi3).mul m2
  ]
  -- Bd
  let db0 := c01.sub (i2.mul c02)
  let db1 := c11.neg.add (i2.mul c12)
  let db2 := c21.sub (i2.mul c22)
  let db3 := c31.neg.add (i2.mul c32)
  let Bd := [
    ((((db0.add db1).add db2).add db3).mul m1),
    ((((im4.mul db1).add (im8.mul db2)).add (im12.mul db3)).mul pi).mul m1,
    (((r16_3.mul db2).add (i16.mul db3)).mul pi2).mul m1,
    ((rm64_15.mul db3).mul pi3).mul m1
  ]
  -- Cd
  let dc0 := (c00.neg.add c01).sub c02
  let dc1 := (c10.sub c11).add c12
  let dc2 := (c20.neg.add c21).sub c22
  let dc3 := (c30.sub c31).add c32
  let Cd := [
    (((dc0.add dc1).add dc2).add dc3),
    (((im4.mul dc1).add (im8.mul dc2)).add (im12.mul dc3)).mul pi,
    ((r16_3.mul dc2).add (i16.mul dc3)).mul pi2,
    (rm64_15.mul dc3).mul pi3
  ]
  { Ap, Bp, Cp, Ad, Bd, Cd }

def Cert32.densPos (c : Cert32) : Bool :=
  decide (0 < c.La.den) && decide (0 < c.Lb.den) && decide (0 < c.mu.den) &&
  decide (0 < c.gamma.den) &&
  decide (0 < c.c00.den) && decide (0 < c.c01.den) && decide (0 < c.c02.den) &&
  decide (0 < c.c10.den) && decide (0 < c.c11.den) && decide (0 < c.c12.den) &&
  decide (0 < c.c20.den) && decide (0 < c.c21.den) && decide (0 < c.c22.den) &&
  decide (0 < c.c30.den) && decide (0 < c.c31.den) && decide (0 < c.c32.den)

set_option maxHeartbeats 800000 in
lemma cert32PolysI_mem (c : Cert32) (hn : 2 ≤ c.n) (hd : c.densPos = true) :
    let K := cert32PolysI c
    PolyMem K.Ap c.ApL ∧ PolyMem K.Bp c.BpL ∧ PolyMem K.Cp c.CpL ∧
    PolyMem K.Ad c.AdL ∧ PolyMem K.Bd c.BdL ∧ PolyMem K.Cd c.CdL := by
  simp only [Cert32.densPos, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hdmu⟩, hdgam⟩, hdc00⟩, hdc01⟩, hdc02⟩,
    hdc10⟩, hdc11⟩, hdc12⟩, hdc20⟩, hdc21⟩, hdc22⟩, hdc30⟩, hdc31⟩, hdc32⟩ := hd
  have hn_pos : (0 : ℤ) < (c.n : ℤ) := by omega
  have hnm1_pos : (0 : ℤ) < (c.n : ℤ) - 1 := by omega
  have hnp1_pos : (0 : ℤ) < (c.n : ℤ) + 1 := by omega
  have hnn_pos : (0 : ℤ) < (c.n : ℤ) * (c.n : ℤ) := by positivity
  have hnm1p1_pos : (0 : ℤ) < ((c.n : ℤ) - 1) * ((c.n : ℤ) + 1) := mul_pos hnm1_pos hnp1_pos
  have hpi : piIval.mem Real.pi := piIval_mem
  have hpi2 : (piIval.mul piIval).mem (Real.pi ^ 2) := by simpa [sq] using Ival.mul_mem hpi hpi
  have hpi3 : ((piIval.mul piIval).mul piIval).mem (Real.pi ^ 3) := by
    convert Ival.mul_mem hpi2 hpi using 1; ring
  have hmu := Ival.ofQP_mem hdmu; have hgam := Ival.ofQP_mem hdgam
  have hc00 := Ival.ofQP_mem hdc00; have hc01 := Ival.ofQP_mem hdc01; have hc02 := Ival.ofQP_mem hdc02
  have hc10 := Ival.ofQP_mem hdc10; have hc11 := Ival.ofQP_mem hdc11; have hc12 := Ival.ofQP_mem hdc12
  have hc20 := Ival.ofQP_mem hdc20; have hc21 := Ival.ofQP_mem hdc21; have hc22 := Ival.ofQP_mem hdc22
  have hc30 := Ival.ofQP_mem hdc30; have hc31 := Ival.ofQP_mem hdc31; have hc32 := Ival.ofQP_mem hdc32
  have hi2 : (Ival.ofInt 2).mem (2 : ℝ) := by simpa using Ival.ofInt_mem 2
  have him4 : (Ival.ofInt (-4)).mem (-4 : ℝ) := by simpa using Ival.ofInt_mem (-4)
  have him8 : (Ival.ofInt (-8)).mem (-8 : ℝ) := by simpa using Ival.ofInt_mem (-8)
  have hi8 : (Ival.ofInt 8).mem (8 : ℝ) := by simpa using Ival.ofInt_mem 8
  have him12 : (Ival.ofInt (-12)).mem (-12 : ℝ) := by simpa using Ival.ofInt_mem (-12)
  have hi16 : (Ival.ofInt 16).mem (16 : ℝ) := by simpa using Ival.ofInt_mem 16
  have hr16_3 : (Ival.ofRat 16 3).mem ((16 : ℝ) / 3) := by
    simpa using Ival.ofRat_mem 16 (by decide : (0 : ℤ) < 3)
  have hrm16_3 : (Ival.ofRat (-16) 3).mem (-(16 : ℝ) / 3) := by
    simpa using Ival.ofRat_mem (-16) (by decide : (0 : ℤ) < 3)
  have hrm64_15 : (Ival.ofRat (-64) 15).mem (-(64 : ℝ) / 15) := by
    simpa using Ival.ofRat_mem (-64) (by decide : (0 : ℤ) < 15)
  have hm1 : ((Ival.ofRat (-4) ((c.n : ℤ) - 1)).mul piIval).mem (-(4 * Real.pi / ((c.n : ℝ) - 1))) := by
    convert Ival.mul_mem (Ival.ofRat_mem (-4) hnm1_pos) hpi using 1; push_cast; ring
  have hm2 : ((Ival.ofRat 16 (((c.n : ℤ) - 1) * ((c.n : ℤ) + 1))).mul (piIval.mul piIval)).mem
      (16 * Real.pi ^ 2 / (((c.n : ℝ) - 1) * ((c.n : ℝ) + 1))) := by
    convert Ival.mul_mem (Ival.ofRat_mem 16 hnm1p1_pos) hpi2 using 1; push_cast; ring
  dsimp only [cert32PolysI, Cert32.ApL, Cert32.BpL, Cert32.CpL, Cert32.AdL, Cert32.BdL, Cert32.CdL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
    · convert Ival.add_mem (Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem hc02 hc12) hc22) hc32) hm2)
        (Ival.mul_mem (Ival.ofRat_mem 4 hnn_pos) hpi2) using 1; push_cast; ring
    · convert Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.mul_mem him4 hc12)
        (Ival.mul_mem him8 hc22)) (Ival.mul_mem him12 hc32)) hpi) hm2 using 1; ring
    · exact Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.mul_mem hr16_3 hc22)
        (Ival.mul_mem hi16 hc32)) hpi2) hm2
    · convert Ival.mul_mem (Ival.mul_mem (Ival.mul_mem hrm64_15 hc32) hpi3) hm2 using 1; ring
  · have hsb0 := Ival.add_mem hc01 (Ival.mul_mem hi2 hc02)
    have hsb1 := Ival.add_mem hc11 (Ival.mul_mem hi2 hc12)
    have hsb2 := Ival.add_mem hc21 (Ival.mul_mem hi2 hc22)
    have hsb3 := Ival.add_mem hc31 (Ival.mul_mem hi2 hc32)
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
    · convert Ival.sub_mem (Ival.sub_mem (Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem hsb0 hsb1) hsb2) hsb3) hm1)
        (Ival.mul_mem (Ival.ofRat_mem 4 hnn_pos) hpi)) (Ival.mul_mem hmu (Ival.ofRat_mem 1 hn_pos)) using 1
      push_cast; ring
    · convert Ival.sub_mem (Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.mul_mem him4 hsb1)
        (Ival.mul_mem him8 hsb2)) (Ival.mul_mem him12 hsb3)) hpi) hm1)
        (Ival.mul_mem (Ival.ofRat_mem (8 * ((c.n : ℤ) - 1)) hnn_pos) hpi2) using 1
      push_cast; ring
    · exact Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.mul_mem hr16_3 hsb2)
        (Ival.mul_mem hi16 hsb3)) hpi2) hm1
    · convert Ival.mul_mem (Ival.mul_mem (Ival.mul_mem hrm64_15 hsb3) hpi3) hm1 using 1; ring
  · have hsc0 := Ival.add_mem (Ival.add_mem hc00 hc01) hc02
    have hsc1 := Ival.add_mem (Ival.add_mem hc10 hc11) hc12
    have hsc2 := Ival.add_mem (Ival.add_mem hc20 hc21) hc22
    have hsc3 := Ival.add_mem (Ival.add_mem hc30 hc31) hc32
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
    · exact Ival.sub_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem hsc0 hsc1) hsc2) hsc3) hgam
    · convert Ival.add_mem (Ival.sub_mem (Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.mul_mem him4 hsc1)
        (Ival.mul_mem him8 hsc2)) (Ival.mul_mem him12 hsc3)) hpi)
        (Ival.mul_mem (Ival.ofRat_mem (4 * ((c.n : ℤ) - 1) * ((c.n : ℤ) - 1)) hnn_pos) hpi))
        (Ival.mul_mem hmu (Ival.ofRat_mem ((c.n : ℤ) - 1) hn_pos)) using 1
      push_cast; ring
    · convert Ival.add_mem (Ival.mul_mem (Ival.add_mem (Ival.mul_mem hr16_3 hsc2)
        (Ival.mul_mem hi16 hsc3)) hpi2)
        (Ival.mul_mem (Ival.ofRat_mem (4 * ((c.n : ℤ) - 1) * ((c.n : ℤ) - 1)) hnn_pos) hpi2) using 1
      push_cast; ring
    · convert Ival.mul_mem (Ival.mul_mem hrm64_15 hsc3) hpi3 using 1; ring
  · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
    · exact Ival.mul_mem (Ival.add_mem (Ival.sub_mem (Ival.add_mem (Ival.neg_mem hc02) hc12) hc22) hc32) hm2
    · convert Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.mul_mem him4 hc12)
        (Ival.mul_mem hi8 hc22)) (Ival.mul_mem him12 hc32)) hpi) hm2 using 1; ring
    · convert Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.mul_mem hrm16_3 hc22)
        (Ival.mul_mem hi16 hc32)) hpi2) hm2 using 1; ring
    · convert Ival.mul_mem (Ival.mul_mem (Ival.mul_mem hrm64_15 hc32) hpi3) hm2 using 1; ring
  · have hdb0 := Ival.sub_mem hc01 (Ival.mul_mem hi2 hc02)
    have hdb1 := Ival.add_mem (Ival.neg_mem hc11) (Ival.mul_mem hi2 hc12)
    have hdb2 := Ival.sub_mem hc21 (Ival.mul_mem hi2 hc22)
    have hdb3 := Ival.add_mem (Ival.neg_mem hc31) (Ival.mul_mem hi2 hc32)
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
    · exact Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem hdb0 hdb1) hdb2) hdb3) hm1
    · convert Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.mul_mem him4 hdb1)
        (Ival.mul_mem him8 hdb2)) (Ival.mul_mem him12 hdb3)) hpi) hm1 using 1; ring
    · exact Ival.mul_mem (Ival.mul_mem (Ival.add_mem (Ival.mul_mem hr16_3 hdb2)
        (Ival.mul_mem hi16 hdb3)) hpi2) hm1
    · convert Ival.mul_mem (Ival.mul_mem (Ival.mul_mem hrm64_15 hdb3) hpi3) hm1 using 1; ring
  · have hdc0' := Ival.sub_mem (Ival.add_mem (Ival.neg_mem hc00) hc01) hc02
    have hdc1' := Ival.add_mem (Ival.sub_mem hc10 hc11) hc12
    have hdc2' := Ival.sub_mem (Ival.add_mem (Ival.neg_mem hc20) hc21) hc22
    have hdc3' := Ival.add_mem (Ival.sub_mem hc30 hc31) hc32
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ .nil)))
    · exact Ival.add_mem (Ival.add_mem (Ival.add_mem hdc0' hdc1') hdc2') hdc3'
    · convert Ival.mul_mem (Ival.add_mem (Ival.add_mem (Ival.mul_mem him4 hdc1')
        (Ival.mul_mem him8 hdc2')) (Ival.mul_mem him12 hdc3')) hpi using 1; ring
    · exact Ival.mul_mem (Ival.add_mem (Ival.mul_mem hr16_3 hdc2')
        (Ival.mul_mem hi16 hdc3')) hpi2
    · convert Ival.mul_mem (Ival.mul_mem hrm64_15 hdc3') hpi3 using 1; ring

def Cert32.precond (c : Cert32) : Bool :=
  c.densPos && decide (2 ≤ c.n) && decide (c.La.den ≤ c.La.num) &&
  QPair.le c.La c.Lb && decide (0 ≤ c.gamma.num) &&
  decide (0 ≤ c.smaxP) && decide (0 ≤ c.smaxD)

/-- Pure-`ℤ` computable kernel-checkable verifier for a `(3, 2)` certificate. -/
def checkCert32 (c : Cert32) : Bool :=
  if !c.precond then false
  else
    let K := cert32PolysI c
    let La2I := Ival.ofRat (c.La.num * c.La.num) (c.La.den * c.La.den)
    let Lb2I := Ival.ofRat (c.Lb.num * c.Lb.num) (c.Lb.den * c.Lb.den)
    let zeroI := Ival.ofInt 0
    let oneI := Ival.ofInt 1
    let twoI := Ival.ofInt 2
    let fourI := Ival.ofInt 4
    let discP := polySubI (polyScaleI fourI (polyMulI K.Ap K.Cp)) (polyMulI K.Bp K.Bp)
    let discD := polySubI (polyScaleI fourI (polyMulI K.Ad K.Cd)) (polyMulI K.Bd K.Bd)
    -- 1. Primal on [0, La^2]
    let u0P := [La2I, Ival.ofInt (-1)]
    let u0Psq := polyMulI u0P u0P
    let QpBd := polyAddI (polyAddI (polyMulI K.Ap u0Psq) (polyMulI K.Bp u0P)) K.Cp
    let slpBd := polyAddI (polyScaleI twoI (polyMulI K.Ap u0P)) K.Bp
    let ok_p1 := bisectCheck 14 (fun lo hi =>
      decide (0 ≤ polyCenteredLo K.Ap lo hi) &&
      decide (0 ≤ polyCenteredLo QpBd lo hi) &&
      (decide (0 ≤ polyCenteredLo slpBd lo hi) || decide (0 ≤ polyCenteredLo discP lo hi)))
      0 La2I.hi
    -- 2. Primal on [La^2, smaxP] and [smaxP, ∞)
    let smPI := Ival.ofInt c.smaxP
    let ok_pinf := polyGeOnRay K.Ap smPI && polyGeOnRay K.Cp smPI &&
      (polyGeOnRay K.Bp smPI || polyGeOnRay discP smPI)
    let predPUnb : ℤ → ℤ → Bool := fun lo hi =>
      decide (0 ≤ polyCenteredLo K.Ap lo hi) &&
      decide (0 ≤ polyCenteredLo K.Cp lo hi) &&
      (decide (0 ≤ polyCenteredLo K.Bp lo hi) || decide (0 ≤ polyCenteredLo discP lo hi))
    let ok_p2 := if c.smaxP * S > La2I.lo then bisectCheck 16 predPUnb La2I.lo (c.smaxP * S) else true
    -- 3. Dual m = 0
    let Ad0 := K.Ad.headD zeroI
    let Bd0 := (K.Ad.tail.headD zeroI) -- unused; use K.Bd.headD
    let _ := Bd0
    let Bd0' := K.Bd.headD zeroI
    let Cd0 := K.Cd.headD zeroI
    let discD0 := discD.headD zeroI
    let La4I := La2I.mul La2I
    let Qd0 := ((Ad0.mul La4I).add (Bd0'.mul La2I)).add Cd0
    let sl0 := (twoI.mul (Ad0.mul La2I)).add Bd0'
    let ok_dm0 := decide (0 ≤ Ad0.lo) && decide (0 ≤ Qd0.lo) &&
      (decide (0 ≤ sl0.lo) || decide (0 ≤ discD0.lo))
    -- 4. Dual m = 1
    let oneMs2 := [oneI, zeroI, Ival.ofInt (-1)]
    let oneMs2Sq := polyMulI oneMs2 oneMs2
    let sPoly := [zeroI, oneI]
    let s2Poly := [zeroI, zeroI, oneI]
    let QdK1 := polyAddI (polyAddI (polyMulI K.Ad oneMs2Sq) (polyMulI K.Bd (polyMulI sPoly oneMs2)))
      (polyMulI K.Cd s2Poly)
    let slK1 := polyAddI (polyScaleI twoI (polyMulI K.Ad oneMs2)) (polyMulI K.Bd sPoly)
    let s1Lo := (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo
    let s1Hi := (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi
    let ok_dm1 := bisectCheck 14 (fun lo hi =>
      decide (0 ≤ polyCenteredLo K.Ad lo hi) &&
      decide (0 ≤ polyCenteredLo QdK1 lo hi) &&
      (decide (0 ≤ polyCenteredLo slK1 lo hi) || decide (0 ≤ polyCenteredLo discD lo hi)))
      s1Lo s1Hi
    -- 5. Dual m >= 2
    let smDI := Ival.ofInt c.smaxD
    let ok_dinf := polyGeOnRay K.Ad smDI && polyGeOnRay K.Cd smDI &&
      (polyGeOnRay K.Bd smDI || polyGeOnRay discD smDI)
    let predDUnb : ℤ → ℤ → Bool := fun lo hi =>
      decide (0 ≤ polyCenteredLo K.Ad lo hi) &&
      decide (0 ≤ polyCenteredLo K.Cd lo hi) &&
      (decide (0 ≤ polyCenteredLo K.Bd lo hi) || decide (0 ≤ polyCenteredLo discD lo hi))
    let s2Lo := (Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo
    let ok_dm2 :=
      if !c.k2Split then
        if c.smaxD * S > s2Lo then bisectCheck 16 predDUnb s2Lo (c.smaxD * S) else true
      else
        let s3Lo := (Ival.ofRat (9 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo
        let ok_dm3 := if c.smaxD * S > s3Lo then bisectCheck 16 predDUnb s3Lo (c.smaxD * S) else true
        let s2Hi := (Ival.ofRat (4 * c.La.den * c.La.den) (c.La.num * c.La.num)).hi
        let fourMs2 := [fourI, zeroI, Ival.ofInt (-1)]
        let fourMs2Sq := polyMulI fourMs2 fourMs2
        let QdK2 := polyAddI (polyAddI (polyMulI K.Ad fourMs2Sq) (polyMulI K.Bd (polyMulI sPoly fourMs2)))
          (polyMulI K.Cd s2Poly)
        let slK2 := polyAddI (polyScaleI twoI (polyMulI K.Ad fourMs2)) (polyMulI K.Bd sPoly)
        let predDK2Pos : ℤ → ℤ → Bool := fun lo hi =>
          decide (0 ≤ polyCenteredLo K.Ad lo hi) &&
          decide (0 ≤ polyCenteredLo QdK2 lo hi) &&
          (decide (0 ≤ polyCenteredLo slK2 lo hi) || decide (0 ≤ polyCenteredLo discD lo hi))
        let ok_k2a := if s2Lo < 2 * S then bisectCheck 14 predDK2Pos s2Lo (min s2Hi (2 * S)) else true
        let ok_k2b := if s2Hi > 2 * S then bisectCheck 14 predDUnb (max s2Lo (2 * S)) s2Hi else true
        ok_dm3 && ok_k2a && ok_k2b
    -- 6. Strict objective on [La^2, Lb^2]
    let p0Diff := twoI.mul ((((((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c12)).add
      (Ival.ofQP c.c21)).add (Ival.ofQP c.c30)).add (Ival.ofQP c.c32))
    let th0n := (Ival.ofRat 10864348 10000000).pow c.n
    let gamTerm := (Ival.ofQP c.gamma).mul (th0n.sub oneI)
    let constTerm := gamTerm.add p0Diff
    let ok_obj := bisectCheck 14 (fun lo hi =>
      let cpLo := polyCenteredLo K.Cp lo hi
      if 0 ≤ cpLo then
        let piHi := piIval.mul ⟨hi, hi⟩
        if decide (0 ≤ piHi.lo) && decide (piHi.hi ≤ 16 * S) then
          let eIv := expNegIval piHi.lo piHi.hi
          decide (0 ≤ eIv.lo) && decide (0 < constTerm.lo + divFloor (2 * cpLo * eIv.lo) S)
        else false
      else
        let piLo := piIval.mul ⟨lo, lo⟩
        if decide (0 ≤ piLo.lo) && decide (piLo.hi ≤ 16 * S) then
          let eIv := expNegIval piLo.lo piLo.hi
          decide (0 < constTerm.lo + divFloor (2 * cpLo * eIv.hi) S)
        else false) La2I.lo Lb2I.hi
    ok_p1 && ok_pinf && ok_p2 && ok_dm0 && ok_dm1 && ok_dinf && ok_dm2 && ok_obj

/-! ## Section 4: Soundness of `checkCert32` and `cert32_sound` -/

lemma headD_mem_eval0 {p : List Ival} {ps : List ℝ} (hp : PolyMem p ps) :
    (p.headD (Ival.ofInt 0)).mem (polyEvalR ps 0) := by
  cases hp with
  | nil => simpa [polyEvalR] using Ival.ofInt_mem 0
  | cons ha _ => simpa [polyEvalR] using ha

/-- Soundness of the unconstrained quadratic check (`u0 = 0`) on `[lo / S, hi / S]` or `[smax, ∞)`. -/
lemma quad_unb_of_bisect {Ap Bp Cp disc : List Ival} {ApR BpR CpR : List ℝ}
    (hAp : PolyMem Ap ApR) (hBp : PolyMem Bp BpR) (hCp : PolyMem Cp CpR)
    (hdisc : PolyMem disc (polySubR (polyScaleR 4 (polyMulR ApR CpR)) (polyMulR BpR BpR)))
    {fuel : ℕ} {lo hi : ℤ}
    (hchk : bisectCheck fuel (fun lo hi =>
      decide (0 ≤ polyCenteredLo Ap lo hi) &&
      decide (0 ≤ polyCenteredLo Cp lo hi) &&
      (decide (0 ≤ polyCenteredLo Bp lo hi) || decide (0 ≤ polyCenteredLo disc lo hi))) lo hi = true)
    {s t : ℝ} (hs1 : (lo : ℝ) / (S : ℝ) ≤ s) (hs2 : s ≤ (hi : ℝ) / (S : ℝ)) (ht : 0 ≤ t) :
    0 ≤ polyEvalR ApR s * t ^ 2 + polyEvalR BpR s * t + polyEvalR CpR s := by
  have hbis := bisectCheck_sound (P := fun x =>
      0 ≤ polyEvalR ApR x ∧ 0 ≤ polyEvalR CpR x ∧
      (0 ≤ polyEvalR BpR x ∨ 0 ≤ 4 * polyEvalR ApR x * polyEvalR CpR x - (polyEvalR BpR x) ^ 2)) (by
    intro lo' hi' hpr x hx1 hx2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpr
    obtain ⟨⟨hA, hC⟩, hB | hD⟩ := hpr
    · exact ⟨le_trans (div_nonneg_of_int hA) (polyCenteredLo_le hAp ⟨hx1, hx2⟩),
        le_trans (div_nonneg_of_int hC) (polyCenteredLo_le hCp ⟨hx1, hx2⟩),
        Or.inl (le_trans (div_nonneg_of_int hB) (polyCenteredLo_le hBp ⟨hx1, hx2⟩))⟩
    · refine ⟨le_trans (div_nonneg_of_int hA) (polyCenteredLo_le hAp ⟨hx1, hx2⟩),
        le_trans (div_nonneg_of_int hC) (polyCenteredLo_le hCp ⟨hx1, hx2⟩), Or.inr ?_⟩
      have hle := polyCenteredLo_le hdisc ⟨hx1, hx2⟩
      simp only [polyEvalR_sub, polyEvalR_scale, polyEvalR_mul] at hle
      have heq : 4 * (polyEvalR ApR x * polyEvalR CpR x) - polyEvalR BpR x * polyEvalR BpR x =
          4 * polyEvalR ApR x * polyEvalR CpR x - (polyEvalR BpR x) ^ 2 := by ring
      rw [heq] at hle
      exact le_trans (div_nonneg_of_int hD) hle) fuel lo hi hchk s hs1 hs2
  obtain ⟨hA, hC, hcond⟩ := hbis
  apply quad_nonneg_of_ge ht hA (by simpa using hC)
  simpa using hcond

/-- Soundness of the unconstrained quadratic check (`u0 = 0`) on `[smax, ∞)`. -/
lemma quad_unb_of_ray {Ap Bp Cp disc : List Ival} {ApR BpR CpR : List ℝ}
    (hAp : PolyMem Ap ApR) (hBp : PolyMem Bp BpR) (hCp : PolyMem Cp CpR)
    (hdisc : PolyMem disc (polySubR (polyScaleR 4 (polyMulR ApR CpR)) (polyMulR BpR BpR)))
    {sm : ℤ}
    (hchk : (polyGeOnRay Ap (Ival.ofInt sm) && polyGeOnRay Cp (Ival.ofInt sm) &&
      (polyGeOnRay Bp (Ival.ofInt sm) || polyGeOnRay disc (Ival.ofInt sm))) = true)
    {s t : ℝ} (hs : (sm : ℝ) ≤ s) (ht : 0 ≤ t) :
    0 ≤ polyEvalR ApR s * t ^ 2 + polyEvalR BpR s * t + polyEvalR CpR s := by
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨⟨hA, hC⟩, hcond⟩ := hchk
  have hsm := Ival.ofInt_mem sm
  have hAs := polyGeOnRay_sound hAp hsm hA s hs
  have hCs := polyGeOnRay_sound hCp hsm hC s hs
  apply quad_nonneg_of_ge ht hAs (by simpa using hCs)
  rcases hcond with hB | hD
  · left; simpa using polyGeOnRay_sound hBp hsm hB s hs
  · right
    have hDs := polyGeOnRay_sound hdisc hsm hD s hs
    simp only [polyEvalR_sub, polyEvalR_scale, polyEvalR_mul] at hDs
    linarith [show polyEvalR BpR s * polyEvalR BpR s = (polyEvalR BpR s) ^ 2 by ring]

/-- Soundness of the rational-lower-bound quadratic check for `u0 = (k^2 - s^2) / s` (`s > 0`). -/
lemma quad_rat_of_bisect {Ad Bd Cd disc : List Ival} {AdR BdR CdR : List ℝ}
    (hAd : PolyMem Ad AdR) (hBd : PolyMem Bd BdR) (hCd : PolyMem Cd CdR)
    (hdisc : PolyMem disc (polySubR (polyScaleR 4 (polyMulR AdR CdR)) (polyMulR BdR BdR)))
    {k : ℤ} {fuel : ℕ} {lo hi : ℤ}
    (hchk : bisectCheck fuel (fun lo hi =>
      let kMs2 := [Ival.ofInt k, Ival.ofInt 0, Ival.ofInt (-1)]
      let kMs2Sq := polyMulI kMs2 kMs2
      let sPoly := [Ival.ofInt 0, Ival.ofInt 1]
      let s2Poly := [Ival.ofInt 0, Ival.ofInt 0, Ival.ofInt 1]
      let QdK := polyAddI (polyAddI (polyMulI Ad kMs2Sq) (polyMulI Bd (polyMulI sPoly kMs2)))
        (polyMulI Cd s2Poly)
      let slK := polyAddI (polyScaleI (Ival.ofInt 2) (polyMulI Ad kMs2)) (polyMulI Bd sPoly)
      decide (0 ≤ polyCenteredLo Ad lo hi) &&
      decide (0 ≤ polyCenteredLo QdK lo hi) &&
      (decide (0 ≤ polyCenteredLo slK lo hi) || decide (0 ≤ polyCenteredLo disc lo hi))) lo hi = true)
    {s t : ℝ} (hs_pos : 0 < s) (hs1 : (lo : ℝ) / (S : ℝ) ≤ s) (hs2 : s ≤ (hi : ℝ) / (S : ℝ))
    (ht : ((k : ℝ) - s ^ 2) / s ≤ t) :
    0 ≤ polyEvalR AdR s * t ^ 2 + polyEvalR BdR s * t + polyEvalR CdR s := by
  have hzero : (Ival.ofInt 0).mem (0 : ℝ) := by simpa using Ival.ofInt_mem 0
  have hone : (Ival.ofInt 1).mem (1 : ℝ) := by simpa using Ival.ofInt_mem 1
  have htwo : (Ival.ofInt 2).mem (2 : ℝ) := by simpa using Ival.ofInt_mem 2
  have hm1 : (Ival.ofInt (-1)).mem (-1 : ℝ) := by simpa using Ival.ofInt_mem (-1)
  have hkI : (Ival.ofInt k).mem (k : ℝ) := Ival.ofInt_mem k
  have hkMs2 : PolyMem [Ival.ofInt k, Ival.ofInt 0, Ival.ofInt (-1)] [(k : ℝ), 0, -1] :=
    List.Forall₂.cons hkI (List.Forall₂.cons hzero (List.Forall₂.cons hm1 .nil))
  have hsP : PolyMem [Ival.ofInt 0, Ival.ofInt 1] [0, 1] :=
    List.Forall₂.cons hzero (List.Forall₂.cons hone .nil)
  have hs2P : PolyMem [Ival.ofInt 0, Ival.ofInt 0, Ival.ofInt 1] [0, 0, 1] :=
    List.Forall₂.cons hzero (List.Forall₂.cons hzero (List.Forall₂.cons hone .nil))
  have hQdK := polyAddI_mem (polyAddI_mem (polyMulI_mem hAd (polyMulI_mem hkMs2 hkMs2))
    (polyMulI_mem hBd (polyMulI_mem hsP hkMs2))) (polyMulI_mem hCd hs2P)
  have hslK := polyAddI_mem (polyScaleI_mem htwo (polyMulI_mem hAd hkMs2)) (polyMulI_mem hBd hsP)
  have hbis := bisectCheck_sound (P := fun x =>
      0 ≤ polyEvalR AdR x ∧
      0 ≤ polyEvalR AdR x * ((k : ℝ) - x ^ 2) ^ 2 + polyEvalR BdR x * (x * ((k : ℝ) - x ^ 2)) +
          polyEvalR CdR x * x ^ 2 ∧
      (0 ≤ 2 * (polyEvalR AdR x * ((k : ℝ) - x ^ 2)) + polyEvalR BdR x * x ∨
       0 ≤ 4 * polyEvalR AdR x * polyEvalR CdR x - (polyEvalR BdR x) ^ 2)) (by
    intro lo' hi' hpr x hx1 hx2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpr
    obtain ⟨⟨hA, hQ⟩, hSD⟩ := hpr
    refine ⟨le_trans (div_nonneg_of_int hA) (polyCenteredLo_le hAd ⟨hx1, hx2⟩), ?_, ?_⟩
    · have hle := polyCenteredLo_le hQdK ⟨hx1, hx2⟩
      simp only [polyEvalR_add, polyEvalR_mul, polyEvalR] at hle
      have heq : polyEvalR AdR x * (((k : ℝ) + x * (0 + x * (-1 + x * 0))) *
            ((k : ℝ) + x * (0 + x * (-1 + x * 0)))) +
          polyEvalR BdR x * ((0 + x * (1 + x * 0)) * ((k : ℝ) + x * (0 + x * (-1 + x * 0)))) +
          polyEvalR CdR x * (0 + x * (0 + x * (1 + x * 0))) =
          polyEvalR AdR x * ((k : ℝ) - x ^ 2) ^ 2 + polyEvalR BdR x * (x * ((k : ℝ) - x ^ 2)) +
          polyEvalR CdR x * x ^ 2 := by ring
      rw [heq] at hle
      exact le_trans (div_nonneg_of_int hQ) hle
    · rcases hSD with hS' | hD
      · left
        have hle := polyCenteredLo_le hslK ⟨hx1, hx2⟩
        simp only [polyEvalR_add, polyEvalR_scale, polyEvalR_mul, polyEvalR] at hle
        have heq : 2 * (polyEvalR AdR x * ((k : ℝ) + x * (0 + x * (-1 + x * 0)))) +
            polyEvalR BdR x * (0 + x * (1 + x * 0)) =
            2 * (polyEvalR AdR x * ((k : ℝ) - x ^ 2)) + polyEvalR BdR x * x := by ring
        rw [heq] at hle
        exact le_trans (div_nonneg_of_int hS') hle
      · right
        have hle := polyCenteredLo_le hdisc ⟨hx1, hx2⟩
        simp only [polyEvalR_sub, polyEvalR_scale, polyEvalR_mul] at hle
        have heq : 4 * (polyEvalR AdR x * polyEvalR CdR x) - polyEvalR BdR x * polyEvalR BdR x =
            4 * polyEvalR AdR x * polyEvalR CdR x - (polyEvalR BdR x) ^ 2 := by ring
        rw [heq] at hle
        exact le_trans (div_nonneg_of_int hD) hle) fuel lo hi hchk s hs1 hs2
  obtain ⟨hA, hQnum, hcond⟩ := hbis
  set u0 : ℝ := ((k : ℝ) - s ^ 2) / s
  have hQ0 : 0 ≤ polyEvalR AdR s * u0 ^ 2 + polyEvalR BdR s * u0 + polyEvalR CdR s := by
    have heq : polyEvalR AdR s * u0 ^ 2 + polyEvalR BdR s * u0 + polyEvalR CdR s =
        (polyEvalR AdR s * ((k : ℝ) - s ^ 2) ^ 2 + polyEvalR BdR s * (s * ((k : ℝ) - s ^ 2)) +
          polyEvalR CdR s * s ^ 2) / s ^ 2 := by
      simp only [u0]; field_simp
    rw [heq]
    exact div_nonneg hQnum (sq_nonneg s)
  apply quad_nonneg_of_ge ht hA hQ0
  rcases hcond with hsl | hdisc'
  · left
    have heq : 2 * polyEvalR AdR s * u0 + polyEvalR BdR s =
        (2 * (polyEvalR AdR s * ((k : ℝ) - s ^ 2)) + polyEvalR BdR s * s) / s := by
      simp only [u0]; field_simp
    rw [heq]
    exact div_nonneg hsl (le_of_lt hs_pos)
  · exact Or.inr hdisc'

set_option maxHeartbeats 1200000 in
lemma checkCert32_sound_all (c : Cert32) (hchk : checkCert32 c = true) :
    2 ≤ c.n ∧ (1 : ℝ) ≤ c.La.toReal ∧ c.La.toReal ≤ c.Lb.toReal ∧ (0 : ℝ) ≤ c.gamma.toReal ∧
    (∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, max 0 (c.La.toReal ^ 2 - s) ≤ t → 0 ≤ c.Qp s t) ∧
    (∀ L : ℝ, c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      ∀ m : ℕ, ∀ t : ℝ, max 0 (L ^ 2 - (m : ℝ) ^ 2 / L ^ 2) ≤ t →
        0 ≤ c.Qd ((m : ℝ) ^ 2 / L ^ 2) t) ∧
    (∀ L : ℝ, c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      0 < (c.P 0 0 - c.Phat 0 0) + 2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) +
        c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  unfold checkCert32 at hchk
  have hpre : c.precond = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hpre_un := hpre
  simp only [Cert32.precond, Bool.and_eq_true, decide_eq_true_eq] at hpre_un
  obtain ⟨⟨⟨⟨⟨⟨hdens, hn2⟩, hLa1I⟩, hLaLbB⟩, hgam0I⟩, hsmP0⟩, hsmD0⟩ := hpre_un
  have hdens_un := hdens
  simp only [Cert32.densPos, Bool.and_eq_true, decide_eq_true_eq] at hdens_un
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdLa, hdLb⟩, hdmu⟩, hdgam⟩, hdc00⟩, hdc01⟩, hdc02⟩,
    hdc10⟩, hdc11⟩, hdc12⟩, hdc20⟩, hdc21⟩, hdc22⟩, hdc30⟩, hdc31⟩, hdc32⟩ := hdens_un
  have hLa1 : (1 : ℝ) ≤ c.La.toReal := by
    simp only [QPair.toReal]
    rw [le_div_iff₀ (by exact_mod_cast hdLa : (0 : ℝ) < (c.La.den : ℝ))]
    simpa using (show (c.La.den : ℝ) ≤ (c.La.num : ℝ) by exact_mod_cast hLa1I)
  have hLaLb : c.La.toReal ≤ c.Lb.toReal := QPair.le_sound hdLa hdLb hLaLbB
  have hgam0 : (0 : ℝ) ≤ c.gamma.toReal :=
    div_nonneg (by exact_mod_cast hgam0I) (le_of_lt (by exact_mod_cast hdgam))
  have hLa_num_pos : (0 : ℤ) < c.La.num := lt_of_lt_of_le hdLa hLa1I
  have hLb_num_pos : (0 : ℤ) < c.Lb.num := by
    have : (0 : ℝ) < c.Lb.toReal := lt_of_lt_of_le (by linarith) hLaLb
    simp only [QPair.toReal] at this
    exact_mod_cast (div_pos_iff_of_pos_right (by exact_mod_cast hdLb)).mp this
  set K := cert32PolysI c
  obtain ⟨hAp, hBp, hCp, hAd, hBd, hCd⟩ := cert32PolysI_mem c hn2 hdens
  set La2I := Ival.ofRat (c.La.num * c.La.num) (c.La.den * c.La.den)
  set Lb2I := Ival.ofRat (c.Lb.num * c.Lb.num) (c.Lb.den * c.Lb.den)
  have hLa2 : La2I.mem (c.La.toReal ^ 2) := by
    convert Ival.ofRat_mem (c.La.num * c.La.num) (mul_pos hdLa hdLa) using 1
    simp [QPair.toReal]; ring
  have hLb2 : Lb2I.mem (c.Lb.toReal ^ 2) := by
    convert Ival.ofRat_mem (c.Lb.num * c.Lb.num) (mul_pos hdLb hdLb) using 1
    simp [QPair.toReal]; ring
  have hzero : (Ival.ofInt 0).mem (0 : ℝ) := by simpa using Ival.ofInt_mem 0
  have hone : (Ival.ofInt 1).mem (1 : ℝ) := by simpa using Ival.ofInt_mem 1
  have htwo : (Ival.ofInt 2).mem (2 : ℝ) := by simpa using Ival.ofInt_mem 2
  have hfour : (Ival.ofInt 4).mem (4 : ℝ) := by simpa using Ival.ofInt_mem 4
  have hm1 : (Ival.ofInt (-1)).mem (-1 : ℝ) := by simpa using Ival.ofInt_mem (-1)
  have hdiscP : PolyMem (polySubI (polyScaleI (Ival.ofInt 4) (polyMulI K.Ap K.Cp)) (polyMulI K.Bp K.Bp))
      (polySubR (polyScaleR 4 (polyMulR c.ApL c.CpL)) (polyMulR c.BpL c.BpL)) :=
    polySubI_mem (polyScaleI_mem hfour (polyMulI_mem hAp hCp)) (polyMulI_mem hBp hBp)
  have hdiscD : PolyMem (polySubI (polyScaleI (Ival.ofInt 4) (polyMulI K.Ad K.Cd)) (polyMulI K.Bd K.Bd))
      (polySubR (polyScaleR 4 (polyMulR c.AdL c.CdL)) (polyMulR c.BdL c.BdL)) :=
    polySubI_mem (polyScaleI_mem hfour (polyMulI_mem hAd hCd)) (polyMulI_mem hBd hBd)
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hok_p1, hok_pinf⟩, hok_p2⟩, hok_dm0⟩, hok_dm1⟩, hok_dinf⟩, hok_dm2⟩, hok_obj⟩ := hchk
  refine ⟨hn2, hLa1, hLaLb, hgam0, ?_, ?_, ?_⟩
  · -- PRIMAL POSITIVITY
    intro s hs t ht
    rw [c.Qp_eq s t]
    by_cases hs1 : s ≤ c.La.toReal ^ 2
    · have ht_ge : c.La.toReal ^ 2 - s ≤ t := le_trans (le_max_right _ _) ht
      have hu0P : PolyMem [La2I, Ival.ofInt (-1)] [c.La.toReal ^ 2, -1] :=
        List.Forall₂.cons hLa2 (List.Forall₂.cons hm1 .nil)
      have hQpBd := polyAddI_mem (polyAddI_mem (polyMulI_mem hAp (polyMulI_mem hu0P hu0P))
        (polyMulI_mem hBp hu0P)) hCp
      have hslpBd := polyAddI_mem (polyScaleI_mem htwo (polyMulI_mem hAp hu0P)) hBp
      have hbis := bisectCheck_sound (P := fun x =>
          0 ≤ polyEvalR c.ApL x ∧
          0 ≤ polyEvalR c.ApL x * (c.La.toReal ^ 2 - x) ^ 2 +
              polyEvalR c.BpL x * (c.La.toReal ^ 2 - x) + polyEvalR c.CpL x ∧
          (0 ≤ 2 * polyEvalR c.ApL x * (c.La.toReal ^ 2 - x) + polyEvalR c.BpL x ∨
           0 ≤ 4 * polyEvalR c.ApL x * polyEvalR c.CpL x - (polyEvalR c.BpL x) ^ 2)) (by
        intro lo hi hpr x hx1 hx2
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpr
        obtain ⟨⟨hA, hQ⟩, hSD⟩ := hpr
        refine ⟨le_trans (div_nonneg_of_int hA) (polyCenteredLo_le hAp ⟨hx1, hx2⟩), ?_, ?_⟩
        · have hle := polyCenteredLo_le hQpBd ⟨hx1, hx2⟩
          simp only [polyEvalR_add, polyEvalR_mul, polyEvalR] at hle
          have heq : polyEvalR c.ApL x * ((c.La.toReal ^ 2 + x * (-1 + x * 0)) *
                (c.La.toReal ^ 2 + x * (-1 + x * 0))) +
              polyEvalR c.BpL x * (c.La.toReal ^ 2 + x * (-1 + x * 0)) + polyEvalR c.CpL x =
              polyEvalR c.ApL x * (c.La.toReal ^ 2 - x) ^ 2 +
              polyEvalR c.BpL x * (c.La.toReal ^ 2 - x) + polyEvalR c.CpL x := by ring
          rw [heq] at hle
          exact le_trans (div_nonneg_of_int hQ) hle
        · rcases hSD with hSl | hD
          · left
            have hle := polyCenteredLo_le hslpBd ⟨hx1, hx2⟩
            simp only [polyEvalR_add, polyEvalR_scale, polyEvalR_mul, polyEvalR] at hle
            have heq : 2 * (polyEvalR c.ApL x * (c.La.toReal ^ 2 + x * (-1 + x * 0))) + polyEvalR c.BpL x =
                2 * polyEvalR c.ApL x * (c.La.toReal ^ 2 - x) + polyEvalR c.BpL x := by ring
            rw [heq] at hle
            exact le_trans (div_nonneg_of_int hSl) hle
          · right
            have hle := polyCenteredLo_le hdiscP ⟨hx1, hx2⟩
            simp only [polyEvalR_sub, polyEvalR_scale, polyEvalR_mul] at hle
            have heq : 4 * (polyEvalR c.ApL x * polyEvalR c.CpL x) - polyEvalR c.BpL x * polyEvalR c.BpL x =
                4 * polyEvalR c.ApL x * polyEvalR c.CpL x - (polyEvalR c.BpL x) ^ 2 := by ring
            rw [heq] at hle
            exact le_trans (div_nonneg_of_int hD) hle) 14 0 La2I.hi hok_p1 s (by simpa using hs) (le_trans hs1 hLa2.2)
      exact quad_nonneg_of_ge ht_ge hbis.1 hbis.2.1 hbis.2.2
    · push Not at hs1
      have ht_ge : 0 ≤ t := le_trans (le_max_left _ _) ht
      by_cases hs2 : s ≤ (c.smaxP : ℝ)
      · have hgt : c.smaxP * S > La2I.lo := by
          have : (La2I.lo : ℝ) / (S : ℝ) < (c.smaxP : ℝ) := lt_of_le_of_lt hLa2.1 (lt_of_lt_of_le hs1 hs2)
          have h2 : (La2I.lo : ℝ) < (c.smaxP : ℝ) * (S : ℝ) := (div_lt_iff₀ hS).mp this
          exact_mod_cast h2
        simp only [hgt, ↓reduceIte] at hok_p2
        exact quad_unb_of_bisect hAp hBp hCp hdiscP hok_p2 (le_trans hLa2.1 (le_of_lt hs1))
          (by have : ((c.smaxP * S : ℤ) : ℝ) / (S : ℝ) = (c.smaxP : ℝ) := by push_cast; field_simp
              linarith) ht_ge
      · push Not at hs2
        exact quad_unb_of_ray hAp hBp hCp hdiscP (by simpa [Bool.and_eq_true] using hok_pinf) (le_of_lt hs2) ht_ge
  · -- DUAL POSITIVITY
    intro L hLaL hLLb m t ht
    rw [c.Qd_eq]
    have hL1 : (1 : ℝ) ≤ L := le_trans hLa1 hLaL
    have hL_pos : 0 < L := by linarith
    have hL2_ge : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
    have hL2_le : L ^ 2 ≤ c.Lb.toReal ^ 2 := by nlinarith
    have hLb_pos : 0 < c.Lb.toReal := by linarith
    have hinv_Lb : (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).mem (1 / c.Lb.toReal ^ 2) := by
      convert Ival.ofRat_mem (c.Lb.den * c.Lb.den) (mul_pos hLb_num_pos hLb_num_pos) using 1
      have h1 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
      have h2 : (c.Lb.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLb_num_pos)
      simp only [QPair.toReal]; push_cast; field_simp
    have hinv_La : (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).mem (1 / c.La.toReal ^ 2) := by
      convert Ival.ofRat_mem (c.La.den * c.La.den) (mul_pos hLa_num_pos hLa_num_pos) using 1
      have h1 : (c.La.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLa)
      have h2 : (c.La.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLa_num_pos)
      simp only [QPair.toReal]; push_cast; field_simp
    match m with
    | 0 =>
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at ht ⊢
      have ht_ge : c.La.toReal ^ 2 ≤ t := le_trans hL2_ge (le_trans (le_max_right _ _) ht)
      have hAd0 := headD_mem_eval0 hAd
      have hBd0 := headD_mem_eval0 hBd
      have hCd0 := headD_mem_eval0 hCd
      have hdisc0 := headD_mem_eval0 hdiscD
      have hLa4 : (La2I.mul La2I).mem ((c.La.toReal ^ 2) ^ 2) := by
        simpa [sq] using Ival.mul_mem hLa2 hLa2
      have hQd0I := Ival.add_mem (Ival.add_mem (Ival.mul_mem hAd0 hLa4) (Ival.mul_mem hBd0 hLa2)) hCd0
      have hsl0I := Ival.add_mem (Ival.mul_mem htwo (Ival.mul_mem hAd0 hLa2)) hBd0
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hok_dm0
      obtain ⟨⟨hA0, hQ0⟩, hSl0 | hD0⟩ := hok_dm0
      · apply quad_nonneg_of_ge ht_ge (le_trans (div_nonneg_of_int hA0) hAd0.1)
          (le_trans (div_nonneg_of_int hQ0) hQd0I.1)
        left; linarith [le_trans (div_nonneg_of_int hSl0) hsl0I.1]
      · apply quad_nonneg_of_ge ht_ge (le_trans (div_nonneg_of_int hA0) hAd0.1)
          (le_trans (div_nonneg_of_int hQ0) hQd0I.1)
        right
        have hle := le_trans (div_nonneg_of_int hD0) hdisc0.1
        simp only [polyEvalR_sub, polyEvalR_scale, polyEvalR_mul] at hle
        linarith [show polyEvalR c.BdL 0 * polyEvalR c.BdL 0 = (polyEvalR c.BdL 0) ^ 2 by ring]
    | 1 =>
      simp only [Nat.cast_one, one_pow] at ht ⊢
      set u : ℝ := 1 / L ^ 2
      have hu_pos : 0 < u := by positivity
      have hu_lo : ((Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo : ℝ) / (S : ℝ) ≤ u :=
        le_trans hinv_Lb.1 (one_div_le_one_div_of_le (by positivity) hL2_le)
      have hu_hi : u ≤ ((Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi : ℝ) / (S : ℝ) :=
        le_trans (one_div_le_one_div_of_le (by positivity) hL2_ge) hinv_La.2
      have ht_ge : ((1 : ℤ) - u ^ 2) / u ≤ t := by
        have h1 : L ^ 2 - u ≤ t := le_trans (le_max_right _ _) ht
        have heq : ((1 : ℤ) - u ^ 2) / u = L ^ 2 - u := by
          simp only [Int.cast_one, u]; field_simp
        linarith
      exact quad_rat_of_bisect hAd hBd hCd hdiscD (k := 1) hok_dm1 hu_pos hu_lo hu_hi ht_ge
    | k + 2 =>
      set s : ℝ := ((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2
      have ht_ge0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      by_cases hs_ray : (c.smaxD : ℝ) ≤ s
      · exact quad_unb_of_ray hAd hBd hCd hdiscD (by simpa [Bool.and_eq_true] using hok_dinf) hs_ray ht_ge0
      · push Not at hs_ray
        have hs2Lo_mem : (Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).mem
            (4 / c.Lb.toReal ^ 2) := by
          convert Ival.ofRat_mem (4 * c.Lb.den * c.Lb.den) (mul_pos hLb_num_pos hLb_num_pos) using 1
          have h1 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
          have h2 : (c.Lb.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLb_num_pos)
          simp only [QPair.toReal]; push_cast; field_simp
        have hs_ge_s2 : 4 / c.Lb.toReal ^ 2 ≤ s := by
          have hk2 : (4 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
            nlinarith
          calc 4 / c.Lb.toReal ^ 2
              ≤ 4 / L ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2_le
            _ ≤ s := div_le_div_of_nonneg_right hk2 (by positivity)
        have hsmD_eq : ((c.smaxD * S : ℤ) : ℝ) / (S : ℝ) = (c.smaxD : ℝ) := by push_cast; field_simp
        have hgt_s2 : c.smaxD * S > (Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo := by
          have : ((Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo : ℝ) / (S : ℝ) < (c.smaxD : ℝ) :=
            lt_of_le_of_lt (le_trans hs2Lo_mem.1 hs_ge_s2) hs_ray
          exact_mod_cast (div_lt_iff₀ hS).mp this
        cases hk2 : c.k2Split with
        | false =>
          simp only [hk2, Bool.not_false, ↓reduceIte, hgt_s2] at hok_dm2
          exact quad_unb_of_bisect hAd hBd hCd hdiscD hok_dm2 (le_trans hs2Lo_mem.1 hs_ge_s2)
            (by linarith) ht_ge0
        | true =>
          simp only [hk2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok_dm2
          obtain ⟨⟨hok_dm3, hok_k2a⟩, hok_k2b⟩ := hok_dm2
          cases k with
          | zero =>
            -- m = 2: s = 4 / L^2
            have hs_eq : s = 4 / L ^ 2 := by simp only [s]; norm_num
            have hs_pos : 0 < s := by rw [hs_eq]; positivity
            have hs2Hi_mem : (Ival.ofRat (4 * c.La.den * c.La.den) (c.La.num * c.La.num)).mem
                (4 / c.La.toReal ^ 2) := by
              convert Ival.ofRat_mem (4 * c.La.den * c.La.den) (mul_pos hLa_num_pos hLa_num_pos) using 1
              have h1 : (c.La.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLa)
              have h2 : (c.La.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLa_num_pos)
              simp only [QPair.toReal]; push_cast; field_simp
            have hs_hi : s ≤ ((Ival.ofRat (4 * c.La.den * c.La.den) (c.La.num * c.La.num)).hi : ℝ) / (S : ℝ) :=
              le_trans (by rw [hs_eq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2_ge) hs2Hi_mem.2
            have h2S_eq : ((2 * S : ℤ) : ℝ) / (S : ℝ) = 2 := by push_cast; field_simp
            by_cases hs_le2 : s ≤ 2
            · by_cases hlt2 : (Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo < 2 * S
              · simp only [hlt2, ↓reduceIte] at hok_k2a
                have hs_hi_min : s ≤ ((min (Ival.ofRat (4 * c.La.den * c.La.den) (c.La.num * c.La.num)).hi (2 * S) : ℤ) : ℝ) / (S : ℝ) := by
                  rw [le_div_iff₀ hS, Int.cast_min]
                  exact le_min ((le_div_iff₀ hS).mp hs_hi) (by push_cast; nlinarith)
                have ht_k2 : ((4 : ℤ) - s ^ 2) / s ≤ t := by
                  have h1 : L ^ 2 - s ≤ t := le_trans (le_max_right _ _) ht
                  have heq : ((4 : ℤ) - s ^ 2) / s = L ^ 2 - s := by
                    rw [hs_eq]; push_cast; field_simp
                  linarith
                exact quad_rat_of_bisect hAd hBd hCd hdiscD (k := 4) hok_k2a hs_pos
                  (le_trans hs2Lo_mem.1 hs_ge_s2) hs_hi_min ht_k2
              · push Not at hlt2
                have hs_ge2 : 2 ≤ s := by
                  have h1 : (2 : ℝ) ≤ ((Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo : ℝ) / (S : ℝ) := by
                    rw [← h2S_eq]; gcongr
                  exact le_trans h1 (le_trans hs2Lo_mem.1 hs_ge_s2)
                have hs_eq2 : s = 2 := le_antisymm hs_le2 hs_ge2
                -- At s = 2, check if s2Hi > 2*S or handle via k2b / k2a
                -- Actually since s = 2 and lo >= 2*S, lo <= hi implies hi >= 2*S; if hi = 2*S then lo = hi = 2*S,
                -- which can't happen because L^2 = 2 has irrational L, whereas La, Lb are rational!
                have hne2 : s ≠ 2 := by
                  -- wait: L can be sqrt(2), so s = 2 CAN happen, but Lb is rational so 4/Lb^2 != 2!
                  have h4Lb : 4 / c.Lb.toReal ^ 2 ≠ 2 := by
                    intro h2
                    have hsq : c.Lb.toReal ^ 2 = 2 := by
                      have hne : c.Lb.toReal ^ 2 ≠ 0 := by positivity
                      field_simp at h2; linarith
                    have hrat : ((c.Lb.num : ℤ) : ℚ) / (c.Lb.den : ℤ) = (c.Lb.num : ℚ) / (c.Lb.den : ℚ) := by push_cast; rfl
                    have h2q : ((c.Lb.num : ℤ) ^ 2 : ℝ) = 2 * ((c.Lb.den : ℤ) ^ 2 : ℝ) := by
                      simp only [QPair.toReal, div_pow] at hsq
                      have hd0 : (c.Lb.den : ℝ) ^ 2 ≠ 0 := by positivity
                      field_simp at hsq; linarith
                    have h2z : c.Lb.num ^ 2 = 2 * c.Lb.den ^ 2 := by exact_mod_cast h2q
                    have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
                    have : (Real.sqrt 2) = (c.Lb.num : ℚ) / (c.Lb.den : ℚ) := by
                      have hpos : 0 ≤ ((c.Lb.num : ℚ) / (c.Lb.den : ℚ) : ℝ) := by
                        have h1 : (0 : ℝ) < (c.Lb.num : ℝ) := by exact_mod_cast hLb_num_pos
                        have h2' : (0 : ℝ) < (c.Lb.den : ℝ) := by exact_mod_cast hdLb
                        positivity
                      rw [← Real.sqrt_sq hpos]
                      congr 1
                      push_cast
                      have hd0 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
                      field_simp; linarith
                    exact hirr ⟨(c.Lb.num : ℚ) / (c.Lb.den : ℚ), by exact_mod_cast this.symm⟩
                  -- Wait: lo >= 2*S means 4/Lb^2 >= 2, and since 4/Lb^2 != 2, 4/Lb^2 > 2, so s >= 4/Lb^2 > 2!
                  have hlo2 : 2 ≤ 4 / c.Lb.toReal ^ 2 := by
                    have h1 : (2 : ℝ) ≤ ((Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo : ℝ) / (S : ℝ) := by
                      rw [← h2S_eq]; gcongr
                    exact le_trans h1 hs2Lo_mem.1
                  have hgt2 : 2 < 4 / c.Lb.toReal ^ 2 := lt_of_le_of_ne hlo2 h4Lb.symm
                  linarith
                exact absurd hs_eq2 hne2
            · push Not at hs_le2
              have hgt2 : (Ival.ofRat (4 * c.La.den * c.La.den) (c.La.num * c.La.num)).hi > 2 * S := by
                have : (2 : ℝ) < ((Ival.ofRat (4 * c.La.den * c.La.den) (c.La.num * c.La.num)).hi : ℝ) / (S : ℝ) :=
                  lt_of_lt_of_le hs_le2 hs_hi
                have h2 : (2 : ℝ) * (S : ℝ) < ((Ival.ofRat (4 * c.La.den * c.La.den) (c.La.num * c.La.num)).hi : ℝ) :=
                  (lt_div_iff₀ hS).mp this
                exact_mod_cast h2
              simp only [hgt2, ↓reduceIte] at hok_k2b
              have hs_lo_max : ((max (Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo (2 * S) : ℤ) : ℝ) / (S : ℝ) ≤ s := by
                rw [div_le_iff₀ hS, Int.cast_max]
                exact max_le ((div_le_iff₀ hS).mp (le_trans hs2Lo_mem.1 hs_ge_s2)) (by push_cast; nlinarith)
              exact quad_unb_of_bisect hAd hBd hCd hdiscD hok_k2b hs_lo_max hs_hi ht_ge0
          | succ k' =>
            -- m = k' + 3 >= 3
            have hs3Lo_mem : (Ival.ofRat (9 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).mem
                (9 / c.Lb.toReal ^ 2) := by
              convert Ival.ofRat_mem (9 * c.Lb.den * c.Lb.den) (mul_pos hLb_num_pos hLb_num_pos) using 1
              have h1 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
              have h2 : (c.Lb.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLb_num_pos)
              simp only [QPair.toReal]; push_cast; field_simp
            have hs_ge_s3 : 9 / c.Lb.toReal ^ 2 ≤ s := by
              have hk3 : (9 : ℝ) ≤ ((k' + 1 + 2 : ℕ) : ℝ) ^ 2 := by
                have : (3 : ℝ) ≤ ((k' + 1 + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k' + 1 + 2)
                nlinarith
              calc 9 / c.Lb.toReal ^ 2
                  ≤ 9 / L ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2_le
                _ ≤ s := div_le_div_of_nonneg_right hk3 (by positivity)
            have hgt : c.smaxD * S > (Ival.ofRat (9 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo := by
              have : ((Ival.ofRat (9 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo : ℝ) / (S : ℝ) < (c.smaxD : ℝ) :=
                lt_of_le_of_lt (le_trans hs3Lo_mem.1 hs_ge_s3) hs_ray
              exact_mod_cast (div_lt_iff₀ hS).mp this
            simp only [hgt, ↓reduceIte] at hok_dm3
            exact quad_unb_of_bisect hAd hBd hCd hdiscD hok_dm3 (le_trans hs3Lo_mem.1 hs_ge_s3)
              (by linarith) ht_ge0
  · -- STRICT POSITIVE OBJECTIVE
    intro L hLaL hLLb
    have hL1 : (1 : ℝ) ≤ L := le_trans hLa1 hLaL
    have hL2_ge : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
    have hL2_le : L ^ 2 ≤ c.Lb.toReal ^ 2 := by nlinarith
    rw [c.P_sub_Phat_zero, c.Qp_eq (L ^ 2) 0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_add]
    have hp0I : ((Ival.ofInt 2).mul ((((((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c12)).add
        (Ival.ofQP c.c21)).add (Ival.ofQP c.c30)).add (Ival.ofQP c.c32))).mem
        (2 * (c.c01.toReal + c.c10.toReal + c.c12.toReal + c.c21.toReal + c.c30.toReal + c.c32.toReal)) :=
      Ival.mul_mem htwo (Ival.add_mem (Ival.add_mem (Ival.add_mem (Ival.add_mem
        (Ival.add_mem (Ival.ofQP_mem hdc01) (Ival.ofQP_mem hdc10)) (Ival.ofQP_mem hdc12))
        (Ival.ofQP_mem hdc21)) (Ival.ofQP_mem hdc30)) (Ival.ofQP_mem hdc32))
    have hth0_mem : (Ival.ofRat 10864348 10000000).mem (theta0Q : ℝ) := by
      convert Ival.ofRat_mem 10864348 (by decide : (0 : ℤ) < 10000000) using 1
      norm_num [theta0Q]
    have hth0n : ((Ival.ofRat 10864348 10000000).pow c.n).mem ((theta0Q : ℝ) ^ c.n) :=
      Ival.pow_mem hth0_mem c.n
    have hgamT : ((Ival.ofQP c.gamma).mul (((Ival.ofRat 10864348 10000000).pow c.n).sub (Ival.ofInt 1))).mem
        (c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1)) :=
      Ival.mul_mem (Ival.ofQP_mem hdgam) (Ival.sub_mem hth0n hone)
    have hconstI := Ival.add_mem hgamT hp0I
    have hbis := bisectCheck_sound (P := fun x =>
        0 < 2 * (c.c01.toReal + c.c10.toReal + c.c12.toReal + c.c21.toReal + c.c30.toReal + c.c32.toReal) +
          2 * polyEvalR c.CpL x * Real.exp (-Real.pi * x) + c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1)) (by
      intro lo hi hpr x hx1 hx2
      have hcp_le := polyCenteredLo_le hCp ⟨hx1, hx2⟩
      set cpLo := polyCenteredLo K.Cp lo hi
      by_cases hcp_nn : 0 ≤ cpLo
      · simp only [hcp_nn, ↓reduceIte] at hpr
        by_cases hpi_ok : 0 ≤ (piIval.mul ⟨hi, hi⟩).lo ∧ (piIval.mul ⟨hi, hi⟩).hi ≤ 16 * S
        · simp only [hpi_ok, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpr
          have hhi_mem : (Ival.mk hi hi).mem ((hi : ℝ) / (S : ℝ)) := ⟨le_refl _, le_refl _⟩
          have hpiHi := Ival.mul_mem piIval_mem hhi_mem
          have hexpHi := expNegIval_mem hpiHi hpi_ok.1 hpi_ok.2
          have hexp_ge : ((expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo : ℝ) / (S : ℝ) ≤
              Real.exp (-Real.pi * x) := by
            have h1 : Real.exp (-(Real.pi * ((hi : ℝ) / (S : ℝ)))) ≤ Real.exp (-Real.pi * x) := by
              apply Real.exp_le_exp.mpr
              have := Real.pi_pos
              nlinarith
            exact le_trans hexpHi.1 h1
          have hcpLo_nn : (0 : ℝ) ≤ (cpLo : ℝ) / (S : ℝ) := div_nonneg_of_int hcp_nn
          have heLo_nn : (0 : ℝ) ≤ ((expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo : ℝ) / (S : ℝ) :=
            div_nonneg_of_int hpr.1
          have hprod : ((divFloor (2 * cpLo * (expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo) S : ℤ) : ℝ) / (S : ℝ) ≤
              2 * polyEvalR c.CpL x * Real.exp (-Real.pi * x) := by
            have hfl := divFloor_le_div (2 * cpLo * (expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo) S_pos
            calc ((divFloor (2 * cpLo * (expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo) S : ℤ) : ℝ) / (S : ℝ)
                ≤ (((2 * cpLo * (expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
              _ = 2 * ((cpLo : ℝ) / (S : ℝ)) * (((expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo : ℝ) / (S : ℝ)) := by
                push_cast; ring
              _ ≤ 2 * polyEvalR c.CpL x * Real.exp (-Real.pi * x) := by
                have hmul1 : ((cpLo : ℝ) / (S : ℝ)) * (((expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo : ℝ) / (S : ℝ)) ≤
                    polyEvalR c.CpL x * Real.exp (-Real.pi * x) :=
                  mul_le_mul hcp_le hexp_ge heLo_nn (le_trans hcpLo_nn hcp_le)
                linarith
          have hpos : (0 : ℝ) < ((_ : ℤ) : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hpr.2) hS
          have hconst := hconstI.1
          have hpos' : (0 : ℝ) < (((((Ival.ofQP c.gamma).mul (((Ival.ofRat 10864348 10000000).pow c.n).sub (Ival.ofInt 1))).add
              ((Ival.ofInt 2).mul ((((((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c12)).add
              (Ival.ofQP c.c21)).add (Ival.ofQP c.c30)).add (Ival.ofQP c.c32)))).lo : ℝ) / (S : ℝ)) +
              ((divFloor (2 * cpLo * (expNegIval (piIval.mul ⟨hi, hi⟩).lo (piIval.mul ⟨hi, hi⟩).hi).lo) S : ℤ) : ℝ) / (S : ℝ) := by
            rw [← add_div, ← Int.cast_add]; exact hpos
          linarith
        · simp [hpi_ok] at hpr
      · simp only [hcp_nn, ↓reduceIte] at hpr
        push Not at hcp_nn
        by_cases hpi_ok2 : 0 ≤ (piIval.mul ⟨lo, lo⟩).lo ∧ (piIval.mul ⟨lo, lo⟩).hi ≤ 16 * S
        · simp only [hpi_ok2, and_self, ↓reduceIte, decide_eq_true_eq] at hpr
          have hlo_mem : (Ival.mk lo lo).mem ((lo : ℝ) / (S : ℝ)) := ⟨le_refl _, le_refl _⟩
          have hpiLo := Ival.mul_mem piIval_mem hlo_mem
          have hexpLo := expNegIval_mem hpiLo hpi_ok2.1 hpi_ok2.2
          have hexp_le : Real.exp (-Real.pi * x) ≤
              ((expNegIval (piIval.mul ⟨lo, lo⟩).lo (piIval.mul ⟨lo, lo⟩).hi).hi : ℝ) / (S : ℝ) := by
            have h1 : Real.exp (-Real.pi * x) ≤ Real.exp (-(Real.pi * ((lo : ℝ) / (S : ℝ)))) := by
              apply Real.exp_le_exp.mpr
              have := Real.pi_pos
              nlinarith
            exact le_trans h1 hexpLo.2
          have hcpLo_neg : (cpLo : ℝ) / (S : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hcp_nn) (le_of_lt hS)
          have hprod : ((divFloor (2 * cpLo * (expNegIval (piIval.mul ⟨lo, lo⟩).lo (piIval.mul ⟨lo, lo⟩).hi).hi) S : ℤ) : ℝ) / (S : ℝ) ≤
              2 * polyEvalR c.CpL x * Real.exp (-Real.pi * x) := by
            have hfl := divFloor_le_div (2 * cpLo * (expNegIval (piIval.mul ⟨lo, lo⟩).lo (piIval.mul ⟨lo, lo⟩).hi).hi) S_pos
            calc ((divFloor (2 * cpLo * (expNegIval (piIval.mul ⟨lo, lo⟩).lo (piIval.mul ⟨lo, lo⟩).hi).hi) S : ℤ) : ℝ) / (S : ℝ)
                ≤ (((2 * cpLo * (expNegIval (piIval.mul ⟨lo, lo⟩).lo (piIval.mul ⟨lo, lo⟩).hi).hi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by gcongr
              _ = 2 * ((cpLo : ℝ) / (S : ℝ)) * (((expNegIval (piIval.mul ⟨lo, lo⟩).lo (piIval.mul ⟨lo, lo⟩).hi).hi : ℝ) / (S : ℝ)) := by
                push_cast; ring
              _ ≤ 2 * ((cpLo : ℝ) / (S : ℝ)) * Real.exp (-Real.pi * x) := by
                have := mul_le_mul_of_nonpos_left hexp_le hcpLo_neg
                linarith
              _ ≤ 2 * polyEvalR c.CpL x * Real.exp (-Real.pi * x) := by
                have := mul_le_mul_of_nonneg_right hcp_le (le_of_lt (Real.exp_pos (-Real.pi * x)))
                linarith
          have hpos : (0 : ℝ) < ((_ : ℤ) : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hpr) hS
          have hconst := hconstI.1
          have hpos' : (0 : ℝ) < (((((Ival.ofQP c.gamma).mul (((Ival.ofRat 10864348 10000000).pow c.n).sub (Ival.ofInt 1))).add
              ((Ival.ofInt 2).mul ((((((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c12)).add
              (Ival.ofQP c.c21)).add (Ival.ofQP c.c30)).add (Ival.ofQP c.c32)))).lo : ℝ) / (S : ℝ)) +
              ((divFloor (2 * cpLo * (expNegIval (piIval.mul ⟨lo, lo⟩).lo (piIval.mul ⟨lo, lo⟩).hi).hi) S : ℤ) : ℝ) / (S : ℝ) := by
            rw [← add_div, ← Int.cast_add]; exact hpos
          linarith
        · simp [hpi_ok2] at hpr) 14 La2I.lo Lb2I.hi hok_obj (L ^ 2) (le_trans hLa2.1 hL2_ge) (le_trans hL2_le hLb2.2)
    exact hbis

/-- Primal positivity extracted from `checkCert32`. -/
theorem cert32_primal_nonneg (c : Cert32) (hchk : checkCert32 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) :
    ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, max 0 (L ^ 2 - s) ≤ t → 0 ≤ c.Qp s t := by
  have hall := checkCert32_sound_all c hchk
  have hLa1 := hall.2.1
  have hL2 : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
  intro s hs t ht
  apply hall.2.2.2.2.1 s hs t
  exact le_trans (max_le_max_left 0 (by linarith)) ht

/-- Dual positivity extracted from `checkCert32`. -/
theorem cert32_dual_nonneg (c : Cert32) (hchk : checkCert32 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) (hLb : L ≤ c.Lb.toReal) :
    ∀ m : ℕ, ∀ t : ℝ, max 0 (L ^ 2 - (m : ℝ) ^ 2 / L ^ 2) ≤ t →
      0 ≤ c.Qd ((m : ℝ) ^ 2 / L ^ 2) t :=
  (checkCert32_sound_all c hchk).2.2.2.2.2.1 L hLa hLb

/-- Strict positive objective extracted from `checkCert32`. -/
theorem cert32_obj_pos (c : Cert32) (hchk : checkCert32 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) (hLb : L ≤ c.Lb.toReal) :
    0 < (c.P 0 0 - c.Phat 0 0) + 2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) +
      c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1) :=
  (checkCert32_sound_all c hchk).2.2.2.2.2.2 L hLa hLb

/-- **Master Soundness Theorem (`cert32_sound`)**:
Given a valid `(3, 2)` certificate `c` with `checkCert32 c = true` and any `L ∈ [c.La, c.Lb]`,
there is NO tuple of primal/dual sums satisfying the Poisson identity for the 12 basis functions,
criticality (`KE_sum = 0`), nonpositive Hessian (`KH_sum ≤ 0`), `Θ ≥ (10864348 / 10^7)^n`,
primal support `r ≥ L` with a forced pair `(±L, 0)`, and dual support `r* ≥ L, z* ∈ ℤ/L`. -/
theorem cert32_sound (c : Cert32) (hchk : checkCert32 c = true)
    {L : ℝ} (hLa : c.La.toReal ≤ L) (hLb : L ≤ c.Lb.toReal)
    {Θ KH_sum KE_sum : ℝ}
    {P_basis_sum Phat_basis_sum : Fin 4 → Fin 3 → ℝ}
    (hPoisson : ∀ a : Fin 4, ∀ b : Fin 3,
      1 + P_basis_sum a b = basisSign32 a b * (1 + Phat_basis_sum a b))
    (hKH : KH_sum ≤ 0)
    (hKE : KE_sum = 0)
    (hΘ : (theta0Q : ℝ) ^ c.n ≤ Θ)
    (hPrimal : 2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) ≤
      KH_sum + c.mu.toReal * KE_sum +
        (∑ a : Fin 4, ∑ b : Fin 3, (c.coeff a b).toReal * P_basis_sum a b) -
        c.gamma.toReal * (Θ - 1))
    (hDual : 0 ≤ -(∑ a : Fin 4, ∑ b : Fin 3,
        basisSign32 a b * (c.coeff a b).toReal * Phat_basis_sum a b)) :
    False := by
  have hall := checkCert32_sound_all c hchk
  have hgam : 0 ≤ c.gamma.toReal := hall.2.2.2.1
  have hobj := cert32_obj_pos c hchk hLa hLb
  have hP0 : c.P 0 0 = ∑ a : Fin 4, ∑ b : Fin 3, (c.coeff a b).toReal := by
    simp only [Cert32.P, basisPoly32, lagZ3, lagRho2, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  have hPhat0 : c.Phat 0 0 = ∑ a : Fin 4, ∑ b : Fin 3, basisSign32 a b * (c.coeff a b).toReal := by
    simp only [Cert32.Phat, basisPoly32, lagZ3, lagRho2, Fin.sum_univ_four, Fin.sum_univ_three]
    ring
  have hPois_lin :
      (∑ a : Fin 4, ∑ b : Fin 3, (c.coeff a b).toReal * P_basis_sum a b) -
      (∑ a : Fin 4, ∑ b : Fin 3, basisSign32 a b * (c.coeff a b).toReal * Phat_basis_sum a b) =
      -(c.P 0 0 - c.Phat 0 0) := by
    rw [hP0, hPhat0]
    have hterm : ∀ a : Fin 4, ∀ b : Fin 3,
        (c.coeff a b).toReal * P_basis_sum a b -
        basisSign32 a b * (c.coeff a b).toReal * Phat_basis_sum a b =
        -((c.coeff a b).toReal - basisSign32 a b * (c.coeff a b).toReal) := by
      intro a b
      have h := hPoisson a b
      linear_combination (c.coeff a b).toReal * h
    simp only [Fin.sum_univ_four, Fin.sum_univ_three] at hterm ⊢
    linear_combination
      hterm 0 0 + hterm 0 1 + hterm 0 2 +
      hterm 1 0 + hterm 1 1 + hterm 1 2 +
      hterm 2 0 + hterm 2 1 + hterm 2 2 +
      hterm 3 0 + hterm 3 1 + hterm 3 2
  have hgam_le : c.gamma.toReal * ((theta0Q : ℝ) ^ c.n - 1) ≤ c.gamma.toReal * (Θ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hgam
  rw [hKE, mul_zero] at hPrimal
  linarith

/-! ## Section 5: All 37 Exact Rational `(3, 2)` Certificates (`n = 25, 26`) -/

/-- Endpoint `L_end_25_26 n > L_1(n)` for `n ∈ {25, 26}`. -/
def L_end_25_26 : ℕ → QPair
  | 25 => ⟨15087, 10000⟩
  | 26 => ⟨15298, 10000⟩
  | _ => ⟨1, 1⟩

def certs_25 : List Cert32 := [
  ⟨25, ⟨1, 1⟩, ⟨5, 4⟩, ⟨67661, 10000⟩, ⟨1963, 10000⟩, 5, 3, false, ⟨1659, 2000⟩, ⟨-353, 1250⟩, ⟨-1161, 10000⟩, ⟨1019, 2500⟩, ⟨701, 2500⟩, ⟨-13, 125⟩, ⟨-3561, 5000⟩, ⟨-291, 10000⟩, ⟨-87, 10000⟩, ⟨-1, 400⟩, ⟨-1, 2000⟩, ⟨-1, 1000⟩⟩,
  ⟨25, ⟨5, 4⟩, ⟨6897, 5000⟩, ⟨48627, 25000⟩, ⟨1259, 50000⟩, 5, 3, false, ⟨33781, 50000⟩, ⟨2293, 25000⟩, ⟨-5789, 50000⟩, ⟨11, 2000⟩, ⟨247, 1000⟩, ⟨-2601, 25000⟩, ⟨-8881, 12500⟩, ⟨-137, 5000⟩, ⟨-451, 50000⟩, ⟨-9, 5000⟩, ⟨-1, 5000⟩, ⟨-1, 1000⟩⟩,
  ⟨25, ⟨6897, 5000⟩, ⟨14117, 10000⟩, ⟨10139, 10000⟩, ⟨5503, 50000⟩, 5, 5, false, ⟨69151, 100000⟩, ⟨-4771, 25000⟩, ⟨-441, 3125⟩, ⟨-747, 100000⟩, ⟨2917, 12500⟩, ⟨-2397, 20000⟩, ⟨-70351, 100000⟩, ⟨-397, 10000⟩, ⟨51, 3125⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨25, ⟨14117, 10000⟩, ⟨14279, 10000⟩, ⟨1579, 3125⟩, ⟨9611, 50000⟩, 3, 5, false, ⟨34653, 50000⟩, ⟨-25201, 50000⟩, ⟨-3499, 25000⟩, ⟨-721, 50000⟩, ⟨579, 2500⟩, ⟨-2601, 25000⟩, ⟨-34119, 50000⟩, ⟨-897, 25000⟩, ⟨379, 25000⟩, ⟨-9, 5000⟩, ⟨-1, 5000⟩, ⟨-1, 1000⟩⟩,
  ⟨25, ⟨14279, 10000⟩, ⟨14441, 10000⟩, ⟨3679, 50000⟩, ⟨11101, 50000⟩, 5, 5, false, ⟨8777, 12500⟩, ⟨-1764, 3125⟩, ⟨-3499, 25000⟩, ⟨-2039, 50000⟩, ⟨11577, 50000⟩, ⟨-2601, 25000⟩, ⟨-8671, 12500⟩, ⟨-1453, 25000⟩, ⟨379, 25000⟩, ⟨-9, 5000⟩, ⟨-1, 5000⟩, ⟨-1, 1000⟩⟩,
  ⟨25, ⟨14441, 10000⟩, ⟨14603, 10000⟩, ⟨-1511, 12500⟩, ⟨13013, 50000⟩, 3, 5, false, ⟨7189, 10000⟩, ⟨-8879, 12500⟩, ⟨-5273, 50000⟩, ⟨-1513, 25000⟩, ⟨10707, 50000⟩, ⟨-1733, 25000⟩, ⟨-6981, 10000⟩, ⟨-178, 3125⟩, ⟨93, 6250⟩, ⟨-111, 50000⟩, ⟨-3, 10000⟩, ⟨-19, 12500⟩⟩,
  ⟨25, ⟨14603, 10000⟩, ⟨2953, 2000⟩, ⟨-299, 625⟩, ⟨3109, 10000⟩, 3, 3, false, ⟨3693, 5000⟩, ⟨-1133, 1250⟩, ⟨-549, 10000⟩, ⟨-7, 80⟩, ⟨271, 1250⟩, ⟨-239, 10000⟩, ⟨-7043, 10000⟩, ⟨-557, 10000⟩, ⟨23, 2500⟩, ⟨-1, 250⟩, ⟨-1, 1000⟩, ⟨-1, 500⟩⟩,
  ⟨25, ⟨2953, 2000⟩, ⟨15087, 10000⟩, ⟨-134727, 100000⟩, ⟨19117, 50000⟩, 3, 3, false, ⟨2939, 4000⟩, ⟨-111697, 100000⟩, ⟨-18149, 100000⟩, ⟨-7579, 50000⟩, ⟨25757, 100000⟩, ⟨97, 12500⟩, ⟨-70629, 100000⟩, ⟨-1771, 50000⟩, ⟨137, 25000⟩, ⟨-53, 12500⟩, ⟨29, 50000⟩, ⟨-117, 20000⟩⟩
]

def certs_26 : List Cert32 := [
  ⟨26, ⟨1, 1⟩, ⟨5, 4⟩, ⟨35883, 5000⟩, ⟨933, 5000⟩, 5, 3, false, ⟨2091, 2500⟩, ⟨-3017, 10000⟩, ⟨-1169, 10000⟩, ⟨1063, 2500⟩, ⟨537, 2000⟩, ⟨-64, 625⟩, ⟨-7167, 10000⟩, ⟨-293, 10000⟩, ⟨-79, 10000⟩, ⟨-1, 400⟩, ⟨-1, 2000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨5, 4⟩, ⟨13899, 10000⟩, ⟨1671251, 1000000⟩, ⟨19821, 500000⟩, 20, 3, false, ⟨165199, 250000⟩, ⟨101581, 1000000⟩, ⟨-24357, 200000⟩, ⟨-6543, 1000000⟩, ⟨12033, 50000⟩, ⟨-1942, 15625⟩, ⟨-139823, 200000⟩, ⟨-3943, 500000⟩, ⟨-303, 100000⟩, ⟨-7, 50000⟩, ⟨-1, 100000⟩, ⟨-1, 10000⟩⟩,
  ⟨26, ⟨13899, 10000⟩, ⟨7037, 5000⟩, ⟨121533, 100000⟩, ⟨2381, 25000⟩, 5, 5, false, ⟨34671, 50000⟩, ⟨-2031, 12500⟩, ⟨-14111, 100000⟩, ⟨43, 25000⟩, ⟨5791, 25000⟩, ⟨-5977, 50000⟩, ⟨-70699, 100000⟩, ⟨-373, 10000⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨7037, 5000⟩, ⟨7081, 5000⟩, ⟨46567, 50000⟩, ⟨2477, 20000⟩, 5, 5, false, ⟨69417, 100000⟩, ⟨-13297, 50000⟩, ⟨-14111, 100000⟩, ⟨-3, 800⟩, ⟨23059, 100000⟩, ⟨-5977, 50000⟩, ⟨-70309, 100000⟩, ⟨-2283, 50000⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨7081, 5000⟩, ⟨57, 40⟩, ⟨31473, 50000⟩, ⟨12941, 100000⟩, 3, 5, true, ⟨6541, 10000⟩, ⟨-4477, 12500⟩, ⟨-14111, 100000⟩, ⟨-969, 50000⟩, ⟨5723, 25000⟩, ⟨-5977, 50000⟩, ⟨-33573, 50000⟩, ⟨-401, 50000⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨57, 40⟩, ⟨7169, 5000⟩, ⟨194149, 500000⟩, ⟨9017, 62500⟩, 3, 8, false, ⟨827, 1250⟩, ⟨-11781, 31250⟩, ⟨-4189, 31250⟩, ⟨-3129, 100000⟩, ⟨7173, 31250⟩, ⟨-3851, 31250⟩, ⟨-34033, 50000⟩, ⟨-1191, 50000⟩, ⟨577, 62500⟩, ⟨-21, 50000⟩, ⟨-3, 100000⟩, ⟨-3, 10000⟩⟩,
  ⟨26, ⟨7169, 5000⟩, ⟨7191, 5000⟩, ⟨31593, 100000⟩, ⟨17317, 100000⟩, 3, 5, false, ⟨16993, 25000⟩, ⟨-9547, 20000⟩, ⟨-14111, 100000⟩, ⟨-1467, 50000⟩, ⟨11297, 50000⟩, ⟨-5977, 50000⟩, ⟨-34357, 50000⟩, ⟨-389, 10000⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨7191, 5000⟩, ⟨7213, 5000⟩, ⟨5179, 25000⟩, ⟨87489, 500000⟩, 8, 12, false, ⟨33889, 50000⟩, ⟨-228699, 500000⟩, ⟨-4189, 31250⟩, ⟨-19299, 500000⟩, ⟨112601, 500000⟩, ⟨-3851, 31250⟩, ⟨-344251, 500000⟩, ⟨-20113, 500000⟩, ⟨577, 62500⟩, ⟨-21, 50000⟩, ⟨-3, 100000⟩, ⟨-3, 10000⟩⟩,
  ⟨26, ⟨7213, 5000⟩, ⟨903, 625⟩, ⟨15263, 100000⟩, ⟨18907, 100000⟩, 3, 5, false, ⟨68503, 100000⟩, ⟨-12823, 25000⟩, ⟨-14111, 100000⟩, ⟨-1959, 50000⟩, ⟨22443, 100000⟩, ⟨-5977, 50000⟩, ⟨-17273, 25000⟩, ⟨-2341, 50000⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨903, 625⟩, ⟨1447, 1000⟩, ⟨1577, 20000⟩, ⟨4743, 25000⟩, 3, 5, false, ⟨4271, 6250⟩, ⟨-12793, 25000⟩, ⟨-14111, 100000⟩, ⟨-443, 10000⟩, ⟨22561, 100000⟩, ⟨-5977, 50000⟩, ⟨-2162, 3125⟩, ⟨-2377, 50000⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨1447, 1000⟩, ⟨3623, 2500⟩, ⟨563, 100000⟩, ⟨9517, 50000⟩, 3, 5, false, ⟨68169, 100000⟩, ⟨-50969, 100000⟩, ⟨-14111, 100000⟩, ⟨-2471, 50000⟩, ⟨11337, 50000⟩, ⟨-5977, 50000⟩, ⟨-17319, 25000⟩, ⟨-977, 20000⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨3623, 2500⟩, ⟨7257, 5000⟩, ⟨2201, 100000⟩, ⟨9933, 50000⟩, 3, 5, false, ⟨2148, 3125⟩, ⟨-27009, 50000⟩, ⟨-14111, 100000⟩, ⟨-4899, 100000⟩, ⟨22047, 100000⟩, ⟨-5977, 50000⟩, ⟨-69397, 100000⟩, ⟨-162, 3125⟩, ⟨163, 10000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨7257, 5000⟩, ⟨1817, 1250⟩, ⟨-38371, 1000000⟩, ⟨98811, 500000⟩, 8, 5, true, ⟨273521, 400000⟩, ⟨-129427, 250000⟩, ⟨-2901, 20000⟩, ⟨-55037, 1000000⟩, ⟨441939, 2000000⟩, ⟨-246151, 2000000⟩, ⟨-693159, 1000000⟩, ⟨-90179, 2000000⟩, ⟨4047, 200000⟩, ⟨-823, 2000000⟩, ⟨-153, 2000000⟩, ⟨-3051, 2000000⟩⟩,
  ⟨26, ⟨1817, 1250⟩, ⟨14547, 10000⟩, ⟨-1971, 20000⟩, ⟨10227, 50000⟩, 5, 8, false, ⟨13759, 20000⟩, ⟨-1703, 3125⟩, ⟨-13997, 100000⟩, ⟨-5667, 100000⟩, ⟨22307, 100000⟩, ⟨-1481, 12500⟩, ⟨-69633, 100000⟩, ⟨-5557, 100000⟩, ⟨811, 50000⟩, ⟨-3, 2000⟩, ⟨-1, 10000⟩, ⟨-1, 1000⟩⟩,
  ⟨26, ⟨14547, 10000⟩, ⟨14569, 10000⟩, ⟨-11079, 100000⟩, ⟨25157, 125000⟩, 5, 5, true, ⟨341941, 500000⟩, ⟨-265961, 500000⟩, ⟨-8859, 62500⟩, ⟨-15103, 250000⟩, ⟨21971, 100000⟩, ⟨-61239, 500000⟩, ⟨-43407, 62500⟩, ⟨-11921, 250000⟩, ⟨529, 31250⟩, ⟨-361, 500000⟩, ⟨-53, 500000⟩, ⟨-527, 500000⟩⟩,
  ⟨26, ⟨14569, 10000⟩, ⟨14591, 10000⟩, ⟨-67691, 500000⟩, ⟨12849, 62500⟩, 5, 5, true, ⟨171367, 250000⟩, ⟨-273103, 500000⟩, ⟨-71557, 500000⟩, ⟨-31431, 500000⟩, ⟨54171, 250000⟩, ⟨-12229, 100000⟩, ⟨-69519, 100000⟩, ⟨-3081, 62500⟩, ⟨183, 10000⟩, ⟨-399, 500000⟩, ⟨-31, 250000⟩, ⟨-621, 500000⟩⟩,
  ⟨26, ⟨14591, 10000⟩, ⟨14613, 10000⟩, ⟨-9011, 50000⟩, ⟨106329, 500000⟩, 5, 5, true, ⟨344253, 500000⟩, ⟨-579459, 1000000⟩, ⟨-133119, 1000000⟩, ⟨-65253, 1000000⟩, ⟨3364, 15625⟩, ⟨-55423, 500000⟩, ⟨-695431, 1000000⟩, ⟨-50027, 1000000⟩, ⟨5037, 250000⟩, ⟨-779, 1000000⟩, ⟨-17, 100000⟩, ⟨-1697, 1000000⟩⟩,
  ⟨26, ⟨14613, 10000⟩, ⟨2927, 2000⟩, ⟨-96887, 500000⟩, ⟨14043, 62500⟩, 5, 5, true, ⟨348187, 500000⟩, ⟨-318653, 500000⟩, ⟨-60121, 500000⟩, ⟨-16357, 250000⟩, ⟨3303, 15625⟩, ⟨-24051, 250000⟩, ⟨-87143, 125000⟩, ⟨-5383, 100000⟩, ⟨10327, 500000⟩, ⟨-571, 500000⟩, ⟨-21, 100000⟩, ⟨-1051, 500000⟩⟩,
  ⟨26, ⟨2927, 2000⟩, ⟨14657, 10000⟩, ⟨-223613, 1000000⟩, ⟨232129, 1000000⟩, 5, 3, true, ⟨700359, 1000000⟩, ⟨-334513, 500000⟩, ⟨-55491, 500000⟩, ⟨-13551, 200000⟩, ⟨104617, 500000⟩, ⟨-85341, 1000000⟩, ⟨-87253, 125000⟩, ⟨-27537, 500000⟩, ⟨11169, 500000⟩, ⟨-1, 800⟩, ⟨-287, 1000000⟩, ⟨-23, 8000⟩⟩,
  ⟨26, ⟨14657, 10000⟩, ⟨14679, 10000⟩, ⟨-517453, 2000000⟩, ⟨3819, 16000⟩, 5, 3, false, ⟨1405323, 2000000⟩, ⟨-1390537, 2000000⟩, ⟨-10829, 100000⟩, ⟨-35177, 500000⟩, ⟨41513, 200000⟩, ⟨-155253, 2000000⟩, ⟨-348899, 500000⟩, ⟨-10927, 200000⟩, ⟨12959, 500000⟩, ⟨-1163, 1000000⟩, ⟨-453, 2000000⟩, ⟨-9063, 2000000⟩⟩,
  ⟨26, ⟨14679, 10000⟩, ⟨14701, 10000⟩, ⟨-30651, 100000⟩, ⟨25339, 100000⟩, 3, 3, false, ⟨14239, 20000⟩, ⟨-77661, 100000⟩, ⟨-7937, 100000⟩, ⟨-7149, 100000⟩, ⟨20809, 100000⟩, ⟨-5627, 100000⟩, ⟨-70033, 100000⟩, ⟨-1171, 20000⟩, ⟨1641, 100000⟩, ⟨-221, 100000⟩, ⟨-3, 12500⟩, ⟨-121, 50000⟩⟩,
  ⟨26, ⟨14701, 10000⟩, ⟨2949, 2000⟩, ⟨-391329, 1000000⟩, ⟨50681, 200000⟩, 3, 3, false, ⟨354341, 500000⟩, ⟨-773363, 1000000⟩, ⟨-2501, 31250⟩, ⟨-79417, 1000000⟩, ⟨25699, 125000⟩, ⟨-13557, 250000⟩, ⟨-28023, 40000⟩, ⟨-58629, 1000000⟩, ⟨523, 25000⟩, ⟨-1883, 1000000⟩, ⟨-223, 500000⟩, ⟨-4457, 1000000⟩⟩,
  ⟨26, ⟨2949, 2000⟩, ⟨14789, 10000⟩, ⟨-121677, 250000⟩, ⟨67179, 250000⟩, 3, 3, false, ⟨357417, 500000⟩, ⟨-415691, 500000⟩, ⟨-7943, 125000⟩, ⟨-43023, 500000⟩, ⟨10289, 50000⟩, ⟨-19731, 500000⟩, ⟨-43863, 62500⟩, ⟨-14743, 250000⟩, ⟨8957, 500000⟩, ⟨-1127, 500000⟩, ⟨-61, 125000⟩, ⟨-1221, 250000⟩⟩,
  ⟨26, ⟨14789, 10000⟩, ⟨14833, 10000⟩, ⟨-302421, 500000⟩, ⟨142117, 500000⟩, 3, 3, false, ⟨180073, 250000⟩, ⟨-441981, 500000⟩, ⟨-24529, 500000⟩, ⟨-5873, 62500⟩, ⟨13059, 62500⟩, ⟨-13667, 500000⟩, ⟨-175733, 250000⟩, ⟨-28763, 500000⟩, ⟨1483, 100000⟩, ⟨-1273, 500000⟩, ⟨-281, 500000⟩, ⟨-1403, 250000⟩⟩,
  ⟨26, ⟨14833, 10000⟩, ⟨14877, 10000⟩, ⟨-9543, 12500⟩, ⟨15067, 50000⟩, 3, 3, false, ⟨17973, 25000⟩, ⟨-94693, 100000⟩, ⟨-12127, 100000⟩, ⟨-1043, 10000⟩, ⟨22343, 100000⟩, ⟨-89, 6250⟩, ⟨-70521, 100000⟩, ⟨-169, 3125⟩, ⟨73, 6250⟩, ⟨-173, 50000⟩, ⟨-49, 100000⟩, ⟨-123, 25000⟩⟩,
  ⟨26, ⟨14877, 10000⟩, ⟨2993, 2000⟩, ⟨-12383, 12500⟩, ⟨15553, 50000⟩, 3, 3, false, ⟨35529, 50000⟩, ⟨-99413, 100000⟩, ⟨-18991, 100000⟩, ⟨-6087, 50000⟩, ⟨933, 4000⟩, ⟨-827, 100000⟩, ⟨-70647, 100000⟩, ⟨-4909, 100000⟩, ⟨1183, 100000⟩, ⟨-37, 10000⟩, ⟨-27, 50000⟩, ⟨-27, 5000⟩⟩,
  ⟨26, ⟨2993, 2000⟩, ⟨15053, 10000⟩, ⟨-61131, 50000⟩, ⟨16773, 50000⟩, 3, 3, false, ⟨35691, 50000⟩, ⟨-26817, 25000⟩, ⟨-10201, 50000⟩, ⟨-3537, 25000⟩, ⟨777, 3125⟩, ⟨27, 12500⟩, ⟨-3543, 5000⟩, ⟨-2061, 50000⟩, ⟨22, 3125⟩, ⟨-53, 12500⟩, ⟨-41, 50000⟩, ⟨-203, 50000⟩⟩,
  ⟨26, ⟨15053, 10000⟩, ⟨15229, 10000⟩, ⟨-84347, 50000⟩, ⟨4557, 12500⟩, 3, 3, false, ⟨7161, 10000⟩, ⟨-29389, 25000⟩, ⟨-7493, 50000⟩, ⟨-4417, 25000⟩, ⟨271, 1000⟩, ⟨63, 6250⟩, ⟨-443, 625⟩, ⟨-369, 12500⟩, ⟨1, 625⟩, ⟨-27, 6250⟩, ⟨29, 50000⟩, ⟨-9, 3125⟩⟩,
  ⟨26, ⟨15229, 10000⟩, ⟨7649, 5000⟩, ⟨-236, 125⟩, ⟨2399, 5000⟩, 3, 3, false, ⟨7713, 10000⟩, ⟨-7079, 5000⟩, ⟨-71, 500⟩, ⟨-2031, 10000⟩, ⟨3213, 10000⟩, ⟨99, 10000⟩, ⟨-7081, 10000⟩, ⟨-21, 2000⟩, ⟨3, 5000⟩, ⟨-1, 400⟩, ⟨1, 2000⟩, ⟨-1, 1000⟩⟩
]

def certsForN_25_26 : ℕ → List Cert32
  | 25 => certs_25
  | 26 => certs_26
  | _ => []

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem certs_25_valid : certs_25.all checkCert32 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem certs_26_valid : certs_26.all checkCert32 = true := by decide

theorem all_certs_25_26_valid : ∀ n : ℕ, 25 ≤ n → n ≤ 26 → (certsForN_25_26 n).all checkCert32 = true := by
  intro n hn1 hn2
  interval_cases n
  · exact certs_25_valid
  · exact certs_26_valid

/-- Pure-`ℤ` check that a nonempty list of `Cert32` covers `[a, b]` with `c.n = n`. -/
def coversInterval32 (n : ℕ) (a b : QPair) : List Cert32 → Bool
  | [] => false
  | [c] => decide (c.n = n) && decide (0 < a.den) && decide (0 < b.den) &&
           decide (0 < c.La.den) && decide (0 < c.Lb.den) &&
           QPair.le c.La a && QPair.le b c.Lb
  | c :: rest =>
    decide (c.n = n) && decide (0 < a.den) && decide (0 < c.La.den) && decide (0 < c.Lb.den) &&
    QPair.le c.La a && coversInterval32 n c.Lb b rest

lemma coversInterval32_sound {n : ℕ} {a b : QPair} {cs : List Cert32}
    (hcov : coversInterval32 n a b cs = true)
    (hval : cs.all checkCert32 = true)
    {L : ℝ} (ha : a.toReal ≤ L) (hb : L ≤ b.toReal) :
    ∃ c ∈ cs, c.n = n ∧ checkCert32 c = true ∧ c.La.toReal ≤ L ∧ L ≤ c.Lb.toReal := by
  induction cs generalizing a with
  | nil => simp [coversInterval32] at hcov
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [coversInterval32, Bool.and_eq_true, decide_eq_true_eq] at hcov
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hval
      obtain ⟨⟨⟨⟨⟨⟨hcn, hda⟩, hdb⟩, hdLa⟩, hdLb⟩, hLaa⟩, hbLb⟩ := hcov
      exact ⟨c, List.mem_cons_self, hcn, hval,
        le_trans (QPair.le_sound hdLa hda hLaa) ha,
        le_trans hb (QPair.le_sound hdb hdLb hbLb)⟩
    | cons c2 rest2 =>
      simp only [coversInterval32, Bool.and_eq_true, decide_eq_true_eq] at hcov
      have hval' : checkCert32 c = true ∧ (c2 :: rest2).all checkCert32 = true := by
        simpa [List.all_cons, Bool.and_eq_true] using hval
      obtain ⟨⟨⟨⟨⟨hcn, hda⟩, hdLa⟩, hdLb⟩, hLaa⟩, hrest⟩ := hcov
      rcases le_or_gt L c.Lb.toReal with hLb | hLb
      · exact ⟨c, List.mem_cons_self, hcn, hval'.1, le_trans (QPair.le_sound hdLa hda hLaa) ha, hLb⟩
      · obtain ⟨c', hc', h1, h2, h3, h4⟩ := ih hrest hval'.2 (le_of_lt hLb)
        exact ⟨c', List.mem_cons_of_mem c hc', h1, h2, h3, h4⟩

theorem all_certs_25_26_cover : ∀ n : ℕ, 25 ≤ n → n ≤ 26 →
    coversInterval32 n ⟨1, 1⟩ (L_end_25_26 n) (certsForN_25_26 n) = true := by
  intro n hn1 hn2
  interval_cases n <;> decide

/-- Pure-`ℤ` check that `(L_end_25_26 n)^2 > (n / (4 * piLo)) * (1 + 1 / (theta0Q^n - 1))`. -/
def checkLendGtL1_25_26 (n : ℕ) : Bool :=
  let L := L_end_25_26 n
  let thN : ℤ := (10864348 : ℤ) ^ n
  let tenN : ℤ := (10000000 : ℤ) ^ n
  decide (0 < L.den) && decide (tenN < thN) &&
  decide ((n : ℤ) * 1000000000 * thN * (L.den * L.den) <
    4 * 3141592653 * (thN - tenN) * (L.num * L.num))

theorem all_L_end_25_26_gt_L1_check : ∀ n : ℕ, 25 ≤ n → n ≤ 26 → checkLendGtL1_25_26 n = true := by
  intro n hn1 hn2
  interval_cases n <;> decide

/-- For `n ∈ {25, 26}`, `(L_end_25_26 n)^2 > (n / (4π)) * (1 + 1 / (theta0Q^n - 1))`,
so Elementary Lemma 1 (`theta_lt_thetaZn_of_L_gt_L1`) rules out all `L ≥ L_end_25_26 n`. -/
theorem L_end_25_26_gt_L1 {n : ℕ} (hn1 : 25 ≤ n) (hn2 : n ≤ 26) :
    (n : ℝ) / (4 * Real.pi) * (1 + 1 / ((theta0Q : ℝ) ^ n - 1)) < (L_end_25_26 n).toReal ^ 2 := by
  have hchk := all_L_end_25_26_gt_L1_check n hn1 hn2
  unfold checkLendGtL1_25_26 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hdL, hth_gt⟩, hineq⟩ := hchk
  have hdLr : (0 : ℝ) < ((L_end_25_26 n).den : ℝ) := by exact_mod_cast hdL
  have hten_pos : (0 : ℝ) < (10000000 : ℝ) ^ n := by positivity
  have hth_sub : (0 : ℝ) < (10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n := by
    have : ((10000000 : ℤ) ^ n : ℝ) < ((10864348 : ℤ) ^ n : ℝ) := by exact_mod_cast hth_gt
    push_cast at this; linarith
  have hineqR : (n : ℝ) * 1000000000 * (10864348 : ℝ) ^ n *
        (((L_end_25_26 n).den : ℝ) * ((L_end_25_26 n).den : ℝ)) <
      4 * 3141592653 * ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n) *
        (((L_end_25_26 n).num : ℝ) * ((L_end_25_26 n).num : ℝ)) := by
    have := (show (((n : ℤ) * 1000000000 * (10864348 : ℤ) ^ n *
          ((L_end_25_26 n).den * (L_end_25_26 n).den) : ℤ) : ℝ) <
        ((4 * 3141592653 * ((10864348 : ℤ) ^ n - (10000000 : ℤ) ^ n) *
          ((L_end_25_26 n).num * (L_end_25_26 n).num) : ℤ) : ℝ)
        by exact_mod_cast hineq)
    push_cast at this; linarith
  have htheta_eq : 1 + 1 / ((theta0Q : ℝ) ^ n - 1) =
      (10864348 : ℝ) ^ n / ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n) := by
    have hq : (theta0Q : ℝ) = (10864348 : ℝ) / 10000000 := by norm_num [theta0Q]
    rw [hq, div_pow]
    have hne : (10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n ≠ 0 := ne_of_gt hth_sub
    have hne2 : (10000000 : ℝ) ^ n ≠ 0 := ne_of_gt hten_pos
    field_simp
    ring
  rw [htheta_eq]
  have hpi : (3141592653 : ℝ) / 1000000000 < Real.pi := by linarith [Real.pi_gt_d20]
  have h1 : (n : ℝ) / (4 * ((3141592653 : ℝ) / 1000000000)) *
      ((10864348 : ℝ) ^ n / ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n)) < (L_end_25_26 n).toReal ^ 2 := by
    simp only [QPair.toReal, div_pow]
    rw [show (n : ℝ) / (4 * ((3141592653 : ℝ) / 1000000000)) *
        ((10864348 : ℝ) ^ n / ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n)) =
        ((n : ℝ) * 1000000000 * (10864348 : ℝ) ^ n) /
        (4 * 3141592653 * ((10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n)) by
          have hne : (10864348 : ℝ) ^ n - (10000000 : ℝ) ^ n ≠ 0 := ne_of_gt hth_sub
          field_simp]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq1 : ((L_end_25_26 n).den : ℝ) ^ 2 = ((L_end_25_26 n).den : ℝ) * ((L_end_25_26 n).den : ℝ) := sq _
    have hsq2 : ((L_end_25_26 n).num : ℝ) ^ 2 = ((L_end_25_26 n).num : ℝ) * ((L_end_25_26 n).num : ℝ) := sq _
    rw [hsq1, hsq2]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv : (n : ℝ) / (4 * Real.pi) < (n : ℝ) / (4 * ((3141592653 : ℝ) / 1000000000)) :=
    div_lt_div_of_pos_left hn_pos (by positivity) (by linarith)
  have hmul := mul_lt_mul_of_pos_right hdiv (div_pos (by positivity : (0 : ℝ) < (10864348 : ℝ) ^ n) hth_sub)
  linarith

/-- **Unified Theorem (`no_interior_global_max_25_to_26`)**:
For every dimension `n ∈ {25, 26}` and every `L ∈ [1, L_end_25_26 n]`, there exists a
kernel-verified `(3, 2)` certificate `c` covering `L`, ruling out any critical lattice
with `H(X_v, X_v; 1) ≤ 0`, `Θ ≥ (10864348 / 10^7)^n`, primal support `r ≥ L` with a
forced pair `(±L, 0)`, and dual support `r* ≥ L, z* ∈ ℤ/L`. -/
theorem no_interior_global_max_25_to_26 {n : ℕ} (hn1 : 25 ≤ n) (hn2 : n ≤ 26)
    {L : ℝ} (hL1 : 1 ≤ L) (hLend : L ≤ (L_end_25_26 n).toReal)
    {Θ KH_sum KE_sum : ℝ}
    {P_basis_sum Phat_basis_sum : Fin 4 → Fin 3 → ℝ}
    (hPoisson : ∀ a : Fin 4, ∀ b : Fin 3,
      1 + P_basis_sum a b = basisSign32 a b * (1 + Phat_basis_sum a b))
    (hKH : KH_sum ≤ 0)
    (hKE : KE_sum = 0)
    (hΘ : (theta0Q : ℝ) ^ n ≤ Θ)
    (hPrimal : ∀ c : Cert32, c.n = n → checkCert32 c = true →
      c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      2 * c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) ≤
        KH_sum + c.mu.toReal * KE_sum +
          (∑ a : Fin 4, ∑ b : Fin 3, (c.coeff a b).toReal * P_basis_sum a b) -
          c.gamma.toReal * (Θ - 1))
    (hDual : ∀ c : Cert32, c.n = n → checkCert32 c = true →
      c.La.toReal ≤ L → L ≤ c.Lb.toReal →
      0 ≤ -(∑ a : Fin 4, ∑ b : Fin 3,
          basisSign32 a b * (c.coeff a b).toReal * Phat_basis_sum a b)) :
    False := by
  have hcov := all_certs_25_26_cover n hn1 hn2
  have hval := all_certs_25_26_valid n hn1 hn2
  have h1 : (QPair.mk 1 1).toReal ≤ L := by simpa [QPair.toReal] using hL1
  obtain ⟨c, _, hcn, hchk, hLa, hLb⟩ := coversInterval32_sound hcov hval h1 hLend
  have hΘ' : (theta0Q : ℝ) ^ c.n ≤ Θ := by rwa [hcn]
  exact cert32_sound c hchk hLa hLb hPoisson hKH hKE hΘ'
    (hPrimal c hcn hchk hLa hLb) (hDual c hcn hchk hLa hLb)

end StableTheta.HigherCert25_26
