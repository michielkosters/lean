import Borsuk4D.LargeRadius

/-!
# Scaled-Integer Interval-Arithmetic 4D Box-Pair Branch-and-Bound Verifier

This module provides a reusable, fast, kernel-checked (`decide`-only, no `native_decide`)
branch-and-bound certificate verifier for proving `distSq4 x y < 1` over constrained 4D
box pairs `(Bx, By)`.

## Design for fast kernel reduction (`decide`)
- All interval arithmetic and tree checks operate purely on `ℤ` and `Bool`.
- 4D sums are expanded explicitly over coordinates `0, 1, 2, 3` (avoiding `Finset.univ`
  overhead during kernel reduction).
- Box updates (`updateBox`) construct a flat 4-way match (`mkBox4`) so coordinate lookup
  remains `O(1)` at arbitrary tree depth.
- Only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.
-/

namespace Borsuk4D.IntervalCert

open Borsuk4D

/-! ## 1. Scaled-Integer Intervals and 4D Boxes -/

/-- Closed integer interval `[lo, hi]` representing `[lo / S, hi / S]` at scale `S`. -/
structure IVal where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

/-- Membership of `x : ℝ` in scaled interval `iv` at scale `S : ℝ`: `lo ≤ S * x ≤ hi`. -/
def memIVal (S : ℝ) (iv : IVal) (x : ℝ) : Prop :=
  (iv.lo : ℝ) ≤ S * x ∧ S * x ≤ (iv.hi : ℝ)

/-- 4D axis-aligned box of scaled integer intervals. -/
abbrev IBox4 := Fin 4 → IVal

/-- Membership of `x : Fin 4 → ℝ` in scaled 4D box `B` at scale `S : ℝ`. -/
def memIBox4 (S : ℝ) (B : IBox4) (x : Fin 4 → ℝ) : Prop :=
  ∀ i : Fin 4, memIVal S (B i) (x i)

/-- Flat constructor for `IBox4` with `O(1)` coordinate projection in kernel reduction. -/
def mkBox4 (b0 b1 b2 b3 : IVal) : IBox4
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3

/-- Flat constructor for integer 4-vectors with `O(1)` coordinate projection. -/
def mkVec4 (v0 v1 v2 v3 : ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => v0
  | ⟨1, _⟩ => v1
  | ⟨2, _⟩ => v2
  | ⟨3, _⟩ => v3

/-- Degenerate (point) box for an exact scaled integer 4-vector `pS`. -/
def pointBox (pS : Fin 4 → ℤ) : IBox4 :=
  mkBox4 ⟨pS 0, pS 0⟩ ⟨pS 1, pS 1⟩ ⟨pS 2, pS 2⟩ ⟨pS 3, pS 3⟩

/-- Update a single coordinate of `B` without building nested closures. -/
def updateBox (B : IBox4) (c : Fin 4) (iv : IVal) : IBox4 :=
  match c with
  | ⟨0, _⟩ => mkBox4 iv (B 1) (B 2) (B 3)
  | ⟨1, _⟩ => mkBox4 (B 0) iv (B 2) (B 3)
  | ⟨2, _⟩ => mkBox4 (B 0) (B 1) iv (B 3)
  | ⟨3, _⟩ => mkBox4 (B 0) (B 1) (B 2) iv

lemma updateBox_same (B : IBox4) (c : Fin 4) (iv : IVal) :
    updateBox B c iv c = iv := by
  fin_cases c <;> rfl

lemma updateBox_ne (B : IBox4) (c i : Fin 4) (iv : IVal) (h : i ≠ c) :
    updateBox B c iv i = B i := by
  fin_cases c <;> fin_cases i <;> simp_all [updateBox, mkBox4]

lemma memIBox4_updateBox {S : ℝ} {B : IBox4} {x : Fin 4 → ℝ} {c : Fin 4} {iv : IVal}
    (hB : memIBox4 S B x) (hc : memIVal S iv (x c)) :
    memIBox4 S (updateBox B c iv) x := by
  intro i
  by_cases hi : i = c
  · subst hi
    rw [updateBox_same]
    exact hc
  · rw [updateBox_ne B c i iv hi]
    exact hB i

/-! ## 2. Exact Integer Interval Bounds and Soundness Lemmas -/

/-- Exact integer lower bound on `(S * x)²` for `S * x ∈ [iv.lo, iv.hi]`. -/
def minSq (iv : IVal) : ℤ :=
  if 0 ≤ iv.lo then iv.lo * iv.lo
  else if iv.hi ≤ 0 then iv.hi * iv.hi
  else 0

lemma minSq_le {S : ℝ} {iv : IVal} {x : ℝ} (h : memIVal S iv x) :
    (minSq iv : ℝ) ≤ (S * x) ^ 2 := by
  rcases h with ⟨hlo, hhi⟩
  unfold minSq
  split_ifs with h1 h2
  · have h1' : (0 : ℝ) ≤ (iv.lo : ℝ) := by exact_mod_cast h1
    push_cast
    nlinarith
  · have h2' : (iv.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    push_cast
    nlinarith
  · push_cast
    exact sq_nonneg (S * x)

/-- Exact integer upper bound on `(S * x)²` for `S * x ∈ [iv.lo, iv.hi]`. -/
def maxSq (iv : IVal) : ℤ :=
  max (iv.lo * iv.lo) (iv.hi * iv.hi)

lemma le_maxSq {S : ℝ} {iv : IVal} {x : ℝ} (h : memIVal S iv x) :
    (S * x) ^ 2 ≤ (maxSq iv : ℝ) := by
  rcases h with ⟨hlo, hhi⟩
  unfold maxSq
  push_cast
  rcases le_total 0 (S * x) with hx | hx
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

/-- Exact integer lower bound on `(S * x) * (S * y)`. -/
def minProd (a b : IVal) : ℤ :=
  min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))

lemma minProd_le {S : ℝ} {a b : IVal} {x y : ℝ}
    (hx : memIVal S a x) (hy : memIVal S b y) :
    (minProd a b : ℝ) ≤ (S * x) * (S * y) := by
  rcases hx with ⟨axlo, axhi⟩
  rcases hy with ⟨bylo, byhi⟩
  unfold minProd
  push_cast
  have h1 : min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) ≤ (a.lo : ℝ) * b.lo :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) ≤ (a.lo : ℝ) * b.hi :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have h3 : min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) ≤ (a.hi : ℝ) * b.lo :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have h4 : min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) ≤ (a.hi : ℝ) * b.hi :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  rcases le_total 0 (S * y) with hy0 | hy0
  · rcases le_total 0 (a.lo : ℝ) with ha0 | ha0 <;> nlinarith
  · rcases le_total 0 (a.hi : ℝ) with ha0 | ha0 <;> nlinarith

/-- Exact integer upper bound on `(S * x) * (S * y)`. -/
def maxProd (a b : IVal) : ℤ :=
  max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))

lemma le_maxProd {S : ℝ} {a b : IVal} {x y : ℝ}
    (hx : memIVal S a x) (hy : memIVal S b y) :
    (S * x) * (S * y) ≤ (maxProd a b : ℝ) := by
  rcases hx with ⟨axlo, axhi⟩
  rcases hy with ⟨bylo, byhi⟩
  unfold maxProd
  push_cast
  have h1 : (a.lo : ℝ) * b.lo ≤ max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : (a.lo : ℝ) * b.hi ≤ max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (a.hi : ℝ) * b.lo ≤ max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : (a.hi : ℝ) * b.hi ≤ max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
      (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  rcases le_total 0 (S * y) with hy0 | hy0
  · rcases le_total 0 (a.hi : ℝ) with ha0 | ha0 <;> nlinarith
  · rcases le_total 0 (a.lo : ℝ) with ha0 | ha0 <;> nlinarith

/-- Exact integer lower bound on `(S * (x - y))²`. -/
def minDiffSq (a b : IVal) : ℤ :=
  minSq ⟨a.lo - b.hi, a.hi - b.lo⟩

lemma minDiffSq_le {S : ℝ} {a b : IVal} {x y : ℝ}
    (hx : memIVal S a x) (hy : memIVal S b y) :
    (minDiffSq a b : ℝ) ≤ (S * (x - y)) ^ 2 := by
  have hxy : memIVal S ⟨a.lo - b.hi, a.hi - b.lo⟩ (x - y) := by
    rcases hx with ⟨axlo, axhi⟩
    rcases hy with ⟨bylo, byhi⟩
    constructor <;> push_cast <;> linarith
  exact minSq_le hxy

/-- Exact integer upper bound on `(S * (x - y))²`. -/
def maxDiffSq (a b : IVal) : ℤ :=
  let d1 := a.hi - b.lo
  let d2 := b.hi - a.lo
  max (d1 * d1) (d2 * d2)

lemma le_maxDiffSq {S : ℝ} {a b : IVal} {x y : ℝ}
    (hx : memIVal S a x) (hy : memIVal S b y) :
    (S * (x - y)) ^ 2 ≤ (maxDiffSq a b : ℝ) := by
  rcases hx with ⟨axlo, axhi⟩
  rcases hy with ⟨bylo, byhi⟩
  unfold maxDiffSq
  push_cast
  rcases le_total 0 (S * (x - y)) with h | h
  · exact le_trans (by nlinarith) (le_max_left _ _)
  · exact le_trans (by nlinarith) (le_max_right _ _)

/-- Exact integer lower bound on `c * (S * x)` for integer scalar `c`. -/
def minScale (c : ℤ) (iv : IVal) : ℤ :=
  if 0 ≤ c then c * iv.lo else c * iv.hi

lemma minScale_le {S : ℝ} {c : ℤ} {iv : IVal} {x : ℝ} (h : memIVal S iv x) :
    (minScale c iv : ℝ) ≤ (c : ℝ) * (S * x) := by
  rcases h with ⟨hlo, hhi⟩
  unfold minScale
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    push_cast; nlinarith
  · have hc' : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := by omega
      exact_mod_cast this
    push_cast; nlinarith

/-- Exact integer upper bound on `c * (S * x)` for integer scalar `c`. -/
def maxScale (c : ℤ) (iv : IVal) : ℤ :=
  if 0 ≤ c then c * iv.hi else c * iv.lo

lemma le_maxScale {S : ℝ} {c : ℤ} {iv : IVal} {x : ℝ} (h : memIVal S iv x) :
    (c : ℝ) * (S * x) ≤ (maxScale c iv : ℝ) := by
  rcases h with ⟨hlo, hhi⟩
  unfold maxScale
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    push_cast; nlinarith
  · have hc' : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := by omega
      exact_mod_cast this
    push_cast; nlinarith

/-! ## 3. 4D Box Bounds (Norm, Distance, Linear & Bilinear Inner Products) -/

/-- Lower bound on `S² * normSq4 x` over box `B`. -/
def minNormSq4 (B : IBox4) : ℤ :=
  minSq (B 0) + minSq (B 1) + minSq (B 2) + minSq (B 3)

lemma minNormSq4_le {S : ℝ} {B : IBox4} {x : Fin 4 → ℝ} (hx : memIBox4 S B x) :
    (minNormSq4 B : ℝ) ≤ S ^ 2 * normSq4 x := by
  have h0 := minSq_le (hx 0)
  have h1 := minSq_le (hx 1)
  have h2 := minSq_le (hx 2)
  have h3 := minSq_le (hx 3)
  unfold minNormSq4 normSq4 dot4
  push_cast
  linarith [show S ^ 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) =
      (S * x 0) ^ 2 + (S * x 1) ^ 2 + (S * x 2) ^ 2 + (S * x 3) ^ 2 by ring]

/-- Upper bound on `S² * normSq4 x` over box `B`. -/
def maxNormSq4 (B : IBox4) : ℤ :=
  maxSq (B 0) + maxSq (B 1) + maxSq (B 2) + maxSq (B 3)

lemma le_maxNormSq4 {S : ℝ} {B : IBox4} {x : Fin 4 → ℝ} (hx : memIBox4 S B x) :
    S ^ 2 * normSq4 x ≤ (maxNormSq4 B : ℝ) := by
  have h0 := le_maxSq (hx 0)
  have h1 := le_maxSq (hx 1)
  have h2 := le_maxSq (hx 2)
  have h3 := le_maxSq (hx 3)
  unfold maxNormSq4 normSq4 dot4
  push_cast
  linarith [show S ^ 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) =
      (S * x 0) ^ 2 + (S * x 1) ^ 2 + (S * x 2) ^ 2 + (S * x 3) ^ 2 by ring]

/-- Lower bound on `S² * distSq4 x y` over box pair `(Bx, By)`. -/
def minDistSq4 (Bx By : IBox4) : ℤ :=
  minDiffSq (Bx 0) (By 0) + minDiffSq (Bx 1) (By 1) +
  minDiffSq (Bx 2) (By 2) + minDiffSq (Bx 3) (By 3)

lemma minDistSq4_le {S : ℝ} {Bx By : IBox4} {x y : Fin 4 → ℝ}
    (hx : memIBox4 S Bx x) (hy : memIBox4 S By y) :
    (minDistSq4 Bx By : ℝ) ≤ S ^ 2 * distSq4 x y := by
  have h0 := minDiffSq_le (hx 0) (hy 0)
  have h1 := minDiffSq_le (hx 1) (hy 1)
  have h2 := minDiffSq_le (hx 2) (hy 2)
  have h3 := minDiffSq_le (hx 3) (hy 3)
  unfold minDistSq4 distSq4
  push_cast
  linarith [show S ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) =
      (S * (x 0 - y 0)) ^ 2 + (S * (x 1 - y 1)) ^ 2 +
      (S * (x 2 - y 2)) ^ 2 + (S * (x 3 - y 3)) ^ 2 by ring]

/-- Upper bound on `S² * distSq4 x y` over box pair `(Bx, By)`. -/
def maxDistSq4 (Bx By : IBox4) : ℤ :=
  maxDiffSq (Bx 0) (By 0) + maxDiffSq (Bx 1) (By 1) +
  maxDiffSq (Bx 2) (By 2) + maxDiffSq (Bx 3) (By 3)

lemma le_maxDistSq4 {S : ℝ} {Bx By : IBox4} {x y : Fin 4 → ℝ}
    (hx : memIBox4 S Bx x) (hy : memIBox4 S By y) :
    S ^ 2 * distSq4 x y ≤ (maxDistSq4 Bx By : ℝ) := by
  have h0 := le_maxDiffSq (hx 0) (hy 0)
  have h1 := le_maxDiffSq (hx 1) (hy 1)
  have h2 := le_maxDiffSq (hx 2) (hy 2)
  have h3 := le_maxDiffSq (hx 3) (hy 3)
  unfold maxDistSq4 distSq4
  push_cast
  linarith [show S ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2) =
      (S * (x 0 - y 0)) ^ 2 + (S * (x 1 - y 1)) ^ 2 +
      (S * (x 2 - y 2)) ^ 2 + (S * (x 3 - y 3)) ^ 2 by ring]

/-- Lower bound on `S * dot4 a x` for an integer normal `a : Fin 4 → ℤ`. -/
def minDot4 (a : Fin 4 → ℤ) (B : IBox4) : ℤ :=
  minScale (a 0) (B 0) + minScale (a 1) (B 1) +
  minScale (a 2) (B 2) + minScale (a 3) (B 3)

lemma minDot4_le {S : ℝ} {a : Fin 4 → ℤ} {B : IBox4} {x : Fin 4 → ℝ}
    (hx : memIBox4 S B x) :
    (minDot4 a B : ℝ) ≤ S * dot4 (fun i => (a i : ℝ)) x := by
  have h0 := minScale_le (c := a 0) (hx 0)
  have h1 := minScale_le (c := a 1) (hx 1)
  have h2 := minScale_le (c := a 2) (hx 2)
  have h3 := minScale_le (c := a 3) (hx 3)
  unfold minDot4 dot4
  push_cast
  linarith [show S * ((a 0 : ℝ) * x 0 + (a 1 : ℝ) * x 1 + (a 2 : ℝ) * x 2 + (a 3 : ℝ) * x 3) =
      (a 0 : ℝ) * (S * x 0) + (a 1 : ℝ) * (S * x 1) +
      (a 2 : ℝ) * (S * x 2) + (a 3 : ℝ) * (S * x 3) by ring]

/-- Upper bound on `S * dot4 a x` for an integer normal `a : Fin 4 → ℤ`. -/
def maxDot4 (a : Fin 4 → ℤ) (B : IBox4) : ℤ :=
  maxScale (a 0) (B 0) + maxScale (a 1) (B 1) +
  maxScale (a 2) (B 2) + maxScale (a 3) (B 3)

lemma le_maxDot4 {S : ℝ} {a : Fin 4 → ℤ} {B : IBox4} {x : Fin 4 → ℝ}
    (hx : memIBox4 S B x) :
    S * dot4 (fun i => (a i : ℝ)) x ≤ (maxDot4 a B : ℝ) := by
  have h0 := le_maxScale (c := a 0) (hx 0)
  have h1 := le_maxScale (c := a 1) (hx 1)
  have h2 := le_maxScale (c := a 2) (hx 2)
  have h3 := le_maxScale (c := a 3) (hx 3)
  unfold maxDot4 dot4
  push_cast
  linarith [show S * ((a 0 : ℝ) * x 0 + (a 1 : ℝ) * x 1 + (a 2 : ℝ) * x 2 + (a 3 : ℝ) * x 3) =
      (a 0 : ℝ) * (S * x 0) + (a 1 : ℝ) * (S * x 1) +
      (a 2 : ℝ) * (S * x 2) + (a 3 : ℝ) * (S * x 3) by ring]

/-- Lower bound on `S² * dot4 x y` over box pair `(Bx, By)`. -/
def minDot4Boxes (Bx By : IBox4) : ℤ :=
  minProd (Bx 0) (By 0) + minProd (Bx 1) (By 1) +
  minProd (Bx 2) (By 2) + minProd (Bx 3) (By 3)

lemma minDot4Boxes_le {S : ℝ} {Bx By : IBox4} {x y : Fin 4 → ℝ}
    (hx : memIBox4 S Bx x) (hy : memIBox4 S By y) :
    (minDot4Boxes Bx By : ℝ) ≤ S ^ 2 * dot4 x y := by
  have h0 := minProd_le (hx 0) (hy 0)
  have h1 := minProd_le (hx 1) (hy 1)
  have h2 := minProd_le (hx 2) (hy 2)
  have h3 := minProd_le (hx 3) (hy 3)
  unfold minDot4Boxes dot4
  push_cast
  linarith [show S ^ 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) =
      (S * x 0) * (S * y 0) + (S * x 1) * (S * y 1) +
      (S * x 2) * (S * y 2) + (S * x 3) * (S * y 3) by ring]

/-- Upper bound on `S² * dot4 x y` over box pair `(Bx, By)`. -/
def maxDot4Boxes (Bx By : IBox4) : ℤ :=
  maxProd (Bx 0) (By 0) + maxProd (Bx 1) (By 1) +
  maxProd (Bx 2) (By 2) + maxProd (Bx 3) (By 3)

lemma le_maxDot4Boxes {S : ℝ} {Bx By : IBox4} {x y : Fin 4 → ℝ}
    (hx : memIBox4 S Bx x) (hy : memIBox4 S By y) :
    S ^ 2 * dot4 x y ≤ (maxDot4Boxes Bx By : ℝ) := by
  have h0 := le_maxProd (hx 0) (hy 0)
  have h1 := le_maxProd (hx 1) (hy 1)
  have h2 := le_maxProd (hx 2) (hy 2)
  have h3 := le_maxProd (hx 3) (hy 3)
  unfold maxDot4Boxes dot4
  push_cast
  linarith [show S ^ 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) =
      (S * x 0) * (S * y 0) + (S * x 1) * (S * y 1) +
      (S * x 2) * (S * y 2) + (S * x 3) * (S * y 3) by ring]

/-- Algebraic Ball-Cap Upper Bound:
if `S² * normSq4 x ≤ rS`, `S² * normSq4 y ≤ rS`, and `2 * rS - 2 * minDot4Boxes Bx By < S²`,
then `distSq4 x y < 1`. -/
lemma maxDistSq4_ballCap {S : ℕ} (hS : 0 < S) {rS : ℤ} {Bx By : IBox4} {x y : Fin 4 → ℝ}
    (hx : memIBox4 (S : ℝ) Bx x) (hy : memIBox4 (S : ℝ) By y)
    (hxr : (S : ℝ) ^ 2 * normSq4 x ≤ (rS : ℝ))
    (hyr : (S : ℝ) ^ 2 * normSq4 y ≤ (rS : ℝ))
    (hcap : 2 * rS - 2 * minDot4Boxes Bx By < (S : ℤ) * (S : ℤ)) :
    distSq4 x y < 1 := by
  have hSpos : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have hdot := minDot4Boxes_le hx hy
  have hcapR : (2 : ℝ) * (rS : ℝ) - 2 * (minDot4Boxes Bx By : ℝ) < (S : ℝ) ^ 2 := by
    have : ((2 * rS - 2 * minDot4Boxes Bx By : ℤ) : ℝ) < (((S : ℤ) * (S : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hcap
    push_cast at this
    linarith [show (S : ℝ) * (S : ℝ) = (S : ℝ) ^ 2 by ring]
  have hdist : (S : ℝ) ^ 2 * distSq4 x y < (S : ℝ) ^ 2 := by
    rw [distSq4_expand]
    linarith
  nlinarith

/-! ## 4. Constraints and Recursive Branch-and-Bound Proof Tree -/

/-- A geometric constraint on a point `x ∈ ℝ⁴`, encoded with integer data for fast `decide`. -/
inductive Constraint where
  /-- Ball constraint `S² * ‖x‖² ≤ rS`. -/
  | ball (rS : ℤ)
  /-- Contact ball constraint `∃ p ∈ Bp, S² * ‖x - p‖² ≤ radS`. -/
  | contact (Bp : IBox4) (radS : ℤ)
  /-- Linear halfspace constraint `0 ≤ S * ⟨a, x⟩ + b`. -/
  | halfspace (a : Fin 4 → ℤ) (b : ℤ)
  /-- Interval-normal linear halfspace constraint `∃ a ∈ Ba, 0 ≤ S² * ⟨a, x⟩ + b`. -/
  | halfspaceBox (Ba : IBox4) (b : ℤ)

/-- Semantic meaning of a `Constraint` on `x : Fin 4 → ℝ` at scale `S : ℝ`. -/
def Constraint.holds (S : ℝ) (c : Constraint) (x : Fin 4 → ℝ) : Prop :=
  match c with
  | .ball rS => S ^ 2 * normSq4 x ≤ (rS : ℝ)
  | .contact Bp radS => ∃ p : Fin 4 → ℝ, memIBox4 S Bp p ∧ S ^ 2 * distSq4 x p ≤ (radS : ℝ)
  | .halfspace a b => 0 ≤ S * dot4 (fun i => (a i : ℝ)) x + (b : ℝ)
  | .halfspaceBox Ba b => ∃ a : Fin 4 → ℝ, memIBox4 S Ba a ∧ 0 ≤ S ^ 2 * dot4 a x + (b : ℝ)

/-- Computable infeasibility check: returns `true` only if no `x ∈ B` can satisfy `c`. -/
def Constraint.isInfeasible (c : Constraint) (B : IBox4) : Bool :=
  match c with
  | .ball rS => decide (rS < minNormSq4 B)
  | .contact Bp radS => decide (radS < minDistSq4 B Bp)
  | .halfspace a b => decide (maxDot4 a B + b < 0)
  | .halfspaceBox Ba b => decide (maxDot4Boxes Ba B + b < 0)

lemma Constraint.isInfeasible_sound {S : ℝ} {c : Constraint} {B : IBox4} {x : Fin 4 → ℝ}
    (hinf : c.isInfeasible B = true) (hx : memIBox4 S B x) (hc : c.holds S x) : False := by
  cases c with
  | ball rS =>
    simp only [isInfeasible, decide_eq_true_eq] at hinf
    have hinfR : (rS : ℝ) < (minNormSq4 B : ℝ) := by exact_mod_cast hinf
    have hmin := minNormSq4_le hx
    dsimp [holds] at hc
    linarith
  | contact Bp radS =>
    simp only [isInfeasible, decide_eq_true_eq] at hinf
    have hinfR : (radS : ℝ) < (minDistSq4 B Bp : ℝ) := by exact_mod_cast hinf
    rcases hc with ⟨p, hp, hdist⟩
    have hmin := minDistSq4_le hx hp
    linarith
  | halfspace a b =>
    simp only [isInfeasible, decide_eq_true_eq] at hinf
    have hinfR : (maxDot4 a B : ℝ) + (b : ℝ) < 0 := by exact_mod_cast hinf
    have hmax := le_maxDot4 (a := a) hx
    dsimp [holds] at hc
    linarith
  | halfspaceBox Ba b =>
    simp only [isInfeasible, decide_eq_true_eq] at hinf
    have hinfR : (maxDot4Boxes Ba B : ℝ) + (b : ℝ) < 0 := by exact_mod_cast hinf
    rcases hc with ⟨a, ha, hdot⟩
    have hmax := le_maxDot4Boxes ha hx
    linarith

/-- Recursive Branch-and-Bound certificate tree for proving `distSq4 x y < 1`. -/
inductive BnBTree where
  /-- Pruned by direct interval distance upper bound `maxDistSq4 Bx By < S²`. -/
  | leafDist
  /-- Pruned by algebraic ball-cap bound `2 * rS - 2 * minDot4Boxes Bx By < S²`. -/
  | leafBallCap
  /-- Pruned because box `Bx` is infeasible for constraint `csX[idx]`. -/
  | leafPruneX (idx : ℕ)
  /-- Pruned because box `By` is infeasible for constraint `csY[idx]`. -/
  | leafPruneY (idx : ℕ)
  /-- Bisect/split `Bx` along `coord` at integer coordinate `mid`. -/
  | splitX (coord : Fin 4) (mid : ℤ) (left right : BnBTree)
  /-- Bisect/split `By` along `coord` at integer coordinate `mid`. -/
  | splitY (coord : Fin 4) (mid : ℤ) (left right : BnBTree)
  deriving Repr

/-- Internal tree checker carrying precomputed `S2 = S * S`. -/
def checkTreeAux (S2 : ℤ) (rS : ℤ) (csX csY : List Constraint)
    (Bx By : IBox4) (t : BnBTree) : Bool :=
  match t with
  | .leafDist => decide (maxDistSq4 Bx By < S2)
  | .leafBallCap => decide (2 * rS - 2 * minDot4Boxes Bx By < S2)
  | .leafPruneX idx =>
    match csX[idx]? with
    | some c => c.isInfeasible Bx
    | none => false
  | .leafPruneY idx =>
    match csY[idx]? with
    | some c => c.isInfeasible By
    | none => false
  | .splitX coord mid left right =>
    let iv := Bx coord
    checkTreeAux S2 rS csX csY (updateBox Bx coord ⟨iv.lo, mid⟩) By left &&
    checkTreeAux S2 rS csX csY (updateBox Bx coord ⟨mid, iv.hi⟩) By right
  | .splitY coord mid left right =>
    let iv := By coord
    checkTreeAux S2 rS csX csY Bx (updateBox By coord ⟨iv.lo, mid⟩) left &&
    checkTreeAux S2 rS csX csY Bx (updateBox By coord ⟨mid, iv.hi⟩) right

/-- Computable B&B tree verifier for scale `S : ℕ`. -/
def checkTree (S : ℕ) (rS : ℤ) (csX csY : List Constraint)
    (Bx By : IBox4) (t : BnBTree) : Bool :=
  checkTreeAux ((S : ℤ) * (S : ℤ)) rS csX csY Bx By t

private lemma checkTreeAux_sound
    (S : ℕ) (hS : 0 < S) (rS : ℤ) (csX csY : List Constraint)
    (t : BnBTree) (Bx By : IBox4)
    (hcheck : checkTreeAux ((S : ℤ) * (S : ℤ)) rS csX csY Bx By t = true)
    (x y : Fin 4 → ℝ)
    (hxB : memIBox4 (S : ℝ) Bx x) (hyB : memIBox4 (S : ℝ) By y)
    (hxr : (S : ℝ) ^ 2 * normSq4 x ≤ (rS : ℝ))
    (hyr : (S : ℝ) ^ 2 * normSq4 y ≤ (rS : ℝ))
    (hcsX : ∀ c ∈ csX, c.holds (S : ℝ) x)
    (hcsY : ∀ c ∈ csY, c.holds (S : ℝ) y) :
    distSq4 x y < 1 := by
  induction t generalizing Bx By with
  | leafDist =>
    simp only [checkTreeAux, decide_eq_true_eq] at hcheck
    have hSpos : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
    have hmax := le_maxDistSq4 hxB hyB
    have hlt : (maxDistSq4 Bx By : ℝ) < (S : ℝ) ^ 2 := by
      have : (maxDistSq4 Bx By : ℝ) < (((S : ℤ) * (S : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hcheck
      push_cast at this
      linarith [show (S : ℝ) * (S : ℝ) = (S : ℝ) ^ 2 by ring]
    nlinarith
  | leafBallCap =>
    simp only [checkTreeAux, decide_eq_true_eq] at hcheck
    exact maxDistSq4_ballCap hS hxB hyB hxr hyr hcheck
  | leafPruneX idx =>
    simp only [checkTreeAux] at hcheck
    cases hget : csX[idx]? with
    | none => simp [hget] at hcheck
    | some c =>
      simp [hget] at hcheck
      have hmem : c ∈ csX := List.mem_of_getElem? hget
      exact False.elim (c.isInfeasible_sound hcheck hxB (hcsX c hmem))
  | leafPruneY idx =>
    simp only [checkTreeAux] at hcheck
    cases hget : csY[idx]? with
    | none => simp [hget] at hcheck
    | some c =>
      simp [hget] at hcheck
      have hmem : c ∈ csY := List.mem_of_getElem? hget
      exact False.elim (c.isInfeasible_sound hcheck hyB (hcsY c hmem))
  | splitX coord mid left right ihL ihR =>
    simp only [checkTreeAux, Bool.and_eq_true] at hcheck
    rcases le_total ((S : ℝ) * x coord) (mid : ℝ) with hle | hge
    · exact ihL (updateBox Bx coord ⟨(Bx coord).lo, mid⟩) By hcheck.1
        (memIBox4_updateBox hxB ⟨(hxB coord).1, hle⟩) hyB
    · exact ihR (updateBox Bx coord ⟨mid, (Bx coord).hi⟩) By hcheck.2
        (memIBox4_updateBox hxB ⟨hge, (hxB coord).2⟩) hyB
  | splitY coord mid left right ihL ihR =>
    simp only [checkTreeAux, Bool.and_eq_true] at hcheck
    rcases le_total ((S : ℝ) * y coord) (mid : ℝ) with hle | hge
    · exact ihL Bx (updateBox By coord ⟨(By coord).lo, mid⟩) hcheck.1
        hxB (memIBox4_updateBox hyB ⟨(hyB coord).1, hle⟩)
    · exact ihR Bx (updateBox By coord ⟨mid, (By coord).hi⟩) hcheck.2
        hxB (memIBox4_updateBox hyB ⟨hge, (hyB coord).2⟩)

/-- **Main Soundness Theorem**: if `checkTree S rS csX csY Bx By t = true` (proved by `decide`),
then every constrained pair `x ∈ Bx`, `y ∈ By` satisfies `distSq4 x y < 1`. -/
theorem checkTree_sound
    (S : ℕ) (hS : 0 < S) (rS : ℤ) (csX csY : List Constraint)
    (Bx By : IBox4) (t : BnBTree)
    (hcheck : checkTree S rS csX csY Bx By t = true)
    (x y : Fin 4 → ℝ)
    (hxB : memIBox4 (S : ℝ) Bx x) (hyB : memIBox4 (S : ℝ) By y)
    (hxr : (S : ℝ) ^ 2 * normSq4 x ≤ (rS : ℝ))
    (hyr : (S : ℝ) ^ 2 * normSq4 y ≤ (rS : ℝ))
    (hcsX : ∀ c ∈ csX, c.holds (S : ℝ) x)
    (hcsY : ∀ c ∈ csY, c.holds (S : ℝ) y) :
    distSq4 x y < 1 :=
  checkTreeAux_sound S hS rS csX csY t Bx By hcheck x y hxB hyB hxr hyr hcsX hcsY

/-! ## 5. Unit Tests (Verified by `decide`) -/

section UnitTests

/-- Scale `S = 1000`, ball bound `r = 0.4` (`rS = 400000`), halfspace `x 0 ≥ 0.1` (`1000 * x 0 - 100 ≥ 0`),
    contact ball around `(0.5, 0, 0, 0)` of radius `1`.
    Tests `splitX`, `splitY`, `leafPruneX`, `leafPruneY`, `leafBallCap`, and `leafDist`. -/
private def testBox : IBox4 :=
  mkBox4 ⟨-600, 600⟩ ⟨-200, 200⟩ ⟨-200, 200⟩ ⟨-200, 200⟩

private def testConstraints : List Constraint :=
  [ .halfspace (mkVec4 1 0 0 0) (-100),        -- 1000 * x 0 ≥ 100  (x 0 ≥ 0.1)
    .ball 400000,                              -- 1000² * ‖x‖² ≤ 400000  (‖x‖² ≤ 0.4)
    .contact (pointBox (mkVec4 500 0 0 0)) 1000000 ] -- ‖x - (0.5, 0, 0, 0)‖² ≤ 1

private def testTree : BnBTree :=
  .splitX 0 99
    (.leafPruneX 0) -- x 0 ∈ [-0.6, 0.099] violates x 0 ≥ 0.1
    (.splitY 0 99
      (.leafPruneY 0) -- y 0 ∈ [-0.6, 0.099] violates y 0 ≥ 0.1
      (.splitX 0 350
        .leafDist -- x 0 ∈ [0.099, 0.35], y 0 ∈ [0.099, 0.6]: maxDistSq4 = 501² + 3 * 400² = 731001 < 10⁶
        .leafBallCap)) -- x 0 ∈ [0.35, 0.6], y 0 ∈ [0.099, 0.6]: 2*400000 - 2*(350*99 - 3*200²) = 970700 < 10⁶

private theorem testTree_check :
    checkTree 1000 400000 testConstraints testConstraints testBox testBox testTree = true := by
  decide

example (x y : Fin 4 → ℝ)
    (hxB : memIBox4 (1000 : ℝ) testBox x)
    (hyB : memIBox4 (1000 : ℝ) testBox y)
    (hxr : (1000 : ℝ) ^ 2 * normSq4 x ≤ (400000 : ℤ))
    (hyr : (1000 : ℝ) ^ 2 * normSq4 y ≤ (400000 : ℤ))
    (hcsX : ∀ c ∈ testConstraints, c.holds (1000 : ℝ) x)
    (hcsY : ∀ c ∈ testConstraints, c.holds (1000 : ℝ) y) :
    distSq4 x y < 1 :=
  checkTree_sound 1000 (by norm_num) 400000 testConstraints testConstraints testBox testBox
    testTree testTree_check x y hxB hyB hxr hyr hcsX hcsY

end UnitTests

end Borsuk4D.IntervalCert
