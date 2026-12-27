import Borsuk4D.FourAnchors

/-!
# Computable Kernel-Checked Polytope Certificate for Xiang's Four-Anchors Theorem (`S ≥ 0.3641`)

This module turns `Borsuk4D.FourAnchors.hasBorsuk5Cover_of_four_anchors_cert` into a
100% concrete, kernel-verified Lean 4 certificate (`decide`, zero `sorry`, no `native_decide`)
at `S = 3641 / 10000` (`0.3641`).

## Architecture
1. **Pure-`Int` Homogeneous Polytope Checker (`checkPolytopeCert`, `checkDiamCert`):**
   - Vertices are stored in exact integer homogeneous coordinates `(x₀, x₁, x₂, x₃, w)` with `w > 0`,
     together with a 4-tuple `basis` of tight-row indices (for O(1) `det4Z ≠ 0` pointedness) and
     an adjacency list `adj` of neighbor vertex indices (for O(1) edge-ray completeness).
   - Pairwise rearrangement bounds `f₀(v, w) ≤ 99999 / 100000` and `f₁(v, w) ≤ 99999 / 100000`
     are verified over unordered vertex pairs `(i ≤ j)` in pure `Int` arithmetic.
2. **Soundness (`checkPolytopeCert_sound`, `checkDiamCert_sound`):**
   - Proves that `checkPolytopeCert = true` implies `V.Nonempty`, pointedness (`hPointed`),
     and edge-ray completeness (`hEdges`) via elementary Cramer / 3×3-minor identities.
   - Positive row-scaling transfer connects integer halfspaces to `FourAnchors.ValidCut`.
3. **Concrete `S = 3641 / 10000` Certificate (`hasBorsuk5Cover_of_S_ge_3641`):**
   - Central polytope `P₀`: 35 cuts, 68 exact vertices (`f₀ ≤ 99999/100000 < 1`).
   - Peripheral polytope `P₁`: 36 cuts, 87 exact vertices (`f₁ ≤ 99999/100000 < 1`).
   - Checked entirely by Lean's kernel `decide`.
-/

namespace Borsuk4D.FourAnchorsCert

/-! ==========================================================================
    PART 1: Pure-Int Geometry Structures & Computable Checkers
    ========================================================================== -/

/-- Exact 4D integer vector. -/
structure Vec4Z where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq, Repr

/-- Exact integer halfspace `a · y ≤ b`. -/
structure HalfspaceZ where
  a : Vec4Z
  b : Int
  deriving DecidableEq, Repr

/-- Exact homogeneous rational vertex `(x0, x1, x2, x3) / w` (`w > 0`),
annotated with 4 tight-row indices `basis` and neighbor vertex indices `adj`. -/
structure HomVert where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  w  : Int
  basis : Nat × Nat × Nat × Nat
  adj : List Nat
  deriving DecidableEq, Repr

/-- Precomputed scaled `H y` coordinates `(Hx0, Hx1, Hx2, Hx3, 4*x3, w)` for fast `f₀`/`f₁` checks. -/
structure H5Vert where
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  w  : Int
  deriving DecidableEq, Repr

def HomVert.vec (v : HomVert) : Vec4Z := ⟨v.x0, v.x1, v.x2, v.x3⟩

def HomVert.toH5 (v : HomVert) : H5Vert :=
  ⟨3 * v.x0 + 2 * v.x1 + v.x2,
   -v.x0 + 2 * v.x1 + v.x2,
   -v.x0 - 2 * v.x1 + v.x2,
   -v.x0 - 2 * v.x1 - 3 * v.x2,
   4 * v.x3,
   v.w⟩

def Vec4Z.neg (v : Vec4Z) : Vec4Z := ⟨-v.x0, -v.x1, -v.x2, -v.x3⟩

def Vec4Z.isZero (v : Vec4Z) : Bool :=
  v.x0 == 0 && v.x1 == 0 && v.x2 == 0 && v.x3 == 0

def dot4Z (a b : Vec4Z) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def det3Z (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) : Int :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)

def cross3Z (u v w : Vec4Z) : Vec4Z :=
  ⟨ det3Z u.x1 u.x2 u.x3 v.x1 v.x2 v.x3 w.x1 w.x2 w.x3,
   -det3Z u.x0 u.x2 u.x3 v.x0 v.x2 v.x3 w.x0 w.x2 w.x3,
    det3Z u.x0 u.x1 u.x3 v.x0 v.x1 v.x3 w.x0 w.x1 w.x3,
   -det3Z u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2⟩

def det4Z (r0 r1 r2 r3 : Vec4Z) : Int :=
  dot4Z r0 (cross3Z r1 r2 r3)

def homDiffZ (v u : HomVert) : Vec4Z :=
  ⟨v.w * u.x0 - u.w * v.x0,
   v.w * u.x1 - u.w * v.x1,
   v.w * u.x2 - u.w * v.x2,
   v.w * u.x3 - u.w * v.x3⟩

def isPosMultipleZ (diff dir : Vec4Z) : Bool :=
  diff.x0 * dir.x1 == diff.x1 * dir.x0 &&
  diff.x0 * dir.x2 == diff.x2 * dir.x0 &&
  diff.x0 * dir.x3 == diff.x3 * dir.x0 &&
  diff.x1 * dir.x2 == diff.x2 * dir.x1 &&
  diff.x1 * dir.x3 == diff.x3 * dir.x1 &&
  diff.x2 * dir.x3 == diff.x3 * dir.x2 &&
  dot4Z diff dir > 0

def checkRayDir (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert) (dir : Vec4Z) : Bool :=
  tight.any (fun h => dot4Z h.a dir > 0) ||
  nbrs.any (fun u => isPosMultipleZ (homDiffZ v u) dir)

def checkTriple (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert)
    (h0 h1 h2 : HalfspaceZ) : Bool :=
  let g := cross3Z h0.a h1.a h2.a
  if g.isZero then true
  else checkRayDir tight v nbrs g && checkRayDir tight v nbrs g.neg

def checkTriplesWith2 (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert)
    (h0 h1 : HalfspaceZ) : List HalfspaceZ → Bool
  | [] => true
  | h2 :: r2 => checkTriple tight v nbrs h0 h1 h2 && checkTriplesWith2 tight v nbrs h0 h1 r2

def checkTriplesWith1 (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert)
    (h0 : HalfspaceZ) : List HalfspaceZ → Bool
  | [] => true
  | h1 :: r1 => checkTriplesWith2 tight v nbrs h0 h1 r1 && checkTriplesWith1 tight v nbrs h0 r1

def checkTriples (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert) :
    List HalfspaceZ → Bool
  | [] => true
  | h0 :: r0 => checkTriplesWith1 tight v nbrs h0 r0 && checkTriples tight v nbrs r0

def checkBasis (hs : List HalfspaceZ) (v : HomVert) : Bool :=
  let (i0, i1, i2, i3) := v.basis
  match hs[i0]?, hs[i1]?, hs[i2]?, hs[i3]? with
  | some h0, some h1, some h2, some h3 =>
      dot4Z h0.a v.vec == h0.b * v.w &&
      dot4Z h1.a v.vec == h1.b * v.w &&
      dot4Z h2.a v.vec == h2.b * v.w &&
      dot4Z h3.a v.vec == h3.b * v.w &&
      det4Z h0.a h1.a h2.a h3.a != 0
  | _, _, _, _ => false

def checkVertex (hs : List HalfspaceZ) (verts : List HomVert) (v : HomVert) : Bool :=
  v.w > 0 &&
  checkBasis hs v &&
  let tight := hs.filter (fun h => dot4Z h.a v.vec == h.b * v.w)
  let nbrs := v.adj.filterMap (fun idx => verts[idx]?)
  checkTriples tight v nbrs tight

/-- Full polytope completeness checker: nonemptiness, positive denominators,
4 independent tight rows at every vertex, and edge-ray completeness for every
tight-row triple. -/
def checkPolytopeCert (hs : List HalfspaceZ) (verts : List HomVert) : Bool :=
  !verts.isEmpty && verts.all (checkVertex hs verts)

def checkPairH5 (isCentral : Bool) (mNum mDen : Int) (v w : H5Vert) : Bool :=
  let d0 := if isCentral then w.w * v.h0 - v.w * w.h3 else w.w * v.h0 - v.w * w.h0
  let d1 := if isCentral then w.w * v.h1 - v.w * w.h2 else w.w * v.h1 - v.w * w.h3
  let d2 := if isCentral then w.w * v.h2 - v.w * w.h1 else w.w * v.h2 - v.w * w.h2
  let d3 := if isCentral then w.w * v.h3 - v.w * w.h0 else w.w * v.h3 - v.w * w.h1
  let d4 := w.w * v.h4 - v.w * w.h4
  let num := d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4
  let vw := v.w * w.w
  mDen * num ≤ mNum * 16 * vw * vw

def checkAllPairsH5 (isCentral : Bool) (mNum mDen : Int) : List H5Vert → Bool
  | [] => true
  | v :: rest =>
      checkPairH5 isCentral mNum mDen v v &&
      rest.all (fun w => checkPairH5 isCentral mNum mDen v w) &&
      checkAllPairsH5 isCentral mNum mDen rest

/-- Full pairwise diameter checker for `f₀` (`isCentral = true`) or `f₁` (`isCentral = false`). -/
def checkDiamCert (isCentral : Bool) (mNum mDen : Int) (verts : List HomVert) : Bool :=
  verts.all (fun v => v.w > 0) &&
  checkAllPairsH5 isCentral mNum mDen (verts.map HomVert.toH5)

/-! ==========================================================================
    PART 2: Real-Valued Embeddings & Elementary Linear-Algebra Identities
    ========================================================================== -/

noncomputable section

def Vec4Z.toReal (v : Vec4Z) : Fin 4 → ℝ
  | 0 => (v.x0 : ℝ)
  | 1 => (v.x1 : ℝ)
  | 2 => (v.x2 : ℝ)
  | 3 => (v.x3 : ℝ)

def HomVert.toReal (v : HomVert) : Fin 4 → ℝ
  | 0 => (v.x0 : ℝ) / (v.w : ℝ)
  | 1 => (v.x1 : ℝ) / (v.w : ℝ)
  | 2 => (v.x2 : ℝ) / (v.w : ℝ)
  | 3 => (v.x3 : ℝ) / (v.w : ℝ)

def det3R (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) : ℝ :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)

def cross3R (u v w : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 =>  det3R (u 1) (u 2) (u 3) (v 1) (v 2) (v 3) (w 1) (w 2) (w 3)
  | 1 => -det3R (u 0) (u 2) (u 3) (v 0) (v 2) (v 3) (w 0) (w 2) (w 3)
  | 2 =>  det3R (u 0) (u 1) (u 3) (v 0) (v 1) (v 3) (w 0) (w 1) (w 3)
  | 3 => -det3R (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) (w 0) (w 1) (w 2)

def det4R (r0 r1 r2 r3 : Fin 4 → ℝ) : ℝ :=
  dot4 r0 (cross3R r1 r2 r3)

lemma dot4Z_toReal (a b : Vec4Z) : (dot4Z a b : ℝ) = dot4 a.toReal b.toReal := by
  unfold dot4Z dot4 Vec4Z.toReal
  push_cast
  ring

lemma Vec4Z.neg_toReal (v : Vec4Z) : v.neg.toReal = -v.toReal := by
  ext i
  fin_cases i <;> simp [Vec4Z.neg, Vec4Z.toReal]

lemma cross3Z_toReal (u v w : Vec4Z) :
    (cross3Z u v w).toReal = cross3R u.toReal v.toReal w.toReal := by
  ext i
  fin_cases i <;> simp [cross3Z, cross3R, det3Z, det3R, Vec4Z.toReal]

lemma det4Z_toReal (r0 r1 r2 r3 : Vec4Z) :
    (det4Z r0 r1 r2 r3 : ℝ) = det4R r0.toReal r1.toReal r2.toReal r3.toReal := by
  unfold det4Z det4R
  rw [dot4Z_toReal, cross3Z_toReal]

lemma dot4_homVert (a : Vec4Z) (v : HomVert) (hw : 0 < v.w) :
    dot4 a.toReal v.toReal = (dot4Z a v.vec : ℝ) / (v.w : ℝ) := by
  have hwR : (v.w : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hw)
  unfold dot4 dot4Z Vec4Z.toReal HomVert.toReal HomVert.vec
  push_cast
  field_simp [hwR]

lemma homVert_tight_iff (a : Vec4Z) (b : Int) (v : HomVert) (hw : 0 < v.w) :
    dot4 a.toReal v.toReal = (b : ℝ) ↔ dot4Z a v.vec = b * v.w := by
  have hwR : (v.w : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hw)
  rw [dot4_homVert a v hw, div_eq_iff hwR]
  exact_mod_cast Iff.rfl

/-- Cramer's rule identity in `ℝ⁴`: if `d` is orthogonal to `r0, r1, r2, r3` and
`det4R r0 r1 r2 r3 ≠ 0`, then `d = 0`. -/
lemma eq_zero_of_det4R_ne_zero (r0 r1 r2 r3 d : Fin 4 → ℝ)
    (hdet : det4R r0 r1 r2 r3 ≠ 0)
    (h0 : dot4 r0 d = 0) (h1 : dot4 r1 d = 0)
    (h2 : dot4 r2 d = 0) (h3 : dot4 r3 d = 0) : d = 0 := by
  have hcramer : ∀ j : Fin 4,
      det4R r0 r1 r2 r3 * d j =
      cross3R r1 r2 r3 j * dot4 r0 d -
      cross3R r0 r2 r3 j * dot4 r1 d +
      cross3R r0 r1 r3 j * dot4 r2 d -
      cross3R r0 r1 r2 j * dot4 r3 d := by
    intro j
    match j with
    | 0 | 1 | 2 | 3 => unfold det4R cross3R det3R dot4; ring
  ext j
  have hj := hcramer j
  rw [h0, h1, h2, h3] at hj
  simp only [mul_zero, sub_zero, add_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_left hdet

/-- Proportionality identity: if `d` is orthogonal to `u, v, w` in `ℝ⁴`, then
`cross3R u v w` is parallel to `d`. -/
lemma cross3R_parallel_of_orth (u v w d : Fin 4 → ℝ)
    (hu : dot4 u d = 0) (hv : dot4 v d = 0) (hw : dot4 w d = 0) (j k : Fin 4) :
    cross3R u v w j * d k = cross3R u v w k * d j := by
  have h01 : cross3R u v w 0 * d 1 - cross3R u v w 1 * d 0 =
      (v 2 * w 3 - v 3 * w 2) * dot4 u d -
      (u 2 * w 3 - u 3 * w 2) * dot4 v d +
      (u 2 * v 3 - u 3 * v 2) * dot4 w d := by
    unfold cross3R det3R dot4; ring
  have h02 : cross3R u v w 0 * d 2 - cross3R u v w 2 * d 0 =
      -(v 1 * w 3 - v 3 * w 1) * dot4 u d +
      (u 1 * w 3 - u 3 * w 1) * dot4 v d -
      (u 1 * v 3 - u 3 * v 1) * dot4 w d := by
    unfold cross3R det3R dot4; ring
  have h03 : cross3R u v w 0 * d 3 - cross3R u v w 3 * d 0 =
      (v 1 * w 2 - v 2 * w 1) * dot4 u d -
      (u 1 * w 2 - u 2 * w 1) * dot4 v d +
      (u 1 * v 2 - u 2 * v 1) * dot4 w d := by
    unfold cross3R det3R dot4; ring
  have h12 : cross3R u v w 1 * d 2 - cross3R u v w 2 * d 1 =
      (v 0 * w 3 - v 3 * w 0) * dot4 u d -
      (u 0 * w 3 - u 3 * w 0) * dot4 v d +
      (u 0 * v 3 - u 3 * v 0) * dot4 w d := by
    unfold cross3R det3R dot4; ring
  have h13 : cross3R u v w 1 * d 3 - cross3R u v w 3 * d 1 =
      -(v 0 * w 2 - v 2 * w 0) * dot4 u d +
      (u 0 * w 2 - u 2 * w 0) * dot4 v d -
      (u 0 * v 2 - u 2 * v 0) * dot4 w d := by
    unfold cross3R det3R dot4; ring
  have h23 : cross3R u v w 2 * d 3 - cross3R u v w 3 * d 2 =
      (v 0 * w 1 - v 1 * w 0) * dot4 u d -
      (u 0 * w 1 - u 1 * w 0) * dot4 v d +
      (u 0 * v 1 - u 1 * v 0) * dot4 w d := by
    unfold cross3R det3R dot4; ring
  rw [hu, hv, hw] at h01 h02 h03 h12 h13 h23
  match j, k with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
  | 0, 1 | 1, 0 => linarith [h01]
  | 0, 2 | 2, 0 => linarith [h02]
  | 0, 3 | 3, 0 => linarith [h03]
  | 1, 2 | 2, 1 => linarith [h12]
  | 1, 3 | 3, 1 => linarith [h13]
  | 2, 3 | 3, 2 => linarith [h23]

/-- Three linearly independent vectors in `ℝ⁴` have nonzero generalized cross product `cross3R`. -/
lemma cross3R_ne_zero_of_linearIndependent (r : Fin 3 → Fin 4 → ℝ)
    (hli : LinearIndependent ℝ r) : cross3R (r 0) (r 1) (r 2) ≠ 0 := by
  intro hzero
  set u := r 0
  set v := r 1
  set w := r 2
  have hz0 : cross3R u v w 0 = 0 := congr_fun hzero 0
  have hz1 : cross3R u v w 1 = 0 := congr_fun hzero 1
  have hz2 : cross3R u v w 2 = 0 := congr_fun hzero 2
  have hz3 : cross3R u v w 3 = 0 := congr_fun hzero 3
  -- Helper: a nontrivial linear relation `a • u + b • v + c • w = 0` contradicts `hli`.
  have contra : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      (∀ s : Fin 4, a * u s + b * v s + c * w s = 0) → False := by
    intro a b c hne hrel
    let g : Fin 3 → ℝ := ![a, b, c]
    have hsum : ∑ i : Fin 3, g i • r i = 0 := by
      ext s
      simp only [Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hrel s
    have hg0 := Fintype.linearIndependent_iff.mp hli g hsum
    have ha : a = 0 := by simpa [g] using hg0 0
    have hb : b = 0 := by simpa [g] using hg0 1
    have hc : c = 0 := by simpa [g] using hg0 2
    rcases hne with h | h | h
    · exact h ha
    · exact h hb
    · exact h hc
  -- Helper: if a 2×2 minor `u p * v q - u q * v p ≠ 0`, cofactor expansion gives a relation with c ≠ 0.
  have minor_contra : ∀ p q : Fin 4, u p * v q - u q * v p ≠ 0 → False := by
    intro p q hpq
    apply contra (v p * w q - v q * w p) (-(u p * w q - u q * w p)) (u p * v q - u q * v p)
      (Or.inr (Or.inr hpq))
    intro s
    unfold cross3R det3R at hz0 hz1 hz2 hz3
    match p, q, s with
    | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ => ring
    | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 => ring
    | 0, 1, 2 | 1, 0, 2 | 0, 2, 1 | 2, 0, 1 | 1, 2, 0 | 2, 1, 0 => linarith [hz3]
    | 0, 1, 3 | 1, 0, 3 | 0, 3, 1 | 3, 0, 1 | 1, 3, 0 | 3, 1, 0 => linarith [hz2]
    | 0, 2, 0 | 0, 2, 2 | 2, 0, 0 | 2, 0, 2 => ring
    | 0, 2, 3 | 2, 0, 3 | 0, 3, 2 | 3, 0, 2 | 2, 3, 0 | 3, 2, 0 => linarith [hz1]
    | 0, 3, 0 | 0, 3, 3 | 3, 0, 0 | 3, 0, 3 => ring
    | 1, 2, 1 | 1, 2, 2 | 2, 1, 1 | 2, 1, 2 => ring
    | 1, 2, 3 | 2, 1, 3 | 1, 3, 2 | 3, 1, 2 | 2, 3, 1 | 3, 2, 1 => linarith [hz0]
    | 1, 3, 1 | 1, 3, 3 | 3, 1, 1 | 3, 1, 3 => ring
    | 2, 3, 2 | 2, 3, 3 | 3, 2, 2 | 3, 2, 3 => ring
  -- So all 2×2 minors of `[u; v]` vanish.
  have hm : ∀ p q : Fin 4, u p * v q - u q * v p = 0 := by
    intro p q
    by_contra hne
    exact minor_contra p q hne
  -- Either `u = 0` or some `u p ≠ 0`, giving a linear relation between `u` and `v`.
  by_cases hu0 : ∀ p : Fin 4, u p = 0
  · exact contra 1 0 0 (Or.inl one_ne_zero) (fun s => by simp [hu0 s])
  · push Not at hu0
    obtain ⟨p, hp⟩ := hu0
    exact contra (v p) (-u p) 0 (Or.inr (Or.inl (neg_ne_zero.mpr hp)))
      (fun s => by linarith [hm p s])

lemma cross3Z_swap01 (u v w : Vec4Z) : cross3Z v u w = (cross3Z u v w).neg := by
  unfold cross3Z det3Z Vec4Z.neg
  congr 1 <;> ring

lemma cross3Z_swap12 (u v w : Vec4Z) : cross3Z u w v = (cross3Z u v w).neg := by
  unfold cross3Z det3Z Vec4Z.neg
  congr 1 <;> ring

lemma Vec4Z.neg_neg (v : Vec4Z) : v.neg.neg = v := by
  cases v; simp [Vec4Z.neg]

lemma Vec4Z.isZero_iff (v : Vec4Z) : v.isZero = true ↔ v.toReal = 0 := by
  cases v with
  | mk x0 x1 x2 x3 =>
    simp only [Vec4Z.isZero, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      ext i; fin_cases i <;> simp [Vec4Z.toReal]
    · intro h
      have h0 : (x0 : ℝ) = 0 := congr_fun h 0
      have h1 : (x1 : ℝ) = 0 := congr_fun h 1
      have h2 : (x2 : ℝ) = 0 := congr_fun h 2
      have h3 : (x3 : ℝ) = 0 := congr_fun h 3
      exact ⟨⟨⟨by exact_mod_cast h0, by exact_mod_cast h1⟩, by exact_mod_cast h2⟩,
        by exact_mod_cast h3⟩

lemma isPosMultipleZ_sound (v u : HomVert) (dir : Vec4Z)
    (hv : 0 < v.w) (hu : 0 < u.w)
    (hpm : isPosMultipleZ (homDiffZ v u) dir = true) :
    ∃ t : ℝ, 0 < t ∧ u.toReal = v.toReal + t • dir.toReal := by
  set diff := homDiffZ v u
  simp only [isPosMultipleZ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpm
  rcases hpm with ⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hdotZ⟩
  have hcross : ∀ j k : Fin 4, diff.toReal j * dir.toReal k = diff.toReal k * dir.toReal j := by
    intro j k
    have h01R : (diff.x0 : ℝ) * dir.x1 = diff.x1 * dir.x0 := by exact_mod_cast h01
    have h02R : (diff.x0 : ℝ) * dir.x2 = diff.x2 * dir.x0 := by exact_mod_cast h02
    have h03R : (diff.x0 : ℝ) * dir.x3 = diff.x3 * dir.x0 := by exact_mod_cast h03
    have h12R : (diff.x1 : ℝ) * dir.x2 = diff.x2 * dir.x1 := by exact_mod_cast h12
    have h13R : (diff.x1 : ℝ) * dir.x3 = diff.x3 * dir.x1 := by exact_mod_cast h13
    have h23R : (diff.x2 : ℝ) * dir.x3 = diff.x3 * dir.x2 := by exact_mod_cast h23
    fin_cases j <;> fin_cases k <;> simp [Vec4Z.toReal] <;> linarith
  have hdotR : 0 < dot4 diff.toReal dir.toReal := by
    rw [← dot4Z_toReal]
    exact_mod_cast hdotZ
  have hdir_ne : dir.toReal ≠ 0 := by
    intro h0
    rw [h0, dot4_zero_right] at hdotR
    exact lt_irrefl 0 hdotR
  have hex_k : ∃ k : Fin 4, dir.toReal k ≠ 0 := by
    by_contra h
    push Not at h
    exact hdir_ne (funext h)
  obtain ⟨k, hk⟩ := hex_k
  let s : ℝ := diff.toReal k / dir.toReal k
  have hdiff_eq : diff.toReal = s • dir.toReal := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, s]
    have hc := hcross j k
    field_simp [hk]
    linarith
  have hs_pos : 0 < s := by
    have hnorm_pos : 0 < normSq4 dir.toReal := by
      have hge : 0 < dir.toReal k * dir.toReal k := mul_self_pos.mpr hk
      have h0 : 0 ≤ dir.toReal 0 * dir.toReal 0 := mul_self_nonneg _
      have h1 : 0 ≤ dir.toReal 1 * dir.toReal 1 := mul_self_nonneg _
      have h2 : 0 ≤ dir.toReal 2 * dir.toReal 2 := mul_self_nonneg _
      have h3 : 0 ≤ dir.toReal 3 * dir.toReal 3 := mul_self_nonneg _
      unfold normSq4 dot4
      match k with
      | 0 | 1 | 2 | 3 => linarith
    rw [hdiff_eq, dot4_smul_left] at hdotR
    have : 0 < s * normSq4 dir.toReal := hdotR
    nlinarith
  have hvw_pos : (0 : ℝ) < (v.w : ℝ) * (u.w : ℝ) := by
    have hvR : (0 : ℝ) < (v.w : ℝ) := by exact_mod_cast hv
    have huR : (0 : ℝ) < (u.w : ℝ) := by exact_mod_cast hu
    exact mul_pos hvR huR
  refine ⟨s / ((v.w : ℝ) * (u.w : ℝ)), div_pos hs_pos hvw_pos, ?_⟩
  have hvR : (v.w : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hv)
  have huR : (u.w : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  ext j
  have hj := congr_fun hdiff_eq j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;>
    (simp only [HomVert.toReal, diff, homDiffZ, Vec4Z.toReal] at hj ⊢;
     push_cast at hj;
     field_simp [hvR, huR];
     linarith)

/-! ==========================================================================
    PART 3: Soundness of `checkPolytopeCert` and `checkDiamCert`
    ========================================================================== -/

/-- Ordered triple predicate matching `checkTriples`. -/
def OrderedTriple {α : Type*} : List α → α → α → α → Prop
  | [], _, _, _ => False
  | a :: rest, x, y, z =>
      (a = x ∧ ∃ l1 l2 l3, rest = l1 ++ y :: l2 ++ z :: l3) ∨ OrderedTriple rest x y z

lemma orderedTriple_mem2 {α : Type*} {L : List α} {x y : α}
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    (∃ l1 l2 l3, L = l1 ++ x :: l2 ++ y :: l3) ∨
    (∃ l1 l2 l3, L = l1 ++ y :: l2 ++ x :: l3) := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · exact absurd rfl hxy
      · obtain ⟨l2, l3, rfl⟩ := List.append_of_mem hy'
        exact Or.inl ⟨[], l2, l3, by simp⟩
    · rcases hy with rfl | hy'
      · obtain ⟨l2, l3, rfl⟩ := List.append_of_mem hx'
        exact Or.inr ⟨[], l2, l3, by simp⟩
      · rcases ih hx' hy' with ⟨l1, l2, l3, rfl⟩ | ⟨l1, l2, l3, rfl⟩
        · exact Or.inl ⟨a :: l1, l2, l3, by simp⟩
        · exact Or.inr ⟨a :: l1, l2, l3, by simp⟩

lemma list_triple_perm {α : Type*} {L : List α} {x y z : α}
    (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    OrderedTriple L x y z ∨ OrderedTriple L x z y ∨
    OrderedTriple L y x z ∨ OrderedTriple L y z x ∨
    OrderedTriple L z x y ∨ OrderedTriple L z y x := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx hy hz
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · exact absurd rfl hxy
      · rcases hz with rfl | hz'
        · exact absurd rfl hxz
        · rcases orderedTriple_mem2 hy' hz' hyz with h | h
          · exact Or.inl (Or.inl ⟨rfl, h⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨rfl, h⟩))
    · rcases hy with rfl | hy'
      · rcases hz with rfl | hz'
        · exact absurd rfl hyz
        · rcases orderedTriple_mem2 hx' hz' hxz with h | h
          · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, h⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, h⟩))))
      · rcases hz with rfl | hz'
        · rcases orderedTriple_mem2 hx' hy' hxy with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, h⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))))
        · rcases ih hx' hy' hz' with h | h | h | h | h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

lemma checkTriplesWith2_sound (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert)
    (h0 h1 : HalfspaceZ) (L : List HalfspaceZ)
    (hchk : checkTriplesWith2 tight v nbrs h0 h1 L = true)
    {h2 : HalfspaceZ} (hm : h2 ∈ L) :
    checkTriple tight v nbrs h0 h1 h2 = true := by
  induction L with
  | nil => simp at hm
  | cons a rest ih =>
    simp only [checkTriplesWith2, Bool.and_eq_true] at hchk
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hchk.1
    · exact ih hchk.2 hm'

lemma checkTriplesWith1_sound (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert)
    (h0 : HalfspaceZ) (L : List HalfspaceZ)
    (hchk : checkTriplesWith1 tight v nbrs h0 L = true)
    {h1 h2 : HalfspaceZ} (hord : ∃ l1 l2 l3, L = l1 ++ h1 :: l2 ++ h2 :: l3) :
    checkTriple tight v nbrs h0 h1 h2 = true := by
  rcases hord with ⟨l1, l2, l3, rfl⟩
  induction l1 with
  | nil =>
    rw [List.nil_append, List.cons_append] at hchk
    simp only [checkTriplesWith1, Bool.and_eq_true] at hchk
    exact checkTriplesWith2_sound tight v nbrs h0 h1 (l2 ++ h2 :: l3) hchk.1
      (by simp)
  | cons a rest ih =>
    simp only [List.cons_append] at hchk
    simp only [checkTriplesWith1, Bool.and_eq_true] at hchk
    exact ih hchk.2

lemma checkTriples_sound (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert)
    (L : List HalfspaceZ) (hchk : checkTriples tight v nbrs L = true)
    {h0 h1 h2 : HalfspaceZ} (hord : OrderedTriple L h0 h1 h2) :
    checkTriple tight v nbrs h0 h1 h2 = true := by
  induction L with
  | nil => exact False.elim hord
  | cons a rest ih =>
    simp only [checkTriples, Bool.and_eq_true] at hchk
    rcases hord with ⟨rfl, hrest⟩ | htail
    · exact checkTriplesWith1_sound tight v nbrs a rest hchk.1 hrest
    · exact ih hchk.2 htail

lemma checkTriple_perm_invariant (tight : List HalfspaceZ) (v : HomVert) (nbrs : List HomVert)
    (h0 h1 h2 : HalfspaceZ) :
    (checkTriple tight v nbrs h0 h1 h2 = true → checkTriple tight v nbrs h1 h0 h2 = true) ∧
    (checkTriple tight v nbrs h0 h1 h2 = true → checkTriple tight v nbrs h0 h2 h1 = true) := by
  have hneg_zero : ∀ g : Vec4Z, g.neg.isZero = g.isZero := fun g =>
    Bool.eq_iff_iff.mpr (by rw [Vec4Z.isZero_iff, Vec4Z.isZero_iff, Vec4Z.neg_toReal, neg_eq_zero])
  constructor
  · intro h
    unfold checkTriple at h ⊢
    dsimp only at h ⊢
    rw [cross3Z_swap01, hneg_zero, Vec4Z.neg_neg]
    split_ifs at h ⊢ with hz
    · rfl
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.2, h.1⟩
  · intro h
    unfold checkTriple at h ⊢
    dsimp only at h ⊢
    rw [cross3Z_swap12, hneg_zero, Vec4Z.neg_neg]
    split_ifs at h ⊢ with hz
    · rfl
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.2, h.1⟩

/-- The `Finset (Fin 4 → ℝ)` of vertices represented by `verts : List HomVert`. -/
def vertsFinset (verts : List HomVert) : Finset (Fin 4 → ℝ) :=
  (verts.map HomVert.toReal).toFinset

/-- Soundness of `checkPolytopeCert`: proves `V.Nonempty`, `hPointed`, and `hEdges`
for the real halfspace system `(hs[i].a.toReal, hs[i].b)`. -/
theorem checkPolytopeCert_sound (hs : List HalfspaceZ) (verts : List HomVert)
    (hchk : checkPolytopeCert hs verts = true) :
    (vertsFinset verts).Nonempty ∧
    (∀ v ∈ vertsFinset verts, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin hs.length, dot4 (hs[i].a.toReal) v = (hs[i].b : ℝ) →
        dot4 (hs[i].a.toReal) d = 0) → d = 0) ∧
    (∀ v ∈ vertsFinset verts, ∀ d : Fin 4 → ℝ,
      IsEdgeRay (fun i : Fin hs.length => hs[i].a.toReal) (fun i : Fin hs.length => (hs[i].b : ℝ)) v d →
      ∃ w ∈ vertsFinset verts, ∃ t : ℝ, 0 < t ∧ w = v + t • d) := by
  simp only [checkPolytopeCert, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hchk
  rcases hchk with ⟨hne, hall⟩
  have hw_pos_all : ∀ v ∈ verts, 0 < v.w := by
    intro v hv
    have hcv := hall v hv
    simp only [checkVertex, Bool.and_eq_true, decide_eq_true_eq] at hcv
    exact hcv.1.1
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Nonempty
    rcases List.exists_mem_of_ne_nil verts hne with ⟨v, hv⟩
    exact ⟨v.toReal, List.mem_toFinset.mpr (List.mem_map_of_mem hv)⟩
  · -- 2. Pointedness
    intro vR hvR d hd
    have hv_mem := List.mem_toFinset.mp hvR
    rcases List.mem_map.mp hv_mem with ⟨v, hv, rfl⟩
    have hcv := hall v hv
    simp only [checkVertex, Bool.and_eq_true, decide_eq_true_eq] at hcv
    have hvw : 0 < v.w := hcv.1.1
    have hbas := hcv.1.2
    unfold checkBasis at hbas
    rcases hvb : v.basis with ⟨i0, i1, i2, i3⟩
    rw [hvb] at hbas
    cases hi0 : hs[i0]? with
    | none => simp [hi0] at hbas
    | some h0 =>
      cases hi1 : hs[i1]? with
      | none => simp [hi0, hi1] at hbas
      | some h1 =>
        cases hi2 : hs[i2]? with
        | none => simp [hi0, hi1, hi2] at hbas
        | some h2 =>
          cases hi3 : hs[i3]? with
          | none => simp [hi0, hi1, hi2, hi3] at hbas
          | some h3 =>
            simp only [hi0, hi1, hi2, hi3, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbas
            rcases hbas with ⟨⟨⟨⟨ht0, ht1⟩, ht2⟩, ht3⟩, hdet⟩
            have hlt0 : i0 < hs.length := (List.getElem?_eq_some_iff.mp hi0).1
            have hlt1 : i1 < hs.length := (List.getElem?_eq_some_iff.mp hi1).1
            have hlt2 : i2 < hs.length := (List.getElem?_eq_some_iff.mp hi2).1
            have hlt3 : i3 < hs.length := (List.getElem?_eq_some_iff.mp hi3).1
            have heq0 : hs[i0] = h0 := (List.getElem?_eq_some_iff.mp hi0).2
            have heq1 : hs[i1] = h1 := (List.getElem?_eq_some_iff.mp hi1).2
            have heq2 : hs[i2] = h2 := (List.getElem?_eq_some_iff.mp hi2).2
            have heq3 : hs[i3] = h3 := (List.getElem?_eq_some_iff.mp hi3).2
            have hd0 : dot4 h0.a.toReal d = 0 := by
              have := hd ⟨i0, hlt0⟩ (by simpa [heq0] using (homVert_tight_iff h0.a h0.b v hvw).mpr ht0)
              simpa [heq0] using this
            have hd1 : dot4 h1.a.toReal d = 0 := by
              have := hd ⟨i1, hlt1⟩ (by simpa [heq1] using (homVert_tight_iff h1.a h1.b v hvw).mpr ht1)
              simpa [heq1] using this
            have hd2 : dot4 h2.a.toReal d = 0 := by
              have := hd ⟨i2, hlt2⟩ (by simpa [heq2] using (homVert_tight_iff h2.a h2.b v hvw).mpr ht2)
              simpa [heq2] using this
            have hd3 : dot4 h3.a.toReal d = 0 := by
              have := hd ⟨i3, hlt3⟩ (by simpa [heq3] using (homVert_tight_iff h3.a h3.b v hvw).mpr ht3)
              simpa [heq3] using this
            have hdetR : det4R h0.a.toReal h1.a.toReal h2.a.toReal h3.a.toReal ≠ 0 := by
              rw [← det4Z_toReal]
              exact_mod_cast hdet
            exact eq_zero_of_det4R_ne_zero h0.a.toReal h1.a.toReal h2.a.toReal h3.a.toReal d
              hdetR hd0 hd1 hd2 hd3
  · -- 3. Edge-ray completeness
    intro vR hvR d hedge
    have hv_mem := List.mem_toFinset.mp hvR
    rcases List.mem_map.mp hv_mem with ⟨v, hv, rfl⟩
    have hcv := hall v hv
    simp only [checkVertex, Bool.and_eq_true, decide_eq_true_eq] at hcv
    have hvw : 0 < v.w := hcv.1.1
    set tight := hs.filter (fun h => dot4Z h.a v.vec == h.b * v.w)
    set nbrs := v.adj.filterMap (fun idx => verts[idx]?)
    have htri : checkTriples tight v nbrs tight = true := hcv.2
    rcases hedge with ⟨hd_ne, hd_cone, idx, hidx_tight, hidx_orth, hidx_li⟩
    set h0 := hs[idx 0]
    set h1 := hs[idx 1]
    set h2 := hs[idx 2]
    -- All three are in `tight`
    have hmem_tight : ∀ k : Fin 3, hs[idx k] ∈ tight := by
      intro k
      refine List.mem_filter.mpr ⟨List.getElem_mem (idx k).isLt, ?_⟩
      simp only [beq_iff_eq]
      exact (homVert_tight_iff hs[idx k].a hs[idx k].b v hvw).mp (hidx_tight k)
    -- Linear independence implies h0, h1, h2 are pairwise distinct
    have hne_pair : ∀ a b : Fin 3, a ≠ b → hs[idx a] ≠ hs[idx b] := by
      intro a b hab heq
      have hvec : hs[idx a].a.toReal = hs[idx b].a.toReal := by rw [heq]
      exact hab (hidx_li.injective hvec)
    have h01 : h0 ≠ h1 := hne_pair 0 1 (by decide)
    have h02 : h0 ≠ h2 := hne_pair 0 2 (by decide)
    have h12 : h1 ≠ h2 := hne_pair 1 2 (by decide)
    -- Some permutation of (h0, h1, h2) is an OrderedTriple of `tight`
    have hchk_triple : checkTriple tight v nbrs h0 h1 h2 = true := by
      have hp01 := fun a b c => (checkTriple_perm_invariant tight v nbrs a b c).1
      have hp12 := fun a b c => (checkTriple_perm_invariant tight v nbrs a b c).2
      rcases list_triple_perm (hmem_tight 0) (hmem_tight 1) (hmem_tight 2) h01 h02 h12 with
        h | h | h | h | h | h
      · exact checkTriples_sound tight v nbrs tight htri h
      · exact hp12 h0 h2 h1 (checkTriples_sound tight v nbrs tight htri h)
      · exact hp01 h1 h0 h2 (checkTriples_sound tight v nbrs tight htri h)
      · exact hp01 h1 h0 h2 (hp12 h1 h2 h0 (checkTriples_sound tight v nbrs tight htri h))
      · exact hp12 h0 h2 h1 (hp01 h2 h0 h1 (checkTriples_sound tight v nbrs tight htri h))
      · exact hp01 h1 h0 h2 (hp12 h1 h2 h0 (hp01 h2 h1 h0 (checkTriples_sound tight v nbrs tight htri h)))
    -- cross3Z h0.a h1.a h2.a is nonzero
    set g := cross3Z h0.a h1.a h2.a
    have hg_neR : g.toReal ≠ 0 := by
      rw [cross3Z_toReal]
      exact cross3R_ne_zero_of_linearIndependent (fun k => hs[idx k].a.toReal) hidx_li
    have hg_not_zero : g.isZero = false := by
      cases hgz : g.isZero with
      | false => rfl
      | true => exact absurd ((Vec4Z.isZero_iff g).mp hgz) hg_neR
    have hchk_both : checkRayDir tight v nbrs g = true ∧ checkRayDir tight v nbrs g.neg = true := by
      unfold checkTriple at hchk_triple
      dsimp only at hchk_triple
      change (if g.isZero then true else checkRayDir tight v nbrs g && checkRayDir tight v nbrs g.neg) = true at hchk_triple
      rw [hg_not_zero] at hchk_triple
      simpa using hchk_triple
    -- Since d is orthogonal to h0, h1, h2, d is a nonzero scalar multiple of g.toReal
    have hex_j : ∃ j : Fin 4, g.toReal j ≠ 0 := by
      by_contra h; push Not at h; exact hg_neR (funext h)
    obtain ⟨j, hj⟩ := hex_j
    let lam : ℝ := d j / g.toReal j
    have hd_eq : d = lam • g.toReal := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, lam]
      have hpar := cross3R_parallel_of_orth h0.a.toReal h1.a.toReal h2.a.toReal d
        (hidx_orth 0) (hidx_orth 1) (hidx_orth 2) j k
      rw [← cross3Z_toReal] at hpar
      field_simp [hj]
      linarith
    have hlam_ne : lam ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hd_eq
      exact hd_ne hd_eq
    -- Helper: if `dir` satisfies `d = μ • dir.toReal` with `μ > 0` and `checkRayDir ... dir = true`,
    -- then we find `w ∈ vertsFinset verts` and `t > 0` with `w = v + t • d`.
    have finish_dir : ∀ (dir : Vec4Z) (μ : ℝ), 0 < μ → d = μ • dir.toReal →
        checkRayDir tight v nbrs dir = true →
        ∃ w ∈ vertsFinset verts, ∃ t : ℝ, 0 < t ∧ w = v.toReal + t • d := by
      intro dir μ hμ hd_dir hray
      simp only [checkRayDir, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hray
      rcases hray with ⟨h, hh_tight, hpos⟩ | ⟨u, hu_nbr, hpm⟩
      · -- Contradiction: `h ∈ tight` has `dot4 h.a dir > 0`, so `dot4 h.a d > 0`
        have hh_flt := List.mem_filter.mp hh_tight
        obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hh_flt.1
        have htight_i : dot4 hs[i].a.toReal v.toReal = (hs[i].b : ℝ) :=
          (homVert_tight_iff hs[i].a hs[i].b v hvw).mpr (beq_iff_eq.mp hh_flt.2)
        have hle : dot4 hs[i].a.toReal d ≤ 0 := hd_cone ⟨i, hi_lt⟩ htight_i
        have hposR : 0 < dot4 hs[i].a.toReal dir.toReal := by
          rw [← dot4Z_toReal]; exact_mod_cast hpos
        rw [hd_dir, dot4_smul_right] at hle
        linarith [mul_pos hμ hposR]
      · -- Neighbor vertex `u ∈ nbrs ⊆ verts`!
        have hu_verts : u ∈ verts := by
          rcases List.mem_filterMap.mp hu_nbr with ⟨idx_u, _, hget⟩
          exact List.mem_of_getElem? hget
        have huw : 0 < u.w := hw_pos_all u hu_verts
        obtain ⟨t0, ht0_pos, hu_eq⟩ := isPosMultipleZ_sound v u dir hvw huw hpm
        refine ⟨u.toReal, List.mem_toFinset.mpr (List.mem_map_of_mem hu_verts),
          t0 / μ, div_pos ht0_pos hμ, ?_⟩
        rw [hu_eq, hd_dir, smul_smul, div_mul_cancel₀ _ (ne_of_gt hμ)]
    rcases lt_or_gt_of_ne hlam_ne with hlt | hgt
    · exact finish_dir g.neg (-lam) (neg_pos.mpr hlt)
        (by rw [hd_eq, Vec4Z.neg_toReal, smul_neg, neg_smul, neg_neg]) hchk_both.2
    · exact finish_dir g lam hgt hd_eq hchk_both.1

/-- Algebraic identity relating `checkPairH5` to `f0` / `f1`. -/
lemma checkPairH5_sound (isCentral : Bool) (mNum mDen : Int) (hmDen : 0 < mDen)
    (v w : HomVert) (hv : 0 < v.w) (hw : 0 < w.w)
    (hchk : checkPairH5 isCentral mNum mDen v.toH5 w.toH5 = true) :
    (if isCentral then f0 v.toReal w.toReal else f1 v.toReal w.toReal) ≤
      (mNum : ℝ) / (mDen : ℝ) := by
  have hmDenR : (0 : ℝ) < (mDen : ℝ) := by exact_mod_cast hmDen
  have hvR : (0 : ℝ) < (v.w : ℝ) := by exact_mod_cast hv
  have hwR : (0 : ℝ) < (w.w : ℝ) := by exact_mod_cast hw
  have hden_pos : (0 : ℝ) < 16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ)) := by positivity
  cases isCentral with
  | true =>
    simp only [checkPairH5, ↓reduceIte, decide_eq_true_eq] at hchk
    simp only [↓reduceIte]
    have hchkR : (mDen : ℝ) * ((((w.w * v.toH5.h0 - v.w * w.toH5.h3 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h1 - v.w * w.toH5.h2 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h2 - v.w * w.toH5.h1 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h3 - v.w * w.toH5.h0 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h4 - v.w * w.toH5.h4 : Int) : ℝ) ^ 2)) ≤
        (mNum : ℝ) * 16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ)) := by
      have h1 : ((mDen * ((w.toH5.w * v.toH5.h0 - v.toH5.w * w.toH5.h3) *
            (w.toH5.w * v.toH5.h0 - v.toH5.w * w.toH5.h3) +
          (w.toH5.w * v.toH5.h1 - v.toH5.w * w.toH5.h2) *
            (w.toH5.w * v.toH5.h1 - v.toH5.w * w.toH5.h2) +
          (w.toH5.w * v.toH5.h2 - v.toH5.w * w.toH5.h1) *
            (w.toH5.w * v.toH5.h2 - v.toH5.w * w.toH5.h1) +
          (w.toH5.w * v.toH5.h3 - v.toH5.w * w.toH5.h0) *
            (w.toH5.w * v.toH5.h3 - v.toH5.w * w.toH5.h0) +
          (w.toH5.w * v.toH5.h4 - v.toH5.w * w.toH5.h4) *
            (w.toH5.w * v.toH5.h4 - v.toH5.w * w.toH5.h4)) : Int) : ℝ) ≤
          ((mNum * 16 * (v.toH5.w * w.toH5.w) * (v.toH5.w * w.toH5.w) : Int) : ℝ) := by
        exact_mod_cast hchk
      simp only [HomVert.toH5] at h1 ⊢
      push_cast at h1 ⊢
      linarith
    have hf : 16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ)) * f0 v.toReal w.toReal =
        (((w.w * v.toH5.h0 - v.w * w.toH5.h3 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h1 - v.w * w.toH5.h2 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h2 - v.w * w.toH5.h1 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h3 - v.w * w.toH5.h0 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h4 - v.w * w.toH5.h4 : Int) : ℝ) ^ 2) := by
      rw [f0_eq_distSq4]
      unfold distSq4 gapToHoriz Hx sigma0 HomVert.toReal HomVert.toH5
      push_cast
      field_simp [ne_of_gt hvR, ne_of_gt hwR]
      ring
    rw [le_div_iff₀ hmDenR]
    have hmul : (mDen : ℝ) * (16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ)) *
        f0 v.toReal w.toReal) ≤
        (mNum : ℝ) * (16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ))) := by
      rw [hf]; linarith
    nlinarith
  | false =>
    simp only [checkPairH5, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hchkR : (mDen : ℝ) * ((((w.w * v.toH5.h0 - v.w * w.toH5.h0 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h1 - v.w * w.toH5.h3 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h2 - v.w * w.toH5.h2 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h3 - v.w * w.toH5.h1 : Int) : ℝ) ^ 2 +
        ((w.w * v.toH5.h4 - v.w * w.toH5.h4 : Int) : ℝ) ^ 2)) ≤
        (mNum : ℝ) * 16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ)) := by
      have h1 : ((mDen * ((w.toH5.w * v.toH5.h0 - v.toH5.w * w.toH5.h0) *
            (w.toH5.w * v.toH5.h0 - v.toH5.w * w.toH5.h0) +
          (w.toH5.w * v.toH5.h1 - v.toH5.w * w.toH5.h3) *
            (w.toH5.w * v.toH5.h1 - v.toH5.w * w.toH5.h3) +
          (w.toH5.w * v.toH5.h2 - v.toH5.w * w.toH5.h2) *
            (w.toH5.w * v.toH5.h2 - v.toH5.w * w.toH5.h2) +
          (w.toH5.w * v.toH5.h3 - v.toH5.w * w.toH5.h1) *
            (w.toH5.w * v.toH5.h3 - v.toH5.w * w.toH5.h1) +
          (w.toH5.w * v.toH5.h4 - v.toH5.w * w.toH5.h4) *
            (w.toH5.w * v.toH5.h4 - v.toH5.w * w.toH5.h4)) : Int) : ℝ) ≤
          ((mNum * 16 * (v.toH5.w * w.toH5.w) * (v.toH5.w * w.toH5.w) : Int) : ℝ) := by
        exact_mod_cast hchk
      simp only [HomVert.toH5] at h1 ⊢
      push_cast at h1 ⊢
      linarith
    have hf : 16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ)) * f1 v.toReal w.toReal =
        (((w.w * v.toH5.h0 - v.w * w.toH5.h0 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h1 - v.w * w.toH5.h3 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h2 - v.w * w.toH5.h2 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h3 - v.w * w.toH5.h1 : Int) : ℝ) ^ 2 +
         ((w.w * v.toH5.h4 - v.w * w.toH5.h4 : Int) : ℝ) ^ 2) := by
      rw [f1_eq_distSq4]
      unfold distSq4 gapToHoriz Hx sigma1 HomVert.toReal HomVert.toH5
      push_cast
      field_simp [ne_of_gt hvR, ne_of_gt hwR]
      ring
    rw [le_div_iff₀ hmDenR]
    have hmul : (mDen : ℝ) * (16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ)) *
        f1 v.toReal w.toReal) ≤
        (mNum : ℝ) * (16 * ((v.w : ℝ) * (w.w : ℝ)) * ((v.w : ℝ) * (w.w : ℝ))) := by
      rw [hf]; linarith
    nlinarith

lemma checkPairH5_symm (isCentral : Bool) (mNum mDen : Int) (v w : H5Vert) :
    checkPairH5 isCentral mNum mDen v w = checkPairH5 isCentral mNum mDen w v := by
  have hR : mNum * 16 * (v.w * w.w) * (v.w * w.w) =
      mNum * 16 * (w.w * v.w) * (w.w * v.w) := by ring
  cases isCentral with
  | true =>
    simp only [checkPairH5, ↓reduceIte]
    have hL : mDen * ((w.w * v.h0 - v.w * w.h3) * (w.w * v.h0 - v.w * w.h3) +
        (w.w * v.h1 - v.w * w.h2) * (w.w * v.h1 - v.w * w.h2) +
        (w.w * v.h2 - v.w * w.h1) * (w.w * v.h2 - v.w * w.h1) +
        (w.w * v.h3 - v.w * w.h0) * (w.w * v.h3 - v.w * w.h0) +
        (w.w * v.h4 - v.w * w.h4) * (w.w * v.h4 - v.w * w.h4)) =
      mDen * ((v.w * w.h0 - w.w * v.h3) * (v.w * w.h0 - w.w * v.h3) +
        (v.w * w.h1 - w.w * v.h2) * (v.w * w.h1 - w.w * v.h2) +
        (v.w * w.h2 - w.w * v.h1) * (v.w * w.h2 - w.w * v.h1) +
        (v.w * w.h3 - w.w * v.h0) * (v.w * w.h3 - w.w * v.h0) +
        (v.w * w.h4 - w.w * v.h4) * (v.w * w.h4 - w.w * v.h4)) := by ring
    rw [hL, hR]
  | false =>
    simp only [checkPairH5, Bool.false_eq_true, ↓reduceIte]
    have hL1 : mDen * ((w.w * v.h0 - v.w * w.h0) * (w.w * v.h0 - v.w * w.h0) +
        (w.w * v.h1 - v.w * w.h3) * (w.w * v.h1 - v.w * w.h3) +
        (w.w * v.h2 - v.w * w.h2) * (w.w * v.h2 - v.w * w.h2) +
        (w.w * v.h3 - v.w * w.h1) * (w.w * v.h3 - v.w * w.h1) +
        (w.w * v.h4 - v.w * w.h4) * (w.w * v.h4 - v.w * w.h4)) =
      mDen * ((v.w * w.h0 - w.w * v.h0) * (v.w * w.h0 - w.w * v.h0) +
        (v.w * w.h1 - w.w * v.h3) * (v.w * w.h1 - w.w * v.h3) +
        (v.w * w.h2 - w.w * v.h2) * (v.w * w.h2 - w.w * v.h2) +
        (v.w * w.h3 - w.w * v.h1) * (v.w * w.h3 - w.w * v.h1) +
        (v.w * w.h4 - w.w * v.h4) * (v.w * w.h4 - w.w * v.h4)) := by ring
    rw [hL1, hR]

lemma checkAllPairsH5_sound (isCentral : Bool) (mNum mDen : Int) (L : List H5Vert)
    (hchk : checkAllPairsH5 isCentral mNum mDen L = true) :
    ∀ v ∈ L, ∀ w ∈ L, checkPairH5 isCentral mNum mDen v w = true := by
  induction L with
  | nil => intro v hv; simp at hv
  | cons a rest ih =>
    simp only [checkAllPairsH5, Bool.and_eq_true, List.all_eq_true] at hchk
    rcases hchk with ⟨⟨haa, harest⟩, hrest⟩
    intro v hv w hw
    simp only [List.mem_cons] at hv hw
    rcases hv with rfl | hv'
    · rcases hw with rfl | hw'
      · exact haa
      · exact harest w hw'
    · rcases hw with rfl | hw'
      · rw [checkPairH5_symm]
        exact harest v hv'
      · exact ih hrest v hv' w hw'

/-- Soundness of `checkDiamCert`: proves `f0 v w ≤ mNum / mDen` (resp. `f1`) for all `v, w ∈ V`. -/
theorem checkDiamCert_sound (isCentral : Bool) (mNum mDen : Int) (hmDen : 0 < mDen)
    (verts : List HomVert) (hchk : checkDiamCert isCentral mNum mDen verts = true) :
    ∀ v ∈ vertsFinset verts, ∀ w ∈ vertsFinset verts,
      (if isCentral then f0 v w else f1 v w) ≤ (mNum : ℝ) / (mDen : ℝ) := by
  simp only [checkDiamCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hw_pos, hpairs⟩
  have hall := checkAllPairsH5_sound isCentral mNum mDen (verts.map HomVert.toH5) hpairs
  intro vR hvR wR hwR
  rcases List.mem_map.mp (List.mem_toFinset.mp hvR) with ⟨v, hv, rfl⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp hwR) with ⟨w, hw, rfl⟩
  exact checkPairH5_sound isCentral mNum mDen hmDen v w (hw_pos v hv) (hw_pos w hw)
    (hall v.toH5 (List.mem_map_of_mem hv) w.toH5 (List.mem_map_of_mem hw))

/-! ==========================================================================
    PART 4: Positive Row-Scaling Transfer & `CutSpec` → `ValidCut`
    ========================================================================== -/

/-- Scaling each halfspace row by a positive constant `D i > 0` preserves pointedness
and edge-ray completeness. -/
lemma scale_polytope_hypotheses {m : ℕ}
    (a a' : Fin m → Fin 4 → ℝ) (b b' : Fin m → ℝ) (D : Fin m → ℝ)
    (hD : ∀ i : Fin m, 0 < D i)
    (ha : ∀ i : Fin m, a' i = D i • a i)
    (hb : ∀ i : Fin m, b' i = D i * b i)
    (V : Finset (Fin 4 → ℝ))
    (hPointed' : ∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m, dot4 (a' i) v = b' i → dot4 (a' i) d = 0) → d = 0)
    (hEdges' : ∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a' b' v d → ∃ w ∈ V, ∃ t : ℝ, 0 < t ∧ w = v + t • d) :
    (∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      (∀ i : Fin m, dot4 (a i) v = b i → dot4 (a i) d = 0) → d = 0) ∧
    (∀ v ∈ V, ∀ d : Fin 4 → ℝ,
      IsEdgeRay a b v d → ∃ w ∈ V, ∃ t : ℝ, 0 < t ∧ w = v + t • d) := by
  have htight_iff : ∀ (i : Fin m) (v : Fin 4 → ℝ),
      dot4 (a' i) v = b' i ↔ dot4 (a i) v = b i := by
    intro i v
    rw [ha i, hb i, dot4_smul_left]
    exact mul_right_inj' (ne_of_gt (hD i))
  have horth_iff : ∀ (i : Fin m) (d : Fin 4 → ℝ),
      dot4 (a' i) d = 0 ↔ dot4 (a i) d = 0 := by
    intro i d
    rw [ha i, dot4_smul_left]
    simp [ne_of_gt (hD i)]
  have hle_iff : ∀ (i : Fin m) (d : Fin 4 → ℝ),
      dot4 (a' i) d ≤ 0 ↔ dot4 (a i) d ≤ 0 := by
    intro i d
    rw [ha i, dot4_smul_left]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h (hD i),
      fun h => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hD i)) h⟩
  constructor
  · intro v hv d hd
    refine hPointed' v hv d ?_
    intro i hi
    exact (horth_iff i d).mpr (hd i ((htight_iff i v).mp hi))
  · intro v hv d hedge
    refine hEdges' v hv d ?_
    rcases hedge with ⟨hd_ne, hd_cone, idx, hidx_t, hidx_o, hidx_li⟩
    refine ⟨hd_ne, fun i hi => (hle_iff i d).mpr (hd_cone i ((htight_iff i v).mp hi)),
      idx, fun k => (htight_iff (idx k) v).mpr (hidx_t k),
      fun k => (horth_iff (idx k) d).mpr (hidx_o k), ?_⟩
    rw [Fintype.linearIndependent_iff] at hidx_li ⊢
    intro g hg
    have hg' : ∑ k : Fin 3, (g k * D (idx k)) • a (idx k) = 0 := by
      simpa [ha, mul_smul] using hg
    have h0 := hidx_li (fun k => g k * D (idx k)) hg'
    intro k
    exact (mul_eq_zero.mp (h0 k)).resolve_right (ne_of_gt (hD (idx k)))

/-! ==========================================================================
    PART 5: Concrete `S = 3641 / 10000` Parameters & `CutSpec` Soundness
    ========================================================================== -/

/-- Rational lower bound on Xiang's sixth-order enclosure matrix `C(0.3641)`,
multiplied by `100000` (each entry rounded strictly down from `compute_C_matrix(0.3641)`). -/
def C3641Z : Fin 3 → Fin 3 → Int
  | 0, 0 => 23365 | 0, 1 => 63597 | 0, 2 => 103830
  | 1, 0 => 28364 | 1, 1 => 67004 | 1, 2 => 32019
  | 2, 0 => 30026 | 2, 1 => 18216 | 2, 2 => 8008

def C3641 (k j : Fin 3) : ℝ := (C3641Z k j : ℝ) / 100000

def θ3641 : Fin 4 → ℝ
  | 0 => 4538 / 10000
  | 1 => 4453 / 10000
  | 2 => 2450 / 10000
  | 3 => 35 / 10000

/-- Symbolic specification of a valid rational halfspace cut at `S = 3641 / 10000`.
Tangency points for `contact` have denominator `50`, so `4 * 50^2 = 10000` divides `100000`. -/
inductive CutSpec where
  | z_nonneg (j : Fin 3)
  | z_le_one (j : Fin 3)
  | t_ge
  | t_le
  | score
  | contact (k : Fin 3) (v0 v1 v2 v3 : Int)
  deriving DecidableEq, Repr

def CutSpec.toHalfspaceZ (isCentral : Bool) : CutSpec → HalfspaceZ
  | .z_nonneg 0 => ⟨⟨-1, 0, 0, 0⟩, 0⟩
  | .z_nonneg 1 => ⟨⟨0, -1, 0, 0⟩, 0⟩
  | .z_nonneg 2 => ⟨⟨0, 0, -1, 0⟩, 0⟩
  | .z_le_one 0 => ⟨⟨1, 0, 0, 0⟩, 1⟩
  | .z_le_one 1 => ⟨⟨0, 1, 0, 0⟩, 1⟩
  | .z_le_one 2 => ⟨⟨0, 0, 1, 0⟩, 1⟩
  | .t_ge => ⟨⟨0, 0, 0, -2⟩, 1⟩
  | .t_le => ⟨⟨0, 0, 0, 1⟩, 1⟩
  | .score =>
      if isCentral then ⟨⟨4538, 4453, 2450, -10000⟩, -35⟩
      else ⟨⟨-4538, -4453, -2450, 10000⟩, 35⟩
  | .contact k v0 v1 v2 v3 =>
      let a0 := 1000 * (3 * v0 + 2 * v1 + v2) + C3641Z k 0
      let a1 := 1000 * (2 * v0 + 4 * v1 + 2 * v2) + C3641Z k 1
      let a2 := 1000 * (v0 + 2 * v1 + 3 * v2) + C3641Z k 2
      let a3 := 1000 * (4 * v3)
      let q := 3 * v0 * v0 + 4 * v1 * v1 + 3 * v2 * v2 +
        4 * v0 * v1 + 2 * v0 * v2 + 4 * v1 * v2 + 4 * v3 * v3
      ⟨⟨a0, a1, a2, a3⟩, 10 * q + 63590⟩

lemma CutSpec.validCut (isCentral : Bool) (s : CutSpec) :
    ∃ (a : Fin 4 → ℝ) (b D : ℝ),
      0 < D ∧
      ValidCut C3641 (6359 / 10000) (-1 / 2) 1 θ3641 isCentral a b ∧
      (s.toHalfspaceZ isCentral).a.toReal = D • a ∧
      ((s.toHalfspaceZ isCentral).b : ℝ) = D * b := by
  cases s with
  | z_nonneg j =>
    refine ⟨fun i => if i.val = j.val then -1 else 0, 0, 1, one_pos, .z_nonneg j, ?_, ?_⟩
    · fin_cases j <;> (ext i; fin_cases i <;> simp [CutSpec.toHalfspaceZ, Vec4Z.toReal])
    · fin_cases j <;> simp [CutSpec.toHalfspaceZ]
  | z_le_one j =>
    refine ⟨fun i => if i.val = j.val then 1 else 0, 1, 1, one_pos, .z_le_one j, ?_, ?_⟩
    · fin_cases j <;> (ext i; fin_cases i <;> simp [CutSpec.toHalfspaceZ, Vec4Z.toReal])
    · fin_cases j <;> simp [CutSpec.toHalfspaceZ]
  | t_ge =>
    refine ⟨![0, 0, 0, -1], -(-1 / 2), 2, by norm_num, .t_ge, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [CutSpec.toHalfspaceZ, Vec4Z.toReal]
    · simp [CutSpec.toHalfspaceZ]; norm_num
  | t_le =>
    refine ⟨![0, 0, 0, 1], 1, 1, one_pos, .t_le, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [CutSpec.toHalfspaceZ, Vec4Z.toReal]
    · simp [CutSpec.toHalfspaceZ]
  | score =>
    cases isCentral with
    | true =>
      refine ⟨![θ3641 0, θ3641 1, θ3641 2, -1], -θ3641 3, 10000, by norm_num,
        .score_central rfl, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [CutSpec.toHalfspaceZ, Vec4Z.toReal, θ3641] <;> norm_num
      · simp [CutSpec.toHalfspaceZ, θ3641]; norm_num
    | false =>
      refine ⟨![-θ3641 0, -θ3641 1, -θ3641 2, 1], θ3641 3, 10000, by norm_num,
        .score_periph rfl, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [CutSpec.toHalfspaceZ, Vec4Z.toReal, θ3641] <;> norm_num
      · simp [CutSpec.toHalfspaceZ, θ3641]; norm_num
  | contact k v0 v1 v2 v3 =>
    let v : Fin 4 → ℝ := ![(v0 : ℝ) / 50, (v1 : ℝ) / 50, (v2 : ℝ) / 50, (v3 : ℝ) / 50]
    refine ⟨halfB0 v + ![C3641 k 0, C3641 k 1, C3641 k 2, 0],
      quadQ v + 6359 / 10000, 100000, by norm_num, .contact_tangent k v, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        (simp only [CutSpec.toHalfspaceZ, Vec4Z.toReal, Pi.smul_apply, Pi.add_apply,
           smul_eq_mul, halfB0, C3641, v, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val]; push_cast; ring)
    · rw [quadQ_expand]
      simp only [CutSpec.toHalfspaceZ, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      push_cast
      ring

end -- noncomputable section

/-! ==========================================================================
    PART 6: Concrete `S = 3641 / 10000` Certificate Data & Kernel `decide`
    ========================================================================== -/
def cuts0_3641 : List CutSpec := [
  .z_nonneg 0,
  .z_le_one 0,
  .z_nonneg 1,
  .z_le_one 1,
  .z_nonneg 2,
  .z_le_one 2,
  .t_ge,
  .t_le,
  .score,
  .contact 0 (0) (0) (0) (0),
  .contact 1 (0) (0) (0) (0),
  .contact 2 (0) (0) (0) (0),
  .contact 0 (50) (24) (5) (50),
  .contact 1 (0) (45) (0) (20),
  .contact 0 (30) (0) (24) (20),
  .contact 0 (0) (0) (31) (8),
  .contact 2 (21) (0) (0) (50),
  .contact 0 (0) (25) (6) (13),
  .contact 2 (40) (0) (0) (18),
  .contact 1 (24) (13) (0) (17),
  .contact 0 (31) (0) (6) (16),
  .contact 1 (9) (21) (0) (14),
  .contact 0 (13) (4) (16) (12),
  .contact 1 (0) (25) (1) (12),
  .contact 0 (17) (13) (4) (14),
  .contact 0 (0) (9) (17) (8),
  .contact 0 (0) (0) (23) (6),
  .contact 1 (32) (2) (1) (16),
  .contact 0 (5) (21) (2) (12),
  .contact 0 (0) (24) (1) (11),
  .contact 1 (5) (22) (1) (12),
  .contact 0 (8) (0) (20) (9),
  .contact 2 (34) (0) (0) (16),
  .contact 1 (0) (25) (0) (11),
  .contact 1 (0) (24) (1) (11)
]

def verts0_3641 : List HomVert := [
  ⟨0, 0, 0, 7, 2000, (0, 2, 4, 8), [1, 2, 9, 51]⟩,
  ⟨0, 0, 0, 8841, 10000, (0, 2, 4, 16), [0, 8, 48, 55]⟩,
  ⟨0, 0, 16163200, 4085081, 35742000, (0, 2, 8, 26), [0, 3, 4, 31]⟩,
  ⟨0, 0, 1795200, 1216063, 4195920, (0, 2, 26, 31), [2, 4, 7, 32]⟩,
  ⟨7615532800, 0, 39300019200, 13407484619, 92300322960, (2, 8, 26, 31), [2, 3, 5, 33]⟩,
  ⟨103327964000, 0, 141734678800, 83045435761, 408631254800, (2, 8, 22, 31), [4, 7, 26, 41]⟩,
  ⟨0, 27127457000, 22016674500, 114538299519, 142403724400, (0, 16, 22, 24), [8, 21, 25, 37]⟩,
  ⟨0, 0, 7341600, 12202397, 20259600, (0, 2, 22, 31), [3, 5, 8, 30]⟩,
  ⟨0, 0, 245516000, 697610207, 829340400, (0, 2, 16, 22), [1, 6, 7, 38]⟩,
  ⟨0, 93276000, 0, 42188893, 186597200, (0, 4, 8, 33), [0, 10, 11, 17]⟩,
  ⟨0, 1439600, 0, 693989, 2900080, (0, 4, 23, 33), [9, 12, 18, 56]⟩,
  ⟨1249304950, 12023178800, 0, 6009648293, 25369196300, (4, 8, 30, 33), [9, 12, 13, 61]⟩,
  ⟨3500398, 34108782, 0, 17164757, 71988200, (4, 23, 30, 33), [10, 11, 13, 54]⟩,
  ⟨95957954314, 931397127956, 5427082520, 466520807971, 1969803430600, (8, 23, 30, 33), [11, 12, 19, 23]⟩,
  ⟨0, 530286893280, 25158923360, 246101880963, 1086054617776, (0, 8, 29, 34), [15, 16, 17, 27]⟩,
  ⟨0, 433307574000, 20557838000, 205917135321, 889730997700, (0, 23, 29, 34), [14, 16, 18, 24]⟩,
  ⟨48145438168500, 1247623836109500, 62543808818000, 601871320687983, 2609369562042100, (8, 23, 29, 34), [14, 15, 19, 22]⟩,
  ⟨0, 14099310000, 427132000, 6483276483, 28630400000, (0, 8, 33, 34), [9, 14, 18, 19]⟩,
  ⟨0, 3984281, 110204, 1874639, 8101400, (0, 23, 33, 34), [10, 15, 17, 19]⟩,
  ⟨2705027442, 68796944868, 2053101560, 32864655993, 142521459400, (8, 23, 33, 34), [13, 16, 17, 18]⟩,
  ⟨516810144800, 636611742200, 435770285020, 633874084157, 2599631947200, (8, 22, 24, 28), [21, 29, 40, 66]⟩,
  ⟨0, 32633800, 24780180, 124528983, 161136800, (0, 22, 24, 28), [6, 20, 25, 35]⟩,
  ⟨615128206405500, 5910197054460500, 327159912710000, 3035922622797109, 12803575932880700, (8, 23, 28, 29), [16, 23, 24, 28]⟩,
  ⟨7046418050946000, 66777283335214000, 3690513087232000, 34344422546958029, 144759445684600000, (8, 23, 28, 30), [13, 22, 58, 67]⟩,
  ⟨0, 62909302000, 3684062000, 49909926461, 139870155300, (0, 23, 28, 29), [15, 22, 34, 60]⟩,
  ⟨0, 157489043000, 78201055500, 540221662821, 677503387600, (0, 16, 24, 28), [6, 21, 59, 64]⟩,
  ⟨1468191488240, 1517979911060, 3384626178826, 2210712555203, 11216397037800, (8, 22, 25, 31), [5, 29, 30, 33]⟩,
  ⟨0, 68860588500, 39629236850, 41094724413, 206268950200, (0, 8, 25, 29), [14, 28, 31, 34]⟩,
  ⟨25683614560, 300695054140, 182694312294, 193617835975, 943713590600, (8, 25, 28, 29), [22, 27, 29, 34]⟩,
  ⟨88448669900, 224511623600, 184462672510, 188344214381, 867950636100, (8, 22, 25, 28), [20, 26, 28, 35]⟩,
  ⟨0, 57659620, 156382842, 212535571, 493370600, (0, 22, 25, 31), [7, 26, 32, 35]⟩,
  ⟨0, 2642284750, 11476991875, 4091064397, 29311996700, (0, 8, 25, 26), [2, 27, 32, 33]⟩,
  ⟨0, 25213210, 177725361, 107055673, 445598300, (0, 25, 26, 31), [3, 30, 31, 33]⟩,
  ⟨507259230920, 650617429730, 4118248630233, 1565405861909, 10434504871900, (8, 25, 26, 31), [4, 26, 31, 32]⟩,
  ⟨0, 7307460, 4726586, 6421395, 23742400, (0, 25, 28, 29), [24, 27, 28, 35]⟩,
  ⟨0, 19076900, 17070090, 30636239, 76968400, (0, 22, 25, 28), [21, 29, 30, 34]⟩,
  ⟨42427339000000, 0, 3042381816000, 55681306065011, 85801155200400, (2, 16, 20, 27), [38, 39, 45, 49]⟩,
  ⟨6123515931008, 1228034904680, 5273763783364, 21550250095631, 28880358001200, (16, 20, 22, 24), [6, 38, 40, 44]⟩,
  ⟨173791396400, 0, 161081860200, 577246970833, 770779183400, (2, 16, 20, 22), [8, 36, 37, 41]⟩,
  ⟨17734899992000, 0, 1331512344000, 8469281944831, 27132515480400, (2, 8, 20, 27), [36, 41, 47, 52]⟩,
  ⟨5935689963920, 632227775480, 2750669069908, 3696949200383, 13682326916400, (8, 20, 22, 24), [20, 37, 41, 46]⟩,
  ⟨13742492250, 0, 6991173325, 8055542399, 30389128950, (2, 8, 20, 22), [5, 38, 39, 40]⟩,
  ⟨126160118720, 26132755280, 0, 204095095171, 306123742960, (4, 16, 19, 27), [43, 45, 50, 57]⟩,
  ⟨23783886000, 7036852800, 0, 14087692951, 46015694960, (4, 8, 19, 27), [42, 47, 53, 62]⟩,
  ⟨64281321153067500, 29753306563514500, 11613460520247500, 153037449400961963, 218956183873869350, (16, 19, 20, 24), [37, 45, 46, 63]⟩,
  ⟨210323851047779200, 36852961849083200, 16011993442052800, 342893242875433149, 513674069670449040, (16, 19, 20, 27), [36, 42, 44, 47]⟩,
  ⟨34634352884538500, 10883618646689500, 3466030308289000, 21661938803067133, 71204758617692100, (8, 19, 20, 24), [40, 44, 47, 65]⟩,
  ⟨39623155203076000, 10371461791613600, 3293383728520000, 23676422639051367, 77183959600726320, (8, 19, 20, 27), [39, 43, 45, 46]⟩,
  ⟨519276000, 0, 0, 662529303, 1022576800, (2, 4, 16, 32), [1, 49, 50, 51]⟩,
  ⟨15225070692000, 0, 881250080000, 19788420123821, 30537126757600, (2, 16, 27, 32), [36, 48, 50, 52]⟩,
  ⟨1438906660000, 44062504000, 0, 1872816255797, 2890353183200, (4, 16, 27, 32), [42, 48, 49, 53]⟩,
  ⟨108286000, 0, 0, 49703929, 161069200, (2, 4, 8, 32), [0, 48, 52, 53]⟩,
  ⟨3169752266000, 0, 209333424000, 1506612471251, 4826344017200, (2, 8, 27, 32), [39, 49, 51, 53]⟩,
  ⟨299449190800, 10466671200, 0, 142148606929, 456501559600, (4, 8, 27, 32), [43, 50, 51, 52]⟩,
  ⟨6040796, 64509564, 0, 53741353, 146376400, (4, 21, 23, 30), [12, 56, 58, 61]⟩,
  ⟨0, 123876000, 0, 298978629, 380358800, (0, 4, 16, 21), [1, 56, 57, 59]⟩,
  ⟨0, 916250, 0, 971773, 2112550, (0, 4, 21, 23), [10, 54, 55, 60]⟩,
  ⟨291266584000, 508851288000, 0, 1463278102793, 1981630895600, (4, 16, 19, 21), [42, 55, 62, 63]⟩,
  ⟨1820176804692, 19045031261740, 995647583008, 16631738943155, 44517880126000, (21, 23, 28, 30), [23, 54, 60, 67]⟩,
  ⟨0, 35686005016000, 5447766032000, 92619225985529, 117807614931600, (0, 16, 21, 28), [25, 55, 60, 64]⟩,
  ⟨0, 30019187000, 1664263000, 33267645469, 71416477650, (0, 21, 23, 28), [24, 56, 58, 59]⟩,
  ⟨12863024800, 36884741200, 0, 22571173747, 88330810400, (4, 8, 21, 30), [11, 54, 62, 67]⟩,
  ⟨105344315200, 93118548800, 0, 90368170893, 313494535600, (4, 8, 19, 21), [43, 57, 61, 65]⟩,
  ⟨474188482402920000, 780611847556088000, 97500451783360000, 2383012262576697007, 3226716018533664400, (16, 19, 21, 24), [44, 57, 64, 65]⟩,
  ⟨1072177373701000, 13292830678873000, 2239002237446000, 35615596524362461, 45742844397134100, (16, 21, 24, 28), [25, 59, 63, 66]⟩,
  ⟨171376587444792000, 146624701517544000, 10004893507648000, 147299752003824381, 510250893211905200, (8, 19, 21, 24), [46, 62, 63, 66]⟩,
  ⟨1827034035708750, 2905463237984250, 329696452307000, 2232705605307711, 8291185489565350, (8, 21, 24, 28), [20, 64, 65, 67]⟩,
  ⟨6689314368998000, 17631001120170000, 1296356185144000, 11358871316392633, 44162397591245600, (8, 21, 28, 30), [23, 58, 61, 66]⟩
]

def cuts1_3641 : List CutSpec := [
  .z_nonneg 0,
  .z_le_one 0,
  .z_nonneg 1,
  .z_le_one 1,
  .z_nonneg 2,
  .z_le_one 2,
  .t_ge,
  .t_le,
  .score,
  .contact 0 (0) (0) (0) (0),
  .contact 1 (0) (0) (0) (0),
  .contact 2 (0) (0) (0) (0),
  .contact 0 (50) (24) (5) (35),
  .contact 0 (0) (46) (2) (-25),
  .contact 1 (0) (40) (0) (18),
  .contact 0 (0) (1) (30) (-25),
  .contact 2 (46) (0) (0) (21),
  .contact 0 (25) (0) (25) (17),
  .contact 0 (0) (24) (1) (-25),
  .contact 1 (20) (16) (0) (17),
  .contact 0 (0) (23) (8) (12),
  .contact 0 (0) (0) (17) (-25),
  .contact 0 (33) (0) (4) (16),
  .contact 2 (35) (0) (0) (16),
  .contact 1 (6) (23) (0) (13),
  .contact 1 (30) (4) (0) (16),
  .contact 0 (14) (15) (4) (14),
  .contact 0 (0) (25) (1) (11),
  .contact 1 (0) (25) (1) (11),
  .contact 1 (14) (17) (1) (14),
  .contact 0 (3) (23) (1) (12),
  .contact 1 (3) (23) (1) (12),
  .contact 0 (0) (0) (15) (-25),
  .contact 0 (0) (24) (1) (11),
  .contact 1 (0) (24) (1) (11),
  .contact 1 (33) (0) (2) (16)
]

def verts1_3641 : List HomVert := [
  ⟨0, 0, 0, 7, 2000, (0, 2, 4, 8), [2, 4, 16, 51]⟩,
  ⟨0, 0, 9741775, -479177, 16739275, (0, 2, 15, 20), [2, 8, 10, 30]⟩,
  ⟨0, 0, 19924400, 5011391, 37118000, (0, 2, 8, 20), [0, 1, 3, 47]⟩,
  ⟨2070448250, 0, 5548347975, 2342303591, 12396834650, (2, 8, 20, 26), [2, 6, 15, 24]⟩,
  ⟨0, 0, 0, -1, 2, (0, 2, 4, 6), [0, 12, 13, 44]⟩,
  ⟨10961346, 0, 15311237, -3489654, 33846100, (2, 15, 17, 26), [6, 7, 8, 11]⟩,
  ⟨6543196, 0, 11532562, -1134979, 24616100, (2, 17, 20, 26), [3, 5, 7, 8]⟩,
  ⟨11862280153, 88572125, 19690012391, -3684142422, 41875939800, (15, 17, 20, 26), [5, 6, 8, 9]⟩,
  ⟨70919152, 0, 119727719, -21876173, 253020075, (2, 15, 17, 20), [1, 5, 6, 7]⟩,
  ⟨191448868571, 89222016895, 218764159369, -95789241384, 636853015200, (15, 18, 20, 26), [7, 10, 11, 33]⟩,
  ⟨0, 26315234180, 31398984938, -13893966677, 93263757800, (0, 15, 18, 20), [1, 9, 29, 36]⟩,
  ⟨2797476846, 0, 1669573387, -980249652, 4963278500, (2, 15, 18, 26), [5, 9, 23, 31]⟩,
  ⟨0, 125240, 0, -161597, 323194, (0, 4, 6, 18), [4, 13, 41, 52]⟩,
  ⟨25048, 0, 0, -14473, 28946, (2, 4, 6, 18), [4, 12, 14, 32]⟩,
  ⟨20000, 0, 0, -8051, 20000, (1, 2, 4, 18), [13, 19, 20, 21]⟩,
  ⟨456257562580, 923098604520, 640510109842, 787054340477, 3435392306900, (8, 20, 26, 30), [3, 34, 49, 75]⟩,
  ⟨22071200, 0, 0, 10130759, 32813840, (2, 4, 8, 23), [0, 17, 18, 19]⟩,
  ⟨3246118236000, 0, 191692984000, 1537301354937, 4928033817200, (2, 8, 23, 35), [16, 18, 25, 26]⟩,
  ⟨71152208200, 2396162300, 0, 33734996573, 108318119900, (4, 8, 23, 35), [16, 17, 22, 55]⟩,
  ⟨32000, 0, 0, -12223, 32000, (1, 2, 4, 23), [14, 16, 20, 21]⟩,
  ⟨710496000, 0, 6586000, -275813061, 710496000, (1, 2, 18, 23), [14, 19, 21, 27]⟩,
  ⟨9581904000, 65860000, 0, -3750767671, 9581904000, (1, 4, 18, 23), [14, 19, 20, 22]⟩,
  ⟨23543461224000, 1388665644000, 0, -8682985556859, 24830628034400, (4, 18, 23, 35), [18, 21, 28, 57]⟩,
  ⟨4686586692, 0, 2518004074, -1595346741, 7889736200, (2, 18, 22, 26), [11, 24, 27, 38]⟩,
  ⟨92637922000, 0, 55323040200, 56345021863, 214796574400, (2, 8, 22, 26), [3, 23, 25, 65]⟩,
  ⟨16471670712000, 0, 1178328760000, 7851635545887, 25171665880400, (2, 8, 22, 35), [17, 24, 26, 59]⟩,
  ⟨269311488000, 0, 18591488000, 76459918071, 380331619200, (2, 22, 23, 35), [17, 25, 27, 28]⟩,
  ⟨32442538536, 0, 2346507548, -11219025837, 34034067204, (2, 18, 22, 23), [20, 23, 26, 28]⟩,
  ⟨12114847017752760, 281116928452440, 743325443877840, -4156689471395073, 12900697765422844, (18, 22, 23, 35), [22, 26, 27, 60]⟩,
  ⟨0, 49200000, 61850000, -55602921, 205000000, (0, 15, 18, 21), [10, 30, 31, 42]⟩,
  ⟨0, 0, 19570000, -9576369, 41000000, (0, 2, 15, 21), [1, 29, 31, 45]⟩,
  ⟨19680000, 0, 12370000, -12780297, 41000000, (2, 15, 18, 21), [11, 29, 30, 32]⟩,
  ⟨371592, 0, 139424, -387075, 774150, (2, 6, 18, 21), [13, 31, 43, 46]⟩,
  ⟨26390820202, 27506589690, 17576603098, -12993087067, 92127936800, (18, 20, 26, 27), [9, 34, 35, 36]⟩,
  ⟨334212610, 351877410, 223116826, -159585889, 1176087200, (20, 26, 27, 30), [15, 33, 35, 50]⟩,
  ⟨2215836334, 2347373310, 1378789294, -1079376331, 7646004800, (18, 26, 27, 30), [33, 34, 40, 72]⟩,
  ⟨0, 5638641360, 2664678776, -1887315873, 13430042000, (0, 18, 20, 27), [10, 33, 48, 53]⟩,
  ⟨46008945600, 30983590400, 0, 35095847753, 119998695600, (4, 8, 19, 29), [39, 54, 56, 70]⟩,
  ⟨2612280655846774, 852908503083530, 229801507279376, -798763527526155, 3927558738748200, (18, 22, 26, 29), [23, 40, 61, 63]⟩,
  ⟨73965450725748000, 44672818218168000, 7262736237904000, 55903254912627601, 190159154984705200, (8, 19, 26, 29), [37, 62, 64, 76]⟩,
  ⟨183173518097431, 222631565937945, 25258416397544, -77901926601397, 541048642061500, (18, 26, 29, 30), [35, 38, 71, 77]⟩,
  ⟨0, 57493560, 36644096, -119485725, 238971450, (0, 6, 18, 32), [12, 42, 43, 44]⟩,
  ⟨0, 300000, 200000, -613299, 1250000, (0, 18, 21, 32), [29, 41, 43, 45]⟩,
  ⟨93608, 155600, 134936, -421675, 843350, (6, 18, 21, 32), [32, 41, 42, 46]⟩,
  ⟨0, 0, 9068, -14883, 29766, (0, 2, 6, 32), [4, 41, 45, 46]⟩,
  ⟨0, 0, 40000, -59643, 125000, (0, 2, 21, 32), [30, 42, 44, 46]⟩,
  ⟨68568, 0, 85096, -168675, 337350, (2, 6, 21, 32), [32, 43, 44, 45]⟩,
  ⟨0, 15816778000, 5952801400, 8647693457, 41727391600, (0, 8, 20, 33), [2, 48, 49, 82]⟩,
  ⟨0, 26400000, 11174800, -1846479, 63974800, (0, 20, 27, 33), [36, 47, 50, 86]⟩,
  ⟨100220781440, 697056821360, 269697364456, 428788840493, 1952398009200, (8, 20, 30, 33), [15, 47, 50, 85]⟩,
  ⟨9639806, 20360670, 9426854, 1832521, 59788000, (20, 27, 30, 33), [34, 48, 49, 84]⟩,
  ⟨0, 11788250, 0, 5331819, 23574650, (0, 4, 8, 28), [0, 52, 80, 83]⟩,
  ⟨0, 720064000, 0, -188438893, 1200533400, (0, 4, 18, 28), [12, 51, 53, 67]⟩,
  ⟨0, 12927128976000, 613314512000, -3167912340279, 22205078858600, (0, 18, 27, 28), [36, 52, 73, 86]⟩,
  ⟨184332310, 82419790, 0, 56256611, 363976200, (4, 19, 25, 29), [37, 56, 58, 62]⟩,
  ⟨46134317200, 2930398800, 0, 22493876471, 72347640000, (4, 8, 25, 35), [18, 56, 57, 59]⟩,
  ⟨31103570450, 13135022800, 0, 20197709901, 66823993700, (4, 8, 19, 25), [37, 54, 55, 64]⟩,
  ⟨1852015442000, 308336010000, 0, -660767574077, 2219179800000, (4, 18, 25, 35), [22, 55, 58, 60]⟩,
  ⟨6920101343000, 2540329157000, 0, -2385858205159, 10210162715200, (4, 18, 25, 29), [54, 57, 61, 66]⟩,
  ⟨6420108410754000, 388939039806000, 469387501808000, 3238098536314437, 10416813470200000, (8, 22, 25, 35), [25, 55, 60, 65]⟩,
  ⟨565527001729038, 91596159722610, 36398292482512, -184436786408535, 708624155289800, (18, 22, 25, 35), [28, 57, 59, 61]⟩,
  ⟨2234004983572946, 723179793277870, 191730738985904, -683912513094345, 3344027502372600, (18, 22, 25, 29), [38, 58, 60, 63]⟩,
  ⟨58790317936370, 23545937819150, 5230357112880, 19508560832413, 116786631180600, (19, 25, 26, 29), [39, 54, 63, 64]⟩,
  ⟨5107947795377, 1680103836815, 448755611448, -1300565519804, 7847064177900, (22, 25, 26, 29), [38, 61, 62, 65]⟩,
  ⟨12633309855394625, 4634105475832125, 1391040760475750, 8232331551944623, 27132395674839475, (8, 19, 25, 26), [39, 56, 62, 65]⟩,
  ⟨311305138407138000, 109217647046526000, 35612499256184000, 200945623575407811, 661620348190136800, (8, 22, 25, 26), [24, 59, 63, 64]⟩,
  ⟨1750119614000, 2174446166000, 0, -841351219837, 4991711107600, (4, 18, 24, 29), [58, 67, 70, 71]⟩,
  ⟨222466502700, 324519886900, 0, -117402866413, 712844213040, (4, 18, 24, 28), [52, 66, 68, 73]⟩,
  ⟨2549097, 4896673, 0, -497944, 10670700, (4, 24, 28, 31), [67, 69, 78, 81]⟩,
  ⟨35566450, 159878800, 0, 88590949, 359104100, (4, 8, 24, 31), [68, 70, 74, 79]⟩,
  ⟨32850155200, 65258756800, 0, 44556127951, 168286605200, (4, 8, 24, 29), [37, 66, 69, 76]⟩,
  ⟨14420893677909, 17725368007355, 1968892354616, -6171128660075, 42886616357300, (18, 24, 29, 30), [40, 66, 72, 77]⟩,
  ⟨174803880365560, 239571919812200, 24113850125440, -80082754368651, 560341051148400, (18, 24, 27, 30), [35, 71, 73, 78]⟩,
  ⟨324603572464488, 458609522538360, 44354986033312, -151849390659639, 1062442568713600, (18, 24, 27, 28), [53, 67, 72, 78]⟩,
  ⟨2406993382571500, 9564847912841500, 621353229429000, 5582250563635969, 22428185664742100, (8, 24, 30, 31), [69, 75, 78, 85]⟩,
  ⟨1950784655788375, 4323438521194875, 404068978336250, 2948974534416848, 11281252697035525, (8, 24, 26, 30), [15, 74, 76, 77]⟩,
  ⟨51403661165716000, 100473005198256000, 8743403071568000, 71150244392206967, 268714282253568400, (8, 24, 26, 29), [39, 70, 75, 77]⟩,
  ⟨1023708621863, 1307912606985, 144099550312, -312836543717, 3201016312700, (24, 26, 29, 30), [40, 71, 75, 76]⟩,
  ⟨813884036019, 1286705945805, 117703603256, -277921760302, 2962418266900, (24, 27, 28, 30), [68, 72, 73, 74, 84]⟩,
  ⟨569939000, 10193938000, 0, 4871454139, 20987208400, (4, 8, 31, 34), [69, 80, 81, 85]⟩,
  ⟨7400, 2512600, 0, 1139833, 5032600, (4, 8, 28, 34), [51, 79, 81, 83]⟩,
  ⟨406400, 6910600, 0, 3267421, 14227600, (4, 28, 31, 34), [68, 79, 80, 84]⟩,
  ⟨0, 530286893280, 25158923360, 246101880963, 1086054617776, (0, 8, 33, 34), [47, 83, 85, 86]⟩,
  ⟨0, 14930000, 148000, 6789617, 30008000, (0, 8, 28, 34), [51, 80, 82, 86]⟩,
  ⟨24041947760, 395986281200, 20460806240, 191876602079, 836475316400, (27, 28, 30, 33), [50, 78, 81, 85, 86]⟩,
  ⟨832141322416000, 14620806881308000, 751597436540000, 7180494043818163, 30880467287722800, (8, 30, 31, 33), [49, 74, 79, 82, 84]⟩,
  ⟨0, 3159684000, 149908000, 1462353363, 6469276000, (0, 27, 28, 33), [48, 53, 82, 83, 84]⟩
]

def hs0_3641 : List HalfspaceZ := cuts0_3641.map (CutSpec.toHalfspaceZ true)
def hs1_3641 : List HalfspaceZ := cuts1_3641.map (CutSpec.toHalfspaceZ false)

/-- Kernel-checked polytope completeness for the central polytope `P₀` at `S = 0.3641`. -/
theorem cert_poly0_3641 : checkPolytopeCert hs0_3641 verts0_3641 = true := by decide

/-- Kernel-checked polytope completeness for the peripheral polytope `P₁` at `S = 0.3641`. -/
theorem cert_poly1_3641 : checkPolytopeCert hs1_3641 verts1_3641 = true := by decide

/-- Kernel-checked central diameter bound `f₀ ≤ 99999 / 100000 < 1` on `V₀ × V₀`. -/
theorem cert_diam0_3641 : checkDiamCert true 99999 100000 verts0_3641 = true := by decide

/-- Kernel-checked peripheral diameter bound `f₁ ≤ 99999 / 100000 < 1` on `V₁ × V₁`. -/
theorem cert_diam1_3641 : checkDiamCert false 99999 100000 verts1_3641 = true := by decide

noncomputable section

/-- **Concrete Kernel-Checked Four-Anchors Theorem at `S = 3641 / 10000` (`0.3641`):**
Any set `K ⊆ ℝ⁴` whose sorted-gap vectors satisfy the box bounds `z_j ≤ 1`,
`-1/2 ≤ t ≤ 1`, and the three sixth-order contact inequalities with matrix `C3641`
and RHS `1 - 0.3641 = 6359 / 10000` admits a 5-piece Borsuk cover of diameter `< 1`! -/
theorem hasBorsuk5Cover_of_S_ge_3641
    (K : Set (Fin 4 → ℝ))
    (hK_box : ∀ p ∈ K, ∀ π : Equiv.Perm (Fin 4),
      horiz4 p (π 1) ≤ horiz4 p (π 0) →
      horiz4 p (π 2) ≤ horiz4 p (π 1) →
      horiz4 p (π 3) ≤ horiz4 p (π 2) →
      gapOfPerm p π 0 ≤ 1 ∧ gapOfPerm p π 1 ≤ 1 ∧ gapOfPerm p π 2 ≤ 1 ∧
      (-1 / 2 : ℝ) ≤ p 3 ∧ p 3 ≤ 1)
    (hK_contact : ∀ p ∈ K, ∀ π : Equiv.Perm (Fin 4),
      horiz4 p (π 1) ≤ horiz4 p (π 0) →
      horiz4 p (π 2) ≤ horiz4 p (π 1) →
      horiz4 p (π 3) ≤ horiz4 p (π 2) →
      ∀ k : Fin 3,
        quadQ (gapOfPerm p π) +
        C3641 k 0 * gapOfPerm p π 0 + C3641 k 1 * gapOfPerm p π 1 + C3641 k 2 * gapOfPerm p π 2 ≤
        6359 / 10000) :
    HasBorsuk5Cover K := by
  -- Extract ValidCut rows and positive scaling factors for P₀ and P₁
  have hvalid0 : ∀ i : Fin hs0_3641.length,
      ∃ (a : Fin 4 → ℝ) (b D : ℝ), 0 < D ∧
        ValidCut C3641 (6359 / 10000) (-1 / 2) 1 θ3641 true a b ∧
        hs0_3641[i].a.toReal = D • a ∧ (hs0_3641[i].b : ℝ) = D * b := by
    intro i
    have hi : i.val < cuts0_3641.length := by simpa [hs0_3641] using i.isLt
    have heq : hs0_3641[i] = (cuts0_3641[i.val]'hi).toHalfspaceZ true :=
      List.getElem_map (f := CutSpec.toHalfspaceZ true) (l := cuts0_3641) (i := i.val) (h := i.isLt)
    obtain ⟨a, b, D, hD, hvc, ha, hb⟩ := CutSpec.validCut true (cuts0_3641[i.val]'hi)
    exact ⟨a, b, D, hD, hvc, (congrArg (fun h => h.a.toReal) heq).trans ha,
      (congrArg (fun h => (h.b : ℝ)) heq).trans hb⟩
  have hvalid1 : ∀ i : Fin hs1_3641.length,
      ∃ (a : Fin 4 → ℝ) (b D : ℝ), 0 < D ∧
        ValidCut C3641 (6359 / 10000) (-1 / 2) 1 θ3641 false a b ∧
        hs1_3641[i].a.toReal = D • a ∧ (hs1_3641[i].b : ℝ) = D * b := by
    intro i
    have hi : i.val < cuts1_3641.length := by simpa [hs1_3641] using i.isLt
    have heq : hs1_3641[i] = (cuts1_3641[i.val]'hi).toHalfspaceZ false :=
      List.getElem_map (f := CutSpec.toHalfspaceZ false) (l := cuts1_3641) (i := i.val) (h := i.isLt)
    obtain ⟨a, b, D, hD, hvc, ha, hb⟩ := CutSpec.validCut false (cuts1_3641[i.val]'hi)
    exact ⟨a, b, D, hD, hvc, (congrArg (fun h => h.a.toReal) heq).trans ha,
      (congrArg (fun h => (h.b : ℝ)) heq).trans hb⟩
  choose a₀ b₀ D₀ hD₀ hvc₀ ha₀ hb₀ using hvalid0
  choose a₁ b₁ D₁ hD₁ hvc₁ ha₁ hb₁ using hvalid1
  -- Soundness of the kernel-checked certificates
  obtain ⟨hV₀_ne, hPointed₀', hEdges₀'⟩ := checkPolytopeCert_sound hs0_3641 verts0_3641 cert_poly0_3641
  obtain ⟨hV₁_ne, hPointed₁', hEdges₁'⟩ := checkPolytopeCert_sound hs1_3641 verts1_3641 cert_poly1_3641
  obtain ⟨hPointed₀, hEdges₀⟩ :=
    scale_polytope_hypotheses a₀ (fun i => hs0_3641[i].a.toReal) b₀ (fun i => (hs0_3641[i].b : ℝ))
      D₀ hD₀ ha₀ hb₀ (vertsFinset verts0_3641) hPointed₀' hEdges₀'
  obtain ⟨hPointed₁, hEdges₁⟩ :=
    scale_polytope_hypotheses a₁ (fun i => hs1_3641[i].a.toReal) b₁ (fun i => (hs1_3641[i].b : ℝ))
      D₁ hD₁ ha₁ hb₁ (vertsFinset verts1_3641) hPointed₁' hEdges₁'
  have hdiam₀ := checkDiamCert_sound true 99999 100000 (by decide) verts0_3641 cert_diam0_3641
  have hdiam₁ := checkDiamCert_sound false 99999 100000 (by decide) verts1_3641 cert_diam1_3641
  refine hasBorsuk5Cover_of_four_anchors_cert K C3641 (6359 / 10000) (-1 / 2) 1 θ3641
    hK_box hK_contact a₀ b₀ hvc₀ a₁ b₁ hvc₁
    (vertsFinset verts0_3641) (vertsFinset verts1_3641) hV₀_ne hV₁_ne
    ((99999 : Int) / (100000 : Int)) ((99999 : Int) / (100000 : Int))
    (by norm_num) (by norm_num)
    hPointed₀ hEdges₀ hPointed₁ hEdges₁
    (fun v hv w hw => by simpa using hdiam₀ v hv w hw)
    (fun v hv w hw => by simpa using hdiam₁ v hv w hw)

end -- noncomputable section
end Borsuk4D.FourAnchorsCert
