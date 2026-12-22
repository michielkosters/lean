import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Binary Cubic Forms, the Delone–Faddeev Twist, and the Unit-Quotient Dichotomy

This file develops the basic algebra of binary cubic forms
$$F(x, y) = a x^3 + b x^2 y + c x y^2 + d y^3$$
over an arbitrary commutative ring `R`:

* `BinaryCubic.disc`: the discriminant
  `b^2 c^2 - 4 a c^3 - 4 b^3 d - 27 a^2 d^2 + 18 a b c d`.
* `BinaryCubic.subst`: the untwisted substitution `F(g₀₀ x + g₁₀ y, g₀₁ x + g₁₁ y)`
  with `disc_subst : (subst g F).disc = g.det ^ 6 * F.disc`.
* `BinaryCubic.twist`: the Delone–Faddeev twisted action of `GL (Fin 2) R`,
  scaling `subst g.1 F` by `(det g)⁻¹`, with
  `disc_twist : (twist g F).disc = g.1.det ^ 2 * F.disc` and
  `twist_scalar` showing that `u • I` acts as scaling by `u` and multiplies
  the discriminant by `u ^ 4`.
* The unit-quotient dichotomy between `ZMod 4` (modeling `ℤ[i]ˣ ≅ C₄`) and
  `ZMod 6` (modeling `ℤ[ω]ˣ ≅ C₆`):
  * In `ZMod 4`, every element is a cube (`3 * y`), and `2 • C₄ ≠ 4 • C₄`.
  * In `ZMod 6`, cubes form the order-2 subgroup `{0, 3}` of index `3`, and
    `2 • C₆ = 4 • C₆` (the order-3 subgroup `{0, 2, 4}`, modeling `μ₃`).
-/

namespace CohenLenstraIQ

/-- A binary cubic form `F(x, y) = a x³ + b x² y + c x y² + d y³` over `R`. -/
@[ext]
structure BinaryCubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace BinaryCubic

variable {R : Type*} [CommRing R]

/-- Evaluation of a binary cubic form at `(x, y)`. -/
def eval (F : BinaryCubic R) (x y : R) : R :=
  F.a * x ^ 3 + F.b * x ^ 2 * y + F.c * x * y ^ 2 + F.d * y ^ 3

/-- Scalar multiplication of a binary cubic form by `s : R`. -/
def scale (s : R) (F : BinaryCubic R) : BinaryCubic R :=
  ⟨s * F.a, s * F.b, s * F.c, s * F.d⟩

/-- The discriminant of a binary cubic form. -/
def disc (F : BinaryCubic R) : R :=
  F.b ^ 2 * F.c ^ 2 - 4 * F.a * F.c ^ 3 - 4 * F.b ^ 3 * F.d -
    27 * F.a ^ 2 * F.d ^ 2 + 18 * F.a * F.b * F.c * F.d

@[simp]
theorem eval_scale (s : R) (F : BinaryCubic R) (x y : R) :
    (scale s F).eval x y = s * F.eval x y := by
  unfold eval scale
  ring

theorem disc_scale (s : R) (F : BinaryCubic R) :
    (scale s F).disc = s ^ 4 * F.disc := by
  unfold disc scale
  ring

/-- Untwisted `M₂(R)` substitution sending `F(x, y)` to
`F(g₀₀ x + g₁₀ y, g₀₁ x + g₁₁ y)`. -/
def subst (g : Matrix (Fin 2) (Fin 2) R) (F : BinaryCubic R) : BinaryCubic R :=
  let g00 := g 0 0
  let g01 := g 0 1
  let g10 := g 1 0
  let g11 := g 1 1
  { a := F.a * g00 ^ 3 + F.b * g00 ^ 2 * g01 + F.c * g00 * g01 ^ 2 + F.d * g01 ^ 3
    b := 3 * F.a * g00 ^ 2 * g10 + F.b * g00 ^ 2 * g11 + 2 * F.b * g00 * g01 * g10 +
         2 * F.c * g00 * g01 * g11 + F.c * g01 ^ 2 * g10 + 3 * F.d * g01 ^ 2 * g11
    c := 3 * F.a * g00 * g10 ^ 2 + 2 * F.b * g00 * g10 * g11 + F.b * g01 * g10 ^ 2 +
         F.c * g00 * g11 ^ 2 + 2 * F.c * g01 * g10 * g11 + 3 * F.d * g01 * g11 ^ 2
    d := F.a * g10 ^ 3 + F.b * g10 ^ 2 * g11 + F.c * g10 * g11 ^ 2 + F.d * g11 ^ 3 }

theorem eval_subst (g : Matrix (Fin 2) (Fin 2) R) (F : BinaryCubic R) (x y : R) :
    (subst g F).eval x y = F.eval (g 0 0 * x + g 1 0 * y) (g 0 1 * x + g 1 1 * y) := by
  unfold eval subst
  ring

/-- The discriminant scales by `det(g)^6` under untwisted substitution. -/
theorem disc_subst (g : Matrix (Fin 2) (Fin 2) R) (F : BinaryCubic R) :
    (subst g F).disc = g.det ^ 6 * F.disc := by
  unfold disc subst
  rw [Matrix.det_fin_two]
  ring

theorem scale_scale (s t : R) (F : BinaryCubic R) :
    scale s (scale t F) = scale (s * t) F := by
  ext <;> simp [scale] <;> ring

theorem subst_scale (g : Matrix (Fin 2) (Fin 2) R) (s : R) (F : BinaryCubic R) :
    subst g (scale s F) = scale s (subst g F) := by
  ext <;> simp [subst, scale] <;> ring

theorem subst_one (F : BinaryCubic R) :
    subst (1 : Matrix (Fin 2) (Fin 2) R) F = F := by
  ext <;> simp [subst]

theorem subst_mul (g h : Matrix (Fin 2) (Fin 2) R) (F : BinaryCubic R) :
    subst (g * h) F = subst g (subst h F) := by
  ext <;> simp [subst, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The Delone–Faddeev twisted action of `g ∈ GL₂(R)`:
`twist g F = (det g)⁻¹ • subst g F`. -/
def twist (g : GL (Fin 2) R) (F : BinaryCubic R) : BinaryCubic R :=
  scale ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)) (subst g.1 F)

/-- Identity axiom for the Delone–Faddeev twisted action. -/
theorem twist_one (F : BinaryCubic R) : twist 1 F = F := by
  unfold twist
  rw [map_one, inv_one, Units.val_one]
  change scale (1 : R) (subst (1 : Matrix (Fin 2) (Fin 2) R) F) = F
  rw [subst_one]
  ext <;> simp [scale]

/-- Multiplicativity (group-action axiom) for the Delone–Faddeev twisted action. -/
theorem twist_mul (g h : GL (Fin 2) R) (F : BinaryCubic R) :
    twist (g * h) F = twist g (twist h F) := by
  unfold twist
  rw [subst_scale, scale_scale, ← subst_mul, map_mul, mul_inv_rev, Units.val_mul, mul_comm]
  rfl

/-- Under the Delone–Faddeev twisted action, the discriminant scales by `det(g)^2`. -/
theorem disc_twist (g : GL (Fin 2) R) (F : BinaryCubic R) :
    (twist g F).disc = g.1.det ^ 2 * F.disc := by
  unfold twist
  rw [disc_scale, disc_subst]
  have hdet : ((Matrix.GeneralLinearGroup.det g : Rˣ) : R) = g.1.det := rfl
  have hinv : ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)) * g.1.det = 1 := by
    rw [← hdet, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc
    ((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)) ^ 4 * (g.1.det ^ 6 * F.disc)
        = (((((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)) * g.1.det) ^ 4 *
            (g.1.det ^ 2 * F.disc) := by ring
    _ = 1 ^ 4 * (g.1.det ^ 2 * F.disc) := by rw [hinv]
    _ = g.1.det ^ 2 * F.disc := by ring

/-- The scalar matrix `u • I` as an element of `GL (Fin 2) R`. -/
def scalarGL (u : Rˣ) : GL (Fin 2) R where
  val := (u : R) • (1 : Matrix (Fin 2) (Fin 2) R)
  inv := ((u⁻¹ : Rˣ) : R) • (1 : Matrix (Fin 2) (Fin 2) R)
  val_inv := by
    ext i j
    simp
  inv_val := by
    ext i j
    simp

theorem det_scalarGL (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (scalarGL u) = u ^ 2 := by
  apply Units.ext
  change (scalarGL u).val.det = ((u ^ 2 : Rˣ) : R)
  simp [scalarGL]

theorem subst_scalarGL (u : Rˣ) (F : BinaryCubic R) :
    subst (scalarGL u).1 F = scale ((u : R) ^ 3) F := by
  ext <;> simp [subst, scalarGL, scale] <;> ring

/-- Scaling by `u • I` in the twisted action multiplies `F` by `u` and its
discriminant by `u ^ 4`. -/
theorem twist_scalar (u : Rˣ) (F : BinaryCubic R) :
    twist (scalarGL u) F = scale (u : R) F ∧
      (twist (scalarGL u) F).disc = (u : R) ^ 4 * F.disc := by
  have h1 : twist (scalarGL u) F = scale (u : R) F := by
    unfold twist
    rw [subst_scalarGL, det_scalarGL]
    have hinv : ((u⁻¹ : Rˣ) : R) ^ 2 * (u : R) ^ 3 = (u : R) := by
      have : ((u⁻¹) ^ 2 * u ^ 3 : Rˣ) = u := by group
      simpa using congrArg Units.val this
    ext <;> simp [scale] <;> rw [← mul_assoc, hinv]
  exact ⟨h1, by rw [h1, disc_scale]⟩

/-- **Three rational lines on the diagonal cubic surface `F(s, t) + F(s', t') = 0`**:
for any binary cubic form `F` over a commutative ring `R`, any primitive cube-root-of-unity
relation `ω ^ 2 + ω + 1 = 0`, any `k : Fin 3`, and any `s, t : R`,
the line `(s', t') = (-(ω ^ k) * s, -(ω ^ k) * t)` lies on `F(s, t) + F(s', t') = 0`. -/
theorem diagonal_cubic_surface_three_lines (F : BinaryCubic R) (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) (k : Fin 3) (s t : R) :
    F.eval s t + F.eval (-(ω ^ k.val) * s) (-(ω ^ k.val) * t) = 0 := by
  have hcube : ω ^ 3 = 1 := by
    have h : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    rw [hω, mul_zero] at h
    exact sub_eq_zero.mp h
  have hhom : ∀ c : R, F.eval (c * s) (c * t) = c ^ 3 * F.eval s t := by
    intro c
    unfold eval
    ring
  rw [hhom]
  have hc : (-(ω ^ k.val)) ^ 3 = -1 := by
    fin_cases k
    · simp; ring
    · simp
      calc
        (-ω) ^ 3 = -(ω ^ 3) := by ring
        _ = -1 := by rw [hcube]
    · calc
        (-(ω ^ (2 : ℕ))) ^ 3 = -(ω ^ 3) ^ 2 := by ring
        _ = -1 := by rw [hcube]; ring
  rw [hc]
  ring

/-- **Mirror discriminant collapse**: whenever `ω ^ 2 + ω + 1 = 0` in `R`,
`s3 := 2 * ω + 1` satisfies `s3 ^ 2 = -3` and `(3 * s3) ^ 2 = -27`.
Over a field containing `ω`, this shows `-27` is a square, collapsing the
Scholz mirror field `K* = F(√(-3D)) = K`. -/
theorem mirror_disc_collapse (ω : R) (hω : ω ^ 2 + ω + 1 = 0) :
    let s3 : R := 2 * ω + 1
    s3 ^ 2 = -3 ∧ (3 * s3) ^ 2 = -27 := by
  dsimp only
  have hs : (2 * ω + 1) ^ 2 = -3 := by
    have h : (2 * ω + 1) ^ 2 + 3 = 4 * (ω ^ 2 + ω + 1) := by ring
    rw [hω, mul_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨hs, ?_⟩
  calc
    (3 * (2 * ω + 1)) ^ 2 = 9 * (2 * ω + 1) ^ 2 := by ring
    _ = 9 * (-3) := by rw [hs]
    _ = -27 := by ring

end BinaryCubic

/-!
## Unit-Quotient Dichotomy: `C₄` (`ℤ[i]ˣ`) vs `C₆` (`ℤ[ω]ˣ`)

Modeling the cyclic unit groups additively as `ZMod 4` and `ZMod 6`, we define
`k`-th multiple subgroups `k • Cₙ` and prove the exact structural dichotomy.
-/

section UnitQuotientDichotomy

/-- The additive subgroup `k • ZMod n = {k * y | y ∈ ZMod n}`. -/
def mulSubgroup (n k : ℕ) : AddSubgroup (ZMod n) :=
  (nsmulAddMonoidHom k : ZMod n →+ ZMod n).range

theorem mem_mulSubgroup_iff {n k : ℕ} {x : ZMod n} :
    x ∈ mulSubgroup n k ↔ ∃ y : ZMod n, (k : ZMod n) * y = x := by
  simp [mulSubgroup, AddMonoidHom.mem_range, nsmul_eq_mul]

/-- In `C₄`, every element is a cube (`3 * y`). -/
theorem zmod4_every_element_is_cube : ∀ x : ZMod 4, ∃ y : ZMod 4, 3 * y = x := by
  decide

/-- In `C₄`, the subgroup of cubes is the whole group. -/
theorem zmod4_cubes_eq_top : mulSubgroup 4 3 = ⊤ := by
  ext x
  simp only [mem_mulSubgroup_iff, AddSubgroup.mem_top, iff_true]
  exact zmod4_every_element_is_cube x

/-- In `C₄`, `2 • C₄ ≠ 4 • C₄`. -/
theorem zmod4_two_smul_ne_four_smul : mulSubgroup 4 2 ≠ mulSubgroup 4 4 := by
  intro h
  have h2 : (2 : ZMod 4) ∈ mulSubgroup 4 2 := by
    rw [mem_mulSubgroup_iff]
    exact ⟨1, by decide⟩
  rw [h, mem_mulSubgroup_iff] at h2
  rcases h2 with ⟨y, hy⟩
  have : ∀ y : ZMod 4, ((4 : ℕ) : ZMod 4) * y ≠ 2 := by decide
  exact this y hy

/-- Elementwise form of `2 • C₄ ≠ 4 • C₄`. -/
theorem zmod4_exists_two_not_four :
    ∃ x : ZMod 4, (∃ y : ZMod 4, 2 * y = x) ∧ ¬ (∃ y : ZMod 4, 4 * y = x) := by
  decide

/-- In `C₆`, the cube subgroup `3 • C₆` consists precisely of `{0, 3}`. -/
theorem zmod6_mem_cubes_iff (x : ZMod 6) :
    x ∈ mulSubgroup 6 3 ↔ x = 0 ∨ x = 3 := by
  rw [mem_mulSubgroup_iff]
  revert x
  decide

/-- In `C₆`, the cube subgroup `3 • C₆` has order `2`. -/
theorem zmod6_cubes_card : Nat.card (mulSubgroup 6 3) = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight zmod6_mem_cubes_iff), Nat.card_eq_fintype_card]
  decide

/-- In `C₆`, the cube subgroup `3 • C₆` has index `3`. -/
theorem zmod6_cubes_index : (mulSubgroup 6 3).index = 3 := by
  have hmul := AddSubgroup.card_mul_index (mulSubgroup 6 3)
  rw [zmod6_cubes_card, Nat.card_zmod] at hmul
  omega

/-- In `C₆`, the subgroups `2 • C₆` and `4 • C₆` coincide (both are `{0, 2, 4}`,
modeling `μ₃`). -/
theorem zmod6_two_smul_eq_four_smul : mulSubgroup 6 2 = mulSubgroup 6 4 := by
  ext x
  simp only [mem_mulSubgroup_iff]
  revert x
  decide

/-- In `C₆`, `2 • C₆` consists precisely of `{0, 2, 4}`. -/
theorem zmod6_mem_two_smul_iff (x : ZMod 6) :
    x ∈ mulSubgroup 6 2 ↔ x = 0 ∨ x = 2 ∨ x = 4 := by
  rw [mem_mulSubgroup_iff]
  revert x
  decide

/-- In `C₆`, `2 • C₆ = 4 • C₆` has order `3`. -/
theorem zmod6_two_smul_card : Nat.card (mulSubgroup 6 2) = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight zmod6_mem_two_smul_iff), Nat.card_eq_fintype_card]
  decide

/-- Elementwise form of `2 • C₆ = 4 • C₆`. -/
theorem zmod6_two_mul_iff_four_mul :
    ∀ x : ZMod 6, (∃ y : ZMod 6, 2 * y = x) ↔ (∃ y : ZMod 6, 4 * y = x) := by
  decide

end UnitQuotientDichotomy

end CohenLenstraIQ
