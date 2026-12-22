import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Schur Multiplier `Hom(Λ²(𝔽_ℓᵏ), μ_ℓ)` and Scholz Reflection

This file formalizes, for an arbitrary odd prime `ℓ` and every `k : ℕ`:
1. Alternating bilinear forms `AltForm ℓ k` on `Fin k → ZMod ℓ`, modeling
   `Hom(Λ²(𝔽_ℓᵏ), μ_ℓ)` (with backward-compatible alias `AltForm3 k := AltForm 3 k`).
2. Explicit equivalence `altFormEquivUpper` between `AltForm ℓ k` and functions
   `{p : Fin k × Fin k // p.1 < p.2} → ZMod ℓ`, proving
   `card_altForm : Fintype.card (AltForm ℓ k) = ℓ ^ (k.choose 2)`.
3. The Galois `C₂`-action (`v ↦ -v`) acts trivially on every alternating form.
4. The `Gal(F(ζ_ℓ)/F)` action on `μ_ℓ`:
   - For ANY nontrivial cyclotomic character image `c : ZMod ℓ` with `c ≠ 1`
     (`IsMuInvariantBy c B := ∀ v w, c * B v w = B v w`), the only invariant
     alternating form is `0` (`card_mu_invariant_by_ne_one : card = 1`).
     This fixes the `ℓ ≥ 5` generality (e.g. `ℓ = 7`, where `-1 ∉ im(χ_ℓ)`).
   - Special case `IsMuInvariant`: `false` corresponds to `c = -1` (when
     `-1 ∈ im(χ_ℓ)`), and `true` corresponds to `c = 1` (`μ_ℓ ⊂ F`), where
     every alternating form is invariant (`card = ℓ ^ (k.choose 2)`), matching
     `malleMoment ℓ u k` at every moment `k` and every odd prime `ℓ`.
5. The Scholz reflection pointwise identity and the cross-moment `10 / 3`.
-/

namespace CohenLenstraIQ

open Finset

/-- Standard basis vector `e_i` in `Fin k → ZMod ℓ`. -/
def basisVec {ℓ k : ℕ} (i : Fin k) : Fin k → ZMod ℓ :=
  Pi.single i 1

lemma vec_eq_sum_basis {ℓ k : ℕ} (v : Fin k → ZMod ℓ) :
    v = ∑ i : Fin k, v i • basisVec i := by
  ext j
  simp [basisVec, Finset.sum_apply, Pi.single_apply]

/-- An alternating bilinear form on `Fin k → ZMod ℓ`, representing an element
of the dual Schur multiplier `Hom(Λ²(𝔽_ℓᵏ), μ_ℓ)`. -/
@[ext]
structure AltForm (ℓ k : ℕ) where
  toFun : (Fin k → ZMod ℓ) → (Fin k → ZMod ℓ) → ZMod ℓ
  map_add_left' : ∀ u v w, toFun (u + v) w = toFun u w + toFun v w
  map_smul_left' : ∀ (a : ZMod ℓ) u w, toFun (a • u) w = a * toFun u w
  map_add_right' : ∀ u v w, toFun u (v + w) = toFun u v + toFun u w
  map_smul_right' : ∀ (a : ZMod ℓ) u w, toFun u (a • w) = a * toFun u w
  alt' : ∀ v, toFun v v = 0

/-- Backward-compatible abbreviation for `ℓ = 3`. -/
abbrev AltForm3 (k : ℕ) := AltForm 3 k

namespace AltForm

variable {ℓ k : ℕ}

instance : CoeFun (AltForm ℓ k) (fun _ => (Fin k → ZMod ℓ) → (Fin k → ZMod ℓ) → ZMod ℓ) :=
  ⟨AltForm.toFun⟩

@[simp]
theorem coe_mk (f : (Fin k → ZMod ℓ) → (Fin k → ZMod ℓ) → ZMod ℓ)
    (h1 h2 h3 h4 h5) :
    (⟨f, h1, h2, h3, h4, h5⟩ : AltForm ℓ k) = f := rfl

theorem map_add_left (B : AltForm ℓ k) (u v w : Fin k → ZMod ℓ) :
    B (u + v) w = B u w + B v w := B.map_add_left' u v w

theorem map_smul_left (B : AltForm ℓ k) (a : ZMod ℓ) (u w : Fin k → ZMod ℓ) :
    B (a • u) w = a * B u w := B.map_smul_left' a u w

theorem map_add_right (B : AltForm ℓ k) (u v w : Fin k → ZMod ℓ) :
    B u (v + w) = B u v + B u w := B.map_add_right' u v w

theorem map_smul_right (B : AltForm ℓ k) (a : ZMod ℓ) (u w : Fin k → ZMod ℓ) :
    B u (a • w) = a * B u w := B.map_smul_right' a u w

@[simp]
theorem alt (B : AltForm ℓ k) (v : Fin k → ZMod ℓ) : B v v = 0 := B.alt' v

@[simp]
theorem map_zero_left (B : AltForm ℓ k) (w : Fin k → ZMod ℓ) : B 0 w = 0 := by
  have h := B.map_smul_left 0 0 w
  rw [zero_mul] at h
  have h0 : (0 : ZMod ℓ) • (0 : Fin k → ZMod ℓ) = 0 := by ext i; simp
  rwa [h0] at h

@[simp]
theorem map_zero_right (B : AltForm ℓ k) (v : Fin k → ZMod ℓ) : B v 0 = 0 := by
  have h := B.map_smul_right 0 v 0
  rw [zero_mul] at h
  have h0 : (0 : ZMod ℓ) • (0 : Fin k → ZMod ℓ) = 0 := by ext i; simp
  rwa [h0] at h

theorem map_neg_left (B : AltForm ℓ k) (v w : Fin k → ZMod ℓ) :
    B (-v) w = -B v w := by
  have h : -v = (-1 : ZMod ℓ) • v := by ext i; simp
  rw [h, B.map_smul_left]
  ring

theorem map_neg_right (B : AltForm ℓ k) (v w : Fin k → ZMod ℓ) :
    B v (-w) = -B v w := by
  have h : -w = (-1 : ZMod ℓ) • w := by ext i; simp
  rw [h, B.map_smul_right]
  ring

theorem skew (B : AltForm ℓ k) (v w : Fin k → ZMod ℓ) : B v w = -B w v := by
  have h := B.alt (v + w)
  rw [B.map_add_left, B.map_add_right, B.map_add_right, B.alt, B.alt] at h
  simp only [zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem map_sum_left {ι : Type*} (B : AltForm ℓ k) (s : Finset ι)
    (f : ι → Fin k → ZMod ℓ) (w : Fin k → ZMod ℓ) :
    B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B.map_add_left, ih]

theorem map_sum_right {ι : Type*} (B : AltForm ℓ k) (s : Finset ι)
    (v : Fin k → ZMod ℓ) (f : ι → Fin k → ZMod ℓ) :
    B v (∑ i ∈ s, f i) = ∑ i ∈ s, B v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B.map_add_right, ih]

/-- Expansion of an alternating form in the standard basis. -/
theorem eval_eq_sum_basis (B : AltForm ℓ k) (v w : Fin k → ZMod ℓ) :
    B v w = ∑ i : Fin k, ∑ j : Fin k, v i * w j * B (basisVec i) (basisVec j) := by
  conv_lhs => rw [vec_eq_sum_basis v, vec_eq_sum_basis w]
  rw [B.map_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [B.map_smul_left, B.map_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [B.map_smul_right]
  ring

/-- The zero alternating form. -/
instance : Zero (AltForm ℓ k) where
  zero :=
    { toFun := fun _ _ => 0
      map_add_left' := by intros; simp
      map_smul_left' := by intros; simp
      map_add_right' := by intros; simp
      map_smul_right' := by intros; simp
      alt' := by intros; rfl }

@[simp]
theorem zero_apply (v w : Fin k → ZMod ℓ) : (0 : AltForm ℓ k) v w = 0 := rfl

/-- The Galois `C₂`-action `(σ · B)(v, w) = B(-v, -w)`. -/
def c2Act (B : AltForm ℓ k) : AltForm ℓ k where
  toFun v w := B (-v) (-w)
  map_add_left' u v w := by
    rw [neg_add, B.map_add_left]
  map_smul_left' a u w := by
    rw [show -(a • u) = a • (-u) by ext i; simp, B.map_smul_left]
  map_add_right' u v w := by
    rw [neg_add, B.map_add_right]
  map_smul_right' a u w := by
    rw [show -(a • w) = a • (-w) by ext i; simp, B.map_smul_right]
  alt' v := B.alt (-v)

/-- The Galois `C₂`-action (`σ · v = -v`) acts trivially on every alternating form. -/
theorem c2_action_trivial (B : AltForm ℓ k) (v w : Fin k → ZMod ℓ) :
    B (-v) (-w) = B v w := by
  rw [B.map_neg_left, B.map_neg_right, neg_neg]

@[simp]
theorem c2Act_eq_self (B : AltForm ℓ k) : B.c2Act = B := by
  ext v w
  exact B.c2_action_trivial v w

/-- Predicate expressing invariance under multiplication by an arbitrary element
`c : ZMod ℓ` (the image of a generator of `Gal(F(ζ_ℓ)/F)` under the mod-`ℓ`
cyclotomic character `χ_ℓ : Gal(F(ζ_ℓ)/F) ↪ (ZMod ℓ)ˣ`).
This covers every odd prime `ℓ` including `ℓ ≥ 5` where `-1` need not lie in `im(χ_ℓ)`
(e.g. `ℓ = 7` with subgroup `im(χ_7) = {1, 2, 4}`). -/
def IsMuInvariantBy (c : ZMod ℓ) (B : AltForm ℓ k) : Prop :=
  ∀ v w, c * B v w = B v w

/-- Predicate expressing invariance under the `Gal(F(ζ_ℓ)/F)` action on `μ_ℓ` in the
special cases `c = -1` (`hasMu = false`, valid when `-1 ∈ im(χ_ℓ)`) and `c = 1`
(`hasMu = true`, i.e., `μ_ℓ ⊂ F`). For arbitrary `ℓ ≥ 5` where `-1 ∉ im(χ_ℓ)`,
use `IsMuInvariantBy c` with any nontrivial `c ∈ im(χ_ℓ)`. -/
def IsMuInvariant (hasMu : Bool) (B : AltForm ℓ k) : Prop :=
  match hasMu with
  | false => ∀ v w, -B v w = B v w
  | true => ∀ v w, B v w = B v w

/-- `IsMuInvariant false` is the special case `IsMuInvariantBy (-1)`. -/
theorem isMuInvariant_false_iff_by_neg_one (B : AltForm ℓ k) :
    IsMuInvariant false B ↔ IsMuInvariantBy (-1) B := by
  simp [IsMuInvariant, IsMuInvariantBy]

/-- `IsMuInvariant true` is the special case `IsMuInvariantBy 1`. -/
theorem isMuInvariant_true_iff_by_one (B : AltForm ℓ k) :
    IsMuInvariant true B ↔ IsMuInvariantBy 1 B := by
  simp [IsMuInvariant, IsMuInvariantBy]

/-- For any prime `ℓ` and any nontrivial cyclotomic character image `c ≠ 1` in `ZMod ℓ`,
the only `c`-invariant alternating form is `0`. -/
theorem mu_invariant_by_ne_one_iff [Fact (Nat.Prime ℓ)] (c : ZMod ℓ) (hc : c ≠ 1)
    (B : AltForm ℓ k) :
    IsMuInvariantBy c B ↔ B = 0 := by
  constructor
  · intro h
    ext v w
    have hmul : (c - 1) * B v w = 0 := by
      have hv := h v w
      calc (c - 1) * B v w = c * B v w - B v w := by ring
        _ = B v w - B v w := by rw [hv]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc)
  · rintro rfl v w
    simp

/-- Backward-compatible alias for `IsMuInvariant`. -/
abbrev IsMu3Invariant {k : ℕ} (hasMu3 : Bool) (B : AltForm3 k) : Prop :=
  IsMuInvariant hasMu3 B

/-- In `ZMod ℓ` for an odd prime `ℓ`, negation has `0` as its unique fixed point
(since `2 ≠ 0` in the field `ZMod ℓ`). -/
lemma zmod_eq_zero_of_neg_eq_self [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2)
    {x : ZMod ℓ} (h : -x = x) : x = 0 := by
  have h2 : (2 : ZMod ℓ) * x = 0 := by
    calc (2 : ZMod ℓ) * x = x + x := by ring
      _ = -x + x := by rw [h]
      _ = 0 := neg_add_cancel x
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h0
    have hp : Nat.Prime ℓ := Fact.out
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ ℓ := hp.two_le
    exact hℓ2 (Nat.le_antisymm hle hge)
  exact (mul_eq_zero.mp h2).resolve_left h2ne

/-- When `μ_ℓ ⊄ F` (for odd prime `ℓ`), the only invariant alternating form is `0`. -/
theorem mu_not_in_F_invariant_iff [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) (B : AltForm ℓ k) :
    IsMuInvariant false B ↔ B = 0 := by
  constructor
  · intro h
    ext v w
    exact zmod_eq_zero_of_neg_eq_self hℓ2 (h v w)
  · rintro rfl v w
    simp

/-- When `μ_ℓ ⊂ F`, every alternating form is invariant. -/
theorem mu_in_F_invariant (B : AltForm ℓ k) : IsMuInvariant true B :=
  fun _ _ => rfl

/-- Constructive characterization of `AltForm ℓ k` via alternating `k × k` matrices
over `ZMod ℓ`. -/
def SkewMat (ℓ k : ℕ) :=
  {M : Fin k → Fin k → ZMod ℓ // (∀ i, M i i = 0) ∧ (∀ i j, M i j = -M j i)}

/-- Matrix entry evaluation of an alternating form on the standard basis. -/
def toSkewMat (B : AltForm ℓ k) : SkewMat ℓ k :=
  ⟨fun i j => B (basisVec i) (basisVec j),
   ⟨fun i => B.alt (basisVec i),
    fun i j => B.skew (basisVec i) (basisVec j)⟩⟩

theorem toSkewMat_injective : Function.Injective (@toSkewMat ℓ k) := by
  intro B₁ B₂ h
  ext v w
  rw [B₁.eval_eq_sum_basis v w, B₂.eval_eq_sum_basis v w]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : B₁ (basisVec i) (basisVec j) = B₂ (basisVec i) (basisVec j) :=
    congrFun (congrFun (congrArg Subtype.val h) i) j
  rw [hij]

/-- Alternating form defined from an alternating matrix over `ZMod ℓ` (odd prime `ℓ`). -/
def ofSkewMat [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) (M : SkewMat ℓ k) : AltForm ℓ k where
  toFun v w := ∑ i : Fin k, ∑ j : Fin k, v i * w j * M.1 i j
  map_add_left' u v w := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul_left' a u w := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  map_add_right' u v w := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul_right' a u w := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  alt' v := by
    set S : ZMod ℓ := ∑ i : Fin k, ∑ j : Fin k, v i * v j * M.1 i j
    have hneg : -S = S := by
      calc -S = -(∑ i : Fin k, ∑ j : Fin k, v i * v j * M.1 i j) := rfl
        _ = ∑ i : Fin k, ∑ j : Fin k, -(v i * v j * M.1 i j) := by
              simp [Finset.sum_neg_distrib]
        _ = ∑ i : Fin k, ∑ j : Fin k, v j * v i * M.1 j i := by
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => ?_
              rw [M.2.2 i j]
              ring
        _ = ∑ j : Fin k, ∑ i : Fin k, v j * v i * M.1 j i := by
              rw [Finset.sum_comm]
        _ = S := rfl
    exact zmod_eq_zero_of_neg_eq_self hℓ2 hneg

/-- Equivalence between alternating bilinear forms on `𝔽_ℓᵏ` and skew-symmetric
`k × k` matrices over `𝔽_ℓ` for any odd prime `ℓ`. -/
def altFormEquivSkewMat [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) (k : ℕ) :
    AltForm ℓ k ≃ SkewMat ℓ k where
  toFun := toSkewMat
  invFun := ofSkewMat hℓ2
  left_inv B := by
    ext v w
    change (∑ i : Fin k, ∑ j : Fin k, v i * w j * B (basisVec i) (basisVec j)) = B v w
    exact (B.eval_eq_sum_basis v w).symm
  right_inv M := by
    apply Subtype.ext
    ext i j
    change (∑ a : Fin k, ∑ b : Fin k, basisVec i a * basisVec j b * M.1 a b) = M.1 i j
    simp [basisVec, Pi.single_apply]

/-- Equivalence between skew-symmetric `k × k` matrices over `ZMod ℓ` and strictly
upper-triangular entries `{p : Fin k × Fin k // p.1 < p.2} → ZMod ℓ`. -/
def skewMatEquivUpper (ℓ k : ℕ) :
    SkewMat ℓ k ≃ ({p : Fin k × Fin k // p.1 < p.2} → ZMod ℓ) where
  toFun M p := M.1 p.1.1 p.1.2
  invFun f :=
    ⟨fun i j =>
        if h : i < j then f ⟨(i, j), h⟩
        else if h' : j < i then -f ⟨(j, i), h'⟩
        else 0,
     ⟨fun i => by simp,
      fun i j => by
        by_cases h1 : i < j
        · have h2 : ¬ j < i := not_lt_of_gt h1
          simp [h1, h2]
        · by_cases h2 : j < i
          · simp [h1, h2]
          · simp [h1, h2]⟩⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp [h1, h2, M.2.2 i j]
      · have heq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst heq
        simp [M.2.1 i]
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

/-- Explicit equivalence between `AltForm ℓ k` and strictly upper-triangular entries
`{p : Fin k × Fin k // p.1 < p.2} → ZMod ℓ` for any odd prime `ℓ` and any `k : ℕ`. -/
def altFormEquivUpper [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) (k : ℕ) :
    AltForm ℓ k ≃ ({p : Fin k × Fin k // p.1 < p.2} → ZMod ℓ) :=
  (altFormEquivSkewMat hℓ2 k).trans (skewMatEquivUpper ℓ k)

/-- The number of strictly ordered pairs `(i, j)` in `Fin k` is `k.choose 2`. -/
theorem card_upper_pairs (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k.choose 2 := by
  have heq : {p : Fin k × Fin k // p.1 < p.2} ≃
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))) :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
        ⟨{i, j}, by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hij)⟩⟩
      invFun := fun ⟨s, hs⟩ => by
        have hc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        let a := s.min' (Finset.card_pos.mp (by omega))
        let b := s.max' (Finset.card_pos.mp (by omega))
        have hab : a < b := by
          have hle : a ≤ b := Finset.min'_le s b (Finset.max'_mem s _)
          refine lt_of_le_of_ne hle ?_
          intro he
          have hsub : s ⊆ {a} := by
            intro x hx
            rw [Finset.mem_singleton]
            have h1 : a ≤ x := Finset.min'_le s x hx
            have h2 : x ≤ b := Finset.le_max' s x hx
            rw [← he] at h2
            exact le_antisymm h2 h1
          have := Finset.card_le_card hsub
          simp at this
          omega
        exact ⟨(a, b), hab⟩
      left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · change ({i, j} : Finset (Fin k)).min' (by simp) = i
          exact le_antisymm
            (Finset.min'_le _ i (by simp))
            (Finset.le_min' _ _ _ fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact le_rfl; exact le_of_lt hij])
        · change ({i, j} : Finset (Fin k)).max' (by simp) = j
          exact le_antisymm
            (Finset.max'_le _ _ _ fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> [exact le_of_lt hij; exact le_rfl])
            (Finset.le_max' _ j (by simp))
      right_inv := fun ⟨s, hs⟩ => by
        apply Subtype.ext
        have hc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        let a := s.min' hne
        let b := s.max' hne
        have hab : a ≠ b := by
          intro he
          have hsub : s ⊆ {a} := fun x hx => by
            rw [Finset.mem_singleton]
            exact le_antisymm (by rw [he]; exact Finset.le_max' s x hx) (Finset.min'_le s x hx)
          have := Finset.card_le_card hsub
          simp at this
          omega
        have hsub : ({a, b} : Finset (Fin k)) ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.min'_mem s hne
          · exact Finset.max'_mem s hne
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hc]) }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

instance (ℓ k : ℕ) [NeZero ℓ] : DecidableEq (SkewMat ℓ k) :=
  inferInstanceAs (DecidableEq {M : Fin k → Fin k → ZMod ℓ //
    (∀ i, M i i = 0) ∧ (∀ i j, M i j = -M j i)})

instance (ℓ k : ℕ) [NeZero ℓ] : Fintype (SkewMat ℓ k) :=
  inferInstanceAs (Fintype {M : Fin k → Fin k → ZMod ℓ //
    (∀ i, M i i = 0) ∧ (∀ i j, M i j = -M j i)})

instance (ℓ k : ℕ) [NeZero ℓ] : DecidableEq (AltForm ℓ k) :=
  (@toSkewMat_injective ℓ k).decidableEq

noncomputable instance (ℓ k : ℕ) [NeZero ℓ] : Fintype (AltForm ℓ k) :=
  Fintype.ofInjective toSkewMat toSkewMat_injective

/-- For every odd prime `ℓ` and every `k : ℕ`, `|AltForm ℓ k| = ℓ ^ (k.choose 2)`. -/
theorem card_altForm [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) (k : ℕ) :
    Fintype.card (AltForm ℓ k) = ℓ ^ (k.choose 2) := by
  rw [Fintype.card_congr (altFormEquivUpper hℓ2 k), Fintype.card_fun,
      ZMod.card, card_upper_pairs]

noncomputable instance (ℓ k : ℕ) [NeZero ℓ] :
    Fintype {B : AltForm ℓ k // IsMuInvariant false B} := by
  classical
  exact Subtype.fintype _

instance (ℓ k : ℕ) [NeZero ℓ] :
    DecidablePred (IsMuInvariant (ℓ := ℓ) (k := k) true) := fun _ =>
  isTrue (fun _ _ => rfl)

noncomputable instance (ℓ k : ℕ) [NeZero ℓ] (hasMu : Bool) :
    Fintype {B : AltForm ℓ k // IsMuInvariant hasMu B} :=
  match hasMu with
  | false => inferInstance
  | true => inferInstance

noncomputable instance (ℓ k : ℕ) [NeZero ℓ] (c : ZMod ℓ) :
    Fintype {B : AltForm ℓ k // IsMuInvariantBy c B} := by
  classical
  exact Subtype.fintype _

/-- For any prime `ℓ`, any `k : ℕ`, and any nontrivial cyclotomic character image
`c : ZMod ℓ` with `c ≠ 1`, the invariant subspace has cardinality `1`.
This fixes the `ℓ ≥ 5` case where `-1` may fail to lie in `im(χ_ℓ)` (e.g. `ℓ = 7`). -/
theorem card_mu_invariant_by_ne_one [Fact (Nat.Prime ℓ)] (c : ZMod ℓ) (hc : c ≠ 1) :
    Fintype.card {B : AltForm ℓ k // IsMuInvariantBy c B} = 1 := by
  have heq : {B : AltForm ℓ k // IsMuInvariantBy c B} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, (mu_invariant_by_ne_one_iff c hc 0).mpr rfl⟩
      left_inv := fun ⟨B, hB⟩ => by
        apply Subtype.ext
        exact ((mu_invariant_by_ne_one_iff c hc B).mp hB).symm
      right_inv := fun () => rfl }
  rw [Fintype.card_congr heq]
  simp

/-- When `μ_ℓ ⊄ F` (for odd prime `ℓ`, assuming `-1 ∈ im(χ_ℓ)`), the invariant subspace
has cardinality `1` for every `k`. -/
theorem card_mu_not_in_F [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) (k : ℕ) :
    Fintype.card {B : AltForm ℓ k // IsMuInvariant false B} = 1 := by
  have heq : {B : AltForm ℓ k // IsMuInvariant false B} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨0, (mu_not_in_F_invariant_iff hℓ2 0).mpr rfl⟩
      left_inv := fun ⟨B, hB⟩ => by
        apply Subtype.ext
        exact ((mu_not_in_F_invariant_iff hℓ2 B).mp hB).symm
      right_inv := fun () => rfl }
  rw [Fintype.card_congr heq]
  simp

/-- When `μ_ℓ ⊂ F` (for odd prime `ℓ`), the invariant subspace has cardinality
`ℓ ^ (k.choose 2)` for every `k`, matching `malleMoment ℓ u k`. -/
theorem card_mu_in_F [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) (k : ℕ) :
    Fintype.card {B : AltForm ℓ k // IsMuInvariant true B} = ℓ ^ (k.choose 2) := by
  have heq : {B : AltForm ℓ k // IsMuInvariant true B} ≃ AltForm ℓ k :=
    { toFun := Subtype.val
      invFun := fun B => ⟨B, mu_in_F_invariant B⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, card_altForm hℓ2 k]

/-- Backward-compatible `ℓ = 3` specializations. -/
theorem card_mu3_not_in_F (k : ℕ) :
    Fintype.card {B : AltForm3 k // IsMu3Invariant false B} = 1 :=
  card_mu_not_in_F (ℓ := 3) (by decide) k

theorem card_mu3_in_F_k1 :
    Fintype.card {B : AltForm3 1 // IsMu3Invariant true B} = 1 := by
  simpa using card_mu_in_F (ℓ := 3) (by decide) 1

theorem card_mu3_in_F_k2 :
    Fintype.card {B : AltForm3 2 // IsMu3Invariant true B} = 3 := by
  simpa using card_mu_in_F (ℓ := 3) (by decide) 2

/-- For `k = 2`, `AltForm ℓ 2` is explicitly parameterized by `B e₀ e₁ ∈ ZMod ℓ`. -/
def altForm2EquivZMod [Fact (Nat.Prime ℓ)] (hℓ2 : ℓ ≠ 2) : AltForm ℓ 2 ≃ ZMod ℓ where
  toFun B := B (basisVec 0) (basisVec 1)
  invFun c :=
    { toFun := fun v w => c * (v 0 * w 1 - v 1 * w 0)
      map_add_left' := by intros; simp only [Pi.add_apply]; ring
      map_smul_left' := by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring
      map_add_right' := by intros; simp only [Pi.add_apply]; ring
      map_smul_right' := by intros; simp only [Pi.smul_apply, smul_eq_mul]; ring
      alt' := by intros; ring }
  left_inv B := by
    apply (altFormEquivSkewMat hℓ2 2).injective
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · change B (basisVec 0) (basisVec 1) * (basisVec 0 0 * basisVec 0 1 - basisVec 0 1 * basisVec 0 0) =
        B (basisVec 0) (basisVec 0)
      simp [basisVec]
    · change B (basisVec 0) (basisVec 1) * (basisVec 0 0 * basisVec 1 1 - basisVec 0 1 * basisVec 1 0) =
        B (basisVec 0) (basisVec 1)
      simp [basisVec]
    · change B (basisVec 0) (basisVec 1) * (basisVec 1 0 * basisVec 0 1 - basisVec 1 1 * basisVec 0 0) =
        B (basisVec 1) (basisVec 0)
      rw [B.skew (basisVec 1) (basisVec 0)]
      simp [basisVec]
    · change B (basisVec 0) (basisVec 1) * (basisVec 1 0 * basisVec 1 1 - basisVec 1 1 * basisVec 1 0) =
        B (basisVec 1) (basisVec 1)
      simp [basisVec]
  right_inv c := by
    simp [basisVec]

end AltForm

/-! ### Scholz Reflection -/

/-- Pointwise Scholz reflection identity: whenever `r⁻ ∈ {r⁺, r⁺ + 1}`,
`3^{r⁺} * 3^{r⁻} = (3 * (3^{r⁺})² + (3^{r⁻})²) / 4`. -/
theorem scholz_pointwise (rp rm : ℕ) (h : rm = rp ∨ rm = rp + 1) :
    (3 : ℚ) ^ rp * (3 : ℚ) ^ rm = (3 * ((3 : ℚ) ^ rp) ^ 2 + ((3 : ℚ) ^ rm) ^ 2) / 4 := by
  rcases h with rfl | rfl
  · ring
  · rw [pow_succ]
    ring

/-- The Scholz cross-moment identity combining the imaginary quadratic second moment `22/9`
and the real quadratic second moment `6`. -/
theorem scholz_cross_moment : (3 * (22 / 9 : ℚ) + 6) / 4 = 10 / 3 := by
  norm_num

end CohenLenstraIQ
