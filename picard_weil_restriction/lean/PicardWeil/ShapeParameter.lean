module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite Abelian Group Fourier Analysis and the Multiplicative Shape Parameter

This module develops finite abelian group Fourier analysis over `AddChar G ℂ` and defines the
shape parameter `sh S` of a subset `S : Finset G`, proving:
1. `sh_univ_le_one`: `sh Finset.univ ≤ 1`
2. `sh_singleton_zero_le_one`: `sh {0} ≤ 1`
3. `sh_translate`: translation invariance of `sh`
4. `sh_fejer_le`: the Fejér-kernel bound `sh S ≤ #S / #T` whenever `T - T ⊆ S`
5. `sh_prod_le`: multiplicativity `sh (S₁ ×ˢ S₂) ≤ sh S₁ * sh S₂`
6. `sh_zmod_interval_le_two`: `sh I_B ≤ 2` for any interval `I_B = {0, ..., B - 1} ⊆ ZMod p`
7. `sh_box_le_two`: `sh U ≤ 2` for any coordinate box in `Fin m → ZMod p`
-/

@[expose] public section

noncomputable section

open Finset BigOperators

namespace PicardWeil

section Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The unnormalized Fourier coefficient of `f : G → ℂ` at an additive character `ψ : AddChar G ℂ`. -/
def fourierCoeff (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * ψ (-x)

lemma fourierCoeff_zero (f : G → ℂ) : fourierCoeff f 0 = ∑ x : G, f x := by
  simp [fourierCoeff]

/-- Fourier inversion on a finite abelian group `G`. -/
theorem fourier_inversion [DecidableEq G] (f : G → ℂ) (x : G) :
    ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x = (Fintype.card G : ℂ) * f x := by
  calc
    ∑ ψ : AddChar G ℂ, fourierCoeff f ψ * ψ x
        = ∑ ψ : AddChar G ℂ, ∑ y : G, f y * (ψ (-y) * ψ x) := by
          refine Finset.sum_congr rfl fun ψ _ => ?_
          simp [fourierCoeff, Finset.sum_mul, mul_assoc]
    _ = ∑ y : G, f y * ∑ ψ : AddChar G ℂ, ψ (x - y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm (ψ x)]
    _ = ∑ y : G, f y * (if x - y = 0 then (Fintype.card G : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [AddChar.sum_apply_eq_ite]
    _ = (Fintype.card G : ℂ) * f x := by
          have hsub : ∀ y : G, (x - y = 0) ↔ (y = x) := fun y => by
            rw [sub_eq_zero, eq_comm]
          simp [hsub, mul_comm]

/-- A function `f : G → ℂ` is supported on `S : Finset G` if it vanishes outside `S`. -/
def IsSupportedOn (f : G → ℂ) (S : Finset G) : Prop :=
  ∀ x : G, x ∉ S → f x = 0

/-- The shape-parameter weight of a test function `f : G → ℂ` relative to `S : Finset G`. -/
def shWeight (S : Finset G) (f : G → ℂ) : ℝ :=
  ((S.card : ℝ) / (Fintype.card G : ℝ)) *
    (∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖) / ‖fourierCoeff f 0‖

lemma shWeight_nonneg (S : Finset G) (f : G → ℂ) : 0 ≤ shWeight S f :=
  div_nonneg
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (norm_nonneg _)

/-- The set of valid shape-parameter weights for `S : Finset G`. -/
def shSet (S : Finset G) : Set ℝ :=
  { r : ℝ | ∃ f : G → ℂ, IsSupportedOn f S ∧ fourierCoeff f 0 ≠ 0 ∧ r = shWeight S f }

/-- The multiplicative shape parameter `sh S` of a subset `S : Finset G`. -/
def sh (S : Finset G) : ℝ := sInf (shSet S)

lemma shSet_bddBelow (S : Finset G) : BddBelow (shSet S) :=
  ⟨0, by rintro r ⟨f, _, _, rfl⟩; exact shWeight_nonneg S f⟩

lemma sh_nonneg (S : Finset G) : 0 ≤ sh S := by
  unfold sh
  by_cases h : (shSet S).Nonempty
  · exact le_csInf h (by rintro r ⟨f, _, _, rfl⟩; exact shWeight_nonneg S f)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

lemma sh_le_of_witness {S : Finset G} (f : G → ℂ) (hsupp : IsSupportedOn f S)
    (h0 : fourierCoeff f 0 ≠ 0) : sh S ≤ shWeight S f :=
  csInf_le (shSet_bddBelow S) ⟨f, hsupp, h0, rfl⟩

lemma shSet_nonempty_of_nonempty [DecidableEq G] {S : Finset G} (hS : S.Nonempty) :
    (shSet S).Nonempty := by
  let f : G → ℂ := fun x => if x ∈ S then 1 else 0
  refine ⟨shWeight S f, f, ?_, ?_, rfl⟩
  · intro x hx
    simp [f, hx]
  · rw [fourierCoeff_zero]
    have : ∑ x : G, f x = (S.card : ℂ) := by simp [f]
    rw [this]
    exact Nat.cast_ne_zero.mpr hS.card_pos.ne'

lemma sh_empty : sh (∅ : Finset G) = 0 := by
  unfold sh
  have hempty : shSet (∅ : Finset G) = ∅ := by
    ext r
    simp only [shSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro f ⟨hsupp, h0, _⟩
    apply h0
    rw [fourierCoeff_zero]
    exact Finset.sum_eq_zero fun x _ => hsupp x (Finset.notMem_empty x)
  rw [hempty, Real.sInf_empty]

/-- Theorem 1: `sh (Finset.univ : Finset G) ≤ 1`. -/
theorem sh_univ_le_one : sh (Finset.univ : Finset G) ≤ 1 := by
  classical
  let f : G → ℂ := fun _ => 1
  have h0 : fourierCoeff f 0 ≠ 0 := by
    rw [fourierCoeff_zero]
    simp [f, Fintype.card_ne_zero]
  have hle := sh_le_of_witness (S := Finset.univ) f (fun x hx => absurd (Finset.mem_univ x) hx) h0
  have hcoeff : ∀ ψ : AddChar G ℂ, fourierCoeff f ψ =
      if ψ = 0 then (Fintype.card G : ℂ) else 0 := by
    intro ψ
    unfold fourierCoeff
    simp only [f, one_mul]
    have : ∑ x : G, ψ (-x) = ∑ x : G, ψ x :=
      Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
    rw [this, AddChar.sum_eq_ite]
  have hsum : ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ = (Fintype.card G : ℝ) := by
    simp [hcoeff, apply_ite norm]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    sh (Finset.univ : Finset G) ≤ shWeight Finset.univ f := hle
    _ = 1 := by
      unfold shWeight
      rw [hsum, hcoeff 0]
      simp [hcard]

/-- Theorem 2: `sh ({0} : Finset G) ≤ 1`. -/
theorem sh_singleton_zero_le_one [DecidableEq G] : sh ({0} : Finset G) ≤ 1 := by
  let f : G → ℂ := fun x => if x = 0 then 1 else 0
  have hcoeff : ∀ ψ : AddChar G ℂ, fourierCoeff f ψ = 1 := by
    intro ψ
    simp [fourierCoeff, f]
  have h0 : fourierCoeff f 0 ≠ 0 := by rw [hcoeff]; exact one_ne_zero
  have hle := sh_le_of_witness (S := {0}) f
    (fun x hx => by simp [f, Finset.mem_singleton.not.mp hx]) h0
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    sh ({0} : Finset G) ≤ shWeight {0} f := hle
    _ = 1 := by
      unfold shWeight
      simp [hcoeff, AddChar.card_eq, hcard]

private lemma sh_translate_le [DecidableEq G] (S : Finset G) (a : G) :
    sh (S.image (· + a)) ≤ sh S := by
  by_cases hS : S.Nonempty
  · refine le_csInf (shSet_nonempty_of_nonempty hS) ?_
    rintro r ⟨f, hsupp, h0, rfl⟩
    let g : G → ℂ := fun x => f (x - a)
    have hsupp_g : IsSupportedOn g (S.image (· + a)) := by
      intro x hx
      apply hsupp
      intro hmem
      exact hx (Finset.mem_image.mpr ⟨x - a, hmem, sub_add_cancel x a⟩)
    have hcoeff_g : ∀ ψ : AddChar G ℂ, fourierCoeff g ψ = ψ (-a) * fourierCoeff f ψ := by
      intro ψ
      unfold fourierCoeff
      have hre : ∑ x : G, g x * ψ (-x) = ∑ y : G, f y * ψ (-(y + a)) :=
        Fintype.sum_equiv (Equiv.subRight a) _ _ fun x => by simp [g]
      rw [hre, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [neg_add, AddChar.map_add_eq_mul]
      ring
    have hnorm_g : ∀ ψ : AddChar G ℂ, ‖fourierCoeff g ψ‖ = ‖fourierCoeff f ψ‖ := by
      intro ψ
      rw [hcoeff_g, norm_mul, AddChar.norm_apply, one_mul]
    have h0_g : fourierCoeff g 0 ≠ 0 := by rw [hcoeff_g 0]; simpa using h0
    have hcard : (S.image (· + a)).card = S.card :=
      Finset.card_image_of_injective S (add_left_injective a)
    calc
      sh (S.image (· + a)) ≤ shWeight (S.image (· + a)) g := sh_le_of_witness g hsupp_g h0_g
      _ = shWeight S f := by
        unfold shWeight
        rw [hcard, hnorm_g 0]
        simp_rw [hnorm_g]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.image_empty, sh_empty]

/-- Translation invariance of `sh`: `sh (S.image (· + a)) = sh S`. -/
theorem sh_translate [DecidableEq G] (S : Finset G) (a : G) :
    sh (S.image (· + a)) = sh S := by
  apply le_antisymm (sh_translate_le S a)
  have hback : (S.image (· + a)).image (· + (-a)) = S := by ext x; simp
  calc
    sh S = sh ((S.image (· + a)).image (· + (-a))) := by rw [hback]
    _ ≤ sh (S.image (· + a)) := sh_translate_le (S.image (· + a)) (-a)

/-- Theorem 3 (Fejér-kernel bound): if `T` is nonempty and `T - T ⊆ S`, then `sh S ≤ #S / #T`. -/
theorem sh_fejer_le [DecidableEq G] {T S : Finset G} (hT : T.Nonempty)
    (hsub : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ - t₂ ∈ S) :
    sh S ≤ (S.card : ℝ) / (T.card : ℝ) := by
  let f : G → ℂ := fun x => ∑ t ∈ T, if x + t ∈ T then (1 : ℂ) else 0
  have hsupp : IsSupportedOn f S := by
    intro x hx
    refine Finset.sum_eq_zero fun t ht => ?_
    have hnot : x + t ∉ T := fun hxt => by
      have hmem := hsub (x + t) hxt t ht
      rw [add_sub_cancel_right] at hmem
      exact hx hmem
    simp [hnot]
  have hcoeff : ∀ ψ : AddChar G ℂ,
      fourierCoeff f ψ = (∑ t ∈ T, ψ t) * (∑ y ∈ T, ψ (-y)) := by
    intro ψ
    unfold fourierCoeff
    simp_rw [f, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ T,
        (∑ x : G, (if x + t ∈ T then (1 : ℂ) else 0) * ψ (-x)) =
          ψ t * ∑ y ∈ T, ψ (-y) := by
      intro t _
      have hre : ∑ x : G, (if x + t ∈ T then (1 : ℂ) else 0) * ψ (-x) =
          ∑ y : G, (if y ∈ T then (1 : ℂ) else 0) * ψ (-(y - t)) :=
        Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => by
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          rfl
      rw [hre]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hconj : ∀ ψ : AddChar G ℂ, ∑ y ∈ T, ψ (-y) = star (∑ y ∈ T, ψ y) := by
    intro ψ
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, ← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]
  have hnorm : ∀ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ = ‖∑ t ∈ T, ψ t‖ ^ 2 := by
    intro ψ
    rw [hcoeff, hconj, norm_mul, norm_star, sq]
  have h0_val : fourierCoeff f 0 = (T.card : ℂ) ^ 2 := by rw [hcoeff]; simp [sq]
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have h0 : fourierCoeff f 0 ≠ 0 := by
    rw [h0_val]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hT.card_pos.ne')
  have hsum_complex : ∑ ψ : AddChar G ℂ, fourierCoeff f ψ =
      (Fintype.card G : ℂ) * (T.card : ℂ) := by
    simp_rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ t ∈ T, ∑ ψ : AddChar G ℂ, ∑ y ∈ T, ψ t * ψ (-y)
          = ∑ t ∈ T, ∑ y ∈ T, ∑ ψ : AddChar G ℂ, ψ (t - y) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ψ _ => ?_
            rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      _ = ∑ t ∈ T, ∑ y ∈ T, if t - y = 0 then (Fintype.card G : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
            rw [AddChar.sum_apply_eq_ite]
      _ = ∑ t ∈ T, (Fintype.card G : ℂ) := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have : ∀ y : G, (t - y = 0) ↔ (y = t) := fun y => by rw [sub_eq_zero, eq_comm]
            simp [this, ht]
      _ = (Fintype.card G : ℂ) * (T.card : ℂ) := by simp [mul_comm]
  have hcoeff_real : ∀ ψ : AddChar G ℂ, fourierCoeff f ψ = ((‖fourierCoeff f ψ‖ : ℝ) : ℂ) := by
    intro ψ
    rw [hnorm, hcoeff, hconj, Complex.star_def, Complex.mul_conj']
    simp
  have hsum_norm : ∑ ψ : AddChar G ℂ, ‖fourierCoeff f ψ‖ =
      (Fintype.card G : ℝ) * (T.card : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
      ← hsum_complex]
    exact Finset.sum_congr rfl fun ψ _ => (hcoeff_real ψ).symm
  have hcardG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    sh S ≤ shWeight S f := sh_le_of_witness f hsupp h0
    _ = (S.card : ℝ) / (T.card : ℝ) := by
      unfold shWeight
      rw [hsum_norm, h0_val]
      simp only [norm_pow, Complex.norm_natCast]
      field_simp [hcardG, hT_pos.ne']

end Fourier

section ProductAndEquiv

private lemma sh_equiv_le {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (e : G₁ ≃+ G₂) (S : Finset G₁) :
    sh (S.image e) ≤ sh S := by
  by_cases hS : S.Nonempty
  · refine le_csInf (shSet_nonempty_of_nonempty hS) ?_
    rintro r ⟨f, hsupp, h0, rfl⟩
    let g : G₂ → ℂ := fun b => f (e.symm b)
    have hsupp_g : IsSupportedOn g (S.image e) := by
      intro b hb
      apply hsupp
      intro hmem
      exact hb (Finset.mem_image.mpr ⟨e.symm b, hmem, e.apply_symm_apply b⟩)
    let charEquiv : AddChar G₂ ℂ ≃ AddChar G₁ ℂ :=
      { toFun := fun ψ => ψ.compAddMonoidHom e.toAddMonoidHom
        invFun := fun ψ => ψ.compAddMonoidHom e.symm.toAddMonoidHom
        left_inv := fun ψ => by ext b; simp
        right_inv := fun ψ => by ext a; simp }
    have hcoeff_g : ∀ ψ : AddChar G₂ ℂ, fourierCoeff g ψ = fourierCoeff f (charEquiv ψ) := by
      intro ψ
      unfold fourierCoeff
      refine Fintype.sum_equiv e.symm.toEquiv _ _ fun b => ?_
      simp [g, charEquiv]
    have h0_eq : charEquiv 0 = 0 := by ext a; simp [charEquiv]
    have h0_g : fourierCoeff g 0 ≠ 0 := by rwa [hcoeff_g 0, h0_eq]
    have hsum_g : ∑ ψ : AddChar G₂ ℂ, ‖fourierCoeff g ψ‖ =
        ∑ ψ : AddChar G₁ ℂ, ‖fourierCoeff f ψ‖ :=
      Fintype.sum_equiv charEquiv _ _ fun ψ => by rw [hcoeff_g]
    have hcard_S : (S.image e).card = S.card := Finset.card_image_of_injective S e.injective
    have hcard_G : Fintype.card G₂ = Fintype.card G₁ := Fintype.card_congr e.symm.toEquiv
    calc
      sh (S.image e) ≤ shWeight (S.image e) g := sh_le_of_witness g hsupp_g h0_g
      _ = shWeight S f := by
        unfold shWeight
        rw [hcard_S, hcard_G, hsum_g, hcoeff_g 0, h0_eq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.image_empty, sh_empty, sh_empty]

/-- Invariance of `sh` under group isomorphisms `e : G₁ ≃+ G₂`. -/
theorem sh_equiv {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (e : G₁ ≃+ G₂) (S : Finset G₁) :
    sh (S.image e) = sh S := by
  apply le_antisymm (sh_equiv_le e S)
  have hback : (S.image e).image e.symm = S := by ext x; simp
  calc
    sh S = sh ((S.image e).image e.symm) := by rw [hback]
    _ ≤ sh (S.image e) := sh_equiv_le e.symm (S.image e)

/-- Equivalence between `AddChar (G₁ × G₂) ℂ` and `AddChar G₁ ℂ × AddChar G₂ ℂ`. -/
def addCharProdEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂] :
    AddChar (G₁ × G₂) ℂ ≃ AddChar G₁ ℂ × AddChar G₂ ℂ where
  toFun ψ := (ψ.compAddMonoidHom (AddMonoidHom.inl G₁ G₂),
              ψ.compAddMonoidHom (AddMonoidHom.inr G₁ G₂))
  invFun p :=
    { toFun := fun x => p.1 x.1 * p.2 x.2
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
        ring }
  left_inv ψ := by
    ext ⟨x, y⟩
    have hxy : (x, y) = (x, (0 : G₂)) + ((0 : G₁), y) := by simp
    conv_rhs => rw [hxy, AddChar.map_add_eq_mul]
    rfl
  right_inv p := by ext x <;> simp

/-- Theorem 4 (Multiplicativity): `sh (S₁ ×ˢ S₂) ≤ sh S₁ * sh S₂`. -/
theorem sh_prod_le {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (S₁ : Finset G₁) (S₂ : Finset G₂) :
    sh (S₁ ×ˢ S₂) ≤ sh S₁ * sh S₂ := by
  by_cases h₁ : S₁.Nonempty
  · by_cases h₂ : S₂.Nonempty
    · have hpair : ∀ r₁ ∈ shSet S₁, ∀ r₂ ∈ shSet S₂, sh (S₁ ×ˢ S₂) ≤ r₁ * r₂ := by
        rintro r₁ ⟨f₁, hsupp₁, h0₁, rfl⟩ r₂ ⟨f₂, hsupp₂, h0₂, rfl⟩
        let f : G₁ × G₂ → ℂ := fun p => f₁ p.1 * f₂ p.2
        have hsupp : IsSupportedOn f (S₁ ×ˢ S₂) := by
          intro p hp
          rw [Finset.mem_product, not_and_or] at hp
          rcases hp with h | h
          · simp [f, hsupp₁ p.1 h]
          · simp [f, hsupp₂ p.2 h]
        have hcoeff : ∀ ψ₁ : AddChar G₁ ℂ, ∀ ψ₂ : AddChar G₂ ℂ,
            fourierCoeff f (addCharProdEquiv.symm (ψ₁, ψ₂)) =
              fourierCoeff f₁ ψ₁ * fourierCoeff f₂ ψ₂ := by
          intro ψ₁ ψ₂
          unfold fourierCoeff
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [f, addCharProdEquiv, Equiv.coe_fn_symm_mk, AddChar.coe_mk,
            Prod.fst_neg, Prod.snd_neg]
          ring
        have h0_eq : addCharProdEquiv.symm ((0 : AddChar G₁ ℂ), (0 : AddChar G₂ ℂ)) = 0 := by
          ext ⟨x, y⟩; simp [addCharProdEquiv]
        have h0 : fourierCoeff f 0 ≠ 0 := by
          rw [← h0_eq, hcoeff]; exact mul_ne_zero h0₁ h0₂
        have hsum : ∑ ψ : AddChar (G₁ × G₂) ℂ, ‖fourierCoeff f ψ‖ =
            (∑ ψ₁ : AddChar G₁ ℂ, ‖fourierCoeff f₁ ψ₁‖) *
              (∑ ψ₂ : AddChar G₂ ℂ, ‖fourierCoeff f₂ ψ₂‖) := by
          have h1 : ∑ ψ : AddChar (G₁ × G₂) ℂ, ‖fourierCoeff f ψ‖ =
              ∑ p : AddChar G₁ ℂ × AddChar G₂ ℂ, ‖fourierCoeff f (addCharProdEquiv.symm p)‖ :=
            Fintype.sum_equiv addCharProdEquiv _ _ (fun ψ => by simp)
          rw [h1, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ψ₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ₂ _ => by rw [hcoeff, norm_mul]
        calc
          sh (S₁ ×ˢ S₂) ≤ shWeight (S₁ ×ˢ S₂) f := sh_le_of_witness f hsupp h0
          _ = shWeight S₁ f₁ * shWeight S₂ f₂ := by
            unfold shWeight
            rw [Finset.card_product, Fintype.card_prod, hsum, ← h0_eq, hcoeff, norm_mul]
            push_cast
            ring
      have hstep1 : ∀ r₁ ∈ shSet S₁, sh (S₁ ×ˢ S₂) ≤ r₁ * sh S₂ := by
        intro r₁ hr₁
        rcases hr₁ with ⟨f₁, hsupp₁, h0₁, rfl⟩
        rcases (shWeight_nonneg S₁ f₁).eq_or_lt with hr0 | hrpos
        · obtain ⟨r₂, hr₂⟩ := shSet_nonempty_of_nonempty h₂
          have hle0 := hpair (shWeight S₁ f₁) ⟨f₁, hsupp₁, h0₁, rfl⟩ r₂ hr₂
          simpa [← hr0] using hle0
        · rw [← div_le_iff₀' hrpos]
          refine le_csInf (shSet_nonempty_of_nonempty h₂) fun r₂ hr₂ => ?_
          rw [div_le_iff₀' hrpos]
          exact hpair (shWeight S₁ f₁) ⟨f₁, hsupp₁, h0₁, rfl⟩ r₂ hr₂
      rcases (sh_nonneg S₂).eq_or_lt with hs0 | hspos
      · obtain ⟨r₁, hr₁⟩ := shSet_nonempty_of_nonempty h₁
        simpa [← hs0] using hstep1 r₁ hr₁
      · rw [← div_le_iff₀ hspos]
        refine le_csInf (shSet_nonempty_of_nonempty h₁) fun r₁ hr₁ => ?_
        rw [div_le_iff₀ hspos]
        exact hstep1 r₁ hr₁
    · rw [Finset.not_nonempty_iff_eq_empty.mp h₂, Finset.product_empty, sh_empty, sh_empty, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h₁, Finset.empty_product, sh_empty, sh_empty, zero_mul]

/-- Multiplicativity of `sh` for coordinate-wise products in `Fin m → G`. -/
theorem sh_pi_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∀ {m : ℕ} (S : Fin m → Finset G),
      sh (Fintype.piFinset S) ≤ ∏ i : Fin m, sh (S i)
  | 0, S => by
    have huniv : Fintype.piFinset S = (Finset.univ : Finset (Fin 0 → G)) := by ext x; simp
    simpa [huniv] using (sh_univ_le_one (G := Fin 0 → G))
  | m + 1, S => by
    let e : (G × (Fin m → G)) ≃+ (Fin (m + 1) → G) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨a, g⟩ => by ext <;> simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_add' := fun ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have himg : (S 0 ×ˢ Fintype.piFinset (fun i : Fin m => S i.succ)).image e =
        Fintype.piFinset S := by
      ext f
      simp only [Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨a, g⟩, ⟨ha, hg⟩, rfl⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa [e] using ha
        · intro j; simpa [e] using hg j
      · intro hf
        refine ⟨(f 0, fun i => f i.succ), ⟨hf 0, fun i => hf i.succ⟩, ?_⟩
        ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
    rw [← himg, sh_equiv e, Fin.prod_univ_succ]
    calc
      sh (S 0 ×ˢ Fintype.piFinset (fun i : Fin m => S i.succ))
          ≤ sh (S 0) * sh (Fintype.piFinset (fun i : Fin m => S i.succ)) := sh_prod_le _ _
      _ ≤ sh (S 0) * ∏ i : Fin m, sh (S i.succ) :=
        mul_le_mul_of_nonneg_left (sh_pi_le (fun i : Fin m => S i.succ)) (sh_nonneg _)

end ProductAndEquiv

section ZModBoxes

/-- The discrete interval `{0, 1, ..., B - 1} ⊆ ZMod p`. -/
def zmodInterval (p B : ℕ) : Finset (ZMod p) :=
  (Finset.range B).image (Nat.cast : ℕ → ZMod p)

lemma card_zmodInterval {p B : ℕ} (hBp : B ≤ p) :
    (zmodInterval p B).card = B := by
  unfold zmodInterval
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have ha' : a % p = a := Nat.mod_eq_of_lt (lt_of_lt_of_le ha hBp)
  have hb' : b % p = b := Nat.mod_eq_of_lt (lt_of_lt_of_le hb hBp)
  have hval : (a : ZMod p).val = (b : ZMod p).val := congrArg ZMod.val hab
  rw [ZMod.val_natCast, ZMod.val_natCast, ha', hb'] at hval
  exact hval

/-- Theorem 5: Every interval `I_B = {0, ..., B - 1} ⊆ ZMod p` (`1 ≤ B ≤ p`) has `sh I_B ≤ 2`. -/
theorem sh_zmod_interval_le_two {p B : ℕ} [NeZero p] (hB1 : 1 ≤ B) (hBp : B ≤ p) :
    sh (zmodInterval p B) ≤ 2 := by
  let k : ℕ := (B - 1) / 2
  let T : Finset (ZMod p) := zmodInterval p (k + 1)
  have hk1 : k + 1 ≤ B := by omega
  have hB2 : B ≤ 2 * (k + 1) := by omega
  have hTcard : T.card = k + 1 := card_zmodInterval (le_trans hk1 hBp)
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; omega)
  let S' : Finset (ZMod p) := (zmodInterval p B).image (· + (-(k : ZMod p)))
  have hsub : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ - t₂ ∈ S' := by
    intro t₁ ht₁ t₂ ht₂
    dsimp only [T, zmodInterval] at ht₁ ht₂
    rw [Finset.mem_image] at ht₁ ht₂
    rcases ht₁ with ⟨a, ha, rfl⟩
    rcases ht₂ with ⟨b, hb, rfl⟩
    rw [Finset.mem_range] at ha hb
    refine Finset.mem_image.mpr ⟨((a + k - b : ℕ) : ZMod p), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨a + k - b, Finset.mem_range.mpr (by omega), rfl⟩
    · have hle : b ≤ a + k := by omega
      rw [Nat.cast_sub hle, Nat.cast_add]
      ring
  have hS'card : S'.card = B := by
    rw [Finset.card_image_of_injective _ (add_left_injective _), card_zmodInterval hBp]
  have hle : sh S' ≤ (S'.card : ℝ) / (T.card : ℝ) := sh_fejer_le hTne hsub
  rw [sh_translate, hS'card, hTcard] at hle
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  calc
    sh (zmodInterval p B) ≤ (B : ℝ) / ((k + 1 : ℕ) : ℝ) := hle
    _ ≤ 2 := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast hB2

/-- Coordinate box `{x : Fin m → ZMod p | x k ∈ I_B ∧ ∀ j > k, x j = 0}`. -/
def zmodBox (p m : ℕ) [NeZero p] (k : Fin m) (B : ℕ) : Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun x => x k ∈ zmodInterval p B ∧ ∀ j : Fin m, k < j → x j = 0

/-- Theorem 6: Every coordinate box `U` in `Fin m → ZMod p` (`1 ≤ B ≤ p`) satisfies `sh U ≤ 2`. -/
theorem sh_box_le_two {p m : ℕ} [NeZero p] (k : Fin m) {B : ℕ} (hB1 : 1 ≤ B) (hBp : B ≤ p) :
    sh (zmodBox p m k B) ≤ 2 := by
  let S : Fin m → Finset (ZMod p) := fun j =>
    if j < k then Finset.univ
    else if j = k then zmodInterval p B
    else {0}
  have hbox : zmodBox p m k B = Fintype.piFinset S := by
    ext x
    simp only [zmodBox, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hk, hgt⟩ j
      by_cases h1 : j < k
      · simp [S, h1]
      · by_cases h2 : j = k
        · subst h2; simp [S, hk]
        · have h3 : k < j := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          simp [S, h1, h2, hgt j h3]
    · intro h
      refine ⟨?_, ?_⟩
      · have hk := h k; simp [S] at hk; exact hk
      · intro j hj
        have h1 : ¬ j < k := not_lt.mpr (le_of_lt hj)
        have h2 : j ≠ k := ne_of_gt hj
        have hj' := h j
        simp [S, h1, h2] at hj'
        exact hj'
  rw [hbox]
  have hrest : ∏ j ∈ Finset.univ.erase k, sh (S j) ≤ 1 := by
    refine (Finset.prod_induction (fun j => sh (S j)) (fun x => 0 ≤ x ∧ x ≤ 1)
      (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩) (by norm_num) fun j hj => ?_).2
    refine ⟨sh_nonneg (S j), ?_⟩
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    by_cases h1 : j < k
    · simp only [S, h1, ↓reduceIte]
      exact sh_univ_le_one
    · simp only [S, h1, hne, ↓reduceIte]
      exact sh_singleton_zero_le_one
  have hk_le : sh (S k) ≤ 2 := by
    simp only [S, lt_irrefl, ↓reduceIte]
    exact sh_zmod_interval_le_two hB1 hBp
  calc
    sh (Fintype.piFinset S) ≤ ∏ j : Fin m, sh (S j) := sh_pi_le S
    _ = sh (S k) * ∏ j ∈ Finset.univ.erase k, sh (S j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => sh (S j)) (Finset.mem_univ k)).symm
    _ ≤ 2 * 1 :=
      mul_le_mul hk_le hrest (Finset.prod_nonneg fun j _ => sh_nonneg (S j)) (by norm_num)
    _ = 2 := mul_one 2

end ZModBoxes

end PicardWeil
