module

public import BarretoNaehrigUniqueness.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Nat.Totient

@[expose] public section
set_option autoImplicit false

namespace BarretoNaehrigUniqueness

open Polynomial

/-! ### Explicit Imaginary Quadratic Field `QuadField D ≅ ℚ(√(-D))` -/

/-- Concrete realization of the imaginary quadratic ring/field `ℚ(√(-D))` as pairs `(re, im) : ℚ × ℚ`
with multiplication `(a, b) * (c, d) = (a*c - D*b*d, a*d + b*c)`. -/
@[ext]
structure QuadField (D : ℕ) where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace QuadField

variable {D : ℕ}

def zero : QuadField D := ⟨0, 0⟩
def one : QuadField D := ⟨1, 0⟩
def add (x y : QuadField D) : QuadField D := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : QuadField D) : QuadField D := ⟨-x.re, -x.im⟩
def sub (x y : QuadField D) : QuadField D := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : QuadField D) : QuadField D :=
  ⟨x.re * y.re - (D : ℚ) * x.im * y.im, x.re * y.im + x.im * y.re⟩
def norm (x : QuadField D) : ℚ := x.re ^ 2 + (D : ℚ) * x.im ^ 2
def conj (x : QuadField D) : QuadField D := ⟨x.re, -x.im⟩
def inv (x : QuadField D) : QuadField D := ⟨x.re / x.norm, -x.im / x.norm⟩
def sqrtNeg (D : ℕ) : QuadField D := ⟨0, 1⟩

instance : Zero (QuadField D) := ⟨zero⟩
instance : One (QuadField D) := ⟨one⟩
instance : Add (QuadField D) := ⟨add⟩
instance : Neg (QuadField D) := ⟨neg⟩
instance : Sub (QuadField D) := ⟨sub⟩
instance : Mul (QuadField D) := ⟨mul⟩
instance : Inv (QuadField D) := ⟨inv⟩
instance : NatCast (QuadField D) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadField D) := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_re : (0 : QuadField D).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadField D).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadField D).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadField D).im = 0 := rfl
@[simp] lemma add_re (x y : QuadField D) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadField D) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadField D) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadField D) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadField D) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadField D) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadField D) :
    (x * y).re = x.re * y.re - (D : ℚ) * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadField D) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma conj_re (x : QuadField D) : (conj x).re = x.re := rfl
@[simp] lemma conj_im (x : QuadField D) : (conj x).im = -x.im := rfl
@[simp] lemma sqrtNeg_re : (sqrtNeg D).re = 0 := rfl
@[simp] lemma sqrtNeg_im : (sqrtNeg D).im = 1 := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QuadField D).re = (n : ℚ) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QuadField D).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : (z : QuadField D).re = (z : ℚ) := rfl
@[simp] lemma intCast_im (z : ℤ) : (z : QuadField D).im = 0 := rfl

instance : CommRing (QuadField D) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadField D).re = (OfNat.ofNat n : ℚ) := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadField D).im = 0 := rfl

lemma norm_eq_zero_iff [hD : Fact (0 < D)] (x : QuadField D) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold norm at h
    have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr hD.out
    have hre_sq : 0 ≤ x.re ^ 2 := sq_nonneg x.re
    have him_sq : 0 ≤ x.im ^ 2 := sq_nonneg x.im
    have hre0 : x.re ^ 2 = 0 := by nlinarith
    have him0 : x.im ^ 2 = 0 := by nlinarith
    ext
    · exact sq_eq_zero_iff.mp hre0
    · exact sq_eq_zero_iff.mp him0
  · rintro rfl; simp [norm]

instance [hD : Fact (0 < D)] : Field (QuadField D) where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg re h; norm_num at this⟩
  inv_zero := by ext <;> simp [Inv.inv, inv, norm]
  mul_inv_cancel a ha := by
    have hn : a.norm ≠ 0 := mt (norm_eq_zero_iff a).mp ha
    ext
    · simp only [mul_re, one_re, Inv.inv, inv]
      unfold norm at hn ⊢
      field_simp
      ring
    · simp only [mul_im, one_im, Inv.inv, inv]
      unfold norm at hn ⊢
      field_simp
      ring
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- Canonical ring embedding `ℚ →+* QuadField D`. -/
def ofRatHom (D : ℕ) : ℚ →+* QuadField D where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma ofRatHom_re (q : ℚ) : (ofRatHom D q).re = q := rfl
@[simp] lemma ofRatHom_im (q : ℚ) : (ofRatHom D q).im = 0 := rfl

@[simp] lemma ratCast_re [Fact (0 < D)] (q : ℚ) : (q : QuadField D).re = q := by
  rw [← map_ratCast (ofRatHom D) q]; rfl

@[simp] lemma ratCast_im [Fact (0 < D)] (q : ℚ) : (q : QuadField D).im = 0 := by
  rw [← map_ratCast (ofRatHom D) q]; rfl

@[simp] lemma ofNat_re_field [Fact (0 < D)] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadField D).re = (OfNat.ofNat n : ℚ) := rfl

@[simp] lemma ofNat_im_field [Fact (0 < D)] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadField D).im = 0 := rfl

lemma ofRatHom_injective (D : ℕ) : Function.Injective (ofRatHom D) := by
  intro a b h
  exact congrArg re h

/-- Conjugation automorphism `a + b√(-D) ↦ a - b√(-D)` on `QuadField D`. -/
def conjEquiv (D : ℕ) : QuadField D ≃+* QuadField D where
  toFun := conj
  invFun := conj
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp; ring
  map_add' a b := by
    ext
    · simp
    · simp; ring

@[simp] lemma conjEquiv_apply (x : QuadField D) : conjEquiv D x = conj x := rfl

@[simp] lemma conjEquiv_conjEquiv (x : QuadField D) : conjEquiv D (conjEquiv D x) = x := by
  ext <;> simp

lemma conjEquiv_ofRat (q : ℚ) : conjEquiv D (ofRatHom D q) = ofRatHom D q := by
  ext <;> simp

lemma sqrtNeg_sq (D : ℕ) : (sqrtNeg D) ^ 2 = - (ofRatHom D D) := by
  rw [sq]; ext <;> simp

lemma sqrtNeg_ne_zero (D : ℕ) : sqrtNeg D ≠ 0 := by
  intro h; have := congrArg im h; norm_num at this

lemma conj_sqrtNeg (D : ℕ) : conjEquiv D (sqrtNeg D) = - sqrtNeg D := by
  ext <;> simp

lemma eq_ofRat_add_sqrtNeg (x : QuadField D) :
    x = ofRatHom D x.re + ofRatHom D x.im * sqrtNeg D := by
  ext <;> simp

/-- Map a rational polynomial to `Polynomial (QuadField D)`. -/
noncomputable def mapRat (D : ℕ) (p : Polynomial ℚ) : Polynomial (QuadField D) :=
  p.map (ofRatHom D)

/-- Coefficientwise conjugation on `Polynomial (QuadField D)`. -/
noncomputable def conjPoly (D : ℕ) (P : Polynomial (QuadField D)) : Polynomial (QuadField D) :=
  P.map (conjEquiv D).toRingHom

/-- Real part polynomial of `P : Polynomial (QuadField D)`. -/
noncomputable def rePoly (D : ℕ) (P : Polynomial (QuadField D)) : Polynomial ℚ :=
  (Finset.range (P.natDegree + 1)).sum fun i => C (P.coeff i).re * X ^ i

/-- Imaginary part polynomial of `P : Polynomial (QuadField D)`. -/
noncomputable def imPoly (D : ℕ) (P : Polynomial (QuadField D)) : Polynomial ℚ :=
  (Finset.range (P.natDegree + 1)).sum fun i => C (P.coeff i).im * X ^ i

@[simp] lemma coeff_rePoly (P : Polynomial (QuadField D)) (i : ℕ) :
    (rePoly D P).coeff i = (P.coeff i).re := by
  unfold rePoly
  change (Polynomial.lcoeff ℚ i)
    (∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j).re * X ^ j) = (P.coeff i).re
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  by_cases hi : i < P.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · have hlt : P.natDegree < i := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_re]
    · intro j hj
      have hjlt : j < P.natDegree + 1 := Finset.mem_range.mp hj
      have hne : i ≠ j := by omega
      simp [hne]

@[simp] lemma coeff_imPoly (P : Polynomial (QuadField D)) (i : ℕ) :
    (imPoly D P).coeff i = (P.coeff i).im := by
  unfold imPoly
  change (Polynomial.lcoeff ℚ i)
    (∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j).im * X ^ j) = (P.coeff i).im
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
  by_cases hi : i < P.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [Finset.sum_eq_zero]
    · have hlt : P.natDegree < i := by omega
      rw [coeff_eq_zero_of_natDegree_lt hlt, zero_im]
    · intro j hj
      have hjlt : j < P.natDegree + 1 := Finset.mem_range.mp hj
      have hne : i ≠ j := by omega
      simp [hne]

lemma eq_mapRat_rePoly_add_imPoly (P : Polynomial (QuadField D)) :
    P = mapRat D (rePoly D P) + C (sqrtNeg D) * mapRat D (imPoly D P) := by
  ext i <;> simp [mapRat]

lemma mapRat_injective (D : ℕ) : Function.Injective (mapRat D) :=
  Polynomial.map_injective (ofRatHom D) (ofRatHom_injective D)

@[simp] lemma mapRat_natDegree (p : Polynomial ℚ) : (mapRat D p).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (ofRatHom_injective D) p

@[simp] lemma mapRat_C (q : ℚ) : mapRat D (C q) = C (ofRatHom D q) :=
  Polynomial.map_C (ofRatHom D)

@[simp] lemma mapRat_X : mapRat D X = X :=
  Polynomial.map_X (ofRatHom D)

@[simp] lemma mapRat_add (p q : Polynomial ℚ) : mapRat D (p + q) = mapRat D p + mapRat D q :=
  Polynomial.map_add (ofRatHom D)

@[simp] lemma mapRat_sub (p q : Polynomial ℚ) : mapRat D (p - q) = mapRat D p - mapRat D q :=
  Polynomial.map_sub (ofRatHom D)

@[simp] lemma mapRat_mul (p q : Polynomial ℚ) : mapRat D (p * q) = mapRat D p * mapRat D q :=
  Polynomial.map_mul (ofRatHom D)

@[simp] lemma mapRat_pow (p : Polynomial ℚ) (n : ℕ) : mapRat D (p ^ n) = (mapRat D p) ^ n :=
  Polynomial.map_pow (ofRatHom D) n

@[simp] lemma mapRat_comp (p q : Polynomial ℚ) :
    mapRat D (p.comp q) = (mapRat D p).comp (mapRat D q) :=
  Polynomial.map_comp (ofRatHom D) p q

@[simp] lemma mapRat_one : mapRat D 1 = 1 := Polynomial.map_one (ofRatHom D)
@[simp] lemma mapRat_zero : mapRat D 0 = 0 := Polynomial.map_zero (ofRatHom D)

@[simp] lemma mapRat_natCast (n : ℕ) : mapRat D (n : Polynomial ℚ) = (n : Polynomial (QuadField D)) :=
  Polynomial.map_natCast (ofRatHom D) n

@[simp] lemma mapRat_ofNat (n : ℕ) [n.AtLeastTwo] :
    mapRat D (OfNat.ofNat n) = OfNat.ofNat n :=
  Polynomial.map_ofNat (ofRatHom D) n

@[simp] lemma rePoly_mapRat (p : Polynomial ℚ) : rePoly D (mapRat D p) = p := by
  ext i; simp [mapRat]

@[simp] lemma imPoly_mapRat (p : Polynomial ℚ) : imPoly D (mapRat D p) = 0 := by
  ext i; simp [mapRat]

@[simp] lemma conjPoly_mapRat (p : Polynomial ℚ) : conjPoly D (mapRat D p) = mapRat D p := by
  ext i <;> simp [conjPoly, mapRat]

@[simp] lemma conjPoly_conjPoly (P : Polynomial (QuadField D)) :
    conjPoly D (conjPoly D P) = P := by
  ext i <;> simp [conjPoly]

@[simp] lemma conjPoly_mul (P Q : Polynomial (QuadField D)) :
    conjPoly D (P * Q) = conjPoly D P * conjPoly D Q :=
  Polynomial.map_mul (conjEquiv D).toRingHom

@[simp] lemma conjPoly_add (P Q : Polynomial (QuadField D)) :
    conjPoly D (P + Q) = conjPoly D P + conjPoly D Q :=
  Polynomial.map_add (conjEquiv D).toRingHom

@[simp] lemma conjPoly_sub (P Q : Polynomial (QuadField D)) :
    conjPoly D (P - Q) = conjPoly D P - conjPoly D Q :=
  Polynomial.map_sub (conjEquiv D).toRingHom

@[simp] lemma conjPoly_C (z : QuadField D) :
    conjPoly D (C z) = C (conjEquiv D z) :=
  Polynomial.map_C (conjEquiv D).toRingHom

@[simp] lemma conjPoly_natDegree (P : Polynomial (QuadField D)) :
    (conjPoly D P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (conjEquiv D).injective P

lemma conjPoly_monic {P : Polynomial (QuadField D)} (hP : P.Monic) :
    (conjPoly D P).Monic :=
  hP.map (conjEquiv D).toRingHom

noncomputable def conjPolyEquiv (D : ℕ) :
    Polynomial (QuadField D) ≃+* Polynomial (QuadField D) where
  toFun := conjPoly D
  invFun := conjPoly D
  left_inv := conjPoly_conjPoly
  right_inv := conjPoly_conjPoly
  map_mul' := conjPoly_mul
  map_add' := conjPoly_add

lemma conjPoly_irreducible {P : Polynomial (QuadField D)} (hP : Irreducible P) :
    Irreducible (conjPoly D P) :=
  (MulEquiv.irreducible_iff (conjPolyEquiv D).toMulEquiv).mpr hP

lemma conjPoly_dvd_conjPoly {P Q : Polynomial (QuadField D)} (h : P ∣ Q) :
    conjPoly D P ∣ conjPoly D Q := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨conjPoly D u, by rw [conjPoly_mul]⟩

lemma conjPoly_eq_self_iff (P : Polynomial (QuadField D)) :
    conjPoly D P = P ↔ P = mapRat D (rePoly D P) := by
  constructor
  · intro h
    ext i
    · simp [mapRat]
    · have hi := congrArg (fun Q => Q.coeff i) h
      simp only [conjPoly, coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        conjEquiv_apply] at hi
      have him : (P.coeff i).im = 0 := by
        have := congrArg im hi
        simp only [conj_im] at this
        linarith
      simp [mapRat, him]
  · intro h; rw [h, conjPoly_mapRat]

lemma mul_conjPoly_eq_mapRat (P : Polynomial (QuadField D)) :
    P * conjPoly D P = mapRat D (rePoly D (P * conjPoly D P)) := by
  apply (conjPoly_eq_self_iff _).mp
  rw [conjPoly_mul, conjPoly_conjPoly, mul_comm]

/-- Divisibility of rational polynomials reflects from `QuadField D[X]` back to `ℚ[X]`. -/
lemma mapRat_dvd_mapRat_iff [Fact (0 < D)] {a b : Polynomial ℚ} :
    mapRat D a ∣ mapRat D b ↔ a ∣ b := by
  constructor
  · intro hdvd
    by_cases ha : a = 0
    · subst ha
      rw [mapRat_zero, zero_dvd_iff] at hdvd
      have hb : b = 0 := mapRat_injective D (by simpa using hdvd)
      rw [hb]
    · by_cases ha0 : a.natDegree = 0
      · have hu : IsUnit a := by
          rw [eq_C_of_natDegree_eq_zero ha0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
            intro hc; apply ha; rw [eq_C_of_natDegree_eq_zero ha0, hc, map_zero]))
        exact hu.dvd
      · have hdiv := EuclideanDomain.div_add_mod b a
        set q := b / a
        set rem := b % a
        have hrem_dvd : mapRat D a ∣ mapRat D rem := by
          have h1 : mapRat D rem = mapRat D b - mapRat D a * mapRat D q := by
            rw [← mapRat_mul, ← mapRat_sub]
            congr 1
            linear_combination hdiv
          rw [h1]
          exact dvd_sub hdvd (dvd_mul_right _ _)
        have hrem_zero : rem = 0 := by
          by_contra hne
          have hlt : rem.natDegree < a.natDegree :=
            Polynomial.natDegree_mod_lt b ha0
          have hle : (mapRat D a).natDegree ≤ (mapRat D rem).natDegree :=
            Polynomial.natDegree_le_of_dvd hrem_dvd (by
              intro h0; exact hne (mapRat_injective D (by simpa using h0)))
          rw [mapRat_natDegree, mapRat_natDegree] at hle
          omega
        refine ⟨q, ?_⟩
        linear_combination hdiv.symm + hrem_zero
  · rintro ⟨u, rfl⟩
    exact ⟨mapRat D u, mapRat_mul a u⟩

/-- If a monic polynomial `M` divides `P` and `P.natDegree ≤ M.natDegree`, then
`P = C (P.coeff M.natDegree) * M`. -/
lemma eq_C_mul_of_dvd_monic_of_natDegree_le {F : Type*} [Field F] {M P : Polynomial F}
    (hM : M.Monic) (hdvd : M ∣ P) (hdeg : P.natDegree ≤ M.natDegree) :
    P = C (P.coeff M.natDegree) * M := by
  obtain ⟨u, rfl⟩ := hdvd
  by_cases hu : u = 0
  · simp [hu]
  · have hdeg_mul : (M * u).natDegree = M.natDegree + u.natDegree :=
      natDegree_mul hM.ne_zero hu
    have hu0 : u.natDegree = 0 := by omega
    have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu0
    have hcoeff : (M * u).coeff M.natDegree = u.coeff 0 := by
      calc (M * u).coeff M.natDegree
          = (C (u.coeff 0) * M).coeff M.natDegree := by rw [← huC, mul_comm]
        _ = u.coeff 0 * M.coeff M.natDegree := coeff_C_mul _
        _ = u.coeff 0 * M.leadingCoeff := rfl
        _ = u.coeff 0 := by rw [hM.leadingCoeff, mul_one]
    rw [hcoeff, ← huC, mul_comm]

/-- If `r : Polynomial ℚ` is irreducible over `ℚ` with `0 < r.natDegree`, and `mapRat D r`
is reducible over `QuadField D`, then `mapRat D r` splits as `C r.leadingCoeff * M * conjPoly M`
for a monic irreducible `M` of degree `r.natDegree / 2`. -/
theorem factor_real_irred [Fact (0 < D)] {r : Polynomial ℚ}
    (hr_irred : Irreducible r) (hr_pos : 0 < r.natDegree)
    (hred : ¬ Irreducible (mapRat D r)) :
    ∃ M : Polynomial (QuadField D), M.Monic ∧ Irreducible M ∧
      2 * M.natDegree = r.natDegree ∧
      mapRat D r = C (ofRatHom D r.leadingCoeff) * M * conjPoly D M := by
  have hr_ne : r ≠ 0 := hr_irred.ne_zero
  have hmr_ne : mapRat D r ≠ 0 := by
    intro h0; exact hr_ne (mapRat_injective D (by simpa using h0))
  have hmr_not_unit : ¬ IsUnit (mapRat D r) := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [mapRat_natDegree] at h0
    omega
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨A, B, hAB, hAu, hBu⟩ := hred hmr_not_unit
  have hA_ne : A ≠ 0 := by rintro rfl; simp [hmr_ne] at hAB
  have hB_ne : B ≠ 0 := by rintro rfl; simp [hmr_ne] at hAB
  have hA_pos : 0 < A.natDegree := by
    by_contra h0
    have hA0 : A.natDegree = 0 := by omega
    apply hAu
    rw [eq_C_of_natDegree_eq_zero hA0]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro hc; apply hA_ne; rw [eq_C_of_natDegree_eq_zero hA0, hc, map_zero]))
  have hB_pos : 0 < B.natDegree := by
    by_contra h0
    have hB0 : B.natDegree = 0 := by omega
    apply hBu
    rw [eq_C_of_natDegree_eq_zero hB0]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro hc; apply hB_ne; rw [eq_C_of_natDegree_eq_zero hB0, hc, map_zero]))
  have hA_lt : A.natDegree < r.natDegree := by
    have := congrArg natDegree hAB
    rw [mapRat_natDegree, natDegree_mul hA_ne hB_ne] at this
    omega
  obtain ⟨M₀, hM₀_irred, hM₀_dvd_A⟩ := WfDvdMonoid.exists_irreducible_factor hAu hA_ne
  set M := C M₀.leadingCoeff⁻¹ * M₀
  have hM₀_lc : M₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hM₀_irred.ne_zero
  have hM_monic : M.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hM₀_lc]
  have hM_irred : Irreducible M := by
    have hU : IsUnit (C M₀.leadingCoeff⁻¹) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hM₀_lc))
    have hassoc : Associated M₀ M := ⟨hU.unit, mul_comm _ _⟩
    exact hassoc.irreducible hM₀_irred
  have hM_dvd_A : M ∣ A := dvd_trans (by
    refine ⟨C M₀.leadingCoeff, ?_⟩
    dsimp [M]
    rw [mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hM₀_lc, map_one, one_mul]) hM₀_dvd_A
  have hM_dvd_r : M ∣ mapRat D r := dvd_trans hM_dvd_A ⟨B, hAB⟩
  have hM_pos : 0 < M.natDegree := by
    by_contra h0
    have hM0 : M.natDegree = 0 := by omega
    apply hM_irred.not_isUnit
    rw [eq_C_of_natDegree_eq_zero hM0]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro hc; apply hM_irred.ne_zero; rw [eq_C_of_natDegree_eq_zero hM0, hc, map_zero]))
  have hM_lt : M.natDegree < r.natDegree :=
    lt_of_le_of_lt (natDegree_le_of_dvd hM_dvd_A hA_ne) hA_lt
  have hconj_dvd_r : conjPoly D M ∣ mapRat D r := by
    rw [← conjPoly_mapRat r]
    exact conjPoly_dvd_conjPoly hM_dvd_r
  have hconj_monic : (conjPoly D M).Monic := conjPoly_monic hM_monic
  have hconj_irred : Irreducible (conjPoly D M) := conjPoly_irreducible hM_irred
  have hM_ne_conj : M ≠ conjPoly D M := by
    intro heq
    have hreal : M = mapRat D (rePoly D M) := (conjPoly_eq_self_iff M).mp heq.symm
    have hMdeg_eq : M.natDegree = (rePoly D M).natDegree := by
      conv_lhs => rw [hreal]
      rw [mapRat_natDegree]
    have hdvd_rat : rePoly D M ∣ r := by
      rw [← mapRat_dvd_mapRat_iff (D := D), ← hreal]
      exact hM_dvd_r
    obtain ⟨u, hu⟩ := hdvd_rat
    rcases hr_irred.isUnit_or_isUnit hu with h1 | h2
    · have h0 := natDegree_eq_zero_of_isUnit h1
      omega
    · have hu_deg := natDegree_eq_zero_of_isUnit h2
      have hre_ne : rePoly D M ≠ 0 := by
        intro h0; apply hM_irred.ne_zero; rw [hreal, h0, mapRat_zero]
      have hu_ne : u ≠ 0 := h2.ne_zero
      have hdeg := congrArg natDegree hu
      rw [natDegree_mul hre_ne hu_ne, hu_deg, add_zero] at hdeg
      omega
  have hcop : IsCoprime M (conjPoly D M) := by
    rw [hM_irred.coprime_iff_not_dvd]
    intro hdvd
    have hdeg_le : (conjPoly D M).natDegree ≤ M.natDegree := by rw [conjPoly_natDegree]
    have heq := eq_C_mul_of_dvd_monic_of_natDegree_le hM_monic hdvd hdeg_le
    have hlc : (conjPoly D M).coeff M.natDegree = 1 := by
      rw [← conjPoly_natDegree M, ← leadingCoeff, hconj_monic.leadingCoeff]
    rw [hlc, map_one, one_mul] at heq
    exact hM_ne_conj heq.symm
  have hprod_dvd : M * conjPoly D M ∣ mapRat D r :=
    hcop.mul_dvd hM_dvd_r hconj_dvd_r
  set g := rePoly D (M * conjPoly D M)
  have hprod_eq : M * conjPoly D M = mapRat D g := mul_conjPoly_eq_mapRat M
  have hg_dvd : g ∣ r := by
    rw [← mapRat_dvd_mapRat_iff (D := D), ← hprod_eq]
    exact hprod_dvd
  have hg_deg : g.natDegree = 2 * M.natDegree := by
    have := congrArg natDegree hprod_eq
    rw [mapRat_natDegree, natDegree_mul hM_irred.ne_zero hconj_irred.ne_zero,
        conjPoly_natDegree] at this
    omega
  obtain ⟨u, hu⟩ := hg_dvd
  rcases hr_irred.isUnit_or_isUnit hu with hgu | huu
  · have h0 := natDegree_eq_zero_of_isUnit hgu
    omega
  · have hu_deg := natDegree_eq_zero_of_isUnit huu
    have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu_deg
    have hg_monic : g.Monic := by
      have hm : (mapRat D g).Monic := by
        rw [← hprod_eq]; exact hM_monic.mul hconj_monic
      rw [Monic, leadingCoeff, ← mapRat_natDegree (D := D) g]
      have h1 : (mapRat D g).coeff (mapRat D g).natDegree = 1 := hm.leadingCoeff
      rw [mapRat, coeff_map] at h1
      exact ofRatHom_injective D (by simpa [mapRat_natDegree] using h1)
    have hr_deg : r.natDegree = g.natDegree := by
      have hg_ne : g ≠ 0 := hg_monic.ne_zero
      have hu_ne : u ≠ 0 := huu.ne_zero
      rw [hu, natDegree_mul hg_ne hu_ne, hu_deg, add_zero]
    have huc : u.coeff 0 = r.leadingCoeff := by
      calc u.coeff 0 = (C (u.coeff 0)).leadingCoeff := (leadingCoeff_C _).symm
        _ = g.leadingCoeff * (C (u.coeff 0)).leadingCoeff := by rw [hg_monic.leadingCoeff, one_mul]
        _ = (g * C (u.coeff 0)).leadingCoeff := (leadingCoeff_mul _ _).symm
        _ = r.leadingCoeff := by rw [← huC, ← hu]
    refine ⟨M, hM_monic, hM_irred, by omega, ?_⟩
    calc mapRat D r = mapRat D (g * C (u.coeff 0)) := by rw [hu, ← huC]
      _ = mapRat D g * C (ofRatHom D r.leadingCoeff) := by rw [mapRat_mul, mapRat_C, huc]
      _ = M * conjPoly D M * C (ofRatHom D r.leadingCoeff) := by rw [← hprod_eq]
      _ = C (ofRatHom D r.leadingCoeff) * M * conjPoly D M := by ring

/-! ### Universal Splitting of `f.r` over `QuadField D` -/

lemma family_order_factor {k D : ℕ} (f : IdealPairingFamily k D) :
    mapRat D ((4 : Polynomial ℚ) * (f.q + 1 - f.t)) =
      (mapRat D (f.t - 2) + C (sqrtNeg D) * mapRat D f.y) *
      (mapRat D (f.t - 2) - C (sqrtNeg D) * mapRat D f.y) := by
  rw [f.four_mul_order_eq, mapRat_add, mapRat_pow, mapRat_mul, mapRat_pow, mapRat_natCast]
  have hsq : C (sqrtNeg D) ^ 2 = - (D : Polynomial (QuadField D)) := by
    rw [← map_pow, sqrtNeg_sq]
    have hD' : ofRatHom D (D : ℚ) = (D : QuadField D) := by
      ext <;> simp
    rw [hD', map_neg, map_natCast]
  linear_combination (mapRat D f.y) ^ 2 * hsq

/-- For ANY `IdealPairingFamily k D` of ANY degree, `mapRat D f.r` splits over `QuadField D`
as `C r.leadingCoeff * M * conjPoly M` with `M` monic irreducible of degree `r.natDegree / 2`. -/
theorem family_r_splits {k D : ℕ} [Fact (0 < D)] (f : IdealPairingFamily k D) :
    ∃ M : Polynomial (QuadField D), M.Monic ∧ Irreducible M ∧
      2 * M.natDegree = f.r.natDegree ∧
      mapRat D f.r = C (ofRatHom D f.r.leadingCoeff) * M * conjPoly D M := by
  apply factor_real_irred f.hr_irred f.hr_deg_pos
  intro hirred
  have hdvd : mapRat D f.r ∣ mapRat D ((4 : Polynomial ℚ) * (f.q + 1 - f.t)) := by
    rw [mapRat_dvd_mapRat_iff]
    exact dvd_mul_of_dvd_right f.hr_dvd_order _
  rw [family_order_factor f] at hdvd
  have hprime : Prime (mapRat D f.r) := hirred.prime
  have hdeg_lt : ∀ s : ℚ, s = 1 ∨ s = -1 →
      (mapRat D (f.t - 2) + C (ofRatHom D s * sqrtNeg D) * mapRat D f.y).natDegree <
        (mapRat D f.r).natDegree := by
    intro s _
    rw [mapRat_natDegree]
    have h1 : (mapRat D (f.t - 2)).natDegree < f.r.natDegree := by
      rw [mapRat_natDegree]
      calc (f.t - 2).natDegree
          ≤ max f.t.natDegree (2 : Polynomial ℚ).natDegree := natDegree_sub_le _ _
        _ = f.t.natDegree := by simp
        _ < f.r.natDegree := f.t_natDegree_lt_r
    have h2 : (C (ofRatHom D s * sqrtNeg D) * mapRat D f.y).natDegree < f.r.natDegree := by
      calc (C (ofRatHom D s * sqrtNeg D) * mapRat D f.y).natDegree
          ≤ (C (ofRatHom D s * sqrtNeg D)).natDegree + (mapRat D f.y).natDegree :=
            natDegree_mul_le
        _ = 0 + f.y.natDegree := by rw [natDegree_C, mapRat_natDegree]
        _ = f.y.natDegree := zero_add _
        _ < f.r.natDegree := f.y_natDegree_lt_r
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt h1 h2)
  have hne : ∀ s : ℚ, s ≠ 0 →
      mapRat D (f.t - 2) + C (ofRatHom D s * sqrtNeg D) * mapRat D f.y ≠ 0 := by
    intro s hs h0
    have him := congrArg (imPoly D) h0
    have him_lhs : imPoly D (mapRat D (f.t - 2) + C (ofRatHom D s * sqrtNeg D) * mapRat D f.y) =
        C s * f.y := by
      ext i
      simp only [coeff_imPoly, coeff_add, coeff_C_mul, mapRat, coeff_map, add_im,
        ofRatHom_im, mul_im, ofRatHom_re, sqrtNeg_im, sqrtNeg_re]
      ring
    have him_rhs : imPoly D (0 : Polynomial (QuadField D)) = 0 := by
      ext i; simp
    rw [him_lhs, him_rhs] at him
    rcases mul_eq_zero.mp him with hC | hy
    · exact hs (C_eq_zero.mp hC)
    · exact f.y_ne_zero hy
  rcases hprime.dvd_or_dvd hdvd with hplus | hminus
  · have hlt := hdeg_lt 1 (Or.inl rfl)
    have hnz := hne 1 one_ne_zero
    simp only [map_one, one_mul] at hlt hnz
    have hle := natDegree_le_of_dvd hplus hnz
    omega
  · have hlt := hdeg_lt (-1) (Or.inr rfl)
    have hnz := hne (-1) (by norm_num)
    have hrew : mapRat D (f.t - 2) + C (ofRatHom D (-1) * sqrtNeg D) * mapRat D f.y =
        mapRat D (f.t - 2) - C (sqrtNeg D) * mapRat D f.y := by
      rw [map_neg, map_one, neg_one_mul, map_neg]; ring
    rw [hrew] at hlt hnz
    have hle := natDegree_le_of_dvd hminus hnz
    omega

end QuadField

/-! ### Theorem A1: Nonexistence for `k = 1` and `k = 2` (All Degrees) -/

/-- **Theorem A1 (`k = 1`):** No ideal pairing-friendly family of any degree exists for `k = 1`. -/
theorem theorem_A1_k_eq_one {D : ℕ} (f : IdealPairingFamily 1 D) : False := by
  have hdvd : f.r ∣ f.t - 2 := by
    have h := f.hr_dvd_cyclo
    rw [cyclotomic_1] at h
    have hcomp : (X - 1 : Polynomial ℚ).comp (f.t - 1) = f.t - 2 := by
      simp only [sub_comp, X_comp, one_comp]; ring
    rwa [hcomp] at h
  have ht2 : f.t - 2 = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hdvd hne
    have hlt : (f.t - 2).natDegree < f.r.natDegree := by
      calc (f.t - 2).natDegree
          ≤ max f.t.natDegree (2 : Polynomial ℚ).natDegree := natDegree_sub_le _ _
        _ = f.t.natDegree := by simp
        _ < f.r.natDegree := f.t_natDegree_lt_r
    omega
  have hr_dvd_Dy2 : f.r ∣ (D : Polynomial ℚ) * f.y ^ 2 := by
    have h := f.four_mul_order_eq
    rw [ht2, zero_pow (by norm_num), zero_add] at h
    rw [← h]
    exact dvd_mul_of_dvd_right f.hr_dvd_order _
  have hD_unit : IsUnit (D : Polynomial ℚ) := by
    have hD' : (D : Polynomial ℚ) = C (D : ℚ) := by simp
    rw [hD']
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr f.hD.ne'))
  have hr_dvd_y2 : f.r ∣ f.y ^ 2 := (hD_unit.dvd_mul_left).mp hr_dvd_Dy2
  have hr_dvd_y : f.r ∣ f.y := f.hr_irred.prime.dvd_of_dvd_pow hr_dvd_y2
  have hle := natDegree_le_of_dvd hr_dvd_y f.y_ne_zero
  have hlt := f.y_natDegree_lt_r
  omega

/-- **Theorem A1 (`k = 2`):** No ideal pairing-friendly family of any degree exists for `k = 2`. -/
theorem theorem_A1_k_eq_two {D : ℕ} (f : IdealPairingFamily 2 D) : False := by
  have hdvd : f.r ∣ f.t := by
    have h := f.hr_dvd_cyclo
    rw [cyclotomic_2] at h
    have hcomp : (X + 1 : Polynomial ℚ).comp (f.t - 1) = f.t := by
      simp only [add_comp, X_comp, one_comp]; ring
    rwa [hcomp] at h
  have hle := natDegree_le_of_dvd hdvd f.t_ne_zero
  have hlt := f.t_natDegree_lt_r
  omega

/-- **Theorem A1 (Combined):** No ideal pairing-friendly family of any degree exists for
`k = 1` or `k = 2`. -/
theorem theorem_A1 {k D : ℕ} (hk : k = 1 ∨ k = 2) : IsEmpty (IdealPairingFamily k D) := by
  refine ⟨fun f => ?_⟩
  rcases hk with rfl | rfl
  · exact theorem_A1_k_eq_one f
  · exact theorem_A1_k_eq_two f

/-! ### Theorem A2: Nonexistence for `(k, D₀) ∈ {(3, 3), (4, 1), (6, 3)}` (All Degrees) -/

open QuadField in
/-- Core elimination lemma over `QuadField D`: if `Φ_k(t - 1)` splits into conjugate linear
factors over `QuadField D` at a root `ζ` with `(ζ - 1) * (√(-D))⁻¹ = λ * (1 + ζ)` for `λ ∈ ℚ`,
then no `IdealPairingFamily k D` of any degree can exist. -/
private theorem no_family_of_split_cyclo_collinear {k D : ℕ} [Fact (0 < D)]
    (f : IdealPairingFamily k D) (ζ : QuadField D) (lam : ℚ)
    (hζ_im : ζ.im ≠ 0)
    (hcyclo : mapRat D ((Polynomial.cyclotomic k ℚ).comp (f.t - 1)) =
      (mapRat D f.t - C (1 + ζ)) * (mapRat D f.t - C (1 + conjEquiv D ζ)))
    (hcol : (ζ - 1) * (sqrtNeg D)⁻¹ = ofRatHom D lam * (1 + ζ)) :
    False := by
  obtain ⟨M₀, hM₀_monic, hM₀_irred, hM₀_deg, hM₀_fac⟩ := family_r_splits f
  have hdvd_r : M₀ ∣ mapRat D f.r := ⟨C (ofRatHom D f.r.leadingCoeff) * conjPoly D M₀, by
    rw [hM₀_fac]; ring⟩
  have hdvd_cyclo : M₀ ∣ (mapRat D f.t - C (1 + ζ)) * (mapRat D f.t - C (1 + conjEquiv D ζ)) := by
    rw [← hcyclo]
    exact dvd_trans hdvd_r (mapRat_dvd_mapRat_iff.mpr f.hr_dvd_cyclo)
  have hM_exists : ∃ M : Polynomial (QuadField D), M.Monic ∧ Irreducible M ∧
      2 * M.natDegree = f.r.natDegree ∧ M ∣ mapRat D f.r ∧
      M ∣ mapRat D f.t - C (1 + ζ) := by
    rcases hM₀_irred.prime.dvd_or_dvd hdvd_cyclo with h1 | h2
    · exact ⟨M₀, hM₀_monic, hM₀_irred, hM₀_deg, hdvd_r, h1⟩
    · refine ⟨conjPoly D M₀, conjPoly_monic hM₀_monic, conjPoly_irreducible hM₀_irred,
        by rw [conjPoly_natDegree]; exact hM₀_deg, ?_, ?_⟩
      · rw [← conjPoly_mapRat f.r]
        exact conjPoly_dvd_conjPoly hdvd_r
      · have hconj := conjPoly_dvd_conjPoly h2
        rw [conjPoly_sub, conjPoly_mapRat, conjPoly_C, map_add, map_one,
            conjEquiv_conjEquiv] at hconj
        exact hconj
  obtain ⟨M, hM_monic, hM_irred, hM_deg, hM_dvd_r, hM_dvd_t⟩ := hM_exists
  set d := M.natDegree
  have hd_pos : 1 ≤ d := by
    have := f.two_le_r_natDegree; omega
  have ht_le : f.t.natDegree ≤ d := by
    have := f.two_mul_t_natDegree_le; rw [← f.hrho] at this; omega
  have hy_le : f.y.natDegree ≤ d := by
    have := f.two_mul_y_natDegree_le; rw [← f.hrho] at this; omega
  have hM_dvd_order : M ∣ (mapRat D (f.t - 2) + C (sqrtNeg D) * mapRat D f.y) *
      (mapRat D (f.t - 2) - C (sqrtNeg D) * mapRat D f.y) := by
    rw [← family_order_factor f]
    exact dvd_trans hM_dvd_r (mapRat_dvd_mapRat_iff.mpr (dvd_mul_of_dvd_right f.hr_dvd_order _))
  have hs_exists : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
      M ∣ mapRat D (f.t - 2) + C (ofRatHom D s * sqrtNeg D) * mapRat D f.y := by
    rcases hM_irred.prime.dvd_or_dvd hM_dvd_order with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simpa [sub_eq_add_neg] using h2
  obtain ⟨s, hs, hM_dvd_ty⟩ := hs_exists
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_inv : s⁻¹ = s := by rcases hs with rfl | rfl <;> norm_num
  have hsub : (mapRat D (f.t - 2) + C (ofRatHom D s * sqrtNeg D) * mapRat D f.y) -
      (mapRat D f.t - C (1 + ζ)) =
      C (ofRatHom D s * sqrtNeg D) * mapRat D f.y + C (ζ - 1) := by
    rw [mapRat_sub, mapRat_ofNat]
    have h2 : (2 : Polynomial (QuadField D)) = C (2 : QuadField D) := (map_ofNat C 2).symm
    rw [h2, map_add, map_sub, map_one]
    have h2eq : C (2 : QuadField D) = (1 : Polynomial (QuadField D)) + 1 := by
      rw [← map_one C, ← map_add]; congr 1; ext <;> norm_num
    rw [h2eq]; ring
  have hM_dvd_comb : M ∣ C (ofRatHom D s * sqrtNeg D) * mapRat D f.y + C (ζ - 1) := by
    rw [← hsub]
    exact dvd_sub hM_dvd_ty hM_dvd_t
  set y₀ : QuadField D := - ((ζ - 1) * (ofRatHom D s * sqrtNeg D)⁻¹)
  have hM_dvd_y : M ∣ mapRat D f.y - C y₀ := by
    have hne_s : ofRatHom D s * sqrtNeg D ≠ 0 :=
      mul_ne_zero (by intro h; exact hs_ne (ofRatHom_injective D (by simpa using h)))
        (sqrtNeg_ne_zero D)
    have hrew : mapRat D f.y - C y₀ =
        C (ofRatHom D s * sqrtNeg D)⁻¹ *
          (C (ofRatHom D s * sqrtNeg D) * mapRat D f.y + C (ζ - 1)) := by
      dsimp [y₀]
      rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne_s, map_one, one_mul,
          ← map_mul, mul_comm (ofRatHom D s * sqrtNeg D)⁻¹, map_neg]
      ring
    rw [hrew]
    exact dvd_mul_of_dvd_right hM_dvd_comb _
  have hdeg_t : (mapRat D f.t - C (1 + ζ)).natDegree ≤ d := by
    calc (mapRat D f.t - C (1 + ζ)).natDegree
        ≤ max (mapRat D f.t).natDegree (C (1 + ζ)).natDegree := natDegree_sub_le _ _
      _ = f.t.natDegree := by simp
      _ ≤ d := ht_le
  have hdeg_y : (mapRat D f.y - C y₀).natDegree ≤ d := by
    calc (mapRat D f.y - C y₀).natDegree
        ≤ max (mapRat D f.y).natDegree (C y₀).natDegree := natDegree_sub_le _ _
      _ = f.y.natDegree := by simp
      _ ≤ d := hy_le
  have ht_eq := eq_C_mul_of_dvd_monic_of_natDegree_le hM_monic hM_dvd_t hdeg_t
  have hy_eq := eq_C_mul_of_dvd_monic_of_natDegree_le hM_monic hM_dvd_y hdeg_y
  have hd_ne0 : d ≠ 0 := by omega
  have hct : (mapRat D f.t - C (1 + ζ)).coeff d = ofRatHom D (f.t.coeff d) := by
    simp only [coeff_sub, coeff_C, hd_ne0, ↓reduceIte, sub_zero, mapRat, coeff_map]
  have hcy : (mapRat D f.y - C y₀).coeff d = ofRatHom D (f.y.coeff d) := by
    simp only [coeff_sub, coeff_C, hd_ne0, ↓reduceIte, sub_zero, mapRat, coeff_map]
  rw [hct] at ht_eq
  rw [hcy] at hy_eq
  set a_t := f.t.coeff d
  set a_y := f.y.coeff d
  have ha_ne : a_t ≠ 0 ∨ a_y ≠ 0 := by
    have hmax : max f.t.natDegree f.y.natDegree = d := by
      have hq := f.q_natDegree_eq_two_mul_max
      rw [← f.hrho] at hq
      omega
    rcases max_choice f.t.natDegree f.y.natDegree with h | h
    · left
      have htd : f.t.natDegree = d := by omega
      rw [show a_t = f.t.leadingCoeff by rw [leadingCoeff, htd]]
      exact leadingCoeff_ne_zero.mpr f.t_ne_zero
    · right
      have hyd : f.y.natDegree = d := by omega
      rw [show a_y = f.y.leadingCoeff by rw [leadingCoeff, hyd]]
      exact leadingCoeff_ne_zero.mpr f.y_ne_zero
  have helim : mapRat D (C a_y * f.t - C a_t * f.y) =
      C (ofRatHom D a_y * (1 + ζ) - ofRatHom D a_t * y₀) := by
    have h1 : C (ofRatHom D a_y) * (mapRat D f.t - C (1 + ζ)) =
        C (ofRatHom D a_t) * (mapRat D f.y - C y₀) := by
      rw [ht_eq, hy_eq]; ring
    rw [mapRat_sub, mapRat_mul, mapRat_mul, mapRat_C, mapRat_C, map_sub, map_mul, map_mul]
    linear_combination h1
  have hy₀_eq : y₀ = ofRatHom D (-s * lam) * (1 + ζ) := by
    dsimp [y₀]
    rw [mul_inv, ← mul_assoc, mul_comm (ζ - 1), mul_assoc, hcol]
    have hsinv : (ofRatHom D s)⁻¹ = ofRatHom D s := by
      rw [← map_inv₀, hs_inv]
    rw [hsinv]
    rw [map_mul, map_neg]; ring
  have hrhs_eq : ofRatHom D a_y * (1 + ζ) - ofRatHom D a_t * y₀ =
      ofRatHom D (a_y + s * lam * a_t) * (1 + ζ) := by
    rw [hy₀_eq, map_add, map_mul, map_mul, map_mul, map_neg]
    ring
  rw [hrhs_eq] at helim
  have hcoeff0 := congrArg (fun P => (P.coeff 0).im) helim
  simp only [mapRat, coeff_map, ofRatHom_im, coeff_C_zero, mul_im, ofRatHom_re,
    zero_mul, add_zero, add_im, one_im, zero_add] at hcoeff0
  have hlin_zero : a_y + s * lam * a_t = 0 := by
    rcases mul_eq_zero.mp hcoeff0.symm with h | h
    · exact h
    · exact absurd h hζ_im
  rw [hlin_zero, map_zero, zero_mul, map_zero] at helim
  have hdep : C a_y * f.t - C a_t * f.y = 0 := mapRat_injective D (by simpa using helim)
  have hdep' : C a_y * f.t = C a_t * f.y := sub_eq_zero.mp hdep
  exact f.not_linear_dep_t_y a_y a_t ha_ne.symm hdep'

/-- **Theorem A2 (`k = 3, D = 3 * m²`):** No ideal pairing-friendly family of any degree exists. -/
theorem theorem_A2_k3 {D m : ℕ} (hD : D = 3 * m ^ 2) (f : IdealPairingFamily 3 D) : False := by
  let f₀ := f.ofFactorSq (by omega : 0 < 3) hD
  have : Fact (0 < 3) := ⟨by omega⟩
  let ζ : QuadField 3 := ⟨-1 / 2, 1 / 2⟩
  apply no_family_of_split_cyclo_collinear f₀ ζ 1
  · simp [ζ]
  · rw [cyclotomic_3]
    have hcomp : (X ^ 2 + X + 1 : Polynomial ℚ).comp (f₀.t - 1) = f₀.t ^ 2 - f₀.t + 1 := by
      simp only [add_comp, pow_comp, X_comp, one_comp]; ring
    rw [hcomp, QuadField.mapRat_add, QuadField.mapRat_sub, QuadField.mapRat_pow,
        QuadField.mapRat_one]
    have h1 : (1 + ζ) + (1 + QuadField.conjEquiv 3 ζ) = 1 := by
      ext; (simp [ζ]; norm_num); (simp [ζ])
    have h2 : (1 + ζ) * (1 + QuadField.conjEquiv 3 ζ) = 1 := by
      ext <;> simp [ζ] <;> norm_num
    calc QuadField.mapRat 3 f₀.t ^ 2 - QuadField.mapRat 3 f₀.t + 1
        = QuadField.mapRat 3 f₀.t ^ 2 - C (1 : QuadField 3) * QuadField.mapRat 3 f₀.t +
            C (1 : QuadField 3) := by simp
      _ = QuadField.mapRat 3 f₀.t ^ 2 -
            C ((1 + ζ) + (1 + QuadField.conjEquiv 3 ζ)) * QuadField.mapRat 3 f₀.t +
            C ((1 + ζ) * (1 + QuadField.conjEquiv 3 ζ)) := by rw [h1, h2]
      _ = (QuadField.mapRat 3 f₀.t - C (1 + ζ)) *
            (QuadField.mapRat 3 f₀.t - C (1 + QuadField.conjEquiv 3 ζ)) := by
          rw [map_add, map_mul]; ring
  · ext <;>
      simp only [ζ, Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
        QuadField.mul_re, QuadField.mul_im, QuadField.sub_re, QuadField.sub_im,
        QuadField.add_re, QuadField.add_im, QuadField.one_re, QuadField.one_im,
        QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;> norm_num

/-- **Theorem A2 (`k = 4, D = m²`):** No ideal pairing-friendly family of any degree exists. -/
theorem theorem_A2_k4 {D m : ℕ} (hD : D = 1 * m ^ 2) (f : IdealPairingFamily 4 D) : False := by
  let f₀ := f.ofFactorSq (by omega : 0 < 1) hD
  have : Fact (0 < 1) := ⟨by omega⟩
  let ζ : QuadField 1 := ⟨0, 1⟩
  apply no_family_of_split_cyclo_collinear f₀ ζ 1
  · simp [ζ]
  · rw [cyclotomic_4]
    have hcomp : (X ^ 2 + 1 : Polynomial ℚ).comp (f₀.t - 1) = f₀.t ^ 2 - 2 * f₀.t + 2 := by
      simp only [add_comp, pow_comp, X_comp, one_comp]; ring
    rw [hcomp, QuadField.mapRat_add, QuadField.mapRat_sub, QuadField.mapRat_pow,
        QuadField.mapRat_mul, QuadField.mapRat_ofNat]
    have h1 : (1 + ζ) + (1 + QuadField.conjEquiv 1 ζ) = QuadField.ofRatHom 1 2 := by
      ext <;> simp only [ζ, QuadField.add_re, QuadField.add_im, QuadField.one_re,
        QuadField.one_im, QuadField.conjEquiv_apply, QuadField.conj_re, QuadField.conj_im,
        QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;> norm_num
    have h2 : (1 + ζ) * (1 + QuadField.conjEquiv 1 ζ) = QuadField.ofRatHom 1 2 := by
      ext <;> simp only [ζ, QuadField.mul_re, QuadField.mul_im, QuadField.add_re, QuadField.add_im,
        QuadField.one_re, QuadField.one_im, QuadField.conjEquiv_apply, QuadField.conj_re,
        QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;> norm_num
    have hC2 : (2 : Polynomial (QuadField 1)) = C (QuadField.ofRatHom 1 2) := by
      rw [← QuadField.mapRat_ofNat 2, show (2 : Polynomial ℚ) = C 2 from (map_ofNat C 2).symm,
          QuadField.mapRat_C]
    calc QuadField.mapRat 1 f₀.t ^ 2 - 2 * QuadField.mapRat 1 f₀.t + 2
        = QuadField.mapRat 1 f₀.t ^ 2 - C (QuadField.ofRatHom 1 2) * QuadField.mapRat 1 f₀.t +
            C (QuadField.ofRatHom 1 2) := by rw [hC2]
      _ = QuadField.mapRat 1 f₀.t ^ 2 -
            C ((1 + ζ) + (1 + QuadField.conjEquiv 1 ζ)) * QuadField.mapRat 1 f₀.t +
            C ((1 + ζ) * (1 + QuadField.conjEquiv 1 ζ)) := by rw [h1, h2]
      _ = (QuadField.mapRat 1 f₀.t - C (1 + ζ)) *
            (QuadField.mapRat 1 f₀.t - C (1 + QuadField.conjEquiv 1 ζ)) := by
          rw [map_add, map_mul]; ring
  · ext <;>
      simp only [ζ, Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
        QuadField.mul_re, QuadField.mul_im, QuadField.sub_re, QuadField.sub_im,
        QuadField.add_re, QuadField.add_im, QuadField.one_re, QuadField.one_im,
        QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;> norm_num

/-- **Theorem A2 (`k = 6, D = 3 * m²`):** No ideal pairing-friendly family of any degree exists. -/
theorem theorem_A2_k6 {D m : ℕ} (hD : D = 3 * m ^ 2) (f : IdealPairingFamily 6 D) : False := by
  let f₀ := f.ofFactorSq (by omega : 0 < 3) hD
  have : Fact (0 < 3) := ⟨by omega⟩
  let ζ : QuadField 3 := ⟨1 / 2, 1 / 2⟩
  apply no_family_of_split_cyclo_collinear f₀ ζ (1 / 3)
  · simp [ζ]
  · rw [cyclotomic_6]
    have hcomp : (X ^ 2 - X + 1 : Polynomial ℚ).comp (f₀.t - 1) = f₀.t ^ 2 - 3 * f₀.t + 3 := by
      simp only [add_comp, sub_comp, pow_comp, X_comp, one_comp]; ring
    rw [hcomp, QuadField.mapRat_add, QuadField.mapRat_sub, QuadField.mapRat_pow,
        QuadField.mapRat_mul, QuadField.mapRat_ofNat]
    have h1 : (1 + ζ) + (1 + QuadField.conjEquiv 3 ζ) = QuadField.ofRatHom 3 3 := by
      ext <;> simp only [ζ, QuadField.add_re, QuadField.add_im, QuadField.one_re,
        QuadField.one_im, QuadField.conjEquiv_apply, QuadField.conj_re, QuadField.conj_im,
        QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;> norm_num
    have h2 : (1 + ζ) * (1 + QuadField.conjEquiv 3 ζ) = QuadField.ofRatHom 3 3 := by
      ext <;> simp only [ζ, QuadField.mul_re, QuadField.mul_im, QuadField.add_re, QuadField.add_im,
        QuadField.one_re, QuadField.one_im, QuadField.conjEquiv_apply, QuadField.conj_re,
        QuadField.conj_im, QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;> norm_num
    have hC3 : (3 : Polynomial (QuadField 3)) = C (QuadField.ofRatHom 3 3) := by
      rw [← QuadField.mapRat_ofNat 3, show (3 : Polynomial ℚ) = C 3 from (map_ofNat C 3).symm,
          QuadField.mapRat_C]
    calc QuadField.mapRat 3 f₀.t ^ 2 - 3 * QuadField.mapRat 3 f₀.t + 3
        = QuadField.mapRat 3 f₀.t ^ 2 - C (QuadField.ofRatHom 3 3) * QuadField.mapRat 3 f₀.t +
            C (QuadField.ofRatHom 3 3) := by rw [hC3]
      _ = QuadField.mapRat 3 f₀.t ^ 2 -
            C ((1 + ζ) + (1 + QuadField.conjEquiv 3 ζ)) * QuadField.mapRat 3 f₀.t +
            C ((1 + ζ) * (1 + QuadField.conjEquiv 3 ζ)) := by rw [h1, h2]
      _ = (QuadField.mapRat 3 f₀.t - C (1 + ζ)) *
            (QuadField.mapRat 3 f₀.t - C (1 + QuadField.conjEquiv 3 ζ)) := by
          rw [map_add, map_mul]; ring
  · ext <;>
      simp only [ζ, Inv.inv, QuadField.inv, QuadField.norm, QuadField.sqrtNeg,
        QuadField.mul_re, QuadField.mul_im, QuadField.sub_re, QuadField.sub_im,
        QuadField.add_re, QuadField.add_im, QuadField.one_re, QuadField.one_im,
        QuadField.ofRatHom_re, QuadField.ofRatHom_im] <;> norm_num

/-- **Theorem A2 (Combined):** No ideal pairing-friendly family of any degree exists when
`(k, D₀) ∈ {(3, 3), (4, 1), (6, 3)}`, i.e., `k = 3, D = 3m²`, `k = 4, D = m²`, or `k = 6, D = 3m²`. -/
theorem theorem_A2 {k D : ℕ}
    (h : (k = 3 ∧ ∃ m : ℕ, D = 3 * m ^ 2) ∨
         (k = 4 ∧ ∃ m : ℕ, D = m ^ 2) ∨
         (k = 6 ∧ ∃ m : ℕ, D = 3 * m ^ 2)) :
    IsEmpty (IdealPairingFamily k D) := by
  refine ⟨fun f => ?_⟩
  rcases h with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
  · exact theorem_A2_k3 hm f
  · exact theorem_A2_k4 (by simpa using hm) f
  · exact theorem_A2_k6 hm f

/-! ### Helper: No Family Can Have a Root of `Φ_k` Inside `QuadField D₀` -/

/-- All positive integers `k` with `φ(k) ≤ 2` belong to `{1, 2, 3, 4, 6}`. -/
lemma totient_le_two_cases {k : ℕ} (hk : 1 ≤ k) (hphi : Nat.totient k ≤ 2) :
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 := by
  have hle12 : k ≤ 12 := by
    by_contra hgt
    push Not at hgt
    have hphi_ge : 4 ≤ Nat.totient k := by
      by_cases hp5 : ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ k
      · obtain ⟨p, hp, hp5', hpk⟩ := hp5
        have h1 : p - 1 ∣ Nat.totient k := by
          rw [← Nat.totient_prime hp]
          exact Nat.totient_dvd_of_dvd hpk
        have hpos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
        have := Nat.le_of_dvd hpos h1
        omega
      · push Not at hp5
        have h23 : ∀ p : ℕ, Nat.Prime p → p ∣ k → p = 2 ∨ p = 3 := by
          intro p hp hpk
          have hlt5 : p < 5 := by
            by_contra hge
            push Not at hge
            exact hp5 p hp hge hpk
          have hp2 := hp.two_le
          interval_cases p
          · left; rfl
          · right; rfl
          · exact absurd hp (by decide)
        have hpos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
        by_cases h8 : 8 ∣ k
        · have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h8)
          have hφ8 : Nat.totient 8 = 4 := by decide
          omega
        · by_cases h9 : 9 ∣ k
          · have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h9)
            have hφ9 : Nat.totient 9 = 6 := by decide
            omega
          · by_cases h12 : 12 ∣ k
            · have := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h12)
              have hφ12 : Nat.totient 12 = 4 := by decide
              omega
            · exfalso
              have hk_dvd_12 : k ∣ 12 := by
                have hk_ne : k ≠ 0 := by omega
                rw [← Nat.factorization_le_iff_dvd hk_ne (by norm_num)]
                intro p
                by_cases hpk : p ∣ k
                · by_cases hp : Nat.Prime p
                  · rcases h23 p hp hpk with rfl | rfl
                    · have hlt3 : k.factorization 2 < 3 := by
                        by_contra hge
                        push Not at hge
                        exact h8 ((Nat.prime_two.pow_dvd_iff_le_factorization hk_ne).mpr hge)
                      have h12_2 : (12 : ℕ).factorization 2 = 2 := by
                        have h12eq : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
                        rw [h12eq, Nat.factorization_mul (by norm_num) (by norm_num),
                            Nat.factorization_pow]
                        simp [Nat.Prime.factorization_self Nat.prime_two,
                              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
                      omega
                    · have hlt2 : k.factorization 3 < 2 := by
                        by_contra hge
                        push Not at hge
                        exact h9 ((Nat.prime_three.pow_dvd_iff_le_factorization hk_ne).mpr hge)
                      have h12_3 : (12 : ℕ).factorization 3 = 1 := by
                        have h12eq : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
                        rw [h12eq, Nat.factorization_mul (by norm_num) (by norm_num),
                            Nat.factorization_pow]
                        simp [Nat.Prime.factorization_self Nat.prime_three,
                              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
                      omega
                  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
                · simp [Nat.factorization_eq_zero_of_not_dvd hpk]
              have := Nat.le_of_dvd (by omega) hk_dvd_12
              omega
    omega
  interval_cases k <;> first | omega | (exfalso; revert hphi; decide)

/-- If `D₀ > 0` is squarefree and `f : IdealPairingFamily k D₀`, then `Φ_k` cannot have a root
inside `QuadField D₀`. (Used both to eliminate `deg r = 2` and to prove `b₁ ≠ 0` in `deg r = 4`.) -/
theorem no_family_with_cyclotomic_root_in_QuadField {k D₀ : ℕ} [Fact (0 < D₀)]
    (hsf : Squarefree D₀) (f : IdealPairingFamily k D₀)
    (ζ : QuadField D₀) (hζ : (QuadField.mapRat D₀ (Polynomial.cyclotomic k ℚ)).eval ζ = 0) :
    False := by
  let q : Polynomial ℚ := X ^ 2 - C (2 * ζ.re) * X + C ζ.norm
  have hq_eval : (QuadField.mapRat D₀ q).eval ζ = 0 := by
    dsimp [q]
    simp only [QuadField.mapRat_add, QuadField.mapRat_sub, QuadField.mapRat_pow,
      QuadField.mapRat_mul, QuadField.mapRat_C, QuadField.mapRat_X,
      eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
    ext
    · simp only [QuadField.add_re, QuadField.sub_re, sq, QuadField.mul_re,
        QuadField.ofRatHom_re, QuadField.ofRatHom_im, QuadField.zero_re, QuadField.norm]
      ring
    · simp only [QuadField.add_im, QuadField.sub_im, sq, QuadField.mul_im,
        QuadField.ofRatHom_re, QuadField.ofRatHom_im, QuadField.zero_im, QuadField.norm]
      ring
  have hΦ_irred : Irreducible (Polynomial.cyclotomic k ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by have := f.hk; omega)
  have hΦ_dvd_q : Polynomial.cyclotomic k ℚ ∣ q := by
    by_contra hndvd
    have hcop : IsCoprime (Polynomial.cyclotomic k ℚ) q :=
      hΦ_irred.coprime_iff_not_dvd.mpr hndvd
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congrArg (fun p => (QuadField.mapRat D₀ p).eval ζ) huv
    simp only [QuadField.mapRat_add, QuadField.mapRat_mul, QuadField.mapRat_one,
      eval_add, eval_mul, eval_one, hζ, hq_eval, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  have hq_ne : q ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 2) h0
    dsimp [q] at this
    simp [coeff_X_pow] at this
  have hdeg_le : (Polynomial.cyclotomic k ℚ).natDegree ≤ 2 := by
    have h1 := natDegree_le_of_dvd hΦ_dvd_q hq_ne
    have h2 : q.natDegree ≤ 2 := by
      dsimp [q]
      compute_degree!
    omega
  rw [Polynomial.natDegree_cyclotomic] at hdeg_le
  rcases totient_le_two_cases f.hk hdeg_le with rfl | rfl | rfl | rfl | rfl
  · exact theorem_A1_k_eq_one f
  · exact theorem_A1_k_eq_two f
  · rw [cyclotomic_3] at hζ
    simp only [QuadField.mapRat_add, QuadField.mapRat_pow, QuadField.mapRat_X,
      QuadField.mapRat_one, eval_add, eval_pow, eval_X, eval_one] at hζ
    have hre := congrArg QuadField.re hζ
    have him := congrArg QuadField.im hζ
    simp [sq] at hre him
    have him_ne : ζ.im ≠ 0 := by
      intro h0; rw [h0] at hre; nlinarith [sq_nonneg (ζ.re + 1 / 2)]
    have hre_val : ζ.re = -1 / 2 := by
      have : (2 * ζ.re + 1) * ζ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h him_ne
    rw [hre_val] at hre
    have hD3 : (D₀ : ℚ) * (2 * ζ.im) ^ 2 = (3 : ℕ) := by push_cast; linarith
    have hD₀_eq : D₀ = 3 := squarefree_eq_of_mul_rat_sq hsf
      (Nat.prime_three.squarefree) f.hD (by omega) hD3
    exact theorem_A2_k3 (m := 1) (by omega) f
  · rw [cyclotomic_4] at hζ
    simp only [QuadField.mapRat_add, QuadField.mapRat_pow, QuadField.mapRat_X,
      QuadField.mapRat_one, eval_add, eval_pow, eval_X, eval_one] at hζ
    have hre := congrArg QuadField.re hζ
    have him := congrArg QuadField.im hζ
    simp [sq] at hre him
    have him_ne : ζ.im ≠ 0 := by
      intro h0; rw [h0] at hre; nlinarith [sq_nonneg ζ.re]
    have hre_val : ζ.re = 0 := by
      have : 2 * ζ.re * ζ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h him_ne
    rw [hre_val] at hre
    have hD1 : (D₀ : ℚ) * ζ.im ^ 2 = (1 : ℕ) := by push_cast; linarith
    have hD₀_eq : D₀ = 1 := squarefree_eq_of_mul_rat_sq hsf
      squarefree_one f.hD (by omega) hD1
    exact theorem_A2_k4 (m := 1) (by omega) f
  · rw [cyclotomic_6] at hζ
    simp only [QuadField.mapRat_add, QuadField.mapRat_sub, QuadField.mapRat_pow,
      QuadField.mapRat_X, QuadField.mapRat_one, eval_add, eval_sub, eval_pow,
      eval_X, eval_one] at hζ
    have hre := congrArg QuadField.re hζ
    have him := congrArg QuadField.im hζ
    simp [sq] at hre him
    have him_ne : ζ.im ≠ 0 := by
      intro h0; rw [h0] at hre; nlinarith [sq_nonneg (ζ.re - 1 / 2)]
    have hre_val : ζ.re = 1 / 2 := by
      have : (2 * ζ.re - 1) * ζ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h him_ne
    rw [hre_val] at hre
    have hD3 : (D₀ : ℚ) * (2 * ζ.im) ^ 2 = (3 : ℕ) := by push_cast; linarith
    have hD₀_eq : D₀ = 3 := squarefree_eq_of_mul_rat_sq hsf
      (Nat.prime_three.squarefree) f.hD (by omega) hD3
    exact theorem_A2_k6 (m := 1) (by omega) f

end BarretoNaehrigUniqueness
