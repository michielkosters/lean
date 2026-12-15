module

public import ComparatorChallenges.MinimalFourTermException
public import TensorConsequences.OddSquareTrinomialFiniteness
import all ComparatorChallenges.MinimalFourTermException
import all TensorConsequences.OddSquareTrinomialFiniteness

/-!
# Bridge: `ComparatorChallenges.MinimalFourTermException` → `OddSquareTrinomialFiniteness`

Separated into a submodule of `Bridge` because `ComparatorChallenges.MinimalFourTermException`
declares `OAI.NumberTheory.Vojta.Unbounded.{cost, radical}` and
`OAI.NumberTheory.Transcendence.{qbar, Arith}` at the same root paths as
`ComparatorChallenges.SharpHigherABC` and `ComparatorChallenges.Schanuel`.

Verifies inside Lean 4's kernel that the verbatim
`OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception` from
`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` implies
`TensorConsequences.OddSquareTrinomialFiniteness.OAI.MinimalFourTermException`, and
instantiates `odd_square_trinomial_finiteness`.
-/

namespace Bridge.MinimalFourTermException

open TensorConsequences

/-! ### 1. Equivalence Between the Two Fixed Algebraic Closures `K` -/

private noncomputable def eK :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K ≃ₐ[ℚ]
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K :=
  _root_.OAI.NumberTheory.Vojta.Unbounded.Four.toQbar.trans
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.toQbar.symm

private noncomputable def ePoly :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly ≃+*
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Poly :=
  MvPolynomial.mapEquiv (Fin 2) eK.toRingEquiv

private lemma ePoly_apply (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    ePoly p = MvPolynomial.map (eK : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K →+*
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K) p :=
  rfl

private lemma support_ePoly (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    (ePoly p).support = p.support :=
  MvPolynomial.support_map_of_injective p eK.injective

private lemma totalDegree_ePoly (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    (ePoly p).totalDegree = p.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_ePoly]

private lemma lex_degree_ePoly (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    MonomialOrder.lex.degree (ePoly p) = MonomialOrder.lex.degree p := by
  simp only [MonomialOrder.degree, support_ePoly]

private lemma lex_leadingCoeff_ePoly (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    MonomialOrder.lex.leadingCoeff (ePoly p) = eK (MonomialOrder.lex.leadingCoeff p) := by
  rw [MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, lex_degree_ePoly, ePoly_apply,
    MvPolynomial.coeff_map]
  rfl

private lemma coords_eK (x : Fin 2 → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K) (i : Fin 4) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords (eK ∘ x) i =
      eK (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i) := by
  fin_cases i <;> simp [_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords,
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords]

private lemma U_eK (x : Fin 2 → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.U (eK ∘ x) ↔
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.U x := by
  simp only [OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.U,
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.U, coords_eK]
  exact forall_congr' fun i => eK.map_eq_zero_iff.not

private lemma eval_ePoly (x : Fin 2 → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K)
    (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    MvPolynomial.eval (eK ∘ x) (ePoly p) = eK (MvPolynomial.eval x p) := by
  rw [ePoly_apply, MvPolynomial.eval_map]
  simpa [Function.comp_def] using (MvPolynomial.hom_eval₂ p (RingHom.id _) eK.toRingHom x).symm

private lemma mem_locus_ePoly (x : Fin 2 → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K)
    (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    (eK ∘ x) ∈ OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.locus (ePoly p) ↔
      x ∈ _root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus p := by
  simp only [OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.locus,
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus, Set.mem_ofPred_eq, U_eK, eval_ePoly]
  exact and_congr Iff.rfl eK.map_eq_zero_iff

private lemma mem_locus_ePoly'
    (x : Fin 2 → OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K)
    (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    x ∈ OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.locus (ePoly p) ↔
      (eK.symm ∘ x) ∈ _root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus p := by
  have hx : eK ∘ (eK.symm ∘ x) = x := by ext i; simp
  conv_lhs => rw [← hx]
  exact mem_locus_ePoly (eK.symm ∘ x) p

private lemma locus_ePoly (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.locus (ePoly p) =
      (fun x => eK ∘ x) '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus p := by
  ext x
  simp only [Set.mem_image, mem_locus_ePoly']
  constructor
  · intro hx
    exact ⟨eK.symm ∘ x, hx, by ext i; simp⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [Function.comp_def] using hy

private lemma planeCurve_ePoly (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.PlaneCurve (ePoly p) ↔
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.PlaneCurve p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (MulEquiv.irreducible_iff ePoly).mp h.irr
    · have hm := h.monic
      rw [lex_leadingCoeff_ePoly] at hm
      exact eK.injective (by simpa using hm)
    · have hm := h.meets
      rw [locus_ePoly] at hm
      rcases hm with ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨x, hx⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (MulEquiv.irreducible_iff ePoly).mpr h.irr
    · rw [lex_leadingCoeff_ePoly, h.monic, map_one]
    · rw [locus_ePoly]
      exact h.meets.image _

private noncomputable def toTCCurve
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve :=
  ⟨ePoly s.poly, (planeCurve_ePoly s.poly).mpr s.valid⟩

private noncomputable def ofTCCurve
    (s : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve :=
  ⟨ePoly.symm s.poly, (planeCurve_ePoly (ePoly.symm s.poly)).mp (by simpa using s.valid)⟩

private lemma toTCCurve_ofTCCurve
    (s : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    toTCCurve (ofTCCurve s) = s := by
  rcases s with ⟨p, hp⟩
  simp [toTCCurve, ofTCCurve]

/-! ### 2. Curve Function Fields, Genus `g`, and Boundary Points `r` -/

private lemma ideal_map_ePoly
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    (toTCCurve s).ideal = Ideal.map ePoly.toRingHom s.ideal := by
  unfold _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.ideal
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.ideal
  rw [Ideal.map_span, Set.image_singleton]
  rfl

private noncomputable def eCoord
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    s.CoordRing ≃+* (toTCCurve s).CoordRing :=
  Ideal.quotientEquiv s.ideal (toTCCurve s).ideal ePoly (ideal_map_ePoly s)

private lemma eCoord_mk (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve)
    (p : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Poly) :
    eCoord s (Ideal.Quotient.mk s.ideal p) = Ideal.Quotient.mk (toTCCurve s).ideal (ePoly p) :=
  rfl

private lemma map_nonZeroDivisors_eCoord
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    Submonoid.map (eCoord s).toMonoidHom (nonZeroDivisors s.CoordRing) =
      nonZeroDivisors (toTCCurve s).CoordRing := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff] at hx
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨w, rfl⟩ := (eCoord s).surjective z
      change eCoord s x * eCoord s w = 0 at hz
      rw [← map_mul, map_eq_zero_iff (eCoord s) (eCoord s).injective] at hz
      rw [hx.1 w hz, map_zero]
    · obtain ⟨w, rfl⟩ := (eCoord s).surjective z
      change eCoord s w * eCoord s x = 0 at hz
      rw [← map_mul, map_eq_zero_iff (eCoord s) (eCoord s).injective] at hz
      rw [hx.2 w hz, map_zero]
  · intro hy
    obtain ⟨x, rfl⟩ := (eCoord s).surjective y
    refine ⟨x, ?_, rfl⟩
    rw [mem_nonZeroDivisors_iff] at hy
    rw [SetLike.mem_coe, mem_nonZeroDivisors_iff]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have hw' : eCoord s x * eCoord s w = 0 := by rw [← map_mul, hw, map_zero]
      exact (eCoord s).injective (by simpa using hy.1 (eCoord s w) hw')
    · have hw' : eCoord s w * eCoord s x = 0 := by rw [← map_mul, hw, map_zero]
      exact (eCoord s).injective (by simpa using hy.2 (eCoord s w) hw')

private noncomputable def eFn
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    s.Fn ≃+* (toTCCurve s).Fn :=
  let : IsFractionRing s.CoordRing s.Fn :=
    inferInstanceAs (IsFractionRing s.CoordRing (FractionRing s.CoordRing))
  let : IsFractionRing (toTCCurve s).CoordRing (toTCCurve s).Fn :=
    inferInstanceAs (IsFractionRing (toTCCurve s).CoordRing (FractionRing (toTCCurve s).CoordRing))
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors s.CoordRing)
    (T := nonZeroDivisors (toTCCurve s).CoordRing)
    s.Fn (toTCCurve s).Fn (eCoord s) (map_nonZeroDivisors_eCoord s)

private lemma eFn_algebraMap_coord
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) (x : s.CoordRing) :
    eFn s (algebraMap s.CoordRing s.Fn x) =
      algebraMap (toTCCurve s).CoordRing (toTCCurve s).Fn (eCoord s x) := by
  let : IsFractionRing s.CoordRing s.Fn :=
    inferInstanceAs (IsFractionRing s.CoordRing (FractionRing s.CoordRing))
  let : IsFractionRing (toTCCurve s).CoordRing (toTCCurve s).Fn :=
    inferInstanceAs (IsFractionRing (toTCCurve s).CoordRing (FractionRing (toTCCurve s).CoordRing))
  exact IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors s.CoordRing)
    (T := nonZeroDivisors (toTCCurve s).CoordRing) (map_nonZeroDivisors_eCoord s) x

private lemma eFn_algebraMap_K
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve)
    (a : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K) :
    eFn s (algebraMap _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K s.Fn a) =
      algebraMap OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K
        (toTCCurve s).Fn (eK a) := by
  change eFn s (algebraMap s.CoordRing s.Fn (Ideal.Quotient.mk s.ideal (MvPolynomial.C a))) =
    algebraMap (toTCCurve s).CoordRing (toTCCurve s).Fn
      (Ideal.Quotient.mk (toTCCurve s).ideal (MvPolynomial.C (eK a)))
  rw [eFn_algebraMap_coord, eCoord_mk, ePoly_apply, MvPolynomial.map_C]
  rfl

private lemma eFn_symm_algebraMap_K
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve)
    (a : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K) :
    (eFn s).symm (algebraMap OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K
        (toTCCurve s).Fn a) =
      algebraMap _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K s.Fn (eK.symm a) := by
  apply (eFn s).injective
  rw [(eFn s).apply_symm_apply, eFn_algebraMap_K, eK.apply_symm_apply]

private lemma eFn_χ (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) (i : Fin 2) :
    eFn s (s.χ i) = (toTCCurve s).χ i := by
  unfold _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.χ
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.χ
  rw [eFn_algebraMap_coord, eCoord_mk, ePoly_apply, MvPolynomial.map_X]

private lemma eFn_f (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) (i : Fin 4) :
    eFn s (s.f i) = (toTCCurve s).f i := by
  unfold _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.f
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.f
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords
  fin_cases i <;> simp [eFn_χ]

private noncomputable def mapPlace
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve)
    (P : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Place (toTCCurve s).Fn where
  ord y := P.ord ((eFn s).symm y)
  ord_zero := by rw [map_zero, P.ord_zero]
  ord_mul {x y} hx hy := by
    rw [map_mul]
    exact P.ord_mul (fun h => hx ((eFn s).symm.injective (by simpa using h)))
      (fun h => hy ((eFn s).symm.injective (by simpa using h)))
  min_ord_le {x y} hxy := by
    rw [map_add]
    exact P.min_ord_le (fun h => hxy ((eFn s).symm.injective (by simpa [map_add] using h)))
  ord_algebraMap a := by
    rw [eFn_symm_algebraMap_K, P.ord_algebraMap]
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨eFn s z, by simpa using hz⟩

private noncomputable def comapPlace
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve)
    (P : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Place (toTCCurve s).Fn) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn where
  ord x := P.ord (eFn s x)
  ord_zero := by rw [map_zero, P.ord_zero]
  ord_mul {x y} hx hy := by
    rw [map_mul]
    exact P.ord_mul (fun h => hx ((eFn s).injective (by simpa using h)))
      (fun h => hy ((eFn s).injective (by simpa using h)))
  min_ord_le {x y} hxy := by
    rw [map_add]
    exact P.min_ord_le (fun h => hxy ((eFn s).injective (by simpa [map_add] using h)))
  ord_algebraMap a := by
    rw [eFn_algebraMap_K, P.ord_algebraMap]
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨(eFn s).symm z, by simpa using hz⟩

private noncomputable def ePlace
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn ≃
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Place (toTCCurve s).Fn where
  toFun := mapPlace s
  invFun := comapPlace s
  left_inv P := by cases P; simp [mapPlace, comapPlace]
  right_inv P := by cases P; simp [mapPlace, comapPlace]

private noncomputable def eDiv
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Divisor s.Fn ≃
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Divisor (toTCCurve s).Fn :=
  Finsupp.equivCongrLeft (ePlace s)

private lemma deg_eDiv (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve)
    (D : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Divisor s.Fn) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.deg (eDiv s D) =
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.deg D := by
  unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.deg
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.deg
  simp only [eDiv, Finsupp.equivCongrLeft_apply, Finsupp.liftAddHom_apply,
    Finsupp.sum_equivMapDomain]

private lemma ell_eDiv (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve)
    (D : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Divisor s.Fn) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.ell (eDiv s D) =
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.ell D := by
  let : RingHomInvPair eK.toRingHom eK.symm.toRingHom :=
    ⟨by ext x; exact eK.symm_apply_apply x, by ext x; exact eK.apply_symm_apply x⟩
  let : RingHomInvPair eK.symm.toRingHom eK.toRingHom :=
    ⟨by ext x; exact eK.apply_symm_apply x, by ext x; exact eK.symm_apply_apply x⟩
  let L : (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.space D) ≃ₛₗ[eK.toRingHom]
      (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.space (eDiv s D)) :=
    { toFun := fun ⟨x, hx⟩ => ⟨eFn s x, by
        rcases hx with rfl | hx
        · exact Or.inl (map_zero _)
        · refine Or.inr fun P => ?_
          change -D ((ePlace s).symm P) ≤ P.ord (eFn s x)
          exact hx ((ePlace s).symm P)⟩
      map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => by ext1; exact map_add (eFn s) x y
      map_smul' := fun a ⟨x, _⟩ => by
        ext1
        change eFn s (a • x) = (eK a) • eFn s x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, eFn_algebraMap_K]
      invFun := fun ⟨y, hy⟩ => ⟨(eFn s).symm y, by
        rcases hy with rfl | hy
        · exact Or.inl (map_zero _)
        · refine Or.inr fun P => ?_
          have hP := hy (ePlace s P)
          change -((eDiv s D) (ePlace s P)) ≤ (ePlace s P).ord y at hP
          have hDP : eDiv s D (ePlace s P) = D P := by
            simp [eDiv, Finsupp.equivCongrLeft_apply]
          rw [hDP] at hP
          exact hP⟩
      left_inv := fun ⟨x, _⟩ => by ext1; exact (eFn s).symm_apply_apply x
      right_inv := fun ⟨y, _⟩ => by ext1; exact (eFn s).apply_symm_apply y }
  have hrank : Module.rank _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K
      (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.space D) =
      Module.rank OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K
        (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.space (eDiv s D)) :=
    rank_eq_of_equiv_equiv eK L.toAddEquiv eK.bijective fun a x => L.map_smul a x
  exact congrArg Cardinal.toNat hrank.symm

private lemma curve_g_eq (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    (toTCCurve s).g = s.g := by
  unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.g
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.g
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.genus
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.genus
  refine Equiv.iSup_congr (eDiv s).symm fun D => ?_
  have h1 := deg_eDiv s ((eDiv s).symm D)
  have h2 := ell_eDiv s ((eDiv s).symm D)
  simp only [Equiv.apply_symm_apply] at h1 h2
  rw [h1, h2]

private lemma curve_r_eq (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    (toTCCurve s).r = s.r := by
  unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.r
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve.r
  have hmarks : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.marks
      (toTCCurve s).f = (ePlace s) ''
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.marks s.f := by
    ext P
    simp only [OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.marks,
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.marks, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, j, hij⟩
      refine ⟨(ePlace s).symm P, ⟨i, j, ?_⟩, (ePlace s).apply_symm_apply P⟩
      rw [← eFn_f s i, ← eFn_f s j] at hij
      simpa [ePlace, comapPlace] using hij
    · rintro ⟨Q, ⟨i, j, hij⟩, rfl⟩
      refine ⟨i, j, ?_⟩
      rw [← eFn_f s i, ← eFn_f s j]
      simpa [ePlace, mapPlace] using hij
  rw [hmarks]
  exact Set.ncard_image_of_injective _ (ePlace s).injective

private lemma box_iff (c : ℝ) (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Box c (toTCCurve s) ↔
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Box c s := by
  unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Box
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Box
  have hm : (toTCCurve s).m = s.m := totalDegree_ePoly s.poly
  rw [curve_g_eq, curve_r_eq, hm]

private lemma bad_eq (c : ℝ) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.bad c =
      ePoly '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c := by
  ext p
  simp only [OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.bad,
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hsBox, rfl⟩
    refine ⟨(ofTCCurve s).poly, ⟨ofTCCurve s, ?_, rfl⟩, ?_⟩
    · rw [← box_iff, toTCCurve_ofTCCurve]
      exact hsBox
    · simp [ofTCCurve]
  · rintro ⟨q, ⟨s, hsBox, rfl⟩, rfl⟩
    exact ⟨toTCCurve s, (box_iff c s).mpr hsBox, rfl⟩

private lemma exceptional_eq (c : ℝ) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.exceptional c =
      (fun x => eK ∘ x) '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.exceptional c := by
  unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.exceptional
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.exceptional
  rw [bad_eq]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, hx⟩
    rw [mem_locus_ePoly'] at hx
    exact ⟨eK.symm ∘ x, ⟨q, hq, hx⟩, by ext i; simp⟩
  · rintro ⟨y, ⟨q, hq, hy⟩, rfl⟩
    refine ⟨ePoly q, ⟨q, hq, rfl⟩, ?_⟩
    rwa [mem_locus_ePoly]

private lemma equation_eq (c : ℝ) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.equation c =
      ePoly (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.equation c) := by
  classical
  unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.equation
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.equation
  rw [bad_eq]
  by_cases hfin : (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c).Finite
  · rw [finprod_mem_eq_finite_toFinset_prod _ (hfin.image ePoly),
      finprod_mem_eq_finite_toFinset_prod _ hfin]
    have hset : (hfin.image ePoly).toFinset = hfin.toFinset.image ePoly := by
      ext p; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_image]
    rw [hset, Finset.prod_image (fun x _ y _ h => ePoly.injective h), map_prod]
  · have hinf1 : (Function.mulSupport (Set.mulIndicator (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c)
        (fun p => p))).Infinite := by
      have hsub : (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c \ {1}) ⊆
          Function.mulSupport (Set.mulIndicator (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c)
            (fun p => p)) := by
        rintro p ⟨hp, hp1⟩
        rw [Function.mem_mulSupport, Set.mulIndicator_of_mem hp]
        exact fun h => hp1 h
      exact (Set.Infinite.sdiff hfin (Set.finite_singleton 1)).mono hsub
    have hinf2 : (Function.mulSupport (Set.mulIndicator
        (ePoly '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c) (fun p => p))).Infinite := by
      have hbad2 : (ePoly '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c).Infinite :=
        fun h => hfin (h.of_finite_image ePoly.injective.injOn)
      have hsub : ((ePoly '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c) \ {1}) ⊆
          Function.mulSupport (Set.mulIndicator
            (ePoly '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.bad c) (fun p => p)) := by
        rintro p ⟨hp, hp1⟩
        rw [Function.mem_mulSupport, Set.mulIndicator_of_mem hp]
        exact fun h => hp1 h
      exact (Set.Infinite.sdiff hbad2 (Set.finite_singleton 1)).mono hsub
    rw [finprod_mem_def, finprod_mem_def, finprod_of_infinite_mulSupport hinf2,
      finprod_of_infinite_mulSupport hinf1, map_one]

private lemma closed_iff
    (Z : Set (Fin 2 → OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K)) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Closed Z ↔
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Closed ((fun x => eK.symm ∘ x) '' Z) := by
  constructor
  · rintro ⟨ps, rfl⟩
    refine ⟨ePoly.symm '' ps, ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hyU, hyps⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · exact (U_eK (eK.symm ∘ y)).mp (by simpa [Function.comp_def] using hyU)
      · rintro _ ⟨p, hp, rfl⟩
        have hev := eval_ePoly (eK.symm ∘ y) (ePoly.symm p)
        simp only [ePoly.apply_symm_apply] at hev
        have hcomp : eK ∘ (eK.symm ∘ y) = y := by ext i; simp
        rw [hcomp, hyps p hp] at hev
        exact eK.injective (by simpa [map_zero] using hev.symm)
    · rintro ⟨hxU, hxps⟩
      refine ⟨eK ∘ x, ⟨(U_eK x).mpr hxU, fun p hp => ?_⟩, by ext i; simp⟩
      have hev := eval_ePoly x (ePoly.symm p)
      simp only [ePoly.apply_symm_apply] at hev
      rw [hev, hxps (ePoly.symm p) ⟨p, hp, rfl⟩, map_zero]
  · rintro ⟨ps, hZ⟩
    refine ⟨ePoly '' ps, ?_⟩
    ext x
    have hx_mem : x ∈ Z ↔ (eK.symm ∘ x) ∈ (fun x => eK.symm ∘ x) '' Z := by
      simp only [Set.mem_image]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by
        have : x = y := by ext i; exact eK.symm.injective (congrFun hyx i).symm
        rwa [this]⟩
    rw [hx_mem, hZ]
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hxU, hxps⟩
      refine ⟨?_, ?_⟩
      · have := (U_eK (eK.symm ∘ x)).mpr hxU
        simpa [Function.comp_def] using this
      · rintro _ ⟨p, hp, rfl⟩
        have hev := eval_ePoly (eK.symm ∘ x) p
        have hcomp : eK ∘ (eK.symm ∘ x) = x := by ext i; simp
        rw [hcomp, hxps p hp, map_zero] at hev
        exact hev
    · rintro ⟨hxU, hxps⟩
      refine ⟨?_, fun p hp => ?_⟩
      · rw [← U_eK (eK.symm ∘ x)]
        simpa [Function.comp_def] using hxU
      · have hev := eval_ePoly (eK.symm ∘ x) p
        have hcomp : eK ∘ (eK.symm ∘ x) = x := by ext i; simp
        rw [hcomp, hxps (ePoly p) ⟨p, hp, rfl⟩] at hev
        exact eK.injective (by simpa [map_zero] using hev.symm)

/-! ### 3. Number Field Cost, Radical, and Projective Height Invariance -/

private lemma finrank_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [Algebra ℚ E₁] [Algebra ℚ E₂] (e : E₁ ≃ₐ[ℚ] E₂) :
    Module.finrank ℚ E₁ = Module.finrank ℚ E₂ :=
  e.toLinearEquiv.finrank_eq

private lemma discr_eq_of_algEquiv {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) :
    NumberField.discr E₁ = NumberField.discr E₂ := by
  let b := NumberField.RingOfIntegers.basis E₁
  let eO := NumberField.RingOfIntegers.mapAlgEquiv e
  let eOℤ : NumberField.RingOfIntegers E₁ ≃ₐ[ℤ] NumberField.RingOfIntegers E₂ :=
    { toRingEquiv := eO.toRingEquiv
      commutes' := fun n => by simp }
  let b' := b.map eOℤ.toLinearEquiv
  rw [← NumberField.discr_eq_discr E₁ b, Algebra.discr_eq_discr_of_algEquiv b eOℤ]
  exact NumberField.discr_eq_discr E₂ b'

private lemma cost_eq_of_algEquiv (u : ℝ) {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.cost u E₁ =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.cost u E₂ := by
  unfold _root_.OAI.NumberTheory.Vojta.Unbounded.cost
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.cost
    _root_.OAI.NumberTheory.Vojta.normalizedLogDiscriminant
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.normalizedLogDiscriminant
  rw [finrank_eq_of_algEquiv e, discr_eq_of_algEquiv e]

private lemma ringOfIntegers_mapAlgEquiv_symm_apply {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (r : NumberField.RingOfIntegers E₁) :
    NumberField.RingOfIntegers.mapAlgEquiv e.symm
      (NumberField.RingOfIntegers.mapAlgEquiv e r) = r := by
  ext1
  exact e.symm_apply_apply r.1

private lemma ringOfIntegers_mapAlgEquiv_apply_symm {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (r : NumberField.RingOfIntegers E₂) :
    NumberField.RingOfIntegers.mapAlgEquiv e
      (NumberField.RingOfIntegers.mapAlgEquiv e.symm r) = r := by
  ext1
  exact e.apply_symm_apply r.1

private noncomputable def mapSpectrum {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) :
    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E₁) ≃
      IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E₂) where
  toFun v :=
    let eO := NumberField.RingOfIntegers.mapAlgEquiv e
    ⟨v.asIdeal.map eO.toRingHom,
      Ideal.map_isPrime_of_equiv eO.toRingEquiv,
      fun h => v.ne_bot (by
        have h' := congrArg (Ideal.map (NumberField.RingOfIntegers.mapAlgEquiv e.symm).toRingHom) h
        rw [Ideal.map_map, Ideal.map_bot] at h'
        have hcomp : ((NumberField.RingOfIntegers.mapAlgEquiv e.symm).toRingHom.comp
            eO.toRingHom) = RingHom.id _ := by
          ext1 r; exact ringOfIntegers_mapAlgEquiv_symm_apply e r
        rwa [hcomp, Ideal.map_id] at h')⟩
  invFun v :=
    let eO := NumberField.RingOfIntegers.mapAlgEquiv e.symm
    ⟨v.asIdeal.map eO.toRingHom,
      Ideal.map_isPrime_of_equiv eO.toRingEquiv,
      fun h => v.ne_bot (by
        have h' := congrArg (Ideal.map (NumberField.RingOfIntegers.mapAlgEquiv e).toRingHom) h
        rw [Ideal.map_map, Ideal.map_bot] at h'
        have hcomp : ((NumberField.RingOfIntegers.mapAlgEquiv e).toRingHom.comp
            eO.toRingHom) = RingHom.id _ := by
          ext1 r; exact ringOfIntegers_mapAlgEquiv_apply_symm e r
        rwa [hcomp, Ideal.map_id] at h')⟩
  left_inv v := by
    ext1
    change Ideal.map _ (Ideal.map _ v.asIdeal) = v.asIdeal
    rw [Ideal.map_map]
    have hcomp : ((NumberField.RingOfIntegers.mapAlgEquiv e.symm).toRingHom.comp
        (NumberField.RingOfIntegers.mapAlgEquiv e).toRingHom) = RingHom.id _ := by
      ext1 r; exact ringOfIntegers_mapAlgEquiv_symm_apply e r
    rw [hcomp, Ideal.map_id]
  right_inv v := by
    ext1
    change Ideal.map _ (Ideal.map _ v.asIdeal) = v.asIdeal
    rw [Ideal.map_map]
    have hcomp : ((NumberField.RingOfIntegers.mapAlgEquiv e).toRingHom.comp
        (NumberField.RingOfIntegers.mapAlgEquiv e.symm).toRingHom) = RingHom.id _ := by
      ext1 r; exact ringOfIntegers_mapAlgEquiv_apply_symm e r
    rw [hcomp, Ideal.map_id]

private lemma absNorm_mapSpectrum {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E₁)) :
    Ideal.absNorm (mapSpectrum e v).asIdeal = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  let eO := NumberField.RingOfIntegers.mapAlgEquiv e
  exact (Nat.card_congr (Ideal.quotientEquiv v.asIdeal (mapSpectrum e v).asIdeal
    eO.toRingEquiv rfl).toEquiv).symm

private lemma ideal_pow_dvd_span_map_iff {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B]
    (eO : A ≃+* B) (I : Ideal A) (r : A) (n : ℕ) :
    (I.map eO.toRingHom) ^ n ∣ Ideal.span {eO r} ↔ I ^ n ∣ Ideal.span {r} := by
  rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, ← Ideal.map_pow, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  constructor
  · intro h
    have hmem := Ideal.mem_map_of_mem eO.symm.toRingHom h
    rw [Ideal.map_map] at hmem
    have hcomp : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id A := by
      ext x; simp
    rw [hcomp, Ideal.map_id] at hmem
    simpa using hmem
  · intro h
    exact Ideal.mem_map_of_mem eO.toRingHom h

private lemma intValuation_mapSpectrum_le {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E₁))
    (r : NumberField.RingOfIntegers E₁) :
    (mapSpectrum e v).intValuation (NumberField.RingOfIntegers.mapAlgEquiv e r) ≤
      v.intValuation r := by
  let eO := NumberField.RingOfIntegers.mapAlgEquiv e
  by_cases hr : r = 0
  · subst hr; simp
  · have hv0 : v.intValuation r ≠ 0 :=
      v.intValuation_ne_zero' ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hv0
    have hm_le : Multiplicative.toAdd m ≤ 0 := by
      have h1 : v.intValuation r ≤ 1 := v.intValuation_le_one r
      rw [← hm] at h1
      exact WithZero.exp_le_exp.mp h1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Multiplicative.toAdd m = -(n : ℤ) :=
      ⟨(-Multiplicative.toAdd m).toNat, by omega⟩
    have hm_exp : v.intValuation r = WithZero.exp (-(n : ℤ)) := by
      rw [← hm, ← hn]
      rfl
    rw [hm_exp, IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd]
    have hdvd : v.asIdeal ^ n ∣ Ideal.span {r} := by
      rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← hm_exp]
    exact (ideal_pow_dvd_span_map_iff eO.toRingEquiv v.asIdeal r n).mpr hdvd

private lemma intValuation_mapSpectrum {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E₁))
    (r : NumberField.RingOfIntegers E₁) :
    (mapSpectrum e v).intValuation (NumberField.RingOfIntegers.mapAlgEquiv e r) =
      v.intValuation r := by
  apply le_antisymm (intValuation_mapSpectrum_le e v r)
  have hback := intValuation_mapSpectrum_le e.symm (mapSpectrum e v)
    (NumberField.RingOfIntegers.mapAlgEquiv e r)
  have h1 : mapSpectrum e.symm (mapSpectrum e v) = v := (mapSpectrum e).left_inv v
  have h2 : NumberField.RingOfIntegers.mapAlgEquiv e.symm
      (NumberField.RingOfIntegers.mapAlgEquiv e r) = r :=
    ringOfIntegers_mapAlgEquiv_symm_apply e r
  simpa [h1, h2] using hback

private lemma valuation_mapSpectrum {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E₁)) (x : E₁) :
    (mapSpectrum e v).valuation E₂ (e x) = v.valuation E₁ x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers E₁) x
  have hmap : e (algebraMap (NumberField.RingOfIntegers E₁) E₁ a /
      algebraMap (NumberField.RingOfIntegers E₁) E₁ b) =
      algebraMap (NumberField.RingOfIntegers E₂) E₂ (NumberField.RingOfIntegers.mapAlgEquiv e a) /
        algebraMap (NumberField.RingOfIntegers E₂) E₂ (NumberField.RingOfIntegers.mapAlgEquiv e b) := by
    rw [map_div₀]
    rfl
  rw [hmap, map_div₀, map_div₀,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    intValuation_mapSpectrum, intValuation_mapSpectrum]

private lemma radical_eq_of_algEquiv {ι E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) (a : ι → E₁) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.radical a =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.radical (e ∘ a) := by
  classical
  unfold _root_.OAI.NumberTheory.Vojta.Unbounded.radical
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.radical
  rw [← finsum_comp_equiv (mapSpectrum e)]
  refine finsum_congr fun v => ?_
  have hval : (∀ i j, (mapSpectrum e v).valuation E₂ (e (a i)) =
      (mapSpectrum e v).valuation E₂ (e (a j))) ↔
      (∀ i j, v.valuation E₁ (a i) = v.valuation E₁ (a j)) := by
    simp only [valuation_mapSpectrum]
  simp only [Function.comp_apply, hval, absNorm_mapSpectrum, finrank_eq_of_algEquiv e]

private noncomputable def mapInfinitePlace {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) :
    NumberField.InfinitePlace E₁ ≃ NumberField.InfinitePlace E₂ where
  toFun w := w.comap e.symm.toRingHom
  invFun w := w.comap e.toRingHom
  left_inv w := by ext x; simp [NumberField.InfinitePlace.comap_apply]
  right_inv w := by ext x; simp [NumberField.InfinitePlace.comap_apply]

private lemma mapInfinitePlace_apply {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (w : NumberField.InfinitePlace E₁) (x : E₁) :
    mapInfinitePlace e w (e x) = w x := by
  change w (e.symm (e x)) = w x
  simp

private lemma mapInfinitePlace_mult {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (w : NumberField.InfinitePlace E₁) :
    (mapInfinitePlace e w).mult = w.mult := by
  have hiff : (mapInfinitePlace e w).IsReal ↔ w.IsReal :=
    NumberField.InfinitePlace.isReal_comap_iff (f := e.symm.toRingEquiv)
  by_cases hw : w.IsReal
  · have hw' : (mapInfinitePlace e w).IsReal := hiff.mpr hw
    simp only [NumberField.InfinitePlace.mult, hw, hw', ↓reduceIte]
  · have hw' : ¬ (mapInfinitePlace e w).IsReal := fun h => hw (hiff.mp h)
    simp only [NumberField.InfinitePlace.mult, hw, hw', ↓reduceIte]

private noncomputable def mapFinitePlace {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) :
    NumberField.FinitePlace E₁ ≃ NumberField.FinitePlace E₂ :=
  (NumberField.FinitePlace.equivHeightOneSpectrum.trans (mapSpectrum e)).trans
    NumberField.FinitePlace.equivHeightOneSpectrum.symm

private lemma toNNReal_congr {a b : NNReal} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b)
    (x y : WithZero (Multiplicative ℤ)) (hxy : x = y) :
    WithZeroMulInt.toNNReal ha x = WithZeroMulInt.toNNReal hb y := by
  subst hab hxy
  rfl

private lemma mapFinitePlace_apply {E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂)
    (v : NumberField.FinitePlace E₁) (x : E₁) :
    mapFinitePlace e v (e x) = v x := by
  have hv := NumberField.FinitePlace.mk_maximalIdeal v
  set u := NumberField.FinitePlace.maximalIdeal v
  have hmf : mapFinitePlace e v = NumberField.FinitePlace.mk (mapSpectrum e u) := rfl
  rw [hmf, ← hv, NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.mk_apply,
    NumberField.FinitePlace.norm_embedding', NumberField.FinitePlace.norm_embedding']
  congr 1
  exact toNNReal_congr (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (NumberField.HeightOneSpectrum.absNorm_ne_zero _)
    (by exact_mod_cast absNorm_mapSpectrum e u) _ _ (valuation_mapSpectrum e u x)

private lemma logHeight_eq_of_algEquiv {ι E₁ E₂ : Type} [Field E₁] [Field E₂]
    [NumberField E₁] [NumberField E₂] (e : E₁ ≃ₐ[ℚ] E₂) (y : ι → E₁) :
    Height.logHeight (e ∘ y) = Height.logHeight y := by
  by_cases hy : y = 0
  · subst hy
    have h0 : e ∘ (0 : ι → E₁) = 0 := by ext i; simp
    rw [h0, Height.logHeight_zero, Height.logHeight_zero]
  · have hy' : e ∘ y ≠ 0 := by
      intro h
      apply hy
      ext i
      exact e.injective (by simpa using congrFun h i)
    rw [Height.logHeight_eq_log_mulHeight, Height.logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq hy', NumberField.mulHeight_eq hy]
    congr 1
    congr 1
    · refine (Fintype.prod_equiv (mapInfinitePlace e) _ _ fun w => ?_).symm
      simp only [Function.comp_apply, mapInfinitePlace_apply, mapInfinitePlace_mult]
    · rw [← finprod_comp_equiv (mapFinitePlace e)]
      refine finprod_congr fun v => ?_
      simp only [Function.comp_apply, mapFinitePlace_apply]

private noncomputable def mapNum
    (E : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Num) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Num :=
  E.map eK.symm.toAlgHom

private noncomputable def equivMapNum
    (E : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Num) :
    (mapNum E) ≃ₐ[ℚ] E where
  toFun a := ⟨eK a.1, by
    rcases a.2 with ⟨y, hy, hyx⟩
    have hy' : eK a.1 = y := by
      rw [← hyx]
      exact eK.apply_symm_apply y
    rwa [hy']⟩
  invFun a := ⟨eK.symm a.1, ⟨a.1, a.2, rfl⟩⟩
  left_inv a := by ext1; exact eK.symm_apply_apply a.1
  right_inv a := by ext1; exact eK.apply_symm_apply a.1
  map_mul' a b := by ext1; exact map_mul eK a.1 b.1
  map_add' a b := by ext1; exact map_add eK a.1 b.1
  commutes' q := by ext1; exact eK.commutes q

private lemma rad_eq
    (E : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Num)
    [NumberField E] {ι : Type}
    (x : ι → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K) :
    letI : FiniteDimensional ℚ (mapNum E) :=
      Module.Finite.equiv (equivMapNum E).symm.toLinearEquiv
    letI : NumberField (mapNum E) := ⟨⟩
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.rad (mapNum E) x =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.rad E (eK ∘ x) := by
  classical
  let _ : FiniteDimensional ℚ (mapNum E) :=
    Module.Finite.equiv (equivMapNum E).symm.toLinearEquiv
  let _ : NumberField (mapNum E) := ⟨⟩
  unfold _root_.OAI.NumberTheory.Vojta.Unbounded.Four.rad
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.rad
  have hmem : (∀ i, x i ∈ mapNum E) ↔ (∀ i, eK (x i) ∈ E) := by
    refine forall_congr' fun i => ?_
    simp only [mapNum, IntermediateField.mem_map]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hy' : y = eK (x i) := by
        rw [← hyx]
        exact (eK.apply_symm_apply y).symm
      rwa [← hy']
    · intro h
      exact ⟨eK (x i), h, eK.symm_apply_apply _⟩
  by_cases h1 : ∀ i, x i ∈ mapNum E <;> by_cases h2 : ∀ i, eK (x i) ∈ E
  · have h2' : ∀ i, (eK ∘ x) i ∈ E := h2
    rw [dite_eq_left h1, dite_eq_left h2']
    rw [radical_eq_of_algEquiv (equivMapNum E)]
    rfl
  · exact absurd (hmem.mp h1) h2
  · exact absurd (hmem.mpr h2) h1
  · rw [dite_eq_right h1, dite_eq_right]
    intro h
    exact h2 fun i => by simpa [Function.comp_apply] using h i

private lemma hgt_eq {ι : Type}
    (x : ι → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.hgt (eK ∘ x) =
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.hgt x := by
  classical
  unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Arith.projectiveHeight
    _root_.OAI.NumberTheory.Transcendence.Arith.projectiveHeight
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Arith.jointDegree
    _root_.OAI.NumberTheory.Transcendence.Arith.jointDegree
  dsimp only
  let F₁ := IntermediateField.adjoin ℚ (Set.range x)
  let F₂ := IntermediateField.adjoin ℚ (Set.range (eK ∘ x))
  have hF_map : F₁.map eK.toAlgHom = F₂ := by
    apply le_antisymm
    · rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
  let eF : F₁ ≃ₐ[ℚ] F₂ :=
    (IntermediateField.equivMap F₁ eK.toAlgHom).trans (IntermediateField.equivOfEq hF_map)
  have hrange : (Set.range (eK ∘ x)).Finite ↔ (Set.range x).Finite := by
    rw [Set.range_comp]
    exact ⟨fun h => h.of_finite_image (eK.injective.injOn), fun h => h.image _⟩
  have hfin : FiniteDimensional ℚ F₂ ↔ FiniteDimensional ℚ F₁ :=
    ⟨fun _ => Module.Finite.equiv eF.symm.toLinearEquiv,
     fun _ => Module.Finite.equiv eF.toLinearEquiv⟩
  have hnf : NumberField F₂ ↔ NumberField F₁ :=
    ⟨fun _ => let _ : FiniteDimensional ℚ F₁ := hfin.mp inferInstance; ⟨⟩,
     fun _ => let _ : FiniteDimensional ℚ F₂ := hfin.mpr inferInstance; ⟨⟩⟩
  by_cases h2 : (Set.range (eK ∘ x)).Finite ∧ NumberField F₂ <;>
    by_cases h1 : (Set.range x).Finite ∧ NumberField F₁
  · rw [dite_eq_left h2, dite_eq_left h1]
    let : NumberField F₁ := h1.2
    let : NumberField F₂ := h2.2
    have hlog : Height.logHeight (fun i => (⟨(eK ∘ x) i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F₂)) =
        Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F₁)) :=
      logHeight_eq_of_algEquiv eF (fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩)
    rw [finrank_eq_of_algEquiv eF, hlog]
  · exact absurd ⟨hrange.mp h2.1, hnf.mp h2.2⟩ h1
  · exact absurd ⟨hrange.mpr h1.1, hnf.mpr h1.2⟩ h2
  · rw [dite_eq_right h2, dite_eq_right h1]

/-! ### 4. Bridging `Estimate`, `Forced`, `Smallest`, and `CanCompute` -/

private lemma estimate_of_oai (c : ℝ)
    (S : Set (Fin 2 → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K)) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Estimate c S →
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Estimate c
        ((fun x => eK ∘ x) '' S) := by
  intro h u hu
  obtain ⟨C, hC⟩ := h u hu
  refine ⟨C, fun E _ x hxU hxS hxE => ?_⟩
  let E' := mapNum E
  let _ : FiniteDimensional ℚ E' :=
    Module.Finite.equiv (equivMapNum E).symm.toLinearEquiv
  let _ : NumberField E' := ⟨⟩
  let x' := eK.symm ∘ x
  have hx'eq : eK ∘ x' = x := by ext i; simp [x']
  have hx'U : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.U x' := by
    rw [← U_eK, hx'eq]; exact hxU
  have hx'S : x' ∈ S := by
    rcases hxS with ⟨y, hyS, hyx⟩
    have : y = x' := by ext i; exact eK.injective (by simpa [x'] using congrFun hyx i)
    rwa [← this]
  have hx'E : ∀ i, _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x' i ∈ E' := by
    intro i
    change _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x' i ∈ mapNum E
    rw [mapNum, IntermediateField.mem_map]
    refine ⟨OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i, hxE i, ?_⟩
    have hce := coords_eK x' i
    rw [hx'eq] at hce
    rw [hce]
    exact eK.symm_apply_apply _
  have hmain := hC E' x' hx'U hx'S hx'E
  have hr : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.rad E'
      (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x') =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.rad E
        (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x) := by
    rw [rad_eq E (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x')]
    congr 1
  have hh : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
      (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x') =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
        (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x) := by
    rw [← hgt_eq (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x')]
    congr 1
  have hc : _root_.OAI.NumberTheory.Vojta.Unbounded.cost u E' =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.cost u E :=
    cost_eq_of_algEquiv u (equivMapNum E)
  rwa [hr, hh, hc] at hmain

private lemma estimate_to_oai (c : ℝ)
    (S : Set (Fin 2 → OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K)) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Estimate c S →
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Estimate c ((fun x => eK.symm ∘ x) '' S) := by
  intro h u hu
  obtain ⟨C, hC⟩ := h u hu
  refine ⟨C, fun E _ x hxU hxS hxE => ?_⟩
  let E' : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Num := E.map eK.toAlgHom
  let eE' : E ≃ₐ[ℚ] E' := IntermediateField.equivMap E eK.toAlgHom
  let _ : FiniteDimensional ℚ E' := Module.Finite.equiv eE'.toLinearEquiv
  let _ : NumberField E' := ⟨⟩
  let x' := eK ∘ x
  have hx'U : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.U x' :=
    (U_eK x).mpr hxU
  have hx'S : x' ∈ S := by
    rcases hxS with ⟨y, hyS, hyx⟩
    have : y = x' := by ext i; exact eK.symm.injective (by simpa [x'] using congrFun hyx i)
    rwa [← this]
  have hx'E : ∀ i, OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x' i ∈ E' := by
    intro i
    rw [IntermediateField.mem_map]
    exact ⟨_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i, hxE i, (coords_eK x i).symm⟩
  have hmain := hC E' x' hx'U hx'S hx'E
  have hr : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.rad E'
      (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x') =
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.rad E
        (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x) := by
    classical
    unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.rad
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.rad
    have hmem : (∀ i, OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x' i ∈ E') ↔
        (∀ i, _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i ∈ E) := by
      refine forall_congr' fun i => ?_
      rw [coords_eK, IntermediateField.mem_map]
      exact ⟨fun ⟨a, ha, hae⟩ => eK.injective hae ▸ ha, fun h => ⟨_, h, rfl⟩⟩
    by_cases h1 : ∀ i, OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x' i ∈ E' <;>
      by_cases h2 : ∀ i, _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i ∈ E
    · rw [dite_eq_left h1, dite_eq_left h2]
      have hce : (fun i => (⟨OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x' i, h1 i⟩ : E')) =
          eE' ∘ (fun i => ⟨_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i, h2 i⟩) := by
        ext i; exact coords_eK x i
      rw [hce, ← radical_eq_of_algEquiv eE']
    · exact absurd (hmem.mp h1) h2
    · exact absurd (hmem.mpr h2) h1
    · rw [dite_eq_right h1, dite_eq_right h2]
  have hh : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
      (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x') =
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
        (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x) := by
    have : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords x' =
        eK ∘ _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x := by
      ext i; exact coords_eK x i
    rw [this, hgt_eq]
  have hc : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.cost u E' =
      _root_.OAI.NumberTheory.Vojta.Unbounded.cost u E :=
    (cost_eq_of_algEquiv u eE').symm
  rwa [hr, hh, hc] at hmain

private lemma forced_of_oai (c : ℝ)
    (s : _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Curve) :
    _root_.OAI.NumberTheory.Vojta.Unbounded.Four.Forced c s →
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Forced c (toTCCurve s) := by
  rintro ⟨E, hE, hF⟩
  let _ := hE
  let E' : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Num := E.map eK.toAlgHom
  let eE' : E ≃ₐ[ℚ] E' := IntermediateField.equivMap E eK.toAlgHom
  let _ : FiniteDimensional ℚ E' := Module.Finite.equiv eE'.toLinearEquiv
  let hE' : NumberField E' := ⟨⟩
  refine ⟨E', hE', fun M p hne => ?_⟩
  have hne' : (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus s.poly \
      _root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus (ePoly.symm p)).Nonempty := by
    obtain ⟨x, hx1, hx2⟩ := hne
    refine ⟨eK.symm ∘ x, ?_, ?_⟩
    · exact (mem_locus_ePoly' x s.poly).mp hx1
    · intro h
      apply hx2
      have := (mem_locus_ePoly' x (ePoly.symm p)).mpr h
      simpa using this
  obtain ⟨x, ⟨hx1, hx2⟩, hxE, hgt⟩ := hF M (ePoly.symm p) hne'
  refine ⟨eK ∘ x, ⟨(mem_locus_ePoly x s.poly).mpr hx1, ?_⟩, ?_, ?_⟩
  · intro h
    apply hx2
    have := (mem_locus_ePoly x (ePoly.symm p)).mp (by simpa using h)
    exact this
  · intro i
    rw [IntermediateField.mem_map]
    exact ⟨_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i, hxE i, (coords_eK x i).symm⟩
  · have hr : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.rad E'
        (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords (eK ∘ x)) =
        _root_.OAI.NumberTheory.Vojta.Unbounded.Four.rad E
          (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x) := by
      classical
      unfold OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.rad
        _root_.OAI.NumberTheory.Vojta.Unbounded.Four.rad
      have hmem : (∀ i, OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords
            (eK ∘ x) i ∈ E') ↔
          (∀ i, _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i ∈ E) := by
        refine forall_congr' fun i => ?_
        rw [coords_eK, IntermediateField.mem_map]
        exact ⟨fun ⟨a, ha, hae⟩ => eK.injective hae ▸ ha, fun h => ⟨_, h, rfl⟩⟩
      by_cases h1 : ∀ i, OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords (eK ∘ x) i ∈ E' <;>
        by_cases h2 : ∀ i, _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i ∈ E
      · rw [dite_eq_left h1, dite_eq_left h2]
        have hce : (fun i => (⟨OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords (eK ∘ x) i, h1 i⟩ : E')) =
            eE' ∘ (fun i => ⟨_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x i, h2 i⟩) := by
          ext i; exact coords_eK x i
        rw [hce, ← radical_eq_of_algEquiv eE']
      · exact absurd (hmem.mp h1) h2
      · exact absurd (hmem.mpr h2) h1
      · rw [dite_eq_right h1, dite_eq_right h2]
    have hh : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
        (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords (eK ∘ x)) =
        _root_.OAI.NumberTheory.Vojta.Unbounded.Four.hgt
          (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x) := by
      have : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.coords (eK ∘ x) =
          eK ∘ _root_.OAI.NumberTheory.Vojta.Unbounded.Four.coords x := by
        ext i; exact coords_eK x i
      rw [this, hgt_eq]
    rwa [hr, hh]

private lemma smallest_bridge (c : ℝ) (hc : 1 < c) :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.Smallest c := by
  have hS := (_root_.OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception.1 c hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bad_eq]
    exact hS.finite.image _
  · rw [equation_eq]
    intro h0
    exact hS.nonzero (ePoly.injective (by simpa using h0))
  · rw [exceptional_eq, equation_eq, locus_ePoly, hS.union_eq]
  · obtain ⟨q, hq⟩ := hS.rational
    refine ⟨q, ?_⟩
    rw [equation_eq, ← hq, ePoly_apply, MvPolynomial.map_map]
    congr 1
  · rw [exceptional_eq]
    obtain ⟨ps, hps⟩ := hS.closed
    refine ⟨ePoly '' ps, ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hps] at hy
      refine ⟨(U_eK y).mpr hy.1, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [eval_ePoly, hy.2 p hp, map_zero]
    · rintro ⟨hxU, hxps⟩
      refine ⟨eK.symm ∘ x, ?_, by ext i; simp⟩
      rw [hps]
      refine ⟨(U_eK (eK.symm ∘ x)).mp (by simpa [Function.comp_def] using hxU), fun p hp => ?_⟩
      have hev := eval_ePoly (eK.symm ∘ x) p
      have hcomp : eK ∘ (eK.symm ∘ x) = x := by ext i; simp
      rw [hcomp, hxps (ePoly p) ⟨p, hp, rfl⟩] at hev
      exact eK.injective (by simpa [map_zero] using hev.symm)
  · obtain ⟨x, hxU, hxexc⟩ := hS.proper
    refine ⟨eK ∘ x, (U_eK x).mpr hxU, ?_⟩
    rw [exceptional_eq]
    rintro ⟨y, hy, hyx⟩
    apply hxexc
    have : x = y := by ext i; exact eK.injective (congrFun hyx i).symm
    rwa [this]
  · intro p hne
    have hne' : (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.exceptional c \
        _root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus (ePoly.symm p)).Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := hne
      rw [exceptional_eq] at hx1
      obtain ⟨y, hy, rfl⟩ := hx1
      refine ⟨y, hy, fun h => hx2 ?_⟩
      have := (mem_locus_ePoly y (ePoly.symm p)).mpr h
      simpa using this
    have hinf := hS.no_isolated (ePoly.symm p) hne'
    have hinj : Function.Injective (fun (y : Fin 2 → _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K) => eK ∘ y) :=
      fun x y hxy => by ext i; exact eK.injective (congrFun hxy i)
    refine (hinf.image hinj.injOn).mono ?_
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [exceptional_eq]
      exact ⟨y, hy1, rfl⟩
    · intro h
      apply hy2
      exact (mem_locus_ePoly y (ePoly.symm p)).mp (by simpa using h)
  · have hcompl : (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.exceptional c)ᶜ =
        (fun x => eK ∘ x) '' (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.exceptional c)ᶜ := by
      ext x
      rw [exceptional_eq]
      simp only [Set.mem_compl_iff, Set.mem_image]
      constructor
      · intro hx
        exact ⟨eK.symm ∘ x, fun h => hx ⟨eK.symm ∘ x, h, by ext i; simp⟩, by ext i; simp⟩
      · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
        apply hy
        have : z = y := by ext i; exact eK.injective (congrFun hzy i)
        rwa [← this]
    rw [hcompl]
    exact estimate_of_oai c _ hS.upper
  · intro Z hZ hEst
    have hcompl : ((fun x => eK.symm ∘ x) '' Z)ᶜ = (fun x => eK.symm ∘ x) '' Zᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_image]
      constructor
      · intro hx
        exact ⟨eK ∘ x, fun h => hx ⟨eK ∘ x, h, by ext i; simp⟩, by ext i; simp⟩
      · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
        apply hy
        have : z = y := by ext i; exact eK.symm.injective (congrFun hzy i)
        rwa [← this]
    have hsub := hS.minimal ((fun x => eK.symm ∘ x) '' Z) ((closed_iff Z).mp hZ)
      (hcompl ▸ estimate_to_oai c Zᶜ hEst)
    rw [exceptional_eq]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hsub hy
    have hz_eq : eK ∘ y = z := by
      ext i
      exact (eK.symm_apply_eq.mp (congrFun hzy i)).symm
    change (eK ∘ y) ∈ Z
    rwa [hz_eq]
  · intro s hsBox
    have hgood := hS.good (ofTCCurve s) (fun h => hsBox (by
      rw [← toTCCurve_ofTCCurve s]
      exact (box_iff c _).mpr h))
    have hloc : OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.locus s.poly =
        (fun x => eK ∘ x) '' _root_.OAI.NumberTheory.Vojta.Unbounded.Four.locus
          (ofTCCurve s).poly := by
      rw [← locus_ePoly]
      simp [ofTCCurve]
    rw [hloc]
    exact estimate_of_oai c _ hgood
  · intro s hsBox
    have hforced := hS.forced (ofTCCurve s) ((box_iff c (ofTCCurve s)).mp
      (by simpa [toTCCurve_ofTCCurve] using hsBox))
    simpa [toTCCurve_ofTCCurve] using forced_of_oai c (ofTCCurve s) hforced

/-! ### 5. `Effective` Decoding Agreement and `CanCompute` -/

private lemma decodeRat_eq
    (z : OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.RatCode) :
    _root_.OAI.NumberTheory.Transcendence.Effective.decodeRat z =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodeRat z :=
  rfl

private lemma decodeComplex_eq
    (z : OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.ComplexCode) :
    _root_.OAI.NumberTheory.Transcendence.Effective.decodeComplex z =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodeComplex z :=
  rfl

private lemma decodePoly_rat_eq (n : ℕ)
    (l : OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.PolyCode
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.RatCode) :
    _root_.OAI.NumberTheory.Transcendence.Effective.decodePoly
        _root_.OAI.NumberTheory.Transcendence.Effective.decodeRat n l =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodePoly
        OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodeRat n l :=
  rfl

private lemma ePoly_decodePoly_complex
    (l : OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.PolyCode
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.ComplexCode) :
    ePoly (_root_.OAI.NumberTheory.Transcendence.Effective.decodePoly
        (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.toQbar.symm ∘
          _root_.OAI.NumberTheory.Transcendence.Effective.decodeComplex) 2 l) =
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodePoly
        (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.toQbar.symm ∘
          OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodeComplex) 2 l := by
  unfold _root_.OAI.NumberTheory.Transcendence.Effective.decodePoly
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodePoly
  rw [ePoly_apply, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun ⟨idxs, c⟩ _ => ?_)
  simp only [Function.comp_apply, map_mul, MvPolynomial.map_C, map_list_prod]
  refine congrArg₂ (· * ·) ?_ ?_
  · congr 1
  · simp only [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply]
    split_ifs <;> simp

private lemma canCompute_bridge :
    OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.CanCompute
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.toQbar
      OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.bad := by
  obtain ⟨f, hf_comp, hf_spec⟩ :=
    _root_.OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception.2
  refine ⟨f, hf_comp, fun c hc => ?_⟩
  obtain ⟨hprod, hbad, hnodup, hq_idx, hps_desc⟩ := hf_spec c hc
  dsimp only at hprod hbad hnodup hq_idx hps_desc ⊢
  let ps₀ := (f c).2.map (_root_.OAI.NumberTheory.Transcendence.Effective.decodePoly
    (_root_.OAI.NumberTheory.Vojta.Unbounded.Four.toQbar.symm ∘
      _root_.OAI.NumberTheory.Transcendence.Effective.decodeComplex) 2)
  have hps_eq : (f c).2.map (OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodePoly
      (OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.toQbar.symm ∘
        OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodeComplex) 2) =
      ps₀.map ePoly := by
    simp only [ps₀, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    exact (ePoly_decodePoly_complex l).symm
  rw [hps_eq]
  refine ⟨?_, ?_, ?_, hq_idx, hps_desc⟩
  · have hmap : MvPolynomial.map (algebraMap ℚ
        OddSquareTrinomialFiniteness.OAI.NumberTheory.Vojta.Unbounded.Four.K)
        (OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodePoly
          OddSquareTrinomialFiniteness.OAI.NumberTheory.Transcendence.Effective.decodeRat 2 (f c).1) =
        ePoly (MvPolynomial.map (algebraMap ℚ _root_.OAI.NumberTheory.Vojta.Unbounded.Four.K)
          (_root_.OAI.NumberTheory.Transcendence.Effective.decodePoly
            _root_.OAI.NumberTheory.Transcendence.Effective.decodeRat 2 (f c).1)) := by
      rw [ePoly_apply, MvPolynomial.map_map, decodePoly_rat_eq]
      congr 1
    rw [hmap, hprod]
    change ePoly ps₀.prod = (ps₀.map ePoly).prod
    exact map_list_prod ePoly.toRingHom ps₀
  · intro p
    rw [List.mem_map, bad_eq, ← decodeRat_eq c]
    constructor
    · rintro ⟨p', hp', rfl⟩
      exact ⟨p', (hbad p').mp hp', rfl⟩
    · rintro ⟨p', hp', rfl⟩
      exact ⟨p', (hbad p').mpr hp', rfl⟩
  · exact hnodup.map ePoly.injective

/-- Kernel-checked bridge from `ComparatorChallenges.MinimalFourTermException.minimal_four_term_exception`
to `TensorConsequences.OddSquareTrinomialFiniteness.OAI.MinimalFourTermException`. -/
public theorem minimalFourTermException_bridge :
    OddSquareTrinomialFiniteness.OAI.MinimalFourTermException :=
  ⟨smallest_bridge, canCompute_bridge⟩

/-! ## Instantiated Headline Theorem -/

public theorem verified_odd_square_trinomial_finiteness
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Set.Finite {t : ℤ × ℤ × ℕ × ℕ |
      let (x, y, m, q) := t
      2 ≤ |x| ∧ 2 ≤ |y| ∧ Int.gcd x b = 1 ∧ 2 ≤ m ∧ 2 ≤ q ∧
      4 * b * x ≠ a ^ 2 ∧ y ^ q = x ^ (2 * m + 1) + a * x ^ m + b} :=
  OddSquareTrinomialFiniteness.odd_square_trinomial_finiteness
    minimalFourTermException_bridge ha hb

end Bridge.MinimalFourTermException
