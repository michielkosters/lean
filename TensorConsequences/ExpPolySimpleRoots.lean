module

public import Mathlib
public import FormalConjecturesProofs.SchanuelInterface

/-!
# Simple Roots of Squarefree Exponential and Logarithmic Polynomial Equations

This module proves that **no squarefree polynomial equation $P(x, e^x) = 0$ (or $P(x, \ln x) = 0$)
over $\overline{\mathbb{Q}}$ can ever have a repeated root**, even when the algebraic curve
$P(X, Y) = 0$ has singular points:

1. **Complex Simple-Roots Theorem**
   (`exp_poly_no_repeated_root`, `exp_poly_no_repeated_root_eval`):
   Under `OAI.FinrankSpanDiscrepancy` (`SchanuelDiscrepancies.finrank_span_discrepancy`) and
   `OAI.SchanuelConjecture` (`SchanuelInterface.SchanuelConjecture`), for any nonzero squarefree
   $P \in \overline{\mathbb{Q}}[X, Y]$ and any $z_0 \in \mathbb{C} \setminus \{0\}$, if
   $P(z_0, e^{z_0}) = 0$, then
   $$\frac{d}{dz}\bigl(P(z, e^z)\bigr)\Big|_{z=z_0}
     = P_X(z_0, e^{z_0}) + e^{z_0} P_Y(z_0, e^{z_0}) \neq 0.$$
   *Proof:* Assuming $P_X(z_0, e^{z_0}) + e^{z_0} P_Y(z_0, e^{z_0}) = 0$, applying the Kähler
   differential $d = \mathrm{KaehlerDifferential.D}\;\mathbb{Q}\;\mathbb{C}$ to
   $P(z_0, e^{z_0}) = 0$ forces $P_X(z_0, e^{z_0}) = P_Y(z_0, e^{z_0}) = 0$ via
   `expDiscrepancy z₀ ≠ 0`. Passing between $\overline{\mathbb{Q}}[X, Y]$ and
   $\overline{\mathbb{Q}}(Y)[X]$ (and $\overline{\mathbb{Q}}(X)[Y]$), squarefreeness of $P$ gives
   Bézout identities $A P + B P_X = D(Y) \neq 0$ and $A' P + B' P_Y = D'(X) \neq 0$, forcing both
   $z_0$ and $e^{z_0}$ to be algebraic over $\mathbb{Q}$, contradicting Lindemann–Weierstrass
   (`SchanuelConjecture` at $n = 1$).

2. **Logarithmic Simple-Roots Corollary**
   (`log_poly_no_repeated_root_eval`, `log_poly_no_repeated_root`,
    `real_log_poly_no_repeated_root`):
   For any nonzero squarefree $P \in \overline{\mathbb{Q}}[X, Y]$, any $w_0 \in \mathbb{C} \setminus
   \{0, 1\}$, and any $z_0 \in \mathbb{C}$ with $e^{z_0} = w_0$ (in particular $z_0 = \ln w_0$ on
   the slit plane `Complex.slitPlane` or on $(0, \infty) \setminus \{1\}$),
   $P(w_0, z_0) = 0 \implies w_0 P_X(w_0, z_0) + P_Y(w_0, z_0) \neq 0$, and hence
   $\frac{d}{dw}\bigl(P(w, \ln w)\bigr)\big|_{w=w_0} \neq 0$.

3. **$p$-Adic Simple-Roots Theorem** (`padic_exp_poly_no_repeated_root`):
   Under `OAI.PadicFinrankSpanDiscrepancy` and `OAI.PadicSchanuel`
   (`OAI.trdeg_ge_rationalRank`), for any nonzero squarefree
   $P \in \overline{\mathbb{Q}}_p^{\mathrm{alg}}[X, Y]$ and any $z_0 \in D_p \setminus \{0\}$
   (`‖z₀‖ < OAI.expRadius p`), if $P(z_0, \exp_p(z_0)) = 0$, then
   $P_X(z_0, \exp_p(z_0)) + \exp_p(z_0) P_Y(z_0, \exp_p(z_0)) \neq 0$.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.ExpPolySimpleRoots

open KaehlerDifferential

/-! ## Verbatim OAI Interfaces (`SchanuelDiscrepancies`, `Schanuel`, `PadicSchanuel`) -/

namespace OAI

open NormedSpace

/-- Verbatim statement of Schanuel's conjecture
(`OAI.NumberTheory.Transcendence.schanuel`, via `FormalConjecturesProofs.SchanuelConjecture`). -/
abbrev SchanuelConjecture : Prop :=
  FormalConjecturesProofs.SchanuelConjecture

/-- The exponential discrepancy 1-form on `ℂ`
(`SchanuelDiscrepancies.expDiscrepancy`):
`dz - (exp z)⁻¹ • d(exp z)`. -/
def expDiscrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  KaehlerDifferential.D ℚ ℂ z -
    (Complex.exp z)⁻¹ • KaehlerDifferential.D ℚ ℂ (Complex.exp z)

/-- `Fin n` + `LinearIndependent ℚ z` specialization of
`SchanuelDiscrepancies.finrank_span_discrepancy` (mathematically equivalent). -/
def FinrankSpanDiscrepancy : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    Module.finrank ℂ (Submodule.span ℂ (Set.range (expDiscrepancy ∘ z))) = n

/-- The radius of convergence of the $p$-adic exponential
(`PadicComplex.expRadius` from `PadicSchanuel.lean`). -/
def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

/-- Rational rank of a finite tuple
(`OAI.NumberTheory.Transcendence.PadicSchanuel.rationalRank`). -/
def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The $p$-adic exponential on `ℂ_[p]`
(`NormedSpace.exp` used in `PadicSchanuel.lean`). -/
abbrev padicExp {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  NormedSpace.exp

/-- The algebraic numbers inside `ℂ_[p]`
(`OAI.NumberTheory.Transcendence.PadicLogarithms.cpAlg`). -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] :=
  algebraicClosure ℚ ℂ_[p]

/-- The $p$-adic exponential discrepancy 1-form on `ℂ_[p]`
(`PadicSchanuel.padicExpDiscrepancy`). -/
def padicExpDiscrepancy (p : ℕ) [Fact p.Prime] (w : ℂ_[p]) : Ω[ℂ_[p]⁄ℚ] :=
  KaehlerDifferential.D ℚ ℂ_[p] w -
    (padicExp w)⁻¹ • KaehlerDifferential.D ℚ ℂ_[p] (padicExp w)

/-- `Fin n` + `LinearIndependent ℚ z` specialization of
`PadicSchanuel.finrank_span_discrepancy` (using negated `padicExpDiscrepancy` sign,
which preserves `ℂ_[p]`-span and is mathematically equivalent). -/
def PadicFinrankSpanDiscrepancy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]),
    (∀ i, ‖z i‖ < expRadius p) →
    LinearIndependent ℚ z →
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (padicExpDiscrepancy p ∘ z))) = n

/-- Verbatim statement of `OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank`. -/
def trdeg_ge_rationalRank : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]),
    (∀ i, ‖z i‖ < expRadius p) →
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (padicExp ∘ z)))

/-- Alias for `OAI.trdeg_ge_rationalRank` ($p$-adic Schanuel conjecture). -/
abbrev PadicSchanuel : Prop :=
  trdeg_ge_rationalRank

end OAI

/-! ## Squarefree Bivariate Polynomial Algebra -/

section SquarefreeBivariate

/-- Algebra isomorphism `MvPolynomial (Fin 2) F ≃ₐ[F] Polynomial (Polynomial F)`,
sending `X 0 ↦ Polynomial.X` and `X 1 ↦ Polynomial.C Polynomial.X`. -/
private def mvFin2Equiv (F : Type*) [CommSemiring F] :
    MvPolynomial (Fin 2) F ≃ₐ[F] Polynomial (Polynomial F) :=
  (MvPolynomial.finSuccEquiv F 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv F (Fin 1)))

private lemma mvFin2Equiv_X_zero {F : Type*} [CommSemiring F] :
    mvFin2Equiv F (MvPolynomial.X 0) = Polynomial.X := by
  simp [mvFin2Equiv, MvPolynomial.finSuccEquiv_X_zero]

private lemma mvFin2Equiv_X_one {F : Type*} [CommSemiring F] :
    mvFin2Equiv F (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1, mvFin2Equiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.uniqueAlgEquiv]

private lemma mvFin2Equiv_C {F : Type*} [CommSemiring F] (a : F) :
    mvFin2Equiv F (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  simp [mvFin2Equiv, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv]

private lemma mvFin2Equiv_derivative {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin 2) F) :
    Polynomial.derivative (mvFin2Equiv F P) = mvFin2Equiv F (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [mvFin2Equiv_C]
  | add P Q hP hQ =>
    simp [map_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, Polynomial.derivative_mul, hP, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    fin_cases i
    · simp [mvFin2Equiv_X_zero]
    · simp [mvFin2Equiv_X_one]

private lemma aeval_mvFin2_eq_eval₂ {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (x₀ y₀ : K) (P : MvPolynomial (Fin 2) F) :
    MvPolynomial.aeval ![x₀, y₀] P =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap F K) y₀) x₀ (mvFin2Equiv F P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [mvFin2Equiv_C]
  | add P Q hP hQ =>
    simp [map_add, Polynomial.eval₂_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X, hP, map_mul, Polynomial.eval₂_mul]
    fin_cases i
    · simp [mvFin2Equiv_X_zero]
    · simp [mvFin2Equiv_X_one]

private lemma aeval_mvFin2_symm_C {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (x₀ y₀ : K) (D : Polynomial F) :
    MvPolynomial.aeval ![x₀, y₀] ((mvFin2Equiv F).symm (Polynomial.C D)) =
      Polynomial.aeval y₀ D := by
  rw [aeval_mvFin2_eq_eval₂, (mvFin2Equiv F).apply_symm_apply, Polynomial.eval₂_C]
  rfl

private lemma squarefree_map_mulEquiv {M N : Type*} [Monoid M] [Monoid N]
    (e : M ≃* N) {x : M} (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have hy' : e.symm y * e.symm y ∣ x := by
    obtain ⟨z, hz⟩ := hy
    refine ⟨e.symm z, ?_⟩
    have h1 := congrArg e.symm hz
    simpa [map_mul] using h1
  have hu := hx (e.symm y) hy'
  simpa using hu.map e.toMonoidHom

private lemma isUnit_of_associated_isUnit {M : Type*} [CommMonoid M] {a b : M}
    (h : Associated a b) (ha : IsUnit a) : IsUnit b := by
  obtain ⟨u, rfl⟩ := h
  exact ha.mul u.isUnit

private lemma associated_of_C_mul_eq_C_mul {K : Type*} [Field K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {p q : Polynomial K}
    (h : Polynomial.C a * p = Polynomial.C b * q) :
    Associated p q := by
  refine ⟨⟨Polynomial.C (a * b⁻¹), Polynomial.C (b * a⁻¹), ?_, ?_⟩, ?_⟩
  · rw [← Polynomial.C_mul]
    have hab : (a * b⁻¹) * (b * a⁻¹) = 1 := by field_simp
    rw [hab, Polynomial.C_1]
  · rw [← Polynomial.C_mul]
    have hba : (b * a⁻¹) * (a * b⁻¹) = 1 := by field_simp
    rw [hba, Polynomial.C_1]
  · change p * Polynomial.C (a * b⁻¹) = q
    have hq : q = Polynomial.C b⁻¹ * (Polynomial.C b * q) := by
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hb, Polynomial.C_1, one_mul]
    rw [hq, ← h, ← mul_assoc, ← Polynomial.C_mul]
    ring_nf

private lemma squarefree_map_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] {P : Polynomial R} (hP : Squarefree P) :
    Squarefree (P.map (algebraMap R (FractionRing R))) := by
  let _ : NormalizedGCDMonoid R := Nonempty.some inferInstance
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hP0 : P ≠ 0 := hP.ne_zero
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    rw [zero_mul, zero_dvd_iff] at hq
    exfalso
    apply hP0
    exact Polynomial.map_injective f hf (by simpa using hq)
  · let n : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) q
    have hn0 : n ≠ 0 :=
      (IsLocalization.integerNormalization_eq_zero_iff (M := nonZeroDivisors R) le_rfl q).not.mpr
        hq0
    let c : R := n.content
    have hc0 : c ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hn0
    let q₀ : Polynomial R := n.primPart
    have hq₀_prim : q₀.IsPrimitive := Polynomial.isPrimitive_primPart n
    have hn_eq : n = Polynomial.C c * q₀ := n.eq_C_content_mul_primPart
    obtain ⟨b, hb_mem, hb_eq⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have hfb0 : f b ≠ 0 := (map_ne_zero_iff f hf).mpr hb0
    have hfc0 : f c ≠ 0 := (map_ne_zero_iff f hf).mpr hc0
    have hq_assoc : Associated (q₀.map f) q := by
      have hsmul : b • q = Polynomial.C (f b) * q := by
        ext k
        simp [Algebra.smul_def, f]
      have hmul : Polynomial.C (f c) * (q₀.map f) = Polynomial.C (f b) * q := by
        calc Polynomial.C (f c) * (q₀.map f)
            = (Polynomial.C c * q₀).map f := by rw [Polynomial.map_mul, Polynomial.map_C]
          _ = n.map f := by rw [← hn_eq]
          _ = b • q := hb_eq
          _ = Polynomial.C (f b) * q := hsmul
      exact associated_of_C_mul_eq_C_mul hfc0 hfb0 hmul
    have hsq_assoc : Associated ((q₀ * q₀).map f) (q * q) := by
      rw [Polynomial.map_mul]
      exact hq_assoc.mul_mul hq_assoc
    have hdvd_L : (q₀ * q₀).map f ∣ P.map f := hsq_assoc.dvd_iff_dvd_left.mpr hq
    have hprim_sq : (q₀ * q₀).IsPrimitive := hq₀_prim.mul hq₀_prim
    have hdvd_R : q₀ * q₀ ∣ P := hprim_sq.dvd_of_fraction_map_dvd_fraction_map hdvd_L
    have hq₀_unit : IsUnit q₀ := hP q₀ hdvd_R
    exact isUnit_of_associated_isUnit hq_assoc (hq₀_unit.map (Polynomial.mapRingHom f))

private lemma exists_bezout_mvFin2_zero {F : Type*} [Field F] [CharZero F]
    {P : MvPolynomial (Fin 2) F} (hP : Squarefree P) :
    ∃ (A B : MvPolynomial (Fin 2) F) (D : Polynomial F),
      D ≠ 0 ∧
      A * P + B * MvPolynomial.pderiv 0 P = (mvFin2Equiv F).symm (Polynomial.C D) := by
  let R := Polynomial F
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  let Q : Polynomial R := mvFin2Equiv F P
  have hQ_sq : Squarefree Q := squarefree_map_mulEquiv (mvFin2Equiv F).toMulEquiv hP
  let QL : Polynomial (FractionRing R) := Q.map f
  have hQL_sq : Squarefree QL := squarefree_map_fractionRing hQ_sq
  have hCharZeroL : CharZero (FractionRing R) := IsFractionRing.charZero R
  have hPerfL : PerfectField (FractionRing R) := PerfectField.ofCharZero
  have hQL_sep : QL.Separable := PerfectField.separable_iff_squarefree.mpr hQL_sq
  have hCop : IsCoprime QL QL.derivative := (Polynomial.separable_def QL).mp hQL_sep
  obtain ⟨a, b, hab⟩ := hCop
  obtain ⟨da, hda_mem, hda_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨db, hdb_mem, hdb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  let a₀ : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) a
  let b₀ : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) b
  have hda0 : da ≠ 0 := nonZeroDivisors.ne_zero hda_mem
  have hdb0 : db ≠ 0 := nonZeroDivisors.ne_zero hdb_mem
  let D : R := da * db
  have hD0 : D ≠ 0 := mul_ne_zero hda0 hdb0
  have hIdL :
      ((Polynomial.C db * a₀) * Q + (Polynomial.C da * b₀) * Q.derivative).map f =
        (Polynomial.C D).map f := by
    have ha_map : a₀.map f = Polynomial.C (f da) * a := by
      have hsmul : da • a = Polynomial.C (f da) * a := by
        ext k
        simp [Algebra.smul_def, f]
      exact hda_eq.trans hsmul
    have hb_map : b₀.map f = Polynomial.C (f db) * b := by
      have hsmul : db • b = Polynomial.C (f db) * b := by
        ext k
        simp [Algebra.smul_def, f]
      exact hdb_eq.trans hsmul
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha_map, hb_map]
    dsimp only [QL] at hab
    calc (Polynomial.C (f db) * (Polynomial.C (f da) * a)) * Q.map f +
          (Polynomial.C (f da) * (Polynomial.C (f db) * b)) * Q.derivative.map f
        = (Polynomial.C (f db) * (Polynomial.C (f da) * a)) * Q.map f +
            (Polynomial.C (f da) * (Polynomial.C (f db) * b)) * (Q.map f).derivative := by
            rw [Polynomial.derivative_map]
      _ = Polynomial.C (f (da * db)) * (a * Q.map f + b * (Q.map f).derivative) := by
            rw [map_mul, Polynomial.C_mul]
            ring
      _ = Polynomial.C (f D) * 1 := by rw [hab]
      _ = Polynomial.C (f D) := mul_one _
  have hIdR : (Polynomial.C db * a₀) * Q + (Polynomial.C da * b₀) * Q.derivative =
      Polynomial.C D :=
    Polynomial.map_injective f hf hIdL
  refine ⟨(mvFin2Equiv F).symm (Polynomial.C db * a₀),
    (mvFin2Equiv F).symm (Polynomial.C da * b₀), D, hD0, ?_⟩
  apply (mvFin2Equiv F).injective
  simp only [map_add, map_mul, (mvFin2Equiv F).apply_symm_apply, ← mvFin2Equiv_derivative]
  exact hIdR

private lemma isAlgebraic_snd_of_squarefree_pderiv_zero
    {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    {P : MvPolynomial (Fin 2) F} (hP : Squarefree P)
    {x₀ y₀ : K}
    (hP0 : MvPolynomial.aeval ![x₀, y₀] P = 0)
    (hPx0 : MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv 0 P) = 0) :
    IsAlgebraic F y₀ := by
  obtain ⟨A, B, D, hD0, hId⟩ := exists_bezout_mvFin2_zero hP
  have hEval := congrArg (MvPolynomial.aeval ![x₀, y₀]) hId
  rw [map_add, map_mul, map_mul, hP0, hPx0, mul_zero, mul_zero, add_zero,
    aeval_mvFin2_symm_C] at hEval
  exact ⟨D, hD0, hEval.symm⟩

private lemma pderiv_rename_swap_zero {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin 2) F) :
    MvPolynomial.pderiv 0 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.pderiv_mul, hP, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    fin_cases i
    · have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
      simp [h0]
    · have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
      simp [h1]

private lemma aeval_rename_swap {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (x₀ y₀ : K) (P : MvPolynomial (Fin 2) F) :
    MvPolynomial.aeval ![y₀, x₀] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) =
      MvPolynomial.aeval ![x₀, y₀] P := by
  rw [MvPolynomial.aeval_rename]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma isAlgebraic_fst_of_squarefree_pderiv_one
    {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    {P : MvPolynomial (Fin 2) F} (hP : Squarefree P)
    {x₀ y₀ : K}
    (hP0 : MvPolynomial.aeval ![x₀, y₀] P = 0)
    (hPy0 : MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv 1 P) = 0) :
    IsAlgebraic F x₀ := by
  let Q : MvPolynomial (Fin 2) F := MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P
  have hQ_sq : Squarefree Q :=
    squarefree_map_mulEquiv (MvPolynomial.renameEquiv F (Equiv.swap (0 : Fin 2) 1)).toMulEquiv hP
  have hQ0 : MvPolynomial.aeval ![y₀, x₀] Q = 0 := by
    rw [aeval_rename_swap, hP0]
  have hQx0 : MvPolynomial.aeval ![y₀, x₀] (MvPolynomial.pderiv 0 Q) = 0 := by
    rw [show Q = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P from rfl,
      pderiv_rename_swap_zero, aeval_rename_swap, hPy0]
  exact isAlgebraic_snd_of_squarefree_pderiv_zero hQ_sq hQ0 hQx0

private lemma isAlgebraic_rat_of_isAlgebraic_algClosure {K : Type*} [Field K] [CharZero K]
    {x : K} (hx : IsAlgebraic (algebraicClosure ℚ K) x) :
    IsAlgebraic ℚ x := by
  let F := algebraicClosure ℚ K
  let L : IntermediateField F K := IntermediateField.adjoin F {x}
  have hLF : Algebra.IsAlgebraic F L :=
    IntermediateField.isAlgebraic_adjoin fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]
      exact hx.isIntegral
  have hFQ : Algebra.IsAlgebraic ℚ F := algebraicClosure.isAlgebraic ℚ K
  have hLQ : Algebra.IsAlgebraic ℚ L :=
    Algebra.IsAlgebraic.trans (R := ℚ) (S := F) (A := L)
  have hxL : IsAlgebraic ℚ (⟨x, IntermediateField.subset_adjoin F {x} rfl⟩ : L) :=
    hLQ.isAlgebraic _
  simpa using hxL.algHom (L.restrictScalars ℚ).val

/-- If `P : MvPolynomial (Fin 2) (algebraicClosure ℚ K)` is squarefree and
`P(x₀, y₀) = P_X(x₀, y₀) = P_Y(x₀, y₀) = 0`, then both `x₀` and `y₀` are algebraic over `ℚ`. -/
private lemma isAlgebraic_both_of_squarefree_pderiv_eq_zero
    {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Fin 2) (algebraicClosure ℚ K)} (hP : Squarefree P)
    {x₀ y₀ : K}
    (hP0 : MvPolynomial.aeval ![x₀, y₀] P = 0)
    (hPx0 : MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv 0 P) = 0)
    (hPy0 : MvPolynomial.aeval ![x₀, y₀] (MvPolynomial.pderiv 1 P) = 0) :
    IsAlgebraic ℚ x₀ ∧ IsAlgebraic ℚ y₀ :=
  ⟨isAlgebraic_rat_of_isAlgebraic_algClosure
      (isAlgebraic_fst_of_squarefree_pderiv_one hP hP0 hPy0),
    isAlgebraic_rat_of_isAlgebraic_algClosure
      (isAlgebraic_snd_of_squarefree_pderiv_zero hP hP0 hPx0)⟩

end SquarefreeBivariate

/-! ## Kähler Differential & Discrepancy Helpers -/

section KaehlerHelpers

/-- In characteristic zero, every algebraic element over `ℚ` has vanishing Kähler differential. -/
private lemma kaehler_D_eq_zero_of_isAlgebraic_field {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : IsAlgebraic ℚ α) :
    KaehlerDifferential.D ℚ K α = 0 := by
  let P : Polynomial ℚ := minpoly ℚ α
  have hInt : IsIntegral ℚ α := hα.isIntegral
  have hIrr : Irreducible P := minpoly.irreducible hInt
  have hSep : Polynomial.Separable P := hIrr.separable
  have hDerivNe : Polynomial.aeval α (Polynomial.derivative P) ≠ 0 :=
    hSep.aeval_derivative_ne_zero (minpoly.aeval ℚ α)
  have hD : KaehlerDifferential.D ℚ K (Polynomial.aeval α P) = 0 := by
    rw [minpoly.aeval ℚ α, map_zero]
  rw [Derivation.map_aeval] at hD
  exact (smul_eq_zero.mp hD).resolve_left hDerivNe

/-- Multivariate polynomial chain rule for `KaehlerDifferential.D ℚ K` over
`algebraicClosure ℚ K`. -/
private lemma kaehler_D_mvPolynomial_aeval_fin2 {K : Type*} [Field K] [CharZero K]
    (x : Fin 2 → K) (P : MvPolynomial (Fin 2) (algebraicClosure ℚ K)) :
    KaehlerDifferential.D ℚ K (MvPolynomial.aeval x P) =
      (MvPolynomial.aeval x (MvPolynomial.pderiv 0 P)) • KaehlerDifferential.D ℚ K (x 0) +
      (MvPolynomial.aeval x (MvPolynomial.pderiv 1 P)) • KaehlerDifferential.D ℚ K (x 1) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have ha : IsAlgebraic ℚ (algebraMap (algebraicClosure ℚ K) K a) :=
      ((algebraicClosure.isAlgebraic ℚ K).isAlgebraic a).algHom
        (IsScalarTower.toAlgHom ℚ (algebraicClosure ℚ K) K)
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_smul, add_zero]
    exact kaehler_D_eq_zero_of_isAlgebraic_field ha
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_smul]
    abel
  | mul_X P i hP =>
    rw [map_mul, Derivation.leibniz, hP, MvPolynomial.aeval_X,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_add, map_mul, MvPolynomial.aeval_X, mul_one, mul_zero,
        add_zero, add_smul, smul_add, smul_smul]
      simp only [mul_comm (x 0)]
      abel
    · simp only [MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_add, map_mul, MvPolynomial.aeval_X, mul_one, mul_zero,
        add_zero, add_smul, smul_add, smul_smul]
      simp only [mul_comm (x 1)]
      abel

private lemma linearIndependent_singleton_rat {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : z ≠ 0) :
    LinearIndependent ℚ (fun _ : Fin 1 => z) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  simp only [Fin.sum_univ_one, Rat.smul_def, mul_eq_zero, Rat.cast_eq_zero] at hc
  exact hc.resolve_right hz

/-- The `n = 1` consequence of `OAI.FinrankSpanDiscrepancy`:
for any `z ≠ 0`, `OAI.expDiscrepancy z ≠ 0`
(equivalently `Module.finrank ℂ (Submodule.span ℂ {OAI.expDiscrepancy z}) = 1`). -/
theorem finrank_span_expDiscrepancy_one (hFin : OAI.FinrankSpanDiscrepancy)
    {z : ℂ} (hz : z ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ {OAI.expDiscrepancy z}) = 1 := by
  have hrange : Set.range (OAI.expDiscrepancy ∘ fun _ : Fin 1 => z) = {OAI.expDiscrepancy z} := by
    ext ω
    simp [eq_comm]
  have h := hFin 1 (fun _ : Fin 1 => z) (linearIndependent_singleton_rat hz)
  rwa [hrange] at h

/-- For `z ≠ 0`, `OAI.expDiscrepancy z ≠ 0` under `OAI.FinrankSpanDiscrepancy`. -/
theorem expDiscrepancy_ne_zero (hFin : OAI.FinrankSpanDiscrepancy)
    {z : ℂ} (hz : z ≠ 0) :
    OAI.expDiscrepancy z ≠ 0 := by
  intro h0
  have hfin := finrank_span_expDiscrepancy_one hFin hz
  rw [h0, Submodule.span_zero_singleton, finrank_bot] at hfin
  exact one_ne_zero hfin.symm

/-- For `z ≠ 0` in the $p$-adic convergence disc `‖z‖ < OAI.expRadius p`,
`OAI.padicExpDiscrepancy p z ≠ 0` under `OAI.PadicFinrankSpanDiscrepancy`. -/
theorem padicExpDiscrepancy_ne_zero {p : ℕ} [Fact p.Prime]
    (hFin : OAI.PadicFinrankSpanDiscrepancy)
    {z : ℂ_[p]} (hz : z ≠ 0) (hz_rad : ‖z‖ < OAI.expRadius p) :
    OAI.padicExpDiscrepancy p z ≠ 0 := by
  have hfin := hFin p 1 (fun _ : Fin 1 => z) (fun _ => hz_rad) (linearIndependent_singleton_rat hz)
  have hrange :
      Set.range (OAI.padicExpDiscrepancy p ∘ fun _ : Fin 1 => z) =
        {OAI.padicExpDiscrepancy p z} := by
    ext ω
    simp [eq_comm]
  rw [hrange] at hfin
  intro h0
  rw [h0, Submodule.span_zero_singleton, finrank_bot] at hfin
  exact one_ne_zero hfin.symm

/-- If `P(z, e z) = 0`, `P_X(z, e z) + e z * P_Y(z, e z) = 0`, `e z ≠ 0`, and the discrepancy
1-form `dz - (e z)⁻¹ • d(e z)` is nonzero, then both `P_X(z, e z)` and `P_Y(z, e z)` vanish. -/
private lemma pderiv_eq_zero_of_discrepancy_ne_zero {K : Type*} [Field K] [CharZero K]
    (e : K → K) {z : K} (he_ne : e z ≠ 0)
    (hDisc : KaehlerDifferential.D ℚ K z - (e z)⁻¹ • KaehlerDifferential.D ℚ K (e z) ≠ 0)
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ K))
    (hroot : MvPolynomial.aeval ![z, e z] P = 0)
    (htan : MvPolynomial.aeval ![z, e z] (MvPolynomial.pderiv 0 P) +
      e z * MvPolynomial.aeval ![z, e z] (MvPolynomial.pderiv 1 P) = 0) :
    MvPolynomial.aeval ![z, e z] (MvPolynomial.pderiv 0 P) = 0 ∧
      MvPolynomial.aeval ![z, e z] (MvPolynomial.pderiv 1 P) = 0 := by
  let A := MvPolynomial.aeval ![z, e z] (MvPolynomial.pderiv 0 P)
  let B := MvPolynomial.aeval ![z, e z] (MvPolynomial.pderiv 1 P)
  let ω := KaehlerDifferential.D ℚ K z - (e z)⁻¹ • KaehlerDifferential.D ℚ K (e z)
  have hD0 : KaehlerDifferential.D ℚ K (MvPolynomial.aeval ![z, e z] P) = 0 := by
    rw [hroot, map_zero]
  rw [kaehler_D_mvPolynomial_aeval_fin2 ![z, e z] P] at hD0
  change A • KaehlerDifferential.D ℚ K z + B • KaehlerDifferential.D ℚ K (e z) = 0 at hD0
  have hB : B = -(e z)⁻¹ * A := by
    have hmul : e z * B = -A := eq_neg_of_add_eq_zero_right htan
    calc B = (e z)⁻¹ * (e z * B) := by
          rw [← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
      _ = (e z)⁻¹ * (-A) := by rw [hmul]
      _ = -(e z)⁻¹ * A := by ring
  have hAω : A • ω = 0 := by
    dsimp only [ω]
    rw [smul_sub, ← hD0, hB, smul_smul, neg_mul, neg_smul, mul_comm]
    abel
  have hA0 : A = 0 := (smul_eq_zero.mp hAω).resolve_right hDisc
  have hB0 : B = 0 := by
    rw [hB, hA0, mul_zero]
  exact ⟨hA0, hB0⟩

end KaehlerHelpers

/-! ## Lindemann–Weierstrass (`n = 1`) from Schanuel and $p$-Adic Schanuel -/

section LindemannOne

/-- **Complex Lindemann–Weierstrass at `n = 1`**, immediate from `OAI.SchanuelConjecture`:
if `z ≠ 0` is algebraic over `ℚ`, then `Complex.exp z` is transcendental over `ℚ`. -/
theorem lindemann_weierstrass_one (hS : OAI.SchanuelConjecture)
    {z : ℂ} (hz : z ≠ 0) (hz_alg : IsAlgebraic ℚ z) :
    Transcendental ℚ (Complex.exp z) := by
  intro hexp_alg
  let z₁ : Fin 1 → ℂ := fun _ => z
  let T : Set ℂ := Set.range z₁ ∪ Set.range (Complex.exp ∘ z₁)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ T
  have hT_alg : ∀ w ∈ T, IsIntegral ℚ w := by
    rintro w (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact hz_alg.isIntegral
    · exact hexp_alg.isIntegral
  have hK_alg : Algebra.IsAlgebraic ℚ K := IntermediateField.isAlgebraic_adjoin hT_alg
  have htrdeg0 : Algebra.trdeg ℚ K = 0 := trdeg_eq_zero (R := ℚ) (A := ↥K)
  have hcard := hS 1 z₁ (linearIndependent_singleton_rat hz)
  rw [htrdeg0, Nat.cast_one] at hcard
  exact absurd hcard (by simp)

private lemma expRadius_pos {p : ℕ} [hp : Fact p.Prime] : 0 < OAI.expRadius p :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

private lemma expRadius_le_expSeries_radius {p : ℕ} [hp : Fact p.Prime] :
    ENNReal.ofReal (OAI.expRadius p) ≤ (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let r0 : NNReal := ⟨OAI.expRadius p, expRadius_pos.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal expRadius_pos.le]
  change (r0 : ENNReal) ≤ (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [NormedSpace.expSeries, norm_smul]
  have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] n ℂ_[p]‖ ≤ 1 := by
    refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
    simp only [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul]
    refine (List.norm_prod_le _).trans ?_
    rw [List.ofFn_eq_map, List.map_map]
    rfl
  have hfac : ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (OAI.expRadius p)⁻¹ ^ n := by
    have hn0 : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hn0, Padic.valuation_natCast, zpow_neg,
      zpow_natCast, inv_inv]
    have hm : (p - 1) * multiplicity p n.factorial ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn).le
    have hm_real : ((multiplicity p n.factorial : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt
      rw [le_div_iff₀ hp1, mul_comm]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hm
    have hpow1 : (p : ℝ) ^ multiplicity p n.factorial =
        (p : ℝ) ^ ((multiplicity p n.factorial : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
    have hpow2 : (OAI.expRadius p)⁻¹ ^ n = (p : ℝ) ^ ((n : ℝ) / ((p : ℝ) - 1)) := by
      rw [OAI.expRadius, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        ← Real.rpow_neg hp_pos.le]
      congr 1
      ring
    rw [hpow1, hpow2]
    exact Real.rpow_le_rpow_of_exponent_le hp_gt.le hm_real
  have hr0_eq : (r0 : ℝ) = OAI.expRadius p := rfl
  rw [hr0_eq]
  calc ‖(n.factorial : ℚ_[p])⁻¹‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℚ_[p] n ℂ_[p]‖ *
          (OAI.expRadius p) ^ n
      ≤ (OAI.expRadius p)⁻¹ ^ n * 1 * (OAI.expRadius p) ^ n := by
        gcongr
        · exact pow_nonneg expRadius_pos.le _
        · exact pow_nonneg (inv_nonneg.mpr expRadius_pos.le) _
    _ = 1 := by
        rw [mul_one, ← mul_pow, inv_mul_cancel₀ expRadius_pos.ne', one_pow]

private lemma mem_eball_expSeries_of_lt_expRadius {p : ℕ} [Fact p.Prime]
    {w : ℂ_[p]} (hw : ‖w‖ < OAI.expRadius p) :
    w ∈ Metric.eball (0 : ℂ_[p]) (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius := by
  rw [Metric.mem_eball, edist_zero_right]
  calc ‖w‖ₑ < ENNReal.ofReal (OAI.expRadius p) := by
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff expRadius_pos).mpr hw
    _ ≤ (NormedSpace.expSeries ℚ_[p] ℂ_[p]).radius := expRadius_le_expSeries_radius

/-- On the $p$-adic exponential convergence disc `‖w‖ < OAI.expRadius p`, `OAI.padicExp w ≠ 0`. -/
private lemma padicExp_ne_zero {p : ℕ} [Fact p.Prime] {w : ℂ_[p]} (hw : ‖w‖ < OAI.expRadius p) :
    OAI.padicExp w ≠ 0 := by
  have hneg : ‖-w‖ < OAI.expRadius p := by simpa [norm_neg] using hw
  have hmul : OAI.padicExp (w + -w) = OAI.padicExp w * OAI.padicExp (-w) :=
    NormedSpace.exp_add_of_mem_ball (𝕂 := ℚ_[p])
      (mem_eball_expSeries_of_lt_expRadius hw) (mem_eball_expSeries_of_lt_expRadius hneg)
  have hzero : OAI.padicExp (0 : ℂ_[p]) = 1 := by simp [OAI.padicExp, NormedSpace.exp_zero]
  rw [add_neg_cancel, hzero] at hmul
  intro hz
  rw [hz, zero_mul] at hmul
  exact one_ne_zero hmul

/-- **$p$-adic Lindemann–Weierstrass at `n = 1`**, immediate from `OAI.PadicSchanuel`:
if `z ∈ D_p \ {0}` is algebraic over `ℚ`, then `OAI.padicExp z` is transcendental over `ℚ`. -/
theorem padic_lindemann_weierstrass_one {p : ℕ} [Fact p.Prime] (hPS : OAI.PadicSchanuel)
    {z : ℂ_[p]} (hz : z ≠ 0) (hz_rad : ‖z‖ < OAI.expRadius p) (hz_alg : IsAlgebraic ℚ z) :
    Transcendental ℚ (OAI.padicExp z) := by
  intro hexp_alg
  let z₁ : Fin 1 → ℂ_[p] := fun _ => z
  let T : Set ℂ_[p] := Set.range z₁ ∪ Set.range (OAI.padicExp ∘ z₁)
  let K : IntermediateField ℚ ℂ_[p] := IntermediateField.adjoin ℚ T
  have hT_alg : ∀ w ∈ T, IsIntegral ℚ w := by
    rintro w (⟨_, rfl⟩ | ⟨_, rfl⟩)
    · exact hz_alg.isIntegral
    · exact hexp_alg.isIntegral
  have hK_alg : Algebra.IsAlgebraic ℚ K := IntermediateField.isAlgebraic_adjoin hT_alg
  have htrdeg0 : Algebra.trdeg ℚ K = 0 := trdeg_eq_zero (R := ℚ) (A := ↥K)
  have hrank : OAI.rationalRank z₁ = 1 := by
    rw [OAI.rationalRank, finrank_span_eq_card (linearIndependent_singleton_rat hz),
      Fintype.card_fin]
  have hcard := hPS p 1 z₁ (fun _ => hz_rad)
  rw [hrank, htrdeg0, Nat.cast_one] at hcard
  exact absurd hcard (by simp)

end LindemannOne

/-! ## Part 1: Complex Simple-Roots Theorem -/

section ComplexSimpleRoots

/-- Chain rule for `z ↦ MvPolynomial.aeval ![z, Complex.exp z] P`. -/
lemma hasDerivAt_mvPolynomial_aeval_exp
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ)) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ => MvPolynomial.aeval ![z, Complex.exp z] P)
      (MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 P) +
        Complex.exp z₀ *
          MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 1 P))
      z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, mul_zero, add_zero]
    exact hasDerivAt_const z₀ _
  | add P Q hP hQ =>
    simp only [map_add]
    convert hP.add hQ using 1
    ring
  | mul_X P i hP =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hX : HasDerivAt (fun z : ℂ => z) 1 z₀ := hasDerivAt_id z₀
      have hmul := hP.fun_mul hX
      have hderiv :
          MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 (P * MvPolynomial.X 0)) +
            Complex.exp z₀ *
              MvPolynomial.aeval ![z₀, Complex.exp z₀]
                (MvPolynomial.pderiv 1 (P * MvPolynomial.X 0)) =
          (MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 P) +
            Complex.exp z₀ *
              MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 1 P)) * z₀ +
            MvPolynomial.aeval ![z₀, Complex.exp z₀] P * 1 := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, map_one, map_zero, Matrix.cons_val_zero]
        ring
      rw [hderiv]
      simpa only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] using hmul
    · have hX : HasDerivAt Complex.exp (Complex.exp z₀) z₀ := Complex.hasDerivAt_exp z₀
      have hmul := hP.fun_mul hX
      have hderiv :
          MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 (P * MvPolynomial.X 1)) +
            Complex.exp z₀ *
              MvPolynomial.aeval ![z₀, Complex.exp z₀]
                (MvPolynomial.pderiv 1 (P * MvPolynomial.X 1)) =
          (MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 P) +
            Complex.exp z₀ *
              MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 1 P)) *
              Complex.exp z₀ +
            MvPolynomial.aeval ![z₀, Complex.exp z₀] P * Complex.exp z₀ := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, map_one, map_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        ring
      rw [hderiv]
      simpa only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] using
        hmul

/-- **Complex Simple-Roots Theorem (Derivative-Formula Form)**:
under `OAI.FinrankSpanDiscrepancy` and `OAI.SchanuelConjecture`, if
`P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ)` is nonzero and squarefree, and `z₀ ≠ 0`
satisfies `P(z₀, exp z₀) = 0`, then `P_X(z₀, exp z₀) + exp z₀ * P_Y(z₀, exp z₀) ≠ 0`. -/
theorem exp_poly_no_repeated_root_eval
    (hFin : OAI.FinrankSpanDiscrepancy)
    (hS : OAI.SchanuelConjecture)
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    (_hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hroot : MvPolynomial.aeval ![z₀, Complex.exp z₀] P = 0) :
    MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 P) +
      Complex.exp z₀ *
        MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 1 P) ≠ 0 := by
  intro htan
  have hDisc : KaehlerDifferential.D ℚ ℂ z₀ -
      (Complex.exp z₀)⁻¹ • KaehlerDifferential.D ℚ ℂ (Complex.exp z₀) ≠ 0 :=
    expDiscrepancy_ne_zero hFin hz₀
  obtain ⟨hPx, hPy⟩ :=
    pderiv_eq_zero_of_discrepancy_ne_zero Complex.exp (Complex.exp_ne_zero z₀)
      hDisc P hroot htan
  obtain ⟨hz₀_alg, hexp_alg⟩ :=
    isAlgebraic_both_of_squarefree_pderiv_eq_zero hP_sq hroot hPx hPy
  exact lindemann_weierstrass_one hS hz₀ hz₀_alg hexp_alg

/-- **Complex Simple-Roots Theorem (`deriv` Form)**:
no squarefree polynomial equation `P(z, exp z) = 0` over `algebraicClosure ℚ ℂ` can have a
repeated root `z₀ ≠ 0` (even when the algebraic curve `P(X, Y) = 0` has singular points). -/
theorem exp_poly_no_repeated_root
    (hFin : OAI.FinrankSpanDiscrepancy)
    (hS : OAI.SchanuelConjecture)
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    (hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hroot : MvPolynomial.aeval ![z₀, Complex.exp z₀] P = 0) :
    deriv (fun z : ℂ => MvPolynomial.aeval ![z, Complex.exp z] P) z₀ ≠ 0 := by
  rw [(hasDerivAt_mvPolynomial_aeval_exp P z₀).deriv]
  exact exp_poly_no_repeated_root_eval hFin hS P hP_ne hP_sq hz₀ hroot

end ComplexSimpleRoots

/-! ## Part 2: Logarithmic Simple-Roots Corollary -/

section LogSimpleRoots

/-- **Logarithmic Simple-Roots Theorem (General Branch Form)**:
for any nonzero squarefree `P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ)`, any
`w₀ ∈ ℂ \ {0, 1}`, and any `z₀ : ℂ` with `Complex.exp z₀ = w₀`,
if `P(w₀, z₀) = 0`, then `w₀ * P_X(w₀, z₀) + P_Y(w₀, z₀) ≠ 0`. -/
theorem log_poly_no_repeated_root_eval
    (hFin : OAI.FinrankSpanDiscrepancy)
    (hS : OAI.SchanuelConjecture)
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    (_hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {w₀ z₀ : ℂ} (_hw₀_ne : w₀ ≠ 0) (hw₀_ne_one : w₀ ≠ 1)
    (hexp : Complex.exp z₀ = w₀)
    (hroot : MvPolynomial.aeval ![w₀, z₀] P = 0) :
    w₀ * MvPolynomial.aeval ![w₀, z₀] (MvPolynomial.pderiv 0 P) +
      MvPolynomial.aeval ![w₀, z₀] (MvPolynomial.pderiv 1 P) ≠ 0 := by
  have hz₀ : z₀ ≠ 0 := by
    intro h0
    apply hw₀_ne_one
    rw [← hexp, h0, Complex.exp_zero]
  let Q : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ) :=
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P
  have hQ_sq : Squarefree Q :=
    squarefree_map_mulEquiv
      (MvPolynomial.renameEquiv (algebraicClosure ℚ ℂ) (Equiv.swap (0 : Fin 2) 1)).toMulEquiv
      hP_sq
  have hQ_ne : Q ≠ 0 := hQ_sq.ne_zero
  have hQ_root : MvPolynomial.aeval ![z₀, Complex.exp z₀] Q = 0 := by
    rw [hexp, show Q = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P from rfl,
      aeval_rename_swap, hroot]
  have hQ_deriv := exp_poly_no_repeated_root_eval hFin hS Q hQ_ne hQ_sq hz₀ hQ_root
  have hQ_p0 : MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 Q) =
      MvPolynomial.aeval ![w₀, z₀] (MvPolynomial.pderiv 1 P) := by
    rw [hexp, show Q = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P from rfl,
      pderiv_rename_swap_zero, aeval_rename_swap]
  have hQ_p1 : MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 1 Q) =
      MvPolynomial.aeval ![w₀, z₀] (MvPolynomial.pderiv 0 P) := by
    have hswap_sq : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
      ext x
      fin_cases x <;> decide
    have hP_swap : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) Q = P := by
      simp [Q, MvPolynomial.rename_rename, hswap_sq]
    have hswap1 : MvPolynomial.pderiv 1 Q =
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.pderiv 0 P) := by
      have h := pderiv_rename_swap_zero Q
      rw [hP_swap] at h
      have h' := congrArg (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) h
      rw [MvPolynomial.rename_rename, hswap_sq, MvPolynomial.rename_id] at h'
      exact h'.symm
    rw [hexp, hswap1, aeval_rename_swap]
  rw [hQ_p0, hQ_p1, hexp, add_comm] at hQ_deriv
  exact hQ_deriv

/-- Chain rule for `w ↦ MvPolynomial.aeval ![w, Complex.log w] P` on `Complex.slitPlane`. -/
lemma hasDerivAt_mvPolynomial_aeval_log
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    {w₀ : ℂ} (hw₀ : w₀ ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ => MvPolynomial.aeval ![w, Complex.log w] P)
      (MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 0 P) +
        w₀⁻¹ * MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 1 P))
      w₀ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, mul_zero, add_zero]
    exact hasDerivAt_const w₀ _
  | add P Q hP hQ =>
    simp only [map_add]
    convert hP.add hQ using 1
    ring
  | mul_X P i hP =>
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have hX : HasDerivAt (fun w : ℂ => w) 1 w₀ := hasDerivAt_id w₀
      have hmul := hP.fun_mul hX
      have hderiv :
          MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 0 (P * MvPolynomial.X 0)) +
            w₀⁻¹ *
              MvPolynomial.aeval ![w₀, Complex.log w₀]
                (MvPolynomial.pderiv 1 (P * MvPolynomial.X 0)) =
          (MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 0 P) +
            w₀⁻¹ * MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 1 P)) * w₀ +
            MvPolynomial.aeval ![w₀, Complex.log w₀] P * 1 := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, map_one, map_zero, Matrix.cons_val_zero]
        ring
      rw [hderiv]
      simpa only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] using hmul
    · have hX : HasDerivAt Complex.log w₀⁻¹ w₀ := Complex.hasDerivAt_log hw₀
      have hmul := hP.fun_mul hX
      have hderiv :
          MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 0 (P * MvPolynomial.X 1)) +
            w₀⁻¹ *
              MvPolynomial.aeval ![w₀, Complex.log w₀]
                (MvPolynomial.pderiv 1 (P * MvPolynomial.X 1)) =
          (MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 0 P) +
            w₀⁻¹ * MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 1 P)) *
              Complex.log w₀ +
            MvPolynomial.aeval ![w₀, Complex.log w₀] P * w₀⁻¹ := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, map_one, map_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        ring
      rw [hderiv]
      simpa only [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] using
        hmul

/-- **Logarithmic Simple-Roots Theorem (`deriv` Form on `Complex.slitPlane`)**:
for any nonzero squarefree `P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ)` and any
`w₀ ∈ Complex.slitPlane` with `w₀ ≠ 1`, if `P(w₀, Complex.log w₀) = 0`, then
`deriv (fun w : ℂ => MvPolynomial.aeval ![w, Complex.log w] P) w₀ ≠ 0`. -/
theorem log_poly_no_repeated_root
    (hFin : OAI.FinrankSpanDiscrepancy)
    (hS : OAI.SchanuelConjecture)
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    (hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {w₀ : ℂ} (hw₀_slit : w₀ ∈ Complex.slitPlane) (hw₀_ne_one : w₀ ≠ 1)
    (hroot : MvPolynomial.aeval ![w₀, Complex.log w₀] P = 0) :
    deriv (fun w : ℂ => MvPolynomial.aeval ![w, Complex.log w] P) w₀ ≠ 0 := by
  have hw₀_ne : w₀ ≠ 0 := Complex.slitPlane_ne_zero hw₀_slit
  have hexp : Complex.exp (Complex.log w₀) = w₀ := Complex.exp_log hw₀_ne
  have hval := log_poly_no_repeated_root_eval hFin hS P hP_ne hP_sq hw₀_ne hw₀_ne_one hexp hroot
  rw [(hasDerivAt_mvPolynomial_aeval_log P hw₀_slit).deriv]
  have hmul :
      MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 0 P) +
        w₀⁻¹ * MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 1 P) =
      w₀⁻¹ * (w₀ * MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 0 P) +
        MvPolynomial.aeval ![w₀, Complex.log w₀] (MvPolynomial.pderiv 1 P)) := by
    field_simp
  rw [hmul]
  exact mul_ne_zero (inv_ne_zero hw₀_ne) hval

/-- **Real Logarithmic Simple-Roots Corollary on `(0, ∞) \ {1}`**:
for any nonzero squarefree `P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ)` and any
`x₀ : ℝ` with `0 < x₀` and `x₀ ≠ 1`, if `P(x₀, Real.log x₀) = 0`, then
`x₀ * P_X(x₀, Real.log x₀) + P_Y(x₀, Real.log x₀) ≠ 0` and
`deriv (fun w : ℂ => MvPolynomial.aeval ![w, Complex.log w] P) (x₀ : ℂ) ≠ 0`. -/
theorem real_log_poly_no_repeated_root
    (hFin : OAI.FinrankSpanDiscrepancy)
    (hS : OAI.SchanuelConjecture)
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    (hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {x₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀_ne_one : x₀ ≠ 1)
    (hroot : MvPolynomial.aeval ![(x₀ : ℂ), ((Real.log x₀ : ℝ) : ℂ)] P = 0) :
    ((x₀ : ℂ) * MvPolynomial.aeval ![(x₀ : ℂ), ((Real.log x₀ : ℝ) : ℂ)] (MvPolynomial.pderiv 0 P) +
        MvPolynomial.aeval ![(x₀ : ℂ), ((Real.log x₀ : ℝ) : ℂ)] (MvPolynomial.pderiv 1 P) ≠ 0) ∧
      deriv (fun w : ℂ => MvPolynomial.aeval ![w, Complex.log w] P) (x₀ : ℂ) ≠ 0 := by
  have hx₀_slit : (x₀ : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hx₀_pos
  have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₀_pos.ne'
  have hx₀_ne_one : (x₀ : ℂ) ≠ 1 := by
    intro h
    apply hx₀_ne_one
    exact Complex.ofReal_injective (by simpa using h)
  have hlog : Complex.log (x₀ : ℂ) = ((Real.log x₀ : ℝ) : ℂ) :=
    (Complex.ofReal_log hx₀_pos.le).symm
  have hroot' : MvPolynomial.aeval ![(x₀ : ℂ), Complex.log (x₀ : ℂ)] P = 0 := by
    simpa [hlog] using hroot
  have h1 := log_poly_no_repeated_root_eval hFin hS P hP_ne hP_sq hx₀_ne hx₀_ne_one
    (Complex.exp_log hx₀_ne) hroot'
  have h2 := log_poly_no_repeated_root hFin hS P hP_ne hP_sq hx₀_slit hx₀_ne_one hroot'
  rw [hlog] at h1
  exact ⟨h1, h2⟩

end LogSimpleRoots

/-! ## Part 3: $p$-Adic Simple-Roots Theorem -/

section PadicSimpleRoots

/-- **$p$-Adic Simple-Roots Theorem**:
under `OAI.PadicFinrankSpanDiscrepancy` and `OAI.PadicSchanuel` (`OAI.trdeg_ge_rationalRank`),
for any prime `p`, any nonzero squarefree `P : MvPolynomial (Fin 2) (OAI.cpAlg p)`, and any
`z₀ ∈ D_p \ {0}` (i.e., `z₀ ≠ 0` and `‖z₀‖ < OAI.expRadius p`), if
`P(z₀, exp_p(z₀)) = 0`, then
`P_X(z₀, exp_p(z₀)) + exp_p(z₀) * P_Y(z₀, exp_p(z₀)) ≠ 0`. -/
theorem padic_exp_poly_no_repeated_root
    {p : ℕ} [Fact p.Prime]
    (hFin : OAI.PadicFinrankSpanDiscrepancy)
    (hPS : OAI.PadicSchanuel)
    (P : MvPolynomial (Fin 2) (OAI.cpAlg p))
    (_hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {z₀ : ℂ_[p]} (hz₀ : z₀ ≠ 0) (hz₀_rad : ‖z₀‖ < OAI.expRadius p)
    (hroot : MvPolynomial.aeval ![z₀, OAI.padicExp z₀] P = 0) :
    MvPolynomial.aeval ![z₀, OAI.padicExp z₀] (MvPolynomial.pderiv 0 P) +
      OAI.padicExp z₀ *
        MvPolynomial.aeval ![z₀, OAI.padicExp z₀] (MvPolynomial.pderiv 1 P) ≠ 0 := by
  intro htan
  have hDisc : KaehlerDifferential.D ℚ ℂ_[p] z₀ -
      (OAI.padicExp z₀)⁻¹ • KaehlerDifferential.D ℚ ℂ_[p] (OAI.padicExp z₀) ≠ 0 :=
    padicExpDiscrepancy_ne_zero hFin hz₀ hz₀_rad
  obtain ⟨hPx, hPy⟩ :=
    pderiv_eq_zero_of_discrepancy_ne_zero OAI.padicExp (padicExp_ne_zero hz₀_rad)
      hDisc P hroot htan
  obtain ⟨hz₀_alg, hexp_alg⟩ :=
    isAlgebraic_both_of_squarefree_pderiv_eq_zero hP_sq hroot hPx hPy
  exact padic_lindemann_weierstrass_one hPS hz₀ hz₀_rad hz₀_alg hexp_alg

end PadicSimpleRoots

end TensorConsequences.ExpPolySimpleRoots
