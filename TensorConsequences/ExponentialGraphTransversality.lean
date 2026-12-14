module

public import Mathlib

/-!
# Universal Complex & $p$-Adic Exponential-Graph Transversality and Splitting of $\mathrm{Der}_{\mathbb{Q}}(\mathbb{C})$

This module formalizes consequences of OpenAI's `SchanuelDiscrepancies.lean` and
`PadicSchanuel.lean` interfaces:

1. **Complex Exponential-Graph Transversality** (`complex_exp_graph_transversality`,
   `complex_exp_curve_no_tangency_1d`):
   Under `OAI.FinrankSpanDiscrepancy`, for any $\mathbb{Q}$-linearly independent
   $z_1, \dots, z_n \in \mathbb{C}$, the exponential graph point $(z, \exp(z))$ cannot lie
   on a smooth hypersurface $P(X, Y) = 0$ over $\overline{\mathbb{Q}}$ in a way that
   makes every directional derivative along the exponential vector field vanish.
   In 1D, for $z \neq 0$ and $P(z, e^z) = 0$ with $\nabla P(z, e^z) \neq 0$,
   $P_X(z, e^z) + e^z P_Y(z, e^z) \neq 0$.

2. **$p$-Adic Exponential-Graph Transversality** (`padic_exp_graph_transversality`):
   Under `OAI.PadicFinrankSpanDiscrepancy`, the same universal transversality holds on
   the $p$-adic convergence disc `‖w‖ < OAI.expRadius p` in $\mathbb{C}_p$
   (using the `TensorConsequences.PadicLindemannBaker` conventions for `ℂ_[p]`,
   `OAI.expRadius`, `OAI.padicExp`, and `OAI.cpAlg`).

3. **Injectivity of $\Psi : \mathbb{C} \otimes_{\mathbb{Q}} \mathbb{C} \hookrightarrow \Omega^1_{\mathbb{C}/\mathbb{Q}}$
   and Canonical Splitting of $\mathrm{Der}_{\mathbb{Q}}(\mathbb{C})$**
   (`expDiscrepancyTensorMap_injective`, `derivation_exp_split_exact`):
   - `expDiscrepancyTensorMap` sends $c \otimes z \mapsto c \cdot (dz - e^{-z} d(e^z))$ and is
     injective under `OAI.FinrankSpanDiscrepancy`.
   - `discrepancyOperator` sends $\delta \in \mathrm{Der}_{\mathbb{Q}}(\mathbb{C})$ to
     $z \mapsto \delta(z) - e^{-z}\delta(e^z)$, with kernel `expDerivationSubmodule`
     and surjectivity from `OAI.ExistsDerivationDiscrepancyEq` (which also follows from
     `OAI.FinrankSpanDiscrepancy`), yielding a split short exact sequence and $\mathbb{C}$-linear
     equivalence $\mathrm{Der}_{\mathbb{Q}}(\mathbb{C}) \simeq_{\mathbb{C}}
     \mathrm{Der}_{\exp}(\mathbb{C}) \times \mathrm{Hom}_{\mathbb{Q}}(\mathbb{C}, \mathbb{C})$.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.ExponentialGraphTransversality

open KaehlerDifferential

/-! ## Verbatim Interfaces to `OAI` (`SchanuelDiscrepancies.lean` & `PadicSchanuel.lean`) -/

namespace OAI

open NormedSpace

/-- The exponential discrepancy 1-form on `ℂ`
(`SchanuelDiscrepancies.expDiscrepancy`):
`dz - (exp z)⁻¹ • d(exp z)`. -/
def expDiscrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  KaehlerDifferential.D ℚ ℂ z -
    (Complex.exp z)⁻¹ • KaehlerDifferential.D ℚ ℂ (Complex.exp z)

/-- Verbatim statement of `SchanuelDiscrepancies.finrank_span_discrepancy`. -/
def FinrankSpanDiscrepancy : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    Module.finrank ℂ (Submodule.span ℂ (Set.range (expDiscrepancy ∘ z))) = n

/-- Verbatim statement of `SchanuelDiscrepancies.exists_derivation_discrepancy_eq`. -/
def ExistsDerivationDiscrepancyEq : Prop :=
  ∀ (f : ℂ →ₗ[ℚ] ℂ), ∃ δ : Derivation ℚ ℂ ℂ,
    ∀ z : ℂ, δ z - (Complex.exp z)⁻¹ * δ (Complex.exp z) = f z

/-- The radius of convergence of the $p$-adic exponential
(`PadicComplex.expRadius` from `PadicSchanuel.lean`, matching `PadicLindemannBaker.OAI.expRadius`). -/
def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

/-- The $p$-adic exponential on `ℂ_[p]`
(`NormedSpace.exp` used in `PadicSchanuel.lean` and `PadicLindemannBaker.OAI.padicExp`). -/
abbrev padicExp {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  NormedSpace.exp

/-- The algebraic numbers inside `ℂ_[p]`
(matching `PadicLindemannBaker.OAI.cpAlg`). -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] :=
  algebraicClosure ℚ ℂ_[p]

/-- The $p$-adic exponential discrepancy 1-form on `ℂ_[p]`
(`PadicSchanuel.padicExpDiscrepancy`). -/
def padicExpDiscrepancy (p : ℕ) [Fact p.Prime] (w : ℂ_[p]) : Ω[ℂ_[p]⁄ℚ] :=
  KaehlerDifferential.D ℚ ℂ_[p] w -
    (padicExp w)⁻¹ • KaehlerDifferential.D ℚ ℂ_[p] (padicExp w)

/-- Verbatim statement of `PadicSchanuel.finrank_span_discrepancy`. -/
def PadicFinrankSpanDiscrepancy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]),
    (∀ i, ‖z i‖ < expRadius p) →
    LinearIndependent ℚ z →
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (padicExpDiscrepancy p ∘ z))) = n

end OAI

/-! ## Kähler Differential Helpers in Characteristic Zero -/

section KaehlerHelpers

/-- In characteristic zero, every algebraic element over `ℚ` has vanishing Kähler differential. -/
theorem kaehler_D_eq_zero_of_isAlgebraic_field {K : Type*} [Field K] [CharZero K]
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

/-- For every `α : ℂ` algebraic over `ℚ`, `KaehlerDifferential.D ℚ ℂ α = 0`. -/
theorem kaehler_D_eq_zero_of_isAlgebraic {α : ℂ} (hα : IsAlgebraic ℚ α) :
    KaehlerDifferential.D ℚ ℂ α = 0 :=
  kaehler_D_eq_zero_of_isAlgebraic_field hα

/-- Multivariate polynomial chain rule for `KaehlerDifferential.D ℚ K` with coefficients
in `algebraicClosure ℚ K`. -/
lemma kaehler_D_mvPolynomial_aeval {K : Type*} [Field K] [CharZero K]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    (x : σ → K) (P : MvPolynomial σ (algebraicClosure ℚ K)) :
    KaehlerDifferential.D ℚ K (MvPolynomial.aeval x P) =
      ∑ j : σ, (MvPolynomial.aeval x (MvPolynomial.pderiv j P)) •
        KaehlerDifferential.D ℚ K (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have ha : IsAlgebraic ℚ (algebraMap (algebraicClosure ℚ K) K a) :=
      ((algebraicClosure.isAlgebraic ℚ K).isAlgebraic a).algHom
        (IsScalarTower.toAlgHom ℚ (algebraicClosure ℚ K) K)
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_smul,
      Finset.sum_const_zero]
    exact kaehler_D_eq_zero_of_isAlgebraic_field ha
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_smul, Finset.sum_add_distrib]
  | mul_X P i hP =>
    rw [map_mul, Derivation.leibniz, hP, MvPolynomial.aeval_X, Finset.smul_sum]
    have hXsum : (∑ j : σ, (MvPolynomial.aeval x P *
        MvPolynomial.aeval x (MvPolynomial.pderiv j (MvPolynomial.X i :
          MvPolynomial σ (algebraicClosure ℚ K)))) •
        KaehlerDifferential.D ℚ K (x j)) =
        MvPolynomial.aeval x P • KaehlerDifferential.D ℚ K (x i) := by
      have hterm : ∀ j : σ,
          (MvPolynomial.aeval x P *
            MvPolynomial.aeval x (MvPolynomial.pderiv j (MvPolynomial.X i :
              MvPolynomial σ (algebraicClosure ℚ K)))) •
            KaehlerDifferential.D ℚ K (x j) =
          if j = i then MvPolynomial.aeval x P • KaehlerDifferential.D ℚ K (x i) else 0 := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hj), hj]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have hPsum : (∑ j : σ, (MvPolynomial.aeval x (MvPolynomial.pderiv j P) * x i) •
        KaehlerDifferential.D ℚ K (x j)) =
        ∑ j : σ, x i • (MvPolynomial.aeval x (MvPolynomial.pderiv j P) •
          KaehlerDifferential.D ℚ K (x j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, smul_smul]
    have hsum : (∑ j : σ,
        MvPolynomial.aeval x (MvPolynomial.pderiv j (P * MvPolynomial.X i)) •
          KaehlerDifferential.D ℚ K (x j)) =
        (∑ j : σ, (MvPolynomial.aeval x (MvPolynomial.pderiv j P) * x i) •
          KaehlerDifferential.D ℚ K (x j)) +
        (∑ j : σ, (MvPolynomial.aeval x P *
          MvPolynomial.aeval x (MvPolynomial.pderiv j (MvPolynomial.X i :
            MvPolynomial σ (algebraicClosure ℚ K)))) •
          KaehlerDifferential.D ℚ K (x j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X, add_smul]
    rw [hsum, hXsum, hPsum, add_comm]

/-- From `finrank (span (range v)) = n`, any `n`-tuple `v : Fin n → M` over a division ring
is linearly independent. -/
private lemma linearIndependent_of_finrank_span_eq {K M : Type*} [DivisionRing K]
    [AddCommGroup M] [Module K M] {n : ℕ} (v : Fin n → M)
    (hfin : Module.finrank K (Submodule.span K (Set.range v)) = n) :
    LinearIndependent K v := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact hfin.symm

/-- Linear independence of the complex exponential discrepancy 1-forms from
`OAI.FinrankSpanDiscrepancy`. -/
theorem linearIndependent_expDiscrepancy (hFin : OAI.FinrankSpanDiscrepancy)
    {n : ℕ} (z : Fin n → ℂ) (hz : LinearIndependent ℚ z) :
    LinearIndependent ℂ (OAI.expDiscrepancy ∘ z) :=
  linearIndependent_of_finrank_span_eq (OAI.expDiscrepancy ∘ z) (hFin n z hz)

/-- Universal algebraic-differential transversality engine over a characteristic-zero field `K`
with an abstract exponential function `e : K → K` that is nonzero on `z`. -/
private lemma exp_graph_transversality_core {K : Type*} [Field K] [CharZero K]
    (e : K → K) {n : ℕ} (z : Fin n → K) (he_ne : ∀ i, e (z i) ≠ 0)
    (hLin : LinearIndependent K (fun i =>
      KaehlerDifferential.D ℚ K (z i) - (e (z i))⁻¹ • KaehlerDifferential.D ℚ K (e (z i))))
    (P : MvPolynomial (Fin n ⊕ Fin n) (algebraicClosure ℚ K))
    (hP_zero : MvPolynomial.aeval (Sum.elim z (e ∘ z)) P = 0)
    (hP_grad : ∃ j : Fin n ⊕ Fin n,
      MvPolynomial.aeval (Sum.elim z (e ∘ z)) (MvPolynomial.pderiv j P) ≠ 0) :
    ∃ i : Fin n,
      MvPolynomial.aeval (Sum.elim z (e ∘ z)) (MvPolynomial.pderiv (Sum.inl i) P) +
        e (z i) *
          MvPolynomial.aeval (Sum.elim z (e ∘ z)) (MvPolynomial.pderiv (Sum.inr i) P) ≠ 0 := by
  by_contra hAll
  push Not at hAll
  let x : Fin n ⊕ Fin n → K := Sum.elim z (e ∘ z)
  let A : Fin n → K := fun i => MvPolynomial.aeval x (MvPolynomial.pderiv (Sum.inl i) P)
  let B : Fin n → K := fun i => MvPolynomial.aeval x (MvPolynomial.pderiv (Sum.inr i) P)
  let ω : Fin n → Ω[K⁄ℚ] := fun i =>
    KaehlerDifferential.D ℚ K (z i) - (e (z i))⁻¹ • KaehlerDifferential.D ℚ K (e (z i))
  have hDzero : KaehlerDifferential.D ℚ K (MvPolynomial.aeval x P) = 0 := by
    rw [hP_zero, map_zero]
  rw [kaehler_D_mvPolynomial_aeval x P, Fintype.sum_sum_type] at hDzero
  have hDrewrite :
      (∑ i : Fin n, A i • KaehlerDifferential.D ℚ K (z i)) +
        ∑ i : Fin n, B i • KaehlerDifferential.D ℚ K (e (z i)) =
      ∑ i : Fin n, A i • ω i := by
    have hsplit : ∀ i : Fin n,
        A i • KaehlerDifferential.D ℚ K (z i) + B i • KaehlerDifferential.D ℚ K (e (z i)) =
        A i • ω i := by
      intro i
      have hrel : B i = -(e (z i))⁻¹ * A i := by
        have hi : A i + e (z i) * B i = 0 := hAll i
        have hmul : e (z i) * B i = -A i := eq_neg_of_add_eq_zero_right hi
        calc B i = (e (z i))⁻¹ * (e (z i) * B i) := by
              rw [← mul_assoc, inv_mul_cancel₀ (he_ne i), one_mul]
          _ = (e (z i))⁻¹ * (-A i) := by rw [hmul]
          _ = -(e (z i))⁻¹ * A i := by ring
      dsimp only [ω]
      rw [smul_sub, hrel, smul_smul, neg_mul, neg_smul, mul_comm]
      abel
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsplit i
  have hSumZero : ∑ i : Fin n, A i • ω i = 0 := by
    simpa [A, B, x] using hDrewrite.symm.trans hDzero
  have hA_zero : ∀ i : Fin n, A i = 0 := by
    have hInd := (Fintype.linearIndependent_iff.mp hLin) A hSumZero
    exact hInd
  have hB_zero : ∀ i : Fin n, B i = 0 := by
    intro i
    have hi : A i + e (z i) * B i = 0 := hAll i
    rw [hA_zero i, zero_add] at hi
    exact (mul_eq_zero.mp hi).resolve_left (he_ne i)
  rcases hP_grad with ⟨i | i, hj⟩
  · exact hj (hA_zero i)
  · exact hj (hB_zero i)

end KaehlerHelpers

/-! ## Part 1: Universal Complex Exponential-Graph Transversality -/

section ComplexTransversality

/-- **Universal Complex Exponential-Graph Transversality**:
Under `OAI.FinrankSpanDiscrepancy`, if `z : Fin n → ℂ` is `ℚ`-linearly independent and
`P ∈ ℚ̄[X₁,…,Xₙ, Y₁,…,Yₙ]` vanishes at `(z, exp(z))` with nonzero gradient at `(z, exp(z))`,
then the exponential vector field is transverse to `{P = 0}` at `(z, exp(z))`:
some directional derivative `∂_{X_i} P + e^{z_i} ∂_{Y_i} P` is nonzero. -/
theorem complex_exp_graph_transversality
    (hFin : OAI.FinrankSpanDiscrepancy)
    {n : ℕ} (z : Fin n → ℂ) (hz : LinearIndependent ℚ z)
    (P : MvPolynomial (Fin n ⊕ Fin n) (algebraicClosure ℚ ℂ))
    (hP_zero : MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) P = 0)
    (hP_grad : ∃ j : Fin n ⊕ Fin n,
      MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) (MvPolynomial.pderiv j P) ≠ 0) :
    ∃ i : Fin n,
      MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) (MvPolynomial.pderiv (Sum.inl i) P) +
        Complex.exp (z i) *
          MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) (MvPolynomial.pderiv (Sum.inr i) P) ≠ 0 :=
  exp_graph_transversality_core Complex.exp z (fun i => Complex.exp_ne_zero (z i))
    (linearIndependent_expDiscrepancy hFin z hz) P hP_zero hP_grad

/-- **1D No-Tangency Theorem for `y = e^z`**:
Under `OAI.FinrankSpanDiscrepancy`, for any `z : ℂ` with `z ≠ 0` and any smooth algebraic
curve `P(X, Y) = 0` over `ℚ̄` passing through `(z, e^z)` with `(P_X(z, e^z) ≠ 0 ∨ P_Y(z, e^z) ≠ 0)`,
we have `P_X(z, e^z) + e^z * P_Y(z, e^z) ≠ 0`. -/
theorem complex_exp_curve_no_tangency_1d
    (hFin : OAI.FinrankSpanDiscrepancy)
    (z : ℂ) (hz : z ≠ 0)
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    (hP_zero : MvPolynomial.aeval ![z, Complex.exp z] P = 0)
    (hP_grad :
      MvPolynomial.aeval ![z, Complex.exp z] (MvPolynomial.pderiv 0 P) ≠ 0 ∨
      MvPolynomial.aeval ![z, Complex.exp z] (MvPolynomial.pderiv 1 P) ≠ 0) :
    MvPolynomial.aeval ![z, Complex.exp z] (MvPolynomial.pderiv 0 P) +
      Complex.exp z * MvPolynomial.aeval ![z, Complex.exp z] (MvPolynomial.pderiv 1 P) ≠ 0 := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    { toFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
      invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  let z1 : Fin 1 → ℂ := fun _ => z
  have hz1 : LinearIndependent ℚ z1 := linearIndependent_unique_iff.mpr hz
  let Q : MvPolynomial (Fin 1 ⊕ Fin 1) (algebraicClosure ℚ ℂ) := MvPolynomial.rename e P
  have heval : ∀ R : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ),
      MvPolynomial.aeval (Sum.elim z1 (Complex.exp ∘ z1)) (MvPolynomial.rename e R) =
        MvPolynomial.aeval ![z, Complex.exp z] R := by
    intro R
    rw [MvPolynomial.aeval_rename]
    congr 1
    ext i
    fin_cases i <;> simp [e, z1]
  have hQ_zero : MvPolynomial.aeval (Sum.elim z1 (Complex.exp ∘ z1)) Q = 0 := by
    simpa [Q] using (heval P).trans hP_zero
  have hpderiv0 : MvPolynomial.pderiv (Sum.inl 0) Q =
      MvPolynomial.rename e (MvPolynomial.pderiv 0 P) := by
    change MvPolynomial.pderiv (e 0) (MvPolynomial.rename e P) = _
    exact MvPolynomial.pderiv_rename e.injective 0 P
  have hpderiv1 : MvPolynomial.pderiv (Sum.inr 0) Q =
      MvPolynomial.rename e (MvPolynomial.pderiv 1 P) := by
    change MvPolynomial.pderiv (e 1) (MvPolynomial.rename e P) = _
    exact MvPolynomial.pderiv_rename e.injective 1 P
  have hQ_grad : ∃ j : Fin 1 ⊕ Fin 1,
      MvPolynomial.aeval (Sum.elim z1 (Complex.exp ∘ z1)) (MvPolynomial.pderiv j Q) ≠ 0 := by
    rcases hP_grad with h0 | h1
    · refine ⟨Sum.inl 0, ?_⟩
      rw [hpderiv0, heval]
      exact h0
    · refine ⟨Sum.inr 0, ?_⟩
      rw [hpderiv1, heval]
      exact h1
  obtain ⟨i, hi⟩ := complex_exp_graph_transversality hFin z1 hz1 Q hQ_zero hQ_grad
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [hpderiv0, hpderiv1, heval, heval] at hi
  simpa [z1] using hi

end ComplexTransversality

/-! ## Part 2: Universal $p$-Adic Exponential-Graph Transversality -/

section PadicTransversality

private lemma expRadius_eq (p : ℕ) :
    OAI.expRadius p = (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
  rw [OAI.expRadius, neg_div]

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

/-- On the $p$-adic exponential convergence disc `‖w‖ < OAI.expRadius p`, `padicExp w ≠ 0`. -/
theorem padicExp_ne_zero {p : ℕ} [Fact p.Prime] {w : ℂ_[p]} (hw : ‖w‖ < OAI.expRadius p) :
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

/-- Linear independence of the $p$-adic exponential discrepancy 1-forms from
`OAI.PadicFinrankSpanDiscrepancy`. -/
theorem linearIndependent_padicExpDiscrepancy
    (hPFin : OAI.PadicFinrankSpanDiscrepancy)
    {p : ℕ} [Fact p.Prime] {n : ℕ} (z : Fin n → ℂ_[p])
    (hz_rad : ∀ i, ‖z i‖ < OAI.expRadius p)
    (hz_lin : LinearIndependent ℚ z) :
    LinearIndependent ℂ_[p] (OAI.padicExpDiscrepancy p ∘ z) :=
  linearIndependent_of_finrank_span_eq (OAI.padicExpDiscrepancy p ∘ z)
    (hPFin p n z hz_rad hz_lin)

/-- **Universal $p$-Adic Exponential-Graph Transversality**:
Under `OAI.PadicFinrankSpanDiscrepancy`, for every prime `p`, every `ℚ`-linearly independent
tuple `z : Fin n → ℂ_[p]` in the convergence disc `‖z i‖ < OAI.expRadius p`, and every
`P ∈ cpAlg[X₁,…,Xₙ, Y₁,…,Yₙ]` vanishing at `(z, exp_p(z))` with nonzero gradient at
`(z, exp_p(z))`, some directional derivative `∂_{X_i} P + exp_p(z_i) ∂_{Y_i} P` is nonzero. -/
theorem padic_exp_graph_transversality
    (hPFin : OAI.PadicFinrankSpanDiscrepancy)
    {p : ℕ} [Fact p.Prime] {n : ℕ} (z : Fin n → ℂ_[p])
    (hz_rad : ∀ i, ‖z i‖ < OAI.expRadius p)
    (hz_lin : LinearIndependent ℚ z)
    (P : MvPolynomial (Fin n ⊕ Fin n) (OAI.cpAlg p))
    (hP_zero : MvPolynomial.aeval (Sum.elim z (OAI.padicExp ∘ z)) P = 0)
    (hP_grad : ∃ j : Fin n ⊕ Fin n,
      MvPolynomial.aeval (Sum.elim z (OAI.padicExp ∘ z)) (MvPolynomial.pderiv j P) ≠ 0) :
    ∃ i : Fin n,
      MvPolynomial.aeval (Sum.elim z (OAI.padicExp ∘ z)) (MvPolynomial.pderiv (Sum.inl i) P) +
        OAI.padicExp (z i) *
          MvPolynomial.aeval (Sum.elim z (OAI.padicExp ∘ z))
            (MvPolynomial.pderiv (Sum.inr i) P) ≠ 0 :=
  exp_graph_transversality_core OAI.padicExp z (fun i => padicExp_ne_zero (hz_rad i))
    (linearIndependent_padicExpDiscrepancy hPFin z hz_rad hz_lin) P hP_zero hP_grad

end PadicTransversality

/-! ## Part 3: Injectivity of `Ψ : ℂ ⊗[ℚ] ℂ → Ω[ℂ⁄ℚ]` & Canonical Splitting of `Der_ℚ(ℂ)` -/

section TensorAndSplitting

/-- `OAI.expDiscrepancy` is additive on `ℂ`. -/
theorem expDiscrepancy_add (x y : ℂ) :
    OAI.expDiscrepancy (x + y) = OAI.expDiscrepancy x + OAI.expDiscrepancy y := by
  simp only [OAI.expDiscrepancy, map_add, Complex.exp_add, Derivation.leibniz,
    smul_add, smul_smul, mul_inv]
  have hx : Complex.exp x ≠ 0 := Complex.exp_ne_zero x
  have hy : Complex.exp y ≠ 0 := Complex.exp_ne_zero y
  have h1 : (Complex.exp x)⁻¹ * (Complex.exp y)⁻¹ * Complex.exp x = (Complex.exp y)⁻¹ := by
    field_simp [hx, hy]
  have h2 : (Complex.exp x)⁻¹ * (Complex.exp y)⁻¹ * Complex.exp y = (Complex.exp x)⁻¹ := by
    field_simp [hx, hy]
  rw [h1, h2]
  abel

/-- `OAI.expDiscrepancy` bundled as a `ℚ`-linear map `ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ]`. -/
def expDiscrepancyLinear : ℂ →ₗ[ℚ] Ω[ℂ⁄ℚ] :=
  AddMonoidHom.toRatLinearMap
    { toFun := OAI.expDiscrepancy
      map_zero' := by simp [OAI.expDiscrepancy]
      map_add' := expDiscrepancy_add }

@[simp]
theorem expDiscrepancyLinear_apply (z : ℂ) :
    expDiscrepancyLinear z = OAI.expDiscrepancy z := rfl

/-- The canonical `ℂ`-linear map `Ψ : ℂ ⊗[ℚ] ℂ →ₗ[ℂ] Ω[ℂ⁄ℚ]` sending
`c ⊗ₜ[ℚ] z ↦ c • OAI.expDiscrepancy z`. -/
def expDiscrepancyTensorMap : TensorProduct ℚ ℂ ℂ →ₗ[ℂ] Ω[ℂ⁄ℚ] :=
  LinearMap.liftBaseChange ℂ expDiscrepancyLinear

@[simp]
theorem expDiscrepancyTensorMap_tmul (c z : ℂ) :
    expDiscrepancyTensorMap (c ⊗ₜ[ℚ] z) = c • OAI.expDiscrepancy z :=
  LinearMap.liftBaseChange_tmul ℂ expDiscrepancyLinear c z

/-- Every element of `ℂ ⊗[ℚ] ℂ` can be written as a `Finset`-indexed sum of pure tensors. -/
private lemma tensorProduct_exists_finset_sum (u : TensorProduct ℚ ℂ ℂ) :
    ∃ (S : Finset ℂ) (a : ℂ → ℂ), u = ∑ w ∈ S, a w ⊗ₜ[ℚ] w := by
  induction u using TensorProduct.inductionOn with
  | tmul c w => exact ⟨{w}, fun _ => c, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨S₁, a₁, rfl⟩
    rcases hy with ⟨S₂, a₂, rfl⟩
    classical
    refine ⟨S₁ ∪ S₂, fun w => (if w ∈ S₁ then a₁ w else 0) + (if w ∈ S₂ then a₂ w else 0), ?_⟩
    have hs1 : ∑ w ∈ S₁, a₁ w ⊗ₜ[ℚ] w =
        ∑ w ∈ S₁ ∪ S₂, (if w ∈ S₁ then a₁ w else 0) ⊗ₜ[ℚ] w := by
      have hsub : ∑ w ∈ S₁, a₁ w ⊗ₜ[ℚ] w =
          ∑ w ∈ S₁, (if w ∈ S₁ then a₁ w else 0) ⊗ₜ[ℚ] w :=
        Finset.sum_congr rfl fun w hw => by simp [hw]
      rw [hsub]
      exact Finset.sum_subset Finset.subset_union_left fun w _ hw => by simp [hw]
    have hs2 : ∑ w ∈ S₂, a₂ w ⊗ₜ[ℚ] w =
        ∑ w ∈ S₁ ∪ S₂, (if w ∈ S₂ then a₂ w else 0) ⊗ₜ[ℚ] w := by
      have hsub : ∑ w ∈ S₂, a₂ w ⊗ₜ[ℚ] w =
          ∑ w ∈ S₂, (if w ∈ S₂ then a₂ w else 0) ⊗ₜ[ℚ] w :=
        Finset.sum_congr rfl fun w hw => by simp [hw]
      rw [hsub]
      exact Finset.sum_subset Finset.subset_union_right fun w _ hw => by simp [hw]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [TensorProduct.add_tmul]

/-- **Injectivity of `Ψ : ℂ ⊗[ℚ] ℂ ↪ Ω[ℂ⁄ℚ]`**:
Under `OAI.FinrankSpanDiscrepancy`, `expDiscrepancyTensorMap` is injective. -/
theorem expDiscrepancyTensorMap_injective (hFin : OAI.FinrankSpanDiscrepancy) :
    Function.Injective expDiscrepancyTensorMap := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨S, a, rfl⟩ := tensorProduct_exists_finset_sum u
  let W : Submodule ℚ ℂ := Submodule.span ℚ (S : Set ℂ)
  have : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let b := Module.finBasis ℚ W
  let n := Module.finrank ℚ W
  let z : Fin n → ℂ := fun i => (b i : ℂ)
  have hz_lin : LinearIndependent ℚ z :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  classical
  let q : ℂ → Fin n → ℚ := fun w i =>
    if hw : w ∈ S then b.repr ⟨w, Submodule.subset_span hw⟩ i else 0
  have hw_expand : ∀ w ∈ S, w = ∑ i : Fin n, q w i • z i := by
    intro w hw
    let w' : W := ⟨w, Submodule.subset_span hw⟩
    have h1 : w' = ∑ i : Fin n, b.repr w' i • b i := (b.sum_repr w').symm
    have h2 := congrArg W.subtype h1
    change w = W.subtype (∑ i : Fin n, b.repr w' i • b i) at h2
    rw [map_sum] at h2
    conv_lhs => rw [h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [q, hw, z, Rat.smul_def, w']
  let coeff : Fin n → ℂ := fun i => ∑ w ∈ S, (q w i : ℂ) * a w
  have hu_eq : (∑ w ∈ S, a w ⊗ₜ[ℚ] w) = ∑ i : Fin n, coeff i ⊗ₜ[ℚ] z i := by
    calc ∑ w ∈ S, a w ⊗ₜ[ℚ] w
        = ∑ w ∈ S, a w ⊗ₜ[ℚ] (∑ i : Fin n, q w i • z i) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [← hw_expand w hw]
      _ = ∑ w ∈ S, ∑ i : Fin n, ((q w i : ℂ) * a w) ⊗ₜ[ℚ] z i := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← TensorProduct.smul_tmul (q w i) (a w) (z i)]
          congr 1
          simp [Rat.smul_def]
      _ = ∑ i : Fin n, ∑ w ∈ S, ((q w i : ℂ) * a w) ⊗ₜ[ℚ] z i := Finset.sum_comm
      _ = ∑ i : Fin n, coeff i ⊗ₜ[ℚ] z i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← TensorProduct.sum_tmul]
  rw [hu_eq, map_sum] at hu
  simp_rw [expDiscrepancyTensorMap_tmul] at hu
  have hInd := linearIndependent_expDiscrepancy hFin z hz_lin
  have hcoeff_zero : ∀ i : Fin n, coeff i = 0 :=
    (Fintype.linearIndependent_iff.mp hInd) coeff hu
  rw [hu_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hcoeff_zero i, TensorProduct.zero_tmul]

/-- The `ℂ`-submodule of exponential `ℚ`-derivations on `ℂ`:
`δ ∈ expDerivationSubmodule ↔ ∀ z : ℂ, δ (exp z) = exp z * δ z`. -/
def expDerivationSubmodule : Submodule ℂ (Derivation ℚ ℂ ℂ) where
  carrier := { δ | ∀ z : ℂ, δ (Complex.exp z) = Complex.exp z * δ z }
  zero_mem' := fun z => by simp
  add_mem' := fun {δ₁ δ₂} h₁ h₂ z => by
    simp only [FunLike.coe_add, Pi.add_apply, h₁ z, h₂ z]
    ring
  smul_mem' := fun c {δ} h z => by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h z]
    ring

/-- The subtype of exponential `ℚ`-derivations on `ℂ`. -/
abbrev ExpDerivation : Type := ↥expDerivationSubmodule

@[simp]
theorem mem_expDerivationSubmodule (δ : Derivation ℚ ℂ ℂ) :
    δ ∈ expDerivationSubmodule ↔ ∀ z : ℂ, δ (Complex.exp z) = Complex.exp z * δ z :=
  Iff.rfl

/-- For a derivation `δ : Derivation ℚ ℂ ℂ`, its exponential discrepancy
`z ↦ δ z - (exp z)⁻¹ * δ (exp z)` as a `ℚ`-linear map `ℂ →ₗ[ℚ] ℂ`. -/
def discrepancyLinearOfDerivation (δ : Derivation ℚ ℂ ℂ) : ℂ →ₗ[ℚ] ℂ :=
  (δ.liftKaehlerDifferential.restrictScalars ℚ).comp expDiscrepancyLinear

@[simp]
theorem discrepancyLinearOfDerivation_apply (δ : Derivation ℚ ℂ ℂ) (z : ℂ) :
    discrepancyLinearOfDerivation δ z = δ z - (Complex.exp z)⁻¹ * δ (Complex.exp z) := by
  change δ.liftKaehlerDifferential (OAI.expDiscrepancy z) = _
  simp [OAI.expDiscrepancy, map_sub, map_smul, smul_eq_mul]

/-- The `ℂ`-linear discrepancy operator
`Φ : Derivation ℚ ℂ ℂ →ₗ[ℂ] (ℂ →ₗ[ℚ] ℂ)` sending `δ` to `z ↦ δ z - (exp z)⁻¹ * δ (exp z)`. -/
def discrepancyOperator : Derivation ℚ ℂ ℂ →ₗ[ℂ] (ℂ →ₗ[ℚ] ℂ) where
  toFun := discrepancyLinearOfDerivation
  map_add' δ₁ δ₂ := by
    ext z
    simp only [discrepancyLinearOfDerivation_apply, FunLike.coe_add, Pi.add_apply,
      LinearMap.add_apply]
    ring
  map_smul' c δ := by
    ext z
    simp only [discrepancyLinearOfDerivation_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply]
    ring

@[simp]
theorem discrepancyOperator_apply (δ : Derivation ℚ ℂ ℂ) (z : ℂ) :
    discrepancyOperator δ z = δ z - (Complex.exp z)⁻¹ * δ (Complex.exp z) :=
  discrepancyLinearOfDerivation_apply δ z

/-- The kernel of `discrepancyOperator` is `expDerivationSubmodule`. -/
theorem ker_discrepancyOperator :
    LinearMap.ker discrepancyOperator = expDerivationSubmodule := by
  ext δ
  rw [LinearMap.mem_ker, mem_expDerivationSubmodule, LinearMap.ext_iff]
  constructor
  · intro h z
    have hz := h z
    simp only [discrepancyOperator_apply, LinearMap.zero_apply] at hz
    have hexp : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
    have hmul : δ z = (Complex.exp z)⁻¹ * δ (Complex.exp z) := sub_eq_zero.mp hz
    calc δ (Complex.exp z) = Complex.exp z * ((Complex.exp z)⁻¹ * δ (Complex.exp z)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hexp, one_mul]
      _ = Complex.exp z * δ z := by rw [← hmul]
  · intro h z
    simp only [discrepancyOperator_apply, LinearMap.zero_apply, h z]
    have hexp : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
    rw [← mul_assoc, inv_mul_cancel₀ hexp, one_mul, sub_self]

/-- `OAI.FinrankSpanDiscrepancy` implies `OAI.ExistsDerivationDiscrepancyEq`. -/
theorem existsDerivationDiscrepancyEq_of_finrankSpanDiscrepancy
    (hFin : OAI.FinrankSpanDiscrepancy) :
    OAI.ExistsDerivationDiscrepancyEq := by
  intro f
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  have hv_lin : LinearIndependent ℂ (OAI.expDiscrepancy ∘ b) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    let e : Fin s.card ≃ s := s.equivFin.symm
    let z : Fin s.card → ℂ := fun i => b (e i).1
    have hz_lin : LinearIndependent ℚ z := by
      have hinj : Function.Injective (fun i : Fin s.card => (e i).1) :=
        Subtype.coe_injective.comp e.injective
      exact b.linearIndependent.comp _ hinj
    have hfin_ind : LinearIndependent ℂ (OAI.expDiscrepancy ∘ z) :=
      linearIndependent_expDiscrepancy hFin z hz_lin
    have heqv : (fun x : s => OAI.expDiscrepancy (b x.1)) =
        (OAI.expDiscrepancy ∘ z) ∘ e.symm := by
      ext x
      simp [z]
    change LinearIndependent ℂ (fun x : s => OAI.expDiscrepancy (b x.1))
    rw [heqv]
    exact hfin_ind.comp e.symm e.symm.injective
  let S : Submodule ℂ Ω[ℂ⁄ℚ] := Submodule.span ℂ (Set.range (OAI.expDiscrepancy ∘ b))
  let bS : Module.Basis (Module.Basis.ofVectorSpaceIndex ℚ ℂ) ℂ S := Module.Basis.span hv_lin
  let gS : S →ₗ[ℂ] ℂ := bS.constr ℂ (fun i => f (b i))
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let π : Ω[ℂ⁄ℚ] →ₗ[ℂ] S := Submodule.projectionOnto S T hST
  let φ : Ω[ℂ⁄ℚ] →ₗ[ℂ] ℂ := gS.comp π
  let δ : Derivation ℚ ℂ ℂ := φ.compDer (KaehlerDifferential.D ℚ ℂ)
  refine ⟨δ, fun z => ?_⟩
  have hδ_lift : δ.liftKaehlerDifferential = φ :=
    Derivation.liftKaehlerDifferential_unique δ.liftKaehlerDifferential φ
      (Derivation.liftKaehlerDifferential_comp δ)
  have hφ_basis : ∀ i, φ (OAI.expDiscrepancy (b i)) = f (b i) := by
    intro i
    have hmem : OAI.expDiscrepancy (b i) ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hπ : π (OAI.expDiscrepancy (b i)) = ⟨OAI.expDiscrepancy (b i), hmem⟩ :=
      Submodule.projectionOnto_apply_left hST ⟨OAI.expDiscrepancy (b i), hmem⟩
    have hbS : (⟨OAI.expDiscrepancy (b i), hmem⟩ : S) = bS i := by
      rw [Module.Basis.span_apply]
      rfl
    change gS (π (OAI.expDiscrepancy (b i))) = f (b i)
    rw [hπ, hbS, Module.Basis.constr_basis]
  have hEq : discrepancyLinearOfDerivation δ = f := by
    apply b.ext
    intro i
    rw [discrepancyLinearOfDerivation, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      hδ_lift, expDiscrepancyLinear_apply]
    exact hφ_basis i
  simpa [discrepancyLinearOfDerivation_apply] using LinearMap.congr_fun hEq z

/-- `discrepancyOperator` is surjective under `OAI.ExistsDerivationDiscrepancyEq`. -/
theorem surjective_discrepancyOperator (hExist : OAI.ExistsDerivationDiscrepancyEq) :
    Function.Surjective discrepancyOperator := by
  intro f
  obtain ⟨δ, hδ⟩ := hExist f
  refine ⟨δ, ?_⟩
  ext z
  rw [discrepancyOperator_apply]
  exact hδ z

/-- A `ℂ`-linear splitting equivalence
`Derivation ℚ ℂ ℂ ≃ₗ[ℂ] expDerivationSubmodule × (ℂ →ₗ[ℚ] ℂ)`
constructed from `OAI.ExistsDerivationDiscrepancyEq`. -/
noncomputable def derivationExpSplitEquiv (hExist : OAI.ExistsDerivationDiscrepancyEq) :
    Derivation ℚ ℂ ℂ ≃ₗ[ℂ] expDerivationSubmodule × (ℂ →ₗ[ℚ] ℂ) :=
  let hSurj := surjective_discrepancyOperator hExist
  let bF := Module.Basis.ofVectorSpace ℂ (ℂ →ₗ[ℚ] ℂ)
  let σ : (ℂ →ₗ[ℚ] ℂ) →ₗ[ℂ] Derivation ℚ ℂ ℂ :=
    bF.constr ℂ (fun i => Classical.choose (hSurj (bF i)))
  have hσ : ∀ f : ℂ →ₗ[ℚ] ℂ, discrepancyOperator (σ f) = f := by
    have hcomp : discrepancyOperator.comp σ = LinearMap.id := by
      apply bF.ext
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, σ, Module.Basis.constr_basis]
      exact Classical.choose_spec (hSurj (bF i))
    intro f
    exact LinearMap.congr_fun hcomp f
  { toFun := fun δ =>
      (⟨δ - σ (discrepancyOperator δ), by
        rw [← ker_discrepancyOperator, LinearMap.mem_ker, map_sub, hσ, sub_self]⟩,
        discrepancyOperator δ)
    invFun := fun p => p.1.1 + σ p.2
    map_add' := fun δ₁ δ₂ => by
      ext
      · simp only [map_add, Prod.fst_add, Submodule.coe_add]
        abel_nf
      · simp
    map_smul' := fun c δ => by
      ext
      · simp only [map_smul, Prod.smul_fst, SetLike.val_smul, RingHom.id_apply]
        rw [smul_sub]
      · simp
    left_inv := fun δ => by simp
    right_inv := fun p => by
      rcases p with ⟨⟨d, hd⟩, f⟩
      have hd0 : discrepancyOperator d = 0 := by
        rw [← LinearMap.mem_ker, ker_discrepancyOperator]
        exact hd
      ext
      · simp [hd0, hσ]
      · simp [hd0, hσ] }

/-- **Canonical Splitting of $\mathrm{Der}_{\mathbb{Q}}(\mathbb{C})$**:
Under `OAI.ExistsDerivationDiscrepancyEq` (and hence also under `OAI.FinrankSpanDiscrepancy`),
there is a `ℂ`-linear equivalence
`e : Derivation ℚ ℂ ℂ ≃ₗ[ℂ] expDerivationSubmodule × (ℂ →ₗ[ℚ] ℂ)`
compatible with the inclusion `expDerivationSubmodule ↪ Derivation ℚ ℂ ℂ` and the
discrepancy projection `discrepancyOperator`. -/
theorem derivation_exp_split_exact (hExist : OAI.ExistsDerivationDiscrepancyEq) :
    ∃ e : Derivation ℚ ℂ ℂ ≃ₗ[ℂ] expDerivationSubmodule × (ℂ →ₗ[ℚ] ℂ),
      (∀ d : expDerivationSubmodule, e.symm (d, 0) = d.1) ∧
      (∀ δ : Derivation ℚ ℂ ℂ, (e δ).2 = discrepancyOperator δ) ∧
      (∀ f : ℂ →ₗ[ℚ] ℂ, discrepancyOperator (e.symm (0, f)) = f) := by
  let e := derivationExpSplitEquiv hExist
  refine ⟨e, ?_, ?_, ?_⟩
  · intro d
    change d.1 + _ = d.1
    simp
  · intro δ
    rfl
  · intro f
    have he : e.symm (0, f) = (e.symm (0, f)) := rfl
    have := LinearEquiv.apply_symm_apply e (0, f)
    have h2 := congrArg Prod.snd this
    exact h2

end TensorAndSplitting

end TensorConsequences.ExponentialGraphTransversality
