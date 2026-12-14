module

public import Mathlib
public import TensorConsequences.DirichletAndOddZetaDiophantine

/-!
# Exact Diophantine Architecture for Catalan's Constant $G$

We establish the complete Diophantine architecture for Catalan's constant
$$G = \sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^2}$$
assuming the verbatim OpenAI interfaces `CatalanInCurvePeriodField`,
`CatalanAlgIndepOverPiOddZeta`, `OddZetaInCurvePeriodField`,
`MahlerClassificationPi.OAI.CurvePeriods`, and `MultiplicativeLittlewood.OAI.integer_subspace`:

1. **Transcendence & Irrationality (`transcendental_catalanConstant`, `irrational_catalanConstant`):**
   $G$ is transcendental over $\overline{\mathbb{Q}}$ and $\mathbb{Q}$ (matching
   `FormalConjectures/Wikipedia/Transcendental.lean`).
2. **Exact Irrationality Exponent (`catalan_irrationality_exponent_two`):**
   $\mu(G) = 2$.
3. **Mahler $S$-Number of Minimal Type 1 (`catalan_mahler_S_number_type_one`,
   `catalan_mahlerClass_eq_S`, `catalan_not_liouville`):**
   $w_d(G) = d$ for all $d \ge 1$, $t(G) = 1$, and $G$ is not a Liouville number.
4. **Wirsing Degree-$d$ Algebraic Approximation Bound (`catalan_wirsing_bound`):**
   $|G - \alpha| \ge H(\alpha)^{-(d+1)-\varepsilon}$ for all algebraic $\alpha$ of degree $\le d$
   and sufficiently large height $H(\alpha)$.
5. **Joint Algebraic Independence, Joint Multiplicative Littlewood, & Sharp Schmidt Linear Forms:**
   for $(G, \pi, \zeta(3), \zeta(5), \dots, \zeta(2m+1))$ and $(G, \pi)$.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.CatalanDiophantine

open Complex Filter Topology
open FormalConjecturesProofs TensorConsequences.DirichletAndOddZetaDiophantine

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## Catalan's Constant & OpenAI Interfaces -/

/-- Catalan's constant $G = \sum_{m=0}^\infty \frac{(-1)^m}{(2m+1)^2}$. -/
def catalanConstant : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2

/-- Synthesized OpenAI interface (implied by `PeriodDirichlet.assembled` + `MTCurve.assembled`
in `CommonPeriodFields.lean` and `DLIndex.catalan_val_eq` in `Dirichlet/Index.lean`):
Catalan's constant lies in `curvePeriodField`. -/
def CatalanInCurvePeriodField : Prop :=
  (catalanConstant : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField

/-- Synthesized OpenAI interface (implied by `DirichletOverOne.assembled` / `WithDirichlet.assembled`
in `JointPeriods.lean`, `HoffmanBasis.algebraicIndependent_pi_oddZeta`, and `tatePeriod ∈ F1`):
$(G, \pi, \zeta(3), \zeta(5), \dots)$ are algebraically independent over $\overline{\mathbb{Q}}$. -/
def CatalanAlgIndepOverPiOddZeta : Prop :=
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
    | (none : Option (Option ℕ)) => (catalanConstant : ℂ)
    | some none => (Real.pi : ℂ)
    | some (some k) => riemannZeta (2 * k + 3))

/-! ## Shared Algebraic & Linear-Independence Helpers -/

section Helpers

/-- `CatalanAlgIndepOverPiOddZeta` restricts directly to `AlgebraicIndependentPiOddZeta`. -/
theorem algebraicIndependentPiOddZeta_of_catalan (h_cat_indep : CatalanAlgIndepOverPiOddZeta) :
    AlgebraicIndependentPiOddZeta := by
  unfold AlgebraicIndependentPiOddZeta
  convert h_cat_indep.comp Option.some (Option.some_injective _) using 1
  ext x; cases x <;> rfl

private lemma oddZeta_real_eq (h_cat_indep : CatalanAlgIndepOverPiOddZeta) (k : ℕ) :
    (((riemannZeta (2 * k + 3)).re : ℝ) : ℂ) = riemannZeta (2 * k + 3) := by
  obtain ⟨x, _, hx⟩ := RiemannZetaValues.irrational_odd
    (algebraicIndependentPiOddZeta_of_catalan h_cat_indep) (k + 1) (Nat.succ_pos k)
  have hx_eq : riemannZeta (2 * k + 3) = (x : ℂ) := by
    rw [show (2 * ((k + 1 : ℕ) : ℂ) + 1 : ℂ) = 2 * k + 3 by push_cast; ring] at hx
    exact hx
  rw [hx_eq]
  simp

private lemma linearIndependent_option_one_of_algIndep {r : ℕ} {y : Fin r → ℝ}
    (hy : AlgebraicIndependent ℚ̄ (fun j : Fin r => (y j : ℂ))) :
    LinearIndependent ℚ (fun o : Option (Fin r) => Option.elim o (1 : ℝ) y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hyQ : AlgebraicIndependent ℚ (fun j : Fin r => (y j : ℂ)) :=
    hy.restrictScalars (algebraMap ℚ ℚ̄).injective
  let P : MvPolynomial (Fin r) ℚ :=
    MvPolynomial.C (c none) + ∑ j : Fin r, MvPolynomial.C (c (some j)) * MvPolynomial.X j
  have haeval : MvPolynomial.aeval (fun j : Fin r => (y j : ℂ)) P = 0 := by
    have h0 := congrArg Complex.ofReal hc
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Algebra.smul_def,
      mul_one, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_zero] at h0
    simpa [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X] using h0
  have hP0 : P = 0 := hyQ.eq_zero_of_aeval_eq_zero P haeval
  have hnone : c none = 0 := by
    have h0 := congrArg (fun p : MvPolynomial (Fin r) ℚ => p.coeff 0) hP0
    simpa [P, MvPolynomial.coeff_C_mul] using h0
  have hsome : ∀ j : Fin r, c (some j) = 0 := fun j => by
    have hj := congrArg (fun p : MvPolynomial (Fin r) ℚ => p.coeff (Finsupp.single j 1)) hP0
    have hne0 : (Finsupp.single j 1 : Fin r →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hsum : (∑ x : Fin r,
        (MvPolynomial.C (c (some x)) * MvPolynomial.X x).coeff (Finsupp.single j 1)) =
        c (some j) := by
      rw [Finset.sum_eq_single j]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]
      · intro x _ hx
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single x 1 ≠ Finsupp.single j 1 :=
          mt (fun h => (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h) hx
        simp [hne]
      · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
    simpa [P, MvPolynomial.coeff_C_of_ne_zero hne0, hsum] using hj
  intro o
  cases o with
  | none => exact hnone
  | some j => exact hsome j

private lemma linearIndependent_cons_one_of_algIndep {r : ℕ} {y : Fin r → ℝ}
    (hy : AlgebraicIndependent ℚ̄ (fun j : Fin r => (y j : ℂ))) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) y) := by
  let f : Fin (r + 1) → Option (Fin r) := Fin.cases none some
  have hf : Function.Injective f := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rfl
    · simp [f] at hab
    · simp [f] at hab
    · simp only [f, Fin.cases_succ, Option.some.injEq] at hab
      exact congrArg Fin.succ hab
  convert (linearIndependent_option_one_of_algIndep hy).comp f hf using 1
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [f]

end Helpers

/-! ## 1. Transcendence and Irrationality of Catalan's Constant $G$ -/

section Transcendence

/-- Catalan's constant $G$ is transcendental over $\overline{\mathbb{Q}}$. -/
theorem transcendental_catalanConstant_qbar (h_cat_indep : CatalanAlgIndepOverPiOddZeta) :
    Transcendental ℚ̄ (catalanConstant : ℂ) :=
  h_cat_indep.transcendental (none : Option (Option ℕ))

/-- Catalan's constant $G$ (viewed in $\mathbb{C}$) is transcendental over $\mathbb{Q}$. -/
theorem transcendental_catalanConstant_complex (h_cat_indep : CatalanAlgIndepOverPiOddZeta) :
    Transcendental ℚ (catalanConstant : ℂ) :=
  (transcendental_catalanConstant_qbar h_cat_indep).restrictScalars
    (algebraMap ℚ ℚ̄).injective

/-- **Transcendence of Catalan's Constant $G$** over $\mathbb{Q}$
(matching `FormalConjectures/Wikipedia/Transcendental.lean`). -/
theorem transcendental_catalanConstant (h_cat_indep : CatalanAlgIndepOverPiOddZeta) :
    Transcendental ℚ catalanConstant := by
  intro halg
  exact transcendental_catalanConstant_complex h_cat_indep
    (halg.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))

/-- Catalan's constant $G$ is irrational. -/
theorem irrational_catalanConstant (h_cat_indep : CatalanAlgIndepOverPiOddZeta) :
    Irrational catalanConstant :=
  (transcendental_catalanConstant h_cat_indep).irrational

end Transcendence

/-! ## 2. Exact Irrationality Exponent, Mahler $S$-Number Type 1, and Wirsing Bound -/

section SingleConstantDiophantine

private lemma catalan_cp_and_transc
    (h_cat_cp : CatalanInCurvePeriodField) (h_cat_indep : CatalanAlgIndepOverPiOddZeta) :
    (catalanConstant : ℂ) ∈ MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField ∧
      Transcendental ℚ catalanConstant :=
  ⟨mem_mahlerCurvePeriodField_iff.mpr h_cat_cp, transcendental_catalanConstant h_cat_indep⟩

/-- **Exact Irrationality Exponent $\mu(G) = 2$** for Catalan's constant. -/
theorem catalan_irrationality_exponent_two
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (h_irr : MahlerClassificationPi.OAI.CurvePeriods.irrationality_exponent) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
      catalanConstant ≠ m / n ∧ |catalanConstant - m / n| < n ^ (-w)), (w : EReal)) = 2 := by
  obtain ⟨hmem, htr⟩ := catalan_cp_and_transc h_cat_cp h_cat_indep
  exact h_irr catalanConstant hmem htr.irrational

/-- For every degree $d \ge 1$, Catalan's constant has Mahler exponent $w_d(G) = d$. -/
theorem catalan_mahlerExpo_eq
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    (d : ℕ) (hd : 1 ≤ d) :
    MahlerClassificationPi.mahlerExpo catalanConstant d = (d : EReal) := by
  obtain ⟨hmem, htr⟩ := catalan_cp_and_transc h_cat_cp h_cat_indep
  exact MahlerClassificationPi.curvePeriod_mahlerExpo_eq h_poly hmem htr d hd

/-- **Mahler $S$-Number of Minimal Type 1** for Catalan's constant
($w_d(G) = d$ for all $d \ge 1$ and $t(G) = 1$). -/
theorem catalan_mahler_S_number_type_one
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation) :
    MahlerClassificationPi.IsSNumberOfTypeOne catalanConstant := by
  obtain ⟨hmem, htr⟩ := catalan_cp_and_transc h_cat_cp h_cat_indep
  exact MahlerClassificationPi.curvePeriod_isSNumberOfTypeOne h_poly hmem htr

/-- Catalan's constant belongs to Mahler class `.S`. -/
theorem catalan_mahlerClass_eq_S
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation) :
    MahlerClassificationPi.mahlerClass catalanConstant = .S := by
  obtain ⟨hmem, htr⟩ := catalan_cp_and_transc h_cat_cp h_cat_indep
  exact MahlerClassificationPi.curvePeriod_mahlerClass h_poly hmem htr

/-- Catalan's constant is not a Liouville number. -/
theorem catalan_not_liouville
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation) :
    ¬ Liouville catalanConstant := by
  obtain ⟨hmem, htr⟩ := catalan_cp_and_transc h_cat_cp h_cat_indep
  exact MahlerClassificationPi.curvePeriod_not_liouville h_poly hmem htr

/-- **Wirsing Degree-$d$ Algebraic Approximation Bound** for Catalan's constant:
$|G - \alpha| \ge H(\alpha)^{-(d+1)-\varepsilon}$. -/
theorem catalan_wirsing_bound
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (h_poly : MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation)
    (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (α : ℝ), IsAlgebraic ℚ α →
      (minpoly ℚ α).natDegree ≤ d → H₀ ≤ MahlerClassificationPi.algebraicHeight α →
      (MahlerClassificationPi.algebraicHeight α) ^ (-((d : ℝ) + 1) - ε) ≤
        |catalanConstant - α| := by
  obtain ⟨hmem, htr⟩ := catalan_cp_and_transc h_cat_cp h_cat_indep
  exact MahlerClassificationPi.curvePeriod_wirsing_bound h_poly hmem htr d hd ε hε

end SingleConstantDiophantine

/-! ## 3. Joint Algebraic Independence, Multiplicative Littlewood, & Sharp Linear Forms -/

section JointDiophantine

/-- **Joint Algebraic Independence over $\overline{\mathbb{Q}}$** for $(G, \pi)$ and any distinct
subset of odd Riemann zeta values $\zeta(2k_1+3), \dots, \zeta(2k_m+3)$. -/
theorem catalan_pi_oddZeta_algebraicIndependent_subset
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    {m : ℕ} (ks : Fin m → ℕ) (hks : Function.Injective ks) :
    AlgebraicIndependent ℚ̄
      (Fin.cons (catalanConstant : ℂ)
        (Fin.cons (Real.pi : ℂ) (fun j : Fin m => riemannZeta (2 * ks j + 3)))) := by
  let g : Fin (m + 2) → Option (Option ℕ) :=
    Fin.cons none (Fin.cons (some none) (fun j => some (some (ks j))))
  have hg : Function.Injective g := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · rfl
    · rcases Fin.eq_zero_or_eq_succ b' with rfl | ⟨b'', rfl⟩ <;> simp [g] at hab
    · rcases Fin.eq_zero_or_eq_succ a' with rfl | ⟨a'', rfl⟩ <;> simp [g] at hab
    · refine congrArg Fin.succ ?_
      rcases Fin.eq_zero_or_eq_succ a' with rfl | ⟨a'', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b' with rfl | ⟨b'', rfl⟩
      · rfl
      · simp [g] at hab
      · simp [g] at hab
      · simp only [g, Fin.cons_succ, Option.some.injEq] at hab
        exact congrArg Fin.succ (hks hab)
  convert h_cat_indep.comp g hg using 1
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · simp [g]
  · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨j, rfl⟩ <;> simp [g]

/-- **Joint Algebraic Independence** for $(G, \pi, \zeta(3), \zeta(5), \dots, \zeta(2m+1))$
over $\overline{\mathbb{Q}}$ (and hence over $\mathbb{Q}$). -/
theorem catalan_pi_oddZeta_algebraicIndependent
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta) (m : ℕ) :
    AlgebraicIndependent ℚ̄
      (Fin.cons (catalanConstant : ℂ)
        (Fin.cons (Real.pi : ℂ) (fun j : Fin m => riemannZeta (2 * j + 3)))) :=
  catalan_pi_oddZeta_algebraicIndependent_subset h_cat_indep
    (fun j : Fin m => (j : ℕ)) Fin.val_injective

private def catalanOddZetaTuple {m : ℕ} (ks : Fin m → ℕ) : Fin (m + 2) → ℝ :=
  Fin.cons catalanConstant (Fin.cons Real.pi (fun j : Fin m => (riemannZeta (2 * ks j + 3)).re))

private lemma catalanOddZetaTuple_mem_and_alg
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    {m : ℕ} (ks : Fin m → ℕ) (hks : Function.Injective ks) :
    (∀ i : Fin (m + 2),
      (catalanOddZetaTuple ks i : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField) ∧
    AlgebraicIndependent ℚ̄ (fun i : Fin (m + 2) => (catalanOddZetaTuple ks i : ℂ)) := by
  have hmem : ∀ i : Fin (m + 2),
      (catalanOddZetaTuple ks i : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp only [catalanOddZetaTuple, Fin.cons_zero]; exact h_cat_cp
    · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨j, rfl⟩
      · simpa [catalanOddZetaTuple] using MultiplicativeLittlewood.pi_mem_curvePeriodField
      · simpa [catalanOddZetaTuple, oddZeta_real_eq h_cat_indep (ks j)] using h_zeta_cp (ks j)
  have halg : AlgebraicIndependent ℚ̄ (fun i : Fin (m + 2) => (catalanOddZetaTuple ks i : ℂ)) := by
    convert catalan_pi_oddZeta_algebraicIndependent_subset h_cat_indep ks hks using 1
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp [catalanOddZetaTuple]
    · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨j, rfl⟩
      · simp [catalanOddZetaTuple]
      · simp [catalanOddZetaTuple, oddZeta_real_eq h_cat_indep (ks j)]
  exact ⟨hmem, halg⟩

/-- **Joint Multiplicative Littlewood** for $(G, \pi, \zeta(2k_1+3), \dots, \zeta(2k_m+3))$
across any distinct odd-zeta indices. -/
theorem catalan_oddZeta_multiplicative_littlewood_subset
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    {m : ℕ} (ks : Fin m → ℕ) (hks : Function.Injective ks)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * catalanConstant) *
          MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * (riemannZeta (2 * ks j + 3)).re) := by
  obtain ⟨hmem, halg⟩ := catalanOddZetaTuple_mem_and_alg h_cat_cp h_zeta_cp h_cat_indep ks hks
  obtain ⟨Q₀, hQ₀⟩ := MultiplicativeLittlewood.multiplicative_littlewood_of_curvePeriods h_subspace
    (catalanOddZetaTuple ks) (linearIndependent_option_one_of_algIndep halg) hmem hε
  refine ⟨Q₀, fun q hq => ?_⟩
  have h := hQ₀ q hq
  dsimp only [catalanOddZetaTuple] at h
  rwa [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero,
    ← mul_assoc, ← mul_assoc] at h

/-- **Joint Multiplicative Littlewood for $(G, \pi, \zeta(3), \zeta(5), \dots, \zeta(2m+1))$:**
for any $m \in \mathbb{N}$ and $\varepsilon > 0$, eventually
$$q \cdot \operatorname{dist}(qG, \mathbb{Z}) \cdot \operatorname{dist}(q\pi, \mathbb{Z}) \cdot
  \prod_{j=0}^{m-1} \operatorname{dist}(q\zeta(2j+3), \mathbb{Z}) > q^{-\varepsilon}.$$ -/
theorem catalan_oddZeta_multiplicative_littlewood
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q →
      (q : ℝ) ^ (-ε) <
        (q : ℝ) * MultiplicativeLittlewood.distZ ((q : ℝ) * catalanConstant) *
          MultiplicativeLittlewood.distZ ((q : ℝ) * Real.pi) *
          ∏ j : Fin m, MultiplicativeLittlewood.distZ ((q : ℝ) * (riemannZeta (2 * j + 3)).re) :=
  catalan_oddZeta_multiplicative_littlewood_subset h_subspace h_cat_cp h_zeta_cp h_cat_indep
    (fun j : Fin m => (j : ℕ)) Fin.val_injective hε

/-- **Sharp Schmidt Linear Forms** for $(1, G, \pi, \zeta(2k_1+3), \dots, \zeta(2k_m+3))$
across any distinct odd-zeta indices. -/
theorem catalan_oddZeta_sharp_linear_forms_subset
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    {m : ℕ} (ks : Fin m → ℕ) (hks : Function.Injective ks)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 3) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 2) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * catalanConstant + (b 2 : ℝ) * Real.pi +
          ∑ j : Fin m, (b j.succ.succ.succ : ℝ) * (riemannZeta (2 * ks j + 3)).re| := by
  obtain ⟨hmem, halg⟩ := catalanOddZetaTuple_mem_and_alg h_cat_cp h_zeta_cp h_cat_indep ks hks
  let ζ : Fin (m + 3) → ℝ := Fin.cons 1 (catalanOddZetaTuple ks)
  have hζ_mem : ∀ k : Fin (m + 3), (ζ k : ℂ) ∈ MultiplicativeLittlewood.OAI.curvePeriodField := by
    refine Fin.cases ?_ hmem
    simp [ζ]
  obtain ⟨B₀, hB₀⟩ := LangWaldschmidt.linear_form_lower_bound_of_curvePeriods h_subspace (m + 3)
    (by omega) ζ (linearIndependent_cons_one_of_algIndep halg) hζ_mem hε
  refine ⟨B₀, fun b hb => ?_⟩
  have h := hB₀ b hb
  have hexp : -(((m + 3 : ℕ) : ℝ) - 1) - ε = -((m : ℝ) + 2) - ε := by push_cast; ring
  have hsum : ∑ k : Fin (m + 3), (b k : ℝ) * ζ k =
      (b 0 : ℝ) + (b 1 : ℝ) * catalanConstant + (b 2 : ℝ) * Real.pi +
        ∑ j : Fin m, (b j.succ.succ.succ : ℝ) * (riemannZeta (2 * ks j + 3)).re := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [ζ, catalanOddZetaTuple, Fin.cons_zero, Fin.cons_succ, mul_one]
    rw [← add_assoc, ← add_assoc]
    rfl
  rwa [hexp, hsum] at h

/-- **Sharp Schmidt Linear Forms for $(1, G, \pi, \zeta(3), \zeta(5), \dots, \zeta(2m+1))$:**
for any $m \in \mathbb{N}$ and $\varepsilon > 0$, eventually
$$\left|b_0 + b_1 G + b_2 \pi + \sum_{j=0}^{m-1} b_{j+3} \zeta(2j+3)\right|
  \ge \|b\|_\infty^{-(m+2)-\varepsilon}.$$ -/
theorem catalan_oddZeta_sharp_linear_forms
    (h_subspace : MultiplicativeLittlewood.OAI.integer_subspace)
    (h_cat_cp : CatalanInCurvePeriodField)
    (h_zeta_cp : OddZetaInCurvePeriodField)
    (h_cat_indep : CatalanAlgIndepOverPiOddZeta)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ b : Fin (m + 3) → ℤ, B₀ ≤ ‖b‖ →
      ‖b‖ ^ (-((m : ℝ) + 2) - ε) ≤
        |(b 0 : ℝ) + (b 1 : ℝ) * catalanConstant + (b 2 : ℝ) * Real.pi +
          ∑ j : Fin m, (b j.succ.succ.succ : ℝ) * (riemannZeta (2 * j + 3)).re| :=
  catalan_oddZeta_sharp_linear_forms_subset h_subspace h_cat_cp h_zeta_cp h_cat_indep
    (fun j : Fin m => (j : ℕ)) Fin.val_injective hε

end JointDiophantine

end TensorConsequences.CatalanDiophantine
