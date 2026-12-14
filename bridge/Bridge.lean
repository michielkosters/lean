import ComparatorChallenges.EffectiveABC
import ComparatorChallenges.SharpHigherABC
import ComparatorChallenges.Schanuel
import ComparatorChallenges.SchanuelDiscrepancies
import ComparatorChallenges.ComplexLogarithms
import ComparatorChallenges.ComplexFourExponentials
import ComparatorChallenges.HoffmanBasis
import ComparatorChallenges.CurvePeriodApproximation
import ComparatorChallenges.PiPolynomialApproximation
import ComparatorChallenges.PadicSchanuel
import ComparatorChallenges.ExactFourier
import ComparatorChallenges.MatrixExponent
import ComparatorChallenges.ArithmeticHierarchy
import ComparatorChallenges.Sunflower

import EffectiveRoth
import FormalConjecturesProofs
import TensorConsequences.BestABCConstant
import TensorConsequences.EffectiveSzpiro
import TensorConsequences.EffectiveThueMahler
import TensorConsequences.EffectiveGranvilleLangevin
import TensorConsequences.SilvermanNonWieferich
import TensorConsequences.ErdosWoods
import TensorConsequences.NumberFieldFLTAndVojta
import TensorConsequences.ExponentialGraphTransversality
import TensorConsequences.ExpPolySimpleRoots
import TensorConsequences.FiveExponentials
import TensorConsequences.DirichletLIndependence
import TensorConsequences.ShannonEntropyIndependence
import TensorConsequences.MZVTranscendence
import TensorConsequences.IrreducibleMZVWeight8
import TensorConsequences.MahlerClassificationPi
import TensorConsequences.LogAndEllipticCurvePeriods
import TensorConsequences.DirichletAndOddZetaDiophantine
import TensorConsequences.PadicLindemannBaker
import TensorConsequences.MatrixRigidity
import TensorConsequences.DepthDLinearCircuits
import TensorConsequences.RealHartleyAndHadamardComplexity
import TensorConsequences.SystematicDataStructures
import TensorConsequences.PolyMultLowerBound
import TensorConsequences.TuckerExponent
import TensorConsequences.BaurStrassenDetInv
import TensorConsequences.DetNotInVF
import TensorConsequences.SunflowerKernelization

/-!
# Layer-2 Kernel-Checked Bridge to Verbatim `openai/math` `ComparatorChallenges`

This file (together with its sibling submodules `Bridge.CurvePeriodSubspace` and
`Bridge.PadicLogarithms`, built by `lake build Bridge`) mechanically verifies inside Lean 4's
kernel that the `OAI.*` hypotheses in `EffectiveRoth`, `FormalConjecturesProofs`, and
`TensorConsequences` are implied by the verbatim `ComparatorChallenges/*.lean` theorems from
`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`, and instantiates headline theorems
from each bridged module.
-/

namespace Bridge

open TensorConsequences

/-! ## 1. EffectiveABC → `EffectiveRoth`, `FormalConjecturesProofs`, `TensorConsequences` -/

section EffectiveABCBridge

theorem explicitABCBound_bridge : EffectiveRoth.OAI.ExplicitABCBound :=
  OAI.NumberTheory.ABC.Effective.explicit_abc_bound

theorem verified_effective_roth_executable
    (f : List ℤ) (hf : 2 ≤ (EffectiveRoth.Computable.toPolyZ f).natDegree)
    (α : ℝ) (hα_root : Polynomial.aeval α (EffectiveRoth.Computable.toPolyZ f) = 0)
    (L U : ℚ) (hL : (L : ℝ) ≤ α) (hU : α ≤ (U : ℝ))
    (ε : ℚ) (hε : 0 < ε) :
    1 ≤ EffectiveRoth.Computable.effectiveRothBoundList f L U ε ∧
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
      |α - (p : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-(2 : ℝ) - (ε : ℝ)) →
      q ≤ EffectiveRoth.Computable.effectiveRothBoundList f L U ε :=
  EffectiveRoth.Computable.effective_roth_executable
    explicitABCBound_bridge f hf α hα_root L U hL hU ε hε

theorem verified_fermat_catalan :
    FermatCatalanConjecture.fermatCatalanConjecture :=
  FermatCatalanConjecture.fermat_catalan explicitABCBound_bridge

theorem verified_pillais_conjecture (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    { (x, y, m, n) : (ℕ × ℕ × ℕ × ℕ) |
      1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m, n) ≠ (2, 2) ∧
      a * x ^ n - b * y ^ m = c }.Finite :=
  Catalan.pillais_conjecture explicitABCBound_bridge a b c ha hb hc

theorem verified_weak_hall_conjecture (ε : ℝ) (hε : ε > 0) :
    Hall.HallConjectureExp (2⁻¹ - ε) :=
  Hall.weak_hall_conjecture explicitABCBound_bridge ε hε

theorem verified_erdos_935_iii (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      Filter.atTop (nhds 0) :=
  Erdos935.erdos_935.parts.iii explicitABCBound_bridge ℓ hℓ

theorem verified_erdos_936_two_pow_add_one :
    Erdos936.EventuallyNotPowerful (fun n => 2 ^ n + 1) :=
  Erdos936.erdos_936.variants.two_pow_add_one explicitABCBound_bridge

theorem verified_erdos_977_factorial :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.maxPrimeFac (n.factorial + 1) : ℝ) / n)
      Filter.atTop Filter.atTop :=
  Erdos977.erdos_977.variants.factorial explicitABCBound_bridge

theorem verified_erdos_393 :
    Filter.Tendsto Erdos393.f Filter.atTop Filter.atTop :=
  Erdos393.erdos_393 explicitABCBound_bridge

theorem verified_bestABCConst_eq_two_rpow_neg
    {ε : ℝ} (hε : Real.log (6 * BestABCConstant.bestABCConst 1) / Real.log 3 < ε) :
    BestABCConstant.bestABCConst ε = (2 : ℝ) ^ (-ε) :=
  BestABCConstant.bestABCConst_eq_two_rpow_neg explicitABCBound_bridge hε

theorem verified_silverman_nonWieferich_quantitative (a : ℕ) (ha : 2 ≤ a) :
    ∃ (c : ℝ) (X₀ : ℕ), 0 < c ∧
      ∀ X ≥ X₀, c * Real.log (X : ℝ) ≤ (SilvermanNonWieferich.nonWieferichCount a X : ℝ) :=
  SilvermanNonWieferich.silverman_nonWieferich_quantitative explicitABCBound_bridge ha

theorem verified_erdos_woods_conjecture :
    ∀ x y : ℕ,
      (∀ i < 2 * (EffectiveRoth.OAI.cutoff (1 / 2)) ^ 2 + 3,
        (x + i).primeFactors = (y + i).primeFactors) →
      x = y :=
  ErdosWoods.erdos_woods_conjecture explicitABCBound_bridge

theorem verified_effective_granville_langevin
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d) (hdeg : f.natDegree = d)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ))) (ε : ℝ) (hε : 0 < ε) :
    ∀ (x y : ℤ), Nat.Coprime x.natAbs y.natAbs → EffectiveGranvilleLangevin.homogEval d f x y ≠ 0 →
      EffectiveGranvilleLangevin.effectiveGLConst f d ε *
          (max x.natAbs y.natAbs : ℝ) ^ ((d : ℝ) - 2 - ε) ≤
        (EffectiveRoth.radical (EffectiveGranvilleLangevin.homogEval d f x y).natAbs : ℝ) :=
  EffectiveGranvilleLangevin.effective_granville_langevin
    explicitABCBound_bridge f d hd hdeg hsq ε hε

theorem verified_effective_mordell_bound {k : ℤ} (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ (x y : ℤ), y ^ 2 = x ^ 3 + k →
      (x.natAbs : ℝ) ≤ EffectiveThueMahler.mordellConst ε * (k.natAbs : ℝ) ^ (2 + ε) :=
  EffectiveThueMahler.effective_mordell_bound explicitABCBound_bridge hk hε

theorem verified_effective_semistable_szpiro
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hsemi : Int.gcd W.c₄ W.Δ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (max (W.c₄.natAbs ^ 3) (max (W.c₆.natAbs ^ 2) (1728 * W.Δ.natAbs)) : ℝ) ≤
      EffectiveSzpiro.szpiroConst ε * (EffectiveRoth.radical W.Δ.natAbs : ℝ) ^ (6 + ε) :=
  EffectiveSzpiro.effective_semistable_szpiro explicitABCBound_bridge W hΔ hsemi hε

end EffectiveABCBridge

/-! ## 2. SharpHigherABC → `NumberFieldFLTAndVojta`, `EffectiveSzpiro` -/

section SharpHigherABCBridge

theorem sharpHigherABC_bridge :
    NumberFieldFLTAndVojta.OAI.SharpHigherABCStatement :=
  OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc

theorem verified_asymptotic_flt_number_field (K : Type) [Field K] [NumberField K] :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 →
        ((∀ m : ℕ, 0 < m → (x / z) ^ m ≠ 1) ∨ (∀ m : ℕ, 0 < m → (y / z) ^ m ≠ 1)) →
        x ^ n + y ^ n ≠ z ^ n :=
  NumberFieldFLTAndVojta.asymptotic_flt_number_field sharpHigherABC_bridge K

theorem verified_vojta_uniform_s_unit_bound {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E],
      Module.finrank ℚ E ≤ b →
      ∀ (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)))
        (u v : E),
        u ≠ 0 → v ≠ 0 → u + v = 1 →
        (∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E),
          w ∉ S → w.valuation E u = 1 ∧ w.valuation E v = 1) →
        Height.logHeight₁ u / Module.finrank ℚ E ≤
          (1 + ε) * ((1 / (Module.finrank ℚ E : ℝ)) *
            ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
            NumberFieldFLTAndVojta.OAI.charge ℚ E) + C :=
  NumberFieldFLTAndVojta.vojta_uniform_s_unit_bound sharpHigherABC_bridge hb hε

theorem verified_number_field_szpiro_all (K : Type) [Field K] [NumberField K]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (W : WeierstrassCurve K), W.Δ ≠ 0 →
      NumberFieldFLTAndVojta.OAI.tupleHeight ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] ≤
        (1 + ε) * NumberFieldFLTAndVojta.OAI.radical ![W.c₄ ^ 3, -(W.c₆ ^ 2), -(1728 * W.Δ)] + C :=
  EffectiveSzpiro.number_field_szpiro_all sharpHigherABC_bridge K hε

end SharpHigherABCBridge

/-! ## 3. Schanuel & SchanuelDiscrepancies → `FormalConjecturesProofs`, `ExponentialGraphTransversality`, `ExpPolySimpleRoots` -/

section SchanuelBridge

theorem schanuel_bridge : FormalConjecturesProofs.SchanuelConjecture :=
  OAI.NumberTheory.Transcendence.schanuel

theorem verified_algebraicIndependent_e_pi :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] :=
  FormalConjecturesProofs.algebraicIndependent_e_pi schanuel_bridge

theorem verified_irrational_e_plus_pi :
    Irrational (Real.exp 1 + Real.pi) :=
  FormalConjecturesProofs.irrational_e_plus_pi schanuel_bridge

theorem verified_pi_pow_pi_transcendental :
    Transcendental ℚ (Real.pi ^ Real.pi) :=
  FormalConjecturesProofs.pi_pow_pi_transcendental schanuel_bridge

theorem verified_pi_pow_pi_pow_pi_pow_pi_not_integer :
    ¬ ∃ (n : ℤ), Real.pi ^ Real.pi ^ Real.pi ^ Real.pi = n :=
  FormalConjecturesProofs.pi_pow_pi_pow_pi_pow_pi_not_integer schanuel_bridge

theorem finrankSpanDiscrepancy_egt_bridge :
    ExponentialGraphTransversality.OAI.FinrankSpanDiscrepancy := by
  intro n z hz
  have h := OAI.NumberTheory.Transcendence.Schanuel.finrank_span_discrepancy (Fin n) z
  change Module.finrank ℂ (Submodule.span ℂ
    (Set.range (OAI.NumberTheory.Transcendence.Schanuel.discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) at h
  have hdiscr : OAI.NumberTheory.Transcendence.Schanuel.discrepancy =
      ExponentialGraphTransversality.OAI.expDiscrepancy := rfl
  rw [hdiscr, finrank_span_eq_card hz, Fintype.card_fin] at h
  exact h

theorem existsDerivationDiscrepancyEq_egt_bridge :
    ExponentialGraphTransversality.OAI.ExistsDerivationDiscrepancyEq := by
  intro f
  obtain ⟨δ, hδ⟩ :=
    OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq f.toAddMonoidHom
  refine ⟨δ, fun z => ?_⟩
  have hz := hδ z
  simpa [div_eq_mul_inv, mul_comm] using hz

theorem finrankSpanDiscrepancy_epsr_bridge :
    ExpPolySimpleRoots.OAI.FinrankSpanDiscrepancy :=
  finrankSpanDiscrepancy_egt_bridge

theorem verified_complex_exp_graph_transversality
    {n : ℕ} (z : Fin n → ℂ) (hz : LinearIndependent ℚ z)
    (P : MvPolynomial (Fin n ⊕ Fin n) (algebraicClosure ℚ ℂ))
    (hP_zero : MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) P = 0)
    (hP_grad : ∃ j : Fin n ⊕ Fin n,
      MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) (MvPolynomial.pderiv j P) ≠ 0) :
    ∃ i : Fin n,
      MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) (MvPolynomial.pderiv (Sum.inl i) P) +
        Complex.exp (z i) *
          MvPolynomial.aeval (Sum.elim z (Complex.exp ∘ z)) (MvPolynomial.pderiv (Sum.inr i) P) ≠ 0 :=
  ExponentialGraphTransversality.complex_exp_graph_transversality
    finrankSpanDiscrepancy_egt_bridge z hz P hP_zero hP_grad

theorem verified_derivation_exp_split_exact :
    ∃ e : Derivation ℚ ℂ ℂ ≃ₗ[ℂ]
      ExponentialGraphTransversality.expDerivationSubmodule × (ℂ →ₗ[ℚ] ℂ),
      (∀ d : ExponentialGraphTransversality.expDerivationSubmodule, e.symm (d, 0) = d.1) ∧
      (∀ δ : Derivation ℚ ℂ ℂ, (e δ).2 = ExponentialGraphTransversality.discrepancyOperator δ) ∧
      (∀ f : ℂ →ₗ[ℚ] ℂ,
        ExponentialGraphTransversality.discrepancyOperator (e.symm (0, f)) = f) :=
  ExponentialGraphTransversality.derivation_exp_split_exact
    existsDerivationDiscrepancyEq_egt_bridge

theorem verified_exp_poly_no_repeated_root
    (P : MvPolynomial (Fin 2) (algebraicClosure ℚ ℂ))
    (hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (hroot : MvPolynomial.aeval ![z₀, Complex.exp z₀] P = 0) :
    MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 0 P) +
      Complex.exp z₀ * MvPolynomial.aeval ![z₀, Complex.exp z₀] (MvPolynomial.pderiv 1 P) ≠ 0 :=
  ExpPolySimpleRoots.exp_poly_no_repeated_root_eval
    finrankSpanDiscrepancy_epsr_bridge schanuel_bridge P hP_ne hP_sq hz₀ hroot

end SchanuelBridge

/-! ## 4. ComplexLogarithms & ComplexFourExponentials → `FiveExponentials`, `DirichletLIndependence`, `ShannonEntropyIndependence` -/

section ComplexLogAndFourExpBridge

theorem fiveExp_algIndepLogs_bridge :
    FiveExponentials.OAI.algebraicIndependent_logarithms.{0} :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms.{0}

theorem fiveExp_fourExpLog_bridge :
    FiveExponentials.OAI.four_exponentials_logarithm :=
  OAI.NumberTheory.Transcendence.Exponential.four_exponentials_logarithm

theorem dirichletL_algIndepLogs_bridge :
    DirichletLIndependence.OAI.algebraicIndependent_logarithms.{0} :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms.{0}

theorem shannon_algIndepPiPrimeLogs_bridge :
    ShannonEntropyIndependence.OAI.AlgebraicIndependentPiPrimeLogs :=
  OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs

theorem verified_three_exponentials_conjecture
    {l₁ l₂ l₃ : ℂ}
    (hl₁ : Complex.exp l₁ ∈ algebraicClosure ℚ ℂ)
    (hl₂ : Complex.exp l₂ ∈ algebraicClosure ℚ ℂ)
    (hl₃ : Complex.exp l₃ ∈ algebraicClosure ℚ ℂ)
    {α β : ℂ} (hα : α ∈ algebraicClosure ℚ ℂ) (hβ : β ∈ algebraicClosure ℚ ℂ)
    (heq : l₁ * l₂ = α * l₃ + β) :
    l₁ = 0 ∨ l₂ = 0 :=
  FiveExponentials.three_exponentials_conjecture
    fiveExp_algIndepLogs_bridge hl₁ hl₂ hl₃ hα hβ heq

theorem verified_strong_five_exponentials_conjecture
    {x y : Fin 2 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {γ : ℂ} (hγ : γ ∈ algebraicClosure ℚ ℂ) (hγ_ne : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (x 0 * y 0)) ∨
    Transcendental ℚ (Complex.exp (x 0 * y 1)) ∨
    Transcendental ℚ (Complex.exp (x 1 * y 0)) ∨
    Transcendental ℚ (Complex.exp (x 1 * y 1)) ∨
    Transcendental ℚ (Complex.exp (γ * x 0 / x 1)) :=
  FiveExponentials.strong_five_exponentials_conjecture
    fiveExp_algIndepLogs_bridge hx hy (mem_algebraicClosure_iff.mp hγ) hγ_ne

theorem verified_fiveExp_algebraicIndependent_e_pi :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![(Real.exp 1 : ℂ), (Real.pi : ℂ)] :=
  FiveExponentials.algebraicIndependent_e_pi schanuel_bridge fiveExp_algIndepLogs_bridge

theorem verified_four_exponentials_over_algClosure
    {x y : Fin 2 → ℂ} (hx : LinearIndependent (algebraicClosure ℚ ℂ) x)
    (hy : LinearIndependent (algebraicClosure ℚ ℂ) y) :
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) :=
  FiveExponentials.four_exponentials_over_algClosure fiveExp_fourExpLog_bridge hx hy

theorem verified_chowla_linearIndependent_qbar :
    LinearIndependent (algebraicClosure ℚ ℂ)
      (fun c : DirichletLIndependence.PrimitiveEvenChar => c.χ.LFunction 1) :=
  DirichletLIndependence.chowla_linearIndependent_qbar dirichletL_algIndepLogs_bridge

theorem verified_irrational_shannonEntropy_third_add_fifth :
    Irrational (ShannonEntropyIndependence.shannonBinaryEntropy (1 / 3) +
      ShannonEntropyIndependence.shannonBinaryEntropy (1 / 5)) :=
  ShannonEntropyIndependence.irrational_shannonEntropy_third_add_fifth
    shannon_algIndepPiPrimeLogs_bridge

end ComplexLogAndFourExpBridge

/-! ## 5. HoffmanBasis → `FormalConjecturesProofs`, `MZVTranscendence`, `IrreducibleMZVWeight8` -/

section HoffmanBasisBridge

theorem algebraicIndependentPiOddZeta_bridge :
    FormalConjecturesProofs.AlgebraicIndependentPiOddZeta :=
  OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

private lemma hoffman_admissible_iff (s : List ℕ) :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Admissible s ↔
      MZVTranscendence.IsAdmissible s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => h1 x hx, fun hne => ?_⟩
    exact h2 (s.getLast hne) (List.getLast?_eq_some_getLast hne)
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => h1 k hk, fun k hk => ?_⟩
    have hne : s ≠ [] := by
      rintro rfl
      simp at hk
    have hlast : s.getLast hne = k := by
      rw [List.getLast?_eq_some_getLast hne] at hk
      exact Option.some.inj hk
    exact hlast ▸ h2 hne

private lemma hoffman_mzv_eq (s : List ℕ) :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzv s =
      MZVTranscendence.mzvReal s := by
  unfold OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzv
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzvTerm
    MZVTranscendence.mzvReal MZVTranscendence.mzvTerm
  refine tsum_congr fun m => Finset.prod_congr rfl fun i _ => ?_
  rw [one_div]
  rfl

private lemma hoffman_mzvSpace_eq (E : Type*) [Field E] [Algebra E ℂ] (n : ℕ) :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzvSpace E n =
      MZVTranscendence.mzvSpace E n := by
  unfold OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzvSpace
    MZVTranscendence.mzvSpace
  congr 1
  ext z
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    exact ⟨s, (hoffman_admissible_iff s).mp hs, rfl, congrArg Complex.ofReal (hoffman_mzv_eq s)⟩
  · rintro ⟨s, hs, hwt, rfl⟩
    exact ⟨s, (hoffman_admissible_iff s).mpr hs, hwt,
      congrArg Complex.ofReal (hoffman_mzv_eq s)⟩

private lemma digits_isHoffmanWord (w : List Bool) :
    MZVTranscendence.IsHoffmanWord
      (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits w) := by
  intro x hx
  simp only [OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits, List.mem_map] at hx
  rcases hx with ⟨b, _, rfl⟩
  cases b <;> simp [OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digit]

private lemma digits_map_beq (s : List ℕ) (hs : MZVTranscendence.IsHoffmanWord s) :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits (s.map (· == 2)) = s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    have ha := hs a (by simp)
    have ht : MZVTranscendence.IsHoffmanWord t := fun x hx => hs x (by simp [hx])
    simp only [OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits, List.map_cons,
      OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digit] at ih ⊢
    rcases ha with rfl | rfl
    · simp [ih ht]
    · simp [ih ht]

private lemma map_beq_digits (w : List Bool) :
    (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits w).map (· == 2) = w := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    change ((OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digit b ::
      OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits t).map (· == 2)) = b :: t
    rw [List.map_cons, ih]
    cases b <;> rfl

private def hoffmanWordEquiv : List Bool ≃ MZVTranscendence.AllHoffmanWord where
  toFun w := ⟨OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits w, digits_isHoffmanWord w⟩
  invFun s := s.1.map (· == 2)
  left_inv := map_beq_digits
  right_inv s := Subtype.ext (digits_map_beq s.1 s.2)

private lemma hoffmanBasis_of_over {E : Type*} [Field E] [Algebra E ℂ]
    (h : OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasisOver E) :
    (∀ n : ℕ, MZVTranscendence.mzvSpace E n =
      Submodule.span E (Set.range (fun w : MZVTranscendence.HoffmanWord n =>
        MZVTranscendence.mzv w.1))) ∧
    LinearIndependent E (fun w : MZVTranscendence.AllHoffmanWord => MZVTranscendence.mzv w.1) := by
  rcases h with ⟨hli, _, hwt⟩
  constructor
  · intro n
    rw [← hoffman_mzvSpace_eq E n, (hwt n).1]
    congr 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits w,
        digits_isHoffmanWord w, hw⟩, ?_⟩
      change MZVTranscendence.mzv (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits w) =
        OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman w
      exact congrArg Complex.ofReal (hoffman_mzv_eq _).symm
    · rintro ⟨w, rfl⟩
      refine ⟨w.1.map (· == 2), ?_, ?_⟩
      · change (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits (w.1.map (· == 2))).sum = n
        rw [digits_map_beq w.1 w.2.1]
        exact w.2.2
      · change (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzv
          (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits (w.1.map (· == 2))) : ℂ) =
          MZVTranscendence.mzv w.1
        rw [digits_map_beq w.1 w.2.1]
        exact congrArg Complex.ofReal (hoffman_mzv_eq w.1)
  · have hcomp : (fun w : MZVTranscendence.AllHoffmanWord => MZVTranscendence.mzv w.1) =
        OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman ∘ hoffmanWordEquiv.symm := by
      ext w
      change MZVTranscendence.mzv w.1 =
        (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzv
          (OAI.NumberTheory.Transcendence.MixedTate.Hoffman.digits (w.1.map (· == 2))) : ℂ)
      rw [digits_map_beq w.1 w.2]
      exact congrArg Complex.ofReal (hoffman_mzv_eq w.1).symm
    rw [hcomp]
    exact hli.comp hoffmanWordEquiv.symm hoffmanWordEquiv.symm.injective

theorem hoffmanBasisAlg_bridge : MZVTranscendence.OAI.HoffmanBasisAlg :=
  hoffmanBasis_of_over OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg

theorem hoffmanBasisRat_bridge : MZVTranscendence.OAI.HoffmanBasisRat :=
  hoffmanBasis_of_over OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat

theorem verified_oeis_a114362 (n : ℕ) (hn_gt_one : 1 < n) (hn_odd : Odd n) :
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re) :=
  FormalConjecturesProofs.OeisA114362.conjecture1
    algebraicIndependentPiOddZeta_bridge n hn_gt_one hn_odd

theorem verified_transcendental_three :
    Transcendental ℚ (riemannZeta 3) :=
  FormalConjecturesProofs.RiemannZetaValues.transcendental_three
    algebraicIndependentPiOddZeta_bridge

theorem verified_mzv_transcendental {s : List ℕ}
    (hs : MZVTranscendence.IsAdmissible s) (hne : s ≠ []) :
    Transcendental ℚ (MZVTranscendence.mzv s) :=
  MZVTranscendence.mzv_transcendental hoffmanBasisAlg_bridge hs hne

theorem verified_mzvSpace_rat_finrank (n : ℕ) :
    Module.finrank ℚ (MZVTranscendence.mzvSpace ℚ n) = MZVTranscendence.zagierDim n :=
  MZVTranscendence.mzvSpace_rat_finrank hoffmanBasisRat_bridge n

theorem verified_exists_irreducible_hoffman_weight_eight :
    MZVTranscendence.mzv [2, 3, 3] ∉ Algebra.adjoin MZVTranscendence.qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) ∨
      MZVTranscendence.mzv [3, 2, 3] ∉ Algebra.adjoin MZVTranscendence.qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) ∨
      MZVTranscendence.mzv [3, 3, 2] ∉ Algebra.adjoin MZVTranscendence.qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) :=
  IrreducibleMZVWeight8.exists_irreducible_hoffman_weight_eight
    hoffmanBasisAlg_bridge algebraicIndependentPiOddZeta_bridge

end HoffmanBasisBridge

/-! ## 6. CurvePeriodApproximation & PiPolynomialApproximation → `MahlerClassificationPi`, `LogAndEllipticCurvePeriods`, `DirichletAndOddZetaDiophantine` -/

section CurvePeriodAndPiBridge

private lemma curvePeriodApprox_iteratedIntegral_eq {A : Type} (c : ℝ → A → ℂ)
    (l : List (List (A × A))) (t : ℝ) :
    OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral c l t =
      MahlerClassificationPi.OAI.CurvePeriods.iteratedIntegral c l t := by
  induction l generalizing t with
  | nil => rfl
  | cons ω l ih =>
    simp only [OAI.NumberTheory.Transcendence.CurvePeriods.iteratedIntegral,
      MahlerClassificationPi.OAI.CurvePeriods.iteratedIntegral, ih]

theorem curvePeriodApprox_field_eq :
    OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField =
      MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField := by
  unfold OAI.NumberTheory.Transcendence.CurvePeriods.curvePeriodField
    MahlerClassificationPi.OAI.CurvePeriods.curvePeriodField
  simp_rw [curvePeriodApprox_iteratedIntegral_eq]

theorem curvePeriods_irrationality_bridge :
    MahlerClassificationPi.OAI.CurvePeriods.irrationality_exponent := by
  intro ξ hξ hi
  rw [← curvePeriodApprox_field_eq] at hξ
  exact OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent ξ hξ hi

theorem curvePeriods_polyApprox_bridge :
    MahlerClassificationPi.OAI.CurvePeriods.polynomial_approximation := by
  intro ξ hξ ht d hd ε hε
  rw [← curvePeriodApprox_field_eq] at hξ
  exact OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation ξ hξ ht d hd ε hε

theorem curvePeriods_simApprox_bridge :
    MahlerClassificationPi.OAI.CurvePeriods.simultaneous_approximation := by
  intro ξ hξ ht d hd ε hε
  rw [← curvePeriodApprox_field_eq] at hξ
  exact OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation ξ hξ ht d hd ε hε

theorem pi_polyApprox_bridge :
    MahlerClassificationPi.OAI.PiApproximation.polynomial_approximation :=
  OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation

theorem verified_pi_isSNumberOfTypeOne :
    MahlerClassificationPi.IsSNumberOfTypeOne Real.pi :=
  MahlerClassificationPi.pi_isSNumberOfTypeOne pi_polyApprox_bridge

theorem verified_irrationality_exponent_log_two :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in Filter.atTop, ∃ m : ℤ,
      Real.log 2 ≠ m / n ∧ |Real.log 2 - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  LogAndEllipticCurvePeriods.irrationality_exponent_log_two
    schanuel_bridge curvePeriods_irrationality_bridge

theorem verified_mahler_classification_log_two :
    MahlerClassificationPi.mahlerClass (Real.log 2) = .S ∧
      MahlerClassificationPi.mahlerType (Real.log 2) = 1 ∧
      MahlerClassificationPi.mahlerMu (Real.log 2) = ⊤ ∧
      (∀ d ≥ 1, MahlerClassificationPi.mahlerExpo (Real.log 2) d = (d : EReal)) ∧
      ¬ Liouville (Real.log 2) :=
  LogAndEllipticCurvePeriods.mahler_classification_log_two
    schanuel_bridge curvePeriods_polyApprox_bridge

theorem verified_dirichletL_irrationality_exponent_two
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hne : χ ≠ 1) (him : (χ.LFunction 1).im = 0) :
    (⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in Filter.atTop, ∃ m : ℤ,
      (χ.LFunction 1).re ≠ m / n ∧ |(χ.LFunction 1).re - m / n| < n ^ (-w)), (w : EReal)) = 2 :=
  DirichletAndOddZetaDiophantine.dirichletL_irrationality_exponent_two
    dirichletL_algIndepLogs_bridge curvePeriods_irrationality_bridge hprim hne him

end CurvePeriodAndPiBridge

/-! ## 7. PadicSchanuel → `PadicLindemannBaker`, `ExponentialGraphTransversality`, `ExpPolySimpleRoots` -/

section PadicSchanuelBridge

theorem padicSchanuel_trdeg_bridge :
    PadicLindemannBaker.OAI.trdeg_ge_rationalRank :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank

theorem padicSchanuel_epsr_bridge :
    ExpPolySimpleRoots.OAI.PadicSchanuel :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.trdeg_ge_rationalRank

theorem padicFinrankSpanDiscrepancy_egt_bridge :
    ExponentialGraphTransversality.OAI.PadicFinrankSpanDiscrepancy := by
  intro p hp n z hz_rad hz_lin
  have h := OAI.NumberTheory.Transcendence.PadicSchanuel.finrank_span_discrepancy p n z hz_rad
  have hspan :
      Submodule.span ℂ_[p] (Set.range (ExponentialGraphTransversality.OAI.padicExpDiscrepancy p ∘ z)) =
      Submodule.span ℂ_[p] (Set.range (OAI.NumberTheory.Transcendence.PadicSchanuel.discrepancy ∘ z)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hneg : ExponentialGraphTransversality.OAI.padicExpDiscrepancy p (z i) =
          -(OAI.NumberTheory.Transcendence.PadicSchanuel.discrepancy (z i)) := by
        simp [ExponentialGraphTransversality.OAI.padicExpDiscrepancy,
          OAI.NumberTheory.Transcendence.PadicSchanuel.discrepancy,
          ExponentialGraphTransversality.OAI.padicExp, sub_eq_neg_add]
      dsimp only [Function.comp_apply]
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hneg : OAI.NumberTheory.Transcendence.PadicSchanuel.discrepancy (z i) =
          -(ExponentialGraphTransversality.OAI.padicExpDiscrepancy p (z i)) := by
        simp [ExponentialGraphTransversality.OAI.padicExpDiscrepancy,
          OAI.NumberTheory.Transcendence.PadicSchanuel.discrepancy,
          ExponentialGraphTransversality.OAI.padicExp, sub_eq_neg_add]
      dsimp only [Function.comp_apply]
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hspan, h]
  unfold OAI.NumberTheory.Transcendence.PadicSchanuel.rationalRank
  rw [finrank_span_eq_card hz_lin, Fintype.card_fin]

theorem padicFinrankSpanDiscrepancy_epsr_bridge :
    ExpPolySimpleRoots.OAI.PadicFinrankSpanDiscrepancy :=
  padicFinrankSpanDiscrepancy_egt_bridge

theorem verified_padic_lindemann_weierstrass {p : ℕ} [Fact p.Prime] {r : ℕ}
    (α : Fin r → ℂ_[p]) (hα_alg : ∀ i, IsAlgebraic ℚ (α i))
    (hα_rad : ∀ i, ‖α i‖ < PadicLindemannBaker.OAI.expRadius p)
    (hα_lin : LinearIndependent ℚ α) :
    AlgebraicIndependent (PadicLindemannBaker.OAI.cpAlg p)
      (PadicLindemannBaker.OAI.padicExp ∘ α) :=
  PadicLindemannBaker.padic_lindemann_weierstrass
    padicSchanuel_trdeg_bridge α hα_alg hα_rad hα_lin

theorem verified_padic_exp_graph_transversality
    {p : ℕ} [Fact p.Prime] {n : ℕ} (z : Fin n → ℂ_[p])
    (hz_rad : ∀ i, ‖z i‖ < ExponentialGraphTransversality.OAI.expRadius p)
    (hz_lin : LinearIndependent ℚ z)
    (P : MvPolynomial (Fin n ⊕ Fin n) (ExponentialGraphTransversality.OAI.cpAlg p))
    (hP_zero : MvPolynomial.aeval (Sum.elim z (ExponentialGraphTransversality.OAI.padicExp ∘ z)) P = 0)
    (hP_grad : ∃ j : Fin n ⊕ Fin n,
      MvPolynomial.aeval (Sum.elim z (ExponentialGraphTransversality.OAI.padicExp ∘ z))
        (MvPolynomial.pderiv j P) ≠ 0) :
    ∃ i : Fin n,
      MvPolynomial.aeval (Sum.elim z (ExponentialGraphTransversality.OAI.padicExp ∘ z))
          (MvPolynomial.pderiv (Sum.inl i) P) +
        ExponentialGraphTransversality.OAI.padicExp (z i) *
          MvPolynomial.aeval (Sum.elim z (ExponentialGraphTransversality.OAI.padicExp ∘ z))
            (MvPolynomial.pderiv (Sum.inr i) P) ≠ 0 :=
  ExponentialGraphTransversality.padic_exp_graph_transversality
    padicFinrankSpanDiscrepancy_egt_bridge z hz_rad hz_lin P hP_zero hP_grad

theorem verified_padic_exp_poly_no_repeated_root
    {p : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin 2) (ExpPolySimpleRoots.OAI.cpAlg p))
    (hP_ne : P ≠ 0) (hP_sq : Squarefree P)
    {z₀ : ℂ_[p]} (hz₀ : z₀ ≠ 0) (hz₀_rad : ‖z₀‖ < ExpPolySimpleRoots.OAI.expRadius p)
    (hroot : MvPolynomial.aeval ![z₀, ExpPolySimpleRoots.OAI.padicExp z₀] P = 0) :
    MvPolynomial.aeval ![z₀, ExpPolySimpleRoots.OAI.padicExp z₀] (MvPolynomial.pderiv 0 P) +
      ExpPolySimpleRoots.OAI.padicExp z₀ *
        MvPolynomial.aeval ![z₀, ExpPolySimpleRoots.OAI.padicExp z₀] (MvPolynomial.pderiv 1 P) ≠ 0 :=
  ExpPolySimpleRoots.padic_exp_poly_no_repeated_root
    padicFinrankSpanDiscrepancy_epsr_bridge padicSchanuel_epsr_bridge P hP_ne hP_sq hz₀ hz₀_rad hroot

end PadicSchanuelBridge

/-! ## 8. ExactFourier → `MatrixRigidity`, `DepthDLinearCircuits`, `RealHartleyAndHadamardComplexity`, `SystematicDataStructures`, `PolyMultLowerBound` -/

section ExactFourierBridge

private noncomputable def toOAIBinaryGate {K W : Type*}
    (g : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.BinaryGate K W) :
    OAI.LinearAlgebra.FiniteFourier.BinaryGate K W :=
  ⟨g.left, g.right, g.leftCoeff, g.rightCoeff⟩

private noncomputable def ofOAIBinaryGate {K W : Type*}
    (g : OAI.LinearAlgebra.FiniteFourier.BinaryGate K W) :
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.BinaryGate K W :=
  ⟨g.left, g.right, g.leftCoeff, g.rightCoeff⟩

private def toOAIReadout {K W : Type*} :
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Readout K W →
      OAI.LinearAlgebra.FiniteFourier.Readout K W
  | .zero => OAI.LinearAlgebra.FiniteFourier.Readout.zero
  | .scaled c w => OAI.LinearAlgebra.FiniteFourier.Readout.scaled c w

private def ofOAIReadout {K W : Type*} :
    OAI.LinearAlgebra.FiniteFourier.Readout K W →
      MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Readout K W
  | .zero => MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Readout.zero
  | .scaled c w => MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Readout.scaled c w

private noncomputable def toOAIProgram {K I : Type*} :
    {r : ℕ} → MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Program K I r →
      OAI.LinearAlgebra.FiniteFourier.Program K I r
  | _, .nil => .nil
  | _, .step p g => .step (toOAIProgram p) (toOAIBinaryGate g)

private noncomputable def ofOAIProgram {K I : Type*} :
    {r : ℕ} → OAI.LinearAlgebra.FiniteFourier.Program K I r →
      MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Program K I r
  | _, .nil => .nil
  | _, .step p g => .step (ofOAIProgram p) (ofOAIBinaryGate g)

private lemma toOAIProgram_value {K I : Type*} [Semiring K] :
    ∀ {r : ℕ} (p : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Program K I r) (x : I → K),
      (toOAIProgram p).value x = p.value x
  | _, .nil, _ => rfl
  | _, .step p g, x => by
    ext j
    induction j using Fin.cases with
    | zero =>
      simp [toOAIProgram, OAI.LinearAlgebra.FiniteFourier.Program.value,
        MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Program.value,
        OAI.LinearAlgebra.FiniteFourier.BinaryGate.eval,
        MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.BinaryGate.eval,
        toOAIBinaryGate, toOAIProgram_value p x]
    | succ j =>
      simp [toOAIProgram, OAI.LinearAlgebra.FiniteFourier.Program.value,
        MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Program.value,
        toOAIProgram_value p x]

private lemma ofOAIProgram_value {K I : Type*} [Semiring K] :
    ∀ {r : ℕ} (p : OAI.LinearAlgebra.FiniteFourier.Program K I r) (x : I → K),
      (ofOAIProgram p).value x = p.value x
  | _, .nil, _ => rfl
  | _, .step p g, x => by
    ext j
    induction j using Fin.cases with
    | zero =>
      simp [ofOAIProgram, OAI.LinearAlgebra.FiniteFourier.Program.value,
        MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Program.value,
        OAI.LinearAlgebra.FiniteFourier.BinaryGate.eval,
        MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.BinaryGate.eval,
        ofOAIBinaryGate, ofOAIProgram_value p x]
    | succ j =>
      simp [ofOAIProgram, OAI.LinearAlgebra.FiniteFourier.Program.value,
        MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Program.value,
        ofOAIProgram_value p x]

private noncomputable def toOAICircuit {K I O : Type*} {s : ℕ}
    (c : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Circuit K I O s) :
    OAI.LinearAlgebra.FiniteFourier.Circuit K I O s :=
  ⟨toOAIProgram c.program, fun o => toOAIReadout (c.output o)⟩

private noncomputable def ofOAICircuit {K I O : Type*} {s : ℕ}
    (c : OAI.LinearAlgebra.FiniteFourier.Circuit K I O s) :
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Circuit K I O s :=
  ⟨ofOAIProgram c.program, fun o => ofOAIReadout (c.output o)⟩

private lemma toOAICircuit_matrix {K I O : Type*} [Semiring K] {s : ℕ}
    (c : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Circuit K I O s) :
    (toOAICircuit c).matrix = c.matrix := by
  ext o i
  simp only [OAI.LinearAlgebra.FiniteFourier.Circuit.matrix,
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Circuit.matrix,
    OAI.LinearAlgebra.FiniteFourier.Circuit.eval,
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Circuit.eval,
    toOAICircuit, toOAIProgram_value]
  cases c.output o <;> rfl

private lemma ofOAICircuit_matrix {K I O : Type*} [Semiring K] {s : ℕ}
    (c : OAI.LinearAlgebra.FiniteFourier.Circuit K I O s) :
    (ofOAICircuit c).matrix = c.matrix := by
  ext o i
  simp only [OAI.LinearAlgebra.FiniteFourier.Circuit.matrix,
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Circuit.matrix,
    OAI.LinearAlgebra.FiniteFourier.Circuit.eval,
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Circuit.eval,
    ofOAICircuit, ofOAIProgram_value]
  cases c.output o <;> rfl

private lemma realizableAtMost_iff {K I O : Type*} [Semiring K]
    (M : Matrix O I K) (S : ℕ) :
    OAI.LinearAlgebra.FiniteFourier.RealizableAtMost M S ↔
      MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.RealizableAtMost M S := by
  constructor
  · rintro ⟨s, hs, c, rfl⟩
    exact ⟨s, hs, ofOAICircuit c, ofOAICircuit_matrix c⟩
  · rintro ⟨s, hs, c, rfl⟩
    exact ⟨s, hs, toOAICircuit c, toOAICircuit_matrix c⟩

private lemma complexity_eq {K I O : Type*} [Semiring K] [Fintype I] [Fintype O]
    (M : Matrix O I K) :
    OAI.LinearAlgebra.FiniteFourier.complexity M =
      MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.complexity M := by
  unfold OAI.LinearAlgebra.FiniteFourier.complexity
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.complexity
  congr 1
  ext n
  exact realizableAtMost_iff M n

private noncomputable def toOAIFeedback {K I O : Type*} {s : ℕ}
    (F : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Feedback K I O s) :
    OAI.LinearAlgebra.FiniteFourier.Feedback K I O s :=
  ⟨fun i => toOAIBinaryGate (F.equation i), fun o => toOAIReadout (F.output o)⟩

private lemma toOAIFeedback_readRow {K W : Type*} [Field K]
    (r : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Readout K W) :
    OAI.LinearAlgebra.FiniteFourier.Feedback.readRow (toOAIReadout r) =
      MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Feedback.readRow r := by
  cases r <;> rfl

private lemma toOAIFeedback_realizes {K I O : Type*} [Field K] {s : ℕ}
    (F : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.Feedback K I O s) (M : Matrix O I K) :
    F.Realizes M → (toOAIFeedback F).Realizes M := by
  rintro ⟨hreg, hmat⟩
  have hst : (toOAIFeedback F).stateMatrix = F.stateMatrix := rfl
  have hin : (toOAIFeedback F).inputMatrix = F.inputMatrix := rfl
  have hrs : (toOAIFeedback F).readState = F.readState := by
    ext o j; exact congrFun (toOAIFeedback_readRow (F.output o)) (.inr j)
  have hri : (toOAIFeedback F).readInput = F.readInput := by
    ext o j; exact congrFun (toOAIFeedback_readRow (F.output o)) (.inl j)
  refine ⟨?_, ?_⟩
  · change (1 - (toOAIFeedback F).stateMatrix).det ≠ 0
    rwa [hst]
  · change (toOAIFeedback F).readInput +
        (toOAIFeedback F).readState * (1 - (toOAIFeedback F).stateMatrix)⁻¹ *
          (toOAIFeedback F).inputMatrix = M
    rwa [hst, hin, hrs, hri]

private lemma feedbackAtMost_to_oai {K I O : Type*} [Field K]
    {A : Matrix O I K} {S : ℕ} :
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.FeedbackAtMost A S →
      OAI.LinearAlgebra.FiniteFourier.FeedbackAtMost A S := by
  rintro ⟨s, hs, F, hF⟩
  exact ⟨s, hs, toOAIFeedback F, toOAIFeedback_realizes F A hF⟩

private lemma jointErrorBorderAtMost_to_oai {K I O : Type*} [Field K] [Fintype I] [Fintype O]
    {M : Matrix O I K} {S : ℕ} {r b : ℝ} :
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.JointErrorBorderAtMost M S r b →
      OAI.LinearAlgebra.FiniteFourier.JointErrorBorderAtMost M S r b := by
  intro h p hp
  refine h p fun A B Z hA hB hZ => hp A B Z (feedbackAtMost_to_oai hA) hB hZ

private def toOAIFourierBlock {K : Type v} [Field K] {n : ℕ}
    (B : MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.FourierBlock.{u, v} K n) :
    OAI.LinearAlgebra.FiniteFourier.FourierBlock.{u, v} K n where
  G := B.G
  group := B.group
  finiteGroup := B.finiteGroup
  admissible := B.admissible
  points := B.points
  frequencies := B.frequencies
  inverse := B.inverse

private lemma batchMatrix_toOAI {K : Type v} [Field K] {n J : ℕ}
    (B : Fin J → MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.FourierBlock.{u, v} K n) :
    OAI.LinearAlgebra.FiniteFourier.batchMatrix (fun j => toOAIFourierBlock (B j)) =
      MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.batchMatrix B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [OAI.LinearAlgebra.FiniteFourier.batchMatrix,
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.batchMatrix,
    Matrix.blockDiagonal_apply]
  split_ifs with hj
  · subst hj
    by_cases hinv : (B j₁).inverse = true <;>
      simp [OAI.LinearAlgebra.FiniteFourier.FourierBlock.matrix,
        MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.FourierBlock.matrix,
        toOAIFourierBlock, hinv] <;>
      rfl
  · rfl

theorem batchedFourierComplexity_bridge :
    MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.BatchedFourierComplexityTheorem.{u, v} := by
  obtain ⟨c, β, η, hc, hβ, hη, hEps⟩ :=
    OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity.{u, v}
  refine ⟨c, β, η, hc, hβ, hη, fun ε hε => ?_⟩
  obtain ⟨C, hC, hBound⟩ := hEps ε hε
  refine ⟨C, hC, fun {J n} K _ B hJ hn => ?_⟩
  have h := hBound K (fun j => toOAIFourierBlock (B j)) hJ hn
  dsimp only at h ⊢
  rw [batchMatrix_toOAI, complexity_eq] at h
  refine ⟨h.1, fun S hS => h.2 S (jointErrorBorderAtMost_to_oai hS)⟩

theorem verified_complex_dft_rigid :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ¬ MatrixRigidity.BorderRankSupportAtMost (MatrixRigidity.complexDFTMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) ∧
          MatrixRigidity.IsRigidAt (MatrixRigidity.complexDFTMatrix n) (β * n)
            (η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) :=
  MatrixRigidity.complex_dft_rigid batchedFourierComplexity_bridge

theorem verified_discreteHartley_depth_d_lower_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ C : DepthDLinearCircuits.LayeredLinearCircuit ℝ (Fin n) (Fin n) d,
          C.transfer = MatrixRigidity.discreteHartleyMatrix n →
          c * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / (8 * (d : ℝ))) ≤ (C.wireCount : ℝ) :=
  DepthDLinearCircuits.discreteHartley_depth_d_lower_bound batchedFourierComplexity_bridge hd

theorem verified_dht_real_lower_bound :
    ∃ c > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n →
      c * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤
        (MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.complexity
          (MatrixRigidity.discreteHartleyMatrix n) : ℝ) :=
  RealHartleyAndHadamardComplexity.dht_real_lower_bound batchedFourierComplexity_bridge

theorem verified_walshHadamard_exact_real :
    (∃ c > (0 : ℝ), ∀ {J k : ℕ}, 1 ≤ J → 1 ≤ k →
      c * (J * (2 ^ k : ℕ)) * Real.sqrt (k : ℝ) ≤
        (MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.complexity
          (RealHartleyAndHadamardComplexity.batchedMatrix (J := J)
            (MatrixRigidity.walshHadamardMatrix k ℝ)) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ {J k : ℕ}, 1 ≤ J → 1 ≤ k →
      (MatrixRigidity.OAI.LinearAlgebra.FiniteFourier.complexity
        (RealHartleyAndHadamardComplexity.batchedMatrix (J := J)
          (MatrixRigidity.walshHadamardMatrix k ℝ)) : ℝ) ≤
        C * (J * (2 ^ k : ℕ)) * (1 + (k : ℝ)) ^ ((1 : ℝ) / 2 + ε)) :=
  RealHartleyAndHadamardComplexity.walshHadamard_exact_real batchedFourierComplexity_bridge

theorem verified_discreteHartley_nonlinearSystematic_lower_bound :
    ∃ β η : ℝ, 0 < β ∧ 0 < η ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {r : ℕ}
          (ds : SystematicDataStructures.DifferentiableSystematicDataStructure ℝ (Fin n) (Fin n) r),
          (r : ℝ) ≤ β * n → ds.RealizesOn (MatrixRigidity.discreteHartleyMatrix n) →
          ∀ {x₀ : Fin n → ℝ}, ds.DifferentiableAtPoint x₀ →
          η * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < (ds.totalProbes : ℝ) ∧
            η * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) < ds.averageProbes :=
  SystematicDataStructures.discreteHartley_nonlinearSystematic_lower_bound
    batchedFourierComplexity_bridge

theorem verified_single_polyMul_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {s₁ s₂ m s₃ : ℕ}
          (C : PolyMultLowerBound.BilinearCircuit ℂ (Fin n) (Fin n) (Fin (2 * n - 1)) s₁ s₂ m s₃),
          C.Computes (PolyMultLowerBound.polyMul n) →
          c * (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤ (C.size : ℝ) :=
  PolyMultLowerBound.single_polyMul_lower_bound batchedFourierComplexity_bridge

end ExactFourierBridge

/-! ## 9. MatrixExponent → `TuckerExponent`, `BaurStrassenDetInv` -/

section MatrixExponentBridge

private def toOAIMatGate {F Input Register : Type*} :
    TuckerExponent.OAI.Gate F Input Register →
      OAI.MatrixMultiplication.Arithmetic.Gate F Input Register
  | .constant c => .constant c
  | .input i => .input i
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b

private def ofOAIMatGate {F Input Register : Type*} :
    OAI.MatrixMultiplication.Arithmetic.Gate F Input Register →
      TuckerExponent.OAI.Gate F Input Register
  | .constant c => .constant c
  | .input i => .input i
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b

private lemma toOAIMatGate_cost {F Input Register : Type*}
    (g : TuckerExponent.OAI.Gate F Input Register) :
    (toOAIMatGate g).cost = g.cost := by
  cases g <;> rfl

private lemma ofOAIMatGate_cost {F Input Register : Type*}
    (g : OAI.MatrixMultiplication.Arithmetic.Gate F Input Register) :
    (ofOAIMatGate g).cost = g.cost := by
  cases g <;> rfl

private def toOAIMatProgram {F Input : Type*} :
    {r : ℕ} → TuckerExponent.OAI.Program F Input r →
      OAI.MatrixMultiplication.Arithmetic.Program F Input r
  | _, .nil => .nil
  | _, .step p g => .step (toOAIMatProgram p) (toOAIMatGate g)

private def ofOAIMatProgram {F Input : Type*} :
    {r : ℕ} → OAI.MatrixMultiplication.Arithmetic.Program F Input r →
      TuckerExponent.OAI.Program F Input r
  | _, .nil => .nil
  | _, .step p g => .step (ofOAIMatProgram p) (ofOAIMatGate g)

private lemma toOAIMatProgram_cost {F Input : Type*} :
    ∀ {r : ℕ} (p : TuckerExponent.OAI.Program F Input r),
      (toOAIMatProgram p).cost = p.cost
  | _, .nil => rfl
  | _, .step p g => by
    simp [toOAIMatProgram, OAI.MatrixMultiplication.Arithmetic.Program.cost,
      TuckerExponent.OAI.Program.cost, toOAIMatProgram_cost p, toOAIMatGate_cost g]

private lemma ofOAIMatProgram_cost {F Input : Type*} :
    ∀ {r : ℕ} (p : OAI.MatrixMultiplication.Arithmetic.Program F Input r),
      (ofOAIMatProgram p).cost = p.cost
  | _, .nil => rfl
  | _, .step p g => by
    simp [ofOAIMatProgram, OAI.MatrixMultiplication.Arithmetic.Program.cost,
      TuckerExponent.OAI.Program.cost, ofOAIMatProgram_cost p, ofOAIMatGate_cost g]

private lemma toOAIMat_registerPolynomial {F I : Type*} [CommRing F] :
    ∀ {r : ℕ} (p : TuckerExponent.OAI.Program F I r),
      OAI.LinearAlgebra.SpectralBooks.registerPolynomial (toOAIMatProgram p) =
        TuckerExponent.OAI.registerPolynomial p
  | _, .nil => rfl
  | _, .step p g => by
    ext j
    induction j using Fin.cases with
    | zero =>
      simp only [toOAIMatProgram, OAI.LinearAlgebra.SpectralBooks.registerPolynomial,
        TuckerExponent.OAI.registerPolynomial, Fin.cases_zero, toOAIMat_registerPolynomial p]
      cases g <;> rfl
    | succ j =>
      simp [toOAIMatProgram, OAI.LinearAlgebra.SpectralBooks.registerPolynomial,
        TuckerExponent.OAI.registerPolynomial, toOAIMat_registerPolynomial p]

private lemma ofOAIMat_registerPolynomial {F I : Type*} [CommRing F] :
    ∀ {r : ℕ} (p : OAI.MatrixMultiplication.Arithmetic.Program F I r),
      TuckerExponent.OAI.registerPolynomial (ofOAIMatProgram p) =
        OAI.LinearAlgebra.SpectralBooks.registerPolynomial p
  | _, .nil => rfl
  | _, .step p g => by
    ext j
    induction j using Fin.cases with
    | zero =>
      simp only [ofOAIMatProgram, OAI.LinearAlgebra.SpectralBooks.registerPolynomial,
        TuckerExponent.OAI.registerPolynomial, Fin.cases_zero, ofOAIMat_registerPolynomial p]
      cases g <;> rfl
    | succ j =>
      simp [ofOAIMatProgram, OAI.LinearAlgebra.SpectralBooks.registerPolynomial,
        TuckerExponent.OAI.registerPolynomial, ofOAIMat_registerPolynomial p]

private def toOAIMatAlg {F : Type*} {a b c : ℕ}
    (P : TuckerExponent.OAI.MatrixAlgorithm F a b c) :
    OAI.MatrixMultiplication.Arithmetic.MatrixAlgorithm F a b c :=
  ⟨P.registers, toOAIMatProgram P.program, P.output⟩

private def ofOAIMatAlg {F : Type*} {a b c : ℕ}
    (P : OAI.MatrixMultiplication.Arithmetic.MatrixAlgorithm F a b c) :
    TuckerExponent.OAI.MatrixAlgorithm F a b c :=
  ⟨P.registers, ofOAIMatProgram P.program, P.output⟩

private lemma formalAdmissibleExponent_iff (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) :
    TuckerExponent.OAI.FormalAdmissibleExponent F w12 w23 w31 τ ↔
      OAI.LinearAlgebra.SpectralBooks.FormalAdmissibleExponent F w12 w23 w31 τ := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hN⟩ := h ε hε
    refine ⟨C, hC, fun N hN1 => ?_⟩
    obtain ⟨P, hPcorr, hPcost⟩ := hN N hN1
    refine ⟨toOAIMatAlg P, ?_, ?_⟩
    · intro i k
      change OAI.LinearAlgebra.SpectralBooks.registerPolynomial
          (toOAIMatProgram P.program) (P.output i k) =
        ∑ j, MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k))
      rw [toOAIMat_registerPolynomial]
      exact hPcorr i k
    · change ((toOAIMatProgram P.program).cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)
      rw [toOAIMatProgram_cost]
      exact hPcost
  · intro h ε hε
    obtain ⟨C, hC, hN⟩ := h ε hε
    refine ⟨C, hC, fun N hN1 => ?_⟩
    obtain ⟨P, hPcorr, hPcost⟩ := hN N hN1
    refine ⟨ofOAIMatAlg P, ?_, ?_⟩
    · intro i k
      change TuckerExponent.OAI.registerPolynomial
          (ofOAIMatProgram P.program) (P.output i k) =
        ∑ j, MvPolynomial.X (Sum.inl (i, j)) * MvPolynomial.X (Sum.inr (j, k))
      rw [ofOAIMat_registerPolynomial]
      exact hPcorr i k
    · change ((ofOAIMatProgram P.program).cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)
      rw [ofOAIMatProgram_cost]
      exact hPcost

private lemma formalOmega_eq (F : Type*) [Field F] (w12 w23 w31 : ℝ) :
    TuckerExponent.OAI.formalOmega F w12 w23 w31 =
      OAI.LinearAlgebra.SpectralBooks.formalOmega F w12 w23 w31 := by
  unfold TuckerExponent.OAI.formalOmega OAI.LinearAlgebra.SpectralBooks.formalOmega
  congr 1
  ext τ
  exact formalAdmissibleExponent_iff F w12 w23 w31 τ

theorem rectangularExponentFormula_bridge :
    TuckerExponent.OAI.RectangularExponentFormula.{u} := by
  intro F _ a b c
  rw [formalOmega_eq]
  exact OAI.LinearAlgebra.SpectralBooks.rectangular_exponent F a b c

theorem squareExponentFormula_bridge :
    BaurStrassenDetInv.SquareExponentFormula.{u} := by
  intro F _
  change TuckerExponent.OAI.formalOmega F 1 1 1 = 9 / 4
  rw [formalOmega_eq]
  exact OAI.LinearAlgebra.SpectralBooks.square_exponent F

theorem verified_tucker_exponent_eq (F : Type u) [Field F] {k m : ℕ}
    (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hm : m ≤ k) :
    TuckerExponent.tuckerExponent F k m = (k : ℝ) + 1 / (4 * ((k : ℝ) - 1)) :=
  TuckerExponent.tucker_exponent_eq rectangularExponentFormula_bridge F hk hm1 hm

theorem verified_omega_det_eq (F : Type u) [Field F] :
    BaurStrassenDetInv.omegaDet F = 9 / 4 :=
  BaurStrassenDetInv.omega_det_eq F squareExponentFormula_bridge

theorem verified_omega_inv_eq (F : Type u) [Field F] :
    BaurStrassenDetInv.omegaInv F = 9 / 4 :=
  BaurStrassenDetInv.omega_inv_eq F squareExponentFormula_bridge

theorem verified_omega_solve_eq (F : Type u) [Field F] :
    BaurStrassenDetInv.omegaSolve F = 9 / 4 :=
  BaurStrassenDetInv.omega_solve_eq F squareExponentFormula_bridge

end MatrixExponentBridge

/-! ## 10. ArithmeticHierarchy → `DetNotInVF` -/

section ArithmeticHierarchyBridge

private def toOAIExpr {F I : Type*} :
    DetNotInVF.OAI.MatrixMultiplication.Arithmetic.Expression F I →
      OAI.MatrixMultiplication.Arithmetic.Expression F I
  | .constant c => .constant c
  | .input i => .input i
  | .add e f => .add (toOAIExpr e) (toOAIExpr f)
  | .sub e f => .sub (toOAIExpr e) (toOAIExpr f)
  | .mul e f => .mul (toOAIExpr e) (toOAIExpr f)

private def ofOAIExpr {F I : Type*} :
    OAI.MatrixMultiplication.Arithmetic.Expression F I →
      DetNotInVF.OAI.MatrixMultiplication.Arithmetic.Expression F I
  | .constant c => .constant c
  | .input i => .input i
  | .add e f => .add (ofOAIExpr e) (ofOAIExpr f)
  | .sub e f => .sub (ofOAIExpr e) (ofOAIExpr f)
  | .mul e f => .mul (ofOAIExpr e) (ofOAIExpr f)

private lemma toOAIExpr_cost {F I : Type*}
    (e : DetNotInVF.OAI.MatrixMultiplication.Arithmetic.Expression F I) :
    (toOAIExpr e).cost = e.cost := by
  induction e <;> simp [toOAIExpr, OAI.MatrixMultiplication.Arithmetic.Expression.cost,
    DetNotInVF.OAI.MatrixMultiplication.Arithmetic.Expression.cost, *]

private lemma ofOAIExpr_cost {F I : Type*}
    (e : OAI.MatrixMultiplication.Arithmetic.Expression F I) :
    (ofOAIExpr e).cost = e.cost := by
  induction e <;> simp [ofOAIExpr, OAI.MatrixMultiplication.Arithmetic.Expression.cost,
    DetNotInVF.OAI.MatrixMultiplication.Arithmetic.Expression.cost, *]

private lemma toOAIExpr_poly {F I : Type*} [Field F]
    (e : DetNotInVF.OAI.MatrixMultiplication.Arithmetic.Expression F I) :
    OAI.LinearAlgebra.SpectralBooks.expressionPolynomial (toOAIExpr e) =
      DetNotInVF.OAI.LinearAlgebra.SpectralBooks.expressionPolynomial e := by
  induction e <;> simp [toOAIExpr, OAI.LinearAlgebra.SpectralBooks.expressionPolynomial,
    DetNotInVF.OAI.LinearAlgebra.SpectralBooks.expressionPolynomial, *]

private lemma ofOAIExpr_poly {F I : Type*} [Field F]
    (e : OAI.MatrixMultiplication.Arithmetic.Expression F I) :
    DetNotInVF.OAI.LinearAlgebra.SpectralBooks.expressionPolynomial (ofOAIExpr e) =
      OAI.LinearAlgebra.SpectralBooks.expressionPolynomial e := by
  induction e <;> simp [ofOAIExpr, OAI.LinearAlgebra.SpectralBooks.expressionPolynomial,
    DetNotInVF.OAI.LinearAlgebra.SpectralBooks.expressionPolynomial, *]

private def toOAIAffine {F : Type u} {σ : Type}
    (l : DetNotInVF.OAI.Hierarchy.Affine F σ) :
    OAI.Hierarchy.Affine F σ :=
  ⟨l.constant, l.coeff⟩

private def ofOAIAffine {F : Type u} {σ : Type}
    (l : OAI.Hierarchy.Affine F σ) :
    DetNotInVF.OAI.Hierarchy.Affine F σ :=
  ⟨l.constant, l.coeff⟩

private lemma toOAIAffine_poly {F : Type*} {σ : Type} [CommSemiring F] [Fintype σ]
    (l : DetNotInVF.OAI.Hierarchy.Affine F σ) :
    (toOAIAffine l).polynomial = l.polynomial := rfl

private lemma ofOAIAffine_poly {F : Type*} {σ : Type} [CommSemiring F] [Fintype σ]
    (l : OAI.Hierarchy.Affine F σ) :
    (ofOAIAffine l).polynomial = l.polynomial := rfl

private def toOAIRows {F : Type u} {σ : Type} :
    {n : ℕ} → DetNotInVF.OAI.Hierarchy.Rows F σ n → OAI.Hierarchy.Rows F σ n
  | _, .source => .source
  | _, .snoc prev edges =>
    .snoc (toOAIRows prev) (edges.map fun e => (e.1, toOAIAffine e.2))

private def ofOAIRows {F : Type u} {σ : Type} :
    {n : ℕ} → OAI.Hierarchy.Rows F σ n → DetNotInVF.OAI.Hierarchy.Rows F σ n
  | _, .source => .source
  | _, .snoc prev edges =>
    .snoc (ofOAIRows prev) (edges.map fun e => (e.1, ofOAIAffine e.2))

private lemma toOAIRows_edgeCount {F : Type*} {σ : Type} :
    ∀ {n : ℕ} (r : DetNotInVF.OAI.Hierarchy.Rows F σ n),
      (toOAIRows r).edgeCount = r.edgeCount
  | _, .source => rfl
  | _, .snoc prev edges => by
    simp [toOAIRows, OAI.Hierarchy.Rows.edgeCount, DetNotInVF.OAI.Hierarchy.Rows.edgeCount,
      toOAIRows_edgeCount prev]

private lemma ofOAIRows_edgeCount {F : Type*} {σ : Type} :
    ∀ {n : ℕ} (r : OAI.Hierarchy.Rows F σ n),
      (ofOAIRows r).edgeCount = r.edgeCount
  | _, .source => rfl
  | _, .snoc prev edges => by
    simp [ofOAIRows, OAI.Hierarchy.Rows.edgeCount, DetNotInVF.OAI.Hierarchy.Rows.edgeCount,
      ofOAIRows_edgeCount prev]

private lemma toOAIRows_values {F : Type*} {σ : Type} [CommSemiring F] [Fintype σ] :
    ∀ {n : ℕ} (r : DetNotInVF.OAI.Hierarchy.Rows F σ n),
      (toOAIRows r).values = r.values
  | _, .source => rfl
  | _, .snoc prev edges => by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [toOAIRows, OAI.Hierarchy.Rows.values, DetNotInVF.OAI.Hierarchy.Rows.values,
        Fin.lastCases_last, List.map_map]
      congr 2
      funext e
      simp [toOAIRows_values prev, toOAIAffine_poly]
    | cast i =>
      simp [toOAIRows, OAI.Hierarchy.Rows.values, DetNotInVF.OAI.Hierarchy.Rows.values,
        toOAIRows_values prev]

private lemma ofOAIRows_values {F : Type*} {σ : Type} [CommSemiring F] [Fintype σ] :
    ∀ {n : ℕ} (r : OAI.Hierarchy.Rows F σ n),
      (ofOAIRows r).values = r.values
  | _, .source => rfl
  | _, .snoc prev edges => by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [ofOAIRows, OAI.Hierarchy.Rows.values, DetNotInVF.OAI.Hierarchy.Rows.values,
        Fin.lastCases_last, List.map_map]
      congr 2
      funext e
      simp [ofOAIRows_values prev, ofOAIAffine_poly]
    | cast i =>
      simp [ofOAIRows, OAI.Hierarchy.Rows.values, DetNotInVF.OAI.Hierarchy.Rows.values,
        ofOAIRows_values prev]

private def toOAIABP {F : Type u} {σ : Type}
    (g : DetNotInVF.OAI.Hierarchy.ABP F σ) : OAI.Hierarchy.ABP F σ :=
  ⟨g.vertices, toOAIRows g.rows, g.sink⟩

private def ofOAIABP {F : Type u} {σ : Type}
    (g : OAI.Hierarchy.ABP F σ) : DetNotInVF.OAI.Hierarchy.ABP F σ :=
  ⟨g.vertices, ofOAIRows g.rows, g.sink⟩

private def toOAIPolyFamily {F : Type*} [Field F]
    (p : DetNotInVF.OAI.Hierarchy.PolynomialFamily F) :
    OAI.Hierarchy.PolynomialFamily F :=
  ⟨p.varsAt, p.finiteVariables, p.polynomials⟩

private def ofOAIPolyFamily {F : Type*} [Field F]
    (p : OAI.Hierarchy.PolynomialFamily F) :
    DetNotInVF.OAI.Hierarchy.PolynomialFamily F :=
  ⟨p.varsAt, p.finiteVariables, p.polynomials⟩

private lemma toOAIPolyFamily_left_inv {F : Type*} [Field F]
    (p : DetNotInVF.OAI.Hierarchy.PolynomialFamily F) :
    ofOAIPolyFamily (toOAIPolyFamily p) = p := rfl

private lemma toOAIPolyFamily_right_inv {F : Type*} [Field F]
    (p : OAI.Hierarchy.PolynomialFamily F) :
    toOAIPolyFamily (ofOAIPolyFamily p) = p := rfl

private lemma isVF_iff {F : Type*} [Field F]
    (p : DetNotInVF.OAI.Hierarchy.PolynomialFamily F) :
    p ∈ DetNotInVF.OAI.Hierarchy.VF F ↔ toOAIPolyFamily p ∈ OAI.Hierarchy.VF F := by
  constructor
  · rintro ⟨hpPF, f, hf_poly, hf_cost⟩
    refine ⟨⟨hpPF.1, hpPF.2⟩, fun n => toOAIExpr (f n), fun n => ?_, ?_⟩
    · change OAI.LinearAlgebra.SpectralBooks.expressionPolynomial (toOAIExpr (f n)) = p.polynomials n
      rw [toOAIExpr_poly]
      exact hf_poly n
    · rcases hf_cost with ⟨A, d, N, hN⟩
      refine ⟨A, d, N, fun n hn => ?_⟩
      change (toOAIExpr (f n)).cost ≤ A * n ^ d
      rw [toOAIExpr_cost]
      exact hN n hn
  · rintro ⟨hpPF, f, hf_poly, hf_cost⟩
    refine ⟨⟨hpPF.1, hpPF.2⟩, fun n => ofOAIExpr (f n), fun n => ?_, ?_⟩
    · change DetNotInVF.OAI.LinearAlgebra.SpectralBooks.expressionPolynomial (ofOAIExpr (f n)) =
          p.polynomials n
      rw [ofOAIExpr_poly]
      exact hf_poly n
    · rcases hf_cost with ⟨A, d, N, hN⟩
      refine ⟨A, d, N, fun n hn => ?_⟩
      change (ofOAIExpr (f n)).cost ≤ A * n ^ d
      rw [ofOAIExpr_cost]
      exact hN n hn

private lemma isVBP_iff {F : Type*} [Field F]
    (p : DetNotInVF.OAI.Hierarchy.PolynomialFamily F) :
    p ∈ DetNotInVF.OAI.Hierarchy.VBP F ↔ toOAIPolyFamily p ∈ OAI.Hierarchy.VBP F := by
  constructor
  · rintro ⟨hpPF, g, hg_poly, hg_size⟩
    refine ⟨⟨hpPF.1, hpPF.2⟩, fun n => toOAIABP (g n), fun n => ?_, ?_⟩
    · change (toOAIRows (g n).rows).values (g n).sink = p.polynomials n
      rw [toOAIRows_values]
      exact hg_poly n
    · rcases hg_size with ⟨A, d, N, hN⟩
      refine ⟨A, d, N, fun n hn => ?_⟩
      change (g n).vertices + (toOAIRows (g n).rows).edgeCount ≤ A * n ^ d
      rw [toOAIRows_edgeCount]
      exact hN n hn
  · rintro ⟨hpPF, g, hg_poly, hg_size⟩
    refine ⟨⟨hpPF.1, hpPF.2⟩, fun n => ofOAIABP (g n), fun n => ?_, ?_⟩
    · change (ofOAIRows (g n).rows).values (g n).sink = p.polynomials n
      rw [ofOAIRows_values]
      exact hg_poly n
    · rcases hg_size with ⟨A, d, N, hN⟩
      refine ⟨A, d, N, fun n hn => ?_⟩
      change (g n).vertices + (ofOAIRows (g n).rows).edgeCount ≤ A * n ^ d
      rw [ofOAIRows_edgeCount]
      exact hN n hn

theorem hierarchy_vf_ssubset_vbp_bridge (F : Type*) [Field F] :
    DetNotInVF.OAI.Hierarchy.VF F ⊂ DetNotInVF.OAI.Hierarchy.VBP F := by
  obtain ⟨hsub, hnsub⟩ := (OAI.Hierarchy.Valiant.strict_inclusions F).1
  refine ⟨fun p hp => (isVBP_iff p).mpr (hsub ((isVF_iff p).mp hp)), ?_⟩
  intro hVBPsubVF
  apply hnsub
  intro p hp
  exact (isVF_iff (ofOAIPolyFamily p)).mp (hVBPsubVF ((isVBP_iff (ofOAIPolyFamily p)).mpr hp))

theorem verified_det_not_in_VF (F : Type*) [Field F] :
    DetNotInVF.detFamily F ∉ DetNotInVF.OAI.Hierarchy.VF F :=
  DetNotInVF.det_not_in_VF F (hierarchy_vf_ssubset_vbp_bridge F)

end ArithmeticHierarchyBridge

/-! ## 11. Sunflower → `SunflowerKernelization` -/

section SunflowerBridge

theorem erdosRadoSunflower_bridge :
    SunflowerKernelization.OAI.ErdosRadoSunflower.{u} := by
  intro r hr
  obtain ⟨C, hC1, hER⟩ := OAI.Combinatorics.Sunflower.erdosRadoSunflower.{u} r hr
  refine ⟨C, hC1, fun {α} _ k F hk hF => ?_⟩
  obtain ⟨S, hSF, hScard, K, hK⟩ := hER k α F hk hF
  refine ⟨S, hSF, hScard, K, fun A hA B hB hne => ?_⟩
  convert hK A hA B hB hne

theorem verified_exact_hittingSet_kernel_const_base :
    ∀ b : ℕ, 1 ≤ b → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {α : Type u} [DecidableEq α] (k : ℕ) (H : Finset (Finset α)),
        (∀ A ∈ H, A.card = k) →
        ∃ H' ⊆ H, H'.card ≤ C ^ k ∧
          ∀ T : Finset α, T.card ≤ b →
            (SunflowerKernelization.IsHittingSet H' T ↔
              SunflowerKernelization.IsHittingSet H T) :=
  SunflowerKernelization.exact_hittingSet_kernel_const_base erdosRadoSunflower_bridge.{u}

theorem verified_monotone_kDNF_const_base_compression :
    ∀ r : ℕ, 3 ≤ r → ∃ B : ℕ, 1 ≤ B ∧
      ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
        (∀ A ∈ F, A.card ≤ k) →
        ∃ G : Finset (Finset (Fin n)),
          (∀ A ∈ G, A.card ≤ k) ∧
          G.card ≤ B ^ k ∧
          (∀ x : Fin n → Bool,
            SunflowerKernelization.evalMonotoneDNF F x = true →
              SunflowerKernelization.evalMonotoneDNF G x = true) ∧
          ((Finset.univ.filter fun x : Fin n → Bool =>
            SunflowerKernelization.evalMonotoneDNF G x = true ∧
              SunflowerKernelization.evalMonotoneDNF F x = false).card : ℝ) / 2 ^ n ≤
            (F.card : ℝ) / (r - 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ^ r :=
  SunflowerKernelization.monotone_kDNF_const_base_compression erdosRadoSunflower_bridge.{0}

end SunflowerBridge

end Bridge
