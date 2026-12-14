module

public import Mathlib
public import TensorConsequences.MultiplicativeLittlewood

/-!
# Algebraic Independence of Base-$b$ Prime Logarithms and Shannon Binary Entropies

Conditional on OpenAI's `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs`
(`ComparatorChallenges/ComplexLogarithms.lean`), we prove:

1. **Base-$b$ Prime Logarithms & $\pi$ (`algebraicIndependent_pi_logBase_primes`,
   `algebraicIndependent_pi_logBase_primes_real`, `algebraicIndependent_pi_log2_oddPrimes`):**
   For every integer base `b ≥ 2`, the family
   `{π} ∪ {log_b p : p prime, ¬ p ∣ b}`
   is algebraically independent over $\overline{\mathbb{Q}}$ (and over $\mathbb{Q}$ as real numbers).
   Specializing to `b = 2` gives joint algebraic independence of `{π} ∪ {log_2 p : p odd prime}`.
2. **Shannon Binary Entropy Identity (`shannonBinaryEntropy_inv_oddPrime_eq`):**
   For every odd prime `p`,
   $$H_2(1/p) = \log_2 p - \frac{p - 1}{p} \sum_{\substack{q \mid p - 1 \\ q > 2\text{ prime}}}
     v_q(p - 1)\,\log_2 q - \frac{p - 1}{p} v_2(p - 1).$$
3. **Joint Algebraic Independence of $\{\pi\} \cup \{H_2(1/p) : p \text{ odd prime}\}$
   (`algebraicIndependent_pi_shannonEntropy_oddPrimes`,
   `algebraicIndependent_pi_shannonEntropy_oddPrimes_real`,
   `algebraicIndependent_shannonEntropy_oddPrimes_real`):**
   By an explicit invertible lower-unitriangular $\mathbb{Q}$-affine automorphism of the multivariate
   polynomial ring (using strong recursion on odd primes `p`, since every odd prime factor `q` of
   `p - 1` satisfies `q < p`), the family `{π} ∪ {H_2(1/p) : p odd prime}` is algebraically
   independent over $\overline{\mathbb{Q}}$ and over $\mathbb{Q}$.
4. **Concrete Corollaries (`transcendental_shannonEntropy_inv_oddPrime`,
   `irrational_shannonEntropy_inv_oddPrime`, `irrational_shannonEntropy_third_add_fifth`):**
   Every $H_2(1/p)$ ($p$ odd prime) is transcendental over $\overline{\mathbb{Q}}$ and irrational,
   and $H_2(1/3) + H_2(1/5)$ is transcendental over $\mathbb{Q}$ and irrational.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.ShannonEntropyIndependence

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## Verbatim OAI Interface -/

namespace OAI

/-- Exact statement of `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs`
(from `ComparatorChallenges/ComplexLogarithms.lean`, via `MultiplicativeLittlewood.OAI`). -/
abbrev AlgebraicIndependentPiPrimeLogs : Prop :=
  TensorConsequences.MultiplicativeLittlewood.OAI.algebraicIndependent_pi_primeLogs

end OAI

/-! ## Definition of Shannon Binary Entropy -/

/-- Shannon binary entropy $H_2(x) = -x \log_2 x - (1 - x) \log_2(1 - x)$. -/
def shannonBinaryEntropy (x : ℝ) : ℝ :=
  -x * (Real.log x / Real.log 2) - (1 - x) * (Real.log (1 - x) / Real.log 2)

/-! ## Algebraic Independence Helpers -/

section Helpers

/-- Descend algebraic independence over `ℚ̄` in `ℂ` to algebraic independence over `ℚ` in `ℝ`. -/
private lemma algebraicIndependent_real_of_complex_qbar {ι : Type*} {f : ι → ℝ}
    (hf : AlgebraicIndependent ℚ̄ (fun i => (f i : ℂ))) :
    AlgebraicIndependent ℚ f := by
  have hfQ : AlgebraicIndependent ℚ (fun i => (f i : ℂ)) :=
    hf.restrictScalars (algebraMap ℚ ℚ̄).injective
  rw [algebraicIndependent_iff_injective_aeval] at hfQ ⊢
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have hcomp : MvPolynomial.aeval (fun i => (f i : ℂ)) =
      (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (MvPolynomial.aeval f) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp
  have hP_C : MvPolynomial.aeval (fun i => (f i : ℂ)) P = 0 := by
    rw [hcomp, AlgHom.comp_apply, hP, map_zero]
  exact (injective_iff_map_eq_zero _).mp hfQ P hP_C

/-- `ℚ̄`-linearly independent `ℚ̄`-linear forms in `ℚ̄`-algebraically independent elements
are `ℚ̄`-algebraically independent. -/
private lemma algebraicIndependent_linear_forms
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x : ι → ℂ} (hx : AlgebraicIndependent ℚ̄ x)
    (A : κ → (ι → ℚ̄)) (hA : LinearIndependent ℚ̄ A) :
    AlgebraicIndependent ℚ̄ (fun i : κ => ∑ j : ι, (A i j : ℂ) * x j) := by
  classical
  let W : Submodule ℚ̄ (ι → ℚ̄) := Submodule.span ℚ̄ (Set.range A)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let L₀ : W →ₗ[ℚ̄] (κ → ℚ̄) :=
    { toFun := fun v i => hA.repr v i
      map_add' := fun u v => by ext i; simp [map_add]
      map_smul' := fun c v => by ext i; simp [_root_.map_smul] }
  let L : (ι → ℚ̄) →ₗ[ℚ̄] (κ → ℚ̄) := L₀.comp (W.projectionOnto W' hW')
  have hLA : ∀ i : κ, L (A i) = Pi.single i 1 := by
    intro i
    have hmem : A i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hproj : W.projectionOnto W' hW' (A i) = ⟨A i, hmem⟩ :=
      W.projectionOnto_apply_left hW' ⟨A i, hmem⟩
    ext i'
    simp only [L, LinearMap.comp_apply, hproj, L₀, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearIndependent.repr_eq_single hA i ⟨A i, hmem⟩ rfl]
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  let b : ι → κ → ℚ̄ := fun j i' => L (Pi.single j 1) i'
  have hb_eq : ∀ i i' : κ, ∑ j : ι, A i j * b j i' = if i = i' then 1 else 0 := by
    intro i i'
    have hsumA : ∑ j : ι, A i j • (Pi.single j (1 : ℚ̄) : ι → ℚ̄) = A i := by
      ext j'
      simp [Pi.single_apply]
    calc ∑ j : ι, A i j * b j i'
        = (∑ j : ι, A i j • L (Pi.single j 1)) i' := by
            simp [b, Finset.sum_apply, smul_eq_mul]
      _ = L (∑ j : ι, A i j • (Pi.single j (1 : ℚ̄) : ι → ℚ̄)) i' := by
            rw [map_sum]; simp_rw [_root_.map_smul]
      _ = L (A i) i' := by rw [hsumA]
      _ = if i = i' then 1 else 0 := by rw [hLA i]; simp [Pi.single_apply, eq_comm]
  let f : κ → MvPolynomial ι ℚ̄ :=
    fun i => ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X j
  let φ : MvPolynomial ι ℚ̄ →ₐ[ℚ̄] MvPolynomial κ ℚ̄ :=
    MvPolynomial.aeval (fun j : ι => ∑ i' : κ, MvPolynomial.C (b j i') * MvPolynomial.X i')
  have hφf : ∀ i : κ, φ (f i) = MvPolynomial.X i := by
    intro i
    calc φ (f i)
        = ∑ j : ι, MvPolynomial.C (A i j) *
            ∑ i' : κ, MvPolynomial.C (b j i') * MvPolynomial.X i' := by
          simp [f, φ]
      _ = ∑ j : ι, ∑ i' : κ,
            (MvPolynomial.C (A i j) * MvPolynomial.C (b j i')) * MvPolynomial.X i' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => by ring
      _ = ∑ i' : κ, MvPolynomial.C (∑ j : ι, A i j * b j i') * MvPolynomial.X i' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ => ?_
          simp_rw [← map_mul, ← Finset.sum_mul, ← map_sum]
      _ = MvPolynomial.X i := by
          simp_rw [hb_eq i]
          simp
  let y : κ → ℂ := fun i => ∑ j : ι, (A i j : ℂ) * x j
  have hcomp_y : (MvPolynomial.aeval x).comp (MvPolynomial.aeval f) = MvPolynomial.aeval y := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [f, y, IntermediateField.algebraMap_apply]
  have hcomp_id : φ.comp (MvPolynomial.aeval f) = AlgHom.id ℚ̄ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [hφf i]
  rw [algebraicIndependent_iff_injective_aeval]
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  have hx0 : MvPolynomial.aeval x (MvPolynomial.aeval f P) = 0 := by
    rw [← AlgHom.comp_apply, hcomp_y]
    exact hP
  have hf0 : MvPolynomial.aeval f P = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp hx).eq_iff.mp (by simpa using hx0)
  have hφ0 := congrArg φ hf0
  rw [← AlgHom.comp_apply, hcomp_id, AlgHom.id_apply, map_zero] at hφ0
  exact hφ0

/-- If `(L, π, (xᵢ)_{i ∈ ι})` are algebraically independent over `ℚ̄` and `L ≠ 0`, then
`(π, (xᵢ / L)_{i ∈ ι})` are algebraically independent over `ℚ̄`. -/
private lemma algebraicIndependent_pi_div_of_algIndep {ι : Type*}
    {L : ℂ} (hL : L ≠ 0) {πVal : ℂ} {x : ι → ℂ}
    (hind : AlgebraicIndependent ℚ̄ (fun v : Option (Option ι) =>
      Option.elim v L (fun o => Option.elim o πVal x))) :
    AlgebraicIndependent ℚ̄ (fun v : Option ι =>
      Option.elim v πVal (fun i => x i / L)) := by
  classical
  rw [algebraicIndependent_iff_injective_aeval]
  refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
  let degSome : (Option ι →₀ ℕ) → ℕ := fun m => m.sum (fun v k => if v.isSome then k else 0)
  let D : ℕ := P.support.sup degSome
  let liftMonom : (Option ι →₀ ℕ) → (Option (Option ι) →₀ ℕ) := fun m =>
    Finsupp.single (none : Option (Option ι)) (D - degSome m) +
      m.mapDomain (some : Option ι → Option (Option ι))
  have hdeg_le : ∀ m ∈ P.support, degSome m ≤ D := fun m hm => Finset.le_sup hm
  have hsome_lift : ∀ m (j : Option ι), liftMonom m (some j) = m j := by
    intro m j
    simp only [liftMonom, Finsupp.coe_add, Pi.add_apply]
    have hsingle : (Finsupp.single (none : Option (Option ι)) (D - degSome m)) (some j) = 0 :=
      Finsupp.single_eq_of_ne (by simp)
    rw [hsingle, zero_add]
    exact Finsupp.mapDomain_apply_of_injective (Option.some_injective _) m j
  have hlift_inj : ∀ m₁ ∈ P.support, ∀ m₂ ∈ P.support, liftMonom m₁ = liftMonom m₂ → m₁ = m₂ := by
    intro m₁ _ m₂ _ heq
    ext j
    have := congrArg (fun f => f (some j)) heq
    simpa [hsome_lift] using this
  let Q : MvPolynomial (Option (Option ι)) ℚ̄ :=
    ∑ m ∈ P.support, MvPolynomial.monomial (liftMonom m) (P.coeff m)
  let z : Option (Option ι) → ℂ := fun v =>
    Option.elim v L (fun o => Option.elim o πVal x)
  let y : Option ι → ℂ := fun v =>
    Option.elim v πVal (fun i => x i / L)
  have hterm : ∀ m ∈ P.support,
      L ^ D * (algebraMap ℚ̄ ℂ (P.coeff m) * m.prod (fun v k => y v ^ k)) =
        algebraMap ℚ̄ ℂ (P.coeff m) * (liftMonom m).prod (fun v k => z v ^ k) := by
    intro m hm
    have hm_le : degSome m ≤ D := hdeg_le m hm
    have hprod_map : (m.mapDomain (some : Option ι → Option (Option ι))).prod (fun v k => z v ^ k) =
        m.prod (fun v k => z (some v) ^ k) := by
      rw [Finsupp.prod_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    have hlift_prod : (liftMonom m).prod (fun v k => z v ^ k) =
        L ^ (D - degSome m) * m.prod (fun v k => z (some v) ^ k) := by
      simp only [liftMonom]
      rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
      rw [Finsupp.prod_single_index (by simp), hprod_map]
      rfl
    have hpow_y : m.prod (fun v k => z (some v) ^ k) =
        L ^ degSome m * m.prod (fun v k => y v ^ k) := by
      simp only [Finsupp.prod, degSome, Finsupp.sum]
      rw [← Finset.prod_pow_eq_pow_sum]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      cases v with
      | none =>
        simp [z, y]
      | some i =>
        simp only [Option.isSome_some, ↓reduceIte, z, y, Option.elim_some, div_pow]
        rw [mul_div_cancel₀ _ (pow_ne_zero _ hL)]
    rw [hlift_prod, hpow_y]
    calc L ^ D * (algebraMap ℚ̄ ℂ (P.coeff m) * m.prod (fun v k => y v ^ k))
        = algebraMap ℚ̄ ℂ (P.coeff m) * (L ^ (D - degSome m + degSome m) *
            m.prod (fun v k => y v ^ k)) := by
          rw [Nat.sub_add_cancel hm_le]; ring
      _ = algebraMap ℚ̄ ℂ (P.coeff m) *
            (L ^ (D - degSome m) * (L ^ degSome m * m.prod (fun v k => y v ^ k))) := by
          rw [pow_add]; ring
  have hQ_eval : MvPolynomial.aeval z Q = L ^ D * MvPolynomial.aeval y P := by
    have hP_repr : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) :=
      (MvPolynomial.support_sum_monomial_coeff P).symm
    conv_rhs => rw [hP_repr]
    simp only [Q, map_sum, MvPolynomial.aeval_monomial, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun m hm => (hterm m hm).symm)
  have hQ_zero : Q = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hind).eq_iff.mp
    rw [hQ_eval, hP, mul_zero, map_zero]
  apply MvPolynomial.ext
  intro m
  by_cases hm : m ∈ P.support
  · have hcoeff : Q.coeff (liftMonom m) = P.coeff m := by
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' hm' hne
        have hne_lift : liftMonom m' ≠ liftMonom m := fun h => hne (hlift_inj m' hm' m hm h)
        simp [hne_lift]
      · intro hm_not
        exact False.elim (hm_not hm)
    rw [← hcoeff, hQ_zero]
    simp
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

/-- `Real.log (n : ℝ)` as a `ℚ`-linear combination of prime logarithms for `n ≠ 0`. -/
private lemma real_log_nat_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ) := by
  have hprod : (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n := by
    have h1 := Nat.prod_factorization_pow_eq_self hn
    rwa [Nat.prod_factorization_eq_prod_primeFactors (fun q e => q ^ e)] at h1
  have hprodR : ((∏ q ∈ n.primeFactors, (q : ℝ) ^ n.factorization q) : ℝ) = (n : ℝ) := by
    exact_mod_cast hprod
  rw [← hprodR, Real.log_prod]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Real.log_pow]
  · intro q hq
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero)

end Helpers

/-! ## Part 1: Base-$b$ Prime Logarithms and $\pi$ -/

section BaseBLogarithms

private def logBaseMatrix (b : ℕ) (s : Finset { p : ℕ // p.Prime ∧ ¬ p ∣ b }) :
    Option (Option s) → (Option (b.primeFactors ⊕ s) → ℚ̄) := fun k j =>
  match k, j with
  | none, some (Sum.inl q) => (b.factorization q.1 : ℚ̄)
  | some none, none => 1
  | some (some p), some (Sum.inr p') => if p = p' then 1 else 0
  | _, _ => 0

private lemma logBaseMatrix_linearIndependent (b : ℕ) (hb : 2 ≤ b)
    (s : Finset { p : ℕ // p.Prime ∧ ¬ p ∣ b }) :
    LinearIndependent ℚ̄ (logBaseMatrix b s) := by
  classical
  have hb_ne : b ≠ 0 := by omega
  let q0 : b.primeFactors := ⟨b.minFac, Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd b, hb_ne⟩⟩
  have hq0_fact : b.factorization q0.1 ≠ 0 := by
    rw [Finsupp.mem_support_iff.symm, Nat.support_factorization]
    exact q0.2
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  rcases k with _ | (_ | p)
  · have hc_q0 := congrArg (fun f : Option (b.primeFactors ⊕ s) → ℚ̄ => f (some (Sum.inl q0))) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_q0
    have hsum_q0 : (∑ i : Option (Option s),
        c i * logBaseMatrix b s i (some (Sum.inl q0))) =
        c none * (b.factorization q0.1 : ℚ̄) := by
      rw [Fintype.sum_option]
      have htail : (∑ x : Option s,
          c (some x) * logBaseMatrix b s (some x) (some (Sum.inl q0))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        cases x <;> simp [logBaseMatrix]
      rw [htail, add_zero]
      rfl
    rw [hsum_q0] at hc_q0
    have hne0 : (b.factorization q0.1 : ℚ̄) ≠ 0 := Nat.cast_ne_zero.mpr hq0_fact
    exact (mul_eq_zero.mp hc_q0).resolve_right hne0
  · have hc_none := congrArg (fun f : Option (b.primeFactors ⊕ s) → ℚ̄ => f none) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_none
    have hsum_none : (∑ i : Option (Option s), c i * logBaseMatrix b s i none) = c (some none) := by
      rw [Fintype.sum_option, Fintype.sum_option]
      simp [logBaseMatrix]
    simpa [hsum_none] using hc_none
  · have hc_p := congrArg (fun f : Option (b.primeFactors ⊕ s) → ℚ̄ => f (some (Sum.inr p))) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_p
    have hsum_p : (∑ i : Option (Option s), c i * logBaseMatrix b s i (some (Sum.inr p))) =
        c (some (some p)) := by
      rw [Fintype.sum_option, Fintype.sum_option]
      simp [logBaseMatrix, eq_comm]
    simpa [hsum_p] using hc_p

private lemma algebraicIndependent_pi_logBase_finset
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) (b : ℕ) (hb : 2 ≤ b)
    (s : Finset { p : ℕ // p.Prime ∧ ¬ p ∣ b }) :
    AlgebraicIndependent ℚ̄ (fun i : Option s =>
      match i with
      | none => (Real.pi : ℂ)
      | some p => ((Real.log (p.1.1 : ℝ) / Real.log (b : ℝ) : ℝ) : ℂ)) := by
  classical
  have hlogb_pos : (0 : ℝ) < Real.log (b : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hb)
  have hlogb_ne : (Real.log (b : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hlogb_pos.ne'
  have hb_ne : b ≠ 0 := by omega
  let g : Option (b.primeFactors ⊕ s) → Option Nat.Primes := fun v =>
    match v with
    | none => none
    | some (Sum.inl q) => some ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩
    | some (Sum.inr p) => some ⟨p.1.1, p.1.2.1⟩
  have hg_inj : Function.Injective g := by
    intro u v huv
    rcases u with _ | (q | p) <;> rcases v with _ | (q' | p')
    · rfl
    · cases huv
    · cases huv
    · cases huv
    · have h1 : (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes) =
          ⟨q'.1, Nat.prime_of_mem_primeFactors q'.2⟩ := Option.some.inj huv
      exact congrArg (some ∘ Sum.inl)
        (Subtype.ext (congrArg (Subtype.val : Nat.Primes → ℕ) h1))
    · exfalso
      have h1 : (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes) =
          ⟨p'.1.1, p'.1.2.1⟩ := Option.some.inj huv
      have hval : q.1 = p'.1.1 := congrArg (Subtype.val : Nat.Primes → ℕ) h1
      exact p'.1.2.2 (hval ▸ Nat.dvd_of_mem_primeFactors q.2)
    · cases huv
    · exfalso
      have h1 : (⟨p.1.1, p.1.2.1⟩ : Nat.Primes) =
          ⟨q'.1, Nat.prime_of_mem_primeFactors q'.2⟩ := Option.some.inj huv
      have hval : p.1.1 = q'.1 := congrArg (Subtype.val : Nat.Primes → ℕ) h1
      exact p.1.2.2 (hval.symm ▸ Nat.dvd_of_mem_primeFactors q'.2)
    · have h1 : (⟨p.1.1, p.1.2.1⟩ : Nat.Primes) =
          ⟨p'.1.1, p'.1.2.1⟩ := Option.some.inj huv
      exact congrArg (some ∘ Sum.inr)
        (Subtype.ext (Subtype.ext (congrArg (Subtype.val : Nat.Primes → ℕ) h1)))
  have h_base_ind : AlgebraicIndependent ℚ̄ (fun v : Option (b.primeFactors ⊕ s) =>
      Option.elim v (Real.pi : ℂ) (Sum.elim (fun q => (Real.log (q.1 : ℝ) : ℂ))
        (fun p => (Real.log (p.1.1 : ℝ) : ℂ)))) := by
    have hc := h_indep.comp g hg_inj
    have heq : ((fun i : Option Nat.Primes =>
        Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) ∘ g) =
        (fun v : Option (b.primeFactors ⊕ s) =>
          Option.elim v (Real.pi : ℂ) (Sum.elim (fun q => (Real.log (q.1 : ℝ) : ℂ))
            (fun p => (Real.log (p.1.1 : ℝ) : ℂ)))) := by
      ext v
      rcases v with _ | (q | p) <;> rfl
    rwa [heq] at hc
  have hlin_ind := algebraicIndependent_linear_forms h_base_ind (logBaseMatrix b s)
    (logBaseMatrix_linearIndependent b hb s)
  have hlogb_sum : (∑ q : b.primeFactors, (b.factorization q.1 : ℂ) * (Real.log (q.1 : ℝ) : ℂ)) =
      (Real.log (b : ℝ) : ℂ) := by
    have hR := real_log_nat_eq_sum_primeFactors hb_ne
    have hC := congrArg Complex.ofReal hR
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at hC
    rw [← Finset.sum_attach (s := b.primeFactors)] at hC
    exact hC.symm
  have hlin_eq : (fun k : Option (Option s) =>
      ∑ j : Option (b.primeFactors ⊕ s), (logBaseMatrix b s k j : ℂ) *
        Option.elim j (Real.pi : ℂ) (Sum.elim (fun q => (Real.log (q.1 : ℝ) : ℂ))
          (fun p => (Real.log (p.1.1 : ℝ) : ℂ)))) =
      (fun v : Option (Option s) =>
        Option.elim v (Real.log (b : ℝ) : ℂ)
          (fun o => Option.elim o (Real.pi : ℂ) (fun p => (Real.log (p.1.1 : ℝ) : ℂ)))) := by
    ext k
    rcases k with _ | (_ | p)
    · rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h_none : (logBaseMatrix b s none none : ℂ) = 0 := by simp [logBaseMatrix]
      have h_inl : (∑ q : b.primeFactors,
          (logBaseMatrix b s none (some (Sum.inl q)) : ℂ) * (Real.log (q.1 : ℝ) : ℂ)) =
          (Real.log (b : ℝ) : ℂ) := by
        rw [← hlogb_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hqC : (logBaseMatrix b s none (some (Sum.inl q)) : ℂ) = (b.factorization q.1 : ℂ) := by
          change algebraMap ℚ̄ ℂ (b.factorization q.1 : ℚ̄) = _
          rw [map_natCast]
        rw [hqC]
      have h_inr : (∑ p' : s,
          (logBaseMatrix b s none (some (Sum.inr p')) : ℂ) * (Real.log (p'.1.1 : ℝ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun p' _ => ?_
        have h0 : (logBaseMatrix b s none (some (Sum.inr p')) : ℂ) = 0 := by simp [logBaseMatrix]
        rw [h0, zero_mul]
      dsimp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
      rw [h_none, zero_mul, zero_add, h_inl, h_inr, add_zero]
    · rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h_none : (logBaseMatrix b s (some none) none : ℂ) = 1 := by simp [logBaseMatrix]
      have h_inl : (∑ q : b.primeFactors,
          (logBaseMatrix b s (some none) (some (Sum.inl q)) : ℂ) * (Real.log (q.1 : ℝ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        have h0 : (logBaseMatrix b s (some none) (some (Sum.inl q)) : ℂ) = 0 := by
          simp [logBaseMatrix]
        rw [h0, zero_mul]
      have h_inr : (∑ p' : s,
          (logBaseMatrix b s (some none) (some (Sum.inr p')) : ℂ) * (Real.log (p'.1.1 : ℝ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun p' _ => ?_
        have h0 : (logBaseMatrix b s (some none) (some (Sum.inr p')) : ℂ) = 0 := by
          simp [logBaseMatrix]
        rw [h0, zero_mul]
      dsimp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
      rw [h_none, one_mul, h_inl, h_inr, add_zero, add_zero]
    · rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h_none : (logBaseMatrix b s (some (some p)) none : ℂ) = 0 := by simp [logBaseMatrix]
      have h_inl : (∑ q : b.primeFactors,
          (logBaseMatrix b s (some (some p)) (some (Sum.inl q)) : ℂ) * (Real.log (q.1 : ℝ) : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        have h0 : (logBaseMatrix b s (some (some p)) (some (Sum.inl q)) : ℂ) = 0 := by
          simp [logBaseMatrix]
        rw [h0, zero_mul]
      have h_inr : (∑ p' : s,
          (logBaseMatrix b s (some (some p)) (some (Sum.inr p')) : ℂ) * (Real.log (p'.1.1 : ℝ) : ℂ)) =
          (Real.log (p.1.1 : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single p]
        · have h1 : (logBaseMatrix b s (some (some p)) (some (Sum.inr p)) : ℂ) = 1 := by
            simp [logBaseMatrix]
          rw [h1, one_mul]
        · intro p' _ hp'
          have hne : p ≠ p' := hp'.symm
          have h0 : (logBaseMatrix b s (some (some p)) (some (Sum.inr p')) : ℂ) = 0 := by
            simp [logBaseMatrix, hne]
          rw [h0, zero_mul]
        · intro hp_abs
          exact False.elim (hp_abs (Finset.mem_univ p))
      dsimp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
      rw [h_none, zero_mul, zero_add, h_inl, zero_add, h_inr]
  rw [hlin_eq] at hlin_ind
  have hdiv := algebraicIndependent_pi_div_of_algIndep
    (L := (Real.log (b : ℝ) : ℂ)) hlogb_ne (πVal := (Real.pi : ℂ))
    (x := fun p : s => (Real.log (p.1.1 : ℝ) : ℂ)) hlin_ind
  have hdiv_eq : (fun v : Option s =>
      Option.elim v (Real.pi : ℂ) (fun i => (Real.log (i.1.1 : ℝ) : ℂ) / (Real.log (b : ℝ) : ℂ))) =
      (fun i : Option s =>
        match i with
        | none => (Real.pi : ℂ)
        | some p => ((Real.log (p.1.1 : ℝ) / Real.log (b : ℝ) : ℝ) : ℂ)) := by
    ext v
    cases v with
    | none => rfl
    | some p => simp [Complex.ofReal_div]
  rwa [hdiv_eq] at hdiv

/-- **Base-$b$ Prime Logarithms & $\pi$ (Complex / `ℚ̄`):**
Conditional on `OAI.AlgebraicIndependentPiPrimeLogs`, for every integer base `b ≥ 2`,
the set `{\pi} \cup \{\log_b p : p \text{ prime}, p \nmid b\}` is algebraically independent
over $\overline{\mathbb{Q}}$. -/
theorem algebraicIndependent_pi_logBase_primes
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) (b : ℕ) (hb : 2 ≤ b) :
    AlgebraicIndependent ℚ̄ (fun i : Option { p : ℕ // p.Prime ∧ ¬ p ∣ b } =>
      match i with
      | none => (Real.pi : ℂ)
      | some p => ((Real.log (p.1 : ℝ) / Real.log (b : ℝ) : ℝ) : ℂ)) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let s : Finset { p : ℕ // p.Prime ∧ ¬ p ∣ b } :=
    ht.toFinset.preimage Option.some (Option.some_injective _).injOn
  let embed : t → Option s := fun i =>
    match hi : i.1 with
    | none => none
    | some p => some ⟨p, Finset.mem_preimage.mpr (ht.mem_toFinset.mpr (hi ▸ i.2))⟩
  have hembed_val : ∀ i : t, Option.map Subtype.val (embed i) = i.1 := by
    intro ⟨i, hi⟩
    cases i <;> simp [embed]
  have hembed_inj : Function.Injective embed := by
    intro i j hij
    apply Subtype.ext
    rw [← hembed_val i, ← hembed_val j, hij]
  have hcomp := (algebraicIndependent_pi_logBase_finset h_indep b hb s).comp embed hembed_inj
  have hfun_eq : (fun i : t =>
      match i.1 with
      | none => (Real.pi : ℂ)
      | some p => ((Real.log (p.1 : ℝ) / Real.log (b : ℝ) : ℝ) : ℂ)) =
      (fun i : t =>
        match embed i with
        | none => (Real.pi : ℂ)
        | some p => ((Real.log (p.1.1 : ℝ) / Real.log (b : ℝ) : ℝ) : ℂ)) := by
    ext ⟨i, hi⟩
    cases i <;> simp [embed]
  rw [hfun_eq]
  exact hcomp

/-- **Base-$b$ Prime Logarithms & $\pi$ (Real / `ℚ`):**
For every integer base `b ≥ 2`, `{\pi} \cup \{\log_b p : p \text{ prime}, p \nmid b\}`
is algebraically independent over `ℚ` as real numbers. -/
theorem algebraicIndependent_pi_logBase_primes_real
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) (b : ℕ) (hb : 2 ≤ b) :
    AlgebraicIndependent ℚ (fun i : Option { p : ℕ // p.Prime ∧ ¬ p ∣ b } =>
      match i with
      | none => Real.pi
      | some p => Real.log (p.1 : ℝ) / Real.log (b : ℝ)) := by
  refine algebraicIndependent_real_of_complex_qbar ?_
  convert algebraicIndependent_pi_logBase_primes h_indep b hb using 1
  ext i
  cases i <;> rfl

/-- **Base-$2$ Odd Prime Logarithms & $\pi$ (`algebraicIndependent_pi_log2_oddPrimes`):**
Specialization of `algebraicIndependent_pi_logBase_primes` to `b = 2`:
`{\pi} \cup \{\log_2 p : p \text{ odd prime}\}` is algebraically independent over $\overline{\mathbb{Q}}$. -/
theorem algebraicIndependent_pi_log2_oddPrimes
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) :
    AlgebraicIndependent ℚ̄ (fun i : Option { p : ℕ // p.Prime ∧ p ≠ 2 } =>
      match i with
      | none => (Real.pi : ℂ)
      | some p => ((Real.log (p.1 : ℝ) / Real.log 2 : ℝ) : ℂ)) := by
  let e : Option { p : ℕ // p.Prime ∧ p ≠ 2 } → Option { p : ℕ // p.Prime ∧ ¬ p ∣ 2 } :=
    Option.map (fun p => ⟨p.1, p.2.1, fun hdvd =>
      p.2.2 ((Nat.prime_dvd_prime_iff_eq p.2.1 Nat.prime_two).mp hdvd)⟩)
  have he_inj : Function.Injective e := by
    intro a b hab
    cases a with
    | none => cases b with
      | none => rfl
      | some _ => simp [e] at hab
    | some p => cases b with
      | none => simp [e] at hab
      | some q =>
        simp only [e, Option.map_some, Option.some.injEq, Subtype.mk.injEq] at hab
        exact congrArg Option.some (Subtype.ext hab)
  have hcomp := (algebraicIndependent_pi_logBase_primes h_indep 2 le_rfl).comp e he_inj
  convert hcomp using 1
  ext i
  cases i <;> simp [e]

end BaseBLogarithms

/-! ## Part 2: Shannon Binary Entropy of Odd Prime Reciprocals -/

section ShannonEntropy

/-- **Exact Shannon Binary Entropy Formula at `1 / p`:**
For every odd prime `p`,
$$H_2(1/p) = \frac{\log p}{\log 2}
  - \frac{p - 1}{p} \sum_{q \in (p-1).\text{primeFactors} \setminus \{2\}}
      v_q(p-1) \frac{\log q}{\log 2}
  - \frac{p - 1}{p} v_2(p - 1).$$ -/
theorem shannonBinaryEntropy_inv_oddPrime_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    shannonBinaryEntropy (1 / (p : ℝ)) =
      Real.log p / Real.log 2 -
        ((p - 1 : ℝ) / p) * (∑ q ∈ (p - 1).primeFactors.erase 2,
          ((p - 1).factorization q : ℝ) * (Real.log q / Real.log 2)) -
        ((p - 1 : ℝ) / p) * ((p - 1).factorization 2 : ℝ) := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hpm1_ne : p - 1 ≠ 0 := by omega
  have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    have : 1 ≤ p := hp.pos
    rw [Nat.cast_sub this, Nat.cast_one]
  have h2_dvd : 2 ∣ p - 1 := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    omega
  have h2_mem : 2 ∈ (p - 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd, hpm1_ne⟩
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlog_pm1 : Real.log ((p : ℝ) - 1) / Real.log 2 =
      (∑ q ∈ (p - 1).primeFactors.erase 2,
        ((p - 1).factorization q : ℝ) * (Real.log q / Real.log 2)) +
      ((p - 1).factorization 2 : ℝ) := by
    have hraw := real_log_nat_eq_sum_primeFactors hpm1_ne
    rw [hpm1_cast] at hraw
    have hdiv : Real.log ((p : ℝ) - 1) / Real.log 2 =
        ∑ q ∈ (p - 1).primeFactors,
          ((p - 1).factorization q : ℝ) * (Real.log q / Real.log 2) := by
      rw [hraw, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hdiv]
    have hsplit := Finset.add_sum_erase (p - 1).primeFactors
      (fun q => ((p - 1).factorization q : ℝ) * (Real.log q / Real.log 2)) h2_mem
    have hterm2 : ((p - 1).factorization 2 : ℝ) * (Real.log (2 : ℕ) / Real.log 2) =
        ((p - 1).factorization 2 : ℝ) := by
      norm_num [div_self hlog2_ne]
    rw [← hsplit, hterm2, add_comm]
  have h1_sub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [hp_ne]
  have hlog_inv : Real.log (1 / (p : ℝ)) = -Real.log (p : ℝ) := by
    rw [one_div, Real.log_inv]
  have hlog_sub : Real.log (1 - 1 / (p : ℝ)) = Real.log ((p : ℝ) - 1) - Real.log (p : ℝ) := by
    rw [h1_sub, Real.log_div hp1_pos.ne' hp_ne]
  unfold shannonBinaryEntropy
  rw [hlog_inv, hlog_sub, h1_sub]
  have hsimp : -(1 / (p : ℝ)) * (-Real.log (p : ℝ) / Real.log 2) -
      (((p : ℝ) - 1) / (p : ℝ)) * ((Real.log ((p : ℝ) - 1) - Real.log (p : ℝ)) / Real.log 2) =
      Real.log (p : ℝ) / Real.log 2 -
        (((p : ℝ) - 1) / (p : ℝ)) * (Real.log ((p : ℝ) - 1) / Real.log 2) := by
    field_simp [hp_ne, hlog2_ne]
    ring
  rw [hsimp, hlog_pm1]
  ring

private abbrev OddPrime : Type := { p : ℕ // p.Prime ∧ p ≠ 2 }

/-- Rational coefficient of `log_2 q` in `H_2(1/p)` for `q ∈ (p - 1).primeFactors.erase 2`. -/
private def shannonCoeff (p : OddPrime) (q : ℕ) : ℚ :=
  ((p.1 : ℚ) - 1) / (p.1 : ℚ) * ((p.1 - 1).factorization q : ℚ)

/-- Constant rational term in `H_2(1/p)`. -/
private def shannonConst (p : OddPrime) : ℚ :=
  ((p.1 : ℚ) - 1) / (p.1 : ℚ) * ((p.1 - 1).factorization 2 : ℚ)

private lemma mem_erase_two_lt {p : OddPrime} {q : ℕ}
    (hq : q ∈ (p.1 - 1).primeFactors.erase 2) : q.Prime ∧ q ≠ 2 ∧ q < p.1 := by
  have hmem := Finset.mem_erase.mp hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hmem.2
  have hq_dvd : q ∣ p.1 - 1 := Nat.dvd_of_mem_primeFactors hmem.2
  have hp_ge3 : 3 ≤ p.1 := by
    have := p.2.1.two_le
    have := p.2.2
    omega
  have hpm1_pos : 0 < p.1 - 1 := by omega
  have hq_le : q ≤ p.1 - 1 := Nat.le_of_dvd hpm1_pos hq_dvd
  exact ⟨hq_prime, hmem.1, by omega⟩

/-- Lower-unitriangular polynomial substitution mapping `X (some p)` to `H_2(1/p)` in terms of
`log_2 q` (`q ≤ p`). -/
private def shannonFwdPoly : Option OddPrime → MvPolynomial (Option OddPrime) ℚ̄
  | none => MvPolynomial.X none
  | some p =>
      MvPolynomial.X (some p) -
        ∑ q ∈ ((p.1 - 1).primeFactors.erase 2).attach,
          MvPolynomial.C (shannonCoeff p q.1 : ℚ̄) *
            MvPolynomial.X (some ⟨q.1, (mem_erase_two_lt q.2).1, (mem_erase_two_lt q.2).2.1⟩) -
        MvPolynomial.C (shannonConst p : ℚ̄)

/-- Explicit inverse polynomial substitution on odd primes, defined by strong recursion on `p.1`. -/
private def shannonInvPolyAux (p : OddPrime) : MvPolynomial (Option OddPrime) ℚ̄ :=
  MvPolynomial.X (some p) +
    ∑ q ∈ ((p.1 - 1).primeFactors.erase 2).attach,
      MvPolynomial.C (shannonCoeff p q.1 : ℚ̄) *
        shannonInvPolyAux ⟨q.1, (mem_erase_two_lt q.2).1, (mem_erase_two_lt q.2).2.1⟩ +
    MvPolynomial.C (shannonConst p : ℚ̄)
termination_by p.1
decreasing_by
  exact (mem_erase_two_lt q.2).2.2

private def shannonInvPoly : Option OddPrime → MvPolynomial (Option OddPrime) ℚ̄
  | none => MvPolynomial.X none
  | some p => shannonInvPolyAux p

/-- **Joint Algebraic Independence of $\{\pi\} \cup \{H_2(1/p) : p \text{ odd prime}\}$ over $\overline{\mathbb{Q}}$:**
Conditional on `OAI.AlgebraicIndependentPiPrimeLogs`, the values
$\pi$ together with $H_2(1/p)$ for all odd primes $p \ge 3$ are algebraically independent over $\overline{\mathbb{Q}}$. -/
theorem algebraicIndependent_pi_shannonEntropy_oddPrimes
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) :
    AlgebraicIndependent ℚ̄ (fun i : Option { p : ℕ // p.Prime ∧ p ≠ 2 } =>
      match i with
      | none => (Real.pi : ℂ)
      | some p => (shannonBinaryEntropy (1 / (p.1 : ℝ)) : ℂ)) := by
  let Φ : MvPolynomial (Option OddPrime) ℚ̄ →ₐ[ℚ̄] MvPolynomial (Option OddPrime) ℚ̄ :=
    MvPolynomial.aeval shannonFwdPoly
  let Ψ : MvPolynomial (Option OddPrime) ℚ̄ →ₐ[ℚ̄] MvPolynomial (Option OddPrime) ℚ̄ :=
    MvPolynomial.aeval shannonInvPoly
  have hΨΦ : Ψ.comp Φ = AlgHom.id ℚ̄ _ := by
    refine MvPolynomial.algHom_ext fun v => ?_
    cases v with
    | none =>
      simp [Φ, Ψ, shannonFwdPoly, shannonInvPoly]
    | some p =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, MvPolynomial.aeval_X]
      rw [shannonFwdPoly]
      simp only [Ψ, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, shannonInvPoly]
      conv_lhs =>
        lhs; lhs; rw [shannonInvPolyAux]
      ring
  have hΦ_inj : Function.Injective Φ := by
    refine Function.LeftInverse.injective (g := Ψ) fun P => ?_
    calc Ψ (Φ P) = (Ψ.comp Φ) P := rfl
      _ = P := by rw [hΨΦ, AlgHom.id_apply]
  let logVal : Option OddPrime → ℂ := fun i =>
    match i with
    | none => (Real.pi : ℂ)
    | some p => ((Real.log (p.1 : ℝ) / Real.log 2 : ℝ) : ℂ)
  let entVal : Option OddPrime → ℂ := fun i =>
    match i with
    | none => (Real.pi : ℂ)
    | some p => (shannonBinaryEntropy (1 / (p.1 : ℝ)) : ℂ)
  have heval_eq : (MvPolynomial.aeval logVal).comp Φ = MvPolynomial.aeval entVal := by
    refine MvPolynomial.algHom_ext fun v => ?_
    cases v with
    | none =>
      simp [Φ, shannonFwdPoly, logVal, entVal]
    | some p =>
      simp only [AlgHom.comp_apply, Φ, MvPolynomial.aeval_X, shannonFwdPoly,
        map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        IntermediateField.algebraMap_apply]
      have hC_rat : ∀ q : ℚ, ((q : ℚ̄) : ℂ) = (q : ℂ) := fun q => rfl
      have hid_R := shannonBinaryEntropy_inv_oddPrime_eq p.2.1 p.2.2
      have hid_C := congrArg Complex.ofReal hid_R
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum] at hid_C
      have hsum_attach :
          (∑ q ∈ ((p.1 - 1).primeFactors.erase 2).attach,
            ((shannonCoeff p q.1 : ℚ̄) : ℂ) *
              logVal (some ⟨q.1, (mem_erase_two_lt q.2).1, (mem_erase_two_lt q.2).2.1⟩)) =
          ((p.1 : ℂ) - 1) / (p.1 : ℂ) *
            ∑ q ∈ (p.1 - 1).primeFactors.erase 2,
              ((p.1 - 1).factorization q : ℂ) * ((Real.log (q : ℝ) : ℂ) / (Real.log 2 : ℂ)) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_attach (s := (p.1 - 1).primeFactors.erase 2)]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [logVal, shannonCoeff, hC_rat]
        push_cast
        ring
      have hconst_eq : ((shannonConst p : ℚ̄) : ℂ) =
          ((p.1 : ℂ) - 1) / (p.1 : ℂ) * ((p.1 - 1).factorization 2 : ℂ) := by
        simp only [shannonConst, hC_rat]
        push_cast
        ring
      change logVal (some p) -
          (∑ q ∈ ((p.1 - 1).primeFactors.erase 2).attach,
            ((shannonCoeff p q.1 : ℚ̄) : ℂ) *
              logVal (some ⟨q.1, (mem_erase_two_lt q.2).1, (mem_erase_two_lt q.2).2.1⟩)) -
          ((shannonConst p : ℚ̄) : ℂ) = entVal (some p)
      rw [hsum_attach, hconst_eq]
      simp only [logVal, entVal]
      rw [hid_C]
      push_cast
      ring
  have hlog_alg := algebraicIndependent_pi_log2_oddPrimes h_indep
  rw [algebraicIndependent_iff_injective_aeval] at hlog_alg ⊢
  change Function.Injective (MvPolynomial.aeval entVal)
  rw [← heval_eq, AlgHom.coe_comp]
  exact hlog_alg.comp hΦ_inj

/-- **Joint Algebraic Independence of $\{\pi\} \cup \{H_2(1/p) : p \text{ odd prime}\}$ over $\mathbb{Q}$:**
As real numbers, $\{\pi\} \cup \{H_2(1/p) : p \text{ odd prime}\}$ are algebraically independent over $\mathbb{Q}$. -/
theorem algebraicIndependent_pi_shannonEntropy_oddPrimes_real
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) :
    AlgebraicIndependent ℚ (fun i : Option { p : ℕ // p.Prime ∧ p ≠ 2 } =>
      match i with
      | none => Real.pi
      | some p => shannonBinaryEntropy (1 / (p.1 : ℝ))) := by
  refine algebraicIndependent_real_of_complex_qbar ?_
  convert algebraicIndependent_pi_shannonEntropy_oddPrimes h_indep using 1
  ext i
  cases i <;> rfl

/-- **Algebraic Independence of $\{H_2(1/p) : p \text{ odd prime}\}$ over $\mathbb{Q}$:** -/
theorem algebraicIndependent_shannonEntropy_oddPrimes_real
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) :
    AlgebraicIndependent ℚ (fun p : { p : ℕ // p.Prime ∧ p ≠ 2 } =>
      shannonBinaryEntropy (1 / (p.1 : ℝ))) :=
  (algebraicIndependent_pi_shannonEntropy_oddPrimes_real h_indep).comp
    Option.some (Option.some_injective _)

end ShannonEntropy

/-! ## Corollaries: Transcendence and Irrationality -/

section Corollaries

/-- Every $H_2(1/p)$ for an odd prime $p$ is transcendental over $\overline{\mathbb{Q}}$. -/
theorem transcendental_shannonEntropy_inv_oddPrime
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Transcendental ℚ̄ (shannonBinaryEntropy (1 / (p : ℝ)) : ℂ) :=
  (algebraicIndependent_pi_shannonEntropy_oddPrimes h_indep).transcendental
    (some ⟨p, hp, hp2⟩)

/-- Every $H_2(1/p)$ for an odd prime $p$ is transcendental over $\mathbb{Q}$ as a real number. -/
theorem transcendental_shannonEntropy_inv_oddPrime_real
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Transcendental ℚ (shannonBinaryEntropy (1 / (p : ℝ))) :=
  (algebraicIndependent_shannonEntropy_oddPrimes_real h_indep).transcendental ⟨p, hp, hp2⟩

/-- Every $H_2(1/p)$ for an odd prime $p$ is irrational. -/
theorem irrational_shannonEntropy_inv_oddPrime
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Irrational (shannonBinaryEntropy (1 / (p : ℝ))) :=
  (transcendental_shannonEntropy_inv_oddPrime_real h_indep hp hp2).irrational

/-- $H_2(1/3) + H_2(1/5)$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_shannonEntropy_third_add_fifth
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) :
    Transcendental ℚ (shannonBinaryEntropy (1 / 3) + shannonBinaryEntropy (1 / 5)) := by
  let p3 : OddPrime := ⟨3, by decide, by decide⟩
  let p5 : OddPrime := ⟨5, by decide, by decide⟩
  let f : Fin 2 → OddPrime := ![p3, p5]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, p3, p5] at hij ⊢
  have hind2 : AlgebraicIndependent ℚ
      (fun i : Fin 2 => shannonBinaryEntropy (1 / ((f i).1 : ℝ))) :=
    (algebraicIndependent_shannonEntropy_oddPrimes_real h_indep).comp f hf_inj
  intro halg
  rcases halg with ⟨P, hP0, hP_eval⟩
  let Q : MvPolynomial (Fin 2) ℚ :=
    Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) P
  have hQ_eval : MvPolynomial.aeval
      (fun i : Fin 2 => shannonBinaryEntropy (1 / ((f i).1 : ℝ))) Q = 0 := by
    change MvPolynomial.aeval _ (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) P) = 0
    rw [← Polynomial.aeval_algHom_apply]
    simpa [f, p3, p5] using hP_eval
  have hQ0 : Q = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp hind2).eq_iff.mp (by simpa using hQ_eval)
  have hback : MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)] Q = P := by
    change MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℚ)]
      (Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) P) = P
    rw [← Polynomial.aeval_algHom_apply]
    simp [Polynomial.aeval_X_left]
  apply hP0
  rw [← hback, hQ0, map_zero]

/-- $H_2(1/3) + H_2(1/5)$ is irrational. -/
theorem irrational_shannonEntropy_third_add_fifth
    (h_indep : OAI.AlgebraicIndependentPiPrimeLogs) :
    Irrational (shannonBinaryEntropy (1 / 3) + shannonBinaryEntropy (1 / 5)) :=
  (transcendental_shannonEntropy_third_add_fifth h_indep).irrational

end Corollaries

end TensorConsequences.ShannonEntropyIndependence
