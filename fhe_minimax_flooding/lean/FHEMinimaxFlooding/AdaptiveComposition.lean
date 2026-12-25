module

public import FHEMinimaxFlooding.DiscreteRaisedCosine

@[expose] public section

set_option autoImplicit false

namespace FHEMinimaxFlooding

open scoped BigOperators

/-- Total variation distance `TV(P, Q) = (1/2) ∑' x, |P x - Q x|`. -/
noncomputable def tvDist {α : Type*} (P Q : α → ℝ) : ℝ :=
  (1 / 2) * ∑' x : α, |P x - Q x|

/-- Monotonicity of 1D DRC Hellinger affinity in the shift magnitude:
for `0 ≤ e ≤ 2M`, `A(DRC_M, shift DRC_M (e + 1)) ≤ A(DRC_M, shift DRC_M e)`. -/
theorem drc_hellingerAff_antitone_step (M : ℕ) {e : ℤ} (he0 : 0 ≤ e) (heM : e ≤ 2 * (M : ℤ)) :
    hellingerAff (drcPMF M) (shift (drcPMF M) (e + 1)) ≤
      hellingerAff (drcPMF M) (shift (drcPMF M) e) := by
  by_cases heLast : e = 2 * (M : ℤ)
  · subst heLast
    have hzero : hellingerAff (drcPMF M) (shift (drcPMF M) (2 * (M : ℤ) + 1)) = 0 := by
      unfold hellingerAff shift
      have hz : ∀ x : ℤ, Real.sqrt (drcPMF M x * drcPMF M (x - (2 * (M : ℤ) + 1))) = 0 := by
        intro x
        by_cases h1 : -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ)
        · have h2 : ¬ (-(M : ℤ) ≤ x - (2 * (M : ℤ) + 1) ∧ x - (2 * (M : ℤ) + 1) ≤ (M : ℤ)) := by omega
          unfold drcPMF
          simp only [h2, ↓reduceIte, mul_zero, Real.sqrt_zero]
        · unfold drcPMF
          simp only [h1, ↓reduceIte, zero_mul, Real.sqrt_zero]
      simp [hz]
    rw [hzero]
    exact hellingerAff_nonneg _ _
  · have he1M : e + 1 ≤ 2 * (M : ℤ) := by omega
    rw [drc_hellingerAff_eq M he0 heM, drc_hellingerAff_eq M (by omega) he1M]
    set θ : ℝ := drcTheta M
    have hsin_pos : 0 < Real.sin θ := sin_drcTheta_pos M
    have hden_pos : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hcos_le : Real.cos (((e + 1 : ℤ) : ℝ) * θ) ≤ Real.cos ((e : ℝ) * θ) := by
      apply Real.strictAntiOn_cos.antitoneOn
      · constructor
        · exact mul_nonneg (by exact_mod_cast he0) (drcTheta_pos M).le
        · have hlt : (e : ℝ) ≤ 2 * (M : ℝ) + 2 := by
            have : e ≤ 2 * (M : ℤ) + 2 := by omega
            exact_mod_cast this
          have hpi : (2 * (M : ℝ) + 2) * θ = Real.pi := by
            simp only [θ, drcTheta]; field_simp
          nlinarith [drcTheta_pos M]
      · constructor
        · exact mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ e + 1)) (drcTheta_pos M).le
        · have hlt : ((e + 1 : ℤ) : ℝ) ≤ 2 * (M : ℝ) + 2 := by
            have : e + 1 ≤ 2 * (M : ℤ) + 2 := by omega
            exact_mod_cast this
          have hpi : (2 * (M : ℝ) + 2) * θ = Real.pi := by
            simp only [θ, drcTheta]; field_simp
          nlinarith [drcTheta_pos M]
      · push_cast
        nlinarith [drcTheta_pos M]
    have hsin_e1_nonneg : 0 ≤ Real.sin (((e : ℝ) + 1) * θ) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have heR : (0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he0
        have hθ := (drcTheta_pos M).le
        positivity
      · have hlt : (e : ℝ) + 1 ≤ 2 * (M : ℝ) + 2 := by
          have : e + 1 ≤ 2 * (M : ℤ) + 2 := by omega
          exact_mod_cast this
        have hpi : (2 * (M : ℝ) + 2) * θ = Real.pi := by
          simp only [θ, drcTheta]; field_simp
        nlinarith [drcTheta_pos M]
    have hsin_diff :
        Real.sin ((((e + 1 : ℤ) : ℝ) + 1) * θ) / Real.sin θ -
          Real.sin (((e : ℝ) + 1) * θ) / Real.sin θ ≤ Real.cos (((e + 1 : ℤ) : ℝ) * θ) := by
      rw [← sub_div, div_le_iff₀ hsin_pos]
      have harg : ((((e + 1 : ℤ) : ℝ) + 1) * θ) = (((e : ℝ) + 1) * θ) + θ := by
        push_cast; ring
      have harg2 : (((e + 1 : ℤ) : ℝ) * θ) = ((e : ℝ) + 1) * θ := by
        push_cast; ring
      rw [harg, harg2, Real.sin_add]
      have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
      nlinarith
    have hcoef_nonneg : 0 ≤ 2 * (M : ℝ) + 1 - (e : ℝ) := by
      have : e ≤ 2 * (M : ℤ) + 1 := by omega
      have hR : (e : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hmain : (2 * (M : ℝ) + 1 - ((e + 1 : ℤ) : ℝ)) * Real.cos (((e + 1 : ℤ) : ℝ) * θ) +
        Real.cos (((e + 1 : ℤ) : ℝ) * θ) ≤
        (2 * (M : ℝ) + 1 - (e : ℝ)) * Real.cos ((e : ℝ) * θ) := by
      push_cast at hcos_le ⊢
      nlinarith
    linarith

/-- For any integer shift `e` with `|e| ≤ B`, `A(DRC_M, shift DRC_M B) ≤ A(DRC_M, shift DRC_M e)`. -/
theorem drc_hellingerAff_ge_of_abs_le (M B : ℕ) {e : ℤ} (he : |e| ≤ (B : ℤ)) :
    hellingerAff (drcPMF M) (shift (drcPMF M) (B : ℤ)) ≤
      hellingerAff (drcPMF M) (shift (drcPMF M) e) := by
  suffices hnat : ∀ (a b : ℕ), a ≤ b →
      hellingerAff (drcPMF M) (shift (drcPMF M) (b : ℤ)) ≤
        hellingerAff (drcPMF M) (shift (drcPMF M) (a : ℤ)) by
    rcases le_total 0 e with he0 | he0
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le he0
      have hab : a ≤ B := by
        rw [abs_of_nonneg (Int.natCast_nonneg a)] at he
        exact_mod_cast he
      exact hnat a B hab
    · rw [← neg_neg e, hellingerAff_shift_neg]
      obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr he0)
      have ha' : -e = (a : ℤ) := ha
      rw [ha']
      have hab : a ≤ B := by
        rw [abs_of_nonpos he0, ha'] at he
        exact_mod_cast he
      exact hnat a B hab
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    apply le_trans _ ih
    by_cases hk : (k : ℤ) ≤ 2 * (M : ℤ)
    · push_cast
      exact drc_hellingerAff_antitone_step M (Int.natCast_nonneg k) hk
    · have hzero : hellingerAff (drcPMF M) (shift (drcPMF M) ((k + 1 : ℕ) : ℤ)) = 0 := by
        unfold hellingerAff shift
        have hz : ∀ x : ℤ,
            Real.sqrt (drcPMF M x * drcPMF M (x - ((k : ℤ) + 1))) = 0 := by
          intro x
          by_cases h1 : -(M : ℤ) ≤ x ∧ x ≤ (M : ℤ)
          · have h2 : ¬ (-(M : ℤ) ≤ x - ((k : ℤ) + 1) ∧ x - ((k : ℤ) + 1) ≤ (M : ℤ)) := by omega
            unfold drcPMF
            simp only [h2, ↓reduceIte, mul_zero, Real.sqrt_zero]
          · unfold drcPMF
            simp only [h1, ↓reduceIte, zero_mul, Real.sqrt_zero]
        push_cast
        simp [hz]
      rw [hzero]
      exact hellingerAff_nonneg _ _

/-! ### Adaptive Q-Round Interactive Mechanisms -/

/-- Transcript type of a `Q`-round interactive mechanism with per-round observations in `Obs`. -/
abbrev Transcript.{u} (Obs : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | Q + 1 => Obs × Transcript Obs Q

instance instDecidableEqTranscript {Obs : Type*} [DecidableEq Obs] :
    ∀ {Q : ℕ}, DecidableEq (Transcript Obs Q)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | _ + 1 => @instDecidableEqProd Obs (Transcript Obs _) _ instDecidableEqTranscript

/-- An adaptive `Q`-round mechanism: at each step it draws an observation `x : Obs` from
`kernel : Obs → ℝ` and then adaptively invokes `next x : AdaptiveMech Obs Q`. -/
inductive AdaptiveMech (Obs : Type*) : ℕ → Type _
  | stop : AdaptiveMech Obs 0
  | step {Q : ℕ} (kernel : Obs → ℝ) (next : Obs → AdaptiveMech Obs Q) : AdaptiveMech Obs (Q + 1)

/-- Joint probability mass function induced by an adaptive `Q`-round mechanism on `Transcript Obs Q`. -/
noncomputable def transcriptDist {Obs : Type*} :
    {Q : ℕ} → AdaptiveMech Obs Q → Transcript Obs Q → ℝ
  | 0, .stop, PUnit.unit => 1
  | _ + 1, .step k next, (x, rest) => k x * transcriptDist (next x) rest

/-- Validity predicate: every adaptive step is a finitely supported probability distribution. -/
inductive IsValidMech {Obs : Type*} : {Q : ℕ} → AdaptiveMech Obs Q → Prop
  | stop : IsValidMech .stop
  | step {Q : ℕ} {k : Obs → ℝ} {next : Obs → AdaptiveMech Obs Q}
      (hk_nonneg : ∀ x, 0 ≤ k x)
      (s : Finset Obs) (hk_supp : ∀ x, x ∉ s → k x = 0)
      (hk_sum : ∑ x ∈ s, k x = 1)
      (hnext : ∀ x, IsValidMech (next x)) :
      IsValidMech (.step k next)

lemma transcriptDist_nonneg {Obs : Type*} {Q : ℕ} {M : AdaptiveMech Obs Q}
    (hM : IsValidMech M) (τ : Transcript Obs Q) : 0 ≤ transcriptDist M τ := by
  induction hM with
  | stop => simp [transcriptDist]
  | step hk_nonneg _ _ _ _ ih =>
    rcases τ with ⟨x, rest⟩
    exact mul_nonneg (hk_nonneg x) (ih x rest)

lemma IsValidMech.exists_support_sum_one {Obs : Type*} [DecidableEq Obs] {Q : ℕ}
    {M : AdaptiveMech Obs Q} (hM : IsValidMech M) :
    ∃ S : Finset (Transcript Obs Q),
      (∀ τ, τ ∉ S → transcriptDist M τ = 0) ∧
      ∑ τ ∈ S, transcriptDist M τ = 1 := by
  induction hM with
  | stop =>
    refine ⟨{PUnit.unit}, ?_, ?_⟩
    · intro τ hτ
      cases τ
      simp at hτ
    · simp [transcriptDist]
  | @step Q' k next hk_nonneg s hk_supp hk_sum hnext ih =>
    choose Sn hSn_supp hSn_sum using ih
    let emb : (x : Obs) → Transcript Obs Q' ↪ Obs × Transcript Obs Q' :=
      fun x => ⟨fun r => (x, r), fun r₁ r₂ h => (Prod.mk.inj h).2⟩
    let S : Finset (Obs × Transcript Obs Q') := s.biUnion fun x => (Sn x).map (emb x)
    refine ⟨S, ?_, ?_⟩
    · rintro ⟨x, rest⟩ hmem
      simp only [transcriptDist]
      by_cases hx : x ∈ s
      · have hr : rest ∉ Sn x := by
          intro hr
          apply hmem
          exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_map.mpr ⟨rest, hr, rfl⟩⟩
        rw [hSn_supp x rest hr, mul_zero]
      · rw [hk_supp x hx, zero_mul]
    · have hdisj : Set.PairwiseDisjoint (s : Set Obs) (fun x => (Sn x).map (emb x)) := by
        intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_map.mp hp1 with ⟨r₁, _, rfl⟩
        rcases Finset.mem_map.mp hp2 with ⟨r₂, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
      rw [Finset.sum_biUnion hdisj]
      calc ∑ x ∈ s, ∑ p ∈ (Sn x).map (emb x), transcriptDist (.step k next) p
          = ∑ x ∈ s, ∑ r ∈ Sn x, (k x * transcriptDist (next x) r) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_map]
            rfl
        _ = ∑ x ∈ s, k x * ∑ r ∈ Sn x, transcriptDist (next x) r := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
        _ = ∑ x ∈ s, k x * 1 := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hSn_sum x]
        _ = 1 := by simpa using hk_sum

/-- One-step factorization of Hellinger affinity for adaptive mechanisms. -/
lemma hellingerAff_step {Obs : Type*} [DecidableEq Obs] {Q : ℕ}
    {k₁ k₂ : Obs → ℝ} {n₁ n₂ : Obs → AdaptiveMech Obs Q}
    (h₁ : IsValidMech (.step k₁ n₁)) (h₂ : IsValidMech (.step k₂ n₂)) :
    hellingerAff (transcriptDist (.step k₁ n₁)) (transcriptDist (.step k₂ n₂)) =
      ∑' x : Obs, Real.sqrt (k₁ x * k₂ x) *
        hellingerAff (transcriptDist (n₁ x)) (transcriptDist (n₂ x)) := by
  cases h₁ with
  | step hk₁_nonneg s₁ hk₁_supp _ hn₁ =>
    cases h₂ with
    | step hk₂_nonneg _ _ _ hn₂ =>
      have hsupp₁ : ∀ x, ∃ S : Finset (Transcript Obs Q),
          (∀ r, r ∉ S → transcriptDist (n₁ x) r = 0) ∧ ∑ r ∈ S, transcriptDist (n₁ x) r = 1 :=
        fun x => (hn₁ x).exists_support_sum_one
      choose Sn hSn_supp _ using hsupp₁
      let emb : (x : Obs) → Transcript Obs Q ↪ Obs × Transcript Obs Q :=
        fun x => ⟨fun r => (x, r), fun r₁ r₂ h => (Prod.mk.inj h).2⟩
      let S : Finset (Transcript Obs (Q + 1)) := s₁.biUnion fun x => (Sn x).map (emb x)
      unfold hellingerAff
      rw [tsum_eq_sum (s := S)]
      · have hdisj : Set.PairwiseDisjoint (s₁ : Set Obs) (fun x => (Sn x).map (emb x)) := by
          intro x₁ _ x₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_map.mp hp1 with ⟨r₁, _, rfl⟩
          rcases Finset.mem_map.mp hp2 with ⟨r₂, _, h⟩
          exact hne (Prod.mk.inj h).1.symm
        rw [Finset.sum_biUnion hdisj]
        symm
        rw [tsum_eq_sum (s := s₁)]
        · apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_map]
          have hrhs :
              Real.sqrt (k₁ x * k₂ x) *
                ∑' r : Transcript Obs Q,
                  Real.sqrt (transcriptDist (n₁ x) r * transcriptDist (n₂ x) r) =
              Real.sqrt (k₁ x * k₂ x) *
                ∑ r ∈ Sn x, Real.sqrt (transcriptDist (n₁ x) r * transcriptDist (n₂ x) r) := by
            congr 1
            exact tsum_eq_sum fun r hr => by rw [hSn_supp x r hr, zero_mul, Real.sqrt_zero]
          refine hrhs.trans ?_
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          change Real.sqrt (k₁ x * k₂ x) *
              Real.sqrt (transcriptDist (n₁ x) r * transcriptDist (n₂ x) r) =
            Real.sqrt ((k₁ x * transcriptDist (n₁ x) r) * (k₂ x * transcriptDist (n₂ x) r))
          rw [← Real.sqrt_mul (mul_nonneg (hk₁_nonneg x) (hk₂_nonneg x))]
          congr 1
          ring
        · intro x hx
          rw [hk₁_supp x hx, zero_mul, Real.sqrt_zero, zero_mul]
      · rintro ⟨x, r⟩ hmem
        simp only [transcriptDist]
        by_cases hx : x ∈ s₁
        · have hr : r ∉ Sn x := by
            intro hr
            apply hmem
            exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_map.mpr ⟨r, hr, rfl⟩⟩
          rw [hSn_supp x r hr, mul_zero, zero_mul, Real.sqrt_zero]
        · rw [hk₁_supp x hx, zero_mul, zero_mul, Real.sqrt_zero]

/-- Recursive predicate: every adaptive step has Hellinger affinity at least `A_min`. -/
inductive StepAffGe {Obs : Type*} (A_min : ℝ) :
    {Q : ℕ} → AdaptiveMech Obs Q → AdaptiveMech Obs Q → Prop
  | stop : StepAffGe A_min .stop .stop
  | step {Q : ℕ} {k₁ k₂ : Obs → ℝ} {n₁ n₂ : Obs → AdaptiveMech Obs Q}
      (hk : A_min ≤ hellingerAff k₁ k₂)
      (hnext : ∀ x, StepAffGe A_min (n₁ x) (n₂ x)) :
      StepAffGe A_min (.step k₁ n₁) (.step k₂ n₂)

/-- **Theorem 4a (Adaptive Q-Round Hellinger Affinity Chain Rule)**:
If every adaptive step has Hellinger affinity at least `A_min ≥ 0`, then the `Q`-round
joint transcript distributions have Hellinger affinity at least `A_min ^ Q`. -/
theorem adaptive_hellingerAff_ge {Obs : Type*} [DecidableEq Obs] {Q : ℕ} {A_min : ℝ}
    (hA : 0 ≤ A_min) {M₁ M₂ : AdaptiveMech Obs Q}
    (h₁ : IsValidMech M₁) (h₂ : IsValidMech M₂)
    (hstep : StepAffGe A_min M₁ M₂) :
    A_min ^ Q ≤ hellingerAff (transcriptDist M₁) (transcriptDist M₂) := by
  induction hstep with
  | stop =>
    simp only [pow_zero]
    unfold hellingerAff transcriptDist
    rw [tsum_eq_sum (s := ({PUnit.unit} : Finset (Transcript Obs 0)))]
    · simp
    · intro x hx; cases x; simp at hx
  | @step Q k₁ k₂ n₁ n₂ hk hnext ih =>
    rw [hellingerAff_step h₁ h₂]
    cases h₁ with
    | step hk₁_nonneg s₁ hk₁_supp _ hn₁ =>
      cases h₂ with
      | step hk₂_nonneg _ _ _ hn₂ =>
        rw [tsum_eq_sum (s := s₁) (fun x hx => by rw [hk₁_supp x hx, zero_mul, Real.sqrt_zero, zero_mul])]
        calc A_min ^ (Q + 1)
            = A_min * A_min ^ Q := by ring
          _ ≤ hellingerAff k₁ k₂ * A_min ^ Q :=
              mul_le_mul_of_nonneg_right hk (pow_nonneg hA Q)
          _ = (∑ x ∈ s₁, Real.sqrt (k₁ x * k₂ x)) * A_min ^ Q := by
              congr 1
              unfold hellingerAff
              exact tsum_eq_sum (fun x hx => by rw [hk₁_supp x hx, zero_mul, Real.sqrt_zero])
          _ = ∑ x ∈ s₁, Real.sqrt (k₁ x * k₂ x) * A_min ^ Q := Finset.sum_mul _ _ _
          _ ≤ ∑ x ∈ s₁, Real.sqrt (k₁ x * k₂ x) *
                hellingerAff (transcriptDist (n₁ x)) (transcriptDist (n₂ x)) := by
              apply Finset.sum_le_sum
              intro x _
              exact mul_le_mul_of_nonneg_left (ih x (hn₁ x) (hn₂ x)) (Real.sqrt_nonneg _)

/-- Recursive predicate: along every transcript path, the sum of per-step squared Hellinger
costs is bounded by `budget`. -/
inductive StepHellingerSqBudget {Obs : Type*} :
    {Q : ℕ} → ℝ → AdaptiveMech Obs Q → AdaptiveMech Obs Q → Prop
  | stop {b : ℝ} (hb : 0 ≤ b) : StepHellingerSqBudget b .stop .stop
  | step {Q : ℕ} {b c : ℝ} {k₁ k₂ : Obs → ℝ} {n₁ n₂ : Obs → AdaptiveMech Obs Q}
      (hc0 : 0 ≤ c) (hcb : c ≤ b)
      (hk : hellingerSq k₁ k₂ ≤ c)
      (hnext : ∀ x, StepHellingerSqBudget (b - c) (n₁ x) (n₂ x)) :
      StepHellingerSqBudget b (.step k₁ n₁) (.step k₂ n₂)

/-- **Theorem 4b (Adaptive Squared-Hellinger Subadditivity under Adaptive Cost Budgets)**:
If along every transcript path the sum of per-round squared Hellinger costs is at most `budget`,
then the joint `Q`-round squared Hellinger distance is at most `budget`. -/
theorem adaptive_hellingerSq_le_of_budget {Obs : Type*} [DecidableEq Obs] {Q : ℕ} {budget : ℝ}
    {M₁ M₂ : AdaptiveMech Obs Q}
    (h₁ : IsValidMech M₁) (h₂ : IsValidMech M₂)
    (hbud : StepHellingerSqBudget budget M₁ M₂) :
    hellingerSq (transcriptDist M₁) (transcriptDist M₂) ≤ budget := by
  induction hbud with
  | stop hb =>
    unfold hellingerSq hellingerAff transcriptDist
    rw [tsum_eq_sum (s := ({PUnit.unit} : Finset (Transcript Obs 0)))]
    · simpa using hb
    · intro x hx; cases x; simp at hx
  | @step Q b c k₁ k₂ n₁ n₂ hc0 hcb hk hnext ih =>
    by_cases hb1 : 1 ≤ b
    · unfold hellingerSq
      linarith [hellingerAff_nonneg (transcriptDist (.step k₁ n₁)) (transcriptDist (.step k₂ n₂))]
    · have hc1 : c ≤ 1 := by linarith
      have hrem1 : b - c ≤ 1 := by linarith
      have hrem0 : 0 ≤ b - c := by linarith
      unfold hellingerSq
      rw [hellingerAff_step h₁ h₂]
      cases h₁ with
      | step hk₁_nonneg s₁ hk₁_supp _ hn₁ =>
        cases h₂ with
        | step hk₂_nonneg _ _ _ hn₂ =>
          rw [tsum_eq_sum (s := s₁)
            (fun x hx => by rw [hk₁_supp x hx, zero_mul, Real.sqrt_zero, zero_mul])]
          have haff_ge : 1 - c ≤ hellingerAff k₁ k₂ := by
            unfold hellingerSq at hk; linarith
          have hsum_ge :
              (1 - c) * (1 - (b - c)) ≤
                ∑ x ∈ s₁, Real.sqrt (k₁ x * k₂ x) *
                  hellingerAff (transcriptDist (n₁ x)) (transcriptDist (n₂ x)) := by
            calc (1 - c) * (1 - (b - c))
                ≤ hellingerAff k₁ k₂ * (1 - (b - c)) :=
                  mul_le_mul_of_nonneg_right haff_ge (by linarith)
              _ = (∑ x ∈ s₁, Real.sqrt (k₁ x * k₂ x)) * (1 - (b - c)) := by
                  congr 1
                  unfold hellingerAff
                  exact tsum_eq_sum (fun x hx => by rw [hk₁_supp x hx, zero_mul, Real.sqrt_zero])
              _ = ∑ x ∈ s₁, Real.sqrt (k₁ x * k₂ x) * (1 - (b - c)) := Finset.sum_mul _ _ _
              _ ≤ ∑ x ∈ s₁, Real.sqrt (k₁ x * k₂ x) *
                    hellingerAff (transcriptDist (n₁ x)) (transcriptDist (n₂ x)) := by
                  apply Finset.sum_le_sum
                  intro x _
                  have ihx := ih x (hn₁ x) (hn₂ x)
                  unfold hellingerSq at ihx
                  exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
          nlinarith

/-! ### Le Cam Total Variation & Micciancio-Walter Bit-Security Preservation -/

/-- Finite-sum Cauchy-Schwarz inequality `(∑ a_i b_i)^2 ≤ (∑ a_i^2) (∑ b_i^2)`. -/
lemma sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) := by
  by_cases ha : ∑ i ∈ s, a i ^ 2 = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := by
      intro i hi
      have hle : a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hi
      have : a i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have hsum0 : ∑ i ∈ s, a i * b i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, zero_mul]
    rw [hsum0, ha]; norm_num
  · have ha_pos : 0 < ∑ i ∈ s, a i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm ha)
    set t : ℝ := (∑ i ∈ s, a i * b i) / (∑ i ∈ s, a i ^ 2)
    have hnn : 0 ≤ ∑ i ∈ s, (t * a i - b i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i ∈ s, (t * a i - b i) ^ 2 =
        t ^ 2 * (∑ i ∈ s, a i ^ 2) - 2 * t * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
      have hterm : ∀ i ∈ s, (t * a i - b i) ^ 2 =
          t ^ 2 * a i ^ 2 - 2 * t * (a i * b i) + b i ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp] at hnn
    have hclear : 0 ≤ (t ^ 2 * (∑ i ∈ s, a i ^ 2) - 2 * t * (∑ i ∈ s, a i * b i) +
        (∑ i ∈ s, b i ^ 2)) * (∑ i ∈ s, a i ^ 2) :=
      mul_nonneg hnn ha_pos.le
    have hid : (t ^ 2 * (∑ i ∈ s, a i ^ 2) - 2 * t * (∑ i ∈ s, a i * b i) +
        (∑ i ∈ s, b i ^ 2)) * (∑ i ∈ s, a i ^ 2) =
        (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, b i ^ 2) - (∑ i ∈ s, a i * b i) ^ 2 := by
      simp only [t]
      field_simp [ne_of_gt ha_pos]
      ring
    linarith

/-- **Exact Le Cam Inequality**: `TV(P, Q) ≤ √(1 - A(P, Q)^2)`. -/
theorem tvDist_le_sqrt_one_sub_hellingerAff_sq {α : Type*} [DecidableEq α]
    {P Q : α → ℝ} {S_P S_Q : Finset α}
    (hP_nonneg : ∀ x, 0 ≤ P x) (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hP_supp : ∀ x, x ∉ S_P → P x = 0) (hQ_supp : ∀ x, x ∉ S_Q → Q x = 0)
    (hP_sum : ∑ x ∈ S_P, P x = 1) (hQ_sum : ∑ x ∈ S_Q, Q x = 1) :
    tvDist P Q ≤ Real.sqrt (1 - hellingerAff P Q ^ 2) := by
  let S := S_P ∪ S_Q
  have hPS : ∀ x, x ∉ S → P x = 0 := fun x hx => hP_supp x (fun h => hx (Finset.mem_union_left _ h))
  have hQS : ∀ x, x ∉ S → Q x = 0 := fun x hx => hQ_supp x (fun h => hx (Finset.mem_union_right _ h))
  have hP_sumS : ∑ x ∈ S, P x = 1 := by
    rw [← hP_sum]
    exact (Finset.sum_subset Finset.subset_union_left (fun x _ hx => hP_supp x hx)).symm
  have hQ_sumS : ∑ x ∈ S, Q x = 1 := by
    rw [← hQ_sum]
    exact (Finset.sum_subset Finset.subset_union_right (fun x _ hx => hQ_supp x hx)).symm
  have htv_eq : tvDist P Q = (1 / 2) * ∑ x ∈ S, |P x - Q x| := by
    unfold tvDist
    congr 1
    exact tsum_eq_sum fun x hx => by rw [hPS x hx, hQS x hx, sub_self, abs_zero]
  have haff_eq : hellingerAff P Q = ∑ x ∈ S, Real.sqrt (P x * Q x) := by
    unfold hellingerAff
    exact tsum_eq_sum fun x hx => by rw [hPS x hx, zero_mul, Real.sqrt_zero]
  have hdiff : ∀ x ∈ S, |P x - Q x| =
      |Real.sqrt (P x) - Real.sqrt (Q x)| * (Real.sqrt (P x) + Real.sqrt (Q x)) := by
    intro x _
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (P x)) (Real.sqrt_nonneg (Q x))), ← abs_mul]
    congr 1
    have hp := Real.sq_sqrt (hP_nonneg x)
    have hq := Real.sq_sqrt (hQ_nonneg x)
    nlinarith
  have hcs := sum_mul_sq_le_sq_mul_sq S
    (fun x => |Real.sqrt (P x) - Real.sqrt (Q x)|)
    (fun x => Real.sqrt (P x) + Real.sqrt (Q x))
  have hsum_minus : ∑ x ∈ S, |Real.sqrt (P x) - Real.sqrt (Q x)| ^ 2 =
      2 - 2 * hellingerAff P Q := by
    have hterm : ∀ x ∈ S, |Real.sqrt (P x) - Real.sqrt (Q x)| ^ 2 =
        P x + Q x - 2 * Real.sqrt (P x * Q x) := by
      intro x _
      rw [sq_abs, sub_sq, Real.sq_sqrt (hP_nonneg x), Real.sq_sqrt (hQ_nonneg x),
        Real.sqrt_mul (hP_nonneg x)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP_sumS, hQ_sumS, ← haff_eq]
    ring
  have hsum_plus : ∑ x ∈ S, (Real.sqrt (P x) + Real.sqrt (Q x)) ^ 2 =
      2 + 2 * hellingerAff P Q := by
    have hterm : ∀ x ∈ S, (Real.sqrt (P x) + Real.sqrt (Q x)) ^ 2 =
        P x + Q x + 2 * Real.sqrt (P x * Q x) := by
      intro x _
      rw [add_sq, Real.sq_sqrt (hP_nonneg x), Real.sq_sqrt (hQ_nonneg x),
        Real.sqrt_mul (hP_nonneg x)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP_sumS, hQ_sumS, ← haff_eq]
    ring
  rw [hsum_minus, hsum_plus] at hcs
  have hsq : tvDist P Q ^ 2 ≤ 1 - hellingerAff P Q ^ 2 := by
    rw [htv_eq, Finset.sum_congr rfl hdiff]
    nlinarith
  have htv_nn : 0 ≤ tvDist P Q := by
    rw [htv_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => abs_nonneg _)
  calc tvDist P Q = Real.sqrt (tvDist P Q ^ 2) := (Real.sqrt_sq htv_nn).symm
    _ ≤ Real.sqrt (1 - hellingerAff P Q ^ 2) := Real.sqrt_le_sqrt hsq

/-- **Le Cam Squared-Hellinger TV Bound**: `TV(P, Q) ≤ √(2 H²(P, Q))`. -/
theorem tvDist_le_sqrt_two_mul_hellingerSq {α : Type*} [DecidableEq α]
    {P Q : α → ℝ} {S_P S_Q : Finset α}
    (hP_nonneg : ∀ x, 0 ≤ P x) (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hP_supp : ∀ x, x ∉ S_P → P x = 0) (hQ_supp : ∀ x, x ∉ S_Q → Q x = 0)
    (hP_sum : ∑ x ∈ S_P, P x = 1) (hQ_sum : ∑ x ∈ S_Q, Q x = 1) :
    tvDist P Q ≤ Real.sqrt (2 * hellingerSq P Q) := by
  apply le_trans (tvDist_le_sqrt_one_sub_hellingerAff_sq hP_nonneg hQ_nonneg hP_supp hQ_supp
    hP_sum hQ_sum)
  apply Real.sqrt_le_sqrt
  unfold hellingerSq
  have hA0 : 0 ≤ hellingerAff P Q := hellingerAff_nonneg P Q
  have hA1 : hellingerAff P Q ≤ 1 := by
    apply hellingerAff_le_one_of_sum_eq_one (s := S_P) hP_nonneg hQ_nonneg hP_supp hP_sum
    have hS : ∑ x ∈ S_P, Q x ≤ ∑ x ∈ S_P ∪ S_Q, Q x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hQ_nonneg x)
    have hU : ∑ x ∈ S_P ∪ S_Q, Q x = 1 := by
      rw [← hQ_sum]
      exact (Finset.sum_subset Finset.subset_union_right (fun x _ hx => hQ_supp x hx)).symm
    linarith
  nlinarith

/-- **Micciancio–Walter / Yasunaga Search & Decision Bit-Security Preservation**:
For ANY event `E` and any finitely supported probability distributions `P, Q`,
`P(E) ≤ 2 Q(E) + 4 H²(P, Q)`. -/
theorem mw_bit_security_hellinger {α : Type*} [DecidableEq α]
    {P Q : α → ℝ} {S_P S_Q : Finset α}
    (hP_nonneg : ∀ x, 0 ≤ P x) (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hP_supp : ∀ x, x ∉ S_P → P x = 0) (hQ_supp : ∀ x, x ∉ S_Q → Q x = 0)
    (hP_sum : ∑ x ∈ S_P, P x = 1) (hQ_sum : ∑ x ∈ S_Q, Q x = 1)
    (E : α → Prop) [DecidablePred E] :
    (∑' x : α, if E x then P x else 0) ≤
      2 * (∑' x : α, if E x then Q x else 0) + 4 * hellingerSq P Q := by
  let S := S_P ∪ S_Q
  have hPS : ∀ x, x ∉ S → P x = 0 := fun x hx => hP_supp x (fun h => hx (Finset.mem_union_left _ h))
  have hQS : ∀ x, x ∉ S → Q x = 0 := fun x hx => hQ_supp x (fun h => hx (Finset.mem_union_right _ h))
  have hP_sumS : ∑ x ∈ S, P x = 1 := by
    rw [← hP_sum]
    exact (Finset.sum_subset Finset.subset_union_left (fun x _ hx => hP_supp x hx)).symm
  have hQ_sumS : ∑ x ∈ S, Q x = 1 := by
    rw [← hQ_sum]
    exact (Finset.sum_subset Finset.subset_union_right (fun x _ hx => hQ_supp x hx)).symm
  have hPE : (∑' x : α, if E x then P x else 0) = ∑ x ∈ S, if E x then P x else 0 :=
    tsum_eq_sum fun x hx => by rw [hPS x hx, ite_self]
  have hQE : (∑' x : α, if E x then Q x else 0) = ∑ x ∈ S, if E x then Q x else 0 :=
    tsum_eq_sum fun x hx => by rw [hQS x hx, ite_self]
  have haff_eq : hellingerAff P Q = ∑ x ∈ S, Real.sqrt (P x * Q x) := by
    unfold hellingerAff
    exact tsum_eq_sum fun x hx => by rw [hPS x hx, zero_mul, Real.sqrt_zero]
  rw [hPE, hQE]
  have hpt : ∀ x ∈ S,
      (if E x then P x else 0) ≤
        2 * (if E x then Q x else 0) + 2 * (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 := by
    intro x _
    split_ifs
    · have h1 : 0 ≤ (Real.sqrt (P x) - 2 * Real.sqrt (Q x)) ^ 2 := sq_nonneg _
      have hp := Real.sq_sqrt (hP_nonneg x)
      have hq := Real.sq_sqrt (hQ_nonneg x)
      nlinarith
    · positivity
  have hsum_diff : ∑ x ∈ S, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 = 2 * hellingerSq P Q := by
    have hterm : ∀ x ∈ S, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2 =
        P x + Q x - 2 * Real.sqrt (P x * Q x) := by
      intro x _
      rw [sub_sq, Real.sq_sqrt (hP_nonneg x), Real.sq_sqrt (hQ_nonneg x),
        Real.sqrt_mul (hP_nonneg x)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hP_sumS, hQ_sumS, ← haff_eq]
    unfold hellingerSq
    ring
  calc ∑ x ∈ S, (if E x then P x else 0)
      ≤ ∑ x ∈ S, (2 * (if E x then Q x else 0) + 2 * (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * (∑ x ∈ S, if E x then Q x else 0) +
        2 * (∑ x ∈ S, (Real.sqrt (P x) - Real.sqrt (Q x)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (∑ x ∈ S, if E x then Q x else 0) + 4 * hellingerSq P Q := by
        rw [hsum_diff]; ring

/-! ### Adaptive Q-Query DRC Theorems -/

/-- An adaptive `Q`-round adversary choosing shift vectors `e_t(hist) : Fin N → ℤ`. -/
inductive AdaptiveShiftTree (N : ℕ) : ℕ → Type
  | stop : AdaptiveShiftTree N 0
  | step {Q : ℕ} (e : Fin N → ℤ) (next : (Fin N → ℤ) → AdaptiveShiftTree N Q) :
      AdaptiveShiftTree N (Q + 1)

/-- Real DRC transcript mechanism: at each round, outputs `shift (prodDRC M N) e`. -/
noncomputable def drcRealMech (M N : ℕ) : {Q : ℕ} → AdaptiveShiftTree N Q → AdaptiveMech (Fin N → ℤ) Q
  | 0, .stop => .stop
  | _ + 1, .step e next => .step (shift (prodDRC M N) e) (fun x => drcRealMech M N (next x))

/-- Ideal DRC transcript mechanism: at each round, outputs unshifted `prodDRC M N`. -/
noncomputable def drcIdealMech (M N : ℕ) : (Q : ℕ) → AdaptiveMech (Fin N → ℤ) Q
  | 0 => .stop
  | Q + 1 => .step (prodDRC M N) (fun _ => drcIdealMech M N Q)

lemma drcRealMech_valid (M N : ℕ) {Q : ℕ} (T : AdaptiveShiftTree N Q) :
    IsValidMech (drcRealMech M N T) := by
  induction T with
  | stop => exact .stop
  | step e next ih =>
    let emb : (Fin N → ℤ) ↪ (Fin N → ℤ) := (Equiv.addRight e).toEmbedding
    refine .step (fun x => prodDRC_nonneg M N (x - e)) ((box M N).map emb) ?_ ?_ ih
    · intro x hx
      unfold shift
      apply prodDRC_supp M N
      intro hmem
      apply hx
      exact Finset.mem_map.mpr ⟨x - e, hmem, sub_add_cancel x e⟩
    · rw [Finset.sum_map]
      have hcongr : ∑ y ∈ box M N, shift (prodDRC M N) e (emb y) = ∑ y ∈ box M N, prodDRC M N y := by
        apply Finset.sum_congr rfl
        intro y _
        change prodDRC M N (y + e - e) = prodDRC M N y
        rw [add_sub_cancel_right]
      rw [hcongr]
      exact prodDRC_sum_eq_one M N

lemma drcIdealMech_valid (M N Q : ℕ) : IsValidMech (drcIdealMech M N Q) := by
  induction Q with
  | zero => exact .stop
  | succ Q ih =>
    exact .step (prodDRC_nonneg M N) (box M N) (fun x hx => prodDRC_supp M N hx)
      (prodDRC_sum_eq_one M N) (fun _ => ih)

/-- Per-coordinate `ℓ_∞` bound `∀ j, |e_t j| ≤ B` at every node of an adaptive shift tree. -/
inductive ShiftLinfBounded {N : ℕ} (B : ℕ) : {Q : ℕ} → AdaptiveShiftTree N Q → Prop
  | stop : ShiftLinfBounded B .stop
  | step {Q : ℕ} {e : Fin N → ℤ} {next : (Fin N → ℤ) → AdaptiveShiftTree N Q}
      (he : ∀ j : Fin N, |e j| ≤ (B : ℤ))
      (hnext : ∀ x, ShiftLinfBounded B (next x)) :
      ShiftLinfBounded B (.step e next)

/-- Adaptive `ℓ_2`-squared budget `∑_t ∑_j (e_t j)^2 ≤ E2Sq` along every transcript path. -/
inductive ShiftL2Budget {N : ℕ} : {Q : ℕ} → ℝ → AdaptiveShiftTree N Q → Prop
  | stop {E2Sq : ℝ} (h0 : 0 ≤ E2Sq) : ShiftL2Budget E2Sq .stop
  | step {Q : ℕ} {E2Sq : ℝ} {e : Fin N → ℤ} {next : (Fin N → ℤ) → AdaptiveShiftTree N Q}
      (hle : ∑ j : Fin N, (e j : ℝ) ^ 2 ≤ E2Sq)
      (hnext : ∀ x, ShiftL2Budget (E2Sq - ∑ j : Fin N, (e j : ℝ) ^ 2) (next x)) :
      ShiftL2Budget E2Sq (.step e next)

/-- Symmetry of Hellinger affinity: `A(P, Q) = A(Q, P)`. -/
lemma hellingerAff_comm {α : Type*} (P Q : α → ℝ) : hellingerAff P Q = hellingerAff Q P := by
  unfold hellingerAff
  exact tsum_congr fun x => by rw [mul_comm]

lemma hellingerSq_comm {α : Type*} (P Q : α → ℝ) : hellingerSq P Q = hellingerSq Q P := by
  unfold hellingerSq; rw [hellingerAff_comm]

/-- **Theorem 4c (Adaptive Q-Query DRC Hellinger Affinity Lower Bound)**:
If every adaptive shift satisfies `∀ j, |e_t j| ≤ B`, then
`A(realDist, idealDist) ≥ A(DRC_M, shift DRC_M B) ^ (Q * N)`. -/
theorem adaptive_drc_hellingerAff_ge {M N Q B : ℕ} (T : AdaptiveShiftTree N Q)
    (hB : ShiftLinfBounded B T) :
    (hellingerAff (drcPMF M) (shift (drcPMF M) (B : ℤ))) ^ (Q * N) ≤
      hellingerAff (transcriptDist (drcRealMech M N T)) (transcriptDist (drcIdealMech M N Q)) := by
  have hstep : StepAffGe ((hellingerAff (drcPMF M) (shift (drcPMF M) (B : ℤ))) ^ N)
      (drcRealMech M N T) (drcIdealMech M N Q) := by
    induction hB with
    | stop => exact .stop
    | step he _ ih =>
      refine .step ?_ ih
      rw [hellingerAff_comm (shift (prodDRC M N) _), prodDRC_hellingerAff_eq]
      have hpow : (hellingerAff (drcPMF M) (shift (drcPMF M) (B : ℤ))) ^ N =
          ∏ _j : Fin N, hellingerAff (drcPMF M) (shift (drcPMF M) (B : ℤ)) := by simp
      rw [hpow]
      exact prod_le_prod_of_nonneg (fun _ _ => hellingerAff_nonneg _ _)
        (fun j _ => drc_hellingerAff_ge_of_abs_le M B (he j))
  have h := adaptive_hellingerAff_ge (pow_nonneg (hellingerAff_nonneg _ _) N)
    (drcRealMech_valid M N T) (drcIdealMech_valid M N Q) hstep
  simpa [pow_mul, mul_comm] using h

/-- **Theorem 4d (Adaptive Q-Query DRC `ℓ_2`-Budget Squared-Hellinger & TV Bounds)**:
If along every transcript path `∑_t ‖e_t‖₂² ≤ E2Sq`, then
`H²(realDist, idealDist) ≤ π² E2Sq / (8 (M + 1)²)` and
`TV(realDist, idealDist) ≤ π √E2Sq / (2 (M + 1))`. -/
theorem adaptive_drc_l2_hellingerSq_le {M N Q : ℕ} {E2Sq : ℝ} (T : AdaptiveShiftTree N Q)
    (hbud : ShiftL2Budget E2Sq T) :
    hellingerSq (transcriptDist (drcRealMech M N T)) (transcriptDist (drcIdealMech M N Q)) ≤
      Real.pi ^ 2 * E2Sq / (8 * ((M : ℝ) + 1) ^ 2) := by
  have hstep : StepHellingerSqBudget (Real.pi ^ 2 * E2Sq / (8 * ((M : ℝ) + 1) ^ 2))
      (drcRealMech M N T) (drcIdealMech M N Q) := by
    induction hbud with
    | stop h0 =>
      exact .stop (by positivity)
    | @step Q' E e next hle _ ih =>
      set c : ℝ := Real.pi ^ 2 * (∑ j : Fin N, (e j : ℝ) ^ 2) / (8 * ((M : ℝ) + 1) ^ 2)
      refine .step (c := c) (by positivity) ?_ ?_ ?_
      · dsimp only [c]
        have hden : (0 : ℝ) < 8 * ((M : ℝ) + 1) ^ 2 := by positivity
        gcongr
      · rw [hellingerSq_comm]
        exact prodDRC_hellingerSq_le M N e
      · intro x
        have heq : Real.pi ^ 2 * E / (8 * ((M : ℝ) + 1) ^ 2) - c =
            Real.pi ^ 2 * (E - ∑ j : Fin N, (e j : ℝ) ^ 2) / (8 * ((M : ℝ) + 1) ^ 2) := by
          dsimp only [c]; ring
        rw [heq]
        exact ih x
  exact adaptive_hellingerSq_le_of_budget (drcRealMech_valid M N T) (drcIdealMech_valid M N Q) hstep

theorem adaptive_drc_l2_tv_le {M N Q : ℕ} {E2Sq : ℝ} (hE0 : 0 ≤ E2Sq) (T : AdaptiveShiftTree N Q)
    (hbud : ShiftL2Budget E2Sq T) :
    tvDist (transcriptDist (drcRealMech M N T)) (transcriptDist (drcIdealMech M N Q)) ≤
      Real.pi * Real.sqrt E2Sq / (2 * ((M : ℝ) + 1)) := by
  obtain ⟨S₁, hS₁_supp, hS₁_sum⟩ := (drcRealMech_valid M N T).exists_support_sum_one
  obtain ⟨S₂, hS₂_supp, hS₂_sum⟩ := (drcIdealMech_valid M N Q).exists_support_sum_one
  have hlecam := tvDist_le_sqrt_two_mul_hellingerSq
    (transcriptDist_nonneg (drcRealMech_valid M N T))
    (transcriptDist_nonneg (drcIdealMech_valid M N Q))
    hS₁_supp hS₂_supp hS₁_sum hS₂_sum
  have hh2 := adaptive_drc_l2_hellingerSq_le (M := M) T hbud
  calc tvDist (transcriptDist (drcRealMech M N T)) (transcriptDist (drcIdealMech M N Q))
      ≤ Real.sqrt (2 * hellingerSq (transcriptDist (drcRealMech M N T))
          (transcriptDist (drcIdealMech M N Q))) := hlecam
    _ ≤ Real.sqrt (2 * (Real.pi ^ 2 * E2Sq / (8 * ((M : ℝ) + 1) ^ 2))) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = Real.pi * Real.sqrt E2Sq / (2 * ((M : ℝ) + 1)) := by
        have hsq : 2 * (Real.pi ^ 2 * E2Sq / (8 * ((M : ℝ) + 1) ^ 2)) =
            (Real.pi * Real.sqrt E2Sq / (2 * ((M : ℝ) + 1))) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hE0]
          have hden : ((M : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hden]
          ring
        rw [hsq, Real.sqrt_sq (by positivity)]

lemma ShiftL2Budget.mono {N Q : ℕ} {E₁ E₂ : ℝ} {T : AdaptiveShiftTree N Q}
    (h12 : E₁ ≤ E₂) (hT : ShiftL2Budget E₁ T) : ShiftL2Budget E₂ T := by
  induction hT generalizing E₂ with
  | stop h0 => exact .stop (le_trans h0 h12)
  | step hle _ ih => exact .step (le_trans hle h12) (fun y => ih y (by linarith))

/-- **Theorem 4e (Adaptive Q-Query DRC `ℓ_∞`-Bounded Total Variation Bound)**:
If every adaptive shift obeys `∀ j, |e_t j| ≤ B`, then
`TV(realDist, idealDist) ≤ π √(Q N) B / (2 (M + 1))`. -/
theorem adaptive_drc_tv_le {M N Q B : ℕ} (T : AdaptiveShiftTree N Q)
    (hB : ShiftLinfBounded B T) :
    tvDist (transcriptDist (drcRealMech M N T)) (transcriptDist (drcIdealMech M N Q)) ≤
      Real.pi * Real.sqrt ((Q : ℝ) * (N : ℝ)) * (B : ℝ) / (2 * ((M : ℝ) + 1)) := by
  have hbud : ShiftL2Budget ((Q : ℝ) * (N : ℝ) * (B : ℝ) ^ 2) T := by
    induction hB with
    | stop => exact .stop (by positivity)
    | @step Q' e next he _ ih =>
      have hstep_le : ∑ j : Fin N, (e j : ℝ) ^ 2 ≤ (N : ℝ) * (B : ℝ) ^ 2 := by
        calc ∑ j : Fin N, (e j : ℝ) ^ 2
            ≤ ∑ _j : Fin N, (B : ℝ) ^ 2 := by
              apply Finset.sum_le_sum
              intro j _
              have habs : |(e j : ℝ)| ≤ (B : ℝ) := by exact_mod_cast he j
              rw [← sq_abs (e j : ℝ)]
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (N : ℝ) * (B : ℝ) ^ 2 := by simp
      refine .step ?_ ?_
      · have hQ1 : (1 : ℝ) ≤ ((Q' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Q'
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) * (B : ℝ) ^ 2 by positivity]
      · intro x
        refine (ih x).mono ?_
        push_cast
        linarith
  have htv := adaptive_drc_l2_tv_le (M := M) (by positivity) T hbud
  have hsqrt : Real.sqrt ((Q : ℝ) * (N : ℝ) * (B : ℝ) ^ 2) =
      Real.sqrt ((Q : ℝ) * (N : ℝ)) * (B : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg B)]
  rw [hsqrt, ← mul_assoc] at htv
  exact htv

end FHEMinimaxFlooding
