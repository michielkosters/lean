module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option autoImplicit false

/-!
# Theorem B: Unconditional Non-Adaptive RO Shannon Lower Bound Over All Finite Fields `F_q`

We build a completely self-contained finite-space Shannon information theory library
(entropy, conditional entropy, mutual information, chain rule, conditioning reduces entropy,
data processing, and Shearer's inequality) and prove:

- `exists_nonaffine_line_ge_three`: Over any finite field `F` with `|F| ≥ 3`, every non-affine
  `f : (Fin n → F) → F` restricts to a non-affine function on some 3-point affine line.
- `exists_nonaffine_plane_eq_two`: Over any finite field `F` with `|F| = 2`, every non-affine
  `f : (Fin n → F) → F` has a 2D affine plane where the 4-point sum is nonzero.
- `query_multiplicity_le`: In the JRR25 symbolic non-adaptive RO model over `F` (`n ≥ 1`),
  every non-constant projective-linear query `u · W(x)` (`u ≠ 0`) and every joint non-linear
  tuple query `(W_i(x_i))_{i ∈ S}` (`S ≠ ∅`) appears in at most `q^(n - 1)` of the `q^n` input views.
- `cond_entropy_C0_ge_lambda`: Unified Step 1 for ALL `q ≥ 2` and ALL `n ≥ 1`, proving
  `H(C₀ | G, O_pub, W₀, Δ) ≥ λ` (and `≥ λ - 4ε` under approximate secrecy `H(Δ | view_x) ≥ λ - ε`).
- `shannon_lower_bound_fq` & `shannon_lower_bound_symbolic_ro`: **Theorem B**, proving
  `H(G) ≥ (q - 1) * λ` (and `H(G) ≥ (q - 1) * (λ - 4ε)` for approximate secrecy) unconditionally
  for every non-affine `f : (Fin n → F) → F` over every finite field `F` (`|F| = q ≥ 2`).
-/

namespace ArithmeticHalfGatesBarrier

/-! ## Part 1: Self-Contained Finite Shannon Information Theory & Shearer's Inequality -/

section ShannonEntropy

/-- A finite discrete probability distribution on a finite sample space `Ω`. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_eq_one : ∑ ω : Ω, p ω = 1

namespace FinDist

variable {Ω : Type*} [Fintype Ω]

/-- Probability mass function `P(X = a)` of a random variable `X : Ω → α`. -/
noncomputable def pmf (μ : FinDist Ω) {α : Type*} (X : Ω → α) (a : α) : ℝ :=
  open Classical in
  ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω

lemma pmf_nonneg (μ : FinDist Ω) {α : Type*} (X : Ω → α) (a : α) :
    0 ≤ μ.pmf X a := by
  classical
  exact Finset.sum_nonneg fun ω _ => μ.nonneg ω

lemma sum_pmf_eq_one (μ : FinDist Ω) {α : Type*} [Fintype α] (X : Ω → α) :
    ∑ a : α, μ.pmf X a = 1 := by
  classical
  have hpart : ∑ a : α, ∑ ω ∈ Finset.univ.filter (fun ω => X ω = a), μ.p ω =
      ∑ ω : Ω, μ.p ω := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := X) (fun _ _ => Finset.mem_univ _) μ.p)
  simpa [pmf, μ.sum_eq_one] using hpart

lemma pmf_le_one (μ : FinDist Ω) {α : Type*} [Fintype α] (X : Ω → α) (a : α) :
    μ.pmf X a ≤ 1 := by
  rw [← μ.sum_pmf_eq_one X]
  exact Finset.single_le_sum (fun b _ => μ.pmf_nonneg X b) (Finset.mem_univ a)

lemma pmf_comp_eq_sum (μ : FinDist Ω) {α β : Type*} [Fintype α]
    (X : Ω → α) (f : α → β) (b : β) :
    μ.pmf (f ∘ X) b =
      open Classical in ∑ a ∈ Finset.univ.filter (fun a => f a = b), μ.pmf X a := by
  classical
  unfold pmf
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp [Function.comp]
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

lemma pmf_pair_sum_left (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a : α, μ.pmf (fun ω => (X ω, Y ω)) (a, b) = μ.pmf Y b := by
  classical
  have h := μ.pmf_comp_eq_sum (fun ω => (X ω, Y ω)) Prod.snd b
  have hcomp : Prod.snd ∘ (fun ω => (X ω, Y ω)) = Y := rfl
  rw [hcomp] at h
  rw [h]
  refine Finset.sum_bij (fun a _ => (a, b)) ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro a₁ _ a₂ _ hEq; exact congr_arg Prod.fst hEq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.symm⟩
  · intro a _; rfl

lemma pmf_pair_sum_right (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b : β, μ.pmf (fun ω => (X ω, Y ω)) (a, b) = μ.pmf X a := by
  classical
  have h := μ.pmf_comp_eq_sum (fun ω => (X ω, Y ω)) Prod.fst a
  have hcomp : Prod.fst ∘ (fun ω => (X ω, Y ω)) = X := rfl
  rw [hcomp] at h
  rw [h]
  refine Finset.sum_bij (fun b _ => (a, b)) ?_ ?_ ?_ ?_
  · intro b _; simp
  · intro b₁ _ b₂ _ hEq; exact congr_arg Prod.snd hEq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨p.2, Finset.mem_univ _, Prod.ext hp.symm rfl⟩
  · intro b _; rfl

lemma pmf_pair_le_right (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) (a : α) (b : β) :
    μ.pmf (fun ω => (X ω, Y ω)) (a, b) ≤ μ.pmf Y b := by
  rw [← μ.pmf_pair_sum_left X Y b]
  exact Finset.single_le_sum (fun a' _ => μ.pmf_nonneg _ (a', b)) (Finset.mem_univ a)

lemma pmf_pair_eq_zero_of_right_eq_zero (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) (a : α) (b : β) (h : μ.pmf Y b = 0) :
    μ.pmf (fun ω => (X ω, Y ω)) (a, b) = 0 :=
  le_antisymm ((μ.pmf_pair_le_right X Y a b).trans h.le) (μ.pmf_nonneg _ _)

/-- Shannon entropy `H(X)` in bits (base-2 logarithm). -/
noncomputable def ent (μ : FinDist Ω) {α : Type*} [Fintype α] (X : Ω → α) : ℝ :=
  (Real.log 2)⁻¹ * ∑ a : α, Real.negMulLog (μ.pmf X a)

/-- Conditional Shannon entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def condEnt (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) : ℝ :=
  μ.ent (fun ω => (X ω, Y ω)) - μ.ent Y

/-- Conditional mutual information `I(X; Y | Z) = H(X | Z) - H(X | Y, Z)`. -/
noncomputable def mutInfo (μ : FinDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  μ.condEnt X Z - μ.condEnt X (fun ω => (Y ω, Z ω))

lemma inv_log_two_pos : 0 < (Real.log 2)⁻¹ :=
  inv_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2))

lemma negMulLog_nonneg_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Real.negMulLog x := by
  unfold Real.negMulLog
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos h0 h1
    nlinarith

lemma ent_nonneg (μ : FinDist Ω) {α : Type*} [Fintype α] (X : Ω → α) :
    0 ≤ μ.ent X := by
  unfold ent
  refine mul_nonneg inv_log_two_pos.le (Finset.sum_nonneg fun a _ => ?_)
  exact negMulLog_nonneg_of_mem_Icc (μ.pmf_nonneg X a) (μ.pmf_le_one X a)

lemma ent_comp_equiv (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (e : α ≃ β) :
    μ.ent (e ∘ X) = μ.ent X := by
  classical
  unfold ent
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold pmf
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω
  simp [Function.comp, e.injective.eq_iff]

lemma ent_congr_ae (μ : FinDist Ω) {α : Type*} [Fintype α]
    (X Y : Ω → α) (h : ∀ ω, μ.p ω ≠ 0 → X ω = Y ω) :
    μ.ent X = μ.ent Y := by
  classical
  unfold ent
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold pmf
  rw [← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := Finset.univ.filter (fun ω => Y ω = a))]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hp⟩; exact ⟨(h ω hp).symm.trans hx, hp⟩
  · rintro ⟨hy, hp⟩; exact ⟨(h ω hp).trans hy, hp⟩

lemma ent_pair_comm (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) :
    μ.ent (fun ω => (X ω, Y ω)) = μ.ent (fun ω => (Y ω, X ω)) :=
  (μ.ent_comp_equiv (fun ω => (X ω, Y ω)) (Equiv.prodComm α β)).symm

lemma ent_pair_assoc (μ : FinDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.ent (fun ω => ((X ω, Y ω), Z ω)) = μ.ent (fun ω => (X ω, (Y ω, Z ω))) :=
  (μ.ent_comp_equiv (fun ω => ((X ω, Y ω), Z ω)) (Equiv.prodAssoc α β γ)).symm

lemma ent_pair_of_det (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) (f : α → β) (hf : ∀ ω, μ.p ω ≠ 0 → Y ω = f (X ω)) :
    μ.ent (fun ω => (X ω, Y ω)) = μ.ent X := by
  classical
  have h1 : μ.ent (fun ω => (X ω, Y ω)) = μ.ent (fun ω => (X ω, f (X ω))) :=
    μ.ent_congr_ae _ _ fun ω hω => Prod.ext rfl (hf ω hω)
  rw [h1]
  unfold ent
  congr 1
  have hsplit : ∑ p : α × β, Real.negMulLog (μ.pmf (fun ω => (X ω, f (X ω))) p) =
      ∑ a : α, ∑ b : β, Real.negMulLog (μ.pmf (fun ω => (X ω, f (X ω))) (a, b)) := by
    rw [Fintype.sum_prod_type]
  rw [hsplit]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · congr 1
    unfold pmf
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h, _⟩; exact h
    · intro h; exact ⟨h, congr_arg f h⟩
  · intro b _ hb
    have h0 : μ.pmf (fun ω => (X ω, f (X ω))) (a, b) = 0 := by
      unfold pmf
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hω
      exact absurd (hω.1 ▸ hω.2.symm) hb
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ (f a)) h

lemma condEnt_eq_zero_of_det (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) (f : α → β) (hf : ∀ ω, μ.p ω ≠ 0 → Y ω = f (X ω)) :
    μ.condEnt Y X = 0 := by
  unfold condEnt
  rw [μ.ent_pair_comm, μ.ent_pair_of_det X Y f hf, sub_self]

lemma condEnt_eq_sum (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) :
    μ.condEnt X Y = (Real.log 2)⁻¹ *
      ∑ y : β, μ.pmf Y y *
        ∑ x : α, Real.negMulLog (μ.pmf (fun ω => (X ω, Y ω)) (x, y) / μ.pmf Y y) := by
  unfold condEnt ent
  rw [← mul_sub]
  congr 1
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : μ.pmf Y y = 0
  · have hzero : ∀ x : α, μ.pmf (fun ω => (X ω, Y ω)) (x, y) = 0 := fun x =>
      μ.pmf_pair_eq_zero_of_right_eq_zero X Y x y hy
    simp [hy, hzero]
  · have hterm : ∀ x : α,
        Real.negMulLog (μ.pmf (fun ω => (X ω, Y ω)) (x, y)) =
        (μ.pmf (fun ω => (X ω, Y ω)) (x, y) / μ.pmf Y y) * Real.negMulLog (μ.pmf Y y) +
        μ.pmf Y y * Real.negMulLog (μ.pmf (fun ω => (X ω, Y ω)) (x, y) / μ.pmf Y y) := by
      intro x
      have hmul : μ.pmf Y y * (μ.pmf (fun ω => (X ω, Y ω)) (x, y) / μ.pmf Y y) =
          μ.pmf (fun ω => (X ω, Y ω)) (x, y) := mul_div_cancel₀ _ hy
      conv_lhs => rw [← hmul]
      rw [Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hdiv : ∑ x : α, μ.pmf (fun ω => (X ω, Y ω)) (x, y) / μ.pmf Y y = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, μ.pmf_pair_sum_left X Y y, mul_inv_cancel₀ hy]
    rw [hdiv, one_mul]
    ring

lemma condEnt_nonneg (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) :
    0 ≤ μ.condEnt X Y := by
  rw [μ.condEnt_eq_sum]
  refine mul_nonneg inv_log_two_pos.le (Finset.sum_nonneg fun y _ => ?_)
  refine mul_nonneg (μ.pmf_nonneg Y y) (Finset.sum_nonneg fun x _ => ?_)
  refine negMulLog_nonneg_of_mem_Icc (div_nonneg (μ.pmf_nonneg _ _) (μ.pmf_nonneg _ _)) ?_
  by_cases hy : μ.pmf Y y = 0
  · simp [hy]
  · exact (div_le_one (lt_of_le_of_ne (μ.pmf_nonneg Y y) (Ne.symm hy))).mpr
      (μ.pmf_pair_le_right X Y x y)

lemma ent_comp_le (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (f : α → β) :
    μ.ent (f ∘ X) ≤ μ.ent X := by
  have h1 : μ.ent (fun ω => (X ω, (f ∘ X) ω)) = μ.ent X :=
    μ.ent_pair_of_det X (f ∘ X) f (fun _ _ => rfl)
  have h2 : 0 ≤ μ.condEnt X (f ∘ X) := μ.condEnt_nonneg X (f ∘ X)
  unfold condEnt at h2
  rw [h1] at h2
  linarith

lemma condEnt_le_ent (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) :
    μ.condEnt X Y ≤ μ.ent X := by
  rw [μ.condEnt_eq_sum, ent]
  refine mul_le_mul_of_nonneg_left ?_ inv_log_two_pos.le
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ)
    (w := fun y : β => μ.pmf Y y)
    (p := fun y : β => μ.pmf (fun ω => (X ω, Y ω)) (x, y) / μ.pmf Y y)
    (fun y _ => μ.pmf_nonneg Y y)
    (μ.sum_pmf_eq_one Y)
    (fun y _ => Set.mem_Ici.mpr (div_nonneg (μ.pmf_nonneg _ _) (μ.pmf_nonneg _ _)))
  have havg : ∑ y : β, μ.pmf Y y * (μ.pmf (fun ω => (X ω, Y ω)) (x, y) / μ.pmf Y y) =
      μ.pmf X x := by
    rw [← μ.pmf_pair_sum_right X Y x]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : μ.pmf Y y = 0
    · simp [hy, μ.pmf_pair_eq_zero_of_right_eq_zero X Y x y hy]
    · exact mul_div_cancel₀ _ hy
  simpa [smul_eq_mul, havg] using hj

/-- **Conditioning reduces entropy:** `H(X | Y, Z) ≤ H(X | Z)`. -/
lemma condEnt_pair_le (μ : FinDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.condEnt X (fun ω => (Y ω, Z ω)) ≤ μ.condEnt X Z := by
  classical
  rw [μ.condEnt_eq_sum X (fun ω => (Y ω, Z ω)), μ.condEnt_eq_sum X Z]
  refine mul_le_mul_of_nonneg_left ?_ inv_log_two_pos.le
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : μ.pmf Z z = 0
  · have hzero : ∀ y : β, μ.pmf (fun ω => (Y ω, Z ω)) (y, z) = 0 := fun y =>
      μ.pmf_pair_eq_zero_of_right_eq_zero Y Z y z hz
    simp [hz, hzero]
  · have hz_pos : 0 < μ.pmf Z z := lt_of_le_of_ne (μ.pmf_nonneg Z z) (Ne.symm hz)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsum_w : ∑ y : β, μ.pmf (fun ω => (Y ω, Z ω)) (y, z) / μ.pmf Z z = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, μ.pmf_pair_sum_left Y Z z, mul_inv_cancel₀ hz]
    have hj := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ)
      (w := fun y : β => μ.pmf (fun ω => (Y ω, Z ω)) (y, z) / μ.pmf Z z)
      (p := fun y : β =>
        μ.pmf (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) / μ.pmf (fun ω => (Y ω, Z ω)) (y, z))
      (fun y _ => div_nonneg (μ.pmf_nonneg _ _) hz_pos.le)
      hsum_w
      (fun y _ => Set.mem_Ici.mpr (div_nonneg (μ.pmf_nonneg _ _) (μ.pmf_nonneg _ _)))
    have havg :
        ∑ y : β, (μ.pmf (fun ω => (Y ω, Z ω)) (y, z) / μ.pmf Z z) *
          (μ.pmf (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) / μ.pmf (fun ω => (Y ω, Z ω)) (y, z)) =
        μ.pmf (fun ω => (X ω, Z ω)) (x, z) / μ.pmf Z z := by
      have hnum : ∑ y : β, μ.pmf (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) =
          μ.pmf (fun ω => (X ω, Z ω)) (x, z) := by
        have hcomp := μ.pmf_comp_eq_sum (fun ω => (X ω, (Y ω, Z ω)))
          (fun p => (p.1, p.2.2)) (x, z)
        have hfun : (fun p : α × β × γ => (p.1, p.2.2)) ∘ (fun ω => (X ω, (Y ω, Z ω))) =
            (fun ω => (X ω, Z ω)) := rfl
        rw [hfun] at hcomp
        rw [hcomp]
        refine Finset.sum_bij (fun y _ => (x, (y, z))) ?_ ?_ ?_ ?_
        · intro y _; simp
        · intro y₁ _ y₂ _ hEq; exact congr_arg (fun p => p.2.1) hEq
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
          exact ⟨p.2.1, Finset.mem_univ _, Prod.ext hp.1.symm (Prod.ext rfl hp.2.symm)⟩
        · intro y _; rfl
      rw [← hnum]
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyz : μ.pmf (fun ω => (Y ω, Z ω)) (y, z) = 0
      · have h0 := μ.pmf_pair_eq_zero_of_right_eq_zero X (fun ω => (Y ω, Z ω)) x (y, z) hyz
        simp [hyz, h0]
      · field_simp [hyz, hz]
    simp only [smul_eq_mul, havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hz_pos.le
    rw [Finset.mul_sum] at hmul
    have hlhs :
        ∑ y : β, μ.pmf Z z * ((μ.pmf (fun ω => (Y ω, Z ω)) (y, z) / μ.pmf Z z) *
          Real.negMulLog (μ.pmf (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) /
            μ.pmf (fun ω => (Y ω, Z ω)) (y, z))) =
        ∑ y : β, μ.pmf (fun ω => (Y ω, Z ω)) (y, z) *
          Real.negMulLog (μ.pmf (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z)) /
            μ.pmf (fun ω => (Y ω, Z ω)) (y, z)) := by
      refine Finset.sum_congr rfl fun y _ => by field_simp [hz]
    rwa [hlhs] at hmul

/-- Chain rule for conditional entropy: `H(X, Y | Z) = H(X | Z) + H(Y | X, Z)`. -/
lemma condEnt_chain_rule (μ : FinDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.condEnt (fun ω => (X ω, Y ω)) Z =
      μ.condEnt X Z + μ.condEnt Y (fun ω => (X ω, Z ω)) := by
  unfold condEnt
  have h1 : μ.ent (fun ω => ((X ω, Y ω), Z ω)) = μ.ent (fun ω => (Y ω, (X ω, Z ω))) := by
    let e : (α × β) × γ ≃ β × (α × γ) :=
      { toFun := fun p => (p.1.2, (p.1.1, p.2))
        invFun := fun p => ((p.2.1, p.1), p.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    exact (μ.ent_comp_equiv (fun ω => ((X ω, Y ω), Z ω)) e).symm
  rw [h1]
  ring

lemma condEnt_subadd (μ : FinDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.condEnt (fun ω => (X ω, Y ω)) Z ≤ μ.condEnt X Z + μ.condEnt Y Z := by
  rw [μ.condEnt_chain_rule]
  linarith [μ.condEnt_pair_le Y X Z]

lemma ent_pair_le_add (μ : FinDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (Y : Ω → β) :
    μ.ent (fun ω => (X ω, Y ω)) ≤ μ.ent X + μ.ent Y := by
  have h := μ.condEnt_le_ent X Y
  unfold condEnt at h
  linarith

lemma condEnt_mono_cond_det (μ : FinDist Ω) {α β β' : Type*}
    [Fintype α] [Fintype β] [Fintype β']
    (X : Ω → α) (Y : Ω → β) (Y' : Ω → β') (f : β → β')
    (hf : ∀ ω, μ.p ω ≠ 0 → Y' ω = f (Y ω)) :
    μ.condEnt X Y ≤ μ.condEnt X Y' := by
  have hY : μ.ent (fun ω => (Y ω, Y' ω)) = μ.ent Y := μ.ent_pair_of_det Y Y' f hf
  have hXY : μ.ent (fun ω => (X ω, (Y ω, Y' ω))) = μ.ent (fun ω => (X ω, Y ω)) := by
    have h1 := μ.ent_pair_of_det (fun ω => (X ω, Y ω)) Y' (fun p => f p.2) (fun ω hω => hf ω hω)
    rw [μ.ent_pair_assoc] at h1
    exact h1
  have hEq : μ.condEnt X Y = μ.condEnt X (fun ω => (Y ω, Y' ω)) := by
    unfold condEnt
    rw [hXY, hY]
  rw [hEq]
  exact μ.condEnt_pair_le X Y Y'

lemma condEnt_congr_cond_equiv (μ : FinDist Ω) {α β β' : Type*}
    [Fintype α] [Fintype β] [Fintype β']
    (X : Ω → α) (Y : Ω → β) (Y' : Ω → β') (f : β → β') (g : β' → β)
    (hf : ∀ ω, μ.p ω ≠ 0 → Y' ω = f (Y ω))
    (hg : ∀ ω, μ.p ω ≠ 0 → Y ω = g (Y' ω)) :
    μ.condEnt X Y = μ.condEnt X Y' :=
  le_antisymm (μ.condEnt_mono_cond_det X Y Y' f hf) (μ.condEnt_mono_cond_det X Y' Y g hg)

lemma condEnt_le_of_det_left (μ : FinDist Ω) {α α' β : Type*}
    [Fintype α] [Fintype α'] [Fintype β]
    (X : Ω → α) (X' : Ω → α') (Z : Ω → β) (f : α × β → α')
    (hf : ∀ ω, μ.p ω ≠ 0 → X' ω = f (X ω, Z ω)) :
    μ.condEnt X' Z ≤ μ.condEnt X Z := by
  have h1 : μ.condEnt (fun ω => (X ω, X' ω)) Z = μ.condEnt X Z := by
    rw [μ.condEnt_chain_rule]
    have h0 : μ.condEnt X' (fun ω => (X ω, Z ω)) = 0 :=
      μ.condEnt_eq_zero_of_det (fun ω => (X ω, Z ω)) X' f hf
    rw [h0, add_zero]
  have h2 : μ.condEnt (fun ω => (X ω, X' ω)) Z =
      μ.condEnt X' Z + μ.condEnt X (fun ω => (X' ω, Z ω)) := by
    have hcomm : μ.condEnt (fun ω => (X ω, X' ω)) Z = μ.condEnt (fun ω => (X' ω, X ω)) Z := by
      unfold condEnt
      congr 1
      let e : (α × α') × β ≃ (α' × α) × β := Equiv.prodCongr (Equiv.prodComm α α') (Equiv.refl β)
      exact (μ.ent_comp_equiv (fun ω => ((X ω, X' ω), Z ω)) e).symm
    rw [hcomm, μ.condEnt_chain_rule]
  have hnn := μ.condEnt_nonneg X (fun ω => (X' ω, Z ω))
  linarith

lemma condEnt_congr_left_det (μ : FinDist Ω) {α α' β : Type*}
    [Fintype α] [Fintype α'] [Fintype β]
    (X : Ω → α) (X' : Ω → α') (Z : Ω → β)
    (f : α × β → α') (g : α' × β → α)
    (hf : ∀ ω, μ.p ω ≠ 0 → X' ω = f (X ω, Z ω))
    (hg : ∀ ω, μ.p ω ≠ 0 → X ω = g (X' ω, Z ω)) :
    μ.condEnt X Z = μ.condEnt X' Z :=
  le_antisymm (μ.condEnt_le_of_det_left X' X Z g hg) (μ.condEnt_le_of_det_left X X' Z f hf)

lemma mutInfo_le_ent_left (μ : FinDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.mutInfo Y X Z ≤ μ.ent X := by
  unfold mutInfo
  have hsym : μ.condEnt Y Z - μ.condEnt Y (fun ω => (X ω, Z ω)) =
      μ.condEnt X Z - μ.condEnt X (fun ω => (Y ω, Z ω)) := by
    have h1 := μ.condEnt_chain_rule X Y Z
    have h2 := μ.condEnt_chain_rule Y X Z
    have hcomm : μ.condEnt (fun ω => (X ω, Y ω)) Z = μ.condEnt (fun ω => (Y ω, X ω)) Z := by
      unfold condEnt
      congr 1
      let e : (α × β) × γ ≃ (β × α) × γ := Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)
      exact (μ.ent_comp_equiv (fun ω => ((X ω, Y ω), Z ω)) e).symm
    linarith
  rw [hsym]
  have h1 := μ.condEnt_le_ent X Z
  have h2 := μ.condEnt_nonneg X (fun ω => (Y ω, Z ω))
  linarith

/-! ### Shearer's Inequality -/

/-- Restriction of an indexed family of random variables `O : ι → Ω → γ` to a subset `B : Finset ι`. -/
def restrictRV {ι γ : Type*} (O : ι → Ω → γ) (B : Finset ι) (ω : Ω) : (i : B) → γ :=
  fun i => O i.1 ω

/-- Chain rule along `Fin m` for a subset `B : Finset (Fin m)`. -/
lemma condEnt_restrict_fin_chain (μ : FinDist Ω) {m : ℕ} {γ δ : Type*}
    [Fintype γ] [Fintype δ]
    (O : Fin m → Ω → γ) (Z : Ω → δ) :
    ∀ (B : Finset (Fin m)),
      μ.condEnt (restrictRV O B) Z =
        ∑ j ∈ B, μ.condEnt (O j)
          (fun ω => (restrictRV O (B.filter (fun i => i < j)) ω, Z ω)) := by
  intro B
  induction hcard : B.card generalizing B with
  | zero =>
      have hB : B = ∅ := Finset.card_eq_zero.mp hcard
      subst hB
      simp only [Finset.sum_empty]
      refine μ.condEnt_eq_zero_of_det Z (restrictRV O ∅) (fun _ i => Fin.elim0 (by
        exfalso; exact Finset.notMem_empty i.1 i.2)) ?_
      intro ω _
      funext ⟨i, hi⟩
      exact absurd hi (Finset.notMem_empty i)
  | succ k ih =>
      have hne : B.Nonempty := Finset.card_pos.mp (by omega)
      let jmax := B.max' hne
      have hjmax_mem : jmax ∈ B := Finset.max'_mem B hne
      let B' := B.erase jmax
      have hB'_card : B'.card = k := by
        rw [Finset.card_erase_of_mem hjmax_mem, hcard]; omega
      have hB'_eq_filt : B' = B.filter (fun i => i < jmax) := by
        ext i
        simp only [B', Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hne', hi⟩
          exact ⟨hi, lt_of_le_of_ne (Finset.le_max' B i hi) hne'⟩
        · rintro ⟨hi, hlt⟩
          exact ⟨ne_of_lt hlt, hi⟩
      have hsplit : μ.condEnt (restrictRV O B) Z =
          μ.condEnt (fun ω => (restrictRV O B' ω, O jmax ω)) Z := by
        refine μ.condEnt_congr_left_det _ _ _
          (fun p => (fun i => p.1 ⟨i.1, Finset.mem_of_mem_erase i.2⟩, p.1 ⟨jmax, hjmax_mem⟩))
          (fun p i => if h : i.1 = jmax then p.1.2 else p.1.1 ⟨i.1, Finset.mem_erase.mpr ⟨h, i.2⟩⟩)
          (fun _ _ => rfl) ?_
        intro ω _
        funext ⟨i, hi⟩
        by_cases h : i = jmax
        · subst h; simp [restrictRV]
        · simp [restrictRV, h]
      rw [hsplit, μ.condEnt_chain_rule, ih B' hB'_card]
      have hB_ins : insert jmax B' = B := Finset.insert_erase hjmax_mem
      have hjmax_not : jmax ∉ B' := Finset.notMem_erase jmax B
      have hsum_B :
          ∑ j ∈ B, μ.condEnt (O j)
            (fun ω => (restrictRV O (B.filter (fun i => i < j)) ω, Z ω)) =
          ∑ j ∈ B', μ.condEnt (O j)
            (fun ω => (restrictRV O (B.filter (fun i => i < j)) ω, Z ω)) +
          μ.condEnt (O jmax)
            (fun ω => (restrictRV O (B.filter (fun i => i < jmax)) ω, Z ω)) := by
        let Fsum : Fin m → ℝ := fun j =>
          μ.condEnt (O j) (fun ω => (restrictRV O (B.filter (fun i => i < j)) ω, Z ω))
        change ∑ j ∈ B, Fsum j = (∑ j ∈ B', Fsum j) + Fsum jmax
        rw [← hB_ins, Finset.sum_insert hjmax_not, add_comm]
      rw [hsum_B]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < jmax := lt_of_le_of_ne (Finset.le_max' B j (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)
        have hfilt : B'.filter (fun i => i < j) = B.filter (fun i => i < j) := by
          ext i
          simp only [B', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hi⟩, hij⟩; exact ⟨hi, hij⟩
          · rintro ⟨hi, hij⟩; exact ⟨⟨ne_of_lt (lt_trans hij hlt), hi⟩, hij⟩
        rw [hfilt]
      · rw [hB'_eq_filt]

/-- **Shearer's Inequality (`shearer_inequality`):**
For any finite family of random variables `O : ι → Ω → γ`, finite index set `S : Finset α`,
subsets `A : α → Finset ι`, conditioning variable `Z : Ω → δ`, and covering multiplicity `k : ℕ`
such that every `i : ι` belongs to at least `k` sets `A a` (`a ∈ S`):
`(k : ℝ) * H(O | Z) ≤ ∑ a ∈ S, H(O|_{A a} | Z)`. -/
theorem shearer_inequality (μ : FinDist Ω) {ι α γ δ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype γ] [Fintype δ]
    (O : ι → Ω → γ) (S : Finset α) (A : α → Finset ι) (Z : Ω → δ) (k : ℕ)
    (hcover : ∀ i : ι, k ≤ (S.filter (fun a => i ∈ A a)).card) :
    (k : ℝ) * μ.condEnt (fun ω i => O i ω) Z ≤
      ∑ a ∈ S, μ.condEnt (restrictRV O (A a)) Z := by
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let O' : Fin m → Ω → γ := fun j => O (e.symm j)
  let A' : α → Finset (Fin m) := fun a => (A a).map e.toEmbedding
  have hO_eq : μ.condEnt (fun ω i => O i ω) Z = μ.condEnt (restrictRV O' Finset.univ) Z := by
    refine μ.condEnt_congr_left_det _ _ _
      (fun p j => p.1 (e.symm j.1))
      (fun p i => p.1 ⟨e i, Finset.mem_univ _⟩)
      (fun _ _ => rfl) ?_
    intro ω _
    funext i
    simp [restrictRV, O']
  have hA_eq : ∀ a : α, μ.condEnt (restrictRV O (A a)) Z = μ.condEnt (restrictRV O' (A' a)) Z := by
    intro a
    refine μ.condEnt_congr_left_det _ _ _
      (fun p j => p.1 ⟨e.symm j.1, by
        have hj := j.2
        simp only [A', Finset.mem_map, Equiv.toEmbedding_apply] at hj
        rcases hj with ⟨i, hi, hEq⟩
        simpa [← hEq] using hi⟩)
      (fun p i => p.1 ⟨e i.1, by
        simp only [A', Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨i.1, i.2, rfl⟩⟩)
      (fun _ _ => rfl) ?_
    intro ω _
    funext ⟨i, hi⟩
    simp [restrictRV, O']
  rw [hO_eq]
  simp_rw [hA_eq, μ.condEnt_restrict_fin_chain O' Z]
  -- Lower bound each term of `A' a` by conditioning on ALL `i < j`.
  have hmono : ∀ a : α,
      ∑ j ∈ A' a, μ.condEnt (O' j)
        (fun ω => (restrictRV O' (Finset.univ.filter (fun i => i < j)) ω, Z ω)) ≤
      ∑ j ∈ A' a, μ.condEnt (O' j)
        (fun ω => (restrictRV O' ((A' a).filter (fun i => i < j)) ω, Z ω)) := by
    intro a
    refine Finset.sum_le_sum fun j _ => ?_
    refine μ.condEnt_mono_cond_det _ _ _
      (fun p => (fun i => p.1 ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.2).2⟩⟩, p.2))
      (fun _ _ => rfl)
  calc (k : ℝ) * ∑ j : Fin m, μ.condEnt (O' j)
        (fun ω => (restrictRV O' (Finset.univ.filter (fun i => i < j)) ω, Z ω))
      = ∑ j : Fin m, (k : ℝ) * μ.condEnt (O' j)
          (fun ω => (restrictRV O' (Finset.univ.filter (fun i => i < j)) ω, Z ω)) := by
            rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin m, ((S.filter (fun a => j ∈ A' a)).card : ℝ) * μ.condEnt (O' j)
          (fun ω => (restrictRV O' (Finset.univ.filter (fun i => i < j)) ω, Z ω)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (μ.condEnt_nonneg _ _)
            have hc := hcover (e.symm j)
            have hcard_eq : (S.filter (fun a => e.symm j ∈ A a)).card =
                (S.filter (fun a => j ∈ A' a)).card := by
              congr 1
              ext a
              simp only [Finset.mem_filter, A', Finset.mem_map, Equiv.toEmbedding_apply]
              constructor
              · rintro ⟨ha, hmem⟩; exact ⟨ha, e.symm j, hmem, e.apply_symm_apply j⟩
              · rintro ⟨ha, i, hmem, hEq⟩; exact ⟨ha, by simpa [← hEq] using hmem⟩
            exact_mod_cast (hcard_eq ▸ hc)
    _ = ∑ a ∈ S, ∑ j ∈ A' a, μ.condEnt (O' j)
          (fun ω => (restrictRV O' (Finset.univ.filter (fun i => i < j)) ω, Z ω)) := by
            simp_rw [← nsmul_eq_mul, ← Finset.sum_const]
            have hswap : ∀ g : Fin m → ℝ,
                ∑ j : Fin m, ∑ _a ∈ S.filter (fun a => j ∈ A' a), g j =
                ∑ a ∈ S, ∑ j ∈ A' a, g j := by
              intro g
              calc ∑ j : Fin m, ∑ _a ∈ S.filter (fun a => j ∈ A' a), g j
                  = ∑ j : Fin m, ∑ a ∈ S, if j ∈ A' a then g j else 0 := by
                      refine Finset.sum_congr rfl fun j _ => ?_
                      rw [Finset.sum_filter]
                _ = ∑ a ∈ S, ∑ j : Fin m, if j ∈ A' a then g j else 0 := Finset.sum_comm
                _ = ∑ a ∈ S, ∑ j ∈ A' a, g j := by
                      refine Finset.sum_congr rfl fun a _ => ?_
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            exact hswap _
    _ ≤ ∑ a ∈ S, ∑ j ∈ A' a, μ.condEnt (O' j)
          (fun ω => (restrictRV O' ((A' a).filter (fun i => i < j)) ω, Z ω)) :=
            Finset.sum_le_sum fun a _ => hmono a

end FinDist

end ShannonEntropy

/-! ## Part 2: Non-Affine Witness Lemmas (Over `|F| ≥ 3` AND `|F| = 2`) -/

section NonAffineWitness

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- A function `f : (Fin n → F) → F` is affine if `f(x) = c₀ + ∑ i, L i * x i`. -/
def IsAffine (f : (Fin n → F) → F) : Prop :=
  ∃ c₀ : F, ∃ L : Fin n → F, ∀ x : Fin n → F, f x = c₀ + ∑ i : Fin n, L i * x i

/-- **Non-affine line lemma for `|F| ≥ 3`:** Every non-affine function `f : (Fin n → F) → F`
admits an affine line `a + t • d` (`d ≠ 0`) and three points `t₀, t₁, t₂` on which `f` is non-collinear. -/
theorem exists_nonaffine_line_ge_three (hq : 3 ≤ Fintype.card F)
    (f : (Fin n → F) → F) (hf : ¬ IsAffine f) :
    ∃ (a d : Fin n → F) (t₀ t₁ t₂ : F),
      d ≠ 0 ∧ t₀ ≠ t₁ ∧
      (t₁ - t₀) * (f (a + t₂ • d) - f (a + t₀ • d)) -
      (t₂ - t₀) * (f (a + t₁ • d) - f (a + t₀ • d)) ≠ 0 := by
  -- Proof by contrapositive: if `f` is affine on every line, then `f` is globally affine.
  by_contra h
  push Not at h
  have hline : ∀ (a d : Fin n → F) (t : F),
      f (a + t • d) = f a + t * (f (a + d) - f a) := by
    intro a d t
    by_cases hd : d = 0
    · subst hd; simp
    · have h0 := h a d 0 1 t hd (zero_ne_one)
      simp only [zero_smul, add_zero, one_smul, sub_zero, one_mul] at h0
      linear_combination h0
  let g : (Fin n → F) → F := fun x => f x - f 0
  have hg0 : g 0 = 0 := sub_self _
  have hg_line : ∀ (a d : Fin n → F) (t : F),
      g (a + t • d) = g a + t * (g (a + d) - g a) := by
    intro a d t
    simp only [g, hline a d t]
    ring
  have hg_smul : ∀ (t : F) (d : Fin n → F), g (t • d) = t * g d := by
    intro t d
    have h0 := hg_line 0 d t
    simpa [hg0] using h0
  -- Pick `c ∈ F \ {0, 1}` (exists since `|F| ≥ 3`).
  have hcard : 1 ≤ ((Finset.univ.erase (0 : F)).erase (1 : F)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase (0 : F)).erase (1 : F)).card)
  have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have h1mc : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hg_add : ∀ u v : Fin n → F, g (u + v) = g u + g v := by
    intro u v
    let a := c⁻¹ • u
    let b := (1 - c)⁻¹ • v
    let d := b - a
    have hpt : a + (1 - c) • d = u + v := by
      ext i
      simp only [a, b, d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc0, h1mc]
      ring
    have had : a + d = b := by ext i; simp [d]
    have h0 := hg_line a d (1 - c)
    rw [hpt, had] at h0
    have hga : g a = c⁻¹ * g u := hg_smul c⁻¹ u
    have hgb : g b = (1 - c)⁻¹ * g v := hg_smul (1 - c)⁻¹ v
    rw [hga, hgb] at h0
    rw [h0]
    field_simp [hc0, h1mc]
    ring
  have hg_sum : ∀ (S : Finset (Fin n)) (v : Fin n → (Fin n → F)),
      g (∑ i ∈ S, v i) = ∑ i ∈ S, g (v i) := by
    intro S v
    induction S using Finset.cons_induction with
    | empty => simp [hg0]
    | cons i S hi ih => rw [Finset.sum_cons, hg_add, ih, Finset.sum_cons]
  apply hf
  refine ⟨f 0, fun i => g (Pi.single i 1), fun x => ?_⟩
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : F) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hgx : g x = ∑ i : Fin n, g (Pi.single i 1) * x i := by
    conv_lhs => rw [hx]
    rw [hg_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg_smul, mul_comm]
  linear_combination hgx

/-- **Non-affine 2D plane lemma for `|F| = 2`:** Every non-affine function `f : (Fin n → F) → F`
admits a base point `a` and two distinct coordinates `i₁ ≠ i₂` whose 4-point alternating sum
is nonzero. -/
theorem exists_nonaffine_plane_eq_two (hq : Fintype.card F = 2)
    (f : (Fin n → F) → F) (hf : ¬ IsAffine f) :
    ∃ (a : Fin n → F) (i₁ i₂ : Fin n), i₁ ≠ i₂ ∧
      f a - f (a + Pi.single i₁ 1) - f (a + Pi.single i₂ 1) +
        f (a + Pi.single i₁ 1 + Pi.single i₂ 1) ≠ 0 := by
  have h01 : ∀ t : F, t = 0 ∨ t = 1 := by
    intro t
    have huniv : ({0, 1} : Finset F) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hq, Finset.card_pair zero_ne_one]
    have ht : t ∈ ({0, 1} : Finset F) := huniv.symm ▸ Finset.mem_univ t
    simpa using ht
  -- Define the candidate affine function agreeing with `f` at weight `≤ 1`.
  let L : Fin n → F := fun i => f (Pi.single i 1) - f 0
  let g : (Fin n → F) → F := fun x => f 0 + ∑ i : Fin n, L i * x i
  let diff := Finset.univ.filter (fun x : Fin n → F => f x ≠ g x)
  have hdiff_ne : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hf
    refine ⟨f 0, L, fun x => ?_⟩
    by_contra hne
    have hmem : x ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  let wt : (Fin n → F) → ℕ := fun x => (Finset.univ.filter (fun i : Fin n => x i ≠ 0)).card
  obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image diff wt hdiff_ne
  have hx_ne : f x ≠ g x := (Finset.mem_filter.mp hx_mem).2
  have hwt_ge2 : 2 ≤ wt x := by
    by_contra hlt
    have hcases : wt x = 0 ∨ wt x = 1 := by omega
    rcases hcases with hw0 | hw1
    · have hx0 : x = 0 := by
        ext i
        by_contra hi
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hpos : 0 < wt x := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      subst hx0
      apply hx_ne
      simp [g]
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hw1
      have hx_single : x = Pi.single i₀ 1 := by
        ext j
        by_cases hj : j = i₀
        · subst hj
          have hmem : j ∈ Finset.univ.filter (fun k : Fin n => x k ≠ 0) := by
            rw [hi₀]; exact Finset.mem_singleton_self _
          have hne0 : x j ≠ 0 := (Finset.mem_filter.mp hmem).2
          rcases h01 (x j) with h0 | h1
          · exact absurd h0 hne0
          · simp [h1]
        · have hnot : j ∉ Finset.univ.filter (fun k : Fin n => x k ≠ 0) := by
            rw [hi₀]; exact Finset.notMem_singleton.mpr hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
          simp [hnot, Pi.single_eq_of_ne hj]
      subst hx_single
      apply hx_ne
      simp only [g, L, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
  obtain ⟨i₁, hi₁, i₂, hi₂, hi_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < wt x)
  have hxi1 : x i₁ = 1 := (h01 (x i₁)).resolve_left (Finset.mem_filter.mp hi₁).2
  have hxi2 : x i₂ = 1 := (h01 (x i₂)).resolve_left (Finset.mem_filter.mp hi₂).2
  let d₁ : Fin n → F := Pi.single i₁ 1
  let d₂ : Fin n → F := Pi.single i₂ 1
  let a : Fin n → F := x - d₁ - d₂
  have h1 : a + d₁ + d₂ = x := by ext j; simp [a]; ring
  -- Check that `a`, `a + d₁`, `a + d₂` have strictly smaller Hamming weight than `x`.
  have hwt_lt : ∀ y : Fin n → F,
      (∀ j, y j ≠ 0 → x j ≠ 0) → (∃ j, x j ≠ 0 ∧ y j = 0) → wt y < wt x := by
    intro y hsub ⟨j0, hjx, hjy⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub j (Finset.mem_filter.mp hj).2⟩
    · intro hEq
      have hj_mem : j0 ∈ Finset.univ.filter (fun k : Fin n => y k ≠ 0) := by
        rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx⟩
      exact (Finset.mem_filter.mp hj_mem).2 hjy
  have hfa : f a = g a := by
    by_contra hne
    have hle := hx_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hlt : wt a < wt x := by
      refine hwt_lt a (fun j hj => ?_) ⟨i₁, by simp [hxi1], by simp [a, d₁, d₂, hxi1, hi_ne]⟩
      by_cases hj1 : j = i₁
      · subst hj1; simp [hxi1]
      · by_cases hj2 : j = i₂
        · subst hj2; simp [hxi2]
        · simpa [a, d₁, d₂, Pi.single_eq_of_ne hj1, Pi.single_eq_of_ne hj2] using hj
    omega
  have hfa1 : f (a + d₁) = g (a + d₁) := by
    by_contra hne
    have hle := hx_min (a + d₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hlt : wt (a + d₁) < wt x := by
      refine hwt_lt (a + d₁) (fun j hj => ?_) ⟨i₂, by simp [hxi2], by simp [a, d₁, d₂, hxi2, hi_ne.symm]⟩
      by_cases hj2 : j = i₂
      · subst hj2; simp [hxi2]
      · simpa [a, d₁, d₂, Pi.single_eq_of_ne hj2] using hj
    omega
  have hfa2 : f (a + d₂) = g (a + d₂) := by
    by_contra hne
    have hle := hx_min (a + d₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hlt : wt (a + d₂) < wt x := by
      refine hwt_lt (a + d₂) (fun j hj => ?_) ⟨i₁, by simp [hxi1], by simp [a, d₁, d₂, hxi1, hi_ne]⟩
      by_cases hj1 : j = i₁
      · subst hj1; simp [hxi1]
      · simpa [a, d₁, d₂, Pi.single_eq_of_ne hj1] using hj
    omega
  have hg_alt : g a - g (a + d₁) - g (a + d₂) + g (a + d₁ + d₂) = 0 := by
    simp only [g, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  refine ⟨a, i₁, i₂, hi_ne, ?_⟩
  rw [hfa, hfa1, hfa2, h1]
  intro h0
  apply hx_ne
  have hx_eq : x = a + d₁ + d₂ := h1.symm
  rw [hx_eq] at h0 ⊢
  linear_combination h0 - hg_alt

end NonAffineWitness

/-! ## Part 3: Symbolic Non-Adaptive RO Queries & `q^(n - 1)` Multiplicity Bound -/

section SymbolicROQueries

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Non-constant symbolic non-adaptive RO query types in the JRR25 model over `F_q`:
1. `projLinear u hu`: a projective linear combination `∑ i, u i • W_i(x_i)` (`∃ i, u i ≠ 0`);
2. `jointTuple S hS`: a joint non-linear tuple `(W_i(x_i))_{i ∈ S}` (`S ≠ ∅`). -/
inductive SymbolicQuery (F : Type*) [Zero F] (n : ℕ) where
  | projLinear (u : Fin n → F) (hu : ∃ i : Fin n, u i ≠ 0)
  | jointTuple (S : Finset (Fin n)) (hS : S.Nonempty)

/-- Symbolic key value identifying the oracle input for a query on `x : Fin n → F`. -/
inductive QueryKey (F : Type*) (n : ℕ) where
  | scalar (t : F)
  | tuple (v : Fin n → F)
  deriving DecidableEq

instance : Fintype (QueryKey F n) :=
  Fintype.ofEquiv (F ⊕ (Fin n → F))
    { toFun := fun s => match s with | Sum.inl t => QueryKey.scalar t | Sum.inr v => QueryKey.tuple v
      invFun := fun k => match k with | QueryKey.scalar t => Sum.inl t | QueryKey.tuple v => Sum.inr v
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun k => by cases k <;> rfl }

/-- Evaluate the symbolic key of query `q` on input `x : Fin n → F`. -/
def evalQueryKey (q : SymbolicQuery F n) (x : Fin n → F) : QueryKey F n :=
  match q with
  | SymbolicQuery.projLinear u _ => QueryKey.scalar (∑ i : Fin n, u i * x i)
  | SymbolicQuery.jointTuple S _ => QueryKey.tuple (fun i => if i ∈ S then x i else 0)

/-- **Query multiplicity bound (`query_multiplicity_le`):**
For any finite field `F` (`|F| = q`), any `n ≥ 1`, any non-constant symbolic query
`q : SymbolicQuery F n` (projective linear OR joint non-linear tuple), and any key `k`,
at most `q^(n - 1)` inputs `x : Fin n → F` map to key `k`. -/
theorem query_multiplicity_le (_hn : 1 ≤ n) (q : SymbolicQuery F n) (k : QueryKey F n) :
    (Finset.univ.filter (fun x : Fin n → F => evalQueryKey q x = k)).card ≤
      (Fintype.card F) ^ (n - 1) := by
  cases q with
  | projLinear u hu =>
      cases k with
      | tuple _ =>
          simp [evalQueryKey]
      | scalar t =>
          obtain ⟨i₀, hi₀⟩ := hu
          let f : (Fin n → F) → ({i : Fin n // i ≠ i₀} → F) := fun x i => x i.1
          have hinj : Set.InjOn f (Finset.univ.filter (fun x : Fin n → F => evalQueryKey (SymbolicQuery.projLinear u ⟨i₀, hi₀⟩) x = QueryKey.scalar t)) := by
            intro x hx y hy hxy
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
              evalQueryKey, QueryKey.scalar.injEq] at hx hy
            have hrest : ∀ i : Fin n, i ≠ i₀ → x i = y i := fun i hi => congr_fun hxy ⟨i, hi⟩
            ext i
            by_cases hi : i = i₀
            · subst hi
              have hx' := hx
              have hy' := hy
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx' hy'
              have hsum_eq : ∑ j ∈ Finset.univ.erase i, u j * x j =
                  ∑ j ∈ Finset.univ.erase i, u j * y j :=
                Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.ne_of_mem_erase hj)]
              have hmul : u i * x i = u i * y i := by
                rw [hsum_eq] at hx'; linear_combination hx' - hy'
              exact mul_left_cancel₀ hi₀ hmul
            · exact hrest i hi
          calc (Finset.univ.filter (fun x : Fin n → F => evalQueryKey (SymbolicQuery.projLinear u ⟨i₀, hi₀⟩) x = QueryKey.scalar t)).card
              = ((Finset.univ.filter (fun x : Fin n → F => evalQueryKey (SymbolicQuery.projLinear u ⟨i₀, hi₀⟩) x = QueryKey.scalar t)).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ Fintype.card ({i : Fin n // i ≠ i₀} → F) := Finset.card_le_univ _
            _ = (Fintype.card F) ^ (n - 1) := by
                rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin]
                simp
  | jointTuple S hS =>
      cases k with
      | scalar _ =>
          simp [evalQueryKey]
      | tuple v =>
          obtain ⟨i₀, hi₀⟩ := hS
          let f : (Fin n → F) → ({i : Fin n // i ≠ i₀} → F) := fun x i => x i.1
          have hinj : Set.InjOn f (Finset.univ.filter (fun x : Fin n → F => evalQueryKey (SymbolicQuery.jointTuple S ⟨i₀, hi₀⟩) x = QueryKey.tuple v)) := by
            intro x hx y hy hxy
            simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
              evalQueryKey, QueryKey.tuple.injEq] at hx hy
            ext i
            by_cases hi : i = i₀
            · subst hi
              have hxv := congr_fun hx i
              have hyv := congr_fun hy i
              simp only [hi₀, ↓reduceIte] at hxv hyv
              exact hxv.trans hyv.symm
            · exact congr_fun hxy ⟨i, hi⟩
          calc (Finset.univ.filter (fun x : Fin n → F => evalQueryKey (SymbolicQuery.jointTuple S ⟨i₀, hi₀⟩) x = QueryKey.tuple v)).card
              = ((Finset.univ.filter (fun x : Fin n → F => evalQueryKey (SymbolicQuery.jointTuple S ⟨i₀, hi₀⟩) x = QueryKey.tuple v)).image f).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ Fintype.card ({i : Fin n // i ≠ i₀} → F) := Finset.card_le_univ _
            _ = (Fintype.card F) ^ (n - 1) := by
                rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin]
                simp

end SymbolicROQueries

/-! ## Part 4: Theorem B — Unconditional `(q - 1)λ` Shannon Lower Bound Over All `F_q` -/

section TheoremB

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {L : Type*} [AddCommGroup L] [Module F L] [Fintype L]
variable {Ω : Type*} [Fintype Ω]
variable {n : ℕ}

/-- **Step 1 (`cond_entropy_C0_ge_lambda_approx`):**
For ANY finite field `F` (`|F| = q ≥ 2`), ANY `n ≥ 1`, and ANY non-affine gate
`f : (Fin n → F) → F`, in any Free-ADD garbling distribution where:
- wire labels satisfy `W x = fun i => W0 i + x i • Delta` and `C x = C0 + f x • Delta`,
- individual wire-label entropies satisfy `H(W0 i) ≤ lam` and `H(Delta) ≤ lam`,
- `Delta` is `(lam - eps)`-secret given `(Gtilde, W x, C x)` on every input `x : Fin n → F`
  (`0 ≤ eps`),
we unconditionally have:
`lam - 4 * eps ≤ H(C0 | Gtilde, W0, Delta)`!
(When `eps = 0`, this gives the exact bound `lam ≤ H(C0 | Gtilde, W0, Delta)`!) -/
theorem cond_entropy_C0_ge_lambda_approx
    {γG : Type*} [Fintype γG]
    (μ : FinDist Ω)
    (f : (Fin n → F) → F) (hf : ¬ IsAffine f)
    (Gtilde : Ω → γG)
    (W0 : Ω → (Fin n → L))
    (Delta C0 : Ω → L)
    (lam eps : ℝ)
    (hW0_ent : ∀ i : Fin n, μ.ent (fun ω => W0 ω i) ≤ lam)
    (hDelta_ent : μ.ent Delta ≤ lam)
    (hsec : ∀ x : Fin n → F,
      lam - eps ≤ μ.condEnt Delta
        (fun ω => (Gtilde ω, (fun i => W0 ω i + x i • Delta ω), C0 ω + f x • Delta ω))) :
    lam - (if 3 ≤ Fintype.card F then (3 : ℝ) else 4) * eps ≤
      μ.condEnt C0 (fun ω => (Gtilde ω, (W0 ω, Delta ω))) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hq3 : 3 ≤ Fintype.card F
  · -- CASE 1 (`|F| ≥ 3`): 3-point non-collinear affine line `L = {a + t • d}`.
    obtain ⟨a, d, t₀, t₁, t₂, hd, ht01, hdet⟩ := exists_nonaffine_line_ge_three hq3 f hf
    have hex : ∃ i₀ : Fin n, d i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let A0 : Ω → L := fun ω => (d i₀)⁻¹ • (W0 ω i₀ + a i₀ • Delta ω)
    let Sperp : Ω → ({i : Fin n // i ≠ i₀} → L) := fun ω i =>
      (W0 ω i.1 + a i.1 • Delta ω) - d i.1 • A0 ω
    let E : Ω → γG × ({i : Fin n // i ≠ i₀} → L) := fun ω => (Gtilde ω, Sperp ω)
    let y₀ := f (a + t₀ • d)
    let y₁ := f (a + t₁ • d)
    let y₂ := f (a + t₂ • d)
    have ht10 : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht01.symm
    let α : F := (y₁ - y₀) / (t₁ - t₀)
    let β : F := y₀ - α * t₀
    let δ : F := (y₂ - y₀) - α * (t₂ - t₀)
    have hδ : δ ≠ 0 := by
      intro h0
      apply hdet
      have h1 : (t₁ - t₀) * δ = (t₁ - t₀) * (y₂ - y₀) - (t₂ - t₀) * (y₁ - y₀) := by
        dsimp [δ, α]
        field_simp [ht10]
      rw [← h1, h0, mul_zero]
    let U : F → Ω → L := fun t ω => A0 ω + t • Delta ω
    let V : F → Ω → L := fun t ω => C0 ω + f (a + t • d) • Delta ω
    let C0' : Ω → L := fun ω => C0 ω - α • A0 ω + β • Delta ω
    -- Helper: for any `t`, `(Gtilde, W(a + t • d), C(a + t • d))` is bijectively equivalent to `(E, U t, V t)`.
    have hview_equiv : ∀ t : F,
        μ.condEnt Delta (fun ω => (E ω, (U t ω, V t ω))) =
        μ.condEnt Delta (fun ω => (Gtilde ω, (fun i => W0 ω i + (a + t • d) i • Delta ω),
          C0 ω + f (a + t • d) • Delta ω)) := by
      intro t
      refine μ.condEnt_congr_cond_equiv _ _ _
        (fun p => (p.1.1, fun i => if h : i = i₀ then d i₀ • p.2.1 else p.1.2 ⟨i, h⟩ + d i • p.2.1, p.2.2))
        (fun q => ((q.1, fun i => q.2.1 i.1 - d i.1 • ((d i₀)⁻¹ • q.2.1 i₀)),
          ((d i₀)⁻¹ • q.2.1 i₀, q.2.2))) ?_ ?_
      · intro ω _
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i
        by_cases hi : i = i₀
        · subst hi
          dsimp only [U, A0]
          simp only [↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add,
            smul_smul, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, one_smul, add_smul]
          rw [mul_comm (d i) t]
          abel
        · dsimp only [E, Sperp, U, A0]
          simp only [hi, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            smul_add, smul_smul, add_smul]
          rw [mul_comm (d i) t]
          abel
      · intro ω _
        have hU : (d i₀)⁻¹ • (W0 ω i₀ + (a + t • d) i₀ • Delta ω) = U t ω := by
          dsimp only [U, A0]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add, add_smul,
            smul_smul, mul_comm t (d i₀), ← mul_assoc, inv_mul_cancel₀ hi₀, one_mul]
          abel
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
        · funext ⟨i, hi⟩
          dsimp only [E, Sperp]
          rw [hU]
          dsimp only [U]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_add, smul_smul,
            mul_comm (d i) t]
          abel
        · exact hU.symm
    -- Verify the three affine-normalized output relations:
    have hV0 : ∀ ω, V t₀ ω = C0' ω + α • U t₀ ω := fun ω => by
      simp only [V, U, C0', y₀, β, smul_add, smul_smul, sub_smul]
      abel
    have hV1 : ∀ ω, V t₁ ω = C0' ω + α • U t₁ ω := fun ω => by
      have hy1 : y₁ = β + α * t₁ := by dsimp [α, β]; field_simp [ht10]; ring
      simp only [V, U, C0', show f (a + t₁ • d) = y₁ from rfl, hy1, add_smul, smul_add, smul_smul]
      abel
    have hV2 : ∀ ω, V t₂ ω - α • U t₂ ω - C0' ω = δ • Delta ω := fun ω => by
      have hy2 : y₂ - α * t₂ - β = δ := by dsimp [δ, α, β]; ring
      simp only [V, U, C0', show f (a + t₂ • d) = y₂ from rfl, smul_add, smul_smul]
      have hEq : C0 ω + y₂ • Delta ω - (α • A0 ω + (α * t₂) • Delta ω) -
          (C0 ω - α • A0 ω + β • Delta ω) = (y₂ - α * t₂ - β) • Delta ω := by
        simp only [sub_smul]; abel
      rw [hEq, hy2]
    -- Step 1a: `H(C0' | E) ≥ lam - eps` (using point `t₂`).
    have h1a : lam - eps ≤ μ.condEnt C0' E := by
      have hsec2 := hsec (a + t₂ • d)
      rw [← hview_equiv t₂] at hsec2
      have hdet2 : μ.condEnt Delta (fun ω => (E ω, (U t₂ ω, V t₂ ω))) ≤
          μ.condEnt C0' (fun ω => (E ω, (U t₂ ω, V t₂ ω))) := by
        refine μ.condEnt_le_of_det_left _ _ _
          (fun p => δ⁻¹ • (p.2.2.2 - α • p.2.2.1 - p.1)) fun ω _ => ?_
        rw [hV2 ω, smul_smul, inv_mul_cancel₀ hδ, one_smul]
      have hdrop : μ.condEnt C0' (fun ω => (E ω, (U t₂ ω, V t₂ ω))) ≤ μ.condEnt C0' E := by
        refine μ.condEnt_mono_cond_det _ _ _ Prod.fst (fun _ _ => rfl)
      linarith
    -- Step 1b: `H(U t₀ | E, C0') ≥ lam - eps` (using point `t₁`).
    have h1b : lam - eps ≤ μ.condEnt (U t₀) (fun ω => (E ω, C0' ω)) := by
      have hsec1 := hsec (a + t₁ • d)
      rw [← hview_equiv t₁] at hsec1
      have hcond1 : μ.condEnt Delta (fun ω => (E ω, (U t₁ ω, V t₁ ω))) =
          μ.condEnt Delta (fun ω => (U t₁ ω, (E ω, C0' ω))) := by
        refine μ.condEnt_congr_cond_equiv _ _ _
          (fun p => (p.2.1, (p.1, p.2.2 - α • p.2.1)))
          (fun q => (q.2.1, (q.1, q.2.2 + α • q.1))) ?_ ?_
        · intro ω _; simp [hV1 ω]
        · intro ω _; simp [hV1 ω]
      rw [hcond1] at hsec1
      have hdet1 : μ.condEnt Delta (fun ω => (U t₁ ω, (E ω, C0' ω))) ≤
          μ.condEnt (U t₀) (fun ω => (U t₁ ω, (E ω, C0' ω))) := by
        refine μ.condEnt_le_of_det_left _ _ _
          (fun p => (t₁ - t₀)⁻¹ • (p.2.1 - p.1)) fun ω _ => ?_
        have hdiff : U t₁ ω - U t₀ ω = (t₁ - t₀) • Delta ω := by
          simp only [U, sub_smul]; abel
        rw [hdiff, smul_smul, inv_mul_cancel₀ ht10, one_smul]
      have hdrop := μ.condEnt_pair_le (U t₀) (U t₁) (fun ω => (E ω, C0' ω))
      linarith
    -- Step 1c: `H(Delta | E, C0', U t₀) ≥ lam - eps` (using point `t₀`).
    have h1c : lam - eps ≤ μ.condEnt Delta (fun ω => (U t₀ ω, (E ω, C0' ω))) := by
      have hsec0 := hsec (a + t₀ • d)
      rw [← hview_equiv t₀] at hsec0
      have hcond0 : μ.condEnt Delta (fun ω => (E ω, (U t₀ ω, V t₀ ω))) =
          μ.condEnt Delta (fun ω => (U t₀ ω, (E ω, C0' ω))) := by
        refine μ.condEnt_congr_cond_equiv _ _ _
          (fun p => (p.2.1, (p.1, p.2.2 - α • p.2.1)))
          (fun q => (q.2.1, (q.1, q.2.2 + α • q.1))) ?_ ?_
        · intro ω _; simp [hV0 ω]
        · intro ω _; simp [hV0 ω]
      rwa [hcond0] at hsec0
    -- Chain rule: `H((C0', (U t₀, Delta)) | E) ≥ 3 * (lam - eps)`.
    have htriple : 3 * (lam - eps) ≤ μ.condEnt (fun ω => (C0' ω, (U t₀ ω, Delta ω))) E := by
      rw [μ.condEnt_chain_rule C0' (fun ω => (U t₀ ω, Delta ω)) E]
      have hcond_sw : μ.condEnt (fun ω => (U t₀ ω, Delta ω)) (fun ω => (C0' ω, E ω)) =
          μ.condEnt (fun ω => (U t₀ ω, Delta ω)) (fun ω => (E ω, C0' ω)) :=
        μ.condEnt_congr_cond_equiv _ _ _ Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
      rw [hcond_sw, μ.condEnt_chain_rule (U t₀) Delta (fun ω => (E ω, C0' ω))]
      linarith
    -- Rewrite `(C0', (U t₀, Delta))` as `(C0, (A0, Delta))` given `E`.
    have htriple_eq : μ.condEnt (fun ω => (C0' ω, (U t₀ ω, Delta ω))) E =
        μ.condEnt (fun ω => ((A0 ω, Delta ω), C0 ω)) E := by
      refine μ.condEnt_congr_left_det _ _ _
        (fun p => ((p.1.2.1 - t₀ • p.1.2.2, p.1.2.2),
          p.1.1 + α • (p.1.2.1 - t₀ • p.1.2.2) - β • p.1.2.2))
        (fun q => (q.1.2 - α • q.1.1.1 + β • q.1.1.2, (q.1.1.1 + t₀ • q.1.1.2, q.1.1.2))) ?_ ?_
      · intro ω _
        refine Prod.ext (Prod.ext (by simp [U]) rfl) ?_
        simp only [U, C0', add_sub_cancel_right]
        abel
      · intro ω _; rfl
    rw [htriple_eq, μ.condEnt_chain_rule (fun ω => (A0 ω, Delta ω)) C0 E] at htriple
    -- Upper bound `H(A0, Delta | E) ≤ H(A0, Delta) = H(W0 i₀, Delta) ≤ 2 * lam`.
    have hupper : μ.condEnt (fun ω => (A0 ω, Delta ω)) E ≤ 2 * lam := by
      have h1 := μ.condEnt_le_ent (fun ω => (A0 ω, Delta ω)) E
      have h2 : μ.ent (fun ω => (A0 ω, Delta ω)) = μ.ent (fun ω => (W0 ω i₀, Delta ω)) := by
        let e : L × L ≃ L × L :=
          { toFun := fun p => (d i₀ • p.1 - a i₀ • p.2, p.2)
            invFun := fun p => ((d i₀)⁻¹ • (p.1 + a i₀ • p.2), p.2)
            left_inv := fun ⟨x, y⟩ => by
              refine Prod.ext ?_ rfl
              simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hi₀, one_smul]
              abel
            right_inv := fun ⟨x, y⟩ => by
              refine Prod.ext ?_ rfl
              simp only [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, one_smul]
              abel }
        have hcomp : e ∘ (fun ω => (A0 ω, Delta ω)) = fun ω => (W0 ω i₀, Delta ω) := by
          funext ω
          simp only [Function.comp, e, Equiv.coe_fn_mk, A0, smul_add, smul_smul, ← mul_assoc,
            mul_inv_cancel₀ hi₀, one_mul, one_smul]
          exact Prod.ext (by abel_nf) rfl
        rw [← hcomp, μ.ent_comp_equiv]
      have h3 := μ.ent_pair_le_add (fun ω => W0 ω i₀) Delta
      linarith [hW0_ent i₀]
    -- Convert conditioning `((A0, Delta), E)` to `(Gtilde, (W0, Delta))`.
    have hfinal_eq : μ.condEnt C0 (fun ω => ((A0 ω, Delta ω), E ω)) =
        μ.condEnt C0 (fun ω => (Gtilde ω, (W0 ω, Delta ω))) := by
      refine μ.condEnt_congr_cond_equiv _ _ _
        (fun p => (p.2.1, (fun i =>
          (if h : i = i₀ then d i₀ • p.1.1 else p.2.2 ⟨i, h⟩ + d i • p.1.1) - a i • p.1.2, p.1.2)))
        (fun q => (((d i₀)⁻¹ • (q.2.1 i₀ + a i₀ • q.2.2), q.2.2),
          (q.1, fun i => (q.2.1 i.1 + a i.1 • q.2.2) - d i.1 • ((d i₀)⁻¹ • (q.2.1 i₀ + a i₀ • q.2.2))))) ?_ ?_
      · intro ω _
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceDIte, A0, smul_smul, mul_inv_cancel₀ hi₀, one_smul]
          abel
        · dsimp only [E, Sperp]
          simp only [hi, ↓reduceDIte]
          abel
      · intro ω _
        rfl
    rw [hfinal_eq] at htriple
    simp only [hq3, ↓reduceIte]
    linarith
  · -- CASE 2 (`|F| = 2`): 4-point 2D affine plane `{a + s • e_{i₁} + t • e_{i₂}}`.
    classical
    have hq_eq2 : Fintype.card F = 2 := by omega
    obtain ⟨a, i₁, i₂, hi_ne, hγ⟩ := exists_nonaffine_plane_eq_two hq_eq2 f hf
    let d₁ : Fin n → F := Pi.single i₁ 1
    let d₂ : Fin n → F := Pi.single i₂ 1
    let A0 : Ω → L := fun ω => W0 ω i₁ + a i₁ • Delta ω
    let B0 : Ω → L := fun ω => W0 ω i₂ + a i₂ • Delta ω
    let Sperp : Ω → ({i : Fin n // i ≠ i₁ ∧ i ≠ i₂} → L) := fun ω i => W0 ω i.1 + a i.1 • Delta ω
    let E : Ω → γG × ({i : Fin n // i ≠ i₁ ∧ i ≠ i₂} → L) := fun ω => (Gtilde ω, Sperp ω)
    let y00 := f a
    let y10 := f (a + d₁)
    let y01 := f (a + d₂)
    let y11 := f (a + d₁ + d₂)
    let α : F := y10 - y00
    let β : F := y01 - y00
    let γ : F := y11 - y10 - y01 + y00
    have hγ_ne : γ ≠ 0 := by
      intro h0; apply hγ; linear_combination h0
    let U : F → Ω → L := fun s ω => A0 ω + s • Delta ω
    let V : F → Ω → L := fun t ω => B0 ω + t • Delta ω
    let Z : F → F → Ω → L := fun s t ω => C0 ω + f (a + s • d₁ + t • d₂) • Delta ω
    let C0' : Ω → L := fun ω => C0 ω + y00 • Delta ω - α • A0 ω - β • B0 ω
    have hview_equiv : ∀ s t : F,
        μ.condEnt Delta (fun ω => (E ω, (U s ω, (V t ω, Z s t ω)))) =
        μ.condEnt Delta (fun ω => (Gtilde ω,
          (fun i => W0 ω i + (a + s • d₁ + t • d₂) i • Delta ω),
          C0 ω + f (a + s • d₁ + t • d₂) • Delta ω)) := by
      intro s t
      refine μ.condEnt_congr_cond_equiv _ _ _
        (fun p => (p.1.1, fun i =>
          if h1 : i = i₁ then p.2.1
          else if h2 : i = i₂ then p.2.2.1
          else p.1.2 ⟨i, h1, h2⟩, p.2.2.2))
        (fun q => ((q.1, fun i => q.2.1 i.1), (q.2.1 i₁, (q.2.1 i₂, q.2.2)))) ?_ ?_
      · intro ω _
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i
        by_cases h1 : i = i₁
        · subst h1
          simp only [↓reduceDIte, U, A0, d₁, d₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hi_ne, mul_one, mul_zero, add_zero, add_smul]
          abel
        · by_cases h2 : i = i₂
          · subst h2
            simp only [h1, ↓reduceDIte, V, B0, d₁, d₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hi_ne.symm, mul_one, mul_zero, add_zero, add_smul]
            abel
          · dsimp only [E, Sperp]
            simp only [h1, h2, ↓reduceDIte, d₁, d₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, mul_zero, add_zero]
      · intro ω _
        refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ (Prod.ext ?_ rfl))
        · funext ⟨i, h1, h2⟩
          dsimp only [E, Sperp]
          simp only [d₁, d₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, mul_zero, add_zero]
        · simp only [U, A0, d₁, d₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hi_ne, mul_one, mul_zero, add_zero, add_smul]
          abel
        · simp only [V, B0, d₁, d₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hi_ne.symm, mul_one, mul_zero, add_zero, add_smul]
          abel
    have hZ00 : ∀ ω, Z 0 0 ω = C0' ω + α • A0 ω + β • B0 ω := fun ω => by
      simp only [Z, C0', y00, zero_smul, add_zero]; abel
    have hZ10 : ∀ ω, Z 1 0 ω = C0' ω + α • U 1 ω + β • B0 ω := fun ω => by
      simp only [Z, U, C0', one_smul, add_zero, zero_smul, show f (a + d₁) = y10 from rfl,
        smul_add, α, sub_smul]; abel
    have hZ01 : ∀ ω, Z 0 1 ω = C0' ω + α • A0 ω + β • V 1 ω := fun ω => by
      simp only [Z, V, C0', one_smul, add_zero, zero_smul, show f (a + d₂) = y01 from rfl,
        smul_add, β, sub_smul]; abel
    have hZ11 : ∀ ω, Z 1 1 ω - α • U 1 ω - β • V 1 ω - C0' ω = γ • Delta ω := fun ω => by
      simp only [Z, U, V, C0', one_smul, show f (a + d₁ + d₂) = y11 from rfl,
        smul_add, α, β, γ, sub_smul, add_smul]; abel
    -- Step 2a: `H(C0' | E) ≥ lam - eps` (from `(1, 1)`).
    have h2a : lam - eps ≤ μ.condEnt C0' E := by
      have hs := hsec (a + (1 : F) • d₁ + (1 : F) • d₂)
      rw [← hview_equiv 1 1] at hs
      have hdet : μ.condEnt Delta (fun ω => (E ω, (U 1 ω, (V 1 ω, Z 1 1 ω)))) ≤
          μ.condEnt C0' (fun ω => (E ω, (U 1 ω, (V 1 ω, Z 1 1 ω)))) := by
        refine μ.condEnt_le_of_det_left _ _ _
          (fun p => γ⁻¹ • (p.2.2.2.2 - α • p.2.2.1 - β • p.2.2.2.1 - p.1)) fun ω _ => ?_
        rw [hZ11 ω, smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
      have hdrop : μ.condEnt C0' (fun ω => (E ω, (U 1 ω, (V 1 ω, Z 1 1 ω)))) ≤ μ.condEnt C0' E :=
        μ.condEnt_mono_cond_det _ _ _ Prod.fst (fun _ _ => rfl)
      linarith
    -- Step 2b: `H(B0 | E, C0') ≥ lam - eps` (from `(0, 1)`).
    have h2b : lam - eps ≤ μ.condEnt B0 (fun ω => (E ω, C0' ω)) := by
      have hs := hsec (a + (0 : F) • d₁ + (1 : F) • d₂)
      rw [← hview_equiv 0 1] at hs
      have hcond : μ.condEnt Delta (fun ω => (E ω, (U 0 ω, (V 1 ω, Z 0 1 ω)))) =
          μ.condEnt Delta (fun ω => ((A0 ω, V 1 ω), (E ω, C0' ω))) := by
        refine μ.condEnt_congr_cond_equiv _ _ _
          (fun p => ((p.2.1, p.2.2.1), (p.1, p.2.2.2 - α • p.2.1 - β • p.2.2.1)))
          (fun q => (q.2.1, (q.1.1, (q.1.2, q.2.2 + α • q.1.1 + β • q.1.2)))) ?_ ?_
        · intro ω _
          refine Prod.ext (Prod.ext (by simp [U]) rfl) (Prod.ext rfl ?_)
          simp only [U, zero_smul, add_zero, hZ01 ω]
          abel
        · intro ω _; simp [U, hZ01 ω]
      rw [hcond] at hs
      have hdet : μ.condEnt Delta (fun ω => ((A0 ω, V 1 ω), (E ω, C0' ω))) ≤
          μ.condEnt B0 (fun ω => ((A0 ω, V 1 ω), (E ω, C0' ω))) := by
        refine μ.condEnt_le_of_det_left _ _ _
          (fun p => p.2.1.2 - p.1) fun ω _ => by simp [V]
      have hdrop := μ.condEnt_pair_le B0 (fun ω => (A0 ω, V 1 ω)) (fun ω => (E ω, C0' ω))
      have h01_eq : a + (0 : F) • d₁ + (1 : F) • d₂ = a + d₂ := by simp
      linarith
    -- Step 2c: `H(A0 | E, C0', B0) ≥ lam - eps` (from `(1, 0)`).
    have h2c : lam - eps ≤ μ.condEnt A0 (fun ω => (B0 ω, (E ω, C0' ω))) := by
      have hs := hsec (a + (1 : F) • d₁ + (0 : F) • d₂)
      rw [← hview_equiv 1 0] at hs
      have hcond : μ.condEnt Delta (fun ω => (E ω, (U 1 ω, (V 0 ω, Z 1 0 ω)))) =
          μ.condEnt Delta (fun ω => (U 1 ω, (B0 ω, (E ω, C0' ω)))) := by
        refine μ.condEnt_congr_cond_equiv _ _ _
          (fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2 - α • p.2.1 - β • p.2.2.1))))
          (fun q => (q.2.2.1, (q.1, (q.2.1, q.2.2.2 + α • q.1 + β • q.2.1)))) ?_ ?_
        · intro ω _
          refine Prod.ext rfl (Prod.ext (by simp [V]) (Prod.ext rfl ?_))
          simp only [V, zero_smul, add_zero, hZ10 ω]
          abel
        · intro ω _; simp [V, hZ10 ω]
      rw [hcond] at hs
      have hdet : μ.condEnt Delta (fun ω => (U 1 ω, (B0 ω, (E ω, C0' ω)))) ≤
          μ.condEnt A0 (fun ω => (U 1 ω, (B0 ω, (E ω, C0' ω)))) := by
        refine μ.condEnt_le_of_det_left _ _ _
          (fun p => p.2.1 - p.1) fun ω _ => by simp [U]
      have hdrop := μ.condEnt_pair_le A0 (U 1) (fun ω => (B0 ω, (E ω, C0' ω)))
      linarith
    -- Step 2d: `H(Delta | E, C0', B0, A0) ≥ lam - eps` (from `(0, 0)`).
    have h2d : lam - eps ≤ μ.condEnt Delta (fun ω => (A0 ω, (B0 ω, (E ω, C0' ω)))) := by
      have hs := hsec (a + (0 : F) • d₁ + (0 : F) • d₂)
      rw [← hview_equiv 0 0] at hs
      have hcond : μ.condEnt Delta (fun ω => (E ω, (U 0 ω, (V 0 ω, Z 0 0 ω)))) =
          μ.condEnt Delta (fun ω => (A0 ω, (B0 ω, (E ω, C0' ω)))) := by
        refine μ.condEnt_congr_cond_equiv _ _ _
          (fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2 - α • p.2.1 - β • p.2.2.1))))
          (fun q => (q.2.2.1, (q.1, (q.2.1, q.2.2.2 + α • q.1 + β • q.2.1)))) ?_ ?_
        · intro ω _
          refine Prod.ext (by simp [U]) (Prod.ext (by simp [V]) (Prod.ext rfl ?_))
          simp only [U, V, zero_smul, add_zero, hZ00 ω]
          abel
        · intro ω _; simp [U, V, hZ00 ω]
      rwa [hcond] at hs
    -- 4-step chain rule: `H(C0', B0, A0, Delta | E) ≥ 4 * (lam - eps)`.
    have hquad : 4 * (lam - eps) ≤ μ.condEnt (fun ω => (C0' ω, (B0 ω, (A0 ω, Delta ω)))) E := by
      rw [μ.condEnt_chain_rule C0' (fun ω => (B0 ω, (A0 ω, Delta ω))) E]
      have hsw : μ.condEnt (fun ω => (B0 ω, (A0 ω, Delta ω))) (fun ω => (C0' ω, E ω)) =
          μ.condEnt (fun ω => (B0 ω, (A0 ω, Delta ω))) (fun ω => (E ω, C0' ω)) :=
        μ.condEnt_congr_cond_equiv _ _ _ Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)
      rw [hsw, μ.condEnt_chain_rule B0 (fun ω => (A0 ω, Delta ω)) (fun ω => (E ω, C0' ω))]
      have hch2 := μ.condEnt_chain_rule A0 Delta (fun ω => (B0 ω, (E ω, C0' ω)))
      linarith
    have hquad_eq : μ.condEnt (fun ω => (C0' ω, (B0 ω, (A0 ω, Delta ω)))) E =
        μ.condEnt (fun ω => ((A0 ω, (B0 ω, Delta ω)), C0 ω)) E := by
      refine μ.condEnt_congr_left_det _ _ _
        (fun p => ((p.1.2.2.1, (p.1.2.1, p.1.2.2.2)),
          p.1.1 - y00 • p.1.2.2.2 + α • p.1.2.2.1 + β • p.1.2.1))
        (fun q => (q.1.2 + y00 • q.1.1.2.2 - α • q.1.1.1 - β • q.1.1.2.1,
          (q.1.1.2.1, (q.1.1.1, q.1.1.2.2)))) ?_ ?_
      · intro ω _; simp only [C0']; exact Prod.ext rfl (by abel_nf)
      · intro ω _; rfl
    rw [hquad_eq, μ.condEnt_chain_rule (fun ω => (A0 ω, (B0 ω, Delta ω))) C0 E] at hquad
    -- Upper bound `H(A0, B0, Delta | E) ≤ H(W0 i₁, W0 i₂, Delta) ≤ 3 * lam`.
    have hupper : μ.condEnt (fun ω => (A0 ω, (B0 ω, Delta ω))) E ≤ 3 * lam := by
      have h1 := μ.condEnt_le_ent (fun ω => (A0 ω, (B0 ω, Delta ω))) E
      have h2 : μ.ent (fun ω => (A0 ω, (B0 ω, Delta ω))) =
          μ.ent (fun ω => (W0 ω i₁, (W0 ω i₂, Delta ω))) := by
        let e : L × (L × L) ≃ L × (L × L) :=
          { toFun := fun p => (p.1 - a i₁ • p.2.2, (p.2.1 - a i₂ • p.2.2, p.2.2))
            invFun := fun p => (p.1 + a i₁ • p.2.2, (p.2.1 + a i₂ • p.2.2, p.2.2))
            left_inv := fun ⟨x, y, z⟩ => by simp
            right_inv := fun ⟨x, y, z⟩ => by simp }
        have hcomp : e ∘ (fun ω => (A0 ω, (B0 ω, Delta ω))) =
            fun ω => (W0 ω i₁, (W0 ω i₂, Delta ω)) := by
          funext ω; simp [Function.comp, e, A0, B0]
        rw [← hcomp, μ.ent_comp_equiv]
      have h3 := μ.ent_pair_le_add (fun ω => W0 ω i₁) (fun ω => (W0 ω i₂, Delta ω))
      have h4 := μ.ent_pair_le_add (fun ω => W0 ω i₂) Delta
      linarith [hW0_ent i₁, hW0_ent i₂]
    have hfinal_eq : μ.condEnt C0 (fun ω => ((A0 ω, (B0 ω, Delta ω)), E ω)) =
        μ.condEnt C0 (fun ω => (Gtilde ω, (W0 ω, Delta ω))) := by
      refine μ.condEnt_congr_cond_equiv _ _ _
        (fun p => (p.2.1, (fun i =>
          (if h1 : i = i₁ then p.1.1 else if h2 : i = i₂ then p.1.2.1 else p.2.2 ⟨i, h1, h2⟩) -
            a i • p.1.2.2, p.1.2.2)))
        (fun q => ((q.2.1 i₁ + a i₁ • q.2.2, (q.2.1 i₂ + a i₂ • q.2.2, q.2.2)),
          (q.1, fun i => q.2.1 i.1 + a i.1 • q.2.2))) ?_ ?_
      · intro ω _
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i
        by_cases h1 : i = i₁
        · subst h1; simp [A0]
        · by_cases h2 : i = i₂
          · subst h2; simp [h1, B0]
          · dsimp only [E, Sperp]; simp [h1, h2]
      · intro ω _; rfl
    rw [hfinal_eq] at hquad
    simp only [hq3, ↓reduceIte]
    linarith

/-- Exact-secrecy (`eps = 0`) specialization of Step 1: `H(C0 | Gtilde, W0, Delta) ≥ lam`. -/
theorem cond_entropy_C0_ge_lambda
    {γG : Type*} [Fintype γG]
    (μ : FinDist Ω)
    (f : (Fin n → F) → F) (hf : ¬ IsAffine f)
    (Gtilde : Ω → γG)
    (W0 : Ω → (Fin n → L))
    (Delta C0 : Ω → L)
    (lam : ℝ)
    (hW0_ent : ∀ i : Fin n, μ.ent (fun ω => W0 ω i) ≤ lam)
    (hDelta_ent : μ.ent Delta ≤ lam)
    (hsec : ∀ x : Fin n → F,
      lam ≤ μ.condEnt Delta
        (fun ω => (Gtilde ω, (fun i => W0 ω i + x i • Delta ω), C0 ω + f x • Delta ω))) :
    lam ≤ μ.condEnt C0 (fun ω => (Gtilde ω, (W0 ω, Delta ω))) := by
  have h := cond_entropy_C0_ge_lambda_approx μ f hf Gtilde W0 Delta C0 lam 0
    hW0_ent hDelta_ent (by simpa using hsec)
  simpa using h

/-- Mutual independence of the atomic non-constant random oracle outputs `O : ι → Ω → γO`
given side information `U`: for every subset `B : Finset ι`,
`H(O|_B | U) = ∑ i ∈ B, H(O_i | U)`. -/
def ROIndepGiven {ι γO γU : Type*} [Fintype ι] [DecidableEq ι] [Fintype γO] [Fintype γU]
    (μ : FinDist Ω) (O : ι → Ω → γO) (U : Ω → γU) : Prop :=
  ∀ B : Finset ι, μ.condEnt (FinDist.restrictRV O B) U = ∑ i ∈ B, μ.condEnt (O i) U

omit [Field F] [AddCommGroup L] [Module F L] in
/-- **Step 2 (General Shearer Reduction):**
If each atomic RO entry `i : ι` appears in at most `k ≤ q^n` views `A x`, `O` is mutually
independent given `U`, and `(G, U, O|_{A x})` determines `C0` for every `x : Fin n → F`, then:
`((q^n - k) : ℝ) * H(C0 | G, U) ≤ (k : ℝ) * H(G)`. -/
theorem shearer_garbling_reduction
    {ι γG γO γU : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype γG] [Fintype γO] [Fintype γU]
    (μ : FinDist Ω)
    (G : Ω → γG) (U : Ω → γU) (C0 : Ω → L)
    (O : ι → Ω → γO)
    (A : (Fin n → F) → Finset ι)
    (k : ℕ) (hk_le : k ≤ Fintype.card (Fin n → F))
    (hmult : ∀ i : ι, (Finset.univ.filter (fun x : Fin n → F => i ∈ A x)).card ≤ k)
    (hindep : ROIndepGiven μ O U)
    (hcorr : ∀ x : Fin n → F,
      μ.condEnt C0 (fun ω => (FinDist.restrictRV O (A x) ω, (G ω, U ω))) = 0) :
    ((Fintype.card (Fin n → F) - k : ℕ) : ℝ) * μ.condEnt C0 (fun ω => (G ω, U ω)) ≤
      (k : ℝ) * μ.ent G := by
  -- Pad each query's input-occurrence set `{x | i ∈ A x}` (size `≤ k`) to exact size `k`.
  have hpad : ∀ i : ι, ∃ S : Finset (Fin n → F),
      (Finset.univ.filter (fun x : Fin n → F => i ∈ A x)) ⊆ S ∧ S.card = k := fun i =>
    Finset.exists_superset_card_eq (hmult i) hk_le
  choose S hS_sub hS_card using hpad
  let B : (Fin n → F) → Finset ι := fun x => Finset.univ.filter (fun i : ι => x ∈ S i)
  have hAB : ∀ x : Fin n → F, A x ⊆ B x := by
    intro x i hi
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS_sub i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hB_exact : ∀ i : ι, (Finset.univ.filter (fun x : Fin n → F => i ∈ B x)).card = k := by
    intro i
    have hEq : Finset.univ.filter (fun x : Fin n → F => i ∈ B x) = S i := by
      ext x; simp [B]
    rw [hEq, hS_card i]
  -- Correctness still holds on the padded sets `B x ⊇ A x`.
  have hcorrB : ∀ x : Fin n → F,
      μ.condEnt C0 (fun ω => (FinDist.restrictRV O (B x) ω, (G ω, U ω))) = 0 := by
    intro x
    refine le_antisymm ?_ (μ.condEnt_nonneg _ _)
    rw [← hcorr x]
    refine μ.condEnt_mono_cond_det _ _ _
      (fun p => (fun i => p.1 ⟨i.1, hAB x i.2⟩, p.2)) (fun _ _ => rfl)
  -- Apply Shearer's inequality to `O` conditioned on `(C0, (G, U))`.
  have hshearer := μ.shearer_inequality O (Finset.univ : Finset (Fin n → F)) B
    (fun ω => (C0 ω, (G ω, U ω))) k (fun i => (hB_exact i).ge)
  -- For each `x`, `H(O|_{B x} | C0, G, U) = H(O|_{B x} | G, U) - H(C0 | G, U) ≤ H(O|_{B x} | U) - H(C0 | G, U)`.
  have hstep_x : ∀ x : Fin n → F,
      μ.condEnt (FinDist.restrictRV O (B x)) (fun ω => (C0 ω, (G ω, U ω))) ≤
        μ.condEnt (FinDist.restrictRV O (B x)) U - μ.condEnt C0 (fun ω => (G ω, U ω)) := by
    intro x
    have h1 := μ.condEnt_chain_rule C0 (FinDist.restrictRV O (B x)) (fun ω => (G ω, U ω))
    have h2 := μ.condEnt_chain_rule (FinDist.restrictRV O (B x)) C0 (fun ω => (G ω, U ω))
    have hcomm : μ.condEnt (fun ω => (C0 ω, FinDist.restrictRV O (B x) ω)) (fun ω => (G ω, U ω)) =
        μ.condEnt (fun ω => (FinDist.restrictRV O (B x) ω, C0 ω)) (fun ω => (G ω, U ω)) := by
      unfold FinDist.condEnt
      congr 1
      let e := Equiv.prodCongr (Equiv.prodComm L ((i : B x) → γO)) (Equiv.refl (γG × γU))
      exact (μ.ent_comp_equiv _ e).symm
    have hdrop := μ.condEnt_pair_le (FinDist.restrictRV O (B x)) G U
    linarith [hcorrB x]
  have hsum_upper :
      ∑ x : Fin n → F, μ.condEnt (FinDist.restrictRV O (B x)) (fun ω => (C0 ω, (G ω, U ω))) ≤
      (k : ℝ) * μ.condEnt (fun ω i => O i ω) U -
        (Fintype.card (Fin n → F) : ℝ) * μ.condEnt C0 (fun ω => (G ω, U ω)) := by
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hstep_x x
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have hsum_indep :
        ∑ x : Fin n → F, μ.condEnt (FinDist.restrictRV O (B x)) U =
        (k : ℝ) * μ.condEnt (fun ω i => O i ω) U := by
      dsimp only [ROIndepGiven] at hindep
      simp_rw [hindep]
      have hswap : ∑ x : Fin n → F, ∑ i ∈ B x, μ.condEnt (O i) U =
          ∑ i : ι, ((Finset.univ.filter (fun x : Fin n → F => i ∈ B x)).card : ℝ) *
            μ.condEnt (O i) U := by
        calc ∑ x : Fin n → F, ∑ i ∈ B x, μ.condEnt (O i) U
            = ∑ x : Fin n → F, ∑ i : ι, if i ∈ B x then μ.condEnt (O i) U else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ i : ι, ∑ x : Fin n → F, if i ∈ B x then μ.condEnt (O i) U else 0 :=
                Finset.sum_comm
          _ = ∑ i : ι, ((Finset.univ.filter (fun x : Fin n → F => i ∈ B x)).card : ℝ) *
                μ.condEnt (O i) U := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hsum_k :
          ∑ i : ι, ((Finset.univ.filter (fun x : Fin n → F => i ∈ B x)).card : ℝ) *
            μ.condEnt (O i) U =
          ∑ i : ι, (k : ℝ) * μ.condEnt (O i) U :=
        Finset.sum_congr rfl fun i _ => by rw [hB_exact i]
      rw [hsum_k, ← Finset.mul_sum]
      congr 1
      have hfull : μ.condEnt (fun ω i => O i ω) U = μ.condEnt (FinDist.restrictRV O Finset.univ) U :=
        μ.condEnt_congr_left_det _ _ _ (fun p i => p.1 i.1) (fun p i => p.1 ⟨i, Finset.mem_univ _⟩)
          (fun _ _ => rfl) (fun _ _ => rfl)
      rw [hfull, hindep Finset.univ]
    linarith
  -- Combine Shearer with `H(O | G, U) ≤ H(C0 | G, U) + H(O | C0, G, U)` and `I(O; G | U) ≤ H(G)`.
  have hchain_O : μ.condEnt (fun ω i => O i ω) (fun ω => (G ω, U ω)) ≤
      μ.condEnt C0 (fun ω => (G ω, U ω)) +
      μ.condEnt (fun ω i => O i ω) (fun ω => (C0 ω, (G ω, U ω))) := by
    have h1 := μ.condEnt_chain_rule C0 (fun ω i => O i ω) (fun ω => (G ω, U ω))
    have h2 : μ.condEnt (fun ω i => O i ω) (fun ω => (G ω, U ω)) ≤
        μ.condEnt (fun ω => (C0 ω, fun i => O i ω)) (fun ω => (G ω, U ω)) := by
      have hc := μ.condEnt_chain_rule (fun ω i => O i ω) C0 (fun ω => (G ω, U ω))
      have hcomm : μ.condEnt (fun ω => (C0 ω, fun i => O i ω)) (fun ω => (G ω, U ω)) =
          μ.condEnt (fun ω => (fun i => O i ω, C0 ω)) (fun ω => (G ω, U ω)) := by
        unfold FinDist.condEnt
        congr 1
        let e := Equiv.prodCongr (Equiv.prodComm L (ι → γO)) (Equiv.refl (γG × γU))
        exact (μ.ent_comp_equiv _ e).symm
      have hnn := μ.condEnt_nonneg C0 (fun ω => (fun i => O i ω, (G ω, U ω)))
      linarith
    linarith
  have hmut : μ.condEnt (fun ω i => O i ω) U - μ.condEnt (fun ω i => O i ω) (fun ω => (G ω, U ω)) ≤
      μ.ent G :=
    μ.mutInfo_le_ent_left G (fun ω i => O i ω) U
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcast : ((Fintype.card (Fin n → F) - k : ℕ) : ℝ) =
      (Fintype.card (Fin n → F) : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
  rw [hcast]
  nlinarith

/-- **Theorem B (`shannon_lower_bound_fq_approx`):**
Unconditional non-adaptive RO Shannon lower bound over ALL finite fields `F` (`|F| = q ≥ 2`)
and ALL `n ≥ 1`, for ANY non-affine gate `f : (Fin n → F) → F`, with approximate secrecy
defect `eps ≥ 0`:
`((q : ℝ) - 1) * (lam - 4 * eps) ≤ H(G)`. -/
theorem shannon_lower_bound_fq_approx
    {ι γG γO γP : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype γG] [Fintype γO] [Fintype γP]
    (hn : 1 ≤ n)
    (μ : FinDist Ω)
    (f : (Fin n → F) → F) (hf : ¬ IsAffine f)
    (G : Ω → γG) (O_pub : Ω → γP)
    (W0 : Ω → (Fin n → L)) (Delta C0 : Ω → L)
    (O : ι → Ω → γO)
    (A : (Fin n → F) → Finset ι)
    (lam eps : ℝ)
    (hmult : ∀ i : ι,
      (Finset.univ.filter (fun x : Fin n → F => i ∈ A x)).card ≤ (Fintype.card F) ^ (n - 1))
    (hindep : ROIndepGiven μ O (fun ω => (O_pub ω, (W0 ω, Delta ω))))
    (hcorr : ∀ x : Fin n → F,
      μ.condEnt C0 (fun ω => (FinDist.restrictRV O (A x) ω,
        (G ω, (O_pub ω, (W0 ω, Delta ω))))) = 0)
    (hW0_ent : ∀ i : Fin n, μ.ent (fun ω => W0 ω i) ≤ lam)
    (hDelta_ent : μ.ent Delta ≤ lam)
    (hsec : ∀ x : Fin n → F,
      lam - eps ≤ μ.condEnt Delta
        (fun ω => ((G ω, O_pub ω), (fun i => W0 ω i + x i • Delta ω),
          C0 ω + f x • Delta ω))) :
    ((Fintype.card F : ℝ) - 1) *
      (lam - (if 3 ≤ Fintype.card F then (3 : ℝ) else 4) * eps) ≤ μ.ent G := by
  let q := Fintype.card F
  let k := q ^ (n - 1)
  have hq_pos : 0 < q := Fintype.card_pos
  have hcard_fn : Fintype.card (Fin n → F) = q ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hqn_eq : q ^ n = q * k := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ', show q ^ (n - 1) = k from rfl]
  have hk_le : k ≤ Fintype.card (Fin n → F) := by
    rw [hcard_fn, hqn_eq]
    exact Nat.le_mul_of_pos_left k hq_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast pow_pos hq_pos (n - 1)
  have hstep1 := cond_entropy_C0_ge_lambda_approx μ f hf (fun ω => (G ω, O_pub ω)) W0 Delta C0
    lam eps hW0_ent hDelta_ent hsec
  have hcond_eq : μ.condEnt C0 (fun ω => ((G ω, O_pub ω), (W0 ω, Delta ω))) =
      μ.condEnt C0 (fun ω => (G ω, (O_pub ω, (W0 ω, Delta ω)))) :=
    μ.condEnt_congr_cond_equiv _ _ _
      (fun p => (p.1.1, (p.1.2, p.2)))
      (fun p => ((p.1, p.2.1), p.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hcond_eq] at hstep1
  have hstep2 := shearer_garbling_reduction μ G (fun ω => (O_pub ω, (W0 ω, Delta ω))) C0 O A
    k hk_le hmult hindep hcorr
  have hdiff : ((Fintype.card (Fin n → F) - k : ℕ) : ℝ) = ((q : ℝ) - 1) * (k : ℝ) := by
    rw [hcard_fn, hqn_eq, Nat.cast_sub (Nat.le_mul_of_pos_left k hq_pos), Nat.cast_mul]
    ring
  rw [hdiff] at hstep2
  have hq_ge1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
    linarith
  have hmul_le : ((q : ℝ) - 1) *
      (lam - (if 3 ≤ Fintype.card F then (3 : ℝ) else 4) * eps) * (k : ℝ) ≤
      μ.ent G * (k : ℝ) := by
    calc ((q : ℝ) - 1) *
          (lam - (if 3 ≤ Fintype.card F then (3 : ℝ) else 4) * eps) * (k : ℝ)
        = (((q : ℝ) - 1) * (k : ℝ)) *
            (lam - (if 3 ≤ Fintype.card F then (3 : ℝ) else 4) * eps) := by ring
      _ ≤ (((q : ℝ) - 1) * (k : ℝ)) *
            μ.condEnt C0 (fun ω => (G ω, (O_pub ω, (W0 ω, Delta ω)))) :=
            mul_le_mul_of_nonneg_left hstep1 (mul_nonneg hq_ge1 hk_pos.le)
      _ ≤ (k : ℝ) * μ.ent G := hstep2
      _ = μ.ent G * (k : ℝ) := mul_comm _ _
  exact le_of_mul_le_mul_right hmul_le hk_pos

/-- **Theorem B (Exact Secrecy Specialization, `shannon_lower_bound_fq`):**
Unconditional lower bound `H(G) ≥ (q - 1) * λ` for every non-affine `f : (Fin n → F) → F`
over every finite field `F` (`|F| = q ≥ 2`). -/
theorem shannon_lower_bound_fq
    {ι γG γO γP : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype γG] [Fintype γO] [Fintype γP]
    (hn : 1 ≤ n)
    (μ : FinDist Ω)
    (f : (Fin n → F) → F) (hf : ¬ IsAffine f)
    (G : Ω → γG) (O_pub : Ω → γP)
    (W0 : Ω → (Fin n → L)) (Delta C0 : Ω → L)
    (O : ι → Ω → γO)
    (A : (Fin n → F) → Finset ι)
    (lam : ℝ)
    (hmult : ∀ i : ι,
      (Finset.univ.filter (fun x : Fin n → F => i ∈ A x)).card ≤ (Fintype.card F) ^ (n - 1))
    (hindep : ROIndepGiven μ O (fun ω => (O_pub ω, (W0 ω, Delta ω))))
    (hcorr : ∀ x : Fin n → F,
      μ.condEnt C0 (fun ω => (FinDist.restrictRV O (A x) ω,
        (G ω, (O_pub ω, (W0 ω, Delta ω))))) = 0)
    (hW0_ent : ∀ i : Fin n, μ.ent (fun ω => W0 ω i) ≤ lam)
    (hDelta_ent : μ.ent Delta ≤ lam)
    (hsec : ∀ x : Fin n → F,
      lam ≤ μ.condEnt Delta
        (fun ω => ((G ω, O_pub ω), (fun i => W0 ω i + x i • Delta ω),
          C0 ω + f x • Delta ω))) :
    ((Fintype.card F : ℝ) - 1) * lam ≤ μ.ent G := by
  have h := shannon_lower_bound_fq_approx hn μ f hf G O_pub W0 Delta C0 O A lam 0
    hmult hindep hcorr hW0_ent hDelta_ent (by simpa using hsec)
  simpa using h

/-- **Theorem B (Direct Symbolic Non-Adaptive RO Instantiation, `shannon_lower_bound_symbolic_ro`):**
Given ANY finite schedule `Q : Fin m → SymbolicQuery F n` (mixing arbitrary projective-linear
queries `u · W(x)` and arbitrary joint non-linear tuple queries `(W_i(x_i))_{i ∈ S}`),
with atomic RO entries indexed by `(j, k) : Fin m × QueryKey F n` and evaluator query sets
`A_Q x := {(j, evalQueryKey (Q j) x) | j : Fin m}`:
every correct, `λ`-secret Free-ADD garbling scheme for any non-affine `f : (Fin n → F) → F`
over any finite field `F` (`|F| = q ≥ 2`) satisfies `H(G) ≥ (q - 1) * λ`! -/
theorem shannon_lower_bound_symbolic_ro
    {m : ℕ} {γG γO γP : Type*}
    [Fintype γG] [Fintype γO] [Fintype γP]
    (hn : 1 ≤ n)
    (μ : FinDist Ω)
    (f : (Fin n → F) → F) (hf : ¬ IsAffine f)
    (Q : Fin m → SymbolicQuery F n)
    (G : Ω → γG) (O_pub : Ω → γP)
    (W0 : Ω → (Fin n → L)) (Delta C0 : Ω → L)
    (O : (Fin m × QueryKey F n) → Ω → γO)
    (lam : ℝ)
    (hindep : ROIndepGiven μ O (fun ω => (O_pub ω, (W0 ω, Delta ω))))
    (hcorr : ∀ x : Fin n → F,
      μ.condEnt C0 (fun ω =>
        (FinDist.restrictRV O (Finset.univ.image (fun j : Fin m => (j, evalQueryKey (Q j) x))) ω,
          (G ω, (O_pub ω, (W0 ω, Delta ω))))) = 0)
    (hW0_ent : ∀ i : Fin n, μ.ent (fun ω => W0 ω i) ≤ lam)
    (hDelta_ent : μ.ent Delta ≤ lam)
    (hsec : ∀ x : Fin n → F,
      lam ≤ μ.condEnt Delta
        (fun ω => ((G ω, O_pub ω), (fun i => W0 ω i + x i • Delta ω),
          C0 ω + f x • Delta ω))) :
    ((Fintype.card F : ℝ) - 1) * lam ≤ μ.ent G := by
  let A : (Fin n → F) → Finset (Fin m × QueryKey F n) :=
    fun x => Finset.univ.image (fun j : Fin m => (j, evalQueryKey (Q j) x))
  refine shannon_lower_bound_fq hn μ f hf G O_pub W0 Delta C0 O A lam ?_ hindep hcorr
    hW0_ent hDelta_ent hsec
  intro ⟨j, k⟩
  have hfilt : Finset.univ.filter (fun x : Fin n → F => (j, k) ∈ A x) =
      Finset.univ.filter (fun x : Fin n → F => evalQueryKey (Q j) x = k) := by
    ext x
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨j', rfl, hk⟩; exact hk
    · intro hk; exact ⟨j, rfl, hk⟩
  rw [hfilt]
  exact query_multiplicity_le hn (Q j) k

end TheoremB

/-! ## Field Necessity Counterexample Over the Composite Ring `ℤ/4ℤ` -/

section ZMod4Counterexample

/-- The parity gate `f(x) = x mod 2` over the composite ring `ℤ/4ℤ`. -/
def zmod4Parity (x : ZMod 4) : ZMod 4 :=
  if x.val % 2 = 0 then 0 else 1

/-- `zmod4Parity` is genuinely non-affine over `ℤ/4ℤ`. -/
theorem zmod4Parity_not_affine :
    ¬ ∃ (a b : ZMod 4), ∀ x : ZMod 4, zmod4Parity x = a * x + b := by
  decide

/-- Over the composite ring `ℤ/4ℤ`, the nonzero linear query `u = 2` has fiber size
`2 > 1 = 4^(1 - 1)`, violating Lemma 5.3 (`query_multiplicity_le`) because `2` is a zero-divisor. -/
theorem zmod4_linear_query_multiplicity_exceeds :
    (2 : ZMod 4) ≠ 0 ∧
    (Fintype.card (ZMod 4)) ^ (1 - 1) <
      (Finset.univ.filter (fun x : ZMod 4 => (2 : ZMod 4) * x = 0)).card := by
  decide

/-- Row-reduced base output label for the 1-ciphertext (`1λ < 3λ`) `ℤ/4ℤ` parity gate. -/
def zmod4ParityC0 {L : Type*} [AddCommGroup L] [Module (ZMod 4) L]
    (H : L → L) (pA : ZMod 4) (A0 Delta : L) : L :=
  H ((2 : ZMod 4) • A0 + (2 * pA) • Delta) - zmod4Parity (-pA) • Delta

/-- Single published garbled ciphertext (`1` wire label = `1λ < 3λ` bits) for `zmod4Parity`. -/
def zmod4ParityTable {L : Type*} [AddCommGroup L] [Module (ZMod 4) L]
    (H : L → L) (pA : ZMod 4) (A0 Delta : L) : L :=
  zmod4ParityC0 H pA A0 Delta + zmod4Parity (1 - pA) • Delta -
    H ((2 : ZMod 4) • A0 + (2 * (1 - pA)) • Delta)

/-- Evaluator for the 1-ciphertext `ℤ/4ℤ` parity gate (using a single query `H(2 • A_in)`). -/
def zmod4ParityEval {L : Type*} [AddCommGroup L] [Module (ZMod 4) L]
    (H : L → L) (G1 : L) (xhat : ZMod 4) (A_in : L) : L :=
  if xhat.val % 2 = 0 then H ((2 : ZMod 4) • A_in)
  else H ((2 : ZMod 4) • A_in) + G1

/-- **Field Necessity Counterexample (`zmod4_parity_gate_correct_and_private`):**
Over `ℤ/4ℤ`, the non-affine parity gate `zmod4Parity` admits a Free-ADD garbling scheme using only
**1 ciphertext** (`1λ < 3λ = (|ℤ/4ℤ| - 1)λ` bits) with:
(1) exact correctness `Eval(x + pA, A0 + x•Δ) = C0 + f(x)•Δ` for all `x, pA ∈ ℤ/4ℤ`, and
(2) exact one-time-pad oracle-programming privacy for every `Δ` satisfying `2•Δ ≠ 0`. -/
theorem zmod4_parity_gate_correct_and_private
    {L : Type*} [AddCommGroup L] [Module (ZMod 4) L] [DecidableEq L]
    (pA x : ZMod 4) (A0 Delta : L) (h2Delta : (2 : ZMod 4) • Delta ≠ 0) :
    (∀ H : L → L,
      zmod4ParityEval H (zmod4ParityTable H pA A0 Delta) (x + pA) (A0 + x • Delta) =
        zmod4ParityC0 H pA A0 Delta + zmod4Parity x • Delta) ∧
    (∀ (H0 : L → L) (G_target : L),
      ∃ H : L → L,
        H ((2 : ZMod 4) • (A0 + x • Delta)) = H0 ((2 : ZMod 4) • (A0 + x • Delta)) ∧
        zmod4ParityTable H pA A0 Delta = G_target) := by
  have h2x_even : ∀ a b : ZMod 4, (a + b).val % 2 = 0 →
      (2 : ZMod 4) * a = 2 * b ∧ zmod4Parity a = zmod4Parity (-b) := by
    decide
  have h2x_odd : ∀ a b : ZMod 4, (a + b).val % 2 ≠ 0 →
      (2 : ZMod 4) * a = 2 * (1 - b) ∧ zmod4Parity a = zmod4Parity (1 - b) := by
    decide
  have h2_diff : ∀ b : ZMod 4, (2 : ZMod 4) * (1 - b) - (2 : ZMod 4) * b = 2 := by
    decide
  have hkey_ne : (2 : ZMod 4) • A0 + (2 * pA) • Delta ≠
      (2 : ZMod 4) • A0 + (2 * (1 - pA)) • Delta := by
    intro h
    apply h2Delta
    have h1 : ((2 : ZMod 4) * (1 - pA)) • Delta = ((2 : ZMod 4) * pA) • Delta := by
      have := congrArg (fun z => z - (2 : ZMod 4) • A0) h
      simpa using this.symm
    have h2 : ((2 : ZMod 4) * (1 - pA) - 2 * pA) • Delta = 0 := by
      rw [sub_smul, h1, sub_self]
    rwa [h2_diff pA] at h2
  have hsmul : (2 : ZMod 4) • (A0 + x • Delta) = (2 : ZMod 4) • A0 + (2 * x) • Delta := by
    rw [smul_add, smul_smul]
  constructor
  · intro H
    unfold zmod4ParityEval zmod4ParityTable zmod4ParityC0
    rw [hsmul]
    by_cases he : (x + pA).val % 2 = 0
    · obtain ⟨h2eq, hpeq⟩ := h2x_even x pA he
      simp only [he, ↓reduceIte, h2eq, hpeq]
      abel
    · obtain ⟨h2eq, hpeq⟩ := h2x_odd x pA he
      simp only [he, ↓reduceIte, h2eq, hpeq]
      abel
  · intro H0 G_target
    let k0 : L := (2 : ZMod 4) • A0 + (2 * pA) • Delta
    let k1 : L := (2 : ZMod 4) • A0 + (2 * (1 - pA)) • Delta
    have hk01 : k0 ≠ k1 := hkey_ne
    by_cases he : (x + pA).val % 2 = 0
    · obtain ⟨h2eq, _⟩ := h2x_even x pA he
      let v1 : L := H0 k0 - zmod4Parity (-pA) • Delta + zmod4Parity (1 - pA) • Delta - G_target
      let H : L → L := fun z => if z = k1 then v1 else H0 z
      refine ⟨H, ?_, ?_⟩
      · rw [hsmul, h2eq]
        exact ite_eq_right hk01
      · unfold zmod4ParityTable zmod4ParityC0
        change (H k0 - zmod4Parity (-pA) • Delta) + zmod4Parity (1 - pA) • Delta - H k1 = G_target
        have hHk0 : H k0 = H0 k0 := ite_eq_right hk01
        have hHk1 : H k1 = v1 := ite_eq_left rfl
        rw [hHk0, hHk1]
        dsimp only [v1]
        abel
    · obtain ⟨h2eq, _⟩ := h2x_odd x pA he
      let v0 : L := G_target + H0 k1 - zmod4Parity (1 - pA) • Delta + zmod4Parity (-pA) • Delta
      let H : L → L := fun z => if z = k0 then v0 else H0 z
      refine ⟨H, ?_, ?_⟩
      · rw [hsmul, h2eq]
        exact ite_eq_right hk01.symm
      · unfold zmod4ParityTable zmod4ParityC0
        change (H k0 - zmod4Parity (-pA) • Delta) + zmod4Parity (1 - pA) • Delta - H k1 = G_target
        have hHk0 : H k0 = v0 := ite_eq_left rfl
        have hHk1 : H k1 = H0 k1 := ite_eq_right hk01.symm
        rw [hHk0, hHk1]
        dsimp only [v0]
        abel

end ZMod4Counterexample

end ArithmeticHalfGatesBarrier
