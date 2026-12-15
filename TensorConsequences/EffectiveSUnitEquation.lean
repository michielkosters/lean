module

public import Mathlib

/-!
# Effective $r$-Term $S$-Unit Equation Theorem & Two-Recurrence Intersections

Assuming `EffectiveSubspace.Statement` (`Deicyde/alpoge-dec14`,
`Arithmetic/project-11/src/Statements/EffectiveSubspace.lean`), we prove:

1. **Explicit Height Bound (`sUnitHeightBound`) & Base Case (`r = 2`)**:
   Every 2-term equation `a 0 * x 0 + a 1 * x 1 = 0` over a number field `K` satisfies
   `affineHeight x ≤ 2 * H = sUnitHeightBound 2 d logD sumLogN H`.

2. **The Effective $r$-Term $S$-Unit Equation Theorem (`effective_r_term_sUnit_height_bound`)**:
   For ALL `r ≥ 2`, ALL number fields `K`, ALL finite sets of finite places `T`,
   ALL nonzero coefficients `a : Fin r → Kˣ`, and ALL non-degenerate `T`-unit solutions
   `x : Fin r → Kˣ` to `∑ i : Fin r, a i * x i = 0`:
   $$\mathrm{affineHeight}(x) \le \mathrm{sUnitHeightBound}(r, [K : \mathbb{Q}],
     \log |\mathrm{discr}(K)|, \sum_{v \in T} \log N(v), H),$$
   making Evertse (1984) and van der Poorten–Schlickewei (1982) completely effective for all `r ≥ 2`.

3. **Effective Two-Recurrence Intersections over `ℚ`
   (`effective_two_recurrence_intersection_bound`, `two_recurrence_intersection_finite`)**:
   Specializing to `K = ℚ`, for any primes `p : Fin r → ℕ`, `q : Fin s → ℕ` with `p i ≠ q j`
   and nonzero `a : Fin r → ℚ`, `b : Fin s → ℚ`, every non-degenerate solution `(m, n) : ℕ × ℕ`
   to `∑ i, a i * (p i : ℚ) ^ m = ∑ j, b j * (q j : ℚ) ^ n` satisfies
   `max (m : ℝ) (n : ℝ) ≤ twoRecurrenceBound r s p q a b`, yielding finiteness with an
   explicit cutoff.
-/

@[expose] public section

/-! ## Verbatim `EffectiveSubspace` Definitions & Statement (`Deicyde/alpoge-dec14`) -/

namespace EffectiveSubspace

section

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def formHeight (l : Fin n → K) : ℝ := affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

def listHeight {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, formHeight (L r)

def leftHandSide {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

end Arithmetic.Roth.Subspace

end

end

namespace Arithmetic.Roth.Subspace

def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) * ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

end Arithmetic.Roth.Subspace

namespace ExplicitBounds.SubspaceTheorem

open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace

open _root_.NumberField Module

set_option linter.unusedVariables false in
def exists_hyperplane_of_singleBound : Prop := ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) (x : Fin r → K)
    (hx : x ≠ 0)
    (hle : leftHandSide L T fI fF x ≤ Real.exp (-(r + 1 / ((n : ℝ) + 1)) * finrank ℚ K * affineHeight x))
    (hlt : singleBound r R (finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x),
    ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ 4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)

end ExplicitBounds.SubspaceTheorem

def Statement : Prop :=
  ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound

end EffectiveSubspace

/-! ## Effective $r$-Term $S$-Unit Height Bound and Two-Recurrence Intersections -/

noncomputable section

namespace TensorConsequences.EffectiveSUnitEquation

open NumberField EffectiveSubspace EffectiveSubspace.Arithmetic.Roth.Subspace
open EffectiveSubspace.ExplicitBounds.SubspaceTheorem

/-! ### Part 1: Explicit Recursive Bound Function `sUnitHeightBound` -/

/-- Explicit recursive upper bound on the affine height of non-degenerate `T`-unit solutions
to `∑ i : Fin r, a i * x i = 0`, built directly from `EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound`. -/
def sUnitHeightBound : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | 1, _, _, _, _ => 0
  | 2, _, _, _, H => 2 * H
  | r + 3, d, logD, sumLogN, H =>
    let R : ℕ := r + 3
    let B_y : ℝ := (4 : ℝ) ^ (r + 2) * (R : ℝ) ^ 2 * (1 + (R : ℝ) * H)
    let C₁ : ℝ := sUnitHeightBound (r + 2) d logD sumLogN B_y
    let H' : ℝ := (R : ℝ) * (H + C₁ + Real.log 2)
    let C₂ : ℝ := sUnitHeightBound (r + 2) d logD sumLogN H'
    let U₀ : ℝ := max (2 * (R : ℝ) * H)
      ((singleBound (r + 2) R d 1 : ℝ) *
        (1 + (R : ℝ) * H + logD + sumLogN + 2 * (R : ℝ) * (d : ℝ) * H))
    let B_low : ℝ := 2 * (R : ℝ) * (H + U₀ + Real.log 2)
    max B_low ((R : ℝ) * max C₁ C₂)

lemma sUnitHeightBound_nonneg (r d : ℕ) {logD sumLogN H : ℝ} (hH : 0 ≤ H) :
    0 ≤ sUnitHeightBound r d logD sumLogN H := by
  induction r generalizing H with
  | zero => simp [sUnitHeightBound]
  | succ r ih =>
    cases r with
    | zero => simp [sUnitHeightBound]
    | succ r =>
      cases r with
      | zero =>
        simp only [sUnitHeightBound]
        linarith
      | succ r =>
        simp only [sUnitHeightBound]
        let B_y : ℝ := (4 : ℝ) ^ (r + 2) * ((r + 3 : ℕ) : ℝ) ^ 2 * (1 + ((r + 3 : ℕ) : ℝ) * H)
        have hBy : 0 ≤ B_y := by positivity
        have hC₁ : 0 ≤ sUnitHeightBound (r + 2) d logD sumLogN B_y := ih hBy
        exact le_max_of_le_right (mul_nonneg (by positivity) (le_max_of_le_left hC₁))

lemma sUnitHeightBound_mono_H (r d : ℕ) {logD sumLogN H₁ H₂ : ℝ}
    (hH₁ : 0 ≤ H₁) (hH : H₁ ≤ H₂) :
    sUnitHeightBound r d logD sumLogN H₁ ≤ sUnitHeightBound r d logD sumLogN H₂ := by
  induction r generalizing H₁ H₂ with
  | zero => simp [sUnitHeightBound]
  | succ r ih =>
    cases r with
    | zero => simp [sUnitHeightBound]
    | succ r =>
      cases r with
      | zero =>
        simp only [sUnitHeightBound]
        linarith
      | succ r =>
        simp only [sUnitHeightBound]
        let R : ℝ := ((r + 3 : ℕ) : ℝ)
        let B_y₁ : ℝ := (4 : ℝ) ^ (r + 2) * R ^ 2 * (1 + R * H₁)
        let B_y₂ : ℝ := (4 : ℝ) ^ (r + 2) * R ^ 2 * (1 + R * H₂)
        have hBy₁ : 0 ≤ B_y₁ := by positivity
        have hBy_le : B_y₁ ≤ B_y₂ := by dsimp [B_y₁, B_y₂]; gcongr
        have hC₁ : sUnitHeightBound (r + 2) d logD sumLogN B_y₁ ≤
            sUnitHeightBound (r + 2) d logD sumLogN B_y₂ := ih hBy₁ hBy_le
        have hC₁_nonneg : 0 ≤ sUnitHeightBound (r + 2) d logD sumLogN B_y₁ :=
          sUnitHeightBound_nonneg (r + 2) d hBy₁
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        let H'₁ : ℝ := R * (H₁ + sUnitHeightBound (r + 2) d logD sumLogN B_y₁ + Real.log 2)
        let H'₂ : ℝ := R * (H₂ + sUnitHeightBound (r + 2) d logD sumLogN B_y₂ + Real.log 2)
        have hH'₁ : 0 ≤ H'₁ := by dsimp [H'₁]; positivity
        have hH'_le : H'₁ ≤ H'₂ := by dsimp [H'₁, H'₂]; gcongr
        have hC₂ := ih hH'₁ hH'_le
        apply max_le_max
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          gcongr
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact max_le_max hC₁ hC₂

lemma sUnitHeightBound_mono_sumLogN (r d : ℕ) {logD s₁ s₂ H : ℝ}
    (hs : s₁ ≤ s₂) (hH : 0 ≤ H) :
    sUnitHeightBound r d logD s₁ H ≤ sUnitHeightBound r d logD s₂ H := by
  induction r generalizing H with
  | zero => simp [sUnitHeightBound]
  | succ r ih =>
    cases r with
    | zero => simp [sUnitHeightBound]
    | succ r =>
      cases r with
      | zero => simp [sUnitHeightBound]
      | succ r =>
        simp only [sUnitHeightBound]
        let R : ℝ := ((r + 3 : ℕ) : ℝ)
        let B_y : ℝ := (4 : ℝ) ^ (r + 2) * R ^ 2 * (1 + R * H)
        have hBy : 0 ≤ B_y := by positivity
        have hC₁ : sUnitHeightBound (r + 2) d logD s₁ B_y ≤
            sUnitHeightBound (r + 2) d logD s₂ B_y := ih hBy
        have hC₁_nonneg : 0 ≤ sUnitHeightBound (r + 2) d logD s₁ B_y :=
          sUnitHeightBound_nonneg (r + 2) d hBy
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        let H'₁ : ℝ := R * (H + sUnitHeightBound (r + 2) d logD s₁ B_y + Real.log 2)
        let H'₂ : ℝ := R * (H + sUnitHeightBound (r + 2) d logD s₂ B_y + Real.log 2)
        have hH'₁ : 0 ≤ H'₁ := by dsimp [H'₁]; positivity
        have hH'_le : H'₁ ≤ H'₂ := by dsimp [H'₁, H'₂]; gcongr
        have hC₂_step : sUnitHeightBound (r + 2) d logD s₁ H'₁ ≤
            sUnitHeightBound (r + 2) d logD s₂ H'₁ := ih hH'₁
        have hC₂_mono : sUnitHeightBound (r + 2) d logD s₂ H'₁ ≤
            sUnitHeightBound (r + 2) d logD s₂ H'₂ :=
          sUnitHeightBound_mono_H (r + 2) d hH'₁ hH'_le
        have hC₂ := hC₂_step.trans hC₂_mono
        apply max_le_max
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          gcongr
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact max_le_max hC₁ hC₂

lemma sUnitHeightBound_step_r {r : ℕ} (hr : 2 ≤ r) (d : ℕ) {logD sumLogN H : ℝ}
    (hH : 0 ≤ H) :
    sUnitHeightBound r d logD sumLogN H ≤ sUnitHeightBound (r + 1) d logD sumLogN H := by
  rcases Nat.exists_eq_add_of_le' hr with ⟨k, rfl⟩
  cases k with
  | zero =>
    simp only [Nat.zero_add, sUnitHeightBound]
    apply le_max_of_le_left
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hU₀ : 2 * ((3 : ℕ) : ℝ) * H ≤ max (2 * ((3 : ℕ) : ℝ) * H)
        ((singleBound 2 3 d 1 : ℝ) *
          (1 + ((3 : ℕ) : ℝ) * H + logD + sumLogN + 2 * ((3 : ℕ) : ℝ) * (d : ℝ) * H)) :=
      le_max_left _ _
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hU₀ ⊢
    linarith
  | succ k =>
    change sUnitHeightBound (k + 3) d logD sumLogN H ≤ sUnitHeightBound (k + 4) d logD sumLogN H
    simp only [sUnitHeightBound]
    apply le_max_of_le_right
    let R : ℝ := ((k + 4 : ℕ) : ℝ)
    let B_y : ℝ := (4 : ℝ) ^ (k + 3) * R ^ 2 * (1 + R * H)
    have hBy_ge : H ≤ B_y := by
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 3) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ (by dsimp [R]; norm_cast; omega)
      have h3 : H ≤ 1 + R * H := by
        nlinarith [show (1 : ℝ) ≤ R by dsimp [R]; norm_cast; omega]
      calc
        H ≤ 1 * (1 + R * H) := by linarith
        _ ≤ ((4 : ℝ) ^ (k + 3) * R ^ 2) * (1 + R * H) := by
          gcongr
          nlinarith
    have hmono := sUnitHeightBound_mono_H (k + 3) d (logD := logD) (sumLogN := sumLogN) hH hBy_ge
    have hnn : 0 ≤ sUnitHeightBound (k + 3) d logD sumLogN B_y :=
      sUnitHeightBound_nonneg (k + 3) d (hH.trans hBy_ge)
    have hR1 : (1 : ℝ) ≤ R := by dsimp [R]; norm_cast; omega
    let H' : ℝ := R * (H + sUnitHeightBound (k + 3) d logD sumLogN B_y + Real.log 2)
    calc
      sUnitHeightBound (k + 3) d logD sumLogN H
        ≤ sUnitHeightBound (k + 3) d logD sumLogN B_y := hmono
      _ ≤ max (sUnitHeightBound (k + 3) d logD sumLogN B_y)
            (sUnitHeightBound (k + 3) d logD sumLogN H') := le_max_left _ _
      _ ≤ R * max (sUnitHeightBound (k + 3) d logD sumLogN B_y)
            (sUnitHeightBound (k + 3) d logD sumLogN H') :=
        le_mul_of_one_le_left (le_max_of_le_left hnn) hR1

lemma sUnitHeightBound_mono_r {r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) (d : ℕ)
    {logD sumLogN H : ℝ} (hH : 0 ≤ H) :
    sUnitHeightBound r₁ d logD sumLogN H ≤ sUnitHeightBound r₂ d logD sumLogN H := by
  induction hr with
  | refl => exact le_rfl
  | step hle ih =>
    exact ih.trans (sUnitHeightBound_step_r (hr₁.trans hle) d hH)

/-! ### Part 2: Height, Norm, and Finite-Place API for `EffectiveSubspace` -/

section HeightAPI

lemma finset_hasFiniteMulSupport_prod {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, (f i).HasFiniteMulSupport) :
    (fun v : α => ∏ i ∈ s, f i v).HasFiniteMulSupport := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Function.hasFiniteMulSupport_one]
  | @insert a s ha ih =>
    have hfa : (f a).HasFiniteMulSupport := hf a (Finset.mem_insert_self a s)
    have hfs : (fun v => ∏ i ∈ s, f i v).HasFiniteMulSupport :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun v => ∏ i ∈ insert a s, f i v) = fun v => f a v * ∏ i ∈ s, f i v := by
      ext v; exact Finset.prod_insert ha
    rw [heq]
    exact hfa.mul hfs

lemma finprod_prod_comm {ι α : Type*} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, (f i).HasFiniteMulSupport) :
    (∏ i : ι, ∏ᶠ v : α, f i v) = ∏ᶠ v : α, ∏ i : ι, f i v := by
  classical
  have go : ∀ s : Finset ι,
      (∏ i ∈ s, ∏ᶠ v : α, f i v) = ∏ᶠ v : α, ∏ i ∈ s, f i v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih]
      have h1 : (fun v => ∏ i ∈ s, f i v).HasFiniteMulSupport :=
        finset_hasFiniteMulSupport_prod s f fun i _ => hf i
      rw [← finprod_mul_distrib (hf a) h1]
      refine finprod_congr fun v => ?_
      rw [Finset.prod_insert ha]
  exact go Finset.univ

lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma single_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {i : ι} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf i hi))
    (one_le_prod_of_one_le (s.erase i) f fun j hj => hf j (Finset.mem_of_mem_erase hj))

lemma finset_prod_le_finprod_of_one_le {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf_sup : f.HasFiniteMulSupport) (hf_one : ∀ v, 1 ≤ f v) :
    ∏ v ∈ s, f v ≤ ∏ᶠ v : α, f v := by
  classical
  let s' := s ∪ hf_sup.toFinset
  have hsub : f.mulSupport ⊆ (s' : Set α) := by
    intro v hv
    exact Finset.mem_coe.mpr (Finset.mem_union_right s (hf_sup.mem_toFinset.mpr hv))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub]
  have hsub_s : s ⊆ s' := Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub_s]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun v _ => zero_le_one.trans (hf_one v))
    (one_le_prod_of_one_le (s' \ s) f fun v _ => hf_one v)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
lemma finrank_pos (K : Type) [Field K] [NumberField K] :
    0 < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)

omit [NumberField K] in
lemma le_infiniteNorm {m : ℕ} (w : InfinitePlace K) (x : Fin m → K) (i : Fin m) :
    w (x i) ≤ infiniteNorm w x := by
  unfold infiniteNorm
  have _ : Nonempty (Fin m) := ⟨i⟩
  exact le_ciSup (f := fun j : Fin m => w (x j)) (Set.Finite.bddAbove (Set.finite_range _)) i

omit [NumberField K] in
lemma infiniteNorm_nonneg {m : ℕ} (hm : 0 < m) (w : InfinitePlace K) (x : Fin m → K) :
    0 ≤ infiniteNorm w x :=
  le_trans (apply_nonneg w (x ⟨0, hm⟩)) (le_infiniteNorm w x ⟨0, hm⟩)

omit [NumberField K] in
lemma infiniteNorm_le {m : ℕ} (hm : 0 < m) (w : InfinitePlace K) (x : Fin m → K) {B : ℝ}
    (h : ∀ i : Fin m, w (x i) ≤ B) :
    infiniteNorm w x ≤ B := by
  unfold infiniteNorm
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact ciSup_le h

omit [NumberField K] in
lemma infiniteNorm_pos {m : ℕ} (w : InfinitePlace K) {x : Fin m → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (le_infiniteNorm w x i)

lemma le_finiteNorm {m : ℕ} (v : FinitePlace K) (x : Fin m → K) (i : Fin m) :
    v (x i) ≤ finiteNorm v x := by
  unfold finiteNorm
  have _ : Nonempty (Fin m) := ⟨i⟩
  exact le_ciSup (f := fun j : Fin m => v (x j)) (Set.Finite.bddAbove (Set.finite_range _)) i

lemma finiteNorm_nonneg {m : ℕ} (hm : 0 < m) (v : FinitePlace K) (x : Fin m → K) :
    0 ≤ finiteNorm v x :=
  le_trans (apply_nonneg v (x ⟨0, hm⟩)) (le_finiteNorm v x ⟨0, hm⟩)

lemma finiteNorm_le {m : ℕ} (hm : 0 < m) (v : FinitePlace K) (x : Fin m → K) {B : ℝ}
    (h : ∀ i : Fin m, v (x i) ≤ B) :
    finiteNorm v x ≤ B := by
  unfold finiteNorm
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact ciSup_le h

lemma finiteNorm_pos {m : ℕ} (v : FinitePlace K) {x : Fin m → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (le_finiteNorm v x i)

omit [NumberField K] in
lemma infiniteNorm_smul {m : ℕ} (hm : 0 < m) (w : InfinitePlace K) (c : K) (x : Fin m → K) :
    infiniteNorm w (fun i => c * x i) = w c * infiniteNorm w x := by
  apply le_antisymm
  · refine infiniteNorm_le hm w _ fun i => ?_
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (le_infiniteNorm w x i) (apply_nonneg w c)
  · by_cases hc : w c = 0
    · rw [hc, zero_mul]
      exact infiniteNorm_nonneg hm w _
    · have hc_pos : 0 < w c := lt_of_le_of_ne (apply_nonneg w c) (Ne.symm hc)
      rw [← le_div_iff₀' hc_pos]
      refine infiniteNorm_le hm w x fun i => ?_
      rw [le_div_iff₀' hc_pos, ← map_mul]
      exact le_infiniteNorm w (fun i => c * x i) i

lemma finiteNorm_smul {m : ℕ} (hm : 0 < m) (v : FinitePlace K) (c : K) (x : Fin m → K) :
    finiteNorm v (fun i => c * x i) = v c * finiteNorm v x := by
  apply le_antisymm
  · refine finiteNorm_le hm v _ fun i => ?_
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (le_finiteNorm v x i) (apply_nonneg v c)
  · by_cases hc : v c = 0
    · rw [hc, zero_mul]
      exact finiteNorm_nonneg hm v _
    · have hc_pos : 0 < v c := lt_of_le_of_ne (apply_nonneg v c) (Ne.symm hc)
      rw [← le_div_iff₀' hc_pos]
      refine finiteNorm_le hm v x fun i => ?_
      rw [le_div_iff₀' hc_pos, ← map_mul]
      exact le_finiteNorm v (fun i => c * x i) i

lemma hasFiniteMulSupport_finiteNorm {m : ℕ} (hm : 0 < m) {x : Fin m → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hfin_i : ∀ i : Fin m, ({v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    intro i
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v hv => hv.2
  have hfin : (⋃ i : Fin m, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite :=
    Set.finite_iUnion hfin_i
  refine hfin.subset ?_
  intro v hv
  simp only [Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq] at hv ⊢
  by_contra! hall
  apply hv
  apply le_antisymm
  · refine finiteNorm_le hm v x fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hall i hi).le
  · simpa [hall i₀ hi₀] using le_finiteNorm v x i₀

lemma one_le_relativeLogHeight {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) :
    1 ≤ relativeLogHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hm : 0 < m := i₀.pos
  have hprod := NumberField.prod_abs_eq_one hi₀
  rw [← hprod]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => apply_nonneg v _) ?_
  · refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => ?_
    exact pow_le_pow_left₀ (apply_nonneg w _) (le_infiniteNorm w x i₀) _
  · exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hi₀) (fun v => apply_nonneg v _)
      (hasFiniteMulSupport_finiteNorm hm hx) (fun v => le_finiteNorm v x i₀)
  · exact Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNorm_nonneg hm w x) _

lemma relativeLogHeight_pos {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) :
    0 < relativeLogHeight x :=
  lt_of_lt_of_le one_pos (one_le_relativeLogHeight hx)

lemma affineHeight_nonneg {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) :
    0 ≤ affineHeight x := by
  unfold affineHeight
  exact div_nonneg (Real.log_nonneg (one_le_relativeLogHeight hx)) (finrank_pos K).le

lemma relativeLogHeight_smul {m : ℕ} (hm : 0 < m) {c : K} (hc : c ≠ 0) {x : Fin m → K}
    (hx : x ≠ 0) :
    relativeLogHeight (fun i => c * x i) = relativeLogHeight x := by
  unfold relativeLogHeight
  have h1 : (∏ w : InfinitePlace K, infiniteNorm w (fun i => c * x i) ^ w.mult) =
      (∏ w : InfinitePlace K, w c ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult := by
    simp_rw [infiniteNorm_smul hm, mul_pow, Finset.prod_mul_distrib]
  have h2 : (∏ᶠ v : FinitePlace K, finiteNorm v (fun i => c * x i)) =
      (∏ᶠ v : FinitePlace K, v c) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
    simp_rw [finiteNorm_smul hm]
    exact finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hc)
      (hasFiniteMulSupport_finiteNorm hm hx)
  rw [h1, h2]
  calc
    (∏ w : InfinitePlace K, w c ^ w.mult) * (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
        ((∏ᶠ v : FinitePlace K, v c) * ∏ᶠ v : FinitePlace K, finiteNorm v x)
      = ((∏ w : InfinitePlace K, w c ^ w.mult) * ∏ᶠ v : FinitePlace K, v c) *
        ((∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
          ∏ᶠ v : FinitePlace K, finiteNorm v x) := by ring
    _ = 1 * ((∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
          ∏ᶠ v : FinitePlace K, finiteNorm v x) := by rw [NumberField.prod_abs_eq_one hc]
    _ = _ := one_mul _

lemma affineHeight_smul {m : ℕ} (hm : 0 < m) {c : K} (hc : c ≠ 0) {x : Fin m → K} (hx : x ≠ 0) :
    affineHeight (fun i => c * x i) = affineHeight x := by
  unfold affineHeight
  rw [relativeLogHeight_smul hm hc hx]

lemma relativeLogHeight_comp_equiv {m m' : ℕ} (e : Fin m' ≃ Fin m) (x : Fin m → K) :
    relativeLogHeight (x ∘ e) = relativeLogHeight x := by
  unfold relativeLogHeight infiniteNorm finiteNorm
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    exact e.iSup_congr fun _ => rfl
  · refine finprod_congr fun v => ?_
    exact e.iSup_congr fun _ => rfl

lemma affineHeight_comp_equiv {m m' : ℕ} (e : Fin m' ≃ Fin m) (x : Fin m → K) :
    affineHeight (x ∘ e) = affineHeight x := by
  unfold affineHeight
  rw [relativeLogHeight_comp_equiv]

/-- Absolute logarithmic height of a single element `z : K`, defined via `formHeight ![z]`. -/
def elemHeight (z : K) : ℝ := formHeight ![z]

lemma elemHeight_def (z : K) : elemHeight z = affineHeight ![1, z] := by
  unfold elemHeight formHeight
  have h : (Fin.cons 1 ![z] : Fin 2 → K) = ![1, z] := by
    ext i
    fin_cases i <;> rfl
  rw [h]

omit [NumberField K] in
lemma pair_ne_zero_left (a b : K) (ha : a ≠ 0) : (![a, b] : Fin 2 → K) ≠ 0 := by
  intro h
  exact ha (congr_fun h 0)

omit [NumberField K] in
lemma pair_ne_zero_right (a b : K) (hb : b ≠ 0) : (![a, b] : Fin 2 → K) ≠ 0 := by
  intro h
  exact hb (congr_fun h 1)

lemma elemHeight_nonneg (z : K) : 0 ≤ elemHeight z := by
  rw [elemHeight_def]
  exact affineHeight_nonneg (pair_ne_zero_left 1 z one_ne_zero)

lemma elemHeight_neg (z : K) : elemHeight (-z) = elemHeight z := by
  simp only [elemHeight_def]
  unfold affineHeight relativeLogHeight infiniteNorm finiteNorm
  have hw : ∀ w : InfinitePlace K, (⨆ i : Fin 2, w (![1, -z] i)) = ⨆ i : Fin 2, w (![1, z] i) := by
    intro w
    refine iSup_congr fun i => ?_
    fin_cases i
    · rfl
    · exact w.1.map_neg z
  have hv : ∀ v : FinitePlace K, (⨆ i : Fin 2, v (![1, -z] i)) = ⨆ i : Fin 2, v (![1, z] i) := by
    intro v
    refine iSup_congr fun i => ?_
    fin_cases i
    · rfl
    · exact map_neg_eq_map v z
  simp_rw [hw, hv]

lemma elemHeight_inv {z : K} (hz : z ≠ 0) : elemHeight z⁻¹ = elemHeight z := by
  rw [elemHeight_def, elemHeight_def]
  have h1 : (![1, z⁻¹] : Fin 2 → K) = fun i => z⁻¹ * (![z, 1] i) := by
    ext i
    fin_cases i <;> simp [hz]
  rw [h1, affineHeight_smul (by decide) (inv_ne_zero hz) (pair_ne_zero_right z 1 one_ne_zero)]
  have h2 : (![z, 1] : Fin 2 → K) = (![1, z] : Fin 2 → K) ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h2, affineHeight_comp_equiv]

omit [NumberField K] in
lemma infiniteNorm_pair_one (w : InfinitePlace K) (z : K) :
    infiniteNorm w ![1, z] = max 1 (w z) := by
  apply le_antisymm
  · refine infiniteNorm_le (by decide) w _ fun i => ?_
    fin_cases i
    · simp
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · simpa using le_infiniteNorm w ![1, z] 0
    · exact le_infiniteNorm w ![1, z] 1

lemma finiteNorm_pair_one (v : FinitePlace K) (z : K) :
    finiteNorm v ![1, z] = max 1 (v z) := by
  apply le_antisymm
  · refine finiteNorm_le (by decide) v _ fun i => ?_
    fin_cases i
    · simp
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · simpa using le_finiteNorm v ![1, z] 0
    · exact le_finiteNorm v ![1, z] 1

lemma hasFiniteMulSupport_max_one (z : K) :
    (fun v : FinitePlace K => max 1 (v z)).HasFiniteMulSupport := by
  have heq : (fun v : FinitePlace K => max 1 (v z)) = fun v => finiteNorm v ![1, z] := by
    ext v; exact (finiteNorm_pair_one v z).symm
  rw [heq]
  exact hasFiniteMulSupport_finiteNorm (by decide) (pair_ne_zero_left 1 z one_ne_zero)

lemma relativeLogHeight_pair_one (z : K) :
    relativeLogHeight ![1, z] =
      (∏ w : InfinitePlace K, max 1 (w z) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v z) := by
  unfold relativeLogHeight
  simp_rw [infiniteNorm_pair_one, finiteNorm_pair_one]

lemma exp_finrank_mul_elemHeight (z : K) :
    Real.exp ((Module.finrank ℚ K : ℝ) * elemHeight z) = relativeLogHeight ![1, z] := by
  rw [elemHeight_def, affineHeight]
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos K).ne'
  rw [mul_div_cancel₀ _ hd, Real.exp_log (relativeLogHeight_pos (pair_ne_zero_left 1 z one_ne_zero))]

lemma elemHeight_mul_le (a b : K) : elemHeight (a * b) ≤ elemHeight a + elemHeight b := by
  rw [elemHeight_def, elemHeight_def, elemHeight_def]
  unfold affineHeight
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (finrank_pos K).le
  rw [← Real.log_mul (relativeLogHeight_pos (pair_ne_zero_left 1 a one_ne_zero)).ne'
    (relativeLogHeight_pos (pair_ne_zero_left 1 b one_ne_zero)).ne']
  apply Real.log_le_log (relativeLogHeight_pos (pair_ne_zero_left 1 (a * b) one_ne_zero))
  simp_rw [relativeLogHeight_pair_one]
  have hmul :
      ((∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v a)) *
      ((∏ w : InfinitePlace K, max 1 (w b) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v b)) =
      (∏ w : InfinitePlace K, (max 1 (w a) * max 1 (w b)) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, max 1 (v a) * max 1 (v b) := by
    have hfp : (∏ᶠ v : FinitePlace K, max 1 (v a)) * (∏ᶠ v : FinitePlace K, max 1 (v b)) =
        ∏ᶠ v : FinitePlace K, max 1 (v a) * max 1 (v b) :=
      (finprod_mul_distrib (hasFiniteMulSupport_max_one a) (hasFiniteMulSupport_max_one b)).symm
    have hinf :
        (∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) *
        (∏ w : InfinitePlace K, max 1 (w b) ^ w.mult) =
        ∏ w : InfinitePlace K, (max 1 (w a) * max 1 (w b)) ^ w.mult := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]
    calc
      ((∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v a)) *
          ((∏ w : InfinitePlace K, max 1 (w b) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v b))
        = ((∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) *
            (∏ w : InfinitePlace K, max 1 (w b) ^ w.mult)) *
          ((∏ᶠ v : FinitePlace K, max 1 (v a)) * (∏ᶠ v : FinitePlace K, max 1 (v b))) := by ring
      _ = _ := by rw [hinf, hfp]
  rw [hmul]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => by positivity) ?_
  · refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _) fun w _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [map_mul]
    exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (apply_nonneg w _) (by positivity))
  · refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one (a * b)) (fun v => by positivity)
      ((hasFiniteMulSupport_max_one a).mul (hasFiniteMulSupport_max_one b)) fun v => ?_
    rw [map_mul]
    exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (apply_nonneg v _) (by positivity))
  · exact Finset.prod_nonneg fun w _ => pow_nonneg (by positivity) _

lemma elemHeight_add_le (a b : K) :
    elemHeight (a + b) ≤ elemHeight a + elemHeight b + Real.log 2 := by
  rw [elemHeight_def, elemHeight_def, elemHeight_def]
  unfold affineHeight
  have hd_pos : 0 < (Module.finrank ℚ K : ℝ) := finrank_pos K
  have hlog2 : Real.log 2 = Real.log ((2 : ℝ) ^ Module.finrank ℚ K) / (Module.finrank ℚ K : ℝ) := by
    rw [Real.log_pow, mul_div_cancel_left₀ _ hd_pos.ne']
  rw [hlog2, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hd_pos.le
  have hp1 := relativeLogHeight_pos (pair_ne_zero_left 1 a one_ne_zero)
  have hp2 := relativeLogHeight_pos (pair_ne_zero_left 1 b one_ne_zero)
  have hp3 : (0 : ℝ) < (2 : ℝ) ^ Module.finrank ℚ K := by positivity
  rw [← Real.log_mul hp1.ne' hp2.ne', ← Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne']
  apply Real.log_le_log (relativeLogHeight_pos (pair_ne_zero_left 1 (a + b) one_ne_zero))
  simp_rw [relativeLogHeight_pair_one]
  have h2 : (2 : ℝ) ^ Module.finrank ℚ K = ∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult := by
    rw [← InfinitePlace.sum_mult_eq, Finset.prod_pow_eq_pow_sum]
  rw [h2]
  have hmul :
      ((∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v a)) *
      ((∏ w : InfinitePlace K, max 1 (w b) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v b)) *
      (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult) =
      (∏ w : InfinitePlace K, (2 * max 1 (w a) * max 1 (w b)) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, max 1 (v a) * max 1 (v b) := by
    have hfp : (∏ᶠ v : FinitePlace K, max 1 (v a)) * (∏ᶠ v : FinitePlace K, max 1 (v b)) =
        ∏ᶠ v : FinitePlace K, max 1 (v a) * max 1 (v b) :=
      (finprod_mul_distrib (hasFiniteMulSupport_max_one a) (hasFiniteMulSupport_max_one b)).symm
    have hinf :
        (∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) *
        (∏ w : InfinitePlace K, max 1 (w b) ^ w.mult) *
        (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult) =
        ∏ w : InfinitePlace K, (2 * max 1 (w a) * max 1 (w b)) ^ w.mult := by
      simp_rw [mul_pow, Finset.prod_mul_distrib]
      ring
    calc
      ((∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v a)) *
          ((∏ w : InfinitePlace K, max 1 (w b) ^ w.mult) * ∏ᶠ v : FinitePlace K, max 1 (v b)) *
          (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult)
        = ((∏ w : InfinitePlace K, max 1 (w a) ^ w.mult) *
            (∏ w : InfinitePlace K, max 1 (w b) ^ w.mult) *
            (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult)) *
          ((∏ᶠ v : FinitePlace K, max 1 (v a)) * (∏ᶠ v : FinitePlace K, max 1 (v b))) := by ring
      _ = _ := by rw [hinf, hfp]
  rw [hmul]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => by positivity) ?_
  · refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (by positivity) _) fun w _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hwa : w a ≤ max 1 (w a) := le_max_right _ _
    have hwb : w b ≤ max 1 (w b) := le_max_right _ _
    have h1a : 1 ≤ max 1 (w a) := le_max_left _ _
    have h1b : 1 ≤ max 1 (w b) := le_max_left _ _
    refine max_le ?_ ?_
    · nlinarith
    · calc
        w (a + b) ≤ w a + w b := w.1.add_le a b
        _ ≤ max 1 (w a) + max 1 (w b) := add_le_add hwa hwb
        _ ≤ 2 * max 1 (w a) * max 1 (w b) := by nlinarith
  · refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one (a + b)) (fun v => by positivity)
      ((hasFiniteMulSupport_max_one a).mul (hasFiniteMulSupport_max_one b)) fun v => ?_
    have hv : v (a + b) ≤ max (v a) (v b) := FinitePlace.add_le v a b
    have h1a : 1 ≤ max 1 (v a) := le_max_left _ _
    have h1b : 1 ≤ max 1 (v b) := le_max_left _ _
    refine max_le (one_le_mul_of_one_le_of_one_le h1a h1b) ?_
    refine hv.trans (max_le ?_ ?_)
    · exact (le_max_right 1 (v a)).trans (le_mul_of_one_le_right (by positivity) h1b)
    · exact (le_max_right 1 (v b)).trans (le_mul_of_one_le_left (by positivity) h1a)
  · exact Finset.prod_nonneg fun w _ => pow_nonneg (by positivity) _

lemma elemHeight_zero : elemHeight (0 : K) = 0 := by
  rw [elemHeight_def]
  unfold affineHeight
  have h1 : relativeLogHeight ![1, (0 : K)] = 1 := by
    rw [relativeLogHeight_pair_one]
    simp
  rw [h1, Real.log_one, zero_div]

lemma elemHeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    elemHeight (∑ i ∈ s, f i) ≤ (∑ i ∈ s, elemHeight (f i)) + (s.card : ℝ) * Real.log 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elemHeight_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc
      elemHeight (f a + ∑ i ∈ s, f i)
        ≤ elemHeight (f a) + elemHeight (∑ i ∈ s, f i) + Real.log 2 := elemHeight_add_le _ _
      _ ≤ elemHeight (f a) + ((∑ i ∈ s, elemHeight (f i)) + (s.card : ℝ) * Real.log 2) +
            Real.log 2 := by linarith
      _ = (elemHeight (f a) + ∑ i ∈ s, elemHeight (f i)) + ((s.card : ℝ) + 1) * Real.log 2 := by
        ring

lemma affineHeight_pair_eq_elemHeight_div {a b : K} (ha : a ≠ 0) :
    affineHeight ![a, b] = elemHeight (b / a) := by
  rw [elemHeight_def]
  have h : (![a, b] : Fin 2 → K) = fun i => a * (![1, b / a] i) := by
    ext i
    fin_cases i <;> simp [ha, mul_div_cancel₀]
  rw [h, affineHeight_smul (by decide) ha (pair_ne_zero_left 1 (b / a) one_ne_zero)]

lemma elemHeight_div_le_affineHeight {m : ℕ} (x : Fin m → K) (i j : Fin m) (hj : x j ≠ 0) :
    elemHeight (x i / x j) ≤ affineHeight x := by
  have hx : x ≠ 0 := fun h => hj (congr_fun h j)
  have hm : 0 < m := j.pos
  rw [← affineHeight_pair_eq_elemHeight_div hj]
  unfold affineHeight
  apply div_le_div_of_nonneg_right _ (finrank_pos K).le
  apply Real.log_le_log (relativeLogHeight_pos (pair_ne_zero_left (x j) (x i) hj))
  unfold relativeLogHeight
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => finiteNorm_nonneg (by decide) v _) ?_
  · refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNorm_nonneg (by decide) w _) _)
      fun w _ => ?_
    refine pow_le_pow_left₀ (infiniteNorm_nonneg (by decide) w _) ?_ _
    refine infiniteNorm_le (by decide) w ![x j, x i] fun k => ?_
    fin_cases k
    · exact le_infiniteNorm w x j
    · exact le_infiniteNorm w x i
  · refine finprod_le_finprod₀
      (hasFiniteMulSupport_finiteNorm (by decide) (pair_ne_zero_left (x j) (x i) hj))
      (fun v => finiteNorm_nonneg (by decide) v _)
      (hasFiniteMulSupport_finiteNorm hm hx) fun v => ?_
    refine finiteNorm_le (by decide) v ![x j, x i] fun k => ?_
    fin_cases k
    · exact le_finiteNorm v x j
    · exact le_finiteNorm v x i
  · exact Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNorm_nonneg hm w x) _

lemma affineHeight_le_sum_elemHeight {m : ℕ} (x : Fin m → K) (j₀ : Fin m) (hj₀ : x j₀ ≠ 0) :
    affineHeight x ≤ ∑ i : Fin m, elemHeight (x i / x j₀) := by
  have hm : 0 < m := j₀.pos
  let y : Fin m → K := fun i => x i / x j₀
  have hy0 : y ≠ 0 := fun h => by
    have := congr_fun h j₀
    simp [y, hj₀] at this
  have hxy : x = fun i => x j₀ * y i := by
    ext i
    simp [y, mul_div_cancel₀ _ hj₀]
  conv_lhs => rw [hxy, affineHeight_smul hm hj₀ hy0]
  unfold affineHeight
  have hd : 0 < (Module.finrank ℚ K : ℝ) := finrank_pos K
  simp only [elemHeight_def, affineHeight]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [← Real.log_prod fun i _ =>
    (relativeLogHeight_pos (pair_ne_zero_left 1 (y i) one_ne_zero)).ne']
  apply Real.log_le_log (relativeLogHeight_pos hy0)
  unfold relativeLogHeight
  simp_rw [infiniteNorm_pair_one, finiteNorm_pair_one]
  have hswap :
      ∏ i : Fin m, ((∏ w : InfinitePlace K, max 1 (w (y i)) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, max 1 (v (y i))) =
      (∏ w : InfinitePlace K, (∏ i : Fin m, max 1 (w (y i))) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, ∏ i : Fin m, max 1 (v (y i)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Finset.prod_pow]
    · exact finprod_prod_comm (fun i (v : FinitePlace K) => max 1 (v (y i))) fun i =>
        hasFiniteMulSupport_max_one (y i)
  rw [hswap]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => finiteNorm_nonneg hm v y) ?_
  · refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNorm_nonneg hm w y) _) fun w _ => ?_
    refine pow_le_pow_left₀ (infiniteNorm_nonneg hm w y) ?_ _
    refine infiniteNorm_le hm w y fun i => ?_
    exact (le_max_right 1 (w (y i))).trans
      (single_le_prod_of_one_le Finset.univ (fun j => max 1 (w (y j)))
        (fun j _ => le_max_left 1 (w (y j))) (Finset.mem_univ i))
  · refine finprod_le_finprod₀ (hasFiniteMulSupport_finiteNorm hm hy0)
      (fun (v : FinitePlace K) => finiteNorm_nonneg hm v y)
      (finset_hasFiniteMulSupport_prod Finset.univ (fun i (v : FinitePlace K) => max 1 (v (y i)))
        fun i _ => hasFiniteMulSupport_max_one (y i)) fun (v : FinitePlace K) => ?_
    refine finiteNorm_le hm v y fun i => ?_
    exact (le_max_right 1 (v (y i))).trans
      (single_le_prod_of_one_le Finset.univ (fun j => max 1 (v (y j)))
        (fun j _ => le_max_left 1 (v (y j))) (Finset.mem_univ i))
  · exact Finset.prod_nonneg fun w _ => pow_nonneg (Finset.prod_nonneg fun i _ => by positivity) _

lemma absNorm_le_of_one_lt_finitePlace {v : FinitePlace K} {z : K} (_hz : z ≠ 0) (hv : 1 < v z) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v z := by
  have h1 : (v z : ℝ) = ‖FinitePlace.embedding v.maximalIdeal z‖ :=
    (FinitePlace.norm_embedding_eq v z).symm
  have hnorm_gt : 1 < ‖FinitePlace.embedding v.maximalIdeal z‖ := h1 ▸ hv
  rw [h1, FinitePlace.norm_def]
  have hval_ne : Valued.v (FinitePlace.embedding v.maximalIdeal z) ≠ 0 :=
    Valued.v.ne_zero_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans hnorm_gt))
  rw [WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero v.maximalIdeal)
      hval_ne]
  norm_cast
  conv_lhs => rw [← zpow_one (v.maximalIdeal.asIdeal.absNorm : NNReal)]
  apply zpow_le_zpow_right₀ (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal).le
  simpa [← Int.sub_one_lt_iff, ← WithZero.log_one] using
    WithZero.lt_log_of_exp_lt (Valued.toNormedField.one_lt_norm_iff.1 hnorm_gt)

lemma absNorm_le_max_inv {v : FinitePlace K} {z : K} (hz : z ≠ 0) (hv : v z ≠ 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ max 1 (v z) * max 1 (v z⁻¹) := by
  rcases lt_trichotomy (v z) 1 with hlt | heq | hgt
  · have hv0 : 0 < v z := FinitePlace.pos_iff.mpr hz
    have hinv : 1 < v z⁻¹ := by
      rw [map_inv₀]
      exact one_lt_inv₀ hv0 |>.mpr hlt
    have hle := absNorm_le_of_one_lt_finitePlace (inv_ne_zero hz) hinv
    calc
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v z⁻¹ := hle
      _ ≤ max 1 (v z⁻¹) := le_max_right _ _
      _ ≤ max 1 (v z) * max 1 (v z⁻¹) :=
        le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · exact (hv heq).elim
  · have hle := absNorm_le_of_one_lt_finitePlace hz hgt
    calc
      (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ v z := hle
      _ ≤ max 1 (v z) := le_max_right _ _
      _ ≤ max 1 (v z) * max 1 (v z⁻¹) :=
        le_mul_of_one_le_right (by positivity) (le_max_left _ _)

lemma finprod_max_one_le_exp {z : K} :
    ∏ᶠ v : FinitePlace K, max 1 (v z) ≤ Real.exp ((Module.finrank ℚ K : ℝ) * elemHeight z) := by
  rw [exp_finrank_mul_elemHeight, relativeLogHeight_pair_one]
  refine le_mul_of_one_le_left (finprod_nonneg fun v => by positivity) ?_
  exact one_le_prod_of_one_le Finset.univ _ fun w _ => one_le_pow₀ (le_max_left _ _)

lemma sum_log_absNorm_le {R : ℕ} (S : Finset (FinitePlace K)) (a : Fin R → Kˣ)
    (hS : ∀ v ∈ S, ∃ i : Fin R, v (a i : K) ≠ 1)
    {H : ℝ} (hH : ∀ i : Fin R, elemHeight (a i : K) ≤ H) :
    ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      2 * (R : ℝ) * (Module.finrank ℚ K : ℝ) * H := by
  have hlog_le : ∀ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      ∑ i : Fin R, (Real.log (max 1 (v (a i : K))) + Real.log (max 1 (v ((a i : K)⁻¹)))) := by
    intro v hv
    obtain ⟨i, hi⟩ := hS v hv
    have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos
    have hle1 : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        Real.log (max 1 (v (a i : K))) + Real.log (max 1 (v ((a i : K)⁻¹))) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log hN_pos (absNorm_le_max_inv (a i).ne_zero hi)
    refine hle1.trans (Finset.single_le_sum
      (f := fun j : Fin R => Real.log (max 1 (v (a j : K))) + Real.log (max 1 (v ((a j : K)⁻¹))))
      (fun j _ => add_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg (le_max_left _ _)))
      (Finset.mem_univ i))
  calc
    ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
      ≤ ∑ v ∈ S, ∑ i : Fin R,
          (Real.log (max 1 (v (a i : K))) + Real.log (max 1 (v ((a i : K)⁻¹)))) :=
        Finset.sum_le_sum hlog_le
    _ = ∑ i : Fin R, ((∑ v ∈ S, Real.log (max 1 (v (a i : K)))) +
          ∑ v ∈ S, Real.log (max 1 (v ((a i : K)⁻¹)))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    _ ≤ ∑ i : Fin R, ((Module.finrank ℚ K : ℝ) * elemHeight (a i : K) +
          (Module.finrank ℚ K : ℝ) * elemHeight ((a i : K)⁻¹)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [← Real.log_prod fun v _ => by positivity]
          calc
            Real.log (∏ v ∈ S, max 1 (v (a i : K)))
              ≤ Real.log (Real.exp ((Module.finrank ℚ K : ℝ) * elemHeight (a i : K))) :=
                Real.log_le_log (Finset.prod_pos fun v _ => by positivity)
                  ((finset_prod_le_finprod_of_one_le S _ (hasFiniteMulSupport_max_one _)
                    fun v => le_max_left _ _).trans finprod_max_one_le_exp)
            _ = (Module.finrank ℚ K : ℝ) * elemHeight (a i : K) := Real.log_exp _
        · rw [← Real.log_prod fun v _ => by positivity]
          calc
            Real.log (∏ v ∈ S, max 1 (v ((a i : K)⁻¹)))
              ≤ Real.log (Real.exp ((Module.finrank ℚ K : ℝ) * elemHeight ((a i : K)⁻¹))) :=
                Real.log_le_log (Finset.prod_pos fun v _ => by positivity)
                  ((finset_prod_le_finprod_of_one_le S _ (hasFiniteMulSupport_max_one _)
                    fun v => le_max_left _ _).trans finprod_max_one_le_exp)
            _ = (Module.finrank ℚ K : ℝ) * elemHeight ((a i : K)⁻¹) := Real.log_exp _
    _ ≤ ∑ _i : Fin R, (2 * (Module.finrank ℚ K : ℝ) * H) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [elemHeight_inv (a i).ne_zero]
        have hHi := hH i
        have hd : 0 ≤ (Module.finrank ℚ K : ℝ) := (finrank_pos K).le
        nlinarith
    _ = 2 * (R : ℝ) * (Module.finrank ℚ K : ℝ) * H := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

lemma discr_log_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
  apply Real.log_nonneg
  have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
  exact_mod_cast h1

lemma sum_log_absNorm_nonneg (T : Finset (FinitePlace K)) :
    0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
  refine Finset.sum_nonneg fun v _ => Real.log_nonneg ?_
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le

end HeightAPI

/-! ### Part 3: Base Case (`r = 2`) and Inductive Step (`r ≥ 3`) -/

section SUnitMain

open Classical

variable {K : Type} [Field K] [NumberField K]

/-- **Base Case (`r = 2`)** of the Effective $S$-Unit Equation Theorem:
Every solution `a 0 * x 0 + a 1 * x 1 = 0` over `K` satisfies `affineHeight x ≤ 2 * H`. -/
theorem effective_sUnit_r2
    (a x : Fin 2 → Kˣ)
    (hsum : ∑ i : Fin 2, (a i : K) * (x i : K) = 0)
    {H : ℝ} (hH : ∀ i : Fin 2, elemHeight (a i : K) ≤ H) :
    affineHeight (fun i : Fin 2 => (x i : K)) ≤ 2 * H := by
  have hsum' : (a 0 : K) * (x 0 : K) + (a 1 : K) * (x 1 : K) = 0 := by
    simpa [Fin.sum_univ_two] using hsum
  have hratio : (x 1 : K) / (x 0 : K) = -((a 0 : K) * (a 1 : K)⁻¹) := by
    field_simp [(x 0).ne_zero, (a 1).ne_zero]
    linear_combination hsum'
  have hvec : (fun i : Fin 2 => (x i : K)) = ![((x 0 : K)), ((x 1 : K))] := by
    ext i
    fin_cases i <;> rfl
  rw [hvec, affineHeight_pair_eq_elemHeight_div (x 0).ne_zero, hratio, elemHeight_neg]
  calc
    elemHeight ((a 0 : K) * (a 1 : K)⁻¹)
      ≤ elemHeight (a 0 : K) + elemHeight ((a 1 : K)⁻¹) := elemHeight_mul_le _ _
    _ = elemHeight (a 0 : K) + elemHeight (a 1 : K) := by rw [elemHeight_inv (a 1).ne_zero]
    _ ≤ H + H := add_le_add (hH 0) (hH 1)
    _ = 2 * H := by ring

private lemma formHeight_last_le {m : ℕ} (a : Fin (m + 1) → Kˣ) {H : ℝ}
    (hH : ∀ i : Fin (m + 1), elemHeight (a i : K) ≤ H) :
    formHeight (fun k : Fin m => -(a k.castSucc : K)) ≤ (m : ℝ) * H := by
  unfold formHeight affineHeight
  have hd : 0 < (Module.finrank ℚ K : ℝ) := finrank_pos K
  let g : Fin (m + 1) → K := Fin.cons 1 (fun k : Fin m => -(a k.castSucc : K))
  have hg0 : g ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
  have hsum_le : (∑ k : Fin m, elemHeight (a k.castSucc : K)) ≤ (m : ℝ) * H := by
    calc
      ∑ k : Fin m, elemHeight (a k.castSucc : K)
        ≤ ∑ _k : Fin m, H := Finset.sum_le_sum fun k _ => hH k.castSucc
      _ = (m : ℝ) * H := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans ?_ hsum_le
  simp only [elemHeight_def, affineHeight]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [← Real.log_prod fun k _ =>
    (relativeLogHeight_pos (pair_ne_zero_left 1 (a k.castSucc : K) one_ne_zero)).ne']
  apply Real.log_le_log (relativeLogHeight_pos hg0)
  unfold relativeLogHeight
  simp_rw [infiniteNorm_pair_one, finiteNorm_pair_one]
  have hswap :
      ∏ k : Fin m, ((∏ w : InfinitePlace K, max 1 (w (a k.castSucc : K)) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, max 1 (v (a k.castSucc : K))) =
      (∏ w : InfinitePlace K, (∏ k : Fin m, max 1 (w (a k.castSucc : K))) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, ∏ k : Fin m, max 1 (v (a k.castSucc : K)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Finset.prod_pow]
    · exact finprod_prod_comm (fun (k : Fin m) (v : FinitePlace K) => max 1 (v (a k.castSucc : K)))
        fun k => hasFiniteMulSupport_max_one _
  rw [hswap]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => finiteNorm_nonneg (Nat.succ_pos m) v g) ?_
  · refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNorm_nonneg (Nat.succ_pos m) w g) _)
      fun w _ => ?_
    refine pow_le_pow_left₀ (infiniteNorm_nonneg (Nat.succ_pos m) w g) ?_ _
    refine infiniteNorm_le (Nat.succ_pos m) w g fun j => ?_
    refine Fin.cases ?_ ?_ j
    · simp only [g, Fin.cons_zero, map_one]
      exact one_le_prod_of_one_le Finset.univ _ fun k _ => le_max_left _ _
    · intro k
      simp only [g, Fin.cons_succ]
      have hneg : w (-(a k.castSucc : K)) = w (a k.castSucc : K) := w.1.map_neg _
      rw [hneg]
      exact (le_max_right 1 (w (a k.castSucc : K))).trans
        (single_le_prod_of_one_le Finset.univ (fun k' => max 1 (w (a k'.castSucc : K)))
          (fun k' _ => le_max_left 1 (w (a k'.castSucc : K))) (Finset.mem_univ k))
  · refine finprod_le_finprod₀ (hasFiniteMulSupport_finiteNorm (Nat.succ_pos m) hg0)
      (fun (v : FinitePlace K) => finiteNorm_nonneg (Nat.succ_pos m) v g)
      (finset_hasFiniteMulSupport_prod Finset.univ
        (fun (k : Fin m) (v : FinitePlace K) => max 1 (v (a k.castSucc : K)))
        fun k _ => hasFiniteMulSupport_max_one _) fun (v : FinitePlace K) => ?_
    refine finiteNorm_le (Nat.succ_pos m) v g fun j => ?_
    refine Fin.cases ?_ ?_ j
    · simp only [g, Fin.cons_zero, map_one]
      exact one_le_prod_of_one_le Finset.univ _ fun k _ => le_max_left _ _
    · intro k
      simp only [g, Fin.cons_succ, map_neg_eq_map]
      exact (le_max_right 1 (v (a k.castSucc : K))).trans
        (single_le_prod_of_one_le Finset.univ (fun k' => max 1 (v (a k'.castSucc : K)))
          (fun k' _ => le_max_left 1 (v (a k'.castSucc : K))) (Finset.mem_univ k))
  · exact Finset.prod_nonneg fun w _ => pow_nonneg (Finset.prod_nonneg fun k _ => by positivity) _

private lemma formHeight_castSucc_eq {m : ℕ} (a : Fin (m + 1) → Kˣ) (i : Fin m) :
    formHeight (Pi.single i (a i.castSucc : K)) = elemHeight (a i.castSucc : K) := by
  unfold formHeight
  rw [elemHeight_def]
  unfold affineHeight
  congr 2
  unfold relativeLogHeight
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    apply le_antisymm
    · refine infiniteNorm_le (Nat.succ_pos m) w _ fun j => ?_
      refine Fin.cases ?_ ?_ j
      · simpa using le_infiniteNorm w ![1, (a i.castSucc : K)] 0
      · intro k
        simp only [Fin.cons_succ]
        by_cases hki : k = i
        · subst hki
          simpa using le_infiniteNorm w ![1, (a k.castSucc : K)] 1
        · simp only [Pi.single_eq_of_ne hki, map_zero]
          exact infiniteNorm_nonneg (by decide) w _
    · refine infiniteNorm_le (by decide) w _ fun j => ?_
      fin_cases j
      · simpa using le_infiniteNorm w (Fin.cons 1 (Pi.single i (a i.castSucc : K))) 0
      · simpa using le_infiniteNorm w (Fin.cons 1 (Pi.single i (a i.castSucc : K))) i.succ
  · refine finprod_congr fun v => ?_
    apply le_antisymm
    · refine finiteNorm_le (Nat.succ_pos m) v _ fun j => ?_
      refine Fin.cases ?_ ?_ j
      · simpa using le_finiteNorm v ![1, (a i.castSucc : K)] 0
      · intro k
        simp only [Fin.cons_succ]
        by_cases hki : k = i
        · subst hki
          simpa using le_finiteNorm v ![1, (a k.castSucc : K)] 1
        · simp only [Pi.single_eq_of_ne hki, map_zero]
          exact finiteNorm_nonneg (by decide) v _
    · refine finiteNorm_le (by decide) v _ fun j => ?_
      fin_cases j
      · simpa using le_finiteNorm v (Fin.cons 1 (Pi.single i (a i.castSucc : K))) 0
      · simpa using le_finiteNorm v (Fin.cons 1 (Pi.single i (a i.castSucc : K))) i.succ

omit [NumberField K] in
private lemma sUnit_linearIndependent_succAbove {m : ℕ} (hm : 0 < m) (a : Fin (m + 1) → Kˣ)
    (j₀ : Fin (m + 1)) :
    LinearIndependent K fun i : Fin m =>
      (Fin.lastCases (motive := fun _ => Fin m → K) (fun k => -(a k.castSucc : K))
        (fun i => Pi.single i (a i.castSucc : K))) (j₀.succAbove i) := by
  let L : Fin (m + 1) → Fin m → K :=
    Fin.lastCases (motive := fun _ => Fin m → K) (fun k => -(a k.castSucc : K))
      (fun i => Pi.single i (a i.castSucc : K))
  change LinearIndependent K fun i : Fin m => L (j₀.succAbove i)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine Fin.lastCases (motive := fun j => ∀ c : Fin m → K,
      ∑ i : Fin m, c i • L (j.succAbove i) = 0 → ∀ i, c i = 0) ?_ ?_ j₀ c hc
  · intro c hc i
    have hcoord := congr_fun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    have heq : ∑ k : Fin m, c k * L ((Fin.last m).succAbove k) i = c i * (a i.castSucc : K) := by
      rw [Finset.sum_eq_single i]
      · simp [L]
      · intro k _ hki
        have : L (k.castSucc) i = 0 := by simp [L, Pi.single_eq_of_ne hki.symm]
        simp [Fin.succAbove_last, this]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [heq] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_right (a i.castSucc).ne_zero
  · intro i₀ c hc
    let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
    have hi_last_eq : i₀.castSucc.succAbove i_last = Fin.last m := by
      have hle : i₀.castSucc ≤ i_last.castSucc := by
        change (i₀ : ℕ) ≤ m - 1
        omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      ext
      simp [i_last]
      omega
    have hcoord₀ := congr_fun hc i₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord₀
    have hsum_i₀ : ∑ i : Fin m, c i * L (i₀.castSucc.succAbove i) i₀ =
        c i_last * (-(a i₀.castSucc : K)) := by
      rw [Finset.sum_eq_single i_last]
      · simp [L, hi_last_eq]
      · intro i _ hii_last
        have hne_last : i₀.castSucc.succAbove i ≠ Fin.last m := by
          intro h
          apply hii_last
          exact Fin.succAbove_right_injective (h.trans hi_last_eq.symm)
        have hne_i₀ : i₀.castSucc.succAbove i ≠ i₀.castSucc := Fin.succAbove_ne _ _
        obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hne_last
        have hki₀ : k ≠ i₀ := by
          intro hk_eq
          apply hne_i₀
          rw [← hk, hk_eq]
        have hL0 : L (i₀.castSucc.succAbove i) i₀ = 0 := by
          rw [← hk]
          simp [L, Pi.single_eq_of_ne hki₀.symm]
        simp [hL0]
      · intro hi
        exact (hi (Finset.mem_univ i_last)).elim
    rw [hsum_i₀] at hcoord₀
    have hci_last : c i_last = 0 :=
      (mul_eq_zero.mp hcoord₀).resolve_right (neg_ne_zero.mpr (a i₀.castSucc).ne_zero)
    intro i
    by_cases hii : i = i_last
    · subst hii; exact hci_last
    · have hne_last : i₀.castSucc.succAbove i ≠ Fin.last m := by
        intro h
        apply hii
        exact Fin.succAbove_right_injective (h.trans hi_last_eq.symm)
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hne_last
      have hcoord_k := congr_fun hc k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord_k
      have hsum_k : ∑ i' : Fin m, c i' * L (i₀.castSucc.succAbove i') k =
          c i * (a k.castSucc : K) := by
        rw [Finset.sum_eq_single i]
        · rw [← hk]; simp [L]
        · intro i' _ hi'
          by_cases hi'_last : i' = i_last
          · subst hi'_last; simp [hci_last]
          · have hne'_last : i₀.castSucc.succAbove i' ≠ Fin.last m := by
              intro h
              apply hi'_last
              exact Fin.succAbove_right_injective (h.trans hi_last_eq.symm)
            obtain ⟨k', hk'⟩ := Fin.exists_castSucc_eq.mpr hne'_last
            have hk'k : k' ≠ k := by
              intro hkk
              apply hi'
              apply Fin.succAbove_right_injective
              rw [← hk, ← hk', hkk]
            rw [← hk']
            simp [L, Pi.single_eq_of_ne hk'k.symm]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [hsum_k] at hcoord_k
      exact (mul_eq_zero.mp hcoord_k).resolve_right (a k.castSucc).ne_zero

private lemma sUnit_leftHandSide_le {m : ℕ} (hm : 0 < m)
    (a x : Fin (m + 1) → Kˣ)
    (hsum : ∑ i : Fin (m + 1), (a i : K) * (x i : K) = 0)
    (T' : Finset (FinitePlace K))
    (hT'x : ∀ v : FinitePlace K, v ∉ T' → ∀ i : Fin (m + 1), v (x i : K) = 1)
    (hT'a : ∀ v : FinitePlace K, v ∉ T' → ∀ i : Fin (m + 1), v (a i : K) = 1)
    {H : ℝ} (hH : ∀ i : Fin (m + 1), elemHeight (a i : K) ≤ H)
    (jI : InfinitePlace K → Fin (m + 1))
    (hjI : ∀ (w : InfinitePlace K) (j : Fin (m + 1)),
      w ((a j : K) * (x j : K)) ≤ w ((a (jI w) : K) * (x (jI w) : K)))
    (jF : FinitePlace K → Fin (m + 1))
    (hjF : ∀ v ∈ T', ∀ (j : Fin (m + 1)),
      v ((a j : K) * (x j : K)) ≤ v ((a (jF v) : K) * (x (jF v) : K))) :
    let L : Fin (m + 1) → Fin m → K :=
      Fin.lastCases (motive := fun _ => Fin m → K) (fun k => -(a k.castSucc : K))
        (fun i => Pi.single i (a i.castSucc : K))
    let u : Fin m → K := fun i => (x i.castSucc : K)
    leftHandSide L T' (fun w => (jI w).succAbove) (fun v => (jF v).succAbove) u ≤
      Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * H -
        ((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * affineHeight u) := by
  intro L u
  have hu0 : u ≠ 0 := by
    intro h
    exact (x (⟨0, hm⟩ : Fin m).castSucc).ne_zero (congr_fun h ⟨0, hm⟩)
  have hdot : ∀ j : Fin (m + 1), L j ⬝ᵥ u = (a j : K) * (x j : K) := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [L, Fin.lastCases_last, dotProduct, u]
      have hsum' := hsum
      rw [Fin.sum_univ_castSucc] at hsum'
      calc
        ∑ i : Fin m, -(a i.castSucc : K) * (x i.castSucc : K)
          = -∑ i : Fin m, (a i.castSucc : K) * (x i.castSucc : K) := by
            simp [Finset.sum_neg_distrib]
        _ = (a (Fin.last m) : K) * (x (Fin.last m) : K) := by
            linear_combination -hsum'
    · intro i
      simp only [L, Fin.lastCases_castSucc, dotProduct, u]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
  have hax_ne : ∀ j : Fin (m + 1), (a j : K) * (x j : K) ≠ 0 := fun j =>
    mul_ne_zero (a j).ne_zero (x j).ne_zero
  -- Bounds at infinite places
  have hinf_place : ∀ w : InfinitePlace K,
      (∏ i : Fin m, (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u) ^ w.mult) ≤
        ((∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult *
          (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult) /
        (infiniteNorm w u ^ w.mult) ^ (m + 1) := by
    intro w
    let Mw : ℝ := ∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))
    have hMw_pos : 0 < Mw := Finset.prod_pos fun j _ => by positivity
    have hnorm_pos : 0 < infiniteNorm w u := infiniteNorm_pos w hu0
    have hjw_pos : 0 < w ((a (jI w) : K) * (x (jI w) : K)) :=
      InfinitePlace.pos_iff.mpr (hax_ne (jI w))
    have hnorm_le : infiniteNorm w u ≤ Mw * w ((a (jI w) : K) * (x (jI w) : K)) := by
      refine infiniteNorm_le hm w u fun k => ?_
      have h1 : w ((a k.castSucc : K)⁻¹) ≤ Mw :=
        (le_max_right 1 _).trans
          (single_le_prod_of_one_le Finset.univ (fun j => max 1 (w ((a j : K)⁻¹)))
            (fun j _ => le_max_left 1 (w ((a j : K)⁻¹))) (Finset.mem_univ k.castSucc))
      have h2 : w ((a k.castSucc : K) * (x k.castSucc : K)) ≤ w ((a (jI w) : K) * (x (jI w) : K)) :=
        hjI w k.castSucc
      calc
        w (u k) = w ((a k.castSucc : K)⁻¹ * ((a k.castSucc : K) * (x k.castSucc : K))) := by
          simp [u]
        _ = w ((a k.castSucc : K)⁻¹) * w ((a k.castSucc : K) * (x k.castSucc : K)) := map_mul w _ _
        _ ≤ Mw * w ((a (jI w) : K) * (x (jI w) : K)) :=
          mul_le_mul h1 h2 (apply_nonneg w _) hMw_pos.le
    have hprod_num :
        (∏ i : Fin m, w (L ((jI w).succAbove i) ⬝ᵥ u)) * w ((a (jI w) : K) * (x (jI w) : K)) =
          ∏ j : Fin (m + 1), w ((a j : K) * (x j : K)) := by
      simp_rw [hdot]
      rw [mul_comm, ← Fin.prod_univ_succAbove (fun j => w ((a j : K) * (x j : K))) (jI w)]
    have hstep :
        ∏ i : Fin m, (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u) ≤
          (Mw * ∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) / infiniteNorm w u ^ (m + 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [div_le_div_iff₀ (pow_pos hnorm_pos m) (pow_pos hnorm_pos (m + 1))]
      have hmul_num :
          (∏ i : Fin m, w (L ((jI w).succAbove i) ⬝ᵥ u)) * infiniteNorm w u ^ (m + 1) ≤
            (∏ i : Fin m, w (L ((jI w).succAbove i) ⬝ᵥ u)) *
              (Mw * w ((a (jI w) : K) * (x (jI w) : K))) * infiniteNorm w u ^ m := by
        have hp : infiniteNorm w u ^ (m + 1) = infiniteNorm w u * infiniteNorm w u ^ m := by ring
        rw [hp]
        calc
          (∏ i : Fin m, w (L ((jI w).succAbove i) ⬝ᵥ u)) * (infiniteNorm w u * infiniteNorm w u ^ m)
            ≤ (∏ i : Fin m, w (L ((jI w).succAbove i) ⬝ᵥ u)) *
                ((Mw * w ((a (jI w) : K) * (x (jI w) : K))) * infiniteNorm w u ^ m) := by
              gcongr
          _ = _ := by ring
      refine hmul_num.trans_eq ?_
      calc
        (∏ i : Fin m, w (L ((jI w).succAbove i) ⬝ᵥ u)) *
            (Mw * w ((a (jI w) : K) * (x (jI w) : K))) * infiniteNorm w u ^ m
          = Mw * ((∏ i : Fin m, w (L ((jI w).succAbove i) ⬝ᵥ u)) *
              w ((a (jI w) : K) * (x (jI w) : K))) * infiniteNorm w u ^ m := by ring
        _ = Mw * (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) * infiniteNorm w u ^ m := by
            rw [hprod_num]
    calc
      ∏ i : Fin m, (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u) ^ w.mult
        = (∏ i : Fin m, (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u)) ^ w.mult := by
          rw [Finset.prod_pow]
      _ ≤ ((Mw * ∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) / infiniteNorm w u ^ (m + 1)) ^ w.mult := by
          refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => div_nonneg (apply_nonneg w _) hnorm_pos.le)
            hstep w.mult
      _ = (Mw ^ w.mult * (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult) /
            (infiniteNorm w u ^ w.mult) ^ (m + 1) := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (m + 1) w.mult]
  -- Bounds at finite places in T'
  have hfin_place : ∀ v ∈ T',
      (∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u) / finiteNorm v u) ≤
        ((∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) *
          (∏ j : Fin (m + 1), v ((a j : K) * (x j : K)))) /
        (finiteNorm v u) ^ (m + 1) := by
    intro v hv
    let Mv : ℝ := ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))
    have hMv_pos : 0 < Mv := Finset.prod_pos fun j _ => by positivity
    have hnorm_pos : 0 < finiteNorm v u := finiteNorm_pos v hu0
    have hnorm_le : finiteNorm v u ≤ Mv * v ((a (jF v) : K) * (x (jF v) : K)) := by
      refine finiteNorm_le hm v u fun k => ?_
      have h1 : v ((a k.castSucc : K)⁻¹) ≤ Mv :=
        (le_max_right 1 _).trans
          (single_le_prod_of_one_le Finset.univ (fun j => max 1 (v ((a j : K)⁻¹)))
            (fun j _ => le_max_left 1 (v ((a j : K)⁻¹))) (Finset.mem_univ k.castSucc))
      have h2 : v ((a k.castSucc : K) * (x k.castSucc : K)) ≤ v ((a (jF v) : K) * (x (jF v) : K)) :=
        hjF v hv k.castSucc
      calc
        v (u k) = v ((a k.castSucc : K)⁻¹ * ((a k.castSucc : K) * (x k.castSucc : K))) := by
          simp [u]
        _ = v ((a k.castSucc : K)⁻¹) * v ((a k.castSucc : K) * (x k.castSucc : K)) := map_mul v _ _
        _ ≤ Mv * v ((a (jF v) : K) * (x (jF v) : K)) :=
          mul_le_mul h1 h2 (apply_nonneg v _) hMv_pos.le
    have hprod_num :
        (∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u)) * v ((a (jF v) : K) * (x (jF v) : K)) =
          ∏ j : Fin (m + 1), v ((a j : K) * (x j : K)) := by
      simp_rw [hdot]
      rw [mul_comm, ← Fin.prod_univ_succAbove (fun j => v ((a j : K) * (x j : K))) (jF v)]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [div_le_div_iff₀ (pow_pos hnorm_pos m) (pow_pos hnorm_pos (m + 1))]
    have hmul_num :
        (∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u)) * finiteNorm v u ^ (m + 1) ≤
          (∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u)) *
            (Mv * v ((a (jF v) : K) * (x (jF v) : K))) * finiteNorm v u ^ m := by
      have hp : finiteNorm v u ^ (m + 1) = finiteNorm v u * finiteNorm v u ^ m := by ring
      rw [hp]
      calc
        (∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u)) * (finiteNorm v u * finiteNorm v u ^ m)
          ≤ (∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u)) *
              ((Mv * v ((a (jF v) : K) * (x (jF v) : K))) * finiteNorm v u ^ m) := by
            gcongr
        _ = _ := by ring
    refine hmul_num.trans_eq ?_
    calc
      (∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u)) *
          (Mv * v ((a (jF v) : K) * (x (jF v) : K))) * finiteNorm v u ^ m
        = Mv * ((∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u)) *
            v ((a (jF v) : K) * (x (jF v) : K))) * finiteNorm v u ^ m := by ring
      _ = Mv * (∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) * finiteNorm v u ^ m := by
          rw [hprod_num]
  -- Outside T', finite place ratio is 1
  have hfin_out : ∀ v : FinitePlace K, v ∉ T' →
      (∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) / (finiteNorm v u) ^ (m + 1) = 1 := by
    intro v hv
    have hnum : ∏ j : Fin (m + 1), v ((a j : K) * (x j : K)) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, hT'a v hv j, hT'x v hv j, mul_one]
    have hden : finiteNorm v u = 1 := by
      apply le_antisymm
      · exact finiteNorm_le hm v u fun i => (hT'x v hv i.castSucc).le
      · have h0 := le_finiteNorm v u ⟨0, hm⟩
        have hu0' : v (u ⟨0, hm⟩) = 1 := hT'x v hv (⟨0, hm⟩ : Fin m).castSucc
        linarith
    rw [hnum, hden, one_pow, div_one]
  have hsup_ax : (fun v : FinitePlace K => ∏ j : Fin (m + 1), v ((a j : K) * (x j : K))).HasFiniteMulSupport :=
    finset_hasFiniteMulSupport_prod Finset.univ (fun j (v : FinitePlace K) => v ((a j : K) * (x j : K)))
      fun j _ => FinitePlace.hasFiniteMulSupport (hax_ne j)
  have hsup_u : (fun v : FinitePlace K => (finiteNorm v u) ^ (m + 1)).HasFiniteMulSupport :=
    (hasFiniteMulSupport_finiteNorm hm hu0).pow (m + 1)
  have hT'_prod_eq :
      (∏ v ∈ T', ((∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) / (finiteNorm v u) ^ (m + 1))) =
        (∏ᶠ v : FinitePlace K, ∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) /
          (∏ᶠ v : FinitePlace K, finiteNorm v u) ^ (m + 1) := by
    have hsub : (fun v : FinitePlace K =>
        (∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) / (finiteNorm v u) ^ (m + 1)).mulSupport ⊆
        (T' : Set (FinitePlace K)) := by
      intro v hv
      simp only [Function.mem_mulSupport] at hv
      by_contra hnv
      exact hv (hfin_out v hnv)
    rw [← finprod_eq_prod_of_mulSupport_subset _ hsub]
    rw [finprod_div_distrib hsup_ax hsup_u, finprod_pow (hasFiniteMulSupport_finiteNorm hm hu0) (m + 1)]
  -- Combine infinite and finite products
  have hlhs :
      leftHandSide L T' (fun w => (jI w).succAbove) (fun v => (jF v).succAbove) u ≤
        ((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
          ∏ v ∈ T', ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) *
        (((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult) *
          ∏ᶠ v : FinitePlace K, ∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) /
          relativeLogHeight u ^ (m + 1)) := by
    unfold leftHandSide
    have h1 :
        (∏ w : InfinitePlace K, ∏ i : Fin m, (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u) ^ w.mult) ≤
          ((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
            (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult)) /
          (∏ w : InfinitePlace K, infiniteNorm w u ^ w.mult) ^ (m + 1) := by
      calc
        ∏ w : InfinitePlace K, ∏ i : Fin m, (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u) ^ w.mult
          ≤ ∏ w : InfinitePlace K,
              (((∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult *
                (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult) /
                (infiniteNorm w u ^ w.mult) ^ (m + 1)) :=
            Finset.prod_le_prod₀ (fun w _ => Finset.prod_nonneg fun i _ =>
              pow_nonneg (div_nonneg (apply_nonneg w _) (infiniteNorm_nonneg hm w u)) _)
              fun w _ => hinf_place w
        _ = _ := by
            rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
    have h2 :
        (∏ v ∈ T', ∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u) / finiteNorm v u) ≤
          (∏ v ∈ T', ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) *
            (∏ v ∈ T', ((∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) / (finiteNorm v u) ^ (m + 1))) := by
      calc
        ∏ v ∈ T', ∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u) / finiteNorm v u
          ≤ ∏ v ∈ T',
              (((∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) *
                (∏ j : Fin (m + 1), v ((a j : K) * (x j : K)))) /
                (finiteNorm v u) ^ (m + 1)) :=
            Finset.prod_le_prod₀ (fun v _ => Finset.prod_nonneg fun i _ =>
              div_nonneg (apply_nonneg v _) (finiteNorm_nonneg hm v u)) hfin_place
        _ = _ := by
            simp_rw [mul_div_assoc]
            rw [Finset.prod_mul_distrib]
    have hnonneg1 : 0 ≤ ∏ w : InfinitePlace K, ∏ i : Fin m,
        (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u) ^ w.mult :=
      Finset.prod_nonneg fun w _ => Finset.prod_nonneg fun i _ =>
        pow_nonneg (div_nonneg (apply_nonneg w _) (infiniteNorm_nonneg hm w u)) _
    have hnonneg2 : 0 ≤ ∏ v ∈ T', ∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u) / finiteNorm v u :=
      Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun i _ =>
        div_nonneg (apply_nonneg v _) (finiteNorm_nonneg hm v u)
    have hnonneg3 : 0 ≤ ((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
        (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult)) /
        (∏ w : InfinitePlace K, infiniteNorm w u ^ w.mult) ^ (m + 1) := by
      apply div_nonneg (mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (Finset.prod_nonneg fun j _ => by positivity) _)
        (Finset.prod_nonneg fun w _ => pow_nonneg (Finset.prod_nonneg fun j _ => apply_nonneg w _) _))
      exact pow_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNorm_nonneg hm w u) _) _
    calc
      (∏ w : InfinitePlace K, ∏ i : Fin m, (w (L ((jI w).succAbove i) ⬝ᵥ u) / infiniteNorm w u) ^ w.mult) *
          ∏ v ∈ T', ∏ i : Fin m, v (L ((jF v).succAbove i) ⬝ᵥ u) / finiteNorm v u
        ≤ (((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
              (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult)) /
            (∏ w : InfinitePlace K, infiniteNorm w u ^ w.mult) ^ (m + 1)) *
          ((∏ v ∈ T', ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) *
            (∏ v ∈ T', ((∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) / (finiteNorm v u) ^ (m + 1)))) :=
          mul_le_mul h1 h2 hnonneg2 hnonneg3
      _ = ((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
            ∏ v ∈ T', ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) *
          (((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult) *
            ∏ᶠ v : FinitePlace K, ∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) /
            relativeLogHeight u ^ (m + 1)) := by
          rw [hT'_prod_eq]
          unfold relativeLogHeight
          rw [mul_pow]
          ring
  -- Product formula cancels the numerator to 1
  have hprod_one :
      (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, ∏ j : Fin (m + 1), v ((a j : K) * (x j : K)) = 1 := by
    have hinf_comm :
        (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult) =
          ∏ j : Fin (m + 1), ∏ w : InfinitePlace K, w ((a j : K) * (x j : K)) ^ w.mult := by
      calc
        ∏ w : InfinitePlace K, (∏ j : Fin (m + 1), w ((a j : K) * (x j : K))) ^ w.mult
          = ∏ w : InfinitePlace K, ∏ j : Fin (m + 1), w ((a j : K) * (x j : K)) ^ w.mult :=
              Finset.prod_congr rfl fun w _ => (Finset.prod_pow _ _ _).symm
        _ = ∏ j : Fin (m + 1), ∏ w : InfinitePlace K, w ((a j : K) * (x j : K)) ^ w.mult :=
              Finset.prod_comm
    have hfin_comm :
        (∏ᶠ v : FinitePlace K, ∏ j : Fin (m + 1), v ((a j : K) * (x j : K))) =
          ∏ j : Fin (m + 1), ∏ᶠ (v : FinitePlace K), v ((a j : K) * (x j : K)) :=
      (finprod_prod_comm (fun j (v : FinitePlace K) => v ((a j : K) * (x j : K)))
        fun j => FinitePlace.hasFiniteMulSupport (hax_ne j)).symm
    rw [hinf_comm, hfin_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => NumberField.prod_abs_eq_one (hax_ne j)
  -- Bound the prefactor by exp ((m+1) * d * H)
  have hpref_le :
      (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
        ∏ v ∈ T', ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹)) ≤
        Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * H) := by
    have hsupM : (fun v : FinitePlace K => ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))).HasFiniteMulSupport :=
      finset_hasFiniteMulSupport_prod Finset.univ (fun j (v : FinitePlace K) => max 1 (v ((a j : K)⁻¹)))
        fun j _ => hasFiniteMulSupport_max_one _
    have h1M : ∀ v : FinitePlace K, 1 ≤ ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹)) := fun v =>
      one_le_prod_of_one_le Finset.univ _ fun j _ => le_max_left _ _
    have hfin_M := finset_prod_le_finprod_of_one_le T' _ hsupM h1M
    have hinf_nn : 0 ≤ ∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult :=
      Finset.prod_nonneg fun w _ => pow_nonneg (Finset.prod_nonneg fun j _ => by positivity) _
    calc
      (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
          ∏ v ∈ T', ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))
        ≤ (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
            ∏ᶠ v : FinitePlace K, ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹)) :=
          mul_le_mul_of_nonneg_left hfin_M hinf_nn
      _ = ∏ j : Fin (m + 1), relativeLogHeight ![1, (a j : K)⁻¹] := by
          have hinf_comm :
              (∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) =
                ∏ j : Fin (m + 1), ∏ w : InfinitePlace K, max 1 (w ((a j : K)⁻¹)) ^ w.mult := by
            calc
              ∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult
                = ∏ w : InfinitePlace K, ∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹)) ^ w.mult :=
                    Finset.prod_congr rfl fun w _ => (Finset.prod_pow _ _ _).symm
              _ = ∏ j : Fin (m + 1), ∏ w : InfinitePlace K, max 1 (w ((a j : K)⁻¹)) ^ w.mult :=
                    Finset.prod_comm
          have hfin_comm :
              (∏ᶠ v : FinitePlace K, ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) =
                ∏ j : Fin (m + 1), ∏ᶠ (v : FinitePlace K), max 1 (v ((a j : K)⁻¹)) :=
            (finprod_prod_comm (fun j (v : FinitePlace K) => max 1 (v ((a j : K)⁻¹)))
              fun j => hasFiniteMulSupport_max_one _).symm
          rw [hinf_comm, hfin_comm, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => (relativeLogHeight_pair_one _).symm
      _ = ∏ j : Fin (m + 1), Real.exp ((Module.finrank ℚ K : ℝ) * elemHeight ((a j : K)⁻¹)) := by
          refine Finset.prod_congr rfl fun j _ => (exp_finrank_mul_elemHeight _).symm
      _ ≤ ∏ _j : Fin (m + 1), Real.exp ((Module.finrank ℚ K : ℝ) * H) := by
          refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
          rw [Real.exp_le_exp, elemHeight_inv (a j).ne_zero]
          exact mul_le_mul_of_nonneg_left (hH j) (finrank_pos K).le
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * H) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  -- Rewrite denominator as exp ((m+1) * d * affineHeight u)
  have hden_eq :
      relativeLogHeight u ^ (m + 1) =
        Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * affineHeight u) := by
    have hu_pos : 0 < relativeLogHeight u := relativeLogHeight_pos hu0
    have hd_ne : (Module.finrank ℚ K : ℝ) ≠ 0 := (finrank_pos K).ne'
    have hlog : (Module.finrank ℚ K : ℝ) * affineHeight u = Real.log (relativeLogHeight u) := by
      unfold affineHeight
      rw [mul_div_cancel₀ _ hd_ne]
    rw [mul_assoc, Real.exp_nat_mul, hlog, Real.exp_log hu_pos]
  rw [hprod_one, hden_eq] at hlhs
  refine hlhs.trans ?_
  calc
    ((∏ w : InfinitePlace K, (∏ j : Fin (m + 1), max 1 (w ((a j : K)⁻¹))) ^ w.mult) *
        ∏ v ∈ T', ∏ j : Fin (m + 1), max 1 (v ((a j : K)⁻¹))) *
        (1 / Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * affineHeight u))
      ≤ Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * H) *
          (1 / Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * affineHeight u)) :=
        mul_le_mul_of_nonneg_right hpref_le (by positivity)
    _ = Real.exp (((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * H -
          ((m + 1 : ℕ) : ℝ) * (Module.finrank ℚ K : ℝ) * affineHeight u) := by
        rw [mul_one_div, Real.exp_sub]

/-- Helper bounding `affineHeight x` from `affineHeight u` where `u i = x i.castSucc`. -/
private lemma affineHeight_le_of_u_bound {m : ℕ} (hm : 0 < m)
    (a x : Fin (m + 1) → Kˣ)
    (hsum : ∑ i : Fin (m + 1), (a i : K) * (x i : K) = 0)
    {H U : ℝ} (hH : ∀ i : Fin (m + 1), elemHeight (a i : K) ≤ H)
    (hU : affineHeight (fun i : Fin m => (x i.castSucc : K)) ≤ U) :
    affineHeight (fun i : Fin (m + 1) => (x i : K)) ≤
      2 * ((m + 1 : ℕ) : ℝ) * (H + U + Real.log 2) := by
  let u : Fin m → K := fun i => (x i.castSucc : K)
  let i₀ : Fin m := ⟨0, hm⟩
  have hcast : ∀ i : Fin m, elemHeight ((x i.castSucc : K) / (x i₀.castSucc : K)) ≤ U := fun i =>
    (elemHeight_div_le_affineHeight u i i₀ (x i₀.castSucc).ne_zero).trans hU
  have hlast_eq : (x (Fin.last m) : K) / (x i₀.castSucc : K) =
      -((a (Fin.last m) : K)⁻¹) * ∑ i : Fin m, (a i.castSucc : K) * ((x i.castSucc : K) / (x i₀.castSucc : K)) := by
    have hsum' := hsum
    rw [Fin.sum_univ_castSucc] at hsum'
    have hmul : ∑ i : Fin m, (a i.castSucc : K) * ((x i.castSucc : K) / (x i₀.castSucc : K)) =
        (∑ i : Fin m, (a i.castSucc : K) * (x i.castSucc : K)) / (x i₀.castSucc : K) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hmul]
    have ha_ne : (a (Fin.last m) : K) ≠ 0 := (a (Fin.last m)).ne_zero
    have hx_ne : (x i₀.castSucc : K) ≠ 0 := (x i₀.castSucc).ne_zero
    rw [div_eq_iff hx_ne]
    calc
      (x (Fin.last m) : K)
        = -((a (Fin.last m) : K)⁻¹) * (-((a (Fin.last m) : K) * (x (Fin.last m) : K))) := by
            rw [neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
      _ = -((a (Fin.last m) : K)⁻¹) * (∑ i : Fin m, (a i.castSucc : K) * (x i.castSucc : K)) := by
            rw [eq_neg_of_add_eq_zero_left hsum']
      _ = -((a (Fin.last m) : K)⁻¹) *
          ((∑ i : Fin m, (a i.castSucc : K) * (x i.castSucc : K)) / (x i₀.castSucc : K)) *
          (x i₀.castSucc : K) := by
            rw [mul_assoc, div_mul_cancel₀ _ hx_ne]
  have hlast_le : elemHeight ((x (Fin.last m) : K) / (x i₀.castSucc : K)) ≤
      H + (m : ℝ) * (H + U) + (m : ℝ) * Real.log 2 := by
    rw [hlast_eq, neg_mul, elemHeight_neg]
    calc
      elemHeight ((a (Fin.last m) : K)⁻¹ *
          ∑ i : Fin m, (a i.castSucc : K) * ((x i.castSucc : K) / (x i₀.castSucc : K)))
        ≤ elemHeight ((a (Fin.last m) : K)⁻¹) +
            elemHeight (∑ i : Fin m, (a i.castSucc : K) * ((x i.castSucc : K) / (x i₀.castSucc : K))) :=
          elemHeight_mul_le _ _
      _ ≤ H + ((∑ i : Fin m, elemHeight ((a i.castSucc : K) * ((x i.castSucc : K) / (x i₀.castSucc : K)))) +
            (m : ℝ) * Real.log 2) := by
          rw [elemHeight_inv (a (Fin.last m)).ne_zero]
          refine add_le_add (hH (Fin.last m)) ?_
          simpa [Finset.card_univ, Fintype.card_fin] using
            elemHeight_sum_le Finset.univ fun i : Fin m =>
              (a i.castSucc : K) * ((x i.castSucc : K) / (x i₀.castSucc : K))
      _ ≤ H + ((∑ _i : Fin m, (H + U)) + (m : ℝ) * Real.log 2) := by
          have hsum_elem :
              ∑ i : Fin m, elemHeight ((a i.castSucc : K) * ((x i.castSucc : K) / (x i₀.castSucc : K))) ≤
                ∑ _i : Fin m, (H + U) :=
            Finset.sum_le_sum fun i _ =>
              (elemHeight_mul_le _ _).trans (add_le_add (hH i.castSucc) (hcast i))
          linarith
      _ = H + (m : ℝ) * (H + U) + (m : ℝ) * Real.log 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  have hsum_all : affineHeight (fun i : Fin (m + 1) => (x i : K)) ≤
      ∑ i : Fin (m + 1), elemHeight ((x i : K) / (x i₀.castSucc : K)) :=
    affineHeight_le_sum_elemHeight (fun i => (x i : K)) i₀.castSucc (x i₀.castSucc).ne_zero
  rw [Fin.sum_univ_castSucc] at hsum_all
  have hsum_cast : (∑ i : Fin m, elemHeight ((x i.castSucc : K) / (x i₀.castSucc : K))) ≤ (m : ℝ) * U := by
    calc
      ∑ i : Fin m, elemHeight ((x i.castSucc : K) / (x i₀.castSucc : K))
        ≤ ∑ _i : Fin m, U := Finset.sum_le_sum fun i _ => hcast i
      _ = (m : ℝ) * U := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hU0 : 0 ≤ U := (affineHeight_nonneg fun h => (x i₀.castSucc).ne_zero (congr_fun h i₀)).trans hU
  have hH0 : 0 ≤ H := (elemHeight_nonneg _).trans (hH (Fin.last m))
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    affineHeight (fun i : Fin (m + 1) => (x i : K))
      ≤ (m : ℝ) * U + (H + (m : ℝ) * (H + U) + (m : ℝ) * Real.log 2) := by linarith
    _ = ((m : ℝ) + 1) * H + (2 * (m : ℝ)) * U + (m : ℝ) * Real.log 2 := by ring
    _ ≤ (2 * ((m + 1 : ℕ) : ℝ)) * H + (2 * ((m + 1 : ℕ) : ℝ)) * U +
          (2 * ((m + 1 : ℕ) : ℝ)) * Real.log 2 := by
        push_cast
        nlinarith
    _ = 2 * ((m + 1 : ℕ) : ℝ) * (H + U + Real.log 2) := by ring

/-- **The Effective $r$-Term $S$-Unit Equation Theorem over ALL Number Fields**:
Assuming `EffectiveSubspace.Statement`, for ALL `r ≥ 2`, ALL number fields `K`, ALL finite sets
of finite places `T`, ALL nonzero coefficients `a : Fin r → Kˣ`, and ALL non-degenerate `T`-unit
solutions `x : Fin r → Kˣ` to `∑ i : Fin r, a i * x i = 0`:
$$\mathrm{affineHeight}(x) \le \mathrm{sUnitHeightBound}(r, [K : \mathbb{Q}],
  \log |\mathrm{discr}(K)|, \sum_{v \in T} \log N(v), H).$$ -/
theorem effective_r_term_sUnit_height_bound
    (hSub : EffectiveSubspace.Statement)
    {r : ℕ} (hr : 2 ≤ r)
    {K : Type} [Field K] [NumberField K]
    (T : Finset (FinitePlace K))
    (a x : Fin r → Kˣ)
    (hsum : ∑ i : Fin r, (a i : K) * (x i : K) = 0)
    (hnd : ∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ →
      ∑ i ∈ I, (a i : K) * (x i : K) ≠ 0)
    (hT : ∀ v : FinitePlace K, v ∉ T → ∀ i : Fin r, v (x i : K) = 1)
    {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ i : Fin r, elemHeight (a i : K) ≤ H) :
    affineHeight (fun i : Fin r => (x i : K)) ≤
      sUnitHeightBound r (Module.finrank ℚ K) (Real.log |(NumberField.discr K : ℝ)|)
        (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) H := by
  induction r using Nat.strong_induction_on generalizing H with
  | ind r ih =>
    rcases Nat.lt_trichotomy r 2 with hlt2 | rfl | hgt2
    · omega
    · -- Base case r = 2
      simp only [sUnitHeightBound]
      exact effective_sUnit_r2 a x hsum hH
    · -- Inductive step r ≥ 3
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
      let R : ℕ := m + 3
      let n_dim : ℕ := m + 2
      have hm_pos : 0 < n_dim := by positivity
      have hn_ge2 : 2 ≤ n_dim := by omega
      let d : ℕ := Module.finrank ℚ K
      let logD : ℝ := Real.log |(NumberField.discr K : ℝ)|
      let sumLogN : ℝ := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
      have hlogD0 : 0 ≤ logD := discr_log_nonneg K
      have hsumLogN0 : 0 ≤ sumLogN := sum_log_absNorm_nonneg T
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      -- Define u and linear forms L
      let u : Fin n_dim → K := fun i => (x i.castSucc : K)
      have hu0 : u ≠ 0 := by
        intro h
        exact (x (0 : Fin n_dim).castSucc).ne_zero (congr_fun h ⟨0, hm_pos⟩)
      let L : Fin R → Fin n_dim → K :=
        Fin.lastCases (motive := fun _ => Fin n_dim → K) (fun k => -(a k.castSucc : K))
          (fun i => Pi.single i (a i.castSucc : K))
      -- Bound listHeight L ≤ R * H
      have hlistH : listHeight L ≤ (R : ℝ) * H := by
        unfold listHeight
        refine ciSup_le fun j => ?_
        refine Fin.lastCases ?_ ?_ j
        · simp only [L, Fin.lastCases_last]
          calc
            formHeight (fun k : Fin n_dim => -(a k.castSucc : K))
              ≤ (n_dim : ℝ) * H := formHeight_last_le a hH
            _ ≤ (R : ℝ) * H := by
                gcongr
                exact_mod_cast (by omega : n_dim ≤ R)
        · intro i
          simp only [L, Fin.lastCases_castSucc, formHeight_castSucc_eq]
          calc
            elemHeight (a i.castSucc : K) ≤ H := hH i.castSucc
            _ ≤ (R : ℝ) * H := le_mul_of_one_le_left hH0 (by norm_cast; omega)
      -- Enlarge T to T'
      let S_a : Finset (FinitePlace K) :=
        Finset.univ.biUnion fun i : Fin R => (FinitePlace.hasFiniteMulSupport (a i).ne_zero).toFinset
      let T' : Finset (FinitePlace K) := T ∪ S_a
      have hT'x : ∀ v : FinitePlace K, v ∉ T' → ∀ i : Fin R, v (x i : K) = 1 :=
        fun v hv i => hT v (fun h => hv (Finset.mem_union_left S_a h)) i
      have hT'a : ∀ v : FinitePlace K, v ∉ T' → ∀ i : Fin R, v (a i : K) = 1 := by
        intro v hv i
        by_contra hne
        apply hv
        refine Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
        exact (FinitePlace.hasFiniteMulSupport (a i).ne_zero).mem_toFinset.mpr hne
      have hSa_prop : ∀ v ∈ S_a, ∃ i : Fin R, v (a i : K) ≠ 1 := by
        intro v hv
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
        exact ⟨i, (FinitePlace.hasFiniteMulSupport (a i).ne_zero).mem_toFinset.mp hi⟩
      have hT'sum : ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
          sumLogN + 2 * (R : ℝ) * (d : ℝ) * H := by
        calc
          ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
            = (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) +
                ∑ v ∈ S_a \ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
              rw [show T' = T ∪ (S_a \ T) from (Finset.union_sdiff_self_eq_union).symm,
                Finset.sum_union disjoint_sdiff_self_right]
          _ ≤ sumLogN + ∑ v ∈ S_a, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
              have hsub : ∑ v ∈ S_a \ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
                  ∑ v ∈ S_a, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset ?_
                intro v _ _
                exact Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
              linarith
          _ ≤ sumLogN + 2 * (R : ℝ) * (d : ℝ) * H := by
              linarith [sum_log_absNorm_le S_a a hSa_prop hH]
      -- Define low-height threshold U₀
      let U₀ : ℝ := max (2 * (R : ℝ) * H)
        ((singleBound n_dim R d 1 : ℝ) *
          (1 + (R : ℝ) * H + logD + sumLogN + 2 * (R : ℝ) * (d : ℝ) * H))
      -- Case split on whether u satisfies both hypotheses of exists_hyperplane_of_singleBound
      by_cases h_hi :
          2 * (R : ℝ) * H ≤ affineHeight u ∧
          (singleBound n_dim R d 1 : ℝ) *
            (1 + listHeight L + logD + ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) <
              affineHeight u
      · -- High-height case: apply Subspace Theorem
        have hjI_ex : ∀ w : InfinitePlace K, ∃ j₀ : Fin R,
            ∀ j : Fin R, w ((a j : K) * (x j : K)) ≤ w ((a j₀ : K) * (x j₀ : K)) := by
          intro w
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
            (fun j : Fin R => w ((a j : K) * (x j : K))) Finset.univ_nonempty
          exact ⟨j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
        have hjF_ex : ∀ v : FinitePlace K, ∃ j₀ : Fin R,
            ∀ j : Fin R, v ((a j : K) * (x j : K)) ≤ v ((a j₀ : K) * (x j₀ : K)) := by
          intro v
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
            (fun j : Fin R => v ((a j : K) * (x j : K))) Finset.univ_nonempty
          exact ⟨j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
        choose jI hjI using hjI_ex
        choose jF hjF using hjF_ex
        let fI : InfinitePlace K → Fin n_dim → Fin R := fun w => (jI w).succAbove
        let fF : FinitePlace K → Fin n_dim → Fin R := fun v => (jF v).succAbove
        have hFrames : Frames L T' fI fF := by
          refine ⟨fun w => sUnit_linearIndependent_succAbove hm_pos a (jI w),
            fun v _ => sUnit_linearIndependent_succAbove hm_pos a (jF v)⟩
        have hlhs_raw := sUnit_leftHandSide_le hm_pos a x hsum T' hT'x hT'a hH jI hjI jF
          (fun v _ j => hjF v j)
        have hle : leftHandSide L T' fI fF u ≤
            Real.exp (-((n_dim : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight u) := by
          have hexp_le : (R : ℝ) * (d : ℝ) * H - (R : ℝ) * (d : ℝ) * affineHeight u ≤
              -((n_dim : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1)) * (d : ℝ) * affineHeight u := by
            have hd_nn : 0 ≤ (d : ℝ) := (finrank_pos K).le
            have hR_eq : (R : ℝ) = (n_dim : ℝ) + 1 := by
              dsimp [R, n_dim]; push_cast; ring
            have h2R : (R : ℝ) * H ≤ (1 / 2 : ℝ) * affineHeight u := by linarith [h_hi.1]
            calc
              (R : ℝ) * (d : ℝ) * H - (R : ℝ) * (d : ℝ) * affineHeight u
                = (d : ℝ) * ((R : ℝ) * H - (R : ℝ) * affineHeight u) := by ring
              _ ≤ (d : ℝ) * ((1 / 2 : ℝ) * affineHeight u - (R : ℝ) * affineHeight u) := by
                  gcongr
              _ = -((n_dim : ℝ) + 1 / (((1 : ℕ) : ℝ) + 1)) * (d : ℝ) * affineHeight u := by
                  rw [hR_eq]; norm_num; ring
          exact hlhs_raw.trans (Real.exp_le_exp.mpr hexp_le)
        obtain ⟨y, hy0, hydot, hyH⟩ := hSub n_dim R 1 K L T' fI fF hn_ge2 hFrames u hu0 hle h_hi.2
        -- Bound affineHeight y ≤ B_y
        let B_y : ℝ := (4 : ℝ) ^ n_dim * (R : ℝ) ^ 2 * (1 + (R : ℝ) * H)
        have hBy_nn : 0 ≤ B_y := by positivity
        have hyH_By : affineHeight y ≤ B_y := by
          calc
            affineHeight y ≤ 4 ^ n_dim * (n_dim + 1) ^ 2 * (1 + listHeight L) := hyH
            _ ≤ (4 : ℝ) ^ n_dim * (R : ℝ) ^ 2 * (1 + (R : ℝ) * H) := by
                have hR_eq : (n_dim : ℝ) + 1 = (R : ℝ) := by dsimp [R, n_dim]; push_cast; ring
                rw [hR_eq]
                gcongr
        -- Minimal nonempty vanishing subsum J ⊆ supp(y)
        let supp : Finset (Fin n_dim) := Finset.univ.filter fun i => y i ≠ 0
        have hsupp_ne : supp.Nonempty := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        have hsupp_sum : ∑ i ∈ supp, y i * (x i.castSucc : K) = 0 := by
          have h1 : ∑ i ∈ Finset.univ, y i * (x i.castSucc : K) = 0 := hydot
          rw [← h1]
          refine Finset.sum_subset (s₁ := supp) (s₂ := Finset.univ) (Finset.subset_univ supp) ?_
          intro i _ hi
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          simp [hi]
        let cands : Finset (Finset (Fin n_dim)) :=
          supp.powerset.filter fun J => J.Nonempty ∧ ∑ i ∈ J, y i * (x i.castSucc : K) = 0
        have hcands_ne : cands.Nonempty :=
          ⟨supp, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (le_refl _), hsupp_ne, hsupp_sum⟩⟩
        obtain ⟨J, hJ_mem, hJ_min⟩ := Finset.exists_min_image cands Finset.card hcands_ne
        have hJ_sub : J ⊆ supp := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
        have hJ_ne : J.Nonempty := (Finset.mem_filter.mp hJ_mem).2.1
        have hJ_sum : ∑ i ∈ J, y i * (x i.castSucc : K) = 0 := (Finset.mem_filter.mp hJ_mem).2.2
        have hy_J_ne : ∀ i ∈ J, y i ≠ 0 := fun i hi => (Finset.mem_filter.mp (hJ_sub hi)).2
        have hJ_min_nd : ∀ I : Finset (Fin n_dim), I ⊆ J → I.Nonempty → I ≠ J →
            ∑ i ∈ I, y i * (x i.castSucc : K) ≠ 0 := by
          intro I hIJ hIne hIneq hIsum
          have hI_mem : I ∈ cands :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hIJ.trans hJ_sub), hIne, hIsum⟩
          have hcard_le : J.card ≤ I.card := hJ_min I hI_mem
          have hcard_lt : I.card < J.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIJ, hIneq⟩)
          omega
        have hk_ge2 : 2 ≤ J.card := by
          by_contra hk
          have hk1 : J.card = 1 := by
            have := Finset.Nonempty.card_pos hJ_ne
            omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hk1
          rw [hi₀, Finset.sum_singleton] at hJ_sum
          have hi₀J : i₀ ∈ J := hi₀ ▸ Finset.mem_singleton_self i₀
          rcases mul_eq_zero.mp hJ_sum with hy0' | hx0'
          · exact hy_J_ne i₀ hi₀J hy0'
          · exact (x i₀.castSucc).ne_zero hx0'
        have hk_lt_R : J.card < R := by
          have h1 : J.card ≤ n_dim := by
            simpa [Fintype.card_fin] using Finset.card_le_univ J
          omega
        -- Reindex J via eJ : Fin J.card ≃ J and apply IH at J.card
        let k : ℕ := J.card
        let eJ : Fin k ≃ J := (Finset.equivFinOfCardEq (rfl : J.card = k)).symm
        let i₀J : Fin n_dim := (eJ ⟨0, by omega⟩).1
        have hi₀J_mem : i₀J ∈ J := (eJ ⟨0, by omega⟩).2
        let bJ : Fin k → Kˣ := fun t =>
          Units.mk0 (y (eJ t).1 / y i₀J)
            (div_ne_zero (hy_J_ne _ (eJ t).2) (hy_J_ne i₀J hi₀J_mem))
        let xJ : Fin k → Kˣ := fun t => x (eJ t).1.castSucc
        have hbJ_sum : ∑ t : Fin k, (bJ t : K) * (xJ t : K) = 0 := by
          have hmul : ∑ t : Fin k, (bJ t : K) * (xJ t : K) =
              (y i₀J)⁻¹ * ∑ i ∈ J, y i * (x i.castSucc : K) := by
            calc
              ∑ t : Fin k, (y (eJ t).1 / y i₀J) * (x (eJ t).1.castSucc : K)
                = ∑ t : Fin k, (y i₀J)⁻¹ * (y (eJ t).1 * (x (eJ t).1.castSucc : K)) := by
                    refine Finset.sum_congr rfl fun t _ => ?_; ring
              _ = (y i₀J)⁻¹ * ∑ t : Fin k, y (eJ t).1 * (x (eJ t).1.castSucc : K) := by
                    rw [← Finset.mul_sum]
              _ = (y i₀J)⁻¹ * ∑ i : J, y i.1 * (x i.1.castSucc : K) := by
                    rw [Equiv.sum_comp eJ (fun i : J => y i.1 * (x i.1.castSucc : K))]
              _ = (y i₀J)⁻¹ * ∑ i ∈ J, y i * (x i.castSucc : K) := by
                    rw [Finset.sum_coe_sort J (fun i => y i * (x i.castSucc : K))]
          rw [hmul, hJ_sum, mul_zero]
        have hbJ_nd : ∀ I : Finset (Fin k), I.Nonempty → I ≠ Finset.univ →
            ∑ t ∈ I, (bJ t : K) * (xJ t : K) ≠ 0 := by
          intro I hIne hIuniv hIsum
          let I' : Finset (Fin n_dim) := I.image fun t => (eJ t).1
          have hI'sub : I' ⊆ J := by
            intro i hi
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hi
            exact (eJ t).2
          have hI'ne : I'.Nonempty := hIne.image _
          have hI'neq : I' ≠ J := by
            intro heq
            apply hIuniv
            ext t
            simp only [Finset.mem_univ, iff_true]
            have hmem : (eJ t).1 ∈ I' := by rw [heq]; exact (eJ t).2
            obtain ⟨t', ht', ht'eq⟩ := Finset.mem_image.mp hmem
            have : t' = t := eJ.injective (Subtype.ext ht'eq)
            exact this ▸ ht'
          have hinj : Set.InjOn (fun t : Fin k => (eJ t).1) (I : Set (Fin k)) := fun t₁ _ t₂ _ h =>
            eJ.injective (Subtype.ext h)
          have hsum_eq : ∑ i ∈ I', y i * (x i.castSucc : K) =
              y i₀J * ∑ t ∈ I, (bJ t : K) * (xJ t : K) := by
            rw [Finset.sum_image hinj, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [bJ, xJ, Units.val_mk0]
            field_simp [hy_J_ne i₀J hi₀J_mem]
          rw [hIsum, mul_zero] at hsum_eq
          exact hJ_min_nd I' hI'sub hI'ne hI'neq hsum_eq
        have hxJ_T : ∀ v : FinitePlace K, v ∉ T → ∀ t : Fin k, v (xJ t : K) = 1 :=
          fun v hv t => hT v hv (eJ t).1.castSucc
        have hbJ_H : ∀ t : Fin k, elemHeight (bJ t : K) ≤ B_y := fun t =>
          (elemHeight_div_le_affineHeight y (eJ t).1 i₀J (hy_J_ne i₀J hi₀J_mem)).trans hyH_By
        have hxJ_bound := ih k hk_lt_R hk_ge2 bJ xJ hbJ_sum hbJ_nd hxJ_T hBy_nn hbJ_H
        let C₁ : ℝ := sUnitHeightBound n_dim d logD sumLogN B_y
        have hC₁_ge : sUnitHeightBound k d logD sumLogN B_y ≤ C₁ :=
          sUnitHeightBound_mono_r hk_ge2 (by omega) d hBy_nn
        have hC₁_nn : 0 ≤ C₁ := sUnitHeightBound_nonneg n_dim d hBy_nn
        let j₀ : Fin R := i₀J.castSucc
        have hJ_ratios : ∀ i ∈ J, elemHeight ((x i.castSucc : K) / (x j₀ : K)) ≤ C₁ := by
          intro i hi
          let t := eJ.symm ⟨i, hi⟩
          have ht : (eJ t).1 = i := by simp [t]
          have hdiv := elemHeight_div_le_affineHeight (fun s : Fin k => (xJ s : K)) t ⟨0, by omega⟩
            (xJ ⟨0, by omega⟩).ne_zero
          have hratio_eq : (xJ t : K) / (xJ ⟨0, by omega⟩ : K) = (x i.castSucc : K) / (x j₀ : K) := by
            simp [xJ, ht, j₀, i₀J]
          rw [hratio_eq] at hdiv
          exact hdiv.trans (hxJ_bound.trans hC₁_ge)
        -- Collapse J in Fin R into R_set
        let J_r : Finset (Fin R) := J.map Fin.castSuccEmb
        have hj₀_mem_Jr : j₀ ∈ J_r := Finset.mem_map.mpr ⟨i₀J, hi₀J_mem, rfl⟩
        have hlast_not_mem_Jr : Fin.last n_dim ∉ J_r := by
          intro h
          obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
          exact Fin.castSucc_ne_last i hi
        have hJr_card : J_r.card = k := Finset.card_map _
        have hJr_ne : J_r.Nonempty := ⟨j₀, hj₀_mem_Jr⟩
        have hJr_univ : J_r ≠ Finset.univ := fun heq => hlast_not_mem_Jr (heq ▸ Finset.mem_univ _)
        let R_set : Finset (Fin R) := insert j₀ (Finset.univ \ J_r)
        have hj₀_not_diff : j₀ ∉ Finset.univ \ J_r := by simp [hj₀_mem_Jr]
        have hR_set_card : R_set.card = R - k + 1 := by
          rw [Finset.card_insert_of_notMem hj₀_not_diff, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin, hJr_card]
        have hr'_ge2 : 2 ≤ R_set.card := by omega
        have hr'_lt_R : R_set.card < R := by omega
        have hR_set_le_ndim : R_set.card ≤ n_dim := by omega
        let r' : ℕ := R_set.card
        let eR : Fin r' ≃ R_set := (Finset.equivFinOfCardEq (rfl : R_set.card = r')).symm
        let a'_val : Fin R → K := fun j =>
          if j = j₀ then ∑ i ∈ J_r, (a i : K) * ((x i : K) / (x j₀ : K)) else (a j : K)
        have ha'_j₀_ne : a'_val j₀ ≠ 0 := by
          intro h0
          have hmul : ∑ i ∈ J_r, (a i : K) * (x i : K) = a'_val j₀ * (x j₀ : K) := by
            simp only [a'_val, ↓reduceIte, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp [(x j₀).ne_zero]
          rw [h0, zero_mul] at hmul
          exact hnd J_r hJr_ne hJr_univ hmul
        have ha'_ne : ∀ j : Fin R, a'_val j ≠ 0 := by
          intro j
          by_cases hj : j = j₀
          · subst hj; exact ha'_j₀_ne
          · simp [a'_val, hj, (a j).ne_zero]
        let aR : Fin r' → Kˣ := fun t => Units.mk0 (a'_val (eR t).1) (ha'_ne (eR t).1)
        let xR : Fin r' → Kˣ := fun t => x (eR t).1
        have haR_sum : ∑ t : Fin r', (aR t : K) * (xR t : K) = 0 := by
          have h1 : ∑ t : Fin r', (aR t : K) * (xR t : K) =
              ∑ j ∈ R_set, a'_val j * (x j : K) := by
            calc
              ∑ t : Fin r', a'_val (eR t).1 * (x (eR t).1 : K)
                = ∑ j : R_set, a'_val j.1 * (x j.1 : K) :=
                  Equiv.sum_comp eR (fun j : R_set => a'_val j.1 * (x j.1 : K))
              _ = ∑ j ∈ R_set, a'_val j * (x j : K) :=
                  Finset.sum_coe_sort R_set (fun j => a'_val j * (x j : K))
          rw [h1]
          have h2 : ∑ j ∈ R_set, a'_val j * (x j : K) =
              a'_val j₀ * (x j₀ : K) + ∑ j ∈ Finset.univ \ J_r, a'_val j * (x j : K) :=
            Finset.sum_insert hj₀_not_diff
          have h3 : a'_val j₀ * (x j₀ : K) = ∑ i ∈ J_r, (a i : K) * (x i : K) := by
            simp only [a'_val, ↓reduceIte, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp [(x j₀).ne_zero]
          have h4 : ∑ j ∈ Finset.univ \ J_r, a'_val j * (x j : K) =
              ∑ j ∈ Finset.univ \ J_r, (a j : K) * (x j : K) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ j₀ := fun heq => hj₀_not_diff (heq ▸ hj)
            simp [a'_val, hne]
          rw [h2, h3, h4, add_comm, Finset.sum_sdiff (Finset.subset_univ J_r), hsum]
        have haR_nd : ∀ I : Finset (Fin r'), I.Nonempty → I ≠ Finset.univ →
            ∑ t ∈ I, (aR t : K) * (xR t : K) ≠ 0 := by
          intro I hIne hIuniv hIsum
          let I' : Finset (Fin R) := I.image fun t => (eR t).1
          have hI'sub : I' ⊆ R_set := by
            intro j hj
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
            exact (eR t).2
          have hI'ne : I'.Nonempty := hIne.image _
          have hI'neq : I' ≠ R_set := by
            intro heq
            apply hIuniv
            ext t
            simp only [Finset.mem_univ, iff_true]
            have hmem : (eR t).1 ∈ I' := by rw [heq]; exact (eR t).2
            obtain ⟨t', ht', ht'eq⟩ := Finset.mem_image.mp hmem
            have : t' = t := eR.injective (Subtype.ext ht'eq)
            exact this ▸ ht'
          have hinj : Set.InjOn (fun t : Fin r' => (eR t).1) (I : Set (Fin r')) := fun t₁ _ t₂ _ h =>
            eR.injective (Subtype.ext h)
          have hsum_I' : ∑ j ∈ I', a'_val j * (x j : K) = 0 := by
            rw [Finset.sum_image hinj]
            exact hIsum
          by_cases hj₀I' : j₀ ∈ I'
          · let I_orig : Finset (Fin R) := (I' \ {j₀}) ∪ J_r
            have hdisj : Disjoint (I' \ {j₀}) J_r := by
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              have hjR : j ∈ R_set := hI'sub (Finset.mem_sdiff.mp hj1).1
              have hne : j ≠ j₀ := by
                intro heq
                exact (Finset.mem_sdiff.mp hj1).2 (Finset.mem_singleton.mpr heq)
              rcases Finset.mem_insert.mp hjR with heq | hdiff
              · exact hne heq
              · exact (Finset.mem_sdiff.mp hdiff).2 hj2
            have hI_orig_ne : I_orig.Nonempty := by
              obtain ⟨j, hj⟩ := hJr_ne
              exact ⟨j, Finset.mem_union_right _ hj⟩
            have hI_orig_univ : I_orig ≠ Finset.univ := by
              obtain ⟨j, hjR, hjI'⟩ : ∃ j ∈ R_set, j ∉ I' := by
                by_contra! hall
                exact hI'neq (Finset.Subset.antisymm hI'sub hall)
              have hj_ne_j₀ : j ≠ j₀ := fun heq => hjI' (heq ▸ hj₀I')
              have hj_not_Jr : j ∉ J_r := by
                rcases Finset.mem_insert.mp hjR with heq | hdiff
                · exact (hj_ne_j₀ heq).elim
                · exact (Finset.mem_sdiff.mp hdiff).2
              intro heq
              have hmem : j ∈ I_orig := heq ▸ Finset.mem_univ j
              rcases Finset.mem_union.mp hmem with h1 | h2
              · exact hjI' (Finset.mem_sdiff.mp h1).1
              · exact hj_not_Jr h2
            have hsum_eq : ∑ j ∈ I_orig, (a j : K) * (x j : K) = ∑ j ∈ I', a'_val j * (x j : K) := by
              rw [Finset.sum_union hdisj]
              have h1 : ∑ j ∈ I' \ {j₀}, (a j : K) * (x j : K) = ∑ j ∈ I' \ {j₀}, a'_val j * (x j : K) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hne : j ≠ j₀ := fun heq => (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr heq)
                simp [a'_val, hne]
              have h2 : ∑ j ∈ J_r, (a j : K) * (x j : K) = a'_val j₀ * (x j₀ : K) := by
                simp only [a'_val, ↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                field_simp [(x j₀).ne_zero]
              have h3 : ∑ j ∈ {j₀}, a'_val j * (x j : K) = a'_val j₀ * (x j₀ : K) :=
                Finset.sum_singleton _ _
              rw [h1, h2, ← h3, Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hj₀I')]
            rw [hsum_I'] at hsum_eq
            exact hnd I_orig hI_orig_ne hI_orig_univ hsum_eq
          · have hI'_univ : I' ≠ Finset.univ := fun heq => hj₀I' (heq ▸ Finset.mem_univ j₀)
            have hsum_eq : ∑ j ∈ I', (a j : K) * (x j : K) = ∑ j ∈ I', a'_val j * (x j : K) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : j ≠ j₀ := fun heq => hj₀I' (heq ▸ hj)
              simp [a'_val, hne]
            rw [hsum_I'] at hsum_eq
            exact hnd I' hI'ne hI'_univ hsum_eq
        let H' : ℝ := (R : ℝ) * (H + C₁ + Real.log 2)
        have hH'0 : 0 ≤ H' := by positivity
        have haR_H : ∀ t : Fin r', elemHeight (aR t : K) ≤ H' := by
          intro t
          by_cases htj : (eR t).1 = j₀
          · have heq : (aR t : K) = ∑ i ∈ J_r, (a i : K) * ((x i : K) / (x j₀ : K)) := by
              simp [aR, a'_val, htj]
            rw [heq]
            have hJr_ratios : ∀ i ∈ J_r, elemHeight ((a i : K) * ((x i : K) / (x j₀ : K))) ≤ H + C₁ := by
              intro i hi
              obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
              exact (elemHeight_mul_le _ _).trans (add_le_add (hH i'.castSucc) (hJ_ratios i' hi'))
            calc
              elemHeight (∑ i ∈ J_r, (a i : K) * ((x i : K) / (x j₀ : K)))
                ≤ (∑ i ∈ J_r, elemHeight ((a i : K) * ((x i : K) / (x j₀ : K)))) +
                    (J_r.card : ℝ) * Real.log 2 := elemHeight_sum_le J_r _
              _ ≤ (∑ _i ∈ J_r, (H + C₁)) + (J_r.card : ℝ) * Real.log 2 := by
                  linarith [Finset.sum_le_sum hJr_ratios]
              _ = (k : ℝ) * (H + C₁ + Real.log 2) := by
                  simp [hJr_card]
                  ring
              _ ≤ (R : ℝ) * (H + C₁ + Real.log 2) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lt_R.le) (by positivity)
          · have heq : (aR t : K) = (a (eR t).1 : K) := by simp [aR, a'_val, htj]
            rw [heq]
            calc
              elemHeight (a (eR t).1 : K) ≤ H := hH (eR t).1
              _ ≤ 1 * (H + C₁ + Real.log 2) := by linarith
              _ ≤ (R : ℝ) * (H + C₁ + Real.log 2) := by
                  gcongr
                  exact_mod_cast (by omega : 1 ≤ R)
        have hxR_T : ∀ v : FinitePlace K, v ∉ T → ∀ t : Fin r', v (xR t : K) = 1 :=
          fun v hv t => hT v hv (eR t).1
        have hxR_bound := ih r' hr'_lt_R hr'_ge2 aR xR haR_sum haR_nd hxR_T hH'0 haR_H
        let C₂ : ℝ := sUnitHeightBound n_dim d logD sumLogN H'
        have hC₂_ge : sUnitHeightBound r' d logD sumLogN H' ≤ C₂ :=
          sUnitHeightBound_mono_r hr'_ge2 hR_set_le_ndim d hH'0
        have hj₀_R_set : j₀ ∈ R_set := Finset.mem_insert_self j₀ _
        let t₀R := eR.symm ⟨j₀, hj₀_R_set⟩
        have ht₀R : (eR t₀R).1 = j₀ := by simp [t₀R]
        have hR_ratios : ∀ j ∈ R_set, elemHeight ((x j : K) / (x j₀ : K)) ≤ C₂ := by
          intro j hj
          let t := eR.symm ⟨j, hj⟩
          have ht : (eR t).1 = j := by simp [t]
          have hdiv := elemHeight_div_le_affineHeight (fun s : Fin r' => (xR s : K)) t t₀R
            (xR t₀R).ne_zero
          have hratio_eq : (xR t : K) / (xR t₀R : K) = (x j : K) / (x j₀ : K) := by
            simp [xR, ht, ht₀R]
          rw [hratio_eq] at hdiv
          exact hdiv.trans (hxR_bound.trans hC₂_ge)
        have hall_ratios : ∀ j : Fin R, elemHeight ((x j : K) / (x j₀ : K)) ≤ max C₁ C₂ := by
          intro j
          by_cases hj : j ∈ J_r
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
            exact (hJ_ratios i hi).trans (le_max_left C₁ C₂)
          · have hjR : j ∈ R_set := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
            exact (hR_ratios j hjR).trans (le_max_right C₁ C₂)
        calc
          affineHeight (fun j : Fin R => (x j : K))
            ≤ ∑ j : Fin R, elemHeight ((x j : K) / (x j₀ : K)) :=
              affineHeight_le_sum_elemHeight (fun j => (x j : K)) j₀ (x j₀).ne_zero
          _ ≤ ∑ _j : Fin R, max C₁ C₂ := Finset.sum_le_sum fun j _ => hall_ratios j
          _ = (R : ℝ) * max C₁ C₂ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ sUnitHeightBound R d logD sumLogN H := by
              simp only [R, sUnitHeightBound]
              exact le_max_right _ _
      · -- Low-height case: affineHeight u ≤ U₀
        have hu_le_U₀ : affineHeight u ≤ U₀ := by
          rcases not_and_or.mp h_hi with h1 | h2
          · exact (lt_of_not_ge h1).le.trans (le_max_left _ _)
          · have hle2 : affineHeight u ≤ (singleBound n_dim R d 1 : ℝ) *
                (1 + listHeight L + logD + ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
              le_of_not_gt h2
            have h4 : 1 + listHeight L + logD +
                  ∑ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
                1 + (R : ℝ) * H + logD + sumLogN + 2 * (R : ℝ) * (d : ℝ) * H := by
              linarith [hlistH, hT'sum]
            refine hle2.trans (le_trans ?_ (le_max_right _ _))
            exact mul_le_mul_of_nonneg_left h4 (by positivity)
        have hlow := affineHeight_le_of_u_bound hm_pos a x hsum hH hu_le_U₀
        refine hlow.trans ?_
        simp only [sUnitHeightBound]
        exact le_max_left _ _

/-- Corollary of `effective_r_term_sUnit_height_bound` using `x : Fin r → K` with `∀ i, x i ≠ 0`. -/
theorem effective_r_term_sUnit_height_bound_of_ne_zero
    (hSub : EffectiveSubspace.Statement)
    {r : ℕ} (hr : 2 ≤ r)
    {K : Type} [Field K] [NumberField K]
    (T : Finset (FinitePlace K))
    (a : Fin r → Kˣ)
    (x : Fin r → K) (hx_ne : ∀ i : Fin r, x i ≠ 0)
    (hsum : ∑ i : Fin r, (a i : K) * x i = 0)
    (hnd : ∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ →
      ∑ i ∈ I, (a i : K) * x i ≠ 0)
    (hT : ∀ v : FinitePlace K, v ∉ T → ∀ i : Fin r, v (x i) = 1)
    {H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ i : Fin r, elemHeight (a i : K) ≤ H) :
    affineHeight x ≤
      sUnitHeightBound r (Module.finrank ℚ K) (Real.log |(NumberField.discr K : ℝ)|)
        (∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) H := by
  let x' : Fin r → Kˣ := fun i => Units.mk0 (x i) (hx_ne i)
  have heq : (fun i : Fin r => (x' i : K)) = x := rfl
  rw [← heq]
  exact effective_r_term_sUnit_height_bound hSub hr T a x' hsum hnd hT hH0 hH

end SUnitMain

/-! ### Part 4: Effective Two-Recurrence Intersections Over `ℚ` (`u_m = v_n`) -/

section TwoRecurrence

open Classical

lemma rat_finitePlace_int_le_one (v : FinitePlace ℚ) (z : ℤ) : v (z : ℚ) ≤ 1 := by
  have h1 : (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) := by simp
  rw [h1, ← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one ℚ v.maximalIdeal (z : 𝓞 ℚ)

lemma rat_finitePlace_coprime_one (v : FinitePlace ℚ) {p q : ℕ} (hpq : Nat.Coprime p q) :
    v (p : ℚ) = 1 ∨ v (q : ℚ) = 1 := by
  by_contra! h
  have hp_le : v (p : ℚ) ≤ 1 := by simpa using rat_finitePlace_int_le_one v (p : ℤ)
  have hq_le : v (q : ℚ) ≤ 1 := by simpa using rat_finitePlace_int_le_one v (q : ℤ)
  have hp_lt : v (p : ℚ) < 1 := lt_of_le_of_ne hp_le h.1
  have hq_lt : v (q : ℚ) < 1 := lt_of_le_of_ne hq_le h.2
  rw [← FinitePlace.norm_embedding_eq] at hp_lt hq_lt
  have hp_alg : (p : ℚ) = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) := by simp
  have hq_alg : (q : ℚ) = algebraMap (𝓞 ℚ) ℚ (q : 𝓞 ℚ) := by simp
  rw [hp_alg, FinitePlace.norm_lt_one_iff_mem] at hp_lt
  rw [hq_alg, FinitePlace.norm_lt_one_iff_mem] at hq_lt
  have hbez := Nat.gcd_eq_gcd_ab p q
  rw [hpq.gcd_eq_one] at hbez
  have h1_eq : (1 : 𝓞 ℚ) = (Nat.gcdA p q : 𝓞 ℚ) * (p : 𝓞 ℚ) + (Nat.gcdB p q : 𝓞 ℚ) * (q : 𝓞 ℚ) := by
    rw [Nat.cast_one] at hbez
    have hbez_z : (1 : ℤ) = (Nat.gcdA p q) * (p : ℤ) + (Nat.gcdB p q) * (q : ℤ) := by
      linarith
    have h1_int := congrArg (Int.cast : ℤ → 𝓞 ℚ) hbez_z
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h1_int
  have h1_mem : (1 : 𝓞 ℚ) ∈ v.maximalIdeal.asIdeal := by
    rw [h1_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp_lt) (Ideal.mul_mem_left _ _ hq_lt)
  exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)

lemma rat_infinitePlace_prod_eq_abs (f : InfinitePlace ℚ → ℝ) (c : ℝ)
    (hf : ∀ w : InfinitePlace ℚ, f w = c) :
    ∏ w : InfinitePlace ℚ, f w ^ w.mult = c := by
  simp_rw [hf, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Module.finrank_self, pow_one]

lemma rat_affineHeight_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (m n : ℕ) :
    affineHeight ![(q : ℚ) ^ n, (p : ℚ) ^ m] = Real.log (max ((q : ℝ) ^ n) ((p : ℝ) ^ m)) := by
  unfold affineHeight
  rw [Module.finrank_self, Nat.cast_one, div_one]
  congr 1
  unfold relativeLogHeight
  have hinf : ∏ w : InfinitePlace ℚ, infiniteNorm w ![(q : ℚ) ^ n, (p : ℚ) ^ m] ^ w.mult =
      max ((q : ℝ) ^ n) ((p : ℝ) ^ m) := by
    refine rat_infinitePlace_prod_eq_abs _ _ fun w => ?_
    apply le_antisymm
    · refine infiniteNorm_le (by decide) w _ fun i => ?_
      fin_cases i
      · simp only [Rat.infinitePlace_apply]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact le_max_left _ _
      · simp only [Rat.infinitePlace_apply]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact le_max_right _ _
    · refine max_le ?_ ?_
      · have h0 := le_infiniteNorm w ![(q : ℚ) ^ n, (p : ℚ) ^ m] 0
        simpa [Rat.infinitePlace_apply, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ n)] using h0
      · have h1 := le_infiniteNorm w ![(q : ℚ) ^ n, (p : ℚ) ^ m] 1
        simpa [Rat.infinitePlace_apply, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ m)] using h1
  have hfin : ∏ᶠ v : FinitePlace ℚ, finiteNorm v ![(q : ℚ) ^ n, (p : ℚ) ^ m] = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hq_le : v ((q : ℚ) ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (apply_nonneg v _) (by simpa using rat_finitePlace_int_le_one v (q : ℤ))
    have hp_le : v ((p : ℚ) ^ m) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ (apply_nonneg v _) (by simpa using rat_finitePlace_int_le_one v (p : ℤ))
    apply le_antisymm
    · refine finiteNorm_le (by decide) v _ fun i => ?_
      fin_cases i
      · exact hq_le
      · exact hp_le
    · rcases rat_finitePlace_coprime_one v hcop with hp1 | hq1
      · have h1 : v ((p : ℚ) ^ m) = 1 := by rw [map_pow, hp1, one_pow]
        simpa [h1] using le_finiteNorm v ![(q : ℚ) ^ n, (p : ℚ) ^ m] 1
      · have h1 : v ((q : ℚ) ^ n) = 1 := by rw [map_pow, hq1, one_pow]
        simpa [h1] using le_finiteNorm v ![(q : ℚ) ^ n, (p : ℚ) ^ m] 0
  rw [hinf, hfin, mul_one]

lemma rat_elemHeight_le (q : ℚ) :
    elemHeight q ≤ Real.log (max (q.num.natAbs : ℝ) (q.den : ℝ)) := by
  rw [elemHeight_def]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hvec : (![1, q] : Fin 2 → ℚ) = fun i => (q.den : ℚ)⁻¹ * (![(q.den : ℚ), (q.num : ℚ)] i) := by
    ext i
    fin_cases i
    · simp [hden_ne]
    · conv_lhs => rw [hq]
      simp [div_eq_inv_mul]
  rw [hvec, affineHeight_smul (by decide) (inv_ne_zero hden_ne)
    (pair_ne_zero_left _ _ hden_ne)]
  unfold affineHeight
  rw [Module.finrank_self, Nat.cast_one, div_one]
  have hx0 : ![(q.den : ℚ), (q.num : ℚ)] ≠ 0 := pair_ne_zero_left _ _ hden_ne
  apply Real.log_le_log (relativeLogHeight_pos hx0)
  unfold relativeLogHeight
  have hinf : ∏ w : InfinitePlace ℚ, infiniteNorm w ![(q.den : ℚ), (q.num : ℚ)] ^ w.mult =
      max (q.num.natAbs : ℝ) (q.den : ℝ) := by
    refine rat_infinitePlace_prod_eq_abs _ _ fun w => ?_
    apply le_antisymm
    · refine infiniteNorm_le (by decide) w _ fun i => ?_
      fin_cases i
      · simp only [Rat.infinitePlace_apply]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact le_max_right _ _
      · simp only [Rat.infinitePlace_apply]
        have hval : (![(q.den : ℚ), (q.num : ℚ)] : Fin 2 → ℚ) ⟨1, by decide⟩ = (q.num : ℚ) := rfl
        rw [hval]
        push_cast
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact le_max_left _ _
    · refine max_le ?_ ?_
      · have h1 := le_infiniteNorm w ![(q.den : ℚ), (q.num : ℚ)] 1
        have hval : (![(q.den : ℚ), (q.num : ℚ)] : Fin 2 → ℚ) 1 = (q.num : ℚ) := rfl
        rw [hval, Rat.infinitePlace_apply] at h1
        push_cast at h1
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
        exact h1
      · have h0 := le_infiniteNorm w ![(q.den : ℚ), (q.num : ℚ)] 0
        simpa [Rat.infinitePlace_apply, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q.den : ℝ))] using h0
  have hfin : ∏ᶠ v : FinitePlace ℚ, finiteNorm v ![(q.den : ℚ), (q.num : ℚ)] ≤ 1 := by
    rw [← finprod_one (α := FinitePlace ℚ)]
    refine finprod_le_finprod₀ (hasFiniteMulSupport_finiteNorm (by decide) hx0)
      (fun v => finiteNorm_nonneg (by decide) v _) (by fun_prop) fun v => ?_
    refine finiteNorm_le (by decide) v _ fun i => ?_
    fin_cases i
    · simpa using rat_finitePlace_int_le_one v (q.den : ℤ)
    · exact rat_finitePlace_int_le_one v q.num
  calc
    (∏ w : InfinitePlace ℚ, infiniteNorm w ![(q.den : ℚ), (q.num : ℚ)] ^ w.mult) *
        ∏ᶠ v : FinitePlace ℚ, finiteNorm v ![(q.den : ℚ), (q.num : ℚ)]
      ≤ max (q.num.natAbs : ℝ) (q.den : ℝ) * 1 := by
        rw [hinf]
        exact mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = max (q.num.natAbs : ℝ) (q.den : ℝ) := mul_one _

/-- Explicit upper bound for `max m n` over all non-degenerate solutions `(m, n)` to
`∑ i, a i * (p i : ℚ) ^ m = ∑ j, b j * (q j : ℚ) ^ n`. -/
def twoRecurrenceBound (r s : ℕ) (p : Fin r → ℕ) (q : Fin s → ℕ)
    (a : Fin r → ℚ) (b : Fin s → ℚ) : ℝ :=
  let H : ℝ :=
    (∑ i : Fin r, Real.log (max ((a i).num.natAbs : ℝ) ((a i).den : ℝ))) +
      ∑ j : Fin s, Real.log (max ((b j).num.natAbs : ℝ) ((b j).den : ℝ))
  let sumLogP : ℝ :=
    (∑ i : Fin r, Real.log (p i : ℝ)) + ∑ j : Fin s, Real.log (q j : ℝ)
  sUnitHeightBound (r + s) 1 0 (2 * sumLogP) H / Real.log 2

/-- **Effective Bound for Two-Recurrence Intersections `u_m = v_n` over `ℚ`**:
Assuming `EffectiveSubspace.Statement`, for any `r, s ≥ 1`, any primes `p : Fin r → ℕ` and
`q : Fin s → ℕ` with `∀ i j, p i ≠ q j`, and any nonzero `a : Fin r → ℚ`, `b : Fin s → ℚ`,
every non-degenerate solution `(m, n) : ℕ × ℕ` to
`∑ i, a i * (p i : ℚ) ^ m = ∑ j, b j * (q j : ℚ) ^ n` satisfies
`max (m : ℝ) (n : ℝ) ≤ twoRecurrenceBound r s p q a b`. -/
theorem effective_two_recurrence_intersection_bound
    (hSub : EffectiveSubspace.Statement)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (p : Fin r → ℕ) (hp : ∀ i : Fin r, (p i).Prime)
    (q : Fin s → ℕ) (hq : ∀ j : Fin s, (q j).Prime)
    (hpq : ∀ i : Fin r, ∀ j : Fin s, p i ≠ q j)
    (a : Fin r → ℚ) (ha : ∀ i : Fin r, a i ≠ 0)
    (b : Fin s → ℚ) (hb : ∀ j : Fin s, b j ≠ 0)
    (m n : ℕ)
    (heq : ∑ i : Fin r, a i * (p i : ℚ) ^ m = ∑ j : Fin s, b j * (q j : ℚ) ^ n)
    (hnd : ∀ (I₁ : Finset (Fin r)) (I₂ : Finset (Fin s)),
      (I₁.Nonempty ∨ I₂.Nonempty) → ¬ (I₁ = Finset.univ ∧ I₂ = Finset.univ) →
      ∑ i ∈ I₁, a i * (p i : ℚ) ^ m ≠ ∑ j ∈ I₂, b j * (q j : ℚ) ^ n) :
    max (m : ℝ) (n : ℝ) ≤ twoRecurrenceBound r s p q a b := by
  let coeff : Fin (r + s) → ℚˣ := Fin.addCases
    (fun i => Units.mk0 (a i) (ha i))
    (fun j => Units.mk0 (-b j) (neg_ne_zero.mpr (hb j)))
  let x : Fin (r + s) → ℚˣ := Fin.addCases
    (fun i => Units.mk0 ((p i : ℚ) ^ m) (pow_ne_zero m (Nat.cast_ne_zero.mpr (hp i).ne_zero)))
    (fun j => Units.mk0 ((q j : ℚ) ^ n) (pow_ne_zero n (Nat.cast_ne_zero.mpr (hq j).ne_zero)))
  have hsum : ∑ k : Fin (r + s), (coeff k : ℚ) * (x k : ℚ) = 0 := by
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin r, (coeff (Fin.castAdd s i) : ℚ) * (x (Fin.castAdd s i) : ℚ) =
        ∑ i : Fin r, a i * (p i : ℚ) ^ m := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [coeff, x]
    have h2 : ∑ j : Fin s, (coeff (Fin.natAdd r j) : ℚ) * (x (Fin.natAdd r j) : ℚ) =
        -∑ j : Fin s, b j * (q j : ℚ) ^ n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [coeff, x]
    rw [h1, h2, heq, add_neg_cancel]
  have hnd' : ∀ I : Finset (Fin (r + s)), I.Nonempty → I ≠ Finset.univ →
      ∑ k ∈ I, (coeff k : ℚ) * (x k : ℚ) ≠ 0 := by
    intro I hIne hIuniv hIsum
    let I₁ : Finset (Fin r) := Finset.univ.filter fun i => Fin.castAdd s i ∈ I
    let I₂ : Finset (Fin s) := Finset.univ.filter fun j => Fin.natAdd r j ∈ I
    have hI_split : ∑ k ∈ I, (coeff k : ℚ) * (x k : ℚ) =
        (∑ i ∈ I₁, a i * (p i : ℚ) ^ m) - ∑ j ∈ I₂, b j * (q j : ℚ) ^ n := by
      have h_univ : ∑ k ∈ I, (coeff k : ℚ) * (x k : ℚ) =
          ∑ k : Fin (r + s), if k ∈ I then (coeff k : ℚ) * (x k : ℚ) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h_univ, Fin.sum_univ_add]
      have ha_sum : (∑ i : Fin r, if Fin.castAdd s i ∈ I then
            (coeff (Fin.castAdd s i) : ℚ) * (x (Fin.castAdd s i) : ℚ) else 0) =
          ∑ i ∈ I₁, a i * (p i : ℚ) ^ m := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [coeff, x]
      have hb_sum : (∑ j : Fin s, if Fin.natAdd r j ∈ I then
            (coeff (Fin.natAdd r j) : ℚ) * (x (Fin.natAdd r j) : ℚ) else 0) =
          -∑ j ∈ I₂, b j * (q j : ℚ) ^ n := by
        rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [coeff, x]
      rw [ha_sum, hb_sum]
      ring
    have hne : I₁.Nonempty ∨ I₂.Nonempty := by
      obtain ⟨k, hk⟩ := hIne
      refine Fin.addCases (motive := fun k => k ∈ I → I₁.Nonempty ∨ I₂.Nonempty)
        (fun i hi => Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
        (fun j hj => Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) k hk
    have hnu : ¬ (I₁ = Finset.univ ∧ I₂ = Finset.univ) := by
      rintro ⟨h1, h2⟩
      apply hIuniv
      ext k
      simp only [Finset.mem_univ, iff_true]
      refine Fin.addCases (motive := fun k => k ∈ I)
        (fun i => by
          have hi : i ∈ I₁ := h1 ▸ Finset.mem_univ i
          exact (Finset.mem_filter.mp hi).2)
        (fun j => by
          have hj : j ∈ I₂ := h2 ▸ Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2) k
    rw [hI_split, sub_eq_zero] at hIsum
    exact hnd I₁ I₂ hne hnu hIsum
  -- Construct finite set T of places dividing p i or q j
  let primesFin : Fin (r + s) → ℚˣ := Fin.addCases
    (fun i => Units.mk0 (p i : ℚ) (Nat.cast_ne_zero.mpr (hp i).ne_zero))
    (fun j => Units.mk0 (q j : ℚ) (Nat.cast_ne_zero.mpr (hq j).ne_zero))
  let T : Finset (FinitePlace ℚ) := by
    classical
    exact Finset.univ.biUnion fun k : Fin (r + s) =>
      (FinitePlace.hasFiniteMulSupport (primesFin k).ne_zero).toFinset
  have hT : ∀ v : FinitePlace ℚ, v ∉ T → ∀ k : Fin (r + s), v (x k : ℚ) = 1 := by
    intro v hv k
    have hv_prime : v (primesFin k : ℚ) = 1 := by
      by_contra hne
      apply hv
      dsimp only [T]
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        (FinitePlace.hasFiniteMulSupport (primesFin k).ne_zero).mem_toFinset.mpr hne⟩
    refine Fin.addCases (motive := fun k => v (primesFin k : ℚ) = 1 → v (x k : ℚ) = 1)
      (fun i hi => by
        have hi' : v (p i : ℚ) = 1 := by simpa [primesFin] using hi
        simp [x, map_pow, hi'])
      (fun j hj => by
        have hj' : v (q j : ℚ) = 1 := by simpa [primesFin] using hj
        simp [x, map_pow, hj']) k hv_prime
  let H : ℝ :=
    (∑ i : Fin r, Real.log (max ((a i).num.natAbs : ℝ) ((a i).den : ℝ))) +
      ∑ j : Fin s, Real.log (max ((b j).num.natAbs : ℝ) ((b j).den : ℝ))
  have h_term_nn_a : ∀ i : Fin r, 0 ≤ Real.log (max ((a i).num.natAbs : ℝ) ((a i).den : ℝ)) := by
    intro i
    apply Real.log_nonneg
    exact le_max_of_le_right (by exact_mod_cast (a i).den_pos)
  have h_term_nn_b : ∀ j : Fin s, 0 ≤ Real.log (max ((b j).num.natAbs : ℝ) ((b j).den : ℝ)) := by
    intro j
    apply Real.log_nonneg
    exact le_max_of_le_right (by exact_mod_cast (b j).den_pos)
  have hH0 : 0 ≤ H := add_nonneg (Finset.sum_nonneg fun i _ => h_term_nn_a i)
    (Finset.sum_nonneg fun j _ => h_term_nn_b j)
  have hH : ∀ k : Fin (r + s), elemHeight (coeff k : ℚ) ≤ H := by
    intro k
    refine Fin.addCases (motive := fun k => elemHeight (coeff k : ℚ) ≤ H)
      (fun i => by
        simp only [coeff, Fin.addCases_left, Units.val_mk0]
        calc
          elemHeight (a i) ≤ Real.log (max ((a i).num.natAbs : ℝ) ((a i).den : ℝ)) :=
            rat_elemHeight_le (a i)
          _ ≤ ∑ i' : Fin r, Real.log (max ((a i').num.natAbs : ℝ) ((a i').den : ℝ)) :=
            Finset.single_le_sum (fun i' _ => h_term_nn_a i') (Finset.mem_univ i)
          _ ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg fun j' _ => h_term_nn_b j'))
      (fun j => by
        simp only [coeff, Fin.addCases_right, Units.val_mk0, elemHeight_neg]
        calc
          elemHeight (b j) ≤ Real.log (max ((b j).num.natAbs : ℝ) ((b j).den : ℝ)) :=
            rat_elemHeight_le (b j)
          _ ≤ ∑ j' : Fin s, Real.log (max ((b j').num.natAbs : ℝ) ((b j').den : ℝ)) :=
            Finset.single_le_sum (fun j' _ => h_term_nn_b j') (Finset.mem_univ j)
          _ ≤ H := le_add_of_nonneg_left (Finset.sum_nonneg fun i' _ => h_term_nn_a i')) k
  have hSUnit := effective_r_term_sUnit_height_bound hSub (by omega : 2 ≤ r + s) T coeff x hsum hnd' hT hH0 hH
  -- Bound sumLogN(T) ≤ 2 * sumLogP
  let sumLogP : ℝ := (∑ i : Fin r, Real.log (p i : ℝ)) + ∑ j : Fin s, Real.log (q j : ℝ)
  have hT_le : ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ 2 * sumLogP := by
    have hT_prop : ∀ v ∈ T, ∃ k : Fin (r + s), v (primesFin k : ℚ) ≠ 1 := by
      intro v hv
      dsimp only [T] at hv
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hv
      exact ⟨k, (FinitePlace.hasFiniteMulSupport (primesFin k).ne_zero).mem_toFinset.mp hk⟩
    have hlog_le : ∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        ∑ k : Fin (r + s), (Real.log (max 1 (v (primesFin k : ℚ))) +
          Real.log (max 1 (v ((primesFin k : ℚ)⁻¹)))) := by
      intro v hv
      obtain ⟨k, hk⟩ := hT_prop v hv
      have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).pos
      have hle1 : Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
          Real.log (max 1 (v (primesFin k : ℚ))) + Real.log (max 1 (v ((primesFin k : ℚ)⁻¹))) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log hN_pos (absNorm_le_max_inv (primesFin k).ne_zero hk)
      refine hle1.trans (Finset.single_le_sum
        (f := fun k' : Fin (r + s) =>
          Real.log (max 1 (v (primesFin k' : ℚ))) + Real.log (max 1 (v ((primesFin k' : ℚ)⁻¹))))
        (fun j _ => add_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg (le_max_left _ _)))
        (Finset.mem_univ k))
    calc
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
        ≤ ∑ v ∈ T, ∑ k : Fin (r + s),
            (Real.log (max 1 (v (primesFin k : ℚ))) + Real.log (max 1 (v ((primesFin k : ℚ)⁻¹)))) :=
          Finset.sum_le_sum hlog_le
      _ = ∑ k : Fin (r + s), ((∑ v ∈ T, Real.log (max 1 (v (primesFin k : ℚ)))) +
            ∑ v ∈ T, Real.log (max 1 (v ((primesFin k : ℚ)⁻¹)))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_add_distrib
      _ ≤ ∑ k : Fin (r + s), (elemHeight (primesFin k : ℚ) + elemHeight ((primesFin k : ℚ)⁻¹)) := by
          refine Finset.sum_le_sum fun k _ => add_le_add ?_ ?_
          · rw [← Real.log_prod fun v _ => by positivity]
            calc
              Real.log (∏ v ∈ T, max 1 (v (primesFin k : ℚ)))
                ≤ Real.log (Real.exp ((Module.finrank ℚ ℚ : ℝ) * elemHeight (primesFin k : ℚ))) :=
                  Real.log_le_log (Finset.prod_pos fun v _ => by positivity)
                    ((finset_prod_le_finprod_of_one_le T _ (hasFiniteMulSupport_max_one _)
                      fun v => le_max_left _ _).trans finprod_max_one_le_exp)
              _ = elemHeight (primesFin k : ℚ) := by simp [Real.log_exp]
          · rw [← Real.log_prod fun v _ => by positivity]
            calc
              Real.log (∏ v ∈ T, max 1 (v ((primesFin k : ℚ)⁻¹)))
                ≤ Real.log (Real.exp ((Module.finrank ℚ ℚ : ℝ) * elemHeight ((primesFin k : ℚ)⁻¹))) :=
                  Real.log_le_log (Finset.prod_pos fun v _ => by positivity)
                    ((finset_prod_le_finprod_of_one_le T _ (hasFiniteMulSupport_max_one _)
                      fun v => le_max_left _ _).trans finprod_max_one_le_exp)
              _ = elemHeight ((primesFin k : ℚ)⁻¹) := by simp [Real.log_exp]
      _ = 2 * ∑ k : Fin (r + s), elemHeight (primesFin k : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [elemHeight_inv (primesFin k).ne_zero]
          ring
      _ ≤ 2 * sumLogP := by
          gcongr
          rw [Fin.sum_univ_add]
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun i _ => ?_
            have h1 := rat_elemHeight_le (p i : ℚ)
            have hmax : max (((p i : ℚ).num.natAbs : ℝ)) (((p i : ℚ).den : ℝ)) = (p i : ℝ) := by
              simp [Rat.num_natCast, Rat.den_natCast]
              exact_mod_cast (hp i).pos
            rw [hmax] at h1
            simpa [primesFin] using h1
          · refine Finset.sum_le_sum fun j _ => ?_
            have h1 := rat_elemHeight_le (q j : ℚ)
            have hmax : max (((q j : ℚ).num.natAbs : ℝ)) (((q j : ℚ).den : ℝ)) = (q j : ℝ) := by
              simp [Rat.num_natCast, Rat.den_natCast]
              exact_mod_cast (hq j).pos
            rw [hmax] at h1
            simpa [primesFin] using h1
  -- Conclude max m n ≤ B_SUnit / log 2
  have hbound : affineHeight (fun k : Fin (r + s) => (x k : ℚ)) ≤
      sUnitHeightBound (r + s) 1 0 (2 * sumLogP) H := by
    have hdiscr : Real.log |(NumberField.discr ℚ : ℝ)| = 0 := by
      rw [NumberField.discr_rat]
      simp
    have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
    rw [hdiscr, hrank] at hSUnit
    exact hSUnit.trans (sUnitHeightBound_mono_sumLogN (r + s) 1 hT_le hH0)
  let i₀ : Fin r := ⟨0, hr⟩
  let j₀ : Fin s := ⟨0, hs⟩
  have hpair_le : Real.log (max ((q j₀ : ℝ) ^ n) ((p i₀ : ℝ) ^ m)) ≤
      sUnitHeightBound (r + s) 1 0 (2 * sumLogP) H := by
    rw [← rat_affineHeight_prime_pow (hp i₀) (hq j₀) (hpq i₀ j₀) m n,
      affineHeight_pair_eq_elemHeight_div (pow_ne_zero n (Nat.cast_ne_zero.mpr (hq j₀).ne_zero))]
    have hdiv := elemHeight_div_le_affineHeight (fun k => (x k : ℚ))
      (Fin.castAdd s i₀) (Fin.natAdd r j₀) (x (Fin.natAdd r j₀)).ne_zero
    have hreq : (x (Fin.castAdd s i₀) : ℚ) / (x (Fin.natAdd r j₀) : ℚ) =
        (p i₀ : ℚ) ^ m / (q j₀ : ℚ) ^ n := by
      simp [x]
    rw [hreq] at hdiv
    exact hdiv.trans hbound
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_le : (m : ℝ) * Real.log 2 ≤ sUnitHeightBound (r + s) 1 0 (2 * sumLogP) H := by
    have hp2 : (2 : ℝ) ≤ (p i₀ : ℝ) := by exact_mod_cast (hp i₀).two_le
    calc
      (m : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log (p i₀ : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hp2) (Nat.cast_nonneg m)
      _ = Real.log ((p i₀ : ℝ) ^ m) := by rw [Real.log_pow]
      _ ≤ Real.log (max ((q j₀ : ℝ) ^ n) ((p i₀ : ℝ) ^ m)) :=
        Real.log_le_log (by positivity) (le_max_right _ _)
      _ ≤ _ := hpair_le
  have hn_le : (n : ℝ) * Real.log 2 ≤ sUnitHeightBound (r + s) 1 0 (2 * sumLogP) H := by
    have hq2 : (2 : ℝ) ≤ (q j₀ : ℝ) := by exact_mod_cast (hq j₀).two_le
    calc
      (n : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (q j₀ : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hq2) (Nat.cast_nonneg n)
      _ = Real.log ((q j₀ : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (max ((q j₀ : ℝ) ^ n) ((p i₀ : ℝ) ^ m)) :=
        Real.log_le_log (by positivity) (le_max_left _ _)
      _ ≤ _ := hpair_le
  rw [twoRecurrenceBound]
  exact max_le ((le_div_iff₀ hlog2_pos).mpr hm_le) ((le_div_iff₀ hlog2_pos).mpr hn_le)

/-- **Finiteness of Non-Degenerate Two-Recurrence Intersections**:
There are only finitely many non-degenerate pairs `(m, n) : ℕ × ℕ` satisfying
`∑ i, a i * (p i : ℚ) ^ m = ∑ j, b j * (q j : ℚ) ^ n`, with explicit cutoff
`⌊twoRecurrenceBound r s p q a b⌋₊`. -/
theorem two_recurrence_intersection_finite
    (hSub : EffectiveSubspace.Statement)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (p : Fin r → ℕ) (hp : ∀ i : Fin r, (p i).Prime)
    (q : Fin s → ℕ) (hq : ∀ j : Fin s, (q j).Prime)
    (hpq : ∀ i : Fin r, ∀ j : Fin s, p i ≠ q j)
    (a : Fin r → ℚ) (ha : ∀ i : Fin r, a i ≠ 0)
    (b : Fin s → ℚ) (hb : ∀ j : Fin s, b j ≠ 0) :
    Set.Finite {mn : ℕ × ℕ |
      (∑ i : Fin r, a i * (p i : ℚ) ^ mn.1 = ∑ j : Fin s, b j * (q j : ℚ) ^ mn.2) ∧
      (∀ (I₁ : Finset (Fin r)) (I₂ : Finset (Fin s)),
        (I₁.Nonempty ∨ I₂.Nonempty) → ¬ (I₁ = Finset.univ ∧ I₂ = Finset.univ) →
        ∑ i ∈ I₁, a i * (p i : ℚ) ^ mn.1 ≠ ∑ j ∈ I₂, b j * (q j : ℚ) ^ mn.2)} := by
  let N : ℕ := Nat.floor (twoRecurrenceBound r s p q a b)
  refine (Set.finite_Iic (N, N)).subset ?_
  rintro ⟨m, n⟩ ⟨heq, hnd⟩
  have hle := effective_two_recurrence_intersection_bound hSub hr hs p hp q hq hpq a ha b hb m n heq hnd
  have hm : m ≤ N := Nat.le_floor ((le_max_left (m : ℝ) n).trans hle)
  have hn : n ≤ N := Nat.le_floor ((le_max_right (m : ℝ) n).trans hle)
  exact ⟨hm, hn⟩

end TwoRecurrence

end TensorConsequences.EffectiveSUnitEquation
