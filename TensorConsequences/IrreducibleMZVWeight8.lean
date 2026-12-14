module

public import Mathlib
public import TensorConsequences.MZVTranscendence
public import FormalConjecturesProofs.OddZetaConsequences

/-!
# Exact Weight-8 Threshold for Irreducible Multiple Zeta Values & Exponential Dominance

Formalizes the solution to the Euler–Zagier–Broadhurst–Kreimer irreducibility problem
(Family 382, Paper 6: `HoffmanBasis.lean`), reusing `TensorConsequences.MZVTranscendence`
and `FormalConjecturesProofs.OddZetaConsequences`:

1. **Part 1 — Unconditional Stuffle (Harmonic) Product & Single-Zeta Subspace:**
   - `mzv_mul_eq_stuffle` and `mzv_mul_mem_mzvSpace`: unconditionally, for any admissible
     indices `s, t`, $\zeta(s)\zeta(t) \in \mathcal{Z}_{K, \operatorname{wt}(s)+\operatorname{wt}(t)}$
     (for both $K = \mathbb{Q}$ and $K = \overline{\mathbb{Q}}$).
   - `singleZetaPolySpace_le_mzvSpace`: the weight-$w$ subspace `singleZetaPolySpace K w`
     spanned by monomials in $\zeta(2), \zeta(3), \zeta(5), \dots$ satisfies
     `singleZetaPolySpace K w ≤ mzvSpace K w` unconditionally.

2. **Part 2 — Exact Dimension Formula for Single-Zeta Polynomials:**
   - `singleZetaPartitionCount w` counts partitions of $w$ into parts from
     $\{2\} \cup \{2k+3 \mid k \ge 0\}$.
   - Assuming `OAI.AlgebraicIndependentPiOddZeta`, `algebraicIndependent_zetaTwo_oddZeta`
     shows $\zeta(2), \zeta(3), \zeta(5), \dots$ are $\overline{\mathbb{Q}}$-algebraically
     independent, yielding `singleZetaPolySpace_finrank`:
     $\dim_{\overline{\mathbb{Q}}} \operatorname{SingleZeta}_{\overline{\mathbb{Q}}, w} =
      \dim_{\mathbb{Q}} \operatorname{SingleZeta}_{\mathbb{Q}, w} = s_w$.

3. **Part 3 — Exact Reduction for $w \le 7$ & Exact First Irreducible Weight $= 8$:**
   - For $w \le 7$: $s_w = d_w$ (`1, 0, 1, 1, 1, 2, 2, 3`), proving
     `singleZetaPolySpace_eq_mzvSpace_of_le_seven` (over $\overline{\mathbb{Q}}$ and $\mathbb{Q}$).
   - At $w = 8$: $s_8 = 3 < 4 = d_8$, proving `singleZetaPolySpace_lt_mzvSpace_eight` and
     `exists_irreducible_hoffman_weight_eight`: at least one of
     $\zeta(2,3,3), \zeta(3,2,3), \zeta(3,3,2)$ does not belong to
     $\overline{\mathbb{Q}}[\zeta(2), \zeta(3), \zeta(5), \dots] = \overline{\mathbb{Q}}[\pi^2, \zeta(3), \zeta(5), \dots]$
     (and under the MZV parity-disjointness condition against $\pi \cdot \overline{\mathbb{Q}}[\pi^2, \zeta(3), \dots]$,
     does not belong to $\overline{\mathbb{Q}}[\pi, \zeta(3), \zeta(5), \dots]$).

4. **Part 4 — Exponential Dominance of Irreducible MZVs:**
   - Unconditional elementary bound $s_w \le p(w) \le \exp(3\sqrt{w})$ combined with
     $d_w \ge \rho^{-4} \rho^w$ gives `singleZetaPartitionCount_div_zagierDim_tendsto_zero`:
     $s_w / d_w \to 0$ as $w \to \infty$.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.IrreducibleMZVWeight8

open Complex Filter Topology
open TensorConsequences.MZVTranscendence
open scoped Nat

namespace OAI

/-- Algebraic independence of $\pi, \zeta(3), \zeta(5), \dots$ over $\overline{\mathbb{Q}}$
(matching `FormalConjecturesProofs.AlgebraicIndependentPiOddZeta`). -/
abbrev AlgebraicIndependentPiOddZeta : Prop :=
  FormalConjecturesProofs.AlgebraicIndependentPiOddZeta

end OAI

/-! ## Part 1: Unconditional Stuffle Product & Single-Zeta Subspace -/

section StuffleProduct

/-- Combinatorial stuffle (harmonic shuffle) product of two MZV index lists. -/
def stuffle : List ℕ → List ℕ → List (List ℕ)
  | [], t => [t]
  | a :: s', [] => [a :: s']
  | a :: s', b :: t' =>
      (stuffle s' (b :: t')).map (a :: ·) ++
      (stuffle (a :: s') t').map (b :: ·) ++
      (stuffle s' t').map ((a + b) :: ·)

lemma stuffle_nil_left (t : List ℕ) : stuffle [] t = [t] := by
  simp [stuffle]

lemma stuffle_nil_right (s : List ℕ) : stuffle s [] = [s] := by
  cases s <;> simp [stuffle]

lemma stuffle_cons_cons (a b : ℕ) (s' t' : List ℕ) :
    stuffle (a :: s') (b :: t') =
      (stuffle s' (b :: t')).map (a :: ·) ++
      (stuffle (a :: s') t').map (b :: ·) ++
      (stuffle s' t').map ((a + b) :: ·) := by
  simp [stuffle]

lemma isAdmissible_tail {a : ℕ} {s' : List ℕ} (h : IsAdmissible (a :: s')) :
    IsAdmissible s' := by
  refine ⟨fun x hx => h.1 x (by simp [hx]), fun hne => ?_⟩
  have hne' : (a :: s') ≠ [] := List.cons_ne_nil _ _
  have hgl : (a :: s').getLast hne' = s'.getLast hne := List.getLast_cons hne
  rw [← hgl]
  exact h.2 hne'

lemma stuffle_ne_nil_of_ne_nil {s t u : List ℕ} (h : s ≠ [] ∨ t ≠ [])
    (hu : u ∈ stuffle s t) : u ≠ [] := by
  match s, t with
  | [], [] =>
    rcases h with h1 | h2 <;> exact absurd rfl (by assumption)
  | [], b :: t' =>
    rw [stuffle_nil_left, List.mem_singleton] at hu
    subst hu
    exact List.cons_ne_nil _ _
  | a :: s', [] =>
    rw [stuffle_nil_right, List.mem_singleton] at hu
    subst hu
    exact List.cons_ne_nil _ _
  | a :: s', b :: t' =>
    rw [stuffle_cons_cons, List.mem_append, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
      exact List.cons_ne_nil _ _
    · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
      exact List.cons_ne_nil _ _
    · rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
      exact List.cons_ne_nil _ _

lemma mzvWeight_of_mem_stuffle {s t u : List ℕ} (hu : u ∈ stuffle s t) :
    mzvWeight u = mzvWeight s + mzvWeight t := by
  match s, t with
  | [], t =>
    rw [stuffle_nil_left, List.mem_singleton] at hu
    subst hu
    simp [mzvWeight]
  | a :: s', [] =>
    rw [stuffle_nil_right, List.mem_singleton] at hu
    subst hu
    simp [mzvWeight]
  | a :: s', b :: t' =>
    rw [stuffle_cons_cons, List.mem_append, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      have ih := mzvWeight_of_mem_stuffle hv
      simp only [mzvWeight, List.sum_cons] at ih ⊢
      omega
    · rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      have ih := mzvWeight_of_mem_stuffle hv
      simp only [mzvWeight, List.sum_cons] at ih ⊢
      omega
    · rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      have ih := mzvWeight_of_mem_stuffle hv
      simp only [mzvWeight, List.sum_cons] at ih ⊢
      omega
termination_by s.length + t.length

lemma isAdmissible_of_mem_stuffle {s t u : List ℕ} (hs : IsAdmissible s) (ht : IsAdmissible t)
    (hu : u ∈ stuffle s t) : IsAdmissible u := by
  match s, t with
  | [], t =>
    rw [stuffle_nil_left, List.mem_singleton] at hu
    rwa [hu]
  | a :: s', [] =>
    rw [stuffle_nil_right, List.mem_singleton] at hu
    rwa [hu]
  | a :: s', b :: t' =>
    have hs' := isAdmissible_tail hs
    have ht' := isAdmissible_tail ht
    have ha : 1 ≤ a := hs.1 a (by simp)
    have hb : 1 ≤ b := ht.1 b (by simp)
    rw [stuffle_cons_cons, List.mem_append, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      have hv_adm := isAdmissible_of_mem_stuffle hs' ht hv
      have hv_ne : v ≠ [] := stuffle_ne_nil_of_ne_nil (Or.inr (List.cons_ne_nil _ _)) hv
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxv
        · exact ha
        · exact hv_adm.1 x hxv
      · rw [List.getLast_cons hv_ne]
        exact hv_adm.2 hv_ne
    · rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      have hv_adm := isAdmissible_of_mem_stuffle hs ht' hv
      have hv_ne : v ≠ [] := stuffle_ne_nil_of_ne_nil (Or.inl (List.cons_ne_nil _ _)) hv
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxv
        · exact hb
        · exact hv_adm.1 x hxv
      · rw [List.getLast_cons hv_ne]
        exact hv_adm.2 hv_ne
    · rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      have hv_adm := isAdmissible_of_mem_stuffle hs' ht' hv
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxv
        · omega
        · exact hv_adm.1 x hxv
      · by_cases hv_nil : v = []
        · subst hv_nil
          simp only [List.getLast_singleton]
          omega
        · rw [List.getLast_cons hv_nil]
          exact hv_adm.2 hv_nil
termination_by s.length + t.length

abbrev ShiftedIdx (M : ℕ) (s : List ℕ) : Type :=
  {n : Fin s.length → ℕ // StrictMono n ∧ ∀ i, M ≤ n i}

/-- Tail-shifted multiple zeta series starting at index `≥ M`. -/
def mzvShifted (M : ℕ) (s : List ℕ) : ℝ :=
  ∑' n : ShiftedIdx M s, mzvTerm s n.1

private lemma mzvTerm_nonneg' (s : List ℕ) (n : Fin s.length → ℕ) : 0 ≤ mzvTerm s n := by
  unfold mzvTerm
  exact Finset.prod_nonneg fun _ _ => by positivity

private lemma mzvShifted_summable (M : ℕ) {s : List ℕ} (hs : IsAdmissible s) :
    Summable (fun n : ShiftedIdx M s => mzvTerm s n.1) := by
  let f : ShiftedIdx M s → {n : Fin s.length → ℕ // StrictMono n} := fun n => ⟨n.1, n.2.1⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun x : {n : Fin s.length → ℕ // StrictMono n} => x.1) h)
  have hfun : (fun n : ShiftedIdx M s => mzvTerm s n.1) =
      (fun n : {n : Fin s.length → ℕ // StrictMono n} => mzvTerm s n.1) ∘ f := rfl
  rw [hfun]
  exact Summable.comp_injective (mzv_summable hs) hf

private lemma mzvShifted_nil (M : ℕ) : mzvShifted M [] = 1 := by
  unfold mzvShifted mzvTerm
  let n0 : ShiftedIdx M [] := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have huniq : ∀ n : ShiftedIdx M [], n = n0 := fun ⟨_, _⟩ =>
    Subtype.ext (funext fun i => Fin.elim0 i)
  rw [tsum_eq_single n0 (fun n hn => absurd (huniq n) hn)]
  simp

private lemma mzvShifted_zero (s : List ℕ) : mzvShifted 0 s = mzvReal s := by
  unfold mzvShifted mzvReal
  let e : ShiftedIdx 0 s ≃ {n : Fin s.length → ℕ // StrictMono n} :=
    { toFun := fun n => ⟨n.1, n.2.1⟩
      invFun := fun n => ⟨n.1, n.2, fun _ => Nat.zero_le _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Equiv.tsum_eq e (fun n => mzvTerm s n.1)

private def splitFirstEquiv (M a : ℕ) (s' : List ℕ) :
    ShiftedIdx M (a :: s') ≃ Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' where
  toFun n :=
    ⟨⟨n.1 0, n.2.2 0⟩,
      ⟨fun i => n.1 i.succ,
        fun _ _ hij => n.2.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun i => n.2.1 (Fin.succ_pos i)⟩⟩
  invFun p :=
    ⟨Fin.cons p.1.1 p.2.1,
      by
        intro i j hij
        refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i j hij
        · refine Fin.cases (fun h0 => absurd h0 (lt_irrefl _)) (fun j' _ => ?_) j hij
          simpa using Nat.lt_of_succ_le (p.2.2.2 j')
        · refine Fin.cases (fun h0 => absurd h0 (Fin.not_lt_zero _)) (fun j' h => ?_) j hij
          exact p.2.2.1 (Fin.succ_lt_succ_iff.mp h),
      by
        intro i
        refine Fin.cases ?_ ?_ i
        · exact p.1.2
        · intro i'
          exact le_trans p.1.2 (Nat.le_of_succ_le (p.2.2.2 i'))⟩
  left_inv n := Subtype.ext (funext (Fin.cases rfl (fun _ => rfl)))
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨n', hn'⟩⟩
    rfl

private lemma mzvTerm_cons (a : ℕ) (s' : List ℕ) (k : ℕ) (n' : Fin s'.length → ℕ) :
    mzvTerm (a :: s') (Fin.cons k n') = ((k + 1 : ℝ) ^ a)⁻¹ * mzvTerm s' n' := by
  simp only [mzvTerm, List.length_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

private lemma mzvShifted_cons (M a : ℕ) (s' : List ℕ) (hs : IsAdmissible (a :: s')) :
    mzvShifted M (a :: s') =
      ∑' k : {k : ℕ // M ≤ k}, ((k.1 + 1 : ℝ) ^ a)⁻¹ * mzvShifted (k.1 + 1) s' := by
  unfold mzvShifted
  have hsum := mzvShifted_summable M hs
  have heq1 : (∑' n : ShiftedIdx M (a :: s'), mzvTerm (a :: s') n.1) =
      ∑' p : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s',
        mzvTerm (a :: s') ((splitFirstEquiv M a s').symm p).1 :=
    ((splitFirstEquiv M a s').symm.tsum_eq
      (fun n : ShiftedIdx M (a :: s') => mzvTerm (a :: s') n.1)).symm
  have hsum_sig : Summable (fun p : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' =>
      mzvTerm (a :: s') ((splitFirstEquiv M a s').symm p).1) := by
    have hfun : (fun p : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' =>
        mzvTerm (a :: s') ((splitFirstEquiv M a s').symm p).1) =
        (fun n : ShiftedIdx M (a :: s') => mzvTerm (a :: s') n.1) ∘
          (splitFirstEquiv M a s').symm := rfl
    rw [hfun]
    exact Summable.comp_injective hsum (splitFirstEquiv M a s').symm.injective
  have hsub : ∀ k : {k : ℕ // M ≤ k}, Summable (fun n' : ShiftedIdx (k.1 + 1) s' =>
      mzvTerm (a :: s') ((splitFirstEquiv M a s').symm ⟨k, n'⟩).1) := fun k => by
    have hfun : (fun n' : ShiftedIdx (k.1 + 1) s' =>
        mzvTerm (a :: s') ((splitFirstEquiv M a s').symm ⟨k, n'⟩).1) =
        (fun p : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' =>
          mzvTerm (a :: s') ((splitFirstEquiv M a s').symm p).1) ∘ Sigma.mk k := rfl
    rw [hfun]
    exact Summable.comp_injective hsum_sig sigma_mk_injective
  have hsig : (∑' p : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s',
      mzvTerm (a :: s') ((splitFirstEquiv M a s').symm p).1) =
      ∑' k : {k : ℕ // M ≤ k}, ∑' n' : ShiftedIdx (k.1 + 1) s',
        mzvTerm (a :: s') ((splitFirstEquiv M a s').symm ⟨k, n'⟩).1 :=
    hsum_sig.tsum_sigma' hsub
  rw [heq1, hsig]
  refine tsum_congr fun k => ?_
  have hterm : (fun n' : ShiftedIdx (k.1 + 1) s' =>
      mzvTerm (a :: s') ((splitFirstEquiv M a s').symm ⟨k, n'⟩).1) =
      fun n' : ShiftedIdx (k.1 + 1) s' => ((k.1 + 1 : ℝ) ^ a)⁻¹ * mzvTerm s' n'.1 := by
    ext n'
    exact mzvTerm_cons a s' k.1 n'.1
  rw [hterm]
  exact tsum_mul_left

private lemma mzvShifted_cons_summable (M a : ℕ) (s' : List ℕ) (hs : IsAdmissible (a :: s')) :
    Summable (fun k : {k : ℕ // M ≤ k} => ((k.1 + 1 : ℝ) ^ a)⁻¹ * mzvShifted (k.1 + 1) s') := by
  have hsum := mzvShifted_summable M hs
  have hsum_sig : Summable (fun p : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' =>
      mzvTerm (a :: s') ((splitFirstEquiv M a s').symm p).1) := by
    have hfun : (fun p : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' =>
        mzvTerm (a :: s') ((splitFirstEquiv M a s').symm p).1) =
        (fun n : ShiftedIdx M (a :: s') => mzvTerm (a :: s') n.1) ∘
          (splitFirstEquiv M a s').symm := rfl
    rw [hfun]
    exact Summable.comp_injective hsum (splitFirstEquiv M a s').symm.injective
  refine (hsum_sig.sigma).congr fun k => ?_
  have hterm : (fun n' : ShiftedIdx (k.1 + 1) s' =>
      mzvTerm (a :: s') ((splitFirstEquiv M a s').symm ⟨k, n'⟩).1) =
      fun n' : ShiftedIdx (k.1 + 1) s' => ((k.1 + 1 : ℝ) ^ a)⁻¹ * mzvTerm s' n'.1 := by
    ext n'
    exact mzvTerm_cons a s' k.1 n'.1
  rw [hterm]
  exact tsum_mul_left

private lemma tsum_list_map_eq_sum {α : Type*} (l : List (List ℕ))
    (g : List ℕ → α → ℝ) (hg : ∀ u ∈ l, Summable (g u)) :
    (∑' x : α, (l.map (fun u => g u x)).sum) = (l.map (fun u => ∑' x : α, g u x)).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hu : Summable (g u) := hg u (by simp)
    have hl : ∀ v ∈ l, Summable (g v) := fun v hv => hg v (by simp [hv])
    have hl_sum : Summable (fun x => (l.map (fun v => g v x)).sum) := by
      clear ih hu hg
      induction l with
      | nil => simp
      | cons v l' ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact (hl v (by simp)).add (ih' (fun w hw => hl w (by simp [hw])))
    rw [hu.tsum_add hl_sum, ih hl]

private def prodPartitionEquiv (M a b : ℕ) (s' t' : List ℕ) :
    (ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t')) ≃
      ({p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 < p.2.1 0} ⊕
       {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.2.1 0 < p.1.1 0}) ⊕
       {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 = p.2.1 0} where
  toFun p :=
    if h1 : p.1.1 0 < p.2.1 0 then Sum.inl (Sum.inl ⟨p, h1⟩)
    else if h2 : p.2.1 0 < p.1.1 0 then Sum.inl (Sum.inr ⟨p, h2⟩)
    else Sum.inr ⟨p, le_antisymm (not_lt.mp h2) (not_lt.mp h1)⟩
  invFun
    | Sum.inl (Sum.inl p) => p.1
    | Sum.inl (Sum.inr p) => p.1
    | Sum.inr p => p.1
  left_inv p := by
    by_cases h1 : p.1.1 0 < p.2.1 0
    · simp [h1]
    · by_cases h2 : p.2.1 0 < p.1.1 0
      · simp [h1, h2]
      · simp [h1, h2]
  right_inv x := by
    rcases x with (⟨p, h1⟩ | ⟨p, h2⟩) | ⟨p, heq⟩
    · simp [h1]
    · have h1 : ¬ p.1.1 0 < p.2.1 0 := not_lt.mpr h2.le
      simp [h1, h2]
    · have h1 : ¬ p.1.1 0 < p.2.1 0 := not_lt.mpr heq.ge
      have h2 : ¬ p.2.1 0 < p.1.1 0 := not_lt.mpr heq.le
      simp [h1, h2]

private def ltLeftEquiv (M a b : ℕ) (s' t' : List ℕ) :
    {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 < p.2.1 0} ≃
      Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t') where
  toFun p :=
    ⟨⟨p.1.1.1 0, p.1.1.2.2 0⟩,
      ⟨fun i => p.1.1.1 i.succ, fun _ _ hij => p.1.1.2.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun i => p.1.1.2.1 (Fin.succ_pos i)⟩,
      ⟨p.1.2.1, p.1.2.2.1, fun j =>
        le_trans (Nat.succ_le_of_lt p.2) (p.1.2.2.1.monotone (Fin.zero_le j))⟩⟩
  invFun q :=
    ⟨(⟨Fin.cons q.1.1 q.2.1.1,
        by
          intro i j hij
          refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i j hij
          · refine Fin.cases (fun h0 => absurd h0 (lt_irrefl _)) (fun j' _ => ?_) j hij
            simpa using Nat.lt_of_succ_le (q.2.1.2.2 j')
          · refine Fin.cases (fun h0 => absurd h0 (Fin.not_lt_zero _)) (fun j' h => ?_) j hij
            exact q.2.1.2.1 (Fin.succ_lt_succ_iff.mp h),
        by
          intro i
          refine Fin.cases ?_ ?_ i
          · exact q.1.2
          · intro i'; exact le_trans q.1.2 (Nat.le_of_succ_le (q.2.1.2.2 i'))⟩,
      ⟨q.2.2.1, q.2.2.2.1, fun j => le_trans q.1.2 (Nat.le_of_succ_le (q.2.2.2.2 j))⟩),
      by simpa using Nat.lt_of_succ_le (q.2.2.2.2 0)⟩
  left_inv p := by
    rcases p with ⟨⟨n, m⟩, hlt⟩
    ext1
    refine Prod.ext (Subtype.ext (funext (Fin.cases (by simp) (fun _ => by simp)))) rfl
  right_inv q := by
    rcases q with ⟨⟨k, hk⟩, ⟨n', hn'⟩, ⟨m, hm⟩⟩
    rfl

private def ltRightEquiv (M a b : ℕ) (s' t' : List ℕ) :
    {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.2.1 0 < p.1.1 0} ≃
      Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t' where
  toFun p :=
    ⟨⟨p.1.2.1 0, p.1.2.2.2 0⟩,
      ⟨p.1.1.1, p.1.1.2.1, fun i =>
        le_trans (Nat.succ_le_of_lt p.2) (p.1.1.2.1.monotone (Fin.zero_le i))⟩,
      ⟨fun j => p.1.2.1 j.succ, fun _ _ hij => p.1.2.2.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun j => p.1.2.2.1 (Fin.succ_pos j)⟩⟩
  invFun q :=
    ⟨(⟨q.2.1.1, q.2.1.2.1, fun i => le_trans q.1.2 (Nat.le_of_succ_le (q.2.1.2.2 i))⟩,
      ⟨Fin.cons q.1.1 q.2.2.1,
        by
          intro i j hij
          refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i j hij
          · refine Fin.cases (fun h0 => absurd h0 (lt_irrefl _)) (fun j' _ => ?_) j hij
            simpa using Nat.lt_of_succ_le (q.2.2.2.2 j')
          · refine Fin.cases (fun h0 => absurd h0 (Fin.not_lt_zero _)) (fun j' h => ?_) j hij
            exact q.2.2.2.1 (Fin.succ_lt_succ_iff.mp h),
        by
          intro j
          refine Fin.cases ?_ ?_ j
          · exact q.1.2
          · intro j'; exact le_trans q.1.2 (Nat.le_of_succ_le (q.2.2.2.2 j'))⟩),
      by simpa using Nat.lt_of_succ_le (q.2.1.2.2 0)⟩
  left_inv p := by
    rcases p with ⟨⟨n, m⟩, hlt⟩
    ext1
    refine Prod.ext rfl (Subtype.ext (funext (Fin.cases (by simp) (fun _ => by simp))))
  right_inv q := by
    rcases q with ⟨⟨k, hk⟩, ⟨n, hn⟩, ⟨m', hm'⟩⟩
    rfl

private def eqZeroEquiv (M a b : ℕ) (s' t' : List ℕ) :
    {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 = p.2.1 0} ≃
      Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t' where
  toFun p :=
    ⟨⟨p.1.1.1 0, p.1.1.2.2 0⟩,
      ⟨fun i => p.1.1.1 i.succ, fun _ _ hij => p.1.1.2.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun i => p.1.1.2.1 (Fin.succ_pos i)⟩,
      ⟨fun j => p.1.2.1 j.succ, fun _ _ hij => p.1.2.2.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun j => lt_of_eq_of_lt p.2 (p.1.2.2.1 (Fin.succ_pos j))⟩⟩
  invFun q :=
    ⟨(⟨Fin.cons q.1.1 q.2.1.1,
        by
          intro i j hij
          refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i j hij
          · refine Fin.cases (fun h0 => absurd h0 (lt_irrefl _)) (fun j' _ => ?_) j hij
            simpa using Nat.lt_of_succ_le (q.2.1.2.2 j')
          · refine Fin.cases (fun h0 => absurd h0 (Fin.not_lt_zero _)) (fun j' h => ?_) j hij
            exact q.2.1.2.1 (Fin.succ_lt_succ_iff.mp h),
        by
          intro i
          refine Fin.cases ?_ ?_ i
          · exact q.1.2
          · intro i'; exact le_trans q.1.2 (Nat.le_of_succ_le (q.2.1.2.2 i'))⟩,
      ⟨Fin.cons q.1.1 q.2.2.1,
        by
          intro i j hij
          refine Fin.cases (fun j hij => ?_) (fun i' j hij => ?_) i j hij
          · refine Fin.cases (fun h0 => absurd h0 (lt_irrefl _)) (fun j' _ => ?_) j hij
            simpa using Nat.lt_of_succ_le (q.2.2.2.2 j')
          · refine Fin.cases (fun h0 => absurd h0 (Fin.not_lt_zero _)) (fun j' h => ?_) j hij
            exact q.2.2.2.1 (Fin.succ_lt_succ_iff.mp h),
        by
          intro j
          refine Fin.cases ?_ ?_ j
          · exact q.1.2
          · intro j'; exact le_trans q.1.2 (Nat.le_of_succ_le (q.2.2.2.2 j'))⟩),
      rfl⟩
  left_inv p := by
    rcases p with ⟨⟨n, m⟩, heq⟩
    ext1
    refine Prod.ext (Subtype.ext (funext (Fin.cases (by simp) (fun _ => by simp))))
      (Subtype.ext (funext (Fin.cases (by simpa using heq) (fun _ => by simp))))
  right_inv q := by
    rcases q with ⟨⟨k, hk⟩, ⟨n', hn'⟩, ⟨m', hm'⟩⟩
    rfl

@[irreducible]
private def shiftedTerm (M : ℕ) (s : List ℕ) (n : ShiftedIdx M s) : ℝ := mzvTerm s n.1

private lemma shiftedTerm_eq (M : ℕ) (s : List ℕ) (n : ShiftedIdx M s) :
    shiftedTerm M s n = mzvTerm s n.1 := by
  unfold shiftedTerm; rfl

private lemma shiftedTerm_nonneg (M : ℕ) (s : List ℕ) (n : ShiftedIdx M s) :
    0 ≤ shiftedTerm M s n := by
  rw [shiftedTerm_eq]
  exact mzvTerm_nonneg' s n.1

private lemma mzvShifted_eq_tsum_shiftedTerm (M : ℕ) (s : List ℕ) :
    mzvShifted M s = ∑' n : ShiftedIdx M s, shiftedTerm M s n := by
  unfold mzvShifted
  exact tsum_congr fun n => (shiftedTerm_eq M s n).symm

private lemma shiftedTerm_summable (M : ℕ) {s : List ℕ} (hs : IsAdmissible s) :
    Summable (shiftedTerm M s) := by
  let f : ShiftedIdx M s → {n : Fin s.length → ℕ // StrictMono n} := fun n => ⟨n.1, n.2.1⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun x : {n : Fin s.length → ℕ // StrictMono n} => x.1) h)
  have hfun : shiftedTerm M s =
      (fun n : {n : Fin s.length → ℕ // StrictMono n} => mzvTerm s n.1) ∘ f := by
    ext n; exact shiftedTerm_eq M s n
  rw [hfun]
  exact Summable.comp_injective (mzv_summable hs) hf

private lemma shiftedTerm_mul_summable (M : ℕ) {s t : List ℕ}
    (hs : IsAdmissible s) (ht : IsAdmissible t) :
    Summable (fun p : ShiftedIdx M s × ShiftedIdx M t =>
      shiftedTerm M s p.1 * shiftedTerm M t p.2) :=
  (shiftedTerm_summable M hs).mul_of_nonneg (shiftedTerm_summable M ht)
    (shiftedTerm_nonneg M s) (shiftedTerm_nonneg M t)

private lemma shiftedTerm_tsum_mul_tsum (M : ℕ) {s t : List ℕ}
    (hs : IsAdmissible s) (ht : IsAdmissible t) :
    mzvShifted M s * mzvShifted M t =
      ∑' p : ShiftedIdx M s × ShiftedIdx M t, shiftedTerm M s p.1 * shiftedTerm M t p.2 := by
  rw [mzvShifted_eq_tsum_shiftedTerm M s, mzvShifted_eq_tsum_shiftedTerm M t]
  exact (shiftedTerm_summable M hs).tsum_mul_tsum (shiftedTerm_summable M ht)
    (shiftedTerm_mul_summable M hs ht)

private lemma mzvShifted_mul_split (M a b : ℕ) (s' t' : List ℕ)
    (hs : IsAdmissible (a :: s')) (ht : IsAdmissible (b :: t')) :
    (∑' p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t'),
        shiftedTerm M (a :: s') p.1 * shiftedTerm M (b :: t') p.2) =
      (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 < p.2.1 0},
        shiftedTerm M (a :: s') p.1.1 * shiftedTerm M (b :: t') p.1.2) +
      (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.2.1 0 < p.1.1 0},
        shiftedTerm M (a :: s') p.1.1 * shiftedTerm M (b :: t') p.1.2) +
      (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 = p.2.1 0},
        shiftedTerm M (a :: s') p.1.1 * shiftedTerm M (b :: t') p.1.2) := by
  have hsum_prod := shiftedTerm_mul_summable M hs ht
  let e := prodPartitionEquiv M a b s' t'
  let gProd : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') → ℝ :=
    fun p => shiftedTerm M (a :: s') p.1 * shiftedTerm M (b :: t') p.2
  have hsum_part : Summable (fun x => gProd (e.symm x)) := by
    have hfun : (fun x => gProd (e.symm x)) = gProd ∘ e.symm := rfl
    rw [hfun]
    exact Summable.comp_injective hsum_prod e.symm.injective
  have he_eq : (∑' p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t'), gProd p) =
      ∑' x, gProd (e.symm x) := (e.symm.tsum_eq gProd).symm
  have h12 : Summable (fun x => gProd (e.symm (Sum.inl x))) := by
    have hfun : (fun x => gProd (e.symm (Sum.inl x))) =
        (fun x => gProd (e.symm x)) ∘ Sum.inl := rfl
    rw [hfun]
    exact Summable.comp_injective hsum_part Sum.inl_injective
  have h3 : Summable (fun x => gProd (e.symm (Sum.inr x))) := by
    have hfun : (fun x => gProd (e.symm (Sum.inr x))) =
        (fun x => gProd (e.symm x)) ∘ Sum.inr := rfl
    rw [hfun]
    exact Summable.comp_injective hsum_part Sum.inr_injective
  have h1 : Summable (fun x => gProd (e.symm (Sum.inl (Sum.inl x)))) := by
    have hfun : (fun x => gProd (e.symm (Sum.inl (Sum.inl x)))) =
        (fun x => gProd (e.symm (Sum.inl x))) ∘ Sum.inl := rfl
    rw [hfun]
    exact Summable.comp_injective h12 Sum.inl_injective
  have h2 : Summable (fun x => gProd (e.symm (Sum.inl (Sum.inr x)))) := by
    have hfun : (fun x => gProd (e.symm (Sum.inl (Sum.inr x)))) =
        (fun x => gProd (e.symm (Sum.inl x))) ∘ Sum.inr := rfl
    rw [hfun]
    exact Summable.comp_injective h12 Sum.inr_injective
  have hs12 : (∑' x, gProd (e.symm x)) =
      (∑' x, gProd (e.symm (Sum.inl x))) + (∑' x, gProd (e.symm (Sum.inr x))) :=
    h12.tsum_sum h3
  have hs1 : (∑' x, gProd (e.symm (Sum.inl x))) =
      (∑' x, gProd (e.symm (Sum.inl (Sum.inl x)))) +
      (∑' x, gProd (e.symm (Sum.inl (Sum.inr x)))) :=
    h1.tsum_sum h2
  rw [he_eq, hs12, hs1]
  rfl

private lemma mzvShifted_mul_branch1 (M a b : ℕ) (s' t' : List ℕ)
    (hs : IsAdmissible (a :: s')) (ht : IsAdmissible (b :: t'))
    (hIH : ∀ k : {k : ℕ // M ≤ k},
      mzvShifted (k.1 + 1) s' * mzvShifted (k.1 + 1) (b :: t') =
        ((stuffle s' (b :: t')).map (mzvShifted (k.1 + 1))).sum) :
    (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 < p.2.1 0},
        shiftedTerm M (a :: s') p.1.1 * shiftedTerm M (b :: t') p.1.2) =
      ((stuffle s' (b :: t')).map (fun u => mzvShifted M (a :: u))).sum := by
  have hs' : IsAdmissible s' := isAdmissible_tail hs
  have hsum_prod := shiftedTerm_mul_summable M hs ht
  let gProd : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') → ℝ :=
    fun p => shiftedTerm M (a :: s') p.1 * shiftedTerm M (b :: t') p.2
  let e1 := ltLeftEquiv M a b s' t'
  have hs1 : Summable (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
      p.1.1 0 < p.2.1 0} => gProd p.1) := by
    have hfun : (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
        p.1.1 0 < p.2.1 0} => gProd p.1) = gProd ∘ Subtype.val := rfl
    rw [hfun]
    exact Summable.comp_injective hsum_prod Subtype.val_injective
  have hs1_sig : Summable (fun q : Σ k : {k : ℕ // M ≤ k},
      ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t') =>
      gProd (e1.symm q).1) := by
    have hfun : (fun q : Σ k : {k : ℕ // M ≤ k},
        ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t') =>
        gProd (e1.symm q).1) = (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
          p.1.1 0 < p.2.1 0} => gProd p.1) ∘ e1.symm := rfl
    rw [hfun]
    exact Summable.comp_injective hs1 e1.symm.injective
  have hs1_sub : ∀ k : {k : ℕ // M ≤ k},
      Summable (fun q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t') =>
        gProd (e1.symm ⟨k, q⟩).1) := fun k => by
    have hfun : (fun q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t') =>
        gProd (e1.symm ⟨k, q⟩).1) =
        (fun q : Σ k : {k : ℕ // M ≤ k},
          ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t') =>
          gProd (e1.symm q).1) ∘ Sigma.mk k := rfl
    rw [hfun]
    exact Summable.comp_injective hs1_sig sigma_mk_injective
  have he1_eq : (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 < p.2.1 0},
      gProd p.1) =
      ∑' q : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t'),
        gProd (e1.symm q).1 :=
    (e1.symm.tsum_eq (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
      p.1.1 0 < p.2.1 0} => gProd p.1)).symm
  have hsig1 : (∑' q : Σ k : {k : ℕ // M ≤ k},
      ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t'), gProd (e1.symm q).1) =
      ∑' k : {k : ℕ // M ≤ k}, ∑' q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t'),
        gProd (e1.symm ⟨k, q⟩).1 :=
    hs1_sig.tsum_sigma' hs1_sub
  change (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 < p.2.1 0},
      gProd p.1) = _
  rw [he1_eq, hsig1]
  have hfib : ∀ k : {k : ℕ // M ≤ k},
      (∑' q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t'),
        gProd (e1.symm ⟨k, q⟩).1) =
        ((k.1 + 1 : ℝ) ^ a)⁻¹ *
          ((stuffle s' (b :: t')).map (mzvShifted (k.1 + 1))).sum := by
    intro k
    have hcongr : (fun q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) (b :: t') =>
        gProd (e1.symm ⟨k, q⟩).1) =
        fun q => ((k.1 + 1 : ℝ) ^ a)⁻¹ *
          (shiftedTerm (k.1 + 1) s' q.1 * shiftedTerm (k.1 + 1) (b :: t') q.2) := by
      ext ⟨n', m⟩
      dsimp [gProd, e1, ltLeftEquiv]
      rw [shiftedTerm_eq, shiftedTerm_eq, shiftedTerm_eq, shiftedTerm_eq, mzvTerm_cons, mul_assoc]
    rw [hcongr, tsum_mul_left, ← shiftedTerm_tsum_mul_tsum (k.1 + 1) hs' ht]
    exact congrArg (((k.1 + 1 : ℝ) ^ a)⁻¹ * ·) (hIH k)
  simp_rw [hfib]
  have hdist : ∀ k : {k : ℕ // M ≤ k},
      ((k.1 + 1 : ℝ) ^ a)⁻¹ * ((stuffle s' (b :: t')).map (mzvShifted (k.1 + 1))).sum =
        ((stuffle s' (b :: t')).map (fun u =>
          ((k.1 + 1 : ℝ) ^ a)⁻¹ * mzvShifted (k.1 + 1) u)).sum := by
    intro k
    clear hfib hs1_sig hs1 hs1_sub hIH
    induction stuffle s' (b :: t') with
    | nil => simp
    | cons u l ih => simp [mul_add, ih]
  simp_rw [hdist]
  rw [tsum_list_map_eq_sum]
  · refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    have hu_adm : IsAdmissible (a :: u) := by
      have hu' : IsAdmissible u := isAdmissible_of_mem_stuffle hs' ht hu
      have hne : u ≠ [] := stuffle_ne_nil_of_ne_nil (Or.inr (List.cons_ne_nil _ _)) hu
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with hxa | hxu
        · rw [hxa]; exact hs.1 a (by simp)
        · exact hu'.1 x hxu
      · rw [List.getLast_cons hne]
        exact hu'.2 hne
    exact (mzvShifted_cons M a u hu_adm).symm
  · intro u hu
    have hu_adm : IsAdmissible (a :: u) := by
      have hu' : IsAdmissible u := isAdmissible_of_mem_stuffle hs' ht hu
      have hne : u ≠ [] := stuffle_ne_nil_of_ne_nil (Or.inr (List.cons_ne_nil _ _)) hu
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with hxa | hxu
        · rw [hxa]; exact hs.1 a (by simp)
        · exact hu'.1 x hxu
      · rw [List.getLast_cons hne]
        exact hu'.2 hne
    exact mzvShifted_cons_summable M a u hu_adm

private lemma mzvShifted_mul_branch2 (M a b : ℕ) (s' t' : List ℕ)
    (hs : IsAdmissible (a :: s')) (ht : IsAdmissible (b :: t'))
    (hIH : ∀ k : {k : ℕ // M ≤ k},
      mzvShifted (k.1 + 1) (a :: s') * mzvShifted (k.1 + 1) t' =
        ((stuffle (a :: s') t').map (mzvShifted (k.1 + 1))).sum) :
    (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.2.1 0 < p.1.1 0},
        shiftedTerm M (a :: s') p.1.1 * shiftedTerm M (b :: t') p.1.2) =
      ((stuffle (a :: s') t').map (fun u => mzvShifted M (b :: u))).sum := by
  have ht' : IsAdmissible t' := isAdmissible_tail ht
  have hsum_prod := shiftedTerm_mul_summable M hs ht
  let gProd : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') → ℝ :=
    fun p => shiftedTerm M (a :: s') p.1 * shiftedTerm M (b :: t') p.2
  let e2 := ltRightEquiv M a b s' t'
  have hs2 : Summable (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
      p.2.1 0 < p.1.1 0} => gProd p.1) := by
    have hfun : (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
        p.2.1 0 < p.1.1 0} => gProd p.1) = gProd ∘ Subtype.val := rfl
    rw [hfun]
    exact Summable.comp_injective hsum_prod Subtype.val_injective
  have hs2_sig : Summable (fun q : Σ k : {k : ℕ // M ≤ k},
      ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t' =>
      gProd (e2.symm q).1) := by
    have hfun : (fun q : Σ k : {k : ℕ // M ≤ k},
        ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t' =>
        gProd (e2.symm q).1) = (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
          p.2.1 0 < p.1.1 0} => gProd p.1) ∘ e2.symm := rfl
    rw [hfun]
    exact Summable.comp_injective hs2 e2.symm.injective
  have hs2_sub : ∀ k : {k : ℕ // M ≤ k},
      Summable (fun q : ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t' =>
        gProd (e2.symm ⟨k, q⟩).1) := fun k => by
    have hfun : (fun q : ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t' =>
        gProd (e2.symm ⟨k, q⟩).1) =
        (fun q : Σ k : {k : ℕ // M ≤ k},
          ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t' =>
          gProd (e2.symm q).1) ∘ Sigma.mk k := rfl
    rw [hfun]
    exact Summable.comp_injective hs2_sig sigma_mk_injective
  have he2_eq : (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.2.1 0 < p.1.1 0},
      gProd p.1) =
      ∑' q : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t',
        gProd (e2.symm q).1 :=
    (e2.symm.tsum_eq (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
      p.2.1 0 < p.1.1 0} => gProd p.1)).symm
  have hsig2 : (∑' q : Σ k : {k : ℕ // M ≤ k},
      ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t', gProd (e2.symm q).1) =
      ∑' k : {k : ℕ // M ≤ k}, ∑' q : ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t',
        gProd (e2.symm ⟨k, q⟩).1 :=
    hs2_sig.tsum_sigma' hs2_sub
  change (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.2.1 0 < p.1.1 0},
      gProd p.1) = _
  rw [he2_eq, hsig2]
  have hfib : ∀ k : {k : ℕ // M ≤ k},
      (∑' q : ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t',
        gProd (e2.symm ⟨k, q⟩).1) =
        ((k.1 + 1 : ℝ) ^ b)⁻¹ *
          ((stuffle (a :: s') t').map (mzvShifted (k.1 + 1))).sum := by
    intro k
    have hcongr : (fun q : ShiftedIdx (k.1 + 1) (a :: s') × ShiftedIdx (k.1 + 1) t' =>
        gProd (e2.symm ⟨k, q⟩).1) =
        fun q => ((k.1 + 1 : ℝ) ^ b)⁻¹ *
          (shiftedTerm (k.1 + 1) (a :: s') q.1 * shiftedTerm (k.1 + 1) t' q.2) := by
      ext ⟨n, m'⟩
      dsimp [gProd, e2, ltRightEquiv]
      rw [shiftedTerm_eq, shiftedTerm_eq, shiftedTerm_eq, shiftedTerm_eq, mzvTerm_cons]
      ring
    rw [hcongr, tsum_mul_left, ← shiftedTerm_tsum_mul_tsum (k.1 + 1) hs ht']
    exact congrArg (((k.1 + 1 : ℝ) ^ b)⁻¹ * ·) (hIH k)
  simp_rw [hfib]
  have hdist : ∀ k : {k : ℕ // M ≤ k},
      ((k.1 + 1 : ℝ) ^ b)⁻¹ * ((stuffle (a :: s') t').map (mzvShifted (k.1 + 1))).sum =
        ((stuffle (a :: s') t').map (fun u =>
          ((k.1 + 1 : ℝ) ^ b)⁻¹ * mzvShifted (k.1 + 1) u)).sum := by
    intro k
    clear hfib hs2_sig hs2 hs2_sub hIH
    induction stuffle (a :: s') t' with
    | nil => simp
    | cons u l ih => simp [mul_add, ih]
  simp_rw [hdist]
  rw [tsum_list_map_eq_sum]
  · refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    have hu_adm : IsAdmissible (b :: u) := by
      have hu' : IsAdmissible u := isAdmissible_of_mem_stuffle hs ht' hu
      have hne : u ≠ [] := stuffle_ne_nil_of_ne_nil (Or.inl (List.cons_ne_nil _ _)) hu
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with hxb | hxu
        · rw [hxb]; exact ht.1 b (by simp)
        · exact hu'.1 x hxu
      · rw [List.getLast_cons hne]
        exact hu'.2 hne
    exact (mzvShifted_cons M b u hu_adm).symm
  · intro u hu
    have hu_adm : IsAdmissible (b :: u) := by
      have hu' : IsAdmissible u := isAdmissible_of_mem_stuffle hs ht' hu
      have hne : u ≠ [] := stuffle_ne_nil_of_ne_nil (Or.inl (List.cons_ne_nil _ _)) hu
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with hxb | hxu
        · rw [hxb]; exact ht.1 b (by simp)
        · exact hu'.1 x hxu
      · rw [List.getLast_cons hne]
        exact hu'.2 hne
    exact mzvShifted_cons_summable M b u hu_adm

private lemma mzvShifted_mul_branch3 (M a b : ℕ) (s' t' : List ℕ)
    (hs : IsAdmissible (a :: s')) (ht : IsAdmissible (b :: t'))
    (hIH : ∀ k : {k : ℕ // M ≤ k},
      mzvShifted (k.1 + 1) s' * mzvShifted (k.1 + 1) t' =
        ((stuffle s' t').map (mzvShifted (k.1 + 1))).sum) :
    (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 = p.2.1 0},
        shiftedTerm M (a :: s') p.1.1 * shiftedTerm M (b :: t') p.1.2) =
      ((stuffle s' t').map (fun u => mzvShifted M ((a + b) :: u))).sum := by
  have hs' : IsAdmissible s' := isAdmissible_tail hs
  have ht' : IsAdmissible t' := isAdmissible_tail ht
  have hsum_prod := shiftedTerm_mul_summable M hs ht
  let gProd : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') → ℝ :=
    fun p => shiftedTerm M (a :: s') p.1 * shiftedTerm M (b :: t') p.2
  let e3 := eqZeroEquiv M a b s' t'
  have hs3 : Summable (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
      p.1.1 0 = p.2.1 0} => gProd p.1) := by
    have hfun : (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
        p.1.1 0 = p.2.1 0} => gProd p.1) = gProd ∘ Subtype.val := rfl
    rw [hfun]
    exact Summable.comp_injective hsum_prod Subtype.val_injective
  have hs3_sig : Summable (fun q : Σ k : {k : ℕ // M ≤ k},
      ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t' =>
      gProd (e3.symm q).1) := by
    have hfun : (fun q : Σ k : {k : ℕ // M ≤ k},
        ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t' =>
        gProd (e3.symm q).1) = (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
          p.1.1 0 = p.2.1 0} => gProd p.1) ∘ e3.symm := rfl
    rw [hfun]
    exact Summable.comp_injective hs3 e3.symm.injective
  have hs3_sub : ∀ k : {k : ℕ // M ≤ k},
      Summable (fun q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t' =>
        gProd (e3.symm ⟨k, q⟩).1) := fun k => by
    have hfun : (fun q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t' =>
        gProd (e3.symm ⟨k, q⟩).1) =
        (fun q : Σ k : {k : ℕ // M ≤ k},
          ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t' =>
          gProd (e3.symm q).1) ∘ Sigma.mk k := rfl
    rw [hfun]
    exact Summable.comp_injective hs3_sig sigma_mk_injective
  have he3_eq : (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 = p.2.1 0},
      gProd p.1) =
      ∑' q : Σ k : {k : ℕ // M ≤ k}, ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t',
        gProd (e3.symm q).1 :=
    (e3.symm.tsum_eq (fun p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') //
      p.1.1 0 = p.2.1 0} => gProd p.1)).symm
  have hsig3 : (∑' q : Σ k : {k : ℕ // M ≤ k},
      ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t', gProd (e3.symm q).1) =
      ∑' k : {k : ℕ // M ≤ k}, ∑' q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t',
        gProd (e3.symm ⟨k, q⟩).1 :=
    hs3_sig.tsum_sigma' hs3_sub
  change (∑' p : {p : ShiftedIdx M (a :: s') × ShiftedIdx M (b :: t') // p.1.1 0 = p.2.1 0},
      gProd p.1) = _
  rw [he3_eq, hsig3]
  have hfib : ∀ k : {k : ℕ // M ≤ k},
      (∑' q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t',
        gProd (e3.symm ⟨k, q⟩).1) =
        ((k.1 + 1 : ℝ) ^ (a + b))⁻¹ *
          ((stuffle s' t').map (mzvShifted (k.1 + 1))).sum := by
    intro k
    have hcongr : (fun q : ShiftedIdx (k.1 + 1) s' × ShiftedIdx (k.1 + 1) t' =>
        gProd (e3.symm ⟨k, q⟩).1) =
        fun q => ((k.1 + 1 : ℝ) ^ (a + b))⁻¹ *
          (shiftedTerm (k.1 + 1) s' q.1 * shiftedTerm (k.1 + 1) t' q.2) := by
      ext ⟨n', m'⟩
      dsimp [gProd, e3, eqZeroEquiv]
      rw [shiftedTerm_eq, shiftedTerm_eq, shiftedTerm_eq, shiftedTerm_eq,
        mzvTerm_cons, mzvTerm_cons, pow_add, mul_inv]
      ring
    rw [hcongr, tsum_mul_left, ← shiftedTerm_tsum_mul_tsum (k.1 + 1) hs' ht']
    exact congrArg (((k.1 + 1 : ℝ) ^ (a + b))⁻¹ * ·) (hIH k)
  simp_rw [hfib]
  have hdist : ∀ k : {k : ℕ // M ≤ k},
      ((k.1 + 1 : ℝ) ^ (a + b))⁻¹ * ((stuffle s' t').map (mzvShifted (k.1 + 1))).sum =
        ((stuffle s' t').map (fun u =>
          ((k.1 + 1 : ℝ) ^ (a + b))⁻¹ * mzvShifted (k.1 + 1) u)).sum := by
    intro k
    clear hfib hs3_sig hs3 hs3_sub hIH
    induction stuffle s' t' with
    | nil => simp
    | cons u l ih => simp [mul_add, ih]
  simp_rw [hdist]
  rw [tsum_list_map_eq_sum]
  · refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    have hu_adm : IsAdmissible ((a + b) :: u) := by
      have hu' : IsAdmissible u := isAdmissible_of_mem_stuffle hs' ht' hu
      have ha : 1 ≤ a := hs.1 a (by simp)
      have hb : 1 ≤ b := ht.1 b (by simp)
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxu
        · omega
        · exact hu'.1 x hxu
      · by_cases hu_nil : u = []
        · subst hu_nil
          simp only [List.getLast_singleton]
          omega
        · rw [List.getLast_cons hu_nil]
          exact hu'.2 hu_nil
    exact (mzvShifted_cons M (a + b) u hu_adm).symm
  · intro u hu
    have hu_adm : IsAdmissible ((a + b) :: u) := by
      have hu' : IsAdmissible u := isAdmissible_of_mem_stuffle hs' ht' hu
      have ha : 1 ≤ a := hs.1 a (by simp)
      have hb : 1 ≤ b := ht.1 b (by simp)
      refine ⟨fun x hx => ?_, fun _ => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxu
        · omega
        · exact hu'.1 x hxu
      · by_cases hu_nil : u = []
        · subst hu_nil
          simp only [List.getLast_singleton]
          omega
        · rw [List.getLast_cons hu_nil]
          exact hu'.2 hu_nil
    exact mzvShifted_cons_summable M (a + b) u hu_adm

private lemma mzvShifted_mul_eq_stuffle (M : ℕ) (s t : List ℕ)
    (hs : IsAdmissible s) (ht : IsAdmissible t) :
    mzvShifted M s * mzvShifted M t = ((stuffle s t).map (mzvShifted M)).sum := by
  match s, t with
  | [], t =>
    rw [mzvShifted_nil, one_mul, stuffle_nil_left]
    simp
  | a :: s', [] =>
    rw [mzvShifted_nil, mul_one, stuffle_nil_right]
    simp
  | a :: s', b :: t' =>
    have hs' : IsAdmissible s' := isAdmissible_tail hs
    have ht' : IsAdmissible t' := isAdmissible_tail ht
    have hmul := shiftedTerm_tsum_mul_tsum M hs ht
    have hsplit := mzvShifted_mul_split M a b s' t' hs ht
    have hb1 := mzvShifted_mul_branch1 M a b s' t' hs ht
      (fun k => mzvShifted_mul_eq_stuffle (k.1 + 1) s' (b :: t') hs' ht)
    have hb2 := mzvShifted_mul_branch2 M a b s' t' hs ht
      (fun k => mzvShifted_mul_eq_stuffle (k.1 + 1) (a :: s') t' hs ht')
    have hb3 := mzvShifted_mul_branch3 M a b s' t' hs ht
      (fun k => mzvShifted_mul_eq_stuffle (k.1 + 1) s' t' hs' ht')
    rw [hmul, hsplit, hb1, hb2, hb3, stuffle_cons_cons]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
termination_by s.length + t.length

/-- Unconditional stuffle (harmonic product) formula for real MZVs. -/
theorem mzvReal_mul_eq_stuffle {s t : List ℕ} (hs : IsAdmissible s) (ht : IsAdmissible t) :
    mzvReal s * mzvReal t = ((stuffle s t).map mzvReal).sum := by
  have h := mzvShifted_mul_eq_stuffle 0 s t hs ht
  rw [mzvShifted_zero, mzvShifted_zero] at h
  have hmap : (stuffle s t).map (mzvShifted 0) = (stuffle s t).map mzvReal :=
    List.map_congr_left fun u _ => mzvShifted_zero u
  rwa [hmap] at h

/-- Unconditional stuffle (harmonic product) formula for complex MZVs. -/
theorem mzv_mul_eq_stuffle {s t : List ℕ} (hs : IsAdmissible s) (ht : IsAdmissible t) :
    mzv s * mzv t = ((stuffle s t).map mzv).sum := by
  have h := congrArg Complex.ofReal (mzvReal_mul_eq_stuffle hs ht)
  simp only [Complex.ofReal_mul] at h
  have hcast : ∀ L : List (List ℕ), ((L.map mzvReal).sum : ℂ) = (L.map mzv).sum := by
    intro L
    induction L with
    | nil => simp
    | cons u l ih => simp [mzv, ih]
  change (mzvReal s : ℂ) * (mzvReal t : ℂ) = _
  rw [h, hcast]

/-- Unconditional stuffle closure: for any field `K` with `Algebra K ℂ` (in particular
`ℚ` and `qbar`), the product of two admissible MZVs lies in `mzvSpace K (mzvWeight s + mzvWeight t)`. -/
theorem mzv_mul_mem_mzvSpace (K : Type*) [Field K] [Algebra K ℂ]
    {s t : List ℕ} (hs : IsAdmissible s) (ht : IsAdmissible t) :
    mzv s * mzv t ∈ mzvSpace K (mzvWeight s + mzvWeight t) := by
  rw [mzv_mul_eq_stuffle hs ht]
  have hmem : ∀ u ∈ stuffle s t, mzv u ∈ mzvSpace K (mzvWeight s + mzvWeight t) := by
    intro u hu
    rw [← mzvWeight_of_mem_stuffle hu]
    exact mzv_mem_mzvSpace K (isAdmissible_of_mem_stuffle hs ht hu)
  clear hs ht
  generalize stuffle s t = L at hmem ⊢
  induction L with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Submodule.add_mem _ (hmem u (by simp)) (ih (fun v hv => hmem v (by simp [hv])))

/-- `mzvSpace K` is a graded `K`-subalgebra of `ℂ` under weight addition. -/
theorem mzvSpace_mul_mem (K : Type*) [Field K] [Algebra K ℂ] {w₁ w₂ : ℕ} {x y : ℂ}
    (hx : x ∈ mzvSpace K w₁) (hy : y ∈ mzvSpace K w₂) :
    x * y ∈ mzvSpace K (w₁ + w₂) := by
  unfold mzvSpace at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    rcases hx_mem with ⟨s, hs, rfl, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy_mem =>
      rcases hy_mem with ⟨t, ht, rfl, rfl⟩
      exact mzv_mul_mem_mzvSpace K hs ht
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ hy₁ hy₂
    | smul c y _ hy' =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hy'
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ hx₁ hx₂
  | smul c x _ hx' =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx'

theorem mzvSpace_pow_mem (K : Type*) [Field K] [Algebra K ℂ] {w : ℕ} {x : ℂ}
    (hx : x ∈ mzvSpace K w) (c : ℕ) :
    x ^ c ∈ mzvSpace K (c * w) := by
  induction c with
  | zero =>
    simp only [pow_zero, zero_mul]
    simpa [mzv_nil, mzvWeight] using mzv_mem_mzvSpace K isAdmissible_nil
  | succ c ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mzvSpace_mul_mem K ih hx

/-- The single-zeta generators: `0 ↦ ζ(2)` (weight `2`), `k + 1 ↦ ζ(2k + 3)` (weight `2k + 3`). -/
def singleZetaGenerators : ℕ → ℂ
  | 0 => riemannZeta 2
  | k + 1 => riemannZeta (2 * k + 3)

/-- Weight of the `i`-th single-zeta generator. -/
def singleZetaWeight : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 * k + 3

lemma two_le_singleZetaWeight (i : ℕ) : 2 ≤ singleZetaWeight i := by
  cases i with
  | zero => simp [singleZetaWeight]
  | succ k => simp [singleZetaWeight]

lemma singleZetaGenerators_eq_mzv (i : ℕ) :
    singleZetaGenerators i = mzv [singleZetaWeight i] := by
  cases i with
  | zero =>
    simpa [singleZetaGenerators, singleZetaWeight] using (mzv_singleton (k := 2) (le_refl 2)).symm
  | succ k =>
    have hk : 2 ≤ 2 * k + 3 := by omega
    have h := (mzv_singleton hk).symm
    simpa [singleZetaGenerators, singleZetaWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- Weight of a monomial exponent vector `e : ℕ →₀ ℕ` in `singleZetaGenerators`. -/
def monomialWeight (e : ℕ →₀ ℕ) : ℕ :=
  e.sum (fun i c => c * singleZetaWeight i)

/-- Single-zeta monomial $\prod_i \text{singleZetaGenerators}(i)^{e(i)}$. -/
def singleZetaMonomial (e : ℕ →₀ ℕ) : ℂ :=
  e.prod (fun i c => singleZetaGenerators i ^ c)

lemma monomialWeight_zero : monomialWeight 0 = 0 := by
  simp [monomialWeight]

lemma singleZetaMonomial_zero : singleZetaMonomial 0 = 1 := by
  simp [singleZetaMonomial]

lemma monomialWeight_single (i c : ℕ) :
    monomialWeight (Finsupp.single i c) = c * singleZetaWeight i := by
  by_cases hc : c = 0
  · subst hc; simp [monomialWeight]
  · simp [monomialWeight, Finsupp.sum_single_index]

lemma singleZetaMonomial_single (i c : ℕ) :
    singleZetaMonomial (Finsupp.single i c) = singleZetaGenerators i ^ c := by
  by_cases hc : c = 0
  · subst hc; simp [singleZetaMonomial]
  · simp [singleZetaMonomial, Finsupp.prod_single_index]

lemma monomialWeight_add (e₁ e₂ : ℕ →₀ ℕ) :
    monomialWeight (e₁ + e₂) = monomialWeight e₁ + monomialWeight e₂ := by
  unfold monomialWeight
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma singleZetaMonomial_add (e₁ e₂ : ℕ →₀ ℕ) :
    singleZetaMonomial (e₁ + e₂) = singleZetaMonomial e₁ * singleZetaMonomial e₂ := by
  unfold singleZetaMonomial
  exact Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => by rw [pow_add])

/-- The `E`-subspace of `ℂ` spanned by weight-`w` monomials in `singleZetaGenerators`. -/
def singleZetaPolySpace (E : Type*) [Field E] [Algebra E ℂ] (w : ℕ) : Submodule E ℂ :=
  Submodule.span E {z : ℂ | ∃ e : ℕ →₀ ℕ, monomialWeight e = w ∧ z = singleZetaMonomial e}

lemma singleZetaMonomial_mem_singleZetaPolySpace (E : Type*) [Field E] [Algebra E ℂ]
    {e : ℕ →₀ ℕ} {w : ℕ} (hw : monomialWeight e = w) :
    singleZetaMonomial e ∈ singleZetaPolySpace E w :=
  Submodule.subset_span ⟨e, hw, rfl⟩

lemma singleZetaPolySpace_mul_mem (E : Type*) [Field E] [Algebra E ℂ] {w₁ w₂ : ℕ} {x y : ℂ}
    (hx : x ∈ singleZetaPolySpace E w₁) (hy : y ∈ singleZetaPolySpace E w₂) :
    x * y ∈ singleZetaPolySpace E (w₁ + w₂) := by
  unfold singleZetaPolySpace at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    rcases hx_mem with ⟨e₁, rfl, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy_mem =>
      rcases hy_mem with ⟨e₂, rfl, rfl⟩
      rw [← singleZetaMonomial_add]
      exact singleZetaMonomial_mem_singleZetaPolySpace E (monomialWeight_add e₁ e₂)
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ hy₁ hy₂
    | smul c y _ hy' =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hy'
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ hx₁ hx₂
  | smul c x _ hx' =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx'

lemma singleZetaMonomial_mem_mzvSpace (K : Type*) [Field K] [Algebra K ℂ] (e : ℕ →₀ ℕ) :
    singleZetaMonomial e ∈ mzvSpace K (monomialWeight e) := by
  induction e using Finsupp.induction with
  | zero =>
    rw [singleZetaMonomial_zero, monomialWeight_zero]
    simpa [mzv_nil, mzvWeight] using mzv_mem_mzvSpace K isAdmissible_nil
  | single_add i c e _ _ ih =>
    rw [singleZetaMonomial_add, monomialWeight_add, singleZetaMonomial_single, monomialWeight_single]
    have hgen : singleZetaGenerators i ∈ mzvSpace K (singleZetaWeight i) := by
      rw [singleZetaGenerators_eq_mzv]
      exact mzv_mem_mzvSpace K (isAdmissible_singleton (two_le_singleZetaWeight i))
    exact mzvSpace_mul_mem K (mzvSpace_pow_mem K hgen c) ih

/-- Unconditionally, every weight-`w` single-zeta polynomial lies in `mzvSpace K w`. -/
theorem singleZetaPolySpace_le_mzvSpace (K : Type*) [Field K] [Algebra K ℂ] (w : ℕ) :
    singleZetaPolySpace K w ≤ mzvSpace K w := by
  rw [singleZetaPolySpace, Submodule.span_le]
  rintro z ⟨e, rfl, rfl⟩
  exact singleZetaMonomial_mem_mzvSpace K e

theorem singleZetaPolySpace_rat_le_mzvSpace (w : ℕ) :
    singleZetaPolySpace ℚ w ≤ mzvSpace ℚ w :=
  singleZetaPolySpace_le_mzvSpace ℚ w

theorem singleZetaPolySpace_qbar_le_mzvSpace (w : ℕ) :
    singleZetaPolySpace qbar w ≤ mzvSpace qbar w :=
  singleZetaPolySpace_le_mzvSpace qbar w

end StuffleProduct

/-! ## Part 2: Exact Dimension Formula for Single-Zeta Polynomials -/

section SingleZetaDimension

/-- Predicate for allowed partition parts in single-zeta polynomials: `2` or odd integers `≥ 3`. -/
def IsSingleZetaPart (m : ℕ) : Prop :=
  m = 2 ∨ (3 ≤ m ∧ Odd m)

instance : DecidablePred IsSingleZetaPart := fun m =>
  inferInstanceAs (Decidable (m = 2 ∨ (3 ≤ m ∧ Odd m)))

/-- Number of partitions of `w` into parts from `{2} ∪ {2k + 3 | k ≥ 0}`. -/
def singleZetaPartitionCount (w : ℕ) : ℕ :=
  (Nat.Partition.restricted w IsSingleZetaPart).card

lemma isSingleZetaPart_iff (m : ℕ) :
    IsSingleZetaPart m ↔ ∃ i : ℕ, singleZetaWeight i = m := by
  constructor
  · rintro (rfl | ⟨hm3, hodd⟩)
    · exact ⟨0, rfl⟩
    · rcases hodd with ⟨k, rfl⟩
      have hk : 1 ≤ k := by omega
      refine ⟨k, ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [singleZetaWeight]
      omega
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => exact Or.inl rfl
    | succ k =>
      refine Or.inr ⟨by simp [singleZetaWeight], ⟨k + 1, by simp [singleZetaWeight]; ring⟩⟩

lemma singleZetaWeight_strictMono : StrictMono singleZetaWeight := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ k => simp [singleZetaWeight]
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' => simp only [singleZetaWeight] at *; omega

lemma singleZetaWeight_injective : Function.Injective singleZetaWeight :=
  singleZetaWeight_strictMono.injective

def expToPart (w : ℕ) (e : {e : ℕ →₀ ℕ // monomialWeight e = w}) :
    {p : w.Partition // p ∈ Nat.Partition.restricted w IsSingleZetaPart} :=
  let parts : Multiset ℕ :=
    e.1.sum (fun i c => Multiset.replicate c (singleZetaWeight i))
  have hpos : ∀ {m}, m ∈ parts → 0 < m := by
    intro m hm
    dsimp [parts, Finsupp.sum] at hm
    rcases Multiset.mem_sum.mp hm with ⟨i, _, hmi⟩
    rw [Multiset.eq_of_mem_replicate hmi]
    have := two_le_singleZetaWeight i
    omega
  have hsum : parts.sum = w := by
    rw [← e.2]
    dsimp [parts, monomialWeight, Finsupp.sum]
    rw [Multiset.sum_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Multiset.sum_replicate, smul_eq_mul]
  let p : w.Partition := ⟨parts, hpos, hsum⟩
  have hmem : p ∈ Nat.Partition.restricted w IsSingleZetaPart := by
    unfold Nat.Partition.restricted
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun m hm => ?_⟩
    dsimp [p, parts, Finsupp.sum] at hm
    rcases Multiset.mem_sum.mp hm with ⟨i, _, hmi⟩
    rw [Multiset.eq_of_mem_replicate hmi]
    exact (isSingleZetaPart_iff _).mpr ⟨i, rfl⟩
  ⟨p, hmem⟩

def partToExp (w : ℕ)
    (p : {p : w.Partition // p ∈ Nat.Partition.restricted w IsSingleZetaPart}) :
    {e : ℕ →₀ ℕ // monomialWeight e = w} :=
  let e : ℕ →₀ ℕ :=
    { toFun := fun i => p.1.parts.count (singleZetaWeight i)
      support := p.1.parts.toFinset.preimage singleZetaWeight singleZetaWeight_injective.injOn
      mem_support_toFun := fun i => by simp }
  have hwt : monomialWeight e = w := by
    unfold monomialWeight
    have hp_parts := p.2
    unfold Nat.Partition.restricted at hp_parts
    rw [Finset.mem_filter] at hp_parts
    have hsub : p.1.parts.toFinset ⊆
        (p.1.parts.toFinset.preimage singleZetaWeight singleZetaWeight_injective.injOn).image
          singleZetaWeight := by
      intro m hm
      rw [Finset.mem_image]
      have hm_part : m ∈ p.1.parts := Multiset.mem_toFinset.mp hm
      rcases (isSingleZetaPart_iff m).mp (hp_parts.2 m hm_part) with ⟨i, rfl⟩
      exact ⟨i, Finset.mem_preimage.mpr hm, rfl⟩
    have hsum_parts : ∑ m ∈ p.1.parts.toFinset, p.1.parts.count m * m = w := by
      simpa only [smul_eq_mul] using (Finset.sum_multiset_count p.1.parts).symm.trans p.1.parts_sum
    rw [← hsum_parts]
    dsimp [Finsupp.sum, e]
    rw [← Finset.sum_image (f := fun m => p.1.parts.count m * m)
      (g := singleZetaWeight) singleZetaWeight_injective.injOn]
    refine Finset.sum_subset ?_ (fun m _ hnot => ?_)
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      exact Finset.mem_preimage.mp hi
    · have h0 : p.1.parts.count m = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        exact hnot (hsub (Multiset.mem_toFinset.mpr hmem))
      simp [h0]
  ⟨e, hwt⟩

def expEquivRestrictedPartition (w : ℕ) :
    {e : ℕ →₀ ℕ // monomialWeight e = w} ≃
      {p : w.Partition // p ∈ Nat.Partition.restricted w IsSingleZetaPart} where
  toFun := expToPart w
  invFun := partToExp w
  left_inv e := by
    ext i
    simp only [partToExp, expToPart, Finsupp.coe_mk]
    dsimp [Finsupp.sum]
    rw [Multiset.count_sum']
    by_cases hi : i ∈ e.1.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : singleZetaWeight j ≠ singleZetaWeight i :=
          fun h => hji (singleZetaWeight_injective h)
        rw [Multiset.count_replicate, ite_eq_right_iff]
        exact fun h => absurd h hne
      · intro hnot; exact absurd hi hnot
    · have hei : e.1 i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hei]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hne : singleZetaWeight j ≠ singleZetaWeight i :=
        fun h => hji (singleZetaWeight_injective h)
      rw [Multiset.count_replicate, ite_eq_right_iff]
      exact fun h => absurd h hne
  right_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [Multiset.ext]
    intro m
    simp only [expToPart, partToExp]
    dsimp [Finsupp.sum]
    rw [Multiset.count_sum']
    by_cases hm_part : m ∈ p.1.parts
    · have hp_parts := p.2
      unfold Nat.Partition.restricted at hp_parts
      rw [Finset.mem_filter] at hp_parts
      rcases (isSingleZetaPart_iff m).mp (hp_parts.2 m hm_part) with ⟨i, rfl⟩
      have hi_supp : i ∈ p.1.parts.toFinset.preimage singleZetaWeight
          singleZetaWeight_injective.injOn :=
        Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr hm_part)
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : singleZetaWeight j ≠ singleZetaWeight i :=
          fun h => hji (singleZetaWeight_injective h)
        rw [Multiset.count_replicate, ite_eq_right_iff]
        exact fun h => absurd h hne
      · intro hnot; exact absurd hi_supp hnot
    · have hc0 : p.1.parts.count m = 0 := Multiset.count_eq_zero_of_notMem hm_part
      rw [hc0]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_mem : singleZetaWeight j ∈ p.1.parts :=
        Multiset.mem_toFinset.mp (Finset.mem_preimage.mp hj)
      have hne : singleZetaWeight j ≠ m := fun h => hm_part (h ▸ hj_mem)
      rw [Multiset.count_replicate, ite_eq_right_iff]
      exact fun h => absurd h hne

instance (w : ℕ) : Fintype {e : ℕ →₀ ℕ // monomialWeight e = w} :=
  Fintype.ofEquiv _ (expEquivRestrictedPartition w).symm

lemma card_exp_eq_singleZetaPartitionCount (w : ℕ) :
    Fintype.card {e : ℕ →₀ ℕ // monomialWeight e = w} = singleZetaPartitionCount w := by
  unfold singleZetaPartitionCount
  rw [Fintype.card_congr (expEquivRestrictedPartition w)]
  exact Fintype.card_coe _

/-- From `OAI.AlgebraicIndependentPiOddZeta` and `riemannZeta 2 = π^2 / 6`, the single-zeta
generators $\zeta(2), \zeta(3), \zeta(5), \dots$ are $\overline{\mathbb{Q}}$-algebraically independent. -/
theorem algebraicIndependent_zetaTwo_oddZeta (hIndep : OAI.AlgebraicIndependentPiOddZeta) :
    AlgebraicIndependent qbar singleZetaGenerators := by
  let f0 : Option ℕ → ℂ := fun
    | none => (Real.pi : ℂ)
    | some k => riemannZeta (2 * k + 3)
  have hIndep' : AlgebraicIndependent qbar f0 := hIndep
  let substPoly : ℕ → MvPolynomial (Option ℕ) qbar := fun
    | 0 => MvPolynomial.C ((1 / 6 : ℚ) : qbar) * MvPolynomial.X none ^ 2
    | k + 1 => MvPolynomial.X (some k)
  have hcomp : singleZetaGenerators = fun i => MvPolynomial.aeval f0 (substPoly i) := by
    ext i
    cases i with
    | zero =>
      simp only [singleZetaGenerators, substPoly, f0, map_mul, MvPolynomial.aeval_C, map_pow,
        MvPolynomial.aeval_X, riemannZeta_two]
      have h6 : (algebraMap qbar ℂ) ((1 / 6 : ℚ) : qbar) = 1 / 6 := by
        apply eq_div_of_mul_eq (by norm_num)
        have hmul : ((1 / 6 : ℚ) : qbar) * (6 : qbar) = 1 := by
          rw [← Rat.cast_ofNat (α := qbar) 6, ← Rat.cast_mul]
          norm_num
        calc (algebraMap qbar ℂ) ((1 / 6 : ℚ) : qbar) * 6
            = (algebraMap qbar ℂ) (((1 / 6 : ℚ) : qbar) * (6 : qbar)) := by rw [map_mul, map_ofNat]
          _ = 1 := by rw [hmul, map_one]
      rw [h6]
      ring
    | succ k =>
      simp [singleZetaGenerators, substPoly, f0]
  rw [hcomp, algebraicIndependent_iff]
  intro P hP_eval'
  have hP : MvPolynomial.aeval substPoly P = 0 := by
    rw [algebraicIndependent_iff] at hIndep'
    refine hIndep' (MvPolynomial.bind₁ substPoly P) ?_
    rw [← MvPolynomial.aeval_comp_bind₁] at hP_eval'
    exact hP_eval'
  let τMap (e : ℕ →₀ ℕ) : Option ℕ →₀ ℕ :=
    { toFun := fun
        | none => 2 * e 0
        | some k => e (k + 1)
      support :=
        (if e 0 = 0 then ∅ else {none}) ∪
          (e.support.erase 0).image (fun i => some (i - 1))
      mem_support_toFun := fun o => by
        cases o with
        | none =>
          by_cases h0 : e 0 = 0 <;> simp [h0]
        | some k =>
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase,
            Finsupp.mem_support_iff, ne_eq]
          constructor
          · rintro (h | ⟨i, ⟨hi0, hie⟩, hik⟩)
            · split_ifs at h <;> simp at h
            · obtain ⟨rfl⟩ := Option.some.inj hik
              rwa [show i - 1 + 1 = i by omega]
          · intro hk
            right
            refine ⟨k + 1, ⟨Nat.succ_ne_zero k, hk⟩, by simp⟩ }
  have hτ_inj : Function.Injective τMap := by
    intro e₁ e₂ h
    ext i
    cases i with
    | zero =>
      have h0 := congrArg (fun f : Option ℕ →₀ ℕ => f none) h
      simp only [τMap, Finsupp.coe_mk] at h0
      omega
    | succ k =>
      have hk := congrArg (fun f : Option ℕ →₀ ℕ => f (some k)) h
      simp only [τMap, Finsupp.coe_mk] at hk
      exact hk
  have hmon : ∀ e : ℕ →₀ ℕ,
      (MvPolynomial.aeval substPoly) (MvPolynomial.monomial e (1 : qbar)) =
        MvPolynomial.monomial (τMap e) (((1 / 6 : ℚ) : qbar) ^ (e 0)) := by
    intro e
    rw [MvPolynomial.aeval_monomial]
    simp only [map_one, one_mul]
    have hprod_split : e.prod (fun i c => substPoly i ^ c) =
        substPoly 0 ^ (e 0) * (e.erase 0).prod (fun i c => substPoly i ^ c) := by
      by_cases h0 : 0 ∈ e.support
      · rw [Finsupp.prod, ← Finset.mul_prod_erase e.support _ h0]
        congr 1
        rw [Finsupp.prod, Finsupp.support_erase]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [Finsupp.erase_ne hi0]
      · have he0 : e 0 = 0 := Finsupp.notMem_support_iff.mp h0
        have he_erase : e.erase 0 = e := by
          ext i
          by_cases hi : i = 0
          · subst hi; simp [he0]
          · simp [Finsupp.erase_ne hi]
        rw [he0, pow_zero, one_mul, he_erase]
    change e.prod (fun i c => substPoly i ^ c) = _
    rw [hprod_split]
    have h0_pow : substPoly 0 ^ (e 0) =
        MvPolynomial.monomial (Finsupp.single none (2 * e 0)) (((1 / 6 : ℚ) : qbar) ^ (e 0)) := by
      simp only [substPoly, mul_pow, ← pow_mul, ← map_pow]
      rw [MvPolynomial.C_mul_X_pow_eq_monomial]
    have htail_pow : (e.erase 0).prod (fun i c => substPoly i ^ c) =
        MvPolynomial.monomial (τMap (e.erase 0)) (1 : qbar) := by
      have hind : ∀ f : ℕ →₀ ℕ, f 0 = 0 →
          f.prod (fun i c => substPoly i ^ c) = MvPolynomial.monomial (τMap f) (1 : qbar) := by
        intro f hf0
        induction f using Finsupp.induction with
        | zero =>
          simp only [Finsupp.prod_zero_index]
          have hτ0 : τMap 0 = 0 := by
            ext o
            cases o <;> simp [τMap]
          rw [hτ0, MvPolynomial.monomial_zero', map_one]
        | single_add i c f hi hc ih =>
          have hi0 : i ≠ 0 := by
            intro h0; subst h0
            have hsum : ((Finsupp.single 0 c + f : ℕ →₀ ℕ) 0) = c + f 0 := by simp
            rw [hf0] at hsum; omega
          have hf0' : f 0 = 0 := by
            have hsum : ((Finsupp.single i c + f : ℕ →₀ ℕ) 0) = f 0 := by
              simp [Finsupp.single_eq_of_ne (Ne.symm hi0)]
            rw [← hsum, hf0]
          rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => by rw [pow_add]),
            Finsupp.prod_single_index (by simp), ih hf0']
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi0
          simp only [substPoly, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
            one_mul]
          refine congrArg (fun x => MvPolynomial.monomial x (1 : qbar)) ?_
          refine Finsupp.ext fun o => ?_
          cases o with
          | none => simp [τMap]
          | some j =>
            simp only [Finsupp.coe_add, Pi.add_apply, τMap, Finsupp.coe_mk]
            by_cases hj : j = k
            · subst hj; simp
            · rw [Finsupp.single_eq_of_ne (by intro h; exact hj (Option.some.inj h)),
                Finsupp.single_eq_of_ne (by omega)]
      exact hind (e.erase 0) (Finsupp.erase_same)
    rw [h0_pow, htail_pow, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun x => MvPolynomial.monomial x (((1 / 6 : ℚ) : qbar) ^ (e 0))) ?_
    refine Finsupp.ext fun o => ?_
    cases o with
    | none => simp [τMap]
    | some k => simp [τMap]
  have hsum : (∑ e ∈ P.support,
      MvPolynomial.monomial (τMap e) (P.coeff e * ((1 / 6 : ℚ) : qbar) ^ (e 0))) = 0 := by
    calc (∑ e ∈ P.support,
          MvPolynomial.monomial (τMap e) (P.coeff e * ((1 / 6 : ℚ) : qbar) ^ (e 0)))
        = ∑ e ∈ P.support,
            MvPolynomial.C (P.coeff e) *
              (MvPolynomial.aeval substPoly) (MvPolynomial.monomial e (1 : qbar)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← MvPolynomial.C_mul_monomial]
          exact congrArg (MvPolynomial.C (P.coeff e) * ·) (hmon e).symm
      _ = (MvPolynomial.aeval substPoly) (∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← MvPolynomial.algebraMap_eq, ← MvPolynomial.aeval_C substPoly (P.coeff e),
            ← map_mul (MvPolynomial.aeval substPoly), MvPolynomial.C_mul_monomial, mul_one]
      _ = MvPolynomial.aeval substPoly P := by rw [← MvPolynomial.as_sum]
      _ = 0 := hP
  refine MvPolynomial.ext P 0 fun e => ?_
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases he : e ∈ P.support
  · have hcoeff : (∑ e' ∈ P.support,
        MvPolynomial.monomial (τMap e') (P.coeff e' * ((1 / 6 : ℚ) : qbar) ^ (e' 0))).coeff
        (τMap e) = 0 := by rw [hsum]; simp
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e] at hcoeff
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
      have h16 : ((1 / 6 : ℚ) : qbar) ^ (e 0) ≠ 0 := by
        apply pow_ne_zero
        norm_num
      exact (mul_eq_zero.mp hcoeff).resolve_right h16
    · intro e' _ hne
      have hne' : τMap e' ≠ τMap e := fun h => hne (hτ_inj h)
      simp [MvPolynomial.coeff_monomial, hne']
    · intro hnot; exact absurd he hnot
  · exact Finsupp.notMem_support_iff.mp he

theorem linearIndependent_singleZetaMonomial_qbar (hIndep : OAI.AlgebraicIndependentPiOddZeta) :
    LinearIndependent qbar singleZetaMonomial := by
  have halg := algebraicIndependent_zetaTwo_oddZeta hIndep
  rw [linearIndependent_iff']
  intro s c hc i hi
  let P : MvPolynomial ℕ qbar := ∑ e ∈ s, MvPolynomial.monomial e (c e)
  have haeval : MvPolynomial.aeval singleZetaGenerators P = 0 := by
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    calc ∑ e ∈ s, algebraMap qbar ℂ (c e) * e.prod (fun j k => singleZetaGenerators j ^ k)
        = ∑ e ∈ s, c e • singleZetaMonomial e := by
          refine Finset.sum_congr rfl fun e _ => rfl
      _ = 0 := hc
  have hP0 : P = 0 := halg (by simpa using haeval)
  have hcoeff : P.coeff i = 0 := by rw [hP0]; simp
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro e _ hne
    simp [MvPolynomial.coeff_monomial, hne]
  · intro hnot; exact absurd hi hnot

theorem linearIndependent_singleZetaMonomial_rat (hIndep : OAI.AlgebraicIndependentPiOddZeta) :
    LinearIndependent ℚ singleZetaMonomial := by
  have hqbar := linearIndependent_singleZetaMonomial_qbar hIndep
  exact hqbar.restrict_scalars' ℚ

theorem singleZetaPolySpace_qbar_finrank (hIndep : OAI.AlgebraicIndependentPiOddZeta) (w : ℕ) :
    Module.finrank qbar (singleZetaPolySpace qbar w) = singleZetaPartitionCount w := by
  let v : {e : ℕ →₀ ℕ // monomialWeight e = w} → singleZetaPolySpace qbar w :=
    fun e => ⟨singleZetaMonomial e.1, singleZetaMonomial_mem_singleZetaPolySpace qbar e.2⟩
  have hv_li : LinearIndependent qbar v := by
    refine LinearIndependent.of_comp (singleZetaPolySpace qbar w).subtype ?_
    exact (linearIndependent_singleZetaMonomial_qbar hIndep).comp Subtype.val Subtype.val_injective
  have hv_span : ⊤ ≤ Submodule.span qbar (Set.range v) := by
    suffices h : ∀ z (hz : z ∈ singleZetaPolySpace qbar w),
        (⟨z, hz⟩ : singleZetaPolySpace qbar w) ∈ Submodule.span qbar (Set.range v) by
      exact fun ⟨z, hz⟩ _ => h z hz
    intro z hz
    unfold singleZetaPolySpace at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨e, he, rfl⟩
      exact Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y hx hy ih₁ ih₂ =>
      exact Submodule.add_mem _ ih₁ ih₂
    | smul a x hx ih =>
      exact Submodule.smul_mem _ a ih
  let B : Module.Basis {e : ℕ →₀ ℕ // monomialWeight e = w} qbar (singleZetaPolySpace qbar w) :=
    Module.Basis.mk hv_li hv_span
  rw [Module.finrank_eq_card_basis B, card_exp_eq_singleZetaPartitionCount]

theorem singleZetaPolySpace_rat_finrank (hIndep : OAI.AlgebraicIndependentPiOddZeta) (w : ℕ) :
    Module.finrank ℚ (singleZetaPolySpace ℚ w) = singleZetaPartitionCount w := by
  let v : {e : ℕ →₀ ℕ // monomialWeight e = w} → singleZetaPolySpace ℚ w :=
    fun e => ⟨singleZetaMonomial e.1, singleZetaMonomial_mem_singleZetaPolySpace ℚ e.2⟩
  have hv_li : LinearIndependent ℚ v := by
    refine LinearIndependent.of_comp (singleZetaPolySpace ℚ w).subtype ?_
    exact (linearIndependent_singleZetaMonomial_rat hIndep).comp Subtype.val Subtype.val_injective
  have hv_span : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    suffices h : ∀ z (hz : z ∈ singleZetaPolySpace ℚ w),
        (⟨z, hz⟩ : singleZetaPolySpace ℚ w) ∈ Submodule.span ℚ (Set.range v) by
      exact fun ⟨z, hz⟩ _ => h z hz
    intro z hz
    unfold singleZetaPolySpace at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨e, he, rfl⟩
      exact Submodule.subset_span ⟨⟨e, he⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y hx hy ih₁ ih₂ =>
      exact Submodule.add_mem _ ih₁ ih₂
    | smul a x hx ih =>
      exact Submodule.smul_mem _ a ih
  let B : Module.Basis {e : ℕ →₀ ℕ // monomialWeight e = w} ℚ (singleZetaPolySpace ℚ w) :=
    Module.Basis.mk hv_li hv_span
  rw [Module.finrank_eq_card_basis B, card_exp_eq_singleZetaPartitionCount]

theorem singleZetaPolySpace_finrank (hIndep : OAI.AlgebraicIndependentPiOddZeta) (w : ℕ) :
    Module.finrank qbar (singleZetaPolySpace qbar w) = singleZetaPartitionCount w ∧
      Module.finrank ℚ (singleZetaPolySpace ℚ w) = singleZetaPartitionCount w :=
  ⟨singleZetaPolySpace_qbar_finrank hIndep w, singleZetaPolySpace_rat_finrank hIndep w⟩

end SingleZetaDimension

/-! ## Part 3: Exact Reduction for Weights ≤ 7 & Exact First Irreducible Weight = 8 -/

section WeightEightThreshold

/-- Structurally recursive computable enumerator of non-decreasing lists of parts `≥ m`
in `{2} ∪ {2k + 3}` summing to `w` (with step budget `fuel`). -/
def szPartitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, w => if w = 0 then [[]] else []
  | fuel + 1, m, w =>
    if w = 0 then [[]]
    else
      ((List.range (w + 1)).filter (fun x => m ≤ x ∧ (x = 2 ∨ (3 ≤ x ∧ x % 2 = 1)))).flatMap
        (fun x => (szPartitionsFuel fuel x (w - x)).map (x :: ·))

/-- Computable enumerator of non-decreasing lists of parts `≥ m` in `{2} ∪ {2k + 3}` summing to `w`. -/
def szPartitionsAux (m w : ℕ) : List (List ℕ) :=
  szPartitionsFuel w m w

lemma mem_szPartitionsFuel_iff (fuel m w : ℕ) (hfuel : w ≤ fuel) (l : List ℕ) :
    l ∈ szPartitionsFuel fuel m w ↔
      l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, m ≤ x ∧ IsSingleZetaPart x) ∧ l.sum = w := by
  induction fuel generalizing m w l with
  | zero =>
    have hw : w = 0 := by omega
    subst hw
    simp only [szPartitionsFuel, ↓reduceIte, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨List.Pairwise.nil, fun _ hx => by simp at hx, rfl⟩
    · rintro ⟨_, hmem, hsum⟩
      cases l with
      | nil => rfl
      | cons x t =>
        have hx := (hmem x (by simp)).2
        simp only [List.sum_cons] at hsum
        rcases hx with rfl | ⟨hx3, _⟩ <;> omega
  | succ fuel ih =>
    rw [szPartitionsFuel]
    split_ifs with hw
    · subst hw
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨List.Pairwise.nil, fun _ hx => by simp at hx, rfl⟩
      · rintro ⟨_, hmem, hsum⟩
        cases l with
        | nil => rfl
        | cons x t =>
          have hx := (hmem x (by simp)).2
          simp only [List.sum_cons] at hsum
          rcases hx with rfl | ⟨hx3, _⟩ <;> omega
    · rw [List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, hl⟩
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
        rcases List.mem_map.mp hl with ⟨t, ht, rfl⟩
        have hx_pos : 0 < x := by rcases hx.2.2 with rfl | ⟨hx3, _⟩ <;> omega
        rw [ih x (w - x) (by omega) t] at ht
        rcases ht with ⟨hpw, hmem, hsum⟩
        have hx_part : IsSingleZetaPart x := by
          rcases hx.2.2 with rfl | ⟨hx3, hmod⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx3, Nat.odd_iff.mpr hmod⟩
        refine ⟨List.pairwise_cons.mpr ⟨fun y hy => (hmem y hy).1, hpw⟩, fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hyt
          · exact ⟨hx.2.1, hx_part⟩
          · exact ⟨le_trans hx.2.1 (hmem y hyt).1, (hmem y hyt).2⟩
        · rw [List.sum_cons]
          omega
      · rintro ⟨hpw, hmem, hsum⟩
        cases l with
        | nil => simp at hsum; exact absurd hsum.symm hw
        | cons x t =>
          have hx_info := hmem x (by simp)
          have hx_le_w : x ≤ w := by
            simp only [List.sum_cons] at hsum
            omega
          have hx_mod : x = 2 ∨ (3 ≤ x ∧ x % 2 = 1) := by
            rcases hx_info.2 with rfl | ⟨hx3, hodd⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx3, Nat.odd_iff.mp hodd⟩
          have hx_filt : x ∈ (List.range (w + 1)).filter
              (fun y => m ≤ y ∧ (y = 2 ∨ (3 ≤ y ∧ y % 2 = 1))) := by
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨by omega, hx_info.1, hx_mod⟩
          refine ⟨x, hx_filt, List.mem_map.mpr ⟨t, ?_, rfl⟩⟩
          have hx_pos : 0 < x := by rcases hx_info.2 with rfl | ⟨hx3, _⟩ <;> omega
          rw [ih x (w - x) (by omega) t]
          rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw_t⟩
          refine ⟨hpw_t, fun y hy => ⟨hhead y hy, (hmem y (by simp [hy])).2⟩, ?_⟩
          simp only [List.sum_cons] at hsum
          omega

lemma mem_szPartitionsAux_iff (m w : ℕ) (l : List ℕ) :
    l ∈ szPartitionsAux m w ↔
      l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, m ≤ x ∧ IsSingleZetaPart x) ∧ l.sum = w :=
  mem_szPartitionsFuel_iff w m w (le_refl w) l

lemma nodup_szPartitionsFuel (fuel m w : ℕ) : (szPartitionsFuel fuel m w).Nodup := by
  induction fuel generalizing m w with
  | zero =>
    rw [szPartitionsFuel]
    split_ifs <;> simp
  | succ fuel ih =>
    rw [szPartitionsFuel]
    split_ifs with hw
    · simp
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ => (ih x (w - x)).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      refine List.Pairwise.imp (fun {x y} hne l hl₁ hl₂ => ?_) (List.nodup_range.filter _)
      rcases List.mem_map.mp hl₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hl₂ with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm

lemma nodup_szPartitionsAux (m w : ℕ) : (szPartitionsAux m w).Nodup :=
  nodup_szPartitionsFuel w m w

lemma singleZetaPartitionCount_eq_length (w : ℕ) :
    singleZetaPartitionCount w = (szPartitionsAux 2 w).length := by
  unfold singleZetaPartitionCount
  let L := szPartitionsAux 2 w
  let e : {p : w.Partition // p ∈ Nat.Partition.restricted w IsSingleZetaPart} ≃
      {l : List ℕ // l ∈ L} :=
    { toFun := fun p => ⟨p.1.parts.sort (· ≤ ·), by
        rw [mem_szPartitionsAux_iff]
        have hp := p.2
        unfold Nat.Partition.restricted at hp
        rw [Finset.mem_filter] at hp
        refine ⟨Multiset.pairwise_sort _ _, fun x hx => ?_, ?_⟩
        · have hx' : x ∈ p.1.parts := (Multiset.mem_sort (· ≤ ·)).mp hx
          have hx_part := hp.2 x hx'
          refine ⟨?_, hx_part⟩
          rcases hx_part with rfl | ⟨hx3, _⟩ <;> omega
        · have hsum_sort : (p.1.parts.sort (· ≤ ·)).sum = p.1.parts.sum :=
            congrArg Multiset.sum (Multiset.sort_eq p.1.parts (· ≤ ·))
          rw [hsum_sort, p.1.parts_sum]⟩
      invFun := fun l =>
        have hl := (mem_szPartitionsAux_iff 2 w l.1).mp l.2
        ⟨⟨(l.1 : Multiset ℕ), fun {x} hx => by
          have hx' := (hl.2.1 x (Multiset.mem_coe.mp hx)).1
          omega, by simpa using hl.2.2⟩, by
          unfold Nat.Partition.restricted
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, fun x hx => (hl.2.1 x (Multiset.mem_coe.mp hx)).2⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.sort_eq p.1.parts (· ≤ ·)
      right_inv := fun l => by
        apply Subtype.ext
        have hl := ((mem_szPartitionsAux_iff 2 w l.1).mp l.2).1
        have hperm : ((l.1 : Multiset ℕ).sort (· ≤ ·)).Perm l.1 := by
          rw [← Multiset.coe_eq_coe]
          exact Multiset.sort_eq (l.1 : Multiset ℕ) (· ≤ ·)
        exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hab hba)
          (Multiset.pairwise_sort (l.1 : Multiset ℕ) (· ≤ ·)) hl hperm }
  rw [← Fintype.card_coe, Fintype.card_congr e]
  let e2 : {l : List ℕ // l ∈ L} ≃ {l : List ℕ // l ∈ L.toFinset} :=
    Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [Fintype.card_congr e2, Fintype.card_coe, List.toFinset_card_of_nodup (nodup_szPartitionsAux 2 w)]

lemma singleZetaPartitionCount_zero : singleZetaPartitionCount 0 = 1 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_one : singleZetaPartitionCount 1 = 0 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_two : singleZetaPartitionCount 2 = 1 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_three : singleZetaPartitionCount 3 = 1 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_four : singleZetaPartitionCount 4 = 1 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_five : singleZetaPartitionCount 5 = 2 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_six : singleZetaPartitionCount 6 = 2 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_seven : singleZetaPartitionCount 7 = 3 := by
  rw [singleZetaPartitionCount_eq_length]; rfl
lemma singleZetaPartitionCount_eight : singleZetaPartitionCount 8 = 3 := by
  rw [singleZetaPartitionCount_eq_length]; rfl

lemma zagierDim_five : zagierDim 5 = 2 := by
  rw [zagierDim_add_three 2, zagierDim_three, zagierDim_two]
lemma zagierDim_six : zagierDim 6 = 2 := by
  rw [zagierDim_add_three 3, zagierDim_four, zagierDim_three]
lemma zagierDim_seven : zagierDim 7 = 3 := by
  rw [zagierDim_add_three 4, zagierDim_five, zagierDim_four]
lemma zagierDim_eight : zagierDim 8 = 4 := by
  rw [zagierDim_add_three 5, zagierDim_six, zagierDim_five]

theorem singleZetaPartitionCount_eq_zagierDim_of_le_seven {w : ℕ} (hw : w ≤ 7) :
    singleZetaPartitionCount w = zagierDim w := by
  interval_cases w
  · rw [singleZetaPartitionCount_zero, zagierDim_zero]
  · rw [singleZetaPartitionCount_one, zagierDim_one]
  · rw [singleZetaPartitionCount_two, zagierDim_two]
  · rw [singleZetaPartitionCount_three, zagierDim_three]
  · rw [singleZetaPartitionCount_four, zagierDim_four]
  · rw [singleZetaPartitionCount_five, zagierDim_five]
  · rw [singleZetaPartitionCount_six, zagierDim_six]
  · rw [singleZetaPartitionCount_seven, zagierDim_seven]

theorem singleZetaPartitionCount_eight_lt_zagierDim_eight :
    singleZetaPartitionCount 8 < zagierDim 8 := by
  rw [singleZetaPartitionCount_eight, zagierDim_eight]
  omega

/-- Exact reduction for weights `w ≤ 7` over `qbar`: every MZV of weight `≤ 7` is a
`qbar`-polynomial in single zeta values. -/
theorem singleZetaPolySpace_eq_mzvSpace_of_le_seven
    (hAlg : OAI.HoffmanBasisAlg) (hIndep : OAI.AlgebraicIndependentPiOddZeta)
    {w : ℕ} (hw : w ≤ 7) :
    singleZetaPolySpace qbar w = mzvSpace qbar w := by
  have hle : singleZetaPolySpace qbar w ≤ mzvSpace qbar w := singleZetaPolySpace_qbar_le_mzvSpace w
  have hfin_mzv : FiniteDimensional qbar (mzvSpace qbar w) := by
    have hfin : FiniteDimensional qbar
        (Submodule.span qbar (Set.range (fun u : HoffmanWord w => mzv u.1))) :=
      FiniteDimensional.span_of_finite qbar (Set.finite_range _)
    rwa [← hAlg.1 w] at hfin
  have hrank : Module.finrank qbar (singleZetaPolySpace qbar w) =
      Module.finrank qbar (mzvSpace qbar w) := by
    rw [singleZetaPolySpace_qbar_finrank hIndep w, mzvSpace_qbar_finrank hAlg w,
      singleZetaPartitionCount_eq_zagierDim_of_le_seven hw]
  exact Submodule.eq_of_le_of_finrank_eq hle hrank

/-- Exact reduction for weights `w ≤ 7` over `ℚ` (under `OAI.HoffmanBasisRat`). -/
theorem singleZetaPolySpace_rat_eq_mzvSpace_of_le_seven
    (hRat : OAI.HoffmanBasisRat) (hIndep : OAI.AlgebraicIndependentPiOddZeta)
    {w : ℕ} (hw : w ≤ 7) :
    singleZetaPolySpace ℚ w = mzvSpace ℚ w := by
  have hle : singleZetaPolySpace ℚ w ≤ mzvSpace ℚ w := singleZetaPolySpace_rat_le_mzvSpace w
  have hfin_mzv : FiniteDimensional ℚ (mzvSpace ℚ w) := by
    have hfin : FiniteDimensional ℚ
        (Submodule.span ℚ (Set.range (fun u : HoffmanWord w => mzv u.1))) :=
      FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
    rwa [← hRat.1 w] at hfin
  have hrank : Module.finrank ℚ (singleZetaPolySpace ℚ w) =
      Module.finrank ℚ (mzvSpace ℚ w) := by
    rw [singleZetaPolySpace_rat_finrank hIndep w, mzvSpace_rat_finrank hRat w,
      singleZetaPartitionCount_eq_zagierDim_of_le_seven hw]
  exact Submodule.eq_of_le_of_finrank_eq hle hrank

/-- Strict inclusion at weight 8: $\dim_{\overline{\mathbb{Q}}} \text{SingleZeta}_8 = 3 < 4 = \dim_{\overline{\mathbb{Q}}} \mathcal{Z}_{\overline{\mathbb{Q}}, 8}$. -/
theorem singleZetaPolySpace_lt_mzvSpace_eight
    (hAlg : OAI.HoffmanBasisAlg) (hIndep : OAI.AlgebraicIndependentPiOddZeta) :
    singleZetaPolySpace qbar 8 < mzvSpace qbar 8 := by
  refine lt_of_le_of_ne (singleZetaPolySpace_qbar_le_mzvSpace 8) ?_
  intro heq
  have h1 := singleZetaPolySpace_qbar_finrank hIndep 8
  have h2 := mzvSpace_qbar_finrank hAlg 8
  rw [heq, h2, singleZetaPartitionCount_eight, zagierDim_eight] at h1
  omega

private lemma mzv_two_mul_mem_singleZetaPolySpace (m : ℕ) (hm : 1 ≤ m) :
    mzv [2 * m] ∈ singleZetaPolySpace ℚ (2 * m) := by
  have hm_ne : m ≠ 0 := by omega
  have hm2 : 2 ≤ 2 * m := by omega
  let q : ℚ := (-1) ^ (m + 1) * (2 : ℚ) ^ (2 * m - 1) * bernoulli (2 * m) / ((2 * m)! : ℚ)
  have hzeta : riemannZeta ((2 * m : ℕ) : ℂ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * m) := by
    have := riemannZeta_two_mul_nat hm_ne
    simp only [q]
    push_cast at this ⊢
    rw [this]
    ring
  have hpi2 : (Real.pi : ℂ) ^ 2 = (6 : ℚ) • singleZetaGenerators 0 := by
    simp only [singleZetaGenerators, riemannZeta_two, Algebra.smul_def, eq_ratCast]
    push_cast
    ring
  have heq : mzv [2 * m] = (q * (6 : ℚ) ^ m) • singleZetaMonomial (Finsupp.single 0 m) := by
    rw [mzv_singleton hm2, hzeta, singleZetaMonomial_single]
    have hpow : (Real.pi : ℂ) ^ (2 * m) = ((Real.pi : ℂ) ^ 2) ^ m := by rw [pow_mul]
    rw [hpow, hpi2, Algebra.smul_def, eq_ratCast, mul_pow, Algebra.smul_def, eq_ratCast]
    push_cast
    ring
  rw [heq]
  exact Submodule.smul_mem _ _
    (singleZetaMonomial_mem_singleZetaPolySpace ℚ (by simp [monomialWeight_single, singleZetaWeight]; ring))

private lemma stuffle_two_two : stuffle [2] [2] = [[2, 2], [2, 2], [4]] := by
  simp only [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.reduceAdd]

private lemma stuffle_two_four : stuffle [2] [4] = [[2, 4], [4, 2], [6]] := by
  simp only [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.reduceAdd]

private lemma stuffle_two_two_two :
    stuffle [2] [2, 2] = [[2, 2, 2], [2, 2, 2], [2, 2, 2], [2, 4], [4, 2]] := by
  simp only [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.reduceAdd]

private lemma stuffle_two_six : stuffle [2] [6] = [[2, 6], [6, 2], [8]] := by
  simp only [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.reduceAdd]

private lemma stuffle_four_two : stuffle [4] [2] = [[4, 2], [2, 4], [6]] := by
  simp only [stuffle_cons_cons, stuffle_nil_left, stuffle_nil_right, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.reduceAdd]

private lemma stuffle_four_two_two :
    stuffle [4] [2, 2] = [[4, 2, 2], [2, 4, 2], [2, 2, 4], [2, 6], [6, 2]] := by
  rw [stuffle_cons_cons, stuffle_nil_left, stuffle_four_two, stuffle_nil_left]
  simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, Nat.reduceAdd]

private lemma stuffle_two_two_two_two :
    stuffle [2] [2, 2, 2] =
      [[2, 2, 2, 2], [2, 2, 2, 2], [2, 2, 2, 2], [2, 2, 2, 2], [2, 2, 4], [2, 4, 2], [4, 2, 2]] := by
  rw [stuffle_cons_cons, stuffle_nil_left, stuffle_two_two_two, stuffle_nil_left]
  simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, Nat.reduceAdd]

private lemma mzv_two_two_mem_singleZetaPolySpace :
    mzv [2, 2] ∈ singleZetaPolySpace ℚ 4 := by
  have h2 : mzv [2] ∈ singleZetaPolySpace ℚ 2 := mzv_two_mul_mem_singleZetaPolySpace 1 (le_refl 1)
  have h4 : mzv [4] ∈ singleZetaPolySpace ℚ 4 := mzv_two_mul_mem_singleZetaPolySpace 2 (by omega)
  have ha2 : IsAdmissible [2] := isAdmissible_singleton (le_refl 2)
  have s2_2 : mzv [2] * mzv [2] = 2 * mzv [2, 2] + mzv [4] := by
    rw [mzv_mul_eq_stuffle ha2 ha2, stuffle_two_two]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have heq : mzv [2, 2] = (1 / 2 : ℚ) • (mzv [2] * mzv [2] - mzv [4]) := by
    rw [Algebra.smul_def, eq_ratCast, s2_2]
    push_cast
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (singleZetaPolySpace_mul_mem ℚ h2 h2) h4)

private lemma mzv_two_two_two_mem_singleZetaPolySpace :
    mzv [2, 2, 2] ∈ singleZetaPolySpace ℚ 6 := by
  have h2 : mzv [2] ∈ singleZetaPolySpace ℚ 2 := mzv_two_mul_mem_singleZetaPolySpace 1 (le_refl 1)
  have h4 : mzv [4] ∈ singleZetaPolySpace ℚ 4 := mzv_two_mul_mem_singleZetaPolySpace 2 (by omega)
  have h6 : mzv [6] ∈ singleZetaPolySpace ℚ 6 := mzv_two_mul_mem_singleZetaPolySpace 3 (by omega)
  have h22 : mzv [2, 2] ∈ singleZetaPolySpace ℚ 4 := mzv_two_two_mem_singleZetaPolySpace
  have ha2 : IsAdmissible [2] := isAdmissible_singleton (le_refl 2)
  have ha4 : IsAdmissible [4] := isAdmissible_singleton (by omega)
  have ha22 : IsAdmissible [2, 2] := ⟨fun x hx => by simp at hx; omega, by simp⟩
  have s2_4 : mzv [2] * mzv [4] = mzv [2, 4] + mzv [4, 2] + mzv [6] := by
    rw [mzv_mul_eq_stuffle ha2 ha4, stuffle_two_four]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have s2_22 : mzv [2] * mzv [2, 2] = 3 * mzv [2, 2, 2] + mzv [2, 4] + mzv [4, 2] := by
    rw [mzv_mul_eq_stuffle ha2 ha22, stuffle_two_two_two]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have heq : mzv [2, 2, 2] = (1 / 3 : ℚ) • (mzv [2] * mzv [2, 2] - mzv [2] * mzv [4] + mzv [6]) := by
    rw [Algebra.smul_def, eq_ratCast, s2_22, s2_4]
    push_cast
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _
    (singleZetaPolySpace_mul_mem ℚ h2 h22) (singleZetaPolySpace_mul_mem ℚ h2 h4)) h6)

/-- Unconditionally, $\zeta(2,2,2,2)$ lies in `singleZetaPolySpace ℚ 8` (via stuffle
identities reducing $\zeta(2,2,2,2)$ to $\zeta(2), \zeta(4), \zeta(6), \zeta(8)$). -/
theorem mzv_two_two_two_two_mem_singleZetaPolySpace :
    mzv [2, 2, 2, 2] ∈ singleZetaPolySpace ℚ 8 := by
  have h2 : mzv [2] ∈ singleZetaPolySpace ℚ 2 := mzv_two_mul_mem_singleZetaPolySpace 1 (le_refl 1)
  have h4 : mzv [4] ∈ singleZetaPolySpace ℚ 4 := mzv_two_mul_mem_singleZetaPolySpace 2 (by omega)
  have h6 : mzv [6] ∈ singleZetaPolySpace ℚ 6 := mzv_two_mul_mem_singleZetaPolySpace 3 (by omega)
  have h8 : mzv [8] ∈ singleZetaPolySpace ℚ 8 := mzv_two_mul_mem_singleZetaPolySpace 4 (by omega)
  have h22 : mzv [2, 2] ∈ singleZetaPolySpace ℚ 4 := mzv_two_two_mem_singleZetaPolySpace
  have h222 : mzv [2, 2, 2] ∈ singleZetaPolySpace ℚ 6 := mzv_two_two_two_mem_singleZetaPolySpace
  have ha2 : IsAdmissible [2] := isAdmissible_singleton (le_refl 2)
  have ha6 : IsAdmissible [6] := isAdmissible_singleton (by omega)
  have ha22 : IsAdmissible [2, 2] := ⟨fun x hx => by simp at hx; omega, by simp⟩
  have ha222 : IsAdmissible [2, 2, 2] := ⟨fun x hx => by simp at hx; omega, by simp⟩
  have s2_6 : mzv [2] * mzv [6] = mzv [2, 6] + mzv [6, 2] + mzv [8] := by
    rw [mzv_mul_eq_stuffle ha2 ha6, stuffle_two_six]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have s4_22 : mzv [4] * mzv [2, 2] =
      mzv [4, 2, 2] + mzv [2, 4, 2] + mzv [2, 2, 4] + mzv [2, 6] + mzv [6, 2] := by
    rw [mzv_mul_eq_stuffle ha2 ha22 |> fun _ => mzv_mul_eq_stuffle (isAdmissible_singleton (by omega)) ha22, stuffle_four_two_two]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have s2_222 : mzv [2] * mzv [2, 2, 2] =
      4 * mzv [2, 2, 2, 2] + mzv [2, 2, 4] + mzv [2, 4, 2] + mzv [4, 2, 2] := by
    rw [mzv_mul_eq_stuffle ha2 ha222, stuffle_two_two_two_two]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have heq : mzv [2, 2, 2, 2] =
      (1 / 4 : ℚ) • (mzv [2] * mzv [2, 2, 2] - mzv [4] * mzv [2, 2] + mzv [2] * mzv [6] - mzv [8]) := by
    rw [Algebra.smul_def, eq_ratCast, s2_222, s4_22, s2_6]
    push_cast
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
    (singleZetaPolySpace_mul_mem ℚ h2 h222) (singleZetaPolySpace_mul_mem ℚ h4 h22))
    (singleZetaPolySpace_mul_mem ℚ h2 h6)) h8)

private lemma singleZetaPolySpace_rat_subset_qbar (w : ℕ) :
    (singleZetaPolySpace ℚ w : Set ℂ) ⊆ (singleZetaPolySpace qbar w : Set ℂ) := by
  intro z hz
  change z ∈ singleZetaPolySpace qbar w
  unfold singleZetaPolySpace at hz ⊢
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [show a • x = (algebraMap ℚ qbar a) • x by simp [Algebra.smul_def]]
    exact Submodule.smul_mem _ _ hx

private lemma hoffmanWord_eight_mem (u : HoffmanWord 8) :
    u.1 = [2, 2, 2, 2] ∨ u.1 = [2, 3, 3] ∨ u.1 = [3, 2, 3] ∨ u.1 = [3, 3, 2] := by
  have hu : u.1 ∈ hoffmanWordFinset 8 := (mem_hoffmanWordFinset_iff 8 u.1).mpr u.2
  have hset : hoffmanWordFinset 8 = {[2, 2, 2, 2], [2, 3, 3], [3, 2, 3], [3, 3, 2]} := by
    decide
  rw [hset] at hu
  simpa using hu

private lemma finset_sum_finsupp_apply {ι α : Type*} (s : Finset ι) (g : ι → α →₀ ℂ) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.coe_add, Pi.add_apply, ih]

private lemma finset_sum_finsupp_sum {ι α : Type*} (s : Finset ι) (g : ι → α →₀ ℂ) :
    ((∑ i ∈ s, g i).sum fun _ xi => xi) = ∑ i ∈ s, (g i).sum fun _ xi => xi := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Finsupp.sum_add_index' (by simp) (by intros; simp), ih]

private lemma singleZetaAdjoin_subset_iSup :
    (Algebra.adjoin qbar (Set.range singleZetaGenerators) : Set ℂ) ⊆
      (⨆ w : ℕ, singleZetaPolySpace qbar w : Submodule qbar ℂ) := by
  let S : Subalgebra qbar ℂ :=
    { carrier := (⨆ w : ℕ, singleZetaPolySpace qbar w : Submodule qbar ℂ)
      mul_mem' := fun {x y} hx hy => by
        rw [SetLike.mem_coe, Submodule.mem_iSup_iff_exists_finsupp] at hx hy ⊢
        rcases hx with ⟨fx, hfx, rfl⟩
        rcases hy with ⟨fy, hfy, rfl⟩
        let f : ℕ →₀ ℂ :=
          ∑ a ∈ fx.support, ∑ b ∈ fy.support, Finsupp.single (a + b) (fx a * fy b)
        refine ⟨f, fun w => ?_, ?_⟩
        · dsimp [f]
          rw [finset_sum_finsupp_apply]
          refine Submodule.sum_mem _ fun a _ => ?_
          rw [finset_sum_finsupp_apply]
          refine Submodule.sum_mem _ fun b _ => ?_
          by_cases hw : w = a + b
          · subst hw
            simp only [Finsupp.single_eq_same]
            exact singleZetaPolySpace_mul_mem qbar (hfx a) (hfy b)
          · rw [Finsupp.single_eq_of_ne hw]
            exact Submodule.zero_mem _
        · dsimp [f]
          rw [finset_sum_finsupp_sum]
          have h1 : (fx.sum fun _ c => c) * (fy.sum fun _ d => d) =
              ∑ a ∈ fx.support, ∑ b ∈ fy.support, fx a * fy b := by
            rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
          rw [h1]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [finset_sum_finsupp_sum]
          refine Finset.sum_congr rfl fun b _ => by simp only [Finsupp.sum_single_index]
      one_mem' := by
        rw [SetLike.mem_coe]
        refine Submodule.mem_iSup_of_mem 0 ?_
        simpa [singleZetaMonomial_zero] using
          singleZetaMonomial_mem_singleZetaPolySpace qbar monomialWeight_zero
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun r => by
        rw [SetLike.mem_coe]
        refine Submodule.mem_iSup_of_mem 0 ?_
        have hr : (algebraMap qbar ℂ) r = r • singleZetaMonomial 0 := by
          simp [singleZetaMonomial_zero, Algebra.smul_def]
        rw [hr]
        exact Submodule.smul_mem _ _
          (singleZetaMonomial_mem_singleZetaPolySpace qbar monomialWeight_zero) }
  have hle : Algebra.adjoin qbar (Set.range singleZetaGenerators) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro z ⟨i, rfl⟩
    change singleZetaGenerators i ∈ (⨆ w : ℕ, singleZetaPolySpace qbar w : Submodule qbar ℂ)
    refine Submodule.mem_iSup_of_mem (singleZetaWeight i) ?_
    simpa [singleZetaMonomial_single] using
      singleZetaMonomial_mem_singleZetaPolySpace qbar (monomialWeight_single i 1)
  exact hle

lemma mzvSpace_eight_inter_singleZetaAdjoin_subset
    (hAlg : OAI.HoffmanBasisAlg) {z : ℂ}
    (hz8 : z ∈ mzvSpace qbar 8)
    (hz_adj : z ∈ Algebra.adjoin qbar (Set.range singleZetaGenerators)) :
    z ∈ singleZetaPolySpace qbar 8 := by
  have hz_sup : z ∈ ⨆ w : ℕ, singleZetaPolySpace qbar w := singleZetaAdjoin_subset_iSup hz_adj
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hz_sup
  rcases hz_sup with ⟨f, hf, hsum⟩
  let g : ℕ →₀ ℂ := Finsupp.single 8 z
  let S : Finset ℕ := insert 8 f.support
  have hsum_diff : ∑ w ∈ S, (f w - g w) = 0 := by
    have hf_sum : ∑ w ∈ S, f w = f.sum fun _ x => x := by
      rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert 8 f.support)]
      intro w _ hw
      exact Finsupp.notMem_support_iff.mp hw
    have hg_sum : ∑ w ∈ S, g w = z := by
      rw [Finset.sum_eq_single 8]
      · simp [g]
      · intro w _ hw
        simp [g, hw]
      · intro h8
        exact absurd (Finset.mem_insert_self 8 f.support) h8
    rw [Finset.sum_sub_distrib, hf_sum, hsum, hg_sum, sub_self]
  have hmem_mzv : ∀ w ∈ S, f w - g w ∈ mzvSpace qbar w := fun w _ => by
    refine Submodule.sub_mem _ (singleZetaPolySpace_qbar_le_mzvSpace w (hf w)) ?_
    by_cases hw : w = 8
    · subst hw; simpa [g] using hz8
    · simp [g, hw]
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (mzvSpace_qbar_iSupIndep hAlg) S (fun w => f w - g w) hmem_mzv hsum_diff
  have h8 := hzero 8 (Finset.mem_insert_self 8 f.support)
  simp only [g, Finsupp.single_eq_same, sub_eq_zero] at h8
  rw [← h8]
  exact hf 8

lemma adjoin_singleZetaGenerators_eq_pi_sq_oddZeta :
    Algebra.adjoin qbar (Set.range singleZetaGenerators) =
      Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    cases i with
    | zero =>
      change riemannZeta 2 ∈ _
      rw [riemannZeta_two]
      have hmem : (Real.pi : ℂ) ^ 2 ∈ Algebra.adjoin qbar (Set.range (fun
          | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
          | some k => riemannZeta (2 * k + 3))) :=
        Algebra.subset_adjoin ⟨none, rfl⟩
      have h6 : (algebraMap qbar ℂ) ((1 / 6 : ℚ) : qbar) = 1 / 6 := by
        apply eq_div_of_mul_eq (by norm_num)
        have hmul : ((1 / 6 : ℚ) : qbar) * (6 : qbar) = 1 := by
          rw [← Rat.cast_ofNat (α := qbar) 6, ← Rat.cast_mul]
          norm_num
        calc (algebraMap qbar ℂ) ((1 / 6 : ℚ) : qbar) * 6
            = (algebraMap qbar ℂ) (((1 / 6 : ℚ) : qbar) * (6 : qbar)) := by rw [map_mul, map_ofNat]
          _ = 1 := by rw [hmul, map_one]
      have heq : (Real.pi : ℂ) ^ 2 / 6 = ((1 / 6 : ℚ) : qbar) • (Real.pi : ℂ) ^ 2 := by
        rw [Algebra.smul_def, h6]
        ring
      rw [heq]
      exact Subalgebra.smul_mem _ hmem _
    | succ k =>
      exact Algebra.subset_adjoin ⟨some k, rfl⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    cases o with
    | none =>
      have hmem : riemannZeta 2 ∈ Algebra.adjoin qbar (Set.range singleZetaGenerators) :=
        Algebra.subset_adjoin ⟨0, rfl⟩
      have heq : (Real.pi : ℂ) ^ 2 = (6 : qbar) • riemannZeta 2 := by
        rw [riemannZeta_two, Algebra.smul_def]
        simp only [map_ofNat]
        ring
      rw [heq]
      exact Subalgebra.smul_mem _ hmem _
    | some k =>
      exact Algebra.subset_adjoin ⟨k + 1, rfl⟩

/-- **Exact Weight-8 Irreducibility Theorem** (over $\overline{\mathbb{Q}}[\zeta(2), \zeta(3), \zeta(5), \dots] = \overline{\mathbb{Q}}[\pi^2, \zeta(3), \zeta(5), \dots]$):
At least one of the three remaining Hoffman words $\zeta(2,3,3), \zeta(3,2,3), \zeta(3,3,2)$
of weight $8$ does NOT belong to $\overline{\mathbb{Q}}[\pi^2, \zeta(3), \zeta(5), \dots]$. -/
theorem exists_irreducible_hoffman_weight_eight
    (hAlg : OAI.HoffmanBasisAlg) (hIndep : OAI.AlgebraicIndependentPiOddZeta) :
    mzv [2, 3, 3] ∉ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) ∨
      mzv [3, 2, 3] ∉ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) ∨
      mzv [3, 3, 2] ∉ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) := by
  by_contra hAll
  push Not at hAll
  rcases hAll with ⟨h233, h323, h332⟩
  rw [← adjoin_singleZetaGenerators_eq_pi_sq_oddZeta] at h233 h323 h332
  have h233_sz : mzv [2, 3, 3] ∈ singleZetaPolySpace qbar 8 :=
    mzvSpace_eight_inter_singleZetaAdjoin_subset hAlg
      (mzv_mem_mzvSpace qbar (show IsAdmissible [2, 3, 3] from
        ⟨fun x hx => by simp at hx; omega, by simp⟩)) h233
  have h323_sz : mzv [3, 2, 3] ∈ singleZetaPolySpace qbar 8 :=
    mzvSpace_eight_inter_singleZetaAdjoin_subset hAlg
      (mzv_mem_mzvSpace qbar (show IsAdmissible [3, 2, 3] from
        ⟨fun x hx => by simp at hx; omega, by simp⟩)) h323
  have h332_sz : mzv [3, 3, 2] ∈ singleZetaPolySpace qbar 8 :=
    mzvSpace_eight_inter_singleZetaAdjoin_subset hAlg
      (mzv_mem_mzvSpace qbar (show IsAdmissible [3, 3, 2] from
        ⟨fun x hx => by simp at hx; omega, by simp⟩)) h332
  have h2222_sz : mzv [2, 2, 2, 2] ∈ singleZetaPolySpace qbar 8 :=
    singleZetaPolySpace_rat_subset_qbar 8 mzv_two_two_two_two_mem_singleZetaPolySpace
  have hspan_le : Submodule.span qbar (Set.range (fun u : HoffmanWord 8 => mzv u.1)) ≤
      singleZetaPolySpace qbar 8 := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    dsimp only
    rcases hoffmanWord_eight_mem u with hu | hu | hu | hu <;> rw [hu]
    · exact h2222_sz
    · exact h233_sz
    · exact h323_sz
    · exact h332_sz
  rw [← hAlg.1 8] at hspan_le
  exact (singleZetaPolySpace_lt_mzvSpace_eight hAlg hIndep).not_ge hspan_le

/-- Extension of `exists_irreducible_hoffman_weight_eight` to the full algebra
$\overline{\mathbb{Q}}[\pi, \zeta(3), \zeta(5), \dots]$ under the period-parity hypothesis
that MZV space has zero $\pi$-odd component against $\overline{\mathbb{Q}}[\pi^2, \zeta(3), \dots]$. -/
theorem exists_irreducible_hoffman_weight_eight_pi
    (hAlg : OAI.HoffmanBasisAlg) (hIndep : OAI.AlgebraicIndependentPiOddZeta)
    (hParity : ∀ a b : ℂ,
      a ∈ Algebra.adjoin qbar (Set.range singleZetaGenerators) →
      b ∈ Algebra.adjoin qbar (Set.range singleZetaGenerators) →
      a + (Real.pi : ℂ) * b ∈ mzvSpace qbar 8 → b = 0) :
    mzv [2, 3, 3] ∉ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ)
        | some k => riemannZeta (2 * k + 3))) ∨
      mzv [3, 2, 3] ∉ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ)
        | some k => riemannZeta (2 * k + 3))) ∨
      mzv [3, 3, 2] ∉ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ)
        | some k => riemannZeta (2 * k + 3))) := by
  let A := Algebra.adjoin qbar (Set.range singleZetaGenerators)
  let S : Subalgebra qbar ℂ :=
    { carrier := {z : ℂ | ∃ a ∈ A, ∃ b ∈ A, z = a + (Real.pi : ℂ) * b}
      mul_mem' := by
        rintro x y ⟨ax, hax, bx, hbx, rfl⟩ ⟨ay, hay, by_, hby, rfl⟩
        have hpi2 : (Real.pi : ℂ) ^ 2 ∈ A := by
          dsimp [A]
          rw [adjoin_singleZetaGenerators_eq_pi_sq_oddZeta]
          exact Algebra.subset_adjoin ⟨none, rfl⟩
        refine ⟨ax * ay + (Real.pi : ℂ) ^ 2 * (bx * by_),
          A.add_mem (A.mul_mem hax hay) (A.mul_mem hpi2 (A.mul_mem hbx hby)),
          ax * by_ + ay * bx,
          A.add_mem (A.mul_mem hax hby) (A.mul_mem hay hbx), ?_⟩
        ring
      one_mem' := ⟨1, A.one_mem, 0, A.zero_mem, by ring⟩
      add_mem' := by
        rintro x y ⟨ax, hax, bx, hbx, rfl⟩ ⟨ay, hay, by_, hby, rfl⟩
        exact ⟨ax + ay, A.add_mem hax hay, bx + by_, A.add_mem hbx hby, by ring⟩
      zero_mem' := ⟨0, A.zero_mem, 0, A.zero_mem, by ring⟩
      algebraMap_mem' := fun r => ⟨algebraMap qbar ℂ r, A.algebraMap_mem r, 0, A.zero_mem, by ring⟩ }
  have hle : Algebra.adjoin qbar (Set.range (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some k => riemannZeta (2 * k + 3))) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact ⟨0, A.zero_mem, 1, A.one_mem, by ring⟩
    | some k =>
      have hk : riemannZeta (2 * k + 3) ∈ A := Algebra.subset_adjoin ⟨k + 1, rfl⟩
      exact ⟨riemannZeta (2 * k + 3), hk, 0, A.zero_mem, by ring⟩
  have hreduce : ∀ {z : ℂ}, z ∈ mzvSpace qbar 8 →
      z ∈ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ)
        | some k => riemannZeta (2 * k + 3))) →
      z ∈ Algebra.adjoin qbar (Set.range (fun
        | (none : Option ℕ) => (Real.pi : ℂ) ^ 2
        | some k => riemannZeta (2 * k + 3))) := by
    intro z hz8 hzpi
    rcases hle hzpi with ⟨a, ha, b, hb, rfl⟩
    have hb0 : b = 0 := hParity a b ha hb hz8
    subst hb0
    rw [mul_zero, add_zero, ← adjoin_singleZetaGenerators_eq_pi_sq_oddZeta]
    exact ha
  have hnot := exists_irreducible_hoffman_weight_eight hAlg hIndep
  rcases hnot with h1 | h2 | h3
  · left; intro hz
    exact h1 (hreduce (mzv_mem_mzvSpace qbar (show IsAdmissible [2, 3, 3] from
      ⟨fun x hx => by simp at hx; omega, by simp⟩)) hz)
  · right; left; intro hz
    exact h2 (hreduce (mzv_mem_mzvSpace qbar (show IsAdmissible [3, 2, 3] from
      ⟨fun x hx => by simp at hx; omega, by simp⟩)) hz)
  · right; right; intro hz
    exact h3 (hreduce (mzv_mem_mzvSpace qbar (show IsAdmissible [3, 3, 2] from
      ⟨fun x hx => by simp at hx; omega, by simp⟩)) hz)

end WeightEightThreshold

/-! ## Part 4: Exponential Dominance of Irreducible MZVs -/

section ExponentialDominance

private lemma sum_inv_sq_lt_two (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) < 2 := by
  have hle : (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) ≤
      if n = 0 then 0 else 2 - 1 / (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num
      · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [hn, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at ih ⊢
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [h1]
          have hdiff : (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) - 1 / ((n : ℝ) + 1) ^ 2 =
              1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) := by
            field_simp
            ring
          linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) by positivity]
        linarith
  split_ifs at hle with hn
  · linarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]

private lemma sum_nat_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (m : ℝ) * r ^ m) ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let S : ℝ := ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * r ^ m
  have hgeom : (1 - r) * (∑ m ∈ Finset.Icc 1 N, r ^ m) ≤ r := by
    have hsplit : (1 - r) * (∑ m ∈ Finset.Icc 1 N, r ^ m) =
        (∑ m ∈ Finset.Icc 1 N, r ^ m) - ∑ m ∈ Finset.Icc 1 N, r ^ (m + 1) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']
    have htele : (∑ m ∈ Finset.Icc 1 N, r ^ m) - ∑ m ∈ Finset.Icc 1 N, r ^ (m + 1) =
        if N = 0 then 0 else r - r ^ (N + 1) := by
      clear hsplit
      induction N with
      | zero => simp
      | succ N ih =>
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        rcases eq_or_ne N 0 with rfl | hN
        · simp [pow_one]
        · simp only [hN, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at ih ⊢
          linarith
    rw [hsplit, htele]
    split_ifs
    · exact hr0
    · linarith [pow_nonneg hr0 (N + 1)]
  have h2 : (∑ m ∈ Finset.Icc 1 N, (m : ℝ) * r ^ m) -
      ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * r ^ (m + 1) =
      (∑ m ∈ Finset.Icc 1 N, r ^ m) - (N : ℝ) * r ^ (N + 1) := by
    clear hgeom
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      push_cast
      linarith
  have hstep1 : (1 - r) * S ≤ ∑ m ∈ Finset.Icc 1 N, r ^ m := by
    have h1 : (1 - r) * S = (∑ m ∈ Finset.Icc 1 N, (m : ℝ) * r ^ m) -
        ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * r ^ (m + 1) := by
      dsimp [S]
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']; ring
    rw [h1, h2]
    linarith [mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hr0 (N + 1))]
  have hstep2 : (1 - r) ^ 2 * S ≤ r := by
    calc (1 - r) ^ 2 * S
        = (1 - r) * ((1 - r) * S) := by ring
      _ ≤ (1 - r) * (∑ m ∈ Finset.Icc 1 N, r ^ m) :=
          mul_le_mul_of_nonneg_left hstep1 h1r.le
      _ ≤ r := hgeom
  rw [le_div_iff₀ (sq_pos_of_pos h1r)]
  linarith

private lemma exp_sub_neg_exp_ge {x : ℝ} (hx : 0 ≤ x) :
    2 * x ≤ Real.exp x - Real.exp (-x) := by
  have hexp_ge : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hneg : Real.exp (-x) ≤ (1 + x + x ^ 2 / 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos hexp_ge
  have halg : 2 * x ≤ (1 + x + x ^ 2 / 2) - (1 + x + x ^ 2 / 2)⁻¹ := by
    rw [le_sub_iff_add_le]
    have hmul : (2 * x + (1 + x + x ^ 2 / 2)⁻¹) * (1 + x + x ^ 2 / 2) ≤
        (1 + x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
      rw [add_mul, inv_mul_cancel₀ hpos.ne']
      nlinarith [sq_nonneg (x ^ 2)]
    exact le_of_mul_le_mul_right hmul hpos
  linarith

private lemma exp_neg_div_sq_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 ≤ 1 / x ^ 2 := by
  have hpos_exp : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hlt1
  have hid : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 * Real.exp (-x) =
      (1 - Real.exp (-x)) ^ 2 := by
    have h1 : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    calc (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 * Real.exp (-x)
        = (Real.exp (x / 2) * Real.exp (-(x / 2)) -
            Real.exp (-(x / 2)) * Real.exp (-(x / 2))) ^ 2 := by
          rw [← h3]; ring
      _ = (1 - Real.exp (-x)) ^ 2 := by rw [h2, h3]
  have hge : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by
    have h := exp_sub_neg_exp_ge (by positivity : 0 ≤ x / 2)
    linarith
  have hsq : x ^ 2 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 :=
    pow_le_pow_left₀ hx.le hge 2
  have hle : x ^ 2 * Real.exp (-x) ≤ (1 - Real.exp (-x)) ^ 2 := by
    rw [← hid]
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
  rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) (sq_pos_of_pos hx)]
  linarith

private lemma partition_card_mul_rec (n : ℕ) :
    n * Fintype.card n.Partition =
      ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / j),
        m * Fintype.card (n - j * m).Partition := by
  have hLHS : n * Fintype.card n.Partition =
      ∑ p : n.Partition, ∑ m ∈ Finset.Icc 1 n, p.parts.count m * m := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc (n : ℕ) = ∑ m ∈ p.parts.toFinset, p.parts.count m * m := by
          simpa only [smul_eq_mul] using ((Finset.sum_multiset_count p.parts).symm.trans p.parts_sum).symm
      _ = ∑ m ∈ Finset.Icc 1 n, p.parts.count m * m := by
          refine Finset.sum_subset (fun m hm => ?_) (fun m _ hnot => ?_)
          · rw [Finset.mem_Icc]
            have hm_part : m ∈ p.parts := Multiset.mem_toFinset.mp hm
            exact ⟨p.parts_pos hm_part, Nat.Partition.le_of_mem_parts hm_part⟩
          · have hc0 : p.parts.count m = 0 :=
              Multiset.count_eq_zero_of_notMem (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
            simp [hc0]
  rw [hLHS, Finset.sum_comm]
  have hcount : ∀ m ∈ Finset.Icc 1 n,
      (∑ p : n.Partition, p.parts.count m * m) =
        ∑ j ∈ Finset.Icc 1 (n / m), m * Fintype.card (n - j * m).Partition := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hsplit : ∀ p : n.Partition,
        p.parts.count m * m =
          ∑ j ∈ Finset.Icc 1 (n / m), if j ≤ p.parts.count m then m else 0 := by
      intro p
      have hle_div : p.parts.count m ≤ n / m := by
        rw [Nat.le_div_iff_mul_le hm.1]
        have hsum_le : p.parts.count m * m ≤ p.parts.sum := by
          have hrep : Multiset.replicate (p.parts.count m) m ≤ p.parts :=
            Multiset.le_count_iff_replicate_le.mp (le_refl _)
          rcases Multiset.le_iff_exists_add.mp hrep with ⟨d, hd⟩
          have hs := congrArg Multiset.sum hd
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
          omega
        rwa [p.parts_sum] at hsum_le
      have hfilt : (Finset.Icc 1 (n / m)).filter (· ≤ p.parts.count m) =
          Finset.Icc 1 (p.parts.count m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc,
        show p.parts.count m + 1 - 1 = p.parts.count m by omega, smul_eq_mul]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hjm : j * m ≤ n := (Nat.le_div_iff_mul_le hm.1).mp hj.2
    let e : {p : n.Partition // j ≤ p.parts.count m} ≃ (n - j * m).Partition :=
      { toFun := fun p =>
          ⟨p.1.parts - Multiset.replicate j m,
            fun hx => p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
            by
              have hle_p : Multiset.replicate j m ≤ p.1.parts :=
                Multiset.le_count_iff_replicate_le.mp p.2
              have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle_p)
              rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.parts_sum] at hsum
              omega⟩
        invFun := fun q =>
          ⟨⟨q.parts + Multiset.replicate j m,
            fun hx => by
              rcases Multiset.mem_add.mp hx with hq | hr
              · exact q.parts_pos hq
              · rw [Multiset.eq_of_mem_replicate hr]; exact hm.1,
            by
              rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
              omega⟩,
            by
              simp only [Multiset.count_add, Multiset.count_replicate, ↓reduceIte]
              omega⟩
        left_inv := fun p => by
          apply Subtype.ext
          apply Nat.Partition.ext
          exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp p.2)
        right_inv := fun q => by
          apply Nat.Partition.ext
          ext x
          simp }
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [Finset.card_filter]
    have hcard_eq : (∑ p : n.Partition, if j ≤ p.parts.count m then 1 else 0) =
        Fintype.card {p : n.Partition // j ≤ p.parts.count m} := by
      rw [Fintype.card_subtype, Finset.card_filter]
    rw [hcard_eq, Fintype.card_congr e]
  rw [Finset.sum_congr rfl hcount]
  -- Swap `(m, j)` with `(j, m)` over `{ (j, m) | 1 ≤ j ∧ 1 ≤ m ∧ j * m ≤ n }`
  have hswap : (∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (n / m),
      m * Fintype.card (n - j * m).Partition) =
      ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ n),
        p.2 * Fintype.card (n - p.1 * p.2).Partition := by
    rw [Finset.sum_sigma' (Finset.Icc 1 n) (fun m => Finset.Icc 1 (n / m))
      (fun m j => m * Fintype.card (n - j * m).Partition)]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨m, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hjm : j * m ≤ n := (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2
      have hj_le : j ≤ n := le_trans (Nat.le_mul_of_pos_right j hp.1.1) hjm
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hp.2.1, hj_le⟩, hp.1⟩, hjm⟩
    · intro ⟨m₁, j₁⟩ _ ⟨m₂, j₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
    · intro ⟨j, m⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨m, j⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨hp.1.2, hp.1.1.1, (Nat.le_div_iff_mul_le hp.1.2.1).mpr hp.2⟩
    · intro ⟨m, j⟩ _
      rfl
  have hswap2 : (∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / j),
      m * Fintype.card (n - j * m).Partition) =
      ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ n),
        p.2 * Fintype.card (n - p.1 * p.2).Partition := by
    rw [Finset.sum_sigma' (Finset.Icc 1 n) (fun j => Finset.Icc 1 (n / j))
      (fun j m => m * Fintype.card (n - j * m).Partition)]
    refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro ⟨j, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hjm : j * m ≤ n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2
      have hm_le : m ≤ n := le_trans (Nat.le_mul_of_pos_left m hp.1.1) hjm
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp.1, ⟨hp.2.1, hm_le⟩⟩, hjm⟩
    · intro ⟨j₁, m₁⟩ _ ⟨j₂, m₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp [h]
    · intro ⟨j, m⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨j, m⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨hp.1.1, hp.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1).mpr (by rw [mul_comm]; exact hp.2)⟩
    · intro ⟨j, m⟩ _
      rfl
  rw [hswap, hswap2]

private lemma sqrt_sub_le_sqrt_sub_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Real.sqrt (n - k : ℕ) ≤ Real.sqrt n - (k : ℝ) / (2 * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hrhs_nonneg : 0 ≤ Real.sqrt n - (k : ℝ) / (2 * Real.sqrt n) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    calc (k : ℝ) ≤ n := hk_le
      _ = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      _ ≤ Real.sqrt n * (2 * Real.sqrt n) := by nlinarith
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs_nonneg, ?_⟩
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  rw [hcast, sub_sq, Real.sq_sqrt hn_pos.le]
  have hmid : 2 * Real.sqrt n * ((k : ℝ) / (2 * Real.sqrt n)) = (k : ℝ) := by field_simp
  rw [hmid]
  linarith [sq_nonneg ((k : ℝ) / (2 * Real.sqrt n))]

/-- Unconditional elementary Hardy–Ramanujan-type bound for all integer partitions:
$p(n) \le \exp(3\sqrt{n})$ for all $n \in \mathbb{N}$. -/
theorem partition_card_le_exp_three_sqrt (n : ℕ) :
    (Fintype.card n.Partition : ℝ) ≤ Real.exp (3 * Real.sqrt n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos_nat : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hrec := congrArg (Nat.cast (R := ℝ)) (partition_card_mul_rec n)
      push_cast at hrec
      have hbound : (n : ℝ) * (Fintype.card n.Partition : ℝ) ≤
          Real.exp (3 * Real.sqrt n) * ((4 * (n : ℝ) / 9) *
            ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) := by
        rw [hrec]
        calc ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / j),
              (m : ℝ) * (Fintype.card (n - j * m).Partition : ℝ)
            ≤ ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / j),
                (m : ℝ) * Real.exp (3 * Real.sqrt (n - j * m)) := by
              refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => ?_
              rw [Finset.mem_Icc] at hj hm
              have hjm_pos : 1 ≤ j * m := Nat.mul_pos hj.1 hm.1
              have hjm_le : j * m ≤ n := by
                rw [mul_comm]
                exact (Nat.le_div_iff_mul_le hj.1).mp hm.2
              have hlt : n - j * m < n := Nat.sub_lt hn_pos_nat hjm_pos
              have hih := ih (n - j * m) hlt
              rw [Nat.cast_sub hjm_le, Nat.cast_mul] at hih
              exact mul_le_mul_of_nonneg_left hih (Nat.cast_nonneg m)
          _ ≤ ∑ j ∈ Finset.Icc 1 n,
                Real.exp (3 * Real.sqrt n) * ((4 * (n : ℝ) / 9) * ((1 : ℝ) / (j : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj.1
              let x : ℝ := 3 * (j : ℝ) / (2 * Real.sqrt n)
              have hx_pos : 0 < x := by positivity
              have hterm : ∀ m ∈ Finset.Icc 1 (n / j),
                  (m : ℝ) * Real.exp (3 * Real.sqrt ((n : ℝ) - (j : ℝ) * (m : ℝ))) ≤
                    Real.exp (3 * Real.sqrt n) * ((m : ℝ) * Real.exp (-x) ^ m) := by
                intro m hm
                rw [Finset.mem_Icc] at hm
                have hjm_le : j * m ≤ n := by
                  rw [mul_comm]
                  exact (Nat.le_div_iff_mul_le hj.1).mp hm.2
                have hsq_le := sqrt_sub_le_sqrt_sub_div hn_pos_nat hjm_le
                have hexp_le : Real.exp (3 * Real.sqrt ((n : ℝ) - (j : ℝ) * (m : ℝ))) ≤
                    Real.exp (3 * Real.sqrt n) * Real.exp (-x) ^ m := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add]
                  apply Real.exp_le_exp.mpr
                  have hsub_cast : ((n - j * m : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) * (m : ℝ) := by
                    rw [Nat.cast_sub hjm_le, Nat.cast_mul]
                  have hmul_cast : ((j * m : ℕ) : ℝ) = (j : ℝ) * (m : ℝ) := by push_cast; ring
                  rw [hsub_cast, hmul_cast] at hsq_le
                  have hx_eq : 3 * Real.sqrt n + (m : ℝ) * -x =
                      3 * (Real.sqrt n - (j : ℝ) * (m : ℝ) / (2 * Real.sqrt n)) := by
                    dsimp [x]; ring
                  rw [hx_eq]
                  linarith
                rw [← mul_assoc, mul_comm (Real.exp (3 * Real.sqrt n)) (m : ℝ), mul_assoc]
                exact mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg m)
              calc ∑ m ∈ Finset.Icc 1 (n / j), (m : ℝ) * Real.exp (3 * Real.sqrt ((n : ℝ) - (j : ℝ) * (m : ℝ)))
                  ≤ ∑ m ∈ Finset.Icc 1 (n / j),
                      Real.exp (3 * Real.sqrt n) * ((m : ℝ) * Real.exp (-x) ^ m) :=
                    Finset.sum_le_sum hterm
                _ = Real.exp (3 * Real.sqrt n) *
                      ∑ m ∈ Finset.Icc 1 (n / j), (m : ℝ) * Real.exp (-x) ^ m := by
                    rw [Finset.mul_sum]
                _ ≤ Real.exp (3 * Real.sqrt n) *
                      (Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) := by
                    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                    exact sum_nat_mul_pow_le (Real.exp_pos _).le
                      (Real.exp_lt_one_iff.mpr (by linarith)) (n / j)
                _ ≤ Real.exp (3 * Real.sqrt n) * (1 / x ^ 2) := by
                    exact mul_le_mul_of_nonneg_left (exp_neg_div_sq_le hx_pos) (Real.exp_pos _).le
                _ = Real.exp (3 * Real.sqrt n) * ((4 * (n : ℝ) / 9) * ((1 : ℝ) / (j : ℝ) ^ 2)) := by
                    congr 1
                    dsimp [x]
                    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
                    field_simp
                    ring
          _ = Real.exp (3 * Real.sqrt n) * ((4 * (n : ℝ) / 9) *
                ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) := by
              simp_rw [← Finset.mul_sum]
      have h89 : (4 * (n : ℝ) / 9) * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hlt2 := sum_inv_sq_lt_two n
        nlinarith
      have hfinal : (n : ℝ) * (Fintype.card n.Partition : ℝ) ≤ (n : ℝ) * Real.exp (3 * Real.sqrt n) := by
        calc (n : ℝ) * (Fintype.card n.Partition : ℝ)
            ≤ Real.exp (3 * Real.sqrt n) * ((4 * (n : ℝ) / 9) *
                ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) := hbound
          _ ≤ Real.exp (3 * Real.sqrt n) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left h89 (Real.exp_pos _).le
          _ = (n : ℝ) * Real.exp (3 * Real.sqrt n) := mul_comm _ _
      exact le_of_mul_le_mul_left hfinal hn_pos

/-- Unconditional sub-exponential upper bound on single-zeta polynomial dimension:
$s_w \le \exp(3\sqrt{w})$ for all $w \in \mathbb{N}$. -/
theorem singleZetaPartitionCount_le_exp_three_sqrt (w : ℕ) :
    (singleZetaPartitionCount w : ℝ) ≤ Real.exp (3 * Real.sqrt w) := by
  have hle : singleZetaPartitionCount w ≤ Fintype.card w.Partition := by
    unfold singleZetaPartitionCount
    exact Finset.card_le_univ _
  have hle' : (singleZetaPartitionCount w : ℝ) ≤ (Fintype.card w.Partition : ℝ) := by
    exact_mod_cast hle
  exact hle'.trans (partition_card_le_exp_three_sqrt w)

theorem zagierDim_ge_plasticNumber_pow (w : ℕ) (hw : 2 ≤ w) :
    plasticNumber ^ (-4 : ℝ) * plasticNumber ^ w ≤ (zagierDim w : ℝ) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    match w with
    | 0 => omega
    | 1 => omega
    | 2 =>
      rw [zagierDim_two, Nat.cast_one]
      have hpow : plasticNumber ^ (-4 : ℝ) * plasticNumber ^ (2 : ℕ) =
          (plasticNumber ^ (2 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast plasticNumber 2, ← Real.rpow_add plasticNumber_pos,
          ← Real.rpow_neg plasticNumber_pos.le]
        congr 1
        norm_num
      rw [hpow]
      have h1 : (1 : ℝ) ≤ plasticNumber := one_lt_plasticNumber.le
      have hsq : 1 ≤ plasticNumber ^ (2 : ℕ) := by nlinarith
      exact inv_le_one_of_one_le₀ hsq
    | 3 =>
      rw [zagierDim_three, Nat.cast_one]
      have hpow : plasticNumber ^ (-4 : ℝ) * plasticNumber ^ (3 : ℕ) = plasticNumber⁻¹ := by
        rw [← Real.rpow_natCast plasticNumber 3, ← Real.rpow_add plasticNumber_pos,
          show (-4 : ℝ) + (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hpow]
      exact inv_le_one_of_one_le₀ one_lt_plasticNumber.le
    | 4 =>
      rw [zagierDim_four, Nat.cast_one]
      have hpow : plasticNumber ^ (-4 : ℝ) * plasticNumber ^ (4 : ℕ) = 1 := by
        rw [← Real.rpow_natCast plasticNumber 4, ← Real.rpow_add plasticNumber_pos]
        simp
      rw [hpow]
    | m + 5 =>
      have hstep : m + 5 = (m + 2) + 3 := by omega
      rw [hstep, zagierDim_add_three, Nat.cast_add]
      have h1 := ih ((m + 2) + 1) (by omega) (by omega)
      have h0 := ih (m + 2) (by omega) (by omega)
      calc plasticNumber ^ (-4 : ℝ) * plasticNumber ^ ((m + 2) + 3)
          = plasticNumber ^ (-4 : ℝ) * (plasticNumber ^ (m + 2) * plasticNumber ^ 3) := by ring
        _ = plasticNumber ^ (-4 : ℝ) * (plasticNumber ^ (m + 2) * (plasticNumber + 1)) := by
            rw [plasticNumber_cube]
        _ = plasticNumber ^ (-4 : ℝ) * plasticNumber ^ ((m + 2) + 1) +
            plasticNumber ^ (-4 : ℝ) * plasticNumber ^ (m + 2) := by ring
        _ ≤ (zagierDim ((m + 2) + 1) : ℝ) + (zagierDim (m + 2) : ℝ) := add_le_add h1 h0

/-- Explicit exponential-decay upper bound on the single-zeta fraction $s_w / d_w$. -/
theorem singleZetaPartitionCount_div_zagierDim_le (w : ℕ) (hw : 2 ≤ w) :
    (singleZetaPartitionCount w : ℝ) / (zagierDim w : ℝ) ≤
      plasticNumber ^ (4 : ℝ) * Real.exp (3 * Real.sqrt w) / plasticNumber ^ w := by
  have hnum := singleZetaPartitionCount_le_exp_three_sqrt w
  have hden := zagierDim_ge_plasticNumber_pow w hw
  have hden_pos : 0 < plasticNumber ^ (-4 : ℝ) * plasticNumber ^ w :=
    mul_pos (Real.rpow_pos_of_pos plasticNumber_pos _) (pow_pos plasticNumber_pos w)
  have hdiv : (singleZetaPartitionCount w : ℝ) / (zagierDim w : ℝ) ≤
      Real.exp (3 * Real.sqrt w) / (plasticNumber ^ (-4 : ℝ) * plasticNumber ^ w) :=
    div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden
  have heq : Real.exp (3 * Real.sqrt w) / (plasticNumber ^ (-4 : ℝ) * plasticNumber ^ w) =
      plasticNumber ^ (4 : ℝ) * Real.exp (3 * Real.sqrt w) / plasticNumber ^ w := by
    rw [Real.rpow_neg plasticNumber_pos.le]
    field_simp
  rwa [← heq]

/-- **Exponential Dominance of Irreducible MZVs:** unconditionally,
$\lim_{w \to \infty} s_w / d_w = 0$. -/
theorem singleZetaPartitionCount_div_zagierDim_tendsto_zero :
    Tendsto (fun w : ℕ => (singleZetaPartitionCount w : ℝ) / (zagierDim w : ℝ))
      atTop (nhds 0) := by
  let a : ℝ := Real.log plasticNumber
  have ha_pos : 0 < a := Real.log_pos one_lt_plasticNumber
  have hupper_tendsto :
      Tendsto (fun w : ℕ => plasticNumber ^ (4 : ℝ) * Real.exp (3 * Real.sqrt w) / plasticNumber ^ w)
        atTop (nhds 0) := by
    have hexp_eq : (fun w : ℕ =>
        plasticNumber ^ (4 : ℝ) * Real.exp (3 * Real.sqrt w) / plasticNumber ^ w) =
        fun w : ℕ => plasticNumber ^ (4 : ℝ) * Real.exp (3 * Real.sqrt w - a * w) := by
      ext w
      have hpow : plasticNumber ^ w = Real.exp (a * w) := by
        rw [mul_comm a (w : ℝ), Real.exp_nat_mul, Real.exp_log plasticNumber_pos]
      rw [hpow, mul_div_assoc, Real.exp_sub]
    rw [hexp_eq]
    have hinv_sqrt : Tendsto (fun w : ℕ => 3 / Real.sqrt w) atTop (nhds 0) := by
      have hsqrt_atTop : Tendsto (fun w : ℕ => Real.sqrt w) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hsqrt_atTop
    have hcoeff : Tendsto (fun w : ℕ => 3 / Real.sqrt w - a) atTop (nhds (-a)) := by
      simpa using hinv_sqrt.sub_const a
    have hprod_atBot : Tendsto (fun w : ℕ => (w : ℝ) * (3 / Real.sqrt w - a)) atTop atBot := by
      have hev : ∀ᶠ w : ℕ in atTop, (w : ℝ) * (3 / Real.sqrt w - a) ≤ (w : ℝ) * (-a / 2) := by
        have hc : ∀ᶠ w : ℕ in atTop, 3 / Real.sqrt w - a ≤ -a / 2 :=
          hcoeff.eventually (ge_mem_nhds (by linarith))
        filter_upwards [hc] with w hw
        exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg w)
      have hlin : Tendsto (fun w : ℕ => (w : ℝ) * (-a / 2)) atTop atBot :=
        Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop
      exact tendsto_atBot_mono' _ hev hlin
    have harg : Tendsto (fun w : ℕ => 3 * Real.sqrt w - a * w) atTop atBot := by
      refine hprod_atBot.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with w hw
      have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
      have hsqrt_ne : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
      have hsq : (w : ℝ) / Real.sqrt w = Real.sqrt w := by
        rw [div_eq_iff hsqrt_ne, Real.mul_self_sqrt hw_pos.le]
      calc (w : ℝ) * (3 / Real.sqrt w - a)
          = 3 * ((w : ℝ) / Real.sqrt w) - a * w := by ring
        _ = 3 * Real.sqrt w - a * w := by rw [hsq]
    have hexp0 : Tendsto (fun w : ℕ => Real.exp (3 * Real.sqrt w - a * w)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa using hexp0.const_mul (plasticNumber ^ (4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with w _
    positivity
  · filter_upwards [eventually_ge_atTop 2] with w hw
    exact singleZetaPartitionCount_div_zagierDim_le w hw

end ExponentialDominance

end TensorConsequences.IrreducibleMZVWeight8
