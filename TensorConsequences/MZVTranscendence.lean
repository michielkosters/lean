module

public import Mathlib

/-!
# Multiple Zeta Value Transcendence, Weight Grading, $\overline{\mathbb{Q}}[\pi^2]$ Obstruction, and Plastic-Number Growth

Formalizes the consequences of the Hoffman–Brown–Zagier MZV basis conjectures
(`OAI.HoffmanBasisAlg` and `OAI.HoffmanBasisRat`, matching `HoffmanBasis.lean` and
`ZagierMZV.lean`):

1. **Unconditional Convergence & Positivity (`mzv_summable`, `mzv_re_pos`, `mzv_ne_zero`):**
   Every admissible multiple zeta value $\zeta(s_1, \dots, s_k)$ converges absolutely and is a
   strictly positive real number, with $\zeta([k]) = \zeta(k)$ for $k \ge 2$ and $\zeta([]) = 1$.
2. **Part 1 — Over-$\overline{\mathbb{Q}}$ Weight-Grading Direct Sum & Linear Disjointness:**
   - `mzvSpace_qbar_iSupIndep`: $\mathcal{Z}_{\overline{\mathbb{Q}}} = \bigoplus_{n=0}^\infty \mathcal{Z}_{\overline{\mathbb{Q}}, n}$.
   - `mzvSpace_rat_inter_qbar`: $\mathcal{Z}_{\mathbb{Q}} \cap \overline{\mathbb{Q}} = \mathbb{Q}$.
   - `mzv_qbar_relation_generated_by_rat_homogeneous`: every $\overline{\mathbb{Q}}$-linear relation
     among MZVs decomposes weight-by-weight and is generated over $\overline{\mathbb{Q}}$ by
     $\mathbb{Q}$-linear weight-homogeneous relations.
3. **Part 2 — Universal Transcendence & Distinct-Weight Ratios:**
   - `mzv_transcendental`: every non-empty admissible $\zeta(s)$ is transcendental over $\mathbb{Q}$.
   - `mzv_transcendental_of_mem_ge_two`: every nonzero element of $\bigoplus_{n \ge 2} \mathcal{Z}_{\overline{\mathbb{Q}}, n}$
     is transcendental over $\mathbb{Q}$.
   - `mzv_ratio_transcendental`: for admissible $s, t$ of distinct weights, $\zeta(s)/\zeta(t)$ is
     transcendental over $\mathbb{Q}$.
4. **Part 3 — Odd-Weight Obstruction Against $\overline{\mathbb{Q}}[\pi^2]$:**
   - `pi_sq_mem_mzvSpace_two` and `pi_sq_pow_mem_mzvSpace`: unconditionally, $\pi^{2m} \in \mathcal{Z}_{\mathbb{Q}, 2m}$.
   - `mzv_odd_weight_not_mem_qbar_pi_sq`: for every admissible $s$ of odd weight,
     $\zeta(s) \notin \overline{\mathbb{Q}}[\pi^2]$.
5. **Part 4 — Zagier Dimension & Exact Plastic-Number Growth:**
   - `zagierDim` counts Hoffman $\{2,3\}$-words of weight $n$ and satisfies the Padovan recurrence
     $d_{n+3} = d_{n+1} + d_n$ with $d_0 = 1, d_1 = 0, d_2 = 1$.
   - `mzvSpace_qbar_finrank`: $\dim_{\overline{\mathbb{Q}}} \mathcal{Z}_{\overline{\mathbb{Q}}, n} = d_n$.
   - `zagierDim_tendsto_plasticNumber`: unconditionally, $d_n^{1/n} \to \rho$ (the unique real root
     of $x^3 - x - 1 = 0$).
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.MZVTranscendence

open Complex Filter Topology
open scoped Nat

/-! ## Verbatim OAI Interface (`HoffmanBasis.lean` + `ZagierMZV.lean`) -/

/-- The algebraic closure $\overline{\mathbb{Q}}$ inside $\mathbb{C}$. -/
abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ

/-- An index tuple `s : List ℕ` is admissible if every entry is `≥ 1` and, when non-empty,
the last entry is `≥ 2`. -/
def IsAdmissible (s : List ℕ) : Prop :=
  (∀ x ∈ s, 1 ≤ x) ∧ ∀ h : s ≠ [], 2 ≤ s.getLast h

/-- Subtype of admissible MZV index lists. -/
abbrev Admissible : Type :=
  {s : List ℕ // IsAdmissible s}

/-- Weight of an MZV index list `s`. -/
def mzvWeight (s : List ℕ) : ℕ :=
  s.sum

/-- General term of the multiple zeta series at a tuple `n : Fin s.length → ℕ`. -/
def mzvTerm (s : List ℕ) (n : Fin s.length → ℕ) : ℝ :=
  ∏ i : Fin s.length, ((n i + 1 : ℝ) ^ s[i])⁻¹

/-- Real multiple zeta value $\zeta(s)$ defined as the `tsum` over strictly increasing
`n : Fin s.length → ℕ` of $\prod_i (n_i + 1)^{-s_i}$, with $\zeta([]) = 1$. -/
def mzvReal (s : List ℕ) : ℝ :=
  ∑' n : {n : Fin s.length → ℕ // StrictMono n}, mzvTerm s n.1

/-- Complex multiple zeta value $\zeta(s) \in \mathbb{C}$. -/
def mzv (s : List ℕ) : ℂ :=
  (mzvReal s : ℂ)

/-- A Hoffman word is a list with entries in `{2, 3}`. -/
def IsHoffmanWord (s : List ℕ) : Prop :=
  ∀ x ∈ s, x = 2 ∨ x = 3

/-- Hoffman words of weight `n`. -/
abbrev HoffmanWord (n : ℕ) : Type :=
  {s : List ℕ // IsHoffmanWord s ∧ mzvWeight s = n}

/-- All Hoffman words across all weights. -/
abbrev AllHoffmanWord : Type :=
  {s : List ℕ // IsHoffmanWord s}

lemma isAdmissible_of_isHoffmanWord {s : List ℕ} (hs : IsHoffmanWord s) : IsAdmissible s := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · rcases hs x hx with rfl | rfl <;> omega
  · rcases hs (s.getLast h) (List.getLast_mem h) with h2 | h3 <;> omega

lemma isAdmissible_nil : IsAdmissible [] :=
  ⟨fun _ hx => by simp at hx, fun h => absurd rfl h⟩

lemma isAdmissible_singleton {k : ℕ} (hk : 2 ≤ k) : IsAdmissible [k] := by
  refine ⟨fun x hx => ?_, fun _ => ?_⟩
  · simp only [List.mem_singleton] at hx
    omega
  · simpa using hk

/-- Weight-`n` MZV space over `K` (`ℚ` or `qbar`) spanned by admissible MZVs of weight `n`. -/
def mzvSpace (K : Type*) [Field K] [Algebra K ℂ] (n : ℕ) : Submodule K ℂ :=
  Submodule.span K {z : ℂ | ∃ s : List ℕ, IsAdmissible s ∧ mzvWeight s = n ∧ z = mzv s}

lemma mzv_mem_mzvSpace (K : Type*) [Field K] [Algebra K ℂ] {s : List ℕ}
    (hs : IsAdmissible s) : mzv s ∈ mzvSpace K (mzvWeight s) :=
  Submodule.subset_span ⟨s, hs, rfl, rfl⟩

namespace OAI

/-- Exact statement of Hoffman–Brown–Zagier over $\overline{\mathbb{Q}}$ (`HoffmanBasis.lean`):
Hoffman `{2, 3}`-words span `mzvSpace qbar n` at every weight `n` AND are `qbar`-linearly
independent across all weights simultaneously. -/
def HoffmanBasisAlg : Prop :=
  (∀ n : ℕ, mzvSpace qbar n = Submodule.span qbar (Set.range (fun w : HoffmanWord n => mzv w.1))) ∧
  LinearIndependent qbar (fun w : AllHoffmanWord => mzv w.1)

/-- Exact statement of Hoffman–Brown–Zagier over $\mathbb{Q}$ (`HoffmanBasis.lean`):
Hoffman `{2, 3}`-words span `mzvSpace ℚ n` at every weight `n` AND are `ℚ`-linearly
independent across all weights simultaneously. -/
def HoffmanBasisRat : Prop :=
  (∀ n : ℕ, mzvSpace ℚ n = Submodule.span ℚ (Set.range (fun w : HoffmanWord n => mzv w.1))) ∧
  LinearIndependent ℚ (fun w : AllHoffmanWord => mzv w.1)

end OAI

/-! ## Unconditional Convergence, Positivity, and Special Values -/

section ConvergenceAndPositivity

lemma mzvReal_nil : mzvReal [] = 1 := by
  unfold mzvReal mzvTerm
  let n0 : {n : Fin ([] : List ℕ).length → ℕ // StrictMono n} :=
    ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  have huniq : ∀ n : {n : Fin ([] : List ℕ).length → ℕ // StrictMono n}, n = n0 :=
    fun ⟨_, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i)
  rw [tsum_eq_single n0 (fun n hn => absurd (huniq n) hn)]
  simp

@[simp]
theorem mzv_nil : mzv [] = 1 := by
  simp [mzv, mzvReal_nil]

theorem mzv_im_eq_zero (s : List ℕ) : (mzv s).im = 0 :=
  Complex.ofReal_im (mzvReal s)

private lemma mzvTerm_nonneg (s : List ℕ) (n : Fin s.length → ℕ) : 0 ≤ mzvTerm s n := by
  unfold mzvTerm
  refine Finset.prod_nonneg fun i _ => ?_
  positivity

private lemma mzvTerm_pos (s : List ℕ) (n : Fin s.length → ℕ) : 0 < mzvTerm s n := by
  unfold mzvTerm
  refine Finset.prod_pos fun i _ => ?_
  positivity

private lemma summable_pi_prod {k : ℕ} (g : Fin k → ℕ → ℝ) (hg_nonneg : ∀ i x, 0 ≤ g i x)
    (hg_sum : ∀ i, Summable (g i)) :
    Summable (fun n : Fin k → ℕ => ∏ i : Fin k, g i (n i)) := by
  induction k with
  | zero =>
    let f0 : Fintype (Fin 0 → ℕ) :=
      { elems := {Fin.elim0}
        complete := fun f => by
          simp only [Finset.mem_singleton]
          exact funext fun i => Fin.elim0 i }
    exact (hasSum_fintype _).summable
  | succ k ih =>
    have hprev : Summable (fun n : Fin k → ℕ => ∏ i : Fin k, g i.succ (n i)) :=
      ih (fun i => g i.succ) (fun i => hg_nonneg i.succ) (fun i => hg_sum i.succ)
    have hprod : Summable (fun p : ℕ × (Fin k → ℕ) =>
        g 0 p.1 * ∏ i : Fin k, g i.succ (p.2 i)) :=
      (hg_sum 0).mul_of_nonneg hprev (fun x => hg_nonneg 0 x)
        (fun n => Finset.prod_nonneg fun i _ => hg_nonneg i.succ (n i))
    let e : (Fin (k + 1) → ℕ) → ℕ × (Fin k → ℕ) := fun n => (n 0, fun i => n i.succ)
    have he_inj : Function.Injective e := fun n₁ n₂ h => by
      ext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Prod.fst h
      · intro j
        exact congrFun (congrArg Prod.snd h) j
    have hfun : (fun n : Fin (k + 1) → ℕ => ∏ i : Fin (k + 1), g i (n i)) =
        (fun p : ℕ × (Fin k → ℕ) => g 0 p.1 * ∏ i : Fin k, g i.succ (p.2 i)) ∘ e := by
      ext n
      simp [e, Fin.prod_univ_succ]
    rw [hfun]
    exact hprod.comp_injective he_inj

private lemma summable_nat_add_one_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable (fun x : ℕ => ((x + 1 : ℝ) ^ p)⁻¹) := by
  have h : Summable (fun x : ℕ => ((x : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  rw [← summable_nat_add_iff 1] at h
  exact h.congr fun x => by simp [Nat.cast_add, Nat.cast_one]

theorem mzv_summable {s : List ℕ} (hs : IsAdmissible s) :
    Summable (fun n : {n : Fin s.length → ℕ // StrictMono n} => mzvTerm s n.1) := by
  by_cases hnil : s = []
  · subst hnil
    let n0 : {n : Fin ([] : List ℕ).length → ℕ // StrictMono n} :=
      ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    let f0 : Fintype {n : Fin ([] : List ℕ).length → ℕ // StrictMono n} :=
      { elems := {n0}
        complete := fun ⟨_, _⟩ => by
          simp only [Finset.mem_singleton]
          exact Subtype.ext (funext fun i => Fin.elim0 i) }
    exact (hasSum_fintype _).summable
  · have hlen : 0 < s.length := List.length_pos_of_ne_nil hnil
    let k : ℕ := s.length
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hlen
    let δ : ℝ := 1 / (2 * (k : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hkd : ((k - 1 : ℕ) : ℝ) * δ < 1 / 2 := by
      have hk1 : ((k - 1 : ℕ) : ℝ) < k := by
        exact_mod_cast Nat.sub_lt hlen zero_lt_one
      calc ((k - 1 : ℕ) : ℝ) * (1 / (2 * (k : ℝ)))
          < k * (1 / (2 * (k : ℝ))) := mul_lt_mul_of_pos_right hk1 (by positivity)
        _ = 1 / 2 := by field_simp
    let last : Fin k := ⟨k - 1, Nat.sub_lt hlen zero_lt_one⟩
    let p : Fin k → ℝ := fun i => if i = last then 2 - ((k - 1 : ℕ) : ℝ) * δ else 1 + δ
    have hp_gt_one : ∀ i : Fin k, 1 < p i := fun i => by
      dsimp [p]
      split_ifs <;> linarith
    have hdom_all : Summable (fun n : Fin k → ℕ => ∏ i : Fin k, ((n i + 1 : ℝ) ^ (p i))⁻¹) :=
      summable_pi_prod (fun i x => ((x + 1 : ℝ) ^ (p i))⁻¹)
        (fun i x => by positivity) (fun i => summable_nat_add_one_rpow_inv (hp_gt_one i))
    have hdom_sub : Summable (fun n : {n : Fin k → ℕ // StrictMono n} =>
        ∏ i : Fin k, ((n.1 i + 1 : ℝ) ^ (p i))⁻¹) :=
      hdom_all.subtype _
    refine Summable.of_nonneg_of_le (fun n => mzvTerm_nonneg s n.1) (fun n => ?_) hdom_sub
    let M : ℝ := (n.1 last + 1 : ℝ)
    have hM_pos : 0 < M := by positivity
    have hle_last : ∀ i : Fin k, i ≠ last → (n.1 i + 1 : ℝ) ≤ M := fun i hi => by
      have hilt : i < last := by
        refine lt_of_le_of_ne ?_ hi
        exact Fin.le_def.mpr (Nat.le_pred_of_lt i.isLt)
      have hnlt : n.1 i < n.1 last := n.2 hilt
      have hsucc : n.1 i + 1 ≤ n.1 last + 1 := Nat.succ_le_succ hnlt.le
      have hcast : ((n.1 i + 1 : ℕ) : ℝ) ≤ ((n.1 last + 1 : ℕ) : ℝ) := by exact_mod_cast hsucc
      simpa [M] using hcast
    have hbound : ∀ i : Fin k, ((n.1 i + 1 : ℝ) ^ s[i])⁻¹ ≤
        (if i = last then M ^ (-(((k - 1 : ℕ) : ℝ) * δ)) else M ^ δ) *
          ((n.1 i + 1 : ℝ) ^ (p i))⁻¹ := fun i => by
      have hx_pos : (0 : ℝ) < n.1 i + 1 := by positivity
      have hx_ge1 : (1 : ℝ) ≤ n.1 i + 1 := by
        have : (0 : ℝ) ≤ n.1 i := Nat.cast_nonneg _
        linarith
      by_cases hi : i = last
      · subst hi
        have hs_last : 2 ≤ s[last] := by
          have hgl := hs.2 hnil
          have hmem : s[last] = s.getLast hnil := by
            dsimp [last, k]
            rw [List.getLast_eq_getElem]
          rw [hmem]
          exact hgl
        have hpow_le : M ^ (2 : ℕ) ≤ M ^ s[last] :=
          pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ n.1 last from Nat.cast_nonneg _]) hs_last
        have hinv_le : (M ^ s[last])⁻¹ ≤ (M ^ (2 : ℕ))⁻¹ :=
          inv_anti₀ (by positivity) hpow_le
        simp only [↓reduceIte, p]
        have hEq : (M ^ (2 : ℕ))⁻¹ =
            M ^ (-(((k - 1 : ℕ) : ℝ) * δ)) * (M ^ (2 - ((k - 1 : ℕ) : ℝ) * δ))⁻¹ := by
          rw [← Real.rpow_natCast M 2, ← Real.rpow_neg hM_pos.le,
            ← Real.rpow_neg hM_pos.le, ← Real.rpow_add hM_pos]
          congr 1
          ring
        rw [← hEq]
        exact hinv_le
      · simp only [hi, ↓reduceIte, p]
        have hs_i : 1 ≤ s[i] := hs.1 s[i] (List.getElem_mem _)
        have hpow_le : (n.1 i + 1 : ℝ) ≤ (n.1 i + 1 : ℝ) ^ s[i] := by
          calc (n.1 i + 1 : ℝ) = (n.1 i + 1 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ (n.1 i + 1 : ℝ) ^ s[i] := pow_le_pow_right₀ hx_ge1 hs_i
        have hinv1 : ((n.1 i + 1 : ℝ) ^ s[i])⁻¹ ≤ (n.1 i + 1 : ℝ)⁻¹ :=
          inv_anti₀ hx_pos hpow_le
        have hrpow_le : (n.1 i + 1 : ℝ) ^ δ ≤ M ^ δ :=
          Real.rpow_le_rpow hx_pos.le (hle_last i hi) hδ_pos.le
        have hEq : (n.1 i + 1 : ℝ)⁻¹ =
            (n.1 i + 1 : ℝ) ^ δ * ((n.1 i + 1 : ℝ) ^ (1 + δ))⁻¹ := by
          rw [← Real.rpow_neg hx_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]
          congr 1
          ring
        calc ((n.1 i + 1 : ℝ) ^ s[i])⁻¹
            ≤ (n.1 i + 1 : ℝ)⁻¹ := hinv1
          _ = (n.1 i + 1 : ℝ) ^ δ * ((n.1 i + 1 : ℝ) ^ (1 + δ))⁻¹ := hEq
          _ ≤ M ^ δ * ((n.1 i + 1 : ℝ) ^ (1 + δ))⁻¹ :=
            mul_le_mul_of_nonneg_right hrpow_le (by positivity)
    have hprod_le : mzvTerm s n.1 ≤
        (∏ i : Fin k, if i = last then M ^ (-(((k - 1 : ℕ) : ℝ) * δ)) else M ^ δ) *
          ∏ i : Fin k, ((n.1 i + 1 : ℝ) ^ (p i))⁻¹ := by
      unfold mzvTerm
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hbound i)
    have hcancel : (∏ i : Fin k, if i = last then M ^ (-(((k - 1 : ℕ) : ℝ) * δ)) else M ^ δ) = 1 := by
      have hsplit : Finset.univ = insert last (Finset.univ.erase last) :=
        (Finset.insert_erase (Finset.mem_univ last)).symm
      rw [hsplit, Finset.prod_insert (Finset.notMem_erase _ _)]
      simp only [↓reduceIte]
      have hrest : (∏ i ∈ Finset.univ.erase last,
          if i = last then M ^ (-(((k - 1 : ℕ) : ℝ) * δ)) else M ^ δ) =
          (M ^ δ) ^ (k - 1) := by
        have : ∀ i ∈ Finset.univ.erase last,
            (if i = last then M ^ (-(((k - 1 : ℕ) : ℝ) * δ)) else M ^ δ) = M ^ δ := by
          intro i hi
          simp only [ite_eq_right_iff]
          exact fun h => absurd h (Finset.ne_of_mem_erase hi)
        rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [hrest, ← Real.rpow_natCast (M ^ δ) (k - 1), ← Real.rpow_mul hM_pos.le,
        ← Real.rpow_add hM_pos]
      have hexp : -(((k - 1 : ℕ) : ℝ) * δ) + δ * ((k - 1 : ℕ) : ℝ) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    rw [hcancel, one_mul] at hprod_le
    exact hprod_le

theorem mzv_re_pos {s : List ℕ} (hs : IsAdmissible s) : 0 < (mzv s).re := by
  change 0 < mzvReal s
  unfold mzvReal
  let n0 : {n : Fin s.length → ℕ // StrictMono n} :=
    ⟨fun i => i.val, fun i j hij => hij⟩
  have hle : mzvTerm s n0.1 ≤
      ∑' n : {n : Fin s.length → ℕ // StrictMono n}, mzvTerm s n.1 :=
    (mzv_summable hs).le_tsum n0 (fun n _ => mzvTerm_nonneg s n.1)
  exact lt_of_lt_of_le (mzvTerm_pos s n0.1) hle

theorem mzv_ne_zero {s : List ℕ} (hs : IsAdmissible s) : mzv s ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.zero_re] at this
  exact (mzv_re_pos hs).ne' this

theorem mzv_singleton {k : ℕ} (hk : 2 ≤ k) : mzv [k] = riemannZeta (k : ℂ) := by
  have hk1 : 1 < k := by omega
  have hzeta : riemannZeta (k : ℂ) = ((∑' m : ℕ, 1 / (m : ℝ) ^ k : ℝ) : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hk1, Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    push_cast
    rfl
  rw [hzeta]
  unfold mzv mzvReal mzvTerm
  congr 1
  have hlen : ([k] : List ℕ).length = 1 := rfl
  let e : {n : Fin ([k] : List ℕ).length → ℕ // StrictMono n} ≃ ℕ :=
    { toFun := fun n => n.1 ⟨0, by simp⟩
      invFun := fun m => ⟨fun _ => m, fun i j hij => by
        exfalso
        have hi : i.val = 0 := Nat.lt_one_iff.mp (hlen ▸ i.isLt)
        have hj : j.val = 0 := Nat.lt_one_iff.mp (hlen ▸ j.isLt)
        have hlt : i.val < j.val := hij
        omega⟩
      left_inv := fun n => Subtype.ext (funext fun i => by
        have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (hlen ▸ i.isLt))
        subst hi
        rfl)
      right_inv := fun _ => rfl }
  have hterm : (∑' n : {n : Fin ([k] : List ℕ).length → ℕ // StrictMono n},
      ∏ i : Fin ([k] : List ℕ).length, ((n.1 i + 1 : ℝ) ^ [k][i])⁻¹) =
      ∑' n : {n : Fin ([k] : List ℕ).length → ℕ // StrictMono n}, ((e n + 1 : ℝ) ^ k)⁻¹ := by
    refine tsum_congr fun n => ?_
    simp [e]
  rw [hterm, Equiv.tsum_eq e (fun m => ((m + 1 : ℝ) ^ k)⁻¹)]
  have hsum_zeta : Summable (fun m : ℕ => 1 / (m : ℝ) ^ k) := by
    have : Summable (fun m : ℕ => ((m : ℝ) ^ (k : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by exact_mod_cast hk1)
    refine this.congr fun m => ?_
    simp [Real.rpow_natCast, one_div]
  rw [hsum_zeta.tsum_eq_zero_add]
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ k = 0 := by
    rw [Nat.cast_zero, zero_pow (by omega), div_zero]
  rw [h0, zero_add]
  refine tsum_congr fun m => ?_
  simp [Nat.cast_add, Nat.cast_one, one_div]

theorem mzv_two_eq_riemannZeta_two : mzv [2] = riemannZeta 2 := by
  simpa using mzv_singleton (k := 2) (le_refl 2)

theorem pi_sq_mem_mzvSpace_two : (Real.pi : ℂ) ^ 2 ∈ mzvSpace ℚ 2 := by
  have h2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hpi : (Real.pi : ℂ) ^ 2 = (6 : ℚ) • mzv [2] := by
    rw [mzv_two_eq_riemannZeta_two, h2, Algebra.smul_def]
    simp only [map_ofNat]
    ring
  rw [hpi]
  exact Submodule.smul_mem _ _ (mzv_mem_mzvSpace ℚ (isAdmissible_singleton (le_refl 2)))

theorem pi_sq_mem_mzvSpace_qbar_two : (Real.pi : ℂ) ^ 2 ∈ mzvSpace qbar 2 := by
  have h2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hpi : (Real.pi : ℂ) ^ 2 = (6 : qbar) • mzv [2] := by
    rw [mzv_two_eq_riemannZeta_two, h2, Algebra.smul_def]
    simp only [map_ofNat]
    ring
  rw [hpi]
  exact Submodule.smul_mem _ _ (mzv_mem_mzvSpace qbar (isAdmissible_singleton (le_refl 2)))

theorem pi_sq_pow_mem_mzvSpace (m : ℕ) : ((Real.pi : ℂ) ^ 2) ^ m ∈ mzvSpace ℚ (2 * m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [mul_zero, pow_zero]
    simpa [mzv_nil, mzvWeight] using mzv_mem_mzvSpace ℚ isAdmissible_nil
  · have hm2 : 2 ≤ 2 * m := by omega
    let q : ℚ := (-1) ^ (m + 1) * (2 : ℚ) ^ (2 * m - 1) * bernoulli (2 * m) / ((2 * m)! : ℚ)
    have hzeta : riemannZeta ((2 * m : ℕ) : ℂ) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * m) := by
      have := riemannZeta_two_mul_nat hm
      simp only [q]
      push_cast at this ⊢
      rw [this]
      ring
    have hzeta_ne : riemannZeta ((2 * m : ℕ) : ℂ) ≠ 0 := by
      apply riemannZeta_ne_zero_of_one_lt_re
      have : (1 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 1 < 2 * m)
      simpa using this
    have hq_ne : q ≠ 0 := by
      intro hq0
      apply hzeta_ne
      rw [hzeta, hq0, Rat.cast_zero, zero_mul]
    have hpow : ((Real.pi : ℂ) ^ 2) ^ m = q⁻¹ • mzv [2 * m] := by
      rw [mzv_singleton hm2, hzeta, Algebra.smul_def, eq_ratCast]
      rw [← mul_assoc, ← Rat.cast_mul, inv_mul_cancel₀ hq_ne, Rat.cast_one,
        one_mul, ← pow_mul]
    rw [hpow]
    exact Submodule.smul_mem _ _ (mzv_mem_mzvSpace ℚ (isAdmissible_singleton hm2))

end ConvergenceAndPositivity

/-! ## Part 1: Over-$\overline{\mathbb{Q}}$ Weight-Grading Direct Sum & Linear Disjointness -/

section WeightGradingAndDisjointness

lemma mzvSpace_rat_subset_qbar (n : ℕ) :
    (mzvSpace ℚ n : Set ℂ) ⊆ (mzvSpace qbar n : Set ℂ) := by
  intro z hz
  change z ∈ mzvSpace qbar n
  unfold mzvSpace at hz ⊢
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [show a • x = (algebraMap ℚ qbar a) • x by simp [Algebra.smul_def]]
    exact Submodule.smul_mem _ _ hx

theorem mzvSpace_qbar_iSupIndep (hAlg : OAI.HoffmanBasisAlg) :
    iSupIndep (mzvSpace qbar) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum
  have hv_span : ∀ n ∈ S,
      ∃ c : HoffmanWord n →₀ qbar,
        (c.sum fun w a => a • mzv w.1) = v n := fun n hn => by
    have hmem : v n ∈ Submodule.span qbar (Set.range (fun w : HoffmanWord n => mzv w.1)) := by
      rw [← hAlg.1 n]
      exact hv n hn
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  choose c hc using hv_span
  let liftWord (n : ℕ) (w : HoffmanWord n) : AllHoffmanWord := ⟨w.1, w.2.1⟩
  have hlift_inj (n : ℕ) : Function.Injective (liftWord n) := fun _ _ h =>
    Subtype.ext (congrArg (fun x : AllHoffmanWord => x.1) h)
  let C : AllHoffmanWord →₀ qbar :=
    ∑ n ∈ S.attach, Finsupp.mapDomain (liftWord n.1) (c n.1 n.2)
  have hsum_finsupp : ∀ (T : Finset {m // m ∈ S}) (F : {m // m ∈ S} → AllHoffmanWord →₀ qbar),
      ((∑ n ∈ T, F n).sum fun w a => a • mzv w.1) =
        ∑ n ∈ T, ((F n).sum fun w a => a • mzv w.1) := by
    intro T F
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), ih]
  have hC_eval : (C.sum fun w a => a • mzv w.1) = 0 := by
    have hmap : ∀ (n : ℕ) (hn : n ∈ S),
        ((Finsupp.mapDomain (liftWord n) (c n hn)).sum fun w a => a • mzv w.1) = v n := by
      intro n hn
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
      exact hc n hn
    calc (C.sum fun w a => a • mzv w.1)
        = ∑ n ∈ S.attach, ((Finsupp.mapDomain (liftWord n.1) (c n.1 n.2)).sum fun w a =>
            a • mzv w.1) := hsum_finsupp _ _
      _ = ∑ n ∈ S.attach, v n.1 := Finset.sum_congr rfl fun n _ => hmap n.1 n.2
      _ = ∑ n ∈ S, v n := Finset.sum_attach S v
      _ = 0 := hsum
  have hC_zero : C = 0 := by
    have hli := (linearIndependent_iff'.mp hAlg.2) C.support C
    have hzero_on : ∀ w ∈ C.support, C w = 0 := hli (by
      rw [← hC_eval]
      rfl)
    refine Finsupp.ext fun w => ?_
    by_cases hw : w ∈ C.support
    · exact hzero_on w hw
    · exact Finsupp.notMem_support_iff.mp hw
  intro n hn
  have hcn_zero : c n hn = 0 := by
    refine Finsupp.ext fun w => ?_
    have hwC : C (liftWord n w) = 0 := by rw [hC_zero]; rfl
    have hsum_apply : C (liftWord n w) =
        ∑ m ∈ S.attach, (Finsupp.mapDomain (liftWord m.1) (c m.1 m.2)) (liftWord n w) := by
      simp [C]
    rw [hsum_apply] at hwC
    have hsingle : ∀ m : {m // m ∈ S}, m.1 ≠ n →
        (Finsupp.mapDomain (liftWord m.1) (c m.1 m.2)) (liftWord n w) = 0 := by
      intro m hm
      by_contra hne
      have hmem : liftWord n w ∈ (Finsupp.mapDomain (liftWord m.1) (c m.1 m.2)).support :=
        Finsupp.mem_support_iff.mpr hne
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨w', _, hw'⟩
      have hwt : mzvWeight w'.1 = mzvWeight w.1 := congrArg (fun x => mzvWeight x.1) hw'
      rw [w'.2.2, w.2.2] at hwt
      exact hm hwt
    rw [Finset.sum_eq_single ⟨n, hn⟩ (fun m _ hm => hsingle m (fun h => hm (Subtype.ext h)))
      (fun h => absurd (Finset.mem_attach _ _) h)] at hwC
    dsimp only at hwC
    rw [Finsupp.mapDomain_apply_of_injective (hlift_inj n)] at hwC
    exact hwC
  rw [← hc n hn, hcn_zero]
  simp

theorem mzvSpace_rat_inter_qbar (hAlg : OAI.HoffmanBasisAlg) :
    ((⨆ n : ℕ, mzvSpace ℚ n : Submodule ℚ ℂ) : Set ℂ) ∩ (qbar : Set ℂ) =
      Set.range (algebraMap ℚ ℂ) := by
  ext z
  constructor
  · rintro ⟨hz_rat, hz_qbar⟩
    rw [SetLike.mem_coe, Submodule.mem_iSup_iff_exists_finsupp] at hz_rat
    rcases hz_rat with ⟨f, hf_mem, rfl⟩
    have hf_qbar : ∀ n, f n ∈ mzvSpace qbar n := fun n =>
      mzvSpace_rat_subset_qbar n (hf_mem n)
    let g : ℕ →₀ ℂ := Finsupp.single 0 (f.sum fun _ x => x)
    have hg_mem : ∀ n, g n ∈ mzvSpace qbar n := fun n => by
      by_cases hn : n = 0
      · subst hn
        simp only [g, Finsupp.single_eq_same]
        have hz_eq : (f.sum fun _ x => x) = (⟨_, hz_qbar⟩ : qbar) • mzv [] := by
          simp [mzv_nil, Algebra.smul_def]
        rw [hz_eq]
        exact Submodule.smul_mem _ _ (by
          simpa [mzvWeight] using mzv_mem_mzvSpace qbar isAdmissible_nil)
      · simp [g, Finsupp.single_eq_of_ne hn]
    let S : Finset ℕ := insert 0 f.support
    have hsum_diff : ∑ n ∈ S, (f n - g n) = 0 := by
      have hf_sum : ∑ n ∈ S, f n = f.sum fun _ x => x := by
        rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert 0 f.support)]
        intro n _ hn
        exact Finsupp.notMem_support_iff.mp hn
      have hg_sum : ∑ n ∈ S, g n = f.sum fun _ x => x := by
        rw [Finset.sum_eq_single 0]
        · simp [g]
        · intro n _ hn
          simp [g, hn]
        · intro h0
          exact absurd (Finset.mem_insert_self 0 f.support) h0
      rw [Finset.sum_sub_distrib, hf_sum, hg_sum, sub_self]
    have hdiff_zero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (mzvSpace_qbar_iSupIndep hAlg) S (fun n => f n - g n)
      (fun n _ => Submodule.sub_mem _ (hf_qbar n) (hg_mem n)) hsum_diff
    have hf_eq_zero : ∀ n ≠ 0, f n = 0 := fun n hn => by
      by_cases hmem : n ∈ f.support
      · have h0 := hdiff_zero n (Finset.mem_insert_of_mem hmem)
        have hgn : g n = 0 := Finsupp.single_eq_of_ne hn
        rwa [hgn, sub_zero] at h0
      · exact Finsupp.notMem_support_iff.mp hmem
    have hz_in_0 : (f.sum fun _ x => x) ∈ mzvSpace ℚ 0 := by
      have hsum0 : (f.sum fun _ x => x) = f 0 := by
        rw [Finsupp.sum]
        by_cases h0 : 0 ∈ f.support
        · rw [Finset.sum_eq_single 0]
          · intro n _ hn; exact hf_eq_zero n hn
          · intro h0'; exact absurd h0 h0'
        · have hf0 : f 0 = 0 := Finsupp.notMem_support_iff.mp h0
          rw [hf0]
          exact Finset.sum_eq_zero fun n hn => hf_eq_zero n (fun h => h0 (h ▸ hn))
      rw [hsum0]
      exact hf_mem 0
    have hmzv0 : mzvSpace ℚ 0 = Submodule.span ℚ {(1 : ℂ)} := by
      apply le_antisymm
      · rw [mzvSpace, Submodule.span_le]
        rintro x ⟨s, hs, hwt, rfl⟩
        have hs0 : s = [] := by
          by_contra hne
          have hpos : 0 < s.sum := by
            rcases List.exists_cons_of_ne_nil hne with ⟨a, l, rfl⟩
            have ha : 1 ≤ a := hs.1 a (by simp)
            simp only [List.sum_cons]
            omega
          exact hpos.ne' hwt
        subst hs0
        simp [mzv_nil]
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        simpa [mzv_nil, mzvWeight] using mzv_mem_mzvSpace ℚ isAdmissible_nil
    rw [hmzv0, Submodule.mem_span_singleton] at hz_in_0
    rcases hz_in_0 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simpa [Algebra.smul_def] using hq
  · rintro ⟨q, rfl⟩
    refine ⟨?_, qbar.algebraMap_mem q⟩
    rw [SetLike.mem_coe]
    refine Submodule.mem_iSup_of_mem 0 ?_
    have hq : algebraMap ℚ ℂ q = q • mzv [] := by
      simp [mzv_nil, Algebra.smul_def]
    rw [hq]
    exact Submodule.smul_mem _ _ (by simpa [mzvWeight] using mzv_mem_mzvSpace ℚ isAdmissible_nil)

/-- Weight-`n` homogeneous component of a `qbar`-linear combination of admissible MZVs. -/
def weightFilter (n : ℕ) (f : Admissible →₀ qbar) : Admissible →₀ qbar :=
  f.filter (fun s => mzvWeight s.1 = n)

/-- Evaluation of a `qbar`-linear combination of admissible MZVs in `ℂ`. -/
def evalMZVQbar : (Admissible →₀ qbar) →ₗ[qbar] ℂ :=
  Finsupp.linearCombination qbar (fun s : Admissible => mzv s.1)

/-- Evaluation of a `ℚ`-linear combination of admissible MZVs in `ℂ`. -/
def evalMZVRat : (Admissible →₀ ℚ) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (fun s : Admissible => mzv s.1)

/-- Inclusion of `ℚ`-linear combinations of MZVs into `qbar`-linear combinations. -/
def ratToQbarFinsupp : (Admissible →₀ ℚ) →ₗ[ℚ] (Admissible →₀ qbar) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℚ qbar)

private lemma evalMZVQbar_weightFilter_mem (f : Admissible →₀ qbar) (n : ℕ) :
    evalMZVQbar (weightFilter n f) ∈ mzvSpace qbar n := by
  dsimp [evalMZVQbar]
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hwt : mzvWeight s.1 = n := by
    have hne : (weightFilter n f) s ≠ 0 := Finsupp.mem_support_iff.mp hs
    by_contra hne_wt
    exact hne (by simp [weightFilter, hne_wt])
  rw [← hwt]
  exact Submodule.smul_mem _ _ (mzv_mem_mzvSpace qbar s.2)

private lemma finsupp_finset_sum_apply {α M ι : Type*} [DecidableEq ι] [AddCommMonoid M]
    (S : Finset ι) (F : ι → α →₀ M) (a : α) :
    (∑ i ∈ S, F i) a = ∑ i ∈ S, F i a := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi _ => simp [Finset.sum_insert hi]

private lemma sum_weightFilter_eq (f : Admissible →₀ qbar) {S : Finset ℕ}
    (hS : f.support.image (fun s : Admissible => mzvWeight s.1) ⊆ S) :
    ∑ n ∈ S, weightFilter n f = f := by
  classical
  refine Finsupp.ext fun s => ?_
  rw [finsupp_finset_sum_apply]
  by_cases hs : s ∈ f.support
  · have hmem : mzvWeight s.1 ∈ S := hS (Finset.mem_image_of_mem _ hs)
    rw [Finset.sum_eq_single (mzvWeight s.1)]
    · simp [weightFilter]
    · intro k _ hk
      simp [weightFilter, Ne.symm hk]
    · intro hnot
      exact absurd hmem hnot
  · have h0 : f s = 0 := Finsupp.notMem_support_iff.mp hs
    rw [h0]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [weightFilter, Finsupp.filter_apply, h0, ite_self]

theorem mzv_qbar_relation_weight_decomposition (hAlg : OAI.HoffmanBasisAlg)
    (f : Admissible →₀ qbar) (hf : evalMZVQbar f = 0) (n : ℕ) :
    evalMZVQbar (weightFilter n f) = 0 := by
  let S : Finset ℕ := insert n (f.support.image (fun s : Admissible => mzvWeight s.1))
  have hsum_filt : ∑ k ∈ S, weightFilter k f = f :=
    sum_weightFilter_eq f (Finset.subset_insert n _)
  have hsum_eval : ∑ k ∈ S, evalMZVQbar (weightFilter k f) = 0 := by
    rw [← map_sum, hsum_filt, hf]
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (mzvSpace_qbar_iSupIndep hAlg) S (fun k => evalMZVQbar (weightFilter k f))
    (fun k _ => evalMZVQbar_weightFilter_mem f k) hsum_eval
  exact hzero n (Finset.mem_insert_self n _)

/-- Every $\overline{\mathbb{Q}}$-linear relation among admissible MZVs decomposes weight-by-weight
and lies in the $\overline{\mathbb{Q}}$-span of $\mathbb{Q}$-linear weight-homogeneous relations. -/
theorem mzv_qbar_relation_generated_by_rat_homogeneous
    (hAlg : OAI.HoffmanBasisAlg) (hRat : OAI.HoffmanBasisRat) :
    LinearMap.ker evalMZVQbar =
      Submodule.span qbar {ratToQbarFinsupp r |
        (r : Admissible →₀ ℚ) (_ : evalMZVRat r = 0)
        (_ : ∃ n : ℕ, ∀ s ∈ r.support, mzvWeight s.1 = n)} := by
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    rw [← sum_weightFilter_eq f Finset.Subset.rfl]
    refine Submodule.sum_mem _ fun n _ => ?_
    let g : Admissible →₀ qbar := weightFilter n f
    have hg_eval : evalMZVQbar g = 0 := mzv_qbar_relation_weight_decomposition hAlg f hf n
    have hg_wt : ∀ s ∈ g.support, mzvWeight s.1 = n := fun s hs => by
      have hne : g s ≠ 0 := Finsupp.mem_support_iff.mp hs
      by_contra hne_wt
      exact hne (by simp [g, weightFilter, hne_wt])
    have hex_rat : ∀ s ∈ g.support, ∃ r : Admissible →₀ ℚ,
        evalMZVRat r = 0 ∧ (∀ t ∈ r.support, mzvWeight t.1 = n) ∧
        (∀ t : Admissible, ¬ IsHoffmanWord t.1 → r t = if s = t then 1 else 0) := by
      intro s hs
      have hs_wt : mzvWeight s.1 = n := hg_wt s hs
      have hmem_rat : mzv s.1 ∈ Submodule.span ℚ (Set.range (fun w : HoffmanWord n => mzv w.1)) := by
        rw [← hRat.1 n, ← hs_wt]
        exact mzv_mem_mzvSpace ℚ s.2
      rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_rat with ⟨c, hc⟩
      let r : Admissible →₀ ℚ :=
        Finsupp.single s 1 -
          ∑ w ∈ c.support, Finsupp.single (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible) (c w)
      refine ⟨r, ?_, ?_, ?_⟩
      · have hr_eval : evalMZVRat r =
            mzv s.1 - ∑ w ∈ c.support, c w • mzv w.1 := by
          simp only [r, evalMZVRat, map_sub, map_sum, Finsupp.linearCombination_single, one_smul]
        rw [hr_eval]
        have hc_sum : ∑ w ∈ c.support, c w • mzv w.1 = mzv s.1 := hc
        rw [hc_sum, sub_self]
      · intro t ht
        have hmem_supp : t ∈ insert s (c.support.image
            (fun w : HoffmanWord n => (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible))) := by
          have ht_ne : r t ≠ 0 := Finsupp.mem_support_iff.mp ht
          by_contra hnot
          apply ht_ne
          have h1 : Finsupp.single s (1 : ℚ) t = 0 := by
            have hst : s ≠ t := fun h => hnot (h ▸ Finset.mem_insert_self _ _)
            exact Finsupp.single_eq_of_ne hst.symm
          have h2 : (∑ w ∈ c.support, Finsupp.single
              (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible) (c w)) t = 0 := by
            rw [finsupp_finset_sum_apply]
            refine Finset.sum_eq_zero fun w hw => ?_
            have hwt : (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible) ≠ t := by
              intro h
              apply hnot
              rw [← h]
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
            exact Finsupp.single_eq_of_ne hwt.symm
          change Finsupp.single s (1 : ℚ) t - (∑ w ∈ c.support, Finsupp.single
              (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible) (c w)) t = 0
          rw [h1, h2, sub_self]
        rcases Finset.mem_insert.mp hmem_supp with rfl | hw
        · exact hs_wt
        · rcases Finset.mem_image.mp hw with ⟨w, _, rfl⟩
          exact w.2.2
      · intro t ht_not
        have h2 : (∑ w ∈ c.support, Finsupp.single
            (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible) (c w)) t = 0 := by
          rw [finsupp_finset_sum_apply]
          refine Finset.sum_eq_zero fun w _ => ?_
          have hwt : (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible) ≠ t := by
            intro h
            apply ht_not
            rw [← h]
            exact w.2.1
          exact Finsupp.single_eq_of_ne hwt.symm
        change Finsupp.single s (1 : ℚ) t - (∑ w ∈ c.support, Finsupp.single
            (⟨w.1, isAdmissible_of_isHoffmanWord w.2.1⟩ : Admissible) (c w)) t = _
        rw [h2, sub_zero, Finsupp.single_apply]
    choose rs hrs_eval hrs_wt hrs_nonhoff using fun s : {s // s ∈ g.support} => hex_rat s.1 s.2
    let approx : Admissible →₀ qbar :=
      ∑ s ∈ g.support.attach, (g s.1) • ratToQbarFinsupp (rs s)
    have happrox_mem : approx ∈ Submodule.span qbar {ratToQbarFinsupp r |
        (r : Admissible →₀ ℚ) (_ : evalMZVRat r = 0)
        (_ : ∃ n : ℕ, ∀ s ∈ r.support, mzvWeight s.1 = n)} := by
      refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨rs s, hrs_eval s, ⟨n, hrs_wt s⟩, rfl⟩
    have hdiff_eval : evalMZVQbar (g - approx) = 0 := by
      have happrox_eval : evalMZVQbar approx = 0 := by
        dsimp [approx]
        rw [map_sum]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [map_smul]
        have hr0 : evalMZVQbar (ratToQbarFinsupp (rs s)) = 0 := by
          dsimp [evalMZVQbar, ratToQbarFinsupp]
          rw [Finsupp.linearCombination_apply, Finsupp.mapRange.linearMap_apply,
            Finsupp.sum_mapRange_index (fun i => zero_smul qbar (mzv i.1))]
          have hq := hrs_eval s
          dsimp [evalMZVRat] at hq
          rw [Finsupp.linearCombination_apply] at hq
          calc ∑ t ∈ (rs s).support, (algebraMap ℚ qbar ((rs s) t)) • mzv t.1
              = ∑ t ∈ (rs s).support, ((rs s) t) • mzv t.1 := by
                refine Finset.sum_congr rfl fun t _ => ?_
                simp [Algebra.smul_def]
            _ = 0 := hq
        rw [hr0, smul_zero]
      rw [map_sub, hg_eval, happrox_eval, sub_zero]
    have hdiff_nonhoff : ∀ t : Admissible, ¬ IsHoffmanWord t.1 → (g - approx) t = 0 := by
      intro t ht_not
      simp only [Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero]
      dsimp [approx]
      rw [finsupp_finset_sum_apply]
      have hterm : ∀ s : {s // s ∈ g.support},
          ((g s.1) • ratToQbarFinsupp (rs s)) t = if s.1 = t then g s.1 else 0 := by
        intro s
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ratToQbarFinsupp,
          Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Algebra.linearMap_apply,
          hrs_nonhoff s t ht_not]
        split_ifs <;> simp
      simp_rw [hterm]
      by_cases ht_supp : t ∈ g.support
      · rw [Finset.sum_eq_single ⟨t, ht_supp⟩]
        · simp
        · intro s _ hs
          have hst : s.1 ≠ t := fun h => hs (Subtype.ext h)
          simp [hst]
        · intro hnot
          exact absurd (Finset.mem_attach _ ⟨t, ht_supp⟩) hnot
      · have hgt : g t = 0 := Finsupp.notMem_support_iff.mp ht_supp
        rw [hgt]
        symm
        refine Finset.sum_eq_zero fun s _ => ?_
        have hst : s.1 ≠ t := fun h => ht_supp (h ▸ s.2)
        simp [hst]
    let liftH (w : AllHoffmanWord) : Admissible := ⟨w.1, isAdmissible_of_isHoffmanWord w.2⟩
    have h_liftH_inj : Function.Injective liftH := fun _ _ h =>
      Subtype.ext (congrArg (fun x : Admissible => x.1) h)
    let h_hoff : AllHoffmanWord →₀ qbar :=
      (g - approx).comapDomain liftH (fun _ _ _ _ h => h_liftH_inj h)
    have h_hoff_eval : (h_hoff.sum fun w a => a • mzv w.1) = 0 := by
      have hmap : Finsupp.mapDomain liftH h_hoff = g - approx := by
        refine Finsupp.ext fun t => ?_
        by_cases ht : IsHoffmanWord t.1
        · let w : AllHoffmanWord := ⟨t.1, ht⟩
          have hwt : liftH w = t := Subtype.ext rfl
          rw [← hwt, Finsupp.mapDomain_apply_of_injective h_liftH_inj]
          rfl
        · have h0 : (Finsupp.mapDomain liftH h_hoff) t = 0 := by
            by_contra hne
            have hmem := Finsupp.mem_support_iff.mpr hne
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support hmem) with ⟨w, _, hw⟩
            apply ht
            rw [← hw]
            exact w.2
          rw [h0, hdiff_nonhoff t ht]
      have h1 : evalMZVQbar (Finsupp.mapDomain liftH h_hoff) = 0 := by
        rw [hmap, hdiff_eval]
      dsimp [evalMZVQbar] at h1
      rw [Finsupp.linearCombination_apply] at h1
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])] at h1
      exact h1
    have h_hoff_zero : h_hoff = 0 := by
      have hli := (linearIndependent_iff'.mp hAlg.2) h_hoff.support h_hoff
      have hzero_on : ∀ w ∈ h_hoff.support, h_hoff w = 0 := hli (by
        rw [← h_hoff_eval]
        rfl)
      refine Finsupp.ext fun w => ?_
      by_cases hw : w ∈ h_hoff.support
      · exact hzero_on w hw
      · exact Finsupp.notMem_support_iff.mp hw
    have hg_eq_approx : g = approx := by
      rw [← sub_eq_zero]
      refine Finsupp.ext fun t => ?_
      by_cases ht : IsHoffmanWord t.1
      · let w : AllHoffmanWord := ⟨t.1, ht⟩
        have hw0 : h_hoff w = 0 := by rw [h_hoff_zero]; rfl
        have hw0' : (g - approx) (liftH w) = 0 := hw0
        simpa [liftH, w] using hw0'
      · exact hdiff_nonhoff t ht
    change g ∈ _
    rw [hg_eq_approx]
    exact happrox_mem
  · rw [Submodule.span_le]
    rintro f ⟨r, hr_eval, _, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    dsimp [evalMZVQbar, ratToQbarFinsupp]
    rw [Finsupp.linearCombination_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.sum_mapRange_index (fun i => zero_smul qbar (mzv i.1))]
    have hq : ∑ s ∈ r.support, r s • mzv s.1 = 0 := by
      dsimp [evalMZVRat] at hr_eval
      rw [Finsupp.linearCombination_apply] at hr_eval
      exact hr_eval
    calc ∑ s ∈ r.support, (algebraMap ℚ qbar (r s)) • mzv s.1
        = ∑ s ∈ r.support, r s • mzv s.1 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [Algebra.smul_def]
      _ = 0 := hq

end WeightGradingAndDisjointness

/-! ## Part 2: Universal Transcendence of Every Non-Empty MZV & Distinct-Weight Ratios -/

section UniversalTranscendence

private lemma mzvSpace_zero_eq_span_one :
    mzvSpace qbar 0 = Submodule.span qbar {(1 : ℂ)} := by
  apply le_antisymm
  · rw [mzvSpace, Submodule.span_le]
    rintro x ⟨s, hs, hwt, rfl⟩
    have hs0 : s = [] := by
      by_contra hne
      have hpos : 0 < s.sum := by
        rcases List.exists_cons_of_ne_nil hne with ⟨a, l, rfl⟩
        have ha : 1 ≤ a := hs.1 a (by simp)
        simp only [List.sum_cons]
        omega
      exact hpos.ne' hwt
    subst hs0
    simp [mzv_nil]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa [mzv_nil, mzvWeight] using mzv_mem_mzvSpace qbar isAdmissible_nil

private lemma mem_qbar_iff_isAlgebraic {z : ℂ} :
    z ∈ qbar ↔ IsAlgebraic ℚ z :=
  mem_algebraicClosure_iff

private lemma transcendental_of_notMem_qbar {z : ℂ} (hz : z ∉ qbar) :
    Transcendental ℚ z := by
  intro halg
  exact hz (mem_qbar_iff_isAlgebraic.mpr halg)

theorem mzv_transcendental_of_mem_ge_two (hAlg : OAI.HoffmanBasisAlg) {z : ℂ}
    (hz_ne : z ≠ 0) (hz_mem : z ∈ ⨆ (n : ℕ) (_ : 2 ≤ n), mzvSpace qbar n) :
    Transcendental ℚ z := by
  apply transcendental_of_notMem_qbar
  intro hz_qbar
  have hz0 : z ∈ mzvSpace qbar 0 := by
    rw [mzvSpace_zero_eq_span_one, Submodule.mem_span_singleton]
    exact ⟨⟨z, hz_qbar⟩, by simp [Algebra.smul_def]⟩
  have hdisj : Disjoint (mzvSpace qbar 0) (⨆ (n : ℕ) (_ : n ≠ 0), mzvSpace qbar n) :=
    (iSupIndep_def.mp (mzvSpace_qbar_iSupIndep hAlg)) 0
  have hle : (⨆ (n : ℕ) (_ : 2 ≤ n), mzvSpace qbar n) ≤
      (⨆ (n : ℕ) (_ : n ≠ 0), mzvSpace qbar n) := by
    refine iSup₂_le fun n hn => ?_
    exact le_iSup₂_of_le n (by omega) le_rfl
  have hz_bot : z ∈ mzvSpace qbar 0 ⊓ ⨆ (n : ℕ) (_ : n ≠ 0), mzvSpace qbar n :=
    ⟨hz0, hle hz_mem⟩
  rw [hdisj.eq_bot] at hz_bot
  exact hz_ne hz_bot

theorem mzv_weight_ge_two_of_ne_nil {s : List ℕ} (hs : IsAdmissible s) (hne : s ≠ []) :
    2 ≤ mzvWeight s := by
  have hgl : 2 ≤ s.getLast hne := hs.2 hne
  have hmem : s.getLast hne ∈ s := List.getLast_mem hne
  have hle : s.getLast hne ≤ s.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  exact hgl.trans hle

theorem mzv_transcendental (hAlg : OAI.HoffmanBasisAlg) {s : List ℕ}
    (hs : IsAdmissible s) (hne : s ≠ []) :
    Transcendental ℚ (mzv s) := by
  refine mzv_transcendental_of_mem_ge_two hAlg (mzv_ne_zero hs) ?_
  exact Submodule.mem_iSup_of_mem (mzvWeight s)
    (Submodule.mem_iSup_of_mem (mzv_weight_ge_two_of_ne_nil hs hne) (mzv_mem_mzvSpace qbar hs))

theorem mzv_ratio_transcendental (hAlg : OAI.HoffmanBasisAlg) {s t : List ℕ}
    (hs : IsAdmissible s) (ht : IsAdmissible t) (hwt : mzvWeight s ≠ mzvWeight t) :
    Transcendental ℚ (mzv s / mzv t) := by
  apply transcendental_of_notMem_qbar
  intro hratio
  have hmul : mzv s = (⟨mzv s / mzv t, hratio⟩ : qbar) • mzv t := by
    change mzv s = (mzv s / mzv t) * mzv t
    rw [div_mul_cancel₀ _ (mzv_ne_zero ht)]
  have hs_in_t : mzv s ∈ mzvSpace qbar (mzvWeight t) := by
    rw [hmul]
    exact Submodule.smul_mem _ _ (mzv_mem_mzvSpace qbar ht)
  have hdisj : Disjoint (mzvSpace qbar (mzvWeight s)) (mzvSpace qbar (mzvWeight t)) :=
    (mzvSpace_qbar_iSupIndep hAlg).pairwiseDisjoint hwt
  have hbot : mzv s ∈ mzvSpace qbar (mzvWeight s) ⊓ mzvSpace qbar (mzvWeight t) :=
    ⟨mzv_mem_mzvSpace qbar hs, hs_in_t⟩
  rw [hdisj.eq_bot] at hbot
  exact mzv_ne_zero hs hbot

end UniversalTranscendence

/-! ## Part 3: Odd-Weight MZV Obstruction Against $\overline{\mathbb{Q}}[\pi^2]$ -/

section OddWeightObstruction

theorem adjoin_pi_sq_subset_even_mzvSpace :
    (Algebra.adjoin qbar {(Real.pi : ℂ) ^ 2} : Set ℂ) ⊆
      (⨆ m : ℕ, mzvSpace qbar (2 * m) : Submodule qbar ℂ) := by
  intro z hz
  rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hz
  rcases hz with ⟨P, rfl⟩
  change Polynomial.aeval ((Real.pi : ℂ) ^ 2) P ∈ ⨆ m : ℕ, mzvSpace qbar (2 * m)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun m _ => ?_
  have hpow : ((Real.pi : ℂ) ^ 2) ^ m ∈ mzvSpace qbar (2 * m) :=
    mzvSpace_rat_subset_qbar (2 * m) (pi_sq_pow_mem_mzvSpace m)
  have hsmul : (algebraMap qbar ℂ) (P.coeff m) * ((Real.pi : ℂ) ^ 2) ^ m =
      (P.coeff m) • ((Real.pi : ℂ) ^ 2) ^ m := rfl
  rw [hsmul]
  exact Submodule.mem_iSup_of_mem m (Submodule.smul_mem _ _ hpow)

theorem mzv_odd_weight_not_mem_qbar_pi_sq (hAlg : OAI.HoffmanBasisAlg) {s : List ℕ}
    (hs : IsAdmissible s) (hodd : Odd (mzvWeight s)) :
    mzv s ∉ Algebra.adjoin qbar {(Real.pi : ℂ) ^ 2} := by
  intro hmem
  have heven : mzv s ∈ ⨆ m : ℕ, mzvSpace qbar (2 * m) :=
    adjoin_pi_sq_subset_even_mzvSpace hmem
  have hdisj : Disjoint (mzvSpace qbar (mzvWeight s))
      (⨆ (k : ℕ) (_ : k ≠ mzvWeight s), mzvSpace qbar k) :=
    (iSupIndep_def.mp (mzvSpace_qbar_iSupIndep hAlg)) (mzvWeight s)
  have hle : (⨆ m : ℕ, mzvSpace qbar (2 * m)) ≤
      ⨆ (k : ℕ) (_ : k ≠ mzvWeight s), mzvSpace qbar k := by
    refine iSup_le fun m => ?_
    have hne : 2 * m ≠ mzvWeight s := by
      rcases hodd with ⟨k, hk⟩
      omega
    exact le_iSup₂_of_le (2 * m) hne le_rfl
  have hbot : mzv s ∈ mzvSpace qbar (mzvWeight s) ⊓
      ⨆ (k : ℕ) (_ : k ≠ mzvWeight s), mzvSpace qbar k :=
    ⟨mzv_mem_mzvSpace qbar hs, hle heven⟩
  rw [hdisj.eq_bot] at hbot
  exact mzv_ne_zero hs hbot

end OddWeightObstruction

/-! ## Part 4: Zagier Dimension, Padovan Recurrence, & Exact Plastic-Number Growth -/

section PlasticNumberGrowth

/-- Structural-recursion triple producing the `Finset` of Hoffman `{2, 3}`-words of weight `n`. -/
def hoffmanWordTriple : ℕ → Finset (List ℕ) × Finset (List ℕ) × Finset (List ℕ)
  | 0 => ({[]}, ∅, {[2]})
  | n + 1 =>
    let p := hoffmanWordTriple n
    (p.2.1, p.2.2, p.2.1.image (2 :: ·) ∪ p.1.image (3 :: ·))

/-- The finite set of all Hoffman `{2, 3}`-words of weight `n`. -/
def hoffmanWordFinset (n : ℕ) : Finset (List ℕ) :=
  (hoffmanWordTriple n).1

private lemma hoffmanWordFinset_zero : hoffmanWordFinset 0 = {[]} := rfl
private lemma hoffmanWordFinset_one : hoffmanWordFinset 1 = ∅ := rfl
private lemma hoffmanWordFinset_two : hoffmanWordFinset 2 = {[2]} := rfl
private lemma hoffmanWordFinset_add_three (n : ℕ) :
    hoffmanWordFinset (n + 3) =
      (hoffmanWordFinset (n + 1)).image (2 :: ·) ∪ (hoffmanWordFinset n).image (3 :: ·) := rfl

lemma mem_hoffmanWordFinset_iff (n : ℕ) (s : List ℕ) :
    s ∈ hoffmanWordFinset n ↔ IsHoffmanWord s ∧ mzvWeight s = n := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    match n with
    | 0 =>
      rw [hoffmanWordFinset_zero, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨fun _ hx => by simp at hx, rfl⟩
      · rintro ⟨hs, hwt⟩
        by_contra hne
        rcases List.exists_cons_of_ne_nil hne with ⟨x, t, rfl⟩
        have hx : x = 2 ∨ x = 3 := hs x (by simp)
        simp only [mzvWeight, List.sum_cons] at hwt
        rcases hx with rfl | rfl <;> omega
    | 1 =>
      rw [hoffmanWordFinset_one]
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro hs hwt
      have hne : s ≠ [] := by
        rintro rfl
        simp [mzvWeight] at hwt
      rcases List.exists_cons_of_ne_nil hne with ⟨x, t, rfl⟩
      have hx : x = 2 ∨ x = 3 := hs x (by simp)
      simp only [mzvWeight, List.sum_cons] at hwt
      rcases hx with rfl | rfl <;> omega
    | 2 =>
      rw [hoffmanWordFinset_two, Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨fun x hx => ?_, by simp [mzvWeight]⟩
        simp only [List.mem_singleton] at hx
        exact Or.inl hx
      · rintro ⟨hs, hwt⟩
        have hne : s ≠ [] := by
          rintro rfl
          simp [mzvWeight] at hwt
        rcases List.exists_cons_of_ne_nil hne with ⟨x, t, rfl⟩
        have hx : x = 2 ∨ x = 3 := hs x (by simp)
        simp only [mzvWeight, List.sum_cons] at hwt
        rcases hx with rfl | rfl
        · have ht0 : t = [] := by
            by_contra htne
            rcases List.exists_cons_of_ne_nil htne with ⟨y, u, rfl⟩
            have hy : y = 2 ∨ y = 3 := hs y (by simp)
            simp only [List.sum_cons] at hwt
            rcases hy with rfl | rfl <;> omega
          subst ht0
          rfl
        · omega
    | m + 3 =>
      rw [hoffmanWordFinset_add_three, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp_rw [ih (m + 1) (by omega), ih m (by omega)]
      constructor
      · rintro (⟨t, ⟨ht, hwt⟩, rfl⟩ | ⟨t, ⟨ht, hwt⟩, rfl⟩)
        · refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hxt
            · exact Or.inl rfl
            · exact ht x hxt
          · change (2 :: t).sum = m + 3
            rw [List.sum_cons]
            change t.sum = m + 1 at hwt
            omega
        · refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hxt
            · exact Or.inr rfl
            · exact ht x hxt
          · change (3 :: t).sum = m + 3
            rw [List.sum_cons]
            change t.sum = m at hwt
            omega
      · rintro ⟨hs, hwt⟩
        have hne : s ≠ [] := by
          rintro rfl
          simp [mzvWeight] at hwt
        rcases List.exists_cons_of_ne_nil hne with ⟨x, t, rfl⟩
        have hx : x = 2 ∨ x = 3 := hs x (by simp)
        have ht : IsHoffmanWord t := fun y hy => hs y (by simp [hy])
        simp only [mzvWeight, List.sum_cons] at hwt
        rcases hx with rfl | rfl
        · left
          refine ⟨t, ⟨ht, ?_⟩, rfl⟩
          change t.sum = m + 1
          omega
        · right
          refine ⟨t, ⟨ht, ?_⟩, rfl⟩
          change t.sum = m
          omega

instance (n : ℕ) : Fintype (HoffmanWord n) :=
  letI : Fintype {s : List ℕ // s ∈ hoffmanWordFinset n} := Finset.fintypeCoeSort _
  Fintype.ofEquiv {s : List ℕ // s ∈ hoffmanWordFinset n}
    (Equiv.subtypeEquivRight (mem_hoffmanWordFinset_iff n))

/-- Zagier's MZV dimension `d_n`: number of Hoffman `{2, 3}`-words of weight `n`. -/
def zagierDim (n : ℕ) : ℕ :=
  Fintype.card (HoffmanWord n)

lemma zagierDim_eq_card (n : ℕ) : zagierDim n = (hoffmanWordFinset n).card := by
  unfold zagierDim
  let e : {s : List ℕ // s ∈ hoffmanWordFinset n} ≃ HoffmanWord n :=
    Equiv.subtypeEquivRight (mem_hoffmanWordFinset_iff n)
  rw [← Fintype.card_congr e]
  exact Fintype.card_coe (hoffmanWordFinset n)

theorem zagierDim_zero : zagierDim 0 = 1 := by
  rw [zagierDim_eq_card, hoffmanWordFinset_zero, Finset.card_singleton]

theorem zagierDim_one : zagierDim 1 = 0 := by
  rw [zagierDim_eq_card, hoffmanWordFinset_one, Finset.card_empty]

theorem zagierDim_two : zagierDim 2 = 1 := by
  rw [zagierDim_eq_card, hoffmanWordFinset_two, Finset.card_singleton]

/-- Padovan recurrence: $d_{n+3} = d_{n+1} + d_n$ for all $n \in \mathbb{N}$. -/
theorem zagierDim_add_three (n : ℕ) :
    zagierDim (n + 3) = zagierDim (n + 1) + zagierDim n := by
  simp only [zagierDim_eq_card, hoffmanWordFinset_add_three]
  have hdisj : Disjoint ((hoffmanWordFinset (n + 1)).image (2 :: ·))
      ((hoffmanWordFinset n).image (3 :: ·)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨t₂, _, h⟩
    simp at h
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]

theorem zagierDim_three : zagierDim 3 = 1 := by
  rw [zagierDim_add_three 0, zagierDim_one, zagierDim_zero]

theorem zagierDim_four : zagierDim 4 = 1 := by
  rw [zagierDim_add_three 1, zagierDim_two, zagierDim_one]

/-- Dimension of $\mathcal{Z}_{\overline{\mathbb{Q}}, n}$ equals `zagierDim n`. -/
theorem mzvSpace_qbar_finrank (hAlg : OAI.HoffmanBasisAlg) (n : ℕ) :
    Module.finrank qbar (mzvSpace qbar n) = zagierDim n := by
  let liftW (w : HoffmanWord n) : AllHoffmanWord := ⟨w.1, w.2.1⟩
  have hlift_inj : Function.Injective liftW := fun _ _ h =>
    Subtype.ext (congrArg (fun x : AllHoffmanWord => x.1) h)
  have hli_ambient : LinearIndependent qbar (fun w : HoffmanWord n => mzv w.1) :=
    hAlg.2.comp liftW hlift_inj
  let v : HoffmanWord n → mzvSpace qbar n := fun w =>
    ⟨mzv w.1, by
      have hm := mzv_mem_mzvSpace qbar (isAdmissible_of_isHoffmanWord w.2.1)
      rwa [w.2.2] at hm⟩
  have hv_li : LinearIndependent qbar v := by
    have hcomp : ((mzvSpace qbar n).subtype ∘ v) = (fun w : HoffmanWord n => mzv w.1) := rfl
    refine LinearIndependent.of_comp (mzvSpace qbar n).subtype ?_
    convert hli_ambient
  have hv_span : ⊤ ≤ Submodule.span qbar (Set.range v) := by
    intro x _
    have hx_mem : (x : ℂ) ∈ Submodule.span qbar (Set.range (fun w : HoffmanWord n => mzv w.1)) := by
      rw [← hAlg.1 n]
      exact x.2
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hx_mem with ⟨c, hc⟩
    have hc' : (c.sum fun w a => a • v w) = x := by
      apply Subtype.ext
      rw [Finsupp.sum, Submodule.coe_sum]
      exact hc
    rw [← hc']
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  let B : Module.Basis (HoffmanWord n) qbar (mzvSpace qbar n) := Module.Basis.mk hv_li hv_span
  rw [Module.finrank_eq_card_basis B]
  rfl

/-- Dimension of $\mathcal{Z}_{\mathbb{Q}, n}$ equals `zagierDim n`. -/
theorem mzvSpace_rat_finrank (hRat : OAI.HoffmanBasisRat) (n : ℕ) :
    Module.finrank ℚ (mzvSpace ℚ n) = zagierDim n := by
  let liftW (w : HoffmanWord n) : AllHoffmanWord := ⟨w.1, w.2.1⟩
  have hlift_inj : Function.Injective liftW := fun _ _ h =>
    Subtype.ext (congrArg (fun x : AllHoffmanWord => x.1) h)
  have hli_ambient : LinearIndependent ℚ (fun w : HoffmanWord n => mzv w.1) :=
    hRat.2.comp liftW hlift_inj
  let v : HoffmanWord n → mzvSpace ℚ n := fun w =>
    ⟨mzv w.1, by
      have hm := mzv_mem_mzvSpace ℚ (isAdmissible_of_isHoffmanWord w.2.1)
      rwa [w.2.2] at hm⟩
  have hv_li : LinearIndependent ℚ v := by
    have hcomp : ((mzvSpace ℚ n).subtype ∘ v) = (fun w : HoffmanWord n => mzv w.1) := rfl
    refine LinearIndependent.of_comp (mzvSpace ℚ n).subtype ?_
    convert hli_ambient
  have hv_span : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    intro x _
    have hx_mem : (x : ℂ) ∈ Submodule.span ℚ (Set.range (fun w : HoffmanWord n => mzv w.1)) := by
      rw [← hRat.1 n]
      exact x.2
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hx_mem with ⟨c, hc⟩
    have hc' : (c.sum fun w a => a • v w) = x := by
      apply Subtype.ext
      rw [Finsupp.sum, Submodule.coe_sum]
      exact hc
    rw [← hc']
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  let B : Module.Basis (HoffmanWord n) ℚ (mzvSpace ℚ n) := Module.Basis.mk hv_li hv_span
  rw [Module.finrank_eq_card_basis B]
  rfl

private lemma plastic_poly_neg_of_le_one {x : ℝ} (hx : x ≤ 1) : x ^ 3 - x - 1 < 0 := by
  rcases le_or_gt x (-1) with hx1 | hx1
  · have hx_neg : x ≤ 0 := by linarith
    have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith
    have hmul : x * (x ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx_neg hx2
    linarith [show x ^ 3 - x = x * (x ^ 2 - 1) by ring]
  · have h1 : 0 ≤ 1 - x := by linarith
    have h2 : 1 - x ≤ 2 := by linarith
    have h3 : -(x ^ 2 + x) ≤ 1 / 4 := by
      have : (x + 1 / 2) ^ 2 ≥ 0 := sq_nonneg _
      linarith
    have hprod : (x - 1) * (x ^ 2 + x) ≤ 1 / 2 := by
      rcases le_or_gt (x ^ 2 + x) 0 with hquad | hquad
      · have : (x - 1) * (x ^ 2 + x) = (1 - x) * (-(x ^ 2 + x)) := by ring
        rw [this]
        calc (1 - x) * (-(x ^ 2 + x)) ≤ 2 * (1 / 4) :=
              mul_le_mul h2 h3 (by linarith) (by norm_num)
          _ = 1 / 2 := by norm_num
      · have : (x - 1) * (x ^ 2 + x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hquad.le
        linarith
    linarith [show x ^ 3 - x - 1 = (x - 1) * (x ^ 2 + x) - 1 by ring]

private lemma plastic_poly_strictMonoOn :
    StrictMonoOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 ≤ y := hy
  have hquad : 0 < y ^ 2 + x * y + x ^ 2 - 1 := by nlinarith
  have hdiff : (y ^ 3 - y - 1) - (x ^ 3 - x - 1) = (y - x) * (y ^ 2 + x * y + x ^ 2 - 1) := by
    ring
  have hpos : 0 < (y ^ 3 - y - 1) - (x ^ 3 - x - 1) := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hxy) hquad
  linarith

lemma exists_unique_plasticNumber :
    ∃! ρ : ℝ, ρ ^ 3 - ρ - 1 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - x - 1
  have hcont : ContinuousOn f (Set.Icc 1 2) := by
    refine Continuous.continuousOn ?_
    fun_prop
  have h1 : f 1 ≤ 0 := by norm_num [f]
  have h2 : 0 ≤ f 2 := by norm_num [f]
  have hivt := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont
  obtain ⟨ρ, _, hρ_root⟩ := hivt ⟨h1, h2⟩
  refine ⟨ρ, hρ_root, fun x hx => ?_⟩
  have hx_gt_one : 1 < x := by
    by_contra hx_le
    push Not at hx_le
    exact (plastic_poly_neg_of_le_one hx_le).ne hx
  have hρ_gt_one : 1 < ρ := by
    by_contra hρ_le
    push Not at hρ_le
    exact (plastic_poly_neg_of_le_one hρ_le).ne hρ_root
  rcases lt_trichotomy x ρ with hlt | heq | hgt
  · exact absurd (plastic_poly_strictMonoOn hx_gt_one.le hρ_gt_one.le hlt)
      (by simp [f, hx, hρ_root])
  · exact heq
  · exact absurd (plastic_poly_strictMonoOn hρ_gt_one.le hx_gt_one.le hgt)
      (by simp [f, hx, hρ_root])

/-- The plastic number $\rho \approx 1.324718$, the unique real root of $x^3 - x - 1 = 0$. -/
def plasticNumber : ℝ :=
  Classical.choose exists_unique_plasticNumber

theorem plasticNumber_spec : plasticNumber ^ 3 - plasticNumber - 1 = 0 :=
  (Classical.choose_spec exists_unique_plasticNumber).1

theorem plasticNumber_unique {x : ℝ} (hx : x ^ 3 - x - 1 = 0) : x = plasticNumber :=
  (Classical.choose_spec exists_unique_plasticNumber).2 x hx

theorem plasticNumber_cube : plasticNumber ^ 3 = plasticNumber + 1 := by
  linarith [plasticNumber_spec]

theorem one_lt_plasticNumber : 1 < plasticNumber := by
  by_contra hle
  push Not at hle
  exact (plastic_poly_neg_of_le_one hle).ne plasticNumber_spec

theorem plasticNumber_pos : 0 < plasticNumber :=
  lt_trans zero_lt_one one_lt_plasticNumber

theorem plasticNumber_lt_two : plasticNumber < 2 := by
  by_contra hge
  push Not at hge
  have hle := plastic_poly_strictMonoOn.monotoneOn
    (by norm_num : (1 : ℝ) ≤ 2) one_lt_plasticNumber.le hge
  have : (2 : ℝ) ^ 3 - 2 - 1 ≤ plasticNumber ^ 3 - plasticNumber - 1 := hle
  linarith [plasticNumber_spec]

private lemma zagierDim_le_plasticNumber_pow (n : ℕ) :
    (zagierDim n : ℝ) ≤ plasticNumber ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [zagierDim_zero, pow_zero]
      norm_num
    | 1 =>
      rw [zagierDim_one, pow_one]
      norm_num
      exact plasticNumber_pos.le
    | 2 =>
      rw [zagierDim_two, Nat.cast_one]
      exact one_le_pow₀ one_lt_plasticNumber.le
    | m + 3 =>
      rw [zagierDim_add_three, Nat.cast_add]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      calc (zagierDim (m + 1) : ℝ) + (zagierDim m : ℝ)
          ≤ plasticNumber ^ (m + 1) + plasticNumber ^ m := add_le_add h1 h0
        _ = plasticNumber ^ m * (plasticNumber + 1) := by ring
        _ = plasticNumber ^ m * plasticNumber ^ 3 := by rw [plasticNumber_cube]
        _ = plasticNumber ^ (m + 3) := by ring

private lemma plasticNumber_pow_le_zagierDim (n : ℕ) (hn : 2 ≤ n) :
    plasticNumber ^ (-4 : ℝ) * plasticNumber ^ n ≤ (zagierDim n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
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

/-- Exact plastic-number growth rate: `zagierDim n ^ (1 / n) → plasticNumber` as `n → ∞`. -/
theorem zagierDim_tendsto_plasticNumber :
    Tendsto (fun n : ℕ => (zagierDim n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds plasticNumber) := by
  let c : ℝ := plasticNumber ^ (-4 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos plasticNumber_pos _
  have hinv_tendsto : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlower_tendsto : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ)) * plasticNumber) atTop
      (nhds (1 * plasticNumber)) := by
    have hpow : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (nhds (c ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hc_pos.ne').tendsto.comp hinv_tendsto
    rw [Real.rpow_zero] at hpow
    exact hpow.mul_const plasticNumber
  rw [one_mul] at hlower_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hbound := plasticNumber_pow_le_zagierDim n hn
    have hmul_nonneg : 0 ≤ c * plasticNumber ^ n :=
      mul_nonneg hc_pos.le (pow_nonneg plasticNumber_pos.le n)
    have hrpow_le := Real.rpow_le_rpow hmul_nonneg hbound (by positivity : 0 ≤ 1 / (n : ℝ))
    have hLHS : (c * plasticNumber ^ n) ^ (1 / (n : ℝ)) =
        c ^ (1 / (n : ℝ)) * plasticNumber := by
      rw [Real.mul_rpow hc_pos.le (pow_nonneg plasticNumber_pos.le n)]
      congr 1
      rw [← Real.rpow_natCast plasticNumber n, ← Real.rpow_mul plasticNumber_pos.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rwa [hLHS] at hrpow_le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hbound := zagierDim_le_plasticNumber_pow n
    have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _) hbound (by positivity : 0 ≤ 1 / (n : ℝ))
    have hRHS : (plasticNumber ^ n) ^ (1 / (n : ℝ)) = plasticNumber := by
      rw [← Real.rpow_natCast plasticNumber n, ← Real.rpow_mul plasticNumber_pos.le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rwa [hRHS] at hrpow_le

end PlasticNumberGrowth

end TensorConsequences.MZVTranscendence
