module

public import PolyCombinerRSMCA.Basic
public import PolyCombinerRSMCA.RationalRigidity
public import PolyCombinerRSMCA.TrivariateInterpolation

@[expose] public section

set_option autoImplicit false

namespace PolyCombinerRSMCA

open Polynomial Finset BigOperators

section TheoremB

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma pow_add_one_le_succ_pow (M t : ℕ) (hM : 1 ≤ M) :
    M ^ (t + 1) + 1 ≤ (M + 1) ^ (t + 1) := by
  have h1 : M ^ t ≤ (M + 1) ^ t := Nat.pow_le_pow_left (Nat.le_succ M) t
  have h2 : 1 ≤ M ^ t := Nat.one_le_pow t M (by omega)
  calc
    M ^ (t + 1) + 1 ≤ M ^ (t + 1) + M ^ t := Nat.add_le_add_left h2 _
    _ = (M + 1) * M ^ t := by rw [pow_succ']; ring
    _ ≤ (M + 1) * (M + 1) ^ t := Nat.mul_le_mul_left (M + 1) h1
    _ = (M + 1) ^ (t + 1) := by rw [pow_succ']

/-- **Theorem B (Full Unique-Decoding Regime, Exact Cardinality Bound)**:
Combining trivariate interpolation (Steps 1–4) with rational rigidity (Step 5),
if `¬ HasMCA D k t (A - t) f g`, then
`(badCombiners D d t A f g).card ≤ q ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1)`. -/
theorem theorem_B_unique_decoding_card
    (D : Finset F) (k t d A M : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hM : 1 ≤ M) (hd : d = k + t - 1)
    (f g : F → F)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t < A)
    (hdeg : d + t * M + 1 ≤ A)
    (hdim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2)
    (hno : ¬ HasMCA D k t (A - t) f g) :
    (badCombiners D d t A f g).card ≤
      (Fintype.card F) ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1) := by
  have hdegB : t * (M + 1) + 1 ≤ A := by
    have htd : t ≤ d := by omega
    have hmul : t * (M + 1) = t + t * M := by ring
    omega
  rcases persistent_set_split D d t A M f g hdeg hdegB hAn hdim with h4a | h4b
  · calc
      (badCombiners D d t A f g).card
          ≤ D.card.choose (t + 1) * (M + 1) ^ (t + 1) := h4a
      _ = (M + 1) ^ (t + 1) * D.card.choose (t + 1) := mul_comm _ _
      _ ≤ (Fintype.card F) ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1) := Nat.le_add_left _ _
  · rcases h4b with ⟨S_pers, B_bad, B_good, h, _, hS_ge, hcover, hB_bad_card, hB_good_sub, hgood⟩
    have hB_good_card :
        B_good.card ≤ max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) := by
      apply rational_rigidity_card_bound D k t d A hk ht hd f g B_good h
      · intro P hP
        exact (mem_badCombiners.mp (hB_good_sub hP)).1
      · intro P hP
        exact ⟨(hgood P hP).1, (hgood P hP).2.1⟩
      · intro P₁ hP₁ P₂ hP₂ P₃ hP₃
        have h1 := (hgood P₁ hP₁).2.2
        have h2 := (hgood P₂ hP₂).2.2
        have h3 := (hgood P₃ hP₃).2.2
        have hinter := card_inter_three_add_two_mul
          (Finset.inter_subset_left (s₁ := S_pers) (s₂ := agreeSet D (comb f g P₁) (h P₁)))
          (Finset.inter_subset_left (s₁ := S_pers) (s₂ := agreeSet D (comb f g P₂) (h P₂)))
          (Finset.inter_subset_left (s₁ := S_pers) (s₂ := agreeSet D (comb f g P₃) (h P₃)))
        have hsub_inter :
            (S_pers ∩ agreeSet D (comb f g P₁) (h P₁)) ∩
            (S_pers ∩ agreeSet D (comb f g P₂) (h P₂)) ∩
            (S_pers ∩ agreeSet D (comb f g P₃) (h P₃)) ⊆
            agreeSet D (comb f g P₁) (h P₁) ∩
            agreeSet D (comb f g P₂) (h P₂) ∩
            agreeSet D (comb f g P₃) (h P₃) := by
          intro x hx
          simp only [Finset.mem_inter] at hx ⊢
          exact ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩
        have hle := Finset.card_le_card hsub_inter
        omega
      · exact hno
    have hmax_le :
        max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) ≤
          (Fintype.card F) ^ t + D.card.choose (t + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hpow := pow_add_one_le_succ_pow M t hM
    calc
      (badCombiners D d t A f g).card
          ≤ (B_bad ∪ B_good).card := Finset.card_le_card hcover
      _ ≤ B_bad.card + B_good.card := Finset.card_union_le B_bad B_good
      _ ≤ D.card.choose (t + 1) * M ^ (t + 1) +
            ((Fintype.card F) ^ t + D.card.choose (t + 1)) :=
          Nat.add_le_add hB_bad_card (le_trans hB_good_card hmax_le)
      _ = (Fintype.card F) ^ t + (M ^ (t + 1) + 1) * D.card.choose (t + 1) := by ring
      _ ≤ (Fintype.card F) ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1) := by
          apply Nat.add_le_add_left
          exact Nat.mul_le_mul_right _ hpow

/-- **Theorem B (Full Unique-Decoding Regime, Exact `1/q` Probability Form)**:
`Pr_{P ← F_q[X]_{≤ t}}[P ∈ badCombiners] ≤ 1/q + ((M + 1)^{t+1} / (t + 1)!) * (n / q)^{t+1}`. -/
theorem theorem_B_unique_decoding_prob
    (D : Finset F) (k t d A M : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hM : 1 ≤ M) (hd : d = k + t - 1)
    (f g : F → F)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t < A)
    (hdeg : d + t * M + 1 ≤ A)
    (hdim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2)
    (hno : ¬ HasMCA D k t (A - t) f g) :
    ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) ≤
      1 / (Fintype.card F : ℝ) +
        (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq_r : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hq_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (t + 1) := pow_pos hq_r (t + 1)
  have hcard := theorem_B_unique_decoding_card D k t d A M hk ht hM hd f g hAn hA_gap hdeg hdim hno
  have hcard_r : ((badCombiners D d t A f g).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ) := by
    exact_mod_cast hcard
  have hch := choose_mul_pow_div_le D.card (t + 1) (M + 1) (Fintype.card F) hq_pos
  have hMcast : ((M + 1 : ℕ) : ℝ) = (M + 1 : ℝ) := by push_cast; rfl
  rw [hMcast] at hch
  calc
    ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1)
        ≤ ((Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ)) /
            (Fintype.card F : ℝ) ^ (t + 1) :=
          div_le_div_of_nonneg_right hcard_r hpow_pos.le
    _ = (Fintype.card F : ℝ) ^ t / (Fintype.card F : ℝ) ^ (t + 1) +
          ((D.card.choose (t + 1) : ℝ) * (M + 1 : ℝ) ^ (t + 1)) /
            (Fintype.card F : ℝ) ^ (t + 1) := by ring
    _ = 1 / (Fintype.card F : ℝ) +
          ((D.card.choose (t + 1) : ℝ) * (M + 1 : ℝ) ^ (t + 1)) /
            (Fintype.card F : ℝ) ^ (t + 1) := by
          rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero t hq_r.ne')]
    _ ≤ 1 / (Fintype.card F : ℝ) +
          (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
            ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) :=
          add_le_add le_rfl hch

/-- **Theorem B (`η`-Gap Form)**:
Explicit unique-decoding gap corollary matching the paper's statement:
for any `η > 0`, `M = Nat.ceil (1 / η)` (with `1 ≤ M`),
if `((n + d) / 2) + η * n ≤ A`, `t * (M + 1) / η < n`, `d + 5 * t < A`, `A ≤ n`,
and `¬ HasMCA D k t (A - t) f g`, then
`Pr[badCombiners] ≤ 1/q + ((M + 1)^{t+1} / (t + 1)!) * (n / q)^{t+1}`. -/
theorem theorem_B_eta_form
    (D : Finset F) (k t d A : ℕ) (η : ℝ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (hη : 0 < η)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t < A)
    (hA_eta : ((D.card : ℝ) + (d : ℝ)) / 2 + η * (D.card : ℝ) ≤ (A : ℝ))
    (hn_large : ((t : ℝ) * ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ)) / η < (D.card : ℝ))
    (f g : F → F)
    (hno : ¬ HasMCA D k t (A - t) f g) :
    ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) ≤
      1 / (Fintype.card F : ℝ) +
        (((Nat.ceil (1 / η) + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) := by
  set M : ℕ := Nat.ceil (1 / η)
  have h1_div_pos : (0 : ℝ) < 1 / η := div_pos zero_lt_one hη
  have hM_ge_real : 1 / η ≤ (M : ℝ) := Nat.le_ceil (1 / η)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr h1_div_pos
  have hM_ge1 : 1 ≤ M := hM_pos
  have hηM : 1 ≤ η * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM_ge_real hη.le
    rwa [mul_one_div_cancel hη.ne'] at this
  have hηM1 : 1 < η * ((M : ℝ) + 1) := by nlinarith
  have htM_lt_ηn : (t : ℝ) * ((M : ℝ) + 1) < η * (D.card : ℝ) := by
    have h1 : ((t : ℝ) * ((M : ℝ) + 1)) / η < (D.card : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hn_large
    have h2 := (div_lt_iff₀ hη).mp h1
    linarith
  have hn_pos : (0 : ℝ) < (D.card : ℝ) := by
    have h0 : (0 : ℝ) < (t : ℝ) * ((M : ℝ) + 1) := by positivity
    nlinarith
  have hd_le_n : (d : ℝ) ≤ (D.card : ℝ) := by
    have : d < A := by omega
    have : d ≤ D.card := by omega
    exact_mod_cast this
  have hdeg_r : (d : ℝ) + (t : ℝ) * (M : ℝ) + 1 < (A : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have hdeg : d + t * M + 1 ≤ A := by
    have : ((d + t * M + 1 : ℕ) : ℝ) < (A : ℝ) := by
      push_cast
      exact hdeg_r
    have hlt : d + t * M + 1 < A := by exact_mod_cast this
    omega
  have hd_le_A : d ≤ A := by omega
  have hdim_r : (D.card : ℝ) * ((M : ℝ) + 2) + (t : ℝ) * ((M : ℝ) + 1) ^ 2 <
      ((M : ℝ) + 1) * ((A : ℝ) - (d : ℝ)) + ((M : ℝ) + 2) * (A : ℝ) := by
    have h2A : (D.card : ℝ) + (d : ℝ) + 2 * η * (D.card : ℝ) ≤ 2 * (A : ℝ) := by linarith
    have hA_nonneg : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hstep1 : ((M : ℝ) + 1) * (2 * (A : ℝ) - (d : ℝ) - (D.card : ℝ)) ≥
        ((M : ℝ) + 1) * (2 * η * (D.card : ℝ)) := by
      have : 2 * η * (D.card : ℝ) ≤ 2 * (A : ℝ) - (d : ℝ) - (D.card : ℝ) := by linarith
      nlinarith
    have hstep2 : (t : ℝ) * ((M : ℝ) + 1) ^ 2 < ((M : ℝ) + 1) * (η * (D.card : ℝ)) := by
      nlinarith
    have hstep3 : (D.card : ℝ) < ((M : ℝ) + 1) * (η * (D.card : ℝ)) := by
      nlinarith
    nlinarith
  have hdim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2 := by
    have hdim_nat : D.card * (M + 2) + t * (M + 1) ^ 2 < (M + 1) * (A - d) + (M + 2) * A := by
      have hcast : ((D.card * (M + 2) + t * (M + 1) ^ 2 : ℕ) : ℝ) <
          (((M + 1) * (A - d) + (M + 2) * A : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hd_le_A]
        exact hdim_r
      exact_mod_cast hcast
    omega
  exact theorem_B_unique_decoding_prob D k t d A M hk ht hM_ge1 hd f g hAn hA_gap hdeg hdim hno

end TheoremB

section MultiWordAndEqualDegree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Multi-word polynomial combination `f₀(x) + ∑_{i=1}^m P_i(x) * g_i(x)`. -/
def multiComb {m : ℕ} (f₀ : F → F) (g : Fin m → F → F) (P : Fin m → Polynomial F) : F → F :=
  fun x => f₀ x + ∑ i : Fin m, (P i).eval x * g i x

/-- Joint Mutual Correlated Agreement for `(f₀, g₁, ..., g_m)` with `RS[D, k+t] × RS[D, k]^m`. -/
def HasMultiMCA {m : ℕ} (D : Finset F) (k t B : ℕ) (f₀ : F → F) (g : Fin m → F → F) : Prop :=
  ∃ (p : Polynomial F) (r : Fin m → Polynomial F),
    p.natDegree ≤ k + t - 1 ∧
    (∀ i : Fin m, (r i).natDegree ≤ k - 1) ∧
    B ≤ (D.filter (fun x => f₀ x = p.eval x ∧ ∀ i : Fin m, g i x = (r i).eval x)).card

/-- Bad combiner tuples `(P₁, ..., P_m) ∈ (polyLe t)^m` for multi-word combining. -/
noncomputable def multiBadCombiners {m : ℕ} (D : Finset F) (d t A : ℕ)
    (f₀ : F → F) (g : Fin m → F → F) : Finset (Fin m → Polynomial F) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin m => polyLe (F := F) t)).filter (fun P =>
    ∃ h ∈ polyLe (F := F) d, A ≤ (agreeSet D (multiComb f₀ g P) h).card)

lemma mem_multiBadCombiners {m : ℕ} {D : Finset F} {d t A : ℕ}
    {f₀ : F → F} {g : Fin m → F → F} {P : Fin m → Polynomial F} :
    P ∈ multiBadCombiners D d t A f₀ g ↔
      (∀ i : Fin m, P i ∈ polyLe (F := F) t) ∧
      ∃ h ∈ polyLe (F := F) d, A ≤ (agreeSet D (multiComb f₀ g P) h).card := by
  classical
  simp [multiBadCombiners, Fintype.mem_piFinset]

omit [Fintype F] in
/-- Unique decoding helper: if `D.card + r_deg < 2 * B`, at most one polynomial of degree `≤ r_deg`
agrees with `u` on at least `B` points of `D`. -/
lemma unique_closest_poly {D : Finset F} {u : F → F} {r_deg B : ℕ}
    (hB : D.card + r_deg < 2 * B)
    {r₁ r₂ : Polynomial F} (h₁ : r₁.natDegree ≤ r_deg) (h₂ : r₂.natDegree ≤ r_deg)
    (ha₁ : B ≤ (agreeSet D u r₁).card) (ha₂ : B ≤ (agreeSet D u r₂).card) :
    r₁ = r₂ := by
  have hu := Finset.card_union_add_card_inter (agreeSet D u r₁) (agreeSet D u r₂)
  have hsub : (agreeSet D u r₁ ∪ agreeSet D u r₂).card ≤ D.card :=
    Finset.card_le_card (Finset.union_subset (agreeSet_subset _ _ _) (agreeSet_subset _ _ _))
  have hinter : r_deg < (agreeSet D u r₁ ∩ agreeSet D u r₂).card := by omega
  apply eq_of_eval_eq_on_finset h₁ h₂ hinter
  intro x hx
  rw [Finset.mem_inter, mem_agreeSet, mem_agreeSet] at hx
  rw [← hx.1.2, ← hx.2.2]

/-- **Theorem D (Multi-Word Independent Degree-`t` Combiners, Cardinality Form)**:
For `m` independent degree-`≤ t` combiners `P₁, ..., P_m`, if `(f₀, g₁, ..., g_m)` has no joint
MCA of size `A - m * t`, then
`(multiBadCombiners D d t A f₀ g).card * q^(t+1) ≤ m * (q^(t+1))^m * (q^t + (M+1)^(t+1) * n.choose (t+1))`. -/
theorem theorem_D_multi_word_card :
    ∀ (m : ℕ) (D : Finset F) (k t d A M : ℕ),
      1 ≤ k → 1 ≤ t → 1 ≤ M → d = k + t - 1 →
      A ≤ D.card →
      d + 5 * t + m * t < A →
      d + t * M + 1 + m * t ≤ A →
      D.card * (M + 2) <
        (M + 1) * (A - m * t - d) + (M + 2) * (A - m * t) - t * (M + 1) ^ 2 →
      D.card + (k - 1) < 2 * (A - m * t) →
      ∀ (f₀ : F → F) (g : Fin m → F → F),
        ¬ HasMultiMCA D k t (A - m * t) f₀ g →
        (multiBadCombiners D d t A f₀ g).card * (Fintype.card F) ^ (t + 1) ≤
          m * ((Fintype.card F) ^ (t + 1)) ^ m *
            ((Fintype.card F) ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1)) := by
  intro m
  induction m with
  | zero =>
    intro D k t d A M _ _ _ hd _ _ _ _ _ f₀ g hno
    have hempty : multiBadCombiners D d t A f₀ g = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      rw [mem_multiBadCombiners] at hP
      rcases hP.2 with ⟨h, hh_mem, hagree⟩
      apply hno
      refine ⟨h, Fin.elim0, ?_, fun i => Fin.elim0 i, ?_⟩
      · have := mem_polyLe.mp hh_mem; omega
      · simp only [Nat.zero_mul, Nat.sub_zero]
        have hEq : D.filter (fun x => f₀ x = h.eval x ∧ ∀ i : Fin 0, g i x = (Fin.elim0 i : Polynomial F).eval x) =
            agreeSet D (multiComb f₀ g P) h := by
          ext x
          simp [agreeSet, multiComb]
        rw [hEq]
        exact hagree
    simp [hempty]
  | succ m ih =>
    intro D k t d A M hk ht hM hd hAn hA_gap hdeg hdim huniq f₀ g hno
    classical
    set q : ℕ := Fintype.card F
    set E : ℕ := q ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1)
    let g_init : Fin m → F → F := fun i => g i.castSucc
    let g_last : F → F := g (Fin.last m)
    -- Helper: `multiComb f₀ g P = comb (multiComb f₀ g_init (Fin.init P)) g_last (P (Fin.last m))`.
    have hcomb_split : ∀ (P : Fin (m + 1) → Polynomial F),
        multiComb f₀ g P = comb (multiComb f₀ g_init (Fin.init P)) g_last (P (Fin.last m)) := by
      intro P
      funext x
      simp only [multiComb, comb, g_init, g_last, Fin.init, Fin.sum_univ_castSucc]
      ring
    -- Partition `multiBadCombiners` by `P_init := Fin.init P`.
    let InitAll : Finset (Fin m → Polynomial F) :=
      Fintype.piFinset (fun _ : Fin m => polyLe (F := F) t)
    let goodInit : Finset (Fin m → Polynomial F) :=
      InitAll.filter (fun P_init => HasMCA D k t (A - t) (multiComb f₀ g_init P_init) g_last)
    let badInit : Finset (Fin m → Polynomial F) := InitAll \ goodInit
    let fiber : (Fin m → Polynomial F) → Finset (Polynomial F) := fun P_init =>
      (polyLe (F := F) t).filter (fun P_last =>
        Fin.snoc P_init P_last ∈ multiBadCombiners D d t A f₀ g)
    -- Bijection between `multiBadCombiners` and `InitAll.sigma fiber`.
    have hcard_sigma : (multiBadCombiners D d t A f₀ g).card =
        ∑ P_init ∈ InitAll, (fiber P_init).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun P _ => ⟨Fin.init P, P (Fin.last m)⟩)
      · intro P hP
        rw [Finset.mem_sigma]
        have hP' := mem_multiBadCombiners.mp hP
        refine ⟨Fintype.mem_piFinset.mpr (fun i => hP'.1 i.castSucc), ?_⟩
        rw [Finset.mem_filter]
        refine ⟨hP'.1 (Fin.last m), ?_⟩
        rwa [Fin.snoc_init_self]
      · intro P₁ _ P₂ _ heq
        have h1 : Fin.init P₁ = Fin.init P₂ := congr_arg Sigma.fst heq
        have h2 : P₁ (Fin.last m) = P₂ (Fin.last m) := congr_arg Sigma.snd heq
        rw [← Fin.snoc_init_self P₁, ← Fin.snoc_init_self P₂, h1, h2]
      · intro s hs
        rw [Finset.mem_sigma, Finset.mem_filter] at hs
        refine ⟨Fin.snoc s.1 s.2, hs.2.2, ?_⟩
        exact Sigma.ext (by simp) (by simp)
    -- Split sum into `badInit` and `goodInit`.
    have hsum_split : ∑ P_init ∈ InitAll, (fiber P_init).card =
        (∑ P_init ∈ badInit, (fiber P_init).card) +
        (∑ P_init ∈ goodInit, (fiber P_init).card) := by
      have hdisj : Disjoint badInit goodInit := Finset.sdiff_disjoint
      have hunion : badInit ∪ goodInit = InitAll :=
        Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
      rw [← hunion, Finset.sum_union hdisj]
    -- Bound on `badInit`: each fiber has size `≤ E` by Theorem B!
    have hbad_fiber : ∀ P_init ∈ badInit, (fiber P_init).card ≤ E := by
      intro P_init hP_init
      have hno_mca : ¬ HasMCA D k t (A - t) (multiComb f₀ g_init P_init) g_last := by
        intro hmca
        have hmem_all : P_init ∈ InitAll := (Finset.mem_sdiff.mp hP_init).1
        exact (Finset.mem_sdiff.mp hP_init).2 (Finset.mem_filter.mpr ⟨hmem_all, hmca⟩)
      have hsub : fiber P_init ⊆ badCombiners D d t A (multiComb f₀ g_init P_init) g_last := by
        intro P_last hPl
        rw [Finset.mem_filter] at hPl
        have hmb := mem_multiBadCombiners.mp hPl.2
        rw [mem_badCombiners]
        refine ⟨hPl.1, ?_⟩
        rcases hmb.2 with ⟨h, hh, hag⟩
        refine ⟨h, hh, ?_⟩
        have hcs := hcomb_split (Fin.snoc P_init P_last)
        simp only [Fin.init_snoc, Fin.snoc_last] at hcs
        rwa [← hcs]
      have hB_gap : d + 5 * t < A := by omega
      have hB_deg : d + t * M + 1 ≤ A := by omega
      have hB_dim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2 := by
        have h1 : A - (m + 1) * t - d ≤ A - d := by omega
        have h2 : A - (m + 1) * t ≤ A := by omega
        have h3 : (M + 1) * (A - (m + 1) * t - d) ≤ (M + 1) * (A - d) :=
          Nat.mul_le_mul_left _ h1
        have h4 : (M + 2) * (A - (m + 1) * t) ≤ (M + 2) * A :=
          Nat.mul_le_mul_left _ h2
        omega
      exact le_trans (Finset.card_le_card hsub)
        (theorem_B_unique_decoding_card D k t d A M hk ht hM hd
          (multiComb f₀ g_init P_init) g_last hAn hB_gap hB_deg hB_dim hno_mca)
    have hbad_sum : ∑ P_init ∈ badInit, (fiber P_init).card ≤ (q ^ (t + 1)) ^ m * E := by
      calc
        ∑ P_init ∈ badInit, (fiber P_init).card ≤ ∑ _P_init ∈ badInit, E :=
          Finset.sum_le_sum hbad_fiber
        _ = badInit.card * E := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ InitAll.card * E := Nat.mul_le_mul_right E (Finset.card_le_card Finset.sdiff_subset)
        _ = (q ^ (t + 1)) ^ m * E := by
          simp only [InitAll, Fintype.card_piFinset, card_polyLe, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, q]
    -- Bound on `goodInit`: every fiber has size `≤ q ^ (t + 1)`, and `goodInit.card * q^(t+1) ≤ m * (q^(t+1))^m * E`.
    have hgood_bound : goodInit.card * q ^ (t + 1) ≤ m * (q ^ (t + 1)) ^ m * E := by
      by_cases hge : goodInit = ∅
      · simp [hge]
      · obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr hge
        have hP₀_mca : HasMCA D k t (A - t) (multiComb f₀ g_init P₀) g_last :=
          (Finset.mem_filter.mp hP₀).2
        rcases hP₀_mca with ⟨_, r_last, _, hr_deg, hr_card⟩
        set S : Finset F := agreeSet D g_last r_last
        have hS_sub : S ⊆ D := agreeSet_subset D g_last r_last
        have hS_ge : A - t ≤ S.card := by
          refine le_trans hr_card (Finset.card_le_card ?_)
          intro x hx
          rw [Finset.mem_filter] at hx
          exact mem_agreeSet.mpr ⟨hx.1, hx.2.2⟩
        -- Every `P_init ∈ goodInit` lies in `multiBadCombiners S d t (A - t) f₀ g_init`.
        have hgood_sub : goodInit ⊆ multiBadCombiners S d t (A - t) f₀ g_init := by
          intro P_init hP_init
          rw [Finset.mem_filter] at hP_init
          rcases hP_init.2 with ⟨p_u, r_u, hp_deg, hru_deg, hu_card⟩
          have hru_ag : A - t ≤ (agreeSet D g_last r_u).card := by
            refine le_trans hu_card (Finset.card_le_card ?_)
            intro x hx
            rw [Finset.mem_filter] at hx
            exact mem_agreeSet.mpr ⟨hx.1, hx.2.2⟩
          have huniq_step : D.card + (k - 1) < 2 * (A - t) := by
            have : A - (m + 1) * t ≤ A - t := by
              have : t ≤ (m + 1) * t := by nlinarith
              omega
            omega
          have hr_eq : r_u = r_last :=
            unique_closest_poly huniq_step hru_deg hr_deg hru_ag hS_ge
          rw [mem_multiBadCombiners]
          refine ⟨fun i => (Fintype.mem_piFinset.mp hP_init.1) i, p_u,
            mem_polyLe.mpr (by omega), ?_⟩
          refine le_trans hu_card (Finset.card_le_card ?_)
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [mem_agreeSet]
          refine ⟨mem_agreeSet.mpr ⟨hx.1, ?_⟩, hx.2.1⟩
          rw [← hr_eq]
          exact hx.2.2
        -- `¬ HasMultiMCA S k t ((A - t) - m * t) f₀ g_init`.
        have hno_S : ¬ HasMultiMCA S k t ((A - t) - m * t) f₀ g_init := by
          intro ⟨p, r_init, hp_deg, hr_init_deg, hS_card⟩
          apply hno
          refine ⟨p, Fin.snoc r_init r_last, hp_deg, ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [Fin.snoc_last] using hr_deg
            · intro j; simpa [Fin.snoc_castSucc] using hr_init_deg j
          · have hsub_A : A - (m + 1) * t = A - t - m * t := by
              have : (m + 1) * t = t + m * t := by ring
              omega
            rw [hsub_A]
            refine le_trans hS_card (Finset.card_le_card ?_)
            intro x hx
            rw [Finset.mem_filter] at hx ⊢
            have hxS := mem_agreeSet.mp hx.1
            refine ⟨hxS.1, hx.2.1, ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [Fin.snoc_last, g_last] using hxS.2
            · intro j; simpa [Fin.snoc_castSucc, g_init] using hx.2.2 j
        -- Apply IH on `(S, A - t, f₀, g_init)`.
        have hsub_A : A - t - m * t = A - (m + 1) * t := by
          have : (m + 1) * t = t + m * t := by ring
          omega
        have hS_card_le : S.card ≤ D.card := Finset.card_le_card hS_sub
        have hIH := ih S k t d (A - t) M hk ht hM hd hS_ge
          (by omega)
          (by omega)
          (by
            rw [hsub_A]
            exact lt_of_le_of_lt (Nat.mul_le_mul_right (M + 2) hS_card_le) hdim)
          (by rw [hsub_A]; omega)
          f₀ g_init hno_S
        have hES_le : q ^ t + (M + 1) ^ (t + 1) * S.card.choose (t + 1) ≤ E := by
          apply Nat.add_le_add_left
          exact Nat.mul_le_mul_left _ (Nat.choose_le_choose (t + 1) hS_card_le)
        calc
          goodInit.card * q ^ (t + 1)
              ≤ (multiBadCombiners S d t (A - t) f₀ g_init).card * q ^ (t + 1) :=
                Nat.mul_le_mul_right _ (Finset.card_le_card hgood_sub)
          _ ≤ m * (q ^ (t + 1)) ^ m * (q ^ t + (M + 1) ^ (t + 1) * S.card.choose (t + 1)) := hIH
          _ ≤ m * (q ^ (t + 1)) ^ m * E := Nat.mul_le_mul_left _ hES_le
    have hgood_sum : ∑ P_init ∈ goodInit, (fiber P_init).card ≤ m * (q ^ (t + 1)) ^ m * E := by
      calc
        ∑ P_init ∈ goodInit, (fiber P_init).card
            ≤ ∑ _P_init ∈ goodInit, q ^ (t + 1) := by
              apply Finset.sum_le_sum
              intro P_init _
              calc
                (fiber P_init).card ≤ (polyLe (F := F) t).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
                _ = q ^ (t + 1) := card_polyLe t
        _ = goodInit.card * q ^ (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ m * (q ^ (t + 1)) ^ m * E := hgood_bound
    have htot : (multiBadCombiners D d t A f₀ g).card ≤ (m + 1) * (q ^ (t + 1)) ^ m * E := by
      rw [hcard_sigma, hsum_split]
      calc
        (∑ P_init ∈ badInit, (fiber P_init).card) + (∑ P_init ∈ goodInit, (fiber P_init).card)
            ≤ (q ^ (t + 1)) ^ m * E + m * (q ^ (t + 1)) ^ m * E :=
              Nat.add_le_add hbad_sum hgood_sum
        _ = (m + 1) * (q ^ (t + 1)) ^ m * E := by ring
    calc
      (multiBadCombiners D d t A f₀ g).card * q ^ (t + 1)
          ≤ ((m + 1) * (q ^ (t + 1)) ^ m * E) * q ^ (t + 1) :=
            Nat.mul_le_mul_right _ htot
      _ = (m + 1) * (q ^ (t + 1)) ^ (m + 1) * E := by rw [pow_succ]; ring

/-- **Theorem D (Multi-Word Independent Degree-`t` Combiners, Probability Form)**:
`Pr[multiBadCombiners] ≤ m * (1/q + ((M + 1)^{t+1} / (t + 1)!) * (n / q)^{t+1})`. -/
theorem theorem_D_multi_word_prob
    (m : ℕ) (D : Finset F) (k t d A M : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hM : 1 ≤ M) (hd : d = k + t - 1)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t + m * t < A)
    (hdeg : d + t * M + 1 + m * t ≤ A)
    (hdim : D.card * (M + 2) <
      (M + 1) * (A - m * t - d) + (M + 2) * (A - m * t) - t * (M + 1) ^ 2)
    (huniq : D.card + (k - 1) < 2 * (A - m * t))
    (f₀ : F → F) (g : Fin m → F → F)
    (hno : ¬ HasMultiMCA D k t (A - m * t) f₀ g) :
    ((multiBadCombiners D d t A f₀ g).card : ℝ) / ((Fintype.card F : ℝ) ^ (t + 1)) ^ m ≤
      (m : ℝ) * (1 / (Fintype.card F : ℝ) +
        (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1)) := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq_r : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hq_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (t + 1) := pow_pos hq_r (t + 1)
  have hpowm_pos : (0 : ℝ) < ((Fintype.card F : ℝ) ^ (t + 1)) ^ m := pow_pos hpow_pos m
  have hcard := theorem_D_multi_word_card m D k t d A M hk ht hM hd hAn hA_gap hdeg hdim huniq f₀ g hno
  have hcard_r : ((multiBadCombiners D d t A f₀ g).card : ℝ) * (Fintype.card F : ℝ) ^ (t + 1) ≤
      (m : ℝ) * ((Fintype.card F : ℝ) ^ (t + 1)) ^ m *
        ((Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ)) := by
    exact_mod_cast hcard
  have hch := choose_mul_pow_div_le D.card (t + 1) (M + 1) (Fintype.card F) hq_pos
  have hMcast : ((M + 1 : ℕ) : ℝ) = (M + 1 : ℝ) := by push_cast; rfl
  rw [hMcast] at hch
  have hE_div :
      ((Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ)) /
        (Fintype.card F : ℝ) ^ (t + 1) ≤
      1 / (Fintype.card F : ℝ) +
        (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) := by
    calc
      ((Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ)) /
          (Fintype.card F : ℝ) ^ (t + 1)
          = (Fintype.card F : ℝ) ^ t / (Fintype.card F : ℝ) ^ (t + 1) +
            ((D.card.choose (t + 1) : ℝ) * (M + 1 : ℝ) ^ (t + 1)) /
              (Fintype.card F : ℝ) ^ (t + 1) := by ring
      _ = 1 / (Fintype.card F : ℝ) +
            ((D.card.choose (t + 1) : ℝ) * (M + 1 : ℝ) ^ (t + 1)) /
              (Fintype.card F : ℝ) ^ (t + 1) := by
            rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero t hq_r.ne')]
      _ ≤ 1 / (Fintype.card F : ℝ) +
            (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
              ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) :=
            add_le_add le_rfl hch
  have hdiv : ((multiBadCombiners D d t A f₀ g).card : ℝ) / ((Fintype.card F : ℝ) ^ (t + 1)) ^ m ≤
      (m : ℝ) * (((Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ)) /
        (Fintype.card F : ℝ) ^ (t + 1)) := by
    rw [div_le_iff₀ hpowm_pos]
    have hmul : ((multiBadCombiners D d t A f₀ g).card : ℝ) ≤
        (m : ℝ) * ((Fintype.card F : ℝ) ^ (t + 1)) ^ m *
          (((Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ)) /
            (Fintype.card F : ℝ) ^ (t + 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hpow_pos]
      exact hcard_r
    linarith
  exact le_trans hdiv (mul_le_mul_of_nonneg_left hE_div (Nat.cast_nonneg m))

/-- Homogeneous equal-degree Mutual Correlated Agreement for `(g₁, ..., g_m)` with `RS[D, k]^m`. -/
def HasHomogMultiMCA {m : ℕ} (D : Finset F) (k B : ℕ) (g : Fin m → F → F) : Prop :=
  ∃ (r : Fin m → Polynomial F),
    (∀ i : Fin m, (r i).natDegree ≤ k - 1) ∧
    B ≤ (D.filter (fun x => ∀ i : Fin m, g i x = (r i).eval x)).card

/-- **Corollary (Homogeneous Equal-Degree Multi-Word Combiner `∑_{i=1}^m P_i g_i`)**:
Specializing Theorem D to `f₀ ≡ 0` yields the equal-degree multi-word combiner testing
`(g₁, ..., g_m)` against `RS[D, k]^m` with agreement loss `m * t` and failure probability
`≤ m * (1/q + ((M + 1)^{t+1} / (t + 1)!) * (n / q)^{t+1})`. -/
theorem theorem_D_homogeneous_equal_degree_prob
    (m : ℕ) (D : Finset F) (k t d A M : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hM : 1 ≤ M) (hd : d = k + t - 1)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t + m * t < A)
    (hdeg : d + t * M + 1 + m * t ≤ A)
    (hdim : D.card * (M + 2) <
      (M + 1) * (A - m * t - d) + (M + 2) * (A - m * t) - t * (M + 1) ^ 2)
    (huniq : D.card + (k - 1) < 2 * (A - m * t))
    (g : Fin m → F → F)
    (hno : ¬ HasHomogMultiMCA D k (A - m * t) g) :
    ((multiBadCombiners D d t A (fun _ => 0) g).card : ℝ) /
      ((Fintype.card F : ℝ) ^ (t + 1)) ^ m ≤
      (m : ℝ) * (1 / (Fintype.card F : ℝ) +
        (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1)) := by
  apply theorem_D_multi_word_prob m D k t d A M hk ht hM hd hAn hA_gap hdeg hdim huniq
    (fun _ => 0) g
  rintro ⟨_, r, _, hr_deg, hcard⟩
  apply hno
  refine ⟨r, hr_deg, le_trans hcard (Finset.card_le_card ?_)⟩
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.2⟩

omit [Field F] [Fintype F] [DecidableEq F] in
private lemma eta_gap_implies_multi_word_hyps
    (m : ℕ) (D : Finset F) (k t d A : ℕ) (η : ℝ)
    (ht : 1 ≤ t) (hd : d = k + t - 1) (hη : 0 < η)
    (hAn : A ≤ D.card)
    (hA_gap : d + (m + 5) * t < A)
    (hA_eta : ((D.card : ℝ) + (d : ℝ)) / 2 + η * (D.card : ℝ) ≤ (A : ℝ) - (m : ℝ) * (t : ℝ))
    (hn_large : ((t : ℝ) * ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ)) / η < (D.card : ℝ)) :
    let M : ℕ := Nat.ceil (1 / η)
    1 ≤ M ∧
    d + 5 * t + m * t < A ∧
    d + t * M + 1 + m * t ≤ A ∧
    D.card * (M + 2) <
      (M + 1) * (A - m * t - d) + (M + 2) * (A - m * t) - t * (M + 1) ^ 2 ∧
    D.card + (k - 1) < 2 * (A - m * t) := by
  set M : ℕ := Nat.ceil (1 / η)
  have h1_div_pos : (0 : ℝ) < 1 / η := div_pos zero_lt_one hη
  have hM_ge_real : 1 / η ≤ (M : ℝ) := Nat.le_ceil (1 / η)
  have hM_ge1 : 1 ≤ M := Nat.ceil_pos.mpr h1_div_pos
  have hηM : 1 ≤ η * (M : ℝ) := by
    have := mul_le_mul_of_nonneg_left hM_ge_real hη.le
    rwa [mul_one_div_cancel hη.ne'] at this
  have hηM1 : 1 < η * ((M : ℝ) + 1) := by nlinarith
  have htM_lt_ηn : (t : ℝ) * ((M : ℝ) + 1) < η * (D.card : ℝ) := by
    have h1 : ((t : ℝ) * ((M : ℝ) + 1)) / η < (D.card : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hn_large
    have h2 := (div_lt_iff₀ hη).mp h1
    linarith
  have hn_pos : (0 : ℝ) < (D.card : ℝ) := by
    have h0 : (0 : ℝ) < (t : ℝ) * ((M : ℝ) + 1) := by positivity
    nlinarith
  have hgap' : d + 5 * t + m * t < A := by
    have hmul : (m + 5) * t = 5 * t + m * t := by ring
    omega
  set A' : ℕ := A - m * t
  have hmt_le_A : m * t ≤ A := by omega
  have hA'_cast : (A' : ℝ) = (A : ℝ) - (m : ℝ) * (t : ℝ) := by
    dsimp [A']
    rw [Nat.cast_sub hmt_le_A, Nat.cast_mul]
  have hA'_eta : ((D.card : ℝ) + (d : ℝ)) / 2 + η * (D.card : ℝ) ≤ (A' : ℝ) := by
    linarith
  have hd_le_A' : d ≤ A' := by omega
  have hd_le_n : (d : ℝ) ≤ (D.card : ℝ) := by
    have : d ≤ D.card := by omega
    exact_mod_cast this
  have hdeg_r : (d : ℝ) + (t : ℝ) * (M : ℝ) + 1 < (A' : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    nlinarith
  have hdeg' : d + t * M + 1 + m * t ≤ A := by
    have : ((d + t * M + 1 : ℕ) : ℝ) < (A' : ℝ) := by
      push_cast
      exact hdeg_r
    have hlt : d + t * M + 1 < A' := by exact_mod_cast this
    omega
  have hdim_r : (D.card : ℝ) * ((M : ℝ) + 2) + (t : ℝ) * ((M : ℝ) + 1) ^ 2 <
      ((M : ℝ) + 1) * ((A' : ℝ) - (d : ℝ)) + ((M : ℝ) + 2) * (A' : ℝ) := by
    have h2A : (D.card : ℝ) + (d : ℝ) + 2 * η * (D.card : ℝ) ≤ 2 * (A' : ℝ) := by linarith
    have hA'_nonneg : (0 : ℝ) ≤ (A' : ℝ) := Nat.cast_nonneg A'
    have hstep1 : ((M : ℝ) + 1) * (2 * (A' : ℝ) - (d : ℝ) - (D.card : ℝ)) ≥
        ((M : ℝ) + 1) * (2 * η * (D.card : ℝ)) := by
      have : 2 * η * (D.card : ℝ) ≤ 2 * (A' : ℝ) - (d : ℝ) - (D.card : ℝ) := by linarith
      nlinarith
    have hstep2 : (t : ℝ) * ((M : ℝ) + 1) ^ 2 < ((M : ℝ) + 1) * (η * (D.card : ℝ)) := by
      nlinarith
    have hstep3 : (D.card : ℝ) < ((M : ℝ) + 1) * (η * (D.card : ℝ)) := by
      nlinarith
    nlinarith
  have hdim' : D.card * (M + 2) <
      (M + 1) * (A' - d) + (M + 2) * A' - t * (M + 1) ^ 2 := by
    have hdim_nat : D.card * (M + 2) + t * (M + 1) ^ 2 < (M + 1) * (A' - d) + (M + 2) * A' := by
      have hcast : ((D.card * (M + 2) + t * (M + 1) ^ 2 : ℕ) : ℝ) <
          (((M + 1) * (A' - d) + (M + 2) * A' : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hd_le_A']
        exact hdim_r
      exact_mod_cast hcast
    omega
  have huniq' : D.card + (k - 1) < 2 * A' := by
    have hk_le_d : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      have : k - 1 ≤ d := by omega
      exact_mod_cast this
    have huniq_r : ((D.card + (k - 1) : ℕ) : ℝ) < ((2 * A' : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast huniq_r
  exact ⟨hM_ge1, hgap', hdeg', hdim', huniq'⟩

/-- **Theorem D (`η`-Gap Form)**:
Explicit shifted unique-decoding gap corollary matching the "Moreover" clause of Theorem D:
for any `η > 0`, `M = Nat.ceil (1 / η)`, if `A - m * t ≥ (n + d) / 2 + η * n`,
`t * (M + 1) / η < n`, `d + (m + 5) * t < A`, `A ≤ n`, and
`¬ HasMultiMCA D k t (A - m * t) f₀ g`, then
`Pr[multiBadCombiners] ≤ m * (1/q + ((M + 1)^{t+1} / (t + 1)!) * (n / q)^{t+1})`. -/
theorem theorem_D_eta_form
    (m : ℕ) (D : Finset F) (k t d A : ℕ) (η : ℝ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1) (hη : 0 < η)
    (hAn : A ≤ D.card)
    (hA_gap : d + (m + 5) * t < A)
    (hA_eta : ((D.card : ℝ) + (d : ℝ)) / 2 + η * (D.card : ℝ) ≤ (A : ℝ) - (m : ℝ) * (t : ℝ))
    (hn_large : ((t : ℝ) * ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ)) / η < (D.card : ℝ))
    (f₀ : F → F) (g : Fin m → F → F)
    (hno : ¬ HasMultiMCA D k t (A - m * t) f₀ g) :
    ((multiBadCombiners D d t A f₀ g).card : ℝ) / ((Fintype.card F : ℝ) ^ (t + 1)) ^ m ≤
      (m : ℝ) * (1 / (Fintype.card F : ℝ) +
        (((Nat.ceil (1 / η) + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1)) := by
  obtain ⟨hM_ge1, hgap', hdeg', hdim', huniq'⟩ :=
    eta_gap_implies_multi_word_hyps m D k t d A η ht hd hη hAn hA_gap hA_eta hn_large
  exact theorem_D_multi_word_prob m D k t d A (Nat.ceil (1 / η))
    hk ht hM_ge1 hd hAn hgap' hdeg' hdim' huniq' f₀ g hno

/-- **Theorem D (Homogeneous Equal-Degree `η`-Gap Form)**:
Explicit shifted unique-decoding gap corollary for homogeneous equal-degree multi-word
combiners `∑_{i=1}^m P_i g_i` testing `RS[D, k]^m`. -/
theorem theorem_D_homogeneous_eta_form
    (m : ℕ) (D : Finset F) (k t d A : ℕ) (η : ℝ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1) (hη : 0 < η)
    (hAn : A ≤ D.card)
    (hA_gap : d + (m + 5) * t < A)
    (hA_eta : ((D.card : ℝ) + (d : ℝ)) / 2 + η * (D.card : ℝ) ≤ (A : ℝ) - (m : ℝ) * (t : ℝ))
    (hn_large : ((t : ℝ) * ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ)) / η < (D.card : ℝ))
    (g : Fin m → F → F)
    (hno : ¬ HasHomogMultiMCA D k (A - m * t) g) :
    ((multiBadCombiners D d t A (fun _ => 0) g).card : ℝ) /
      ((Fintype.card F : ℝ) ^ (t + 1)) ^ m ≤
      (m : ℝ) * (1 / (Fintype.card F : ℝ) +
        (((Nat.ceil (1 / η) + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1)) := by
  obtain ⟨hM_ge1, hgap', hdeg', hdim', huniq'⟩ :=
    eta_gap_implies_multi_word_hyps m D k t d A η ht hd hη hAn hA_gap hA_eta hn_large
  exact theorem_D_homogeneous_equal_degree_prob m D k t d A (Nat.ceil (1 / η))
    hk ht hM_ge1 hd hAn hgap' hdeg' hdim' huniq' g hno

end MultiWordAndEqualDegree

section OutOfDomainTheoremE

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Theorem E (`1/3`-Distance OOD / Evaluation-Constrained Regime, Cardinality Form)**:
For any finite family of evaluation points `z : Fin s → F` and claimed evaluations `v w : Fin s → F`,
if `2 * D.card + d + t < 3 * A` and `¬ HasOODMCA D k t (A - t) f g z v w`, then
`(badCombinersOOD D d t A f g z v w).card ≤ max (q ^ t) (D.card.choose (t + 1))`
with zero extra agreement loss and zero dependence on `s`. -/
theorem theorem_E_ood_third_distance
    {s : ℕ} (D : Finset F) (k t d A : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (f g : F → F) (z v w : Fin s → F)
    (hA : 2 * D.card + d + t < 3 * A)
    (hno : ¬ HasOODMCA D k t (A - t) f g z v w) :
    (badCombinersOOD D d t A f g z v w).card ≤
      max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) := by
  classical
  let h : Polynomial F → Polynomial F := fun P =>
    if hP : P ∈ badCombinersOOD D d t A f g z v w then
      Classical.choose (mem_badCombinersOOD.mp hP).2
    else 0
  have hh_wit : ∀ P ∈ badCombinersOOD D d t A f g z v w,
      h P ∈ polyLe (F := F) d ∧
      A ≤ (agreeSet D (comb f g P) (h P)).card ∧
      ∀ j : Fin s, (h P).eval (z j) = v j + P.eval (z j) * w j := by
    intro P hP
    simp only [h, hP, ↓reduceDIte]
    exact Classical.choose_spec (mem_badCombinersOOD.mp hP).2
  apply rational_rigidity_ood_card_bound D k t d A hk ht hd f g z v w
    (badCombinersOOD D d t A f g z v w) h
  · intro P hP
    exact (mem_badCombinersOOD.mp hP).1
  · exact hh_wit
  · intro P₁ hP₁ P₂ hP₂ P₃ hP₃
    have h1 := (hh_wit P₁ hP₁).2.1
    have h2 := (hh_wit P₂ hP₂).2.1
    have h3 := (hh_wit P₃ hP₃).2.1
    have hinter := card_inter_three_add_two_mul
      (agreeSet_subset D (comb f g P₁) (h P₁))
      (agreeSet_subset D (comb f g P₂) (h P₂))
      (agreeSet_subset D (comb f g P₃) (h P₃))
    omega
  · exact hno

/-- **Theorem E (`1/3`-Distance OOD / Evaluation-Constrained Regime, Probability Form)**:
`Pr_{P ← F_q[X]_{≤ t}}[P ∈ badCombinersOOD] ≤ max (1/q) (n.choose (t + 1) / q^{t+1})`,
with zero asymptotic assumption on `n` and zero dependence on `s`. -/
theorem theorem_E_ood_third_distance_prob
    {s : ℕ} (D : Finset F) (k t d A : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (f g : F → F) (z v w : Fin s → F)
    (hA : 2 * D.card + d + t < 3 * A)
    (hno : ¬ HasOODMCA D k t (A - t) f g z v w) :
    ((badCombinersOOD D d t A f g z v w).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) ≤
      max (1 / (Fintype.card F : ℝ))
        ((D.card.choose (t + 1) : ℝ) / (Fintype.card F : ℝ) ^ (t + 1)) := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq_r : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hq_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (t + 1) := pow_pos hq_r (t + 1)
  have hcard := theorem_E_ood_third_distance D k t d A hk ht hd f g z v w hA hno
  rw [le_max_iff]
  rcases le_max_iff.mp hcard with h1 | h2
  · left
    have h1r : ((badCombinersOOD D d t A f g z v w).card : ℝ) ≤ (Fintype.card F : ℝ) ^ t := by
      exact_mod_cast h1
    calc
      ((badCombinersOOD D d t A f g z v w).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1)
          ≤ (Fintype.card F : ℝ) ^ t / (Fintype.card F : ℝ) ^ (t + 1) :=
            div_le_div_of_nonneg_right h1r hpow_pos.le
      _ = 1 / (Fintype.card F : ℝ) := by
          rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero t hq_r.ne')]
  · right
    have h2r : ((badCombinersOOD D d t A f g z v w).card : ℝ) ≤ (D.card.choose (t + 1) : ℝ) := by
      exact_mod_cast h2
    exact div_le_div_of_nonneg_right h2r hpow_pos.le

/-- **Theorem E (Full Unique-Decoding OOD / Evaluation-Constrained Regime, Cardinality Form)**:
Under the exact same hypotheses as Theorem B (with zero dependence on `s`), if
`¬ HasOODMCA D k t (A - t) f g z v w`, then
`(badCombinersOOD D d t A f g z v w).card ≤ q ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1)`. -/
theorem theorem_E_ood_unique_decoding_card
    {s : ℕ} (D : Finset F) (k t d A M : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hM : 1 ≤ M) (hd : d = k + t - 1)
    (f g : F → F) (z v w : Fin s → F)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t < A)
    (hdeg : d + t * M + 1 ≤ A)
    (hdim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2)
    (hno : ¬ HasOODMCA D k t (A - t) f g z v w) :
    (badCombinersOOD D d t A f g z v w).card ≤
      (Fintype.card F) ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1) := by
  classical
  have hdegB : t * (M + 1) + 1 ≤ A := by
    have htd : t ≤ d := by omega
    have hmul : t * (M + 1) = t + t * M := by ring
    omega
  -- Unique decoding for `RS[D, k + t]` follows directly from `hAn`, `hA_gap`, and `hdim`:
  -- `(M + 1) * n + A ≤ (M + 2) * n < (M + 1) * (A - d) + (M + 2) * A = (M + 1) * (2A - d) + A`.
  have huniq_d : D.card + d < 2 * A := by
    have hd_le_A : d ≤ A := by omega
    have hmul1 : (M + 1) * D.card + A ≤ D.card * (M + 2) := by
      have : D.card * (M + 2) = (M + 1) * D.card + D.card := by ring
      omega
    have hmul2 : (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2 ≤
        (M + 1) * (2 * A - d) + A := by
      have hsub : 2 * A - d = (A - d) + A := by omega
      rw [hsub]
      have hlin : (M + 1) * (A - d) + (M + 2) * A = (M + 1) * ((A - d) + A) + A := by ring
      omega
    have hlt_mul : (M + 1) * D.card < (M + 1) * (2 * A - d) := by omega
    have hlt_n : D.card < 2 * A - d := Nat.lt_of_mul_lt_mul_left hlt_mul
    omega
  have hsub_all : badCombinersOOD D d t A f g z v w ⊆ badCombiners D d t A f g :=
    badCombinersOOD_subset_badCombiners D d t A f g z v w
  rcases persistent_set_split D d t A M f g hdeg hdegB hAn hdim with h4a | h4b
  · calc
      (badCombinersOOD D d t A f g z v w).card
          ≤ (badCombiners D d t A f g).card := Finset.card_le_card hsub_all
      _ ≤ D.card.choose (t + 1) * (M + 1) ^ (t + 1) := h4a
      _ = (M + 1) ^ (t + 1) * D.card.choose (t + 1) := mul_comm _ _
      _ ≤ (Fintype.card F) ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1) := Nat.le_add_left _ _
  · rcases h4b with ⟨S_pers, B_bad, B_good, h, _, hS_ge, hcover, hB_bad_card, hB_good_sub, hgood⟩
    set B_good_ood : Finset (Polynomial F) := B_good ∩ badCombinersOOD D d t A f g z v w
    have hcover_ood : badCombinersOOD D d t A f g z v w ⊆ B_bad ∪ B_good_ood := by
      intro P hP
      have hmem := hcover (hsub_all hP)
      rcases Finset.mem_union.mp hmem with hPb | hPg
      · exact Finset.mem_union_left _ hPb
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hPg, hP⟩)
    have hB_good_ood_card :
        B_good_ood.card ≤ max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) := by
      apply rational_rigidity_ood_card_bound D k t d A hk ht hd f g z v w B_good_ood h
      · intro P hP
        exact (mem_badCombinersOOD.mp (Finset.mem_inter.mp hP).2).1
      · intro P hP
        rcases Finset.mem_inter.mp hP with ⟨hPg, hPood⟩
        have hgd := hgood P hPg
        rcases (mem_badCombinersOOD.mp hPood).2 with ⟨h_ood, hh_ood_mem, hh_ood_ag, hh_ood_ev⟩
        have heq_h : h P = h_ood :=
          unique_closest_poly huniq_d (mem_polyLe.mp hgd.1) (mem_polyLe.mp hh_ood_mem)
            hgd.2.1 hh_ood_ag
        refine ⟨hgd.1, hgd.2.1, ?_⟩
        rw [heq_h]
        exact hh_ood_ev
      · intro P₁ hP₁ P₂ hP₂ P₃ hP₃
        have h1 := (hgood P₁ (Finset.mem_inter.mp hP₁).1).2.2
        have h2 := (hgood P₂ (Finset.mem_inter.mp hP₂).1).2.2
        have h3 := (hgood P₃ (Finset.mem_inter.mp hP₃).1).2.2
        have hinter := card_inter_three_add_two_mul
          (Finset.inter_subset_left (s₁ := S_pers) (s₂ := agreeSet D (comb f g P₁) (h P₁)))
          (Finset.inter_subset_left (s₁ := S_pers) (s₂ := agreeSet D (comb f g P₂) (h P₂)))
          (Finset.inter_subset_left (s₁ := S_pers) (s₂ := agreeSet D (comb f g P₃) (h P₃)))
        have hsub_inter :
            (S_pers ∩ agreeSet D (comb f g P₁) (h P₁)) ∩
            (S_pers ∩ agreeSet D (comb f g P₂) (h P₂)) ∩
            (S_pers ∩ agreeSet D (comb f g P₃) (h P₃)) ⊆
            agreeSet D (comb f g P₁) (h P₁) ∩
            agreeSet D (comb f g P₂) (h P₂) ∩
            agreeSet D (comb f g P₃) (h P₃) := by
          intro x hx
          simp only [Finset.mem_inter] at hx ⊢
          exact ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2.2⟩
        have hle := Finset.card_le_card hsub_inter
        omega
      · exact hno
    have hmax_le :
        max ((Fintype.card F) ^ t) (D.card.choose (t + 1)) ≤
          (Fintype.card F) ^ t + D.card.choose (t + 1) :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hpow := pow_add_one_le_succ_pow M t hM
    calc
      (badCombinersOOD D d t A f g z v w).card
          ≤ (B_bad ∪ B_good_ood).card := Finset.card_le_card hcover_ood
      _ ≤ B_bad.card + B_good_ood.card := Finset.card_union_le B_bad B_good_ood
      _ ≤ D.card.choose (t + 1) * M ^ (t + 1) +
            ((Fintype.card F) ^ t + D.card.choose (t + 1)) :=
          Nat.add_le_add hB_bad_card (le_trans hB_good_ood_card hmax_le)
      _ = (Fintype.card F) ^ t + (M ^ (t + 1) + 1) * D.card.choose (t + 1) := by ring
      _ ≤ (Fintype.card F) ^ t + (M + 1) ^ (t + 1) * D.card.choose (t + 1) := by
          apply Nat.add_le_add_left
          exact Nat.mul_le_mul_right _ hpow

/-- **Theorem E (Full Unique-Decoding OOD / Evaluation-Constrained Regime, Probability Form)**:
Exact same `1/q + ((M + 1)^{t+1} / (t + 1)!) * (n / q)^{t+1}` bound as Theorem B, with zero
extra agreement loss and zero dependence on the number `s` of OOD evaluation constraints. -/
theorem theorem_E_ood_unique_decoding_prob
    {s : ℕ} (D : Finset F) (k t d A M : ℕ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hM : 1 ≤ M) (hd : d = k + t - 1)
    (f g : F → F) (z v w : Fin s → F)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t < A)
    (hdeg : d + t * M + 1 ≤ A)
    (hdim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2)
    (hno : ¬ HasOODMCA D k t (A - t) f g z v w) :
    ((badCombinersOOD D d t A f g z v w).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) ≤
      1 / (Fintype.card F : ℝ) +
        (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) := by
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq_r : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr hq_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (t + 1) := pow_pos hq_r (t + 1)
  have hcard := theorem_E_ood_unique_decoding_card D k t d A M hk ht hM hd f g z v w
    hAn hA_gap hdeg hdim hno
  have hcard_r : ((badCombinersOOD D d t A f g z v w).card : ℝ) ≤
      (Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ) := by
    exact_mod_cast hcard
  have hch := choose_mul_pow_div_le D.card (t + 1) (M + 1) (Fintype.card F) hq_pos
  have hMcast : ((M + 1 : ℕ) : ℝ) = (M + 1 : ℝ) := by push_cast; rfl
  rw [hMcast] at hch
  calc
    ((badCombinersOOD D d t A f g z v w).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1)
        ≤ ((Fintype.card F : ℝ) ^ t + ((M + 1 : ℝ) ^ (t + 1)) * (D.card.choose (t + 1) : ℝ)) /
            (Fintype.card F : ℝ) ^ (t + 1) :=
          div_le_div_of_nonneg_right hcard_r hpow_pos.le
    _ = (Fintype.card F : ℝ) ^ t / (Fintype.card F : ℝ) ^ (t + 1) +
          ((D.card.choose (t + 1) : ℝ) * (M + 1 : ℝ) ^ (t + 1)) /
            (Fintype.card F : ℝ) ^ (t + 1) := by ring
    _ = 1 / (Fintype.card F : ℝ) +
          ((D.card.choose (t + 1) : ℝ) * (M + 1 : ℝ) ^ (t + 1)) /
            (Fintype.card F : ℝ) ^ (t + 1) := by
          rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero t hq_r.ne')]
    _ ≤ 1 / (Fintype.card F : ℝ) +
          (((M + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
            ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) :=
          add_le_add le_rfl hch

/-- **Theorem E (`η`-Gap Form)**:
Exact `η`-gap corollary matching `theorem_B_eta_form` verbatim for OOD / evaluation-constrained
combiners, with zero extra agreement loss and zero dependence on `s`. -/
theorem theorem_E_ood_eta_form
    {s : ℕ} (D : Finset F) (k t d A : ℕ) (η : ℝ)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1)
    (hη : 0 < η)
    (hAn : A ≤ D.card)
    (hA_gap : d + 5 * t < A)
    (hA_eta : ((D.card : ℝ) + (d : ℝ)) / 2 + η * (D.card : ℝ) ≤ (A : ℝ))
    (hn_large : ((t : ℝ) * ((Nat.ceil (1 / η) + 1 : ℕ) : ℝ)) / η < (D.card : ℝ))
    (f g : F → F) (z v w : Fin s → F)
    (hno : ¬ HasOODMCA D k t (A - t) f g z v w) :
    ((badCombinersOOD D d t A f g z v w).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) ≤
      1 / (Fintype.card F : ℝ) +
        (((Nat.ceil (1 / η) + 1 : ℝ) ^ (t + 1)) / ((t + 1).factorial : ℝ)) *
          ((D.card : ℝ) / (Fintype.card F : ℝ)) ^ (t + 1) := by
  have hhyps := eta_gap_implies_multi_word_hyps (F := F) 0 D k t d A η ht hd hη hAn
    (by simpa using hA_gap) (by simpa using hA_eta) hn_large
  rcases hhyps with ⟨hM_ge1, _, hdeg', hdim', _⟩
  simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hdeg' hdim'
  exact theorem_E_ood_unique_decoding_prob D k t d A (Nat.ceil (1 / η))
    hk ht hM_ge1 hd f g z v w hAn hA_gap hdeg' hdim' hno

end OutOfDomainTheoremE

end PolyCombinerRSMCA
