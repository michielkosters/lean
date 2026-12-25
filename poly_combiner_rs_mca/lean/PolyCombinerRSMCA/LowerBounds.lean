module

public import PolyCombinerRSMCA.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

set_option autoImplicit false

namespace PolyCombinerRSMCA

open Polynomial Finset BigOperators

section LowerBounds

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Theorem C(i) (Universal `1/q` Pole Lower Bound)**:
For any `γ ∉ D`, taking `f ≡ 0` and `g(x) = (x - γ)⁻¹` yields
`¬ HasMCA D k t (k + 1) f g` while `(Fintype.card F) ^ t ≤ (badCombiners D d t A f g).card`,
i.e., `Pr_{P ← F_q[X]_{≤ t}}[P ∈ badCombiners] ≥ 1/q`. -/
theorem lower_bound_universal_pole
    (D : Finset F) (k t d A : ℕ) (γ : F)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1) (hAn : A ≤ D.card) (hγ : γ ∉ D) :
    let f : F → F := fun _ => 0
    let g : F → F := fun x => (x - γ)⁻¹
    ¬ HasMCA D k t (k + 1) f g ∧
    (Fintype.card F) ^ t ≤ (badCombiners D d t A f g).card := by
  intro f g
  constructor
  · -- Prove `¬ HasMCA D k t (k + 1) f g`.
    rintro ⟨p, r, _, hr_deg, hcard⟩
    let Q : Polynomial F := (Polynomial.X - Polynomial.C γ) * r - 1
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hev := congr_arg (Polynomial.eval γ) h0
      simp [Q] at hev
    have hQ_deg : Q.natDegree ≤ k := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_X_sub_C]
      omega
    have hsub : D.filter (fun x => f x = p.eval x ∧ g x = r.eval x) ⊆ Q.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      have hx_ne : x - γ ≠ 0 := sub_ne_zero.mpr (fun heq => hγ (heq ▸ hx.1))
      have hgx : (x - γ)⁻¹ = r.eval x := hx.2.2
      simp only [Q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      rw [← hgx, mul_inv_cancel₀ hx_ne, sub_self]
    have h1 : k + 1 ≤ Q.roots.toFinset.card := le_trans hcard (Finset.card_le_card hsub)
    have h2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    have h3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  · -- Prove `q ^ t ≤ (badCombiners D d t A f g).card` via `Q ↦ (X - C γ) * Q` on `polyLe (t - 1)`.
    let φ : Polynomial F → Polynomial F := fun Q => (Polynomial.X - Polynomial.C γ) * Q
    have hφ_inj : Function.Injective φ := fun Q₁ Q₂ h =>
      mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero γ) h
    have hsub : (polyLe (F := F) (t - 1)).image φ ⊆ badCombiners D d t A f g := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨Q, hQ, rfl⟩
      rw [mem_polyLe] at hQ
      rw [mem_badCombiners]
      refine ⟨mem_polyLe.mpr ?_, Q, mem_polyLe.mpr (by omega), ?_⟩
      · refine le_trans Polynomial.natDegree_mul_le ?_
        simp only [Polynomial.natDegree_X_sub_C]
        omega
      · have hagree : agreeSet D (comb f g (φ Q)) Q = D := by
          ext x
          rw [mem_agreeSet]
          constructor
          · exact And.left
          · intro hx
            refine ⟨hx, ?_⟩
            have hx_ne : x - γ ≠ 0 := sub_ne_zero.mpr (fun heq => hγ (heq ▸ hx))
            simp only [comb, f, g, φ, zero_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            rw [mul_comm (x - γ) (Q.eval x), mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
        rw [hagree]
        exact hAn
    calc
      (Fintype.card F) ^ t = (Fintype.card F) ^ ((t - 1) + 1) := by congr 1; omega
      _ = (polyLe (F := F) (t - 1)).card := (card_polyLe (t - 1)).symm
      _ = ((polyLe (F := F) (t - 1)).image φ).card :=
          (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (badCombiners D d t A f g).card := Finset.card_le_card hsub

/-- Real probability form of Theorem C(i): `Pr[badCombiners] ≥ 1 / q`. -/
theorem lower_bound_universal_pole_prob
    (D : Finset F) (k t d A : ℕ) (γ : F)
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hd : d = k + t - 1) (hAn : A ≤ D.card) (hγ : γ ∉ D) :
    let f : F → F := fun _ => 0
    let g : F → F := fun x => (x - γ)⁻¹
    ¬ HasMCA D k t (k + 1) f g ∧
    1 / (Fintype.card F : ℝ) ≤
      ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) := by
  intro f g
  have ⟨hno, hcard⟩ := lower_bound_universal_pole D k t d A γ hk ht hd hAn hγ
  refine ⟨hno, ?_⟩
  have hq_r : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (t + 1) := pow_pos hq_r (t + 1)
  have hcard_r : (Fintype.card F : ℝ) ^ t ≤ ((badCombiners D d t A f g).card : ℝ) := by
    exact_mod_cast hcard
  calc
    1 / (Fintype.card F : ℝ)
        = (Fintype.card F : ℝ) ^ t / (Fintype.card F : ℝ) ^ (t + 1) := by
          rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero t hq_r.ne')]
    _ ≤ ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) :=
          div_le_div_of_nonneg_right hcard_r hpow_pos.le

/-- Elementary indicator Bonferroni inequality:
for `1 ≤ s`, `(X.choose s : ℤ) - s * (X.choose (s + 1) : ℤ) ≤ if s ≤ X then 1 else 0`. -/
lemma bonferroni_choose_le (X s : ℕ) (hs : 1 ≤ s) :
    (X.choose s : ℤ) - (s : ℤ) * (X.choose (s + 1) : ℤ) ≤ if s ≤ X then (1 : ℤ) else 0 := by
  by_cases hXs : X < s
  · have h1 : X.choose s = 0 := Nat.choose_eq_zero_of_lt hXs
    have h2 : X.choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : ¬ s ≤ X := by omega
    simp [h1, h2, h3]
  · have hle : s ≤ X := by omega
    simp only [hle, ↓reduceIte]
    by_cases hEq : X = s
    · rw [hEq]
      simp [Nat.choose_self]
    · have hgt : s + 1 ≤ X := by omega
      -- Show `X.choose s ≤ 1 + s * X.choose (s + 1)` by multiplying by `s + 1`.
      have hmul_id : (s + 1) * X.choose (s + 1) = (X - s) * X.choose s := by
        have h := Nat.choose_succ_right_eq X s
        linarith
      have hnat : X.choose s ≤ 1 + s * X.choose (s + 1) := by
        by_cases hX1 : X = s + 1
        · subst hX1
          rw [Nat.choose_self, Nat.choose_succ_self_right]
          omega
        · have hdiff : 2 ≤ X - s := by omega
          have hcoef : s + 1 ≤ s * (X - s) := by nlinarith
          have hprod : (s + 1) * X.choose s ≤ (s + 1) * (1 + s * X.choose (s + 1)) := by
            calc
              (s + 1) * X.choose s ≤ s * (X - s) * X.choose s :=
                Nat.mul_le_mul_right _ hcoef
              _ = s * ((X - s) * X.choose s) := by ring
              _ = s * ((s + 1) * X.choose (s + 1)) := by rw [← hmul_id]
              _ = (s + 1) * (s * X.choose (s + 1)) := by ring
              _ ≤ (s + 1) * (1 + s * X.choose (s + 1)) := by nlinarith
          exact Nat.le_of_mul_le_mul_left hprod (Nat.succ_pos s)
      omega

omit [Fintype F] in
/-- Helper: if `g = 0` on `S ⊆ D` and `g = 1` on `D \ S`, then `g` has no degree-`≤ k - 1`
agreement of size `B` whenever `S.card < B`, `(D \ S).card < B`, and `2 * (k - 1) < B`. -/
lemma no_mca_indicator_g
    (D S : Finset F) (k t B : ℕ) (f : F → F)
    (hS_lt : S.card < B)
    (hN_lt : (D \ S).card < B)
    (hk_lt : 2 * (k - 1) < B) :
    let g : F → F := fun x => if x ∈ S then 0 else 1
    ¬ HasMCA D k t B f g := by
  intro g
  rintro ⟨p, r, _, hr_deg, hcard⟩
  have hsub_g : D.filter (fun x => f x = p.eval x ∧ g x = r.eval x) ⊆ D.filter (fun x => g x = r.eval x) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  have hg_card : B ≤ (D.filter (fun x => g x = r.eval x)).card :=
    le_trans hcard (Finset.card_le_card hsub_g)
  by_cases hr0 : r = 0
  · subst hr0
    have hsub : D.filter (fun x => g x = (0 : Polynomial F).eval x) ⊆ S := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_contra hxS
      simp [g, hxS] at hx
    have : B ≤ S.card := le_trans hg_card (Finset.card_le_card hsub)
    omega
  · by_cases hr1 : r = 1
    · subst hr1
      have hsub : D.filter (fun x => g x = (1 : Polynomial F).eval x) ⊆ D \ S := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_sdiff]
        refine ⟨hx.1, fun hxS => ?_⟩
        simp [g, hxS] at hx
      have : B ≤ (D \ S).card := le_trans hg_card (Finset.card_le_card hsub)
      omega
    · -- `r ≠ 0` and `r ≠ 1`: at most `k - 1` roots in `S` and at most `k - 1` roots of `r - 1` in `D \ S`.
      have hr1_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
      have hsub : D.filter (fun x => g x = r.eval x) ⊆ r.roots.toFinset ∪ (r - 1).roots.toFinset := by
        intro x hx
        rw [Finset.mem_filter] at hx
        by_cases hxS : x ∈ S
        · apply Finset.mem_union_left
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0]
          simpa [g, hxS] using hx.2.symm
        · apply Finset.mem_union_right
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hr1_ne]
          have : r.eval x = 1 := by simpa [g, hxS] using hx.2.symm
          simp [this]
      have h1 : (r.roots.toFinset).card ≤ k - 1 :=
        le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hr_deg)
      have h2 : ((r - 1).roots.toFinset).card ≤ k - 1 := by
        refine le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) ?_)
        exact le_trans (Polynomial.natDegree_sub_le r 1) (max_le hr_deg (by simp))
      have htot : B ≤ (r.roots.toFinset ∪ (r - 1).roots.toFinset).card :=
        le_trans hg_card (Finset.card_le_card hsub)
      have hunion := Finset.card_union_le r.roots.toFinset (r - 1).roots.toFinset
      omega

/-- **Theorem C(ii) (Loss Necessity Lower Bound for any `1 ≤ s ≤ t`)**:
For `S ⊆ D` with `S.card = A - s` and `N := (D \ S).card`, the explicit pair
`f(x) = 0` on `S`, `-1` on `D \ S` and `g(x) = 0` on `S`, `1` on `D \ S` satisfies
`HasMCA D k t (A - s) f g`, `¬ HasMCA D k t (A - s + 1) f g` (under `N < A - s + 1` and
`2 * (k - 1) < A - s + 1`), and the exact Bonferroni lower bound
`Pr[badCombiners] ≥ (N.choose s / q^s) * (1 - s * (N - s) / ((s + 1) * q))`. -/
theorem lower_bound_loss_necessity
    (D S : Finset F) (k t d A s : ℕ)
    (hs : 1 ≤ s) (hst : s ≤ t) (hsA : s ≤ A)
    (hS_sub : S ⊆ D) (hS_card : S.card = A - s)
    (hN_lt : (D \ S).card < A - s + 1)
    (hk_lt : 2 * (k - 1) < A - s + 1) :
    let f : F → F := fun x => if x ∈ S then 0 else -1
    let g : F → F := fun x => if x ∈ S then 0 else 1
    let N : ℕ := (D \ S).card
    HasMCA D k t (A - s) f g ∧
    ¬ HasMCA D k t (A - s + 1) f g ∧
    ((N.choose s : ℝ) / (Fintype.card F : ℝ) ^ s) *
      (1 - ((s : ℝ) * ((N - s : ℕ) : ℝ)) / (((s + 1 : ℕ) : ℝ) * (Fintype.card F : ℝ))) ≤
      ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) := by
  classical
  intro f g N
  refine ⟨?_, ?_, ?_⟩
  · -- `HasMCA D k t (A - s) f g` via `(0, 0)`.
    refine ⟨0, 0, by simp, by simp, ?_⟩
    rw [← hS_card]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter]
    exact ⟨hS_sub hx, by simp [f, g, hx]⟩
  · -- `¬ HasMCA D k t (A - s + 1) f g`.
    exact no_mca_indicator_g D S k t (A - s + 1) f (by omega) hN_lt hk_lt
  · -- Bonferroni lower bound via exact `(t + 1)`-wise independence.
    set U : Finset F := D \ S
    set q : ℕ := Fintype.card F
    let X : Polynomial F → ℕ := fun P => (U.filter (fun x => P.eval x = 1)).card
    -- Double-counting lemma for `∑ P ∈ polyLe t, (X P).choose r`.
    have hdouble : ∀ r : ℕ, r ≤ t + 1 →
        (∑ P ∈ polyLe (F := F) t, (X P).choose r) = N.choose r * q ^ (t + 1 - r) := by
      intro r hr
      have h1 : ∀ P ∈ polyLe (F := F) t,
          (X P).choose r = ∑ T ∈ U.powersetCard r, if ∀ x ∈ T, P.eval x = 1 then 1 else 0 := by
        intro P _
        rw [Finset.sum_boole, Nat.cast_id]
        have hEq : (U.powersetCard r).filter (fun T => ∀ x ∈ T, P.eval x = 1) =
            (U.filter (fun x => P.eval x = 1)).powersetCard r := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hTU, hTr⟩, hTall⟩
            refine ⟨fun x hx => Finset.mem_filter.mpr ⟨hTU hx, hTall x hx⟩, hTr⟩
          · rintro ⟨hTsub, hTr⟩
            refine ⟨⟨Finset.Subset.trans hTsub (Finset.filter_subset _ _), hTr⟩,
              fun x hx => (Finset.mem_filter.mp (hTsub hx)).2⟩
        rw [hEq, Finset.card_powersetCard]
      calc
        ∑ P ∈ polyLe (F := F) t, (X P).choose r
            = ∑ P ∈ polyLe (F := F) t,
                ∑ T ∈ U.powersetCard r, if ∀ x ∈ T, P.eval x = 1 then 1 else 0 :=
              Finset.sum_congr rfl h1
        _ = ∑ T ∈ U.powersetCard r,
              ∑ P ∈ polyLe (F := F) t, if ∀ x ∈ T, P.eval x = 1 then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ _T ∈ U.powersetCard r, q ^ (t + 1 - r) := by
              apply Finset.sum_congr rfl
              intro T hT
              rw [Finset.mem_powersetCard] at hT
              rw [Finset.sum_boole, Nat.cast_id]
              have hcard_eq := card_polyLe_eq_on_subset (F := F) t T (by omega) (fun _ => 1)
              rw [hT.2] at hcard_eq
              exact hcard_eq
        _ = N.choose r * q ^ (t + 1 - r) := by
              rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    -- Every `P ∈ polyLe t` with `s ≤ X P` lies in `badCombiners D d t A f g`.
    have hsub_bad : (polyLe (F := F) t).filter (fun P => s ≤ X P) ⊆ badCombiners D d t A f g := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [mem_badCombiners]
      refine ⟨hP.1, 0, zero_mem_polyLe d, ?_⟩
      have hdisj : Disjoint S (U.filter (fun x => P.eval x = 1)) := by
        rw [Finset.disjoint_left]
        intro x hxS hxU
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxU).1).2 hxS
      have hsub_ag : S ∪ U.filter (fun x => P.eval x = 1) ⊆ agreeSet D (comb f g P) 0 := by
        intro x hx
        rw [mem_agreeSet]
        rcases Finset.mem_union.mp hx with hxS | hxU
        · exact ⟨hS_sub hxS, by simp [comb, f, g, hxS]⟩
        · rw [Finset.mem_filter, Finset.mem_sdiff] at hxU
          refine ⟨hxU.1.1, ?_⟩
          simp [comb, f, g, hxU.1.2, hxU.2]
      calc
        A = (A - s) + s := by omega
        _ ≤ S.card + X P := by omega
        _ = (S ∪ U.filter (fun x => P.eval x = 1)).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (agreeSet D (comb f g P) 0).card := Finset.card_le_card hsub_ag
    -- Sum the integer Bonferroni inequality over `P ∈ polyLe t`.
    have hbonf_int :
        (N.choose s : ℤ) * (q : ℤ) ^ (t + 1 - s) -
          (s : ℤ) * ((N.choose (s + 1) : ℤ) * (q : ℤ) ^ (t + 1 - (s + 1))) ≤
          ((badCombiners D d t A f g).card : ℤ) := by
      have hsum_le :
          ∑ P ∈ polyLe (F := F) t,
            ((X P).choose s - (s : ℤ) * ((X P).choose (s + 1) : ℤ)) ≤
          ∑ P ∈ polyLe (F := F) t, (if s ≤ X P then (1 : ℤ) else 0) :=
        Finset.sum_le_sum (fun P _ => bonferroni_choose_le (X P) s hs)
      have hrhs : (∑ P ∈ polyLe (F := F) t, (if s ≤ X P then (1 : ℤ) else 0)) ≤
          ((badCombiners D d t A f g).card : ℤ) := by
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card hsub_bad
      have hlhs :
          ∑ P ∈ polyLe (F := F) t,
            (((X P).choose s : ℤ) - (s : ℤ) * ((X P).choose (s + 1) : ℤ)) =
          (N.choose s : ℤ) * (q : ℤ) ^ (t + 1 - s) -
            (s : ℤ) * ((N.choose (s + 1) : ℤ) * (q : ℤ) ^ (t + 1 - (s + 1))) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : (∑ P ∈ polyLe (F := F) t, ((X P).choose s : ℤ)) =
            (N.choose s : ℤ) * (q : ℤ) ^ (t + 1 - s) := by
          exact_mod_cast hdouble s (by omega)
        have h2 : (∑ P ∈ polyLe (F := F) t, ((X P).choose (s + 1) : ℤ)) =
            (N.choose (s + 1) : ℤ) * (q : ℤ) ^ (t + 1 - (s + 1)) := by
          exact_mod_cast hdouble (s + 1) (by omega)
        rw [h1, h2]
      linarith
    -- Convert to `ℝ` and divide by `q ^ (t + 1)`.
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (t + 1) := pow_pos hq_pos (t + 1)
    have hbonf_r :
        (N.choose s : ℝ) * (q : ℝ) ^ (t + 1 - s) -
          (s : ℝ) * ((N.choose (s + 1) : ℝ) * (q : ℝ) ^ (t + 1 - (s + 1))) ≤
        ((badCombiners D d t A f g).card : ℝ) := by
      exact_mod_cast hbonf_int
    -- Simplify `N.choose (s + 1) * (s + 1) = N.choose s * (N - s)`.
    have hch_id : ((s + 1 : ℕ) : ℝ) * (N.choose (s + 1) : ℝ) =
        (N.choose s : ℝ) * ((N - s : ℕ) : ℝ) := by
      have hnat : (s + 1) * N.choose (s + 1) = (N - s) * N.choose s := by
        have h := Nat.choose_succ_right_eq N s
        linarith
      have hnat' : (s + 1) * N.choose (s + 1) = N.choose s * (N - s) := by
        rw [hnat, mul_comm]
      exact_mod_cast hnat'
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    have hch_div : (N.choose (s + 1) : ℝ) =
        (N.choose s : ℝ) * ((N - s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hs1_pos.ne', mul_comm]
      exact hch_id
    have hpow1 : (q : ℝ) ^ (t + 1 - s) / (q : ℝ) ^ (t + 1) = 1 / (q : ℝ) ^ s := by
      have hexp : (q : ℝ) ^ (t + 1) = (q : ℝ) ^ (t + 1 - s) * (q : ℝ) ^ s := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp, div_mul_eq_div_div, div_self (pow_ne_zero _ hq_pos.ne')]
    have hpow2 : (q : ℝ) ^ (t + 1 - (s + 1)) / (q : ℝ) ^ (t + 1) = 1 / ((q : ℝ) ^ s * (q : ℝ)) := by
      have hexp : (q : ℝ) ^ (t + 1) = (q : ℝ) ^ (t + 1 - (s + 1)) * ((q : ℝ) ^ s * (q : ℝ)) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      rw [hexp, div_mul_eq_div_div, div_self (pow_ne_zero _ hq_pos.ne')]
    calc
      ((N.choose s : ℝ) / (q : ℝ) ^ s) *
          (1 - ((s : ℝ) * ((N - s : ℕ) : ℝ)) / (((s + 1 : ℕ) : ℝ) * (q : ℝ)))
          = (N.choose s : ℝ) * (1 / (q : ℝ) ^ s) -
            (s : ℝ) * ((N.choose s : ℝ) * ((N - s : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) *
              (1 / ((q : ℝ) ^ s * (q : ℝ))) := by ring
      _ = (N.choose s : ℝ) * ((q : ℝ) ^ (t + 1 - s) / (q : ℝ) ^ (t + 1)) -
            (s : ℝ) * (N.choose (s + 1) : ℝ) *
              ((q : ℝ) ^ (t + 1 - (s + 1)) / (q : ℝ) ^ (t + 1)) := by
            rw [← hch_div, ← hpow1, ← hpow2]
      _ = ((N.choose s : ℝ) * (q : ℝ) ^ (t + 1 - s) -
            (s : ℝ) * ((N.choose (s + 1) : ℝ) * (q : ℝ) ^ (t + 1 - (s + 1)))) /
            (q : ℝ) ^ (t + 1) := by ring
      _ ≤ ((badCombiners D d t A f g).card : ℝ) / (q : ℝ) ^ (t + 1) :=
            div_le_div_of_nonneg_right hbonf_r hpow_pos.le

/-- **Theorem C(iii) (Tight `N.choose (t + 1)` Degree-`(t + 1)` Lower Bound)**:
For `S ⊆ D` with `S.card = A - (t + 1)` and `N := (D \ S).card`, the explicit pair
`f(x) = 0` on `S`, `-x^(t+1)` on `D \ S` and `g(x) = 0` on `S`, `1` on `D \ S` satisfies
`¬ HasMCA D k t (A - t) f g` (under `N < A - t` and `2 * (k - 1) < A - t`) AND
`N.choose (t + 1) ≤ (badCombiners D d t A f g).card`. -/
theorem lower_bound_degree_t_plus_1_tight
    (D S : Finset F) (k t d A : ℕ)
    (htA : t + 1 ≤ A)
    (hS_sub : S ⊆ D) (hS_card : S.card = A - (t + 1))
    (hN_lt : (D \ S).card < A - t)
    (hk_lt : 2 * (k - 1) < A - t) :
    let f : F → F := fun x => if x ∈ S then 0 else -(x ^ (t + 1))
    let g : F → F := fun x => if x ∈ S then 0 else 1
    ¬ HasMCA D k t (A - t) f g ∧
    (D \ S).card.choose (t + 1) ≤ (badCombiners D d t A f g).card := by
  classical
  intro f g
  constructor
  · exact no_mca_indicator_g D S k t (A - t) f (by omega) hN_lt hk_lt
  · -- Map each `(t + 1)`-subset `T ⊆ D \ S` to `P_T := X^(t+1) - ∏_{x ∈ T} (X - C x)`.
    let U : Finset F := D \ S
    let P_of : Finset F → Polynomial F := fun T =>
      Polynomial.X ^ (t + 1) - ∏ x ∈ T, (Polynomial.X - Polynomial.C x)
    have hP_sub : (U.powersetCard (t + 1)).image P_of ⊆ badCombiners D d t A f g := by
      intro P hP
      rcases Finset.mem_image.mp hP with ⟨T, hT, rfl⟩
      rw [Finset.mem_powersetCard] at hT
      rcases hT with ⟨hTU, hTcard⟩
      set Q : Polynomial F := ∏ x ∈ T, (Polynomial.X - Polynomial.C x)
      have hQ_monic : Q.Monic :=
        Polynomial.monic_prod_of_monic T _ (fun x _ => Polynomial.monic_X_sub_C x)
      have hQ_deg : Q.natDegree = t + 1 := by
        rw [Polynomial.natDegree_prod_of_monic T _ (fun x _ => Polynomial.monic_X_sub_C x)]
        simp [hTcard]
      have hP_deg : (P_of T).natDegree ≤ t := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro m hm
        have hP_eq : P_of T = Polynomial.X ^ (t + 1) - Q := rfl
        rw [hP_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        by_cases hmt : m = t + 1
        · subst hmt
          have hlc : Q.coeff (t + 1) = 1 := by
            rw [← hQ_deg]
            exact hQ_monic.leadingCoeff
          simp [hlc]
        · have hgt : t + 1 < m := by omega
          have hQ0 : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hne : m ≠ t + 1 := by omega
          simp [hne, hQ0]
      rw [mem_badCombiners]
      refine ⟨mem_polyLe.mpr hP_deg, 0, zero_mem_polyLe d, ?_⟩
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro x hxS hxT
        exact (Finset.mem_sdiff.mp (hTU hxT)).2 hxS
      have hsub_ag : S ∪ T ⊆ agreeSet D (comb f g (P_of T)) 0 := by
        intro x hx
        rw [mem_agreeSet]
        rcases Finset.mem_union.mp hx with hxS | hxT
        · exact ⟨hS_sub hxS, by simp [comb, f, g, hxS]⟩
        · have hxU := Finset.mem_sdiff.mp (hTU hxT)
          refine ⟨hxU.1, ?_⟩
          have hQev : Q.eval x = 0 := by
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero hxT (by simp)
          simp [comb, f, g, P_of, hxU.2, Q, hQev]
      calc
        A = (A - (t + 1)) + (t + 1) := by omega
        _ = S.card + T.card := by rw [hS_card, hTcard]
        _ = (S ∪ T).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (agreeSet D (comb f g (P_of T)) 0).card := Finset.card_le_card hsub_ag
    have hP_inj : Set.InjOn P_of (U.powersetCard (t + 1) : Set (Finset F)) := by
      intro T₁ _ T₂ _ heq
      have hprod_eq : (∏ x ∈ T₁, (Polynomial.X - Polynomial.C x)) =
          ∏ x ∈ T₂, (Polynomial.X - Polynomial.C x) := by
        have : Polynomial.X ^ (t + 1) - ∏ x ∈ T₁, (Polynomial.X - Polynomial.C x) =
            Polynomial.X ^ (t + 1) - ∏ x ∈ T₂, (Polynomial.X - Polynomial.C x) := heq
        exact sub_right_inj.mp this
      ext x
      have hmem : ∀ (T : Finset F),
          (∏ y ∈ T, (Polynomial.X - Polynomial.C y)).eval x = 0 ↔ x ∈ T := by
        intro T
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
        constructor
        · rintro ⟨y, hy, hy0⟩
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy0
          exact hy0 ▸ hy
        · intro hx
          exact ⟨x, hx, by simp⟩
      rw [← hmem T₁, ← hmem T₂, hprod_eq]
    calc
      (D \ S).card.choose (t + 1) = (U.powersetCard (t + 1)).card :=
        (Finset.card_powersetCard (t + 1) U).symm
      _ = ((U.powersetCard (t + 1)).image P_of).card :=
        (Finset.card_image_of_injOn hP_inj).symm
      _ ≤ (badCombiners D d t A f g).card := Finset.card_le_card hP_sub

/-- Real probability form of Theorem C(iii):
`Pr[badCombiners] ≥ (D \ S).card.choose (t + 1) / q ^ (t + 1)`. -/
theorem lower_bound_degree_t_plus_1_tight_prob
    (D S : Finset F) (k t d A : ℕ)
    (htA : t + 1 ≤ A)
    (hS_sub : S ⊆ D) (hS_card : S.card = A - (t + 1))
    (hN_lt : (D \ S).card < A - t)
    (hk_lt : 2 * (k - 1) < A - t) :
    let f : F → F := fun x => if x ∈ S then 0 else -(x ^ (t + 1))
    let g : F → F := fun x => if x ∈ S then 0 else 1
    ¬ HasMCA D k t (A - t) f g ∧
    ((D \ S).card.choose (t + 1) : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) ≤
      ((badCombiners D d t A f g).card : ℝ) / (Fintype.card F : ℝ) ^ (t + 1) := by
  intro f g
  have ⟨hno, hcard⟩ :=
    lower_bound_degree_t_plus_1_tight D S k t d A htA hS_sub hS_card hN_lt hk_lt
  refine ⟨hno, ?_⟩
  have hq_r : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (t + 1) := pow_pos hq_r (t + 1)
  have hcard_r : ((D \ S).card.choose (t + 1) : ℝ) ≤ ((badCombiners D d t A f g).card : ℝ) :=
    Nat.cast_le.mpr hcard
  exact div_le_div_of_nonneg_right hcard_r hpow_pos.le

end LowerBounds

end PolyCombinerRSMCA
