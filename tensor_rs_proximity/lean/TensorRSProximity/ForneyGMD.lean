module

public import TensorRSProximity.UnivariateCA

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Finset

namespace TensorRSProximity

section LayerCakeHelpers

/-- Bucket weight `lam d₂ s` for the parity layer-cake decomposition of `w_i = d₂ - 2 * t_i`
into `e₂ + 1 = ⌈d₂ / 2⌉` buckets (`e₂ = (d₂ - 1) / 2`). -/
def layerWeight (d₂ : ℕ) (s : Fin ((d₂ - 1) / 2 + 1)) : ℕ :=
  if s.1 = (d₂ - 1) / 2 then d₂ - 2 * ((d₂ - 1) / 2) else 2

lemma layerWeight_pos {d₂ : ℕ} (hd₂ : 1 ≤ d₂) (s : Fin ((d₂ - 1) / 2 + 1)) :
    0 < layerWeight d₂ s := by
  unfold layerWeight
  split_ifs <;> omega

/-- Parity layer-cake identity: for every `t ≤ e₂ = (d₂ - 1) / 2`,
`∑_{s ≥ t} layerWeight d₂ s = d₂ - 2 * t`. -/
lemma sum_layerWeight_ge {d₂ t : ℕ} (hd₂ : 1 ≤ d₂) (ht : t ≤ (d₂ - 1) / 2) :
    ∑ s : Fin ((d₂ - 1) / 2 + 1), (if t ≤ s.1 then layerWeight d₂ s else 0) = d₂ - 2 * t := by
  set e₂ := (d₂ - 1) / 2
  rw [Fin.sum_univ_castSucc]
  have hlast : (if t ≤ (Fin.last e₂).1 then layerWeight d₂ (Fin.last e₂) else 0) = d₂ - 2 * e₂ := by
    simp only [Fin.val_last, ht, ↓reduceIte, layerWeight, e₂]
  rw [hlast]
  have hhead :
      ∑ s : Fin e₂, (if t ≤ s.castSucc.1 then layerWeight d₂ s.castSucc else 0) =
      2 * (e₂ - t) := by
    have hterm : ∀ s : Fin e₂,
        (if t ≤ s.castSucc.1 then layerWeight d₂ s.castSucc else 0) =
        if t ≤ s.1 then 2 else 0 := by
      intro s
      have hne : s.1 ≠ (d₂ - 1) / 2 := ne_of_lt s.2
      simp only [Fin.val_castSucc, layerWeight, hne, ↓reduceIte]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hcard : (Finset.univ.filter (fun s : Fin e₂ => t ≤ s.1)).card = (Finset.Ico t e₂).card := by
      refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        exact Finset.mem_Ico.mpr ⟨hs.2, s.2⟩
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro a ha
        rw [Finset.mem_Ico] at ha
        exact ⟨⟨a, ha.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩, rfl⟩
    rw [hcard, Nat.card_Ico]
  rw [hhead]
  omega

lemma sum_layerWeight_all {d₂ : ℕ} (hd₂ : 1 ≤ d₂) :
    ∑ s : Fin ((d₂ - 1) / 2 + 1), layerWeight d₂ s = d₂ := by
  have h := sum_layerWeight_ge hd₂ (Nat.zero_le _)
  simpa using h

/-- Exact 2D Forney–GMD layer-cake threshold for `rsCode D₁ k₁ ⊗ C₂` at radius `e`,
given base code `C₂` of minimum distance `≥ d₂` and base CA threshold `M₂`:
`n₁ * max M₂ e₂ + ⌈d₂ / 2⌉ * max n₁ (e + 1)` where `e₂ = (d₂ - 1) / 2` and `⌈d₂ / 2⌉ = e₂ + 1`. -/
def forneyGMDThreshold (n₁ d₂ e M₂ : ℕ) : ℕ :=
  n₁ * max M₂ ((d₂ - 1) / 2) + ((d₂ - 1) / 2 + 1) * max n₁ (e + 1)

lemma forneyGMDThreshold_of_le {n₁ d₂ e M₂ : ℕ} (h : (d₂ - 1) / 2 ≤ M₂) :
    forneyGMDThreshold n₁ d₂ e M₂ = n₁ * M₂ + ((d₂ - 1) / 2 + 1) * max n₁ (e + 1) := by
  simp [forneyGMDThreshold, max_eq_left h]

lemma ceil_half_eq {d₂ : ℕ} (hd₂ : 1 ≤ d₂) :
    (d₂ - 1) / 2 + 1 = (d₂ + 1) / 2 := by
  omega

lemma e_add_one_le_forneyGMDThreshold (n₁ d₂ e M₂ : ℕ) :
    e + 1 ≤ forneyGMDThreshold n₁ d₂ e M₂ := by
  unfold forneyGMDThreshold
  have h1 : 1 ≤ (d₂ - 1) / 2 + 1 := Nat.succ_pos _
  have h2 : e + 1 ≤ max n₁ (e + 1) := le_max_right _ _
  have h3 : max n₁ (e + 1) ≤ ((d₂ - 1) / 2 + 1) * max n₁ (e + 1) :=
    Nat.le_mul_of_pos_left _ h1
  omega

end LayerCakeHelpers

section ForneyGMDLifting

variable {F : Type*} [Field F] [Fintype F]
variable {I₂ : Type*} [Fintype I₂]

omit [Fintype F] in
/-- Helper: counting zeros of a nonzero curve `α ↦ ∑ r, α^r * c r` (`deg ≤ ℓ`). -/
private lemma card_curve_zeros_le {ℓ : ℕ} (c : Fin (ℓ + 1) → F) (hne : ∃ r, c r ≠ 0)
    (G : Finset F) :
    (G.filter (fun α : F => ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * c r = 0)).card ≤ ℓ := by
  let p : F[X] := ∑ r : Fin (ℓ + 1), C (c r) * X ^ (r : ℕ)
  have hp_coeff : ∀ r : Fin (ℓ + 1), p.coeff r.1 = c r := by
    intro r
    have hsum : p.coeff r.1 = ∑ r' : Fin (ℓ + 1), (C (c r') * X ^ (r' : ℕ)).coeff r.1 :=
      map_sum (Polynomial.lcoeff F r.1) _ _
    rw [hsum, Finset.sum_eq_single r]
    · simp
    · intro r' _ hne'; simp [Fin.val_ne_of_ne hne'.symm]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hp_ne : p ≠ 0 := by
    rcases hne with ⟨r, hr⟩
    intro h0; apply hr; rw [← hp_coeff r, h0, Polynomial.coeff_zero]
  have hp_deg : p.natDegree ≤ ℓ := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    calc (C (c r) * X ^ (r : ℕ)).natDegree
        ≤ (C (c r)).natDegree + (X ^ (r : ℕ) : F[X]).natDegree := Polynomial.natDegree_mul_le
      _ = r.1 := by simp
      _ ≤ ℓ := Nat.lt_succ_iff.mp r.2
  have hsub : G.filter (fun α : F => ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * c r = 0) ⊆ p.roots.toFinset := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    have hev : p.eval α = ∑ r : Fin (ℓ + 1), (C (c r) * X ^ (r : ℕ)).eval α :=
      map_sum (Polynomial.evalRingHom α) _ _
    rw [hev]
    have heq : ∑ r : Fin (ℓ + 1), (C (c r) * X ^ (r : ℕ)).eval α =
        ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * c r :=
      Finset.sum_congr rfl fun r _ => by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    rw [heq]; exact hα.2
  calc (G.filter (fun α : F => ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * c r = 0)).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' _
    _ ≤ ℓ := hp_deg

omit [Field F] [Fintype F] in
/-- Helper: Step 3 & Step 4 (Forney reliability inequality + parity layer-cake pigeonhole). -/
private lemma forney_layer_cake_pigeonhole
    {D₁ : Finset F} {k₁ d₂ e ℓ : ℕ}
    (hk₁D : k₁ ≤ D₁.card) (hd₂ : 1 ≤ d₂) (he : 2 * e < (D₁.card - k₁ + 1) * d₂)
    (G' : Finset F) (hG'_card : ℓ * ((d₂ - 1) / 2 + 1) * max D₁.card (e + 1) < G'.card)
    (S_heavy : Finset D₁) (t_row : D₁ → ℕ) (ht_le : ∀ i ∈ S_heavy, t_row i ≤ (d₂ - 1) / 2)
    (G_alpha : F → Finset D₁) (hG_alpha_sub : ∀ α ∈ G', G_alpha α ⊆ S_heavy)
    (hdist_sum : ∀ α ∈ G',
      ∑ i : D₁,
        (if i ∈ S_heavy then
          if i ∈ G_alpha α then 2 * t_row i else 2 * (d₂ - t_row i)
        else d₂) ≤ 2 * e) :
    ∃ s_star : Fin ((d₂ - 1) / 2 + 1),
      let T_star := S_heavy.filter (fun i : D₁ => t_row i ≤ s_star.1)
      let G_star := G'.filter (fun α : F => 2 * (T_star \ G_alpha α).card < T_star.card - k₁ + 1)
      k₁ ≤ T_star.card ∧ ℓ * max D₁.card (e + 1) < G_star.card := by
  set n₁ := D₁.card
  set e₂ := (d₂ - 1) / 2
  -- Step 3: For every `α ∈ G'`, prove the Forney reliability inequality in `ℤ`!
  have hforney : ∀ α ∈ G',
      ((d₂ : ℤ) * ((k₁ : ℤ) - 1)) <
      ∑ i ∈ G_alpha α, ((d₂ : ℤ) - 2 * (t_row i : ℤ)) -
      ∑ i ∈ S_heavy \ G_alpha α, ((d₂ : ℤ) - 2 * (t_row i : ℤ)) := by
    intro α hα
    have hsum := hdist_sum α hα
    have hsum_z :
        (∑ i : D₁,
          (if i ∈ S_heavy then
            if i ∈ G_alpha α then (2 * (t_row i : ℤ)) else (2 * ((d₂ : ℤ) - (t_row i : ℤ)))
          else (d₂ : ℤ))) ≤ 2 * (e : ℤ) := by
      have hcast := Nat.cast_le (α := ℤ).mpr hsum
      push_cast at hcast
      refine le_trans (le_of_eq ?_) hcast
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h1 h2
      · rfl
      · have htle : t_row i ≤ d₂ := by have := ht_le i h1; omega
        push_cast [Nat.cast_sub htle]; ring
      · rfl
    have hrewrite :
        (∑ i : D₁,
          (if i ∈ S_heavy then
            if i ∈ G_alpha α then (2 * (t_row i : ℤ)) else (2 * ((d₂ : ℤ) - (t_row i : ℤ)))
          else (d₂ : ℤ))) =
        (n₁ : ℤ) * (d₂ : ℤ) -
        ∑ i ∈ G_alpha α, ((d₂ : ℤ) - 2 * (t_row i : ℤ)) +
        ∑ i ∈ S_heavy \ G_alpha α, ((d₂ : ℤ) - 2 * (t_row i : ℤ)) := by
      have h1 :
          (∑ i : D₁,
            (if i ∈ S_heavy then
              if i ∈ G_alpha α then (2 * (t_row i : ℤ)) else (2 * ((d₂ : ℤ) - (t_row i : ℤ)))
            else (d₂ : ℤ))) =
          ∑ i : D₁,
            ((d₂ : ℤ) -
              (if i ∈ G_alpha α then ((d₂ : ℤ) - 2 * (t_row i : ℤ)) else 0) +
              (if i ∈ S_heavy \ G_alpha α then ((d₂ : ℤ) - 2 * (t_row i : ℤ)) else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i ∈ S_heavy
        · by_cases h2 : i ∈ G_alpha α
          · have hnot : i ∉ S_heavy \ G_alpha α := by simp [h2]
            simp [h1, h2, hnot]
          · have hmem : i ∈ S_heavy \ G_alpha α := Finset.mem_sdiff.mpr ⟨h1, h2⟩
            simp [h1, h2, hmem]; ring
        · have hnot1 : i ∉ G_alpha α := fun h => h1 (hG_alpha_sub α hα h)
          have hnot2 : i ∉ S_heavy \ G_alpha α := fun h => h1 (Finset.mem_sdiff.mp h).1
          simp [h1, hnot1, hnot2]
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcardD : (∑ _i : D₁, (d₂ : ℤ)) = (n₁ : ℤ) * (d₂ : ℤ) := by
        simp [n₁]
      rw [hcardD, ← Finset.sum_filter, ← Finset.sum_filter]
      have hf1 : Finset.univ.filter (fun i : D₁ => i ∈ G_alpha α) = G_alpha α := by ext i; simp
      have hf2 : Finset.univ.filter (fun i : D₁ => i ∈ S_heavy \ G_alpha α) = S_heavy \ G_alpha α := by
        ext i; simp
      rw [hf1, hf2]
    rw [hrewrite] at hsum_z
    have he_z : 2 * (e : ℤ) < ((n₁ : ℤ) - (k₁ : ℤ) + 1) * (d₂ : ℤ) := by
      have hcast := Nat.cast_lt (α := ℤ).mpr he
      push_cast [Nat.cast_sub hk₁D] at hcast
      linarith
    linarith
  -- Step 4: Parity layer-cake decomposition!
  let T : Fin (e₂ + 1) → Finset D₁ := fun s => S_heavy.filter (fun i : D₁ => t_row i ≤ s.1)
  have hex_s : ∀ α ∈ G',
      ∃ s : Fin (e₂ + 1), 2 * ((T s) \ G_alpha α).card < (T s).card - k₁ + 1 ∧ k₁ ≤ (T s).card := by
    intro α hα
    have hf := hforney α hα
    -- Expand `d₂ - 2 * t_row i = ∑ s, if t_row i ≤ s then layerWeight d₂ s else 0`
    have hdecomp_G :
        ∑ i ∈ G_alpha α, ((d₂ : ℤ) - 2 * (t_row i : ℤ)) =
        ∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) * ((T s ∩ G_alpha α).card : ℤ) := by
      have h1 : ∀ i ∈ G_alpha α,
          ((d₂ : ℤ) - 2 * (t_row i : ℤ)) =
          ∑ s : Fin (e₂ + 1), (if t_row i ≤ s.1 then (layerWeight d₂ s : ℤ) else 0) := by
        intro i hi
        have hti := ht_le i (hG_alpha_sub α hα hi)
        have hnat := sum_layerWeight_ge hd₂ hti
        have hcast := congr_arg (Nat.cast (R := ℤ)) hnat
        have h2t : 2 * t_row i ≤ d₂ := by omega
        push_cast [Nat.cast_sub h2t] at hcast
        rw [← hcast]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hset : (G_alpha α).filter (fun i : D₁ => t_row i ≤ s.1) = T s ∩ G_alpha α := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_inter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hG_alpha_sub α hα h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩
      rw [hset]
    have hdecomp_S :
        ∑ i ∈ S_heavy \ G_alpha α, ((d₂ : ℤ) - 2 * (t_row i : ℤ)) =
        ∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) * (((T s) \ G_alpha α).card : ℤ) := by
      have h1 : ∀ i ∈ S_heavy \ G_alpha α,
          ((d₂ : ℤ) - 2 * (t_row i : ℤ)) =
          ∑ s : Fin (e₂ + 1), (if t_row i ≤ s.1 then (layerWeight d₂ s : ℤ) else 0) := by
        intro i hi
        have hti := ht_le i (Finset.mem_sdiff.mp hi).1
        have hnat := sum_layerWeight_ge hd₂ hti
        have hcast := congr_arg (Nat.cast (R := ℤ)) hnat
        have h2t : 2 * t_row i ≤ d₂ := by omega
        push_cast [Nat.cast_sub h2t] at hcast
        rw [← hcast]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hset : (S_heavy \ G_alpha α).filter (fun i : D₁ => t_row i ≤ s.1) = (T s) \ G_alpha α := by
        ext i
        simp only [T, Finset.mem_filter, Finset.mem_sdiff]
        tauto
      rw [hset]
    have hdecomp_k :
        (d₂ : ℤ) * ((k₁ : ℤ) - 1) =
        ∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) * ((k₁ : ℤ) - 1) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast (sum_layerWeight_all hd₂).symm
    rw [hdecomp_G, hdecomp_S, hdecomp_k] at hf
    have hpos_sum :
        (0 : ℤ) < ∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) *
          (((T s ∩ G_alpha α).card : ℤ) - (((T s) \ G_alpha α).card : ℤ) - ((k₁ : ℤ) - 1)) := by
      have heq :
          ∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) *
            (((T s ∩ G_alpha α).card : ℤ) - (((T s) \ G_alpha α).card : ℤ) - ((k₁ : ℤ) - 1)) =
          (∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) * ((T s ∩ G_alpha α).card : ℤ)) -
          (∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) * (((T s) \ G_alpha α).card : ℤ)) -
          (∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) * ((k₁ : ℤ) - 1)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hex : ∃ s : Fin (e₂ + 1),
        (0 : ℤ) < (layerWeight d₂ s : ℤ) *
          (((T s ∩ G_alpha α).card : ℤ) - (((T s) \ G_alpha α).card : ℤ) - ((k₁ : ℤ) - 1)) := by
      by_contra hall
      push Not at hall
      have hle : ∑ s : Fin (e₂ + 1), (layerWeight d₂ s : ℤ) *
          (((T s ∩ G_alpha α).card : ℤ) - (((T s) \ G_alpha α).card : ℤ) - ((k₁ : ℤ) - 1)) ≤ 0 :=
        Finset.sum_nonpos (fun s _ => hall s)
      linarith
    rcases hex with ⟨s, hs⟩
    have hw_pos : (0 : ℤ) < (layerWeight d₂ s : ℤ) := Nat.cast_pos.mpr (layerWeight_pos hd₂ s)
    have hterm_pos : (0 : ℤ) < ((T s ∩ G_alpha α).card : ℤ) - (((T s) \ G_alpha α).card : ℤ) - ((k₁ : ℤ) - 1) :=
      pos_of_mul_pos_right hs (le_of_lt hw_pos)
    have hpart : (T s ∩ G_alpha α).card + ((T s) \ G_alpha α).card = (T s).card :=
      Finset.card_inter_add_card_sdiff (T s) (G_alpha α)
    refine ⟨s, ?_, ?_⟩ <;> omega
  -- Pigeonhole over `s : Fin (e₂ + 1)`
  let G_s : Fin (e₂ + 1) → Finset F := fun s =>
    G'.filter (fun α : F => 2 * ((T s) \ G_alpha α).card < (T s).card - k₁ + 1 ∧ k₁ ≤ (T s).card)
  have hcover : G' ⊆ Finset.univ.biUnion G_s := by
    intro α hα
    rcases hex_s α hα with ⟨s, hs1, hs2⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hα, hs1, hs2⟩⟩
  have hsum_ge : G'.card ≤ ∑ s : Fin (e₂ + 1), (G_s s).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hex_star : ∃ s : Fin (e₂ + 1), ℓ * max n₁ (e + 1) < (G_s s).card := by
    by_contra hall
    push Not at hall
    have hle : G'.card ≤ (e₂ + 1) * (ℓ * max n₁ (e + 1)) := by
      calc G'.card ≤ ∑ s : Fin (e₂ + 1), (G_s s).card := hsum_ge
        _ ≤ ∑ _s : Fin (e₂ + 1), (ℓ * max n₁ (e + 1)) := Finset.sum_le_sum (fun s _ => hall s)
        _ = (e₂ + 1) * (ℓ * max n₁ (e + 1)) := by simp
    have heq : (e₂ + 1) * (ℓ * max n₁ (e + 1)) = ℓ * (e₂ + 1) * max n₁ (e + 1) := by ring
    omega
  rcases hex_star with ⟨s_star, hs_star⟩
  have hne : (G_s s_star).Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs_star)
  rcases hne with ⟨α₀, hα₀⟩
  have hk₁_le : k₁ ≤ (T s_star).card := (Finset.mem_filter.mp hα₀).2.2
  refine ⟨s_star, hk₁_le, ?_⟩
  refine lt_of_lt_of_le hs_star (Finset.card_le_card fun α hα => ?_)
  have h := Finset.mem_filter.mp hα
  exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩

/-- Helper: Step 5 (Column-wise punctured RS CA on `T_star`, zero-exception agreement on `G_star`,
unique extension to `rsCode D₁ k₁ ⊗ C₂`, and mandatory Step-5 averaging bound `|E| ≤ e`). -/
private lemma forney_step5_reconstruct
    (D₁ : Finset F) {k₁ e ℓ : ℕ}
    (hk₁ : 1 ≤ k₁)
    (C₂ : Submodule F (I₂ → F))
    (U : Fin (ℓ + 1) → (D₁ × I₂ → F))
    (G_star : Finset F) (hG_star_card : ℓ * max D₁.card (e + 1) < G_star.card)
    (P_of : (α : F) → α ∈ G_star → (D₁ × I₂ → F))
    (hP_mem : ∀ α hα, P_of α hα ∈ tensorCode (rsCode D₁ k₁) C₂)
    (hP_dist : ∀ α hα,
      hammingDist (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (P_of α hα) ≤ e)
    (T_star : Finset D₁) (hk₁T : k₁ ≤ T_star.card)
    (Q_row : D₁ → Fin (ℓ + 1) → (I₂ → F))
    (G_alpha : F → Finset D₁)
    (hagree_Galpha : ∀ α hα, ∀ i ∈ G_alpha α, ∀ j : I₂,
      P_of α hα (i, j) = ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * Q_row i r j)
    (hcol_err : ∀ α ∈ G_star, 2 * (T_star \ G_alpha α).card < T_star.card - k₁ + 1) :
    ∃ P : Fin (ℓ + 1) → (D₁ × I₂ → F),
      (∀ r, P r ∈ tensorCode (rsCode D₁ k₁) C₂) ∧
      (Finset.univ.filter (fun p : D₁ × I₂ => ∃ r : Fin (ℓ + 1), U r p ≠ P r p)).card ≤ e := by
  let T_val : Finset F := T_star.image Subtype.val
  have hT_sub : T_val ⊆ D₁ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact i.2
  have hT_card : T_val.card = T_star.card :=
    Finset.card_image_of_injective T_star Subtype.val_injective
  have hk₁Tval : k₁ ≤ T_val.card := hT_card ▸ hk₁T
  have hTval_le_D₁ : T_val.card ≤ D₁.card := Finset.card_le_card hT_sub
  set e_col := (T_val.card - k₁) / 2
  have he_col : 2 * e_col < T_val.card - k₁ + 1 := by omega
  have hG_gt_T : ℓ * T_val.card < G_star.card := by
    have h1 : ℓ * T_val.card ≤ ℓ * D₁.card := Nat.mul_le_mul_left ℓ hTval_le_D₁
    have h2 : ℓ * D₁.card ≤ ℓ * max D₁.card (e + 1) := Nat.mul_le_mul_left ℓ (le_max_left _ _)
    omega
  -- Column-wise punctured RS CA for each `j : I₂`
  have hcol_ca : ∀ j : I₂,
      ∃ f : Fin (ℓ + 1) → (T_val → F),
        (∀ r, f r ∈ rsCode T_val k₁) ∧
        (Finset.univ.filter (fun x : T_val =>
          ∃ r : Fin (ℓ + 1), Q_row ⟨x.1, hT_sub x.2⟩ r j ≠ f r x)).card ≤ e_col := by
    intro j
    let colU : Fin (ℓ + 1) → (T_val → F) := fun r x => Q_row ⟨x.1, hT_sub x.2⟩ r j
    refine rsCode_hasCurveCA T_val hk₁ hk₁Tval he_col colU ?_
    refine lt_of_lt_of_le hG_gt_T (Finset.card_le_card fun α hα => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let p_col : T_val → F := fun x => P_of α hα (⟨x.1, hT_sub x.2⟩, j)
    refine ⟨p_col, rsCode_restrict hT_sub ((hP_mem α hα).2 j), ?_⟩
    have hsub :
        Finset.univ.filter (fun x : T_val => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • colU r) x ≠ p_col x) ⊆
        (T_star \ G_alpha α).attach.image
          (fun i => (⟨i.1.1, Finset.mem_image_of_mem Subtype.val (Finset.mem_sdiff.mp i.2).1⟩ : T_val)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, colU, p_col] at hx
      rcases Finset.mem_image.mp x.2 with ⟨i, hiT, hix⟩
      have hix_eq : (⟨x.1, hT_sub x.2⟩ : D₁) = i := Subtype.ext hix.symm
      have hi_not : i ∉ G_alpha α := by
        intro hiG
        apply hx
        rw [hix_eq, hagree_Galpha α hα i hiG j]
      have hi_sdiff : i ∈ T_star \ G_alpha α := Finset.mem_sdiff.mpr ⟨hiT, hi_not⟩
      refine Finset.mem_image.mpr ⟨⟨i, hi_sdiff⟩, Finset.mem_attach _ _, ?_⟩
      exact Subtype.ext hix
    have hcard_le : (Finset.univ.filter (fun x : T_val =>
        (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • colU r) x ≠ p_col x)).card ≤ (T_star \ G_alpha α).card := by
      calc _ ≤ ((T_star \ G_alpha α).attach.image _).card := Finset.card_le_card hsub
        _ ≤ (T_star \ G_alpha α).attach.card := Finset.card_image_le
        _ = (T_star \ G_alpha α).card := Finset.card_attach
    have hlt := hcol_err α hα
    rw [← hT_card] at hlt
    change (Finset.univ.filter _).card ≤ e_col
    omega
  -- Choose `f_col j r ∈ rsCode T_val k₁` and extend uniquely to `P r (·, j) ∈ rsCode D₁ k₁`!
  let f_col : I₂ → Fin (ℓ + 1) → (T_val → F) := fun j => Classical.choose (hcol_ca j)
  have hf_mem : ∀ j r, f_col j r ∈ rsCode T_val k₁ := fun j => (Classical.choose_spec (hcol_ca j)).1
  have hf_err : ∀ j,
      (Finset.univ.filter (fun x : T_val =>
        ∃ r : Fin (ℓ + 1), Q_row ⟨x.1, hT_sub x.2⟩ r j ≠ f_col j r x)).card ≤ e_col :=
    fun j => (Classical.choose_spec (hcol_ca j)).2
  -- Zero-exception agreement on ALL `α ∈ G_star`, `x ∈ T_val`, `j : I₂`!
  have hzero_exc : ∀ α hα (j : I₂) (x : T_val),
      P_of α hα (⟨x.1, hT_sub x.2⟩, j) = ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * f_col j r x := by
    intro α hα j
    let colU : T_val → F := fun x => ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * Q_row ⟨x.1, hT_sub x.2⟩ r j
    let c₁ : T_val → F := fun x => P_of α hα (⟨x.1, hT_sub x.2⟩, j)
    let c₂ : T_val → F := ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • f_col j r
    have hc₁ : c₁ ∈ rsCode T_val k₁ := rsCode_restrict hT_sub ((hP_mem α hα).2 j)
    have hc₂ : c₂ ∈ rsCode T_val k₁ :=
      (rsCode T_val k₁).sum_mem fun r _ => (rsCode T_val k₁).smul_mem _ (hf_mem j r)
    have hd₁ : hammingDist colU c₁ ≤ e_col := by
      have hsub : Finset.univ.filter (fun x : T_val => colU x ≠ c₁ x) ⊆
          (T_star \ G_alpha α).attach.image
            (fun i => (⟨i.1.1, Finset.mem_image_of_mem Subtype.val (Finset.mem_sdiff.mp i.2).1⟩ : T_val)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, colU, c₁] at hx
        rcases Finset.mem_image.mp x.2 with ⟨i, hiT, hix⟩
        have hix_eq : (⟨x.1, hT_sub x.2⟩ : D₁) = i := Subtype.ext hix.symm
        have hi_not : i ∉ G_alpha α := fun hiG => hx (by rw [hix_eq, hagree_Galpha α hα i hiG j])
        exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_sdiff.mpr ⟨hiT, hi_not⟩⟩, Finset.mem_attach _ _, Subtype.ext hix⟩
      have hle : (Finset.univ.filter (fun x : T_val => colU x ≠ c₁ x)).card ≤ (T_star \ G_alpha α).card :=
        le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq Finset.card_attach))
      have hlt := hcol_err α hα
      rw [← hT_card] at hlt
      change (Finset.univ.filter _).card ≤ e_col
      omega
    have hd₂ : hammingDist colU c₂ ≤ e_col := by
      refine le_trans (Finset.card_le_card ?_) (hf_err j)
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, colU, c₂,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      by_contra hnot
      push Not at hnot
      apply hx
      exact Finset.sum_congr rfl fun r _ => by rw [hnot r]
    have hceq : c₁ = c₂ := unique_decoding_eq (rsCode_minDist T_val hk₁ hk₁Tval) he_col hc₁ hc₂ hd₁ hd₂
    intro x
    have := congr_fun hceq x
    simpa [c₁, c₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  -- Extend each column `f_col j r` uniquely from `T_val` to `D₁`!
  let P_ext : I₂ → Fin (ℓ + 1) → (D₁ → F) := fun j r =>
    Classical.choose (rsCode_punctured_extend hT_sub hk₁Tval (hf_mem j r)).exists
  have hP_ext_mem : ∀ j r, P_ext j r ∈ rsCode D₁ k₁ := fun j r =>
    (Classical.choose_spec (rsCode_punctured_extend hT_sub hk₁Tval (hf_mem j r)).exists).1
  have hP_ext_agree : ∀ j r (x : T_val), P_ext j r ⟨x.1, hT_sub x.2⟩ = f_col j r x := fun j r =>
    (Classical.choose_spec (rsCode_punctured_extend hT_sub hk₁Tval (hf_mem j r)).exists).2
  let P : Fin (ℓ + 1) → (D₁ × I₂ → F) := fun r p => P_ext p.2 r p.1
  -- For EVERY `α ∈ G_star`, `P_of α hα = ∑ r, α^r • P r` on ALL of `D₁ × I₂`!
  have hP_alpha_eq : ∀ α hα, P_of α hα = ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • P r := by
    intro α hα
    ext ⟨i, j⟩
    have hcol_eq : (fun i' : D₁ => P_of α hα (i', j)) =
        (fun i' : D₁ => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • P r) (i', j)) := by
      refine rsCode_punctured_eq hT_sub hk₁Tval ((hP_mem α hα).2 j) ?_ ?_
      · have : (fun i' : D₁ => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • P r) (i', j)) =
            ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • P_ext j r := by
          ext i'; simp [P]
        rw [this]
        exact (rsCode D₁ k₁).sum_mem fun r _ => (rsCode D₁ k₁).smul_mem _ (hP_ext_mem j r)
      · intro x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P]
        rw [hzero_exc α hα j x]
        exact Finset.sum_congr rfl fun r _ => by rw [hP_ext_agree j r x]
    exact congr_fun hcol_eq i
  -- Vandermonde recovery: since `G_star.card ≥ ℓ + 1`, `P r ∈ tensorCode (rsCode D₁ k₁) C₂` for ALL `r`!
  have hG_ge : ℓ + 1 ≤ G_star.card := by
    have h1 : 1 ≤ max D₁.card (e + 1) := le_trans (Nat.succ_pos e) (le_max_right _ _)
    have h2 : ℓ ≤ ℓ * max D₁.card (e + 1) := Nat.le_mul_of_pos_right ℓ h1
    omega
  have hP_code : ∀ r : Fin (ℓ + 1), P r ∈ tensorCode (rsCode D₁ k₁) C₂ := by
    refine vandermonde_curve_mem_submodule hG_ge fun α hα => ?_
    rw [← hP_alpha_eq α hα]
    exact hP_mem α hα
  refine ⟨P, hP_code, ?_⟩
  -- Mandatory Step-5 averaging bound: `|E| ≤ e` using `G_star.card > ℓ * (e + 1)`!
  by_contra hEgt
  push Not at hEgt
  rcases Finset.exists_subset_card_eq hEgt with ⟨S, hSE, hScard⟩
  let bad : Finset F :=
    S.biUnion (fun p => G_star.filter (fun α : F =>
      ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * (U r p - P r p) = 0))
  have hbad_le : bad.card ≤ ℓ * (e + 1) := by
    calc bad.card
        ≤ ∑ p ∈ S, (G_star.filter (fun α : F =>
            ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * (U r p - P r p) = 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S, ℓ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpE := hSE hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpE
            rcases hpE with ⟨r, hr⟩
            exact card_curve_zeros_le (fun r => U r p - P r p) ⟨r, sub_ne_zero.mpr hr⟩ G_star
      _ = S.card * ℓ := by simp
      _ = ℓ * (e + 1) := by rw [hScard, mul_comm]
  have hbad_lt : bad.card < G_star.card := by
    have h1 : ℓ * (e + 1) ≤ ℓ * max D₁.card (e + 1) := Nat.mul_le_mul_left ℓ (le_max_right _ _)
    omega
  have hne : (G_star \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  rcases hne with ⟨α, hα_sdiff⟩
  have hα : α ∈ G_star := (Finset.mem_sdiff.mp hα_sdiff).1
  have hα_notbad : α ∉ bad := (Finset.mem_sdiff.mp hα_sdiff).2
  have hS_sub : S ⊆ Finset.univ.filter (fun p : D₁ × I₂ =>
      (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) p ≠ P_of α hα p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hP_alpha_eq α hα]
    intro heq
    apply hα_notbad
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hα, ?_⟩⟩
    have hsub := sub_eq_zero.mpr heq
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub] at hsub
    exact hsub
  have hle : S.card ≤ hammingDist (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (P_of α hα) :=
    Finset.card_le_card hS_sub
  have hd := hP_dist α hα
  omega

/-- **THE FORNEY–GMD LAYER-CAKE TENSOR-LIFTING META-THEOREM (Degree-`ℓ` Curves):**
For ANY linear code `C₂` of minimum distance `≥ d₂ ≥ 1` satisfying curve correlated agreement
at unique-decoding radius `e₂ = (d₂ - 1) / 2` with threshold `ℓ * M₂`, and ANY outer
Reed–Solomon code `rsCode D₁ k₁` (`1 ≤ k₁ ≤ D₁.card`), the 2D tensor code
`tensorCode (rsCode D₁ k₁) C₂` satisfies curve correlated agreement up to the FULL unique
decoding radius `2 * e < (D₁.card - k₁ + 1) * d₂` with exact threshold
`ℓ * forneyGMDThreshold D₁.card d₂ e M₂ = ℓ * (n₁ * max M₂ e₂ + ⌈d₂ / 2⌉ * max n₁ (e + 1))`. -/
theorem tensorRS_forneyGMD_curveCA
    (D₁ : Finset F) {k₁ d₂ e ℓ M₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁D : k₁ ≤ D₁.card)
    (C₂ : Submodule F (I₂ → F)) (hd₂ : 1 ≤ d₂) (hdist₂ : MinDistGe C₂ d₂)
    (he : 2 * e < (D₁.card - k₁ + 1) * d₂)
    (hC₂ : HasCurveCA C₂ ℓ ((d₂ - 1) / 2) (ℓ * M₂)) :
    HasCurveCA (tensorCode (rsCode D₁ k₁) C₂) ℓ e (ℓ * forneyGMDThreshold D₁.card d₂ e M₂) := by
  intro U hGcard
  set n₁ := D₁.card
  set e₂ := (d₂ - 1) / 2
  let G : Finset F := Finset.univ.filter (fun α : F =>
    ∃ P ∈ tensorCode (rsCode D₁ k₁) C₂,
      hammingDist (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) P ≤ e)
  have hG_gt : ℓ * forneyGMDThreshold n₁ d₂ e M₂ < G.card := by
    refine lt_of_lt_of_eq hGcard (congr_arg Finset.card ?_)
    ext α; simp [G]
  let P_of : (α : F) → α ∈ G → (D₁ × I₂ → F) := fun α hα =>
    Classical.choose (Finset.mem_filter.mp hα).2
  have hP_mem : ∀ α hα, P_of α hα ∈ tensorCode (rsCode D₁ k₁) C₂ := fun α hα =>
    (Classical.choose_spec (Finset.mem_filter.mp hα).2).1
  have hP_dist : ∀ α hα,
      hammingDist (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (P_of α hα) ≤ e := fun α hα =>
    (Classical.choose_spec (Finset.mem_filter.mp hα).2).2
  -- Step 1: Row-wise CA on heavy rows `S_heavy`
  let A_row : D₁ → Finset F := fun i =>
    G.filter (fun α => ∃ hα : α ∈ G,
      hammingDist (fun j : I₂ => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (i, j))
                  (fun j : I₂ => P_of α hα (i, j)) ≤ e₂)
  let S_heavy : Finset D₁ := Finset.univ.filter (fun i : D₁ => ℓ * M₂ < (A_row i).card)
  have hheavy_ca : ∀ i : D₁, i ∈ S_heavy →
      ∃ Q : Fin (ℓ + 1) → (I₂ → F), (∀ r, Q r ∈ C₂) ∧
        (Finset.univ.filter (fun j : I₂ => ∃ r : Fin (ℓ + 1), U r (i, j) ≠ Q r j)).card ≤ e₂ := by
    intro i hi
    have hAi : ℓ * M₂ < (A_row i).card := (Finset.mem_filter.mp hi).2
    refine hC₂ (fun r j => U r (i, j)) ?_
    refine lt_of_lt_of_le hAi (Finset.card_le_card fun α hαA => ?_)
    rcases (Finset.mem_filter.mp hαA).2 with ⟨hα, hrowd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j => P_of α hα (i, j), (hP_mem α hα).1 i, ?_⟩
    have hrow_eq :
        (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • fun j : I₂ => U r (i, j)) =
        fun j : I₂ => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (i, j) := by
      ext j; simp
    rw [hrow_eq]; exact hrowd
  let Q_row : D₁ → Fin (ℓ + 1) → (I₂ → F) := fun i =>
    if hi : i ∈ S_heavy then Classical.choose (hheavy_ca i hi) else fun _ _ => 0
  have hQ_mem : ∀ i ∈ S_heavy, ∀ r, Q_row i r ∈ C₂ := fun i hi => by
    simp only [Q_row, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hheavy_ca i hi)).1
  let E_row : D₁ → Finset I₂ := fun i =>
    Finset.univ.filter (fun j : I₂ => ∃ r : Fin (ℓ + 1), U r (i, j) ≠ Q_row i r j)
  let t_row : D₁ → ℕ := fun i => (E_row i).card
  have ht_le : ∀ i ∈ S_heavy, t_row i ≤ e₂ := fun i hi => by
    simp only [t_row, E_row, Q_row, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hheavy_ca i hi)).2
  -- Step 2: Exclude `B_light` AND `B_cancel`!
  let B_light : Finset F := (Finset.univ \ S_heavy).biUnion A_row
  let B_cancel : Finset F :=
    S_heavy.biUnion (fun i => (E_row i).biUnion (fun j =>
      G.filter (fun α : F => ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * (U r (i, j) - Q_row i r j) = 0)))
  have hBlight_le : B_light.card ≤ (n₁ - S_heavy.card) * (ℓ * M₂) := by
    calc B_light.card
        ≤ ∑ i ∈ Finset.univ \ S_heavy, (A_row i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.univ \ S_heavy, (ℓ * M₂) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : i ∉ S_heavy := (Finset.mem_sdiff.mp hi).2
            simp only [S_heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
      _ = (Finset.univ \ S_heavy).card * (ℓ * M₂) := by simp
      _ = (n₁ - S_heavy.card) * (ℓ * M₂) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
  have hBcancel_le : B_cancel.card ≤ S_heavy.card * (ℓ * e₂) := by
    calc B_cancel.card
        ≤ ∑ i ∈ S_heavy, ((E_row i).biUnion (fun j =>
            G.filter (fun α : F => ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * (U r (i, j) - Q_row i r j) = 0))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ i ∈ S_heavy, (ℓ * e₂) := by
            refine Finset.sum_le_sum fun i hi => ?_
            calc ((E_row i).biUnion _).card
                ≤ ∑ j ∈ E_row i, (G.filter (fun α : F =>
                    ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * (U r (i, j) - Q_row i r j) = 0)).card :=
                    Finset.card_biUnion_le
              _ ≤ ∑ _j ∈ E_row i, ℓ := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    rcases (Finset.mem_filter.mp hj).2 with ⟨r, hr⟩
                    exact card_curve_zeros_le (fun r => U r (i, j) - Q_row i r j) ⟨r, sub_ne_zero.mpr hr⟩ G
              _ = t_row i * ℓ := by simp [t_row]
              _ ≤ e₂ * ℓ := Nat.mul_le_mul_right ℓ (ht_le i hi)
              _ = ℓ * e₂ := mul_comm _ _
      _ = S_heavy.card * (ℓ * e₂) := by simp
  let G' : Finset F := G \ (B_light ∪ B_cancel)
  have hG'_card : ℓ * (e₂ + 1) * max n₁ (e + 1) < G'.card := by
    have hB_le : (B_light ∪ B_cancel).card ≤ ℓ * (n₁ * max M₂ e₂) := by
      have hSheavy_le : S_heavy.card ≤ n₁ := by
        simpa [n₁] using Finset.card_le_univ S_heavy
      calc (B_light ∪ B_cancel).card
          ≤ B_light.card + B_cancel.card := Finset.card_union_le _ _
        _ ≤ (n₁ - S_heavy.card) * (ℓ * M₂) + S_heavy.card * (ℓ * e₂) := Nat.add_le_add hBlight_le hBcancel_le
        _ ≤ (n₁ - S_heavy.card) * (ℓ * max M₂ e₂) + S_heavy.card * (ℓ * max M₂ e₂) :=
              Nat.add_le_add
                (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left ℓ (le_max_left _ _)))
                (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left ℓ (le_max_right _ _)))
        _ = ((n₁ - S_heavy.card) + S_heavy.card) * (ℓ * max M₂ e₂) := by ring
        _ = n₁ * (ℓ * max M₂ e₂) := by rw [Nat.sub_add_cancel hSheavy_le]
        _ = ℓ * (n₁ * max M₂ e₂) := by ring
    have hdiff_ge : G.card - (B_light ∪ B_cancel).card ≤ G'.card := Finset.le_card_sdiff _ _
    have hthresh : ℓ * forneyGMDThreshold n₁ d₂ e M₂ =
        ℓ * (n₁ * max M₂ e₂) + ℓ * (e₂ + 1) * max n₁ (e + 1) := by
      unfold forneyGMDThreshold; ring
    omega
  -- Define `G_alpha α := {i ∈ S_heavy | row i P_α = ∑ r, α^r • Q_row i r}`
  let G_alpha : F → Finset D₁ := fun α =>
    S_heavy.filter (fun i : D₁ =>
      ∃ hα : α ∈ G, ∀ j : I₂, P_of α hα (i, j) = ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * Q_row i r j)
  have hG_alpha_sub : ∀ α ∈ G', G_alpha α ⊆ S_heavy := fun _ _ => Finset.filter_subset _ _
  -- Check the 3-case rowwise Hamming distance bound for every `α ∈ G'`!
  have hdist_sum : ∀ α ∈ G',
      ∑ i : D₁,
        (if i ∈ S_heavy then
          if i ∈ G_alpha α then 2 * t_row i else 2 * (d₂ - t_row i)
        else d₂) ≤ 2 * e := by
    intro α hα'
    have hα : α ∈ G := (Finset.mem_sdiff.mp hα').1
    have hnotB : α ∉ B_light ∪ B_cancel := (Finset.mem_sdiff.mp hα').2
    have hnotLight : α ∉ B_light := fun h => hnotB (Finset.mem_union_left _ h)
    have hnotCancel : α ∉ B_cancel := fun h => hnotB (Finset.mem_union_right _ h)
    have htot := hP_dist α hα
    rw [hammingDist_prod] at htot
    calc ∑ i : D₁,
          (if i ∈ S_heavy then
            if i ∈ G_alpha α then 2 * t_row i else 2 * (d₂ - t_row i)
          else d₂)
        ≤ ∑ i : D₁, 2 * hammingDist
            (fun j : I₂ => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (i, j))
            (fun j : I₂ => P_of α hα (i, j)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i ∈ S_heavy
          · simp only [hi, ↓reduceIte]
            -- First compute `hammingDist (row i U_α) (row i Q_i(α)) = t_row i` since `α ∉ B_cancel`!
            let rowU : I₂ → F := fun j => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (i, j)
            let rowQ : I₂ → F := ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • Q_row i r
            let rowP : I₂ → F := fun j => P_of α hα (i, j)
            have hUQ_eq : hammingDist rowU rowQ = t_row i := by
              change (Finset.univ.filter (fun j : I₂ => rowU j ≠ rowQ j)).card = (E_row i).card
              congr 1
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_row]
              constructor
              · intro hne
                by_contra hall
                push Not at hall
                apply hne
                simp only [rowU, rowQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                exact Finset.sum_congr rfl fun r _ => by rw [hall r]
              · intro hjE heq
                apply hnotCancel
                refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjE⟩
                · refine Finset.mem_filter.mpr ⟨hα, ?_⟩
                  have hsub := sub_eq_zero.mpr heq
                  simp only [rowU, rowQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    ← Finset.sum_sub_distrib, ← mul_sub] at hsub
                  exact hsub
            by_cases hiG : i ∈ G_alpha α
            · simp only [hiG, ↓reduceIte]
              rcases (Finset.mem_filter.mp hiG).2 with ⟨_, hPeq⟩
              have hPQ : rowP = rowQ := funext fun j => by
                simpa [rowP, rowQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hPeq j
              change 2 * t_row i ≤ 2 * hammingDist rowU rowP
              rw [hPQ, hUQ_eq]
            · simp only [hiG, ↓reduceIte]
              have hPQ_ne : rowP ≠ rowQ := by
                intro heq
                apply hiG
                refine Finset.mem_filter.mpr ⟨hi, hα, fun j => ?_⟩
                have := congr_fun heq j
                simpa [rowP, rowQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
              have hQ_code : rowQ ∈ C₂ :=
                C₂.sum_mem fun r _ => C₂.smul_mem _ (hQ_mem i hi r)
              have hdPQ : d₂ ≤ hammingDist rowP rowQ :=
                minDistGe_dist hdist₂ ((hP_mem α hα).1 i) hQ_code hPQ_ne
              have htri : hammingDist rowP rowQ ≤ hammingDist rowP rowU + hammingDist rowU rowQ :=
                hammingDist_triangle rowP rowU rowQ
              rw [hammingDist_comm rowP rowU, hUQ_eq] at htri
              change 2 * (d₂ - t_row i) ≤ 2 * hammingDist rowU rowP
              omega
          · simp only [hi, ↓reduceIte]
            have hnotA : α ∉ A_row i := fun hA =>
              hnotLight (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, hA⟩)
            have hgt : e₂ < hammingDist
                (fun j : I₂ => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (i, j))
                (fun j : I₂ => P_of α hα (i, j)) := by
              by_contra hle
              push Not at hle
              exact hnotA (Finset.mem_filter.mpr ⟨hα, hα, hle⟩)
            omega
      _ = 2 * ∑ i : D₁, hammingDist
            (fun j : I₂ => (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (i, j))
            (fun j : I₂ => P_of α hα (i, j)) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * e := Nat.mul_le_mul_left 2 htot
  -- Step 3 & Step 4: Parity layer-cake pigeonhole!
  rcases forney_layer_cake_pigeonhole hk₁D hd₂ he G' hG'_card S_heavy t_row ht_le
      G_alpha hG_alpha_sub hdist_sum with ⟨s_star, hk₁T, hG_star_card⟩
  let T_star := S_heavy.filter (fun i : D₁ => t_row i ≤ s_star.1)
  let G_star := G'.filter (fun α : F => 2 * (T_star \ G_alpha α).card < T_star.card - k₁ + 1)
  have hG_star_sub_G : G_star ⊆ G :=
    Finset.Subset.trans (Finset.filter_subset _ G') Finset.sdiff_subset
  -- Step 5: Column-wise punctured RS CA, zero-exception agreement, extension, averaging bound!
  exact forney_step5_reconstruct D₁ hk₁ C₂ U G_star hG_star_card
    (fun α hα => P_of α (hG_star_sub_G hα))
    (fun α hα => hP_mem α (hG_star_sub_G hα))
    (fun α hα => hP_dist α (hG_star_sub_G hα))
    T_star hk₁T Q_row G_alpha
    (fun α hα i hiG j => (Classical.choose_spec (Finset.mem_filter.mp hiG).2) j)
    (fun α hα => (Finset.mem_filter.mp hα).2)

/-- **FORNEY–GMD 2D LIFTING FOR AFFINE LINES:** -/
theorem tensorRS_forneyGMD_lineCA
    (D₁ : Finset F) {k₁ d₂ e M₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁D : k₁ ≤ D₁.card)
    (C₂ : Submodule F (I₂ → F)) (hd₂ : 1 ≤ d₂) (hdist₂ : MinDistGe C₂ d₂)
    (he : 2 * e < (D₁.card - k₁ + 1) * d₂)
    (hC₂ : HasLineCA C₂ ((d₂ - 1) / 2) M₂) :
    HasLineCA (tensorCode (rsCode D₁ k₁) C₂) e (forneyGMDThreshold D₁.card d₂ e M₂) := by
  rw [hasLineCA_iff_hasCurveCA_one]
  have hC₂' : HasCurveCA C₂ 1 ((d₂ - 1) / 2) (1 * M₂) := by
    simpa [hasLineCA_iff_hasCurveCA_one] using hC₂
  simpa using tensorRS_forneyGMD_curveCA D₁ hk₁ hk₁D C₂ hd₂ hdist₂ he hC₂'

/-- **FORNEY–GMD 2D LIFTING FOR ARBITRARY `s`-DIMENSIONAL AFFINE SUBSPACES**
(Threshold `forneyGMDThreshold * q^(s - 1)`, completely independent of `s`!): -/
theorem tensorRS_forneyGMD_affineCA
    (D₁ : Finset F) {k₁ d₂ e M₂ s : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁D : k₁ ≤ D₁.card)
    (C₂ : Submodule F (I₂ → F)) (hd₂ : 1 ≤ d₂) (hdist₂ : MinDistGe C₂ d₂)
    (he : 2 * e < (D₁.card - k₁ + 1) * d₂) (hs : 1 ≤ s)
    (hC₂ : HasLineCA C₂ ((d₂ - 1) / 2) M₂) :
    HasAffineCA (tensorCode (rsCode D₁ k₁) C₂) s e (forneyGMDThreshold D₁.card d₂ e M₂) :=
  hasAffineCA_of_hasLineCA
    (tensorCode_minDist (rsCode_minDist D₁ hk₁ hk₁D) hdist₂) he
    (le_trans (Nat.le_succ e) (e_add_one_le_forneyGMDThreshold D₁.card d₂ e M₂))
    (tensorRS_forneyGMD_lineCA D₁ hk₁ hk₁D C₂ hd₂ hdist₂ he hC₂) s hs

/-- **FORNEY–GMD 2D LIFTING FOR DIAMOND–POSEN LOGARITHMIC-RANDOMNESS TENSOR BATCHING**
(Threshold `ℓ * forneyGMDThreshold * q^(ℓ - 1)`!): -/
theorem tensorRS_forneyGMD_tensorBatchCA
    (D₁ : Finset F) {k₁ d₂ e M₂ ℓ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁D : k₁ ≤ D₁.card)
    (C₂ : Submodule F (I₂ → F)) (hd₂ : 1 ≤ d₂) (hdist₂ : MinDistGe C₂ d₂)
    (he : 2 * e < (D₁.card - k₁ + 1) * d₂) (hℓ : 1 ≤ ℓ)
    (hC₂ : HasLineCA C₂ ((d₂ - 1) / 2) M₂) :
    HasTensorBatchCA (tensorCode (rsCode D₁ k₁) C₂) ℓ e (forneyGMDThreshold D₁.card d₂ e M₂) :=
  hasTensorBatchCA_of_hasLineCA
    (tensorCode_minDist (rsCode_minDist D₁ hk₁ hk₁D) hdist₂) he
    (Or.inr (e_add_one_le_forneyGMDThreshold D₁.card d₂ e M₂))
    (tensorRS_forneyGMD_lineCA D₁ hk₁ hk₁D C₂ hd₂ hdist₂ he hC₂) ℓ hℓ

end ForneyGMDLifting

end TensorRSProximity
