import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal

/-!
# Jordan–Hölder Character Multiplicity vs. Eigenspace Dimension for Semisimple Representations

This module formalizes the exact verbatim `Occurs` predicate from `constantterm/gln`
(`Challenge.lean`, line 21822) and proves:

1. `occurs_eq_finrank_eigenspace_of_semisimple`: For any semisimple (completely reducible)
   representation `ρ : G →* GL (Fin r) E` over a field `E` and any character `χ : G → E`,
   if `Occurs ρ χ m` holds, then `m = Module.finrank E (eigenspace ρ χ)`.
2. `unipotent_occurs_two`, `unipotent_eigenspace_finrank_eq_one`, and
   `unipotent_not_semisimple`: Explicit 2-dimensional unipotent counterexample
   over `ℚ` proving `Occurs unipotentRep (fun _ => 1) 2` while
   `Module.finrank ℚ (eigenspace unipotentRep (fun _ => 1)) = 1 < 2`. This demonstrates
   formally that `constantterm/gln`'s `IsTateMultiplicity` alone does not equate the pole
   order `m` to `dim H²(X, ℚ_ℓ(1))^{G_F}` without Mumford–Tate reductivity (`openai/math`).

All proofs are 100% self-contained in Lean 4 with 0 `sorry` and standard axioms only.
-/

open Matrix Submodule
open scoped Classical

namespace AnalyticTate

section General

variable {G E : Type} [Group G] [Field E] {r : ℕ}

/-- Verbatim `Occurs` predicate from `constantterm/gln` (`Challenge.lean`, line 21822):
`m` is the Jordan–Hölder multiplicity of the 1-dimensional character `χ` in every
composition series of `ρ : G →* GL (Fin r) E`. -/
def Occurs (ρ : G →* GL (Fin r) E) (χ : G → E) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (W : ℕ → Submodule E (Fin r → E)), W 0 = ⊥ → W n = ⊤ →
    (∀ i < n, Minimal (fun U => W i < U ∧ ∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) (W (i + 1))) →
    m = Set.ncard {i | i < n ∧ ∀ g, ∀ v ∈ W (i + 1), (ρ g).val *ᵥ v - χ g • v ∈ W i}

/-- A submodule `U ≤ (Fin r → E)` is `ρ`-invariant. -/
def IsInvariant (ρ : G →* GL (Fin r) E) (U : Submodule E (Fin r → E)) : Prop :=
  ∀ g : G, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U

/-- Complete reducibility (semisimplicity) of `ρ : G →* GL (Fin r) E`:
every `ρ`-invariant submodule has a `ρ`-invariant complement. -/
def IsSemisimple (ρ : G →* GL (Fin r) E) : Prop :=
  ∀ U : Submodule E (Fin r → E), IsInvariant ρ U →
    ∃ V : Submodule E (Fin r → E), IsInvariant ρ V ∧ IsCompl U V

/-- The `χ`-eigenspace `{v | ∀ g, (ρ g) v = χ g • v}` as an `E`-submodule of `Fin r → E`. -/
def eigenspace (ρ : G →* GL (Fin r) E) (χ : G → E) : Submodule E (Fin r → E) where
  carrier := {v | ∀ g : G, (ρ g).val *ᵥ v = χ g • v}
  add_mem' {u v} hu hv g := by
    rw [Matrix.mulVec_add, hu g, hv g, smul_add]
  zero_mem' g := by
    rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' c v hv g := by
    rw [Matrix.mulVec_smul, hv g, smul_comm]

lemma eigenspace_isInvariant (ρ : G →* GL (Fin r) E) (χ : G → E) :
    IsInvariant ρ (eigenspace ρ χ) := by
  intro g v hv
  rw [hv g]
  exact (eigenspace ρ χ).smul_mem (χ g) hv

/-- Any subspace `W ≤ eigenspace ρ χ` is automatically `ρ`-invariant. -/
lemma le_eigenspace_isInvariant {ρ : G →* GL (Fin r) E} {χ : G → E}
    {W : Submodule E (Fin r → E)} (hW : W ≤ eigenspace ρ χ) :
    IsInvariant ρ W := by
  intro g v hv
  have hgv : (ρ g).val *ᵥ v = χ g • v := hW hv g
  rw [hgv]
  exact W.smul_mem (χ g) hv

/-- Extending a finite-dimensional `ρ`-invariant submodule `U` to `⊤` by a finite chain of
minimal `ρ`-invariant strict extensions (composition series starting from `U`). -/
lemma exists_composition_extension (ρ : G →* GL (Fin r) E) :
    ∀ (d : ℕ) (U : Submodule E (Fin r → E)), IsInvariant ρ U →
      r - Module.finrank E U ≤ d →
      ∃ (m : ℕ) (W : ℕ → Submodule E (Fin r → E)),
        W 0 = U ∧ W m = ⊤ ∧
        (∀ i ≤ m, IsInvariant ρ (W i)) ∧
        (∀ i < m, Minimal (fun V => W i < V ∧ IsInvariant ρ V) (W (i + 1))) := by
  intro d
  induction d with
  | zero =>
    intro U hU hd
    have hfin : Module.finrank E U = r := by
      have hle : Module.finrank E U ≤ r := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
      omega
    have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hfin)
    refine ⟨0, fun _ => U, rfl, htop, fun _ _ => hU, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ d ih =>
    intro U hU hd
    by_cases htop : U = ⊤
    · refine ⟨0, fun _ => U, rfl, htop, fun _ _ => hU, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · -- Pick a minimal `ρ`-invariant submodule strictly containing `U` by minimizing `finrank`.
      let S : Set ℕ := {k | ∃ V : Submodule E (Fin r → E), U < V ∧ IsInvariant ρ V ∧ Module.finrank E V = k}
      have hS_ne : S.Nonempty := ⟨r, ⊤, lt_top_iff_ne_top.mpr htop, fun _ _ _ => trivial,
        by simp⟩
      obtain ⟨V₀, hUV₀, hV₀_inv, hV₀_rank⟩ := Nat.find_spec hS_ne
      have hV₀_min : Minimal (fun V => U < V ∧ IsInvariant ρ V) V₀ := by
        refine ⟨⟨hUV₀, hV₀_inv⟩, ?_⟩
        intro V ⟨hUV, hV_inv⟩ hVV₀
        by_contra hnot
        have hlt : V < V₀ := lt_of_le_of_ne hVV₀ (fun h => hnot (h ▸ le_rfl))
        have hrank_lt : Module.finrank E V < Module.finrank E V₀ :=
          lt_of_le_of_ne (Submodule.finrank_mono hlt.le) (fun heq => hlt.ne (Submodule.eq_of_le_of_finrank_eq hlt.le heq))
        rw [hV₀_rank] at hrank_lt
        exact Nat.find_min hS_ne hrank_lt ⟨V, hUV, hV_inv, rfl⟩
      have hrank_inc : Module.finrank E U < Module.finrank E V₀ :=
        lt_of_le_of_ne (Submodule.finrank_mono hUV₀.le) (fun heq => hUV₀.ne (Submodule.eq_of_le_of_finrank_eq hUV₀.le heq))
      have hd' : r - Module.finrank E V₀ ≤ d := by omega
      obtain ⟨m', W', hW'0, hW'm, hW'_inv, hW'_min⟩ := ih V₀ hV₀_inv hd'
      let W : ℕ → Submodule E (Fin r → E) := fun i =>
        match i with
        | 0 => U
        | i + 1 => W' i
      refine ⟨m' + 1, W, rfl, hW'm, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hU
        | succ j => exact hW'_inv j (Nat.le_of_succ_le_succ hi)
      · intro i hi
        cases i with
        | zero =>
          simpa [W, hW'0] using hV₀_min
        | succ j =>
          exact hW'_min j (Nat.lt_of_succ_lt_succ hi)

/-- Climbing 1 dimension at a time through a basis of `eigenspace ρ χ`, producing a chain
`W 0 = ⊥ < W 1 < ... < W k = eigenspace ρ χ` of minimal `ρ`-invariant extensions. -/
lemma exists_eigenspace_flag (ρ : G →* GL (Fin r) E) (χ : G → E) :
    let k := Module.finrank E (eigenspace ρ χ)
    ∃ W : ℕ → Submodule E (Fin r → E),
      W 0 = ⊥ ∧ W k = eigenspace ρ χ ∧
      (∀ i < k, Minimal (fun V => W i < V ∧ IsInvariant ρ V) (W (i + 1))) ∧
      (∀ i < k, ∀ g, ∀ v ∈ W (i + 1), (ρ g).val *ᵥ v - χ g • v ∈ W i) := by
  intro k
  let b := Module.finBasis E (eigenspace ρ χ)
  let W : ℕ → Submodule E (Fin r → E) := fun i =>
    Submodule.span E {v : Fin r → E | ∃ j : Fin k, (j : ℕ) < i ∧ v = (b j : Fin r → E)}
  have hW_le : ∀ i, W i ≤ eigenspace ρ χ := by
    intro i
    rw [Submodule.span_le]
    rintro v ⟨j, _, rfl⟩
    exact (b j).property
  have hW0 : W 0 = ⊥ := by
    simp [W]
  have hWk : W k = eigenspace ρ χ := by
    apply le_antisymm (hW_le k)
    intro v hv
    have hmem : (⟨v, hv⟩ : eigenspace ρ χ) ∈ Submodule.span E (Set.range b) := by
      rw [b.span_eq]; trivial
    have hmap := Submodule.apply_mem_span_image_of_mem_span (eigenspace ρ χ).subtype hmem
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, j.isLt, rfl⟩
  have hW_step : ∀ i (hi : i < k), W (i + 1) = W i ⊔ Submodule.span E {(b ⟨i, hi⟩ : Fin r → E)} := by
    intro i hi
    dsimp only [W]
    rw [← Submodule.span_union]
    congr 1
    ext v
    change (∃ j : Fin k, (j : ℕ) < i + 1 ∧ v = (b j : Fin r → E)) ↔
      (∃ j : Fin k, (j : ℕ) < i ∧ v = (b j : Fin r → E)) ∨ v = (b ⟨i, hi⟩ : Fin r → E)
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl ⟨j, hlt, rfl⟩
      · right
        have hj_eq : j = ⟨i, hi⟩ := Fin.ext heq
        rw [hj_eq]
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨⟨i, hi⟩, Nat.lt_succ_self i, rfl⟩
  have hnot_mem : ∀ i (hi : i < k), (b ⟨i, hi⟩ : Fin r → E) ∉ W i := by
    intro i hi hmem
    -- Pull back the span membership into `eigenspace ρ χ` and use `b.linearIndependent`
    have hsub : W i ≤ Submodule.map (eigenspace ρ χ).subtype
        (Submodule.span E (b '' {j : Fin k | (j : ℕ) < i})) := by
      rw [Submodule.span_le]
      rintro v ⟨j, hj, rfl⟩
      exact ⟨b j, Submodule.subset_span ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨x, hx_span, hx_eq⟩ := hsub hmem
    have hx_b : x = b ⟨i, hi⟩ := Subtype.ext hx_eq
    rw [hx_b] at hx_span
    have hind := b.linearIndependent
    have hnot := LinearIndependent.notMem_span_image hind (s := {j : Fin k | (j : ℕ) < i})
      (by simp : (⟨i, hi⟩ : Fin k) ∉ {j : Fin k | (j : ℕ) < i})
    exact hnot hx_span
  refine ⟨W, hW0, hWk, ?_, ?_⟩
  · intro i hi
    have hlt : W i < W (i + 1) := by
      rw [hW_step i hi]
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      have hbi : (b ⟨i, hi⟩ : Fin r → E) ∈ W i := by
        rw [heq]
        exact (le_sup_right : Submodule.span E {(b ⟨i, hi⟩ : Fin r → E)} ≤ _)
          (Submodule.subset_span (Set.mem_singleton _))
      exact hnot_mem i hi hbi
    refine ⟨⟨hlt, le_eigenspace_isInvariant (hW_le (i + 1))⟩, ?_⟩
    intro V ⟨hWiV, _⟩ hVW
    -- Pick `x ∈ V \ W i`, write `x = w + c • b_i` (`c ≠ 0`), hence `b_i ∈ V` and `W (i+1) ≤ V`.
    have hbi_in_V : (b ⟨i, hi⟩ : Fin r → E) ∈ V := by
      have hex : ∃ x ∈ V, x ∉ W i := by
        by_contra hall
        push Not at hall
        exact hWiV.not_ge hall
      obtain ⟨x, hxV, hx_not⟩ := hex
      have hx_mem : x ∈ W i ⊔ Submodule.span E {(b ⟨i, hi⟩ : Fin r → E)} := by
        rw [← hW_step i hi]; exact hVW hxV
      obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hx_mem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hc : c ≠ 0 := by
        intro hc0; subst hc0; simp only [zero_smul, add_zero] at hx_not; exact hx_not hw
      have hcb : c • (b ⟨i, hi⟩ : Fin r → E) ∈ V := by
        have := V.sub_mem hxV (hWiV.le hw)
        simpa using this
      have := V.smul_mem c⁻¹ hcb
      rwa [inv_smul_smul₀ hc] at this
    rw [hW_step i hi]
    exact sup_le hWiV.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbi_in_V))
  · intro i hi g v hv
    have hgv : (ρ g).val *ᵥ v = χ g • v := hW_le (i + 1) hv g
    rw [hgv, sub_self]
    exact (W i).zero_mem

/-- **Main Linear-Algebraic Theorem (Semisimple Jordan–Hölder = Eigenspace Dimension):**
If `ρ : G →* GL (Fin r) E` is semisimple and `Occurs ρ χ m` (verbatim from `constantterm/gln`),
then `m = Module.finrank E (eigenspace ρ χ)`. -/
theorem occurs_eq_finrank_eigenspace_of_semisimple
    (ρ : G →* GL (Fin r) E) (χ : G → E) (m : ℕ)
    (hss : IsSemisimple ρ) (hocc : Occurs ρ χ m) :
    m = Module.finrank E (eigenspace ρ χ) := by
  let k := Module.finrank E (eigenspace ρ χ)
  obtain ⟨W₁, hW₁0, hW₁k, hW₁_min, hW₁_act⟩ := exists_eigenspace_flag ρ χ
  obtain ⟨m₂, W₂, hW₂0, hW₂top, hW₂_inv, hW₂_min⟩ :=
    exists_composition_extension ρ r (eigenspace ρ χ) (eigenspace_isInvariant ρ χ) (Nat.sub_le r _)
  let W : ℕ → Submodule E (Fin r → E) := fun i =>
    if i ≤ k then W₁ i else W₂ (i - k)
  have hW_eq_k : W k = eigenspace ρ χ := by simp only [W, le_refl, ↓reduceIte]; exact hW₁k
  have hW_ge_k : ∀ j, W (k + j) = W₂ j := by
    intro j
    cases j with
    | zero => simp only [Nat.add_zero, W, le_refl, ↓reduceIte, hW₂0]; exact hW₁k
    | succ j' =>
      have hgt : ¬ (k + (j' + 1) ≤ k) := by omega
      simp [W, hgt]
  have hW_mono : ∀ i < k + m₂, W i < W (i + 1) := by
    intro i hi
    by_cases hik : i < k
    · have h1 : i ≤ k := hik.le
      have h2 : i + 1 ≤ k := hik
      simpa [W, h1, h2] using (hW₁_min i hik).1.1
    · have hj : i = k + (i - k) := by omega
      have hj_lt : i - k < m₂ := by omega
      have h1 : W i = W₂ (i - k) := by
        conv_lhs => rw [hj]
        exact hW_ge_k (i - k)
      have h2 : W (i + 1) = W₂ (i - k + 1) := by
        have : i + 1 = k + (i - k + 1) := by omega
        rw [this]
        exact hW_ge_k (i - k + 1)
      rw [h1, h2]
      exact (hW₂_min (i - k) hj_lt).1.1
  have hW_min : ∀ i < k + m₂,
      Minimal (fun U => W i < U ∧ ∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) (W (i + 1)) := by
    intro i hi
    by_cases hik : i < k
    · have h1 : i ≤ k := hik.le
      have h2 : i + 1 ≤ k := hik
      simpa [W, h1, h2, IsInvariant] using hW₁_min i hik
    · have hj : i = k + (i - k) := by omega
      have hj_lt : i - k < m₂ := by omega
      have h1 : W i = W₂ (i - k) := by
        conv_lhs => rw [hj]
        exact hW_ge_k (i - k)
      have h2 : W (i + 1) = W₂ (i - k + 1) := by
        have : i + 1 = k + (i - k + 1) := by omega
        rw [this]
        exact hW_ge_k (i - k + 1)
      rw [h1, h2]
      simpa [IsInvariant] using hW₂_min (i - k) hj_lt
  have hW0 : W 0 = ⊥ := by simp [W, hW₁0]
  have hWtop : W (k + m₂) = ⊤ := by rw [hW_ge_k, hW₂top]
  have hm := hocc (k + m₂) W hW0 hWtop hW_min
  -- Show the counted set is EXACTLY `{i | i < k}`!
  have hset : {i | i < k + m₂ ∧ ∀ g, ∀ v ∈ W (i + 1), (ρ g).val *ᵥ v - χ g • v ∈ W i} =
      Set.Iio k := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · rintro ⟨hi_lt, hact⟩
      by_contra hge
      push Not at hge
      -- `i ≥ k`, so `eigenspace ρ χ = W k ≤ W i < W (i + 1)`
      have hWi_ge_eig : eigenspace ρ χ ≤ W i := by
        have hchain : ∀ a b, a ≤ b → b ≤ k + m₂ → W a ≤ W b := by
          intro a b hab hb
          induction hab with
          | refl => exact le_rfl
          | @step c hac ihc =>
            exact (ihc (Nat.le_of_succ_le hb)).trans (hW_mono c (Nat.lt_of_succ_le hb)).le
        rw [← hW_eq_k]
        exact hchain k i hge hi_lt.le
      have hWi_inv : IsInvariant ρ (W i) := by
        have hj : i = k + (i - k) := by omega
        rw [show W i = W₂ (i - k) by conv_lhs => rw [hj]; exact hW_ge_k (i - k)]
        exact hW₂_inv (i - k) (by omega)
      have hWi1_inv : IsInvariant ρ (W (i + 1)) := (hW_min i hi_lt).1.2
      -- By semisimplicity, take a `ρ`-invariant complement `C` of `W i` in `⊤`
      obtain ⟨C, hC_inv, hC_compl⟩ := hss (W i) hWi_inv
      -- Intersect `C` with `W (i + 1)` to get a nontrivial `ρ`-invariant complement of `W i` inside `W (i + 1)`
      have hlt : W i < W (i + 1) := hW_mono i hi_lt
      have hne_bot : W (i + 1) ⊓ C ≠ ⊥ := by
        intro hbot
        -- If `W (i + 1) ⊓ C = ⊥`, then `W (i + 1) ≤ W i` by modularity!
        have hle : W (i + 1) ≤ W i := by
          intro v hv
          have htop_mem : v ∈ W i ⊔ C := by rw [hC_compl.sup_eq_top]; trivial
          obtain ⟨w, hw, c, hc, rfl⟩ := Submodule.mem_sup.mp htop_mem
          have hc_in : c ∈ W (i + 1) := by
            have : w + c - w ∈ W (i + 1) := (W (i + 1)).sub_mem hv (hlt.le hw)
            simpa using this
          have hc_zero : c = 0 := by
            have : c ∈ W (i + 1) ⊓ C := ⟨hc_in, hc⟩
            rw [hbot] at this
            exact this
          simpa [hc_zero] using hw
        exact hlt.not_ge hle
      obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hu_eig : u ∈ eigenspace ρ χ := by
        intro g
        have hdiff_Wi : (ρ g).val *ᵥ u - χ g • u ∈ W i := hact g u hu_mem.1
        have hdiff_C : (ρ g).val *ᵥ u - χ g • u ∈ C :=
          C.sub_mem (hC_inv g u hu_mem.2) (C.smul_mem (χ g) hu_mem.2)
        have hzero : (ρ g).val *ᵥ u - χ g • u = 0 := by
          have : (ρ g).val *ᵥ u - χ g • u ∈ W i ⊓ C := ⟨hdiff_Wi, hdiff_C⟩
          rw [hC_compl.inf_eq_bot] at this
          exact this
        exact sub_eq_zero.mp hzero
      have hu_Wi : u ∈ W i := hWi_ge_eig hu_eig
      have hu_zero : u = 0 := by
        have : u ∈ W i ⊓ C := ⟨hu_Wi, hu_mem.2⟩
        rw [hC_compl.inf_eq_bot] at this
        exact this
      exact hu_ne hu_zero
    · intro hik
      refine ⟨by omega, ?_⟩
      have h1 : i ≤ k := hik.le
      have h2 : i + 1 ≤ k := hik
      simpa [W, h1, h2] using hW₁_act i hik
  rw [hm, hset, show Set.Iio k = (Finset.range k : Set ℕ) by ext x; simp,
    Set.ncard_coe_finset, Finset.card_range]

end General

section Counterexample

/-- Explicit 2×2 unipotent representation `n ↦ [[1, n], [0, 1]]` of `Multiplicative ℤ` over `ℚ`. -/
def unipotentMat (n : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, (n : ℚ); 0, 1]

lemma unipotentMat_mul (a b : ℤ) : unipotentMat (a + b) = unipotentMat a * unipotentMat b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentMat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma unipotentMat_zero : unipotentMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotentMat]

/-- The 2-dimensional unipotent representation `ρ_unip : Multiplicative ℤ →* GL (Fin 2) ℚ`. -/
def unipotentRep : Multiplicative ℤ →* GL (Fin 2) ℚ where
  toFun g :=
    { val := unipotentMat (Multiplicative.toAdd g)
      inv := unipotentMat (-(Multiplicative.toAdd g))
      val_inv := by rw [← unipotentMat_mul, add_neg_cancel, unipotentMat_zero]
      inv_val := by rw [← unipotentMat_mul, neg_add_cancel, unipotentMat_zero] }
  map_one' := by
    ext i j; simp [unipotentMat_zero]
  map_mul' a b := by
    ext i j; simp [unipotentMat_mul]

/-- The 1-eigenspace of `unipotentRep` is strictly 1-dimensional (`span {e₀}`),
even though its Jordan–Hölder multiplicity of the trivial character is 2. -/
theorem unipotent_eigenspace_finrank_eq_one :
    Module.finrank ℚ (eigenspace unipotentRep (fun _ => 1)) = 1 := by
  have heq : eigenspace unipotentRep (fun _ => 1) = Submodule.span ℚ {![1, 0]} := by
    apply le_antisymm
    · intro v hv
      have h1 := hv (Multiplicative.ofAdd (1 : ℤ))
      have h0 : v 1 = 0 := by
        have hcomp := congr_fun h1 0
        simp [unipotentRep, unipotentMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcomp
        linarith
      rw [Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i <;> simp [h0]
    · rw [Submodule.span_singleton_le_iff_mem]
      intro g
      ext i
      fin_cases i <;> simp [unipotentRep, unipotentMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact finrank_span_singleton (by intro h; have := congr_fun h 0; norm_num at this)

/-- `unipotentRep` is NOT semisimple: `span {![1, 0]}` is invariant but has no invariant complement. -/
theorem unipotent_not_semisimple : ¬ IsSemisimple unipotentRep := by
  intro hss
  let U : Submodule ℚ (Fin 2 → ℚ) := eigenspace unipotentRep (fun _ => 1)
  obtain ⟨V, hV_inv, hcompl⟩ := hss U (eigenspace_isInvariant _ _)
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    have hUtop : U = ⊤ := by simpa [hbot] using hcompl.sup_eq_top
    have h1 : Module.finrank ℚ U = 2 := by rw [hUtop, finrank_top, Module.finrank_fin_fun]
    have h2 : Module.finrank ℚ U = 1 := unipotent_eigenspace_finrank_eq_one
    omega
  obtain ⟨v, hv, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
  have hv1_ne : v 1 ≠ 0 := by
    intro hv1
    have hvU : v ∈ U := by
      intro g
      ext i
      fin_cases i <;> simp [unipotentRep, unipotentMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
    have : v ∈ U ⊓ V := ⟨hvU, hv⟩
    rw [hcompl.inf_eq_bot] at this
    exact hv_ne this
  -- `(ρ(1) v - v) = ![v 1, 0]` lies in BOTH `U` and `V`, contradiction!
  let w := (unipotentRep (Multiplicative.ofAdd (1 : ℤ))).val *ᵥ v - v
  have hwV : w ∈ V := V.sub_mem (hV_inv (Multiplicative.ofAdd (1 : ℤ)) v hv) hv
  have hw_eq : w = ![v 1, 0] := by
    ext i
    fin_cases i <;> simp [w, unipotentRep, unipotentMat, dotProduct, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail]
  have hwU : w ∈ U := by
    rw [hw_eq]
    intro g
    ext i
    fin_cases i <;> simp [unipotentRep, unipotentMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw_zero : w = 0 := by
    have : w ∈ U ⊓ V := ⟨hwU, hwV⟩
    rw [hcompl.inf_eq_bot] at this
    exact this
  rw [hw_eq] at hw_zero
  exact hv1_ne (by simpa using congr_fun hw_zero 0)

/-- Every composition series of `unipotentRep` has length 2 with `W 1 = eigenspace unipotentRep 1`,
so `Occurs unipotentRep (fun _ => 1) 2` holds verbatim while `finrank (eigenspace) = 1 < 2`. -/
theorem unipotent_occurs_two : Occurs unipotentRep (fun _ => 1) 2 := by
  intro n W hW0 hWn hmin
  -- Helper: any proper nontrivial invariant submodule of `unipotentRep` equals `U := eigenspace`.
  let U : Submodule ℚ (Fin 2 → ℚ) := eigenspace unipotentRep (fun _ => 1)
  have hU_eq : ∀ V : Submodule ℚ (Fin 2 → ℚ), ⊥ < V → V < ⊤ → IsInvariant unipotentRep V → V = U := by
    intro V hbot htop hV_inv
    have hrank_pos : 0 < Module.finrank ℚ V :=
      lt_of_le_of_ne (Nat.zero_le _) (fun h => hbot.ne' (Submodule.finrank_eq_zero.mp h.symm))
    have hrank_lt : Module.finrank ℚ V < 2 :=
      lt_of_le_of_ne (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le V)
        (fun h => htop.ne (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h)))
    have hrank1 : Module.finrank ℚ V = 1 := by omega
    -- Show `V ≤ U` (otherwise pick `v ∈ V` with `v 1 ≠ 0`, then `w = ρ(1)v - v = ![v 1, 0] ∈ V`
    -- is linearly independent of `v`, forcing `finrank V ≥ 2`, contradiction).
    have hVU : V ≤ U := by
      intro v hv
      by_cases hv1 : v 1 = 0
      · intro g; ext i
        fin_cases i <;> simp [unipotentRep, unipotentMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1]
      · let w := (unipotentRep (Multiplicative.ofAdd (1 : ℤ))).val *ᵥ v - v
        have hwV : w ∈ V := V.sub_mem (hV_inv (Multiplicative.ofAdd (1 : ℤ)) v hv) hv
        have hw_eq : w = ![v 1, 0] := by
          ext i; fin_cases i <;> simp [w, unipotentRep, unipotentMat, dotProduct, Fin.sum_univ_two,
            Matrix.vecHead, Matrix.vecTail]
        -- Since `V` has dim 1 and `w ≠ 0`, `span {w} = V`, so `v = c • w`, forcing `v 1 = 0`, contradiction!
        have hw_ne : w ≠ 0 := by
          intro h0; rw [hw_eq] at h0; exact hv1 (by simpa using congr_fun h0 0)
        have hspan_le : Submodule.span ℚ {w} ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwV)
        have hspan_eq : Submodule.span ℚ {w} = V :=
          Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hw_ne, hrank1])
        have hv_span : v ∈ Submodule.span ℚ {w} := hspan_eq.symm ▸ hv
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_span
        have h1 := congr_fun hc 1
        rw [hw_eq] at h1
        simp at h1
        exact absurd h1.symm hv1
    exact Submodule.eq_of_le_of_finrank_eq hVU (by rw [hrank1, unipotent_eigenspace_finrank_eq_one])
  -- Show `n = 2`, `W 1 = U`, `W 2 = ⊤`.
  have hn_ne0 : n ≠ 0 := by
    intro h0; subst h0
    have : (⊥ : Submodule ℚ (Fin 2 → ℚ)) = ⊤ := hW0.symm.trans hWn
    exact bot_ne_top this
  have hW1_gt : ⊥ < W 1 := by rw [← hW0]; exact (hmin 0 (Nat.pos_of_ne_zero hn_ne0)).1.1
  have hW1_inv : IsInvariant unipotentRep (W 1) := (hmin 0 (Nat.pos_of_ne_zero hn_ne0)).1.2
  have hW1_ne_top : W 1 ≠ ⊤ := by
    intro htop
    have hU_gt : W 0 < U := by
      rw [hW0]
      exact bot_lt_iff_ne_bot.mpr (fun h => by
        have h1 : Module.finrank ℚ U = 1 := unipotent_eigenspace_finrank_eq_one
        rw [h, finrank_bot] at h1; omega)
    have hle : W 1 ≤ U := (hmin 0 (Nat.pos_of_ne_zero hn_ne0)).2 ⟨hU_gt, eigenspace_isInvariant _ _⟩ (by rw [htop]; exact le_top)
    rw [htop] at hle
    have hUtop : U = ⊤ := top_unique hle
    have h1 : Module.finrank ℚ U = 1 := unipotent_eigenspace_finrank_eq_one
    rw [hUtop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  have hW1_eq : W 1 = U := hU_eq (W 1) hW1_gt (lt_top_iff_ne_top.mpr hW1_ne_top) hW1_inv
  have hn_gt1 : 1 < n := by
    by_contra hle; have hn1 : n = 1 := by omega
    rw [hn1] at hWn; exact hW1_ne_top hWn
  have hW2_gt : U < W 2 := by rw [← hW1_eq]; exact (hmin 1 hn_gt1).1.1
  have hW2_eq_top : W 2 = ⊤ := by
    by_contra hne
    have := hU_eq (W 2) (hW1_gt.trans (by rw [hW1_eq]; exact hW2_gt)) (lt_top_iff_ne_top.mpr hne) (hmin 1 hn_gt1).1.2
    exact hW2_gt.ne' this
  have hn_eq2 : n = 2 := by
    by_contra hne
    have hn_gt2 : 2 < n := by omega
    have hlt := (hmin 2 hn_gt2).1.1
    rw [hW2_eq_top] at hlt
    exact not_top_lt hlt
  subst hn_eq2
  -- Both quotients `W 1 / W 0 = U / ⊥` and `W 2 / W 1 = ⊤ / U` have trivial action!
  have hset : {i | i < 2 ∧ ∀ g, ∀ v ∈ W (i + 1), (unipotentRep g).val *ᵥ v - (1 : ℚ) • v ∈ W i} =
      (Finset.range 2 : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    constructor
    · exact fun h => h.1
    · intro hi
      refine ⟨hi, fun g v hv => ?_⟩
      interval_cases i
      · rw [hW1_eq] at hv
        have hgv := hv g
        simp only [one_smul] at hgv ⊢
        rw [hgv, sub_self]; exact (W 0).zero_mem
      · rw [hW1_eq]
        intro h
        ext j
        fin_cases j <;> simp [unipotentRep, unipotentMat, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  rw [hset, Set.ncard_coe_finset, Finset.card_range]

end Counterexample

end AnalyticTate
