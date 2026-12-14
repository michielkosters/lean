module

public import Mathlib

@[expose] public section

/-!
# Constant-Base $C_b^k$ Exact $k$-Hitting-Set Kernelization, Minimal-Transversal Support &
# Enumeration Bounds, and Constant-Base One-Sided Monotone $k$-DNF Compression

This module formalizes Family 379 (`Sunflower.lean`) — the Erdős–Rado sunflower conjecture
`OAI.ErdosRadoSunflower` — and derives three unconditional constant-base consequences:

1. **Exact $k$-Hitting-Set Kernelization (`exact_hittingSet_kernel_const_base`):**
   For every hitting-set budget $b \ge 1$, there exists a constant base $C \ge 1$ depending only
   on $b$ (independent of $k$, $|H|$, and the ground type $\alpha$) such that every $k$-uniform
   hypergraph $H$ admits a sub-hypergraph $H^* \subseteq H$ with $|H^*| \le C^k$ preserving all
   hitting sets of size $\le b$.
2. **Universal Minimal-Transversal Support & Enumeration Bounds
   (`minimal_hittingSet_support_kernel`, `minimal_hittingSet_union_card_le`,
   `minimal_hittingSet_count_le`):**
   Every minimal hitting set $T$ of $H$ of size $\le b$ is contained in $V^* = \bigcup H^*$,
   so the family $\mathcal{M}_b(H)$ of all minimal hitting sets of size $\le b$ is finite (even
   over infinite ground types $\alpha$), its union $U_b(H)$ has size $\le k \cdot C^k$, and by the
   Lubell–Yamamoto–Meshalkin (LYM) inequality on the antichain $\mathcal{M}_b(H)$ inside $V^*$,
   $|\mathcal{M}_b(H)| \le \binom{k \cdot C^k}{b} \le (k \cdot C^k)^b$ (for $k \ge 1$ or $H$
   nonempty, and $\max(1, \binom{k \cdot C^k}{b})$ in general).
3. **Constant-Base One-Sided Monotone $k$-DNF Compression
   (`monotone_kDNF_const_base_compression_biased`, `monotone_kDNF_const_base_compression`):**
   For every $r \ge 3$, there exists $B \ge 1$ depending only on $r$ such that every monotone
   $(\le k)$-DNF $F$ compresses to a monotone $(\le k)$-DNF $G$ with $|G| \le B^k$, zero false
   negatives ($F(x) = \mathrm{true} \implies G(x) = \mathrm{true}$), and one-sided false-positive
   error at most $\frac{|F|}{r - 1} (1 - p^k)^r$ under $\mathrm{Bernoulli}(p)^{\otimes n}$ for
   every $p \in [0, 1]$ (in particular, $\frac{|F|}{r - 1} (1 - 2^{-k})^r$ under the uniform
   distribution over $\{0, 1\}^n$).
-/

namespace TensorConsequences.SunflowerKernelization

open Finset

/-! ## Verbatim OAI Interface (`Sunflower.lean`) -/

/-- A finite set family `S` is a sunflower if there exists a core `K` such that every two distinct
members of `S` intersect precisely in `K`. -/
def IsSunflower {α : Type*} [DecidableEq α] (S : Finset (Finset α)) : Prop :=
  ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

namespace OAI

/-- Exact statement of the Erdős–Rado constant-base sunflower conjecture (`Sunflower.lean`):
for every `r ≥ 3`, there exists `C ≥ 1` (depending only on `r`) such that every `k`-uniform
finite set family `F` with `C ^ k < F.card` contains an `r`-petal sunflower `S ⊆ F`. -/
def ErdosRadoSunflower : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧ ∀ {α : Type*} [DecidableEq α] (k : ℕ)
    (F : Finset (Finset α)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
    ∃ S ⊆ F, S.card = r ∧ IsSunflower S

end OAI

/-! ## Part 1 — Constant-Base $C_b^k$ Exact $k$-Hitting-Set Kernelization -/

section HittingSetKernel

/-- `T` is a hitting set (transversal) of a hypergraph `H` if `T` intersects every edge `A ∈ H`. -/
def IsHittingSet {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ A ∈ H, (T ∩ A).Nonempty

lemma isHittingSet_mono {α : Type*} [DecidableEq α] {H₁ H₂ : Finset (Finset α)} {T : Finset α}
    (hsub : H₁ ⊆ H₂) (hhit : IsHittingSet H₂ T) : IsHittingSet H₁ T :=
  fun A hA => hhit A (hsub hA)

private lemma sunflower_erase_preserves_hittingSet {α : Type*} [DecidableEq α]
    {F S : Finset (Finset α)} {b : ℕ}
    (hSF : S ⊆ F) (hS_card : S.card = b + 2) (hSun : IsSunflower S)
    {A₀ : Finset α} (hA₀ : A₀ ∈ S) :
    ∀ T : Finset α, T.card ≤ b → (IsHittingSet (F.erase A₀) T ↔ IsHittingSet F T) := by
  intro T hTb
  constructor
  · intro hF' A hA
    by_cases hAA₀ : A = A₀
    · subst hAA₀
      rcases hSun with ⟨K, hK⟩
      have hS_erase_card : (S.erase A).card = b + 1 := by
        rw [card_erase_of_mem hA₀, hS_card]
        omega
      have hB_ex : (S.erase A).Nonempty := by
        rw [← card_pos, hS_erase_card]
        omega
      rcases hB_ex with ⟨B, hB⟩
      have hB_mem : B ∈ S := (mem_erase.mp hB).2
      have hBA : A ≠ B := (mem_erase.mp hB).1.symm
      have hKA : K ⊆ A := by
        rw [← hK A hA₀ B hB_mem hBA]
        exact inter_subset_left
      by_cases hTK : (T ∩ K).Nonempty
      · rcases hTK with ⟨x, hx⟩
        exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hKA (mem_inter.mp hx).2⟩⟩
      · exfalso
        have h_disj : ∀ P ∈ S.erase A, ∀ Q ∈ S.erase A, P ≠ Q →
            Disjoint (T ∩ (P \ K)) (T ∩ (Q \ K)) := by
          intro P hP Q hQ hPQ
          rw [disjoint_left]
          intro x hxP hxQ
          have hxP' := mem_sdiff.mp (mem_inter.mp hxP).2
          have hxQ' := mem_sdiff.mp (mem_inter.mp hxQ).2
          have hPKQ : P ∩ Q = K := hK P (mem_erase.mp hP).2 Q (mem_erase.mp hQ).2 hPQ
          have hxK : x ∈ K := by
            rw [← hPKQ]
            exact mem_inter.mpr ⟨hxP'.1, hxQ'.1⟩
          exact hxP'.2 hxK
        have h_each : ∀ P ∈ S.erase A, 1 ≤ (T ∩ (P \ K)).card := by
          intro P hP
          rw [one_le_card]
          have hP_F' : P ∈ F.erase A := mem_erase.mpr ⟨(mem_erase.mp hP).1, hSF (mem_erase.mp hP).2⟩
          rcases hF' P hP_F' with ⟨x, hx⟩
          have hxT : x ∈ T := (mem_inter.mp hx).1
          have hxP : x ∈ P := (mem_inter.mp hx).2
          have hxK : x ∉ K := by
            intro hxK
            exact hTK ⟨x, mem_inter.mpr ⟨hxT, hxK⟩⟩
          exact ⟨x, mem_inter.mpr ⟨hxT, mem_sdiff.mpr ⟨hxP, hxK⟩⟩⟩
        have h_sum_ge : b + 1 ≤ ∑ P ∈ S.erase A, (T ∩ (P \ K)).card := by
          calc
            b + 1 = (S.erase A).card := hS_erase_card.symm
            _ = ∑ _P ∈ S.erase A, 1 := by simp
            _ ≤ ∑ P ∈ S.erase A, (T ∩ (P \ K)).card := sum_le_sum h_each
        have h_sum_le : ∑ P ∈ S.erase A, (T ∩ (P \ K)).card ≤ T.card := by
          rw [← card_biUnion h_disj]
          refine card_le_card ?_
          intro x hx
          rcases mem_biUnion.mp hx with ⟨P, _, hxP⟩
          exact (mem_inter.mp hxP).1
        omega
    · exact hF' A (mem_erase.mpr ⟨hAA₀, hA⟩)
  · exact isHittingSet_mono (erase_subset A₀ F)

private lemma exact_hittingSet_kernel_aux
    {α : Type*} [DecidableEq α] {b C : ℕ}
    (hC : ∀ (k : ℕ) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card → ∃ S ⊆ F, S.card = b + 2 ∧ IsSunflower S) :
    ∀ (k : ℕ) (H F : Finset (Finset α)),
      (∀ A ∈ H, A.card = k) → F ⊆ H →
      (∀ T : Finset α, T.card ≤ b → (IsHittingSet F T ↔ IsHittingSet H T)) →
      ∃ H' ⊆ H, H'.card ≤ C ^ k ∧
        ∀ T : Finset α, T.card ≤ b → (IsHittingSet H' T ↔ IsHittingSet H T) := by
  intro k H F hHunif hFH hker
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    subst hcard
    by_cases hle : F.card ≤ C ^ k
    · exact ⟨F, hFH, hle, hker⟩
    · have hgt : C ^ k < F.card := Nat.lt_of_not_le hle
      have hFunif : ∀ A ∈ F, A.card = k := fun A hA => hHunif A (hFH hA)
      rcases hC k F hFunif hgt with ⟨S, hSF, hScard, hSun⟩
      have hSne : S.Nonempty := by
        rw [← card_pos, hScard]
        omega
      rcases hSne with ⟨A₀, hA₀⟩
      have hA₀F : A₀ ∈ F := hSF hA₀
      have hF'lt : (F.erase A₀).card < F.card := card_erase_lt_of_mem hA₀F
      have hF'H : F.erase A₀ ⊆ H := (erase_subset A₀ F).trans hFH
      have hF'ker : ∀ T : Finset α, T.card ≤ b → (IsHittingSet (F.erase A₀) T ↔ IsHittingSet H T) := by
        intro T hTb
        exact (sunflower_erase_preserves_hittingSet hSF hScard hSun hA₀ T hTb).trans (hker T hTb)
      exact ih (F.erase A₀).card hF'lt (F.erase A₀) hF'H hF'ker rfl

/-- **Part 1 — Constant-Base $C_b^k$ Exact $k$-Hitting-Set Kernelization:**
Assuming `OAI.ErdosRadoSunflower`, for every hitting-set budget `b ≥ 1`, there exists a constant
base `C ≥ 1` depending only on `b` (independent of `k`, `H.card`, and the ground type `α`) such
that every `k`-uniform hypergraph `H` admits a sub-hypergraph `H* ⊆ H` of size at most `C ^ k`
preserving all hitting sets of size `≤ b`. -/
theorem exact_hittingSet_kernel_const_base (hER : OAI.ErdosRadoSunflower.{u}) :
    ∀ b : ℕ, 1 ≤ b → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {α : Type u} [DecidableEq α] (k : ℕ) (H : Finset (Finset α)),
        (∀ A ∈ H, A.card = k) →
        ∃ H' ⊆ H, H'.card ≤ C ^ k ∧
          ∀ T : Finset α, T.card ≤ b → (IsHittingSet H' T ↔ IsHittingSet H T) := by
  intro b hb
  rcases hER (b + 2) (by omega) with ⟨C, hC1, hC⟩
  refine ⟨C, hC1, fun {α} _ k H hHunif => ?_⟩
  exact @exact_hittingSet_kernel_aux α _ b C (fun k F hF hgt => hC k F hF hgt)
    k H H hHunif Subset.rfl (fun _ _ => Iff.rfl)

end HittingSetKernel

/-! ## Part 2 — Universal Minimal-Transversal Support & Enumeration Bounds -/

section MinimalHittingSets

/-- `T` is a minimal hitting set (minimal transversal) of `H` if `T` hits `H` and no proper
subset of `T` hits `H`. -/
def IsMinimalHittingSet {α : Type*} [DecidableEq α]
    (H : Finset (Finset α)) (T : Finset α) : Prop :=
  IsHittingSet H T ∧ ∀ T' ⊂ T, ¬ IsHittingSet H T'

lemma minimalHittingSet_subset_support {α : Type*} [DecidableEq α]
    {H H' : Finset (Finset α)} {b : ℕ}
    (hsub : H' ⊆ H)
    (hker : ∀ T : Finset α, T.card ≤ b → (IsHittingSet H' T ↔ IsHittingSet H T))
    {T : Finset α} (hT : IsMinimalHittingSet H T) (hTb : T.card ≤ b) :
    T ⊆ H'.biUnion id := by
  set V : Finset α := H'.biUnion id
  set T' : Finset α := T ∩ V
  have hT'sub : T' ⊆ T := inter_subset_left
  have hT'b : T'.card ≤ b := (card_le_card hT'sub).trans hTb
  have hT'hitH' : IsHittingSet H' T' := by
    intro A hA
    have hAV : A ⊆ V := fun x hx => mem_biUnion.mpr ⟨A, hA, hx⟩
    rcases hT.1 A (hsub hA) with ⟨x, hx⟩
    have hxT : x ∈ T := (mem_inter.mp hx).1
    have hxA : x ∈ A := (mem_inter.mp hx).2
    exact ⟨x, mem_inter.mpr ⟨mem_inter.mpr ⟨hxT, hAV hxA⟩, hxA⟩⟩
  have hT'hitH : IsHittingSet H T' := (hker T' hT'b).mp hT'hitH'
  have hT'eq : T' = T := by
    by_contra hne
    exact hT.2 T' (Finset.ssubset_iff_subset_ne.mpr ⟨hT'sub, hne⟩) hT'hitH
  intro x hx
  rw [← hT'eq] at hx
  exact (mem_inter.mp hx).2

/-- Support-kernel formulation: every minimal hitting set of `H` of size `≤ b` is contained in a
universal vertex support `V` of size at most `k * C ^ k`. -/
theorem minimal_hittingSet_support_kernel (hER : OAI.ErdosRadoSunflower.{u}) :
    ∀ b : ℕ, 1 ≤ b → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {α : Type u} [DecidableEq α] (k : ℕ) (H : Finset (Finset α)),
        (∀ A ∈ H, A.card = k) →
        ∃ V : Finset α, V.card ≤ k * C ^ k ∧
          ∀ T : Finset α, IsMinimalHittingSet H T → T.card ≤ b → T ⊆ V := by
  intro b hb
  rcases exact_hittingSet_kernel_const_base hER b hb with ⟨C, hC1, hker⟩
  refine ⟨C, hC1, fun {α} _ k H hHunif => ?_⟩
  rcases hker k H hHunif with ⟨H', hH'sub, hH'card, hH'ker⟩
  refine ⟨H'.biUnion id, ?_, fun T hT hTb => minimalHittingSet_subset_support hH'sub hH'ker hT hTb⟩
  calc
    (H'.biUnion id).card ≤ ∑ A ∈ H', A.card := card_biUnion_le
    _ = ∑ _A ∈ H', k := sum_congr rfl fun A hA => hHunif A (hH'sub hA)
    _ = H'.card * k := by simp
    _ ≤ C ^ k * k := Nat.mul_le_mul_right k hH'card
    _ = k * C ^ k := Nat.mul_comm _ _

/-- **Part 2a — Universal Minimal-Transversal Support & Union Bound (`minimal_hittingSet_union_card_le`):**
For every `b ≥ 1`, there exists `C ≥ 1` depending only on `b` such that for any `k`-uniform
hypergraph `H` over any ground type `α` (possibly infinite), the family of minimal hitting sets of
size `≤ b` is finite, and their union has cardinality at most `k * C ^ k`. -/
theorem minimal_hittingSet_union_card_le (hER : OAI.ErdosRadoSunflower.{u}) :
    ∀ b : ℕ, 1 ≤ b → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {α : Type u} [DecidableEq α] (k : ℕ) (H : Finset (Finset α)),
        (∀ A ∈ H, A.card = k) →
        let M : Set (Finset α) := {T | IsMinimalHittingSet H T ∧ T.card ≤ b}
        let U : Set α := ⋃ T ∈ M, (T : Set α)
        M.Finite ∧ U.Finite ∧ U.ncard ≤ k * C ^ k := by
  intro b hb
  rcases minimal_hittingSet_support_kernel hER b hb with ⟨C, hC1, hsup⟩
  refine ⟨C, hC1, fun {α} _ k H hHunif => ?_⟩
  rcases hsup k H hHunif with ⟨V, hVcard, hVsub⟩
  have hMsub : {T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b} ⊆ (V.powerset : Set (Finset α)) := by
    intro T hT
    exact mem_coe.mpr (mem_powerset.mpr (hVsub T hT.1 hT.2))
  have hMfin : ({T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}).Finite :=
    V.powerset.finite_toSet.subset hMsub
  have hUsub : (⋃ T ∈ {T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}, (T : Set α)) ⊆ (V : Set α) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_coe] at hx
    rcases hx with ⟨T, ⟨hTmin, hTb⟩, hxT⟩
    exact mem_coe.mpr (hVsub T hTmin hTb hxT)
  have hUfin : (⋃ T ∈ {T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}, (T : Set α)).Finite :=
    V.finite_toSet.subset hUsub
  have hUncard :
      (⋃ T ∈ {T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}, (T : Set α)).ncard ≤ k * C ^ k := by
    calc
      (⋃ T ∈ {T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}, (T : Set α)).ncard
          ≤ (V : Set α).ncard := Set.ncard_le_ncard hUsub V.finite_toSet
      _ = V.card := Set.ncard_coe_finset V
      _ ≤ k * C ^ k := hVcard
  exact ⟨hMfin, hUfin, hUncard⟩

private lemma choose_le_choose_of_le_half {N r b : ℕ} (hrb : r ≤ b) (hbN : b ≤ N / 2) :
    N.choose r ≤ N.choose b := by
  induction b with
  | zero =>
    have hr0 : r = 0 := Nat.le_zero.mp hrb
    subst hr0
    rfl
  | succ b ih =>
    by_cases hre : r = b + 1
    · subst hre
      rfl
    · have hrb' : r ≤ b := Nat.le_of_lt_succ (lt_of_le_of_ne hrb hre)
      have hb_lt : b < N / 2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self b) hbN
      exact (ih hrb' (Nat.le_of_lt hb_lt)).trans (Nat.choose_le_succ_of_lt_half_left hb_lt)

private lemma antichain_card_le_choose_of_card_le {N b : ℕ}
    (𝒜 : Finset (Finset (Fin N)))
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin N))))
    (hcard : ∀ s ∈ 𝒜, s.card ≤ b)
    (hb : b ≤ N / 2) :
    𝒜.card ≤ N.choose b := by
  have hpos : (0 : ℚ) < (N.choose b : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hb.trans (Nat.div_le_self N 2)))
  have hlym : (∑ s ∈ 𝒜, (N.choose s.card : ℚ)⁻¹) ≤ 1 := by
    simpa [Fintype.card_fin] using
      (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) (𝒜 := 𝒜) h𝒜)
  have hbound : ∑ _s ∈ 𝒜, (N.choose b : ℚ)⁻¹ ≤ 1 := by
    calc
      ∑ _s ∈ 𝒜, (N.choose b : ℚ)⁻¹ ≤ ∑ s ∈ 𝒜, (N.choose s.card : ℚ)⁻¹ := by
        refine sum_le_sum fun s hs => ?_
        have hs_pos : (0 : ℚ) < (N.choose s.card : ℚ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (s.card_le_univ.trans_eq (Fintype.card_fin N)))
        rw [inv_le_inv₀ hpos hs_pos]
        exact_mod_cast choose_le_choose_of_le_half (hcard s hs) hb
      _ ≤ 1 := hlym
  rw [sum_const, nsmul_eq_mul, mul_inv_le_iff₀ hpos, one_mul] at hbound
  exact_mod_cast hbound

private lemma count_minimal_hittingSet_le_choose {α : Type*} [DecidableEq α]
    {H : Finset (Finset α)} {V : Finset α} {N b : ℕ}
    (hVsub : ∀ T : Finset α, IsMinimalHittingSet H T → T.card ≤ b → T ⊆ V)
    (hVN : V.card ≤ N) (hb : b ≤ N / 2) :
    ({T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}).Finite ∧
      ({T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}).ncard ≤ N.choose b := by
  classical
  let 𝒜 : Finset (Finset α) := V.powerset.filter fun T => IsMinimalHittingSet H T ∧ T.card ≤ b
  have h𝒜_eq : (𝒜 : Set (Finset α)) = {T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b} := by
    ext T
    simp only [mem_coe, 𝒜, mem_filter, mem_powerset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hVsub T h.1 h.2, h⟩⟩
  have hfin : ({T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b}).Finite := by
    rw [← h𝒜_eq]
    exact 𝒜.finite_toSet
  refine ⟨hfin, ?_⟩
  rw [← h𝒜_eq, Set.ncard_coe_finset]
  let e : {x : α // x ∈ V} ↪ Fin N :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe V)).toEmbedding.trans (Fin.castLEEmb hVN)
  let emb : Finset {x : α // x ∈ V} ↪ Finset (Fin N) := (Finset.mapEmbedding e).toEmbedding
  let 𝒜₀ : Finset (Finset {x : α // x ∈ V}) := 𝒜.attach.image fun T => T.1.subtype (· ∈ V)
  let 𝒜' : Finset (Finset (Fin N)) := 𝒜₀.map emb
  have hcard_eq : 𝒜.card = 𝒜'.card := by
    rw [card_map]
    dsimp only [𝒜₀]
    refine card_attach.symm.trans (card_image_of_injOn ?_).symm
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have hT₁V : T₁.1 ⊆ V := mem_powerset.mp (mem_filter.mp T₁.2).1
    have hT₂V : T₂.1 ⊆ V := mem_powerset.mp (mem_filter.mp T₂.2).1
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hx' : (⟨x, hT₁V hx⟩ : {x : α // x ∈ V}) ∈ T₁.1.subtype (· ∈ V) :=
        mem_subtype.mpr hx
      rw [heq] at hx'
      exact mem_subtype.mp hx'
    · intro hx
      have hx' : (⟨x, hT₂V hx⟩ : {x : α // x ∈ V}) ∈ T₂.1.subtype (· ∈ V) :=
        mem_subtype.mpr hx
      rw [← heq] at hx'
      exact mem_subtype.mp hx'
  have h𝒜_anti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset α)) := by
    intro T₁ hT₁ T₂ hT₂ hne hsub
    have hT₁_hit : IsHittingSet H T₁ := (mem_filter.mp (mem_coe.mp hT₁)).2.1.1
    have hT₂_min : IsMinimalHittingSet H T₂ := (mem_filter.mp (mem_coe.mp hT₂)).2.1
    exact hT₂_min.2 T₁ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hT₁_hit
  have h𝒜'_anti : IsAntichain (· ⊆ ·) (𝒜' : Set (Finset (Fin N))) := by
    intro s₁ hs₁ s₂ hs₂ hne hsub
    simp only [mem_coe, 𝒜', mem_map, 𝒜₀, mem_image, mem_attach, true_and, Subtype.exists] at hs₁ hs₂
    rcases hs₁ with ⟨U₁, ⟨T₁, hT₁, rfl⟩, rfl⟩
    rcases hs₂ with ⟨U₂, ⟨T₂, hT₂, rfl⟩, rfl⟩
    have hT₁₂_ne : T₁ ≠ T₂ := by
      intro h
      subst h
      exact hne rfl
    have hT₁V : T₁ ⊆ V := mem_powerset.mp (mem_filter.mp hT₁).1
    have hT₂V : T₂ ⊆ V := mem_powerset.mp (mem_filter.mp hT₂).1
    have hT₁₂_sub : T₁ ⊆ T₂ := by
      intro x hx
      have hx₁ : e ⟨x, hT₁V hx⟩ ∈ emb (T₁.subtype (· ∈ V)) := by
        simp only [emb, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, mem_map]
        exact ⟨⟨x, hT₁V hx⟩, mem_subtype.mpr hx, rfl⟩
      have hx₂ := hsub hx₁
      simp only [emb, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, mem_map] at hx₂
      rcases hx₂ with ⟨y, hy, hy_eq⟩
      have hxy : y = ⟨x, hT₁V hx⟩ := e.injective hy_eq
      rw [hxy] at hy
      exact mem_subtype.mp hy
    exact h𝒜_anti (mem_coe.mpr hT₁) (mem_coe.mpr hT₂) hT₁₂_ne hT₁₂_sub
  have h𝒜'_card_le : ∀ s ∈ 𝒜', s.card ≤ b := by
    intro s hs
    simp only [𝒜', mem_map, 𝒜₀, mem_image, mem_attach, true_and, Subtype.exists] at hs
    rcases hs with ⟨U, ⟨T, hT, rfl⟩, rfl⟩
    have hTb : T.card ≤ b := (mem_filter.mp hT).2.2
    simp only [emb, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, card_map]
    have hsub_card : (T.subtype (· ∈ V)).card ≤ T.card := by
      rw [← card_map (Function.Embedding.subtype (· ∈ V))]
      exact card_le_card fun x hx => by
        rcases mem_map.mp hx with ⟨y, hy, rfl⟩
        exact mem_subtype.mp hy
    exact hsub_card.trans hTb
  rw [hcard_eq]
  exact antichain_card_le_choose_of_card_le 𝒜' h𝒜'_anti h𝒜'_card_le hb

/-- **Part 2b — Universal Minimal-Transversal Enumeration Bound (`minimal_hittingSet_count_le`):**
For every `b ≥ 1`, there exists `C ≥ 1` depending only on `b` such that for every `k`-uniform
hypergraph `H` (with `1 ≤ k` or `H.Nonempty`) over any ground type `α` (possibly infinite), the
number of minimal hitting sets of `H` of size `≤ b` is finite and at most
`(k * C ^ k).choose b ≤ (k * C ^ k) ^ b`.
(Note: for `k = 0` and `H = ∅`, `{∅}` is the unique minimal hitting set of size `≤ b`, so its count
is `1`, whereas `(0 * C ^ 0).choose b = 0`; see `minimal_hittingSet_count_le_all` for the fully
unrestricted statement with `max 1`.) -/
theorem minimal_hittingSet_count_le (hER : OAI.ErdosRadoSunflower.{u}) :
    ∀ b : ℕ, 1 ≤ b → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {α : Type u} [DecidableEq α] (k : ℕ) (H : Finset (Finset α)),
        (∀ A ∈ H, A.card = k) → (1 ≤ k ∨ H.Nonempty) →
        let M : Set (Finset α) := {T | IsMinimalHittingSet H T ∧ T.card ≤ b}
        M.Finite ∧ M.ncard ≤ (k * C ^ k).choose b ∧ M.ncard ≤ (k * C ^ k) ^ b := by
  intro b hb
  rcases minimal_hittingSet_support_kernel hER b hb with ⟨C₀, hC₀1, hsup⟩
  let C : ℕ := max C₀ (2 * b)
  refine ⟨C, le_trans hC₀1 (le_max_left _ _), fun {α} _ k H hHunif hkH => ?_⟩
  rcases hkH with hk | hHne
  · rcases hsup k H hHunif with ⟨V, hVcard, hVsub⟩
    have hVN : V.card ≤ k * C ^ k := by
      refine hVcard.trans (Nat.mul_le_mul_left k ?_)
      exact Nat.pow_le_pow_left (le_max_left C₀ (2 * b)) k
    have hb_half : b ≤ (k * C ^ k) / 2 := by
      have h2b_C : 2 * b ≤ C := le_max_right C₀ (2 * b)
      have hC_Ck : C ≤ C ^ k := Nat.le_self_pow (Nat.ne_of_gt hk) C
      have hCk_kCk : C ^ k ≤ k * C ^ k := Nat.le_mul_of_pos_left (C ^ k) hk
      have h2b_N : 2 * b ≤ k * C ^ k := h2b_C.trans (hC_Ck.trans hCk_kCk)
      omega
    rcases count_minimal_hittingSet_le_choose hVsub hVN hb_half with ⟨hfin, hcount⟩
    exact ⟨hfin, hcount, hcount.trans (Nat.choose_le_pow _ _)⟩
  · by_cases hk0 : k = 0
    · subst hk0
      rcases hHne with ⟨A, hA⟩
      have hA0 : A = ∅ := card_eq_zero.mp (hHunif A hA)
      subst hA0
      have hM_empty : {T : Finset α | IsMinimalHittingSet H T ∧ T.card ≤ b} = ∅ := by
        ext T
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hhit, _⟩, _⟩
        rcases hhit ∅ hA with ⟨x, hx⟩
        simp at hx
      rw [hM_empty]
      exact ⟨Set.finite_empty, by simp, by simp⟩
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rcases hsup k H hHunif with ⟨V, hVcard, hVsub⟩
      have hVN : V.card ≤ k * C ^ k := by
        refine hVcard.trans (Nat.mul_le_mul_left k ?_)
        exact Nat.pow_le_pow_left (le_max_left C₀ (2 * b)) k
      have hb_half : b ≤ (k * C ^ k) / 2 := by
        have h2b_C : 2 * b ≤ C := le_max_right C₀ (2 * b)
        have hC_Ck : C ≤ C ^ k := Nat.le_self_pow (Nat.ne_of_gt hk) C
        have hCk_kCk : C ^ k ≤ k * C ^ k := Nat.le_mul_of_pos_left (C ^ k) hk
        have h2b_N : 2 * b ≤ k * C ^ k := h2b_C.trans (hC_Ck.trans hCk_kCk)
        omega
      rcases count_minimal_hittingSet_le_choose hVsub hVN hb_half with ⟨hfin, hcount⟩
      exact ⟨hfin, hcount, hcount.trans (Nat.choose_le_pow _ _)⟩

/-- Unrestricted version of `minimal_hittingSet_count_le` covering `k = 0, H = ∅` as well. -/
theorem minimal_hittingSet_count_le_all (hER : OAI.ErdosRadoSunflower.{u}) :
    ∀ b : ℕ, 1 ≤ b → ∃ C : ℕ, 1 ≤ C ∧
      ∀ {α : Type u} [DecidableEq α] (k : ℕ) (H : Finset (Finset α)),
        (∀ A ∈ H, A.card = k) →
        let M : Set (Finset α) := {T | IsMinimalHittingSet H T ∧ T.card ≤ b}
        M.Finite ∧ M.ncard ≤ max 1 ((k * C ^ k).choose b) ∧ M.ncard ≤ max 1 ((k * C ^ k) ^ b) := by
  intro b hb
  rcases minimal_hittingSet_count_le hER b hb with ⟨C, hC1, hcnt⟩
  refine ⟨C, hC1, fun {α} _ k H hHunif => ?_⟩
  by_cases hcond : 1 ≤ k ∨ H.Nonempty
  · rcases hcnt k H hHunif hcond with ⟨hfin, h1, h2⟩
    exact ⟨hfin, h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩
  · push Not at hcond
    have hk0 : k = 0 := by omega
    have hH0 : H = ∅ := hcond.2
    subst hk0 hH0
    have hM_sing : {T : Finset α | IsMinimalHittingSet (∅ : Finset (Finset α)) T ∧ T.card ≤ b} =
        {(∅ : Finset α)} := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, hmin⟩, _⟩
        by_contra hTne
        have hTss : ∅ ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset T, fun h => hTne h.symm⟩
        exact hmin ∅ hTss (fun A hA => by simp at hA)
      · rintro rfl
        refine ⟨⟨fun A hA => by simp at hA, fun T' hT' => ?_⟩, by simp⟩
        exact absurd hT' (not_ssubset_empty T')
    rw [hM_sing]
    exact ⟨Set.finite_singleton ∅, by simp, by simp⟩

end MinimalHittingSets

/-! ## Part 3 — Constant-Base One-Sided Monotone $k$-DNF Compression -/

section MonotoneDNFCompression

/-- Evaluate a monotone DNF `F` (a finite set of positive monomials/clauses `A ⊆ Fin n`) on a
Boolean assignment `x : Fin n → Bool`. -/
def evalMonotoneDNF {n : ℕ} (F : Finset (Finset (Fin n))) (x : Fin n → Bool) : Bool :=
  decide (∃ A ∈ F, ∀ i ∈ A, x i = true)

/-- Product `Bernoulli(p)^n` weight of a Boolean assignment `x : Fin n → Bool`. -/
noncomputable def bernoulliWeight {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then p else 1 - p

lemma bernoulliWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin n → Bool) :
    0 ≤ bernoulliWeight p x := by
  refine prod_nonneg fun i _ => ?_
  by_cases hx : x i = true
  · simp [hx, hp0]
  · simp [hx, sub_nonneg.mpr hp1]

lemma bernoulliWeight_half {n : ℕ} (x : Fin n → Bool) :
    bernoulliWeight (1 / 2 : ℝ) x = (1 / 2 : ℝ) ^ n := by
  have hconst : ∀ i : Fin n, (if x i = true then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
    intro i
    cases x i <;> norm_num
  simp only [bernoulliWeight, hconst, prod_const, card_fin]

private def splitBoolEquiv {n : ℕ} (P : Finset (Fin n)) :
    (Fin n → Bool) ≃ ({i : Fin n // i ∈ P} → Bool) × ({i : Fin n // i ∉ P} → Bool) where
  toFun x := (fun i => x i.1, fun i => x i.1)
  invFun p i := if hi : i ∈ P then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv x := by
    ext i
    by_cases hi : i ∈ P
    · simp [hi]
    · simp [hi]
  right_inv p := by
    ext ⟨i, hi⟩ <;> simp [hi]

private lemma sum_mul_split {n : ℕ} (P : Finset (Fin n)) (h1 h2 : (Fin n → Bool) → ℝ)
    (hh1 : ∀ x y, (∀ i ∈ P, x i = y i) → h1 x = h1 y)
    (hh2 : ∀ x y, (∀ i ∉ P, x i = y i) → h2 x = h2 y) :
    ∑ x : Fin n → Bool, h1 x * h2 x =
      (∑ y : {i : Fin n // i ∈ P} → Bool,
        h1 (fun i => if hi : i ∈ P then y ⟨i, hi⟩ else false)) *
      (∑ z : {i : Fin n // i ∉ P} → Bool,
        h2 (fun i => if hi : i ∈ P then false else z ⟨i, hi⟩)) := by
  have heq : ∀ x : Fin n → Bool,
      h1 x * h2 x =
        h1 (fun i => if hi : i ∈ P then (splitBoolEquiv P x).1 ⟨i, hi⟩ else false) *
        h2 (fun i => if hi : i ∈ P then false else (splitBoolEquiv P x).2 ⟨i, hi⟩) := by
    intro x
    congr 1
    · exact hh1 x _ fun i hi => by simp [splitBoolEquiv, hi]
    · exact hh2 x _ fun i hi => by simp [splitBoolEquiv, hi]
  simp_rw [heq]
  have hsum_eq :
      (∑ x : Fin n → Bool,
        h1 (fun i => if hi : i ∈ P then (splitBoolEquiv P x).1 ⟨i, hi⟩ else false) *
        h2 (fun i => if hi : i ∈ P then false else (splitBoolEquiv P x).2 ⟨i, hi⟩)) =
      ∑ p : ({i : Fin n // i ∈ P} → Bool) × ({i : Fin n // i ∉ P} → Bool),
        h1 (fun i => if hi : i ∈ P then p.1 ⟨i, hi⟩ else false) *
        h2 (fun i => if hi : i ∈ P then false else p.2 ⟨i, hi⟩) :=
    Fintype.sum_equiv (splitBoolEquiv P) _ _ fun _ => rfl
  rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]

private lemma sum_bool_prod_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ y : ι → Bool, ∏ i : ι, if y i then p else 1 - p) = 1 := by
  have h := (Fintype.prod_sum (fun (_i : ι) (b : Bool) => if b = true then p else 1 - p)).symm
  simpa using h

private lemma sum_bool_prod_true {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ y : ι → Bool, ∏ i : ι, if y i then p else 0) = p ^ Fintype.card ι := by
  have h := (Fintype.prod_sum (fun (_i : ι) (b : Bool) => if b = true then p else 0)).symm
  simpa using h

private noncomputable def restWeight {n : ℕ} (p : ℝ) (U : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ Finset.univ \ U, (if x i then p else 1 - p)

private lemma restWeight_split {n : ℕ} (p : ℝ) {U P : Finset (Fin n)} (hdisj : Disjoint U P)
    (x : Fin n → Bool) :
    restWeight p U x = (∏ i ∈ P, if x i then p else 1 - p) * restWeight p (U ∪ P) x := by
  unfold restWeight
  have hpart : Finset.univ \ U = P ∪ (Finset.univ \ (U ∪ P)) := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    constructor
    · intro hiU
      by_cases hiP : i ∈ P
      · exact Or.inl hiP
      · exact Or.inr (not_or.mpr ⟨hiU, hiP⟩)
    · rintro (hiP | hnot)
      · exact disjoint_right.mp hdisj hiP
      · exact (not_or.mp hnot).1
  have hdisj' : Disjoint P (Finset.univ \ (U ∪ P)) := by
    rw [disjoint_left]
    intro i hiP hi
    exact (mem_sdiff.mp hi).2 (mem_union_right U hiP)
  rw [hpart, prod_union hdisj']

private lemma sum_block_factor {n : ℕ} (p : ℝ) {U P : Finset (Fin n)} (hdisj : Disjoint U P)
    (f : (Fin n → Bool) → ℝ)
    (hf : ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y) :
    ∑ x : Fin n → Bool,
      (f x * ((∏ i ∈ P, if x i then p else 1 - p) - (∏ i ∈ P, if x i then p else 0))) *
        restWeight p (U ∪ P) x =
      (1 - p ^ P.card) * ∑ x : Fin n → Bool, f x * restWeight p U x := by
  have hg_dep : ∀ (x y : Fin n → Bool), (∀ i ∈ P, x i = y i) →
      ((∏ i ∈ P, if x i then p else 1 - p) - (∏ i ∈ P, if x i then p else 0)) =
      ((∏ i ∈ P, if y i then p else 1 - p) - (∏ i ∈ P, if y i then p else 0)) := by
    intro x y hxy
    congr 1 <;> exact prod_congr rfl fun i hi => by rw [hxy i hi]
  have hf_rest_dep : ∀ (x y : Fin n → Bool), (∀ i ∉ P, x i = y i) →
      f x * restWeight p (U ∪ P) x = f y * restWeight p (U ∪ P) y := by
    intro x y hxy
    congr 1
    · exact hf x y fun i hiU => hxy i (disjoint_left.mp hdisj hiU)
    · exact prod_congr rfl fun i hi => by
        rw [hxy i]
        exact fun hiP => (mem_sdiff.mp hi).2 (mem_union_right U hiP)
  have h_rearr : ∀ x : Fin n → Bool,
      (f x * ((∏ i ∈ P, if x i then p else 1 - p) - (∏ i ∈ P, if x i then p else 0))) *
        restWeight p (U ∪ P) x =
      ((∏ i ∈ P, if x i then p else 1 - p) - (∏ i ∈ P, if x i then p else 0)) *
        (f x * restWeight p (U ∪ P) x) := fun x => by ring
  simp_rw [h_rearr]
  rw [sum_mul_split P _ _ hg_dep hf_rest_dep]
  have hfull_dep : ∀ (x y : Fin n → Bool), (∀ i ∈ P, x i = y i) →
      (∏ i ∈ P, if x i then p else 1 - p) = (∏ i ∈ P, if y i then p else 1 - p) := by
    intro x y hxy
    exact prod_congr rfl fun i hi => by rw [hxy i hi]
  have h_rearr2 : ∀ x : Fin n → Bool,
      f x * restWeight p U x =
        (∏ i ∈ P, if x i then p else 1 - p) * (f x * restWeight p (U ∪ P) x) := by
    intro x
    rw [restWeight_split p hdisj x]
    ring
  simp_rw [h_rearr2]
  rw [sum_mul_split P _ _ hfull_dep hf_rest_dep]
  have hsum_full :
      (∑ y : {i : Fin n // i ∈ P} → Bool,
        ∏ i ∈ P, if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 1 - p) = 1 := by
    have hprod : ∀ y : {i : Fin n // i ∈ P} → Bool,
        (∏ i ∈ P, if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 1 - p) =
        ∏ i : {i : Fin n // i ∈ P}, if y i then p else 1 - p := by
      intro y
      rw [← P.prod_coe_sort fun i => if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 1 - p]
      exact prod_congr rfl fun i _ => by simp [i.2]
    simp_rw [hprod]
    exact sum_bool_prod_bernoulli p
  have hsum_true :
      (∑ y : {i : Fin n // i ∈ P} → Bool,
        ∏ i ∈ P, if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 0) = p ^ P.card := by
    have hprod : ∀ y : {i : Fin n // i ∈ P} → Bool,
        (∏ i ∈ P, if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 0) =
        ∏ i : {i : Fin n // i ∈ P}, if y i then p else 0 := by
      intro y
      rw [← P.prod_coe_sort fun i => if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 0]
      exact prod_congr rfl fun i _ => by simp [i.2]
    simp_rw [hprod]
    rw [sum_bool_prod_true p, Fintype.card_coe]
  have hsum_diff :
      (∑ y : {i : Fin n // i ∈ P} → Bool,
        ((∏ i ∈ P, if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 1 - p) -
         (∏ i ∈ P, if (if hi : i ∈ P then y ⟨i, hi⟩ else false) then p else 0))) = 1 - p ^ P.card := by
    rw [sum_sub_distrib, hsum_full, hsum_true]
  rw [hsum_diff, hsum_full, one_mul]

private lemma sum_core_petals_aux {n : ℕ} (p : ℝ) (K : Finset (Fin n)) :
    ∀ S : Finset (Finset (Fin n)),
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ K) ∩ (B \ K) = ∅) →
      ∑ x : Fin n → Bool,
        (∏ i ∈ K, if x i then p else 0) *
        (∏ A ∈ S, ((∏ i ∈ A \ K, if x i then p else 1 - p) -
          (∏ i ∈ A \ K, if x i then p else 0))) *
        restWeight p (K ∪ S.biUnion fun A => A \ K) x =
      p ^ K.card * ∏ A ∈ S, (1 - p ^ (A \ K).card) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [biUnion_empty, union_empty, prod_empty, mul_one]
    have hk_dep : ∀ (x y : Fin n → Bool), (∀ i ∈ K, x i = y i) →
        (∏ i ∈ K, if x i then p else 0) = (∏ i ∈ K, if y i then p else 0) :=
      fun x y hxy => prod_congr rfl fun i hi => by rw [hxy i hi]
    have hr_dep : ∀ (x y : Fin n → Bool), (∀ i ∉ K, x i = y i) →
        restWeight p K x = restWeight p K y :=
      fun x y hxy => prod_congr rfl fun i hi => by rw [hxy i (mem_sdiff.mp hi).2]
    rw [sum_mul_split K _ _ hk_dep hr_dep]
    have hsum1 :
        (∑ y : {i : Fin n // i ∈ K} → Bool,
          ∏ i ∈ K, if (if hi : i ∈ K then y ⟨i, hi⟩ else false) then p else 0) = p ^ K.card := by
      have hprod : ∀ y : {i : Fin n // i ∈ K} → Bool,
          (∏ i ∈ K, if (if hi : i ∈ K then y ⟨i, hi⟩ else false) then p else 0) =
          ∏ i : {i : Fin n // i ∈ K}, if y i then p else 0 := by
        intro y
        rw [← K.prod_coe_sort fun i => if (if hi : i ∈ K then y ⟨i, hi⟩ else false) then p else 0]
        exact prod_congr rfl fun i _ => by simp [i.2]
      simp_rw [hprod]
      rw [sum_bool_prod_true p, Fintype.card_coe]
    have hsum2 :
        (∑ z : {i : Fin n // i ∉ K} → Bool,
          restWeight p K (fun i => if hi : i ∈ K then false else z ⟨i, hi⟩)) = 1 := by
      have hprod : ∀ z : {i : Fin n // i ∉ K} → Bool,
          restWeight p K (fun i => if hi : i ∈ K then false else z ⟨i, hi⟩) =
          ∏ i : {i : Fin n // i ∉ K}, if z i then p else 1 - p := by
        intro z
        unfold restWeight
        have hset : Finset.univ \ K = (Finset.univ : Finset {i : Fin n // i ∉ K}).map
            (Function.Embedding.subtype _) := by
          ext i
          simp [mem_sdiff, mem_map]
        rw [hset, prod_map]
        exact prod_congr rfl fun i _ => by simp [i.2]
      simp_rw [hprod]
      exact sum_bool_prod_bernoulli p
    rw [hsum1, hsum2, mul_one]
  | insert A S hAS ih =>
    intro hdisj
    have hdisjS : ∀ B ∈ S, ∀ C ∈ S, B ≠ C → (B \ K) ∩ (C \ K) = ∅ :=
      fun B hB C hC hBC => hdisj B (mem_insert_of_mem hB) C (mem_insert_of_mem hC) hBC
    set U : Finset (Fin n) := K ∪ S.biUnion fun B => B \ K
    have hUP_disj : Disjoint U (A \ K) := by
      rw [disjoint_left]
      intro i hiU hiA
      have hiA' := mem_sdiff.mp hiA
      rcases mem_union.mp hiU with hiK | hiS
      · exact hiA'.2 hiK
      · rcases mem_biUnion.mp hiS with ⟨B, hBS, hiB⟩
        have hBA : B ≠ A := fun h => hAS (h ▸ hBS)
        have hinter : i ∈ (B \ K) ∩ (A \ K) := mem_inter.mpr ⟨hiB, hiA⟩
        rw [hdisj B (mem_insert_of_mem hBS) A (mem_insert_self A S) hBA] at hinter
        exact notMem_empty i hinter
    have hU_eq : K ∪ (insert A S).biUnion (fun B => B \ K) = U ∪ (A \ K) := by
      rw [biUnion_insert]
      ext i
      simp only [U, mem_union]
      tauto
    have hf_dep : ∀ (x y : Fin n → Bool), (∀ i ∈ U, x i = y i) →
        ((∏ i ∈ K, if x i then p else 0) *
          ∏ B ∈ S, ((∏ i ∈ B \ K, if x i then p else 1 - p) -
            (∏ i ∈ B \ K, if x i then p else 0))) =
        ((∏ i ∈ K, if y i then p else 0) *
          ∏ B ∈ S, ((∏ i ∈ B \ K, if y i then p else 1 - p) -
            (∏ i ∈ B \ K, if y i then p else 0))) := by
      intro x y hxy
      congr 1
      · exact prod_congr rfl fun i hi => by rw [hxy i (mem_union_left _ hi)]
      · refine prod_congr rfl fun B hB => ?_
        have hBsub : B \ K ⊆ U := fun i hi => mem_union_right _ (mem_biUnion.mpr ⟨B, hB, hi⟩)
        congr 1 <;> exact prod_congr rfl fun i hi => by rw [hxy i (hBsub hi)]
    have hprod_insert : ∀ x : Fin n → Bool,
        (∏ i ∈ K, if x i then p else 0) *
          (∏ B ∈ insert A S, ((∏ i ∈ B \ K, if x i then p else 1 - p) -
            (∏ i ∈ B \ K, if x i then p else 0))) *
          restWeight p (K ∪ (insert A S).biUnion fun B => B \ K) x =
        ((∏ i ∈ K, if x i then p else 0) *
          ∏ B ∈ S, ((∏ i ∈ B \ K, if x i then p else 1 - p) -
            (∏ i ∈ B \ K, if x i then p else 0))) *
          ((∏ i ∈ A \ K, if x i then p else 1 - p) -
            (∏ i ∈ A \ K, if x i then p else 0)) *
          restWeight p (U ∪ (A \ K)) x := by
      intro x
      rw [hU_eq, prod_insert hAS]
      ring
    simp_rw [hprod_insert]
    rw [sum_block_factor p hUP_disj _ hf_dep, ih hdisjS, prod_insert hAS]
    ring

private lemma sum_bernoulliWeight_core_petals {n : ℕ} (p : ℝ)
    (K : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ K) ∩ (B \ K) = ∅) :
    ∑ x : Fin n → Bool,
      (if (∀ i ∈ K, x i = true) ∧ (∀ A ∈ S, ∃ i ∈ A \ K, x i = false)
       then bernoulliWeight p x else 0) =
      p ^ K.card * ∏ A ∈ S, (1 - p ^ (A \ K).card) := by
  have hpoint : ∀ x : Fin n → Bool,
      (if (∀ i ∈ K, x i = true) ∧ (∀ A ∈ S, ∃ i ∈ A \ K, x i = false)
       then bernoulliWeight p x else 0) =
      (∏ i ∈ K, if x i then p else 0) *
      (∏ A ∈ S, ((∏ i ∈ A \ K, if x i then p else 1 - p) -
        (∏ i ∈ A \ K, if x i then p else 0))) *
      restWeight p (K ∪ S.biUnion fun A => A \ K) x := by
    intro x
    set U : Finset (Fin n) := K ∪ S.biUnion fun A => A \ K
    by_cases hx : (∀ i ∈ K, x i = true) ∧ (∀ A ∈ S, ∃ i ∈ A \ K, x i = false)
    · simp only [eq_true hx, ↓reduceIte]
      have hK_eq : (∏ i ∈ K, if x i then p else 0) = ∏ i ∈ K, if x i then p else 1 - p :=
        prod_congr rfl fun i hi => by simp [hx.1 i hi]
      have hS_eq : (∏ A ∈ S, ((∏ i ∈ A \ K, if x i then p else 1 - p) -
          (∏ i ∈ A \ K, if x i then p else 0))) =
          ∏ A ∈ S, ∏ i ∈ A \ K, if x i then p else 1 - p := by
        refine prod_congr rfl fun A hA => ?_
        rcases hx.2 A hA with ⟨i₀, hi₀, hxi₀⟩
        have hzero : (∏ i ∈ A \ K, if x i then p else 0) = 0 :=
          prod_eq_zero hi₀ (by simp [hxi₀])
        rw [hzero, sub_zero]
      have hS_prod : (∏ A ∈ S, ∏ i ∈ A \ K, if x i then p else 1 - p) =
          ∏ i ∈ S.biUnion (fun A => A \ K), if x i then p else 1 - p := by
        symm
        refine prod_biUnion fun A hA B hB hAB => ?_
        dsimp only [Function.onFun]
        rw [disjoint_iff_inter_eq_empty]
        exact hdisj A hA B hB hAB
      have hUK_disj : Disjoint K (S.biUnion fun A => A \ K) := by
        rw [disjoint_left]
        intro i hiK hiS
        rcases mem_biUnion.mp hiS with ⟨A, _, hiA⟩
        exact (mem_sdiff.mp hiA).2 hiK
      have hU_part : (Finset.univ : Finset (Fin n)) = U ∪ (Finset.univ \ U) := by
        ext i
        simp
      have hU_disj : Disjoint U (Finset.univ \ U) := disjoint_sdiff_self_right
      rw [hK_eq, hS_eq, hS_prod]
      unfold bernoulliWeight restWeight
      conv_lhs => rw [hU_part, prod_union hU_disj, prod_union hUK_disj]
    · simp only [eq_false hx, ↓reduceIte]
      by_cases hxK : ∀ i ∈ K, x i = true
      · have hxS : ∃ A ∈ S, ∀ i ∈ A \ K, x i = true := by
          by_contra hno
          push Not at hno
          exact hx ⟨hxK, fun A hA => by
            rcases hno A hA with ⟨i, hi, hxi⟩
            exact ⟨i, hi, Bool.eq_false_iff.mpr hxi⟩⟩
        rcases hxS with ⟨A, hA, hxA⟩
        have hzero : ((∏ i ∈ A \ K, if x i then p else 1 - p) -
            (∏ i ∈ A \ K, if x i then p else 0)) = 0 := by
          have h1 : (∏ i ∈ A \ K, if x i then p else 1 - p) =
              ∏ i ∈ A \ K, if x i then p else 0 :=
            prod_congr rfl fun i hi => by simp [hxA i hi]
          rw [h1, sub_self]
        have hprod0 : (∏ B ∈ S, ((∏ i ∈ B \ K, if x i then p else 1 - p) -
            (∏ i ∈ B \ K, if x i then p else 0))) = 0 := prod_eq_zero hA hzero
        rw [hprod0, mul_zero, zero_mul]
      · push Not at hxK
        rcases hxK with ⟨i₀, hi₀, hxi₀⟩
        have hzero : (∏ i ∈ K, if x i then p else 0) = 0 :=
          prod_eq_zero hi₀ (by simp [Bool.eq_false_iff.mpr hxi₀])
        rw [hzero, zero_mul, zero_mul]
  simp_rw [hpoint]
  exact sum_core_petals_aux p K S hdisj

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [prod_cons, prod_cons]
    exact mul_le_mul (hfg a (mem_cons_self _ _))
      (ih (fun i hi => hf0 i (mem_cons_of_mem hi)) (fun i hi => hfg i (mem_cons_of_mem hi)))
      (prod_nonneg fun i hi => hf0 i (mem_cons_of_mem hi))
      ((hf0 a (mem_cons_self _ _)).trans (hfg a (mem_cons_self _ _)))

private lemma step_error_bound {n k r : ℕ}
    {F S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hSF : S ⊆ F) (hScard : S.card = r)
    (hK : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K)
    (hFunif : ∀ A ∈ F, A.card ≤ k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x : Fin n → Bool,
      (if evalMonotoneDNF (insert K (F \ S)) x = true ∧ evalMonotoneDNF F x = false
       then bernoulliWeight p x else 0) ≤
      (1 - p ^ k) ^ r := by
  have hdisj : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ K) ∩ (B \ K) = ∅ := by
    intro A hA B hB hAB
    ext i
    simp only [mem_inter, mem_sdiff, notMem_empty, iff_false]
    rintro ⟨⟨hiA, hiAK⟩, ⟨hiB, _⟩⟩
    have hiAB : i ∈ A ∩ B := mem_inter.mpr ⟨hiA, hiB⟩
    rw [hK A hA B hB hAB] at hiAB
    exact hiAK hiAB
  have himp : ∀ x : Fin n → Bool,
      evalMonotoneDNF (insert K (F \ S)) x = true ∧ evalMonotoneDNF F x = false →
      (∀ i ∈ K, x i = true) ∧ (∀ A ∈ S, ∃ i ∈ A \ K, x i = false) := by
    intro x ⟨hx_ins, hx_F⟩
    simp only [evalMonotoneDNF, decide_eq_true_eq, decide_eq_false_iff_not, not_exists,
      not_and, mem_insert, mem_sdiff] at hx_ins hx_F
    have hxK : ∀ i ∈ K, x i = true := by
      rcases hx_ins with ⟨A, hA_ins, hAx⟩
      rcases hA_ins with rfl | hAFS
      · exact hAx
      · exact absurd hAx (hx_F A hAFS.1)
    refine ⟨hxK, fun A hAS => ?_⟩
    have hnot : ¬ ∀ i ∈ A, x i = true := hx_F A (hSF hAS)
    push Not at hnot
    rcases hnot with ⟨i, hiA, hxi⟩
    have hiK : i ∉ K := fun hiK => hxi (hxK i hiK)
    exact ⟨i, mem_sdiff.mpr ⟨hiA, hiK⟩, Bool.eq_false_iff.mpr hxi⟩
  have hsum_le :
      (∑ x : Fin n → Bool,
        if evalMonotoneDNF (insert K (F \ S)) x = true ∧ evalMonotoneDNF F x = false
        then bernoulliWeight p x else 0) ≤
      ∑ x : Fin n → Bool,
        if (∀ i ∈ K, x i = true) ∧ (∀ A ∈ S, ∃ i ∈ A \ K, x i = false)
        then bernoulliWeight p x else 0 := by
    refine sum_le_sum fun x _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (himp x h1) h2
    · exact bernoulliWeight_nonneg hp0 hp1 x
    · exact le_rfl
  refine hsum_le.trans ?_
  rw [sum_bernoulliWeight_core_petals p K S hdisj]
  have hK_le_one : p ^ K.card ≤ 1 := pow_le_one₀ hp0 hp1
  have hprod_le : ∏ A ∈ S, (1 - p ^ (A \ K).card) ≤ (1 - p ^ k) ^ r := by
    calc
      ∏ A ∈ S, (1 - p ^ (A \ K).card)
          ≤ ∏ _A ∈ S, (1 - p ^ k) := by
            refine prod_le_prod_of_nonneg S _ _
              (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hp0 hp1)) fun A hA => ?_
            have hAK_le : (A \ K).card ≤ k := (card_le_card sdiff_subset).trans (hFunif A (hSF hA))
            exact sub_le_sub_left (pow_le_pow_of_le_one hp0 hp1 hAK_le) 1
      _ = (1 - p ^ k) ^ r := by rw [prod_const, hScard]
  have hprod_nonneg : 0 ≤ ∏ A ∈ S, (1 - p ^ (A \ K).card) :=
    prod_nonneg fun A _ => sub_nonneg.mpr (pow_le_one₀ hp0 hp1)
  calc
    p ^ K.card * ∏ A ∈ S, (1 - p ^ (A \ K).card)
        ≤ 1 * ∏ A ∈ S, (1 - p ^ (A \ K).card) :=
          mul_le_mul_of_nonneg_right hK_le_one hprod_nonneg
    _ = ∏ A ∈ S, (1 - p ^ (A \ K).card) := one_mul _
    _ ≤ (1 - p ^ k) ^ r := hprod_le

private lemma sum_pow_le_two_mul_pow (C k : ℕ) (hC : 1 ≤ C) :
    ∑ j ∈ range (k + 1), C ^ j ≤ (2 * C) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have h1 : (2 * C) ^ k ≤ 2 ^ k * C ^ (k + 1) := by
      rw [mul_pow]
      calc
        2 ^ k * C ^ k = 2 ^ k * (C ^ k * 1) := by ring
        _ ≤ 2 ^ k * (C ^ k * C) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hC)
        _ = 2 ^ k * C ^ (k + 1) := by rw [← pow_succ]
    have h2 : C ^ (k + 1) ≤ 2 ^ k * C ^ (k + 1) :=
      Nat.le_mul_of_pos_left (C ^ (k + 1)) (Nat.pow_pos (by omega : 0 < 2))
    have h3 : 2 ^ k * C ^ (k + 1) + 2 ^ k * C ^ (k + 1) = (2 * C) ^ (k + 1) := by
      rw [mul_pow, pow_succ' 2 k]
      ring
    omega

private lemma evalMonotoneDNF_step_zero_fn {n : ℕ}
    {F S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hScard : 2 ≤ S.card) (hK : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) :
    ∀ x : Fin n → Bool,
      evalMonotoneDNF F x = true → evalMonotoneDNF (insert K (F \ S)) x = true := by
  intro x hx
  simp only [evalMonotoneDNF, decide_eq_true_eq, mem_insert, mem_sdiff] at hx ⊢
  rcases hx with ⟨A, hAF, hAx⟩
  by_cases hAS : A ∈ S
  · have hB_ex : (S.erase A).Nonempty := by
      rw [← card_pos, card_erase_of_mem hAS]
      omega
    rcases hB_ex with ⟨B, hB⟩
    have hKA : K ⊆ A := by
      rw [← hK A hAS B (mem_erase.mp hB).2 (mem_erase.mp hB).1.symm]
      exact inter_subset_left
    exact ⟨K, Or.inl rfl, fun i hi => hAx i (hKA hi)⟩
  · exact ⟨A, Or.inr ⟨hAF, hAS⟩, hAx⟩

private lemma kDNF_compress_aux {n r C : ℕ} (hr : 3 ≤ r)
    (hC : ∀ (j : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, A.card = j) → C ^ j < F.card → ∃ S ⊆ F, S.card = r ∧ IsSunflower S) :
    ∀ (k : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, A.card ≤ k) →
      ∃ (G : Finset (Finset (Fin n))) (m : ℕ),
        (∀ A ∈ G, A.card ≤ k) ∧
        (∀ j ≤ k, (G.filter fun A => A.card = j).card ≤ C ^ j) ∧
        m * (r - 1) ≤ F.card ∧
        (∀ x : Fin n → Bool, evalMonotoneDNF F x = true → evalMonotoneDNF G x = true) ∧
        (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
          ∑ x : Fin n → Bool,
            (if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F x = false
             then bernoulliWeight p x else 0) ≤
            (m : ℝ) * (1 - p ^ k) ^ r) := by
  intro k F hFk
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ ncard ih =>
    subst hcard
    by_cases hdone : ∀ j ≤ k, (F.filter fun A => A.card = j).card ≤ C ^ j
    · refine ⟨F, 0, hFk, hdone, by simp, fun _ hx => hx, fun p _ _ => ?_⟩
      simp
    · push Not at hdone
      rcases hdone with ⟨j, hjk, hjgt⟩
      have hj_unif : ∀ A ∈ F.filter (fun A => A.card = j), A.card = j :=
        fun A hA => (mem_filter.mp hA).2
      rcases hC j (F.filter fun A => A.card = j) hj_unif hjgt with ⟨S, hSF_filt, hScard, hSun⟩
      have hSF : S ⊆ F := hSF_filt.trans (filter_subset _ _)
      rcases hSun with ⟨K, hK⟩
      let F' : Finset (Finset (Fin n)) := insert K (F \ S)
      have hSne : S.Nonempty := by
        rw [← card_pos, hScard]
        omega
      rcases hSne with ⟨A₀, hA₀⟩
      have hS_erase_ne : (S.erase A₀).Nonempty := by
        rw [← card_pos, card_erase_of_mem hA₀, hScard]
        omega
      rcases hS_erase_ne with ⟨B₀, hB₀⟩
      have hKA₀ : K ⊆ A₀ := by
        rw [← hK A₀ hA₀ B₀ (mem_erase.mp hB₀).2 (mem_erase.mp hB₀).1.symm]
        exact inter_subset_left
      have hF'k : ∀ A ∈ F', A.card ≤ k := by
        intro A hA
        rcases mem_insert.mp hA with rfl | hAFS
        · exact (card_le_card hKA₀).trans (hFk A₀ (hSF hA₀))
        · exact hFk A (mem_sdiff.mp hAFS).1
      have hSr_le : r ≤ F.card := hScard ▸ card_le_card hSF
      have hF'card_le : F'.card ≤ F.card - r + 1 := by
        calc
          F'.card ≤ (F \ S).card + 1 := card_insert_le _ _
          _ = F.card - S.card + 1 := by rw [card_sdiff_of_subset hSF]
          _ = F.card - r + 1 := by rw [hScard]
      have hF'lt : F'.card < F.card := by omega
      rcases ih F'.card hF'lt F' hF'k rfl with ⟨G, m', hGk, hGdone, hm'le, hGfn, hGerr⟩
      refine ⟨G, m' + 1, hGk, hGdone, ?_, ?_, ?_⟩
      · calc
          (m' + 1) * (r - 1) = m' * (r - 1) + (r - 1) := by ring
          _ ≤ F'.card + (r - 1) := Nat.add_le_add_right hm'le _
          _ ≤ F.card := by omega
      · intro x hx
        exact hGfn x (evalMonotoneDNF_step_zero_fn (by omega) hK x hx)
      · intro p hp0 hp1
        have hstep := step_error_bound hSF hScard hK hFk hp0 hp1
        have hIH := hGerr p hp0 hp1
        have hsplit : ∀ x : Fin n → Bool,
            (if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F x = false
             then bernoulliWeight p x else 0) ≤
            (if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F' x = false
             then bernoulliWeight p x else 0) +
            (if evalMonotoneDNF F' x = true ∧ evalMonotoneDNF F x = false
             then bernoulliWeight p x else 0) := by
          intro x
          have hw := bernoulliWeight_nonneg hp0 hp1 x
          by_cases hG : evalMonotoneDNF G x = true <;>
            by_cases hF' : evalMonotoneDNF F' x = true <;>
            by_cases hF : evalMonotoneDNF F x = true <;>
            simp [hG, hF', hF, hw]
        calc
          ∑ x : Fin n → Bool,
              (if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F x = false
               then bernoulliWeight p x else 0)
              ≤ ∑ x : Fin n → Bool,
                  ((if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F' x = false
                    then bernoulliWeight p x else 0) +
                   (if evalMonotoneDNF F' x = true ∧ evalMonotoneDNF F x = false
                    then bernoulliWeight p x else 0)) := sum_le_sum fun x _ => hsplit x
          _ = (∑ x : Fin n → Bool,
                  if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F' x = false
                  then bernoulliWeight p x else 0) +
              (∑ x : Fin n → Bool,
                  if evalMonotoneDNF F' x = true ∧ evalMonotoneDNF F x = false
                  then bernoulliWeight p x else 0) := sum_add_distrib
          _ ≤ (m' : ℝ) * (1 - p ^ k) ^ r + (1 - p ^ k) ^ r := add_le_add hIH hstep
          _ = ((m' + 1 : ℕ) : ℝ) * (1 - p ^ k) ^ r := by push_cast; ring

private lemma erdosRado_lift_fin (hER : OAI.ErdosRadoSunflower) :
    ∀ r : ℕ, 3 ≤ r → ∃ C : ℕ, 1 ≤ C ∧
      ∀ (n j : ℕ) (F : Finset (Finset (Fin n))),
        (∀ A ∈ F, A.card = j) → C ^ j < F.card →
        ∃ S ⊆ F, S.card = r ∧ IsSunflower S := by
  intro r hr
  rcases hER r hr with ⟨C, hC1, hC⟩
  refine ⟨C, hC1, fun n j F hFj hgt => ?_⟩
  let upEmb : Fin n ↪ ULift (Fin n) := ⟨ULift.up, ULift.up_injective⟩
  let downEmb : ULift (Fin n) ↪ Fin n := ⟨ULift.down, fun _ _ h => ULift.ext h⟩
  let liftSet : Finset (Fin n) ↪ Finset (ULift (Fin n)) := (Finset.mapEmbedding upEmb).toEmbedding
  let dropSet : Finset (ULift (Fin n)) ↪ Finset (Fin n) := (Finset.mapEmbedding downEmb).toEmbedding
  let Fu := F.map liftSet
  have hFu_unif : ∀ A ∈ Fu, A.card = j := by
    intro A hA
    rcases mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    simp only [liftSet, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, card_map]
    exact hFj A₀ hA₀
  have hFu_gt : C ^ j < Fu.card := by
    rwa [card_map]
  rcases hC j Fu hFu_unif hFu_gt with ⟨Su, hSuFu, hSucard, hSuSun⟩
  let S := Su.map dropSet
  have hdrop_lift : ∀ A : Finset (Fin n), dropSet (liftSet A) = A := by
    intro A
    ext i
    simp only [dropSet, liftSet, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, mem_map]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      exact hy
    · intro hi
      exact ⟨ULift.up i, ⟨i, hi, rfl⟩, rfl⟩
  have hSF : S ⊆ F := by
    intro A hA
    rcases mem_map.mp hA with ⟨Au, hAu, rfl⟩
    have hAuF : Au ∈ Fu := hSuFu hAu
    rcases mem_map.mp hAuF with ⟨A₀, hA₀, rfl⟩
    rwa [hdrop_lift]
  have hScard : S.card = r := by
    rw [card_map, hSucard]
  have hSun : IsSunflower S := by
    rcases hSuSun with ⟨Ku, hKu⟩
    refine ⟨dropSet Ku, fun A hA B hB hAB => ?_⟩
    rcases mem_map.mp hA with ⟨Au, hAu, rfl⟩
    rcases mem_map.mp hB with ⟨Bu, hBu, rfl⟩
    have hAuBu : Au ≠ Bu := fun h => hAB (congrArg dropSet h)
    have hinter : Au ∩ Bu = Ku := hKu Au hAu Bu hBu hAuBu
    rw [← hinter]
    simp only [dropSet, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    exact (Finset.map_inter (f := downEmb) Au Bu).symm
  exact ⟨S, hSF, hScard, hSun⟩

/-- **Part 3a — Constant-Base One-Sided Monotone $k$-DNF Compression (`Bernoulli(p)^n` version):**
Assuming `OAI.ErdosRadoSunflower`, for every `r ≥ 3`, there exists `B ≥ 1` depending only on `r`
such that every monotone `(\le k)`-DNF `F` over `Fin n` compresses to a monotone `(\le k)`-DNF
`G` with `G.card ≤ B ^ k`, zero false negatives, and one-sided false-positive error at most
`(F.card : ℝ) / (r - 1 : ℝ) * (1 - p ^ k) ^ r` under `bernoulliWeight p` for all `p ∈ [0, 1]`. -/
theorem monotone_kDNF_const_base_compression_biased (hER : OAI.ErdosRadoSunflower) :
    ∀ r : ℕ, 3 ≤ r → ∃ B : ℕ, 1 ≤ B ∧
      ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
        (∀ A ∈ F, A.card ≤ k) →
        ∃ G : Finset (Finset (Fin n)),
          (∀ A ∈ G, A.card ≤ k) ∧
          G.card ≤ B ^ k ∧
          (∀ x : Fin n → Bool, evalMonotoneDNF F x = true → evalMonotoneDNF G x = true) ∧
          ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
            ∑ x : Fin n → Bool,
              (if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F x = false
               then bernoulliWeight p x else 0) ≤
              (F.card : ℝ) / (r - 1 : ℝ) * (1 - p ^ k) ^ r := by
  intro r hr
  rcases erdosRado_lift_fin hER r hr with ⟨C, hC1, hC⟩
  refine ⟨2 * C, by omega, fun n k F hFk => ?_⟩
  rcases kDNF_compress_aux hr (fun j G hGj hjgt => hC n j G hGj hjgt) k F hFk with
    ⟨G, m, hGk, hGslice, hmle, hGfn, hGerr⟩
  have hGcard : G.card ≤ (2 * C) ^ k := by
    have hdecomp : G.card = ∑ j ∈ range (k + 1), (G.filter fun A => A.card = j).card := by
      rw [← card_biUnion]
      · congr 1
        ext A
        simp only [mem_biUnion, mem_range, mem_filter]
        exact ⟨fun hA => ⟨A.card, Nat.lt_succ_of_le (hGk A hA), hA, rfl⟩,
          fun ⟨_, _, hA, _⟩ => hA⟩
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [disjoint_left]
        intro A hi hj
        exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    calc
      G.card = ∑ j ∈ range (k + 1), (G.filter fun A => A.card = j).card := hdecomp
      _ ≤ ∑ j ∈ range (k + 1), C ^ j :=
        sum_le_sum fun j hj => hGslice j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ ≤ (2 * C) ^ k := sum_pow_le_two_mul_pow C k hC1
  refine ⟨G, hGk, hGcard, hGfn, fun p hp0 hp1 => ?_⟩
  have hm_real : (m : ℝ) ≤ (F.card : ℝ) / (r - 1 : ℝ) := by
    have hr_pos : (0 : ℝ) < (r - 1 : ℝ) := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [le_div_iff₀ hr_pos]
    have hmul : ((m * (r - 1) : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hmle
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    push_cast at hmul
    rwa [hr1] at hmul
  have hpow_nonneg : 0 ≤ (1 - p ^ k) ^ r :=
    pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp0 hp1)) r
  exact (hGerr p hp0 hp1).trans (mul_le_mul_of_nonneg_right hm_real hpow_nonneg)

/-- **Part 3b — Constant-Base One-Sided Monotone $k$-DNF Compression (`monotone_kDNF_const_base_compression`):**
Uniform-distribution specialization (`p = 1 / 2`) over all `2 ^ n` Boolean inputs `Fin n → Bool`:
the fraction of false-positive inputs is at most `(F.card : ℝ) / (r - 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ^ r`. -/
theorem monotone_kDNF_const_base_compression (hER : OAI.ErdosRadoSunflower) :
    ∀ r : ℕ, 3 ≤ r → ∃ B : ℕ, 1 ≤ B ∧
      ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
        (∀ A ∈ F, A.card ≤ k) →
        ∃ G : Finset (Finset (Fin n)),
          (∀ A ∈ G, A.card ≤ k) ∧
          G.card ≤ B ^ k ∧
          (∀ x : Fin n → Bool, evalMonotoneDNF F x = true → evalMonotoneDNF G x = true) ∧
          ((Finset.univ.filter fun x : Fin n → Bool =>
            evalMonotoneDNF G x = true ∧ evalMonotoneDNF F x = false).card : ℝ) / 2 ^ n ≤
            (F.card : ℝ) / (r - 1 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) ^ r := by
  intro r hr
  rcases monotone_kDNF_const_base_compression_biased hER r hr with ⟨B, hB1, hcomp⟩
  refine ⟨B, hB1, fun n k F hFk => ?_⟩
  rcases hcomp n k F hFk with ⟨G, hGk, hGcard, hGfn, hGerr⟩
  refine ⟨G, hGk, hGcard, hGfn, ?_⟩
  have herr := hGerr (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hsum_eq :
      (∑ x : Fin n → Bool,
        if evalMonotoneDNF G x = true ∧ evalMonotoneDNF F x = false
        then bernoulliWeight (1 / 2 : ℝ) x else 0) =
      ((Finset.univ.filter fun x : Fin n → Bool =>
        evalMonotoneDNF G x = true ∧ evalMonotoneDNF F x = false).card : ℝ) / 2 ^ n := by
    simp_rw [bernoulliWeight_half]
    rw [← sum_filter, sum_const, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]
  rwa [hsum_eq] at herr

end MonotoneDNFCompression

end TensorConsequences.SunflowerKernelization

