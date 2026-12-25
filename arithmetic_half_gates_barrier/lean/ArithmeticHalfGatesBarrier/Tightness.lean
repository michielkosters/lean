module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false

/-!
# Tightness Constructions Achieving Exact `(q - 1)λ` Over All Finite Fields `F_q`

We formalize both matching upper-bound constructions achieving exact garbled table size
`(q - 1)` wire labels (i.e., `(q - 1)λ` bits) over ANY finite field `F` (`|F| = q ≥ 2`),
matching Theorem B (`ShannonLowerBound.lean`) tightly:

1. **BMR16 Unary Projection Gate** (full privacy): garbles any unary function `f : F → F`
   with `q - 1` ciphertexts, exact Free-ADD correctness `C₀ + f(x) • Δ`, and exact simulation
   privacy via an explicit bijection on the unqueried random oracle outputs.
2. **Privacy-Free Arithmetic Half-Gates** (for multiplication `f(x, y) = x * y`): garbles
   multiplication over ANY finite field `F` with `q - 1` ciphertexts, exact Free-ADD
   correctness `C₀ + (x * y) • Δ`, and exact secrecy of `Δ` via an explicit bijection on
   the unqueried random oracle outputs.
-/

namespace ArithmeticHalfGatesBarrier

section Tightness

variable {F : Type*} [Field F]
variable {L : Type*} [AddCommGroup L] [Module F L]

/-- Nonzero field elements indexing the `q - 1` ciphertexts of a row-reduced table. -/
abbrev NonzeroF (F : Type*) [Zero F] := {t : F // t ≠ 0}

lemma card_nonzeroF [Fintype F] [DecidableEq F] :
    Fintype.card (NonzeroF F) = Fintype.card F - 1 := by
  have h := Fintype.card_subtype_compl (fun t : F => t = 0)
  simp [NonzeroF]

lemma smul_eq_zero_of_field {c : F} {v : L} (h : c • v = 0) (hv : v ≠ 0) : c = 0 := by
  by_contra hc
  apply hv
  calc v = (1 : F) • v := (one_smul F v).symm
    _ = (c⁻¹ * c) • v := by rw [inv_mul_cancel₀ hc]
    _ = c⁻¹ • (c • v) := mul_smul _ _ _
    _ = 0 := by rw [h, smul_zero]

lemma add_smul_injective (A₀ Δ : L) (hΔ : Δ ≠ 0) :
    Function.Injective (fun s : F => A₀ + s • Δ) := by
  intro s₁ s₂ hs
  have hsub : (s₁ - s₂) • Δ = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel hs
  exact sub_eq_zero.mp (smul_eq_zero_of_field hsub hΔ)

/-! ### Construction 1: BMR16 Unary Projection Gate (Full Privacy, `q - 1` Ciphertexts) -/

/-- BMR16 base output label `C₀ = H(A(-pA)) - f(-pA) • Δ` (row-reduced at masked input `x̂ = 0`). -/
def bmr16UnaryC0 (f : F → F) (pA : F) (A₀ Δ : L) (H : L → L) : L :=
  H (A₀ + (-pA) • Δ) - f (-pA) • Δ

/-- BMR16 unary garbled table of `q - 1` ciphertexts for any `f : F → F`. -/
def bmr16UnaryTable (f : F → F) (pA : F) (A₀ Δ : L) (H : L → L) : NonzeroF F → L :=
  fun t => bmr16UnaryC0 f pA A₀ Δ H + f (t.1 - pA) • Δ - H (A₀ + (t.1 - pA) • Δ)

/-- BMR16 unary evaluator taking the random oracle `H`, table `G`, masked input `x̂`, and `A_in`. -/
def evalBMR16Unary [DecidableEq F] (H : L → L) (G : NonzeroF F → L) (xh : F) (A_in : L) : L :=
  if h : xh = 0 then H A_in else H A_in + G ⟨xh, h⟩

/-- **Exact Correctness of BMR16 Unary Projection Gate:**
For every `f : F → F`, secret mask `pA : F`, input `x : F`, wire label parameters `A₀, Δ`,
and oracle `H`, the evaluator recovers `C₀ + f(x) • Δ`. -/
theorem bmr16_unary_correct [DecidableEq F] (f : F → F) (pA x : F) (A₀ Δ : L) (H : L → L) :
    evalBMR16Unary H (bmr16UnaryTable f pA A₀ Δ H) (x + pA) (A₀ + x • Δ) =
      bmr16UnaryC0 f pA A₀ Δ H + f x • Δ := by
  unfold evalBMR16Unary
  split_ifs with h
  · have hx : x = -pA := eq_neg_of_add_eq_zero_left h
    subst hx
    simp [bmr16UnaryC0]
  · simp [bmr16UnaryTable, add_sub_cancel_right]

/-- **Exact Size of BMR16 Unary Projection Gate:** exactly `q - 1` wire-label ciphertexts. -/
theorem bmr16_unary_size [Fintype F] [DecidableEq F] :
    Fintype.card (NonzeroF F) = Fintype.card F - 1 :=
  card_nonzeroF

/-- **Exact One-Time-Pad Simulation Privacy of BMR16 Unary Projection Gate:**
Fix any input `x`, mask `pA`, active input label `A_in = A₀ + x • Δ`, nonzero `Δ ≠ 0`,
active oracle value `H₀(A_in)`, and ANY target garbled table `G_target : NonzeroF F → L`.
There exists an oracle `H` agreeing with `H₀` at the evaluator's sole queried label `A_in`
whose generated garbled table equals `G_target` identically. Thus every unqueried table entry
acts as an independent uniform one-time pad over `L`. -/
theorem bmr16_unary_table_otp_privacy (f : F → F) (pA x : F) (A₀ Δ : L)
    (H₀ : L → L) (hΔ : Δ ≠ 0) (G_target : NonzeroF F → L) :
    ∃ H : L → L,
      H (A₀ + x • Δ) = H₀ (A₀ + x • Δ) ∧
      bmr16UnaryTable f pA A₀ Δ H = G_target := by
  classical
  have hinj := add_smul_injective (F := F) A₀ Δ hΔ
  by_cases hxh : x + pA = 0
  · let C₀ := H₀ (A₀ + (-pA) • Δ) - f (-pA) • Δ
    let H : L → L := fun z =>
      if h : ∃ t : NonzeroF F, z = A₀ + (t.1 - pA) • Δ then
        let t := Classical.choose h
        C₀ + f (t.1 - pA) • Δ - G_target t
      else H₀ z
    refine ⟨H, ?_, ?_⟩
    · have hnot : ¬ ∃ t : NonzeroF F, A₀ + x • Δ = A₀ + (t.1 - pA) • Δ := by
        rintro ⟨t, ht⟩
        have h1 := hinj ht
        apply t.2
        have : t.1 = x + pA := by linear_combination -h1
        rw [this, hxh]
      dsimp only [H]
      rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)]
    · funext t
      have hnot0 : ¬ ∃ t' : NonzeroF F, A₀ + (-pA) • Δ = A₀ + (t'.1 - pA) • Δ := by
        rintro ⟨t', ht'⟩
        have h1 := hinj ht'
        apply t'.2
        linear_combination -h1
      have hex : ∃ t' : NonzeroF F, A₀ + (t.1 - pA) • Δ = A₀ + (t'.1 - pA) • Δ := ⟨t, rfl⟩
      have hch : Classical.choose hex = t := by
        apply Subtype.ext
        have h1 := hinj (Classical.choose_spec hex)
        linear_combination -h1
      have hC0 : bmr16UnaryC0 f pA A₀ Δ H = C₀ := by
        dsimp only [bmr16UnaryC0, H, C₀]
        split_ifs
        rfl
      dsimp only [bmr16UnaryTable]
      rw [hC0]
      dsimp only [H]
      split_ifs
      · rw [hch]
        abel
  · let t₀ : NonzeroF F := ⟨x + pA, hxh⟩
    let C₀ := H₀ (A₀ + x • Δ) + G_target t₀ - f x • Δ
    let H : L → L := fun z =>
      if z = A₀ + (-pA) • Δ then
        C₀ + f (-pA) • Δ
      else if h : ∃ t : NonzeroF F, t ≠ t₀ ∧ z = A₀ + (t.1 - pA) • Δ then
        let t := Classical.choose h
        C₀ + f (t.1 - pA) • Δ - G_target t
      else H₀ z
    have hne_active0 : A₀ + x • Δ ≠ A₀ + (-pA) • Δ := by
      intro hEq
      have h1 := hinj hEq
      apply hxh
      linear_combination h1
    refine ⟨H, ?_, ?_⟩
    · have hnot : ¬ ∃ t : NonzeroF F, t ≠ t₀ ∧ A₀ + x • Δ = A₀ + (t.1 - pA) • Δ := by
        rintro ⟨t, htne, ht⟩
        have h1 := hinj ht
        apply htne
        apply Subtype.ext
        change t.1 = x + pA
        linear_combination -h1
      dsimp only [H]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne_active0),
        dite_eq_right_iff.mpr (fun h => absurd h hnot)]
    · funext t
      have hC0 : bmr16UnaryC0 f pA A₀ Δ H = C₀ := by
        dsimp only [bmr16UnaryC0, H]
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        abel
      rw [bmr16UnaryTable, hC0]
      by_cases htt0 : t = t₀
      · subst htt0
        have hnot : ¬ ∃ t' : NonzeroF F, t' ≠ t₀ ∧
            A₀ + (t₀.1 - pA) • Δ = A₀ + (t'.1 - pA) • Δ := by
          rintro ⟨t', ht'ne, ht'⟩
          have h1 := hinj ht'
          apply ht'ne
          apply Subtype.ext
          linear_combination -h1
        have hxeq : t₀.1 - pA = x := by simp [t₀]
        have hne_t0 : A₀ + (t₀.1 - pA) • Δ ≠ A₀ + (-pA) • Δ := by rw [hxeq]; exact hne_active0
        dsimp only [H]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne_t0),
          dite_eq_right_iff.mpr (fun h => absurd h hnot), hxeq]
        dsimp only [C₀]
        abel
      · have hne0 : A₀ + (t.1 - pA) • Δ ≠ A₀ + (-pA) • Δ := by
          intro hEq
          have h1 := hinj hEq
          apply t.2
          linear_combination h1
        have hex : ∃ t' : NonzeroF F, t' ≠ t₀ ∧
            A₀ + (t.1 - pA) • Δ = A₀ + (t'.1 - pA) • Δ := ⟨t, htt0, rfl⟩
        have hch : Classical.choose hex = t := by
          apply Subtype.ext
          have h1 := hinj (Classical.choose_spec hex).2
          linear_combination -h1
        dsimp only [H]
        split_ifs with h0
        · exact absurd h0 hne0
        · rw [hch]
          abel

/-! ### Construction 2: Privacy-Free Arithmetic Half-Gates for `f(x, y) = x * y` (`q - 1` Ciphertexts) -/

/-- Base output label `C₀ = H(A₀)` of the Privacy-Free Arithmetic Half-Gates construction. -/
def pfHalfGatesC0 (A₀ : L) (H : L → L) : L := H A₀

/-- Garbled table of `q - 1` ciphertexts for multiplication `f(x, y) = x * y` over `F`:
`G(x) = H(A₀) - H(A₀ + x • Δ) - x • B₀` for `x ∈ Fˣ`. -/
def pfHalfGatesTable (A₀ B₀ Δ : L) (H : L → L) : NonzeroF F → L :=
  fun x => pfHalfGatesC0 A₀ H - H (A₀ + x.1 • Δ) - x.1 • B₀

/-- Privacy-Free Arithmetic Half-Gates evaluator on `(x, A_x, B_y)`. -/
def evalPFHalfGates [DecidableEq F] (H : L → L) (G : NonzeroF F → L) (x : F) (A_x B_y : L) : L :=
  if h : x = 0 then H A_x else H A_x + G ⟨x, h⟩ + x • B_y

/-- **Exact Correctness of Privacy-Free Arithmetic Half-Gates:**
For EVERY `(x, y) ∈ F × F`, wire label parameters `A₀, B₀, Δ`, and oracle `H`,
the evaluator computes `C₀ + (x * y) • Δ`. -/
theorem privacy_free_arith_half_gates_correct [DecidableEq F]
    (x y : F) (A₀ B₀ Δ : L) (H : L → L) :
    evalPFHalfGates H (pfHalfGatesTable A₀ B₀ Δ H) x (A₀ + x • Δ) (B₀ + y • Δ) =
      pfHalfGatesC0 A₀ H + (x * y) • Δ := by
  unfold evalPFHalfGates
  split_ifs with hx
  · subst hx
    simp [pfHalfGatesC0]
  · simp only [pfHalfGatesTable, smul_add, mul_smul]
    abel

/-- **Exact Size of Privacy-Free Arithmetic Half-Gates:** `q - 1` wire-label ciphertexts. -/
theorem privacy_free_arith_half_gates_size [Fintype F] [DecidableEq F] :
    Fintype.card (NonzeroF F) = Fintype.card F - 1 :=
  card_nonzeroF

/-- **Exact Secrecy of `Δ` for Privacy-Free Arithmetic Half-Gates:**
For any fixed `(x, y) ∈ F × F`, fixed active wire labels `(A_x, B_y)`, fixed active oracle
output `h_active`, ANY nonzero offset `Δ ≠ 0`, and ANY target table `G_target : NonzeroF F → L`,
there exists an oracle `H` consistent with `H(A_x) = h_active` that generates `G_target`
identically! Thus the evaluator's entire view `(G, A_x, B_y, H(A_x))` is completely independent
of `Δ`. -/
theorem privacy_free_arith_half_gates_delta_secrecy
    (x y : F) (A_x B_y Δ h_active : L) (hΔ : Δ ≠ 0) (G_target : NonzeroF F → L) :
    let A₀ := A_x - x • Δ
    let B₀ := B_y - y • Δ
    ∃ H : L → L,
      H A_x = h_active ∧
      pfHalfGatesTable A₀ B₀ Δ H = G_target := by
  classical
  intro A₀ B₀
  have hinj := add_smul_injective (F := F) A₀ Δ hΔ
  have hAx : A₀ + x • Δ = A_x := by simp [A₀]
  by_cases hx : x = 0
  · let H : L → L := fun z =>
      if h : ∃ t : NonzeroF F, z = A₀ + t.1 • Δ then
        let t := Classical.choose h
        h_active - t.1 • B₀ - G_target t
      else h_active
    refine ⟨H, ?_, ?_⟩
    · have hnot : ¬ ∃ t : NonzeroF F, A_x = A₀ + t.1 • Δ := by
        rintro ⟨t, ht⟩
        have h1 : A₀ + (0 : F) • Δ = A₀ + t.1 • Δ := by simpa [hx] using hAx.trans ht
        exact t.2 (hinj h1).symm
      dsimp only [H]
      rw [dite_eq_right_iff.mpr (fun h => absurd h hnot)]
    · funext t
      have hnot0 : ¬ ∃ t' : NonzeroF F, A₀ = A₀ + t'.1 • Δ := by
        rintro ⟨t', ht'⟩
        have h1 : A₀ + (0 : F) • Δ = A₀ + t'.1 • Δ := by simpa using ht'
        exact t'.2 (hinj h1).symm
      have hex : ∃ t' : NonzeroF F, A₀ + t.1 • Δ = A₀ + t'.1 • Δ := ⟨t, rfl⟩
      have hch : Classical.choose hex = t :=
        Subtype.ext (hinj (Classical.choose_spec hex)).symm
      dsimp only [pfHalfGatesTable, pfHalfGatesC0, H]
      split_ifs
      rw [hch]
      abel
  · let t₀ : NonzeroF F := ⟨x, hx⟩
    let c0 := h_active + G_target t₀ + x • B₀
    let H : L → L := fun z =>
      if z = A₀ then c0
      else if h : ∃ t : NonzeroF F, t ≠ t₀ ∧ z = A₀ + t.1 • Δ then
        let t := Classical.choose h
        c0 - t.1 • B₀ - G_target t
      else h_active
    have hAx_ne0 : A_x ≠ A₀ := by
      intro hEq
      have h1 : A₀ + x • Δ = A₀ + (0 : F) • Δ := by simpa using hAx.trans hEq
      exact hx (hinj h1)
    refine ⟨H, ?_, ?_⟩
    · have hnot : ¬ ∃ t : NonzeroF F, t ≠ t₀ ∧ A_x = A₀ + t.1 • Δ := by
        rintro ⟨t, htne, ht⟩
        have h1 := hinj (hAx.trans ht)
        exact htne (Subtype.ext h1.symm)
      dsimp only [H]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hAx_ne0),
        dite_eq_right_iff.mpr (fun h => absurd h hnot)]
    · funext t
      have hC0 : pfHalfGatesC0 A₀ H = c0 := by
        dsimp only [pfHalfGatesC0, H]
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      rw [pfHalfGatesTable, hC0]
      by_cases htt0 : t = t₀
      · subst htt0
        have hnot : ¬ ∃ t' : NonzeroF F, t' ≠ t₀ ∧ A₀ + t₀.1 • Δ = A₀ + t'.1 • Δ := by
          rintro ⟨t', ht'ne, ht'⟩
          exact ht'ne (Subtype.ext (hinj ht').symm)
        have hne0 : A₀ + t₀.1 • Δ ≠ A₀ := by simpa [t₀, hAx] using hAx_ne0
        dsimp only [H]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne0),
          dite_eq_right_iff.mpr (fun h => absurd h hnot)]
        dsimp only [c0, t₀]
        abel
      · have hne0 : A₀ + t.1 • Δ ≠ A₀ := by
          intro hEq
          have h1 : A₀ + t.1 • Δ = A₀ + (0 : F) • Δ := by simpa using hEq
          exact t.2 (hinj h1)
        have hex : ∃ t' : NonzeroF F, t' ≠ t₀ ∧ A₀ + t.1 • Δ = A₀ + t'.1 • Δ :=
          ⟨t, htt0, rfl⟩
        have hch : Classical.choose hex = t :=
          Subtype.ext (hinj (Classical.choose_spec hex).2).symm
        dsimp only [H]
        split_ifs with h0
        · exact absurd h0 hne0
        · rw [hch]
          abel

end Tightness

end ArithmeticHalfGatesBarrier
