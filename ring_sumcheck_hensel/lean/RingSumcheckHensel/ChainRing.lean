module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Polynomial

namespace RingSumcheckHensel

/-- A finite chain ring `R` of nilpotency length `len ≥ 1` with uniformizer `π` and
finite residue field `F`. This single typeclass unifies `ZMod (p^k)`, Galois rings
`GR(p^k, r)`, and truncated polynomial rings `𝔽_q[T]/(T^k)`. -/
class FiniteChainRing (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] where
  F : Type*
  [fieldF : Field F]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  π : R
  len : ℕ
  len_pos : 1 ≤ len
  red : R →+* F
  red_surjective : Function.Surjective red
  ker_red : ∀ x : R, red x = 0 ↔ ∃ y : R, x = π * y
  π_pow_len : π ^ len = 0
  π_pow_pred_ne_zero : π ^ (len - 1) ≠ 0

namespace FiniteChainRing

section Basic

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]

instance instFieldF : Field (F (R := R)) := FiniteChainRing.fieldF
instance instFintypeF : Fintype (F (R := R)) := FiniteChainRing.fintypeF
instance instDecidableEqF : DecidableEq (F (R := R)) := FiniteChainRing.decEqF

instance instNontrivial : Nontrivial R := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h
  have h1 := congrArg (red (R := R)) h
  rw [map_zero, map_one] at h1
  exact zero_ne_one h1

/-- Residue field cardinality `q = |F|`. -/
abbrev q (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R] : ℕ :=
  Fintype.card (F (R := R))

lemma two_le_q : 2 ≤ q R := Fintype.one_lt_card

lemma q_pos : 0 < q R := by
  have := two_le_q (R := R)
  omega

lemma red_π : red (π (R := R)) = 0 :=
  (ker_red (π (R := R))).2 ⟨1, (mul_one _).symm⟩

lemma π_pow_eq_zero_of_le {n : ℕ} (hn : len (R := R) ≤ n) : (π (R := R)) ^ n = 0 := by
  have h : n = len (R := R) + (n - len (R := R)) := by omega
  rw [h, pow_add, π_pow_len, zero_mul]

lemma π_pow_ne_zero_of_lt {n : ℕ} (hn : n < len (R := R)) : (π (R := R)) ^ n ≠ 0 := by
  intro h0
  have h : len (R := R) - 1 = n + (len (R := R) - 1 - n) := by omega
  apply π_pow_pred_ne_zero (R := R)
  rw [h, pow_add, h0, zero_mul]

lemma isUnit_of_red_ne_zero {u : R} (hu : red u ≠ 0) : IsUnit u := by
  obtain ⟨v, hv⟩ := red_surjective (R := R) (red u)⁻¹
  have hker : red (1 - u * v) = 0 := by
    rw [map_sub, map_one, map_mul, hv, mul_inv_cancel₀ hu, sub_self]
  obtain ⟨y, hy⟩ := (ker_red (1 - u * v)).1 hker
  set z : R := 1 - u * v
  have hz_nil : z ^ len (R := R) = 0 := by
    rw [hy, mul_pow, π_pow_len, zero_mul]
  have hgeom : (1 - z) * ∑ i ∈ Finset.range (len (R := R)), z ^ i = 1 := by
    have h1 := geom_sum_mul_neg z (len (R := R))
    have h2 : (1 - z) * ∑ i ∈ Finset.range (len (R := R)), z ^ i =
        1 - z ^ len (R := R) := by
      calc
        (1 - z) * ∑ i ∈ Finset.range (len (R := R)), z ^ i
            = (∑ i ∈ Finset.range (len (R := R)), z ^ i) * (1 - z) := mul_comm _ _
        _ = 1 - z ^ len (R := R) := h1
    rw [h2, hz_nil, sub_zero]
  have h1z : 1 - z = u * v := by
    dsimp [z]
    ring
  rw [h1z] at hgeom
  exact IsUnit.of_mul_eq_one (v * ∑ i ∈ Finset.range (len (R := R)), z ^ i) (by
    rw [← mul_assoc]; exact hgeom)

lemma isUnit_iff_red_ne_zero {u : R} : IsUnit u ↔ red u ≠ 0 := by
  constructor
  · intro hu h0
    have hunit : IsUnit (red u) := hu.map red
    rw [h0] at hunit
    exact not_isUnit_zero hunit
  · exact isUnit_of_red_ne_zero

private lemma exists_val_decomp_aux :
    ∀ m (x : R), x ≠ 0 → ∀ n, n + m = len (R := R) → ∀ y : R, x = (π (R := R)) ^ n * y →
      ∃ v < len (R := R), ∃ u : R, IsUnit u ∧ x = (π (R := R)) ^ v * u
  | 0, x, hx, n, hnm, y, hxy => by
      have hn : n = len (R := R) := by omega
      rw [hn, π_pow_len, zero_mul] at hxy
      exact absurd hxy hx
  | m + 1, x, hx, n, hnm, y, hxy => by
      by_cases hy : red y = 0
      · obtain ⟨y', hy'⟩ := (ker_red y).1 hy
        apply exists_val_decomp_aux m x hx (n + 1) (by omega) y'
        rw [hxy, hy', pow_succ]
        ring
      · exact ⟨n, by omega, y, isUnit_of_red_ne_zero hy, hxy⟩

lemma exists_val_decomp {x : R} (hx : x ≠ 0) :
    ∃ v < len (R := R), ∃ u : R, IsUnit u ∧ x = (π (R := R)) ^ v * u := by
  apply exists_val_decomp_aux (len (R := R)) x hx 0 (zero_add _) x
  rw [pow_zero, one_mul]

lemma val_decomp_unique {v₁ v₂ : ℕ} {u₁ u₂ : R}
    (hv₁ : v₁ < len (R := R)) (hv₂ : v₂ < len (R := R))
    (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂)
    (heq : (π (R := R)) ^ v₁ * u₁ = (π (R := R)) ^ v₂ * u₂) : v₁ = v₂ := by
  by_contra hne
  wlog hlt : v₁ < v₂ generalizing v₁ v₂ u₁ u₂
  · exact this hv₂ hv₁ hu₂ hu₁ heq.symm (Ne.symm hne) (by omega)
  obtain ⟨w₁, hw₁⟩ := hu₁
  have hmul : (π (R := R)) ^ (len (R := R) - 1 - v₁) * ((π (R := R)) ^ v₁ * u₁) * (w₁⁻¹ : Rˣ) =
      (π (R := R)) ^ (len (R := R) - 1 - v₁) * ((π (R := R)) ^ v₂ * u₂) * (w₁⁻¹ : Rˣ) := by
    rw [heq]
  have hlhs : (π (R := R)) ^ (len (R := R) - 1 - v₁) * ((π (R := R)) ^ v₁ * u₁) * (w₁⁻¹ : Rˣ) =
      (π (R := R)) ^ (len (R := R) - 1) := by
    rw [← hw₁]
    have hexp : (len (R := R) - 1 - v₁) + v₁ = len (R := R) - 1 := by omega
    calc
      (π (R := R)) ^ (len (R := R) - 1 - v₁) * ((π (R := R)) ^ v₁ * (w₁ : R)) * (w₁⁻¹ : Rˣ)
          = ((π (R := R)) ^ (len (R := R) - 1 - v₁) * (π (R := R)) ^ v₁) *
            ((w₁ : R) * (w₁⁻¹ : Rˣ)) := by ring
      _ = (π (R := R)) ^ (len (R := R) - 1) * 1 := by
            rw [← pow_add, hexp, Units.mul_inv]
      _ = (π (R := R)) ^ (len (R := R) - 1) := mul_one _
  have hrhs : (π (R := R)) ^ (len (R := R) - 1 - v₁) * ((π (R := R)) ^ v₂ * u₂) * (w₁⁻¹ : Rˣ) = 0 := by
    have hge : len (R := R) ≤ (len (R := R) - 1 - v₁) + v₂ := by omega
    calc
      (π (R := R)) ^ (len (R := R) - 1 - v₁) * ((π (R := R)) ^ v₂ * u₂) * (w₁⁻¹ : Rˣ)
          = ((π (R := R)) ^ (len (R := R) - 1 - v₁) * (π (R := R)) ^ v₂) * (u₂ * (w₁⁻¹ : Rˣ)) := by ring
      _ = (π (R := R)) ^ ((len (R := R) - 1 - v₁) + v₂) * (u₂ * (w₁⁻¹ : Rˣ)) := by rw [← pow_add]
      _ = 0 := by rw [π_pow_eq_zero_of_le hge, zero_mul]
  rw [hlhs, hrhs] at hmul
  exact π_pow_pred_ne_zero (R := R) hmul

/-- The `π`-adic valuation on a finite chain ring `R`, truncated at `len R` (with `val 0 = len R`). -/
noncomputable def val (x : R) : ℕ :=
  if hx : x = 0 then len (R := R) else Classical.choose (exists_val_decomp hx)

lemma val_zero : val (0 : R) = len (R := R) := by
  simp [val]

lemma val_le_len (x : R) : val x ≤ len (R := R) := by
  unfold val
  split_ifs with hx
  · exact le_rfl
  · exact le_of_lt (Classical.choose_spec (exists_val_decomp hx)).1

lemma val_lt_len_of_ne_zero {x : R} (hx : x ≠ 0) : val x < len (R := R) := by
  unfold val
  simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_val_decomp hx)).1

lemma val_eq_len_iff {x : R} : val x = len (R := R) ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have := val_lt_len_of_ne_zero hx
    omega
  · rintro rfl
    exact val_zero

lemma exists_unit_mul_pow_val {x : R} (hx : x ≠ 0) :
    ∃ u : R, IsUnit u ∧ x = (π (R := R)) ^ (val x) * u := by
  unfold val
  simp only [hx, ↓reduceDIte]
  exact (Classical.choose_spec (exists_val_decomp hx)).2

lemma val_eq_of_eq_pow_mul_unit {x u : R} {v : ℕ}
    (hv : v < len (R := R)) (hu : IsUnit u) (h : x = (π (R := R)) ^ v * u) :
    val x = v := by
  have hx : x ≠ 0 := by
    rw [h]
    intro h0
    obtain ⟨w, hw⟩ := hu
    have : (π (R := R)) ^ v = 0 := by
      calc (π (R := R)) ^ v = ((π (R := R)) ^ v * (w : R)) * (w⁻¹ : Rˣ) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [hw, h0, zero_mul]
    exact π_pow_ne_zero_of_lt hv this
  obtain ⟨u', hu', hx'⟩ := exists_unit_mul_pow_val hx
  exact val_decomp_unique (val_lt_len_of_ne_zero hx) hv hu' hu (hx'.symm.trans h)

lemma val_eq_zero_iff_isUnit {x : R} : val x = 0 ↔ IsUnit x := by
  constructor
  · intro hv
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, val_zero] at hv
      have := len_pos (R := R)
      omega
    obtain ⟨u, hu, hxu⟩ := exists_unit_mul_pow_val hx
    rw [hv, pow_zero, one_mul] at hxu
    rwa [hxu]
  · intro hu
    exact val_eq_of_eq_pow_mul_unit (by have := len_pos (R := R); omega) hu (by rw [pow_zero, one_mul])

lemma val_eq_zero_iff_red_ne_zero {x : R} : val x = 0 ↔ red x ≠ 0 :=
  val_eq_zero_iff_isUnit.trans isUnit_iff_red_ne_zero

lemma val_mul (x y : R) : val (x * y) = min (len (R := R)) (val x + val y) := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_mul, val_zero]
    omega
  by_cases hy : y = 0
  · subst hy
    rw [mul_zero, val_zero]
    omega
  obtain ⟨ux, hux, hxu⟩ := exists_unit_mul_pow_val hx
  obtain ⟨uy, huy, hyu⟩ := exists_unit_mul_pow_val hy
  have hxy : x * y = (π (R := R)) ^ (val x + val y) * (ux * uy) := by
    calc
      x * y = ((π (R := R)) ^ val x * ux) * ((π (R := R)) ^ val y * uy) := by rw [← hxu, ← hyu]
      _ = ((π (R := R)) ^ val x * (π (R := R)) ^ val y) * (ux * uy) := by ring
      _ = (π (R := R)) ^ (val x + val y) * (ux * uy) := by rw [← pow_add]
  by_cases hlt : val x + val y < len (R := R)
  · rw [val_eq_of_eq_pow_mul_unit hlt (hux.mul huy) hxy, Nat.min_eq_right (le_of_lt hlt)]
  · have hge : len (R := R) ≤ val x + val y := by omega
    rw [hxy, π_pow_eq_zero_of_le hge, zero_mul, val_zero, Nat.min_eq_left hge]

lemma val_pow_π (c : ℕ) : val ((π (R := R)) ^ c) = min (len (R := R)) c := by
  by_cases hc : c < len (R := R)
  · rw [val_eq_of_eq_pow_mul_unit hc isUnit_one (mul_one _).symm, Nat.min_eq_right (le_of_lt hc)]
  · rw [π_pow_eq_zero_of_le (by omega), val_zero, Nat.min_eq_left (by omega)]

lemma val_pow_π_mul (c : ℕ) (x : R) :
    val ((π (R := R)) ^ c * x) = min (len (R := R)) (c + val x) := by
  rw [val_mul, val_pow_π]
  have := val_le_len x
  omega

lemma le_val_iff_exists_mul_pow {m : ℕ} {x : R} (hm : m ≤ len (R := R)) :
    m ≤ val x ↔ ∃ y : R, x = (π (R := R)) ^ m * y := by
  constructor
  · intro hmv
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, mul_zero]⟩
    · obtain ⟨u, _, hxu⟩ := exists_unit_mul_pow_val hx
      refine ⟨(π (R := R)) ^ (val x - m) * u, ?_⟩
      calc
        x = (π (R := R)) ^ val x * u := hxu
        _ = (π (R := R)) ^ (m + (val x - m)) * u := by rw [Nat.add_sub_of_le hmv]
        _ = (π (R := R)) ^ m * ((π (R := R)) ^ (val x - m) * u) := by rw [pow_add, mul_assoc]
  · rintro ⟨y, rfl⟩
    rw [val_pow_π_mul]
    omega

lemma val_add_ge_min (x y : R) : min (val x) (val y) ≤ val (x + y) := by
  set m := min (val x) (val y)
  have hm : m ≤ len (R := R) := le_trans (min_le_left _ _) (val_le_len x)
  obtain ⟨ax, hax⟩ := (le_val_iff_exists_mul_pow hm).1 (min_le_left _ _)
  obtain ⟨ay, hay⟩ := (le_val_iff_exists_mul_pow hm).1 (min_le_right _ _)
  exact (le_val_iff_exists_mul_pow hm).2 ⟨ax + ay, by rw [hax, hay, mul_add]⟩

lemma val_neg (x : R) : val (-x) = val x := by
  have h : -x = (-1 : R) * x := by ring
  rw [h, val_mul, val_eq_zero_iff_isUnit.2 isUnit_one.neg, zero_add,
      Nat.min_eq_right (val_le_len x)]

lemma val_sub_ge_min (x y : R) : min (val x) (val y) ≤ val (x - y) := by
  rw [sub_eq_add_neg, ← val_neg y]
  exact val_add_ge_min x (-y)

lemma mul_π_pow_eq_zero_iff {m : ℕ} {x : R} (hm : m ≤ len (R := R)) :
    (π (R := R)) ^ m * x = 0 ↔ ∃ y : R, x = (π (R := R)) ^ (len (R := R) - m) * y := by
  rw [← val_eq_len_iff, val_pow_π_mul,
      ← le_val_iff_exists_mul_pow (by omega : len (R := R) - m ≤ len (R := R))]
  have := val_le_len x
  omega

/-- The kernel of multiplication by `π` is `{π^(len - 1) * z | z : R}`, which has cardinality `q`. -/
lemma card_mul_π_eq_zero :
    (Finset.univ.filter (fun z : R => (π (R := R)) * z = 0)).card = q R := by
  have hmem : ∀ z : R, (π (R := R)) * z = 0 ↔ ∃ w : R, z = (π (R := R)) ^ (len (R := R) - 1) * w := by
    intro z
    have := mul_π_pow_eq_zero_iff (R := R) (m := 1) (x := z) (len_pos (R := R))
    simpa only [pow_one] using this
  let lift : F (R := R) → R := fun α => Classical.choose (red_surjective (R := R) α)
  have hlift : ∀ α : F (R := R), red (lift α) = α :=
    fun α => Classical.choose_spec (red_surjective (R := R) α)
  let φ : F (R := R) → R := fun α => (π (R := R)) ^ (len (R := R) - 1) * lift α
  have hφ_mem : ∀ α, φ α ∈ Finset.univ.filter (fun z : R => (π (R := R)) * z = 0) := by
    intro α
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hmem _).2 ⟨lift α, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro α β hαβ
    have hdiff : (π (R := R)) ^ (len (R := R) - 1) * (lift α - lift β) = 0 := by
      dsimp [φ] at hαβ
      rw [mul_sub, hαβ, sub_self]
    have h1 : len (R := R) - 1 ≤ len (R := R) := Nat.sub_le _ _
    obtain ⟨w, hw⟩ := (mul_π_pow_eq_zero_iff (R := R) h1).1 hdiff
    have hexp : len (R := R) - (len (R := R) - 1) = 1 := by
      have := len_pos (R := R); omega
    rw [hexp, pow_one] at hw
    have hred0 : red (lift α - lift β) = 0 := (ker_red _).2 ⟨w, hw⟩
    rw [map_sub, hlift, hlift, sub_eq_zero] at hred0
    exact hred0
  have hφ_surj : ∀ z ∈ Finset.univ.filter (fun z : R => (π (R := R)) * z = 0), ∃ α, φ α = z := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨w, rfl⟩ := (hmem z).1 hz.2
    refine ⟨red w, ?_⟩
    dsimp [φ]
    have hker : red (lift (red w) - w) = 0 := by rw [map_sub, hlift, sub_self]
    obtain ⟨u, hu⟩ := (ker_red _).1 hker
    have hsub : (π (R := R)) ^ (len (R := R) - 1) * (lift (red w) - w) = 0 := by
      rw [hu, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (len_pos (R := R)), π_pow_len, zero_mul]
    rw [mul_sub, sub_eq_zero] at hsub
    exact hsub
  symm
  refine Finset.card_bij (fun α _ => φ α) (fun α _ => hφ_mem α) (fun α _ β _ h => hφ_inj h) ?_
  intro z hz
  obtain ⟨α, rfl⟩ := hφ_surj z hz
  exact ⟨α, Finset.mem_univ _, rfl⟩

/-- Every element in the residue fiber `{r : R | red r = α}` has exactly `q` preimages
under `y ↦ a + π * y` (when `red a = α`). -/
lemma card_preimage_shift {a r : R} (har : red r = red a) :
    (Finset.univ.filter (fun y : R => a + (π (R := R)) * y = r)).card = q R := by
  have hker : red (r - a) = 0 := by rw [map_sub, har, sub_self]
  obtain ⟨y₀, hy₀⟩ := (ker_red (r - a)).1 hker
  have hiff : ∀ y : R, a + (π (R := R)) * y = r ↔ (π (R := R)) * (y - y₀) = 0 := by
    intro y
    constructor
    · intro h
      have h1 : (π (R := R)) * y = r - a := eq_sub_of_add_eq' h
      rw [mul_sub, h1, ← hy₀, sub_self]
    · intro h
      rw [mul_sub, sub_eq_zero] at h
      rw [h, ← hy₀, add_sub_cancel]
  rw [← card_mul_π_eq_zero (R := R)]
  refine Finset.card_bij (fun y _ => y - y₀) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, (hiff y).1 hy.2⟩
  · intro y₁ _ y₂ _ h
    exact sub_left_inj.1 h
  · intro z hz
    rw [Finset.mem_filter] at hz
    refine ⟨z + y₀, ?_, add_sub_cancel_right z y₀⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hiff (z + y₀)).2 (by rw [add_sub_cancel_right]; exact hz.2)⟩

/-- Key uniform-sampling fiber identity: averaging `g` over the residue fiber `{r | red r = α}`
is identical to averaging `y ↦ g (a + π * y)` over the entire ring `R`, scaled by `1 / q`. -/
lemma sum_shift_eq_q_mul_sum_fiber {α : F (R := R)} {a : R} (ha : red a = α) (g : R → ℝ) :
    ∑ y : R, g (a + (π (R := R)) * y) =
      (q R : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : R => red r = α), g r := by
  have hmaps : ∀ y ∈ (Finset.univ : Finset R),
      a + (π (R := R)) * y ∈ Finset.univ.filter (fun r : R => red r = α) := by
    intro y _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [map_add, map_mul, ha, red_π, zero_mul, add_zero]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (g := fun y : R => a + (π (R := R)) * y)
      (f := fun y => g (a + (π (R := R)) * y))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_filter] at hr
  have hcongr : ∑ y ∈ Finset.univ.filter (fun y : R => a + (π (R := R)) * y = r),
      g (a + (π (R := R)) * y) =
      ∑ _y ∈ Finset.univ.filter (fun y : R => a + (π (R := R)) * y = r), g r := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.1 hy).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_preimage_shift (hr.2.trans ha.symm)]

/-- Every residue fiber `{r : R | red r = α}` has cardinality `|R| / q` (in `ℝ`: `|fiber| * q = |R|`). -/
lemma card_fiber_mul_q (α : F (R := R)) :
    (q R : ℝ) * ((Finset.univ.filter (fun r : R => red r = α)).card : ℝ) =
      (Fintype.card R : ℝ) := by
  obtain ⟨a, ha⟩ := red_surjective (R := R) α
  have h := sum_shift_eq_q_mul_sum_fiber ha (fun _ => (1 : ℝ))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h.symm

lemma card_R_pos : 0 < Fintype.card R := Fintype.card_pos

lemma avg_eq_sum_fibers (g : R → ℝ) :
    (∑ r : R, g r) / (Fintype.card R : ℝ) =
      (∑ α : F (R := R),
        (∑ r ∈ Finset.univ.filter (fun r : R => red r = α), g r) /
          (Fintype.card R : ℝ)) := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := red) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]

lemma avg_fiber_eq_shift_avg {α : F (R := R)} {a : R} (ha : red a = α) (g : R → ℝ) :
    (∑ r ∈ Finset.univ.filter (fun r : R => red r = α), g r) / (Fintype.card R : ℝ) =
      ((∑ y : R, g (a + (π (R := R)) * y)) / (Fintype.card R : ℝ)) / (q R : ℝ) := by
  have hq : (q R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (q_pos (R := R)))
  rw [sum_shift_eq_q_mul_sum_fiber ha g]
  field_simp [hq]

end Basic

section HasseHensel

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [FiniteChainRing R]

/-- Reduction of a polynomial `f : R[X]` modulo `π` to `F[X]`. -/
noncomputable def redPoly (f : R[X]) : (F (R := R))[X] := f.map red

/-- A polynomial `f ∈ R[X]` is primitive if its reduction modulo `π` is nonzero. -/
def IsPrimitive (f : R[X]) : Prop := redPoly f ≠ 0

lemma isPrimitive_of_monic {f : R[X]} (hf : f.Monic) : IsPrimitive f := by
  intro h0
  have hmon : (redPoly f).Monic := hf.map red
  rw [h0] at hmon
  simp [Polynomial.Monic] at hmon

/-- Refined Hensel–Hasse content factorization at a root `α ∈ F` of `redPoly f` with lift `a : R`:
in addition to `hensel_hasse_factorization`, whenever the Hasse content `c` is strictly smaller
than the root multiplicity `m = (redPoly f).rootMultiplicity α`, the lifted primitive polynomial `G`
satisfies the strict degree drop `(redPoly G).natDegree ≤ c - 1`. -/
theorem hensel_hasse_factorization_strict
    {f : R[X]} (hf : IsPrimitive f) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ len (R := R))
    {α : F (R := R)} (hroot : (redPoly f).IsRoot α)
    {a : R} (ha : red a = α) :
    let m := (redPoly f).rootMultiplicity α
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ c ≤ m ∧
      (c = k ∧ (∀ y : R, k ≤ val (f.eval (a + (π (R := R)) * y))) ∨
       (c < k ∧ ∃ G : R[X], IsPrimitive G ∧
         (redPoly G).natDegree ≤ (if c = m then m else c - 1) ∧
         ∀ y : R, f.eval (a + (π (R := R)) * y) = (π (R := R)) ^ c * G.eval y)) := by
  intro m
  have hm_pos : 1 ≤ m := by
    have hpos : 0 < m := (Polynomial.rootMultiplicity_pos hf).2 hroot
    omega
  set T : R[X] := Polynomial.taylor a f
  have hT_map : redPoly T = Polynomial.taylor α (redPoly f) := by
    dsimp [redPoly, T]
    rw [Polynomial.map_taylor, ha]
  have hT_dvd : (Polynomial.X - Polynomial.C α) ^ m ∣ redPoly f :=
    Polynomial.pow_rootMultiplicity_dvd (redPoly f) α
  have hT_not_dvd : ¬ (Polynomial.X - Polynomial.C α) ^ (m + 1) ∣ redPoly f := by
    rw [← Polynomial.le_rootMultiplicity_iff hf]
    omega
  have hXm_dvd : (Polynomial.X : (F (R := R))[X]) ^ m ∣ redPoly T := by
    obtain ⟨q, hq⟩ := hT_dvd
    refine ⟨Polynomial.taylor α q, ?_⟩
    rw [hT_map, hq, Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X_sub_C]
  have hXm1_not_dvd : ¬ (Polynomial.X : (F (R := R))[X]) ^ (m + 1) ∣ redPoly T := by
    intro ⟨q, hq⟩
    apply hT_not_dvd
    refine ⟨Polynomial.taylor (-α) q, ?_⟩
    have hinv := congrArg (Polynomial.taylor (-α)) hq
    rw [hT_map, Polynomial.taylor_taylor, neg_add_cancel, Polynomial.taylor_zero,
        Polynomial.taylor_mul, Polynomial.taylor_pow, Polynomial.taylor_X,
        map_neg, ← sub_eq_add_neg] at hinv
    exact hinv
  have hT_coeff_lt : ∀ i < m, (redPoly T).coeff i = 0 := by
    intro i hi
    obtain ⟨q, hq⟩ := hXm_dvd
    rw [hq, Polynomial.coeff_X_pow_mul']
    simp [not_le.2 hi]
  have hT_coeff_m_ne : (redPoly T).coeff m ≠ 0 := by
    intro hm0
    apply hXm1_not_dvd
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    by_cases hdm : d < m
    · exact hT_coeff_lt d hdm
    · have : d = m := by omega
      rwa [this]
  have hval_Tm : val (T.coeff m) = 0 := by
    rw [val_eq_zero_iff_red_ne_zero]
    simpa [redPoly, Polynomial.coeff_map] using hT_coeff_m_ne
  have hval_T0_pos : 1 ≤ val (T.coeff 0) := by
    have h0 : red (T.coeff 0) = 0 := by
      simpa [redPoly, Polynomial.coeff_map] using hT_coeff_lt 0 (by omega)
    by_contra hlt
    have hv0 : val (T.coeff 0) = 0 := by omega
    exact (val_eq_zero_iff_red_ne_zero.1 hv0) h0
  have hm_le_deg : m ≤ T.natDegree := by
    by_contra hgt
    have h0 : T.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, val_zero] at hval_Tm
    have := len_pos (R := R)
    omega
  let S_idx : Finset ℕ := Finset.range (T.natDegree + 1)
  have hS_ne : S_idx.Nonempty := ⟨m, Finset.mem_range.2 (by omega)⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S_idx.exists_min_image (fun i => val (T.coeff i) + i) hS_ne
  set c₀ : ℕ := val (T.coeff i₀) + i₀
  have hc₀_le_all : ∀ i : ℕ, c₀ ≤ val (T.coeff i) + i := by
    intro i
    by_cases hi : i ≤ T.natDegree
    · exact hi₀_min i (Finset.mem_range.2 (by omega))
    · have h0 : T.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hc₀_le_m : c₀ ≤ m := by
        have := hi₀_min m (Finset.mem_range.2 (by omega))
        rw [hval_Tm, zero_add] at this
        exact this
      rw [h0, val_zero]
      omega
  have hc₀_le_m : c₀ ≤ m := by
    have := hc₀_le_all m
    rw [hval_Tm, zero_add] at this
    exact this
  have hc₀_pos : 1 ≤ c₀ := by
    by_cases hi₀0 : i₀ = 0
    · dsimp [c₀]; rw [hi₀0]; omega
    · dsimp [c₀]; omega
  have heval_T : ∀ y : R,
      f.eval (a + (π (R := R)) * y) =
        ∑ i ∈ Finset.range (T.natDegree + 1), T.coeff i * ((π (R := R)) * y) ^ i := by
    intro y
    have h1 : f.eval (a + (π (R := R)) * y) = T.eval ((π (R := R)) * y) := by
      rw [add_comm, ← Polynomial.taylor_eval]
    rw [h1, Polynomial.eval_eq_sum_range]
  by_cases hck : k ≤ c₀
  · refine ⟨k, hk1, le_rfl, le_trans hck hc₀_le_m, Or.inl ⟨rfl, ?_⟩⟩
    intro y
    rw [heval_T y]
    suffices hsum : ∀ s : Finset ℕ,
        (∀ i ∈ s, k ≤ val (T.coeff i * ((π (R := R)) * y) ^ i)) →
        k ≤ val (∑ i ∈ s, T.coeff i * ((π (R := R)) * y) ^ i) by
      apply hsum
      intro i _
      have h1 : T.coeff i * ((π (R := R)) * y) ^ i =
          (π (R := R)) ^ i * (T.coeff i * y ^ i) := by rw [mul_pow]; ring
      rw [h1, val_pow_π_mul, val_mul]
      have := hc₀_le_all i
      have := val_le_len (T.coeff i)
      omega
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _; rw [Finset.sum_empty, val_zero]; exact hk
    · intro j s' hj ih hmem
      rw [Finset.sum_insert hj]
      have h1 := hmem j (Finset.mem_insert_self j s')
      have h2 := ih (fun i hi => hmem i (Finset.mem_insert_of_mem hi))
      exact le_trans (le_min h1 h2) (val_add_ge_min _ _)
  · have hc₀_lt_k : c₀ < k := by omega
    have hc₀_lt_len : c₀ < len (R := R) := lt_of_lt_of_le hc₀_lt_k hk
    have hdiv : ∀ i : ℕ, i ≤ c₀ → ∃ b : R, T.coeff i = (π (R := R)) ^ (c₀ - i) * b := by
      intro i hi
      have hle : c₀ - i ≤ val (T.coeff i) := by have := hc₀_le_all i; omega
      exact (le_val_iff_exists_mul_pow (by omega : c₀ - i ≤ len (R := R))).1 hle
    let b : ℕ → R := fun i =>
      if hi : i ≤ c₀ then Classical.choose (hdiv i hi)
      else (π (R := R)) ^ (i - c₀) * T.coeff i
    have hb_eq : ∀ i : ℕ, (π (R := R)) ^ c₀ * b i = T.coeff i * (π (R := R)) ^ i := by
      intro i
      dsimp [b]
      split_ifs with hi
      · have hspec := Classical.choose_spec (hdiv i hi)
        calc
          (π (R := R)) ^ c₀ * Classical.choose (hdiv i hi)
              = (π (R := R)) ^ i * ((π (R := R)) ^ (c₀ - i) * Classical.choose (hdiv i hi)) := by
                  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
          _ = (π (R := R)) ^ i * T.coeff i := by rw [← hspec]
          _ = T.coeff i * (π (R := R)) ^ i := mul_comm _ _
      · calc
          (π (R := R)) ^ c₀ * ((π (R := R)) ^ (i - c₀) * T.coeff i)
              = (π (R := R)) ^ (c₀ + (i - c₀)) * T.coeff i := by rw [← mul_assoc, ← pow_add]
          _ = (π (R := R)) ^ i * T.coeff i := by rw [Nat.add_sub_of_le (by omega)]
          _ = T.coeff i * (π (R := R)) ^ i := mul_comm _ _
    let G : R[X] := ∑ i ∈ Finset.range (T.natDegree + 1), Polynomial.monomial i (b i)
    have hG_coeff : ∀ i : ℕ, G.coeff i = if i ≤ T.natDegree then b i else 0 := by
      intro i
      change (Polynomial.lcoeff R i) (∑ j ∈ Finset.range (T.natDegree + 1), Polynomial.monomial j (b j)) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hi : i ≤ T.natDegree
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hni; exact absurd (Finset.mem_range.2 (by omega)) hni
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjl : j ≤ T.natDegree := by
          have := Finset.mem_range.1 hj; omega
        simp [show j ≠ i by omega]
    have hG_prim : IsPrimitive G := by
      intro h0
      have hi₀_le_deg : i₀ ≤ T.natDegree := by
        have := Finset.mem_range.1 hi₀_mem; omega
      have hi₀_le_c₀ : i₀ ≤ c₀ := by dsimp [c₀]; omega
      have hspec := Classical.choose_spec (hdiv i₀ hi₀_le_c₀)
      have hval_bi₀ : val (b i₀) = 0 := by
        have hbi₀ : b i₀ = Classical.choose (hdiv i₀ hi₀_le_c₀) := by simp [b, hi₀_le_c₀]
        rw [hbi₀]
        have h1 := congrArg val hspec
        rw [val_pow_π_mul] at h1
        have h2 : val (T.coeff i₀) = c₀ - i₀ := by dsimp [c₀]; omega
        omega
      have hred_ne : red (G.coeff i₀) ≠ 0 := by
        rw [hG_coeff i₀]
        simp only [hi₀_le_deg, ↓reduceIte]
        exact val_eq_zero_iff_red_ne_zero.1 hval_bi₀
      have hred_eq : red (G.coeff i₀) = 0 := by
        have := congrArg (fun p : (F (R := R))[X] => p.coeff i₀) h0
        simpa [redPoly, Polynomial.coeff_map] using this
      exact hred_ne hred_eq
    have hG_deg : (redPoly G).natDegree ≤ if c₀ = m then m else c₀ - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [redPoly, Polynomial.coeff_map, hG_coeff i]
      split_ifs with hdeg
      · by_cases hle : i ≤ c₀
        · have hc₀_lt_m : c₀ < m := by
            by_cases heq : c₀ = m
            · simp only [heq, ↓reduceIte] at hi; omega
            · omega
          have hi_eq : i = c₀ := by
            simp only [ne_of_lt hc₀_lt_m, ↓reduceIte] at hi
            omega
          subst hi_eq
          have hbc₀ : b c₀ = Classical.choose (hdiv c₀ le_rfl) := by simp [b]
          have hspec : T.coeff c₀ = (π (R := R)) ^ (c₀ - c₀) * b c₀ := by
            rw [hbc₀]; exact Classical.choose_spec (hdiv c₀ le_rfl)
          rw [Nat.sub_self, pow_zero, one_mul] at hspec
          rw [← hspec]
          simpa [redPoly, Polynomial.coeff_map] using hT_coeff_lt c₀ hc₀_lt_m
        · simp only [b, hle, ↓reduceDIte, map_mul, map_pow, red_π,
            zero_pow (by omega : i - c₀ ≠ 0), zero_mul]
      · exact map_zero red
    have hG_eval : ∀ y : R, f.eval (a + (π (R := R)) * y) = (π (R := R)) ^ c₀ * G.eval y := by
      intro y
      rw [heval_T y]
      change _ = (π (R := R)) ^ c₀ * (Polynomial.evalRingHom y)
        (∑ i ∈ Finset.range (T.natDegree + 1), Polynomial.monomial i (b i))
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change T.coeff i * ((π (R := R)) * y) ^ i =
        (π (R := R)) ^ c₀ * (Polynomial.monomial i (b i)).eval y
      rw [Polynomial.eval_monomial, mul_pow]
      calc
        T.coeff i * ((π (R := R)) ^ i * y ^ i)
            = (T.coeff i * (π (R := R)) ^ i) * y ^ i := by ring
        _ = ((π (R := R)) ^ c₀ * b i) * y ^ i := by rw [hb_eq i]
        _ = (π (R := R)) ^ c₀ * (b i * y ^ i) := by ring
    exact ⟨c₀, hc₀_pos, le_of_lt hc₀_lt_k, hc₀_le_m,
      Or.inr ⟨hc₀_lt_k, G, hG_prim, hG_deg, hG_eval⟩⟩

/-- Exact Hensel–Hasse content factorization at a root `α ∈ F` of `redPoly f` with lift `a : R`.
For any `1 ≤ k ≤ len R`, there exists `c` with `1 ≤ c ≤ min k m` (where `m` is the root
multiplicity of `α` in `redPoly f`) such that either:
- `c = k` and `k ≤ val (f.eval (a + π * y))` for all `y : R`, OR
- `c < k` and there exists a primitive polynomial `G : R[X]` with `(redPoly G).natDegree ≤ c`
  such that `f.eval (a + π * y) = π ^ c * G.eval y` for all `y : R`. -/
theorem hensel_hasse_factorization
    {f : R[X]} (hf : IsPrimitive f) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ len (R := R))
    {α : F (R := R)} (hroot : (redPoly f).IsRoot α)
    {a : R} (ha : red a = α) :
    let m := (redPoly f).rootMultiplicity α
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧ c ≤ m ∧
      (c = k ∧ (∀ y : R, k ≤ val (f.eval (a + (π (R := R)) * y))) ∨
       (c < k ∧ ∃ G : R[X], IsPrimitive G ∧ (redPoly G).natDegree ≤ c ∧
         ∀ y : R, f.eval (a + (π (R := R)) * y) = (π (R := R)) ^ c * G.eval y)) := by
  intro m
  obtain ⟨c, hc1, hck, hcm, hcase⟩ := hensel_hasse_factorization_strict hf hk1 hk hroot ha
  refine ⟨c, hc1, hck, hcm, ?_⟩
  rcases hcase with h1 | ⟨hclt, G, hG_prim, hG_deg, hG_eval⟩
  · exact Or.inl h1
  · refine Or.inr ⟨hclt, G, hG_prim, le_trans hG_deg ?_, hG_eval⟩
    split_ifs with heq
    · omega
    · omega

/-- Division-free Hensel lift of a polynomial `g : R[X]` of degree `≤ c` to the fiber at `a : R`:
`henselLift a c g = ∑_{i=0}^c (g.coeff i * π^(c - i)) * (X - a)^i`.
When `g` is monic of degree `c`, `henselLift a c g` is monic of degree `c`, reduces mod `π`
to `(X - red a)^c`, and satisfies `(henselLift a c g).eval (a + π * y) = π^c * g.eval y`. -/
noncomputable def henselLift (a : R) (c : ℕ) (g : R[X]) : R[X] :=
  ∑ i ∈ Finset.range (c + 1),
    Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) * (Polynomial.X - Polynomial.C a) ^ i

lemma henselLift_natDegree_le (a : R) (c : ℕ) (g : R[X]) :
    (henselLift a c g).natDegree ≤ c := by
  unfold henselLift
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hic : i ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc
    (Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) *
        (Polynomial.X - Polynomial.C a) ^ i).natDegree
        ≤ ((Polynomial.X - Polynomial.C a) ^ i).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ = i := by
          rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    _ ≤ c := hic

lemma henselLift_monic_and_natDegree {a : R} {c : ℕ} {g : R[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = c) :
    (henselLift a c g).Monic ∧ (henselLift a c g).natDegree = c := by
  have hsplit : henselLift a c g =
      (∑ i ∈ Finset.range c,
        Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) * (Polynomial.X - Polynomial.C a) ^ i) +
      (Polynomial.X - Polynomial.C a) ^ c := by
    unfold henselLift
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hlc : g.coeff c = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hlc, map_one, one_mul]
  have hmon_top : ((Polynomial.X - Polynomial.C a) ^ c).Monic :=
    (Polynomial.monic_X_sub_C a).pow c
  have hdeg_top : ((Polynomial.X - Polynomial.C a) ^ c).natDegree = c := by
    rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  set low : R[X] := ∑ i ∈ Finset.range c,
    Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) * (Polynomial.X - Polynomial.C a) ^ i
  have hlow_lt : low.degree < ((Polynomial.X - Polynomial.C a) ^ c).degree := by
    rw [Polynomial.degree_eq_natDegree hmon_top.ne_zero, hdeg_top]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe c)).2 ?_
    intro i hi
    have hil : i < c := Finset.mem_range.1 hi
    have hmon_i : ((Polynomial.X - Polynomial.C a) ^ i).Monic :=
      (Polynomial.monic_X_sub_C a).pow i
    calc
      (Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) *
          (Polynomial.X - Polynomial.C a) ^ i).degree
          ≤ (Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i))).degree +
            ((Polynomial.X - Polynomial.C a) ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : WithBot ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · rw [Polynomial.degree_eq_natDegree hmon_i.ne_zero,
                  (Polynomial.monic_X_sub_C a).natDegree_pow,
                  Polynomial.natDegree_X_sub_C, mul_one]
      _ < (c : WithBot ℕ) := by
            rw [zero_add]
            exact WithBot.coe_lt_coe.2 hil
  rw [hsplit]
  constructor
  · rw [add_comm]
    exact hmon_top.add_of_left hlow_lt
  · rw [add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hlow_lt, hdeg_top]

lemma redPoly_henselLift {a : R} {c : ℕ} {g : R[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = c) :
    redPoly (henselLift a c g) = (Polynomial.X - Polynomial.C (red a)) ^ c := by
  unfold redPoly henselLift
  rw [Polynomial.map_sum, Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range c,
      Polynomial.map red
        (Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) * (Polynomial.X - Polynomial.C a) ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hil : i < c := Finset.mem_range.1 hi
    rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_pow, red_π,
        zero_pow (by omega : c - i ≠ 0), mul_zero, map_zero, zero_mul]
  rw [hzero, zero_add, Nat.sub_self, pow_zero, mul_one]
  have hlc : g.coeff c = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  rw [hlc, map_one, one_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

lemma eval_henselLift_shift {a : R} {c : ℕ} {g : R[X]} (hdeg : g.natDegree ≤ c) (y : R) :
    (henselLift a c g).eval (a + (π (R := R)) * y) = (π (R := R)) ^ c * g.eval y := by
  unfold henselLift
  change (Polynomial.evalRingHom (a + (π (R := R)) * y))
      (∑ i ∈ Finset.range (c + 1),
        Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) * (Polynomial.X - Polynomial.C a) ^ i) = _
  rw [map_sum]
  have heval_g : g.eval y = ∑ i ∈ Finset.range (c + 1), g.coeff i * y ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) y
  rw [heval_g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hic : i ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  change (Polynomial.C (g.coeff i * (π (R := R)) ^ (c - i)) *
      (Polynomial.X - Polynomial.C a) ^ i).eval (a + (π (R := R)) * y) = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left, mul_pow]
  calc
    g.coeff i * (π (R := R)) ^ (c - i) * ((π (R := R)) ^ i * y ^ i)
        = g.coeff i * ((π (R := R)) ^ (c - i) * (π (R := R)) ^ i) * y ^ i := by ring
    _ = g.coeff i * (π (R := R)) ^ c * y ^ i := by rw [← pow_add, Nat.sub_add_cancel hic]
    _ = (π (R := R)) ^ c * (g.coeff i * y ^ i) := by ring

/-- Every nonzero polynomial `e : R[X]` factors as `C (π ^ u) * f` where `u < len R`,
`f` is primitive, `f.natDegree ≤ e.natDegree`, and `u ≤ val (e.eval r)` for all `r : R`. -/
theorem exists_content_factorization {e : R[X]} (he : e ≠ 0) :
    ∃ (u : ℕ) (f : R[X]), u < len (R := R) ∧ IsPrimitive f ∧
      f.natDegree ≤ e.natDegree ∧
      e = Polynomial.C ((π (R := R)) ^ u) * f ∧
      ∀ r : R, u ≤ val (e.eval r) := by
  let S : Finset ℕ := Finset.range (e.natDegree + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := S.exists_min_image (fun i => val (e.coeff i)) hS_ne
  set u : ℕ := val (e.coeff i₀)
  have hu_lt : u < len (R := R) := by
    have hlc_ne : e.coeff e.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 he
    have hle := hi₀_min e.natDegree (Finset.mem_range.2 (Nat.lt_succ_self _))
    exact lt_of_le_of_lt hle (val_lt_len_of_ne_zero hlc_ne)
  have hu_le : ∀ i ≤ e.natDegree, u ≤ val (e.coeff i) :=
    fun i hi => hi₀_min i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hdiv : ∀ i : ℕ, i ≤ e.natDegree → ∃ b : R, e.coeff i = (π (R := R)) ^ u * b :=
    fun i hi => (le_val_iff_exists_mul_pow (le_of_lt hu_lt)).1 (hu_le i hi)
  let b : ℕ → R := fun i => if hi : i ≤ e.natDegree then Classical.choose (hdiv i hi) else 0
  let f : R[X] := ∑ i ∈ Finset.range (e.natDegree + 1), Polynomial.monomial i (b i)
  have hf_coeff : ∀ i : ℕ, f.coeff i = b i := by
    intro i
    change (Polynomial.lcoeff R i) (∑ j ∈ Finset.range (e.natDegree + 1), Polynomial.monomial j (b j)) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hi : i ≤ e.natDegree
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hni; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) hni
    · simp only [b, hi, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjl : j ≤ e.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp [show j ≠ i by omega]
  have hf_deg : f.natDegree ≤ e.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hf_coeff i]
    have hnotle : ¬ i ≤ e.natDegree := by omega
    simp [b, hnotle]
  have he_eq : e = Polynomial.C ((π (R := R)) ^ u) * f := by
    ext i
    rw [Polynomial.coeff_C_mul, hf_coeff i]
    by_cases hi : i ≤ e.natDegree
    · simp only [b, hi, ↓reduceDIte]
      exact Classical.choose_spec (hdiv i hi)
    · simp only [b, hi, ↓reduceDIte, mul_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hf_prim : IsPrimitive f := by
    intro h0
    have hi₀_le : i₀ ≤ e.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀_mem)
    have hspec := Classical.choose_spec (hdiv i₀ hi₀_le)
    have hval0 : val (b i₀) = 0 := by
      have hbi₀ : b i₀ = Classical.choose (hdiv i₀ hi₀_le) := by simp [b, hi₀_le]
      rw [hbi₀]
      have h1 := congrArg val hspec
      rw [val_pow_π_mul] at h1
      omega
    have hred_ne : red (f.coeff i₀) ≠ 0 := by
      rw [hf_coeff i₀]
      exact val_eq_zero_iff_red_ne_zero.1 hval0
    have hred_eq : red (f.coeff i₀) = 0 := by
      have := congrArg (fun p : (F (R := R))[X] => p.coeff i₀) h0
      simpa [redPoly, Polynomial.coeff_map] using this
    exact hred_ne hred_eq
  refine ⟨u, f, hu_lt, hf_prim, hf_deg, he_eq, ?_⟩
  intro r
  rw [he_eq, Polynomial.eval_mul, Polynomial.eval_C, val_pow_π_mul]
  omega

end HasseHensel

end FiniteChainRing

section ZModInstance

/-- Every prime-power quotient `ZMod (p ^ k)` (`p` prime, `k ≥ 1`) is a `FiniteChainRing`
with uniformizer `p`, length `k`, and residue field `ZMod p`. -/
@[instance_reducible]
def zmodPowFiniteChainRing (p k : ℕ) [Fact (Nat.Prime p)] (hk : 1 ≤ k) :
    FiniteChainRing (ZMod (p ^ k)) where
  F := ZMod p
  π := (p : ZMod (p ^ k))
  len := k
  len_pos := hk
  red := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  red_surjective := by
    intro y
    refine ⟨(y.val : ZMod (p ^ k)), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  ker_red := by
    intro x
    have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
    have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
    have : NeZero (p ^ k) := ⟨ne_of_gt hpk_pos⟩
    have hred_val : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x = (x.val : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
    rw [hred_val, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨(m : ZMod (p ^ k)), ?_⟩
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [hm, Nat.cast_mul]
    · rintro ⟨y, rfl⟩
      have hcast : ((p : ZMod (p ^ k)) * y).val = (p * y.val) % (p ^ k) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.val_natCast]
      rw [hcast]
      have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
      exact (Nat.dvd_mod_iff hdvd).2 (dvd_mul_right p y.val)
  π_pow_len := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  π_pow_pred_ne_zero := by
    rw [← Nat.cast_pow, ne_eq, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp1 (by omega)
    have hpos : 0 < p ^ (k - 1) := pow_pos (by omega) _
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.2 hlt)

instance instFiniteChainRingZModPow (p k : ℕ) [Fact (Nat.Prime p)] [NeZero k] :
    FiniteChainRing (ZMod (p ^ k)) :=
  zmodPowFiniteChainRing p k (Nat.pos_of_ne_zero (NeZero.ne k))

lemma zmodPow_q (p k : ℕ) [Fact (Nat.Prime p)] [NeZero k] :
    FiniteChainRing.q (ZMod (p ^ k)) = p := by
  change Fintype.card (ZMod p) = p
  exact ZMod.card p

lemma zmodPow_len (p k : ℕ) [Fact (Nat.Prime p)] [NeZero k] :
    FiniteChainRing.len (R := ZMod (p ^ k)) = k := rfl

lemma zmodPow_π (p k : ℕ) [Fact (Nat.Prime p)] [NeZero k] :
    FiniteChainRing.π (R := ZMod (p ^ k)) = (p : ZMod (p ^ k)) := rfl

end ZModInstance

section TruncPolyInstance

/-- The equal-characteristic truncated polynomial ring `F[T]/(T^k)` over a finite field `F`. -/
abbrev TruncPoly (F : Type*) [Field F] (k : ℕ) :=
  F[X] ⧸ Ideal.span {(Polynomial.X : F[X]) ^ k}

private lemma mem_span_X_pow_iff {F : Type*} [Field F] {k : ℕ} {p : F[X]} :
    p ∈ Ideal.span {(Polynomial.X : F[X]) ^ k} ↔ ∀ i < k, p.coeff i = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

/-- Explicit equivalence `F[T]/(T^k) ≃ (Fin k → F)` reading off the first `k` coefficients. -/
noncomputable def truncPolyEquivFinFun (F : Type*) [Field F] (k : ℕ) :
    TruncPoly F k ≃ (Fin k → F) where
  toFun := Quotient.lift (fun p : F[X] => fun i : Fin k => p.coeff i.1) (by
    intro a b hab
    have hmem : a - b ∈ Ideal.span {(Polynomial.X : F[X]) ^ k} :=
      (Submodule.quotientRel_def _).1 hab
    have hcoeff := mem_span_X_pow_iff.1 hmem
    funext i
    have h0 := hcoeff i.1 i.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0)
  invFun := fun v => Ideal.Quotient.mk _ (∑ i : Fin k, Polynomial.monomial i.1 (v i))
  left_inv := by
    intro x
    refine Quotient.inductionOn' x fun p => ?_
    change Ideal.Quotient.mk _ (∑ i : Fin k, Polynomial.monomial i.1 (p.coeff i.1)) =
      Ideal.Quotient.mk _ p
    rw [Ideal.Quotient.eq, mem_span_X_pow_iff]
    intro j hj
    rw [Polynomial.coeff_sub]
    have hsum : (∑ i : Fin k, Polynomial.monomial i.1 (p.coeff i.1)).coeff j = p.coeff j := by
      change (Polynomial.lcoeff F j) (∑ i : Fin k, Polynomial.monomial i.1 (p.coeff i.1)) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hij
        have hne : i.1 ≠ j := fun h => hij (Fin.ext h)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum, sub_self]
  right_inv := by
    intro v
    funext j
    change (Polynomial.lcoeff F j.1) (∑ i : Fin k, Polynomial.monomial i.1 (v i)) = v j
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

noncomputable instance instFintypeTruncPoly (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Fintype (TruncPoly F k) :=
  Fintype.ofEquiv (Fin k → F) (truncPolyEquivFinFun F k).symm

noncomputable instance instDecidableEqTruncPoly (F : Type*) [Field F] [DecidableEq F] (k : ℕ) :
    DecidableEq (TruncPoly F k) :=
  (truncPolyEquivFinFun F k).decidableEq

/-- Every equal-characteristic truncated polynomial ring `F[T]/(T^k)` over a finite field `F`
with `k ≥ 1` is a `FiniteChainRing` with uniformizer `T = mk X`, length `k`, and residue field `F`. -/
@[instance_reducible]
noncomputable def truncPolyFiniteChainRing (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (hk : 1 ≤ k) : FiniteChainRing (TruncPoly F k) where
  F := F
  π := Ideal.Quotient.mk _ Polynomial.X
  len := k
  len_pos := hk
  red := Ideal.Quotient.lift (Ideal.span {(Polynomial.X : F[X]) ^ k}) (Polynomial.evalRingHom 0) (by
    intro p hp
    have hcoeff := mem_span_X_pow_iff.1 hp
    change p.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact hcoeff 0 (by omega))
  red_surjective := by
    intro α
    refine ⟨Ideal.Quotient.mk _ (Polynomial.C α), ?_⟩
    simp
  ker_red := by
    intro x
    refine Quotient.inductionOn' x fun p => ?_
    change p.eval 0 = 0 ↔ ∃ y : TruncPoly F k,
      Ideal.Quotient.mk _ p = Ideal.Quotient.mk _ Polynomial.X * y
    constructor
    · intro h0
      have hdvd : Polynomial.X ∣ p := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        exact h0
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨Ideal.Quotient.mk _ q, ?_⟩
      rw [← map_mul, ← hq]
    · rintro ⟨y, hy⟩
      refine Quotient.inductionOn' y (fun q hq => ?_) hy
      change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : F[X]) ^ k}) p =
        Ideal.Quotient.mk _ Polynomial.X * Ideal.Quotient.mk _ q at hq
      rw [← map_mul, Ideal.Quotient.eq, mem_span_X_pow_iff] at hq
      have h0 := hq 0 (by omega)
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, sub_zero] at h0
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact h0
  π_pow_len := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  π_pow_pred_ne_zero := by
    rw [← map_pow, ne_eq, Ideal.Quotient.eq_zero_iff_mem, mem_span_X_pow_iff]
    intro h
    have h0 := h (k - 1) (by omega)
    rw [Polynomial.coeff_X_pow_self] at h0
    exact one_ne_zero h0

noncomputable instance instFiniteChainRingTruncPoly (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) [NeZero k] : FiniteChainRing (TruncPoly F k) :=
  truncPolyFiniteChainRing F k (Nat.pos_of_ne_zero (NeZero.ne k))

lemma truncPoly_q (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) [NeZero k] :
    FiniteChainRing.q (TruncPoly F k) = Fintype.card F := rfl

lemma truncPoly_len (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) [NeZero k] :
    FiniteChainRing.len (R := TruncPoly F k) = k := rfl

lemma truncPoly_π (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) [NeZero k] :
    FiniteChainRing.π (R := TruncPoly F k) = Ideal.Quotient.mk _ Polynomial.X := rfl

end TruncPolyInstance

end RingSumcheckHensel
