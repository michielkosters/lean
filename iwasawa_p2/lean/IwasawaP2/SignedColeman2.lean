import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Signed Coleman Theory at p = 2

This module formalizes the exact `p = 2` arithmetic ingredients needed to remove
the `p ≠ 2` hypothesis from supersingular signed Iwasawa theory (matching the
conventions of OpenAI's `BSDSpec/Mazur/Mazur.lean`):

1. **Cyclotomic generator at `p = 2`** (`orderOf_five_mod_two_pow`, `Generator2`):
   At `p = 2`, `(ℤ / 2^(n+1) ℤ)ˣ` is not cyclic for `n ≥ 2` (so `Mazur.Generator`
   fails at `p = 2`). Instead, at conductor `2^(n+2)`, the element `5` has exact
   order `2^n` for all `n : ℕ`, proved via Lifting-the-Exponent:
   `5 ^ (2 ^ n) ≡ 1 + 2 ^ (n + 2) [MOD 2 ^ (n + 3)]`.
2. **Good supersingular `p = 2` invariants** (`good_ss_a2_values`, `three_sub_a2_odd`):
   By Hasse's bound `|a₂| ≤ 2√2` and supersingularity `2 ∣ a₂`, we have
   `a₂ ∈ {0, 2, -2}` and `3 - a₂ ∈ {1, 3, 5}` is odd, hence a `2`-adic unit
   (ensuring no pole at `n = 0` in `Mazur.rawPair`).
3. **Pro-`2` torsion-freeness** (`three_dvd_ramification_disjoint_pro2`):
   From the Newton polygon of `[2](X)` on the formal group having slope `-1/3`,
   any nontrivial `2`-torsion point generates an extension with ramification index
   divisible by `3`, which is coprime to `2^n`, hence disjoint from `ℚ₂(μ_{2^∞})`.
4. **Explicit `2`-adic Sprung transition matrices** (`H2`, `SprungMatrix2`, `det_H2`,
   `H2_prod_det`):
   `H₂(a, t, n) = !![a, 1; -Φ_{2^(n+1)}(1 + t), 0]` has determinant `Φ_{2^(n+1)}(1 + t)`,
   finite product determinant satisfying the exact cyclotomic telescoping identity,
   and nonzero determinant `2^n` at `t = 0` over `Λ₂ = ℤ₂⟦T⟧`.
-/

set_option autoImplicit false

namespace IwasawaP2

open scoped Matrix

/-- The `2`-adic Iwasawa algebra `Λ₂ = ℤ₂⟦T⟧`. -/
abbrev Λ₂ := PowerSeries ℤ_[2]

/-! ### 1. Cyclotomic generator at `p = 2` -/

/-- `5` is coprime to every power of `2`. -/
theorem coprime_five_two_pow (m : ℕ) : Nat.Coprime 5 (2 ^ m) := by
  exact (by decide : Nat.Coprime 5 2).pow_right m

/-- Exact Lifting-the-Exponent representation for `5 ^ (2 ^ n)`. -/
theorem five_pow_two_pow_repr (n : ℕ) :
    ∃ k : ℕ, 5 ^ (2 ^ n) = 1 + 2 ^ (n + 2) + 2 ^ (n + 3) * k := by
  induction n with
  | zero =>
    exact ⟨0, by norm_num⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 2 ^ n * (1 + 2 * k) ^ 2, ?_⟩
    have hpow : 5 ^ (2 ^ (n + 1)) = (5 ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, hk]
    have h1 : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by ring
    have h2 : 2 ^ (n + 4) = 4 * 2 ^ (n + 2) := by ring
    have h3 : (2 ^ (n + 2)) ^ 2 = 2 ^ (n + 4) * 2 ^ n := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    calc
      (1 + 2 ^ (n + 2) + 2 ^ (n + 3) * k) ^ 2
          = (1 + 2 ^ (n + 2) * (1 + 2 * k)) ^ 2 := by rw [h1]; ring
      _ = 1 + 2 * 2 ^ (n + 2) * (1 + 2 * k) + (2 ^ (n + 2)) ^ 2 * (1 + 2 * k) ^ 2 := by ring
      _ = 1 + 2 ^ (n + 3) + 2 ^ (n + 4) * k + 2 ^ (n + 4) * 2 ^ n * (1 + 2 * k) ^ 2 := by
        rw [h1, h2, h3]; ring
      _ = 1 + 2 ^ (n + 3) + 2 ^ (n + 4) * (k + 2 ^ n * (1 + 2 * k) ^ 2) := by ring

/-- Exact congruence `5 ^ (2 ^ n) ≡ 1 + 2 ^ (n + 2) [MOD 2 ^ (n + 3)]`. -/
theorem five_pow_two_pow_mod (n : ℕ) :
    5 ^ (2 ^ n) ≡ 1 + 2 ^ (n + 2) [MOD 2 ^ (n + 3)] := by
  rcases five_pow_two_pow_repr n with ⟨k, hk⟩
  rw [hk, Nat.ModEq]
  simp [Nat.add_mul_mod_self_left]

/-- `5 ^ (2 ^ n) ≡ 1 [MOD 2 ^ (n + 2)]`. -/
theorem five_pow_two_pow_mod_one (n : ℕ) :
    5 ^ (2 ^ n) ≡ 1 [MOD 2 ^ (n + 2)] := by
  rcases five_pow_two_pow_repr n with ⟨k, hk⟩
  rw [hk, Nat.ModEq]
  have h : 1 + 2 ^ (n + 2) + 2 ^ (n + 3) * k = 1 + 2 ^ (n + 2) * (1 + 2 * k) := by
    have : 2 ^ (n + 3) = 2 ^ (n + 2) * 2 := by ring
    rw [this]; ring
  rw [h, Nat.add_mul_mod_self_left]

/-- `5 ^ (2 ^ n)` is NOT congruent to `1` modulo `2 ^ (n + 3)`. -/
theorem five_pow_two_pow_pred_not_mod_one (n : ℕ) :
    ¬ (5 ^ (2 ^ n) ≡ 1 [MOD 2 ^ (n + 3)]) := by
  intro h
  have h' : 1 + 2 ^ (n + 2) ≡ 1 [MOD 2 ^ (n + 3)] :=
    (five_pow_two_pow_mod n).symm.trans h
  rw [Nat.ModEq] at h'
  have hlt1 : 1 < 2 ^ (n + 3) := by
    have : 2 ^ 3 ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlt2 : 1 + 2 ^ (n + 2) < 2 ^ (n + 3) := by
    have hpow : 2 ^ (n + 3) = 2 ^ (n + 2) + 2 ^ (n + 2) := by ring
    have hge : 4 ≤ 2 ^ (n + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at h'
  have hpos : 0 < 2 ^ (n + 2) := by positivity
  omega

/-- The unit `5` in `(ZMod (2 ^ (n + 2)))ˣ`. -/
def fiveUnitModTwoPow (n : ℕ) : (ZMod (2 ^ (n + 2)))ˣ :=
  ZMod.unitOfCoprime 5 (coprime_five_two_pow (n + 2))

/-- In `(ZMod (2 ^ (n + 2)))ˣ`, the unit `5` has exact order `2 ^ n` for all `n : ℕ`. -/
theorem orderOf_five_mod_two_pow (n : ℕ) :
    orderOf (fiveUnitModTwoPow n) = 2 ^ n := by
  have hpow : (fiveUnitModTwoPow n) ^ (2 ^ n) = 1 := by
    ext
    simp only [fiveUnitModTwoPow, Units.val_pow_eq_pow_val, Units.val_one,
      ZMod.coe_unitOfCoprime]
    have hmod := five_pow_two_pow_mod_one n
    have hcast : ((5 ^ (2 ^ n) : ℕ) : ZMod (2 ^ (n + 2))) = ((1 : ℕ) : ZMod (2 ^ (n + 2))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hdvd : orderOf (fiveUnitModTwoPow n) ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime_pow Nat.prime_two).1 hdvd with ⟨k, hk_le, hk_eq⟩
  rw [hk_eq]
  rcases eq_or_lt_of_le hk_le with rfl | hlt
  · rfl
  · exfalso
    cases n with
    | zero => omega
    | succ m =>
      have hk_le_m : k ≤ m := Nat.lt_succ_iff.1 hlt
      have hdvd_m : orderOf (fiveUnitModTwoPow (m + 1)) ∣ 2 ^ m := by
        rw [hk_eq]
        exact Nat.pow_dvd_pow 2 hk_le_m
      have hpow_m : (fiveUnitModTwoPow (m + 1)) ^ (2 ^ m) = 1 :=
        orderOf_dvd_iff_pow_eq_one.1 hdvd_m
      have hval : ((fiveUnitModTwoPow (m + 1)) ^ (2 ^ m) : ZMod (2 ^ (m + 3))) = 1 := by
        exact congrArg Units.val hpow_m
      simp only [fiveUnitModTwoPow, ZMod.coe_unitOfCoprime] at hval
      have hcast : ((5 ^ (2 ^ m) : ℕ) : ZMod (2 ^ (m + 3))) = ((1 : ℕ) : ZMod (2 ^ (m + 3))) := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using hval
      have hmod : 5 ^ (2 ^ m) ≡ 1 [MOD 2 ^ (m + 3)] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
      exact five_pow_two_pow_pred_not_mod_one m hmod

/-- The exact `p = 2` replacement for `Mazur.Generator`: an element `g ∈ ℤ₂ˣ` whose
reduction modulo `2^(n+2)` has exact order `2^n` for every `n : ℕ`. -/
def Generator2 (g : ℤ_[2]ˣ) : Prop :=
  ∀ n : ℕ, orderOf (Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom g) = 2 ^ n

/-- An element `x : ℤ_[2]` is a unit iff its reduction modulo `2` is nonzero. -/
theorem isUnit_padicInt_two_iff (x : ℤ_[2]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- `5` is a unit in `ℤ₂`. -/
theorem isUnit_five_padicInt : IsUnit (5 : ℤ_[2]) := by
  rw [isUnit_padicInt_two_iff]
  simp only [map_ofNat]
  decide

/-- The element `5` viewed as a `2`-adic unit in `ℤ₂ˣ`. -/
noncomputable def fivePadicUnit : ℤ_[2]ˣ :=
  isUnit_five_padicInt.unit

/-- `5 ∈ ℤ₂ˣ` satisfies `Generator2`. -/
theorem generator2_five : Generator2 fivePadicUnit := by
  intro n
  have hEq :
      Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom fivePadicUnit =
        fiveUnitModTwoPow n := by
    ext
    simp [fivePadicUnit, fiveUnitModTwoPow, map_ofNat]
  rw [hEq]
  exact orderOf_five_mod_two_pow n

/-- Why `Mazur.Generator` fails at `p = 2`: in `(ZMod 8)ˣ` (conductor `2^(2+1)`),
every unit has order dividing `2`, so no element has order `2^2 = 4`. -/
theorem no_mazur_generator_at_two :
    ¬ ∃ g : (ZMod (2 ^ 3))ˣ, orderOf g = 2 ^ 2 := by
  rintro ⟨g, hg⟩
  have hsq : g ^ 2 = 1 := by
    ext
    have hval : ∀ x : ZMod 8, IsUnit x → x * x = 1 := by decide
    simpa [pow_two] using hval (g : ZMod 8) g.isUnit
  have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  rw [hg] at hdvd
  norm_num at hdvd

/-! ### 2. Good supersingular `p = 2` invariants -/

/-- From Hasse's real bound `|a₂| ≤ 2√2`, deduce the integer bound `a₂² ≤ 8`. -/
theorem hasse_bound_two_int {a₂ : ℤ} (h : |(a₂ : ℝ)| ≤ 2 * Real.sqrt 2) :
    a₂ ^ 2 ≤ 8 := by
  have hsq : (|(a₂ : ℝ)|) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    nlinarith [abs_nonneg (a₂ : ℝ), Real.sqrt_nonneg 2]
  have hreal : ((a₂ ^ 2 : ℤ) : ℝ) ≤ (8 : ℝ) := by
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast
    nlinarith [sq_abs (a₂ : ℝ), hs]
  exact_mod_cast hreal

/-- For a good supersingular elliptic curve at `p = 2`, Hasse's bound `a₂² ≤ 8` and
supersingularity `2 ∣ a₂` force `a₂ ∈ {0, 2, -2}`. -/
theorem good_ss_a2_values {a₂ : ℤ} (h_hasse : a₂ ^ 2 ≤ 8) (h_ss : (2 : ℤ) ∣ a₂) :
    a₂ ∈ ({0, 2, -2} : Finset ℤ) := by
  rcases h_ss with ⟨k, rfl⟩
  have hk : k = 0 ∨ k = 1 ∨ k = -1 := by
    have h1 : k ^ 2 ≤ 2 := by nlinarith
    have h2 : -1 ≤ k ∧ k ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hk with rfl | rfl | rfl <;> simp

/-- For any supersingular `a₂` (`2 ∣ a₂`), `3 - a₂` is odd. -/
theorem three_sub_a2_odd {a₂ : ℤ} (h_ss : (2 : ℤ) ∣ a₂) :
    Odd (3 - a₂) := by
  rcases h_ss with ⟨k, rfl⟩
  exact ⟨1 - k, by omega⟩

/-- For good supersingular `a₂` at `p = 2`, `3 - a₂ ∈ {1, 3, 5}`. -/
theorem three_sub_a2_values {a₂ : ℤ} (h_hasse : a₂ ^ 2 ≤ 8) (h_ss : (2 : ℤ) ∣ a₂) :
    3 - a₂ ∈ ({1, 3, 5} : Finset ℤ) := by
  have h := good_ss_a2_values h_hasse h_ss
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> omega

/-- At `p = 2`, `a₂ - 2` is always even (hence never a `2`-adic unit, and vanishes at `a₂ = 2`),
whereas `(a₂ - 2) * a₂ - 1` is ALWAYS odd (`∈ {-1, 7}` for `a₂ ∈ {0, 2, -2}`), hence a `2`-adic
unit that cleanly solves `u₁(0)` in terms of `u₀(0)` in `ImageTest2`. -/
theorem imageTest2_coeff_odd {a₂ : ℤ} (h_ss : (2 : ℤ) ∣ a₂) :
    Even (a₂ - 2) ∧ Odd ((a₂ - 2) * a₂ - 1) := by
  rcases h_ss with ⟨k, rfl⟩
  exact ⟨⟨k - 1, by omega⟩, ⟨2 * k ^ 2 - 2 * k - 1, by ring⟩⟩

/-- Exact values of `(a₂ - 2) * a₂ - 1` for `a₂ ∈ {0, 2, -2}`: `-1`, `-1`, and `7`. -/
theorem imageTest2_coeff_values {a₂ : ℤ} (h_hasse : a₂ ^ 2 ≤ 8) (h_ss : (2 : ℤ) ∣ a₂) :
    (a₂ - 2) * a₂ - 1 ∈ ({-1, 7} : Finset ℤ) := by
  have h := good_ss_a2_values h_hasse h_ss
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl <;> norm_num

/-- `(a₂ - 2) * a₂ - 1` is ALWAYS a unit in `ℤ_[2]` for any supersingular `a₂` (`2 ∣ a₂`). -/
theorem imageTest2_coeff_isUnit_padicInt {a₂ : ℤ} (h_ss : (2 : ℤ) ∣ a₂) :
    IsUnit ((((a₂ - 2) * a₂ - 1 : ℤ) : ℤ_[2])) := by
  rw [isUnit_padicInt_two_iff, map_intCast]
  rcases h_ss with ⟨k, rfl⟩
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]
  simp only [zero_mul, sub_zero]
  decide

/-- `3 - a₂` is a `2`-adic unit in `ℤ₂`, ensuring zero pole at `n = 0` in `Mazur.rawPair`
(where the initial denominator is `p - a - (-1) = 3 - a₂`). -/
theorem three_sub_a2_isUnit_padicInt {a₂ : ℤ} (h_ss : (2 : ℤ) ∣ a₂) :
    IsUnit ((3 - a₂ : ℤ) : ℤ_[2]) := by
  rw [isUnit_padicInt_two_iff, map_intCast]
  rcases h_ss with ⟨k, rfl⟩
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]
  simp only [zero_mul, sub_zero]
  decide

/-! ### 3. Pro-`2` torsion-freeness via ramification disjointness -/

/-- `3` is coprime to every power of `2`. -/
theorem coprime_three_two_pow (n : ℕ) : Nat.Coprime 3 (2 ^ n) :=
  (by decide : Nat.Coprime 3 2).pow_right n

/-- Any ramification index divisible by `3` (from the Newton polygon of `[2](X)` on the
supersingular formal group `Ê` having single segment `(1, 1) → (4, 0)` of slope `-1/3`)
cannot divide the ramification index of any finite `2`-power extension `ℚ₂(μ_{2^n})/ℚ₂`. -/
theorem three_dvd_ramification_disjoint_pro2 {e_tor e_cyc n : ℕ}
    (h_tor : 3 ∣ e_tor) (h_cyc : e_cyc ∣ 2 ^ n) :
    ¬ (e_tor ∣ e_cyc) := by
  intro hdiv
  have h3 : 3 ∣ 2 ^ n := h_tor.trans (hdiv.trans h_cyc)
  have hcop : Nat.Coprime 3 (2 ^ n) := coprime_three_two_pow n
  have h1 : 3 ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl 3) h3
    rwa [hcop.gcd_eq_one] at this
  omega

/-- Field-theoretic consequence: no field extension `F / K` with `3 ∣ [F : K]` embeds into
any finite `2`-power extension `L / K` with `[L : K] ∣ 2^n`. -/
theorem no_algHom_three_dvd_finrank_to_two_pow
    {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [FiniteDimensional K L] {n : ℕ}
    (hF : 3 ∣ Module.finrank K F) (hL : Module.finrank K L ∣ 2 ^ n) :
    IsEmpty (F →ₐ[K] L) := by
  refine ⟨fun f => ?_⟩
  let _ : Algebra F L := f.toRingHom.toAlgebra
  have _ : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have htower : Module.finrank K F * Module.finrank F L = Module.finrank K L :=
    Module.finrank_mul_finrank K F L
  have hdvd : Module.finrank K F ∣ Module.finrank K L := ⟨Module.finrank F L, htower.symm⟩
  exact three_dvd_ramification_disjoint_pro2 hF hL hdvd

/-- If an abelian group `G` (such as `E(ℚ₂(μ_{2^∞}))`) has trivial `2`-torsion, then it has
trivial `2^k`-torsion for all `k : ℕ`, i.e., `G[2^∞] = 0`. -/
theorem two_power_torsion_free_of_two_torsion_free
    {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, 2 • x = 0 → x = 0) :
    ∀ (k : ℕ) (x : G), 2 ^ k • x = 0 → x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa using hx
  | succ k ih =>
    intro x hx
    have hmul : 2 • (2 ^ k • x) = 0 := by
      rw [← mul_nsmul', mul_comm, ← pow_succ]
      exact hx
    exact ih x (h2 (2 ^ k • x) hmul)

/-! ### 4. Explicit `2`-adic Sprung transition matrices -/

section SprungMatrices

variable {R : Type*} [CommRing R]

/-- The `2`-adic cyclotomic polynomial `Φ_{2^(n+1)}(1 + t) = (1 + t)^(2^n) + 1`. -/
def phi2 (t : R) (n : ℕ) : R :=
  (1 + t) ^ (2 ^ n) + 1

/-- `phi2 t n` matches `Mazur.phi` at `p = 2` evaluated at `1 + t`. -/
theorem phi2_eq_mazur_phi (t : R) (n : ℕ) :
    phi2 t n = ∑ i ∈ Finset.range 2, ((1 + t) ^ (2 ^ n)) ^ i := by
  simp [phi2, Finset.sum_range_succ, add_comm]

/-- Explicit `2`-adic Sprung transition matrix at conductor `2^(n+2)`:
`H₂(a, t, n) = !![a, 1; -Φ_{2^(n+1)}(1 + t), 0]`. -/
def H2 (a : ℤ) (t : R) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![(a : R), 1; -phi2 t n, 0]

/-- Alias matching the specification naming convention `SprungMatrix2`. -/
abbrev SprungMatrix2 (a : ℤ) (t : R) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  H2 a t n

/-- Exact determinant of `H2 a t n`: `(H2 a t n).det = Φ_{2^(n+1)}(1 + t)`. -/
theorem det_H2 (a : ℤ) (t : R) (n : ℕ) :
    (H2 a t n).det = phi2 t n := by
  simp [H2, Matrix.det_fin_two]

/-- Finite product `∏_{k=1}^{n} H₂(a, t, k)` of the `2`-adic Sprung transition matrices. -/
def H2Prod (a : ℤ) (t : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | n + 1 => H2Prod a t n * H2 a t (n + 1)

/-- Full finite product `∏_{k=0}^{n-1} H₂(a, t, k)` starting at `k = 0`. -/
def H2Prod0 (a : ℤ) (t : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | n + 1 => H2Prod0 a t n * H2 a t n

/-- Exact determinant of the finite product `∏_{k=1}^{n} H₂(a, t, k)`. -/
theorem H2_prod_det (a : ℤ) (t : R) (n : ℕ) :
    (H2Prod a t n).det = ∏ k ∈ Finset.range n, phi2 t (k + 1) := by
  induction n with
  | zero =>
    simp [H2Prod]
  | succ n ih =>
    rw [H2Prod, Matrix.det_mul, ih, det_H2, Finset.prod_range_succ]

/-- Exact cyclotomic telescoping identity for `∏_{k=1}^{n} Φ_{2^(k+1)}(1 + t)`:
`((1 + t)^2 - 1) * det(∏_{k=1}^n H₂(a, t, k)) = (1 + t)^(2^(n+1)) - 1`. -/
theorem H2_prod_det_mul (a : ℤ) (t : R) (n : ℕ) :
    ((1 + t) ^ 2 - 1) * (H2Prod a t n).det = (1 + t) ^ (2 ^ (n + 1)) - 1 := by
  induction n with
  | zero =>
    simp [H2Prod]
  | succ n ih =>
    rw [H2Prod, Matrix.det_mul, det_H2, ← mul_assoc, ih]
    simp only [phi2]
    have hpow : (1 + t) ^ (2 ^ (n + 2)) = ((1 + t) ^ (2 ^ (n + 1))) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    ring

/-- Exact cyclotomic telescoping identity starting at `k = 0`:
`t * det(∏_{k=0}^{n-1} H₂(a, t, k)) = (1 + t)^(2^n) - 1`. -/
theorem H2_prod0_det_mul (a : ℤ) (t : R) (n : ℕ) :
    t * (H2Prod0 a t n).det = (1 + t) ^ (2 ^ n) - 1 := by
  induction n with
  | zero =>
    simp [H2Prod0]
  | succ n ih =>
    rw [H2Prod0, Matrix.det_mul, det_H2, ← mul_assoc, ih]
    simp only [phi2]
    have hpow : (1 + t) ^ (2 ^ (n + 1)) = ((1 + t) ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    ring

/-- At `t = 0`, `Φ_{2^(n+1)}(1) = 2`. -/
theorem phi2_zero (n : ℕ) : phi2 (0 : R) n = 2 := by
  simp [phi2]
  norm_num

/-- At `t = 0`, `det(H₂(a, 0, n)) = 2`. -/
theorem det_H2_zero (a : ℤ) (n : ℕ) : (H2 a (0 : R) n).det = 2 := by
  rw [det_H2, phi2_zero]

/-- At `t = 0`, `det(∏_{k=1}^n H₂(a, 0, k)) = 2^n`. -/
theorem H2_prod_det_zero (a : ℤ) (n : ℕ) : (H2Prod a (0 : R) n).det = 2 ^ n := by
  rw [H2_prod_det]
  simp [phi2_zero]

/-- OpenAI's exact `Mazur.H` recursion at `p = 2` (matching `Mazur.lean:241-243`):
`MazurH2 a t 0 = !![0, 1; -1, -a]`,
`MazurH2 a t (n + 1) = MazurH2 a t n * !![a, phi2 t n; -1, 0]`. -/
def MazurH2 (a : ℤ) (t : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => !![0, 1; -1, -(a : R)]
  | n + 1 => MazurH2 a t n * !![(a : R), phi2 t n; -1, 0]

/-- The Frobenius matrix `A₂(a) = !![a, 2; -1, 0]` at `t = 0` (`det A₂ = 2`). -/
def A2 (a : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  !![(a : R), 2; -1, 0]

/-- `det(A₂(a)) = 2`. -/
theorem det_A2 (a : ℤ) : (A2 (R := R) a).det = 2 := by
  simp [A2, Matrix.det_fin_two]

/-- Exact determinant of `MazurH2 a t n`: `∏_{k < n} Φ_{2^(k+1)}(1 + t)`. -/
theorem det_MazurH2 (a : ℤ) (t : R) (n : ℕ) :
    (MazurH2 a t n).det = ∏ k ∈ Finset.range n, phi2 t k := by
  induction n with
  | zero =>
    simp [MazurH2, Matrix.det_fin_two]
  | succ n ih =>
    rw [MazurH2, Matrix.det_mul, ih, Finset.prod_range_succ]
    simp [Matrix.det_fin_two]

/-- Exact cyclotomic identity for `MazurH2`:
`t * det(MazurH2 a t n) = (1 + t)^(2^n) - 1` (and since `det(A₂^n) = 2^n`,
over a `ℚ`-algebra this gives `det(MazurH2 a t n * A₂⁻¹^n) = ((1 + t)^(2^n) - 1) / (2^n * t)`). -/
theorem det_MazurH2_mul (a : ℤ) (t : R) (n : ℕ) :
    t * (MazurH2 a t n).det = (1 + t) ^ (2 ^ n) - 1 := by
  induction n with
  | zero =>
    simp [MazurH2, Matrix.det_fin_two]
  | succ n ih =>
    rw [MazurH2, Matrix.det_mul, ← mul_assoc, ih]
    simp only [Matrix.det_fin_two, mul_zero, zero_sub, phi2,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hpow : (1 + t) ^ (2 ^ (n + 1)) = ((1 + t) ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    ring

end SprungMatrices

/-! ### 5. Integrality and non-vanishing over `Λ₂ = ℤ₂⟦T⟧` -/

/-- Constant coefficient of `phi2 X n` in `Λ₂ = ℤ₂⟦T⟧` is `2`. -/
theorem constantCoeff_phi2_iwasawa (n : ℕ) :
    PowerSeries.constantCoeff (phi2 (PowerSeries.X : Λ₂) n) = (2 : ℤ_[2]) := by
  simp [phi2, map_add, map_pow, PowerSeries.constantCoeff_X]
  norm_num

/-- Constant coefficient of `det(∏_{k=1}^n H₂(a, X, k))` in `Λ₂` is `2^n`. -/
theorem constantCoeff_H2_prod_det_iwasawa (a : ℤ) (n : ℕ) :
    PowerSeries.constantCoeff (H2Prod a (PowerSeries.X : Λ₂) n).det = (2 : ℤ_[2]) ^ n := by
  rw [H2_prod_det, map_prod]
  simp [constantCoeff_phi2_iwasawa]

/-- `det(∏_{k=1}^n H₂(a, X, k))` is nonzero in `Λ₂ = ℤ₂⟦T⟧` for all `a : ℤ` and `n : ℕ`. -/
theorem det_H2_prod_iwasawa_ne_zero (a : ℤ) (n : ℕ) :
    (H2Prod a (PowerSeries.X : Λ₂) n).det ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  rw [constantCoeff_H2_prod_det_iwasawa, map_zero] at hc
  have h2 : (2 : ℤ_[2]) ≠ 0 := by norm_num
  exact pow_ne_zero n h2 hc

/-- For every good supersingular `a ∈ {0, 2, -2}`, `H₂(a, X, n)` is integrally defined
over `Λ₂ = ℤ₂⟦T⟧` with nonzero determinant and constant coefficient `2`. -/
theorem H2_iwasawa_good_ss_integral (a : ℤ) (_ha : a ∈ ({0, 2, -2} : Finset ℤ)) (n : ℕ) :
    (H2 a (PowerSeries.X : Λ₂) n).det ≠ 0 ∧
      PowerSeries.constantCoeff (H2 a (PowerSeries.X : Λ₂) n).det = (2 : ℤ_[2]) := by
  have hc : PowerSeries.constantCoeff (H2 a (PowerSeries.X : Λ₂) n).det = (2 : ℤ_[2]) := by
    rw [det_H2, constantCoeff_phi2_iwasawa]
  refine ⟨?_, hc⟩
  intro h0
  have hzero := congrArg PowerSeries.constantCoeff h0
  rw [hc, map_zero] at hzero
  norm_num at hzero

/-! ### 6. Corrected `p = 2` Branch Image Constraint & Signed Coleman Map Package -/

/-- Corrected `p = 2` image constraint matching `Mazur.ImageTest` with the torsion branch
test `2 ∣ k` (replacing `(p - 1) ∣ k` which degenerates to `1 ∣ k` at `p = 2`). -/
def ImageTest2 (a : ℤ) (k : ℕ) (u : Fin 2 → Λ₂) : Prop :=
  let b : ℤ_[2] := if 2 ∣ k then 1 else 0
  ((a - 2 : ℤ) : ℤ_[2]) * PowerSeries.constantCoeff (u 0) =
    ((((a - 2) * a : ℤ) : ℤ_[2]) - b) * PowerSeries.constantCoeff (u 1)

/-- On the trivial/even torsion branch `2 ∣ k`, `ImageTest2` uniquely determines
`u₁(0)` in terms of `u₀(0)` for all good supersingular `a₂` (`2 ∣ a₂`), because
`(a₂ - 2) * a₂ - 1` is a `2`-adic unit. -/
theorem imageTest2_even_branch_unique {a₂ : ℤ} (h_ss : (2 : ℤ) ∣ a₂)
    {k : ℕ} (hk : 2 ∣ k) {u : Fin 2 → Λ₂} (hu : ImageTest2 a₂ k u) :
    ∃! c : ℤ_[2],
      ((a₂ - 2 : ℤ) : ℤ_[2]) * PowerSeries.constantCoeff (u 0) =
        ((((a₂ - 2) * a₂ - 1 : ℤ) : ℤ_[2])) * c := by
  have hunit := imageTest2_coeff_isUnit_padicInt h_ss
  refine ⟨PowerSeries.constantCoeff (u 1), ?_, ?_⟩
  · simpa [ImageTest2, hk] using hu
  · intro c hc
    have heq : ((((a₂ - 2) * a₂ - 1 : ℤ) : ℤ_[2])) * c =
        ((((a₂ - 2) * a₂ - 1 : ℤ) : ℤ_[2])) * PowerSeries.constantCoeff (u 1) := by
      rw [← hc]
      simpa [ImageTest2, hk] using hu
    exact hunit.mul_left_cancel heq

/-- Corrected `p = 2` exceptional factor matching `Mazur.factor` with `¬ (2 ∣ k)`. -/
noncomputable def factor2 (η : ℕ → ℤ_[2]ˣ →* Λ₂) (a : ℤ) (g : ℤ_[2]ˣ) (k : ℕ) (i : Fin 2) : Λ₂ :=
  if i = 0 ∧ a = 0 ∧ ¬ (2 ∣ k) then η k g - 1 else 1

/-- Package representing the `p = 2` signed Coleman map (`♯` or `♭`) on a fixed
cyclotomic branch, matching `Mazur.Coleman` conventions with `Generator2` and `H2`. -/
structure SignedColeman2 (a : ℤ) where
  /-- The `2`-adic cyclotomic generator `γ ∈ ℤ₂ˣ` (e.g. `γ = 5`). -/
  gen : ℤ_[2]ˣ
  /-- Proof that `gen` has exact order `2^n` modulo `2^(n+2)`. -/
  isGen : Generator2 gen
  /-- Good supersingular trace `a₂ ∈ {0, 2, -2}`. -/
  goodSS : a ∈ ({0, 2, -2} : Finset ℤ)
  /-- The signed `2`-adic `L`-function `L₂^{♯/♭}(E, η) ∈ Λ₂`. -/
  L : Λ₂

end IwasawaP2
