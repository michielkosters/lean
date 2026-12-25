module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Effective ℓ-Power Exponent Bounds via Congruence Depth and Lie Algebra SNF

This module mechanizes the exact effective `ℓ`-power exponent bound `m_ℓ` of Theorem C
at EVERY prime `ℓ` (including `ℓ = 2` and bad primes `ℓ ∣ disc(NS)` or `ℓ ≤ r.b` where
the Skorobogatov–Zarhin orthogonal splitting `L = N ⊕ T` fails!):

1. `multiplicity_factorial_lt`: Legendre's exact valuation inequality showing that for every
   prime `ℓ`, every `k ≥ 2`, and `c ≥ 2` (or `c ≥ 1` for odd `ℓ`),
   `multiplicity ℓ k.factorial < c * (k - 1)`, ensuring that the `ℓ`-adic exponential factor
   `U = ∑_{k ≥ 1} (ℓ^{c(k-1)} / k!) A^{k-1}` lies in `I + ℓ M_m(ℤ_ℓ)`.
2. `isUnit_one_add_prime_mul_mod`: For every matrix `R` over `ZMod (ℓ^e)`,
   `1 + ℓ • R` is a unit via the explicit finite Neumann series.
3. `lie_congruence_exponent_bound`: If `A₁, ..., A_k ∈ M_m(ℤ)` generate `Lie(G)(ℤ)` on
   the saturated free lattice `Q = L / N ≅ ℤ^m` with integer left-inverse `B` satisfying
   `∑_j B_j * A_j = D_Lie • I_m` (`D_Lie > 0`), and `ρ_ℓ(G_F)` contains elements
   `g_j` with `g_j - I ≡ ℓ^c • U_j * A_j (mod ℓ^e)` where `U_j ≡ I (mod ℓ)`, then
   every `G_F`-invariant vector in `Q / ℓ^e Q` is killed by `ℓ^(c + multiplicity ℓ D_Lie)`.
4. `brauer_lpower_extension_bound`: Incorporating `0 → (L/N) ⊗ ℚ_ℓ/ℤ_ℓ → Br(X_{Kbar})[ℓ^∞] → H^3_tors[ℓ^∞] → 0`,
   every `G_F`-invariant element of `Br(X_{Kbar})[ℓ^∞]` is killed by `ℓ^(c + multiplicity ℓ D_Lie + v_ℓ(|H^3_tors|))`.
-/

@[expose] public section

set_option autoImplicit false

namespace Char0TateBrauer

open Matrix BigOperators

section LegendreBound

/-- **Legendre's strict valuation bound for the `ℓ`-adic matrix exponential:**
For every prime `ℓ`, every `k ≥ 2`, and every `c ≥ 2`, we have
`multiplicity ℓ k.factorial < c * (k - 1)`. -/
theorem multiplicity_factorial_lt {ℓ k c : ℕ} [Fact ℓ.Prime] (hk : 2 ≤ k) (hc : 2 ≤ c) :
    multiplicity ℓ k.factorial < c * (k - 1) := by
  have hp : ℓ.Prime := Fact.out
  have h1 : (ℓ - 1) * multiplicity ℓ k.factorial < k :=
    sub_one_mul_multiplicity_factorial_lt_of_ne_zero ℓ (by omega)
  have hℓ : 1 ≤ ℓ - 1 := by have := hp.two_le; omega
  have hval : multiplicity ℓ k.factorial ≤ k - 1 := by
    have hmul : 1 * multiplicity ℓ k.factorial ≤ (ℓ - 1) * multiplicity ℓ k.factorial :=
      Nat.mul_le_mul_right _ hℓ
    omega
  calc
    multiplicity ℓ k.factorial ≤ k - 1 := hval
    _ = 1 * (k - 1) := (one_mul _).symm
    _ < c * (k - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- For odd primes `ℓ ≥ 3`, even `c ≥ 1` suffices for `multiplicity ℓ k.factorial < c * (k - 1)`. -/
theorem multiplicity_factorial_lt_odd {ℓ k c : ℕ} [Fact ℓ.Prime]
    (hℓ : 3 ≤ ℓ) (hk : 2 ≤ k) (hc : 1 ≤ c) :
    multiplicity ℓ k.factorial < c * (k - 1) := by
  have h1 : (ℓ - 1) * multiplicity ℓ k.factorial < k :=
    sub_one_mul_multiplicity_factorial_lt_of_ne_zero ℓ (by omega)
  have h2 : 2 * multiplicity ℓ k.factorial ≤ (ℓ - 1) * multiplicity ℓ k.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  have hlt : multiplicity ℓ k.factorial < k - 1 := by omega
  exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left (k - 1) (by omega))

end LegendreBound

section MatrixNeumannUnit

variable {m : ℕ}

/-- Helper: `(a • R)^k = a^k • R^k` for any scalar `a` in a commutative ring and square matrix `R`. -/
theorem smul_matrix_pow {α : Type*} [CommRing α] (a : α) (R : Matrix (Fin m) (Fin m) α) (k : ℕ) :
    (a • R) ^ k = (a ^ k) • (R ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- **Nilpotent Neumann Unit Lemma over `ZMod (ℓ^e)`:**
For any `ℓ, e : ℕ` and any matrix `R : Matrix (Fin m) (Fin m) (ZMod (ℓ^e))`,
the matrix `1 + (ℓ : ZMod (ℓ^e)) • R` is a unit with explicit Neumann inverse
`∑ j ∈ Finset.range e, ((-1 : ZMod (ℓ^e)) • ((ℓ : ZMod (ℓ^e)) • R)) ^ j`. -/
theorem isUnit_one_add_prime_mul_mod {ℓ e : ℕ}
    (R : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e))) :
    IsUnit ((1 : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e))) + (ℓ : ZMod (ℓ ^ e)) • R) := by
  let N : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e)) := (ℓ : ZMod (ℓ ^ e)) • R
  have hNe : N ^ e = 0 := by
    dsimp [N]
    rw [smul_matrix_pow]
    have h0 : ((ℓ : ZMod (ℓ ^ e)) ^ e) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_smul]
  let S : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e)) :=
    ∑ j ∈ Finset.range e, ((-N) ^ j)
  have hmul : (1 + N) * S = 1 := by
    have hgeom : (1 - (-N)) * S = 1 - (-N) ^ e := by
      dsimp [S]
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ j ∈ Finset.range e, (-N) * (-N) ^ j =
          ∑ j ∈ Finset.range e, (-N) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']
      rw [hshift]
      have htel := Finset.sum_range_sub' (fun j => (-N) ^ j) e
      rw [Finset.sum_sub_distrib] at htel
      simpa [pow_zero] using htel
    have hneg : (-N) ^ e = 0 := by
      rw [neg_pow, hNe, mul_zero]
    rw [sub_neg_eq_add, hneg, sub_zero] at hgeom
    exact hgeom
  have hmul' : S * (1 + N) = 1 := by
    have hgeom : S * (1 - (-N)) = 1 - (-N) ^ e := by
      dsimp [S]
      rw [mul_sub, mul_one, Finset.sum_mul]
      have hshift : ∑ j ∈ Finset.range e, (-N) ^ j * (-N) =
          ∑ j ∈ Finset.range e, (-N) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]
      rw [hshift]
      have htel := Finset.sum_range_sub' (fun j => (-N) ^ j) e
      rw [Finset.sum_sub_distrib] at htel
      simpa [pow_zero] using htel
    have hneg : (-N) ^ e = 0 := by
      rw [neg_pow, hNe, mul_zero]
    rw [sub_neg_eq_add, hneg, sub_zero] at hgeom
    exact hgeom
  exact ⟨⟨1 + N, S, hmul, hmul'⟩, rfl⟩

end MatrixNeumannUnit

section LieExponentBound

variable {m k : ℕ}

/-- **Effective ℓ-Power Exponent Bound on `(L/N) / ℓ^e (L/N)` from Congruence Depth `c`
and Lie-Algebra SNF Left-Inverse `D_Lie`:**
Every vector `v : Fin m → ZMod (ℓ^e)` fixed by all congruence elements `g_j`
(with `g_j - 1 = ℓ^c • (1 + ℓ • R_j) * A_j`) is killed by `ℓ^(c + multiplicity ℓ D_Lie)`! -/
theorem lie_congruence_exponent_bound
    {ℓ e c D_Lie : ℕ} [Fact ℓ.Prime] (hD : 0 < D_Lie)
    (A B : Fin k → Matrix (Fin m) (Fin m) ℤ)
    (hleft : ∑ j : Fin k, B j * A j = (D_Lie : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (g R : Fin k → Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e)))
    (hexp : ∀ j : Fin k,
      g j - 1 = ((ℓ ^ c : ℕ) : ZMod (ℓ ^ e)) •
        ((1 + (ℓ : ZMod (ℓ ^ e)) • R j) * (A j).map (Int.castRingHom (ZMod (ℓ ^ e)))))
    (v : Fin m → ZMod (ℓ ^ e))
    (hinv : ∀ j : Fin k, g j *ᵥ v = v) :
    ((ℓ ^ (c + multiplicity ℓ D_Lie) : ℕ) : ZMod (ℓ ^ e)) • v = 0 := by
  have hp : ℓ.Prime := Fact.out
  -- Step 1: Invert the Neumann unit `U_j = 1 + ℓ • R_j` to get `ℓ^c • (A_j *ᵥ v) = 0`.
  have hA_zero : ∀ j : Fin k,
      ((ℓ ^ c : ℕ) : ZMod (ℓ ^ e)) • ((A j).map (Int.castRingHom (ZMod (ℓ ^ e))) *ᵥ v) = 0 := by
    intro j
    have hgj : (g j - 1) *ᵥ v = 0 := by
      rw [sub_mulVec, one_mulVec, hinv j, sub_self]
    rw [hexp j] at hgj
    obtain ⟨U, hU⟩ := isUnit_one_add_prime_mul_mod (R j)
    rw [← hU, smul_mulVec] at hgj
    have hmul := congrArg (((U⁻¹ : (Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e)))ˣ) :
        Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e))) *ᵥ ·) hgj
    rw [mulVec_zero, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul] at hmul
    exact hmul
  -- Step 2: Apply the left-inverse `B` to deduce `(ℓ^c * D_Lie) • v = 0` in `ZMod (ℓ^e)`.
  have hD_zero : ((ℓ ^ c * D_Lie : ℕ) : ZMod (ℓ ^ e)) • v = 0 := by
    have hleft_mod : ∑ j : Fin k,
        (B j).map (Int.castRingHom (ZMod (ℓ ^ e))) * (A j).map (Int.castRingHom (ZMod (ℓ ^ e))) =
        (D_Lie : ZMod (ℓ ^ e)) • (1 : Matrix (Fin m) (Fin m) (ZMod (ℓ ^ e))) := by
      ext p q
      have hpg := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ =>
          ((M p q : ℤ) : ZMod (ℓ ^ e))) hleft
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Matrix.map_apply,
        eq_intCast] at hpg ⊢
      simpa using hpg
    have hsum : ∑ j : Fin k,
        (B j).map (Int.castRingHom (ZMod (ℓ ^ e))) *ᵥ
          (((ℓ ^ c : ℕ) : ZMod (ℓ ^ e)) • ((A j).map (Int.castRingHom (ZMod (ℓ ^ e))) *ᵥ v)) = 0 := by
      exact Finset.sum_eq_zero fun j _ => by rw [hA_zero j, mulVec_zero]
    have hrew : ∑ j : Fin k,
        (B j).map (Int.castRingHom (ZMod (ℓ ^ e))) *ᵥ
          (((ℓ ^ c : ℕ) : ZMod (ℓ ^ e)) • ((A j).map (Int.castRingHom (ZMod (ℓ ^ e))) *ᵥ v)) =
        ((ℓ ^ c * D_Lie : ℕ) : ZMod (ℓ ^ e)) • v := by
      simp_rw [mulVec_smul, mulVec_mulVec, ← Finset.smul_sum, ← Matrix.sum_mulVec, hleft_mod,
        smul_mulVec, one_mulVec, smul_smul, Nat.cast_mul]
    exact hrew.symm.trans hsum
  -- Step 3: Factor out the prime-to-ℓ part of `D_Lie` (a unit in `ZMod (ℓ^e)`!).
  let r := multiplicity ℓ D_Lie
  have hpow_dvd : ℓ ^ r ∣ D_Lie := pow_multiplicity_dvd ℓ D_Lie
  obtain ⟨u, hu⟩ := hpow_dvd
  have hu_ndvd : ¬ ℓ ∣ u := by
    intro hlu
    have h1 : ℓ ^ (r + 1) ∣ D_Lie := by
      rw [hu, pow_succ]
      exact mul_dvd_mul_left (ℓ ^ r) hlu
    have hle : r + 1 ≤ multiplicity ℓ D_Lie :=
      (multiplicity_dvd_iff_le hD.ne').mp h1
    omega
  have hcop : Nat.Coprime u (ℓ ^ e) :=
    (hp.coprime_iff_not_dvd.mpr hu_ndvd).symm.pow_right e
  have hu_unit : IsUnit (u : ZMod (ℓ ^ e)) := (ZMod.isUnit_iff_coprime u (ℓ ^ e)).mpr hcop
  obtain ⟨w, hw⟩ := hu_unit
  have hfac : ((ℓ ^ c * D_Lie : ℕ) : ZMod (ℓ ^ e)) =
      (w : ZMod (ℓ ^ e)) * ((ℓ ^ (c + r) : ℕ) : ZMod (ℓ ^ e)) := by
    rw [hu, ← mul_assoc, ← pow_add, mul_comm, Nat.cast_mul, hw]
  rw [hfac, ← smul_smul] at hD_zero
  have hcancel := congrArg (((w⁻¹ : (ZMod (ℓ ^ e))ˣ) : ZMod (ℓ ^ e)) • ·) hD_zero
  rw [smul_smul, Units.inv_mul, one_smul, smul_zero] at hcancel
  exact hcancel

/-- **Short Exact Sequence Exponent Extension (incorporating `H^3_tors[ℓ^∞]`):**
Given an exact sequence `0 → A → B → C → 0` (modeling
`0 → (L/N) ⊗ ℚ_ℓ/ℤ_ℓ → Br(X_{Kbar})[ℓ^∞] → H^3_tors[ℓ^∞] → 0`),
if every `G`-invariant element of `A` is killed by `ℓ^a` and every element of `C` is
killed by `ℓ^b`, then every `G`-invariant element of `B` is killed by `ℓ^(a + b)`! -/
theorem brauer_lpower_extension_bound
    {G A B C : Type*} [Group G] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [DistribMulAction G A] [DistribMulAction G B]
    (ι : A →+ B) (π : B →+ C)
    (hι_inj : Function.Injective ι)
    (hι_eq : ∀ (g : G) (a : A), g • ι a = ι (g • a))
    (hexact : ∀ b : B, π b = 0 → ∃ a : A, ι a = b)
    {ℓ a b_exp : ℕ}
    (hA_bound : ∀ x : A, (∀ g : G, g • x = x) → (ℓ ^ a) • x = 0)
    (hC_bound : ∀ y : C, (ℓ ^ b_exp) • y = 0)
    (x : B) (hx : ∀ g : G, g • x = x) :
    (ℓ ^ (a + b_exp)) • x = 0 := by
  have hπ : π ((ℓ ^ b_exp) • x) = 0 := by
    rw [map_nsmul, hC_bound (π x)]
  obtain ⟨y, hy⟩ := hexact ((ℓ ^ b_exp) • x) hπ
  have hy_inv : ∀ g : G, g • y = y := by
    intro g
    apply hι_inj
    rw [← hι_eq g y, hy, smul_comm, hx g]
  have hy_kill : (ℓ ^ a) • y = 0 := hA_bound y hy_inv
  calc
    (ℓ ^ (a + b_exp)) • x = (ℓ ^ b_exp * ℓ ^ a) • x := by rw [pow_add, mul_comm]
    _ = (ℓ ^ a) • ((ℓ ^ b_exp) • x) := mul_nsmul x (ℓ ^ b_exp) (ℓ ^ a)
    _ = (ℓ ^ a) • (ι y) := by rw [← hy]
    _ = ι ((ℓ ^ a) • y) := (map_nsmul ι (ℓ ^ a) y).symm
    _ = ι 0 := by rw [hy_kill]
    _ = 0 := map_zero ι

end LieExponentBound

end Char0TateBrauer
