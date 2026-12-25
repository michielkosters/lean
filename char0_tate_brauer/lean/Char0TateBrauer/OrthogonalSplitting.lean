module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.Abel

/-!
# Skorobogatov–Zarhin Orthogonal Splitting Modulo Primes ℓ ∤ disc(NS)

This module mechanizes the lattice-theoretic splitting step of Theorem B
(full Skorobogatov–Zarhin Brauer group finiteness), which avoids the infinite
Kummer coboundary `H^1(G_F, NS / ℓ NS)` at all primes `ℓ ∤ D_N`:

Given a free finite-rank `ℤ`-lattice `L`, a symmetric bilinear pairing `B : L × L → ℤ`,
and a sublattice `N ≤ L` spanned by `e : Fin r → L` whose Gram matrix
`G_N i j = B (e i) (e j)` has nonzero determinant `D_N = G_N.det ≠ 0`:

1. `disjoint_ortho`: `N ⊓ N⊥ = ⊥`.
2. `disc_smul_mem_sup`: For every `x ∈ L`, `D_N • x ∈ N ⊔ N⊥` (via Cramer's rule / adjugate).
3. `mod_prime_exists_split` & `mod_prime_unique_split`: For every prime `ℓ ∤ D_N`, every
   `x ∈ L` decomposes modulo `ℓ L` into `n + t` with `n ∈ N, t ∈ N⊥`, uniquely modulo `ℓ N` and `ℓ N⊥`.
4. `quotient_invariants_vanish_of_ortho_invariants_vanish`: For every prime `ℓ ∤ D_N`,
   `(T / ℓ T)^G = 0 → ((L / N) / ℓ (L / N))^G = 0` with zero `H^1` coboundary!
-/

@[expose] public section

set_option autoImplicit false

namespace Char0TateBrauer

open Matrix BigOperators

section LatticeSplitting

variable {L : Type*} [AddCommGroup L]
variable (B : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)
variable {r : ℕ} (e : Fin r → L)

/-- The Gram matrix of the spanning family `e` with respect to `B`. -/
def gramMatrix : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => B (e i) (e j)

/-- The sublattice `N` spanned by `e`. -/
def spanSublattice : Submodule ℤ L :=
  Submodule.span ℤ (Set.range e)

/-- The orthogonal complement `T = N⊥` of `e` in `L`. -/
def orthoSublattice : Submodule ℤ L where
  carrier := {x : L | ∀ i : Fin r, B (e i) x = 0}
  add_mem' {x y} hx hy i := by rw [map_add, hx i, hy i, add_zero]
  zero_mem' i := map_zero (B (e i))
  smul_mem' c {x} hx i := by rw [map_smul, hx i, smul_zero]

/-- If `x = ∑ j, c j • e j` is orthogonal to every `e i` and `det(gramMatrix) ≠ 0`, then `c = 0`. -/
theorem coeff_eq_zero_of_ortho (hdet : (gramMatrix B e).det ≠ 0)
    (c : Fin r → ℤ) (hortho : ∀ i : Fin r, B (e i) (∑ j, c j • e j) = 0) :
    c = 0 := by
  have hmul : gramMatrix B e *ᵥ c = 0 := by
    ext i
    simp only [mulVec, dotProduct, gramMatrix, of_apply, Pi.zero_apply]
    have hi := hortho i
    simp only [map_sum, map_zsmul, smul_eq_mul] at hi
    simpa [mul_comm] using hi
  have hadj := congrArg ((gramMatrix B e).adjugate *ᵥ ·) hmul
  rw [mulVec_mulVec, adjugate_mul, mulVec_zero] at hadj
  ext i
  have hi := congrFun hadj i
  simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hdet

/-- Every element of `spanSublattice e` is an integer linear combination of `e`. -/
theorem mem_spanSublattice_iff (x : L) :
    x ∈ spanSublattice e ↔ ∃ c : Fin r → ℤ, ∑ i, c i • e i = x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [Pi.single_apply]
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨cy, rfl⟩
      rcases hz with ⟨cz, rfl⟩
      exact ⟨cy + cz, by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul a y _ hy =>
      rcases hy with ⟨cy, rfl⟩
      exact ⟨a • cy, by simp [mul_smul, Finset.smul_sum]⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)

/-- **Disjointness (`N ∩ T = 0`)**: If `det(G_N) ≠ 0`, then `spanSublattice e` and
`orthoSublattice B e` have trivial intersection. -/
theorem disjoint_ortho (hdet : (gramMatrix B e).det ≠ 0) :
    Disjoint (spanSublattice e) (orthoSublattice B e) := by
  rw [Submodule.disjoint_def]
  intro x hxN hxT
  obtain ⟨c, rfl⟩ := (mem_spanSublattice_iff e x).mp hxN
  have hc : c = 0 := coeff_eq_zero_of_ortho B e hdet c hxT
  simp [hc]

/-- **Cramer / Adjugate Splitting (`D_N • L ⊆ N ⊕ T`)**:
For every `x ∈ L`, `D_N • x` splits explicitly as `n + t` with `n ∈ N` and `t ∈ T = N⊥`,
where `D_N = det(G_N)`. -/
theorem disc_smul_mem_sup (x : L) :
    ∃ n ∈ spanSublattice e, ∃ t ∈ orthoSublattice B e,
      (gramMatrix B e).det • x = n + t := by
  let v : Fin r → ℤ := fun i => B (e i) x
  let c : Fin r → ℤ := (gramMatrix B e).adjugate *ᵥ v
  let n : L := ∑ j, c j • e j
  let t : L := (gramMatrix B e).det • x - n
  refine ⟨n, (mem_spanSublattice_iff e n).mpr ⟨c, rfl⟩, t, ?_, ?_⟩
  · intro i
    change B (e i) ((gramMatrix B e).det • x - ∑ j, c j • e j) = 0
    rw [map_sub, map_zsmul, map_sum]
    have hsum : ∑ j, B (e i) (c j • e j) = (gramMatrix B e *ᵥ c) i := by
      simp only [map_zsmul, smul_eq_mul, mulVec, dotProduct, gramMatrix, of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    have hmul : gramMatrix B e *ᵥ c = (gramMatrix B e).det • v := by
      dsimp [c]
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
    rw [hmul, Pi.smul_apply, smul_eq_mul]
    change (gramMatrix B e).det * B (e i) x - (gramMatrix B e).det * B (e i) x = 0
    ring
  · exact (add_sub_cancel n ((gramMatrix B e).det • x)).symm

/-- **Mod-ℓ Splitting Existence (`ℓ ∤ D_N`):**
If `ℓ` is a prime not dividing `D_N = det(G_N)`, then every `x ∈ L` satisfies
`x ≡ n + t (mod ℓ L)` for some `n ∈ N` and `t ∈ T`. -/
theorem mod_prime_exists_split {ℓ : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ((ℓ : ℤ) ∣ (gramMatrix B e).det)) (x : L) :
    ∃ n ∈ spanSublattice e, ∃ t ∈ orthoSublattice B e, ∃ y : L,
      x = n + t + (ℓ : ℤ) • y := by
  have hcop : IsCoprime (gramMatrix B e).det (ℓ : ℤ) := by
    have hp : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : ℓ.Prime))
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨n₀, hn₀, t₀, ht₀, hsplit⟩ := disc_smul_mem_sup B e x
  refine ⟨u • n₀, Submodule.smul_mem _ u hn₀, u • t₀, Submodule.smul_mem _ u ht₀, v • x, ?_⟩
  have h1 : (1 : ℤ) • x = (u * (gramMatrix B e).det + v * (ℓ : ℤ)) • x := by rw [huv]
  rw [one_smul, add_smul, mul_smul, mul_smul, hsplit, smul_add] at h1
  calc
    x = u • n₀ + u • t₀ + v • ((ℓ : ℤ) • x) := h1
    _ = u • n₀ + u • t₀ + (ℓ : ℤ) • (v • x) := by
      congr 1; rw [← mul_smul, mul_comm, mul_smul]

/-- **Mod-ℓ Splitting Uniqueness (`ℓ ∤ D_N`):**
If `ℓ ∤ D_N` and `n + t ∈ ℓ L` with `n ∈ N` and `t ∈ T`, then `n ∈ ℓ N` and `t ∈ ℓ T`.
(Equivalently, `T / ℓ T → (L / N) / ℓ (L / N)` is INJECTIVE!) -/
theorem mod_prime_unique_split {ℓ : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ((ℓ : ℤ) ∣ (gramMatrix B e).det))
    {n t y : L} (hn : n ∈ spanSublattice e) (ht : t ∈ orthoSublattice B e)
    (heq : n + t = (ℓ : ℤ) • y) :
    (∃ n' ∈ spanSublattice e, n = (ℓ : ℤ) • n') ∧
    (∃ t' ∈ orthoSublattice B e, t = (ℓ : ℤ) • t') := by
  obtain ⟨c, rfl⟩ := (mem_spanSublattice_iff e n).mp hn
  have hdiv : ∀ i : Fin r, (ℓ : ℤ) ∣ (gramMatrix B e *ᵥ c) i := by
    intro i
    have hBi : B (e i) (∑ j, c j • e j + t) = B (e i) ((ℓ : ℤ) • y) := congrArg (B (e i)) heq
    rw [map_add, ht i, add_zero, map_zsmul, map_sum] at hBi
    have hsum : ∑ j, B (e i) (c j • e j) = (gramMatrix B e *ᵥ c) i := by
      simp only [map_zsmul, smul_eq_mul, mulVec, dotProduct, gramMatrix, of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum] at hBi
    exact ⟨B (e i) y, by simpa [smul_eq_mul] using hBi⟩
  have hdiv_c : ∀ j : Fin r, (ℓ : ℤ) ∣ c j := by
    intro j
    have hmul : (gramMatrix B e).det * c j =
        ((gramMatrix B e).adjugate *ᵥ (gramMatrix B e *ᵥ c)) j := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hdvd_prod : (ℓ : ℤ) ∣ (gramMatrix B e).det * c j := by
      rw [hmul, mulVec, dotProduct]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hdiv i) _
    have hp : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : ℓ.Prime))
    exact (hp.dvd_or_dvd hdvd_prod).resolve_left hndvd
  choose c' hc' using hdiv_c
  let n' : L := ∑ j, c' j • e j
  have hn' : n' ∈ spanSublattice e := (mem_spanSublattice_iff e n').mpr ⟨c', rfl⟩
  have hn_eq : ∑ j, c j • e j = (ℓ : ℤ) • n' := by
    dsimp [n']
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc' j, mul_smul]
  refine ⟨⟨n', hn', hn_eq⟩, ?_⟩
  let t' : L := y - n'
  have ht_eq : t = (ℓ : ℤ) • t' := by
    dsimp [t']
    rw [smul_sub, ← hn_eq, ← heq]
    abel
  refine ⟨t', ?_, ht_eq⟩
  intro i
  have hBi : B (e i) ((ℓ : ℤ) • t') = 0 := by rw [← ht_eq]; exact ht i
  rw [map_zsmul, smul_eq_mul] at hBi
  have hℓ : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  exact (mul_eq_zero.mp hBi).resolve_left hℓ

/-- **Equivariant Preservation of `T = N⊥`:**
If `g : G` acts additively on `L` preserving `B` and mapping `N` onto `N`, then `g` maps `T` into `T`. -/
theorem orthoSublattice_invariant
    {G : Type*} [Group G] [DistribMulAction G L]
    (hB : ∀ (g : G) (x y : L), B (g • x) (g • y) = B x y)
    (hN : ∀ (g : G) (i : Fin r), g • e i ∈ spanSublattice e)
    (g : G) :
    ∀ t ∈ orthoSublattice B e, g • t ∈ orthoSublattice B e := by
  intro t ht i
  have hsymm : g⁻¹ • e i ∈ spanSublattice e := hN g⁻¹ i
  obtain ⟨c, hc⟩ := (mem_spanSublattice_iff e (g⁻¹ • e i)).mp hsymm
  calc
    B (e i) (g • t) = B (g • (g⁻¹ • e i)) (g • t) := by rw [smul_inv_smul]
    _ = B (g⁻¹ • e i) t := hB g _ _
    _ = B (∑ j, c j • e j) t := by rw [hc]
    _ = ∑ j, c j * B (e j) t := by
      simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [ht j, mul_zero]

/-- **Skorobogatov–Zarhin Mod-ℓ Invariants Criterion (`ℓ ∤ D_N`):**
Suppose a group `G` acts on `L` preserving `B` and `N`. If `(T / ℓ T)^G = 0`,
then `((L / N) / ℓ (L / N))^G = 0`, with ZERO `H^1` coboundary! -/
theorem quotient_invariants_vanish_of_ortho_invariants_vanish
    {G : Type*} [Group G] [DistribMulAction G L]
    (hB : ∀ (g : G) (x y : L), B (g • x) (g • y) = B x y)
    (hN : ∀ (g : G) (i : Fin r), g • e i ∈ spanSublattice e)
    {ℓ : ℕ} [Fact ℓ.Prime]
    (hndvd : ¬ ((ℓ : ℤ) ∣ (gramMatrix B e).det))
    (hT_vanish : ∀ t ∈ orthoSublattice B e,
      (∀ g : G, ∃ t' ∈ orthoSublattice B e, g • t - t = (ℓ : ℤ) • t') →
      ∃ t' ∈ orthoSublattice B e, t = (ℓ : ℤ) • t') :
    ∀ x : L,
      (∀ g : G, ∃ n ∈ spanSublattice e, ∃ y : L, g • x - x = n + (ℓ : ℤ) • y) →
      ∃ n ∈ spanSublattice e, ∃ y : L, x = n + (ℓ : ℤ) • y := by
  have hN_pres : ∀ g : G, ∀ n ∈ spanSublattice e, g • n ∈ spanSublattice e := by
    intro g n hn
    obtain ⟨c, rfl⟩ := (mem_spanSublattice_iff e n).mp hn
    rw [Finset.smul_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [smul_comm]
      exact Submodule.smul_mem _ (c i) (hN g i)
  have hT_pres : ∀ g : G, ∀ t ∈ orthoSublattice B e, g • t ∈ orthoSublattice B e :=
    orthoSublattice_invariant B e hB hN
  intro x hx
  obtain ⟨n₀, hn₀, t₀, ht₀, y₀, hx_split⟩ := mod_prime_exists_split B e hndvd x
  have ht₀_inv : ∀ g : G, ∃ t' ∈ orthoSublattice B e, g • t₀ - t₀ = (ℓ : ℤ) • t' := by
    intro g
    obtain ⟨n_g, hn_g, y_g, hgx⟩ := hx g
    have hdiff : g • x - x = (g • n₀ - n₀) + (g • t₀ - t₀) + (ℓ : ℤ) • (g • y₀ - y₀) := by
      rw [hx_split, smul_add, smul_add, smul_comm g (ℓ : ℤ) y₀, smul_sub]
      abel
    have hcomb : ((g • n₀ - n₀) - n_g) + (g • t₀ - t₀) = (ℓ : ℤ) • (y_g - (g • y₀ - y₀)) := by
      have h1 : (g • n₀ - n₀) + (g • t₀ - t₀) + (ℓ : ℤ) • (g • y₀ - y₀) = n_g + (ℓ : ℤ) • y_g :=
        hdiff.symm.trans hgx
      rw [smul_sub]
      calc
        ((g • n₀ - n₀) - n_g) + (g • t₀ - t₀)
            = ((g • n₀ - n₀) + (g • t₀ - t₀) + (ℓ : ℤ) • (g • y₀ - y₀)) -
                n_g - (ℓ : ℤ) • (g • y₀ - y₀) := by abel
        _ = (n_g + (ℓ : ℤ) • y_g) - n_g - (ℓ : ℤ) • (g • y₀ - y₀) := by rw [h1]
        _ = (ℓ : ℤ) • y_g - (ℓ : ℤ) • (g • y₀ - y₀) := by abel
    exact (mod_prime_unique_split B e hndvd
      (Submodule.sub_mem _ (Submodule.sub_mem _ (hN_pres g n₀ hn₀) hn₀) hn_g)
      (Submodule.sub_mem _ (hT_pres g t₀ ht₀) ht₀) hcomb).2
  obtain ⟨t', _, ht₀_eq⟩ := hT_vanish t₀ ht₀ ht₀_inv
  refine ⟨n₀, hn₀, t' + y₀, ?_⟩
  rw [hx_split, ht₀_eq, smul_add]
  abel

end LatticeSplitting

end Char0TateBrauer
