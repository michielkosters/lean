module

public import Char0TateBrauer.OrthogonalSplitting
public import Char0TateBrauer.BrauerCohomology
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Algorithmic Saturation and Finite-Group Cohomology Annihilation Certificates

This module mechanizes four algebraic cores backing the termination and exactness
certificates of Algorithms 4.1 and 4.3 (Theorem C) and Theorem B(b):

1. `gramMatrix_changeOfBasis_det`: If `e'_i = ∑_j M_{ij} e_j`, then
   `det(G_{e'}) = (det M)^2 * det(G_e)`.
2. `saturation_of_equal_gram_det`: If `det(G_e) ≠ 0` and `det(G_{e'}) = det(G_e)`, then
   `det M = ±1` (so `M ∈ GL_r(ℤ)`) and `span_ℤ(e') = span_ℤ(e)`. This certifies
   index-1 saturation of `NS(X_{Kbar}) / tors` in Algorithm 4.1.
3. `torsion_quotient_diag_injective`: If `T ≤ A` is killed by `m > 0` and `A / T` is
   torsion-free, then an element `a ∈ A` lying in `T ∩ m • A` is zero; hence the diagonal
   map `A → (A / T) × (A / m A)` is injective (certifying full saturation of `NS(X_{Kbar})`
   inside `N × H^2_et(X_{Kbar}, μ_m)` in Algorithm 4.1).
4. `oneCocycle_killed_by_card_of_finite` & `twoCocycle_killed_by_card_of_finite`: For any
   finite group `Γ` acting additively on an abelian group `M`, every 1-cocycle and every
   2-cocycle has `|Γ|`-multiple equal to an explicit coboundary (proving finiteness and
   exponent bound `|Γ|` on `H^1(Γ, ℤ^ρ)` and `H^2(Γ, ℤ^ρ)` in Theorem B(b) & Algorithm 4.3).
-/

@[expose] public section

set_option autoImplicit false

namespace Char0TateBrauer

open Matrix BigOperators

section GramSaturation

variable {L : Type*} [AddCommGroup L]
variable (B : L →ₗ[ℤ] L →ₗ[ℤ] ℤ)

/-- **Gram Matrix Change-of-Basis Formula (`G_{e'} = M * G_e * Mᵀ`):**
If `e'_i = ∑_j M_{ij} • e_j`, then `gramMatrix B e' = M * gramMatrix B e * Mᵀ`
and `det(gramMatrix B e') = (det M)^2 * det(gramMatrix B e)`. -/
theorem gramMatrix_changeOfBasis {r : ℕ} (e e' : Fin r → L) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ i : Fin r, e' i = ∑ j : Fin r, M i j • e j) :
    gramMatrix B e' = M * gramMatrix B e * Mᵀ := by
  ext i k
  simp only [gramMatrix, of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hM i, map_sum, LinearMap.sum_apply, hM k]
  calc
    ∑ j : Fin r, B (M i j • e j) (∑ l : Fin r, M k l • e l)
        = ∑ j : Fin r, ∑ l : Fin r, M i j * B (e j) (e l) * M k l := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_zsmul, smul_eq_mul]
          ring
    _ = ∑ l : Fin r, (∑ j : Fin r, M i j * B (e j) (e l)) * M k l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]

theorem gramMatrix_changeOfBasis_det {r : ℕ} (e e' : Fin r → L) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ i : Fin r, e' i = ∑ j : Fin r, M i j • e j) :
    (gramMatrix B e').det = M.det ^ 2 * (gramMatrix B e).det := by
  rw [gramMatrix_changeOfBasis B e e' M hM, det_mul, det_mul, det_transpose]
  ring

/-- **Gram-Determinant Index-1 Saturation Certificate:**
If `e'` is a family in `span_ℤ(e)` with transition matrix `M` (`e'_i = ∑_j M_{ij} e_j`),
`det(G_e) ≠ 0`, and `det(G_{e'}) = det(G_e)`, then `M.det = 1 ∨ M.det = -1` and
`spanSublattice e' = spanSublattice e`! -/
theorem saturation_of_equal_gram_det {r : ℕ} (e e' : Fin r → L) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ i : Fin r, e' i = ∑ j : Fin r, M i j • e j)
    (hdet_ne : (gramMatrix B e).det ≠ 0)
    (hdet_eq : (gramMatrix B e').det = (gramMatrix B e).det) :
    (M.det = 1 ∨ M.det = -1) ∧ spanSublattice e' = spanSublattice e := by
  have hsq : M.det ^ 2 = 1 := by
    have h1 := gramMatrix_changeOfBasis_det B e e' M hM
    rw [hdet_eq] at h1
    have h2 : (M.det ^ 2 - 1) * (gramMatrix B e).det = 0 := by linarith
    have h3 : M.det ^ 2 - 1 = 0 := (mul_eq_zero.mp h2).resolve_right hdet_ne
    linarith
  have hpm : M.det = 1 ∨ M.det = -1 := by
    have hfac : (M.det - 1) * (M.det + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  refine ⟨hpm, le_antisymm ?_ ?_⟩
  · rw [spanSublattice, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hM i]
    exact (mem_spanSublattice_iff e _).mpr ⟨fun j => M i j, rfl⟩
  · rw [spanSublattice, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    let d : ℤ := M.det
    have hmul : ∀ i : Fin r, ∑ k : Fin r, (M.adjugate j k * M k i) = if j = i then d else 0 := by
      intro i
      have h := congrFun (congrFun (adjugate_mul M) j) i
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, d] using h
    have hcomb : ∑ k : Fin r, M.adjugate j k • e' k = d • e j := by
      calc
        ∑ k : Fin r, M.adjugate j k • e' k
            = ∑ k : Fin r, ∑ i : Fin r, (M.adjugate j k * M k i) • e i := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hM k, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_smul]
        _ = ∑ i : Fin r, (∑ k : Fin r, M.adjugate j k * M k i) • e i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_smul]
        _ = ∑ i : Fin r, (if j = i then d else 0) • e i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hmul i]
        _ = d • e j := by
              rw [Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Ne.symm hij]
              · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hmem_d : d • e j ∈ spanSublattice e' := by
      rw [← hcomb]
      exact (mem_spanSublattice_iff e' _).mpr ⟨fun k => M.adjugate j k, rfl⟩
    rcases hpm with hd1 | hdm1
    · simpa [d, hd1] using hmem_d
    · have hneg : (-1 : ℤ) • e j ∈ spanSublattice e' := by simpa [d, hdm1] using hmem_d
      simpa using Submodule.smul_mem (spanSublattice e') (-1 : ℤ) hneg

end GramSaturation

section TorsionSaturation

/-- **Torsion-Plus-Mod-`m` Injectivity Certificate (`NS ↪ N × (NS / m NS)`):**
Let `T ≤ A` be a subgroup of an abelian group `A` killed by `m > 0`, and suppose `A / T`
is torsion-free (i.e., `m • b ∈ T → b ∈ T`). Then `T ∩ m • A = {0}`, so any element of `A`
whose images in `A / T` and `A / m A` both vanish is zero. -/
theorem torsion_quotient_diag_injective
    {A : Type*} [AddCommGroup A] (T : AddSubgroup A)
    {m : ℕ} (hm : 0 < m)
    (hkill : ∀ t ∈ T, m • t = 0)
    (htf : ∀ b : A, m • b ∈ T → b ∈ T)
    (a : A) (haT : a ∈ T) (haM : ∃ b : A, a = m • b) :
    a = 0 := by
  let _ := hm
  obtain ⟨b, rfl⟩ := haM
  exact hkill b (htf b haT)

end TorsionSaturation

section FiniteGroupCocycleAnnihilation

variable {Γ M : Type*} [Group Γ] [Fintype Γ] [AddCommGroup M] [DistribMulAction Γ M]

/-- **1-Cocycle Annihilation by `|Γ|`:**
For any finite group `Γ` acting additively on `M` and any 1-cocycle `f : Γ → M`
(`f (σ * τ) = f σ + σ • f τ`), `|Γ| • f` is a 1-coboundary with explicit witness
`m = -∑ τ, f τ`. Hence `|Γ| • H^1(Γ, M) = 0`. -/
theorem oneCocycle_killed_by_card_of_finite
    (f : Γ → M) (hcoc : ∀ σ τ : Γ, f (σ * τ) = f σ + σ • f τ) :
    ∃ m : M, ∀ σ : Γ, Fintype.card Γ • f σ = σ • m - m := by
  refine ⟨-(∑ τ : Γ, f τ), fun σ => ?_⟩
  have hsum : ∑ τ : Γ, f (σ * τ) = Fintype.card Γ • f σ + σ • (∑ τ : Γ, f τ) := by
    calc
      ∑ τ : Γ, f (σ * τ) = ∑ τ : Γ, (f σ + σ • f τ) :=
        Finset.sum_congr rfl fun τ _ => hcoc σ τ
      _ = (∑ _τ : Γ, f σ) + ∑ τ : Γ, σ • f τ := Finset.sum_add_distrib
      _ = Fintype.card Γ • f σ + σ • (∑ τ : Γ, f τ) := by
        rw [Finset.sum_const, Finset.card_univ, Finset.smul_sum]
  have hshift : ∑ τ : Γ, f (σ * τ) = ∑ τ : Γ, f τ :=
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  rw [hshift] at hsum
  rw [smul_neg, sub_neg_eq_add]
  calc
    Fintype.card Γ • f σ = (Fintype.card Γ • f σ + σ • (∑ τ : Γ, f τ)) - σ • (∑ τ : Γ, f τ) := by
      abel
    _ = (∑ τ : Γ, f τ) - σ • (∑ τ : Γ, f τ) := by rw [← hsum]
    _ = -(σ • (∑ τ : Γ, f τ)) + ∑ τ : Γ, f τ := by abel

/-- **2-Cocycle Annihilation by `|Γ|`:**
For any finite group `Γ` acting additively on `M` and any 2-cocycle `c : Γ × Γ → M`
(`σ • c τ ρ - c (σ * τ) ρ + c σ (τ * ρ) - c σ τ = 0`), `|Γ| • c` is a 2-coboundary
in the exact convention of `BrauerCohomology.IsCoboundary`, with explicit witness
`b σ = ∑ ρ, c σ ρ`. Hence `|Γ| • H^2(Γ, M) = 0`. -/
theorem twoCocycle_killed_by_card_of_finite
    (c : Γ → Γ → M)
    (hcoc : ∀ σ τ ρ : Γ, σ • c τ ρ - c (σ * τ) ρ + c σ (τ * ρ) - c σ τ = 0) :
    IsCoboundary (fun σ τ => Fintype.card Γ • c σ τ) := by
  refine ⟨fun σ => ∑ ρ : Γ, c σ ρ, fun σ τ => ?_⟩
  have hsum : ∑ ρ : Γ, (σ • c τ ρ - c (σ * τ) ρ + c σ (τ * ρ) - c σ τ) = 0 :=
    Finset.sum_eq_zero fun ρ _ => hcoc σ τ ρ
  have hexpand :
      ∑ ρ : Γ, (σ • c τ ρ - c (σ * τ) ρ + c σ (τ * ρ) - c σ τ) =
        σ • (∑ ρ : Γ, c τ ρ) - (∑ ρ : Γ, c (σ * τ) ρ) + (∑ ρ : Γ, c σ (τ * ρ)) -
          Fintype.card Γ • c σ τ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_const, Finset.card_univ]
  have hshift : ∑ ρ : Γ, c σ (τ * ρ) = ∑ ρ : Γ, c σ ρ :=
    Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)
  rw [hexpand, hshift] at hsum
  calc
    Fintype.card Γ • c σ τ
        = (σ • (∑ ρ : Γ, c τ ρ) - (∑ ρ : Γ, c (σ * τ) ρ) + (∑ ρ : Γ, c σ ρ)) -
            (σ • (∑ ρ : Γ, c τ ρ) - (∑ ρ : Γ, c (σ * τ) ρ) + (∑ ρ : Γ, c σ ρ) -
              Fintype.card Γ • c σ τ) := by abel
    _ = (σ • (∑ ρ : Γ, c τ ρ) - (∑ ρ : Γ, c (σ * τ) ρ) + (∑ ρ : Γ, c σ ρ)) - 0 := by
          rw [hsum]
    _ = σ • (∑ ρ : Γ, c τ ρ) - (∑ ρ : Γ, c (σ * τ) ρ) + (∑ ρ : Γ, c σ ρ) := sub_zero _

end FiniteGroupCocycleAnnihilation

end Char0TateBrauer
