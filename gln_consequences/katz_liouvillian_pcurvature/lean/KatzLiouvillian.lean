import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Katz's Liouvillian-Solvability, Abelian, Unipotent, and Algebraic-Wronskian p-Curvature Theorems

Standalone Lean 4 (`v4.36.0` / Mathlib `v4.36.0`) formalization accompanying Sub-paper 10 of
`gln_consequences`:
1. Exact dual-number determinant formula `det (1 + ε · N) = 1 + ε · tr(N)` over any commutative ring
   and any dimension `n : ℕ`.
2. Identification of the dual-number Lie algebras of `SL_n` (traceless matrices), the Borel subgroup
   `B_n` (upper-triangular matrices), the unipotent radical `U_n` (strictly upper-triangular
   matrices), and the diagonal torus `T_n` (diagonal matrices), matching `constantterm/gln`'s
   verbatim `DualNumber L` definition of `AlgebraicGroup.lieAlgebra`.
3. Minimality transport from `GrothendieckKatz.KatzConjecture`: Liouvillian solvability, abelian
   monodromy, unipotent (iterated-integral) monodromy, and algebraic Wronskian (`tr(ψ_p) = 0`).
-/

namespace KatzLiouvillian

open Matrix DualNumber

section DualNumberMatrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The dual-number deformation `I + ε · N` of the identity matrix. -/
def dualDeform (N : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (DualNumber R) :=
  1 + N.map (fun a => a • (eps : DualNumber R))

/-- Explicit entry formula for `dualDeform N`. -/
lemma dualDeform_apply (N : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    dualDeform N i j = (if i = j then 1 else 0) + N i j • (eps : DualNumber R) := by
  simp [dualDeform, Matrix.one_apply]

/-- Off-diagonal entries of `dualDeform N` are pure `ε`-multiples. -/
lemma dualDeform_apply_ne (N : Matrix (Fin n) (Fin n) R) {i j : Fin n} (h : i ≠ j) :
    dualDeform N i j = N i j • (eps : DualNumber R) := by
  simp [dualDeform_apply, h]

/-- Diagonal entries of `dualDeform N` are `1 + N i i • ε`. -/
lemma dualDeform_apply_eq (N : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    dualDeform N i i = 1 + N i i • (eps : DualNumber R) := by
  simp [dualDeform_apply]

/-- Product of two pure `ε`-multiples vanishes in `DualNumber R`. -/
lemma smul_eps_mul_smul_eps (a b : R) :
    (a • (eps : DualNumber R)) * (b • (eps : DualNumber R)) = 0 := by
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero,
      mul_zero, TrivSqZeroExt.fst_zero]
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
      DualNumber.fst_eps, DualNumber.snd_eps, smul_zero, zero_smul, TrivSqZeroExt.snd_zero,
      MulOpposite.op_zero, add_zero]

/-- Product over a finset of `1 + f i • ε` equals `1 + (∑ i ∈ s, f i) • ε`. -/
lemma prod_one_add_smul_eps {ι : Type*} (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, ((1 : DualNumber R) + f i • (eps : DualNumber R)) =
      1 + (∑ i ∈ s, f i) • (eps : DualNumber R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
    have hmul :
        ((1 : DualNumber R) + f a • eps) * (1 + (∑ x ∈ s, f x) • eps) =
          1 + (f a • eps + (∑ x ∈ s, f x) • eps) +
            (f a • eps) * ((∑ x ∈ s, f x) • eps) := by
      ring
    rw [hmul, smul_eps_mul_smul_eps, add_zero, add_smul]

/-- Any non-identity permutation of `Fin n` moves at least two distinct elements. -/
lemma exists_two_moved_of_ne_one {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ i j : Fin n, i ≠ j ∧ σ i ≠ i ∧ σ j ≠ j := by
  have h1 : ∃ i : Fin n, σ i ≠ i := by
    by_contra h
    push Not at h
    exact hσ (Equiv.ext h)
  rcases h1 with ⟨i, hi⟩
  refine ⟨i, σ i, hi.symm, hi, ?_⟩
  intro hfix
  exact hi (σ.injective hfix)

/-- Every non-identity permutation contributes `0` to `det (I + ε · N)`. -/
lemma prod_dualDeform_eq_zero_of_ne_one (N : Matrix (Fin n) (Fin n) R)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∏ i : Fin n, dualDeform N (σ i) i = 0 := by
  classical
  rcases exists_two_moved_of_ne_one hσ with ⟨i, j, hij, hi, hj⟩
  have hmem_i : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hmem_j : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ _ hmem_i]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hmem_j]
  rw [dualDeform_apply_ne N hi, dualDeform_apply_ne N hj]
  rw [← mul_assoc, smul_eps_mul_smul_eps, zero_mul]

/-- **Exact Dual-Number Determinant Identity:**
    For every `N ∈ M_n(R)`, `det (I + ε · N) = 1 + ε · tr(N)` in `DualNumber R`. -/
theorem det_dualDeform (N : Matrix (Fin n) (Fin n) R) :
    (dualDeform N).det = 1 + (Matrix.trace N) • (eps : DualNumber R) := by
  classical
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    have hdiag : (∏ i : Fin n, dualDeform N i i) =
        ∏ i : Fin n, ((1 : DualNumber R) + N i i • (eps : DualNumber R)) :=
      Finset.prod_congr rfl fun i _ => dualDeform_apply_eq N i
    rw [hdiag, prod_one_add_smul_eps]
    rfl
  · intro σ _ hσ
    rw [prod_dualDeform_eq_zero_of_ne_one N hσ, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `dualDeform N` is invertible in `M_n(DualNumber R)` with explicit inverse `dualDeform (-N)`. -/
theorem dualDeform_mul_neg (N : Matrix (Fin n) (Fin n) R) :
    dualDeform N * dualDeform (-N) = 1 := by
  let E : Matrix (Fin n) (Fin n) (DualNumber R) := N.map (fun a => a • (eps : DualNumber R))
  have hpos : dualDeform N = 1 + E := rfl
  have hneg : dualDeform (-N) = 1 - E := by
    apply Matrix.ext; intro i j
    simp only [dualDeform, E, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.neg_apply, neg_smul, sub_eq_add_neg]
  have hE2 : E * E = 0 := by
    apply Matrix.ext; intro i j
    simp only [E, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => smul_eps_mul_smul_eps (N i k) (N k j)
  rw [hpos, hneg, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hE2, sub_zero, sub_add_cancel]

/-- `dualDeform N` as an element of `GL (Fin n) (DualNumber R)`. -/
def dualDeformGL (N : Matrix (Fin n) (Fin n) R) : GL (Fin n) (DualNumber R) where
  val := dualDeform N
  inv := dualDeform (-N)
  val_inv := dualDeform_mul_neg N
  inv_val := by
    have h := dualDeform_mul_neg (-N)
    simpa using h

/-- `det (dualDeform N) = 1` in `DualNumber R` if and only if `tr(N) = 0`. -/
theorem det_dualDeform_eq_one_iff (N : Matrix (Fin n) (Fin n) R) :
    (dualDeform N).det = 1 ↔ Matrix.trace N = 0 := by
  rw [det_dualDeform]
  constructor
  · intro h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, zero_add,
      TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one] using hsnd
  · intro h
    simp [h]

end DualNumberMatrix

section LieAlgebrasAndKatz

variable {L : Type*} [Field L] {n : ℕ}

/-- Dual-number Lie algebra of a subgroup functor at `DualNumber L`, matching
    `constantterm/gln`'s `GrothendieckKatz.AlgebraicGroup.lieAlgebra`. -/
def lieAlgebraOf (P : Subgroup (GL (Fin n) (DualNumber L))) : Set (Matrix (Fin n) (Fin n) L) :=
  {N | ∃ g ∈ P, g.val = dualDeform N}

/-- The special linear subgroup `SL_n(DualNumber L)`. -/
def SLSubgroup (L : Type*) [Field L] (n : ℕ) : Subgroup (GL (Fin n) (DualNumber L)) where
  carrier := {g | g.val.det = 1}
  mul_mem' {a b} ha hb := by
    change (a.val * b.val).det = 1
    rw [Matrix.det_mul, ha, hb, mul_one]
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) (DualNumber L)).det = 1
    exact Matrix.det_one
  inv_mem' {a} ha := by
    change a.inv.det = 1
    have h : a.val.det * a.inv.det = 1 := by
      rw [← Matrix.det_mul, a.val_inv, Matrix.det_one]
    rw [ha, one_mul] at h
    exact h

/-- **Exact `SL_n` Lie Algebra Identification:**
    `N ∈ Lie(SL_n)` if and only if `tr(N) = 0`. -/
theorem lieAlgebra_SL_iff (N : Matrix (Fin n) (Fin n) L) :
    N ∈ lieAlgebraOf (SLSubgroup L n) ↔ Matrix.trace N = 0 := by
  constructor
  · rintro ⟨g, hg, hval⟩
    have hdet : (dualDeform N).det = 1 := by rw [← hval]; exact hg
    exact (det_dualDeform_eq_one_iff N).mp hdet
  · intro htr
    refine ⟨dualDeformGL N, ?_, rfl⟩
    exact (det_dualDeform_eq_one_iff N).mpr htr

/-- The Borel subgroup `B_n(DualNumber L)` of upper-triangular invertible matrices. -/
def BorelSubgroup (L : Type*) [Field L] (n : ℕ) : Subgroup (GL (Fin n) (DualNumber L)) where
  carrier := {g | ∀ i j : Fin n, j < i → g.val i j = 0}
  mul_mem' {a b} ha hb i j hij := by
    change (a.val * b.val) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [ha i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hij (le_of_not_gt hki)
      rw [hb k j hjk, mul_zero]
  one_mem' i j hij := by
    change (1 : Matrix (Fin n) (Fin n) (DualNumber L)) i j = 0
    exact Matrix.one_apply_ne (ne_of_gt hij)
  inv_mem' {a} ha := by
    -- Induction on `j` shows `a.inv` is upper-triangular whenever `a.val` is upper-triangular.
    intro i j hij
    change a.inv i j = 0
    -- Use `a.val * a.inv = 1`: we prove by strong induction on `n - 1 - i` (downward on `i`).
    have hmain : ∀ m : ℕ, ∀ i j : Fin n, n - 1 - i.val = m → j < i → a.inv i j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i j hm hij
        have hdiag_unit : IsUnit (a.val i i) := by
          have hmul : (a.val * a.inv) i i = 1 := by rw [a.val_inv]; simp
          rw [Matrix.mul_apply] at hmul
          have hsum : (∑ k : Fin n, a.val i k * a.inv k i) = a.val i i * a.inv i i := by
            apply Finset.sum_eq_single i
            · intro k _ hki
              rcases lt_or_gt_of_ne hki with hlt | hgt
              · rw [ha i k hlt, zero_mul]
              · have hkm : n - 1 - k.val < m := by omega
                rw [ih (n - 1 - k.val) hkm k i rfl hgt, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum] at hmul
          exact ⟨⟨a.val i i, a.inv i i, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
        have hmul0 : (a.val * a.inv) i j = 0 := by
          rw [a.val_inv, Matrix.one_apply_ne (ne_of_gt hij)]
        rw [Matrix.mul_apply] at hmul0
        have hsum0 : (∑ k : Fin n, a.val i k * a.inv k j) = a.val i i * a.inv i j := by
          apply Finset.sum_eq_single i
          · intro k _ hki
            rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [ha i k hlt, zero_mul]
            · have hkm : n - 1 - k.val < m := by omega
              rw [ih (n - 1 - k.val) hkm k j rfl (lt_trans hij hgt), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum0] at hmul0
        exact hdiag_unit.mul_right_eq_zero.mp hmul0
    exact hmain (n - 1 - i.val) i j rfl hij

/-- **Exact Borel Lie Algebra Identification:**
    `N ∈ Lie(B_n)` if and only if `N` is upper-triangular (`j < i → N i j = 0`). -/
theorem lieAlgebra_Borel_iff (N : Matrix (Fin n) (Fin n) L) :
    N ∈ lieAlgebraOf (BorelSubgroup L n) ↔ ∀ i j : Fin n, j < i → N i j = 0 := by
  constructor
  · rintro ⟨g, hg, hval⟩ i j hij
    have h0 : dualDeform N i j = 0 := by rw [← hval]; exact hg i j hij
    rw [dualDeform_apply_ne N (ne_of_gt hij)] at h0
    have hsnd := congrArg TrivSqZeroExt.snd h0
    simpa only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one,
      TrivSqZeroExt.snd_zero] using hsnd
  · intro hN
    refine ⟨dualDeformGL N, ?_, rfl⟩
    intro i j hij
    change dualDeform N i j = 0
    rw [dualDeform_apply_ne N (ne_of_gt hij), hN i j hij, zero_smul]

/-- The unipotent subgroup `U_n(DualNumber L)` of unitriangular matrices. -/
def UnipotentSubgroup (L : Type*) [Field L] (n : ℕ) : Subgroup (GL (Fin n) (DualNumber L)) where
  carrier := {g | (∀ i j : Fin n, j < i → g.val i j = 0) ∧ (∀ i : Fin n, g.val i i = 1)}
  mul_mem' {a b} ha hb := by
    refine ⟨(BorelSubgroup L n).mul_mem ha.1 hb.1, ?_⟩
    intro i
    change (a.val * b.val) i i = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ha.2 i, hb.2 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [ha.1 i k hlt, zero_mul]
      · rw [hb.1 k i hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  one_mem' := ⟨(BorelSubgroup L n).one_mem, fun i => by simp⟩
  inv_mem' {a} ha := by
    have hinvB : ∀ i j : Fin n, j < i → a.inv i j = 0 := (BorelSubgroup L n).inv_mem ha.1
    refine ⟨hinvB, ?_⟩
    intro i
    change a.inv i i = 1
    have hmul : (a.val * a.inv) i i = 1 := by rw [a.val_inv]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
    · rw [ha.2 i, one_mul] at hmul; exact hmul
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [ha.1 i k hlt, zero_mul]
      · rw [hinvB k i hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Unipotent Lie Algebra Identification:**
    `N ∈ Lie(U_n)` if and only if `N` is strictly upper-triangular (`j ≤ i → N i j = 0`). -/
theorem lieAlgebra_Unipotent_iff (N : Matrix (Fin n) (Fin n) L) :
    N ∈ lieAlgebraOf (UnipotentSubgroup L n) ↔ ∀ i j : Fin n, j ≤ i → N i j = 0 := by
  constructor
  · rintro ⟨g, ⟨hgB, hgD⟩, hval⟩ i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · have h0 : dualDeform N i j = 0 := by rw [← hval]; exact hgB i j hlt
      rw [dualDeform_apply_ne N (ne_of_gt hlt)] at h0
      have hsnd := congrArg TrivSqZeroExt.snd h0
      simpa only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one,
        TrivSqZeroExt.snd_zero] using hsnd
    · have h1 : dualDeform N j j = 1 := by rw [← hval]; exact hgD j
      rw [dualDeform_apply_eq N j] at h1
      have hsnd := congrArg TrivSqZeroExt.snd h1
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, zero_add,
        TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one] at hsnd
      exact hsnd
  · intro hN
    refine ⟨dualDeformGL N, ⟨?_, ?_⟩, rfl⟩
    · intro i j hij
      change dualDeform N i j = 0
      rw [dualDeform_apply_ne N (ne_of_gt hij), hN i j (le_of_lt hij), zero_smul]
    · intro i
      change dualDeform N i i = 1
      rw [dualDeform_apply_eq N i, hN i i le_rfl, zero_smul, add_zero]

/-- The diagonal torus `T_n(DualNumber L)`. -/
def TorusSubgroup (L : Type*) [Field L] (n : ℕ) : Subgroup (GL (Fin n) (DualNumber L)) where
  carrier := {g | ∀ i j : Fin n, i ≠ j → g.val i j = 0}
  mul_mem' {a b} ha hb i j hij := by
    change (a.val * b.val) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : i = k
    · subst hik; rw [hb i j hij, mul_zero]
    · rw [ha i k hik, zero_mul]
  one_mem' i j hij := by
    change (1 : Matrix (Fin n) (Fin n) (DualNumber L)) i j = 0
    exact Matrix.one_apply_ne hij
  inv_mem' {a} ha i j hij := by
    change a.inv i j = 0
    have hdiag_unit : IsUnit (a.val i i) := by
      have hmul : (a.val * a.inv) i i = 1 := by rw [a.val_inv]; simp
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
      · exact ⟨⟨a.val i i, a.inv i i, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
      · intro k _ hki; rw [ha i k hki.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmul0 : (a.val * a.inv) i j = 0 := by rw [a.val_inv, Matrix.one_apply_ne hij]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul0
    · exact hdiag_unit.mul_right_eq_zero.mp hmul0
    · intro k _ hki; rw [ha i k hki.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Diagonal Torus Lie Algebra Identification:**
    `N ∈ Lie(T_n)` if and only if `N` is diagonal (`i ≠ j → N i j = 0`). -/
theorem lieAlgebra_Torus_iff (N : Matrix (Fin n) (Fin n) L) :
    N ∈ lieAlgebraOf (TorusSubgroup L n) ↔ ∀ i j : Fin n, i ≠ j → N i j = 0 := by
  constructor
  · rintro ⟨g, hg, hval⟩ i j hij
    have h0 : dualDeform N i j = 0 := by rw [← hval]; exact hg i j hij
    rw [dualDeform_apply_ne N hij] at h0
    have hsnd := congrArg TrivSqZeroExt.snd h0
    simpa only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_one,
      TrivSqZeroExt.snd_zero] using hsnd
  · intro hN
    refine ⟨dualDeformGL N, ?_, rfl⟩
    intro i j hij
    change dualDeform N i j = 0
    rw [dualDeform_apply_ne N hij, hN i j hij, zero_smul]

/-- **Katz Minimality Transport (General Form):**
    Given Katz's minimality conclusion `PCurvaturesIn Lie(G)` and `∀ H, PCurvaturesIn Lie(H) → Lie(G) ⊆ Lie(H)`,
    the differential Galois Lie algebra `Lie(G)` is contained in `Lie(H)` if and only if the
    `p`-curvatures lie in `Lie(H)`. -/
theorem katz_minimality_iff {PCurvIn : Set (Matrix (Fin n) (Fin n) L) → Prop}
    (hmono : ∀ {S T : Set (Matrix (Fin n) (Fin n) L)}, S ⊆ T → PCurvIn S → PCurvIn T)
    (G H : Subgroup (GL (Fin n) (DualNumber L)))
    (hG_in : PCurvIn (lieAlgebraOf G))
    (hG_min : ∀ K : Subgroup (GL (Fin n) (DualNumber L)),
      PCurvIn (lieAlgebraOf K) → lieAlgebraOf G ⊆ lieAlgebraOf K) :
    lieAlgebraOf G ⊆ lieAlgebraOf H ↔ PCurvIn (lieAlgebraOf H) :=
  ⟨fun hsub => hmono hsub hG_in, hG_min H⟩

/-- **Algebraic Wronskian Criterion (`tr(ψ_p) = 0 ↔ Lie(G) ⊆ sl_n`):**
    Under Katz's theorem, every element of `Lie(G)` is traceless if and only if all `p`-curvatures
    are traceless. -/
theorem katz_algebraic_wronskian_iff {PCurvIn : Set (Matrix (Fin n) (Fin n) L) → Prop}
    (hmono : ∀ {S T : Set (Matrix (Fin n) (Fin n) L)}, S ⊆ T → PCurvIn S → PCurvIn T)
    (G : Subgroup (GL (Fin n) (DualNumber L)))
    (hG_in : PCurvIn (lieAlgebraOf G))
    (hG_min : ∀ K : Subgroup (GL (Fin n) (DualNumber L)),
      PCurvIn (lieAlgebraOf K) → lieAlgebraOf G ⊆ lieAlgebraOf K) :
    (∀ N ∈ lieAlgebraOf G, Matrix.trace N = 0) ↔
      PCurvIn {N : Matrix (Fin n) (Fin n) L | Matrix.trace N = 0} := by
  have heq : lieAlgebraOf (SLSubgroup L n) = {N | Matrix.trace N = 0} := by
    ext N; exact lieAlgebra_SL_iff N
  rw [← heq, ← katz_minimality_iff hmono G (SLSubgroup L n) hG_in hG_min]
  constructor
  · intro h N hN; rw [heq]; exact h N hN
  · intro h N hN; have := h hN; rwa [heq] at this

/-- **Liouvillian Solvability Criterion (Borel Conjugacy Form):**
    Under Katz's theorem, `Lie(G)` is upper-triangular (solvable) if and only if all `p`-curvatures
    are upper-triangular. -/
theorem katz_liouvillian_borel_iff {PCurvIn : Set (Matrix (Fin n) (Fin n) L) → Prop}
    (hmono : ∀ {S T : Set (Matrix (Fin n) (Fin n) L)}, S ⊆ T → PCurvIn S → PCurvIn T)
    (G : Subgroup (GL (Fin n) (DualNumber L)))
    (hG_in : PCurvIn (lieAlgebraOf G))
    (hG_min : ∀ K : Subgroup (GL (Fin n) (DualNumber L)),
      PCurvIn (lieAlgebraOf K) → lieAlgebraOf G ⊆ lieAlgebraOf K) :
    (∀ N ∈ lieAlgebraOf G, ∀ i j : Fin n, j < i → N i j = 0) ↔
      PCurvIn {N : Matrix (Fin n) (Fin n) L | ∀ i j : Fin n, j < i → N i j = 0} := by
  have heq : lieAlgebraOf (BorelSubgroup L n) = {N | ∀ i j : Fin n, j < i → N i j = 0} := by
    ext N; exact lieAlgebra_Borel_iff N
  rw [← heq, ← katz_minimality_iff hmono G (BorelSubgroup L n) hG_in hG_min]
  constructor
  · intro h N hN; rw [heq]; exact h N hN
  · intro h N hN; have := h hN; rwa [heq] at this

/-- **Unipotent / Iterated-Integral Criterion:**
    Under Katz's theorem, `Lie(G)` is strictly upper-triangular (unipotent) if and only if all
    `p`-curvatures are strictly upper-triangular. -/
theorem katz_unipotent_iff {PCurvIn : Set (Matrix (Fin n) (Fin n) L) → Prop}
    (hmono : ∀ {S T : Set (Matrix (Fin n) (Fin n) L)}, S ⊆ T → PCurvIn S → PCurvIn T)
    (G : Subgroup (GL (Fin n) (DualNumber L)))
    (hG_in : PCurvIn (lieAlgebraOf G))
    (hG_min : ∀ K : Subgroup (GL (Fin n) (DualNumber L)),
      PCurvIn (lieAlgebraOf K) → lieAlgebraOf G ⊆ lieAlgebraOf K) :
    (∀ N ∈ lieAlgebraOf G, ∀ i j : Fin n, j ≤ i → N i j = 0) ↔
      PCurvIn {N : Matrix (Fin n) (Fin n) L | ∀ i j : Fin n, j ≤ i → N i j = 0} := by
  have heq : lieAlgebraOf (UnipotentSubgroup L n) = {N | ∀ i j : Fin n, j ≤ i → N i j = 0} := by
    ext N; exact lieAlgebra_Unipotent_iff N
  rw [← heq, ← katz_minimality_iff hmono G (UnipotentSubgroup L n) hG_in hG_min]
  constructor
  · intro h N hN; rw [heq]; exact h N hN
  · intro h N hN; have := h hN; rwa [heq] at this

/-- **Abelian Monodromy Criterion (Diagonal Torus Form):**
    Under Katz's theorem, `Lie(G)` is diagonal (hence abelian) if and only if all `p`-curvatures
    are diagonal. -/
theorem katz_abelian_torus_iff {PCurvIn : Set (Matrix (Fin n) (Fin n) L) → Prop}
    (hmono : ∀ {S T : Set (Matrix (Fin n) (Fin n) L)}, S ⊆ T → PCurvIn S → PCurvIn T)
    (G : Subgroup (GL (Fin n) (DualNumber L)))
    (hG_in : PCurvIn (lieAlgebraOf G))
    (hG_min : ∀ K : Subgroup (GL (Fin n) (DualNumber L)),
      PCurvIn (lieAlgebraOf K) → lieAlgebraOf G ⊆ lieAlgebraOf K) :
    (∀ N ∈ lieAlgebraOf G, ∀ i j : Fin n, i ≠ j → N i j = 0) ↔
      PCurvIn {N : Matrix (Fin n) (Fin n) L | ∀ i j : Fin n, i ≠ j → N i j = 0} := by
  have heq : lieAlgebraOf (TorusSubgroup L n) = {N | ∀ i j : Fin n, i ≠ j → N i j = 0} := by
    ext N; exact lieAlgebra_Torus_iff N
  rw [← heq, ← katz_minimality_iff hmono G (TorusSubgroup L n) hG_in hG_min]
  constructor
  · intro h N hN; rw [heq]; exact h N hN
  · intro h N hN; have := h hN; rwa [heq] at this

end LieAlgebrasAndKatz

end KatzLiouvillian
