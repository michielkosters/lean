module

public import TensorRSProximity.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Finset Matrix

namespace TensorRSProximity

section SyndromeAndVandermonde

variable {F : Type*} [Field F]

/-- Lagrange barycentric weight `v_x = (∏_{y ∈ D \ {x}} (x - y))⁻¹` for `x ∈ D`. -/
noncomputable def baryWeight (D : Finset F) (x : D) : F :=
  (∏ y ∈ D.erase x.1, (x.1 - y))⁻¹

lemma baryWeight_ne_zero (D : Finset F) (x : D) : baryWeight D x ≠ 0 := by
  unfold baryWeight
  refine inv_ne_zero ?_
  rw [Finset.prod_ne_zero_iff]
  intro y hy
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm

/-- The `m`-th Reed–Solomon syndrome of a word `w : D → F`. -/
noncomputable def syndrome (D : Finset F) (w : D → F) (m : ℕ) : F :=
  ∑ x : D, baryWeight D x * (x.1 : F) ^ m * w x

lemma syndrome_add (D : Finset F) (u v : D → F) (m : ℕ) :
    syndrome D (u + v) m = syndrome D u m + syndrome D v m := by
  simp only [syndrome, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma syndrome_sub (D : Finset F) (u v : D → F) (m : ℕ) :
    syndrome D (u - v) m = syndrome D u m - syndrome D v m := by
  simp only [syndrome, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma syndrome_smul (D : Finset F) (a : F) (u : D → F) (m : ℕ) :
    syndrome D (a • u) m = a * syndrome D u m := by
  simp only [syndrome, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma syndrome_sum {ι : Type*} (s : Finset ι) (D : Finset F) (f : ι → (D → F)) (m : ℕ) :
    syndrome D (∑ i ∈ s, f i) m = ∑ i ∈ s, syndrome D (f i) m := by
  induction s using Finset.induction with
  | empty => simp [syndrome]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, syndrome_add, ih]

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → F[X]) (a : F) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (Polynomial.evalRingHom a) f s

private lemma coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → F[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff F n) f s

/-- Top coefficient of a polynomial of degree `< |D|` via Lagrange interpolation. -/
lemma lagrange_coeff_top {D : Finset F} (hD : 1 ≤ D.card) {p : F[X]}
    (hp : p ∈ Polynomial.degreeLT F D.card) :
    p.coeff (D.card - 1) = ∑ x : D, baryWeight D x * p.eval x.1 := by
  let L : D → F[X] := fun x => C (baryWeight D x) * ∏ y ∈ D.erase x.1, (X - C y)
  have hL_deg : ∀ x : D, (L x).natDegree = D.card - 1 := by
    intro x
    have hprod_deg : (∏ y ∈ D.erase x.1, (X - C y)).natDegree = D.card - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)]
      simp [Finset.card_erase_of_mem x.2]
    rw [Polynomial.natDegree_C_mul (baryWeight_ne_zero D x), hprod_deg]
  have hL_coeff : ∀ x : D, (L x).coeff (D.card - 1) = baryWeight D x := by
    intro x
    have hmon : (∏ y ∈ D.erase x.1, (X - C y)).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)
    have hprod_deg : (∏ y ∈ D.erase x.1, (X - C y)).natDegree = D.card - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)]
      simp [Finset.card_erase_of_mem x.2]
    rw [Polynomial.coeff_C_mul, ← hprod_deg, hmon.coeff_natDegree, mul_one]
  have hL_eval : ∀ x y : D, (L x).eval y.1 = if y = x then 1 else 0 := by
    intro x y
    simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      unfold baryWeight
      refine inv_mul_cancel₀ ?_
      rw [Finset.prod_ne_zero_iff]
      intro z hz
      exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
    · simp only [hyx, ↓reduceIte]
      have hmem : y.1 ∈ D.erase x.1 := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hyx, y.2⟩
      rw [Finset.prod_eq_zero hmem (sub_self y.1), mul_zero]
  let q : F[X] := ∑ x : D, C (p.eval x.1) * L x
  have hq_degLT : q ∈ Polynomial.degreeLT F D.card := by
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : C (p.eval x.1) * L x = 0
    · rw [h0]; exact WithBot.bot_lt_coe D.card
    · rw [← Polynomial.natDegree_lt_iff_degree_lt h0]
      have hle : (C (p.eval x.1) * L x).natDegree ≤ (L x).natDegree := by
        calc (C (p.eval x.1) * L x).natDegree
            ≤ (C (p.eval x.1)).natDegree + (L x).natDegree := Polynomial.natDegree_mul_le
          _ = (L x).natDegree := by simp
      rw [hL_deg x] at hle
      omega
  have hpq : p = q := by
    have hsub_mem : p - q ∈ Polynomial.degreeLT F D.card :=
      (Polynomial.degreeLT F D.card).sub_mem hp hq_degLT
    have hzero : ∀ a ∈ D, (p - q).eval a = 0 := by
      intro a ha
      rw [Polynomial.eval_sub]
      have hqe : q.eval a = p.eval a := by
        dsimp only [q]
        rw [eval_sum_poly]
        have hsum :
            ∑ x : D, (C (p.eval x.1) * L x).eval a =
            ∑ x : D, p.eval x.1 * (if (⟨a, ha⟩ : D) = x then 1 else 0) :=
          Finset.sum_congr rfl fun x _ => by
            rw [Polynomial.eval_mul, Polynomial.eval_C, hL_eval x ⟨a, ha⟩]
        rw [hsum]
        simp
      rw [hqe, sub_self]
    exact sub_eq_zero.mp (poly_eq_zero_of_eval_eq_zero_on hsub_mem hzero)
  conv_lhs => rw [hpq]
  dsimp only [q]
  rw [coeff_sum_poly]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Polynomial.coeff_C_mul, hL_coeff x, mul_comm]

/-- Syndrome characterization of `rsCode D k` (`1 ≤ k ≤ D.card`):
a word `w : D → F` is a Reed–Solomon codeword iff its first `D.card - k` syndromes vanish. -/
lemma mem_rsCode_iff_syndrome_eq_zero {D : Finset F} {k : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (w : D → F) :
    w ∈ rsCode D k ↔ ∀ m < D.card - k, syndrome D w m = 0 := by
  have hD1 : 1 ≤ D.card := le_trans hk hkD
  constructor
  · intro hw m hm
    rw [mem_rsCode_iff hk] at hw
    rcases hw with ⟨p, hpdeg, hpeval⟩
    let q : F[X] := X ^ m * p
    have hq_degLT : q ∈ Polynomial.degreeLT F D.card := by
      rw [Polynomial.mem_degreeLT]
      by_cases hq0 : q = 0
      · rw [hq0]; exact WithBot.bot_lt_coe D.card
      · rw [← Polynomial.natDegree_lt_iff_degree_lt hq0]
        have hle : q.natDegree ≤ m + p.natDegree := by
          simpa [q] using Polynomial.natDegree_mul_le (p := X ^ m) (q := p)
        omega
    have hq_top : q.coeff (D.card - 1) = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hle : q.natDegree ≤ m + p.natDegree := by
          simpa [q] using Polynomial.natDegree_mul_le (p := X ^ m) (q := p)
        omega
    have htop := lagrange_coeff_top hD1 hq_degLT
    rw [hq_top] at htop
    symm
    refine htop.trans (Finset.sum_congr rfl fun x _ => ?_)
    simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hpeval x]
    ring
  · intro hsyn
    let L : D → F[X] := fun x => C (baryWeight D x) * ∏ y ∈ D.erase x.1, (X - C y)
    let p : F[X] := ∑ x : D, C (w x) * L x
    have hL_deg : ∀ x : D, (L x).natDegree = D.card - 1 := by
      intro x
      have hprod_deg : (∏ y ∈ D.erase x.1, (X - C y)).natDegree = D.card - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)]
        simp [Finset.card_erase_of_mem x.2]
      rw [Polynomial.natDegree_C_mul (baryWeight_ne_zero D x), hprod_deg]
    have hp_degLT : p ∈ Polynomial.degreeLT F D.card := by
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [Polynomial.mem_degreeLT]
      by_cases h0 : C (w x) * L x = 0
      · rw [h0]; exact WithBot.bot_lt_coe D.card
      · rw [← Polynomial.natDegree_lt_iff_degree_lt h0]
        have hle : (C (w x) * L x).natDegree ≤ (L x).natDegree := by
          calc (C (w x) * L x).natDegree
              ≤ (C (w x)).natDegree + (L x).natDegree := Polynomial.natDegree_mul_le
            _ = (L x).natDegree := by simp
        rw [hL_deg x] at hle
        omega
    have hp_eval : ∀ x : D, p.eval x.1 = w x := by
      intro x
      dsimp only [p]
      rw [eval_sum_poly]
      have hL_eval : ∀ y : D, (L y).eval x.1 = if x = y then 1 else 0 := by
        intro y
        simp only [L, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte]
          unfold baryWeight
          refine inv_mul_cancel₀ ?_
          rw [Finset.prod_ne_zero_iff]
          intro z hz
          exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
        · simp only [hxy, ↓reduceIte]
          have hmem : x.1 ∈ D.erase y.1 := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hxy, x.2⟩
          rw [Finset.prod_eq_zero hmem (sub_self x.1), mul_zero]
      have hsum :
          ∑ y : D, (C (w y) * L y).eval x.1 =
          ∑ y : D, w y * (if x = y then 1 else 0) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Polynomial.eval_mul, Polynomial.eval_C, hL_eval y]
      rw [hsum]
      simp
    have hcoeff_zero : ∀ m < D.card - k, p.coeff (D.card - 1 - m) = 0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        have hp_le : p.natDegree ≤ D.card - 1 - m := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
          by_cases hjD : j < D.card
          · let m' := D.card - 1 - j
            have hm' : m' < m := by omega
            have hm'lt : m' < D.card - k := by omega
            have hjeq : D.card - 1 - m' = j := by omega
            rw [← hjeq]
            exact ih m' hm' hm'lt
          · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [Polynomial.mem_degreeLT] at hp_degLT
            by_cases hp0 : p = 0
            · rw [hp0]; simp; omega
            · have := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp_degLT
              omega
        let q : F[X] := X ^ m * p
        have hq_degLT : q ∈ Polynomial.degreeLT F D.card := by
          rw [Polynomial.mem_degreeLT]
          by_cases hq0 : q = 0
          · rw [hq0]; exact WithBot.bot_lt_coe D.card
          · rw [← Polynomial.natDegree_lt_iff_degree_lt hq0]
            have hle : q.natDegree ≤ m + p.natDegree := by
              simpa [q] using Polynomial.natDegree_mul_le (p := X ^ m) (q := p)
            omega
        have hq_coeff : q.coeff (D.card - 1) = p.coeff (D.card - 1 - m) := by
          have hmle : m ≤ D.card - 1 := by omega
          simpa [q] using (Polynomial.coeff_X_pow_mul' p m (D.card - 1)).trans (by simp [hmle])
        rw [← hq_coeff, lagrange_coeff_top hD1 hq_degLT]
        have hsum_eq :
            ∑ x : D, baryWeight D x * q.eval x.1 = syndrome D w m := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hp_eval x]
          ring
        rw [hsum_eq]
        exact hsyn m hm
    rw [mem_rsCode_iff hk]
    refine ⟨p, ?_, hp_eval⟩
    by_contra hnot
    push Not at hnot
    have hp0 : p ≠ 0 := by intro h; rw [h] at hnot; simp at hnot; omega
    have hltD : p.natDegree < D.card := by
      rw [Polynomial.mem_degreeLT] at hp_degLT
      exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp_degLT
    let m := D.card - 1 - p.natDegree
    have hm : m < D.card - k := by omega
    have hdeg_eq : D.card - 1 - m = p.natDegree := by omega
    have hlc := hcoeff_zero m hm
    rw [hdeg_eq] at hlc
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hlc

/-- Vandermonde full column rank: if `∑_{x ∈ E} μ x * x^i = 0` for all `i < m` with `|E| ≤ m`,
then `μ x = 0` for all `x ∈ E`. -/
lemma vandermonde_weighted_sum_zero {E : Finset F} {μ : F → F} {m : ℕ}
    (hEm : E.card ≤ m) (hzero : ∀ i < m, ∑ x ∈ E, μ x * x ^ i = 0) :
    ∀ x ∈ E, μ x = 0 := by
  let e : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let v : Fin E.card → F := fun j => (e j).1
  let V : Matrix (Fin E.card) (Fin E.card) F := (Matrix.vandermonde v).transpose
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    have hne : e j ≠ e i := fun h => ne_of_gt hj (e.injective h)
    exact sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)
  let u : Fin E.card → F := fun j => μ (v j)
  have hVu : V.mulVec u = 0 := by
    ext i
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply, u]
    have hsum :
        ∑ j : Fin E.card, v j ^ (i : ℕ) * μ (v j) = ∑ x ∈ E, μ x * x ^ (i : ℕ) := by
      rw [← Finset.sum_coe_sort E (fun x => μ x * x ^ (i : ℕ))]
      rw [← Equiv.sum_comp e (fun x : E => μ x.1 * x.1 ^ (i : ℕ))]
      refine Finset.sum_congr rfl fun j _ => by simp [v, mul_comm]
    rw [hsum]
    exact hzero i.1 (lt_of_lt_of_le i.2 hEm)
  have hu0 : u = 0 := by
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet
    have hinv := Matrix.nonsing_inv_mul V hunit
    calc u = (1 : Matrix (Fin E.card) (Fin E.card) F).mulVec u := by simp
      _ = (V⁻¹ * V).mulVec u := by rw [hinv]
      _ = V⁻¹.mulVec (V.mulVec u) := (Matrix.mulVec_mulVec u V⁻¹ V).symm
      _ = 0 := by rw [hVu, Matrix.mulVec_zero]
  intro x hx
  have := congr_fun hu0 (e.symm ⟨x, hx⟩)
  simpa [u, v] using this

/-- Vandermonde submodule recovery for degree-`ℓ` curves:
if `∑_{r=0}^ℓ α^r • P r ∈ C` for at least `ℓ + 1` distinct points `α ∈ G`, then `∀ r, P r ∈ C`. -/
lemma vandermonde_curve_mem_submodule {I : Type*} {C : Submodule F (I → F)}
    {ℓ : ℕ} {P : Fin (ℓ + 1) → (I → F)} {G : Finset F} (hG : ℓ + 1 ≤ G.card)
    (hmem : ∀ α ∈ G, (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • P r) ∈ C) :
    ∀ r : Fin (ℓ + 1), P r ∈ C := by
  rcases Finset.exists_subset_card_eq hG with ⟨S, hSG, hScard⟩
  let e : Fin (ℓ + 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  let v : Fin (ℓ + 1) → F := fun i => (e i).1
  let V : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F := Matrix.vandermonde v
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    have hne : e j ≠ e i := fun h => ne_of_gt hj (e.injective h)
    exact sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne)
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet)
  intro r
  have hPr : P r = ∑ i : Fin (ℓ + 1), (V⁻¹ r i) • (∑ s : Fin (ℓ + 1), v i ^ (s : ℕ) • P s) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin (ℓ + 1),
        (∑ i : Fin (ℓ + 1), V⁻¹ r i * (v i ^ (s : ℕ) * P s x)) =
        (if r = s then (1 : F) else 0) * P s x := by
      intro s
      have hmul : (V⁻¹ * V) r s = if r = s then (1 : F) else 0 := by
        rw [hinv, Matrix.one_apply]
      rw [← hmul, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [V, Matrix.vandermonde_apply, mul_assoc]
    simp_rw [hinner]
    simp
  rw [hPr]
  exact C.sum_mem fun i _ => C.smul_mem _ (hmem (v i) (hSG (e i).2))

end SyndromeAndVandermonde

section MatrixPolyHelpers

variable {F : Type*} [Field F]

/-- Determinant of an `r × r` polynomial matrix with entry degrees `≤ d` has degree `≤ r * d`. -/
lemma det_poly_natDegree_le {r d : ℕ} (M : Matrix (Fin r) (Fin r) F[X])
    (hdeg : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ r * d := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin r, M (σ i) i).natDegree ≤
      (∏ i : Fin r, M (σ i) i).natDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    calc ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin r, M (σ i) i : F[X]).natDegree
        ≤ ((Equiv.Perm.sign σ : ℤ) : F[X]).natDegree + (∏ i : Fin r, M (σ i) i).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (∏ i : Fin r, M (σ i) i).natDegree := by
          have : ((Equiv.Perm.sign σ : ℤ) : F[X]) = C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
          rw [this, Polynomial.natDegree_C, zero_add]
  refine le_trans hsign ?_
  calc (∏ i : Fin r, M (σ i) i).natDegree
      ≤ ∑ i : Fin r, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin r, d := Finset.sum_le_sum fun i _ => hdeg (σ i) i
    _ = r * d := by simp

/-- Evaluating the determinant of a polynomial matrix at `α` equals the determinant of the
evaluated matrix. -/
lemma det_eval_poly {r : ℕ} (M : Matrix (Fin r) (Fin r) F[X]) (α : F) :
    M.det.eval α = (M.map (Polynomial.eval α)).det := by
  simpa using RingHom.map_det (Polynomial.evalRingHom α) M

/-- A matrix `M : Matrix (Fin r) (Fin r) F` that is a sum of `< r` rank-1 matrices has
determinant `0`. -/
lemma det_eq_zero_of_sum_rank_one {r : ℕ} {E : Finset F} (hEr : E.card < r)
    (a b : F → Fin r → F) (M : Matrix (Fin r) (Fin r) F)
    (hM : ∀ i j, M i j = ∑ x ∈ E, a x i * b x j) :
    M.det = 0 := by
  let e : Fin E.card ≃ E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let A : Matrix (Fin r) (Fin E.card) F := fun i l => a (e l).1 i
  let B : Matrix (Fin E.card) (Fin r) F := fun l j => b (e l).1 j
  have hAB : M = A * B := by
    ext i j
    rw [hM i j, Matrix.mul_apply, ← Finset.sum_coe_sort E (fun x => a x i * b x j),
      ← Equiv.sum_comp e (fun x : E => a x.1 i * b x.1 j)]
  have hfin : Module.finrank F (Fin E.card → F) < Module.finrank F (Fin r → F) := by
    simpa [Module.finrank_fin_fun] using hEr
  have hker : ∃ v : Fin r → F, v ≠ 0 ∧ B.mulVec v = 0 := by
    have hnotinj : ¬ Function.Injective (Matrix.mulVecLin B) := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨v, hv0, hvne⟩
    exact ⟨v, hvne, hv0⟩
  rcases hker with ⟨v, hvne, hBv⟩
  have hMv : M.mulVec v = 0 := by
    rw [hAB, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
  by_contra hdet
  have hinv := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin r) (Fin r) F).mulVec v := by simp
      _ = (M⁻¹ * M).mulVec v := by rw [hinv]
      _ = M⁻¹.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  exact hvne hv0

/-- Cramer kernel vector for an `r × (r + 1)` polynomial matrix `A`:
`c j = (-1)^j * det(A with column j deleted)` satisfies `A * c = 0`. -/
noncomputable def cramerVec {r : ℕ} (A : Matrix (Fin r) (Fin (r + 1)) F[X]) :
    Fin (r + 1) → F[X] :=
  fun j => (-1 : F[X]) ^ (j : ℕ) * (A.submatrix id (Fin.succAbove j)).det

lemma cramerVec_mulVec_zero {r : ℕ} (A : Matrix (Fin r) (Fin (r + 1)) F[X]) :
    ∀ i : Fin r, ∑ j : Fin (r + 1), A i j * cramerVec A j = 0 := by
  intro i
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) F[X] :=
    Matrix.of (Fin.cons (α := fun _ => Fin (r + 1) → F[X]) (A i) (fun a => A a))
  have hB_row0 : B 0 = A i := by
    ext j; simp [B]
  have hB_rowS : ∀ a : Fin r, B a.succ = A a := by
    intro a; ext j; simp [B]
  have hBdet : B.det = 0 :=
    Matrix.det_zero_of_row_eq (i := (0 : Fin (r + 1))) (j := i.succ)
      (Fin.succ_ne_zero i).symm (by rw [hB_row0, hB_rowS i])
  rw [Matrix.det_succ_row_zero] at hBdet
  rw [← hBdet]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : B.submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.submatrix_apply, id_eq]
    exact congr_fun (hB_rowS a) (j.succAbove b)
  have hB0 : B 0 j = A i j := congr_fun hB_row0 j
  rw [hsub, hB0]
  unfold cramerVec
  ring

lemma cramerVec_natDegree_le {r d : ℕ} (A : Matrix (Fin r) (Fin (r + 1)) F[X])
    (hdeg : ∀ i j, (A i j).natDegree ≤ d) (j : Fin (r + 1)) :
    (cramerVec A j).natDegree ≤ r * d := by
  unfold cramerVec
  have h1 : ((-1 : F[X]) ^ (j : ℕ)).natDegree = 0 := by
    have : (-1 : F[X]) ^ (j : ℕ) = C ((-1 : F) ^ (j : ℕ)) := by simp
    rw [this, Polynomial.natDegree_C]
  calc ((-1 : F[X]) ^ (j : ℕ) * (A.submatrix id (Fin.succAbove j)).det).natDegree
      ≤ ((-1 : F[X]) ^ (j : ℕ)).natDegree + ((A.submatrix id (Fin.succAbove j)).det).natDegree :=
        Polynomial.natDegree_mul_le
    _ = ((A.submatrix id (Fin.succAbove j)).det).natDegree := by rw [h1, zero_add]
    _ ≤ r * d := det_poly_natDegree_le _ (fun a b => hdeg a (j.succAbove b))

/-- If an `m × r` matrix `M₀` over a field `K` has trivial right kernel (`M₀.mulVec v = 0 → v = 0`),
then there exist `r` rows `rows : Fin r → Fin m` such that `M₀.submatrix rows id` has nonzero
determinant. -/
lemma exists_invertible_row_submatrix {K : Type*} [Field K] {m r : ℕ}
    (M₀ : Matrix (Fin m) (Fin r) K)
    (hker : ∀ v : Fin r → K, M₀.mulVec v = 0 → v = 0) :
    ∃ rows : Fin r → Fin m, (M₀.submatrix rows id).det ≠ 0 := by
  have hspan : Submodule.span K (Set.range M₀) = ⊤ := by
    have hinj : Function.Injective (Matrix.mulVecLin M₀) := by
      rw [injective_iff_map_eq_zero]
      exact hker
    have hrange : LinearMap.range (Matrix.mulVecLin M₀.transpose) = Submodule.span K (Set.range M₀) := by
      refine le_antisymm ?_ ?_
      · rintro v ⟨w, rfl⟩
        have hv : Matrix.mulVecLin M₀.transpose w = ∑ i : Fin m, w i • M₀ i := by
          ext j
          simp [Matrix.vecMul, dotProduct, mul_comm]
        rw [hv]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · refine Submodule.span_le.mpr ?_
        rintro v ⟨i, rfl⟩
        refine ⟨Pi.single i (1 : K), ?_⟩
        ext j
        simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    have hrank_eq : Module.finrank K (Submodule.span K (Set.range M₀)) = r := by
      rw [← hrange]
      have hr1 : Module.finrank K (LinearMap.range (Matrix.mulVecLin M₀.transpose)) =
          Module.finrank K (LinearMap.range (Matrix.mulVecLin M₀)) := by
        simpa [Matrix.rank] using Matrix.rank_transpose M₀
      rw [hr1, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    exact Submodule.eq_top_of_finrank_eq (hrank_eq.trans (Module.finrank_fin_fun K).symm)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M₀)
  rw [hspan] at hs_span
  let _ : Fintype s := Set.Finite.fintype ((Set.finite_range M₀).subset hs_sub)
  let b := Module.Basis.mk hs_li (le_of_eq (by simpa using hs_span.symm))
  have hscard : Fintype.card s = r := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hscard).symm
  let rows : Fin r → Fin m := fun i => Classical.choose (hs_sub (e i).2)
  have hrows : ∀ i : Fin r, M₀ (rows i) = (e i).1 := fun i =>
    Classical.choose_spec (hs_sub (e i).2)
  refine ⟨rows, ?_⟩
  have hli : LinearIndependent K (fun i : Fin r => (M₀.submatrix rows id) i) := by
    have hfun : (fun i : Fin r => (M₀.submatrix rows id) i) = fun i => b (e i) := by
      ext i j
      simp [Matrix.submatrix_apply, hrows i, b]
    rw [hfun]
    exact b.linearIndependent.comp e e.injective
  by_contra hdet
  have hker_t : ∃ u : Fin r → K, u ≠ 0 ∧ (M₀.submatrix rows id).transpose.mulVec u = 0 := by
    have hdet_t : (M₀.submatrix rows id).transpose.det = 0 := by
      rw [Matrix.det_transpose]; exact hdet
    have hnotinj : ¬ Function.Injective (Matrix.mulVecLin (M₀.submatrix rows id).transpose) := by
      intro hinj
      have hsurj := LinearMap.surjective_of_injective hinj
      let eqv := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
      let N : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix' eqv.symm.toLinearMap
      have hNM : N * (M₀.submatrix rows id).transpose = 1 := by
        apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro v
        rw [Matrix.toLin'_one, LinearMap.id_apply, Matrix.toLin'_mul, LinearMap.comp_apply]
        have hN : Matrix.toLin' N = eqv.symm.toLinearMap := Matrix.toLin'_toMatrix' _
        rw [hN]
        exact eqv.symm_apply_apply v
      have hdet1 : N.det * (M₀.submatrix rows id).transpose.det = 1 := by
        rw [← Matrix.det_mul, hNM, Matrix.det_one]
      rw [hdet_t, mul_zero] at hdet1
      exact zero_ne_one hdet1
    rw [injective_iff_map_eq_zero] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨u, hu0, hune⟩
    exact ⟨u, hune, hu0⟩
  rcases hker_t with ⟨u, hune, hu0⟩
  have hlincomb : ∑ i : Fin r, u i • (M₀.submatrix rows id) i = 0 := by
    ext j
    have := congr_fun hu0 j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hu_all : ∀ i : Fin r, u i = 0 := fun i =>
    (Fintype.linearIndependent_iff.mp hli u hlincomb) i
  exact hune (funext hu_all)

/-- Product of distinct linear factors `∏ a ∈ S, (X - C a)` divides `p` iff `p` vanishes on `S`. -/
lemma prod_X_sub_C_dvd_iff {S : Finset F} {p : F[X]} :
    (∏ a ∈ S, (X - C a)) ∣ p ↔ ∀ a ∈ S, p.eval a = 0 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    constructor
    · intro hdvd b hb
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact Polynomial.dvd_iff_isRoot.mp (dvd_trans (dvd_mul_right _ _) hdvd)
      · exact ih.mp (dvd_trans (dvd_mul_left _ _) hdvd) b hbs
    · intro hzero
      have h1 : (X - C a) ∣ p := Polynomial.dvd_iff_isRoot.mpr (hzero a (Finset.mem_insert_self a s))
      have h2 : (∏ b ∈ s, (X - C b)) ∣ p :=
        ih.mpr fun b hb => hzero b (Finset.mem_insert_of_mem hb)
      have hcop : IsCoprime (X - C a) (∏ b ∈ s, (X - C b)) := by
        refine IsCoprime.prod_right fun b hb => ?_
        have hne : a ≠ b := fun h => ha (h ▸ hb)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hcop.mul_dvd h1 h2

end MatrixPolyHelpers

section UnivariateMain

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Convolution identity linking multiplication by the shifted Hankel matrix `HT` to
multiplication by the original Hankel matrix `H` with `PS_K * Q`. -/
private lemma hankel_convolve_eq {S : ℕ → F[X]} {P_S : F[X]} {s r₁ r₀ rows : ℕ}
    (hsr : s + r₁ = r₀) (hPS_deg : P_S.natDegree = s)
    (Q : (RatFunc F)[X]) (hQdeg : Q.natDegree ≤ r₁) (i : Fin rows) :
    let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
    let ιK : F →+* RatFunc F := φ.comp C
    let PS_K : (RatFunc F)[X] := P_S.map ιK
    let T : ℕ → F[X] := fun t => ∑ l : Fin (s + 1), C (P_S.coeff l.1) * S (t + l.1)
    (∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * Q.coeff j.1) =
    ∑ m : Fin (r₀ + 1), φ (S (i.1 + m.1)) * (PS_K * Q).coeff m.1 := by
  intro φ ιK PS_K T
  have hιK_inj : Function.Injective ιK := (RatFunc.algebraMap_injective F).comp Polynomial.C_injective
  have hPS_K_deg : PS_K.natDegree = s := by
    rw [Polynomial.natDegree_map_eq_of_injective hιK_inj, hPS_deg]
  have hLHS :
      (∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * Q.coeff j.1) =
      ∑ j : Fin (r₁ + 1), ∑ l : Fin (s + 1),
        (PS_K.coeff l.1 * Q.coeff j.1) * φ (S (i.1 + j.1 + l.1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T, map_sum, map_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc : PS_K.coeff l.1 = φ (C (P_S.coeff l.1)) := by simp [PS_K, ιK]
    rw [hc]; ring
  rw [hLHS]
  have hRHS :
      (∑ m : Fin (r₀ + 1), φ (S (i.1 + m.1)) * (PS_K * Q).coeff m.1) =
      ∑ m : Fin (r₀ + 1), ∑ x ∈ Finset.antidiagonal m.1,
        (PS_K.coeff x.1 * Q.coeff x.2) * φ (S (i.1 + m.1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hRHS]
  rw [Finset.sum_comm, ← Finset.sum_product']
  have hRHS_filter :
      (∑ m : Fin (r₀ + 1), ∑ x ∈ Finset.antidiagonal m.1,
        (PS_K.coeff x.1 * Q.coeff x.2) * φ (S (i.1 + m.1))) =
      ∑ m : Fin (r₀ + 1), ∑ x ∈ (Finset.antidiagonal m.1).filter (fun x : ℕ × ℕ => x.1 ≤ s ∧ x.2 ≤ r₁),
        (PS_K.coeff x.1 * Q.coeff x.2) * φ (S (i.1 + m.1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_subset (Finset.filter_subset (fun x : ℕ × ℕ => x.1 ≤ s ∧ x.2 ≤ r₁) (Finset.antidiagonal m.1))]
    intro x hx hxnot
    simp only [Finset.mem_filter, not_and_or, not_le] at hxnot
    rcases hxnot with hnot | ha | hb
    · exact absurd hx hnot
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : PS_K.natDegree < x.1)]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < x.2)]; simp
  rw [hRHS_filter]
  have hsigma :
      (∑ m : Fin (r₀ + 1), ∑ x ∈ (Finset.antidiagonal m.1).filter (fun x : ℕ × ℕ => x.1 ≤ s ∧ x.2 ≤ r₁),
        (PS_K.coeff x.1 * Q.coeff x.2) * φ (S (i.1 + m.1))) =
      ∑ y ∈ (Finset.univ : Finset (Fin (r₀ + 1))).sigma
          (fun m => (Finset.antidiagonal m.1).filter (fun x : ℕ × ℕ => x.1 ≤ s ∧ x.2 ≤ r₁)),
        (PS_K.coeff y.2.1 * Q.coeff y.2.2) * φ (S (i.1 + y.1.1)) :=
    (Finset.sum_sigma (Finset.univ : Finset (Fin (r₀ + 1)))
      (fun m => (Finset.antidiagonal m.1).filter (fun x : ℕ × ℕ => x.1 ≤ s ∧ x.2 ≤ r₁))
      (fun y => (PS_K.coeff y.2.1 * Q.coeff y.2.2) * φ (S (i.1 + y.1.1)))).symm
  rw [hsigma]
  refine Finset.sum_bij
    (fun (p : Fin (s + 1) × Fin (r₁ + 1)) _ =>
      ⟨⟨p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; omega⟩, (p.1.1, p.2.1)⟩)
    ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_antidiagonal,
      true_and]
    exact ⟨Nat.lt_succ_iff.mp p.1.2, Nat.lt_succ_iff.mp p.2.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2)
  · rintro ⟨m, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_antidiagonal,
      true_and] at h
    refine ⟨(⟨a, Nat.lt_succ_of_le h.2.1⟩, ⟨b, Nat.lt_succ_of_le h.2.2⟩), Finset.mem_univ _, ?_⟩
    refine Sigma.ext (Fin.ext h.1) ?_
    simp
  · intro p _
    have : i.1 + p.2.1 + p.1.1 = i.1 + (p.1.1 + p.2.1) := by omega
    rw [this]

omit [Fintype F] in
/-- Double-count contradiction step for `r₁ ≥ 1`: if `HT` has `r₁` independent leading columns
and `E_tilde` has no roots in `D \ S₀`, then `G.card ≤ ℓ * D.card`. -/
private lemma hankel_r1_pos_bound
    (D : Finset F) {k e ℓ r₀ s r₁ : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (he : 2 * e ≤ D.card - k)
    (hr₀_le_e : r₀ ≤ e) (hsr : s + r₁ = r₀) (hr₁_pos : 1 ≤ r₁)
    (G : Finset F) (S₀ : Finset D) (hs_card : S₀.card = s)
    (P_S : F[X]) (hPS_eval_zero : ∀ x : D, P_S.eval x.1 = 0 ↔ x ∈ S₀)
    (w_of : (α : F) → α ∈ G → (D → F))
    (E_of : (α : F) → α ∈ G → Finset D)
    (hE_mem : ∀ α hα x, x ∈ E_of α hα → w_of α hα x ≠ 0)
    (hE_card : ∀ α hα, (E_of α hα).card ≤ e)
    (T : ℕ → F[X]) (hT_deg : ∀ i, (T i).natDegree ≤ ℓ)
    (hT_eval_err : ∀ i, i + s < D.card - k → ∀ α hα,
      (T i).eval α =
      ∑ x ∈ E_of α hα \ S₀, baryWeight D x * P_S.eval x.1 * w_of α hα x * (x.1 : F) ^ i)
    (E_tilde : (RatFunc F)[X]) (hE_tilde_ne : E_tilde ≠ 0) (hE_tilde_deg : E_tilde.natDegree ≤ r₁)
    (hE_tilde_no_root : ∀ x : D, x ∉ S₀ →
      E_tilde.eval ((algebraMap F[X] (RatFunc F)).comp C x.1) ≠ 0)
    (hE_tilde_ker : ∀ i : Fin (D.card - k - e),
      ∑ j : Fin (r₁ + 1), algebraMap F[X] (RatFunc F) (T (i.1 + j.1)) * E_tilde.coeff j.1 = 0)
    (hHT₀_ker : ∀ u : Fin r₁ → RatFunc F,
      ((Matrix.of fun (i : Fin (D.card - k - e)) (j : Fin r₁) =>
        algebraMap F[X] (RatFunc F) (T (i.1 + j.1))).mulVec u = 0) → u = 0) :
    G.card ≤ ℓ * D.card := by
  set n := D.card
  let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  have hφ_inj : Function.Injective φ := RatFunc.algebraMap_injective F
  let ιK : F →+* RatFunc F := φ.comp C
  have he_le_rows : e ≤ n - k - e := by omega
  let HT : Matrix (Fin (n - k - e)) (Fin (r₁ + 1)) F[X] := Matrix.of fun i j => T (i.1 + j.1)
  let HT₀ : Matrix (Fin (n - k - e)) (Fin r₁) (RatFunc F) :=
    Matrix.of fun i j => φ (T (i.1 + j.1))
  rcases exists_invertible_row_submatrix HT₀ hHT₀_ker with ⟨rows, hrows_det⟩
  let A : Matrix (Fin r₁) (Fin (r₁ + 1)) F[X] := HT.submatrix rows id
  let c : Fin (r₁ + 1) → F[X] := cramerVec A
  have hc_deg : ∀ j : Fin (r₁ + 1), (c j).natDegree ≤ r₁ * ℓ :=
    cramerVec_natDegree_le A (fun i j => hT_deg _)
  have hc_last_ne : c (Fin.last r₁) ≠ 0 := by
    intro h0
    apply hrows_det
    have hdet0 : (A.submatrix id (Fin.succAbove (Fin.last r₁))).det = 0 := by
      have : (-1 : F[X]) ^ r₁ * (A.submatrix id (Fin.succAbove (Fin.last r₁))).det = 0 := by
        simpa [c, cramerVec] using h0
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hmap : HT₀.submatrix rows id = (A.submatrix id (Fin.succAbove (Fin.last r₁))).map φ := by
      refine Matrix.ext fun a b => ?_
      simp [HT₀, A, HT, Fin.succAbove_last]
    have hmd := (RingHom.map_det φ (A.submatrix id (Fin.succAbove (Fin.last r₁)))).symm
    simp only [RingHom.mapMatrix_apply] at hmd
    rw [hmap, hmd, hdet0, map_zero]
  have hker_A_unique : ∀ w : Fin (r₁ + 1) → RatFunc F,
      (A.map φ).mulVec w = 0 → w (Fin.last r₁) = 0 → w = 0 := by
    intro w hw hlast
    let w₀ : Fin r₁ → RatFunc F := fun j => w j.castSucc
    have hmul0 : (HT₀.submatrix rows id).mulVec w₀ = 0 := by
      ext i
      have hi := congr_fun hw i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
      rw [Fin.sum_univ_castSucc] at hi
      simp only [hlast, mul_zero, add_zero] at hi
      simpa [HT₀, A, HT, w₀, Matrix.mulVec, dotProduct] using hi
    have hw₀ : w₀ = 0 := by
      have hinv := Matrix.nonsing_inv_mul (HT₀.submatrix rows id) (isUnit_iff_ne_zero.mpr hrows_det)
      calc w₀ = (1 : Matrix (Fin r₁) (Fin r₁) (RatFunc F)).mulVec w₀ := by simp
        _ = ((HT₀.submatrix rows id)⁻¹ * (HT₀.submatrix rows id)).mulVec w₀ := by rw [hinv]
        _ = (HT₀.submatrix rows id)⁻¹.mulVec ((HT₀.submatrix rows id).mulVec w₀) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    ext j
    refine Fin.lastCases ?_ ?_ j
    · exact hlast
    · intro k; exact congr_fun hw₀ k
  have hE_tilde_last : E_tilde.coeff r₁ ≠ 0 := by
    intro hlast
    let w : Fin (r₁ + 1) → RatFunc F := fun j => E_tilde.coeff j.1
    have hw : (A.map φ).mulVec w = 0 := by
      ext i
      simpa [A, HT, w, Matrix.mulVec, dotProduct] using hE_tilde_ker (rows i)
    have hw0 := hker_A_unique w hw hlast
    apply hE_tilde_ne
    ext m
    by_cases hm : m ≤ r₁
    · exact congr_fun hw0 ⟨m, Nat.lt_succ_of_le hm⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let lam_K : RatFunc F := φ (c (Fin.last r₁)) / E_tilde.coeff r₁
  have hlam_ne : lam_K ≠ 0 :=
    div_ne_zero (fun h => hc_last_ne (hφ_inj (h.trans (map_zero φ).symm))) hE_tilde_last
  have hc_eq_Etilde : ∀ j : Fin (r₁ + 1), φ (c j) = lam_K * E_tilde.coeff j.1 := by
    let w : Fin (r₁ + 1) → RatFunc F := fun j => φ (c j) - lam_K * E_tilde.coeff j.1
    have hw : (A.map φ).mulVec w = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, w, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      have h1 : ∑ j : Fin (r₁ + 1), (A.map φ) i j * φ (c j) = 0 := by
        have hpoly := cramerVec_mulVec_zero A i
        have := congr_arg φ hpoly
        simpa [c, map_sum, map_mul] using this
      have h2 : ∑ j : Fin (r₁ + 1), (A.map φ) i j * (lam_K * E_tilde.coeff j.1) = 0 := by
        have heq :
            (∑ j : Fin (r₁ + 1), (A.map φ) i j * (lam_K * E_tilde.coeff j.1)) =
            lam_K * ∑ j : Fin (r₁ + 1), φ (T ((rows i).1 + j.1)) * E_tilde.coeff j.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [A, HT]; ring
        rw [heq, hE_tilde_ker (rows i), mul_zero]
      rw [h1, h2, sub_self]
    have hlast : w (Fin.last r₁) = 0 := by
      simp [w, lam_K, div_mul_cancel₀ _ hE_tilde_last]
    have hw0 := hker_A_unique w hw hlast
    intro j
    exact sub_eq_zero.mp (congr_fun hw0 j)
  have hc_ker_HT : ∀ i : Fin (n - k - e), ∑ j : Fin (r₁ + 1), HT i j * c j = 0 := by
    intro i
    apply hφ_inj
    rw [map_sum, map_zero]
    have h1 : ∑ j : Fin (r₁ + 1), φ (HT i j * c j) =
        lam_K * ∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * E_tilde.coeff j.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_mul, hc_eq_Etilde j]; simp [HT]; ring
    rw [h1, hE_tilde_ker i, mul_zero]
  -- Factor out `g := Finset.univ.gcd c`
  let g : F[X] := Finset.univ.gcd c
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hdvd : g ∣ c (Fin.last r₁) := Finset.gcd_dvd (Finset.mem_univ _)
    rw [hg0, zero_dvd_iff] at hdvd
    exact hc_last_ne hdvd
  let c' : Fin (r₁ + 1) → F[X] := fun j =>
    Classical.choose (Finset.gcd_dvd (Finset.mem_univ j) (f := c))
  have hc_factor : ∀ j : Fin (r₁ + 1), c j = g * c' j := fun j =>
    Classical.choose_spec (Finset.gcd_dvd (Finset.mem_univ j) (f := c))
  have hc'_ker_HT : ∀ i : Fin (n - k - e), ∑ j : Fin (r₁ + 1), HT i j * c' j = 0 := by
    intro i
    have hmul : g * ∑ j : Fin (r₁ + 1), HT i j * c' j = 0 := by
      rw [Finset.mul_sum]
      have : ∑ j : Fin (r₁ + 1), g * (HT i j * c' j) = ∑ j : Fin (r₁ + 1), HT i j * c j :=
        Finset.sum_congr rfl fun j _ => by rw [hc_factor j]; ring
      rw [this]
      exact hc_ker_HT i
    exact (mul_eq_zero.mp hmul).resolve_left hg_ne
  -- Degree drop from `G_low := {α ∈ G | |E_α \ S₀| < r₁}`
  let G_low : Finset F := G.filter (fun α => ∃ hα : α ∈ G, (E_of α hα \ S₀).card < r₁)
  have hGlow_dvd_g : (∏ α ∈ G_low, (X - C α)) ∣ g := by
    refine Finset.dvd_gcd fun j _ => ?_
    rw [prod_X_sub_C_dvd_iff]
    intro α hα_low
    rcases (Finset.mem_filter.mp hα_low).2 with ⟨hα, hcard_lt⟩
    simp only [c, cramerVec, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one]
    suffices hdet0 : ((A.submatrix id (Fin.succAbove j)).det).eval α = 0 by
      rw [hdet0, mul_zero]
    rw [det_eval_poly]
    let Erem : Finset D := E_of α hα \ S₀
    let Eimg : Finset F := Erem.image Subtype.val
    have hEimg_lt : Eimg.card < r₁ := lt_of_le_of_lt Finset.card_image_le hcard_lt
    let a_fn : F → Fin r₁ → F := fun x a =>
      if hx : x ∈ D then baryWeight D ⟨x, hx⟩ * P_S.eval x * w_of α hα ⟨x, hx⟩ * x ^ (rows a).1 else 0
    let b_fn : F → Fin r₁ → F := fun x b => x ^ (j.succAbove b).1
    refine det_eq_zero_of_sum_rank_one hEimg_lt a_fn b_fn _ fun a b => ?_
    simp only [Matrix.map_apply, Matrix.submatrix_apply, A, HT, Matrix.of_apply, id_eq]
    have hidx : (rows a).1 + (j.succAbove b).1 + s < n - k := by
      have h1 := (rows a).2
      have h2 := (j.succAbove b).2
      omega
    rw [hT_eval_err _ hidx α hα]
    rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [a_fn, b_fn, x.2, ↓reduceDIte, pow_add]
    ring
  have hGlow_le_g : G_low.card ≤ g.natDegree := by
    have hprod_deg : (∏ α ∈ G_low, (X - C α)).natDegree = G_low.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)]
      simp
    rw [← hprod_deg]
    exact Polynomial.natDegree_le_of_dvd hGlow_dvd_g hg_ne
  have hc'_deg : ∀ j : Fin (r₁ + 1), (c' j).natDegree ≤ r₁ * ℓ - G_low.card := by
    intro j
    by_cases h0 : c' j = 0
    · simp [h0]
    · have hmul := Polynomial.natDegree_mul hg_ne h0
      rw [← hc_factor j] at hmul
      have hle := hc_deg j
      omega
  let E_star : D → F[X] := fun x => ∑ j : Fin (r₁ + 1), c' j * C ((x.1 : F) ^ (j : ℕ))
  have hE_star_deg : ∀ x : D, (E_star x).natDegree ≤ r₁ * ℓ - G_low.card := by
    intro x
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    calc (c' j * C ((x.1 : F) ^ (j : ℕ))).natDegree
        ≤ (c' j).natDegree + (C ((x.1 : F) ^ (j : ℕ))).natDegree := Polynomial.natDegree_mul_le
      _ = (c' j).natDegree := by simp
      _ ≤ r₁ * ℓ - G_low.card := hc'_deg j
  have hE_star_ne : ∀ x : D, x ∉ S₀ → E_star x ≠ 0 := by
    intro x hx h0
    have hφ0 : φ (g * E_star x) = 0 := by rw [h0, mul_zero, map_zero]
    have heq : φ (g * E_star x) = lam_K * E_tilde.eval (ιK x.1) := by
      have h1 : g * E_star x = ∑ j : Fin (r₁ + 1), c j * C ((x.1 : F) ^ (j : ℕ)) := by
        simp only [E_star, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hc_factor j, mul_assoc]
      rw [h1, map_sum]
      have h2 : E_tilde.eval (ιK x.1) = ∑ j : Fin (r₁ + 1), E_tilde.coeff j.1 * (ιK x.1) ^ j.1 := by
        rw [Polynomial.eval_eq_sum_range' (n := r₁ + 1) (by omega)]
        exact (Fin.sum_univ_eq_sum_range (fun j => E_tilde.coeff j * (ιK x.1) ^ j) (r₁ + 1)).symm
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hc_eq_Etilde j]
      have hpow : φ (C ((x.1 : F) ^ j.1)) = (ιK x.1) ^ j.1 := by simp [ιK, map_pow]
      rw [hpow]; ring
    rw [heq] at hφ0
    exact hE_tilde_no_root x hx ((mul_eq_zero.mp hφ0).resolve_left hlam_ne)
  let G_hi : Finset F := G \ G_low
  let D' : Finset D := Finset.univ \ S₀
  have hhi_roots : ∀ α ∈ G_hi,
      r₁ ≤ (D'.filter (fun x : D => (E_star x).eval α = 0)).card := by
    intro α hα_hi
    have hα : α ∈ G := (Finset.mem_sdiff.mp hα_hi).1
    have hnotlow : α ∉ G_low := (Finset.mem_sdiff.mp hα_hi).2
    have hErem_ge : r₁ ≤ (E_of α hα \ S₀).card := by
      by_contra hlt
      push Not at hlt
      exact hnotlow (Finset.mem_filter.mpr ⟨hα, ⟨hα, hlt⟩⟩)
    let Erem : Finset D := E_of α hα \ S₀
    have hvan : ∀ i < n - k - e,
        ∑ x ∈ Erem.image Subtype.val,
          (if hx : x ∈ D then
            baryWeight D ⟨x, hx⟩ * P_S.eval x * w_of α hα ⟨x, hx⟩ * (E_star ⟨x, hx⟩).eval α
          else 0) * x ^ i = 0 := by
      intro i hi
      have hker_eval := congr_arg (Polynomial.eval α) (hc'_ker_HT ⟨i, hi⟩)
      rw [eval_sum_poly, Polynomial.eval_zero] at hker_eval
      have hsub : ∀ j : Fin (r₁ + 1),
          (HT ⟨i, hi⟩ j * c' j).eval α =
          ∑ x ∈ Erem, baryWeight D x * P_S.eval x.1 * w_of α hα x *
            ((c' j).eval α * (x.1 : F) ^ j.1) * (x.1 : F) ^ i := by
        intro j
        rw [Polynomial.eval_mul]
        have hidx : i + j.1 + s < n - k := by have := j.2; omega
        simp only [HT, Matrix.of_apply]
        rw [hT_eval_err (i + j.1) hidx α hα, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_add]; ring
      simp_rw [hsub] at hker_eval
      rw [Finset.sum_comm] at hker_eval
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
      rw [← hker_eval]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [x.2, ↓reduceDIte, E_star]
      rw [eval_sum_poly]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Finset.mul_sum, Finset.sum_mul]
    have hcard_le : (Erem.image Subtype.val).card ≤ n - k - e :=
      le_trans Finset.card_image_le
        (le_trans (Finset.card_le_card Finset.sdiff_subset)
          (le_trans (hE_card α hα) he_le_rows))
    have hall0 := vandermonde_weighted_sum_zero hcard_le hvan
    have hsub_roots : Erem ⊆ D'.filter (fun x : D => (E_star x).eval α = 0) := by
      intro x hx
      have hxE : x ∈ E_of α hα := (Finset.mem_sdiff.mp hx).1
      have hxnotS : x ∉ S₀ := (Finset.mem_sdiff.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnotS⟩, ?_⟩
      have hμ := hall0 x.1 (Finset.mem_image_of_mem _ hx)
      simp only [x.2, ↓reduceDIte] at hμ
      have hPSne : P_S.eval x.1 ≠ 0 := mt (hPS_eval_zero x).mp hxnotS
      have hwx : w_of α hα x ≠ 0 := hE_mem α hα x hxE
      have hprod_ne : baryWeight D x * P_S.eval x.1 * w_of α hα x ≠ 0 :=
        mul_ne_zero (mul_ne_zero (baryWeight_ne_zero D x) hPSne) hwx
      exact (mul_eq_zero.mp hμ).resolve_left hprod_ne
    exact le_trans hErem_ge (Finset.card_le_card hsub_roots)
  -- Double count
  have hdouble :
      ∑ α ∈ G_hi, (D'.filter (fun x : D => (E_star x).eval α = 0)).card =
      ∑ x ∈ D', (G_hi.filter (fun α : F => (E_star x).eval α = 0)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hLHS : r₁ * G_hi.card ≤
      ∑ α ∈ G_hi, (D'.filter (fun x : D => (E_star x).eval α = 0)).card := by
    calc r₁ * G_hi.card = ∑ _α ∈ G_hi, r₁ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ α ∈ G_hi, (D'.filter (fun x : D => (E_star x).eval α = 0)).card :=
          Finset.sum_le_sum hhi_roots
  have hRHS :
      ∑ x ∈ D', (G_hi.filter (fun α : F => (E_star x).eval α = 0)).card ≤
      D'.card * (r₁ * ℓ - G_low.card) := by
    calc ∑ x ∈ D', (G_hi.filter (fun α : F => (E_star x).eval α = 0)).card
        ≤ ∑ _x ∈ D', (r₁ * ℓ - G_low.card) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxnotS : x ∉ S₀ := (Finset.mem_sdiff.mp hx).2
            have hne := hE_star_ne x hxnotS
            have hsub : G_hi.filter (fun α : F => (E_star x).eval α = 0) ⊆ (E_star x).roots.toFinset := by
              intro α hα
              rw [Finset.mem_filter] at hα
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
              exact hα.2
            calc (G_hi.filter (fun α : F => (E_star x).eval α = 0)).card
                ≤ (E_star x).roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ (E_star x).roots.card := Multiset.toFinset_card_le _
              _ ≤ (E_star x).natDegree := Polynomial.card_roots' _
              _ ≤ r₁ * ℓ - G_low.card := hE_star_deg x
      _ = D'.card * (r₁ * ℓ - G_low.card) := by rw [Finset.sum_const, smul_eq_mul]
  have hD'_card : D'.card = n - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, Fintype.card_coe, hs_card]
  have hGhi_card : G_hi.card = G.card - G_low.card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ G)
  have hGlow_le_G : G_low.card ≤ G.card := Finset.card_le_card (Finset.filter_subset _ G)
  have hGlow_le_r1l : G_low.card ≤ r₁ * ℓ := by
    have hgdvd : g ∣ c (Fin.last r₁) := Finset.gcd_dvd (Finset.mem_univ _)
    have hgle : g.natDegree ≤ (c (Fin.last r₁)).natDegree :=
      Polynomial.natDegree_le_of_dvd hgdvd hc_last_ne
    exact le_trans hGlow_le_g (le_trans hgle (hc_deg (Fin.last r₁)))
  have h_ineq : r₁ * (G.card - G_low.card) ≤ (n - s) * (r₁ * ℓ - G_low.card) := by
    rw [← hGhi_card, ← hD'_card]
    exact le_trans hLHS (hdouble.symm ▸ hRHS)
  have h_int : (r₁ : ℤ) * (G.card : ℤ) ≤ (r₁ : ℤ) * ((ℓ * n : ℕ) : ℤ) := by
    have hs_le_n : s ≤ n := by omega
    have h1 : (r₁ : ℤ) * ((G.card : ℤ) - (G_low.card : ℤ)) ≤
        ((n : ℤ) - (s : ℤ)) * ((r₁ : ℤ) * (ℓ : ℤ) - (G_low.card : ℤ)) := by
      have hcast := Nat.cast_le (α := ℤ).mpr h_ineq
      simp only [Nat.cast_mul, Nat.cast_sub hGlow_le_G, Nat.cast_sub hs_le_n,
        Nat.cast_sub hGlow_le_r1l] at hcast
      exact hcast
    have h2 : (0 : ℤ) ≤ ((n : ℤ) - (s : ℤ) - (r₁ : ℤ)) * (G_low.card : ℤ) := by
      have : (0 : ℤ) ≤ (n : ℤ) - (s : ℤ) - (r₁ : ℤ) := by omega
      exact mul_nonneg this (Nat.cast_nonneg _)
    have h3 : (0 : ℤ) ≤ (s : ℤ) * ((r₁ : ℤ) * (ℓ : ℤ)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    push_cast
    nlinarith
  have hr₁_z : (0 : ℤ) < (r₁ : ℤ) := by omega
  have hmul : (G.card : ℤ) ≤ ((ℓ * n : ℕ) : ℤ) := le_of_mul_le_mul_left h_int hr₁_z
  exact_mod_cast hmul

omit [Fintype F] in
/-- Step 1 of Hankel proof: if `G.card > ℓ * D.card`, then the `(n - k - e) × (e + 1)` Hankel
matrix over `RatFunc F` has a nonzero right kernel vector. -/
private lemma hankel_exists_ker_e
    (D : Finset F) {k e ℓ : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (h2e : 2 * e ≤ D.card - k)
    (G : Finset F) (hGn : ℓ * D.card < G.card)
    (w_of : (α : F) → α ∈ G → (D → F))
    (E_of : (α : F) → α ∈ G → Finset D)
    (hE_card : ∀ α hα, (E_of α hα).card ≤ e)
    (S : ℕ → F[X]) (hS_deg : ∀ m, (S m).natDegree ≤ ℓ)
    (hS_eval_err : ∀ m, m < D.card - k → ∀ α hα,
      (S m).eval α = ∑ x ∈ E_of α hα, baryWeight D x * (x.1 : F) ^ m * w_of α hα x) :
    ∃ v : Fin (e + 1) → RatFunc F, v ≠ 0 ∧
      ((Matrix.of fun (i : Fin (D.card - k - e)) (j : Fin (e + 1)) =>
        S (i.1 + j.1)).map (algebraMap F[X] (RatFunc F))).mulVec v = 0 := by
  set n := D.card
  let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  let He : Matrix (Fin (n - k - e)) (Fin (e + 1)) F[X] := Matrix.of fun i j => S (i.1 + j.1)
  by_contra hno
  push Not at hno
  have hker0 : ∀ v : Fin (e + 1) → RatFunc F, (He.map φ).mulVec v = 0 → v = 0 := by
    intro v hv; by_contra hne; exact hno v hne hv
  rcases exists_invertible_row_submatrix (He.map φ) hker0 with ⟨rows, hdet_ne⟩
  let Msub : Matrix (Fin (e + 1)) (Fin (e + 1)) F[X] := He.submatrix rows id
  have hdet_poly_ne : Msub.det ≠ 0 := by
    intro h0
    apply hdet_ne
    have hmap : (He.map φ).submatrix rows id = Msub.map φ := rfl
    have hmd := (RingHom.map_det φ Msub).symm
    simp only [RingHom.mapMatrix_apply] at hmd
    rw [hmap, hmd, h0, map_zero]
  have hdet_deg : Msub.det.natDegree ≤ (e + 1) * ℓ :=
    det_poly_natDegree_le Msub (fun i j => hS_deg _)
  have hdet_zero_G : ∀ α ∈ G, Msub.det.eval α = 0 := by
    intro α hα
    rw [det_eval_poly]
    let Eimg : Finset F := (E_of α hα).image Subtype.val
    have hEimg_card : Eimg.card < e + 1 :=
      lt_of_le_of_lt (le_trans Finset.card_image_le (hE_card α hα)) (Nat.lt_succ_self e)
    let a_fn : F → Fin (e + 1) → F := fun x i =>
      if hx : x ∈ D then baryWeight D ⟨x, hx⟩ * w_of α hα ⟨x, hx⟩ * x ^ (rows i).1 else 0
    let b_fn : F → Fin (e + 1) → F := fun x j => x ^ j.1
    refine det_eq_zero_of_sum_rank_one hEimg_card a_fn b_fn _ fun i j => ?_
    simp only [Matrix.map_apply, Msub, Matrix.submatrix_apply, He, Matrix.of_apply, id_eq]
    have hidx : (rows i).1 + j.1 < n - k := by have := (rows i).2; have := j.2; omega
    rw [hS_eval_err _ hidx α hα, Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [a_fn, b_fn, x.2, ↓reduceDIte, pow_add]; ring
  have hG_le : G.card ≤ Msub.det.natDegree := by
    have hsub : G ⊆ Msub.det.roots.toFinset := by
      intro α hα
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hdet_poly_ne, Polynomial.IsRoot.def]
      exact hdet_zero_G α hα
    calc G.card ≤ Msub.det.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Msub.det.roots.card := Multiset.toFinset_card_le _
      _ ≤ Msub.det.natDegree := Polynomial.card_roots' _
  have he1_le_n : e + 1 ≤ n := by omega
  have hbound : (e + 1) * ℓ ≤ ℓ * n := by
    rw [mul_comm]; exact Nat.mul_le_mul_left ℓ he1_le_n
  omega

omit [Fintype F] in
/-- Vandermonde recovery when every error support `E_α` is contained in a fixed set `S₀` of size `≤ e`. -/
private lemma curve_recover_from_common_support
    (D : Finset F) {k e ℓ : ℕ}
    (U : Fin (ℓ + 1) → (D → F))
    (G : Finset F) (hG_ge : ℓ + 1 ≤ G.card)
    (S₀ : Finset D) (hS₀_card : S₀.card ≤ e)
    (P_of : (α : F) → α ∈ G → (D → F))
    (hP_mem : ∀ α hα, P_of α hα ∈ rsCode D k)
    (hagree_off : ∀ α hα (x : D), x ∉ S₀ →
      P_of α hα x = ∑ r : Fin (ℓ + 1), α ^ (r : ℕ) * U r x) :
    ∃ P : Fin (ℓ + 1) → (D → F), (∀ r, P r ∈ rsCode D k) ∧
      (Finset.univ.filter (fun x : D => ∃ r : Fin (ℓ + 1), U r x ≠ P r x)).card ≤ e := by
  rcases Finset.exists_subset_card_eq hG_ge with ⟨S_pts, hS_pts_sub, hS_pts_card⟩
  let eG : Fin (ℓ + 1) ≃ S_pts :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_pts_card])).symm
  let α_pt : Fin (ℓ + 1) → F := fun i => (eG i).1
  have hα_mem : ∀ i : Fin (ℓ + 1), α_pt i ∈ G := fun i => hS_pts_sub (eG i).2
  let V : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) F := Matrix.vandermonde α_pt
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _; rw [Finset.prod_ne_zero_iff]; intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr fun h => ne_of_gt hj (eG.injective h))
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hVdet)
  let P : Fin (ℓ + 1) → (D → F) := fun r =>
    ∑ i : Fin (ℓ + 1), (V⁻¹ r i) • P_of (α_pt i) (hα_mem i)
  have hP_code : ∀ r : Fin (ℓ + 1), P r ∈ rsCode D k := fun r =>
    (rsCode D k).sum_mem fun i _ => (rsCode D k).smul_mem _ (hP_mem (α_pt i) (hα_mem i))
  refine ⟨P, hP_code, ?_⟩
  have hsub : Finset.univ.filter (fun x : D => ∃ r : Fin (ℓ + 1), U r x ≠ P r x) ⊆ S₀ := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hxnot
    rcases hx with ⟨r, hr⟩
    apply hr
    simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hagree_off (α_pt _) (hα_mem _) x hxnot, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin (ℓ + 1),
        (∑ i : Fin (ℓ + 1), V⁻¹ r i * ((α_pt i) ^ (s : ℕ) * U s x)) =
        (if r = s then (1 : F) else 0) * U s x := by
      intro s
      have hmul : (V⁻¹ * V) r s = if r = s then (1 : F) else 0 := by rw [hinv, Matrix.one_apply]
      rw [← hmul, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by simp only [V, Matrix.vandermonde_apply, mul_assoc]
    simp_rw [hinner]; simp
  exact le_trans (Finset.card_le_card hsub) hS₀_card

omit [Fintype F] in
/-- Helper: minimality of `r₀` implies the first `r₁` columns of `HT` have trivial right kernel. -/
private lemma hankel_ht0_ker_trivial
    {S : ℕ → F[X]} {P_S : F[X]} {n k e r₀ s r₁ : ℕ}
    (hr₀_pos : 1 ≤ r₀) (hsr : s + r₁ = r₀) (hr₁_pos : 1 ≤ r₁)
    (hPS_monic : P_S.Monic) (hPS_deg : P_S.natDegree = s)
    (hr₀_min : ∀ r < r₀, ¬ ∃ v : Fin (r + 1) → RatFunc F, v ≠ 0 ∧
      ((Matrix.of fun (i : Fin (n - k - e)) (j : Fin (r + 1)) => S (i.1 + j.1)).map
        (algebraMap F[X] (RatFunc F))).mulVec v = 0) :
    let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
    let T : ℕ → F[X] := fun i => ∑ l : Fin (s + 1), C (P_S.coeff l.1) * S (i + l.1)
    ∀ u : Fin r₁ → RatFunc F,
      ((Matrix.of fun (i : Fin (n - k - e)) (j : Fin r₁) => φ (T (i.1 + j.1))).mulVec u = 0) →
      u = 0 := by
  intro φ T u hu
  let ιK : F →+* RatFunc F := φ.comp C
  have hιK_inj : Function.Injective ιK := (RatFunc.algebraMap_injective F).comp Polynomial.C_injective
  let PS_K : (RatFunc F)[X] := P_S.map ιK
  have hPS_K_deg : PS_K.natDegree = s := by
    rw [Polynomial.natDegree_map_eq_of_injective hιK_inj, hPS_deg]
  by_contra hune
  let Q : (RatFunc F)[X] := ∑ j : Fin r₁, C (u j) * X ^ (j : ℕ)
  have hQ_coeff : ∀ j : Fin r₁, Q.coeff j.1 = u j := by
    intro j
    dsimp only [Q]
    rw [coeff_sum_poly, Finset.sum_eq_single j]
    · simp
    · intro j' _ hne; simp [Fin.val_ne_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hQ_ne : Q ≠ 0 := fun h0 =>
    hune (funext fun j => by rw [← hQ_coeff j, h0, Polynomial.coeff_zero, Pi.zero_apply])
  have hQ_deg_le : Q.natDegree ≤ r₁ - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (n := r₁ - 1) fun j _ => ?_
    calc (C (u j) * X ^ (j : ℕ)).natDegree
        ≤ (C (u j)).natDegree + (X ^ (j : ℕ) : (RatFunc F)[X]).natDegree := Polynomial.natDegree_mul_le
      _ = j.1 := by simp
      _ ≤ r₁ - 1 := by have := j.2; omega
  have hQ_deg_lt : Q.natDegree < r₁ := by omega
  have hPQ_ne : PS_K * Q ≠ 0 := mul_ne_zero (hPS_monic.map ιK).ne_zero hQ_ne
  have hPQ_deg_lt : (PS_K * Q).natDegree < r₀ := by
    calc (PS_K * Q).natDegree ≤ PS_K.natDegree + Q.natDegree := Polynomial.natDegree_mul_le
      _ < s + r₁ := by rw [hPS_K_deg]; omega
      _ = r₀ := hsr
  apply hr₀_min (r₀ - 1) (by omega)
  let w : Fin (r₀ - 1 + 1) → RatFunc F := fun m => (PS_K * Q).coeff m.1
  refine ⟨w, ?_, ?_⟩
  · intro hw0; apply hPQ_ne; ext m
    by_cases hm : m < r₀
    · exact congr_fun hw0 ⟨m, by omega⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · ext i
    have hi := congr_fun hu i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    have hQ_sum : ∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * Q.coeff j.1 = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : Q.coeff r₁ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hQ_deg_lt
      simp only [Fin.val_last, hlast, mul_zero, add_zero]
      rw [← hi]
      exact Finset.sum_congr rfl fun j _ => by simp only [Fin.val_castSucc, hQ_coeff j]
    have hconv := hankel_convolve_eq (S := S) hsr hPS_deg Q (le_of_lt hQ_deg_lt) i
    dsimp only at hconv
    change (∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * Q.coeff j.1) =
      ∑ m : Fin (r₀ + 1), φ (S (i.1 + m.1)) * (PS_K * Q).coeff m.1 at hconv
    rw [hconv] at hQ_sum
    rw [Fin.sum_univ_castSucc] at hQ_sum
    have hlastPQ : (PS_K * Q).coeff r₀ = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hPQ_deg_lt
    simp only [Fin.val_last, hlastPQ, mul_zero, add_zero] at hQ_sum
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
    rw [← hQ_sum]
    refine Finset.sum_bij (fun (m : Fin (r₀ - 1 + 1)) _ => (⟨m.1, by omega⟩ : Fin r₀)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro m _; exact ⟨⟨m.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro m _; simp [w, φ]

omit [Fintype F] in
/-- Helper for the `r₀ = 0` case of `rsCode_hasCurveCA`. -/
private lemma hankel_r0_zero_finish
    (D : Finset F) {k e ℓ : ℕ}
    (he_le_rows : e ≤ D.card - k - e)
    (U : Fin (ℓ + 1) → (D → F)) (G : Finset F) (hG_ge : ℓ + 1 ≤ G.card)
    (P_of : (α : F) → α ∈ G → (D → F)) (hP_mem : ∀ α hα, P_of α hα ∈ rsCode D k)
    (w_of : (α : F) → α ∈ G → (D → F))
    (hw_eq : ∀ α hα, w_of α hα = (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) - P_of α hα)
    (E_of : (α : F) → α ∈ G → Finset D)
    (hE_iff : ∀ α hα x, x ∈ E_of α hα ↔ w_of α hα x ≠ 0)
    (hE_card : ∀ α hα, (E_of α hα).card ≤ e)
    (S : ℕ → F[X])
    (hS_eval_err : ∀ m, m < D.card - k → ∀ α hα,
      (S m).eval α = ∑ x ∈ E_of α hα, baryWeight D x * (x.1 : F) ^ m * w_of α hα x)
    (hcol0 : ∀ i : Fin (D.card - k - e), S i.1 = 0) :
    ∃ P : Fin (ℓ + 1) → (D → F), (∀ r, P r ∈ rsCode D k) ∧
      (Finset.univ.filter (fun x : D => ∃ r : Fin (ℓ + 1), U r x ≠ P r x)).card ≤ e := by
  have hG_err_zero : ∀ (α : F) (hα : α ∈ G), E_of α hα = ∅ := by
    intro α hα
    have hvan : ∀ i < D.card - k - e, ∑ x ∈ (E_of α hα).image Subtype.val,
        (if hx : x ∈ D then baryWeight D ⟨x, hx⟩ * w_of α hα ⟨x, hx⟩ else 0) * x ^ i = 0 := by
      intro i hi
      have h1 : (S i).eval α = 0 := by rw [hcol0 ⟨i, hi⟩, Polynomial.eval_zero]
      rw [hS_eval_err i (by omega) α hα] at h1
      rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun x _ => by simp only [x.2, ↓reduceDIte]; ring
    have hcard_le : ((E_of α hα).image Subtype.val).card ≤ D.card - k - e :=
      le_trans Finset.card_image_le (le_trans (hE_card α hα) he_le_rows)
    have hall0 := vandermonde_weighted_sum_zero hcard_le hvan
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hμ := hall0 x.1 (Finset.mem_image_of_mem _ hx)
    simp only [x.2, ↓reduceDIte] at hμ
    exact ((hE_iff α hα x).mp hx) ((mul_eq_zero.mp hμ).resolve_left (baryWeight_ne_zero D x))
  have hcurve_in : ∀ α ∈ G, (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) ∈ rsCode D k := by
    intro α hα
    have heq : (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) = P_of α hα := by
      ext x
      by_contra hne
      have hx : x ∈ E_of α hα := (hE_iff α hα x).mpr (by rw [hw_eq]; exact sub_ne_zero.mpr hne)
      rw [hG_err_zero α hα] at hx
      exact Finset.notMem_empty x hx
    rw [heq]; exact hP_mem α hα
  exact ⟨U, vandermonde_curve_mem_submodule hG_ge hcurve_in, by simp⟩

omit [Fintype F] in
/-- Helper for the `r₁ = 0` case: if `T i = 0` for all `i < n - k - e`, then `E_of α hα ⊆ S₀`. -/
private lemma hankel_r1_zero_subset
    (D : Finset F) {k e s : ℕ}
    (he_le_rows : e ≤ D.card - k - e) (hs_le_e : s ≤ e)
    (G : Finset F) (S₀ : Finset D) (P_S : F[X])
    (hPS_eval_zero : ∀ x : D, P_S.eval x.1 = 0 ↔ x ∈ S₀)
    (w_of : (α : F) → α ∈ G → (D → F))
    (E_of : (α : F) → α ∈ G → Finset D)
    (hE_mem : ∀ α hα x, x ∈ E_of α hα → w_of α hα x ≠ 0)
    (hE_card : ∀ α hα, (E_of α hα).card ≤ e)
    (T : ℕ → F[X]) (hT_zero : ∀ i : Fin (D.card - k - e), T i.1 = 0)
    (hT_eval_err : ∀ i, i + s < D.card - k → ∀ α hα,
      (T i).eval α =
      ∑ x ∈ E_of α hα \ S₀, baryWeight D x * P_S.eval x.1 * w_of α hα x * (x.1 : F) ^ i) :
    ∀ (α : F) (hα : α ∈ G), E_of α hα ⊆ S₀ := by
  intro α hα
  let Erem : Finset D := E_of α hα \ S₀
  have hvan : ∀ i < D.card - k - e,
      ∑ x ∈ Erem.image Subtype.val,
        (if hx : x ∈ D then baryWeight D ⟨x, hx⟩ * P_S.eval x * w_of α hα ⟨x, hx⟩ else 0) * x ^ i = 0 := by
    intro i hi
    have h1 : (T i).eval α = 0 := by rw [hT_zero ⟨i, hi⟩, Polynomial.eval_zero]
    rw [hT_eval_err i (by omega) α hα] at h1
    rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
    exact Finset.sum_congr rfl fun x _ => by simp only [x.2, ↓reduceDIte]
  have hcard_le : (Erem.image Subtype.val).card ≤ D.card - k - e :=
    le_trans Finset.card_image_le
      (le_trans (Finset.card_le_card Finset.sdiff_subset)
        (le_trans (hE_card α hα) he_le_rows))
  have hall0 := vandermonde_weighted_sum_zero hcard_le hvan
  intro x hx
  by_contra hxnot
  have hμ := hall0 x.1 (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx, hxnot⟩))
  simp only [x.2, ↓reduceDIte] at hμ
  exact mul_ne_zero (mul_ne_zero (baryWeight_ne_zero D x) (mt (hPS_eval_zero x).mp hxnot))
    (hE_mem α hα x hx) hμ

omit [Fintype F] in
/-- Helper for `r₀ ≥ 1` of `rsCode_hasCurveCA`, with `S` abstracted as an opaque parameter
so `whnf` never unfolds the syndrome polynomial definitions. -/
private lemma hankel_pos_r0_finish
    (D : Finset F) {k e ℓ r₀ : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (h2e : 2 * e ≤ D.card - k)
    (hr₀_pos : 1 ≤ r₀) (hr₀_le_e : r₀ ≤ e)
    (U : Fin (ℓ + 1) → (D → F)) (G : Finset F)
    (hGn : ℓ * D.card < G.card) (hG_ge : ℓ + 1 ≤ G.card)
    (P_of : (α : F) → α ∈ G → (D → F)) (hP_mem : ∀ α hα, P_of α hα ∈ rsCode D k)
    (w_of : (α : F) → α ∈ G → (D → F))
    (hw_eq : ∀ α hα, w_of α hα = (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) - P_of α hα)
    (E_of : (α : F) → α ∈ G → Finset D)
    (hE_iff : ∀ α hα x, x ∈ E_of α hα ↔ w_of α hα x ≠ 0)
    (hE_card : ∀ α hα, (E_of α hα).card ≤ e)
    (S : ℕ → F[X]) (hS_deg : ∀ m, (S m).natDegree ≤ ℓ)
    (hS_eval_err : ∀ m, m < D.card - k → ∀ α hα,
      (S m).eval α = ∑ x ∈ E_of α hα, baryWeight D x * (x.1 : F) ^ m * w_of α hα x)
    (v₀ : Fin (r₀ + 1) → RatFunc F) (hv₀_ne : v₀ ≠ 0)
    (hHv₀ : ((Matrix.of fun (i : Fin (D.card - k - e)) (j : Fin (r₀ + 1)) => S (i.1 + j.1)).map
      (algebraMap F[X] (RatFunc F))).mulVec v₀ = 0)
    (hr₀_min : ∀ r < r₀, ¬ ∃ v : Fin (r + 1) → RatFunc F, v ≠ 0 ∧
      ((Matrix.of fun (i : Fin (D.card - k - e)) (j : Fin (r + 1)) => S (i.1 + j.1)).map
        (algebraMap F[X] (RatFunc F))).mulVec v = 0) :
    ∃ P : Fin (ℓ + 1) → (D → F), (∀ r, P r ∈ rsCode D k) ∧
      (Finset.univ.filter (fun x : D => ∃ r : Fin (ℓ + 1), U r x ≠ P r x)).card ≤ e := by
  set n := D.card
  have he_le_rows : e ≤ n - k - e := by omega
  let φ : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F)
  have hφ_inj : Function.Injective φ := RatFunc.algebraMap_injective F
  let E_K : (RatFunc F)[X] := ∑ j : Fin (r₀ + 1), C (v₀ j) * X ^ (j : ℕ)
  have hE_K_coeff : ∀ j : Fin (r₀ + 1), E_K.coeff j.1 = v₀ j := by
    intro j
    dsimp only [E_K]
    rw [coeff_sum_poly, Finset.sum_eq_single j]
    · simp
    · intro j' _ hne; simp [Fin.val_ne_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hE_K_ne : E_K ≠ 0 := by
    intro h0; apply hv₀_ne; ext j
    rw [← hE_K_coeff j, h0, Polynomial.coeff_zero, Pi.zero_apply]
  have hE_K_deg_le : E_K.natDegree ≤ r₀ := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    calc (C (v₀ j) * X ^ (j : ℕ)).natDegree
        ≤ (C (v₀ j)).natDegree + (X ^ (j : ℕ) : (RatFunc F)[X]).natDegree := Polynomial.natDegree_mul_le
      _ = j.1 := by simp
      _ ≤ r₀ := Nat.lt_succ_iff.mp j.2
  let ιK : F →+* RatFunc F := φ.comp C
  have hιK_inj : Function.Injective ιK := hφ_inj.comp Polynomial.C_injective
  let S₀ : Finset D := Finset.univ.filter (fun x : D => E_K.eval (ιK x.1) = 0)
  set s := S₀.card
  have hs_le_r₀ : s ≤ r₀ := by
    let Z : Finset (RatFunc F) := S₀.image (fun x => ιK x.1)
    have hZcard : Z.card = s :=
      Finset.card_image_of_injective S₀ (fun x y h => Subtype.ext (hιK_inj h))
    have hZsub : Z ⊆ E_K.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hE_K_ne, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hx).2
    calc s = Z.card := hZcard.symm
      _ ≤ E_K.roots.toFinset.card := Finset.card_le_card hZsub
      _ ≤ E_K.roots.card := Multiset.toFinset_card_le _
      _ ≤ E_K.natDegree := Polynomial.card_roots' _
      _ ≤ r₀ := hE_K_deg_le
  let P_S : F[X] := ∏ x ∈ S₀, (X - C x.1)
  have hPS_monic : P_S.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x.1)
  have hPS_deg : P_S.natDegree = s := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x.1)]
    simp [s]
  have hPS_eval_zero : ∀ x : D, P_S.eval x.1 = 0 ↔ x ∈ S₀ := by
    intro x
    simp only [P_S, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, sub_eq_zero]
    exact ⟨fun ⟨y, hy, hxy⟩ => (Subtype.ext hxy) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  let T : ℕ → F[X] := fun i => ∑ l : Fin (s + 1), C (P_S.coeff l.1) * S (i + l.1)
  have hT_deg : ∀ i, (T i).natDegree ≤ ℓ := by
    intro i
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    calc (C (P_S.coeff l.1) * S (i + l.1)).natDegree
        ≤ (C (P_S.coeff l.1)).natDegree + (S (i + l.1)).natDegree := Polynomial.natDegree_mul_le
      _ = (S (i + l.1)).natDegree := by simp
      _ ≤ ℓ := hS_deg _
  have hT_eval_err : ∀ (i : ℕ) (_hi : i + s < n - k) (α : F) (hα : α ∈ G),
      (T i).eval α =
      ∑ x ∈ E_of α hα \ S₀, baryWeight D x * P_S.eval x.1 * w_of α hα x * (x.1 : F) ^ i := by
    intro i hi α hα
    dsimp only [T]
    rw [eval_sum_poly]
    have h1 : ∀ l : Fin (s + 1),
        (C (P_S.coeff l.1) * S (i + l.1)).eval α =
        ∑ x ∈ E_of α hα, baryWeight D x * (P_S.coeff l.1 * (x.1 : F) ^ l.1) *
          w_of α hα x * (x.1 : F) ^ i := by
      intro l
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hidx : i + l.1 < n - k := by have := l.2; omega
      rw [hS_eval_err (i + l.1) hidx α hα, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ E_of α hα,
        (∑ l : Fin (s + 1), baryWeight D x * (P_S.coeff l.1 * (x.1 : F) ^ l.1) *
          w_of α hα x * (x.1 : F) ^ i) =
        baryWeight D x * P_S.eval x.1 * w_of α hα x * (x.1 : F) ^ i := by
      intro x _
      have heval : P_S.eval x.1 = ∑ l : Fin (s + 1), P_S.coeff l.1 * (x.1 : F) ^ l.1 := by
        rw [Polynomial.eval_eq_sum_range' (n := s + 1) (by omega)]
        exact (Fin.sum_univ_eq_sum_range (fun l => P_S.coeff l * x.1 ^ l) (s + 1)).symm
      rw [heval]
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_subset Finset.sdiff_subset]
    intro x hx hxnot
    have hxS₀ : x ∈ S₀ := by by_contra hnot; exact hxnot (Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
    rw [(hPS_eval_zero x).mpr hxS₀]; ring
  let PS_K : (RatFunc F)[X] := P_S.map ιK
  have hPS_K_dvd : PS_K ∣ E_K := by
    have hprod : PS_K = ∏ x ∈ S₀, (X - C (ιK x.1)) := by simp [PS_K, P_S, Polynomial.map_prod]
    rw [hprod]
    have hmap : ∏ x ∈ S₀, (X - C (ιK x.1)) = ∏ a ∈ S₀.image (fun x => ιK x.1), (X - C a) :=
      (Finset.prod_image (f := fun a : RatFunc F => (X - C a))
        (fun x _ y _ h => Subtype.ext (hιK_inj h))).symm
    rw [hmap, prod_X_sub_C_dvd_iff]
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  rcases hPS_K_dvd with ⟨E_tilde, hE_K_eq⟩
  have hPS_K_deg : PS_K.natDegree = s := by
    rw [Polynomial.natDegree_map_eq_of_injective hιK_inj, hPS_deg]
  have hE_tilde_ne : E_tilde ≠ 0 := fun h0 => hE_K_ne (by rw [hE_K_eq, h0, mul_zero])
  set r₁ := r₀ - s
  have hsr : s + r₁ = r₀ := Nat.add_sub_cancel' hs_le_r₀
  have hE_tilde_deg : E_tilde.natDegree ≤ r₁ := by
    have hdeg := Polynomial.natDegree_mul (hPS_monic.map ιK).ne_zero hE_tilde_ne
    rw [← hE_K_eq, hPS_K_deg] at hdeg
    omega
  have hE_tilde_ker : ∀ i : Fin (n - k - e),
      ∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * E_tilde.coeff j.1 = 0 := by
    intro i
    have hconv := hankel_convolve_eq (S := S) hsr hPS_deg E_tilde hE_tilde_deg i
    dsimp only at hconv
    change (∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * E_tilde.coeff j.1) =
      ∑ m : Fin (r₀ + 1), φ (S (i.1 + m.1)) * (PS_K * E_tilde).coeff m.1 at hconv
    rw [hconv, ← hE_K_eq]
    have hi := congr_fun hHv₀ i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← hi]
    exact Finset.sum_congr rfl fun m _ => by rw [hE_K_coeff m]
  by_cases hr₁0 : r₁ = 0
  · have hE_tilde_0 : E_tilde.coeff 0 ≠ 0 := by
      intro h0; apply hE_tilde_ne; ext m
      by_cases hm : m = 0
      · subst hm; exact h0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hT_zero : ∀ i : Fin (n - k - e), T i.1 = 0 := by
      intro i
      have hi := hE_tilde_ker i
      have hsum1 : ∑ j : Fin (r₁ + 1), φ (T (i.1 + j.1)) * E_tilde.coeff j.1 =
          φ (T i.1) * E_tilde.coeff 0 := by
        rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ r₁⟩ : Fin (r₁ + 1))]
        · simp
        · intro j _ hne
          have : j.1 = 0 := by have := j.2; omega
          exact absurd (Fin.ext this) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1] at hi
      exact hφ_inj (((mul_eq_zero.mp hi).resolve_right hE_tilde_0).trans (map_zero φ).symm)
    have hE_sub_S₀ : ∀ (α : F) (hα : α ∈ G), E_of α hα ⊆ S₀ :=
      hankel_r1_zero_subset D he_le_rows (by omega) G S₀ P_S hPS_eval_zero w_of E_of
        (fun α hα x hx => (hE_iff α hα x).mp hx) hE_card T hT_zero hT_eval_err
    refine curve_recover_from_common_support D U G hG_ge S₀ (by omega) P_of hP_mem ?_
    intro α hα x hxnot
    have hnotE : x ∉ E_of α hα := fun hxE => hxnot (hE_sub_S₀ α hα hxE)
    have hwx0 : w_of α hα x = 0 := by by_contra hne; exact hnotE ((hE_iff α hα x).mpr hne)
    rw [hw_eq] at hwx0
    simp only [Pi.sub_apply, sub_eq_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwx0
    exact hwx0.symm
  · exfalso
    have hr₁_pos : 1 ≤ r₁ := Nat.pos_of_ne_zero hr₁0
    have hE_tilde_no_root : ∀ x : D, x ∉ S₀ → E_tilde.eval (ιK x.1) ≠ 0 := by
      intro x hx h0
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hE_K_eq, Polynomial.eval_mul, h0, mul_zero]⟩)
    have hHT₀_ker : ∀ u : Fin r₁ → RatFunc F,
        ((Matrix.of fun (i : Fin (n - k - e)) (j : Fin r₁) => φ (T (i.1 + j.1))).mulVec u = 0) →
        u = 0 :=
      hankel_ht0_ker_trivial hr₀_pos hsr hr₁_pos hPS_monic hPS_deg hr₀_min
    have hG_le := hankel_r1_pos_bound D hk hkD h2e hr₀_le_e hsr hr₁_pos G S₀ rfl P_S hPS_eval_zero
      w_of E_of (fun α hα x hx => (hE_iff α hα x).mp hx) hE_card T hT_deg hT_eval_err
      E_tilde hE_tilde_ne hE_tilde_deg hE_tilde_no_root hE_tilde_ker hHT₀_ker
    exact not_lt_of_ge hG_le hGn

/-- **Univariate Reed–Solomon Correlated Agreement for Degree-`ℓ` Curves (Exact BCIKS Theorem 4.1
and Curve Generalization, 100% self-contained with ZERO axioms!):**
For `RS[F, D, k]` (`1 ≤ k ≤ D.card`, unique decoding `2 * e < D.card - k + 1`) and any `ℓ : ℕ`,
if more than `ℓ * D.card` points `α ∈ F` satisfy `dist(∑ r, α^r • U r, rsCode D k) ≤ e`,
then there exist `P : Fin (ℓ + 1) → rsCode D k` such that
`|{x ∈ D | ∃ r, U r x ≠ P r x}| ≤ e`. -/
theorem rsCode_hasCurveCA (D : Finset F) {k e ℓ : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (he : 2 * e < D.card - k + 1) :
    HasCurveCA (rsCode D k) ℓ e (ℓ * D.card) := by
  intro U hGcard
  have h2e : 2 * e ≤ D.card - k := by omega
  let G : Finset F := Finset.univ.filter (fun α : F =>
    ∃ P ∈ rsCode D k, hammingDist (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) P ≤ e)
  have hGn : ℓ * D.card < G.card := by
    refine lt_of_lt_of_eq hGcard (congr_arg Finset.card ?_)
    ext α
    simp [G]
  by_cases hkn : k = D.card
  · have hmem : ∀ w : D → F, w ∈ rsCode D k := by
      intro w
      rw [mem_rsCode_iff_syndrome_eq_zero hk hkD]
      intro m hm; omega
    refine ⟨U, fun r => hmem (U r), ?_⟩
    simp
  have he_le_rows : e ≤ D.card - k - e := by omega
  let P_of : (α : F) → α ∈ G → (D → F) := fun α hα =>
    Classical.choose (Finset.mem_filter.mp hα).2
  have hP_mem : ∀ (α : F) (hα : α ∈ G), P_of α hα ∈ rsCode D k := fun α hα =>
    (Classical.choose_spec (Finset.mem_filter.mp hα).2).1
  have hP_dist : ∀ (α : F) (hα : α ∈ G),
      hammingDist (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) (P_of α hα) ≤ e := fun α hα =>
    (Classical.choose_spec (Finset.mem_filter.mp hα).2).2
  let w_of : (α : F) → α ∈ G → (D → F) := fun α hα =>
    (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) - P_of α hα
  let E_of : (α : F) → α ∈ G → Finset D := fun α hα =>
    Finset.univ.filter (fun x : D => w_of α hα x ≠ 0)
  have hE_card : ∀ (α : F) (hα : α ∈ G), (E_of α hα).card ≤ e := fun α hα => by
    have h := hP_dist α hα
    rw [hammingDist_eq_hammingNorm_sub] at h
    exact h
  let S : ℕ → F[X] := fun m => ∑ r : Fin (ℓ + 1), C (syndrome D (U r) m) * X ^ (r : ℕ)
  have hS_deg : ∀ m, (S m).natDegree ≤ ℓ := by
    intro m
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    calc (C (syndrome D (U r) m) * X ^ (r : ℕ)).natDegree
        ≤ (C (syndrome D (U r) m)).natDegree + (X ^ (r : ℕ) : F[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ = r.1 := by simp
      _ ≤ ℓ := Nat.lt_succ_iff.mp r.2
  have hS_eval_err : ∀ (m : ℕ) (_hm : m < D.card - k) (α : F) (hα : α ∈ G),
      (S m).eval α = ∑ x ∈ E_of α hα, baryWeight D x * (x.1 : F) ^ m * w_of α hα x := by
    intro m hm α hα
    have hSev : (S m).eval α = syndrome D (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) m := by
      dsimp only [S]
      rw [eval_sum_poly, syndrome_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        syndrome_smul, mul_comm]
    rw [hSev]
    have hP0 : syndrome D (P_of α hα) m = 0 :=
      (mem_rsCode_iff_syndrome_eq_zero hk hkD (P_of α hα)).mp (hP_mem α hα) m hm
    have hsub : syndrome D (w_of α hα) m = syndrome D (∑ r : Fin (ℓ + 1), α ^ (r : ℕ) • U r) m := by
      simp only [w_of, syndrome_sub, hP0, sub_zero]
    rw [← hsub]
    unfold syndrome
    rw [← Finset.sum_subset (Finset.subset_univ (E_of α hα))]
    intro x _ hx
    simp only [E_of, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hx
    simp [hx]
  have hex_ker_e : ∃ v : Fin (e + 1) → RatFunc F, v ≠ 0 ∧
      ((Matrix.of fun (i : Fin (D.card - k - e)) (j : Fin (e + 1)) => S (i.1 + j.1)).map
        (algebraMap F[X] (RatFunc F))).mulVec v = 0 :=
    hankel_exists_ker_e D hk hkD h2e G hGn w_of E_of hE_card S hS_deg hS_eval_err
  let P_ker : ℕ → Prop := fun r => ∃ v : Fin (r + 1) → RatFunc F, v ≠ 0 ∧
    ((Matrix.of fun (i : Fin (D.card - k - e)) (j : Fin (r + 1)) => S (i.1 + j.1)).map
      (algebraMap F[X] (RatFunc F))).mulVec v = 0
  have hex_r : ∃ r, P_ker r := ⟨e, hex_ker_e⟩
  obtain ⟨r₀, hr₀_ker, hr₀_le_e, hr₀_min⟩ :
      ∃ r₀, P_ker r₀ ∧ r₀ ≤ e ∧ ∀ r < r₀, ¬ P_ker r :=
    ⟨Nat.find hex_r, Nat.find_spec hex_r, Nat.find_min' hex_r hex_ker_e,
      fun r hr => Nat.find_min hex_r hr⟩
  have hG_ge : ℓ + 1 ≤ G.card := by
    have : ℓ ≤ ℓ * D.card := Nat.le_mul_of_pos_right ℓ (le_trans hk hkD)
    omega
  by_cases hr₀0 : r₀ = 0
  · subst hr₀0
    have hcol0 : ∀ i : Fin (D.card - k - e), S i.1 = 0 := by
      rcases hr₀_ker with ⟨v, hvne, hHv⟩
      have hv0 : v 0 ≠ 0 := fun h0 => hvne (funext fun j => by fin_cases j; exact h0)
      intro i
      have hi := congr_fun hHv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply] at hi
      rw [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, add_zero] at hi
      exact RatFunc.algebraMap_injective F (((mul_eq_zero.mp hi).resolve_right hv0).trans (map_zero _).symm)
    exact hankel_r0_zero_finish D he_le_rows U G hG_ge P_of hP_mem w_of (fun _ _ => rfl)
      E_of (fun _ _ _ => by simp [E_of]) hE_card S hS_eval_err hcol0
  · have hr₀_pos : 1 ≤ r₀ := Nat.pos_of_ne_zero hr₀0
    rcases hr₀_ker with ⟨v₀, hv₀_ne, hHv₀⟩
    exact hankel_pos_r0_finish D hk hkD h2e hr₀_pos hr₀_le_e U G hGn hG_ge P_of hP_mem
      w_of (fun _ _ => rfl) E_of (fun _ _ _ => by simp [E_of]) hE_card S hS_deg hS_eval_err
      v₀ hv₀_ne hHv₀ hr₀_min

/-- **Univariate Reed–Solomon Correlated Agreement for Lines (Exact BCIKS Theorem 4.1,
threshold `D.card`, ZERO axioms!):** -/
theorem rsCode_hasLineCA (D : Finset F) {k e : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (he : 2 * e < D.card - k + 1) :
    HasLineCA (rsCode D k) e D.card := by
  rw [hasLineCA_iff_hasCurveCA_one]
  simpa using rsCode_hasCurveCA D hk hkD he (ℓ := 1)

/-- **Univariate Reed–Solomon Correlated Agreement for Arbitrary `s`-Dimensional Affine Subspaces
(Exact `s`-independent threshold `D.card * q^(s - 1)`, ZERO axioms!):** -/
theorem rsCode_hasAffineCA (D : Finset F) {k e s : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (he : 2 * e < D.card - k + 1) (hs : 1 ≤ s) :
    HasAffineCA (rsCode D k) s e D.card :=
  hasAffineCA_of_hasLineCA (rsCode_minDist D hk hkD) he (by omega)
    (rsCode_hasLineCA D hk hkD he) s hs

/-- **Univariate Reed–Solomon Correlated Agreement for Diamond–Posen Logarithmic-Randomness
Tensor Batching (Exact threshold `ℓ * D.card * q^(ℓ - 1)`, ZERO axioms!):** -/
theorem rsCode_hasTensorBatchCA (D : Finset F) {k e ℓ : ℕ}
    (hk : 1 ≤ k) (hkD : k ≤ D.card) (he : 2 * e < D.card - k + 1) (hℓ : 1 ≤ ℓ) :
    HasTensorBatchCA (rsCode D k) ℓ e D.card :=
  hasTensorBatchCA_of_hasLineCA (rsCode_minDist D hk hkD) he (Or.inr (by omega))
    (rsCode_hasLineCA D hk hkD he) ℓ hℓ

end UnivariateMain

end TensorRSProximity
