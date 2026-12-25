module

public import PolyCombinerRSMCA.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section

set_option autoImplicit false

namespace PolyCombinerRSMCA

open Polynomial Finset BigOperators

section PolyFromCoeffsLt

variable {F : Type*} [Field F]

/-- Build a polynomial of degree `< m` from a coefficient tuple `Fin m → F`. -/
noncomputable def polyFromCoeffsLt (m : ℕ) (c : Fin m → F) : Polynomial F :=
  ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

lemma coeff_polyFromCoeffsLt (m : ℕ) (c : Fin m → F) (r : ℕ) :
    (polyFromCoeffsLt m c).coeff r = if h : r < m then c ⟨r, h⟩ else 0 := by
  unfold polyFromCoeffsLt
  change (Polynomial.lcoeff F r) (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro b _ hb
      have hne : r ≠ (b : ℕ) := by
        intro heq
        apply hb
        exact Fin.ext heq.symm
      simp [hne]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · apply Finset.sum_eq_zero
    intro b _
    have hne : r ≠ (b : ℕ) := by omega
    simp [hne]

lemma natDegree_polyFromCoeffsLt_le (m : ℕ) (c : Fin m → F) :
    (polyFromCoeffsLt m c).natDegree ≤ m - 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  rw [coeff_polyFromCoeffsLt]
  have : ¬ r < m := by omega
  simp [this]

lemma polyFromCoeffsLt_eq_zero_iff (m : ℕ) (c : Fin m → F) :
    polyFromCoeffsLt m c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext i
    have hc := congr_arg (fun P => P.coeff (i : ℕ)) h
    simpa [coeff_polyFromCoeffsLt, i.isLt] using hc
  · intro h
    subst h
    simp [polyFromCoeffsLt]

/-- Exact sum identity for the interpolation dimension:
`∑_{j=0}^M (A - d - t*j) + ∑_{j=0}^{M+1} (A - t*j) = (M + 1)*(A - d) + (M + 2)*A - t*(M + 1)^2`. -/
lemma sum_interp_dims (d t A M : ℕ) (hdegA : d + t * M + 1 ≤ A) (hdegB : t * (M + 1) + 1 ≤ A) :
    (∑ j : Fin (M + 1), (A - d - t * (j : ℕ))) + (∑ j : Fin (M + 2), (A - t * (j : ℕ))) =
      (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2 := by
  have hsum_id : ∀ N : ℕ, 2 * ∑ j : Fin N, (j : ℕ) = N * (N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : 2 * (∑ x : Fin n, (x : ℕ) + n) = 2 * ∑ x : Fin n, (x : ℕ) + 2 * n := by ring
      rw [h1, ih]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
  have hsumA : ∑ j : Fin (M + 1), (A - d - t * (j : ℕ)) +
      t * ∑ j : Fin (M + 1), (j : ℕ) = (M + 1) * (A - d) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j : Fin (M + 1), A - d - t * (j : ℕ) + t * (j : ℕ) = A - d := by
      intro j
      have hj : (j : ℕ) ≤ M := by omega
      have hmul : t * (j : ℕ) ≤ t * M := Nat.mul_le_mul_left t hj
      omega
    simp [hterm]
  have hsumB : ∑ j : Fin (M + 2), (A - t * (j : ℕ)) +
      t * ∑ j : Fin (M + 2), (j : ℕ) = (M + 2) * A := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ j : Fin (M + 2), A - t * (j : ℕ) + t * (j : ℕ) = A := by
      intro j
      have hj : (j : ℕ) ≤ M + 1 := by omega
      have hmul : t * (j : ℕ) ≤ t * (M + 1) := Nat.mul_le_mul_left t hj
      omega
    simp [hterm]
  have htri : (∑ j : Fin (M + 1), (j : ℕ)) + (∑ j : Fin (M + 2), (j : ℕ)) = (M + 1) ^ 2 := by
    have h1 := hsum_id (M + 1)
    have h2 := hsum_id (M + 2)
    have hsub1 : M + 1 - 1 = M := by omega
    have hsub2 : M + 2 - 1 = M + 1 := by omega
    rw [hsub1] at h1
    rw [hsub2] at h2
    have hsum2 : 2 * ((∑ j : Fin (M + 1), (j : ℕ)) + (∑ j : Fin (M + 2), (j : ℕ))) =
        2 * (M + 1) ^ 2 := by
      have : (M + 1) * M + (M + 2) * (M + 1) = 2 * (M + 1) ^ 2 := by ring
      omega
    omega
  have htot :
      ((∑ j : Fin (M + 1), (A - d - t * (j : ℕ))) + (∑ j : Fin (M + 2), (A - t * (j : ℕ)))) +
        t * (M + 1) ^ 2 = (M + 1) * (A - d) + (M + 2) * A := by
    rw [← htri, mul_add]
    omega
  omega

/-- Finite-dimensional linear algebra helper: if `finrank W < finrank V`,
any linear map `L : V →ₗ[F] W` has a nonzero kernel element. -/
lemma exists_ne_zero_mem_ker_of_finrank_lt {V W : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (L : V →ₗ[F] W) (hlt : Module.finrank F W < Module.finrank F V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank F (LinearMap.range L) ≤ Module.finrank F W :=
    Submodule.finrank_le _
  have hker_pos : 0 < Module.finrank F (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

end PolyFromCoeffsLt

section TrivariateInterpolation

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Step 1 (Linear-in-`Z` Trivariate Interpolation)**:
Under the degree and dimension conditions, there exist polynomials
`A_poly : Fin (M + 1) → Polynomial F` and `B_poly : Fin (M + 2) → Polynomial F`
satisfying the degree bounds, `∃ j, A_poly j ≠ 0`, and for every `x ∈ D` the exact polynomial
vanishing `(∑ j, A_j(x) Y^j) * (f x + Y * g x) = ∑ j, B_j(x) Y^j`. -/
theorem exists_interpolant
    (D : Finset F) (d t A M : ℕ) (f g : F → F)
    (hdegA : d + t * M + 1 ≤ A)
    (hdegB : t * (M + 1) + 1 ≤ A)
    (hAn : A ≤ D.card)
    (hdim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2) :
    ∃ (A_poly : Fin (M + 1) → Polynomial F) (B_poly : Fin (M + 2) → Polynomial F),
      (∀ j : Fin (M + 1), (A_poly j).natDegree ≤ A - 1 - d - t * (j : ℕ)) ∧
      (∀ j : Fin (M + 2), (B_poly j).natDegree ≤ A - 1 - t * (j : ℕ)) ∧
      (∃ j : Fin (M + 1), A_poly j ≠ 0) ∧
      (∀ x ∈ D, ∀ y : F,
        (∑ j : Fin (M + 1), (A_poly j).eval x * y ^ (j : ℕ)) * (f x + y * g x) =
          ∑ j : Fin (M + 2), (B_poly j).eval x * y ^ (j : ℕ)) := by
  classical
  let Dom := (∀ j : Fin (M + 1), Fin (A - d - t * (j : ℕ)) → F) ×
    (∀ j : Fin (M + 2), Fin (A - t * (j : ℕ)) → F)
  let Cod := D → Fin (M + 2) → F
  -- Linear map extracting the coefficient of `Y^r` at each `x ∈ D`.
  let evalMap : Dom →ₗ[F] Cod :=
    { toFun := fun v x r =>
        (if hr : (r : ℕ) < M + 1 then
          (polyFromCoeffsLt (A - d - t * (r : ℕ)) (v.1 ⟨r.1, hr⟩)).eval x.1 * f x.1
        else 0) +
        (if hr : 0 < (r : ℕ) then
          (polyFromCoeffsLt (A - d - t * ((r : ℕ) - 1)) (v.1 ⟨r.1 - 1, by omega⟩)).eval x.1 * g x.1
        else 0) -
        (polyFromCoeffsLt (A - t * (r : ℕ)) (v.2 r)).eval x.1
      map_add' := fun v w => by
        funext x r
        have hadd : ∀ (m : ℕ) (a b : Fin m → F),
            (polyFromCoeffsLt m (a + b)).eval x.1 =
              (polyFromCoeffsLt m a).eval x.1 + (polyFromCoeffsLt m b).eval x.1 := by
          intro m a b
          simp only [polyFromCoeffsLt, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib,
            Polynomial.eval_add]
        rcases v with ⟨v1, v2⟩
        rcases w with ⟨w1, w2⟩
        let rpred : (0 < (r : ℕ)) → Fin (M + 1) := fun _ => ⟨r.1 - 1, by omega⟩
        change ((if hr : (r : ℕ) < M + 1 then
            (polyFromCoeffsLt (A - d - t * (r : ℕ)) (v1 ⟨r.1, hr⟩ + w1 ⟨r.1, hr⟩)).eval x.1 * f x.1 else 0) +
          (if hr : 0 < (r : ℕ) then
            (polyFromCoeffsLt (A - d - t * ((r : ℕ) - 1)) (v1 (rpred hr) + w1 (rpred hr))).eval x.1 * g x.1 else 0) -
          (polyFromCoeffsLt (A - t * (r : ℕ)) (v2 r + w2 r)).eval x.1) =
          ((if hr : (r : ℕ) < M + 1 then
            (polyFromCoeffsLt (A - d - t * (r : ℕ)) (v1 ⟨r.1, hr⟩)).eval x.1 * f x.1 else 0) +
          (if hr : 0 < (r : ℕ) then
            (polyFromCoeffsLt (A - d - t * ((r : ℕ) - 1)) (v1 (rpred hr))).eval x.1 * g x.1 else 0) -
          (polyFromCoeffsLt (A - t * (r : ℕ)) (v2 r)).eval x.1) +
          ((if hr : (r : ℕ) < M + 1 then
            (polyFromCoeffsLt (A - d - t * (r : ℕ)) (w1 ⟨r.1, hr⟩)).eval x.1 * f x.1 else 0) +
          (if hr : 0 < (r : ℕ) then
            (polyFromCoeffsLt (A - d - t * ((r : ℕ) - 1)) (w1 (rpred hr))).eval x.1 * g x.1 else 0) -
          (polyFromCoeffsLt (A - t * (r : ℕ)) (w2 r)).eval x.1)
        split_ifs <;> simp only [hadd] <;> ring
      map_smul' := fun c v => by
        funext x r
        have hsmul : ∀ (m : ℕ) (a : Fin m → F),
            (polyFromCoeffsLt m (c • a)).eval x.1 = c * (polyFromCoeffsLt m a).eval x.1 := by
          intro m a
          simp only [polyFromCoeffsLt, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
            ← Finset.mul_sum, Polynomial.eval_mul, Polynomial.eval_C]
        rcases v with ⟨v1, v2⟩
        let rpred : (0 < (r : ℕ)) → Fin (M + 1) := fun _ => ⟨r.1 - 1, by omega⟩
        change ((if hr : (r : ℕ) < M + 1 then
            (polyFromCoeffsLt (A - d - t * (r : ℕ)) (c • v1 ⟨r.1, hr⟩)).eval x.1 * f x.1 else 0) +
          (if hr : 0 < (r : ℕ) then
            (polyFromCoeffsLt (A - d - t * ((r : ℕ) - 1)) (c • v1 (rpred hr))).eval x.1 * g x.1 else 0) -
          (polyFromCoeffsLt (A - t * (r : ℕ)) (c • v2 r)).eval x.1) =
          c * ((if hr : (r : ℕ) < M + 1 then
            (polyFromCoeffsLt (A - d - t * (r : ℕ)) (v1 ⟨r.1, hr⟩)).eval x.1 * f x.1 else 0) +
          (if hr : 0 < (r : ℕ) then
            (polyFromCoeffsLt (A - d - t * ((r : ℕ) - 1)) (v1 (rpred hr))).eval x.1 * g x.1 else 0) -
          (polyFromCoeffsLt (A - t * (r : ℕ)) (v2 r)).eval x.1)
        split_ifs <;> simp only [hsmul] <;> ring }
  -- Compute `finrank Cod < finrank Dom`.
  have hrank_cod : Module.finrank F Cod = D.card * (M + 2) := by
    simp only [Cod, Module.finrank_pi, Module.finrank_pi_fintype, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hrank_dom : Module.finrank F Dom =
      (∑ j : Fin (M + 1), (A - d - t * (j : ℕ))) + (∑ j : Fin (M + 2), (A - t * (j : ℕ))) := by
    simp only [Dom, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hlt : Module.finrank F Cod < Module.finrank F Dom := by
    rw [hrank_cod, hrank_dom, sum_interp_dims d t A M hdegA hdegB]
    exact hdim
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_mem_ker_of_finrank_lt evalMap hlt
  let A_poly : Fin (M + 1) → Polynomial F := fun j =>
    polyFromCoeffsLt (A - d - t * (j : ℕ)) (v.1 j)
  let B_poly : Fin (M + 2) → Polynomial F := fun j =>
    polyFromCoeffsLt (A - t * (j : ℕ)) (v.2 j)
  have hA_deg : ∀ j : Fin (M + 1), (A_poly j).natDegree ≤ A - 1 - d - t * (j : ℕ) := by
    intro j
    dsimp only [A_poly]
    have h1 := natDegree_polyFromCoeffsLt_le (A - d - t * (j : ℕ)) (v.1 j)
    have hj : (j : ℕ) ≤ M := by omega
    have hmul : t * (j : ℕ) ≤ t * M := Nat.mul_le_mul_left t hj
    omega
  have hB_deg : ∀ j : Fin (M + 2), (B_poly j).natDegree ≤ A - 1 - t * (j : ℕ) := by
    intro j
    dsimp only [B_poly]
    have h1 := natDegree_polyFromCoeffsLt_le (A - t * (j : ℕ)) (v.2 j)
    have hj : (j : ℕ) ≤ M + 1 := by omega
    have hmul : t * (j : ℕ) ≤ t * (M + 1) := Nat.mul_le_mul_left t hj
    omega
  -- Kernel condition unpacked at each `(x ∈ D, r : Fin (M + 2))`.
  have hker_eq : ∀ (x : D) (r : Fin (M + 2)),
      (B_poly r).eval x.1 =
        (if hr : (r : ℕ) < M + 1 then (A_poly ⟨r.1, hr⟩).eval x.1 * f x.1 else 0) +
        (if hr : 0 < (r : ℕ) then (A_poly ⟨r.1 - 1, by omega⟩).eval x.1 * g x.1 else 0) := by
    intro x r
    have hxr := congr_fun (congr_fun hv_ker x) r
    change (if hr : (r : ℕ) < M + 1 then (A_poly ⟨r.1, hr⟩).eval x.1 * f x.1 else 0) +
        (if hr : 0 < (r : ℕ) then (A_poly ⟨r.1 - 1, by omega⟩).eval x.1 * g x.1 else 0) -
        (B_poly r).eval x.1 = 0 at hxr
    exact (sub_eq_zero.mp hxr).symm
  -- Prove `∃ j, A_poly j ≠ 0`.
  have hA_ne : ∃ j : Fin (M + 1), A_poly j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hv1 : v.1 = 0 := by
      funext j
      exact (polyFromCoeffsLt_eq_zero_iff _ _).mp (hall j)
    have hB0 : ∀ r : Fin (M + 2), B_poly r = 0 := by
      intro r
      apply eq_zero_of_eval_eq_zero_on_finset (S := D) (d := A - 1) (by
        have := hB_deg r; omega) (by omega)
      intro x hx
      have hxr := hker_eq ⟨x, hx⟩ r
      simp [hall] at hxr
      exact hxr
    have hv2 : v.2 = 0 := by
      funext r
      exact (polyFromCoeffsLt_eq_zero_iff _ _).mp (hB0 r)
    exact hv_ne (Prod.ext hv1 hv2)
  -- Prove the evaluation identity for all `x ∈ D` and `y : F`.
  have heval_id : ∀ x ∈ D, ∀ y : F,
      (∑ j : Fin (M + 1), (A_poly j).eval x * y ^ (j : ℕ)) * (f x + y * g x) =
        ∑ j : Fin (M + 2), (B_poly j).eval x * y ^ (j : ℕ) := by
    intro x hx y
    have hB_sum : ∑ r : Fin (M + 2), (B_poly r).eval x * y ^ (r : ℕ) =
        (∑ r : Fin (M + 2),
          (if hr : (r : ℕ) < M + 1 then (A_poly ⟨r.1, hr⟩).eval x * f x else 0) * y ^ (r : ℕ)) +
        (∑ r : Fin (M + 2),
          (if hr : 0 < (r : ℕ) then (A_poly ⟨r.1 - 1, by omega⟩).eval x * g x else 0) * y ^ (r : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [hker_eq ⟨x, hx⟩ r, add_mul]
    rw [hB_sum]
    have hsum1 : ∑ r : Fin (M + 2),
        (if hr : (r : ℕ) < M + 1 then (A_poly ⟨r.1, hr⟩).eval x * f x else 0) * y ^ (r : ℕ) =
        (∑ j : Fin (M + 1), (A_poly j).eval x * y ^ (j : ℕ)) * f x := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
        dite_false, zero_mul, add_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsum2 : ∑ r : Fin (M + 2),
        (if hr : 0 < (r : ℕ) then (A_poly ⟨r.1 - 1, by omega⟩).eval x * g x else 0) * y ^ (r : ℕ) =
        (∑ j : Fin (M + 1), (A_poly j).eval x * y ^ (j : ℕ)) * (y * g x) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
        Nat.succ_pos, Nat.add_sub_cancel, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring
    rw [hsum1, hsum2, ← mul_add]
  exact ⟨A_poly, B_poly, hA_deg, hB_deg, hA_ne, heval_id⟩

/-- **Step 2 (Polynomial Vanishing on Bad Combiners)**:
For any `P ∈ polyLe t` and `h ∈ polyLe d` with `A ≤ (agreeSet D (comb f g P) h).card`,
the interpolant satisfies the exact polynomial identity
`(∑ j, A_poly j * P ^ j) * h = ∑ j, B_poly j * P ^ j`. -/
lemma interpolant_identity_on_bad
    {D : Finset F} {d t A M : ℕ} {f g : F → F}
    {A_poly : Fin (M + 1) → Polynomial F} {B_poly : Fin (M + 2) → Polynomial F}
    (hdegA : ∀ j : Fin (M + 1), (A_poly j).natDegree ≤ A - 1 - d - t * (j : ℕ))
    (hdegB : ∀ j : Fin (M + 2), (B_poly j).natDegree ≤ A - 1 - t * (j : ℕ))
    (hA_geA : d + t * M + 1 ≤ A)
    (hA_geB : t * (M + 1) + 1 ≤ A)
    (heval : ∀ x ∈ D, ∀ y : F,
      (∑ j : Fin (M + 1), (A_poly j).eval x * y ^ (j : ℕ)) * (f x + y * g x) =
        ∑ j : Fin (M + 2), (B_poly j).eval x * y ^ (j : ℕ))
    {P h : Polynomial F} (hP : P ∈ polyLe (F := F) t) (hh : h ∈ polyLe (F := F) d)
    (hagree : A ≤ (agreeSet D (comb f g P) h).card) :
    (∑ j : Fin (M + 1), A_poly j * P ^ (j : ℕ)) * h =
      ∑ j : Fin (M + 2), B_poly j * P ^ (j : ℕ) := by
  rw [mem_polyLe] at hP hh
  set L : Polynomial F := (∑ j : Fin (M + 1), A_poly j * P ^ (j : ℕ)) * h
  set R : Polynomial F := ∑ j : Fin (M + 2), B_poly j * P ^ (j : ℕ)
  have hL_deg : L.natDegree ≤ A - 1 := by
    dsimp only [L]
    rw [Finset.sum_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    have h1 := hdegA j
    have h2 : (P ^ (j : ℕ)).natDegree ≤ (j : ℕ) * P.natDegree := Polynomial.natDegree_pow_le
    have hj : (j : ℕ) ≤ M := by omega
    have hmul : t * (j : ℕ) ≤ t * M := Nat.mul_le_mul_left t hj
    have hPmul : (j : ℕ) * P.natDegree ≤ t * (j : ℕ) := by
      calc (j : ℕ) * P.natDegree ≤ (j : ℕ) * t := Nat.mul_le_mul_left _ hP
      _ = t * (j : ℕ) := mul_comm _ _
    have h3 : (A_poly j * P ^ (j : ℕ) * h).natDegree ≤
        (A_poly j).natDegree + (P ^ (j : ℕ)).natDegree + h.natDegree :=
      le_trans Polynomial.natDegree_mul_le (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
    omega
  have hR_deg : R.natDegree ≤ A - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    have h1 := hdegB j
    have h2 : (P ^ (j : ℕ)).natDegree ≤ (j : ℕ) * P.natDegree := Polynomial.natDegree_pow_le
    have hj : (j : ℕ) ≤ M + 1 := by omega
    have hmul : t * (j : ℕ) ≤ t * (M + 1) := Nat.mul_le_mul_left t hj
    have hPmul : (j : ℕ) * P.natDegree ≤ t * (j : ℕ) := by
      calc (j : ℕ) * P.natDegree ≤ (j : ℕ) * t := Nat.mul_le_mul_left _ hP
      _ = t * (j : ℕ) := mul_comm _ _
    have h3 : (B_poly j * P ^ (j : ℕ)).natDegree ≤ (B_poly j).natDegree + (P ^ (j : ℕ)).natDegree :=
      Polynomial.natDegree_mul_le
    omega
  apply eq_of_eval_eq_on_finset (S := agreeSet D (comb f g P) h) hL_deg hR_deg (by omega)
  intro x hx
  rw [mem_agreeSet] at hx
  have hL_ev : L.eval x =
      (∑ j : Fin (M + 1), (A_poly j).eval x * (P.eval x) ^ (j : ℕ)) * h.eval x := by
    change (Polynomial.evalRingHom x) L = _
    simp only [L, map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom]
  have hR_ev : R.eval x = ∑ j : Fin (M + 2), (B_poly j).eval x * (P.eval x) ^ (j : ℕ) := by
    change (Polynomial.evalRingHom x) R = _
    simp only [R, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom]
  rw [hL_ev, hR_ev, ← hx.2]
  exact heval x hx.1 (P.eval x)

omit [Fintype F] in
/-- **Step 3 (Univariate Content Removal)**:
Given `A_poly, B_poly` with `∃ j, A_poly j ≠ 0`, dividing all coefficients by their
univariate GCD `G₀` yields primitive `Ã, B̃` with no common root `x ∈ F`, while preserving
the exact polynomial identity on all bad combiners. -/
theorem univariate_content_removal
    {M : ℕ}
    (A_poly : Fin (M + 1) → Polynomial F) (B_poly : Fin (M + 2) → Polynomial F)
    (hA_ne : ∃ j : Fin (M + 1), A_poly j ≠ 0) :
    ∃ (G₀ : Polynomial F) (A_prim : Fin (M + 1) → Polynomial F)
      (B_prim : Fin (M + 2) → Polynomial F),
      G₀ ≠ 0 ∧
      (∀ j : Fin (M + 1), A_poly j = G₀ * A_prim j) ∧
      (∀ j : Fin (M + 2), B_poly j = G₀ * B_prim j) ∧
      (∀ x : F, ¬ ((∀ j : Fin (M + 1), (A_prim j).eval x = 0) ∧
        (∀ j : Fin (M + 2), (B_prim j).eval x = 0))) := by
  classical
  let S_polys : Finset (Polynomial F) :=
    (Finset.univ.image A_poly) ∪ (Finset.univ.image B_poly)
  let G₀ : Polynomial F := S_polys.gcd id
  have hG₀_dvd_A : ∀ j : Fin (M + 1), G₀ ∣ A_poly j := fun j =>
    Finset.gcd_dvd (Finset.mem_union_left _ (Finset.mem_image_of_mem A_poly (Finset.mem_univ j)))
  have hG₀_dvd_B : ∀ j : Fin (M + 2), G₀ ∣ B_poly j := fun j =>
    Finset.gcd_dvd (Finset.mem_union_right _ (Finset.mem_image_of_mem B_poly (Finset.mem_univ j)))
  have hG₀_ne : G₀ ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hA_ne
    intro h0
    have hdvd := hG₀_dvd_A j₀
    rw [h0, zero_dvd_iff] at hdvd
    exact hj₀ hdvd
  let A_prim : Fin (M + 1) → Polynomial F := fun j => Classical.choose (hG₀_dvd_A j)
  let B_prim : Fin (M + 2) → Polynomial F := fun j => Classical.choose (hG₀_dvd_B j)
  have hA_fac : ∀ j : Fin (M + 1), A_poly j = G₀ * A_prim j := fun j =>
    Classical.choose_spec (hG₀_dvd_A j)
  have hB_fac : ∀ j : Fin (M + 2), B_poly j = G₀ * B_prim j := fun j =>
    Classical.choose_spec (hG₀_dvd_B j)
  refine ⟨G₀, A_prim, B_prim, hG₀_ne, hA_fac, hB_fac, ?_⟩
  intro x ⟨hAx, hBx⟩
  have hdvd_all : ∀ q ∈ S_polys, G₀ * (Polynomial.X - Polynomial.C x) ∣ q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqA | hqB
    · rcases Finset.mem_image.mp hqA with ⟨j, _, rfl⟩
      rw [hA_fac j]
      exact mul_dvd_mul_left G₀ (Polynomial.dvd_iff_isRoot.mpr (hAx j))
    · rcases Finset.mem_image.mp hqB with ⟨j, _, rfl⟩
      rw [hB_fac j]
      exact mul_dvd_mul_left G₀ (Polynomial.dvd_iff_isRoot.mpr (hBx j))
  have hdvd_G₀ : G₀ * (Polynomial.X - Polynomial.C x) ∣ G₀ :=
    Finset.dvd_gcd (fun q hq => hdvd_all q hq)
  rcases hdvd_G₀ with ⟨Q, hQ⟩
  have h1 : G₀ * 1 = G₀ * ((Polynomial.X - Polynomial.C x) * Q) := by
    calc
      G₀ * 1 = G₀ := mul_one G₀
      _ = G₀ * (Polynomial.X - Polynomial.C x) * Q := hQ
      _ = G₀ * ((Polynomial.X - Polynomial.C x) * Q) := by ring
  have hunit : (Polynomial.X - Polynomial.C x) * Q = 1 := (mul_left_cancel₀ hG₀_ne h1).symm
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero] at hunit
    exact zero_ne_one hunit
  have hdeg := congr_arg Polynomial.natDegree hunit
  rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hQ_ne, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_one] at hdeg
  omega

/-- **Step 4 (Persistent Set Split)**:
Given the primitive interpolant `(A_prim, B_prim)` from Steps 1–3, either:
- (Case 4a) `(badCombiners D d t A f g).card ≤ D.card.choose (t + 1) * (M + 1) ^ (t + 1)`, OR
- (Case 4b) there exist `S_pers ⊆ D` with `A - t ≤ S_pers.card`, a partition
  `badCombiners D d t A f g = B_bad ∪ B_good` with
  `B_bad.card ≤ D.card.choose (t + 1) * M ^ (t + 1)`, and a witness map `h : Polynomial F → Polynomial F`
  such that every `P ∈ B_good` satisfies `h P ∈ polyLe d`, `A ≤ (agreeSet D (comb f g P) (h P)).card`,
  and `S_pers.card - t ≤ (S_pers ∩ agreeSet D (comb f g P) (h P)).card`. -/
theorem persistent_set_split
    (D : Finset F) (d t A M : ℕ) (f g : F → F)
    (hdegA : d + t * M + 1 ≤ A)
    (hdegB : t * (M + 1) + 1 ≤ A)
    (hAn : A ≤ D.card)
    (hdim : D.card * (M + 2) < (M + 1) * (A - d) + (M + 2) * A - t * (M + 1) ^ 2) :
    (badCombiners D d t A f g).card ≤ D.card.choose (t + 1) * (M + 1) ^ (t + 1) ∨
    ∃ (S_pers : Finset F) (B_bad B_good : Finset (Polynomial F))
      (h : Polynomial F → Polynomial F),
      S_pers ⊆ D ∧
      A - t ≤ S_pers.card ∧
      badCombiners D d t A f g ⊆ B_bad ∪ B_good ∧
      B_bad.card ≤ D.card.choose (t + 1) * M ^ (t + 1) ∧
      B_good ⊆ badCombiners D d t A f g ∧
      (∀ P ∈ B_good, h P ∈ polyLe (F := F) d ∧ A ≤ (agreeSet D (comb f g P) (h P)).card ∧
        S_pers.card - t ≤ (S_pers ∩ agreeSet D (comb f g P) (h P)).card) := by
  classical
  obtain ⟨A_poly, B_poly, hA_deg, hB_deg, hA_ne, heval⟩ :=
    exists_interpolant D d t A M f g hdegA hdegB hAn hdim
  obtain ⟨G₀, A_prim, B_prim, hG₀_ne, hA_fac, hB_fac, hno_root⟩ :=
    univariate_content_removal A_poly B_poly hA_ne
  -- Witness choice map for bad combiners.
  let h : Polynomial F → Polynomial F := fun P =>
    if hP : P ∈ badCombiners D d t A f g then
      Classical.choose (mem_badCombiners.mp hP).2
    else 0
  have hh_wit : ∀ P ∈ badCombiners D d t A f g,
      h P ∈ polyLe (F := F) d ∧ A ≤ (agreeSet D (comb f g P) (h P)).card := by
    intro P hP
    simp only [h, hP, ↓reduceDIte]
    exact Classical.choose_spec (mem_badCombiners.mp hP).2
  -- Primitive polynomial identity for every `P ∈ badCombiners`.
  have hprim_id : ∀ P ∈ badCombiners D d t A f g,
      (∑ j : Fin (M + 1), A_prim j * P ^ (j : ℕ)) * h P =
        ∑ j : Fin (M + 2), B_prim j * P ^ (j : ℕ) := by
    intro P hP
    have hid := interpolant_identity_on_bad hA_deg hB_deg hdegA hdegB heval
      (mem_badCombiners.mp hP).1 (hh_wit P hP).1 (hh_wit P hP).2
    have hL : (∑ j : Fin (M + 1), A_poly j * P ^ (j : ℕ)) * h P =
        G₀ * ((∑ j : Fin (M + 1), A_prim j * P ^ (j : ℕ)) * h P) := by
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hA_fac j, mul_assoc]
    have hR : ∑ j : Fin (M + 2), B_poly j * P ^ (j : ℕ) =
        G₀ * (∑ j : Fin (M + 2), B_prim j * P ^ (j : ℕ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hB_fac j, mul_assoc]
    rw [hL, hR] at hid
    exact mul_left_cancel₀ hG₀_ne hid
  -- Define `A_eval x`, `B_eval x`, and `Φ x` as univariate polynomials in `Y`.
  let A_eval : F → Polynomial F := fun x =>
    ∑ j : Fin (M + 1), Polynomial.C ((A_prim j).eval x) * Polynomial.X ^ (j : ℕ)
  let B_eval : F → Polynomial F := fun x =>
    ∑ j : Fin (M + 2), Polynomial.C ((B_prim j).eval x) * Polynomial.X ^ (j : ℕ)
  let Φ : F → Polynomial F := fun x =>
    A_eval x * (Polynomial.C (f x) + Polynomial.X * Polynomial.C (g x)) - B_eval x
  have hA_eval_deg : ∀ x : F, (A_eval x).natDegree ≤ M := by
    intro x
    exact natDegree_polyFromCoeffs_le M (fun j => (A_prim j).eval x)
  have hB_eval_deg : ∀ x : F, (B_eval x).natDegree ≤ M + 1 := by
    intro x
    exact natDegree_polyFromCoeffs_le (M + 1) (fun j => (B_prim j).eval x)
  have hΦ_deg : ∀ x : F, (Φ x).natDegree ≤ M + 1 := by
    intro x
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (hB_eval_deg x))
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hlin : (Polynomial.C (f x) + Polynomial.X * Polynomial.C (g x)).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans Polynomial.natDegree_mul_le (by simp)
    have := hA_eval_deg x
    omega
  have hA_eval_ev : ∀ (x y : F),
      (A_eval x).eval y = ∑ j : Fin (M + 1), (A_prim j).eval x * y ^ (j : ℕ) := by
    intro x y
    change (Polynomial.evalRingHom y) (A_eval x) = _
    simp only [A_eval, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  have hB_eval_ev : ∀ (x y : F),
      (B_eval x).eval y = ∑ j : Fin (M + 2), (B_prim j).eval x * y ^ (j : ℕ) := by
    intro x y
    change (Polynomial.evalRingHom y) (B_eval x) = _
    simp only [B_eval, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  -- For every `P ∈ badCombiners` and every `x : F`, `(A_eval x).eval (P.eval x) * (h P).eval x = (B_eval x).eval (P.eval x)`.
  have hprim_ev : ∀ P ∈ badCombiners D d t A f g, ∀ x : F,
      (A_eval x).eval (P.eval x) * (h P).eval x = (B_eval x).eval (P.eval x) := by
    intro P hP x
    have hid := congr_arg (Polynomial.evalRingHom x) (hprim_id P hP)
    simp only [map_mul, map_sum, map_pow, Polynomial.coe_evalRingHom] at hid
    rw [hA_eval_ev, hB_eval_ev]
    exact hid
  -- Define persistent set `S_pers := {x ∈ D | Φ x = 0}`.
  let S_pers : Finset F := D.filter (fun x => Φ x = 0)
  by_cases hS_small : S_pers.card + (t + 1) ≤ A
  · -- Case 4a: `|S_pers| ≤ A - t - 1`.
    left
    have hsub : badCombiners D d t A f g ⊆ (polyLe (F := F) t).filter (fun P =>
        t + 1 ≤ ((D \ S_pers).filter (fun x => (Φ x).eval (P.eval x) = 0)).card) := by
      intro P hP
      rw [Finset.mem_filter]
      refine ⟨(mem_badCombiners.mp hP).1, ?_⟩
      set E := agreeSet D (comb f g P) (h P)
      have hE_card : A ≤ E.card := (hh_wit P hP).2
      have hE_sub : E \ S_pers ⊆ (D \ S_pers).filter (fun x => (Φ x).eval (P.eval x) = 0) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rw [Finset.mem_filter, Finset.mem_sdiff]
        refine ⟨⟨(mem_agreeSet.mp hx.1).1, hx.2⟩, ?_⟩
        have hxag : f x + P.eval x * g x = (h P).eval x := (mem_agreeSet.mp hx.1).2
        simp only [Φ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [hxag, hprim_ev P hP x, sub_self]
      have hsdiff : E.card - S_pers.card ≤ (E \ S_pers).card := Finset.le_card_sdiff S_pers E
      exact le_trans (by omega : t + 1 ≤ (E \ S_pers).card) (Finset.card_le_card hE_sub)
    calc
      (badCombiners D d t A f g).card
          ≤ ((polyLe (F := F) t).filter (fun P =>
              t + 1 ≤ ((D \ S_pers).filter (fun x => (Φ x).eval (P.eval x) = 0)).card)).card :=
            Finset.card_le_card hsub
      _ ≤ (D \ S_pers).card.choose (t + 1) * (M + 1) ^ (t + 1) := by
            apply card_polyLe_hit_ge_le t (M + 1) (D \ S_pers) Φ
            intro x hx
            rw [Finset.mem_sdiff] at hx
            refine ⟨?_, hΦ_deg x⟩
            intro hΦ0
            exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, hΦ0⟩)
      _ ≤ D.card.choose (t + 1) * (M + 1) ^ (t + 1) := by
            apply Nat.mul_le_mul_right
            exact Nat.choose_le_choose (t + 1) (Finset.card_le_card Finset.sdiff_subset)
  · -- Case 4b: `A - t ≤ |S_pers|`.
    right
    have hS_ge : A - t ≤ S_pers.card := by omega
    -- For every `x ∈ S_pers`, `A_eval x ≠ 0`.
    have hA_eval_ne : ∀ x ∈ S_pers, A_eval x ≠ 0 := by
      intro x hx hA0
      have hΦ0 : Φ x = 0 := (Finset.mem_filter.mp hx).2
      have hB0 : B_eval x = 0 := by
        dsimp only [Φ] at hΦ0
        rw [hA0, zero_mul, zero_sub, neg_eq_zero] at hΦ0
        exact hΦ0
      apply hno_root x
      constructor
      · intro j
        have hc := congr_arg (fun q => q.coeff (j : ℕ)) hA0
        have hce := coeff_polyFromCoeffs M (fun i => (A_prim i).eval x) (j : ℕ)
        change (polyFromCoeffs M (fun i => (A_prim i).eval x)).coeff (j : ℕ) = 0 at hc
        rw [hce] at hc
        simpa [j.isLt] using hc
      · intro j
        have hc := congr_arg (fun q => q.coeff (j : ℕ)) hB0
        have hce := coeff_polyFromCoeffs (M + 1) (fun i => (B_prim i).eval x) (j : ℕ)
        change (polyFromCoeffs (M + 1) (fun i => (B_prim i).eval x)).coeff (j : ℕ) = 0 at hc
        rw [hce] at hc
        simpa [j.isLt] using hc
    let B_bad : Finset (Polynomial F) :=
      (badCombiners D d t A f g).filter (fun P =>
        t + 1 ≤ (S_pers.filter (fun x => (A_eval x).eval (P.eval x) = 0)).card)
    let B_good : Finset (Polynomial F) := badCombiners D d t A f g \ B_bad
    refine ⟨S_pers, B_bad, B_good, h, Finset.filter_subset _ _, hS_ge, ?_, ?_,
      Finset.sdiff_subset, ?_⟩
    · intro P hP
      by_cases hPb : P ∈ B_bad
      · exact Finset.mem_union_left _ hPb
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hP, hPb⟩)
    · have hB_bad_sub : B_bad ⊆ (polyLe (F := F) t).filter (fun P =>
          t + 1 ≤ (S_pers.filter (fun x => (A_eval x).eval (P.eval x) = 0)).card) := by
        intro P hP
        rw [Finset.mem_filter] at hP ⊢
        exact ⟨(mem_badCombiners.mp hP.1).1, hP.2⟩
      calc
        B_bad.card ≤ ((polyLe (F := F) t).filter (fun P =>
            t + 1 ≤ (S_pers.filter (fun x => (A_eval x).eval (P.eval x) = 0)).card)).card :=
          Finset.card_le_card hB_bad_sub
        _ ≤ S_pers.card.choose (t + 1) * M ^ (t + 1) :=
          card_polyLe_hit_ge_le t M S_pers A_eval (fun x hx => ⟨hA_eval_ne x hx, hA_eval_deg x⟩)
        _ ≤ D.card.choose (t + 1) * M ^ (t + 1) := by
          apply Nat.mul_le_mul_right
          exact Nat.choose_le_choose (t + 1) (Finset.card_le_card (Finset.filter_subset _ _))
    · intro P hP
      have hP_bad : P ∈ badCombiners D d t A f g := (Finset.mem_sdiff.mp hP).1
      have hP_not : P ∉ B_bad := (Finset.mem_sdiff.mp hP).2
      refine ⟨(hh_wit P hP_bad).1, (hh_wit P hP_bad).2, ?_⟩
      have hzeros_le : (S_pers.filter (fun x => (A_eval x).eval (P.eval x) = 0)).card ≤ t := by
        by_contra hgt
        push Not at hgt
        exact hP_not (Finset.mem_filter.mpr ⟨hP_bad, hgt⟩)
      have hsub_ag : S_pers \ (S_pers.filter (fun x => (A_eval x).eval (P.eval x) = 0)) ⊆
          S_pers ∩ agreeSet D (comb f g P) (h P) := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hxS : x ∈ S_pers := hx.1
        have hAne : (A_eval x).eval (P.eval x) ≠ 0 :=
          fun h0 => hx.2 (Finset.mem_filter.mpr ⟨hxS, h0⟩)
        have hΦ0 : (Φ x).eval (P.eval x) = 0 := by
          rw [(Finset.mem_filter.mp hxS).2, Polynomial.eval_zero]
        simp only [Φ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X] at hΦ0
        have heq1 : (A_eval x).eval (P.eval x) * (f x + P.eval x * g x) =
            (B_eval x).eval (P.eval x) := sub_eq_zero.mp hΦ0
        have heq2 : (A_eval x).eval (P.eval x) * (f x + P.eval x * g x) =
            (A_eval x).eval (P.eval x) * (h P).eval x := heq1.trans (hprim_ev P hP_bad x).symm
        have hag : f x + P.eval x * g x = (h P).eval x := mul_left_cancel₀ hAne heq2
        rw [Finset.mem_inter, mem_agreeSet]
        exact ⟨hxS, (Finset.mem_filter.mp hxS).1, hag⟩
      have hcard_sdiff := Finset.le_card_sdiff
        (S_pers.filter (fun x => (A_eval x).eval (P.eval x) = 0)) S_pers
      exact le_trans (by omega : S_pers.card - t ≤
          (S_pers \ (S_pers.filter (fun x => (A_eval x).eval (P.eval x) = 0))).card)
        (Finset.card_le_card hsub_ag)

end TrivariateInterpolation

end PolyCombinerRSMCA
