import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Periods Bridge for Néron–Tate Heights and BSD Regulators

Exact algebraic period-membership engine showing that in any conjugation-closed subfield
`P₂ : Subfield ℂ` containing `ℚ`, `Complex.I`, the pure period field `K₀`, the logarithms
`log p` (periods of `H¹(𝔾_m, {1, p})`), and the relative curve periods of `H¹(C_σ \ |D|, |Z|)`
and `H¹(C_σ)`:

* `re_mem_of_conj_closed` and `im_mem_of_conj_closed`: `P₂` is closed under real and imaginary parts.
* `linear_solve_mem_of_det_ne_zero`: Cramer's rule over `P₂` — the unique solution to an
  invertible linear system `M c = r` with entries in `P₂` has all entries in `P₂`.
* `archimedean_height_mem_P2`: archimedean local Néron–Tate heights `λ_σ(D, Z)` lie in `P₂`.
* `neron_tate_height_mem_P2`: global Néron–Tate height pairings `⟨P, Q⟩_B` lie in `P₂`.
* `regulator_and_leading_term_mem_P2`: under Strong BSD, both the regulator `det(⟨P_a, P_b⟩_B)`
  and the leading term `L*(B, 1)` lie in `P₂`.
-/

set_option autoImplicit false

namespace JointLIndependence.PeriodsBridge

/-- A subfield of `ℂ` is conjugation-closed if it is stable under complex conjugation. -/
def ConjClosed (P : Subfield ℂ) : Prop :=
  ∀ z ∈ P, starRingEnd ℂ z ∈ P

/-- `Complex.I` is algebraic over `ℚ` (root of `X^2 + 1`). -/
lemma isAlgebraic_I : IsAlgebraic ℚ Complex.I := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have h0 := congrArg (Polynomial.eval (0 : ℚ)) h
    simp at h0
  · simp [Complex.I_sq]

/-- Any subfield of `ℂ` containing all algebraic numbers over `ℚ` contains `Complex.I`. -/
lemma I_mem_of_algebraic_mem {P : Subfield ℂ} (halg : ∀ z : ℂ, IsAlgebraic ℚ z → z ∈ P) :
    Complex.I ∈ P :=
  halg Complex.I isAlgebraic_I

/-- Any rational number coerced to `ℂ` lies in any subfield `P : Subfield ℂ`. -/
lemma ratCast_mem (P : Subfield ℂ) (q : ℚ) : (q : ℂ) ∈ P := by
  simp

/-- **Real part closure**: if `P : Subfield ℂ` is conjugation-closed, then
`z ∈ P → (z.re : ℂ) ∈ P`. -/
theorem re_mem_of_conj_closed {P : Subfield ℂ} (hconj : ConjClosed P)
    {z : ℂ} (hz : z ∈ P) : (z.re : ℂ) ∈ P := by
  have hsum : z + starRingEnd ℂ z = (2 : ℂ) * (z.re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hre : (z.re : ℂ) = (z + starRingEnd ℂ z) / (2 : ℂ) := by
    rw [hsum, mul_div_cancel_left₀ _ h2]
  rw [hre]
  exact P.div_mem (P.add_mem hz (hconj z hz)) (by simp)

/-- **Imaginary part closure (with `I`)**: if `P : Subfield ℂ` is conjugation-closed and
`Complex.I ∈ P`, then `z ∈ P → (z.im : ℂ) ∈ P`. -/
theorem im_mem_of_conj_closed {P : Subfield ℂ} (hconj : ConjClosed P) (hI : Complex.I ∈ P)
    {z : ℂ} (hz : z ∈ P) : (z.im : ℂ) ∈ P := by
  have hsub : z - starRingEnd ℂ z = (2 : ℂ) * (z.im : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have him : (z.im : ℂ) = (z - starRingEnd ℂ z) / ((2 : ℂ) * Complex.I) := by
    have : (z - starRingEnd ℂ z) = ((2 : ℂ) * Complex.I) * (z.im : ℂ) := by
      rw [hsub]; ring
    rw [this, mul_div_cancel_left₀ _ h2I]
  rw [him]
  have h2 : (2 : ℂ) ∈ P := by simp
  exact P.div_mem (P.sub_mem hz (hconj z hz)) (P.mul_mem h2 hI)

/-- Determinant of a matrix with entries in a subfield `P : Subfield ℂ` lies in `P`. -/
theorem det_mem_subfield {P : Subfield ℂ} {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : ∀ i j, M i j ∈ P) : M.det ∈ P := by
  let M' : Matrix n n P := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hmap : P.subtype.mapMatrix M' = M := by
    ext i j
    rfl
  rw [← hmap, ← RingHom.map_det]
  exact (M'.det).2

/-- Adjugate entries of a matrix with entries in `P : Subfield ℂ` lie in `P`. -/
theorem adjugate_mem_subfield {P : Subfield ℂ} {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : ∀ i j, M i j ∈ P) (i j : n) : M.adjugate i j ∈ P := by
  let M' : Matrix n n P := Matrix.of fun a b => ⟨M a b, hM a b⟩
  have hmap : P.subtype.mapMatrix M' = M := by
    ext a b
    rfl
  have hadj : P.subtype.mapMatrix M'.adjugate = M.adjugate := by
    rw [← hmap, RingHom.map_adjugate]
  have hentry : M.adjugate i j = (M'.adjugate i j : ℂ) := by
    rw [← hadj]
    rfl
  rw [hentry]
  exact (M'.adjugate i j).2

/-- **Cramer's rule over `P₂`**:
If an invertible linear system `M *ᵥ c = r` (`M.det ≠ 0`) has matrix entries `M i j ∈ P` and
right-hand side entries `r i ∈ P`, then every solution entry `c k` lies in `P`. -/
theorem linear_solve_mem_of_det_ne_zero {P : Subfield ℂ} {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {c r : n → ℂ}
    (hM : ∀ i j, M i j ∈ P)
    (hr : ∀ i, r i ∈ P)
    (hdet : M.det ≠ 0)
    (hsol : M.mulVec c = r) :
    ∀ k, c k ∈ P := by
  intro k
  have hmul : M.adjugate.mulVec r = M.det • c := by
    rw [← hsol, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hk : M.det * c k = (M.adjugate.mulVec r) k := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hmul k).symm
  have hck : c k = (M.adjugate.mulVec r) k / M.det := by
    rw [← hk, mul_div_cancel_left₀ _ hdet]
  rw [hck]
  refine P.div_mem ?_ (det_mem_subfield hM)
  change (∑ j, M.adjugate k j * r j) ∈ P
  exact P.sum_mem fun j _ => P.mul_mem (adjugate_mem_subfield hM k j) (hr j)

/-- Data for an archimedean local height `λ_σ(D, Z) = -Re(∫_γ η_D + ∑_{k=1}^g c_k ∫_γ α_k)`
arising from normalizing a differential of the third kind `ω_D = η_D + ∑_{k=1}^g c_k α_k`
by a real `2g × 2g` period-normalization linear system `M v = r` (solving for `Re c_k, Im c_k`). -/
structure ArchimedeanHeightData (P₂ : Subfield ℂ) (g : ℕ) where
  /-- Real and imaginary parts of the normalization coefficients `c_k = c_re k + I * c_im k`. -/
  c_re : Fin g → ℝ
  c_im : Fin g → ℝ
  /-- The `2g × 2g` period-normalization matrix (indexed by `Fin g ⊕ Fin g`). -/
  M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ
  /-- The right-hand side vector of the normalization system. -/
  r : Fin g ⊕ Fin g → ℂ
  M_mem : ∀ i j, M i j ∈ P₂
  r_mem : ∀ i, r i ∈ P₂
  det_ne_zero : M.det ≠ 0
  solves : M.mulVec (Sum.elim (fun k => (c_re k : ℂ)) (fun k => (c_im k : ℂ))) = r
  /-- Relative integral `∫_γ η_D ∈ P₂`. -/
  int_eta : ℂ
  int_eta_mem : int_eta ∈ P₂
  /-- Relative integrals `∫_γ α_k ∈ P₂`. -/
  int_alpha : Fin g → ℂ
  int_alpha_mem : ∀ k, int_alpha k ∈ P₂

/-- The complex normalization coefficients `c_k = c_re k + i · c_im k`. -/
noncomputable def ArchimedeanHeightData.coeff {P₂ : Subfield ℂ} {g : ℕ}
    (d : ArchimedeanHeightData P₂ g) (k : Fin g) : ℂ :=
  (d.c_re k : ℂ) + (d.c_im k : ℂ) * Complex.I

/-- The archimedean local height `λ_σ(D, Z) = -Re(∫_γ η_D + ∑_k c_k ∫_γ α_k)`. -/
noncomputable def ArchimedeanHeightData.localHeight {P₂ : Subfield ℂ} {g : ℕ}
    (d : ArchimedeanHeightData P₂ g) : ℝ :=
  -(d.int_eta + ∑ k : Fin g, d.coeff k * d.int_alpha k).re

/-- **Archimedean local height membership**:
For any normalized differential `ω_D = η_D + ∑_{k=1}^g c_k α_k` whose `2g × 2g` period
normalization system has entries in `P₂` and whose relative integrals `∫_γ η_D, ∫_γ α_k` lie in
`P₂`, the archimedean local height `λ_σ(D, Z)` lies in `P₂`. -/
theorem archimedean_height_mem_P2 {P₂ : Subfield ℂ}
    (hconj : ConjClosed P₂) (hI : Complex.I ∈ P₂)
    {g : ℕ} (d : ArchimedeanHeightData P₂ g) :
    (d.localHeight : ℂ) ∈ P₂ := by
  have hvec := linear_solve_mem_of_det_ne_zero d.M_mem d.r_mem d.det_ne_zero d.solves
  have hcoeff : ∀ k : Fin g, d.coeff k ∈ P₂ := by
    intro k
    have hre : (d.c_re k : ℂ) ∈ P₂ := hvec (Sum.inl k)
    have him : (d.c_im k : ℂ) ∈ P₂ := hvec (Sum.inr k)
    exact P₂.add_mem hre (P₂.mul_mem him hI)
  have hint : d.int_eta + ∑ k : Fin g, d.coeff k * d.int_alpha k ∈ P₂ :=
    P₂.add_mem d.int_eta_mem (P₂.sum_mem fun k _ => P₂.mul_mem (hcoeff k) (d.int_alpha_mem k))
  have hre_mem : ((d.int_eta + ∑ k : Fin g, d.coeff k * d.int_alpha k).re : ℂ) ∈ P₂ :=
    re_mem_of_conj_closed hconj hint
  simpa [ArchimedeanHeightData.localHeight] using P₂.neg_mem hre_mem

/-- Rational multiple of `log p` lies in `P₂` whenever `(log p : ℂ) ∈ P₂`. -/
theorem rat_mul_log_mem_P2 {P₂ : Subfield ℂ} {p : ℕ} (q : ℚ)
    (hlog : (Real.log p : ℂ) ∈ P₂) :
    (((q : ℝ) * Real.log p : ℝ) : ℂ) ∈ P₂ := by
  push_cast
  exact P₂.mul_mem (ratCast_mem P₂ q) hlog

/-- Decomposition of a global Néron–Tate height pairing `⟨P, Q⟩_B` into finite-place
`ℚ · log p_v` terms and archimedean local heights `λ_σ(D, Z)`. -/
structure NeronTateHeightData (P₂ : Subfield ℂ) where
  /-- Finite set of non-archimedean places contributing rational multiples of `log p_v`. -/
  FinPlace : Type
  [fintypeFin : Fintype FinPlace]
  q_fin : FinPlace → ℚ
  p_fin : FinPlace → ℕ
  log_mem : ∀ v, (Real.log (p_fin v) : ℂ) ∈ P₂
  /-- Finite set of archimedean places contributing rational multiples of `λ_σ(D, Z)`. -/
  ArchPlace : Type
  [fintypeArch : Fintype ArchPlace]
  q_arch : ArchPlace → ℚ
  g_arch : ArchPlace → ℕ
  arch_data : ∀ σ : ArchPlace, ArchimedeanHeightData P₂ (g_arch σ)

attribute [instance] NeronTateHeightData.fintypeFin NeronTateHeightData.fintypeArch

/-- The global Néron–Tate height pairing value `⟨P, Q⟩_B ∈ ℝ`. -/
noncomputable def NeronTateHeightData.height {P₂ : Subfield ℂ} (d : NeronTateHeightData P₂) : ℝ :=
  (∑ v : d.FinPlace, (d.q_fin v : ℝ) * Real.log (d.p_fin v)) +
    (∑ σ : d.ArchPlace, (d.q_arch σ : ℝ) * (d.arch_data σ).localHeight)

/-- **Global Néron–Tate height membership**:
Combining finite-place `ℚ · log p_v` contributions and archimedean local heights `λ_σ(D, Z)`
yields `⟨P, Q⟩_B ∈ P₂`. -/
theorem neron_tate_height_mem_P2 {P₂ : Subfield ℂ}
    (hconj : ConjClosed P₂) (hI : Complex.I ∈ P₂)
    (d : NeronTateHeightData P₂) :
    (d.height : ℂ) ∈ P₂ := by
  unfold NeronTateHeightData.height
  push_cast
  refine P₂.add_mem ?_ ?_
  · refine P₂.sum_mem fun v _ => ?_
    exact P₂.mul_mem (ratCast_mem P₂ (d.q_fin v)) (d.log_mem v)
  · refine P₂.sum_mem fun σ _ => ?_
    exact P₂.mul_mem (ratCast_mem P₂ (d.q_arch σ))
      (archimedean_height_mem_P2 hconj hI (d.arch_data σ))

/-- Strong BSD formula data for an abelian variety `B / K` of Mordell–Weil rank `r`:
`L*(B, 1) = q · Ω_B · det(⟨P_a, P_b⟩_B)` with `q ∈ ℚ`, `Ω_B ∈ K₀ ≤ P₂`, and each height pairing
entry `⟨P_a, P_b⟩_B` given by `NeronTateHeightData P₂`. -/
structure StrongBSDData (K₀ P₂ : Subfield ℂ) where
  rank : ℕ
  q : ℚ
  omega : ℂ
  omega_mem : omega ∈ K₀
  heightData : Fin rank → Fin rank → NeronTateHeightData P₂
  L_star : ℂ
  bsd_formula :
    L_star = (q : ℂ) * omega *
      ((Matrix.of fun a b => (heightData a b).height).det : ℂ)

/-- The Mordell–Weil regulator `R_B = det(⟨P_a, P_b⟩_B) ∈ ℝ`. -/
noncomputable def StrongBSDData.regulator {K₀ P₂ : Subfield ℂ}
    (d : StrongBSDData K₀ P₂) : ℝ :=
  (Matrix.of fun a b => (d.heightData a b).height).det

/-- **Regulator and BSD leading-term membership**:
For any abelian variety `B / K` satisfying Strong BSD `L*(B, 1) = q · Ω_B · det(⟨P_a, P_b⟩_B)`
with `Ω_B ∈ K₀ ≤ P₂`, BOTH the regulator `(R_B : ℂ)` and the leading term `L*(B, 1)` lie in `P₂`. -/
theorem regulator_and_leading_term_mem_P2 {K₀ P₂ : Subfield ℂ}
    (hK : K₀ ≤ P₂) (hconj : ConjClosed P₂) (hI : Complex.I ∈ P₂)
    (d : StrongBSDData K₀ P₂) :
    (d.regulator : ℂ) ∈ P₂ ∧ d.L_star ∈ P₂ := by
  have hreg : (d.regulator : ℂ) ∈ P₂ := by
    let H_real : Matrix (Fin d.rank) (Fin d.rank) ℝ :=
      Matrix.of fun a b => (d.heightData a b).height
    let H_complex : Matrix (Fin d.rank) (Fin d.rank) ℂ :=
      Matrix.of fun a b => ((d.heightData a b).height : ℂ)
    have hmap : Complex.ofRealHom.mapMatrix H_real = H_complex := by
      ext a b
      rfl
    have hdet_eq : (d.regulator : ℂ) = H_complex.det := by
      change Complex.ofRealHom H_real.det = H_complex.det
      rw [RingHom.map_det, hmap]
    rw [hdet_eq]
    refine det_mem_subfield fun a b => ?_
    exact neron_tate_height_mem_P2 hconj hI (d.heightData a b)
  have hL : d.L_star ∈ P₂ := by
    rw [d.bsd_formula]
    exact P₂.mul_mem (P₂.mul_mem (ratCast_mem P₂ d.q) (hK d.omega_mem)) hreg
  exact ⟨hreg, hL⟩

/-- Absolute value of a real element of `P : Subfield ℂ` lies in `P`. -/
lemma abs_mem_of_mem {P : Subfield ℂ} {x : ℝ} (hx : (x : ℂ) ∈ P) : ((|x| : ℝ) : ℂ) ∈ P := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · simpa using P.neg_mem hx

/-- Both the signed determinant `d.regulator` and its absolute value `|d.regulator|` lie in `P₂`. -/
theorem abs_regulator_mem_P2 {K₀ P₂ : Subfield ℂ}
    (hK : K₀ ≤ P₂) (hconj : ConjClosed P₂) (hI : Complex.I ∈ P₂)
    (d : StrongBSDData K₀ P₂) :
    ((|d.regulator| : ℝ) : ℂ) ∈ P₂ :=
  abs_mem_of_mem (regulator_and_leading_term_mem_P2 hK hconj hI d).1

end JointLIndependence.PeriodsBridge
