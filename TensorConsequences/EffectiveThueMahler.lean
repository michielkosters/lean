module

public import Mathlib
public import TensorConsequences.EffectiveGranvilleLangevin
public import TensorConsequences.EffectiveSzpiro

/-!
# Effective Thue–Mahler, Effective Thue, and Effective $S$-Integral Mordell

Assuming OpenAI's Effective `abc` bound (`EffectiveRoth.OAI.ExplicitABCBound`), we deduce:

1. **Effective Thue–Mahler Theorem (Mahler 1933 / Coates 1970)** (`effective_thue_mahler`,
   `effective_thue_mahler_factorization`, `thue_mahler_finite`):
   For every squarefree binary form $F(x, y) = \mathrm{homogEval}\ d\ f\ x\ y$ of degree $d \ge 3$
   (`f.natDegree = d ∨ f.natDegree = d - 1`), every nonzero $m \in \mathbb{Z}$, and every finite
   set of primes $S : \mathrm{Finset}\ \mathbb{N}$, every coprime $(x, y) \in \mathbb{Z}^2$ with
   $F(x, y) \neq 0$ whose prime divisors outside $|m|$ lie in $S$ satisfies the explicit bound
   $$\max(|x|, |y|) \le \mathrm{effectiveThueMahlerBound}(f, d, m, S).$$
   In particular, there are only finitely many such solutions, and at $S = \emptyset$ we obtain the
   **Effective Thue Theorem** (`effective_thue_theorem`, `thue_finite`).

2. **Effective Mordell & Baker–Coates $S$-Integral Points on $y^2 = x^3 + k$**
   (`effective_mordell_bound`, `mordell_finite`, `effective_mordell_S_integral`):
   - For every $k \in \mathbb{Z} \setminus \{0\}$ and $\varepsilon > 0$, every $(x, y) \in \mathbb{Z}^2$
     with $y^2 = x^3 + k$ satisfies $|x| \le \mathrm{mordellConst}(\varepsilon) \cdot |k|^{2 + \varepsilon}$,
     yielding finiteness of integer solutions (`mordell_finite`).
   - For $y^2 = x^3 + k \cdot u$ with $\gcd(x, y) = 1$ and every prime factor of $u > 0$ in $S$,
     $|x|$ is explicitly bounded in terms of $k, S, \varepsilon$ independently of $u$.
-/

@[expose] public section

noncomputable section

namespace TensorConsequences.EffectiveThueMahler

open Polynomial EffectiveRoth EffectiveRoth.OAI
open TensorConsequences.EffectiveGranvilleLangevin
open TensorConsequences.EffectiveSzpiro

/-! ## Section 1: Effective Thue–Mahler and Effective Thue's Theorem -/

/-- Product of all prime elements of `S : Finset ℕ`. -/
def primeProd (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S.filter Nat.Prime, p

lemma primeProd_pos (S : Finset ℕ) : 0 < primeProd S := by
  unfold primeProd
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma dvd_primeProd_of_mem {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) :
    p ∣ primeProd S := by
  unfold primeProd
  exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hpS, hp⟩)

/-- Explicit computable upper bound on `max |x| |y|` for coprime Thue–Mahler solutions to
`homogEval d f x y` with nonzero target `m` and prime set `S`. -/
def effectiveThueMahlerBound (f : Polynomial ℤ) (d : ℕ) (m : ℤ) (S : Finset ℕ) : ℝ :=
  (((m.natAbs : ℝ) * (primeProd S : ℝ)) / effectiveGLConst f d (1 / 2)) ^
    ((1 : ℝ) / ((d : ℝ) - 5 / 2))

lemma effectiveThueMahlerBound_nonneg (f : Polynomial ℤ) (d : ℕ) (m : ℤ) (S : Finset ℕ) :
    0 ≤ effectiveThueMahlerBound f d m S := by
  unfold effectiveThueMahlerBound
  exact Real.rpow_nonneg (div_nonneg (by positivity) (effectiveGLConst_pos f d (1 / 2)).le) _

/-- **Effective Thue–Mahler Theorem**:
Assuming `ExplicitABCBound`, for every squarefree binary form `homogEval d f x y` of degree `d ≥ 3`
(`f.natDegree = d ∨ f.natDegree = d - 1`), every nonzero `m : ℤ`, and every `S : Finset ℕ`,
any coprime `(x, y) : ℤ × ℤ` with `homogEval d f x y ≠ 0` whose prime divisors outside `m.natAbs`
lie in `S` satisfies `max x.natAbs y.natAbs ≤ effectiveThueMahlerBound f d m S`. -/
theorem effective_thue_mahler
    (hABC : ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d ∨ f.natDegree = d - 1)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (m : ℤ) (hm : m ≠ 0) (S : Finset ℕ) :
    ∀ (x y : ℤ), Nat.Coprime x.natAbs y.natAbs → homogEval d f x y ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ (homogEval d f x y).natAbs → p ∣ m.natAbs ∨ p ∈ S) →
      (max x.natAbs y.natAbs : ℝ) ≤ effectiveThueMahlerBound f d m S := by
  intro x y hcop hF_ne hprimes
  have hGL := effective_granville_langevin_general hABC f d hd hdeg hsq (1 / 2) (by norm_num)
    x y hcop hF_ne
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hrad_le : radical (homogEval d f x y).natAbs ≤ m.natAbs * primeProd S := by
    apply radical_le_of_prime_dvd (mul_pos hm_pos (primeProd_pos S))
    intro p hp hdvd
    rcases hprimes p hp hdvd with hpm | hpS
    · exact dvd_mul_of_dvd_left hpm _
    · exact dvd_mul_of_dvd_right (dvd_primeProd_of_mem hp hpS) _
  have hC_pos : 0 < effectiveGLConst f d (1 / 2) := effectiveGLConst_pos f d (1 / 2)
  have hexp_eq : (d : ℝ) - 2 - 1 / 2 = (d : ℝ) - 5 / 2 := by ring
  have hexp_pos : 0 < (d : ℝ) - 5 / 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hradR : (radical (homogEval d f x y).natAbs : ℝ) ≤ (m.natAbs : ℝ) * (primeProd S : ℝ) := by
    exact_mod_cast hrad_le
  have hpow_le : (max x.natAbs y.natAbs : ℝ) ^ ((d : ℝ) - 5 / 2) ≤
      ((m.natAbs : ℝ) * (primeProd S : ℝ)) / effectiveGLConst f d (1 / 2) := by
    rw [le_div_iff₀ hC_pos, mul_comm, ← hexp_eq]
    exact hGL.trans hradR
  have hinv : ((d : ℝ) - 5 / 2) * ((1 : ℝ) / ((d : ℝ) - 5 / 2)) = 1 :=
    mul_one_div_cancel hexp_pos.ne'
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le (show 0 ≤ (1 : ℝ) / ((d : ℝ) - 5 / 2) by positivity)
  rw [← Real.rpow_mul (by positivity), hinv, Real.rpow_one] at hrpow
  simpa [effectiveThueMahlerBound, Nat.cast_max] using hrpow

/-- Factorization form of the Effective Thue–Mahler Theorem for
`(homogEval d f x y).natAbs = m.natAbs * ∏ p ∈ S, p ^ z p` with `S` a finite set of primes. -/
theorem effective_thue_mahler_factorization
    (hABC : ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d ∨ f.natDegree = d - 1)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (m : ℤ) (hm : m ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ (x y : ℤ), Nat.Coprime x.natAbs y.natAbs → homogEval d f x y ≠ 0 →
      (∃ z : ℕ → ℕ, (homogEval d f x y).natAbs = m.natAbs * ∏ p ∈ S, p ^ z p) →
      (max x.natAbs y.natAbs : ℝ) ≤ effectiveThueMahlerBound f d m S := by
  intro x y hcop hF_ne ⟨z, hz⟩
  apply effective_thue_mahler hABC f d hd hdeg hsq m hm S x y hcop hF_ne
  intro p hp hdvd
  rw [hz] at hdvd
  rcases hp.dvd_mul.mp hdvd with hpm | hpS
  · exact Or.inl hpm
  · right
    have hex : ∃ q ∈ S, p ∣ q ^ z q := by
      clear hz hS hdvd
      induction S using Finset.induction with
      | empty => simp at hpS; exact absurd hpS hp.ne_one
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha] at hpS
        rcases hp.dvd_mul.mp hpS with hpa | hpT
        · exact ⟨a, Finset.mem_insert_self _ _, hpa⟩
        · obtain ⟨q, hqT, hq⟩ := ih hpT
          exact ⟨q, Finset.mem_insert_of_mem hqT, hq⟩
    obtain ⟨q, hqS, hpdvdq⟩ := hex
    have hq_prime := hS q hqS
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hpdvdq)
    exact hpq ▸ hqS

/-- **Finiteness of Coprime Thue–Mahler Solutions**. -/
theorem thue_mahler_finite
    (hABC : ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d ∨ f.natDegree = d - 1)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (m : ℤ) (hm : m ≠ 0) (S : Finset ℕ) :
    {xy : ℤ × ℤ | Nat.Coprime xy.1.natAbs xy.2.natAbs ∧ homogEval d f xy.1 xy.2 ≠ 0 ∧
      ∀ p : ℕ, p.Prime → p ∣ (homogEval d f xy.1 xy.2).natAbs → p ∣ m.natAbs ∨ p ∈ S}.Finite := by
  set B : ℤ := ⌈effectiveThueMahlerBound f d m S⌉
  refine ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset ?_
  intro ⟨x, y⟩ ⟨hcop, hne, hprimes⟩
  have hbd := effective_thue_mahler hABC f d hd hdeg hsq m hm S x y hcop hne hprimes
  have hx : (x.natAbs : ℝ) ≤ (B : ℝ) :=
    (le_trans (by exact_mod_cast le_max_left x.natAbs y.natAbs) hbd).trans (Int.le_ceil _)
  have hy : (y.natAbs : ℝ) ≤ (B : ℝ) :=
    (le_trans (by exact_mod_cast le_max_right x.natAbs y.natAbs) hbd).trans (Int.le_ceil _)
  have hx_abs : |x| ≤ B := by
    rw [Int.abs_eq_natAbs]
    exact Int.cast_le.mp (by simpa only [Int.cast_natCast] using hx)
  have hy_abs : |y| ≤ B := by
    rw [Int.abs_eq_natAbs]
    exact Int.cast_le.mp (by simpa only [Int.cast_natCast] using hy)
  exact ⟨abs_le.mp hx_abs, abs_le.mp hy_abs⟩

/-- Explicit computable upper bound for Thue's equation `homogEval d f x y = m`. -/
def effectiveThueBound (f : Polynomial ℤ) (d : ℕ) (m : ℤ) : ℝ :=
  effectiveThueMahlerBound f d m ∅

/-- **Effective Thue's Theorem** (`S = ∅` specialization of Effective Thue–Mahler). -/
theorem effective_thue_theorem
    (hABC : ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d ∨ f.natDegree = d - 1)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (m : ℤ) (hm : m ≠ 0) :
    ∀ (x y : ℤ), Nat.Coprime x.natAbs y.natAbs → homogEval d f x y = m →
      (max x.natAbs y.natAbs : ℝ) ≤ effectiveThueBound f d m := by
  intro x y hcop heq
  exact effective_thue_mahler hABC f d hd hdeg hsq m hm ∅ x y hcop (heq ▸ hm)
    (fun p _ hp => Or.inl (heq ▸ hp))

/-- **Finiteness of Coprime Thue Solutions**. -/
theorem thue_finite
    (hABC : ExplicitABCBound)
    (f : Polynomial ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : f.natDegree = d ∨ f.natDegree = d - 1)
    (hsq : Squarefree (f.map (Int.castRingHom ℚ)))
    (m : ℤ) (hm : m ≠ 0) :
    {xy : ℤ × ℤ | Nat.Coprime xy.1.natAbs xy.2.natAbs ∧ homogEval d f xy.1 xy.2 = m}.Finite := by
  refine (thue_mahler_finite hABC f d hd hdeg hsq m hm ∅).subset ?_
  intro ⟨x, y⟩ ⟨hcop, heq⟩
  exact ⟨hcop, heq ▸ hm, fun p _ hp => Or.inl (heq ▸ hp)⟩

/-! ## Section 2: Effective Mordell's Equation & Baker–Coates $S$-Integral Points -/

/-- Explicit constant `mordellConst ε ≥ 1` for Effective Mordell's Equation `y^2 = x^3 + k`. -/
def mordellConst (ε : ℝ) : ℝ :=
  (cutoff (szpiroDelta (3 * ε)) : ℝ) ^ ((12 + 5 * ε) / 6)

lemma one_le_mordellConst {ε : ℝ} (hε : 0 < ε) : (1 : ℝ) ≤ mordellConst ε := by
  unfold mordellConst
  exact Real.one_le_rpow (one_le_cutoff_real _) (by positivity)

private lemma mordell_rpow_algebra {M g R C ε : ℝ}
    (hM : 0 < M) (hg : 1 ≤ g) (hR : 0 < R) (hC : 1 ≤ C) (hε : 0 < ε)
    (hineq : M / g ≤ C * (M ^ ((5 : ℝ) / 6) * R) ^ (1 + szpiroDelta (3 * ε))) :
    M ≤ C ^ ((12 + 5 * ε) / 2) * (g * R) ^ (6 + 3 * ε) := by
  set ε' := 3 * ε
  set δ := szpiroDelta ε'
  set E : ℝ := (36 + 5 * ε') / 6
  set α : ℝ := 6 / (36 + 5 * ε')
  have hε' : 0 < ε' := by positivity
  have hδ : 0 < δ := szpiroDelta_pos hε'
  have hg_pos : 0 < g := by linarith
  have hE_eq : E = (12 + 5 * ε) / 2 := by simp only [E, ε']; ring
  have hexp_sum : (5 : ℝ) / 6 * (1 + δ) + α = 1 := by
    simp only [δ, α, szpiroDelta]; field_simp; ring
  have hexp_ratio : (1 + δ) * E = 6 + 3 * ε := by
    simp only [δ, E, ε', szpiroDelta]; field_simp; ring
  have hinv_α : α * E = 1 := by
    simp only [α, E]; field_simp
  have hM_mul : M ≤ g * C * R ^ (1 + δ) * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by
    have h1 : M ≤ g * (C * (M ^ ((5 : ℝ) / 6) * R) ^ (1 + δ)) :=
      (div_le_iff₀ hg_pos).mp hineq |>.trans_eq (by ring)
    have hsplit : (M ^ ((5 : ℝ) / 6) * R) ^ (1 + δ) =
        R ^ (1 + δ) * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by
      rw [mul_comm (M ^ ((5 : ℝ) / 6)) R, Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul hM.le]
    calc M ≤ g * (C * (M ^ ((5 : ℝ) / 6) * R) ^ (1 + δ)) := h1
      _ = g * C * R ^ (1 + δ) * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by rw [hsplit]; ring
  have hM_split : M = M ^ α * M ^ ((5 : ℝ) / 6 * (1 + δ)) := by
    rw [← Real.rpow_add hM, add_comm, hexp_sum, Real.rpow_one]
  have hMα : M ^ α ≤ g * C * R ^ (1 + δ) := by
    conv_lhs at hM_mul => rw [hM_split]
    exact le_of_mul_le_mul_right hM_mul (Real.rpow_pos_of_pos hM _)
  have hrhs := Real.rpow_le_rpow (by positivity) hMα (show 0 ≤ E by simp only [E]; positivity)
  rw [← Real.rpow_mul hM.le, hinv_α, Real.rpow_one] at hrhs
  have hrew : (g * C * R ^ (1 + δ)) ^ E = C ^ E * g ^ E * R ^ (6 + 3 * ε) := by
    rw [Real.mul_rpow (mul_nonneg hg_pos.le (by linarith)) (Real.rpow_nonneg hR.le _),
      Real.mul_rpow hg_pos.le (by linarith), ← Real.rpow_mul hR.le, hexp_ratio]
    ring
  have hgE : g ^ E ≤ g ^ (6 + 3 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hg (by simp only [E, ε']; linarith)
  calc M ≤ C ^ E * g ^ E * R ^ (6 + 3 * ε) := hrhs.trans_eq hrew
    _ ≤ C ^ E * g ^ (6 + 3 * ε) * R ^ (6 + 3 * ε) := by gcongr
    _ = C ^ ((12 + 5 * ε) / 2) * (g * R) ^ (6 + 3 * ε) := by
        rw [hE_eq, mul_assoc, ← Real.mul_rpow hg_pos.le hR.le]

private lemma mordell_general_bound
    (hABC : ExplicitABCBound)
    {ε : ℝ} (hε : 0 < ε)
    {x y K : ℤ} (hK : K ≠ 0) (heq : y ^ 2 = x ^ 3 + K)
    {R : ℕ} (hR : 0 < R)
    (hR_dvd : ∀ p : ℕ, p.Prime → p ∣ K.natAbs / Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) → p ∣ R) :
    (x.natAbs : ℝ) ≤
      mordellConst ε * ((Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) : ℝ) * (R : ℝ)) ^ (2 + ε) := by
  set g := Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2)
  have hC1 : (1 : ℝ) ≤ mordellConst ε := one_le_mordellConst hε
  by_cases hx : x = 0
  · simp only [hx, Int.natAbs_zero, Nat.cast_zero]
    positivity
  · by_cases hy : y = 0
    · have hK_eq : x.natAbs ^ 3 = K.natAbs := by
        have h : x ^ 3 = -K := by linarith [show y ^ 2 = 0 by simp [hy]]
        have := congr_arg Int.natAbs h
        simpa [Int.natAbs_pow, Int.natAbs_neg] using this
      have hg_eq : g = K.natAbs := by simp [g, hy, hK_eq]
      have hgR_ge1 : (1 : ℝ) ≤ (g : ℝ) * (R : ℝ) := by
        have : 1 ≤ g * R := mul_pos (hg_eq ▸ Int.natAbs_pos.mpr hK) hR
        exact_mod_cast this
      have hx_le_gR : (x.natAbs : ℝ) ≤ (g : ℝ) * (R : ℝ) := by
        have hnat : x.natAbs ≤ g * R :=
          calc x.natAbs ≤ x.natAbs ^ 3 := Nat.le_self_pow (by decide) _
            _ = g := hK_eq.trans hg_eq.symm
            _ ≤ g * R := Nat.le_mul_of_pos_right g hR
        exact_mod_cast hnat
      calc (x.natAbs : ℝ) ≤ (g : ℝ) * (R : ℝ) := hx_le_gR
        _ = ((g : ℝ) * (R : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((g : ℝ) * (R : ℝ)) ^ (2 + ε) := Real.rpow_le_rpow_of_exponent_le hgR_ge1 (by linarith)
        _ ≤ mordellConst ε * ((g : ℝ) * (R : ℝ)) ^ (2 + ε) :=
            le_mul_of_one_le_left (by positivity) hC1
    · have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (pow_pos (Int.natAbs_pos.mpr hx) 3)
      have hg_z : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
      have hgx_nat : g ∣ x.natAbs ^ 3 := Nat.gcd_dvd_left _ _
      have hgy_nat : g ∣ y.natAbs ^ 2 := Nat.gcd_dvd_right _ _
      have hgK_nat : g ∣ K.natAbs := by
        have hgx : (g : ℤ) ∣ x ^ 3 := by
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]; exact hgx_nat
        have hgy : (g : ℤ) ∣ y ^ 2 := by
          rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]; exact hgy_nat
        have hgK : (g : ℤ) ∣ K := by
          rw [show K = y ^ 2 - x ^ 3 by linarith]
          exact dvd_sub hgy hgx
        rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hgK
      set x' := x ^ 3 / (g : ℤ)
      set y' := -(y ^ 2) / (g : ℤ)
      set z' := (-K) / (g : ℤ)
      have hgx : (g : ℤ) * x' = x ^ 3 :=
        Int.mul_ediv_cancel' (by rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]; exact hgx_nat)
      have hgy : (g : ℤ) * y' = -(y ^ 2) :=
        Int.mul_ediv_cancel' (by rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_pow]; exact hgy_nat)
      have hgz : (g : ℤ) * z' = -K :=
        Int.mul_ediv_cancel' (by rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_neg]; exact hgK_nat)
      have hx'0 : x' ≠ 0 := fun h => by rw [h, mul_zero] at hgx; exact pow_ne_zero 3 hx hgx.symm
      have hy'0 : y' ≠ 0 := fun h => by rw [h, mul_zero] at hgy; exact neg_ne_zero.mpr (pow_ne_zero 2 hy) hgy.symm
      have hz'0 : z' ≠ 0 := fun h => by rw [h, mul_zero] at hgz; exact neg_ne_zero.mpr hK hgz.symm
      have hsum : x' + y' = z' := by
        apply mul_left_cancel₀ hg_z
        rw [mul_add, hgx, hgy, hgz]; linarith
      have hx'_abs : x'.natAbs = x.natAbs ^ 3 / g := by
        have h : g * x'.natAbs = x.natAbs ^ 3 := by
          simpa [Int.natAbs_mul, Int.natAbs_pow] using congr_arg Int.natAbs hgx
        exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h
      have hy'_abs : y'.natAbs = y.natAbs ^ 2 / g := by
        have h : g * y'.natAbs = y.natAbs ^ 2 := by
          simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using congr_arg Int.natAbs hgy
        exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h
      have hz'_abs : z'.natAbs = K.natAbs / g := by
        have h : g * z'.natAbs = K.natAbs := by
          simpa [Int.natAbs_mul, Int.natAbs_neg] using congr_arg Int.natAbs hgz
        exact Nat.eq_div_of_mul_eq_right hg_pos.ne' h
      have hcop : Nat.Coprime x'.natAbs y'.natAbs := by
        rw [hx'_abs, hy'_abs]; exact Nat.coprime_div_gcd_div_gcd hg_pos
      set M := max (x.natAbs ^ 3) (max (y.natAbs ^ 2) K.natAbs)
      have hM_eq : M = g * max x'.natAbs (max y'.natAbs z'.natAbs) := by
        have h1 : x.natAbs ^ 3 = g * x'.natAbs := (Nat.mul_div_cancel' hgx_nat).symm.trans (by rw [hx'_abs])
        have h2 : y.natAbs ^ 2 = g * y'.natAbs := (Nat.mul_div_cancel' hgy_nat).symm.trans (by rw [hy'_abs])
        have h3 : K.natAbs = g * z'.natAbs := (Nat.mul_div_cancel' hgK_nat).symm.trans (by rw [hz'_abs])
        dsimp only [M]; rw [h1, h2, h3, ← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left]
      have hM_div : (M : ℝ) / (g : ℝ) = (max x'.natAbs (max y'.natAbs z'.natAbs) : ℝ) := by
        rw [hM_eq, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
        simp only [Nat.cast_max]
      have habc := signed_abc_nat hABC (szpiroDelta_pos (show 0 < 3 * ε by positivity))
        hx'0 hy'0 hz'0 hsum hcop
      have hrad_le : radical (x'.natAbs * y'.natAbs * z'.natAbs) ≤ x.natAbs * y.natAbs * R := by
        apply radical_le_of_prime_dvd (mul_pos (mul_pos (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)) hR)
        intro p hp hdvd
        rcases hp.dvd_mul.mp hdvd with hxy | hz
        · rcases hp.dvd_mul.mp hxy with hx' | hy'
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (hp.dvd_of_dvd_pow (hx'.trans (hx'_abs ▸ Nat.div_dvd_of_dvd hgx_nat))) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
              (hp.dvd_of_dvd_pow (hy'.trans (hy'_abs ▸ Nat.div_dvd_of_dvd hgy_nat))) _) _
        · exact dvd_mul_of_dvd_right (hR_dvd p hp (hz'_abs ▸ hz)) _
      have hM_pos_nat : 0 < M := lt_of_lt_of_le (Int.natAbs_pos.mpr hK) ((le_max_right _ _).trans (le_max_right _ _))
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos_nat
      have hxy_le : (x.natAbs : ℝ) * (y.natAbs : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 6) := by
        have hx3 : (x.natAbs : ℝ) ^ (3 : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (le_max_left (x.natAbs ^ 3) (max (y.natAbs ^ 2) K.natAbs))
        have hy2 : (y.natAbs : ℝ) ^ (2 : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast ((le_max_left (y.natAbs ^ 2) K.natAbs).trans (le_max_right _ _))
        have h1 : (x.natAbs : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := by
          have := Real.rpow_le_rpow (by positivity) hx3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rwa [← Real.rpow_mul (Nat.cast_nonneg _), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at this
        have h2 : (y.natAbs : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
          have := Real.rpow_le_rpow (by positivity) hy2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.rpow_mul (Nat.cast_nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at this
        calc (x.natAbs : ℝ) * (y.natAbs : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
          _ = (M : ℝ) ^ ((5 : ℝ) / 6) := by rw [← Real.rpow_add hM_pos]; norm_num
      have hrad_r : (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ) ≤ (M : ℝ) ^ ((5 : ℝ) / 6) * (R : ℝ) :=
        calc (radical (x'.natAbs * y'.natAbs * z'.natAbs) : ℝ)
            ≤ (x.natAbs : ℝ) * (y.natAbs : ℝ) * (R : ℝ) := by exact_mod_cast hrad_le
          _ ≤ (M : ℝ) ^ ((5 : ℝ) / 6) * (R : ℝ) := by gcongr
      have h1δ : 0 ≤ 1 + szpiroDelta (3 * ε) := by have := szpiroDelta_pos (show 0 < 3 * ε by positivity); linarith
      have hineq : (M : ℝ) / (g : ℝ) ≤ (cutoff (szpiroDelta (3 * ε)) : ℝ) *
          ((M : ℝ) ^ ((5 : ℝ) / 6) * (R : ℝ)) ^ (1 + szpiroDelta (3 * ε)) := by
        rw [hM_div]
        exact habc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r h1δ)
          (Nat.cast_nonneg _))
      have hM_bound := mordell_rpow_algebra hM_pos (by exact_mod_cast hg_pos) (by exact_mod_cast hR)
        (one_le_cutoff_real _) hε hineq
      have hx_cube : (x.natAbs : ℝ) ^ (3 : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (le_max_left (x.natAbs ^ 3) (max (y.natAbs ^ 2) K.natAbs))
      have hx_le := Real.rpow_le_rpow (by positivity) (hx_cube.trans hM_bound) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hx_le
      have hrhs_eq : (cutoff (szpiroDelta (3 * ε)) : ℝ) ^ ((12 + 5 * ε) / 2) * ((g : ℝ) * (R : ℝ)) ^ (6 + 3 * ε) =
          (mordellConst ε * ((g : ℝ) * (R : ℝ)) ^ (2 + ε)) ^ (3 : ℝ) := by
        unfold mordellConst
        conv_rhs =>
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (by positivity)]
        rw [show ((12 + 5 * ε) / 6) * 3 = (12 + 5 * ε) / 2 by ring,
          show (2 + ε) * 3 = 6 + 3 * ε by ring]
      rw [hrhs_eq, ← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hx_le
      exact hx_le

/-- **Effective Mordell's Equation Bound**:
Assuming `ExplicitABCBound`, for every `k ≠ 0` and `ε > 0`, every integer solution `(x, y)` to
`y ^ 2 = x ^ 3 + k` satisfies `(x.natAbs : ℝ) ≤ mordellConst ε * (k.natAbs : ℝ) ^ (2 + ε)`. -/
theorem effective_mordell_bound
    (hABC : ExplicitABCBound)
    {k : ℤ} (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ (x y : ℤ), y ^ 2 = x ^ 3 + k →
      (x.natAbs : ℝ) ≤ mordellConst ε * (k.natAbs : ℝ) ^ (2 + ε) := by
  intro x y heq
  set g := Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2)
  have hgk : g ∣ k.natAbs := by
    have hgx : (g : ℤ) ∣ x ^ 3 := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]; exact Nat.gcd_dvd_left _ _
    have hgy : (g : ℤ) ∣ y ^ 2 := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_pow]; exact Nat.gcd_dvd_right _ _
    have hk_dvd : (g : ℤ) ∣ k := by rw [show k = y ^ 2 - x ^ 3 by linarith]; exact dvd_sub hgy hgx
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hk_dvd
  have hR_pos : 0 < k.natAbs / g :=
    Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hk) hgk)
      (Nat.pos_of_ne_zero fun hg0 => by simp [hg0] at hgk; exact hk hgk)
  have hbd := mordell_general_bound hABC hε hk heq hR_pos (fun _ _ h => h)
  have hgR : (g : ℝ) * ((k.natAbs / g : ℕ) : ℝ) = (k.natAbs : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hgk
  simpa [g, hgR] using hbd

/-- **Finiteness of Integer Solutions to Mordell's Equation** `y ^ 2 = x ^ 3 + k` (`k ≠ 0`). -/
theorem mordell_finite
    (hABC : ExplicitABCBound)
    {k : ℤ} (hk : k ≠ 0) :
    {xy : ℤ × ℤ | xy.2 ^ 2 = xy.1 ^ 3 + k}.Finite := by
  set Bx : ℤ := ⌈mordellConst 1 * (k.natAbs : ℝ) ^ (3 : ℝ)⌉
  have hBx_nonneg : 0 ≤ Bx := by
    apply Int.ceil_nonneg
    have := one_le_mordellConst (show (0 : ℝ) < 1 by norm_num)
    positivity
  set By : ℤ := Bx ^ 3 + |k|
  refine ((Set.finite_Icc (-Bx) Bx).prod (Set.finite_Icc (-By) By)).subset ?_
  intro ⟨x, y⟩ heq
  have hx_bd := effective_mordell_bound hABC hk (show (0 : ℝ) < 1 by norm_num) x y heq
  have hx_real : (x.natAbs : ℝ) ≤ (Bx : ℝ) := by
    calc (x.natAbs : ℝ) ≤ mordellConst 1 * (k.natAbs : ℝ) ^ (2 + (1 : ℝ)) := hx_bd
      _ = mordellConst 1 * (k.natAbs : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (Bx : ℝ) := Int.le_ceil _
  have hx_abs : |x| ≤ Bx := by
    rw [Int.abs_eq_natAbs]
    exact Int.cast_le.mp (by simpa only [Int.cast_natCast] using hx_real)
  have hBy_pos : 0 ≤ By := by positivity
  have hy_sq : y ^ 2 ≤ By ^ 2 := by
    have hx3_abs : |x ^ 3| ≤ Bx ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 3
    have h2 : y ^ 2 ≤ By := by
      calc y ^ 2 = x ^ 3 + k := heq
        _ ≤ |x ^ 3| + |k| := add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ Bx ^ 3 + |k| := by linarith
    calc y ^ 2 ≤ By := h2
      _ ≤ By * By := by
          by_cases hBy0 : By = 0
          · simp [hBy0]
          · have hBy1 : 1 ≤ By := by omega
            exact le_mul_of_one_le_right hBy_pos hBy1
      _ = By ^ 2 := (sq By).symm
  have hy_abs : |y| ≤ By := by
    have hsq := sq_le_sq.mp hy_sq
    rwa [abs_of_nonneg hBy_pos] at hsq
  exact ⟨abs_le.mp hx_abs, abs_le.mp hy_abs⟩

/-- Explicit bound for $S$-integral points on Mordell's curve (`y^2 = x^3 + k * u`). -/
def mordellSIntegralBound (k : ℤ) (S : Finset ℕ) (ε : ℝ) : ℝ :=
  mordellConst ε * ((radical k.natAbs : ℝ) * (primeProd S : ℝ)) ^ (2 + ε)

/-- **Effective Baker–Coates $S$-Integral Bound on Mordell's Curve**:
Assuming `ExplicitABCBound`, for every nonzero `k : ℤ`, every finite set `S : Finset ℕ`,
and every `ε > 0`, any coprime `(x, y) : ℤ × ℤ` and `u : ℕ` (`0 < u`) with all prime factors of
`u` in `S` satisfying `y ^ 2 = x ^ 3 + k * (u : ℤ)` obeys
`(x.natAbs : ℝ) ≤ mordellSIntegralBound k S ε` (independently of `u`). -/
theorem effective_mordell_S_integral
    (hABC : ExplicitABCBound)
    {k : ℤ} (hk : k ≠ 0) (S : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ (x y : ℤ) (u : ℕ), 0 < u → Nat.Coprime x.natAbs y.natAbs →
      (∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) →
      y ^ 2 = x ^ 3 + k * (u : ℤ) →
      (x.natAbs : ℝ) ≤ mordellSIntegralBound k S ε := by
  intro x y u hu hcop huS heq
  have hg1 : Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) = 1 := (hcop.pow 3 2).gcd_eq_one
  have hK_ne : k * (u : ℤ) ≠ 0 := mul_ne_zero hk (Int.natCast_ne_zero.mpr hu.ne')
  have hR_pos : 0 < radical k.natAbs * primeProd S := mul_pos (radical_pos _) (primeProd_pos S)
  have hbd := mordell_general_bound hABC hε hK_ne heq hR_pos (fun p hp hdvd => by
    rw [hg1, Nat.div_one, Int.natAbs_mul, Int.natAbs_natCast] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpk | hpu
    · exact dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpk, Int.natAbs_ne_zero.mpr hk⟩)) _
    · exact dvd_mul_of_dvd_right (dvd_primeProd_of_mem hp (huS p hp hpu)) _)
  simpa [mordellSIntegralBound, hg1] using hbd

end TensorConsequences.EffectiveThueMahler

end
