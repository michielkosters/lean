import Mathlib

/-!
# Elementary Cauchy–Schwarz + $M_2$-Poisson Proof (`StableTheta.ElementaryProof`)

This standalone module formalizes the 5-line Cauchy–Schwarz lower bound on the
second moment $M_2$ at a critical point with negative-semidefinite directional
Hessian, together with the unconditional algebraic contradictions for:
- $n = 5$, all $t \in [1, \frac{7}{2\pi}]$ (`contradiction_n5`),
- $n = 6$, all $t \in [1, \frac{8}{2\pi}]$ (`contradiction_n6`),
- $n = 7$, all $t \in [1, \frac{9}{2\pi}]$ (`contradiction_n7`),
- $n = 8$, $t = 1$ (`contradiction_n8_t1`).

All proofs are 100% self-contained and use only standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace StableTheta.ElementaryProof

open scoped BigOperators

/-! ### Part 1: Abstract 1-Line Cauchy–Schwarz Lower Bound on $M_2$ -/

/-- Weighted Cauchy–Schwarz for nonnegative summable weights:
$(\sum_i p_i u_i)^2 \le (\sum_i p_i)(\sum_i p_i u_i^2)$. -/
lemma sq_tsum_mul_le_tsum_mul_tsum_sq {ι : Type*} {p u : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hp_sum : Summable p)
    (hpu_sum : Summable (fun i => p i * u i))
    (hpu2_sum : Summable (fun i => p i * u i ^ 2)) :
    (∑' i, p i * u i) ^ 2 ≤ (∑' i, p i) * (∑' i, p i * u i ^ 2) := by
  set P := ∑' i, p i
  set U := ∑' i, p i * u i
  set Q := ∑' i, p i * u i ^ 2
  have hP : 0 ≤ P := tsum_nonneg hp
  have hQ : 0 ≤ Q := tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
  have hquad : ∀ c : ℝ, 0 ≤ Q - 2 * c * U + c ^ 2 * P := by
    intro c
    have hnn : 0 ≤ ∑' i, p i * (u i - c) ^ 2 :=
      tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
    have heq : ∑' i, p i * (u i - c) ^ 2 = Q - 2 * c * U + c ^ 2 * P := by
      have h1 : (fun i => p i * (u i - c) ^ 2) =
          (fun i => (p i * u i ^ 2 - 2 * c * (p i * u i)) + c ^ 2 * p i) := by
        ext i; ring
      rw [h1, (hpu2_sum.sub (hpu_sum.mul_left (2 * c))).tsum_add (hp_sum.mul_left (c ^ 2)),
        hpu2_sum.tsum_sub (hpu_sum.mul_left (2 * c)), tsum_mul_left, tsum_mul_left]
    linarith
  by_cases hP0 : P = 0
  · have h0 : ∀ c : ℝ, 0 ≤ Q - 2 * c * U := by
      intro c; specialize hquad c; rw [hP0] at hquad; linarith
    have hU0 : U = 0 := by
      by_contra hne
      specialize h0 ((Q + 1) / (2 * U))
      have : 2 * ((Q + 1) / (2 * U)) * U = Q + 1 := by field_simp
      linarith
    rw [hU0, hP0]; norm_num
  · have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
    have h1 := hquad (U / P)
    have h2 : Q - 2 * (U / P) * U + (U / P) ^ 2 * P = Q - U ^ 2 / P := by
      field_simp; ring
    rw [h2] at h1
    have h3 : U ^ 2 / P ≤ Q := by linarith
    have h4 := (div_le_iff₀ hPpos).mp h3
    linarith

/-- **Abstract 1-line Cauchy–Schwarz Lower Bound (`M2_lower_of_critical_hessian`)**:
Given $n \ge 2$, $t > 0$, $L \ge 1$, $S > a_0 := 2 e^{-\pi t L^2}$, $M_2 \in \mathbb{R}$,
and a summable family of remaining nonzero lattice terms `(p, u)` with total weight
$\sum_i p_i = S - a_0$, criticality $a_0 u_0 + \sum_i p_i u_i = 0$
(where $u_0 = \frac{n-1}{n} \pi t L^2$), and directional Hessian
$a_0 u_0^2 + \sum_i p_i u_i^2 \le \frac{n-1}{n^2} M_2$:
$$(n - 1) (\pi t L^2)^2 \left(a_0 + \frac{a_0^2}{S - a_0}\right) \le M_2.$$ -/
theorem M2_lower_of_critical_hessian
    {ι : Type*} (n : ℕ) (hn : 2 ≤ n) (t L S M2 : ℝ)
    (hS : 2 * Real.exp (-Real.pi * t * L ^ 2) < S)
    (p u : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hp_sum : Summable p)
    (hpu_sum : Summable (fun i => p i * u i))
    (hpu2_sum : Summable (fun i => p i * u i ^ 2))
    (hp_tot : ∑' i, p i = S - 2 * Real.exp (-Real.pi * t * L ^ 2))
    (hcrit : 2 * Real.exp (-Real.pi * t * L ^ 2) * (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) +
      ∑' i, p i * u i = 0)
    (hhess : 2 * Real.exp (-Real.pi * t * L ^ 2) *
        (((n : ℝ) - 1) / (n : ℝ) * (Real.pi * t * L ^ 2)) ^ 2 +
      ∑' i, p i * u i ^ 2 ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 * M2) :
    ((n : ℝ) - 1) * (Real.pi * t * L ^ 2) ^ 2 *
      (2 * Real.exp (-Real.pi * t * L ^ 2) +
        (2 * Real.exp (-Real.pi * t * L ^ 2)) ^ 2 /
          (S - 2 * Real.exp (-Real.pi * t * L ^ 2))) ≤ M2 := by
  set a0 := 2 * Real.exp (-Real.pi * t * L ^ 2)
  set x := Real.pi * t * L ^ 2
  set u0 := ((n : ℝ) - 1) / (n : ℝ) * x
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hSa0 : 0 < S - a0 := sub_pos.mpr hS
  have hcs := sq_tsum_mul_le_tsum_mul_tsum_sq hp hp_sum hpu_sum hpu2_sum
  rw [hp_tot] at hcs
  have hU : ∑' i, p i * u i = -(a0 * u0) := by linarith
  rw [hU, neg_sq] at hcs
  have hQ_lb : (a0 * u0) ^ 2 / (S - a0) ≤ ∑' i, p i * u i ^ 2 :=
    (div_le_iff₀ hSa0).mpr (by linarith)
  have hcomb : u0 ^ 2 * (a0 + a0 ^ 2 / (S - a0)) ≤ ((n : ℝ) - 1) / (n : ℝ) ^ 2 * M2 := by
    have heq : u0 ^ 2 * (a0 + a0 ^ 2 / (S - a0)) = a0 * u0 ^ 2 + (a0 * u0) ^ 2 / (S - a0) := by
      ring
    linarith
  have hfactor : ((n : ℝ) - 1) / (n : ℝ) ^ 2 *
      (((n : ℝ) - 1) * x ^ 2 * (a0 + a0 ^ 2 / (S - a0))) =
      u0 ^ 2 * (a0 + a0 ^ 2 / (S - a0)) := by
    simp only [u0]; ring
  rw [← hfactor] at hcomb
  have hcoeff_pos : 0 < ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    apply div_pos <;> nlinarith
  exact le_of_mul_le_mul_left hcomb hcoeff_pos


/-! ### Part 2: Elementary Analytic Helpers & Kernel-Reducible Rationals -/

/-- For $2 \le a \le b$, $b^2 e^{-b} \le a^2 e^{-a}$. -/
lemma sq_mul_exp_neg_le_of_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b ^ 2 * Real.exp (-b) ≤ a ^ 2 * Real.exp (-a) := by
  have ha_pos : 0 < a := by linarith
  have h1 : b / a ≤ Real.exp ((b - a) / 2) := by
    have hlin : b / a ≤ 1 + (b - a) / 2 := by
      rw [div_le_iff₀ ha_pos]; nlinarith
    linarith [Real.add_one_le_exp ((b - a) / 2)]
  have hsq : (b / a) ^ 2 ≤ Real.exp (b - a) := by
    calc (b / a) ^ 2
        ≤ (Real.exp ((b - a) / 2)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by linarith) ha_pos.le) h1 2
      _ = Real.exp (b - a) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hba : b ^ 2 ≤ a ^ 2 * Real.exp (b - a) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos ha_pos)] at hsq
    linarith
  have hmul := mul_le_mul_of_nonneg_right hba (Real.exp_pos (-b)).le
  have hexp : Real.exp (b - a) * Real.exp (-b) = Real.exp (-a) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [show a ^ 2 * Real.exp (b - a) * Real.exp (-b) = a ^ 2 * Real.exp (-a) by
    rw [mul_assoc, hexp]]

/-- Monotonicity of $u^{-2} - u^{-9}$ on $[1, 6/5]$ (pure polynomial proof). -/
lemma inv_sq_sub_inv_pow9_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 6 / 5) :
    1 / a ^ 2 - 1 / a ^ 9 ≤ 1 / b ^ 2 - 1 / b ^ 9 := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hdiff : (1 / b ^ 2 - 1 / b ^ 9) - (1 / a ^ 2 - 1 / a ^ 9) =
      (b - a) * (b ^ 8 + b ^ 7 * a + b ^ 6 * a ^ 2 + b ^ 5 * a ^ 3 +
        b ^ 4 * a ^ 4 + b ^ 3 * a ^ 5 + b ^ 2 * a ^ 6 + b * a ^ 7 + a ^ 8 -
        a ^ 7 * b ^ 7 * (b + a)) / (a ^ 9 * b ^ 9) := by
    field_simp; ring
  suffices hnn : 0 ≤ (1 / b ^ 2 - 1 / b ^ 9) - (1 / a ^ 2 - 1 / a ^ 9) by linarith
  rw [hdiff]
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by linarith)
  have hb7 : b ^ 7 ≤ 4 := by
    calc b ^ 7 ≤ (6 / 5 : ℝ) ^ 7 := pow_le_pow_left₀ hb_pos.le hb 7
      _ ≤ 4 := by norm_num
  have h1 : a ^ 7 * b ≤ b ^ 5 * a ^ 3 := by
    have h4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha_pos.le hab 4
    calc a ^ 7 * b = a ^ 4 * (a ^ 3 * b) := by ring
      _ ≤ b ^ 4 * (a ^ 3 * b) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = b ^ 5 * a ^ 3 := by ring
  have h2 : a ^ 7 * b ≤ b ^ 6 * a ^ 2 := by
    have h5 : a ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ ha_pos.le hab 5
    calc a ^ 7 * b = a ^ 5 * (a ^ 2 * b) := by ring
      _ ≤ b ^ 5 * (a ^ 2 * b) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = b ^ 6 * a ^ 2 := by ring
  have h3 : a ^ 7 * b ≤ b ^ 7 * a := by
    have h6 : a ^ 6 ≤ b ^ 6 := pow_le_pow_left₀ ha_pos.le hab 6
    calc a ^ 7 * b = a ^ 6 * (a * b) := by ring
      _ ≤ b ^ 6 * (a * b) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = b ^ 7 * a := by ring
  have h4 : a ^ 7 * b ≤ b ^ 8 := by
    have h7 : a ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ ha_pos.le hab 7
    calc a ^ 7 * b ≤ b ^ 7 * b := mul_le_mul_of_nonneg_right h7 hb_pos.le
      _ = b ^ 8 := by ring
  have h5 : a ^ 8 ≤ b * a ^ 7 := by
    calc a ^ 8 = a * a ^ 7 := by ring
      _ ≤ b * a ^ 7 := mul_le_mul_of_nonneg_right hab (by positivity)
  have h6 : a ^ 8 ≤ b ^ 2 * a ^ 6 := by
    have h2' : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha_pos.le hab 2
    calc a ^ 8 = a ^ 2 * a ^ 6 := by ring
      _ ≤ b ^ 2 * a ^ 6 := mul_le_mul_of_nonneg_right h2' (by positivity)
  have h7 : a ^ 8 ≤ b ^ 3 * a ^ 5 := by
    have h3' : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha_pos.le hab 3
    calc a ^ 8 = a ^ 3 * a ^ 5 := by ring
      _ ≤ b ^ 3 * a ^ 5 := mul_le_mul_of_nonneg_right h3' (by positivity)
  have h8 : a ^ 8 ≤ b ^ 4 * a ^ 4 := by
    have h4' : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha_pos.le hab 4
    calc a ^ 8 = a ^ 4 * a ^ 4 := by ring
      _ ≤ b ^ 4 * a ^ 4 := mul_le_mul_of_nonneg_right h4' (by positivity)
  have h9 : a ^ 7 * b ^ 7 * (b + a) ≤ 4 * a ^ 7 * (b + a) := by
    have : 0 ≤ a ^ 7 * (b + a) := by positivity
    nlinarith
  have ha8 : 0 ≤ a ^ 8 := by positivity
  linarith

/-- Lightweight unnormalized rational number for fast kernel `decide` without `Rat.div` / `gcd`. -/
structure Q where
  num : ℤ
  den : ℕ
  den_pos : 0 < den

/-- Constructor for `Q` with positive denominator. -/
def mkQ (n : ℤ) (d : ℕ) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

/-- Interpretation of `Q` as a real number. -/
noncomputable def Q.toReal (q : Q) : ℝ := (q.num : ℝ) / (q.den : ℝ)

private lemma Q.den_pos_r (q : Q) : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos

def Q.le (a b : Q) : Bool := decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))
def Q.lt (a b : Q) : Bool := decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))

def Q.add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def Q.sub (a b : Q) : Q := ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def Q.mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def Q.pow (a : Q) (k : ℕ) : Q := ⟨a.num ^ k, a.den ^ k, pow_pos a.den_pos k⟩
def Q.qmax (a b : Q) : Q := if Q.le a b then b else a

/-- Division by a strictly positive `Q` (falls back to `0` if `b.num ≤ 0`, never used when `0 < b`). -/
def Q.divPos (a b : Q) : Q :=
  if h : 0 < b.num then
    ⟨a.num * b.den, a.den * b.num.natAbs, Nat.mul_pos a.den_pos (Int.natAbs_pos.mpr (ne_of_gt h))⟩
  else mkQ 0 1

private lemma Q.le_iff {a b : Q} : Q.le a b = true ↔ a.toReal ≤ b.toReal := by
  simp only [Q.le, decide_eq_true_eq, Q.toReal]
  rw [div_le_div_iff₀ a.den_pos_r b.den_pos_r]
  exact_mod_cast Iff.rfl

private lemma Q.lt_iff {a b : Q} : Q.lt a b = true ↔ a.toReal < b.toReal := by
  simp only [Q.lt, decide_eq_true_eq, Q.toReal]
  rw [div_lt_div_iff₀ a.den_pos_r b.den_pos_r]
  exact_mod_cast Iff.rfl

private lemma Q.add_toReal (a b : Q) : (Q.add a b).toReal = a.toReal + b.toReal := by
  simp only [Q.add, Q.toReal]; push_cast
  have ha := a.den_pos_r.ne'; have hb := b.den_pos_r.ne'
  field_simp

private lemma Q.sub_toReal (a b : Q) : (Q.sub a b).toReal = a.toReal - b.toReal := by
  simp only [Q.sub, Q.toReal]; push_cast
  have ha := a.den_pos_r.ne'; have hb := b.den_pos_r.ne'
  field_simp

private lemma Q.mul_toReal (a b : Q) : (Q.mul a b).toReal = a.toReal * b.toReal := by
  simp only [Q.mul, Q.toReal]; push_cast; ring

private lemma Q.pow_toReal (a : Q) (k : ℕ) : (Q.pow a k).toReal = a.toReal ^ k := by
  simp only [Q.pow, Q.toReal]; push_cast; rw [div_pow]

private lemma Q.qmax_toReal (a b : Q) : (Q.qmax a b).toReal = max a.toReal b.toReal := by
  unfold Q.qmax
  split_ifs with h
  · exact (max_eq_right (Q.le_iff.mp h)).symm
  · have hlt : b.toReal < a.toReal := by
      have : ¬ a.toReal ≤ b.toReal := fun hle => h (Q.le_iff.mpr hle)
      linarith
    exact (max_eq_left hlt.le).symm

private lemma Q.divPos_toReal {a b : Q} (hb : 0 < b.toReal) :
    (Q.divPos a b).toReal = a.toReal / b.toReal := by
  have hb_num : 0 < b.num := by
    have : 0 < (b.num : ℝ) / (b.den : ℝ) := hb
    have h1 : 0 < (b.num : ℝ) := (div_pos_iff_of_pos_right b.den_pos_r).mp this
    exact_mod_cast h1
  simp only [Q.divPos, hb_num, ↓reduceDIte, Q.toReal]
  have habs : ((b.num.natAbs : ℕ) : ℝ) = (b.num : ℝ) := by
    have h1 : (b.num.natAbs : ℤ) = b.num := Int.natAbs_of_nonneg hb_num.le
    rw [← Int.cast_natCast, h1]
  push_cast
  rw [habs]
  have ha := a.den_pos_r.ne'; have hbd := b.den_pos_r.ne'
  have hbn : (b.num : ℝ) ≠ 0 := by exact_mod_cast hb_num.ne'
  field_simp

/-- Fast integer-only witness checker certifying $e^{-q} \ge e_{\mathrm{lb}}$ via $e^{q/8} \le y_{\mathrm{ub}}$. -/
def expWitnessOK (q y_ub e_lb : Q) : Bool :=
  let m : ℤ := q.num
  let D : ℤ := 8 * (q.den : ℤ)
  let poly5040 : ℤ :=
    5040 * D ^ 7 + 5040 * D ^ 6 * m + 2520 * D ^ 5 * m ^ 2 + 840 * D ^ 4 * m ^ 3 +
    210 * D ^ 3 * m ^ 4 + 42 * D ^ 2 * m ^ 5 + 7 * D * m ^ 6 + 2 * m ^ 7
  decide (0 ≤ m ∧ m ≤ D ∧ 0 < y_ub.num ∧ 0 < e_lb.num ∧
    poly5040 * (y_ub.den : ℤ) ≤ 5040 * D ^ 7 * y_ub.num ∧
    e_lb.num * y_ub.num ^ 8 ≤ (e_lb.den : ℤ) * (y_ub.den : ℤ) ^ 8)

/-- Soundness of `expWitnessOK`: if `expWitnessOK q y_ub e_lb = true`, then `e_lb.toReal ≤ exp (-q.toReal)`. -/
lemma exp_neg_ge_of_witness {q y_ub e_lb : Q} (h : expWitnessOK q y_ub e_lb = true) :
    e_lb.toReal ≤ Real.exp (-q.toReal) := by
  simp only [expWitnessOK, decide_eq_true_eq] at h
  rcases h with ⟨hm0, hmD, hy_pos, he_pos, hpoly, hprod⟩
  set y : ℝ := q.toReal / 8
  have hD_pos : (0 : ℝ) < 8 * (q.den : ℝ) := by have := q.den_pos_r; linarith
  have hy_eq : y = (q.num : ℝ) / (8 * (q.den : ℝ)) := by
    simp only [y, Q.toReal]; ring
  have hy0 : 0 ≤ y := by
    rw [hy_eq]; exact div_nonneg (by exact_mod_cast hm0) hD_pos.le
  have hy1 : y ≤ 1 := by
    rw [hy_eq, div_le_one hD_pos]
    exact_mod_cast hmD
  have hbd := Real.exp_bound (x := y) (n := 7) (by rw [abs_of_nonneg hy0]; exact hy1) (by norm_num)
  rw [abs_le, abs_of_nonneg hy0] at hbd
  have hconst : (Nat.succ 7 : ℝ) / ((Nat.factorial 7 : ℝ) * 7) ≤ 1 / 2520 := by
    norm_num [Nat.factorial]
  have hpoly_r : (∑ k ∈ Finset.range 7, y ^ k / (Nat.factorial k : ℝ)) + y ^ 7 / 2520 ≤ y_ub.toReal := by
    have hpoly_cast :
        (5040 * (8 * (q.den : ℝ)) ^ 7 + 5040 * (8 * (q.den : ℝ)) ^ 6 * (q.num : ℝ) +
         2520 * (8 * (q.den : ℝ)) ^ 5 * (q.num : ℝ) ^ 2 + 840 * (8 * (q.den : ℝ)) ^ 4 * (q.num : ℝ) ^ 3 +
         210 * (8 * (q.den : ℝ)) ^ 3 * (q.num : ℝ) ^ 4 + 42 * (8 * (q.den : ℝ)) ^ 2 * (q.num : ℝ) ^ 5 +
         7 * (8 * (q.den : ℝ)) * (q.num : ℝ) ^ 6 + 2 * (q.num : ℝ) ^ 7) * (y_ub.den : ℝ) ≤
        5040 * (8 * (q.den : ℝ)) ^ 7 * (y_ub.num : ℝ) := by
      exact_mod_cast hpoly
    have hlhs : (∑ k ∈ Finset.range 7, y ^ k / (Nat.factorial k : ℝ)) + y ^ 7 / 2520 =
        (5040 * (8 * (q.den : ℝ)) ^ 7 + 5040 * (8 * (q.den : ℝ)) ^ 6 * (q.num : ℝ) +
         2520 * (8 * (q.den : ℝ)) ^ 5 * (q.num : ℝ) ^ 2 + 840 * (8 * (q.den : ℝ)) ^ 4 * (q.num : ℝ) ^ 3 +
         210 * (8 * (q.den : ℝ)) ^ 3 * (q.num : ℝ) ^ 4 + 42 * (8 * (q.den : ℝ)) ^ 2 * (q.num : ℝ) ^ 5 +
         7 * (8 * (q.den : ℝ)) * (q.num : ℝ) ^ 6 + 2 * (q.num : ℝ) ^ 7) /
        (5040 * (8 * (q.den : ℝ)) ^ 7) := by
      have hsum : ∑ k ∈ Finset.range 7, y ^ k / (Nat.factorial k : ℝ) =
          1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num [Nat.factorial]
      rw [hsum, hy_eq]
      have hqd : (q.den : ℝ) ≠ 0 := q.den_pos_r.ne'
      field_simp; ring
    rw [hlhs, Q.toReal, div_le_div_iff₀ (by positivity) y_ub.den_pos_r]
    linarith
  have hexp_y : Real.exp y ≤ y_ub.toReal := by
    have hrem : y ^ 7 * ((Nat.succ 7 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) ≤ y ^ 7 / 2520 := by
      have : 0 ≤ y ^ 7 := pow_nonneg hy0 7
      nlinarith
    linarith [hbd.2]
  have hexp_q : Real.exp q.toReal ≤ y_ub.toReal ^ 8 := by
    calc Real.exp q.toReal
        = Real.exp ((8 : ℕ) * y) := by congr 1; simp only [y]; push_cast; ring
      _ = (Real.exp y) ^ 8 := Real.exp_nat_mul y 8
      _ ≤ y_ub.toReal ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_y 8
  have hmul : Real.exp (-q.toReal) * Real.exp q.toReal = 1 := by
    rw [← Real.exp_add]; norm_num
  have hprod_r : e_lb.toReal * y_ub.toReal ^ 8 ≤ 1 := by
    simp only [Q.toReal]
    rw [div_pow, div_mul_div_comm, div_le_one (mul_pos e_lb.den_pos_r (pow_pos y_ub.den_pos_r 8))]
    exact_mod_cast hprod
  have he_pos_r : 0 < e_lb.toReal :=
    div_pos (by exact_mod_cast he_pos) e_lb.den_pos_r
  nlinarith [Real.exp_pos (-q.toReal), Real.exp_pos q.toReal]


/-! ### Part 3: Unconditional Contradiction for $n = 5$ (ALL $t \in [1, \frac{7}{2\pi}]$) -/

/-- **Unconditional Algebraic Contradiction for $n = 5$**:
No critical point with negative-semidefinite directional Hessian exists for ANY
$t \in [1, \frac{7}{2\pi}]$. (Does NOT even need $S \ge \theta_3^5 - 1$!) -/
theorem contradiction_n5
    (t L L_star S M2 M2_star : ℝ)
    (ht_ge : 1 ≤ t) (ht_le : t ≤ 7 / (2 * Real.pi))
    (hL_ge : 1 ≤ L) (hL_le : L ^ 2 ≤ 7 / (2 * Real.pi * t))
    (hLs_ge : 1 ≤ L_star)
    (hS : 2 * Real.exp (-Real.pi * t * L ^ 2) < S)
    (hM2_cs : 4 * (Real.pi * t * L ^ 2) ^ 2 *
      (2 * Real.exp (-Real.pi * t * L ^ 2) +
        (2 * Real.exp (-Real.pi * t * L ^ 2)) ^ 2 /
          (S - 2 * Real.exp (-Real.pi * t * L ^ 2))) ≤ M2)
    (_hM2_triv : Real.pi * t * L ^ 2 * S ≤ M2)
    (hM2_pois : M2 + t ^ (-(5 : ℝ) / 2) * M2_star = (5 / 2 : ℝ) * (1 + S))
    (hM2_star_triv : (Real.pi * L_star ^ 2 / t) * (t ^ ((5 : ℝ) / 2) * (1 + S) - 1) ≤ M2_star) :
    False := by
  have ht_pos : 0 < t := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  set x := Real.pi * t * L ^ 2
  set a0 := 2 * Real.exp (-x)
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hx_ge_pit : Real.pi * t ≤ x := by
    have : Real.pi * t * 1 ≤ Real.pi * t * L ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    linarith
  have hx_ge : 2 ≤ x := by nlinarith
  have hx_le : x ≤ 7 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ Real.pi * t)
    have hcancel : Real.pi * t * (7 / (2 * Real.pi * t)) = 7 / 2 := by field_simp
    linarith
  -- Step 1: Upper bound M2 ≤ 5/2 from Poisson + M2_star_triv
  have hrpow_mul : t ^ (-(5 : ℝ) / 2) * t ^ ((5 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add ht_pos]; norm_num
  have hrpow_le1 : t ^ (-(5 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht_ge (by norm_num)
  have hrpow_pos : 0 < t ^ (-(5 : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
  have hLs2 : 1 ≤ L_star ^ 2 := by nlinarith
  have hS_pos : 0 < S := lt_trans (by positivity) hS
  have hterm_nn : 0 ≤ t ^ ((5 : ℝ) / 2) * (1 + S) - 1 := by
    have : 1 ≤ t ^ ((5 : ℝ) / 2) := Real.one_le_rpow ht_ge (by norm_num)
    nlinarith
  have hM2s_lb : (Real.pi / t) * (t ^ ((5 : ℝ) / 2) * (1 + S) - 1) ≤ M2_star := by
    have : Real.pi / t ≤ Real.pi * L_star ^ 2 / t := by
      apply div_le_div_of_nonneg_right _ ht_pos.le; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right this hterm_nn) hM2_star_triv
  have hM2_ub_raw : M2 ≤ (5 / 2 - Real.pi / t) * S + (5 / 2 - Real.pi / t * (1 - t ^ (-(5 : ℝ) / 2))) := by
    have h1 := mul_le_mul_of_nonneg_left hM2s_lb hrpow_pos.le
    have h2 : t ^ (-(5 : ℝ) / 2) * ((Real.pi / t) * (t ^ ((5 : ℝ) / 2) * (1 + S) - 1)) =
        (Real.pi / t) * (1 + S - t ^ (-(5 : ℝ) / 2)) := by
      have : t ^ (-(5 : ℝ) / 2) * (t ^ ((5 : ℝ) / 2) * (1 + S) - 1) =
          1 + S - t ^ (-(5 : ℝ) / 2) := by
        rw [mul_sub, ← mul_assoc, hrpow_mul, one_mul, mul_one]
      calc t ^ (-(5 : ℝ) / 2) * ((Real.pi / t) * (t ^ ((5 : ℝ) / 2) * (1 + S) - 1))
          = (Real.pi / t) * (t ^ (-(5 : ℝ) / 2) * (t ^ ((5 : ℝ) / 2) * (1 + S) - 1)) := by ring
        _ = (Real.pi / t) * (1 + S - t ^ (-(5 : ℝ) / 2)) := by rw [this]
    linarith
  have hpi_t : 5 / 2 < Real.pi / t := by
    rw [lt_div_iff₀ ht_pos]
    have h1 : 2 * Real.pi * t ≤ 7 := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp ht_le
      linarith
    nlinarith
  have hM2_ub : M2 ≤ 5 / 2 := by
    have h1 : (5 / 2 - Real.pi / t) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hS_pos.le
    have h2 : 0 ≤ Real.pi / t * (1 - t ^ (-(5 : ℝ) / 2)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  -- Step 2: Lower bound M2 ≥ 4 * x^2 * a0 ≥ 4 * (7/2)^2 * 2 * exp(-7/2) > 2.9 > 5/2
  have hexp35 : (6039 / 200000 : ℝ) ≤ Real.exp (-(7 / 2 : ℝ)) := by
    have h := exp_neg_ge_of_witness (q := mkQ 7 2) (y_ub := mkQ 38721 25000) (e_lb := mkQ 6039 200000)
      (by decide)
    simpa [Q.toReal, mkQ] using h
  have hM2_lb : 4 * (7 / 2 : ℝ) ^ 2 * (2 * (6039 / 200000 : ℝ)) ≤ M2 := by
    have hSa0 : 0 < S - a0 := by
      have heq : 2 * Real.exp (-Real.pi * t * L ^ 2) = a0 := by
        simp only [a0, x]; congr 2; ring
      rw [← heq]; exact sub_pos.mpr hS
    have hdrop : 4 * x ^ 2 * a0 ≤ M2 := by
      have hpos : 0 ≤ a0 ^ 2 / (S - a0) := by positivity
      have hmul : 4 * x ^ 2 * a0 ≤ 4 * x ^ 2 * (a0 + a0 ^ 2 / (S - a0)) := by
        nlinarith [sq_nonneg x]
      have heq : 2 * Real.exp (-Real.pi * t * L ^ 2) = a0 := by
        simp only [a0, x]; congr 2; ring
      rw [heq] at hM2_cs
      linarith
    have hmono := sq_mul_exp_neg_le_of_le hx_ge hx_le
    nlinarith
  linarith


/-! ### Part 4: Unconditional Contradiction for $n = 6$ (ALL $t \in [1, \frac{8}{2\pi}]$) -/

private lemma exp_neg_four_ge : (9157 / 500000 : ℝ) ≤ Real.exp (-(4 : ℝ)) := by
  have h := exp_neg_ge_of_witness (q := mkQ 4 1) (y_ub := mkQ 164873 100000) (e_lb := mkQ 9157 500000)
    (by decide)
  simpa [Q.toReal, mkQ] using h

private lemma n6_poly_bound {t : ℝ} (ht_gt : (1047 / 1000 : ℝ) < t) (ht_ub : t ≤ 1274 / 1000) :
    3 * t ^ 4 + Real.pi ≤ 2 * Real.pi * t ^ 3 := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  by_cases htm : t ≤ 115 / 100
  · have ht3_lb : (1147 / 1000 : ℝ) ≤ t ^ 3 := by
      calc (1147 / 1000 : ℝ) ≤ (1047 / 1000 : ℝ) ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht_gt.le 3
    have hlin : (2833 / 1000 : ℝ) ≤ 2 * Real.pi - 3 * t := by linarith only [hpi_lo, htm]
    have hfact : 2 * Real.pi * t ^ 3 - 3 * t ^ 4 = t ^ 3 * (2 * Real.pi - 3 * t) := by ring
    have hmul : (1147 / 1000 : ℝ) * (2833 / 1000 : ℝ) ≤ t ^ 3 * (2 * Real.pi - 3 * t) :=
      mul_le_mul ht3_lb hlin (by norm_num) (by positivity)
    linarith only [hfact, hmul, hpi_hi]
  · push_neg at htm
    have ht3_lb : (152 / 100 : ℝ) ≤ t ^ 3 := by
      calc (152 / 100 : ℝ) ≤ (115 / 100 : ℝ) ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) htm.le 3
    have hlin : (2461 / 1000 : ℝ) ≤ 2 * Real.pi - 3 * t := by linarith only [hpi_lo, ht_ub]
    have hfact : 2 * Real.pi * t ^ 3 - 3 * t ^ 4 = t ^ 3 * (2 * Real.pi - 3 * t) := by ring
    have hmul : (152 / 100 : ℝ) * (2461 / 1000 : ℝ) ≤ t ^ 3 * (2 * Real.pi - 3 * t) :=
      mul_le_mul ht3_lb hlin (by norm_num) (by positivity)
    linarith only [hfact, hmul, hpi_hi]

/-- **Unconditional Algebraic Contradiction for $n = 6$**:
No critical point with negative-semidefinite directional Hessian exists for ANY
$t \in [1, \frac{4}{\pi}]$. (Does NOT even need $S \ge \theta_3^6 - 1$!) -/
theorem contradiction_n6
    (t L L_star S M2 M2_star : ℝ)
    (ht_ge : 1 ≤ t) (ht_le : t ≤ 8 / (2 * Real.pi))
    (hL_ge : 1 ≤ L) (hL_le : L ^ 2 ≤ 8 / (2 * Real.pi * t))
    (hLs_ge : 1 ≤ L_star)
    (hS : 2 * Real.exp (-Real.pi * t * L ^ 2) < S)
    (hM2_cs : 5 * (Real.pi * t * L ^ 2) ^ 2 *
      (2 * Real.exp (-Real.pi * t * L ^ 2) +
        (2 * Real.exp (-Real.pi * t * L ^ 2)) ^ 2 /
          (S - 2 * Real.exp (-Real.pi * t * L ^ 2))) ≤ M2)
    (hM2_triv : Real.pi * t * L ^ 2 * S ≤ M2)
    (hM2_pois : M2 + t ^ (-(6 : ℝ) / 2) * M2_star = (6 / 2 : ℝ) * (1 + S))
    (hM2_star_triv : (Real.pi * L_star ^ 2 / t) * (t ^ ((6 : ℝ) / 2) * (1 + S) - 1) ≤ M2_star) :
    False := by
  have ht_pos : 0 < t := by linarith
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have ht_ub : t ≤ 1274 / 1000 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp ht_le
    nlinarith
  set x := Real.pi * t * L ^ 2
  set a0 := 2 * Real.exp (-x)
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hx_ge_pit : Real.pi * t ≤ x := by
    have : Real.pi * t * 1 ≤ Real.pi * t * L ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    linarith
  have hx_ge : 2 ≤ x := by nlinarith
  have hx_le : x ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ Real.pi * t)
    have hcancel : Real.pi * t * (8 / (2 * Real.pi * t)) = 4 := by field_simp; ring
    linarith
  -- Step 1: Simplify t^(6/2) = t^3 and t^(-6/2) = 1 / t^3
  have ht3 : t ^ ((6 : ℝ) / 2) = t ^ 3 := by
    have h62 : (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
    rw [h62, Real.rpow_natCast]
  have htm3 : t ^ (-(6 : ℝ) / 2) = 1 / t ^ 3 := by
    have h62 : -(6 : ℝ) / 2 = -((3 : ℕ) : ℝ) := by norm_num
    rw [h62, Real.rpow_neg ht_pos.le, Real.rpow_natCast, one_div]
  rw [ht3] at hM2_star_triv
  rw [htm3] at hM2_pois
  have hS_pos : 0 < S := lt_trans (by positivity) hS
  have hterm_nn : 0 ≤ t ^ 3 * (1 + S) - 1 := by
    have : 1 ≤ t ^ 3 := one_le_pow₀ ht_ge
    nlinarith
  have hM2s_lb : (Real.pi / t) * (t ^ 3 * (1 + S) - 1) ≤ M2_star := by
    have hLs2 : 1 ≤ L_star ^ 2 := by nlinarith
    have : Real.pi / t ≤ Real.pi * L_star ^ 2 / t := by
      apply div_le_div_of_nonneg_right _ ht_pos.le; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right this hterm_nn) hM2_star_triv
  have hM2_ub_raw : M2 ≤ (3 - Real.pi / t) * S + (3 - Real.pi / t + Real.pi / t ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_left hM2s_lb (by positivity : 0 ≤ 1 / t ^ 3)
    have h2 : (1 / t ^ 3) * ((Real.pi / t) * (t ^ 3 * (1 + S) - 1)) =
        Real.pi / t * (1 + S) - Real.pi / t ^ 4 := by
      field_simp
    linarith
  -- Step 2: Show S ≤ 0.914 using M2 ≥ π*t*S and B(t) ≤ 3
  have hB_le3 : 3 - Real.pi / t + Real.pi / t ^ 4 ≤ 3 := by
    have : Real.pi / t ^ 4 ≤ Real.pi / t := by
      rw [div_le_div_iff₀ (by positivity) ht_pos]
      have : t ≤ t ^ 4 := by
        have : 1 ≤ t ^ 3 := one_le_pow₀ ht_ge
        nlinarith
      nlinarith
    linarith
  have hS_ub : S ≤ 914 / 1000 := by
    have h1 : Real.pi * t * S ≤ (3 - Real.pi / t) * S + 3 := by
      have : Real.pi * t * S ≤ x * S := mul_le_mul_of_nonneg_right hx_ge_pit hS_pos.le
      linarith
    have h2 : (Real.pi * t + Real.pi / t - 3) * S ≤ 3 := by linarith
    have h3 : 2 * Real.pi - 3 ≤ Real.pi * t + Real.pi / t - 3 := by
      have hsum : 2 ≤ t + 1 / t := by
        have : 0 ≤ (t - 1) ^ 2 / t := by positivity
        have heq : t + 1 / t - 2 = (t - 1) ^ 2 / t := by field_simp; ring
        linarith
      have : Real.pi * t + Real.pi / t = Real.pi * (t + 1 / t) := by ring
      nlinarith
    nlinarith
  -- Step 3: Show M2 ≤ 3 for ALL t ∈ [1, 4/π]
  have hM2_ub : M2 ≤ 3 := by
    by_cases hA : 3 - Real.pi / t ≤ 0
    · have : (3 - Real.pi / t) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA hS_pos.le
      linarith
    · push_neg at hA
      have ht_gt : (1047 / 1000 : ℝ) < t := by
        have h1 : Real.pi < 3 * t := (div_lt_iff₀ ht_pos).mp (show Real.pi / t < 3 by linarith)
        linarith only [h1, hpi_lo]
      have hstep : M2 ≤ 6 - 2 * (Real.pi / t) + Real.pi / t ^ 4 := by
        have hS1 : S ≤ 1 := by linarith only [hS_ub]
        have hmul : (3 - Real.pi / t) * S ≤ (3 - Real.pi / t) * 1 :=
          mul_le_mul_of_nonneg_left hS1 hA.le
        linarith only [hM2_ub_raw, hmul]
      suffices hpoly : 3 * t ^ 4 + Real.pi ≤ 2 * Real.pi * t ^ 3 by
        have hdiv : (3 * t ^ 4 + Real.pi) / t ^ 4 ≤ (2 * Real.pi * t ^ 3) / t ^ 4 :=
          div_le_div_of_nonneg_right hpoly (by positivity)
        have hl : (3 * t ^ 4 + Real.pi) / t ^ 4 = 3 + Real.pi / t ^ 4 := by field_simp
        have hr : (2 * Real.pi * t ^ 3) / t ^ 4 = 2 * (Real.pi / t) := by field_simp
        linarith only [hstep, hdiv, hl, hr]
      exact n6_poly_bound ht_gt ht_ub
  -- Step 4: Lower bound M2 > 3.05 from hM2_cs (using x ≤ 4 and S ≤ 0.914)
  have hexp4 : (9157 / 500000 : ℝ) ≤ Real.exp (-(4 : ℝ)) := exp_neg_four_ge
  have ha0_lb : (3662 / 100000 : ℝ) ≤ a0 := by
    have : Real.exp (-(4 : ℝ)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith only [hx_le])
    simp only [a0]; linarith only [hexp4, this]
  have hx2a0_lb : 16 * (3662 / 100000 : ℝ) ≤ x ^ 2 * a0 := by
    have hmono := sq_mul_exp_neg_le_of_le hx_ge hx_le
    simp only [a0]; linarith only [hexp4, hmono]
  have hSa0 : a0 < S := by
    have heq : 2 * Real.exp (-Real.pi * t * L ^ 2) = a0 := by
      simp only [a0, x]; congr 2; ring
    linarith only [hS, heq]
  have hM2_lb : 5 * (16 * (3662 / 100000 : ℝ)) *
      (1 + (3662 / 100000 : ℝ) / ((914 / 1000 : ℝ) - (3662 / 100000 : ℝ))) ≤ M2 := by
    have heq : 2 * Real.exp (-Real.pi * t * L ^ 2) = a0 := by
      simp only [a0, x]; congr 2; ring
    rw [heq] at hM2_cs
    have hrew : 5 * x ^ 2 * (a0 + a0 ^ 2 / (S - a0)) =
        5 * (x ^ 2 * a0) * (1 + a0 / (S - a0)) := by ring
    rw [hrew] at hM2_cs
    have hfrac : (3662 / 100000 : ℝ) / ((914 / 1000 : ℝ) - (3662 / 100000 : ℝ)) ≤
        a0 / (S - a0) := by
      rw [div_le_div_iff₀ (by norm_num) (sub_pos.mpr hSa0)]
      exact mul_le_mul ha0_lb (by linarith only [hS_ub, ha0_lb]) (sub_pos.mpr hSa0).le (by positivity)
    have h1 : 0 ≤ 1 + (3662 / 100000 : ℝ) / ((914 / 1000 : ℝ) - (3662 / 100000 : ℝ)) := by
      norm_num
    have h2 : 0 ≤ 5 * (x ^ 2 * a0) := by positivity
    have hmul : 5 * (16 * (3662 / 100000 : ℝ)) *
        (1 + (3662 / 100000 : ℝ) / ((914 / 1000 : ℝ) - (3662 / 100000 : ℝ))) ≤
        5 * (x ^ 2 * a0) * (1 + a0 / (S - a0)) :=
      mul_le_mul (by linarith only [hx2a0_lb]) (by linarith only [hfrac]) h1 h2
    linarith only [hmul, hM2_cs]
  norm_num at hM2_lb
  linarith only [hM2_lb, hM2_ub]


/-! ### Part 5: Unconditional Contradiction for $n = 8$ at $t = 1$ -/

/-- Helper lemma for `contradiction_n8_t1`: refutes a single interval $x \in [x_{\mathrm{lo}}, x_{\mathrm{hi}}]$. -/
private lemma n8_interval_contradiction
    {x S M2 x_lo x_hi e_lb : ℝ}
    (hx_lo : x_lo ≤ x) (hx_hi : x ≤ x_hi)
    (hxlo_gt2 : 2 < x_lo)
    (hS_min : (9408 / 10000 : ℝ) ≤ S)
    (hS_ub : S ≤ 2 / (x - 2))
    (hSa0 : 2 * Real.exp (-x) < S)
    (hM2_cs : 7 * x ^ 2 * (2 * Real.exp (-x) + (2 * Real.exp (-x)) ^ 2 / (S - 2 * Real.exp (-x))) ≤ M2)
    (hM2_ub : M2 ≤ 4 + (4 - x) * S)
    (he_pos : 0 < e_lb)
    (he_lb : e_lb ≤ Real.exp (-x_hi))
    (hS_gt_a0 : 2 * e_lb < 2 / (x_lo - 2))
    (hgap : (if x_lo < 4 then 2 * x_lo / (x_lo - 2) else 4 + (4 - x_lo) * (9408 / 10000 : ℝ)) <
      7 * x_hi ^ 2 * (2 * e_lb) * (1 + 2 * e_lb / (2 / (x_lo - 2) - 2 * e_lb))) :
    False := by
  set a0 := 2 * Real.exp (-x)
  have hx_ge2 : 2 ≤ x := by linarith
  have hS_le : S ≤ 2 / (x_lo - 2) := by
    have : 2 / (x - 2) ≤ 2 / (x_lo - 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith
  have ha0_lb : 2 * e_lb ≤ a0 := by
    have : Real.exp (-x_hi) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    simp only [a0]; linarith
  have hx2a0_lb : x_hi ^ 2 * (2 * e_lb) ≤ x ^ 2 * a0 := by
    have hmono := sq_mul_exp_neg_le_of_le hx_ge2 hx_hi
    simp only [a0]; nlinarith
  have hM2_lb : 7 * x_hi ^ 2 * (2 * e_lb) *
      (1 + 2 * e_lb / (2 / (x_lo - 2) - 2 * e_lb)) ≤ M2 := by
    have hrew : 7 * x ^ 2 * (a0 + a0 ^ 2 / (S - a0)) =
        7 * (x ^ 2 * a0) * (1 + a0 / (S - a0)) := by ring
    have hfrac : 2 * e_lb / (2 / (x_lo - 2) - 2 * e_lb) ≤ a0 / (S - a0) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hS_gt_a0) (sub_pos.mpr hSa0)]
      nlinarith
    have h1 : 0 ≤ 1 + 2 * e_lb / (2 / (x_lo - 2) - 2 * e_lb) := by
      have : 0 < 2 / (x_lo - 2) - 2 * e_lb := sub_pos.mpr hS_gt_a0
      positivity
    have h2 : 0 ≤ 7 * (x ^ 2 * a0) := by positivity
    nlinarith
  have hM2_top : M2 ≤ if x_lo < 4 then 2 * x_lo / (x_lo - 2) else 4 + (4 - x_lo) * (9408 / 10000 : ℝ) := by
    split_ifs with h4
    · by_cases hx4 : x ≤ 4
      · have h1 : 4 + (4 - x) * S ≤ 4 + (4 - x) * (2 / (x - 2)) := by
          have : 0 ≤ 4 - x := by linarith
          nlinarith
        have h2 : 4 + (4 - x) * (2 / (x - 2)) = 2 * x / (x - 2) := by
          have : x - 2 ≠ 0 := by linarith
          field_simp; ring
        have h3 : 2 * x / (x - 2) ≤ 2 * x_lo / (x_lo - 2) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith
        linarith
      · push_neg at hx4
        have h1 : M2 ≤ 4 := by nlinarith
        have h2 : 4 ≤ 2 * x_lo / (x_lo - 2) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        linarith
    · push_neg at h4
      have : 4 - x ≤ 4 - x_lo := by linarith
      have : (4 - x) * S ≤ (4 - x_lo) * (9408 / 10000 : ℝ) := by nlinarith
      linarith
  linarith

/-- **Unconditional Algebraic Contradiction for $n = 8$ at $t = 1$**:
Under WLOG duality $L^* \ge L$ and $1 + S \ge (1 + 2 e^{-\pi})^8$, no critical point
with negative-semidefinite directional Hessian exists at $t = 1$. -/
theorem contradiction_n8_t1
    (L L_star S M2 M2_star : ℝ)
    (hL_ge : 1 ≤ L) (_hL_le : L ^ 2 ≤ 10 / (2 * Real.pi))
    (hLs_ge_L : L ≤ L_star)
    (hS : 2 * Real.exp (-Real.pi * L ^ 2) < S)
    (hS_lb : (1 + 2 * Real.exp (-Real.pi)) ^ 8 ≤ 1 + S)
    (hM2_cs : 7 * (Real.pi * L ^ 2) ^ 2 *
      (2 * Real.exp (-Real.pi * L ^ 2) +
        (2 * Real.exp (-Real.pi * L ^ 2)) ^ 2 /
          (S - 2 * Real.exp (-Real.pi * L ^ 2))) ≤ M2)
    (hM2_triv : Real.pi * L ^ 2 * S ≤ M2)
    (hM2_pois : M2 + M2_star = 4 * (1 + S))
    (hM2_star_triv : (Real.pi * L_star ^ 2) * S ≤ M2_star) :
    False := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  set x := Real.pi * L ^ 2
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hx_ge : (31415 / 10000 : ℝ) ≤ x := by nlinarith
  have hS_pos : 0 < S := lt_trans (by positivity) hS
  -- Step 1: Lower bound S ≥ 0.9408 from (1 + 2*exp(-π))^8 ≤ 1 + S
  have hexp_pi : (10803 / 250000 : ℝ) ≤ Real.exp (-Real.pi) := by
    have h1 := exp_neg_ge_of_witness (q := mkQ 31416 10000) (y_ub := mkQ 74049 50000)
      (e_lb := mkQ 10803 250000) (by decide)
    have h2 : Real.exp (-(31416 / 10000 : ℝ)) ≤ Real.exp (-Real.pi) :=
      Real.exp_le_exp.mpr (by linarith)
    exact le_trans (by simpa [Q.toReal, mkQ] using h1) h2
  have hS_min : (9408 / 10000 : ℝ) ≤ S := by
    have h1 : (1 + 2 * (10803 / 250000 : ℝ)) ^ 8 ≤ (1 + 2 * Real.exp (-Real.pi)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 8
    have h2 : (19408 / 10000 : ℝ) ≤ (1 + 2 * (10803 / 250000 : ℝ)) ^ 8 := by norm_num
    linarith
  -- Step 2: From L_star ≥ L, M2_star ≥ x * S, so S ≤ 2/(x - 2) and M2 ≤ 4 + (4 - x)*S
  have hM2s_lb : x * S ≤ M2_star := by
    have hLL : L ^ 2 ≤ L_star ^ 2 := by nlinarith
    have : x ≤ Real.pi * L_star ^ 2 := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right this hS_pos.le) hM2_star_triv
  have hS_ub : S ≤ 2 / (x - 2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hM2_ub : M2 ≤ 4 + (4 - x) * S := by linarith
  -- Step 3: Upper bound x ≤ 4.1259 from S_min ≤ S ≤ 2/(x - 2)
  have hx_ub : x ≤ 41259 / 10000 := by
    have h1 : (9408 / 10000 : ℝ) * (x - 2) ≤ 2 := by
      have := (le_div_iff₀ (by linarith : 0 < x - 2)).mp (le_trans hS_min hS_ub)
      linarith
    linarith
  -- Step 4: Cover [3.1415, 4.1259] with 7 intervals!
  have hSa0 : 2 * Real.exp (-x) < S := by
    have : -Real.pi * L ^ 2 = -x := by ring
    rwa [← this]
  have hM2_cs' : 7 * x ^ 2 * (2 * Real.exp (-x) + (2 * Real.exp (-x)) ^ 2 / (S - 2 * Real.exp (-x))) ≤ M2 := by
    have : -Real.pi * L ^ 2 = -x := by ring
    rwa [← this]
  by_cases h1 : x ≤ 33 / 10
  · exact n8_interval_contradiction (e_lb := 36883 / 1000000) hx_ge h1 (by norm_num) hS_min hS_ub hSa0 hM2_cs' hM2_ub
      (by norm_num) (by simpa [Q.toReal, mkQ] using exp_neg_ge_of_witness (q := mkQ 33 10) (y_ub := mkQ 151059 100000) (e_lb := mkQ 36883 1000000) (by decide))
      (by norm_num) (by norm_num)
  push_neg at h1
  by_cases h2 : x ≤ 35 / 10
  · exact n8_interval_contradiction (e_lb := 6039 / 200000) h1.le h2 (by norm_num) hS_min hS_ub hSa0 hM2_cs' hM2_ub
      (by norm_num) (by simpa [Q.toReal, mkQ] using exp_neg_ge_of_witness (q := mkQ 35 10) (y_ub := mkQ 38721 25000) (e_lb := mkQ 6039 200000) (by decide))
      (by norm_num) (by norm_num)
  push_neg at h2
  by_cases h3 : x ≤ 37 / 10
  · exact n8_interval_contradiction (e_lb := 24723 / 1000000) h2.le h3 (by norm_num) hS_min hS_ub hSa0 hM2_cs' hM2_ub
      (by norm_num) (by simpa [Q.toReal, mkQ] using exp_neg_ge_of_witness (q := mkQ 37 10) (y_ub := mkQ 39701 25000) (e_lb := mkQ 24723 1000000) (by decide))
      (by norm_num) (by norm_num)
  push_neg at h3
  by_cases h4 : x ≤ 39 / 10
  · exact n8_interval_contradiction (e_lb := 253 / 12500) h3.le h4 (by norm_num) hS_min hS_ub hSa0 hM2_cs' hM2_ub
      (by norm_num) (by simpa [Q.toReal, mkQ] using exp_neg_ge_of_witness (q := mkQ 39 10) (y_ub := mkQ 6513 4000) (e_lb := mkQ 253 12500) (by decide))
      (by norm_num) (by norm_num)
  push_neg at h4
  by_cases h5 : x ≤ 4
  · exact n8_interval_contradiction (e_lb := 9157 / 500000) h4.le h5 (by norm_num) hS_min hS_ub hSa0 hM2_cs' hM2_ub
      (by norm_num) (by simpa [Q.toReal, mkQ] using exp_neg_ge_of_witness (q := mkQ 4 1) (y_ub := mkQ 164873 100000) (e_lb := mkQ 9157 500000) (by decide))
      (by norm_num) (by norm_num)
  push_neg at h5
  by_cases h6 : x ≤ 406 / 100
  · exact n8_interval_contradiction (e_lb := 539 / 31250) h5.le h6 (by norm_num) hS_min hS_ub hSa0 hM2_cs' hM2_ub
      (by norm_num) (by simpa [Q.toReal, mkQ] using exp_neg_ge_of_witness (q := mkQ 406 100) (y_ub := mkQ 83057 50000) (e_lb := mkQ 539 31250) (by decide))
      (by norm_num) (by norm_num)
  push_neg at h6
  exact n8_interval_contradiction (e_lb := 4037 / 250000) h6.le hx_ub (by norm_num) hS_min hS_ub hSa0 hM2_cs' hM2_ub
    (by norm_num) (by simpa [Q.toReal, mkQ] using exp_neg_ge_of_witness (q := mkQ 41259 10000) (y_ub := mkQ 5234 3125) (e_lb := mkQ 4037 250000) (by decide))
    (by norm_num) (by norm_num)


/-! ### Part 6: Unconditional Contradiction for $n = 7$ (ALL $t \in [1, \frac{9}{2\pi}]$) -/

/-- Rational certificate tree for `contradiction_n7`, parameterized by
$u = \sqrt{t} \in [1, 1.197]$, $x = \pi t L^2 \in [3.1415, 4.5]$, and $x^* = \pi (L^*)^2 / t$. -/
inductive N7Cert where
  | vacuous
  | trivTriv (y_t e_t : Q)
  | csTriv   (y_t e_t y_x e_x : Q)
  | csCs     (y_x e_x y_xs e_xs : Q)
  | splitU   (mid : Q) (lo hi : N7Cert)
  | splitX   (mid : Q) (lo hi : N7Cert)
  | splitXs  (mid : Q) (lo hi : N7Cert)

/-- Five named cell quantities for `checkN7Cert` (avoids nested tuple projections). -/
private def cellXl (u_lo x_lo : Q) : Q :=
  Q.qmax x_lo (Q.mul (mkQ 31415 10000) (Q.pow u_lo 2))

private def cellXsl (u_hi xs_lo : Q) : Q :=
  Q.qmax xs_lo (Q.divPos (mkQ 31415 10000) (Q.pow u_hi 2))

private def cellXst (u_lo u_hi xs_lo : Q) : Q :=
  let pi_lo := mkQ 31415 10000
  let q1 := mkQ 1 1
  if Q.le xs_lo (Q.divPos pi_lo (Q.pow u_hi 2)) then
    Q.mul pi_lo (Q.sub (Q.divPos q1 (Q.pow u_lo 2)) (Q.divPos q1 (Q.pow u_lo 9)))
  else
    Q.mul xs_lo (Q.sub q1 (Q.divPos q1 (Q.pow u_lo 7)))

private def cellDenom (u_lo u_hi x_lo xs_lo : Q) : Q :=
  Q.sub (Q.add (cellXl u_lo x_lo) (cellXsl u_hi xs_lo)) (mkQ 7 2)

private def cellSub (u_lo u_hi x_lo xs_lo : Q) : Q :=
  Q.divPos (Q.sub (mkQ 7 2) (cellXst u_lo u_hi xs_lo)) (cellDenom u_lo u_hi x_lo xs_lo)

/-- Purely rational kernel-reducible sound checker for `N7Cert`. -/
def checkN7Cert (u_lo u_hi x_lo x_hi xs_lo : Q) (xs_hi : Option Q) : N7Cert → Bool
  | .vacuous =>
      Q.lt x_hi (cellXl u_lo x_lo) ||
      match xs_hi with | none => false | some xsh => Q.lt xsh (cellXsl u_hi xs_lo)
  | .trivTriv y_t e_t =>
      let denom := cellDenom u_lo u_hi x_lo xs_lo
      let S_ub := cellSub u_lo u_hi x_lo xs_lo
      let pi_hi := mkQ 31416 10000
      let q1 := mkQ 1 1
      let q2 := mkQ 2 1
      let S_min := Q.sub (Q.pow (Q.add q1 (Q.mul q2 e_t)) 7) q1
      expWitnessOK (Q.mul pi_hi (Q.pow u_hi 2)) y_t e_t &&
      Q.lt (mkQ 0 1) denom && Q.lt S_ub S_min
  | .csTriv y_t e_t y_x e_x =>
      let xsl := cellXsl u_hi xs_lo
      let xs_term := cellXst u_lo u_hi xs_lo
      let denom := cellDenom u_lo u_hi x_lo xs_lo
      let S_ub := cellSub u_lo u_hi x_lo xs_lo
      let pi_hi := mkQ 31416 10000
      let q0 := mkQ 0 1
      let q1 := mkQ 1 1
      let q2 := mkQ 2 1
      let q6 := mkQ 6 1
      let q72 := mkQ 7 2
      let S_min := Q.sub (Q.pow (Q.add q1 (Q.mul q2 e_t)) 7) q1
      let a0 := Q.mul q2 e_x
      let m2_lb := Q.mul (Q.mul q6 (Q.pow x_hi 2)) (Q.add a0 (Q.divPos (Q.pow a0 2) (Q.sub S_ub a0)))
      let coef := Q.sub q72 xsl
      let rhs := Q.add (if Q.le q0 coef then Q.mul coef S_ub else Q.mul coef S_min) (Q.sub q72 xs_term)
      expWitnessOK (Q.mul pi_hi (Q.pow u_hi 2)) y_t e_t &&
      expWitnessOK x_hi y_x e_x &&
      Q.lt q0 denom && Q.lt a0 S_ub && Q.lt rhs m2_lb
  | .csCs y_x e_x y_xs e_xs =>
      match xs_hi with
      | none => false
      | some xsh =>
        let denom := cellDenom u_lo u_hi x_lo xs_lo
        let S_ub := cellSub u_lo u_hi x_lo xs_lo
        let q0 := mkQ 0 1
        let q1 := mkQ 1 1
        let q2 := mkQ 2 1
        let q6 := mkQ 6 1
        let q72 := mkQ 7 2
        let u7 := Q.pow u_hi 7
        let S_star_ub := Q.sub (Q.mul u7 (Q.add q1 S_ub)) q1
        let a0 := Q.mul q2 e_x
        let a0s := Q.mul q2 e_xs
        let m2_lb := Q.mul (Q.mul q6 (Q.pow x_hi 2)) (Q.add a0 (Q.divPos (Q.pow a0 2) (Q.sub S_ub a0)))
        let m2s_lb := Q.mul (Q.mul (Q.divPos q6 u7) (Q.pow xsh 2))
          (Q.add a0s (Q.divPos (Q.pow a0s 2) (Q.sub S_star_ub a0s)))
        expWitnessOK x_hi y_x e_x &&
        expWitnessOK xsh y_xs e_xs &&
        Q.lt q0 denom && Q.lt a0 S_ub && Q.lt a0s S_star_ub &&
        Q.lt (Q.mul q72 (Q.add q1 S_ub)) (Q.add m2_lb m2s_lb)
  | .splitU mid lo hi =>
      Q.le u_lo mid && Q.le mid u_hi &&
      checkN7Cert u_lo mid x_lo x_hi xs_lo xs_hi lo &&
      checkN7Cert mid u_hi x_lo x_hi xs_lo xs_hi hi
  | .splitX mid lo hi =>
      checkN7Cert u_lo u_hi x_lo mid xs_lo xs_hi lo &&
      checkN7Cert u_lo u_hi mid x_hi xs_lo xs_hi hi
  | .splitXs mid lo hi =>
      checkN7Cert u_lo u_hi x_lo x_hi xs_lo (some mid) lo &&
      checkN7Cert u_lo u_hi x_lo x_hi mid xs_hi hi

/-- Shared sound bounds on `cellXl`, `cellXsl`, `cellXst`, `cellSub` for any cell. -/
private lemma cell_bounds
    {u x xs S M2 M2_star : ℝ} {u_lo u_hi x_lo xs_lo : Q}
    (hu_ge1 : 1 ≤ u) (hu_le : u ≤ 6 / 5)
    (hx_ge_pi : Real.pi * u ^ 2 ≤ x) (hxs_ge_pi : Real.pi / u ^ 2 ≤ xs)
    (hS_pos : 0 < S)
    (hM2_triv : x * S ≤ M2)
    (hM2_pois : M2 + (1 / u ^ 7) * M2_star = (7 / 2 : ℝ) * (1 + S))
    (hM2_star_triv : xs * (u ^ 7 * (1 + S) - 1) ≤ M2_star)
    (hu_lo : u_lo.toReal ≤ u) (hu_hi : u ≤ u_hi.toReal) (hulo1 : (1 : ℝ) ≤ u_lo.toReal)
    (hx_lo : x_lo.toReal ≤ x) (hxs_lo : xs_lo.toReal ≤ xs) :
    (cellXl u_lo x_lo).toReal ≤ x ∧
    (cellXsl u_hi xs_lo).toReal ≤ xs ∧
    (cellXst u_lo u_hi xs_lo).toReal ≤ xs * (1 - 1 / u ^ 7) ∧
    M2 ≤ (7 / 2 - (cellXsl u_hi xs_lo).toReal) * S + (7 / 2 - (cellXst u_lo u_hi xs_lo).toReal) ∧
    (0 < (cellDenom u_lo u_hi x_lo xs_lo).toReal → S ≤ (cellSub u_lo u_hi x_lo xs_lo).toReal) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hu_pos : 0 < u := by linarith
  have hulo_pos : 0 < u_lo.toReal := by linarith
  have huhi_pos : 0 < u_hi.toReal := by linarith
  have hpi_eq : (mkQ 31415 10000).toReal = 31415 / 10000 := by norm_num [Q.toReal, mkQ]
  have h1_eq : (mkQ 1 1).toReal = 1 := by norm_num [Q.toReal, mkQ]
  have h72_eq : (mkQ 7 2).toReal = 7 / 2 := by norm_num [Q.toReal, mkQ]
  have hxl : (cellXl u_lo x_lo).toReal ≤ x := by
    unfold cellXl
    rw [Q.qmax_toReal, Q.mul_toReal, Q.pow_toReal, hpi_eq, max_le_iff]
    refine ⟨hx_lo, ?_⟩
    have hu2 : u_lo.toReal ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hulo_pos.le hu_lo 2
    have h1 : (31415 / 10000 : ℝ) * u_lo.toReal ^ 2 ≤ Real.pi * u ^ 2 :=
      mul_le_mul hpi_lo.le hu2 (by positivity) (by positivity)
    linarith
  have hxsl : (cellXsl u_hi xs_lo).toReal ≤ xs := by
    unfold cellXsl
    rw [Q.qmax_toReal, Q.divPos_toReal (by rw [Q.pow_toReal]; exact sq_pos_of_pos huhi_pos),
      Q.pow_toReal, hpi_eq, max_le_iff]
    refine ⟨hxs_lo, ?_⟩
    have hu2 : u ^ 2 ≤ u_hi.toReal ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
    have hdiv : (31415 / 10000 : ℝ) / u_hi.toReal ^ 2 ≤ Real.pi / u ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos huhi_pos) (sq_pos_of_pos hu_pos)]
      nlinarith
    linarith
  have hxst : (cellXst u_lo u_hi xs_lo).toReal ≤ xs * (1 - 1 / u ^ 7) := by
    unfold cellXst; dsimp only
    split_ifs with hle
    · rw [Q.mul_toReal, Q.sub_toReal,
        Q.divPos_toReal (by rw [Q.pow_toReal]; positivity),
        Q.divPos_toReal (by rw [Q.pow_toReal]; positivity),
        Q.pow_toReal, Q.pow_toReal, hpi_eq, h1_eq]
      have h1 : 1 / u_lo.toReal ^ 2 - 1 / u_lo.toReal ^ 9 ≤ 1 / u ^ 2 - 1 / u ^ 9 :=
        inv_sq_sub_inv_pow9_mono hulo1 hu_lo hu_le
      have hnn : 0 ≤ 1 / u ^ 2 - 1 / u ^ 9 := by
        have : 1 / u ^ 9 ≤ 1 / u ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : u ^ 2 ≤ u ^ 9 := pow_le_pow_right₀ hu_ge1 (by norm_num)
          linarith
        linarith
      have h2 : (31415 / 10000 : ℝ) * (1 / u_lo.toReal ^ 2 - 1 / u_lo.toReal ^ 9) ≤
          Real.pi * (1 / u ^ 2 - 1 / u ^ 9) := by nlinarith
      have h3 : Real.pi * (1 / u ^ 2 - 1 / u ^ 9) = (Real.pi / u ^ 2) * (1 - 1 / u ^ 7) := by
        field_simp
      have h4 : 0 ≤ 1 - 1 / u ^ 7 := by
        have : 1 / u ^ 7 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hu_ge1
        linarith
      have h5 : (Real.pi / u ^ 2) * (1 - 1 / u ^ 7) ≤ xs * (1 - 1 / u ^ 7) :=
        mul_le_mul_of_nonneg_right hxs_ge_pi h4
      linarith
    · rw [Q.mul_toReal, Q.sub_toReal, Q.divPos_toReal (by rw [Q.pow_toReal]; positivity),
        Q.pow_toReal, h1_eq]
      have h7 : u_lo.toReal ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ hulo_pos.le hu_lo 7
      have hinv : 1 / u ^ 7 ≤ 1 / u_lo.toReal ^ 7 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h7
      have hnn1 : 0 ≤ 1 - 1 / u_lo.toReal ^ 7 := by
        have : 1 / u_lo.toReal ^ 7 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hulo1
        linarith
      have hxs_nn : 0 ≤ xs := by
        have : 0 < Real.pi / u ^ 2 := by positivity
        linarith
      nlinarith
  have hM2_ub : M2 ≤ (7 / 2 - (cellXsl u_hi xs_lo).toReal) * S + (7 / 2 - (cellXst u_lo u_hi xs_lo).toReal) := by
    have h1 := mul_le_mul_of_nonneg_left hM2_star_triv (by positivity : 0 ≤ 1 / u ^ 7)
    have h2 : (1 / u ^ 7) * (xs * (u ^ 7 * (1 + S) - 1)) = xs * S + xs * (1 - 1 / u ^ 7) := by
      field_simp; ring
    have h3 : (cellXsl u_hi xs_lo).toReal * S ≤ xs * S := mul_le_mul_of_nonneg_right hxsl hS_pos.le
    linarith
  refine ⟨hxl, hxsl, hxst, hM2_ub, fun hdenom_pos => ?_⟩
  have hdeq : (cellDenom u_lo u_hi x_lo xs_lo).toReal =
      (cellXl u_lo x_lo).toReal + (cellXsl u_hi xs_lo).toReal - 7 / 2 := by
    unfold cellDenom; rw [Q.sub_toReal, Q.add_toReal, h72_eq]
  unfold cellSub
  rw [Q.divPos_toReal hdenom_pos, Q.sub_toReal, h72_eq, hdeq, le_div_iff₀ (by linarith)]
  have hxS : (cellXl u_lo x_lo).toReal * S ≤ x * S := mul_le_mul_of_nonneg_right hxl hS_pos.le
  linarith

/-- Soundness theorem for `checkN7Cert`: any certified tree proves `False` under the $n = 7$ hypotheses. -/
private lemma checkN7Cert_sound
    {u x xs S M2 M2_star : ℝ}
    (hu_ge1 : 1 ≤ u) (hu_le : u ≤ 6 / 5)
    (hx_ge_pi : Real.pi * u ^ 2 ≤ x)
    (hxs_ge_pi : Real.pi / u ^ 2 ≤ xs)
    (hSa0 : 2 * Real.exp (-x) < S)
    (hSsa0s : 2 * Real.exp (-xs) < u ^ 7 * (1 + S) - 1)
    (hS_lb : (1 + 2 * Real.exp (-Real.pi * u ^ 2)) ^ 7 ≤ 1 + S)
    (hM2_cs : 6 * x ^ 2 * (2 * Real.exp (-x) + (2 * Real.exp (-x)) ^ 2 / (S - 2 * Real.exp (-x))) ≤ M2)
    (hM2_triv : x * S ≤ M2)
    (hM2_pois : M2 + (1 / u ^ 7) * M2_star = (7 / 2 : ℝ) * (1 + S))
    (hM2_star_triv : xs * (u ^ 7 * (1 + S) - 1) ≤ M2_star)
    (hM2_star_cs : 6 * xs ^ 2 * (2 * Real.exp (-xs) +
      (2 * Real.exp (-xs)) ^ 2 / ((u ^ 7 * (1 + S) - 1) - 2 * Real.exp (-xs))) ≤ M2_star)
    {u_lo u_hi x_lo x_hi xs_lo : Q} {xs_hi : Option Q} (c : N7Cert)
    (hu_lo : u_lo.toReal ≤ u) (hu_hi : u ≤ u_hi.toReal)
    (hulo1 : (1 : ℝ) ≤ u_lo.toReal) (huhi65 : u_hi.toReal ≤ 6 / 5)
    (hx_lo : x_lo.toReal ≤ x) (hx_hi : x ≤ x_hi.toReal)
    (hxs_lo : xs_lo.toReal ≤ xs) (hxs_hi : ∀ xsh, xs_hi = some xsh → xs ≤ xsh.toReal)
    (hok : checkN7Cert u_lo u_hi x_lo x_hi xs_lo xs_hi c = true) :
    False := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hu_pos : 0 < u := by linarith
  have hS_pos : 0 < S := lt_trans (by positivity) hSa0
  have hx_ge2 : 2 ≤ x := by nlinarith [sq_nonneg u]
  have hxs_ge2 : 2 ≤ xs := by
    have : 2 * u ^ 2 ≤ Real.pi := by nlinarith
    have : 2 ≤ Real.pi / u ^ 2 := (le_div_iff₀ (sq_pos_of_pos hu_pos)).mpr (by linarith)
    linarith
  have h0_eq : (mkQ 0 1).toReal = 0 := by norm_num [Q.toReal, mkQ]
  have h1_eq : (mkQ 1 1).toReal = 1 := by norm_num [Q.toReal, mkQ]
  have h2_eq : (mkQ 2 1).toReal = 2 := by norm_num [Q.toReal, mkQ]
  have h6_eq : (mkQ 6 1).toReal = 6 := by norm_num [Q.toReal, mkQ]
  have h72_eq : (mkQ 7 2).toReal = 7 / 2 := by norm_num [Q.toReal, mkQ]
  have hpihi_eq : (mkQ 31416 10000).toReal = 31416 / 10000 := by norm_num [Q.toReal, mkQ]
  induction c generalizing u_lo u_hi x_lo x_hi xs_lo xs_hi with
  | vacuous =>
    have ⟨hxl, hxsl, _, _, _⟩ := cell_bounds hu_ge1 hu_le hx_ge_pi hxs_ge_pi hS_pos hM2_triv
      hM2_pois hM2_star_triv hu_lo hu_hi hulo1 hx_lo hxs_lo
    simp only [checkN7Cert, Bool.or_eq_true] at hok
    rcases hok with h1 | h2
    · linarith [Q.lt_iff.mp h1]
    · cases hxs : xs_hi with
      | none => rw [hxs] at h2; simp at h2
      | some xsh => rw [hxs] at h2; linarith [Q.lt_iff.mp h2, hxs_hi xsh hxs]
  | trivTriv y_t e_t =>
    have ⟨_, _, _, _, hS_le_Sub⟩ := cell_bounds hu_ge1 hu_le hx_ge_pi hxs_ge_pi hS_pos hM2_triv
      hM2_pois hM2_star_triv hu_lo hu_hi hulo1 hx_lo hxs_lo
    simp only [checkN7Cert, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨hwt, hdenom⟩, hSub_lt⟩
    have hdenom_pos : 0 < (cellDenom u_lo u_hi x_lo xs_lo).toReal := by
      have := Q.lt_iff.mp hdenom; rwa [h0_eq] at this
    have hSub := hS_le_Sub hdenom_pos
    have het : e_t.toReal ≤ Real.exp (-Real.pi * u ^ 2) := by
      have h1 := exp_neg_ge_of_witness hwt
      rw [Q.mul_toReal, Q.pow_toReal, hpihi_eq] at h1
      have h2 : Real.exp (-((31416 / 10000 : ℝ) * u_hi.toReal ^ 2)) ≤ Real.exp (-Real.pi * u ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hu2 : u ^ 2 ≤ u_hi.toReal ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
        have hmul : Real.pi * u ^ 2 ≤ (31416 / 10000 : ℝ) * u_hi.toReal ^ 2 :=
          mul_le_mul hpi_hi.le hu2 (by positivity) (by norm_num)
        linarith
      exact le_trans h1 h2
    have hSmin : (1 + 2 * e_t.toReal) ^ 7 - 1 ≤ S := by
      have het_nn : 0 ≤ e_t.toReal := by
        simp only [expWitnessOK, decide_eq_true_eq] at hwt
        exact div_nonneg (by exact_mod_cast hwt.2.2.2.1.le) e_t.den_pos_r.le
      have h1 : (1 + 2 * e_t.toReal) ^ 7 ≤ (1 + 2 * Real.exp (-Real.pi * u ^ 2)) ^ 7 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 7
      linarith
    have hlt := Q.lt_iff.mp hSub_lt
    rw [Q.sub_toReal, Q.pow_toReal, Q.add_toReal, Q.mul_toReal, h1_eq, h2_eq] at hlt
    linarith
  | csTriv y_t e_t y_x e_x =>
    have ⟨_, _, _, hM2_ub, hS_le_Sub⟩ := cell_bounds hu_ge1 hu_le hx_ge_pi hxs_ge_pi hS_pos hM2_triv
      hM2_pois hM2_star_triv hu_lo hu_hi hulo1 hx_lo hxs_lo
    simp only [checkN7Cert, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨hwt, hwx⟩, hdenom⟩, ha0_lt⟩, hrhs_lt⟩
    have hdenom_pos : 0 < (cellDenom u_lo u_hi x_lo xs_lo).toReal := by
      have := Q.lt_iff.mp hdenom; rwa [h0_eq] at this
    have hSub := hS_le_Sub hdenom_pos
    have het : e_t.toReal ≤ Real.exp (-Real.pi * u ^ 2) := by
      have h1 := exp_neg_ge_of_witness hwt
      rw [Q.mul_toReal, Q.pow_toReal, hpihi_eq] at h1
      have h2 : Real.exp (-((31416 / 10000 : ℝ) * u_hi.toReal ^ 2)) ≤ Real.exp (-Real.pi * u ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hu2 : u ^ 2 ≤ u_hi.toReal ^ 2 := pow_le_pow_left₀ hu_pos.le hu_hi 2
        have hmul : Real.pi * u ^ 2 ≤ (31416 / 10000 : ℝ) * u_hi.toReal ^ 2 :=
          mul_le_mul hpi_hi.le hu2 (by positivity) (by norm_num)
        linarith
      exact le_trans h1 h2
    have hSmin : (1 + 2 * e_t.toReal) ^ 7 - 1 ≤ S := by
      have het_nn : 0 ≤ e_t.toReal := by
        simp only [expWitnessOK, decide_eq_true_eq] at hwt
        exact div_nonneg (by exact_mod_cast hwt.2.2.2.1.le) e_t.den_pos_r.le
      have h1 : (1 + 2 * e_t.toReal) ^ 7 ≤ (1 + 2 * Real.exp (-Real.pi * u ^ 2)) ^ 7 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 7
      linarith
    have hex : e_x.toReal ≤ Real.exp (-x_hi.toReal) := exp_neg_ge_of_witness hwx
    have hex_pos : 0 < e_x.toReal := by
      simp only [expWitnessOK, decide_eq_true_eq] at hwx
      exact div_pos (by exact_mod_cast hwx.2.2.2.1) e_x.den_pos_r
    set Sub_r := (cellSub u_lo u_hi x_lo xs_lo).toReal
    have ha0_lt_r : 2 * e_x.toReal < Sub_r := by
      have := Q.lt_iff.mp ha0_lt; rwa [Q.mul_toReal, h2_eq] at this
    have hM2_bot : 6 * x_hi.toReal ^ 2 * (2 * e_x.toReal + (2 * e_x.toReal) ^ 2 / (Sub_r - 2 * e_x.toReal)) ≤ M2 := by
      have ha0_lb : 2 * e_x.toReal ≤ 2 * Real.exp (-x) := by
        have : Real.exp (-x_hi.toReal) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hx2a0 : x_hi.toReal ^ 2 * (2 * e_x.toReal) ≤ x ^ 2 * (2 * Real.exp (-x)) := by
        have hmono := sq_mul_exp_neg_le_of_le hx_ge2 hx_hi
        have h1 : x_hi.toReal ^ 2 * e_x.toReal ≤ x_hi.toReal ^ 2 * Real.exp (-x_hi.toReal) :=
          mul_le_mul_of_nonneg_left hex (sq_nonneg _)
        linarith
      have hfrac : 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal) ≤ 2 * Real.exp (-x) / (S - 2 * Real.exp (-x)) := by
        rw [div_le_div_iff₀ (sub_pos.mpr ha0_lt_r) (sub_pos.mpr hSa0)]
        exact mul_le_mul ha0_lb (by linarith) (sub_pos.mpr hSa0).le (by positivity)
      have h1 : 6 * x_hi.toReal ^ 2 * (2 * e_x.toReal + (2 * e_x.toReal) ^ 2 / (Sub_r - 2 * e_x.toReal)) =
          6 * (x_hi.toReal ^ 2 * (2 * e_x.toReal)) * (1 + 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal)) := by ring
      have h2 : 6 * x ^ 2 * (2 * Real.exp (-x) + (2 * Real.exp (-x)) ^ 2 / (S - 2 * Real.exp (-x))) =
          6 * (x ^ 2 * (2 * Real.exp (-x))) * (1 + 2 * Real.exp (-x) / (S - 2 * Real.exp (-x))) := by ring
      have hnn1 : 0 ≤ 1 + 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal) := by
        have : 0 < Sub_r - 2 * e_x.toReal := sub_pos.mpr ha0_lt_r
        positivity
      have hnn2 : 0 ≤ 6 * (x ^ 2 * (2 * Real.exp (-x))) := by positivity
      have hmul : 6 * (x_hi.toReal ^ 2 * (2 * e_x.toReal)) * (1 + 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal)) ≤
          6 * (x ^ 2 * (2 * Real.exp (-x))) * (1 + 2 * Real.exp (-x) / (S - 2 * Real.exp (-x))) :=
        mul_le_mul (by linarith) (by linarith) hnn1 hnn2
      linarith
    have hlt := Q.lt_iff.mp hrhs_lt
    have hsub_pos : 0 < (Q.sub (cellSub u_lo u_hi x_lo xs_lo) (Q.mul (mkQ 2 1) e_x)).toReal := by
      rw [Q.sub_toReal, Q.mul_toReal, h2_eq]; linarith
    rw [Q.add_toReal, Q.sub_toReal, Q.mul_toReal, Q.mul_toReal, Q.pow_toReal, Q.add_toReal,
      Q.divPos_toReal hsub_pos, Q.pow_toReal, Q.sub_toReal, Q.mul_toReal, h2_eq, h6_eq, h72_eq] at hlt
    split_ifs at hlt with hsign
    · rw [Q.mul_toReal, Q.sub_toReal, h72_eq] at hlt
      have hsign_r : 0 ≤ 7 / 2 - (cellXsl u_hi xs_lo).toReal := by
        have := Q.le_iff.mp hsign; rwa [Q.sub_toReal, h0_eq, h72_eq] at this
      have hmul : (7 / 2 - (cellXsl u_hi xs_lo).toReal) * S ≤ (7 / 2 - (cellXsl u_hi xs_lo).toReal) * Sub_r :=
        mul_le_mul_of_nonneg_left hSub hsign_r
      linarith
    · rw [Q.mul_toReal, Q.sub_toReal, Q.sub_toReal, Q.pow_toReal, Q.add_toReal, Q.mul_toReal,
        h1_eq, h2_eq, h72_eq] at hlt
      have hsign_r : 7 / 2 - (cellXsl u_hi xs_lo).toReal < 0 := by
        have : ¬ (0 : ℝ) ≤ 7 / 2 - (cellXsl u_hi xs_lo).toReal := fun h => by
          apply hsign; apply Q.le_iff.mpr; rw [Q.sub_toReal, h0_eq, h72_eq]; exact h
        linarith
      have hmul : (7 / 2 - (cellXsl u_hi xs_lo).toReal) * S ≤
          (7 / 2 - (cellXsl u_hi xs_lo).toReal) * ((1 + 2 * e_t.toReal) ^ 7 - 1) :=
        mul_le_mul_of_nonpos_left hSmin hsign_r.le
      linarith
  | csCs y_x e_x y_xs e_xs =>
    cases hxs : xs_hi with
    | none => rw [hxs] at hok; simp [checkN7Cert] at hok
    | some xsh =>
      rw [hxs] at hok
      have huhi_pos : 0 < u_hi.toReal := by linarith
      have hxsh_ge : xs ≤ xsh.toReal := hxs_hi xsh hxs
      have ⟨_, _, _, _, hS_le_Sub⟩ := cell_bounds hu_ge1 hu_le hx_ge_pi hxs_ge_pi hS_pos hM2_triv
        hM2_pois hM2_star_triv hu_lo hu_hi hulo1 hx_lo hxs_lo
      simp only [checkN7Cert, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨⟨⟨⟨hwx, hwxs⟩, hdenom⟩, ha0_lt⟩, ha0s_lt⟩, hgap⟩
      have hdenom_pos : 0 < (cellDenom u_lo u_hi x_lo xs_lo).toReal := by
        have := Q.lt_iff.mp hdenom; rwa [h0_eq] at this
      have hSub := hS_le_Sub hdenom_pos
      set Sub_r := (cellSub u_lo u_hi x_lo xs_lo).toReal
      set Ssub_r := u_hi.toReal ^ 7 * (1 + Sub_r) - 1
      have hSs_le : u ^ 7 * (1 + S) - 1 ≤ Ssub_r := by
        have hu7 : u ^ 7 ≤ u_hi.toReal ^ 7 := pow_le_pow_left₀ hu_pos.le hu_hi 7
        have hmul : u ^ 7 * (1 + S) ≤ u_hi.toReal ^ 7 * (1 + Sub_r) :=
          mul_le_mul hu7 (by linarith) (by linarith) (by positivity)
        linarith only [hmul]
      have hex : e_x.toReal ≤ Real.exp (-x_hi.toReal) := exp_neg_ge_of_witness hwx
      have hexs : e_xs.toReal ≤ Real.exp (-xsh.toReal) := exp_neg_ge_of_witness hwxs
      have hex_pos : 0 < e_x.toReal := by
        simp only [expWitnessOK, decide_eq_true_eq] at hwx
        exact div_pos (by exact_mod_cast hwx.2.2.2.1) e_x.den_pos_r
      have hexs_pos : 0 < e_xs.toReal := by
        simp only [expWitnessOK, decide_eq_true_eq] at hwxs
        exact div_pos (by exact_mod_cast hwxs.2.2.2.1) e_xs.den_pos_r
      have ha0_lt_r : 2 * e_x.toReal < Sub_r := by
        have := Q.lt_iff.mp ha0_lt; rwa [Q.mul_toReal, h2_eq] at this
      have ha0s_lt_r : 2 * e_xs.toReal < Ssub_r := by
        have := Q.lt_iff.mp ha0s_lt
        rwa [Q.mul_toReal, Q.sub_toReal, Q.mul_toReal, Q.pow_toReal, Q.add_toReal, h1_eq, h2_eq] at this
      have hM2_bot : 6 * x_hi.toReal ^ 2 * (2 * e_x.toReal + (2 * e_x.toReal) ^ 2 / (Sub_r - 2 * e_x.toReal)) ≤ M2 := by
        have ha0_lb : 2 * e_x.toReal ≤ 2 * Real.exp (-x) := by
          have : Real.exp (-x_hi.toReal) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
          linarith
        have hx2a0 : x_hi.toReal ^ 2 * (2 * e_x.toReal) ≤ x ^ 2 * (2 * Real.exp (-x)) := by
          have hmono := sq_mul_exp_neg_le_of_le hx_ge2 hx_hi
          have h1 : x_hi.toReal ^ 2 * e_x.toReal ≤ x_hi.toReal ^ 2 * Real.exp (-x_hi.toReal) :=
            mul_le_mul_of_nonneg_left hex (sq_nonneg _)
          linarith
        have hfrac : 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal) ≤ 2 * Real.exp (-x) / (S - 2 * Real.exp (-x)) := by
          rw [div_le_div_iff₀ (sub_pos.mpr ha0_lt_r) (sub_pos.mpr hSa0)]
          exact mul_le_mul ha0_lb (by linarith) (sub_pos.mpr hSa0).le (by positivity)
        have h1 : 6 * x_hi.toReal ^ 2 * (2 * e_x.toReal + (2 * e_x.toReal) ^ 2 / (Sub_r - 2 * e_x.toReal)) =
            6 * (x_hi.toReal ^ 2 * (2 * e_x.toReal)) * (1 + 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal)) := by ring
        have h2 : 6 * x ^ 2 * (2 * Real.exp (-x) + (2 * Real.exp (-x)) ^ 2 / (S - 2 * Real.exp (-x))) =
            6 * (x ^ 2 * (2 * Real.exp (-x))) * (1 + 2 * Real.exp (-x) / (S - 2 * Real.exp (-x))) := by ring
        have hnn1 : 0 ≤ 1 + 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal) := by
          have : 0 < Sub_r - 2 * e_x.toReal := sub_pos.mpr ha0_lt_r; positivity
        have hnn2 : 0 ≤ 6 * (x ^ 2 * (2 * Real.exp (-x))) := by positivity
        have hmul : 6 * (x_hi.toReal ^ 2 * (2 * e_x.toReal)) * (1 + 2 * e_x.toReal / (Sub_r - 2 * e_x.toReal)) ≤
            6 * (x ^ 2 * (2 * Real.exp (-x))) * (1 + 2 * Real.exp (-x) / (S - 2 * Real.exp (-x))) :=
          mul_le_mul (by linarith) (by linarith) hnn1 hnn2
        linarith
      have hM2s_bot : (6 / u_hi.toReal ^ 7) * xsh.toReal ^ 2 *
          (2 * e_xs.toReal + (2 * e_xs.toReal) ^ 2 / (Ssub_r - 2 * e_xs.toReal)) ≤ (1 / u ^ 7) * M2_star := by
        have ha0s_lb : 2 * e_xs.toReal ≤ 2 * Real.exp (-xs) := by
          have : Real.exp (-xsh.toReal) ≤ Real.exp (-xs) := Real.exp_le_exp.mpr (by linarith)
          linarith
        have hxs2a0s : xsh.toReal ^ 2 * (2 * e_xs.toReal) ≤ xs ^ 2 * (2 * Real.exp (-xs)) := by
          have hmono := sq_mul_exp_neg_le_of_le hxs_ge2 hxsh_ge
          have h1 : xsh.toReal ^ 2 * e_xs.toReal ≤ xsh.toReal ^ 2 * Real.exp (-xsh.toReal) :=
            mul_le_mul_of_nonneg_left hexs (sq_nonneg _)
          linarith
        have hfrac : 2 * e_xs.toReal / (Ssub_r - 2 * e_xs.toReal) ≤
            2 * Real.exp (-xs) / ((u ^ 7 * (1 + S) - 1) - 2 * Real.exp (-xs)) := by
          rw [div_le_div_iff₀ (sub_pos.mpr ha0s_lt_r) (sub_pos.mpr hSsa0s)]
          exact mul_le_mul ha0s_lb (by linarith) (sub_pos.mpr hSsa0s).le (by positivity)
        have hnn1 : 0 ≤ 1 + 2 * e_xs.toReal / (Ssub_r - 2 * e_xs.toReal) := by
          have : 0 < Ssub_r - 2 * e_xs.toReal := sub_pos.mpr ha0s_lt_r; positivity
        have hnn2 : 0 ≤ 6 * (xs ^ 2 * (2 * Real.exp (-xs))) := by positivity
        have hM2s_raw : 6 * xsh.toReal ^ 2 * (2 * e_xs.toReal + (2 * e_xs.toReal) ^ 2 / (Ssub_r - 2 * e_xs.toReal)) ≤ M2_star := by
          have h1 : 6 * xsh.toReal ^ 2 * (2 * e_xs.toReal + (2 * e_xs.toReal) ^ 2 / (Ssub_r - 2 * e_xs.toReal)) =
              6 * (xsh.toReal ^ 2 * (2 * e_xs.toReal)) * (1 + 2 * e_xs.toReal / (Ssub_r - 2 * e_xs.toReal)) := by ring
          have h2 : 6 * xs ^ 2 * (2 * Real.exp (-xs) + (2 * Real.exp (-xs)) ^ 2 / ((u ^ 7 * (1 + S) - 1) - 2 * Real.exp (-xs))) =
              6 * (xs ^ 2 * (2 * Real.exp (-xs))) * (1 + 2 * Real.exp (-xs) / ((u ^ 7 * (1 + S) - 1) - 2 * Real.exp (-xs))) := by ring
          have hmul : 6 * (xsh.toReal ^ 2 * (2 * e_xs.toReal)) * (1 + 2 * e_xs.toReal / (Ssub_r - 2 * e_xs.toReal)) ≤
              6 * (xs ^ 2 * (2 * Real.exp (-xs))) *
                (1 + 2 * Real.exp (-xs) / ((u ^ 7 * (1 + S) - 1) - 2 * Real.exp (-xs))) :=
            mul_le_mul (by linarith) (by linarith) hnn1 hnn2
          linarith
        have hu7_inv : 1 / u_hi.toReal ^ 7 ≤ 1 / u ^ 7 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hu_pos.le hu_hi 7)
        have hM2s_nn : 0 ≤ 6 * xsh.toReal ^ 2 * (2 * e_xs.toReal + (2 * e_xs.toReal) ^ 2 / (Ssub_r - 2 * e_xs.toReal)) := by
          have : 0 < Ssub_r - 2 * e_xs.toReal := sub_pos.mpr ha0s_lt_r; positivity
        calc (6 / u_hi.toReal ^ 7) * xsh.toReal ^ 2 *
              (2 * e_xs.toReal + (2 * e_xs.toReal) ^ 2 / (Ssub_r - 2 * e_xs.toReal))
            = (1 / u_hi.toReal ^ 7) * (6 * xsh.toReal ^ 2 *
              (2 * e_xs.toReal + (2 * e_xs.toReal) ^ 2 / (Ssub_r - 2 * e_xs.toReal))) := by ring
          _ ≤ (1 / u ^ 7) * M2_star := mul_le_mul hu7_inv hM2s_raw hM2s_nn (by positivity)
      have hgap_r := Q.lt_iff.mp hgap
      have hsub1 : 0 < (Q.sub (cellSub u_lo u_hi x_lo xs_lo) (Q.mul (mkQ 2 1) e_x)).toReal := by
        rw [Q.sub_toReal, Q.mul_toReal, h2_eq]; linarith
      have hsub2 : 0 < (Q.sub (Q.sub (Q.mul (Q.pow u_hi 7) (Q.add (mkQ 1 1) (cellSub u_lo u_hi x_lo xs_lo))) (mkQ 1 1))
          (Q.mul (mkQ 2 1) e_xs)).toReal := by
        rw [Q.sub_toReal, Q.sub_toReal, Q.mul_toReal, Q.pow_toReal, Q.add_toReal, Q.mul_toReal, h1_eq, h2_eq]
        exact sub_pos.mpr ha0s_lt_r
      have hu7_pos : 0 < (Q.pow u_hi 7).toReal := by rw [Q.pow_toReal]; positivity
      simp only [Q.mul_toReal, Q.add_toReal, Q.sub_toReal, Q.pow_toReal,
        Q.divPos_toReal hsub1, Q.divPos_toReal hsub2, Q.divPos_toReal hu7_pos,
        h1_eq, h2_eq, h6_eq, h72_eq] at hgap_r
      linarith only [hgap_r, hM2_bot, hM2s_bot, hM2_pois, hSub]
  | splitU mid lo hi ih_lo ih_hi =>
    simp only [checkN7Cert, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨hulo_mid, hmid_uhi⟩, hlo⟩, hhi⟩
    have hulo_mid_r := Q.le_iff.mp hulo_mid
    have hmid_uhi_r := Q.le_iff.mp hmid_uhi
    by_cases h : u ≤ mid.toReal
    · exact ih_lo hu_lo h hulo1 (le_trans hmid_uhi_r huhi65) hx_lo hx_hi hxs_lo hxs_hi hlo
    · push_neg at h
      exact ih_hi h.le hu_hi (le_trans hulo1 hulo_mid_r) huhi65 hx_lo hx_hi hxs_lo hxs_hi hhi
  | splitX mid lo hi ih_lo ih_hi =>
    simp only [checkN7Cert, Bool.and_eq_true] at hok
    by_cases h : x ≤ mid.toReal
    · exact ih_lo hu_lo hu_hi hulo1 huhi65 hx_lo h hxs_lo hxs_hi hok.1
    · push_neg at h
      exact ih_hi hu_lo hu_hi hulo1 huhi65 h.le hx_hi hxs_lo hxs_hi hok.2
  | splitXs mid lo hi ih_lo ih_hi =>
    simp only [checkN7Cert, Bool.and_eq_true] at hok
    by_cases h : xs ≤ mid.toReal
    · exact ih_lo hu_lo hu_hi hulo1 huhi65 hx_lo hx_hi hxs_lo (fun xsh hx => by
        cases hx; exact h) hok.1
    · push_neg at h
      exact ih_hi hu_lo hu_hi hulo1 huhi65 hx_lo hx_hi h.le hxs_hi hok.2

/-- Exact 78-leaf rational certificate covering $u \in [1, 1.197]$, $x \in [3.1415, 4.5]$, $x^* \ge 0$. -/
private def n7Cert : N7Cert :=
  .splitU (mkQ 549 500)
    (.splitU (mkQ 1049 1000)
      (.splitX (mkQ 191 50)
        (.splitXs (mkQ 16 5)
          (.splitU (mkQ 128 125)
            (.csCs (mkQ 16121 10000) (mkQ 137 6250) (mkQ 14919 10000) (mkQ 2037 50000))
            (.csTriv (mkQ 7703 5000) (mkQ 3151 100000) (mkQ 16121 10000) (mkQ 137 6250)))
          (.csTriv (mkQ 7703 5000) (mkQ 3151 100000) (mkQ 16121 10000) (mkQ 137 6250)))
        (.splitU (mkQ 128 125)
          (.splitX (mkQ 104 25)
            (.splitXs (mkQ 19 5)
              (.splitXs (mkQ 17 5)
                (.csCs (mkQ 16821 10000) (mkQ 39 2500) (mkQ 956 625) (mkQ 3337 100000))
                (.splitXs (mkQ 18 5)
                  (.csCs (mkQ 16821 10000) (mkQ 39 2500) (mkQ 3921 2500) (mkQ 2731 100000))
                  (.csCs (mkQ 16821 10000) (mkQ 39 2500) (mkQ 16081 10000) (mkQ 559 25000))))
              (.csTriv (mkQ 3019 2000) (mkQ 3709 100000) (mkQ 16821 10000) (mkQ 39 2500)))
            (.splitX (mkQ 433 100)
              (.splitXs (mkQ 21 5)
                (.splitXs (mkQ 18 5)
                  (.splitXs (mkQ 33 10)
                    (.csCs (mkQ 8591 5000) (mkQ 329 25000) (mkQ 7553 5000) (mkQ 461 12500))
                    (.csCs (mkQ 8591 5000) (mkQ 329 25000) (mkQ 3921 2500) (mkQ 2731 100000)))
                  (.splitXs (mkQ 39 10)
                    (.splitU (mkQ 253 250)
                      (.csCs (mkQ 8591 5000) (mkQ 329 25000) (mkQ 16283 10000) (mkQ 2023 100000))
                      (.csCs (mkQ 8591 5000) (mkQ 329 25000) (mkQ 16283 10000) (mkQ 2023 100000)))
                    (.splitU (mkQ 253 250)
                      (.splitXs (mkQ 81 20)
                        (.csCs (mkQ 8591 5000) (mkQ 329 25000) (mkQ 16591 10000) (mkQ 1741 100000))
                        (.splitX (mkQ 106 25)
                          (.csTriv (mkQ 14951 10000) (mkQ 801 20000) (mkQ 1699 1000) (mkQ 9 625))
                          (.csCs (mkQ 8591 5000) (mkQ 329 25000) (mkQ 3381 2000) (mkQ 1499 100000))))
                      (.csTriv (mkQ 3019 2000) (mkQ 3709 100000) (mkQ 8591 5000) (mkQ 329 25000)))))
                (.csTriv (mkQ 3019 2000) (mkQ 3709 100000) (mkQ 8591 5000) (mkQ 329 25000)))
              (.splitU (mkQ 253 250)
                (.splitXs (mkQ 41 10)
                  (.splitXs (mkQ 179 50)
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 3911 2500) (mkQ 2787 100000))
                    (.splitXs (mkQ 96 25)
                      (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 16161 10000) (mkQ 2149 100000))
                      (.splitXs (mkQ 397 100)
                        (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 8213 5000) (mkQ 943 50000))
                        (.splitX (mkQ 221 50)
                          (.csCs (mkQ 1086 625) (mkQ 1203 100000) (mkQ 3339 2000) (mkQ 207 12500))
                          (.splitU (mkQ 503 500)
                            (.trivTriv (mkQ 186 125) (mkQ 26 625))
                            (.trivTriv (mkQ 14951 10000) (mkQ 801 20000)))))))
                  (.trivTriv (mkQ 14951 10000) (mkQ 801 20000)))
                (.splitXs (mkQ 41 10)
                  (.splitXs (mkQ 71 20)
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 7793 5000) (mkQ 2871 100000))
                    (.splitXs (mkQ 191 50)
                      (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 16121 10000) (mkQ 137 6250))
                      (.splitXs (mkQ 99 25)
                        (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 3281 2000) (mkQ 953 50000))
                        (.splitX (mkQ 221 50)
                          (.csTriv (mkQ 3019 2000) (mkQ 3709 100000) (mkQ 1086 625) (mkQ 1203 100000))
                          (.splitU (mkQ 509 500)
                            (.trivTriv (mkQ 15023 10000) (mkQ 1927 50000))
                            (.trivTriv (mkQ 3019 2000) (mkQ 3709 100000)))))))
                  (.trivTriv (mkQ 3019 2000) (mkQ 3709 100000))))))
          (.splitXs (mkQ 19 5)
            (.splitXs (mkQ 333 100)
              (.splitX (mkQ 104 25)
                (.csCs (mkQ 16821 10000) (mkQ 39 2500) (mkQ 15163 10000) (mkQ 1789 50000))
                (.splitXs (mkQ 309 100)
                  (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 2943 2000) (mkQ 4549 100000))
                  (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 15163 10000) (mkQ 1789 50000))))
              (.splitX (mkQ 104 25)
                (.csTriv (mkQ 7703 5000) (mkQ 3151 100000) (mkQ 16821 10000) (mkQ 39 2500))
                (.splitXs (mkQ 89 25)
                  (.splitU (mkQ 259 250)
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 3121 2000) (mkQ 2843 100000))
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 3121 2000) (mkQ 2843 100000)))
                  (.splitU (mkQ 259 250)
                    (.splitX (mkQ 433 100)
                      (.csTriv (mkQ 15243 10000) (mkQ 3431 100000) (mkQ 8591 5000) (mkQ 329 25000))
                      (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 16081 10000) (mkQ 559 25000)))
                    (.csTriv (mkQ 7703 5000) (mkQ 3151 100000) (mkQ 17551 10000) (mkQ 111 10000))))))
            (.csTriv (mkQ 7703 5000) (mkQ 3151 100000) (mkQ 17551 10000) (mkQ 111 10000)))))
      (.splitXs (mkQ 33 10)
        (.splitX (mkQ 199 50)
          (.csTriv (mkQ 2007 1250) (mkQ 283 12500) (mkQ 16447 10000) (mkQ 1867 100000))
          (.splitXs (mkQ 59 20)
            (.splitU (mkQ 537 500)
              (.splitX (mkQ 106 25)
                (.csCs (mkQ 1699 1000) (mkQ 9 625) (mkQ 723 500) (mkQ 5231 100000))
                (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 723 500) (mkQ 5231 100000)))
              (.splitX (mkQ 106 25)
                (.csTriv (mkQ 2007 1250) (mkQ 283 12500) (mkQ 1699 1000) (mkQ 9 625))
                (.splitXs (mkQ 139 50)
                  (.splitU (mkQ 543 500)
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 3539 2500) (mkQ 6201 100000))
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 3539 2500) (mkQ 6201 100000)))
                  (.splitU (mkQ 543 500)
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 723 500) (mkQ 5231 100000))
                    (.csTriv (mkQ 2007 1250) (mkQ 283 12500) (mkQ 17551 10000) (mkQ 111 10000))))))
            (.splitU (mkQ 537 500)
              (.splitX (mkQ 106 25)
                (.csTriv (mkQ 1573 1000) (mkQ 2667 100000) (mkQ 1699 1000) (mkQ 9 625))
                (.splitU (mkQ 531 500)
                  (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 7553 5000) (mkQ 461 12500))
                  (.splitXs (mkQ 78 25)
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 1477 1000) (mkQ 883 20000))
                    (.csTriv (mkQ 1573 1000) (mkQ 2667 100000) (mkQ 17551 10000) (mkQ 111 10000)))))
              (.csTriv (mkQ 2007 1250) (mkQ 283 12500) (mkQ 17551 10000) (mkQ 111 10000)))))
        (.csTriv (mkQ 2007 1250) (mkQ 283 12500) (mkQ 17551 10000) (mkQ 111 10000))))
    (.splitXs (mkQ 14 5)
      (.splitU (mkQ 287 250)
        (.splitX (mkQ 207 50)
          (.csTriv (mkQ 16779 10000) (mkQ 1591 100000) (mkQ 16779 10000) (mkQ 1591 100000))
          (.splitU (mkQ 1123 1000)
            (.splitX (mkQ 108 25)
              (.csTriv (mkQ 1641 1000) (mkQ 1901 100000) (mkQ 17161 10000) (mkQ 1329 100000))
              (.splitU (mkQ 111 100)
                (.splitXs (mkQ 267 100)
                  (.splitX (mkQ 441 100)
                    (.csTriv (mkQ 1014 625) (mkQ 2083 100000) (mkQ 3471 2000) (mkQ 243 20000))
                    (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 6981 5000) (mkQ 1731 25000)))
                  (.csTriv (mkQ 1014 625) (mkQ 2083 100000) (mkQ 17551 10000) (mkQ 111 10000)))
                (.splitXs (mkQ 53 20)
                  (.splitU (mkQ 279 250)
                    (.splitX (mkQ 441 100)
                      (.csTriv (mkQ 16309 10000) (mkQ 1997 100000) (mkQ 3471 2000) (mkQ 243 20000))
                      (.splitXs (mkQ 259 100)
                        (.csCs (mkQ 17551 10000) (mkQ 111 10000) (mkQ 864 625) (mkQ 7497 100000))
                        (.csTriv (mkQ 16309 10000) (mkQ 1997 100000) (mkQ 17551 10000) (mkQ 111 10000))))
                    (.splitX (mkQ 441 100)
                      (.csTriv (mkQ 1641 1000) (mkQ 1901 100000) (mkQ 3471 2000) (mkQ 243 20000))
                      (.csTriv (mkQ 1641 1000) (mkQ 1901 100000) (mkQ 17551 10000) (mkQ 111 10000))))
                  (.csTriv (mkQ 1641 1000) (mkQ 1901 100000) (mkQ 17551 10000) (mkQ 111 10000)))))
            (.splitXs (mkQ 259 100)
              (.splitX (mkQ 108 25)
                (.csTriv (mkQ 16779 10000) (mkQ 1591 100000) (mkQ 17161 10000) (mkQ 1329 100000))
                (.splitU (mkQ 142 125)
                  (.splitU (mkQ 113 100)
                    (.csTriv (mkQ 16511 10000) (mkQ 181 10000) (mkQ 17551 10000) (mkQ 111 10000))
                    (.csTriv (mkQ 83 50) (mkQ 867 50000) (mkQ 17551 10000) (mkQ 111 10000)))
                  (.csTriv (mkQ 16779 10000) (mkQ 1591 100000) (mkQ 17551 10000) (mkQ 111 10000))))
              (.csTriv (mkQ 16779 10000) (mkQ 1591 100000) (mkQ 17551 10000) (mkQ 111 10000)))))
        (.splitU (mkQ 293 250)
          (.splitXs (mkQ 127 50)
            (.splitX (mkQ 108 25)
              (.csTriv (mkQ 343 200) (mkQ 167 12500) (mkQ 17161 10000) (mkQ 1329 100000))
              (.splitU (mkQ 29 25)
                (.csTriv (mkQ 16963 10000) (mkQ 729 50000) (mkQ 17551 10000) (mkQ 111 10000))
                (.csTriv (mkQ 343 200) (mkQ 167 12500) (mkQ 17551 10000) (mkQ 111 10000))))
            (.csTriv (mkQ 343 200) (mkQ 167 12500) (mkQ 17551 10000) (mkQ 111 10000)))
          (.splitXs (mkQ 5 2)
            (.splitU (mkQ 148 125)
              (.csTriv (mkQ 8671 5000) (mkQ 611 50000) (mkQ 17551 10000) (mkQ 111 10000))
              (.csTriv (mkQ 8777 5000) (mkQ 1109 100000) (mkQ 17551 10000) (mkQ 111 10000)))
            (.csTriv (mkQ 8777 5000) (mkQ 1109 100000) (mkQ 17551 10000) (mkQ 111 10000)))))
      (.csTriv (mkQ 8777 5000) (mkQ 1109 100000) (mkQ 17551 10000) (mkQ 111 10000)))

private lemma n7Cert_ok :
    checkN7Cert (mkQ 1 1) (mkQ 1197 1000) (mkQ 31415 10000) (mkQ 9 2) (mkQ 0 1) none n7Cert = true := by
  decide

/-- **Unconditional Algebraic Contradiction for $n = 7$ (ALL $t \in [1, \frac{9}{2\pi}]$)**:
Combining the primal and dual Cauchy–Schwarz lower bounds with $M_2$-Poisson and
$1 + S \ge (1 + 2 e^{-\pi t})^7$ yields a contradiction for ALL $t \in [1, \frac{9}{2\pi}]$. -/
theorem contradiction_n7
    (t L L_star S M2 M2_star : ℝ)
    (ht_ge : 1 ≤ t) (ht_le : t ≤ 9 / (2 * Real.pi))
    (hL_ge : 1 ≤ L) (hL_le : L ^ 2 ≤ 9 / (2 * Real.pi * t))
    (hLs_ge : 1 ≤ L_star)
    (hS : 2 * Real.exp (-Real.pi * t * L ^ 2) < S)
    (hS_star : 2 * Real.exp (-Real.pi * L_star ^ 2 / t) < t ^ ((7 : ℝ) / 2) * (1 + S) - 1)
    (hS_lb : (1 + 2 * Real.exp (-Real.pi * t)) ^ 7 ≤ 1 + S)
    (hM2_cs : 6 * (Real.pi * t * L ^ 2) ^ 2 *
      (2 * Real.exp (-Real.pi * t * L ^ 2) +
        (2 * Real.exp (-Real.pi * t * L ^ 2)) ^ 2 /
          (S - 2 * Real.exp (-Real.pi * t * L ^ 2))) ≤ M2)
    (hM2_triv : Real.pi * t * L ^ 2 * S ≤ M2)
    (hM2_pois : M2 + t ^ (-(7 : ℝ) / 2) * M2_star = (7 / 2 : ℝ) * (1 + S))
    (hM2_star_triv : (Real.pi * L_star ^ 2 / t) * (t ^ ((7 : ℝ) / 2) * (1 + S) - 1) ≤ M2_star)
    (hM2_star_cs : 6 * (Real.pi * L_star ^ 2 / t) ^ 2 *
      (2 * Real.exp (-Real.pi * L_star ^ 2 / t) +
        (2 * Real.exp (-Real.pi * L_star ^ 2 / t)) ^ 2 /
          ((t ^ ((7 : ℝ) / 2) * (1 + S) - 1) - 2 * Real.exp (-Real.pi * L_star ^ 2 / t))) ≤ M2_star) :
    False := by
  have ht_pos : 0 < t := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  set u := Real.sqrt t
  have hu2 : u ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hu_ge1 : 1 ≤ u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht_ge
  have hu_le1197 : u ≤ 1197 / 1000 := by
    have ht_ub : t ≤ (1197 / 1000 : ℝ) ^ 2 := by
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp ht_le
      nlinarith
    calc u = Real.sqrt t := rfl
      _ ≤ Real.sqrt ((1197 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt ht_ub
      _ = 1197 / 1000 := Real.sqrt_sq (by norm_num)
  have hu_le65 : u ≤ 6 / 5 := by linarith
  have hu_pos : 0 < u := by linarith
  have ht72 : t ^ ((7 : ℝ) / 2) = u ^ 7 := by
    rw [← hu2, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
    norm_num
  have htm72 : t ^ (-(7 : ℝ) / 2) = 1 / u ^ 7 := by
    rw [← hu2, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
    rw [show ((2 : ℕ) : ℝ) * (-(7 : ℝ) / 2) = -((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hu_pos.le, Real.rpow_natCast, one_div]
  set x := Real.pi * t * L ^ 2
  set xs := Real.pi * L_star ^ 2 / t
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hLs2 : 1 ≤ L_star ^ 2 := by nlinarith
  have hx_ge_pi : Real.pi * u ^ 2 ≤ x := by
    rw [hu2]
    have : Real.pi * t * 1 ≤ Real.pi * t * L ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    linarith
  have hxs_ge_pi : Real.pi / u ^ 2 ≤ xs := by
    rw [hu2]
    have : Real.pi * 1 ≤ Real.pi * L_star ^ 2 := mul_le_mul_of_nonneg_left hLs2 (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
  have hx_ge : (31415 / 10000 : ℝ) ≤ x := by
    have : Real.pi * 1 ≤ Real.pi * u ^ 2 := mul_le_mul_of_nonneg_left (by rw [hu2]; exact ht_ge) (by positivity)
    linarith
  have hx_le : x ≤ 9 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hL_le (by positivity : 0 ≤ Real.pi * t)
    have hcancel : Real.pi * t * (9 / (2 * Real.pi * t)) = 9 / 2 := by field_simp
    linarith
  have hxs_ge0 : (0 : ℝ) ≤ xs := by positivity
  have hSa0 : 2 * Real.exp (-x) < S := by
    have : -Real.pi * t * L ^ 2 = -x := by ring
    rwa [← this]
  have hSsa0s : 2 * Real.exp (-xs) < u ^ 7 * (1 + S) - 1 := by
    rw [← ht72]
    have : -Real.pi * L_star ^ 2 / t = -xs := by ring
    rwa [← this]
  have hS_lb' : (1 + 2 * Real.exp (-Real.pi * u ^ 2)) ^ 7 ≤ 1 + S := by rwa [hu2]
  have hM2_cs' : 6 * x ^ 2 * (2 * Real.exp (-x) + (2 * Real.exp (-x)) ^ 2 / (S - 2 * Real.exp (-x))) ≤ M2 := by
    have : -Real.pi * t * L ^ 2 = -x := by ring
    rwa [← this]
  have hM2_pois' : M2 + (1 / u ^ 7) * M2_star = (7 / 2 : ℝ) * (1 + S) := by rwa [← htm72]
  have hM2_star_triv' : xs * (u ^ 7 * (1 + S) - 1) ≤ M2_star := by rwa [← ht72]
  have hM2_star_cs' : 6 * xs ^ 2 * (2 * Real.exp (-xs) +
      (2 * Real.exp (-xs)) ^ 2 / ((u ^ 7 * (1 + S) - 1) - 2 * Real.exp (-xs))) ≤ M2_star := by
    have hxs_neg : -Real.pi * L_star ^ 2 / t = -xs := by simp only [xs]; ring
    rw [ht72, hxs_neg] at hM2_star_cs
    exact hM2_star_cs
  have hok := n7Cert_ok
  generalize n7Cert = cert at hok
  exact checkN7Cert_sound hu_ge1 hu_le65 hx_ge_pi hxs_ge_pi hSa0 hSsa0s hS_lb'
    hM2_cs' hM2_triv hM2_pois' hM2_star_triv' hM2_star_cs' cert
    (by simp only [Q.toReal, mkQ]; norm_num; exact hu_ge1)
    (by simp only [Q.toReal, mkQ]; norm_num; exact hu_le1197)
    (by simp only [Q.toReal, mkQ]; norm_num)
    (by simp only [Q.toReal, mkQ]; norm_num)
    (by simp only [Q.toReal, mkQ]; norm_num; linarith [hx_ge])
    (by simp only [Q.toReal, mkQ]; norm_num; exact hx_le)
    (by simp only [Q.toReal, mkQ]; norm_num; exact hxs_ge0)
    (fun _ h => by cases h) hok

end StableTheta.ElementaryProof
