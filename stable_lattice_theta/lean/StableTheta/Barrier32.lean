import Mathlib

/-!
# Sharp All-Dimension Structural Barriers (`StableTheta.Barrier32`)

This standalone module formalizes two sharp structural theorems for the
Regev–Stephens-Davidowitz stable-lattice theta conjecture:

1. **Theorem A (`universal_dual_packing_bound`)**: The 6-line universal all-$n$
   lower bound on the dual shortest vector length $\lambda_1(\Lambda^*)$ of any
   interior local maximizer (from dual-shortest-vector quantization, eutaxy,
   and $\Delta \Theta \le 0$):
   $$K \le \left(\sqrt{\frac{n-1}{n}} + \sqrt{\frac{n+2}{2n}}\right)^2,
     \qquad
     (\lambda_1^*)^2 \ge \frac{\pi t}{\left(\sqrt{\frac{n-1}{n}} + \sqrt{\frac{n+2}{2n}}\right)^2},$$
   with explicit corollaries $> \frac{\pi}{3} t > 1.047 t$ for all $n \ge 2$,
   $> 1.048 t$ for all $n \ge 5$, and $> 1.05 t$ for all $n \ge 6$.

2. **Theorem B (`extremal_32_strict_local_max_hessian`)**: For the extremal
   32-dimensional even unimodular theta series
   $\Theta_{32}(q) = E_4(q)^4 - 960 E_4(q) \Delta(q) = \sum_{m \ge 0} a_m q^m$,
   at $t = 1$ ($q = e^{-2\pi}$):
   $$\frac{2}{34} \sum_{m \ge 0} (2\pi m)^2 a_m e^{-2\pi m}
     < \sum_{m \ge 0} (2\pi m) a_m e^{-2\pi m},$$
   proving that the full Hessian at any spherical 4-design extremal 32-dimensional
   lattice (such as $BW_{32}$ or $L(QR_{32})$) is strictly negative-definite at $t = 1$.
-/

namespace StableTheta.Barrier32

open scoped BigOperators

/-! ### Part 1: Theorem A — Universal Dual Packing Lower Bound -/

/-- Cauchy–Schwarz for nonnegative summable weights `p : ι → ℝ`. -/
lemma tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {p u v : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hu : Summable (fun i => p i * u i ^ 2))
    (hv : Summable (fun i => p i * v i ^ 2)) :
    ∑' i, p i * u i * v i ≤
      Real.sqrt (∑' i, p i * u i ^ 2) * Real.sqrt (∑' i, p i * v i ^ 2) := by
  have huv_abs : Summable (fun i => |p i * u i * v i|) := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
      ((hu.add hv).mul_left (1 / 2 : ℝ))
    have h1 : |u i * v i| ≤ (u i ^ 2 + v i ^ 2) / 2 := by
      have hsq : 0 ≤ (|u i| - |v i|) ^ 2 := sq_nonneg _
      have : |u i * v i| = |u i| * |v i| := abs_mul _ _
      rw [this]
      nlinarith [sq_abs (u i), sq_abs (v i)]
    calc |p i * u i * v i|
        = p i * |u i * v i| := by
          rw [mul_assoc, abs_mul, abs_of_nonneg (hp i)]
      _ ≤ p i * ((u i ^ 2 + v i ^ 2) / 2) := mul_le_mul_of_nonneg_left h1 (hp i)
      _ = 1 / 2 * (p i * u i ^ 2 + p i * v i ^ 2) := by ring
  have huv : Summable (fun i => p i * u i * v i) := huv_abs.of_abs
  set A := ∑' i, p i * u i ^ 2
  set B := ∑' i, p i * v i ^ 2
  set C := ∑' i, p i * u i * v i
  have hA : 0 ≤ A := tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
  have hB : 0 ≤ B := tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * C + c ^ 2 * B := by
    intro c
    have hsum : Summable (fun i => p i * (u i - c * v i) ^ 2) := by
      have heq : (fun i => p i * (u i - c * v i) ^ 2) =
          (fun i => p i * u i ^ 2 - 2 * c * (p i * u i * v i) + c ^ 2 * (p i * v i ^ 2)) := by
        ext i; ring
      rw [heq]
      exact (hu.sub (huv.mul_left (2 * c))).add (hv.mul_left (c ^ 2))
    have hnn : 0 ≤ ∑' i, p i * (u i - c * v i) ^ 2 :=
      tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
    have heq : ∑' i, p i * (u i - c * v i) ^ 2 = A - 2 * c * C + c ^ 2 * B := by
      have h1 : (fun i => p i * (u i - c * v i) ^ 2) =
          (fun i => (p i * u i ^ 2 - 2 * c * (p i * u i * v i)) + c ^ 2 * (p i * v i ^ 2)) := by
        ext i; ring
      rw [h1, (hu.sub (huv.mul_left (2 * c))).tsum_add (hv.mul_left (c ^ 2)),
        hu.tsum_sub (huv.mul_left (2 * c)), tsum_mul_left, tsum_mul_left]
    linarith
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hB0 : B = 0
    · have h0 : ∀ c : ℝ, 0 ≤ A - 2 * c * C := by
        intro c; specialize hquad c; rw [hB0] at hquad; linarith
      have hC0 : C = 0 := by
        by_contra hne
        specialize h0 ((A + 1) / (2 * C))
        have : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp
        linarith
      rw [hC0, hB0]; norm_num
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h1 := hquad (C / B)
      have h2 : A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B := by
        field_simp; ring
      rw [h2] at h1
      have h3 : C ^ 2 / B ≤ A := by linarith
      exact (div_le_iff₀ hBpos).mp h3
  have hsqrt : |C| ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hC2
  exact le_trans (le_abs_self C) hsqrt

/-- $L^2$ triangle inequality for nonnegative summable weights. -/
lemma sqrt_tsum_add_le {ι : Type*} {p u v : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i)
    (hu : Summable (fun i => p i * u i ^ 2))
    (hv : Summable (fun i => p i * v i ^ 2)) :
    Real.sqrt (∑' i, p i * (u i + v i) ^ 2) ≤
      Real.sqrt (∑' i, p i * u i ^ 2) + Real.sqrt (∑' i, p i * v i ^ 2) := by
  have huv_abs : Summable (fun i => |p i * u i * v i|) := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
      ((hu.add hv).mul_left (1 / 2 : ℝ))
    have h1 : |u i * v i| ≤ (u i ^ 2 + v i ^ 2) / 2 := by
      have hsq : 0 ≤ (|u i| - |v i|) ^ 2 := sq_nonneg _
      rw [abs_mul]; nlinarith [sq_abs (u i), sq_abs (v i)]
    calc |p i * u i * v i|
        = p i * |u i * v i| := by rw [mul_assoc, abs_mul, abs_of_nonneg (hp i)]
      _ ≤ p i * ((u i ^ 2 + v i ^ 2) / 2) := mul_le_mul_of_nonneg_left h1 (hp i)
      _ = 1 / 2 * (p i * u i ^ 2 + p i * v i ^ 2) := by ring
  have huv : Summable (fun i => p i * u i * v i) := huv_abs.of_abs
  have hexp : ∑' i, p i * (u i + v i) ^ 2 =
      (∑' i, p i * u i ^ 2) + 2 * (∑' i, p i * u i * v i) + (∑' i, p i * v i ^ 2) := by
    have h1 : (fun i => p i * (u i + v i) ^ 2) =
        (fun i => (p i * u i ^ 2 + 2 * (p i * u i * v i)) + p i * v i ^ 2) := by
      ext i; ring
    rw [h1, (hu.add (huv.mul_left 2)).tsum_add hv, hu.tsum_add (huv.mul_left 2), tsum_mul_left]
  have hcs := tsum_mul_le_sqrt_mul_sqrt hp hu hv
  have hA : 0 ≤ ∑' i, p i * u i ^ 2 := tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
  have hB : 0 ≤ ∑' i, p i * v i ^ 2 := tsum_nonneg (fun i => mul_nonneg (hp i) (sq_nonneg _))
  have hle : ∑' i, p i * (u i + v i) ^ 2 ≤
      (Real.sqrt (∑' i, p i * u i ^ 2) + Real.sqrt (∑' i, p i * v i ^ 2)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  calc Real.sqrt (∑' i, p i * (u i + v i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑' i, p i * u i ^ 2) + Real.sqrt (∑' i, p i * v i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (∑' i, p i * u i ^ 2) + Real.sqrt (∑' i, p i * v i ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Theorem A (`universal_dual_packing_bound`)**:
For any $n \ge 2$, $t > 0$, $\lambda_1^* > 0$, and any nonnegative summable weight family
satisfying dual-shortest-vector quantization $Z^2 \in \{0\} \cup [K, \infty)$
(with $K = \pi t / (\lambda_1^*)^2$), eutaxy $\mathbb{E}[Z^2] = \frac{1}{n}\mathbb{E}[W]$,
Laplacian $\mathbb{E}[W^2] \le \frac{n+2}{2}\mathbb{E}[W]$, and directional Hessian
$\operatorname{Var}(Z^2 - W/n) \le \frac{n-1}{n}\mathbb{E}[Z^2]$:
$$K \le \left(\sqrt{\frac{n-1}{n}} + \sqrt{\frac{n+2}{2n}}\right)^2
  \quad\text{and}\quad
  (\lambda_1^*)^2 \ge \frac{\pi t}{\left(\sqrt{\frac{n-1}{n}} + \sqrt{\frac{n+2}{2n}}\right)^2}.$$ -/
theorem universal_dual_packing_bound
    {ι : Type*} (n : ℕ) (hn : 2 ≤ n) (t lambda1_star : ℝ)
    (ht : 0 < t) (hlam : 0 < lambda1_star)
    (p W Z : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hW2 : Summable (fun i => p i * W i ^ 2))
    (hZ2 : Summable (fun i => p i * Z i ^ 2))
    (hZ4 : Summable (fun i => p i * Z i ^ 4))
    (hVar : Summable (fun i => p i * (Z i ^ 2 - W i / (n : ℝ)) ^ 2))
    (h_quant : ∀ i, Z i ^ 2 = 0 ∨ Real.pi * t / lambda1_star ^ 2 ≤ Z i ^ 2)
    (h_pos : 0 < ∑' i, p i * Z i ^ 2)
    (h_eutaxy : ∑' i, p i * Z i ^ 2 = (1 / (n : ℝ)) * ∑' i, p i * W i)
    (h_lap : ∑' i, p i * W i ^ 2 ≤ ((n : ℝ) + 2) / 2 * ∑' i, p i * W i)
    (h_var : ∑' i, p i * (Z i ^ 2 - W i / (n : ℝ)) ^ 2 ≤
      ((n : ℝ) - 1) / (n : ℝ) * ∑' i, p i * Z i ^ 2) :
    Real.pi * t / lambda1_star ^ 2 ≤
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 ∧
    Real.pi * t /
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 ≤
      lambda1_star ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set K : ℝ := Real.pi * t / lambda1_star ^ 2
  have hK_pos : 0 < K := by positivity
  set EZ2 : ℝ := ∑' i, p i * Z i ^ 2
  -- Step 1: Quantization gives E[Z^4] ≥ K * E[Z^2]
  have hZ4_lb : K * EZ2 ≤ ∑' i, p i * Z i ^ 4 := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) (hZ2.mul_left K) hZ4
    rcases h_quant i with h0 | hge
    · have : Z i ^ 4 = 0 := by rw [show Z i ^ 4 = (Z i ^ 2) ^ 2 by ring, h0]; norm_num
      rw [h0, this]; simp
    · have hnn : 0 ≤ Z i ^ 2 := sq_nonneg _
      have h1 : K * Z i ^ 2 ≤ Z i ^ 4 := by
        calc K * Z i ^ 2 ≤ Z i ^ 2 * Z i ^ 2 := mul_le_mul_of_nonneg_right hge hnn
          _ = Z i ^ 4 := by ring
      calc K * (p i * Z i ^ 2) = p i * (K * Z i ^ 2) := by ring
        _ ≤ p i * Z i ^ 4 := mul_le_mul_of_nonneg_left h1 (hp i)
  -- Step 2: L^2 triangle inequality on Z^2 = (Z^2 - W/n) + W/n
  have hWn2 : Summable (fun i => p i * (W i / (n : ℝ)) ^ 2) := by
    have : (fun i => p i * (W i / (n : ℝ)) ^ 2) = (fun i => (1 / (n : ℝ) ^ 2) * (p i * W i ^ 2)) := by
      ext i; ring
    rw [this]; exact hW2.mul_left _
  have htri := sqrt_tsum_add_le hp hVar hWn2
  have hsum_eq : (fun i => p i * (Z i ^ 2 - W i / (n : ℝ) + W i / (n : ℝ)) ^ 2) =
      (fun i => p i * Z i ^ 4) := by
    ext i; ring
  rw [hsum_eq] at htri
  -- Step 3: Upper bound on E[(W/n)^2] from Laplacian + eutaxy
  have hEW : ∑' i, p i * W i = (n : ℝ) * EZ2 := by
    have : (n : ℝ) * ((1 / (n : ℝ)) * ∑' i, p i * W i) = ∑' i, p i * W i := by field_simp
    linarith [congrArg ((n : ℝ) * ·) h_eutaxy]
  have hWn2_ub : ∑' i, p i * (W i / (n : ℝ)) ^ 2 ≤ ((n : ℝ) + 2) / (2 * (n : ℝ)) * EZ2 := by
    have h1 : ∑' i, p i * (W i / (n : ℝ)) ^ 2 = (1 / (n : ℝ) ^ 2) * ∑' i, p i * W i ^ 2 := by
      rw [← tsum_mul_left]; congr 1; ext i; ring
    rw [h1]
    have h2 : (1 / (n : ℝ) ^ 2) * ∑' i, p i * W i ^ 2 ≤
        (1 / (n : ℝ) ^ 2) * (((n : ℝ) + 2) / 2 * ((n : ℝ) * EZ2)) := by
      rw [← hEW]
      exact mul_le_mul_of_nonneg_left h_lap (by positivity)
    have h3 : (1 / (n : ℝ) ^ 2) * (((n : ℝ) + 2) / 2 * ((n : ℝ) * EZ2)) =
        ((n : ℝ) + 2) / (2 * (n : ℝ)) * EZ2 := by
      field_simp
    linarith
  -- Step 4: Combine and divide by √EZ2
  have h1 : Real.sqrt K * Real.sqrt EZ2 ≤
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) *
        Real.sqrt EZ2 := by
    have ha : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_nonneg (by linarith) hn_pos.le
    have hb : 0 ≤ ((n : ℝ) + 2) / (2 * (n : ℝ)) := by positivity
    calc Real.sqrt K * Real.sqrt EZ2
        = Real.sqrt (K * EZ2) := (Real.sqrt_mul hK_pos.le EZ2).symm
      _ ≤ Real.sqrt (∑' i, p i * Z i ^ 4) := Real.sqrt_le_sqrt hZ4_lb
      _ ≤ Real.sqrt (∑' i, p i * (Z i ^ 2 - W i / (n : ℝ)) ^ 2) +
          Real.sqrt (∑' i, p i * (W i / (n : ℝ)) ^ 2) := htri
      _ ≤ Real.sqrt (((n : ℝ) - 1) / (n : ℝ) * EZ2) +
          Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)) * EZ2) :=
        add_le_add (Real.sqrt_le_sqrt h_var) (Real.sqrt_le_sqrt hWn2_ub)
      _ = (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) *
          Real.sqrt EZ2 := by
        rw [Real.sqrt_mul ha, Real.sqrt_mul hb, add_mul]
  have hsqrtK : Real.sqrt K ≤
      Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ))) :=
    le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr h_pos)
  have hK_ub : K ≤
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 := by
    calc K = (Real.sqrt K) ^ 2 := (Real.sq_sqrt hK_pos.le).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtK 2
  refine ⟨hK_ub, ?_⟩
  have hC_pos : 0 <
      (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 :=
    lt_of_lt_of_le hK_pos hK_ub
  rw [div_le_iff₀ hC_pos]
  have hmul := (div_le_iff₀ (sq_pos_of_pos hlam)).mp hK_ub
  linarith

/-- For ALL $n \ge 2$, $(\sqrt{(n-1)/n} + \sqrt{(n+2)/(2n)})^2 \le 3$, so
$(\lambda_1^*)^2 \ge \frac{\pi}{3} t > 1.047\, t$. -/
lemma dual_packing_const_le_three (n : ℕ) (hn : 2 ≤ n) :
    (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 ≤ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (by linarith) hn_pos.le
  have hb : 0 ≤ ((n : ℝ) + 2) / (2 * (n : ℝ)) := by positivity
  set a := Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
  set b := Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : a ^ 2 + b ^ 2 = 3 / 2 := by
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb]; field_simp; ring
  linarith

/-- For ALL $n \ge 6$, $(\sqrt{(n-1)/n} + \sqrt{(n+2)/(2n)})^2 < \pi / 1.05$,
giving the sharp universal bound $(\lambda_1^*)^2 > 1.05\, t$.
(Note: at $n = 5$, $\pi / (\sqrt{4/5} + \sqrt{7/10})^2 \approx 1.04836 > 1.048$.) -/
lemma dual_packing_const_ge6 (n : ℕ) (hn : 6 ≤ n) (t : ℝ) (ht : 0 < t) :
    (1.05 : ℝ) * t <
      Real.pi * t /
        (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 := by
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ha : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    apply div_nonneg <;> linarith
  have hb : 0 ≤ ((n : ℝ) + 2) / (2 * (n : ℝ)) := by positivity
  set a := Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
  set b := Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))
  have hC_pos : 0 < (a + b) ^ 2 := by
    have : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have : 0 ≤ a := Real.sqrt_nonneg _
    positivity
  -- Show (a + b)^2 ≤ 2.991 < π / 1.05
  have hab_sq : (a + b) ^ 2 = 3 / 2 + 2 * Real.sqrt ((((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ)))) := by
    dsimp only [a, b]
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]
    have : ((n : ℝ) - 1) / (n : ℝ) + ((n : ℝ) + 2) / (2 * (n : ℝ)) = 3 / 2 := by
      field_simp; ring
    linarith
  have hprod : (((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ))) ≤ 5 / 9 := by
    rw [show (((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ))) =
      ((n : ℝ) ^ 2 + (n : ℝ) - 2) / (2 * (n : ℝ) ^ 2) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsqrt_le : Real.sqrt ((((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ)))) ≤ 7454 / 10000 := by
    calc Real.sqrt _ ≤ Real.sqrt (5 / 9) := Real.sqrt_le_sqrt hprod
      _ ≤ 7454 / 10000 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hC_ub : (a + b) ^ 2 ≤ 2.9908 := by linarith
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  rw [lt_div_iff₀ hC_pos]
  nlinarith

/-- For ALL $n \ge 5$, $(\lambda_1^*)^2 > 1.048\, t$ from Theorem A. -/
lemma dual_packing_const_ge5 (n : ℕ) (hn : 5 ≤ n) (t : ℝ) (ht : 0 < t) :
    (1.048 : ℝ) * t <
      Real.pi * t /
        (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2 := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ha : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by apply div_nonneg <;> linarith
  have hb : 0 ≤ ((n : ℝ) + 2) / (2 * (n : ℝ)) := by positivity
  set a := Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
  set b := Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))
  have hC_pos : 0 < (a + b) ^ 2 := by
    have : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have : 0 ≤ a := Real.sqrt_nonneg _
    positivity
  have hab_sq : (a + b) ^ 2 = 3 / 2 + 2 * Real.sqrt ((((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ)))) := by
    dsimp only [a, b]
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]
    have : ((n : ℝ) - 1) / (n : ℝ) + ((n : ℝ) + 2) / (2 * (n : ℝ)) = 3 / 2 := by
      field_simp; ring
    linarith
  have hprod : (((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ))) ≤ 28 / 50 := by
    rw [show (((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ))) =
      ((n : ℝ) ^ 2 + (n : ℝ) - 2) / (2 * (n : ℝ) ^ 2) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsqrt_le : Real.sqrt ((((n : ℝ) - 1) / (n : ℝ)) * (((n : ℝ) + 2) / (2 * (n : ℝ)))) ≤ 7484 / 10000 := by
    calc Real.sqrt _ ≤ Real.sqrt (28 / 50) := Real.sqrt_le_sqrt hprod
      _ ≤ 7484 / 10000 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hC_ub : (a + b) ^ 2 ≤ 2.9968 := by linarith
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  rw [lt_div_iff₀ hC_pos]
  nlinarith


/-! ### Part 2: Theorem B — Extremal 32D Even Unimodular Theta Series Hessian -/

/-- Sum of cubes of positive divisors $\sigma_3(n) = \sum_{d \mid n} d^3$. -/
def sigma3 (n : ℕ) : ℕ :=
  (Finset.filter (fun d => d ∣ n) (Finset.Icc 1 n)).sum (fun d => d ^ 3)

/-- Fourier coefficients of the Eisenstein series $E_4(q) = 1 + 240 \sum_{m \ge 1} \sigma_3(m) q^m$. -/
def E4Coeff (m : ℕ) : ℤ :=
  if m = 0 then 1 else 240 * (sigma3 m : ℤ)

/-- Formal Cauchy product of integer power series. -/
def cauchyProd (a b : ℕ → ℤ) (m : ℕ) : ℤ :=
  (Finset.range (m + 1)).sum (fun j => a j * b (m - j))

/-- Multiplication of a formal power series by $(1 - q^k)$. -/
def etaStep (k : ℕ) (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  if k ≤ m then a m - a (m - k) else a m

/-- Truncated Euler product $\prod_{k=1}^N (1 - q^k)$. -/
def etaTrunc : ℕ → ℕ → ℤ
  | 0 => fun m => if m = 0 then 1 else 0
  | N + 1 => etaStep (N + 1) (etaTrunc N)

/-- Exact Fourier coefficients of $\prod_{k \ge 1} (1 - q^k)$. -/
def etaCoeff (m : ℕ) : ℤ := etaTrunc m m

/-- Exact Fourier coefficients of $\prod_{k \ge 1} (1 - q^k)^{24}$. -/
def eta24Coeff : ℕ → ℤ :=
  let e2 := cauchyProd etaCoeff etaCoeff
  let e4 := cauchyProd e2 e2
  let e8 := cauchyProd e4 e4
  let e16 := cauchyProd e8 e8
  cauchyProd e16 e8

/-- Exact Fourier coefficients of the modular discriminant $\Delta(q) = q \prod_{k \ge 1} (1 - q^k)^{24}$. -/
def deltaCoeff (m : ℕ) : ℤ :=
  if m = 0 then 0 else eta24Coeff (m - 1)

/-- Exact Fourier coefficients $a_m$ of the extremal 32-dimensional even unimodular
theta series $\Theta_{32}(q) = E_4(q)^4 - 960 E_4(q) \Delta(q)$. -/
def theta32Coeff (m : ℕ) : ℤ :=
  let e4_2 := cauchyProd E4Coeff E4Coeff
  let e4_4 := cauchyProd e4_2 e4_2
  e4_4 m - 960 * cauchyProd E4Coeff deltaCoeff m

lemma theta32Coeff_0 : theta32Coeff 0 = 1 := by decide
lemma theta32Coeff_1 : theta32Coeff 1 = 0 := by decide
lemma theta32Coeff_2 : theta32Coeff 2 = 146880 := by decide
lemma theta32Coeff_3 : theta32Coeff 3 = 64757760 := by decide
lemma theta32Coeff_4 : theta32Coeff 4 = 4844836800 := by decide
lemma theta32Coeff_5 : theta32Coeff 5 = 137695887360 := by decide
lemma theta32Coeff_6 : theta32Coeff 6 = 2121555283200 := by decide

/-- Weighted $\ell^1$ norm of a power series truncated at degree $M$. -/
private noncomputable def l1Norm (a : ℕ → ℤ) (r : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), |(a m : ℝ)| * r ^ m

private lemma l1Norm_nonneg (a : ℕ → ℤ) {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    0 ≤ l1Norm a r M :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))

private lemma abs_coeff_mul_pow_le_l1Norm (a : ℕ → ℤ) {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    |(a m : ℝ)| * r ^ m ≤ l1Norm a r m :=
  Finset.single_le_sum (f := fun j => |(a j : ℝ)| * r ^ j)
    (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
    (Finset.mem_range.mpr (Nat.lt_succ_self m))

/-- Helper: sum over `s` is bounded by sum over `t` when `e` maps `s` injectively into `t`
and `g` is nonnegative on `t`. -/
private lemma finset_sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {e : α → β} {f : α → ℝ} {g : β → ℝ}
    (hmaps : ∀ a ∈ s, e a ∈ t)
    (hinj : Set.InjOn e s)
    (hnn : ∀ b ∈ t, 0 ≤ g b)
    (hle : ∀ a ∈ s, f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a
      ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) (fun b hb _ => hnn b hb)

/-- Submultiplicativity of the truncated weighted $\ell^1$ norm under Cauchy product. -/
private lemma l1Norm_cauchyProd_le (a b : ℕ → ℤ) {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    l1Norm (cauchyProd a b) r M ≤ l1Norm a r M * l1Norm b r M := by
  unfold l1Norm cauchyProd
  calc ∑ m ∈ Finset.range (M + 1), |((∑ j ∈ Finset.range (m + 1), a j * b (m - j) : ℤ) : ℝ)| * r ^ m
      ≤ ∑ m ∈ Finset.range (M + 1),
          (∑ j ∈ Finset.range (m + 1), |(a j : ℝ)| * r ^ j * (|(b (m - j) : ℝ)| * r ^ (m - j))) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        push_cast
        calc |∑ j ∈ Finset.range (m + 1), (a j : ℝ) * (b (m - j) : ℝ)| * r ^ m
            ≤ (∑ j ∈ Finset.range (m + 1), |(a j : ℝ) * (b (m - j) : ℝ)|) * r ^ m :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr m)
          _ = ∑ j ∈ Finset.range (m + 1), |(a j : ℝ)| * |(b (m - j) : ℝ)| * r ^ m := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by rw [abs_mul])
          _ = ∑ j ∈ Finset.range (m + 1),
                |(a j : ℝ)| * r ^ j * (|(b (m - j) : ℝ)| * r ^ (m - j)) := by
              refine Finset.sum_congr rfl (fun j hj => ?_)
              have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hrpow : r ^ j * r ^ (m - j) = r ^ m := by
                rw [← pow_add, Nat.add_sub_of_le hjm]
              rw [← hrpow]; ring
    _ ≤ (∑ j ∈ Finset.range (M + 1), |(a j : ℝ)| * r ^ j) *
          (∑ k ∈ Finset.range (M + 1), |(b k : ℝ)| * r ^ k) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        rw [show (∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (m + 1),
              |(a j : ℝ)| * r ^ j * (|(b (m - j) : ℝ)| * r ^ (m - j))) =
            ∑ x ∈ (Finset.range (M + 1)).sigma (fun m => Finset.range (m + 1)),
              |(a x.2 : ℝ)| * r ^ x.2 * (|(b (x.1 - x.2) : ℝ)| * r ^ (x.1 - x.2)) by
          rw [Finset.sum_sigma]]
        refine finset_sum_le_sum_of_injOn (e := fun x => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx hy
          have h1 : x.2 = y.2 := (Prod.mk.inj hxy).1
          have h2 : x.1 - x.2 = y.1 - y.2 := (Prod.mk.inj hxy).2
          have h3 : x.1 = y.1 := by omega
          exact Sigma.ext h3 (heq_of_eq h1)
        · intro _ _
          exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
            (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
        · intro _ _; exact le_rfl

/-- Effect of multiplying by $(1 - q^k)$ on the truncated weighted $\ell^1$ norm. -/
private lemma l1Norm_etaStep_le (k : ℕ) (a : ℕ → ℤ) {r : ℝ} (hr : 0 ≤ r) (M : ℕ) :
    l1Norm (etaStep k a) r M ≤ (1 + r ^ k) * l1Norm a r M := by
  unfold l1Norm etaStep
  calc ∑ m ∈ Finset.range (M + 1), |((if k ≤ m then a m - a (m - k) else a m : ℤ) : ℝ)| * r ^ m
      ≤ ∑ m ∈ Finset.range (M + 1),
          (|(a m : ℝ)| * r ^ m + if k ≤ m then |(a (m - k) : ℝ)| * r ^ m else 0) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        split_ifs with hkm
        · push_cast
          calc |(a m : ℝ) - (a (m - k) : ℝ)| * r ^ m
              ≤ (|(a m : ℝ)| + |(a (m - k) : ℝ)|) * r ^ m :=
                mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hr m)
            _ = |(a m : ℝ)| * r ^ m + |(a (m - k) : ℝ)| * r ^ m := add_mul _ _ _
        · simp
    _ = (∑ m ∈ Finset.range (M + 1), |(a m : ℝ)| * r ^ m) +
        (∑ m ∈ Finset.range (M + 1), if k ≤ m then |(a (m - k) : ℝ)| * r ^ m else 0) :=
        Finset.sum_add_distrib
    _ ≤ (∑ m ∈ Finset.range (M + 1), |(a m : ℝ)| * r ^ m) +
        r ^ k * (∑ j ∈ Finset.range (M + 1), |(a j : ℝ)| * r ^ j) := by
        gcongr
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine finset_sum_le_sum_of_injOn (e := fun m => m - k) ?_ ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
          omega
        · intro m₁ hm₁ m₂ hm₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
          dsimp only at heq; omega
        · intro _ _; exact mul_nonneg (pow_nonneg hr k) (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
        · intro m hm
          have hkm : k ≤ m := (Finset.mem_filter.mp hm).2
          have hrpow : r ^ k * r ^ (m - k) = r ^ m := by rw [← pow_add, Nat.add_sub_of_le hkm]
          rw [show r ^ k * (|(a (m - k) : ℝ)| * r ^ (m - k)) =
            |(a (m - k) : ℝ)| * (r ^ k * r ^ (m - k)) by ring, hrpow]
    _ = (1 + r ^ k) * (∑ m ∈ Finset.range (M + 1), |(a m : ℝ)| * r ^ m) := by ring

/-- `etaTrunc N m` stabilizes for `N ≥ m`, so `etaCoeff m = etaTrunc M m` for any `m ≤ M`. -/
private lemma etaTrunc_eq_of_le {m N : ℕ} (h : m ≤ N) : etaTrunc N m = etaTrunc m m := by
  induction N with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero h
    subst this; rfl
  | succ N ih =>
    by_cases hle : m ≤ N
    · simp only [etaTrunc, etaStep, show ¬ (N + 1 ≤ m) by omega, ↓reduceIte]
      exact ih hle
    · have : m = N + 1 := by omega
      subst this; rfl

/-- Uniform bound on the $\ell^1$ norm of `etaCoeff` at $r = 1/10$: `l1Norm etaCoeff (1/10) M ≤ 1.12`. -/
private lemma l1Norm_etaCoeff_le (M : ℕ) :
    l1Norm etaCoeff (1 / 10 : ℝ) M ≤ Real.exp (1 / 9 : ℝ) := by
  have heq : l1Norm etaCoeff (1 / 10 : ℝ) M = l1Norm (etaTrunc M) (1 / 10 : ℝ) M := by
    unfold l1Norm
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [etaCoeff, etaTrunc_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [heq]
  have hrec : ∀ N : ℕ, l1Norm (etaTrunc N) (1 / 10 : ℝ) M ≤
      ∏ k ∈ Finset.Icc 1 N, (1 + (1 / 10 : ℝ) ^ k) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 1 > 0), Finset.prod_empty]
      unfold l1Norm etaTrunc
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos M)) h
    | succ N ih =>
      calc l1Norm (etaTrunc (N + 1)) (1 / 10 : ℝ) M
          = l1Norm (etaStep (N + 1) (etaTrunc N)) (1 / 10 : ℝ) M := rfl
        _ ≤ (1 + (1 / 10 : ℝ) ^ (N + 1)) * l1Norm (etaTrunc N) (1 / 10 : ℝ) M :=
            l1Norm_etaStep_le (N + 1) _ (by norm_num) M
        _ ≤ (1 + (1 / 10 : ℝ) ^ (N + 1)) * ∏ k ∈ Finset.Icc 1 N, (1 + (1 / 10 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ∏ k ∈ Finset.Icc 1 (N + 1), (1 + (1 / 10 : ℝ) ^ k) := by
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), mul_comm]
  calc l1Norm (etaTrunc M) (1 / 10 : ℝ) M
      ≤ ∏ k ∈ Finset.Icc 1 M, (1 + (1 / 10 : ℝ) ^ k) := hrec M
    _ ≤ ∏ k ∈ Finset.Icc 1 M, Real.exp ((1 / 10 : ℝ) ^ k) := by
        gcongr with k _
        linarith [Real.add_one_le_exp ((1 / 10 : ℝ) ^ k)]
    _ = Real.exp (∑ k ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ k) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / 9 : ℝ) := by
        apply Real.exp_le_exp.mpr
        have hgeom : ∑ k ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ k ≤ 1 / 9 := by
          have hsub : ∑ k ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ k =
              (∑ k ∈ Finset.range (M + 1), (1 / 10 : ℝ) ^ k) - 1 := by
            have h0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [h0, Finset.sum_insert (by simp), pow_zero]; ring
          rw [hsub, geom_sum_eq (by norm_num : (1 / 10 : ℝ) ≠ 1)]
          have hnn : 0 ≤ (1 / 10 : ℝ) ^ (M + 1) := by positivity
          have hrew : ((1 / 10 : ℝ) ^ (M + 1) - 1) / (1 / 10 - 1) - 1 =
              1 / 9 - (10 / 9) * (1 / 10 : ℝ) ^ (M + 1) := by ring
          linarith
        exact hgeom

/-- Uniform bound on the $\ell^1$ norm of `E4Coeff` at $r = 1/10$: `l1Norm E4Coeff (1/10) M ≤ 60`. -/
private lemma l1Norm_E4Coeff_le (M : ℕ) :
    l1Norm E4Coeff (1 / 10 : ℝ) M ≤ 60 := by
  unfold l1Norm
  have h0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [h0, Finset.sum_insert (by simp)]
  have hE0 : |(E4Coeff 0 : ℝ)| * (1 / 10 : ℝ) ^ 0 = 1 := by simp [E4Coeff]
  rw [hE0]
  -- Bound ∑_{m=1}^M 240 * σ_3(m) * (1/10)^m
  have hsum_eq : ∑ m ∈ Finset.Icc 1 M, |(E4Coeff m : ℝ)| * (1 / 10 : ℝ) ^ m =
      240 * ∑ m ∈ Finset.Icc 1 M, (sigma3 m : ℝ) * (1 / 10 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    simp only [E4Coeff, hm0, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hsum_eq]
  -- Bound σ_3(m) ≤ m^4? No, sharper: for every m ≥ 1, σ_3(m) = ∑_{d|m} d^3 ≤ (1 + 1/8 + ...) * m^3?
  -- Even simpler: ∑_{m=1}^M σ_3(m) r^m ≤ ∑_{d=1}^M d^3 * (∑_{j=1}^M r^(d*j)) ≤ (1/(1-r)) * ∑_{d=1}^M d^3 r^d!
  have hsig : ∑ m ∈ Finset.Icc 1 M, (sigma3 m : ℝ) * (1 / 10 : ℝ) ^ m ≤ 59 / 240 := by
    -- Rewrite ∑_{m=1}^M ∑_{d|m} d^3 r^m ≤ ∑_{d=1}^M ∑_{j=1}^M d^3 r^(d*j)
    have h1 : ∑ m ∈ Finset.Icc 1 M, (sigma3 m : ℝ) * (1 / 10 : ℝ) ^ m ≤
        ∑ d ∈ Finset.Icc 1 M, ((d : ℝ) ^ 3 * ∑ j ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ (d * j)) := by
      have hlhs : ∑ m ∈ Finset.Icc 1 M, (sigma3 m : ℝ) * (1 / 10 : ℝ) ^ m =
          ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.filter (fun d => d ∣ m) (Finset.Icc 1 m),
            (d : ℝ) ^ 3 * (1 / 10 : ℝ) ^ m := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        unfold sigma3; push_cast; rw [Finset.sum_mul]
      rw [hlhs]
      rw [show (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.filter (fun d => d ∣ m) (Finset.Icc 1 m),
            (d : ℝ) ^ 3 * (1 / 10 : ℝ) ^ m) =
          ∑ x ∈ (Finset.Icc 1 M).sigma (fun m => Finset.filter (fun d => d ∣ m) (Finset.Icc 1 m)),
            (x.2 : ℝ) ^ 3 * (1 / 10 : ℝ) ^ x.1 by rw [Finset.sum_sigma]]
      have hrhs : ∑ d ∈ Finset.Icc 1 M, ((d : ℝ) ^ 3 * ∑ j ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ (d * j)) =
          ∑ x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (x.1 : ℝ) ^ 3 * (1 / 10 : ℝ) ^ (x.1 * x.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun d _ => by rw [Finset.mul_sum])
      rw [hrhs]
      refine finset_sum_le_sum_of_injOn (e := fun x => (x.2, x.1 / x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hx
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx.2.1.1, by omega⟩,
          Finset.mem_Icc.mpr ⟨Nat.div_pos hx.2.1.2 (by omega), le_trans (Nat.div_le_self _ _) hx.1.2⟩⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hx hy
        have h1 : x.2 = y.2 := (Prod.mk.inj hxy).1
        have h2 : x.1 / x.2 = y.1 / y.2 := (Prod.mk.inj hxy).2
        have hx1 : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hx.2.2
        have hy1 : y.2 * (y.1 / y.2) = y.1 := Nat.mul_div_cancel' hy.2.2
        have h3 : x.1 = y.1 := by rw [← hx1, ← hy1, h2, h1]
        exact Sigma.ext h3 (heq_of_eq h1)
      · intro _ _; positivity
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hx
        rw [Nat.mul_div_cancel' hx.2.2]
    -- Bound inner geometric sum ∑_{j=1}^M (1/10)^(d*j) ≤ (10/9) * (1/10)^d
    have h2 : ∑ d ∈ Finset.Icc 1 M, ((d : ℝ) ^ 3 * ∑ j ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ (d * j)) ≤
        (10 / 9 : ℝ) * ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ 3 * (1 / 10 : ℝ) ^ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hinner : ∑ j ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ (d * j) ≤
          (10 / 9 : ℝ) * (1 / 10 : ℝ) ^ d := by
        have hrew : ∑ j ∈ Finset.Icc 1 M, (1 / 10 : ℝ) ^ (d * j) =
            (1 / 10 : ℝ) ^ d * ∑ j ∈ Finset.range M, ((1 / 10 : ℝ) ^ d) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
          · intro j hj; refine ⟨j + 1, ?_, by omega⟩
            simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [← pow_mul, ← pow_add, show d + d * (j - 1) = d * j by
              cases j with
              | zero => omega
              | succ j' => simp [Nat.mul_succ]; ring]
        rw [hrew]
        have hrd : (1 / 10 : ℝ) ^ d ≤ 1 / 10 := by
          calc (1 / 10 : ℝ) ^ d ≤ (1 / 10 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hd1
            _ = 1 / 10 := pow_one _
        have hgeom : ∑ j ∈ Finset.range M, ((1 / 10 : ℝ) ^ d) ^ j ≤ 10 / 9 := by
          calc ∑ j ∈ Finset.range M, ((1 / 10 : ℝ) ^ d) ^ j
              ≤ ∑ j ∈ Finset.range M, (1 / 10 : ℝ) ^ j :=
                Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (by positivity) hrd j)
            _ ≤ 10 / 9 := by
                rw [geom_sum_eq (by norm_num : (1 / 10 : ℝ) ≠ 1)]
                have hnn : 0 ≤ (1 / 10 : ℝ) ^ M := by positivity
                have hrew : ((1 / 10 : ℝ) ^ M - 1) / (1 / 10 - 1) =
                    10 / 9 - (10 / 9) * (1 / 10 : ℝ) ^ M := by ring
                linarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) d]
      have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
      nlinarith
    -- Bound ∑_{d=1}^M d^3 * (1/10)^d ≤ 22 / 100 using d^3 ≤ (1/2)^? No: exact telescoping identity!
    -- For r = 1/10, (1 - r)^4 * ∑_{d=0}^M d^3 r^d ≤ r (1 + 4r + r^2) = 141/1000!
    -- Even simpler: d^3 * (1/10)^d ≤ (1/10)^d for d=1, and for d ≥ 1, d^3 ≤ 2^d * ...
    -- Let's use the exact identity: for d ≥ 1, d^3 * (1/10)^d ≤ (1/2)^d? Check: d=1: 0.1 vs 0.5; d=2: 0.08 vs 0.25;
    -- d=3: 0.027 vs 0.125; d=4: 0.0064 vs 0.0625! Better: d^3 * (1/10)^d ≤ (11/100) * (3/5)^(d-1)!
    have h3 : ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ 3 * (1 / 10 : ℝ) ^ d ≤ 221 / 1000 := by
      -- For d=1: 0.1; d=2: 0.08; d=3: 0.027; for d ≥ 4: d^3 * (1/10)^d ≤ (1/100) * (1/2)^(d-4)
      have hpt : ∀ d : ℕ, 1 ≤ d →
          (d : ℝ) ^ 3 * (1 / 10 : ℝ) ^ d ≤
            if d = 1 then 1 / 10
            else if d = 2 then 8 / 100
            else if d = 3 then 27 / 1000
            else (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (d - 4) := by
        intro d hd
        rcases eq_or_ne d 1 with rfl | h1
        · norm_num
        rcases eq_or_ne d 2 with rfl | h2
        · norm_num
        rcases eq_or_ne d 3 with rfl | h3
        · norm_num
        simp only [h1, h2, h3, ↓reduceIte]
        have hd4 : 4 ≤ d := by omega
        -- Prove by induction on k = d - 4: (k + 4)^3 * (1/10)^(k+4) ≤ (7/1000) * (1/2)^k
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd4
        simp only [Nat.add_sub_cancel]
        have hind : ∀ j : ℕ, ((j + 4 : ℕ) : ℝ) ^ 3 * (1 / 10 : ℝ) ^ (j + 4) ≤
            (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ j := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ih =>
            have hstep : ((j + 1 + 4 : ℕ) : ℝ) ^ 3 * (1 / 10 : ℝ) ^ (j + 1 + 4) ≤
                (1 / 2 : ℝ) * (((j + 4 : ℕ) : ℝ) ^ 3 * (1 / 10 : ℝ) ^ (j + 4)) := by
              have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              have hpow : (1 / 10 : ℝ) ^ (j + 1 + 4) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (j + 4) := by
                rw [show j + 1 + 4 = (j + 4) + 1 by omega, pow_succ]; ring
              rw [hpow]
              have hpoly : ((j + 1 + 4 : ℕ) : ℝ) ^ 3 ≤ 5 * ((j + 4 : ℕ) : ℝ) ^ 3 := by
                push_cast; nlinarith [sq_nonneg ((j : ℝ) + 4)]
              have hnn : 0 ≤ (1 / 10 : ℝ) ^ (j + 4) := by positivity
              nlinarith
            calc ((j + 1 + 4 : ℕ) : ℝ) ^ 3 * (1 / 10 : ℝ) ^ (j + 1 + 4)
                ≤ (1 / 2 : ℝ) * (((j + 4 : ℕ) : ℝ) ^ 3 * (1 / 10 : ℝ) ^ (j + 4)) := hstep
              _ ≤ (1 / 2 : ℝ) * ((7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ j) :=
                  mul_le_mul_of_nonneg_left ih (by norm_num)
              _ = (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
        exact hind k
      calc ∑ d ∈ Finset.Icc 1 M, (d : ℝ) ^ 3 * (1 / 10 : ℝ) ^ d
          ≤ ∑ d ∈ Finset.Icc 1 M,
              (if d = 1 then (1 / 10 : ℝ)
               else if d = 2 then 8 / 100
               else if d = 3 then 27 / 1000
               else (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (d - 4)) :=
            Finset.sum_le_sum (fun d hd => hpt d (Finset.mem_Icc.mp hd).1)
        _ ≤ 1 / 10 + 8 / 100 + 27 / 1000 +
              ∑ d ∈ Finset.Icc 4 M, (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (d - 4) := by
            -- Split off d = 1, 2, 3
            have hsplit : ∑ d ∈ Finset.Icc 1 M,
                (if d = 1 then (1 / 10 : ℝ)
                 else if d = 2 then 8 / 100
                 else if d = 3 then 27 / 1000
                 else (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (d - 4)) ≤
                ∑ d ∈ Finset.Icc 1 (max M 3),
                (if d = 1 then (1 / 10 : ℝ)
                 else if d = 2 then 8 / 100
                 else if d = 3 then 27 / 1000
                 else (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (d - 4)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (le_max_left M 3)) (fun d _ _ => ?_)
              split_ifs <;> positivity
            refine le_trans hsplit ?_
            have hU : Finset.Icc 1 (max M 3) =
                insert 1 (insert 2 (insert 3 (Finset.Icc 4 M))) := by
              ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              Finset.sum_insert (by simp)]
            have h4 : ∑ d ∈ Finset.Icc 4 M,
                (if d = 1 then (1 / 10 : ℝ)
                 else if d = 2 then 8 / 100
                 else if d = 3 then 27 / 1000
                 else (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (d - 4)) =
                ∑ d ∈ Finset.Icc 4 M, (7 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (d - 4) := by
              refine Finset.sum_congr rfl (fun d hd => ?_)
              have hd4 : 4 ≤ d := (Finset.mem_Icc.mp hd).1
              have h1 : d ≠ 1 := by omega
              have h2 : d ≠ 2 := by omega
              have h3 : d ≠ 3 := by omega
              simp [h1, h2, h3]
            rw [h4]; norm_num; linarith
        _ ≤ 1 / 10 + 8 / 100 + 27 / 1000 + (7 / 1000 : ℝ) * 2 := by
            gcongr
            rw [← Finset.mul_sum]
            gcongr
            have hbij : ∑ d ∈ Finset.Icc 4 M, (1 / 2 : ℝ) ^ (d - 4) =
                ∑ k ∈ Finset.range (M + 1 - 4), (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_bij (fun d _ => d - 4) ?_ ?_ ?_ ?_
              · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
              · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_Icc] at hd₁ hd₂; omega
              · intro k hk; refine ⟨k + 4, ?_, by omega⟩
                simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
              · intro _ _; rfl
            rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ (M + 1 - 4) := by positivity
            have hrew : ((1 / 2 : ℝ) ^ (M + 1 - 4) - 1) / (1 / 2 - 1) =
                2 - 2 * (1 / 2 : ℝ) ^ (M + 1 - 4) := by ring
            linarith
        _ ≤ 221 / 1000 := by norm_num
    linarith
  linarith

/-- Uniform exponential growth bound for all coefficients of $\Theta_{32}$:
$|a_m| \le 14{,}000{,}000 \cdot 10^m$. -/
lemma abs_theta32Coeff_le (m : ℕ) :
    |(theta32Coeff m : ℝ)| ≤ 14000000 * (10 : ℝ) ^ m := by
  have hr : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hE4 : l1Norm E4Coeff (1 / 10 : ℝ) m ≤ 60 := l1Norm_E4Coeff_le m
  have hE4_nn : 0 ≤ l1Norm E4Coeff (1 / 10 : ℝ) m := l1Norm_nonneg _ hr m
  have hE4_2 : l1Norm (cauchyProd E4Coeff E4Coeff) (1 / 10 : ℝ) m ≤ 3600 := by
    calc l1Norm (cauchyProd E4Coeff E4Coeff) (1 / 10 : ℝ) m
        ≤ l1Norm E4Coeff (1 / 10 : ℝ) m * l1Norm E4Coeff (1 / 10 : ℝ) m :=
          l1Norm_cauchyProd_le _ _ hr m
      _ ≤ 60 * 60 := mul_le_mul hE4 hE4 hE4_nn (by norm_num)
      _ = 3600 := by norm_num
  have hE4_2_nn : 0 ≤ l1Norm (cauchyProd E4Coeff E4Coeff) (1 / 10 : ℝ) m :=
    l1Norm_nonneg _ hr m
  have hE4_4 : l1Norm (cauchyProd (cauchyProd E4Coeff E4Coeff) (cauchyProd E4Coeff E4Coeff))
      (1 / 10 : ℝ) m ≤ 12960000 := by
    calc _ ≤ l1Norm (cauchyProd E4Coeff E4Coeff) (1 / 10 : ℝ) m *
              l1Norm (cauchyProd E4Coeff E4Coeff) (1 / 10 : ℝ) m :=
          l1Norm_cauchyProd_le _ _ hr m
      _ ≤ 3600 * 3600 := mul_le_mul hE4_2 hE4_2 hE4_2_nn (by norm_num)
      _ = 12960000 := by norm_num
  -- Bound l1Norm etaCoeff ≤ exp(1/9), so l1Norm eta24Coeff ≤ exp(24/9) = exp(8/3) ≤ 15
  have heta : l1Norm etaCoeff (1 / 10 : ℝ) m ≤ Real.exp (1 / 9 : ℝ) := l1Norm_etaCoeff_le m
  have heta_nn : 0 ≤ l1Norm etaCoeff (1 / 10 : ℝ) m := l1Norm_nonneg _ hr m
  have hpow2 : ∀ (a : ℕ → ℤ) (C : ℝ), 0 ≤ C → l1Norm a (1 / 10 : ℝ) m ≤ C →
      l1Norm (cauchyProd a a) (1 / 10 : ℝ) m ≤ C ^ 2 := by
    intro a C hC ha
    calc l1Norm (cauchyProd a a) (1 / 10 : ℝ) m
        ≤ l1Norm a (1 / 10 : ℝ) m * l1Norm a (1 / 10 : ℝ) m := l1Norm_cauchyProd_le _ _ hr m
      _ ≤ C * C := mul_le_mul ha ha (l1Norm_nonneg _ hr m) hC
      _ = C ^ 2 := (sq C).symm
  have he2 := hpow2 etaCoeff (Real.exp (1 / 9)) (Real.exp_pos _).le heta
  have he4 := hpow2 _ _ (by positivity) he2
  have he8 := hpow2 _ _ (by positivity) he4
  have he16 := hpow2 _ _ (by positivity) he8
  have he24 : l1Norm eta24Coeff (1 / 10 : ℝ) m ≤ (Real.exp (1 / 9 : ℝ)) ^ 24 := by
    unfold eta24Coeff
    calc l1Norm _ (1 / 10 : ℝ) m
        ≤ l1Norm _ (1 / 10 : ℝ) m * l1Norm _ (1 / 10 : ℝ) m := l1Norm_cauchyProd_le _ _ hr m
      _ ≤ (((Real.exp (1 / 9 : ℝ)) ^ 2) ^ 2) ^ 2 ^ 2 *
          (((Real.exp (1 / 9 : ℝ)) ^ 2) ^ 2) ^ 2 := by
          have : (((Real.exp (1 / 9 : ℝ)) ^ 2) ^ 2) ^ 2 ^ 2 =
              ((((Real.exp (1 / 9 : ℝ)) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
          rw [this]
          exact mul_le_mul he16 he8 (l1Norm_nonneg _ hr m) (by positivity)
      _ = (Real.exp (1 / 9 : ℝ)) ^ 24 := by ring
  have hexp24 : (Real.exp (1 / 9 : ℝ)) ^ 24 ≤ 17 := by
    have h1 : Real.exp (1 / 9 : ℝ) ≤ 9 / 8 := by
      have := Real.add_one_le_exp (-(1 / 9 : ℝ))
      have hmul : Real.exp (1 / 9 : ℝ) * Real.exp (-(1 / 9 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 9 : ℝ)]
    calc (Real.exp (1 / 9 : ℝ)) ^ 24
        ≤ (9 / 8 : ℝ) ^ 24 := pow_le_pow_left₀ (Real.exp_pos _).le h1 24
      _ ≤ 17 := by norm_num
  have hdelta : l1Norm deltaCoeff (1 / 10 : ℝ) m ≤ 17 / 10 := by
    unfold l1Norm deltaCoeff
    have h1 : ∑ j ∈ Finset.range (m + 1), |((if j = 0 then 0 else eta24Coeff (j - 1) : ℤ) : ℝ)| *
        (1 / 10 : ℝ) ^ j ≤ (1 / 10 : ℝ) * l1Norm eta24Coeff (1 / 10 : ℝ) m := by
      unfold l1Norm
      have hfilt : ∑ j ∈ Finset.range (m + 1),
          |((if j = 0 then 0 else eta24Coeff (j - 1) : ℤ) : ℝ)| * (1 / 10 : ℝ) ^ j =
          ∑ j ∈ (Finset.range (m + 1)).filter (· ≠ 0),
            |(eta24Coeff (j - 1) : ℝ)| * (1 / 10 : ℝ) ^ j := by
        rw [← Finset.sum_filter_of_ne (p := (· ≠ 0))]
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
          simp [hj0]
        · intro j _ hne; by_contra h0; simp [h0] at hne
      rw [hfilt, Finset.mul_sum]
      refine finset_sum_le_sum_of_injOn (e := fun j => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
        dsimp only at h; omega
      · intro _ _; positivity
      · intro j hj
        have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hpow : (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (j - 1) = (1 / 10 : ℝ) ^ j := by
          cases j with
          | zero => contradiction
          | succ j' => simp [pow_succ]; ring
        rw [show (1 / 10 : ℝ) * (|(eta24Coeff (j - 1) : ℝ)| * (1 / 10 : ℝ) ^ (j - 1)) =
          |(eta24Coeff (j - 1) : ℝ)| * ((1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (j - 1)) by ring, hpow]
    linarith [he24, hexp24]
  have hE4D : l1Norm (cauchyProd E4Coeff deltaCoeff) (1 / 10 : ℝ) m ≤ 102 := by
    calc l1Norm (cauchyProd E4Coeff deltaCoeff) (1 / 10 : ℝ) m
        ≤ l1Norm E4Coeff (1 / 10 : ℝ) m * l1Norm deltaCoeff (1 / 10 : ℝ) m :=
          l1Norm_cauchyProd_le _ _ hr m
      _ ≤ 60 * (17 / 10) := mul_le_mul hE4 hdelta (l1Norm_nonneg _ hr m) (by norm_num)
      _ = 102 := by norm_num
  have hterm : |(theta32Coeff m : ℝ)| * (1 / 10 : ℝ) ^ m ≤ 14000000 := by
    unfold theta32Coeff
    push_cast
    have h1 := abs_coeff_mul_pow_le_l1Norm
      (cauchyProd (cauchyProd E4Coeff E4Coeff) (cauchyProd E4Coeff E4Coeff)) hr m
    have h2 := abs_coeff_mul_pow_le_l1Norm (cauchyProd E4Coeff deltaCoeff) hr m
    have htri : |(cauchyProd (cauchyProd E4Coeff E4Coeff) (cauchyProd E4Coeff E4Coeff) m : ℝ) -
        960 * (cauchyProd E4Coeff deltaCoeff m : ℝ)| ≤
        |(cauchyProd (cauchyProd E4Coeff E4Coeff) (cauchyProd E4Coeff E4Coeff) m : ℝ)| +
        960 * |(cauchyProd E4Coeff deltaCoeff m : ℝ)| := by
      calc _ ≤ |(cauchyProd (cauchyProd E4Coeff E4Coeff) (cauchyProd E4Coeff E4Coeff) m : ℝ)| +
               |960 * (cauchyProd E4Coeff deltaCoeff m : ℝ)| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 960)]
    have hmul := mul_le_mul_of_nonneg_right htri (pow_nonneg hr m)
    linarith
  have hpow : (1 / 10 : ℝ) ^ m * (10 : ℝ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  calc |(theta32Coeff m : ℝ)|
      = |(theta32Coeff m : ℝ)| * (1 / 10 : ℝ) ^ m * (10 : ℝ) ^ m := by
        rw [mul_assoc, hpow, mul_one]
    _ ≤ 14000000 * (10 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hterm (by positivity)

/-- Rigorous rational enclosure of $e^{-2\pi}$ using `Real.exp_bound` and `Real.pi_gt_d4`/`lt_d4`. -/
lemma exp_neg_two_pi_bounds :
    (1867 / 1000000 : ℝ) ≤ Real.exp (-2 * Real.pi) ∧
    Real.exp (-2 * Real.pi) ≤ (1868 / 1000000 : ℝ) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  -- Upper bound on exp(π/4) and lower bound on exp(π/4) via Real.exp_bound with n = 8
  have h1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (∑ k ∈ Finset.range 8, y ^ k / (Nat.factorial k : ℝ)) - y ^ 8 / 35000 ≤ Real.exp y ∧
      Real.exp y ≤ (∑ k ∈ Finset.range 8, y ^ k / (Nat.factorial k : ℝ)) + y ^ 8 / 35000 := by
    intro y hy0 hy1
    have hbd := Real.exp_bound (x := y) (n := 8) (by rw [abs_of_nonneg hy0]; exact hy1) (by norm_num)
    rw [abs_le, abs_of_nonneg hy0] at hbd
    have hconst : (Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * 8) ≤ 1 / 35000 := by
      norm_num [Nat.factorial]
    have hterm : y ^ 8 * ((Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) ≤ y ^ 8 / 35000 := by
      have : 0 ≤ y ^ 8 := pow_nonneg hy0 8
      nlinarith
    constructor <;> linarith
  -- Lower bound on exp(-2π) = (exp(2π))⁻¹ ≥ (exp(3.1416/4)^8)⁻¹
  have hlo : (1867 / 1000000 : ℝ) ≤ Real.exp (-2 * Real.pi) := by
    have hsub := (h1 (3.1416 / 4) (by norm_num) (by norm_num)).2
    have hval : Real.exp (3.1416 / 4) ≤ 21933 / 10000 := by
      have : (∑ k ∈ Finset.range 8, (3.1416 / 4 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
          (3.1416 / 4 : ℝ) ^ 8 / 35000 ≤ 21933 / 10000 := by
        norm_num [Finset.sum_range_succ, Finset.range_zero, Nat.factorial]
      linarith
    have hexp_ub : Real.exp (2 * Real.pi) ≤ (21933 / 10000 : ℝ) ^ 8 := by
      calc Real.exp (2 * Real.pi)
          ≤ Real.exp ((8 : ℕ) * (3.1416 / 4)) := Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = (Real.exp (3.1416 / 4)) ^ 8 := Real.exp_nat_mul _ 8
        _ ≤ (21933 / 10000 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos _).le hval 8
    have hmul : Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hnum : (1867 / 1000000 : ℝ) * (21933 / 10000 : ℝ) ^ 8 ≤ 1 := by norm_num
    nlinarith [Real.exp_pos (-2 * Real.pi), Real.exp_pos (2 * Real.pi)]
  -- Upper bound on exp(-2π) = (exp(2π))⁻¹ ≤ (exp(3.1415/4)^8)⁻¹
  have hhi : Real.exp (-2 * Real.pi) ≤ (1868 / 1000000 : ℝ) := by
    have hsub := (h1 (3.1415 / 4) (by norm_num) (by norm_num)).1
    have hval : (21932 / 10000 : ℝ) ≤ Real.exp (3.1415 / 4) := by
      have : (21932 / 10000 : ℝ) ≤
          (∑ k ∈ Finset.range 8, (3.1415 / 4 : ℝ) ^ k / (Nat.factorial k : ℝ)) -
          (3.1415 / 4 : ℝ) ^ 8 / 35000 := by
        norm_num [Finset.sum_range_succ, Finset.range_zero, Nat.factorial]
      linarith
    have hexp_lb : (21932 / 10000 : ℝ) ^ 8 ≤ Real.exp (2 * Real.pi) := by
      calc (21932 / 10000 : ℝ) ^ 8
          ≤ (Real.exp (3.1415 / 4)) ^ 8 := pow_le_pow_left₀ (by norm_num) hval 8
        _ = Real.exp ((8 : ℕ) * (3.1415 / 4)) := (Real.exp_nat_mul _ 8).symm
        _ ≤ Real.exp (2 * Real.pi) := Real.exp_le_exp.mpr (by push_cast; linarith)
    have hmul : Real.exp (-2 * Real.pi) * Real.exp (2 * Real.pi) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hnum : (1 : ℝ) ≤ (1868 / 1000000 : ℝ) * (21932 / 10000 : ℝ) ^ 8 := by norm_num
    nlinarith [Real.exp_pos (-2 * Real.pi), Real.exp_pos (2 * Real.pi)]
  exact ⟨hlo, hhi⟩

/-- Helper: summability of `m^k * a_m * exp(-2π m)` for `k = 1, 2`. -/
lemma summable_theta32_weighted (k : ℕ) (hk : k ≤ 2) :
    Summable (fun m : ℕ => (m : ℝ) ^ k * (theta32Coeff m : ℝ) * Real.exp (-2 * Real.pi * m)) := by
  have hq : Real.exp (-2 * Real.pi) ≤ 1868 / 1000000 := exp_neg_two_pi_bounds.2
  have hq_nn : 0 ≤ Real.exp (-2 * Real.pi) := (Real.exp_pos _).le
  refine Summable.of_norm_bounded (g := fun m : ℕ => 14000000 * (1 / 20 : ℝ) ^ m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-2 * Real.pi * (m : ℝ)) = (Real.exp (-2 * Real.pi)) ^ m := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hexp]
  have hm2 : (m : ℝ) ^ k ≤ (5 / 2 : ℝ) ^ m := by
    have hsq : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ (5 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | h0
        · norm_num
        rcases eq_or_ne n 1 with rfl | h1
        · norm_num
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        push_cast; rw [pow_succ (5 / 2 : ℝ) n]; nlinarith
    rcases Nat.le_succ_iff.mp hk with hk1 | rfl
    · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
      · have : k = 0 := Nat.eq_zero_of_le_zero hk0
        subst this; simp; exact one_le_pow₀ (by norm_num)
      · rcases eq_or_ne m 0 with rfl | hm0
        · norm_num
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          simp only [pow_one]
          nlinarith [hsq m]
    · exact hsq m
  have hcoef := abs_theta32Coeff_le m
  calc (m : ℝ) ^ k * |(theta32Coeff m : ℝ)| * (Real.exp (-2 * Real.pi)) ^ m
      ≤ (5 / 2 : ℝ) ^ m * (14000000 * (10 : ℝ) ^ m) * (1868 / 1000000 : ℝ) ^ m := by
        have h1 : (m : ℝ) ^ k * |(theta32Coeff m : ℝ)| ≤ (5 / 2 : ℝ) ^ m * (14000000 * (10 : ℝ) ^ m) :=
          mul_le_mul hm2 hcoef (abs_nonneg _) (by positivity)
        have h2 : (Real.exp (-2 * Real.pi)) ^ m ≤ (1868 / 1000000 : ℝ) ^ m :=
          pow_le_pow_left₀ hq_nn hq m
        exact mul_le_mul h1 h2 (pow_nonneg hq_nn m) (by positivity)
    _ = 14000000 * ((5 / 2 : ℝ) * 10 * (1868 / 1000000 : ℝ)) ^ m := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ 14000000 * (1 / 20 : ℝ) ^ m := by
        gcongr; norm_num

/-- **Theorem B (`extremal_32_strict_local_max_hessian`)**:
For the extremal 32-dimensional even unimodular theta series
$a_m = [q^m](E_4(q)^4 - 960 E_4(q)\Delta(q))$, at $t = 1$:
$$\frac{2}{34} \sum_{m \ge 0} (2\pi m)^2 a_m e^{-2\pi m}
  < \sum_{m \ge 0} (2\pi m) a_m e^{-2\pi m}.$$
(Note that the $m = 0$ term vanishes because of the factor $m$, and the $m = 1$
term vanishes because $a_1 = 0$, so the sum is over $m \ge 2$.)
Hence for any spherical 4-design extremal 32-dimensional lattice (such as $BW_{32}$
or $L(QR_{32})$), the full Hessian $H_{\mathcal{L}_{32}}(X, X; 1)$ is strictly
negative-definite! -/
theorem extremal_32_strict_local_max_hessian :
    (2 / 34 : ℝ) * ∑' m : ℕ, (2 * Real.pi * (m : ℝ)) ^ 2 * (theta32Coeff m : ℝ) *
      Real.exp (-2 * Real.pi * (m : ℝ)) <
    ∑' m : ℕ, (2 * Real.pi * (m : ℝ)) * (theta32Coeff m : ℝ) *
      Real.exp (-2 * Real.pi * (m : ℝ)) := by
  have hS1 : Summable (fun m : ℕ => (m : ℝ) * (theta32Coeff m : ℝ) * Real.exp (-2 * Real.pi * m)) := by
    simpa using summable_theta32_weighted 1 (by norm_num)
  have hS2 : Summable (fun m : ℕ => (m : ℝ) ^ 2 * (theta32Coeff m : ℝ) * Real.exp (-2 * Real.pi * m)) :=
    summable_theta32_weighted 2 (by norm_num)
  -- Factor out 2 * π > 0
  have hL : (2 / 34 : ℝ) * ∑' m : ℕ, (2 * Real.pi * (m : ℝ)) ^ 2 * (theta32Coeff m : ℝ) *
      Real.exp (-2 * Real.pi * (m : ℝ)) =
      (2 * Real.pi) * ∑' m : ℕ, ((2 * Real.pi / 17) * (m : ℝ) ^ 2 * (theta32Coeff m : ℝ) *
        Real.exp (-2 * Real.pi * (m : ℝ))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext m; ring
  have hR : ∑' m : ℕ, (2 * Real.pi * (m : ℝ)) * (theta32Coeff m : ℝ) *
      Real.exp (-2 * Real.pi * (m : ℝ)) =
      (2 * Real.pi) * ∑' m : ℕ, ((m : ℝ) * (theta32Coeff m : ℝ) *
        Real.exp (-2 * Real.pi * (m : ℝ))) := by
    rw [← tsum_mul_left]
    congr 1; ext m; ring
  rw [hL, hR]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  set f : ℕ → ℝ := fun m =>
    (m : ℝ) * (1 - 2 * Real.pi / 17 * (m : ℝ)) * (theta32Coeff m : ℝ) *
      Real.exp (-2 * Real.pi * (m : ℝ))
  have hf_sum : Summable f := by
    have heq : f = fun m : ℕ =>
        (m : ℝ) * (theta32Coeff m : ℝ) * Real.exp (-2 * Real.pi * (m : ℝ)) -
        (2 * Real.pi / 17) * ((m : ℝ) ^ 2 * (theta32Coeff m : ℝ) * Real.exp (-2 * Real.pi * (m : ℝ))) := by
      ext m; simp only [f]; ring
    rw [heq]
    exact hS1.sub (hS2.mul_left _)
  have hdiff : (∑' m : ℕ, (m : ℝ) * (theta32Coeff m : ℝ) * Real.exp (-2 * Real.pi * (m : ℝ))) -
      (∑' m : ℕ, (2 * Real.pi / 17) * (m : ℝ) ^ 2 * (theta32Coeff m : ℝ) *
        Real.exp (-2 * Real.pi * (m : ℝ))) = ∑' m : ℕ, f m := by
    have h2' : Summable (fun m : ℕ =>
        (2 * Real.pi / 17) * (m : ℝ) ^ 2 * (theta32Coeff m : ℝ) * Real.exp (-2 * Real.pi * (m : ℝ))) := by
      have : (fun m : ℕ => (2 * Real.pi / 17) * (m : ℝ) ^ 2 * (theta32Coeff m : ℝ) *
          Real.exp (-2 * Real.pi * (m : ℝ))) =
          fun m : ℕ => (2 * Real.pi / 17) * ((m : ℝ) ^ 2 * (theta32Coeff m : ℝ) *
            Real.exp (-2 * Real.pi * (m : ℝ))) := by ext m; ring
      rw [this]; exact hS2.mul_left _
    rw [← hS1.tsum_sub h2']
    congr 1; ext m; simp only [f]; ring
  suffices hpos : 0 < ∑' m : ℕ, f m by linarith
  -- Split tsum into range 7 and tail m ≥ 7
  rw [← hf_sum.sum_add_tsum_nat_add 7]
  set q := Real.exp (-2 * Real.pi)
  have hq_lo : (1867 / 1000000 : ℝ) ≤ q := exp_neg_two_pi_bounds.1
  have hq_hi : q ≤ (1868 / 1000000 : ℝ) := exp_neg_two_pi_bounds.2
  have hq_pos : 0 < q := Real.exp_pos _
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hexp_pow : ∀ m : ℕ, Real.exp (-2 * Real.pi * (m : ℝ)) = q ^ m := by
    intro m; simp only [q]; rw [← Real.exp_nat_mul]; ring_nf
  -- Part 1: Lower bound on finite sum m = 0..6
  have hpart : (24 / 10000 : ℝ) < ∑ m ∈ Finset.range 7, f m := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [f, hexp_pow, theta32Coeff_0, theta32Coeff_1, theta32Coeff_2, theta32Coeff_3,
      theta32Coeff_4, theta32Coeff_5, theta32Coeff_6]
    push_cast
    -- Term m=2 is positive; terms m=3,4,5,6 are negative
    have ht2 : (2670 / 10000 : ℝ) ≤
        2 * (1 - 2 * Real.pi / 17 * 2) * 146880 * q ^ 2 := by
      have h1 : (1 - 2 * (3.1416 : ℝ) / 17 * 2) ≤ 1 - 2 * Real.pi / 17 * 2 := by linarith
      have hq2 : (1867 / 1000000 : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by norm_num) hq_lo 2
      have h1_pos : (0 : ℝ) ≤ 1 - 2 * (3.1416 : ℝ) / 17 * 2 := by norm_num
      have hmul : (1 - 2 * (3.1416 : ℝ) / 17 * 2) * (1867 / 1000000 : ℝ) ^ 2 ≤
          (1 - 2 * Real.pi / 17 * 2) * q ^ 2 :=
        mul_le_mul h1 hq2 (by norm_num) (by linarith)
      nlinarith
    have hneg_term : ∀ (m : ℕ) (c : ℝ), 3 ≤ m → 0 ≤ c →
        (m : ℝ) * (1 - 2 * (3.1416 : ℝ) / 17 * (m : ℝ)) * c * (1868 / 1000000 : ℝ) ^ m ≤
        (m : ℝ) * (1 - 2 * Real.pi / 17 * (m : ℝ)) * c * q ^ m := by
      intro m c hm hc
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : 2 * Real.pi / 17 * (m : ℝ) - 1 ≤ 2 * (3.1416 : ℝ) / 17 * (m : ℝ) - 1 := by
        nlinarith
      have h1_nn : 0 ≤ 2 * Real.pi / 17 * (m : ℝ) - 1 := by nlinarith
      have hqm : q ^ m ≤ (1868 / 1000000 : ℝ) ^ m := pow_le_pow_left₀ hq_pos.le hq_hi m
      have hmul : (2 * Real.pi / 17 * (m : ℝ) - 1) * q ^ m ≤
          (2 * (3.1416 : ℝ) / 17 * (m : ℝ) - 1) * (1868 / 1000000 : ℝ) ^ m :=
        mul_le_mul h1 hqm (pow_nonneg hq_pos.le m) (by linarith)
      have hmc : 0 ≤ (m : ℝ) * c := by positivity
      nlinarith
    have ht3 := hneg_term 3 64757760 (by norm_num) (by norm_num)
    have ht4 := hneg_term 4 4844836800 (by norm_num) (by norm_num)
    have ht5 := hneg_term 5 137695887360 (by norm_num) (by norm_num)
    have ht6 := hneg_term 6 2121555283200 (by norm_num) (by norm_num)
    norm_num at ht3 ht4 ht5 ht6 ⊢
    linarith
  -- Part 2: Upper bound on tail |∑'_{k} f (k + 7)| ≤ 3 / 10000
  have htail : -(3 / 10000 : ℝ) ≤ ∑' k : ℕ, f (k + 7) := by
    have hdom : ∀ k : ℕ,
        -(2 * (3.1416 : ℝ) / 17 * 14000000 * 49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ k) ≤
          f (k + 7) := by
      intro k
      simp only [f, hexp_pow]
      have hk7_pos : (7 : ℝ) ≤ ((k + 7 : ℕ) : ℝ) := by exact_mod_cast (show 7 ≤ k + 7 by omega)
      have hfac : |((k + 7 : ℕ) : ℝ) * (1 - 2 * Real.pi / 17 * ((k + 7 : ℕ) : ℝ))| ≤
          (2 * (3.1416 : ℝ) / 17) * ((k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hneg : 1 - 2 * Real.pi / 17 * ((k + 7 : ℕ) : ℝ) ≤ 0 := by nlinarith
        rw [abs_of_nonpos hneg]
        nlinarith
      have hpow_step : ∀ j : ℕ, ((j + 7 : ℕ) : ℝ) ^ 2 * (1868 / 100000 : ℝ) ^ (j + 7) ≤
          49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ j := by
        intro j
        induction j with
        | zero => norm_num
        | succ j ih =>
          have h1 : ((j + 1 + 7 : ℕ) : ℝ) ^ 2 * (1868 / 100000 : ℝ) ^ (j + 1 + 7) ≤
              (1 / 40 : ℝ) * (((j + 7 : ℕ) : ℝ) ^ 2 * (1868 / 100000 : ℝ) ^ (j + 7)) := by
            have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            have hpow : (1868 / 100000 : ℝ) ^ (j + 1 + 7) =
                (1868 / 100000 : ℝ) * (1868 / 100000 : ℝ) ^ (j + 7) := by
              rw [show j + 1 + 7 = (j + 7) + 1 by omega, pow_succ]; ring
            rw [hpow]
            have hpoly : ((j + 1 + 7 : ℕ) : ℝ) ^ 2 * (1868 / 100000 : ℝ) ≤
                (1 / 40 : ℝ) * ((j + 7 : ℕ) : ℝ) ^ 2 := by
              push_cast; nlinarith
            have hnn : 0 ≤ (1868 / 100000 : ℝ) ^ (j + 7) := by positivity
            nlinarith
          calc ((j + 1 + 7 : ℕ) : ℝ) ^ 2 * (1868 / 100000 : ℝ) ^ (j + 1 + 7)
              ≤ (1 / 40 : ℝ) * (((j + 7 : ℕ) : ℝ) ^ 2 * (1868 / 100000 : ℝ) ^ (j + 7)) := h1
            _ ≤ (1 / 40 : ℝ) * (49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = 49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ (j + 1) := by
                rw [pow_succ]; ring
      have hpow_k := hpow_step k
      have habs_le : |((k + 7 : ℕ) : ℝ) * (1 - 2 * Real.pi / 17 * ((k + 7 : ℕ) : ℝ)) *
          (theta32Coeff (k + 7) : ℝ) * q ^ (k + 7)| ≤
          2 * (3.1416 : ℝ) / 17 * 14000000 * 49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ k := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le _)]
        have hcoef := abs_theta32Coeff_le (k + 7)
        have hqm : q ^ (k + 7) ≤ (1868 / 1000000 : ℝ) ^ (k + 7) :=
          pow_le_pow_left₀ hq_pos.le hq_hi (k + 7)
        have h10q : (10 : ℝ) ^ (k + 7) * q ^ (k + 7) ≤ (1868 / 100000 : ℝ) ^ (k + 7) := by
          calc (10 : ℝ) ^ (k + 7) * q ^ (k + 7)
              ≤ (10 : ℝ) ^ (k + 7) * (1868 / 1000000 : ℝ) ^ (k + 7) :=
                mul_le_mul_of_nonneg_left hqm (by positivity)
            _ = (1868 / 100000 : ℝ) ^ (k + 7) := by rw [← mul_pow]; norm_num
        calc |((k + 7 : ℕ) : ℝ) * (1 - 2 * Real.pi / 17 * ((k + 7 : ℕ) : ℝ))| *
              |(theta32Coeff (k + 7) : ℝ)| * q ^ (k + 7)
            ≤ (2 * (3.1416 : ℝ) / 17 * ((k + 7 : ℕ) : ℝ) ^ 2) *
              (14000000 * (10 : ℝ) ^ (k + 7)) * q ^ (k + 7) := by
                gcongr
          _ = 2 * (3.1416 : ℝ) / 17 * 14000000 *
              (((k + 7 : ℕ) : ℝ) ^ 2 * ((10 : ℝ) ^ (k + 7) * q ^ (k + 7))) := by ring
          _ ≤ 2 * (3.1416 : ℝ) / 17 * 14000000 *
              (((k + 7 : ℕ) : ℝ) ^ 2 * (1868 / 100000 : ℝ) ^ (k + 7)) := by gcongr
          _ ≤ 2 * (3.1416 : ℝ) / 17 * 14000000 *
              (49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ k) := by gcongr
          _ = _ := by ring
      linarith [neg_abs_le (((k + 7 : ℕ) : ℝ) * (1 - 2 * Real.pi / 17 * ((k + 7 : ℕ) : ℝ)) *
        (theta32Coeff (k + 7) : ℝ) * q ^ (k + 7))]
    have hgeom_sum : Summable (fun k : ℕ =>
        -(2 * (3.1416 : ℝ) / 17 * 14000000 * 49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ k)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).neg
    have htsum_le := Summable.tsum_le_tsum hdom hgeom_sum (hf_sum.comp_injective (add_left_injective 7))
    have hval : ∑' k : ℕ,
        -(2 * (3.1416 : ℝ) / 17 * 14000000 * 49 * (1868 / 100000 : ℝ) ^ 7 * (1 / 40 : ℝ) ^ k) =
        -(2 * (3.1416 : ℝ) / 17 * 14000000 * 49 * (1868 / 100000 : ℝ) ^ 7 * (40 / 39 : ℝ)) := by
      rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [hval] at htsum_le
    have hnum : -(3 / 10000 : ℝ) ≤
        -(2 * (3.1416 : ℝ) / 17 * 14000000 * 49 * (1868 / 100000 : ℝ) ^ 7 * (40 / 39 : ℝ)) := by
      norm_num
    linarith
  linarith

end StableTheta.Barrier32
