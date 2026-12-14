module

public import Mathlib

@[expose] public section

/-!
# Nonvanishing of First Generalized Bernoulli Sums for Odd Dirichlet Characters

We prove that for every primitive odd Dirichlet character `χ` modulo `N`,
$$\sum_{j \in \mathbb{Z}/N\mathbb{Z}} \chi(j) \left(\frac{1}{2} - \frac{j.\mathrm{val}}{N}\right) \neq 0,$$
and lift this to every odd Dirichlet character modulo `N`.

The proof connects `L(χ⁻¹, 1) ≠ 0` (from Mathlib's `DirichletCharacter.LFunction_apply_one_ne_zero`)
to the finite character sum via `gaussSum_mulShift_of_isPrimitive`, summation by parts,
and `tendsto_tsum_of_dominated_convergence` (avoiding conditional convergence).
-/

namespace Rohrlich

open Complex DirichletCharacter ZMod Filter Topology

noncomputable section

/-- Explicit exponential formula for `ZMod.stdAddChar`. -/
lemma stdAddChar_eq_exp {N : ℕ} [NeZero N] (j : ZMod N) :
    (stdAddChar j : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  push_cast
  congr 1
  ring

/-- `stdAddChar x = 1 ↔ x = 0`. -/
lemma stdAddChar_ne_one_of_ne_zero {N : ℕ} [NeZero N] {x : ZMod N} (hx : x ≠ 0) :
    stdAddChar x ≠ 1 := by
  intro h1
  exact hx (ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm))

/-- Helper: for a primitive Dirichlet character `χ` mod `N`, `gaussSum χ stdAddChar ≠ 0`. -/
lemma gaussSum_ne_zero_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) : gaussSum χ stdAddChar ≠ 0 := by
  intro h0
  have hall : ∀ a : ZMod N, ∑ b : ZMod N, χ b * stdAddChar (a * b) = 0 := by
    intro a
    have h := gaussSum_mulShift_of_isPrimitive stdAddChar hprim a
    rw [h0, mul_zero] at h
    simpa [gaussSum, AddChar.mulShift_apply] using h
  have hsum0 : ∑ a : ZMod N, (∑ b : ZMod N, χ b * stdAddChar (a * b)) * stdAddChar (-a) = 0 := by
    simp [hall]
  have horth : ∀ t : ZMod N, ∑ a : ZMod N, stdAddChar (a * t) = if t = 0 then (N : ℂ) else 0 := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp
    · simp only [ht, ↓reduceIte]
      have hne : stdAddChar t ≠ 1 := stdAddChar_ne_one_of_ne_zero ht
      have hshift : stdAddChar t * ∑ a : ZMod N, stdAddChar (a * t) =
          ∑ a : ZMod N, stdAddChar (a * t) := by
        rw [Finset.mul_sum]
        have h1 : ∀ a : ZMod N, stdAddChar t * stdAddChar (a * t) = stdAddChar ((a + 1) * t) := by
          intro a; rw [← AddChar.map_add_eq_mul]; congr 1; ring
        simp_rw [h1]
        exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
      have h0' : (stdAddChar t - 1) * ∑ a : ZMod N, stdAddChar (a * t) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp h0').resolve_left (sub_ne_zero.mpr hne)
  have hsumN : ∑ a : ZMod N, (∑ b : ZMod N, χ b * stdAddChar (a * b)) * stdAddChar (-a) =
      (N : ℂ) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ b : ZMod N,
        ∑ a : ZMod N, χ b * stdAddChar (a * b) * stdAddChar (-a) =
          χ b * (if b - 1 = 0 then (N : ℂ) else 0) := by
      intro b
      rw [← horth (b - 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2; ring
    simp_rw [hinner]
    rw [Finset.sum_eq_single (1 : ZMod N)]
    · simp
    · intro b _ hb; simp [sub_eq_zero.not.mpr hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsumN] at hsum0
  exact Nat.cast_ne_zero.mpr (NeZero.ne N) hsum0

/-- Summation by parts for an absolutely summable series `∑' n, z^(n+1) * a n` with `‖z‖ ≤ 1, z ≠ 1`,
where `a : ℕ → ℂ` tends to `0` and `∑' n, (a n - a (n + 1))` converges absolutely. -/
lemma tsum_pow_mul_eq_sbp {z : ℂ} (hz : z ≠ 1) {a : ℕ → ℂ}
    (ha_sum : Summable (fun n : ℕ => z ^ (n + 1) * a n))
    (ha_diff : Summable (fun n : ℕ => (z * (1 - z ^ (n + 1)) / (1 - z)) * (a n - a (n + 1))))
    (ha_zero : Tendsto (fun n : ℕ => (z * (1 - z ^ n) / (1 - z)) * a n) atTop (𝓝 0)) :
    (∑' n : ℕ, z ^ (n + 1) * a n) =
      ∑' n : ℕ, (z * (1 - z ^ (n + 1)) / (1 - z)) * (a n - a (n + 1)) := by
  let S : ℕ → ℂ := fun n => z * (1 - z ^ n) / (1 - z)
  have hS_step : ∀ n : ℕ, S (n + 1) - S n = z ^ (n + 1) := by
    intro n
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    simp only [S]
    field_simp [h1z]
    ring
  have hpart : ∀ M : ℕ,
      (∑ n ∈ Finset.range M, z ^ (n + 1) * a n) =
        (∑ n ∈ Finset.range M, S (n + 1) * (a n - a (n + 1))) + S M * a M := by
    intro M
    induction M with
    | zero => simp [S]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hS_step M]
      ring
  have hL : Tendsto (fun M => ∑ n ∈ Finset.range M, z ^ (n + 1) * a n) atTop
      (𝓝 (∑' n : ℕ, z ^ (n + 1) * a n)) := ha_sum.hasSum.tendsto_sum_nat
  have hR : Tendsto (fun M => (∑ n ∈ Finset.range M, S (n + 1) * (a n - a (n + 1))) + S M * a M)
      atTop (𝓝 ((∑' n : ℕ, S (n + 1) * (a n - a (n + 1))) + 0)) :=
    ha_diff.hasSum.tendsto_sum_nat.add ha_zero
  rw [add_zero] at hR
  exact tendsto_nhds_unique (by simpa [← hpart] using hL) hR

/-- Key limit lemma: for `z : ℂ` on the unit circle (`‖z‖ = 1`) with `z ≠ 1`,
`∑' n, z^(n+1) / (n+1)^σ → -Complex.log (1 - z)` as `σ → 1⁺`. -/
lemma tendsto_tsum_pow_div_cpow_at_one {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1) :
    Tendsto (fun σ : ℝ => ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (-Complex.log (1 - z))) := by
  let S : ℕ → ℂ := fun n => z * (1 - z ^ n) / (1 - z)
  have hS_bound : ∀ n : ℕ, ‖S n‖ ≤ 2 / ‖1 - z‖ := by
    intro n
    simp only [S, norm_div, norm_mul, hnorm, one_mul]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc ‖1 - z ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ n‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ ^ n := by rw [norm_one, norm_pow]
      _ = 2 := by rw [hnorm, one_pow]; norm_num
  -- Bound on `1/(n+1)^σ - 1/(n+2)^σ ≤ 2 / ((n+1)*(n+2))` for `σ ∈ [1, 2]` (via MVT on `t ↦ t^(-σ)`):
  have hdiff_bound : ∀ σ : ℝ, 1 ≤ σ → σ ≤ 2 → ∀ n : ℕ,
      ‖(((n + 1 : ℝ) : ℂ) ^ (-(σ : ℂ)) - ((n + 2 : ℝ) : ℂ) ^ (-(σ : ℂ)))‖ ≤
        2 / (((n + 1 : ℝ) * (n + 2 : ℝ))) := by
    intro σ hσ1 hσ2 n
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hreal : (((n + 1 : ℝ) : ℂ) ^ (-(σ : ℂ)) - ((n + 2 : ℝ) : ℂ) ^ (-(σ : ℂ))) =
        ((((n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn1.le (-σ),
        ← Complex.ofReal_cpow hn2.le (-σ)]
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
    · -- Use `1 - (x / y)^σ ≤ σ * (1 - x / y)`? Wait: even simpler!
      -- Since `σ ≤ 2`, `(n+1)^(-σ) - (n+2)^(-σ) = (n+1)^(-σ) * (1 - ((n+1)/(n+2))^σ)`
      -- `≤ (n+1)^(-1) * (1 - ((n+1)/(n+2))^2) = (1/(n+1)) * ((2n+3)/(n+2)^2) ≤ 2 / ((n+1)*(n+2))`!
      have hr_le : ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℝ) ≤ ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ σ := by
        apply Real.rpow_le_rpow_of_exponent_ge (div_pos hn1 hn2)
        · rw [div_le_one hn2]; linarith
        · exact hσ2
      have hpow1 : (n + 1 : ℝ) ^ (-σ) ≤ (n + 1 : ℝ) ^ (-(1 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n + 1) (by linarith)
      have hfactor : (n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ) =
          (n + 1 : ℝ) ^ (-σ) * (1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ σ) := by
        rw [mul_sub, mul_one, Real.div_rpow hn1.le hn2.le, ← mul_div_assoc,
          ← Real.rpow_add hn1, neg_add_cancel, Real.rpow_zero, one_div, Real.rpow_neg hn2.le]
      rw [hfactor]
      have h1 : 1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ σ ≤ 1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℝ) := by
        linarith
      have h2 : 1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℝ) ≤ 2 / (n + 2 : ℝ) := by
        rw [show ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℝ) = ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℕ) by
          exact_mod_cast Real.rpow_natCast _ 2]
        field_simp [hn2.ne']
        nlinarith
      have hnonneg : 0 ≤ 1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ σ := by
        have : ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ σ ≤ 1 :=
          Real.rpow_le_one (div_nonneg hn1.le hn2.le) ((div_le_one hn2).mpr (by linarith)) (by linarith)
        linarith
      calc (n + 1 : ℝ) ^ (-σ) * (1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ σ)
          ≤ (n + 1 : ℝ) ^ (-(1 : ℝ)) * (2 / (n + 2 : ℝ)) :=
            mul_le_mul hpow1 (h1.trans h2) hnonneg (by positivity)
        _ = 2 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hn1.ne', hn2.ne']
    · have hle : (n + 2 : ℝ) ^ (-σ) ≤ (n + 1 : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg hn1.le, Real.rpow_neg hn2.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hn1 σ)
          (Real.rpow_le_rpow hn1.le (by linarith) (by linarith))
      linarith
  -- Dominating summable sequence `bound n = (4 / ‖1 - z‖) / ((n + 1) * (n + 2))`:
  have hbound_sum : Summable (fun n : ℕ => (2 / ‖1 - z‖) * (2 / ((n + 1 : ℝ) * (n + 2 : ℝ)))) := by
    have htele : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * (n + 2 : ℝ))) := by
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.comp_injective Nat.succ_injective)
      simp only [Function.comp_apply, Nat.cast_succ, one_div]
      apply inv_anti₀ (by positivity)
      nlinarith
    have hmul := htele.mul_left ((2 / ‖1 - z‖) * 2)
    refine hmul.congr fun n => by ring
  -- Step 1: Limit as `σ → 1⁺` equals `∑' n, S (n + 1) * (1/(n+1) - 1/(n+2))`.
  have hlim1 : Tendsto (fun σ : ℝ => ∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑' n : ℕ, S (n + 1) * ((((n + 1 : ℝ) : ℂ) ^ (-(1 : ℂ))) - (((n + 2 : ℝ) : ℂ) ^ (-(1 : ℂ)))))) := by
    have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
        (∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ)) =
        ∑' n : ℕ, S (n + 1) * ((((n + 1 : ℝ) : ℂ) ^ (-(σ : ℂ))) - (((n + 2 : ℝ) : ℂ) ^ (-(σ : ℂ)))) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
      have hσ1 : 1 < σ := hσ.1
      have hσ2 : σ ≤ 2 := hσ.2.le
      have hrew : (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ)) =
          (fun n : ℕ => z ^ (n + 1) * ((n + 1 : ℝ) : ℂ) ^ (-(σ : ℂ))) := by
        ext n; rw [div_eq_mul_inv, Complex.cpow_neg]
      rw [hrew]
      have hcast2 : ∀ n : ℕ, (((((n + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) = ((n + 2 : ℝ) : ℂ) := by
        intro n; push_cast; ring
      have hsbp : (∑' n : ℕ, z ^ (n + 1) * ((n + 1 : ℝ) : ℂ) ^ (-(σ : ℂ))) =
          ∑' n : ℕ, (z * (1 - z ^ (n + 1)) / (1 - z)) *
            ((((n + 1 : ℝ) : ℂ) ^ (-(σ : ℂ))) - (((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-(σ : ℂ)))) := by
        apply tsum_pow_mul_eq_sbp hz
        · refine Summable.of_norm ?_
          have hsum_r : Summable (fun n : ℕ => ((n + 1 : ℝ)) ^ (-σ)) := by
            have h := Real.summable_nat_rpow_inv.mpr hσ1
            refine (h.comp_injective Nat.succ_injective).congr fun n => ?_
            simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
          refine hsum_r.congr fun n => ?_
          rw [norm_mul, norm_pow, hnorm, one_pow, one_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
          simp
        · refine Summable.of_norm_bounded hbound_sum fun n => ?_
          rw [hcast2 n, norm_mul]
          exact mul_le_mul (hS_bound (n + 1)) (hdiff_bound σ hσ1.le hσ2 n) (norm_nonneg _)
            (div_nonneg (by norm_num) (norm_nonneg _))
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (g := fun n : ℕ => (2 / ‖1 - z‖) * ((n + 1 : ℝ)) ^ (-σ))
            (fun _ => norm_nonneg _) (fun n => ?_) ?_
          · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
            simp only [neg_re, ofReal_re]
            exact mul_le_mul_of_nonneg_right (hS_bound n) (by positivity)
          · have h0 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)) ^ (-σ)) atTop (𝓝 0) :=
              (tendsto_rpow_neg_atTop (by linarith : 0 < σ)).comp
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
            simpa using h0.const_mul (2 / ‖1 - z‖)
      simpa only [S, hcast2] using hsbp
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n => ?_) ?_
    · -- Pointwise continuity at `σ = 1`:
      have hc1 : ContinuousAt (fun σ : ℝ => ((n + 1 : ℝ) : ℂ) ^ (-(σ : ℂ))) 1 := by
        have hpos : ((n + 1 : ℝ) : ℂ) ∈ Complex.slitPlane :=
          Or.inl (by simp; positivity)
        fun_prop (disch := exact hpos)
      have hc2 : ContinuousAt (fun σ : ℝ => ((n + 2 : ℝ) : ℂ) ^ (-(σ : ℂ))) 1 := by
        have hpos : ((n + 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
          Or.inl (by simp; positivity)
        fun_prop (disch := exact hpos)
      exact ((hc1.sub hc2).const_mul (S (n + 1))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ n
      rw [norm_mul]
      exact mul_le_mul (hS_bound (n + 1)) (hdiff_bound σ hσ.1.le hσ.2.le n) (norm_nonneg _)
        (div_nonneg (by norm_num) (norm_nonneg _))
  -- Step 2: Show the same SBP sum equals `-Complex.log (1 - z)` via `r → 1⁻` on `∑ (r*z)^(n+1)/(n+1)`!
  have hlim2 : Tendsto (fun r : ℝ => ∑' n : ℕ, ((r : ℂ) * z) ^ (n + 1) / ((n + 1 : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑' n : ℕ, S (n + 1) * ((((n + 1 : ℝ) : ℂ) ^ (-(1 : ℂ))) - (((n + 2 : ℝ) : ℂ) ^ (-(1 : ℂ)))))) := by
    -- For `r ∈ (1/2, 1)`, `‖1 - r * z‖ ≥ ‖1 - z‖ / 2` (eventually near `1`), so `S_r(n)` is uniformly bounded!
    have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
    have hnear : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ‖1 - z‖ / 2 ≤ ‖1 - (r : ℂ) * z‖ ∧ 0 < r ∧ r < 1 := by
      have hcont : ContinuousAt (fun r : ℝ => ‖1 - (r : ℂ) * z‖) 1 := by fun_prop
      have hgt : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), ‖1 - z‖ / 2 < ‖1 - (r : ℂ) * z‖ :=
        hcont.eventually (Ioi_mem_nhds (by
          change ‖1 - z‖ / 2 < ‖1 - ((1 : ℝ) : ℂ) * z‖
          rw [Complex.ofReal_one, one_mul]; linarith))
      filter_upwards [hgt.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)]
        with r hr1 hr2
      exact ⟨hr1.le, hr2.1, hr2.2⟩
    let bound2 : ℕ → ℝ := fun n => (4 / ‖1 - z‖) * (2 / ((n + 1 : ℝ) * (n + 2 : ℝ)))
    have hbound2_sum : Summable bound2 := by
      have h := hbound_sum.mul_left 2
      refine h.congr fun n => by simp only [bound2]; ring
    have hev2 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        (∑' n : ℕ, ((r : ℂ) * z) ^ (n + 1) / ((n + 1 : ℝ) : ℂ)) =
        ∑' n : ℕ, (((r : ℂ) * z) * (1 - ((r : ℂ) * z) ^ (n + 1)) / (1 - (r : ℂ) * z)) *
          ((((n + 1 : ℝ) : ℂ) ^ (-(1 : ℂ))) - (((n + 2 : ℝ) : ℂ) ^ (-(1 : ℂ)))) := by
      filter_upwards [hnear] with r ⟨hnorm_r, hr0, hr1⟩
      have hrz_ne : (r : ℂ) * z ≠ 1 := by
        intro h; rw [h, sub_self, norm_zero] at hnorm_r; linarith
      have hrz_norm : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hnorm, mul_one]; exact hr1
      have hrew : (fun n : ℕ => ((r : ℂ) * z) ^ (n + 1) / ((n + 1 : ℝ) : ℂ)) =
          (fun n : ℕ => ((r : ℂ) * z) ^ (n + 1) * ((n + 1 : ℝ) : ℂ) ^ (-(1 : ℂ))) := by
        ext n; rw [div_eq_mul_inv, Complex.cpow_neg_one]
      rw [hrew]
      have hcast2 : ∀ n : ℕ, (((((n + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ) = ((n + 2 : ℝ) : ℂ) := by
        intro n; push_cast; ring
      have hsbp : (∑' n : ℕ, ((r : ℂ) * z) ^ (n + 1) * ((n + 1 : ℝ) : ℂ) ^ (-(1 : ℂ))) =
          ∑' n : ℕ, (((r : ℂ) * z) * (1 - ((r : ℂ) * z) ^ (n + 1)) / (1 - (r : ℂ) * z)) *
            ((((n + 1 : ℝ) : ℂ) ^ (-(1 : ℂ))) - (((((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) ^ (-(1 : ℂ)))) := by
        apply tsum_pow_mul_eq_sbp hrz_ne
        · refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hrz_norm) fun n => ?_
          rw [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
          simp only [neg_re, one_re, Real.rpow_neg_one]
          have hinv : ((n + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have hpow : ‖(r : ℂ) * z‖ ^ (n + 1) ≤ ‖(r : ℂ) * z‖ ^ n := by
            rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) hrz_norm.le
          exact le_trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hinv) hpow
        · refine Summable.of_norm_bounded hbound2_sum fun n => ?_
          rw [hcast2 n, norm_mul]
          have hSr : ‖((r : ℂ) * z) * (1 - ((r : ℂ) * z) ^ (n + 1)) / (1 - (r : ℂ) * z)‖ ≤ 4 / ‖1 - z‖ := by
            rw [norm_div, norm_mul]
            have hnum : ‖(r : ℂ) * z‖ * ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ ≤ 2 := by
              have h1 : ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ ≤ 2 := by
                calc ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖((r : ℂ) * z) ^ (n + 1)‖ := norm_sub_le _ _
                  _ ≤ 1 + 1 := by rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg _) hrz_norm.le (n := n + 1)]
                  _ = 2 := by norm_num
              nlinarith [norm_nonneg ((r : ℂ) * z), norm_nonneg (1 - ((r : ℂ) * z) ^ (n + 1))]
            calc ‖(r : ℂ) * z‖ * ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ / ‖1 - (r : ℂ) * z‖
                ≤ 2 / (‖1 - z‖ / 2) := div_le_div₀ (by norm_num) hnum (by positivity) hnorm_r
              _ = 4 / ‖1 - z‖ := by ring
          exact mul_le_mul hSr (hdiff_bound 1 le_rfl (by norm_num) n) (norm_nonneg _) (by positivity)
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (g := fun n : ℕ => (4 / ‖1 - z‖) * ((n + 1 : ℝ))⁻¹)
            (fun _ => norm_nonneg _) (fun n => ?_) ?_
          · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
            simp only [neg_re, one_re, Real.rpow_neg_one]
            have hSr : ‖((r : ℂ) * z) * (1 - ((r : ℂ) * z) ^ n) / (1 - (r : ℂ) * z)‖ ≤ 4 / ‖1 - z‖ := by
              rw [norm_div, norm_mul]
              have h1 : ‖1 - ((r : ℂ) * z) ^ n‖ ≤ 2 := by
                calc ‖1 - ((r : ℂ) * z) ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖((r : ℂ) * z) ^ n‖ := norm_sub_le _ _
                  _ ≤ 1 + 1 := by rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg _) hrz_norm.le (n := n)]
                  _ = 2 := by norm_num
              have hnum : ‖(r : ℂ) * z‖ * ‖1 - ((r : ℂ) * z) ^ n‖ ≤ 2 := by
                nlinarith [norm_nonneg ((r : ℂ) * z), norm_nonneg (1 - ((r : ℂ) * z) ^ n)]
              calc ‖(r : ℂ) * z‖ * ‖1 - ((r : ℂ) * z) ^ n‖ / ‖1 - (r : ℂ) * z‖
                  ≤ 2 / (‖1 - z‖ / 2) := div_le_div₀ (by norm_num) hnum (by positivity) hnorm_r
                _ = 4 / ‖1 - z‖ := by ring
            exact mul_le_mul_of_nonneg_right hSr (by positivity)
          · have h0 : Tendsto (fun n : ℕ => ((n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using h0.const_mul (4 / ‖1 - z‖)
      simpa only [hcast2] using hsbp
    refine Tendsto.congr' (hev2.mono fun _ h => h.symm) ?_
    refine tendsto_tsum_of_dominated_convergence hbound2_sum (fun n => ?_) ?_
    · have hcont : ContinuousAt
          (fun r : ℝ => (((r : ℂ) * z) * (1 - ((r : ℂ) * z) ^ (n + 1)) / (1 - (r : ℂ) * z)) *
            ((((n + 1 : ℝ) : ℂ) ^ (-(1 : ℂ))) - (((n + 2 : ℝ) : ℂ) ^ (-(1 : ℂ))))) 1 := by
        have hne : 1 - ((1 : ℝ) : ℂ) * z ≠ 0 := by simpa using sub_ne_zero.mpr hz.symm
        fun_prop (disch := exact hne)
      simpa [S] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hnear] with r ⟨hnorm_r, hr0, hr1⟩ n
      have hrz_norm : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hnorm, mul_one]; exact hr1
      rw [norm_mul]
      have hSr : ‖((r : ℂ) * z) * (1 - ((r : ℂ) * z) ^ (n + 1)) / (1 - (r : ℂ) * z)‖ ≤ 4 / ‖1 - z‖ := by
        rw [norm_div, norm_mul]
        have h1 : ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ ≤ 2 := by
          calc ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖((r : ℂ) * z) ^ (n + 1)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one, norm_pow]; linarith [pow_le_one₀ (norm_nonneg _) hrz_norm.le (n := n + 1)]
            _ = 2 := by norm_num
        have hnum : ‖(r : ℂ) * z‖ * ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ ≤ 2 := by
          nlinarith [norm_nonneg ((r : ℂ) * z), norm_nonneg (1 - ((r : ℂ) * z) ^ (n + 1))]
        calc ‖(r : ℂ) * z‖ * ‖1 - ((r : ℂ) * z) ^ (n + 1)‖ / ‖1 - (r : ℂ) * z‖
            ≤ 2 / (‖1 - z‖ / 2) := div_le_div₀ (by norm_num) hnum (by positivity) hnorm_r
          _ = 4 / ‖1 - z‖ := by ring
      exact mul_le_mul hSr (hdiff_bound 1 le_rfl (by norm_num) n) (norm_nonneg _) (by positivity)
  -- Step 3: For `r ∈ (0, 1)`, `∑' n, (r*z)^(n+1)/(n+1) = -Complex.log (1 - r*z) → -Complex.log (1 - z)`!
  have hlim3 : Tendsto (fun r : ℝ => ∑' n : ℕ, ((r : ℂ) * z) ^ (n + 1) / ((n + 1 : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (-Complex.log (1 - z))) := by
    have hev3 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        (∑' n : ℕ, ((r : ℂ) * z) ^ (n + 1) / ((n + 1 : ℝ) : ℂ)) = -Complex.log (1 - (r : ℂ) * z) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
      have hrz_norm : ‖(r : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hnorm, mul_one]; exact hr1
      have hts := Complex.hasSum_taylorSeries_neg_log hrz_norm
      have h1 := hts.tsum_eq
      rw [← h1, hts.summable.tsum_eq_zero_add]
      simp [Nat.cast_add, Nat.cast_one]
    refine Tendsto.congr' (hev3.mono fun _ h => h.symm) ?_
    have hslit : 1 - z ∈ Complex.slitPlane := by
      left
      simp only [sub_re, one_re, sub_pos]
      have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hnorm.le
      refine lt_of_le_of_ne hre_le ?_
      intro hre1
      apply hz
      have him : z.im = 0 := by
        have hsq := Complex.normSq_apply z
        have hnsq : Complex.normSq z = 1 := by
          rw [← Complex.sq_norm, hnorm, one_pow]
        nlinarith
      exact Complex.ext (by simpa using hre1) (by simpa using him)
    have hcont : ContinuousAt (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) 1 := by
      have hcont_log : ContinuousAt Complex.log (1 - ((1 : ℝ) : ℂ) * z) :=
        (Complex.differentiableAt_log (by simpa using hslit)).continuousAt
      have hcont_in : ContinuousAt (fun r : ℝ => (1 : ℂ) - (r : ℂ) * z) 1 := by fun_prop
      exact (ContinuousAt.comp (g := Complex.log) (f := fun r : ℝ => (1 : ℂ) - (r : ℂ) * z)
        hcont_log hcont_in).neg
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq_lim := tendsto_nhds_unique hlim2 hlim3
  rwa [heq_lim] at hlim1

/-- Imaginary part identity: for `0 < θ < 1`,
`(-Complex.log (1 - exp (2πi θ))) - (-Complex.log (1 - exp (-2πi θ))) = 2πi * (1/2 - θ)`. -/
lemma neg_log_sub_neg_log_exp {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    (-Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * θ))) -
      (-Complex.log (1 - Complex.exp (-(2 * Real.pi * Complex.I * θ)))) =
      2 * Real.pi * Complex.I * (1 / 2 - θ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  -- Write `1 - exp(2πi θ) = (2 sin(πθ)) * exp(i * π(θ - 1/2))`:
  have hfac : 1 - Complex.exp (2 * Real.pi * Complex.I * θ) =
      ((2 * Real.sin (Real.pi * θ) : ℝ) : ℂ) *
        Complex.exp ((Real.pi * (θ - 1 / 2) : ℝ) * Complex.I) := by
    have hsin : ((Real.sin (Real.pi * θ) : ℝ) : ℂ) =
        (Complex.exp (Real.pi * θ * Complex.I) - Complex.exp (-(Real.pi * θ * Complex.I))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      push_cast
      have h1 : Complex.exp (-(↑Real.pi * ↑θ * I)) - Complex.exp (↑Real.pi * ↑θ * I) =
          -(Complex.exp (↑Real.pi * ↑θ * I) - Complex.exp (-(↑Real.pi * ↑θ * I))) := by ring
      rw [show -(↑Real.pi * ↑θ) * I = -(↑Real.pi * ↑θ * I) by ring, h1]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hpi2 : Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
      rw [show (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have hexp_split : Complex.exp ((Real.pi * (θ - 1 / 2) : ℝ) * Complex.I) =
        Complex.exp (Real.pi * θ * Complex.I) * (-Complex.I) := by
      rw [← hpi2, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hsin, hexp_split]
    have hmul : Complex.exp (Real.pi * θ * Complex.I) * Complex.exp (Real.pi * θ * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * θ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hinv : Complex.exp (-(Real.pi * θ * Complex.I)) * Complex.exp (Real.pi * θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hcancel : (2 : ℂ) * ((Complex.exp (Real.pi * θ * Complex.I) - Complex.exp (-(Real.pi * θ * Complex.I))) /
        (2 * Complex.I)) * (Complex.exp (Real.pi * θ * Complex.I) * (-Complex.I)) =
        -(Complex.exp (Real.pi * θ * Complex.I) * Complex.exp (Real.pi * θ * Complex.I) -
          Complex.exp (-(Real.pi * θ * Complex.I)) * Complex.exp (Real.pi * θ * Complex.I)) := by
      field_simp [Complex.I_ne_zero]
    rw [hcancel, hmul, hinv]
    ring
  -- Write `1 - exp(2πi θ) = exp(log(2 sin(πθ)) + i π(θ - 1/2))` and apply `Complex.log_exp`!
  have hfac_exp : 1 - Complex.exp (2 * Real.pi * Complex.I * θ) =
      Complex.exp ((Real.log (2 * Real.sin (Real.pi * θ)) : ℂ) + (Real.pi * (θ - 1 / 2) : ℝ) * Complex.I) := by
    rw [hfac, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have hlog1 : Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * θ)) =
      (Real.log (2 * Real.sin (Real.pi * θ)) : ℂ) + (Real.pi * (θ - 1 / 2) : ℝ) * Complex.I := by
    rw [hfac_exp, Complex.log_exp]
    · simp; nlinarith [Real.pi_pos]
    · simp; nlinarith [Real.pi_pos]
  -- Similarly for the conjugate `1 - exp(-2πi θ) = exp(log(2 sin(πθ)) - i π(θ - 1/2))`:
  have hfac_exp_conj : 1 - Complex.exp (-(2 * Real.pi * Complex.I * θ)) =
      Complex.exp ((Real.log (2 * Real.sin (Real.pi * θ)) : ℂ) + (-(Real.pi * (θ - 1 / 2)) : ℝ) * Complex.I) := by
    have hconj : 1 - Complex.exp (-(2 * Real.pi * Complex.I * θ)) =
        starRingEnd ℂ (1 - Complex.exp (2 * Real.pi * Complex.I * θ)) := by
      rw [map_sub, map_one, ← Complex.exp_conj]
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_comm, mul_left_comm]
    rw [hconj, hfac_exp, ← Complex.exp_conj]
    simp [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hlog2 : Complex.log (1 - Complex.exp (-(2 * Real.pi * Complex.I * θ))) =
      (Real.log (2 * Real.sin (Real.pi * θ)) : ℂ) + (-(Real.pi * (θ - 1 / 2)) : ℝ) * Complex.I := by
    rw [hfac_exp_conj, Complex.log_exp]
    · simp; nlinarith [Real.pi_pos]
    · simp; nlinarith [Real.pi_pos]
  rw [hlog1, hlog2]
  push_cast
  ring

/-- For every primitive odd Dirichlet character `χ` mod `N`,
`∑ j : ZMod N, χ j * (1/2 - j.val / N) ≠ 0`. -/
theorem sum_odd_primitive_char_frac_ne_zero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    ∑ j : ZMod N, χ j * ((1 / 2 : ℂ) - (j.val : ℂ) / (N : ℂ)) ≠ 0 := by
  have hχ_ne : χ ≠ 1 := by
    intro h1
    have hneg : χ (-1) = -1 := hodd
    rw [h1, MulChar.one_apply (isUnit_one.neg)] at hneg
    norm_num at hneg
  have hχinv_ne : χ⁻¹ ≠ 1 := by
    intro h1; apply hχ_ne; simpa using congr_arg Inv.inv h1
  have hN_ne : N ≠ 1 := fun h1 => hχ_ne (DirichletCharacter.level_one' _ h1)
  have hL1 : DirichletCharacter.LFunction χ⁻¹ 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hχinv_ne
  have hgs : gaussSum χ stdAddChar ≠ 0 := gaussSum_ne_zero_of_isPrimitive hprim
  -- Step 1: `LFunction χ⁻¹ σ * gaussSum χ stdAddChar → LFunction χ⁻¹ 1 * gaussSum χ stdAddChar` as `σ → 1⁺`.
  have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ⁻¹) 1 :=
    DirichletCharacter.differentiableAt_LFunction χ⁻¹ 1 (Or.inr hχinv_ne)
  have hlim_L : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ⁻¹ (σ : ℂ) * gaussSum χ stdAddChar)
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ⁻¹ 1 * gaussSum χ stdAddChar)) := by
    have h1 : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ⁻¹ (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ⁻¹ 1)) := by
      have hcont : ContinuousAt (fun σ : ℝ => DirichletCharacter.LFunction χ⁻¹ (σ : ℂ)) 1 :=
        ContinuousAt.comp (g := DirichletCharacter.LFunction χ⁻¹) (f := Complex.ofReal)
          (by simpa using hdiff.continuousAt) Complex.continuous_ofReal.continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact h1.mul_const _
  -- Step 2: For `σ > 1`, expand `LFunction χ⁻¹ σ * gaussSum χ stdAddChar` via `gaussSum_mulShift_of_isPrimitive`:
  have hexp : ∀ σ : ℝ, 1 < σ →
      DirichletCharacter.LFunction χ⁻¹ (σ : ℂ) * gaussSum χ stdAddChar =
        ∑ j : ZMod N, χ j *
          ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    have hL_eq : DirichletCharacter.LFunction χ⁻¹ (σ : ℂ) =
        ∑' n : ℕ, χ⁻¹ ((n + 1 : ℕ) : ZMod N) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ) := by
      change ZMod.LFunction (χ⁻¹ ·) (σ : ℂ) = _
      rw [ZMod.LFunction_eq_LSeries _ hre, LSeries]
      rw [(ZMod.LSeriesSummable_of_one_lt_re _ hre).tsum_eq_zero_add]
      simp [LSeries.term]
    rw [hL_eq, ← tsum_mul_right]
    have hterm : ∀ n : ℕ,
        χ⁻¹ ((n + 1 : ℕ) : ZMod N) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ) * gaussSum χ stdAddChar =
        ∑ j : ZMod N, χ j * ((stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ)) := by
      intro n
      have hgs_n := gaussSum_mulShift_of_isPrimitive stdAddChar hprim ((n + 1 : ℕ) : ZMod N)
      rw [div_mul_eq_mul_div, ← hgs_n]
      simp only [gaussSum, AddChar.mulShift_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc]
      congr 2
      have hpow : stdAddChar (((n + 1 : ℕ) : ZMod N) * j) = (stdAddChar j) ^ (n + 1) := by
        rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      exact hpow
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => tsum_mul_left
    · intro j _
      refine Summable.of_norm ?_
      have hsum_r : Summable (fun n : ℕ => ‖χ j‖ * ((n + 1 : ℝ)) ^ (-σ)) := by
        have h := (Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.succ_injective
        exact (h.mul_left ‖χ j‖).congr fun n => by
          simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
      refine hsum_r.congr fun n => ?_
      have hnorm_e : ‖stdAddChar j‖ = 1 := by
        rw [stdAddChar_eq_exp]
        have : 2 * Real.pi * Complex.I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
            ((2 * Real.pi * ((j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_div, norm_pow, hnorm_e, one_pow,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)), div_eq_mul_inv]
  -- Step 3: Take `σ → 1⁺` on the RHS using `tendsto_tsum_pow_div_cpow_at_one`:
  have hlim_R : Tendsto (fun σ : ℝ =>
        ∑ j : ZMod N, χ j *
          ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑ j : ZMod N, if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j)))) := by
    have hterm_lim : ∀ j : ZMod N,
        Tendsto (fun σ : ℝ => χ j * ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝 (if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j)))) := by
      intro j
      by_cases hj : j = 0
      · subst hj
        simp [χ.map_zero' hN_ne]
      · simp only [hj, ↓reduceIte]
        have hnorm_e : ‖stdAddChar j‖ = 1 := by
          rw [stdAddChar_eq_exp]
          have : 2 * Real.pi * Complex.I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
              ((2 * Real.pi * ((j.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hne_1 : stdAddChar j ≠ 1 := stdAddChar_ne_one_of_ne_zero hj
        exact (tendsto_tsum_pow_div_cpow_at_one hnorm_e hne_1).const_mul (χ j)
    have hsum_lim : ∀ s : Finset (ZMod N),
        Tendsto (fun σ : ℝ => ∑ j ∈ s, χ j *
            ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
          (𝓝[>] (1 : ℝ))
          (𝓝 (∑ j ∈ s, if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_lim a).add ih
    exact hsum_lim Finset.univ
  have hlim_L' : Tendsto (fun σ : ℝ =>
        ∑ j : ZMod N, χ j *
          ∑' n : ℕ, (stdAddChar j) ^ (n + 1) / ((n + 1 : ℝ) : ℂ) ^ (σ : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ⁻¹ 1 * gaussSum χ stdAddChar)) := by
    refine hlim_L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact hexp σ hσ
  have heq_val : DirichletCharacter.LFunction χ⁻¹ 1 * gaussSum χ stdAddChar =
      ∑ j : ZMod N, if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j)) :=
    tendsto_nhds_unique hlim_L' hlim_R
  -- Step 4: Pair `j` with `-j` using `χ (-j) = -χ j` and `neg_log_sub_neg_log_exp`!
  have hpair : 2 * (∑ j : ZMod N, if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j))) =
      2 * Real.pi * Complex.I * ∑ j : ZMod N, χ j * ((1 / 2 : ℂ) - (j.val : ℂ) / (N : ℂ)) := by
    have hneg_sum : (∑ j : ZMod N, if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j))) =
        ∑ j : ZMod N, if j = 0 then 0 else (-χ j) * (-Complex.log (1 - stdAddChar (-j))) := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun j => ?_
      simp only [Equiv.neg_apply, neg_eq_zero]
      split_ifs with hj
      · rfl
      · have hχneg : χ (-j) = -χ j := by
          rw [← neg_one_mul, map_mul, show χ (-1) = -1 from hodd]; ring
        rw [hχneg, neg_neg, neg_neg]
    calc 2 * (∑ j : ZMod N, if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j)))
        = (∑ j : ZMod N, if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j))) +
          (∑ j : ZMod N, if j = 0 then 0 else (-χ j) * (-Complex.log (1 - stdAddChar (-j)))) := by
            rw [← hneg_sum]; ring
      _ = ∑ j : ZMod N, if j = 0 then 0 else
            χ j * ((-Complex.log (1 - stdAddChar j)) - (-Complex.log (1 - stdAddChar (-j)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> ring
      _ = ∑ j : ZMod N, if j = 0 then 0 else
            χ j * (2 * Real.pi * Complex.I * ((1 / 2 : ℂ) - (j.val : ℂ) / (N : ℂ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · rfl
            · congr 1
              have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj (by
                rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero])
              have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
              have hθ0 : (0 : ℝ) < (j.val : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hj_pos) hN_pos
              have hθ1 : (j.val : ℝ) / (N : ℝ) < 1 := by
                rw [div_lt_one hN_pos]; exact_mod_cast ZMod.val_lt j
              have he1 : (stdAddChar j : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) :=
                stdAddChar_eq_exp j
              have he2 : (stdAddChar (-j) : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I * (((j.val : ℝ) / (N : ℝ) : ℝ) : ℂ))) := by
                rw [AddChar.map_neg_eq_inv, he1, ← Complex.exp_neg]
              rw [he1, he2, neg_log_sub_neg_log_exp hθ0 hθ1]
              push_cast; ring
      _ = 2 * Real.pi * Complex.I * ∑ j : ZMod N, χ j * ((1 / 2 : ℂ) - (j.val : ℂ) / (N : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hj
            · subst hj; rw [χ.map_zero' hN_ne]; ring
            · ring
  intro hsum0
  rw [hsum0, mul_zero] at hpair
  have hRHS0 : ∑ j : ZMod N, (if j = 0 then 0 else χ j * (-Complex.log (1 - stdAddChar j))) = 0 :=
    (mul_eq_zero.mp hpair).resolve_left two_ne_zero
  rw [hRHS0] at heq_val
  exact mul_ne_zero hL1 hgs heq_val

/-- Lifting to any odd Dirichlet character `χ` mod `N`: using its primitive conductor `f ∣ N`
and `a = (N / f : ZMod N)`, the unit sum `∑ u : (ZMod N)ˣ, χ u * (1/2 - (u * a).val / N)` is nonzero. -/
theorem exists_a_sum_odd_char_ne_zero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hodd : χ.Odd) :
    ∃ a : ZMod N, a ≠ 0 ∧
      ∑ u : (ZMod N)ˣ, χ (u : ZMod N) *
        ((1 / 2 : ℂ) - ((((u : ZMod N) * a).val : ℂ) / (N : ℂ))) ≠ 0 := by
  let f := χ.conductor
  have hf_dvd : f ∣ N := χ.conductor_dvd_level
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd (NeZero.pos N)
  have : NeZero f := ⟨hf_pos.ne'⟩
  let χ₀ : DirichletCharacter ℂ f := χ.primitiveCharacter
  have hprim : χ₀.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hfac : χ = DirichletCharacter.changeLevel hf_dvd χ₀ :=
    (χ.changeLevel_primitiveCharacter).symm
  have hodd₀ : χ₀.Odd := by
    change χ₀ (-1) = -1
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hf_dvd (-1 : (ZMod N)ˣ)
    rw [← hfac] at h1
    have hcast : (((-1 : (ZMod N)ˣ) : ZMod N).cast : ZMod f) = -1 := by
      have h2 : ZMod.castHom hf_dvd (ZMod f) (-1 : ZMod N) = -1 := by rw [map_neg, map_one]
      simpa using h2
    rw [hcast] at h1
    exact h1.symm.trans hodd
  have hf_ne_one : f ≠ 1 := by
    intro h1
    have hχ₀1 : χ₀ = 1 := DirichletCharacter.level_one' χ₀ h1
    have hneg : χ₀ (-1) = -1 := hodd₀
    rw [hχ₀1, MulChar.one_apply (isUnit_one.neg)] at hneg
    norm_num at hneg
  have hsum₀ : ∑ j : ZMod f, χ₀ j * ((1 / 2 : ℂ) - (j.val : ℂ) / (f : ℂ)) ≠ 0 :=
    sum_odd_primitive_char_frac_ne_zero hprim hodd₀
  have hsum_units₀ :
      ∑ v : (ZMod f)ˣ, χ₀ (v : ZMod f) * ((1 / 2 : ℂ) - ((v : ZMod f).val : ℂ) / (f : ℂ)) ≠ 0 := by
    have heq : ∑ v : (ZMod f)ˣ, χ₀ (v : ZMod f) * ((1 / 2 : ℂ) - ((v : ZMod f).val : ℂ) / (f : ℂ)) =
        ∑ j : ZMod f, χ₀ j * ((1 / 2 : ℂ) - (j.val : ℂ) / (f : ℂ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (fun v : (ZMod f)ˣ => (v : ZMod f)) Finset.univ))]
      · rw [Finset.sum_image (fun _ _ _ _ h => Units.ext h)]
      · intro j _ hj
        have hnu : ¬ IsUnit j := by
          intro hu
          obtain ⟨v, rfl⟩ := hu
          exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        rw [χ₀.map_nonunit hnu, zero_mul]
    rwa [heq]
  let d := N / f
  have hd_mul : d * f = N := Nat.div_mul_cancel hf_dvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hf_dvd) hf_pos
  have hd_lt : d < N := by
    calc d < d * f := lt_mul_of_one_lt_right hd_pos (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hf_pos.ne', hf_ne_one⟩)
      _ = N := hd_mul
  refine ⟨(d : ZMod N), ?_, ?_⟩
  · intro h0
    have hval := congr_arg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hval
    exact hd_pos.ne' hval
  · let π : (ZMod N)ˣ →* (ZMod f)ˣ := Units.map (ZMod.castHom hf_dvd (ZMod f)).toMonoidHom
    have hπ_surj : Function.Surjective π := ZMod.unitsMap_surjective hf_dvd
    have hterm : ∀ u : (ZMod N)ˣ,
        χ (u : ZMod N) * ((1 / 2 : ℂ) - ((((u : ZMod N) * (d : ZMod N)).val : ℂ) / (N : ℂ))) =
        χ₀ ((π u : (ZMod f)ˣ) : ZMod f) *
          ((1 / 2 : ℂ) - (((π u : (ZMod f)ˣ) : ZMod f).val : ℂ) / (f : ℂ)) := by
      intro u
      have hχu : χ (u : ZMod N) = χ₀ ((π u : (ZMod f)ˣ) : ZMod f) := by
        rw [hfac, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hf_dvd u]
        rfl
      rw [hχu]
      congr 2
      have hval_eq : ((u : ZMod N) * (d : ZMod N)).val = ((π u : (ZMod f)ˣ) : ZMod f).val * d := by
        have hlt : ((π u : (ZMod f)ˣ) : ZMod f).val * d < N := by
          calc ((π u : (ZMod f)ˣ) : ZMod f).val * d
              < f * d := Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) hd_pos
            _ = N := by rw [mul_comm, hd_mul]
        have hmod : (((u : ZMod N) * (d : ZMod N)) : ZMod N) =
            ((((π u : (ZMod f)ˣ) : ZMod f).val * d : ℕ) : ZMod N) := by
          have h1 : (((π u : (ZMod f)ˣ) : ZMod f).val : ZMod f) = ((u : ZMod N).val : ZMod f) := by
            rw [ZMod.natCast_zmod_val]
            change ZMod.castHom hf_dvd (ZMod f) (u : ZMod N) = _
            conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod N)]
            exact map_natCast (ZMod.castHom hf_dvd (ZMod f)) (u : ZMod N).val
          have hmodeq : ((π u : (ZMod f)ˣ) : ZMod f).val ≡ (u : ZMod N).val [MOD f] :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
          have hmodeqN : ((π u : (ZMod f)ˣ) : ZMod f).val * d ≡ (u : ZMod N).val * d [MOD N] := by
            have h := hmodeq.mul_right' d
            rwa [mul_comm f d, hd_mul] at h
          have hcastN : ((((π u : (ZMod f)ˣ) : ZMod f).val * d : ℕ) : ZMod N) =
              (((u : ZMod N).val * d : ℕ) : ZMod N) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodeqN
          rw [hcastN, Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [hmod, ZMod.val_natCast_of_lt hlt]
      rw [hval_eq]
      have hN_eq : (N : ℂ) = (d : ℂ) * (f : ℂ) := by exact_mod_cast hd_mul.symm
      rw [Nat.cast_mul, hN_eq]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hd0]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfiber_card : ∀ v : (ZMod f)ˣ,
        (Finset.univ.filter (fun u : (ZMod N)ˣ => π u = v)).card =
        (Finset.univ.filter (fun u : (ZMod N)ˣ => π u = 1)).card := by
      intro v
      obtain ⟨u₀, rfl⟩ := hπ_surj v
      refine Finset.card_bij (fun u _ => u * u₀⁻¹) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [map_mul, map_inv, hu, mul_inv_cancel]
      · intro a _ b _ h
        exact mul_right_cancel h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨w * u₀, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hw, one_mul]
    have hker_pos : 0 < (Finset.univ.filter (fun u : (ZMod N)ˣ => π u = 1)).card := by
      refine Finset.card_pos.mpr ⟨1, ?_⟩
      simp
    have hsum_eq :
        ∑ v : (ZMod f)ˣ, ∑ u ∈ Finset.univ.filter (fun u => π u = v),
          χ₀ ((π u : (ZMod f)ˣ) : ZMod f) *
            ((1 / 2 : ℂ) - (((π u : (ZMod f)ˣ) : ZMod f).val : ℂ) / (f : ℂ)) =
        ((Finset.univ.filter (fun u : (ZMod N)ˣ => π u = 1)).card : ℂ) *
          ∑ v : (ZMod f)ˣ, χ₀ (v : ZMod f) * ((1 / 2 : ℂ) - ((v : ZMod f).val : ℂ) / (f : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_congr rfl (fun u hu => by
        rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, hfiber_card v, nsmul_eq_mul]
    rw [hsum_eq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hker_pos.ne') hsum_units₀

end

end Rohrlich
