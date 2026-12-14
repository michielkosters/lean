module

public import Mathlib
public import Rohrlich.Defs
public import Rohrlich.OAIInterface

@[expose] public section

/-!
# Unconditional Counterexample to the Literal Unsaturated Wording of `#414`

We prove unconditionally (without any `openai/math` assumptions) that the classical
Koblitz–Ogus `N = 12` element
$$X = \frac{\Gamma(2/3)\,\Gamma(3/4)}{\Gamma(11/12)\,\sqrt{\pi}}$$
satisfies:
1. `3 * X ^ 8 + 24 * X ^ 4 - 16 = 0` (hence `X ∈ qbar` and `X ≠ 0`), proved from
   reflection, Legendre doubling, and Gauss triplication (proved via Bohr–Mollerup);
2. Its formal exponent vector `koblitzOgusVec` does **not** lie in `StandardGammaRelations`
   (the `ℤ`-span of all reflection and Gauss multiplication relations for all `n ≥ 2` and
   all `a ∈ (0, 1) ∩ ℚ`), proved via the universal parity homomorphism `parityHom : GammaVec →+ ZMod 2`
   sending `π^(1/2) ↦ 1` and `Γ(a) ↦ (if Even a.den then 1 else 0)`.

In particular, `2 • koblitzOgusVec ∈ StandardGammaRelations` while
`koblitzOgusVec ∉ StandardGammaRelations`, illustrating the exact 2-torsion obstruction
of Koblitz–Ogus (1979).
-/

namespace Rohrlich.Counterexample

open Real Set

/-! ### Part 1: Gauss Triplication Formula via Bohr–Mollerup -/

noncomputable section

/-- Auxiliary function for Gauss triplication: we prove `triplingGamma s = Real.Gamma s` for `s > 0`. -/
def triplingGamma (s : ℝ) : ℝ :=
  Real.Gamma (s / 3) * Real.Gamma (s / 3 + 1 / 3) * Real.Gamma (s / 3 + 2 / 3) *
    (3 : ℝ) ^ (s - 1 / 2) / (2 * Real.pi)

lemma triplingGamma_add_one (s : ℝ) (hs : s ≠ 0) :
    triplingGamma (s + 1) = s * triplingGamma s := by
  have h1 : (s + 1) / 3 = s / 3 + 1 / 3 := by ring
  have h2 : (s + 1) / 3 + 1 / 3 = s / 3 + 2 / 3 := by ring
  have h3 : (s + 1) / 3 + 2 / 3 = s / 3 + 1 := by ring
  have h4 : s + 1 - 1 / 2 = (s - 1 / 2) + 1 := by ring
  rw [triplingGamma, triplingGamma, h2, h3, h1, h4,
    Real.Gamma_add_one (div_ne_zero hs (by norm_num)),
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  ring

lemma triplingGamma_one : triplingGamma 1 = 1 := by
  rw [triplingGamma]
  have h1 : (1 : ℝ) / 3 + 1 / 3 = 2 / 3 := by norm_num
  have h2 : (1 : ℝ) / 3 + 2 / 3 = 1 := by norm_num
  have h3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2, h3, Real.Gamma_one, mul_one]
  have hrefl : Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) =
      Real.pi / Real.sin (Real.pi / 3) := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show Real.pi * (1 / 3) = Real.pi / 3 by ring] at h
    exact h
  rw [hrefl, Real.sin_pi_div_three, ← Real.sqrt_eq_rpow]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hpi, hsq]

lemma log_triplingGamma_eq :
    EqOn (Real.log ∘ triplingGamma)
      (fun s => Real.log (Real.Gamma (s / 3)) + Real.log (Real.Gamma (s / 3 + 1 / 3)) +
        Real.log (Real.Gamma (s / 3 + 2 / 3)) + s * Real.log 3 -
        Real.log ((3 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi)))
      (Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have h1 : Real.Gamma (s / 3) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma (s / 3 + 1 / 3) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.Gamma (s / 3 + 2 / 3) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h4 : (3 : ℝ) ^ (s - 1 / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h5 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h6 : (3 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [Function.comp_apply, triplingGamma,
    Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5,
    Real.log_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
    Real.log_mul (mul_ne_zero h1 h2) h3,
    Real.log_mul h1 h2,
    Real.log_rpow (by norm_num : (0 : ℝ) < 3),
    Real.log_mul h6 h5,
    Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  ring

lemma triplingGamma_log_convex_Ioi : ConvexOn ℝ (Ioi (0 : ℝ)) (Real.log ∘ triplingGamma) := by
  have h3pos : (0 : ℝ) < 1 / 3 := by norm_num
  have hc1 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => Real.log (Real.Gamma (s / 3))) := by
    convert Real.convexOn_log_Gamma.comp_affineMap
        (DistribSMul.toLinearMap ℝ ℝ (1 / 3 : ℝ)).toAffineMap using 1
    · simpa only [zero_div] using! (preimage_const_mul_Ioi₀ (0 : ℝ) h3pos).symm
    · ext x
      simp only [LinearMap.coe_toAffineMap, Function.comp_apply, DistribSMul.toLinearMap_apply]
      rw [smul_eq_mul, mul_comm, mul_one_div]
  have hc2 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => Real.log (Real.Gamma (s / 3 + 1 / 3))) := by
    refine ConvexOn.subset ?_ (Ioi_subset_Ioi (by norm_num : (-1 : ℝ) ≤ 0)) (convex_Ioi _)
    convert Real.convexOn_log_Gamma.comp_affineMap
        ((DistribSMul.toLinearMap ℝ ℝ (1 / 3 : ℝ)).toAffineMap +
          AffineMap.const ℝ ℝ (1 / 3 : ℝ)) using 1
    · change Ioi (-1 : ℝ) =
        ((fun x : ℝ => x + 1 / 3) ∘ fun x : ℝ => (1 / 3 : ℝ) * x) ⁻¹' Ioi 0
      rw [preimage_comp, preimage_add_const_Ioi, zero_sub,
        preimage_const_mul_Ioi₀ _ h3pos]
      norm_num
    · ext x
      change Real.log (Real.Gamma (x / 3 + 1 / 3)) = Real.log (Real.Gamma ((1 / 3 : ℝ) • x + 1 / 3))
      rw [smul_eq_mul, mul_comm, mul_one_div]
  have hc3 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => Real.log (Real.Gamma (s / 3 + 2 / 3))) := by
    refine ConvexOn.subset ?_ (Ioi_subset_Ioi (by norm_num : (-2 : ℝ) ≤ 0)) (convex_Ioi _)
    convert Real.convexOn_log_Gamma.comp_affineMap
        ((DistribSMul.toLinearMap ℝ ℝ (1 / 3 : ℝ)).toAffineMap +
          AffineMap.const ℝ ℝ (2 / 3 : ℝ)) using 1
    · change Ioi (-2 : ℝ) =
        ((fun x : ℝ => x + 2 / 3) ∘ fun x : ℝ => (1 / 3 : ℝ) * x) ⁻¹' Ioi 0
      rw [preimage_comp, preimage_add_const_Ioi, zero_sub,
        preimage_const_mul_Ioi₀ _ h3pos]
      norm_num
    · ext x
      change Real.log (Real.Gamma (x / 3 + 2 / 3)) = Real.log (Real.Gamma ((1 / 3 : ℝ) • x + 2 / 3))
      rw [smul_eq_mul, mul_comm, mul_one_div]
  have hc4 : ConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ => s * Real.log 3) := by
    simpa only [mul_comm _ (Real.log _)] using!
      (convexOn_id (convex_Ioi (0 : ℝ))).smul (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  have hsum := (((hc1.add hc2).add hc3).add hc4).add_const
    (-Real.log ((3 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi)))
  refine hsum.congr (fun s hs => ?_)
  have h := log_triplingGamma_eq hs
  simpa [sub_eq_add_neg] using h.symm

/-- Gauss triplication formula for `s > 0`. -/
theorem Gamma_mul_triplication {s : ℝ} (hs : 0 < s) :
    Real.Gamma s * Real.Gamma (s + 1 / 3) * Real.Gamma (s + 2 / 3) =
      Real.Gamma (3 * s) * (3 : ℝ) ^ (1 / 2 - 3 * s) * (2 * Real.pi) := by
  have h3s : 0 < 3 * s := by linarith
  have heq : triplingGamma (3 * s) = Real.Gamma (3 * s) := by
    refine Real.eq_Gamma_of_log_convex triplingGamma_log_convex_Ioi
      (fun {y} hy => triplingGamma_add_one y hy.ne') (fun {y} hy => ?_) triplingGamma_one h3s
    unfold triplingGamma
    have h1 : 0 < y / 3 := by linarith
    have h2 : 0 < y / 3 + 1 / 3 := by linarith
    have h3 : 0 < y / 3 + 2 / 3 := by linarith
    exact div_pos (mul_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))
      (Real.Gamma_pos_of_pos h3)) (Real.rpow_pos_of_pos (by norm_num) _)) (mul_pos two_pos Real.pi_pos)
  rw [← heq, triplingGamma]
  have hdiv : 3 * s / 3 = s := by ring
  rw [hdiv]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hr : (3 : ℝ) ^ (3 * s - 1 / 2) * (3 : ℝ) ^ (1 / 2 - 3 * s) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  have h3ne : (3 : ℝ) ^ (3 * s - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  calc Real.Gamma s * Real.Gamma (s + 1 / 3) * Real.Gamma (s + 2 / 3)
      = Real.Gamma s * Real.Gamma (s + 1 / 3) * Real.Gamma (s + 2 / 3) *
          ((3 : ℝ) ^ (3 * s - 1 / 2) * (3 : ℝ) ^ (1 / 2 - 3 * s)) *
          ((2 * Real.pi) / (2 * Real.pi)) := by rw [hr, div_self hpi]; ring
    _ = Real.Gamma s * Real.Gamma (s + 1 / 3) * Real.Gamma (s + 2 / 3) *
          (3 : ℝ) ^ (3 * s - 1 / 2) / (2 * Real.pi) * (3 : ℝ) ^ (1 / 2 - 3 * s) *
          (2 * Real.pi) := by ring

/-! ### Part 2: Algebraicity of the Koblitz–Ogus `N = 12` Element -/

/-- Rational points `2/3`, `3/4`, `11/12` in `RatUnit`. -/
def q23 : RatUnit := ⟨2 / 3, by norm_num, by norm_num⟩
def q34 : RatUnit := ⟨3 / 4, by norm_num, by norm_num⟩
def q1112 : RatUnit := ⟨11 / 12, by norm_num, by norm_num⟩

/-- Formal exponent vector for `X = Γ(2/3) Γ(3/4) / (Γ(11/12) √π)`. -/
def koblitzOgusVec : GammaVec :=
  (-1, Finsupp.single q23 1 + Finsupp.single q34 1 + Finsupp.single q1112 (-1))

/-- Real value `X = Γ(2/3) Γ(3/4) / (Γ(11/12) √π)`. -/
def koblitzOgusVal : ℝ :=
  Real.Gamma (2 / 3) * Real.Gamma (3 / 4) / (Real.Gamma (11 / 12) * √Real.pi)

lemma koblitzOgusVal_pos : 0 < koblitzOgusVal := by
  unfold koblitzOgusVal
  apply div_pos
  · exact mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  · exact mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.sqrt_pos.mpr Real.pi_pos)

lemma sin_five_pi_div_twelve :
    Real.sin (5 * Real.pi / 12) = (√6 + √2) / 4 := by
  have harg : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  rw [harg, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Real.sin_pi_div_six, Real.cos_pi_div_six]
  have h6 : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  ring_nf
  linarith [h6]

/-- Exact algebraic equation `3 X^8 + 24 X^4 - 16 = 0` for the Koblitz–Ogus `N = 12` element. -/
theorem koblitzOgusVal_poly :
    3 * koblitzOgusVal ^ 8 + 24 * koblitzOgusVal ^ 4 - 16 = 0 := by
  -- 1. Legendre doubling at `1/3` and `5/12`:
  have hd1 := Real.Gamma_mul_Gamma_add_half (1 / 3 : ℝ)
  have hd2 := Real.Gamma_mul_Gamma_add_half (5 / 12 : ℝ)
  norm_num at hd1 hd2
  -- 2. Gauss triplication at `1/4`:
  have ht := Gamma_mul_triplication (s := 1 / 4) (by norm_num)
  norm_num at ht
  -- 3. Reflection at `1/3`, `1/4`, `5/12`:
  have hr1 := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  have hr2 := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  have hr3 := Real.Gamma_mul_Gamma_one_sub (5 / 12 : ℝ)
  norm_num at hr1 hr2 hr3
  -- Normalize `sin` values:
  have hs1 : Real.sin (Real.pi * (1 / 3)) = √3 / 2 := by
    rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have hs2 : Real.sin (Real.pi * (1 / 4)) = √2 / 2 := by
    rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have hs3 : Real.sin (Real.pi * (5 / 12)) = (√6 + √2) / 4 := by
    rw [show Real.pi * (5 / 12) = 5 * Real.pi / 12 by ring, sin_five_pi_div_twelve]
  rw [hs1] at hr1; rw [hs2] at hr2; rw [hs3] at hr3
  -- Nonzero positivity facts:
  have hg13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg56 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg512 : Real.Gamma (5 / 12) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg712 : Real.Gamma (7 / 12) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg1112 : Real.Gamma (11 / 12) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq62 : √6 + √2 ≠ 0 := by positivity
  -- Step A: `Γ(2/3)^2 / Γ(11/12) = Γ(5/12) * √(2/3)` (after squaring: `3 * Γ(2/3)^4 = 2 * Γ(5/12)^2 * Γ(11/12)^2`)
  -- From hd1 and hd2:
  -- `Γ(1/3) * Γ(5/12) * Γ(11/12) = Γ(2/3) * 2^(1/3) * √π * 2^(1/6) * √π`
  have hpow2 : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 6 : ℝ) = √2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
    norm_num
  have hrelA : Real.Gamma (1 / 3) * (Real.Gamma (5 / 12) * Real.Gamma (11 / 12)) =
      Real.Gamma (2 / 3) * √2 * Real.pi := by
    calc Real.Gamma (1 / 3) * (Real.Gamma (5 / 12) * Real.Gamma (11 / 12))
        = Real.Gamma (1 / 3) * (Real.Gamma (5 / 6) * (2 : ℝ) ^ (1 / 6 : ℝ) * √Real.pi) := by
          rw [hd2]
      _ = (Real.Gamma (1 / 3) * Real.Gamma (5 / 6)) * (2 : ℝ) ^ (1 / 6 : ℝ) * √Real.pi := by ring
      _ = (Real.Gamma (2 / 3) * (2 : ℝ) ^ (1 / 3 : ℝ) * √Real.pi) *
            (2 : ℝ) ^ (1 / 6 : ℝ) * √Real.pi := by rw [hd1]
      _ = Real.Gamma (2 / 3) * ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 6 : ℝ)) *
            (√Real.pi * √Real.pi) := by ring
      _ = Real.Gamma (2 / 3) * √2 * Real.pi := by rw [hpow2, Real.mul_self_sqrt Real.pi_pos.le]
  -- Multiply by `Γ(2/3)` and substitute `hr1 : Γ(1/3) * Γ(2/3) = π / (√3 / 2)`:
  have hA : Real.Gamma (2 / 3) ^ 2 * √3 * √2 = 2 * Real.Gamma (5 / 12) * Real.Gamma (11 / 12) := by
    have h1 : Real.Gamma (2 / 3) * (Real.Gamma (1 / 3) * (Real.Gamma (5 / 12) * Real.Gamma (11 / 12))) =
        Real.Gamma (2 / 3) * (Real.Gamma (2 / 3) * √2 * Real.pi) := congr_arg (Real.Gamma (2 / 3) * ·) hrelA
    have h2 : (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) * (Real.Gamma (5 / 12) * Real.Gamma (11 / 12)) =
        Real.Gamma (2 / 3) ^ 2 * √2 * Real.pi := by linarith
    rw [hr1] at h2
    have h3 : 2 * Real.pi / √3 * (Real.Gamma (5 / 12) * Real.Gamma (11 / 12)) =
        Real.Gamma (2 / 3) ^ 2 * √2 * Real.pi := by
      simpa [div_div_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using h2
    field_simp [hsq3] at h3
    nlinarith [Real.pi_pos]
  -- Step B: From triplication at `1/4` and reflection at `1/4`:
  -- `Γ(1/4) * Γ(7/12) * Γ(11/12) = Γ(3/4) * 3^(-1/4) * (2 * π)`
  -- Multiply by `Γ(3/4)` and use `hr2 : Γ(1/4) * Γ(3/4) = π / (√2 / 2)`:
  have hB : Real.Gamma (3 / 4) ^ 2 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) * √2 =
      Real.Gamma (7 / 12) * Real.Gamma (11 / 12) := by
    have h1 : Real.Gamma (3 / 4) * (Real.Gamma (1 / 4) * Real.Gamma (7 / 12) * Real.Gamma (11 / 12)) =
        Real.Gamma (3 / 4) * (Real.Gamma (3 / 4) * (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * Real.pi)) :=
      congr_arg (Real.Gamma (3 / 4) * ·) ht
    have h2 : (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) * (Real.Gamma (7 / 12) * Real.Gamma (11 / 12)) =
        Real.Gamma (3 / 4) ^ 2 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 * Real.pi) := by linarith
    rw [hr2] at h2
    field_simp [hsq2] at h2
    nlinarith [Real.pi_pos]
  -- Multiply hA and hB and substitute `hr3 : Γ(5/12) * Γ(7/12) = π / ((√6 + √2) / 4)`:
  have hAB : (Real.Gamma (2 / 3) * Real.Gamma (3 / 4)) ^ 2 * (√3 * (3 : ℝ) ^ (-(1 / 4 : ℝ))) * 2 =
      2 * (Real.Gamma (5 / 12) * Real.Gamma (7 / 12)) * Real.Gamma (11 / 12) ^ 2 := by
    have hmul := congr_arg₂ (· * ·) hA hB
    have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination hmul - (Real.Gamma (2 / 3) * Real.Gamma (3 / 4)) ^ 2 *
      (√3 * (3 : ℝ) ^ (-(1 / 4 : ℝ))) * h22
  rw [hr3] at hAB
  -- Hence `X^2 * (3^(1/4)) * (√6 + √2) = 4`:
  have hX2 : koblitzOgusVal ^ 2 * (√3 * (3 : ℝ) ^ (-(1 / 4 : ℝ))) * (√6 + √2) = 4 := by
    unfold koblitzOgusVal
    have hsqpi2 : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [div_pow, mul_pow, mul_pow, hsqpi2]
    field_simp [hg1112, hpi, hsq62] at hAB ⊢
    linear_combination hAB
  -- Raise `X^2 * (3^(1/4)) * (√6 + √2) = 4` to the 2nd power, then isolate √3:
  have hX4 : koblitzOgusVal ^ 4 * (√3 * (3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * (8 + 4 * √3) = 16 := by
    have hsq := congr_arg (fun t : ℝ => t ^ 2) hX2
    have h62 : (√6 + √2) ^ 2 = 8 + 4 * √3 := by
      have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h12 : √6 * √2 = 2 * √3 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        have : (6 : ℝ) * 2 = 2 ^ 2 * 3 := by norm_num
        rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      linear_combination h6 + h2 + 2 * h12
    have h4 : koblitzOgusVal ^ 4 * (√3 * (3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * (√6 + √2) ^ 2 = 16 := by
      linear_combination hsq
    rwa [h62] at h4
  have h3sq : (√3 * (3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = √3 := by
    have h1 : √3 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow]
    norm_num
  rw [h3sq] at hX4
  have hlin : 8 * √3 * koblitzOgusVal ^ 4 = 16 - 12 * koblitzOgusVal ^ 4 := by
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination hX4 - 4 * koblitzOgusVal ^ 4 * h3
  have hsq2 := congr_arg (fun t : ℝ => t ^ 2) hlin
  have h3s : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (hsq2 - 64 * koblitzOgusVal ^ 8 * h3s) / 16

/-- Complex evaluation of `koblitzOgusVec` equals `(koblitzOgusVal : ℂ)`. -/
lemma evalGammaVec_koblitzOgusVec :
    evalGammaVec koblitzOgusVec = (koblitzOgusVal : ℂ) := by
  unfold evalGammaVec koblitzOgusVec koblitzOgusVal
  have hne12 : q23 ≠ q34 := by intro h; have := congr_arg Subtype.val h; norm_num [q23, q34] at this
  have hne13 : q23 ≠ q1112 := by intro h; have := congr_arg Subtype.val h; norm_num [q23, q1112] at this
  have hne23 : q34 ≠ q1112 := by intro h; have := congr_arg Subtype.val h; norm_num [q34, q1112] at this
  have hne : ∀ a : RatUnit, Complex.Gamma (a.1 : ℂ) ≠ 0 := by
    intro a
    have ha : (0 : ℝ) < (a.1 : ℝ) := by exact_mod_cast a.2.1
    have hre : 0 < ((a.1 : ℂ)).re := by simpa using ha
    exact Complex.Gamma_ne_zero_of_re_pos hre
  have hprod : (Finsupp.single q23 (1 : ℤ) + Finsupp.single q34 1 + Finsupp.single q1112 (-1)).prod
      (fun a k => (Complex.Gamma (a.1 : ℂ)) ^ k) =
      Complex.Gamma (2 / 3 : ℂ) * Complex.Gamma (3 / 4 : ℂ) * (Complex.Gamma (11 / 12 : ℂ))⁻¹ := by
    rw [Finsupp.prod_add_index' (fun a => zpow_zero (Complex.Gamma (a.1 : ℂ)))
      (fun a m n => zpow_add₀ (hne a) m n)]
    rw [Finsupp.prod_add_index' (fun a => zpow_zero (Complex.Gamma (a.1 : ℂ)))
      (fun a m n => zpow_add₀ (hne a) m n)]
    rw [Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _),
      Finsupp.prod_single_index (zpow_zero _)]
    simp [q23, q34, q1112]
  rw [hprod]
  simp only [zpow_neg_one, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal]
  push_cast
  ring

/-- The Koblitz–Ogus `N = 12` element is a nonzero algebraic number (`∈ qbar`). -/
theorem koblitzOgus_mem_qbar :
    evalGammaVec koblitzOgusVec ∈ OAI.qbar ∧ evalGammaVec koblitzOgusVec ≠ 0 := by
  rw [evalGammaVec_koblitzOgusVec]
  refine ⟨?_, Complex.ofReal_ne_zero.mpr koblitzOgusVal_pos.ne'⟩
  rw [mem_algebraicClosure_iff]
  refine ⟨3 * Polynomial.X ^ 8 + 24 * Polynomial.X ^ 4 - 16, ?_, ?_⟩
  · intro h
    have h0 := congr_arg (fun p : Polynomial ℚ => p.coeff 0) h
    norm_num at h0
  · simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
    exact_mod_cast koblitzOgusVal_poly

end

/-! ### Part 3: Universal Parity Obstruction (`koblitzOgusVec ∉ StandardGammaRelations`) -/

/-- The universal parity invariant `ϕ : GammaVec →+ ZMod 2` sending `π^(1/2) ↦ 1` and
`Γ(a) ↦ 1` if `a.den` is even, `0` if `a.den` is odd. -/
def parityHom : GammaVec →+ ZMod 2 where
  toFun v := (v.1 : ZMod 2) + v.2.sum (fun a k => if Even a.1.den then (k : ZMod 2) else 0)
  map_zero' := by simp
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    rw [Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
      (fun _ _ _ => by split_ifs <;> simp [Int.cast_add])]
    ring

lemma parityHom_reflVec (a : RatUnit) : parityHom (reflVec a) = 0 := by
  unfold parityHom reflVec
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_neg, Int.cast_ofNat]
  rw [Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
    (fun _ _ _ => by split_ifs <;> simp [Int.cast_add])]
  rw [Finsupp.sum_single_index (by split_ifs <;> simp),
    Finsupp.sum_single_index (by split_ifs <;> simp)]
  have hden : (oneSub a).1.den = a.1.den := by
    change (1 - a.1).den = a.1.den
    rw [show (1 : ℚ) - a.1 = -a.1 + ((1 : ℤ) : ℚ) by push_cast; ring, Rat.add_intCast_den, Rat.neg_den]
  rw [hden]
  split_ifs <;> decide

/-- Parity of the reduced denominator of `(a + j) / n` summed over `j : Fin n`. -/
lemma sum_even_den_divShift (n : ℕ) (hn : 2 ≤ n) (a : RatUnit) :
    (∑ j : Fin n, if Even (divShift n hn a j).1.den then (1 : ZMod 2) else 0) =
      ((n : ZMod 2) - 1) + (if Even a.1.den then (1 : ZMod 2) else 0) := by
  have hn0 : 0 < n := by omega
  have hden_pos : 0 < a.1.den := a.1.den_pos
  -- Write `a.1 = u / v` with `v = a.1.den`, `u = a.1.num.natAbs` (since `a.1 > 0`), `gcd u v = 1`.
  let v : ℕ := a.1.den
  let u : ℕ := a.1.num.natAbs
  have hu_eq : (u : ℤ) = a.1.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr a.2.1.le)
  have hcop : Nat.Coprime u v := a.1.reduced
  -- Express `(divShift n hn a j).1` as `(u + j * v) / (n * v)` and compute its reduced denominator.
  have hdiv_eq : ∀ j : Fin n,
      (divShift n hn a j).1.den = (n * v) / Nat.gcd (u + j.1 * v) (n * v) := by
    intro j
    have hq : (divShift n hn a j).1 = ((u + j.1 * v : ℕ) : ℚ) / ((n * v : ℕ) : ℚ) := by
      change (a.1 + (j.1 : ℚ)) / (n : ℚ) = _
      have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      have hn0' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      have ha_eq : a.1 = (u : ℚ) / (v : ℚ) := by
        have := Rat.num_div_den a.1
        rw [← hu_eq] at this
        simpa [v] using this.symm
      rw [ha_eq]
      push_cast
      field_simp [hv0, hn0']
    -- Divide by `g = gcd (u + j*v) (n*v)` and use `Rat.den_div_eq_of_coprime`:
    set g := Nat.gcd (u + j.1 * v) (n * v)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hn0 hden_pos)
    have hg1 : g ∣ u + j.1 * v := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ n * v := Nat.gcd_dvd_right _ _
    have hcop_g : Nat.Coprime ((u + j.1 * v) / g) ((n * v) / g) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hrat : (divShift n hn a j).1 =
        (((u + j.1 * v) / g : ℕ) : ℚ) / (((n * v) / g : ℕ) : ℚ) := by
      rw [hq]
      have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have h1 : ((u + j.1 * v : ℕ) : ℚ) = (((u + j.1 * v) / g : ℕ) : ℚ) * (g : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hg1).symm
      have h2 : ((n * v : ℕ) : ℚ) = (((n * v) / g : ℕ) : ℚ) * (g : ℚ) := by
        exact_mod_cast (Nat.div_mul_cancel hg2).symm
      rw [h1, h2, mul_div_mul_right _ _ hg0]
    have hq_pos : 0 < (n * v) / g :=
      Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hn0 hden_pos) hg2) hg_pos
    rw [hrat]
    let r : ℚ := ⟨(((u + j.1 * v) / g : ℕ) : ℤ), (n * v) / g, hq_pos.ne', by
      rw [Int.natAbs_natCast]; exact hcop_g⟩
    have hr : r = (((u + j.1 * v) / g : ℕ) : ℚ) / (((n * v) / g : ℕ) : ℚ) := by
      have h := Rat.num_div_den r
      rw [← h]
      rfl
    rw [← hr]
  -- Case 1: `Even v` (`2 ∣ v`). Then `u` is odd (since `gcd u v = 1`), so `u + j*v` is odd for all `j`,
  -- hence `g` is odd, hence `(n * v) / g` is ALWAYS even!
  by_cases hv : Even v
  · have hu_odd : Odd u := by
      rcases Nat.even_or_odd u with hu_ev | hu_od
      · exfalso
        have h2dvd : 2 ∣ Nat.gcd u v := Nat.dvd_gcd (even_iff_two_dvd.mp hu_ev) (even_iff_two_dvd.mp hv)
        rw [hcop.gcd_eq_one] at h2dvd
        omega
      · exact hu_od
    have hall : ∀ j : Fin n, Even (divShift n hn a j).1.den := by
      intro j
      rw [hdiv_eq j]
      have hnum_odd : Odd (u + j.1 * v) := by
        have hjv : Even (j.1 * v) := Even.mul_left hv j.1
        exact hu_odd.add_even hjv
      have hg_odd : Odd (Nat.gcd (u + j.1 * v) (n * v)) :=
        hnum_odd.of_dvd_nat (Nat.gcd_dvd_left _ _)
      have hnv_ev : Even (n * v) := Even.mul_left hv n
      have hmul : (n * v) / Nat.gcd (u + j.1 * v) (n * v) * Nat.gcd (u + j.1 * v) (n * v) = n * v :=
        Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      rw [even_iff_two_dvd] at hnv_ev ⊢
      have h2g : Nat.Coprime 2 (Nat.gcd (u + j.1 * v) (n * v)) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hg_odd)
      exact h2g.dvd_of_dvd_mul_right (hmul.symm ▸ hnv_ev)
    have hv_ite : (if Even a.1.den then (1 : ZMod 2) else 0) = 1 := by
      change (if Even v then (1 : ZMod 2) else 0) = 1
      simp [hv]
    simp [hall, hv_ite]
  · -- Case 2: `¬ Even v` (`v` is odd).
    have hv_odd : Odd v := Nat.not_even_iff_odd.mp hv
    by_cases hn_ev : Even n
    · -- Subcase 2a: `v` odd, `n` even. Write `n = 2^r * s` with `r ≥ 1`, `s` odd.
      -- For `j : Fin n`, `(divShift n hn a j).1.den` is odd iff `2^r ∣ (u + j * v)`.
      -- Since `v` is odd, `j ↦ (u + j * v) mod 2^r` hits `0` exactly `s` times (`s` odd),
      -- so the number of `j` with odd denominator is `s`, and even denominator is `n - s`, which is odd!
      let r := n.factorization 2
      let s := n / 2 ^ r
      have h2r_dvd : 2 ^ r ∣ n := Nat.ordProj_dvd n 2
      have hns : 2 ^ r * s = n := Nat.mul_div_cancel' h2r_dvd
      have hr_pos : 0 < r :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0.ne' (even_iff_two_dvd.mp hn_ev)
      have hs_odd : Odd s := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
        intro h2s
        have h2r1 : 2 ^ (r + 1) ∣ n := by
          rw [← hns, pow_succ]
          exact Nat.mul_dvd_mul_left (2 ^ r) h2s
        have hle : r + 1 ≤ r :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0.ne').mp h2r1
        omega
      have hodd_iff : ∀ j : Fin n, ¬ Even (divShift n hn a j).1.den ↔ 2 ^ r ∣ (u + j.1 * v) := by
        intro j
        rw [hdiv_eq j, Nat.not_even_iff_odd]
        set g := Nat.gcd (u + j.1 * v) (n * v)
        have hnv_pos : 0 < n * v := Nat.mul_pos hn0 hden_pos
        have hg_dvd : g ∣ n * v := Nat.gcd_dvd_right _ _
        have h2nv : (n * v).factorization 2 = r := by
          rw [Nat.factorization_mul hn0.ne' hden_pos.ne', Finsupp.add_apply]
          have hv0 : v.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by rw [← even_iff_two_dvd]; exact hv)
          rw [hv0, add_zero]
        constructor
        · intro hq_odd
          have hq_not2 : ¬ 2 ∣ (n * v) / g := by
            rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hq_odd
          have h2g : 2 ^ r ∣ g := by
            have hmul : (n * v) / g * g = n * v := Nat.div_mul_cancel hg_dvd
            have hcop2 : Nat.Coprime (2 ^ r) ((n * v) / g) :=
              ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hq_not2).pow_left r
            have h2rn : 2 ^ r ∣ n * v := dvd_mul_of_dvd_left h2r_dvd v
            exact hcop2.dvd_of_dvd_mul_left (hmul.symm ▸ h2rn)
          exact h2g.trans (Nat.gcd_dvd_left _ _)
        · intro h2u
          have h2g : 2 ^ r ∣ g := Nat.dvd_gcd h2u (dvd_mul_of_dvd_left h2r_dvd v)
          rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
          intro h2q
          have h2r1 : 2 ^ (r + 1) ∣ n * v := by
            rw [← Nat.div_mul_cancel hg_dvd, pow_succ, mul_comm (2 ^ r) 2]
            exact Nat.mul_dvd_mul h2q h2g
          have hle : r + 1 ≤ (n * v).factorization 2 :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hnv_pos.ne').mp h2r1
          omega
      -- Count `{j : Fin n | 2^r ∣ u + j * v}`: its cardinality equals `s`.
      have hcard_odd : (Finset.univ.filter (fun j : Fin n => 2 ^ r ∣ (u + j.1 * v))).card = s := by
        -- Since `v` is odd, `v` is a unit mod `2^r`, so there is a unique `j₀ < 2^r` with `2^r ∣ u + j₀ * v`.
        have : NeZero (2 ^ r) := ⟨(pow_pos (by norm_num) r).ne'⟩
        have hv_unit : IsUnit (v : ZMod (2 ^ r)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
            (by rw [← even_iff_two_dvd]; exact hv)).symm.pow_right r
        let vinv : ZMod (2 ^ r) := (hv_unit.unit⁻¹ : (ZMod (2 ^ r))ˣ)
        have hmul_inv : (v : ZMod (2 ^ r)) * vinv = 1 := hv_unit.mul_val_inv
        have hinv_mul : vinv * (v : ZMod (2 ^ r)) = 1 := by rw [mul_comm, hmul_inv]
        let j₀ : ℕ := (-(u : ZMod (2 ^ r)) * vinv).val
        have hj₀_lt : j₀ < 2 ^ r := ZMod.val_lt _
        have hj₀_sol : ∀ j : ℕ, 2 ^ r ∣ (u + j * v) ↔ j % 2 ^ r = j₀ := by
          intro j
          rw [← ZMod.natCast_eq_zero_iff]
          have hcast : ((u + j * v : ℕ) : ZMod (2 ^ r)) = 0 ↔
              (j : ZMod (2 ^ r)) = -(u : ZMod (2 ^ r)) * vinv := by
            push_cast
            constructor
            · intro h
              have h1 : (j : ZMod (2 ^ r)) * (v : ZMod (2 ^ r)) = -(u : ZMod (2 ^ r)) :=
                eq_neg_of_add_eq_zero_right h
              calc (j : ZMod (2 ^ r))
                  = (j : ZMod (2 ^ r)) * ((v : ZMod (2 ^ r)) * vinv) := by rw [hmul_inv, mul_one]
                _ = ((j : ZMod (2 ^ r)) * (v : ZMod (2 ^ r))) * vinv := by ring
                _ = -(u : ZMod (2 ^ r)) * vinv := by rw [h1]
            · intro h
              rw [h, mul_assoc, hinv_mul, mul_one, add_neg_cancel]
          rw [hcast]
          constructor
          · intro h
            have h1 := congr_arg ZMod.val h
            simpa [j₀, ZMod.val_natCast] using h1
          · intro h
            have h1 : (j : ZMod (2 ^ r)) = (j₀ : ZMod (2 ^ r)) := by
              rw [ZMod.natCast_eq_natCast_iff]
              exact Nat.ModEq.trans (Nat.mod_modEq j (2 ^ r)).symm (by rw [h])
            simpa [j₀, ZMod.natCast_zmod_val] using h1
        -- Bijection `k : Fin s ↦ ⟨j₀ + k * 2^r, _⟩`.
        have hbij : Finset.univ.filter (fun j : Fin n => 2 ^ r ∣ (u + j.1 * v)) =
            Finset.univ.image (fun k : Fin s => (⟨j₀ + k.1 * 2 ^ r, by
              have hk : k.1 + 1 ≤ s := k.2
              have : j₀ + k.1 * 2 ^ r < (k.1 + 1) * 2 ^ r := by linarith
              calc j₀ + k.1 * 2 ^ r < (k.1 + 1) * 2 ^ r := this
                _ ≤ s * 2 ^ r := Nat.mul_le_mul_right _ hk
                _ = n := by rw [mul_comm, hns]⟩ : Fin n)) := by
          ext ⟨j, hj⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.mk.injEq]
          rw [hj₀_sol]
          constructor
          · intro hrem
            have hq_lt : j / 2 ^ r < s := by
              rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) r), mul_comm, hns]
              exact hj
            refine ⟨⟨j / 2 ^ r, hq_lt⟩, ?_⟩
            have hdm := Nat.div_add_mod j (2 ^ r)
            rw [hrem] at hdm
            linarith
          · rintro ⟨k, rfl⟩
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₀_lt]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have h1 : a.1 * 2 ^ r = b.1 * 2 ^ r := by
            have := congr_arg Fin.val hab; dsimp at this; omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) r) h1)
      -- Now evaluate the sum in `ZMod 2`:
      have hsum : (∑ j : Fin n, if Even (divShift n hn a j).1.den then (1 : ZMod 2) else 0) =
          ((Finset.univ.filter (fun j : Fin n => Even (divShift n hn a j).1.den)).card : ZMod 2) := by
        simp [Finset.sum_boole]
      rw [hsum]
      have hcompl : (Finset.univ.filter (fun j : Fin n => Even (divShift n hn a j).1.den)).card +
          (Finset.univ.filter (fun j : Fin n => ¬ Even (divShift n hn a j).1.den)).card = n := by
        simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun j => Even (divShift n hn a j).1.den)
      have hfilt_eq : (Finset.univ.filter (fun j : Fin n => ¬ Even (divShift n hn a j).1.den)).card = s := by
        rw [← hcard_odd]
        congr 1
        ext j
        simp [hodd_iff]
      rw [hfilt_eq] at hcompl
      have hcast_eq : ((Finset.univ.filter (fun j : Fin n => Even (divShift n hn a j).1.den)).card : ZMod 2) +
          (s : ZMod 2) = (n : ZMod 2) := by
        rw [← Nat.cast_add, hcompl]
      have hs_mod : (s : ZMod 2) = 1 := by
        rcases hs_odd with ⟨t, ht⟩
        rw [ht]
        push_cast
        simp [show (2 : ZMod 2) = 0 from rfl]
      rw [hs_mod] at hcast_eq
      have hv_ite : (if Even a.1.den then (1 : ZMod 2) else 0) = 0 := by
        change (if Even v then (1 : ZMod 2) else 0) = 0
        simp [hv]
      rw [hv_ite, add_zero]
      linear_combination hcast_eq
    · -- Subcase 2b: `v` odd, `n` odd. Then `n * v` is odd, so every `(divShift n hn a j).1.den` is odd!
      have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_ev
      have hnv_odd : Odd (n * v) := hn_odd.mul hv_odd
      have hall : ∀ j : Fin n, ¬ Even (divShift n hn a j).1.den := by
        intro j
        rw [hdiv_eq j, Nat.not_even_iff_odd]
        exact hnv_odd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
      have hn_mod : (n : ZMod 2) = 1 := by
        rcases hn_odd with ⟨t, ht⟩
        rw [ht]
        push_cast
        simp [show (2 : ZMod 2) = 0 from rfl]
      have hv_ite : (if Even a.1.den then (1 : ZMod 2) else 0) = 0 := by
        change (if Even v then (1 : ZMod 2) else 0) = 0
        simp [hv]
      simp [hall, hv_ite, hn_mod]

lemma parityHom_multVec (n : ℕ) (hn : 2 ≤ n) (a : RatUnit) :
    parityHom (multVec n hn a) = 0 := by
  unfold parityHom multVec
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_neg, Int.cast_sub,
    Int.cast_natCast, Int.cast_one]
  rw [Finsupp.sum_sub_index (fun _ _ _ => by split_ifs <;> simp [Int.cast_sub])]
  rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
  have hsum_fin : ∀ s : Finset (Fin n),
      (∑ j ∈ s, Finsupp.single (divShift n hn a j) (1 : ℤ)).sum
        (fun x k => if Even x.1.den then (k : ZMod 2) else 0) =
      ∑ j ∈ s, if Even (divShift n hn a j).1.den then (1 : ZMod 2) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
          (fun _ _ _ => by split_ifs <;> simp [Int.cast_add]),
        Finsupp.sum_single_index (by split_ifs <;> simp), ih]
      simp
  rw [hsum_fin Finset.univ, sum_even_den_divShift n hn a]
  simp

/-- `parityHom` vanishes identically on `StandardGammaRelations`. -/
theorem parityHom_eq_zero_of_mem_standard {v : GammaVec} (hv : v ∈ StandardGammaRelations) :
    parityHom v = 0 := by
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨n, hn, a, rfl⟩
    · exact parityHom_reflVec a
    · exact parityHom_multVec n hn a
  | zero => exact map_zero parityHom
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

/-- `parityHom koblitzOgusVec = 1 ≠ 0` in `ZMod 2`. -/
lemma parityHom_koblitzOgusVec : parityHom koblitzOgusVec = 1 := by
  unfold parityHom koblitzOgusVec
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_neg, Int.cast_one]
  rw [Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
    (fun _ _ _ => by split_ifs <;> simp [Int.cast_add])]
  rw [Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
    (fun _ _ _ => by split_ifs <;> simp [Int.cast_add])]
  rw [Finsupp.sum_single_index (by split_ifs <;> simp),
    Finsupp.sum_single_index (by split_ifs <;> simp),
    Finsupp.sum_single_index (by split_ifs <;> simp)]
  have h1 : ¬ Even q23.1.den := by
    change ¬ Even ((2 / 3 : ℚ).den); norm_num
  have h2 : Even q34.1.den := by
    change Even ((3 / 4 : ℚ).den); norm_num
  have h3 : Even q1112.1.den := by
    change Even ((11 / 12 : ℚ).den); norm_num
  simp only [h1, h2, h3, ↓reduceIte, Int.cast_one, Int.cast_neg]
  decide

/-- **Unconditional disproof of the literal unsaturated `#414` wording:**
`koblitzOgusVec` gives a nonzero algebraic Gamma product (`koblitzOgus_mem_qbar`),
yet does NOT lie in the `ℤ`-span `StandardGammaRelations`. -/
theorem koblitzOgus_not_mem_standard : koblitzOgusVec ∉ StandardGammaRelations := by
  intro hmem
  have h0 := parityHom_eq_zero_of_mem_standard hmem
  rw [parityHom_koblitzOgusVec] at h0
  exact one_ne_zero h0

end Rohrlich.Counterexample
