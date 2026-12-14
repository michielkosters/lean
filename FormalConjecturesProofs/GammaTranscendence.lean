module

public import Mathlib
public import Rohrlich

@[expose] public section

/-!
# Transcendence of `Γ(a)` for `a ∈ (0, 1) ∩ ℚ` from Rohrlich's Theorem

Using the saturated Rohrlich theorem (`Rohrlich.rohrlich_saturated_theorem`, proved from
`Rohrlich.OAI.OAIGammaLabels`), we prove that `Real.Gamma (a : ℝ)` is transcendental over `ℚ`
for every rational `a ∈ (0, 1) ∩ ℚ`.

The key invariant is the total exponent weight homomorphism
`weightHom : Rohrlich.GammaVec →+ ℤ` sending `(b, m) ↦ b + ∑ a, m a`, which corresponds to
total `π^(1/2)`-and-`Γ` degree (since `reflVec` has `b = -2` and `∑ m = 2`, and `multVec n`
has `b = -(n - 1)` and `∑ m = n - 1`). Every element of `Rohrlich.StandardGammaRelations`
has `weightHom v = 0`, whereas the single Gamma vector `(0, Finsupp.single a 1)` has
`weightHom v = 1`, so no positive integer multiple `k • v` (`k ≥ 1`) can lie in
`StandardGammaRelations`.

This immediately yields:
- `transcendental_gamma_rat`: `Transcendental ℚ (Real.Gamma (a : ℝ))` for all `a ∈ (0, 1) ∩ ℚ`;
- `transcendental_gamma_one_div`: `Transcendental ℚ (1 / n : ℝ).Gamma` for all `n ≥ 2`
  (matching `Transcendental.transcendental_gamma_one_div` in `google-deepmind/formal-conjectures`);
- the four Chudnovsky special cases `n = 2, 3, 4, 6`.
-/

namespace Transcendental

open Rohrlich Rohrlich.OAI

noncomputable section

/-- Total exponent weight `b + ∑ a, m a` on formal Gamma vectors `(b, m) : GammaVec`. -/
def weightHom : GammaVec →+ ℤ where
  toFun v := v.1 + v.2.sum (fun _ c => c)
  map_zero' := by simp
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    ring

lemma weightHom_reflVec (a : RatUnit) : weightHom (reflVec a) = 0 := by
  unfold weightHom reflVec
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  ring

lemma weightHom_multVec (n : ℕ) (hn : 2 ≤ n) (a : RatUnit) :
    weightHom (multVec n hn a) = 0 := by
  unfold weightHom multVec
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hsum_fin : ∀ s : Finset (Fin n),
      (∑ j ∈ s, Finsupp.single (divShift n hn a j) (1 : ℤ)).sum (fun _ c => c) =
      (s.card : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem hj]
      push_cast
      ring
  rw [hsum_fin Finset.univ, Finset.card_univ, Fintype.card_fin]
  ring

/-- `weightHom` vanishes identically on `StandardGammaRelations`. -/
theorem weightHom_eq_zero_of_mem_standard {v : GammaVec} (hv : v ∈ StandardGammaRelations) :
    weightHom v = 0 := by
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨n, hn, a, rfl⟩
    · exact weightHom_reflVec a
    · exact weightHom_multVec n hn a
  | zero => exact map_zero weightHom
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

/-- For every rational `a ∈ (0, 1)`, `Real.Gamma (a : ℝ)` is transcendental over `ℚ`
(assuming `Rohrlich.OAI.OAIGammaLabels`). -/
theorem transcendental_gamma_rat (hOAI : OAIGammaLabels) (a : ℚ) (ha0 : 0 < a) (ha1 : a < 1) :
    _root_.Transcendental ℚ (Real.Gamma (a : ℝ)) := by
  intro halg
  let q : RatUnit := ⟨a, ha0, ha1⟩
  let v : GammaVec := (0, Finsupp.single q 1)
  have heval : evalGammaVec v = Complex.Gamma (a : ℂ) := by
    unfold evalGammaVec
    simp only [v, zpow_zero, one_mul]
    rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
  have hcast : (Real.Gamma (a : ℝ) : ℂ) = Complex.Gamma (a : ℂ) := by
    rw [← Complex.Gamma_ofReal, Complex.ofReal_ratCast]
  have hmem : evalGammaVec v ∈ qbar := by
    rw [heval, ← hcast, mem_algebraicClosure_iff]
    exact halg.algebraMap
  obtain ⟨k, hk, hkv⟩ := rohrlich_saturated_theorem hOAI v hmem
  have hw0 : weightHom (k • v) = 0 := weightHom_eq_zero_of_mem_standard hkv
  have hw1 : weightHom v = 1 := by
    unfold weightHom
    simp [v, Finsupp.sum_single_index]
  rw [map_nsmul, hw1, nsmul_eq_mul, mul_one] at hw0
  omega

/-- **Wikipedia Transcendental Numbers (`Γ(1/n)`):** For every integer `n ≥ 2`, `Γ(1/n)` is
transcendental over `ℚ` (assuming `Rohrlich.OAI.OAIGammaLabels`). -/
theorem transcendental_gamma_one_div (hOAI : OAIGammaLabels) (n : ℕ) (hn : 2 ≤ n) :
    _root_.Transcendental ℚ (1 / n : ℝ).Gamma := by
  have hn0 : (0 : ℚ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℚ) < n := by exact_mod_cast (by omega : 1 < n)
  have hrat := transcendental_gamma_rat hOAI (1 / n : ℚ) (one_div_pos.mpr hn0)
    ((div_lt_one hn0).mpr hn1)
  simpa using hrat

/-- Chudnovsky special case `n = 2`: `Γ(1/2) = √π` is transcendental over `ℚ`. -/
theorem transcendental_gamma_one_div_two (hOAI : OAIGammaLabels) :
    _root_.Transcendental ℚ (1 / 2 : ℝ).Gamma := by
  simpa using transcendental_gamma_one_div hOAI 2 (by omega)

/-- Chudnovsky special case `n = 3`: `Γ(1/3)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_one_div_three (hOAI : OAIGammaLabels) :
    _root_.Transcendental ℚ (1 / 3 : ℝ).Gamma := by
  simpa using transcendental_gamma_one_div hOAI 3 (by omega)

/-- Chudnovsky special case `n = 4`: `Γ(1/4)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_one_div_four (hOAI : OAIGammaLabels) :
    _root_.Transcendental ℚ (1 / 4 : ℝ).Gamma := by
  simpa using transcendental_gamma_one_div hOAI 4 (by omega)

/-- Chudnovsky special case `n = 6`: `Γ(1/6)` is transcendental over `ℚ`. -/
theorem transcendental_gamma_one_div_six (hOAI : OAIGammaLabels) :
    _root_.Transcendental ℚ (1 / 6 : ℝ).Gamma := by
  simpa using transcendental_gamma_one_div hOAI 6 (by omega)

end

end Transcendental
