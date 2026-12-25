module

public import ArithmeticHalfGatesBarrier.SlicedBarrier
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option autoImplicit false

/-!
# Exact Positive Contrast Over `F_2`: Rosulek–Roy Three-Halves

Over `ZMod 2` (`|F| = 2`), Lemma 1 (`dim_W_clean_ge`) fails precisely because `|Fˣ| = 1 < 2`
leaves no pair of distinct nonzero field elements `c₁ ≠ c₂` to embed `U_bad` into `ker(Ψ)`.

We formalize the exact Rosulek–Roy Three-Halves configuration (`r = 2`, `K = 3 < 4 = 2r`):
- `V3H (some 0) = span {![1, 0]}`
- `V3H none = span {![0, 1]}`
- `V3H (some 1) = span {![1, 1]}`

and prove:
1. `threeHalves_totalSlices`: `totalSlices V3H = 3` (strictly `< 2 * 2 = 4`).
2. `threeHalves_finrank_W`: `Module.finrank (ZMod 2) (WSub V3H) = 1`.
3. `threeHalves_finrank_UBad`: `Module.finrank (ZMod 2) (UBad V3H) = 1`.
4. `threeHalves_WClean_eq_bot` & `threeHalves_finrank_WClean`: `WClean V3H = ⊥` (`finrank = 0`).
5. `threeHalves_hom_const_shift`: An explicit homogeneous solution `(a_hom, b_hom)` for `f = 0`
   satisfying `w3H.1 ⬝ᵥ a_hom (x, y) + w3H.2 ⬝ᵥ b_hom (x, y) = 1` identically for all `(x, y)` —
   impossible on `WClean` for any `q ≥ 3`!
6. `threeHalves_shifted_and_mask_cancel_j0` and `threeHalves_shifted_and_mask_cancel_j1`:
   Explicit valid `SlicedDecomp`s for the shifted AND gate `(x̂, ŷ) ↦ (x̂ - pA) * (ŷ - pB)`
   for EVERY secret mask pair `(pA, pB) ∈ (ZMod 2)²` and BOTH output slices `j = 0, 1`,
   whose dual projections `w3H.1 ⬝ᵥ a_j (x̂, ŷ) + w3H.2 ⬝ᵥ b_j (x̂, ŷ)` equal `x̂` and `ŷ`
   respectively — **completely independent of `(pA, pB)`**!
-/

namespace ArithmeticHalfGatesBarrier

section F2ThreeHalves

/-- Standard basis vectors `e₀ = ![1, 0]`, `e₁ = ![0, 1]`, and `e₀₁ = ![1, 1]` over `ZMod 2`. -/
def f2e0 : Fin 2 → ZMod 2 := ![1, 0]
def f2e1 : Fin 2 → ZMod 2 := ![0, 1]
def f2e01 : Fin 2 → ZMod 2 := ![1, 1]

/-- The Rosulek–Roy Three-Halves subspace configuration over `ZMod 2` (`r = 2`, `K = 3`). -/
def V3H : Dir (ZMod 2) → Submodule (ZMod 2) (Fin 2 → ZMod 2)
  | none => Submodule.span (ZMod 2) {f2e1}
  | some 0 => Submodule.span (ZMod 2) {f2e0}
  | some 1 => Submodule.span (ZMod 2) {f2e01}

/-- The unique nonzero dual vector `w3H = (![0, 1], ![1, 0]) ∈ WSub V3H`. -/
def w3H : (Fin 2 → ZMod 2) × (Fin 2 → ZMod 2) := (f2e1, f2e0)

lemma f2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma sum_dir_zmod2 {M : Type*} [AddCommMonoid M] (f : Dir (ZMod 2) → M) :
    ∑ d : Dir (ZMod 2), f d = f none + f (some 0) + f (some 1) := by
  rw [Fintype.sum_option]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), add_assoc]

lemma dir_zmod2_cases (d : Dir (ZMod 2)) : d = none ∨ d = some 0 ∨ d = some 1 := by
  cases d with
  | none => left; rfl
  | some c =>
      rcases f2_eq_zero_or_one c with rfl | rfl
      · right; left; rfl
      · right; right; rfl

lemma f2e0_ne_zero : f2e0 ≠ 0 := by
  intro h; have := congr_fun h 0; simp [f2e0] at this

lemma f2e1_ne_zero : f2e1 ≠ 0 := by
  intro h; have := congr_fun h 1; simp [f2e1] at this

lemma f2e01_ne_zero : f2e01 ≠ 0 := by
  intro h; have := congr_fun h 0; simp [f2e01] at this

lemma finrank_V3H (d : Dir (ZMod 2)) : Module.finrank (ZMod 2) (V3H d) = 1 := by
  rcases dir_zmod2_cases d with rfl | rfl | rfl
  · exact finrank_span_singleton f2e1_ne_zero
  · exact finrank_span_singleton f2e0_ne_zero
  · exact finrank_span_singleton f2e01_ne_zero

/-- Total slice count of Three-Halves is `K = 3 < 4 = 2 * 2`. -/
theorem threeHalves_totalSlices : totalSlices V3H = 3 := by
  unfold totalSlices
  rw [Finset.sum_congr rfl (fun d _ => finrank_V3H d)]
  simp [Dir]

lemma mem_V3H_none (v : Fin 2 → ZMod 2) : v ∈ V3H none ↔ v 0 = 0 := by
  rw [V3H, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [f2e1]
  · intro h0
    refine ⟨v 1, ?_⟩
    ext i; fin_cases i <;> simp [f2e1, h0]

lemma mem_V3H_some0 (v : Fin 2 → ZMod 2) : v ∈ V3H (some 0) ↔ v 1 = 0 := by
  change v ∈ Submodule.span (ZMod 2) {f2e0} ↔ v 1 = 0
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [f2e0]
  · intro h1
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [f2e0, h1]

lemma mem_V3H_some1 (v : Fin 2 → ZMod 2) : v ∈ V3H (some 1) ↔ v 0 = v 1 := by
  change v ∈ Submodule.span (ZMod 2) {f2e01} ↔ v 0 = v 1
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp [f2e01]
  · intro h01
    refine ⟨v 0, ?_⟩
    ext i; fin_cases i <;> simp [f2e01, h01]

lemma w3H_mem_WSub : w3H ∈ WSub V3H := by
  intro d v hv
  rcases dir_zmod2_cases d with rfl | rfl | rfl
  · rw [mem_V3H_none] at hv
    simp [w3H, f2e0, f2e1, dotProduct, Fin.sum_univ_two, hv]
  · rw [mem_V3H_some0] at hv
    simp [w3H, f2e0, f2e1, dotProduct, Fin.sum_univ_two, hv]
  · rw [mem_V3H_some1] at hv
    have hsum : v 0 + v 1 = 0 := by
      rw [hv]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc v 1 + v 1 = (2 : ZMod 2) * v 1 := by ring
        _ = 0 := by rw [h2, zero_mul]
    simp [w3H, f2e0, f2e1, dotProduct, Fin.sum_univ_two, add_comm, hsum]

lemma WSub_V3H_eq_span : WSub V3H = Submodule.span (ZMod 2) {w3H} := by
  apply le_antisymm
  · intro w hw
    rw [Submodule.mem_span_singleton]
    have h1 : w.2 1 = 0 := by
      have := hw none f2e1 (Submodule.subset_span rfl)
      simpa [f2e1, dotProduct, Fin.sum_univ_two] using this
    have h2 : w.1 0 = 0 := by
      have := hw (some 0) f2e0 (Submodule.subset_span rfl)
      simpa [f2e0, dotProduct, Fin.sum_univ_two] using this
    have h3 : w.1 1 = w.2 0 := by
      have := hw (some 1) f2e01 (Submodule.subset_span rfl)
      simp only [dirVec_some, one_smul, f2e01, dotProduct, Fin.sum_univ_two, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, h1, h2, zero_add, add_zero] at this
      have hchar : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact (hchar _ _ this).symm
    refine ⟨w.2 0, ?_⟩
    ext i
    · fin_cases i <;> simp [w3H, f2e1, h2, h3]
    · fin_cases i <;> simp [w3H, f2e0, h1]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact w3H_mem_WSub

lemma w3H_ne_zero : w3H ≠ 0 := by
  intro h
  have := congr_fun (congr_arg Prod.fst h) 1
  simp [w3H, f2e1] at this

theorem threeHalves_finrank_W : Module.finrank (ZMod 2) (WSub V3H) = 1 := by
  rw [WSub_V3H_eq_span]
  exact finrank_span_singleton w3H_ne_zero

lemma w3H_mem_UBad : w3H ∈ UBad V3H := by
  refine ⟨Submodule.subset_span rfl, Submodule.subset_span rfl, fun c hc => ?_⟩
  rcases f2_eq_zero_or_one c with rfl | rfl
  · exact absurd rfl hc
  · rw [mem_V3H_some1]
    decide

lemma UBad_V3H_eq_span : UBad V3H = Submodule.span (ZMod 2) {w3H} := by
  apply le_antisymm
  · intro uv huv
    rw [Submodule.mem_span_singleton]
    have h0 : uv.1 0 = 0 := (mem_V3H_none uv.1).mp huv.1
    have h1 : uv.2 1 = 0 := (mem_V3H_some0 uv.2).mp huv.2.1
    have h2 : uv.1 1 = uv.2 0 := by
      have hmem := (mem_V3H_some1 _).mp (huv.2.2 1 one_ne_zero)
      simp only [one_smul, Pi.sub_apply, h0, h1, zero_sub, sub_zero] at hmem
      have hneg : ∀ a : ZMod 2, -a = a := by decide
      rw [hneg] at hmem
      exact hmem.symm
    refine ⟨uv.2 0, ?_⟩
    ext i
    · fin_cases i <;> simp [w3H, f2e1, h0, h2]
    · fin_cases i <;> simp [w3H, f2e0, h1]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact w3H_mem_UBad

theorem threeHalves_finrank_UBad : Module.finrank (ZMod 2) (UBad V3H) = 1 := by
  rw [UBad_V3H_eq_span]
  exact finrank_span_singleton w3H_ne_zero

/-- **Sharp `F_2` contrast:** `W_clean V3H = ⊥` (dimension `0`), even though `K = 3 < 4 = 2r`! -/
theorem threeHalves_WClean_eq_bot : WClean V3H = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hspan : w ∈ Submodule.span (ZMod 2) {w3H} := by
    rw [← WSub_V3H_eq_span]; exact hw.1
  rw [Submodule.mem_span_singleton] at hspan
  rcases hspan with ⟨a, rfl⟩
  have hdot := hw.2 w3H w3H_mem_UBad
  have hw2 : w3H.2 ⬝ᵥ w3H.2 = 1 := by decide
  have ha : a = 0 := by
    simpa [smul_dotProduct, hw2] using hdot
  simp [ha]

theorem threeHalves_finrank_WClean : Module.finrank (ZMod 2) (WClean V3H) = 0 := by
  rw [threeHalves_WClean_eq_bot, finrank_bot]

/-- Helper constructing an element of `V3H d` from a scalar multiplier. -/
def mkV3H (d : Dir (ZMod 2)) (a : ZMod 2) : V3H d :=
  match d with
  | none => ⟨a • f2e1, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩
  | some 0 => ⟨a • f2e0, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩
  | some 1 => ⟨a • f2e01, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩

/-- Explicit homogeneous (`f = 0`) sliced decomposition over `ZMod 2` whose dual projection
`w3H.1 ⬝ᵥ a + w3H.2 ⬝ᵥ b` equals the NONZERO constant `1` identically on `(ZMod 2)²`! -/
def threeHalvesHomDecomp : SlicedDecomp V3H (fun _ => (0 : ZMod 2)) (0 : Fin 2 → ZMod 2) where
  a xy := ![xy.1 + xy.2, xy.1 + 1]
  b xy := ![xy.1, 0]
  cA := ![0, 1]
  cB := ![0, 0]
  cD := ![0, 0]
  p d t := match d with
    | none => mkV3H none t
    | some 0 => mkV3H (some 0) 0
    | some 1 => mkV3H (some 1) t
  q d t := match d with
    | none => mkV3H none 0
    | some 0 => mkV3H (some 0) t
    | some 1 => mkV3H (some 1) 0
  s d t := match d with
    | none => mkV3H none 0
    | some 0 => mkV3H (some 0) t
    | some 1 => mkV3H (some 1) 0
  ha xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl
  hb xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01]
  hDelta xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl

theorem threeHalves_hom_const_shift (x y : ZMod 2) :
    w3H.1 ⬝ᵥ threeHalvesHomDecomp.a (x, y) + w3H.2 ⬝ᵥ threeHalvesHomDecomp.b (x, y) = 1 := by
  simp only [w3H, threeHalvesHomDecomp, f2e0, f2e1, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases f2_eq_zero_or_one x with rfl | rfl <;>
  rcases f2_eq_zero_or_one y with rfl | rfl <;> rfl

/-- Explicit shifted-AND (`(x̂ - pA) * (ŷ - pB)`) sliced decomposition for slice `j = 0`
over `ZMod 2` using the free homogeneous constant shift to cancel `pA` completely! -/
def threeHalvesShiftedAndJ0 (pA pB : ZMod 2) :
    SlicedDecomp V3H (fun xy => (xy.1 - pA) * (xy.2 - pB)) (Pi.single 0 1) where
  a xy := ![xy.2 + pA * (xy.1 + xy.2), xy.1 + xy.2 + pA * xy.1]
  b xy := ![xy.2 + pA * xy.1, xy.1]
  cA := ![0, 0]
  cB := ![0, 0]
  cD := ![pA * pB, 0]
  p d t := match d with
    | none => mkV3H none (pA * t)
    | some 0 => mkV3H (some 0) t
    | some 1 => mkV3H (some 1) ((1 + pA) * t)
  q d t := match d with
    | none => mkV3H none t
    | some 0 => mkV3H (some 0) ((1 + pA) * t)
    | some 1 => mkV3H (some 1) t
  s d t := match d with
    | none => mkV3H none ((1 + pA) * t)
    | some 0 => mkV3H (some 0) ((1 + pB) * t)
    | some 1 => mkV3H (some 1) ((1 + pA) * t)
  ha xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one pA with rfl | rfl <;>
    rcases f2_eq_zero_or_one pB with rfl | rfl <;>
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl
  hb xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one pA with rfl | rfl <;>
    rcases f2_eq_zero_or_one pB with rfl | rfl <;>
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl
  hDelta xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one pA with rfl | rfl <;>
    rcases f2_eq_zero_or_one pB with rfl | rfl <;>
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl

/-- Explicit shifted-AND (`(x̂ - pA) * (ŷ - pB)`) sliced decomposition for slice `j = 1`
over `ZMod 2` using the free homogeneous constant shift to cancel `pB` completely! -/
def threeHalvesShiftedAndJ1 (pA pB : ZMod 2) :
    SlicedDecomp V3H (fun xy => (xy.1 - pA) * (xy.2 - pB)) (Pi.single 1 1) where
  a xy := ![xy.2, xy.1 + pB * xy.2]
  b xy := ![xy.1 + xy.2 + pB * xy.2, xy.1 + pB * (xy.1 + xy.2)]
  cA := ![0, 0]
  cB := ![0, 0]
  cD := ![0, pA * pB]
  p d t := match d with
    | none => mkV3H none ((1 + pB) * t)
    | some 0 => mkV3H (some 0) t
    | some 1 => mkV3H (some 1) t
  q d t := match d with
    | none => mkV3H none t
    | some 0 => mkV3H (some 0) (pB * t)
    | some 1 => mkV3H (some 1) ((1 + pB) * t)
  s d t := match d with
    | none => mkV3H none ((1 + pA) * t)
    | some 0 => mkV3H (some 0) ((1 + pB) * t)
    | some 1 => mkV3H (some 1) ((1 + pB) * t)
  ha xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one pA with rfl | rfl <;>
    rcases f2_eq_zero_or_one pB with rfl | rfl <;>
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl
  hb xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one pA with rfl | rfl <;>
    rcases f2_eq_zero_or_one pB with rfl | rfl <;>
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl
  hDelta xy := by
    rcases xy with ⟨x, y⟩
    rw [sum_dir_zmod2]
    rcases f2_eq_zero_or_one pA with rfl | rfl <;>
    rcases f2_eq_zero_or_one pB with rfl | rfl <;>
    rcases f2_eq_zero_or_one x with rfl | rfl <;>
    rcases f2_eq_zero_or_one y with rfl | rfl <;>
      ext i <;> fin_cases i <;>
      simp [mkV3H, f2e0, f2e1, f2e01] <;> rfl

/-- Over `ZMod 2`, the dual projection for slice `j = 0` equals `x̂` — completely independent
of the secret input masks `(pA, pB)`! -/
theorem threeHalves_shifted_and_mask_cancel_j0 (pA pB xh yh : ZMod 2) :
    w3H.1 ⬝ᵥ (threeHalvesShiftedAndJ0 pA pB).a (xh, yh) +
    w3H.2 ⬝ᵥ (threeHalvesShiftedAndJ0 pA pB).b (xh, yh) = xh := by
  simp only [w3H, threeHalvesShiftedAndJ0, f2e0, f2e1, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases f2_eq_zero_or_one pA with rfl | rfl <;>
  rcases f2_eq_zero_or_one pB with rfl | rfl <;>
  rcases f2_eq_zero_or_one xh with rfl | rfl <;>
  rcases f2_eq_zero_or_one yh with rfl | rfl <;> rfl

/-- Over `ZMod 2`, the dual projection for slice `j = 1` equals `ŷ` — completely independent
of the secret input masks `(pA, pB)`! -/
theorem threeHalves_shifted_and_mask_cancel_j1 (pA pB xh yh : ZMod 2) :
    w3H.1 ⬝ᵥ (threeHalvesShiftedAndJ1 pA pB).a (xh, yh) +
    w3H.2 ⬝ᵥ (threeHalvesShiftedAndJ1 pA pB).b (xh, yh) = yh := by
  simp only [w3H, threeHalvesShiftedAndJ1, f2e0, f2e1, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases f2_eq_zero_or_one pA with rfl | rfl <;>
  rcases f2_eq_zero_or_one pB with rfl | rfl <;>
  rcases f2_eq_zero_or_one xh with rfl | rfl <;>
  rcases f2_eq_zero_or_one yh with rfl | rfl <;> rfl

end F2ThreeHalves

end ArithmeticHalfGatesBarrier
